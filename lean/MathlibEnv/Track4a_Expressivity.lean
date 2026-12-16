/-
# Track 4A: expressivity of linear and one-hidden-layer ReLU models on XOR

This module formalises the two expressivity prototypes of Track 4:

* **T4.1 (V-available-information prototype theorem).**  Uniform XOR data
  `X₁, X₂ : Bool` (each of the four inputs has probability `1/4`), label
  `Y = X₁ xor X₂`, and the lifted feature map `Φ(x₁,x₂) = (x₁, x₂, x₁·x₂)`;
  the raw model is the logistic-regression score
  `z(x) = w₁·x₁ + w₂·x₂ + b`, `q(x) = σ(z(x)) = 1/(1+e^{-z(x)})`.

  1. `mutualInfo_X_eq_one`, `mutualInfo_feature_eq_one`,
     `mutualInfo_invariant`: `I(Y; Φ(X)) = I(Y; X) = 1` bit.
  2. `lossRaw_ge_one`: for **every** `w₁ w₂ b : ℝ` the expected binary
     cross-entropy of the raw linear model satisfies
     `L_raw(w₁,w₂,b) = -∑_x P(x)·log₂[if Y x then q x else 1-q x] ≥ 1`
     (`= H(Y)`, i.e. raw linear information is `0`).
  3. `lossPhi_lt_of_pos`: for every `ε > 0` there are weights
     `(w₁,w₂,w₃,b)` such that `L_Φ < ε` (lifted linear information is `1`);
     an explicit family `(2N, 2N, -4N, -N)` with a rigorous estimate is used.

* **T4.3 (minimal width of a two-layer ReLU network for XOR).**
  1. `one_hidden_no_separation`: one hidden ReLU neuron, followed by an
     arbitrary affine output layer, still cannot sign-separate XOR.
  2. `two_hidden_xor`: `ReLU(x₁+x₂) - 2·ReLU(x₁+x₂-1)` realises `x₁ xor x₂`
     pointwise on `{0,1}²`.

All entropies/cross-entropies are measured in bits (`Real.logb 2`).  The
single analytic input is the two-point convexity inequality for
`g(u) = log(1+e^u)` (a consequence of AM-GM, lemma `exp_am_gm`).
-/
import MathlibEnv.Common

open Finset
open scoped BigOperators

namespace MathlibEnv.Track4a

noncomputable section

/-! ## 0. Data, features and models -/

/-- A bit as a real number: `bit01 true = 1`, `bit01 false = 0`. -/
def bit01 (b : Bool) : ℝ := if b then 1 else 0

/-- The XOR label of a two-bit input. -/
def xorY (x : Bool × Bool) : Bool := x.1 != x.2

/-- The lifted feature triple `(x₁, x₂, x₁·x₂)`.  The real product of the
`0/1` bits is represented on the Boolean factor `x₁ && x₂`; this is faithful
because `bit01 (x₁ && x₂) = bit01 x₁ * bit01 x₂`. -/
def phiFeature (x : Bool × Bool) : Bool × Bool × Bool := (x.1, x.2, x.1 && x.2)

/-- `Φ` is injective on the input space: the lift loses no information about `x`. -/
theorem phiFeature_injective : Function.Injective phiFeature := by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
  have h1 : a1 = b1 := by
    simpa [phiFeature] using congrArg (fun z => z.1) h
  have h2 : a2 = b2 := by
    simpa [phiFeature] using congrArg (fun z => z.2.1) h
  rw [h1, h2]

/-- Joint law of `(X, Y)` for uniform `X` on `{0,1}²` and `Y = X₁ ⊕ X₂`. -/
noncomputable def jointX : (Bool × Bool) → Bool → ℝ :=
  fun x y => if xorY x = y then (1 / 4 : ℝ) else 0

/-- Joint law of `(Φ(X), Y)`.  The feature space is the Boolean triple
`(x₁, x₂, x₁ && x₂)` (the real product `x₁·x₂ ∈ {0,1}` encoded as a bit); a
triple `z` is in the image of `Φ` exactly when `z₃ = z₁ && z₂`, and then the
preimage is `(z₁,z₂)` with label `z₁ ⊕ z₂`, each point having mass `1/4`.
Lemma `jointPhi_eq_jointOf` shows this is definitionally consistent with the
pushforward of `jointX` along `phiFeature`. -/
noncomputable def jointPhi : (Bool × Bool × Bool) → Bool → ℝ :=
  fun z y =>
    if z.2.2 = (z.1 && z.2.1) then (if (z.1 != z.2.1) = y then (1 / 4 : ℝ) else 0) else 0

/-- Pushforward of a joint law in its first coordinate along a feature map. -/
noncomputable def pushforwardJoint (f : (Bool × Bool) → Bool × Bool × Bool)
    (p : (Bool × Bool) → Bool → ℝ) : (Bool × Bool × Bool) → Bool → ℝ :=
  fun z y => ∑ x, if f x = z then p x y else 0

/-- The closed form `jointPhi` is exactly the law of `(Φ(X), Y)`. -/
theorem jointPhi_eq_pushforward : jointPhi = pushforwardJoint phiFeature jointX := by
  funext z y
  rcases z with ⟨b1, b2, b3⟩
  cases y <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp [jointPhi, pushforwardJoint, phiFeature, jointX, xorY, Fintype.sum_prod_type]

/-- Logistic sigmoid `σ(z) = 1/(1+e^{-z})`. -/
noncomputable def sigmoid (z : ℝ) : ℝ := 1 / (1 + Real.exp (-z))

/-- `g(u) = log(1 + e^u)` (natural logarithm). -/
noncomputable def G (u : ℝ) : ℝ := Real.log (1 + Real.exp u)

/-- Linear score on the raw features `(x₁, x₂)`. -/
noncomputable def zraw (w1 w2 b : ℝ) (x : Bool × Bool) : ℝ :=
  w1 * bit01 x.1 + w2 * bit01 x.2 + b

/-- Linear score on the lifted features `(x₁, x₂, x₁·x₂)`. -/
noncomputable def zphi (w1 w2 w3 b : ℝ) (x : Bool × Bool) : ℝ :=
  w1 * bit01 x.1 + w2 * bit01 x.2 + w3 * (bit01 x.1 * bit01 x.2) + b

/-- Expected binary cross-entropy (in bits) of a sigmoid model with score `z`,
against the uniform XOR labels `Y`: `-∑_x (1/4)·log₂(if Y x then σ(z x) else 1-σ(z x))`. -/
noncomputable def lossOf (z : Bool × Bool → ℝ) : ℝ :=
  - MathlibEnv.expect (fun _ : Bool × Bool => (1 / 4 : ℝ))
      (fun x => Real.logb 2 (if xorY x then sigmoid (z x) else 1 - sigmoid (z x)))

/-- Raw linear model cross-entropy `L_raw(w₁,w₂,b)`. -/
noncomputable def lossRaw (w1 w2 b : ℝ) : ℝ := lossOf (zraw w1 w2 b)

/-- Lifted-feature linear model cross-entropy `L_Φ(w₁,w₂,w₃,b)`. -/
noncomputable def lossPhi (w1 w2 w3 b : ℝ) : ℝ := lossOf (zphi w1 w2 w3 b)

/-- ReLU activation `ReLU(u) = max u 0`. -/
def relu (u : ℝ) : ℝ := max u 0

/-- One-hidden-neuron ReLU network with an arbitrary affine output layer. -/
noncomputable def oneHidden (α β w1 w2 b : ℝ) (x : Bool × Bool) : ℝ :=
  α * relu (w1 * bit01 x.1 + w2 * bit01 x.2 + b) + β

/-! ## 1. T4.1.1 — mutual information is invariant under the lift and equals `1` bit -/

theorem xorY_ff : xorY (false, false) = false := by decide
theorem xorY_ft : xorY (false, true) = true := by decide
theorem xorY_tf : xorY (true, false) = true := by decide
theorem xorY_tt : xorY (true, true) = false := by decide

/-- `Real.logb 2 (2^n) = n`. -/
theorem logb_two_pow (n : ℕ) : Real.logb 2 ((2 : ℝ) ^ n) = n := by
  unfold Real.logb
  rw [Real.log_pow]
  have h : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp

theorem logb_two_four : Real.logb 2 4 = 2 := by
  have h : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [h]
  exact logb_two_pow 2

theorem logb_two_half : Real.logb 2 (1 / 2) = -1 := by
  have h : (1 / 2 : ℝ) = ((2 : ℝ) ^ 1)⁻¹ := by norm_num
  rw [h, Real.logb_inv, logb_two_pow]
  norm_num

theorem logb_two_quarter : Real.logb 2 (1 / 4) = -2 := by
  have h : (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ := by norm_num
  rw [h, Real.logb_inv, logb_two_pow]
  norm_num

/-- Sum over the four points of `{0,1}²`. -/
theorem sum_bool_bool (f : Bool × Bool → ℝ) :
    (∑ x : Bool × Bool, f x) =
      f (false, false) + f (false, true) + f (true, false) + f (true, true) := by
  simp only [Fintype.sum_prod_type]
  simp
  ring

theorem margX_jointX : margX jointX = fun _ => (1 / 4 : ℝ) := by
  funext x
  rcases x with ⟨b1, b2⟩
  cases b1 <;> cases b2 <;> simp [margX, jointX, xorY]

theorem margY_jointX : margY jointX = fun _ => (1 / 2 : ℝ) := by
  funext y
  unfold margY
  simp only [Fintype.sum_prod_type]
  simp [jointX, xorY]
  cases y <;> norm_num

theorem margX_jointPhi :
    margX jointPhi = fun z => if z.2.2 = (z.1 && z.2.1) then (1 / 4 : ℝ) else 0 := by
  funext z
  rcases z with ⟨b1, b2, b3⟩
  cases b1 <;> cases b2 <;> cases b3 <;> simp [margX, jointPhi]

theorem margY_jointPhi : margY jointPhi = fun _ => (1 / 2 : ℝ) := by
  funext y
  unfold margY
  simp only [Fintype.sum_prod_type]
  simp [jointPhi]
  cases y <;> norm_num

theorem entropy_margX_jointX : entropy (margX jointX) = 2 := by
  rw [margX_jointX]
  unfold entropy
  simp only [Fintype.sum_prod_type]
  simp [logb_two_four]
  norm_num

theorem entropy_margY_jointX : entropy (margY jointX) = 1 := by
  rw [margY_jointX]
  unfold entropy
  simp

theorem jointEntropy_jointX : jointEntropy jointX = 2 := by
  unfold jointEntropy entropy
  simp only [Fintype.sum_prod_type]
  simp [jointX, xorY, logb_two_four]
  norm_num

theorem entropy_margX_jointPhi : entropy (margX jointPhi) = 2 := by
  rw [margX_jointPhi]
  unfold entropy
  simp only [Fintype.sum_prod_type]
  simp [logb_two_four]
  norm_num

theorem entropy_margY_jointPhi : entropy (margY jointPhi) = 1 := by
  rw [margY_jointPhi]
  unfold entropy
  simp

theorem jointEntropy_jointPhi : jointEntropy jointPhi = 2 := by
  unfold jointEntropy entropy
  simp only [Fintype.sum_prod_type]
  simp [jointPhi, logb_two_four]
  norm_num

/-- **T4.1.1 (a)**: the raw mutual information `I(Y; X) = 1` bit. -/
theorem mutualInfo_X_eq_one : mutualInfo jointX = 1 := by
  unfold mutualInfo
  rw [entropy_margX_jointX, entropy_margY_jointX, jointEntropy_jointX]
  norm_num

/-- **T4.1.1 (b)**: the lifted mutual information `I(Y; Φ(X)) = 1` bit. -/
theorem mutualInfo_feature_eq_one : mutualInfo jointPhi = 1 := by
  unfold mutualInfo
  rw [entropy_margX_jointPhi, entropy_margY_jointPhi, jointEntropy_jointPhi]
  norm_num

/-- **T4.1.1 (c)**: `I(Y; Φ(X)) = I(Y; X)` — the lift is information preserving. -/
theorem mutualInfo_invariant : mutualInfo jointPhi = mutualInfo jointX := by
  rw [mutualInfo_feature_eq_one, mutualInfo_X_eq_one]

/-! ## 2. T4.1.2 — raw linear cross-entropy is always `≥ 1` -/

theorem expect_const (c : ℝ) (f : Bool × Bool → ℝ) :
    MathlibEnv.expect (fun _ : Bool × Bool => c) f = c * ∑ x, f x := by
  unfold MathlibEnv.expect
  rw [Finset.mul_sum]

/-- `1 - σ(z) = 1/(1+e^{z})`. -/
theorem one_sub_sigmoid (z : ℝ) : 1 - sigmoid z = (1 + Real.exp z)⁻¹ := by
  unfold sigmoid
  rw [Real.exp_neg]
  have h1 : 1 + (Real.exp z)⁻¹ ≠ 0 := by positivity
  have h2 : Real.exp z ≠ 0 := (Real.exp_pos z).ne'
  field_simp
  ring

theorem logb_sigmoid (z : ℝ) : Real.logb 2 (sigmoid z) = -(G (-z) / Real.log 2) := by
  unfold Real.logb G
  have h : sigmoid z = (1 + Real.exp (-z))⁻¹ := by unfold sigmoid; rw [one_div]
  rw [h, Real.log_inv]
  ring

theorem logb_one_sub_sigmoid (z : ℝ) :
    Real.logb 2 (1 - sigmoid z) = -(G z / Real.log 2) := by
  unfold Real.logb G
  rw [one_sub_sigmoid, Real.log_inv]
  ring

/-- Closed form of the cross-entropy for an arbitrary score function. -/
theorem lossOf_eq (z : Bool × Bool → ℝ) :
    lossOf z = (G (z (false, false)) + G (-(z (false, true))) + G (-(z (true, false))) +
      G (z (true, true))) / (4 * Real.log 2) := by
  unfold lossOf
  rw [expect_const]
  rw [sum_bool_bool]
  rw [xorY_ff, xorY_ft, xorY_tf, xorY_tt]
  simp only [Bool.false_eq_true, ite_true, reduceIte]
  rw [logb_one_sub_sigmoid, logb_sigmoid, logb_sigmoid, logb_one_sub_sigmoid]
  ring

/-- AM-GM in exponential form: `2 e^{(a+b)/2} ≤ e^a + e^b`. -/
theorem exp_am_gm (a b : ℝ) : 2 * Real.exp ((a + b) / 2) ≤ Real.exp a + Real.exp b := by
  have hp : Real.exp (a / 2) * Real.exp (a / 2) = Real.exp a := by
    rw [← Real.exp_add]; congr 1; ring
  have hq : Real.exp (b / 2) * Real.exp (b / 2) = Real.exp b := by
    rw [← Real.exp_add]; congr 1; ring
  have hpq : Real.exp (a / 2) * Real.exp (b / 2) = Real.exp ((a + b) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsq : 0 ≤ (Real.exp (a / 2) - Real.exp (b / 2)) ^ 2 := sq_nonneg _
  nlinarith [hsq, hp, hq, hpq]

/-- Two-point convexity (midpoint Jensen) for `g(u) = log(1+e^u)`. -/
theorem G_two_point (a b : ℝ) : 2 * G ((a + b) / 2) ≤ G a + G b := by
  unfold G
  have hprod : (1 + Real.exp ((a + b) / 2)) ^ 2 ≤ (1 + Real.exp a) * (1 + Real.exp b) := by
    have h1 := exp_am_gm a b
    have h2 : Real.exp ((a + b) / 2) * Real.exp ((a + b) / 2) = Real.exp (a + b) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (a + b) = Real.exp a * Real.exp b := Real.exp_add a b
    have h4 : 0 ≤ Real.exp ((a + b) / 2) := (Real.exp_pos _).le
    nlinarith [h1, h2, h3, h4]
  have hlog := Real.log_le_log (by positivity : 0 < (1 + Real.exp ((a + b) / 2)) ^ 2) hprod
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)] at hlog
  linarith

/-- `g(u) + g(-u) ≥ 2 log 2`. -/
theorem G_neg_pair (u : ℝ) : 2 * Real.log 2 ≤ G (-u) + G u := by
  have h := G_two_point (-u) u
  have harg : (-u + u) / 2 = 0 := by ring
  rw [harg] at h
  have hG0 : G 0 = Real.log 2 := by unfold G; rw [Real.exp_zero]; norm_num
  rw [hG0] at h
  linarith

/-- The four-point log-sum bound: if `p+q+r+s = 0` then
`g(p)+g(q)+g(r)+g(s) ≥ 4 log 2`. -/
theorem four_point_bound (p q r s : ℝ) (h : p + q + r + s = 0) :
    4 * Real.log 2 ≤ G p + G q + G r + G s := by
  have h1 : 2 * G ((p + s) / 2) ≤ G p + G s := G_two_point p s
  have h2 : 2 * G ((q + r) / 2) ≤ G q + G r := G_two_point q r
  have hqr : (q + r) / 2 = -((p + s) / 2) := by linarith
  rw [hqr] at h2
  have h3 : 2 * Real.log 2 ≤ G (-((p + s) / 2)) + G ((p + s) / 2) :=
    G_neg_pair ((p + s) / 2)
  linarith

theorem zraw_ff (w1 w2 b : ℝ) : zraw w1 w2 b (false, false) = b := by
  simp [zraw, bit01]
theorem zraw_ft (w1 w2 b : ℝ) : zraw w1 w2 b (false, true) = w2 + b := by
  simp [zraw, bit01]
theorem zraw_tf (w1 w2 b : ℝ) : zraw w1 w2 b (true, false) = w1 + b := by
  simp [zraw, bit01]
theorem zraw_tt (w1 w2 b : ℝ) : zraw w1 w2 b (true, true) = w1 + w2 + b := by
  simp [zraw, bit01]

/-- **T4.1.2**: the expected cross-entropy of the raw linear model is always
at least `1` bit, for every choice of weights and bias. -/
theorem lossRaw_ge_one (w1 w2 b : ℝ) : 1 ≤ lossRaw w1 w2 b := by
  unfold lossRaw
  rw [lossOf_eq, zraw_ff, zraw_ft, zraw_tf, zraw_tt]
  have hmain : 4 * Real.log 2 ≤
      G b + G (-(w2 + b)) + G (-(w1 + b)) + G (w1 + w2 + b) := by
    have h := four_point_bound b (-(w2 + b)) (-(w1 + b)) (w1 + w2 + b) (by ring)
    linarith
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.log 2)]
  linarith

/-! ## 3. T4.1.3 — the lifted linear model can drive the cross-entropy below any `ε > 0` -/

theorem zphi_ff (w1 w2 w3 b : ℝ) : zphi w1 w2 w3 b (false, false) = b := by
  simp [zphi, bit01]
theorem zphi_ft (w1 w2 w3 b : ℝ) : zphi w1 w2 w3 b (false, true) = w2 + b := by
  simp [zphi, bit01]
theorem zphi_tf (w1 w2 w3 b : ℝ) : zphi w1 w2 w3 b (true, false) = w1 + b := by
  simp [zphi, bit01]
theorem zphi_tt (w1 w2 w3 b : ℝ) : zphi w1 w2 w3 b (true, true) = w1 + w2 + w3 + b := by
  simp [zphi, bit01]

/-- For every `ε > 0` there is `N` with `log₂(1+e^{-N}) < ε`. -/
theorem exists_logb_exp_neg_lt (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, Real.logb 2 (1 + Real.exp (-(N : ℝ))) < ε := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c := ε * Real.log 2 with hc
  have hcpos : 0 < c := mul_pos hε hlog2
  have hcinv : 0 < 1 / c := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
  have hexp : 1 / c < Real.exp (N : ℝ) := by
    have h1 : (N : ℝ) + 1 ≤ Real.exp (N : ℝ) := Real.add_one_le_exp _
    linarith
  have he : Real.exp (-(N : ℝ)) < c := by
    rw [Real.exp_neg]
    calc (Real.exp (N : ℝ))⁻¹ = 1 / Real.exp (N : ℝ) := by rw [one_div]
      _ < 1 / (1 / c) := one_div_lt_one_div_of_lt hcinv hexp
      _ = c := by field_simp
  have hlog_le : Real.log (1 + Real.exp (-(N : ℝ))) ≤ Real.exp (-(N : ℝ)) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-(N : ℝ)) by positivity)
    linarith
  unfold Real.logb
  refine ⟨N, ?_⟩
  rw [div_lt_iff₀ hlog2]
  linarith

/-- `(a+a+a+a)/(4b) = a/b`. -/
theorem four_G_div (a b : ℝ) : (a + a + a + a) / (4 * b) = a / b := by
  have h : a + a + a + a = 4 * a := by ring
  rw [h, mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]

theorem zphi_spec_ff (N : ℕ) :
    zphi (2 * (N : ℝ)) (2 * (N : ℝ)) (-4 * (N : ℝ)) (-(N : ℝ)) (false, false) = -(N : ℝ) := by
  simp [zphi, bit01]

theorem zphi_spec_ft (N : ℕ) :
    -(zphi (2 * (N : ℝ)) (2 * (N : ℝ)) (-4 * (N : ℝ)) (-(N : ℝ)) (false, true)) = -(N : ℝ) := by
  simp [zphi, bit01]; ring

theorem zphi_spec_tf (N : ℕ) :
    -(zphi (2 * (N : ℝ)) (2 * (N : ℝ)) (-4 * (N : ℝ)) (-(N : ℝ)) (true, false)) = -(N : ℝ) := by
  simp [zphi, bit01]; ring

theorem zphi_spec_tt (N : ℕ) :
    zphi (2 * (N : ℝ)) (2 * (N : ℝ)) (-4 * (N : ℝ)) (-(N : ℝ)) (true, true) = -(N : ℝ) := by
  simp [zphi, bit01]; ring

/-- **T4.1.3**: for every `ε > 0` there are lifted-feature weights with
`L_Φ(w₁,w₂,w₃,b) < ε`.  The explicit family `w₁ = w₂ = 2N`, `w₃ = -4N`, `b = -N`
gives the four scores `-N, N, N, -N`; every per-point cross-entropy term then
equals `log₂(1+e^{-N})`, which can be made smaller than `ε`. -/
theorem lossPhi_lt_of_pos (ε : ℝ) (hε : 0 < ε) :
    ∃ w1 w2 w3 b : ℝ, lossPhi w1 w2 w3 b < ε := by
  obtain ⟨N, hN⟩ := exists_logb_exp_neg_lt ε hε
  refine ⟨2 * (N : ℝ), 2 * (N : ℝ), -4 * (N : ℝ), -(N : ℝ), ?_⟩
  have hval : lossPhi (2 * (N : ℝ)) (2 * (N : ℝ)) (-4 * (N : ℝ)) (-(N : ℝ)) =
      Real.logb 2 (1 + Real.exp (-(N : ℝ))) := by
    unfold lossPhi
    rw [lossOf_eq, zphi_spec_ff, zphi_spec_ft, zphi_spec_tf, zphi_spec_tt]
    simp only [G, Real.logb]
    rw [four_G_div]
  rw [hval]
  exact hN

/-! ## 4. T4.3 — minimal width of a two-layer ReLU network for XOR -/

/-- Auxiliary contradiction: for `u+v = w+z` one cannot have `relu u`, `relu v`
strictly above a threshold `τ` while `relu w`, `relu z` are strictly below it. -/
theorem relu_contradiction (u v w z τ : ℝ) (hsum : u + v = w + z)
    (hu : τ < relu u) (hv : τ < relu v) (hw : relu w < τ) (hz : relu z < τ) : False := by
  have hτ : 0 < τ := by
    have h1 : 0 ≤ relu w := le_max_right w 0
    linarith
  have hu0 : 0 < u := by
    by_contra h
    have hle : u ≤ 0 := not_lt.mp h
    have h' : relu u = 0 := max_eq_right hle
    rw [h'] at hu
    linarith
  have hu' : τ < u := by
    have h' : relu u = u := max_eq_left (le_of_lt hu0)
    rw [h'] at hu
    exact hu
  have hv0 : 0 < v := by
    by_contra h
    have hle : v ≤ 0 := not_lt.mp h
    have h' : relu v = 0 := max_eq_right hle
    rw [h'] at hv
    linarith
  have hv' : τ < v := by
    have h' : relu v = v := max_eq_left (le_of_lt hv0)
    rw [h'] at hv
    exact hv
  have hw' : w < τ := by
    by_cases h : w ≤ 0
    · linarith
    · have hpos : 0 < w := not_le.mp h
      have h' : relu w = w := max_eq_left (le_of_lt hpos)
      rw [h'] at hw
      exact hw
  have hz' : z < τ := by
    by_cases h : z ≤ 0
    · linarith
    · have hpos : 0 < z := not_le.mp h
      have h' : relu z = z := max_eq_left (le_of_lt hpos)
      rw [h'] at hz
      exact hz
  linarith

/-- A single ReLU unit on a score `z` with the XOR symmetry `z₀₀+z₁₁ = z₀₁+z₁₀`
cannot be threshold-separated by an affine output layer. -/
theorem relu_hidden_no_separate (z : Bool × Bool → ℝ)
    (hz : z (false, false) + z (true, true) = z (false, true) + z (true, false))
    (α β : ℝ)
    (hpos : ∀ x, xorY x = true → 0 < α * relu (z x) + β)
    (hneg : ∀ x, xorY x = false → α * relu (z x) + β < 0) : False := by
  have h01 := hpos (false, true) xorY_ft
  have h10 := hpos (true, false) xorY_tf
  have h00 := hneg (false, false) xorY_ff
  have h11 := hneg (true, true) xorY_tt
  rcases lt_trichotomy α 0 with hα | hα | hα
  · have hnegα : (0 : ℝ) < -α := by linarith
    have heq : (-β) / α = β / (-α) := by ring
    have hr01 : relu (z (false, true)) < (-β) / α := by
      rw [heq, lt_div_iff₀ hnegα]
      nlinarith
    have hr10 : relu (z (true, false)) < (-β) / α := by
      rw [heq, lt_div_iff₀ hnegα]
      nlinarith
    have hr00 : (-β) / α < relu (z (false, false)) := by
      rw [heq, div_lt_iff₀ hnegα]
      nlinarith
    have hr11 : (-β) / α < relu (z (true, true)) := by
      rw [heq, div_lt_iff₀ hnegα]
      nlinarith
    exact relu_contradiction (z (false, false)) (z (true, true))
      (z (false, true)) (z (true, false)) ((-β) / α) hz hr00 hr11 hr01 hr10
  · rw [hα] at h01 h00
    simp only [zero_mul, zero_add] at h01 h00
    linarith
  · have hr01 : (-β) / α < relu (z (false, true)) := by
      rw [div_lt_iff₀ hα]
      nlinarith
    have hr10 : (-β) / α < relu (z (true, false)) := by
      rw [div_lt_iff₀ hα]
      nlinarith
    have hr00 : relu (z (false, false)) < (-β) / α := by
      rw [lt_div_iff₀ hα]
      nlinarith
    have hr11 : relu (z (true, true)) < (-β) / α := by
      rw [lt_div_iff₀ hα]
      nlinarith
    exact relu_contradiction (z (false, true)) (z (true, false))
      (z (false, false)) (z (true, true)) ((-β) / α) (by linarith) hr01 hr10 hr00 hr11

/-- **T4.3.1**: one hidden ReLU neuron, followed by an arbitrary affine output
layer, cannot sign-separate XOR: there are no weights with score `> 0` on the
XOR-true points and `< 0` on the XOR-false points. -/
theorem one_hidden_no_separation :
    ¬ ∃ (α β w1 w2 b : ℝ),
      (∀ x : Bool × Bool, xorY x = true → 0 < oneHidden α β w1 w2 b x) ∧
      (∀ x : Bool × Bool, xorY x = false → oneHidden α β w1 w2 b x < 0) := by
  rintro ⟨α, β, w1, w2, b, hpos, hneg⟩
  have hpos' : ∀ x : Bool × Bool, xorY x = true →
      0 < α * relu (w1 * bit01 x.1 + w2 * bit01 x.2 + b) + β := by
    intro x hx
    have h := hpos x hx
    simpa [oneHidden] using h
  have hneg' : ∀ x : Bool × Bool, xorY x = false →
      α * relu (w1 * bit01 x.1 + w2 * bit01 x.2 + b) + β < 0 := by
    intro x hx
    have h := hneg x hx
    simpa [oneHidden] using h
  exact relu_hidden_no_separate (fun x => w1 * bit01 x.1 + w2 * bit01 x.2 + b)
    (by simp [bit01]; ring) α β hpos' hneg'

/-- **T4.3.2**: two hidden ReLU neurons realise XOR exactly:
`ReLU(x₁+x₂) - 2·ReLU(x₁+x₂-1) = x₁ xor x₂` on all four inputs. -/
theorem two_hidden_xor (x : Bool × Bool) :
    relu (bit01 x.1 + bit01 x.2) - 2 * relu (bit01 x.1 + bit01 x.2 - 1) =
      bit01 (xorY x) := by
  rcases x with ⟨b1, b2⟩
  cases b1 <;> cases b2 <;> norm_num [relu, bit01, xorY]

end

end MathlibEnv.Track4a
