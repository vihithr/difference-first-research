import Mathlib
import MathlibEnv.Common

/-!
# Track 3: Walsh–Hadamard Fourier analysis on the Boolean cube

For `n : ℕ` the cube is `F₂^n = Fin n → Bool`, and for `S : Finset (Fin n)`
the Walsh–Hadamard character is

  `χ_S(x) = ∏ i ∈ S, eps (x i)`,  `eps true = -1`, `eps false = 1`,

so that `χ_S(x) = (-1)^{∑_{i ∈ S} x_i}`.  The inner product is
`⟨f, g⟩ = ∑ x, f x * g x` and the Fourier coefficient is
`f̂(S) = 2^{-n} ⟨f, χ_S⟩`.

Main results (T3.1 – T3.5):

* `chi_orthogonal`: `⟨χ_S, χ_T⟩ = 2^n δ(S,T)`.
* `fourier_expansion`: `f x = ∑ S, f̂(S) χ_S(x)`.
* `parseval`: `⟨f, g⟩ = 2^n ∑ S, f̂(S) ĝ(S)`.
* `lowDeg_orthogonal`, `lowDeg_L2_error(_ge)`: the degree-`≤ d` span is orthogonal
  to every `χ_T` with `|T| > d`, and the `L²` approximation error is `≥ 1`.
* `minsky_papert`: no low-degree polynomial separates the parity function.
* `tree_degree_le_depth`, `depth_ge_of_computes_parity`: Fourier degree of a
  decision tree is at most its depth, hence parity needs depth `≥ n`.
* `rwise_indep_iff_spectral_zero`: `r`-wise independence is equivalent to the
  vanishing of all Fourier coefficients of order `1 ≤ |S| ≤ r`.
-/

open Finset
open scoped BigOperators

namespace MathlibEnv.Track3

noncomputable section

/-! ## 0. Characters and the Fourier transform -/

/-- Sign character value on a bit: `eps true = -1`, `eps false = 1`. -/
def eps (b : Bool) : ℝ := if b then -1 else 1

@[simp] theorem eps_true : eps true = -1 := rfl

@[simp] theorem eps_false : eps false = 1 := rfl

theorem eps_mul_self (b : Bool) : eps b * eps b = 1 := by cases b <;> simp

theorem eps_mul_eps (a b : Bool) : eps a * eps b = if a = b then (1 : ℝ) else -1 := by
  cases a <;> cases b <;> simp

/-- Walsh–Hadamard character indexed by a finite set of coordinates. -/
def chi {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if i ∈ S then eps (x i) else 1

/-- The inner product on the function space over `F₂^n`. -/
def innerP {n : ℕ} (f g : (Fin n → Bool) → ℝ) : ℝ := ∑ x, f x * g x

/-- Fourier coefficient `f̂(S) = 2^{-n} ⟨f, χ_S⟩`. -/
def fhat {n : ℕ} (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * innerP f (chi S)

/-! ## 1. Elementary identities -/

theorem chi_empty {n : ℕ} (x : Fin n → Bool) : chi (∅ : Finset (Fin n)) x = 1 := by
  simp [chi]

theorem chi_singleton {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    chi ({i} : Finset (Fin n)) x = eps (x i) := by
  rw [chi, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_singleton]

/-- Coordinate factorization of a sum over the cube. -/
theorem sum_pi_factor {n : ℕ} (g : Fin n → Bool → ℝ) :
    ∑ x : Fin n → Bool, ∏ i : Fin n, g i (x i) = ∏ i : Fin n, ∑ b : Bool, g i b := by
  rw [← Finset.sum_prod_piFinset (s := (Finset.univ : Finset Bool)) (g := g)]
  rw [Fintype.piFinset_univ]

theorem chi_mul_chi {n : ℕ} (S T : Finset (Fin n)) (x : Fin n → Bool) :
    chi S x * chi T x =
      ∏ i : Fin n, (if i ∈ S then eps (x i) else 1) * (if i ∈ T then eps (x i) else 1) := by
  rw [chi, chi, ← Finset.prod_mul_distrib]

theorem fibre {n : ℕ} (S T : Finset (Fin n)) (i : Fin n) :
    (∑ b : Bool, (if i ∈ S then eps b else 1) * (if i ∈ T then eps b else 1)) =
      if i ∈ S ↔ i ∈ T then (2 : ℝ) else 0 := by
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T
  · simp [hS, hT, eps]
    norm_num
  · simp [hS, hT]
  · simp [hS, hT]
  · simp [hS, hT]

theorem prod_two_zero_of {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (H : ∀ i : Fin n, P i) :
    ∏ i : Fin n, (if P i then (2 : ℝ) else 0) = (2 : ℝ) ^ n := by
  have h1 : ∀ i : Fin n, (if P i then (2 : ℝ) else 0) = 2 := fun i => by simp [H i]
  calc ∏ i : Fin n, (if P i then (2 : ℝ) else 0) = ∏ _i : Fin n, (2 : ℝ) :=
        Finset.prod_congr rfl fun i _ => h1 i
    _ = (2 : ℝ) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem prod_two_zero_of_not {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (H : ∃ i : Fin n, ¬ P i) :
    ∏ i : Fin n, (if P i then (2 : ℝ) else 0) = 0 := by
  obtain ⟨i, hi⟩ := H
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Identity `∑ x, ∏ i, (1 + f i)` style factorization over the character index. -/
theorem sum_chi_one_add {n : ℕ} (a : Fin n → ℝ) :
    (∑ S : Finset (Fin n), ∏ i ∈ S, a i) = ∏ i : Fin n, (1 + a i) := by
  rw [← Finset.powerset_univ,
    ← Finset.prod_one_add (s := (Finset.univ : Finset (Fin n))) (f := a)]

/-! ## 2. T3.1: orthogonality, Fourier expansion, Parseval -/

/-- T3.1: Walsh–Hadamard orthogonality `⟨χ_S, χ_T⟩ = 2^n δ(S,T)`. -/
theorem chi_orthogonal {n : ℕ} (S T : Finset (Fin n)) :
    innerP (chi S) (chi T) = if S = T then (2 : ℝ) ^ n else 0 := by
  rw [innerP]
  simp_rw [chi_mul_chi]
  rw [sum_pi_factor (fun i b => (if i ∈ S then eps b else 1) * (if i ∈ T then eps b else 1))]
  simp_rw [fibre]
  by_cases h : S = T
  · subst h
    have h2 : (if S = S then (2 : ℝ) ^ n else 0) = 2 ^ n := by simp
    rw [h2]
    exact prod_two_zero_of (fun i : Fin n => i ∈ S ↔ i ∈ S) (fun _ => Iff.rfl)
  · have hz : (if S = T then (2 : ℝ) ^ n else 0) = 0 := by simp [h]
    rw [hz]
    refine prod_two_zero_of_not (fun i : Fin n => i ∈ S ↔ i ∈ T) ?_
    exact not_forall.mp fun hall => h (Finset.ext_iff.mpr hall)

/-- T3.1 auxiliary: double orthogonality in the character index. -/
theorem sum_chi_mul_chi {n : ℕ} (x y : Fin n → Bool) :
    ∑ S : Finset (Fin n), chi S x * chi S y = if x = y then (2 : ℝ) ^ n else 0 := by
  have h1 : ∀ S : Finset (Fin n), chi S x * chi S y = ∏ i ∈ S, eps (x i) * eps (y i) := by
    intro S
    rw [chi, chi, ← Finset.prod_mul_distrib]
    rw [show (∏ i : Fin n, (if i ∈ S then eps (x i) else 1) * (if i ∈ S then eps (y i) else 1))
          = ∏ i : Fin n, (if i ∈ S then eps (x i) * eps (y i) else 1) from by
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S <;> simp [hi]]
    rw [Finset.prod_ite_mem]
    simp
  simp_rw [h1]
  rw [sum_chi_one_add]
  have h2 : ∀ i : Fin n, (1 + eps (x i) * eps (y i)) = if x i = y i then (2 : ℝ) else 0 := by
    intro i
    rw [eps_mul_eps]
    split_ifs with h
    · norm_num
    · norm_num
  simp_rw [h2]
  by_cases h : x = y
  · subst h
    have h2 : (if x = x then (2 : ℝ) ^ n else 0) = 2 ^ n := by simp
    rw [h2]
    exact prod_two_zero_of (fun i : Fin n => x i = x i) (fun _ => rfl)
  · have hz : (if x = y then (2 : ℝ) ^ n else 0) = 0 := by simp [h]
    rw [hz]
    refine prod_two_zero_of_not (fun i : Fin n => x i = y i) ?_
    exact not_forall.mp fun hall => h (funext hall)

/-- T3.1: Fourier expansion `f x = ∑ S, f̂(S) χ_S(x)`. -/
theorem fourier_expansion {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    f x = ∑ S : Finset (Fin n), fhat f S * chi S x := by
  rw [eq_comm]
  have step : (∑ S : Finset (Fin n), innerP f (chi S) * chi S x)
      = ∑ y : Fin n → Bool, f y * ∑ S : Finset (Fin n), chi S y * chi S x := by
    simp only [innerP]
    rw [show (∑ S : Finset (Fin n), (∑ y : Fin n → Bool, f y * chi S y) * chi S x)
          = ∑ S : Finset (Fin n), ∑ y : Fin n → Bool, (f y * chi S y) * chi S x from by
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_mul]]
    rw [Finset.sum_comm]
    rw [show (∑ y : Fin n → Bool, ∑ S : Finset (Fin n), (f y * chi S y) * chi S x)
          = ∑ y : Fin n → Bool, f y * ∑ S : Finset (Fin n), chi S y * chi S x from by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => by ring]
  have hsum : (∑ y : Fin n → Bool, f y * (if y = x then (2 : ℝ) ^ n else 0))
      = f x * (2 : ℝ) ^ n := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb
      have hz : (if b = x then (2 : ℝ) ^ n else 0) = 0 := by simp [hb]
      rw [hz, mul_zero]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  have h1 : ∀ S : Finset (Fin n), fhat f S * chi S x
      = ((2 : ℝ) ^ n)⁻¹ * (innerP f (chi S) * chi S x) := by
    intro S
    rw [fhat]
    ring
  simp_rw [h1]
  rw [← Finset.mul_sum, step]
  simp_rw [sum_chi_mul_chi]
  rw [hsum]
  have hN : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp

/-- T3.1 auxiliary: `∑ x, χ_S(x) g(x) = 2^n ĝ(S)`. -/
theorem sum_chi_mul_eq {n : ℕ} (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    (∑ x : Fin n → Bool, chi S x * g x) = (2 : ℝ) ^ n * fhat g S := by
  have hN : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  rw [fhat, innerP]
  rw [show (∑ x : Fin n → Bool, chi S x * g x) = ∑ x : Fin n → Bool, g x * chi S x from
    Finset.sum_congr rfl fun x _ => by ring]
  field_simp

/-- T3.1: Parseval identity `⟨f, g⟩ = 2^n ∑ S, f̂(S) ĝ(S)`. -/
theorem parseval {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    innerP f g = (2 : ℝ) ^ n * ∑ S : Finset (Fin n), fhat f S * fhat g S := by
  have h1 : innerP f g
      = ∑ S : Finset (Fin n), fhat f S * (∑ x : Fin n → Bool, chi S x * g x) := by
    simp only [innerP]
    rw [show (∑ x : Fin n → Bool, f x * g x)
          = ∑ x : Fin n → Bool, (∑ S : Finset (Fin n), fhat f S * chi S x) * g x from by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [fourier_expansion f x]]
    rw [show (∑ x : Fin n → Bool, (∑ S : Finset (Fin n), fhat f S * chi S x) * g x)
          = ∑ x : Fin n → Bool, ∑ S : Finset (Fin n), (fhat f S * chi S x) * g x from by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1]
  simp_rw [sum_chi_mul_eq g]
  rw [show (∑ S : Finset (Fin n), fhat f S * ((2 : ℝ) ^ n * fhat g S))
        = (2 : ℝ) ^ n * ∑ S : Finset (Fin n), fhat f S * fhat g S from by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by ring]

/-- T3.1 auxiliary: `∑ x, χ_S(x) = 2^n` when `S = ∅`, and `0` otherwise. -/
theorem sum_chi {n : ℕ} (S : Finset (Fin n)) :
    (∑ x : Fin n → Bool, chi S x) = if S = ∅ then (2 : ℝ) ^ n else 0 := by
  have h := chi_orthogonal (n := n) S ∅
  simpa [innerP, chi_empty] using h

/-! ## 2'. Stable public names for downstream tracks (`walsh`, `fhat`, Parseval) -/

/-- Walsh–Hadamard character `χ_S` (public stable alias of `chi`). -/
abbrev walsh {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ := chi S x

/-- Walsh–Hadamard orthogonality in plain summation form. -/
theorem walsh_orthogonal {n : ℕ} (S T : Finset (Fin n)) :
    (∑ x : Fin n → Bool, walsh S x * walsh T x) = if S = T then (2 : ℝ) ^ n else 0 := by
  simpa [walsh, innerP] using chi_orthogonal S T

/-- Fourier expansion in plain summation form. -/
theorem walsh_expansion {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    f x = ∑ S : Finset (Fin n), fhat f S * walsh S x := by
  simpa [walsh] using fourier_expansion f x

/-- Fourier expansion in `•` (function-space) summation form. -/
theorem fourier_expansion_smul {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    f = ∑ S : Finset (Fin n), fhat f S • walsh S := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, walsh]
  exact fourier_expansion f x

/-- Parseval identity in plain summation form. -/
theorem parseval_sum {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    (∑ x : Fin n → Bool, f x * g x) = (2 : ℝ) ^ n * ∑ S : Finset (Fin n), fhat f S * fhat g S := by
  simpa [innerP] using parseval f g

/-- Parseval identity for `f = g` (square-sum / energy identity). -/
theorem parseval_sq {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    (∑ x : Fin n → Bool, (f x) ^ 2) = (2 : ℝ) ^ n * ∑ S : Finset (Fin n), (fhat f S) ^ 2 := by
  have h := parseval f f
  simpa [innerP, pow_two] using h

/-! ## 3. T3.2: orthogonal blind spot of low-degree subspaces -/

/-- The subspace of characters of degree at most `d`. -/
def lowDeg (n d : ℕ) : Submodule ℝ ((Fin n → Bool) → ℝ) :=
  Submodule.span ℝ (Set.range fun S : {S : Finset (Fin n) // S.card ≤ d} => chi S.1)

/-- T3.2 (part 1): the low-degree subspace is orthogonal to high-degree characters. -/
theorem lowDeg_orthogonal {n d : ℕ} {T : Finset (Fin n)} (hT : d < T.card)
    {h : (Fin n → Bool) → ℝ} (hh : h ∈ lowDeg n d) : innerP h (chi T) = 0 := by
  refine Submodule.span_induction (p := fun x _ => innerP x (chi T) = 0) ?_ ?_ ?_ ?_ hh
  · rintro f ⟨S, rfl⟩
    have hne : S.1 ≠ T := by
      intro hst
      have hc : S.1.card = T.card := by rw [hst]
      omega
    rw [chi_orthogonal]
    have hz : (if S.1 = T then (2 : ℝ) ^ n else 0) = 0 := by simp [hne]
    rw [hz]
  · simp [innerP]
  · intro x y _ _ hpx hpy
    simp only [innerP, Pi.add_apply] at *
    rw [show (∑ i, (x i + y i) * chi T i) = ∑ i, (x i * chi T i) + ∑ i, (y i * chi T i) from by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring]
    rw [hpx, hpy, add_zero]
  · intro c x _ hpx
    simp only [innerP, Pi.smul_apply, smul_eq_mul] at *
    rw [show (∑ i, c * x i * chi T i) = c * ∑ i, x i * chi T i from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring]
    rw [hpx, mul_zero]

/-- T3.2 (part 2): exact `L²` error decomposition. -/
theorem lowDeg_L2_error {n d : ℕ} {T : Finset (Fin n)} (hT : d < T.card)
    {h : (Fin n → Bool) → ℝ} (hh : h ∈ lowDeg n d) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, (h x - chi T x) ^ 2
      = 1 + ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, (h x) ^ 2 := by
  have horth : innerP h (chi T) = 0 := lowDeg_orthogonal hT hh
  have hchi : (∑ x : Fin n → Bool, (chi T x) ^ 2) = (2 : ℝ) ^ n := by
    have h := chi_orthogonal (n := n) T T
    simpa [pow_two, innerP] using h
  have hexp : (∑ x : Fin n → Bool, (h x - chi T x) ^ 2)
      = (∑ x : Fin n → Bool, (h x) ^ 2) - 2 * innerP h (chi T)
        + (2 : ℝ) ^ n := by
    have h1 : ∀ x : Fin n → Bool,
        (h x - chi T x) ^ 2 = (h x) ^ 2 - 2 * (h x * chi T x) + (chi T x) ^ 2 :=
      fun x => by ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hchi]
    rw [show (∑ x : Fin n → Bool, 2 * (h x * chi T x)) = 2 * innerP h (chi T) from by
      rw [innerP, Finset.mul_sum]]
  rw [hexp, horth]
  field_simp
  ring

/-- T3.2 (part 2, `≥ 1` form): the `L²` error of any low-degree approximation is `≥ 1`. -/
theorem lowDeg_L2_error_ge {n d : ℕ} {T : Finset (Fin n)} (hT : d < T.card)
    {h : (Fin n → Bool) → ℝ} (hh : h ∈ lowDeg n d) :
    1 ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, (h x - chi T x) ^ 2 := by
  rw [lowDeg_L2_error hT hh]
  have hnn : 0 ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, (h x) ^ 2 := by
    refine mul_nonneg ?_ ?_
    · positivity
    · exact Finset.sum_nonneg fun x _ => sq_nonneg _
  linarith

/-! ## 4. T3.3: Minsky–Papert non-separability of parity -/

/-- The `n`-bit parity function as a `±1`-valued real function. -/
def parityFun {n : ℕ} (x : Fin n → Bool) : ℝ := ∏ i : Fin n, eps (x i)

theorem chi_univ_eq_parityFun {n : ℕ} :
    chi (Finset.univ : Finset (Fin n)) = parityFun := by
  funext x
  simp [chi, parityFun]

/-- T3.3: Minsky–Papert generalized non-separability of parity.

No function in the span of characters of degree `≤ d` (with `d < n`) can have
strictly the same sign as the parity function `parityFun` on every input. -/
theorem minsky_papert {n d : ℕ} (hd : d < n) {p : (Fin n → Bool) → ℝ}
    (hp : p ∈ lowDeg n d) :
    ¬ (∀ x : Fin n → Bool, 0 < p x * parityFun x) := by
  intro hsep
  have hpos : 0 < innerP p (chi (Finset.univ : Finset (Fin n))) := by
    rw [innerP]
    refine Finset.sum_pos (fun x _ => ?_) Finset.univ_nonempty
    have hx := hsep x
    rwa [← chi_univ_eq_parityFun] at hx
  have hzero : innerP p (chi (Finset.univ : Finset (Fin n))) = 0 := by
    refine lowDeg_orthogonal ?_ hp
    simpa using hd
  exact absurd hzero (ne_of_gt hpos)

/-! ## 5. T3.4: Fourier degree of a decision tree -/


/-- Interpretation of a Boolean leaf value as `0`/`1` in `ℝ`. -/
def bitToReal (b : Bool) : ℝ := if b then 1 else 0

/-- The real-valued function computed by a Boolean decision tree. -/
def treeFun {n : ℕ} (t : MathlibEnv.DTree n Bool) : (Fin n → Bool) → ℝ :=
  fun x => bitToReal (t.eval x)

/-- Symmetric difference of `S` with a singleton `{i}`, in erase/insert form. -/
def shiftC {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : Finset (Fin n) :=
  if i ∈ S then S.erase i else insert i S

theorem shiftC_card {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    S.card ≤ (shiftC S i).card + 1 := by
  unfold shiftC
  split_ifs with h
  · rw [Finset.card_erase_add_one h]
  · rw [Finset.card_insert_of_notMem h]
    omega

theorem eps_chi_shift {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (x : Fin n → Bool) :
    eps (x i) * chi S x = chi (shiftC S i) x := by
  rw [← chi_singleton i x, chi_mul_chi, chi]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hji : j = i
  · subst hji
    by_cases hS : j ∈ S
    · have hmem : j ∉ shiftC S j := by simp [shiftC, hS]
      have hjmem : j ∈ ({j} : Finset (Fin n)) := by simp
      simp [hjmem, hS, hmem, eps_mul_self]
    · have hmem : j ∈ shiftC S j := by simp [shiftC, hS]
      have hjmem : j ∈ ({j} : Finset (Fin n)) := by simp
      simp [hjmem, hS, hmem]
  · have hmem : (j ∈ shiftC S i) ↔ (j ∈ S) := by
      unfold shiftC
      by_cases hS : i ∈ S <;> simp [hS, Finset.mem_erase, Finset.mem_insert, hji]
    have hji' : ¬ (j ∈ ({i} : Finset (Fin n))) := by simpa using hji
    by_cases hj : j ∈ S <;> simp [hji', hj, hmem]

theorem fhat_congr {n : ℕ} {f g : (Fin n → Bool) → ℝ} (h : ∀ x, f x = g x)
    (S : Finset (Fin n)) : fhat f S = fhat g S := by
  simp only [fhat, innerP]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by rw [h x]

theorem fhat_add {n : ℕ} (f g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    fhat (f + g) S = fhat f S + fhat g S := by
  simp only [fhat, innerP, Pi.add_apply]
  rw [show (∑ x : Fin n → Bool, (f x + g x) * chi S x)
        = (∑ x : Fin n → Bool, f x * chi S x) + ∑ x : Fin n → Bool, g x * chi S x from by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring]
  ring

theorem fhat_sub {n : ℕ} (f g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    fhat (f - g) S = fhat f S - fhat g S := by
  simp only [fhat, innerP, Pi.sub_apply]
  rw [show (∑ x : Fin n → Bool, (f x - g x) * chi S x)
        = (∑ x : Fin n → Bool, f x * chi S x) - ∑ x : Fin n → Bool, g x * chi S x from by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring]
  ring

theorem fhat_smul {n : ℕ} (c : ℝ) (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    fhat (c • f) S = c * fhat f S := by
  simp only [fhat, innerP, Pi.smul_apply, smul_eq_mul]
  rw [show (∑ x : Fin n → Bool, c * f x * chi S x) = c * ∑ x : Fin n → Bool, f x * chi S x from by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring]
  ring

theorem fhat_eps_mul {n : ℕ} (i : Fin n) (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    fhat (fun x => eps (x i) * g x) S = fhat g (shiftC S i) := by
  simp only [fhat, innerP]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show eps (x i) * g x * chi S x = g x * (eps (x i) * chi S x) from by ring, eps_chi_shift]

/-- Decomposition of the function computed by a node into the two child functions. -/
theorem treeFun_node {n : ℕ} (i : Fin n) (t0 t1 : MathlibEnv.DTree n Bool) :
    treeFun (MathlibEnv.DTree.node i t0 t1)
      = (1 / 2 : ℝ) • (treeFun t0 + treeFun t1)
        + (1 / 2 : ℝ) • (fun x => eps (x i) * (treeFun t0 - treeFun t1) x) := by
  funext x
  cases h0 : t0.eval x <;> cases h1 : t1.eval x <;> by_cases h : x i <;>
    simp [treeFun, bitToReal, h0, h1, h] <;> norm_num

/-- T3.4: the Fourier degree of a decision tree is at most its depth. -/
theorem tree_degree_le_depth {n : ℕ} (t : MathlibEnv.DTree n Bool) :
    ∀ S : Finset (Fin n), t.depth < S.card → fhat (treeFun t) S = 0 := by
  induction t with
  | leaf v =>
    intro S hS
    have hne : S ≠ ∅ := by
      intro h
      rw [h] at hS
      simp at hS
    rw [fhat, innerP]
    have hb : (∑ x : Fin n → Bool, treeFun (MathlibEnv.DTree.leaf v) x * chi S x)
        = bitToReal v * ∑ x : Fin n → Bool, chi S x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by simp [treeFun]
    rw [hb, sum_chi]
    simp [hne]
  | node i t0 t1 ih0 ih1 =>
    intro S hS
    have hS' : 1 + max t0.depth t1.depth < S.card := by simpa using hS
    have hc : S.card ≤ (shiftC S i).card + 1 := shiftC_card S i
    have h0 : fhat (treeFun t0) S = 0 := by
      refine ih0 S ?_
      have := le_max_left t0.depth t1.depth
      omega
    have h1 : fhat (treeFun t1) S = 0 := by
      refine ih1 S ?_
      have := le_max_right t0.depth t1.depth
      omega
    have h0' : fhat (treeFun t0) (shiftC S i) = 0 := by
      refine ih0 (shiftC S i) ?_
      have := le_max_left t0.depth t1.depth
      omega
    have h1' : fhat (treeFun t1) (shiftC S i) = 0 := by
      refine ih1 (shiftC S i) ?_
      have := le_max_right t0.depth t1.depth
      omega
    rw [treeFun_node]
    simp only [fhat_add, fhat_smul, fhat_sub, fhat_eps_mul, h0, h1, h0', h1']
    norm_num

/-- Signed (`±1`) real-valued function computed by a Boolean decision tree: `eps (t.eval x)`. -/
def treeSignFun {n : ℕ} (t : MathlibEnv.DTree n Bool) : (Fin n → Bool) → ℝ :=
  fun x => eps (t.eval x)

theorem treeSignFun_eq {n : ℕ} (t : MathlibEnv.DTree n Bool) :
    treeSignFun t = (fun _ => (1 : ℝ)) - (2 : ℝ) • treeFun t := by
  funext x
  cases h : t.eval x <;> simp [treeSignFun, treeFun, bitToReal, eps, h] <;> norm_num

theorem fhat_const_zero {n : ℕ} (c : ℝ) {S : Finset (Fin n)} (hS : S ≠ ∅) :
    fhat (fun _ : Fin n → Bool => c) S = 0 := by
  rw [fhat, innerP]
  have hsum : (∑ x : Fin n → Bool, c * chi S x) = c * ∑ x : Fin n → Bool, chi S x := by
    rw [Finset.mul_sum]
  rw [hsum, sum_chi, if_neg hS]
  ring

/-- T3.4 (signed `±1` version): the Fourier degree of `treeSignFun t` is at most `t.depth`. -/
theorem treeSignFun_degree_le_depth {n : ℕ} (t : MathlibEnv.DTree n Bool) :
    ∀ S : Finset (Fin n), t.depth < S.card → fhat (treeSignFun t) S = 0 := by
  intro S hS
  have hne : S ≠ ∅ := by
    intro h
    rw [h] at hS
    simp at hS
  rw [treeSignFun_eq, fhat_sub, fhat_smul, fhat_const_zero 1 hne, tree_degree_le_depth t S hS]
  ring

/-- T3.4 corollary (non-vacuous `±1` version): any decision tree computing `parityFun`
via signed outputs `eps (t.eval x) = parityFun x` has depth `≥ n`. -/
theorem depth_ge_of_computes_parity {n : ℕ} (t : MathlibEnv.DTree n Bool)
    (ht : ∀ x : Fin n → Bool, eps (t.eval x) = parityFun x) : n ≤ t.depth := by
  by_contra h
  have hlt : t.depth < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hzero := treeSignFun_degree_le_depth t Finset.univ hlt
  have hfun : treeSignFun t = chi (Finset.univ : Finset (Fin n)) := by
    funext x
    rw [treeSignFun, ht x, chi_univ_eq_parityFun]
  rw [hfun] at hzero
  have heq : fhat (chi (Finset.univ : Finset (Fin n))) (Finset.univ) = 1 := by
    rw [fhat, chi_orthogonal]
    simp
  rw [heq] at hzero
  exact one_ne_zero hzero

/-- Non-vacuity witness for `depth_ge_of_computes_parity` at `n = 2`. -/
theorem exists_parity_tree_two :
    ∃ t : MathlibEnv.DTree 2 Bool, ∀ x : Fin 2 → Bool, eps (t.eval x) = parityFun x := by
  refine ⟨.node 0 (.node 1 (.leaf false) (.leaf true)) (.node 1 (.leaf true) (.leaf false)), ?_⟩
  intro x
  have h01 : parityFun x = eps (x 0) * eps (x 1) := by
    simp [parityFun, Fin.prod_univ_two]
  rw [h01]
  cases h0 : x 0 <;> cases h1 : x 1 <;> simp [MathlibEnv.DTree.eval, eps, h0, h1]

/-! ## 6. T3.5: `r`-wise independence via spectral vanishing -/

/-- Coordinate factorization, for an arbitrary finite index type. -/
theorem sum_pi_factor_gen {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → Bool → ℝ) :
    ∑ x : ι → Bool, ∏ i : ι, g i (x i) = ∏ i : ι, ∑ b : Bool, g i b := by
  rw [← Finset.sum_prod_piFinset (s := (Finset.univ : Finset Bool)) (g := g)]
  rw [Fintype.piFinset_univ]

theorem eps_sum_bool : (∑ b : Bool, eps b) = 0 := by
  rw [Fintype.sum_bool]
  simp [eps]

theorem chi_eq_prod {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    chi S x = ∏ i ∈ S, eps (x i) := by
  rw [chi, Finset.prod_ite_mem]
  simp

theorem ite_of {c : Prop} [Decidable c] {v : ℝ} (h : c) : (if c then v else 0) = v :=
  ite_eq_left h

theorem ite_of_not {c : Prop} [Decidable c] {v : ℝ} (h : ¬ c) : (if c then v else 0) = 0 :=
  ite_eq_right h

/-- Extend an assignment on the coordinates in `S` to the full cube. -/
def liftAssign {n : ℕ} (S : Finset (Fin n)) (a : ↥S → Bool) : Fin n → Bool :=
  fun i => if h : i ∈ S then a ⟨i, h⟩ else false

theorem liftAssign_agree {n : ℕ} (S : Finset (Fin n)) (a : ↥S → Bool) {i : Fin n}
    (hi : i ∈ S) : liftAssign S a i = a ⟨i, hi⟩ := by
  simp [liftAssign, hi]

/-- Character value at a lifted assignment equals the product of signs. -/
theorem chi_lift {n : ℕ} (S : Finset (Fin n)) (a : ↥S → Bool) :
    chi S (liftAssign S a) = ∏ i : ↥S, eps (a i) := by
  rw [chi_eq_prod, ← Finset.prod_attach (s := S) (f := fun i => eps (liftAssign S a i))]
  rw [Finset.prod_coe_sort_eq_attach (s := S) (f := fun i : ↥S => eps (a i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [liftAssign, i.2]

/-- Sum of a nontrivial character over all assignments of a nonempty coordinate set. -/
theorem sum_assign_eps_eq_zero {n : ℕ} {S : Finset (Fin n)} (hS : 1 ≤ S.card) :
    (∑ a : ↥S → Bool, ∏ i : ↥S, eps (a i)) = 0 := by
  rw [sum_pi_factor_gen (g := fun (_ : ↥S) (b : Bool) => eps b)]
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hS
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨i₀, hi₀⟩ : ↥S)) eps_sum_bool

/-- Marginal mass of the cylinder `{x | x = a on S}`. -/
def margP {n : ℕ} (P : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) (a : ↥S → Bool) : ℝ :=
  ∑ x : Fin n → Bool, if (∀ i : ↥S, x i = a i) then P x else 0

/-- `P` has uniform marginals on every coordinate set of size at most `r`. -/
def rwiseUniform {n : ℕ} (P : (Fin n → Bool) → ℝ) (r : ℕ) : Prop :=
  ∀ (S : Finset (Fin n)), S.card ≤ r → ∀ a : ↥S → Bool, margP P S a = ((2 : ℝ) ^ S.card)⁻¹

/-- Per-coordinate: a Boolean indicator is the corresponding sign average. -/
theorem indicator_eq_half (p q : Bool) :
    (if p = q then (1 : ℝ) else 0) = (1 + eps p * eps q) / 2 := by
  cases p <;> cases q <;> norm_num [eps]

/-- Pointwise: the cylinder indicator is a product of per-coordinate sign averages. -/
theorem cylinder_factor {n : ℕ} (S : Finset (Fin n)) (a : ↥S → Bool) (x : Fin n → Bool) :
    (if (∀ i : ↥S, x i = a i) then (1 : ℝ) else 0)
      = ∏ i : ↥S, (1 + eps (a i) * eps (x i)) / 2 := by
  rw [show (if (∀ i : ↥S, x i = a i) then (1 : ℝ) else 0)
        = ∏ i : ↥S, (if x i = a i then (1 : ℝ) else 0) from by
    rw [Finset.prod_boole (p := fun i : ↥S => x i = a i)]
    simp]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [indicator_eq_half (x i) (a i)]
  ring

/-- The product over the subtype `↥S` rewritten as a product over `S`. -/
theorem prod_subtype_shift {n : ℕ} (S : Finset (Fin n)) (a : ↥S → Bool) (x : Fin n → Bool) :
    (∏ i : ↥S, (1 + eps (a i) * eps (x i)) / 2)
      = ∏ i ∈ S, (1 + eps (liftAssign S a i) * eps (x i)) / 2 := by
  rw [Finset.prod_coe_sort_eq_attach (s := S)
    (f := fun i : ↥S => (1 + eps (a i) * eps (x i)) / 2)]
  rw [← Finset.prod_attach (s := S)
    (f := fun i : Fin n => (1 + eps (liftAssign S a i) * eps (x i)) / 2)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [liftAssign, i.2]

/-- Expansion of the cylinder indicator in the Walsh basis. -/
theorem cylinder_expand {n : ℕ} (S : Finset (Fin n)) (a : ↥S → Bool) (x : Fin n → Bool) :
    (if (∀ i : ↥S, x i = a i) then (1 : ℝ) else 0)
      = ((2 : ℝ) ^ S.card)⁻¹ * ∑ T ∈ S.powerset,
          (∏ i ∈ T, eps (liftAssign S a i)) * chi T x := by
  have hstep : (∏ i ∈ S, (1 + eps (liftAssign S a i) * eps (x i)))
      = ∑ T ∈ S.powerset, ∏ i ∈ T, eps (liftAssign S a i) * eps (x i) := by
    rw [Finset.prod_one_add]
  calc (if (∀ i : ↥S, x i = a i) then (1 : ℝ) else 0)
      = ∏ i : ↥S, (1 + eps (a i) * eps (x i)) / 2 := cylinder_factor S a x
    _ = ∏ i ∈ S, (1 + eps (liftAssign S a i) * eps (x i)) / 2 := prod_subtype_shift S a x
    _ = (∏ i ∈ S, (1 + eps (liftAssign S a i) * eps (x i))) / (2 : ℝ) ^ S.card := by
        rw [Finset.prod_div_distrib, Finset.prod_const]
    _ = ((2 : ℝ) ^ S.card)⁻¹ * ∑ T ∈ S.powerset,
          (∏ i ∈ T, eps (liftAssign S a i) * eps (x i)) := by
        rw [hstep, div_eq_inv_mul]
    _ = ((2 : ℝ) ^ S.card)⁻¹ * ∑ T ∈ S.powerset,
          (∏ i ∈ T, eps (liftAssign S a i)) * chi T x := by
        congr 1
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Finset.prod_mul_distrib, chi_eq_prod]

/-- Grouping a sum over the cube by the restriction of `x` to `S`. -/
theorem marg_group {n : ℕ} (P : (Fin n → Bool) → ℝ) (S : Finset (Fin n))
    (f : (Fin n → Bool) → ℝ) (hf : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) :
    (∑ x : Fin n → Bool, P x * f x) = ∑ a : ↥S → Bool, margP P S a * f (liftAssign S a) := by
  have hmain : (∑ a : ↥S → Bool, margP P S a * f (liftAssign S a))
      = ∑ x : Fin n → Bool, P x * f x := by
    simp only [margP]
    rw [show (∑ a : ↥S → Bool, (∑ x : Fin n → Bool,
          (if (∀ i : ↥S, x i = a i) then P x else 0)) * f (liftAssign S a))
        = ∑ a : ↥S → Bool, ∑ x : Fin n → Bool,
          (if (∀ i : ↥S, x i = a i) then P x else 0) * f (liftAssign S a) from by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : ∀ b ∈ (Finset.univ : Finset (↥S → Bool)), b ≠ (fun i : ↥S => x i) →
        ((if (∀ i : ↥S, x i = b i) then P x else 0) * f (liftAssign S b)) = 0 := by
      intro b _ hb
      have hcond : ¬ (∀ i : ↥S, x i = b i) := by
        intro hc
        exact hb (funext fun i => (hc i).symm)
      rw [ite_of_not hcond, zero_mul]
    have h2 : (fun i : ↥S => x i) ∉ (Finset.univ : Finset (↥S → Bool)) →
        ((if (∀ i : ↥S, x i = (fun i : ↥S => x i) i) then P x else 0)
          * f (liftAssign S (fun i : ↥S => x i))) = 0 := by
      intro hmem
      exact absurd (Finset.mem_univ _) hmem
    rw [Finset.sum_eq_single (fun i : ↥S => x i) h1 h2]
    have hlift : f (liftAssign S (fun i : ↥S => x i)) = f x := by
      refine hf _ _ fun i hi => ?_
      rw [liftAssign_agree S _ hi]
    rw [hlift, ite_of (fun i => rfl)]
  exact hmain.symm

/-- Auxiliary: `∑ x, P x * χ_T(x) = 2^n * P̂(T)`. -/
theorem sum_P_mul_chi {n : ℕ} (P : (Fin n → Bool) → ℝ) (T : Finset (Fin n)) :
    (∑ x : Fin n → Bool, P x * chi T x) = (2 : ℝ) ^ n * fhat P T := by
  rw [fhat, innerP]
  rw [show (∑ x : Fin n → Bool, P x * chi T x)
        = ∑ x : Fin n → Bool, chi T x * P x from
    Finset.sum_congr rfl fun x _ => by ring]
  have hN : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp

/-- T3.5 (⟸): spectral vanishing of orders `1 ≤ |T| ≤ r` implies uniform `≤ r`-marginals. -/
theorem spectral_implies_rwiseUniform {n r : ℕ} (P : (Fin n → Bool) → ℝ)
    (hP : MathlibEnv.IsPMF P)
    (hspec : ∀ T : Finset (Fin n), 1 ≤ T.card → T.card ≤ r → fhat P T = 0) :
    rwiseUniform P r := by
  intro S hS a
  have hPchi : ∀ T : Finset (Fin n), T ⊆ S → T ≠ ∅ → (∑ x : Fin n → Bool, P x * chi T x) = 0 := by
    intro T hTS hne
    have h1 : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have h2 : T.card ≤ r := le_trans (Finset.card_le_card hTS) hS
    rw [sum_P_mul_chi, hspec T h1 h2, mul_zero]
  have hsurvive :
      (∑ T ∈ S.powerset, (∏ i ∈ T, eps (liftAssign S a i))
        * ∑ x : Fin n → Bool, P x * chi T x) = 1 := by
    have hmem : (∅ : Finset (Fin n)) ∈ S.powerset := by simp
    have herase : (∑ T ∈ S.powerset.erase (∅ : Finset (Fin n)),
        (∏ i ∈ T, eps (liftAssign S a i)) * ∑ x : Fin n → Bool, P x * chi T x) = 0 := by
      refine Finset.sum_eq_zero fun T hT => ?_
      obtain ⟨hne, hTm⟩ := Finset.mem_erase.mp hT
      have hTS : T ⊆ S := Finset.mem_powerset.mp hTm
      rw [hPchi T hTS hne, mul_zero]
    rw [← Finset.insert_erase hmem, Finset.sum_insert (Finset.notMem_erase _ _), herase, add_zero]
    rw [Finset.prod_empty, one_mul]
    rw [show (∑ x : Fin n → Bool, P x * chi (∅ : Finset (Fin n)) x) = ∑ x : Fin n → Bool, P x from by
      refine Finset.sum_congr rfl fun x _ => by rw [chi_empty, mul_one]]
    exact hP.sum_eq_one
  have hthrice : ∀ x : Fin n → Bool,
      P x * (if (∀ i : ↥S, x i = a i) then (1 : ℝ) else 0)
        = P x * (((2 : ℝ) ^ S.card)⁻¹ * ∑ T ∈ S.powerset,
            (∏ i ∈ T, eps (liftAssign S a i)) * chi T x) := by
    intro x
    rw [cylinder_expand S a x]
  have hstep : (∑ x : Fin n → Bool, P x * (((2 : ℝ) ^ S.card)⁻¹
        * ∑ T ∈ S.powerset, (∏ i ∈ T, eps (liftAssign S a i)) * chi T x))
      = ((2 : ℝ) ^ S.card)⁻¹ * ∑ T ∈ S.powerset,
          (∏ i ∈ T, eps (liftAssign S a i)) * ∑ x : Fin n → Bool, P x * chi T x := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun x _ => ?_
    ring
  calc margP P S a
      = ∑ x : Fin n → Bool, P x * (if (∀ i : ↥S, x i = a i) then (1 : ℝ) else 0) := by
        simp only [margP]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h : ∀ i : ↥S, x i = a i
        · rw [ite_of h, ite_of h]; ring
        · rw [ite_of_not h, ite_of_not h]; ring
    _ = ∑ x : Fin n → Bool, P x * (((2 : ℝ) ^ S.card)⁻¹ * ∑ T ∈ S.powerset,
          (∏ i ∈ T, eps (liftAssign S a i)) * chi T x) :=
        Finset.sum_congr rfl fun x _ => hthrice x
    _ = ((2 : ℝ) ^ S.card)⁻¹ * ∑ T ∈ S.powerset,
          (∏ i ∈ T, eps (liftAssign S a i)) * ∑ x : Fin n → Bool, P x * chi T x := hstep
    _ = ((2 : ℝ) ^ S.card)⁻¹ * 1 := by rw [hsurvive]
    _ = ((2 : ℝ) ^ S.card)⁻¹ := by ring

/-- T3.5 (⟹): uniform `≤ r`-marginals force all Fourier coefficients of order
`1 ≤ |T| ≤ r` to vanish. -/
theorem rwiseUniform_implies_spectral {n r : ℕ} (P : (Fin n → Bool) → ℝ)
    (h : rwiseUniform P r) :
    ∀ T : Finset (Fin n), 1 ≤ T.card → T.card ≤ r → fhat P T = 0 := by
  intro T h1 hr
  have hf : ∀ x y : Fin n → Bool, (∀ i ∈ T, x i = y i) → chi T x = chi T y := by
    intro x y hxy
    rw [chi_eq_prod, chi_eq_prod]
    exact Finset.prod_congr rfl fun i hi => by rw [hxy i hi]
  rw [fhat, innerP, marg_group P T (chi T) hf]
  have huni : ∀ a : ↥T → Bool, margP P T a = ((2 : ℝ) ^ T.card)⁻¹ := fun a => h T hr a
  simp_rw [huni, chi_lift]
  rw [← Finset.mul_sum, sum_assign_eps_eq_zero h1]
  simp

/-- T3.5: `r`-wise independence is equivalent to vanishing of all Fourier coefficients
of order `1 ≤ |S| ≤ r`. -/
theorem rwise_indep_iff_spectral_zero {n r : ℕ} (P : (Fin n → Bool) → ℝ)
    (hP : MathlibEnv.IsPMF P) :
    rwiseUniform P r ↔ ∀ T : Finset (Fin n), 1 ≤ T.card → T.card ≤ r → fhat P T = 0 :=
  ⟨rwiseUniform_implies_spectral P, spectral_implies_rwiseUniform P hP⟩

end

end MathlibEnv.Track3
