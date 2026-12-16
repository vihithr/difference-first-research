import MathlibEnv.Common
import MathlibEnv.Track3_Fourier

/-
# MathlibEnv.Track6c_RankInfluence

Track 6 continuation, part c: the two frontier items T6.5 and T6.6.

## T6.5  Depth collapse and rank bottleneck of pure linear networks

* `netEval`, `netMatrix`: an `L`-layer pure linear network (no biases) with width profile
  `nw : ℕ → ℕ` and layer weights `W l : Matrix (Fin (nw (l+1))) (Fin (nw l)) ℝ`, together
  with the collapsed single matrix `W_L ⋯ W_1`.
* `netEval_eq_netMatrix`: for every depth `L` and every input `x`, evaluating layer by layer
  equals one application of the collapsed matrix (T6.5(1)).
* `netMatrix_rank_le_min`: the rank of the collapsed matrix is at most the minimum of the
  layer ranks (T6.5(2)), via the core inequality `rank (A * B) ≤ min (rank A) (rank B)`.
* `affine_not_signSeparates_parity` and `deep_linear_net_not_signSeparates_parity`:
  for `n ≥ 2`, no affine function and hence no coordinate read-out of a pure linear network
  of any depth and width can sign-separate the `n`-bit parity function (T6.5(3)).
  This reuses the Minsky–Papert theorem `MathlibEnv.Track3.minsky_papert`; the only new
  ingredient is that every affine Boolean-cube function lies in the span of the characters
  of degree `≤ 1`.

## T6.6  Coordinate influence and the Fourier spectrum

With the Walsh characters `χ_S` and Fourier coefficients `f̂(S)` of `MathlibEnv.Track3`
(so that `χ_S(x) = ∏_{i ∈ S} (-1)^{x_i}` and `f = ∑_S f̂(S) χ_S`):

* `chi_flip`: flipping one coordinate negates `χ_S` exactly when the coordinate lies in `S`.
* `diff_walsh_expansion`: the finite difference of `f` in direction `i` is
  `-2 ∑_{S ∋ i} f̂(S) χ_S`.
* `walsh_combo_sq_sum`: the `L²` energy of a finite character combination is
  `2^n ∑_S c_S²`.
* `influence`, `totalInfluence`: the coordinate influence with the normalisation
  `Inf_i(f) = 2^{-n} ∑_x (f(x^{⊕i}) - f(x))²` and its sum over coordinates.
* `influence_eq_four_mul_sum_fhat_sq`, `totalInfluence_eq_four_mul_sum_card_mul_fhat_sq`:
  exact spectral formulas.  Note the constant: with the difference `f(x^{⊕i}) - f(x)`
  (not halved) the influence of the literature appears with a factor `4`, i.e.
  `Inf_i(f) = 4 ∑_{S ∋ i} f̂(S)²` and `I[f] = 4 ∑_S |S| f̂(S)²`.  Consequently the
  standard normalised influence `Inf_i(f)/4` is exactly `∑_{S ∋ i} f̂(S)²`
  (`influence_div_four_eq_sum_fhat_sq`) and `I[f]/4 = ∑_S |S| f̂(S)²`
  (`totalInfluence_div_four_eq_sum_card_mul_fhat_sq`).

Everything is stated for an arbitrary number of bits `n` and an arbitrary real-valued
function `f` on the cube.
-/

open Finset
open scoped BigOperators
open scoped Matrix

namespace MathlibEnv.Track6c

noncomputable section

set_option maxHeartbeats 1600000

/-! ## Part A. T6.5: depth collapse of pure linear networks -/

section LinearNet

-- Width profile of a layered linear network: layer `l` maps `ℝ^{nw l}` to `ℝ^{nw (l+1)}`.
variable (nw : ℕ → ℕ)

/-- Layer-by-layer evaluation of an `L`-layer pure linear network (no biases). -/
def netEval (W : (l : ℕ) → Matrix (Fin (nw (l+1))) (Fin (nw l)) ℝ) :
    (L : ℕ) → (Fin (nw 0) → ℝ) → (Fin (nw L) → ℝ)
  | 0, x => x
  | L + 1, x => W L *ᵥ netEval W L x

/-- The collapsed single matrix `W_L * ⋯ * W_1` of the network. -/
def netMatrix (W : (l : ℕ) → Matrix (Fin (nw (l+1))) (Fin (nw l)) ℝ) :
    (L : ℕ) → Matrix (Fin (nw L)) (Fin (nw 0)) ℝ
  | 0 => (1 : Matrix (Fin (nw 0)) (Fin (nw 0)) ℝ)
  | L + 1 => W L * netMatrix W L

theorem netEval_zero (W : (l : ℕ) → Matrix (Fin (nw (l+1))) (Fin (nw l)) ℝ)
    (x : Fin (nw 0) → ℝ) : netEval nw W 0 x = x := rfl

theorem netEval_succ (W : (l : ℕ) → Matrix (Fin (nw (l+1))) (Fin (nw l)) ℝ)
    (L : ℕ) (x : Fin (nw 0) → ℝ) :
    netEval nw W (L + 1) x = W L *ᵥ netEval nw W L x := rfl

theorem netMatrix_zero (W : (l : ℕ) → Matrix (Fin (nw (l+1))) (Fin (nw l)) ℝ) :
    netMatrix nw W 0 = (1 : Matrix (Fin (nw 0)) (Fin (nw 0)) ℝ) := rfl

theorem netMatrix_succ (W : (l : ℕ) → Matrix (Fin (nw (l+1))) (Fin (nw l)) ℝ)
    (L : ℕ) : netMatrix nw W (L + 1) = W L * netMatrix nw W L := rfl

/-- T6.5(1): an `L`-layer pure linear network is one application of the collapsed matrix.

For every input `x : ℝ^{nw 0}`, evaluating the layers one after another gives exactly
`(W_L * ⋯ * W_1) *ᵥ x`; the proof is induction on `L` with associativity of matrix
multiplication (`Matrix.mulVec_mulVec`). -/
theorem netEval_eq_netMatrix (W : (l : ℕ) → Matrix (Fin (nw (l+1))) (Fin (nw l)) ℝ) :
    ∀ (L : ℕ) (x : Fin (nw 0) → ℝ), netEval nw W L x = netMatrix nw W L *ᵥ x := by
  intro L
  induction L with
  | zero =>
    intro x
    rw [netEval_zero, netMatrix_zero, Matrix.one_mulVec]
  | succ L ih =>
    intro x
    calc netEval nw W (L + 1) x
        = W L *ᵥ netEval nw W L x := netEval_succ nw W L x
      _ = W L *ᵥ (netMatrix nw W L *ᵥ x) := by rw [ih x]
      _ = (W L * netMatrix nw W L) *ᵥ x := Matrix.mulVec_mulVec x (W L) (netMatrix nw W L)
      _ = netMatrix nw W (L + 1) *ᵥ x := by rw [netMatrix_succ]

/-- T6.5(1) corollary: the collapsed network is additive, i.e. a genuine linear map. -/
theorem netEval_add (W : (l : ℕ) → Matrix (Fin (nw (l+1))) (Fin (nw l)) ℝ)
    (L : ℕ) (x y : Fin (nw 0) → ℝ) :
    netEval nw W L (x + y) = netEval nw W L x + netEval nw W L y := by
  rw [netEval_eq_netMatrix, netEval_eq_netMatrix, netEval_eq_netMatrix, Matrix.mulVec_add]

/-- T6.5(1) corollary: the collapsed network is homogeneous. -/
theorem netEval_smul (W : (l : ℕ) → Matrix (Fin (nw (l+1))) (Fin (nw l)) ℝ)
    (L : ℕ) (c : ℝ) (x : Fin (nw 0) → ℝ) :
    netEval nw W L (c • x) = c • netEval nw W L x := by
  rw [netEval_eq_netMatrix, netEval_eq_netMatrix, Matrix.mulVec_smul]

/-- T6.5(2) core rank inequality: `rank (A * B) ≤ min (rank A) (rank B)`. -/
theorem rank_mul_le_min {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) : (A * B).rank ≤ min A.rank B.rank :=
  Matrix.rank_mul_le A B

/-- T6.5(2): every individual layer rank bounds the rank of the collapsed network. -/
theorem netMatrix_rank_le (W : (l : ℕ) → Matrix (Fin (nw (l+1))) (Fin (nw l)) ℝ) :
    ∀ (L l : ℕ), l < L → (netMatrix nw W L).rank ≤ (W l).rank := by
  intro L
  induction L with
  | zero =>
    intro l hl
    omega
  | succ L ih =>
    intro l hl
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hl) with hlt | heq
    · have h1 : (netMatrix nw W (L + 1)).rank ≤ (netMatrix nw W L).rank := by
        rw [netMatrix_succ]
        exact Matrix.rank_mul_le_right (W L) (netMatrix nw W L)
      exact le_trans h1 (ih l hlt)
    · rw [heq, netMatrix_succ]
      exact Matrix.rank_mul_le_left (W L) (netMatrix nw W L)

/-- T6.5(2) rank bottleneck: the collapsed network rank is at most the minimum layer rank. -/
theorem netMatrix_rank_le_min (W : (l : ℕ) → Matrix (Fin (nw (l+1))) (Fin (nw l)) ℝ)
    {L : ℕ} (hL : 0 < L) :
    (netMatrix nw W L).rank ≤
      ((Finset.univ : Finset (Fin L)).image (fun l : Fin L => (W (l : ℕ)).rank)).min'
        ⟨(W 0).rank, Finset.mem_image.mpr ⟨(⟨0, hL⟩ : Fin L), Finset.mem_univ _, rfl⟩⟩ := by
  have hsne : ((Finset.univ : Finset (Fin L)).image (fun l : Fin L => (W (l : ℕ)).rank)).Nonempty :=
    ⟨(W 0).rank, Finset.mem_image.mpr ⟨(⟨0, hL⟩ : Fin L), Finset.mem_univ _, rfl⟩⟩
  obtain ⟨l, -, hl⟩ := Finset.mem_image.mp (Finset.min'_mem _ hsne)
  rw [← hl]
  exact netMatrix_rank_le nw W L l.1 l.2

end LinearNet

/-! ### T6.5(3): parity cannot be sign-separated by a pure linear network -/

/-- Sign separation: `p` has at every input the same strict sign as `g`. -/
def SignSeparates {n : ℕ} (p g : (Fin n → Bool) → ℝ) : Prop :=
  ∀ x : Fin n → Bool, (0 < p x ∧ 0 < g x) ∨ (p x < 0 ∧ g x < 0)

/-- If `p` sign-separates `g`, every pointwise product is strictly positive. -/
theorem signSeparates_mul_pos {n : ℕ} {p g : (Fin n → Bool) → ℝ}
    (h : SignSeparates p g) (x : Fin n → Bool) : 0 < p x * g x := by
  rcases h x with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mul_pos h1 h2
  · exact mul_pos_of_neg_of_neg h1 h2

/-- Affine functions on the Boolean cube: `p x = d + ∑ i c_i x_i` with bits read as `0/1`. -/
def IsAffine {n : ℕ} (p : (Fin n → Bool) → ℝ) : Prop :=
  ∃ (d : ℝ) (c : Fin n → ℝ), ∀ x, p x = d + ∑ i : Fin n, c i * MathlibEnv.Track3.bitToReal (x i)

/-- Every affine Boolean-cube function is a linear combination of the characters of
degree at most one (the empty set and the singletons). -/
theorem isAffine_mem_lowDeg {n : ℕ} {p : (Fin n → Bool) → ℝ} (hp : IsAffine p) :
    p ∈ MathlibEnv.Track3.lowDeg n 1 := by
  obtain ⟨d, c, hc⟩ := hp
  have hbit : ∀ (i : Fin n) (x : Fin n → Bool),
      MathlibEnv.Track3.bitToReal (x i) = (1 - MathlibEnv.Track3.eps (x i)) / 2 := by
    intro i x
    cases x i <;> simp [MathlibEnv.Track3.bitToReal, MathlibEnv.Track3.eps]
  have hdecomp : p = (d + ∑ i : Fin n, c i / 2) • (MathlibEnv.Track3.chi (∅ : Finset (Fin n)))
      + ∑ i : Fin n, (-(c i / 2)) • (MathlibEnv.Track3.chi ({i} : Finset (Fin n))) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      MathlibEnv.Track3.chi_empty, MathlibEnv.Track3.chi_singleton, mul_one]
    rw [hc x]
    have hsum : (∑ i : Fin n, c i * MathlibEnv.Track3.bitToReal (x i))
        = (∑ i : Fin n, c i / 2) - ∑ i : Fin n, (c i / 2) * MathlibEnv.Track3.eps (x i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hbit i x]
      ring
    have hneg : (∑ i : Fin n, (-(c i / 2)) * MathlibEnv.Track3.eps (x i))
        = -∑ i : Fin n, (c i / 2) * MathlibEnv.Track3.eps (x i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum, hneg]
    ring
  rw [hdecomp]
  refine Submodule.add_mem _
    (Submodule.smul_mem _ _ ?_) (Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_))
  · exact Submodule.subset_span
      (Set.mem_range_self (⟨∅, by simp⟩ : {S : Finset (Fin n) // S.card ≤ 1}))
  · exact Submodule.subset_span
      (Set.mem_range_self (⟨{i}, by simp⟩ : {S : Finset (Fin n) // S.card ≤ 1}))

/-- T6.5(3) core: for `n ≥ 2` no affine function sign-separates the parity function. -/
theorem affine_not_signSeparates_parity {n : ℕ} (hn : 2 ≤ n) {p : (Fin n → Bool) → ℝ}
    (hp : IsAffine p) : ¬ SignSeparates p MathlibEnv.Track3.parityFun := by
  intro hsep
  have hmul : ∀ x : Fin n → Bool, 0 < p x * MathlibEnv.Track3.parityFun x :=
    fun x => signSeparates_mul_pos hsep x
  exact MathlibEnv.Track3.minsky_papert (by omega : 1 < n) (isAffine_mem_lowDeg hp) hmul

/-- The `j`-th coordinate of `M *ᵥ x` is an affine function of the Boolean input bits. -/
theorem matrix_readout_isAffine {n m : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (j : Fin m) :
    IsAffine (fun x : Fin n → Bool =>
      (M *ᵥ (fun i : Fin n => MathlibEnv.Track3.bitToReal (x i))) j) := by
  refine ⟨0, fun i => M j i, fun x => ?_⟩
  simp [Matrix.mulVec, dotProduct]

/-- T6.5(3) main statement: no coordinate read-out of a pure linear network of any depth
and any width can sign-separate the parity function on `nw 0 ≥ 2` input bits.

The network has width profile `nw`, depth `L`, layers `W l`, and the read-out is coordinate
`j` of the output vector.  The proof collapses the network by `netEval_eq_netMatrix`, then
applies the affine non-separability theorem. -/
theorem deep_linear_net_not_signSeparates_parity (L : ℕ) (nw : ℕ → ℕ) (hn : 2 ≤ nw 0)
    (hL : 0 < nw L) (W : (l : ℕ) → Matrix (Fin (nw (l+1))) (Fin (nw l)) ℝ)
    (j : Fin (nw L)) :
    ¬ SignSeparates
        (fun x : Fin (nw 0) → Bool =>
          (netEval nw W L (fun i : Fin (nw 0) => MathlibEnv.Track3.bitToReal (x i))) j)
        (MathlibEnv.Track3.parityFun (n := nw 0)) := by
  have hcollapse :
      (fun x : Fin (nw 0) → Bool =>
          (netEval nw W L (fun i : Fin (nw 0) => MathlibEnv.Track3.bitToReal (x i))) j)
        = fun x : Fin (nw 0) → Bool =>
          ((netMatrix nw W L) *ᵥ (fun i : Fin (nw 0) => MathlibEnv.Track3.bitToReal (x i))) j := by
    funext x
    rw [netEval_eq_netMatrix]
  rw [hcollapse]
  exact affine_not_signSeparates_parity hn (matrix_readout_isAffine (netMatrix nw W L) j)

/-! ## Part B. T6.6: coordinate influence and the Fourier spectrum -/

/-- The size `2^n` of the Boolean cube, as a real number. -/
def cubeN (n : ℕ) : ℝ := (2 : ℝ) ^ n

theorem cubeN_pos (n : ℕ) : 0 < cubeN n := by
  unfold cubeN
  positivity

theorem cubeN_ne_zero (n : ℕ) : cubeN n ≠ 0 := (cubeN_pos n).ne'

/-- Flip the `i`-th coordinate of a Boolean assignment. -/
def flip {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  fun j => if j = i then !x j else x j

@[simp] theorem flip_self {n : ℕ} (i : Fin n) (x : Fin n → Bool) : flip i x i = !x i := by
  simp [flip]

theorem flip_of_ne {n : ℕ} (i j : Fin n) (x : Fin n → Bool) (h : j ≠ i) :
    flip i x j = x j := by
  simp [flip, h]

theorem flip_involutive {n : ℕ} (i : Fin n) (x : Fin n → Bool) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i
  · subst h
    simp [flip]
  · rw [flip_of_ne i j (flip i x) h, flip_of_ne i j x h]

theorem eps_not (b : Bool) : MathlibEnv.Track3.eps (!b) = - MathlibEnv.Track3.eps b := by
  cases b <;> simp [MathlibEnv.Track3.eps]

/-- T6.6 auxiliary: flipping the `i`-th coordinate negates `χ_S` exactly when `i ∈ S`. -/
theorem chi_flip {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (x : Fin n → Bool) :
    MathlibEnv.Track3.chi S (flip i x) =
      if i ∈ S then - MathlibEnv.Track3.chi S x else MathlibEnv.Track3.chi S x := by
  induction S using Finset.induction_on with
  | empty => simp [MathlibEnv.Track3.chi_empty]
  | insert a S ha ih =>
    have hchi_insert : ∀ y : Fin n → Bool,
        MathlibEnv.Track3.chi (insert a S) y
          = MathlibEnv.Track3.eps (y a) * MathlibEnv.Track3.chi S y := by
      intro y
      rw [MathlibEnv.Track3.chi_eq_prod, MathlibEnv.Track3.chi_eq_prod, Finset.prod_insert ha]
    rw [hchi_insert (flip i x), hchi_insert x]
    by_cases hai : a = i
    · subst a
      rw [flip_self, eps_not, ih]
      rw [ite_eq_right ha, ite_eq_left (Finset.mem_insert_self i S)]
      ring
    · have hfi : flip i x a = x a := flip_of_ne i a x hai
      have hmem : i ∈ insert a S ↔ i ∈ S := by
        rw [Finset.mem_insert]
        constructor
        · rintro (h | h)
          · exact absurd h.symm hai
          · exact h
        · exact Or.inr
      rw [hfi, ih]
      by_cases hiS : i ∈ S
      · rw [ite_eq_left hiS, ite_eq_left (hmem.mpr hiS)]
        ring
      · rw [ite_eq_right hiS, ite_eq_right (fun h => hiS (hmem.mp h))]

/-- T6.6 foundation (orthogonality): `∑_x χ_S(x) χ_T(x) = 2^n` if `S = T` and `0` otherwise. -/
theorem walsh_orthogonality {n : ℕ} (S T : Finset (Fin n)) :
    (∑ x : Fin n → Bool, MathlibEnv.Track3.chi S x * MathlibEnv.Track3.chi T x)
      = if S = T then cubeN n else 0 := by
  have h := MathlibEnv.Track3.chi_orthogonal S T
  simpa [MathlibEnv.Track3.innerP, cubeN] using h

/-- T6.6 foundation (pointwise Fourier expansion): `f x = ∑_S f̂(S) χ_S(x)`. -/
theorem walsh_fourier_expansion {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    f x = ∑ S : Finset (Fin n), MathlibEnv.Track3.fhat f S * MathlibEnv.Track3.chi S x := by
  have h := MathlibEnv.Track3.walsh_expansion f x
  simpa [MathlibEnv.Track3.walsh] using h

/-- T6.6 foundation (function-form Fourier expansion): `f = ∑_S f̂(S) • χ_S`. -/
theorem walsh_fourier_expansion_smul {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    f = ∑ S : Finset (Fin n), MathlibEnv.Track3.fhat f S • MathlibEnv.Track3.chi S := by
  have h := MathlibEnv.Track3.fourier_expansion_smul f
  simpa [MathlibEnv.Track3.walsh] using h

/-- T6.6 auxiliary: the finite difference of `f` in direction `i` is `-2 ∑_{S ∋ i} f̂(S) χ_S`. -/
theorem diff_walsh_expansion {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n) (x : Fin n → Bool) :
    f (flip i x) - f x
      = -2 * ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S)),
          MathlibEnv.Track3.fhat f S * MathlibEnv.Track3.chi S x := by
  rw [walsh_fourier_expansion f (flip i x), walsh_fourier_expansion f x,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ S : Finset (Fin n),
      MathlibEnv.Track3.fhat f S * MathlibEnv.Track3.chi S (flip i x)
          - MathlibEnv.Track3.fhat f S * MathlibEnv.Track3.chi S x
        = if i ∈ S then (-2) * (MathlibEnv.Track3.fhat f S * MathlibEnv.Track3.chi S x)
          else 0 := by
    intro S
    rw [chi_flip]
    by_cases hi : i ∈ S
    · simp [hi]
      ring
    · simp [hi]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.mul_sum]

/-- T6.6 auxiliary (`L²` energy of a character combination):
`∑_x (∑_{S ∈ A} c_S χ_S(x))² = 2^n ∑_{S ∈ A} c_S²`. -/
theorem walsh_combo_sq_sum {n : ℕ} (A : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → ℝ) :
    (∑ x : Fin n → Bool, (∑ S ∈ A, c S * MathlibEnv.Track3.chi S x) ^ 2)
      = cubeN n * ∑ S ∈ A, (c S) ^ 2 := by
  have hsq : ∀ x : Fin n → Bool,
      (∑ S ∈ A, c S * MathlibEnv.Track3.chi S x) ^ 2
        = ∑ S ∈ A, ∑ T ∈ A,
            (c S * MathlibEnv.Track3.chi S x) * (c T * MathlibEnv.Track3.chi T x) := by
    intro x
    rw [pow_two, Finset.sum_mul_sum]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.sum_comm]
  have hinner : ∀ T ∈ A,
      (∑ x : Fin n → Bool,
          (c S * MathlibEnv.Track3.chi S x) * (c T * MathlibEnv.Track3.chi T x))
        = c S * c T * (if S = T then cubeN n else 0) := by
    intro T _
    rw [show (∑ x : Fin n → Bool,
          (c S * MathlibEnv.Track3.chi S x) * (c T * MathlibEnv.Track3.chi T x))
        = c S * c T * ∑ x : Fin n → Bool,
            MathlibEnv.Track3.chi S x * MathlibEnv.Track3.chi T x from by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring]
    rw [walsh_orthogonality]
  rw [Finset.sum_congr rfl (fun T hT => hinner T hT)]
  rw [Finset.sum_eq_single S]
  · simp
    ring
  · intro T _ hTS
    rw [ite_eq_right (fun h : S = T => hTS h.symm)]
    ring
  · intro hSnot
    exact absurd hS hSnot

/-- Coordinate influence `Inf_i(f) = 2^{-n} ∑_x (f(x^{⊕i}) - f(x))²`. -/
def influence {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n) : ℝ :=
  (cubeN n)⁻¹ * ∑ x : Fin n → Bool, (f (flip i x) - f x) ^ 2

/-- Total influence `I[f] = ∑_i Inf_i(f)`. -/
def totalInfluence {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ i : Fin n, influence f i

/-- T6.6(1) exact spectral formula for the coordinate influence defined with the full
finite difference: `Inf_i(f) = 4 ∑_{S ∋ i} f̂(S)²`. -/
theorem influence_eq_four_mul_sum_fhat_sq {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n) :
    influence f i
      = 4 * ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S)),
          (MathlibEnv.Track3.fhat f S) ^ 2 := by
  unfold influence
  have hΔ : ∀ x : Fin n → Bool, (f (flip i x) - f x) ^ 2
      = 4 * (∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S)),
          MathlibEnv.Track3.fhat f S * MathlibEnv.Track3.chi S x) ^ 2 := by
    intro x
    rw [diff_walsh_expansion f i x]
    ring
  simp_rw [hΔ]
  rw [← Finset.mul_sum]
  rw [walsh_combo_sq_sum]
  have hN : cubeN n ≠ 0 := cubeN_ne_zero n
  field_simp

/-- T6.6(1) in the "if" shape: `Inf_i(f) = 4 ∑_S [i ∈ S] f̂(S)²`. -/
theorem influence_eq_four_mul_sum_ite {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n) :
    influence f i
      = 4 * ∑ S : Finset (Fin n),
          (if i ∈ S then (MathlibEnv.Track3.fhat f S) ^ 2 else 0) := by
  rw [influence_eq_four_mul_sum_fhat_sq]
  congr 1
  rw [Finset.sum_filter]

/-- T6.6(1) standard normalisation: the normalised influence `Inf_i(f)/4` equals
`∑_{S ∋ i} f̂(S)²`. -/
theorem influence_div_four_eq_sum_fhat_sq {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n) :
    influence f i / 4
      = ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S)),
          (MathlibEnv.Track3.fhat f S) ^ 2 := by
  rw [influence_eq_four_mul_sum_fhat_sq]
  field_simp

/-- T6.6(2) exact spectral formula for the total influence:
`I[f] = 4 ∑_S |S| f̂(S)²`. -/
theorem totalInfluence_eq_four_mul_sum_card_mul_fhat_sq {n : ℕ}
    (f : (Fin n → Bool) → ℝ) :
    totalInfluence f
      = 4 * ∑ S : Finset (Fin n), (S.card : ℝ) * (MathlibEnv.Track3.fhat f S) ^ 2 := by
  unfold totalInfluence
  simp_rw [influence_eq_four_mul_sum_fhat_sq f]
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h1 : ∀ i : Fin n, (if i ∈ S then (MathlibEnv.Track3.fhat f S) ^ 2 else 0)
      = (MathlibEnv.Track3.fhat f S) ^ 2 * (if i ∈ S then (1 : ℝ) else 0) := by
    intro i
    by_cases h : i ∈ S <;> simp [h]
  simp_rw [h1]
  rw [← Finset.mul_sum]
  have h2 : (∑ i : Fin n, (if i ∈ S then (1 : ℝ) else 0)) = (S.card : ℝ) := by
    rw [← Finset.sum_filter]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h2]
  ring

/-- T6.6(2) standard normalisation: `I[f]/4 = ∑_S |S| f̂(S)²`. -/
theorem totalInfluence_div_four_eq_sum_card_mul_fhat_sq {n : ℕ}
    (f : (Fin n → Bool) → ℝ) :
    totalInfluence f / 4
      = ∑ S : Finset (Fin n), (S.card : ℝ) * (MathlibEnv.Track3.fhat f S) ^ 2 := by
  rw [totalInfluence_eq_four_mul_sum_card_mul_fhat_sq]
  field_simp

end

end MathlibEnv.Track6c
