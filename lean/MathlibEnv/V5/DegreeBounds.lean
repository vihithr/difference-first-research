import Mathlib

/-
# V5 DegreeBounds: degree-list bounds and finite reconstruction

Two pure-algebra kernels for the V5 plan.

## C3: degree-list bounds

For a positive real family `d : Fin k → ℝ` with `∑ i, (d i)^2 = N` (so `N > 0`, `k > 0`),
the degree `9/4` power sum is squeezed by

`N * (N / k) ^ (1/8) ≤ ∑ i, (d i) ^ (9/4) ≤ N ^ (9/8)`.

The lower bound is the equal-weight Jensen inequality for the convex map `t ↦ t ^ (9/8)`
applied to `x i = (d i)^2`; the upper bound is the termwise estimate
`(d i) ^ (9/4) = ((d i)^2) ^ (9/8) ≤ N ^ (1/8) * (d i)^2`, which follows from
`(d i)^2 ≤ N`.

## D3: Vandermonde invertibility and finite reconstruction

The Vandermonde matrix of an injective real node list has nonzero determinant, hence power
sums `p g = ∑ j, (x j) ^ g * w j` for `g = 0, …, k-1` determine the weights `w` uniquely.
Specializing the nodes to `1 / d^2` for `d = 1, …, D` gives the finite recovery of D3.
-/

namespace MathlibEnv.V5

open Finset
open scoped Matrix

/-! ### Auxiliary estimate for the upper bound -/

/-- For `0 ≤ x ≤ N`, `x ^ (9/8) ≤ N ^ (1/8) * x`. -/
private lemma rpow_nine_eighths_le_of_le {x N : ℝ} (hx : 0 ≤ x) (hxN : x ≤ N) :
    x ^ ((9 : ℝ) / 8) ≤ N ^ ((1 : ℝ) / 8) * x := by
  by_cases hx0 : x = 0
  · rw [hx0]
    rw [Real.zero_rpow (by norm_num : ((9 : ℝ) / 8) ≠ 0)]
    simp
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have hsplit : x ^ ((9 : ℝ) / 8) = x ^ ((1 : ℝ) / 8) * x := by
    rw [show ((9 : ℝ) / 8) = (1 : ℝ) / 8 + 1 by norm_num, Real.rpow_add hxpos,
      Real.rpow_one]
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx hxN (by norm_num)) hx

/-! ### C3: the degree-list bounds -/

/-- For a positive real `d : Fin k → ℝ` with `∑ i, (d i)^2 = N`, the degree `9/4` power sum
lies between `N * (N / k) ^ (1/8)` and `N ^ (9/8)`. -/
theorem degree_list_bounds {k : ℕ} (hk : 0 < k) (N : ℕ) (d : Fin k → ℝ)
    (hpos : ∀ i, 0 < d i) (hsum : ∑ i, (d i) ^ 2 = (N : ℝ)) (hN : 0 < N) :
    (N : ℝ) * ((N : ℝ) / k) ^ ((1 : ℝ) / 8) ≤ ∑ i, (d i) ^ ((9 : ℝ) / 4) ∧
      (∑ i, (d i) ^ ((9 : ℝ) / 4)) ≤ (N : ℝ) ^ ((9 : ℝ) / 8) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  -- the exponent identity `((d i)^2) ^ (9/8) = (d i) ^ (9/4)`
  have hterm : ∀ i : Fin k, ((d i) ^ 2) ^ ((9 : ℝ) / 8) = (d i) ^ ((9 : ℝ) / 4) := by
    intro i
    rw [← Real.rpow_natCast (d i) 2, ← Real.rpow_mul (le_of_lt (hpos i))]
    norm_num
  constructor
  · -- lower bound: equal-weight Jensen for the convex map `t ↦ t ^ (9/8)`
    have hw : ∀ i ∈ (univ : Finset (Fin k)), (0 : ℝ) ≤ (1 : ℝ) / k := by
      intro i _
      positivity
    have hwsum : ∑ i ∈ (univ : Finset (Fin k)), (1 : ℝ) / k = 1 := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_one_div_cancel hkpos.ne'
    have hz : ∀ i ∈ (univ : Finset (Fin k)), (0 : ℝ) ≤ (d i) ^ 2 := by
      intro i _
      positivity
    have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow (univ : Finset (Fin k))
      (fun _ : Fin k => (1 : ℝ) / k) (fun i : Fin k => (d i) ^ 2) hw hwsum hz
      (p := (9 : ℝ) / 8) (by norm_num)
    have h1 : ∑ i : Fin k, (1 / k : ℝ) * (d i) ^ 2 = (1 / k) * (N : ℝ) := by
      rw [← Finset.mul_sum, hsum]
    have h2 : ∑ i : Fin k, (1 / k : ℝ) * ((d i) ^ 2) ^ ((9 : ℝ) / 8) =
        (1 / k) * ∑ i : Fin k, (d i) ^ ((9 : ℝ) / 4) := by
      rw [← Finset.mul_sum]
      simp_rw [hterm]
    have hJ : ((1 / k : ℝ) * (N : ℝ)) ^ ((9 : ℝ) / 8) ≤
        (1 / k) * ∑ i : Fin k, (d i) ^ ((9 : ℝ) / 4) := by
      rwa [h1, h2] at hjensen
    have hmul : k * (((1 / k : ℝ) * (N : ℝ)) ^ ((9 : ℝ) / 8)) ≤
        ∑ i : Fin k, (d i) ^ ((9 : ℝ) / 4) := by
      calc k * (((1 / k : ℝ) * (N : ℝ)) ^ ((9 : ℝ) / 8))
          ≤ k * ((1 / k) * ∑ i : Fin k, (d i) ^ ((9 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hJ hkpos.le
        _ = ∑ i : Fin k, (d i) ^ ((9 : ℝ) / 4) := by
            rw [← mul_assoc, mul_one_div_cancel hkpos.ne', one_mul]
    have hNkpos : (0 : ℝ) < (N : ℝ) / k := div_pos hNpos hkpos
    have harg : (1 / k : ℝ) * (N : ℝ) = (N : ℝ) / k := by field_simp
    have hkx : ((N : ℝ) / k) * k = (N : ℝ) := div_mul_cancel₀ _ hkpos.ne'
    have heq : (N : ℝ) * ((N : ℝ) / k) ^ ((1 : ℝ) / 8) =
        k * (((1 / k : ℝ) * (N : ℝ)) ^ ((9 : ℝ) / 8)) := by
      rw [harg, show ((9 : ℝ) / 8) = (1 : ℝ) / 8 + 1 by norm_num, Real.rpow_add hNkpos,
        Real.rpow_one]
      calc (N : ℝ) * ((N : ℝ) / k) ^ ((1 : ℝ) / 8)
          = (((N : ℝ) / k) * k) * ((N : ℝ) / k) ^ ((1 : ℝ) / 8) := by rw [hkx]
        _ = k * (((N : ℝ) / k) ^ ((1 : ℝ) / 8) * ((N : ℝ) / k)) := by ring
    rw [heq]
    exact hmul
  · -- upper bound: each `x i = (d i)^2` is at most `N`
    have hxle : ∀ i : Fin k, (d i) ^ 2 ≤ (N : ℝ) := by
      intro i
      have h := single_le_sum (f := fun j : Fin k => (d j) ^ 2)
        (fun j _ => by positivity) (mem_univ i)
      rwa [hsum] at h
    have hbound : ∀ i : Fin k,
        (d i) ^ ((9 : ℝ) / 4) ≤ (N : ℝ) ^ ((1 : ℝ) / 8) * (d i) ^ 2 := by
      intro i
      rw [← hterm i]
      exact rpow_nine_eighths_le_of_le (by positivity) (hxle i)
    calc ∑ i : Fin k, (d i) ^ ((9 : ℝ) / 4)
        ≤ ∑ i : Fin k, (N : ℝ) ^ ((1 : ℝ) / 8) * (d i) ^ 2 :=
          sum_le_sum fun i _ => hbound i
      _ = (N : ℝ) ^ ((1 : ℝ) / 8) * ∑ i : Fin k, (d i) ^ 2 := by
          rw [← Finset.mul_sum]
      _ = (N : ℝ) ^ ((1 : ℝ) / 8) * (N : ℝ) := by rw [hsum]
      _ = (N : ℝ) ^ ((9 : ℝ) / 8) := by
          rw [show ((9 : ℝ) / 8) = (1 : ℝ) / 8 + 1 by norm_num, Real.rpow_add hNpos,
            Real.rpow_one]

/-! ### D3: Vandermonde invertibility -/

/-- The Vandermonde matrix `(x j) ^ i` (rows indexed by powers, columns by nodes) of an
injective real node list has nonzero determinant. -/
theorem vandermonde_det_ne_zero {k : ℕ} (x : Fin k → ℝ) (hx : Function.Injective x) :
    (Matrix.of fun i j : Fin k => (x j) ^ (i : ℕ)).det ≠ 0 := by
  have hmat : (Matrix.of fun i j : Fin k => (x j) ^ (i : ℕ)) = (Matrix.vandermonde x)ᵀ := by
    ext i j
    simp [Matrix.vandermonde_apply, Matrix.transpose_apply]
  rw [hmat, Matrix.det_transpose]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr hx

/-- Power sums `p g = ∑ j, (x j) ^ g * w j` (`g = 0, …, k-1`) determine the weights `w`
uniquely, by invertibility of the Vandermonde matrix. -/
theorem exists_weights_reconstruction {k : ℕ} (x : Fin k → ℝ) (hx : Function.Injective x)
    (p : Fin k → ℝ) :
    ∃! w : Fin k → ℝ, ∀ g : Fin k, ∑ j : Fin k, (x j) ^ (g : ℕ) * w j = p g := by
  classical
  let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j : Fin k => (x j) ^ (i : ℕ)
  have hdet : M.det ≠ 0 := vandermonde_det_ne_zero x hx
  have hinj : Function.Injective M.mulVec := Matrix.mulVec_injective_of_det_ne_zero hdet
  have hA : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  refine ⟨M⁻¹ *ᵥ p, ?_, ?_⟩
  · intro g
    show (M *ᵥ (M⁻¹ *ᵥ p)) g = p g
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hA, Matrix.one_mulVec]
  · intro w hw
    apply hinj
    ext g
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hA, Matrix.one_mulVec]
    show ∑ j : Fin k, (x j) ^ (g : ℕ) * w j = p g
    exact hw g

/-- The candidate nodes `1 / d^2`, `d = 1, …, D`, are pairwise distinct. -/
theorem inv_sq_injective_fin {D : ℕ} :
    Function.Injective fun d : Fin D => (1 : ℝ) / ((d : ℝ) + 1) ^ 2 := by
  intro a b hab
  have hx : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hy : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have h2 : ((a : ℝ) + 1) ^ 2 = ((b : ℝ) + 1) ^ 2 := by
    have h : (1 : ℝ) / ((a : ℝ) + 1) ^ 2 = 1 / ((b : ℝ) + 1) ^ 2 := hab
    rw [one_div, one_div] at h
    exact inv_inj.mp h
  have hfac : (((a : ℝ) + 1) - ((b : ℝ) + 1)) * (((a : ℝ) + 1) + ((b : ℝ) + 1)) = 0 := by
    nlinarith [h2]
  have hsum : 0 < ((a : ℝ) + 1) + ((b : ℝ) + 1) := by positivity
  have hbase : (a : ℝ) + 1 = (b : ℝ) + 1 := by
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · linarith
  have hcast : (a : ℝ) = (b : ℝ) := by linarith
  have hnat : (a : ℕ) = (b : ℕ) := by exact_mod_cast hcast
  exact Fin.ext hnat

/-- D3 finite recovery, with the concrete candidate nodes `1 / d^2`: the first `D` power
sums determine the weights `w` uniquely, hence the multiplicity list. -/
theorem exists_weights_reconstruction_inv_sq {D : ℕ} (p : Fin D → ℝ) :
    ∃! w : Fin D → ℝ, ∀ g : Fin D,
      ∑ d : Fin D, ((1 : ℝ) / ((d : ℝ) + 1) ^ 2) ^ (g : ℕ) * w d = p g :=
  exists_weights_reconstruction (fun d : Fin D => (1 : ℝ) / ((d : ℝ) + 1) ^ 2)
    inv_sq_injective_fin p

end MathlibEnv.V5

/-
## PARTIAL

All theorems above are fully proved (no remaining goals). The following plan-level bridges are
deliberately *not* formalized in this pure-algebra file, so they stay PARTIAL at the dispatch
level:

* `C3 → 渐近秩`: connecting `degree_list_bounds` to `R~(T_G)` requires the C1/C2 asymptotic
  rank interface (Schönhage asymptotic sum inequality plus the `9/4` exponent input), which
  lives outside this file.
* `D3 → 重数`: recovering multiplicities as `N * w(d) / d^2` from the weights requires the
  complex group-algebra block interface of `Groups.lean`; only the linear-algebra core
  (Vandermonde invertibility + existence and uniqueness of the weights) is proved here.
-/
