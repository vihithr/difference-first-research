/-
# MathlibEnv.Track0b_Geometry

主线零（Track 0）的几何/信息论直觉锚点（U3、U5、U6）：

* **U3（香农熵凹性）**：任意有限类型上的两个概率分布 `P`、`Q` 与混合系数
  `λ ∈ [0,1]`，混合分布的熵不小于熵的混合：
  `λ H(P) + (1-λ) H(Q) ≤ H(λ P + (1-λ) Q)`。
  证明走 KL 非负路线：对混合分布 `R = λP + (1-λ)Q`，
  `λ D(P‖R) + (1-λ) D(Q‖R) = H(R) - (λH(P) + (1-λ)H(Q)) ≥ 0`。
* **U5（正交投影的唯一最优性与勾股能量分解）**：在 `EuclideanSpace ℝ (Fin d)` 中，
  对子空间 `S`、向量 `v` 与候选 `vhat ∈ S`：
  残差正交 `⟺` 最小二乘最优；最小距离点唯一存在；正交残差下勾股分解成立。
* **U6（L-光滑损失单步下降）**：由 `L`-光滑二次上界推出的负梯度单步下降不等式、
  最优步长 `η = 1/L` 的下降量、以及 `0 < η < 2/L` 时的严格下降。

熵一律以 bit 为单位（`Real.logb 2`）；只使用 Mathlib 标准公理。
-/
import MathlibEnv.Common

open Finset
open scoped BigOperators

namespace MathlibEnv.Track0b

/-! ## U3：香农熵凹性 -/

section EntropyConcavity

variable {ι : Type*} [Fintype ι]

/-- 两个分布的凸混合 `λ P + (1 - λ) Q`。 -/
noncomputable def mixPMF (lam : ℝ) (P Q : ι → ℝ) : ι → ℝ :=
  fun i => lam * P i + (1 - lam) * Q i

/-- 凸混合仍是概率分布。 -/
theorem mixPMF_isPMF {P Q : ι → ℝ} (hP : IsPMF P) (hQ : IsPMF Q) {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) : IsPMF (mixPMF lam P Q) where
  nonneg i := by
    have h1' : 0 ≤ 1 - lam := by linarith
    have hA : 0 ≤ lam * P i := mul_nonneg h0 (hP.nonneg i)
    have hB : 0 ≤ (1 - lam) * Q i := mul_nonneg h1' (hQ.nonneg i)
    unfold mixPMF
    linarith
  sum_eq_one := by
    unfold mixPMF
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hP.sum_eq_one, hQ.sum_eq_one]
    ring

/-- KL 散度的「熵 + 交叉项」展开：`D(p‖q) = -H(p) - ∑ p log₂ q`（支撑上 `q > 0`）。 -/
theorem klDiv_eq_neg_entropy_sub_sum (p q : ι → ℝ)
    (hqpos : ∀ i, p i ≠ 0 → 0 < q i) :
    klDiv p q = -entropy p - ∑ i, p i * Real.logb 2 (q i) := by
  have hterm : ∀ i, p i * Real.logb 2 (p i / q i) =
      p i * Real.logb 2 (p i) - p i * Real.logb 2 (q i) := by
    intro i
    by_cases hi : p i = 0
    · simp [hi]
    · rw [Real.logb_div hi (hqpos i hi).ne']
      ring
  have hsum : (∑ i, p i * Real.logb 2 (p i / q i)) =
      (∑ i, p i * Real.logb 2 (p i)) - ∑ i, p i * Real.logb 2 (q i) := by
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_sub_distrib]
  unfold klDiv entropy
  rw [hsum]
  ring

/-- 混合分布的 `∑ R log₂ R` 拆成两分布的加权交叉项。 -/
theorem sum_mixPMF_logb (lam : ℝ) (P Q : ι → ℝ) :
    (∑ i, mixPMF lam P Q i * Real.logb 2 (mixPMF lam P Q i)) =
      lam * (∑ i, P i * Real.logb 2 (mixPMF lam P Q i)) +
        (1 - lam) * (∑ i, Q i * Real.logb 2 (mixPMF lam P Q i)) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold mixPMF
  ring

/-- **U3（香农熵凹性）**：`H(λP + (1-λ)Q) ≥ λ H(P) + (1-λ) H(Q)`。 -/
theorem entropy_concave {P Q : ι → ℝ} (hP : IsPMF P) (hQ : IsPMF Q) {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    lam * entropy P + (1 - lam) * entropy Q ≤ entropy (mixPMF lam P Q) := by
  by_cases hlam0 : lam = 0
  · have hmix : mixPMF lam P Q = Q := by
      funext i
      rw [hlam0]
      unfold mixPMF
      ring
    rw [hmix, hlam0]
    simp
  by_cases hlam1 : lam = 1
  · have hmix : mixPMF lam P Q = P := by
      funext i
      rw [hlam1]
      unfold mixPMF
      ring
    rw [hmix, hlam1]
    simp
  have hpos : 0 < lam := lt_of_le_of_ne h0 (Ne.symm hlam0)
  have hlt1 : lam < 1 := lt_of_le_of_ne h1 hlam1
  have h1mpos : 0 < 1 - lam := by linarith
  have hmixPMF : IsPMF (mixPMF lam P Q) := mixPMF_isPMF hP hQ h0 h1
  have hmixposP : ∀ i, P i ≠ 0 → 0 < mixPMF lam P Q i := by
    intro i hi
    have hPpos : 0 < lam * P i :=
      mul_pos hpos (lt_of_le_of_ne (hP.nonneg i) (Ne.symm hi))
    have hQnonneg : 0 ≤ (1 - lam) * Q i := mul_nonneg h1mpos.le (hQ.nonneg i)
    unfold mixPMF
    linarith
  have hmixposQ : ∀ i, Q i ≠ 0 → 0 < mixPMF lam P Q i := by
    intro i hi
    have hPnonneg : 0 ≤ lam * P i := mul_nonneg h0 (hP.nonneg i)
    have hQpos : 0 < (1 - lam) * Q i :=
      mul_pos h1mpos (lt_of_le_of_ne (hQ.nonneg i) (Ne.symm hi))
    unfold mixPMF
    linarith
  have hklP : 0 ≤ klDiv P (mixPMF lam P Q) := klDiv_nonneg P _ hP hmixPMF hmixposP
  have hklQ : 0 ≤ klDiv Q (mixPMF lam P Q) := klDiv_nonneg Q _ hQ hmixPMF hmixposQ
  have hdivP : klDiv P (mixPMF lam P Q) =
      -entropy P - ∑ i, P i * Real.logb 2 (mixPMF lam P Q i) :=
    klDiv_eq_neg_entropy_sub_sum P _ hmixposP
  have hdivQ : klDiv Q (mixPMF lam P Q) =
      -entropy Q - ∑ i, Q i * Real.logb 2 (mixPMF lam P Q i) :=
    klDiv_eq_neg_entropy_sub_sum Q _ hmixposQ
  have hcomb : lam * klDiv P (mixPMF lam P Q) + (1 - lam) * klDiv Q (mixPMF lam P Q) =
      entropy (mixPMF lam P Q) - (lam * entropy P + (1 - lam) * entropy Q) := by
    rw [hdivP, hdivQ]
    unfold entropy
    rw [sum_mixPMF_logb]
    ring
  have hnonneg : 0 ≤ lam * klDiv P (mixPMF lam P Q) +
      (1 - lam) * klDiv Q (mixPMF lam P Q) :=
    add_nonneg (mul_nonneg h0 hklP) (mul_nonneg h1mpos.le hklQ)
  linarith

end EntropyConcavity

/-! ## U5：正交投影的唯一最优性与勾股能量分解 -/

section OrthogonalProjection

variable {d : ℕ}

/-- **U5.1（正交残差 ⟺ 最小二乘最优）**：对 `vhat ∈ S`，
`v - vhat ⊥ S` 当且仅当 `vhat` 在 `S` 上最小化 `‖v - ·‖`。 -/
theorem orthogonal_iff_optimal (S : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (v vhat : EuclideanSpace ℝ (Fin d)) (hv : vhat ∈ S) :
    (∀ w ∈ S, inner ℝ (v - vhat) w = 0) ↔
      (∀ w ∈ S, ‖v - vhat‖ ≤ ‖v - w‖) := by
  constructor
  · intro horth w hw
    have hsplit : v - w = (v - vhat) + (vhat - w) := by abel
    have hperp : inner ℝ (v - vhat) (vhat - w) = 0 := horth _ (S.sub_mem hv hw)
    have hsq : ‖v - w‖ ^ 2 = ‖v - vhat‖ ^ 2 + ‖vhat - w‖ ^ 2 := by
      rw [hsplit, pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_real hperp]
      ring
    nlinarith [sq_nonneg ‖vhat - w‖, norm_nonneg (v - vhat), norm_nonneg (v - w)]
  · intro hopt w hw
    have hne : Nonempty S := ⟨⟨vhat, hv⟩⟩
    have hle : ‖v - vhat‖ ≤ ⨅ x : S, ‖v - ↑x‖ :=
      @le_ciInf ℝ S _ hne (fun x : S => ‖v - ↑x‖) ‖v - vhat‖ (fun x => by
        simpa using hopt x.1 x.2)
    have hbd : BddBelow (Set.range fun x : S => ‖v - ↑x‖) :=
      ⟨0, by rintro y ⟨x, rfl⟩; exact norm_nonneg _⟩
    have hge : (⨅ x : S, ‖v - ↑x‖) ≤ ‖v - vhat‖ := by
      simpa using ciInf_le hbd ⟨vhat, hv⟩
    have heq : ‖v - vhat‖ = ⨅ x : S, ‖v - ↑x‖ := le_antisymm hle hge
    exact (S.norm_eq_iInf_iff_inner_eq_zero hv).1 heq w hw

/-- **U5.2（唯一性）**：最小距离点存在且唯一（恰为正交投影 `S.starProjection v`）。 -/
theorem existsUnique_optimal (S : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) :
    ∃! vhat ∈ S, ∀ w ∈ S, ‖v - vhat‖ ≤ ‖v - w‖ := by
  have hmem : S.starProjection v ∈ S := S.starProjection_apply_mem v
  have horth : ∀ w ∈ S, inner ℝ (v - S.starProjection v) w = 0 :=
    fun w hw => S.starProjection_inner_eq_zero v w hw
  have hopt : ∀ w ∈ S, ‖v - S.starProjection v‖ ≤ ‖v - w‖ :=
    (orthogonal_iff_optimal S v (S.starProjection v) hmem).1 horth
  refine ⟨S.starProjection v, ⟨hmem, hopt⟩, ?_⟩
  intro y hy
  have horth2 : ∀ w ∈ S, inner ℝ (v - y) w = 0 :=
    (orthogonal_iff_optimal S v y hy.1).2 hy.2
  exact (S.eq_starProjection_of_mem_of_inner_eq_zero hy.1 horth2).symm

/-- **U5.3（勾股能量分解）**：正交残差下 `‖v‖² = ‖vhat‖² + ‖v - vhat‖²`。 -/
theorem pythagorean_decomposition (S : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (v vhat : EuclideanSpace ℝ (Fin d)) (hv : vhat ∈ S)
    (horth : ∀ w ∈ S, inner ℝ (v - vhat) w = 0) :
    ‖v‖ ^ 2 = ‖vhat‖ ^ 2 + ‖v - vhat‖ ^ 2 := by
  have hperp : inner ℝ vhat (v - vhat) = 0 := by
    rw [real_inner_comm]
    exact horth vhat hv
  have hsplit : v = vhat + (v - vhat) := by abel
  conv_lhs => rw [hsplit]
  rw [pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_real hperp]
  ring

end OrthogonalProjection

/-! ## U6：`L`-光滑损失的单步下降 -/

section SmoothDescent

variable {d : ℕ}

/-- **U6.1（单步下降不等式）**：任意步长 `η`，
`f(x - η g(x)) ≤ f(x) - η(1 - Lη/2)‖g(x)‖²`。
（该不等式对任意实数 `L` 成立，无需 `L > 0`。） -/
theorem smooth_descent_step (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (L : ℝ)
    (hsmooth : ∀ x y, f y ≤ f x + inner ℝ (g x) (y - x) + (L / 2) * ‖y - x‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin d)) (eta : ℝ) :
    f (x - eta • g x) ≤ f x - eta * (1 - L * eta / 2) * ‖g x‖ ^ 2 := by
  have hdiff : (x - eta • g x) - x = -(eta • g x) := by abel
  have hinner : inner ℝ (g x) ((x - eta • g x) - x) = -eta * ‖g x‖ ^ 2 := by
    rw [hdiff, ← neg_smul, inner_smul_right, real_inner_self_eq_norm_sq]
  have hnorm : ‖(x - eta • g x) - x‖ ^ 2 = eta ^ 2 * ‖g x‖ ^ 2 := by
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hmain := hsmooth x (x - eta • g x)
  rw [hinner, hnorm] at hmain
  nlinarith [hmain]

/-- **U6.2（最优步长 `η = 1/L`）**：
`f(x - (1/L) g(x)) ≤ f(x) - (1/(2L))‖g(x)‖²`。 -/
theorem smooth_descent_optimal_step (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    (hsmooth : ∀ x y, f y ≤ f x + inner ℝ (g x) (y - x) + (L / 2) * ‖y - x‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin d)) :
    f (x - (1 / L) • g x) ≤ f x - (1 / (2 * L)) * ‖g x‖ ^ 2 := by
  have hstep := smooth_descent_step f g L hsmooth x (1 / L)
  have hcoef : (1 / L) * (1 - L * (1 / L) / 2) = 1 / (2 * L) := by
    field_simp [hL.ne']
    ring
  rwa [hcoef] at hstep

/-- **U6.3（严格下降）**：若 `0 < η < 2/L` 且 `g(x) ≠ 0`，则 `f(x - η g(x)) < f(x)`。 -/
theorem smooth_descent_strict (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    (hsmooth : ∀ x y, f y ≤ f x + inner ℝ (g x) (y - x) + (L / 2) * ‖y - x‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin d)) {eta : ℝ} (heta0 : 0 < eta)
    (heta2 : eta < 2 / L) (hgx : g x ≠ 0) :
    f (x - eta • g x) < f x := by
  have hstep := smooth_descent_step f g L hsmooth x eta
  have hS : 0 < ‖g x‖ ^ 2 := by
    have hpos : 0 < ‖g x‖ := norm_pos_iff.mpr hgx
    positivity
  have hLeta : L * eta < 2 := by
    have h := (lt_div_iff₀ hL).mp heta2
    linarith
  have hcoef : 0 < 1 - L * eta / 2 := by linarith
  have hprod : 0 < eta * (1 - L * eta / 2) := mul_pos heta0 hcoef
  have hpos : 0 < eta * (1 - L * eta / 2) * ‖g x‖ ^ 2 := mul_pos hprod hS
  linarith [hstep, hpos]

end SmoothDescent

end MathlibEnv.Track0b
