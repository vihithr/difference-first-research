/-
# MathlibEnv.EntropyAlgebra

簇级引擎 C1：熵代数与条件化（`H(X,Y) = H(X) + H(Y|X)`、`H(Y|X) ≤ H(Y)`、
次可加性、DPI、互信息分解、二元熵、独立乘积可加、条件 KL、支撑集熵上界）。

只依赖 `MathlibEnv.Common`；熵一律以 bit 为单位（`Real.logb 2`）。
本模块被 Track1b / Track4c / Track6b 等复用，签名保持通用（任意有限 `ι κ`）。
-/
import MathlibEnv.Common

open Finset
open scoped BigOperators
open Classical

namespace MathlibEnv.Entropy

variable {ι : Type*} {κ : Type*} [Fintype κ]

/-! ## 1. 逐行（只看 `κ`）的辅助引理 -/

/-- 逐行恒等式：`∑_y p(x,y) log p(x,y) = ∑_y p(x,y) log(p(x,y)/m_x) + m_x log m_x`，
其中 `m_x = ∑_y p(x,y)`。 -/
private theorem row_split (p : ι → κ → ℝ) (x : ι) (hrow : ∀ y, 0 ≤ p x y) :
    (∑ y, p x y * Real.logb 2 (p x y)) =
      (∑ y, p x y * Real.logb 2 (p x y / (∑ y, p x y))) +
        (∑ y, p x y) * Real.logb 2 (∑ y, p x y) := by
  have hterm : ∀ y, p x y * Real.logb 2 (p x y) =
      p x y * Real.logb 2 (p x y / (∑ y, p x y)) +
        p x y * Real.logb 2 (∑ y, p x y) := by
    intro y
    by_cases h0 : p x y = 0
    · simp [h0]
    · have hle : p x y ≤ ∑ y, p x y :=
        Finset.single_le_sum (f := fun y => p x y) (fun j _ => hrow j) (Finset.mem_univ y)
      have hpos : 0 < ∑ y, p x y := lt_of_lt_of_le (lt_of_le_of_ne (hrow y) (Ne.symm h0)) hle
      rw [Real.logb_div h0 hpos.ne']
      ring
  rw [Finset.sum_congr rfl (fun y _ => hterm y), Finset.sum_add_distrib, ← Finset.sum_mul]

/-- 行条件分布 `y ↦ p(x,y)/m_x` 是概率分布（`m_x > 0` 时）。 -/
private theorem row_isPMF (p : ι → κ → ℝ) {x : ι} (hrow : ∀ y, 0 ≤ p x y)
    (hpos : 0 < ∑ y, p x y) :
    IsPMF (fun y => p x y / (∑ y, p x y)) where
  nonneg y := div_nonneg (hrow y) hpos.le
  sum_eq_one := by
    rw [← Finset.sum_div, div_self hpos.ne']

/-- 单行上的条件熵恒等式：`-∑_y p(x,y) log(p(x,y)/m_x) = m_x · H(p(·|x))`。 -/
private theorem row_cond_eq (p : ι → κ → ℝ) (x : ι) (hpos : 0 < ∑ y, p x y) :
    -(∑ y, p x y * Real.logb 2 (p x y / (∑ y, p x y))) =
      (∑ y, p x y) * entropy (fun y => p x y / (∑ y, p x y)) := by
  have hcancel : ∀ y0, (∑ y, p x y) * (p x y0 / (∑ y, p x y)) = p x y0 := by
    intro y0
    field_simp
  have hpt : ∀ y, p x y * Real.logb 2 (p x y / (∑ y, p x y)) =
      (∑ y, p x y) * ((p x y / (∑ y, p x y)) * Real.logb 2 (p x y / (∑ y, p x y))) := by
    intro y
    rw [← mul_assoc, hcancel y]
  rw [Finset.sum_congr rfl (fun y _ => hpt y), ← Finset.mul_sum]
  unfold entropy
  ring

variable [Fintype ι]

/-! ## 2. 基本求和改写与链式法则 -/

/-- 联合熵写成对分量类型的双重求和（去掉 `ι × κ` 的包装）。 -/
theorem jointEntropy_eq_neg_sum (p : ι → κ → ℝ) :
    jointEntropy p = -∑ x, ∑ y, p x y * Real.logb 2 (p x y) := by
  unfold jointEntropy entropy
  rw [Fintype.sum_prod_type]

/-- 链式法则：`H(X,Y) = H(X) + H(Y|X)`。 -/
theorem jointEntropy_eq_entropy_margX_add_condEntropy {p : ι → κ → ℝ} (hp : IsJointPMF p) :
    jointEntropy p = entropy (margX p) + condEntropy p := by
  rw [jointEntropy_eq_neg_sum]
  unfold entropy condEntropy margX
  have hA : (∑ x, ∑ y, p x y * Real.logb 2 (p x y)) =
      (∑ x, ∑ y, p x y * Real.logb 2 (p x y / (∑ y', p x y'))) +
        ∑ x, (∑ y, p x y) * Real.logb 2 (∑ y, p x y) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact row_split p x (fun y => hp.nonneg x y)
  rw [hA]
  ring

/-! ## 3. 条件熵的逐行分解 -/

/-- 条件熵按行分解：`H(Y|X) = ∑_x m_x · H(p(·|x))`，`m_x = ∑_y p(x,y)`。 -/
theorem condEntropy_eq_sum_mul_entropy {p : ι → κ → ℝ} (hp : IsJointPMF p) :
    condEntropy p = ∑ x, (∑ y, p x y) * entropy (fun y => p x y / (∑ y, p x y)) := by
  unfold condEntropy
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx0 : (∑ y, p x y) = 0
  · have hrowzero : ∀ y, p x y = 0 := by
      intro y
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hp.nonneg x j)).mp hx0
      exact hz y (Finset.mem_univ y)
    simp [hrowzero]
  · have hxpos : 0 < ∑ y, p x y :=
      lt_of_le_of_ne (Finset.sum_nonneg fun y _ => hp.nonneg x y) (Ne.symm hx0)
    exact row_cond_eq p x hxpos

/-! ## 4. `H(Y|X) ≤ H(Y)` -/

/-- 行条件熵 ≤ 与 `Y` 的边缘分布的交叉熵。 -/
private theorem row_entropy_le_crossEntropy {p : ι → κ → ℝ} (hp : IsJointPMF p) {x : ι}
    (hxpos : 0 < ∑ y, p x y) :
    entropy (fun y => p x y / (∑ y, p x y)) ≤
      crossEntropy (fun y => p x y / (∑ y, p x y)) (margY p) := by
  have hrow : ∀ y, 0 ≤ p x y := fun y => hp.nonneg x y
  refine entropy_le_crossEntropy _ _ (row_isPMF p hrow hxpos) (margY_isPMF hp) ?_
  intro y hy
  have hpy : p x y ≠ 0 := by
    intro h0
    exact hy (by simp [h0])
  have hle : p x y ≤ margY p y :=
    Finset.single_le_sum (f := fun x' => p x' y) (fun j _ => hp.nonneg j y) (Finset.mem_univ x)
  exact lt_of_lt_of_le (lt_of_le_of_ne (hp.nonneg x y) (Ne.symm hpy)) hle

/-- 加权交叉熵之和恰为边缘熵：`∑_x m_x · H(p(·|x), q) = H(q)`，`q = margY p`。 -/
private theorem sum_mul_crossEntropy_eq_entropy_margY {p : ι → κ → ℝ} (hp : IsJointPMF p) :
    ∑ x, (∑ y, p x y) * crossEntropy (fun y => p x y / (∑ y, p x y)) (margY p) =
      entropy (margY p) := by
  unfold crossEntropy entropy
  have hcancel : ∀ x y0, (∑ y, p x y) * (p x y0 / (∑ y, p x y)) = p x y0 := by
    intro x y0
    by_cases hx0 : (∑ y, p x y) = 0
    · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hp.nonneg x j)).mp hx0
      have hzy : p x y0 = 0 := hz y0 (Finset.mem_univ y0)
      simp [hx0, hzy]
    · have hxpos : 0 < ∑ y, p x y :=
        lt_of_le_of_ne (Finset.sum_nonneg fun y _ => hp.nonneg x y) (Ne.symm hx0)
      field_simp
  have hstep : ∀ x, (∑ y, p x y) * (-∑ y, (p x y / (∑ y, p x y)) * Real.logb 2 (margY p y)) =
      -∑ y, p x y * Real.logb 2 (margY p y) := by
    intro x
    rw [mul_neg, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun y _ => by rw [← mul_assoc, hcancel x y]
  rw [Finset.sum_congr rfl (fun x _ => hstep x), Finset.sum_neg_distrib, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul]
  rfl

/-- `H(Y|X) ≤ H(Y)`。 -/
theorem condEntropy_le_entropy_margY {p : ι → κ → ℝ} (hp : IsJointPMF p) :
    condEntropy p ≤ entropy (margY p) := by
  rw [condEntropy_eq_sum_mul_entropy hp]
  calc ∑ x, (∑ y, p x y) * entropy (fun y => p x y / (∑ y, p x y))
      ≤ ∑ x, (∑ y, p x y) * crossEntropy (fun y => p x y / (∑ y, p x y)) (margY p) := by
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx0 : (∑ y, p x y) = 0
        · simp [hx0]
        · have hxpos : 0 < ∑ y, p x y :=
            lt_of_le_of_ne (Finset.sum_nonneg fun y _ => hp.nonneg x y) (Ne.symm hx0)
          exact mul_le_mul_of_nonneg_left (row_entropy_le_crossEntropy hp hxpos) hxpos.le
    _ = entropy (margY p) := sum_mul_crossEntropy_eq_entropy_margY hp

/-! ## 5. 条件熵非负、单边界与次可加性 -/

/-- 条件熵非负：`0 ≤ H(Y|X)`。 -/
theorem condEntropy_nonneg {p : ι → κ → ℝ} (hp : IsJointPMF p) : 0 ≤ condEntropy p := by
  rw [condEntropy_eq_sum_mul_entropy hp]
  refine Finset.sum_nonneg fun x _ => ?_
  by_cases hx0 : (∑ y, p x y) = 0
  · simp [hx0]
  · have hxpos : 0 < ∑ y, p x y :=
      lt_of_le_of_ne (Finset.sum_nonneg fun y _ => hp.nonneg x y) (Ne.symm hx0)
    exact mul_nonneg hxpos.le (entropy_nonneg (row_isPMF p (fun y => hp.nonneg x y) hxpos))

/-- `H(X) ≤ H(X,Y)`。 -/
theorem entropy_margX_le_jointEntropy {p : ι → κ → ℝ} (hp : IsJointPMF p) :
    entropy (margX p) ≤ jointEntropy p := by
  rw [jointEntropy_eq_entropy_margX_add_condEntropy hp]
  linarith [condEntropy_nonneg hp]

/-- 次可加性：`H(X,Y) ≤ H(X) + H(Y)`。 -/
theorem jointEntropy_le_add {p : ι → κ → ℝ} (hp : IsJointPMF p) :
    jointEntropy p ≤ entropy (margX p) + entropy (margY p) := by
  rw [jointEntropy_eq_entropy_margX_add_condEntropy hp]
  linarith [condEntropy_le_entropy_margY hp]

/-! ## 6. 确定性粗粒化不增熵（DPI） -/

/-- 有限集上的 Jensen 型不等式：非负权重下 `∑ a log a ≤ (∑ a) log (∑ a)`。 -/
private theorem finset_sum_mul_logb_le {α : Type*} (s : Finset α) (a : α → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, a i * Real.logb 2 (a i) ≤
      (∑ i ∈ s, a i) * Real.logb 2 (∑ i ∈ s, a i) := by
  by_cases hS : ∑ i ∈ s, a i = 0
  · have hz : ∀ i ∈ s, a i = 0 := (Finset.sum_eq_zero_iff_of_nonneg ha).mp hS
    have hL : ∑ i ∈ s, a i * Real.logb 2 (a i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [hz i hi]
      simp
    rw [hL, hS]
    simp
  · have hSpos : 0 < ∑ i ∈ s, a i := lt_of_le_of_ne (Finset.sum_nonneg ha) (Ne.symm hS)
    have hterm : ∀ i ∈ s, a i * Real.logb 2 (a i) ≤
        a i * Real.logb 2 (∑ i ∈ s, a i) := by
      intro i hi
      by_cases hi0 : a i = 0
      · simp [hi0]
      · have hipos : 0 < a i := lt_of_le_of_ne (ha i hi) (Ne.symm hi0)
        have hle : a i ≤ ∑ i ∈ s, a i := Finset.single_le_sum ha hi
        have hlog : Real.logb 2 (a i) ≤ Real.logb 2 (∑ i ∈ s, a i) :=
          Real.logb_le_logb_of_le (by norm_num) hipos hle
        exact mul_le_mul_of_nonneg_left hlog (ha i hi)
    calc ∑ i ∈ s, a i * Real.logb 2 (a i)
        ≤ ∑ i ∈ s, a i * Real.logb 2 (∑ i ∈ s, a i) := Finset.sum_le_sum hterm
      _ = (∑ i ∈ s, a i) * Real.logb 2 (∑ i ∈ s, a i) := by
          rw [Finset.sum_mul]

section Pushforward

variable [DecidableEq κ]

/-- 确定性粗粒化不增熵：`H(g(X)) ≤ H(X)`。 -/
theorem entropy_pushforward_le {p : ι → ℝ} (hp : IsPMF p) (g : ι → κ) :
    entropy (pushforward p g) ≤ entropy p := by
  unfold entropy pushforward
  rw [neg_le_neg_iff]
  have hL : (∑ x, p x * Real.logb 2 (p x)) =
      ∑ y, ∑ x, if g x = y then p x * Real.logb 2 (p x) else 0 := by
    rw [← Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  rw [hL]
  refine Finset.sum_le_sum fun y _ => ?_
  have h1 : (∑ x, if g x = y then p x * Real.logb 2 (p x) else 0) =
      ∑ x ∈ Finset.univ.filter (fun x => g x = y), p x * Real.logb 2 (p x) := by
    rw [Finset.sum_filter]
  have h2 : (∑ x, if g x = y then p x else 0) =
      ∑ x ∈ Finset.univ.filter (fun x => g x = y), p x := by
    rw [Finset.sum_filter]
  rw [h1, h2]
  exact finset_sum_mul_logb_le _ p (fun i _ => hp.nonneg i)

end Pushforward

/-! ## 7. 互信息 -/

/-- 互信息等于边缘熵减条件熵：`I(X;Y) = H(Y) - H(Y|X)`。 -/
theorem mutualInfo_eq_entropy_sub_cond {p : ι → κ → ℝ} (hp : IsJointPMF p) :
    mutualInfo p = entropy (margY p) - condEntropy p := by
  unfold mutualInfo
  rw [jointEntropy_eq_entropy_margX_add_condEntropy hp]
  ring

/-- 互信息非负：`0 ≤ I(X;Y)`。 -/
theorem mutualInfo_nonneg {p : ι → κ → ℝ} (hp : IsJointPMF p) : 0 ≤ mutualInfo p := by
  rw [mutualInfo_eq_entropy_sub_cond hp]
  linarith [condEntropy_le_entropy_margY hp]

/-! ## 8. 二元熵 `H₂` -/

/-- 二元熵（bit）：`H₂(t) = -t log₂ t - (1-t) log₂ (1-t)`。 -/
noncomputable def binaryEntropy (t : ℝ) : ℝ :=
  -t * Real.logb 2 t - (1 - t) * Real.logb 2 (1 - t)

theorem binaryEntropy_symm (t : ℝ) : binaryEntropy (1 - t) = binaryEntropy t := by
  unfold binaryEntropy
  rw [show (1 : ℝ) - (1 - t) = t by ring]
  ring

theorem binaryEntropy_zero : binaryEntropy 0 = 0 := by
  unfold binaryEntropy
  simp

theorem binaryEntropy_one : binaryEntropy 1 = 0 := by
  unfold binaryEntropy
  simp

theorem binaryEntropy_nonneg (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ binaryEntropy t := by
  unfold binaryEntropy
  have h2 : 0 ≤ 1 - t := by linarith
  have h3 : 1 - t ≤ 1 := by linarith
  have hm1 : t * Real.logb 2 t ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h0 (Real.logb_nonpos (by norm_num) h0 h1)
  have hm2 : (1 - t) * Real.logb 2 (1 - t) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h2 (Real.logb_nonpos (by norm_num) h2 h3)
  linarith

theorem binaryEntropy_le_one (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    binaryEntropy t ≤ 1 := by
  have h2 : 0 ≤ 1 - t := by linarith
  have hp : IsPMF (fun b : Bool => if b then 1 - t else t) :=
    { nonneg := by
        intro b
        cases b with
        | false => simpa using h0
        | true => simpa using h2
      sum_eq_one := by
        rw [Fintype.sum_bool]
        simp }
  have hb := entropy_le_log_card (fun b : Bool => if b then 1 - t else t) hp
  have hent : entropy (fun b : Bool => if b then 1 - t else t) = binaryEntropy t := by
    unfold entropy binaryEntropy
    rw [Fintype.sum_bool]
    simp
    ring
  rw [hent, Fintype.card_bool] at hb
  have hlog : Real.logb 2 (2 : ℝ) = 1 := by
    rw [Real.logb]
    have hne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp
  simpa [hlog] using hb

/-! ## 9. 独立乘积的联合熵可加 -/

/-- 独立乘积可加：`H(X,Y) = H(X) + H(Y)`（`X ⟂ Y` 且边缘为 `P1, P2`）。 -/
theorem jointEntropy_product {P1 : ι → ℝ} {P2 : κ → ℝ} (h1 : IsPMF P1) (h2 : IsPMF P2) :
    jointEntropy (fun x y => P1 x * P2 y) = entropy P1 + entropy P2 := by
  rw [jointEntropy_eq_neg_sum]
  unfold entropy
  have hterm : ∀ x y, P1 x * P2 y * Real.logb 2 (P1 x * P2 y) =
      P1 x * P2 y * Real.logb 2 (P1 x) + P1 x * P2 y * Real.logb 2 (P2 y) := by
    intro x y
    by_cases hx : P1 x = 0
    · simp [hx]
    · by_cases hy : P2 y = 0
      · simp [hy]
      · rw [Real.logb_mul hx hy]
        ring
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => hterm x y))]
  simp only [Finset.sum_add_distrib]
  have hB1 : (∑ x, ∑ y, P1 x * P2 y * Real.logb 2 (P1 x)) =
      ∑ x, P1 x * Real.logb 2 (P1 x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, h2.sum_eq_one]
    ring
  have hB2 : (∑ x, ∑ y, P1 x * P2 y * Real.logb 2 (P2 y)) =
      ∑ y, P2 y * Real.logb 2 (P2 y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, h1.sum_eq_one]
    ring
  rw [hB1, hB2]
  ring

/-! ## 10. 条件 KL 散度 -/

/-- 条件 KL（bit）：`∑_x ∑_y p(x,y) log₂ ((p(x,y)/p(x)) / q(x,y))`。 -/
noncomputable def condKL (p q : ι → κ → ℝ) : ℝ :=
  ∑ x, ∑ y, p x y * Real.logb 2 ((p x y / margX p x) / q x y)

/-- 条件 KL 按行分解成各行的 KL 加权和。 -/
theorem condKL_eq_sum_mul_klDiv (p q : ι → κ → ℝ) (hp : IsJointPMF p) :
    condKL p q = ∑ x, margX p x * klDiv (fun y => p x y / margX p x) (q x) := by
  unfold condKL klDiv margX
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hc : (∑ y, p x y) * (p x y / (∑ y, p x y)) = p x y := by
    by_cases hx0 : (∑ y, p x y) = 0
    · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hp.nonneg x j)).mp hx0
      have hzy : p x y = 0 := hz y (Finset.mem_univ y)
      simp [hx0, hzy]
    · have hxpos : 0 < ∑ y, p x y :=
        lt_of_le_of_ne (Finset.sum_nonneg fun y _ => hp.nonneg x y) (Ne.symm hx0)
      field_simp
  rw [← mul_assoc, hc]

/-- 条件 KL 非负（次概率 Gibbs，逐行）。 -/
theorem condKL_nonneg {p q : ι → κ → ℝ} (hp : IsJointPMF p) (hq0 : ∀ x y, 0 ≤ q x y)
    (hqsum : ∀ x, ∑ y, q x y ≤ 1) (hqpos : ∀ x y, p x y ≠ 0 → 0 < q x y) :
    0 ≤ condKL p q := by
  rw [condKL_eq_sum_mul_klDiv p q hp]
  refine Finset.sum_nonneg fun x _ => ?_
  by_cases hx0 : margX p x = 0
  · simp [hx0]
  · have hxpos : 0 < margX p x :=
      lt_of_le_of_ne (Finset.sum_nonneg fun y _ => hp.nonneg x y) (Ne.symm hx0)
    have hqpos' : ∀ y, (fun y => p x y / margX p x) y ≠ 0 → 0 < q x y := by
      intro y hy
      refine hqpos x y ?_
      intro hpy
      exact hy (by simp [hpy])
    exact mul_nonneg hxpos.le (klDiv_subprob_nonneg (fun y => p x y / margX p x) (q x)
      (row_isPMF p (fun y => hp.nonneg x y) hxpos) (hq0 x) hqpos' (hqsum x))

/-! ## 11. 支撑集上的熵上界 -/

/-- 若 `P` 的支撑包含于有限集 `S`，则 `H(P) ≤ log₂ |S|`。 -/
theorem entropy_le_log_card_of_support {P : ι → ℝ} (hp : IsPMF P) (S : Finset ι)
    (hsupp : ∀ i, i ∉ S → P i = 0) :
    entropy P ≤ Real.logb 2 (S.card : ℝ) := by
  by_cases hS0 : S.card = 0
  · have hSP : S = ∅ := Finset.card_eq_zero.mp hS0
    have hz : ∀ i, P i = 0 := fun i => hsupp i (by simp [hSP])
    have hent : entropy P = 0 := by
      unfold entropy
      simp [hz]
    rw [hent, hS0]
    simp
  · have hSpos : 0 < (S.card : ℝ) := by
      have hpos : 0 < S.card := Nat.pos_of_ne_zero hS0
      exact_mod_cast hpos
    set c : ℝ := (S.card : ℝ) with hc
    have hcpos : 0 < c := by rw [hc]; exact hSpos
    have hq : IsPMF (fun i => if i ∈ S then c⁻¹ else 0) :=
      { nonneg := by
          intro i
          by_cases hi : i ∈ S
          · simp [hi]
            positivity
          · simp [hi]
        sum_eq_one := by
          have h1 : (∑ i, if i ∈ S then c⁻¹ else 0) = ∑ i ∈ S, c⁻¹ := by
            rw [← Finset.sum_filter]
            congr 1
            ext i
            simp
          rw [h1, Finset.sum_const, nsmul_eq_mul]
          have hcard : (S.card : ℝ) * c⁻¹ = 1 := by
            rw [← hc]
            field_simp
          simpa using hcard }
    have hqpos : ∀ i, P i ≠ 0 → 0 < (fun i => if i ∈ S then c⁻¹ else 0) i := by
      intro i hi
      have hiS : i ∈ S := by
        by_contra hni
        exact hi (hsupp i hni)
      simp [hiS]
      positivity
    have hle := entropy_le_crossEntropy P (fun i => if i ∈ S then c⁻¹ else 0) hp hq hqpos
    have hce : crossEntropy P (fun i => if i ∈ S then c⁻¹ else 0) = Real.logb 2 c := by
      unfold crossEntropy
      have hterm : ∀ i, P i * Real.logb 2 (if i ∈ S then c⁻¹ else 0) =
          if i ∈ S then P i * Real.logb 2 c⁻¹ else 0 := by
        intro i
        by_cases hi : i ∈ S
        · simp [hi]
        · simp [hi, hsupp i hi]
      rw [Finset.sum_congr rfl (fun i _ => hterm i)]
      have h2 : (∑ i, if i ∈ S then P i * Real.logb 2 c⁻¹ else 0) =
          ∑ i ∈ S, P i * Real.logb 2 c⁻¹ := by
        rw [← Finset.sum_filter]
        congr 1
        ext i
        simp
      rw [h2, ← Finset.sum_mul]
      have hsumS : ∑ i ∈ S, P i = 1 := by
        rw [← hp.sum_eq_one]
        exact Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => hsupp i hi)
      rw [hsumS, Real.logb_inv]
      ring
    calc entropy P ≤ crossEntropy P (fun i => if i ∈ S then c⁻¹ else 0) := hle
      _ = Real.logb 2 c := hce
      _ = Real.logb 2 (S.card : ℝ) := by rw [hc]

end MathlibEnv.Entropy
