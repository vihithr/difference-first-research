/-
# Track 4b: Softmax 交叉熵的精确梯度与零概率发散定理

本模块对应总规划 T4.2。设 `k : ℕ`，`p z : Fin k → ℝ`，`p` 是 `IsPMF`。

* `softmax z y = exp (z y) / ∑ j, exp (z j)`；
* 交叉熵损失（bit）`softmaxLoss p z = -∑ y, p y * log₂ (softmax z y)`。

主要结果：

1. `softmaxLoss_ge_entropy`：`entropy p ≤ softmaxLoss p z`（Gibbs 不等式）。
2. `softmaxLoss_hasDerivAt`：精确偏导
   `∂L/∂z_y = (1 / ln 2) * (softmax z y - p y)`，
   严格写成 `HasDerivAt (fun t => softmaxLoss p (Function.update z y t)) ... (z y)`。
3. `softmaxLoss_eq_entropy_iff`：`(∀ y, softmax z y = p y) ↔ softmaxLoss p z = entropy p`；
   `softmax_grad_eq_zero_iff`：梯度全零 `↔ softmax z = p`。
4. `softmaxLoss_gt_entropy_of_zero`：若 `p` 有零元，则 `entropy p < softmaxLoss p z` 对任意 `z`
   成立（交叉熵损失没有有限最小值点）。
-/
import MathlibEnv.Common

open Finset
open scoped BigOperators
open Classical

namespace MathlibEnv.Track4b

/-! ## 1. 定义：softmax 与交叉熵损失 -/

/-- Softmax 函数：`softmax z y = exp (z y) / ∑ j, exp (z j)`。 -/
noncomputable def softmax {k : ℕ} (z : Fin k → ℝ) (y : Fin k) : ℝ :=
  Real.exp (z y) / ∑ j, Real.exp (z j)

/-- 交叉熵损失（bit）：`softmaxLoss p z = -∑ y, p y * log₂ (softmax z y)`。 -/
noncomputable def softmaxLoss {k : ℕ} (p z : Fin k → ℝ) : ℝ :=
  -∑ y, p y * Real.logb 2 (softmax z y)

/-! ## 2. Softmax 的基本性质 -/

/-- softmax 恒正。 -/
theorem softmax_pos {k : ℕ} (z : Fin k → ℝ) (y : Fin k) : 0 < softmax z y := by
  have hS : 0 < ∑ j, Real.exp (z j) :=
    lt_of_lt_of_le (Real.exp_pos (z y))
      (Finset.single_le_sum (fun j _ => (Real.exp_pos (z j)).le) (Finset.mem_univ y))
  exact div_pos (Real.exp_pos (z y)) hS

/-- softmax 的分母恒正（指标类型非空时）。 -/
theorem sum_exp_pos {k : ℕ} (h : Nonempty (Fin k)) (z : Fin k → ℝ) :
    0 < ∑ j, Real.exp (z j) :=
  Finset.sum_pos (fun j _ => Real.exp_pos (z j)) (Finset.univ_nonempty_iff.mpr h)

/-- softmax 各项之和为 1。 -/
theorem softmax_sum_one {k : ℕ} (h : Nonempty (Fin k)) (z : Fin k → ℝ) :
    ∑ y, softmax z y = 1 := by
  have hS : (∑ j, Real.exp (z j)) ≠ 0 := (sum_exp_pos h z).ne'
  unfold softmax
  rw [← Finset.sum_div]
  exact div_self hS

/-- softmax 是一个概率分布。 -/
theorem softmax_isPMF {k : ℕ} (h : Nonempty (Fin k)) (z : Fin k → ℝ) :
    IsPMF (softmax z) where
  nonneg y := (softmax_pos z y).le
  sum_eq_one := softmax_sum_one h z

/-- `IsPMF` 蕴含指标类型非空。 -/
theorem nonempty_fin_of_isPMF {k : ℕ} {p : Fin k → ℝ} (hp : IsPMF p) :
    Nonempty (Fin k) := by
  rw [← Finset.univ_nonempty_iff, Finset.nonempty_iff_ne_empty]
  intro hempty
  have hzero : (∑ i, p i) = 0 := by rw [hempty]; simp
  rw [hp.sum_eq_one] at hzero
  exact one_ne_zero hzero

/-! ## 3. 交叉熵损失与熵、KL 的关系 -/

/-- 损失就是 `p` 关于 softmax 的交叉熵。 -/
theorem softmaxLoss_eq_crossEntropy {k : ℕ} (p z : Fin k → ℝ) :
    softmaxLoss p z = crossEntropy p (softmax z) := rfl

/-- **精确拆解**：`L(p, z) = H(p) + D(p ‖ softmax z)`。 -/
theorem softmaxLoss_eq_entropy_add_kl {k : ℕ} (p z : Fin k → ℝ) :
    softmaxLoss p z = entropy p + klDiv p (softmax z) := by
  rw [softmaxLoss_eq_crossEntropy]
  exact crossEntropy_eq_entropy_add_kl p (softmax z) (fun i _ => softmax_pos z i)

/-! ## 4. 下界：交叉熵损失 ≥ 熵（Gibbs 不等式） -/

/-- **T4.2-1（下界）**：`entropy p ≤ softmaxLoss p z`。 -/
theorem softmaxLoss_ge_entropy {k : ℕ} {p z : Fin k → ℝ} (hp : IsPMF p) :
    entropy p ≤ softmaxLoss p z := by
  have hne := nonempty_fin_of_isPMF hp
  have hq : IsPMF (softmax z) := softmax_isPMF hne z
  have hqpos : ∀ i, p i ≠ 0 → 0 < softmax z i := fun i _ => softmax_pos z i
  have h := entropy_le_crossEntropy p (softmax z) hp hq hqpos
  rwa [softmaxLoss_eq_crossEntropy]

/-! ## 5. 零概率发散：若 `p` 有零元则损失严格大于熵 -/

/-- 辅助：若 `p` 有零元且 `q` 全正，则 `klDiv p q > 0`。 -/
theorem klDiv_pos_of_exists_zero {k : ℕ} {p q : Fin k → ℝ} (hp : IsPMF p)
    (hq : IsPMF q) (hqpos : ∀ i, 0 < q i) {i0 : Fin k} (h0 : p i0 = 0) :
    0 < klDiv p q := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hqpos' : ∀ i, p i ≠ 0 → 0 < q i := fun i _ => hqpos i
  -- 逐项用 `log x ≤ x - 1`
  have hterm : ∀ i, p i * Real.log (q i / p i) ≤
      (if p i = 0 then (0 : ℝ) else q i) - p i := by
    intro i
    by_cases hp0 : p i = 0
    · simp [hp0, Real.log_zero]
    · have hppos : 0 < p i := lt_of_le_of_ne (hp.nonneg i) (Ne.symm hp0)
      have h1 := Real.log_le_sub_one_of_pos (div_pos (hqpos' i hp0) hppos)
      have h2 := mul_le_mul_of_nonneg_left h1 hppos.le
      have h3 : p i * (q i / p i - 1) = (if p i = 0 then (0 : ℝ) else q i) - p i := by
        rw [ite_eq_right hp0]
        field_simp [hppos.ne']
      rwa [h3] at h2
  have hsum_le : ∑ i, p i * Real.log (q i / p i) ≤
      ∑ i, ((if p i = 0 then (0 : ℝ) else q i) - p i) :=
    Finset.sum_le_sum fun i _ => hterm i
  -- 右侧化成 `-∑ i, (if p i = 0 then q i else 0)`
  have hRHS : ∑ i, ((if p i = 0 then (0 : ℝ) else q i) - p i) =
      -(∑ i, (if p i = 0 then q i else 0)) := by
    rw [Finset.sum_sub_distrib]
    have hsplit : ∑ i, (if p i = 0 then (0 : ℝ) else q i) =
        ∑ i, (q i - (if p i = 0 then q i else 0)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : p i = 0 <;> simp [h]
    rw [hsplit, Finset.sum_sub_distrib, hq.sum_eq_one, hp.sum_eq_one]
    ring
  -- 支撑外的质量严格为正
  have hUpos : 0 < ∑ i, (if p i = 0 then q i else 0) := by
    have hle : (if p i0 = 0 then q i0 else 0) ≤ ∑ i, (if p i = 0 then q i else 0) :=
      Finset.single_le_sum (f := fun i => (if p i = 0 then q i else 0))
        (fun i _ => by split_ifs with h <;> [exact (hq.nonneg i); exact le_refl 0])
        (Finset.mem_univ i0)
    have hle' : q i0 ≤ ∑ i, (if p i = 0 then q i else 0) := by simpa [h0] using hle
    exact lt_of_lt_of_le (hqpos i0) hle'
  have hsum_neg : ∑ i, p i * Real.log (q i / p i) < 0 := by
    rw [hRHS] at hsum_le
    linarith
  rw [klDiv_eq_neg_log_sum p q hqpos']
  exact div_pos (by linarith) hlog2pos

/-- **T4.2-4（零概率发散）**：若 `p y0 = 0`，则对任意 `z`，`entropy p < softmaxLoss p z`。 -/
theorem softmaxLoss_gt_entropy_of_zero {k : ℕ} {p z : Fin k → ℝ} (hp : IsPMF p)
    {y0 : Fin k} (hy0 : p y0 = 0) :
    entropy p < softmaxLoss p z := by
  have hne := nonempty_fin_of_isPMF hp
  have hq : IsPMF (softmax z) := softmax_isPMF hne z
  have hkl : 0 < klDiv p (softmax z) :=
    klDiv_pos_of_exists_zero hp hq (fun i => softmax_pos z i) hy0
  have h := softmaxLoss_eq_entropy_add_kl p z
  linarith

/-- **T4.2-4（零概率发散，存在量词形式）**：若 `∃ y, p y = 0`，则对任意 `z`，
`entropy p < softmaxLoss p z`。 -/
theorem softmaxLoss_gt_entropy_of_exists_zero {k : ℕ} {p : Fin k → ℝ} (hp : IsPMF p)
    (hzero : ∃ y, p y = 0) (z : Fin k → ℝ) :
    entropy p < softmaxLoss p z := by
  obtain ⟨y0, hy0⟩ := hzero
  exact softmaxLoss_gt_entropy_of_zero (z := z) hp hy0

/-! ## 6. 驻点刻画 -/

/-- **T4.2-3a（驻点刻画）**：softmax 恰好等于 `p` 当且仅当损失取到下界（熵）。 -/
theorem softmaxLoss_eq_entropy_iff {k : ℕ} {p z : Fin k → ℝ} (hp : IsPMF p) :
    (∀ y, softmax z y = p y) ↔ softmaxLoss p z = entropy p := by
  have hne := nonempty_fin_of_isPMF hp
  have hq : IsPMF (softmax z) := softmax_isPMF hne z
  have hqpos : ∀ i, p i ≠ 0 → 0 < softmax z i := fun i _ => softmax_pos z i
  constructor
  · intro hEq
    have hkl : klDiv p (softmax z) = 0 := by
      rw [klDiv_eq_zero_iff p (softmax z) hp hq hqpos]
      intro i _
      exact (hEq i).symm
    rw [softmaxLoss_eq_entropy_add_kl p z, hkl]
    ring
  · intro hL
    have hnozero : ∀ i, p i ≠ 0 := by
      intro i hi
      have hstrict := softmaxLoss_gt_entropy_of_zero (z := z) hp hi
      linarith
    have hkl : klDiv p (softmax z) = 0 := by
      have h := softmaxLoss_eq_entropy_add_kl p z
      linarith
    have hsupp := (klDiv_eq_zero_iff p (softmax z) hp hq hqpos).mp hkl
    intro y
    exact (hsupp y (hnozero y)).symm

/-- **T4.2-3b（梯度全零 ⟺ softmax = p）**。 -/
theorem softmax_grad_eq_zero_iff {k : ℕ} (p z : Fin k → ℝ) :
    (∀ y, (1 / Real.log 2) * (softmax z y - p y) = 0) ↔ (∀ y, softmax z y = p y) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hinv : (1 / Real.log 2) ≠ 0 := one_div_ne_zero hlog2
  constructor
  · intro h y
    have hy := h y
    have h0 : softmax z y - p y = 0 := (mul_eq_zero.mp hy).resolve_left hinv
    linarith
  · intro h y
    rw [h y, sub_self, mul_zero]

/-! ## 7. 精确梯度 -/

/-- 辅助：`fun t => exp t / (exp t + C)` 的导数。 -/
theorem hasDerivAt_exp_div_exp_add (C : ℝ) (hC : 0 ≤ C) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp s / (Real.exp s + C))
      (Real.exp t * C / (Real.exp t + C) ^ 2) t := by
  have hden : Real.exp t + C ≠ 0 := by
    have h1 := Real.exp_pos t
    linarith
  have h : HasDerivAt (fun s : ℝ => Real.exp s / (Real.exp s + C))
      ((Real.exp t * (Real.exp t + C) - Real.exp t * Real.exp t) /
        (Real.exp t + C) ^ 2) t :=
    (Real.hasDerivAt_exp t).div ((Real.hasDerivAt_exp t).add_const C) hden
  refine h.congr_deriv ?_
  have hnum : Real.exp t * (Real.exp t + C) - Real.exp t * Real.exp t = Real.exp t * C := by
    ring
  rw [hnum]

/-- 辅助：`fun t => log (exp t / (exp t + C))` 的导数。 -/
theorem hasDerivAt_log_exp_div (C : ℝ) (hC : 0 ≤ C) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.log (Real.exp s / (Real.exp s + C)))
      (1 - Real.exp t / (Real.exp t + C)) t := by
  have hden : Real.exp t + C ≠ 0 := by
    have h1 := Real.exp_pos t
    linarith
  have hnum : Real.exp t ≠ 0 := Real.exp_ne_zero t
  have hratio : Real.exp t / (Real.exp t + C) ≠ 0 := div_ne_zero hnum hden
  have h := (hasDerivAt_exp_div_exp_add C hC t).log hratio
  refine h.congr_deriv ?_
  field_simp [hnum, hden]
  ring

/-- 辅助：`fun t => log (c / (exp t + C))`（`c ≠ 0`）的导数。 -/
theorem hasDerivAt_log_const_div (C : ℝ) (hC : 0 ≤ C) (c : ℝ) (hc : c ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.log (c / (Real.exp s + C)))
      (-(Real.exp t / (Real.exp t + C))) t := by
  have hden : Real.exp t + C ≠ 0 := by
    have h1 := Real.exp_pos t
    linarith
  have hratio : c / (Real.exp t + C) ≠ 0 := div_ne_zero hc hden
  have h1 : HasDerivAt (fun s : ℝ => c / (Real.exp s + C))
      (-(c * Real.exp t) / (Real.exp t + C) ^ 2) t := by
    have h0 : HasDerivAt (fun s : ℝ => c / (Real.exp s + C))
        ((0 * (Real.exp t + C) - c * Real.exp t) / (Real.exp t + C) ^ 2) t :=
      (hasDerivAt_const t c).div ((Real.hasDerivAt_exp t).add_const C) hden
    refine h0.congr_deriv ?_
    field_simp
    ring
  have h2 := h1.log hratio
  refine h2.congr_deriv ?_
  field_simp [hc, hden]

/-- **T4.2-2（精确梯度）**：对任意坐标 `y`，
`d/dt L(p, update z y t)|_{t = z y} = (1 / ln 2) * (softmax z y - p y)`。 -/
theorem softmaxLoss_hasDerivAt {k : ℕ} {p z : Fin k → ℝ} (hp : IsPMF p) (y : Fin k) :
    HasDerivAt (fun t : ℝ => softmaxLoss p (Function.update z y t))
      ((1 / Real.log 2) * (softmax z y - p y)) (z y) := by
  set C : ℝ := ∑ j ∈ Finset.univ.erase y, Real.exp (z j) with hC
  have hCnonneg : 0 ≤ C := by
    rw [hC]
    exact Finset.sum_nonneg fun j _ => (Real.exp_pos (z j)).le
  -- (a) 分母：`∑ j, exp ((update z y s) j) = exp s + C`
  have hsum_update : ∀ s : ℝ,
      (∑ j, Real.exp ((Function.update z y s) j)) = Real.exp s + C := by
    intro s
    have h1 : Real.exp ((Function.update z y s) y) = Real.exp s := by
      rw [Function.update_apply, ite_eq_left rfl]
    have h2 : (∑ j ∈ Finset.univ.erase y,
        Real.exp ((Function.update z y s) j)) = C := by
      rw [hC]
      exact Finset.sum_congr rfl fun j hj => by
        rw [Function.update_apply, ite_eq_right (Finset.ne_of_mem_erase hj)]
    rw [← Finset.add_sum_erase Finset.univ
      (fun j => Real.exp ((Function.update z y s) j)) (Finset.mem_univ y), h1, h2]
  -- (b) 自身坐标与其余坐标的 softmax
  have hself : ∀ s : ℝ,
      softmax (Function.update z y s) y = Real.exp s / (Real.exp s + C) := by
    intro s
    unfold softmax
    rw [Function.update_apply, ite_eq_left rfl, hsum_update s]
  have hother : ∀ (s : ℝ) (j : Fin k), j ≠ y →
      softmax (Function.update z y s) j = Real.exp (z j) / (Real.exp s + C) := by
    intro s j hj
    unfold softmax
    rw [Function.update_apply, ite_eq_right hj, hsum_update s]
  -- (c) 把损失写成自然对数形式
  have hlogform : ∀ u : Fin k → ℝ, softmaxLoss p u =
      -(1 / Real.log 2) * ∑ j, p j * Real.log (softmax u j) := by
    intro u
    unfold softmaxLoss
    have hterm : ∀ j, p j * Real.logb 2 (softmax u j) =
        p j * Real.log (softmax u j) / Real.log 2 := by
      intro j
      rw [Real.logb]
      ring
    rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.sum_div]
    ring
  -- (d) 损失在 `update z y s` 处的显式表达式
  have hloss : ∀ s : ℝ, softmaxLoss p (Function.update z y s) =
      -(1 / Real.log 2) * (p y * Real.log (Real.exp s / (Real.exp s + C)) +
        ∑ j ∈ Finset.univ.erase y,
          p j * Real.log (Real.exp (z j) / (Real.exp s + C))) := by
    intro s
    rw [hlogform (Function.update z y s)]
    congr 1
    have h1 : p y * Real.log (softmax (Function.update z y s) y) =
        p y * Real.log (Real.exp s / (Real.exp s + C)) := by rw [hself s]
    have h2 : (∑ j ∈ Finset.univ.erase y,
        p j * Real.log (softmax (Function.update z y s) j)) =
        ∑ j ∈ Finset.univ.erase y,
          p j * Real.log (Real.exp (z j) / (Real.exp s + C)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hother s j (Finset.ne_of_mem_erase hj)]
    rw [← Finset.add_sum_erase Finset.univ
      (fun j => p j * Real.log (softmax (Function.update z y s) j)) (Finset.mem_univ y),
      h1, h2]
  -- (e) 对任意 `t` 的导数
  have hmain : ∀ t : ℝ, HasDerivAt (fun s : ℝ => softmaxLoss p (Function.update z y s))
      ((1 / Real.log 2) * (Real.exp t / (Real.exp t + C) - p y)) t := by
    intro t
    have hF : HasDerivAt (fun s : ℝ =>
        p y * Real.log (Real.exp s / (Real.exp s + C)) +
        ∑ j ∈ Finset.univ.erase y,
          p j * Real.log (Real.exp (z j) / (Real.exp s + C)))
        (p y * (1 - Real.exp t / (Real.exp t + C)) +
          ∑ j ∈ Finset.univ.erase y,
            p j * (-(Real.exp t / (Real.exp t + C)))) t := by
      refine HasDerivAt.add ?_ ?_
      · exact (hasDerivAt_log_exp_div C hCnonneg t).const_mul (p y)
      · exact HasDerivAt.fun_sum (u := Finset.univ.erase y) fun j _ =>
          (hasDerivAt_log_const_div C hCnonneg (Real.exp (z j)) (Real.exp_ne_zero (z j))
            t).const_mul (p j)
    have hsum_erase : (∑ j ∈ Finset.univ.erase y, p j) = 1 - p y := by
      have h := Finset.add_sum_erase Finset.univ p (Finset.mem_univ y)
      rw [hp.sum_eq_one] at h
      linarith
    have hfactor : (∑ j ∈ Finset.univ.erase y,
        p j * (-(Real.exp t / (Real.exp t + C)))) =
        (-(Real.exp t / (Real.exp t + C))) * ∑ j ∈ Finset.univ.erase y, p j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hval : (p y * (1 - Real.exp t / (Real.exp t + C)) +
        ∑ j ∈ Finset.univ.erase y,
          p j * (-(Real.exp t / (Real.exp t + C)))) =
        p y - Real.exp t / (Real.exp t + C) := by
      rw [hfactor, hsum_erase]
      ring
    have hcomp : HasDerivAt (fun s : ℝ => -(1 / Real.log 2) *
        (p y * Real.log (Real.exp s / (Real.exp s + C)) +
          ∑ j ∈ Finset.univ.erase y,
            p j * Real.log (Real.exp (z j) / (Real.exp s + C))))
        ((1 / Real.log 2) * (Real.exp t / (Real.exp t + C) - p y)) t := by
      have h2 := hF.const_mul (-(1 / Real.log 2))
      have h3 : (-(1 / Real.log 2)) * (p y * (1 - Real.exp t / (Real.exp t + C)) +
          ∑ j ∈ Finset.univ.erase y,
            p j * (-(Real.exp t / (Real.exp t + C)))) =
          (1 / Real.log 2) * (Real.exp t / (Real.exp t + C) - p y) := by
        rw [hval]
        ring
      exact h2.congr_deriv h3
    have hev : (fun s : ℝ => softmaxLoss p (Function.update z y s)) =ᶠ[nhds t]
        (fun s : ℝ => -(1 / Real.log 2) *
          (p y * Real.log (Real.exp s / (Real.exp s + C)) +
            ∑ j ∈ Finset.univ.erase y,
              p j * Real.log (Real.exp (z j) / (Real.exp s + C)))) :=
      Filter.Eventually.of_forall fun s => hloss s
    exact (Filter.EventuallyEq.hasDerivAt_iff hev).mpr hcomp
  -- (f) 在 `t = z y` 处取值：`exp (z y) / (exp (z y) + C) = softmax z y`
  have hz : softmax z y = Real.exp (z y) / (Real.exp (z y) + C) := by
    unfold softmax
    rw [← hsum_update (z y), Function.update_eq_self]
  have hfinal := hmain (z y)
  rwa [← hz] at hfinal

end MathlibEnv.Track4b
