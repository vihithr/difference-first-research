/-
# MathlibEnv.V4.LocalLossExact

V4 题书 §6.D1「反例对照」的**定量精确值**：等频三位奇偶 vs 三位多数。

题书原文（§6.D1 反例对照）：等频三位奇偶和三位多数，两个任务的每个类别都占 4 个点，
一阶重构都扩到 8 个点，故 `B_1 = 1`；但线性 Logistic 读出的最优损失分别为 `1` 和 `0`。

本文件导入已定稿的 `MathlibEnv.V4.LocalLoss`，使用其中**既有定义**
（`IsLocalScore` / `sm` / `expCE` / `Lstar` / `detP` / `parity3` / `majority3` / `majScore` /
`localB`），把上述定量断言做成机器检查的定理，不重新定义模型。

## 主要结果

1. **奇偶 = 1 bit（完整）**
   * `parity3_expCE_ge_one`：对**任意**一阶局部加性 Softmax 打分 `a`（`IsLocalScore 3 1 a`），
     期望交叉熵 `expCE (detP parity3) a ≥ 1`。
     证明用题书指定的 Jensen/AM-GM 路线：
     - `sum_paritySign_eq_zero` / `sum_paritySign_mul_bit`：奇偶符号在立方体上零均值，
       且与每个坐标正交（翻转坐标配对）；
     - `sum_paritySign_mul_affine`：对任意仿射差分 `c + ∑ w_i s_i`，
       `E[χ_012(s)·(c + ∑ w_i s_i)] = 0`（`localScore_affine` 给出标签差的仿射形式）；
     - `logb_two_one_add_exp_neg_ge`：单变量下界 `log₂(1+e^{-x}) ≥ 1 - x/(2 ln 2)`
       （等价于 AM-GM：`1+t² ≥ 2t`，`t = e^{-x/2}`）；
     - 求和即得 `1`；`parity3_expCE_zero_score` 证明零打分（w=0）恰好取到 `1`；
       `parity3_Lstar_eq_one`：`Lstar (detP parity3) 1 = 1`（精确下确界）。
2. **多数 = 0 bit（完整）**
   * `majority3_expCE_scaled_le`：取打分 `M · majScore`（`M : ℕ`），
     期望交叉熵 `≤ log₂(1 + e^{-2M})`；
   * `majority3_expCE_scaled_tendsto`：随 `M → ∞` 该期望交叉熵 `→ 0`
     （夹逼：`0 ≤ expCE ≤ log₂(1+e^{-2M}) → 0`）；
   * `majority3_Lstar_eq_zero`：`Lstar (detP majority3) 1 = 0`（精确下确界）。
3. **对照（完整）**
   * `d1_counterexample_exact`：
     `localB (detP parity3) 1 = 1 ∧ localB (detP majority3) 1 = 1 ∧
      Lstar (detP parity3) 1 = 1 ∧ Lstar (detP majority3) 1 = 0`。
     即：同是 `B_1 = 1`（引用的 `d1_counterexample_B1`），一阶重构给出相同的信息量上界，
     但线性 Logistic 读出的**最优损失可以 1 对 0**（一阶局部得分既足以严格分离多数，
     又对奇偶严格无分离）。

## 说明与 PARTIAL

* 全部定理都是**完整量词**，无 `sorry` / `admit` / `axiom` / `native_decide` /
  `unsafe` / `implemented_by` / `extern`；所有有限陈述用 `decide` 或显式求和完成，
  实数不等式用 `linarith` / `nlinarith` / Mathlib 的 `Real.log` 引理完成。
* `B_1 = 1` 由 `LocalLoss.d1_counterexample_B1` 提供（本文件不重复证明，只在
  `d1_counterexample_exact` 中引用）。
* PARTIAL：本文件证明的是**下确界** `Lstar` 的精确值（`Lstar` 按 `LocalLoss` 定义取
  `sInf`，允许有限参数族达不到的极限）。奇偶的 `1` 与多数的 `0` 都分别有有限打分达到
  （奇偶用零打分，多数只证明 `t → ∞` 的极限过程，有限 `M` 一般达不到 `0`——这与
  `Lstar` 的 `sInf` 语义一致，不是缺口）。
* PARTIAL：题书的 `L_r^* = B_r` 取等条件（`d1_mask_tight_iff`）不在本文件范围内，
  `LocalLoss` 已标注其为 PARTIAL；本文件只做反例对照的**数值**部分。
-/
import MathlibEnv.V4.LocalLoss
import MathlibEnv.Common

open Finset
open scoped BigOperators
open Classical

namespace MathlibEnv.V4

/-! ## 1. 奇偶符号与翻转对称 -/

/-- Bool 的实值 `±1` 符号：`true ↦ 1`，`false ↦ -1`。 -/
noncomputable def sgnR (b : Bool) : ℝ := if b then (1 : ℝ) else -1

@[simp] theorem sgnR_true : sgnR true = 1 := rfl

@[simp] theorem sgnR_false : sgnR false = -1 := rfl

theorem sgnR_not (b : Bool) : sgnR (!b) = -sgnR b := by
  cases b <;> simp [sgnR]

/-- 三位奇偶任务的 `±1` 符号：`parity3 s = true ↦ 1`，`false ↦ -1`。 -/
noncomputable def paritySign (s : Cube 3) : ℝ := sgnR (parity3 s)

theorem sgnR_parity3 (s : Cube 3) : sgnR (parity3 s) = paritySign s := rfl

/-- 翻转任意一位都会翻转奇偶符号。 -/
theorem parity3_flipAt : ∀ (i : Fin 3) (s : Cube 3), parity3 (flipAt i s) = !parity3 s := by
  decide

theorem paritySign_flipAt (i : Fin 3) (s : Cube 3) :
    paritySign (flipAt i s) = -paritySign s := by
  unfold paritySign
  rw [parity3_flipAt]
  cases parity3 s <;> norm_num [sgnR]

/-! ## 2. 奇偶符号的零均值与坐标正交性

这两个矩恒等式是奇偶不能一阶分离、且读出的**一阶矩**为零的来源。
两者都用「翻转一个坐标配对」的对称性完成，避免对 8 个点做实数枚举。 -/

/-- 奇偶符号在全体输入上均值为零。 -/
theorem sum_paritySign_eq_zero : ∑ s : Cube 3, paritySign s = 0 := by
  have hcomp : ∑ s : Cube 3, paritySign (flipAt 0 s) = ∑ s : Cube 3, paritySign s := by
    have := Equiv.sum_comp (flipAt_involutive (0 : Fin 3)).toPerm paritySign
    simpa using this
  have hflip : ∑ s : Cube 3, paritySign (flipAt 0 s) = ∑ s : Cube 3, -paritySign s :=
    Finset.sum_congr rfl fun s _ => paritySign_flipAt 0 s
  rw [hflip, Finset.sum_neg_distrib] at hcomp
  linarith

/-- 翻转 `j` 时不改变第 `i` 个坐标（`i ≠ j`）。 -/
theorem flipAt_apply_of_ne {i j : Fin 3} (h : i ≠ j) (s : Cube 3) :
    flipAt j s i = s i :=
  Function.update_of_ne h _ _

/-- 奇偶符号与每个坐标指示正交：`E[χ_012(s) · s_i] = 0`。 -/
theorem sum_paritySign_mul_bit (i : Fin 3) :
    ∑ s : Cube 3, paritySign s * (if s i then (1 : ℝ) else 0) = 0 := by
  obtain ⟨j, hji⟩ : ∃ j : Fin 3, j ≠ i := by
    fin_cases i
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  set F : Cube 3 → ℝ := fun s => paritySign s * (if s i then (1 : ℝ) else 0) with hF
  have hcomp : ∑ s : Cube 3, F (flipAt j s) = ∑ s : Cube 3, F s := by
    have := Equiv.sum_comp (flipAt_involutive j).toPerm F
    simpa using this
  have hflip : ∑ s : Cube 3, F (flipAt j s) = ∑ s : Cube 3, -F s := by
    refine Finset.sum_congr rfl fun s _ => ?_
    have hsign : paritySign (flipAt j s) = -paritySign s := paritySign_flipAt j s
    have hbit : (if (flipAt j s) i then (1 : ℝ) else 0) =
        (if s i then (1 : ℝ) else 0) := by
      rw [flipAt_apply_of_ne (Ne.symm hji)]
    simp only [hF, hsign, hbit]
    ring
  rw [hflip, Finset.sum_neg_distrib] at hcomp
  linarith

/-- 奇偶符号与任意仿射差分正交：`E[χ_012(s)·(c + ∑_i w_i s_i)] = 0`。 -/
theorem sum_paritySign_mul_affine (c : ℝ) (u : Fin 3 → ℝ) :
    ∑ s : Cube 3, paritySign s * (c + ∑ i : Fin 3, u i * (if s i then (1 : ℝ) else 0)) = 0 := by
  rw [sum_affine_expand paritySign u c (fun i s => if s i then (1 : ℝ) else 0)]
  rw [sum_paritySign_eq_zero]
  simp only [mul_zero, zero_add]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [sum_paritySign_mul_bit i, mul_zero]

/-! ## 3. 确定性任务的期望交叉熵与 Softmax 端点展开 -/

/-- 联合表 `detP` 在 `s` 处的内层和：只有一个非零项。 -/
theorem detP_inner (f : Cube 3 → Bool) (a : Bool → Cube 3 → ℝ) (s : Cube 3) :
    ∑ y : Bool, detP f s y * Real.logb 2 (sm a y s) =
      (1 / 8 : ℝ) * Real.logb 2 (sm a (f s) s) := by
  rw [Finset.sum_eq_single (f s)]
  · have hdiag : detP f s (f s) = (1 / 8 : ℝ) := by
      unfold detP
      rw [if_pos rfl]
    rw [hdiag]
  · intro y _ hy
    unfold detP
    rw [if_neg (fun h : f s = y => hy h.symm), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ (f s)) h

/-- 确定性任务的期望交叉熵：`E[-log₂ q_a(f(s)|s)]`，每点权重 `1/8`。 -/
theorem expCE_detP (f : Cube 3 → Bool) (a : Bool → Cube 3 → ℝ) :
    expCE (detP f) a =
      ∑ s : Cube 3, (1 / 8 : ℝ) * (-Real.logb 2 (sm a (f s) s)) := by
  rw [expCE_eq_dualCE (detP_isJointPMF f)]
  unfold dualCE
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [detP_inner f a s]
  ring

/-- Softmax 分母因式分解（`y = true` 侧）。 -/
theorem zfun_factor_true (a : Bool → Cube 3 → ℝ) (s : Cube 3) :
    zfun a s = Real.exp (a true s) * (1 + Real.exp (a false s - a true s)) := by
  have h : Real.exp (a true s) * Real.exp (a false s - a true s) = Real.exp (a false s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold zfun
  rw [Fintype.sum_bool, mul_add, mul_one, h]

/-- Softmax 分母因式分解（`y = false` 侧）。 -/
theorem zfun_factor_false (a : Bool → Cube 3 → ℝ) (s : Cube 3) :
    zfun a s = Real.exp (a false s) * (1 + Real.exp (a true s - a false s)) := by
  have h : Real.exp (a false s) * Real.exp (a true s - a false s) = Real.exp (a true s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold zfun
  rw [Fintype.sum_bool, mul_add, mul_one, h]
  ring

/-- 正确标签为 `true` 时的端点交叉熵：`-log₂ q(true|s) = log₂(1 + e^{a_false - a_true})`。 -/
theorem neg_logb_sm_true (a : Bool → Cube 3 → ℝ) (s : Cube 3) :
    -Real.logb 2 (sm a true s) = Real.logb 2 (1 + Real.exp (a false s - a true s)) := by
  rw [neg_logb_sm, zfun_factor_true]
  have ht : 0 < Real.exp (a true s) := Real.exp_pos _
  have hE : 0 < 1 + Real.exp (a false s - a true s) := by positivity
  rw [Real.log_mul ht.ne' hE.ne', Real.log_exp, Real.logb]
  congr 1
  ring

/-- 正确标签为 `false` 时的端点交叉熵：`-log₂ q(false|s) = log₂(1 + e^{a_true - a_false})`。 -/
theorem neg_logb_sm_false (a : Bool → Cube 3 → ℝ) (s : Cube 3) :
    -Real.logb 2 (sm a false s) = Real.logb 2 (1 + Real.exp (a true s - a false s)) := by
  rw [neg_logb_sm, zfun_factor_false]
  have hf : 0 < Real.exp (a false s) := Real.exp_pos _
  have hE : 0 < 1 + Real.exp (a true s - a false s) := by positivity
  rw [Real.log_mul hf.ne' hE.ne', Real.log_exp, Real.logb]
  congr 1
  ring

/-- 统一形式：确定性任务 `f` 在 `s` 处的端点交叉熵只由「符号 × 标签差」决定。 -/
theorem neg_logb_sm_sign (a : Bool → Cube 3 → ℝ) (f : Cube 3 → Bool) (s : Cube 3) :
    -Real.logb 2 (sm a (f s) s) =
      Real.logb 2 (1 + Real.exp (-(sgnR (f s) * (a true s - a false s)))) := by
  cases hf : f s
  · rw [neg_logb_sm_false a s, sgnR_false]
    congr 1
    ring
  · rw [neg_logb_sm_true a s, sgnR_true]
    congr 1
    ring

/-- 奇偶任务端点交叉熵的统一形式（符号即 `paritySign`）。 -/
theorem parity3_term (a : Bool → Cube 3 → ℝ) (s : Cube 3) :
    -Real.logb 2 (sm a (parity3 s) s) =
      Real.logb 2 (1 + Real.exp (-(paritySign s * (a true s - a false s)))) := by
  rw [neg_logb_sm_sign a parity3 s]
  rw [sgnR_parity3]

/-! ## 4. 单变量 AM-GM 下界 -/

/-- **AM-GM 型下界**：`log₂(1+e^{-x}) ≥ 1 - x/(2 ln 2)`。
等价于 `1 + t² ≥ 2t`，其中 `t = e^{-x/2}`（即 `(t-1)² ≥ 0`）。 -/
theorem logb_two_one_add_exp_neg_ge (x : ℝ) :
    1 - x / (2 * Real.log 2) ≤ Real.logb 2 (1 + Real.exp (-x)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : 0 < Real.exp (-x / 2) := Real.exp_pos _
  have hexp_sq : Real.exp (-x) = Real.exp (-x / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hge : 2 * Real.exp (-x / 2) ≤ 1 + Real.exp (-x) := by
    rw [hexp_sq]
    nlinarith [sq_nonneg (Real.exp (-x / 2) - 1)]
  have hmono : Real.log (2 * Real.exp (-x / 2)) ≤ Real.log (1 + Real.exp (-x)) :=
    Real.log_le_log (by positivity) hge
  have h2t : Real.log (2 * Real.exp (-x / 2)) = Real.log 2 - x / 2 := by
    rw [Real.log_mul (by norm_num) (ne_of_gt ht), Real.log_exp]
    ring
  have hmain : Real.log 2 - x / 2 ≤ Real.log (1 + Real.exp (-x)) := by
    rw [← h2t]
    exact hmono
  have hdiv : (Real.log 2 - x / 2) / Real.log 2 = 1 - x / (2 * Real.log 2) := by
    field_simp
  rw [Real.logb]
  calc 1 - x / (2 * Real.log 2) = (Real.log 2 - x / 2) / Real.log 2 := hdiv.symm
    _ ≤ Real.log (1 + Real.exp (-x)) / Real.log 2 := div_le_div_of_nonneg_right hmain hlog2.le

/-! ## 5. 奇偶：一阶局部加性 Softmax 读出的最优交叉熵恰为 1 bit -/

/-- 奇偶任务中零打分（即常数读出 `w = 0`）的每点 Softmax 概率为 `1/2`。 -/
theorem sm_zero_score (y : Bool) (s : Cube 3) :
    sm (fun (_ : Bool) (_ : Cube 3) => (0 : ℝ)) y s = (1 : ℝ) / 2 := by
  unfold sm zfun
  rw [Fintype.sum_bool]
  simp [Real.exp_zero]
  norm_num

/-- **奇偶下界（精确值 1 bit）**：任意一阶局部加性 Softmax 打分 `a`，
期望交叉熵 `expCE (detP parity3) a ≥ 1`。

证明骨架（题书指定的 Jensen/AM-GM 路线）：
`E[-log₂ q_a(Y|S)] = (1/8)∑_s log₂(1 + e^{-u_s})`，其中 `u_s = χ_012(s)·(a_true - a_false)`；
`u_s` 是仿射差分乘以奇偶符号，故 `(1/8)∑ u_s = 0`（奇偶零均值 + 与坐标正交）；
逐点用 `log₂(1+e^{-x}) ≥ 1 - x/(2 ln 2)`，求和得 `≥ 1`。 -/
theorem parity3_expCE_ge_one (a : Bool → Cube 3 → ℝ) (ha : IsLocalScore 3 1 a) :
    1 ≤ expCE (detP parity3) a := by
  obtain ⟨c, u, haff⟩ := localScore_affine ha
  have hmom : ∑ s : Cube 3, paritySign s * (a true s - a false s) = 0 := by
    simp_rw [haff]
    exact sum_paritySign_mul_affine c u
  have hterm : ∀ s : Cube 3,
      (1 / 8 : ℝ) * (-Real.logb 2 (sm a (parity3 s) s)) =
        (1 / 8 : ℝ) * Real.logb 2
          (1 + Real.exp (-(paritySign s * (a true s - a false s)))) := by
    intro s
    rw [parity3_term a s]
  rw [expCE_detP]
  simp_rw [hterm]
  have hpoint : ∀ s : Cube 3,
      1 - paritySign s * (a true s - a false s) / (2 * Real.log 2) ≤
        Real.logb 2 (1 + Real.exp (-(paritySign s * (a true s - a false s)))) :=
    fun s => logb_two_one_add_exp_neg_ge _
  have hsum : ∑ s : Cube 3,
      (1 - paritySign s * (a true s - a false s) / (2 * Real.log 2)) = 8 := by
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ _s : Cube 3, (1 : ℝ) = 8 := by
      rw [Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul]
      norm_num
    have h2 : ∑ s : Cube 3,
        paritySign s * (a true s - a false s) / (2 * Real.log 2) = 0 := by
      rw [← Finset.sum_div, hmom, zero_div]
    rw [h1, h2]
    norm_num
  calc (1 : ℝ) = ∑ s : Cube 3,
        (1 / 8 : ℝ) * (1 - paritySign s * (a true s - a false s) / (2 * Real.log 2)) := by
        rw [← Finset.mul_sum, hsum]
        norm_num
    _ ≤ ∑ s : Cube 3,
        (1 / 8 : ℝ) * Real.logb 2
          (1 + Real.exp (-(paritySign s * (a true s - a false s)))) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hpoint s) (by norm_num)

/-- 奇偶任务零打分（常数读出）恰好达到交叉熵 `1`。 -/
theorem parity3_expCE_zero_score : expCE (detP parity3) (fun _ _ => (0 : ℝ)) = 1 := by
  rw [expCE_detP]
  have hterm : ∀ s : Cube 3,
      (1 / 8 : ℝ) * (-Real.logb 2 (sm (fun (_ : Bool) (_ : Cube 3) => (0 : ℝ))
        (parity3 s) s)) = (1 / 8 : ℝ) := by
    intro s
    rw [sm_zero_score]
    have hlog : Real.logb 2 ((1 : ℝ) / 2) = -1 := by
      rw [show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ by norm_num, Real.logb_inv,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    rw [hlog]
    norm_num
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul]
  norm_num

/-- **奇偶最优值（精确）**：`Lstar (detP parity3) 1 = 1`。 -/
theorem parity3_Lstar_eq_one : Lstar (detP parity3) 1 = 1 := by
  have hbdd : BddBelow
      {c : ℝ | ∃ a : Bool → Cube 3 → ℝ, IsLocalScore 3 1 a ∧ c = expCE (detP parity3) a} :=
    ⟨1, by rintro c ⟨a, ha, rfl⟩; exact parity3_expCE_ge_one a ha⟩
  have hmem : (1 : ℝ) ∈
      {c : ℝ | ∃ a : Bool → Cube 3 → ℝ, IsLocalScore 3 1 a ∧ c = expCE (detP parity3) a} :=
    ⟨fun _ _ => 0, isLocalScore_zero 3 1, parity3_expCE_zero_score.symm⟩
  unfold Lstar
  apply le_antisymm
  · exact csInf_le hbdd hmem
  · refine le_csInf ⟨1, hmem⟩ ?_
    rintro c ⟨a, ha, rfl⟩
    exact parity3_expCE_ge_one a ha

/-- Softmax 概率不超过 `1`。 -/
theorem sm_le_one (a : Bool → Cube 3 → ℝ) (y : Bool) (s : Cube 3) : sm a y s ≤ 1 := by
  have hle : Real.exp (a y s) ≤ zfun a s := by
    unfold zfun
    exact Finset.single_le_sum (f := fun y' => Real.exp (a y' s))
      (fun j _ => (Real.exp_pos (a j s)).le) (Finset.mem_univ y)
  unfold sm
  rw [div_le_one (zfun_pos s)]
  exact hle

/-- `-log₂ q ≥ 0`（Softmax 概率 `≤ 1`）。 -/
theorem neg_logb_sm_nonneg (a : Bool → Cube 3 → ℝ) (y : Bool) (s : Cube 3) :
    0 ≤ -Real.logb 2 (sm a y s) := by
  have h1 : 0 < sm a y s := sm_pos y s
  have h2 : sm a y s ≤ 1 := sm_le_one a y s
  have h3 : Real.logb 2 (sm a y s) ≤ 0 :=
    Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) h1.le h2
  linarith

/-- 期望交叉熵非负（每点 `P(s,y) ≥ 0`、`-log₂ q ≥ 0`）。 -/
theorem expCE_nonneg {P : Cube 3 → Bool → ℝ} (hp : IsJointPMF P) (a : Bool → Cube 3 → ℝ) :
    0 ≤ expCE P a := by
  rw [expCE_eq_dualCE hp]
  have h : dualCE P a = ∑ s : Cube 3, ∑ y : Bool, P s y * (-Real.logb 2 (sm a y s)) := by
    unfold dualCE
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [h]
  exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (hp.nonneg s y) (neg_logb_sm_nonneg a y s)

/-! ## 6. 多数：一阶局部加性 Softmax 读出的最优交叉熵恰为 0 bit -/

/-- 局部加性打分族对整体实数倍封闭（标签整体乘 `t` 仍是局部加性打分）。 -/
theorem localScore_const_mul {a : Bool → Cube 3 → ℝ} (t : ℝ) (ha : IsLocalScore 3 1 a) :
    IsLocalScore 3 1 (fun y s => t * a y s) := by
  obtain ⟨b, u, hloc, hform⟩ := ha
  refine ⟨fun y => t * b y, fun J y s => t * u J y s, ?_, ?_⟩
  · intro J hJ y x x' hag
    show t * u J y x = t * u J y x'
    rw [hloc J hJ y x x' hag]
  · intro y s
    show t * a y s = t * b y + ∑ J ∈ winFam 3 1, t * u J y s
    rw [hform y s, mul_add, Finset.mul_sum]

/-- 多数任务的 `±1` 符号。 -/
noncomputable def majSign (s : Cube 3) : ℝ := if majority3 s then (1 : ℝ) else -1

/-- 多数任务的（带符号）间隔 `majSign(s) · voteR(s)`，实为上无符号票数 `|voteZ|`。 -/
noncomputable def majW (s : Cube 3) : ℝ := majSign s * voteR s

theorem majSign_eq_sgnR (s : Cube 3) : majSign s = sgnR (majority3 s) := rfl

/-- 多数任务正确/错误标签的分数差：`majScore true - majScore false = 2·voteR`。 -/
theorem majScore_true_sub_false (s : Cube 3) :
    majScore true s - majScore false s = 2 * voteR s := by
  unfold majScore
  norm_num
  ring

/-- 打分为 `M · majScore` 时，`符号 × 标签差 = 2M · majW`。 -/
theorem majSign_mul_majScore_diff (M : ℕ) (s : Cube 3) :
    majSign s * (((M : ℝ) * majScore true s) - ((M : ℝ) * majScore false s)) =
      2 * (M : ℝ) * majW s := by
  rw [show (M : ℝ) * majScore true s - (M : ℝ) * majScore false s
      = (M : ℝ) * (majScore true s - majScore false s) by ring]
  rw [majScore_true_sub_false]
  unfold majW
  ring

/-- 多数任务的间隔恒 `≥ 1`（无符号票数 `|voteZ| ∈ {1,3}`）。 -/
theorem one_le_majW (s : Cube 3) : (1 : ℝ) ≤ majW s := by
  by_cases h : majority3 s = true
  · have hsign : majSign s = 1 := by unfold majSign; rw [h]; norm_num
    have hv : 0 < voteZ s := (majority3_iff_voteZ s).mp h
    have hz : (1 : ℤ) ≤ voteZ s := by omega
    have hcast : ((voteZ s : ℤ) : ℝ) ≥ ((1 : ℤ) : ℝ) := by exact_mod_cast hz
    unfold majW
    rw [hsign, one_mul]
    unfold voteR
    push_cast at hcast ⊢
    linarith
  · have hf : majority3 s = false := by cases hh : majority3 s <;> simp_all
    have hsign : majSign s = -1 := by unfold majSign; rw [hf]; norm_num
    have hv : voteZ s < 0 := (majority3_false_iff_voteZ s).mp hf
    have hz : voteZ s ≤ -1 := by omega
    have hcast : ((voteZ s : ℤ) : ℝ) ≤ ((-1 : ℤ) : ℝ) := by exact_mod_cast hz
    unfold majW
    rw [hsign]
    unfold voteR
    push_cast at hcast ⊢
    linarith

/-- 多数任务在 `M · majScore` 打分下的端点交叉熵统一形式。 -/
theorem majority3_term (M : ℕ) (s : Cube 3) :
    -Real.logb 2 (sm (fun y s => (M : ℝ) * majScore y s) (majority3 s) s) =
      Real.logb 2 (1 + Real.exp (-(2 * (M : ℝ) * majW s))) := by
  rw [neg_logb_sm_sign]
  rw [← majSign_eq_sgnR, majSign_mul_majScore_diff]

/-- **多数上界**：`M · majScore` 读出的期望交叉熵 `≤ log₂(1 + e^{-2M})`，
因为每点 `2M·majW s ≥ 2M` 而 `majW s ≥ 1`。 -/
theorem majority3_expCE_scaled_le (M : ℕ) :
    expCE (detP majority3) (fun y s => (M : ℝ) * majScore y s) ≤
      Real.logb 2 (1 + Real.exp (-(2 * (M : ℝ)))) := by
  rw [expCE_detP]
  have hterm : ∀ s : Cube 3,
      (1 / 8 : ℝ) * (-Real.logb 2 (sm (fun y s => (M : ℝ) * majScore y s)
        (majority3 s) s)) =
        (1 / 8 : ℝ) * Real.logb 2 (1 + Real.exp (-(2 * (M : ℝ) * majW s))) := by
    intro s
    rw [majority3_term M s]
  simp_rw [hterm]
  have hbound : ∀ s : Cube 3,
      Real.logb 2 (1 + Real.exp (-(2 * (M : ℝ) * majW s))) ≤
        Real.logb 2 (1 + Real.exp (-(2 * (M : ℝ)))) := by
    intro s
    have hw : (1 : ℝ) ≤ majW s := one_le_majW s
    have hA : (0 : ℝ) ≤ 2 * (M : ℝ) := by positivity
    have hexp : Real.exp (-(2 * (M : ℝ) * majW s)) ≤ Real.exp (-(2 * (M : ℝ))) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hA (by linarith : (0 : ℝ) ≤ majW s - 1)]
    exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) (by linarith)
  calc ∑ s : Cube 3, (1 / 8 : ℝ) * Real.logb 2 (1 + Real.exp (-(2 * (M : ℝ) * majW s)))
      ≤ ∑ s : Cube 3, (1 / 8 : ℝ) * Real.logb 2 (1 + Real.exp (-(2 * (M : ℝ)))) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hbound s) (by norm_num)
    _ = Real.logb 2 (1 + Real.exp (-(2 * (M : ℝ)))) := by
        rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul]
        ring

/-- `log₂(1 + e^{-u}) ≤ e^{-u} / ln 2`（`log(1+x) ≤ x`）。 -/
theorem logb_one_add_exp_neg_le (M : ℕ) :
    Real.logb 2 (1 + Real.exp (-(2 * (M : ℝ)))) ≤
      Real.exp (-(2 * (M : ℝ))) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 0 < 1 + Real.exp (-(2 * (M : ℝ))) := by positivity
  have hlog : Real.log (1 + Real.exp (-(2 * (M : ℝ)))) ≤ Real.exp (-(2 * (M : ℝ))) := by
    have := Real.log_le_sub_one_of_pos h1
    linarith
  rw [Real.logb]
  exact div_le_div_of_nonneg_right hlog hlog2.le

/-- **多数趋势**：`M · majScore` 读出的期望交叉熵随 `M → ∞` 趋于 `0`
（夹逼：`0 ≤ expCE ≤ log₂(1+e^{-2M}) → 0`）。 -/
theorem majority3_expCE_scaled_tendsto :
    Filter.Tendsto (fun M : ℕ => expCE (detP majority3) (fun y s => (M : ℝ) * majScore y s))
      Filter.atTop (nhds 0) := by
  have harg : Filter.Tendsto (fun M : ℕ => -(2 * (M : ℝ))) Filter.atTop Filter.atBot := by
    rw [Filter.tendsto_atTop_atBot]
    intro b
    obtain ⟨i, hi⟩ := exists_nat_ge (-b / 2)
    refine ⟨i, fun a ha => ?_⟩
    have hcast : (i : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith
  have hexp : Filter.Tendsto (fun M : ℕ => Real.exp (-(2 * (M : ℝ)))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp harg
  have hone : Filter.Tendsto (fun M : ℕ => 1 + Real.exp (-(2 * (M : ℝ))))
      Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
    have := h1.add hexp
    simpa using this
  have hlog : Filter.Tendsto (fun M : ℕ => Real.log (1 + Real.exp (-(2 * (M : ℝ)))))
      Filter.atTop (nhds (Real.log 1)) :=
    (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hone
  have hlim : Filter.Tendsto (fun M : ℕ => Real.logb 2 (1 + Real.exp (-(2 * (M : ℝ)))))
      Filter.atTop (nhds 0) := by
    have h5 := hlog.div_const (Real.log 2)
    simpa [Real.logb, Real.log_one] using h5
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0)) hlim
    (Filter.Eventually.of_forall fun M =>
      expCE_nonneg (detP_isJointPMF majority3) (fun y s => (M : ℝ) * majScore y s))
    (Filter.Eventually.of_forall fun M => majority3_expCE_scaled_le M)

/-- **多数最优值（精确）**：`Lstar (detP majority3) 1 = 0`。 -/
theorem majority3_Lstar_eq_zero : Lstar (detP majority3) 1 = 0 := by
  have hbdd : BddBelow
      {c : ℝ | ∃ a : Bool → Cube 3 → ℝ, IsLocalScore 3 1 a ∧ c = expCE (detP majority3) a} :=
    ⟨0, by rintro c ⟨a, ha, rfl⟩; exact expCE_nonneg (detP_isJointPMF majority3) a⟩
  unfold Lstar
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨M, hM⟩ := exists_exp_neg_le 1 (by norm_num) ε hε
    have hmem : expCE (detP majority3) (fun y s => (M : ℝ) * majScore y s) ∈
        {c : ℝ | ∃ a : Bool → Cube 3 → ℝ, IsLocalScore 3 1 a ∧
          c = expCE (detP majority3) a} :=
      ⟨_, localScore_const_mul (M : ℝ) majScore_isLocalScore, rfl⟩
    have hle : sInf {c : ℝ | ∃ a : Bool → Cube 3 → ℝ, IsLocalScore 3 1 a ∧
        c = expCE (detP majority3) a} ≤
        expCE (detP majority3) (fun y s => (M : ℝ) * majScore y s) := csInf_le hbdd hmem
    have hce := majority3_expCE_scaled_le M
    have hlog := logb_one_add_exp_neg_le M
    have hln : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hexp_le : Real.exp (-(2 * (M : ℝ))) ≤ Real.exp (-(M : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      linarith
    have h2 : Real.exp (-(M : ℝ)) / Real.log 2 ≤ ε := by simpa using hM
    have h3 : Real.exp (-(2 * (M : ℝ))) / Real.log 2 ≤
        Real.exp (-(M : ℝ)) / Real.log 2 := div_le_div_of_nonneg_right hexp_le hln.le
    linarith
  · refine le_csInf ?_ ?_
    · exact ⟨expCE (detP majority3) (fun _ _ => (0 : ℝ)), fun _ _ => 0,
        isLocalScore_zero 3 1, rfl⟩
    · rintro c ⟨a, ha, rfl⟩
      exact expCE_nonneg (detP_isJointPMF majority3) a

/-! ## 7. 对照：`B_1 = 1` 相同，最优读出损失 1 vs 0 -/

/-- **D1 反例对照（精确数值版）**：三位奇偶与三位多数的一阶重构信息量同为
`B_1 = 1`，但一阶局部加性 Softmax 读出的最优交叉熵分别为 `1` 与 `0`。 -/
theorem d1_counterexample_exact :
    localB (detP parity3) 1 = 1 ∧ localB (detP majority3) 1 = 1 ∧
      Lstar (detP parity3) 1 = 1 ∧ Lstar (detP majority3) 1 = 0 :=
  ⟨d1_counterexample_B1.1, d1_counterexample_B1.2,
   parity3_Lstar_eq_one, majority3_Lstar_eq_zero⟩

end MathlibEnv.V4
