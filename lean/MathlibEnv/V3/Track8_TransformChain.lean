/-
# Track 8: 变化链代数 —— 信息税累加、充分统计量与顺序不可逆性

本文件对应 `plan_v3` 试验场 8（V8.1 / V8.2），全部为有限离散、`Real.logb 2`（bit）口径。

## 口径与记号（先读这段）

* 统一类型：固定有限类型 `S`（状态空间）与 `Y`（标签空间），联合律 `J : Y → S → ℝ`
  （`IsJointPMF J`，第一坐标是 `Y`，第二坐标是 `S`）。
* 确定性推前：`pushJ J g y s = ∑_x [g x = s] · J y x`（逐点等于 `Common.pushforward (J y) g`），
  即把 `S` 坐标按 `g : S → S` 推前。粗化第一坐标（条件变量）的版本记为 `pushRow`。
* 链：`T : Fin k → S → S`；`chain T 0 = id`、`chain T (i+1) = step T i ∘ chain T i`，
  其中 `step T i = if i < k then T i else id`（越界步取恒等，题面只用到 `i < k`）。
* `infoJ J T i := mutualInfo (pushJ J (chain T i))`。
  **税的口径（0-index）**：`taxJ J T i := infoJ i - infoJ (i+1)`（即第 `i+1` 步的税）。
  与题面 1-index 的 `δ_i = I(Y;S_{i-1}) - I(Y;S_i)` 对应关系为 `δ_i = taxJ (i-1)`。
* `cmi i`：第 `i+1` 步的**条件互信息**（加权 KL 形式），
  `cmi i = ∑_s P_S(s) · KL( P(Y | S = s) ‖ P(Y | S = T_i s) )`；
  这是「信息税 = 条件互信息」的候选表达式，本文件给出其非负性与零刻画（充分统计量）。

## 定理编号 ↔ Lean 名字 ↔ 一句话内容（全部为 public theorem，公理审计干净）

### V8.1 信息税（统一类型 `S`/`Y` + `T : Fin k → S → S`）

| 编号 | Lean 名字 | 内容 |
|---|---|---|
| V8.1① | `v8_1_1_telescope` | 精确逐层累加：`I 0 - I k = ∑_{i<k} (I i - I (i+1))` |
| V8.1① | `v8_1_1_dpi` | 每步税非负 `I (i+1) ≤ I i`（确定性数据处理不等式） |
| V8.1① | `v8_1_1_tax_nonneg` | 累加值非负 `0 ≤ I 0 - I k` |
| V8.1② | `v8_1_2_relabel_invariant` | 单射推前（重标号）不改变互信息 |
| V8.1② | `v8_1_2_inj_zero_tax` | 可逆步零税：`T i` 单射 ⇒ `I i = I (i+1)` |
| V8.1③ | `v8_1_3_cmi_nonneg` | 条件互信息/加权 KL 税 `cmi i ≥ 0` |
| V8.1③ | `v8_1_3_tax_zero_iff_sufficient` | `cmi i = 0 ⇔` 同纤维内 `Y`-条件分布一致（充分统计量，**双向**） |

### V8.2 顺序不可逆（`Bool × Bool × Bool`）

| 编号 | Lean 名字 | 内容 |
|---|---|---|
| V8.2① | `v8_2_1_tLift_involutive` / `v8_2_1_tLift_bijective` | `T_lift` 严格对合 ⇒ 双射 |
| V8.2② | `v8_2_2_chainF1_eq` / `v8_2_2_chain1_third` | 链 1 输出 `= (false,false, x₁≠x₂)`，第三位即 `Y` |
| V8.2② | `v8_2_2_chain1_bit` | 链 1 香农互信息 `= 1` bit |
| V8.2③ | `v8_2_3_chain2_const` | 链 2 输出恒 `(false,false,false)` |
| V8.2③ | `v8_2_3_chain2_zero` | 链 2 香农互信息 `= 0` bit |
| V8.2 | `v8_2_noncommutative` | 两条链互信息 `1 ≠ 0`（顺序不可交换） |
| V8.2④ | `vCondEntropy_chainF1` / `v8_2_4_chain1_vInfo` | 链 1 的 `V`-条件熵 `= 0`、`V`-可用信息 `= 1` bit |
| V8.2④ | `vCondEntropy_chainF2` / `v8_2_4_chain2_vInfo` | 链 2 的 `V`-条件熵 `= 1`、`V`-可用信息 `= 0` bit |
| V8.2④ | `v8_2_4_vInfo_noncommutative` | 全族（辅助）`V`-信息侧同样 `1 ≠ 0` |
| **V8.2④ 线性版** | `v8_2_4_chain1_vInfo_linear` / `v8_2_4_chain2_vInfo_linear` / `v8_2_4_vInfo_linear_noncommutative` | **plan 口径的线性族**（`Vlin` = sigmoid 线性读数）`V`-可用信息 `1` vs `0` bit |

### 诚实标注（PARTIAL）

* **V8.1③ 的 chain rule 未证**：本文件证明的「零税 ⇔ 充分统计量」中的「税」是**条件互信息**的
  加权 KL 定义 `cmiJ`（非负 + 双向零刻画都已证）。而「`cmiJ i = infoJ i - infoJ (i+1)`
  （信息税 = 条件互信息）的等式性」**未形式化**（PARTIAL，卡点：需要把 `mutualInfo` 展成
  加权 KL 形式再做 KL 链式法则，工程量约数百行）。因此题面「零税 ⇔ 充分统计量」的语义
  已保住（双向性在 `v8_1_3_tax_zero_iff_sufficient` 中完整），但 `taxJ` 与 `cmiJ` 的
  数值同一性留作后续工作。`taxJ` 侧的非负性（DPI，`v8_1_1_dpi`）已独立证毕。
* **V8.1② 用的是「全局单射」强版**：`S` 是有限型，`Function.Injective (T i)` 自动是双射；
  题面的「在 `supp(S_{i-1})` 上单射」是更弱的假设（只对支撑内点单射），本文件未形式化该
  弱版（PARTIAL）。零税的**重标号机制**已完整证出（`v8_1_2_relabel_invariant`）。
* **V8.2④ 的 `V`-族**取「只读输出的软预测器全族」（逐行正、归一）。链 1 的下确界靠软化
  （`tempered t`，`t → 0`）逼近，不取到硬 0/1 预测器；这是为了与链 2 的下界证明使用同一族
  （硬预测器会因 `Real.logb 2 0 = 0` 约定污染链 2 的 0 bit 结论）。

## 与 plan_v2 的桥

熵/互信息/推前引擎来自 `MathlibEnv.Common` 与 `MathlibEnv.EntropyAlgebra`；XOR 侧复用
`MathlibEnv.Track4a`（`jointX`、`mutualInfo_X_eq_one`、`xorY`、`logb_two_half`）。
本文件不修改任何 plan_v2 模块，新增通用引理都在本 namespace 内自证。

## 关键口径修正（相对合约 §6 的推荐路线）

合约 §6 建议「DPI 走 `condEntropy (pushJ J g) ≥ condEntropy J`」。**这条不等式按方向为假**：
反例 `S = Bool × Bool`、`Y = 第二坐标`、`g = 投影掉第一坐标`，此时 `H(gS | Y) = 0 < 1 = H(S | Y)`。
正确的方向是「**条件变量被粗化后条件熵不减**」：`H(Y | S) ≤ H(Y | gS)`，即对**转置律的第一坐标**
做粗化。本文件据此走 `I = H(Y) - H(Y|S)` 的转置形式 + `condEntropy_pushRow_ge`
（混合不减熵）证明 DPI，方向正确且可证。
-/
import Mathlib
import MathlibEnv.Common
import MathlibEnv.EntropyAlgebra
import MathlibEnv.Track4a_Expressivity

open Finset
open scoped BigOperators
open Classical
open MathlibEnv.Entropy

set_option linter.unusedSectionVars false

namespace MathlibEnv.V3.Track8

noncomputable section

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-! ## 1. 确定性推前与联合律 -/

/-- 把联合律的第二坐标（状态坐标）按确定性映射 `g` 推前：
`pushJ J g y s = ∑_{x : g x = s} J y x`。逐点等于 `Common.pushforward (J y) g`。 -/
def pushJ (J : Y → S → ℝ) (g : S → S) : Y → S → ℝ :=
  fun y s => ∑ x, if g x = s then J y x else 0

/-- 把联合律的第一坐标（条件变量）按确定性映射 `h` 粗化。 -/
def pushRow {ι ι' : Type*} [Fintype ι] [DecidableEq ι'] (p : ι → S → ℝ) (h : ι → ι') :
    ι' → S → ℝ :=
  fun b s => ∑ x, if h x = b then p x s else 0

theorem pushJ_apply (J : Y → S → ℝ) (g : S → S) (y : Y) (s : S) :
    pushJ J g y s = ∑ x, if g x = s then J y x else 0 := rfl

theorem pushRow_apply {ι ι' : Type*} [Fintype ι] [DecidableEq ι']
    (p : ι → S → ℝ) (h : ι → ι') (b : ι') (s : S) :
    pushRow p h b s = ∑ x, if h x = b then p x s else 0 := rfl

/-- 推前保持联合律。 -/
theorem pushJ_isJointPMF {J : Y → S → ℝ} (hJ : IsJointPMF J) (g : S → S) :
    IsJointPMF (pushJ J g) where
  nonneg y s := Finset.sum_nonneg fun x _ => by
    by_cases hx : g x = s
    · rw [ite_eq_left hx]; exact hJ.nonneg y x
    · rw [ite_eq_right hx]
  sum_eq_one := by
    have hone : ∀ y, ∑ s, pushJ J g y s = ∑ x, J y x := by
      intro y
      show ∑ s, ∑ x, (if g x = s then J y x else 0) = ∑ x, J y x
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_ite_eq]
      simp
    rw [Finset.sum_congr rfl fun y _ => hone y]
    exact hJ.sum_eq_one

/-- 粗化保持联合律。 -/
theorem pushRow_isJointPMF {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι']
    {p : ι → S → ℝ} (hp : IsJointPMF p) (h : ι → ι') :
    IsJointPMF (pushRow p h) where
  nonneg b s := Finset.sum_nonneg fun x _ => by
    by_cases hx : h x = b
    · rw [ite_eq_left hx]; exact hp.nonneg x s
    · rw [ite_eq_right hx]
  sum_eq_one := by
    have h1 : ∑ b, ∑ s, pushRow p h b s = ∑ s, ∑ x, p x s := by
      show ∑ b, ∑ s, ∑ x, (if h x = b then p x s else 0) = ∑ s, ∑ x, p x s
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_ite_eq]
      simp
    rw [h1, Finset.sum_comm]
    exact hp.sum_eq_one

/-- 推前不改变 `Y`-边缘。 -/
theorem margX_pushJ (J : Y → S → ℝ) (g : S → S) : margX (pushJ J g) = margX J := by
  funext y
  show ∑ s, ∑ x, (if g x = s then J y x else 0) = ∑ x, J y x
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- 推前后的 `S`-边缘：正是边缘律的推前。 -/
theorem margY_pushJ (J : Y → S → ℝ) (g : S → S) :
    margY (pushJ J g) = pushforward (margY J) g := by
  funext s
  show ∑ y, ∑ x, (if g x = s then J y x else 0) = ∑ x, if g x = s then ∑ y, J y x else 0
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : g x = s
  · rw [ite_eq_left hx]
    simp [hx]
  · rw [ite_eq_right hx]
    simp [hx]

/-- 复合推前 = 先推后推。 -/
theorem pushJ_comp (J : Y → S → ℝ) (g h : S → S) :
    pushJ J (h ∘ g) = pushJ (pushJ J g) h := by
  funext y s
  have hR : (∑ t, (if h t = s then (∑ x, if g x = t then J y x else 0) else 0))
      = ∑ t, ∑ x, (if h t = s then (if g x = t then J y x else 0) else 0) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : h t = s
    · rw [ite_eq_left ht]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ite_eq_left ht]
    · rw [ite_eq_right ht]
      exact (Finset.sum_eq_zero fun x _ => by rw [ite_eq_right ht]).symm
  show ∑ x, (if h (g x) = s then J y x else 0)
    = ∑ t, (if h t = s then (∑ x, if g x = t then J y x else 0) else 0)
  rw [hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (g x)]
  · by_cases hgx : h (g x) = s <;> simp [hgx]
  · intro t _ ht
    by_cases hgt : g x = t
    · exact absurd hgt.symm ht
    · simp [hgt]
  · intro hmem
    simp at hmem

/-! ## 2. 混合不减熵（熵的凹性 / KL 凸性），抽象版 -/

/-- **混合不减熵**：设 `q : ι → S → ℝ` 逐点非负、总质量 `M = ∑ᵢ ∑_s q i s ≥ 0`，
`mix s = (∑ᵢ q i s) / M`。则
`∑ᵢ (∑_s q i s) · H(q(i,·)/(∑_s q i s)) ≤ M · H(mix)`。
证明：`M·H(mix) - ∑ᵢ mᵢ·H(rowᵢ) = ∑ᵢ mᵢ·KL(rowᵢ ‖ mix) ≥ 0`（逐行 Gibbs）。 -/
theorem mix_entropy_ineq {ι : Type*} [Fintype ι] (q : ι → S → ℝ)
    (hq : ∀ i s, 0 ≤ q i s) (hM0 : 0 ≤ ∑ i, ∑ s, q i s) :
    ∑ i, (∑ s, q i s) * entropy (fun s => q i s / (∑ s, q i s))
      ≤ (∑ i, ∑ s, q i s) *
          entropy (fun s => (∑ i, q i s) / (∑ i, ∑ s, q i s)) := by
  set M : ℝ := ∑ i, ∑ s, q i s with hM
  set mix : S → ℝ := fun s => (∑ i, q i s) / M with hmix
  show ∑ i, (∑ s, q i s) * entropy (fun s => q i s / (∑ s, q i s)) ≤ M * entropy mix
  rcases eq_or_lt_of_le hM0 with hz | hpos
  · -- 总质量为零：两边均为 0
    have hMzero : M = 0 := hz.symm
    have hrow0 : ∀ i, (∑ s, q i s) = 0 := by
      intro i
      have hsum0 : ∑ i, ∑ s, q i s = 0 := hz.symm
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Finset.sum_nonneg fun s _ => hq i s)).mp hsum0 i (Finset.mem_univ i)
    have hL : ∑ i, (∑ s, q i s) * entropy (fun s => q i s / (∑ s, q i s)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hrow0 i, zero_mul]
    rw [hL, hMzero, zero_mul]
  · -- 总质量为正：逐行 Gibbs
    have hMne : M ≠ 0 := ne_of_gt hpos
    have hmix_pmf : IsPMF mix := by
      refine ⟨fun s => div_nonneg (Finset.sum_nonneg fun i _ => hq i s) hpos.le, ?_⟩
      show ∑ s, (∑ i, q i s) / M = 1
      rw [← Finset.sum_div, Finset.sum_comm, hM, div_self hMne]
    have hrow_pmf : ∀ i, (∑ s, q i s) ≠ 0 → IsPMF (fun s => q i s / (∑ s, q i s)) := by
      intro i hi
      have hipos : 0 < ∑ s, q i s :=
        lt_of_le_of_ne (Finset.sum_nonneg fun s _ => hq i s) (Ne.symm hi)
      refine ⟨fun s => div_nonneg (hq i s) hipos.le, ?_⟩
      rw [← Finset.sum_div, div_self (ne_of_gt hipos)]
    have hqpos : ∀ i, (∑ s, q i s) ≠ 0 → ∀ s, q i s / (∑ s, q i s) ≠ 0 → 0 < mix s := by
      intro i hi s hs
      have hqs : q i s ≠ 0 := fun h0 => hs (by rw [h0, zero_div])
      have hqs' : 0 < q i s := lt_of_le_of_ne (hq i s) (Ne.symm hqs)
      have hsum : 0 < ∑ i, q i s :=
        lt_of_lt_of_le hqs' (Finset.single_le_sum (f := fun j => q j s)
          (fun j _ => hq j s) (Finset.mem_univ i))
      show 0 < (∑ i, q i s) / M
      exact div_pos hsum hpos
    -- 逐行 `KL = 交叉熵 - 熵`
    have hKL : ∀ i, (∑ s, q i s) * klDiv (fun s => q i s / (∑ s, q i s)) mix
        = (∑ s, q i s) * crossEntropy (fun s => q i s / (∑ s, q i s)) mix
          - (∑ s, q i s) * entropy (fun s => q i s / (∑ s, q i s)) := by
      intro i
      by_cases hi : (∑ s, q i s) = 0
      · rw [hi, zero_mul, zero_mul, zero_mul, sub_zero]
      · rw [crossEntropy_eq_entropy_add_kl _ _ (hqpos i hi)]; ring
    -- 加权交叉熵之和 = `M · H(mix)`
    have hCE : ∑ i, (∑ s, q i s) * crossEntropy (fun s => q i s / (∑ s, q i s)) mix
        = M * entropy mix := by
      have hterm : ∀ i, (∑ s, q i s) * crossEntropy (fun s => q i s / (∑ s, q i s)) mix
          = -∑ s, q i s * Real.logb 2 (mix s) := by
        intro i
        have hrow : ∀ s, (∑ s, q i s) * (q i s / (∑ s, q i s)) = q i s := by
          intro s
          by_cases hi : (∑ s, q i s) = 0
          · have hq0 : q i s = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => hq i s)).mp hi s (Finset.mem_univ s)
            rw [hi, hq0, zero_div, mul_zero]
          · field_simp
        calc (∑ s, q i s) * crossEntropy (fun s => q i s / (∑ s, q i s)) mix
            = (∑ s, q i s) * (-∑ s, (q i s / (∑ s, q i s)) * Real.logb 2 (mix s)) := rfl
          _ = -((∑ s, q i s) * ∑ s, (q i s / (∑ s, q i s)) * Real.logb 2 (mix s)) := by
              rw [mul_neg]
          _ = -(∑ s, (∑ s, q i s) * ((q i s / (∑ s, q i s)) * Real.logb 2 (mix s))) := by
              rw [Finset.mul_sum]
          _ = -(∑ s, q i s * Real.logb 2 (mix s)) := by
              congr 1
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [← mul_assoc, hrow s]
      calc ∑ i, (∑ s, q i s) * crossEntropy (fun s => q i s / (∑ s, q i s)) mix
          = ∑ i, -∑ s, q i s * Real.logb 2 (mix s) :=
            Finset.sum_congr rfl fun i _ => hterm i
        _ = -∑ i, ∑ s, q i s * Real.logb 2 (mix s) := by rw [Finset.sum_neg_distrib]
        _ = -∑ s, ∑ i, q i s * Real.logb 2 (mix s) := by rw [Finset.sum_comm]
        _ = -∑ s, (∑ i, q i s) * Real.logb 2 (mix s) := by
            congr 1
            exact Finset.sum_congr rfl fun s _ => by rw [Finset.sum_mul]
        _ = -∑ s, M * (mix s * Real.logb 2 (mix s)) := by
            congr 1
            refine Finset.sum_congr rfl fun s _ => ?_
            have hMs : (∑ i, q i s) = M * mix s := by
              rw [hmix]; field_simp
            rw [hMs]; ring
        _ = M * (-∑ s, mix s * Real.logb 2 (mix s)) := by
            rw [← Finset.mul_sum]; ring
        _ = M * entropy mix := by simp only [entropy]
    -- 恒等式 + 非负性
    have hident : M * entropy mix
        - ∑ i, (∑ s, q i s) * entropy (fun s => q i s / (∑ s, q i s))
        = ∑ i, (∑ s, q i s) * klDiv (fun s => q i s / (∑ s, q i s)) mix := by
      rw [Finset.sum_congr rfl (fun i _ => hKL i), Finset.sum_sub_distrib, hCE]
    have hnn : 0 ≤ ∑ i, (∑ s, q i s) * klDiv (fun s => q i s / (∑ s, q i s)) mix := by
      refine Finset.sum_nonneg fun i _ => ?_
      by_cases hi : (∑ s, q i s) = 0
      · rw [hi, zero_mul]
      · exact mul_nonneg (Finset.sum_nonneg fun s _ => hq i s)
          (klDiv_nonneg _ _ (hrow_pmf i hi) hmix_pmf (hqpos i hi))
    linarith

/-! ## 3. 粗化条件变量不减条件熵 -/

/-- 粗化的 `S`-边缘：`∑_s pushRow p h b s = ∑_{x : h x = b} ∑_s p x s`。 -/
theorem sum_pushRow_eq_filter {ι ι' : Type*} [Fintype ι] [DecidableEq ι']
    (p : ι → S → ℝ) (h : ι → ι') (b : ι') :
    ∑ s, pushRow p h b s
      = ∑ x ∈ Finset.univ.filter (fun x => h x = b), ∑ s, p x s := by
  show ∑ s, ∑ x, (if h x = b then p x s else 0)
    = ∑ x ∈ Finset.univ with h x = b, ∑ s, p x s
  calc ∑ s, ∑ x, (if h x = b then p x s else 0)
      = ∑ s, ∑ x ∈ Finset.univ.filter (fun x => h x = b), p x s := by
        refine Finset.sum_congr rfl fun s _ => ?_
        exact (Finset.sum_filter (s := Finset.univ) (p := fun x => h x = b)
          (f := fun x => p x s)).symm
    _ = ∑ x ∈ Finset.univ.filter (fun x => h x = b), ∑ s, p x s := Finset.sum_comm

/-- **粗化不减条件熵**：`H(S | ι) ≤ H(S | h(ι))`。
（条件变量被粗化后信息变少，条件熵变大；反向不等式一般不成立。） -/
theorem condEntropy_pushRow_ge {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι']
    {p : ι → S → ℝ} (hp : IsJointPMF p) (h : ι → ι') :
    condEntropy p ≤ condEntropy (pushRow p h) := by
  rw [condEntropy_eq_sum_mul_entropy hp,
    condEntropy_eq_sum_mul_entropy (pushRow_isJointPMF hp h)]
  have hstep : ∀ b : ι', (∑ x ∈ Finset.univ.filter (fun x => h x = b),
      (∑ s, p x s) * entropy (fun s => p x s / (∑ s, p x s)))
      ≤ (∑ s, pushRow p h b s) *
          entropy (fun s => pushRow p h b s / (∑ s, pushRow p h b s)) := by
    intro b
    have hM0 : 0 ≤ ∑ s, pushRow p h b s :=
      Finset.sum_nonneg fun s _ => (pushRow_isJointPMF hp h).nonneg b s
    have hswap : (∑ x, ∑ s, (if h x = b then p x s else 0)) = ∑ s, pushRow p h b s := by
      rw [Finset.sum_comm]; rfl
    have hineq := mix_entropy_ineq (S := S)
      (q := fun x s => if h x = b then p x s else 0)
      (fun x s => by by_cases hx : h x = b <;> simp [hx, hp.nonneg])
      (by rw [hswap]; exact hM0)
    have hL : ∑ x, (∑ s, (if h x = b then p x s else 0)) *
          entropy (fun s => (if h x = b then p x s else 0) /
            (∑ s, if h x = b then p x s else 0))
        = ∑ x ∈ Finset.univ.filter (fun x => h x = b),
            (∑ s, p x s) * entropy (fun s => p x s / (∑ s, p x s)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : h x = b
      · simp [hx]
      · simp [hx]
    have hR : (∑ x, ∑ s, (if h x = b then p x s else 0)) *
          entropy (fun s => (∑ x, if h x = b then p x s else 0) /
            (∑ x, ∑ s, if h x = b then p x s else 0))
        = (∑ s, pushRow p h b s) *
            entropy (fun s => pushRow p h b s / (∑ s, pushRow p h b s)) := by
      rw [hswap]
      rfl
    rw [← hL, ← hR]
    exact hineq
  calc ∑ x, (∑ s, p x s) * entropy (fun s => p x s / (∑ s, p x s))
      = ∑ b, ∑ x ∈ Finset.univ.filter (fun x => h x = b),
          (∑ s, p x s) * entropy (fun s => p x s / (∑ s, p x s)) :=
        (Finset.sum_fiberwise (Finset.univ) h
          (fun x => (∑ s, p x s) * entropy (fun s => p x s / (∑ s, p x s)))).symm
    _ ≤ ∑ b, (∑ s, pushRow p h b s) *
          entropy (fun s => pushRow p h b s / (∑ s, pushRow p h b s)) :=
        Finset.sum_le_sum fun b _ => hstep b

/-! ## 4. 互信息的「第一个坐标条件熵」形式 -/

/-- 转置联合律的联合熵不变。 -/
theorem jointEntropy_transpose (p : Y → S → ℝ) :
    jointEntropy (fun s y => p y s) = jointEntropy p := by
  unfold jointEntropy entropy
  show -∑ z : S × Y, p z.2 z.1 * Real.logb 2 (p z.2 z.1)
      = -∑ z : Y × S, p z.1 z.2 * Real.logb 2 (p z.1 z.2)
  rw [Fintype.sum_prod_type (f := fun z : S × Y => p z.2 z.1 * Real.logb 2 (p z.2 z.1)),
    Fintype.sum_prod_type (f := fun z : Y × S => p z.1 z.2 * Real.logb 2 (p z.1 z.2)),
    Finset.sum_comm]

/-- `I(Y;S) = H(Y) - H(Y|S)`，其中 `H(Y|S)` 是转置律的条件熵。 -/
theorem mutualInfo_eq_entropy_margX_sub_condT {p : Y → S → ℝ} (hp : IsJointPMF p) :
    mutualInfo p = entropy (margX p) - condEntropy (fun s y => p y s) := by
  have htrans : IsJointPMF (fun s y => p y s) :=
    { nonneg := fun s y => hp.nonneg y s
      sum_eq_one := by rw [Finset.sum_comm]; exact hp.sum_eq_one }
  have hchain : jointEntropy (fun s y => p y s)
      = entropy (margX (fun s y => p y s)) + condEntropy (fun s y => p y s) :=
    jointEntropy_eq_entropy_margX_add_condEntropy htrans
  rw [jointEntropy_transpose] at hchain
  have hmy : margX (fun s y => p y s) = margY p := rfl
  rw [hmy] at hchain
  have hdef : mutualInfo p = entropy (margX p) + entropy (margY p) - jointEntropy p := rfl
  rw [hdef, hchain]
  ring

/-! ## 5. 数据处理不等式：确定性推前不增互信息 -/

/-- 转置与推前的关系：`transpose (pushJ J g) = pushRow (transpose J) g`。 -/
theorem transpose_pushJ (J : Y → S → ℝ) (g : S → S) :
    (fun s y => pushJ J g y s) = pushRow (fun s y => J y s) g := rfl

/-- **V8.1 核心 DPI**：确定性推前 `g` 不增互信息，`I(Y; g(S)) ≤ I(Y; S)`。
路线：`I = H(Y) - H(Y|·)`（转置形式）+ `Y`-边缘推前不变 + 粗化条件变量不减条件熵。 -/
theorem mutualInfo_pushJ_le {J : Y → S → ℝ} (hJ : IsJointPMF J) (g : S → S) :
    mutualInfo (pushJ J g) ≤ mutualInfo J := by
  rw [mutualInfo_eq_entropy_margX_sub_condT (pushJ_isJointPMF hJ g),
    mutualInfo_eq_entropy_margX_sub_condT hJ, margX_pushJ]
  have htrans : IsJointPMF (fun s y => J y s) :=
    { nonneg := fun s y => hJ.nonneg y s
      sum_eq_one := by rw [Finset.sum_comm]; exact hJ.sum_eq_one }
  have hge : condEntropy (fun s y => J y s) ≤ condEntropy (fun s y => pushJ J g y s) :=
    condEntropy_pushRow_ge (S := Y) (p := fun s y => J y s) htrans g
  linarith

/-! ## 6. 变化链、信息税与逐层累加（V8.1①②） -/

/-- 链的第 `i` 步；`i ≥ k` 时取恒等（题面只用到 `i < k`）。 -/
def step {k : ℕ} (T : Fin k → S → S) (i : ℕ) : S → S :=
  if h : i < k then T ⟨i, h⟩ else id

/-- 累积链：`chain T 0 = id`，`chain T (i+1) = step T i ∘ chain T i`。 -/
def chain {k : ℕ} (T : Fin k → S → S) : ℕ → S → S
  | 0 => id
  | (i + 1) => step T i ∘ chain T i

/-- 桥接引理（`@[simp]`，供下游重写；公理审计不单独覆盖定理体为 `rfl` 的定义展开）。 -/
@[simp] theorem chain_zero {k : ℕ} (T : Fin k → S → S) : chain T 0 = id := rfl

@[simp] theorem chain_succ {k : ℕ} (T : Fin k → S → S) (i : ℕ) :
    chain T (i + 1) = step T i ∘ chain T i := rfl

/-- 第 `i < k` 步就是题面给的 `T i`。 -/
theorem chain_succ_of_lt {k : ℕ} (T : Fin k → S → S) (i : ℕ) (hi : i < k) :
    chain T (i + 1) = T ⟨i, hi⟩ ∘ chain T i := by
  rw [chain_succ]
  congr 1
  show (if h : i < k then T ⟨i, h⟩ else id) = T ⟨i, hi⟩
  rw [dite_eq_left hi]

/-- `I i`：第 `i` 层状态与 `Y` 的香农互信息。 -/
def infoJ {k : ℕ} (J : Y → S → ℝ) (T : Fin k → S → S) (i : ℕ) : ℝ :=
  mutualInfo (pushJ J (chain T i))

/-- 第 `i` 步的信息税（0-index 口径：`I i - I (i+1)`）。 -/
def taxJ {k : ℕ} (J : Y → S → ℝ) (T : Fin k → S → S) (i : ℕ) : ℝ :=
  infoJ J T i - infoJ J T (i + 1)

/-- **V8.1①（精确逐层累加 / 望远镜求和）**：
`I(Y;S_0) - I(Y;S_k) = ∑_{i<k} (I i - I (i+1))`。 -/
theorem v8_1_1_telescope {k : ℕ} (J : Y → S → ℝ) (T : Fin k → S → S) :
    infoJ J T 0 - infoJ J T k = ∑ i ∈ Finset.range k, taxJ J T i := by
  have h := Finset.sum_range_sub (f := fun i => infoJ J T i) k
  have h1 : ∑ i ∈ Finset.range k, taxJ J T i
      = -∑ i ∈ Finset.range k, (infoJ J T (i + 1) - infoJ J T i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    show taxJ J T i = -(infoJ J T (i + 1) - infoJ J T i)
    unfold taxJ
    ring
  rw [h1, h]
  ring

/-- **V8.1①（每步税非负 = 确定性数据处理不等式）**：`I (i+1) ≤ I i`。 -/
theorem v8_1_1_dpi {k : ℕ} (J : Y → S → ℝ) (hJ : IsJointPMF J) (T : Fin k → S → S) (i : ℕ) :
    infoJ J T (i + 1) ≤ infoJ J T i := by
  show mutualInfo (pushJ J (chain T (i + 1))) ≤ mutualInfo (pushJ J (chain T i))
  rw [chain_succ, pushJ_comp]
  exact mutualInfo_pushJ_le (pushJ_isJointPMF hJ (chain T i)) (step T i)

/-- **V8.1①（累加非负）**：`0 ≤ I 0 - I k`。 -/
theorem v8_1_1_tax_nonneg {k : ℕ} (J : Y → S → ℝ) (hJ : IsJointPMF J) (T : Fin k → S → S) :
    0 ≤ infoJ J T 0 - infoJ J T k := by
  rw [v8_1_1_telescope]
  refine Finset.sum_nonneg fun i _ => ?_
  have h := v8_1_1_dpi J hJ T i
  show 0 ≤ taxJ J T i
  unfold taxJ
  linarith

/-- 单射自映射的前推行：`pushforward P g s = P (e.symm s)`（`e` 是 `g` 的双射化）。 -/
theorem pushforward_apply_of_injective {P : S → ℝ} {g : S → S}
    (hinj : Function.Injective g) (e : S ≃ S) (he : ∀ x, e x = g x) (s : S) :
    pushforward P g s = P (e.symm s) := by
  unfold pushforward
  have hgs : g (e.symm s) = s := by rw [← he, Equiv.apply_symm_apply]
  calc ∑ x, (if g x = s then P x else 0)
      = (if g (e.symm s) = s then P (e.symm s) else 0) := by
        refine Finset.sum_eq_single (e.symm s) ?_ ?_
        · intro x _ hx
          by_cases h : g x = s
          · exfalso
            apply hx
            have h1 : e x = s := by rw [he, h]
            calc x = e.symm (e x) := (Equiv.symm_apply_apply e x).symm
              _ = e.symm s := by rw [h1]
          · rw [ite_eq_right h]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
    _ = P (e.symm s) := by rw [ite_eq_left hgs]

/-- 单射推前的逐点形式：`pushJ J g y s = J y (e.symm s)`。 -/
theorem pushJ_apply_of_injective {J : Y → S → ℝ} {g : S → S}
    (hinj : Function.Injective g) (e : S ≃ S) (he : ∀ x, e x = g x) (y : Y) (s : S) :
    pushJ J g y s = J y (e.symm s) := by
  exact pushforward_apply_of_injective (P := fun x => J y x) hinj e he s

/-- 重标号不改变熵：`H(P ∘ e⁻¹) = H(P)`。 -/
theorem entropy_comp_equiv (P : S → ℝ) (e : S ≃ S) :
    entropy (fun s => P (e.symm s)) = entropy P := by
  unfold entropy
  congr 1
  exact Equiv.sum_comp e.symm (fun s => P s * Real.logb 2 (P s))

/-- **V8.1②（重标号不变性）**：有限型上单射推前是重标号，不改变互信息。 -/
theorem v8_1_2_relabel_invariant {J : Y → S → ℝ} (hJ : IsJointPMF J) {g : S → S}
    (hinj : Function.Injective g) : mutualInfo (pushJ J g) = mutualInfo J := by
  obtain ⟨e, he⟩ : ∃ e : S ≃ S, ∀ x, e x = g x :=
    ⟨Equiv.ofBijective g ⟨hinj, (Finite.injective_iff_surjective).mp hinj⟩, fun x => rfl⟩
  have hMX : margX (pushJ J g) = margX J := margX_pushJ J g
  have hMY : entropy (margY (pushJ J g)) = entropy (margY J) := by
    rw [margY_pushJ]
    have hpt : pushforward (margY J) g = fun s => margY J (e.symm s) := by
      funext s
      exact pushforward_apply_of_injective hinj e he s
    rw [hpt]
    exact entropy_comp_equiv (margY J) e
  have hJT : jointEntropy (pushJ J g) = jointEntropy J := by
    unfold jointEntropy entropy
    have hterm : ∀ z : Y × S, pushJ J g z.1 z.2 * Real.logb 2 (pushJ J g z.1 z.2)
        = J z.1 (e.symm z.2) * Real.logb 2 (J z.1 (e.symm z.2)) := by
      intro z
      rw [pushJ_apply_of_injective hinj e he]
    rw [Finset.sum_congr rfl (fun z _ => hterm z)]
    congr 1
    exact Equiv.sum_comp (Equiv.prodCongr (Equiv.refl Y) e.symm)
      (fun z : Y × S => J z.1 z.2 * Real.logb 2 (J z.1 z.2))
  unfold mutualInfo
  rw [hMX, hMY, hJT]

/-- **V8.1②（可逆步零税）**：若第 `i` 步（`i < k`）的 `T i` 单射（有限型上即双射重标号），
则该步信息税为零，`I i = I (i+1)`。 -/
theorem v8_1_2_inj_zero_tax {k : ℕ} (J : Y → S → ℝ) (hJ : IsJointPMF J) (T : Fin k → S → S)
    (i : ℕ) (hi : i < k) (hinj : Function.Injective (T ⟨i, hi⟩)) :
    infoJ J T i = infoJ J T (i + 1) := by
  show mutualInfo (pushJ J (chain T i)) = mutualInfo (pushJ J (chain T (i + 1)))
  rw [chain_succ_of_lt T i hi, pushJ_comp]
  exact (v8_1_2_relabel_invariant (pushJ_isJointPMF hJ (chain T i)) hinj).symm

/-! ## 7. V8.2 变化链的非交换性（`Bool × Bool × Bool`） -/

/-- 可逆升维重排 `T_lift (a,b,c) = (a, b, c ≠ (a ≠ b))`。 -/
def tLift (z : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (z.1, z.2.1, z.2.2 != (z.1 != z.2.1))

/-- 不可逆截断投影 `T_drop (a,b,c) = (false, false, c)`。 -/
def tDrop (z : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (false, false, z.2.2)

/-- 初始嵌入 `z₀(x₁,x₂) = (x₁, x₂, false)`。 -/
def z0 (x1 x2 : Bool) : Bool × Bool × Bool := (x1, x2, false)

/-- XOR 标签 `Y = x₁ ≠ x₂`。 -/
def yxor (x1 x2 : Bool) : Bool := x1 != x2

/-- 链 1：先重排后截断 `T_drop ∘ T_lift ∘ z₀`。 -/
def chainF1 (x : Bool × Bool) : Bool × Bool × Bool := tDrop (tLift (z0 x.1 x.2))

/-- 链 2：先截断后重排 `T_lift ∘ T_drop ∘ z₀`。 -/
def chainF2 (x : Bool × Bool) : Bool × Bool × Bool := tLift (tDrop (z0 x.1 x.2))

/-- **V8.2①**：`T_lift` 是严格对合（`T_lift ∘ T_lift = id`）。 -/
theorem v8_2_1_tLift_involutive : ∀ z : Bool × Bool × Bool, tLift (tLift z) = z := by
  rintro ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> rfl

/-- **V8.2①（对合推论）**：`T_lift` 是双射（重排完全可逆）。 -/
theorem v8_2_1_tLift_bijective : Function.Bijective tLift := by
  constructor
  · intro z w h
    have h2 := congrArg tLift h
    rwa [v8_2_1_tLift_involutive z, v8_2_1_tLift_involutive w] at h2
  · intro w
    exact ⟨tLift w, v8_2_1_tLift_involutive w⟩

/-- 链 1 的完整输出公式：`(false, false, x₁ ≠ x₂)`。 -/
theorem v8_2_2_chainF1_eq (x1 x2 : Bool) :
    chainF1 (x1, x2) = (false, false, yxor x1 x2) := by
  cases x1 <;> cases x2 <;> rfl

/-- **V8.2②**：链 1 输出的第三位恰是 XOR 标签 `Y`（线性可读）。 -/
theorem v8_2_2_chain1_third (x1 x2 : Bool) : (chainF1 (x1, x2)).2.2 = yxor x1 x2 := by
  rw [v8_2_2_chainF1_eq]

/-- **V8.2③**：链 2 输出恒为 `(false, false, false)`（信息永久坍缩）。 -/
theorem v8_2_3_chain2_const (x1 x2 : Bool) : chainF2 (x1, x2) = (false, false, false) := by
  cases x1 <;> cases x2 <;> rfl

/-! ### V8.2 的联合律与香农互信息数值 -/

/-- 图的均匀联合律：`X` 在 4 点均匀、输出为确定性函数 `f`。 -/
noncomputable def graphJoint (f : Bool × Bool → Bool × Bool × Bool) :
    (Bool × Bool) → (Bool × Bool × Bool) → ℝ :=
  fun x z => if f x = z then (1 / 4 : ℝ) else 0

theorem graphJoint_isJointPMF (f : Bool × Bool → Bool × Bool × Bool) :
    IsJointPMF (graphJoint f) where
  nonneg x z := by
    unfold graphJoint
    split_ifs <;> norm_num
  sum_eq_one := by
    have h1 : ∀ x : Bool × Bool, (∑ z, (if f x = z then (1 / 4 : ℝ) else 0)) = 1 / 4 := by
      intro x
      rw [Finset.sum_ite_eq]
      simp
    unfold graphJoint
    rw [Finset.sum_congr rfl (fun x _ => h1 x)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
    norm_num

/-- 图联合律的行是退化分布，故条件熵为零。 -/
theorem condEntropy_graphJoint (f : Bool × Bool → Bool × Bool × Bool) :
    condEntropy (graphJoint f) = 0 := by
  have hrow : ∀ x : Bool × Bool, (∑ z, (if f x = z then (1 / 4 : ℝ) else 0)) = 1 / 4 := by
    intro x
    rw [Finset.sum_ite_eq]
    simp
  unfold condEntropy graphJoint
  have hterm : ∀ x : Bool × Bool, ∀ z : Bool × Bool × Bool,
      (if f x = z then (1 / 4 : ℝ) else 0) *
        Real.logb 2 ((if f x = z then (1 / 4 : ℝ) else 0) /
          (∑ z', (if f x = z' then (1 / 4 : ℝ) else 0))) = 0 := by
    intro x z
    rw [hrow x]
    by_cases hz : f x = z
    · rw [ite_eq_left hz]
      norm_num
    · rw [ite_eq_right hz]
      ring
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun z _ => hterm x z))]
  simp

/-- 图联合律的互信息 = 输出边缘的熵。 -/
theorem mutualInfo_graphJoint (f : Bool × Bool → Bool × Bool × Bool) :
    mutualInfo (graphJoint f) = entropy (margY (graphJoint f)) := by
  rw [mutualInfo_eq_entropy_sub_cond (graphJoint_isJointPMF f), condEntropy_graphJoint]
  ring

/-- 两点支撑熵 = 1 bit。 -/
theorem entropy_two_point {κ : Type*} [Fintype κ] [DecidableEq κ] {a b : κ} (hab : a ≠ b) :
    entropy (fun z => if z = a ∨ z = b then (1 / 2 : ℝ) else 0) = 1 := by
  have hlog : Real.logb 2 (1 / 2) = -1 := MathlibEnv.Track4a.logb_two_half
  have hval : ∀ z : κ, (if z = a ∨ z = b then (1 / 2 : ℝ) else 0)
      = (if z = a then (1 / 2 : ℝ) else 0) + (if z = b then (1 / 2 : ℝ) else 0) := by
    intro z
    by_cases h1 : z = a
    · rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right (by rw [h1]; exact hab), add_zero]
    · by_cases h2 : z = b
      · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2, zero_add]
      · rw [ite_eq_right (fun h => h.elim h1 h2), ite_eq_right h1, ite_eq_right h2, add_zero]
  have hterm : ∀ z : κ, (if z = a ∨ z = b then (1 / 2 : ℝ) else 0) *
      Real.logb 2 (if z = a ∨ z = b then (1 / 2 : ℝ) else 0)
      = (if z = a then (1 / 2 * Real.logb 2 (1 / 2)) else 0)
        + (if z = b then (1 / 2 * Real.logb 2 (1 / 2)) else 0) := by
    intro z
    by_cases h1 : z = a
    · rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right (by rw [h1]; exact hab)]
      ring
    · by_cases h2 : z = b
      · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2]
        ring
      · rw [ite_eq_right (fun h => h.elim h1 h2), ite_eq_right h1, ite_eq_right h2]
        ring
  unfold entropy
  rw [Finset.sum_congr rfl (fun z _ => hterm z), Finset.sum_add_distrib]
  have h1 : ∑ z : κ, (if z = a then (1 / 2 * Real.logb 2 (1 / 2)) else 0)
      = 1 / 2 * Real.logb 2 (1 / 2) := by
    rw [Finset.sum_ite_eq']
    simp
  have h2 : ∑ z : κ, (if z = b then (1 / 2 * Real.logb 2 (1 / 2)) else 0)
      = 1 / 2 * Real.logb 2 (1 / 2) := by
    rw [Finset.sum_ite_eq']
    simp
  rw [h1, h2, hlog]
  norm_num

/-- 单点支撑熵 = 0 bit。 -/
theorem entropy_single_point {κ : Type*} [Fintype κ] [DecidableEq κ] (a : κ) :
    entropy (fun z => if z = a then (1 : ℝ) else 0) = 0 := by
  unfold entropy
  have hterm : ∀ z : κ, (if z = a then (1 : ℝ) else 0) *
      Real.logb 2 (if z = a then (1 : ℝ) else 0) = 0 := by
    intro z
    by_cases hz : z = a <;> simp [hz]
  rw [Finset.sum_congr rfl (fun z _ => hterm z)]
  simp

/-- 四个点的求和的显式展开（`Bool × Bool`）。 -/
theorem sum_bool_pair (f : Bool × Bool → ℝ) :
    (∑ x : Bool × Bool, f x) =
      f (false, false) + f (false, true) + f (true, false) + f (true, true) := by
  simp only [Fintype.sum_prod_type]
  simp
  ring

/-- 链 1 的输出边缘：两点均匀。 -/
theorem margY_chainF1 :
    margY (graphJoint chainF1) =
      fun z => if z = (false, false, false) ∨ z = (false, false, true) then (1 / 2 : ℝ) else 0 := by
  funext z
  unfold margY graphJoint
  rw [sum_bool_pair]
  simp only [v8_2_2_chainF1_eq]
  rcases z with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> simp [yxor] <;> norm_num

/-- 链 2 的输出边缘：单点（常数输出）。 -/
theorem margY_chainF2 :
    margY (graphJoint chainF2) =
      fun z => if z = (false, false, false) then (1 : ℝ) else 0 := by
  funext z
  unfold margY graphJoint
  rw [sum_bool_pair]
  simp only [v8_2_3_chain2_const]
  rcases z with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> simp <;> norm_num

/-- **V8.2②（香农侧）**：链 1（先重排后截断）的互信息 = `1` bit。 -/
theorem v8_2_2_chain1_bit : mutualInfo (graphJoint chainF1) = 1 := by
  rw [mutualInfo_graphJoint, margY_chainF1]
  have hne : (false, false, false) ≠ ((false, false, true) : Bool × Bool × Bool) := by decide
  exact entropy_two_point hne

/-- **V8.2③（香农侧）**：链 2（先截断后重排）的互信息 = `0` bit。 -/
theorem v8_2_3_chain2_zero : mutualInfo (graphJoint chainF2) = 0 := by
  rw [mutualInfo_graphJoint, margY_chainF2]
  exact entropy_single_point (false, false, false)

/-- **V8.2（非交换 / 顺序不可逆）**：两条复合链的香农互信息 `1 ≠ 0` 严格不同。 -/
theorem v8_2_noncommutative :
    mutualInfo (graphJoint chainF1) ≠ mutualInfo (graphJoint chainF2) := by
  rw [v8_2_2_chain1_bit, v8_2_3_chain2_zero]
  norm_num

/-! ## 8. 零信息税 ⇔ 充分统计量（V8.1③，加权 KL 路线）

本节的「税」用**条件互信息**的加权 KL 形式定义：
对第 `i` 步，`cmi i = ∑_s P_S(s) · KL( P(Y | S=s) ‖ P(Y | S_{i+1}=T_i(s)) )`。
它一次给出两件事：`cmi i ≥ 0`，以及 `cmi i = 0 ⇔ 同纤维内 Y-条件分布一致`（充分统计量）。
「信息税 = 条件互信息」的等式性未形式化（PARTIAL，见文件头「诚实标注」）。 -/

/-- `S`-条件行分布 `P(Y = · | S = s)`。 -/
def rowJ (J : Y → S → ℝ) (s : S) : Y → ℝ := fun y => J y s / margY J s

/-- `s₁, s₂` 的 `Y`-条件分布相同（充分统计量的纤维一致性）。 -/
def SameRow (J : Y → S → ℝ) (s₁ s₂ : S) : Prop := ∀ y, rowJ J s₁ y = rowJ J s₂ y

/-- 加权 KL 形式的信息税（第 `i` 步的条件互信息）。 -/
noncomputable def cmiJ {k : ℕ} (J : Y → S → ℝ) (T : Fin k → S → S) (i : ℕ) : ℝ :=
  let P := pushJ J (chain T i)
  ∑ s, margY P s * klDiv (rowJ P s) (rowJ (pushJ P (step T i)) (step T i s))

/-- 边缘质量非负。 -/
theorem margY_nonneg {P : Y → S → ℝ} (hP : IsJointPMF P) (s : S) : 0 ≤ margY P s :=
  Finset.sum_nonneg fun y _ => hP.nonneg y s

/-- `KL(p ‖ p) = 0`。 -/
theorem klDiv_self_zero (p : Y → ℝ) : klDiv p p = 0 := by
  unfold klDiv
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : p y = 0
  · rw [hy]; simp
  · rw [div_self hy, Real.logb_one, mul_zero]

/-- 行分布在正质量处是概率分布。 -/
theorem rowJ_isPMF {P : Y → S → ℝ} {s : S} (hP : IsJointPMF P) (hs : 0 < margY P s) :
    IsPMF (rowJ P s) where
  nonneg y := div_nonneg (hP.nonneg y s) hs.le
  sum_eq_one := by
    show ∑ y, P y s / margY P s = 1
    rw [← Finset.sum_div]
    show margY P s / margY P s = 1
    exact div_self (ne_of_gt hs)

/-- 纤维上的推前行：`pushJ P g y b = ∑_{x : g x = b} P y x`。 -/
theorem pushJ_fiber_sum (P : Y → S → ℝ) (g : S → S) (y : Y) (b : S) :
    pushJ P g y b = ∑ x ∈ Finset.univ.filter (fun x => g x = b), P y x := by
  rw [pushJ_apply, Finset.sum_filter]

/-- 纤维上的推前边缘：`margY (pushJ P g) b = ∑_{x : g x = b} margY P x`。 -/
theorem margY_pushJ_fiber (P : Y → S → ℝ) (g : S → S) (b : S) :
    margY (pushJ P g) b = ∑ x ∈ Finset.univ.filter (fun x => g x = b), margY P x := by
  rw [margY_pushJ]
  show (∑ x, if g x = b then margY P x else 0) = _
  rw [Finset.sum_filter]

/-- 推前后的边缘质量不减：`margY P s ≤ margY (pushJ P g) (g s)`。 -/
theorem margY_pushJ_ge {P : Y → S → ℝ} (hP : IsJointPMF P) (g : S → S) (s : S) :
    margY P s ≤ margY (pushJ P g) (g s) := by
  rw [margY_pushJ_fiber]
  exact Finset.single_le_sum (fun x _ => margY_nonneg hP x)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

/-- 推前后的单元质量不减：`P y s ≤ pushJ P g y (g s)`。 -/
theorem pushJ_ge {P : Y → S → ℝ} (hP : IsJointPMF P) (g : S → S) (y : Y) (s : S) :
    P y s ≤ pushJ P g y (g s) := by
  rw [pushJ_fiber_sum]
  exact Finset.single_le_sum (fun x _ => hP.nonneg y x)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

/-- 推前后的行分布在正质量处仍为正：纤维混合在支撑上不退化。 -/
theorem rowJ_pushJ_pos {P : Y → S → ℝ} {g : S → S} {s : S} (hP : IsJointPMF P)
    (hs : 0 < margY P s) {y : Y} (h : rowJ P s y ≠ 0) :
    0 < rowJ (pushJ P g) (g s) y := by
  have hPs : P y s ≠ 0 := by
    intro h0
    apply h
    unfold rowJ
    rw [h0, zero_div]
  have hPs' : 0 < P y s := lt_of_le_of_ne (hP.nonneg y s) (Ne.symm hPs)
  have hden : 0 < margY (pushJ P g) (g s) := lt_of_lt_of_le hs (margY_pushJ_ge hP g s)
  unfold rowJ
  exact div_pos (lt_of_lt_of_le hPs' (pushJ_ge hP g y s)) hden

/-- 两个概率分布在 `p` 的支撑上一致 ⇒ 逐点相等（用总质量 1 补齐零处）。 -/
theorem pmf_eq_of_agree_on_support {p q : Y → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    (h : ∀ y, p y ≠ 0 → p y = q y) : ∀ y, p y = q y := by
  intro y
  by_cases hy : p y = 0
  · have hone : ∑ y' ∈ Finset.univ.filter (fun y' => p y' ≠ 0), q y' = 1 := by
      have h1 : ∑ y' ∈ Finset.univ.filter (fun y' => p y' ≠ 0), q y'
          = ∑ y' ∈ Finset.univ.filter (fun y' => p y' ≠ 0), p y' :=
        Finset.sum_congr rfl fun y' hy' => (h y' (Finset.mem_filter.mp hy').2).symm
      rw [h1, ← hp.sum_eq_one]
      have hzero : ∀ y' ∈ (Finset.univ : Finset Y),
          y' ∉ Finset.univ.filter (fun y' => p y' ≠ 0) → p y' = 0 := by
        intro y' _ hy'
        by_contra hne
        exact hy' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      exact Finset.sum_subset (Finset.filter_subset _ _) hzero
    have hsplit : (∑ y' ∈ Finset.univ.filter (fun y' => p y' ≠ 0), q y')
        + (∑ y' ∈ Finset.univ.filter (fun y' => ¬ p y' ≠ 0), q y') = ∑ y', q y' := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y' _ => ?_
      by_cases hc : p y' ≠ 0 <;> simp [hc]
    rw [hq.sum_eq_one] at hsplit
    have h2 : ∑ y' ∈ Finset.univ.filter (fun y' => ¬ p y' ≠ 0), q y' = 0 := by
      linarith
    have hy2 : y ∈ Finset.univ.filter (fun y' => ¬ p y' ≠ 0) := by
      simp [hy]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun y' _ => hq.nonneg y')).mp h2 y hy2
    rw [hy, hz]
  · exact h y hy

/-- 行 `KL` 为零 ⇒ 行相等。 -/
theorem row_eq_of_klDiv_zero {p q : Y → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    (hpos : ∀ y, p y ≠ 0 → 0 < q y) (h : klDiv p q = 0) : p = q := by
  funext y
  exact pmf_eq_of_agree_on_support hp hq ((klDiv_eq_zero_iff p q hp hq hpos).mp h) y

/-- **充分统计量的纤维混合恒等式**：若同纤维内所有正质量行都等于 `rowJ P s`，
则推前后的行就是 `rowJ P s`（纤维混合不改变该行）。 -/
theorem rowJ_pushJ_eq {P : Y → S → ℝ} {g : S → S} {s : S} (hP : IsJointPMF P)
    (hs : 0 < margY P s) (hfib : ∀ x, 0 < margY P x → g x = g s → SameRow P x s) :
    rowJ (pushJ P g) (g s) = rowJ P s := by
  have hden : 0 < margY (pushJ P g) (g s) := lt_of_lt_of_le hs (margY_pushJ_ge hP g s)
  funext y
  have hPs : 0 < margY P s := hs
  show pushJ P g y (g s) / margY (pushJ P g) (g s) = P y s / margY P s
  rw [div_eq_div_iff (ne_of_gt hden) (ne_of_gt hPs)]
  rw [pushJ_fiber_sum, margY_pushJ_fiber, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨-, hgx⟩ := Finset.mem_filter.mp hx
  by_cases hx0 : margY P x = 0
  · have hPy : P y x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun y' _ => hP.nonneg y' x)).mp hx0 y (Finset.mem_univ y)
    rw [hPy, hx0, zero_mul, mul_zero]
  · have hxpos : 0 < margY P x := lt_of_le_of_ne (margY_nonneg hP x) (Ne.symm hx0)
    have hrowx : P y x = margY P x * rowJ P x y := by
      unfold rowJ; field_simp
    have hrows : P y s = margY P s * rowJ P s y := by
      unfold rowJ; field_simp
    rw [hrowx, hrows, hfib x hxpos hgx y]
    ring

/-- **条件互信息非负**：加权 KL 之和 `≥ 0`（逐纤维 Gibbs）。 -/
theorem sum_klDiv_nonneg {P : Y → S → ℝ} (hP : IsJointPMF P) (g : S → S) :
    0 ≤ ∑ s, margY P s * klDiv (rowJ P s) (rowJ (pushJ P g) (g s)) := by
  refine Finset.sum_nonneg fun s _ => ?_
  by_cases hs : margY P s = 0
  · rw [hs, zero_mul]
  · have hspos : 0 < margY P s := lt_of_le_of_ne (margY_nonneg hP s) (Ne.symm hs)
    have hden : 0 < margY (pushJ P g) (g s) := lt_of_lt_of_le hspos (margY_pushJ_ge hP g s)
    exact mul_nonneg hspos.le
      (klDiv_nonneg _ _ (rowJ_isPMF hP hspos) (rowJ_isPMF (pushJ_isJointPMF hP g) hden)
        (fun y hy => rowJ_pushJ_pos hP hspos hy))

/-- **零税 ⇔ 充分统计量**（双向）：加权 KL 之和为零当且仅当同纤维内 `Y`-条件分布一致。 -/
theorem sum_klDiv_eq_zero_iff {P : Y → S → ℝ} (hP : IsJointPMF P) (g : S → S) :
    (∑ s, margY P s * klDiv (rowJ P s) (rowJ (pushJ P g) (g s)) = 0) ↔
      ∀ s₁ s₂ : S, 0 < margY P s₁ → 0 < margY P s₂ → g s₁ = g s₂ → SameRow P s₁ s₂ := by
  constructor
  · intro hzero s₁ s₂ h1 h2 hg
    have hterm_all : ∀ s ∈ (Finset.univ : Finset S),
        margY P s * klDiv (rowJ P s) (rowJ (pushJ P g) (g s)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun s _ => by
          by_cases hs : margY P s = 0
          · rw [hs, zero_mul]
          · have hspos : 0 < margY P s := lt_of_le_of_ne (margY_nonneg hP s) (Ne.symm hs)
            have hden : 0 < margY (pushJ P g) (g s) :=
              lt_of_lt_of_le hspos (margY_pushJ_ge hP g s)
            exact mul_nonneg hspos.le
              (klDiv_nonneg _ _ (rowJ_isPMF hP hspos)
                (rowJ_isPMF (pushJ_isJointPMF hP g) hden)
                (fun y hy => rowJ_pushJ_pos hP hspos hy)))).mp hzero
    have hKL : ∀ {s : S}, 0 < margY P s →
        klDiv (rowJ P s) (rowJ (pushJ P g) (g s)) = 0 := by
      intro s hs
      have h := hterm_all s (Finset.mem_univ s)
      rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' (ne_of_gt hs)
      · exact h'
    have e1 : rowJ P s₁ = rowJ (pushJ P g) (g s₁) :=
      row_eq_of_klDiv_zero (rowJ_isPMF hP h1)
        (rowJ_isPMF (pushJ_isJointPMF hP g) (lt_of_lt_of_le h1 (margY_pushJ_ge hP g s₁)))
        (fun y hy => rowJ_pushJ_pos hP h1 hy) (hKL h1)
    have e2 : rowJ P s₂ = rowJ (pushJ P g) (g s₂) :=
      row_eq_of_klDiv_zero (rowJ_isPMF hP h2)
        (rowJ_isPMF (pushJ_isJointPMF hP g) (lt_of_lt_of_le h2 (margY_pushJ_ge hP g s₂)))
        (fun y hy => rowJ_pushJ_pos hP h2 hy) (hKL h2)
    intro y
    rw [e1, e2, hg]
  · intro hfib
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : margY P s = 0
    · rw [hs, zero_mul]
    · have hspos : 0 < margY P s := lt_of_le_of_ne (margY_nonneg hP s) (Ne.symm hs)
      have hrow := rowJ_pushJ_eq hP hspos (fun x hx hgx => hfib x s hx hspos hgx)
      rw [← hrow, klDiv_self_zero, mul_zero]

/-- **V8.1③（条件互信息非负）**：`0 ≤ cmi i`。 -/
theorem v8_1_3_cmi_nonneg {k : ℕ} (J : Y → S → ℝ) (hJ : IsJointPMF J)
    (T : Fin k → S → S) (i : ℕ) : 0 ≤ cmiJ J T i :=
  sum_klDiv_nonneg (pushJ_isJointPMF hJ (chain T i)) (step T i)

/-- **V8.1③（零税 ⇔ 充分统计量，双向）**：
第 `i` 步的条件互信息 `cmi i = 0` 当且仅当该步把 `S` 压成关于 `Y` 的充分统计量
（同一纤维内所有正质量的 `Y`-条件分布完全一致）。 -/
theorem v8_1_3_tax_zero_iff_sufficient {k : ℕ} (J : Y → S → ℝ) (hJ : IsJointPMF J)
    (T : Fin k → S → S) (i : ℕ) :
    cmiJ J T i = 0 ↔ ∀ s₁ s₂ : S,
      0 < margY (pushJ J (chain T i)) s₁ →
      0 < margY (pushJ J (chain T i)) s₂ →
      step T i s₁ = step T i s₂ →
      SameRow (pushJ J (chain T i)) s₁ s₂ :=
  sum_klDiv_eq_zero_iff (pushJ_isJointPMF hJ (chain T i)) (step T i)

/-! ## 9. V-可用信息侧：链 1 = 1 bit vs 链 2 = 0 bit（V8.2④）

**⚠ 辅助视角（对照用）**：本节先给「只读输出的**软预测器全族**」版本（`PredFamily`，逐行正、归一）。
全族下 `V`-条件熵恰是 `H(Y|Z)`，于是 `V`-信息退化为香农互信息（同义反复），
它**不是** plan 要求的「线性 `V`-可用信息」；plan 口径的**线性族**版本见 §10
（`v8_2_4_*_vInfo_linear`）。本节仅作对照与计算内核复用。

`V`-条件熵是**条件交叉熵**在族上的下确界：
* 链 1：输出第三位可读，`V`-条件熵下确界 = `0`（ε-软化可任意逼近），`V`-信息 = `H(Y) = 1` bit；
* 链 2：输出恒常数，任何只读输出的预测器都只看到常数，下确界 = `H(Y) = 1`，
  `V`-信息 = `0` bit。
这与香农侧的 `1` vs `0` 完全一致（非交换性在两套信息度量下都成立）。 -/

/-- 只读输出的软预测器族：逐行正值、归一（输出空间 `κ`）。 -/
def PredFamily (κ : Type*) [Fintype κ] : Set (κ → Bool → ℝ) :=
  {q | (∀ z y, 0 < q z y) ∧ ∀ z, (∑ y, q z y) = 1}

/-- 条件交叉熵（bit）：`-∑_x ∑_z J x z · log₂ q(z, Y(x))`。 -/
noncomputable def condCE (J : (Bool × Bool) → Bool × Bool × Bool → ℝ)
    (q : Bool × Bool × Bool → Bool → ℝ) : ℝ :=
  -∑ x, ∑ z, J x z * Real.logb 2 (q z (yxor x.1 x.2))

/-- `V`-条件熵：软预测器族上的条件交叉熵下确界。 -/
noncomputable def vCondEntropy (J : (Bool × Bool) → Bool × Bool × Bool → ℝ) : ℝ :=
  sInf {c : ℝ | ∃ q ∈ PredFamily (Bool × Bool × Bool), c = condCE J q}

/-- 标签熵 `H(Y) = 1` bit（均匀 XOR 标签）。 -/
noncomputable def hY : ℝ := entropy (fun _ : Bool => (1 / 2 : ℝ))

theorem hY_eq_one : hY = 1 := by
  unfold hY entropy
  rw [Fintype.sum_bool]
  simp [MathlibEnv.Track4a.logb_two_half]
  norm_num

/-- `V`-可用信息：`H(Y) - H_V(Y | 输出)`。 -/
noncomputable def vInfo (J : (Bool × Bool) → Bool × Bool × Bool → ℝ) : ℝ :=
  hY - vCondEntropy J

/-- 常数族：均匀预测器。 -/
def uniformPred : Bool × Bool × Bool → Bool → ℝ := fun _ _ => (1 / 2 : ℝ)

theorem uniformPred_mem' : uniformPred ∈ PredFamily (Bool × Bool × Bool) := by
  constructor
  · intro z y
    norm_num [uniformPred]
  · intro z
    show (∑ y : Bool, (1 / 2 : ℝ)) = 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
    norm_num

/-- 软化预测器：以概率 `1-t` 输出第三位，以概率 `t` 输出其反面。 -/
def tempered (t : ℝ) : Bool × Bool × Bool → Bool → ℝ :=
  fun z y => if z.2.2 = y then 1 - t else t

theorem tempered_mem {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    tempered t ∈ PredFamily (Bool × Bool × Bool) := by
  constructor
  · intro z y
    by_cases h : z.2.2 = y
    · rw [tempered, ite_eq_left h]; linarith
    · rw [tempered, ite_eq_right h]; exact ht0
  · intro z
    show (∑ y : Bool, (if z.2.2 = y then 1 - t else t)) = 1
    rw [Fintype.sum_bool]
    by_cases h : z.2.2 <;> simp [h] <;> ring

/-- 图联合律下的条件交叉熵：只留图上的 4 项。 -/
theorem condCE_graph (f : Bool × Bool → Bool × Bool × Bool)
    (q : Bool × Bool × Bool → Bool → ℝ) :
    condCE (graphJoint f) q
      = -(1 / 4) * ∑ x : Bool × Bool, Real.logb 2 (q (f x) (yxor x.1 x.2)) := by
  have hinner : ∀ x : Bool × Bool,
      (∑ z, (if f x = z then (1 / 4 : ℝ) else 0) * Real.logb 2 (q z (yxor x.1 x.2)))
        = (1 / 4) * Real.logb 2 (q (f x) (yxor x.1 x.2)) := by
    intro x
    have h := Finset.sum_ite_eq (Finset.univ : Finset (Bool × Bool × Bool)) (f x)
      (fun z => (1 / 4 : ℝ) * Real.logb 2 (q z (yxor x.1 x.2)))
    simp only [Finset.mem_univ, ite_true] at h
    rw [← h]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : f x = z
    · rw [ite_eq_left hz, ite_eq_left hz]
    · rw [ite_eq_right hz, ite_eq_right hz]; ring
  unfold condCE graphJoint
  rw [Finset.sum_congr rfl fun x _ => hinner x]
  have hfac : (∑ x : Bool × Bool, (1 / 4) * Real.logb 2 (q (f x) (yxor x.1 x.2)))
      = (1 / 4) * ∑ x : Bool × Bool, Real.logb 2 (q (f x) (yxor x.1 x.2)) := by
    rw [Finset.mul_sum]
  rw [hfac]
  ring

/-- 链 1 的条件交叉熵闭式。 -/
theorem condCE_chainF1 (q : Bool × Bool × Bool → Bool → ℝ) :
    condCE (graphJoint chainF1) q
      = -(1 / 2) * (Real.logb 2 (q (false, false, false) false)
          + Real.logb 2 (q (false, false, true) true)) := by
  rw [condCE_graph, sum_bool_pair]
  have e1 : chainF1 (false, false) = (false, false, false) := by decide
  have e2 : chainF1 (false, true) = (false, false, true) := by decide
  have e3 : chainF1 (true, false) = (false, false, true) := by decide
  have e4 : chainF1 (true, true) = (false, false, false) := by decide
  have y1 : yxor false false = false := by decide
  have y2 : yxor false true = true := by decide
  have y3 : yxor true false = true := by decide
  have y4 : yxor true true = false := by decide
  rw [e1, e2, e3, e4, y1, y2, y3, y4]
  ring

/-- 链 2 的条件交叉熵闭式（输出恒常数）。 -/
theorem condCE_chainF2 (q : Bool × Bool × Bool → Bool → ℝ) :
    condCE (graphJoint chainF2) q
      = -(1 / 2) * (Real.logb 2 (q (false, false, false) false)
          + Real.logb 2 (q (false, false, false) true)) := by
  rw [condCE_graph, sum_bool_pair]
  have e1 : chainF2 (false, false) = (false, false, false) := by decide
  have e2 : chainF2 (false, true) = (false, false, false) := by decide
  have e3 : chainF2 (true, false) = (false, false, false) := by decide
  have e4 : chainF2 (true, true) = (false, false, false) := by decide
  have y1 : yxor false false = false := by decide
  have y2 : yxor false true = true := by decide
  have y3 : yxor true false = true := by decide
  have y4 : yxor true true = false := by decide
  rw [e1, e2, e3, e4, y1, y2, y3, y4]
  ring

/-- 族内的预测器每点不超过 1。 -/
theorem predFamily_le_one {q : Bool × Bool × Bool → Bool → ℝ}
    (hq : q ∈ PredFamily (Bool × Bool × Bool)) (z : Bool × Bool × Bool) (y : Bool) :
    q z y ≤ 1 := by
  have h1 := Finset.single_le_sum (f := fun y' : Bool => q z y')
    (fun y' _ => le_of_lt (hq.1 z y')) (Finset.mem_univ y)
  rw [hq.2 z] at h1
  exact h1

/-- **V8.2④-A**：链 1 的 `V`-条件熵 = `0`（软预测器可任意逼近完美读数）。 -/
theorem vCondEntropy_chainF1 : vCondEntropy (graphJoint chainF1) = 0 := by
  set S : Set ℝ := {c : ℝ | ∃ q ∈ PredFamily (Bool × Bool × Bool), c = condCE (graphJoint chainF1) q}
  have hne : S.Nonempty :=
    ⟨condCE (graphJoint chainF1) uniformPred, uniformPred, uniformPred_mem', rfl⟩
  have hbdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro c ⟨q, hq, rfl⟩
    rw [condCE_chainF1]
    have hA : Real.logb 2 (q (false, false, false) false) ≤ 0 :=
      Real.logb_nonpos (by norm_num) (le_of_lt (hq.1 _ _)) (predFamily_le_one hq _ _)
    have hB : Real.logb 2 (q (false, false, true) true) ≤ 0 :=
      Real.logb_nonpos (by norm_num) (le_of_lt (hq.1 _ _)) (predFamily_le_one hq _ _)
    nlinarith
  apply le_antisymm
  · -- `sInf ≤ 0`：取软化预测器，误差可任意小
    refine le_of_forall_pos_le_add ?_
    intro ε hε
    show sInf S ≤ 0 + ε
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set t : ℝ := min (1 / 2) (ε * Real.log 2 / 4) with ht
    have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
    have ht1 : t ≤ 1 / 2 := min_le_left _ _
    have ht2 : t ≤ ε * Real.log 2 / 4 := min_le_right _ _
    have hmem : tempered t ∈ PredFamily (Bool × Bool × Bool) := tempered_mem ht0 ht1
    have hle : sInf S ≤ condCE (graphJoint chainF1) (tempered t) :=
      csInf_le hbdd ⟨tempered t, hmem, rfl⟩
    have hval : condCE (graphJoint chainF1) (tempered t) = -Real.logb 2 (1 - t) := by
      rw [condCE_chainF1]
      have h1 : tempered t (false, false, false) false = 1 - t := by
        show (if (false : Bool) = false then 1 - t else t) = 1 - t
        rw [ite_eq_left rfl]
      have h2 : tempered t (false, false, true) true = 1 - t := by
        show (if (true : Bool) = true then 1 - t else t) = 1 - t
        rw [ite_eq_left rfl]
      rw [h1, h2]
      ring
    have hsmall : -Real.logb 2 (1 - t) ≤ ε := by
      have h1t : 0 < 1 - t := by linarith
      have hlog : Real.log (1 / (1 - t)) ≤ 2 * t := by
        have h := Real.log_le_sub_one_of_pos (div_pos one_pos h1t)
        have h2 : 1 / (1 - t) - 1 = t / (1 - t) := by
          field_simp
          ring
        rw [h2] at h
        have h3 : t / (1 - t) ≤ 2 * t := by
          rw [div_le_iff₀ h1t]
          nlinarith
        linarith
      have hconv : -Real.logb 2 (1 - t) = Real.log (1 / (1 - t)) / Real.log 2 := by
        rw [Real.logb, one_div, Real.log_inv]
        ring
      rw [hconv, div_le_iff₀ hlog2]
      nlinarith [hlog, ht2, hlog2, hε]
    linarith
  · -- `0 ≤ sInf`：族内每个成员的条件交叉熵都非负
    show 0 ≤ sInf S
    refine le_csInf hne ?_
    intro c hc
    rcases hc with ⟨q, hq, rfl⟩
    rw [condCE_chainF1]
    have hA : Real.logb 2 (q (false, false, false) false) ≤ 0 :=
      Real.logb_nonpos (by norm_num) (le_of_lt (hq.1 _ _)) (predFamily_le_one hq _ _)
    have hB : Real.logb 2 (q (false, false, true) true) ≤ 0 :=
      Real.logb_nonpos (by norm_num) (le_of_lt (hq.1 _ _)) (predFamily_le_one hq _ _)
    nlinarith

/-- **V8.2④-B**：链 2 的 `V`-条件熵 = `1`（输出常数，任何预测器都无法读取 `Y`）。 -/
theorem vCondEntropy_chainF2 : vCondEntropy (graphJoint chainF2) = 1 := by
  set S : Set ℝ := {c : ℝ | ∃ q ∈ PredFamily (Bool × Bool × Bool), c = condCE (graphJoint chainF2) q}
  have hne : S.Nonempty :=
    ⟨condCE (graphJoint chainF2) uniformPred, uniformPred, uniformPred_mem', rfl⟩
  have hbdd : BddBelow S := by
    refine ⟨1, ?_⟩
    rintro c ⟨q, hq, rfl⟩
    rw [condCE_chainF2]
    have ha : 0 < q (false, false, false) false := hq.1 _ _
    have hb : 0 < q (false, false, false) true := hq.1 _ _
    have hsum : q (false, false, false) false + q (false, false, false) true = 1 := by
      have h := hq.2 (false, false, false)
      rw [Fintype.sum_bool] at h
      linarith
    have hmul : q (false, false, false) false * q (false, false, false) true ≤ 1 / 4 := by
      nlinarith [sq_nonneg (q (false, false, false) false - q (false, false, false) true)]
    have hlog : Real.logb 2 (q (false, false, false) false * q (false, false, false) true)
        ≤ Real.logb 2 (1 / 4 : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (mul_pos ha hb) hmul
    rw [Real.logb_mul (ne_of_gt ha) (ne_of_gt hb)] at hlog
    have h14 : Real.logb 2 (1 / 4 : ℝ) = -2 := MathlibEnv.Track4a.logb_two_quarter
    rw [h14] at hlog
    nlinarith
  have hmem_uni : uniformPred ∈ PredFamily (Bool × Bool × Bool) := uniformPred_mem'
  have hval_uni : condCE (graphJoint chainF2) uniformPred = 1 := by
    rw [condCE_chainF2]
    have h1 : uniformPred (false, false, false) false = 1 / 2 := rfl
    have h2 : uniformPred (false, false, false) true = 1 / 2 := rfl
    rw [h1, h2, MathlibEnv.Track4a.logb_two_half]
    norm_num
  apply le_antisymm
  · show sInf S ≤ 1
    have hle : sInf S ≤ condCE (graphJoint chainF2) uniformPred :=
      csInf_le hbdd ⟨uniformPred, hmem_uni, rfl⟩
    linarith
  · show 1 ≤ sInf S
    refine le_csInf hne ?_
    intro c hc
    rcases hc with ⟨q, hq, rfl⟩
    have ha : 0 < q (false, false, false) false := hq.1 _ _
    have hb : 0 < q (false, false, false) true := hq.1 _ _
    have hsum : q (false, false, false) false + q (false, false, false) true = 1 := by
      have h := hq.2 (false, false, false)
      rw [Fintype.sum_bool] at h
      linarith
    have hmul : q (false, false, false) false * q (false, false, false) true ≤ 1 / 4 := by
      nlinarith [sq_nonneg (q (false, false, false) false - q (false, false, false) true)]
    have hlog : Real.logb 2 (q (false, false, false) false * q (false, false, false) true)
        ≤ Real.logb 2 (1 / 4 : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (mul_pos ha hb) hmul
    rw [Real.logb_mul (ne_of_gt ha) (ne_of_gt hb)] at hlog
    have h14 : Real.logb 2 (1 / 4 : ℝ) = -2 := MathlibEnv.Track4a.logb_two_quarter
    rw [h14] at hlog
    rw [condCE_chainF2]
    nlinarith

/-- **V8.2④（全族辅助版，链 1）**：全族下 `V`-可用信息 = `1` bit（= 香农互信息，同义反复，仅对照）。 -/
theorem v8_2_4_chain1_vInfo : vInfo (graphJoint chainF1) = 1 := by
  unfold vInfo
  rw [vCondEntropy_chainF1, hY_eq_one]
  norm_num

/-- **V8.2④（全族辅助版，链 2）**：全族下 `V`-可用信息 = `0` bit（仅对照）。 -/
theorem v8_2_4_chain2_vInfo : vInfo (graphJoint chainF2) = 0 := by
  unfold vInfo
  rw [vCondEntropy_chainF2, hY_eq_one]
  norm_num

/-- **V8.2④（全族辅助版，非交换）**：全族 `V`-可用信息同样 `1 ≠ 0`（仅对照）。 -/
theorem v8_2_4_vInfo_noncommutative :
    vInfo (graphJoint chainF1) ≠ vInfo (graphJoint chainF2) := by
  rw [v8_2_4_chain1_vInfo, v8_2_4_chain2_vInfo]
  norm_num

/-! ## 10. V8.2④ 的**线性族**版本（plan 口径：线性 `V`-可用信息）

§9 的全族版（`vCondEntropy`/`vInfo`，族 = 所有只读输出的软预测器）在数学上等价于
「`V`-条件熵 = `H(Y|Z)`」，于是 `V`-信息退化为香农互信息——它只作**辅助对照**，
不是 plan 要求的「线性 `V`-可用信息」。本节补上真正的**线性族**版本（与 Track5 的
`Vraw`/`Vlift` 同款技术）：

* 预测器：`qLin w₁ w₂ w₃ b (z) (y)` = `σ(w·bit(z) + b)`（`y = true`）或 `1 - σ(·)`，
  其中 `bit z = (bit z₁, bit z₂, bit z₃)` 是三位布尔输出的 0/1 编码，`σ` 是 logistic sigmoid。
* 线性族 `Vlin := {qLin w₁ w₂ w₃ b | w₁ w₂ w₃ b : ℝ}`。
* 链 1（输出第三位 = `Y`）：取 `(0, 0, W, -W/2)`，`W → +∞` 时交叉熵 `→ 0`，
  故 `V`-条件熵 `= 0`、`V`-可用信息 `= H(Y) = 1` bit。
* 链 2（输出恒 `(false,false,false)`）：常值输入上线性得分恒为 `b`，预测器是常数
  `σ(b)`；由 AM-GM `σ(b)(1-σ(b)) ≤ 1/4` 得交叉熵 `≥ 1`，且 `b = 0` 取到 `1`，
  故 `V`-条件熵 `= 1`、`V`-可用信息 `= 0` bit。 -/

/-- 布尔位的实数编码。 -/
def bitR (b : Bool) : ℝ := if b then 1 else 0

theorem bitR_false : bitR false = 0 := rfl

theorem bitR_true : bitR true = 1 := rfl

/-- 标准 logistic sigmoid `σ(u) = 1/(1+e^{-u})`。 -/
noncomputable def sigR (u : ℝ) : ℝ := 1 / (1 + Real.exp (-u))

theorem sigR_pos (u : ℝ) : 0 < sigR u := by
  unfold sigR
  positivity

theorem sigR_lt_one (u : ℝ) : sigR u < 1 := by
  unfold sigR
  rw [div_lt_one (by positivity)]
  have := Real.exp_pos (-u)
  linarith

theorem sigR_zero : sigR 0 = 1 / 2 := by
  unfold sigR
  rw [neg_zero, Real.exp_zero]
  norm_num

theorem one_sub_sigR (u : ℝ) : 1 - sigR u = sigR (-u) := by
  unfold sigR
  rw [neg_neg, Real.exp_neg]
  have hE : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
  field_simp
  ring

/-- **线性预测器**：三位布尔输出的线性读数过 sigmoid，`y` 与非 `y` 互补。 -/
noncomputable def qLin (w1 w2 w3 b : ℝ) : Bool × Bool × Bool → Bool → ℝ :=
  fun z y =>
    if y then sigR (w1 * bitR z.1 + w2 * bitR z.2.1 + w3 * bitR z.2.2 + b)
    else 1 - sigR (w1 * bitR z.1 + w2 * bitR z.2.1 + w3 * bitR z.2.2 + b)

/-- **线性预测器族**（plan 口径的线性族）。 -/
noncomputable def Vlin : Set (Bool × Bool × Bool → Bool → ℝ) :=
  {q | ∃ w1 w2 w3 b : ℝ, q = qLin w1 w2 w3 b}

/-- 族相关的 `V`-条件熵（条件交叉熵在给定族上的下确界）。 -/
noncomputable def vCondEntropyOf (V : Set (Bool × Bool × Bool → Bool → ℝ))
    (J : (Bool × Bool) → Bool × Bool × Bool → ℝ) : ℝ :=
  sInf {c : ℝ | ∃ q ∈ V, c = condCE J q}

/-- 族相关的 `V`-可用信息。 -/
noncomputable def vInfoOf (V : Set (Bool × Bool × Bool → Bool → ℝ))
    (J : (Bool × Bool) → Bool × Bool × Bool → ℝ) : ℝ :=
  hY - vCondEntropyOf V J

/-! ### 链 1 的线性族计算 -/

theorem qLin_chainF1_false (w1 w2 w3 b : ℝ) :
    qLin w1 w2 w3 b (false, false, false) false = 1 - sigR b := by
  show (1 : ℝ) - sigR (w1 * bitR (false : Bool) + w2 * bitR false + w3 * bitR false + b)
      = 1 - sigR b
  rw [bitR_false]
  ring_nf

theorem qLin_chainF1_true (w1 w2 w3 b : ℝ) :
    qLin w1 w2 w3 b (false, false, true) true = sigR (w3 + b) := by
  show sigR (w1 * bitR (false : Bool) + w2 * bitR false + w3 * bitR true + b) = sigR (w3 + b)
  rw [bitR_false, bitR_true]
  ring_nf

theorem condCE_qLin_chainF1 (w1 w2 w3 b : ℝ) :
    condCE (graphJoint chainF1) (qLin w1 w2 w3 b)
      = -(1 / 2) * (Real.logb 2 (1 - sigR b) + Real.logb 2 (sigR (w3 + b))) := by
  rw [condCE_chainF1, qLin_chainF1_false, qLin_chainF1_true]

theorem condCE_qLin_chainF1_nonneg (w1 w2 w3 b : ℝ) :
    0 ≤ condCE (graphJoint chainF1) (qLin w1 w2 w3 b) := by
  rw [condCE_qLin_chainF1]
  have hA : Real.logb 2 (1 - sigR b) ≤ 0 := by
    have h1 : 0 < 1 - sigR b := by
      have := sigR_lt_one b; linarith
    have h2 : 1 - sigR b ≤ 1 := by
      have := sigR_pos b; linarith
    exact Real.logb_nonpos (by norm_num) h1.le h2
  have hB : Real.logb 2 (sigR (w3 + b)) ≤ 0 :=
    Real.logb_nonpos (by norm_num) (sigR_pos _).le (sigR_lt_one _).le
  nlinarith

/-- 对任意 `δ > 0`，存在 `u ≥ 0` 使 `e^{-u} < δ`。 -/
theorem exists_exp_neg_lt (δ : ℝ) (hδ : 0 < δ) :
    ∃ u : ℝ, 0 ≤ u ∧ Real.exp (-u) < δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  refine ⟨(n : ℝ), Nat.cast_nonneg n, ?_⟩
  have hexp : 1 / δ < Real.exp ((n : ℝ)) := by
    have h1 : 1 / δ < (n : ℝ) := hn
    have h2 : (n : ℝ) + 1 ≤ Real.exp (n : ℝ) := Real.add_one_le_exp (n : ℝ)
    linarith
  have hpos : 0 < Real.exp ((n : ℝ)) := Real.exp_pos _
  rw [Real.exp_neg]
  rw [show (Real.exp ((n : ℝ)))⁻¹ = 1 / Real.exp ((n : ℝ)) from (one_div _).symm]
  rw [div_lt_iff₀ hpos]
  have hmul : δ * (1 / δ) < δ * Real.exp ((n : ℝ)) := mul_lt_mul_of_pos_left hexp hδ
  have hone : δ * (1 / δ) = 1 := by field_simp
  linarith

/-- 链 1 的线性族：交叉熵可任意小（`W → +∞`）。 -/
theorem condCE_qLin_chainF1_lt (ε : ℝ) (hε : 0 < ε) :
    ∃ W : ℝ, 0 ≤ W ∧ condCE (graphJoint chainF1) (qLin 0 0 W (-(W / 2))) < ε := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨u, hu0, hu⟩ := exists_exp_neg_lt (ε * Real.log 2) (by positivity)
  refine ⟨2 * u, by linarith, ?_⟩
  rw [condCE_qLin_chainF1]
  have hb : -(2 * u / 2) = -u := by ring
  have hs : 2 * u + -u = u := by ring
  rw [hb, hs]
  rw [show (1 : ℝ) - sigR (-u) = sigR u from by rw [one_sub_sigR (-u), neg_neg]]
  have hval : -(1 / 2) * (Real.logb 2 (sigR u) + Real.logb 2 (sigR u))
      = -Real.logb 2 (sigR u) := by ring
  rw [hval]
  have hconv : -Real.logb 2 (sigR u) = Real.log (1 + Real.exp (-u)) / Real.log 2 := by
    unfold sigR
    rw [Real.logb, one_div, Real.log_inv]
    ring
  rw [hconv, div_lt_iff₀ hlog2]
  have hlog_le : Real.log (1 + Real.exp (-u)) ≤ Real.exp (-u) := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + Real.exp (-u))
    linarith
  nlinarith [hlog_le, hu]

theorem vCondEntropyOf_Vlin_chainF1 : vCondEntropyOf Vlin (graphJoint chainF1) = 0 := by
  set S : Set ℝ :=
    {c : ℝ | ∃ q ∈ Vlin, c = condCE (graphJoint chainF1) q}
  have hne : S.Nonempty := ⟨_, qLin 0 0 0 0, ⟨0, 0, 0, 0, rfl⟩, rfl⟩
  have hbdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro c ⟨q, ⟨w1, w2, w3, b, rfl⟩, rfl⟩
    exact condCE_qLin_chainF1_nonneg w1 w2 w3 b
  apply le_antisymm
  · show sInf S ≤ 0
    refine le_of_forall_pos_le_add ?_
    intro ε hε
    show sInf S ≤ 0 + ε
    obtain ⟨W, hW0, hW⟩ := condCE_qLin_chainF1_lt ε hε
    have hmem : qLin 0 0 W (-(W / 2)) ∈ Vlin := ⟨0, 0, W, -(W / 2), rfl⟩
    have hle : sInf S ≤ condCE (graphJoint chainF1) (qLin 0 0 W (-(W / 2))) :=
      csInf_le hbdd ⟨_, hmem, rfl⟩
    linarith
  · show 0 ≤ sInf S
    refine le_csInf hne ?_
    rintro c ⟨q, ⟨w1, w2, w3, b, rfl⟩, rfl⟩
    exact condCE_qLin_chainF1_nonneg w1 w2 w3 b

/-! ### 链 2 的线性族计算（输出恒常数） -/

theorem qLin_const_false (w1 w2 w3 b : ℝ) :
    qLin w1 w2 w3 b (false, false, false) false = 1 - sigR b := by
  show (1 : ℝ) - sigR (w1 * bitR (false : Bool) + w2 * bitR false + w3 * bitR false + b)
      = 1 - sigR b
  rw [bitR_false]
  ring_nf

theorem qLin_const_true (w1 w2 w3 b : ℝ) :
    qLin w1 w2 w3 b (false, false, false) true = sigR b := by
  show sigR (w1 * bitR (false : Bool) + w2 * bitR false + w3 * bitR false + b) = sigR b
  rw [bitR_false]
  ring_nf

theorem condCE_qLin_chainF2 (w1 w2 w3 b : ℝ) :
    condCE (graphJoint chainF2) (qLin w1 w2 w3 b)
      = -(1 / 2) * (Real.logb 2 (1 - sigR b) + Real.logb 2 (sigR b)) := by
  rw [condCE_chainF2, qLin_const_false, qLin_const_true]

/-- 链 2 的线性族：任何线性得分在常值输入上都是常数 `b`，AM-GM 给出下界 `1`。 -/
theorem one_le_condCE_qLin_chainF2 (w1 w2 w3 b : ℝ) :
    1 ≤ condCE (graphJoint chainF2) (qLin w1 w2 w3 b) := by
  rw [condCE_qLin_chainF2]
  have ha : 0 < sigR b := sigR_pos b
  have hb : 0 < 1 - sigR b := by
    have := sigR_lt_one b; linarith
  have hmul : sigR b * (1 - sigR b) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (sigR b - (1 - sigR b))]
  have hlog : Real.logb 2 (sigR b * (1 - sigR b)) ≤ Real.logb 2 (1 / 4 : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (mul_pos ha hb) hmul
  rw [Real.logb_mul (ne_of_gt ha) (ne_of_gt hb)] at hlog
  rw [show Real.logb 2 (1 / 4 : ℝ) = -2 from MathlibEnv.Track4a.logb_two_quarter] at hlog
  nlinarith

theorem condCE_qLin_chainF2_eq_one : condCE (graphJoint chainF2) (qLin 0 0 0 0) = 1 := by
  rw [condCE_qLin_chainF2, sigR_zero]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 from by norm_num, MathlibEnv.Track4a.logb_two_half]
  norm_num

theorem vCondEntropyOf_Vlin_chainF2 : vCondEntropyOf Vlin (graphJoint chainF2) = 1 := by
  set S : Set ℝ :=
    {c : ℝ | ∃ q ∈ Vlin, c = condCE (graphJoint chainF2) q}
  have hne : S.Nonempty := ⟨_, qLin 0 0 0 0, ⟨0, 0, 0, 0, rfl⟩, rfl⟩
  have hbdd : BddBelow S := by
    refine ⟨1, ?_⟩
    rintro c ⟨q, ⟨w1, w2, w3, b, rfl⟩, rfl⟩
    exact one_le_condCE_qLin_chainF2 w1 w2 w3 b
  apply le_antisymm
  · show sInf S ≤ 1
    have hle : sInf S ≤ condCE (graphJoint chainF2) (qLin 0 0 0 0) :=
      csInf_le hbdd ⟨_, ⟨0, 0, 0, 0, rfl⟩, rfl⟩
    linarith [condCE_qLin_chainF2_eq_one]
  · show 1 ≤ sInf S
    refine le_csInf hne ?_
    rintro c ⟨q, ⟨w1, w2, w3, b, rfl⟩, rfl⟩
    exact one_le_condCE_qLin_chainF2 w1 w2 w3 b

/-! ### 线性族 `V`-可用信息：`1` vs `0` -/

/-- **V8.2④-线性（链 1）**：先重排后截断，线性族 `V`-可用信息 `= 1` bit。 -/
theorem v8_2_4_chain1_vInfo_linear : vInfoOf Vlin (graphJoint chainF1) = 1 := by
  unfold vInfoOf
  rw [vCondEntropyOf_Vlin_chainF1, hY_eq_one]
  norm_num

/-- **V8.2④-线性（链 2）**：先截断后重排，线性族 `V`-可用信息 `= 0` bit。 -/
theorem v8_2_4_chain2_vInfo_linear : vInfoOf Vlin (graphJoint chainF2) = 0 := by
  unfold vInfoOf
  rw [vCondEntropyOf_Vlin_chainF2, hY_eq_one]
  norm_num

/-- **V8.2④-线性（非交换）**：线性 `V`-可用信息同样 `1 ≠ 0`（顺序不可逆）。 -/
theorem v8_2_4_vInfo_linear_noncommutative :
    vInfoOf Vlin (graphJoint chainF1) ≠ vInfoOf Vlin (graphJoint chainF2) := by
  rw [v8_2_4_chain1_vInfo_linear, v8_2_4_chain2_vInfo_linear]
  norm_num

end

end MathlibEnv.V3.Track8
