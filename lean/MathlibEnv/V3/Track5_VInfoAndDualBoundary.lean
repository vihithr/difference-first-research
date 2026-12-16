/-
# Track 5: `V`-available information, expected value of information (VOI), and the
`dual-boundary` information-boundary prototype (V5.1 -- V5.3)

定理编号 ↔ 定理名 ↔ 一句话数学内容

* V5.1 `v5_1_reader_monotone`      — 读出器单调性：`V₁ ⊆ V₂ ⇒ H_{V₂}(Y|X) ≤ H_{V₁}(Y|X)`
* V5.1 `v5_1_shannon_lower_bound`  — 香农下界：`H(Y|X) ≤ H_V(Y|X)`
* V5.1 `v5_1_exact_recovery`       — 真后验落在读出器族里时 `H_V(Y|X) = H(Y|X)`
        （非空实例：`v5_1_exact_recovery_nontrivial`，取「全族」`Vuniv` +
        满支撑 `P`；这也标出适用边界：只有满支撑 `P` 的真后验才处处严格正）
* V5.1 `v5_1_strict_anti_dpi`      — **反 DPI**（`V`-信息在确定性特征提升下可增）：
        已证 `Vraw.preds ⊆ Vlift.preds`（`v5_1_vraw_preds_subset_vlift`，因
        `zphi w₁ w₂ 0 b = zraw w₁ w₂ b`）、`vInfo Vraw jointX = 0`、
        `vInfo Vlift jointX = 1`，同时 `mutualInfo jointX = mutualInfo jointPhi = 1`
        （`Φ = phiFeature` 单射，Shannon 互信息在同一提升下不变）。准确机制：
        **`V`-信息不是联合分布的泛函**（Shannon 互信息是），它依赖「可负担的读出器族」；
        特征提升 = 在同一协变量空间上扩大读出器族 ⇒ 由读出器单调性
        （`v5_1_reader_monotone`）直接给出 `0 → 1`（"计算/特征工程创造可用信息"），
        而 Shannon 侧不变 —— 这正是与 DPI 直觉相反之处。完整打包版：
        `v5_1_anti_dpi_under_feature_map`
* V5.2 `v5_2_voi_nonneg`           — Blackwell / VOI 非负性：`0 ≤ voi U P`
        （`IsJointPMF P` 按任务书保留；证明其实不依赖归一性）
* V5.2 `v5_2_positive_info_zero_value` — `mutualInfo jointX = 1 ∧ voi U0 jointX = 0`
* V5.3 `v5_3_H3_contract_invariance` — 契约封装在任意迭代步数下不变
* V5.3 `v5_3_H4_escape_iff`        — 逃逸可由契约读数重构 ⇔ 不存在 `obs` 相同而 `esc` 不同的状态对
* V5.3 `v5_3_S5_gap_nonempty`      — 三模块偶校验切成两两窗口后，逐窗局部重构缺口非空

主要复用（只 import，不重证）：
* `MathlibEnv.Track4a_Expressivity`：`jointX`, `sigmoid`, `zraw`, `zphi`, `lossOf`,
  `lossRaw`, `lossPhi`, `lossRaw_ge_one`, `lossPhi_lt_of_pos`, `margX_jointX`,
  `margY_jointX`, `entropy_margY_jointX`, `lossOf_eq`；
* `MathlibEnv.Track5b_BellMoore`：`LocReconSet`, `loc_moore_extensive`；
* `MathlibEnv.Common`：`IsPMF`, `IsJointPMF`, `entropy`, `crossEntropy`, `condEntropy`,
  `margX`, `margY`, `entropy_le_crossEntropy`；
* `MathlibEnv.EntropyAlgebra`：`condEntropy_eq_sum_mul_entropy`。

## 口径披露（与 plan 的差异）

1. **`PredictorFamily` 的字段**：plan（试验场 5）只强制 `preds`（预测子集合）与
   `nonempty`（族非空）两个字段。本文件的结构体在它们之外**额外带三个字段**：
   `nonneg`（逐点非负）、`row_sum`（逐行归一）、`pos`（逐点严格正）。
   其中 **`pos` 是第 5 个字段、属实质性加强**（plan 未要求），不可省：
   只要求「非负 + 行和 1」时 V5.1② 的香农下界为假 —— 由于 `Real.logb 2 0 = 0`，
   把某个真实支撑点预测成 0 的预测子可以把交叉熵压到条件熵以下。
   真反例：`P ≡ 1/8`（`Bool × Bool × Bool` 均匀联合分布，共 8 个等概率原子）、
   `q` 取 `q x y = if y then 1 else 0`（与 `x` 无关）—— 该 `q` 满足逐点非负与逐行和为 1，
   但 `condCrossEntropy P q = 0 < 1 = condEntropy P`。
2. **V5.1② 精确恢复的适用边界**：因有 `pos`，真后验 `posterior P` 只在 `P` 满支撑时
   处处严格正，故 `v5_1_exact_recovery` 的前提 `posterior P ∈ V.preds` 仅在满支撑 `P`
   上可满足。非空实例由 `v5_1_exact_recovery_nontrivial`（「全族」`Vuniv` + 满支撑 `P`）
   与具体例 `v5_1_exact_recovery_bool_example`（`ι = Unit`、`κ = Bool`、`P ≡ 1/2`）给出。
3. **未来若做无 `pos` 版本**：正确口径是把严格正性换成「支撑包含」
   `0 < P x y → 0 < q x y`（即 `q` 在 `P` 的支撑上严格正）；逐预测子 Gibbs 不等式
   在该口径下仍成立，但本文件未形式化该版本。
4. **V5.3③ 偶校验定义**：plan 只说「三模块偶校验」，未给公式；任务简报里的示例公式
   `(x 0 == x 1) = (x 1 == x 2)` **不是**三位偶校验（真值表反例：`TTT` 使该式为真但
   异或为 1；`010` 异或为 0 却使该式为假），故此处按 XOR 口径定义
   `W3 := {x | (x 0 != x 1) = x 2}`（即 `x₀ ⊕ x₁ ⊕ x₂ = false`）。
-/
import Mathlib
import MathlibEnv.Common
import MathlibEnv.EntropyAlgebra
import MathlibEnv.Track4a_Expressivity
import MathlibEnv.Track5b_BellMoore

open Finset
open scoped BigOperators
open Classical
open MathlibEnv.Track4a

namespace MathlibEnv.V3.Track5

noncomputable section

/-! ## 0. 定义：预测子族与 `V`-可用条件熵 -/

/-- 一个（严格正的）条件预测子族：`preds` 是若干候选「预测器」`q : ι → κ → ℝ` 的集合，
每个 `q` 的每一行都是 `κ` 上的满支撑概率分布。`pos` 是严格正性字段，见文件头口径说明。 -/
structure PredictorFamily (ι κ : Type*) [Fintype ι] [Fintype κ] where
  /-- 候选预测器的集合。 -/
  preds : Set (ι → κ → ℝ)
  /-- 族非空。 -/
  nonempty : preds.Nonempty
  /-- 每个预测子逐点非负。 -/
  nonneg : ∀ q ∈ preds, ∀ x y, 0 ≤ q x y
  /-- 每个预测子逐行归一。 -/
  row_sum : ∀ q ∈ preds, ∀ x, ∑ y, q x y = 1
  /-- 每个预测子逐点严格为正（满支撑）。 -/
  pos : ∀ q ∈ preds, ∀ x y, 0 < q x y

/-- 条件交叉熵 `H(P ; q | X) = -∑_x ∑_y P x y · log₂ (q x y)`（bit）。 -/
noncomputable def condCrossEntropy {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : ι → κ → ℝ) (q : ι → κ → ℝ) : ℝ :=
  -∑ x, ∑ y, P x y * Real.logb 2 (q x y)

/-- `V`-可用条件熵：对族内所有预测子的条件交叉熵取下确界。 -/
noncomputable def vCondEntropy {ι κ : Type*} [Fintype ι] [Fintype κ]
    (V : PredictorFamily ι κ) (P : ι → κ → ℝ) : ℝ :=
  sInf {c : ℝ | ∃ q ∈ V.preds, c = condCrossEntropy P q}

/-- `V`-可用信息：`I_V(X → Y) = H(Y) - H_V(Y|X)`。 -/
noncomputable def vInfo {ι κ : Type*} [Fintype ι] [Fintype κ]
    (V : PredictorFamily ι κ) (P : ι → κ → ℝ) : ℝ :=
  entropy (margY P) - vCondEntropy V P

/-- 真后验 `post P (x) (y) = P x y / ∑_y' P x y'`。 -/
noncomputable def posterior {ι κ : Type*} [Fintype κ]
    (P : ι → κ → ℝ) : ι → κ → ℝ :=
  fun x y => P x y / ∑ y', P x y'

/-! ## 1. 逐行交叉熵分解与逐预测子 Gibbs 下界 -/

/-- 交叉熵非负：`P` 逐点非负、`q` 逐行是概率分布时，`-∑ P log₂ q ≥ 0`。 -/
theorem condCrossEntropy_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : ι → κ → ℝ} {q : ι → κ → ℝ}
    (hP : ∀ x y, 0 ≤ P x y) (hq0 : ∀ x y, 0 ≤ q x y)
    (hqsum : ∀ x, ∑ y, q x y = 1) : 0 ≤ condCrossEntropy P q := by
  unfold condCrossEntropy
  rw [neg_nonneg]
  refine Finset.sum_nonpos fun x _ => Finset.sum_nonpos fun y _ => ?_
  have hle1 : q x y ≤ 1 := by
    rw [← hqsum x]
    exact Finset.single_le_sum (f := fun y' => q x y') (fun y' _ => hq0 x y')
      (Finset.mem_univ y)
  have hlog : Real.logb 2 (q x y) ≤ 0 := Real.logb_nonpos (by norm_num) (hq0 x y) hle1
  exact mul_nonpos_of_nonneg_of_nonpos (hP x y) hlog

/-- 条件交叉熵按行分解成「行质量 × 行交叉熵」。 -/
theorem condCrossEntropy_eq_sum_mul_crossEntropy {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : ι → κ → ℝ} (hP : IsJointPMF P) (q : ι → κ → ℝ) :
    condCrossEntropy P q =
      ∑ x, (∑ y, P x y) * crossEntropy (fun y => P x y / (∑ y, P x y)) (q x) := by
  unfold condCrossEntropy
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : (∑ y, P x y) = 0
  · have hz : ∀ y, P x y = 0 := by
      intro y
      exact (Finset.sum_eq_zero_iff_of_nonneg (f := fun y' => P x y')
        (fun y' _ => hP.nonneg x y')).mp hx y (Finset.mem_univ y)
    simp [hz]
  · have hxpos : 0 < ∑ y, P x y :=
      lt_of_le_of_ne (Finset.sum_nonneg fun y _ => hP.nonneg x y) (Ne.symm hx)
    have hstep : (∑ y, P x y * Real.logb 2 (q x y)) =
        (∑ y, P x y) * (∑ y, (P x y / (∑ y, P x y)) * Real.logb 2 (q x y)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      field_simp
    unfold crossEntropy
    rw [hstep, mul_neg]

/-- **逐预测子 Gibbs 下界**：若 `q` 的每一行是满支撑概率分布，则
`H(Y|X) ≤ H(P ; q | X)`。 -/
theorem condEntropy_le_condCrossEntropy {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : ι → κ → ℝ} (hP : IsJointPMF P) {q : ι → κ → ℝ}
    (hq0 : ∀ x y, 0 ≤ q x y) (hqpos : ∀ x y, 0 < q x y)
    (hqsum : ∀ x, ∑ y, q x y = 1) : condEntropy P ≤ condCrossEntropy P q := by
  rw [MathlibEnv.Entropy.condEntropy_eq_sum_mul_entropy hP,
    condCrossEntropy_eq_sum_mul_crossEntropy hP q]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : (∑ y, P x y) = 0
  · simp [hx]
  · have hxpos : 0 < ∑ y, P x y :=
      lt_of_le_of_ne (Finset.sum_nonneg fun y _ => hP.nonneg x y) (Ne.symm hx)
    have hrow : IsPMF (fun y => P x y / (∑ y, P x y)) :=
      ⟨fun y => div_nonneg (hP.nonneg x y) hxpos.le, by
        rw [← Finset.sum_div]
        exact div_self hxpos.ne'⟩
    have hq : IsPMF (q x) := ⟨fun y => hq0 x y, hqsum x⟩
    have hpos : ∀ y, (fun y => P x y / (∑ y, P x y)) y ≠ 0 → 0 < q x y :=
      fun y _ => hqpos x y
    exact mul_le_mul_of_nonneg_left (entropy_le_crossEntropy _ _ hrow hq hpos) hxpos.le

/-- 真后验的条件交叉熵恰好等于条件熵（定义级恒等式）。 -/
theorem condCrossEntropy_posterior {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : ι → κ → ℝ) : condCrossEntropy P (posterior P) = condEntropy P := by
  unfold condCrossEntropy condEntropy posterior
  rfl

/-! ## 2. V5.1① 读出器单调性 -/

/-- **V5.1①（读出器单调性）**：读出器族越大，`V`-可用条件熵越小。 -/
theorem v5_1_reader_monotone {ι κ : Type*} [Fintype ι] [Fintype κ]
    {V₁ V₂ : PredictorFamily ι κ} (hsub : V₁.preds ⊆ V₂.preds)
    {P : ι → κ → ℝ} (hP : IsJointPMF P) :
    vCondEntropy V₂ P ≤ vCondEntropy V₁ P := by
  have hsub' : {c : ℝ | ∃ q ∈ V₁.preds, c = condCrossEntropy P q} ⊆
      {c : ℝ | ∃ q ∈ V₂.preds, c = condCrossEntropy P q} := by
    rintro c ⟨q, hq, rfl⟩
    exact ⟨q, hsub hq, rfl⟩
  have hne : ({c : ℝ | ∃ q ∈ V₁.preds, c = condCrossEntropy P q}).Nonempty := by
    obtain ⟨q, hq⟩ := V₁.nonempty
    exact ⟨condCrossEntropy P q, q, hq, rfl⟩
  have hbdd : BddBelow {c : ℝ | ∃ q ∈ V₂.preds, c = condCrossEntropy P q} := by
    refine ⟨condEntropy P, ?_⟩
    rintro c ⟨q, hq, rfl⟩
    exact condEntropy_le_condCrossEntropy hP (V₂.nonneg q hq) (V₂.pos q hq) (V₂.row_sum q hq)
  exact csInf_le_csInf hbdd hne hsub'

/-! ## 3. V5.1② 香农下界与精确恢复 -/

/-- **V5.1②（香农下界）**：`V`-可用条件熵不会低于真实条件熵。 -/
theorem v5_1_shannon_lower_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (V : PredictorFamily ι κ) {P : ι → κ → ℝ} (hP : IsJointPMF P) :
    condEntropy P ≤ vCondEntropy V P := by
  refine le_csInf ?hne ?hall
  · obtain ⟨q, hq⟩ := V.nonempty
    exact ⟨condCrossEntropy P q, q, hq, rfl⟩
  · rintro c ⟨q, hq, rfl⟩
    exact condEntropy_le_condCrossEntropy hP (V.nonneg q hq) (V.pos q hq) (V.row_sum q hq)

/-- **V5.1②（精确恢复）**：若真后验本身是族内某个预测子，则下确界恰好取到，
`V`-可用条件熵等于真实条件熵。 -/
theorem v5_1_exact_recovery {ι κ : Type*} [Fintype ι] [Fintype κ]
    (V : PredictorFamily ι κ) {P : ι → κ → ℝ} (hP : IsJointPMF P)
    (hpost : posterior P ∈ V.preds) :
    vCondEntropy V P = condEntropy P := by
  refine le_antisymm ?_ (v5_1_shannon_lower_bound V hP)
  have hmem : condEntropy P ∈ {c : ℝ | ∃ q ∈ V.preds, c = condCrossEntropy P q} :=
    ⟨posterior P, hpost, (condCrossEntropy_posterior P).symm⟩
  have hbdd : BddBelow {c : ℝ | ∃ q ∈ V.preds, c = condCrossEntropy P q} := by
    refine ⟨condEntropy P, ?_⟩
    rintro c ⟨q, hq, rfl⟩
    exact condEntropy_le_condCrossEntropy hP (V.nonneg q hq) (V.pos q hq) (V.row_sum q hq)
  exact csInf_le hbdd hmem

/-- 「全族」：所有逐行满支撑概率分布构成的 `PredictorFamily`（`κ` 非空时非空）。
用来给精确恢复定理提供**非平凡的满足实例**（满支撑联合分布的真后验落在其中）。 -/
noncomputable def Vuniv {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] :
    PredictorFamily ι κ where
  preds := {q | (∀ x, ∑ y, q x y = 1) ∧ ∀ x y, 0 < q x y}
  nonempty := by
    refine ⟨fun _ _ => ((Fintype.card κ : ℝ))⁻¹, ?_, ?_⟩
    · intro x
      have hc : (Fintype.card κ : ℝ) ≠ 0 := by
        have hpos : 0 < Fintype.card κ := Fintype.card_pos
        exact_mod_cast ne_of_gt hpos
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ hc
    · intro x y
      apply inv_pos.mpr
      exact_mod_cast Fintype.card_pos
  nonneg := by
    rintro q ⟨-, hq⟩ x y
    exact (hq x y).le
  row_sum := by
    rintro q ⟨hq, -⟩ x
    exact hq x
  pos := by
    rintro q ⟨-, hq⟩ x y
    exact hq x y

/-- 满支撑联合分布的真后验逐点严格为正。 -/
theorem posterior_pos {ι κ : Type*} [Fintype κ] [Nonempty κ]
    {P : ι → κ → ℝ} (hPfull : ∀ x y, 0 < P x y) (x : ι) (y : κ) :
    0 < posterior P x y := by
  unfold posterior
  have hsum : 0 < ∑ y', P x y' :=
    Finset.sum_pos (fun y' _ => hPfull x y') Finset.univ_nonempty
  exact div_pos (hPfull x y) hsum

/-- 满支撑联合分布的真后验逐行归一。 -/
theorem posterior_row_sum {ι κ : Type*} [Fintype κ] [Nonempty κ]
    {P : ι → κ → ℝ} (hPfull : ∀ x y, 0 < P x y) (x : ι) :
    ∑ y, posterior P x y = 1 := by
  unfold posterior
  have hsum : (∑ y', P x y') ≠ 0 :=
    (Finset.sum_pos (fun y' _ => hPfull x y') Finset.univ_nonempty).ne'
  rw [← Finset.sum_div]
  exact div_self hsum

/-- 满支撑联合分布的真后验属于「全族」`Vuniv`。 -/
theorem posterior_mem_Vuniv {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    {P : ι → κ → ℝ} (hPfull : ∀ x y, 0 < P x y) :
    posterior P ∈ (Vuniv : PredictorFamily ι κ).preds :=
  ⟨fun x => posterior_row_sum hPfull x, fun x y => posterior_pos hPfull x y⟩

/-- **V5.1②（精确恢复的非平凡实例）**：对满支撑联合分布 `P`，其真后验落在「全族」
`Vuniv` 中，于是 `H_{Vuniv}(Y|X) = H(Y|X)`。这条定理给出 `v5_1_exact_recovery`
前提 `posterior P ∈ V.preds` 的**非空实例**；同时也说明适用边界：只有 `P` 满支撑时
真后验才处处严格正（否则后验带零点，进不了严格正的预测子族）。 -/
theorem v5_1_exact_recovery_nontrivial {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    {P : ι → κ → ℝ} (hP : IsJointPMF P) (hPfull : ∀ x y, 0 < P x y) :
    vCondEntropy (Vuniv : PredictorFamily ι κ) P = condEntropy P :=
  v5_1_exact_recovery Vuniv hP (posterior_mem_Vuniv hPfull)

/-- **V5.1②（精确恢复的具体非空实例）**：`ι = Unit`、`κ = Bool`、`P` 为均匀分布
`P x y = 1/2`（满支撑）时，`Vuniv`-可用条件熵等于真实条件熵。
这条具体实例证明 `v5_1_exact_recovery` 的前提确实可满足（非空真）。 -/
theorem v5_1_exact_recovery_bool_example :
    vCondEntropy (Vuniv : PredictorFamily Unit Bool)
        (fun (_ : Unit) (_ : Bool) => (1 / 2 : ℝ)) =
      condEntropy (fun (_ : Unit) (_ : Bool) => (1 / 2 : ℝ)) := by
  refine v5_1_exact_recovery_nontrivial ?_ ?_
  · refine ⟨fun _ _ => by norm_num, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_unit, Fintype.card_bool]
    norm_num
  · intro x y
    norm_num

/-! ## 4. V5.1③ 严格反 DPI：XOR 上的线性族 vs 升维族（复用 Track4a） -/

/-- 由实数打分 `z` 生成的二分类条件预测子：
`q z x true = σ(z x)`，`q z x false = 1 - σ(z x)`。 -/
noncomputable def qOf (z : Bool × Bool → ℝ) : Bool × Bool → Bool → ℝ :=
  fun x y => if y then MathlibEnv.Track4a.sigmoid (z x)
    else 1 - MathlibEnv.Track4a.sigmoid (z x)

/-- `sigmoid` 严格为正。 -/
theorem sigmoid_pos (z : ℝ) : 0 < MathlibEnv.Track4a.sigmoid z := by
  unfold MathlibEnv.Track4a.sigmoid
  positivity

/-- `sigmoid` 严格小于 1。 -/
theorem sigmoid_lt_one (z : ℝ) : MathlibEnv.Track4a.sigmoid z < 1 := by
  unfold MathlibEnv.Track4a.sigmoid
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (-z)]

/-- `qOf z` 在 `y = true` 处的取值。 -/
theorem qOf_apply_true (z : Bool × Bool → ℝ) (x : Bool × Bool) :
    qOf z x true = MathlibEnv.Track4a.sigmoid (z x) := rfl

/-- `qOf z` 在 `y = false` 处的取值。 -/
theorem qOf_apply_false (z : Bool × Bool → ℝ) (x : Bool × Bool) :
    qOf z x false = 1 - MathlibEnv.Track4a.sigmoid (z x) := rfl

/-- `qOf z` 逐点严格为正。 -/
theorem qOf_pos (z : Bool × Bool → ℝ) (x : Bool × Bool) (y : Bool) : 0 < qOf z x y := by
  unfold qOf
  split_ifs with h
  · exact sigmoid_pos (z x)
  · linarith [sigmoid_lt_one (z x)]

/-- `qOf z` 逐点非负。 -/
theorem qOf_nonneg (z : Bool × Bool → ℝ) (x : Bool × Bool) (y : Bool) : 0 ≤ qOf z x y :=
  (qOf_pos z x y).le

/-- `qOf z` 逐行归一。 -/
theorem qOf_row_sum (z : Bool × Bool → ℝ) (x : Bool × Bool) : ∑ y, qOf z x y = 1 := by
  rw [Fintype.sum_bool, qOf_apply_true, qOf_apply_false]
  ring

/-- **桥引理**：`qOf z` 对 XOR 联合分布的条件交叉熵就是 Track4a 的交叉熵损失。 -/
theorem condCrossEntropy_jointX_qOf (z : Bool × Bool → ℝ) :
    condCrossEntropy jointX (qOf z) = lossOf z := by
  have hinner : ∀ x : Bool × Bool,
      (∑ y, jointX x y * Real.logb 2 (qOf z x y)) =
        (1 / 4 : ℝ) *
          Real.logb 2 (if xorY x then MathlibEnv.Track4a.sigmoid (z x)
            else 1 - MathlibEnv.Track4a.sigmoid (z x)) := by
    intro x
    refine (Fintype.sum_eq_single (xorY x) ?_).trans ?_
    · intro y hy
      have hne : ¬ (xorY x = y) := fun h => hy h.symm
      have hj : jointX x y = 0 := by
        unfold jointX
        rw [ite_eq_right hne]
      rw [hj, zero_mul]
    · have hj : jointX x (xorY x) = (1 / 4 : ℝ) := by
        unfold jointX
        rw [ite_eq_left rfl]
      rw [hj]
      rfl
  unfold condCrossEntropy lossOf MathlibEnv.expect
  rw [Finset.sum_congr rfl (fun x _ => hinner x)]

/-- `G 0 = log 2`（Track4a 的自然对数辅助函数在 0 处的值）。 -/
theorem G_zero : MathlibEnv.Track4a.G 0 = Real.log 2 := by
  unfold MathlibEnv.Track4a.G
  rw [Real.exp_zero]
  norm_num

/-- Track4a 的原始线性模型在 `(0,0,0)` 处的交叉熵恰为 `1`（即 `H(Y)`）。 -/
theorem lossRaw_zero : lossRaw 0 0 0 = 1 := by
  unfold lossRaw
  rw [lossOf_eq, zraw_ff, zraw_ft, zraw_tf, zraw_tt]
  simp only [zero_add, neg_zero]
  rw [G_zero]
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp
  ring

/-- 原始线性打分族：`preds = {qOf (zraw w₁ w₂ b)}`。
**注意**：`Vraw` 与 `Vlift` 都实例化在**同一个协变量空间** `Bool × Bool` 上；
`Vlift` 的预测子只是先把 `x` 经确定性特征映射 `Φ x = (x₁, x₂, x₁·x₂)`
（`Track4a.phiFeature`，单射）算一遍再打分。
关键事实：`Vraw.preds ⊆ Vlift.preds`（见 `v5_1_vraw_preds_subset_vlift`，因为
`zphi w₁ w₂ 0 b = zraw w₁ w₂ b`），所以两条族 `V`-信息之差可直接由读出器单调性
`v5_1_reader_monotone` 解释：特征提升 = 在同一协变量空间上**扩大读出器族**。 -/
noncomputable def Vraw : PredictorFamily (Bool × Bool) Bool where
  preds := {q | ∃ w1 w2 b : ℝ, q = qOf (zraw w1 w2 b)}
  nonempty := ⟨qOf (zraw 0 0 0), 0, 0, 0, rfl⟩
  nonneg := by
    intro q hq x y
    obtain ⟨w1, w2, b, rfl⟩ := hq
    exact qOf_nonneg _ x y
  row_sum := by
    intro q hq x
    obtain ⟨w1, w2, b, rfl⟩ := hq
    exact qOf_row_sum _ x
  pos := by
    intro q hq x y
    obtain ⟨w1, w2, b, rfl⟩ := hq
    exact qOf_pos _ x y

/-- 升维线性打分族：`preds = {qOf (zphi w₁ w₂ w₃ b)}`（打分前先确定性计算 `Φ(x)`）。 -/
noncomputable def Vlift : PredictorFamily (Bool × Bool) Bool where
  preds := {q | ∃ w1 w2 w3 b : ℝ, q = qOf (zphi w1 w2 w3 b)}
  nonempty := ⟨qOf (zphi 0 0 0 0), 0, 0, 0, 0, rfl⟩
  nonneg := by
    intro q hq x y
    obtain ⟨w1, w2, w3, b, rfl⟩ := hq
    exact qOf_nonneg _ x y
  row_sum := by
    intro q hq x
    obtain ⟨w1, w2, w3, b, rfl⟩ := hq
    exact qOf_row_sum _ x
  pos := by
    intro q hq x y
    obtain ⟨w1, w2, w3, b, rfl⟩ := hq
    exact qOf_pos _ x y

/-- **V5.1③（读出器族包含）**：`Vraw.preds ⊆ Vlift.preds` —— `w₃ = 0` 时
`zphi w₁ w₂ 0 b = zraw w₁ w₂ b`，故升维族包含全部原始线性族。因此 `V`-信息的
`0 → 1` 增量恰是读出器族扩大（特征工程）所致，可由 `v5_1_reader_monotone` 直接解释。 -/
theorem v5_1_vraw_preds_subset_vlift : Vraw.preds ⊆ Vlift.preds := by
  rintro q ⟨w1, w2, b, rfl⟩
  refine ⟨w1, w2, 0, b, ?_⟩
  congr 1
  funext x
  simp [zraw, zphi]

/-- XOR 联合分布逐点非负。 -/
theorem jointX_nonneg : ∀ x y, 0 ≤ jointX x y := by
  intro x y
  simp only [jointX]
  split_ifs <;> norm_num

/-- **V5.1③（原始线性族）**：`H_{Vraw}(Y|X) = 1`。 -/
theorem vCondEntropy_Vraw_jointX : vCondEntropy Vraw jointX = 1 := by
  have hne : ({c : ℝ | ∃ q ∈ Vraw.preds, c = condCrossEntropy jointX q}).Nonempty := by
    obtain ⟨q, hq⟩ := Vraw.nonempty
    exact ⟨condCrossEntropy jointX q, q, hq, rfl⟩
  have hbdd : BddBelow {c : ℝ | ∃ q ∈ Vraw.preds, c = condCrossEntropy jointX q} := by
    refine ⟨1, ?_⟩
    rintro c ⟨q, hq, rfl⟩
    obtain ⟨w1, w2, b, rfl⟩ := hq
    rw [condCrossEntropy_jointX_qOf]
    exact lossRaw_ge_one w1 w2 b
  refine le_antisymm ?_ ?_
  · refine csInf_le hbdd ?_
    refine ⟨qOf (zraw 0 0 0), ⟨0, 0, 0, rfl⟩, ?_⟩
    rw [condCrossEntropy_jointX_qOf]
    exact lossRaw_zero.symm
  · refine le_csInf hne ?_
    rintro c ⟨q, hq, rfl⟩
    obtain ⟨w1, w2, b, rfl⟩ := hq
    rw [condCrossEntropy_jointX_qOf]
    exact lossRaw_ge_one w1 w2 b

/-- **V5.1③（升维族下界）**：`0 ≤ H_{Vlift}(Y|X)`。 -/
theorem vCondEntropy_Vlift_jointX_ge_zero : 0 ≤ vCondEntropy Vlift jointX := by
  have hne : ({c : ℝ | ∃ q ∈ Vlift.preds, c = condCrossEntropy jointX q}).Nonempty := by
    obtain ⟨q, hq⟩ := Vlift.nonempty
    exact ⟨condCrossEntropy jointX q, q, hq, rfl⟩
  refine le_csInf hne ?_
  rintro c ⟨q, hq, rfl⟩
  obtain ⟨w1, w2, w3, b, rfl⟩ := hq
  exact condCrossEntropy_nonneg jointX_nonneg (fun x y => qOf_nonneg _ x y)
    (fun x => qOf_row_sum _ x)

/-- **V5.1③（升维族）**：`H_{Vlift}(Y|X) = 0`（ε-逼近 + 非负下界）。 -/
theorem vCondEntropy_Vlift_jointX : vCondEntropy Vlift jointX = 0 := by
  have hbdd : BddBelow {c : ℝ | ∃ q ∈ Vlift.preds, c = condCrossEntropy jointX q} := by
    refine ⟨0, ?_⟩
    rintro c ⟨q, hq, rfl⟩
    obtain ⟨w1, w2, w3, b, rfl⟩ := hq
    exact condCrossEntropy_nonneg jointX_nonneg (fun x y => qOf_nonneg _ x y)
      (fun x => qOf_row_sum _ x)
  refine le_antisymm ?_ (vCondEntropy_Vlift_jointX_ge_zero)
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  obtain ⟨w1, w2, w3, b, hlt⟩ := lossPhi_lt_of_pos ε hε
  have h1 : vCondEntropy Vlift jointX ≤ lossPhi w1 w2 w3 b := by
    have hmem : condCrossEntropy jointX (qOf (zphi w1 w2 w3 b)) ∈
        {c : ℝ | ∃ q ∈ Vlift.preds, c = condCrossEntropy jointX q} :=
      ⟨qOf (zphi w1 w2 w3 b), ⟨w1, w2, w3, b, rfl⟩, rfl⟩
    have h := csInf_le hbdd hmem
    rw [condCrossEntropy_jointX_qOf] at h
    exact h
  show vCondEntropy Vlift jointX ≤ 0 + ε
  rw [zero_add]
  exact le_of_lt (lt_of_le_of_lt h1 hlt)

/-- **V5.1③（原始线性族的信息）**：`I_{Vraw}(X → Y) = 0`。 -/
theorem v5_1_xor_raw_zero : vInfo Vraw jointX = 0 := by
  unfold vInfo
  rw [entropy_margY_jointX, vCondEntropy_Vraw_jointX]
  norm_num

/-- **V5.1③（升维族的信息）**：`I_{Vlift}(Φ(X) → Y) = 1`。 -/
theorem v5_1_xor_lift_one : vInfo Vlift jointX = 1 := by
  unfold vInfo
  rw [entropy_margY_jointX, vCondEntropy_Vlift_jointX]
  norm_num

/-- **V5.1③（严格反 DPI，数值形式）**：`I_{Vraw}(X → Y) < I_{Vlift}(Φ(X) → Y)`，
即 `0 < 1`。机制：`Vraw.preds ⊆ Vlift.preds`（`v5_1_vraw_preds_subset_vlift`），
特征提升在同一协变量空间上扩大了读出器族，故增量由读出器单调性直接解释；
完整陈述见 `v5_1_anti_dpi_under_feature_map`。 -/
theorem v5_1_strict_anti_dpi : vInfo Vraw jointX < vInfo Vlift jointX := by
  rw [v5_1_xor_raw_zero, v5_1_xor_lift_one]
  norm_num

/-- **V5.1③（完整陈述：`V`-信息不是联合分布的泛函）**：
`Φ = phiFeature`（`x ↦ (x₁, x₂, x₁·x₂)`）是 `X` 的确定性、单射特征映射，故在同一提升下
**Shannon 互信息不变**（`I(X;Y) = I(Φ(X);Y) = 1`，即 `mutualInfo_invariant`；
两侧边缘熵都 `= 1`）。但 `V`-可用信息从 `0` 变为 `1`：已证 `Vraw.preds ⊆ Vlift.preds`
（`v5_1_vraw_preds_subset_vlift`）且 `vInfo Vraw jointX = 0`、`vInfo Vlift jointX = 1`，
于是该增量恰由读出器单调性（`v5_1_reader_monotone`）解释 ——
**`V`-信息不是联合分布的泛函**（Shannon 互信息是），它依赖「可负担的读出器族」。
换言之：计算/特征工程在**同一协变量空间**上扩大读出器族，从而"创造"可用信息，
而 Shannon 互信息在同一注入提升下保持不变；这正是与 DPI 直觉相反之处
（Xu et al., ICLR 2020："in violation of the data processing inequality,
V-information can be created through computation"）。 -/
theorem v5_1_anti_dpi_under_feature_map :
    Function.Injective phiFeature ∧
      mutualInfo jointX = 1 ∧ mutualInfo jointPhi = 1 ∧
      mutualInfo jointPhi = mutualInfo jointX ∧
      entropy (margY jointX) = 1 ∧ entropy (margY jointPhi) = 1 ∧
      vInfo Vraw jointX = 0 ∧ vInfo Vlift jointX = 1 ∧
      vInfo Vraw jointX < vInfo Vlift jointX :=
  ⟨phiFeature_injective, mutualInfo_X_eq_one, mutualInfo_feature_eq_one,
   mutualInfo_invariant, entropy_margY_jointX, entropy_margY_jointPhi,
   v5_1_xor_raw_zero, v5_1_xor_lift_one, v5_1_strict_anti_dpi⟩

/-! ## 5. V5.2 期望信息价值 VOI -/

/-- 有限行动集上的最好效用（对有限集取 `max`）。 -/
noncomputable def bestUtil {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty f

/-- `max` 不小于任一取值。 -/
theorem le_bestUtil {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) (a : A) :
    f a ≤ bestUtil f :=
  Finset.le_sup' f (Finset.mem_univ a)

/-- `max` 在有限集上取到。 -/
theorem exists_bestUtil {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) :
    ∃ a, bestUtil f = f a := by
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  exact ⟨a, ha⟩

/-- 观察到 `x` 后行动 `a` 的效用：`∑_y P x y · U a y`。 -/
noncomputable def infoUtil {ι A : Type*}
    (U : A → Bool → ℝ) (P : ι → Bool → ℝ) (x : ι) (a : A) : ℝ :=
  ∑ y : Bool, P x y * U a y

/-- 不做观测时行动 `a` 的效用：`∑_y margY P y · U a y`。 -/
noncomputable def priorUtil {ι A : Type*} [Fintype ι] [Fintype A]
    (U : A → Bool → ℝ) (P : ι → Bool → ℝ) (a : A) : ℝ :=
  ∑ y : Bool, margY P y * U a y

/-- 期望信息价值：有信息期最优效用减无信息期最优效用。 -/
noncomputable def voi {ι A : Type*} [Fintype ι] [Fintype A] [Nonempty A]
    (U : A → Bool → ℝ) (P : ι → Bool → ℝ) : ℝ :=
  (∑ x, bestUtil (infoUtil U P x)) - bestUtil (priorUtil U P)

/-- **V5.2①（Blackwell / VOI 非负）**：信息不会降低最优期望效用。
注：非负性**不需要** `P` 的归一性 —— `IsJointPMF` 假设按任务书保留，但证明未用到它
（对任意实值 `P` 不等式成立），故该参数命名为 `_hP`。 -/
theorem v5_2_voi_nonneg {ι A : Type*} [Fintype ι] [Fintype A] [Nonempty A]
    (U : A → Bool → ℝ) {P : ι → Bool → ℝ} (_hP : IsJointPMF P) : 0 ≤ voi U P := by
  obtain ⟨a₀, ha₀⟩ := exists_bestUtil (priorUtil U P)
  have hsum : (∑ x, ∑ y : Bool, P x y * U a₀ y) = priorUtil U P a₀ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    show (∑ x, P x y * U a₀ y) = margY P y * U a₀ y
    unfold margY
    rw [Finset.sum_mul]
  have hle : priorUtil U P a₀ ≤ ∑ x, bestUtil (infoUtil U P x) := by
    rw [← hsum]
    exact Finset.sum_le_sum fun x _ => le_bestUtil (infoUtil U P x) a₀
  unfold voi
  rw [ha₀]
  change 0 ≤ (∑ x, bestUtil (infoUtil U P x)) - priorUtil U P a₀
  linarith

/-- 有支配行动的效用函数：行动 `false` 恒得 `1`，行动 `true` 恒得 `0`（与标签无关）。 -/
def U0 : Bool → Bool → ℝ := fun a _ => if a = false then 1 else 0

/-- 效用指示值的上界：`[a = false] ≤ 1`。 -/
theorem cval_le_one (a : Bool) : (if a = false then (1 : ℝ) else 0) ≤ 1 := by
  split_ifs with h <;> norm_num

/-- 观察到 `x` 后行动 `a` 的效用恰为 `(1/4) · [a = false]`。 -/
theorem v5_2_infoUtil_xor (x : Bool × Bool) (a : Bool) :
    infoUtil U0 jointX x a = (1 / 4 : ℝ) * (if a = false then (1 : ℝ) else 0) := by
  unfold infoUtil
  have hconst : ∀ y : Bool, U0 a y = (if a = false then (1 : ℝ) else 0) := fun y => rfl
  have hxor : (∑ y : Bool, jointX x y) = (1 / 4 : ℝ) := by
    have h := congrFun margX_jointX x
    simpa [margX] using h
  calc (∑ y : Bool, jointX x y * U0 a y)
      = ∑ y : Bool, jointX x y * (if a = false then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl (fun y _ => by rw [hconst y])
    _ = (∑ y : Bool, jointX x y) * (if a = false then (1 : ℝ) else 0) := by
        rw [Finset.sum_mul]
    _ = (1 / 4 : ℝ) * (if a = false then (1 : ℝ) else 0) := by rw [hxor]

/-- 在 `a = false` 处观察后效用取值 `1/4`。 -/
theorem v5_2_infoUtil_xor_false (x : Bool × Bool) : infoUtil U0 jointX x false = 1 / 4 := by
  rw [v5_2_infoUtil_xor x false]
  show (1 / 4 : ℝ) * 1 = 1 / 4
  ring

/-- 不做观测时行动 `a` 的效用恰为 `[a = false]`。 -/
theorem v5_2_priorUtil_xor (a : Bool) :
    priorUtil U0 jointX a = (if a = false then (1 : ℝ) else 0) := by
  unfold priorUtil
  have hconst : ∀ y : Bool, U0 a y = (if a = false then (1 : ℝ) else 0) := fun y => rfl
  have hm : ∀ y : Bool, margY jointX y = (1 / 2 : ℝ) := fun y => congrFun margY_jointX y
  calc (∑ y : Bool, margY jointX y * U0 a y)
      = ∑ y : Bool, (1 / 2 : ℝ) * (if a = false then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hm y, hconst y]
    _ = (if a = false then (1 : ℝ) else 0) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
        ring

/-- 在 `a = false` 处不做观测的效用取值 `1`。 -/
theorem v5_2_priorUtil_xor_false : priorUtil U0 jointX false = 1 := by
  rw [v5_2_priorUtil_xor false]
  show (1 : ℝ) = 1
  rfl

/-- **V5.2②（反例）**：互信息为 `1` 比特的数据在意愿行动支配下 VOI 为 `0`。 -/
theorem v5_2_counterexample_voi_zero : voi U0 jointX = 0 := by
  have hsup : ∀ x : Bool × Bool, bestUtil (infoUtil U0 jointX x) = 1 / 4 := by
    intro x
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty (infoUtil U0 jointX x) ?_
      intro a _
      rw [v5_2_infoUtil_xor x a]
      calc (1 / 4 : ℝ) * (if a = false then (1 : ℝ) else 0) ≤ (1 / 4) * 1 :=
            mul_le_mul_of_nonneg_left (cval_le_one a) (by norm_num)
        _ = 1 / 4 := by ring
    · have h := le_bestUtil (infoUtil U0 jointX x) false
      rw [v5_2_infoUtil_xor_false x] at h
      exact h
  have hsupY : bestUtil (priorUtil U0 jointX) = 1 := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty (priorUtil U0 jointX) ?_
      intro a _
      rw [v5_2_priorUtil_xor a]
      exact cval_le_one a
    · have h := le_bestUtil (priorUtil U0 jointX) false
      rw [v5_2_priorUtil_xor_false] at h
      exact h
  unfold voi
  rw [Finset.sum_congr rfl (fun x _ => hsup x), hsupY]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : Fintype.card (Bool × Bool) = 4 := by
    rw [Fintype.card_prod, Fintype.card_bool]
  rw [hc]
  norm_num

/-- **V5.2②（正比特 / 零价值分离）**：`mutualInfo jointX = 1` 与 `voi U0 jointX = 0` 并存。 -/
theorem v5_2_positive_info_zero_value :
    mutualInfo jointX = 1 ∧ voi U0 jointX = 0 :=
  ⟨mutualInfo_X_eq_one, v5_2_counterexample_voi_zero⟩

/-- **V5.2②（严格正信息、零 VOI）**：`0 < mutualInfo jointX` 且 `voi U0 jointX = 0`。 -/
theorem v5_2_strict_positive_info_zero_voi :
    0 < mutualInfo jointX ∧ voi U0 jointX = 0 := by
  refine ⟨?_, v5_2_counterexample_voi_zero⟩
  rw [mutualInfo_X_eq_one]
  norm_num

/-! ## 6. V5.3 `dual-boundary` T1.5 信息边界层原型 -/

/-- 有限契约系统：状态 `S`、契约读数 `obs : S → C`、逃逸通道 `esc : S → E`，
以及 H3 的封装条件（`obs` 是 `step` 的同余）。 -/
structure ContractSystem (S C E : Type*) [Fintype S] where
  /-- 内部一步动力学。 -/
  step : S → S
  /-- 契约读数（外部可见的观测坐标）。 -/
  obs : S → C
  /-- 逃逸通道（不被契约封装的自由度）。 -/
  esc : S → E
  /-- H3 封装：`obs` 相同的状态走一步后 `obs` 仍相同。 -/
  encap : ∀ s₁ s₂ : S, obs s₁ = obs s₂ → obs (step s₁) = obs (step s₂)

/-- **V5.3①（H3 契约封装不变性）**：`obs` 的相等在任意迭代步数下保持。 -/
theorem v5_3_H3_contract_invariance {S C E : Type*} [Fintype S]
    (sys : ContractSystem S C E) (n : ℕ) :
    ∀ s₁ s₂ : S, sys.obs s₁ = sys.obs s₂ →
      sys.obs (sys.step^[n] s₁) = sys.obs (sys.step^[n] s₂) := by
  induction n with
  | zero => intro s₁ s₂ h; simpa using h
  | succ n ih =>
      intro s₁ s₂ h
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact ih (sys.step s₁) (sys.step s₂) (sys.encap s₁ s₂ h)

/-- **V5.3②（`esc` 可由 `obs` 重构 ⇔ `esc` 是 `obs`-同余）**。 -/
theorem v5_3_H4_reconstruct_escape_iff {S C E : Type*} [Fintype S]
    (sys : ContractSystem S C E) [Nonempty E] :
    (∃ e : C → E, sys.esc = e ∘ sys.obs) ↔
      ∀ s₁ s₂ : S, sys.obs s₁ = sys.obs s₂ → sys.esc s₁ = sys.esc s₂ := by
  constructor
  · rintro ⟨e, he⟩ s₁ s₂ h
    rw [he]
    simp only [Function.comp_apply]
    rw [h]
  · intro h
    exact (Function.factorsThrough_iff (f := sys.obs) sys.esc).mp h

/-- **V5.3②（`esc` 的 `obs`-同余 ⇔ `esc` factors through `obs`）**。 -/
theorem v5_3_H4_factorsThrough_iff {S C E : Type*} [Fintype S]
    (sys : ContractSystem S C E) [Nonempty E] :
    Function.FactorsThrough sys.esc sys.obs ↔
      ∃ e : C → E, sys.esc = e ∘ sys.obs :=
  Function.factorsThrough_iff (f := sys.obs) sys.esc

/-- **V5.3②（H4 逃逸打破内部重构自由度的充要条件）**：
「`esc` 完全由 `obs` 决定」当且仅当不存在 `obs` 相同而 `esc` 不同的状态对。 -/
theorem v5_3_H4_escape_iff {S C E : Type*} [Fintype S]
    (sys : ContractSystem S C E) :
    (∀ s₁ s₂ : S, sys.obs s₁ = sys.obs s₂ → sys.esc s₁ = sys.esc s₂) ↔
      ¬ ∃ s₁ s₂ : S, sys.obs s₁ = sys.obs s₂ ∧ sys.esc s₁ ≠ sys.esc s₂ := by
  constructor
  · rintro h ⟨s₁, s₂, ho, he⟩
    exact he (h s₁ s₂ ho)
  · intro h s₁ s₂ ho
    by_contra he
    exact h ⟨s₁, s₂, ho, he⟩

/-- 三点全 `true` 的状态。 -/
def allTrue3 : Fin 3 → Bool := fun _ => true

/-- 三点偶校验码字集合（`x₀ ⊕ x₁ ⊕ x₂ = false`，写成 `(x 0 != x 1) = x 2`）。
注：任务简报里给的示例公式 `(x 0 == x 1) = (x 1 == x 2)` **不是**三位偶校验
（真值表反例：`TTT` 使该式为真但异或为 1；`010` 异或为 0 却使该式为假）；
此处按 plan「三模块偶校验」口径用 XOR 定义。 -/
def W3 : Set (Fin 3 → Bool) := {x | (x 0 != x 1) = x 2}

/-- 三个两两窗口。 -/
def J3 : Set (Finset (Fin 3)) := {{0, 1}, {0, 2}, {1, 2}}

/-- 仅在坐标 `i` 取 `false`、其余取 `true` 的码字（是偶校验码字）。 -/
def missing3 (i : Fin 3) : Fin 3 → Bool := fun j => if j = i then false else true

/-- 每个 `missing3 i` 都属于偶校验码集合 `W3`。 -/
theorem missing3_mem : ∀ i : Fin 3, missing3 i ∈ W3 := by
  intro i
  show (missing3 i 0 != missing3 i 1) = missing3 i 2
  fin_cases i <;> decide

/-- **V5.3③（每个两两窗口的具体见证点）**：全 `true` 状态在每个两两窗口上都与
`W3` 中某个码字一致（对应缺口见证码字分别是 `missing3 2`、`missing3 1`、`missing3 0`）。 -/
theorem v5_3_S5_window_witnesses :
    (∃ w ∈ W3, ∀ i ∈ ({0, 1} : Finset (Fin 3)), allTrue3 i = w i) ∧
    (∃ w ∈ W3, ∀ i ∈ ({0, 2} : Finset (Fin 3)), allTrue3 i = w i) ∧
    (∃ w ∈ W3, ∀ i ∈ ({1, 2} : Finset (Fin 3)), allTrue3 i = w i) := by
  refine ⟨⟨missing3 2, missing3_mem 2, ?_⟩, ⟨missing3 1, missing3_mem 1, ?_⟩,
    ⟨missing3 0, missing3_mem 0, ?_⟩⟩
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> rfl
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> rfl
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> rfl

/-- **V5.3③（全 `true` 状态在逐窗重构集中）**：`(true,true,true) ∈ LocReconSet W3 J3`。 -/
theorem v5_3_S5_loc_mem :
    allTrue3 ∈ Track5b.LocReconSet W3 J3 := by
  intro S hS
  simp only [J3, Set.mem_insert_iff, Set.mem_singleton_iff] at hS
  rcases hS with rfl | rfl | rfl
  · exact ⟨missing3 2, missing3_mem 2, fun i hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> rfl⟩
  · exact ⟨missing3 1, missing3_mem 1, fun i hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> rfl⟩
  · exact ⟨missing3 0, missing3_mem 0, fun i hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> rfl⟩

/-- **V5.3③（全 `true` 状态不在码集合中）**：`(true,true,true) ∉ W3`（它是奇校验码字）。 -/
theorem v5_3_S5_not_mem : allTrue3 ∉ W3 := by
  intro h
  simp [W3, allTrue3] at h

/-- 伪独立切分缺口：`Δ_split = LocReconSet W3 J3 \ W3`。 -/
def deltaSplit : Set (Fin 3 → Bool) := Track5b.LocReconSet W3 J3 \ W3

/-- **V5.3③（S5 伪独立切分缺口非空）**：显式见证 `(true,true,true)`。 -/
theorem v5_3_S5_gap_nonempty : deltaSplit.Nonempty :=
  ⟨allTrue3, v5_3_S5_loc_mem, v5_3_S5_not_mem⟩

end

end MathlibEnv.V3.Track5
