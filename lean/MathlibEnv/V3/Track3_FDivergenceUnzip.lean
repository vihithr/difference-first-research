/-
# Track 3：f-散度 Unzip —— 通用接口与可加性消融

本文件（`MathlibEnv.V3.Track3_FDivergenceUnzip`）在有限离散概率上建立 f-散度统一接口：

* 定义 `fDiv P Q f := ∑ i, Q i * f (P i / Q i)`（`IsPMF P`、`IsPMF Q`、`∀ i, 0 < Q i` 为前提）；
* **V3.1**：任意 `ConvexOn ℝ (Set.Ici 0) f` 且 `f 1 = 0` 的三条共有定理：
  ① 普适非负性（广义 Gibbs）；② 关于 `(P, Q)` 的联合凸性；③ 任意确定性粗粒化 `g`
  （`MathlibEnv.pushforward`）下的数据加工不等式（DPI）。
* **V3.2**：四个标尺生成元的凸性与归一化：`fKL t = t·ln t − (t−1)`、
  `fTV t = |t−1|/2`、`fChi t = (t−1)²`、`fHel t = (√t − 1)²`，并各实例化出
  「非负性 + DPI」共 8 条定理。
* **V3.3**：可加性公理消融：KL 在独立乘积下**精确可加（等号）**；χ² **严格超可加**
  （`D₁₂ = D₁ + D₂ + D₁D₂`，附非空数值真例 `9/16 > 1/2`）；TV **严格次可加**
  反例（`P=(3/4,1/4)`, `Q=(1/2,1/2)`，`5/16 < 1/2`）。

## 定理编号 ↔ 定理名 ↔ 一句话数学内容

| 编号 | 名字 | 内容 |
|---|---|---|
| V3.1① | `v3_1_nonneg` | `0 ≤ fDiv P Q f`（凸 + `f 1 = 0`） |
| V3.1② | `v3_1_joint_convex` | `fDiv P̄ Q̄ f ≤ t·fDiv P₁ Q₁ f + (1−t)·fDiv P₂ Q₂ f` |
| V3.1③ | `v3_1_dpi` | `fDiv (g_*P) (g_*Q) f ≤ fDiv P Q f` |
| V3.2 | `convexOn_fKL/fTV/fChi/fHel`、`fKL_one/...` | 四个生成元的凸性与 `f 1 = 0` |
| V3.2 | `v3_2_kl_nonneg/dpi` … `v3_2_hel_nonneg/dpi` | 8 条一键实例化 |
| V3.3① | `v3_3_kl_additive` | KL 在乘积分布下可加（精确等号） |
| V3.3② | `v3_3_chi_superadditive`、`v3_3_chi_example`、`v3_3_chi_strict_superadditivity` | χ² 超可加 + 数值例 |
| V3.3③ | `v3_3_tv_strict_subadditive`、`v3_3_tv_example` | TV 严格次可加反例 |

与 plan_v2 的桥：`fHel` 口径为 **2 倍**标准平方 Hellinger 距离（见下「口径约定」第 1 条），
`fKL` 用自然对数（题面 `t·ln t`），与 `Common.klDiv`（bit）的关系见下「口径约定」第 2 条；
`pushforward` 复用 `MathlibEnv.Common.pushforward`。

## 口径约定与「陈述比可证事实略强」的假设披露

1. **`fHel` 的因子 2**：本文件沿用 Plan 的 `fHel t = (√t − 1)²`，故当 `∀ i, 0 < Q i` 时
   `fDiv P Q fHel = ∑ i, (√(P i) − √(Q i))² = 2·H²`
   （`Q i·(√(P i/Q i) − 1)² = (√(P i) − √(Q i))²`），而标准平方 Hellinger 距离是
   `H² = ½·∑ i, (√(P i) − √(Q i))²`。即本模块口径是 **2 倍标准平方 Hellinger**
   （注意 `fTV = ½|t−1|` 反而自带 `½` 归一化），下游按 Hellinger 距离读数时须除以 2。
2. **KL 的对数口径**：`fKL` 用自然对数 `Real.log`（忠于题面 `t·ln t`，与合约「熵一律 bit」
   的 `Common.klDiv` 口径不同）。对照关系为 `fDiv P Q fKL = Real.log 2 * klDiv P Q`
   （由 `fDiv_fKL_eq` 与 `Real.logb 2 x = Real.log x / Real.log 2` 直接可得）；
   该桥本文件**未**形式化为定理，在此仅作口径注释，避免下游按 bit 读数时常数 `ln 2` 静默传播。
3. **「陈述比可证事实略强」的假设清单**：下列假设未被证明体引用（Lean 报 unused-variable
   提示），保留是为与题面及 f-散度「概率分布」接口对齐；删去它们可得到更强、但接口不一致的
   陈述。经手推，这些假设**不是**用来掩盖缺口，属数学应然：
   * `v3_1_joint_convex` 的 `hQ₁ : IsPMF Q₁`、`hQ₂ : IsPMF Q₂`：联合凸性只用到
     `0 < Q₁ i`、`0 < Q₂ i` 与混合分布的逐点正性 `Q̄ i > 0`，两条归一性 `∑ Qⱼ = 1`
     在点态论证中未被使用；
   * `v3_1_joint_convex` 的 `hf1 : f 1 = 0`：联合凸性（逐坐标两点 Jensen）不需要归一化条件；
   * `v3_1_dpi` 的 `hQ : IsPMF Q`：证明只用到 `0 < Q i`（及其推论
     `Qg b = 0 ⇒ 该纤维为空`）与 `hf`，`∑ Q = 1` 未被使用；
   * `v3_1_dpi` 的 `hf1 : f 1 = 0`：DPI 的不等式方向不需要归一化条件。
   8 条生成元实例化 `v3_2_*` 沿用同一接口，故同样携带上述假设。
-/
import Mathlib
import MathlibEnv.Common

open Finset
open scoped BigOperators

namespace MathlibEnv.V3.Track3

noncomputable section

/-! ## 0. f-散度与四个标尺生成元 -/

/-- f-散度（自然对数口径）：`D_f(P ‖ Q) = ∑ i, Q i * f (P i / Q i)`。 -/
def fDiv {ι : Type*} [Fintype ι] (P Q : ι → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ i, Q i * f (P i / Q i)

/-- KL 生成元：`fKL t = t·ln t − (t−1)`。 -/
def fKL (t : ℝ) : ℝ := t * Real.log t - (t - 1)

/-- 全变差生成元：`fTV t = |t−1|/2`。 -/
def fTV (t : ℝ) : ℝ := |t - 1| / 2

/-- 卡方生成元：`fChi t = (t−1)²`。 -/
def fChi (t : ℝ) : ℝ := (t - 1) ^ 2

/-- 平方 Hellinger 生成元（本文件口径）：`fHel t = (√t − 1)²`。

因子约定：当 `∀ i, 0 < Q i` 时 `fDiv P Q fHel = ∑ i, (√(P i) − √(Q i))² = 2·H²`，
其中 `H² = ½·∑ i, (√(P i) − √(Q i))²` 才是标准的平方 Hellinger 距离；即本文件口径为
**2 倍**标准平方 Hellinger（与 Plan 的 `fHel(t) = (√t − 1)²` 定义一致，注意与
`fTV = ½|t−1|` 自带 `½` 的归一化不同）。 -/
def fHel (t : ℝ) : ℝ := (Real.sqrt t - 1) ^ 2

/-! ## 1. 通用辅助引理 -/

/-- 混合分布仍是概率分布。 -/
theorem isPMF_mix {ι : Type*} [Fintype ι] {P₁ P₂ : ι → ℝ}
    (h₁ : IsPMF P₁) (h₂ : IsPMF P₂) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsPMF (fun i => t * P₁ i + (1 - t) * P₂ i) := by
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ht0 (h₁.nonneg i)) (mul_nonneg (by linarith) (h₂.nonneg i))
  · calc ∑ i, (t * P₁ i + (1 - t) * P₂ i)
        = ∑ i, t * P₁ i + ∑ i, (1 - t) * P₂ i := Finset.sum_add_distrib
      _ = t * (∑ i, P₁ i) + (1 - t) * (∑ i, P₂ i) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = 1 := by rw [h₁.sum_eq_one, h₂.sum_eq_one]; ring

/-- 混合分布的逐点正性（两个源分布都严格正）。 -/
theorem mix_pos {ι : Type*} [Fintype ι] {Q₁ Q₂ : ι → ℝ}
    (h₁ : ∀ i, 0 < Q₁ i) (h₂ : ∀ i, 0 < Q₂ i) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ i, 0 < t * Q₁ i + (1 - t) * Q₂ i := by
  intro i
  rcases eq_or_lt_of_le ht0 with h0 | h0
  · rw [← h0]; simpa using h₂ i
  · have hpos : 0 < t * Q₁ i := mul_pos h0 (h₁ i)
    have hnn : 0 ≤ (1 - t) * Q₂ i := mul_nonneg (by linarith) (le_of_lt (h₂ i))
    linarith

/-- 独立乘积分布是概率分布。 -/
theorem isPMF_prod {ι κ : Type*} [Fintype ι] [Fintype κ] {P₁ : ι → ℝ} {P₂ : κ → ℝ}
    (h₁ : IsPMF P₁) (h₂ : IsPMF P₂) :
    IsPMF (fun z : ι × κ => P₁ z.1 * P₂ z.2) := by
  constructor
  · intro z
    exact mul_nonneg (h₁.nonneg z.1) (h₂.nonneg z.2)
  · calc ∑ z : ι × κ, P₁ z.1 * P₂ z.2
        = ∑ i, ∑ j, P₁ i * P₂ j := Fintype.sum_prod_type _
      _ = (∑ i, P₁ i) * (∑ j, P₂ j) := (Fintype.sum_mul_sum _ _).symm
      _ = 1 := by rw [h₁.sum_eq_one, h₂.sum_eq_one]; ring

/-- 未归一化的加权 Jensen（权重和只需 `> 0`）。这是 `ConvexOn.map_sum_le` 的
「乘以权重和」版本，DPI 的逐纤维论证用它。 -/
theorem convexOn_sum_weighted_le {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) {s : Finset ι} {w p : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hws : 0 < ∑ i ∈ s, w i) (hp : ∀ i ∈ s, 0 ≤ p i) :
    (∑ i ∈ s, w i) * f ((∑ i ∈ s, w i * p i) / (∑ i ∈ s, w i))
      ≤ ∑ i ∈ s, w i * f (p i) := by
  set W : ℝ := ∑ i ∈ s, w i with hW
  have hWpos : 0 < W := hws
  have hWne : W ≠ 0 := ne_of_gt hWpos
  have hw' : ∀ i ∈ s, 0 ≤ w i / W := fun i hi => div_nonneg (hw i hi) (le_of_lt hWpos)
  have hsum' : ∑ i ∈ s, w i / W = 1 := by
    rw [← Finset.sum_div, ← hW]
    exact div_self hWne
  have hj := hf.map_sum_le (t := s) (w := fun i => w i / W) (p := fun i => p i) hw' hsum'
    (fun i hi => hp i hi)
  have harg : ∑ i ∈ s, (w i / W) • p i = (∑ i ∈ s, w i * p i) / W := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [smul_eq_mul]
    ring
  rw [harg] at hj
  have hmul := mul_le_mul_of_nonneg_left hj (le_of_lt hWpos)
  have hrhs : W * (∑ i ∈ s, (w i / W) • f (p i)) = ∑ i ∈ s, w i * f (p i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [smul_eq_mul]
    field_simp
  rw [hrhs] at hmul
  rwa [hW] at hmul

/-! ## 2. V3.1① 普适非负性（广义 Gibbs） -/

/-- **V3.1①**：任意凸生成元 `f` 且 `f 1 = 0`，则 f-散度非负。 -/
theorem v3_1_nonneg {ι : Type*} [Fintype ι] {P Q : ι → ℝ} {f : ℝ → ℝ}
    (hP : IsPMF P) (hQ : IsPMF Q) (hQpos : ∀ i, 0 < Q i)
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) :
    0 ≤ fDiv P Q f := by
  have hw : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ Q i := fun i _ => le_of_lt (hQpos i)
  have hsum : ∑ i ∈ (Finset.univ : Finset ι), Q i = 1 := by simpa using hQ.sum_eq_one
  have hp : ∀ i ∈ (Finset.univ : Finset ι), P i / Q i ∈ Set.Ici (0 : ℝ) := by
    intro i _
    exact div_nonneg (hP.nonneg i) (le_of_lt (hQpos i))
  have hj := hf.map_sum_le (t := (Finset.univ : Finset ι)) (w := Q)
    (p := fun i => P i / Q i) hw hsum hp
  have harg : ∑ i, Q i * (P i / Q i) = 1 := by
    rw [← hP.sum_eq_one]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_div_cancel₀ _ (ne_of_gt (hQpos i))
  have harg' : ∑ i, Q i • (P i / Q i) = 1 := by
    simpa [smul_eq_mul] using harg
  have hj' : f 1 ≤ ∑ i, Q i * f (P i / Q i) := by
    have := hj
    rw [harg'] at this
    simpa [smul_eq_mul] using this
  rw [hf1] at hj'
  simpa [fDiv] using hj'

/-! ## 3. V3.1② 联合凸性 -/

/-- **V3.1②辅助**：混合分布 `P̄ = t·P₁ + (1−t)·P₂`、`Q̄ = t·Q₁ + (1−t)·Q₂`
仍是概率分布，且 `Q̄` 逐点严格正（`t ∈ [0,1]` 且两个源分布都严格正）。 -/
theorem v3_1_mix_isPMF {ι : Type*} [Fintype ι] {P₁ Q₁ P₂ Q₂ : ι → ℝ}
    (hP₁ : IsPMF P₁) (hQ₁ : IsPMF Q₁) (hP₂ : IsPMF P₂) (hQ₂ : IsPMF Q₂)
    (hQ₁pos : ∀ i, 0 < Q₁ i) (hQ₂pos : ∀ i, 0 < Q₂ i) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsPMF (fun i => t * P₁ i + (1 - t) * P₂ i) ∧
      IsPMF (fun i => t * Q₁ i + (1 - t) * Q₂ i) ∧
      (∀ i, 0 < t * Q₁ i + (1 - t) * Q₂ i) :=
  ⟨isPMF_mix hP₁ hP₂ ht0 ht1, isPMF_mix hQ₁ hQ₂ ht0 ht1,
    mix_pos hQ₁pos hQ₂pos ht0 ht1⟩

/-- **V3.1②**：`(P, Q) ↦ D_f(P ‖ Q)` 在概率单纯形上联合凸。

证明体只用到 `0 < Q₁ i`、`0 < Q₂ i`（及混合分布的逐点正性 `Q̄ i > 0`）与 `hf`；
`hQ₁ hQ₂` 的归一性 `∑ Qⱼ = 1` 与 `hf1 : f 1 = 0` 在点态论证中未被使用，
保留是为对齐题面/f-散度概率分布接口（见文件头「陈述比可证事实略强」披露第 3 条）。 -/
theorem v3_1_joint_convex {ι : Type*} [Fintype ι]
    {P₁ Q₁ P₂ Q₂ : ι → ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hP₁ : IsPMF P₁) (hQ₁ : IsPMF Q₁) (hP₂ : IsPMF P₂) (hQ₂ : IsPMF Q₂)
    (hQ₁pos : ∀ i, 0 < Q₁ i) (hQ₂pos : ∀ i, 0 < Q₂ i)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) :
    fDiv (fun i => t * P₁ i + (1 - t) * P₂ i) (fun i => t * Q₁ i + (1 - t) * Q₂ i) f
      ≤ t * fDiv P₁ Q₁ f + (1 - t) * fDiv P₂ Q₂ f := by
  set Pbar : ι → ℝ := fun i => t * P₁ i + (1 - t) * P₂ i with hPbar
  set Qbar : ι → ℝ := fun i => t * Q₁ i + (1 - t) * Q₂ i with hQbar
  have hQbarpos : ∀ i, 0 < Qbar i := by
    intro i
    exact mix_pos hQ₁pos hQ₂pos ht0 ht1 i
  have hQbar_nonneg : ∀ i, 0 ≤ Qbar i := fun i => le_of_lt (hQbarpos i)
  have key : ∀ i, Qbar i * f (Pbar i / Qbar i) ≤
      t * (Q₁ i * f (P₁ i / Q₁ i)) + (1 - t) * (Q₂ i * f (P₂ i / Q₂ i)) := by
    intro i
    have hQbar_i : 0 < Qbar i := hQbarpos i
    have hQbar_ne : Qbar i ≠ 0 := ne_of_gt hQbar_i
    have hQ1ne : Q₁ i ≠ 0 := ne_of_gt (hQ₁pos i)
    have hQ2ne : Q₂ i ≠ 0 := ne_of_gt (hQ₂pos i)
    set a : ℝ := t * Q₁ i / Qbar i with ha
    set b : ℝ := (1 - t) * Q₂ i / Qbar i with hb
    have hab : a + b = 1 := by
      rw [ha, hb]
      have hsumQ : t * Q₁ i + (1 - t) * Q₂ i = Qbar i := rfl
      field_simp
      linarith
    have ha0 : 0 ≤ a :=
      div_nonneg (mul_nonneg ht0 (le_of_lt (hQ₁pos i))) (le_of_lt hQbar_i)
    have hb0 : 0 ≤ b :=
      div_nonneg (mul_nonneg (by linarith) (le_of_lt (hQ₂pos i))) (le_of_lt hQbar_i)
    have hx : P₁ i / Q₁ i ∈ Set.Ici (0 : ℝ) := div_nonneg (hP₁.nonneg i) (le_of_lt (hQ₁pos i))
    have hy : P₂ i / Q₂ i ∈ Set.Ici (0 : ℝ) := div_nonneg (hP₂.nonneg i) (le_of_lt (hQ₂pos i))
    have hJ := hf.2 hx hy ha0 hb0 hab
    have harg : a • (P₁ i / Q₁ i) + b • (P₂ i / Q₂ i) = Pbar i / Qbar i := by
      rw [ha, hb, smul_eq_mul, smul_eq_mul]
      have hPbar_i : Pbar i = t * P₁ i + (1 - t) * P₂ i := rfl
      have hQbar_i' : Qbar i = t * Q₁ i + (1 - t) * Q₂ i := rfl
      rw [hPbar_i, hQbar_i']
      field_simp
    rw [harg] at hJ
    have hmul := mul_le_mul_of_nonneg_left hJ (le_of_lt hQbar_i)
    rw [smul_eq_mul, smul_eq_mul] at hmul
    have h1 : Qbar i * a = t * Q₁ i := by
      rw [ha]
      field_simp
    have h2 : Qbar i * b = (1 - t) * Q₂ i := by
      rw [hb]
      field_simp
    calc Qbar i * f (Pbar i / Qbar i)
        ≤ Qbar i * (a * f (P₁ i / Q₁ i) + b * f (P₂ i / Q₂ i)) := hmul
      _ = t * (Q₁ i * f (P₁ i / Q₁ i)) + (1 - t) * (Q₂ i * f (P₂ i / Q₂ i)) := by
            rw [mul_add, ← mul_assoc, ← mul_assoc, h1, h2]
            ring
  calc fDiv Pbar Qbar f
      = ∑ i, Qbar i * f (Pbar i / Qbar i) := rfl
    _ ≤ ∑ i, (t * (Q₁ i * f (P₁ i / Q₁ i)) +
              (1 - t) * (Q₂ i * f (P₂ i / Q₂ i))) := Finset.sum_le_sum (fun i _ => key i)
    _ = t * (∑ i, Q₁ i * f (P₁ i / Q₁ i)) +
          (1 - t) * (∑ i, Q₂ i * f (P₂ i / Q₂ i)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = t * fDiv P₁ Q₁ f + (1 - t) * fDiv P₂ Q₂ f := rfl

/-! ## 4. V3.1③ 普适粗粒化 DPI -/

/-- **V3.1③**：确定性粗粒化（前推）下的数据加工不等式。

证明体只用到 `0 < Q i`（并由此得 `Qg b = 0 ⇒ 该纤维为空`）与 `hf`；
`hQ` 的归一性 `∑ Q = 1` 与 `hf1 : f 1 = 0` 在论证中未被使用，
保留是为对齐题面/f-散度概率分布接口（见文件头「陈述比可证事实略强」披露第 3 条）。 -/
theorem v3_1_dpi {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {P Q : ι → ℝ} {f : ℝ → ℝ} {g : ι → κ}
    (hP : IsPMF P) (hQ : IsPMF Q) (hQpos : ∀ i, 0 < Q i)
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) :
    fDiv (pushforward P g) (pushforward Q g) f ≤ fDiv P Q f := by
  set Pg : κ → ℝ := pushforward P g with hPg
  set Qg : κ → ℝ := pushforward Q g with hQg
  have hQg_nonneg : ∀ b, 0 ≤ Qg b := fun b =>
    Finset.sum_nonneg (fun i _ => by split <;> simp_all [le_of_lt (hQpos i)])
  have key : ∀ b, Qg b * f (Pg b / Qg b) ≤
      ∑ i ∈ (Finset.univ : Finset ι).filter (fun i => g i = b), Q i * f (P i / Q i) := by
    intro b
    by_cases hb : Qg b = 0
    · have hempty : (Finset.univ : Finset ι).filter (fun i => g i = b) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _ hmem
        have hfnonneg : ∀ x, 0 ≤ (if g x = b then Q x else 0) := by
          intro x
          split
          · exact le_of_lt (hQpos x)
          · exact le_refl 0
        have hle : (if g i = b then Q i else 0) ≤ Qg b :=
          Finset.single_le_sum (f := fun x => if g x = b then Q x else 0)
            (fun x _ => hfnonneg x) (Finset.mem_univ i)
        have hQi : (if g i = b then Q i else 0) = Q i := by simp [hmem]
        rw [hQi] at hle
        rw [show Qg b = 0 from hb] at hle
        linarith [hQpos i]
      simp [hb, hempty]
    · have hbpos : 0 < Qg b := lt_of_le_of_ne (hQg_nonneg b) (Ne.symm hb)
      have hsumW : ∑ i ∈ (Finset.univ : Finset ι).filter (fun i => g i = b), Q i = Qg b := by
        rw [Finset.sum_filter]
        rfl
      have hnum : ∑ i ∈ (Finset.univ : Finset ι).filter (fun i => g i = b), Q i * (P i / Q i)
          = Pg b := by
        rw [show ∑ i ∈ (Finset.univ : Finset ι).filter (fun i => g i = b), Q i * (P i / Q i)
              = ∑ i ∈ (Finset.univ : Finset ι).filter (fun i => g i = b), P i from
            Finset.sum_congr rfl (fun i _ => mul_div_cancel₀ _ (ne_of_gt (hQpos i)))]
        rw [Finset.sum_filter]
        rfl
      have hJ := convexOn_sum_weighted_le hf
        (s := (Finset.univ : Finset ι).filter (fun i => g i = b))
        (w := Q) (p := fun i => P i / Q i)
        (fun i _ => le_of_lt (hQpos i))
        (by rw [hsumW]; exact hbpos)
        (fun i _ => div_nonneg (hP.nonneg i) (le_of_lt (hQpos i)))
      rw [hnum, hsumW] at hJ
      exact hJ
  have hstep : ∑ b, Qg b * f (Pg b / Qg b)
      ≤ ∑ b, ∑ i ∈ (Finset.univ : Finset ι).filter (fun i => g i = b), Q i * f (P i / Q i) :=
    Finset.sum_le_sum (fun b _ => key b)
  have hfib : ∑ b, ∑ i ∈ (Finset.univ : Finset ι).filter (fun i => g i = b), Q i * f (P i / Q i)
      = ∑ i, Q i * f (P i / Q i) := by
    have h1 : ∀ b, ∑ i ∈ (Finset.univ : Finset ι).filter (fun i => g i = b),
          Q i * f (P i / Q i) = ∑ i, if g i = b then Q i * f (P i / Q i) else 0 := by
      intro b
      rw [Finset.sum_filter]
    rw [show ∑ b, ∑ i ∈ (Finset.univ : Finset ι).filter (fun i => g i = b),
            Q i * f (P i / Q i)
          = ∑ b, ∑ i, (if g i = b then Q i * f (P i / Q i) else 0) from by simp only [h1]]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_ite_eq]
    simp
  show fDiv Pg Qg f ≤ fDiv P Q f
  calc fDiv Pg Qg f = ∑ b, Qg b * f (Pg b / Qg b) := rfl
    _ ≤ ∑ i, Q i * f (P i / Q i) := le_trans hstep (le_of_eq hfib)
    _ = fDiv P Q f := rfl

/-! ## 5. V3.2 四标尺生成元：凸性、归一化与 8 条一键实例化 -/

/-- `fKL 1 = 0`。 -/
theorem fKL_one : fKL 1 = 0 := by simp [fKL]

/-- `fTV 1 = 0`。 -/
theorem fTV_one : fTV 1 = 0 := by simp [fTV]

/-- `fChi 1 = 0`。 -/
theorem fChi_one : fChi 1 = 0 := by simp [fChi]

/-- `fHel 1 = 0`。 -/
theorem fHel_one : fHel 1 = 0 := by simp [fHel]

/-- `fKL t = t·ln t − (t−1)` 在 `[0, ∞)` 上凸
（`Real.convexOn_mul_log` − `id`（凹）+ 常数）。 -/
theorem convexOn_fKL : ConvexOn ℝ (Set.Ici (0 : ℝ)) fKL := by
  have h1 : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t * Real.log t) :=
    Real.convexOn_mul_log
  have h2 : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t) :=
    concaveOn_id (convex_Ici (0 : ℝ))
  have h3 : ConvexOn ℝ (Set.Ici (0 : ℝ))
      ((fun t : ℝ => t * Real.log t) - fun t : ℝ => t) := h1.sub h2
  have h4 : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t * Real.log t - t + 1) := by
    have h := h3.add_const (1 : ℝ)
    refine h.congr ?_
    intro t _
    simp
  refine h4.congr ?_
  intro t _
  show t * Real.log t - t + 1 = fKL t
  unfold fKL
  ring

/-- `fTV t = |t−1|/2` 在 `[0, ∞)` 上凸
（`convexOn_univ_norm` + `ConvexOn.translate_right` + 乘 `1/2`）。 -/
theorem convexOn_fTV : ConvexOn ℝ (Set.Ici (0 : ℝ)) fTV := by
  have h := (convexOn_univ_norm (E := ℝ)).translate_right (-1)
  have h2 : ConvexOn ℝ Set.univ (fun t : ℝ => |t - 1|) := by
    refine h.congr ?_
    intro z _
    show ‖(-1 : ℝ) + z‖ = |z - 1|
    rw [Real.norm_eq_abs]
    ring_nf
  have h3 : ConvexOn ℝ Set.univ (fun t : ℝ => (1 / 2 : ℝ) * |t - 1|) := by
    have h' := h2.smul (c := (1 / 2 : ℝ)) (by norm_num)
    refine h'.congr ?_
    intro t _
    simp [smul_eq_mul]
  have h4 : ConvexOn ℝ Set.univ (fun t : ℝ => |t - 1| / 2) := by
    refine h3.congr ?_
    intro t _
    show (1 / 2 : ℝ) * |t - 1| = |t - 1| / 2
    ring
  have h4' : ConvexOn ℝ Set.univ fTV := h4
  exact h4'.subset (by intro x _; exact trivial) (convex_Ici (0 : ℝ))

/-- `fChi t = (t−1)²` 在 `[0, ∞)` 上凸（偶次幂凸 + 平移）。 -/
theorem convexOn_fChi : ConvexOn ℝ (Set.Ici (0 : ℝ)) fChi := by
  have h0 : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) :=
    Even.convexOn_pow (n := 2) ⟨1, by norm_num⟩
  have h := h0.translate_right (-1)
  have h2 : ConvexOn ℝ Set.univ (fun t : ℝ => (t - 1) ^ 2) := by
    refine h.congr ?_
    intro z _
    show ((-1 : ℝ) + z) ^ 2 = (z - 1) ^ 2
    ring
  have h2' : ConvexOn ℝ Set.univ fChi := h2
  exact h2'.subset (by intro x _; exact trivial) (convex_Ici (0 : ℝ))

/-- `fHel t = (√t − 1)²` 在 `[0, ∞)` 上凸：先改写 `= t − 2√t + 1`，
`√` 严格凹取负、乘正数 `2`，再与 `id` 及常数相加。 -/
theorem convexOn_fHel : ConvexOn ℝ (Set.Ici (0 : ℝ)) fHel := by
  have hs : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => - Real.sqrt t) :=
    Real.strictConcaveOn_sqrt.neg
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => - Real.sqrt t) := hs.convexOn
  have h2 : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => 2 * (- Real.sqrt t)) := by
    have h' := hconv.smul (c := (2 : ℝ)) (by norm_num)
    refine h'.congr ?_
    intro t _
    simp [smul_eq_mul]
  have hid : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t) := convexOn_id (convex_Ici (0 : ℝ))
  have hadd : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t + 2 * (- Real.sqrt t)) := by
    have h := hid.add h2
    refine h.congr ?_
    intro t _
    simp
  have hfin : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t + 2 * (- Real.sqrt t) + 1) := by
    have h := hadd.add_const (1 : ℝ)
    refine h.congr ?_
    intro t _
    simp
  refine hfin.congr ?_
  intro t ht
  have ht0 : 0 ≤ t := ht
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0
  show t + 2 * (- Real.sqrt t) + 1 = fHel t
  unfold fHel
  nlinarith [hsq]

/-- **V3.2/KL 非负性**。 -/
theorem v3_2_kl_nonneg {ι : Type*} [Fintype ι] {P Q : ι → ℝ}
    (hP : IsPMF P) (hQ : IsPMF Q) (hQpos : ∀ i, 0 < Q i) :
    0 ≤ fDiv P Q fKL :=
  v3_1_nonneg hP hQ hQpos convexOn_fKL fKL_one

/-- **V3.2/KL 的 DPI**。 -/
theorem v3_2_kl_dpi {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {P Q : ι → ℝ} {g : ι → κ}
    (hP : IsPMF P) (hQ : IsPMF Q) (hQpos : ∀ i, 0 < Q i) :
    fDiv (pushforward P g) (pushforward Q g) fKL ≤ fDiv P Q fKL :=
  v3_1_dpi hP hQ hQpos convexOn_fKL fKL_one

/-- **V3.2/TV 非负性**。 -/
theorem v3_2_tv_nonneg {ι : Type*} [Fintype ι] {P Q : ι → ℝ}
    (hP : IsPMF P) (hQ : IsPMF Q) (hQpos : ∀ i, 0 < Q i) :
    0 ≤ fDiv P Q fTV :=
  v3_1_nonneg hP hQ hQpos convexOn_fTV fTV_one

/-- **V3.2/TV 的 DPI**。 -/
theorem v3_2_tv_dpi {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {P Q : ι → ℝ} {g : ι → κ}
    (hP : IsPMF P) (hQ : IsPMF Q) (hQpos : ∀ i, 0 < Q i) :
    fDiv (pushforward P g) (pushforward Q g) fTV ≤ fDiv P Q fTV :=
  v3_1_dpi hP hQ hQpos convexOn_fTV fTV_one

/-- **V3.2/χ² 非负性**。 -/
theorem v3_2_chi_nonneg {ι : Type*} [Fintype ι] {P Q : ι → ℝ}
    (hP : IsPMF P) (hQ : IsPMF Q) (hQpos : ∀ i, 0 < Q i) :
    0 ≤ fDiv P Q fChi :=
  v3_1_nonneg hP hQ hQpos convexOn_fChi fChi_one

/-- **V3.2/χ² 的 DPI**。 -/
theorem v3_2_chi_dpi {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {P Q : ι → ℝ} {g : ι → κ}
    (hP : IsPMF P) (hQ : IsPMF Q) (hQpos : ∀ i, 0 < Q i) :
    fDiv (pushforward P g) (pushforward Q g) fChi ≤ fDiv P Q fChi :=
  v3_1_dpi hP hQ hQpos convexOn_fChi fChi_one

/-- **V3.2/Hellinger 非负性**。 -/
theorem v3_2_hel_nonneg {ι : Type*} [Fintype ι] {P Q : ι → ℝ}
    (hP : IsPMF P) (hQ : IsPMF Q) (hQpos : ∀ i, 0 < Q i) :
    0 ≤ fDiv P Q fHel :=
  v3_1_nonneg hP hQ hQpos convexOn_fHel fHel_one

/-- **V3.2/Hellinger 的 DPI**。 -/
theorem v3_2_hel_dpi {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {P Q : ι → ℝ} {g : ι → κ}
    (hP : IsPMF P) (hQ : IsPMF Q) (hQpos : ∀ i, 0 < Q i) :
    fDiv (pushforward P g) (pushforward Q g) fHel ≤ fDiv P Q fHel :=
  v3_1_dpi hP hQ hQpos convexOn_fHel fHel_one

/-! ## 6. V3.3 可加性公理消融 -/

/-! ### 6.1 KL 生成元的显式读数 -/

/-- KL 生成元下 `fDiv P Q fKL = ∑ i, P i · ln(P i / Q i)`。 -/
theorem fDiv_fKL_eq {ι : Type*} [Fintype ι] {P Q : ι → ℝ}
    (hP : IsPMF P) (hQ : IsPMF Q) (hQpos : ∀ i, 0 < Q i) :
    fDiv P Q fKL = ∑ i, P i * Real.log (P i / Q i) := by
  have hpt : ∀ i, Q i * fKL (P i / Q i) = P i * Real.log (P i / Q i) - P i + Q i := by
    intro i
    have hq : Q i ≠ 0 := ne_of_gt (hQpos i)
    have hr : Q i * (P i / Q i) = P i := mul_div_cancel₀ _ hq
    have h1 : Q i * ((P i / Q i) * Real.log (P i / Q i))
        = P i * Real.log (P i / Q i) := by
      rw [← mul_assoc, hr]
    unfold fKL
    calc Q i * ((P i / Q i) * Real.log (P i / Q i) - ((P i / Q i) - 1))
        = Q i * ((P i / Q i) * Real.log (P i / Q i)) - Q i * (P i / Q i) + Q i * 1 := by
          ring
      _ = P i * Real.log (P i / Q i) - P i + Q i := by rw [h1, hr]; ring
  calc fDiv P Q fKL = ∑ i, Q i * fKL (P i / Q i) := rfl
    _ = ∑ i, (P i * Real.log (P i / Q i) - P i + Q i) :=
          Finset.sum_congr rfl (fun i _ => hpt i)
    _ = ∑ i, P i * Real.log (P i / Q i) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hP.sum_eq_one, hQ.sum_eq_one]
          ring

/-- 对数乘积拆分：`p₁p₂·ln(p₁p₂/q₁q₂) = p₂·(p₁ ln(p₁/q₁)) + p₁·(p₂ ln(p₂/q₂))`
（`Real.log 0 = 0` 使 `p₁ = 0` 或 `p₂ = 0` 时两边同为 0，无需 `P` 的正性）。 -/
theorem log_mul_div_split {p₁ p₂ q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    p₁ * p₂ * Real.log ((p₁ * p₂) / (q₁ * q₂))
      = p₂ * (p₁ * Real.log (p₁ / q₁)) + p₁ * (p₂ * Real.log (p₂ / q₂)) := by
  by_cases h₁ : p₁ = 0
  · simp [h₁]
  · by_cases h₂ : p₂ = 0
    · simp [h₂]
    · have hq₁' : q₁ ≠ 0 := ne_of_gt hq₁
      have hq₂' : q₂ ≠ 0 := ne_of_gt hq₂
      have hpq : p₁ * p₂ ≠ 0 := mul_ne_zero h₁ h₂
      have hqq : q₁ * q₂ ≠ 0 := mul_ne_zero hq₁' hq₂'
      rw [Real.log_div hpq hqq, Real.log_mul h₁ h₂, Real.log_mul hq₁' hq₂',
          Real.log_div h₁ hq₁', Real.log_div h₂ hq₂']
      ring

/-! ### 6.2 V3.3① KL 在独立乘积下可加 -/

/-- **V3.3①**：`D_KL(P₁⊗P₂ ‖ Q₁⊗Q₂) = D_KL(P₁ ‖ Q₁) + D_KL(P₂ ‖ Q₂)`。 -/
theorem v3_3_kl_additive {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P₁ Q₁ : ι → ℝ} {P₂ Q₂ : κ → ℝ}
    (hP₁ : IsPMF P₁) (hQ₁ : IsPMF Q₁) (hP₂ : IsPMF P₂) (hQ₂ : IsPMF Q₂)
    (hQ₁pos : ∀ i, 0 < Q₁ i) (hQ₂pos : ∀ j, 0 < Q₂ j) :
    fDiv (fun z : ι × κ => P₁ z.1 * P₂ z.2) (fun z : ι × κ => Q₁ z.1 * Q₂ z.2) fKL
      = fDiv P₁ Q₁ fKL + fDiv P₂ Q₂ fKL := by
  have hpos : ∀ z : ι × κ, 0 < (fun z : ι × κ => Q₁ z.1 * Q₂ z.2) z :=
    fun z => mul_pos (hQ₁pos z.1) (hQ₂pos z.2)
  rw [fDiv_fKL_eq (isPMF_prod hP₁ hP₂) (isPMF_prod hQ₁ hQ₂) hpos,
      fDiv_fKL_eq hP₁ hQ₁ hQ₁pos, fDiv_fKL_eq hP₂ hQ₂ hQ₂pos]
  rw [Fintype.sum_prod_type]
  have hsplit : ∀ i j, P₁ i * P₂ j * Real.log ((P₁ i * P₂ j) / (Q₁ i * Q₂ j))
      = P₂ j * (P₁ i * Real.log (P₁ i / Q₁ i)) +
        P₁ i * (P₂ j * Real.log (P₂ j / Q₂ j)) :=
    fun i j => log_mul_div_split (hQ₁pos i) (hQ₂pos j)
  calc ∑ i, ∑ j, P₁ i * P₂ j * Real.log ((P₁ i * P₂ j) / (Q₁ i * Q₂ j))
      = ∑ i, ∑ j, (P₂ j * (P₁ i * Real.log (P₁ i / Q₁ i)) +
            P₁ i * (P₂ j * Real.log (P₂ j / Q₂ j))) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          exact hsplit i j
    _ = (∑ i, P₁ i * Real.log (P₁ i / Q₁ i)) * (∑ j, P₂ j) +
          (∑ i, P₁ i) * (∑ j, P₂ j * Real.log (P₂ j / Q₂ j)) := by
          simp only [Finset.sum_add_distrib]
          congr 1
          · rw [Fintype.sum_mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            ring
          · rw [Fintype.sum_mul_sum]
    _ = ∑ i, P₁ i * Real.log (P₁ i / Q₁ i) +
          ∑ j, P₂ j * Real.log (P₂ j / Q₂ j) := by
          rw [hP₂.sum_eq_one, hP₁.sum_eq_one]
          ring

/-! ### 6.3 V3.3② χ² 生成元的读数与严格超可加 -/

/-- χ² 生成元下 `fDiv P Q fChi = (∑ i, P i² / Q i) − 1`
（由 `∑ P = ∑ Q = 1`）——即 `∑ (p−q)²/q`。 -/
theorem fDiv_fChi_eq {ι : Type*} [Fintype ι] {P Q : ι → ℝ}
    (hP : IsPMF P) (hQ : IsPMF Q) (hQpos : ∀ i, 0 < Q i) :
    fDiv P Q fChi = (∑ i, P i ^ 2 / Q i) - 1 := by
  have hpt : ∀ i, Q i * fChi (P i / Q i) = P i ^ 2 / Q i - 2 * P i + Q i := by
    intro i
    have hq : Q i ≠ 0 := ne_of_gt (hQpos i)
    unfold fChi
    field_simp
    ring
  calc fDiv P Q fChi = ∑ i, Q i * fChi (P i / Q i) := rfl
    _ = ∑ i, (P i ^ 2 / Q i - 2 * P i + Q i) :=
          Finset.sum_congr rfl (fun i _ => hpt i)
    _ = (∑ i, P i ^ 2 / Q i) - 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              hP.sum_eq_one, hQ.sum_eq_one]
          ring

/-- **V3.3②辅助恒等式**：`∑ i, (P i − Q i)² / Q i = (∑ i, P i² / Q i) − 1`
（由 `∑ P = ∑ Q = 1`；即 χ² 的 `∑ (p−q)²/q` 读数）。 -/
theorem chi_sq_identity {ι : Type*} [Fintype ι] {P Q : ι → ℝ}
    (hP : IsPMF P) (hQ : IsPMF Q) (hQpos : ∀ i, 0 < Q i) :
    ∑ i, (P i - Q i) ^ 2 / Q i = (∑ i, P i ^ 2 / Q i) - 1 := by
  have hpt : ∀ i, (P i - Q i) ^ 2 / Q i = P i ^ 2 / Q i - 2 * P i + Q i := by
    intro i
    have hq : Q i ≠ 0 := ne_of_gt (hQpos i)
    field_simp
    ring
  calc ∑ i, (P i - Q i) ^ 2 / Q i = ∑ i, (P i ^ 2 / Q i - 2 * P i + Q i) :=
        Finset.sum_congr rfl (fun i _ => hpt i)
    _ = (∑ i, P i ^ 2 / Q i) - 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              hP.sum_eq_one, hQ.sum_eq_one]
          ring

/-- **V3.3②**：`D_χ²(P₁⊗P₂ ‖ Q₁⊗Q₂) = D₁ + D₂ + D₁·D₂`（严格超可加）。 -/
theorem v3_3_chi_superadditive {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P₁ Q₁ : ι → ℝ} {P₂ Q₂ : κ → ℝ}
    (hP₁ : IsPMF P₁) (hQ₁ : IsPMF Q₁) (hP₂ : IsPMF P₂) (hQ₂ : IsPMF Q₂)
    (hQ₁pos : ∀ i, 0 < Q₁ i) (hQ₂pos : ∀ j, 0 < Q₂ j) :
    fDiv (fun z : ι × κ => P₁ z.1 * P₂ z.2) (fun z : ι × κ => Q₁ z.1 * Q₂ z.2) fChi
      = fDiv P₁ Q₁ fChi + fDiv P₂ Q₂ fChi + fDiv P₁ Q₁ fChi * fDiv P₂ Q₂ fChi := by
  have hpos : ∀ z : ι × κ, 0 < (fun z : ι × κ => Q₁ z.1 * Q₂ z.2) z :=
    fun z => mul_pos (hQ₁pos z.1) (hQ₂pos z.2)
  rw [fDiv_fChi_eq (isPMF_prod hP₁ hP₂) (isPMF_prod hQ₁ hQ₂) hpos,
      fDiv_fChi_eq hP₁ hQ₁ hQ₁pos, fDiv_fChi_eq hP₂ hQ₂ hQ₂pos]
  rw [Fintype.sum_prod_type]
  have hprod : ∑ i, ∑ j, (P₁ i * P₂ j) ^ 2 / (Q₁ i * Q₂ j)
      = (∑ i, P₁ i ^ 2 / Q₁ i) * (∑ j, P₂ j ^ 2 / Q₂ j) := by
    rw [Fintype.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hq : Q₁ i * Q₂ j ≠ 0 :=
      mul_ne_zero (ne_of_gt (hQ₁pos i)) (ne_of_gt (hQ₂pos j))
    field_simp
  rw [hprod]
  ring

/-! ### 6.4 V3.3 的显式数值分布（`Fin 2` 上） -/

/-- 反例分布 `P = (3/4, 1/4)`。 -/
def tP : Fin 2 → ℝ := fun k => if k.val = 0 then 3 / 4 else 1 / 4

/-- 反例分布 `Q = (1/2, 1/2)`。 -/
def tQ : Fin 2 → ℝ := fun _ => 1 / 2

/-- `tP 0 = 3/4`。 -/
theorem tP_zero : tP 0 = 3 / 4 := by simp [tP]

/-- `tP 1 = 1/4`。 -/
theorem tP_one : tP 1 = 1 / 4 := by simp [tP]

/-- `tQ` 恒为 `1/2`。 -/
theorem tQ_apply (k : Fin 2) : tQ k = 1 / 2 := rfl

/-- `(3/4, 1/4)` 是概率分布。 -/
theorem tP_isPMF : IsPMF tP := by
  constructor
  · intro k
    unfold tP
    split <;> norm_num
  · rw [Fin.sum_univ_two, tP_zero, tP_one]; norm_num

/-- `(1/2, 1/2)` 是概率分布。 -/
theorem tQ_isPMF : IsPMF tQ := by
  constructor
  · intro k; rw [tQ_apply]; norm_num
  · rw [Fin.sum_univ_two]
    norm_num [tQ]

/-- **V3.3②数值真例（χ² 严格超可加）**：`P = P₁ = P₂ = (3/4,1/4)`、
`Q = Q₁ = Q₂ = (1/2,1/2)` 时 `D₁ = D₂ = 1/4`，积分布 `D₁₂ = 9/16 > 1/2`。 -/
theorem v3_3_chi_example :
    fDiv (fun z : Fin 2 × Fin 2 => tP z.1 * tP z.2)
        (fun z : Fin 2 × Fin 2 => tQ z.1 * tQ z.2) fChi = 9 / 16 ∧
      fDiv tP tQ fChi = 1 / 4 := by
  constructor
  · rw [fDiv, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    simp [tP, tQ, fChi]
    norm_num
  · rw [fDiv, Fin.sum_univ_two]
    simp [tP, tQ, fChi]
    norm_num

/-- **V3.3②数值真例**：`9/16 > 1/4 + 1/4`，即超可加是严格的。 -/
theorem v3_3_chi_strict_superadditivity :
    fDiv (fun z : Fin 2 × Fin 2 => tP z.1 * tP z.2)
        (fun z : Fin 2 × Fin 2 => tQ z.1 * tQ z.2) fChi
      > fDiv tP tQ fChi + fDiv tP tQ fChi := by
  obtain ⟨h1, h2⟩ := v3_3_chi_example
  rw [h1, h2]
  norm_num

/-! ### 6.5 V3.3③ TV 的严格次可加反例 -/

/-- **V3.3③数值计算**：`Q⊗Q` 为 `Fin 2 × Fin 2` 上均匀分布，
`TV(P⊗P ‖ Q⊗Q) = 5/16`，而 `TV(P ‖ Q) = 1/4`。 -/
theorem v3_3_tv_example :
    fDiv (fun z : Fin 2 × Fin 2 => tP z.1 * tP z.2)
        (fun z : Fin 2 × Fin 2 => tQ z.1 * tQ z.2) fTV = 5 / 16 ∧
      fDiv tP tQ fTV = 1 / 4 := by
  constructor
  · rw [fDiv, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    simp [tP, tQ, fTV]
    norm_num
  · rw [fDiv, Fin.sum_univ_two]
    simp [tP, tQ, fTV]
    norm_num

/-- **V3.3③**：TV 在独立乘积下**严格次可加**：
`TV(P⊗P ‖ Q⊗Q) = 5/16 < 1/2 = 2·TV(P ‖ Q)`。 -/
theorem v3_3_tv_strict_subadditive :
    fDiv (fun z : Fin 2 × Fin 2 => tP z.1 * tP z.2)
        (fun z : Fin 2 × Fin 2 => tQ z.1 * tQ z.2) fTV
      < 2 * fDiv tP tQ fTV := by
  obtain ⟨h1, h2⟩ := v3_3_tv_example
  rw [h1, h2]
  norm_num

end

end MathlibEnv.V3.Track3
