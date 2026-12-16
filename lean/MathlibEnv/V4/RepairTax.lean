/-
# MathlibEnv.V4.RepairTax

V4 · P3「两种税相等」补全（plan_v4 §P3，证明提速卡 §一.6 / §三.4）。

本模块**直接绑定** V3 `MathlibEnv.V3.Track8` 的原声明
（`infoJ`、`taxJ`、`cmiJ`、`chain`、`step`、`pushJ`、`rowJ`、`SameRow`、`margY`），
补上 V3 文件头自陈为 PARTIAL 的那一条等式：

`taxJ J T i = cmiJ J T i`  （香农信息税 = 加权 KL 形式条件互信息）。

证明路线（按 plan 建议：先按 `T` 的纤维分组，不必先建一般三变量 KL 链式法则）：

1. `mutualInfo = H(Y) − H(Y|·)`（复用 V3 `mutualInfo_eq_entropy_margX_sub_condT`，
   加上 `margX_pushJ` 说明 `Y`-边缘不变）把 `taxJ` 改写成条件熵差：
   `taxJ = H(Y | T_i(S)) − H(Y | S)`；
2. 条件熵按行分解（`EntropyAlgebra.condEntropy_eq_sum_mul_entropy`）：
   `H(Y | P) = ∑_s margY P s · H(rowJ P s)`；
3. 核心引理 `crossEntropy_mix_pushJ`（纤维分组、消去交叉项）：
   对 `Q = pushJ P g`，
   `∑_s margY P s · crossEntropy (rowJ P s) (rowJ Q (g s)) = ∑_b margY Q b · H(rowJ Q b)`；
4. 逐行用 `crossEntropy = H + klDiv`（Common `crossEntropy_eq_entropy_add_kl`）换成 KL。

由此得到 plan 指定的三个推论：

* `p3_tax_zero_iff_posterior`：零税 ⇔ 后验在正质量支撑上只依赖步映射（充分统计量），
  由主等式 + V3 `v8_1_3_tax_zero_iff_sufficient` 立即得到；
* `p3_injOn_support_zero_tax`：步映射在**正质量支撑**上单射 ⇒ 零税
  （严格弱于 V3 `v8_1_2_inj_zero_tax` 的全域单射版，无需 `i < k`）；
* `p3_total_zero_iff_each_zero`：整条链的总税为零 ⇔ 每一步税为零
  （望远镜求和 `v8_1_1_telescope` + 逐项非负）。

验收例子（§6）：`S = Fin 2`、`Y = Fin 3`、联合律只把质量放在 `s = 0`，
步映射为常映射：**全域不单射、正质量支撑上单射**，税为零（`p3_example_tax_zero`）。

诚实标注：本文件所有定理均给出完整证明，无未完成证明、无自定义公理、未使用任何
「逃生口」类构造。定理陈述使用**原 V3 定义**，
未新建任何同名替身（公理审计见文末 `#print axioms`）。
-/
import MathlibEnv.V3.Track8_TransformChain
import MathlibEnv.V4.Core

open Finset
open scoped BigOperators
open Classical

set_option linter.unusedSectionVars false

namespace MathlibEnv.V4

noncomputable section

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {Y : Type*} [Fintype Y] [DecidableEq Y]

open MathlibEnv.V3.Track8

/-! ## 1. 基础：转置联合律与条件熵的行分解 -/

/-- 转置：`P : Y → S → ℝ` 的联合律转置仍为联合律（第一坐标 `S`，第二坐标 `Y`）。 -/
theorem transpose_isJointPMF {P : Y → S → ℝ} (hP : IsJointPMF P) :
    IsJointPMF (fun s y => P y s) where
  nonneg s y := hP.nonneg y s
  sum_eq_one := by
    rw [Finset.sum_comm]
    exact hP.sum_eq_one

/-- 条件熵的行分解（转置形式）：`H(Y | S) = ∑_s margY P s · H(rowJ P s)`。 -/
theorem condEntropy_transpose_eq_sum_mul_entropy {P : Y → S → ℝ} (hP : IsJointPMF P) :
    condEntropy (fun s y => P y s) = ∑ s, margY P s * entropy (rowJ P s) := by
  have h := MathlibEnv.Entropy.condEntropy_eq_sum_mul_entropy (transpose_isJointPMF hP)
  -- `h` 的右端是 `∑_s (∑_y P y s) * H(P(·|s))`（β-展开后与 `margY`/`rowJ` 定义式相同）
  refine Eq.trans h (Finset.sum_congr rfl fun s _ => ?_)
  show (∑ y : Y, P y s) * entropy (fun y => P y s / (∑ y' : Y, P y' s))
      = margY P s * entropy (rowJ P s)
  rfl

/-- 混合交叉熵恒等式（逐行）：`margY P s · H(rowJ P s, q) = −∑_y P y s · log₂ q y`。
零质量行的两侧同时为 `0`（`rowJ P s` 是全零向量，`P · s ≡ 0`），故无需额外前提。 -/
theorem margY_mul_crossEntropy_rowJ {P : Y → S → ℝ} (hP : IsJointPMF P) (s : S)
    (q : Y → ℝ) :
    margY P s * crossEntropy (rowJ P s) q = -∑ y, P y s * Real.logb 2 (q y) := by
  by_cases hm : margY P s = 0
  · have hzero : ∀ y, P y s = 0 := fun y =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hP.nonneg z s)).mp hm y (Finset.mem_univ y)
    simp [crossEntropy, rowJ, hm, hzero]
  · have hpt : ∀ y, margY P s * ((P y s / margY P s) * Real.logb 2 (q y))
        = P y s * Real.logb 2 (q y) := by
      intro y
      field_simp
    calc margY P s * crossEntropy (rowJ P s) q
        = margY P s * (-∑ y, (P y s / margY P s) * Real.logb 2 (q y)) := by
          rfl
      _ = -(∑ y, margY P s * ((P y s / margY P s) * Real.logb 2 (q y))) := by
          rw [mul_neg, Finset.mul_sum]
      _ = -∑ y, P y s * Real.logb 2 (q y) := by
          congr 1
          exact Finset.sum_congr rfl fun y _ => hpt y

/-! ## 2. 纤维重排：`pushJ` 的纤维求和 -/

/-- 固定 `y` 的纤维重排：`∑_b pushJ P g y b · L b y = ∑_s P y s · L (g s) y`。 -/
theorem fiber_reindex_y (P : Y → S → ℝ) (g : S → S) (L : S → Y → ℝ) (y : Y) :
    ∑ b, pushJ P g y b * L b y = ∑ s, P y s * L (g s) y := by
  have hstep : ∀ b, pushJ P g y b * L b y
      = ∑ s, if g s = b then P y s * L b y else 0 := by
    intro b
    rw [pushJ_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : g s = b
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, zero_mul]
  calc ∑ b, pushJ P g y b * L b y
      = ∑ b, ∑ s, (if g s = b then P y s * L b y else 0) :=
        Finset.sum_congr rfl fun b _ => hstep b
    _ = ∑ s, ∑ b, (if g s = b then P y s * L b y else 0) := Finset.sum_comm
    _ = ∑ s, P y s * L (g s) y := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_ite_eq]
        simp

/-- 纤维重排（对 `y` 也求和）：把 `Q = pushJ P g` 的“整体和”还原为 `P` 的“纤维和”。 -/
theorem fiber_reindex (P : Y → S → ℝ) (g : S → S) (L : S → Y → ℝ) :
    (∑ b, ∑ y, pushJ P g y b * L b y) = ∑ s, ∑ y, P y s * L (g s) y := by
  calc ∑ b, ∑ y, pushJ P g y b * L b y
      = ∑ y, ∑ b, pushJ P g y b * L b y := Finset.sum_comm
    _ = ∑ y, ∑ s, P y s * L (g s) y :=
        Finset.sum_congr rfl fun y _ => fiber_reindex_y P g L y
    _ = ∑ s, ∑ y, P y s * L (g s) y := Finset.sum_comm

/-! ## 3. 核心：混合交叉熵恒等式（纤维分组，消去交叉项） -/

/-- **P3 核心引理（纤维混合交叉熵恒等式）**：
对联合律 `P : Y → S → ℝ` 与确定性映射 `g : S → S`，令 `Q = pushJ P g`，则

`∑_s margY P s · H(rowJ P s, rowJ Q (g s)) = ∑_b margY Q b · H(rowJ Q b)`。

直观：左边是“先用 `P` 的行加权、再用推前后的行做交叉熵”；按 `g` 的纤维分组后，
每个纤维内的行混合恰好给出 `Q` 在像点的行，交叉项全部抵消。 -/
theorem crossEntropy_mix_pushJ {P : Y → S → ℝ} (hP : IsJointPMF P) (g : S → S) :
    (∑ s, margY P s * crossEntropy (rowJ P s) (rowJ (pushJ P g) (g s)))
      = ∑ b, margY (pushJ P g) b * entropy (rowJ (pushJ P g) b) := by
  have hP' : IsJointPMF (pushJ P g) := pushJ_isJointPMF hP g
  have hL : ∀ s, margY P s * crossEntropy (rowJ P s) (rowJ (pushJ P g) (g s))
      = -∑ y, P y s * Real.logb 2 (rowJ (pushJ P g) (g s) y) :=
    fun s => margY_mul_crossEntropy_rowJ hP s (rowJ (pushJ P g) (g s))
  have hR : ∀ b, margY (pushJ P g) b * entropy (rowJ (pushJ P g) b)
      = -∑ y, pushJ P g y b * Real.logb 2 (rowJ (pushJ P g) b y) := by
    intro b
    have h := margY_mul_crossEntropy_rowJ hP' b (rowJ (pushJ P g) b)
    simpa only [entropy, crossEntropy] using h
  calc ∑ s, margY P s * crossEntropy (rowJ P s) (rowJ (pushJ P g) (g s))
      = ∑ s, (-∑ y, P y s * Real.logb 2 (rowJ (pushJ P g) (g s) y)) :=
        Finset.sum_congr rfl fun s _ => hL s
    _ = -(∑ s, ∑ y, P y s * Real.logb 2 (rowJ (pushJ P g) (g s) y)) := by
        rw [Finset.sum_neg_distrib]
    _ = -(∑ b, ∑ y, pushJ P g y b * Real.logb 2 (rowJ (pushJ P g) b y)) := by
        rw [← fiber_reindex P g (fun b y => Real.logb 2 (rowJ (pushJ P g) b y))]
    _ = ∑ b, (-∑ y, pushJ P g y b * Real.logb 2 (rowJ (pushJ P g) b y)) := by
        rw [Finset.sum_neg_distrib]
    _ = ∑ b, margY (pushJ P g) b * entropy (rowJ (pushJ P g) b) :=
        Finset.sum_congr rfl fun b _ => (hR b).symm

/-! ## 4. 主等式：`taxJ = cmiJ` -/

/-- 第一步：税 = 条件熵差（`taxJ = H(Y|T_i(S)) − H(Y|S)`），只用
`mutualInfo = H(Y) − H(Y|·)`（V3 `mutualInfo_eq_entropy_margX_sub_condT`）与
`margX_pushJ`（推前不改 `Y`-边缘）。`J` 的边缘方向为 `Y → S → ℝ`，条件熵取转置形式。 -/
theorem taxJ_eq_condEntropy_gap {k : ℕ} (J : Y → S → ℝ) (hJ : IsJointPMF J)
    (T : Fin k → S → S) (i : ℕ) :
    taxJ J T i
      = condEntropy (fun s y => pushJ J (chain T (i + 1)) y s)
        - condEntropy (fun s y => pushJ J (chain T i) y s) := by
  have hP : IsJointPMF (pushJ J (chain T i)) := pushJ_isJointPMF hJ (chain T i)
  have hQ : IsJointPMF (pushJ J (chain T (i + 1))) := pushJ_isJointPMF hJ (chain T (i + 1))
  have h1 := mutualInfo_eq_entropy_margX_sub_condT hP
  have h2 := mutualInfo_eq_entropy_margX_sub_condT hQ
  have hmx : margX (pushJ J (chain T (i + 1))) = margX (pushJ J (chain T i)) := by
    rw [chain_succ, pushJ_comp]
    exact margX_pushJ (pushJ J (chain T i)) (step T i)
  unfold taxJ infoJ
  rw [h1, h2, hmx]
  ring

/-- **P3 主定理：两种税相等** `taxJ J T i = cmiJ J T i`
（香农信息税 = 加权 KL 形式条件互信息），绑定 V3 原定义 `taxJ`、`cmiJ`。 -/
theorem p3_taxJ_eq_cmiJ {k : ℕ} (J : Y → S → ℝ) (hJ : IsJointPMF J) (T : Fin k → S → S)
    (i : ℕ) : taxJ J T i = cmiJ J T i := by
  have hP : IsJointPMF (pushJ J (chain T i)) := pushJ_isJointPMF hJ (chain T i)
  have hQ : IsJointPMF (pushJ (pushJ J (chain T i)) (step T i)) :=
    pushJ_isJointPMF hP (step T i)
  have hchain : pushJ J (chain T (i + 1)) = pushJ (pushJ J (chain T i)) (step T i) := by
    rw [chain_succ, pushJ_comp]
  have hgap := taxJ_eq_condEntropy_gap J hJ T i
  have hCP : condEntropy (fun s y => pushJ J (chain T i) y s)
      = ∑ s, margY (pushJ J (chain T i)) s * entropy (rowJ (pushJ J (chain T i)) s) :=
    condEntropy_transpose_eq_sum_mul_entropy hP
  have hCQ : condEntropy (fun s y => pushJ J (chain T (i + 1)) y s)
      = ∑ b, margY (pushJ (pushJ J (chain T i)) (step T i)) b *
          entropy (rowJ (pushJ (pushJ J (chain T i)) (step T i)) b) := by
    rw [hchain]
    exact condEntropy_transpose_eq_sum_mul_entropy hQ
  have hmix := crossEntropy_mix_pushJ hP (step T i)
  have hkl : ∀ s, margY (pushJ J (chain T i)) s *
        crossEntropy (rowJ (pushJ J (chain T i)) s)
          (rowJ (pushJ (pushJ J (chain T i)) (step T i)) (step T i s))
      - margY (pushJ J (chain T i)) s * entropy (rowJ (pushJ J (chain T i)) s)
      = margY (pushJ J (chain T i)) s *
        klDiv (rowJ (pushJ J (chain T i)) s)
          (rowJ (pushJ (pushJ J (chain T i)) (step T i)) (step T i s)) := by
    intro s
    have hqpos : ∀ y, rowJ (pushJ J (chain T i)) s y ≠ 0 →
        0 < rowJ (pushJ (pushJ J (chain T i)) (step T i)) (step T i s) y := by
      intro y hy
      by_cases hs : margY (pushJ J (chain T i)) s = 0
      · exfalso
        exact hy (by simp [rowJ, hs])
      · exact rowJ_pushJ_pos hP (lt_of_le_of_ne (margY_nonneg hP s) (Ne.symm hs)) hy
    have hce := crossEntropy_eq_entropy_add_kl
      (rowJ (pushJ J (chain T i)) s)
      (rowJ (pushJ (pushJ J (chain T i)) (step T i)) (step T i s)) hqpos
    rw [hce]
    ring
  have hmain : taxJ J T i = ∑ s, margY (pushJ J (chain T i)) s *
      klDiv (rowJ (pushJ J (chain T i)) s)
        (rowJ (pushJ (pushJ J (chain T i)) (step T i)) (step T i s)) := by
    calc taxJ J T i
        = condEntropy (fun s y => pushJ J (chain T (i + 1)) y s)
            - condEntropy (fun s y => pushJ J (chain T i) y s) := hgap
      _ = (∑ b, margY (pushJ (pushJ J (chain T i)) (step T i)) b *
              entropy (rowJ (pushJ (pushJ J (chain T i)) (step T i)) b))
            - ∑ s, margY (pushJ J (chain T i)) s *
                entropy (rowJ (pushJ J (chain T i)) s) := by
          rw [hCQ, hCP]
      _ = (∑ s, margY (pushJ J (chain T i)) s *
              crossEntropy (rowJ (pushJ J (chain T i)) s)
                (rowJ (pushJ (pushJ J (chain T i)) (step T i)) (step T i s)))
            - ∑ s, margY (pushJ J (chain T i)) s *
                entropy (rowJ (pushJ J (chain T i)) s) := by
          rw [← hmix]
      _ = ∑ s, margY (pushJ J (chain T i)) s *
            klDiv (rowJ (pushJ J (chain T i)) s)
              (rowJ (pushJ (pushJ J (chain T i)) (step T i)) (step T i s)) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun s _ => hkl s
  simpa [cmiJ] using hmain

/-- `cmiJ ≥ 0`（对原定义重述 V3 `v8_1_3_cmi_nonneg`，供 P3 接口使用）。 -/
theorem p3_cmiJ_nonneg {k : ℕ} (J : Y → S → ℝ) (hJ : IsJointPMF J) (T : Fin k → S → S)
    (i : ℕ) : 0 ≤ cmiJ J T i :=
  v8_1_3_cmi_nonneg J hJ T i

/-- 每步税非负（由主等式 `taxJ = cmiJ` 与 `cmiJ ≥ 0` 得到）。 -/
theorem p3_taxJ_nonneg {k : ℕ} (J : Y → S → ℝ) (hJ : IsJointPMF J) (T : Fin k → S → S)
    (i : ℕ) : 0 ≤ taxJ J T i := by
  rw [p3_taxJ_eq_cmiJ J hJ T i]
  exact v8_1_3_cmi_nonneg J hJ T i

/-! ## 5. 三个推论 -/

/-- **P3①：零税 ⇔ 后验只依赖步映射（充分统计量，在正质量支撑上）**。
由主等式 `taxJ = cmiJ` 与 V3 `v8_1_3_tax_zero_iff_sufficient` 直接得到。 -/
theorem p3_tax_zero_iff_posterior {k : ℕ} (J : Y → S → ℝ) (hJ : IsJointPMF J)
    (T : Fin k → S → S) (i : ℕ) :
    taxJ J T i = 0 ↔ ∀ s₁ s₂ : S,
      0 < margY (pushJ J (chain T i)) s₁ →
      0 < margY (pushJ J (chain T i)) s₂ →
      step T i s₁ = step T i s₂ →
      SameRow (pushJ J (chain T i)) s₁ s₂ := by
  rw [p3_taxJ_eq_cmiJ J hJ T i]
  exact v8_1_3_tax_zero_iff_sufficient J hJ T i

/-- **P3②：步映射在正质量支撑上单射 ⇒ 零税**。
注意这是**支撑上**的单射（V3 只有全域单射版 `v8_1_2_inj_zero_tax`），
零质量点上的行为不影响结论，也不要求 `i < k`。 -/
theorem p3_injOn_support_zero_tax {k : ℕ} (J : Y → S → ℝ) (hJ : IsJointPMF J)
    (T : Fin k → S → S) (i : ℕ)
    (hinj : ∀ s₁ s₂ : S, 0 < margY (pushJ J (chain T i)) s₁ →
      0 < margY (pushJ J (chain T i)) s₂ →
      step T i s₁ = step T i s₂ → s₁ = s₂) :
    taxJ J T i = 0 := by
  rw [p3_tax_zero_iff_posterior J hJ T i]
  intro s₁ s₂ h1 h2 hg
  rw [hinj s₁ s₂ h1 h2 hg]
  intro y
  rfl

/-- **P3③：整条链的总税为零 ⇔ 每一步税为零**
（望远镜求和 `v8_1_1_telescope` + 逐项非负 `p3_taxJ_nonneg`）。 -/
theorem p3_total_zero_iff_each_zero {k : ℕ} (J : Y → S → ℝ) (hJ : IsJointPMF J)
    (T : Fin k → S → S) :
    infoJ J T 0 - infoJ J T k = 0 ↔ ∀ i < k, taxJ J T i = 0 := by
  constructor
  · intro htot
    have hsum : ∑ i ∈ Finset.range k, taxJ J T i = 0 := by
      rw [← v8_1_1_telescope]
      exact htot
    have hnn : ∀ i ∈ Finset.range k, 0 ≤ taxJ J T i := fun i _ => p3_taxJ_nonneg J hJ T i
    intro i hi
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum i (Finset.mem_range.mpr hi)
  · intro h
    rw [v8_1_1_telescope]
    exact Finset.sum_eq_zero fun i hi => h i (Finset.mem_range.mp hi)

/-! ## 6. 验收例子：全域不单射、支撑上单射 ⇒ 零税

`S = Fin 2`，`Y = Fin 3`，联合律把全部质量放在 `s = 0`（分布 `(1/2, 1/3, 1/6)`），
步映射 `T : Fin 2 → Fin 2` 是常映射（取值 `0`）。于是：
* `T` **全域不单射**（`0` 与 `1` 的像相同）；
* `T` 在正质量支撑 `{s | margY P s > 0} = {0}` 上**单射**；
* 结论 `taxJ exJ exT 0 = 0`（由 `p3_injOn_support_zero_tax` 得到，检验该引理非空）。 -/

/-- 例子联合律：`S = Fin 2`、`Y = Fin 3`，质量只在 `s = 0`，分布 `(1/2, 1/3, 1/6)`。 -/
def exJ (y : Fin 3) (s : Fin 2) : ℝ :=
  if s.val = 0 then (if y.val = 0 then 1 / 2 else if y.val = 1 then 1 / 3 else 1 / 6) else 0

/-- 例子步映射（`k = 1`）：`S = Fin 2` 上的常映射，全域不单射。 -/
def exT : Fin 1 → Fin 2 → Fin 2 := fun _ _ => 0

theorem exJ_isJointPMF : IsJointPMF exJ := by
  constructor
  · intro y s
    unfold exJ
    split_ifs <;> norm_num
  · rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_two]
    norm_num [exJ]

theorem exJ_margY_zero : margY exJ (0 : Fin 2) = 1 := by
  rw [show margY exJ (0 : Fin 2) = ∑ y : Fin 3, exJ y 0 from rfl, Fin.sum_univ_three]
  norm_num [exJ]

theorem exJ_margY_one : margY exJ (1 : Fin 2) = 0 := by
  rw [show margY exJ (1 : Fin 2) = ∑ y : Fin 3, exJ y 1 from rfl, Fin.sum_univ_three]
  norm_num [exJ]

/-- 第 `0` 步的推前与 `exJ` 相同（因为质量只在不动点 `s = 0`）。 -/
theorem pushJ_chain_exT : pushJ exJ (chain exT 0) = exJ := by
  funext y s
  rw [chain_zero, pushJ_apply]
  simp only [id_eq]
  rw [Finset.sum_ite_eq']
  simp

/-- 步映射在正质量支撑上单射。 -/
theorem exT_injOn_support :
    ∀ s₁ s₂ : Fin 2, 0 < margY (pushJ exJ (chain exT 0)) s₁ →
      0 < margY (pushJ exJ (chain exT 0)) s₂ →
      step exT 0 s₁ = step exT 0 s₂ → s₁ = s₂ := by
  intro s₁ s₂ h1 h2 _
  rw [pushJ_chain_exT] at h1 h2
  fin_cases s₁ <;> fin_cases s₂ <;>
    simp_all [exJ_margY_zero, exJ_margY_one]

/-- 步映射全域不单射。 -/
theorem exT_not_injective : ¬ Function.Injective (exT (0 : Fin 1)) := by
  intro hinj
  have h : exT (0 : Fin 1) 0 = exT (0 : Fin 1) 1 := rfl
  have h' : (0 : Fin 2) = 1 := hinj h
  exact absurd h' (by decide)

/-- 验收例子：全域不单射 ∧ 支撑上单射 ∧ 零税。 -/
theorem p3_example_global_noninj_support_inj :
    ¬ Function.Injective (exT (0 : Fin 1)) ∧
      (∀ s₁ s₂ : Fin 2, 0 < margY (pushJ exJ (chain exT 0)) s₁ →
        0 < margY (pushJ exJ (chain exT 0)) s₂ →
        step exT 0 s₁ = step exT 0 s₂ → s₁ = s₂) ∧
      taxJ exJ exT 0 = 0 := by
  refine ⟨exT_not_injective, exT_injOn_support, ?_⟩
  exact p3_injOn_support_zero_tax exJ exJ_isJointPMF exT 0 exT_injOn_support

/-- 例子结论单独成题：该步税为零。 -/
theorem p3_example_tax_zero : taxJ exJ exT 0 = 0 :=
  p3_injOn_support_zero_tax exJ exJ_isJointPMF exT 0 exT_injOn_support

/-- 常映射 `fun _ => 0` 的推前不改变 `exJ`（质量只在不动点 `s = 0`）。 -/
theorem pushJ_const_zero_exJ : pushJ exJ (fun _ : Fin 2 => (0 : Fin 2)) = exJ := by
  funext y s
  rw [pushJ_apply, Fin.sum_univ_two]
  fin_cases y <;> fin_cases s <;> norm_num [exJ]

/-- 例子第 `1` 层的累积链就是常映射：`chain exT 1 = step exT 0 ∘ chain exT 0 = fun _ => 0`。 -/
theorem chain_exT_one : chain exT 1 = fun _ : Fin 2 => (0 : Fin 2) := by
  rw [chain_succ, chain_zero]
  funext x
  rfl

/-- 例子结论的**独立直接验证**（不经过 `p3_injOn_support_zero_tax`）：
两层的推前分布都与 `exJ` 相同，故两层互信息相等、税为零。 -/
theorem p3_example_tax_zero_direct : taxJ exJ exT 0 = 0 := by
  have h0 : pushJ exJ (chain exT 0) = exJ := pushJ_chain_exT
  have h1 : pushJ exJ (chain exT 1) = exJ := by
    rw [chain_exT_one]
    exact pushJ_const_zero_exJ
  unfold taxJ infoJ
  show mutualInfo (pushJ exJ (chain exT 0)) - mutualInfo (pushJ exJ (chain exT 1)) = 0
  rw [h0, h1]
  ring

end

end MathlibEnv.V4

/-! ## 7. 公理审计 -/

#print axioms MathlibEnv.V4.p3_taxJ_eq_cmiJ
#print axioms MathlibEnv.V4.p3_tax_zero_iff_posterior
#print axioms MathlibEnv.V4.p3_injOn_support_zero_tax
#print axioms MathlibEnv.V4.p3_total_zero_iff_each_zero
#print axioms MathlibEnv.V4.p3_example_global_noninj_support_inj
#print axioms MathlibEnv.V4.crossEntropy_mix_pushJ
#print axioms MathlibEnv.V4.taxJ_eq_condEntropy_gap
#print axioms MathlibEnv.V4.p3_example_tax_zero_direct
