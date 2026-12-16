/-
# Track 1: 差异边代数、覆盖次模性与割锥 ℓ₁ 嵌入

本文件是 plan_v3「试验场 1」的机检实现（namespace `MathlibEnv.V3.Track1`）。
核心对象：有限线序类型 `ι`（题面为 `Fin n`）上的有序差异边 `edgeOf`、测试族覆盖
`coveredEdges`、非负加权覆盖代价 `covWeight`，以及概率权 `wP`、区分指示 `DA`、
割度量 `cutDist` 与 ℓ₁ 等距嵌入 `phi`。

定理编号 ↔ 定理名 ↔ 一句话数学内容：
- V1.1 `v1_1_cover_monotone`：`A ⊆ B → covWeight T w A ≤ covWeight T w B`（非负权）。
- V1.1 `v1_1_cover_submodular`：`A ⊆ B → Δ(k|B) ≤ Δ(k|A)`（覆盖函数次模）。
- V1.1 `v1_1_redundancy_iff`：正权下新增边集为空 ⟺ 边际增量为 0。
- V1.2 `v1_2_weight_bridge`：把无序差异边的 `2 P i P j` 权桥到有序对的区分指示求和。
- V1.2 `v1_2_covWeight_eq`：`covWeight T wP A = ∑ i ∑ j P i P j 1[∃ k∈A, T k i ≠ T k j]`。
- V1.2 `v1_2_cover_monotone` / `v1_2_cover_submodular`：概率赋权覆盖（逻辑熵）继承
  V1.1 的单调性与次模性；`v1_2_logicEntropy_monotone` / `v1_2_logicEntropy_submodular`
  为 `logicEntropy` 定义级包装。
- V1.2 `v1_2_strict_delta_iff`：**严格次模性判据**——`delta > 0` ⟺ 存在一对被 `T k`
  区分、不被 `A` 中任何测试区分、且 `P i * P j > 0` 的点对（"新增边集中有正权边"）。
- V1.2 `v1_2_strict_of_fullsupport`：满支撑 `P` 下 `T k` 非常数 ⇒ `0 < delta T (wP P) k ∅`
  （严格次模性最自然的非空真实例）。
- V1.3 `v1_3_ultrametric`：区分指示 `DA` 满足强超度量不等式，故 `v1_3_triangle` 三角不等式。
- V1.3 `v1_3_C5_tolerance_not_transitive`：C5 相邻容差**非传递**（`0~1`、`1~2` 但 `0≁2`），
  即容差关系真包含于其传递闭包（`τ ⊊ τ*`）——这是"非传递容差"的正确数学内容。
- V1.3 `v1_3_C5_indicator_not_metric`：`DC5 0 2 = 0` 而 `0 ≠ 2`，说明 `DC5` 只是"相容
  指示"而非度量：相异点对上可以取零距离。
- V1.3 `v1_3_C5_triangle_failure`：上述容差指示 `DC5` 打破三角不等式：
  `DC5 0 4 = 1 > 0 + 0 = DC5 0 2 + DC5 2 4`。
- V1.4 `v1_4_cutDist_eq_l1`：`cutDist T α x y = ∑ k, |φ x k - φ y k|`（非负权 α），
  即割度量到 ℓ₁ 的等距嵌入。
- V1.4 `v1_4_cutDist_self` / `v1_4_cutDist_comm` / `v1_4_cutDist_triangle`：伪度量三性质。

口径说明（重要）：`DA` = **区分指示**（0-层是"被 `A` 中全部测试同等对待"的等价关系
⇒ 强超度量与三角不等式成立）；`DC5` = C5 上的**相邻/相容指示**（0-层不是等价关系
⇒ 三角不等式失败）。两者是不同的对象，本文件严格区分，未混为一谈。**并注意**：若改用
C5 图上的**最短链长度量**（path metric：`d(0,4) = 1`，`d(0,2) = d(2,4) = 2`，故
`1 ≤ 2 + 2`），三角不等式是成立的；因此本文件的反例针对的是"容差指示（indicator）"，
**不是**"容差图上的路径度量"，二者不可混用。

口径说明（V1.2 严格性）：题面 V1.2 标题中的"严格次模性"**不是无条件的**——若 `T k`
相对 `A` 没有新增区分（`edgeOf (T k) ⊆ coveredEdges T A`），则增量为 0，故一般形式只能是
弱次模 `≤`。因此本文件以**判据形式**兑现"严格"：`v1_2_strict_delta_iff`
（`delta > 0 ↔ 存在正权新区分对`）+ 满支撑推论 `v1_2_strict_of_fullsupport`。
-/
import Mathlib
import MathlibEnv.Common

open Finset
open scoped BigOperators

namespace MathlibEnv.V3.Track1

noncomputable section

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ## 0. 定义 -/

/-- 有序差异边集：`i < j` 且测试 `t` 在 `i`、`j` 两点取值不同。 -/
def edgeOf (t : ι → Bool) : Finset (ι × ι) :=
  Finset.univ.filter (fun p : ι × ι => p.1 < p.2 ∧ t p.1 ≠ t p.2)

/-- 测试族 `T` 在测试集 `A` 上覆盖的差异边之并。 -/
def coveredEdges (T : κ → ι → Bool) (A : Finset κ) : Finset (ι × ι) :=
  A.biUnion (fun k => edgeOf (T k))

/-- 非负加权覆盖代价：`covWeight T w A = ∑ p ∈ coveredEdges T A, w p`。 -/
def covWeight (T : κ → ι → Bool) (w : ι × ι → ℝ) (A : Finset κ) : ℝ :=
  ∑ p ∈ coveredEdges T A, w p

/-- 新增测试 `k` 相对于测试集 `A` 的边际增量 `Δ(k|A)`。 -/
def delta (T : κ → ι → Bool) (w : ι × ι → ℝ) (k : κ) (A : Finset κ) : ℝ :=
  covWeight T w (insert k A) - covWeight T w A

/-- 有序对概率权：`wP P (i,j) = 2 * P i * P j`。 -/
def wP (P : ι → ℝ) : ι × ι → ℝ := fun p => 2 * P p.1 * P p.2

/-- 概率赋权覆盖（"逻辑熵"）：`logicEntropy T P A = covWeight T (wP P) A`。 -/
def logicEntropy (T : κ → ι → Bool) (P : ι → ℝ) (A : Finset κ) : ℝ :=
  covWeight T (wP P) A

/-- 测试族 `A` 诱导的区分指示（0/1）：`x`、`y` 被 `A` 中某个测试区分则为 1。 -/
def DA (T : κ → ι → Bool) (A : Finset κ) (x y : ι) : ℝ :=
  if ∃ k ∈ A, T k x ≠ T k y then 1 else 0

/-- 加权测试特征：`φ x k = α k`（当 `T k x` 为真）否则 `0`。 -/
def phi (T : κ → ι → Bool) (α : κ → ℝ) (x : ι) (k : κ) : ℝ :=
  if T k x then α k else 0

/-- 割度量：`cutDist T α x y = ∑ k, α k * 1[T k x ≠ T k y]`。 -/
def cutDist (T : κ → ι → Bool) (α : κ → ℝ) (x y : ι) : ℝ :=
  ∑ k, α k * (if T k x ≠ T k y then 1 else 0)

/-! ## 1. V1.1 差异边覆盖的单调性、次模性与冗余刻画 -/

private theorem mem_edgeOf (t : ι → Bool) (p : ι × ι) :
    p ∈ edgeOf t ↔ p.1 < p.2 ∧ t p.1 ≠ t p.2 := by
  simp [edgeOf]

private theorem mem_coveredEdges (T : κ → ι → Bool) (A : Finset κ) (p : ι × ι) :
    p ∈ coveredEdges T A ↔ ∃ k ∈ A, p ∈ edgeOf (T k) := by
  simp [coveredEdges]

private theorem coveredEdges_mono (T : κ → ι → Bool) {A B : Finset κ} (h : A ⊆ B) :
    coveredEdges T A ⊆ coveredEdges T B := by
  intro p hp
  rw [mem_coveredEdges] at hp
  rw [mem_coveredEdges]
  obtain ⟨k, hkA, hkp⟩ := hp
  exact ⟨k, h hkA, hkp⟩

/-- V1.1①（单调性）：测试集扩大时非负加权覆盖代价不减。 -/
theorem v1_1_cover_monotone (T : κ → ι → Bool) (w : ι × ι → ℝ)
    (hw : ∀ p, 0 ≤ w p) (A B : Finset κ) (hAB : A ⊆ B) :
    covWeight T w A ≤ covWeight T w B := by
  unfold covWeight
  exact Finset.sum_le_sum_of_subset_of_nonneg (coveredEdges_mono T hAB) (fun p _ _ => hw p)

private theorem coveredEdges_insert (T : κ → ι → Bool) (k : κ) (A : Finset κ) :
    coveredEdges T (insert k A) = edgeOf (T k) ∪ coveredEdges T A := by
  simp [coveredEdges]

private theorem covWeight_insert_eq_add (T : κ → ι → Bool) (w : ι × ι → ℝ) (k : κ)
    (A : Finset κ) :
    covWeight T w (insert k A)
      = covWeight T w A + ∑ p ∈ edgeOf (T k) \ coveredEdges T A, w p := by
  unfold covWeight
  rw [coveredEdges_insert]
  have hsub : coveredEdges T A ⊆ edgeOf (T k) ∪ coveredEdges T A := by
    intro p hp
    exact Finset.mem_union.mpr (Or.inr hp)
  have h := Finset.sum_sdiff (s₁ := coveredEdges T A)
    (s₂ := edgeOf (T k) ∪ coveredEdges T A) (f := w) hsub
  have hdiff : (edgeOf (T k) ∪ coveredEdges T A) \ coveredEdges T A
      = edgeOf (T k) \ coveredEdges T A := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [hdiff] at h
  linarith

private theorem delta_eq_sum (T : κ → ι → Bool) (w : ι × ι → ℝ) (k : κ) (A : Finset κ) :
    delta T w k A = ∑ p ∈ edgeOf (T k) \ coveredEdges T A, w p := by
  unfold delta
  rw [covWeight_insert_eq_add]
  ring

/-- V1.1②（次模性）：`A ⊆ B → Δ(k|B) ≤ Δ(k|A)`（非负权覆盖代价是次模集函数）。 -/
theorem v1_1_cover_submodular (T : κ → ι → Bool) (w : ι × ι → ℝ)
    (hw : ∀ p, 0 ≤ w p) (A B : Finset κ) (hAB : A ⊆ B) (k : κ) :
    delta T w k B ≤ delta T w k A := by
  rw [delta_eq_sum, delta_eq_sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [Finset.mem_sdiff] at hp ⊢
    exact ⟨hp.1, fun hc => hp.2 (coveredEdges_mono T hAB hc)⟩
  · intro p _ _
    exact hw p

/-- V1.1③（冗余刻画）：正权下"新增边集为空"⟺"边际增量为 0"。 -/
theorem v1_1_redundancy_iff (T : κ → ι → Bool) (w : ι × ι → ℝ)
    (hwpos : ∀ p, 0 < w p) (A : Finset κ) (k : κ) :
    edgeOf (T k) \ coveredEdges T A = ∅ ↔ delta T w k A = 0 := by
  rw [delta_eq_sum]
  constructor
  · intro h
    rw [h]
    simp
  · intro h
    by_contra hne
    have hpos : 0 < ∑ p ∈ edgeOf (T k) \ coveredEdges T A, w p :=
      Finset.sum_pos (fun p _ => hwpos p) (Finset.nonempty_iff_ne_empty.mpr hne)
    linarith

/-! ## 2. V1.2 概率赋权（逻辑熵）与无序边 / 有序对桥引理 -/

/-! ### 2.1 与具体测试无关的求和工具 -/

/-- 若 `E` 中元素都满足 `p.1 < p.2`，则 `E` 与其 `Prod.swap` 镜像不交。 -/
private theorem disjoint_image_swap_of_lt (E : Finset (ι × ι))
    (hE : ∀ p ∈ E, p.1 < p.2) : Disjoint E (E.image Prod.swap) := by
  rw [Finset.disjoint_left]
  intro p hpE hpI
  simp only [Finset.mem_image] at hpI
  obtain ⟨q, hqE, hqp⟩ := hpI
  have h1 : p.1 = q.2 := by rw [← hqp]; rfl
  have h2 : p.2 = q.1 := by rw [← hqp]; rfl
  have hp21 : p.2 < p.1 := by
    rw [h2, h1]
    exact hE q hqE
  exact lt_asymm (hE p hpE) hp21

/-- `E ∪ swap(E)` 上的加权和等于 `E` 上加权和的 2 倍（权对称、`E` 与镜像不交）。 -/
private theorem two_mul_sum_image_swap (E : Finset (ι × ι)) (P : ι → ℝ)
    (hdisj : Disjoint E (E.image Prod.swap)) :
    ∑ p ∈ E ∪ E.image Prod.swap, P p.1 * P p.2
      = 2 * ∑ p ∈ E, P p.1 * P p.2 := by
  rw [Finset.sum_union hdisj]
  rw [Finset.sum_image (fun x _ y _ hxy => Prod.swap_injective hxy)]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  show P p.1 * P p.2 + P p.2 * P p.1 = 2 * (P p.1 * P p.2)
  ring

/-! ### 2.2 一般对称谓词的桥引理（对 `t` 与覆盖谓词各实例化一次） -/

section GenericBridge

variable {r : ι → ι → Prop} [DecidableRel r]

private theorem sum_ite_eq_sum_filter_gen (P : ι → ℝ) :
    ∑ i, ∑ j, P i * P j * (if r i j then (1 : ℝ) else 0)
      = ∑ i, ∑ j ∈ (Finset.univ.filter (fun j => r i j)), P i * P j := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : r i j
  · simp [h]
  · simp [h]

private theorem sum_filter_double_eq_sum_filter_prod_gen (P : ι → ℝ) :
    (∑ i, ∑ j ∈ (Finset.univ.filter (fun j => r i j)), P i * P j)
      = ∑ p ∈ (Finset.univ : Finset (ι × ι)).filter (fun p => r p.1 p.2),
          P p.1 * P p.2 := by
  conv_rhs =>
    rw [← Finset.univ_product_univ, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_filter]

private theorem filter_eq_union_swap_gen (hsymm : ∀ i j, r i j → r j i)
    (hirr : ∀ i, ¬ r i i) :
    (Finset.univ : Finset (ι × ι)).filter (fun p => r p.1 p.2)
      = (Finset.univ.filter (fun p : ι × ι => p.1 < p.2 ∧ r p.1 p.2))
        ∪ (Finset.univ.filter (fun p : ι × ι => p.1 < p.2 ∧ r p.1 p.2)).image Prod.swap := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_image]
  constructor
  · intro h
    have hne : p.1 ≠ p.2 := fun hpq => hirr p.1 (hpq.symm ▸ h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨hlt, h⟩
    · refine Or.inr ⟨(p.2, p.1), ⟨hgt, ?_⟩, rfl⟩
      exact hsymm p.1 p.2 h
  · rintro (⟨hlt, h⟩ | ⟨q, ⟨hqlt, hqr⟩, hqp⟩)
    · exact h
    · have h1 : p.1 = q.2 := by rw [← hqp]; rfl
      have h2 : p.2 = q.1 := by rw [← hqp]; rfl
      rw [h1, h2]
      exact hsymm q.1 q.2 hqr

end GenericBridge

/-- V1.2 桥引理（**口径关键**）：`edgeOf` 只收 `i < j` 的无序差异边，而 `wP` 是有序对权；
故把 `2 * ∑ p ∈ edgeOf t, P p.1 * P p.2` 桥到有序对区分指示求和。 -/
theorem v1_2_weight_bridge (t : ι → Bool) (P : ι → ℝ) :
    2 * ∑ p ∈ edgeOf t, P p.1 * P p.2
      = ∑ i, ∑ j, P i * P j * (if t i = t j then 0 else 1) := by
  have hite : (∑ i, ∑ j, P i * P j * (if t i = t j then 0 else 1))
      = ∑ i, ∑ j, P i * P j * (if t i ≠ t j then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : t i = t j <;> simp [h]
  rw [hite]
  rw [sum_ite_eq_sum_filter_gen (r := fun i j => t i ≠ t j) P,
    sum_filter_double_eq_sum_filter_prod_gen (r := fun i j => t i ≠ t j) P,
    filter_eq_union_swap_gen (r := fun i j => t i ≠ t j) (fun i j h => Ne.symm h)
      (fun i h => h rfl)]
  rw [two_mul_sum_image_swap
    (Finset.univ.filter (fun p : ι × ι => p.1 < p.2 ∧ t p.1 ≠ t p.2)) P
    (disjoint_image_swap_of_lt _ (fun p hp => (Finset.mem_filter.mp hp).2.1))]
  rfl

private theorem coveredEdges_eq_filter (T : κ → ι → Bool) (A : Finset κ) :
    coveredEdges T A
      = (Finset.univ : Finset (ι × ι)).filter
          (fun p => p.1 < p.2 ∧ ∃ k ∈ A, T k p.1 ≠ T k p.2) := by
  ext p
  rw [mem_coveredEdges]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hkA, hkp⟩
    rw [mem_edgeOf] at hkp
    exact ⟨hkp.1, k, hkA, hkp.2⟩
  · rintro ⟨hlt, k, hkA, hne⟩
    exact ⟨k, hkA, (mem_edgeOf (T k) p).mpr ⟨hlt, hne⟩⟩

private theorem wP_nonneg (P : ι → ℝ) (hp : IsPMF P) : ∀ p, 0 ≤ wP P p := by
  intro p
  have h1 : 0 ≤ P p.1 := hp.nonneg p.1
  have h2 : 0 ≤ P p.2 := hp.nonneg p.2
  have h12 : 0 ≤ P p.1 * P p.2 := mul_nonneg h1 h2
  unfold wP
  nlinarith

/-- V1.2 主定理：概率赋权的差异边覆盖 = 有序对区分指示的 `P i P j` 求和。 -/
theorem v1_2_covWeight_eq (T : κ → ι → Bool) (P : ι → ℝ) (hp : IsPMF P)
    (A : Finset κ) :
    covWeight T (wP P) A
      = ∑ i, ∑ j, P i * P j * (if ∃ k ∈ A, T k i ≠ T k j then 1 else 0) := by
  have hsplit : covWeight T (wP P) A = 2 * ∑ p ∈ coveredEdges T A, P p.1 * P p.2 := by
    unfold covWeight
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    unfold wP
    ring
  rw [hsplit, coveredEdges_eq_filter]
  rw [sum_ite_eq_sum_filter_gen (r := fun i j => ∃ k ∈ A, T k i ≠ T k j) P,
    sum_filter_double_eq_sum_filter_prod_gen (r := fun i j => ∃ k ∈ A, T k i ≠ T k j) P]
  rw [filter_eq_union_swap_gen (r := fun i j => ∃ k ∈ A, T k i ≠ T k j)
    (fun i j h => by
      obtain ⟨k, hkA, hk⟩ := h
      exact ⟨k, hkA, fun heq => hk heq.symm⟩)
    (fun i h => by
      obtain ⟨k, hkA, hk⟩ := h
      exact hk rfl)]
  rw [two_mul_sum_image_swap
    (Finset.univ.filter (fun p : ι × ι => p.1 < p.2 ∧ ∃ k ∈ A, T k p.1 ≠ T k p.2)) P
    (disjoint_image_swap_of_lt _ (fun p hp => (Finset.mem_filter.mp hp).2.1))]

/-- V1.2 继承 V1.1：概率赋权覆盖关于测试集单调。 -/
theorem v1_2_cover_monotone (T : κ → ι → Bool) (P : ι → ℝ) (hp : IsPMF P)
    (A B : Finset κ) (hAB : A ⊆ B) :
    covWeight T (wP P) A ≤ covWeight T (wP P) B :=
  v1_1_cover_monotone T (wP P) (wP_nonneg P hp) A B hAB

/-- V1.2 继承 V1.1：概率赋权覆盖关于测试集次模。 -/
theorem v1_2_cover_submodular (T : κ → ι → Bool) (P : ι → ℝ) (hp : IsPMF P)
    (A B : Finset κ) (hAB : A ⊆ B) (k : κ) :
    delta T (wP P) k B ≤ delta T (wP P) k A :=
  v1_1_cover_submodular T (wP P) (wP_nonneg P hp) A B hAB k

/-- V1.2：逻辑熵关于测试集单调。 -/
theorem v1_2_logicEntropy_monotone (T : κ → ι → Bool) (P : ι → ℝ) (hp : IsPMF P)
    (A B : Finset κ) (hAB : A ⊆ B) :
    logicEntropy T P A ≤ logicEntropy T P B :=
  v1_2_cover_monotone T P hp A B hAB

/-- V1.2：逻辑熵关于测试集次模（增量在更大集合上更小）。 -/
theorem v1_2_logicEntropy_submodular (T : κ → ι → Bool) (P : ι → ℝ) (hp : IsPMF P)
    (A B : Finset κ) (hAB : A ⊆ B) (k : κ) :
    logicEntropy T P (insert k B) - logicEntropy T P B
      ≤ logicEntropy T P (insert k A) - logicEntropy T P A :=
  v1_2_cover_submodular T P hp A B hAB k

/-! ### 2.3 V1.2 严格次模性：严格增量判据

题面 V1.2 标题中的"严格次模性"**不能无条件成立**：若 `edgeOf (T k) ⊆ coveredEdges T A`
（测试 `k` 相对 `A` 没有新增区分对），则 `delta = 0`。因此本小节交付的是**判据形式**
（`delta > 0` ⟺ 新增边集中存在正权边）与满支撑下的非平凡严格实例。 -/

private theorem wP_pos_iff (P : ι → ℝ) (p : ι × ι) :
    0 < wP P p ↔ 0 < P p.1 * P p.2 := by
  unfold wP
  constructor <;> intro h <;> nlinarith

private theorem strict_delta_aux (T : κ → ι → Bool) (P : ι → ℝ) (hP : IsPMF P)
    (k : κ) (A : Finset κ) :
    0 < delta T (wP P) k A ↔
      ∃ p ∈ edgeOf (T k) \ coveredEdges T A, 0 < P p.1 * P p.2 := by
  rw [delta_eq_sum]
  constructor
  · intro h
    by_contra hcon
    push_neg at hcon
    have hnonpos : ∑ p ∈ edgeOf (T k) \ coveredEdges T A, wP P p ≤ 0 := by
      apply Finset.sum_nonpos
      intro p hp
      have hp' : P p.1 * P p.2 ≤ 0 := hcon p hp
      have hw : wP P p = 2 * P p.1 * P p.2 := rfl
      rw [hw]
      nlinarith
    exact (not_lt.mpr hnonpos) h
  · rintro ⟨p, hp, hpos⟩
    exact Finset.sum_pos' (fun q _ => wP_nonneg P hP q)
      ⟨p, hp, (wP_pos_iff P p).mpr hpos⟩

/-- V1.2（**严格次模性判据**，兑现题面"严格"）：逻辑熵在加入测试 `k` 时严格增加，
当且仅当存在一对点：被 `T k` 区分、不被 `A` 中任何测试区分，且该点对有正概率质量
`P i * P j > 0`。等价地，"新增边集"中存在正权边。（`i ≠ j` 由 `T k i ≠ T k j` 自动
成立，保留以贴合直觉。） -/
theorem v1_2_strict_delta_iff (T : κ → ι → Bool) (P : ι → ℝ) (hP : IsPMF P)
    (k : κ) (A : Finset κ) :
    0 < delta T (wP P) k A ↔
      ∃ i j : ι, i ≠ j ∧ 0 < P i * P j ∧ T k i ≠ T k j ∧ ∀ k' ∈ A, T k' i = T k' j := by
  rw [strict_delta_aux T P hP k A]
  constructor
  · rintro ⟨p, hp, hpos⟩
    rw [Finset.mem_sdiff, mem_edgeOf] at hp
    obtain ⟨⟨hlt, hkne⟩, hcov⟩ := hp
    refine ⟨p.1, p.2, ?_, hpos, hkne, ?_⟩
    · exact ne_of_lt hlt
    · intro k' hk'
      by_contra hne
      exact hcov ((mem_coveredEdges T A p).mpr
        ⟨k', hk', (mem_edgeOf (T k') p).mpr ⟨hlt, hne⟩⟩)
  · rintro ⟨i, j, hij, hpos, hkne, hA⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine ⟨(i, j), ?_, hpos⟩
      rw [Finset.mem_sdiff, mem_edgeOf]
      refine ⟨⟨hlt, hkne⟩, ?_⟩
      intro hc
      obtain ⟨k', hk', hkp⟩ := (mem_coveredEdges T A (i, j)).mp hc
      exact ((mem_edgeOf (T k') (i, j)).mp hkp).2 (hA k' hk')
    · refine ⟨(j, i), ?_, ?_⟩
      · rw [Finset.mem_sdiff, mem_edgeOf]
        refine ⟨⟨hgt, fun heq => hkne heq.symm⟩, ?_⟩
        intro hc
        obtain ⟨k', hk', hkp⟩ := (mem_coveredEdges T A (j, i)).mp hc
        exact ((mem_edgeOf (T k') (j, i)).mp hkp).2 (hA k' hk').symm
      · simpa [mul_comm] using hpos

/-- V1.2（严格次模性推论）：满支撑分布下，只要测试 `k` 不是常量（能区分某一对点），
把它加入**空测试集**就严格增加逻辑熵。这是"严格次模性"最自然的非空真实例。 -/
theorem v1_2_strict_of_fullsupport (T : κ → ι → Bool) (P : ι → ℝ) (hP : IsPMF P)
    (hpos : ∀ i, 0 < P i) (k : κ) (hk : ∃ i j : ι, T k i ≠ T k j) :
    0 < delta T (wP P) k ∅ := by
  rw [strict_delta_aux T P hP k ∅]
  obtain ⟨i, j, hkne⟩ := hk
  have hij : i ≠ j := fun h => hkne (by rw [h])
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · refine ⟨(i, j), ?_, mul_pos (hpos i) (hpos j)⟩
    rw [Finset.mem_sdiff, mem_edgeOf]
    refine ⟨⟨hlt, hkne⟩, ?_⟩
    intro hc
    obtain ⟨k', hk', _⟩ := (mem_coveredEdges T ∅ (i, j)).mp hc
    exact absurd hk' (by simp)
  · refine ⟨(j, i), ?_, mul_pos (hpos j) (hpos i)⟩
    rw [Finset.mem_sdiff, mem_edgeOf]
    refine ⟨⟨hgt, fun heq => hkne heq.symm⟩, ?_⟩
    intro hc
    obtain ⟨k', hk', _⟩ := (mem_coveredEdges T ∅ (j, i)).mp hc
    exact absurd hk' (by simp)

/-! ## 3. V1.3 测试诱导超度量 vs 非传递容差破三角不等式 -/

private theorem DA_nonneg (T : κ → ι → Bool) (A : Finset κ) (x y : ι) :
    0 ≤ DA T A x y := by
  unfold DA
  by_cases h : ∃ k ∈ A, T k x ≠ T k y <;> simp [h]

private theorem DA_le_one (T : κ → ι → Bool) (A : Finset κ) (x y : ι) :
    DA T A x y ≤ 1 := by
  unfold DA
  by_cases h : ∃ k ∈ A, T k x ≠ T k y <;> simp [h]

/-- V1.3①（强超度量）：区分指示 `DA` 满足 `D x z ≤ max (D x y) (D y z)`。
关键：`DA` 的 0-层是"被 `A` 中全部测试同等对待"的等价关系。 -/
theorem v1_3_ultrametric (T : κ → ι → Bool) (A : Finset κ) (x y z : ι) :
    DA T A x z ≤ max (DA T A x y) (DA T A y z) := by
  by_cases hxz : ∃ k ∈ A, T k x ≠ T k z
  · have hmax : max (DA T A x y) (DA T A y z) = 1 := by
      obtain ⟨k, hkA, hk⟩ := hxz
      by_cases hxy : T k x = T k y
      · have hyz : T k y ≠ T k z := by
          intro heq
          exact hk (by rw [hxy, heq])
        have h2 : DA T A y z = 1 := by
          unfold DA
          simp [show ∃ k' ∈ A, T k' y ≠ T k' z from ⟨k, hkA, hyz⟩]
        rw [h2]
        exact max_eq_right (DA_le_one T A x y)
      · have h1 : DA T A x y = 1 := by
          unfold DA
          simp [show ∃ k' ∈ A, T k' x ≠ T k' y from ⟨k, hkA, hxy⟩]
        rw [h1]
        exact max_eq_left (DA_le_one T A y z)
    rw [show DA T A x z = 1 by unfold DA; simp [hxz], hmax]
  · rw [show DA T A x z = 0 by unfold DA; simp [hxz]]
    exact le_trans (DA_nonneg T A x y) (le_max_left _ _)

/-- V1.3①（推论）：`DA` 满足三角不等式。 -/
theorem v1_3_triangle (T : κ → ι → Bool) (A : Finset κ) (x y z : ι) :
    DA T A x z ≤ DA T A x y + DA T A y z := by
  refine le_trans (v1_3_ultrametric T A x y z) (max_le ?_ ?_)
  · exact le_add_of_nonneg_right (DA_nonneg T A y z)
  · exact le_add_of_nonneg_left (DA_nonneg T A x y)

/-! ### 3.1 V1.3② C5 非传递容差反例

注意：这里的 `DC5` 是 C5 图上"相邻/相容"的 0/1 指示（**不是**上文的区分指示 `DA`，
也**不是** C5 图上的最短链长度量）。C5 上的相邻关系非传递（0 与 1 相邻、1 与 2 相邻，
但 0 与 2 不相邻），即容差关系 `τ` 真包含于其传递闭包 `τ*`；因此该容差指示不满足
三角不等式。取 0、2、4：`DC5 0 4 = 1`，而 `DC5 0 2 + DC5 2 4 = 0 + 0 = 0`。
注：若改用 C5 的最短链长度量，则 `d(0,4) = 1 ≤ d(0,2) + d(2,4) = 2 + 2`，三角不等式
成立，故本反例只针对"容差指示"，与"容差图路径度量"无关。 -/

/-- C5 相邻（容差）关系：环 `Fin 5` 上的邻接。 -/
def C5Adj (x y : Fin 5) : Bool :=
  (((x : ℕ) + 1) % 5 == (y : ℕ)) || (((y : ℕ) + 1) % 5 == (x : ℕ))

/-- C5 相邻容差指示：相邻且不同则为 1，否则 0（"相容"指示，非"区分"指示）。 -/
def DC5 (x y : Fin 5) : ℝ := if x ≠ y ∧ C5Adj x y then 1 else 0

private theorem DC5_zero_two : DC5 0 2 = 0 := by
  have hc : ¬ ((0 : Fin 5) ≠ 2 ∧ C5Adj 0 2) := by decide
  have hcf : C5Adj 0 2 = false := by decide
  unfold DC5
  simp [hc, hcf]

/-- V1.3②（非传递容差，正确数学内容）：C5 相邻关系不传递（`0~1`、`1~2` 但 `0≁2`），
即容差关系真包含于其传递闭包 `τ ⊊ τ*`。 -/
theorem v1_3_C5_tolerance_not_transitive :
    ∃ x y z : Fin 5, C5Adj x y = true ∧ C5Adj y z = true ∧ C5Adj x z = false := by
  refine ⟨0, 1, 2, ?_⟩
  decide

/-- V1.3②（"指示"不是度量）：C5 相邻容差指示在相异但不相邻的点对上取 0
（`DC5 0 2 = 0` 而 `0 ≠ 2`），故它不是度量；这也说明其"破三角"并非路径度量的性质，
而是相容指示本身不含传递闭包信息。 -/
theorem v1_3_C5_indicator_not_metric :
    ∃ x y : Fin 5, x ≠ y ∧ DC5 x y = 0 := by
  refine ⟨0, 2, ?_, ?_⟩
  · decide
  · exact DC5_zero_two

/-- V1.3②（反例）：C5 非传递容差打破三角不等式：`DC5 0 4 > DC5 0 2 + DC5 2 4`。 -/
theorem v1_3_C5_triangle_failure : DC5 0 4 > DC5 0 2 + DC5 2 4 := by
  have h04 : DC5 0 4 = 1 := by
    have hc : (0 : Fin 5) ≠ 4 ∧ C5Adj 0 4 := by decide
    unfold DC5
    simp [hc]
  have h02 : DC5 0 2 = 0 := DC5_zero_two
  have h24 : DC5 2 4 = 0 := by
    have hc : ¬ ((2 : Fin 5) ≠ 4 ∧ C5Adj 2 4) := by decide
    have hcf : C5Adj 2 4 = false := by decide
    unfold DC5
    simp [hc, hcf]
  rw [h04, h02, h24]
  norm_num

/-! ## 4. V1.4 割度量精确 ℓ₁ 等距嵌入 -/

private theorem abs_phi_sub_eq (T : κ → ι → Bool) (α : κ → ℝ) (hα : ∀ k, 0 ≤ α k)
    (x y : ι) (k : κ) :
    |phi T α x k - phi T α y k| = α k * (if T k x ≠ T k y then 1 else 0) := by
  unfold phi
  by_cases hx : T k x <;> by_cases hy : T k y <;> simp [hx, hy, abs_of_nonneg (hα k)]

/-- V1.4（ℓ₁ 等距嵌入）：非负权下割度量精确等于特征差的 ℓ₁ 距离。 -/
theorem v1_4_cutDist_eq_l1 (T : κ → ι → Bool) (α : κ → ℝ) (hα : ∀ k, 0 ≤ α k)
    (x y : ι) :
    cutDist T α x y = ∑ k, |phi T α x k - phi T α y k| := by
  unfold cutDist
  apply Finset.sum_congr rfl
  intro k _
  rw [abs_phi_sub_eq T α hα x y k]

/-- V1.4（伪度量：自距离为零）。 -/
theorem v1_4_cutDist_self (T : κ → ι → Bool) (α : κ → ℝ) (x : ι) :
    cutDist T α x x = 0 := by
  unfold cutDist
  apply Finset.sum_eq_zero
  intro k _
  simp

/-- V1.4（伪度量：对称性）。 -/
theorem v1_4_cutDist_comm (T : κ → ι → Bool) (α : κ → ℝ) (x y : ι) :
    cutDist T α x y = cutDist T α y x := by
  unfold cutDist
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : T k x ≠ T k y
  · have h' : T k y ≠ T k x := fun hh => h hh.symm
    simp [h, h']
  · have h' : ¬ (T k y ≠ T k x) := fun hh => h hh.symm
    simp [h, h']

/-- V1.4（伪度量：三角不等式）。 -/
theorem v1_4_cutDist_triangle (T : κ → ι → Bool) (α : κ → ℝ) (hα : ∀ k, 0 ≤ α k)
    (x y z : ι) :
    cutDist T α x z ≤ cutDist T α x y + cutDist T α y z := by
  rw [v1_4_cutDist_eq_l1 T α hα x z, v1_4_cutDist_eq_l1 T α hα x y,
    v1_4_cutDist_eq_l1 T α hα y z]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  have h := abs_add_le (phi T α x k - phi T α y k) (phi T α y k - phi T α z k)
  have heq : phi T α x k - phi T α y k + (phi T α y k - phi T α z k)
      = phi T α x k - phi T α z k := by ring
  rw [heq] at h
  exact h

end

end MathlibEnv.V3.Track1
