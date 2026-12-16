/-
# MathlibEnv.Track6a_ProductFano

主线六（Track 6）T6.1 + T6.2：

* **T6.1（独立乘积三大法则对比）**
  1. 重构缺口取 `max`：乘积约束 `W1 × W2`（在 `Fin (n+m)` 坐标上）按大小 `≤ r` 的观察重构，
     等于自身当且仅当两个因子分别可重构。
  2. 证书法则：乘积函数 `x ↦ (g1 (projL x), g2 (projR x))` 的证书成本逐点**严格相加**（无附加条件）；
     对布尔 AND-乘积，真点（两块取值均为真）证书成本相加，双假点（两块取值均为假）证书成本取 `min`，
     一真一假时等于假的那一块的成本。
  3. 香农熵严格可加：`H(P1 ⊗ P2) = H(P1) + H(P2)`。
  4. 逻辑熵 `1 - ∑ p²` 严格次可加：`h(P1 ⊗ P2) = h(P1) + h(P2) - h(P1) h(P2)`。
* **T6.2（有限 Fano 不等式）**：`H(Y|X) ≤ H₂(Pe) + Pe log₂(|β|-1)`。

熵一律以 bit 为单位（`Real.logb 2`）。

## ⚠ R6 级底层定义缺陷登记（`Common.ReconSetR` 的单见证语义）

`Common.ReconSet W J = {x | ∃ w ∈ W, ∀ S ∈ J, ∀ i ∈ S, x i = w i}` 要求**同一个**见证 `w`
同时解释**全部**观察（单见证语义），而不是"每个观察各自有见证"。由此：

* `r ≥ 1` 时观察族含全部单点集，于是 `x` 被钉死成某个 `w ∈ W`，得
  **`ReconSetR W r = W` 恒成立**（本文件 `ReconSetR_eq_self_of_one_le`）；
* `r = 0` 时 `ReconSetR W 0` 是全集（`W` 非空）或空集。
  ⇒ **重构缺口只能取 0 / 1 两档**，无法承载 T2.3 与题面 T6.1.1 想要的 `Ŵ_r`
  （本文件 `reconGap_prod_iff` 因此只是退化命题的忠实形式化）。

**正确载体**是本文件第 6 节的局部一致性版本
`LocReconSetR W r = {x | ∀ S, S.card ≤ r → ∃ w ∈ W, ∀ i ∈ S, x i = w i}`
（每个观察各自有见证）：它的缺口取 `[0, n]` 中的所有值（`n ≤ r` 时才回到 `W`，
见 `LocReconSetR_eq_self_of_card_le`），并且**乘积缺口 = max** 在其上真正成立
（`locReconGap_prod_iff`，需两块非空——已用形式化反例证明该条件必要）。
单见证与局部一致性之间只有**无条件单向包含** `ReconSet ⊆ LocReconSet`
（`ReconSet_subset_LocReconSet`）；反向不成立，且**观察族对子集封闭也不够**
（`n = 2` 重复码、`r = 1` 的分离反例 `locReconSetR_ne_ReconSetR`，
所用观察族 `{S | S.card ≤ 1}` 对子集封闭，见 `locFamily_one_subset_closed`）。
-/
import MathlibEnv.Common

open Finset
open scoped BigOperators

namespace MathlibEnv.Track6a

/-! ## 0. 乘积坐标编码

两个系统分别作用在 `Fin n → Bool` 与 `Fin m → Bool` 上；乘积系统放在 `Fin (n + m) → Bool` 上。
`projL / projR` 取两块投影，`join` 把两块拼起来（`Fin.append` 的别名），二者互逆。 -/

section Coding

/-- `Fin (n+m)` 的任何坐标要么落在第一块，要么落在第二块。 -/
theorem eq_castAdd_or_natAdd {n m : ℕ} (i : Fin (n + m)) :
    (∃ a : Fin n, i = Fin.castAdd m a) ∨ (∃ b : Fin m, i = Fin.natAdd n b) := by
  by_cases h : (i : ℕ) < n
  · refine Or.inl ⟨⟨i, h⟩, ?_⟩
    refine Fin.ext ?_
    simp [Fin.castAdd_mk]
  · refine Or.inr ⟨⟨(i : ℕ) - n, ?_⟩, ?_⟩
    · have := i.isLt; omega
    · refine Fin.ext ?_
      show (i : ℕ) = n + ((i : ℕ) - n)
      omega

/-- 第一块投影。 -/
def projL {n m : ℕ} (x : Fin (n + m) → Bool) : Fin n → Bool := fun i => x (Fin.castAdd m i)

/-- 第二块投影。 -/
def projR {n m : ℕ} (x : Fin (n + m) → Bool) : Fin m → Bool := fun j => x (Fin.natAdd n j)

/-- 把两块拼成一个乘积点。 -/
def join {n m : ℕ} (a : Fin n → Bool) (b : Fin m → Bool) : Fin (n + m) → Bool :=
  Fin.append a b

@[simp] theorem projL_join {n m : ℕ} (a : Fin n → Bool) (b : Fin m → Bool) :
    projL (join a b) = a := by
  funext i
  exact Fin.append_left a b i

@[simp] theorem projR_join {n m : ℕ} (a : Fin n → Bool) (b : Fin m → Bool) :
    projR (join a b) = b := by
  funext j
  exact Fin.append_right a b j

/-- 投影再拼接回到原点。 -/
theorem join_proj {n m : ℕ} (x : Fin (n + m) → Bool) : join (projL x) (projR x) = x := by
  funext i
  rcases eq_castAdd_or_natAdd i with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact Fin.append_left (projL x) (projR x) a
  · exact Fin.append_right (projL x) (projR x) b

/-- 乘积约束集：两块分别落在 `W1`、`W2` 内。 -/
def prodW {n m : ℕ} (W1 : Set (Fin n → Bool)) (W2 : Set (Fin m → Bool)) :
    Set (Fin (n + m) → Bool) :=
  {x | projL x ∈ W1 ∧ projR x ∈ W2}

theorem mem_prodW {n m : ℕ} {W1 : Set (Fin n → Bool)} {W2 : Set (Fin m → Bool)}
    {x : Fin (n + m) → Bool} : x ∈ prodW W1 W2 ↔ projL x ∈ W1 ∧ projR x ∈ W2 := Iff.rfl

theorem prodW_nonempty {n m : ℕ} {W1 : Set (Fin n → Bool)} {W2 : Set (Fin m → Bool)}
    (h1 : W1.Nonempty) (h2 : W2.Nonempty) : (prodW W1 W2).Nonempty := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  exact ⟨join a b, by simpa using ha, by simpa using hb⟩

/-- 乘积约束是全集当且仅当两个因子都是全集。 -/
theorem prodW_univ_iff {n m : ℕ} {W1 : Set (Fin n → Bool)} {W2 : Set (Fin m → Bool)} :
    prodW W1 W2 = Set.univ ↔ W1 = Set.univ ∧ W2 = Set.univ := by
  constructor
  · intro h
    constructor
    · ext a
      have hmem : join a (fun _ => false) ∈ prodW W1 W2 := by rw [h]; exact Set.mem_univ _
      simpa using hmem.1
    · ext b
      have hmem : join (fun _ => false) b ∈ prodW W1 W2 := by rw [h]; exact Set.mem_univ _
      simpa using hmem.2
  · rintro ⟨rfl, rfl⟩
    ext x
    simp [prodW]

/-- 坐标拼接把"点对"映成乘积点。 -/
def joinPair {n m : ℕ} (z : (Fin n → Bool) × (Fin m → Bool)) : Fin (n + m) → Bool :=
  join z.1 z.2

/-- `prodW W1 W2` 就是字面意义的集合乘积 `W1 ×ˢ W2` 在坐标拼接下的像。 -/
theorem prodW_eq_image_prod {n m : ℕ} (W1 : Set (Fin n → Bool)) (W2 : Set (Fin m → Bool)) :
    prodW W1 W2 = joinPair '' (W1 ×ˢ W2) := by
  ext x
  constructor
  · intro hx
    refine ⟨(projL x, projR x), ⟨hx.1, hx.2⟩, ?_⟩
    show join (projL x) (projR x) = x
    exact join_proj x
  · rintro ⟨z, hz, rfl⟩
    exact ⟨by simpa [joinPair] using hz.1, by simpa [joinPair] using hz.2⟩

end Coding

/-! ## 1. T6.1.1：乘积重构集合（缺口取 max）

先记录 `ReconSetR` 的两个基本事实：`r ≥ 1` 时 `ReconSetR W r = W`（单见证定义下大小 `1`
的观察已足以钉死一切）；`r = 0` 时 `ReconSetR W 0` 是全集（若 `W` 非空）或空集。 -/

section Recon

/-- `r ≥ 1` 时，允许任意单点观察，故重构集回到 `W` 本身。 -/
theorem ReconSetR_eq_self_of_one_le {n : ℕ} (W : Set (Fin n → Bool)) {r : ℕ} (hr : 1 ≤ r) :
    ReconSetR W r = W := by
  apply le_antisymm
  · intro x hx
    obtain ⟨w, hw, hag⟩ := (mem_ReconSetR_iff W r x).mp hx
    have hxw : x = w := funext fun i => hag {i} (by simpa using hr) i (by simp)
    rwa [hxw]
  · exact subset_ReconSet W _

/-- `r = 0` 时唯一允许的观察是空集：`ReconSetR W 0` 的成员性只取决于 `W` 是否非空。 -/
theorem mem_ReconSetR_zero {n : ℕ} (W : Set (Fin n → Bool)) (x : Fin n → Bool) :
    x ∈ ReconSetR W 0 ↔ W.Nonempty := by
  rw [mem_ReconSetR_iff]
  constructor
  · rintro ⟨w, hw, -⟩
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨w, hw, fun S hS i hi => by
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
      simp [hS0] at hi⟩

theorem ReconSetR_zero_eq_univ {n : ℕ} {W : Set (Fin n → Bool)} (hW : W.Nonempty) :
    ReconSetR W 0 = Set.univ := by
  ext x
  rw [mem_ReconSetR_zero]
  exact ⟨fun _ => Set.mem_univ x, fun _ => hW⟩

theorem ReconSetR_zero_eq_self_iff {n : ℕ} {W : Set (Fin n → Bool)} (hW : W.Nonempty) :
    ReconSetR W 0 = W ↔ W = Set.univ := by
  rw [ReconSetR_zero_eq_univ hW]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- **T6.1.1（零缺口情形）**：两个因子都非空时，乘积约束在 `r = 0` 处可重构
当且仅当两个因子都可重构（= 都是全集）。 -/
theorem reconGap_prod_zero {n m : ℕ} {W1 : Set (Fin n → Bool)} {W2 : Set (Fin m → Bool)}
    (h1 : W1.Nonempty) (h2 : W2.Nonempty) :
    ReconSetR (prodW W1 W2) 0 = prodW W1 W2 ↔ ReconSetR W1 0 = W1 ∧ ReconSetR W2 0 = W2 := by
  have hP : (prodW W1 W2).Nonempty := prodW_nonempty h1 h2
  rw [ReconSetR_zero_eq_self_iff hP, ReconSetR_zero_eq_self_iff h1,
    ReconSetR_zero_eq_self_iff h2, prodW_univ_iff]

/-- **T6.1.1（乘积重构缺口 = max）**：`ReconSetR (W1 × W2) r = W1 × W2` 当且仅当两个因子分别满足。
`r ≥ 1` 时两侧自动成立；`r = 0` 时归结为上一条。 -/
theorem reconGap_prod_iff {n m : ℕ} {W1 : Set (Fin n → Bool)} {W2 : Set (Fin m → Bool)}
    (h1 : W1.Nonempty) (h2 : W2.Nonempty) (r : ℕ) :
    ReconSetR (prodW W1 W2) r = prodW W1 W2 ↔
      ReconSetR W1 r = W1 ∧ ReconSetR W2 r = W2 := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    exact reconGap_prod_zero h1 h2
  · refine ⟨fun _ => ⟨ReconSetR_eq_self_of_one_le W1 hr, ReconSetR_eq_self_of_one_le W2 hr⟩,
      fun _ => ReconSetR_eq_self_of_one_le (prodW W1 W2) hr⟩

end Recon

/-! ## 2. T6.1.2：乘积证书法则

把乘积坐标集 `S ⊆ Fin (n+m)` 拆成左右两块：`leftIdx S ⊆ Fin n`、`rightIdx S ⊆ Fin m`，
两块的坐标数正好拼接回 `S` 的坐标数（`card_split`）。核心结构引理：

* `agree_leftIdx / agree_rightIdx`：整体一致 ⇒ 两块分别一致；
* `agree_of_parts`：两块分别一致 ⇒ 整体一致。

由此得到乘积函数的证书成本**逐点严格相加**（对任意点，无附加条件）。 -/

section Certs

/-- `S` 落在第一块的坐标集合。 -/
def leftIdx {n m : ℕ} (S : Finset (Fin (n + m))) : Finset (Fin n) :=
  Finset.univ.filter (fun i => Fin.castAdd m i ∈ S)

/-- `S` 落在第二块的坐标集合。 -/
def rightIdx {n m : ℕ} (S : Finset (Fin (n + m))) : Finset (Fin m) :=
  Finset.univ.filter (fun j => Fin.natAdd n j ∈ S)

theorem mem_leftIdx {n m : ℕ} {S : Finset (Fin (n + m))} {i : Fin n} :
    i ∈ leftIdx S ↔ Fin.castAdd m i ∈ S := by
  simp [leftIdx]

theorem mem_rightIdx {n m : ℕ} {S : Finset (Fin (n + m))} {j : Fin m} :
    j ∈ rightIdx S ↔ Fin.natAdd n j ∈ S := by
  simp [rightIdx]

theorem image_leftIdx_subset {n m : ℕ} {S : Finset (Fin (n + m))} :
    (leftIdx S).image (Fin.castAdd m) ⊆ S := by
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
  exact mem_leftIdx.mp ha

theorem image_rightIdx_subset {n m : ℕ} {S : Finset (Fin (n + m))} :
    (rightIdx S).image (Fin.natAdd n) ⊆ S := by
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
  exact mem_rightIdx.mp hb

theorem image_union_eq {n m : ℕ} (S : Finset (Fin (n + m))) :
    (leftIdx S).image (Fin.castAdd m) ∪ (rightIdx S).image (Fin.natAdd n) = S := by
  apply Finset.Subset.antisymm
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact image_leftIdx_subset h
    · exact image_rightIdx_subset h
  · intro i hi
    rcases eq_castAdd_or_natAdd i with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, mem_leftIdx.mpr hi, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, mem_rightIdx.mpr hi, rfl⟩)

/-- 第一块与第二块坐标永不相交。 -/
theorem disjoint_image_castAdd_natAdd {n m : ℕ} (S1 : Finset (Fin n)) (S2 : Finset (Fin m)) :
    Disjoint (S1.image (Fin.castAdd m)) (S2.image (Fin.natAdd n)) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  rcases Finset.mem_image.mp hx with ⟨a, -, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨b, -, hb⟩
  have hv : ((Fin.castAdd m a : Fin (n + m)) : ℕ) = ((Fin.natAdd n b : Fin (n + m)) : ℕ) := by
    rw [hb]
  have h1 : ((Fin.castAdd m a : Fin (n + m)) : ℕ) = (a : ℕ) := by simp
  have h2 : ((Fin.natAdd n b : Fin (n + m)) : ℕ) = n + (b : ℕ) := by simp
  have ha : (a : ℕ) < n := a.isLt
  omega

/-- `S` 的坐标数等于左右两块坐标数之和。 -/
theorem card_split {n m : ℕ} (S : Finset (Fin (n + m))) :
    S.card = (leftIdx S).card + (rightIdx S).card := by
  conv_lhs => rw [← image_union_eq S]
  rw [Finset.card_union_of_disjoint (disjoint_image_castAdd_natAdd (leftIdx S) (rightIdx S)),
    Finset.card_image_of_injective _ (Fin.castAdd_injective n m),
    Finset.card_image_of_injective _ (Fin.natAdd_injective m n)]

theorem card_leftIdx_le {n m : ℕ} (S : Finset (Fin (n + m))) :
    (leftIdx S).card ≤ S.card := by
  calc (leftIdx S).card = ((leftIdx S).image (Fin.castAdd m)).card := by
        rw [Finset.card_image_of_injective _ (Fin.castAdd_injective n m)]
    _ ≤ S.card := Finset.card_le_card image_leftIdx_subset

theorem card_rightIdx_le {n m : ℕ} (S : Finset (Fin (n + m))) :
    (rightIdx S).card ≤ S.card := by
  calc (rightIdx S).card = ((rightIdx S).image (Fin.natAdd n)).card := by
        rw [Finset.card_image_of_injective _ (Fin.natAdd_injective m n)]
    _ ≤ S.card := Finset.card_le_card image_rightIdx_subset

/-- 整体一致 ⇒ 第一块一致。 -/
theorem agree_leftIdx {n m : ℕ} {S : Finset (Fin (n + m))} {x y : Fin (n + m) → Bool}
    (h : ∀ i ∈ S, y i = x i) {a : Fin n} (ha : a ∈ leftIdx S) : projL y a = projL x a := by
  have := h (Fin.castAdd m a) (mem_leftIdx.mp ha)
  simpa [projL] using this

/-- 整体一致 ⇒ 第二块一致。 -/
theorem agree_rightIdx {n m : ℕ} {S : Finset (Fin (n + m))} {x y : Fin (n + m) → Bool}
    (h : ∀ i ∈ S, y i = x i) {b : Fin m} (hb : b ∈ rightIdx S) : projR y b = projR x b := by
  have := h (Fin.natAdd n b) (mem_rightIdx.mp hb)
  simpa [projR] using this

/-- 两块分别一致 ⇒ 整体一致。 -/
theorem agree_of_parts {n m : ℕ} {S : Finset (Fin (n + m))} {x : Fin (n + m) → Bool}
    {a : Fin n → Bool} {b : Fin m → Bool}
    (ha : ∀ i ∈ leftIdx S, a i = projL x i)
    (hb : ∀ j ∈ rightIdx S, b j = projR x j) :
    ∀ i ∈ S, join a b i = x i := by
  intro i hi
  rcases eq_castAdd_or_natAdd i with ⟨i1, rfl⟩ | ⟨i2, rfl⟩
  · show Fin.append a b (Fin.castAdd m i1) = x (Fin.castAdd m i1)
    rw [Fin.append_left]
    exact ha i1 (mem_leftIdx.mpr hi)
  · show Fin.append a b (Fin.natAdd n i2) = x (Fin.natAdd n i2)
    rw [Fin.append_right]
    exact hb i2 (mem_rightIdx.mpr hi)

/-- `certCost` 的极小性推论：小于最优成本的坐标集一定漏掉某个改变取值的点。 -/
theorem exists_ne_of_card_lt_certCost {n : ℕ} {γ : Type*} (g : (Fin n → Bool) → γ)
    (x : Fin n → Bool) {S : Finset (Fin n)} (h : S.card < certCost g x) :
    ∃ y, (∀ i ∈ S, y i = x i) ∧ g y ≠ g x := by
  by_contra hc
  have hcert : Certifies g x S := by
    intro y hy
    by_contra hne
    exact hc ⟨y, hy, hne⟩
  exact absurd (certCost_le_of_certifies g x hcert) (by omega)

/-- 乘积函数 `x ↦ (g1 (projL x), g2 (projR x))`。 -/
def prodFun {γ1 γ2 : Type*} {n m : ℕ}
    (g1 : (Fin n → Bool) → γ1) (g2 : (Fin m → Bool) → γ2) :
    (Fin (n + m) → Bool) → γ1 × γ2 :=
  fun x => (g1 (projL x), g2 (projR x))

@[simp] theorem prodFun_apply {γ1 γ2 : Type*} {n m : ℕ}
    (g1 : (Fin n → Bool) → γ1) (g2 : (Fin m → Bool) → γ2) (x : Fin (n + m) → Bool) :
    prodFun g1 g2 x = (g1 (projL x), g2 (projR x)) := rfl

/-- **T6.1.2（乘积证书成本严格相加）**：对任意点（无「真点」附加条件），
乘积函数 `x ↦ (g1 (projL x), g2 (projR x))` 的证书成本等于两块证书成本之和。 -/
theorem certCost_prodFun {γ1 γ2 : Type*} {n m : ℕ}
    (g1 : (Fin n → Bool) → γ1) (g2 : (Fin m → Bool) → γ2) (x : Fin (n + m) → Bool) :
    certCost (prodFun g1 g2) x = certCost g1 (projL x) + certCost g2 (projR x) := by
  obtain ⟨T1, hT1, hc1⟩ := certCost_spec g1 (projL x)
  obtain ⟨T2, hT2, hc2⟩ := certCost_spec g2 (projR x)
  apply le_antisymm
  · -- 上界：拼接两块的最优证书
    have hcert : Certifies (prodFun g1 g2) x (T1.image (Fin.castAdd m) ∪ T2.image (Fin.natAdd n)) := by
      intro y hy
      have hLy : ∀ a ∈ T1, projL y a = projL x a := by
        intro a ha
        exact agree_leftIdx hy (mem_leftIdx.mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
      have hRy : ∀ b ∈ T2, projR y b = projR x b := by
        intro b hb
        exact agree_rightIdx hy (mem_rightIdx.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩)))
      have h1 : g1 (projL y) = g1 (projL x) := hT1 (projL y) hLy
      have h2 : g2 (projR y) = g2 (projR x) := hT2 (projR y) hRy
      rw [prodFun_apply, prodFun_apply, h1, h2]
    have hcard : (T1.image (Fin.castAdd m) ∪ T2.image (Fin.natAdd n)).card =
        T1.card + T2.card := by
      rw [Finset.card_union_of_disjoint (disjoint_image_castAdd_natAdd T1 T2),
        Finset.card_image_of_injective _ (Fin.castAdd_injective n m),
        Finset.card_image_of_injective _ (Fin.natAdd_injective m n)]
    calc certCost (prodFun g1 g2) x
        ≤ (T1.image (Fin.castAdd m) ∪ T2.image (Fin.natAdd n)).card :=
          certCost_le_of_certifies _ _ hcert
      _ = T1.card + T2.card := hcard
      _ = certCost g1 (projL x) + certCost g2 (projR x) := by rw [hc1, hc2]
  · -- 下界：任何乘积证书拆成两块分别作证书
    obtain ⟨S, hS, hScard⟩ := certCost_spec (prodFun g1 g2) x
    have hl : certCost g1 (projL x) ≤ (leftIdx S).card := by
      refine certCost_le_of_certifies g1 (projL x) ?_
      intro y1 hy1
      have hparts : ∀ i ∈ S, join y1 (projR x) i = x i :=
        agree_of_parts (fun i hi => hy1 i hi) (fun j _ => rfl)
      have hfull := hS (join y1 (projR x)) hparts
      have := congrArg Prod.fst hfull
      simpa [prodFun, projL_join] using this
    have hr : certCost g2 (projR x) ≤ (rightIdx S).card := by
      refine certCost_le_of_certifies g2 (projR x) ?_
      intro y2 hy2
      have hparts : ∀ i ∈ S, join (projL x) y2 i = x i :=
        agree_of_parts (fun i _ => rfl) (fun j hj => hy2 j hj)
      have hfull := hS (join (projL x) y2) hparts
      have := congrArg Prod.snd hfull
      simpa [prodFun, projR_join] using this
    calc certCost g1 (projL x) + certCost g2 (projR x)
        ≤ (leftIdx S).card + (rightIdx S).card := add_le_add hl hr
      _ = S.card := (card_split S).symm
      _ = certCost (prodFun g1 g2) x := hScard

end Certs

/-! ## 3. T6.1.2：布尔 AND-乘积的证书法则（真点相加 / 双假点取 min）

乘积约束 `W1 × W2` 的指示函数是两块指示函数的 AND。对 AND-乘积：
一块为假就足以锁定乘积为假（取 `min`），两块都真才锁定乘积为真（相加）。 -/

section AndProduct

/-- 布尔 AND-乘积函数。 -/
def prodAnd {n m : ℕ} (g1 : (Fin n → Bool) → Bool) (g2 : (Fin m → Bool) → Bool) :
    (Fin (n + m) → Bool) → Bool := fun x => g1 (projL x) && g2 (projR x)

/-- 乘积**真点**：两块取值均为真（即点落在 `W1 × W2` 内部）。 -/
def IsTruePoint {n m : ℕ} (g1 : (Fin n → Bool) → Bool) (g2 : (Fin m → Bool) → Bool)
    (x : Fin (n + m) → Bool) : Prop := g1 (projL x) = true ∧ g2 (projR x) = true

/-- 乘积**双假点**：两块取值均为假（即点同时落在两个约束集之外）。 -/
def IsDoubleFalsePoint {n m : ℕ} (g1 : (Fin n → Bool) → Bool) (g2 : (Fin m → Bool) → Bool)
    (x : Fin (n + m) → Bool) : Prop := g1 (projL x) = false ∧ g2 (projR x) = false

/-- 布尔值：与 `b` 不相等即等于 `!b`。 -/
theorem bool_eq_not {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

/-- **T6.1.2（真点证书相加）**：乘积真点处，AND-乘积的证书成本 = 两块证书成本之和。 -/
theorem certCost_prodAnd_true {n m : ℕ}
    (g1 : (Fin n → Bool) → Bool) (g2 : (Fin m → Bool) → Bool)
    {x : Fin (n + m) → Bool} (hx : IsTruePoint g1 g2 x) :
    certCost (prodAnd g1 g2) x = certCost g1 (projL x) + certCost g2 (projR x) := by
  obtain ⟨hx1, hx2⟩ := hx
  apply le_antisymm
  · obtain ⟨T1, hT1, hc1⟩ := certCost_spec g1 (projL x)
    obtain ⟨T2, hT2, hc2⟩ := certCost_spec g2 (projR x)
    have hcert : Certifies (prodAnd g1 g2) x (T1.image (Fin.castAdd m) ∪ T2.image (Fin.natAdd n)) := by
      intro y hy
      have hLy : ∀ a ∈ T1, projL y a = projL x a := by
        intro a ha
        exact agree_leftIdx hy
          (mem_leftIdx.mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
      have hRy : ∀ b ∈ T2, projR y b = projR x b := by
        intro b hb
        exact agree_rightIdx hy
          (mem_rightIdx.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩)))
      have h1 : g1 (projL y) = g1 (projL x) := hT1 (projL y) hLy
      have h2 : g2 (projR y) = g2 (projR x) := hT2 (projR y) hRy
      show prodAnd g1 g2 y = prodAnd g1 g2 x
      simp [prodAnd, h1, h2, hx1, hx2]
    have hcard : (T1.image (Fin.castAdd m) ∪ T2.image (Fin.natAdd n)).card =
        T1.card + T2.card := by
      rw [Finset.card_union_of_disjoint (disjoint_image_castAdd_natAdd T1 T2),
        Finset.card_image_of_injective _ (Fin.castAdd_injective n m),
        Finset.card_image_of_injective _ (Fin.natAdd_injective m n)]
    calc certCost (prodAnd g1 g2) x
        ≤ (T1.image (Fin.castAdd m) ∪ T2.image (Fin.natAdd n)).card :=
          certCost_le_of_certifies _ _ hcert
      _ = T1.card + T2.card := hcard
      _ = certCost g1 (projL x) + certCost g2 (projR x) := by rw [hc1, hc2]
  · obtain ⟨S, hS, hScard⟩ := certCost_spec (prodAnd g1 g2) x
    have hl : certCost g1 (projL x) ≤ (leftIdx S).card := by
      refine certCost_le_of_certifies g1 (projL x) ?_
      intro y1 hy1
      by_contra hne
      have hfalse : g1 y1 = false := by rw [bool_eq_not hne, hx1]; rfl
      have hparts : ∀ i ∈ S, join y1 (projR x) i = x i :=
        agree_of_parts (fun i hi => hy1 i hi) (fun j _ => rfl)
      have hfull := hS (join y1 (projR x)) hparts
      simp [prodAnd, hfalse, hx1, hx2] at hfull
    have hr : certCost g2 (projR x) ≤ (rightIdx S).card := by
      refine certCost_le_of_certifies g2 (projR x) ?_
      intro y2 hy2
      by_contra hne
      have hfalse : g2 y2 = false := by rw [bool_eq_not hne, hx2]; rfl
      have hparts : ∀ i ∈ S, join (projL x) y2 i = x i :=
        agree_of_parts (fun i _ => rfl) (fun j hj => hy2 j hj)
      have hfull := hS (join (projL x) y2) hparts
      simp [prodAnd, hfalse, hx1, hx2] at hfull
    calc certCost g1 (projL x) + certCost g2 (projR x)
        ≤ (leftIdx S).card + (rightIdx S).card := add_le_add hl hr
      _ = S.card := (card_split S).symm
      _ = certCost (prodAnd g1 g2) x := hScard

/-- **T6.1.2（双假点证书取 min）**：乘积双假点处，AND-乘积的证书成本
等于两块证书成本之 `min`（任一块的假证书都足以锁定乘积为假）。 -/
theorem certCost_prodAnd_doubleFalse {n m : ℕ}
    (g1 : (Fin n → Bool) → Bool) (g2 : (Fin m → Bool) → Bool)
    {x : Fin (n + m) → Bool} (hx : IsDoubleFalsePoint g1 g2 x) :
    certCost (prodAnd g1 g2) x = min (certCost g1 (projL x)) (certCost g2 (projR x)) := by
  obtain ⟨hx1, hx2⟩ := hx
  apply le_antisymm
  · rcases le_total (certCost g1 (projL x)) (certCost g2 (projR x)) with hle | hle
    · rw [min_eq_left hle]
      obtain ⟨T1, hT1, hc1⟩ := certCost_spec g1 (projL x)
      have hcert : Certifies (prodAnd g1 g2) x (T1.image (Fin.castAdd m)) := by
        intro y hy
        have hLy : ∀ a ∈ T1, projL y a = projL x a := by
          intro a ha
          exact agree_leftIdx hy (mem_leftIdx.mpr (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
        have h1 : g1 (projL y) = g1 (projL x) := hT1 (projL y) hLy
        show prodAnd g1 g2 y = prodAnd g1 g2 x
        simp [prodAnd, h1, hx1]
      calc certCost (prodAnd g1 g2) x ≤ (T1.image (Fin.castAdd m)).card :=
            certCost_le_of_certifies _ _ hcert
        _ = certCost g1 (projL x) := by
            rw [Finset.card_image_of_injective _ (Fin.castAdd_injective n m), hc1]
    · rw [min_eq_right hle]
      obtain ⟨T2, hT2, hc2⟩ := certCost_spec g2 (projR x)
      have hcert : Certifies (prodAnd g1 g2) x (T2.image (Fin.natAdd n)) := by
        intro y hy
        have hRy : ∀ b ∈ T2, projR y b = projR x b := by
          intro b hb
          exact agree_rightIdx hy (mem_rightIdx.mpr (Finset.mem_image.mpr ⟨b, hb, rfl⟩))
        have h2 : g2 (projR y) = g2 (projR x) := hT2 (projR y) hRy
        show prodAnd g1 g2 y = prodAnd g1 g2 x
        simp [prodAnd, h2, hx2]
      calc certCost (prodAnd g1 g2) x ≤ (T2.image (Fin.natAdd n)).card :=
            certCost_le_of_certifies _ _ hcert
        _ = certCost g2 (projR x) := by
            rw [Finset.card_image_of_injective _ (Fin.natAdd_injective m n), hc2]
  · obtain ⟨S, hS, hScard⟩ := certCost_spec (prodAnd g1 g2) x
    rw [← hScard]
    by_contra hlt
    rw [Nat.not_le, Nat.lt_min] at hlt
    obtain ⟨hlt1, hlt2⟩ := hlt
    obtain ⟨y1, hy1, hne1⟩ :=
      exists_ne_of_card_lt_certCost g1 (projL x) (lt_of_le_of_lt (card_leftIdx_le S) hlt1)
    obtain ⟨y2, hy2, hne2⟩ :=
      exists_ne_of_card_lt_certCost g2 (projR x) (lt_of_le_of_lt (card_rightIdx_le S) hlt2)
    have hf1 : g1 y1 = true := by rw [bool_eq_not hne1, hx1]; rfl
    have hf2 : g2 y2 = true := by rw [bool_eq_not hne2, hx2]; rfl
    have hparts : ∀ i ∈ S, join y1 y2 i = x i :=
      agree_of_parts (fun i hi => hy1 i hi) (fun j hj => hy2 j hj)
    have hfull := hS (join y1 y2) hparts
    simp [prodAnd, hf1, hf2, hx1, hx2] at hfull

/-- 一真一假（第二块为假）时，乘积证书成本等于第二块的证书成本。 -/
theorem certCost_prodAnd_leftTrue {n m : ℕ}
    (g1 : (Fin n → Bool) → Bool) (g2 : (Fin m → Bool) → Bool)
    {x : Fin (n + m) → Bool}
    (hx1 : g1 (projL x) = true) (hx2 : g2 (projR x) = false) :
    certCost (prodAnd g1 g2) x = certCost g2 (projR x) := by
  apply le_antisymm
  · obtain ⟨T2, hT2, hc2⟩ := certCost_spec g2 (projR x)
    have hcert : Certifies (prodAnd g1 g2) x (T2.image (Fin.natAdd n)) := by
      intro y hy
      have hRy : ∀ b ∈ T2, projR y b = projR x b := by
        intro b hb
        exact agree_rightIdx hy (mem_rightIdx.mpr (Finset.mem_image.mpr ⟨b, hb, rfl⟩))
      have h2 : g2 (projR y) = g2 (projR x) := hT2 (projR y) hRy
      show prodAnd g1 g2 y = prodAnd g1 g2 x
      simp [prodAnd, h2, hx1, hx2]
    calc certCost (prodAnd g1 g2) x ≤ (T2.image (Fin.natAdd n)).card :=
          certCost_le_of_certifies _ _ hcert
      _ = certCost g2 (projR x) := by
          rw [Finset.card_image_of_injective _ (Fin.natAdd_injective m n), hc2]
  · obtain ⟨S, hS, hScard⟩ := certCost_spec (prodAnd g1 g2) x
    rw [← hScard]
    by_contra hlt
    rw [Nat.not_le] at hlt
    obtain ⟨y2, hy2, hne2⟩ :=
      exists_ne_of_card_lt_certCost g2 (projR x) (lt_of_le_of_lt (card_rightIdx_le S) hlt)
    have hf2 : g2 y2 = true := by rw [bool_eq_not hne2, hx2]; rfl
    have hparts : ∀ i ∈ S, join (projL x) y2 i = x i :=
      agree_of_parts (fun i _ => rfl) (fun j hj => hy2 j hj)
    have hfull := hS (join (projL x) y2) hparts
    simp [prodAnd, hx1, hx2, hf2] at hfull

/-- 一真一假（第一块为假）时，乘积证书成本等于第一块的证书成本。 -/
theorem certCost_prodAnd_rightTrue {n m : ℕ}
    (g1 : (Fin n → Bool) → Bool) (g2 : (Fin m → Bool) → Bool)
    {x : Fin (n + m) → Bool}
    (hx1 : g1 (projL x) = false) (hx2 : g2 (projR x) = true) :
    certCost (prodAnd g1 g2) x = certCost g1 (projL x) := by
  apply le_antisymm
  · obtain ⟨T1, hT1, hc1⟩ := certCost_spec g1 (projL x)
    have hcert : Certifies (prodAnd g1 g2) x (T1.image (Fin.castAdd m)) := by
      intro y hy
      have hLy : ∀ a ∈ T1, projL y a = projL x a := by
        intro a ha
        exact agree_leftIdx hy (mem_leftIdx.mpr (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
      have h1 : g1 (projL y) = g1 (projL x) := hT1 (projL y) hLy
      show prodAnd g1 g2 y = prodAnd g1 g2 x
      simp [prodAnd, h1, hx1, hx2]
    calc certCost (prodAnd g1 g2) x ≤ (T1.image (Fin.castAdd m)).card :=
          certCost_le_of_certifies _ _ hcert
      _ = certCost g1 (projL x) := by
          rw [Finset.card_image_of_injective _ (Fin.castAdd_injective n m), hc1]
  · obtain ⟨S, hS, hScard⟩ := certCost_spec (prodAnd g1 g2) x
    rw [← hScard]
    by_contra hlt
    rw [Nat.not_le] at hlt
    obtain ⟨y1, hy1, hne1⟩ :=
      exists_ne_of_card_lt_certCost g1 (projL x) (lt_of_le_of_lt (card_leftIdx_le S) hlt)
    have hf1 : g1 y1 = true := by rw [bool_eq_not hne1, hx1]; rfl
    have hparts : ∀ i ∈ S, join y1 (projR x) i = x i :=
      agree_of_parts (fun i hi => hy1 i hi) (fun j _ => rfl)
    have hfull := hS (join y1 (projR x)) hparts
    simp [prodAnd, hx1, hx2, hf1] at hfull

end AndProduct

/-! ## 4. T6.1.3：香农熵严格可加 -/

section EntropyProduct

/-- **T6.1.3（香农熵可加）**：独立乘积分布的香农熵等于两个边缘熵之和。 -/
theorem entropy_prod {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P1 : ι → ℝ) (P2 : κ → ℝ) (h1 : IsPMF P1) (h2 : IsPMF P2) :
    entropy (fun z : ι × κ => P1 z.1 * P2 z.2) = entropy P1 + entropy P2 := by
  have hterm : ∀ a b, (P1 a * P2 b) * Real.logb 2 (P1 a * P2 b) =
      P1 a * Real.logb 2 (P1 a) * P2 b + P1 a * (P2 b * Real.logb 2 (P2 b)) := by
    intro a b
    by_cases ha : P1 a = 0
    · simp [ha]
    · by_cases hb : P2 b = 0
      · simp [hb]
      · rw [Real.logb_mul ha hb]; ring
  have hsum : (∑ z : ι × κ, (P1 z.1 * P2 z.2) * Real.logb 2 (P1 z.1 * P2 z.2)) =
      (∑ a, P1 a * Real.logb 2 (P1 a)) + ∑ b, P2 b * Real.logb 2 (P2 b) := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a, (∑ b, ((P1 a * P2 b) * Real.logb 2 (P1 a * P2 b))) =
        P1 a * Real.logb 2 (P1 a) * (∑ b, P2 b) +
          P1 a * (∑ b, P2 b * Real.logb 2 (P2 b)) := by
      intro a
      rw [Finset.sum_congr rfl (fun b _ => hterm a b), Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    have hL : (∑ a, P1 a * Real.logb 2 (P1 a) * (∑ b, P2 b)) =
        (∑ a, P1 a * Real.logb 2 (P1 a)) * (∑ b, P2 b) := by
      rw [← Finset.sum_mul]
    have hR : (∑ a, P1 a * (∑ b, P2 b * Real.logb 2 (P2 b))) =
        (∑ a, P1 a) * (∑ b, P2 b * Real.logb 2 (P2 b)) := by
      rw [← Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun a _ => hinner a), Finset.sum_add_distrib, hL, hR,
      h2.sum_eq_one, mul_one, h1.sum_eq_one, one_mul]
  unfold entropy
  rw [hsum]
  ring

/-- 逻辑熵 `h(p) = 1 - ∑ p i ^ 2`（两点抽样不相等的概率，Rényi-2 碰撞熵的对偶量）。 -/
noncomputable def logicalEntropy {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  1 - ∑ i, (p i) ^ 2

/-- **T6.1.4（逻辑熵严格次可加）**：`h(P1 ⊗ P2) = h(P1) + h(P2) - h(P1) h(P2)`。
该代数恒等式对任意实值函数成立，无需概率归一化假设。 -/
theorem logicalEntropy_prod {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P1 : ι → ℝ) (P2 : κ → ℝ) :
    logicalEntropy (fun z : ι × κ => P1 z.1 * P2 z.2) =
      logicalEntropy P1 + logicalEntropy P2 - logicalEntropy P1 * logicalEntropy P2 := by
  have hsum : (∑ z : ι × κ, (P1 z.1 * P2 z.2) ^ 2) =
      (∑ a, (P1 a) ^ 2) * ∑ b, (P2 b) ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by ring
  unfold logicalEntropy
  rw [hsum]
  ring

end EntropyProduct

/-! ## 5. T6.2：有限 Fano 不等式

`H(Y|X) ≤ H₂(Pe) + Pe · log₂(|β| - 1)`。证明走**逐点 Gibbs 比较**路线（不另造链式法则）：

1. 条件熵按条件分布展开：`H(Y|X) = ∑_x p_X(x) H(p(·|x))`；
2. 固定 `x`，用比较分布 `r(y) = (y = f x ? c : d)`（`c = 1 - Pe`、`d = Pe/(|β|-1)`），
   它有 `∑ r = 1`，Gibbs 不等式给出 `H(p(·|x)) ≤ CE = -(q(f x) log₂ c + (1-q(f x)) log₂ d)`；
3. 乘 `p_X(x)` 对支撑求和，得到 `H(Y|X) ≤ -((1-Pe) log₂(1-Pe) + Pe log₂(Pe/(|β|-1)))`
   `= H₂(Pe) + Pe log₂(|β|-1)`。 -/

/-! ## 5. T6.2：有限 Fano 不等式

`H(Y|X) ≤ H₂(Pe) + Pe · log₂(|β| - 1)`。证明走**逐点 Gibbs 比较**路线（不另造链式法则）：

1. 条件熵按条件分布展开：`H(Y|X) = ∑_x p_X(x) H(p(·|x))`；
2. 固定 `x`，用比较分布 `r(y) = (y = f x ? c : d)`（`c = 1 - Pe`、`d = Pe/(|β|-1)`），
   它有 `∑ r = 1`，Gibbs 不等式给出 `H(p(·|x)) ≤ CE = -(q(f x) log₂ c + (1-q(f x)) log₂ d)`；
3. 乘 `p_X(x)` 对支撑求和，得到 `H(Y|X) ≤ -((1-Pe) log₂(1-Pe) + Pe log₂(Pe/(|β|-1)))`
   `= H₂(Pe) + Pe log₂(|β|-1)`。 -/

section FanoBase

variable {α β : Type*} [Fintype α] [Fintype β]

/-- 二元熵（bit）：`H₂(t) = -t log₂ t - (1-t) log₂ (1-t)`。 -/
noncomputable def H2 (t : ℝ) : ℝ := -t * Real.logb 2 t - (1 - t) * Real.logb 2 (1 - t)

/-- `X`-边缘：`p_X(x) = ∑_y p(x,y)`。 -/
noncomputable def margP (p : α → β → ℝ) (x : α) : ℝ := ∑ y, p x y

/-- 条件分布 `p(y|x) = p(x,y)/p_X(x)`（沿用 `0/0 = 0` 约定）。 -/
noncomputable def condP (p : α → β → ℝ) (x : α) (y : β) : ℝ := p x y / margP p x

theorem margP_nonneg {p : α → β → ℝ} (hp : IsJointPMF p) (x : α) : 0 ≤ margP p x :=
  Finset.sum_nonneg fun y _ => hp.nonneg x y

theorem margP_sum_one {p : α → β → ℝ} (hp : IsJointPMF p) : ∑ x, margP p x = 1 := by
  simpa only [margP] using hp.sum_eq_one

theorem condP_nonneg {p : α → β → ℝ} (hp : IsJointPMF p) (x : α) (y : β) :
    0 ≤ condP p x y :=
  div_nonneg (hp.nonneg x y) (margP_nonneg hp x)

/-- 联合质量 = 边缘 × 条件质量（含零点约定）。 -/
theorem p_eq_marg_mul_condP {p : α → β → ℝ} (hp : IsJointPMF p) (x : α) (y : β) :
    p x y = margP p x * condP p x y := by
  by_cases hx : margP p x = 0
  · have hz : p x y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hp.nonneg x y)).mp hx y (Finset.mem_univ y)
    rw [hz, hx]
    simp
  · rw [condP, mul_div_cancel₀ _ hx]

omit [Fintype α] in
theorem condP_sum_one {p : α → β → ℝ} {x : α} (hx : margP p x ≠ 0) :
    ∑ y, condP p x y = 1 := by
  unfold condP
  rw [← Finset.sum_div]
  show margP p x / margP p x = 1
  exact div_self hx

theorem condP_le_one {p : α → β → ℝ} (hp : IsJointPMF p) {x : α} (hx : margP p x ≠ 0)
    (y : β) : condP p x y ≤ 1 := by
  have h := Finset.single_le_sum (f := fun y => condP p x y)
    (fun z _ => condP_nonneg hp x z) (Finset.mem_univ y)
  rwa [condP_sum_one hx] at h

theorem condP_isPMF {p : α → β → ℝ} (hp : IsJointPMF p) {x : α} (hx : margP p x ≠ 0) :
    IsPMF (condP p x) where
  nonneg y := condP_nonneg hp x y
  sum_eq_one := condP_sum_one hx

theorem one_sub_condP_nonneg {p : α → β → ℝ} (hp : IsJointPMF p) (x : α) (y : β) :
    0 ≤ 1 - condP p x y := by
  by_cases hx : margP p x = 0
  · have hz : p x y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hp.nonneg x y)).mp hx y (Finset.mem_univ y)
    rw [condP, hz, hx]
    simp
  · have := condP_le_one hp hx y
    linarith

theorem one_sub_condP_le_one {p : α → β → ℝ} (hp : IsJointPMF p) (x : α) (y : β) :
    1 - condP p x y ≤ 1 := by
  have := condP_nonneg hp x y
  linarith

/-- 条件熵按条件分布展开：`H(Y|X) = ∑_x p_X(x) H(p(·|x))`（零点约定下成立）。 -/
theorem condEntropy_eq_sum_entropy {p : α → β → ℝ} (hp : IsJointPMF p) :
    condEntropy p = ∑ x, margP p x * entropy (condP p x) := by
  have hstep : ∀ x, margP p x * entropy (condP p x) =
      -∑ y, p x y * Real.logb 2 (condP p x y) := by
    intro x
    by_cases hx : margP p x = 0
    · have hz : ∀ y, p x y = 0 := fun y =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hp.nonneg x y)).mp hx y (Finset.mem_univ y)
      simp [hz, hx]
    · calc margP p x * entropy (condP p x)
          = margP p x * (-∑ y, condP p x y * Real.logb 2 (condP p x y)) := by rw [entropy]
        _ = -∑ y, p x y * Real.logb 2 (condP p x y) := by
              rw [mul_neg, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [p_eq_marg_mul_condP hp x y]
              ring
  unfold condEntropy
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _ => (hstep x).symm

end FanoBase

section FanoEntropyZero

/-- 点质量分布的熵为零。 -/
theorem entropy_eq_zero_of_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℝ}
    (hq : IsPMF q) {i₀ : ι} (hi : q i₀ = 1) : entropy q = 0 := by
  have hsplit : ∑ y ∈ (Finset.univ.erase i₀), q y = 0 := by
    have h1 := Finset.sum_erase_add (Finset.univ : Finset ι) q (Finset.mem_univ i₀)
    rw [hq.sum_eq_one, hi] at h1
    linarith
  have hzero : ∀ y, y ≠ i₀ → q y = 0 := by
    intro y hy
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hq.nonneg z)).mp hsplit y
      (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩)
  unfold entropy
  have h0 : ∑ y, q y * Real.logb 2 (q y) = 0 := by
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hy : y = i₀
    · subst hy
      rw [hi]
      simp
    · rw [hzero y hy]
      simp
  rw [h0]
  simp

end FanoEntropyZero

section FanoMain
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

/-- 估计器 `f` 的误差概率 `Pe = ∑_x ∑_y [f x ≠ y] p(x,y)`。 -/
noncomputable def errProb (p : α → β → ℝ) (f : α → β) : ℝ :=
  ∑ x, ∑ y, if f x = y then 0 else p x y

/-- 误差概率按条件分布的展开：`Pe = ∑_x p_X(x) (1 - p(f x | x))`。 -/
theorem errProb_eq_sum {p : α → β → ℝ} (hp : IsJointPMF p) (f : α → β) :
    errProb p f = ∑ x, margP p x * (1 - condP p x (f x)) := by
  unfold errProb
  refine Finset.sum_congr rfl fun x _ => ?_
  have hterm : ∀ y, (if f x = y then 0 else p x y) =
      p x y - (if f x = y then p x y else 0) := by
    intro y
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun y _ => hterm y), Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_eq_left]
  show margP p x - p x (f x) = margP p x * (1 - condP p x (f x))
  by_cases hx : margP p x = 0
  · have hz : p x (f x) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hp.nonneg x y)).mp hx (f x) (Finset.mem_univ _)
    rw [hx, hz]
    simp
  · rw [condP, mul_sub, mul_one, mul_div_cancel₀ _ hx]

theorem errProb_nonneg {p : α → β → ℝ} (hp : IsJointPMF p) (f : α → β) :
    0 ≤ errProb p f := by
  rw [errProb_eq_sum hp f]
  exact Finset.sum_nonneg fun x _ =>
    mul_nonneg (margP_nonneg hp x) (one_sub_condP_nonneg hp x (f x))

theorem errProb_le_one {p : α → β → ℝ} (hp : IsJointPMF p) (f : α → β) :
    errProb p f ≤ 1 := by
  rw [errProb_eq_sum hp f]
  have hle : ∀ x, margP p x * (1 - condP p x (f x)) ≤ margP p x * 1 := by
    intro x
    by_cases hx : margP p x = 0
    · rw [hx]; simp
    · exact mul_le_mul_of_nonneg_left (one_sub_condP_le_one hp x (f x)) (margP_nonneg hp x)
  calc ∑ x, margP p x * (1 - condP p x (f x)) ≤ ∑ x, margP p x * 1 :=
        Finset.sum_le_sum fun x _ => hle x
    _ = 1 := by
        simp only [mul_one]
        exact margP_sum_one hp

/-- `Pe = 0` 时条件熵为零（`Y = f(X)` 几乎必然）。 -/
theorem condEntropy_eq_zero_of_errProb_zero {p : α → β → ℝ} (hp : IsJointPMF p) (f : α → β)
    (hpe : errProb p f = 0) : condEntropy p = 0 := by
  set supp : Finset α := Finset.univ.filter (fun x => margP p x ≠ 0) with hsupp
  have hmem : ∀ x, x ∈ supp ↔ margP p x ≠ 0 := by
    intro x
    rw [hsupp]
    simp
  have hdrop : ∀ g : α → ℝ, (∀ x, margP p x = 0 → g x = 0) →
      (∑ x ∈ supp, g x) = ∑ x, g x := by
    intro g hg
    rw [hsupp, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : margP p x = 0
    · rw [ite_eq_right (by simp [hx]), hg x hx]
    · rw [ite_eq_left (by simp [hx])]
  have hzero : ∑ x ∈ supp, margP p x * (1 - condP p x (f x)) = 0 := by
    rw [hdrop (fun x => margP p x * (1 - condP p x (f x))) (by intro x hx; rw [hx]; simp)]
    rw [← errProb_eq_sum hp f, hpe]
  have hterm : ∀ x ∈ supp, margP p x * (1 - condP p x (f x)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
      mul_nonneg (margP_nonneg hp x) (one_sub_condP_nonneg hp x (f x))).mp hzero
  rw [condEntropy_eq_sum_entropy hp]
  rw [← hdrop (fun x => margP p x * entropy (condP p x)) (by intro x hx; rw [hx]; simp)]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hm : margP p x ≠ 0 := (hmem x).mp hx
  have h1 : 1 - condP p x (f x) = 0 := by
    rcases mul_eq_zero.mp (hterm x hx) with h | h
    · exact absurd h hm
    · exact h
  have hq : condP p x (f x) = 1 := by linarith
  rw [entropy_eq_zero_of_eq_one (condP_isPMF hp hm) hq, mul_zero]

/-- `Pe > 0` 蕴含 `|β| ≥ 2`（存在与估计值不同的真实取值）。 -/
theorem two_le_card_of_errProb_pos {p : α → β → ℝ} (_hp : IsJointPMF p) (f : α → β)
    (hpe : 0 < errProb p f) : 2 ≤ Fintype.card β := by
  by_contra h
  have h1 : Fintype.card β ≤ 1 := by omega
  have hsub : Subsingleton β := Fintype.card_le_one_iff_subsingleton.mp h1
  have hzero : errProb p f = 0 := by
    unfold errProb
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    rw [ite_eq_left (hsub.allEq (f x) y)]
  linarith

/-- **逐点 Gibbs 比较**：对条件分布 `q = p(·|x)`，比较分布 `r(y) = (y = f x ? c : d)`
（`∑ r ≤ 1`）给出 `H(q) ≤ CE(q, r)`。 -/
theorem entropy_condP_le_gibbs {p : α → β → ℝ} (hp : IsJointPMF p) {f : α → β} {x : α}
    (hx : margP p x ≠ 0) {c d : ℝ} (hc0 : 0 ≤ c) (hd0 : 0 ≤ d)
    (hsum : c + ((Fintype.card β : ℝ) - 1) * d ≤ 1)
    (hcpos : condP p x (f x) ≠ 0 → 0 < c)
    (hdpos : ∀ y : β, y ≠ f x → condP p x y ≠ 0 → 0 < d) :
    entropy (condP p x) ≤
      -(condP p x (f x) * Real.logb 2 c + (1 - condP p x (f x)) * Real.logb 2 d) := by
  set q := condP p x with hqdef
  set r : β → ℝ := fun y => if f x = y then c else d with hrdef
  have hqPMF : IsPMF q := condP_isPMF hp hx
  have hr0 : ∀ y, 0 ≤ r y := by
    intro y
    rw [hrdef]
    change 0 ≤ (if f x = y then c else d)
    split_ifs
    · exact hc0
    · exact hd0
  have hrpos : ∀ y, q y ≠ 0 → 0 < r y := by
    intro y hy
    have hy' : condP p x y ≠ 0 := by
      rw [hqdef] at hy
      exact hy
    rw [hrdef]
    change 0 < (if f x = y then c else d)
    by_cases h : f x = y
    · rw [ite_eq_left h]
      exact hcpos (h.symm ▸ hy')
    · rw [ite_eq_right h]
      exact hdpos y (fun he => h he.symm) hy'
  have hrsum : ∑ y, r y ≤ 1 := by
    have hval : ∑ y, r y = c + ((Fintype.card β : ℝ) - 1) * d := by
      have hsplit : ∀ y : β, r y = d + (if f x = y then c - d else 0) := by
        intro y
        rw [hrdef]
        change (if f x = y then c else d) = d + (if f x = y then c - d else 0)
        by_cases h : f x = y
        · rw [ite_eq_left h, ite_eq_left h]; ring
        · rw [ite_eq_right h, ite_eq_right h]; ring
      calc ∑ y, r y = ∑ y, (d + (if f x = y then c - d else 0)) :=
            Finset.sum_congr rfl fun y _ => hsplit y
        _ = (∑ _y : β, d) + ∑ y : β, (if f x = y then c - d else 0) :=
            Finset.sum_add_distrib
        _ = (Fintype.card β : ℝ) * d + (c - d) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq]
            simp
        _ = c + ((Fintype.card β : ℝ) - 1) * d := by ring
    rw [hval]
    exact hsum
  have hgibbs := klDiv_subprob_nonneg q r hqPMF hr0 hrpos hrsum
  have hce := crossEntropy_eq_entropy_add_kl q r hrpos
  have hle : entropy q ≤ crossEntropy q r := by
    rw [hce]
    linarith
  have hceval : crossEntropy q r =
      -(q (f x) * Real.logb 2 c + (1 - q (f x)) * Real.logb 2 d) := by
    unfold crossEntropy
    have hsplit : ∑ y, q y * Real.logb 2 (r y) =
        (1 - q (f x)) * Real.logb 2 d + q (f x) * Real.logb 2 c := by
      have hpt : ∀ y, q y * Real.logb 2 (r y) =
          q y * Real.logb 2 d + (if f x = y then q y * (Real.logb 2 c - Real.logb 2 d) else 0) := by
        intro y
        rw [hrdef]
        change q y * Real.logb 2 (if f x = y then c else d) =
          q y * Real.logb 2 d + (if f x = y then q y * (Real.logb 2 c - Real.logb 2 d) else 0)
        by_cases h : f x = y
        · rw [ite_eq_left h, ite_eq_left h]; ring
        · rw [ite_eq_right h, ite_eq_right h]; ring
      rw [Finset.sum_congr rfl (fun y _ => hpt y), Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ite_eq_left, ← Finset.sum_mul, hqPMF.sum_eq_one, one_mul]
      ring
    rw [hsplit]
    ring
  rw [hceval] at hle
  simpa [hqdef] using hle

/-- **T6.2 主引理（`Pe > 0`）**：Fano 不等式。 -/
theorem fano_positive {p : α → β → ℝ} (hp : IsJointPMF p) {f : α → β}
    (hpe : 0 < errProb p f) :
    condEntropy p ≤ H2 (errProb p f) + errProb p f * Real.logb 2 ((Fintype.card β - 1 : ℕ) : ℝ) := by
  set E : ℝ := errProb p f with hE
  set supp : Finset α := Finset.univ.filter (fun x => margP p x ≠ 0) with hsupp
  have hmem : ∀ x, x ∈ supp ↔ margP p x ≠ 0 := by
    intro x
    rw [hsupp]
    simp
  have hdrop : ∀ g : α → ℝ, (∀ x, margP p x = 0 → g x = 0) →
      (∑ x ∈ supp, g x) = ∑ x, g x := by
    intro g hg
    rw [hsupp, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : margP p x = 0
    · rw [ite_eq_right (by simp [hx]), hg x hx]
    · rw [ite_eq_left (by simp [hx])]
  have hSuppPe : E = ∑ x ∈ supp, margP p x * (1 - condP p x (f x)) := by
    rw [hE, errProb_eq_sum hp f]
    rw [hdrop (fun x => margP p x * (1 - condP p x (f x))) (by intro x hx; rw [hx]; simp)]
  have hSuppMarg : ∑ x ∈ supp, margP p x = 1 := by
    rw [hdrop (margP p) (fun x hx => hx)]
    exact margP_sum_one hp
  have hSuppComp : ∑ x ∈ supp, margP p x * condP p x (f x) = 1 - E := by
    have hsplit : ∑ x ∈ supp, margP p x * condP p x (f x) +
        ∑ x ∈ supp, margP p x * (1 - condP p x (f x)) = ∑ x ∈ supp, margP p x := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    linarith [hSuppPe, hSuppMarg]
  have hk2 : 2 ≤ Fintype.card β := two_le_card_of_errProb_pos hp f hpe
  have hk1 : 1 ≤ Fintype.card β := by omega
  set k : ℝ := (Fintype.card β : ℝ) with hk
  have hkR : (2 : ℝ) ≤ k := by rw [hk]; exact_mod_cast hk2
  have hkm1 : 0 < k - 1 := by linarith
  have hE0 : 0 < E := hpe
  have hE1 : E ≤ 1 := errProb_le_one hp f
  set c : ℝ := 1 - E with hc
  set d : ℝ := E / (k - 1) with hd
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  have hd0 : 0 ≤ d := by rw [hd]; exact div_nonneg hE0.le hkm1.le
  have hdpos : 0 < d := by rw [hd]; exact div_pos hE0 hkm1
  have hsum_eq : c + (k - 1) * d = 1 := by
    rw [hc, hd]
    field_simp
    ring
  have hcpos : ∀ x ∈ supp, condP p x (f x) ≠ 0 → 0 < c := by
    intro x hx hq
    rw [hc]
    rcases eq_or_lt_of_le hE1 with h1 | h1
    · exfalso
      have hB : ∑ z ∈ supp, margP p z * condP p z (f z) = 0 := by
        linarith [hSuppComp, hc, h1]
      have hterm : margP p x * condP p x (f x) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun z _ =>
          mul_nonneg (margP_nonneg hp z) (condP_nonneg hp z (f z))).mp hB x hx
      rcases mul_eq_zero.mp hterm with h | h
      · exact absurd h ((hmem x).mp hx)
      · exact hq h
    · linarith
  have hle_sum : ∑ x ∈ supp, margP p x * entropy (condP p x) ≤
      ∑ x ∈ supp, margP p x *
        (-(condP p x (f x) * Real.logb 2 c + (1 - condP p x (f x)) * Real.logb 2 d)) := by
    refine Finset.sum_le_sum fun x hx => ?_
    have hm : margP p x ≠ 0 := (hmem x).mp hx
    refine mul_le_mul_of_nonneg_left ?_ (margP_nonneg hp x)
    exact entropy_condP_le_gibbs hp hm hc0 hd0 (le_of_eq hsum_eq) (hcpos x hx)
      (fun y _ _ => hdpos)
  have hRHS : ∑ x ∈ supp, margP p x *
      (-(condP p x (f x) * Real.logb 2 c + (1 - condP p x (f x)) * Real.logb 2 d)) =
      -((1 - E) * Real.logb 2 c + E * Real.logb 2 d) := by
    have hpt : ∀ x, margP p x *
        (-(condP p x (f x) * Real.logb 2 c + (1 - condP p x (f x)) * Real.logb 2 d)) =
        -((margP p x * condP p x (f x)) * Real.logb 2 c) -
          ((margP p x * (1 - condP p x (f x))) * Real.logb 2 d) := by
      intro x
      ring
    rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    have h1 : ∑ x ∈ supp, margP p x * condP p x (f x) = 1 - E := by
      linarith [hSuppComp, hc]
    have h2 : ∑ x ∈ supp, margP p x * (1 - condP p x (f x)) = E := hSuppPe.symm
    rw [h1, h2]
    ring
  have hmain : condEntropy p ≤ -(E * Real.logb 2 E + (1 - E) * Real.logb 2 (1 - E)) +
      E * Real.logb 2 (k - 1) := by
    calc condEntropy p = ∑ x ∈ supp, margP p x * entropy (condP p x) := by
          rw [condEntropy_eq_sum_entropy hp]
          rw [hdrop (fun x => margP p x * entropy (condP p x)) (by intro x hx; rw [hx]; simp)]
      _ ≤ _ := hle_sum
      _ = -((1 - E) * Real.logb 2 c + E * Real.logb 2 d) := hRHS
      _ = _ := by
          rw [hc, hd]
          have hlog : Real.logb 2 (E / (k - 1)) = Real.logb 2 E - Real.logb 2 (k - 1) :=
            Real.logb_div hE0.ne' hkm1.ne'
          rw [hlog]
          ring
  have hcast : ((Fintype.card β - 1 : ℕ) : ℝ) = (Fintype.card β : ℝ) - 1 := by
    exact Nat.cast_sub hk1
  have hH2 : H2 E = -(E * Real.logb 2 E + (1 - E) * Real.logb 2 (1 - E)) := by
    unfold H2
    ring
  rw [hH2]
  rw [show ((Fintype.card β - 1 : ℕ) : ℝ) = k - 1 from by rw [hcast, hk]]
  exact hmain

/-- **T6.2（有限 Fano 不等式）**：`H(Y|X) ≤ H₂(Pe) + Pe log₂(|β|-1)`，
其中 `Pe = ∑_x ∑_y [f x ≠ y] p(x,y)` 是估计器 `f` 的误差概率。 -/
theorem fano_inequality {p : α → β → ℝ} (hp : IsJointPMF p) (f : α → β) :
    condEntropy p ≤ H2 (errProb p f) + errProb p f * Real.logb 2 ((Fintype.card β - 1 : ℕ) : ℝ) := by
  rcases eq_or_lt_of_le (errProb_nonneg hp f) with h0 | hpos
  · rw [condEntropy_eq_zero_of_errProb_zero hp f h0.symm]
    rw [← h0]
    simp [H2]
  · exact fano_positive hp hpos

end FanoMain


/-! ## 6. 局部一致性重构集（R6 定义缺陷的正确载体）

`Common.ReconSet`（及 `ReconSetR`）采用**单见证**语义
`{x | ∃ w ∈ W, ∀ S ∈ J, ∀ i ∈ S, x i = w i}`：要求同一个 `w` 同时解释全部观察。
于是 `r ≥ 1` 时单点观察已把 `x` 钉死成 `w`，得到 `ReconSetR W r = W`（见第 1 节），
**重构缺口只能取 0 / 1 两档**，无法承载 T2.3 与题面 T6.1.1 想要的 `Ŵ_r`。

本节给出标准的**局部一致性**版本（每个观察各自有见证），并证明：

* 单见证 ⇒ 局部一致（**无条件**成立）；反向一般不成立，而且**观察族对子集封闭也不够**
  （`locFamily_one_subset_closed` + `locReconSetR_ne_ReconSetR` 的分离反例）；
* 局部一致性版的**乘积缺口 = max**（`locReconGap_prod_iff`，需两块非空，且非空是数学上必要的）；
* `LocReconSetR` 的缺口取 `[0, n]` 中的所有值（`n ≤ r` 时才回到 `W`），是真正的缺口不变量。 -/

section LocRecon

/-- 局部一致性重构集：`x` 的**每个**观察 `S ∈ J` 各自都能被 `W` 的某个点解释。 -/
def LocReconSet {n : ℕ} (W : Set (Fin n → Bool)) (J : Set (Finset (Fin n))) :
    Set (Fin n → Bool) :=
  {x | ∀ S ∈ J, ∃ w ∈ W, ∀ i ∈ S, x i = w i}

/-- 只允许大小 `≤ r` 的观察时的局部一致性重构集。 -/
def LocReconSetR {n : ℕ} (W : Set (Fin n → Bool)) (r : ℕ) : Set (Fin n → Bool) :=
  LocReconSet W {S | S.card ≤ r}

theorem mem_LocReconSetR_iff {n : ℕ} (W : Set (Fin n → Bool)) (r : ℕ)
    (x : Fin n → Bool) :
    x ∈ LocReconSetR W r ↔ ∀ S : Finset (Fin n), S.card ≤ r → ∃ w ∈ W, ∀ i ∈ S, x i = w i :=
  Iff.rfl

/-- 扩张性：`W ⊆ Ŵ_r`。 -/
theorem subset_LocReconSet {n : ℕ} (W : Set (Fin n → Bool)) (J : Set (Finset (Fin n))) :
    W ⊆ LocReconSet W J := by
  intro x hx S _
  exact ⟨x, hx, fun i _ => rfl⟩

/-- **精确关系（正向）**：单见证 ⇒ 局部一致，**无条件**成立。
反向一般不成立（见 `locReconSetR_ne_ReconSetR`）。 -/
theorem ReconSet_subset_LocReconSet {n : ℕ} (W : Set (Fin n → Bool))
    (J : Set (Finset (Fin n))) : ReconSet W J ⊆ LocReconSet W J := by
  rintro x ⟨w, hw, hag⟩ S hS
  exact ⟨w, hw, fun i hi => hag S hS i hi⟩

/-- 对观察族反单调：`J₂ ⊆ J₁ ⇒ LocReconSet W J₁ ⊆ LocReconSet W J₂`。 -/
theorem LocReconSet_anti {n : ℕ} (W : Set (Fin n → Bool)) {J₁ J₂ : Set (Finset (Fin n))}
    (h : J₂ ⊆ J₁) : LocReconSet W J₁ ⊆ LocReconSet W J₂ := by
  rintro x hx S hS
  exact hx S (h hS)

/-- `r` 增大 ⇒ 局部重构集变小。 -/
theorem LocReconSetR_anti {n : ℕ} (W : Set (Fin n → Bool)) {r r' : ℕ} (h : r ≤ r') :
    LocReconSetR W r' ⊆ LocReconSetR W r := by
  unfold LocReconSetR
  exact LocReconSet_anti W fun S hS => le_trans hS h

/-- `r ≥ n` 时局部重构集回到 `W`：缺口是 `[0, n]` 中的真实不变量（对比单见证版的 0/1）。 -/
theorem LocReconSetR_eq_self_of_card_le {n : ℕ} (W : Set (Fin n → Bool)) {r : ℕ}
    (hr : n ≤ r) : LocReconSetR W r = W := by
  apply le_antisymm
  · intro x hx
    rw [mem_LocReconSetR_iff] at hx
    obtain ⟨w, hw, hag⟩ := hx Finset.univ (by simpa using hr)
    have hxw : x = w := funext fun i => hag i (Finset.mem_univ i)
    rwa [hxw]
  · exact subset_LocReconSet W _

/-- 空约束集的局部重构集是空集。 -/
theorem LocReconSetR_empty {n : ℕ} (r : ℕ) :
    LocReconSetR (∅ : Set (Fin n → Bool)) r = ∅ := by
  ext x
  constructor
  · intro hx
    obtain ⟨w, hw, -⟩ := (mem_LocReconSetR_iff (∅ : Set (Fin n → Bool)) r x).mp hx ∅ (by simp)
    exact hw
  · intro hx
    simp at hx

/-- **T6.1.1（局部一致性版：乘积缺口取 max）**：
乘积约束可局部重构当且仅当两块各自可局部重构。

非空假设 `h1, h2` 是**数学上必需的**（不是弱化）：若 `W2 = ∅`，乘积约束是空集，
而空集的局部重构集仍是空集（平凡可重构），但 `W1` 可以有非零缺口；
形式化反例见 `locReconGap_prod_needs_nonempty`。 -/
theorem locReconGap_prod_iff {n m : ℕ} {W1 : Set (Fin n → Bool)} {W2 : Set (Fin m → Bool)}
    (h1 : W1.Nonempty) (h2 : W2.Nonempty) (r : ℕ) :
    LocReconSetR (prodW W1 W2) r = prodW W1 W2 ↔
      LocReconSetR W1 r = W1 ∧ LocReconSetR W2 r = W2 := by
  constructor
  · intro hprod
    constructor
    · apply le_antisymm
      · intro x1 hx1
        obtain ⟨x2, hx2⟩ := h2
        have hjoin : join x1 x2 ∈ LocReconSetR (prodW W1 W2) r := by
          rw [mem_LocReconSetR_iff]
          intro S hS
          rw [mem_LocReconSetR_iff] at hx1
          obtain ⟨w1, hw1, hag1⟩ := hx1 (leftIdx S) (le_trans (card_leftIdx_le S) hS)
          refine ⟨join w1 x2, ⟨by simpa using hw1, by simpa using hx2⟩, ?_⟩
          intro i hi
          exact (agree_of_parts (x := join x1 x2) (a := w1) (b := x2)
            (fun j hj => by simpa using (hag1 j hj).symm) (fun j _ => by simp) i hi).symm
        rw [hprod] at hjoin
        simpa using hjoin.1
      · exact subset_LocReconSet W1 _
    · apply le_antisymm
      · intro x2 hx2
        obtain ⟨x1, hx1⟩ := h1
        have hjoin : join x1 x2 ∈ LocReconSetR (prodW W1 W2) r := by
          rw [mem_LocReconSetR_iff]
          intro S hS
          rw [mem_LocReconSetR_iff] at hx2
          obtain ⟨w2, hw2, hag2⟩ := hx2 (rightIdx S) (le_trans (card_rightIdx_le S) hS)
          refine ⟨join x1 w2, ⟨by simpa using hx1, by simpa using hw2⟩, ?_⟩
          intro i hi
          exact (agree_of_parts (x := join x1 x2) (a := x1) (b := w2)
            (fun j _ => by simp) (fun j hj => by simpa using (hag2 j hj).symm) i hi).symm
        rw [hprod] at hjoin
        simpa using hjoin.2
      · exact subset_LocReconSet W2 _
  · rintro ⟨hw1, hw2⟩
    apply le_antisymm
    · intro x hx
      rw [mem_LocReconSetR_iff] at hx
      have hm1 : projL x ∈ LocReconSetR W1 r := by
        rw [mem_LocReconSetR_iff]
        intro S1 hS1
        have hS : (S1.image (Fin.castAdd m)).card ≤ r := by
          rw [Finset.card_image_of_injective _ (Fin.castAdd_injective n m)]
          exact hS1
        obtain ⟨w, hw, hag⟩ := hx (S1.image (Fin.castAdd m)) hS
        exact ⟨projL w, hw.1, fun i hi =>
          hag (Fin.castAdd m i) (Finset.mem_image.mpr ⟨i, hi, rfl⟩)⟩
      rw [hw1] at hm1
      have hm2 : projR x ∈ LocReconSetR W2 r := by
        rw [mem_LocReconSetR_iff]
        intro S2 hS2
        have hS : (S2.image (Fin.natAdd n)).card ≤ r := by
          rw [Finset.card_image_of_injective _ (Fin.natAdd_injective m n)]
          exact hS2
        obtain ⟨w, hw, hag⟩ := hx (S2.image (Fin.natAdd n)) hS
        exact ⟨projR w, hw.2, fun j hj =>
          hag (Fin.natAdd n j) (Finset.mem_image.mpr ⟨j, hj, rfl⟩)⟩
      rw [hw2] at hm2
      exact ⟨hm1, hm2⟩
    · exact subset_LocReconSet (prodW W1 W2) _

/-- `r = 1` 时若 `W` 非空且每个单点投影都是满的，则局部重构集是全集。
（`n = 3` 偶校验码即满足此条件；下面的 `Wrep` 是其 `n = 2` 版本。） -/
theorem locReconSetR_one_eq_univ_of_full {n : ℕ} {W : Set (Fin n → Bool)}
    (hne : W.Nonempty) (hfull : ∀ (i : Fin n) (b : Bool), ∃ w ∈ W, w i = b) :
    LocReconSetR W 1 = Set.univ := by
  ext x
  rw [mem_LocReconSetR_iff]
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _ S hS
    rcases Nat.lt_or_ge S.card 1 with h0 | h1
    · have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hS0
      obtain ⟨w, hw⟩ := hne
      exact ⟨w, hw, by simp⟩
    · have hcard : S.card = 1 := le_antisymm hS h1
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
      obtain ⟨w, hw, hwv⟩ := hfull i (x i)
      exact ⟨w, hw, fun j hj => by
        rw [Finset.mem_singleton] at hj
        subst hj
        exact hwv.symm⟩

/-- 反例所用的观察族 `{S | S.card ≤ 1}` 对子集封闭：
**子集封闭性不足以**让局部一致性退回单见证语义（见 `locReconSetR_ne_ReconSetR`）。 -/
theorem locFamily_one_subset_closed {n : ℕ} :
    ∀ S T : Finset (Fin n), S.card ≤ 1 → T ⊆ S → T.card ≤ 1 := by
  intro S T hS hsub
  exact le_trans (Finset.card_le_card hsub) hS

/-- 2 位重复码（偶校验码在 `n = 2` 的形式）：`W = {x | x 0 = x 1}`。 -/
def Wrep : Set (Fin 2 → Bool) := {x | x 0 = x 1}

/-- 不属于重复码的字 `(0,1)`。 -/
def repBad : Fin 2 → Bool := fun i => if (i : ℕ) = 0 then false else true

theorem repBad_not_mem : repBad ∉ Wrep := by
  simp [Wrep, repBad]

theorem locReconSetR_rep : LocReconSetR Wrep 1 = Set.univ := by
  apply locReconSetR_one_eq_univ_of_full
  · exact ⟨fun _ => false, by simp [Wrep]⟩
  · intro i b
    exact ⟨fun _ => b, by simp [Wrep], rfl⟩

/-- **单见证 vs 局部一致性的严格分离**：`n = 2` 重复码、`r = 1` 时
`LocReconSetR W 1 = univ ≠ W = ReconSetR W 1`。
直观：`(0,1)` 的每个单点投影都被 `W` 解释（局部一致），但没有单个 `w ∈ W`
同时解释两个单点（非单见证）。这正是 T2.3(3) 偶校验码反例的 `n = 2` 形式。 -/
theorem locReconSetR_ne_ReconSetR :
    LocReconSetR Wrep 1 ≠ ReconSetR Wrep 1 := by
  rw [locReconSetR_rep, ReconSetR_eq_self_of_one_le Wrep le_rfl]
  intro hEq
  exact repBad_not_mem (hEq ▸ Set.mem_univ repBad)

/-- **非空假设不可去（形式化反例）**：取 `W2 = ∅`，则乘积约束是空集、局部重构集也是空集，
乘积平凡可重构；但 `W1 = 重复码` 在 `r = 1` 时确实有缺口。 -/
theorem locReconGap_prod_needs_nonempty :
    ¬ (∀ (W1 : Set (Fin 2 → Bool)) (W2 : Set (Fin 0 → Bool)) (r : ℕ),
        LocReconSetR (prodW W1 W2) r = prodW W1 W2 →
        LocReconSetR W1 r = W1 ∧ LocReconSetR W2 r = W2) := by
  intro h
  have hprod : LocReconSetR (prodW Wrep (∅ : Set (Fin 0 → Bool))) 1 =
      prodW Wrep (∅ : Set (Fin 0 → Bool)) := by
    rw [show prodW Wrep (∅ : Set (Fin 0 → Bool)) = ∅ from by
      ext x
      exact ⟨fun hx => hx.2, fun hx => by simp at hx⟩]
    exact LocReconSetR_empty 1
  have hgap : LocReconSetR Wrep 1 ≠ Wrep := by
    rw [locReconSetR_rep]
    intro hEq
    exact repBad_not_mem (hEq ▸ Set.mem_univ repBad)
  exact hgap (h Wrep ∅ 1 hprod).1

end LocRecon
end MathlibEnv.Track6a
