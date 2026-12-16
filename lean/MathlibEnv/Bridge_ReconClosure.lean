/-
# MathlibEnv.Bridge_ReconClosure

**这些是新命题，不是 Mathlib 的复用/改写。**
来源：检索线探针 `<build-workspace>/scratch\research\probe3_bridge.lean`（Lead 已独立复核：EXIT=0，
公理仅 `propext / Classical.choice / Quot.sound`），现予以固化。

核心结构事实：对观察族 `J : Set (Finset (Fin n))`，令 `U = ⋃_{S ∈ J} S`（本文件的 `obsUnion J`）。
则「`x` 与 `w` 在 `J` 的每个观察窗上一致」⟺「`x` 与 `w` 在 `U` 上一致」。
于是 `ReconSet W J` 只依赖 `U`，并且恰是商映射 `x ↦ x|_U` 下的**饱和化**：
`ReconSet W J = (·|_U) ⁻¹' ((·|_U) '' W)`。

认识论语义：观察族携带的可重构性信息只等于「被观察坐标的并」；
**把两个观察族并起来 = 信息合并 ⇒ 重构集只会变小（取交，单向）**；
而 `W`（可能世界整体）的并则在重构集上**分配**（析取是自由的）。
-/
import MathlibEnv.Common

namespace MathlibEnv.Bridge

variable {n : ℕ}

/-! ## 1. 观察族的有效坐标（并集） -/

/-- 观察族 `J` 的有效坐标集：所有观察窗的并。
认识论语义：这是「真正被看到过」的坐标集合；重构语义只依赖它。 -/
noncomputable def obsUnion (J : Set (Finset (Fin n))) : Finset (Fin n) := by
  classical
  exact Finset.univ.biUnion (fun S => if S ∈ J then S else ∅)

/-- `i` 属于 `obsUnion J` 当且仅当它落在 `J` 的某个观察窗里。 -/
theorem mem_obsUnion {J : Set (Finset (Fin n))} {i : Fin n} :
    i ∈ obsUnion J ↔ ∃ S ∈ J, i ∈ S := by
  classical
  unfold obsUnion
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨S, -, hS⟩
    by_cases h : S ∈ J
    · exact ⟨S, h, by simpa [h] using hS⟩
    · simp [h] at hS
  · rintro ⟨S, hS, hi⟩
    exact ⟨S, Finset.mem_univ S, by simpa [hS] using hi⟩

/-! ## 2. 观察一致性坍缩 -/

/-- **观察一致性坍缩**：在「`J` 的每个观察窗上一致」与「在并集 `⋃J` 上一致」之间，
两种一致性刻画完全相同。
认识论语义：一族局部观察窗所强制的区分，等价于它们并集所强制的区分；
观察窗的**分组方式**不产生任何额外区分。 -/
theorem agree_iff_agree_obsUnion {J : Set (Finset (Fin n))} {x w : Fin n → Bool} :
    (∀ S ∈ J, ∀ i ∈ S, x i = w i) ↔ ∀ i ∈ obsUnion J, x i = w i := by
  constructor
  · intro h i hi
    rcases mem_obsUnion.mp hi with ⟨S, hS, hiS⟩
    exact h S hS i hiS
  · intro h S hS i hi
    exact h i (mem_obsUnion.mpr ⟨S, hS, hi⟩)

/-! ## 3. 观察族坍缩：`ReconSet` 只依赖观察族的并 -/

/-- **观察族坍缩（∀ 形式）**：`ReconSet W J` 与「只用并集 `⋃J` 作单个观察窗」给出的重构集相同。
认识论语义：重构语义遗忘观察窗的分组结构，只记得被观察坐标的并。 -/
theorem ReconSet_eq_obsUnion (W : Set (Fin n → Bool)) (J : Set (Finset (Fin n))) :
    ReconSet W J = {x | ∃ w ∈ W, ∀ i ∈ obsUnion J, x i = w i} := by
  have hdef : ReconSet W J = {x | ∃ w ∈ W, ∀ S ∈ J, ∀ i ∈ S, x i = w i} := rfl
  rw [hdef]
  ext x
  constructor
  · rintro ⟨w, hw, h⟩
    exact ⟨w, hw, agree_iff_agree_obsUnion.mp h⟩
  · rintro ⟨w, hw, h⟩
    exact ⟨w, hw, agree_iff_agree_obsUnion.mpr h⟩

/-- 观察限制映射 `x ↦ x|_U`。 -/
def restrictObs (U : Finset (Fin n)) (x : Fin n → Bool) : U → Bool := fun i => x i.1

/-- **观察族坍缩（原像形式）**：`ReconSet W J = (·|_⋃J) ⁻¹' ((·|_⋃J) '' W)`。
认识论语义：重构集恰是「被观察投影相同」的等价类的并——即 `W` 在该商映射下的饱和化；
不可重构的差异恰好是商映射的纤维。 -/
theorem ReconSet_eq_preimage (W : Set (Fin n → Bool)) (J : Set (Finset (Fin n))) :
    ReconSet W J = restrictObs (obsUnion J) ⁻¹' (restrictObs (obsUnion J) '' W) := by
  rw [ReconSet_eq_obsUnion]
  ext x
  constructor
  · rintro ⟨w, hw, h⟩
    exact ⟨w, hw, funext fun i => (h i.1 i.2).symm⟩
  · rintro ⟨w, hw, h⟩
    exact ⟨w, hw, fun i hi => (congrFun h ⟨i, hi⟩).symm⟩

/-! ## 4. 观察族合并：重构集取交（单向） -/

/-- **观察族合并（单向包含）**：把两个观察族并起来，重构集只会变小（取交）。
即 `ReconSet W (J₁ ∪ J₂) ⊆ ReconSet W J₁ ∩ ReconSet W J₂`。
认识论语义：**信息合并后能确定的东西 = 各自能确定的东西的交集**；
合并观察只会加强区分、不会削弱。

注：这里的包含一般是**严格**的，等号不成立。反例：`n = 2`、`W = {(0,0),(1,1)}`、
`J₁ = {{0}}`、`J₂ = {{1}}`。点 `(1,0)` 在右边（对 `J₁` 取 `(1,1)` 作见证、对 `J₂` 取 `(0,0)` 作见证，
每个窗各自都有见证），但不在左边（`W` 中没有任何一个点同时在两个坐标上与 `(1,0)` 一致）。
这正是「局部一致性 ⇏ 全局一致性」的集合版：合并观察时**见证不能跨族拼接**。 -/
theorem ReconSet_union_family_subset (W : Set (Fin n → Bool))
    (J₁ J₂ : Set (Finset (Fin n))) :
    ReconSet W (J₁ ∪ J₂) ⊆ ReconSet W J₁ ∩ ReconSet W J₂ :=
  fun _ hx =>
    ⟨ReconSet_anti W Set.subset_union_left hx, ReconSet_anti W Set.subset_union_right hx⟩

/-! ## 5. 约束整体的并分配 -/

/-- **对约束整体的并分配律**：`ReconSet (W₁ ∪ W₂) J = ReconSet W₁ J ∪ ReconSet W₂ J`。
认识论语义：**析取（"或"）在可重构性下是自由的**——知道每个分支各自能重构什么，
就知道"或"能重构什么；对比 §4，**合取/信息合并则要付代价**（只能取交，且一般严格）。 -/
theorem ReconSet_union (W₁ W₂ : Set (Fin n → Bool)) (J : Set (Finset (Fin n))) :
    ReconSet (W₁ ∪ W₂) J = ReconSet W₁ J ∪ ReconSet W₂ J := by
  ext x
  change (∃ w ∈ W₁ ∪ W₂, ∀ S ∈ J, ∀ i ∈ S, x i = w i) ↔
    (∃ w ∈ W₁, ∀ S ∈ J, ∀ i ∈ S, x i = w i) ∨
      (∃ w ∈ W₂, ∀ S ∈ J, ∀ i ∈ S, x i = w i)
  constructor
  · rintro ⟨w, hw, hag⟩
    rcases hw with hw | hw
    · exact Or.inl ⟨w, hw, hag⟩
    · exact Or.inr ⟨w, hw, hag⟩
  · rintro (⟨w, hw, hag⟩ | ⟨w, hw, hag⟩)
    · exact ⟨w, Or.inl hw, hag⟩
    · exact ⟨w, Or.inr hw, hag⟩

/-! ## 6. 饱和集对补集封闭 -/

/-- **饱和集对补集封闭**：若 `W` 已被完全重构（`ReconSet W J = W`），则其补集也可被完全重构。
认识论语义：**可识别性对逻辑否定是自由的**——「能确定 W」⟺「能确定 W 的否定」；
可重构/不可重构的二分在饱和族上是稳定的（这些不动点进一步构成布尔代数）。 -/
theorem ReconSet_compl_of_fixed (W : Set (Fin n → Bool)) (J : Set (Finset (Fin n)))
    (hW : ReconSet W J = W) : ReconSet Wᶜ J = Wᶜ := by
  apply le_antisymm
  · rintro x ⟨w, hw, hag⟩ hx
    have hwW : w ∈ ReconSet W J := by
      refine ⟨x, hx, fun S hS i hi => (hag S hS i hi).symm⟩
    rw [hW] at hwW
    exact hw hwW
  · exact subset_ReconSet Wᶜ J

/-! ## 7. 接入 Mathlib 的闭包算子类型类 -/

/-- `W ↦ ReconSet W J` 是 Mathlib 意义下的闭包算子（扩展、单调、幂等）。 -/
def reconClosure (J : Set (Finset (Fin n))) : ClosureOperator (Set (Fin n → Bool)) :=
  ClosureOperator.mk' (fun W => ReconSet W J)
    (fun _ _ h => ReconSet_mono h J)
    (fun W => subset_ReconSet W J)
    (fun W => le_of_eq (ReconSet_idem W J))

/-- **闭包算子一般定理的迁移**：`ReconSet (Ŵ₁ ∪ Ŵ₂) J = ReconSet (W₁ ∪ W₂) J`。
这是 Mathlib `ClosureOperator.closure_sup_closure` 在 `ReconSet` 上的特例，
Common 中没有这条；它说的是**反复重构不产生新信息**，且「重构」与「并」可交换。 -/
theorem ReconSet_closure_union_closure (W₁ W₂ : Set (Fin n → Bool))
    (J : Set (Finset (Fin n))) :
    ReconSet (ReconSet W₁ J ∪ ReconSet W₂ J) J = ReconSet (W₁ ∪ W₂) J :=
  (reconClosure J).closure_sup_closure W₁ W₂

end MathlibEnv.Bridge
