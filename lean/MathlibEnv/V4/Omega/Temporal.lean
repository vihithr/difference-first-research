/-
# MathlibEnv.V4.Omega.Temporal — Ω5.3：同一时刻能重构身份，跨时刻就能认出「还是它」吗？

**场景.** 两帧各有 `n` 个可区分位置；跨帧的真实对应 `π : Fin n ≃ Fin n` 对观察者未知。
观察者拿到的帧内资料是两帧各自的**完整内部差异关系**（一个帧内结构关系），
但**没有任何跨时标记**——资料类型 `FrameData n` 里根本没有跨帧分量。

**结论（本文件形式化）.**
1. `o5_temporal_twins`：`n = 2` 时存在一份帧内资料，它同时与恒等对应和互换对应相容
   （两帧内部关系都是全关系 = 完全图区分），但「第一帧的左点在第二帧仍在左边」
   对恒等为真、对互换为假。**所以跨时刻的同一性不是帧内资料的内蕴性质**：
   再完备的帧内差异表也不能告诉你哪个点是「刚才那个点」。
   `o5_temporal_no_unique_image` 把该否命题推广到任意 `n ≥ 2`：
   总有某个位置的像在两种相容对应下不同。
2. `o5_matching_cost`：若一次查询可指定第一帧的一个位置并换回它在第二帧的真实像，
   则最坏情形下恢复整张双射**恰需** `n - 1` 次查询（`n ≥ 1`）：
   * 上界 `o5_matching_upper`：问 `n - 1` 个位置，最后一个位置由消去法确定
     （`o5_matching_upper_at` 进一步说明查询表恰为「除 `i₀` 外的全部位置」）；
   * 下界 `o5_matching_lower`：问 `n - 2` 个位置后总可互换两个未问位置，
     至少留下两个都相容的对应。注意一次回答是一个完整位置（`n` 种可能，
     候选对应共 `n!` 种，见 `o5_candidate_count`），不是一比特，
     故不能套用比特计数的信息论下界，必须按置换的结构计数。
3. `o5_matching_orbits`：若已知两帧间**至少有一个**保结构同构 `g₀`，则全部同构恰是
   `{ a.trans g₀ | a ∈ Aut(源结构) }`，即自同构群的一个（左）陪集
   （集合版 `o5_matching_orbit_coset`，有限计数版 `o5_matching_orbit_card`，
   陪集坐标唯一性 `o5_matching_orbits_unique`）。
   再用若干次点匹配固定位置集 `A` 之后，剩余的同构恰是 `g₀` 与 `A` 的逐点稳定子的复合
   （`o5_matching_stabilizer`、`o5_matching_stabilizer_coset`，
   计数即剩余候选数 = 稳定子大小 `o5_matching_stabilizer_card`）；
   匹配全部位置则剩余对应唯一（`o5_matching_univ_unique`）。

**与 V4-G3 的接口（文字，未在此形式化，标 PARTIAL）.**
一次跨时点匹配就等价于钉住一个「锚点」；匹配 `k` 个位置后剩下的可能对应数等于
`A` 的逐点稳定子大小，这正是「锚点代价」中尚未固定的对称性维度。
`o5_matching_cost` 说清 `n` 个位置至少需要 `n - 1` 个锚点才能把陪集收缩到单点，
即锚点预算的下界由源结构的稳定子链决定；把该链的代价逐层计入 V4-G3 的
总锚点成本（含每层查询的回答长度）不在本文件的作用域内，此处只给接口说明。

本文件直接依赖仅为 `MathlibEnv.V4.Core`（→ Mathlib），不引入任何 Ω5.3 专用的外部假设。
全部陈述均为完整量词；证明不使用占位，也不添加任何新公设。
-/
import MathlibEnv.V4.Core

open Finset
open scoped BigOperators

namespace MathlibEnv.V4.Omega

/-! ## 1. 帧内差异资料与跨时刻的孪生 -/

/-- 两帧的帧内差异资料：源帧与目标帧各自的**内部**差异关系。
    注意这里没有、也不可能有任何跨帧分量：这正是「无跨时标记」。 -/
structure FrameData (n : ℕ) where
  /-- 源帧内部差异关系：`relSrc i j` 表示位置 `i` 与 `j` 在源帧内部可区分。 -/
  relSrc : Fin n → Fin n → Prop
  /-- 目标帧内部差异关系：`relTgt i j` 表示位置 `i` 与 `j` 在目标帧内部可区分。 -/
  relTgt : Fin n → Fin n → Prop

/-- 跨帧对应 `π` 与资料**相容**：`π` 把源帧的内部差异关系逐对搬到目标帧。
    这就是「观察者认为 `π` 可能是真实对应」的全部判据。 -/
def ConsistentWith {n : ℕ} (data : FrameData n) (π : Fin n ≃ Fin n) : Prop :=
  ∀ i j, data.relSrc i j ↔ data.relTgt (π i) (π j)

/-- 两帧的内部差异关系都是「完全图区分」：任意两个不同位置内部都可区分。
    这是任务书中「完整内部差异表」的最强形式。 -/
def fullFrameData (n : ℕ) : FrameData n where
  relSrc := fun _ _ => True
  relTgt := fun _ _ => True

/-- 完全图区分资料与**任意**双射都相容：删掉跨时标记后，内部资料不再约束对应。 -/
theorem consistentWith_fullFrameData {n : ℕ} (π : Fin n ≃ Fin n) :
    ConsistentWith (fullFrameData n) π := by
  intro i j
  simp [fullFrameData]

/-- 「第一帧的位置 `0`（左点）在第二帧中仍是位置 `0`（左边）」。
    这是一个关于跨帧对应的命题，而不是关于帧内资料的命题。 -/
def LeftStaysLeft (π : Fin 2 ≃ Fin 2) : Prop :=
  π 0 = 0

/-- 与资料相容的全部对应组成的有穷集合（`Fin n` 上置换有限）。 -/
noncomputable def consistentWithSet {n : ℕ} (data : FrameData n) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun π => ConsistentWith data π

theorem mem_consistentWithSet {n : ℕ} {data : FrameData n} {π : Equiv.Perm (Fin n)} :
    π ∈ consistentWithSet data ↔ ConsistentWith data π := by
  classical
  simp [consistentWithSet]

/-- **Ω5.3-1（时孪生）**：存在一份帧内资料以及两个与之都相容、且互不相同的跨帧对应，
    使「左点仍在左边」对其中一个为真、对另一个为假。
    因此「还是同一个对象」不能由任何只读帧内资料的判据给出：
    恒等与互换产生**完全相同**的帧内资料（两帧内部关系都是全关系）。 -/
theorem o5_temporal_twins :
    ∃ (data : FrameData 2) (π₁ π₂ : Fin 2 ≃ Fin 2),
      π₁ ≠ π₂ ∧ ConsistentWith data π₁ ∧ ConsistentWith data π₂ ∧
        LeftStaysLeft π₁ ∧ ¬ LeftStaysLeft π₂ := by
  refine ⟨fullFrameData 2, Equiv.refl (Fin 2), Equiv.swap 0 1, ?_, ?_, ?_, ?_, ?_⟩
  · -- 恒等与互换是两个不同的对应
    intro h
    have h0 : (Equiv.refl (Fin 2) : Equiv.Perm (Fin 2)) 0 =
        (Equiv.swap (0 : Fin 2) 1) 0 := by rw [h]
    simp only [Equiv.refl_apply, Equiv.swap_apply_left] at h0
    exact absurd h0 (by decide)
  · exact consistentWith_fullFrameData _
  · exact consistentWith_fullFrameData _
  · rfl
  · -- 互换把左点送到右边
    have h1 : (Equiv.swap (0 : Fin 2) 1) 0 = 1 := Equiv.swap_apply_left (0 : Fin 2) 1
    intro h
    rw [LeftStaysLeft, h1] at h
    exact absurd h (by decide)

/-- 完全图区分资料下，相容对应的集合恰是全部置换：观察者面对的资料对任何对应都不设限。 -/
theorem o5_temporal_twins_set :
    consistentWithSet (fullFrameData 2) = (Finset.univ : Finset (Equiv.Perm (Fin 2))) := by
  classical
  ext π
  simp [mem_consistentWithSet, consistentWith_fullFrameData]

/-- 完全图区分资料下相容对应恰有 `2 = 2!` 个，而它们的「左点仍在左边」答案两种都出现。 -/
theorem o5_temporal_twins_card :
    (consistentWithSet (fullFrameData 2)).card = 2 := by
  classical
  rw [o5_temporal_twins_set, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  decide

/-- **一般 `n ≥ 2` 的否命题**：完全图区分的帧内资料与任何对应都相容，
    因此总存在两个相容对应，它们在某个位置上给出不同的像。
    换言之，「跨时刻的同一性」对任何 `n ≥ 2` 都不由帧内资料决定，
    `o5_temporal_twins` 的两点情形只是一个最小见证。 -/
theorem o5_temporal_no_unique_image {n : ℕ} (hn : 2 ≤ n) :
    ∃ (data : FrameData n) (i : Fin n) (π₁ π₂ : Fin n ≃ Fin n),
      π₁ ≠ π₂ ∧ ConsistentWith data π₁ ∧ ConsistentWith data π₂ ∧ π₁ i ≠ π₂ i := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have hval : (i : ℕ) = (j : ℕ) := congrArg Fin.val h
    simp only [i, j] at hval
    omega
  refine ⟨fullFrameData n, i, Equiv.refl (Fin n), Equiv.swap i j, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 : (Equiv.refl (Fin n)) i = (Equiv.swap i j) i := by rw [h]
    simp only [Equiv.refl_apply, Equiv.swap_apply_left] at h0
    exact hij h0
  · exact consistentWith_fullFrameData _
  · exact consistentWith_fullFrameData _
  · simp only [Equiv.refl_apply, Equiv.swap_apply_left]
    exact hij

/-! ## 2. 跨时匹配的查询代价：恰好 `n - 1` 次 -/

/-- 一次查询是一个「第一帧位置 ↦ 第二帧位置」的回答；一次查询的回答表是这些对的有穷集合。 -/
abbrev AnswerSheet (n : ℕ) := Finset (Fin n × Fin n)

/-- 与回答表 `Q` 相容的全部置换：在每个被查询的位置上取值与回答一致。 -/
noncomputable def consistentPerms {n : ℕ} (Q : AnswerSheet n) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∀ q ∈ Q, σ q.1 = q.2

theorem mem_consistentPerms {n : ℕ} {Q : AnswerSheet n} {σ : Equiv.Perm (Fin n)} :
    σ ∈ consistentPerms Q ↔ ∀ q ∈ Q, σ q.1 = q.2 := by
  classical
  simp [consistentPerms]

/-- **消去法引理**：两个置换若在一个位置 `i₀` 之外处处一致，则它们相同。
    证明：`σ.symm (π i₀)` 只能等于 `i₀`，否则与「`i₀` 之外一致」矛盾。 -/
theorem perm_eq_of_agree_off_singleton {α : Type*} (σ π : Equiv.Perm α) (i₀ : α)
    (h : ∀ i, i ≠ i₀ → σ i = π i) : σ = π := by
  refine Equiv.ext fun i => ?_
  by_cases hi : i = i₀
  · rw [hi]
    have hsymm : σ.symm (π i₀) = i₀ := by
      by_contra hne
      have h1 : σ (σ.symm (π i₀)) = π (σ.symm (π i₀)) := h _ hne
      rw [Equiv.apply_symm_apply] at h1
      exact hne (π.injective h1).symm
    have hstep : σ i₀ = σ (σ.symm (π i₀)) := by rw [hsymm]
    rw [hstep, Equiv.apply_symm_apply]
  · exact h i hi

/-- **上界（消去法）**：把除 `i₀` 之外的 `n - 1` 个位置都问一遍，整张双射即被唯一确定，
    最后一个位置由排除法得到。查询表恰有 `n - 1` 个不同位置（未被问的只有 `i₀`）。 -/
theorem o5_matching_upper_at {n : ℕ} (i₀ : Fin n) (π : Equiv.Perm (Fin n)) :
    ∃ Q : AnswerSheet n, Q.card = n - 1 ∧ Q.image Prod.fst = Finset.univ.erase i₀ ∧
      consistentPerms Q = {π} := by
  classical
  let S : Finset (Fin n) := Finset.univ.erase i₀
  let Q : AnswerSheet n := S.image (fun i : Fin n => (i, π i))
  have hS : S.card = n - 1 := by
    rw [show S = Finset.univ.erase i₀ from rfl, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin]
  have hQ : Q.card = n - 1 := by
    rw [show Q.card = S.card from
      Finset.card_image_of_injective S (f := fun i : Fin n => (i, π i)) (by
        intro i j hij
        exact congrArg Prod.fst hij), hS]
  have hpos : Q.image Prod.fst = Finset.univ.erase i₀ := by
    have h1 : Q.image Prod.fst = S.image id := by
      rw [show Q = S.image (fun i : Fin n => (i, π i)) from rfl, Finset.image_image]
      rfl
    rw [h1, Finset.image_id]
  refine ⟨Q, hQ, hpos, ?_⟩
  ext σ
  rw [mem_consistentPerms, Finset.mem_singleton]
  constructor
  · intro hσ
    refine perm_eq_of_agree_off_singleton σ π i₀ ?_
    intro i hi
    have hmem : (i, π i) ∈ Q := by
      refine Finset.mem_image.mpr ⟨i, ?_, rfl⟩
      exact Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
    exact hσ (i, π i) hmem
  · rintro rfl
    intro q hq
    obtain ⟨i, -, hq'⟩ := Finset.mem_image.mp hq
    -- 目标 `π ((i, π i).1) = (i, π i).2` 即 `π i = π i`
    rw [← hq']

/-- **Ω5.3-2 上界**：`n ≥ 1` 时，`n - 1` 次「点对应」查询足以唯一确定整张双射。 -/
theorem o5_matching_upper {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    ∃ Q : AnswerSheet n, Q.card = n - 1 ∧ consistentPerms Q = {π} := by
  obtain ⟨Q, hQ, -, huniq⟩ := o5_matching_upper_at ⟨0, hn⟩ π
  exact ⟨Q, hQ, huniq⟩

/-- **Ω5.3-2 下界**：`n ≥ 2` 时，任意至多 `n - 2` 个查询的回答之后，
    与全部回答相容的置换总有两个（把两个没问过的位置互换即可）。
    查询回答是完整位置而非一比特，因此这里的计数是置换的结构计数。 -/
theorem o5_matching_lower {n : ℕ} (hn : 2 ≤ n) (π : Equiv.Perm (Fin n))
    (Q : AnswerSheet n) (hπ : π ∈ consistentPerms Q) (hQ : Q.card ≤ n - 2) :
    ∃ σ ∈ consistentPerms Q, σ ≠ π := by
  classical
  -- 被查询过的位置集合至多 `n - 2` 个，因此至少有两个位置从未被查询。
  let S : Finset (Fin n) := Q.image Prod.fst
  have hS : S.card ≤ n - 2 := Finset.card_image_le.trans hQ
  have hcomp : 2 ≤ (Finset.univ \ S).card := by
    have h := Finset.card_sdiff_of_subset (s := S) (t := Finset.univ) (Finset.subset_univ S)
    rw [h, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ S).card)
  have haS : a ∉ S := (Finset.mem_sdiff.mp ha).2
  have hbS : b ∉ S := (Finset.mem_sdiff.mp hb).2
  -- 交换 `a` 与 `b` 后再接上真实对应 `π`：被查询位置上两者一致，但在 `b` 上不同。
  refine ⟨(Equiv.swap a b).trans π, ?_, ?_⟩
  · rw [mem_consistentPerms]
    intro q hq
    have hqS : q.1 ∈ S := Finset.mem_image.mpr ⟨q, hq, rfl⟩
    have hqa : q.1 ≠ a := fun h => haS (h ▸ hqS)
    have hqb : q.1 ≠ b := fun h => hbS (h ▸ hqS)
    have hfix : (Equiv.swap a b) q.1 = q.1 := Equiv.swap_apply_of_ne_of_ne hqa hqb
    rw [Equiv.trans_apply, hfix]
    exact (mem_consistentPerms.mp hπ) q hq
  · intro hσ
    have h2 : ((Equiv.swap a b).trans π) b = π a := by
      rw [Equiv.trans_apply, Equiv.swap_apply_right]
    rw [hσ] at h2
    exact hab (π.injective h2).symm

/-- **Ω5.3-2（精确代价）**：`n ≥ 2` 时最坏情形下恢复整张双射恰需 `n - 1` 次查询：
    `n - 1` 次足够（消去法），`n - 2` 次绝不够（互换两个未查询位置）。 -/
theorem o5_matching_cost {n : ℕ} (hn : 2 ≤ n) :
    (∀ π : Equiv.Perm (Fin n), ∃ Q : AnswerSheet n,
        Q.card = n - 1 ∧ consistentPerms Q = {π}) ∧
      (∀ (π : Equiv.Perm (Fin n)) (Q : AnswerSheet n),
        π ∈ consistentPerms Q → Q.card ≤ n - 2 → ∃ σ ∈ consistentPerms Q, σ ≠ π) := by
  refine ⟨fun π => o5_matching_upper (by omega) π, ?_⟩
  intro π Q hπ hQ
  exact o5_matching_lower hn π Q hπ hQ

/-- `n = 2` 时零次查询留下恒等与互换两个候选对应（故至少需要一次查询），
    与 `o5_temporal_twins` 的孪生现象同源。 -/
theorem o5_matching_two_zero_queries :
    (Equiv.refl (Fin 2) : Equiv.Perm (Fin 2)) ∈ consistentPerms (∅ : AnswerSheet 2) ∧
      (Equiv.swap (0 : Fin 2) 1) ∈ consistentPerms (∅ : AnswerSheet 2) ∧
        (Equiv.refl (Fin 2) : Equiv.Perm (Fin 2)) ≠ Equiv.swap (0 : Fin 2) 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_consistentPerms]; intro q hq; simp at hq
  · rw [mem_consistentPerms]; intro q hq; simp at hq
  · intro h
    have h0 : (Equiv.refl (Fin 2) : Equiv.Perm (Fin 2)) 0 =
        (Equiv.swap (0 : Fin 2) 1) 0 := by rw [h]
    simp only [Equiv.refl_apply, Equiv.swap_apply_left] at h0
    exact absurd h0 (by decide)

/-- 候选对应的总数是 `n!`（置换计数，而非比特计数）：一次查询的回答是一个完整位置。 -/
theorem o5_candidate_count (n : ℕ) :
    Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
  classical
  rw [Fintype.card_perm, Fintype.card_fin]

/-! ## 3. 保结构同构的陪集与逐点稳定子 -/

/-- 一个类型上的「内部结构」：这里取一个内部关系作为帧内结构。 -/
structure RelStructure (α : Type*) where
  /-- 内部结构关系。 -/
  rel : α → α → Prop

/-- `e` 是源结构到目标结构的保结构同构：它把目标关系拉回源关系。 -/
def IsStructIso {α β : Type*} (S : RelStructure α) (T : RelStructure β) (e : α ≃ β) : Prop :=
  ∀ a b, T.rel (e a) (e b) ↔ S.rel a b

/-- `a` 是结构 `S` 的自同构：保持内部关系的置换。 -/
def IsAut {α : Type*} (S : RelStructure α) (a : Equiv.Perm α) : Prop :=
  ∀ x y, S.rel (a x) (a y) ↔ S.rel x y

/-- 自同构群含幺元。 -/
theorem isAut_refl {α : Type*} (S : RelStructure α) : IsAut S (Equiv.refl α) := by
  intro x y
  rfl

/-- 自同构群对取逆封闭。 -/
theorem isAut_symm {α : Type*} {S : RelStructure α} {a : Equiv.Perm α}
    (h : IsAut S a) : IsAut S a.symm := by
  intro x y
  have h1 := h (a.symm x) (a.symm y)
  simpa using h1.symm

/-- 自同构群对复合封闭。 -/
theorem isAut_trans {α : Type*} {S : RelStructure α} {a b : Equiv.Perm α}
    (ha : IsAut S a) (hb : IsAut S b) : IsAut S (a.trans b) := by
  intro x y
  have h1 : S.rel (b (a x)) (b (a y)) ↔ S.rel (a x) (a y) := hb (a x) (a y)
  exact h1.trans (ha x y)

/-- **Ω5.3-3（同构集 = 自同构群的陪集）**：若 `g₀` 是一个保结构同构，
    则 `e` 是保结构同构当且仅当 `e = a.trans g₀`，其中 `a` 是源结构的自同构。
    即：已知一个对应之后，全部可能的对应恰是 `g₀` 与 `Aut(源结构)` 的复合。 -/
theorem o5_matching_orbits {α β : Type*} (S : RelStructure α) (T : RelStructure β)
    (g₀ : α ≃ β) (hg₀ : IsStructIso S T g₀) (e : α ≃ β) :
    IsStructIso S T e ↔ ∃ a : Equiv.Perm α, IsAut S a ∧ e = a.trans g₀ := by
  constructor
  · intro he
    refine ⟨e.trans g₀.symm, ?_, ?_⟩
    · -- `e.trans g₀.symm` 保持源结构
      intro x y
      have h1 : T.rel (e x) (e y) ↔ S.rel (g₀.symm (e x)) (g₀.symm (e y)) := by
        have h := hg₀ (g₀.symm (e x)) (g₀.symm (e y))
        simpa using h
      have h2 : T.rel (e x) (e y) ↔ S.rel x y := he x y
      rw [Equiv.trans_apply, Equiv.trans_apply]
      exact h1.symm.trans h2
    · -- 复合回去得到 `e`
      ext x
      simp
  · rintro ⟨a, ha, rfl⟩ x y
    exact (hg₀ (a x) (a y)).trans (ha x y)

/-- 陪集坐标的**唯一性**：给定同构 `e`，满足 `e = a.trans g₀` 的自同构 `a` 唯一。
    于是「全部同构」与「自同构群」之间的对应是良定的一一对应。 -/
theorem o5_matching_orbits_unique {α β : Type*} (S : RelStructure α) (T : RelStructure β)
    (g₀ : α ≃ β) (hg₀ : IsStructIso S T g₀) (e : α ≃ β) (he : IsStructIso S T e) :
    ∃! a : Equiv.Perm α, IsAut S a ∧ e = a.trans g₀ := by
  obtain ⟨a, ha, rfl⟩ := (o5_matching_orbits S T g₀ hg₀ e).mp he
  refine ⟨a, ⟨ha, rfl⟩, ?_⟩
  rintro a' ⟨ha', h'⟩
  ext x
  have hx := congr_fun (congrArg (fun e : α ≃ β => (e : α → β)) h') x
  exact (g₀.injective hx).symm

/-- 同构集合的**集合版**陪集描述：全部保结构同构恰是 `g₀` 与源结构自同构群复合的像。 -/
theorem o5_matching_orbit_coset {α β : Type*} (S : RelStructure α) (T : RelStructure β)
    (g₀ : α ≃ β) (hg₀ : IsStructIso S T g₀) :
    {e : α ≃ β | IsStructIso S T e}
      = {e : α ≃ β | ∃ a : Equiv.Perm α, IsAut S a ∧ e = a.trans g₀} := by
  ext e
  exact o5_matching_orbits S T g₀ hg₀ e

/-- `A` 的**逐点稳定子**：固定 `A` 中每个点的自同构。 -/
def pointwiseStabilizer {α : Type*} (S : RelStructure α) (A : Finset α) : Set (Equiv.Perm α) :=
  {a | IsAut S a ∧ ∀ x ∈ A, a x = x}

/-- **Ω5.3-3（固定部分位置后，歧义 = 逐点稳定子）**：若 `e` 与 `g₀` 都是保结构同构，
    则 `e` 在 `A` 上处处与 `g₀` 一致，当且仅当 `e = a.trans g₀` 且 `a` 逐点固定 `A`。
    也就是说：做了 `|A|` 次点匹配后，剩余的可能对应恰是逐点稳定子所描述的歧义。 -/
theorem o5_matching_stabilizer {α β : Type*} (S : RelStructure α) (T : RelStructure β)
    (g₀ : α ≃ β) (hg₀ : IsStructIso S T g₀) (A : Finset α) (e : α ≃ β)
    (he : IsStructIso S T e) :
    (∀ x ∈ A, e x = g₀ x) ↔
      ∃ a : Equiv.Perm α, IsAut S a ∧ (∀ x ∈ A, a x = x) ∧ e = a.trans g₀ := by
  constructor
  · intro hA
    obtain ⟨a, ha, rfl⟩ := (o5_matching_orbits S T g₀ hg₀ e).mp he
    refine ⟨a, ha, ?_, rfl⟩
    intro x hx
    have h1 : g₀ (a x) = g₀ x := by
      have h2 : ((a.trans g₀)) x = g₀ x := hA x hx
      simpa using h2
    exact g₀.injective h1
  · rintro ⟨a, ha, hfix, rfl⟩ x hx
    rw [Equiv.trans_apply, hfix x hx]

/-- 稳定子描述的**集合版**：在 `A` 上与 `g₀` 一致的全部同构
    恰是 `g₀` 与 `A` 的逐点稳定子复合的像。 -/
theorem o5_matching_stabilizer_coset {α β : Type*} (S : RelStructure α) (T : RelStructure β)
    (g₀ : α ≃ β) (hg₀ : IsStructIso S T g₀) (A : Finset α) :
    {e : α ≃ β | IsStructIso S T e ∧ ∀ x ∈ A, e x = g₀ x}
      = {e : α ≃ β | ∃ a : Equiv.Perm α, IsAut S a ∧ (∀ x ∈ A, a x = x) ∧ e = a.trans g₀} := by
  ext e
  constructor
  · rintro ⟨he, hA⟩
    exact (o5_matching_stabilizer S T g₀ hg₀ A e he).mp hA
  · rintro ⟨a, ha, hfix, rfl⟩
    refine ⟨?_, ?_⟩
    · exact (o5_matching_orbits S T g₀ hg₀ (a.trans g₀)).mpr ⟨a, ha, rfl⟩
    · intro x hx
      rw [Equiv.trans_apply, hfix x hx]

/-- 若一个同构已经在**全部**位置上与 `g₀` 一致（匹配了全部 `n` 个点），
    则它与 `g₀` 相同：剩余歧义被完全消去。 -/
theorem o5_matching_univ_unique {α β : Type*} (g₀ : α ≃ β) (e : α ≃ β)
    (h : ∀ x, e x = g₀ x) : e = g₀ := by
  ext x
  exact h x

/-- 右乘 `g₀` 在置换群上单射（消去 `g₀` 即可），用于陪集与稳定子的计数。 -/
theorem perm_trans_right_injective {α β : Type*} (g₀ : α ≃ β) :
    Function.Injective (fun a : Equiv.Perm α => a.trans g₀) := by
  intro a1 a2 h
  have h' : ∀ x, g₀ (a1 x) = g₀ (a2 x) := by
    intro x
    have hx := congr_fun (congrArg (fun e : α ≃ β => (e : α → β)) h) x
    simpa using hx
  ext x
  exact g₀.injective (h' x)

/-- 保结构同构组成的有穷集合。 -/
noncomputable def isoSet {α β : Type*} [Fintype α] [Fintype β]
    (S : RelStructure α) (T : RelStructure β) : Finset (α ≃ β) := by
  classical
  exact Finset.univ.filter fun e => IsStructIso S T e

/-- 自同构组成的有穷集合。 -/
noncomputable def autSet {α : Type*} [Fintype α] (S : RelStructure α) : Finset (Equiv.Perm α) := by
  classical
  exact Finset.univ.filter fun a => IsAut S a

theorem mem_isoSet {α β : Type*} [Fintype α] [Fintype β]
    {S : RelStructure α} {T : RelStructure β} {e : α ≃ β} :
    e ∈ isoSet S T ↔ IsStructIso S T e := by
  classical
  simp [isoSet]

theorem mem_autSet {α : Type*} [Fintype α] {S : RelStructure α} {a : Equiv.Perm α} :
    a ∈ autSet S ↔ IsAut S a := by
  classical
  simp [autSet]

/-- 在 `A` 上与 `g₀` 一致的全部保结构同构组成的有穷集合。 -/
noncomputable def isoAgreeingOn {α β : Type*} [Fintype α] [Fintype β]
    (S : RelStructure α) (T : RelStructure β) (g₀ : α ≃ β) (A : Finset α) : Finset (α ≃ β) := by
  classical
  exact Finset.univ.filter fun e => IsStructIso S T e ∧ ∀ x ∈ A, e x = g₀ x

/-- 逐点固定 `A` 的自同构组成的有穷集合（`A` 的逐点稳定子）。 -/
noncomputable def autFixing {α : Type*} [Fintype α] (S : RelStructure α) (A : Finset α) :
    Finset (Equiv.Perm α) := by
  classical
  exact Finset.univ.filter fun a => IsAut S a ∧ ∀ x ∈ A, a x = x

theorem mem_isoAgreeingOn {α β : Type*} [Fintype α] [Fintype β]
    {S : RelStructure α} {T : RelStructure β} {g₀ : α ≃ β} {A : Finset α} {e : α ≃ β} :
    e ∈ isoAgreeingOn S T g₀ A ↔ IsStructIso S T e ∧ ∀ x ∈ A, e x = g₀ x := by
  classical
  simp [isoAgreeingOn]

theorem mem_autFixing {α : Type*} [Fintype α] {S : RelStructure α} {A : Finset α}
    {a : Equiv.Perm α} : a ∈ autFixing S A ↔ IsAut S a ∧ ∀ x ∈ A, a x = x := by
  classical
  simp [autFixing]

/-- **有限计数版（陪集）**：同构的个数等于源结构自同构的个数——
    `a ↦ a.trans g₀` 把自同构集双射到同构集（陪集与群同基数）。 -/
theorem o5_matching_orbit_card {α β : Type*} [Fintype α] [Fintype β]
    (S : RelStructure α) (T : RelStructure β) (g₀ : α ≃ β) (hg₀ : IsStructIso S T g₀) :
    (isoSet S T).card = (autSet S).card := by
  classical
  have hinj := perm_trans_right_injective g₀
  have himg : (autSet S).image (fun a : Equiv.Perm α => a.trans g₀) = isoSet S T := by
    ext e
    simp only [mem_isoSet, mem_autSet, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (o5_matching_orbits S T g₀ hg₀ (a.trans g₀)).mpr ⟨a, ha, rfl⟩
    · intro he
      obtain ⟨a, ha, rfl⟩ := (o5_matching_orbits S T g₀ hg₀ e).mp he
      exact ⟨a, ha, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ hinj]

/-- **有限计数版（稳定子）**：做了 `|A|` 次点匹配后，剩余可能对应的个数
    恰等于 `A` 的逐点稳定子的大小：
    `e ↦ e.trans g₀.symm` 把「在 `A` 上与 `g₀` 一致的同构」双射到「逐点固定 `A` 的自同构」。 -/
theorem o5_matching_stabilizer_card {α β : Type*} [Fintype α] [Fintype β]
    (S : RelStructure α) (T : RelStructure β) (g₀ : α ≃ β) (hg₀ : IsStructIso S T g₀)
    (A : Finset α) :
    (isoAgreeingOn S T g₀ A).card = (autFixing S A).card := by
  classical
  have hinj := perm_trans_right_injective g₀
  have himg : (autFixing S A).image (fun a : Equiv.Perm α => a.trans g₀) =
      isoAgreeingOn S T g₀ A := by
    ext e
    simp only [mem_isoAgreeingOn, mem_autFixing, Finset.mem_image]
    constructor
    · rintro ⟨a, ⟨ha, hfix⟩, rfl⟩
      refine ⟨(o5_matching_orbits S T g₀ hg₀ (a.trans g₀)).mpr ⟨a, ha, rfl⟩, ?_⟩
      intro x hx
      rw [Equiv.trans_apply, hfix x hx]
    · rintro ⟨he, hA⟩
      obtain ⟨a, ha, hfix, rfl⟩ := (o5_matching_stabilizer S T g₀ hg₀ A e he).mp hA
      exact ⟨a, ⟨ha, hfix⟩, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ hinj]

/-! ## 4. 结论：跨时刻的同一性不是帧内资料的内蕴性质

把上面三条串起来，Ω5.3 的答案是：

* **「还是它」不可由帧内资料推出.** `o5_temporal_twins` 表明，即使两帧的内部差异表
  都是完全图区分（最强可能的帧内资料），恒等与互换这两个对应产生的资料**逐位相同**，
  而「左点是否仍在左边」的答案相反。帧内资料因此不含量词上的身份信息；
  「同一性」是**跨时刻的匹配动作**（一次点对应查询）所额外注入的信息。
  `o5_temporal_no_unique_image` 说明这对每个 `n ≥ 2` 都成立。
* **这种额外信息有精确的价格.** `o5_matching_cost` 说最坏情形下必须问满 `n - 1` 次；
  少问一次就总有两个相容的对应（`o5_matching_lower` 的构造：互换两个未问位置）。
  注意每次回答是第二帧的一个完整位置（`n` 种可能，候选对应共 `n!` 种，
  见 `o5_candidate_count`），因此这是置换的结构下界，而不是比特计数的信息论下界。
* **已知一个对应后，歧义有群论形状.** `o5_matching_orbits` 说全部同构 = 自同构群的陪集
  （坐标唯一，`o5_matching_orbits_unique`）；
  `o5_matching_stabilizer` 说固定 `A` 中的位置后，剩余歧义恰由 `A` 的逐点稳定子描述，
  剩余候选个数恰是稳定子大小（`o5_matching_stabilizer_card`）；
  `o5_matching_univ_unique` 说匹配全部位置后歧义消失。
  「锚点代价」于是等于把稳定子链逐层收缩到单点所需的最少匹配次数。

**接回 V4-G3（PARTIAL）.** G3 的锚点问题问的是「固定一个参照点要付多少代价」。
本文件的 `o5_matching_cost` 给出的正是其最坏情形下界：在没有跨时标记、可选对应为
全部 `n!` 个置换（等价地自同构群为整个对称群）的两帧之间，逐点确定对应
至少需要 `n - 1` 个锚点。更精细的代价**尚未在此形式化**，列为 PARTIAL：
每次匹配的回答长度 `log₂ n` 比特如何计价；以及一般自同构群下所需匹配次数等于
该置换群的一个 base（点集，其逐点稳定子平凡）的大小——`o5_matching_stabilizer_card`
说明剩余候选数 = 稳定子大小，故匹配一个 base 即唯一确定对应；base 大小可以远小于 `n - 1`，
本文件只给出「全对称」这一最坏情形。Ω5.4（继续撤掉原语）也不在本文件范围。

**关于自适应策略（备注，非 PARTIAL）.** 第 2 节的回答表 `Q` 是一个无结构的
「位置 ↦ 答案」集合；任何自适应策略跑完 `≤ n - 2` 次查询后的完整记录也同样是一张
`Q`（自适应只影响下一步问哪里，不影响记录的合法性），故 `o5_matching_lower`
对自适应策略的下界自动成立，无需另行形式化决策树模型。
-/

end MathlibEnv.V4.Omega
