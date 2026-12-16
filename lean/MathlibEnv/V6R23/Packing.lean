/-
# MathlibEnv.V6R23.Packing

P0-A 联合读出（PLAN §A.2 第一、二、三步的组合部分）。

本文件负责：
* 任意两个不同输入 `y ≠ z` 的输出码字向量距离至少为 3（`jointBit_dist_ge3`）；
* 重 3 的短边只改变一个 15 位块（`short_edge_same_block`）；
* 固定坐标 `j`，含 `j` 的短边去掉 `j` 后的二元集两两不交（`short_pairs_disjoint`），
  从而 `g_j(x) ≤ 7`（`g_le_seven`）；
* 短边/长边计数 `g, b, s` 的分解、双计数与逐点矩不等式。

依赖：`MathlibEnv.V6R22.ReadoutJoint`、`MathlibEnv.V6R22.Code15`。
主声明：`MathlibEnv.V6R23.Packing.g_le_seven`。
-/
import MathlibEnv.V6R22.ReadoutJoint

set_option linter.unusedSectionVars false

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R23

namespace Packing

open MathlibEnv.V6R22
open MathlibEnv.V6R22.ReadoutJoint

/-! ## 1. 输出坐标的块标签 -/

/-- 输出坐标 `j : Fin 255` 拆成 `(标签 b, 块内坐标 r)`。 -/
def br (j : Fin 255) : Fin 17 × Fin 15 := (finProdFinEquiv (m := 17) (n := 15)).symm j

lemma finProd_br (j : Fin 255) : finProdFinEquiv (br j) = j := by
  unfold br
  exact (finProdFinEquiv (m := 17) (n := 15)).apply_symm_apply j

@[simp] lemma br_finProd (b : Fin 17) (r : Fin 15) :
    br (finProdFinEquiv (b, r)) = (b, r) := by
  simp [br]

lemma br_inj : Function.Injective br := by
  intro j j' h
  have h1 : finProdFinEquiv (br j) = finProdFinEquiv (br j') := congrArg finProdFinEquiv h
  rw [finProd_br, finProd_br] at h1
  exact h1

/-- `jointBit` 的块坐标写法。 -/
lemma jointBit_eq_coord (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (j : Fin 255) (x : Fin 187 → Bool) :
    jointBit Φ j x = coord (decode (Φ x (br j).1)) (br j).2 := by
  have h := jointBit_pair Φ (br j).1 (br j).2 x
  rw [finProd_br] at h
  exact h

/-! ## 2. 任意两不同输入的输出向量距离至少为 3 -/

/-- 任意两个不同输入，其 255 位输出向量至少有 3 个坐标不同。 -/
lemma jointBit_dist_ge3 (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    {y z : Fin 187 → Bool} (hyz : y ≠ z) :
    3 ≤ (Finset.univ.filter (fun j : Fin 255 => jointBit Φ j y ≠ jointBit Φ j z)).card := by
  classical
  have hΦ : Φ y ≠ Φ z := fun h => hyz (Φ.injective h)
  obtain ⟨b, hb⟩ : ∃ b : Fin 17, Φ y b ≠ Φ z b := by
    by_contra h
    have hall : ∀ b : Fin 17, Φ y b = Φ z b := by
      intro b
      by_contra hb
      exact h ⟨b, hb⟩
    exact hΦ (funext hall)
  set a : Fin 2048 := Φ y b
  set a' : Fin 2048 := Φ z b
  have hane : a ≠ a' := hb
  have hdec_ne : decode a ≠ decode a' := by
    intro h
    apply hane
    have h1 := congrArg labelOf h
    rw [labelOf_decode, labelOf_decode] at h1
    exact h1
  have h3 := code15_codeword_dist_ge3 (decode a) (decode a') (syn_decode a) (syn_decode a') hdec_ne
  let T : Finset (Fin 15) := Finset.univ.filter (fun r => coord (decode a) r ≠ coord (decode a') r)
  have hTcard : 3 ≤ T.card := by simpa [wordDist, T] using h3
  let g : Fin 15 → Fin 255 := fun r => finProdFinEquiv (b, r)
  have hg_inj : Function.Injective g := by
    intro r1 r2 h
    exact congrArg Prod.snd (finProdFinEquiv.injective h)
  have hsub : T.image g ⊆
      Finset.univ.filter (fun j : Fin 255 => jointBit Φ j y ≠ jointBit Φ j z) := by
    intro j hj
    rw [Finset.mem_image] at hj
    obtain ⟨r, hr, rfl⟩ := hj
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [jointBit_pair, jointBit_pair]
    exact (Finset.mem_filter.mp hr).2
  calc 3 ≤ T.card := hTcard
    _ = (T.image g).card := (Finset.card_image_of_injective T hg_inj).symm
    _ ≤ (Finset.univ.filter (fun j : Fin 255 => jointBit Φ j y ≠ jointBit Φ j z)).card :=
        Finset.card_le_card hsub

lemma flip_ne_flip (x : Fin 187 → Bool) {i i' : Fin 187} (h : i ≠ i') :
    ReadoutJoint.flip i x ≠ ReadoutJoint.flip i' x := by
  intro heq
  have h1 : ReadoutJoint.flip i x i = ReadoutJoint.flip i' x i := by rw [heq]
  rw [flip_apply_same, flip_apply_ne i' x h] at h1
  cases x i <;> simp at h1

lemma bool_eq_of_ne_of_ne {a b c : Bool} (h1 : a ≠ b) (h2 : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-! ## 3. 邻边集合、短边与长边 -/

/-- 翻转输入位 `i` 时改变的输出坐标集合。 -/
def adj (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) (x : Fin 187 → Bool)
    (i : Fin 187) : Finset (Fin 255) :=
  Finset.univ.filter (fun j : Fin 255 => jointBit Φ j x ≠ jointBit Φ j (ReadoutJoint.flip i x))

@[simp] lemma mem_adj {Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)}
    {x : Fin 187 → Bool} {i : Fin 187} {j : Fin 255} :
    j ∈ adj Φ x i ↔ jointBit Φ j x ≠ jointBit Φ j (ReadoutJoint.flip i x) := by
  simp [adj]

/-- 翻转输入位 `i` 改变的坐标数 `w_i`。 -/
def w (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) (x : Fin 187 → Bool)
    (i : Fin 187) : ℕ :=
  (adj Φ x i).card

/-- 含坐标 `j` 的短边（`w_i = 3`）。 -/
def shortAt (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) (x : Fin 187 → Bool)
    (j : Fin 255) : Finset (Fin 187) :=
  Finset.univ.filter (fun i : Fin 187 => (adj Φ x i).card = 3 ∧ j ∈ adj Φ x i)

/-- 含坐标 `j` 的短边数 `g_j`。 -/
def g (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) (x : Fin 187 → Bool)
    (j : Fin 255) : ℕ :=
  (shortAt Φ x j).card

/-- 含坐标 `j` 的长边（`w_i ≥ 4`）。 -/
def longAt (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) (x : Fin 187 → Bool)
    (j : Fin 255) : Finset (Fin 187) :=
  Finset.univ.filter (fun i : Fin 187 => 4 ≤ (adj Φ x i).card ∧ j ∈ adj Φ x i)

/-- 含坐标 `j` 的长边数 `b_j`。 -/
def b (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) (x : Fin 187 → Bool)
    (j : Fin 255) : ℕ :=
  (longAt Φ x j).card

/-- 含坐标 `j` 的全部邻边。 -/
def allAt (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) (x : Fin 187 → Bool)
    (j : Fin 255) : Finset (Fin 187) :=
  Finset.univ.filter (fun i : Fin 187 => j ∈ adj Φ x i)

/-- 含坐标 `j` 的全部邻边数 `s_j`。 -/
def s (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) (x : Fin 187 → Bool)
    (j : Fin 255) : ℕ :=
  (allAt Φ x j).card

/-! ## 4. 短边只在一个块内 -/

/-- 若 `i` 是含 `j` 的短边（`w_i = 3`），则 `A_i` 中所有坐标与 `j` 属于同一个 15 位块。 -/
lemma short_edge_same_block (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (x : Fin 187 → Bool) (i : Fin 187)
    (hshort : (adj Φ x i).card = 3) {j : Fin 255} (hj : j ∈ adj Φ x i) :
    ∀ j' ∈ adj Φ x i, (br j').1 = (br j).1 := by
  classical
  set blk : Fin 17 := (br j).1 with hblk
  set r : Fin 15 := (br j).2 with hr
  have hjne : jointBit Φ j x ≠ jointBit Φ j (ReadoutJoint.flip i x) := mem_adj.mp hj
  rw [jointBit_eq_coord Φ j x, jointBit_eq_coord Φ j (ReadoutJoint.flip i x), ← hblk, ← hr] at hjne
  set W : Word15 := decode (Φ x blk) with hW
  set W' : Word15 := decode (Φ (ReadoutJoint.flip i x) blk) with hW'
  have hWne : W ≠ W' := by
    intro h
    exact hjne (by rw [h])
  have h3 := code15_codeword_dist_ge3 W W' (syn_decode _) (syn_decode _) hWne
  let T : Finset (Fin 15) := Finset.univ.filter (fun r' : Fin 15 => coord W r' ≠ coord W' r')
  have hTcard : 3 ≤ T.card := by simpa [wordDist, T] using h3
  let gg : Fin 15 → Fin 255 := fun r' => finProdFinEquiv (blk, r')
  have hgg_inj : Function.Injective gg := by
    intro r1 r2 h
    exact congrArg Prod.snd (finProdFinEquiv.injective h)
  have hsub : T.image gg ⊆ adj Φ x i := by
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨r', hr', rfl⟩ := hk
    rw [mem_adj, jointBit_pair, jointBit_pair]
    exact (Finset.mem_filter.mp hr').2
  have himgcard : 3 ≤ (T.image gg).card := by
    rwa [Finset.card_image_of_injective T hgg_inj]
  have heq : T.image gg = adj Φ x i :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hshort]; exact himgcard)
  intro j' hj'
  have hmem : j' ∈ T.image gg := by rw [heq]; exact hj'
  rw [Finset.mem_image] at hmem
  obtain ⟨r', _, rfl⟩ := hmem
  simp [br, gg, hblk]

/-! ## 5. 短边二元集两两不交 -/

/-- 两条不同短边都含 `j` 时，删去 `j` 后的二元集不交。 -/
lemma short_pairs_disjoint (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (x : Fin 187 → Bool) (j : Fin 255) {i i' : Fin 187} (hii' : i ≠ i')
    (hi : (adj Φ x i).card = 3) (hj : j ∈ adj Φ x i)
    (hi' : (adj Φ x i').card = 3) (hj' : j ∈ adj Φ x i') :
    Disjoint ((adj Φ x i).erase j) ((adj Φ x i').erase j) := by
  classical
  rw [Finset.disjoint_left]
  intro j' hji hji'
  have hj'ne : j' ≠ j := (Finset.mem_erase.mp hji).1
  have hj'i_mem : j' ∈ adj Φ x i := (Finset.mem_erase.mp hji).2
  have hj'i'_mem : j' ∈ adj Φ x i' := (Finset.mem_erase.mp hji').2
  -- 两个邻点不同，其输出向量距离至少 3
  have hflip_ne : ReadoutJoint.flip i x ≠ ReadoutJoint.flip i' x := flip_ne_flip x hii'
  have hD3 := jointBit_dist_ge3 Φ hflip_ne
  let D : Finset (Fin 255) :=
    Finset.univ.filter (fun k : Fin 255 =>
      jointBit Φ k (ReadoutJoint.flip i x) ≠ jointBit Φ k (ReadoutJoint.flip i' x))
  have hDcard : 3 ≤ D.card := hD3
  -- D ⊆ A_i ∪ A_{i'}
  have hDsub : D ⊆ adj Φ x i ∪ adj Φ x i' := by
    intro k hk
    rw [Finset.mem_filter] at hk
    by_contra hknot
    rw [Finset.mem_union, not_or] at hknot
    have h1 : jointBit Φ k x = jointBit Φ k (ReadoutJoint.flip i x) := by
      by_contra h
      exact hknot.1 (mem_adj.mpr h)
    have h2 : jointBit Φ k x = jointBit Φ k (ReadoutJoint.flip i' x) := by
      by_contra h
      exact hknot.2 (mem_adj.mpr h)
    exact hk.2 (h1.symm.trans h2)
  -- j 和 j' 都在 A_i ∩ A_{i'}
  have hj_inter : j ∈ adj Φ x i ∩ adj Φ x i' := Finset.mem_inter.mpr ⟨hj, hj'⟩
  have hj'_inter : j' ∈ adj Φ x i ∩ adj Φ x i' := Finset.mem_inter.mpr ⟨hj'i_mem, hj'i'_mem⟩
  have hpair_sub : ({j, j'} : Finset (Fin 255)) ⊆ adj Φ x i ∩ adj Φ x i' := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hj_inter
    · exact hj'_inter
  have hpair_card : ({j, j'} : Finset (Fin 255)).card = 2 := Finset.card_pair hj'ne.symm
  have hinter : 2 ≤ (adj Φ x i ∩ adj Φ x i').card := by
    calc 2 = ({j, j'} : Finset (Fin 255)).card := hpair_card.symm
      _ ≤ (adj Φ x i ∩ adj Φ x i').card := Finset.card_le_card hpair_sub
  have hunion4 : (adj Φ x i ∪ adj Φ x i').card ≤ 4 := by
    have hu := Finset.card_union_add_card_inter (adj Φ x i) (adj Φ x i')
    rw [hi, hi'] at hu
    omega
  -- j, j' 都不在 D 中
  have hjnotD : j ∉ D := by
    rw [Finset.mem_filter]
    rintro ⟨_, hne⟩
    have h1 : jointBit Φ j x ≠ jointBit Φ j (ReadoutJoint.flip i x) := mem_adj.mp hj
    have h2 : jointBit Φ j x ≠ jointBit Φ j (ReadoutJoint.flip i' x) := mem_adj.mp hj'
    exact hne (bool_eq_of_ne_of_ne h1 h2)
  have hj'notD : j' ∉ D := by
    rw [Finset.mem_filter]
    rintro ⟨_, hne⟩
    have h1 : jointBit Φ j' x ≠ jointBit Φ j' (ReadoutJoint.flip i x) := mem_adj.mp hj'i_mem
    have h2 : jointBit Φ j' x ≠ jointBit Φ j' (ReadoutJoint.flip i' x) := mem_adj.mp hj'i'_mem
    exact hne (bool_eq_of_ne_of_ne h1 h2)
  have hDsub2 : D ∪ ({j, j'} : Finset (Fin 255)) ⊆ adj Φ x i ∪ adj Φ x i' := by
    intro k hk
    rw [Finset.mem_union] at hk
    rcases hk with hkD | hkpair
    · exact hDsub hkD
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hkpair
      rcases hkpair with rfl | rfl
      · exact Finset.mem_union_left _ hj
      · exact Finset.mem_union_left _ hj'i_mem
  have hdisjD : Disjoint D ({j, j'} : Finset (Fin 255)) := by
    rw [Finset.disjoint_left]
    intro k hkD hkpair
    simp only [Finset.mem_insert, Finset.mem_singleton] at hkpair
    rcases hkpair with rfl | rfl
    · exact hjnotD hkD
    · exact hj'notD hkD
  have hDunion : (D ∪ ({j, j'} : Finset (Fin 255))).card = D.card + 2 := by
    rw [Finset.card_union_of_disjoint hdisjD, hpair_card]
  have hle : D.card + 2 ≤ (adj Φ x i ∪ adj Φ x i').card := by
    rw [← hDunion]
    exact Finset.card_le_card hDsub2
  omega

/-! ## 6. 逐点装箱界 `g_j ≤ 7` -/

/-- 固定 `x, j`，含 `j` 的短边数至多为 7：每条短边占块内除 `j` 外的两个位置，
这些二元集两两不交，而块内除 `j` 外只有 14 个位置。 -/
theorem g_le_seven (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (x : Fin 187 → Bool) (j : Fin 255) : g Φ x j ≤ 7 := by
  classical
  set blk : Fin 17 := (br j).1 with hblk
  let U : Finset (Fin 255) :=
    (Finset.univ.filter (fun j' : Fin 255 => (br j').1 = blk)).erase j
  have hblock_card :
      (Finset.univ.filter (fun j' : Fin 255 => (br j').1 = blk)).card = 15 := by
    have himg : Finset.univ.filter (fun j' : Fin 255 => (br j').1 = blk)
        = (Finset.univ : Finset (Fin 15)).image (fun r : Fin 15 => finProdFinEquiv (blk, r)) := by
      ext j'
      rw [Finset.mem_filter, Finset.mem_image]
      constructor
      · intro hj
        refine ⟨(br j').2, Finset.mem_univ _, ?_⟩
        rw [← hj.2]
        exact finProd_br j'
      · rintro ⟨r, _, rfl⟩
        refine ⟨Finset.mem_univ _, ?_⟩
        simp [br]
    rw [himg, Finset.card_image_of_injective _ (fun r1 r2 h =>
      congrArg Prod.snd (finProdFinEquiv.injective h))]
    simp
  have hj_mem_block : j ∈ Finset.univ.filter (fun j' : Fin 255 => (br j').1 = blk) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, rfl⟩
  have hUcard : U.card = 14 := by
    dsimp only [U]
    rw [Finset.card_erase_of_mem hj_mem_block, hblock_card]
  let Q : Fin 187 → Finset (Fin 255) := fun i => (adj Φ x i).erase j
  let F : Finset (Fin 187) := shortAt Φ x j
  have hQsub : ∀ i ∈ F, Q i ⊆ U := by
    intro i hi
    obtain ⟨_, hcard, hjmem⟩ := Finset.mem_filter.mp hi
    intro k hk
    rw [Finset.mem_erase] at hk
    obtain ⟨hkne, hkmem⟩ := hk
    dsimp only [U]
    rw [Finset.mem_erase, Finset.mem_filter]
    refine ⟨hkne, Finset.mem_univ _, ?_⟩
    have hsame := short_edge_same_block Φ x i hcard hjmem k hkmem
    simpa [hblk] using hsame
  have hdisj : (F : Set (Fin 187)).PairwiseDisjoint Q := by
    intro i hi i' hi' hne
    have hiF : i ∈ F := hi
    have hi'F : i' ∈ F := hi'
    obtain ⟨_, hcard, hjmem⟩ := Finset.mem_filter.mp hiF
    obtain ⟨_, hcard', hjmem'⟩ := Finset.mem_filter.mp hi'F
    exact short_pairs_disjoint Φ x j hne hcard hjmem hcard' hjmem'
  have hQcard : ∀ i ∈ F, (Q i).card = 2 := by
    intro i hi
    obtain ⟨_, hcard, hjmem⟩ := Finset.mem_filter.mp hi
    dsimp only [Q]
    rw [Finset.card_erase_of_mem hjmem, hcard]
  have hcard_union : (F.biUnion Q).card = 2 * F.card := by
    rw [Finset.card_biUnion hdisj]
    have hsum : (∑ i ∈ F, (Q i).card) = ∑ _i ∈ F, (2 : ℕ) :=
      Finset.sum_congr rfl fun i hi => hQcard i hi
    rw [hsum]
    simp [Finset.sum_const, mul_comm]
  have hsubU : F.biUnion Q ⊆ U := by
    intro k hk
    rw [Finset.mem_biUnion] at hk
    obtain ⟨i, hi, hki⟩ := hk
    exact hQsub i hi hki
  have hle : (F.biUnion Q).card ≤ 14 := by
    rw [← hUcard]
    exact Finset.card_le_card hsubU
  have hFcard : F.card ≤ 7 := by omega
  simpa [g, F] using hFcard

/-! ## 7. 短边/长边计数的分解与双计数 -/

lemma s_eq_g_add_b (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (x : Fin 187 → Bool) (j : Fin 255) :
    s Φ x j = g Φ x j + b Φ x j := by
  classical
  have hpart : Finset.univ.filter (fun i : Fin 187 => j ∈ adj Φ x i)
      = shortAt Φ x j ∪ longAt Φ x j := by
    ext i
    simp only [shortAt, longAt, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    constructor
    · intro hj
      have h3 : 3 ≤ (adj Φ x i).card := jointBit_hdist Φ i x
      by_cases hc : (adj Φ x i).card = 3
      · exact Or.inl ⟨hc, hj⟩
      · exact Or.inr ⟨by omega, hj⟩
    · rintro (⟨_, hj⟩ | ⟨_, hj⟩) <;> exact hj
  have hdisj : Disjoint (shortAt Φ x j) (longAt Φ x j) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [shortAt, longAt, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    omega
  change (Finset.univ.filter (fun i : Fin 187 => j ∈ adj Φ x i)).card
      = (shortAt Φ x j).card + (longAt Φ x j).card
  rw [hpart, Finset.card_union_of_disjoint hdisj]

lemma s_le_187 (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (x : Fin 187 → Bool) (j : Fin 255) : s Φ x j ≤ 187 := by
  unfold s allAt
  calc (Finset.univ.filter (fun i : Fin 187 => j ∈ adj Φ x i)).card
      ≤ (Finset.univ : Finset (Fin 187)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = 187 := by simp

/-- 一般指标集上的指示函数求和。 -/
lemma sum_indicator_eq_card_gen {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] :
    (∑ a : α, if P a then (1 : ℚ) else 0) = ((Finset.univ.filter P).card : ℚ) := by
  rw [← Finset.sum_filter]
  simp [Finset.sum_const, nsmul_eq_mul]

lemma sum_indicator_mem_eq_card (t : Finset (Fin 255)) :
    (∑ j : Fin 255, if j ∈ t then (1 : ℚ) else 0) = (t.card : ℚ) := by
  rw [sum_indicator_eq_card_gen]
  have h : Finset.univ.filter (fun j : Fin 255 => j ∈ t) = t := by ext j; simp
  rw [h]

lemma sum_s_eq_sum_w (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (x : Fin 187 → Bool) :
    (∑ j : Fin 255, (s Φ x j : ℚ)) = ∑ i : Fin 187, (w Φ x i : ℚ) := by
  have h1 : ∀ j : Fin 255, (s Φ x j : ℚ)
      = ∑ i : Fin 187, if j ∈ adj Φ x i then (1 : ℚ) else 0 := by
    intro j
    exact (sum_indicator_eq_card_gen (fun i : Fin 187 => j ∈ adj Φ x i)).symm
  calc (∑ j : Fin 255, (s Φ x j : ℚ))
      = ∑ j : Fin 255, ∑ i : Fin 187, if j ∈ adj Φ x i then (1 : ℚ) else 0 :=
        Finset.sum_congr rfl fun j _ => h1 j
    _ = ∑ i : Fin 187, ∑ j : Fin 255, if j ∈ adj Φ x i then (1 : ℚ) else 0 :=
        Finset.sum_comm
    _ = ∑ i : Fin 187, (w Φ x i : ℚ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [w]
        exact sum_indicator_mem_eq_card (adj Φ x i)

/-- 长边贡献的双计数：`∑_j b_j = ∑_i w_i · 1_{w_i ≥ 4}`。 -/
lemma sum_b_eq_sum_w_long (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (x : Fin 187 → Bool) :
    (∑ j : Fin 255, (b Φ x j : ℚ))
      = ∑ i : Fin 187, (if 4 ≤ w Φ x i then (w Φ x i : ℚ) else 0) := by
  have h1 : ∀ j : Fin 255, (b Φ x j : ℚ)
      = ∑ i : Fin 187,
          if 4 ≤ (adj Φ x i).card ∧ j ∈ adj Φ x i then (1 : ℚ) else 0 := by
    intro j
    exact (sum_indicator_eq_card_gen
      (fun i : Fin 187 => 4 ≤ (adj Φ x i).card ∧ j ∈ adj Φ x i)).symm
  calc (∑ j : Fin 255, (b Φ x j : ℚ))
      = ∑ j : Fin 255, ∑ i : Fin 187,
          if 4 ≤ (adj Φ x i).card ∧ j ∈ adj Φ x i then (1 : ℚ) else 0 :=
        Finset.sum_congr rfl fun j _ => h1 j
    _ = ∑ i : Fin 187, ∑ j : Fin 255,
          if 4 ≤ (adj Φ x i).card ∧ j ∈ adj Φ x i then (1 : ℚ) else 0 :=
        Finset.sum_comm
    _ = ∑ i : Fin 187, (if 4 ≤ w Φ x i then (w Φ x i : ℚ) else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h4 : 4 ≤ (adj Φ x i).card
        · have hsum : (∑ j : Fin 255,
              if 4 ≤ (adj Φ x i).card ∧ j ∈ adj Φ x i then (1 : ℚ) else 0)
              = ∑ j : Fin 255, if j ∈ adj Φ x i then (1 : ℚ) else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : j ∈ adj Φ x i <;> simp [h4, hj]
          rw [hsum]
          have hw : w Φ x i = (adj Φ x i).card := rfl
          rw [if_pos (by rw [hw]; exact h4), hw]
          exact sum_indicator_mem_eq_card (adj Φ x i)
        · have hzero : (∑ j : Fin 255,
              if 4 ≤ (adj Φ x i).card ∧ j ∈ adj Φ x i then (1 : ℚ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            simp [h4]
          rw [hzero]
          have hw : ¬ 4 ≤ w Φ x i := by rwa [show w Φ x i = (adj Φ x i).card from rfl]
          rw [if_neg hw]

/-! ## 8. 逐点矩不等式 -/

/-- 长边的加权代价：`w · 1_{w ≥ 4} ≤ 4 (w − 3)`（在 `w ≥ 3` 上）。 -/
lemma long_weight_le (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (x : Fin 187 → Bool) (i : Fin 187) :
    (if 4 ≤ w Φ x i then (w Φ x i : ℚ) else 0) ≤ 4 * ((w Φ x i : ℚ) - 3) := by
  have h3 : 3 ≤ w Φ x i := jointBit_hdist Φ i x
  by_cases h4 : 4 ≤ w Φ x i
  · rw [if_pos h4]
    have h4q : (4 : ℚ) ≤ (w Φ x i : ℚ) := by exact_mod_cast h4
    linarith
  · rw [if_neg h4]
    have h3q : (3 : ℚ) ≤ (w Φ x i : ℚ) := by exact_mod_cast h3
    linarith

/-- 逐点二阶矩上界：`s_j^2 ≤ 7 s_j + 187 b_j`。 -/
lemma s_sq_le (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (x : Fin 187 → Bool) (j : Fin 255) :
    (s Φ x j : ℚ) ^ 2 ≤ 7 * (s Φ x j : ℚ) + 187 * (b Φ x j : ℚ) := by
  have hsb : (s Φ x j : ℚ) = (g Φ x j : ℚ) + (b Φ x j : ℚ) := by
    exact_mod_cast s_eq_g_add_b Φ x j
  have hg : (g Φ x j : ℚ) ≤ 7 := by exact_mod_cast g_le_seven Φ x j
  have hs : (s Φ x j : ℚ) ≤ 187 := by exact_mod_cast s_le_187 Φ x j
  have hs0 : (0 : ℚ) ≤ (s Φ x j : ℚ) := by positivity
  have hb0 : (0 : ℚ) ≤ (b Φ x j : ℚ) := by positivity
  have h1 : (s Φ x j : ℚ) * (g Φ x j : ℚ) ≤ 7 * (s Φ x j : ℚ) := by nlinarith
  have h2 : (s Φ x j : ℚ) * (b Φ x j : ℚ) ≤ 187 * (b Φ x j : ℚ) := by nlinarith
  calc (s Φ x j : ℚ) ^ 2 = (s Φ x j : ℚ) * ((g Φ x j : ℚ) + (b Φ x j : ℚ)) := by
        rw [hsb]; ring
    _ = (s Φ x j : ℚ) * (g Φ x j : ℚ) + (s Φ x j : ℚ) * (b Φ x j : ℚ) := by ring
    _ ≤ 7 * (s Φ x j : ℚ) + 187 * (b Φ x j : ℚ) := add_le_add h1 h2

/-- 逐点二阶矩的等价形式：`(s_j − 2)^2 ≤ 3 s_j + 187 b_j + 4`。 -/
lemma s_sub_sq_le (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (x : Fin 187 → Bool) (j : Fin 255) :
    ((s Φ x j : ℚ) - 2) ^ 2 ≤ 3 * (s Φ x j : ℚ) + 187 * (b Φ x j : ℚ) + 4 := by
  have h := s_sq_le Φ x j
  linarith

end Packing

end MathlibEnv.V6R23
