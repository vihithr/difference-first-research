/-
# MathlibEnv.V4.Omega.Incidence

V4 Track Ω, items Ω5.1–Ω5.3 (`plan_v4/12_plan_v4_TrackΩ_差异优先的自我攻击与最小公理探索.md` §Ω5).

Main objects:
* `EdgeWorld V E`: a finite simple graph on `V` whose edges are numbered by `E`;
  `ends e` is the two-element endpoint set of edge `e`, distinct edges have distinct
  endpoint sets (`simple`), every vertex is covered by some edge (`covered`, no isolated points).
* `Meet G J`: there is a vertex belonging to every edge numbered in `J` (Ω5.2's `I_G(J)`).

Deliverables:
* Ω5.1 `o5_pair_incidence_fails`: pairwise meeting data (and even vertex/edge counts) cannot
  recover endpoint structure; three explicit worlds: path vs claw, triangle vs claw, and the
  seven-point triangle+claw example with different edge-number assignments yet isomorphic
  underlying graphs.
* Ω5.2 `o5_triples_reconstruct`: if the meeting predicate agrees on all edge sets of size
  `2` and `3`, then there is a vertex bijection identifying each numbered edge's endpoint set.

This module is standalone finite combinatorics; it only needs `MathlibEnv.V4.Core` for the
project conventions (it does not use any of its analytic content).
-/
import MathlibEnv.V4.Core

open Finset
open scoped BigOperators

namespace MathlibEnv.V4.Omega

/-! ## 1. Edge worlds and the meeting predicate -/

/-- A finite simple graph presented by numbered edges, with no isolated vertices.

`ends e` is the two-element finset of endpoints of edge `e`; `simple` says two edges with the
same endpoint set are the same edge (no parallel edges); `covered` says every vertex belongs
to some edge (the observer is never given isolated points). -/
structure EdgeWorld (V E : Type) where
  ends : E → Finset V
  two : ∀ e, (ends e).card = 2
  simple : Function.Injective ends
  covered : ∀ v, ∃ e, v ∈ ends e

/-- Ω5.2's `I_G(J)`: some vertex belongs to all edges numbered in `J`. -/
def Meet {V E : Type} (G : EdgeWorld V E) (J : Finset E) : Prop :=
  ∃ v, ∀ e ∈ J, v ∈ G.ends e

/-! ## 2. The incidence set of a vertex

`inc G v` is the finset of edge numbers incident to `v`.  It is definable from `Meet` alone
whenever `v` has degree at least two: see `star_eq_inc`. -/

/-- The set of edges incident to a vertex. -/
noncomputable def inc {V E : Type} [Fintype E] (G : EdgeWorld V E) (v : V) : Finset E := by
  classical
  exact Finset.univ.filter (fun e => v ∈ G.ends e)

@[simp] theorem mem_inc {V E : Type} [Fintype E] (G : EdgeWorld V E) (v : V) (e : E) :
    e ∈ inc G v ↔ v ∈ G.ends e := by
  classical
  simp [inc]

/-- `Meet` on a two-element index set. -/
theorem meet_pair_iff {V E : Type} [DecidableEq E] (G : EdgeWorld V E) {e f : E}
    (hne : e ≠ f) :
    Meet G ({e, f} : Finset E) ↔ ∃ v, v ∈ G.ends e ∧ v ∈ G.ends f := by
  classical
  unfold Meet
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, hv e (by simp), hv f (by simp)⟩
  · rintro ⟨v, hve, hvf⟩
    refine ⟨v, fun g hg => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact hve
    · exact hvf

/-- `Meet` on a three-element index set. -/
theorem meet_triple_iff {V E : Type} [DecidableEq E] (G : EdgeWorld V E) {e f g : E}
    (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) :
    Meet G ({e, f, g} : Finset E) ↔
      ∃ v, v ∈ G.ends e ∧ v ∈ G.ends f ∧ v ∈ G.ends g := by
  classical
  unfold Meet
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, hv e (by simp), hv f (by simp), hv g (by simp)⟩
  · rintro ⟨v, hve, hvf, hvg⟩
    refine ⟨v, fun x hx => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hve
    · exact hvf
    · exact hvg

/-! ## 3. Two distinct edges meet in at most one vertex -/

/-- In a simple graph two distinct edges have at most one common endpoint. -/
theorem common_endpoint_unique {V E : Type} (G : EdgeWorld V E) {e f : E} (hne : e ≠ f)
    {v w : V} (hve : v ∈ G.ends e) (hvf : v ∈ G.ends f)
    (hwe : w ∈ G.ends e) (hwf : w ∈ G.ends f) : v = w := by
  classical
  by_contra hvw
  have hsube : ({v, w} : Finset V) ⊆ G.ends e := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hve
    · exact hwe
  have hsubf : ({v, w} : Finset V) ⊆ G.ends f := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hvf
    · exact hwf
  have hcard : ({v, w} : Finset V).card = 2 := by simp [hvw]
  have heq : ({v, w} : Finset V) = G.ends e :=
    Finset.eq_of_subset_of_card_le hsube (by rw [hcard, G.two e])
  have heqf : ({v, w} : Finset V) = G.ends f :=
    Finset.eq_of_subset_of_card_le hsubf (by rw [hcard, G.two f])
  exact hne (G.simple (heq.symm.trans heqf))

/-- Two distinct incident edges force vertex degree at least two (for `inc`). -/
theorem two_le_inc_of_mem {V E : Type} [Fintype E] (G : EdgeWorld V E) {v : V} {e f : E}
    (hne : e ≠ f) (hve : v ∈ G.ends e) (hvf : v ∈ G.ends f) : 2 ≤ (inc G v).card := by
  classical
  have h1 : e ∈ inc G v := (mem_inc G v e).mpr hve
  have h2 : f ∈ inc G v := (mem_inc G v f).mpr hvf
  have hsub : ({e, f} : Finset E) ⊆ inc G v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx
    · rw [hx]; exact h1
    · rw [hx]; exact h2
  have hcard : ({e, f} : Finset E).card = 2 := by simp [hne]
  have := Finset.card_le_card hsub
  omega

/-- The incidence set of a vertex determines the vertex, provided the degree is at least two:
two vertices of degree `≥ 2` with the same incident edge set are equal. -/
theorem inc_inj_on_big {V E : Type} [Fintype E] (G : EdgeWorld V E) {v w : V}
    (hv : 2 ≤ (inc G v).card) (h : inc G v = inc G w) : v = w := by
  classical
  by_contra hvw
  have h1 : 1 < (inc G v).card := by omega
  obtain ⟨e, he, f, hf, hef⟩ := Finset.one_lt_card.mp h1
  have hem : e ∈ inc G w := h ▸ he
  have hfm : f ∈ inc G w := h ▸ hf
  exact hvw
    (common_endpoint_unique G hef (mem_inc G v e |>.mp he) (mem_inc G v f |>.mp hf)
      (mem_inc G w e |>.mp hem) (mem_inc G w f |>.mp hfm))

/-! ## 4. Candidate stars `S_ef`

For a pair of distinct meeting edges `e, f` we build
`star G e f = {e, f} ∪ {g | Meet G {e,f,g}}`.  In a simple graph this is exactly the set of
edges incident to the (unique) common endpoint of `e` and `f`. -/

/-- Ω5.2's candidate star `S_ef` (with `e, f` themselves included). -/
noncomputable def star {V E : Type} [Fintype E] (G : EdgeWorld V E) (e f : E) : Finset E := by
  classical
  exact {e, f} ∪ Finset.univ.filter (fun g => Meet G ({e, f, g} : Finset E))

/-- If distinct edges `e, f` meet in the vertex `v`, then the candidate star `S_ef` is exactly
the set of edges incident to `v`. -/
theorem star_eq_inc {V E : Type} [Fintype E] (G : EdgeWorld V E) {e f : E} (hne : e ≠ f)
    {v : V} (hve : v ∈ G.ends e) (hvf : v ∈ G.ends f) : star G e f = inc G v := by
  classical
  ext g
  simp only [star, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_filter, Finset.mem_univ, true_and, mem_inc]
  constructor
  · rintro ((rfl | rfl) | hM)
    · exact hve
    · exact hvf
    · obtain ⟨w, hw⟩ := hM
      have hwe : w ∈ G.ends e := hw e (by simp)
      have hwf : w ∈ G.ends f := hw f (by simp)
      have hwg : w ∈ G.ends g := hw g (by simp)
      rw [common_endpoint_unique G hne hwe hwf hve hvf] at hwg
      exact hwg
  · intro hg
    by_cases hge : g = e
    · exact Or.inl (Or.inl hge)
    by_cases hgf : g = f
    · exact Or.inl (Or.inr hgf)
    exact Or.inr ⟨v, fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hve
      · exact hvf
      · exact hg⟩

/-- The candidate star only depends on the meeting predicate on index sets of size `≤ 3`;
hence the agreement hypothesis makes the stars computed in `G` and `H` coincide. -/
theorem star_eq_of_meet {V W E : Type} [Fintype E] {G : EdgeWorld V E} {H : EdgeWorld W E}
    (h : ∀ J : Finset E, 2 ≤ J.card → J.card ≤ 3 → (Meet G J ↔ Meet H J))
    {e f : E} (hne : e ≠ f) : star G e f = star H e f := by
  classical
  have hcard_ge : ∀ g : E, 2 ≤ ({e, f, g} : Finset E).card := by
    intro g
    have hsub : ({e, f} : Finset E) ⊆ ({e, f, g} : Finset E) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      tauto
    have hle := Finset.card_le_card hsub
    have hcard : ({e, f} : Finset E).card = 2 := by simp [hne]
    omega
  have hcard_le : ∀ g : E, ({e, f, g} : Finset E).card ≤ 3 := by
    intro g
    have hins : ({e, f, g} : Finset E) = insert g ({e, f} : Finset E) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [hins]
    have := Finset.card_insert_le g ({e, f} : Finset E)
    have hcard : ({e, f} : Finset E).card = 2 := by simp [hne]
    omega
  unfold star
  congr 1
  apply Finset.filter_congr
  intro g _
  exact h ({e, f, g} : Finset E) (hcard_ge g) (hcard_le g)

/-! ## 5. Matching the vertices of degree at least two -/

/-- Every vertex of degree at least two has a counterpart in `H` with the same incidence set. -/
theorem exists_big_image {V W E : Type} [Fintype E] {G : EdgeWorld V E} {H : EdgeWorld W E}
    (h : ∀ J : Finset E, 2 ≤ J.card → J.card ≤ 3 → (Meet G J ↔ Meet H J))
    {v : V} (hv : 2 ≤ (inc G v).card) :
    ∃ w : W, 2 ≤ (inc H w).card ∧ inc H w = inc G v := by
  classical
  have h1 : 1 < (inc G v).card := by omega
  obtain ⟨e, he, f, hf, hef⟩ := Finset.one_lt_card.mp h1
  have hve : v ∈ G.ends e := (mem_inc G v e).mp he
  have hvf : v ∈ G.ends f := (mem_inc G v f).mp hf
  have hc2 : ({e, f} : Finset E).card = 2 := by simp [hef]
  have hMeetG : Meet G ({e, f} : Finset E) := (meet_pair_iff G hef).mpr ⟨v, hve, hvf⟩
  have hMeetH : Meet H ({e, f} : Finset E) :=
    (h ({e, f} : Finset E) (by omega) (by omega)).mp hMeetG
  obtain ⟨w, hwe, hwf⟩ := (meet_pair_iff H hef).mp hMeetH
  have hstarH : star H e f = inc H w := star_eq_inc H hef hwe hwf
  have hstarG : star G e f = inc G v := star_eq_inc G hef hve hvf
  have hstarEq : star G e f = star H e f := star_eq_of_meet h hef
  have hinc : inc H w = inc G v := by
    rw [← hstarH, ← hstarG]
    exact hstarEq.symm
  exact ⟨w, by rw [hinc]; exact hv, hinc⟩

/-- The choice function sending a vertex of degree `≥ 2` of `G` to a `H`-vertex with the same
incidence set. -/
noncomputable def bigMap {V W E : Type} [Fintype V] [Fintype W] [Fintype E] [Nonempty W]
    {G : EdgeWorld V E} {H : EdgeWorld W E}
    (h : ∀ J : Finset E, 2 ≤ J.card → J.card ≤ 3 → (Meet G J ↔ Meet H J)) (v : V) : W :=
  if hv : 2 ≤ (inc G v).card then
    Classical.choose (exists_big_image (G := G) (H := H) h hv)
  else
    Classical.arbitrary W

theorem bigMap_inc {V W E : Type} [Fintype V] [Fintype W] [Fintype E] [Nonempty W]
    {G : EdgeWorld V E} {H : EdgeWorld W E}
    (h : ∀ J : Finset E, 2 ≤ J.card → J.card ≤ 3 → (Meet G J ↔ Meet H J))
    {v : V} (hv : 2 ≤ (inc G v).card) : inc H (bigMap (G := G) (H := H) h v) = inc G v := by
  classical
  simp only [bigMap, dif_pos hv]
  exact (Classical.choose_spec (exists_big_image (G := G) (H := H) h hv)).2

theorem bigMap_big {V W E : Type} [Fintype V] [Fintype W] [Fintype E] [Nonempty W]
    {G : EdgeWorld V E} {H : EdgeWorld W E}
    (h : ∀ J : Finset E, 2 ≤ J.card → J.card ≤ 3 → (Meet G J ↔ Meet H J))
    {v : V} (hv : 2 ≤ (inc G v).card) : 2 ≤ (inc H (bigMap (G := G) (H := H) h v)).card := by
  classical
  simp only [bigMap, dif_pos hv]
  exact (Classical.choose_spec (exists_big_image (G := G) (H := H) h hv)).1

/-- The map on vertices of degree `≥ 2` is injective. -/
theorem bigMap_inj {V W E : Type} [Fintype V] [Fintype W] [Fintype E] [Nonempty W]
    {G : EdgeWorld V E} {H : EdgeWorld W E}
    (h : ∀ J : Finset E, 2 ≤ J.card → J.card ≤ 3 → (Meet G J ↔ Meet H J))
    {v v' : V} (hv : 2 ≤ (inc G v).card) (hv' : 2 ≤ (inc G v').card)
    (heq : bigMap (G := G) (H := H) h v = bigMap (G := G) (H := H) h v') : v = v' := by
  classical
  have h1 : inc G v = inc G v' := by
    rw [← bigMap_inc (G := G) (H := H) h hv, ← bigMap_inc (G := G) (H := H) h hv', heq]
  exact inc_inj_on_big G hv h1

/-- The map on vertices of degree `≥ 2` is onto the vertices of degree `≥ 2` of `H`. -/
theorem bigMap_surj {V W E : Type} [Fintype V] [Fintype W] [Fintype E] [Nonempty W]
    {G : EdgeWorld V E} {H : EdgeWorld W E}
    (h : ∀ J : Finset E, 2 ≤ J.card → J.card ≤ 3 → (Meet G J ↔ Meet H J))
    {w : W} (hw : 2 ≤ (inc H w).card) :
    ∃ v : V, 2 ≤ (inc G v).card ∧ bigMap (G := G) (H := H) h v = w := by
  classical
  have h1 : 1 < (inc H w).card := by omega
  obtain ⟨e, he, f, hf, hef⟩ := Finset.one_lt_card.mp h1
  have hwe : w ∈ H.ends e := (mem_inc H w e).mp he
  have hwf : w ∈ H.ends f := (mem_inc H w f).mp hf
  have hMeetH : Meet H ({e, f} : Finset E) := (meet_pair_iff H hef).mpr ⟨w, hwe, hwf⟩
  have hMeetG : Meet G ({e, f} : Finset E) :=
    (h ({e, f} : Finset E) (by simp [hef]) (by simp [hef])).mpr hMeetH
  obtain ⟨v, hve, hvf⟩ := (meet_pair_iff G hef).mp hMeetG
  have hstarG : star G e f = inc G v := star_eq_inc G hef hve hvf
  have hstarH : star H e f = inc H w := star_eq_inc H hef hwe hwf
  have hstarEq : star G e f = star H e f := star_eq_of_meet h hef
  have hinc : inc G v = inc H w := by
    rw [← hstarG, ← hstarH]
    exact hstarEq
  have hbig : 2 ≤ (inc G v).card := by rw [hinc]; exact hw
  refine ⟨v, hbig, ?_⟩
  have hspec := bigMap_inc (G := G) (H := H) h hbig
  have hbig' : 2 ≤ (inc H (bigMap (G := G) (H := H) h v)).card := by
    rw [hspec]; exact hbig
  have hEq : inc H (bigMap (G := G) (H := H) h v) = inc H w := by rw [hspec, hinc]
  exact inc_inj_on_big H hbig' hEq

/-! ## 6. Leaf bookkeeping

After the vertices of degree `≥ 2` are matched (`bigMap`), every remaining vertex is a leaf
(degree exactly one, using `covered`).  Leaves are matched per numbered edge: for each edge `e`
we match the leaf endpoints of `e` in `G` with the leaf endpoints of `e` in `H`. -/

/-- The leaf endpoints of edge `e` in `G` (degree `< 2`). -/
noncomputable def remG {V E : Type} [Fintype E] (G : EdgeWorld V E) (e : E) : Finset V := by
  classical
  exact (G.ends e).filter (fun v => ¬ 2 ≤ (inc G v).card)

/-- The leaf endpoints of edge `e` in `H` (degree `< 2`). -/
noncomputable def remH {W E : Type} [Fintype E] (H : EdgeWorld W E) (e : E) : Finset W := by
  classical
  exact (H.ends e).filter (fun w => ¬ 2 ≤ (inc H w).card)

@[simp] theorem mem_remG {V E : Type} [Fintype E] (G : EdgeWorld V E) (e : E) (v : V) :
    v ∈ remG G e ↔ v ∈ G.ends e ∧ ¬ 2 ≤ (inc G v).card := by
  classical
  simp [remG]

@[simp] theorem mem_remH {W E : Type} [Fintype E] (H : EdgeWorld W E) (e : E) (w : W) :
    w ∈ remH H e ↔ w ∈ H.ends e ∧ ¬ 2 ≤ (inc H w).card := by
  classical
  simp [remH]

/-- A choice of an incident edge for each vertex. -/
noncomputable def edgeOf {V E : Type} (G : EdgeWorld V E) (v : V) : E :=
  Classical.choose (G.covered v)

theorem edgeOf_mem {V E : Type} (G : EdgeWorld V E) (v : V) : v ∈ G.ends (edgeOf G v) :=
  Classical.choose_spec (G.covered v)

/-- A leaf has a unique incident edge: any edge containing it must be `edgeOf`. -/
theorem edgeOf_eq_of_mem {V E : Type} [Fintype E] (G : EdgeWorld V E) {v : V} {e : E}
    (hve : v ∈ G.ends e) (hb : ¬ 2 ≤ (inc G v).card) : e = edgeOf G v := by
  classical
  by_contra hne
  exact hb (two_le_inc_of_mem G hne hve (edgeOf_mem G v))

/-- A leaf belongs to the leaf-endpoint set of its incident edge. -/
theorem mem_remG_edgeOf {V E : Type} [Fintype E] (G : EdgeWorld V E) {v : V}
    (hb : ¬ 2 ≤ (inc G v).card) : v ∈ remG G (edgeOf G v) :=
  (mem_remG G (edgeOf G v) v).mpr ⟨edgeOf_mem G v, hb⟩

/-- A leaf of `H` belongs to the leaf-endpoint set of its incident edge. -/
theorem mem_remH_edgeOf {W E : Type} [Fintype E] (H : EdgeWorld W E) {w : W}
    (hb : ¬ 2 ≤ (inc H w).card) : w ∈ remH H (edgeOf H w) :=
  (mem_remH H (edgeOf H w) w).mpr ⟨edgeOf_mem H w, hb⟩

/-- Distinct edges have disjoint sets of leaf endpoints. -/
theorem rem_disjoint {V E : Type} [Fintype E] (G : EdgeWorld V E) {e f : E} (hne : e ≠ f) :
    Disjoint (remG G e) (remG G f) := by
  classical
  rw [Finset.disjoint_left]
  intro v hve hvf
  rw [mem_remG] at hve hvf
  exact hve.2 (two_le_inc_of_mem G hne hve.1 hvf.1)

theorem remH_disjoint {W E : Type} [Fintype E] (H : EdgeWorld W E) {e f : E} (hne : e ≠ f) :
    Disjoint (remH H e) (remH H f) := by
  classical
  rw [Finset.disjoint_left]
  intro w hve hvf
  rw [mem_remH] at hve hvf
  exact hve.2 (two_le_inc_of_mem H hne hve.1 hvf.1)

/-- Cardinality of a finset-membership subtype. -/
theorem card_subtype_mem_finset {α : Type} [Fintype α] (s : Finset α) :
    Fintype.card {x // x ∈ s} = s.card := by
  classical
  rw [Fintype.card_subtype]
  congr 1
  ext x
  simp

/-- The large (`≥ 2`) endpoints of an edge correspond between `G` and `H`. -/
theorem card_bigEnds_eq {V W E : Type} [Fintype V] [Fintype W] [Fintype E] [Nonempty W]
    {G : EdgeWorld V E} {H : EdgeWorld W E}
    (h : ∀ J : Finset E, 2 ≤ J.card → J.card ≤ 3 → (Meet G J ↔ Meet H J)) (e : E) :
    ((G.ends e).filter (fun v => 2 ≤ (inc G v).card)).card =
      ((H.ends e).filter (fun w => 2 ≤ (inc H w).card)).card := by
  classical
  refine Finset.card_bij (fun v _ => bigMap (G := G) (H := H) h v) ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter] at hv ⊢
    refine ⟨?_, bigMap_big (G := G) (H := H) h hv.2⟩
    have hinc := bigMap_inc (G := G) (H := H) h hv.2
    rw [← mem_inc, hinc, mem_inc]
    exact hv.1
  · intro v1 hv1 v2 hv2 heq
    rw [Finset.mem_filter] at hv1 hv2
    exact bigMap_inj (G := G) (H := H) h hv1.2 hv2.2 heq
  · intro w hw
    rw [Finset.mem_filter] at hw
    obtain ⟨v, hvbig, hvw⟩ := bigMap_surj (G := G) (H := H) h hw.2
    refine ⟨v, ?_, hvw⟩
    rw [Finset.mem_filter]
    refine ⟨?_, hvbig⟩
    have hmem : bigMap (G := G) (H := H) h v ∈ H.ends e := hvw.symm ▸ hw.1
    rw [← mem_inc, ← bigMap_inc (G := G) (H := H) h hvbig, mem_inc]
    exact hmem

/-- Per edge, the number of leaf endpoints agrees between `G` and `H`. -/
theorem rem_card_eq {V W E : Type} [Fintype V] [Fintype W] [Fintype E] [Nonempty W]
    {G : EdgeWorld V E} {H : EdgeWorld W E}
    (h : ∀ J : Finset E, 2 ≤ J.card → J.card ≤ 3 → (Meet G J ↔ Meet H J)) (e : E) :
    (remG G e).card = (remH H e).card := by
  classical
  have hG := Finset.card_filter_add_card_filter_not (s := G.ends e)
    (p := fun v => 2 ≤ (inc G v).card)
  have hH := Finset.card_filter_add_card_filter_not (s := H.ends e)
    (p := fun w => 2 ≤ (inc H w).card)
  have hbig := card_bigEnds_eq (G := G) (H := H) h e
  have hremG : (remG G e) = (G.ends e).filter (fun v => ¬ 2 ≤ (inc G v).card) := rfl
  have hremH : (remH H e) = (H.ends e).filter (fun w => ¬ 2 ≤ (inc H w).card) := rfl
  have h2G := G.two e
  have h2H := H.two e
  rw [hremG, hremH]
  omega

/-- Per edge, a bijection between the leaf endpoints in `G` and in `H`. -/
noncomputable def remEquiv {V W E : Type} [Fintype V] [Fintype W] [Fintype E] [Nonempty W]
    {G : EdgeWorld V E} {H : EdgeWorld W E}
    (h : ∀ J : Finset E, 2 ≤ J.card → J.card ≤ 3 → (Meet G J ↔ Meet H J)) (e : E) :
    {v // v ∈ remG G e} ≃ {w // w ∈ remH H e} := by
  classical
  refine Fintype.equivOfCardEq ?_
  rw [card_subtype_mem_finset (remG G e), card_subtype_mem_finset (remH H e)]
  exact rem_card_eq (G := G) (H := H) h e

/-- The leaf map attached to a fixed edge `e`. -/
noncomputable def leafFun {V W E : Type} [Fintype V] [Fintype W] [Fintype E] [Nonempty W]
    {G : EdgeWorld V E} {H : EdgeWorld W E}
    (h : ∀ J : Finset E, 2 ≤ J.card → J.card ≤ 3 → (Meet G J ↔ Meet H J)) (e : E) (v : V) : W := by
  classical
  exact if hv : v ∈ remG G e then (remEquiv (G := G) (H := H) h e ⟨v, hv⟩).1
    else Classical.arbitrary W

theorem leafFun_mem {V W E : Type} [Fintype V] [Fintype W] [Fintype E] [Nonempty W]
    {G : EdgeWorld V E} {H : EdgeWorld W E}
    (h : ∀ J : Finset E, 2 ≤ J.card → J.card ≤ 3 → (Meet G J ↔ Meet H J))
    {e : E} {v : V} (hv : v ∈ remG G e) : leafFun (G := G) (H := H) h e v ∈ remH H e := by
  classical
  unfold leafFun
  rw [dif_pos hv]
  exact (remEquiv (G := G) (H := H) h e ⟨v, hv⟩).2

theorem leafFun_value {V W E : Type} [Fintype V] [Fintype W] [Fintype E] [Nonempty W]
    {G : EdgeWorld V E} {H : EdgeWorld W E}
    (h : ∀ J : Finset E, 2 ≤ J.card → J.card ≤ 3 → (Meet G J ↔ Meet H J))
    {e : E} {v : V} (hv : v ∈ remG G e) :
    leafFun (G := G) (H := H) h e v = (remEquiv (G := G) (H := H) h e ⟨v, hv⟩).1 := by
  classical
  unfold leafFun
  rw [dif_pos hv]

theorem leafFun_ends {V W E : Type} [Fintype V] [Fintype W] [Fintype E] [Nonempty W]
    {G : EdgeWorld V E} {H : EdgeWorld W E}
    (h : ∀ J : Finset E, 2 ≤ J.card → J.card ≤ 3 → (Meet G J ↔ Meet H J))
    {e : E} {v : V} (hv : v ∈ remG G e) : leafFun (G := G) (H := H) h e v ∈ H.ends e :=
  ((mem_remH H e _).mp (leafFun_mem h hv)).1

theorem leafFun_notbig {V W E : Type} [Fintype V] [Fintype W] [Fintype E] [Nonempty W]
    {G : EdgeWorld V E} {H : EdgeWorld W E}
    (h : ∀ J : Finset E, 2 ≤ J.card → J.card ≤ 3 → (Meet G J ↔ Meet H J))
    {e : E} {v : V} (hv : v ∈ remG G e) :
    ¬ 2 ≤ (inc H (leafFun (G := G) (H := H) h e v)).card :=
  ((mem_remH H e _).mp (leafFun_mem h hv)).2

/-- The leaf map is injective on the leaf endpoints of a fixed edge. -/
theorem leafFun_inj {V W E : Type} [Fintype V] [Fintype W] [Fintype E] [Nonempty W]
    {G : EdgeWorld V E} {H : EdgeWorld W E}
    (h : ∀ J : Finset E, 2 ≤ J.card → J.card ≤ 3 → (Meet G J ↔ Meet H J))
    {e : E} {v v' : V} (hv : v ∈ remG G e) (hv' : v' ∈ remG G e)
    (heq : leafFun (G := G) (H := H) h e v = leafFun (G := G) (H := H) h e v') : v = v' := by
  classical
  have h1 := leafFun_value (G := G) (H := H) h hv
  have h2 := leafFun_value (G := G) (H := H) h hv'
  rw [h1, h2] at heq
  have hsub : (remEquiv (G := G) (H := H) h e ⟨v, hv⟩) =
      (remEquiv (G := G) (H := H) h e ⟨v', hv'⟩) := Subtype.ext heq
  exact congrArg Subtype.val ((remEquiv (G := G) (H := H) h e).injective hsub)

/-! ## 7. The assembled vertex map and the reconstruction theorem -/

/-- The full vertex map: `bigMap` on vertices of degree `≥ 2`, `leafFun` on leaves. -/
noncomputable def pfun {V W E : Type} [Fintype V] [Fintype W] [Fintype E] [Nonempty W]
    {G : EdgeWorld V E} {H : EdgeWorld W E}
    (h : ∀ J : Finset E, 2 ≤ J.card → J.card ≤ 3 → (Meet G J ↔ Meet H J)) (v : V) : W := by
  classical
  exact if hv : 2 ≤ (inc G v).card then bigMap (G := G) (H := H) h v
    else leafFun (G := G) (H := H) h (edgeOf G v) v

theorem pfun_big {V W E : Type} [Fintype V] [Fintype W] [Fintype E] [Nonempty W]
    {G : EdgeWorld V E} {H : EdgeWorld W E}
    (h : ∀ J : Finset E, 2 ≤ J.card → J.card ≤ 3 → (Meet G J ↔ Meet H J))
    {v : V} (hv : 2 ≤ (inc G v).card) :
    pfun (G := G) (H := H) h v = bigMap (G := G) (H := H) h v := by
  classical
  unfold pfun
  rw [dif_pos hv]

theorem pfun_leaf {V W E : Type} [Fintype V] [Fintype W] [Fintype E] [Nonempty W]
    {G : EdgeWorld V E} {H : EdgeWorld W E}
    (h : ∀ J : Finset E, 2 ≤ J.card → J.card ≤ 3 → (Meet G J ↔ Meet H J))
    {v : V} (hv : ¬ 2 ≤ (inc G v).card) :
    pfun (G := G) (H := H) h v = leafFun (G := G) (H := H) h (edgeOf G v) v := by
  classical
  unfold pfun
  rw [dif_neg hv]

theorem pfun_inj {V W E : Type} [Fintype V] [Fintype W] [Fintype E] [Nonempty W]
    {G : EdgeWorld V E} {H : EdgeWorld W E}
    (h : ∀ J : Finset E, 2 ≤ J.card → J.card ≤ 3 → (Meet G J ↔ Meet H J)) :
    Function.Injective (pfun (G := G) (H := H) h) := by
  intro v v' heq
  classical
  by_cases hv : 2 ≤ (inc G v).card
  · by_cases hv' : 2 ≤ (inc G v').card
    · rw [pfun_big h hv, pfun_big h hv'] at heq
      exact bigMap_inj (G := G) (H := H) h hv hv' heq
    · rw [pfun_big h hv, pfun_leaf h hv'] at heq
      have hbig := bigMap_big (G := G) (H := H) h hv
      have hrem : v' ∈ remG G (edgeOf G v') := mem_remG_edgeOf G hv'
      have hsmall := leafFun_notbig (G := G) (H := H) h hrem
      rw [heq] at hbig
      exact absurd hbig hsmall
  · by_cases hv' : 2 ≤ (inc G v').card
    · rw [pfun_big h hv', pfun_leaf h hv] at heq
      have hbig := bigMap_big (G := G) (H := H) h hv'
      have hrem : v ∈ remG G (edgeOf G v) := mem_remG_edgeOf G hv
      have hsmall := leafFun_notbig (G := G) (H := H) h hrem
      rw [← heq] at hbig
      exact absurd hbig hsmall
    · rw [pfun_leaf h hv, pfun_leaf h hv'] at heq
      have hrem : v ∈ remG G (edgeOf G v) := mem_remG_edgeOf G hv
      have hrem' : v' ∈ remG G (edgeOf G v') := mem_remG_edgeOf G hv'
      have hmem : leafFun (G := G) (H := H) h (edgeOf G v) v ∈ remH H (edgeOf G v) :=
        leafFun_mem (G := G) (H := H) h hrem
      have hnotbig : ¬ 2 ≤ (inc H (leafFun (G := G) (H := H) h (edgeOf G v) v)).card :=
        leafFun_notbig (G := G) (H := H) h hrem
      have hee : edgeOf G v = edgeOf G v' := by
        have h1 : edgeOf G v =
            edgeOf H (leafFun (G := G) (H := H) h (edgeOf G v) v) :=
          edgeOf_eq_of_mem H (leafFun_ends (G := G) (H := H) h hrem) hnotbig
        have h2 : edgeOf G v' =
            edgeOf H (leafFun (G := G) (H := H) h (edgeOf G v) v) := by
          rw [heq]
          exact edgeOf_eq_of_mem H (leafFun_ends (G := G) (H := H) h hrem')
            (leafFun_notbig (G := G) (H := H) h hrem')
        rw [h1, h2]
      rw [← hee] at hrem'
      rw [← hee] at heq
      exact leafFun_inj (G := G) (H := H) h hrem hrem' heq

theorem pfun_surj {V W E : Type} [Fintype V] [Fintype W] [Fintype E] [Nonempty W]
    {G : EdgeWorld V E} {H : EdgeWorld W E}
    (h : ∀ J : Finset E, 2 ≤ J.card → J.card ≤ 3 → (Meet G J ↔ Meet H J)) :
    Function.Surjective (pfun (G := G) (H := H) h) := by
  intro w
  classical
  by_cases hw : 2 ≤ (inc H w).card
  · obtain ⟨v, hvbig, hvw⟩ := bigMap_surj (G := G) (H := H) h hw
    exact ⟨v, by rw [pfun_big h hvbig]; exact hvw⟩
  · have hwrem : w ∈ remH H (edgeOf H w) := mem_remH_edgeOf H hw
    let x : {v // v ∈ remG G (edgeOf H w)} :=
      (remEquiv (G := G) (H := H) h (edgeOf H w)).symm ⟨w, hwrem⟩
    have hxprop : x.1 ∈ remG G (edgeOf H w) := x.2
    have hxmem : x.1 ∈ G.ends (edgeOf H w) := ((mem_remG G _ _).mp hxprop).1
    have hxnotbig : ¬ 2 ≤ (inc G x.1).card := ((mem_remG G _ _).mp hxprop).2
    have hee : edgeOf G x.1 = edgeOf H w := (edgeOf_eq_of_mem G hxmem hxnotbig).symm
    refine ⟨x.1, ?_⟩
    rw [pfun_leaf h hxnotbig, hee]
    have hx : (⟨x.1, hxprop⟩ : {v // v ∈ remG G (edgeOf H w)}) = x := Subtype.ext rfl
    rw [leafFun_value h hxprop]
    rw [hx]
    have happly : (remEquiv (G := G) (H := H) h (edgeOf H w)) x = ⟨w, hwrem⟩ :=
      Equiv.apply_symm_apply _ _
    rw [happly]

theorem pfun_ends {V W E : Type} [Fintype V] [Fintype W] [Fintype E] [Nonempty W]
    {G : EdgeWorld V E} {H : EdgeWorld W E}
    (h : ∀ J : Finset E, 2 ≤ J.card → J.card ≤ 3 → (Meet G J ↔ Meet H J))
    (e : E) (v : V) : v ∈ G.ends e ↔ pfun (G := G) (H := H) h v ∈ H.ends e := by
  classical
  by_cases hv : 2 ≤ (inc G v).card
  · rw [pfun_big h hv, ← mem_inc, ← mem_inc, bigMap_inc (G := G) (H := H) h hv]
  · rw [pfun_leaf h hv]
    have hve : v ∈ G.ends e ↔ e = edgeOf G v := by
      constructor
      · intro hmem
        exact edgeOf_eq_of_mem G hmem hv
      · intro heq
        rw [heq]
        exact edgeOf_mem G v
    rw [hve]
    have hrem : v ∈ remG G (edgeOf G v) := mem_remG_edgeOf G hv
    have hmem : leafFun (G := G) (H := H) h (edgeOf G v) v ∈ H.ends (edgeOf G v) :=
      leafFun_ends (G := G) (H := H) h hrem
    have hnotbig : ¬ 2 ≤ (inc H (leafFun (G := G) (H := H) h (edgeOf G v) v)).card :=
      leafFun_notbig (G := G) (H := H) h hrem
    constructor
    · intro heq
      rw [heq]
      exact hmem
    · intro hmem'
      have h1 : e = edgeOf H (leafFun (G := G) (H := H) h (edgeOf G v) v) :=
        edgeOf_eq_of_mem H hmem' hnotbig
      have h2 : edgeOf G v = edgeOf H (leafFun (G := G) (H := H) h (edgeOf G v) v) :=
        edgeOf_eq_of_mem H hmem hnotbig
      rw [h1, ← h2]

/-! ## 8. Ω5.2: triples suffice

The main reconstruction theorem.  Pairwise meetings alone are insufficient (Ω5.1), but
agreement on all edge sets of size `2` and `3` recovers the endpoint structure preserving the
edge numbering. -/

/-- **Ω5.2 (main theorem).**  If two edge-numbered simple graphs without isolated points agree
on the meeting predicate for every set of two or three edge numbers, then there is a vertex
bijection preserving every numbered edge's endpoint set.

(Agreement is only assumed for `2 ≤ |J| ≤ 3`: pairwise meetings are not enough by Ω5.1, and
triples suffice.) -/
theorem o5_triples_reconstruct {V W E : Type} [Fintype V] [Fintype W] [Fintype E]
    (G : EdgeWorld V E) (H : EdgeWorld W E)
    (h : ∀ J : Finset E, 2 ≤ J.card → J.card ≤ 3 → (Meet G J ↔ Meet H J)) :
    ∃ p : V ≃ W, ∀ e v, v ∈ G.ends e ↔ p v ∈ H.ends e := by
  classical
  by_cases hW : Nonempty W
  · haveI : Nonempty W := hW
    refine ⟨Equiv.ofBijective (pfun (G := G) (H := H) h)
      ⟨pfun_inj (G := G) (H := H) h, pfun_surj (G := G) (H := H) h⟩, ?_⟩
    intro e v
    change v ∈ G.ends e ↔ pfun (G := G) (H := H) h v ∈ H.ends e
    exact pfun_ends (G := G) (H := H) h e v
  · have hWempty : IsEmpty W := ⟨fun w => hW ⟨w⟩⟩
    have hEempty : IsEmpty E := by
      refine ⟨fun e => ?_⟩
      have h2 : 0 < (H.ends e).card := by rw [H.two e]; omega
      obtain ⟨w, _⟩ := Finset.card_pos.mp h2
      exact hW ⟨w⟩
    have hVempty : IsEmpty V := by
      refine ⟨fun v => ?_⟩
      obtain ⟨e, _⟩ := G.covered v
      exact hEempty.elim e
    haveI := hVempty
    haveI := hWempty
    exact ⟨Equiv.equivOfIsEmpty V W, fun e v => isEmptyElim v⟩

/-! ## 9. Ω5.1: pairwise incidence data is not enough

Three rows of the plan's table: vertex + edge counts, pairwise meeting data, and the seven-point
triangle-plus-claw example with swapped edge numbers. -/

/-! ### (a) Four-point path vs three-leaf claw -/

/-- The four-point path `0—1—2—3` with three numbered edges. -/
def pathWorld : EdgeWorld (Fin 4) (Fin 3) where
  ends := ![{0, 1}, {1, 2}, {2, 3}]
  two := by decide
  simple := by decide
  covered := by decide

/-- The four-point star with centre `0` and leaves `1, 2, 3`, with three numbered edges. -/
def clawWorld4 : EdgeWorld (Fin 4) (Fin 3) where
  ends := ![{0, 1}, {0, 2}, {0, 3}]
  two := by decide
  simple := by decide
  covered := by decide

/-- Row 1 of Ω5.1: the path and the claw have the same vertex count `4` and edge count `3`, but
"three edges share a common endpoint" is false for the path and true for the claw. -/
theorem o5_path_vs_claw :
    Fintype.card (Fin 4) = 4 ∧ Fintype.card (Fin 3) = 3 ∧
      ¬ Meet pathWorld (Finset.univ) ∧ Meet clawWorld4 (Finset.univ) := by
  refine ⟨by simp, by simp, ?_, ?_⟩
  · simp only [Meet]; decide
  · simp only [Meet]; decide

/-! ### (b) Triangle vs three-leaf claw -/

/-- The numbered triangle on three points. -/
def triWorld : EdgeWorld (Fin 3) (Fin 3) where
  ends := ![{0, 1}, {1, 2}, {0, 2}]
  two := by decide
  simple := by decide
  covered := by decide

/-- Row 2 of Ω5.1: in both the triangle and the claw every two distinct edges meet, but only the
claw has a vertex common to all three edges.  (Within `EdgeWorld` — no isolated vertices — the
vertex counts differ, `3` versus `4`; with isolated points allowed the plan's variant pads the
triangle by one isolated point to match `4` points.) -/
theorem o5_triangle_vs_claw :
    (∀ e f : Fin 3, e ≠ f → Meet triWorld ({e, f} : Finset (Fin 3))) ∧
      (∀ e f : Fin 3, e ≠ f → Meet clawWorld4 ({e, f} : Finset (Fin 3))) ∧
      ¬ Meet triWorld (Finset.univ) ∧ Meet clawWorld4 (Finset.univ) ∧
      Fintype.card (Fin 3) = 3 ∧ Fintype.card (Fin 4) = 4 := by
  refine ⟨?_, ?_, ?_, ?_, by simp, by simp⟩
  · simp only [Meet]; decide
  · simp only [Meet]; decide
  · simp only [Meet]; decide
  · simp only [Meet]; decide

/-! ### (c) Seven-point triangle-plus-claw with swapped edge numbers -/

/-- Seven points, six numbered edges: the first three numbered edges form a claw with centre `3`
and leaves `4, 5, 6`; the last three form the triangle on `0, 1, 2`. -/
def sevenG : EdgeWorld (Fin 7) (Fin 6) where
  ends := ![{3, 4}, {3, 5}, {3, 6}, {0, 1}, {1, 2}, {0, 2}]
  two := by decide
  simple := by decide
  covered := by decide

/-- The same two unlabelled components as `sevenG`, but with the edge-number assignment of the two
groups of three swapped: the first three numbered edges now form the triangle. -/
def sevenH : EdgeWorld (Fin 7) (Fin 6) where
  ends := ![{0, 1}, {1, 2}, {0, 2}, {3, 4}, {3, 5}, {3, 6}]
  two := by decide
  simple := by decide
  covered := by decide

/-- Row 3 of Ω5.1: `sevenG` and `sevenH` are isomorphic as unlabelled graphs (indeed their
unlabelled edge sets coincide, witnessed by the identity vertex map), agree on *every* pairwise
meeting question, yet answer the specified triple question `{0,1,2}` oppositely.  So endpoint
structure preserving the edge-number correspondence cannot be recovered from pairwise data plus
the vertex count. -/
theorem o5_seven_point_labels :
    Fintype.card (Fin 7) = 7 ∧ Fintype.card (Fin 6) = 6 ∧
      Meet sevenG ({0, 1, 2} : Finset (Fin 6)) ∧
      ¬ Meet sevenH ({0, 1, 2} : Finset (Fin 6)) ∧
      (∀ a b : Fin 6, a ≠ b →
        (Meet sevenG ({a, b} : Finset (Fin 6)) ↔ Meet sevenH ({a, b} : Finset (Fin 6)))) ∧
      (Finset.univ.image sevenG.ends) = (Finset.univ.image sevenH.ends) := by
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_⟩
  · simp only [Meet]; decide
  · simp only [Meet]; decide
  · simp only [Meet]; decide
  · decide

/-- **Ω5.1.**  Pairwise meeting data is not enough: (a) path vs claw, (b) triangle vs claw, and
(c) the seven-point triangle-plus-claw with swapped edge numbers (isomorphic underlying graphs,
opposite answers on the specified triple). -/
theorem o5_pair_incidence_fails :
    (Fintype.card (Fin 4) = 4 ∧ Fintype.card (Fin 3) = 3 ∧
        ¬ Meet pathWorld (Finset.univ) ∧ Meet clawWorld4 (Finset.univ)) ∧
      ((∀ e f : Fin 3, e ≠ f → Meet triWorld ({e, f} : Finset (Fin 3))) ∧
        (∀ e f : Fin 3, e ≠ f → Meet clawWorld4 ({e, f} : Finset (Fin 3))) ∧
        ¬ Meet triWorld (Finset.univ) ∧ Meet clawWorld4 (Finset.univ) ∧
        Fintype.card (Fin 3) = 3 ∧ Fintype.card (Fin 4) = 4) ∧
      (Fintype.card (Fin 7) = 7 ∧ Fintype.card (Fin 6) = 6 ∧
        Meet sevenG ({0, 1, 2} : Finset (Fin 6)) ∧
        ¬ Meet sevenH ({0, 1, 2} : Finset (Fin 6)) ∧
        (∀ a b : Fin 6, a ≠ b →
          (Meet sevenG ({a, b} : Finset (Fin 6)) ↔ Meet sevenH ({a, b} : Finset (Fin 6)))) ∧
        (Finset.univ.image sevenG.ends) = (Finset.univ.image sevenH.ends)) :=
  ⟨o5_path_vs_claw, o5_triangle_vs_claw, o5_seven_point_labels⟩

/-! ## 10. Ω5.3: temporal twins and matching cost (basics) -/

/-- Complete internal difference table of a two-point frame: it records exactly whether two
positions are different (the complete-graph distinguishing structure). -/
def completeDiff (x y : Fin 2) : Bool := if x = y then false else true

/-- **Ω5.3 (temporal twins).**  Two frames with two distinguishable positions, each carrying the
complete internal difference table, allow both the identity and the swap as structure-preserving
correspondences; both preserve all internal difference data, yet they answer "is the first
frame's left point still on the left?" oppositely.  Hence internal tables alone cannot recover
the cross-frame identity correspondence. -/
theorem o5_temporal_twins_inc :
    ∃ (D₁ D₂ : Fin 2 → Fin 2 → Bool) (π₁ π₂ : Equiv.Perm (Fin 2)),
      D₁ = completeDiff ∧ D₂ = completeDiff ∧ π₁ ≠ π₂ ∧
        (∀ x y, D₁ x y = D₁ (π₁ x) (π₁ y)) ∧
        (∀ x y, D₂ x y = D₂ (π₂ x) (π₂ y)) ∧
        π₁ 0 = 0 ∧ π₂ 0 = 1 := by
  refine ⟨completeDiff, completeDiff, 1, Equiv.swap 0 1, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun e : Equiv.Perm (Fin 2) => e 0) h
    simp only [Equiv.Perm.coe_one, id_eq] at h0
    rw [Equiv.swap_apply_left] at h0
    exact (by decide : (0 : Fin 2) ≠ 1) h0
  · intro x y
    simp
  · intro x y
    fin_cases x <;> fin_cases y <;> decide
  · simp
  · rw [Equiv.swap_apply_left]

/-- **Ω5.3 (matching cost, upper bound).**  If `n - 1` point correspondences are known, the whole
cross-frame bijection is determined: any two permutations agreeing on a set of at least `n - 1`
positions coincide. -/
theorem o5_matching_upper_inc {n : ℕ} (Q : Finset (Fin n)) (hQ : n - 1 ≤ Q.card) :
    ∀ π₁ π₂ : Equiv.Perm (Fin n), (∀ i ∈ Q, π₁ i = π₂ i) → π₁ = π₂ := by
  classical
  intro π₁ π₂ hagree
  by_contra hne
  let σ : Equiv.Perm (Fin n) := π₂⁻¹ * π₁
  have hσne : σ ≠ 1 := by
    intro hσ
    apply hne
    have hπ : π₁ = π₂ * σ := by
      simp only [σ]
      rw [← mul_assoc, mul_inv_cancel, one_mul]
    rw [hσ, mul_one] at hπ
    exact hπ
  have hsub : Q ⊆ Finset.univ.filter (fun i : Fin n => σ i = i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp [σ, hagree i hi]
  have hcardQ : n - 1 ≤ (Finset.univ.filter (fun i : Fin n => σ i = i)).card :=
    le_trans hQ (Finset.card_le_card hsub)
  have hcompl : (Finset.univ.filter (fun i : Fin n => ¬ σ i = i)) = σ.support := by
    ext i
    simp [Equiv.Perm.support, ne_eq]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n => σ i = i)
  have huniv : (Finset.univ : Finset (Fin n)).card = n := by simp
  have hsle : σ.support.card ≤ n := by
    simpa using Finset.card_le_univ σ.support
  have hcard : (Finset.univ.filter (fun i : Fin n => σ i = i)).card = n - σ.support.card := by
    rw [hcompl] at hsplit
    omega
  have h2 : 2 ≤ σ.support.card := Equiv.Perm.two_le_card_support_of_ne_one hσne
  omega

/-- **Ω5.3 (matching cost, lower bound).**  If at least two positions are left unqueried, the
correspondence is not determined: two distinct permutations agree on the queried set (obtained by
composing with the swap of the two unqueried positions). -/
theorem o5_matching_lower_inc {n : ℕ} (Q : Finset (Fin n)) (hQ : Q.card + 2 ≤ n) :
    ∃ π₁ π₂ : Equiv.Perm (Fin n), π₁ ≠ π₂ ∧ ∀ i ∈ Q, π₁ i = π₂ i := by
  classical
  have hcompl : 2 ≤ (Finset.univ \ Q).card := by
    rw [Finset.card_sdiff]
    simp only [Finset.inter_univ, Finset.univ_inter, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ Q).card)
  have haQ : a ∉ Q := (Finset.mem_sdiff.mp ha).2
  have hbQ : b ∉ Q := (Finset.mem_sdiff.mp hb).2
  refine ⟨1, Equiv.swap a b, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun e : Equiv.Perm (Fin n) => e a) h
    simp only [Equiv.Perm.coe_one, id_eq] at h0
    rw [Equiv.swap_apply_left] at h0
    exact hab h0
  · intro i hi
    have hia : i ≠ a := fun h => haQ (h ▸ hi)
    have hib : i ≠ b := fun h => hbQ (h ▸ hi)
    show (1 : Equiv.Perm (Fin n)) i = (Equiv.swap a b) i
    rw [Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_of_ne_of_ne hia hib]

/-- **Ω5.3 (matching cost).**  Worst case, exactly `n - 1` point-correspondence queries are needed
to recover the cross-frame bijection: `n - 1` always suffice (`o5_matching_upper_inc`) and fewer do
not (`o5_matching_lower_inc`). -/
theorem o5_matching_cost_inc {n : ℕ} (Q : Finset (Fin n)) :
    (n - 1 ≤ Q.card →
        ∀ π₁ π₂ : Equiv.Perm (Fin n), (∀ i ∈ Q, π₁ i = π₂ i) → π₁ = π₂) ∧
      (Q.card + 2 ≤ n →
        ∃ π₁ π₂ : Equiv.Perm (Fin n), π₁ ≠ π₂ ∧ ∀ i ∈ Q, π₁ i = π₂ i) :=
  ⟨fun h => o5_matching_upper_inc Q h, fun h => o5_matching_lower_inc Q h⟩
