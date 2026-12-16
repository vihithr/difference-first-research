/-
# MathlibEnv.V4.Omega.Polarity — Track Ω1: label-free cuts are exactly affine parities

Working over `BitVec n := Fin n → ZMod 2`, a binary reading `f` induces a cut
`D_f(x, y) := (f x ≠ f y)`.  This file proves (plan_v4 §Ω1, recon §H):

* `o1_cut_iff_global_flip` — two binary readings give the same cut iff they are
  equal or differ by one global flip (`f x = g x + 1`).
* `o1_stable_iff_affine` — `f` is `CutStable` (its cut is invariant under every
  common translation of the inputs) iff `f` is affine parity:
  `f x = c + ∑ i ∈ S, x i`.
* `o1_stable_count` / `o1_cut_count` — exactly `2^{n+1}` labelled tables are
  cut-stable; `o1_cut_count_normalized` — exactly `2^n` of them have `f 0 = 0`
  (one representative per complementary pair, i.e. `2^n` unlabelled cuts), and
  `o1_nonconstant_stable_count` — `2^{n+1} - 2` nonconstant ones.
* `o1_and_fails` — the AND cut on `BitVec 2` is not cut-stable (explicit
  translation counterexample), while `o1_xor_stable` is the positive control.

Proof route for the classification: in `ZMod 2`, `a ≠ b ↔ a + b = 1`.  Setting
`y = 0` in cut-stability gives `f (x + a) + f a = f x + f 0`; hence
`h x := f x + f 0` is additive with `h 0 = 0`.  Decomposing
`x = ∑ i, Pi.single i (x i)` and using additivity gives
`h x = ∑ i, x i * h (Pi.single i 1)`, so with `S := {i | h (e_i) = 1}` and
`c := f 0` we get `f x = c + ∑ i ∈ S, x i`.  The converse is by computation:
a common input translation adds the same constant `∑ i ∈ S, a i` to both
values, which does not change whether they differ.

PARTIAL (Ω1.2, calibration cost — skeleton only, not proved here):
`HasConstFlip f a` below is the predicate defining the subspace
`H_f = {a | ∃ b, ∀ x, f (x + a) + f x = b}`; we prove it contains `0` and is
closed under addition (`o1_flipConst_zero`, `o1_flipConst_add`), the first
step toward `H_f ≤ ...` being a subspace.  The cost theorems
`o1_anchor_cost` (worst-case linear calibrations `= n - dim H_f`) and
`o1_coordinate_cost` (`=#{i | e_i ∉ H_f}`) are **not** proved in this file.
-/
import MathlibEnv.V4.Core

open Finset
open scoped Classical

namespace MathlibEnv.V4.Omega

/-- `n` binary coordinates over `ZMod 2`. -/
abbrev BitVec (n : ℕ) := Fin n → ZMod 2

/-! ## Small `ZMod 2` brute-force helpers -/

theorem zmod2_ne_iff_add_eq_one {a b : ZMod 2} : a ≠ b ↔ a + b = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

theorem zmod2_add_self_cancel {a b : ZMod 2} : (a + b) + b = a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

theorem zmod2_add_add_cancel {a b c : ZMod 2} : (a + c) + (b + c) = a + b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;> decide

/-- In `ZMod 2`, `a + b = 1 ↔ c + d = 1` implies `a + b = c + d`
(both sides lie in `{0, 1}`). -/
theorem zmod2_add_eq_of_eq_one_iff {a b c d : ZMod 2}
    (h : a + b = 1 ↔ c + d = 1) : a + b = c + d := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one d with rfl | rfl <;> revert h <;> decide

/-- In `ZMod 2`, `a + b = c + d` implies `a + d = c + b`. -/
theorem zmod2_swap_add {a b c d : ZMod 2} (h : a + b = c + d) : a + d = c + b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one d with rfl | rfl <;> revert h <;> decide

/-- Transitivity of the "sum is constant" relation in `ZMod 2`. -/
theorem zmod2_add_trans {p q r s t : ZMod 2} (h1 : p + q = t) (h2 : q + r = s) :
    p + r = t + s := by
  rcases zmod2_eq_zero_or_one p with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one q with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one r with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one s with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one t with rfl | rfl <;> revert h1 h2 <;> decide

/-- Equal second components of matching cuts force equal first components. -/
theorem zmod2_first_eq_of_second_eq {a b c d : ZMod 2}
    (h : (a ≠ b) ↔ (c ≠ d)) (hb : b = d) : a = c := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one d with rfl | rfl <;> revert h hb <;> decide

/-- Differing second components of matching cuts force a global flip. -/
theorem zmod2_eq_add_one_of_ne_of_ne_iff {a b c d : ZMod 2}
    (h : (a ≠ b) ↔ (c ≠ d)) (hb : b ≠ d) : a = c + 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one d with rfl | rfl <;> revert h hb <;> decide

/-! ## Ω1.1 — same cut iff equal or globally flipped -/

/-- Two binary readings on the same (nonempty) carrier induce the same cut
iff they are equal or differ by one global flip. -/
theorem o1_cut_iff_global_flip {n : ℕ} (f g : BitVec n → ZMod 2) :
    (∀ x y, (f x ≠ f y) ↔ (g x ≠ g y)) ↔ (f = g ∨ ∀ x, f x = g x + 1) := by
  constructor
  · intro h
    by_cases h0 : f 0 = g 0
    · exact Or.inl (funext fun x => zmod2_first_eq_of_second_eq (h x 0) h0)
    · exact Or.inr (fun x => zmod2_eq_add_one_of_ne_of_ne_iff (h x 0) h0)
  · rintro (rfl | hf)
    · exact fun _ _ => Iff.rfl
    · intro x y
      rw [hf x, hf y]
      constructor
      · intro hne heq
        exact hne (by rw [heq])
      · intro hne heq
        exact hne (add_right_cancel heq)

/-! ## Ω1.1 — cut-stability iff affine parity -/

/-- `f` is cut-stable: translating both inputs by the same `a` never changes
whether the outputs differ. -/
def CutStable {n : ℕ} (f : BitVec n → ZMod 2) : Prop :=
  ∀ a x y, (f (x + a) ≠ f (y + a)) ↔ (f x ≠ f y)

/-- The affine parity table attached to `(c, S)`. -/
def affineTable {n : ℕ} (p : ZMod 2 × Finset (Fin n)) : BitVec n → ZMod 2 :=
  fun x => p.1 + ∑ i ∈ p.2, x i

theorem o1_stable_iff_affine {n : ℕ} (f : BitVec n → ZMod 2) :
    CutStable f ↔ ∃ (c : ZMod 2) (S : Finset (Fin n)),
      ∀ x, f x = c + ∑ i ∈ S, x i := by
  constructor
  · -- Forward: `y = 0` gives an additive equation; decompose in coordinates.
    intro hf
    -- Key equation: `f (x + a) + f a = f x + f 0`.
    have key : ∀ a x : BitVec n, f (x + a) + f a = f x + f 0 := by
      intro a x
      have h1 := hf a x 0
      simp only [zero_add] at h1
      rw [zmod2_ne_iff_add_eq_one, zmod2_ne_iff_add_eq_one] at h1
      exact zmod2_add_eq_of_eq_one_iff h1
    -- `h x := f x + f 0` is additive and vanishes at `0`.
    set h : BitVec n → ZMod 2 := fun x => f x + f 0 with hh
    have hh_apply : ∀ x, h x = f x + f 0 := fun x => rfl
    have h_zero : h 0 = 0 := by rw [hh_apply]; exact zmod2_add_self _
    have h_add : ∀ x a : BitVec n, h (x + a) = h x + h a := by
      intro x a
      rw [hh_apply, hh_apply, hh_apply, zmod2_add_add_cancel]
      exact zmod2_swap_add (key a x)
    -- Additivity over finset sums.
    have h_sum : ∀ (s : Finset (Fin n)) (v : Fin n → BitVec n),
        h (∑ i ∈ s, v i) = ∑ i ∈ s, h (v i) := by
      intro s v
      induction s using Finset.induction with
      | empty => simp [h_zero]
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, h_add, ih]
    -- Coordinate decomposition: `x = ∑ i, Pi.single i (x i)`.
    have h_decomp : ∀ x : BitVec n, x = ∑ i, Pi.single i (x i) := by
      intro x
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hne
        simp [show j ≠ i from fun hj => hne hj.symm]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    -- Scaling a coordinate: `h (Pi.single i t) = t * h (Pi.single i 1)`.
    have h_single : ∀ (t : ZMod 2) (i : Fin n),
        h (Pi.single i t) = t * h (Pi.single i 1) := by
      intro t i
      rcases zmod2_eq_zero_or_one t with rfl | rfl
      · have h0 : (Pi.single i (0 : ZMod 2) : BitVec n) = 0 := by
          funext j
          by_cases hj : j = i <;> simp [hj]
        rw [h0, h_zero]
        simp
      · simp
    -- Hence `h x = ∑ i, x i * h (e_i)`.
    have h_formula : ∀ x : BitVec n, h x = ∑ i, x i * h (Pi.single i 1) := by
      intro x
      conv_lhs => rw [h_decomp x]
      rw [h_sum Finset.univ (fun i => Pi.single i (x i))]
      exact Finset.sum_congr rfl fun i _ => h_single (x i) i
    -- Restrict the sum to `S = {i | h (e_i) = 1}`.
    refine ⟨f 0, Finset.univ.filter (fun i => h (Pi.single i 1) = 1), fun x => ?_⟩
    have hsum : (∑ i ∈ Finset.univ.filter (fun i => h (Pi.single i 1) = 1), x i)
        = ∑ i, x i * h (Pi.single i 1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases zmod2_eq_zero_or_one (h (Pi.single i 1)) with h0 | h1
      · have hne : ¬ (h (Pi.single i 1) = 1) := by rw [h0]; decide
        simp [h0]
      · simp [h1]
    have hfx : f x = h x + f 0 := by
      rw [hh_apply]
      exact (zmod2_add_self_cancel (a := f x) (b := f 0)).symm
    rw [hfx, h_formula, ← hsum, add_comm]
  · -- Backward: a common translation adds the same constant to both values.
    rintro ⟨c, S, hf⟩
    intro a x y
    have key : ∀ z : BitVec n, f (z + a) = f z + ∑ i ∈ S, a i := by
      intro z
      rw [hf (z + a), hf z]
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      abel
    rw [key x, key y]
    constructor
    · intro hne heq
      exact hne (by rw [heq])
    · intro hne heq
      exact hne (add_right_cancel heq)

/-! ## Ω1.1 — counting cut-stable tables -/

/-- Sum of a coordinate vector over a finset is the membership indicator. -/
theorem sum_single_mem {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    ∑ j ∈ S, Pi.single i (1 : ZMod 2) j = if i ∈ S then 1 else 0 := by
  by_cases hi : i ∈ S
  · rw [Finset.sum_eq_single i]
    · rw [if_pos hi]
      exact Pi.single_eq_same i 1
    · intro j _ hji
      simp [hji]
    · intro h'
      exact absurd hi h'
  · rw [Finset.sum_eq_zero]
    · simp [hi]
    · intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [hji]

/-- The parametrization `(c, S) ↦ affineTable (c, S)` is injective:
`c` is the value at `0`, and `i ∈ S` iff the value at `e_i` differs from `c`. -/
theorem affineTable_injective {n : ℕ} : Function.Injective (affineTable (n := n)) := by
  rintro ⟨c, S⟩ ⟨c', S'⟩ heq
  have hc : c = c' := by
    have h0 := congr_fun heq (0 : BitVec n)
    simpa [affineTable] using h0
  refine Prod.ext hc ?_
  ext i
  have hi := congr_fun heq (Pi.single i (1 : ZMod 2))
  simp only [affineTable] at hi
  rw [sum_single_mem, sum_single_mem] at hi
  rw [hc] at hi
  have hif : (if i ∈ S then (1 : ZMod 2) else 0) = (if i ∈ S' then (1 : ZMod 2) else 0) :=
    add_left_cancel hi
  by_cases hS : i ∈ S <;> by_cases hS' : i ∈ S'
  · simp [hS, hS']
  · rw [if_pos hS, if_neg hS'] at hif
    exact absurd hif (by decide)
  · rw [if_neg hS, if_pos hS'] at hif
    exact absurd hif (by decide)
  · simp [hS, hS']

/-- Exactly `2^{n+1}` labelled tables are cut-stable. -/
theorem o1_stable_count (n : ℕ) :
    (Finset.univ.filter (fun f : BitVec n → ZMod 2 => CutStable f)).card = 2 ^ (n + 1) := by
  have himg : Finset.univ.filter (fun f : BitVec n → ZMod 2 => CutStable f)
      = Finset.univ.image affineTable := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hf
      obtain ⟨c, S, hfS⟩ := (o1_stable_iff_affine f).mp hf
      exact ⟨(c, S), by
        funext x
        exact (hfS x).symm⟩
    · rintro ⟨⟨c, S⟩, rfl⟩
      exact (o1_stable_iff_affine _).mpr ⟨c, S, fun _ => rfl⟩
  rw [himg, Finset.card_image_of_injective _ affineTable_injective, Finset.card_univ,
    Fintype.card_prod, ZMod.card, Fintype.card_finset, Fintype.card_fin, pow_succ']

/-- Ω1 cut count, labelled form: `2^{n+1}` labelled cut-stable tables. -/
theorem o1_cut_count (n : ℕ) :
    (Finset.univ.filter (fun f : BitVec n → ZMod 2 => CutStable f)).card = 2 ^ (n + 1) :=
  o1_stable_count n

/-- Normalizing `f 0 = 0` picks one representative per complementary pair:
exactly `2^n` unlabelled cuts. -/
theorem o1_cut_count_normalized (n : ℕ) :
    (Finset.univ.filter (fun f : BitVec n → ZMod 2 => CutStable f ∧ f 0 = 0)).card
      = 2 ^ n := by
  have hinj : Function.Injective (fun S : Finset (Fin n) => affineTable (0, S)) := by
    intro S S' h
    have := affineTable_injective (a₁ := ((0, S) : ZMod 2 × Finset (Fin n)))
      (a₂ := ((0, S') : ZMod 2 × Finset (Fin n))) h
    exact (Prod.mk.injEq ..).mp this |>.2
  have himg : Finset.univ.filter (fun f : BitVec n → ZMod 2 => CutStable f ∧ f 0 = 0)
      = Finset.univ.image (fun S : Finset (Fin n) => affineTable (0, S)) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hf, hf0⟩
      obtain ⟨c, S, hfS⟩ := (o1_stable_iff_affine f).mp hf
      have hc : c = 0 := by
        have h0 := hfS 0
        simp [hf0] at h0
        exact h0.symm
      refine ⟨S, ?_⟩
      funext x
      rw [hfS x, hc]
      rfl
    · rintro ⟨S, rfl⟩
      refine ⟨?_, ?_⟩
      · exact (o1_stable_iff_affine _).mpr ⟨0, S, fun _ => rfl⟩
      · simp [affineTable]
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin]

/-- Nonconstant cut-stable tables: `2^{n+1} - 2` (all but the two constants). -/
theorem o1_nonconstant_stable_count (n : ℕ) :
    (Finset.univ.filter (fun f : BitVec n → ZMod 2 => CutStable f ∧ ¬ ∀ x y, f x = f y)).card
      = 2 ^ (n + 1) - 2 := by
  set A := Finset.univ.filter (fun f : BitVec n → ZMod 2 => CutStable f) with hAdef
  set B := Finset.univ.filter
    (fun f : BitVec n → ZMod 2 => CutStable f ∧ ¬ ∀ x y, f x = f y) with hBdef
  have hc0 : CutStable (fun _ : BitVec n => (0 : ZMod 2)) :=
    (o1_stable_iff_affine _).mpr ⟨0, ∅, fun _ => by simp⟩
  have hc1 : CutStable (fun _ : BitVec n => (1 : ZMod 2)) :=
    (o1_stable_iff_affine _).mpr ⟨1, ∅, fun _ => by simp⟩
  have h01 : (fun _ : BitVec n => (0 : ZMod 2)) ≠ (fun _ : BitVec n => (1 : ZMod 2)) := by
    intro h
    have := congr_fun h (0 : BitVec n)
    exact absurd this (by decide)
  have hA : A = B ∪ {(fun _ : BitVec n => (0 : ZMod 2)), (fun _ : BitVec n => (1 : ZMod 2))} := by
    ext f
    simp only [hAdef, hBdef, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hf
      by_cases hconst : ∀ x y, f x = f y
      · right
        rcases zmod2_eq_zero_or_one (f 0) with h0 | h0
        · left
          funext x
          rw [hconst x 0, h0]
        · right
          funext x
          rw [hconst x 0, h0]
      · exact Or.inl ⟨hf, hconst⟩
    · rintro (⟨hf, -⟩ | rfl | rfl)
      · exact hf
      · exact hc0
      · exact hc1
  have hdisj : Disjoint B {(fun _ : BitVec n => (0 : ZMod 2)),
      (fun _ : BitVec n => (1 : ZMod 2))} := by
    rw [Finset.disjoint_left]
    intro f hfB hfpair
    simp only [hBdef, Finset.mem_filter, Finset.mem_univ, true_and] at hfB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hfpair
    rcases hfpair with rfl | rfl
    · exact hfB.2 (fun x y => rfl)
    · exact hfB.2 (fun x y => rfl)
  have hcard : B.card + 2 = 2 ^ (n + 1) := by
    have h1 : A.card = 2 ^ (n + 1) := o1_stable_count n
    rw [hA, Finset.card_union_of_disjoint hdisj, Finset.card_pair h01] at h1
    omega
  omega

/-! ## Ω1.1 — AND fails; XOR is the positive control -/

/-- The unlabelled AND cut on `BitVec 2` is not cut-stable:
`00, 01` both map to `0`, but after translating by `10` they become
`10, 11`, mapping to `0, 1`. -/
theorem o1_and_fails : ¬ CutStable (fun x : BitVec 2 => x 0 * x 1) := by
  intro h
  have h01 := h (Pi.single 0 1) 0 (Pi.single 1 1)
  simp only [Pi.add_apply, Pi.zero_apply, Pi.single_apply] at h01
  norm_num at h01

/-- Positive control: XOR (parity of both coordinates) is cut-stable. -/
theorem o1_xor_stable : CutStable (fun x : BitVec 2 => x 0 + x 1) := by
  apply (o1_stable_iff_affine _).mpr
  refine ⟨0, Finset.univ, fun x => ?_⟩
  simp [Fin.sum_univ_two]

/-! ## Ω1.2 PARTIAL — the flip-constant subspace `H_f` (skeleton)

`o1_anchor_cost` and `o1_coordinate_cost` from plan §Ω1.2 (worst-case number
of binary-linear calibration questions `= n - dim H_f`, resp.
`#{i | e_i ∉ H_f}` for per-coordinate questions) are **not** proved here.
Below is the first step: `H_f` contains `0` and is closed under addition. -/

/-- `a` is a flip-constant direction for `f` if translating by `a` flips `f`
by a constant independent of `x`.  `H_f` is the set of such `a`. -/
def HasConstFlip {n : ℕ} (f : BitVec n → ZMod 2) (a : BitVec n) : Prop :=
  ∃ b : ZMod 2, ∀ x, f (x + a) + f x = b

theorem o1_flipConst_zero {n : ℕ} (f : BitVec n → ZMod 2) : HasConstFlip f 0 := by
  refine ⟨0, fun x => ?_⟩
  rw [add_zero]
  exact zmod2_add_self _

theorem o1_flipConst_add {n : ℕ} {f : BitVec n → ZMod 2} {a a' : BitVec n}
    (ha : HasConstFlip f a) (ha' : HasConstFlip f a') : HasConstFlip f (a + a') := by
  obtain ⟨b, hb⟩ := ha
  obtain ⟨b', hb'⟩ := ha'
  refine ⟨b' + b, fun x => ?_⟩
  have e1 := hb' (x + a)
  rw [add_assoc] at e1
  have e2 := hb x
  exact zmod2_add_trans (t := b') (s := b) e1 e2

end MathlibEnv.V4.Omega

