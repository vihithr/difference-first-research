import MathlibEnv.V6.Core

open Finset
open scoped BigOperators

namespace MathlibEnv.V6

/-! ### 内部辅助：两侧取反、坐标翻转、Walsh 字符的正交性 -/

private abbrev flipSide {n : ℕ} (x : Side n) : Side n := fun i => !x i

private lemma flipSide_involutive {n : ℕ} : Function.Involutive (@flipSide n) := by
  intro x
  funext i
  simp [flipSide]

private def flipSideEquiv (n : ℕ) : Side n ≃ Side n where
  toFun := flipSide
  invFun := flipSide
  left_inv := flipSide_involutive
  right_inv := flipSide_involutive

private lemma sgn_not_bool (b : Bool) :
    (if (!b) = true then (-1 : ℤ) else 1) = -(if b = true then (-1 : ℤ) else 1) := by
  cases b <;> simp

private lemma sgn_flipSide {n : ℕ} (x : Side n) (i : Fin n) :
    sgn (flipSide x) i = -sgn x i := by
  simp only [flipSide, sgn]
  exact sgn_not_bool (x i)

private lemma chi_flipSide {n : ℕ} (T : Finset (Fin n)) (x : Side n) :
    chi T (flipSide x) = (-1 : ℤ) ^ T.card * chi T x := by
  simp only [chi, sgn_flipSide, Finset.prod_neg]

private lemma chi_flipSide_even {n : ℕ} {T : Finset (Fin n)} (hT : Even T.card) (x : Side n) :
    chi T (flipSide x) = chi T x := by
  rw [chi_flipSide, Even.neg_one_pow hT, one_mul]

private lemma chi_flipSide_odd {n : ℕ} {T : Finset (Fin n)} (hT : Odd T.card) (x : Side n) :
    chi T (flipSide x) = -chi T x := by
  rw [chi_flipSide, Odd.neg_one_pow hT, neg_one_mul]

private def toggleAt {n : ℕ} (i : Fin n) (x : Side n) : Side n :=
  fun j => if j = i then !x j else x j

private lemma toggleAt_involutive {n : ℕ} (i : Fin n) : Function.Involutive (toggleAt i) := by
  intro x
  funext j
  by_cases h : j = i
  · subst h
    simp [toggleAt]
  · simp [toggleAt, h]

private def toggleEquiv (n : ℕ) (i : Fin n) : Side n ≃ Side n where
  toFun := toggleAt i
  invFun := toggleAt i
  left_inv := toggleAt_involutive i
  right_inv := toggleAt_involutive i

private lemma sgn_toggleAt {n : ℕ} (x : Side n) (i j : Fin n) :
    sgn (toggleAt i x) j = if j = i then -sgn x j else sgn x j := by
  by_cases h : j = i
  · subst h
    simpa [sgn, toggleAt] using sgn_not_bool (x j)
  · rw [if_neg h]
    have htj : (toggleAt i x) j = x j := by
      simp only [toggleAt]
      exact if_neg h
    simp only [sgn]
    rw [htj]

private lemma chi_toggleAt {n : ℕ} (T : Finset (Fin n)) (x : Side n) (i : Fin n) :
    chi T (toggleAt i x) = if i ∈ T then -chi T x else chi T x := by
  by_cases hi : i ∈ T
  · rw [if_pos hi]
    have h1 : ∏ j ∈ T, sgn (toggleAt i x) j = (-sgn x i) * ∏ j ∈ T.erase i, sgn x j := by
      conv_lhs => rw [← Finset.insert_erase hi]
      rw [Finset.prod_insert (Finset.notMem_erase i T)]
      congr 1
      · simpa [sgn, toggleAt] using sgn_not_bool (x i)
      · refine Finset.prod_congr rfl (fun j hj => ?_)
        rw [sgn_toggleAt, if_neg (Finset.mem_erase.mp hj).1]
    have h2 : ∏ j ∈ T, sgn x j = sgn x i * ∏ j ∈ T.erase i, sgn x j := by
      conv_lhs => rw [← Finset.insert_erase hi]
      rw [Finset.prod_insert (Finset.notMem_erase i T)]
    simp only [chi]
    rw [h1, h2, neg_mul]
  · rw [if_neg hi]
    simp only [chi]
    refine Finset.prod_congr rfl (fun j hj => ?_)
    rw [sgn_toggleAt, if_neg]
    intro hji
    exact hi (hji ▸ hj)

private lemma sgn_val {n : ℕ} (x : Side n) (i : Fin n) : sgn x i = 1 ∨ sgn x i = -1 := by
  simp only [sgn]
  cases x i <;> simp

private lemma sgn_mul_self {n : ℕ} (x : Side n) (i : Fin n) : sgn x i * sgn x i = 1 := by
  simp only [sgn]
  cases x i <;> norm_num

private lemma sgn_mul_eq_neg_one_iff {n : ℕ} (x y : Side n) (i : Fin n) :
    sgn x i * sgn y i = -1 ↔ x i ≠ y i := by
  simp only [sgn]
  cases x i <;> cases y i <;> simp

private lemma chi_mul_self {n : ℕ} (T : Finset (Fin n)) (x : Side n) :
    chi T x * chi T x = 1 := by
  simp only [chi]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun i _ => sgn_mul_self x i)

private lemma sum_chi_zero {n : ℕ} (T : Finset (Fin n)) (hT : T.Nonempty) :
    ∑ x : Side n, (chi T x : ℚ) = 0 := by
  obtain ⟨i, hi⟩ := hT
  have hstep : ∀ x : Side n, ((chi T (toggleAt i x) : ℚ)) = -(chi T x : ℚ) := by
    intro x
    rw [chi_toggleAt, if_pos hi]
    push_cast
    ring
  have h1 : (∑ x : Side n, (chi T (toggleAt i x) : ℚ)) = ∑ x : Side n, (chi T x : ℚ) :=
    Equiv.sum_comp (toggleEquiv n i) (fun x => (chi T x : ℚ))
  have h2 : (∑ x : Side n, (chi T (toggleAt i x) : ℚ)) = -(∑ x : Side n, (chi T x : ℚ)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun x _ => hstep x)
  linarith

private lemma sum_chi_mul_chi {n : ℕ} (U T : Finset (Fin n)) :
    ∑ x : Side n, ((chi U x : ℚ) * (chi T x : ℚ)) = if U = T then (2 : ℚ) ^ n else 0 := by
  classical
  by_cases h : U = T
  · rw [if_pos h, h]
    have hpt : ∀ x : Side n, ((chi T x : ℚ) * (chi T x : ℚ)) = 1 := by
      intro x
      rw [← Int.cast_mul, chi_mul_self]
      norm_num
    rw [Finset.sum_congr rfl (fun x _ => hpt x)]
    simp [Finset.card_univ, Fintype.card_fun]
  · rw [if_neg h]
    have hex : ∃ i : Fin n, (i ∈ U ∧ i ∉ T) ∨ (i ∈ T ∧ i ∉ U) := by
      by_contra hc
      apply h
      ext i
      constructor
      · intro hi
        by_contra hni
        exact hc ⟨i, Or.inl ⟨hi, hni⟩⟩
      · intro hi
        by_contra hni
        exact hc ⟨i, Or.inr ⟨hi, hni⟩⟩
    obtain ⟨i, hi | hi⟩ := hex
    · have hstep : ∀ x : Side n,
          ((chi U (toggleAt i x) : ℚ) * (chi T (toggleAt i x) : ℚ))
            = -((chi U x : ℚ) * (chi T x : ℚ)) := by
        intro x
        rw [chi_toggleAt, chi_toggleAt, if_pos hi.1, if_neg hi.2]
        push_cast
        ring
      have h1 : (∑ x : Side n, (chi U (toggleAt i x) : ℚ) * (chi T (toggleAt i x) : ℚ))
          = ∑ x : Side n, (chi U x : ℚ) * (chi T x : ℚ) :=
        Equiv.sum_comp (toggleEquiv n i) (fun x => (chi U x : ℚ) * (chi T x : ℚ))
      have h2 : (∑ x : Side n, (chi U (toggleAt i x) : ℚ) * (chi T (toggleAt i x) : ℚ))
          = -(∑ x : Side n, (chi U x : ℚ) * (chi T x : ℚ)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun x _ => hstep x)
      linarith
    · have hstep : ∀ x : Side n,
          ((chi U (toggleAt i x) : ℚ) * (chi T (toggleAt i x) : ℚ))
            = -((chi U x : ℚ) * (chi T x : ℚ)) := by
        intro x
        rw [chi_toggleAt, chi_toggleAt, if_neg hi.2, if_pos hi.1]
        push_cast
        ring
      have h1 : (∑ x : Side n, (chi U (toggleAt i x) : ℚ) * (chi T (toggleAt i x) : ℚ))
          = ∑ x : Side n, (chi U x : ℚ) * (chi T x : ℚ) :=
        Equiv.sum_comp (toggleEquiv n i) (fun x => (chi U x : ℚ) * (chi T x : ℚ))
      have h2 : (∑ x : Side n, (chi U (toggleAt i x) : ℚ) * (chi T (toggleAt i x) : ℚ))
          = -(∑ x : Side n, (chi U x : ℚ) * (chi T x : ℚ)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun x _ => hstep x)
      linarith

/-! ### 内部辅助：偶阶子集上的字符和 -/

private abbrev splitOn {n : ℕ} (S : Finset (Fin n)) (x : Side n) : Prop :=
  (∃ i ∈ S, x i = true) ∧ (∃ i ∈ S, x i = false)

private lemma sgn_eq_one_iff {n : ℕ} (x : Side n) (i : Fin n) :
    sgn x i = 1 ↔ x i = false := by
  simp only [sgn]
  cases x i <;> simp

private lemma sgn_eq_neg_one_iff {n : ℕ} (x : Side n) (i : Fin n) :
    sgn x i = -1 ↔ x i = true := by
  simp only [sgn]
  cases x i <;> simp

private lemma splitOn_iff_not_signUnif {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty)
    (x : Side n) :
    splitOn S x ↔ ¬((∀ i ∈ S, sgn x i = 1) ∨ (∀ i ∈ S, sgn x i = -1)) := by
  constructor
  · rintro ⟨⟨i, hi, hit⟩, ⟨j, hj, hjf⟩⟩ (h | h)
    · have h1 : sgn x i = 1 := h i hi
      have h2 : sgn x i = -1 := (sgn_eq_neg_one_iff x i).mpr hit
      linarith
    · have h1 : sgn x j = -1 := h j hj
      have h2 : sgn x j = 1 := (sgn_eq_one_iff x j).mpr hjf
      linarith
  · intro h
    have hex1 : ∃ i ∈ S, sgn x i ≠ 1 := by
      by_contra hc
      apply h
      left
      intro i hi
      by_contra hne
      exact hc ⟨i, hi, hne⟩
    obtain ⟨i, hi, hne1⟩ := hex1
    have htrue : x i = true := by
      rcases sgn_val x i with h1 | h1
      · exact absurd h1 hne1
      · exact (sgn_eq_neg_one_iff x i).mp h1
    have hex2 : ∃ j ∈ S, sgn x j ≠ -1 := by
      by_contra hc
      apply h
      right
      intro j hj
      by_contra hne
      exact hc ⟨j, hj, hne⟩
    obtain ⟨j, hj, hne2⟩ := hex2
    have hfalse : x j = false := by
      rcases sgn_val x j with h1 | h1
      · exact (sgn_eq_one_iff x j).mp h1
      · exact absurd h1 hne2
    exact ⟨⟨i, hi, htrue⟩, ⟨j, hj, hfalse⟩⟩

private lemma even_part_eq_half {n : ℕ} (S : Finset (Fin n)) (a : Fin n → ℚ) :
    (∑ T ∈ S.powerset.filter (fun T => Even T.card), ∏ i ∈ T, a i)
      = ((∏ i ∈ S, (1 + a i)) + (∏ i ∈ S, (1 - a i))) / 2 := by
  classical
  set E : ℚ := ∑ T ∈ S.powerset.filter (fun T => Even T.card), ∏ i ∈ T, a i with hE
  set O : ℚ := ∑ T ∈ S.powerset.filter (fun T => ¬ Even T.card), ∏ i ∈ T, a i with hO
  have hA : (∑ T ∈ S.powerset, ∏ i ∈ T, a i) = ∏ i ∈ S, (1 + a i) :=
    (Finset.prod_one_add (s := S) (f := a)).symm
  have hB' : (∑ T ∈ S.powerset, ∏ i ∈ T, (-a i)) = ∏ i ∈ S, (1 + -a i) :=
    (Finset.prod_one_add (s := S) (f := fun i => -a i)).symm
  have hBsign : ∀ T : Finset (Fin n),
      ∏ i ∈ T, (-a i) = (-1 : ℚ) ^ T.card * ∏ i ∈ T, a i := by
    intro T
    rw [Finset.prod_neg]
  have hBsimp : ∏ i ∈ S, (1 + -a i) = ∏ i ∈ S, (1 - a i) := by
    refine Finset.prod_congr rfl (fun i _ => ?_)
    ring
  have hB : (∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * ∏ i ∈ T, a i)
      = ∏ i ∈ S, (1 - a i) := by
    rw [← hBsimp, ← hB']
    exact Finset.sum_congr rfl (fun T _ => (hBsign T).symm)
  have hC : (∑ T ∈ S.powerset, ∏ i ∈ T, a i) = E + O := by
    have h := Finset.sum_filter_add_sum_filter_not (s := S.powerset)
      (p := fun T : Finset (Fin n) => Even T.card) (f := fun T => ∏ i ∈ T, a i)
    rw [hE, hO]
    linarith
  have hD : (∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * ∏ i ∈ T, a i) = E - O := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := S.powerset)
      (p := fun T : Finset (Fin n) => Even T.card)
      (f := fun T => (-1 : ℚ) ^ T.card * ∏ i ∈ T, a i)
    have hEven :
        (∑ T ∈ S.powerset.filter (fun T => Even T.card),
          (-1 : ℚ) ^ T.card * ∏ i ∈ T, a i) = E := by
      rw [hE]
      refine Finset.sum_congr rfl (fun T hT => ?_)
      rw [Even.neg_one_pow (Finset.mem_filter.mp hT).2, one_mul]
    have hOdd :
        (∑ T ∈ S.powerset.filter (fun T => ¬ Even T.card),
          (-1 : ℚ) ^ T.card * ∏ i ∈ T, a i) = -O := by
      rw [hO, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun T hT => ?_)
      rw [Odd.neg_one_pow (Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hT).2)]
      ring
    linarith
  linarith

private lemma even_chi_sum {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) (x : Side n) :
    (∑ T ∈ S.powerset.filter (fun T => Even T.card), (chi T x : ℚ))
      = (2 : ℚ) ^ (S.card - 1) * (if splitOn S x then 0 else 1) := by
  classical
  have hprod : (∑ T ∈ S.powerset.filter (fun T => Even T.card), (chi T x : ℚ))
      = ∑ T ∈ S.powerset.filter (fun T => Even T.card), ∏ i ∈ T, (sgn x i : ℚ) := by
    refine Finset.sum_congr rfl (fun T _ => ?_)
    rw [chi_unfold]
    push_cast
    rfl
  rw [hprod, even_part_eq_half S (fun i => (sgn x i : ℚ))]
  have hcard : S.card = (S.card - 1) + 1 :=
    (Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr hS)).symm
  have hpow : (2 : ℚ) ^ S.card = 2 * (2 : ℚ) ^ (S.card - 1) := by
    conv_lhs => rw [hcard, pow_succ]
    ring
  have hAc : ∀ c : ℚ, (∀ i ∈ S, (sgn x i : ℚ) = c) →
      ∏ i ∈ S, (1 + (sgn x i : ℚ)) = (1 + c) ^ S.card := by
    intro c hc
    have hcongr : ∏ i ∈ S, (1 + (sgn x i : ℚ)) = ∏ _i ∈ S, (1 + c) := by
      refine Finset.prod_congr rfl (fun i hi => ?_)
      rw [hc i hi]
    rw [hcongr, Finset.prod_const]
  have hBc : ∀ c : ℚ, (∀ i ∈ S, (sgn x i : ℚ) = c) →
      ∏ i ∈ S, (1 - (sgn x i : ℚ)) = (1 - c) ^ S.card := by
    intro c hc
    have hcongr : ∏ i ∈ S, (1 - (sgn x i : ℚ)) = ∏ _i ∈ S, (1 - c) := by
      refine Finset.prod_congr rfl (fun i hi => ?_)
      rw [hc i hi]
    rw [hcongr, Finset.prod_const]
  have hspos : S.card ≠ 0 := (Finset.card_pos.mpr hS).ne'
  by_cases h1 : ∀ i ∈ S, sgn x i = 1
  · have hA : ∏ i ∈ S, (1 + (sgn x i : ℚ)) = (2 : ℚ) ^ S.card := by
      rw [hAc 1 (fun i hi => by rw [h1 i hi]; norm_num)]
      norm_num
    have hB : ∏ i ∈ S, (1 - (sgn x i : ℚ)) = 0 := by
      rw [hBc 1 (fun i hi => by rw [h1 i hi]; norm_num)]
      have h10 : (1 : ℚ) - 1 = 0 := by norm_num
      rw [h10, zero_pow hspos]
    have hsp : ¬ splitOn S x := by
      rw [splitOn_iff_not_signUnif S hS x]
      intro h
      exact h (Or.inl h1)
    rw [hA, hB, if_neg hsp, hpow]
    ring
  · by_cases h2 : ∀ i ∈ S, sgn x i = -1
    · have hA : ∏ i ∈ S, (1 + (sgn x i : ℚ)) = 0 := by
        rw [hAc (-1) (fun i hi => by rw [h2 i hi]; norm_num)]
        have h1m : (1 : ℚ) + -1 = 0 := by norm_num
        rw [h1m, zero_pow hspos]
      have hB : ∏ i ∈ S, (1 - (sgn x i : ℚ)) = (2 : ℚ) ^ S.card := by
        rw [hBc (-1) (fun i hi => by rw [h2 i hi]; norm_num)]
        norm_num
      have hsp : ¬ splitOn S x := by
        rw [splitOn_iff_not_signUnif S hS x]
        intro h
        exact h (Or.inr h2)
      rw [hA, hB, if_neg hsp, hpow]
      ring
    · have hsp : splitOn S x := by
        rw [splitOn_iff_not_signUnif S hS x]
        intro h
        rcases h with h | h
        · exact h1 h
        · exact h2 h
      have hex1 : ∃ i ∈ S, sgn x i = -1 := by
        by_contra hc
        apply h1
        intro i hi
        rcases sgn_val x i with h | h
        · exact h
        · exact absurd ⟨i, hi, h⟩ hc
      obtain ⟨i, hi, hsi⟩ := hex1
      have hA : ∏ i ∈ S, (1 + (sgn x i : ℚ)) = 0 :=
        Finset.prod_eq_zero hi (by rw [hsi]; norm_num)
      have hex2 : ∃ j ∈ S, sgn x j = 1 := by
        by_contra hc
        apply h2
        intro j hj
        rcases sgn_val x j with h | h
        · exact absurd ⟨j, hj, h⟩ hc
        · exact h
      obtain ⟨j, hj, hsj⟩ := hex2
      have hB : ∏ i ∈ S, (1 - (sgn x i : ℚ)) = 0 :=
        Finset.prod_eq_zero hj (by rw [hsj]; norm_num)
      rw [hA, hB, if_pos hsp]
      ring

/-! ### C2：偶阶矩的精确反演 -/

private lemma cutPrice_univ {n : ℕ} {w : CutWt n} (hw : IsCutWt w) (hn : 0 < n) :
    cutPrice w (Finset.univ : Finset (Fin n)) = 1 := by
  have hconst : w (fun _ : Fin n => false) = 0 := hw.2.2.2
  have hconst' : w (fun _ : Fin n => true) = 0 := by
    have h := hw.2.1 (fun _ : Fin n => false)
    simpa [hconst] using h.symm
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hpt : ∀ x : Side n,
      (if splitOn (Finset.univ : Finset (Fin n)) x then w x else 0) = w x := by
    intro x
    by_cases h : splitOn (Finset.univ : Finset (Fin n)) x
    · rw [if_pos h]
    · rw [if_neg h]
      have hsign : (∀ i ∈ (Finset.univ : Finset (Fin n)), sgn x i = 1) ∨
          (∀ i ∈ (Finset.univ : Finset (Fin n)), sgn x i = -1) := by
        by_contra hc
        exact h ((splitOn_iff_not_signUnif Finset.univ huniv x).mpr hc)
      rcases hsign with h1 | h1
      · have hx : x = fun _ : Fin n => false := by
          funext i
          have hi := (sgn_eq_one_iff x i).mp (h1 i (Finset.mem_univ i))
          simpa using hi
        rw [hx, hconst]
      · have hx : x = fun _ : Fin n => true := by
          funext i
          have hi := (sgn_eq_neg_one_iff x i).mp (h1 i (Finset.mem_univ i))
          simpa using hi
        rw [hx, hconst']
  have hsplit : cutPrice w (Finset.univ : Finset (Fin n))
      = ∑ x : Side n, (if splitOn (Finset.univ : Finset (Fin n)) x then w x else 0) := rfl
  rw [hsplit, Finset.sum_congr rfl (fun x _ => hpt x), hw.2.2.1]

/-- C2 第一式：对任意 `IsCutWt` 与任意非空 `S`，
`2^{|S|-1}(1 - C(S)) = ∑_{T ⊆ S, |T| 偶} m_T`（`m_T` 为 Walsh 矩）。 -/
theorem even_moment_recurrence {n : ℕ} {w : CutWt n} (hw : IsCutWt w) {S : Finset (Fin n)}
    (hS : S.Nonempty) :
    (2 : ℚ) ^ (S.card - 1) * (1 - cutPrice w S)
      = ∑ T ∈ S.powerset.filter (fun T => Even T.card), cutMoment w T := by
  classical
  have hsplit : cutPrice w S = ∑ x : Side n, (if splitOn S x then w x else 0) := rfl
  have htot : (∑ x : Side n, w x) = 1 := hw.2.2.1
  have step1 : (1 : ℚ) - cutPrice w S
      = ∑ x : Side n, (w x - (if splitOn S x then w x else 0)) := by
    rw [hsplit, ← htot, Finset.sum_sub_distrib]
  have step2 : (2 : ℚ) ^ (S.card - 1) * (∑ x : Side n, (w x - (if splitOn S x then w x else 0)))
      = ∑ x : Side n, w x * ((2 : ℚ) ^ (S.card - 1) * (if splitOn S x then 0 else 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases h : splitOn S x
    · rw [if_pos h, if_pos h]
      ring
    · rw [if_neg h, if_neg h]
      ring
  have step3 : (∑ x : Side n, w x * ((2 : ℚ) ^ (S.card - 1) * (if splitOn S x then 0 else 1)))
      = ∑ x : Side n, w x * (∑ T ∈ S.powerset.filter (fun T => Even T.card), (chi T x : ℚ)) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [even_chi_sum S hS x]
  have step4 : (∑ x : Side n, w x * (∑ T ∈ S.powerset.filter (fun T => Even T.card), (chi T x : ℚ)))
      = ∑ T ∈ S.powerset.filter (fun T => Even T.card), cutMoment w T := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    rw [cutMoment_unfold]
  rw [step1, step2, step3, step4]

/-- C2 第二式：奇阶 Walsh 矩为零（对称提升的直接推论）。 -/
theorem odd_moment_zero {n : ℕ} {w : CutWt n} (hw : IsCutWt w) {T : Finset (Fin n)}
    (hT : Odd T.card) : cutMoment w T = 0 := by
  have hstep : ∀ x : Side n,
      w (flipSide x) * (chi T (flipSide x) : ℚ) = -(w x * (chi T x : ℚ)) := by
    intro x
    have hsym : w (flipSide x) = w x := (hw.2.1 x).symm
    rw [hsym, chi_flipSide_odd hT]
    push_cast
    ring
  have h1 : (∑ x : Side n, w (flipSide x) * (chi T (flipSide x) : ℚ))
      = ∑ x : Side n, w x * (chi T x : ℚ) :=
    Equiv.sum_comp (flipSideEquiv n) (fun x => w x * (chi T x : ℚ))
  have h2 : (∑ x : Side n, w (flipSide x) * (chi T (flipSide x) : ℚ))
      = -(∑ x : Side n, w x * (chi T x : ℚ)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun x _ => hstep x)
  rw [cutMoment_unfold]
  linarith

/-- C2 第三式：`∑_{T 偶} m_T = 0`（常值向量质量为零 + 对称性）。 -/
theorem moment_sum_zero {n : ℕ} {w : CutWt n} (hw : IsCutWt w) (hn : 0 < n) :
    ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun T => Even T.card),
      cutMoment w T = 0 := by
  have hrec := even_moment_recurrence (S := (Finset.univ : Finset (Fin n))) hw
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [cutPrice_univ hw hn] at hrec
  simpa using hrec.symm

/-- Walsh 字符乘积的完备性：`∑_T χ_T(y)χ_T(x) = 2^n [y = x]`。 -/
private lemma sum_chi_chi_mul {n : ℕ} (y x : Side n) :
    (∑ T : Finset (Fin n), ((chi T y : ℚ) * (chi T x : ℚ)))
      = if y = x then (2 : ℚ) ^ n else 0 := by
  classical
  have hfac : ∀ i : Fin n,
      (1 + (sgn y i : ℚ) * (sgn x i : ℚ)) = if y i = x i then (2 : ℚ) else 0 := by
    intro i
    by_cases h : y i = x i
    · rw [if_pos h]
      have h' : sgn y i = sgn x i := congrArg (fun b => if b then (-1 : ℤ) else 1) h
      rw [h', ← Int.cast_mul, sgn_mul_self]
      norm_num
    · rw [if_neg h, ← Int.cast_mul]
      have hmul : sgn y i * sgn x i = -1 := (sgn_mul_eq_neg_one_iff y x i).mpr h
      rw [hmul]
      norm_num
  have hprod : (∑ T : Finset (Fin n), ((chi T y : ℚ) * (chi T x : ℚ)))
      = ∏ i : Fin n, (1 + (sgn y i : ℚ) * (sgn x i : ℚ)) := by
    have h1 : (∑ T : Finset (Fin n), ((chi T y : ℚ) * (chi T x : ℚ)))
        = ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset,
            ((chi T y : ℚ) * (chi T x : ℚ)) := by
      rw [Finset.powerset_univ]
    rw [h1, Finset.prod_one_add]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    rw [chi_unfold, chi_unfold]
    push_cast
    rw [Finset.prod_mul_distrib]
  rw [hprod, Finset.prod_congr rfl (fun i _ => hfac i)]
  by_cases hyx : y = x
  · rw [if_pos hyx, hyx]
    have htwo : ∀ i : Fin n, (if x i = x i then (2 : ℚ) else 0) = 2 := by
      intro i
      rw [if_pos rfl]
    rw [Finset.prod_congr rfl (fun i _ => htwo i), Finset.prod_const, Finset.card_univ]
    simp [Fintype.card_fin]
  · rw [if_neg hyx]
    obtain ⟨i, hi⟩ : ∃ i : Fin n, y i ≠ x i := by
      by_contra hc
      apply hyx
      funext i
      by_contra hne
      exact hc ⟨i, hne⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg hi])

/-- C2 主式：Walsh 反演 `μ(x) = 2^{-n} ∑_{T 偶} m_T χ_T(x)`（ℚ 上，任意 `n`）。 -/
theorem walsh_inversion {n : ℕ} {w : CutWt n} (hw : IsCutWt w) (x : Side n) :
    w x = (∑ T ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun T => Even T.card),
      cutMoment w T * (chi T x : ℚ)) / (2 : ℚ) ^ n := by
  classical
  have hall : (∑ T : Finset (Fin n), cutMoment w T * (chi T x : ℚ)) = (2 : ℚ) ^ n * w x := by
    calc (∑ T : Finset (Fin n), cutMoment w T * (chi T x : ℚ))
        = ∑ T : Finset (Fin n), ∑ y : Side n,
            w y * ((chi T y : ℚ) * (chi T x : ℚ)) := by
          refine Finset.sum_congr rfl (fun T _ => ?_)
          rw [cutMoment_unfold, Finset.sum_mul]
          exact Finset.sum_congr rfl (fun y _ => by ring)
      _ = ∑ y : Side n, ∑ T : Finset (Fin n),
            w y * ((chi T y : ℚ) * (chi T x : ℚ)) := Finset.sum_comm
      _ = ∑ y : Side n, w y * (∑ T : Finset (Fin n), ((chi T y : ℚ) * (chi T x : ℚ))) := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.mul_sum]
      _ = ∑ y : Side n, w y * (if y = x then (2 : ℚ) ^ n else 0) := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [sum_chi_chi_mul]
      _ = (2 : ℚ) ^ n * w x := by
          rw [Finset.sum_eq_single x]
          · rw [if_pos rfl]
            ring
          · intro y _ hy
            rw [if_neg hy]
            ring
          · intro hx
            exact absurd (Finset.mem_univ x) hx
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Fin n)).powerset)
    (p := fun T : Finset (Fin n) => Even T.card)
    (f := fun T => cutMoment w T * (chi T x : ℚ))
  rw [Finset.powerset_univ] at hsplit
  have hodd : (∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => ¬ Even T.card),
      cutMoment w T * (chi T x : ℚ)) = 0 := by
    refine Finset.sum_eq_zero (fun T hT => ?_)
    rw [odd_moment_zero hw (Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hT).2), zero_mul]
  have heven : (∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => Even T.card),
      cutMoment w T * (chi T x : ℚ)) = (2 : ℚ) ^ n * w x := by
    linarith
  have h2 : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [Finset.powerset_univ, eq_div_iff h2, mul_comm]
  exact heven.symm

/-- C2 合成命题：全部偶阶 Walsh 矩相同 ⇒ 切割分布相同（Walsh 反演的直接推论）。 -/
theorem cut_reconstruction {n : ℕ} {w₁ w₂ : CutWt n} (h₁ : IsCutWt w₁) (h₂ : IsCutWt w₂)
    (hm : ∀ T : Finset (Fin n), Even T.card → cutMoment w₁ T = cutMoment w₂ T) : w₁ = w₂ := by
  funext x
  rw [walsh_inversion h₁ x, walsh_inversion h₂ x]
  congr 1
  refine Finset.sum_congr rfl (fun T hT => ?_)
  rw [hm T (Finset.mem_filter.mp hT).2]


/-- C2 的"价格 ⇒ 矩"递推：全部非空价格相同 ⇒ 全部偶阶矩相同。 -/
theorem moments_of_prices {n : ℕ} {w₁ w₂ : CutWt n} (h₁ : IsCutWt w₁) (h₂ : IsCutWt w₂)
    (hprice : ∀ S : Finset (Fin n), S.Nonempty → cutPrice w₁ S = cutPrice w₂ S) :
    ∀ T : Finset (Fin n), Even T.card → cutMoment w₁ T = cutMoment w₂ T := by
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro hT
    rcases T.eq_empty_or_nonempty with hT0 | hTne
    · subst hT0
      rw [cutMoment_unfold, cutMoment_unfold]
      simp only [chi, Finset.prod_empty, Int.cast_one, mul_one]
      rw [h₁.2.2.1, h₂.2.2.1]
    · have hrec₁ := even_moment_recurrence h₁ hTne
      have hrec₂ := even_moment_recurrence h₂ hTne
      rw [hprice T hTne] at hrec₁
      have hsum :
          (∑ U ∈ T.powerset.filter (fun U => Even U.card), cutMoment w₁ U)
            = ∑ U ∈ T.powerset.filter (fun U => Even U.card), cutMoment w₂ U :=
        hrec₁.symm.trans hrec₂
      have hmem : T ∈ T.powerset.filter (fun U => Even U.card) := by
        refine Finset.mem_filter.mpr ⟨?_, hT⟩
        exact Finset.mem_powerset.mpr (Finset.Subset.refl T)
      have hsplit₁ : (∑ U ∈ T.powerset.filter (fun U => Even U.card), cutMoment w₁ U)
          = cutMoment w₁ T
            + ∑ U ∈ (T.powerset.filter (fun U => Even U.card)).erase T, cutMoment w₁ U := by
        rw [← Finset.sum_erase_add _ _ hmem, add_comm]
      have hsplit₂ : (∑ U ∈ T.powerset.filter (fun U => Even U.card), cutMoment w₂ U)
          = cutMoment w₂ T
            + ∑ U ∈ (T.powerset.filter (fun U => Even U.card)).erase T, cutMoment w₂ U := by
        rw [← Finset.sum_erase_add _ _ hmem, add_comm]
      have hE : (∑ U ∈ (T.powerset.filter (fun U => Even U.card)).erase T, cutMoment w₁ U)
          = ∑ U ∈ (T.powerset.filter (fun U => Even U.card)).erase T, cutMoment w₂ U := by
        refine Finset.sum_congr rfl (fun U hU => ?_)
        rw [Finset.mem_erase] at hU
        obtain ⟨hUT, hUf⟩ := hU
        have hsub : U ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hUf).1
        have hssub : U ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hUT⟩
        exact ih U hssub (Finset.mem_filter.mp hUf).2
      calc cutMoment w₁ T
          = (∑ U ∈ T.powerset.filter (fun U => Even U.card), cutMoment w₁ U)
            - ∑ U ∈ (T.powerset.filter (fun U => Even U.card)).erase T, cutMoment w₁ U := by
            rw [hsplit₁]
            ring
        _ = (∑ U ∈ T.powerset.filter (fun U => Even U.card), cutMoment w₂ U)
            - ∑ U ∈ (T.powerset.filter (fun U => Even U.card)).erase T, cutMoment w₂ U := by
            rw [hsum, hE]
        _ = cutMoment w₂ T := by
            rw [hsplit₂]
            ring

/-- C2 合成命题（价格版）：全部非空 `S` 的共享价格相同 ⇒ 两个切割分布相同。 -/
theorem cut_reconstruction_of_prices {n : ℕ} {w₁ w₂ : CutWt n} (h₁ : IsCutWt w₁)
    (h₂ : IsCutWt w₂)
    (hprice : ∀ S : Finset (Fin n), S.Nonempty → cutPrice w₁ S = cutPrice w₂ S) :
    w₁ = w₂ :=
  cut_reconstruction h₁ h₂ (moments_of_prices h₁ h₂ hprice)
/-! ### C3 / C4：显式不可分对（字符构造） -/

/-- `k_n = 2⌊(n-1)/2⌋`。 -/
def probeK (n : ℕ) : ℕ := 2 * ((n - 1) / 2)

private lemma probeK_le (n : ℕ) : probeK n ≤ n - 1 := by
  have h := Nat.div_mul_le_self (n - 1) 2
  rw [probeK, Nat.mul_comm]
  exact h

private lemma probeK_even (n : ℕ) : Even (probeK n) :=
  ⟨(n - 1) / 2, by rw [probeK, Nat.two_mul]⟩

private lemma probeK_ge_two {n : ℕ} (hn : 3 ≤ n) : 2 ≤ probeK n := by
  have h1 : 0 < (n - 1) / 2 := Nat.div_pos (by omega) (by norm_num)
  have h2 : 2 * 1 ≤ 2 * ((n - 1) / 2) := Nat.mul_le_mul_left 2 h1
  rw [probeK]
  simpa using h2

private lemma chi_val {n : ℕ} (T : Finset (Fin n)) (x : Side n) :
    chi T x = 1 ∨ chi T x = -1 := by
  simp only [chi]
  induction T using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      rcases sgn_val x a with hs | hs <;> rcases ih with hp | hp <;> rw [hs, hp] <;> norm_num

private abbrev probeEmbU (n : ℕ) : Fin (probeK n) ↪ Fin n :=
  ⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 (le_trans (probeK_le n) (Nat.sub_le n 1))⟩,
    by
      intro a b h
      exact Fin.ext (by simpa using congrArg Fin.val h)⟩

private lemma probeSucc_lt (n : ℕ) (i : Fin (probeK n)) : (i : ℕ) + 1 < n := by
  have h1 : (i : ℕ) < probeK n := i.2
  have h2 : probeK n ≤ n - 1 := probeK_le n
  omega

private abbrev probeEmbV (n : ℕ) : Fin (probeK n) ↪ Fin n :=
  ⟨fun i => ⟨i.1 + 1, probeSucc_lt n i⟩,
    by
      intro a b h
      have hv := congrArg Fin.val h
      simp only at hv
      exact Fin.ext (by omega)⟩

/-- 不可分对的第一个位置集 `U = {0, …, k_n-1}`。 -/
noncomputable def probeU (n : ℕ) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin (probeK n))).map (probeEmbU n)

/-- 不可分对的第二个位置集 `V = {1, …, k_n}`。 -/
noncomputable def probeV (n : ℕ) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin (probeK n))).map (probeEmbV n)

private lemma probeU_card (n : ℕ) : (probeU n).card = probeK n := by
  rw [probeU, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma probeV_card (n : ℕ) : (probeV n).card = probeK n := by
  rw [probeV, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma probeU_nonempty {n : ℕ} (hn : 3 ≤ n) : (probeU n).Nonempty :=
  Finset.card_pos.mp (by rw [probeU_card]; exact lt_of_lt_of_le (by norm_num) (probeK_ge_two hn))

private lemma probeV_nonempty {n : ℕ} (hn : 3 ≤ n) : (probeV n).Nonempty :=
  Finset.card_pos.mp (by rw [probeV_card]; exact lt_of_lt_of_le (by norm_num) (probeK_ge_two hn))

private lemma probeU_ne_probeV {n : ℕ} (hn : 3 ≤ n) : probeU n ≠ probeV n := by
  intro h
  have hk : 0 < probeK n := lt_of_lt_of_le (by norm_num) (probeK_ge_two hn)
  have hmem : (⟨0, by omega⟩ : Fin n) ∈ probeU n := by
    rw [probeU]
    exact Finset.mem_map.mpr ⟨⟨0, hk⟩, Finset.mem_univ _, by exact Fin.ext rfl⟩
  rw [h] at hmem
  rw [probeV] at hmem
  obtain ⟨i, -, hi⟩ := Finset.mem_map.mp hmem
  have hv : i.1 + 1 = 0 := congrArg Fin.val hi
  omega

/-- C3 构造的正侧分布：在 `χ_U > χ_V`（值 `+2`）的向量上均匀。 -/
noncomputable def probeWtPos (n : ℕ) : CutWt n := fun x =>
  (1 + (chi (probeU n) x : ℚ)) * (1 - (chi (probeV n) x : ℚ)) / 2 ^ n

/-- C3 构造的负侧分布：在 `χ_U < χ_V`（值 `-2`）的向量上均匀。 -/
noncomputable def probeWtNeg (n : ℕ) : CutWt n := fun x =>
  (1 - (chi (probeU n) x : ℚ)) * (1 + (chi (probeV n) x : ℚ)) / 2 ^ n

private lemma probe_base_sum {n : ℕ} : (∑ x : Side n, (1 : ℚ)) = (2 : ℚ) ^ n := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun]
  simp

private lemma probe_mul_pow {n : ℕ} : ((1 / 2 ^ n : ℚ) * 2 ^ n) = 1 := by
  rw [one_div, inv_mul_cancel₀ (pow_ne_zero n (by norm_num))]

private lemma chi_falseConst (n : ℕ) (T : Finset (Fin n)) :
    chi T (fun _ : Fin n => false) = 1 := by
  rw [chi_unfold]
  exact Finset.prod_eq_one (fun i _ => by simp [sgn])

private lemma probeU_chi_flip {n : ℕ} (x : Side n) :
    chi (probeU n) (flipSide x) = chi (probeU n) x :=
  chi_flipSide_even (by rw [probeU_card]; exact probeK_even n) x

private lemma probeV_chi_flip {n : ℕ} (x : Side n) :
    chi (probeV n) (flipSide x) = chi (probeV n) x :=
  chi_flipSide_even (by rw [probeV_card]; exact probeK_even n) x

private lemma probe_cross_zero {n : ℕ} (hn : 3 ≤ n) :
    (∑ x : Side n, (chi (probeU n) x : ℚ) * (chi (probeV n) x : ℚ)) = 0 := by
  rw [sum_chi_mul_chi, if_neg (probeU_ne_probeV hn)]

private lemma probe_total_pos {n : ℕ} (hn : 3 ≤ n) : (∑ x : Side n, probeWtPos n x) = 1 := by
  have hUsum : (∑ x : Side n, (chi (probeU n) x : ℚ)) = 0 :=
    sum_chi_zero _ (probeU_nonempty hn)
  have hVsum : (∑ x : Side n, (chi (probeV n) x : ℚ)) = 0 :=
    sum_chi_zero _ (probeV_nonempty hn)
  have hUVsum := probe_cross_zero hn
  have hpt : ∀ x : Side n, probeWtPos n x
      = (1 / 2 ^ n) * ((1 + (chi (probeU n) x : ℚ)) * (1 - (chi (probeV n) x : ℚ))) := by
    intro x
    simp only [probeWtPos]
    ring
  have hexp : (∑ x : Side n, (1 + (chi (probeU n) x : ℚ)) * (1 - (chi (probeV n) x : ℚ)))
      = (2 : ℚ) ^ n := by
    have hsplit : ∀ x : Side n,
        (1 + (chi (probeU n) x : ℚ)) * (1 - (chi (probeV n) x : ℚ))
          = 1 + (chi (probeU n) x : ℚ) - (chi (probeV n) x : ℚ)
            - (chi (probeU n) x : ℚ) * (chi (probeV n) x : ℚ) := by
      intro x
      ring
    simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, probe_base_sum, hUsum,
      hVsum, hUVsum]
    ring
  calc (∑ x : Side n, probeWtPos n x)
      = ∑ x : Side n, (1 / 2 ^ n) * ((1 + (chi (probeU n) x : ℚ))
          * (1 - (chi (probeV n) x : ℚ))) := Finset.sum_congr rfl (fun x _ => hpt x)
    _ = (1 / 2 ^ n) * ∑ x : Side n, (1 + (chi (probeU n) x : ℚ))
          * (1 - (chi (probeV n) x : ℚ)) := by rw [Finset.mul_sum]
    _ = (1 / 2 ^ n) * (2 : ℚ) ^ n := by rw [hexp]
    _ = 1 := probe_mul_pow

private lemma probe_total_neg {n : ℕ} (hn : 3 ≤ n) : (∑ x : Side n, probeWtNeg n x) = 1 := by
  have hUsum : (∑ x : Side n, (chi (probeU n) x : ℚ)) = 0 :=
    sum_chi_zero _ (probeU_nonempty hn)
  have hVsum : (∑ x : Side n, (chi (probeV n) x : ℚ)) = 0 :=
    sum_chi_zero _ (probeV_nonempty hn)
  have hUVsum := probe_cross_zero hn
  have hpt : ∀ x : Side n, probeWtNeg n x
      = (1 / 2 ^ n) * ((1 - (chi (probeU n) x : ℚ)) * (1 + (chi (probeV n) x : ℚ))) := by
    intro x
    simp only [probeWtNeg]
    ring
  have hexp : (∑ x : Side n, (1 - (chi (probeU n) x : ℚ)) * (1 + (chi (probeV n) x : ℚ)))
      = (2 : ℚ) ^ n := by
    have hsplit : ∀ x : Side n,
        (1 - (chi (probeU n) x : ℚ)) * (1 + (chi (probeV n) x : ℚ))
          = 1 - (chi (probeU n) x : ℚ) + (chi (probeV n) x : ℚ)
            - (chi (probeU n) x : ℚ) * (chi (probeV n) x : ℚ) := by
      intro x
      ring
    simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, probe_base_sum, hUsum,
      hVsum, hUVsum]
    ring
  calc (∑ x : Side n, probeWtNeg n x)
      = ∑ x : Side n, (1 / 2 ^ n) * ((1 - (chi (probeU n) x : ℚ))
          * (1 + (chi (probeV n) x : ℚ))) := Finset.sum_congr rfl (fun x _ => hpt x)
    _ = (1 / 2 ^ n) * ∑ x : Side n, (1 - (chi (probeU n) x : ℚ))
          * (1 + (chi (probeV n) x : ℚ)) := by rw [Finset.mul_sum]
    _ = (1 / 2 ^ n) * (2 : ℚ) ^ n := by rw [hexp]
    _ = 1 := probe_mul_pow

private lemma probeWtPos_isCutWt {n : ℕ} (hn : 3 ≤ n) : IsCutWt (probeWtPos n) := by
  refine ⟨?_, ?_, probe_total_pos hn, ?_⟩
  · intro x
    rcases chi_val (probeU n) x with hu | hu <;> rcases chi_val (probeV n) x with hv | hv <;>
      simp only [probeWtPos, hu, hv] <;>
      exact div_nonneg (by norm_num) (by positivity)
  · intro x
    simp only [probeWtPos, probeU_chi_flip, probeV_chi_flip]
  · show (1 + (chi (probeU n) (fun _ : Fin n => false) : ℚ)) * (1 - (chi (probeV n) (fun _ : Fin n => false) : ℚ)) / 2 ^ n = 0
    rw [chi_falseConst, chi_falseConst]
    field_simp
    ring

private lemma probeWtNeg_isCutWt {n : ℕ} (hn : 3 ≤ n) : IsCutWt (probeWtNeg n) := by
  refine ⟨?_, ?_, probe_total_neg hn, ?_⟩
  · intro x
    rcases chi_val (probeU n) x with hu | hu <;> rcases chi_val (probeV n) x with hv | hv <;>
      simp only [probeWtNeg, hu, hv] <;>
      exact div_nonneg (by norm_num) (by positivity)
  · intro x
    simp only [probeWtNeg, probeU_chi_flip, probeV_chi_flip]
  · show (1 - (chi (probeU n) (fun _ : Fin n => false) : ℚ)) * (1 + (chi (probeV n) (fun _ : Fin n => false) : ℚ)) / 2 ^ n = 0
    rw [chi_falseConst, chi_falseConst]
    field_simp
    ring
/-- 切割分布间的总变差（归一化后）：cutTV w₁ w₂ = 1/2 · ∑_x |w₁ x - w₂ x|。 -/
noncomputable def cutTV {n : ℕ} (w₁ w₂ : CutWt n) : ℚ := (1 / 2) * ∑ x, |w₁ x - w₂ x|

/-! ### C3：下界（显式不可分对）与 C4：价格间隙 / 全变差 -/

private lemma probe_wt_diff {n : ℕ} (x : Side n) :
    probeWtPos n x - probeWtNeg n x
      = 2 * ((chi (probeU n) x : ℚ) - (chi (probeV n) x : ℚ)) / 2 ^ n := by
  simp only [probeWtPos, probeWtNeg]
  ring

private lemma probe_moment_diff {n : ℕ} (T : Finset (Fin n)) :
    cutMoment (probeWtPos n) T - cutMoment (probeWtNeg n) T
      = 2 * ((if T = probeU n then (1 : ℚ) else 0) - (if T = probeV n then (1 : ℚ) else 0)) := by
  have hexp : cutMoment (probeWtPos n) T - cutMoment (probeWtNeg n) T
      = ∑ x : Side n, (probeWtPos n x - probeWtNeg n x) * (chi T x : ℚ) := by
    rw [cutMoment_unfold, cutMoment_unfold, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  have hpt : ∀ x : Side n, (probeWtPos n x - probeWtNeg n x) * (chi T x : ℚ)
      = (2 / 2 ^ n) * (((chi (probeU n) x : ℚ) - (chi (probeV n) x : ℚ)) * (chi T x : ℚ)) := by
    intro x
    rw [probe_wt_diff]
    ring
  have hinner : (∑ x : Side n, ((chi (probeU n) x : ℚ) - (chi (probeV n) x : ℚ)) * (chi T x : ℚ))
      = (∑ x : Side n, (chi (probeU n) x : ℚ) * (chi T x : ℚ))
        - ∑ x : Side n, (chi (probeV n) x : ℚ) * (chi T x : ℚ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  rw [hexp, Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.mul_sum, hinner, sum_chi_mul_chi,
    sum_chi_mul_chi]
  rw [show (2 / (2 : ℚ) ^ n) * ((if probeU n = T then 2 ^ n else 0)
      - (if probeV n = T then 2 ^ n else 0))
      = 2 * ((if T = probeU n then (1 : ℚ) else 0) - (if T = probeV n then (1 : ℚ) else 0)) by
    by_cases h1 : T = probeU n
    · rw [if_pos h1.symm, if_pos h1]
      by_cases h2 : T = probeV n
      · rw [if_pos h2.symm, if_pos h2]
        ring
      · rw [if_neg (fun hh => h2 hh.symm), if_neg h2]
        field_simp
        ring
    · rw [if_neg (fun hh => h1 hh.symm), if_neg h1]
      by_cases h2 : T = probeV n
      · rw [if_pos h2.symm, if_pos h2]
        field_simp
        ring
      · rw [if_neg (fun hh => h2 hh.symm), if_neg h2]
        ring]

private lemma probe_even_filter_sum {n : ℕ} (S : Finset (Fin n)) (c : ℚ) (T₀ : Finset (Fin n))
    (hT₀ : Even T₀.card) :
    (∑ T ∈ S.powerset.filter (fun T => Even T.card), (if T = T₀ then c else 0))
      = if T₀ ⊆ S then c else 0 := by
  classical
  rw [Finset.sum_ite_eq']
  by_cases h : T₀ ∈ S.powerset.filter (fun T => Even T.card)
  · rw [if_pos h]
    have hsub : T₀ ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp h).1
    rw [if_pos hsub]
  · rw [if_neg h]
    have hsub : ¬ T₀ ⊆ S := by
      intro hs
      exact h (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs, hT₀⟩)
    rw [if_neg hsub]

private lemma probe_even_diff_sum {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) (hS : S.Nonempty) :
    (∑ T ∈ S.powerset.filter (fun T => Even T.card),
        (cutMoment (probeWtPos n) T - cutMoment (probeWtNeg n) T))
      = 2 * ((if probeU n ⊆ S then (1 : ℚ) else 0) - (if probeV n ⊆ S then (1 : ℚ) else 0)) := by
  have hUe : Even (probeU n).card := by rw [probeU_card]; exact probeK_even n
  have hVe : Even (probeV n).card := by rw [probeV_card]; exact probeK_even n
  have hterm : ∀ T ∈ S.powerset.filter (fun T => Even T.card),
      cutMoment (probeWtPos n) T - cutMoment (probeWtNeg n) T
        = 2 * ((if T = probeU n then (1 : ℚ) else 0) - (if T = probeV n then (1 : ℚ) else 0)) :=
    fun T _ => probe_moment_diff T
  rw [Finset.sum_congr rfl hterm]
  have hsplit : ∀ T ∈ S.powerset.filter (fun T => Even T.card),
      2 * ((if T = probeU n then (1 : ℚ) else 0) - (if T = probeV n then (1 : ℚ) else 0))
        = 2 * (if T = probeU n then (1 : ℚ) else 0)
          - 2 * (if T = probeV n then (1 : ℚ) else 0) := by
    intro T _
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    probe_even_filter_sum S 1 (probeU n) hUe, probe_even_filter_sum S 1 (probeV n) hVe]
  ring

/-- C3/C4 的核心公式：两构造分布的价格差
`C⁺(S) - C⁻(S) = - 2·([U ⊆ S] - [V ⊆ S]) / 2^{|S|-1}`。 -/
private lemma probe_price_diff {n : ℕ} (hn : 3 ≤ n) {S : Finset (Fin n)} (hS : S.Nonempty) :
    cutPrice (probeWtPos n) S - cutPrice (probeWtNeg n) S
      = -(2 * ((if probeU n ⊆ S then (1 : ℚ) else 0)
          - (if probeV n ⊆ S then (1 : ℚ) else 0))) / 2 ^ (S.card - 1) := by
  have h1 := even_moment_recurrence (probeWtPos_isCutWt hn) hS
  have h2 := even_moment_recurrence (probeWtNeg_isCutWt hn) hS
  have hdiff : (2 : ℚ) ^ (S.card - 1) * (cutPrice (probeWtNeg n) S - cutPrice (probeWtPos n) S)
      = ∑ T ∈ S.powerset.filter (fun T => Even T.card),
          (cutMoment (probeWtPos n) T - cutMoment (probeWtNeg n) T) := by
    have hstep : (2 : ℚ) ^ (S.card - 1) * (cutPrice (probeWtNeg n) S - cutPrice (probeWtPos n) S)
        = (2 : ℚ) ^ (S.card - 1) * (1 - cutPrice (probeWtPos n) S)
          - (2 : ℚ) ^ (S.card - 1) * (1 - cutPrice (probeWtNeg n) S) := by ring
    rw [hstep, h1, h2, Finset.sum_sub_distrib]
  rw [probe_even_diff_sum hn S hS] at hdiff
  have h2n : (2 : ℚ) ^ (S.card - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hmain : cutPrice (probeWtPos n) S - cutPrice (probeWtNeg n) S
      = -(2 * ((if probeU n ⊆ S then (1 : ℚ) else 0)
        - (if probeV n ⊆ S then (1 : ℚ) else 0))) / 2 ^ (S.card - 1) := by
    rw [eq_div_iff h2n]
    linarith
  exact hmain

private lemma probe_subset_of_card {n : ℕ} (hn : 3 ≤ n) {S : Finset (Fin n)}
    (hk : S.card < probeK n) : ¬ probeU n ⊆ S := by
  intro hsub
  have hc := Finset.card_le_card hsub
  rw [probeU_card] at hc
  omega

private lemma probe_subset_of_card_v {n : ℕ} (hn : 3 ≤ n) {S : Finset (Fin n)}
    (hk : S.card < probeK n) : ¬ probeV n ⊆ S := by
  intro hsub
  have hc := Finset.card_le_card hsub
  rw [probeV_card] at hc
  omega

/-- C3 下界：对每个 `k < k_n`，存在两个不同切割分布在所有 `|S| ≤ k` 上价格相同。 -/
theorem probe_lower_bound {n : ℕ} (hn : 3 ≤ n) {k : ℕ} (hk : k < probeK n) :
    ∃ w₁ w₂ : CutWt n, IsCutWt w₁ ∧ IsCutWt w₂ ∧ w₁ ≠ w₂ ∧
      (∀ S : Finset (Fin n), S.Nonempty → S.card ≤ k → cutPrice w₁ S = cutPrice w₂ S) := by
  refine ⟨probeWtPos n, probeWtNeg n, probeWtPos_isCutWt hn, probeWtNeg_isCutWt hn, ?_, ?_⟩
  · intro heq
    have hne : (probeU n).Nonempty := probeU_nonempty hn
    have hdiff := probe_price_diff hn (S := probeU n) hne
    rw [heq] at hdiff
    rw [sub_self] at hdiff
    have hcard : (probeU n).card = probeK n := probeU_card n
    rw [hcard] at hdiff
    have hsubV : ¬ probeV n ⊆ probeU n := by
      intro hsub
      have hc := Finset.card_le_card hsub
      rw [probeV_card, probeU_card] at hc
      have heq2 : probeV n = probeU n :=
        Finset.eq_of_subset_of_card_le hsub (by rw [probeU_card, probeV_card])
      exact probeU_ne_probeV hn heq2.symm
    rw [if_pos (Finset.Subset.refl (probeU n)), if_neg hsubV] at hdiff
    have hk2 : 2 ≤ probeK n := probeK_ge_two hn
    have hpos : (0 : ℚ) < 2 ^ (probeK n - 1) := by positivity
    rw [show (2 : ℚ) * ((1 : ℚ) - 0) = 2 by norm_num] at hdiff
    have hneg : -(2 : ℚ) / 2 ^ (probeK n - 1) < 0 := div_neg_of_neg_of_pos (by norm_num) hpos
    linarith
  · intro S hS hkS
    have hlt : S.card < probeK n := lt_of_le_of_lt hkS hk
    rw [← sub_eq_zero]
    rw [probe_price_diff hn hS, if_neg (probe_subset_of_card hn hlt),
      if_neg (probe_subset_of_card_v hn hlt)]
    norm_num

private lemma probe_card_ge_two {n : ℕ} (hn : 3 ≤ n) : 2 ≤ probeK n := probeK_ge_two hn

/-- C4：显式不可分对之间的最大价格间隙恰为 `2^{2-k_n}`（在 `S = U` 处取到）。 -/
theorem probe_price_gap {n : ℕ} (hn : 3 ≤ n) :
    cutPrice (probeWtPos n) (probeU n) - cutPrice (probeWtNeg n) (probeU n)
      = -(1 / (2 : ℚ) ^ (probeK n - 2)) := by
  have hne : (probeU n).Nonempty := probeU_nonempty hn
  have hcard : (probeU n).card = probeK n := probeU_card n
  have hsubV : ¬ probeV n ⊆ probeU n := by
    intro hsub
    have heq2 : probeV n = probeU n :=
      Finset.eq_of_subset_of_card_le hsub (by rw [probeU_card, probeV_card])
    exact probeU_ne_probeV hn heq2.symm
  rw [probe_price_diff hn hne, hcard, if_pos (Finset.Subset.refl (probeU n)), if_neg hsubV]
  have hstep : (2 : ℚ) * ((1 : ℚ) - 0) = 2 := by norm_num
  rw [hstep]
  have hk2 : 2 ≤ probeK n := probe_card_ge_two hn
  have hpow : (2 : ℚ) ^ (probeK n - 1) = 2 * (2 : ℚ) ^ (probeK n - 2) := by
    conv_lhs => rw [show probeK n - 1 = (probeK n - 2) + 1 from by omega, pow_succ]
    ring
  rw [hpow]
  have h2 : (2 : ℚ) ^ (probeK n - 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
  try ring

/-- C4：两个显式分布的支撑不交，故总变差为 1。 -/
theorem probe_tv_eq_one {n : ℕ} (hn : 3 ≤ n) :
    cutTV (probeWtPos n) (probeWtNeg n) = 1 := by
  have hdisj : ∀ x : Side n, probeWtPos n x * probeWtNeg n x = 0 := by
    intro x
    rcases chi_val (probeU n) x with hu | hu
    · have hz : probeWtNeg n x = 0 := by
        simp only [probeWtNeg, hu]
        simp
      rw [hz, mul_zero]
    · have hz : probeWtPos n x = 0 := by
        simp only [probeWtPos, hu]
        simp
      rw [hz, zero_mul]
  have habs : ∀ x : Side n,
      |probeWtPos n x - probeWtNeg n x| = probeWtPos n x + probeWtNeg n x := by
    intro x
    have h := hdisj x
    have hnon : (0 : ℚ) ≤ probeWtPos n x := (probeWtPos_isCutWt hn).1 x
    have hnon' : (0 : ℚ) ≤ probeWtNeg n x := (probeWtNeg_isCutWt hn).1 x
    rcases mul_eq_zero.mp h with h1 | h1
    · rw [h1, zero_sub, abs_neg, abs_of_nonneg hnon']
      ring
    · rw [h1, sub_zero, abs_of_nonneg hnon]
      ring
  rw [cutTV]
  have hsum : (∑ x : Side n, |probeWtPos n x - probeWtNeg n x|) = 2 := by
    rw [Finset.sum_congr rfl (fun x _ => habs x), Finset.sum_add_distrib, probe_total_pos hn,
      probe_total_neg hn]
    norm_num
  rw [hsum]
  norm_num

/-! ### C3 上界：读到 `k_n` 阶（含归一化）足以恢复切割分布 -/

private lemma probeK_of_odd {n : ℕ} (hn : Odd n) : probeK n = n - 1 := by
  obtain ⟨m, rfl⟩ := hn
  simp [probeK]

private lemma probeK_of_even {n : ℕ} (hn : Even n) (hn0 : 0 < n) : probeK n = n - 2 := by
  obtain ⟨m, rfl⟩ := hn
  simp [probeK]
  omega

/-- C3 上界的第一步（截断版）：价格在 `|S| ≤ K` 上相同 ⇒ 偶阶矩在 `|T| ≤ K` 上相同。 -/
theorem moments_of_prices_bounded {n K : ℕ} {w₁ w₂ : CutWt n} (h₁ : IsCutWt w₁)
    (h₂ : IsCutWt w₂)
    (hprice : ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ K → cutPrice w₁ S = cutPrice w₂ S) :
    ∀ T : Finset (Fin n), Even T.card → T.card ≤ K → cutMoment w₁ T = cutMoment w₂ T := by
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro hT hTK
    rcases T.eq_empty_or_nonempty with hT0 | hTne
    · subst hT0
      rw [cutMoment_unfold, cutMoment_unfold]
      simp only [chi, Finset.prod_empty, Int.cast_one, mul_one]
      rw [h₁.2.2.1, h₂.2.2.1]
    · have hrec₁ := even_moment_recurrence h₁ hTne
      have hrec₂ := even_moment_recurrence h₂ hTne
      rw [hprice T hTne hTK] at hrec₁
      have hsum :
          (∑ U ∈ T.powerset.filter (fun U => Even U.card), cutMoment w₁ U)
            = ∑ U ∈ T.powerset.filter (fun U => Even U.card), cutMoment w₂ U :=
        hrec₁.symm.trans hrec₂
      have hmem : T ∈ T.powerset.filter (fun U => Even U.card) := by
        refine Finset.mem_filter.mpr ⟨?_, hT⟩
        exact Finset.mem_powerset.mpr (Finset.Subset.refl T)
      have hsplit₁ : (∑ U ∈ T.powerset.filter (fun U => Even U.card), cutMoment w₁ U)
          = cutMoment w₁ T
            + ∑ U ∈ (T.powerset.filter (fun U => Even U.card)).erase T, cutMoment w₁ U := by
        rw [← Finset.sum_erase_add _ _ hmem, add_comm]
      have hsplit₂ : (∑ U ∈ T.powerset.filter (fun U => Even U.card), cutMoment w₂ U)
          = cutMoment w₂ T
            + ∑ U ∈ (T.powerset.filter (fun U => Even U.card)).erase T, cutMoment w₂ U := by
        rw [← Finset.sum_erase_add _ _ hmem, add_comm]
      have hE : (∑ U ∈ (T.powerset.filter (fun U => Even U.card)).erase T, cutMoment w₁ U)
          = ∑ U ∈ (T.powerset.filter (fun U => Even U.card)).erase T, cutMoment w₂ U := by
        refine Finset.sum_congr rfl (fun U hU => ?_)
        rw [Finset.mem_erase] at hU
        obtain ⟨hUT, hUf⟩ := hU
        have hsub : U ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hUf).1
        have hssub : U ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hUT⟩
        have hUeven : Even U.card := (Finset.mem_filter.mp hUf).2
        exact ih U hssub hUeven (by have := Finset.card_lt_card hssub; omega)
      calc cutMoment w₁ T
          = (∑ U ∈ T.powerset.filter (fun U => Even U.card), cutMoment w₁ U)
            - ∑ U ∈ (T.powerset.filter (fun U => Even U.card)).erase T, cutMoment w₁ U := by
            rw [hsplit₁]
            ring
        _ = (∑ U ∈ T.powerset.filter (fun U => Even U.card), cutMoment w₂ U)
            - ∑ U ∈ (T.powerset.filter (fun U => Even U.card)).erase T, cutMoment w₂ U := by
            rw [hsum, hE]
        _ = cutMoment w₂ T := by
            rw [hsplit₂]
            ring

/-- C3 上界（奇数 `n`）：`k_n = n-1`，全部偶阶矩被覆盖。 -/
theorem probe_upper_odd {n : ℕ} (hn : Odd n) {w₁ w₂ : CutWt n} (h₁ : IsCutWt w₁)
    (h₂ : IsCutWt w₂)
    (hprice : ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ probeK n → cutPrice w₁ S = cutPrice w₂ S) :
    w₁ = w₂ := by
  refine cut_reconstruction h₁ h₂ (fun T hT => ?_)
  have hKn : probeK n = n - 1 := probeK_of_odd hn
  have hcard : T.card ≤ probeK n := by
    have hle : T.card ≤ n := by simpa using Finset.card_le_univ T
    obtain ⟨m, hm⟩ := hn
    obtain ⟨c, hc⟩ := hT
    rw [hKn]
    omega
  exact moments_of_prices_bounded h₁ h₂ hprice T hT hcard

/-- C3 上界（偶数 `n`）：`k_n = n-2`，唯一缺的全集矩由 `moment_sum_zero` 反解。 -/
theorem probe_upper_even {n : ℕ} (hn : Even n) (hn0 : 0 < n) {w₁ w₂ : CutWt n}
    (h₁ : IsCutWt w₁) (h₂ : IsCutWt w₂)
    (hprice : ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ probeK n → cutPrice w₁ S = cutPrice w₂ S) :
    w₁ = w₂ := by
  have hKn : probeK n = n - 2 := probeK_of_even hn hn0
  have hnEven : Even n := hn
  have hbounded := moments_of_prices_bounded h₁ h₂ hprice
  refine cut_reconstruction h₁ h₂ (fun T hT => ?_)
  by_cases hcase : T.card ≤ probeK n
  · exact hbounded T hT hcase
  · have hle : T.card ≤ n := by simpa using Finset.card_le_univ T
    obtain ⟨m, hm⟩ := hnEven
    obtain ⟨c, hc⟩ := hT
    have hTn : T.card = n := by
      rw [hKn] at hcase
      omega
    have hTuniv : T = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ T)
        (by rw [hTn, Finset.card_univ, Fintype.card_fin])
    rw [hTuniv]
    have huniv_mem : (Finset.univ : Finset (Fin n))
        ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun T => Even T.card) := by
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · exact Finset.mem_powerset.mpr (Finset.Subset.refl _)
      · rw [Finset.card_univ, Fintype.card_fin]
        exact hn
    have htot1 := moment_sum_zero h₁ hn0
    have htot2 := moment_sum_zero h₂ hn0
    have hs1 := Finset.sum_erase_add
      ((Finset.univ : Finset (Fin n)).powerset.filter (fun T => Even T.card))
      (fun T => cutMoment w₁ T) huniv_mem
    have hs2 := Finset.sum_erase_add
      ((Finset.univ : Finset (Fin n)).powerset.filter (fun T => Even T.card))
      (fun T => cutMoment w₂ T) huniv_mem
    have hErase :
        (∑ T ∈ ((Finset.univ : Finset (Fin n)).powerset.filter (fun T => Even T.card)).erase
            (Finset.univ : Finset (Fin n)), cutMoment w₁ T)
          = ∑ T ∈ ((Finset.univ : Finset (Fin n)).powerset.filter (fun T => Even T.card)).erase
              (Finset.univ : Finset (Fin n)), cutMoment w₂ T := by
      refine Finset.sum_congr rfl (fun T hTmem => ?_)
      rw [Finset.mem_erase] at hTmem
      obtain ⟨hTne, hTf⟩ := hTmem
      have hTeven : Even T.card := (Finset.mem_filter.mp hTf).2
      have hTsub : T ⊆ Finset.univ := Finset.mem_powerset.mp (Finset.mem_filter.mp hTf).1
      have hle' : T.card ≤ n := by simpa using Finset.card_le_univ T
      have hne : T.card ≠ n := by
        intro hc
        have hTu : T = Finset.univ :=
          Finset.eq_of_subset_of_card_le hTsub
            (by rw [hc, Finset.card_univ, Fintype.card_fin])
        exact hTne hTu
      have hcard : T.card ≤ probeK n := by
        rw [hKn]
        obtain ⟨c, hc⟩ := hTeven
        omega
      exact hbounded T hTeven hcard
    linarith

/-- **C3 主定理（上界方向）**：`n ≥ 1` 时，价格在全部 `1 ≤ |S| ≤ k_n` 上相同 ⇒ 分布相同
（配合 `probe_lower_bound` 即得 `k_n = 2⌊(n-1)/2⌋` 的最小性）。 -/
theorem probe_upper {n : ℕ} (hn0 : 0 < n) {w₁ w₂ : CutWt n} (h₁ : IsCutWt w₁) (h₂ : IsCutWt w₂)
    (hprice : ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ probeK n → cutPrice w₁ S = cutPrice w₂ S) :
    w₁ = w₂ := by
  rcases Nat.even_or_odd n with he | ho
  · exact probe_upper_even he hn0 h₁ h₂ hprice
  · exact probe_upper_odd ho h₁ h₂ hprice

/-! ### C4 完整上界：`sup_S |C⁺(S) − C⁻(S)| = 2^{2−k_n}` -/

private lemma probe_pow_gap_eq {n : ℕ} (hn : 3 ≤ n) :
    (1 : ℚ) / 2 ^ (probeK n - 2) = 2 / 2 ^ (probeK n - 1) := by
  have hk2 : 2 ≤ probeK n := probeK_ge_two hn
  have hpow : (2 : ℚ) ^ (probeK n - 1) = 2 * 2 ^ (probeK n - 2) := by
    conv_lhs => rw [show probeK n - 1 = (probeK n - 2) + 1 from by omega, pow_succ]
    ring
  rw [hpow]
  have h2 : (2 : ℚ) ^ (probeK n - 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

/-- C4 主定理：任一非空 `S` 的价格差绝对值不超过 `2^{2−k_n}`，且 `S = probeU n` 取等；
即 `sup_S |C⁺(S)−C⁻(S)| = 2^{2−k_n} = 1/2^{k_n−2}`。 -/
theorem probe_price_gap_sup {n : ℕ} (hn : 3 ≤ n) :
    (∀ S : Finset (Fin n), S.Nonempty →
        |cutPrice (probeWtPos n) S - cutPrice (probeWtNeg n) S|
          ≤ 1 / (2 : ℚ) ^ (probeK n - 2)) ∧
      |cutPrice (probeWtPos n) (probeU n) - cutPrice (probeWtNeg n) (probeU n)|
        = 1 / (2 : ℚ) ^ (probeK n - 2) := by
  have hk2 : 2 ≤ probeK n := probeK_ge_two hn
  have hgap_eq := probe_pow_gap_eq hn
  constructor
  · intro S hS
    rw [probe_price_diff hn hS]
    by_cases hu : probeU n ⊆ S
    · by_cases hv : probeV n ⊆ S
      · rw [if_pos hu, if_pos hv]
        simp
      · rw [if_pos hu, if_neg hv, abs_div, abs_neg]
        have hnum : |(2 : ℚ) * (1 - 0)| = 2 := by norm_num
        rw [hnum, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ (S.card - 1)), hgap_eq]
        have hk_le : probeK n ≤ S.card := by
          have hc := Finset.card_le_card hu
          rwa [probeU_card] at hc
        have hpow : (2 : ℚ) ^ (probeK n - 1) ≤ 2 ^ (S.card - 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h1 : (0 : ℚ) < 2 ^ (S.card - 1) := by positivity
        have h2 : (0 : ℚ) < 2 ^ (probeK n - 1) := by positivity
        rw [div_le_div_iff₀ h1 h2]
        linarith [hpow]
    · by_cases hv : probeV n ⊆ S
      · rw [if_neg hu, if_pos hv, abs_div, abs_neg]
        have hnum : |(2 : ℚ) * (0 - 1)| = 2 := by norm_num
        rw [hnum, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ (S.card - 1)), hgap_eq]
        have hk_le : probeK n ≤ S.card := by
          have hc := Finset.card_le_card hv
          rwa [probeV_card] at hc
        have hpow : (2 : ℚ) ^ (probeK n - 1) ≤ 2 ^ (S.card - 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h1 : (0 : ℚ) < 2 ^ (S.card - 1) := by positivity
        have h2 : (0 : ℚ) < 2 ^ (probeK n - 1) := by positivity
        rw [div_le_div_iff₀ h1 h2]
        linarith [hpow]
      · rw [if_neg hu, if_neg hv]
        simp
  · have hne : (probeU n).Nonempty := probeU_nonempty hn
    have hgap := probe_price_gap hn
    rw [hgap, abs_neg, abs_div]
    have h1 : |(1 : ℚ)| = 1 := by norm_num
    rw [h1, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ (probeK n - 2))]

/-! ### C4 判定论表述（NEW，纯有限 ℚ） -/

/-- 两个切割权重之间的总变差距离 `tvDist w v = 1/2 · ∑_x |w x − v x|`。 -/
noncomputable def tvDist {n : ℕ} (w v : CutWt n) : ℚ := (1 / 2) * ∑ x : Side n, |w x - v x|

theorem tvDist_nonneg {n : ℕ} (w v : CutWt n) : 0 ≤ tvDist w v := by
  unfold tvDist
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun x _ => abs_nonneg (w x - v x)))

/-- `tvDist` 的对称性。 -/
theorem tvDist_comm {n : ℕ} (w v : CutWt n) : tvDist w v = tvDist v w := by
  unfold tvDist
  congr 1
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [abs_sub_comm]

/-- `tvDist` 的三角不等式。 -/
theorem tvDist_triangle {n : ℕ} (w v u : CutWt n) :
    tvDist w u ≤ tvDist w v + tvDist v u := by
  unfold tvDist
  have h : ∀ x : Side n, |w x - u x| ≤ |w x - v x| + |v x - u x| := by
    intro x
    have hdecomp : w x - u x = (w x - v x) + (v x - u x) := by ring
    have hdecomp' : u x - w x = -((w x - v x) + (v x - u x)) := by ring
    rw [abs_sub_le_iff]
    constructor
    · rw [hdecomp]
      linarith [le_abs_self (w x - v x), le_abs_self (v x - u x)]
    · rw [hdecomp']
      linarith [neg_le_abs (w x - v x), neg_le_abs (v x - u x)]
  have hsum : (∑ x : Side n, |w x - u x|)
      ≤ ∑ x : Side n, (|w x - v x| + |v x - u x|) := Finset.sum_le_sum (fun x _ => h x)
  rw [Finset.sum_add_distrib] at hsum
  linarith

/-- 概率向量之间 `tvDist ≤ 1`（`w,v` 非负且总质量 1）。 -/
theorem tvDist_le_one {n : ℕ} {w v : CutWt n} (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (hv0 : ∀ x, 0 ≤ v x) (hv1 : ∑ x, v x = 1) : tvDist w v ≤ 1 := by
  unfold tvDist
  have h : ∀ x : Side n, |w x - v x| ≤ w x + v x := by
    intro x
    rw [abs_sub_le_iff]
    constructor <;> linarith [hw0 x, hv0 x]
  have hsum : (∑ x : Side n, |w x - v x|) ≤ ∑ x : Side n, (w x + v x) :=
    Finset.sum_le_sum (fun x _ => h x)
  rw [Finset.sum_add_distrib, hw1, hv1] at hsum
  linarith

/-- 构造对的总变差为 1（`cutTV` 与 `tvDist` 定义相同）。 -/
theorem tvDist_probe_eq_one {n : ℕ} (hn : 3 ≤ n) :
    tvDist (probeWtPos n) (probeWtNeg n) = 1 := by
  simpa [tvDist, cutTV] using probe_tv_eq_one hn

/-- **C4 价格盒重叠**：存在价格向量 `p`，同时落在两个世界各自的 `δ/2` 容差盒内，
`δ = 2^{2−k_n} = 1/2^{k_n−2}`（取两世界价格的中点即可）。 -/
theorem c4_price_box_overlap {n : ℕ} (hn : 3 ≤ n) :
    ∃ p : Finset (Fin n) → ℚ,
      (∀ S : Finset (Fin n),
          |p S - cutPrice (probeWtPos n) S| ≤ (1 / (2 : ℚ) ^ (probeK n - 2)) / 2) ∧
        ∀ S : Finset (Fin n),
          |p S - cutPrice (probeWtNeg n) S| ≤ (1 / (2 : ℚ) ^ (probeK n - 2)) / 2 := by
  refine ⟨fun S => (cutPrice (probeWtPos n) S + cutPrice (probeWtNeg n) S) / 2, ?_, ?_⟩
  · intro S
    have hdiff : |cutPrice (probeWtPos n) S - cutPrice (probeWtNeg n) S|
        ≤ 1 / (2 : ℚ) ^ (probeK n - 2) := by
      rcases S.eq_empty_or_nonempty with rfl | hS
      · rw [cutPrice_unfold, cutPrice_unfold]
        simp
      · exact (probe_price_gap_sup hn).1 S hS
    calc |(cutPrice (probeWtPos n) S + cutPrice (probeWtNeg n) S) / 2
          - cutPrice (probeWtPos n) S|
        = |cutPrice (probeWtNeg n) S - cutPrice (probeWtPos n) S| / 2 := by
          rw [show (cutPrice (probeWtPos n) S + cutPrice (probeWtNeg n) S) / 2
              - cutPrice (probeWtPos n) S
              = (cutPrice (probeWtNeg n) S - cutPrice (probeWtPos n) S) / 2 by ring]
          rw [abs_div]
          norm_num
      _ = |cutPrice (probeWtPos n) S - cutPrice (probeWtNeg n) S| / 2 := by rw [abs_sub_comm]
      _ ≤ (1 / (2 : ℚ) ^ (probeK n - 2)) / 2 := by linarith
  · intro S
    have hdiff : |cutPrice (probeWtPos n) S - cutPrice (probeWtNeg n) S|
        ≤ 1 / (2 : ℚ) ^ (probeK n - 2) := by
      rcases S.eq_empty_or_nonempty with rfl | hS
      · rw [cutPrice_unfold, cutPrice_unfold]
        simp
      · exact (probe_price_gap_sup hn).1 S hS
    calc |(cutPrice (probeWtPos n) S + cutPrice (probeWtNeg n) S) / 2
          - cutPrice (probeWtNeg n) S|
        = |cutPrice (probeWtPos n) S - cutPrice (probeWtNeg n) S| / 2 := by
          rw [show (cutPrice (probeWtPos n) S + cutPrice (probeWtNeg n) S) / 2
              - cutPrice (probeWtNeg n) S
              = (cutPrice (probeWtPos n) S - cutPrice (probeWtNeg n) S) / 2 by ring]
          rw [abs_div]
          norm_num
      _ ≤ (1 / (2 : ℚ) ^ (probeK n - 2)) / 2 := by linarith

/-- 距离世界的误差和至少是两世界间距离：`tvDist w v ≤ e_w + e_v`（只用三角不等式）。 -/
theorem c4_two_world_error_bound {n : ℕ} {ρ w v : CutWt n} {e_w e_v : ℚ}
    (hew : tvDist ρ w ≤ e_w) (hev : tvDist ρ v ≤ e_v) : tvDist w v ≤ e_w + e_v := by
  have h1 : tvDist w v ≤ tvDist w ρ + tvDist ρ v := tvDist_triangle w ρ v
  rw [tvDist_comm w ρ] at h1
  linarith

/-- **C4 判定论下界**：对 C4 的两个世界，任一输出分布 `ρ` 都不能同时逼近两边；
若 `tvDist ρ w ≤ e_w`、`tvDist ρ v ≤ e_v`，则 `e_w + e_v ≥ 1`，从而 `max e_w e_v ≥ 1/2`。 -/
theorem c4_estimator_tv_error {n : ℕ} (hn : 3 ≤ n) {ρ : CutWt n}
    (_hρ0 : ∀ x, 0 ≤ ρ x) (_hρ1 : ∑ x, ρ x = 1) {e_w e_v : ℚ}
    (hew : tvDist ρ (probeWtPos n) ≤ e_w) (hev : tvDist ρ (probeWtNeg n) ≤ e_v) :
    e_w + e_v ≥ 1 ∧ max e_w e_v ≥ 1 / 2 := by
  have htv : tvDist (probeWtPos n) (probeWtNeg n) = 1 := tvDist_probe_eq_one hn
  have hb := c4_two_world_error_bound (ρ := ρ) hew hev
  rw [htv] at hb
  constructor
  · linarith
  · have h1 : e_w ≤ max e_w e_v := le_max_left e_w e_v
    have h2 : e_v ≤ max e_w e_v := le_max_right e_w e_v
    linarith

/-- **C4+（下界方向）**：显式对的 `TV / 最大价格差` 恰为 `2^{k_n−2}`，
故 `sup_{w≠v} TV(w,v)/‖C_w−C_v‖_∞ ≥ 2^{k_n−2}`。 -/
theorem c4_plus_worst_ratio_lower {n : ℕ} (hn : 3 ≤ n) :
    tvDist (probeWtPos n) (probeWtNeg n) / (1 / (2 : ℚ) ^ (probeK n - 2))
      = 2 ^ (probeK n - 2) := by
  have htv : tvDist (probeWtPos n) (probeWtNeg n) = 1 := tvDist_probe_eq_one hn
  rw [htv]
  have h2 : (2 : ℚ) ^ (probeK n - 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

/-! ### C4+：逆稳定性上界（NEW，显式常数） -/

/-- 差分的偶阶矩递推：`2^{|S|-1}(C_v(S) - C_w(S)) = Σ_{T⊆S, |T| 偶} (m_w(T) - m_v(T))`。 -/
theorem price_gap_moment_recurrence {n : ℕ} {w v : CutWt n} (hw : IsCutWt w) (hv : IsCutWt v)
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    (2 : ℚ) ^ (S.card - 1) * (cutPrice v S - cutPrice w S)
      = ∑ T ∈ S.powerset.filter (fun T => Even T.card),
          (cutMoment w T - cutMoment v T) := by
  have h1 := even_moment_recurrence hw hS
  have h2 := even_moment_recurrence hv hS
  have hdiff : (2 : ℚ) ^ (S.card - 1) * (1 - cutPrice w S)
        - (2 : ℚ) ^ (S.card - 1) * (1 - cutPrice v S)
      = ∑ T ∈ S.powerset.filter (fun T => Even T.card),
          (cutMoment w T - cutMoment v T) := by
    rw [h1, h2, Finset.sum_sub_distrib]
  calc (2 : ℚ) ^ (S.card - 1) * (cutPrice v S - cutPrice w S)
      = (2 : ℚ) ^ (S.card - 1) * (1 - cutPrice w S)
          - (2 : ℚ) ^ (S.card - 1) * (1 - cutPrice v S) := by ring
    _ = _ := hdiff

/-- TV 的 Walsh 上界：`tvDist w v ≤ 1/2 · Σ_{T 偶} |Δm_T|`。 -/
theorem tvDist_le_half_moment_l1 {n : ℕ} {w v : CutWt n} (hw : IsCutWt w) (hv : IsCutWt v) :
    tvDist w v ≤ (1 / 2) * ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset.filter
      (fun T => Even T.card), |cutMoment w T - cutMoment v T| := by
  classical
  have hpoint : ∀ x : Side n,
      w x - v x = (∑ T ∈ (Finset.univ : Finset (Fin n)).powerset.filter
        (fun T => Even T.card),
          (cutMoment w T - cutMoment v T) * (chi T x : ℚ)) / (2 : ℚ) ^ n := by
    intro x
    rw [walsh_inversion hw x, walsh_inversion hv x, ← sub_div]
    congr 1
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun T _ => by ring)
  have habs : ∀ x : Side n, |w x - v x| ≤
      (∑ T ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun T => Even T.card),
        |cutMoment w T - cutMoment v T|) / (2 : ℚ) ^ n := by
    intro x
    have hχ : ∀ T ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun T => Even T.card),
        |(chi T x : ℚ)| = 1 := by
      intro T _
      rcases chi_val T x with h | h <;> rw [h] <;> norm_num
    have htri : |∑ T ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun T => Even T.card),
        (cutMoment w T - cutMoment v T) * (chi T x : ℚ)|
        ≤ ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun T => Even T.card),
            |cutMoment w T - cutMoment v T| := by
      calc |∑ T ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun T => Even T.card),
            (cutMoment w T - cutMoment v T) * (chi T x : ℚ)|
          ≤ ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun T => Even T.card),
              |(cutMoment w T - cutMoment v T) * (chi T x : ℚ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun T => Even T.card),
              |cutMoment w T - cutMoment v T| := by
            refine Finset.sum_congr rfl (fun T hT => ?_)
            rw [abs_mul, hχ T hT, mul_one]
    calc |w x - v x| = |∑ T ∈ (Finset.univ : Finset (Fin n)).powerset.filter
          (fun T => Even T.card), (cutMoment w T - cutMoment v T) * (chi T x : ℚ)|
          / (2 : ℚ) ^ n := by
          rw [hpoint x, abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ n)]
      _ ≤ _ := div_le_div_of_nonneg_right htri (by positivity)
  have hconst : ∀ c : ℚ, (∑ _x : Side n, c) = (2 : ℚ) ^ n * c := by
    intro c
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
    push_cast
    ring
  have hle : (∑ x : Side n, |w x - v x|)
      ≤ ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun T => Even T.card),
          |cutMoment w T - cutMoment v T| := by
    calc (∑ x : Side n, |w x - v x|)
        ≤ ∑ _x : Side n, ((∑ T ∈ (Finset.univ : Finset (Fin n)).powerset.filter
            (fun T => Even T.card),
              |cutMoment w T - cutMoment v T|) / (2 : ℚ) ^ n) :=
          Finset.sum_le_sum (fun x _ => habs x)
      _ = (2 : ℚ) ^ n * ((∑ T ∈ (Finset.univ : Finset (Fin n)).powerset.filter
            (fun T => Even T.card),
              |cutMoment w T - cutMoment v T|) / (2 : ℚ) ^ n) := hconst _
      _ = ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun T => Even T.card),
            |cutMoment w T - cutMoment v T| := by
          have h2 : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
          field_simp
  calc (1 / 2) * ∑ x : Side n, |w x - v x|
      ≤ (1 / 2) * ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset.filter
          (fun T => Even T.card), |cutMoment w T - cutMoment v T| :=
        mul_le_mul_of_nonneg_left hle (by norm_num)

/-- 差分偶阶矩的显式界：`|Δm_T| ≤ 2^{|T|²+|T|} · sup_S |ΔC(S)|`。 -/
theorem moment_gap_bound {n : ℕ} {w v : CutWt n} (hw : IsCutWt w) (hv : IsCutWt v)
    {δ : ℚ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ S : Finset (Fin n), S.Nonempty → |cutPrice w S - cutPrice v S| ≤ δ) :
    ∀ T : Finset (Fin n), Even T.card →
      |cutMoment w T - cutMoment v T| ≤ (2 : ℚ) ^ (T.card * T.card + T.card) * δ := by
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro hT
    rcases T.eq_empty_or_nonempty with hT0 | hTne
    · subst hT0
      rw [cutMoment_unfold, cutMoment_unfold]
      have hchi : ∀ x : Side n, (chi (∅ : Finset (Fin n)) x : ℚ) = 1 := by
        intro x
        simp [chi]
      simp only [hchi, mul_one]
      rw [hw.2.2.1, hv.2.2.1, sub_self, abs_zero]
      simp only [Finset.card_empty, Nat.zero_mul, Nat.zero_add]
      norm_num
      exact hδ0
    · have hk2 : 2 ≤ T.card := by
        rcases hT with ⟨c, hc⟩
        have hpos : 0 < T.card := Finset.card_pos.mpr hTne
        omega
      -- 拆出 Δm_T
      have hmem : T ∈ T.powerset.filter (fun U => Even U.card) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl T), hT⟩
      have hsplit := Finset.sum_erase_add (T.powerset.filter (fun U => Even U.card))
        (fun U => cutMoment w U - cutMoment v U) hmem
      have hrec := price_gap_moment_recurrence hw hv hTne
      have hΔ : cutMoment w T - cutMoment v T
          = (2 : ℚ) ^ (T.card - 1) * (cutPrice v T - cutPrice w T)
            - ∑ U ∈ (T.powerset.filter (fun U => Even U.card)).erase T,
                (cutMoment w U - cutMoment v U) := by
        linarith [hrec, hsplit]
      rw [hΔ]
      -- |x - y| ≤ |x| + |y|
      have htri : |(2 : ℚ) ^ (T.card - 1) * (cutPrice v T - cutPrice w T)
            - ∑ U ∈ (T.powerset.filter (fun U => Even U.card)).erase T,
                (cutMoment w U - cutMoment v U)|
          ≤ (2 : ℚ) ^ (T.card - 1) * |cutPrice v T - cutPrice w T|
            + ∑ U ∈ (T.powerset.filter (fun U => Even U.card)).erase T,
                |cutMoment w U - cutMoment v U| := by
        have htri0 : |(2 : ℚ) ^ (T.card - 1) * (cutPrice v T - cutPrice w T)
              - ∑ U ∈ (T.powerset.filter (fun U => Even U.card)).erase T,
                  (cutMoment w U - cutMoment v U)|
            ≤ |(2 : ℚ) ^ (T.card - 1) * (cutPrice v T - cutPrice w T)|
              + |∑ U ∈ (T.powerset.filter (fun U => Even U.card)).erase T,
                  (cutMoment w U - cutMoment v U)| := by
          calc |(2 : ℚ) ^ (T.card - 1) * (cutPrice v T - cutPrice w T)
                - ∑ U ∈ (T.powerset.filter (fun U => Even U.card)).erase T,
                    (cutMoment w U - cutMoment v U)|
              = |(2 : ℚ) ^ (T.card - 1) * (cutPrice v T - cutPrice w T)
                  + -∑ U ∈ (T.powerset.filter (fun U => Even U.card)).erase T,
                      (cutMoment w U - cutMoment v U)| := by ring_nf
            _ ≤ |(2 : ℚ) ^ (T.card - 1) * (cutPrice v T - cutPrice w T)|
                  + |-∑ U ∈ (T.powerset.filter (fun U => Even U.card)).erase T,
                      (cutMoment w U - cutMoment v U)| := abs_add_le _ _
            _ = |(2 : ℚ) ^ (T.card - 1) * (cutPrice v T - cutPrice w T)|
                  + |∑ U ∈ (T.powerset.filter (fun U => Even U.card)).erase T,
                      (cutMoment w U - cutMoment v U)| := by rw [abs_neg]
        have habs1 : |(2 : ℚ) ^ (T.card - 1) * (cutPrice v T - cutPrice w T)|
            = (2 : ℚ) ^ (T.card - 1) * |cutPrice v T - cutPrice w T| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ (T.card - 1))]
        have habs2 : |∑ U ∈ (T.powerset.filter (fun U => Even U.card)).erase T,
              (cutMoment w U - cutMoment v U)|
            ≤ ∑ U ∈ (T.powerset.filter (fun U => Even U.card)).erase T,
                |cutMoment w U - cutMoment v U| := Finset.abs_sum_le_sum_abs _ _
        calc |(2 : ℚ) ^ (T.card - 1) * (cutPrice v T - cutPrice w T)
              - ∑ U ∈ (T.powerset.filter (fun U => Even U.card)).erase T,
                  (cutMoment w U - cutMoment v U)|
            ≤ |(2 : ℚ) ^ (T.card - 1) * (cutPrice v T - cutPrice w T)|
              + |∑ U ∈ (T.powerset.filter (fun U => Even U.card)).erase T,
                  (cutMoment w U - cutMoment v U)| := htri0
          _ = (2 : ℚ) ^ (T.card - 1) * |cutPrice v T - cutPrice w T|
              + |∑ U ∈ (T.powerset.filter (fun U => Even U.card)).erase T,
                  (cutMoment w U - cutMoment v U)| := by rw [habs1]
          _ ≤ (2 : ℚ) ^ (T.card - 1) * |cutPrice v T - cutPrice w T|
              + ∑ U ∈ (T.powerset.filter (fun U => Even U.card)).erase T,
                  |cutMoment w U - cutMoment v U| := by linarith [habs2]
      -- 逐项估计
      have hterm : ∀ U ∈ (T.powerset.filter (fun U => Even U.card)).erase T,
          |cutMoment w U - cutMoment v U|
            ≤ (2 : ℚ) ^ ((T.card - 1) * (T.card - 1) + (T.card - 1)) * δ := by
        intro U hU
        rw [Finset.mem_erase] at hU
        obtain ⟨hUT, hUf⟩ := hU
        have hUeven : Even U.card := (Finset.mem_filter.mp hUf).2
        have hUsub : U ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hUf).1
        have hssub : U ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hUsub, hUT⟩
        have hlt : U.card < T.card := Finset.card_lt_card hssub
        have hle : U.card ≤ T.card - 1 := by omega
        have hih := ih U hssub hUeven
        have hexp : U.card * U.card + U.card
            ≤ (T.card - 1) * (T.card - 1) + (T.card - 1) := by
          have hsq : U.card * U.card ≤ (T.card - 1) * (T.card - 1) :=
            Nat.mul_le_mul hle hle
          omega
        calc |cutMoment w U - cutMoment v U| ≤ (2 : ℚ) ^ (U.card * U.card + U.card) * δ := hih
          _ ≤ (2 : ℚ) ^ ((T.card - 1) * (T.card - 1) + (T.card - 1)) * δ := by
              have hpow : (2 : ℚ) ^ (U.card * U.card + U.card)
                  ≤ 2 ^ ((T.card - 1) * (T.card - 1) + (T.card - 1)) :=
                pow_le_pow_right₀ (by norm_num) hexp
              exact mul_le_mul_of_nonneg_right hpow hδ0
      have hsumle : (∑ U ∈ (T.powerset.filter (fun U => Even U.card)).erase T,
            |cutMoment w U - cutMoment v U|)
          ≤ (2 : ℚ) ^ T.card
              * ((2 : ℚ) ^ ((T.card - 1) * (T.card - 1) + (T.card - 1)) * δ) := by
        calc (∑ U ∈ (T.powerset.filter (fun U => Even U.card)).erase T,
              |cutMoment w U - cutMoment v U|)
            ≤ ∑ _U ∈ (T.powerset.filter (fun U => Even U.card)).erase T,
                ((2 : ℚ) ^ ((T.card - 1) * (T.card - 1) + (T.card - 1)) * δ) :=
              Finset.sum_le_sum hterm
          _ = (((T.powerset.filter (fun U => Even U.card)).erase T).card : ℚ)
                * ((2 : ℚ) ^ ((T.card - 1) * (T.card - 1) + (T.card - 1)) * δ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((2 : ℚ) ^ T.card)
                * ((2 : ℚ) ^ ((T.card - 1) * (T.card - 1) + (T.card - 1)) * δ) := by
              have hcard : (((T.powerset.filter (fun U => Even U.card)).erase T).card : ℚ)
                  ≤ (2 : ℚ) ^ T.card := by
                have h1 : ((T.powerset.filter (fun U => Even U.card)).erase T).card
                    ≤ T.powerset.card := by
                  refine le_trans (Finset.card_le_card
                    (Finset.erase_subset T (T.powerset.filter (fun U => Even U.card)))) ?_
                  exact Finset.card_filter_le _ _
                have h2 : T.powerset.card = 2 ^ T.card := by
                  rw [Finset.card_powerset]
                rw [h2] at h1
                exact_mod_cast h1
              exact mul_le_mul_of_nonneg_right hcard (by positivity)
      -- 合并
      have hbound : (2 : ℚ) ^ (T.card - 1) * |cutPrice v T - cutPrice w T|
            + ∑ U ∈ (T.powerset.filter (fun U => Even U.card)).erase T,
                |cutMoment w U - cutMoment v U|
          ≤ (2 : ℚ) ^ (T.card - 1) * δ
            + (2 : ℚ) ^ T.card
                * ((2 : ℚ) ^ ((T.card - 1) * (T.card - 1) + (T.card - 1)) * δ) := by
        refine add_le_add ?_ hsumle
        rw [abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (hδ T hTne) (by positivity)
      refine htri.trans (hbound.trans ?_)
      -- 2^{k-1} + 2^k · 2^{(k-1)²+(k-1)} ≤ 2^{k²+k}
      have hkey : (2 : ℚ) ^ (T.card - 1) * δ
            + (2 : ℚ) ^ T.card
                * ((2 : ℚ) ^ ((T.card - 1) * (T.card - 1) + (T.card - 1)) * δ)
          ≤ (2 : ℚ) ^ (T.card * T.card + T.card) * δ := by
        have hpow : (2 : ℚ) ^ T.card
              * ((2 : ℚ) ^ ((T.card - 1) * (T.card - 1) + (T.card - 1)) * δ)
            = (2 : ℚ) ^ (T.card + ((T.card - 1) * (T.card - 1) + (T.card - 1))) * δ := by
          rw [← mul_assoc, ← pow_add]
        rw [hpow]
        -- 提取 δ
        have hmain : (2 : ℚ) ^ (T.card - 1)
              + (2 : ℚ) ^ (T.card + ((T.card - 1) * (T.card - 1) + (T.card - 1)))
            ≤ (2 : ℚ) ^ (T.card * T.card + T.card) := by
          have hsmall : (2 : ℚ) ^ (T.card - 1)
              ≤ (2 : ℚ) ^ (T.card + ((T.card - 1) * (T.card - 1) + (T.card - 1))) := by
            refine pow_le_pow_right₀ (by norm_num) ?_
            have := Nat.sub_le T.card 1
            omega
          have hdouble : (2 : ℚ) ^ (T.card + ((T.card - 1) * (T.card - 1) + (T.card - 1)))
                + (2 : ℚ) ^ (T.card + ((T.card - 1) * (T.card - 1) + (T.card - 1)))
              = (2 : ℚ) ^ (T.card + ((T.card - 1) * (T.card - 1) + (T.card - 1)) + 1) := by
            rw [show (2 : ℚ) ^ (T.card + ((T.card - 1) * (T.card - 1) + (T.card - 1)))
                + 2 ^ (T.card + ((T.card - 1) * (T.card - 1) + (T.card - 1)))
                = 2 * 2 ^ (T.card + ((T.card - 1) * (T.card - 1) + (T.card - 1))) by ring,
              pow_succ]
            ring
          have hexp : T.card + ((T.card - 1) * (T.card - 1) + (T.card - 1)) + 1
              ≤ T.card * T.card + T.card := by
            obtain ⟨m, hm⟩ : ∃ m, T.card = m + 2 := ⟨T.card - 2, by omega⟩
            rw [hm]
            rw [show m + 2 - 1 = m + 1 from by omega]
            nlinarith
          calc (2 : ℚ) ^ (T.card - 1)
                + (2 : ℚ) ^ (T.card + ((T.card - 1) * (T.card - 1) + (T.card - 1)))
              ≤ (2 : ℚ) ^ (T.card + ((T.card - 1) * (T.card - 1) + (T.card - 1)))
                + (2 : ℚ) ^ (T.card + ((T.card - 1) * (T.card - 1) + (T.card - 1))) :=
                  add_le_add hsmall (le_refl _)
            _ = (2 : ℚ) ^ (T.card + ((T.card - 1) * (T.card - 1) + (T.card - 1)) + 1) := hdouble
            _ ≤ (2 : ℚ) ^ (T.card * T.card + T.card) :=
                  pow_le_pow_right₀ (by norm_num) hexp
        calc (2 : ℚ) ^ (T.card - 1) * δ
              + (2 : ℚ) ^ (T.card + ((T.card - 1) * (T.card - 1) + (T.card - 1))) * δ
            = ((2 : ℚ) ^ (T.card - 1)
                + (2 : ℚ) ^ (T.card + ((T.card - 1) * (T.card - 1) + (T.card - 1)))) * δ := by
                ring
          _ ≤ (2 : ℚ) ^ (T.card * T.card + T.card) * δ :=
                mul_le_mul_of_nonneg_right hmain hδ0
      exact hkey

/-- **C4+ 上界（NEW）**：若两个 `IsCutWt` 的所有非空价格差 ≤ `δ`（`δ ≥ 0`），则
`tvDist w v ≤ 2^{n²+2n-1} · δ`，即 `B_n = 2^{n²+2n-1}`（`n ≥ 1`；完全显式，但远非最优）。 -/
theorem tvDist_le_price_sup_bound {n : ℕ} {w v : CutWt n} (hw : IsCutWt w) (hv : IsCutWt v)
    {δ : ℚ} (hn : 0 < n) (hδ0 : 0 ≤ δ)
    (hδ : ∀ S : Finset (Fin n), S.Nonempty → |cutPrice w S - cutPrice v S| ≤ δ) :
    tvDist w v ≤ (2 : ℚ) ^ (n * n + 2 * n - 1) * δ := by
  have h1 := tvDist_le_half_moment_l1 hw hv
  have h2 : (∑ T ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun T => Even T.card),
        |cutMoment w T - cutMoment v T|)
      ≤ (2 : ℚ) ^ n * ((2 : ℚ) ^ (n * n + n) * δ) := by
    calc (∑ T ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun T => Even T.card),
          |cutMoment w T - cutMoment v T|)
        ≤ ∑ _T ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun T => Even T.card),
            ((2 : ℚ) ^ (n * n + n) * δ) := by
          refine Finset.sum_le_sum (fun T hT => ?_)
          have hTe : Even T.card := (Finset.mem_filter.mp hT).2
          have hTsub : T ⊆ Finset.univ := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
          have hcard : T.card ≤ n := by
            have := Finset.card_le_card hTsub
            simpa using this
          have hexp : T.card * T.card + T.card ≤ n * n + n := by
            have hsq : T.card * T.card ≤ n * n := Nat.mul_le_mul hcard hcard
            omega
          calc |cutMoment w T - cutMoment v T|
              ≤ (2 : ℚ) ^ (T.card * T.card + T.card) * δ :=
                moment_gap_bound hw hv hδ0 hδ T hTe
            _ ≤ (2 : ℚ) ^ (n * n + n) * δ := by
                have hpow : (2 : ℚ) ^ (T.card * T.card + T.card)
                    ≤ 2 ^ (n * n + n) := pow_le_pow_right₀ (by norm_num) hexp
                exact mul_le_mul_of_nonneg_right hpow hδ0
      _ = (((Finset.univ : Finset (Fin n)).powerset.filter
              (fun T => Even T.card)).card : ℚ) * ((2 : ℚ) ^ (n * n + n) * δ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 : ℚ) ^ n) * ((2 : ℚ) ^ (n * n + n) * δ) := by
          have hcard : ((((Finset.univ : Finset (Fin n)).powerset.filter
              (fun T => Even T.card)).card : ℕ) : ℚ) ≤ (2 : ℚ) ^ n := by
            have h1 : ((Finset.univ : Finset (Fin n)).powerset.filter
                (fun T => Even T.card)).card ≤ ((Finset.univ : Finset (Fin n)).powerset.card) :=
              Finset.card_filter_le _ _
            have h2 : ((Finset.univ : Finset (Fin n)).powerset.card) = 2 ^ n := by
              rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
            rw [h2] at h1
            exact_mod_cast h1
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
  calc tvDist w v ≤ (1 / 2) * (∑ T ∈ (Finset.univ : Finset (Fin n)).powerset.filter
        (fun T => Even T.card), |cutMoment w T - cutMoment v T|) := h1
    _ ≤ (1 / 2) * ((2 : ℚ) ^ n * ((2 : ℚ) ^ (n * n + n) * δ)) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = (2 : ℚ) ^ (n * n + 2 * n - 1) * δ := by
        have h1 : (2 : ℚ) ^ n * (2 ^ (n * n + n) * δ) = 2 ^ (n * n + 2 * n) * δ := by
          rw [← mul_assoc, ← pow_add,
            show n + (n * n + n) = n * n + 2 * n from by ring]
        have hsplit : (2 : ℚ) ^ (n * n + 2 * n) = 2 ^ (n * n + 2 * n - 1) * 2 := by
          conv_lhs => rw [show n * n + 2 * n = (n * n + 2 * n - 1) + 1 from by omega, pow_succ]
        rw [h1, hsplit]
        ring

end MathlibEnv.V6
