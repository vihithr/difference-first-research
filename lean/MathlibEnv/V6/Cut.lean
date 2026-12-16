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

/-! ### 五点 A / B 切割分布（C1） -/

/-- 前四点（从五个位置中去掉第 5 点）。 -/
def firstFour : Finset (Fin 5) := (Finset.univ : Finset (Fin 5)).erase 4

private lemma firstFour_card : firstFour.card = 4 := by
  simp [firstFour]

private lemma firstFour_ne_empty : firstFour ≠ ∅ := by
  intro h
  have hc := congrArg Finset.card h
  rw [firstFour_card] at hc
  simp at hc

/-- B 分布的 4 次初等对称式 `e_4(x) = ∑_{|T|=4} χ_T(x)`。 -/
private noncomputable abbrev e4Five (x : Side 5) : ℚ :=
  ∑ T ∈ (Finset.univ : Finset (Fin 5)).powersetCard 4, (chi T x : ℚ)

/-- A 分布：前四点奇数个在正侧（即均匀挑前四点之一与其余三点分开），第五点自由；
对称提升后每个方向权重 `1/16`，即 `w_A(x) = (1 - χ_{0123}(x))/32`。 -/
noncomputable def fiveWtA : CutWt 5 := fun x => (1 - (chi firstFour x : ℚ)) / 32

/-- B 分布：等概率 1-vs-4 与 2-vs-3、各自均匀选小侧；对称提升后
`w_B(x) = (1 - e_4(x)/5)/32`。 -/
noncomputable def fiveWtB : CutWt 5 := fun x => (1 - e4Five x / 5) / 32

private lemma chi_val {n : ℕ} (T : Finset (Fin n)) (x : Side n) :
    chi T x = 1 ∨ chi T x = -1 := by
  simp only [chi]
  induction T using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      rcases sgn_val x a with hs | hs <;> rcases ih with hp | hp <;> rw [hs, hp] <;> norm_num

private lemma sum_one_side5 : (∑ _x : Side 5, (1 : ℚ)) = 32 := by
  rw [Finset.sum_const]
  simp [Finset.card_univ, Fintype.card_fun]

private lemma e4_val_le_five (x : Side 5) : e4Five x ≤ 5 := by
  have hb : ∀ T ∈ (Finset.univ : Finset (Fin 5)).powersetCard 4, (chi T x : ℚ) ≤ 1 := by
    intro T _
    rcases chi_val T x with h | h <;> rw [h] <;> norm_num
  calc e4Five x ≤ ∑ _T ∈ (Finset.univ : Finset (Fin 5)).powersetCard 4, (1 : ℚ) :=
        Finset.sum_le_sum hb
    _ = 5 := by
        rw [Finset.sum_const, Finset.card_powersetCard]
        norm_num

private lemma e4_apply_false : e4Five (fun _ : Fin 5 => false) = 5 := by
  have hb : ∀ T ∈ (Finset.univ : Finset (Fin 5)).powersetCard 4,
      (chi T (fun _ : Fin 5 => false) : ℚ) = 1 := by
    intro T _
    rw [chi_unfold]
    push_cast
    refine Finset.prod_eq_one (fun i _ => ?_)
    simp [sgn]
  rw [e4Five, Finset.sum_congr rfl hb]
  rw [Finset.sum_const, Finset.card_powersetCard]
  norm_num

private lemma sum_e4_zero : (∑ x : Side 5, e4Five x) = 0 := by
  simp only [e4Five]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun T hT => ?_)
  refine sum_chi_zero T ?_
  rw [Finset.mem_powersetCard] at hT
  exact Finset.card_pos.mp (by rw [hT.2]; norm_num)

private lemma e4_flip (x : Side 5) : e4Five (flipSide x) = e4Five x := by
  refine Finset.sum_congr rfl (fun T hT => ?_)
  rw [Finset.mem_powersetCard] at hT
  rw [chi_flipSide_even (show Even T.card by rw [hT.2]; exact ⟨2, by norm_num⟩)]

private lemma isCutWt_fiveWtA : IsCutWt fiveWtA := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    rcases chi_val firstFour x with h | h <;> simp only [fiveWtA, h] <;> norm_num
  · intro x
    have h4 : Even firstFour.card := by rw [firstFour_card]; exact ⟨2, by norm_num⟩
    change (1 - (chi firstFour x : ℚ)) / 32 = (1 - (chi firstFour (flipSide x) : ℚ)) / 32
    rw [chi_flipSide_even h4]
  · have hsum : (∑ x : Side 5, (chi firstFour x : ℚ)) = 0 := by
      refine sum_chi_zero firstFour ?_
      rw [Finset.nonempty_iff_ne_empty]
      exact firstFour_ne_empty
    have hcalc : (∑ x : Side 5, fiveWtA x) =
        ((∑ x : Side 5, (1 : ℚ)) - (∑ x : Side 5, (chi firstFour x : ℚ))) / 32 := by
      simp only [fiveWtA]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_div]
    rw [hcalc, sum_one_side5, hsum]
    norm_num
  · show (1 - (chi firstFour (fun _ : Fin 5 => false) : ℚ)) / 32 = 0
    have h1 : chi firstFour (fun _ : Fin 5 => false) = 1 := by
      rw [chi_unfold]
      exact Finset.prod_eq_one (fun i _ => by simp [sgn])
    rw [h1]
    norm_num

private lemma isCutWt_fiveWtB : IsCutWt fiveWtB := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    have hle : e4Five x ≤ 5 := e4_val_le_five x
    have h1 : 0 ≤ 1 - e4Five x / 5 := by linarith
    simp only [fiveWtB]
    exact div_nonneg h1 (by norm_num)
  · intro x
    change (1 - e4Five x / 5) / 32 = (1 - e4Five (flipSide x) / 5) / 32
    rw [e4_flip]
  · have hpt : ∀ x : Side 5, fiveWtB x = (1 / 32 : ℚ) - e4Five x / 160 := by
      intro x
      simp only [fiveWtB]
      ring
    have h32 : (∑ _x : Side 5, (1 / 32 : ℚ)) = 1 := by
      rw [← Finset.sum_div, sum_one_side5]
      norm_num
    have hcalc : (∑ x : Side 5, fiveWtB x) =
        (∑ _x : Side 5, (1 / 32 : ℚ)) - (∑ x : Side 5, e4Five x) / 160 := by
      simp only [hpt]
      rw [Finset.sum_sub_distrib, Finset.sum_div]
    rw [hcalc, h32, sum_e4_zero]
    norm_num
  · show (1 - e4Five (fun _ : Fin 5 => false) / 5) / 32 = 0
    rw [e4_apply_false]
    norm_num

private lemma sum_chi_apply {n : ℕ} (T : Finset (Fin n)) :
    (∑ x : Side n, (chi T x : ℚ)) = if T = ∅ then (2 : ℚ) ^ n else 0 := by
  classical
  by_cases h : T = ∅
  · rw [if_pos h, h]
    simp only [chi, Finset.prod_empty, Int.cast_one]
    rw [Finset.sum_const]
    simp [Finset.card_univ, Fintype.card_fun]
  · rw [if_neg h]
    exact sum_chi_zero T (Finset.nonempty_iff_ne_empty.mpr h)

private lemma cutMoment_fiveWtA (T : Finset (Fin 5)) :
    cutMoment fiveWtA T
      = (if T = ∅ then (1 : ℚ) else 0) - (if T = firstFour then (1 : ℚ) else 0) := by
  classical
  have hexp : cutMoment fiveWtA T =
      (1 / 32 : ℚ) * (∑ x : Side 5, (chi T x : ℚ))
        - (1 / 32 : ℚ) * (∑ x : Side 5, (chi firstFour x : ℚ) * (chi T x : ℚ)) := by
    simp only [cutMoment_unfold, fiveWtA]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  have e1 : (∑ x : Side 5, (chi T x : ℚ)) = if T = ∅ then 32 else 0 := by
    rw [sum_chi_apply]
    norm_num
  have e2 : (∑ x : Side 5, (chi firstFour x : ℚ) * (chi T x : ℚ))
      = if T = firstFour then 32 else 0 := by
    rw [sum_chi_mul_chi]
    by_cases h : T = firstFour
    · rw [if_pos h, if_pos h.symm]
      norm_num
    · rw [if_neg h, if_neg (fun hh : firstFour = T => h hh.symm)]
  rw [hexp, e1, e2]
  split_ifs with h0 hf
  all_goals try norm_num

private lemma cutMoment_fiveWtB (T : Finset (Fin 5)) :
    cutMoment fiveWtB T
      = (if T = ∅ then (1 : ℚ) else 0) - (if T.card = 4 then (1 / 5 : ℚ) else 0) := by
  classical
  have hexp : cutMoment fiveWtB T =
      (1 / 32 : ℚ) * (∑ x : Side 5, (chi T x : ℚ))
        - (1 / 160 : ℚ) * (∑ x : Side 5, e4Five x * (chi T x : ℚ)) := by
    simp only [cutMoment_unfold, fiveWtB]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  have e1 : (∑ x : Side 5, (chi T x : ℚ)) = if T = ∅ then 32 else 0 := by
    rw [sum_chi_apply]
    norm_num
  have e2 : (∑ x : Side 5, e4Five x * (chi T x : ℚ)) = if T.card = 4 then 32 else 0 := by
    simp only [e4Five, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ U : Finset (Fin 5),
        (∑ x : Side 5, (chi U x : ℚ) * (chi T x : ℚ)) = if U = T then 32 else 0 := by
      intro U
      rw [sum_chi_mul_chi]
      norm_num
    simp only [hinner]
    rw [Finset.sum_ite_eq']
    by_cases h : T.card = 4
    · rw [if_pos h]
      have hmem : T ∈ (Finset.univ : Finset (Fin 5)).powersetCard 4 := by
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ T, h⟩
      rw [if_pos hmem]
    · rw [if_neg h]
      have hmem : T ∉ (Finset.univ : Finset (Fin 5)).powersetCard 4 := by
        rw [Finset.mem_powersetCard]
        rintro ⟨-, hc⟩
        exact h hc
      rw [if_neg hmem]
  rw [hexp, e1, e2]
  split_ifs with h0 hc
  all_goals try norm_num

private lemma even_moment_recurrence_aux {n : ℕ} {w : CutWt n} (hw : IsCutWt w)
    {S : Finset (Fin n)} (hS : S.Nonempty) :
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

private lemma cutPrice_eq_moment_sum_aux {n : ℕ} {w : CutWt n} (hw : IsCutWt w)
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    cutPrice w S = 1 - (∑ T ∈ S.powerset.filter (fun T => Even T.card), cutMoment w T)
      / (2 : ℚ) ^ (S.card - 1) := by
  have h := even_moment_recurrence_aux hw hS
  have h2 : (2 : ℚ) ^ (S.card - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hdiv : 1 - cutPrice w S
      = (∑ T ∈ S.powerset.filter (fun T => Even T.card), cutMoment w T)
        / (2 : ℚ) ^ (S.card - 1) := by
    rw [eq_div_iff h2, mul_comm]
    exact h
  linarith

private lemma priceSumA (S : Finset (Fin 5)) (hS : S.Nonempty) :
    (∑ T ∈ S.powerset.filter (fun T => Even T.card), cutMoment fiveWtA T)
      = 1 - (if firstFour ⊆ S then (1 : ℚ) else 0) := by
  classical
  have hterm : ∀ T ∈ S.powerset.filter (fun T => Even T.card),
      cutMoment fiveWtA T
        = (if T = ∅ then (1 : ℚ) else 0) - (if T = firstFour then (1 : ℚ) else 0) :=
    fun T _ => cutMoment_fiveWtA T
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have h1 : (∑ T ∈ S.powerset.filter (fun T => Even T.card), (if T = ∅ then (1 : ℚ) else 0)) = 1 := by
    rw [Finset.sum_ite_eq']
    have hmem : (∅ : Finset (Fin 5)) ∈ S.powerset.filter (fun T => Even T.card) := by
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · simp [Finset.mem_powerset]
      · simp
    rw [if_pos hmem]
  have h2 :
      (∑ T ∈ S.powerset.filter (fun T => Even T.card), (if T = firstFour then (1 : ℚ) else 0))
        = if firstFour ⊆ S then 1 else 0 := by
    rw [Finset.sum_ite_eq']
    by_cases hsub : firstFour ⊆ S
    · have hmem : firstFour ∈ S.powerset.filter (fun T => Even T.card) := by
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · simpa [Finset.mem_powerset] using hsub
        · rw [firstFour_card]
          exact ⟨2, by norm_num⟩
      rw [if_pos hmem, if_pos hsub]
    · have hmem : firstFour ∉ S.powerset.filter (fun T => Even T.card) := by
        refine fun hh => hsub ?_
        rw [Finset.mem_filter, Finset.mem_powerset] at hh
        exact hh.1
      rw [if_neg hmem, if_neg hsub]
  rw [h1, h2]

private lemma priceSumB (S : Finset (Fin 5)) (hS : S.Nonempty) :
    (∑ T ∈ S.powerset.filter (fun T => Even T.card), cutMoment fiveWtB T)
      = 1 - (S.card.choose 4 : ℚ) / 5 := by
  classical
  have hterm : ∀ T ∈ S.powerset.filter (fun T => Even T.card),
      cutMoment fiveWtB T
        = (if T = ∅ then (1 : ℚ) else 0) - (if T.card = 4 then (1 / 5 : ℚ) else 0) :=
    fun T _ => cutMoment_fiveWtB T
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have h1 : (∑ T ∈ S.powerset.filter (fun T => Even T.card), (if T = ∅ then (1 : ℚ) else 0)) = 1 := by
    rw [Finset.sum_ite_eq']
    have hmem : (∅ : Finset (Fin 5)) ∈ S.powerset.filter (fun T => Even T.card) := by
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · simp [Finset.mem_powerset]
      · simp
    rw [if_pos hmem]
  have h2 : (∑ T ∈ S.powerset.filter (fun T => Even T.card), (if T.card = 4 then (1 / 5 : ℚ) else 0))
      = (S.card.choose 4 : ℚ) / 5 := by
    have hstep : ∀ T : Finset (Fin 5),
        (if T.card = 4 then (1 / 5 : ℚ) else 0)
          = (1 / 5) * (if T.card = 4 then (1 : ℚ) else 0) := by
      intro T
      split_ifs <;> ring
    simp only [hstep]
    rw [← Finset.mul_sum, Finset.sum_boole]
    have hset : (S.powerset.filter (fun T => Even T.card)).filter (fun T => T.card = 4)
        = S.powersetCard 4 := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hsub, _heven⟩, hc⟩
        exact ⟨hsub, hc⟩
      · rintro ⟨hsub, hc⟩
        exact ⟨⟨hsub, by rw [hc]; exact ⟨2, by norm_num⟩⟩, hc⟩
    rw [hset, Finset.card_powersetCard]
    ring
  rw [h1, h2]

/-- A 的 31 个非空价格表：1,2,3,5 阶分别为 `0,1/2,3/4,1`，四阶 `0123` 为 `1`、其余为 `7/8`。 -/
def fivePriceA (S : Finset (Fin 5)) : ℚ :=
  if S.card = 1 then 0
  else if S.card = 2 then 1 / 2
  else if S.card = 3 then 3 / 4
  else if S.card = 4 then (if firstFour ⊆ S then 1 else 7 / 8)
  else 1

/-- B 的价格表：1,2,3,5 阶分别为 `0,1/2,3/4,1`，四阶全为 `9/10`。 -/
def fivePriceB (S : Finset (Fin 5)) : ℚ :=
  if S.card = 1 then 0
  else if S.card = 2 then 1 / 2
  else if S.card = 3 then 3 / 4
  else if S.card = 4 then 9 / 10
  else 1

private lemma priceA_eq (S : Finset (Fin 5)) (hS : S.Nonempty) :
    cutPrice fiveWtA S = fivePriceA S := by
  rw [cutPrice_eq_moment_sum_aux isCutWt_fiveWtA hS, priceSumA S hS]
  have hk : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 ∨ S.card = 5 := by
    have hle : S.card ≤ 5 := by simpa using Finset.card_le_univ S
    have hpos : 0 < S.card := Finset.card_pos.mpr hS
    omega
  rcases hk with h | h | h | h | h
  · have hnf : ¬ firstFour ⊆ S := by
      intro hs
      have hc := Finset.card_le_card hs
      rw [firstFour_card, h] at hc
      omega
    have hp : fivePriceA S = 0 := by simp [fivePriceA, h]
    rw [if_neg hnf, h, hp]
    norm_num
  · have hnf : ¬ firstFour ⊆ S := by
      intro hs
      have hc := Finset.card_le_card hs
      rw [firstFour_card, h] at hc
      omega
    have hp : fivePriceA S = 1 / 2 := by simp [fivePriceA, h]
    rw [if_neg hnf, h, hp]
    norm_num
  · have hnf : ¬ firstFour ⊆ S := by
      intro hs
      have hc := Finset.card_le_card hs
      rw [firstFour_card, h] at hc
      omega
    have hp : fivePriceA S = 3 / 4 := by simp [fivePriceA, h]
    rw [if_neg hnf, h, hp]
    norm_num
  · by_cases hsub : firstFour ⊆ S
    · have hp : fivePriceA S = 1 := by simp [fivePriceA, h, hsub]
      rw [if_pos hsub, h, hp]
      norm_num
    · have hp : fivePriceA S = 7 / 8 := by simp [fivePriceA, h, hsub]
      rw [if_neg hsub, h, hp]
      norm_num
  · have hS5 : S = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ S)
        (by rw [h, Finset.card_univ, Fintype.card_fin])
    have hsub : firstFour ⊆ S := by rw [hS5]; exact Finset.subset_univ _
    have hp : fivePriceA S = 1 := by simp [fivePriceA, h]
    rw [if_pos hsub, h, hp]
    norm_num

private lemma priceB_eq (S : Finset (Fin 5)) (hS : S.Nonempty) :
    cutPrice fiveWtB S = fivePriceB S := by
  rw [cutPrice_eq_moment_sum_aux isCutWt_fiveWtB hS, priceSumB S hS]
  have hk : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 ∨ S.card = 5 := by
    have hle : S.card ≤ 5 := by simpa using Finset.card_le_univ S
    have hpos : 0 < S.card := Finset.card_pos.mpr hS
    omega
  rcases hk with h | h | h | h | h
  · have hc4 : S.card.choose 4 = 0 := by rw [h]; decide
    have hp : fivePriceB S = 0 := by simp [fivePriceB, h]
    rw [hc4, h, hp]
    norm_num
  · have hc4 : S.card.choose 4 = 0 := by rw [h]; decide
    have hp : fivePriceB S = 1 / 2 := by simp [fivePriceB, h]
    rw [hc4, h, hp]
    norm_num
  · have hc4 : S.card.choose 4 = 0 := by rw [h]; decide
    have hp : fivePriceB S = 3 / 4 := by simp [fivePriceB, h]
    rw [hc4, h, hp]
    norm_num
  · have hc4 : S.card.choose 4 = 1 := by rw [h]; decide
    have hp : fivePriceB S = 9 / 10 := by simp [fivePriceB, h]
    rw [hc4, h, hp]
    norm_num
  · have hc4 : S.card.choose 4 = 5 := by rw [h]; decide
    have hp : fivePriceB S = 1 := by simp [fivePriceB, h]
    rw [hc4, h, hp]
    norm_num
/-! ### 三点的边-价格恒等式（一般 `n`，任意权重） -/

private lemma splitOn_pair_iff {n : ℕ} (x : Side n) {i j : Fin n} (hij : i ≠ j) :
    splitOn ({i, j} : Finset (Fin n)) x ↔ x i ≠ x j := by
  constructor
  · rintro ⟨⟨a, ha, hat⟩, ⟨b, hb, hbf⟩⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rintro heq
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
  · intro hne
    cases hi : x i <;> cases hj : x j
    · exact absurd (hi.trans hj.symm) hne
    · exact ⟨⟨j, by simp, hj⟩, ⟨i, by simp, hi⟩⟩
    · exact ⟨⟨i, by simp, hi⟩, ⟨j, by simp, hj⟩⟩
    · exact absurd (hi.trans hj.symm) hne

private lemma splitOn_triple_iff {n : ℕ} (x : Side n) {i j k : Fin n} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    splitOn ({i, j, k} : Finset (Fin n)) x ↔ ¬(x i = x j ∧ x j = x k) := by
  constructor
  · rintro ⟨⟨a, ha, hat⟩, ⟨b, hb, hbf⟩⟩
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rintro ⟨h1, h2⟩
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all
  · intro hne
    cases hi : x i <;> cases hj : x j <;> cases hk : x k
    · exact absurd ⟨hi.trans hj.symm, hj.trans hk.symm⟩ hne
    · exact ⟨⟨k, by simp, hk⟩, ⟨i, by simp, hi⟩⟩
    · exact ⟨⟨j, by simp, hj⟩, ⟨i, by simp, hi⟩⟩
    · exact ⟨⟨j, by simp, hj⟩, ⟨i, by simp, hi⟩⟩
    · exact ⟨⟨i, by simp, hi⟩, ⟨j, by simp, hj⟩⟩
    · exact ⟨⟨i, by simp, hi⟩, ⟨j, by simp, hj⟩⟩
    · exact ⟨⟨i, by simp, hi⟩, ⟨k, by simp, hk⟩⟩
    · exact absurd ⟨hi.trans hj.symm, hj.trans hk.symm⟩ hne

private lemma splitInd_triple {n : ℕ} (x : Side n) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    (if splitOn ({i, j, k} : Finset (Fin n)) x then (1 : ℚ) else 0)
      = ((if splitOn ({i, j} : Finset (Fin n)) x then (1 : ℚ) else 0)
          + (if splitOn ({i, k} : Finset (Fin n)) x then (1 : ℚ) else 0)
          + (if splitOn ({j, k} : Finset (Fin n)) x then (1 : ℚ) else 0)) / 2 := by
  cases hi : x i <;> cases hj : x j <;> cases hk : x k <;>
    simp only [splitOn_triple_iff x hij hik hjk, splitOn_pair_iff x hij, splitOn_pair_iff x hik,
      splitOn_pair_iff x hjk, hi, hj, hk] <;>
    norm_num

/-- **三点恒等式**：任意权重下，三点价格 = 三条边价格之和的一半
（一个切割内任意三点被切开时恰有两条边被切）。 -/
theorem cut_triple {n : ℕ} (w : CutWt n) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    cutPrice w ({i, j, k} : Finset (Fin n))
      = (cutPrice w ({i, j} : Finset (Fin n)) + cutPrice w ({i, k} : Finset (Fin n))
          + cutPrice w ({j, k} : Finset (Fin n))) / 2 := by
  have hS : ∀ S : Finset (Fin n),
      cutPrice w S = ∑ x : Side n, w x * (if splitOn S x then (1 : ℚ) else 0) := by
    intro S
    rw [cutPrice_unfold]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases h : splitOn S x <;> simp [h]
  rw [hS ({i, j, k} : Finset (Fin n)), hS ({i, j} : Finset (Fin n)),
    hS ({i, k} : Finset (Fin n)), hS ({j, k} : Finset (Fin n))]
  have hpt : ∀ x : Side n, w x * (if splitOn ({i, j, k} : Finset (Fin n)) x then (1 : ℚ) else 0)
      = (w x * (if splitOn ({i, j} : Finset (Fin n)) x then (1 : ℚ) else 0)
          + w x * (if splitOn ({i, k} : Finset (Fin n)) x then (1 : ℚ) else 0)
          + w x * (if splitOn ({j, k} : Finset (Fin n)) x then (1 : ℚ) else 0)) / 2 := by
    intro x
    rw [splitInd_triple x hij hik hjk]
    ring
  rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_add_distrib]

/-! ### C1 主定理 -/

/-- C1：A/B 两个五分布的全部 31 个非空价格表。 -/
theorem five_cut_all_prices :
    (∀ S : Finset (Fin 5), S.Nonempty → cutPrice fiveWtA S = fivePriceA S) ∧
      (∀ S : Finset (Fin 5), S.Nonempty → cutPrice fiveWtB S = fivePriceB S) :=
  ⟨priceA_eq, priceB_eq⟩

/-- A 与 B 是两个不同的切割分布。 -/
theorem fiveWtA_ne_fiveWtB : fiveWtA ≠ fiveWtB := by
  have hne : (firstFour : Finset (Fin 5)).Nonempty := ⟨0, by simp [firstFour]⟩
  have h1 : cutPrice fiveWtA firstFour = 1 := by
    rw [priceA_eq firstFour hne]
    simp [fivePriceA, firstFour_card]
  have h2 : cutPrice fiveWtB firstFour = 9 / 10 := by
    rw [priceB_eq firstFour hne]
    simp [fivePriceB, firstFour_card]
  intro h
  have hbad : (9 / 10 : ℚ) = 1 := by
    rw [← h2, ← h]
    exact h1
  norm_num at hbad

/-- C1：五点碰撞——A/B 在所有 `|S| ≤ 3` 与 `|S| = 5` 上价格相同，四阶价格不同。 -/
theorem five_cut_collision :
    IsCutWt fiveWtA ∧ IsCutWt fiveWtB ∧ fiveWtA ≠ fiveWtB ∧
      (∀ S : Finset (Fin 5), S.Nonempty → S.card ≠ 4 →
        cutPrice fiveWtA S = cutPrice fiveWtB S) ∧
      (∃ S : Finset (Fin 5), S.card = 4 ∧ cutPrice fiveWtA S ≠ cutPrice fiveWtB S) := by
  refine ⟨isCutWt_fiveWtA, isCutWt_fiveWtB, fiveWtA_ne_fiveWtB, ?_, ?_⟩
  · intro S hS h4
    rw [priceA_eq S hS, priceB_eq S hS]
    have hk : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 5 := by
      have hle : S.card ≤ 5 := by simpa using Finset.card_le_univ S
      have hpos : 0 < S.card := Finset.card_pos.mpr hS
      omega
    rcases hk with h | h | h | h <;> simp [fivePriceA, fivePriceB, h]
  · have hne : (firstFour : Finset (Fin 5)).Nonempty := ⟨0, by simp [firstFour]⟩
    refine ⟨firstFour, firstFour_card, ?_⟩
    rw [priceA_eq firstFour hne, priceB_eq firstFour hne]
    simp [fivePriceA, fivePriceB, firstFour_card]
    norm_num

/-- C1：四阶以下加归一化不可辨识——存在两个不同切割分布，价格表在所有 `|S| ≤ 3`
与全集（归一化 `C(univ)=1`）上一致，但四阶价格不同。 -/
theorem pair_complete_le_four :
    ∃ w₁ w₂ : CutWt 5, IsCutWt w₁ ∧ IsCutWt w₂ ∧ w₁ ≠ w₂ ∧
      (∀ S : Finset (Fin 5), S.Nonempty → S.card ≤ 3 → cutPrice w₁ S = cutPrice w₂ S) ∧
      cutPrice w₁ (Finset.univ : Finset (Fin 5)) = 1 ∧
      cutPrice w₂ (Finset.univ : Finset (Fin 5)) = 1 ∧
      (∃ S : Finset (Fin 5), S.card = 4 ∧ cutPrice w₁ S ≠ cutPrice w₂ S) := by
  have hne : (firstFour : Finset (Fin 5)).Nonempty := ⟨0, by simp [firstFour]⟩
  have huniv : (Finset.univ : Finset (Fin 5)).Nonempty := ⟨0, by simp⟩
  refine ⟨fiveWtA, fiveWtB, isCutWt_fiveWtA, isCutWt_fiveWtB, fiveWtA_ne_fiveWtB, ?_, ?_, ?_, ?_⟩
  · intro S hS h3
    rw [priceA_eq S hS, priceB_eq S hS]
    have hk : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by
      have hpos : 0 < S.card := Finset.card_pos.mpr hS
      omega
    rcases hk with h | h | h <;> simp [fivePriceA, fivePriceB, h]
  · rw [priceA_eq Finset.univ huniv]
    simp [fivePriceA]
  · rw [priceB_eq Finset.univ huniv]
    simp [fivePriceB]
  · refine ⟨firstFour, firstFour_card, ?_⟩
    rw [priceA_eq firstFour hne, priceB_eq firstFour hne]
    simp [fivePriceA, fivePriceB, firstFour_card]
    norm_num

end MathlibEnv.V6