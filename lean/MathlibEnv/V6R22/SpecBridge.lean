/-
# MathlibEnv.V6R22.SpecBridge

R22 Spectrum 组：把 `Spec40.zVal` 从闭式定义升格为 7 位历史纤维上的**条件平均**。

对任意掩码表 `m : Fin 16 → Fin 8` 与任意非空 `A : Finset ℕ`，定义七位历史 `x : Fin 128` 上的
奇偶字符（总化约定，与 `zVal` 一致）：

```
chiA A x := if 0 ∈ A then 0 else if 7 < A.sup id then 0 else ∏ a ∈ A, bitSign x.val (a - 1)
```

并证明桥引理

```
spec40_zVal_eq_condMean (m) (A) (hA : A.Nonempty) (q : SpecSt m) :
  zVal m A q =
    (1 / (fiberCard m q : ℚ)) *
      ∑ x ∈ Finset.univ.filter (fun x : Fin 128 => obs m x = q), chiA A x
```

其中 `fiberCard m q` 是 `obs m x = q` 的七位历史数（`= 2^(3 - |mask w|)`）。证明不依赖
`m = maskA/maskB` 的表格，只用到状态纤维的结构：固定最近四位 `w` 与保存位 `s`，其余位自由。

* `A` 含 `0` 或 `≥ 8` 的滞后：按定义 `chiA = 0`，两边为 0。
* `A ⊆ {1..7}`：把纤维写成 `x = w + 16 t`（`t.val &&& m w = s`）。
  * 若 `A` 所需的保存位 `lagMask A ⊆ mask w`：`chiA` 在纤维上恒等于
    `g4 (lowMask A) w * gMask (lagMask A) s = zVal m A q`；
  * 否则某个未保存位在纤维内自由翻转，把 `chiA` 变号，配对求和为 0，同时 `zVal = 0`。

`A` 含 `≥ 8` 时「更老位独立公平 ⇒ 条件均值为 0」的数学理由与 `chiA` 的总化一致；本文件把该情形
落在 `chiA` 的定义中（`7 < A.sup id → chiA = 0`），并未另建含高位样本空间的模型。
-/
import MathlibEnv.V6R22.SpecGram

set_option linter.unusedSectionVars false

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R22

/-! ## 一、配对历史与奇偶字符 -/

/-- 配对历史 `x = w + 16 t`（最近四位 `w`，旧三位 `t`）。 -/
def pairHist (w : Fin 16) (t : Fin 8) : Fin 128 :=
  ⟨w.val + 16 * t.val, by
    have h1 : w.val < 16 := w.isLt
    have h2 : t.val < 8 := t.isLt
    omega⟩

theorem obs_pairHist (m : Fin 16 → Fin 8) (w : Fin 16) (t : Fin 8) :
    obs m (pairHist w t) = mkSt m w t := by
  simpa [pairHist] using obs_pair m w t

/-- 奇偶字符 `χ_A` 在七位历史 `x` 上的取值（总化：`0 ∈ A` 或 `max A > 7` 时取 0，与 `zVal` 约定一致）。 -/
noncomputable def chiA (A : Finset ℕ) (x : Fin 128) : ℚ :=
  if 0 ∈ A then 0
  else if 7 < A.sup id then 0
  else ∏ a ∈ A, bitSign x.val (a - 1)

/-! ## 二、位提取与掩码积的有限引理 -/

/-- 历史 `w + 16 t` 的最近四位就是 `w`：位 `i < 4` 由 `w` 决定。 -/
theorem bsign_w16t_low (w : Fin 16) (t : Fin 8) (i : Fin 4) :
    bsign (w.val + 16 * t.val) i.val = bsign w.val i.val := by
  revert w t i; decide

/-- 历史 `w + 16 t` 的旧三位就是 `t`：位 `4 + i` 由 `t` 决定。 -/
theorem bsign_w16t_high (w : Fin 16) (t : Fin 8) (i : Fin 3) :
    bsign (w.val + 16 * t.val) (4 + i.val) = bsign t.val i.val := by
  revert w t i; decide

/-- 对 `a ∈ 1..7`，历史 `w + 16 t` 的第 `a - 1` 位符号由 `w`（`a ≤ 4`）或 `t`（`a ≥ 5`）给出。 -/
theorem bitSign_w16t (w : Fin 16) (t : Fin 8) (a : ℕ) (ha1 : 1 ≤ a) (ha7 : a ≤ 7) :
    bitSign (w.val + 16 * t.val) (a - 1)
      = if a ≤ 4 then bitSign w.val (a - 1) else bitSign t.val (a - 5) := by
  interval_cases a
  · have h := bsign_w16t_low w t 0
    simp only [Nat.reduceSub, Nat.reduceLeDiff, if_true]
    rw [bitSign_eq_bsign, bitSign_eq_bsign]
    simpa using h
  · have h := bsign_w16t_low w t 1
    simp only [Nat.reduceSub, Nat.reduceLeDiff, if_true]
    rw [bitSign_eq_bsign, bitSign_eq_bsign]
    simpa using h
  · have h := bsign_w16t_low w t 2
    simp only [Nat.reduceSub, Nat.reduceLeDiff, if_true]
    rw [bitSign_eq_bsign, bitSign_eq_bsign]
    simpa using h
  · have h := bsign_w16t_low w t 3
    simp only [Nat.reduceSub, Nat.reduceLeDiff, if_true]
    rw [bitSign_eq_bsign, bitSign_eq_bsign]
    simpa using h
  · have h := bsign_w16t_high w t 0
    simp only [Nat.reduceSub, Nat.reduceLeDiff, if_false]
    rw [bitSign_eq_bsign, bitSign_eq_bsign]
    simpa using h
  · have h := bsign_w16t_high w t 1
    simp only [Nat.reduceSub, Nat.reduceLeDiff, if_false]
    rw [bitSign_eq_bsign, bitSign_eq_bsign]
    simpa using h
  · have h := bsign_w16t_high w t 2
    simp only [Nat.reduceSub, Nat.reduceLeDiff, if_false]
    rw [bitSign_eq_bsign, bitSign_eq_bsign]
    simpa using h

/-- 非零且未被 `mw` 保存的掩码 `S`：在部分纤维 `t &&& mw = s` 上 `gMask S` 的和为 0（自由位翻转配对）。 -/
theorem gMaskI_sum_zero (S mw s : Fin 8) (hS : S.val ≠ 0)
    (hnot : S.val &&& (7 - mw.val) ≠ 0) :
    (∑ t ∈ Finset.univ.filter (fun t : Fin 8 => t.val &&& mw.val = s.val), gMaskI S t) = 0 := by
  revert hS hnot; revert S mw s; decide

/-- `lowMask` 的位 `i` 对应 `i+1 ∈ A`。 -/
theorem lowMask_bit (A : Finset ℕ) (i : Fin 4) :
    ((lowMask A).val / 2 ^ i.val) % 2 = 1 ↔ (i.val + 1) ∈ A := by
  fin_cases i <;> (unfold lowMask; simp only [Fin.val_mk]; by_cases h1 : 1 ∈ A <;> by_cases h2 : 2 ∈ A <;> by_cases h3 : 3 ∈ A <;> by_cases h4 : 4 ∈ A <;> simp [h1, h2, h3, h4] <;> norm_num)

/-- `lagMask` 的位 `i` 对应 `i+5 ∈ A`。 -/
theorem lagMask_bit (A : Finset ℕ) (i : Fin 3) :
    ((lagMask A).val / 2 ^ i.val) % 2 = 1 ↔ (i.val + 5) ∈ A := by
  fin_cases i <;> (unfold lagMask; simp only [Fin.val_mk]; by_cases h5 : 5 ∈ A <;> by_cases h6 : 6 ∈ A <;> by_cases h7 : 7 ∈ A <;> simp [h5, h6, h7] <;> norm_num)

/-- `g4 (lowMask A) w` 是 `A ∩ {1..4}` 的符号积。 -/
theorem g4_lowMask_eq (A : Finset ℕ) (w : Fin 16) :
    g4 (lowMask A) w
      = (if 1 ∈ A then bitSign w.val 0 else 1) * (if 2 ∈ A then bitSign w.val 1 else 1) *
        (if 3 ∈ A then bitSign w.val 2 else 1) * (if 4 ∈ A then bitSign w.val 3 else 1) := by
  have b0 : ((lowMask A).val / 1) % 2 = 1 ↔ 1 ∈ A := by simpa using lowMask_bit A 0
  have b1 : ((lowMask A).val / 2) % 2 = 1 ↔ 2 ∈ A := by simpa using lowMask_bit A 1
  have b2 : ((lowMask A).val / 4) % 2 = 1 ↔ 3 ∈ A := by simpa using lowMask_bit A 2
  have b3 : ((lowMask A).val / 8) % 2 = 1 ↔ 4 ∈ A := by simpa using lowMask_bit A 3
  unfold g4 g4I
  push_cast
  simp only [b0, b1, b2, b3, ← bitSign_eq_bsign]

/-- `gMask (lagMask A) t` 是 `A ∩ {5,6,7}` 的符号积。 -/
theorem gMask_lagMask_eq (A : Finset ℕ) (t : Fin 8) :
    gMask (lagMask A) t
      = (if 5 ∈ A then bitSign t.val 0 else 1) * (if 6 ∈ A then bitSign t.val 1 else 1) *
        (if 7 ∈ A then bitSign t.val 2 else 1) := by
  have b0 : ((lagMask A).val / 1) % 2 = 1 ↔ 5 ∈ A := by simpa using lagMask_bit A 0
  have b1 : ((lagMask A).val / 2) % 2 = 1 ↔ 6 ∈ A := by simpa using lagMask_bit A 1
  have b2 : ((lagMask A).val / 4) % 2 = 1 ↔ 7 ∈ A := by simpa using lagMask_bit A 2
  unfold gMask gMaskI
  push_cast
  simp only [b0, b1, b2, ← bitSign_eq_bsign]

/-- `A ∩ {1..4}` 的符号积（按 `A.filter` 写）。 -/
theorem prod_low_eq (A : Finset ℕ) (w : Fin 16) (h0 : 0 ∉ A) :
    (∏ a ∈ A.filter (fun a => a ≤ 4), bitSign w.val (a - 1))
      = (if 1 ∈ A then bitSign w.val 0 else 1) * (if 2 ∈ A then bitSign w.val 1 else 1) *
        (if 3 ∈ A then bitSign w.val 2 else 1) * (if 4 ∈ A then bitSign w.val 3 else 1) := by
  have hrange : (∏ i ∈ Finset.range 4, (if i + 1 ∈ A then bitSign w.val i else 1))
      = (if 1 ∈ A then bitSign w.val 0 else 1) * (if 2 ∈ A then bitSign w.val 1 else 1) *
        (if 3 ∈ A then bitSign w.val 2 else 1) * (if 4 ∈ A then bitSign w.val 3 else 1) := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  rw [← hrange]
  have hstep : (∏ a ∈ A.filter (fun a => a ≤ 4), bitSign w.val (a - 1))
      = ∏ i ∈ (Finset.range 4).filter (fun i => i + 1 ∈ A), bitSign w.val i := by
    symm
    refine Finset.prod_nbij (fun i : ℕ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi ⊢
      exact ⟨hi.2, by omega⟩
    · intro i hi j hj hij
      simp only at hij
      omega
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter] at ha
      obtain ⟨haA, ha4⟩ := ha
      have ha1 : 1 ≤ a := by
        have : a ≠ 0 := fun h => h0 (h ▸ haA)
        omega
      refine ⟨a - 1, ?_, by change a - 1 + 1 = a; omega⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      constructor
      · omega
      · have h : a - 1 + 1 = a := by omega
        rwa [h]
    · intro i hi
      simp
  rw [hstep, Finset.prod_filter]

/-- `A ∩ {5,6,7}` 的符号积（按 `A.filter` 写；`A ⊆ {1..7}` 时）。 -/
theorem prod_high_eq (A : Finset ℕ) (t : Fin 8) (h7 : ∀ a ∈ A, a ≤ 7) :
    (∏ a ∈ A.filter (fun a => 5 ≤ a), bitSign t.val (a - 5))
      = (if 5 ∈ A then bitSign t.val 0 else 1) * (if 6 ∈ A then bitSign t.val 1 else 1) *
        (if 7 ∈ A then bitSign t.val 2 else 1) := by
  have hrange : (∏ i ∈ Finset.range 3, (if i + 5 ∈ A then bitSign t.val i else 1))
      = (if 5 ∈ A then bitSign t.val 0 else 1) * (if 6 ∈ A then bitSign t.val 1 else 1) *
        (if 7 ∈ A then bitSign t.val 2 else 1) := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  rw [← hrange]
  have hstep : (∏ a ∈ A.filter (fun a => 5 ≤ a), bitSign t.val (a - 5))
      = ∏ i ∈ (Finset.range 3).filter (fun i => i + 5 ∈ A), bitSign t.val i := by
    symm
    refine Finset.prod_nbij (fun i : ℕ => i + 5) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi ⊢
      exact ⟨hi.2, by omega⟩
    · intro i hi j hj hij
      simp only at hij
      omega
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter] at ha
      obtain ⟨haA, ha5⟩ := ha
      have ha7 : a ≤ 7 := h7 a haA
      refine ⟨a - 5, ?_, by change a - 5 + 5 = a; omega⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      constructor
      · omega
      · have h : a - 5 + 5 = a := by omega
        rwa [h]
    · intro i hi
      simp
  rw [hstep, Finset.prod_filter]

/-! ## 三、窗口内字符的乘积分解 -/

/-- `A ⊆ {1..7}` 时，`chiA A (w + 16 t) = g4 (lowMask A) w * gMask (lagMask A) t`。 -/
theorem chiA_pair (A : Finset ℕ) (w : Fin 16) (t : Fin 8) (hout : ¬ isHigh A) :
    chiA A (pairHist w t) = g4 (lowMask A) w * gMask (lagMask A) t := by
  have h0 : 0 ∉ A := fun h => hout (Or.inl h)
  have h7 : ∀ a ∈ A, a ≤ 7 := by
    intro a ha
    have hle : a ≤ A.sup id := Finset.le_sup (f := id) ha
    have hsup : A.sup id ≤ 7 := Nat.le_of_not_lt (fun h => hout (Or.inr h))
    omega
  have hnot7 : ¬ 7 < A.sup id := fun h => hout (Or.inr h)
  unfold chiA
  rw [if_neg h0, if_neg hnot7]
  change (∏ a ∈ A, bitSign (w.val + 16 * t.val) (a - 1))
      = g4 (lowMask A) w * gMask (lagMask A) t
  rw [g4_lowMask_eq A w, gMask_lagMask_eq A t,
    ← prod_low_eq A w h0, ← prod_high_eq A t h7]
  rw [← Finset.prod_filter_mul_prod_filter_not A (fun a => a ≤ 4)
    (fun a => bitSign (w.val + 16 * t.val) (a - 1))]
  have hL : (∏ a ∈ A.filter (fun a => a ≤ 4), bitSign (w.val + 16 * t.val) (a - 1))
      = ∏ a ∈ A.filter (fun a => a ≤ 4), bitSign w.val (a - 1) := by
    refine Finset.prod_congr rfl (fun a ha => ?_)
    have haA : a ∈ A := (Finset.mem_filter.mp ha).1
    have ha4 : a ≤ 4 := (Finset.mem_filter.mp ha).2
    have ha1 : 1 ≤ a := by
      have : a ≠ 0 := fun h => h0 (h ▸ haA)
      omega
    have h := bsign_w16t_low w t ⟨a - 1, by omega⟩
    have h' : bsign (w.val + 16 * t.val) (a - 1) = bsign w.val (a - 1) := by
      simpa using h
    change bitSign (w.val + 16 * t.val) (a - 1) = bitSign w.val (a - 1)
    rw [bitSign_eq_bsign, bitSign_eq_bsign]
    exact_mod_cast h'
  have hR : (∏ a ∈ A.filter (fun a => ¬ a ≤ 4), bitSign (w.val + 16 * t.val) (a - 1))
      = ∏ a ∈ A.filter (fun a => 5 ≤ a), bitSign t.val (a - 5) := by
    have hfil : A.filter (fun a => ¬ a ≤ 4) = A.filter (fun a => 5 ≤ a) := by
      refine Finset.filter_congr (fun a _ => ?_); omega
    rw [hfil]
    refine Finset.prod_congr rfl (fun a ha => ?_)
    have haA : a ∈ A := (Finset.mem_filter.mp ha).1
    have ha5 : 5 ≤ a := (Finset.mem_filter.mp ha).2
    have ha7 : a ≤ 7 := h7 a haA
    have h := bsign_w16t_high w t ⟨a - 5, by omega⟩
    have h4 : 4 + (a - 5) = a - 1 := by omega
    have h' : bsign (w.val + 16 * t.val) (a - 1) = bsign t.val (a - 5) := by
      simpa [h4] using h
    change bitSign (w.val + 16 * t.val) (a - 1) = bitSign t.val (a - 5)
    rw [bitSign_eq_bsign, bitSign_eq_bsign]
    exact_mod_cast h'
  rw [hL, hR]

/-! ## 四、纤维上的条件平均：`zVal = E[χ_A | Q]` -/

/-- 桥引理：`zVal m A q` 等于 `chiA A` 在七位历史纤维 `{x : obs m x = q}` 上的平均。 -/
theorem spec40_zVal_eq_condMean (m : Fin 16 → Fin 8) (A : Finset ℕ) (hA : A.Nonempty)
    (q : SpecSt m) :
    zVal m A q =
      (1 / (fiberCard m q : ℚ)) *
        ∑ x ∈ Finset.univ.filter (fun x : Fin 128 => obs m x = q), chiA A x := by
  by_cases hout : isHigh A
  · have hz : zVal m A q = 0 := by unfold zVal; simp [hout]
    have hchi : ∀ x : Fin 128, chiA A x = 0 := by
      intro x
      unfold chiA
      by_cases h0 : 0 ∈ A
      · simp [h0]
      · have h7' : 7 < A.sup id := by
          rcases hout with h | h
          · exact (h0 h).elim
          · exact h
        simp [h0, h7']
    rw [hz, Finset.sum_congr rfl (fun x _ => hchi x)]
    simp
  · have h0 : 0 ∉ A := fun h => hout (Or.inl h)
    have h7 : ∀ a ∈ A, a ≤ 7 := by
      intro a ha
      have hle : a ≤ A.sup id := Finset.le_sup (f := id) ha
      have hsup : A.sup id ≤ 7 := Nat.le_of_not_lt (fun h => hout (Or.inr h))
      omega
    set w : Fin 16 := q.1.1 with hwdef
    set s : Fin 8 := q.1.2 with hsdef
    set S : Fin 8 := lagMask A with hSdef
    have hz : zVal m A q
        = if condS m S w then g4 (lowMask A) w * gMask S s else 0 := by
      unfold zVal
      rw [if_neg hout]
    set F : Finset (Fin 128) :=
      Finset.univ.filter (fun x : Fin 128 => obs m x = q) with hFdef
    set T : Finset (Fin 8) :=
      Finset.univ.filter (fun t : Fin 8 => t.val &&& (m w).val = s.val) with hTdef
    have hF : fiberCard m q = F.card := rfl
    -- 纤维与 `T` 之间的双射 `t ↦ w + 16 t`
    have hmap_mem : Set.MapsTo (pairHist w) (T : Set (Fin 8)) (F : Set (Fin 128)) := by
      intro t ht
      simp only [Finset.mem_coe, hTdef, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp only [Finset.mem_coe, hFdef, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [obs_pairHist]
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply Fin.ext
        change t.val &&& (m w).val = s.val
        exact ht
    have hmap_inj : Set.InjOn (pairHist w) (T : Set (Fin 8)) := by
      intro t1 ht1 t2 ht2 heq
      apply Fin.ext
      have hv := congrArg Fin.val heq
      simp only [pairHist, Fin.val_mk] at hv
      omega
    have hmap_surj : Set.SurjOn (pairHist w) (T : Set (Fin 8)) (F : Set (Fin 128)) := by
      intro x hx
      simp only [Finset.mem_coe, hFdef, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hxw : x.val % 16 = w.val := by
        have h := congrArg (fun q : SpecSt m => q.1.1.val) hx
        simpa [obs, mkSt, w] using h
      have hlow : (⟨x.val % 16, Nat.mod_lt _ (by norm_num)⟩ : Fin 16) = w := Fin.ext hxw
      have hxs : (x.val / 16) &&& (m w).val = s.val := by
        have h := congrArg (fun q : SpecSt m => q.1.2.val) hx
        simp only [obs, mkSt, Fin.val_mk] at h
        rw [hlow] at h
        exact h
      refine ⟨⟨x.val / 16, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, hTdef, Finset.mem_filter, Finset.mem_univ, true_and]
        change (x.val / 16) &&& (m w).val = s.val
        exact hxs
      · apply Fin.ext
        simp only [pairHist, Fin.val_mk]
        rw [← hxw, Nat.mod_add_div]
    have hcardT : T.card = F.card := Finset.card_nbij (pairHist w) hmap_mem hmap_inj hmap_surj
    have hcard : F.card = T.card := hcardT.symm
    have hsum : (∑ x ∈ F, chiA A x) = ∑ t ∈ T, chiA A (pairHist w t) := by
      symm
      exact Finset.sum_nbij (pairHist w) hmap_mem hmap_inj hmap_surj (fun t _ => rfl)
    have hFpos : (fiberCard m q : ℚ) ≠ 0 := by
      have hmem : fetchHist m q ∈ F := by
        simp only [hFdef, Finset.mem_filter, Finset.mem_univ, true_and]
        exact obs_fetch m q
      have hcardpos : 0 < fiberCard m q := Finset.card_pos.mpr ⟨fetchHist m q, hmem⟩
      exact_mod_cast (ne_of_gt hcardpos)
    -- 位置参数：`condS m S w` 讨论
    by_cases hcond : condS m S w
    · -- 所需位齐全：`chiA` 在纤维上恒等于 `zVal`
      have hconst : ∀ t ∈ T, chiA A (pairHist w t)
          = g4 (lowMask A) w * gMask S s := by
        intro t ht
        rw [chiA_pair A w t hout, ← hSdef]
        have htval : t.val &&& (m w).val = s.val := by
          simpa only [hTdef, Finset.mem_filter, Finset.mem_univ, true_and] using ht
        have hsfin : (⟨t.val &&& (m w).val, land_lt t (m w)⟩ : Fin 8) = s := Fin.ext htval
        have hgm : gMask S s = gMask S t := by
          rw [← hsfin]
          exact gMask_and_mask S (m w) t hcond
        rw [hgm]
      have hsumT : (∑ t ∈ T, chiA A (pairHist w t))
          = (T.card : ℚ) * (g4 (lowMask A) w * gMask S s) := by
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hTne : (T.card : ℚ) ≠ 0 := by
        have hcardQ : (fiberCard m q : ℚ) = (T.card : ℚ) := by rw [hF, hcard]
        rw [← hcardQ]
        exact hFpos
      rw [hz, if_pos hcond, hsum, hsumT, hF, hcard, one_div, inv_mul_cancel_left₀ hTne]
    · -- 所需位不齐全：自由位翻转使 `chiA` 变号，和 0；同时 `zVal = 0`
      have hnot : (lagMask A).val &&& (7 - (m w).val) ≠ 0 := by
        rw [← hSdef]; exact hcond
      have hz0 : zVal m A q = 0 := by
        rw [hz, if_neg hcond]
      have hSval : (lagMask A).val ≠ 0 := by
        intro h
        apply hnot
        rw [h]; norm_num
      have hsum0 : (∑ t ∈ T, gMask S t) = 0 := by
        have hI : (∑ t ∈ T, gMaskI (lagMask A) t) = 0 :=
          gMaskI_sum_zero (lagMask A) (m w) s hSval hnot
        have hcast : ((∑ t ∈ T, gMaskI (lagMask A) t : ℤ) : ℚ) = 0 := by
          rw [hI]; rfl
        have hg : ∀ t : Fin 8, gMask S t = (gMaskI (lagMask A) t : ℚ) := by
          intro t; rw [hSdef]; rfl
        rw [Finset.sum_congr rfl (fun t _ => hg t), ← hcast]
        push_cast
        rfl
      have hsumT : (∑ t ∈ T, chiA A (pairHist w t)) = 0 := by
        rw [Finset.sum_congr rfl (fun t ht => by rw [chiA_pair A w t hout, ← hSdef])]
        rw [← Finset.mul_sum,
          show (∑ t ∈ T, gMask S t) = 0 from hsum0, mul_zero]
      rw [hz0, hsum, hsumT]
      simp

/-- 窗口内（`A ⊆ {1..7}`）桥引理的直接形式（`chiA = ∏`）：便于引用。 -/
theorem spec40_zVal_eq_condMean_low (m : Fin 16 → Fin 8) (A : Finset ℕ) (hA : A.Nonempty)
    (h0 : 0 ∉ A) (h7 : ∀ a ∈ A, a ≤ 7) (q : SpecSt m) :
    zVal m A q =
      (1 / (fiberCard m q : ℚ)) *
        ∑ x ∈ Finset.univ.filter (fun x : Fin 128 => obs m x = q),
          ∏ a ∈ A, bitSign x.val (a - 1) := by
  have hnot7 : ¬ 7 < A.sup id := by
    intro h
    obtain ⟨a, ha, hlt⟩ := Finset.lt_sup_iff.mp h
    exact not_lt.mpr (h7 a ha) hlt
  rw [spec40_zVal_eq_condMean m A hA q]
  congr 1
  refine Finset.sum_congr rfl (fun x _ => ?_)
  unfold chiA
  rw [if_neg h0, if_neg hnot7]

/-- 任意 `A` 的字符版本（`chiA` 为 `∏` 的窗口内扩展；`A` 含 0 或 `≥8` 时 `chiA = 0`）。 -/
theorem spec40_chiA_eq (A : Finset ℕ) (h0 : 0 ∉ A) (h7 : ∀ a ∈ A, a ≤ 7) (x : Fin 128) :
    chiA A x = ∏ a ∈ A, bitSign x.val (a - 1) := by
  have hnot7 : ¬ 7 < A.sup id := by
    intro h
    obtain ⟨a, ha, hlt⟩ := Finset.lt_sup_iff.mp h
    exact not_lt.mpr (h7 a ha) hlt
  unfold chiA
  rw [if_neg h0, if_neg hnot7]

/-! ## 五、线性性与 `combinedScore` 的条件均值解释 -/

/-- 条件平均对和线性：`E[χ_A + χ_B | q] = zVal m A q + zVal m B q`。 -/
theorem spec40_condMean_add (m : Fin 16 → Fin 8) (A B : Finset ℕ)
    (hA : A.Nonempty) (hB : B.Nonempty) (q : SpecSt m) :
    (1 / (fiberCard m q : ℚ)) *
        ∑ x ∈ Finset.univ.filter (fun x : Fin 128 => obs m x = q), (chiA A x + chiA B x)
      = zVal m A q + zVal m B q := by
  rw [Finset.sum_add_distrib, mul_add]
  have h1 := spec40_zVal_eq_condMean m A hA q
  have h2 := spec40_zVal_eq_condMean m B hB q
  rw [← h1, ← h2]

/-- 组合任务 `f = χ_{5} + χ_{1,5}` 的得分确实是 `E[(E[f|Q])²]`：
把内层 `zVal` 写成纤维上的条件平均。 -/
theorem spec40_combinedScore_eq_condMean (m : Fin 16 → Fin 8) :
    combinedScore m =
      ∑ q : SpecSt m, specPi m q *
        ((1 / (fiberCard m q : ℚ)) *
          ∑ x ∈ Finset.univ.filter (fun x : Fin 128 => obs m x = q),
            (chiA ({5} : Finset ℕ) x + chiA ({1, 5} : Finset ℕ) x)) ^ 2 := by
  unfold combinedScore
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [spec40_condMean_add m ({5} : Finset ℕ) ({1, 5} : Finset ℕ) (by simp) (by simp) q]

/-- 平稳权 `specPi` 严格为正（R4）：`specPi m q = 2^(3-|mask w|)/128 > 0`。 -/
theorem specPi_pos (m : Fin 16 → Fin 8) (q : SpecSt m) : 0 < specPi m q := by
  unfold specPi
  positivity

theorem specPi_nonneg (m : Fin 16 → Fin 8) (q : SpecSt m) : 0 ≤ specPi m q :=
  le_of_lt (specPi_pos m q)

theorem spec40_piA_pos (q : SpecStA) : 0 < piA q := specPi_pos maskA q
theorem spec40_piB_pos (q : SpecStB) : 0 < piB q := specPi_pos maskB q
theorem spec40_piA_nonneg (q : SpecStA) : 0 ≤ piA q := specPi_nonneg maskA q
theorem spec40_piB_nonneg (q : SpecStB) : 0 ≤ piB q := specPi_nonneg maskB q

end MathlibEnv.V6R22
