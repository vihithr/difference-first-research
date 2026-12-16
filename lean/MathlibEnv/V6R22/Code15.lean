/-
# MathlibEnv.V6R22.Code15

R22（题书 22 号）15 位汉明码的 Lean 组合引理，供 Queue / Profile / Sync / Tier 复用。

约定（与 `plan_v6/runs/R22/INTERFACES.md` §3、§3.1 一致）：

* `Word15 := Fin (2 ^ 15)`；坐标 `c : Fin 15`（0-based，即 1-based 坐标 `c.val + 1`，
  1 = 最老，15 = 最新）对应整数二进制位 `14 - c.val`，即
  `coord W c = (W / 2 ^ (14 - c.val)) % 2 = 1`。
* `syn W : Fin 4 → ZMod 2` 是坐标 1..15 的 4 位列向量（`colVec c` = `c.val + 1` 的二进制位）
  的异或和。
* 信息位取坐标 `3,5,6,7,9,10,11,12,13,14,15`；`labelBit` 的位序为
  LSB→MSB = `3,5,6,7,9,10,11,12,13,14,15`（即 MSB = 坐标 15，与 `r22_tier_seed.py` 的
  `DATA = (15,14,...,3)` 位序一致）。校验位取坐标 `1,2,4,8`，由 syndrome = 0 定出。
* `errApply W e`：`e = 0` 不变；`e = k + 1` 翻转坐标 `k + 1`（位 `14 - k`）。
* `decode a` 是 syndrome 为 0、信息位等于 `a` 的码字；`labelOf W` 是纠错后的信息位。

本文件不含占位证明或非安全特性；所有有限事实由 `decide`（可判定、内核检查）或符号推导给出。
-/
import Mathlib

set_option linter.unusedSectionVars false

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R22

/-! ## 一、15 位字与坐标 -/

/-- 15 位字（整数编码，`0 ≤ W < 2^15`）。 -/
abbrev Word15 := Fin (2 ^ 15)

/-- 坐标 `c : Fin 15`（0-based；1-based 坐标为 `c.val + 1`）的比特：位 `14 - c.val`。 -/
def coord (W : Word15) (c : Fin 15) : Bool := W.val.testBit (14 - c.val)

/-- `coord` 的除法取模刻画（契约中的字面形式）。 -/
theorem coord_eq_div_mod (W : Word15) (c : Fin 15) :
    coord W c = decide ((W.val / 2 ^ (14 - c.val)) % 2 = 1) := by
  rw [coord, Nat.testBit_eq_decide_div_mod_eq]

/-- 坐标 `c` 的 ±1 符号：比特为 1 记 `1`，为 0 记 `-1`。 -/
def signCoord (W : Word15) (c : Fin 15) : ℚ := if coord W c then 1 else -1

/-- 布尔值到 `ZMod 2` 的嵌入。 -/
def bitVal (b : Bool) : ZMod 2 := if b then 1 else 0

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hlt : x.val < 2 := ZMod.val_lt x
  have h0 : x.val = 0 ∨ x.val = 1 := by omega
  rcases h0 with h | h
  · left; exact (ZMod.val_eq_zero x).mp h
  · right; exact (ZMod.val_eq_one (by norm_num) x).mp h

lemma add_self_zmod2 (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_cases x with rfl | rfl <;> decide

lemma add_eq_zero_iff_eq_zmod2 (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide

lemma bitVal_inj {a b : Bool} (h : bitVal a = bitVal b) : a = b := by
  cases a <;> cases b <;> simp [bitVal] at h ⊢

lemma bitVal_add_self (b : Bool) : bitVal b + bitVal b = 0 := by cases b <;> decide

lemma bitVal_not (b : Bool) : bitVal (!b) = bitVal b + 1 := by cases b <;> decide

lemma decide_bitVal_eq_one (b : Bool) : decide (bitVal b = 1) = b := by cases b <;> decide

@[simp] lemma bitVal_decide_self (a : ℕ) : bitVal (decide (a = a)) = 1 := by
  simp [bitVal]

@[simp] lemma bitVal_true : bitVal true = 1 := rfl

@[simp] lemma bitVal_false : bitVal false = 0 := rfl

lemma bitVal_decide_eq_one (x : ZMod 2) : bitVal (decide (x = 1)) = x := by
  rcases zmod2_cases x with rfl | rfl <;> decide

lemma decide_add_one_eq_one (x : ZMod 2) : decide (x + 1 = 1) = !decide (x = 1) := by
  rcases zmod2_cases x with rfl | rfl <;> decide

/-! ## 二、比特打包与字-向量双射 -/

/-- 把 `n` 个比特（下标 0 = 最低位）打包成自然数。 -/
def packN : (n : ℕ) → (Fin n → ZMod 2) → ℕ
  | 0, _ => 0
  | n + 1, x => 2 * packN n (fun i => x i.succ) + (if x 0 = 1 then 1 else 0)

lemma packN_lt : ∀ (n : ℕ) (x : Fin n → ZMod 2), packN n x < 2 ^ n
  | 0, _ => by simp [packN]
  | n + 1, x => by
      have h := packN_lt n (fun i => x i.succ)
      simp only [packN]
      have hb : (if x 0 = 1 then (1 : ℕ) else 0) ≤ 1 := by split <;> omega
      have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
      omega

lemma packN_testBit : ∀ (n : ℕ) (x : Fin n → ZMod 2) (i : Fin n),
    (packN n x).testBit i.val = decide (x i = 1)
  | 0, _, i => i.elim0
  | n + 1, x, i => by
      rcases Fin.eq_zero_or_eq_succ i with h | ⟨j, rfl⟩
      · subst h
        rw [packN, Fin.val_zero, Nat.testBit_zero]
        have hmod : (2 * packN n (fun i => x i.succ) + (if x 0 = 1 then (1 : ℕ) else 0)) % 2
            = (if x 0 = 1 then 1 else 0) := by
          have hb : (if x 0 = 1 then (1 : ℕ) else 0) < 2 := by split <;> omega
          have h2 : (2 * packN n (fun i => x i.succ)) % 2 = 0 := Nat.mul_mod_right 2 _
          omega
        rw [hmod]
        by_cases hx : x 0 = 1 <;> simp [hx]
      · rw [Fin.val_succ, Nat.testBit_succ]
        have hdiv : (2 * packN n (fun i => x i.succ) + (if x 0 = 1 then (1 : ℕ) else 0)) / 2
            = packN n (fun i => x i.succ) := by
          have hb : (if x 0 = 1 then (1 : ℕ) else 0) < 2 := by split <;> omega
          rw [add_comm]
          rw [Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
          simp [Nat.div_eq_of_lt hb]
        rw [packN, hdiv]
        exact packN_testBit n (fun i => x i.succ) j

lemma packN_const_one : ∀ n : ℕ, packN n (fun _ : Fin n => (1 : ZMod 2)) = 2 ^ n - 1
  | 0 => by simp [packN]
  | n + 1 => by
      simp only [packN]
      have hfun : (fun i : Fin n => (fun _ : Fin (n + 1) => (1 : ZMod 2)) i.succ)
          = (fun _ : Fin n => (1 : ZMod 2)) := rfl
      rw [hfun, packN_const_one n]
      simp only [ite_true]
      have hle : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
      omega

/-- 比特位置 `i` 对应的坐标（`i = 14 - c.val`）。 -/
def revCoord (i : Fin 15) : Fin 15 := ⟨14 - i.val, by omega⟩

lemma revCoord_val (i : Fin 15) : (revCoord i).val = 14 - i.val := rfl

lemma revCoord_invol (i : Fin 15) : revCoord (revCoord i) = i := by
  apply Fin.ext
  simp only [revCoord_val, revCoord]
  omega

/-- 坐标向量（`Fin 15 → ZMod 2`，下标为坐标）到 15 位字的打包。 -/
def wordOf (x : Fin 15 → ZMod 2) : Word15 :=
  ⟨packN 15 (fun i : Fin 15 => x (revCoord i)),
    packN_lt 15 (fun i : Fin 15 => x (revCoord i))⟩

/-- 15 位字的坐标向量（`c ↦ if coord W c then 1 else 0`）。 -/
def bits (W : Word15) : Fin 15 → ZMod 2 := fun c => bitVal (coord W c)

lemma coord_wordOf (x : Fin 15 → ZMod 2) (c : Fin 15) :
    coord (wordOf x) c = decide (x c = 1) := by
  unfold coord
  change (packN 15 (fun i : Fin 15 => x (revCoord i))).testBit (revCoord c).val = _
  rw [packN_testBit 15 (fun i : Fin 15 => x (revCoord i)) (revCoord c), revCoord_invol c]

lemma wordOf_bits (W : Word15) : wordOf (bits W) = W := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 15
  · let c : Fin 15 := revCoord ⟨i, hi⟩
    have hc : (revCoord c).val = i := by
      have h1 : c.val = 14 - i := by simp [c, revCoord]
      rw [revCoord_val, h1]
      omega
    change (packN 15 (fun j : Fin 15 => bits W (revCoord j))).testBit i = W.val.testBit i
    rw [← hc, packN_testBit 15 (fun j : Fin 15 => bits W (revCoord j)) (revCoord c),
      revCoord_invol c]
    have hcoord : coord W c = W.val.testBit i := by
      rw [coord]
      have h1 : 14 - c.val = i := by
        have h2 : c.val = 14 - i := by simp [c, revCoord]
        omega
      rw [h1]
    change decide (bitVal (coord W c) = 1) = W.val.testBit (revCoord c).val
    rw [hc, decide_bitVal_eq_one, hcoord]
  · have hL : (packN 15 (fun j : Fin 15 => bits W (revCoord j))).testBit i = false := by
      apply Nat.testBit_lt_two_pow
      calc packN 15 (fun j : Fin 15 => bits W (revCoord j)) < 2 ^ 15 := packN_lt _ _
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hR : W.val.testBit i = false := by
      apply Nat.testBit_lt_two_pow
      calc W.val < 2 ^ 15 := W.isLt
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    change (packN 15 (fun j : Fin 15 => bits W (revCoord j))).testBit i = W.val.testBit i
    rw [hL, hR]

lemma bits_wordOf (x : Fin 15 → ZMod 2) : bits (wordOf x) = x := by
  funext c
  simp only [bits, coord_wordOf]
  exact bitVal_decide_eq_one (x c)

lemma coord_ext {W W' : Word15} (h : ∀ c : Fin 15, coord W c = coord W' c) : W = W' := by
  rw [← wordOf_bits W, ← wordOf_bits W']
  congr 1
  funext c
  simp only [bits, h c]

/-! ## 三、列向量、信息/校验坐标划分 -/

/-- 坐标 `c` 的 4 位列向量：`c.val + 1` 的二进制位（第 `i` 位 = `(c.val+1)/2^i % 2`）。 -/
def colVec (c : Fin 15) : Fin 4 → ZMod 2 := fun i => (((c.val + 1) / 2 ^ i.val % 2 : ℕ) : ZMod 2)

/-- 11 个信息坐标（0-based）：1-based 坐标 `3,5,6,7,9,10,11,12,13,14,15`。 -/
def dataCoord : Fin 11 → Fin 15 := ![2, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14]

/-- 4 个校验坐标（0-based）：1-based 坐标 `1,2,4,8`。 -/
def parityCoord : Fin 4 → Fin 15 := ![0, 1, 3, 7]

/-- 把 `Fin 4 → ZMod 2` 的 syndrome 读成整数 `0..15`。 -/
def sval (s : Fin 4 → ZMod 2) : ℕ := ∑ i : Fin 4, (s i).val * 2 ^ i.val

lemma sval_colVec (c : Fin 15) : sval (colVec c) = c.val + 1 := by
  unfold sval colVec
  fin_cases c <;> decide

lemma dataCoord_inj : Function.Injective dataCoord := by decide

lemma parityCoord_inj : Function.Injective parityCoord := by decide

lemma dataCoord_ne_parityCoord : ∀ (j : Fin 11) (i : Fin 4), dataCoord j ≠ parityCoord i := by
  decide

lemma data_parity_disjoint :
    Disjoint (Finset.univ.image dataCoord) (Finset.univ.image parityCoord) := by
  decide

lemma data_union_parity :
    Finset.univ.image dataCoord ∪ Finset.univ.image parityCoord = Finset.univ := by
  decide

lemma colVec_inj {c c' : Fin 15} (h : colVec c = colVec c') : c = c' := by
  have h1 := congrArg sval h
  rw [sval_colVec, sval_colVec] at h1
  exact Fin.ext (by omega)

lemma colVec_ne_zero (c : Fin 15) : colVec c ≠ 0 := by
  intro h
  have h1 := congrArg sval h
  rw [sval_colVec] at h1
  have h0 : sval 0 = 0 := by decide
  rw [h0] at h1
  omega

lemma sval_lt : ∀ s : Fin 4 → ZMod 2, sval s < 16 := by decide

lemma sval_zero : sval 0 = 0 := by decide

lemma sval_inj : Function.Injective sval := by decide

lemma exists_colVec_of_ne_zero (s : Fin 4 → ZMod 2) (hs : s ≠ 0) :
    ∃ c : Fin 15, colVec c = s := by
  have hlt : sval s < 16 := sval_lt s
  have hne : sval s ≠ 0 := by
    intro h
    apply hs
    apply sval_inj
    rw [h]
    exact sval_zero.symm
  refine ⟨⟨sval s - 1, by omega⟩, ?_⟩
  apply sval_inj
  rw [sval_colVec]
  show sval s - 1 + 1 = sval s
  omega

/-- 对任意 `f : Fin 15 → α`，按信息坐标与校验坐标拆分求和。 -/
lemma sum_univ_15 {α : Type*} [AddCommMonoid α] (f : Fin 15 → α) :
    ∑ c : Fin 15, f c = ∑ j : Fin 11, f (dataCoord j) + ∑ i : Fin 4, f (parityCoord i) := by
  conv_lhs => rw [← data_union_parity]
  rw [Finset.sum_union data_parity_disjoint]
  rw [Finset.sum_image (f := f) (s := Finset.univ) (g := dataCoord) dataCoord_inj.injOn,
    Finset.sum_image (f := f) (s := Finset.univ) (g := parityCoord) parityCoord_inj.injOn]

lemma colVec_parityCoord (i j : Fin 4) :
    colVec (parityCoord i) j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide

/-- 全部 11 个信息列的异或 = 全 1 向量（`15 = 1 ⊕ 2 ⊕ 4 ⊕ 8` 的补）。 -/
lemma dataColVec_sum (i : Fin 4) : (∑ j : Fin 11, colVec (dataCoord j) i) = 1 := by
  fin_cases i <;> decide

/-! ## 四、syndrome 与翻转 -/

/-- 坐标向量的 syndrome（线性映射）。 -/
def synVec (x : Fin 15 → ZMod 2) : Fin 4 → ZMod 2 :=
  fun i => ∑ c : Fin 15, x c * colVec c i

/-- 15 位字的 syndrome：坐标 1..15 的列向量异或和。 -/
def syn (W : Word15) : Fin 4 → ZMod 2 := synVec (bits W)

lemma syn_apply (W : Word15) (i : Fin 4) :
    syn W i = ∑ c : Fin 15, if coord W c then colVec c i else 0 := by
  simp only [syn, synVec, bits]
  apply Finset.sum_congr rfl
  intro c _
  cases coord W c <;> simp [bitVal]

lemma synVec_add (x y : Fin 15 → ZMod 2) :
    synVec (x + y) = synVec x + synVec y := by
  funext i
  simp only [synVec, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- 依 `e` 翻转一个坐标后 syndrome 的增量：`e = 0` 为 0，`e = k+1` 为 `colVec k`。 -/
def errCol (e : Fin 16) : Fin 4 → ZMod 2 :=
  if h : e.val = 0 then 0
  else colVec ⟨e.val - 1, by have := e.isLt; omega⟩

lemma errCol_zero : errCol 0 = 0 := by
  simp [errCol]

lemma errCol_of_ne_zero {e : Fin 16} (he : e.val ≠ 0) :
    errCol e = colVec ⟨e.val - 1, by have := e.isLt; omega⟩ := by
  simp only [errCol, dif_neg he]

lemma errCol_inj : Function.Injective errCol := by
  intro e1 e2 h
  by_cases h1 : e1.val = 0
  · by_cases h2 : e2.val = 0
    · apply Fin.ext; rw [h1, h2]
    · exfalso
      have h1' : errCol e1 = 0 := by simp [errCol, h1]
      have h2' : errCol e2 = colVec ⟨e2.val - 1, by have := e2.isLt; omega⟩ :=
        errCol_of_ne_zero h2
      rw [h1', h2'] at h
      exact colVec_ne_zero _ h.symm
  · by_cases h2 : e2.val = 0
    · exfalso
      have h2' : errCol e2 = 0 := by simp [errCol, h2]
      have h1' : errCol e1 = colVec ⟨e1.val - 1, by have := e1.isLt; omega⟩ :=
        errCol_of_ne_zero h1
      rw [h1', h2'] at h
      exact colVec_ne_zero _ h
    · have h1' : errCol e1 = colVec ⟨e1.val - 1, by have := e1.isLt; omega⟩ :=
        errCol_of_ne_zero h1
      have h2' : errCol e2 = colVec ⟨e2.val - 1, by have := e2.isLt; omega⟩ :=
        errCol_of_ne_zero h2
      rw [h1', h2'] at h
      have hc := colVec_inj h
      have hv : e1.val - 1 = e2.val - 1 := congrArg Fin.val hc
      have he1 : 1 ≤ e1.val := by omega
      have he2 : 1 ≤ e2.val := by omega
      apply Fin.ext
      omega

/-- 翻转：`e = 0` 不变；`e = k + 1` 翻转坐标 `k + 1`（位 `14 - k`）。 -/
def errApply (W : Word15) (e : Fin 16) : Word15 :=
  if h : e.val = 0 then W
  else ⟨W.val ^^^ 2 ^ (14 - (e.val - 1)), by
    have hW : W.val < 2 ^ 15 := W.isLt
    have hk : 2 ^ (14 - (e.val - 1)) < 2 ^ 15 := by
      apply Nat.pow_lt_pow_right (by norm_num : 1 < 2)
      have := e.isLt
      omega
    exact Nat.xor_lt_two_pow hW hk⟩

lemma errApply_zero (W : Word15) : errApply W 0 = W := by
  simp [errApply]

lemma coord_errApply (W : Word15) (e : Fin 16) (c : Fin 15) :
    coord (errApply W e) c = if e.val = c.val + 1 then !coord W c else coord W c := by
  by_cases he : e.val = 0
  · have h0 : errApply W e = W := by simp [errApply, he]
    rw [h0]
    have hne : e.val ≠ c.val + 1 := by omega
    simp [hne]
  · have heval : e.val < 16 := e.isLt
    have hcval : c.val < 15 := c.isLt
    simp only [errApply, dif_neg he, coord, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases h : e.val = c.val + 1
    · have h' : 14 - (e.val - 1) = 14 - c.val := by omega
      simp [h, h']
    · have h' : 14 - (e.val - 1) ≠ 14 - c.val := by omega
      simp [h, h']

lemma bits_errApply (W : Word15) (e : Fin 16) :
    bits (errApply W e) = bits W + fun c => bitVal (decide (e.val = c.val + 1)) := by
  funext c
  simp only [bits, Pi.add_apply, coord_errApply]
  by_cases h : e.val = c.val + 1
  · rw [if_pos h]
    have hv : bitVal (decide (e.val = c.val + 1)) = 1 := by rw [h]; simp
    rw [hv]
    cases hb : coord W c
    · simp [hb, bitVal]
    · simp [hb, bitVal]
      decide
  · rw [if_neg h]
    simp [bitVal, h]

lemma syn_errApply (W : Word15) (e : Fin 16) :
    syn (errApply W e) = syn W + errCol e := by
  have hdelta : synVec (fun c : Fin 15 => bitVal (decide (e.val = c.val + 1))) = errCol e := by
    funext i
    by_cases he : e.val = 0
    · have herr : errCol e = 0 := by simp [errCol, he]
      rw [herr]
      simp only [synVec, Pi.zero_apply]
      have hzero : ∀ c : Fin 15, bitVal (decide (e.val = c.val + 1)) * colVec c i = 0 := by
        intro c
        have hne : e.val ≠ c.val + 1 := by omega
        simp [hne, bitVal]
      rw [Finset.sum_eq_zero (fun c _ => hzero c)]
    · rw [errCol_of_ne_zero he]
      let c0 : Fin 15 := ⟨e.val - 1, by have := e.isLt; omega⟩
      have hc0 : e.val = c0.val + 1 := by
        show e.val = e.val - 1 + 1
        have := e.isLt
        omega
      simp only [synVec]
      rw [Finset.sum_eq_single c0]
      · have hv : bitVal (decide (e.val = c0.val + 1)) = 1 := by rw [hc0]; simp
        rw [hv, one_mul]
      · intro b _ hb
        have hne : e.val ≠ b.val + 1 := by
          intro h
          apply hb
          apply Fin.ext
          rw [hc0] at h
          omega
        have hv : bitVal (decide (e.val = b.val + 1)) = 0 := by
          rw [decide_eq_false_iff_not.mpr hne]
          rfl
        rw [hv, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ c0) h
  calc syn (errApply W e)
      = synVec (bits W + fun c : Fin 15 => bitVal (decide (e.val = c.val + 1))) := by
        rw [syn, bits_errApply]
    _ = synVec (bits W) + synVec (fun c : Fin 15 => bitVal (decide (e.val = c.val + 1))) :=
        synVec_add _ _
    _ = syn W + errCol e := by rw [hdelta]; rfl

lemma errApply_invol (W : Word15) (e : Fin 16) : errApply (errApply W e) e = W := by
  apply coord_ext
  intro c
  rw [coord_errApply, coord_errApply]
  by_cases h : e.val = c.val + 1 <;> simp [h]

lemma errApply_eq_iff {W : Word15} {e1 e2 : Fin 16} :
    errApply W e1 = errApply W e2 ↔ e1 = e2 := by
  constructor
  · intro h
    apply errCol_inj
    have hsyn := congrArg syn h
    rw [syn_errApply, syn_errApply] at hsyn
    exact add_left_cancel hsyn
  · intro h
    rw [h]

lemma errApply_inj (W : Word15) : Function.Injective (fun e : Fin 16 => errApply W e) :=
  fun _ _ h => errApply_eq_iff.mp h

/-! ## 五、纠错与标签 -/

/-- 从字中抽取 11 个信息位（坐标 `dataCoord j`，位 `j`）：不纠错，仅取信息坐标。 -/
def pack (W : Word15) : Fin 2048 :=
  ⟨packN 11 (fun j : Fin 11 => bitVal (coord W (dataCoord j))),
    packN_lt 11 (fun j : Fin 11 => bitVal (coord W (dataCoord j)))⟩

/-- syndrome 对应的出错坐标（syndrome = 0 时取 0，此时不使用）。 -/
noncomputable def errCoord (W : Word15) : Fin 15 :=
  if h : ∃ c : Fin 15, colVec c = syn W then h.choose else 0

lemma colVec_errCoord {W : Word15} (h : syn W ≠ 0) : colVec (errCoord W) = syn W := by
  have hex : ∃ c : Fin 15, colVec c = syn W := exists_colVec_of_ne_zero (syn W) h
  simp only [errCoord, dif_pos hex]
  exact hex.choose_spec

lemma errCoord_eq {W : Word15} {c : Fin 15} (h : syn W ≠ 0) :
    errCoord W = c ↔ colVec c = syn W := by
  constructor
  · intro hc
    rw [← hc]
    exact colVec_errCoord h
  · intro hc
    have h1 := colVec_errCoord h
    rw [← hc] at h1
    exact colVec_inj h1

/-- 纠错时翻转的坐标号：syndrome = 0 时为 0，否则为出错坐标的 1-based 编号。 -/
noncomputable def errIndex (W : Word15) : Fin 16 :=
  if syn W = 0 then 0
  else ⟨(errCoord W).val + 1, by have := (errCoord W).isLt; omega⟩

lemma errIndex_of_syn_zero {W : Word15} (h : syn W = 0) : errIndex W = 0 := by
  simp [errIndex, h]

lemma errIndex_of_syn_ne_zero {W : Word15} (h : syn W ≠ 0) :
    errIndex W = ⟨(errCoord W).val + 1, by have := (errCoord W).isLt; omega⟩ := by
  simp [errIndex, h]

lemma errIndex_eq_of_syn_eq_colVec {W : Word15} {c : Fin 15} (h : syn W = colVec c) :
    errIndex W = ⟨c.val + 1, by have := c.isLt; omega⟩ := by
  have hne : syn W ≠ 0 := by rw [h]; exact colVec_ne_zero c
  have hc : errCoord W = c := (errCoord_eq hne).mpr h.symm
  rw [errIndex_of_syn_ne_zero hne]
  apply Fin.ext
  simp only [Fin.val_mk]
  rw [hc]

/-- 纠错后的字：翻转 `errIndex W` 指定的坐标。 -/
noncomputable def correct (W : Word15) : Word15 := errApply W (errIndex W)

/-- 纠错后的信息位（11 位标签）。 -/
noncomputable def labelOf (W : Word15) : Fin 2048 := pack (correct W)

lemma labelOf_eq_pack_correct (W : Word15) : labelOf W = pack (correct W) := rfl

lemma syn_correct (W : Word15) : syn (correct W) = 0 := by
  by_cases h : syn W = 0
  · have hc : correct W = W := by
      simp only [correct, errIndex_of_syn_zero h, errApply_zero]
    rw [hc, h]
  · have hne : syn W ≠ 0 := h
    have he0 : errIndex W = ⟨(errCoord W).val + 1, by have := (errCoord W).isLt; omega⟩ :=
      errIndex_of_syn_ne_zero hne
    have hcol : errCol (errIndex W) = colVec (errCoord W) := by
      rw [he0]
      have hval : (⟨(errCoord W).val + 1, by have := (errCoord W).isLt; omega⟩ : Fin 16).val ≠ 0 := by simp
      rw [errCol_of_ne_zero hval]
      apply congrArg colVec
      apply Fin.ext
      simp
    rw [correct, syn_errApply, hcol, colVec_errCoord hne]
    funext i
    exact add_self_zmod2 (syn W i)

lemma correct_eq_self_of_syn_zero {W : Word15} (h : syn W = 0) : correct W = W := by
  simp only [correct, errIndex_of_syn_zero h, errApply_zero]

lemma labelOf_of_syn_zero {W : Word15} (h : syn W = 0) : labelOf W = pack W := by
  rw [labelOf, correct_eq_self_of_syn_zero h]

/-! ## 六、编码器 `decode` -/

/-- 标签的第 `j` 个信息位（`j = 0` 为最低位，对坐标 `dataCoord j`）。 -/
def infoBit (a : Fin 2048) (j : Fin 11) : ZMod 2 := bitVal (a.val.testBit j.val)

/-- 标签 `a` 的校验坐标 `i` 的比特：相关信息位的异或。 -/
def parityBit (a : Fin 2048) (i : Fin 4) : ZMod 2 :=
  ∑ j : Fin 11, infoBit a j * colVec (dataCoord j) i

/-- `decode a` 的坐标向量：信息坐标取标签位，校验坐标取 `parityBit`。 -/
def decodeBits (a : Fin 2048) : Fin 15 → ZMod 2 := fun c =>
  (∑ j : Fin 11, if dataCoord j = c then infoBit a j else 0)
  + (∑ i : Fin 4, if parityCoord i = c then parityBit a i else 0)

lemma decodeBits_data (a : Fin 2048) (j : Fin 11) : decodeBits a (dataCoord j) = infoBit a j := by
  simp only [decodeBits]
  have h1 : (∑ j' : Fin 11, if dataCoord j' = dataCoord j then infoBit a j' else 0) = infoBit a j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      have hne : dataCoord b ≠ dataCoord j := fun h => hb (dataCoord_inj h)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have h2 : (∑ i : Fin 4, if parityCoord i = dataCoord j then parityBit a i else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hne : parityCoord i ≠ dataCoord j := fun h => dataCoord_ne_parityCoord j i h.symm
    simp [hne]
  rw [h1, h2, add_zero]

lemma decodeBits_parity (a : Fin 2048) (i : Fin 4) : decodeBits a (parityCoord i) = parityBit a i := by
  simp only [decodeBits]
  have h1 : (∑ j : Fin 11, if dataCoord j = parityCoord i then infoBit a j else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hne : dataCoord j ≠ parityCoord i := dataCoord_ne_parityCoord j i
    simp [hne]
  have h2 : (∑ i' : Fin 4, if parityCoord i' = parityCoord i then parityBit a i' else 0) = parityBit a i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      have hne : parityCoord b ≠ parityCoord i := fun h => hb (parityCoord_inj h)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [h1, h2, zero_add]

/-- 编码：信息位取自标签 `a`，校验位由 syndrome = 0 的方程解出。 -/
def decode (a : Fin 2048) : Word15 := wordOf (decodeBits a)

/-- 标签 `a` 对应码字在坐标 `c` 的比特（Bool 版，Tier 按坐标取信息位用）。 -/
def labelBit (a : Fin 2048) (c : Fin 15) : Bool := coord (decode a) c

lemma labelBit_eq (a : Fin 2048) (c : Fin 15) :
    labelBit a c = decide (decodeBits a c = 1) := by
  unfold labelBit
  simp only [decode, coord_wordOf]

lemma labelBit_data (a : Fin 2048) (j : Fin 11) :
    labelBit a (dataCoord j) = a.val.testBit j.val := by
  rw [labelBit_eq, decodeBits_data]
  cases h : a.val.testBit j.val <;> simp [infoBit, bitVal, h]

lemma labelBit_parity (a : Fin 2048) (i : Fin 4) :
    labelBit a (parityCoord i) = decide (parityBit a i = 1) := by
  rw [labelBit_eq, decodeBits_parity]

lemma coord_decode_data_testBit (a : Fin 2048) (j : Fin 11) :
    coord (decode a) (dataCoord j) = a.val.testBit j.val :=
  labelBit_data a j

lemma coord_decode_data (a : Fin 2048) (j : Fin 11) :
    coord (decode a) (dataCoord j) = decide (infoBit a j = 1) := by
  rw [coord_decode_data_testBit]
  cases h : a.val.testBit j.val <;> simp [infoBit, bitVal, h]

lemma coord_decode_parity (a : Fin 2048) (i : Fin 4) :
    coord (decode a) (parityCoord i) = decide (parityBit a i = 1) :=
  labelBit_parity a i

theorem syn_decode (a : Fin 2048) : syn (decode a) = 0 := by
  funext i
  have hbits : bits (decode a) = decodeBits a := bits_wordOf (decodeBits a)
  simp only [syn, hbits, synVec]
  rw [sum_univ_15 (fun c : Fin 15 => decodeBits a c * colVec c i)]
  have hd : (∑ j : Fin 11, decodeBits a (dataCoord j) * colVec (dataCoord j) i) = parityBit a i := by
    simp only [decodeBits_data, parityBit]
  have hp : (∑ i' : Fin 4, decodeBits a (parityCoord i') * colVec (parityCoord i') i) = parityBit a i := by
    simp only [decodeBits_parity]
    rw [Finset.sum_eq_single i]
    · simp [colVec_parityCoord]
    · intro b _ hb
      simp [colVec_parityCoord, hb]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [hd, hp]
  exact add_self_zmod2 (parityBit a i)

/-! ## 七、`pack`（信息位抽取）与 `labelOf` 的基本性质 -/

lemma infoBit_pack (W : Word15) (j : Fin 11) :
    infoBit (pack W) j = bitVal (coord W (dataCoord j)) := by
  unfold infoBit
  change bitVal ((packN 11 (fun j : Fin 11 => bitVal (coord W (dataCoord j)))).testBit j.val) = _
  rw [packN_testBit 11 (fun j : Fin 11 => bitVal (coord W (dataCoord j))) j]
  exact bitVal_decide_eq_one _

lemma labelBit_pack (W : Word15) (j : Fin 11) :
    labelBit (pack W) (dataCoord j) = coord W (dataCoord j) := by
  rw [labelBit_data]
  unfold pack
  change (packN 11 (fun j : Fin 11 => bitVal (coord W (dataCoord j)))).testBit j.val = _
  rw [packN_testBit 11 (fun j : Fin 11 => bitVal (coord W (dataCoord j))) j]
  exact decide_bitVal_eq_one _

lemma pack_decode (a : Fin 2048) : pack (decode a) = a := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 11
  · let j : Fin 11 := ⟨i, hi⟩
    have hL : (pack (decode a)).val.testBit i = a.val.testBit i := by
      have h1 : (pack (decode a)).val.testBit i =
          decide (bitVal (coord (decode a) (dataCoord j)) = 1) := by
        unfold pack
        change (packN 11 (fun j : Fin 11 => bitVal (coord (decode a) (dataCoord j)))).testBit j.val = _
        rw [packN_testBit 11 (fun j : Fin 11 => bitVal (coord (decode a) (dataCoord j))) j]
      rw [h1, decide_bitVal_eq_one, coord_decode_data_testBit]
    exact hL
  · have hL : (pack (decode a)).val.testBit i = false := by
      apply Nat.testBit_lt_two_pow
      calc (pack (decode a)).val < 2 ^ 11 := (pack (decode a)).isLt
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hR : a.val.testBit i = false := by
      apply Nat.testBit_lt_two_pow
      calc a.val < 2 ^ 11 := a.isLt
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [hL, hR]

/-! ## 八、码字唯一性与 `decode`/`labelOf` 互逆 -/

/-- 若两个码字（syndrome = 0）的信息位相同，则它们相等（校验位由信息位唯一决定）。 -/
lemma codeword_eq_of_syn_zero {W W' : Word15} (hW : syn W = 0) (hW' : syn W' = 0)
    (hdata : ∀ j : Fin 11, coord W (dataCoord j) = coord W' (dataCoord j)) : W = W' := by
  let x : Fin 15 → ZMod 2 := bits W + bits W'
  have hx_syn : synVec x = 0 := by
    change synVec (bits W + bits W') = 0
    rw [synVec_add]
    change syn W + syn W' = 0
    rw [hW, hW', add_zero]
  have hx_data : ∀ j : Fin 11, x (dataCoord j) = 0 := by
    intro j
    change bits W (dataCoord j) + bits W' (dataCoord j) = 0
    simp only [bits, hdata j, bitVal_add_self]
  have hx_zero : ∀ c : Fin 15, x c = 0 := by
    intro c
    have hc : c ∈ Finset.univ.image dataCoord ∪ Finset.univ.image parityCoord := by
      rw [data_union_parity]
      exact Finset.mem_univ c
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hc
    rcases hc with ⟨j, _, rfl⟩ | ⟨i, _, rfl⟩
    · exact hx_data j
    · have hsyn_i := congrFun hx_syn i
      simp only [synVec] at hsyn_i
      rw [sum_univ_15 (fun c : Fin 15 => x c * colVec c i)] at hsyn_i
      have hd : (∑ j : Fin 11, x (dataCoord j) * colVec (dataCoord j) i) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        rw [hx_data j, zero_mul]
      rw [hd, zero_add] at hsyn_i
      rw [Finset.sum_eq_single i] at hsyn_i
      · simpa [colVec_parityCoord] using hsyn_i
      · intro b _ hb
        simp [colVec_parityCoord, hb]
      · intro h
        exact absurd (Finset.mem_univ i) h
  have hbits_eq : bits W = bits W' := by
    funext c
    have h := hx_zero c
    change bits W c + bits W' c = 0 at h
    exact (add_eq_zero_iff_eq_zmod2 _ _).mp h
  rw [← wordOf_bits W, ← wordOf_bits W', hbits_eq]

/-- 纠错后字的信息位等于 `labelOf W` 的信息位。 -/
lemma coord_decode_labelOf_data (W : Word15) (j : Fin 11) :
    coord (decode (labelOf W)) (dataCoord j) = coord (correct W) (dataCoord j) := by
  rw [labelOf_eq_pack_correct, coord_decode_data_testBit]
  have h := labelBit_pack (correct W) j
  rw [labelBit_data] at h
  exact h

lemma decode_labelOf (W : Word15) : decode (labelOf W) = correct W := by
  apply codeword_eq_of_syn_zero (syn_decode (labelOf W)) (syn_correct W)
  intro j
  exact coord_decode_labelOf_data W j

theorem labelOf_decode (a : Fin 2048) : labelOf (decode a) = a := by
  rw [labelOf_eq_pack_correct, correct_eq_self_of_syn_zero (syn_decode a), pack_decode]

theorem decode_labelOf_of_syn_zero {W : Word15} (h : syn W = 0) : decode (labelOf W) = W := by
  rw [decode_labelOf, correct_eq_self_of_syn_zero h]

theorem decode_labelOf_mem (W : Word15) : syn (decode (labelOf W)) = 0 :=
  syn_decode (labelOf W)

theorem labelOf_has_preimage (a : Fin 2048) : ∃ W : Word15, labelOf W = a :=
  ⟨decode a, labelOf_decode a⟩

/-! ## 九、`errApply` 与标签 -/

lemma syn_errApply_decode (a : Fin 2048) (e : Fin 16) :
    syn (errApply (decode a) e) = errCol e := by
  rw [syn_errApply, syn_decode, zero_add]

lemma errIndex_errApply_decode (a : Fin 2048) (e : Fin 16) :
    errIndex (errApply (decode a) e) = e := by
  by_cases he : e.val = 0
  · have hsyn : syn (errApply (decode a) e) = 0 := by
      rw [syn_errApply_decode]
      have he' : e = 0 := by apply Fin.ext; exact he
      rw [he', errCol_zero]
    rw [errIndex_of_syn_zero hsyn]
    apply Fin.ext
    simp [he]
  · have hcol : syn (errApply (decode a) e) = colVec ⟨e.val - 1, by have := e.isLt; omega⟩ := by
      rw [syn_errApply_decode, errCol_of_ne_zero he]
    rw [errIndex_eq_of_syn_eq_colVec hcol]
    apply Fin.ext
    simp only [Fin.val_mk]
    have := e.isLt
    omega

theorem labelOf_errApply (a : Fin 2048) (e : Fin 16) :
    labelOf (errApply (decode a) e) = a := by
  rw [labelOf_eq_pack_correct, correct, errIndex_errApply_decode, errApply_invol, pack_decode]

/-- 纤维刻画：`labelOf W = a` 当且仅当 `W` 是 `decode a` 翻转至多一个坐标所得。 -/
theorem labelOf_eq_iff {W : Word15} {a : Fin 2048} :
    labelOf W = a ↔ ∃ e : Fin 16, W = errApply (decode a) e := by
  constructor
  · intro h
    have hcor : correct W = decode a := by
      have := decode_labelOf W
      rw [h] at this
      exact this.symm
    refine ⟨errIndex W, ?_⟩
    rw [← hcor]
    exact (errApply_invol W (errIndex W)).symm
  · rintro ⟨e, rfl⟩
    exact labelOf_errApply a e

/-! ## 十、纤维求和 -/

/-- 核心接口：纤维上的求和等于沿 16 个翻转求和。 -/
theorem sum_fiber (a : Fin 2048) (f : Word15 → ℚ) :
    (∑ W : Word15, if labelOf W = a then f W else 0) = ∑ e : Fin 16, f (errApply (decode a) e) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij (fun e : Fin 16 => errApply (decode a) e) ?_ ?_ ?_ ?_
  · intro e _
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact labelOf_errApply a e
  · intro e1 _ e2 _ h
    exact errApply_eq_iff.mp h
  · intro W hW
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hW
    obtain ⟨e, he⟩ := labelOf_eq_iff.mp hW
    exact ⟨e, Finset.mem_univ e, he.symm⟩
  · intro e _
    rfl

theorem sum_fiber_one (a : Fin 2048) :
    (∑ W : Word15, if labelOf W = a then (1 : ℚ) else 0) = 16 := by
  rw [sum_fiber]
  simp

theorem sum_fiber_sign (a : Fin 2048) (c : Fin 15) :
    (∑ W : Word15, if labelOf W = a then signCoord W c else 0) = 14 * signCoord (decode a) c := by
  rw [sum_fiber]
  let s : ℚ := signCoord (decode a) c
  let e0 : Fin 16 := ⟨c.val + 1, by have := c.isLt; omega⟩
  have hterm : ∀ e : Fin 16, signCoord (errApply (decode a) e) c = if e = e0 then -s else s := by
    intro e
    simp only [signCoord]
    rw [coord_errApply]
    by_cases he : e.val = c.val + 1
    · have hee : e = e0 := by apply Fin.ext; simp [e0, he]
      rw [if_pos hee, if_pos he]
      show (if !coord (decode a) c then (1 : ℚ) else -1) = -(if coord (decode a) c then 1 else -1)
      cases coord (decode a) c <;> norm_num
    · have hee : e ≠ e0 := by intro h; apply he; rw [h]
      rw [if_neg hee, if_neg he]
      rfl
  simp only [hterm]
  have hsum : (∑ e : Fin 16, if e = e0 then (-s) else s) = 14 * s := by
    have h1 : (∑ e : Fin 16, if e = e0 then (-s) else s)
        = ∑ e : Fin 16, (s + if e = e0 then (-s - s) else 0) := by
      apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true, nsmul_eq_mul]
    ring
  rw [hsum]

/-- 纤维计数：`labelOf` 的每个纤维恰有 16 个元素。 -/
theorem card_fiber (a : Fin 2048) : Fintype.card {W : Word15 // labelOf W = a} = 16 := by
  have h := sum_fiber_one a
  have h2 : (∑ W : Word15, if labelOf W = a then (1 : ℚ) else 0)
      = (Fintype.card {W : Word15 // labelOf W = a} : ℚ) := by
    rw [Finset.sum_boole (p := fun W : Word15 => labelOf W = a) (s := Finset.univ)]
    rw [← Fintype.card_subtype]
  rw [h2] at h
  have hQ : ((Fintype.card {W : Word15 // labelOf W = a} : ℕ) : ℚ) = ((16 : ℕ) : ℚ) := by
    rw [h]; norm_num
  exact_mod_cast hQ

/-! ## 十一、Sync 桥：首坐标 -/

/-- SyncControl 的首坐标函数：坐标 1（0-based 0）的位异或「syndrome = 坐标 1 的列向量」。 -/
def firstCoord (W : Word15) : Bool := coord W 0 != decide (syn W = colVec 0)

lemma firstCoord_eq (W : Word15) :
    firstCoord W = (coord W 0 != decide (syn W = colVec 0)) := rfl

lemma colVec_zero_apply (i : Fin 4) : colVec 0 i = if i = 0 then 1 else 0 := by
  fin_cases i <;> decide

/-- 桥：纠错后的首坐标 = 原字首坐标异或「syndrome 等于坐标 1 的列向量」。 -/
theorem coord_decode_labelOf_zero (W : Word15) :
    coord (decode (labelOf W)) 0 = firstCoord W := by
  rw [decode_labelOf, correct]
  by_cases h : syn W = 0
  · rw [errIndex_of_syn_zero h, errApply_zero]
    have h0 : (0 : Fin 4 → ZMod 2) ≠ colVec 0 := (colVec_ne_zero 0).symm
    simp [firstCoord, h, h0]
  · have hne : syn W ≠ 0 := h
    rw [errIndex_of_syn_ne_zero hne, coord_errApply]
    have hiff : ((errCoord W).val + 1 = (0 : Fin 15).val + 1) ↔ errCoord W = 0 := by
      constructor
      · intro hh; apply Fin.ext; simp only [Fin.val_zero]; omega
      · intro hh; rw [hh]
    have hcol : syn W = colVec 0 ↔ errCoord W = 0 := by
      constructor
      · intro hs; exact (errCoord_eq hne).mpr hs.symm
      · intro he; rw [← colVec_errCoord hne, he]
    by_cases hc : errCoord W = 0
    · rw [if_pos (hiff.mpr hc)]
      have h2 : syn W = colVec 0 := hcol.mpr hc
      simp [firstCoord, h2]
    · rw [if_neg (fun hh => hc (hiff.mp hh))]
      have h2 : syn W ≠ colVec 0 := fun hs => hc (hcol.mp hs)
      simp [firstCoord, h2]

/-! ## 十二、全 1 字与标签取反（Sync 复位词/首坐标平衡用） -/

/-- 全 1 字 `2^15 - 1`（所有 15 个坐标均为 1）。 -/
def allOnes : Word15 := ⟨2 ^ 15 - 1, by norm_num⟩

lemma coord_allOnes (c : Fin 15) : coord allOnes c = true := by
  unfold coord allOnes
  rw [Nat.testBit_two_pow_sub_one]
  have hc : c.val < 15 := c.isLt
  simp [show 14 - c.val < 15 by omega]

lemma bits_allOnes : bits allOnes = fun _ => 1 := by
  funext c
  simp [bits, coord_allOnes, bitVal]

theorem syn_allOnes : syn allOnes = 0 := by
  funext i
  simp only [syn, bits_allOnes, synVec, Pi.one_apply, one_mul]
  fin_cases i <;> decide

theorem labelOf_allOnes : labelOf allOnes = 2047 := by
  rw [labelOf_eq_pack_correct, correct_eq_self_of_syn_zero syn_allOnes]
  apply Fin.ext
  have hpack : pack allOnes = ⟨packN 11 (fun _ : Fin 11 => (1 : ZMod 2)), by
      have := packN_lt 11 (fun _ : Fin 11 => (1 : ZMod 2))
      exact this⟩ := by
    apply Fin.ext
    show packN 11 (fun j : Fin 11 => bitVal (coord allOnes (dataCoord j))) = packN 11 (fun _ => 1)
    have hfun : (fun j : Fin 11 => bitVal (coord allOnes (dataCoord j))) = (fun _ : Fin 11 => (1 : ZMod 2)) := by
      funext j; simp [coord_allOnes, bitVal]
    rw [hfun]
  rw [hpack]
  show packN 11 (fun _ : Fin 11 => (1 : ZMod 2)) = 2047
  rw [packN_const_one]
  norm_num

theorem decode_allOnes : decode 2047 = allOnes := by
  rw [← labelOf_allOnes, decode_labelOf, correct_eq_self_of_syn_zero syn_allOnes]

theorem decode_labelOf_allOnes : decode (labelOf allOnes) = allOnes := by
  rw [decode_labelOf_of_syn_zero syn_allOnes]

theorem coord_decode_labelOf_allOnes : coord (decode (labelOf allOnes)) 0 = true := by
  rw [decode_labelOf_allOnes]
  exact coord_allOnes 0

/-- 标签按位取反：`a ↦ a ⊕ 2047`（11 位全取反）。 -/
def flipLabel (a : Fin 2048) : Fin 2048 :=
  ⟨a.val ^^^ 2047, Nat.xor_lt_two_pow (n := 11) a.isLt (by norm_num)⟩

lemma testBit_flipLabel (a : Fin 2048) (j : Fin 11) :
    (flipLabel a).val.testBit j.val = !(a.val.testBit j.val) := by
  simp only [flipLabel]
  change (a.val ^^^ (2 ^ 11 - 1)).testBit j.val = !(a.val.testBit j.val)
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  have hj : j.val < 11 := j.isLt
  simp [hj]

lemma infoBit_flipLabel (a : Fin 2048) (j : Fin 11) :
    infoBit (flipLabel a) j = infoBit a j + 1 := by
  unfold infoBit
  rw [testBit_flipLabel, bitVal_not]

lemma parityBit_flipLabel (a : Fin 2048) (i : Fin 4) :
    parityBit (flipLabel a) i = parityBit a i + 1 := by
  simp only [parityBit, infoBit_flipLabel, add_mul, Finset.sum_add_distrib, one_mul]
  rw [dataColVec_sum i]

lemma decodeBits_flipLabel (a : Fin 2048) :
    decodeBits (flipLabel a) = decodeBits a + fun _ => 1 := by
  funext c
  have hc : c ∈ Finset.univ.image dataCoord ∪ Finset.univ.image parityCoord := by
    rw [data_union_parity]
    exact Finset.mem_univ c
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hc
  rcases hc with ⟨j, _, rfl⟩ | ⟨i, _, rfl⟩
  · simp only [decodeBits_data, infoBit_flipLabel, Pi.add_apply, Pi.one_apply]
  · simp only [decodeBits_parity, parityBit_flipLabel, Pi.add_apply, Pi.one_apply]

lemma coord_decode_flipLabel (a : Fin 2048) (c : Fin 15) :
    coord (decode (flipLabel a)) c = !coord (decode a) c := by
  change labelBit (flipLabel a) c = !labelBit a c
  rw [labelBit_eq, labelBit_eq, decodeBits_flipLabel]
  simp only [Pi.add_apply, Pi.one_apply]
  exact decide_add_one_eq_one _

lemma labelBit_flipLabel (a : Fin 2048) (c : Fin 15) :
    labelBit (flipLabel a) c = !labelBit a c :=
  coord_decode_flipLabel a c

lemma flipLabel_invol (a : Fin 2048) : flipLabel (flipLabel a) = a := by
  apply Fin.ext
  simp only [flipLabel]
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

lemma flipLabel_ne (a : Fin 2048) : flipLabel a ≠ a := by
  intro h
  have hb : (flipLabel a).val.testBit 0 = !(a.val.testBit 0) := by
    simpa using testBit_flipLabel a ⟨0, by decide⟩
  rw [h] at hb
  cases a.val.testBit 0 <;> simp at hb

theorem coord_decode_flipLabel_zero (a : Fin 2048) :
    coord (decode (flipLabel a)) 0 = !coord (decode a) 0 :=
  coord_decode_flipLabel a 0

/-! ## 十三、单坐标符号和：`∑ W signCoord W c = 0` 与 `sum_sign_decode` -/

/-- 翻转字 `W` 的坐标 `c` 的位（整数异或 `2^(14 - c.val)`）。 -/
def flipCoord (c : Fin 15) (W : Word15) : Word15 :=
  ⟨W.val ^^^ 2 ^ (14 - c.val), Nat.xor_lt_two_pow W.isLt (by
    apply Nat.pow_lt_pow_right (by norm_num : 1 < 2)
    have := c.isLt
    omega)⟩

lemma coord_flipCoord_self (c : Fin 15) (W : Word15) :
    coord (flipCoord c W) c = !coord W c := by
  unfold flipCoord coord
  change (W.val ^^^ 2 ^ (14 - c.val)).testBit (14 - c.val) = !(W.val.testBit (14 - c.val))
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  simp

lemma coord_flipCoord_of_ne (c : Fin 15) (W : Word15) {c' : Fin 15} (h : c' ≠ c) :
    coord (flipCoord c W) c' = coord W c' := by
  unfold flipCoord coord
  change (W.val ^^^ 2 ^ (14 - c.val)).testBit (14 - c'.val) = W.val.testBit (14 - c'.val)
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  have hne : 14 - c.val ≠ 14 - c'.val := by
    have h1 : c.val ≠ c'.val := fun hh => h (Fin.ext hh.symm)
    have h2 : c.val < 15 := c.isLt
    have h3 : c'.val < 15 := c'.isLt
    omega
  simp [hne]

lemma flipCoord_invol (c : Fin 15) (W : Word15) : flipCoord c (flipCoord c W) = W := by
  apply coord_ext
  intro c'
  by_cases h : c' = c
  · subst h
    rw [coord_flipCoord_self, coord_flipCoord_self]
    simp
  · rw [coord_flipCoord_of_ne c _ h, coord_flipCoord_of_ne c _ h]

lemma flipCoord_ne (c : Fin 15) (W : Word15) : flipCoord c W ≠ W := by
  intro h
  have hc := congrArg (fun W : Word15 => coord W c) h
  rw [coord_flipCoord_self] at hc
  cases coord W c <;> simp at hc

/-- 翻转一个坐标是 `Word15` 上的对合。 -/
def flipCoordEquiv (c : Fin 15) : Word15 ≃ Word15 where
  toFun := flipCoord c
  invFun := flipCoord c
  left_inv := flipCoord_invol c
  right_inv := flipCoord_invol c

lemma signCoord_flipCoord (c : Fin 15) (W : Word15) :
    signCoord (flipCoord c W) c = - signCoord W c := by
  simp only [signCoord, coord_flipCoord_self]
  cases coord W c <;> norm_num

/-- 任一坐标的 ±1 符号在全部 15 位字上求和为零（翻转该坐标的位给出配对）。 -/
lemma sum_signCoord_zero (c : Fin 15) : (∑ W : Word15, signCoord W c) = 0 := by
  have h1 : (∑ W : Word15, signCoord (flipCoord c W) c) = ∑ W : Word15, signCoord W c :=
    Equiv.sum_comp (flipCoordEquiv c) (fun W => signCoord W c)
  have h2 : (∑ W : Word15, signCoord (flipCoord c W) c) = - ∑ W : Word15, signCoord W c := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro W _
    exact signCoord_flipCoord c W
  have h3 : (∑ W : Word15, signCoord W c) = - ∑ W : Word15, signCoord W c :=
    h1.symm.trans h2
  have h4 : (∑ W : Word15, signCoord W c) + (∑ W : Word15, signCoord W c) = 0 := by
    nth_rewrite 1 [h3]
    ring
  have h5 : (2 : ℚ) * (∑ W : Word15, signCoord W c) = 0 := by
    rw [two_mul]
    exact h4
  exact (mul_eq_zero.mp h5).resolve_left (by norm_num)

/-- 每个纤维内的符号和按 `sum_fiber_sign` 求和，得到全体字上的符号和。 -/
lemma sum_sign_fiber (c : Fin 15) :
    (∑ a : Fin 2048, ∑ W : Word15, if labelOf W = a then signCoord W c else 0)
      = ∑ W : Word15, signCoord W c := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro W _
  rw [Finset.sum_eq_single (labelOf W)]
  · simp
  · intro b _ hb
    have hne : labelOf W ≠ b := fun h => hb h.symm
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ (labelOf W)) h

/-- 全体 2048 个标签上，任一坐标的码字符号之和为零。 -/
theorem sum_sign_decode (c : Fin 15) :
    (∑ a : Fin 2048, signCoord (decode a) c) = 0 := by
  have hzero : (∑ W : Word15, signCoord W c) = 0 := sum_signCoord_zero c
  have h1 : (∑ W : Word15, signCoord W c) = ∑ a : Fin 2048, (14 * signCoord (decode a) c) := by
    rw [← sum_sign_fiber c]
    apply Finset.sum_congr rfl
    intro a _
    exact sum_fiber_sign a c
  rw [hzero, ← Finset.mul_sum] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_left (by norm_num)

end MathlibEnv.V6R22
