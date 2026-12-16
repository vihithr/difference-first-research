/-
# MathlibEnv.V6.LatinRepair

题 D4（`plan_v6/17_V6_联合题书.md` §D4）：**奇数阶不存在统一常数间隙**。

构造（`N` 为合数、`m ∣ N`、`1 < m < N`，取 `H = m·Z_N = {x : m ∣ x.val}`）：
在 `Z_N` 的循环表 `f(a,b) = a + b` 上，**只在 `H` 的列里交换行 `0` 与 `m` 的输出**。
未动行都是平移；`0`、`m` 两行在 `H` 的列上取值仍落在 `H`（`H` 是子群），故仍是拉丁表。

本文件机检：

* `alterLatin`：上述拉丁表（`MathlibEnv.V5.Latin` 结构）；
* `d4_p_lower`：未动行给出 `(N-2)^4 ≤ commCount`，故 `p ≥ (1-2/N)^4 ≥ 1-8/N`；
* `d4_not_group_isotope`：`Δ_{0,1}` 与 `Δ_{2,1}` 不交换，故 `commCount < N^4`，
  由 `MathlibEnv.V5.comm_iff_abelian_isotope` 得不是任何交换群同位表；
* `d4_odd_no_uniform_gap`：对任意 `c < 1`，取 `N = 3m`（`m` 充分大的奇数）使 `p > c`，
  故奇数阶不存在统一严格小于 1 的上界。

本文件不含占位证明，也不使用非安全特性。
-/
import MathlibEnv.V6.Core

open Finset
open scoped BigOperators
open Fin.CommRing

namespace MathlibEnv.V6

open MathlibEnv.V5

/-! ## 1. 子群 `H = m·Z_N` 的成员判定与基本封闭性 -/

section MemH

variable {N m : ℕ} [NeZero N]

/-- `H = m·Z_N` 的成员判定：以 `Nat` 代表元看是否被 `m` 整除。 -/
def memH (m : ℕ) (x : Fin N) : Prop := m ∣ x.val

/-- `0 ∈ H`。 -/
theorem memH_zero (m : ℕ) : memH (N := N) m 0 := by
  simp [memH]

/-- 以 `Nat` 代表元写出的自然数嵌入：`(m : Fin N).val = m`（当 `m < N`）。 -/
theorem val_natCast_of_lt (hm : m < N) : ((m : Fin N)).val = m := by
  rw [Fin.val_natCast, Nat.mod_eq_of_lt hm]

/-- `(1 : Fin N).val = 1`（当 `1 < N`）。 -/
theorem one_val (hN1 : 1 < N) : ((1 : Fin N)).val = 1 := by
  simp [Nat.mod_eq_of_lt hN1]

/-- `H` 对 `+m` 封闭（且反射封闭）：`m ∣ (x+m).val ↔ m ∣ x.val`。 -/
theorem memH_add (hmN : m ∣ N) (hm : m < N) (x : Fin N) :
    memH m (x + (m : Fin N)) ↔ memH m x := by
  unfold memH
  rw [Nat.dvd_iff_mod_eq_zero, Fin.val_add, val_natCast_of_lt hm,
    Nat.mod_mod_of_dvd _ hmN, Nat.add_mod_right]
  exact (Nat.dvd_iff_mod_eq_zero).symm

/-- `H` 对 `-m` 封闭（且反射封闭）：`m ∣ (x-m).val ↔ m ∣ x.val`。 -/
theorem memH_sub (hmN : m ∣ N) (hm : m < N) (x : Fin N) :
    memH m (x - (m : Fin N)) ↔ memH m x := by
  have hNm : m ∣ N - m := Nat.dvd_sub hmN (dvd_refl m)
  unfold memH
  rw [Nat.dvd_iff_mod_eq_zero, Fin.val_sub, val_natCast_of_lt hm,
    Nat.mod_mod_of_dvd _ hmN, Nat.add_mod, Nat.mod_eq_zero_of_dvd hNm,
    Nat.zero_add, Nat.mod_mod]
  exact (Nat.dvd_iff_mod_eq_zero).symm

/-- `(m : Fin N) ≠ 0`（当 `0 < m < N`）。 -/
theorem natCast_ne_zero (hm : 0 < m) (hmNlt : m < N) : ((m : Fin N)) ≠ 0 := by
  intro h
  have h1 : ((m : Fin N)).val = (0 : Fin N).val := by rw [h]
  rw [val_natCast_of_lt hmNlt, Fin.val_zero] at h1
  omega

/-- `-1 ∉ H`（当 `m ∣ N` 且 `1 < m`）：否则 `m ∣ N-1`，从而 `m ∣ 1`。 -/
theorem not_memH_neg_one (hmN : m ∣ N) (hm1 : 1 < m) (hN1 : 1 < N) :
    ¬ memH (N := N) m (-1) := by
  have h1val : ((1 : Fin N)).val = 1 := by
    simp [Nat.mod_eq_of_lt hN1]
  have h1ne : ((1 : Fin N)) ≠ 0 := by
    intro h
    have h' : ((1 : Fin N)).val = ((0 : Fin N)).val := by rw [h]
    rw [h1val, Fin.val_zero] at h'
    omega
  have hneg1 : ((-1 : Fin N)).val = N - 1 := by
    rw [Fin.val_neg, ite_eq_right h1ne, h1val]
  unfold memH
  rw [hneg1]
  intro hdvd
  have h1 : m ∣ 1 := by
    have hsub : m ∣ N - (N - 1) := Nat.dvd_sub hmN hdvd
    have hNsub : N - (N - 1) = 1 := by omega
    rwa [hNsub] at hsub
  have := Nat.le_of_dvd (by omega) h1
  omega

end MemH

/-! ## 2. 两个「部分平移」置换 `σ`、`τ` -/

section Perms

variable {N m : ℕ} [NeZero N]

/-- `Equiv.addLeft a` 的作用：`x ↦ a + x`。 -/
theorem addLeft_apply {N : ℕ} [NeZero N] (a x : Fin N) : Equiv.addLeft a x = a + x := rfl

/-- `σ`：在 `H` 上平移 `+m`，其余不动（即行 `0` 的置换）。 -/
def sigma (m : ℕ) (hmN : m ∣ N) (hmNlt : m < N) : Equiv.Perm (Fin N) where
  toFun x := if m ∣ x.val then x + (m : Fin N) else x
  invFun x := if m ∣ x.val then x - (m : Fin N) else x
  left_inv x := by
    dsimp only
    by_cases hx : m ∣ x.val
    · have hy : m ∣ (x + (m : Fin N)).val := (memH_add hmN hmNlt x).mpr hx
      rw [ite_eq_left hx, ite_eq_left hy]
      ring
    · rw [ite_eq_right hx, ite_eq_right hx]
  right_inv x := by
    dsimp only
    by_cases hx : m ∣ x.val
    · have hy : m ∣ (x - (m : Fin N)).val := (memH_sub hmN hmNlt x).mpr hx
      rw [ite_eq_left hx, ite_eq_left hy]
      ring
    · rw [ite_eq_right hx, ite_eq_right hx]

/-- `τ`：在 `H` 上不动、在 `H` 外平移 `+m`（即行 `m` 的置换）。 -/
def tau (m : ℕ) (hmN : m ∣ N) (hmNlt : m < N) : Equiv.Perm (Fin N) where
  toFun x := if m ∣ x.val then x else x + (m : Fin N)
  invFun x := if m ∣ x.val then x else x - (m : Fin N)
  left_inv x := by
    dsimp only
    by_cases hx : m ∣ x.val
    · rw [ite_eq_left hx, ite_eq_left hx]
    · have hneg : ¬ m ∣ (x + (m : Fin N)).val :=
        fun h => hx ((memH_add hmN hmNlt x).mp h)
      rw [ite_eq_right hx, ite_eq_right hneg]
      ring
  right_inv x := by
    dsimp only
    by_cases hx : m ∣ x.val
    · rw [ite_eq_left hx, ite_eq_left hx]
    · have hneg : ¬ m ∣ (x - (m : Fin N)).val :=
        fun h => hx ((memH_sub hmN hmNlt x).mp h)
      rw [ite_eq_right hx, ite_eq_right hneg]
      ring

@[simp] theorem sigma_apply (m : ℕ) (hmN : m ∣ N) (hmNlt : m < N) (x : Fin N) :
    sigma m hmN hmNlt x = if m ∣ x.val then x + (m : Fin N) else x := rfl

@[simp] theorem tau_apply (m : ℕ) (hmN : m ∣ N) (hmNlt : m < N) (x : Fin N) :
    tau m hmN hmNlt x = if m ∣ x.val then x else x + (m : Fin N) := rfl

@[simp] theorem sigma_symm_apply (m : ℕ) (hmN : m ∣ N) (hmNlt : m < N) (x : Fin N) :
    (sigma m hmN hmNlt).symm x = if m ∣ x.val then x - (m : Fin N) else x := rfl

@[simp] theorem tau_symm_apply (m : ℕ) (hmN : m ∣ N) (hmNlt : m < N) (x : Fin N) :
    (tau m hmN hmNlt).symm x = if m ∣ x.val then x else x - (m : Fin N) := rfl

end Perms

/-! ## 3. 拉丁表：只在 `H` 的列交换行 `0` 与 `m` 的输出 -/

section Latin

variable {N m : ℕ} [NeZero N]

/-- 行置换：普通行是平移 `a + ·`；行 `0` 是 `σ`、行 `m` 是 `τ`。 -/
def rowFun (N m : ℕ) [NeZero N] (hmN : m ∣ N) (hm : 0 < m) (hmNlt : m < N) (a : Fin N) :
    Equiv.Perm (Fin N) :=
  if a = 0 then sigma m hmN hmNlt
  else if a = (m : Fin N) then tau m hmN hmNlt
  else Equiv.addLeft a

/-- 行 `0` 的置换是 `σ`。 -/
theorem rowFun_zero (hmN : m ∣ N) (hm : 0 < m) (hmNlt : m < N) :
    rowFun N m hmN hm hmNlt 0 = sigma m hmN hmNlt := by
  simp [rowFun]

/-- 行 `m` 的置换是 `τ`。 -/
theorem rowFun_m (hmN : m ∣ N) (hm : 0 < m) (hmNlt : m < N) :
    rowFun N m hmN hm hmNlt (m : Fin N) = tau m hmN hmNlt := by
  have h0 : ((m : Fin N)) ≠ 0 := natCast_ne_zero hm hmNlt
  simp [rowFun, h0]

/-- 普通行是平移 `a + ·`。 -/
theorem rowFun_normal (hmN : m ∣ N) (hm : 0 < m) (hmNlt : m < N) {a : Fin N}
    (ha0 : a ≠ 0) (ham : a ≠ (m : Fin N)) (b : Fin N) :
    rowFun N m hmN hm hmNlt a b = a + b := by
  simp [rowFun, ha0, ham]

/-- D4 的拉丁表：`f(a,b) = a + b`（行列为普通行时），只在 `H` 的列交换行 `0`、`m` 的输出。 -/
noncomputable def alterLatin (N m : ℕ) [NeZero N] (hmN : m ∣ N) (hm : 0 < m)
    (hmNlt : m < N) : Latin N where
  row := rowFun N m hmN hm hmNlt
  col := by
    intro b
    have h0m : (0 : Fin N) ≠ (m : Fin N) := fun h => natCast_ne_zero hm hmNlt h.symm
    by_cases hb : m ∣ b.val
    · -- 列 `b`（`b ∈ H`）= 平移 `b + ·` 复合交换 `0` 与 `m`
      have hfun : (fun a => rowFun N m hmN hm hmNlt a b)
          = fun a => (Equiv.addLeft b * Equiv.swap (0 : Fin N) (m : Fin N)) a := by
        funext a
        by_cases ha0 : a = 0
        · subst ha0
          rw [rowFun_zero, sigma_apply, ite_eq_left hb]
          simp [Equiv.Perm.mul_apply, h0m]
        · by_cases ham : a = (m : Fin N)
          · subst ham
            rw [rowFun_m, tau_apply, ite_eq_left hb]
            simp [Equiv.Perm.mul_apply, h0m]
          · rw [rowFun_normal hmN hm hmNlt ha0 ham]
            simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ha0 ham, add_comm]
      rw [hfun]
      exact (Equiv.addLeft b * Equiv.swap (0 : Fin N) (m : Fin N)).bijective
    · -- 列 `b`（`b ∉ H`）= 纯平移
      have hfun : (fun a => rowFun N m hmN hm hmNlt a b) = fun a => Equiv.addLeft b a := by
        funext a
        by_cases ha0 : a = 0
        · subst ha0
          rw [rowFun_zero, sigma_apply, ite_eq_right hb]
          simp [addLeft_apply]
        · by_cases ham : a = (m : Fin N)
          · subst ham
            rw [rowFun_m, tau_apply, ite_eq_right hb]
            simp [addLeft_apply]
          · rw [rowFun_normal hmN hm hmNlt ha0 ham]
            simp [addLeft_apply, add_comm]
      rw [hfun]
      exact (Equiv.addLeft b).bijective

/-- 行 `0` 的作用。 -/
@[simp] theorem alterLatin_row_zero (hmN : m ∣ N) (hm : 0 < m) (hmNlt : m < N) (x : Fin N) :
    (alterLatin N m hmN hm hmNlt).row 0 x = if m ∣ x.val then x + (m : Fin N) else x := by
  show (rowFun N m hmN hm hmNlt 0) x = _
  rw [rowFun_zero, sigma_apply]

/-- 行 `m` 的作用。 -/
@[simp] theorem alterLatin_row_m (hmN : m ∣ N) (hm : 0 < m) (hmNlt : m < N) (x : Fin N) :
    (alterLatin N m hmN hm hmNlt).row (m : Fin N) x =
      if m ∣ x.val then x else x + (m : Fin N) := by
  show (rowFun N m hmN hm hmNlt (m : Fin N)) x = _
  rw [rowFun_m, tau_apply]

/-- 普通行 `a`（`a ≠ 0, m`）是平移 `a + ·`。 -/
@[simp] theorem alterLatin_row_normal (hmN : m ∣ N) (hm : 0 < m) (hmNlt : m < N) {a : Fin N}
    (ha0 : a ≠ 0) (ham : a ≠ (m : Fin N)) (x : Fin N) :
    (alterLatin N m hmN hm hmNlt).row a x = a + x := by
  show (rowFun N m hmN hm hmNlt a) x = _
  rw [rowFun_normal hmN hm hmNlt ha0 ham]

end Latin

/-! ## 4. 相对置换：普通行之间是平移；平移两两交换 -/

section Delta

variable {N m : ℕ} [NeZero N]

/-- 普通行作为置换等于平移 `a + ·`。 -/
theorem alterLatin_row_eq_addLeft (hmN : m ∣ N) (hm : 0 < m) (hmNlt : m < N) {a : Fin N}
    (ha0 : a ≠ 0) (ham : a ≠ (m : Fin N)) :
    (alterLatin N m hmN hm hmNlt).row a = Equiv.addLeft a := by
  refine Equiv.ext (fun x => ?_)
  rw [alterLatin_row_normal hmN hm hmNlt ha0 ham, addLeft_apply]

/-- 平移的逆仍是平移：`(addLeft b)⁻¹ = addLeft (-b)`。 -/
theorem addLeft_inv {N : ℕ} [NeZero N] (b : Fin N) :
    (Equiv.addLeft b)⁻¹ = Equiv.addLeft (-b) := by
  have h : Equiv.addLeft b * Equiv.addLeft (-b) = 1 := by
    rw [← Equiv.addLeft_add, add_neg_cancel]
    exact Equiv.addLeft_zero
  exact (eq_inv_of_mul_eq_one_right h).symm

/-- 平移两两交换。 -/
theorem commute_addLeft {N : ℕ} [NeZero N] (x y : Fin N) :
    Commute (Equiv.addLeft x) (Equiv.addLeft y) := by
  rw [commute_iff_eq, ← Equiv.addLeft_add, ← Equiv.addLeft_add, add_comm]

/-- 普通行之间的相对置换是平移 `a - b`。 -/
theorem delta_normal (hmN : m ∣ N) (hm : 0 < m) (hmNlt : m < N) {a b : Fin N}
    (ha0 : a ≠ 0) (ham : a ≠ (m : Fin N)) (hb0 : b ≠ 0) (hbm : b ≠ (m : Fin N)) :
    (alterLatin N m hmN hm hmNlt).delta a b = Equiv.addLeft (a - b) := by
  rw [Latin.delta, alterLatin_row_eq_addLeft hmN hm hmNlt ha0 ham,
    alterLatin_row_eq_addLeft hmN hm hmNlt hb0 hbm, addLeft_inv, ← Equiv.addLeft_add,
    ← sub_eq_add_neg]

end Delta

/-! ## 5. `p` 的下界：未动行给出 `(N-2)^4 ≤ commCount` -/

section Lower

variable {N m : ℕ} [NeZero N]

/-- 去掉行 `0`、`m` 后的行数：`N-2`。 -/
theorem card_erase_rows (hm : 0 < m) (hmNlt : m < N) :
    ((Finset.univ.erase (0 : Fin N)).erase (m : Fin N)).card = N - 2 := by
  have h0mem : (0 : Fin N) ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
  have hmmem : ((m : Fin N)) ∈ (Finset.univ.erase (0 : Fin N)) := by
    rw [Finset.mem_erase]
    exact ⟨fun h => natCast_ne_zero hm hmNlt h, Finset.mem_univ _⟩
  rw [Finset.card_erase_of_mem hmmem, Finset.card_erase_of_mem h0mem, Finset.card_univ,
    Fintype.card_fin]
  omega

/-- D4 的计数下界：未动行（`N-2` 个）的任意四元组都交换。 -/
theorem commCount_ge_normal_four (hmN : m ∣ N) (hm : 0 < m) (hmNlt : m < N) :
    (N - 2) ^ 4 ≤ MathlibEnv.V5.commCount (alterLatin N m hmN hm hmNlt) := by
  classical
  set Zf : Finset (Fin N) := (Finset.univ.erase (0 : Fin N)).erase (m : Fin N) with hZf
  have hZcard : Zf.card = N - 2 := card_erase_rows hm hmNlt
  set Qz : Finset (Fin N × Fin N × Fin N × Fin N) :=
    Zf.product (Zf.product (Zf.product Zf)) with hQz
  have hQzcard : Qz.card = (N - 2) ^ 4 := by
    rw [hQz]
    simp [Finset.card_product]
    rw [hZcard]
    ring
  have hsub : Qz ⊆ Finset.univ.filter (fun q : Fin N × Fin N × Fin N × Fin N =>
      (alterLatin N m hmN hm hmNlt).delta q.1 q.2.1 *
          (alterLatin N m hmN hm hmNlt).delta q.2.2.1 q.2.2.2 =
        (alterLatin N m hmN hm hmNlt).delta q.2.2.1 q.2.2.2 *
          (alterLatin N m hmN hm hmNlt).delta q.1 q.2.1) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hQz] at hq
    have h1 := Finset.mem_product.mp hq
    obtain ⟨ha, hq2⟩ := h1
    have h2 := Finset.mem_product.mp hq2
    obtain ⟨hb, hq3⟩ := h2
    have h3 := Finset.mem_product.mp hq3
    obtain ⟨hc, hd⟩ := h3
    have get : ∀ {x : Fin N}, x ∈ Zf → x ≠ 0 ∧ x ≠ (m : Fin N) := by
      intro x hx
      rw [hZf, Finset.mem_erase, Finset.mem_erase] at hx
      obtain ⟨hxm, hx0, -⟩ := hx
      exact ⟨hx0, hxm⟩
    obtain ⟨ha0, ham⟩ := get ha
    obtain ⟨hb0, hbm⟩ := get hb
    obtain ⟨hc0, hcm⟩ := get hc
    obtain ⟨hd0, hdm⟩ := get hd
    rw [delta_normal hmN hm hmNlt ha0 ham hb0 hbm,
      delta_normal hmN hm hmNlt hc0 hcm hd0 hdm, ← Equiv.addLeft_add, ← Equiv.addLeft_add,
      add_comm]
  have hle := Finset.card_le_card hsub
  rw [hQzcard] at hle
  rw [← MathlibEnv.Kiro.commCount_eq_card_filter (alterLatin N m hmN hm hmNlt)] at hle
  exact hle

end Lower

/-! ## 6. `p ≥ (1-2/N)^4 ≥ 1-8/N` -/

section PLower

variable {N m : ℕ} [NeZero N]

/-- D4 的概率下界：`p = commCount/N^4 ≥ (1-2/N)^4 ≥ 1-8/N`。 -/
theorem d4_p_lower (hmN : m ∣ N) (hm : 0 < m) (hmNlt : m < N) (hN2 : 2 ≤ N) :
    (1 - 2 / (N : ℚ)) ^ 4 ≤
        (MathlibEnv.V5.commCount (alterLatin N m hmN hm hmNlt) : ℚ) / (N : ℚ) ^ 4 ∧
      (1 - 8 / (N : ℚ)) ≤
        (MathlibEnv.V5.commCount (alterLatin N m hmN hm hmNlt) : ℚ) / (N : ℚ) ^ 4 := by
  have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (by omega : 0 < N)
  have hN4 : (0 : ℚ) < (N : ℚ) ^ 4 := pow_pos hNpos 4
  have hcount := commCount_ge_normal_four hmN hm hmNlt
  have hcast : (((N - 2 : ℕ) : ℚ)) ^ 4 ≤
      (MathlibEnv.V5.commCount (alterLatin N m hmN hm hmNlt) : ℚ) := by
    exact_mod_cast hcount
  have hbase : (((N - 2 : ℕ) : ℚ)) / (N : ℚ) = 1 - 2 / (N : ℚ) := by
    rw [Nat.cast_sub hN2]
    field_simp
    ring
  have hq1 : (1 - 2 / (N : ℚ)) ^ 4 ≤
      (MathlibEnv.V5.commCount (alterLatin N m hmN hm hmNlt) : ℚ) / (N : ℚ) ^ 4 := by
    calc (1 - 2 / (N : ℚ)) ^ 4
        = ((((N - 2 : ℕ) : ℚ)) / (N : ℚ)) ^ 4 := by rw [hbase]
      _ = (((N - 2 : ℕ) : ℚ)) ^ 4 / (N : ℚ) ^ 4 := div_pow _ _ _
      _ ≤ (MathlibEnv.V5.commCount (alterLatin N m hmN hm hmNlt) : ℚ) / (N : ℚ) ^ 4 :=
        div_le_div_of_nonneg_right hcast (le_of_lt hN4)
  refine ⟨hq1, ?_⟩
  have hbern : 1 - 8 / (N : ℚ) ≤ (1 - 2 / (N : ℚ)) ^ 4 := by
    set x : ℚ := 2 / (N : ℚ) with hx
    have h4x : 4 * x = 8 / (N : ℚ) := by
      rw [hx]
      field_simp
      ring
    have hs1 : (0 : ℚ) ≤ x ^ 2 := sq_nonneg x
    have hs2 : (0 : ℚ) ≤ (x - 2) ^ 2 := sq_nonneg (x - 2)
    nlinarith [hs1, hs2, h4x]
  exact le_trans hbern hq1

end PLower

/-! ## 7. 不是任何交换群同位表：`Δ_{0,1}` 与 `Δ_{2,1}` 不交换 -/

section NotIsotope

variable {N m : ℕ} [NeZero N]

/-- `(1 : Fin N) ≠ 0`（当 `1 < N`）。 -/
theorem one_ne_zero_fin (hN1 : 1 < N) : ((1 : Fin N)) ≠ 0 := by
  intro h
  have hv : ((1 : Fin N)).val = ((0 : Fin N)).val := by rw [h]
  rw [one_val hN1, Fin.val_zero] at hv
  omega

/-- `(1 : Fin N) ≠ (m : Fin N)`（当 `1 < m < N`）。 -/
theorem one_ne_m (hm1 : 1 < m) (hmNlt : m < N) : ((1 : Fin N)) ≠ (m : Fin N) := by
  intro h
  have hv : ((1 : Fin N)).val = ((m : Fin N)).val := by rw [h]
  rw [one_val (by omega), val_natCast_of_lt hmNlt] at hv
  omega

/-- `(2 : Fin N) ≠ 0`（当 `2 < N`）。 -/
theorem two_ne_zero_fin (hN2 : 2 < N) : ((2 : Fin N)) ≠ 0 := by
  have h2val : ((2 : Fin N)).val = 2 := by simp [Nat.mod_eq_of_lt hN2]
  intro h
  have hv : ((2 : Fin N)).val = ((0 : Fin N)).val := by rw [h]
  rw [h2val, Fin.val_zero] at hv
  omega

/-- `(2 : Fin N) ≠ (m : Fin N)`（当 `2 < m < N`）。 -/
theorem two_ne_m (hm2 : 2 < m) (hmNlt : m < N) : ((2 : Fin N)) ≠ (m : Fin N) := by
  have h2val : ((2 : Fin N)).val = 2 := by simp [Nat.mod_eq_of_lt (by omega : 2 < N)]
  intro h
  have hv : ((2 : Fin N)).val = ((m : Fin N)).val := by rw [h]
  rw [h2val, val_natCast_of_lt hmNlt] at hv
  omega

/-- 求值：`Δ_{0,1}(0) = -1`。 -/
theorem eval_delta01_zero (hmN : m ∣ N) (hm : 0 < m) (hmNlt : m < N) (hm3 : 3 ≤ m) :
    (alterLatin N m hmN hm hmNlt).delta 0 1 0 = -1 := by
  have hN1 : 1 < N := by omega
  have hnot : ¬ m ∣ ((-1 : Fin N)).val := not_memH_neg_one hmN (by omega) hN1
  rw [Latin.delta, Equiv.Perm.mul_apply, alterLatin_row_zero hmN hm hmNlt,
    alterLatin_row_eq_addLeft hmN hm hmNlt (one_ne_zero_fin hN1) (one_ne_m (by omega) hmNlt),
    addLeft_inv, addLeft_apply, add_zero]
  rw [ite_eq_right hnot]

/-- 求值：`Δ_{0,1}(1) = m`。 -/
theorem eval_delta01_one (hmN : m ∣ N) (hm : 0 < m) (hmNlt : m < N) (hm3 : 3 ≤ m) :
    (alterLatin N m hmN hm hmNlt).delta 0 1 1 = (m : Fin N) := by
  have hN1 : 1 < N := by omega
  have h0 : m ∣ ((0 : Fin N)).val := by
    rw [Fin.val_zero]
    exact dvd_zero m
  rw [Latin.delta, Equiv.Perm.mul_apply, alterLatin_row_zero hmN hm hmNlt,
    alterLatin_row_eq_addLeft hmN hm hmNlt (one_ne_zero_fin hN1) (one_ne_m (by omega) hmNlt),
    addLeft_inv, addLeft_apply, neg_add_cancel]
  rw [ite_eq_left h0, zero_add]

/-- 求值：`Δ_{2,1}(0) = 1`。 -/
theorem eval_delta21_zero (hmN : m ∣ N) (hm : 0 < m) (hmNlt : m < N) (hm3 : 3 ≤ m) :
    (alterLatin N m hmN hm hmNlt).delta 2 1 0 = 1 := by
  have hN1 : 1 < N := by omega
  rw [delta_normal hmN hm hmNlt (two_ne_zero_fin (by omega)) (two_ne_m (by omega) hmNlt)
      (one_ne_zero_fin hN1) (one_ne_m (by omega) hmNlt), addLeft_apply]
  have h21 : ((2 : Fin N)) - 1 = 1 := by ring
  rw [h21, add_zero]

/-- 求值：`Δ_{2,1}(-1) = 0`。 -/
theorem eval_delta21_neg_one (hmN : m ∣ N) (hm : 0 < m) (hmNlt : m < N) (hm3 : 3 ≤ m) :
    (alterLatin N m hmN hm hmNlt).delta 2 1 (-1) = 0 := by
  have hN1 : 1 < N := by omega
  rw [delta_normal hmN hm hmNlt (two_ne_zero_fin (by omega)) (two_ne_m (by omega) hmNlt)
      (one_ne_zero_fin hN1) (one_ne_m (by omega) hmNlt), addLeft_apply]
  have h21 : ((2 : Fin N)) - 1 = 1 := by ring
  rw [h21, add_neg_cancel]

/-- D4：该表不是任何交换群表的同位（否则全部相对置换交换，与 `Δ_{0,1}`、`Δ_{2,1}` 的
非交换性矛盾）。 -/
theorem d4_not_group_isotope (hmN : m ∣ N) (hm : 0 < m) (hmNlt : m < N) (hm3 : 3 ≤ m) :
    ¬ MathlibEnv.V5.IsAbelianIsotope (alterLatin N m hmN hm hmNlt) := by
  intro hiso
  have hNpos : 0 < N := by omega
  have hcomm : MathlibEnv.V5.commCount (alterLatin N m hmN hm hmNlt) = N ^ 4 :=
    (MathlibEnv.V5.comm_iff_abelian_isotope hNpos (alterLatin N m hmN hm hmNlt)).mpr hiso
  have hall := (MathlibEnv.V5.commCount_eq_total_iff (alterLatin N m hmN hm hmNlt)).mp hcomm
    0 1 2 1
  have h0 := congrArg (fun p : Equiv.Perm (Fin N) => p (0 : Fin N)) hall
  simp only [Equiv.Perm.mul_apply] at h0
  rw [eval_delta21_zero hmN hm hmNlt hm3, eval_delta01_one hmN hm hmNlt hm3,
    eval_delta01_zero hmN hm hmNlt hm3, eval_delta21_neg_one hmN hm hmNlt hm3] at h0
  exact natCast_ne_zero hm hmNlt h0

end NotIsotope

/-! ## 8. 奇数阶不存在统一常数间隙 -/

/-- D4 主结论：对任意 `c < 1`，存在奇数阶非群同位拉丁表使 `p > c`
（取 `N = 3m`，`m` 为充分大的奇数；故奇数阶不存在统一严格小于 1 的上界）。 -/
theorem d4_odd_no_uniform_gap :
    ∀ c : ℚ, c < 1 →
      ∃ (N : ℕ) (_ : NeZero N) (L : MathlibEnv.V5.Latin N),
        Odd N ∧ 4 ≤ N ∧ ¬ MathlibEnv.V5.IsAbelianIsotope L ∧
          c < (MathlibEnv.V5.commCount L : ℚ) / (N : ℚ) ^ 4 := by
  intro c hc
  have hcpos : 0 < 1 - c := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (8 / (1 - c) : ℚ)
  have hn8 : 8 < (n : ℚ) * (1 - c) := by
    have h := hn
    rw [div_lt_iff₀ hcpos] at h
    exact h
  have hn1 : 1 ≤ n := by
    have hpos : (0 : ℚ) < (n : ℚ) := by
      have h8 : (0 : ℚ) < 8 / (1 - c) := by positivity
      linarith
    exact_mod_cast hpos
  set m : ℕ := 2 * n + 1 with hmdef
  have hm : 0 < m := by omega
  have hm3 : 3 ≤ m := by omega
  have hdvd : m ∣ 3 * m := ⟨3, by rw [Nat.mul_comm]⟩
  have hlt : m < 3 * m := by omega
  have hN2 : 2 ≤ 3 * m := by omega
  have hodd : Odd (3 * m) := by
    rw [hmdef]
    exact ⟨3 * n + 1, by ring⟩
  have hp : c <
      (MathlibEnv.V5.commCount (alterLatin (3 * m) m hdvd hm hlt) : ℚ) / ((3 * m : ℕ) : ℚ) ^ 4 := by
    have hlow := (d4_p_lower hdvd hm hlt hN2).2
    have hmq : (m : ℚ) = 2 * (n : ℚ) + 1 := by
      rw [hmdef]
      push_cast
      ring
    have hcN : c < 1 - 8 / ((3 * m : ℕ) : ℚ) := by
      have hNm : ((3 * m : ℕ) : ℚ) = 3 * (m : ℚ) := by push_cast; ring
      have hmq : (m : ℚ) = 2 * (n : ℚ) + 1 := by
        rw [hmdef]
        push_cast
        ring
      rw [hNm, hmq]
      have hn0 : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
      have hden : (0 : ℚ) < 3 * (2 * (n : ℚ) + 1) := by positivity
      have key : (8 : ℚ) < 3 * (2 * (n : ℚ) + 1) * (1 - c) := by
        nlinarith [hn8, hcpos, hn0]
      have h8 : 8 / (3 * (2 * (n : ℚ) + 1)) < 1 - c := by
        rw [div_lt_iff₀ hden]
        linarith [key]
      linarith
    linarith [hcN, hlow]
  exact ⟨3 * m, ⟨by omega⟩, alterLatin (3 * m) m hdvd hm hlt, hodd, by omega,
    d4_not_group_isotope hdvd hm hlt hm3, hp⟩

end MathlibEnv.V6
