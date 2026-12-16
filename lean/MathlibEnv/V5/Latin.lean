/-
# MathlibEnv.V5.Latin

V5 模块 A1 + B1（题书 `plan_v5/14` §A1、§B1）。

## A1：拉丁表使全部二元联表失去区分能力

* `Latin.Wset_fst_snd_bijective`、`Latin.Wset_fst_thd_bijective`、`Latin.Wset_snd_thd_bijective`：
  合法三元组集合 `W = {(x,y,z) : f x y = z}` 的三个二元投影（行-列、行-输出、列-输出）
  在 `W` 上都是双射；`Latin.latin_pairs_unique` 汇总双射与唯一见证两件事；
* `Latin.Wset_row_col_unique`（及 `_row_out_`、`_col_out_` 版本）：三个二元边缘表每格恰有
  一个合法见证；
* `Latin.Wset_card : (L.Wset).card = N^2`；
* `Latin.latin_closure_full`：**每个**三元组都满足二阶（至多二元窗口）闭包条件，
  于是 `Latin.Wset2_univ : L.Wset2 = univ`、`Latin.Wset2_card : (L.Wset2).card = N^3`，
  `Latin.Wset2_card_eq : (L.Wset2).card = (L.Wset).card * N`（体积比）；
* `volume_logb`：体积差 `log₂(N^3 / N^2) = log₂ N`（实数版，`N ≥ 2`）。

## B1：相对变化的基本恒等式与重命名不变性

* `Latin.delta_self`、`Latin.delta_symm`、`Latin.delta_trans`、`Latin.delta_eq_one_iff`
  （`delta_apply` 在 Core 中）；
* `Latin.relabel`：行、列、输出三个符号集的独立重命名，仍是拉丁表；
* `Latin.delta_relabel`：`Δ'_{αa,αb} = γ Δ_{a,b} γ⁻¹`；
* `commCount_relabel`：有序行四元组的交换计数在重命名下不变，故交换概率 `p(f)` 不变；
  配 `commCount_le : commCount L ≤ N^4`。

本文件不含任何占位证明，也不使用非安全特性。
-/
import MathlibEnv.V5.Core

open Finset
open scoped BigOperators

namespace MathlibEnv.V5

namespace Latin

variable {N : ℕ}

/-! ## B1：相对变化 `Δ_{a,b}` 的基本恒等式 -/

/-- `Δ_{a,a} = 1`：同一行之间的相对变化是恒等置换。 -/
theorem delta_self (L : Latin N) (a : Fin N) : L.delta a a = 1 := by
  simp [delta]

/-- `Δ_{a,b}⁻¹ = Δ_{b,a}`：反向切换是逆置换。 -/
theorem delta_symm (L : Latin N) (a b : Fin N) : (L.delta a b)⁻¹ = L.delta b a := by
  simp only [delta, mul_inv_rev, inv_inv]

/-- `Δ_{a,b} Δ_{b,c} = Δ_{a,c}`：切换可以复合（同列下输出的置换复合）。 -/
theorem delta_trans (L : Latin N) (a b c : Fin N) :
    L.delta a b * L.delta b c = L.delta a c := by
  simp only [delta]
  group

/-- `Δ_{a,b} = 1` 当且仅当 `a = b`（相对变化记录的就是行号差）。 -/
theorem delta_eq_one_iff (L : Latin N) (a b : Fin N) : L.delta a b = 1 ↔ a = b := by
  rcases N with _ | n
  · exact ⟨fun _ => Fin.elim0 a, fun _ => Fin.elim0 a⟩
  · constructor
    · intro h
      have hd : L.row a * (L.row b)⁻¹ = 1 := by simpa [delta] using h
      have hrow : L.row a = L.row b := by
        calc L.row a = L.row a * (L.row b)⁻¹ * L.row b := by group
          _ = 1 * L.row b := by rw [hd]
          _ = L.row b := by group
      have hy : L.row a ⟨0, Nat.succ_pos n⟩ = L.row b ⟨0, Nat.succ_pos n⟩ := by rw [hrow]
      exact (L.col ⟨0, Nat.succ_pos n⟩).1 hy
    · intro h
      rw [h]
      exact delta_self L b

/-! ## A1：`Wset` 的成员刻画与三坐标构造 -/

/-- `Wset` 的成员刻画：`t` 合法当且仅当 `row (t 0) (t 1) = t 2`。 -/
@[simp] theorem mem_Wset (L : Latin N) (t : Triple N) :
    t ∈ L.Wset ↔ L.row (t 0) (t 1) = t 2 := by
  simp [Wset]

/-- 三坐标向量 `(x, y, z)`。 -/
def mkTriple (x y z : Fin N) : Triple N := ![x, y, z]

@[simp] theorem mkTriple_zero (x y z : Fin N) : mkTriple x y z 0 = x := rfl

@[simp] theorem mkTriple_one (x y z : Fin N) : mkTriple x y z 1 = y := rfl

@[simp] theorem mkTriple_two (x y z : Fin N) : mkTriple x y z 2 = z := rfl

/-- `Wset` 的 (行,列) 投影是双射。 -/
theorem Wset_fst_snd_bijective (L : Latin N) :
    Function.Bijective (fun t : {t : Triple N // t ∈ L.Wset} => (t.1 0, t.1 1)) := by
  constructor
  · rintro ⟨t, ht⟩ ⟨t', ht'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h0, h1⟩ := h
    have e1 : L.row (t 0) (t 1) = t 2 := (mem_Wset L t).mp ht
    have e2 : L.row (t' 0) (t' 1) = t' 2 := (mem_Wset L t').mp ht'
    have h2 : t 2 = t' 2 := by rw [← e1, ← e2, h0, h1]
    exact Subtype.ext (funext fun i => by fin_cases i <;> assumption)
  · rintro ⟨x, y⟩
    refine ⟨⟨mkTriple x y (L.row x y), ?_⟩, ?_⟩
    · rw [mem_Wset]; simp
    · simp

/-- `Wset` 的 (行,输出) 投影是双射。 -/
theorem Wset_fst_thd_bijective (L : Latin N) :
    Function.Bijective (fun t : {t : Triple N // t ∈ L.Wset} => (t.1 0, t.1 2)) := by
  constructor
  · rintro ⟨t, ht⟩ ⟨t', ht'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h0, h2⟩ := h
    have e1 : L.row (t 0) (t 1) = t 2 := (mem_Wset L t).mp ht
    have e2 : L.row (t' 0) (t' 1) = t' 2 := (mem_Wset L t').mp ht'
    have h1 : t 1 = t' 1 := by
      have hrow : L.row (t 0) (t 1) = L.row (t 0) (t' 1) := by
        rw [e1, h2, ← e2, h0]
      exact (L.row (t 0)).bijective.1 hrow
    exact Subtype.ext (funext fun i => by fin_cases i <;> assumption)
  · rintro ⟨x, z⟩
    obtain ⟨y, hy⟩ := (L.row x).bijective.2 z
    refine ⟨⟨mkTriple x y z, ?_⟩, ?_⟩
    · rw [mem_Wset]; simpa using hy
    · simp

/-- `Wset` 的 (列,输出) 投影是双射。 -/
theorem Wset_snd_thd_bijective (L : Latin N) :
    Function.Bijective (fun t : {t : Triple N // t ∈ L.Wset} => (t.1 1, t.1 2)) := by
  constructor
  · rintro ⟨t, ht⟩ ⟨t', ht'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have e1 : L.row (t 0) (t 1) = t 2 := (mem_Wset L t).mp ht
    have e2 : L.row (t' 0) (t' 1) = t' 2 := (mem_Wset L t').mp ht'
    have h0 : t 0 = t' 0 := by
      have hrow : L.row (t 0) (t 1) = L.row (t' 0) (t 1) := by
        rw [e1, h2, ← e2, h1]
      exact (L.col (t 1)).1 hrow
    exact Subtype.ext (funext fun i => by fin_cases i <;> assumption)
  · rintro ⟨y, z⟩
    obtain ⟨x, hx⟩ := (L.col y).2 z
    refine ⟨⟨mkTriple x y z, ?_⟩, ?_⟩
    · rw [mem_Wset]; simpa using hx
    · simp

/-- 二元边缘表 (行,列) 的每一格恰有一个合法见证。 -/
theorem Wset_row_col_unique (L : Latin N) (x y : Fin N) :
    ∃! t : Triple N, t ∈ L.Wset ∧ t 0 = x ∧ t 1 = y := by
  refine ⟨mkTriple x y (L.row x y), ⟨?_, by simp, by simp⟩, ?_⟩
  · rw [mem_Wset]; simp
  · rintro t ⟨ht, h0, h1⟩
    have e : L.row (t 0) (t 1) = t 2 := (mem_Wset L t).mp ht
    have h2 : t 2 = L.row x y := by rw [← e, h0, h1]
    exact funext fun i => by fin_cases i <;> assumption

/-- 二元边缘表 (行,输出) 的每一格恰有一个合法见证。 -/
theorem Wset_row_out_unique (L : Latin N) (x z : Fin N) :
    ∃! t : Triple N, t ∈ L.Wset ∧ t 0 = x ∧ t 2 = z := by
  obtain ⟨y, hy⟩ := (L.row x).bijective.2 z
  refine ⟨mkTriple x y z, ⟨?_, by simp, by simp⟩, ?_⟩
  · rw [mem_Wset]; simpa using hy
  · rintro t ⟨ht, h0, h2⟩
    have e : L.row (t 0) (t 1) = t 2 := (mem_Wset L t).mp ht
    have h1 : t 1 = y := by
      have hrow : L.row (t 0) (t 1) = L.row (t 0) y := by
        rw [e, h2, ← hy, h0]
      exact (L.row (t 0)).bijective.1 hrow
    exact funext fun i => by fin_cases i <;> assumption

/-- 二元边缘表 (列,输出) 的每一格恰有一个合法见证。 -/
theorem Wset_col_out_unique (L : Latin N) (y z : Fin N) :
    ∃! t : Triple N, t ∈ L.Wset ∧ t 1 = y ∧ t 2 = z := by
  obtain ⟨x, hx⟩ := (L.col y).2 z
  refine ⟨mkTriple x y z, ⟨?_, by simp, by simp⟩, ?_⟩
  · rw [mem_Wset]; simpa using hx
  · rintro t ⟨ht, h1, h2⟩
    have e : L.row (t 0) (t 1) = t 2 := (mem_Wset L t).mp ht
    have h0 : t 0 = x := by
      have hrow : L.row (t 0) (t 1) = L.row x (t 1) := by
        rw [e, h2, ← hx, h1]
      exact (L.col (t 1)).1 hrow
    exact funext fun i => by fin_cases i <;> assumption

/-- `latin_pairs_unique`（题书 A1 的目标）：三个二元投影在 `W_f` 上都是双射，
且三个二元边缘表每格恰有一个合法见证。 -/
theorem latin_pairs_unique (L : Latin N) :
    (Function.Bijective (fun t : {t : Triple N // t ∈ L.Wset} => (t.1 0, t.1 1))) ∧
    (Function.Bijective (fun t : {t : Triple N // t ∈ L.Wset} => (t.1 0, t.1 2))) ∧
    (Function.Bijective (fun t : {t : Triple N // t ∈ L.Wset} => (t.1 1, t.1 2))) ∧
    (∀ x y : Fin N, ∃! t : Triple N, t ∈ L.Wset ∧ t 0 = x ∧ t 1 = y) ∧
    (∀ x z : Fin N, ∃! t : Triple N, t ∈ L.Wset ∧ t 0 = x ∧ t 2 = z) ∧
    (∀ y z : Fin N, ∃! t : Triple N, t ∈ L.Wset ∧ t 1 = y ∧ t 2 = z) :=
  ⟨Wset_fst_snd_bijective L, Wset_fst_thd_bijective L, Wset_snd_thd_bijective L,
    Wset_row_col_unique L, Wset_row_out_unique L, Wset_col_out_unique L⟩

/-- 合法三元组个数的精确值：`|W_f| = N^2`。 -/
theorem Wset_card (L : Latin N) : (L.Wset).card = N ^ 2 := by
  have hcard : Fintype.card {t : Triple N // t ∈ L.Wset} = N * N :=
    (Fintype.card_congr (Equiv.ofBijective
      (fun t : {t : Triple N // t ∈ L.Wset} => (t.1 0, t.1 1)) (Wset_fst_snd_bijective L))).trans
      (by rw [Fintype.card_prod, Fintype.card_fin])
  rw [Fintype.card_coe] at hcard
  simpa [pow_two] using hcard

/-! ## A1：二阶闭包等于全集 -/

/-- 延拓引理：固定任一坐标之外的两个坐标，总能补出一个合法三元组。 -/
theorem exists_Wset_agree_of_ne (L : Latin N) (t : Triple N) (i : Fin 3) :
    ∃ t' ∈ L.Wset, ∀ j : Fin 3, j ≠ i → t' j = t j := by
  fin_cases i
  · obtain ⟨x, hx⟩ := (L.col (t 1)).2 (t 2)
    refine ⟨mkTriple x (t 1) (t 2), ?_, ?_⟩
    · rw [mem_Wset]; simpa using hx
    · intro j hj
      fin_cases j
      · exact absurd rfl hj
      · simp
      · simp
  · obtain ⟨y, hy⟩ := (L.row (t 0)).bijective.2 (t 2)
    refine ⟨mkTriple (t 0) y (t 2), ?_, ?_⟩
    · rw [mem_Wset]; simpa using hy
    · intro j hj
      fin_cases j
      · simp
      · exact absurd rfl hj
      · simp
  · refine ⟨mkTriple (t 0) (t 1) (L.row (t 0) (t 1)), ?_, ?_⟩
    · rw [mem_Wset]; simp
    · intro j hj
      fin_cases j
      · simp
      · simp
      · exact absurd rfl hj

/-- 每个三元组都在二阶闭包内（A1 的核心结论）。 -/
theorem latin_closure_full (L : Latin N) (t : Triple N) : L.InSecondClosure t := by
  intro S hS
  have hlt : S.card < 3 := by omega
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, i ∉ S := by
    by_contra h
    have huniv : ∀ i : Fin 3, i ∈ S := by
      intro i
      by_contra hmem
      exact h ⟨i, hmem⟩
    have hSe : S = Finset.univ := Finset.eq_univ_of_forall huniv
    rw [hSe, Finset.card_univ, Fintype.card_fin] at hlt
    omega
  obtain ⟨t', ht', hagree⟩ := exists_Wset_agree_of_ne L t i
  exact ⟨t', ht', fun j hj => hagree j (fun hji => hi (hji ▸ hj))⟩

/-- 二阶闭包就是全集：`Wset2 = univ`。 -/
theorem Wset2_univ (L : Latin N) : L.Wset2 = Finset.univ := by
  classical
  ext t
  simp only [Wset2, Finset.mem_filter, Finset.mem_univ, true_and]
  exact iff_of_true (latin_closure_full L t) trivial

/-- 二阶闭包的大小：`|Wset2| = N^3`。 -/
theorem Wset2_card (L : Latin N) : (L.Wset2).card = N ^ 3 := by
  rw [Wset2_univ, Finset.card_univ]
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- 体积比：`|Wset2| = |Wset| * N`，即二阶闭包相对合法三元组放大 `N` 倍。 -/
theorem Wset2_card_eq (L : Latin N) : (L.Wset2).card = (L.Wset).card * N := by
  rw [Wset2_card, Wset_card]
  ring

/-- 体积差（bit 版）：`log₂(N^3 / N^2) = log₂ N`。 -/
theorem volume_logb (N : ℕ) (hN : 2 ≤ N) :
    Real.logb 2 (((N : ℝ) ^ 3) / ((N : ℝ) ^ 2)) = Real.logb 2 (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have h : 0 < N := by omega
    exact_mod_cast h
  have hsq : ((N : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (ne_of_gt hNpos)
  have h : ((N : ℝ) ^ 3) / ((N : ℝ) ^ 2) = (N : ℝ) := by
    rw [div_eq_iff hsq]
    ring
  rw [h]

/-! ## B1：行、列、输出的独立重命名 -/

/-- 三个符号集的独立重命名：行标签作用 `α`、列标签作用 `β`、输出标签作用 `γ`，
`(L.relabel α β γ).row x y = γ (L.row (α⁻¹ x) (β⁻¹ y))`。 -/
def relabel (L : Latin N) (α β γ : Equiv.Perm (Fin N)) : Latin N where
  row x := γ * L.row (α.symm x) * β.symm
  col y := by
    have hfun : (fun x : Fin N => (γ * L.row (α.symm x) * β.symm) y)
        = fun x : Fin N => γ (L.row (α.symm x) (β.symm y)) := by
      funext x
      rfl
    rw [hfun]
    exact γ.bijective.comp ((L.col (β.symm y)).comp α.symm.bijective)

/-- 重命名后的行作用：`γ (L.row (α⁻¹ x) (β⁻¹ y))`。 -/
theorem relabel_row (L : Latin N) (α β γ : Equiv.Perm (Fin N)) (x y : Fin N) :
    (L.relabel α β γ).row x y = γ (L.row (α.symm x) (β.symm y)) := by
  rfl

/-- 重命名后的相对变化：`Δ'_{αa,αb} = γ Δ_{a,b} γ⁻¹`。 -/
theorem delta_relabel (L : Latin N) (α β γ : Equiv.Perm (Fin N)) (a b : Fin N) :
    (L.relabel α β γ).delta (α a) (α b) = γ * L.delta a b * γ⁻¹ := by
  simp only [delta, relabel, Equiv.symm_apply_apply]
  group

end Latin

/-! ## B1：交换计数的重命名不变性 -/

/-- 置换共轭保持交换性：`Commute (γxγ⁻¹) (γyγ⁻¹) ↔ Commute x y`。 -/
theorem perm_conj_commute_iff {N : ℕ} (γ x y : Equiv.Perm (Fin N)) :
    Commute (γ * x * γ⁻¹) (γ * y * γ⁻¹) ↔ Commute x y := by
  unfold Commute
  constructor
  · intro h
    have h3 := congrArg (fun z : Equiv.Perm (Fin N) => γ⁻¹ * z * γ) h
    calc x * y
        = γ⁻¹ * (γ * x * γ⁻¹ * (γ * y * γ⁻¹)) * γ := by group
      _ = γ⁻¹ * (γ * y * γ⁻¹ * (γ * x * γ⁻¹)) * γ := h3
      _ = y * x := by group
  · intro h
    have h3 : γ * (x * y) * γ⁻¹ = γ * (y * x) * γ⁻¹ := by rw [h]
    calc γ * x * γ⁻¹ * (γ * y * γ⁻¹)
        = γ * (x * y) * γ⁻¹ := by group
      _ = γ * (y * x) * γ⁻¹ := h3
      _ = γ * y * γ⁻¹ * (γ * x * γ⁻¹) := by group

/-- 交换计数在行、列、输出的独立重命名下不变。 -/
theorem commCount_relabel {N : ℕ} (L : Latin N) (α β γ : Equiv.Perm (Fin N)) :
    commCount (L.relabel α β γ) = commCount L := by
  classical
  unfold commCount
  -- 四元组上的重命名置换 `(a,b,c,d) ↦ (αa, αb, αc, αd)`
  let e : (Fin N × Fin N × Fin N × Fin N) ≃ (Fin N × Fin N × Fin N × Fin N) :=
    Equiv.prodCongr α (Equiv.prodCongr α (Equiv.prodCongr α α))
  -- 重命名后第 `q` 个四元组的交换条件，等价于原表在 `e q` 处的交换条件
  have hp : ∀ q : Fin N × Fin N × Fin N × Fin N,
      Commute (L.delta q.1 q.2.1) (L.delta q.2.2.1 q.2.2.2) ↔
        Commute ((L.relabel α β γ).delta ((e q).1) ((e q).2.1))
          ((L.relabel α β γ).delta ((e q).2.2.1) ((e q).2.2.2)) := by
    intro q
    have he : e q = (α q.1, α q.2.1, α q.2.2.1, α q.2.2.2) := rfl
    rw [he]
    change Commute (L.delta q.1 q.2.1) (L.delta q.2.2.1 q.2.2.2) ↔
      Commute ((L.relabel α β γ).delta (α q.1) (α q.2.1))
        ((L.relabel α β γ).delta (α q.2.2.1) (α q.2.2.2))
    rw [Latin.delta_relabel, Latin.delta_relabel]
    exact (perm_conj_commute_iff γ (L.delta q.1 q.2.1) (L.delta q.2.2.1 q.2.2.2)).symm
  exact (Fintype.card_congr (Equiv.subtypeEquiv e hp)).symm

/-- 交换计数的平凡上界：至多 `N^4` 个有序行四元组。 -/
theorem commCount_le {N : ℕ} (L : Latin N) : commCount L ≤ N ^ 4 := by
  classical
  unfold commCount
  calc Fintype.card {q : Fin N × Fin N × Fin N × Fin N //
        Commute (L.delta q.1 q.2.1) (L.delta q.2.2.1 q.2.2.2)}
      ≤ Fintype.card (Fin N × Fin N × Fin N × Fin N) := Fintype.card_subtype_le _
    _ = N ^ 4 := by
        simp only [Fintype.card_prod, Fintype.card_fin]
        ring

end MathlibEnv.V5
