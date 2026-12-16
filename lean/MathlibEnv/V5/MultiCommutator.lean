import MathlibEnv.V5.Latin
import MathlibEnv.V5.Groups
import MathlibEnv.V5.DegreeBounds

/-
# MathlibEnv.V5.MultiCommutator

题书 `plan_v5/14` §D2、§D3 的可形式化部分：多重交换子试验 `p_g`（多次相对变化）。

## 定义

* `relChange L p`：有序行对给出的相对变化（与 `Latin.delta` 一致）；
* `comm U V = U V U⁻¹ V⁻¹`：交换子；
* `commProd L g Q`：`g` 个独立有序行对的交换子乘积。`Equiv.Perm` 非交换，故不能用要求
  交换幺半群的 `Finset.prod`，这里按 `g` 递归定义；
* `pgCount L g`：交换子乘积等于恒等的有序 `2g` 元组个数；
* `pgDen N g = N^(4g)`：有序 `2g` 元组总数；
* `pg L g = pgCount L g / pgDen N g`：题书 §D2 的 `p_g(f)`。

## 已本地证明的内容

* `commProd_zero`、`pgCount_zero`、`pg_zero`：`g = 0` 时 `p_0 = 1`；
* `pgCount_relabel`、`pg_relabel`：行、列、输出的独立重命名不改变 `p_g`
  （整体共轭保持“等于 1”）；
* `pgCount_ofGroup_abelian`、`pg_ofGroup_abelian`：阿贝尔群表所有交换子都等于恒等，
  故 `p_g = 1`（即 `pgCount = N^(4g)`）；
* `pgCount_one`、`pg_one_eq`：`g = 1` 与 `commCount`（一次交换率）的桥接；
* `pg_eq_card_ratio`：`pg` 的 `Fintype.card` 商形式，与题书定义逐字一致。

## 外部定理（**未本地证明**）

Mednykh 公式 `p_g = (1/N) ∑_d m_d d^{2-2g}` 是外部表示论结果。本文件只把它写成显式假设
`MednykhHolds`，条件定理 `pg_of_mednykh` 把该假设重述为“点权矩”形式
`p_g = ∑_d w_d (1/d²)^g`，其中 `w_d = m_d d²/N`。本文件不声称任何维数重数或张量秩结论。

## D3 接口

`DegreeBounds.exists_weights_reconstruction_inv_sq` 已给出候选节点 `1/d²` 上的 Vandermonde
恢复（权重唯一）。`pg_moment_weights_unique` 把 `p_0, …, p_{D-1}` 的矩形式直接接到该接口。
-/

open Finset
open scoped BigOperators

namespace MathlibEnv.V5

variable {N : ℕ}

/-! ## 1. 定义 -/

/-- 有序行对 `(a,b)` 给出的相对变化（与 `Latin.delta` 一致）。 -/
noncomputable def relChange (L : Latin N) (p : Fin N × Fin N) : Equiv.Perm (Fin N) :=
  L.delta p.1 p.2

/-- 交换子 `[U,V] = U V U⁻¹ V⁻¹`。 -/
def comm (U V : Equiv.Perm (Fin N)) : Equiv.Perm (Fin N) := U * V * U⁻¹ * V⁻¹

/-- 有序 `2g` 元组的类型：每项是两个有序行对 `((a,b),(c,d))`。 -/
abbrev RowPairTuple (N g : ℕ) := Fin g → (Fin N × Fin N) × (Fin N × Fin N)

/-- `g` 个独立有序行对的交换子乘积 `∏_{j<g} [U_j, V_j]`（按乘法顺序展开）。
`Equiv.Perm` 非交换，故不用要求交换幺半群的 `Finset.prod`，改为对 `g` 递归定义。 -/
noncomputable def commProd (L : Latin N) : (g : ℕ) → RowPairTuple N g → Equiv.Perm (Fin N)
  | 0, _ => 1
  | g + 1, Q =>
      commProd L g (fun j => Q (Fin.castSucc j)) *
        comm (relChange L (Q (Fin.last g)).1) (relChange L (Q (Fin.last g)).2)

/-- 交换子乘积为恒等的有序 `2g` 元组个数。 -/
noncomputable def pgCount (L : Latin N) (g : ℕ) : ℕ :=
  Fintype.card {Q : RowPairTuple N g // commProd L g Q = 1}

/-- 有序 `2g` 元组总数 `N^(4g)`。 -/
def pgDen (N g : ℕ) : ℕ := N ^ (4 * g)

/-- 题书 §D2 的 `p_g(f)`：`g` 个独立有序行对的交换子乘积等于恒等的概率。 -/
noncomputable def pg (L : Latin N) (g : ℕ) : ℚ :=
  (pgCount L g : ℚ) / (pgDen N g : ℚ)

/-! ## 2. 乘积展开与 `g = 0` -/

/-- `0` 个因子之积等于恒等。 -/
theorem commProd_zero (L : Latin N) (Q : RowPairTuple N 0) : commProd L 0 Q = 1 := rfl

/-- `commProd` 的递推展开（最后一个因子单独分出）。 -/
theorem commProd_succ (L : Latin N) (g : ℕ) (Q : RowPairTuple N (g + 1)) :
    commProd L (g + 1) Q =
      commProd L g (fun j => Q (Fin.castSucc j)) *
        comm (relChange L (Q (Fin.last g)).1) (relChange L (Q (Fin.last g)).2) := rfl

/-- `g = 1` 时 `commProd` 就是单个交换子。 -/
theorem commProd_one (L : Latin N) (Q : RowPairTuple N 1) :
    commProd L 1 Q = comm (relChange L (Q 0).1) (relChange L (Q 0).2) := by
  have hlast : Fin.last 0 = (0 : Fin 1) := Fin.ext rfl
  rw [commProd_succ, commProd_zero, one_mul, hlast]

/-- 有序 `2g` 元组的总数（`Fintype.card` 形式）：`N^(4g)`。 -/
theorem card_rowPairTuple (N g : ℕ) :
    Fintype.card (RowPairTuple N g) = N ^ (4 * g) := by
  have hquad : Fintype.card ((Fin N × Fin N) × (Fin N × Fin N)) = N ^ 4 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  rw [Fintype.card_fun, Fintype.card_fin, hquad, ← pow_mul]

/-- `pgDen` 就是有序 `2g` 元组总数。 -/
theorem pgDen_eq_card (N g : ℕ) : pgDen N g = Fintype.card (RowPairTuple N g) :=
  (card_rowPairTuple N g).symm

/-- `pg` 的 `Fintype.card` 商形式，与题书 §D2 的定义逐字一致。 -/
theorem pg_eq_card_ratio (L : Latin N) (g : ℕ) :
    pg L g = (Fintype.card {Q : RowPairTuple N g // commProd L g Q = 1} : ℚ) /
      (Fintype.card (RowPairTuple N g) : ℚ) := by
  unfold pg pgCount
  rw [pgDen_eq_card]

/-- `g = 0`：只有一个空元组，交换子乘积为恒等，故计数为 1。 -/
theorem pgCount_zero (L : Latin N) : pgCount L 0 = 1 := by
  have hall : ∀ Q : RowPairTuple N 0, commProd L 0 Q = 1 := fun Q => commProd_zero L Q
  unfold pgCount
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv hall), card_rowPairTuple]
  simp

/-- `g = 0` 时 `p_0 = 1`。 -/
theorem pg_zero (L : Latin N) : pg L 0 = 1 := by
  unfold pg
  rw [pgCount_zero]
  simp [pgDen]

/-! ## 3. 交换子的共轭不变性 -/

/-- 共轭保持交换子：`[γUγ⁻¹, γVγ⁻¹] = γ[U,V]γ⁻¹`。 -/
theorem comm_conj (γ U V : Equiv.Perm (Fin N)) :
    comm (γ * U * γ⁻¹) (γ * V * γ⁻¹) = γ * comm U V * γ⁻¹ := by
  unfold comm
  group

/-- 交换子等于恒等当且仅当两个置换交换。 -/
theorem comm_eq_one_iff_commute (U V : Equiv.Perm (Fin N)) :
    comm U V = 1 ↔ Commute U V := by
  unfold comm Commute
  constructor
  · intro h
    calc U * V = (U * V * U⁻¹ * V⁻¹) * (V * U) := by group
      _ = 1 * (V * U) := by rw [h]
      _ = V * U := one_mul _
  · intro h
    calc U * V * U⁻¹ * V⁻¹ = (V * U) * U⁻¹ * V⁻¹ := by rw [h]
      _ = 1 := by group

/-- 共轭不改变“等于恒等”：`γUγ⁻¹ = 1 ↔ U = 1`。 -/
theorem conj_eq_one_iff (γ U : Equiv.Perm (Fin N)) :
    γ * U * γ⁻¹ = 1 ↔ U = 1 := by
  constructor
  · intro h
    have h2 := congrArg (fun z : Equiv.Perm (Fin N) => γ⁻¹ * z * γ) h
    calc U = γ⁻¹ * (γ * U * γ⁻¹) * γ := by group
      _ = γ⁻¹ * 1 * γ := h2
      _ = 1 := by group
  · intro h
    rw [h]
    group

/-! ## 4. 重命名不变性 -/

/-- 有序行对上的重命名：行标签作用 `α`。 -/
def relabelPair (α : Equiv.Perm (Fin N)) (p : Fin N × Fin N) : Fin N × Fin N :=
  (α p.1, α p.2)

/-- 两个有序行对上的重命名：两项分别作用 `α`。 -/
def relabelQuad (α : Equiv.Perm (Fin N))
    (x : (Fin N × Fin N) × (Fin N × Fin N)) : (Fin N × Fin N) × (Fin N × Fin N) :=
  (relabelPair α x.1, relabelPair α x.2)

/-- `relabelQuad α` 作为等价（逆为 `relabelQuad α⁻¹`）。 -/
noncomputable def relabelQuadEquiv (α : Equiv.Perm (Fin N)) :
    (Fin N × Fin N) × (Fin N × Fin N) ≃ (Fin N × Fin N) × (Fin N × Fin N) where
  toFun := relabelQuad α
  invFun := relabelQuad α⁻¹
  left_inv x := by
    rcases x with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp [relabelQuad, relabelPair]
  right_inv x := by
    rcases x with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp [relabelQuad, relabelPair]

/-- 有序 `2g` 元组的重命名：每一项上作用 `α`。 -/
noncomputable def relabelTuple (α : Equiv.Perm (Fin N)) (g : ℕ) :
    RowPairTuple N g ≃ RowPairTuple N g :=
  Equiv.piCongrRight fun _ => relabelQuadEquiv α

/-- `relabelTuple` 的点值公式。 -/
@[simp] theorem relabelTuple_apply (α : Equiv.Perm (Fin N)) (g : ℕ)
    (Q : RowPairTuple N g) (j : Fin g) :
    relabelTuple α g Q j = relabelQuad α (Q j) := rfl

/-- 重命名后单个交换子整体共轭：`[Δ'_{αa,αb}, Δ'_{αc,αd}] = γ [Δ_{a,b}, Δ_{c,d}] γ⁻¹`。 -/
theorem comm_relabelQuad (L : Latin N) (α β γ : Equiv.Perm (Fin N))
    (x : (Fin N × Fin N) × (Fin N × Fin N)) :
    comm (relChange (L.relabel α β γ) (relabelQuad α x).1)
        (relChange (L.relabel α β γ) (relabelQuad α x).2) =
      γ * comm (relChange L x.1) (relChange L x.2) * γ⁻¹ := by
  rcases x with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  have hquad : relabelQuad α ((a, b), (c, d)) = ((α a, α b), (α c, α d)) := rfl
  rw [hquad]
  have hU : relChange (L.relabel α β γ) (α a, α b) = γ * relChange L (a, b) * γ⁻¹ := by
    simp only [relChange, Latin.delta_relabel]
  have hV : relChange (L.relabel α β γ) (α c, α d) = γ * relChange L (c, d) * γ⁻¹ := by
    simp only [relChange, Latin.delta_relabel]
  rw [hU, hV, comm_conj]

/-- 重命名把 `g` 项交换子乘积整体共轭：
`commProd (L.relabel α β γ) g (relabelTuple α g Q) = γ (commProd L g Q) γ⁻¹`。 -/
theorem commProd_relabel (L : Latin N) (α β γ : Equiv.Perm (Fin N)) (g : ℕ) :
    ∀ Q : RowPairTuple N g,
      commProd (L.relabel α β γ) g (relabelTuple α g Q) = γ * commProd L g Q * γ⁻¹ := by
  induction g with
  | zero =>
      intro Q
      rw [commProd_zero, commProd_zero]
      group
  | succ g ih =>
      intro Q
      rw [commProd_succ, commProd_succ]
      have hcomp : (fun j : Fin g => relabelTuple α (g + 1) Q (Fin.castSucc j)) =
          relabelTuple α g (fun j : Fin g => Q (Fin.castSucc j)) := by
        funext j
        simp
      rw [hcomp, ih (fun j : Fin g => Q (Fin.castSucc j)), relabelTuple_apply,
        comm_relabelQuad]
      group

/-- 重命名不改变“交换子乘积为恒等”的元组个数。 -/
theorem pgCount_relabel (L : Latin N) (α β γ : Equiv.Perm (Fin N)) (g : ℕ) :
    pgCount (L.relabel α β γ) g = pgCount L g := by
  have happ : ∀ Q : RowPairTuple N g,
      commProd (L.relabel α β γ) g Q =
        γ * commProd L g ((relabelTuple α g).symm Q) * γ⁻¹ := by
    intro Q
    have hsymm : relabelTuple α g ((relabelTuple α g).symm Q) = Q :=
      Equiv.apply_symm_apply (relabelTuple α g) Q
    calc commProd (L.relabel α β γ) g Q
        = commProd (L.relabel α β γ) g
            (relabelTuple α g ((relabelTuple α g).symm Q)) := by rw [hsymm]
      _ = γ * commProd L g ((relabelTuple α g).symm Q) * γ⁻¹ :=
          commProd_relabel L α β γ g _
  unfold pgCount
  refine Fintype.card_congr (Equiv.subtypeEquiv (relabelTuple α g).symm ?_)
  intro Q
  rw [happ Q, conj_eq_one_iff]

/-- 题书 §D2：`p_g` 在行、列、输出的独立重命名下不变。 -/
theorem pg_relabel (L : Latin N) (α β γ : Equiv.Perm (Fin N)) (g : ℕ) :
    pg (L.relabel α β γ) g = pg L g := by
  unfold pg
  rw [pgCount_relabel]

/-! ## 5. `g = 1` 与一次交换率 `commCount` 的桥接 -/

/-- `g = 1` 的元组与单个有序行四元组的双射。 -/
noncomputable def tupleOneEquiv (N : ℕ) :
    RowPairTuple N 1 ≃ (Fin N × Fin N × Fin N × Fin N) where
  toFun Q := ((Q 0).1.1, (Q 0).1.2, (Q 0).2.1, (Q 0).2.2)
  invFun q := fun _ => ((q.1, q.2.1), (q.2.2.1, q.2.2.2))
  left_inv Q := by
    funext j
    fin_cases j
    rfl
  right_inv q := by
    rcases q with ⟨a, b, c, d⟩
    rfl

/-- `g = 1` 的计数就是 `commCount`（一次交换率的四元组计数）。 -/
theorem pgCount_one (L : Latin N) : pgCount L 1 = commCount L := by
  have hpred : ∀ Q : RowPairTuple N 1,
      (commProd L 1 Q = 1) ↔
        Commute (L.delta (tupleOneEquiv N Q).1 (tupleOneEquiv N Q).2.1)
          (L.delta (tupleOneEquiv N Q).2.2.1 (tupleOneEquiv N Q).2.2.2) := by
    intro Q
    rw [commProd_one, comm_eq_one_iff_commute]
    rfl
  have hpg : pgCount L 1 = Nat.card {Q : RowPairTuple N 1 // commProd L 1 Q = 1} := by
    unfold pgCount
    exact (Nat.card_eq_fintype_card).symm
  rw [hpg, Latin.commCount_eq_natCard]
  exact Nat.card_congr (Equiv.subtypeEquiv (tupleOneEquiv N) hpred)

/-- `g = 1` 时 `p_1 = commCount / N^4`（一次交换率的四元组形式）。 -/
theorem pg_one_eq (L : Latin N) :
    pg L 1 = (commCount L : ℚ) / (N : ℚ) ^ 4 := by
  unfold pg
  rw [pgCount_one]
  have hden : pgDen N 1 = N ^ 4 := by simp [pgDen]
  rw [hden]
  push_cast
  rfl

/-! ## 6. 基本计数不等式 -/

/-- 交换子乘积为恒等的元组数不超过元组总数。 -/
theorem pgCount_le (L : Latin N) (g : ℕ) : pgCount L g ≤ N ^ (4 * g) := by
  unfold pgCount
  calc Fintype.card {Q : RowPairTuple N g // commProd L g Q = 1}
      ≤ Fintype.card (RowPairTuple N g) := Fintype.card_subtype_le _
    _ = N ^ (4 * g) := card_rowPairTuple N g

/-- 概率上界：`p_g ≤ 1`（`N > 0`）。 -/
theorem pg_le_one (L : Latin N) (g : ℕ) (hN : 0 < N) : pg L g ≤ 1 := by
  unfold pg
  have hden : (0 : ℚ) < (pgDen N g : ℚ) := by
    have hpos : 0 < N ^ (4 * g) := pow_pos hN (4 * g)
    exact_mod_cast hpos
  rw [div_le_one hden]
  calc (pgCount L g : ℚ) ≤ ((N ^ (4 * g) : ℕ) : ℚ) := by
        exact_mod_cast pgCount_le L g
    _ = (pgDen N g : ℚ) := by rfl

/-- `g = 1` 的概率上界。 -/
theorem pg_one_le_one (L : Latin N) (hN : 0 < N) : pg L 1 ≤ 1 :=
  pg_le_one L 1 hN

/-! ## 7. 阿贝尔群表：全部交换子为恒等，故 `p_g = 1` -/

/-- 群元素交换时，其左乘置换的交换子等于恒等。 -/
theorem comm_grpLpermHom_of_commute (N : ℕ) (G : Type) [Group G] [Fintype G]
    (e : G ≃ Fin N) {u v : G} (h : Commute u v) :
    comm (Latin.grpLpermHom e u) (Latin.grpLpermHom e v) = 1 := by
  have hgrp : u * v * u⁻¹ * v⁻¹ = 1 := by
    have h2 : u * v = v * u := h.eq
    rw [h2]
    group
  have hmap : comm (Latin.grpLpermHom e u) (Latin.grpLpermHom e v) =
      Latin.grpLpermHom e (u * v * u⁻¹ * v⁻¹) := by
    simp only [comm, ← map_mul, ← map_inv]
  rw [hmap, hgrp, map_one]

/-- 阿贝尔群表上每个相对变化对的交换子都是恒等，故 `commProd = 1`。 -/
theorem commProd_ofGroup_abelian (N : ℕ) (G : Type) [Group G] [Fintype G]
    (e : G ≃ Fin N) (hcomm : ∀ u v : G, Commute u v) :
    ∀ (g : ℕ) (Q : RowPairTuple N g), commProd (Latin.ofGroup N G e) g Q = 1 := by
  intro g
  induction g with
  | zero => intro Q; exact commProd_zero _ Q
  | succ g ih =>
      intro Q
      rw [commProd_succ]
      have hlast : comm (relChange (Latin.ofGroup N G e) (Q (Fin.last g)).1)
          (relChange (Latin.ofGroup N G e) (Q (Fin.last g)).2) = 1 := by
        simp only [relChange, Latin.delta_ofGroup_eq]
        exact comm_grpLpermHom_of_commute N G e (hcomm _ _)
      rw [ih (fun j => Q (Fin.castSucc j)), hlast, mul_one]

/-- 阿贝尔群表的 `g` 次试验计数满载：`pgCount = N^(4g)`。 -/
theorem pgCount_ofGroup_abelian (N : ℕ) (G : Type) [Group G] [Fintype G]
    (e : G ≃ Fin N) (hcomm : ∀ u v : G, Commute u v) (g : ℕ) :
    pgCount (Latin.ofGroup N G e) g = N ^ (4 * g) := by
  have hall : ∀ Q : RowPairTuple N g, commProd (Latin.ofGroup N G e) g Q = 1 :=
    commProd_ofGroup_abelian N G e hcomm g
  unfold pgCount
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv hall), card_rowPairTuple]

/-- 题书 §D2：阿贝尔群表上 `p_g = 1`。 -/
theorem pg_ofGroup_abelian (N : ℕ) (G : Type) [Group G] [Fintype G]
    (e : G ≃ Fin N) (hcomm : ∀ u v : G, Commute u v) (g : ℕ) :
    pg (Latin.ofGroup N G e) g = 1 := by
  have hN : N ≠ 0 := by
    have hcard : Fintype.card G = N := by simpa using Fintype.card_congr e
    rw [← hcard]
    exact Fintype.card_ne_zero
  unfold pg
  rw [pgCount_ofGroup_abelian N G e hcomm, show pgDen N g = N ^ (4 * g) from rfl]
  have hden : ((N ^ (4 * g) : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast pow_ne_zero (4 * g) hN
  exact div_self hden

/-! ## 8. 外部桥：Mednykh 公式（外部定理，**本文件不证明**）

Mednykh 公式 `p_g = (1/N) ∑_d m_d d^{2-2g}` 是外部表示论结果。本文件只把它作为
显式假设 `MednykhHolds` 使用，绝不把它当作本地已证定理。 -/

/-- **外部定理（Mednykh 公式）的条件形式**（本文件不证明该定理）：
群表第 `g` 次多重交换子试验满足 `p_g = (1/N) ∑_d m_d d^{2-2g}`，
其中 `m_d` 是维数为 `d` 的不可约表示的重数，`d` 取 `1, …, ⌊√N⌋`。
本谓词只用于把外部结论作为显式假设传给 `pg_of_mednykh`。 -/
def MednykhHolds (L : Latin N) (mult : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, pg L g =
    (∑ d ∈ Finset.Icc 1 (Nat.sqrt N), (mult d : ℚ) * (d : ℚ) ^ (2 - 2 * (g : ℤ))) /
      (N : ℚ)

/-- 外部桥（条件版）：把 Mednykh 公式（外部定理）作为显式假设 `hmed`，
得到题书 §D2 的“点权矩”形式 `p_g = ∑_d w_d (1/d²)^g`，其中 `w_d = m_d d²/N`。
结论完全由假设 `hmed` 推出；本文件**不证明** Mednykh 公式本身。 -/
theorem pg_of_mednykh (L : Latin N) (mult : ℕ → ℕ) (hmed : MednykhHolds L mult) (g : ℕ) :
    pg L g = ∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
      ((mult d : ℚ) * (d : ℚ) ^ 2 / (N : ℚ)) * (((d : ℚ) ^ 2)⁻¹) ^ g := by
  rw [hmed g, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro d hd
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hdpos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd1
  have hdne : (d : ℚ) ≠ 0 := ne_of_gt hdpos
  have hpow : (d : ℚ) ^ (2 - 2 * (g : ℤ)) = (d : ℚ) ^ 2 * (((d : ℚ) ^ 2)⁻¹) ^ g := by
    rw [zpow_sub₀ hdne, zpow_mul, zpow_natCast, div_eq_mul_inv, ← inv_pow]
    rfl
  rw [hpow]
  ring

/-! ## 9. D3 接口：`p_0, …, p_{D-1}` 的 Vandermonde 恢复 -/

/-- D3 接口桥：若 `p_g` 的实数值序列写成候选节点 `1/d²`（`d = 1, …, D`）上的点权矩，
则权重（从而维数重数）由 `p_0, …, p_{D-1}` 唯一决定。这里直接调用
`DegreeBounds.exists_weights_reconstruction_inv_sq` 的 Vandermonde 可逆性，不重复造轮子。
补充（docstring，不作定理）：在 Mednykh 假设下权重是 `w_d = m_d d²/N`，
于是 `m_d = N w_d / d²`，即 D3 的“维数重数恢复”。 -/
theorem pg_moment_weights_unique (L : Latin N) (D : ℕ) :
    ∃! w : Fin D → ℝ, ∀ g : Fin D,
      (pg L (g : ℕ) : ℝ) =
        ∑ d : Fin D, ((1 : ℝ) / ((d : ℝ) + 1) ^ 2) ^ (g : ℕ) * w d := by
  obtain ⟨w, hw, huniq⟩ :=
    exists_weights_reconstruction_inv_sq (fun g : Fin D => (pg L (g : ℕ) : ℝ))
  exact ⟨w, fun g => (hw g).symm, fun w' hw' => huniq w' (fun g => (hw' g).symm)⟩

end MathlibEnv.V5


/-
## 完成状态与边界

* 本文件所有定理均已完成，**无 PARTIAL 条目**；编译通过（`lake env lean`，退出码 0）。
* Mednykh 公式是**外部定理**，本文件不证明它：它只以 `MednykhHolds` 的显式假设形式出现在
  条件定理 `pg_of_mednykh` 中（docstring 已注明）。本文件不声称任何维数重数、张量秩或
  资源量结论。
* D3 的 Vandermonde 恢复接口在 `DegreeBounds`（`exists_weights_reconstruction_inv_sq`），
  `pg_moment_weights_unique` 是接到该接口的桥接定理；恢复算法本身不在本文件重复实现。
-/
