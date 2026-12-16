import MathlibEnv.V5.Core

/-
# MathlibEnv.V5.Groups

群表桥与 C1 核心（题书 14 号 §C1，简报 §2.2）。本文件是 rank/moments/examples 的**前置模块**，
接口尽量稳定：只依赖 `MathlibEnv.V5.Core`，不改动 Core/Protocol。

## 交付内容

* `grpDelta a b = a * b⁻¹`：群表相对变化的群侧原型；
* `Latin.ofGroup N G e`：有限群 `G`（编码 `e : G ≃ Fin N`）的左乘群表，
  行 `x` 为置换 `g ↦ e (e.symm x * g)` 传输到 `Fin N`，列双射由消去律；
  点值公式 `Latin.ofGroup_row`：`(ofGroup N G e).row x y = e (e.symm x * e.symm y)`；
* `Latin.delta_ofGroup_apply`：`Δ_{a,b}` 的作用是左乘 `e.symm a * (e.symm b)⁻¹`；
* **C1 主公式**：`commCount (ofGroup N G e) = N² * #{(u,v) : G × G // Commute u v}`
  （`commCount_ofGroup`；无 `DecidableEq` 假设的 `Nat.card` 版本 `commCount_ofGroup_natCard`），
  再借 Mathlib 的类方程 `card_comm_eq_card_conjClasses_mul_card` 得
  `commCount = N³ * #ConjClasses G`（`commCount_ofGroup_conjClasses`）；
* 阿贝尔群的交换对数 `= N²` 一般引理（`commutingPairs_card_abelian`），
  配合主公式得阿贝尔群表的 `commCount = N⁴`（`commCount_ofGroup_abelian`；
  覆盖题书 A3 表的 `E = (ZMod 2)³` 行：`8⁴ = 4096`；`Z6` 同理）；
  `S3`（`Equiv.Perm (Fin 3)`）上 `commCount = 648`（`perm3_commCount`，
  以 `decide` 验证 36 个有序对的交换数 18）。

## 边界

外部表示论/精确秩桥（B2、C2a 的 `R_C(T_G) ≥ N(2−p)` 等）**不在本文件**。
本文件不声称任何张量秩结论。

本文件不含任何未完成的证明步骤，也不引入额外公理或非安全特性。
-/

open Finset

namespace MathlibEnv.V5

/-! ## 0. 群侧原型 -/

/-- 群表相对变化的群侧原型：`grpDelta a b = a * b⁻¹`。 -/
def grpDelta {G : Type*} [Group G] (a b : G) : G := a * b⁻¹

namespace Latin

variable {N : ℕ}

/-! ## 1. 左乘置换与有限群表 `Latin.ofGroup` -/

/-- 左乘 `g ↦ u * g` 经编码 `e : G ≃ Fin N` 传输到 `Fin N` 的置换。 -/
noncomputable def grpLperm {G : Type*} [Group G] (e : G ≃ Fin N) (u : G) :
    Equiv.Perm (Fin N) where
  toFun y := e (u * e.symm y)
  invFun y := e (u⁻¹ * e.symm y)
  left_inv y := by simp
  right_inv y := by simp

/-- `grpLperm` 的点值公式。 -/
theorem grpLperm_apply {G : Type*} [Group G] (e : G ≃ Fin N) (u : G) (y : Fin N) :
    grpLperm e u y = e (u * e.symm y) := rfl

/-- 左乘置换族作为幺半群同态 `G →* Equiv.Perm (Fin N)`。 -/
noncomputable def grpLpermHom {G : Type*} [Group G] (e : G ≃ Fin N) :
    G →* Equiv.Perm (Fin N) where
  toFun := grpLperm e
  map_one' := by
    ext y
    simp [grpLperm]
  map_mul' u v := by
    ext y
    simp [grpLperm, mul_assoc]

/-- `grpLpermHom` 的点值公式。 -/
theorem grpLpermHom_apply {G : Type*} [Group G] (e : G ≃ Fin N) (u : G) (y : Fin N) :
    grpLpermHom e u y = e (u * e.symm y) := rfl

/-- 编码把左乘族与置换族一一对应：`grpLpermHom` 是单射。 -/
theorem grpLpermHom_injective {G : Type*} [Group G] (e : G ≃ Fin N) :
    Function.Injective (grpLpermHom e) := by
  intro u v h
  have h3 : e u = e v := by
    have h4 : (grpLpermHom e u : Fin N → Fin N) (e 1) = (grpLpermHom e v : Fin N → Fin N) (e 1) :=
      congrFun (congrArg (fun f : Equiv.Perm (Fin N) => (f : Fin N → Fin N)) h) (e 1)
    simpa [grpLpermHom, grpLperm] using h4
  exact e.injective h3

/-- 两个左乘置换交换当且仅当对应的群元素交换。 -/
theorem grpLpermHom_commute_iff {G : Type*} [Group G] (e : G ≃ Fin N) (u v : G) :
    Commute (grpLpermHom e u) (grpLpermHom e v) ↔ Commute u v := by
  constructor
  · intro h
    have h2 : grpLpermHom e (u * v) = grpLpermHom e (v * u) := by
      rw [map_mul, map_mul, Commute.eq h]
    exact grpLpermHom_injective e h2
  · intro h
    show grpLpermHom e u * grpLpermHom e v = grpLpermHom e v * grpLpermHom e u
    rw [← map_mul, ← map_mul, Commute.eq h]

/-- 有限群表：行 `x` 为左乘 `e.symm x` 经编码 `e` 传输到 `Fin N` 的置换。
列双射由消去律：`x ↦ e (e.symm x * e.symm y)` 的逆是 `x ↦ e (e.symm x * (e.symm y)⁻¹)`。 -/
noncomputable def ofGroup (N : ℕ) (G : Type) [Group G] [Fintype G] (e : G ≃ Fin N) :
    Latin N where
  row x := grpLpermHom e (e.symm x)
  col y := by
    show Function.Bijective (fun x : Fin N => e (e.symm x * e.symm y))
    refine ⟨?_, ?_⟩
    · intro x1 x2 hx
      have h : e.symm x1 * e.symm y = e.symm x2 * e.symm y := by simpa using hx
      exact e.symm.injective (mul_right_cancel h)
    · intro z
      refine ⟨e (e.symm z * (e.symm y)⁻¹), ?_⟩
      simp [mul_assoc]

/-- 群表的点值公式：行 `x` 在列 `y` 的输出是 `e (e.symm x * e.symm y)`。 -/
theorem ofGroup_row (N : ℕ) (G : Type) [Group G] [Fintype G] (e : G ≃ Fin N)
    (x y : Fin N) :
    (ofGroup N G e).row x y = e (e.symm x * e.symm y) := rfl

/-- 群表相对变化 `Δ_{a,b}` 的群侧封闭形式：左乘 `e.symm a * (e.symm b)⁻¹`。 -/
theorem delta_ofGroup_eq (N : ℕ) (G : Type) [Group G] [Fintype G] (e : G ≃ Fin N)
    (a b : Fin N) :
    (ofGroup N G e).delta a b = grpLpermHom e (e.symm a * (e.symm b)⁻¹) := by
  show (ofGroup N G e).row a * ((ofGroup N G e).row b)⁻¹ = _
  rw [show (ofGroup N G e).row a = grpLpermHom e (e.symm a) from rfl,
    show (ofGroup N G e).row b = grpLpermHom e (e.symm b) from rfl,
    ← map_inv, ← map_mul]

/-- `Δ_{a,b}` 的作用：在输出 `z` 上等于左乘 `e.symm a * (e.symm b)⁻¹`。 -/
theorem delta_ofGroup_apply (N : ℕ) (G : Type) [Group G] [Fintype G] (e : G ≃ Fin N)
    (a b z : Fin N) :
    (ofGroup N G e).delta a b z = e (grpDelta (e.symm a) (e.symm b) * e.symm z) := by
  rw [delta_ofGroup_eq]
  rfl

/-- 两个相对变化交换当且仅当对应的群元素交换。 -/
theorem commute_delta_ofGroup_iff (N : ℕ) (G : Type) [Group G] [Fintype G] (e : G ≃ Fin N)
    (a b c d : Fin N) :
    Commute ((ofGroup N G e).delta a b) ((ofGroup N G e).delta c d) ↔
      Commute (e.symm a * (e.symm b)⁻¹) (e.symm c * (e.symm d)⁻¹) := by
  rw [delta_ofGroup_eq, delta_ofGroup_eq]
  exact grpLpermHom_commute_iff e _ _

/-! ## 2. 消去观察坐标：四元组计数（C1 主公式）

计数路线：`Δ_{a,b} = 左乘 (e.symm a * (e.symm b)⁻¹)`；映射
`(a,b) ↦ (e.symm a * (e.symm b)⁻¹, e.symm b)` 是 `Fin N × Fin N ≃ G × G`（消去律），
故四个行号的有序组与 `(u,w) × (v,t)` 一一对应，交换条件只落在 `(u,v)` 上；
于是可交换四元组数 `= N² · #{(u,v) // Commute u v}`。 -/

/-- 行列对消去律双射：`(a,b) ↦ (e.symm a * (e.symm b)⁻¹, e.symm b)`，逆为 `(u,w) ↦ (e (u*w), e w)`。 -/
noncomputable def grpPairEquiv {G : Type*} [Group G] (e : G ≃ Fin N) :
    Fin N × Fin N ≃ G × G where
  toFun p := (e.symm p.1 * (e.symm p.2)⁻¹, e.symm p.2)
  invFun p := (e (p.1 * p.2), e p.2)
  left_inv p := by
    rcases p with ⟨a, b⟩
    simp
  right_inv p := by
    rcases p with ⟨u, w⟩
    simp

/-- 四元组 `(a,b,c,d) ↦ ((ab⁻¹, b), (cd⁻¹, d))`：两次消去律双射的乘积。 -/
noncomputable def grpQuadToPairEquiv {G : Type*} [Group G] (e : G ≃ Fin N) :
    Fin N × Fin N × Fin N × Fin N ≃ (G × G) × (G × G) :=
  (Equiv.prodAssoc (Fin N) (Fin N) (Fin N × Fin N)).symm.trans
    (Equiv.prodCongr (grpPairEquiv e) (grpPairEquiv e))

/-- 把 `((u,w),(v,t))` 重排成 `((u,v),(w,t))`，从而把可交换条件隔离在第一分量。 -/
noncomputable def grpCommPairEquiv {G : Type*} [Group G] :
    {z : (G × G) × (G × G) // Commute z.1.1 z.2.1} ≃
      ({p : G × G // Commute p.1 p.2} × G × G) where
  toFun z := ((⟨(z.1.1.1, z.1.2.1), z.2⟩ : {p : G × G // Commute p.1 p.2}), (z.1.1.2, z.1.2.2))
  invFun p := ⟨((p.1.1.1, p.2.1), (p.1.1.2, p.2.2)), p.1.2⟩
  left_inv z := by
    rcases z with ⟨⟨⟨u, w⟩, ⟨v, t⟩⟩, h⟩
    rfl
  right_inv p := by
    rcases p with ⟨⟨⟨u, v⟩, h⟩, ⟨w, t⟩⟩
    rfl

/-- C1 计数双射：可交换的行四元组与「可交换的群对 × G × G」等势。 -/
noncomputable def grpCommCountEquiv (N : ℕ) (G : Type) [Group G] [Fintype G] (e : G ≃ Fin N) :
    {q : Fin N × Fin N × Fin N × Fin N //
      Commute ((ofGroup N G e).delta q.1 q.2.1) ((ofGroup N G e).delta q.2.2.1 q.2.2.2)} ≃
      ({p : G × G // Commute p.1 p.2} × G × G) :=
  (Equiv.subtypeEquiv (grpQuadToPairEquiv e) (fun q =>
    commute_delta_ofGroup_iff N G e q.1 q.2.1 q.2.2.1 q.2.2.2)).trans grpCommPairEquiv

/-- `commCount` 的 `Nat.card` 形式：不需要任何可判定性实例。
（先证此式，再在文件后部引入 `Decidable (Commute _ _)` 实例，
使 `Fintype.card` 版本与 `commCount` 定义内部的实例一致。） -/
theorem commCount_eq_natCard {N : ℕ} (L : Latin N) :
    commCount L = Nat.card {q : Fin N × Fin N × Fin N × Fin N //
      Commute (L.delta q.1 q.2.1) (L.delta q.2.2.1 q.2.2.2)} := by
  classical
  unfold commCount
  exact (Nat.card_eq_fintype_card).symm

/-- C1 主公式（`Nat.card` 形式，不需要 `DecidableEq`）：
群表的可交换相对变化计数 `= N² · #{(u,v) : G × G // Commute u v}`。 -/
theorem commCount_ofGroup_natCard (N : ℕ) (G : Type) [Group G] [Fintype G] (e : G ≃ Fin N) :
    commCount (ofGroup N G e) = N ^ 2 * Nat.card {p : G × G // Commute p.1 p.2} := by
  have hquad : commCount (ofGroup N G e) =
      Nat.card ({p : G × G // Commute p.1 p.2} × G × G) := by
    rw [commCount_eq_natCard]
    exact Nat.card_congr (grpCommCountEquiv N G e)
  rw [hquad, Nat.card_prod, Nat.card_prod]
  have hG : Nat.card G = N := by
    rw [Nat.card_congr e]
    simp
  rw [hG]
  ring

/-! ## 3. 可判定性实例与 `Fintype.card` 形式

Mathlib 的 `Commute` 是普通 `def`（`Commute a b = a * b = b * a`），实例搜索不会展开它，
故 `Fintype {p : G × G // Commute p.1 p.2}` 之类的类型在陈述里需要显式实例。 -/

/-- `Commute` 的可判定实例：`DecidableEq` 下交换性可判定。
该实例只匹配 `Decidable (Commute _ _)` 形状的目标，不影响其它可判定性问题。 -/
instance instDecidableCommute {G : Type*} [Mul G] [DecidableEq G] (a b : G) :
    Decidable (Commute a b) :=
  decidable_of_iff (a * b = b * a) (commute_iff_eq a b).symm

/-- C1 主公式（`Fintype.card` 形式）：
`commCount (ofGroup N G e) = N² · #{(u,v) : G × G // Commute u v}`。 -/
theorem commCount_ofGroup (N : ℕ) (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (e : G ≃ Fin N) :
    commCount (ofGroup N G e) = N ^ 2 * Fintype.card {p : G × G // Commute p.1 p.2} := by
  rw [commCount_ofGroup_natCard N G e]
  congr 1
  exact Nat.card_eq_fintype_card (α := {p : G × G // Commute p.1 p.2})

/-- 类方程形式：交换对数 `= #ConjClasses G · N`。 -/
theorem commutingPairs_card_conjClasses (N : ℕ) (G : Type) [Group G] [Fintype G]
    [DecidableEq G] (e : G ≃ Fin N) :
    Fintype.card {p : G × G // Commute p.1 p.2} = Fintype.card (ConjClasses G) * N := by
  have h := card_comm_eq_card_conjClasses_mul_card G
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  rw [h]
  have hG : Fintype.card G = N := by
    simpa using Fintype.card_congr e
  rw [hG]

/-- C1 主公式的共轭类形式：`commCount = N³ · #ConjClasses G`。 -/
theorem commCount_ofGroup_conjClasses (N : ℕ) (G : Type) [Group G] [Fintype G]
    [DecidableEq G] (e : G ≃ Fin N) :
    commCount (ofGroup N G e) = N ^ 3 * Fintype.card (ConjClasses G) := by
  rw [commCount_ofGroup N G e, commutingPairs_card_conjClasses N G e]
  ring

/-! ## 4. 阿贝尔群与 `S₃` 的显式检验 -/

/-- 阿贝尔群：交换对数 `= N²`（`e : G ≃ Fin N`）。 -/
theorem commutingPairs_card_abelian (N : ℕ) (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (hcomm : ∀ a b : G, Commute a b) (e : G ≃ Fin N) :
    Fintype.card {p : G × G // Commute p.1 p.2} = N ^ 2 := by
  have hsub : Fintype.card {p : G × G // Commute p.1 p.2} = Fintype.card (G × G) :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv (fun p : G × G => hcomm p.1 p.2))
  rw [hsub, Fintype.card_prod]
  have hG : Fintype.card G = N := by
    simpa using Fintype.card_congr e
  rw [hG]
  ring

/-- 阿贝尔群表的 C1 计数：`commCount = N⁴`（例：`E = (ZMod 2)³` 给 `8⁴ = 4096`）。 -/
theorem commCount_ofGroup_abelian (N : ℕ) (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (hcomm : ∀ a b : G, Commute a b) (e : G ≃ Fin N) :
    commCount (ofGroup N G e) = N ^ 4 := by
  rw [commCount_ofGroup N G e, commutingPairs_card_abelian N G hcomm e]
  ring

/-- `S₃ = Equiv.Perm (Fin 3)` 的大小：`3! = 6`。 -/
theorem perm3_card : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  decide

/-- `S₃` 的交换对数：36 个有序对中恰有 18 个交换（对 36 个对做 `decide`）。 -/
theorem perm3_commutingPairs :
    Fintype.card {p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) // Commute p.1 p.2} = 18 := by
  decide

/-- `S₃` 群表的 C1 计数：`commCount = 6² · 18 = 648`。 -/
theorem perm3_commCount :
    commCount (ofGroup 6 (Equiv.Perm (Fin 3))
      ((Fintype.equivFin (Equiv.Perm (Fin 3))).trans (finCongr perm3_card))) = 648 := by
  rw [commCount_ofGroup, perm3_commutingPairs]
  norm_num

end Latin

end MathlibEnv.V5
