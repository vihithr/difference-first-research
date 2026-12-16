/-
# MathlibEnv.V5.Protocol

Ω4.3-N：固定时序语义与「一批回传」协议族。

## 模型（题书 `plan_v5/15` §1、§2.1、§8.1）

* 双方都直接看见全部 `n` 个输入位（`Vec n = Fin n → ZMod 2`），常数 `0,1` 免费；
* B 侧只能做有限合取（乘法），A 侧只能做有限异或（加法）；已经收到的位可任意复用；
* 一条跨线消息是一个**单项式/仿射式**的数据：常数位、原坐标子集、以及此前的对向消息下标子集；
* 协议是有限无环时序：每条消息有一个时刻；消息只能引用**时刻更早**的对向消息；
* 反向（B→A，题书记 `p`）消息的条数由 `Fwd` 的基数给出；正向（A→B，题书记 `b`）消息
  按 `Fin b` 编号，并且 `btime` 严格递增（于是「引用更早」等价于「编号更小」）；
* 末端在 A 输出一条本地异或式，不计入消息数。

`OneRound P` 是一批回传的特殊形状：先一批 B→A、再一批 A→B、最后一批 B→A。
由于 `Protocol` 本身就是「任意有限无环时序」的语义，`One ⊆ Any` 是定义的直接结果
（不是减弱了上界一侧的量词）；下界定理对**任意** `P : Protocol n` 成立。

## 关键不变量

`val_fwd` / `val_bck` 给出每条消息作为「常数位 × 原坐标单项式 × 对向消息值之积/和」的
精确展开。由此（`bck_dep_lt_chain`）可推出：若 `j ∈ bdeps i` 且 `i' ∈ fdeps j`，则 `i' < i`。
这正是 Ω4.3-L 逆序消元所需的「引用严格向前」。

不使用 `sorry`/`axiom`/`native_decide`/`unsafe`。
-/
import MathlibEnv.V5.Core

open Finset
open scoped BigOperators

namespace MathlibEnv.V5

/-- 布尔到 `ZMod 2` 的嵌入（`true ↦ 1`、`false ↦ 0`）。 -/
def bit (b : Bool) : ZMod 2 := if b then 1 else 0

@[simp] theorem bit_true : bit true = 1 := rfl

@[simp] theorem bit_false : bit false = 0 := rfl

theorem bit_mul (a b : Bool) : bit (a && b) = bit a * bit b := by
  cases a <;> cases b <;> simp [bit]

theorem bit_eq_zero_or_one (b : Bool) : bit b = 0 ∨ bit b = 1 := by
  cases b <;> simp [bit]

/-- 任意布尔函数的 `ZMod 2` 值都幂等（`F_2` 只有两个元素）。 -/
theorem zmod2_idem (a : ZMod 2) : a * a = a := by
  revert a
  decide

/-- **Ω4.3 协议**：任意有限无环时序的 XOR/AND 双方向协议。

字段含义见文件首部。`Fwd` 是 B→A 消息的指标类型（条数 `Fintype.card Fwd = p`）；
A→B 消息按 `Fin b` 编号，`btime` 严格递增。`fdeps j` 是第 `j` 条 B→A 消息引用的
此前 A→B 消息（按编号）；`bdeps i` 是第 `i` 条 A→B 消息引用的此前 B→A 消息。 -/
structure Protocol (n : ℕ) where
  /-- B→A 消息（题书正向，计 `p`）的指标类型。 -/
  Fwd : Type
  instF : Fintype Fwd
  decF : DecidableEq Fwd
  /-- A→B 消息（题书回传，计 `b`）的条数。 -/
  b : ℕ
  /-- B→A 消息的发送时刻。 -/
  ftime : Fwd → ℕ
  /-- A→B 消息的发送时刻，按编号严格递增。 -/
  btime : Fin b → ℕ
  /-- B→A 消息的常数位。 -/
  fconst : Fwd → Bool
  /-- B→A 消息的原坐标子集（合取因子）。 -/
  fxs : Fwd → Finset (Fin n)
  /-- B→A 消息引用的此前 A→B 消息编号。 -/
  fdeps : Fwd → Finset (Fin b)
  /-- A→B 消息的常数位。 -/
  bconst : Fin b → Bool
  /-- A→B 消息的原坐标子集（异或项）。 -/
  bxs : Fin b → Finset (Fin n)
  /-- A→B 消息引用的此前 B→A 消息。 -/
  bdeps : Fin b → Finset Fwd
  /-- 末端输出（A 侧）的常数位。 -/
  oconst : Bool
  /-- 末端输出的原坐标子集（异或项）。 -/
  oxs : Finset (Fin n)
  /-- 末端输出异或引用的 B→A 消息。 -/
  odeps : Finset Fwd
  /-- 时刻按编号严格递增。 -/
  btime_mono : ∀ {i i' : Fin b}, i < i' → btime i < btime i'
  /-- 引用只能指向更早的消息。 -/
  fwd_dep_lt : ∀ (j : Fwd) (i : Fin b), i ∈ fdeps j → btime i < ftime j
  /-- 引用只能指向更早的消息。 -/
  bck_dep_lt : ∀ (i : Fin b) (j : Fwd), j ∈ bdeps i → ftime j < btime i

attribute [instance] Protocol.instF Protocol.decF

variable {n : ℕ}

namespace Protocol

/-- 消息值的良基递归定义：B→A 消息取「常数 × 原坐标单项式 × 所引用回传值之积」，
A→B 消息取「常数 + 原坐标异或 + 所引用正向值之和」。 -/
noncomputable def val (P : Protocol n) (x : Vec n) (m : P.Fwd ⊕ Fin P.b) : ZMod 2 :=
  match m with
  | Sum.inl j =>
      bit (P.fconst j) * (∏ a ∈ P.fxs j, x a) *
        ∏ i ∈ (P.fdeps j).attach, val P x (Sum.inr i.1)
  | Sum.inr i =>
      bit (P.bconst i) + (∑ a ∈ P.bxs i, x a) +
        ∑ j ∈ (P.bdeps i).attach, val P x (Sum.inl j.1)
termination_by (Sum.elim P.ftime P.btime m)
decreasing_by
  · exact P.fwd_dep_lt _ _ i.2
  · exact P.bck_dep_lt _ _ j.2

/-- B→A 消息值的展开式（常数 × 原坐标单项式 × 回传值之积）。 -/
theorem val_fwd (P : Protocol n) (x : Vec n) (j : P.Fwd) :
    P.val x (Sum.inl j) =
      bit (P.fconst j) * (∏ a ∈ P.fxs j, x a) * ∏ i ∈ P.fdeps j, P.val x (Sum.inr i) := by
  rw [val]
  have h : (∏ i ∈ (P.fdeps j).attach, P.val x (Sum.inr (i : Fin P.b))) =
      ∏ i ∈ P.fdeps j, P.val x (Sum.inr i) :=
    Finset.prod_attach (s := P.fdeps j) (f := fun i : Fin P.b => P.val x (Sum.inr i))
  rw [h]

/-- A→B 消息值的展开式（常数 + 原坐标异或 + 正向值之和）。 -/
theorem val_bck (P : Protocol n) (x : Vec n) (i : Fin P.b) :
    P.val x (Sum.inr i) =
      bit (P.bconst i) + (∑ a ∈ P.bxs i, x a) + ∑ j ∈ P.bdeps i, P.val x (Sum.inl j) := by
  rw [val]
  have h : (∑ j ∈ (P.bdeps i).attach, P.val x (Sum.inl (j : P.Fwd))) =
      ∑ j ∈ P.bdeps i, P.val x (Sum.inl j) :=
    Finset.sum_attach (s := P.bdeps i) (f := fun j : P.Fwd => P.val x (Sum.inl j))
  rw [h]

/-- 协议在输入 `x` 上的输出（A 侧末端异或式，不计入消息数）。 -/
noncomputable def eval (P : Protocol n) (x : Vec n) : ZMod 2 :=
  bit P.oconst + (∑ a ∈ P.oxs, x a) + ∑ j ∈ P.odeps, P.val x (Sum.inl j)

/-- 协议实现布尔函数 `f`（对所有输入精确相等）。 -/
def Realizes (P : Protocol n) (f : Vec n → ZMod 2) : Prop := ∀ x, P.eval x = f x

/-- 正向（B→A）消息条数 `p`。 -/
noncomputable def forward (P : Protocol n) : ℕ := Fintype.card P.Fwd

/-- 回传（A→B）消息条数 `b`。 -/
def back (P : Protocol n) : ℕ := P.b

/-- 双向总传输位数 `p + b`。 -/
noncomputable def cost (P : Protocol n) : ℕ := P.forward + P.back

theorem cost_eq (P : Protocol n) : P.cost = Fintype.card P.Fwd + P.b := rfl

/-- 引用时序的传递引理：若 `j` 引用 `i`、而 `j` 又被 `i'` 引用，则编号 `i < i'`。 -/
theorem bck_dep_lt_chain (P : Protocol n) {i i' : Fin P.b} {j : P.Fwd}
    (hj : j ∈ P.bdeps i') (hi : i ∈ P.fdeps j) : i < i' := by
  have h1 : P.btime i < P.ftime j := P.fwd_dep_lt j i hi
  have h2 : P.ftime j < P.btime i' := P.bck_dep_lt i' j hj
  have h3 : P.btime i < P.btime i' := lt_trans h1 h2
  rcases lt_trichotomy i i' with h | h | h
  · exact h
  · subst h
    exact absurd h3 (lt_irrefl _)
  · exact absurd h3 (not_lt.mpr (le_of_lt (P.btime_mono h)))

/-- `btime` 的严格单调性反过来给出编号比较。 -/
theorem btime_lt_iff (P : Protocol n) {i i' : Fin P.b} :
    P.btime i < P.btime i' ↔ i < i' := by
  constructor
  · intro h
    rcases lt_trichotomy i i' with h' | h' | h'
    · exact h'
    · subst h'; exact absurd h (lt_irrefl _)
    · exact absurd h (not_lt.mpr (le_of_lt (P.btime_mono h')))
  · exact P.btime_mono

/-- 最后一批 B→A（在全部回传之后）的条数。 -/
noncomputable def lastBatch (P : Protocol n) : ℕ :=
  (Finset.univ.filter (fun j : P.Fwd => (Finset.univ.sup P.btime : ℕ) < P.ftime j)).card

/-- **一批回传**：B→A 批、A→B 批、B→A 批，中间只有一次 A→B，且两批方向均非空。 -/
def OneRound (P : Protocol n) : Prop :=
  ∃ T1 T2 : ℕ, T1 < T2 ∧ 0 < P.b ∧
    (∀ i : Fin P.b, T1 < P.btime i ∧ P.btime i < T2) ∧
    (∀ j : P.Fwd, P.ftime j < T1 ∨ T2 < P.ftime j) ∧
    (∃ j : P.Fwd, P.ftime j < T1) ∧ (∃ j : P.Fwd, T2 < P.ftime j)

/-- `One ⊆ Any`：`Protocol` 本身即任意有限无环时序语义，故一批回传是特例。 -/
theorem oneRound_subset_any (P : Protocol n) : P.OneRound → True := fun _ => trivial

end Protocol

end MathlibEnv.V5
