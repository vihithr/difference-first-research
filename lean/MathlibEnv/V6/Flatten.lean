/-
# MathlibEnv.V6.Flatten

Ω2（V5 的债）：把「双方局部门 DAG」按拓扑序展平成 V5 的 `Protocol`。

## 源语言（不预设正规化）

`LocalDAG n` 是一个**双方**的有限无环本地门电路：
* 每条线（门）`g : Fin k` 有归属方 `party g`（`A` 或 `B`）、门类型 `op g`（异或 / 与）、
  层号 `layer g`、直接引用的输入位集合 `vars g`、直接引用的更早门集合 `deps g`；
* `dep_lt` 给出拓扑序：被引用的门编号严格更小（于是 `Fin k` 的编号就是一条拓扑序）；
* `dep_layer` 给出层号也是拓扑序；
* `out` 是输出门。

**源语言本身允许任一方同时使用异或门与与门，也允许同方门链**，不假设源已正规化。
语义 `LocalDAG.value` 直接按门递归：异或门取（输入位的）和 +（所引用门值的）和，
与门取（输入位的）积 ×（所引用门值的）积。

## 展平（`Flattenable` 类）

V5 协议模型只允许「`A` 侧异或、`B` 侧与」。在 `Flattenable D`（每扇门的 `op` 与 `party`
一致，且输出门在 `A` 侧）下，展平做两件事：
1. **同方依赖内联**：`A` 侧异或子图按奇偶系数（`xcoef` / `ycoef`）化为仿射式，
   `B` 侧与子图按集合闭包（`closVars` / `closCross`）化为单项式（`ZMod 2` 乘法幂等）；
2. **跨方依赖成为消息**：每条门对应一条消息，时刻取其拓扑编号（`A` 侧乘 3 加 1、`B` 侧乘 3），
   于是跨方引用一定指向更早时刻，且回传消息的时刻严格递增。

主定理：
* `flatten_eval`：`(flatten D).eval x = D.value x D.out` 对**所有输入**成立；
* `flatten_counts`：正向消息数 = `B` 门数、回传消息数 = `A` 门数（扇出免费、复用不重复计费）；
* `flatten_support_le`：直接调用 V5 `feedback_support_le` 得 ANF 支撑上界。

不使用占位证明，不使用非安全特性。
-/
import MathlibEnv.V6.Core

open Finset
open scoped BigOperators
open MathlibEnv.V5

namespace MathlibEnv.V6

namespace Flatten

variable {n : ℕ}

/-! ## 1. 源语言：双方局部门 DAG -/

/-- 一方：`A` 侧算异或（`ZMod 2` 加法），`B` 侧算合取（乘法）。 -/
inductive Party where
  | A
  | B
  deriving DecidableEq, Repr

/-- 本地门类型。 -/
inductive GateOp where
  | opXor
  | opAnd
  deriving DecidableEq, Repr

/-- 侧纪律：`A` 侧异或、`B` 侧与。 -/
def sideOp : Party → GateOp
  | Party.A => GateOp.opXor
  | Party.B => GateOp.opAnd

/-- **双方局部门 DAG**（源语言；不预设正规化）。 -/
structure LocalDAG (n : ℕ) where
  /-- 门（线）数。 -/
  k : ℕ
  /-- 每条线所属一方。 -/
  party : Fin k → Party
  /-- 每条线的门类型。 -/
  op : Fin k → GateOp
  /-- 层号（也是拓扑序的一个见证）。 -/
  layer : Fin k → ℕ
  /-- 直接引用的输入位。 -/
  vars : Fin k → Finset (Fin n)
  /-- 直接引用的更早的门。 -/
  deps : Fin k → Finset (Fin k)
  /-- 拓扑序：被引用的门编号严格更小。 -/
  dep_lt : ∀ (g h : Fin k), h ∈ deps g → h < g
  /-- 层号沿依赖严格递增。 -/
  dep_layer : ∀ (g h : Fin k), h ∈ deps g → layer h < layer g
  /-- 输出门。 -/
  out : Fin k

/-- 时刻缩放的算术辅助（纯 `ℕ` 变量，便于 `omega`）。 -/
theorem three_mul_lt_pred {a b : ℕ} (h : a < b) : 3 * a < 3 * b - 1 := by omega

theorem three_mul_lt_succ {a b : ℕ} (h : a ≤ b) : 3 * a < 3 * b + 1 := by omega

theorem three_mul_succ_lt_pred {a b : ℕ} (h : a < b) : 3 * a + 1 < 3 * b - 1 := by omega

theorem three_mul_succ_lt {a b : ℕ} (h : a < b) : 3 * a + 1 < 3 * b := by omega

theorem three_mul_pred_lt {a b : ℕ} (h : a ≤ b) (ha : 1 ≤ a) : 3 * a - 1 < 3 * b := by omega

theorem three_mul_lt {a b : ℕ} (h : a < b) : 3 * a < 3 * b := by omega

theorem three_mul_succ_lt_succ {a b : ℕ} (h : a < b) : 3 * a + 1 < 3 * b + 1 := by omega

namespace LocalDAG

variable {n : ℕ}

/-! ## 2. 同方依赖的传递闭包 -/

/-- 同方直接依赖（用于内联）。 -/
def sameDeps (D : LocalDAG n) (g : Fin D.k) : Finset (Fin D.k) :=
  (D.deps g).filter (fun h => D.party h = D.party g)

/-- 同方依赖的传递闭包（含门自身）。这是「局部子图」的精确指标集。 -/
noncomputable def clos (D : LocalDAG n) (g : Fin D.k) : Finset (Fin D.k) :=
  insert g ((D.sameDeps g).attach.biUnion (fun h => clos D h.1))
termination_by g.val
decreasing_by
  exact Fin.lt_def.mp (D.dep_lt g h.1 (Finset.mem_filter.mp h.2).1)

/-- 闭包中的门编号不超过根门编号。 -/
theorem clos_le (D : LocalDAG n) : ∀ (g : Fin D.k) (h : Fin D.k), h ∈ D.clos g → h ≤ g := by
  intro g
  induction g using clos.induct with
  | case1 x ih =>
    intro h hh
    rw [clos] at hh
    rcases Finset.mem_insert.mp hh with hx | hh
    · rw [hx]
    · rcases Finset.mem_biUnion.mp hh with ⟨y, _hy, hxy⟩
      exact le_trans (ih y h hxy) (le_of_lt (D.dep_lt x y (Finset.mem_filter.mp y.2).1))

/-- 闭包中的门与根门同方。 -/
theorem clos_party (D : LocalDAG n) :
    ∀ (g h : Fin D.k), h ∈ D.clos g → D.party h = D.party g := by
  intro g
  induction g using clos.induct with
  | case1 x ih =>
    intro h hh
    rw [clos] at hh
    rcases Finset.mem_insert.mp hh with hx | hh
    · rw [hx]
    · rcases Finset.mem_biUnion.mp hh with ⟨y, _hy, hxy⟩
      exact (ih y h hxy).trans (Finset.mem_filter.mp y.2).2

/-- 闭包中被引用输入位的并：`B` 侧与子图内联后的单项式坐标集。 -/
noncomputable def closVars (D : LocalDAG n) (g : Fin D.k) : Finset (Fin n) :=
  (D.clos g).biUnion (fun h => D.vars h)

/-- 闭包中的跨方依赖并：内联后仍留在对侧的消息集。 -/
noncomputable def closCross (D : LocalDAG n) (g : Fin D.k) : Finset (Fin D.k) :=
  (D.clos g).biUnion (fun h => (D.deps h).filter (fun j => D.party j ≠ D.party h))

/-- 闭包展开式：`closVars` 满足「自身输入位 ∪ 同方依赖的 `closVars`」。 -/
theorem closVars_eq (D : LocalDAG n) (g : Fin D.k) :
    D.closVars g = D.vars g ∪ (D.sameDeps g).biUnion (fun h => D.closVars h) := by
  unfold closVars
  rw [clos, Finset.attach_biUnion, Finset.biUnion_insert, Finset.biUnion_biUnion]

/-- 闭包展开式：`closCross` 满足「自身跨方依赖 ∪ 同方依赖的 `closCross`」。 -/
theorem closCross_eq (D : LocalDAG n) (g : Fin D.k) :
    D.closCross g =
      (D.deps g).filter (fun j => D.party j ≠ D.party g) ∪
        (D.sameDeps g).biUnion (fun h => D.closCross h) := by
  unfold closCross
  rw [clos, Finset.attach_biUnion, Finset.biUnion_insert, Finset.biUnion_biUnion]

/-- 闭包中的跨方依赖编号严格小于根门编号。 -/
theorem closCross_lt (D : LocalDAG n) {g j : Fin D.k} (hj : j ∈ D.closCross g) :
    j.val < g.val := by
  unfold closCross at hj
  rcases Finset.mem_biUnion.mp hj with ⟨h, hh, hj'⟩
  have h1 : j < h := D.dep_lt h j (Finset.mem_filter.mp hj').1
  have h2 : h ≤ g := D.clos_le g h hh
  exact lt_of_lt_of_le h1 h2

/-- **二分闭包乘积**：`ZMod 2` 幂等下，`biUnion` 上的乘积等于逐块乘积之积。 -/
theorem prod_biUnion_of_idem {ι α : Type} [DecidableEq ι] [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (v : α → ZMod 2) :
    ∏ a ∈ s.biUnion t, v a = ∏ i ∈ s, ∏ a ∈ t i, v a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.biUnion_insert,
        MathlibEnv.V4.Omega.prod_union_of_idem v (fun a => MathlibEnv.V5.zmod2_idem (v a))
          (t i) (s.biUnion t),
        ih, Finset.prod_insert hi]

/-! ## 3. 源语言语义 -/

/-- 门值语义：异或门取「输入位之和 + 所引用门值之和」，与门取「输入位之积 × 所引用门值之积」。 -/
noncomputable def value (D : LocalDAG n) (x : Vec n) (g : Fin D.k) : ZMod 2 :=
  if D.op g = GateOp.opXor then
    (∑ a ∈ D.vars g, x a) + ∑ h ∈ (D.deps g).attach, value D x h.1
  else
    (∏ a ∈ D.vars g, x a) * ∏ h ∈ (D.deps g).attach, value D x h.1
termination_by g.val
decreasing_by
  all_goals exact Fin.lt_def.mp (D.dep_lt g h.1 h.2)

/-- 异或门的展开式。 -/
theorem value_xor (D : LocalDAG n) (x : Vec n) (g : Fin D.k)
    (h : D.op g = GateOp.opXor) :
    D.value x g = (∑ a ∈ D.vars g, x a) + ∑ h' ∈ D.deps g, D.value x h' := by
  rw [value]
  rw [h]
  rw [if_pos rfl]
  rw [Finset.sum_attach (s := D.deps g) (f := fun h' : Fin D.k => D.value x h')]

/-- 与门的展开式。 -/
theorem value_and (D : LocalDAG n) (x : Vec n) (g : Fin D.k)
    (h : D.op g = GateOp.opAnd) :
    D.value x g = (∏ a ∈ D.vars g, x a) * ∏ h' ∈ D.deps g, D.value x h' := by
  rw [value]
  rw [h]
  rw [if_neg (by decide)]
  rw [Finset.prod_attach (s := D.deps g) (f := fun h' : Fin D.k => D.value x h')]

/-! ## 4. 可展平类（侧纪律） -/

/-- **可展平类**：每扇门的门类型与所属方一致（`A` 侧异或、`B` 侧与），且输出门在 `A` 侧。
源语言不要求这一条；它正是 V5 协议模型允许的机制。 -/
def Flattenable (D : LocalDAG n) : Prop :=
  (∀ g : Fin D.k, D.op g = sideOp (D.party g)) ∧ D.party D.out = Party.A

/-- 可展平类中 `A` 侧门必是异或门。 -/
theorem op_of_party_A (D : LocalDAG n) (hF : D.Flattenable) {g : Fin D.k}
    (hg : D.party g = Party.A) : D.op g = GateOp.opXor := by
  have h := hF.1 g
  rw [hg] at h
  simpa [sideOp] using h

/-- 可展平类中 `B` 侧门必是与门。 -/
theorem op_of_party_B (D : LocalDAG n) (hF : D.Flattenable) {g : Fin D.k}
    (hg : D.party g = Party.B) : D.op g = GateOp.opAnd := by
  have h := hF.1 g
  rw [hg] at h
  simpa [sideOp] using h

/-! ## 5. `A` 侧：异或子图化为仿射式（奇偶系数） -/

/-- `A` 侧内联后的输入位奇偶系数。 -/
noncomputable def xcoef (D : LocalDAG n) (g : Fin D.k) : Fin n → ZMod 2 :=
  fun a =>
    (if a ∈ D.vars g then (1 : ZMod 2) else 0) +
      ∑ h ∈ (D.sameDeps g).attach, xcoef D h.1 a
termination_by g.val
decreasing_by
  exact Fin.lt_def.mp (D.dep_lt g h.1 (Finset.mem_filter.mp h.2).1)

/-- `A` 侧内联后的对侧消息奇偶系数。 -/
noncomputable def ycoef (D : LocalDAG n) (g : Fin D.k) : Fin D.k → ZMod 2 :=
  fun j =>
    (if j ∈ D.deps g ∧ D.party j ≠ D.party g then (1 : ZMod 2) else 0) +
      ∑ h ∈ (D.sameDeps g).attach, ycoef D h.1 j
termination_by g.val
decreasing_by
  exact Fin.lt_def.mp (D.dep_lt g h.1 (Finset.mem_filter.mp h.2).1)

/-- 奇偶系数的展开式。 -/
theorem xcoef_apply (D : LocalDAG n) (g : Fin D.k) (a : Fin n) :
    D.xcoef g a =
      (if a ∈ D.vars g then (1 : ZMod 2) else 0) +
        ∑ h ∈ (D.sameDeps g).attach, D.xcoef h.1 a := by
  rw [xcoef]

/-- 对侧消息奇偶系数的展开式。 -/
theorem ycoef_apply (D : LocalDAG n) (g j : Fin D.k) :
    D.ycoef g j =
      (if j ∈ D.deps g ∧ D.party j ≠ D.party g then (1 : ZMod 2) else 0) +
        ∑ h ∈ (D.sameDeps g).attach, D.ycoef h.1 j := by
  rw [ycoef]

/-- `A` 侧仿射式的输入位指标集（系数为 1 的位）。 -/
noncomputable abbrev inXorMask (D : LocalDAG n) (g : Fin D.k) : Finset (Fin n) :=
  Finset.univ.filter (fun a => D.xcoef g a = 1)

/-- `A` 侧仿射式的对侧消息指标集（系数为 1 的门）。 -/
noncomputable abbrev crossMask (D : LocalDAG n) (g : Fin D.k) : Finset (Fin D.k) :=
  Finset.univ.filter (fun j => D.ycoef g j = 1)

/-- 两个 `ZMod 2` 元素之和为 1 时必有一项为 1。 -/
theorem exists_one_of_sum_eq_one {ι : Type} (s : Finset ι) (f : ι → ZMod 2)
    (h : ∑ i ∈ s, f i = 1) : ∃ i ∈ s, f i = 1 := by
  by_contra hc
  have hzero : ∑ i ∈ s, f i = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rcases MathlibEnv.V4.zmod2_eq_zero_or_one (f i) with h0 | h1
    · exact h0
    · exact absurd h1 (fun h1' => hc ⟨i, hi, h1'⟩)
  rw [hzero] at h
  exact zero_ne_one h

/-- `ycoef` 为 1 的对侧门编号严格小于根门编号。 -/
theorem ycoef_lt (D : LocalDAG n) : ∀ (g j : Fin D.k), D.ycoef g j = 1 → j.val < g.val := by
  intro g
  induction g using ycoef.induct with
  | case1 x ih =>
    intro j hj
    rw [ycoef_apply] at hj
    by_cases hc : j ∈ D.deps x ∧ D.party j ≠ D.party x
    · exact Fin.lt_def.mp (D.dep_lt x j hc.1)
    · rw [if_neg hc, zero_add] at hj
      obtain ⟨h, _hh, hh1⟩ := exists_one_of_sum_eq_one _ _ hj
      exact lt_trans (ih h j hh1) (D.dep_lt x h.1 (Finset.mem_filter.mp h.2).1)

/-- `ycoef` 为 1 的对侧门与根门异方。 -/
theorem ycoef_ne (D : LocalDAG n) : ∀ (g j : Fin D.k), D.ycoef g j = 1 →
    D.party j ≠ D.party g := by
  intro g
  induction g using ycoef.induct with
  | case1 x ih =>
    intro j hj
    rw [ycoef_apply] at hj
    by_cases hc : j ∈ D.deps x ∧ D.party j ≠ D.party x
    · exact hc.2
    · rw [if_neg hc, zero_add] at hj
      obtain ⟨h, _hh, hh1⟩ := exists_one_of_sum_eq_one _ _ hj
      have hne := ih h j hh1
      have hparty : D.party h.1 = D.party x := (Finset.mem_filter.mp h.2).2
      rwa [hparty] at hne

/-- 交叉消息指标集的编号严格小于根门编号。 -/
theorem crossMask_lt (D : LocalDAG n) {g j : Fin D.k} (hj : j ∈ D.crossMask g) :
    j.val < g.val := by
  have hy : D.ycoef g j = 1 := (Finset.mem_filter.mp hj).2
  exact D.ycoef_lt g j hy

/-- 交叉消息与根门异方。 -/
theorem crossMask_ne (D : LocalDAG n) {g j : Fin D.k} (hj : j ∈ D.crossMask g) :
    D.party j ≠ D.party g := by
  have hy : D.ycoef g j = 1 := (Finset.mem_filter.mp hj).2
  exact D.ycoef_ne g j hy

/-! ## 6. 系数工具 -/

/-- 指示函数乘权重：`∑ i, [i ∈ s] * v i = ∑ i ∈ s, v i`。 -/
theorem indicator_mul_sum {ι : Type} [Fintype ι] [DecidableEq ι] (s : Finset ι)
    (v : ι → ZMod 2) :
    ∑ i, (if i ∈ s then (1 : ZMod 2) else 0) * v i = ∑ i ∈ s, v i := by
  classical
  have h1 : (∑ i, (if i ∈ s then (1 : ZMod 2) else 0) * v i) =
      ∑ i, if i ∈ s then v i else 0 :=
    Finset.sum_congr rfl (fun i _ => by by_cases h : i ∈ s <;> simp [h])
  rw [h1, ← Finset.sum_filter]
  have h2 : (Finset.univ.filter (fun i => i ∈ s)) = s := by
    ext i
    simp
  rw [h2]

/-- 掩码和改写成系数和：`∑ i ∈ {i | c i = 1}, v i = ∑ i, c i * v i`。 -/
theorem sum_mask {ι : Type} [Fintype ι] (c : ι → ZMod 2) (v : ι → ZMod 2) :
    ∑ i ∈ (Finset.univ.filter (fun i => c i = 1)), v i = ∑ i, c i * v i := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rcases MathlibEnv.V4.zmod2_eq_zero_or_one (c i) with h | h <;> simp [h]

/-- 两个同指标集的系数和合并成一个。 -/
theorem sum_mul_add {ι : Type} [Fintype ι] (c₁ c₂ v : ι → ZMod 2) :
    (∑ i, c₁ i * v i) + ∑ i, c₂ i * v i = ∑ i, (c₁ i + c₂ i) * v i := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

/-- 求和交换（一侧为全集）。 -/
theorem sum_comm_univ {ι κ : Type} [Fintype ι] (s : Finset κ) (f : κ → ι → ZMod 2) :
    ∑ h ∈ s, ∑ i, f h i = ∑ i, ∑ h ∈ s, f h i :=
  Finset.sum_comm (s := s) (t := Finset.univ) (f := f)

/-- 系数提出。 -/
theorem sum_mul_coeff {κ : Type} (s : Finset κ) (c : κ → ZMod 2) (v : ZMod 2) :
    ∑ h ∈ s, c h * v = (∑ h ∈ s, c h) * v :=
  (Finset.sum_mul s c v).symm

/-! ## 7. 逐门语义展开：`A` 侧仿射式、`B` 侧单项式 -/

/-- 展平正确性的逐门命题：`A` 侧门值 = 仿射式，`B` 侧门值 = 单项式。 -/
def ValueSpec (D : LocalDAG n) (g : Fin D.k) : Prop :=
  (D.party g = Party.A → ∀ x : Vec n,
      D.value x g = ∑ a ∈ D.inXorMask g, x a + ∑ j ∈ D.crossMask g, D.value x j) ∧
  (D.party g = Party.B → ∀ x : Vec n,
      D.value x g = (∏ a ∈ D.closVars g, x a) * ∏ j ∈ D.closCross g, D.value x j)

/-- **逐门展开定理**：对可展平 DAG 的每扇门，`A` 侧门值是内联仿射式，`B` 侧门值是内联单项式。 -/
theorem value_expand (D : LocalDAG n) (hF : D.Flattenable) :
    ∀ g : Fin D.k, ValueSpec D g := by
  have key : ∀ (m : ℕ), ∀ g : Fin D.k, g.val = m → ValueSpec D g := by
    intro m
    refine Nat.strong_induction_on
      (motive := fun m => ∀ g : Fin D.k, g.val = m → ValueSpec D g) m ?_
    intro m ih g hg
    constructor
    · -- `A` 侧
      intro hgA x
      have hop := D.op_of_party_A hF hgA
      have hsplit : (∑ h ∈ D.deps g, D.value x h) =
          (∑ h ∈ D.sameDeps g, D.value x h) +
            ∑ h ∈ (D.deps g).filter (fun h => D.party h ≠ D.party g), D.value x h :=
        (Finset.sum_filter_add_sum_filter_not (s := D.deps g)
          (p := fun h => D.party h = D.party g)
          (f := fun h => D.value x h)).symm
      have hIH : ∀ h ∈ D.sameDeps g, D.value x h =
          (∑ a, D.xcoef h a * x a) + ∑ j, D.ycoef h j * D.value x j := by
        intro h hh
        have hlt : h.val < m := by
          have := D.dep_lt g h (Finset.mem_filter.mp hh).1
          rw [Fin.lt_def] at this
          omega
        have hparty : D.party h = Party.A := by
          have := (Finset.mem_filter.mp hh).2
          rw [hgA] at this
          exact this
        have hspec := (ih h.val hlt h rfl).1 hparty x
        rwa [sum_mask (D.xcoef h) x,
          sum_mask (D.ycoef h) (fun j => D.value x j)] at hspec
      have hS : (∑ h ∈ D.sameDeps g, D.value x h) =
          ∑ h ∈ D.sameDeps g,
            ((∑ a, D.xcoef h a * x a) + ∑ j, D.ycoef h j * D.value x j) :=
        Finset.sum_congr rfl hIH
      have hcomm1 : (∑ h ∈ D.sameDeps g, ∑ a, D.xcoef h a * x a) =
          ∑ a, ∑ h ∈ D.sameDeps g, D.xcoef h a * x a :=
        sum_comm_univ (D.sameDeps g) (fun h a => D.xcoef h a * x a)
      have hcomm2 : (∑ h ∈ D.sameDeps g, ∑ j, D.ycoef h j * D.value x j) =
          ∑ j, ∑ h ∈ D.sameDeps g, D.ycoef h j * D.value x j :=
        sum_comm_univ (D.sameDeps g) (fun h j => D.ycoef h j * D.value x j)
      have hsm1 : (∑ a, ∑ h ∈ D.sameDeps g, D.xcoef h a * x a) =
          ∑ a, (∑ h ∈ D.sameDeps g, D.xcoef h a) * x a := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        exact (Finset.sum_mul (D.sameDeps g) (fun h => D.xcoef h a) (x a)).symm
      have hsm2 : (∑ j, ∑ h ∈ D.sameDeps g, D.ycoef h j * D.value x j) =
          ∑ j, (∑ h ∈ D.sameDeps g, D.ycoef h j) * D.value x j := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        exact (Finset.sum_mul (D.sameDeps g) (fun h => D.ycoef h j) (D.value x j)).symm
      have hcross : (∑ h ∈ (D.deps g).filter (fun h => D.party h ≠ D.party g),
            D.value x h) =
          ∑ j, (if j ∈ (D.deps g).filter (fun h => D.party h ≠ D.party g) then
            (1 : ZMod 2) else 0) * D.value x j :=
        (indicator_mul_sum (D.deps g |>.filter (fun h => D.party h ≠ D.party g))
          (fun j => D.value x j)).symm
      have hvars : (∑ a ∈ D.vars g, x a) =
          ∑ a, (if a ∈ D.vars g then (1 : ZMod 2) else 0) * x a :=
        (indicator_mul_sum (D.vars g) x).symm
      calc D.value x g
          = (∑ a ∈ D.vars g, x a) + ∑ h ∈ D.deps g, D.value x h :=
            D.value_xor x g hop
        _ = (∑ a ∈ D.vars g, x a) +
              ((∑ h ∈ D.sameDeps g, D.value x h) +
                ∑ h ∈ (D.deps g).filter (fun h => D.party h ≠ D.party g),
                  D.value x h) := by rw [hsplit]
        _ = ((∑ a, (if a ∈ D.vars g then (1 : ZMod 2) else 0) * x a) +
              (∑ a, (∑ h ∈ D.sameDeps g, D.xcoef h a) * x a)) +
            ((∑ j, (∑ h ∈ D.sameDeps g, D.ycoef h j) * D.value x j) +
              ∑ j, (if j ∈ (D.deps g).filter (fun h => D.party h ≠ D.party g) then
                (1 : ZMod 2) else 0) * D.value x j) := by
            rw [hS, Finset.sum_add_distrib, hcomm1, hcomm2, hsm1, hsm2, hcross, hvars]
            abel
        _ = ∑ a ∈ D.inXorMask g, x a + ∑ j ∈ D.crossMask g, D.value x j := by
            rw [sum_mul_add, sum_mul_add,
              sum_mask (D.xcoef g) x,
              sum_mask (D.ycoef g) (fun j => D.value x j)]
            congr 1
            · refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [xcoef_apply]
              have hsa : (∑ h ∈ (D.sameDeps g).attach, D.xcoef h.1 a) =
                  ∑ h ∈ D.sameDeps g, D.xcoef h a :=
                Finset.sum_attach (s := D.sameDeps g) (f := fun h : Fin D.k => D.xcoef h a)
              rw [hsa]
            · refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [ycoef_apply]
              have hsa : (∑ h ∈ (D.sameDeps g).attach, D.ycoef h.1 j) =
                  ∑ h ∈ D.sameDeps g, D.ycoef h j :=
                Finset.sum_attach (s := D.sameDeps g) (f := fun h : Fin D.k => D.ycoef h j)
              rw [hsa]
              simp only [Finset.mem_filter]
              ring
    · -- `B` 侧
      intro hgB x
      have hop := D.op_of_party_B hF hgB
      have hsplit : (∏ h ∈ D.deps g, D.value x h) =
          (∏ h ∈ D.sameDeps g, D.value x h) *
            ∏ h ∈ (D.deps g).filter (fun h => D.party h ≠ D.party g),
              D.value x h :=
        (Finset.prod_filter_mul_prod_filter_not (s := D.deps g)
          (p := fun h => D.party h = D.party g)
          (f := fun h => D.value x h)).symm
      have hIH : ∀ h ∈ D.sameDeps g, D.value x h =
          (∏ a ∈ D.closVars h, x a) * ∏ j ∈ D.closCross h, D.value x j := by
        intro h hh
        have hlt : h.val < m := by
          have := D.dep_lt g h (Finset.mem_filter.mp hh).1
          rw [Fin.lt_def] at this
          omega
        have hparty : D.party h = Party.B := by
          have := (Finset.mem_filter.mp hh).2
          rw [hgB] at this
          exact this
        exact (ih h.val hlt h rfl).2 hparty x
      have hS : (∏ h ∈ D.sameDeps g, D.value x h) =
          ∏ h ∈ D.sameDeps g,
            ((∏ a ∈ D.closVars h, x a) * ∏ j ∈ D.closCross h, D.value x j) :=
        Finset.prod_congr rfl hIH
      have hv : (∏ a ∈ D.closVars g, x a) =
          (∏ a ∈ D.vars g, x a) *
            ∏ h ∈ D.sameDeps g, ∏ a ∈ D.closVars h, x a := by
        rw [closVars_eq,
          MathlibEnv.V4.Omega.prod_union_of_idem (fun a : Fin n => x a)
            (fun a => MathlibEnv.V5.zmod2_idem (x a)),
          prod_biUnion_of_idem]
      have hc : (∏ j ∈ D.closCross g, D.value x j) =
          (∏ j ∈ (D.deps g).filter (fun h => D.party h ≠ D.party g),
              D.value x j) *
            ∏ h ∈ D.sameDeps g, ∏ j ∈ D.closCross h, D.value x j := by
        rw [closCross_eq,
          MathlibEnv.V4.Omega.prod_union_of_idem (fun j : Fin D.k => D.value x j)
            (fun j => MathlibEnv.V5.zmod2_idem (D.value x j)),
          prod_biUnion_of_idem]
      calc D.value x g
          = (∏ a ∈ D.vars g, x a) * ∏ h ∈ D.deps g, D.value x h :=
            D.value_and x g hop
        _ = ((∏ a ∈ D.vars g, x a) *
              ((∏ h ∈ D.sameDeps g, D.value x h) *
                ∏ h ∈ (D.deps g).filter (fun h => D.party h ≠ D.party g),
                  D.value x h)) := by rw [hsplit]
        _ = (∏ a ∈ D.closVars g, x a) * ∏ j ∈ D.closCross g, D.value x j := by
            rw [hS, Finset.prod_mul_distrib, hv, hc]
            ring
  intro g
  exact key g.val g rfl

/-- `A` 侧门值的仿射展开。 -/
theorem value_expand_A (D : LocalDAG n) (hF : D.Flattenable) {g : Fin D.k}
    (hg : D.party g = Party.A) (x : Vec n) :
    D.value x g = ∑ a ∈ D.inXorMask g, x a + ∑ j ∈ D.crossMask g, D.value x j :=
  (value_expand D hF g).1 hg x

/-- `B` 侧门值的单项式展开。 -/
theorem value_expand_B (D : LocalDAG n) (hF : D.Flattenable) {g : Fin D.k}
    (hg : D.party g = Party.B) (x : Vec n) :
    D.value x g = (∏ a ∈ D.closVars g, x a) * ∏ j ∈ D.closCross g, D.value x j :=
  (value_expand D hF g).2 hg x

/-! ## 8. 展平成 V5 `Protocol` -/

/-- `B` 侧门集合（正向消息指标）。 -/
noncomputable def bGates (D : LocalDAG n) : Finset (Fin D.k) :=
  Finset.univ.filter (fun g => D.party g = Party.B)

/-- `A` 侧门集合（回传消息指标）。 -/
noncomputable def aGates (D : LocalDAG n) : Finset (Fin D.k) :=
  Finset.univ.filter (fun g => D.party g = Party.A)

/-- `A` 侧门按编号升序的第 `i` 条回传消息。 -/
noncomputable def aEnum (D : LocalDAG n) : Fin (D.aGates).card ≃o ↥(D.aGates) :=
  Finset.orderIsoOfFin (D.aGates) rfl

/-- 回传消息编号对应的门。 -/
noncomputable def aGate (D : LocalDAG n) (i : Fin (D.aGates).card) : Fin D.k :=
  ((D.aEnum i : ↥(D.aGates)) : Fin D.k)

/-- `A` 侧门对应的回传消息编号。 -/
noncomputable def aIndex (D : LocalDAG n) (g : Fin D.k) (hg : D.party g = Party.A) :
    Fin (D.aGates).card :=
  (D.aEnum).symm ⟨g, by simp [aGates, hg]⟩

theorem aGate_mem (D : LocalDAG n) (i : Fin (D.aGates).card) : D.aGate i ∈ D.aGates :=
  (D.aEnum i).2

theorem aGate_party (D : LocalDAG n) (i : Fin (D.aGates).card) :
    D.party (D.aGate i) = Party.A :=
  (Finset.mem_filter.mp (D.aGate_mem i)).2

theorem aGate_injective (D : LocalDAG n) : Function.Injective D.aGate := by
  intro i i' h
  have h1 : (D.aEnum i : ↥(D.aGates)) = (D.aEnum i' : ↥(D.aGates)) := Subtype.ext h
  exact (D.aEnum).injective h1

theorem aGate_index (D : LocalDAG n) (g : Fin D.k) (hg : D.party g = Party.A) :
    D.aGate (D.aIndex g hg) = g := by
  simp [aGate, aIndex]

theorem aIndex_gate (D : LocalDAG n) (i : Fin (D.aGates).card) :
    D.aIndex (D.aGate i) (D.aGate_party i) = i := by
  simp [aGate, aIndex]

/-- **展平**：把双方局部门 DAG 按拓扑序（门编号）变成 V5 协议。
每条门对应一条消息：`A` 侧门是回传消息（异或/仿射式），`B` 侧门是正向消息（单项式）。
时刻取门编号乘 3（回传再 +1），同方依赖已经内联，跨方依赖成为消息引用。 -/
noncomputable abbrev flatten (D : LocalDAG n) : Protocol n where
  Fwd := ↥(D.bGates)
  instF := inferInstance
  decF := inferInstance
  b := (D.aGates).card
  ftime := fun j => 3 * (j : Fin D.k).val
  btime := fun i => 3 * (D.aGate i).val + 1
  fconst := fun _ => true
  fxs := fun j => D.closVars (j : Fin D.k)
  fdeps := fun j =>
    Finset.univ.filter (fun i => D.aGate i ∈ D.closCross (j : Fin D.k))
  bconst := fun _ => false
  bxs := fun i => D.inXorMask (D.aGate i)
  bdeps := fun i =>
    (D.bGates).attach.filter (fun j => j.1 ∈ D.crossMask (D.aGate i))
  oconst := false
  oxs := D.inXorMask D.out
  odeps := (D.bGates).attach.filter (fun j => j.1 ∈ D.crossMask D.out)
  btime_mono := by
    intro i i' h
    have h1 : ((D.aEnum i : ↥(D.aGates)) : Fin D.k).val <
        ((D.aEnum i' : ↥(D.aGates)) : Fin D.k).val := (D.aEnum).lt_iff_lt.mpr h
    show 3 * ((D.aEnum i : ↥(D.aGates)) : Fin D.k).val + 1 <
      3 * ((D.aEnum i' : ↥(D.aGates)) : Fin D.k).val + 1
    exact three_mul_succ_lt_succ h1
  fwd_dep_lt := by
    intro j i hi
    have h1 : (D.aGate i).val < (j : Fin D.k).val :=
      D.closCross_lt (Finset.mem_filter.mp hi).2
    show 3 * (D.aGate i).val + 1 < 3 * (j : Fin D.k).val
    exact three_mul_succ_lt h1
  bck_dep_lt := by
    intro i j hj
    have h1 : (j : Fin D.k).val < (D.aGate i).val :=
      D.crossMask_lt (Finset.mem_filter.mp hj).2
    show 3 * (j : Fin D.k).val < 3 * (D.aGate i).val + 1
    exact three_mul_lt_succ (le_of_lt h1)

/-- `A` 侧门对应的回传消息。 -/
noncomputable abbrev aMsg (D : LocalDAG n) (g : Fin D.k) (hg : D.party g = Party.A) :=
  D.aIndex g hg

/-- `B` 侧门对应的正向消息。 -/
noncomputable abbrev fMsg (D : LocalDAG n) (g : Fin D.k) (hg : D.party g = Party.B) :
    (D.flatten).Fwd :=
  ⟨g, by simp [bGates, hg]⟩

theorem flatten_btime_aMsg (D : LocalDAG n) (g : Fin D.k) (hg : D.party g = Party.A) :
    (D.flatten).btime (D.aMsg g hg) = 3 * g.val + 1 := by
  have h : (D.flatten).btime (D.aMsg g hg) = 3 * (D.aGate (D.aIndex g hg)).val + 1 := rfl
  rw [h, D.aGate_index g hg]

theorem flatten_ftime_fMsg (D : LocalDAG n) (g : Fin D.k) (hg : D.party g = Party.B) :
    (D.flatten).ftime (D.fMsg g hg) = 3 * g.val := rfl

theorem flatten_fconst_fMsg (D : LocalDAG n) (g : Fin D.k) (hg : D.party g = Party.B) :
    (D.flatten).fconst (D.fMsg g hg) = true := rfl

theorem flatten_fxs_fMsg (D : LocalDAG n) (g : Fin D.k) (hg : D.party g = Party.B) :
    (D.flatten).fxs (D.fMsg g hg) = D.closVars g := rfl

theorem flatten_fdeps_fMsg (D : LocalDAG n) (g : Fin D.k) (hg : D.party g = Party.B) :
    (D.flatten).fdeps (D.fMsg g hg) =
      Finset.univ.filter (fun i => D.aGate i ∈ D.closCross g) := rfl

theorem flatten_bconst_aMsg (D : LocalDAG n) (g : Fin D.k) (hg : D.party g = Party.A) :
    (D.flatten).bconst (D.aMsg g hg) = false := rfl

theorem flatten_bxs_aMsg (D : LocalDAG n) (g : Fin D.k) (hg : D.party g = Party.A) :
    (D.flatten).bxs (D.aMsg g hg) = D.inXorMask g := by
  have h : (D.flatten).bxs (D.aMsg g hg) = D.inXorMask (D.aGate (D.aIndex g hg)) := rfl
  rw [h, D.aGate_index g hg]

theorem flatten_bdeps_aMsg (D : LocalDAG n) (g : Fin D.k) (hg : D.party g = Party.A) :
    (D.flatten).bdeps (D.aMsg g hg) =
      (D.bGates).attach.filter (fun j => j.1 ∈ D.crossMask g) := by
  have h : (D.flatten).bdeps (D.aMsg g hg) =
      (D.bGates).attach.filter
        (fun j => j.1 ∈ D.crossMask (D.aGate (D.aIndex g hg))) := rfl
  rw [h, D.aGate_index g hg]

/-- 与根门异方的跨方依赖。 -/
theorem closCross_ne (D : LocalDAG n) {g j : Fin D.k} (hj : j ∈ D.closCross g) :
    D.party j ≠ D.party g := by
  unfold closCross at hj
  rcases Finset.mem_biUnion.mp hj with ⟨h, hh, hj'⟩
  have h1 : D.party j ≠ D.party h := (Finset.mem_filter.mp hj').2
  have h2 : D.party h = D.party g := D.clos_party g h hh
  rwa [h2] at h1

/-- `A` 侧根门的交叉消息必在 `B` 侧。 -/
theorem crossMask_B (D : LocalDAG n) {g j : Fin D.k} (hg : D.party g = Party.A)
    (hj : j ∈ D.crossMask g) : D.party j = Party.B := by
  have hne := D.crossMask_ne hj
  rw [hg] at hne
  cases hp : D.party j with
  | A => exact absurd hp hne
  | B => rfl

/-- `B` 侧根门的交叉消息必在 `A` 侧。 -/
theorem closCross_A (D : LocalDAG n) {g j : Fin D.k} (hg : D.party g = Party.B)
    (hj : j ∈ D.closCross g) : D.party j = Party.A := by
  have hne := D.closCross_ne hj
  rw [hg] at hne
  cases hp : D.party j with
  | A => rfl
  | B => exact absurd hp hne

/-! ## 9. 逐消息正确性 -/

/-- **逐消息正确性**：展平协议中的每条消息值都等于源 DAG 对应门的值。 -/
theorem flatten_val (D : LocalDAG n) (hF : D.Flattenable) (x : Vec n) :
    (∀ (g : Fin D.k) (hg : D.party g = Party.A),
        (D.flatten).val x (Sum.inr (D.aMsg g hg)) = D.value x g) ∧
    (∀ (g : Fin D.k) (hg : D.party g = Party.B),
        (D.flatten).val x (Sum.inl (D.fMsg g hg)) = D.value x g) := by
  have key : ∀ (m : ℕ), ∀ g : Fin D.k, g.val = m →
      (∀ (hg : D.party g = Party.A),
        (D.flatten).val x (Sum.inr (D.aMsg g hg)) = D.value x g) ∧
      (∀ (hg : D.party g = Party.B),
        (D.flatten).val x (Sum.inl (D.fMsg g hg)) = D.value x g) := by
    intro m
    refine Nat.strong_induction_on
      (motive := fun m => ∀ g : Fin D.k, g.val = m →
        (∀ (hg : D.party g = Party.A),
          (D.flatten).val x (Sum.inr (D.aMsg g hg)) = D.value x g) ∧
        (∀ (hg : D.party g = Party.B),
          (D.flatten).val x (Sum.inl (D.fMsg g hg)) = D.value x g)) m ?_
    intro m ih g hg
    constructor
    · -- `A` 侧：回传消息 = 内联仿射式
      intro hgA
      rw [Protocol.val_bck, D.flatten_bconst_aMsg g hgA, D.flatten_bxs_aMsg g hgA,
        D.flatten_bdeps_aMsg g hgA]
      simp only [MathlibEnv.V5.bit_false, zero_add]
      have hsum : (∑ j ∈ (D.bGates).attach.filter (fun j => j.1 ∈ D.crossMask g),
            (D.flatten).val x (Sum.inl j)) = ∑ j ∈ D.crossMask g, D.value x j := by
        refine Finset.sum_bij (fun (j : ↥(D.bGates)) _ => (j : Fin D.k)) ?_ ?_ ?_ ?_
        · intro j hj
          exact (Finset.mem_filter.mp hj).2
        · intro a₁ h₁ a₂ h₂ heq
          exact Subtype.ext heq
        · intro b hb
          refine ⟨⟨b, ?_⟩, ?_, rfl⟩
          · simp only [bGates, Finset.mem_filter, Finset.mem_univ, true_and]
            exact D.crossMask_B hgA hb
          · exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hb⟩
        · intro j hj
          have hmem : j.1 ∈ D.crossMask g := (Finset.mem_filter.mp hj).2
          have hlt : j.1.val < m := by
            have h := D.crossMask_lt hmem
            omega
          have hparty : D.party j.1 = Party.B := D.crossMask_B hgA hmem
          have hspec := (ih j.1.val hlt j.1 rfl).2 hparty
          unfold aMsg at hspec
          have hfm : (j : (D.flatten).Fwd) = D.fMsg j.1 hparty := Subtype.ext rfl
          rw [hfm]
          exact hspec
      rw [hsum]
      exact (value_expand_A D hF hgA x).symm
    · -- `B` 侧：正向消息 = 内联单项式
      intro hgB
      rw [Protocol.val_fwd, D.flatten_fconst_fMsg g hgB, D.flatten_fxs_fMsg g hgB,
        D.flatten_fdeps_fMsg g hgB]
      simp only [MathlibEnv.V5.bit_true, one_mul]
      have hprod : (∏ i ∈ Finset.univ.filter (fun i => D.aGate i ∈ D.closCross g),
            (D.flatten).val x (Sum.inr i)) = ∏ j ∈ D.closCross g, D.value x j := by
        refine Finset.prod_bij (fun (i : Fin (D.aGates).card) _ => D.aGate i) ?_ ?_ ?_ ?_
        · intro i hi
          exact (Finset.mem_filter.mp hi).2
        · intro a₁ _h₁ a₂ _h₂ heq
          exact D.aGate_injective heq
        · intro b hb
          have hA : D.party b = Party.A := D.closCross_A hgB hb
          refine ⟨D.aIndex b hA, ?_, D.aGate_index b hA⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [D.aGate_index b hA]
          exact hb
        · intro i hi
          have hmem : D.aGate i ∈ D.closCross g := (Finset.mem_filter.mp hi).2
          have hlt : (D.aGate i).val < m := by
            have h := D.closCross_lt hmem
            omega
          have hspec := (ih (D.aGate i).val hlt (D.aGate i) rfl).1 (D.aGate_party i)
          unfold aMsg at hspec
          rwa [D.aIndex_gate i] at hspec
      rw [hprod]
      exact (value_expand_B D hF hgB x).symm
  constructor
  · intro g hgA
    exact (key g.val g rfl).1 hgA
  · intro g hgB
    exact (key g.val g rfl).2 hgB

/-! ## 10. 主定理：`flatten_eval` -/

/-- **Ω2 主定理**：展平协议的 `Protocol.eval` 与源 DAG 的输出门语义逐输入相等。 -/
theorem flatten_eval (D : LocalDAG n) (hF : D.Flattenable) (x : Vec n) :
    (D.flatten).eval x = D.value x D.out := by
  rw [Protocol.eval]
  simp only [MathlibEnv.V5.bit_false, zero_add]
  -- 输出门的对侧消息重指标
  have hsum : (∑ j ∈ (D.bGates).attach.filter (fun j => j.1 ∈ D.crossMask D.out),
        (D.flatten).val x (Sum.inl j)) = ∑ j ∈ D.crossMask D.out, D.value x j := by
    refine Finset.sum_bij (fun (j : ↥(D.bGates)) _ => (j : Fin D.k)) ?_ ?_ ?_ ?_
    · intro j hj
      exact (Finset.mem_filter.mp hj).2
    · intro a₁ _h₁ a₂ _h₂ heq
      exact Subtype.ext heq
    · intro b hb
      refine ⟨⟨b, ?_⟩, ?_, rfl⟩
      · simp only [bGates, Finset.mem_filter, Finset.mem_univ, true_and]
        exact D.crossMask_B hF.2 hb
      · exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hb⟩
    · intro j hj
      have hmem : j.1 ∈ D.crossMask D.out := (Finset.mem_filter.mp hj).2
      have hparty : D.party j.1 = Party.B := D.crossMask_B hF.2 hmem
      have hspec := (flatten_val D hF x).2 j.1 hparty
      have hfm : (j : (D.flatten).Fwd) = D.fMsg j.1 hparty := Subtype.ext rfl
      rw [hfm]
      exact hspec
  rw [hsum]
  exact (value_expand_A D hF hF.2 x).symm

/-! ## 11. 计数与位数保持不变 -/

/-- 展平协议的正向消息条数 = 源 `B` 侧门数。 -/
theorem flatten_forward (D : LocalDAG n) : (D.flatten).forward = (D.bGates).card :=
  Fintype.card_coe (D.bGates)

/-- 展平协议的回传消息条数 = 源 `A` 侧门数。 -/
theorem flatten_back (D : LocalDAG n) : (D.flatten).back = (D.aGates).card := rfl

/-- 展平协议的总传输位数 = 两侧门数之和；扇出免费、复用不重复计费。 -/
theorem flatten_cost (D : LocalDAG n) :
    (D.flatten).cost = (D.bGates).card + (D.aGates).card := by
  rw [Protocol.cost_eq]
  show Fintype.card (D.flatten).Fwd + (D.flatten).b = (D.bGates).card + (D.aGates).card
  rw [Fintype.card_coe (D.bGates)]

/-! ## 12. 接 V5 `feedback_support_le` -/

/-- **Ω2 支撑上界（直接引用 V5 `feedback_support_le`）**：展平协议的 ANF 支撑不超过
`∑ j ∈ range (back + 2), C(n + forward, j)`。 -/
theorem flatten_support_le (D : LocalDAG n) (hF : D.Flattenable) :
    suppCard (D.flatten).eval ≤
      ∑ j ∈ Finset.range ((D.flatten).back + 2),
        Nat.choose (n + (D.flatten).forward) j :=
  MathlibEnv.V5.feedback_support_le _

/-- **Ω2 支撑上界（用门数写出）**：`suppCard ≤ ∑_{j ≤ #A门 + 1} C(n + #B门, j)`。 -/
theorem flatten_support_le_gates (D : LocalDAG n) (hF : D.Flattenable) :
    suppCard (D.flatten).eval ≤
      ∑ j ∈ Finset.range ((D.aGates).card + 2),
        Nat.choose (n + (D.bGates).card) j := by
  have h := flatten_support_le D hF
  have hb : (D.flatten).back = (D.aGates).card := flatten_back D
  have hf : (D.flatten).forward = (D.bGates).card := flatten_forward D
  rwa [hb, hf] at h

/-! ## 13. 批次保持（三批 → `OneRound`） -/

/-- 源 DAG 的三批结构：按门编号分成 `B`、`A`、`B` 三段，与 V5 `OneRound` 同型。 -/
structure ThreeBatch (D : LocalDAG n) where
  /-- 第一批与第二批的分界（按门编号）。 -/
  cut1 : ℕ
  /-- 第二批与第三批的分界（按门编号）。 -/
  cut2 : ℕ
  cut_lt : cut1 < cut2
  party_first : ∀ g : Fin D.k, g.val < cut1 → D.party g = Party.B
  party_mid : ∀ g : Fin D.k, cut1 ≤ g.val → g.val < cut2 → D.party g = Party.A
  party_last : ∀ g : Fin D.k, cut2 ≤ g.val → D.party g = Party.B
  nonempty_first : ∃ g : Fin D.k, g.val < cut1
  nonempty_mid : ∃ g : Fin D.k, cut1 ≤ g.val ∧ g.val < cut2
  nonempty_last : ∃ g : Fin D.k, cut2 ≤ g.val

/-- 第 `i` 条回传消息的时刻。 -/
theorem flatten_time_btime (D : LocalDAG n) (i : Fin (D.aGates).card) :
    (D.flatten).btime i = 3 * (D.aGate i).val + 1 := rfl

/-- 第 `j` 条正向消息的时刻。 -/
theorem flatten_time_ftime (D : LocalDAG n) (j : (D.flatten).Fwd) :
    (D.flatten).ftime j = 3 * (j : Fin D.k).val := rfl

/-- 三批结构下回传批非空。 -/
theorem flatten_back_pos (D : LocalDAG n) (B : ThreeBatch D) : 0 < (D.flatten).b := by
  obtain ⟨g, h1, h2⟩ := B.nonempty_mid
  have hparty : D.party g = Party.A := B.party_mid g h1 h2
  have hmem : g ∈ D.aGates := by
    simp only [aGates, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hparty
  exact Finset.card_pos.mpr ⟨g, hmem⟩

/-- **批次保持**：源 DAG 的三批结构展平后仍是 V5 的 `OneRound`（一批回传）。 -/
theorem flatten_oneRound (D : LocalDAG n) (B : ThreeBatch D) : (D.flatten).OneRound := by
  have hcut : B.cut1 < B.cut2 := B.cut_lt
  have hc2 : 1 ≤ B.cut2 :=
    le_trans (Nat.succ_le_succ (Nat.zero_le B.cut1)) (Nat.succ_le_of_lt B.cut_lt)
  refine ⟨3 * B.cut1, 3 * B.cut2 - 1, three_mul_lt_pred hcut, flatten_back_pos D B,
    ?_, ?_, ?_, ?_⟩
  · -- 中间批（`A` 侧）全在开区间 `(T1, T2)`
    intro i
    have hAi : D.party (D.aGate i) = Party.A := D.aGate_party i
    have h1 : B.cut1 ≤ (D.aGate i).val := by
      rcases Nat.lt_or_ge (D.aGate i).val B.cut1 with h | h
      · have hb := B.party_first (D.aGate i) h
        rw [hAi] at hb
        exact absurd hb (by decide)
      · exact h
    have h2 : (D.aGate i).val < B.cut2 := by
      rcases Nat.lt_or_ge (D.aGate i).val B.cut2 with h | h
      · exact h
      · have hb := B.party_last (D.aGate i) h
        rw [hAi] at hb
        exact absurd hb (by decide)
    constructor
    · rw [flatten_time_btime]
      exact three_mul_lt_succ h1
    · rw [flatten_time_btime]
      exact three_mul_succ_lt_pred h2
  · -- 两端的 `B` 侧批在区间外
    intro j
    have hB : D.party (j : Fin D.k) = Party.B := (Finset.mem_filter.mp j.2).2
    rcases Nat.lt_or_ge (j : Fin D.k).val B.cut1 with h | h
    · left
      rw [flatten_time_ftime]
      exact three_mul_lt h
    · right
      have h2 : B.cut2 ≤ (j : Fin D.k).val := by
        rcases Nat.lt_or_ge (j : Fin D.k).val B.cut2 with h' | h'
        · have hmid := B.party_mid (j : Fin D.k) h h'
          rw [hB] at hmid
          exact absurd hmid (by decide)
        · exact h'
      rw [flatten_time_ftime]
      exact three_mul_pred_lt h2 hc2
  · -- 第一批非空且全在 `T1` 之前
    obtain ⟨g, hg⟩ := B.nonempty_first
    refine ⟨⟨g, ?_⟩, ?_⟩
    · simp only [bGates, Finset.mem_filter, Finset.mem_univ, true_and]
      exact B.party_first g hg
    · rw [flatten_time_ftime]
      exact three_mul_lt hg
  · -- 最后一批非空且全在 `T2` 之后
    obtain ⟨g, hg⟩ := B.nonempty_last
    refine ⟨⟨g, ?_⟩, ?_⟩
    · simp only [bGates, Finset.mem_filter, Finset.mem_univ, true_and]
      exact B.party_last g hg
    · rw [flatten_time_ftime]
      exact three_mul_pred_lt hg hc2

/-! ## 14. Ω3：`B` 侧否定破坏单项式消息 -/

/-- `n = 2` 的 OR：`x_0 ∨ x_1`（`ZMod 2` 形式）。 -/
def orTwo (x : Vec 2) : ZMod 2 := 1 + (1 + x 0) * (1 + x 1)

/-- OR 的 ANF 支撑恰为 `{x_0, x_1, x_0 x_1}`：三个单项式，不是单项式。 -/
theorem orTwo_anfSupport :
    MathlibEnv.V4.Omega.anfSupport orTwo =
      ({{0}, {1}, {0, 1}} : Finset (Finset (Fin 2))) := by
  have h : MathlibEnv.V4.Omega.evalANF ({{0}, {1}, {0, 1}} : Finset (Finset (Fin 2))) =
      orTwo := by
    funext x
    revert x
    decide
  exact (MathlibEnv.V4.Omega.anfSupport_unique h).symm

/-- `OR_2` 的 ANF 支撑大小为 `3 = 2^2 − 1`。 -/
theorem orTwo_suppCard : suppCard orTwo = 3 := by
  rw [show suppCard orTwo = (MathlibEnv.V4.Omega.anfSupport orTwo).card from rfl,
    orTwo_anfSupport]
  decide

/-- **Ω3 最小支撑爆炸例**：`OR_2` 不能是一条正向（单项式）消息的值，
故 `B` 侧一次否定（或一组否定字面量）就超出了 V5 消息模型。 -/
theorem orTwo_no_monomial :
    ∀ (c : Bool) (s : Finset (Fin 2)),
      ¬ (∀ x : Vec 2, (if c then (1 : ZMod 2) else 0) * ∏ a ∈ s, x a = orTwo x) := by
  decide

/-- **否定原始字面量就已非单项式**（任意 `n`）：`1 + x_i` 不等于任何单项式。 -/
theorem notLiteral_no_monomial (n : ℕ) (i : Fin n) :
    ∀ (c : Bool) (s : Finset (Fin n)),
      ¬ (∀ x : Vec n, bit c * ∏ a ∈ s, x a = 1 + x i) := by
  intro c s h
  by_cases hs : s = ∅
  · subst hs
    have h0 := h (fun _ => 0)
    simp only [Finset.prod_empty, mul_one] at h0
    have h1 := h (fun j => if j = i then 1 else 0)
    rw [h0] at h1
    simp at h1
  · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    have h0 := h (fun _ => 0)
    have hz : (∏ a ∈ s, (0 : ZMod 2)) = 0 := Finset.prod_eq_zero ha (by simp)
    rw [hz, mul_zero] at h0
    simp at h0

/-- **免费补位**：`A` 侧的取反是仿射式里的自由常数（`A` 侧异或可吸收 `1`）。 -/
theorem affine_free_not {g : (Fin n → ZMod 2) → ZMod 2}
    (h : MathlibEnv.V4.Omega.IsAffineFn g) :
    MathlibEnv.V4.Omega.IsAffineFn (fun x => 1 + g x) := by
  obtain ⟨S, c, hc⟩ := h
  exact ⟨S, c + 1, fun x => by
    show (1 : ZMod 2) + g x = ∑ j ∈ S, x j + (c + 1)
    rw [hc x]
    ring⟩

/-! ## 15. 具体实例：两层、含 XOR 与 AND、带同方门链（源未正规化） -/

/-- 具体例子（`n = 2`，三门）：`g0 = x0 ∧ x1`（`B` 侧与门）；
`g1 = x1 + g0`（`A` 侧异或，跨方引用 `g0`）；`g2 = x0 + g1`（`A` 侧异或，
**同方门链**，源未正规化）；输出 `g2`。 -/
abbrev exDAG : LocalDAG 2 :=
  ⟨3, ![Party.B, Party.A, Party.A], ![GateOp.opAnd, GateOp.opXor, GateOp.opXor],
    ![0, 1, 2], ![({0, 1} : Finset (Fin 2)), {1}, {0}], ![∅, {0}, {1}],
    (by intro g h hh; fin_cases g <;> fin_cases h <;> simp_all),
    (by intro g h hh; fin_cases g <;> fin_cases h <;> simp_all),
    2⟩

/-- 具体实例可展平。 -/
theorem exDAG_flattenable : exDAG.Flattenable := by
  constructor
  · intro g
    fin_cases g <;> decide
  · decide

/-- 具体实例的逐输入正确性：展平后 `eval = x0 + x1 + x0·x1`。 -/
theorem exDAG_flatten_eval (x : Vec 2) :
    exDAG.flatten.eval x = x 0 + x 1 + x 0 * x 1 := by
  have h := LocalDAG.flatten_eval exDAG exDAG_flattenable x
  rw [h]
  have h0 : exDAG.value x (0 : Fin 3) = x 0 * x 1 := by
    rw [LocalDAG.value_and exDAG x (0 : Fin 3) (by decide)]
    simp [exDAG]
  have h1 : exDAG.value x (1 : Fin 3) = x 1 + x 0 * x 1 := by
    rw [LocalDAG.value_xor exDAG x (1 : Fin 3) (by decide)]
    simp [exDAG]
    rw [h0]
  rw [show exDAG.value x exDAG.out = exDAG.value x (2 : Fin 3) from rfl,
    LocalDAG.value_xor exDAG x (2 : Fin 3) (by decide)]
  simp [exDAG]
  rw [h1]
  ring

/-- 具体实例的消息计数：`forward = 1`、`back = 2`、`cost = 3`。 -/
theorem exDAG_counts :
    exDAG.flatten.forward = 1 ∧ exDAG.flatten.back = 2 ∧ exDAG.flatten.cost = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [LocalDAG.flatten_forward]
    decide
  · rw [LocalDAG.flatten_back]
    decide
  · rw [LocalDAG.flatten_cost]
    decide

end LocalDAG

end Flatten

end MathlibEnv.V6
