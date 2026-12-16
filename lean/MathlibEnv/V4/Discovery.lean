/-
# MathlibEnv.V4.Discovery

V4「发现 / 认识边界」模块（plan_v4 §8-F）：

**F1 · 可推翻一个解释，不一定能锁定替代解释**
* `f1_visible_determinism_iff`：有限转移记录
  `D ⊆ O × A × O` 与一条确定性可见规则 `δ : O → A → O` 相容，
  当且仅当同一个 `(o, a)` 从不对应两个不同的 `o'`。要求规则为全函数时输出域须非空
  （`[Nonempty O]`）。
* `f1_visible_determinism_partial_iff`：部分规则（`Option` 值）版本，不需要 `[Nonempty O]`；
  这说明 `[Nonempty O]` 只服务于“全函数”的默认值。
* `f1_visible_determinism_total_iff`：同一命题以 `O × A → O`（积类型全规则）书写。
* `f1_passive_twins`：单状态恒输出 `false` 的系统 A 与两状态“被动保持、按键翻转、初值
  `false`”的系统 B。所有被动（全 `false` 动作）动作词给出相同输出；单字母词 `[true]` 分离
  二者；最短分离词长度恰为 `1`（`f1_passive_twins_shortest`）。
  所有状态均由允许动作可达（`f1_passive_twins_reachable`），因此不是靠不可达隐藏状态凑数。
* `f1_all_actions_twins`：单状态自环与两状态轮换、二者输出恒 `false`，任何动作词都读 `false`；
  但内部实体数 `1` 对 `2`。`f1_all_actions_twins_behav` 说明两状态彼此行为不可区分，
  故“解释当前行为所需最少类数”为 `1`，与“真实内部实体数”为 `2` 分离。
  后续问题（不是本文件已证结论）：在要求最小、可达、确定、行为相同时，最小确定系统是否
  同构唯一——这是应继续证明的定理，而不是继续寻找反例。

**F2 · 最小隐藏状态代价**

* `Log`：有限、非空、前缀闭的实验日志（已记录动作词集 `D` + 读数函数，未记录词读 `none`；
  同一词至多一个读数，冲突日志一开始就被排除）。
* `IsLegal`：合法分组（同块前缀读数相同；同块的已记录单步后继同块）。
* `blockCount`：分组在已记录词上取到的块数；`K`：合法分组的最少块数（`sInf`）。
* `f2_min_states_partition`：**存在状态数恰为 `k` 的确定性 Moore 机实现日志，当且仅当
  `K ≤ k`**；推论 `f2_min_state_count_eq_K`：最少状态数恰为 `K`。
* 构造方向：任意合法分组给出机器（状态 = 块），对词长归纳；反方向：任何机器按到达状态给出
  合法分组，块数不超过状态数。
* 验收例：读数依长度为 `A, A, B`（动作字母 `Bool`，记录长度 `≤ 2`）时 `K = 3`；
  只记录 `A, A` 时 `K = 1`；`f2_hidden_gap_AAB`：`K - |range o| = 1`
  （补充状态数，不是隐藏比特数）；`f2_naive_merge_not_transitive`：不完整日志上
  “尚未冲突”的朴素合并关系不传递。
* `card_observedValues_le_K`：一般地 `|range o| ≤ K`。

所有定义是显式有限的，小例由 `decide`（核内归约）判定；证明中不使用任何占位证明、
内核外判定或自设公理（允许的经典公理只有 `propext / Classical.choice / Quot.sound`）。
只依赖 `MathlibEnv.V4.Core`（进而 Mathlib）。
-/
import MathlibEnv.V4.Core

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Finset

namespace MathlibEnv.V4

/-! ## 0. 确定性运行、动作词的迹与 Moore 机 -/

/-- 从初态 `q` 出发依次执行动作词 `w`（`List` 的 `foldl`）。 -/
def run {Q A : Type*} (step : Q → A → Q) (q : Q) (w : List A) : Q := w.foldl step q

/-- 执行动作词 `w` 后读到的输出。 -/
def trace {Q A O : Type*} (step : Q → A → Q) (out : Q → O) (q : Q) (w : List A) : O :=
  out (run step q w)

@[simp] theorem run_nil {Q A : Type*} (step : Q → A → Q) (q : Q) : run step q [] = q := rfl

@[simp] theorem run_singleton {Q A : Type*} (step : Q → A → Q) (q : Q) (a : A) :
    run step q [a] = step q a := rfl

/-- 追加单个动作后的运行：`run (w ++ [a]) = step (run w) a`。 -/
theorem run_append_singleton {Q A : Type*} (step : Q → A → Q) (q : Q) (w : List A) (a : A) :
    run step q (w ++ [a]) = step (run step q w) a := by
  simp [run]

/-- 确定性 Moore 机：状态类型 `Q`、转移 `step`、状态读出 `out`、初态 `init`。 -/
structure MooreMachine (Q A O : Type*) where
  /-- 转移函数。 -/
  step : Q → A → Q
  /-- 状态读出。 -/
  out : Q → O
  /-- 初态。 -/
  init : Q

/-! ## F1.1 · 可见确定性：有限转移记录与确定性规则相容 -/

section VisibleDeterminism

variable {O A : Type*}

/-- **F1-1**（plan F1 `f1_visible_determinism_iff`）。

有限转移记录 `D : Finset (O × A × O)`（条目 `r` 表示“看到 `r.1`，执行 `r.2.1`，看到
`r.2.2`”）与一条**全**确定性可见规则 `δ : O → A → O` 相容，当且仅当同一个
`(o, a)` 从不对应两个不同的后继读数。

注意：这里只使用逐步记录，不要求同一个初态或完整轨迹。`[Nonempty O]` 只用于给
“该 `(o, a)` 无记录”的情形填默认值（见下面的部分规则版本）。 -/
theorem f1_visible_determinism_iff [Nonempty O] (D : Finset (O × A × O)) :
    (∃ δ : O → A → O, ∀ r ∈ D, δ r.1 r.2.1 = r.2.2) ↔
      ∀ r ∈ D, ∀ r' ∈ D, r.1 = r'.1 → r.2.1 = r'.2.1 → r.2.2 = r'.2.2 := by
  classical
  constructor
  · rintro ⟨δ, hδ⟩ r hr r' hr' h1 h2
    rw [← hδ r hr, ← hδ r' hr', h1, h2]
  · intro h
    let f : O × A → O := fun p =>
      if hex : ∃ r : O × A × O, r ∈ D ∧ r.1 = p.1 ∧ r.2.1 = p.2
        then (Classical.choose hex).2.2 else Classical.arbitrary O
    refine ⟨fun o a => f (o, a), fun r hr => ?_⟩
    have hex : ∃ s : O × A × O, s ∈ D ∧ s.1 = r.1 ∧ s.2.1 = r.2.1 :=
      ⟨r, hr, rfl, rfl⟩
    have hf : f (r.1, r.2.1) = (Classical.choose hex).2.2 := by
      dsimp only [f]
      exact dite_eq_left hex
    dsimp only
    rw [hf]
    obtain ⟨hD, h1, h2⟩ := Classical.choose_spec hex
    exact h _ hD r hr h1 h2

/-- **F1-1（部分规则版本）**：`Option` 值的部分规则与同一相容条件等价，
且**不需要**输出域非空。 -/
theorem f1_visible_determinism_partial_iff (D : Finset (O × A × O)) :
    (∃ δ : O → A → Option O, ∀ r ∈ D, δ r.1 r.2.1 = some r.2.2) ↔
      ∀ r ∈ D, ∀ r' ∈ D, r.1 = r'.1 → r.2.1 = r'.2.1 → r.2.2 = r'.2.2 := by
  classical
  constructor
  · rintro ⟨δ, hδ⟩ r hr r' hr' h1 h2
    have h2' : δ r.1 r.2.1 = some r'.2.2 := by
      rw [h1, h2]
      exact hδ r' hr'
    exact Option.some.inj (hδ r hr |>.symm.trans h2')
  · intro h
    refine ⟨fun o a =>
      if hex : ∃ r : O × A × O, r ∈ D ∧ r.1 = o ∧ r.2.1 = a
        then some (Classical.choose hex).2.2 else none, fun r hr => ?_⟩
    have hex : ∃ s : O × A × O, s ∈ D ∧ s.1 = r.1 ∧ s.2.1 = r.2.1 :=
      ⟨r, hr, rfl, rfl⟩
    have hf : (if hex : ∃ s : O × A × O, s ∈ D ∧ s.1 = r.1 ∧ s.2.1 = r.2.1
        then some (Classical.choose hex).2.2 else none) = some (Classical.choose hex).2.2 :=
      dite_eq_left hex
    dsimp only
    rw [hf]
    obtain ⟨hD, h1, h2⟩ := Classical.choose_spec hex
    rw [h _ hD r hr h1 h2]

/-- **F1-1（积类型全规则版本）**：以 `δ : O × A → O` 书写，与 `f1_visible_determinism_iff`
等价（在 `[Nonempty O]` 下）。 -/
theorem f1_visible_determinism_total_iff [Nonempty O] (D : Finset (O × A × O)) :
    (∃ δ : O × A → O, ∀ r ∈ D, δ (r.1, r.2.1) = r.2.2) ↔
      ∀ r ∈ D, ∀ r' ∈ D, r.1 = r'.1 → r.2.1 = r'.2.1 → r.2.2 = r'.2.2 := by
  rw [← f1_visible_determinism_iff]
  constructor
  · rintro ⟨δ, hδ⟩
    exact ⟨fun o a => δ (o, a), fun r hr => hδ r hr⟩
  · rintro ⟨δ, hδ⟩
    exact ⟨fun p => δ p.1 p.2, fun r hr => hδ r hr⟩

end VisibleDeterminism

/-! ## F1.2 · 被动双胞胎：同样的被动输出，一条干预词分离 -/

/-- 系统 A 的转移：单状态，自环。 -/
def sysA_step (_ : Unit) (_ : Bool) : Unit := ()

/-- 系统 A 的读出：恒为 `false`。 -/
def sysA_out (_ : Unit) : Bool := false

/-- 系统 B 的转移：两状态 `Bool`；动作 `false` 保持状态，动作 `true` 翻转状态
（在单比特上翻转恰是两状态轮换 `false → true → false`）。 -/
def sysB_step (q : Bool) (a : Bool) : Bool := if a then !q else q

/-- 系统 B 的读出：读出状态本身。 -/
def sysB_out (q : Bool) : Bool := q

/-- 系统 A 在动作词 `w` 上的输出。 -/
def outA (w : List Bool) : Bool := trace sysA_step sysA_out () w

/-- 系统 B 从初态 `q` 出发在动作词 `w` 上的输出。 -/
def outB (q : Bool) (w : List Bool) : Bool := trace sysB_step sysB_out q w

@[simp] theorem outA_eq_false (w : List Bool) : outA w = false := rfl

/-- 全部动作为 `false`（“不按”）时，系统 B 停在初态。 -/
theorem runB_passive (q : Bool) (w : List Bool) (h : ∀ a ∈ w, a = false) :
    run sysB_step q w = q := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    have ha : a = false := h a (by simp)
    have hw : ∀ b ∈ w, b = false := fun b hb => h b (by simp [hb])
    subst ha
    simpa [run, sysB_step] using ih q hw

/-- 被动词（全 `false`）下系统 B 的输出恒为初态读出，即 `false`。 -/
theorem outB_passive (w : List Bool) (h : ∀ a ∈ w, a = false) : outB false w = false := by
  have hrun := runB_passive false w h
  simp [outB, trace, sysB_out, hrun]

/-- **F1-2**（plan F1 `f1_passive_twins`）。

系统 A（单状态、恒读 `false`）与系统 B（两状态、被动保持、按键翻转、初值 `false`）：
* 所有被动观察（全 `false` 动作词）的读数相同（恒 `false`）；
* 单字母干预词 `[true]` 分离二者；
* 空词不分离。 -/
theorem f1_passive_twins :
    (∀ w : List Bool, (∀ a ∈ w, a = false) → outB false w = outA w) ∧
      outA [true] ≠ outB false [true] ∧
      (∀ w : List Bool, w = [] → outA w = outB false w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w h
    rw [outB_passive w h]
    rfl
  · decide
  · intro w hw
    subst hw
    decide

/-- **F1-2（最短分离词恰为长度 1）**：不存在长度 `0` 的分离词，且存在长度 `1` 的分离词。 -/
theorem f1_passive_twins_shortest :
    IsLeast {n : ℕ | ∃ w : List Bool, w.length = n ∧ outA w ≠ outB false w} 1 := by
  constructor
  · exact ⟨[true], rfl, by decide⟩
  · rintro n ⟨w, rfl, hne⟩
    match w with
    | [] => exact absurd (by decide : outA [] = outB false []) hne
    | _ :: _ => simp

/-- **F1-2（可达性 + 状态数差异）**：两系统的每个状态都可由允许动作从初态到达；
两系统状态数分别为 `1` 和 `2`（因此不是靠不可达隐藏状态凑数量）。 -/
theorem f1_passive_twins_reachable :
    (∀ q : Bool, ∃ w : List Bool, run sysB_step false w = q) ∧
      (∀ q : Unit, ∃ w : List Bool, run sysA_step () w = q) ∧
      Fintype.card Unit = 1 ∧ Fintype.card Bool = 2 := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · intro q
    cases q
    · exact ⟨[], rfl⟩
    · exact ⟨[true], by decide⟩
  · intro q
    exact ⟨[], Subsingleton.elim _ _⟩

/-! ## F1.3 · 全动作双胞胎：任何动作词都分不出两套实现 -/

/-- 系统 B′ 的读出：两个状态都读 `false`（转移沿用 `sysB_step` 的两状态轮换）。 -/
def sysTwin_out (_ : Bool) : Bool := false

/-- 系统 B′ 从初态 `q` 出发在动作词 `w` 上的输出。 -/
def outTwin (q : Bool) (w : List Bool) : Bool := trace sysB_step sysTwin_out q w

/-- 状态的行为等价：任何动作词下的输出都相同。 -/
def BehavEq (q q' : Bool) : Prop := ∀ w : List Bool, outTwin q w = outTwin q' w

/-- **F1-3**（plan F1 `f1_all_actions_twins`）。

单状态自环（系统 A）与两状态轮换（系统 B′，输出恒 `false`）：
任何动作词给出的输出都是 `false`，两套内部实现行为完全相同；两系统所有状态均可达，
状态数分别为 `1` 与 `2`。 -/
theorem f1_all_actions_twins :
    (∀ w : List Bool, outTwin false w = false ∧ outA w = false) ∧
      (∀ q : Bool, ∃ w : List Bool, run sysB_step false w = q) ∧
      (∀ q : Unit, ∃ w : List Bool, run sysA_step () w = q) ∧
      Fintype.card Unit = 1 ∧ Fintype.card Bool = 2 := by
  refine ⟨?_, ?_, ?_, by decide, by decide⟩
  · intro w
    exact ⟨rfl, rfl⟩
  · intro q
    cases q
    · exact ⟨[], rfl⟩
    · exact ⟨[true], by decide⟩
  · intro q
    exact ⟨[], Subsingleton.elim _ _⟩

/-- **F1-3（行为商只有 1 类，内部实体数为 2）**：系统 B′ 的两个状态彼此行为不可区分，
因此“解释当前行为所需的最少类数”是 `1`，而“真实内部实体数”是 `2`。
`Fintype.card Bool = 2` 与 `Fintype.card Unit = 1`（见上）给出两个不同的内部计数。 -/
theorem f1_all_actions_twins_behav (q q' : Bool) : BehavEq q q' := by
  intro w
  rfl

/-- **F1-3（一个状态已足以解释全部行为）**：系统 A 的迹与系统 B′ 在初态上的迹逐词相同。 -/
theorem f1_all_actions_twins_min_one :
    (∀ w : List Bool, trace sysA_step sysA_out () w = outTwin false w) ∧
      Fintype.card Unit = 1 := by
  refine ⟨?_, by decide⟩
  intro w
  rfl

/-! ## F2 · 最小隐藏状态代价：日志、合法分组与 `K(D)` -/

section DiscoveryF2

variable {A O : Type*} [DecidableEq A]

/-- 有限实验日志：`D` 是已记录动作词集合（有限、含空词、前缀闭），
`out` 是读数函数，未记录词读 `none`（`mem_iff` 记录二者的对应关系）。
同一词至多一个读数，因此“对同一词报互相矛盾的读数”的确定性模型在一开始就被排除。 -/
structure Log (A O : Type*) where
  /-- 已记录的动作词集合。 -/
  D : Finset (List A)
  /-- 读数：`none` 表示该词未记录。 -/
  out : List A → Option O
  /-- `w` 已记录当且仅当读数非 `none`。 -/
  mem_iff : ∀ w : List A, w ∈ D ↔ out w ≠ none
  /-- 空词总是已记录。 -/
  nil_mem : [] ∈ D
  /-- 前缀闭：记录 `w ++ [a]` 就记录 `w`。 -/
  pre_closed : ∀ (w : List A) (a : A), w ++ [a] ∈ D → w ∈ D

/-- 由有限记录词集 `D` 与读数 `val` 构造日志：未记录词读 `none`。
`nil_mem` / `pre_closed` 由调用者提供，其余各域自动成立。 -/
def logOfFinset (D : Finset (List A)) (val : List A → O)
    (nil_mem : [] ∈ D) (pre_closed : ∀ (w : List A) (a : A), w ++ [a] ∈ D → w ∈ D) :
    Log A O where
  D := D
  out w := if w ∈ D then some (val w) else none
  mem_iff w := by by_cases h : w ∈ D <;> simp [h]
  nil_mem := nil_mem
  pre_closed := pre_closed

theorem logOfFinset_out_of_mem {D : Finset (List A)} {val : List A → O}
    {h1 : [] ∈ D} {h2 : ∀ (w : List A) (a : A), w ++ [a] ∈ D → w ∈ D}
    {w : List A} (hw : w ∈ D) :
    (logOfFinset D val h1 h2).out w = some (val w) := by
  simp [logOfFinset, hw]

theorem logOfFinset_out_of_not_mem {D : Finset (List A)} {val : List A → O}
    {h1 : [] ∈ D} {h2 : ∀ (w : List A) (a : A), w ++ [a] ∈ D → w ∈ D}
    {w : List A} (hw : w ∉ D) :
    (logOfFinset D val h1 h2).out w = none := by
  simp [logOfFinset, hw]

/-- `M` 实现日志 `L`：每个已记录词的读数等于机器从初态执行该词后的状态读出。 -/
def Realizes {A O : Type*} (L : Log A O) {Q : Type*} (M : MooreMachine Q A O) : Prop :=
  ∀ (w : List A) (y : O), L.out w = some y → M.out (run M.step M.init w) = y

/-- 合法分组：已记录词按 `ℕ` 编号分块，满足
(i) 同块前缀读数相同；
(ii) 同块前缀的**已记录**单步后继仍在同块（稳定条件）。
未记录词上的取值无关（条件只约束已记录词）。 -/
def IsLegal (L : Log A O) (blk : List A → ℕ) : Prop :=
  (∀ u v : List A, L.out u ≠ none → L.out v ≠ none → blk u = blk v → L.out u = L.out v) ∧
    ∀ (u v : List A) (a : A), L.out u ≠ none → L.out v ≠ none → blk u = blk v →
      L.out (u ++ [a]) ≠ none → L.out (v ++ [a]) ≠ none →
        blk (u ++ [a]) = blk (v ++ [a])

/-- 分组在已记录词上取到的块数（未记录词不计）。 -/
def blockCount (L : Log A O) (blk : List A → ℕ) : ℕ := (L.D.image blk).card

/-- 把每个已记录词离散编码到 `ℕ`（不同记录词得不同编号）；未记录词任意取 `0`。
它总是合法分组，用来保证合法分组集合非空。 -/
noncomputable def discreteBlock (L : Log A O) : List A → ℕ :=
  fun w => if h : w ∈ L.D then (Fintype.equivFin ↥L.D ⟨w, h⟩).val else 0

theorem discreteBlock_of_mem {L : Log A O} {w : List A} (hw : w ∈ L.D) :
    discreteBlock L w = (Fintype.equivFin ↥L.D ⟨w, hw⟩).val := by
  unfold discreteBlock
  exact dite_eq_left hw

theorem discreteBlock_injOn {L : Log A O} {u v : List A} (hu : u ∈ L.D) (hv : v ∈ L.D)
    (h : discreteBlock L u = discreteBlock L v) : u = v := by
  rw [discreteBlock_of_mem hu, discreteBlock_of_mem hv] at h
  have heq : (⟨u, hu⟩ : ↥L.D) = ⟨v, hv⟩ :=
    (Fintype.equivFin ↥L.D).injective (Fin.ext h)
  exact congrArg Subtype.val heq

theorem isLegal_discreteBlock (L : Log A O) : IsLegal L (discreteBlock L) := by
  have key : ∀ u v : List A, u ∈ L.D → v ∈ L.D → discreteBlock L u = discreteBlock L v →
      u = v := fun u v hu hv h => discreteBlock_injOn hu hv h
  constructor
  · intro u v hu hv hb
    rw [key u v ((L.mem_iff u).mpr hu) ((L.mem_iff v).mpr hv) hb]
  · intro u v a hu hv hb _ _
    rw [key u v ((L.mem_iff u).mpr hu) ((L.mem_iff v).mpr hv) hb]

theorem blockCount_discreteBlock (L : Log A O) :
    blockCount L (discreteBlock L) = L.D.card := by
  rw [blockCount]
  exact Finset.card_image_of_injOn (fun u hu v hv h => discreteBlock_injOn hu hv h)

/-- `K(D)`：合法分组的最少块数。 -/
noncomputable def K (L : Log A O) : ℕ :=
  sInf {c : ℕ | ∃ blk : List A → ℕ, IsLegal L blk ∧ blockCount L blk = c}

theorem K_nonempty (L : Log A O) :
    {c : ℕ | ∃ blk : List A → ℕ, IsLegal L blk ∧ blockCount L blk = c}.Nonempty :=
  ⟨L.D.card, discreteBlock L, isLegal_discreteBlock L, blockCount_discreteBlock L⟩

/-- `K` 是任意合法分组块数的下界。 -/
theorem K_le_blockCount (L : Log A O) {blk : List A → ℕ} (h : IsLegal L blk) :
    K L ≤ blockCount L blk :=
  Nat.sInf_le ⟨blk, h, rfl⟩

/-- `K` 由某个合法分组取到。 -/
theorem exists_K_spec (L : Log A O) :
    ∃ blk : List A → ℕ, IsLegal L blk ∧ blockCount L blk = K L :=
  Nat.sInf_mem (K_nonempty L)

/-- 日志至少含空词，故至少需要一个块：`1 ≤ K(D)`。 -/
theorem one_le_K (L : Log A O) : 1 ≤ K L := by
  obtain ⟨blk, -, hc⟩ := exists_K_spec L
  have hpos : 0 < blockCount L blk := by
    rw [blockCount, Finset.card_pos]
    exact ⟨blk [], Finset.mem_image.mpr ⟨[], L.nil_mem, rfl⟩⟩
  omega

/-- 合法分组 `blk` 在已记录词上取到的块组成的有限类型（以 `ℕ` 值表示块）。 -/
abbrev Blocks (L : Log A O) (blk : List A → ℕ) : Type := ↥(L.D.image blk)

theorem card_Blocks (L : Log A O) (blk : List A → ℕ) :
    Fintype.card (Blocks L blk) = blockCount L blk := by
  rw [blockCount]
  exact Fintype.card_coe _

/-- 块 `q` 的一个已记录代表词。 -/
noncomputable def blockRep (L : Log A O) (blk : List A → ℕ) (q : Blocks L blk) : List A :=
  Classical.choose (Finset.mem_image.mp q.2)

theorem blockRep_mem (L : Log A O) (blk : List A → ℕ) (q : Blocks L blk) :
    blockRep L blk q ∈ L.D :=
  (Classical.choose_spec (Finset.mem_image.mp q.2)).1

theorem blockRep_blk (L : Log A O) (blk : List A → ℕ) (q : Blocks L blk) :
    blk (blockRep L blk q) = q.1 :=
  (Classical.choose_spec (Finset.mem_image.mp q.2)).2

/-- 由块的代表词读出该块的输出。 -/
noncomputable def outOfBlk (L : Log A O) (blk : List A → ℕ) (q : Blocks L blk) : O :=
  Classical.choose (Option.ne_none_iff_exists'.mp
    ((L.mem_iff (blockRep L blk q)).mp (blockRep_mem L blk q)))

theorem outOfBlk_spec (L : Log A O) (blk : List A → ℕ) (q : Blocks L blk) :
    L.out (blockRep L blk q) = some (outOfBlk L blk q) :=
  Classical.choose_spec (Option.ne_none_iff_exists'.mp
    ((L.mem_iff (blockRep L blk q)).mp (blockRep_mem L blk q)))

/-- 合法性 (i) 保证块输出与代表词选取无关。 -/
theorem outOfBlk_eq_of_mem (L : Log A O) (blk : List A → ℕ) (hl : IsLegal L blk)
    {q : Blocks L blk} {u : List A} (hq : blk u = q.1) {y : O}
    (hy : L.out u = some y) : outOfBlk L blk q = y := by
  have hrep := blockRep_mem L blk q
  have hrepb := blockRep_blk L blk q
  have hne_u : L.out u ≠ none := by rw [hy]; exact Option.some_ne_none y
  have hne_rep : L.out (blockRep L blk q) ≠ none := (L.mem_iff _).mp hrep
  have heq : L.out (blockRep L blk q) = L.out u :=
    hl.1 (blockRep L blk q) u hne_rep hne_u (by rw [hrepb, hq])
  have hspec := outOfBlk_spec L blk q
  rw [heq, hy] at hspec
  exact (Option.some.inj hspec).symm

/-- 块 `q` 在动作 `a` 下是否存在“同块已记录前驱 `u` 且 `u ++ [a]` 已记录”的转移。 -/
def HasStep (L : Log A O) (blk : List A → ℕ) (q : Blocks L blk) (a : A) : Prop :=
  ∃ u : List A, u ∈ L.D ∧ blk u = q.1 ∧ u ++ [a] ∈ L.D

/-- 由分组定义的转移：存在这样的已记录转移就取后继的块；
否则留在原块（缺失转移任意补全）。 -/
noncomputable def stepOfBlk (L : Log A O) (blk : List A → ℕ) :
    Blocks L blk → A → Blocks L blk := by
  classical
  exact fun q a =>
    if hex : HasStep L blk q a then
      ⟨blk (Classical.choose hex ++ [a]),
        Finset.mem_image.mpr
          ⟨Classical.choose hex ++ [a], (Classical.choose_spec hex).2.2, rfl⟩⟩
    else q

/-- 合法性 (ii) 保证转移良定义：任何同块已记录前驱的已记录后继都落在同一块。 -/
theorem stepOfBlk_val (L : Log A O) (blk : List A → ℕ) (hl : IsLegal L blk)
    (q : Blocks L blk) (a : A) {u : List A} (hu : u ∈ L.D) (hq : blk u = q.1)
    (hua : u ++ [a] ∈ L.D) :
    (stepOfBlk L blk q a).1 = blk (u ++ [a]) := by
  classical
  have hex : HasStep L blk q a := ⟨u, hu, hq, hua⟩
  have hstep : (stepOfBlk L blk q a).1 = blk (Classical.choose hex ++ [a]) := by
    exact congrArg Subtype.val (dite_eq_left (c := HasStep L blk q a) hex)
  rw [hstep]
  obtain ⟨hD, hb, hD'⟩ := Classical.choose_spec hex
  exact hl.2 (Classical.choose hex) u a ((L.mem_iff _).mp hD) ((L.mem_iff _).mp hu)
    (hb.trans hq.symm) ((L.mem_iff _).mp hD') ((L.mem_iff _).mp hua)

/-- 初态：空词所在的块。 -/
noncomputable def initOfBlk (L : Log A O) (blk : List A → ℕ) : Blocks L blk :=
  ⟨blk [], Finset.mem_image.mpr ⟨[], L.nil_mem, rfl⟩⟩

theorem initOfBlk_val (L : Log A O) (blk : List A → ℕ) :
    (initOfBlk L blk).1 = blk [] := rfl

/-- 由合法分组构造的 Moore 机：状态 = 分组在已记录词上的块。 -/
noncomputable def machineOfBlk (L : Log A O) (blk : List A → ℕ) :
    MooreMachine (Blocks L blk) A O where
  step := stepOfBlk L blk
  out := outOfBlk L blk
  init := initOfBlk L blk

/-- 归纳主引理：对已记录词 `w`，机器到达的块正是 `blk w`。 -/
theorem run_machineOfBlk_val (L : Log A O) (blk : List A → ℕ) (hl : IsLegal L blk) :
    ∀ w : List A, w ∈ L.D →
      (run (machineOfBlk L blk).step (machineOfBlk L blk).init w).1 = blk w := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro _
    exact initOfBlk_val L blk
  | append_singleton v a ih =>
    intro hw
    have hv : v ∈ L.D := L.pre_closed v a hw
    rw [run_append_singleton]
    exact stepOfBlk_val L blk hl _ a hv (ih hv).symm hw

/-- **回向（构造）方向**：任何合法分组都给出一个实现日志的 Moore 机。 -/
theorem realizes_machineOfBlk (L : Log A O) (blk : List A → ℕ) (hl : IsLegal L blk) :
    Realizes L (machineOfBlk L blk) := by
  intro w y hw
  have hwD : w ∈ L.D := (L.mem_iff w).mpr (by rw [hw]; exact Option.some_ne_none y)
  exact outOfBlk_eq_of_mem L blk hl (run_machineOfBlk_val L blk hl w hwD).symm hw

/-- 机器把动作词送到“其到达状态在 `Q ≃ Fin (card Q)` 枚举下的编号”，作为该词的分块。 -/
noncomputable def machineBlock {Q : Type*} [Fintype Q] (M : MooreMachine Q A O)
    (w : List A) : ℕ :=
  (Fintype.equivFin Q (run M.step M.init w)).val

theorem machineBlock_eq_iff {Q : Type*} [Fintype Q] {M : MooreMachine Q A O}
    {u v : List A} :
    machineBlock M u = machineBlock M v ↔ run M.step M.init u = run M.step M.init v := by
  constructor
  · intro h
    exact (Fintype.equivFin Q).injective (Fin.ext h)
  · intro h
    simp [machineBlock, h]

/-- **任何实现都诱导一个合法分组**：`blk w` = 到达状态的编号。
(i) 同块即同状态，故读数相同；(ii) 同块的两词后继状态相同。 -/
theorem isLegal_machineBlock {Q : Type*} [Fintype Q] {L : Log A O}
    {M : MooreMachine Q A O} (hM : Realizes L M) : IsLegal L (machineBlock M) := by
  constructor
  · intro u v hu hv hb
    obtain ⟨yu, hyu⟩ := Option.ne_none_iff_exists'.mp hu
    obtain ⟨yv, hyv⟩ := Option.ne_none_iff_exists'.mp hv
    have hru : M.out (run M.step M.init u) = yu := hM u yu hyu
    have hrv : M.out (run M.step M.init v) = yv := hM v yv hyv
    have hrun : run M.step M.init u = run M.step M.init v := machineBlock_eq_iff.mp hb
    rw [hyu, hyv, ← hru, ← hrv, hrun]
  · intro u v a _ _ hb _ _
    rw [machineBlock_eq_iff, run_append_singleton, run_append_singleton,
      machineBlock_eq_iff.mp hb]

/-- 机器诱导的分组块数不超过机器状态数：块是到达状态的像。 -/
theorem blockCount_machineBlock_le {Q : Type*} [Fintype Q] {L : Log A O}
    (M : MooreMachine Q A O) : blockCount L (machineBlock M) ≤ Fintype.card Q := by
  classical
  have hfactor : L.D.image (machineBlock M) =
      (L.D.image (fun w => run M.step M.init w)).image
        (fun q => (Fintype.equivFin Q q).val) := by
    rw [Finset.image_image]
    rfl
  calc blockCount L (machineBlock M)
      = ((L.D.image (fun w => run M.step M.init w)).image
          (fun q => (Fintype.equivFin Q q).val)).card := by rw [blockCount, hfactor]
    _ ≤ (L.D.image (fun w => run M.step M.init w)).card := Finset.card_image_le
    _ ≤ (Finset.univ : Finset Q).card := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card Q := Finset.card_univ

/-- 给机器补上 `k - card Q` 个不可达填充状态，使状态数恰为 `k`
（行为不变，只是把“至多 k”精确化为“恰为 k”）。 -/
noncomputable def padMachine {Q A O : Type*} [Fintype Q] (M : MooreMachine Q A O) (k : ℕ)
    (_h : Fintype.card Q ≤ k) : MooreMachine (Q ⊕ Fin (k - Fintype.card Q)) A O where
  step q a := match q with
    | Sum.inl q => Sum.inl (M.step q a)
    | Sum.inr i => Sum.inr i
  out q := match q with
    | Sum.inl q => M.out q
    | Sum.inr _ => M.out M.init
  init := Sum.inl M.init

theorem run_padMachine {Q A O : Type*} [Fintype Q] (M : MooreMachine Q A O) (k : ℕ)
    (h : Fintype.card Q ≤ k) (q : Q) (w : List A) :
    run (padMachine M k h).step (Sum.inl q) w = Sum.inl (run M.step q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    show run (padMachine M k h).step (Sum.inl (M.step q a)) w =
      Sum.inl (run M.step (M.step q a) w)
    exact ih (M.step q a)

theorem realizes_padMachine {Q A O : Type*} [Fintype Q] {L : Log A O}
    {M : MooreMachine Q A O} (hM : Realizes L M) (k : ℕ) (h : Fintype.card Q ≤ k) :
    Realizes L (padMachine M k h) := by
  intro w y hw
  show (padMachine M k h).out (run (padMachine M k h).step (Sum.inl M.init) w) = y
  rw [run_padMachine M k h M.init w]
  exact hM w y hw

theorem card_padState (Q : Type*) [Fintype Q] (k : ℕ) (h : Fintype.card Q ≤ k) :
    Fintype.card (Q ⊕ Fin (k - Fintype.card Q)) = k := by
  rw [Fintype.card_sum, Fintype.card_fin]
  exact Nat.add_sub_of_le h

/-- **F2 主定理**（plan F2 `f2_min_states_partition`）。

精确解释有限前缀闭日志 `L` 所需的最少确定性 Moore 状态数恰为 `K L`：
存在状态数恰为 `k` 的确定性 Moore 机实现 `L`，当且仅当 `K L ≤ k`。
（`[Nonempty O]` 是题设口径；实际上由 `L : Log A O` 已可推出，见 `Log` 的 `nil_mem`。） -/
theorem f2_min_states_partition [Nonempty O] (L : Log A O) (k : ℕ) :
    (∃ (Q : Type) (_ : Fintype Q) (M : MooreMachine Q A O),
        Fintype.card Q = k ∧ Realizes L M) ↔ K L ≤ k := by
  classical
  constructor
  · rintro ⟨Q, instQ, M, hcard, hreal⟩
    letI : Fintype Q := instQ
    have hcard' : Fintype.card Q = k := hcard
    have hl : IsLegal L (machineBlock M) := isLegal_machineBlock hreal
    calc K L ≤ blockCount L (machineBlock M) := K_le_blockCount L hl
      _ ≤ Fintype.card Q := blockCount_machineBlock_le M
      _ = k := hcard'
  · intro hk
    obtain ⟨blk, hl, hcount⟩ := exists_K_spec L
    have hQk : Fintype.card (Blocks L blk) ≤ k := by
      rw [card_Blocks, hcount]
      exact hk
    refine ⟨Blocks L blk ⊕ Fin (k - Fintype.card (Blocks L blk)), inferInstance,
      padMachine (machineOfBlk L blk) k hQk, card_padState (Blocks L blk) k hQk, ?_⟩
    exact realizes_padMachine (L := L) (realizes_machineOfBlk L blk hl) k hQk

/-- **F2 推论（最小值表述）**：恰好实现日志所需的最少状态数就是 `K L`
（`K L` 是“可实现状态数”集合的最小值，故该集合非空且有最小元）。 -/
theorem f2_min_state_count_eq_K [Nonempty O] (L : Log A O) :
    IsLeast {k : ℕ | ∃ (Q : Type) (_ : Fintype Q) (M : MooreMachine Q A O),
      Fintype.card Q = k ∧ Realizes L M} (K L) := by
  constructor
  · exact (f2_min_states_partition L (K L)).mpr (le_refl _)
  · rintro k hk
    exact (f2_min_states_partition L k).mp hk

/-- 日志中实际观测到的输出集合（已记录词的读数）。 -/
noncomputable def observedValues [Nonempty O] (L : Log A O) : Finset O := by
  classical
  exact L.D.attach.image (fun w => (L.out w.1).getD (Classical.arbitrary O))

theorem mem_observedValues [Nonempty O] (L : Log A O) {y : O} :
    y ∈ observedValues L ↔ ∃ w ∈ L.D, L.out w = some y := by
  classical
  constructor
  · intro h
    rw [observedValues, Finset.mem_image] at h
    obtain ⟨w, -, hwy⟩ := h
    obtain ⟨y', hy'⟩ := Option.ne_none_iff_exists'.mp ((L.mem_iff w.1).mp w.2)
    rw [hy'] at hwy
    simp at hwy
    exact ⟨w.1, w.2, by rw [hy', hwy]⟩
  · rintro ⟨w, hw, hout⟩
    rw [observedValues, Finset.mem_image]
    exact ⟨⟨w, hw⟩, Finset.mem_attach L.D _, by rw [hout]; rfl⟩

/-- **F2 `f2_hidden_gap` 的一般不等式**：实际观测到的输出种类数不超过 `K(D)`；
差额 `K(D) - |range o|` 是“相对可见读数至少必须补出的状态数”，不是隐藏比特数。 -/
theorem card_observedValues_le_K [Nonempty O] (L : Log A O) :
    (observedValues L).card ≤ K L := by
  classical
  obtain ⟨blk, hl, hcount⟩ := exists_K_spec L
  let g : O → ℕ := fun y =>
    if hex : ∃ w ∈ L.D, L.out w = some y then blk (Classical.choose hex) else 0
  have hgmaps : ∀ y ∈ observedValues L, g y ∈ L.D.image blk := by
    intro y hy
    rw [mem_observedValues] at hy
    have hex : ∃ w ∈ L.D, L.out w = some y := hy
    have hg : g y = blk (Classical.choose hex) := dite_eq_left hex
    rw [hg]
    exact Finset.mem_image.mpr ⟨Classical.choose hex, (Classical.choose_spec hex).1, rfl⟩
  have hginj : Set.InjOn g ↑(observedValues L) := by
    intro y hy y' hy' hgy
    have hmy : y ∈ observedValues L := hy
    have hmy' : y' ∈ observedValues L := hy'
    rw [mem_observedValues] at hmy hmy'
    have hex : ∃ w ∈ L.D, L.out w = some y := hmy
    have hex' : ∃ w ∈ L.D, L.out w = some y' := hmy'
    have hg : blk (Classical.choose hex) = blk (Classical.choose hex') := by
      have h1 : g y = blk (Classical.choose hex) := dite_eq_left hex
      have h2 : g y' = blk (Classical.choose hex') := dite_eq_left hex'
      rw [h1, h2] at hgy
      exact hgy
    have hone : L.out (Classical.choose hex) = L.out (Classical.choose hex') :=
      hl.1 _ _ ((L.mem_iff _).mp (Classical.choose_spec hex).1)
        ((L.mem_iff _).mp (Classical.choose_spec hex').1) hg
    rw [(Classical.choose_spec hex).2, (Classical.choose_spec hex').2] at hone
    exact Option.some.inj hone
  calc (observedValues L).card
      = ((observedValues L).image g).card := (Finset.card_image_of_injOn hginj).symm
    _ ≤ (L.D.image blk).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr hgmaps)
    _ = K L := hcount

end DiscoveryF2

/-! ## F2 验收例

* `A, A, B`：动作字母 `Bool`，记录全部长度 `≤ 2` 的动作词；长度 `0,1` 读 `A = false`，
  长度 `2` 读 `B = true`。两个 `A` 词（长度 0 与长度 1）不能同块：稳定性迫使长度 1 与
  长度 2 的块相同，而其读数不同。结论 `K = 3`。
* 只记录长度 `0,1`（读数 `A,A`）：`K = 1`。
* `f2_hidden_gap`：`K - |range o|` 分别为 `1` 与 `0`——补充状态数（不是隐藏比特数）。
* `f2_naive_merge_not_transitive`：不完整日志上“尚未发现冲突”的朴素合并关系不传递。 -/

section DiscoveryExamples

/-- 例 1 的记录词集：动作字母 `Bool` 的全部长度 `≤ 2` 的动作词。 -/
def exD2 : Finset (List Bool) :=
  {[], [false], [true], [false, false], [false, true], [true, false], [true, true]}

theorem mem_exD2_iff (w : List Bool) : w ∈ exD2 ↔ w.length ≤ 2 := by
  constructor
  · intro h
    simp only [exD2, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro h
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · simp [exD2]
    · cases a <;> simp [exD2]
    · cases a <;> cases b <;> simp [exD2]
    · simp only [List.length_cons] at h
      omega

/-- 例 1 的读数：长度 `≤ 1` 读 `false`（`A`），长度 `2` 读 `true`（`B`）。 -/
def exVal2 (w : List Bool) : Bool := if w.length ≤ 1 then false else true

/-- 例 1 的日志：读数依长度为 `A, A, B`。 -/
def exLogAAB : Log Bool Bool :=
  logOfFinset exD2 exVal2 (by decide)
    (by
      intro w a h
      rw [mem_exD2_iff] at h ⊢
      have h2 : (w ++ [a]).length = w.length + 1 := by simp
      omega)

/-- 例 1 的候选分组：按长度截断到 `2` 分块（长度 `0`、`1`、`≥ 2` 各一块）。 -/
def exBlk2 (w : List Bool) : ℕ := min w.length 2

theorem isLegal_exBlk2 : IsLegal exLogAAB exBlk2 := by
  have hmem_of_out : ∀ {w : List Bool}, exLogAAB.out w ≠ none → w ∈ exD2 := by
    intro w h
    by_contra hw
    simp [exLogAAB, logOfFinset, hw] at h
  constructor
  · intro u v hu hv hb
    have huD : u ∈ exD2 := hmem_of_out hu
    have hvD : v ∈ exD2 := hmem_of_out hv
    have hlenu : u.length ≤ 2 := (mem_exD2_iff u).mp huD
    have hlenv : v.length ≤ 2 := (mem_exD2_iff v).mp hvD
    have hlen : u.length = v.length := by
      simpa only [exBlk2, min_eq_left hlenu, min_eq_left hlenv] using hb
    have hval : exVal2 u = exVal2 v := by simp only [exVal2, hlen]
    have hou : exLogAAB.out u = some (exVal2 u) := by simp [exLogAAB, logOfFinset, huD]
    have hov : exLogAAB.out v = some (exVal2 v) := by simp [exLogAAB, logOfFinset, hvD]
    rw [hou, hov, hval]
  · intro u v a hu hv hb hua hva
    have huD : u ∈ exD2 := hmem_of_out hu
    have hvD : v ∈ exD2 := hmem_of_out hv
    have huaD : u ++ [a] ∈ exD2 := hmem_of_out hua
    have hvaD : v ++ [a] ∈ exD2 := hmem_of_out hva
    have hlenu : u.length ≤ 2 := (mem_exD2_iff u).mp huD
    have hlenv : v.length ≤ 2 := (mem_exD2_iff v).mp hvD
    have hlen : u.length = v.length := by
      simpa only [exBlk2, min_eq_left hlenu, min_eq_left hlenv] using hb
    have hlenua : (u ++ [a]).length ≤ 2 := (mem_exD2_iff _).mp huaD
    have hlenva : (v ++ [a]).length ≤ 2 := (mem_exD2_iff _).mp hvaD
    have h1 : (u ++ [a]).length = u.length + 1 := by simp
    have h2 : (v ++ [a]).length = v.length + 1 := by simp
    simp only [exBlk2]
    rw [min_eq_left hlenua, min_eq_left hlenva, h1, h2, hlen]

theorem blockCount_exBlk2 : blockCount exLogAAB exBlk2 = 3 := by
  unfold blockCount
  decide

theorem K_exLogAAB_le : K exLogAAB ≤ 3 := by
  have h := K_le_blockCount exLogAAB isLegal_exBlk2
  rwa [blockCount_exBlk2] at h

/-- 任何实现例 1 日志的确定机器至少有 3 个状态。
证明：`q0 = run init []`、`q1 = run init [false]`、`s = step q1 false` 三状态互异
（读数分别 `A, A, B`，且 `q0 = q1` 会迫使 `s = q1 = q0`）。 -/
theorem exLogAAB_no_two_states {Q : Type} [Fintype Q] (M : MooreMachine Q Bool Bool)
    (hM : Realizes exLogAAB M) : 3 ≤ Fintype.card Q := by
  classical
  let q0 : Q := run M.step M.init []
  let q1 : Q := run M.step M.init [false]
  let s : Q := M.step q1 false
  have h0 : M.out q0 = false := by
    have h := hM [] false (by simp [exLogAAB, logOfFinset, exD2, exVal2])
    simpa [q0] using h
  have h1 : M.out q1 = false := by
    have h := hM [false] false (by simp [exLogAAB, logOfFinset, exD2, exVal2])
    simpa [q1] using h
  have hs : M.out s = true := by
    have h := hM [false, false] true (by simp [exLogAAB, logOfFinset, exD2, exVal2])
    have hrun : run M.step M.init [false, false] = M.step q1 false := by
      have := run_append_singleton M.step M.init [false] false
      simpa [q1] using this
    rw [hrun] at h
    simpa [s] using h
  have hs0 : s ≠ q0 := by
    intro h
    rw [h, h0] at hs
    exact absurd hs (by decide)
  have hs1 : s ≠ q1 := by
    intro h
    rw [h, h1] at hs
    exact absurd hs (by decide)
  have h01 : q0 ≠ q1 := by
    intro h
    apply hs0
    calc s = M.step q1 false := rfl
      _ = M.step q0 false := by rw [← h]
      _ = q1 := rfl
      _ = q0 := h.symm
  have hcard : ({q0, q1, s} : Finset Q).card = 3 := by
    have h1' : q0 ∉ ({q1, s} : Finset Q) := by simp [h01, Ne.symm hs0]
    have h2' : q1 ∉ ({s} : Finset Q) := by simp [Ne.symm hs1]
    rw [Finset.card_insert_of_notMem h1', Finset.card_insert_of_notMem h2',
      Finset.card_singleton]
  have hle := Finset.card_le_univ ({q0, q1, s} : Finset Q)
  rw [hcard] at hle
  exact hle

/-- **验收例**：例 1 的日志恰好需要 `K = 3` 个状态。 -/
theorem K_exLogAAB : K exLogAAB = 3 := by
  have hle : K exLogAAB ≤ 3 := K_exLogAAB_le
  have hge : 3 ≤ K exLogAAB := by
    obtain ⟨Q, inst, M, hcard, hreal⟩ :=
      (f2_min_states_partition (L := exLogAAB) (k := K exLogAAB)).mpr (le_refl _)
    letI : Fintype Q := inst
    have hcard' : Fintype.card Q = K exLogAAB := hcard
    have h := exLogAAB_no_two_states M hreal
    omega
  omega

/-- 例 2 的记录词集：动作字母 `Bool` 的长度 `≤ 1` 的动作词。 -/
def exD1 : Finset (List Bool) := {[], [false], [true]}

theorem mem_exD1_iff (w : List Bool) : w ∈ exD1 ↔ w.length ≤ 1 := by
  constructor
  · intro h
    simp only [exD1, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> decide
  · intro h
    rcases w with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [exD1]
    · cases a <;> simp [exD1]
    · simp only [List.length_cons] at h
      omega

/-- 例 2 的日志：只记录长度 `≤ 1` 的词，读数恒为 `false`（`A, A`）。 -/
def exLogAA : Log Bool Bool :=
  logOfFinset exD1 (fun _ => false) (by decide)
    (by
      intro w a h
      rw [mem_exD1_iff] at h ⊢
      have h2 : (w ++ [a]).length = w.length + 1 := by simp
      omega)

theorem isLegal_exConst : IsLegal exLogAA (fun _ => 0) := by
  have hmem_of_out : ∀ {w : List Bool}, exLogAA.out w ≠ none → w ∈ exD1 := by
    intro w h
    by_contra hw
    simp [exLogAA, logOfFinset, hw] at h
  constructor
  · intro u v hu hv _
    have huD : u ∈ exD1 := hmem_of_out hu
    have hvD : v ∈ exD1 := hmem_of_out hv
    have hou : exLogAA.out u = some false := by simp [exLogAA, logOfFinset, huD]
    have hov : exLogAA.out v = some false := by simp [exLogAA, logOfFinset, hvD]
    rw [hou, hov]
  · intro u v a _ _ _ _ _
    rfl

theorem blockCount_exConst : blockCount exLogAA (fun _ => 0) = 1 := by
  unfold blockCount
  decide

/-- **验收例**：只记录 `A, A` 时一个状态就足够（`K = 1`）。 -/
theorem K_exLogAA : K exLogAA = 1 := by
  have hle : K exLogAA ≤ 1 := by
    have h := K_le_blockCount exLogAA isLegal_exConst
    rwa [blockCount_exConst] at h
  have hge := one_le_K exLogAA
  omega

/-- 例 1 与例 2 的日志在已记录词上实际出现的输出集合。 -/
def observedOutputsBool (L : Log Bool Bool) : Finset Bool :=
  L.D.image (fun w => (L.out w).getD false)

theorem observedOutputsBool_exLogAAB : observedOutputsBool exLogAAB = Finset.univ := by
  decide

theorem observedOutputsBool_exLogAA : observedOutputsBool exLogAA = {false} := by
  decide

/-- **F2 `f2_hidden_gap`（例 1）**：`K = 3`，可见读数只有 `2` 种，
故相对可见读数至少必须补出 `1` 个状态（这不是隐藏比特数）。 -/
theorem f2_hidden_gap_AAB :
    K exLogAAB - (observedOutputsBool exLogAAB).card = 1 := by
  rw [K_exLogAAB, observedOutputsBool_exLogAAB, Finset.card_univ, Fintype.card_bool]

/-- **F2 `f2_hidden_gap`（例 2）**：`K = 1 = |range o|`，无需补充状态。 -/
theorem f2_hidden_gap_AA :
    K exLogAA - (observedOutputsBool exLogAA).card = 0 := by
  rw [K_exLogAA, observedOutputsBool_exLogAA, Finset.card_singleton]

/-! ### 单动作字母版本（逐字对应验收例：一个动作字母，读数 `A, A, B`） -/

/-- 只有一个动作字母 `()` 时的记录词集：长度 `0, 1, 2` 的三个词。 -/
def exUnitD : Finset (List Unit) := {[], [()], [(), ()]}

/-- 单动作字母读数：长度 `0,1` 读 `false`（`A`），长度 `2` 读 `true`（`B`）。 -/
def exUnitOut : List Unit → Option Bool
  | [] => some false
  | [_] => some false
  | [_, _] => some true
  | _ => none

/-- 单动作字母读数的“可见值”：长度 `≤ 1` 为 `false`，长度 `2` 为 `true`。 -/
def exUnitVal (w : List Unit) : Bool := if w.length ≤ 1 then false else true

theorem mem_exUnitD_iff (w : List Unit) : w ∈ exUnitD ↔ w.length ≤ 2 := by
  constructor
  · intro h
    simp only [exUnitD, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> decide
  · intro h
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · simp [exUnitD]
    · cases a
      simp [exUnitD]
    · cases a
      cases b
      simp [exUnitD]
    · simp only [List.length_cons] at h
      omega

theorem exUnitOut_ne_none_iff (w : List Unit) : exUnitOut w ≠ none ↔ w.length ≤ 2 := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp [exUnitOut]
  · simp [exUnitOut]
  · simp [exUnitOut]
  · simp [exUnitOut]

/-- 单动作字母日志：读数依长度为 `A, A, B`。 -/
def exUnitLog : Log Unit Bool where
  D := exUnitD
  out := exUnitOut
  mem_iff w := by
    rw [mem_exUnitD_iff]
    exact (exUnitOut_ne_none_iff w).symm
  nil_mem := by decide
  pre_closed w a h := by
    have hle : (w ++ [a]).length ≤ 2 := (mem_exUnitD_iff _).mp h
    rw [show w ∈ exUnitD ↔ w.length ≤ 2 from mem_exUnitD_iff w]
    have h2 : (w ++ [a]).length = w.length + 1 := by simp
    omega

theorem exUnitOut_eq_some_val {w : List Unit} (h : w.length ≤ 2) :
    exUnitOut w = some (exUnitVal w) := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp [exUnitOut, exUnitVal]
  · simp [exUnitOut, exUnitVal]
  · simp [exUnitOut, exUnitVal]
  · simp only [List.length_cons] at h
    omega

/-- 单动作字母版本的候选分组：按长度截断到 `2`。 -/
def exUnitBlk (w : List Unit) : ℕ := min w.length 2

theorem isLegal_exUnitBlk : IsLegal exUnitLog exUnitBlk := by
  have hmem_of_out : ∀ {w : List Unit}, exUnitLog.out w ≠ none → w ∈ exUnitD := by
    intro w h
    rw [mem_exUnitD_iff]
    rw [show exUnitLog.out w ≠ none ↔ w.length ≤ 2 from exUnitOut_ne_none_iff w] at h
    exact h
  constructor
  · intro u v hu hv hb
    have huD : u.length ≤ 2 := (mem_exUnitD_iff u).mp (hmem_of_out hu)
    have hvD : v.length ≤ 2 := (mem_exUnitD_iff v).mp (hmem_of_out hv)
    have hlen : u.length = v.length := by
      simpa only [exUnitBlk, min_eq_left huD, min_eq_left hvD] using hb
    have hval : exUnitVal u = exUnitVal v := by simp only [exUnitVal, hlen]
    have hou : exUnitLog.out u = some (exUnitVal u) := exUnitOut_eq_some_val huD
    have hov : exUnitLog.out v = some (exUnitVal v) := exUnitOut_eq_some_val hvD
    rw [hou, hov, hval]
  · intro u v a hu hv hb hua hva
    have huD : u.length ≤ 2 := (mem_exUnitD_iff u).mp (hmem_of_out hu)
    have hvD : v.length ≤ 2 := (mem_exUnitD_iff v).mp (hmem_of_out hv)
    have hlen : u.length = v.length := by
      simpa only [exUnitBlk, min_eq_left huD, min_eq_left hvD] using hb
    have hlenua : (u ++ [a]).length ≤ 2 :=
      (mem_exUnitD_iff _).mp (hmem_of_out hua)
    have hlenva : (v ++ [a]).length ≤ 2 :=
      (mem_exUnitD_iff _).mp (hmem_of_out hva)
    have h1 : (u ++ [a]).length = u.length + 1 := by simp
    have h2 : (v ++ [a]).length = v.length + 1 := by simp
    simp only [exUnitBlk]
    rw [min_eq_left hlenua, min_eq_left hlenva, h1, h2, hlen]

theorem blockCount_exUnitBlk : blockCount exUnitLog exUnitBlk = 3 := by
  unfold blockCount
  decide

theorem K_exUnitLog_le : K exUnitLog ≤ 3 := by
  have h := K_le_blockCount exUnitLog isLegal_exUnitBlk
  rwa [blockCount_exUnitBlk] at h

/-- 任何实现单动作字母日志的机器至少有 3 个状态（`A, A, B` 三读数迫使三状态互异）。 -/
theorem exUnitLog_no_two_states {Q : Type} [Fintype Q] (M : MooreMachine Q Unit Bool)
    (hM : Realizes exUnitLog M) : 3 ≤ Fintype.card Q := by
  classical
  let q0 : Q := run M.step M.init []
  let q1 : Q := run M.step M.init [()]
  let s : Q := M.step q1 ()
  have h0 : M.out q0 = false := by
    have h := hM [] false (by simp [exUnitLog, exUnitOut])
    simpa [q0] using h
  have h1 : M.out q1 = false := by
    have h := hM [()] false (by simp [exUnitLog, exUnitOut])
    simpa [q1] using h
  have hs : M.out s = true := by
    have h := hM [(), ()] true (by simp [exUnitLog, exUnitOut])
    have hrun : run M.step M.init [(), ()] = M.step q1 () := by
      have := run_append_singleton M.step M.init [()] ()
      simpa [q1] using this
    rw [hrun] at h
    simpa [s] using h
  have hs0 : s ≠ q0 := by
    intro h
    rw [h, h0] at hs
    exact absurd hs (by decide)
  have hs1 : s ≠ q1 := by
    intro h
    rw [h, h1] at hs
    exact absurd hs (by decide)
  have h01 : q0 ≠ q1 := by
    intro h
    apply hs0
    calc s = M.step q1 () := rfl
      _ = M.step q0 () := by rw [← h]
      _ = q1 := rfl
      _ = q0 := h.symm
  have hcard : ({q0, q1, s} : Finset Q).card = 3 := by
    have h1' : q0 ∉ ({q1, s} : Finset Q) := by simp [h01, Ne.symm hs0]
    have h2' : q1 ∉ ({s} : Finset Q) := by simp [Ne.symm hs1]
    rw [Finset.card_insert_of_notMem h1', Finset.card_insert_of_notMem h2',
      Finset.card_singleton]
  have hle := Finset.card_le_univ ({q0, q1, s} : Finset Q)
  rw [hcard] at hle
  exact hle

/-- **验收例（单动作字母）**：读数 `A, A, B` 的单动作字母日志恰好需要 `K = 3` 个状态。 -/
theorem K_exUnitLog : K exUnitLog = 3 := by
  have hle : K exUnitLog ≤ 3 := K_exUnitLog_le
  have hge : 3 ≤ K exUnitLog := by
    obtain ⟨Q, inst, M, hcard, hreal⟩ :=
      (f2_min_states_partition (L := exUnitLog) (k := K exUnitLog)).mpr (le_refl _)
    letI : Fintype Q := inst
    have hcard' : Fintype.card Q = K exUnitLog := hcard
    have h := exUnitLog_no_two_states M hreal
    omega
  omega

/-! ### 不完整日志：朴素“尚未冲突”合并关系不传递 -/

/-- 例 3 的记录词集（不完整）：`[], [false], [true], [false, false]`。 -/
def exDT : Finset (List Bool) := {[], [false], [true], [false, false]}

/-- 例 3 的读数：`false, false, false, true`；其余未记录。 -/
def exValT : List Bool → Bool
  | [] => false
  | [false] => false
  | [true] => false
  | [false, false] => true
  | _ => false

theorem mem_exDT_of_length_le (w : List Bool) (h : w.length ≤ 1) : w ∈ exDT := by
  rcases w with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp [exDT]
  · cases a <;> simp [exDT]
  · simp only [List.length_cons] at h
    omega

theorem length_le_of_mem_exDT {w : List Bool} (h : w ∈ exDT) : w.length ≤ 2 := by
  simp only [exDT, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

/-- 例 3 的日志：不完整前缀闭日志。 -/
def exLogT : Log Bool Bool :=
  logOfFinset exDT exValT (by decide)
    (by
      intro w a h
      have hlen := length_le_of_mem_exDT h
      have h2 : (w ++ [a]).length = w.length + 1 := by simp
      exact mem_exDT_of_length_le w (by omega))

/-- 朴素合并关系：“目前尚未发现冲突”——读数相同，且已记录的单步后继读数相同。 -/
def NaiveCompat {A O : Type*} (L : Log A O) (u v : List A) : Prop :=
  L.out u ≠ none ∧ L.out v ≠ none ∧ L.out u = L.out v ∧
    ∀ a : A, L.out (u ++ [a]) ≠ none → L.out (v ++ [a]) ≠ none →
      L.out (u ++ [a]) = L.out (v ++ [a])

/-- **F2 验收（warning 例）**：在不完整日志 `exLogT` 上，
`[] ~ [true]` 且 `[true] ~ [false]`（尚无冲突），但 `[] ~ [false]` 不成立
（单步后继 `[false]` 读 `false`、`[false,false]` 读 `true`）。
因此不能把所有“未冲突对”直接取商。 -/
theorem f2_naive_merge_not_transitive :
    NaiveCompat exLogT [] [true] ∧ NaiveCompat exLogT [true] [false] ∧
      ¬ NaiveCompat exLogT [] [false] := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp [exLogT, logOfFinset, exDT, exValT]
    · simp [exLogT, logOfFinset, exDT, exValT]
    · simp [exLogT, logOfFinset, exDT, exValT]
    · intro a
      cases a <;> simp [exLogT, logOfFinset, exDT, exValT]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp [exLogT, logOfFinset, exDT, exValT]
    · simp [exLogT, logOfFinset, exDT, exValT]
    · simp [exLogT, logOfFinset, exDT, exValT]
    · intro a
      cases a <;> simp [exLogT, logOfFinset, exDT, exValT]
  · rintro ⟨-, -, -, hstep⟩
    have hne1 : exLogT.out ([] ++ [false]) ≠ none := by
      simp [exLogT, logOfFinset, exDT, exValT]
    have hne2 : exLogT.out ([false] ++ [false]) ≠ none := by
      simp [exLogT, logOfFinset, exDT, exValT]
    have h1 := hstep false hne1 hne2
    simp [exLogT, logOfFinset, exDT, exValT] at h1

end DiscoveryExamples

end MathlibEnv.V4
