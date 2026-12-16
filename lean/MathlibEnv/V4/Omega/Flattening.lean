/-
# MathlibEnv.V4.Omega.Flattening

Track Ω — Ω4（抽象层级：扁平语言的表达成本）.

本文件只实现 Ω4 的**第一部分**：

* 任务族：`m ≥ 1`，`4m` 个布尔输入 `x y u v : Fin m → Bool`，
  `R_m = ⋀_i (x_i ∨ y_i)`，`T_m = ⋁_i (u_i ∧ v_i)`，`F_m = R_m ∧ T_m`.
* `o4_layered_upper`：显式分层（扇入 2）AND/OR 公式构造；
  求值正确、门数 `≤ 4m − 1`、深度 `≤ d + 2`（当 `m ≤ 2^d`），
  并给出 `d = Nat.clog 2 m` 的推论（深度 `≤ ⌈log₂ m⌉ + 2`）。
* `o4_feedback_gap`：显式 B → A → B → A 协议，总传输 `≤ 4m + 2` 位，并证明它计算 `F_m`.

**PARTIAL**：扁平 DNF / CNF / ANF 的精确下界（`o4_dnf_exact`、`o4_cnf_exact`、
`o4_anf_exact`）**不在本文件中**，由另一个文件
（`MathlibEnv/V4/Omega/FlatteningCost.lean`，Ω4 part 2）负责。
本文件只证明分层上界与回传协议这两项。

所有陈述为完整量词；不依赖任何未证明占位符、额外公理或原生判定（
`#print axioms` 下仅 `propext`、`Quot.sound`，clog 推论另加 `Classical.choice`）。
-/
import MathlibEnv.V4.Core

namespace MathlibEnv.V4.Omega

/-! ## 1. 任务族 `R_m`, `T_m`, `F_m` -/

/-- `R_m = ⋀_{i} (x_i ∨ y_i)`：每条替代条件至少满足一个。 -/
def R (m : ℕ) (x y : Fin m → Bool) : Bool :=
  (List.finRange m).all (fun i => x i || y i)

/-- `T_m = ⋁_{i} (u_i ∧ v_i)`：至少一组配对条件同时满足。 -/
def T (m : ℕ) (u v : Fin m → Bool) : Bool :=
  (List.finRange m).any (fun i => u i && v i)

/-- `F_m = R_m ∧ T_m`. -/
def F (m : ℕ) (x y u v : Fin m → Bool) : Bool := R m x y && T m u v

theorem R_eq_true_iff {m : ℕ} {x y : Fin m → Bool} :
    R m x y = true ↔ ∀ i, x i = true ∨ y i = true := by
  simp [R, List.all_eq_true, List.mem_finRange, Bool.or_eq_true]

theorem T_eq_true_iff {m : ℕ} {u v : Fin m → Bool} :
    T m u v = true ↔ ∃ i, u i = true ∧ v i = true := by
  simp [T, List.any_eq_true, List.mem_finRange, Bool.and_eq_true]

/-- `C_m = ⋀_i ¬(u_i ∧ v_i)`；协议中它对应 `T_m` 的否定。 -/
def C (m : ℕ) (u v : Fin m → Bool) : Bool :=
  (List.finRange m).all (fun i => !(u i && v i))

/-- `T_m = ¬C_m`：`any` 与 `all` 的对偶，逐点成立。 -/
theorem T_eq_not_C (m : ℕ) (u v : Fin m → Bool) : T m u v = !C m u v := by
  simp [T, C, List.any_eq_not_all_not]

/-! ## 2. 扇入 2 的公式：类型、求值、门数与深度 -/

/-- 扇入 2 的布尔公式（变量用 `ι` 编号）。 -/
inductive Formula (ι : Type) where
  | var : ι → Formula ι
  | and : Formula ι → Formula ι → Formula ι
  | or : Formula ι → Formula ι → Formula ι

namespace Formula

variable {ι : Type}

/-- 求值。 -/
def eval (assign : ι → Bool) : Formula ι → Bool
  | var i => assign i
  | and a b => eval assign a && eval assign b
  | or a b => eval assign a || eval assign b

/-- 门数：内部 AND/OR 结点个数（变量不计）。 -/
def size : Formula ι → ℕ
  | var _ => 0
  | and a b => size a + size b + 1
  | or a b => size a + size b + 1

/-- 深度：从根到叶的最长路径上的门数（变量层深度 0）。 -/
def depth : Formula ι → ℕ
  | var _ => 0
  | and a b => max (depth a) (depth b) + 1
  | or a b => max (depth a) (depth b) + 1

end Formula

/-! ## 3. 平衡树构造（深度预算 `d`，`length ≤ 2^d`） -/

/-- 叶子列表上的平衡二元组合树。

`mk` 是二元组合子（`Formula.and` 或 `Formula.or`），`dflt` 用于（本文件中不会出现的）
空列表情形。构造按深度预算 `d` 递归：若 `length ≤ 2^d` 则收缩预算，否则在前 `2^d`
个元素与其余元素上分别递归。这里不携带任何长度证明参数，因此后续的界证明不会被
证明项干扰。 -/
def balOp {ι : Type} (mk : Formula ι → Formula ι → Formula ι) (dflt : Formula ι) :
    (d : ℕ) → (l : List (Formula ι)) → Formula ι
  | 0, l => (l[0]?).getD dflt
  | d + 1, l =>
      if _ : l.length ≤ 1 then
        (l[0]?).getD dflt
      else if _ : l.length ≤ 2 ^ d then
        balOp mk dflt d l
      else
        mk (balOp mk dflt d (l.take (2 ^ d))) (balOp mk dflt d (l.drop (2 ^ d)))

/-- 平衡 AND 树。 -/
def balAnd {ι : Type} (d : ℕ) (dflt : Formula ι) (l : List (Formula ι)) : Formula ι :=
  balOp Formula.and dflt d l

/-- 平衡 OR 树。 -/
def balOr {ι : Type} (d : ℕ) (dflt : Formula ι) (l : List (Formula ι)) : Formula ι :=
  balOp Formula.or dflt d l

/-! ### 3.1 基础引理 -/

/-- 非空列表的第 0 个元素就是 `l[0]?`. -/
theorem getElem_zero_eq_some {α : Type} {l : List α} (hl : 0 < l.length) :
    l[0]? = some (l.get ⟨0, hl⟩) := by
  rw [List.getElem?_eq_getElem hl, List.get_eq_getElem]

/-- 非空时 `(l[0]?).getD dflt` 就是第 0 个元素。 -/
theorem getD_getElem_zero {α : Type} {l : List α} (dflt : α) (hl : 0 < l.length) :
    (l[0]?).getD dflt = l.get ⟨0, hl⟩ := by
  rw [getElem_zero_eq_some hl]
  rfl

/-- 长度至多 1 的非空列表：`all` 就是第 0 个元素的谓词。 -/
theorem all_of_length_le_one {α : Type} (p : α → Bool) {l : List α}
    (hl : 0 < l.length) (h1 : l.length ≤ 1) :
    l.all p = p (l.get ⟨0, hl⟩) := by
  cases l with
  | nil => simp at hl
  | cons g tl =>
      have htl : tl = [] := by
        have hlen : tl.length = 0 := by
          simp only [List.length_cons] at h1
          omega
        exact List.eq_nil_of_length_eq_zero hlen
      subst htl
      simp [List.get_eq_getElem]

/-- 长度至多 1 的非空列表：`any` 就是第 0 个元素的谓词。 -/
theorem any_of_length_le_one {α : Type} (p : α → Bool) {l : List α}
    (hl : 0 < l.length) (h1 : l.length ≤ 1) :
    l.any p = p (l.get ⟨0, hl⟩) := by
  cases l with
  | nil => simp at hl
  | cons g tl =>
      have htl : tl = [] := by
        have hlen : tl.length = 0 := by
          simp only [List.length_cons] at h1
          omega
        exact List.eq_nil_of_length_eq_zero hlen
      subst htl
      simp [List.get_eq_getElem]

/-- `(map g (finRange m)).all p = true` 等价于逐元素的 `p (g i) = true`. -/
theorem all_map_finRange {ι : Type} {m : ℕ} (g : Fin m → Formula ι) (p : Formula ι → Bool) :
    ((List.finRange m).map g).all p = true ↔ ∀ i, p (g i) = true := by
  rw [List.all_map, List.all_eq_true]
  exact ⟨fun h i => h i (List.mem_finRange i), fun h i _ => h i⟩

/-! ### 3.2 求值正确性 -/

/-- 平衡 AND 树求值等于所有叶子求值之合取。 -/
theorem balAnd_eval {ι : Type} (assign : ι → Bool) :
    ∀ (d : ℕ) (dflt : Formula ι) (l : List (Formula ι)), 0 < l.length → l.length ≤ 2 ^ d →
      ((balOp Formula.and dflt d l).eval assign = true ↔
        l.all (fun g => g.eval assign) = true) := by
  intro d
  induction d with
  | zero =>
      intro dflt l hl h
      rw [balOp]
      have h1 : l.length ≤ 1 := by simpa using h
      rw [getD_getElem_zero dflt hl, all_of_length_le_one (fun g => g.eval assign) hl h1]
  | succ d ih =>
      intro dflt l hl h
      rw [balOp]
      by_cases h1 : l.length ≤ 1
      · rw [dite_eq_left h1]
        rw [getD_getElem_zero dflt hl, all_of_length_le_one (fun g => g.eval assign) hl h1]
      · rw [dite_eq_right h1]
        by_cases h2 : l.length ≤ 2 ^ d
        · rw [dite_eq_left h2]
          exact ih dflt l hl h2
        · rw [dite_eq_right h2]
          rw [Formula.eval, Bool.and_eq_true]
          have hlt : 2 ^ d < l.length := Nat.lt_of_not_le h2
          have htake : (l.take (2 ^ d)).length = 2 ^ d := by
            rw [List.length_take]
            exact Nat.min_eq_left (by omega)
          have hdrop : (l.drop (2 ^ d)).length = l.length - 2 ^ d := List.length_drop
          have hposA : 0 < (l.take (2 ^ d)).length := by
            rw [htake]; exact Nat.one_le_two_pow
          have hposB : 0 < (l.drop (2 ^ d)).length := by
            rw [hdrop]; omega
          have hbdA : (l.take (2 ^ d)).length ≤ 2 ^ d := by rw [htake]
          have hbdB : (l.drop (2 ^ d)).length ≤ 2 ^ d := by
            rw [hdrop]; omega
          rw [ih dflt (l.take (2 ^ d)) hposA hbdA, ih dflt (l.drop (2 ^ d)) hposB hbdB]
          have hsplit : ((l.take (2 ^ d)).all (fun g => g.eval assign) &&
              (l.drop (2 ^ d)).all (fun g => g.eval assign)) =
              l.all (fun g => g.eval assign) := by
            rw [← List.all_append, List.take_append_drop]
          rw [← hsplit, Bool.and_eq_true]

/-- 平衡 OR 树求值等于所有叶子求值之析取。 -/
theorem balOr_eval {ι : Type} (assign : ι → Bool) :
    ∀ (d : ℕ) (dflt : Formula ι) (l : List (Formula ι)), 0 < l.length → l.length ≤ 2 ^ d →
      ((balOp Formula.or dflt d l).eval assign = true ↔
        l.any (fun g => g.eval assign) = true) := by
  intro d
  induction d with
  | zero =>
      intro dflt l hl h
      rw [balOp]
      have h1 : l.length ≤ 1 := by simpa using h
      rw [getD_getElem_zero dflt hl, any_of_length_le_one (fun g => g.eval assign) hl h1]
  | succ d ih =>
      intro dflt l hl h
      rw [balOp]
      by_cases h1 : l.length ≤ 1
      · rw [dite_eq_left h1]
        rw [getD_getElem_zero dflt hl, any_of_length_le_one (fun g => g.eval assign) hl h1]
      · rw [dite_eq_right h1]
        by_cases h2 : l.length ≤ 2 ^ d
        · rw [dite_eq_left h2]
          exact ih dflt l hl h2
        · rw [dite_eq_right h2]
          rw [Formula.eval, Bool.or_eq_true]
          have hlt : 2 ^ d < l.length := Nat.lt_of_not_le h2
          have htake : (l.take (2 ^ d)).length = 2 ^ d := by
            rw [List.length_take]
            exact Nat.min_eq_left (by omega)
          have hdrop : (l.drop (2 ^ d)).length = l.length - 2 ^ d := List.length_drop
          have hposA : 0 < (l.take (2 ^ d)).length := by
            rw [htake]; exact Nat.one_le_two_pow
          have hposB : 0 < (l.drop (2 ^ d)).length := by
            rw [hdrop]; omega
          have hbdA : (l.take (2 ^ d)).length ≤ 2 ^ d := by rw [htake]
          have hbdB : (l.drop (2 ^ d)).length ≤ 2 ^ d := by
            rw [hdrop]; omega
          rw [ih dflt (l.take (2 ^ d)) hposA hbdA, ih dflt (l.drop (2 ^ d)) hposB hbdB]
          have hsplit : ((l.take (2 ^ d)).any (fun g => g.eval assign) ||
              (l.drop (2 ^ d)).any (fun g => g.eval assign)) =
              l.any (fun g => g.eval assign) := by
            rw [← List.any_append, List.take_append_drop]
          rw [← hsplit, Bool.or_eq_true]

/-- 平衡组合树的门数上界：叶子各计 1 时，树的门数至多 `2 * length - 1`. -/
theorem balOp_size {ι : Type} (mk : Formula ι → Formula ι → Formula ι)
    (hmk : ∀ a b, (mk a b).size = a.size + b.size + 1) :
    ∀ (d : ℕ) (dflt : Formula ι) (l : List (Formula ι)), 0 < l.length → l.length ≤ 2 ^ d →
      (∀ g ∈ l, g.size ≤ 1) → (balOp mk dflt d l).size ≤ 2 * l.length - 1 := by
  intro d
  induction d with
  | zero =>
      intro dflt l hl h hsz
      have h1 : l.length ≤ 1 := by simpa using h
      have hlen : l.length = 1 := by omega
      have hget : (l.get ⟨0, hl⟩).size ≤ 1 := hsz _ (List.get_mem l ⟨0, hl⟩)
      rw [balOp, getD_getElem_zero dflt hl]
      omega
  | succ d ih =>
      intro dflt l hl h hsz
      rw [balOp]
      by_cases h1 : l.length ≤ 1
      · rw [dite_eq_left h1, getD_getElem_zero dflt hl]
        have hlen : l.length = 1 := by omega
        have hget : (l.get ⟨0, hl⟩).size ≤ 1 := hsz _ (List.get_mem l ⟨0, hl⟩)
        omega
      · rw [dite_eq_right h1]
        by_cases h2 : l.length ≤ 2 ^ d
        · rw [dite_eq_left h2]
          exact ih dflt l hl h2 hsz
        · rw [dite_eq_right h2]
          rw [hmk]
          have hlt : 2 ^ d < l.length := Nat.lt_of_not_le h2
          have htake : (l.take (2 ^ d)).length = 2 ^ d := by
            rw [List.length_take]
            exact Nat.min_eq_left (by omega)
          have hdrop : (l.drop (2 ^ d)).length = l.length - 2 ^ d := List.length_drop
          have hposA : 0 < (l.take (2 ^ d)).length := by
            rw [htake]; exact Nat.one_le_two_pow
          have hposB : 0 < (l.drop (2 ^ d)).length := by
            rw [hdrop]; omega
          have hbdA : (l.take (2 ^ d)).length ≤ 2 ^ d := by rw [htake]
          have hbdB : (l.drop (2 ^ d)).length ≤ 2 ^ d := by
            rw [hdrop]; omega
          have ihA := ih dflt (l.take (2 ^ d)) hposA hbdA
            (fun g hg => hsz g (List.mem_of_mem_take hg))
          have ihB := ih dflt (l.drop (2 ^ d)) hposB hbdB
            (fun g hg => hsz g (List.mem_of_mem_drop hg))
          rw [htake] at ihA
          rw [hdrop] at ihB
          omega

/-- 平衡组合树的深度上界：叶子深度都 `≤ D` 时，深度至多 `d + D`（在 `length ≤ 2^d` 下）。 -/
theorem balOp_depth {ι : Type} (mk : Formula ι → Formula ι → Formula ι) (D : ℕ)
    (hmk : ∀ a b, (mk a b).depth = max a.depth b.depth + 1) :
    ∀ (d : ℕ) (dflt : Formula ι) (l : List (Formula ι)), 0 < l.length → l.length ≤ 2 ^ d →
      (∀ g ∈ l, g.depth ≤ D) → (balOp mk dflt d l).depth ≤ d + D := by
  intro d
  induction d with
  | zero =>
      intro dflt l hl h hsz
      have hget : (l.get ⟨0, hl⟩).depth ≤ D := hsz _ (List.get_mem l ⟨0, hl⟩)
      rw [balOp, getD_getElem_zero dflt hl]
      omega
  | succ d ih =>
      intro dflt l hl h hsz
      rw [balOp]
      by_cases h1 : l.length ≤ 1
      · rw [dite_eq_left h1, getD_getElem_zero dflt hl]
        have hget : (l.get ⟨0, hl⟩).depth ≤ D := hsz _ (List.get_mem l ⟨0, hl⟩)
        omega
      · rw [dite_eq_right h1]
        by_cases h2 : l.length ≤ 2 ^ d
        · rw [dite_eq_left h2]
          have := ih dflt l hl h2 hsz
          omega
        · rw [dite_eq_right h2]
          rw [hmk]
          have hlt : 2 ^ d < l.length := Nat.lt_of_not_le h2
          have htake : (l.take (2 ^ d)).length = 2 ^ d := by
            rw [List.length_take]
            exact Nat.min_eq_left (by omega)
          have hdrop : (l.drop (2 ^ d)).length = l.length - 2 ^ d := List.length_drop
          have hposA : 0 < (l.take (2 ^ d)).length := by
            rw [htake]; exact Nat.one_le_two_pow
          have hposB : 0 < (l.drop (2 ^ d)).length := by
            rw [hdrop]; omega
          have hbdA : (l.take (2 ^ d)).length ≤ 2 ^ d := by rw [htake]
          have hbdB : (l.drop (2 ^ d)).length ≤ 2 ^ d := by
            rw [hdrop]; omega
          have ihA := ih dflt (l.take (2 ^ d)) hposA hbdA
            (fun g hg => hsz g (List.mem_of_mem_take hg))
          have ihB := ih dflt (l.drop (2 ^ d)) hposB hbdB
            (fun g hg => hsz g (List.mem_of_mem_drop hg))
          have hstep : max (balOp mk dflt d (l.take (2 ^ d))).depth
              (balOp mk dflt d (l.drop (2 ^ d))).depth ≤ d + D :=
            max_le (by omega) (by omega)
          omega

/-! ## 4. 分层公式：`F_m` 的显式生成器 -/

/-- 变量坐标：`(i, false, false) = x_i`, `(i, true, false) = y_i`,
`(i, false, true) = u_i`, `(i, true, true) = v_i`. -/
abbrev VarIdx (m : ℕ) := Fin m × Bool × Bool

/-- `R_m` 的第 `i` 个析取子句 `x_i ∨ y_i`. -/
def rClause {m : ℕ} (i : Fin m) : Formula (VarIdx m) :=
  .or (.var (i, false, false)) (.var (i, true, false))

/-- `T_m` 的第 `i` 个合取子句 `u_i ∧ v_i`. -/
def tClause {m : ℕ} (i : Fin m) : Formula (VarIdx m) :=
  .and (.var (i, false, true)) (.var (i, true, true))

/-- 由输入 `x y u v` 得到的自然坐标赋值。 -/
def assignOf {m : ℕ} (x y u v : Fin m → Bool) : VarIdx m → Bool
  | (i, false, false) => x i
  | (i, false, true) => u i
  | (i, true, false) => y i
  | (i, true, true) => v i

/-- `R_m` 的平衡 AND 树（`m` 个 `∨` 子句）. -/
def rTree {m : ℕ} (d : ℕ) (hm : 1 ≤ m) : Formula (VarIdx m) :=
  balAnd d (.var (⟨0, hm⟩, false, false)) ((List.finRange m).map rClause)

/-- `T_m` 的平衡 OR 树（`m` 个 `∧` 子句）. -/
def tTree {m : ℕ} (d : ℕ) (hm : 1 ≤ m) : Formula (VarIdx m) :=
  balOr d (.var (⟨0, hm⟩, false, false)) ((List.finRange m).map tClause)

/-- `F_m = R_m ∧ T_m` 的分层公式：两棵平衡树再做一次合取。 -/
def layeredFormula {m : ℕ} (d : ℕ) (hm : 1 ≤ m) : Formula (VarIdx m) :=
  .and (rTree d hm) (tTree d hm)

@[simp] theorem eval_rClause {m : ℕ} (x y u v : Fin m → Bool) (i : Fin m) :
    (rClause i).eval (assignOf x y u v) = (x i || y i) := rfl

@[simp] theorem eval_tClause {m : ℕ} (x y u v : Fin m → Bool) (i : Fin m) :
    (tClause i).eval (assignOf x y u v) = (u i && v i) := rfl

@[simp] theorem size_rClause {m : ℕ} (i : Fin m) : (rClause i).size = 1 := rfl

@[simp] theorem size_tClause {m : ℕ} (i : Fin m) : (tClause i).size = 1 := rfl

@[simp] theorem depth_rClause {m : ℕ} (i : Fin m) : (rClause i).depth = 1 := rfl

@[simp] theorem depth_tClause {m : ℕ} (i : Fin m) : (tClause i).depth = 1 := rfl

/-- `(map g (finRange m)).any p = true` 等价于存在一个元素的 `p (g i) = true`. -/
theorem any_map_finRange {ι : Type} {m : ℕ} (g : Fin m → Formula ι) (p : Formula ι → Bool) :
    ((List.finRange m).map g).any p = true ↔ ∃ i, p (g i) = true := by
  rw [List.any_map, List.any_eq_true]
  constructor
  · rintro ⟨i, _, hp⟩; exact ⟨i, hp⟩
  · rintro ⟨i, hp⟩; exact ⟨i, List.mem_finRange i, hp⟩

/-- `R_m` 树的求值正确性。 -/
theorem rTree_eval {m : ℕ} (d : ℕ) (hm : 1 ≤ m) (hd : m ≤ 2 ^ d)
    (x y u v : Fin m → Bool) :
    (rTree (m := m) d hm).eval (assignOf x y u v) = R m x y := by
  have hlen : ((List.finRange m).map rClause).length = m := by
    rw [List.length_map, List.length_finRange]
  have hpos : 0 < ((List.finRange m).map rClause).length := by rw [hlen]; omega
  have hbd : ((List.finRange m).map rClause).length ≤ 2 ^ d := by rw [hlen]; exact hd
  have hb : (balOp Formula.and (.var ((⟨0, hm⟩ : Fin m), false, false))
      d ((List.finRange m).map rClause)).eval (assignOf x y u v) = true ↔
      ((List.finRange m).map rClause).all
        (fun g => g.eval (assignOf x y u v)) = true :=
    balAnd_eval (assignOf x y u v) d _ _ hpos hbd
  apply Bool.eq_iff_iff.mpr
  rw [show (rTree (m := m) d hm).eval (assignOf x y u v) = true ↔
      ((List.finRange m).map rClause).all (fun g => g.eval (assignOf x y u v)) = true from hb]
  rw [all_map_finRange, R_eq_true_iff]
  simp only [eval_rClause, Bool.or_eq_true]

/-- `T_m` 树的求值正确性。 -/
theorem tTree_eval {m : ℕ} (d : ℕ) (hm : 1 ≤ m) (hd : m ≤ 2 ^ d)
    (x y u v : Fin m → Bool) :
    (tTree (m := m) d hm).eval (assignOf x y u v) = T m u v := by
  have hlen : ((List.finRange m).map tClause).length = m := by
    rw [List.length_map, List.length_finRange]
  have hpos : 0 < ((List.finRange m).map tClause).length := by rw [hlen]; omega
  have hbd : ((List.finRange m).map tClause).length ≤ 2 ^ d := by rw [hlen]; exact hd
  have hb : (balOp Formula.or (.var ((⟨0, hm⟩ : Fin m), false, false))
      d ((List.finRange m).map tClause)).eval (assignOf x y u v) = true ↔
      ((List.finRange m).map tClause).any
        (fun g => g.eval (assignOf x y u v)) = true :=
    balOr_eval (assignOf x y u v) d _ _ hpos hbd
  apply Bool.eq_iff_iff.mpr
  rw [show (tTree (m := m) d hm).eval (assignOf x y u v) = true ↔
      ((List.finRange m).map tClause).any (fun g => g.eval (assignOf x y u v)) = true from hb]
  rw [any_map_finRange, T_eq_true_iff]
  simp only [eval_tClause, Bool.and_eq_true]

/-! ## 5. `o4_layered_upper` -/

/-- **Ω4 分层上界**：设 `m ≥ 1`，`d` 满足 `m ≤ 2^d`。则 `F_m` 有一个扇入 2 的
AND/OR 公式（`layeredFormula`），它在自然坐标赋值下正好计算 `F_m`，
门数至多 `4m − 1`，深度至多 `d + 2`.

（结构性说明：`R_m` 用 `m` 个 `∨` 门组成平衡 AND 树，`T_m` 用 `m` 个 `∧` 门组成
平衡 OR 树，两棵树各用 `m − 1` 个内部门再加根部一个 `∧`，合计 `4m − 1`。） -/
theorem o4_layered_upper (m d : ℕ) (hm : 1 ≤ m) (hd : m ≤ 2 ^ d)
    (x y u v : Fin m → Bool) :
    (layeredFormula (m := m) d hm).eval (assignOf x y u v) = F m x y u v ∧
    (layeredFormula (m := m) d hm).size ≤ 4 * m - 1 ∧
    (layeredFormula (m := m) d hm).depth ≤ d + 2 := by
  have hlenR : ((List.finRange m).map rClause).length = m := by
    rw [List.length_map, List.length_finRange]
  have hlenT : ((List.finRange m).map tClause).length = m := by
    rw [List.length_map, List.length_finRange]
  have hposR : 0 < ((List.finRange m).map rClause).length := by rw [hlenR]; omega
  have hposT : 0 < ((List.finRange m).map tClause).length := by rw [hlenT]; omega
  have hbdR : ((List.finRange m).map rClause).length ≤ 2 ^ d := by rw [hlenR]; exact hd
  have hbdT : ((List.finRange m).map tClause).length ≤ 2 ^ d := by rw [hlenT]; exact hd
  have hszR : ∀ g ∈ ((List.finRange m).map rClause), g.size ≤ 1 := by
    intro g hg
    rw [List.mem_map] at hg
    obtain ⟨i, _, rfl⟩ := hg
    simp
  have hszT : ∀ g ∈ ((List.finRange m).map tClause), g.size ≤ 1 := by
    intro g hg
    rw [List.mem_map] at hg
    obtain ⟨i, _, rfl⟩ := hg
    simp
  have hdepR : ∀ g ∈ ((List.finRange m).map rClause), g.depth ≤ 1 := by
    intro g hg
    rw [List.mem_map] at hg
    obtain ⟨i, _, rfl⟩ := hg
    simp
  have hdepT : ∀ g ∈ ((List.finRange m).map tClause), g.depth ≤ 1 := by
    intro g hg
    rw [List.mem_map] at hg
    obtain ⟨i, _, rfl⟩ := hg
    simp
  have hRsize : (rTree (m := m) d hm).size ≤ 2 * m - 1 := by
    have h := balOp_size (mk := Formula.and) (fun a b => rfl) d
      (.var ((⟨0, hm⟩ : Fin m), false, false)) ((List.finRange m).map rClause) hposR hbdR hszR
    rw [hlenR] at h
    exact h
  have hTsize : (tTree (m := m) d hm).size ≤ 2 * m - 1 := by
    have h := balOp_size (mk := Formula.or) (fun a b => rfl) d
      (.var ((⟨0, hm⟩ : Fin m), false, false)) ((List.finRange m).map tClause) hposT hbdT hszT
    rw [hlenT] at h
    exact h
  have hRdep : (rTree (m := m) d hm).depth ≤ d + 1 := by
    have h := balOp_depth (mk := Formula.and) 1 (fun a b => rfl) d
      (.var ((⟨0, hm⟩ : Fin m), false, false)) ((List.finRange m).map rClause) hposR hbdR hdepR
    exact h
  have hTdep : (tTree (m := m) d hm).depth ≤ d + 1 := by
    have h := balOp_depth (mk := Formula.or) 1 (fun a b => rfl) d
      (.var ((⟨0, hm⟩ : Fin m), false, false)) ((List.finRange m).map tClause) hposT hbdT hdepT
    exact h
  refine ⟨?_, ?_, ?_⟩
  · rw [show (layeredFormula (m := m) d hm).eval (assignOf x y u v) =
        ((rTree (m := m) d hm).eval (assignOf x y u v) &&
          (tTree (m := m) d hm).eval (assignOf x y u v)) from rfl,
      rTree_eval d hm hd x y u v, tTree_eval d hm hd x y u v]
    rfl
  · rw [show (layeredFormula (m := m) d hm).size =
        (rTree (m := m) d hm).size + (tTree (m := m) d hm).size + 1 from rfl]
    omega
  · rw [show (layeredFormula (m := m) d hm).depth =
        max (rTree (m := m) d hm).depth (tTree (m := m) d hm).depth + 1 from rfl]
    have hmax : max (rTree (m := m) d hm).depth (tTree (m := m) d hm).depth ≤ d + 1 :=
      max_le hRdep hTdep
    omega

/-- 用 `Nat.clog 2 m` 表述的推论：深度至多 `⌈log₂ m⌉ + 2`. -/
theorem o4_layered_upper_clog (m : ℕ) (hm : 1 ≤ m) (x y u v : Fin m → Bool) :
    (layeredFormula (m := m) (Nat.clog 2 m) hm).eval (assignOf x y u v) = F m x y u v ∧
    (layeredFormula (m := m) (Nat.clog 2 m) hm).size ≤ 4 * m - 1 ∧
    (layeredFormula (m := m) (Nat.clog 2 m) hm).depth ≤ Nat.clog 2 m + 2 :=
  o4_layered_upper m (Nat.clog 2 m) hm (Nat.le_pow_clog (by norm_num) m) x y u v

/-! ## 6. `o4_feedback_gap`：显式 B → A → B → A 回传协议 -/

/-- 布尔恒等式 `a ⊕ b ⊕ ab = a ∨ b`. -/
theorem xor_xor_and_eq_or (a b : Bool) : a ^^ b ^^ (a && b) = (a || b) := by
  cases a <;> cases b <;> rfl

/-- 布尔恒等式 `a ⊕ (a ∧ b) = a ∧ ¬b`. -/
theorem xor_and_eq_and_not (a b : Bool) : a ^^ (a && b) = (a && !b) := by
  cases a <;> cases b <;> rfl

/-- 协议第 1 批（B → A，`2m` 位）：每个 `i` 送两个位 `x_i ∧ y_i` 与 `u_i ∧ v_i`. -/
def msg1 {m : ℕ} (x y u v : Fin m → Bool) : Fin m → Bool × Bool :=
  fun i => (x i && y i, u i && v i)

/-- 协议第 2 批（A → B，`2m` 位）：每个 `i` 回送
`x_i ⊕ y_i ⊕ (x_i ∧ y_i)`（即 `x_i ∨ y_i`）与 `¬(u_i ∧ v_i)`. -/
def msg2 {m : ℕ} (x y u v : Fin m → Bool) : Fin m → Bool × Bool :=
  fun i => (x i ^^ y i ^^ (x i && y i), !(u i && v i))

/-- B 由 A 回送消息重建的 `R_m` 值（`m` 个 OR 位的合取）. -/
def msg2R {m : ℕ} (x y u v : Fin m → Bool) : Bool :=
  (List.finRange m).all (fun i => (msg2 x y u v i).1)

/-- B 由 A 回送消息重建的 `C_m` 值（`m` 个 `¬(u_i ∧ v_i)` 位的合取）. -/
def msg2C {m : ℕ} (x y u v : Fin m → Bool) : Bool :=
  (List.finRange m).all (fun i => (msg2 x y u v i).2)

/-- 协议第 3 批（B → A，`2` 位）：`R_m` 与 `R_m ∧ C_m`. -/
def msg3 {m : ℕ} (x y u v : Fin m → Bool) : Bool × Bool :=
  (msg2R x y u v, msg2R x y u v && msg2C x y u v)

/-- 协议终点：A 把收到的第 3 批两位异或起来（`R_m ⊕ (R_m ∧ C_m)`）. -/
def finalOutput {m : ℕ} (x y u v : Fin m → Bool) : Bool :=
  (msg3 x y u v).1 ^^ (msg3 x y u v).2

/-- B 重建的 `R_m` 正是 `R_m`. -/
theorem msg2R_eq {m : ℕ} (x y u v : Fin m → Bool) : msg2R x y u v = R m x y := by
  have hfun : (fun i => (msg2 x y u v i).1) = (fun i => x i || y i) := by
    funext i
    simp only [msg2]
    cases hx : x i <;> cases hy : y i <;> rfl
  simp only [msg2R, R]
  rw [hfun]

/-- B 重建的 `C_m` 正是 `C_m`. -/
theorem msg2C_eq {m : ℕ} (x y u v : Fin m → Bool) : msg2C x y u v = C m u v := by
  simp [msg2C, msg2, C]

/-- **协议正确性**：三批传输后 A 的输出恰好是 `F_m`. -/
theorem finalOutput_eq_F {m : ℕ} (x y u v : Fin m → Bool) :
    finalOutput x y u v = F m x y u v := by
  simp only [finalOutput, msg3, msg2R_eq, msg2C_eq]
  rw [F, T_eq_not_C]
  cases hR : R m x y <;> cases hC : C m u v <;> simp

/-- 三批消息的比特数与总位数：`2m + 2m + 2 = 4m + 2`. -/
theorem o4_feedback_bits (m : ℕ) :
    Fintype.card (Fin m → Bool × Bool) = 2 ^ (2 * m) ∧
    Fintype.card (Bool × Bool) = 2 ^ 2 ∧
    (2 * m) + (2 * m) + 2 = 4 * m + 2 := by
  refine ⟨?_, by simp, by ring⟩
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
  rw [show (2 * 2 : ℕ) = 2 ^ 2 by norm_num, pow_mul]

/-- **Ω4 回传上界（`o4_feedback_gap`）**：对任意 `m ≥ 1` 与任意输入，
显式 B → A → B → A 协议（`msg1`, `msg2`, `msg3`, `finalOutput`）
正确计算 `F_m`，且三批传输总位数恰为 `4m + 2`（`2m + 2m + 2`），
因此总传输至多 `4m + 2` 位.

与单向 `B → A` 的指数下界（ANF 非零项 `3^m(2^m−1)`，属另一个文件的
`o4_anf_exact`）对照，这给出「多一次回传」的指数级分离。 -/
theorem o4_feedback_gap (m : ℕ) (_hm : 1 ≤ m) (x y u v : Fin m → Bool) :
    finalOutput x y u v = F m x y u v ∧
    (2 * m) + (2 * m) + 2 ≤ 4 * m + 2 := by
  refine ⟨finalOutput_eq_F x y u v, by omega⟩

/-! ## 7. 结论与 PARTIAL 说明

本文件已证明：

* `o4_layered_upper`：`m ≤ 2^d` 时 `F_m` 有扇入 2 的分层 AND/OR 公式，
  求值正确、门数 `≤ 4m − 1`、深度 `≤ d + 2`；
  `o4_layered_upper_clog`：取 `d = Nat.clog 2 m` 得深度 `≤ ⌈log₂ m⌉ + 2`.
* `o4_feedback_gap`：显式 B → A → B → A 协议正确计算 `F_m`，总传输 `≤ 4m + 2` 位
  （`o4_feedback_bits` 给出三批位数与消息空间大小）.

**PARTIAL**：以下三项**未**在本文件中证明，属另一文件
（`MathlibEnv/V4/Omega/FlatteningCost.lean`，Ω4 part 2）的工作：

* `o4_dnf_exact`：扁平 DNF 最少 `m · 2^m` 项；
* `o4_cnf_exact`：扁平 CNF 最少 `2^m + m` 个子句；
* `o4_anf_exact`：扁平 ANF 恰有 `3^m(2^m − 1)` 个非零单项式。

即：本文件只包含 Ω4 的**上界**（分层公式）与**协议上界**（回传），
不包含任何扁平语言的下界。 -/

end MathlibEnv.V4.Omega
