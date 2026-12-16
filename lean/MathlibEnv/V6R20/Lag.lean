/-
# MathlibEnv.V6R20.Lag

R20（题书 20 号：预测逼近与结构刚性）§R5–R6 的滞后过程组，命名空间 `MathlibEnv.V6R20.Lag`。

内容对应题书条目：

* §R6 第一类 `synchronizes_by_card_pred`：确定二元机的"长 `j` 词合并"关系链
  `P₀ ⊆ P₁ ⊆ …`、一次不再严格变化即永远不变、（`r = |Q|`）`P_{r-1}` 与 `P_m` 同时为全关系；
  推论：`r ≤ m` 的"最近 `m` 位窗口商"学生，其状态与窗口最老一位无关。
* §R5 `lag_separator`：相邻窗口不可当独立样本；任意两窗口在某个位置不同，接上共同后缀后
  下一步真实概率相差 `2η`，故全历史误差 `< η` 的在线学生至少需要 `2^m` 个状态；并给出"存窗口"
  达到 `2^m` 的实现。
* §R6 第二类 `odd_run_signed_moment`：两态奇偶机的有符号矩，先给**有限窗口精确恒等式 + 显式余项界**，
  再由几何级数得到 `(-1)^{m-1}(2c-1)2^{-m}/(1+c)` 与题书基线 `c=3/4` 的 `-1/14, 1/28, -1/56, 1/112`。

依赖：`Mathlib`，以及共享库 `MathlibEnv.EntropyAlgebra`（只复用其二元熵 `MathlibEnv.Entropy.binaryEntropy`；
其余概念均在本文件内独立实现）。不使用占位证明，不引入自定义公理。
-/
import Mathlib
import MathlibEnv.EntropyAlgebra

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R20.Lag

set_option maxHeartbeats 4000000

/-! ## 0. 二元机与词 -/

/-- 二元确定性机：状态类型 `Q`，每态对输入 `false`(0) / `true`(1) 各有一个确定后继。 -/
structure Machine (Q : Type) where
  /-- 读入一位后的后继。 -/
  step : Q → Bool → Q

namespace Machine

variable {Q : Type}

/-- 从 `q` 出发依次读入词 `w` 后的状态（先读词头）。 -/
def run (M : Machine Q) (q : Q) (w : List Bool) : Q := w.foldl M.step q

@[simp] theorem run_nil (M : Machine Q) (q : Q) : M.run q [] = q := rfl

theorem run_cons (M : Machine Q) (q : Q) (a : Bool) (w : List Bool) :
    M.run q (a :: w) = M.run (M.step q a) w := by
  simp [run, List.foldl_cons]

theorem run_append (M : Machine Q) (q : Q) (w u : List Bool) :
    M.run q (w ++ u) = M.run (M.run q w) u := by
  simp [run, List.foldl_append]

/-- 词 `w` 把所有状态合并（读入 `w` 后与出发态无关）。 -/
def Resets (M : Machine Q) (w : List Bool) : Prop :=
  ∀ q q', M.run q w = M.run q' w

/-- `SyncPair M j q q'`：任意长 `j` 的词都把 `q, q'` 送到同一状态。 -/
def SyncPair (M : Machine Q) (j : ℕ) (q q' : Q) : Prop :=
  ∀ w : List Bool, w.length = j → M.run q w = M.run q' w

theorem syncPair_zero (M : Machine Q) (q q' : Q) : M.SyncPair 0 q q' ↔ q = q' := by
  constructor
  · intro h
    simpa using h [] rfl
  · rintro rfl
    intro w hw
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero hw
    subst hw0
    rfl

theorem syncPair_succ (M : Machine Q) (j : ℕ) (q q' : Q) :
    M.SyncPair (j + 1) q q' ↔ ∀ a : Bool, M.SyncPair j (M.step q a) (M.step q' a) := by
  constructor
  · intro h a w hw
    have h2 := h (a :: w) (by simp [hw])
    simpa [run_cons] using h2
  · intro h w hw
    cases w with
    | nil => simp at hw
    | cons a w =>
        have hw' : w.length = j := by simpa using hw
        simpa [run_cons] using h a w hw'

/-- `P_j` 随 `j` 单调变粗：读入更长的词仍然合并。 -/
theorem syncPair_mono (M : Machine Q) {j k : ℕ} (hjk : j ≤ k) {q q' : Q}
    (h : M.SyncPair j q q') : M.SyncPair k q q' := by
  intro w hw
  have htake : (List.take j w).length = j := by
    rw [List.length_take, hw, min_eq_left hjk]
  calc M.run q w = M.run q (List.take j w ++ List.drop j w) := by
        rw [List.take_append_drop]
    _ = M.run (M.run q (List.take j w)) (List.drop j w) := M.run_append q _ _
    _ = M.run (M.run q' (List.take j w)) (List.drop j w) := by rw [h _ htake]
    _ = M.run q' (List.take j w ++ List.drop j w) := (M.run_append q' _ _).symm
    _ = M.run q' w := by rw [List.take_append_drop]

/-- 一次不变即永远不变（"不动即永不动"）。 -/
theorem syncPair_stable (M : Machine Q) {j : ℕ}
    (h : ∀ q q', M.SyncPair j q q' ↔ M.SyncPair (j + 1) q q') :
    ∀ k q q', M.SyncPair (j + k) q q' ↔ M.SyncPair j q q' := by
  intro k
  induction k with
  | zero => intro q q'; simp
  | succ k ih =>
      intro q q'
      have e1 : M.SyncPair (j + (k + 1)) q q' ↔
          ∀ a : Bool, M.SyncPair (j + k) (M.step q a) (M.step q' a) := by
        rw [show j + (k + 1) = (j + k) + 1 from by omega, M.syncPair_succ]
      rw [e1]
      constructor
      · intro hh
        apply (h q q').mpr
        rw [M.syncPair_succ]
        intro a
        exact (ih (M.step q a) (M.step q' a)).1 (hh a)
      · intro hh a
        exact (ih (M.step q a) (M.step q' a)).2
          (((M.syncPair_succ j q q').mp ((h q q').mp hh)) a)

end Machine

namespace Machine

/-! ## 1. R6 第一类：按基数同步（`synchronizes_by_card_pred`）

要点（题书 §R6 第一类）：
`P_j = {(q,q') : 任意长 j 的词都合并 q,q'}`。`P_0` 是相等；`P_j ⊆ P_{j+1}`
（在长 `j` 词后追加一位）；若某一步不再严格变粗则此后永远不变（因为
`P_{j+1} = Φ(P_j)`，`Φ` 由两个单字母后继决定）。于是"严格变粗"只可能发生在开头
连续若干步；类数从 `r` 减到 `1` 至多 `r-1` 次，故 `P_m` 全关系 ⇒ `P_{r-1}` 全关系。
-/

section Sync

variable {Q : Type} [Fintype Q] [Nonempty Q]

/-- 长 `j` 词合并关系对应的等价关系（自反、对称、传递均为逐词展开）。 -/
def syncSetoid (M : Machine Q) (j : ℕ) : Setoid Q where
  r := M.SyncPair j
  iseqv :=
    { refl := fun _ _ _ => rfl
      symm := fun h _ hw => (h _ hw).symm
      trans := fun h1 h2 _ hw => (h1 _ hw).trans (h2 _ hw) }

/-- 合并类数 `|Q / P_j|`。 -/
noncomputable def syncClasses (M : Machine Q) (j : ℕ) : ℕ :=
  Nat.card (Quotient (M.syncSetoid j))

theorem syncClasses_zero (M : Machine Q) : M.syncClasses 0 = Fintype.card Q := by
  classical
  have hinj : Function.Injective (Quotient.mk (M.syncSetoid 0) : Q → Quotient (M.syncSetoid 0)) := by
    intro a b h
    exact (M.syncPair_zero a b).1 (Quotient.exact h)
  have h1 : Nat.card (Quotient (M.syncSetoid 0)) ≤ Nat.card Q :=
    Nat.card_le_card_of_surjective (Quotient.mk (M.syncSetoid 0))
      (fun y => ⟨Quotient.out y, Quotient.out_eq y⟩)
  have h2 : Nat.card Q ≤ Nat.card (Quotient (M.syncSetoid 0)) :=
    Nat.card_le_card_of_injective _ hinj
  have hcard : Nat.card (Quotient (M.syncSetoid 0)) = Nat.card Q := le_antisymm h1 h2
  calc M.syncClasses 0 = Nat.card (Quotient (M.syncSetoid 0)) := rfl
    _ = Nat.card Q := hcard
    _ = Fintype.card Q := Nat.card_eq_fintype_card

/-- 类数随 `j` 单调不增（商映射 `Q/P_j → Q/P_{j+1}` 满射）。 -/
theorem syncClasses_mono (M : Machine Q) (j : ℕ) :
    M.syncClasses (j + 1) ≤ M.syncClasses j := by
  classical
  let f : Quotient (M.syncSetoid j) → Quotient (M.syncSetoid (j + 1)) :=
    Quotient.map id (fun a b hab => M.syncPair_mono (Nat.le_succ j) hab)
  have hsurj : Function.Surjective f := by
    intro y
    induction y using Quotient.inductionOn with
    | h a => exact ⟨Quotient.mk (M.syncSetoid j) a, rfl⟩
  exact Nat.card_le_card_of_surjective f hsurj

/-- 关系严格变粗时类数严格减少。 -/
theorem syncClasses_lt (M : Machine Q) (j : ℕ)
    (h : ∃ q q', M.SyncPair (j + 1) q q' ∧ ¬ M.SyncPair j q q') :
    M.syncClasses (j + 1) < M.syncClasses j := by
  classical
  let f : Quotient (M.syncSetoid j) → Quotient (M.syncSetoid (j + 1)) :=
    Quotient.map id (fun a b hab => M.syncPair_mono (Nat.le_succ j) hab)
  have hsurj : Function.Surjective f := by
    intro y
    induction y using Quotient.inductionOn with
    | h a => exact ⟨Quotient.mk (M.syncSetoid j) a, rfl⟩
  have hninj : ¬ Function.Injective f := by
    obtain ⟨q, q', hsucc, hnot⟩ := h
    intro hinj
    have hq : Quotient.mk (M.syncSetoid j) q = Quotient.mk (M.syncSetoid j) q' := by
      apply hinj
      show f (Quotient.mk (M.syncSetoid j) q) = f (Quotient.mk (M.syncSetoid j) q')
      rw [show f (Quotient.mk (M.syncSetoid j) q) =
          Quotient.mk (M.syncSetoid (j + 1)) q from rfl,
        show f (Quotient.mk (M.syncSetoid j) q') =
          Quotient.mk (M.syncSetoid (j + 1)) q' from rfl]
      exact Quotient.sound hsucc
    exact hnot (Quotient.exact hq)
  have hlt : Nat.card (Quotient (M.syncSetoid (j + 1))) <
      Nat.card (Quotient (M.syncSetoid j)) := by
    rw [Nat.card_eq_fintype_card (α := Quotient (M.syncSetoid (j + 1))),
      Nat.card_eq_fintype_card (α := Quotient (M.syncSetoid j))]
    exact Fintype.card_lt_of_surjective_not_injective f hsurj hninj
  exact hlt

/-- 类数为 `1` 等价于合并关系为全关系。 -/
theorem syncClasses_eq_one_iff (M : Machine Q) (j : ℕ) :
    M.syncClasses j = 1 ↔ ∀ q q', M.SyncPair j q q' := by
  constructor
  · intro h q q'
    obtain ⟨x, hx⟩ := Nat.card_eq_one_iff_exists.mp h
    have e1 : Quotient.mk (M.syncSetoid j) q = x := hx _
    have e2 : Quotient.mk (M.syncSetoid j) q' = x := hx _
    exact Quotient.exact (e1.trans e2.symm)
  · intro h
    haveI : Subsingleton (Quotient (M.syncSetoid j)) :=
      ⟨fun a b => by
        induction a using Quotient.inductionOn with
        | h a =>
          induction b using Quotient.inductionOn with
          | h b => exact Quotient.sound (h a b)⟩
    exact Nat.card_eq_one_iff_exists.mpr
      ⟨Quotient.mk (M.syncSetoid j) (Classical.choice ‹Nonempty Q›),
        fun y => Subsingleton.elim y _⟩

/-- 主计数引理：若 `P_m` 是全关系，则对每个 `j ≤ m`，`P_j` 已全，
或 `P_j` 非全且类数 `≤ |Q| - j`。 -/
theorem syncClasses_bound (M : Machine Q) (m : ℕ) (hreset : ∀ q q', M.SyncPair m q q') :
    ∀ j : ℕ, j ≤ m →
      (∀ q q', M.SyncPair j q q') ∨
        (¬ (∀ q q', M.SyncPair j q q') ∧ M.syncClasses j ≤ Fintype.card Q - j) := by
  intro j hj
  induction j with
  | zero =>
      by_cases h : ∀ q q' : Q, M.SyncPair 0 q q'
      · exact Or.inl h
      · refine Or.inr ⟨h, ?_⟩
        rw [M.syncClasses_zero]
        exact le_of_eq (Nat.sub_zero _).symm
  | succ j ih =>
      have hj' : j ≤ m := by omega
      rcases ih hj' with huniv | ⟨hnuniv, hbound⟩
      · refine Or.inl ?_
        intro q q'
        exact M.syncPair_mono (Nat.le_succ j) (huniv q q')
      · by_cases hstep : ∀ q q', M.SyncPair j q q' ↔ M.SyncPair (j + 1) q q'
        · exfalso
          have hnu := hnuniv
          push Not at hnu
          obtain ⟨q, q', hq⟩ := hnu
          have hstable := M.syncPair_stable hstep (m - j) q q'
          have hm : M.SyncPair (j + (m - j)) q q' := by
            simpa [show j + (m - j) = m by omega] using hreset q q'
          exact hq (hstable.1 hm)
        · have hex : ∃ q q', M.SyncPair (j + 1) q q' ∧ ¬ M.SyncPair j q q' := by
            by_contra hc
            apply hstep
            intro q q'
            constructor
            · intro h1
              exact M.syncPair_mono (Nat.le_succ j) h1
            · intro h2
              by_contra h1
              exact hc ⟨q, q', h2, h1⟩
          have hlt := M.syncClasses_lt j hex
          by_cases huniv' : ∀ q q', M.SyncPair (j + 1) q q'
          · exact Or.inl huniv'
          · refine Or.inr ⟨huniv', ?_⟩
            haveI : Nonempty (Quotient (M.syncSetoid j)) :=
              ⟨Quotient.mk (M.syncSetoid j) (Classical.choice ‹Nonempty Q›)⟩
            have hpos : 0 < M.syncClasses j := by
              haveI : Finite (Quotient (M.syncSetoid j)) := Quotient.finite _
              exact Nat.card_pos
            have hne1 : M.syncClasses j ≠ 1 := by
              intro h1
              exact hnuniv ((M.syncClasses_eq_one_iff j).1 h1)
            have h2 : 2 ≤ M.syncClasses j := by omega
            have hrj : 2 ≤ Fintype.card Q - j := le_trans h2 hbound
            omega

/-- **R6 第一类主定理** `synchronizes_by_card_pred`：若一个 `r` 态机读任意长 `m` 的词都
复位（与出发态无关），且 `r ≤ m+1`，则读任意长 `r-1` 的词也复位。

（题书 §R6 第一类的"同步按基数收缩"；证明只用 `P_j` 链的单调性、稳定化与类数计数。） -/
theorem synchronizes_by_card_pred (M : Machine Q) (m : ℕ)
    (hreset : ∀ w : List Bool, w.length = m → M.Resets w)
    (hcard : Fintype.card Q ≤ m + 1) :
    ∀ w : List Bool, w.length = Fintype.card Q - 1 → M.Resets w := by
  intro w hw q q'
  have hresetPair : ∀ q q', M.SyncPair m q q' :=
    fun q q' w' hw' => hreset w' hw' q q'
  have hr1 : Fintype.card Q - 1 ≤ m := by omega
  rcases M.syncClasses_bound m hresetPair (Fintype.card Q - 1) hr1 with huniv | ⟨_, hbound⟩
  · exact huniv q q' w hw
  · have hpos : 0 < Fintype.card Q := Fintype.card_pos
    have hk : (Fintype.card Q - 1) + 1 = Fintype.card Q := by omega
    have hsub : Fintype.card Q - (Fintype.card Q - 1) = 1 := by
      have hcc : Fintype.card Q = (Fintype.card Q - 1) + 1 := hk.symm
      nth_rewrite 1 [hcc]
      omega
    rw [hsub] at hbound
    haveI : Nonempty (Quotient (M.syncSetoid (Fintype.card Q - 1))) :=
      ⟨Quotient.mk (M.syncSetoid (Fintype.card Q - 1)) (Classical.choice ‹Nonempty Q›)⟩
    have hposc : 0 < M.syncClasses (Fintype.card Q - 1) := by
      haveI : Finite (Quotient (M.syncSetoid (Fintype.card Q - 1))) := Quotient.finite _
      exact Nat.card_pos
    have hone : M.syncClasses (Fintype.card Q - 1) = 1 := by omega
    exact (M.syncClasses_eq_one_iff (Fintype.card Q - 1)).1 hone q q' w hw

end Sync

end Machine

/-! ### 1'. 主定理在 `Lag` 根命名空间下的别名（便于按候选名查找） -/

/-- `synchronizes_by_card_pred` 的根命名空间别名（完整类型与 `Machine` 版一致）。 -/
theorem synchronizes_by_card_pred :
    ∀ {Q : Type} [Fintype Q] [Nonempty Q] (M : Machine Q) (m : ℕ),
      (∀ w : List Bool, w.length = m → M.Resets w) → Fintype.card Q ≤ m + 1 →
        ∀ w : List Bool, w.length = Fintype.card Q - 1 → M.Resets w :=
  Machine.synchronizes_by_card_pred

/-! ## 2. R5：外部预测任意接近，精确结构仍可指数分离（`lag_separator`）

R5 过程：二元序列，前 `m` 位独立公平，此后每步以 `c = 1/2 + η` 复制 `m` 步前的位，否则翻转。
因此给定长度 `≥ m` 的历史，下一步为 `1` 的条件概率只依赖"最近 `m` 位窗口是否以 `1` 开头"：
`P(x_{t+1}=1 | h) = 1/2 + η(2·h_{|h|-m} - 1)`。相邻窗口并不独立（移出位与其余位独立，
但经过同一对称信道送回的位与上一窗口相关），本文件只对**单条历史**取条件概率，从不把窗口当样本。
-/

/-- 窗口 `v : Fin m → Bool`（下标 `0` 为最老位）写成词。 -/
def winWord {m : ℕ} (v : Fin m → Bool) : List Bool := List.ofFn v

/-- 词的后缀窗口：`lastWin h i` 是 `h` 的最近 `m` 位中第 `i` 位（`i = 0` 最老）。 -/
def lastWin {m : ℕ} (h : List Bool) : Fin m → Bool :=
  fun i => h.getD (h.length - m + (i : ℕ)) false

/-- 窗口左移：移出最老一位、末尾追加 `a`。 -/
def shiftVec {m : ℕ} (v : Fin m → Bool) (a : Bool) : Fin m → Bool :=
  fun i => if h : (i : ℕ) + 1 < m then v ⟨(i : ℕ) + 1, h⟩ else a

/-- 真实过程的下一步概率（只依赖窗口最老位；`c = 1/2 + η`）。 -/
noncomputable def srcProb (m : ℕ) (η : ℝ) (h : List Bool) : ℝ :=
  1 / 2 + η * (if h.getD (h.length - m) false then 1 else -1)

/-- 窗口词与后缀拼起来后，`m` 步前的位就是窗口第 `j` 位。 -/
theorem getD_winWord_append {m j : ℕ} (v : Fin m → Bool) (u : List Bool)
    (hu : u.length = j) (hj : j < m) :
    (winWord v ++ u).getD ((winWord v ++ u).length - m) false = v ⟨j, hj⟩ := by
  have hlenw : (winWord v).length = m := by simp [winWord]
  have hlen : (winWord v ++ u).length = m + j := by
    simp [winWord, List.length_append, hu]
  rw [hlen, show m + j - m = j by omega]
  rw [List.getD_append _ _ _ _ (by rw [hlenw]; exact hj)]
  rw [List.getD_eq_getElem?_getD, winWord, List.getElem?_ofFn, dif_pos hj,
    Option.getD_some]

/-- 同一后缀作用在相同学生状态上仍相同（学生每步自更新）。 -/
theorem state_append_eq {Q : Type} (s : List Bool → Q) (upd : Q → Bool → Q)
    (hupd : ∀ (h : List Bool) (a : Bool), s (h ++ [a]) = upd (s h) a)
    (x y : List Bool) (hxy : s x = s y) : ∀ u : List Bool, s (x ++ u) = s (y ++ u) := by
  intro u
  induction u using List.reverseRecOn with
  | nil => simpa using hxy
  | append_singleton u a ih =>
      rw [← List.append_assoc, ← List.append_assoc, hupd (x ++ u) a, hupd (y ++ u) a, ih]

/-- `srcProb` 只依赖 `m` 步前那一位：该位为 `1` / `0` 时与 `1/2` 相差 `±η`。 -/
theorem srcProb_eq_true {m : ℕ} {η : ℝ} {h : List Bool}
    (hb : h.getD (h.length - m) false = true) : srcProb m η h = 1 / 2 + η := by
  unfold srcProb
  rw [hb]
  simp

theorem srcProb_eq_false {m : ℕ} {η : ℝ} {h : List Bool}
    (hb : h.getD (h.length - m) false = false) : srcProb m η h = 1 / 2 - η := by
  unfold srcProb
  rw [hb]
  have hif : (if (false = true) then (1 : ℝ) else -1) = -1 := by simp
  rw [hif]
  ring

/-- **R5 主定理** `lag_separator`：若学生每步在线更新、状态只由它自己维护，
且对**每条**长度 `≥ m` 的历史下一位概率误差都 `< η`，则学生至少需要 `2^m` 个状态。

证明：任意两个窗口在同一位置不同，接上公共后缀后下一步真实概率相差 `2η`；
同一学生状态 + 同一后缀给出同一学生状态，故两个读数之差 `< 2η`，矛盾。 -/
theorem lag_separator (m : ℕ) (hm : 1 ≤ m) (η : ℝ) (hη : 0 < η)
    (Q : Type) [Fintype Q]
    (s : List Bool → Q) (upd : Q → Bool → Q) (b : Q → ℝ)
    (hupd : ∀ (h : List Bool) (a : Bool), s (h ++ [a]) = upd (s h) a)
    (herr : ∀ h : List Bool, m ≤ h.length → |srcProb m η h - b (s h)| < η) :
    2 ^ m ≤ Fintype.card Q := by
  classical
  have hkey := state_append_eq s upd hupd
  have hcard : Fintype.card (Fin m → Bool) = 2 ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [← hcard]
  apply Fintype.card_le_of_injective (fun v : Fin m → Bool => s (winWord v))
  intro v v' hvv
  by_contra hne
  have hex : ∃ j : Fin m, v j ≠ v' j := by
    by_contra hc
    apply hne
    funext i
    by_contra h
    exact hc ⟨i, h⟩
  obtain ⟨j, hj⟩ := hex
  set u : List Bool := List.replicate (j : ℕ) false with hu
  have hulen : u.length = (j : ℕ) := by simp [hu]
  have hstate : s (winWord v ++ u) = s (winWord v' ++ u) := hkey _ _ hvv u
  have hlen1 : m ≤ (winWord v ++ u).length := by
    have : (winWord v ++ u).length = m + (j : ℕ) := by
      simp [winWord, List.length_append, hulen]
    omega
  have hlen2 : m ≤ (winWord v' ++ u).length := by
    have : (winWord v' ++ u).length = m + (j : ℕ) := by
      simp [winWord, List.length_append, hulen]
    omega
  have hb1 : (winWord v ++ u).getD ((winWord v ++ u).length - m) false = v j :=
    getD_winWord_append v u hulen j.isLt
  have hb2 : (winWord v' ++ u).getD ((winWord v' ++ u).length - m) false = v' j :=
    getD_winWord_append v' u hulen j.isLt
  have hdiff : |srcProb m η (winWord v ++ u) - srcProb m η (winWord v' ++ u)| = 2 * η := by
    rcases hbv : v j with _ | _
    · -- v j = false
      have hbv' : v' j = true := by
        cases hv' : v' j
        · exact absurd (hbv.trans hv'.symm) hj
        · rfl
      rw [srcProb_eq_false (by rw [hb1]; exact hbv),
        srcProb_eq_true (by rw [hb2]; exact hbv')]
      rw [show (1 / 2 - η) - (1 / 2 + η) = -(2 * η) by ring, abs_neg, abs_of_pos (by linarith)]
    · -- v j = true
      have hbv' : v' j = false := by
        cases hv' : v' j
        · rfl
        · exact absurd (hbv.trans hv'.symm) hj
      rw [srcProb_eq_true (by rw [hb1]; exact hbv),
        srcProb_eq_false (by rw [hb2]; exact hbv')]
      rw [show (1 / 2 + η) - (1 / 2 - η) = 2 * η by ring, abs_of_pos (by linarith)]
  have he1 := herr _ hlen1
  have he2 := herr _ hlen2
  rw [hstate] at he1
  have htri : |srcProb m η (winWord v ++ u) - srcProb m η (winWord v' ++ u)| < 2 * η := by
    calc |srcProb m η (winWord v ++ u) - srcProb m η (winWord v' ++ u)|
        = |(srcProb m η (winWord v ++ u) - b (s (winWord v' ++ u))) -
            (srcProb m η (winWord v' ++ u) - b (s (winWord v' ++ u)))| := by ring_nf
      _ ≤ |srcProb m η (winWord v ++ u) - b (s (winWord v' ++ u))| +
            |srcProb m η (winWord v' ++ u) - b (s (winWord v' ++ u))| := abs_sub _ _
      _ < η + η := by
        apply add_lt_add
        · simpa using he1
        · exact he2
      _ = 2 * η := by ring
  rw [hdiff] at htri
  exact lt_irrefl _ htri

/-- 窗口移位跟踪：读入一位后的窗口 = 原窗口左移并追加该位。 -/
theorem lastWin_append_singleton {m : ℕ} (hm : 0 < m) {h : List Bool} (hh : m ≤ h.length)
    (a : Bool) :
    lastWin (m := m) (h ++ [a]) = shiftVec (m := m) (lastWin (m := m) h) a := by
  funext i
  have hi_le : (i : ℕ) + 1 ≤ m := by have := i.isLt; omega
  by_cases hi : (i : ℕ) + 1 < m
  · have hidx : (h ++ [a]).length - m + (i : ℕ) = h.length - m + ((i : ℕ) + 1) := by
      simp only [List.length_append, List.length_singleton]
      omega
    have hlt : h.length - m + ((i : ℕ) + 1) < h.length := by omega
    simp only [lastWin, shiftVec, dif_pos hi]
    rw [hidx, List.getD_append _ _ _ _ hlt]
  · have hi_eq : (i : ℕ) + 1 = m := by omega
    have hidx : (h ++ [a]).length - m + (i : ℕ) = h.length := by
      simp only [List.length_append, List.length_singleton]
      omega
    simp only [lastWin, shiftVec, dif_neg hi]
    rw [hidx, List.getD_append_right _ _ _ _ (le_refl h.length)]
    simp

/-- "存窗口"达到 `2^m`：状态就是最近 `m` 位窗口，每步移位；在同一 `srcProb` 口径下
预测误差为 `0`。这给出 `lag_separator` 的下界是紧的（`m` 位存储即可，不需要 `2^m` 个神经元）。 -/
theorem lag_separator_window_machine (m : ℕ) (hm : 1 ≤ m) (η : ℝ) :
    ∃ (s : List Bool → (Fin m → Bool)) (b : (Fin m → Bool) → ℝ),
      Fintype.card (Fin m → Bool) = 2 ^ m ∧
        (∀ (h : List Bool) (a : Bool), m ≤ h.length → s (h ++ [a]) = shiftVec (s h) a) ∧
        (∀ h : List Bool, m ≤ h.length → srcProb m η h = b (s h)) := by
  refine ⟨lastWin (m := m),
    (fun v : Fin m → Bool => 1 / 2 + η * (if v ⟨0, hm⟩ then 1 else -1)), ?_, ?_, ?_⟩
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  · intro h a hh
    exact lastWin_append_singleton (m := m) hm hh a
  · intro h hh
    have h0 : (lastWin h) ⟨0, hm⟩ = h.getD (h.length - m) false := rfl
    simp only [srcProb, h0]

/-! ### 1''. R6 第一类的确定性推论：状态与"`m` 步前那一位"无关

若学生机读任意长 `m` 的词都复位、且状态数 `r ≤ m`，则它读两条只在"最老位"之外不同的长 `m`
历史会落到同一状态；而这两条历史的下一步真实概率相差 `2η`。这就是"状态记不住下一步要复制的
那一位"的确定性版本（均匀窗口下即 `P(X_{t+1}=1 | 状态) = 1/2`，改善为 0；概率平均部分见 RESULT §6.1）。
-/

/-- `r ≤ m` 且读长 `m` 词必复位的机：只在最老位之外不同的两条长 `m` 历史终态相同。 -/
theorem window_state_forgets_copy_source {Q : Type} [Fintype Q] [Nonempty Q]
    (M : Machine Q) (m : ℕ) (hreset : ∀ w : List Bool, w.length = m → M.Resets w)
    (hcard : Fintype.card Q ≤ m) (q : Q) :
    ∀ h1 h2 : List Bool, h1.length = m → h2.length = m →
      List.drop 1 h1 = List.drop 1 h2 → M.run q h1 = M.run q h2 := by
  intro h1 h2 hh1 hh2 hdrop
  have hall : ∀ w : List Bool, w.length = Fintype.card Q - 1 → M.Resets w :=
    M.synchronizes_by_card_pred m hreset (by omega)
  have hpos : 0 < Fintype.card Q := Fintype.card_pos
  set j : ℕ := m - (Fintype.card Q - 1) with hjdef
  have hjpos : 1 ≤ j := by omega
  have hd1 : (List.drop j h1).length = Fintype.card Q - 1 := by
    rw [List.length_drop, hh1]
    omega
  have hd2 : (List.drop j h2).length = Fintype.card Q - 1 := by
    rw [List.length_drop, hh2]
    omega
  have hd12 : List.drop j h1 = List.drop j h2 := by
    have e : j = 1 + (j - 1) := by omega
    rw [e, ← List.drop_drop, hdrop, List.drop_drop]
  calc M.run q h1 = M.run q (List.take j h1 ++ List.drop j h1) := by
        rw [List.take_append_drop]
    _ = M.run (M.run q (List.take j h1)) (List.drop j h1) := M.run_append q _ _
    _ = M.run (M.run q (List.take j h2)) (List.drop j h2) := by
          rw [hd12]
          exact (hall (List.drop j h2) hd2) _ _
    _ = M.run q (List.take j h2 ++ List.drop j h2) := (M.run_append q _ _).symm
    _ = M.run q h2 := by rw [List.take_append_drop]

/-- 上一条 + 概率：只在"`m` 步前那一位"不同的两条长 `m` 历史，学生终态相同，
但真实下一步概率相差 `2η`。 -/
theorem window_state_copy_source_gap {Q : Type} [Fintype Q] [Nonempty Q] (M : Machine Q)
    (m : ℕ) (η : ℝ) (hη : 0 < η)
    (hreset : ∀ w : List Bool, w.length = m → M.Resets w) (hcard : Fintype.card Q ≤ m)
    (q : Q) (h1 h2 : List Bool) (hh1 : h1.length = m) (hh2 : h2.length = m)
    (hdrop : List.drop 1 h1 = List.drop 1 h2)
    (hbit : h1.getD 0 false ≠ h2.getD 0 false) :
    M.run q h1 = M.run q h2 ∧ |srcProb m η h1 - srcProb m η h2| = 2 * η := by
  refine ⟨window_state_forgets_copy_source M m hreset hcard q h1 h2 hh1 hh2 hdrop, ?_⟩
  have e1 : h1.getD (h1.length - m) false = h1.getD 0 false := by rw [hh1, Nat.sub_self]
  have e2 : h2.getD (h2.length - m) false = h2.getD 0 false := by rw [hh2, Nat.sub_self]
  rcases h1c : h1.getD 0 false with _ | _
  · have h2c : h2.getD 0 false = true := by
      cases h : h2.getD 0 false
      · exact absurd (h1c.trans h.symm) hbit
      · rfl
    rw [srcProb_eq_false (by rw [e1]; exact h1c), srcProb_eq_true (by rw [e2]; exact h2c)]
    rw [show (1 / 2 - η) - (1 / 2 + η) = -(2 * η) by ring, abs_neg, abs_of_pos (by linarith)]
  · have h2c : h2.getD 0 false = false := by
      cases h : h2.getD 0 false
      · rfl
      · exact absurd (h1c.trans h.symm) hbit
    rw [srcProb_eq_true (by rw [e1]; exact h1c), srcProb_eq_false (by rw [e2]; exact h2c)]
    rw [show (1 / 2 + η) - (1 / 2 - η) = 2 * η by ring, abs_of_pos (by linarith)]

/-! ## 3. R6 第二类：两态奇偶机的有符号矩（有限窗口 + 显式余项） -/

/-- 末尾至少 `j` 个 `1` 的概率（R5 过程的平稳律）：
`j ≤ m` 时等于 `2^{-j}`；`j > m` 时等于 `2^{-m} c^{j-m}`。 -/
noncomputable def runProb (m : ℕ) (c : ℝ) (j : ℕ) : ℝ :=
  if j ≤ m then (1 / 2 : ℝ) ^ j else (1 / 2 : ℝ) ^ m * c ^ (j - m)

theorem runProb_of_le {m j : ℕ} {c : ℝ} (hj : j ≤ m) :
    runProb m c j = (1 / 2 : ℝ) ^ j := by
  simp [runProb, hj]

theorem runProb_of_lt {m j : ℕ} {c : ℝ} (hj : m < j) :
    runProb m c j = (1 / 2 : ℝ) ^ m * c ^ (j - m) := by
  simp [runProb, Nat.not_le.mpr hj]

/-- 组合量 `2 a_{j+1} - a_j`：`j < m` 时为 `0`，`j ≥ m` 时为 `2^{-m} c^{j-m}(2c-1)`。 -/
theorem runProb_combo (m j : ℕ) (c : ℝ) :
    2 * runProb m c (j + 1) - runProb m c j =
      if j < m then 0 else (1 / 2 : ℝ) ^ m * c ^ (j - m) * (2 * c - 1) := by
  rcases lt_trichotomy j m with hj | hj | hj
  · have h1 : j + 1 ≤ m := by omega
    rw [runProb_of_le h1, runProb_of_le (le_of_lt hj), if_pos hj]
    ring
  · rw [hj]
    rw [runProb_of_lt (show m < m + 1 by omega), runProb_of_le le_rfl, if_neg (by omega),
      Nat.sub_self, pow_zero, mul_one, show m + 1 - m = 1 by omega, pow_one]
    ring
  · have h1 : ¬ j + 1 ≤ m := by omega
    have h2 : ¬ j ≤ m := by omega
    rw [runProb_of_lt (show m < j + 1 by omega), runProb_of_lt hj, if_neg (Nat.not_lt.mpr (le_of_lt hj))]
    have hsub : j + 1 - m = (j - m) + 1 := by omega
    rw [hsub, pow_succ]
    ring

/-- 截断有符号和 `∑_{j=1}^{N} (-1)^{j-1}(2 a_{j+1} - a_j)`（题书 §R6 第二类的目标级数）。 -/
noncomputable def signedPartial (m : ℕ) (c : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (j - 1) * (2 * runProb m c (j + 1) - runProb m c j)

/-- `j < m` 的项全为零，故求和可从 `m` 起。 -/
theorem signedPartial_eq_Icc {m N : ℕ} (hm : 1 ≤ m) (hN : m ≤ N) (c : ℝ) :
    signedPartial m c N =
      ∑ j ∈ Finset.Icc m N,
        (-1 : ℝ) ^ (j - 1) * (2 * runProb m c (j + 1) - runProb m c j) := by
  unfold signedPartial
  refine (Finset.sum_subset ?_ ?_).symm
  · intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    omega
  · intro x hx hx2
    simp only [Finset.mem_Icc] at hx hx2
    have hxlt : x < m := by omega
    rw [runProb_combo, if_pos hxlt, mul_zero]

/-- 有限窗口精确恒等式：截断和恰为闭式值乘以 `1 - (-c)^{K+1}`（`N = m + K`）。 -/
theorem signedPartial_formula {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 1 + c ≠ 0) :
    ∀ K : ℕ,
      signedPartial m c (m + K) =
        (-1 : ℝ) ^ (m - 1) * (2 * c - 1) * (1 / 2 : ℝ) ^ m / (1 + c) *
          (1 - (-c) ^ (K + 1)) := by
  intro K
  induction K with
  | zero =>
      rw [Nat.add_zero, Nat.zero_add]
      rw [signedPartial_eq_Icc hm le_rfl, Finset.Icc_self, Finset.sum_singleton]
      rw [runProb_combo, if_neg (by omega), Nat.sub_self, pow_zero, mul_one, pow_one]
      field_simp
      ring
  | succ K ih =>
      rw [show m + (K + 1) = (m + K) + 1 from by omega,
        signedPartial_eq_Icc hm (by omega), Finset.sum_Icc_succ_top (by omega),
        ← signedPartial_eq_Icc hm (by omega), ih]
      rw [runProb_combo, if_neg (by omega)]
      rw [show m + K + 1 - 1 = m + K from by omega,
        show m + K + 1 - m = K + 1 from by omega,
        show K + 1 + 1 = (K + 1) + 1 from rfl, pow_succ, neg_pow,
        show m + K = (m - 1) + (K + 1) from by omega, pow_add]
      field_simp
      ring

/-- 由 `signedPartial_formula` 得到的 `N ≥ m` 版本。 -/
theorem signedPartial_formula' {m N : ℕ} (hm : 1 ≤ m) (hN : m ≤ N) {c : ℝ} (hc : 1 + c ≠ 0) :
    signedPartial m c N =
      (-1 : ℝ) ^ (m - 1) * (2 * c - 1) * (1 / 2 : ℝ) ^ m / (1 + c) *
        (1 - (-c) ^ (N - m + 1)) := by
  have hNm : N = m + (N - m) := by
    rw [Nat.add_comm]
    exact (Nat.sub_add_cancel hN).symm
  rw [hNm, signedPartial_formula hm hc,
    show m + (N - m) - m + 1 = N - m + 1 by omega]

/-- §R6 第二类主定理（有限窗口矩 + 显式余项界）：
两态奇偶机的有符号矩与 `(-1)^{m-1}(2c-1)2^{-m}/(1+c)` 的差不超过显式几何余项。 -/
theorem odd_run_signed_moment (m : ℕ) (hm : 1 ≤ m) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∀ N : ℕ, m ≤ N →
      |signedPartial m c N -
          (-1 : ℝ) ^ (m - 1) * (2 * c - 1) * (1 / 2 : ℝ) ^ m / (1 + c)|
        ≤ (1 / 2 : ℝ) ^ m * c ^ (N - m + 1) / (1 + c) * |2 * c - 1| := by
  intro N hN
  have hcpos : (0:ℝ) < 1 + c := by linarith
  have hcne : 1 + c ≠ 0 := ne_of_gt hcpos
  rw [signedPartial_formula' hm hN hcne]
  have hkey : (-1 : ℝ) ^ (m - 1) * (2 * c - 1) * (1 / 2 : ℝ) ^ m / (1 + c) *
        (1 - (-c) ^ (N - m + 1)) -
        (-1 : ℝ) ^ (m - 1) * (2 * c - 1) * (1 / 2 : ℝ) ^ m / (1 + c) =
      -(((-1 : ℝ) ^ (m - 1) * (2 * c - 1) * (1 / 2 : ℝ) ^ m / (1 + c)) *
        (-c) ^ (N - m + 1)) := by
    ring
  rw [hkey, abs_neg, abs_mul]
  have hM : |(-1 : ℝ) ^ (m - 1) * (2 * c - 1) * (1 / 2 : ℝ) ^ m / (1 + c)| =
      (1 / 2 : ℝ) ^ m * |2 * c - 1| / (1 + c) := by
    rw [abs_div, abs_mul, abs_mul, abs_pow, abs_pow]
    have h1 : |(-1 : ℝ)| = 1 := by norm_num
    have h2 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    have h3 : |1 + c| = 1 + c := abs_of_pos hcpos
    rw [h1, h2, h3, one_pow]
    ring
  have hx : |(-c) ^ (N - m + 1)| = c ^ (N - m + 1) := by
    rw [abs_pow, abs_neg, abs_of_nonneg hc0]
  rw [hM, hx]
  have heq : (1 / 2 : ℝ) ^ m * |2 * c - 1| / (1 + c) * c ^ (N - m + 1) =
      (1 / 2 : ℝ) ^ m * c ^ (N - m + 1) / (1 + c) * |2 * c - 1| := by
    ring
  rw [heq]

/-- 有符号矩的闭式值非零（只要 `c ≠ 1/2`）：奇偶机对下一位给出严格正的预测改善。 -/
theorem odd_run_signed_moment_ne_zero (m : ℕ) (hm : 1 ≤ m) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hcne : c ≠ 1 / 2) :
    (-1 : ℝ) ^ (m - 1) * (2 * c - 1) * (1 / 2 : ℝ) ^ m / (1 + c) ≠ 0 := by
  have hcpos : (0:ℝ) < 1 + c := by linarith
  apply div_ne_zero
  · refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_) (pow_ne_zero _ (by norm_num))
    intro h
    apply hcne
    linarith
  · linarith

/-- 与题书基线一致的 `c = 3/4`、`m = 2,3,4,5` 的精确有符号矩。 -/
theorem odd_run_signed_moment_baseline :
    ((-1 : ℝ) ^ (2 - 1) * (2 * (3 / 4) - 1) * (1 / 2 : ℝ) ^ 2 / (1 + 3 / 4) = -1 / 14) ∧
    ((-1 : ℝ) ^ (3 - 1) * (2 * (3 / 4) - 1) * (1 / 2 : ℝ) ^ 3 / (1 + 3 / 4) = 1 / 28) ∧
    ((-1 : ℝ) ^ (4 - 1) * (2 * (3 / 4) - 1) * (1 / 2 : ℝ) ^ 4 / (1 + 3 / 4) = -1 / 56) ∧
    ((-1 : ℝ) ^ (5 - 1) * (2 * (3 / 4) - 1) * (1 / 2 : ℝ) ^ 5 / (1 + 3 / 4) = 1 / 112) := by
  norm_num

/-- 与基线日志一致的 `c = 501/1000`、`m = 2,3,4,5` 的精确有符号矩。 -/
theorem odd_run_signed_moment_501 :
    ((-1 : ℝ) ^ (2 - 1) * (2 * (501 / 1000) - 1) * (1 / 2 : ℝ) ^ 2 / (1 + 501 / 1000) =
        -1 / 3002) ∧
    ((-1 : ℝ) ^ (3 - 1) * (2 * (501 / 1000) - 1) * (1 / 2 : ℝ) ^ 3 / (1 + 501 / 1000) =
        1 / 6004) ∧
    ((-1 : ℝ) ^ (4 - 1) * (2 * (501 / 1000) - 1) * (1 / 2 : ℝ) ^ 4 / (1 + 501 / 1000) =
        -1 / 12008) ∧
    ((-1 : ℝ) ^ (5 - 1) * (2 * (501 / 1000) - 1) * (1 / 2 : ℝ) ^ 5 / (1 + 501 / 1000) =
        1 / 24016) := by
  norm_num

/-! ## 4. R6 门槛：熵接口（复用 `MathlibEnv.EntropyAlgebra` 的二元熵） -/

/-- 二元熵（bit）：`h₂(p) = -p log₂ p - (1-p) log₂ (1-p)`，复用共享库定义。 -/
noncomputable def binEntropy (p : ℝ) : ℝ := MathlibEnv.Entropy.binaryEntropy p

theorem binEntropy_symm (p : ℝ) : binEntropy (1 - p) = binEntropy p :=
  MathlibEnv.Entropy.binaryEntropy_symm p

theorem binEntropy_zero : binEntropy 0 = 0 := MathlibEnv.Entropy.binaryEntropy_zero

theorem binEntropy_one : binEntropy 1 = 0 := MathlibEnv.Entropy.binaryEntropy_one

theorem binEntropy_nonneg (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ binEntropy p :=
  MathlibEnv.Entropy.binaryEntropy_nonneg p h0 h1

/-- `logb 2 2 = 1`。 -/
theorem logb_two_two : Real.logb 2 (2 : ℝ) = 1 := by
  rw [Real.logb]
  have h : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp

/-- `h₂(1/2) = 1`（bit）。 -/
theorem binEntropy_half : binEntropy (1 / 2) = 1 := by
  unfold binEntropy MathlibEnv.Entropy.binaryEntropy
  have hlog : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.logb_inv, logb_two_two]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hlog]
  ring

/-! ## 5. R6 第一类门槛：`m+1` 态"末尾连续 1 长度"机

状态 `q = min(末尾连续 1 的长度, m) ∈ {0,…,m}`。关键条件概率：
`q = m` 时窗口最老位必为 1 ⇒ 下一位为 1 的概率 `c`；
`q = m-1` 时窗口最老位必为 0 ⇒ `1-c`；其余情况下最老位未知（与其余位独立、公平）⇒ `1/2`。
本节把它写成显式有限马尔可夫链，验证平稳分布，并算出改善 `2^{1-m}(1-h₂(c))`。 -/

/-- 末态（`run ≥ m`）。 -/
def runLast (m : ℕ) : Fin (m + 1) := ⟨m, by omega⟩

/-- 次末态（`run = m-1`）。 -/
def runPLast (m : ℕ) : Fin (m + 1) := ⟨m - 1, by omega⟩

/-- 给定状态，下一位为 1 的条件概率。 -/
noncomputable def runPred (m : ℕ) (c : ℝ) : Fin (m + 1) → ℝ :=
  fun q => if q = runLast m then c else if q = runPLast m then 1 - c else 1 / 2

/-- 平稳质量：`π_q = 2^{-(q+1)}`，末态补一半到 `2^{-m}`。 -/
noncomputable def runStat (m : ℕ) : Fin (m + 1) → ℝ :=
  fun q => (1 / 2 : ℝ) ^ (q.val + 1) + if q = runLast m then (1 / 2 : ℝ) ^ (m + 1) else 0

/-- 到达态 `min(q+1,m)`。 -/
def runSucc (m : ℕ) (q : Fin (m + 1)) : Fin (m + 1) := ⟨min (q.val + 1) m, by omega⟩

/-- run 链的转移核：读 0 回 0，读 1 到 `min(q+1,m)`。 -/
noncomputable def runTrans (m : ℕ) (c : ℝ) : Fin (m + 1) → Fin (m + 1) → ℝ :=
  fun q r => (if r = 0 then 1 - runPred m c q else 0) +
    (if r = runSucc m q then runPred m c q else 0)

/-- 行随机核。 -/
def RowStochastic {n : ℕ} (P : Fin n → Fin n → ℝ) : Prop := ∀ q, ∑ r, P q r = 1

/-- 平稳分布（行向量约定 `∑_q π_q P q r = π_r`）。 -/
def IsStationary {n : ℕ} (P : Fin n → Fin n → ℝ) (π : Fin n → ℝ) : Prop :=
  (∀ q, 0 ≤ π q) ∧ (∑ q, π q = 1) ∧ ∀ r, ∑ q, π q * P q r = π r

/-! ### 5.1 `runStat` / `runPred` 在各段上的取值 -/

theorem runStat_zero {m : ℕ} (hm : 2 ≤ m) : runStat m 0 = 1 / 2 := by
  unfold runStat
  have hv : (0 : Fin (m + 1)).val = 0 := by simp
  rw [hv, show (0 : ℕ) + 1 = 1 by omega, pow_one]
  have hne : ¬ (0 : Fin (m + 1)) = runLast m := by
    intro h
    have hv2 := congrArg Fin.val h
    simp [runLast] at hv2
    omega
  rw [if_neg hne]
  ring

theorem runStat_last (m : ℕ) : runStat m (runLast m) = (1 / 2 : ℝ) ^ m := by
  unfold runStat
  rw [show (runLast m).val = m from rfl, if_pos rfl,
    show (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m * (1 / 2) by rw [pow_succ]]
  ring

theorem runStat_plast {m : ℕ} (hm : 1 ≤ m) : runStat m (runPLast m) = (1 / 2 : ℝ) ^ m := by
  unfold runStat
  rw [show (runPLast m).val = m - 1 from rfl, show m - 1 + 1 = m by omega]
  have hne : ¬ (runPLast m) = runLast m := by
    intro h
    have hv2 := congrArg Fin.val h
    rw [show (runPLast m).val = m - 1 from rfl, show (runLast m).val = m from rfl] at hv2
    omega
  rw [if_neg hne]
  ring

theorem runStat_mid {m : ℕ} {q : Fin (m + 1)} (h : q ≠ runLast m) :
    runStat m q = (1 / 2 : ℝ) ^ (q.val + 1) := by
  unfold runStat
  rw [if_neg h]
  ring

theorem runPred_last (m : ℕ) (c : ℝ) : runPred m c (runLast m) = c := by
  unfold runPred
  rw [if_pos rfl]

theorem runPred_plast {m : ℕ} (hm : 1 ≤ m) (c : ℝ) : runPred m c (runPLast m) = 1 - c := by
  unfold runPred
  have hne : ¬ (runPLast m) = runLast m := by
    intro h
    have hv2 := congrArg Fin.val h
    rw [show (runPLast m).val = m - 1 from rfl, show (runLast m).val = m from rfl] at hv2
    omega
  rw [if_neg hne, if_pos rfl]

theorem runPred_mid {m : ℕ} {q : Fin (m + 1)} (h1 : q ≠ runLast m) (h2 : q ≠ runPLast m)
    (c : ℝ) : runPred m c q = 1 / 2 := by
  unfold runPred
  rw [if_neg h1, if_neg h2]

/-- `(0 : Fin (m+1))` 的值。 -/
theorem fin_zero_val (m : ℕ) : ((0 : Fin (m + 1))).val = 0 := rfl

/-- 末态不是初态。 -/
theorem runLast_ne_zero {m : ℕ} (hm : 1 ≤ m) : runLast m ≠ 0 := by
  intro h
  have hv3 := congrArg Fin.val h
  rw [show (runLast m).val = m from rfl, fin_zero_val] at hv3
  omega

/-- `runSucc` 的下标。 -/
theorem runSucc_val (m : ℕ) (q : Fin (m + 1)) : (runSucc m q).val = min (q.val + 1) m := rfl

/-- `runSucc q ≠ 0`（`m ≥ 1`）。 -/
theorem runSucc_ne_zero {m : ℕ} (hm : 1 ≤ m) (q : Fin (m + 1)) : runSucc m q ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  rw [runSucc_val, fin_zero_val] at hv
  have hle : 1 ≤ min (q.val + 1) m := by
    rcases le_or_gt m (q.val + 1) with h' | h'
    · rw [min_eq_right h']; omega
    · rw [min_eq_left (le_of_lt h')]; omega
  omega

/-- `runSucc q = runLast m ↔ q.val + 1 ≥ m`。 -/
theorem runSucc_eq_last_iff {m : ℕ} (hm : 1 ≤ m) (q : Fin (m + 1)) :
    runSucc m q = runLast m ↔ m ≤ q.val + 1 := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    rw [runSucc_val, show (runLast m).val = m from rfl] at hv
    have := min_le_left (q.val + 1) m
    omega
  · intro h
    apply Fin.ext
    show min (q.val + 1) m = m
    exact min_eq_right h

/-- 若 `q.val + 1 ≤ m`，则 `runSucc q = ⟨q.val+1⟩`。 -/
theorem runSucc_eq_of_le {m : ℕ} (q : Fin (m + 1)) (h : q.val + 1 ≤ m) :
    runSucc m q = ⟨q.val + 1, by omega⟩ := by
  apply Fin.ext
  rw [runSucc_val]
  exact min_eq_left h

/-- 行随机。 -/
theorem runTrans_row {m : ℕ} (hm : 2 ≤ m) (c : ℝ) (q : Fin (m + 1)) :
    ∑ r : Fin (m + 1), runTrans m c q r = 1 := by
  unfold runTrans
  rw [Finset.sum_add_distrib]
  have h0 : (∑ r : Fin (m + 1), (if r = 0 then 1 - runPred m c q else 0)) =
      1 - runPred m c q := by
    rw [Finset.sum_ite_eq' Finset.univ (0 : Fin (m + 1)) (fun _ => 1 - runPred m c q)]
    simp
  have h1 : (∑ r : Fin (m + 1), (if r = runSucc m q then runPred m c q else 0)) =
      runPred m c q := by
    rw [Finset.sum_ite_eq' Finset.univ (runSucc m q) (fun _ => runPred m c q)]
    simp
  rw [h0, h1]
  ring

theorem runStat_nonneg {m : ℕ} (hm : 2 ≤ m) (q : Fin (m + 1)) : 0 ≤ runStat m q := by
  unfold runStat
  have h1 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (q.val + 1) := by positivity
  split
  · have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
    linarith
  · linarith

theorem runStat_sum {m : ℕ} (hm : 2 ≤ m) : (∑ q : Fin (m + 1), runStat m q) = 1 := by
  have hsplit : (∑ q : Fin (m + 1), runStat m q) =
      (∑ q : Fin (m + 1), (1 / 2 : ℝ) ^ (q.val + 1)) +
        ∑ q : Fin (m + 1), (if q = runLast m then (1 / 2 : ℝ) ^ (m + 1) else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => rfl
  rw [hsplit]
  have hA : (∑ q : Fin (m + 1), (1 / 2 : ℝ) ^ (q.val + 1)) =
      1 - (1 / 2 : ℝ) ^ (m + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (1 / 2 : ℝ) ^ (i + 1)) (m + 1)]
    have hmul : (∑ i ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ (i + 1)) =
        (1 / 2 : ℝ) * ∑ i ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
    rw [hmul]
    have hg := geom_sum_eq (x := (1 / 2 : ℝ)) (by norm_num) (m + 1)
    rw [hg]
    have hx : (1 / 2 : ℝ) - 1 ≠ 0 := by norm_num
    field_simp
    ring
  have hB : (∑ q : Fin (m + 1), (if q = runLast m then (1 / 2 : ℝ) ^ (m + 1) else 0)) =
      (1 / 2 : ℝ) ^ (m + 1) := by
    rw [Finset.sum_ite_eq' Finset.univ (runLast m) (fun _ => (1 / 2 : ℝ) ^ (m + 1))]
    simp
  rw [hA, hB]
  ring

/-- 单个 if 项的求和：`∑_q π_q · [q = a] = π_a`。 -/
theorem runStat_single {m : ℕ} (a : Fin (m + 1)) (x : ℝ) :
    (∑ q : Fin (m + 1), runStat m q * (if q = a then x else 0)) = runStat m a * x := by
  rw [show (∑ q : Fin (m + 1), runStat m q * (if q = a then x else 0)) =
      ∑ q : Fin (m + 1), (if q = a then runStat m a * x else 0) from
    Finset.sum_congr rfl fun q _ => by
      by_cases h : q = a
      · subst h; rw [if_pos rfl, if_pos rfl]
      · rw [if_neg h, if_neg h]; ring]
  rw [Finset.sum_ite_eq' Finset.univ a (fun _ => runStat m a * x)]
  simp

/-- 关键矩：`∑_q π_q p_q = 1/2`（末两态贡献恰好抵消一半）。 -/
theorem runStat_pred_sum {m : ℕ} (hm : 2 ≤ m) (c : ℝ) :
    (∑ q : Fin (m + 1), runStat m q * runPred m c q) = 1 / 2 := by
  have hP : (∑ q : Fin (m + 1), runStat m q * (if q = runPLast m then (1 / 2 - c) else 0)) =
      runStat m (runPLast m) * (1 / 2 - c) :=
    runStat_single (runPLast m) (1 / 2 - c)
  have hL : (∑ q : Fin (m + 1), runStat m q * (if q = runLast m then (c - 1 / 2) else 0)) =
      runStat m (runLast m) * (c - 1 / 2) :=
    runStat_single (runLast m) (c - 1 / 2)
  have hcorr : ∀ q : Fin (m + 1), runStat m q * runPred m c q =
      runStat m q * (1 / 2) +
        runStat m q * (if q = runPLast m then (1 / 2 - c) else 0) +
          runStat m q * (if q = runLast m then (c - 1 / 2) else 0) := by
    intro q
    by_cases h1 : q = runPLast m
    · subst h1
      rw [runPred_plast (by omega)]
      have hne : runPLast m ≠ runLast m := by
        intro h
        have hv2 := congrArg Fin.val h
        rw [show (runPLast m).val = m - 1 from rfl, show (runLast m).val = m from rfl] at hv2
        omega
      rw [if_pos rfl, if_neg hne]
      ring
    · by_cases h2 : q = runLast m
      · subst h2
        rw [runPred_last]
        have hne : runLast m ≠ runPLast m := by
          intro h
          have hv2 := congrArg Fin.val h
          rw [show (runPLast m).val = m - 1 from rfl, show (runLast m).val = m from rfl] at hv2
          omega
        rw [if_neg hne, if_pos rfl]
        ring
      · rw [runPred_mid h2 h1, if_neg h1, if_neg h2]
        ring
  rw [Finset.sum_congr rfl fun q _ => hcorr q, Finset.sum_add_distrib, Finset.sum_add_distrib,
    hP, hL]
  have h0 : (∑ q : Fin (m + 1), runStat m q * (1 / 2 : ℝ)) =
      (1 / 2 : ℝ) * ∑ q : Fin (m + 1), runStat m q := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [h0, runStat_sum hm, runStat_plast (by omega), runStat_last]
  ring

/-! ### 5.3 平稳性验证 -/

theorem runTrans_stationary {m : ℕ} (hm : 2 ≤ m) (c : ℝ) (r : Fin (m + 1)) :
    (∑ q : Fin (m + 1), runStat m q * runTrans m c q r) = runStat m r := by
  by_cases hr0 : r.val = 0
  · -- 目标 = 初态 0
    have hr : r = 0 := Fin.ext (by rw [fin_zero_val]; exact hr0)
    subst hr
    have hpt : ∀ q : Fin (m + 1),
        runStat m q * runTrans m c q (0 : Fin (m + 1)) = runStat m q * (1 - runPred m c q) := by
      intro q
      unfold runTrans
      rw [if_pos rfl, if_neg (Ne.symm (runSucc_ne_zero (by omega) q))]
      ring
    rw [Finset.sum_congr rfl fun q _ => hpt q]
    have hsplit : (∑ q : Fin (m + 1), runStat m q * (1 - runPred m c q)) =
        (∑ q : Fin (m + 1), runStat m q) - ∑ q : Fin (m + 1), runStat m q * runPred m c q := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [hsplit, runStat_sum hm, runStat_pred_sum hm c, runStat_zero hm]
    norm_num
  · by_cases hrm : r.val = m
    · -- 目标 = 末态
      have hr : r = runLast m := Fin.ext (by rw [show (runLast m).val = m from rfl]; exact hrm)
      subst hr
      have hzero : ∀ q ∈ (Finset.univ : Finset (Fin (m + 1))),
          q ∉ ({runPLast m, runLast m} : Finset (Fin (m + 1))) →
            runStat m q * runTrans m c q (runLast m) = 0 := by
        intro q _ hq
        have hq1 : q ≠ runPLast m := fun h => hq (by simp [h])
        have hq2 : q ≠ runLast m := fun h => hq (by simp [h])
        have hv_ne : q.val ≠ m := fun h => hq2 (Fin.ext h)
        have hv_le : q.val ≤ m - 1 := by omega
        have hsucc_ne : runSucc m q ≠ runLast m := by
          intro h
          have hv3 := (runSucc_eq_last_iff (by omega) q).1 h
          have hv4 : q.val = m - 1 := by omega
          exact hq1 (Fin.ext (by rw [hv4]; rfl))
        unfold runTrans
        rw [if_neg (runLast_ne_zero (by omega)), if_neg (Ne.symm hsucc_ne)]
        ring
      have hsubset : ({runPLast m, runLast m} : Finset (Fin (m + 1))) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hpair : (∑ q : Fin (m + 1), runStat m q * runTrans m c q (runLast m)) =
          ∑ q ∈ ({runPLast m, runLast m} : Finset (Fin (m + 1))),
            runStat m q * runTrans m c q (runLast m) :=
        (Finset.sum_subset hsubset hzero).symm
      rw [hpair]
      have hne : runPLast m ≠ runLast m := by
        intro h
        have hv2 := congrArg Fin.val h
        rw [show (runPLast m).val = m - 1 from rfl, show (runLast m).val = m from rfl] at hv2
        omega
      rw [Finset.sum_pair hne]
      have e1 : runStat m (runPLast m) * runTrans m c (runPLast m) (runLast m) =
          runStat m (runPLast m) * (1 - c) := by
        have hsucc : runSucc m (runPLast m) = runLast m := by
          rw [runSucc_eq_last_iff (by omega)]
          show m ≤ (runPLast m).val + 1
          rw [show (runPLast m).val = m - 1 from rfl]
          omega
        unfold runTrans
        rw [if_neg (runLast_ne_zero (by omega)), hsucc, if_pos rfl, runPred_plast (by omega)]
        ring
      have e2 : runStat m (runLast m) * runTrans m c (runLast m) (runLast m) =
          runStat m (runLast m) * c := by
        have hsucc : runSucc m (runLast m) = runLast m := by
          rw [runSucc_eq_last_iff (by omega)]
          show m ≤ (runLast m).val + 1
          rw [show (runLast m).val = m from rfl]
          omega
        unfold runTrans
        rw [if_neg (runLast_ne_zero (by omega)), hsucc, if_pos rfl, runPred_last]
        ring
      rw [e1, e2, runStat_plast (by omega), runStat_last]
      ring
    · -- 中间态
      have hmid1 : r ≠ runLast m := fun h => hrm (by rw [h]; rfl)
      have hrle : r.val ≤ m - 1 := by omega
      set q0 : Fin (m + 1) := ⟨r.val - 1, by omega⟩ with hq0
      have hq0val : q0.val = r.val - 1 := by rw [hq0]
      have hq0_ne_last : q0 ≠ runLast m := by
        intro h
        have hv3 := congrArg Fin.val h
        rw [hq0val, show (runLast m).val = m from rfl] at hv3
        omega
      have hq0_ne_plast : q0 ≠ runPLast m := by
        intro h
        have hv3 := congrArg Fin.val h
        rw [hq0val, show (runPLast m).val = m - 1 from rfl] at hv3
        omega
      have hsucc_eq : runSucc m q0 = r := by
        have hle : q0.val + 1 ≤ m := by rw [hq0val]; omega
        rw [runSucc_eq_of_le q0 hle]
        apply Fin.ext
        rw [show (⟨q0.val + 1, by omega⟩ : Fin (m + 1)).val = q0.val + 1 from rfl]
        omega
      have hzero : ∀ q ∈ (Finset.univ : Finset (Fin (m + 1))), q ≠ q0 →
          runStat m q * runTrans m c q r = 0 := by
        intro q _ hq
        have hr_ne0 : r ≠ 0 := by
          intro h
          have hv3 := congrArg Fin.val h
          rw [fin_zero_val] at hv3
          omega
        have hsucc_ne : runSucc m q ≠ r := by
          intro h
          have hle : q.val + 1 ≤ m := by
            by_contra hlt
            rw [Nat.not_le] at hlt
            have hv3 := congrArg Fin.val h
            rw [runSucc_val, min_eq_right (le_of_lt hlt)] at hv3
            omega
          have hqeq : q = q0 := by
            rw [runSucc_eq_of_le q hle] at h
            have hv3 := congrArg Fin.val h
            rw [show (⟨q.val + 1, by omega⟩ : Fin (m + 1)).val = q.val + 1 from rfl] at hv3
            apply Fin.ext
            rw [hq0val]
            omega
          exact hq hqeq
        unfold runTrans
        rw [if_neg hr_ne0, if_neg (Ne.symm hsucc_ne)]
        ring
      rw [Finset.sum_eq_single q0 hzero (by intro h; exact absurd (Finset.mem_univ q0) h)]
      have htrans : runTrans m c q0 r = 1 / 2 := by
        have hr_ne0 : r ≠ 0 := by
          intro h
          have hv3 := congrArg Fin.val h
          rw [fin_zero_val] at hv3
          omega
        unfold runTrans
        rw [if_neg hr_ne0, hsucc_eq, if_pos rfl, runPred_mid hq0_ne_last hq0_ne_plast c]
        norm_num
      rw [htrans, runStat_mid hmid1, runStat_mid hq0_ne_last]
      have hrval : r.val = q0.val + 1 := by rw [hq0val]; omega
      rw [show (1 / 2 : ℝ) ^ (r.val + 1) = (1 / 2 : ℝ) ^ (q0.val + 1) * (1 / 2) by
        rw [hrval, pow_succ]]
      try ring

/-- **`m+1` 态 run 机：行随机 + 显式平稳分布**（题书 §R6 第一类门槛）。 -/
theorem run_machine_stationary {m : ℕ} (hm : 2 ≤ m) (c : ℝ) :
    RowStochastic (runTrans m c) ∧ IsStationary (runTrans m c) (runStat m) := by
  refine ⟨fun q => runTrans_row hm c q, runStat_nonneg hm, runStat_sum hm, ?_⟩
  intro r
  exact runTrans_stationary hm c r

/-! ## 6. 改善的定义与 `m+1` 态门槛的精确值 -/

/-- 二元 Y（边缘 1/2）下学生状态带来的改善（互信息，bit）：
`I(Q;Y) = Σ_q μ_q · (1 − h₂(p_q))`，其中 `μ_q` 是状态分布、`p_q = Pr[Y=1 | q]`。
这是 `I(Q;Y) = H(Y) − H(Y|Q)` 的二元熵分解（`1 − h₂(p)` 即 KL(Bern p ‖ Bern 1/2) 的比特值）。 -/
noncomputable def stateImpr {Q : Type} [Fintype Q] (μ p : Q → ℝ) : ℝ :=
  ∑ q, μ q * (1 - binEntropy (p q))

/-- **R6 第一类门槛的精确值**：`m+1` 态 run 机的平稳改善恰为
`(1/2)^{m-1}(1 − h₂(c)) = 2^{1-m}(1 − h₂(c))`。 -/
theorem r6_improvement_eq {m : ℕ} (hm : 2 ≤ m) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    stateImpr (runStat m) (runPred m c) = (1 / 2 : ℝ) ^ (m - 1) * (1 - binEntropy c) := by
  have hpt : ∀ q : Fin (m + 1), runStat m q * (1 - binEntropy (runPred m c q)) =
      runStat m q * (1 - binEntropy (1 / 2)) +
        runStat m q * (if q = runPLast m then (binEntropy (1 / 2) - binEntropy (1 - c)) else 0) +
          runStat m q * (if q = runLast m then (binEntropy (1 / 2) - binEntropy c) else 0) := by
    intro q
    by_cases h1 : q = runPLast m
    · subst h1
      rw [runPred_plast (by omega)]
      have hne : runPLast m ≠ runLast m := by
        intro h
        have hv2 := congrArg Fin.val h
        rw [show (runPLast m).val = m - 1 from rfl, show (runLast m).val = m from rfl] at hv2
        omega
      rw [if_pos rfl, if_neg hne]
      ring
    · by_cases h2 : q = runLast m
      · subst h2
        rw [runPred_last]
        have hne : runLast m ≠ runPLast m := by
          intro h
          have hv2 := congrArg Fin.val h
          rw [show (runPLast m).val = m - 1 from rfl, show (runLast m).val = m from rfl] at hv2
          omega
        rw [if_neg hne, if_pos rfl]
        ring
      · rw [runPred_mid h2 h1, if_neg h1, if_neg h2]
        ring
  unfold stateImpr
  have hsum : (∑ q : Fin (m + 1), runStat m q * (1 - binEntropy (runPred m c q))) =
      ∑ q : Fin (m + 1), (runStat m q * (1 - binEntropy (1 / 2)) +
        runStat m q * (if q = runPLast m then (binEntropy (1 / 2) - binEntropy (1 - c)) else 0) +
          runStat m q * (if q = runLast m then (binEntropy (1 / 2) - binEntropy c) else 0)) :=
    Finset.sum_congr rfl fun q _ => hpt q
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h0 : (∑ q : Fin (m + 1), runStat m q * (1 - binEntropy (1 / 2))) =
      (1 - binEntropy (1 / 2)) * ∑ q : Fin (m + 1), runStat m q := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hA := runStat_single (m := m) (runPLast m) (binEntropy (1 / 2) - binEntropy (1 - c))
  have hB := runStat_single (m := m) (runLast m) (binEntropy (1 / 2) - binEntropy c)
  rw [h0, hA, hB, binEntropy_half, runStat_sum hm, runStat_plast (by omega), runStat_last,
    binEntropy_symm c]
  have hm1 : (1 / 2 : ℝ) ^ m = (1 / 2 : ℝ) ^ (m - 1) * (1 / 2) := by
    nth_rewrite 1 [show m = (m - 1) + 1 from by omega]
    rw [pow_succ]
  rw [show (1 / 2 : ℝ) ^ (m - 1) = 2 * (1 / 2 : ℝ) ^ m by rw [hm1]; ring]
  ring

/-! ## 7. R6 第一类：`r ≤ m` 态窗口商学生对下一位的改善为 0

均匀窗口下 `m` 位窗口等概率；学生状态由最近 `m` 位决定、每步自更新 ⇒ 读满 `m` 位必复位
⇒（§1 的 `synchronizes_by_card_pred` / §1''）状态与"最老位"无关。最老位正是下一步要复制的位，
故条件于学生状态下一步仍公平，改善为 0。 -/

section WindowStudents

/-- 翻掉窗口的最老位（`0` 号位）。 -/
def flipFirst {m : ℕ} (W : Fin m → Bool) : Fin m → Bool :=
  fun i => if (i : ℕ) = 0 then !(W i) else W i

theorem flipFirst_zero {m : ℕ} {h : 0 < m} (W : Fin m → Bool) :
    flipFirst W ⟨0, h⟩ = !(W ⟨0, h⟩) := by
  simp [flipFirst]

theorem flipFirst_pos {m : ℕ} {i : Fin m} (hi : 1 ≤ (i : ℕ)) (W : Fin m → Bool) :
    flipFirst W i = W i := by
  have hne : (i : ℕ) ≠ 0 := by omega
  simp [flipFirst, hne]

theorem flipFirst_involutive {m : ℕ} (W : Fin m → Bool) :
    flipFirst (flipFirst W) = W := by
  funext i
  by_cases hi : (i : ℕ) = 0
  · simp [flipFirst, hi]
  · simp [flipFirst, hi]

/-- 长 `m` 的 `ofFn` 去掉第一位就是尾函数。 -/
theorem drop_one_ofFn_eq {m : ℕ} (hm : 1 ≤ m) (W : Fin m → Bool) :
    List.drop 1 (List.ofFn W) =
      List.ofFn (fun i : Fin (m - 1) => W ⟨1 + (i : ℕ), by omega⟩) := by
  apply List.ext_getElem
  · rw [List.length_drop, List.length_ofFn, List.length_ofFn]
  · intro i h1 h2
    have h1' : i < m - 1 := by simpa [List.length_drop, List.length_ofFn] using h1
    have h2' : i < m - 1 := by simpa [List.length_drop, List.length_ofFn] using h2
    rw [List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]

/-- 翻掉最老位后 `drop 1` 不变。 -/
theorem drop_one_ofFn_flipFirst {m : ℕ} (hm : 1 ≤ m) (W : Fin m → Bool) :
    List.drop 1 (List.ofFn (flipFirst W)) = List.drop 1 (List.ofFn W) := by
  rw [drop_one_ofFn_eq hm W, drop_one_ofFn_eq hm (flipFirst W), List.ofFn_inj]
  funext i
  have hi : 1 + (i : ℕ) < m := by
    have hlt := i.isLt
    omega
  exact flipFirst_pos (m := m) (i := ⟨1 + (i : ℕ), hi⟩) (by simp) W

/-- 机检版：`r ≤ m` 的窗口商学生读到只在最老位之外不同的两条长 `m` 历史，状态相同。 -/
theorem run_flipFirst {Q : Type} [Fintype Q] [Nonempty Q] (M : Machine Q) {m : ℕ}
    (hreset : ∀ w : List Bool, w.length = m → M.Resets w) (hcard : Fintype.card Q ≤ m)
    (q : Q) (W : Fin m → Bool) :
    M.run q (List.ofFn (flipFirst W)) = M.run q (List.ofFn W) := by
  have hm1 : 1 ≤ m := by
    have hpos : 0 < Fintype.card Q := Fintype.card_pos
    omega
  exact window_state_forgets_copy_source M m hreset hcard q _ _
    (by simp [List.length_ofFn]) (by simp [List.length_ofFn]) (drop_one_ofFn_flipFirst hm1 W)

/-- 最老位的 `±1` 指示。 -/
def winSign {m : ℕ} (W : Fin m → Bool) : ℝ :=
  if h : 0 < m then (if W ⟨0, h⟩ then (1 : ℝ) else -1) else 0

theorem winSign_of_pos {m : ℕ} (hm : 0 < m) (W : Fin m → Bool) :
    winSign W = if W ⟨0, hm⟩ then (1 : ℝ) else -1 := by
  unfold winSign
  rw [dif_pos hm]

theorem winSign_flip {m : ℕ} (hm : 0 < m) (W : Fin m → Bool) :
    winSign (flipFirst W) = -winSign W := by
  rw [winSign_of_pos hm, winSign_of_pos hm, flipFirst_zero (h := hm)]
  cases W ⟨0, hm⟩ <;> simp

/-- 窗口 `W` 下下一位为 1 的条件概率（复制源 = 最老位）。 -/
noncomputable def winSrc {m : ℕ} (η : ℝ) (W : Fin m → Bool) : ℝ :=
  1 / 2 + η * winSign W

/-- 学生状态 `q` 的纤维（取到 `q` 的窗口集）。 -/
noncomputable def winFiber {m : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (f : (Fin m → Bool) → Q) (q : Q) : Finset (Fin m → Bool) :=
  Finset.univ.filter (fun W => f W = q)

theorem winFiber_mem {m : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (f : (Fin m → Bool) → Q) (q : Q) (W : Fin m → Bool) :
    W ∈ winFiber f q ↔ f W = q := by
  simp [winFiber]

/-- 均匀窗口下学生状态 `q` 的质量。 -/
noncomputable def winMass {m : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (f : (Fin m → Bool) → Q) (q : Q) : ℝ :=
  ((winFiber f q).card : ℝ) / 2 ^ m

/-- 条件于学生状态，下一位为 1 的概率（空纤维时取 1/2，该项质量为 0）。 -/
noncomputable def winCond {m : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (η : ℝ) (f : (Fin m → Bool) → Q) (q : Q) : ℝ :=
  if (winFiber f q).card = 0 then 1 / 2
  else (∑ W ∈ winFiber f q, winSrc η W) / ((winFiber f q).card : ℝ)

/-- 纤维上 `winSign` 求和为 0：翻最老位是纤维上的对合且 `winSign` 变号。 -/
theorem sum_winSign_fiber_zero {m : ℕ} (hm : 2 ≤ m) {Q : Type} [Fintype Q] [DecidableEq Q]
    (f : (Fin m → Bool) → Q) (hflip : ∀ W : Fin m → Bool, f (flipFirst W) = f W) (q : Q) :
    (∑ W ∈ winFiber f q, winSign W) = 0 := by
  classical
  have hmem : ∀ W ∈ winFiber f q, flipFirst W ∈ winFiber f q := by
    intro W hW
    rw [winFiber_mem] at hW ⊢
    rw [hflip W]
    exact hW
  have hbij : (∑ W ∈ winFiber f q, winSign (flipFirst W)) =
      ∑ W ∈ winFiber f q, winSign W := by
    refine Finset.sum_bij (fun W _ => flipFirst W) hmem ?_ ?_ ?_
    · intro a _ b _ hab
      have h := congrArg flipFirst hab
      rwa [flipFirst_involutive, flipFirst_involutive] at h
    · intro b hb
      exact ⟨flipFirst b, hmem b hb, flipFirst_involutive b⟩
    · intro a _; rfl
  have hneg : (∑ W ∈ winFiber f q, winSign (flipFirst W)) =
      -∑ W ∈ winFiber f q, winSign W := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun W _ => winSign_flip (by omega) W
  linarith [hbij, hneg]

/-- 纤维上 `winSrc` 的平均恰为 `1/2`。 -/
theorem sum_winSrc_fiber {m : ℕ} (hm : 2 ≤ m) {Q : Type} [Fintype Q] [DecidableEq Q]
    (f : (Fin m → Bool) → Q) (hflip : ∀ W : Fin m → Bool, f (flipFirst W) = f W)
    (η : ℝ) (q : Q) :
    (∑ W ∈ winFiber f q, winSrc η W) = ((winFiber f q).card : ℝ) * (1 / 2) := by
  classical
  have hsign := sum_winSign_fiber_zero hm f hflip q
  have hpt : ∀ W : Fin m → Bool, winSrc η W = (1 / 2 : ℝ) + η * winSign W := fun _ => rfl
  rw [Finset.sum_congr rfl fun W _ => hpt W, Finset.sum_add_distrib]
  rw [show (∑ W ∈ winFiber f q, η * winSign W) = η * ∑ W ∈ winFiber f q, winSign W from
    (Finset.mul_sum _ _ _).symm]
  rw [hsign, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

/-- **R6 第一类（`r ≤ m` 时改善为 0）**：状态是最近 `m` 位窗口的固定函数、每步自更新的
学生（读满 `m` 位必复位、状态数 `r ≤ m`），在均匀窗口下对下一位的改善为 0。 -/
theorem r6_window_students_zero {m : ℕ} (hm : 2 ≤ m) {Q : Type} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] (M : Machine Q) (hreset : ∀ w : List Bool, w.length = m → M.Resets w)
    (hcard : Fintype.card Q ≤ m) (q0 : Q) (η : ℝ) :
    stateImpr (winMass (m := m) (fun W => M.run q0 (List.ofFn W)))
      (winCond (m := m) η (fun W => M.run q0 (List.ofFn W))) = 0 := by
  classical
  set f : (Fin m → Bool) → Q := fun W => M.run q0 (List.ofFn W) with hf
  have hflip : ∀ W : Fin m → Bool, f (flipFirst W) = f W := fun W =>
    run_flipFirst M hreset hcard q0 W
  unfold stateImpr
  apply Finset.sum_eq_zero
  intro q _
  by_cases h0 : (winFiber f q).card = 0
  · have hmass : winMass f q = 0 := by
      rw [winMass, h0]
      simp
    rw [hmass]
    ring
  · have hcond : winCond (m := m) η f q = 1 / 2 := by
      rw [winCond, if_neg h0, sum_winSrc_fiber hm f hflip η q]
      have hcard_ne : ((winFiber f q).card : ℝ) ≠ 0 := by
        exact_mod_cast h0
      field_simp
    rw [hcond, binEntropy_half]
    ring

end WindowStudents

end MathlibEnv.V6R20.Lag
