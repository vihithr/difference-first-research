/-
# MathlibEnv.V6R22.SpecCopies

R22 Spectrum 组：**k 份交错运行的信息差放大**（子命名空间 `MathlibEnv.V6R22.Copies`）。

基础（`Spec40.lean`）：两台 40 态机甲 `stepA0/stepA1`、乙 `stepB0/stepB1`；七位历史
`x : Fin 128` 经 `obs m x` 送入状态；平稳权 `pi m`（`pi q = fiberCard q / 128`）。
固定任务 `Y = X_{H(w)}`（`hTab`）：甲保存 `H(w)` 位，乙不保存。

本文件把 k 份独立副本交错成一台宏机：宏状态 `(q : Fin k → SpecSt M, phase : Fin k)`，
当前输入位送给副本 `phase`，随后 `phase ↦ phase + 1 mod k`；于是每份副本收到独立的公平子序列。
任务族 `Y_i = X^{(i)}_{H(w_i)}`（第 i 份副本的七位历史中滞后 `H(w_i)` 的位），`Y = (Y_1,…,Y_k)`。

主要结论：
* **甲（A）决定**：`taskBit` 由状态决定（`taskBit_obs_A`），故 `Y` 是宏状态的函数
  （`taskA`）；`Y` 在 `Fin k → Fin 2` 上均匀，`H(Y | Q) = 0`、`I(Y; Q) = k` bit。
* **乙（B）完全不知**：给定宏状态，`Y` 在 `Fin k → Fin 2` 上条件均匀：
  每个 `y` 的历史纤维恰占总纤维的 `2^{-k}`（`condTask_uniform_B`、`condProb_uniform_B`），
  故 `H(Y | Q) = k` bit、`I(Y; Q) = 0`。
* **平稳**：`macroPi (q, phase) = (1/k) * ∏_i π(q_i)` 是宏机的平稳分布
  （`macroPi_isStationary`），且等于按历史计数归一化的权重（`macroPi_A_eq` / `macroPi_B_eq`）。
* **强连通**：宏机强连通（`macroStronglyConnected_A`、`macroStronglyConnected_B`；由
  `macroStronglyConnected_of_sync` 经「每个 7 位同步词把每副本送到目标态」的 `7k + r` 交错调度得到）。
* **互信息**：`mutualInfo_jointA = k`、`mutualInfo_jointB = 0`（bit；`taskSet` 对称计数 + 边缘/联合熵计算）。

信息差：同样的宏状态数（`40^k * k`），甲读出 `k` bit，乙读出 `0` bit；`k` 任意，差随 `k` 线性放大。

不使用占位证明或非安全特性。
-/
import Mathlib
import MathlibEnv.Common
import MathlibEnv.V6R22.Spec40

set_option linter.unusedSectionVars false

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R22.Copies

open MathlibEnv.V6R22

variable {k : ℕ} [NeZero k]

/-! ## 一、宏机：k 份交错运行 -/

/-- 相位推进：`phase ↦ phase + 1 mod k`（`finRotate` 即循环移位）。 -/
abbrev nextPhase (p : Fin k) : Fin k := finRotate k p

/-- 宏状态：`k` 个副本状态（`Fin k → SpecSt m`）与下一输入送往的副本 `phase : Fin k`。 -/
abbrev Macro (m : Fin 16 → Fin 8) (k : ℕ) := (Fin k → SpecSt m) × Fin k

/-- 一步宏转移：输入位 `b` 送给 `phase` 副本，相位加一。 -/
def macroStep (m : Fin 16 → Fin 8) (step0 step1 : SpecSt m → SpecSt m)
    (s : Macro m k) (b : Fin 2) : Macro m k :=
  (Function.update s.1 s.2 (if b = 0 then step0 (s.1 s.2) else step1 (s.1 s.2)), nextPhase s.2)

/-- 宏机读入位 0 / 1 的后继。 -/
def macroStep0 (m : Fin 16 → Fin 8) (step0 step1 : SpecSt m → SpecSt m)
    (s : Macro m k) : Macro m k := macroStep m step0 step1 s 0

def macroStep1 (m : Fin 16 → Fin 8) (step0 step1 : SpecSt m → SpecSt m)
    (s : Macro m k) : Macro m k := macroStep m step0 step1 s 1

/-- 甲机 k 份交错的宏机。 -/
abbrev MacroA (k : ℕ) := Macro maskA k
/-- 乙机 k 份交错的宏机。 -/
abbrev MacroB (k : ℕ) := Macro maskB k

/-- 宏机的候选平稳权：相位均匀独立，各副本独立按 `π`。 -/
def macroPi (m : Fin 16 → Fin 8) (π : SpecSt m → ℚ) (s : Macro m k) : ℚ :=
  (1 / (k : ℚ)) * ∏ i : Fin k, π (s.1 i)

/-! ## 二、固定任务族 `Y_i = X^{(i)}_{H(w_i)}` -/

/-- 七位历史 `x` 的最近四位 `w = x % 16`。 -/
def wOf (x : Fin 128) : Fin 16 := ⟨x.val % 16, Nat.mod_lt _ (by norm_num)⟩

/-- 单份副本的任务位：`Y = X_{H(w)}`，即七位历史中滞后 `H(w)` 的位（位下标 `H(w)-1`）。 -/
def taskBit (x : Fin 128) : Fin 2 := bitAt x ((hTab (wOf x)).val - 1)

lemma hTab_values : ∀ w : Fin 16, hTab w = 5 ∨ hTab w = 6 ∨ hTab w = 7 := by decide

lemma wOf_eq (x : Fin 128) : (wOf x).val = x.val % 16 := rfl

/-- 甲机状态的任务位：`H(w)` 在 `maskA w` 内，故读出保存位 `s` 的相应比特。 -/
def taskStateA (q : SpecStA) : Fin 2 :=
  ⟨(q.1.2.val / 2 ^ ((hTab q.1.1).val - 5)) % 2, Nat.mod_lt _ (by norm_num)⟩

/-- 甲机：任务位由七位历史的状态决定（`H(w)` 被 `maskA` 保存）。 -/
theorem taskBit_obs_A : ∀ x : Fin 128, taskBit x = taskStateA (obs maskA x) := by decide

/-- 甲机 `k` 份：任务族 `Y` 作为宏状态的函数。 -/
def taskA (q : Fin k → SpecStA) : Fin k → Fin 2 := fun i => taskStateA (q i)

/-- 甲机：任意历史元组上，任务族 `Y` 等于宏状态（副本分量）的 `taskA`。 -/
theorem taskFamily_obs_A (x : Fin k → Fin 128) :
    (fun i => taskBit (x i)) = taskA (fun i => obs maskA (x i)) := by
  funext i
  exact taskBit_obs_A (x i)

/-! ## 三、乙机：翻转任务位保持状态不变 -/

/-- 翻转历史 `x` 中任务位 `H(w)`（位下标 `H(w)-1 ≥ 4`，不改变最近四位 `w`）。 -/
def flipTask (x : Fin 128) : Fin 128 :=
  ⟨x.val ^^^ 2 ^ ((hTab (wOf x)).val - 1), by
    have hx : x.val < 128 := x.isLt
    have hk : 2 ^ ((hTab (wOf x)).val - 1) < 128 := by
      rcases hTab_values (wOf x) with h | h | h <;> rw [h] <;> norm_num
    exact Nat.xor_lt_two_pow (n := 7) hx hk⟩

lemma hTab_sub_one_ge_four (w : Fin 16) : 4 ≤ (hTab w).val - 1 := by
  rcases hTab_values w with h | h | h <;> rw [h] <;> norm_num

/-- 翻转任务位不改变最近四位 `w`（`2^(H-1)` 在 `mod 16` 下为 0）。 -/
theorem wOf_flipTask (x : Fin 128) : wOf (flipTask x) = wOf x := by
  apply Fin.ext
  show (x.val ^^^ 2 ^ ((hTab (wOf x)).val - 1)) % 16 = x.val % 16
  rw [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.xor_mod_two_pow]
  have hk : 4 ≤ (hTab (wOf x)).val - 1 := hTab_sub_one_ge_four _
  have hdvd : 2 ^ 4 ∣ 2 ^ ((hTab (wOf x)).val - 1) := pow_dvd_pow 2 hk
  rw [Nat.mod_eq_zero_of_dvd hdvd, Nat.xor_zero]

/-- 乙机掩码不保存任务位 `H(w)`：`maskB w` 的位 `H(w)-5` 为 0。 -/
lemma maskB_hTab_zero (w : Fin 16) :
    (maskB w).val &&& 2 ^ ((hTab w).val - 5) = 0 := by
  revert w; decide

/-- 算术：`k ≥ 4` 时 `(x ⊕ 2^k) / 16 = x/16 ⊕ 2^(k-4)`。 -/
lemma xor_div16 (x k : ℕ) (hk : 4 ≤ k) :
    (x ^^^ 2 ^ k) / 16 = x / 16 ^^^ 2 ^ (k - 4) := by
  rw [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.xor_div_two_pow]
  have hdiv : 2 ^ k / 2 ^ 4 = 2 ^ (k - 4) := Nat.pow_div hk (by norm_num)
  rw [hdiv]

/-- 翻转任务位不改变乙机状态（`H(w)` 位未被 `maskB w` 保存）。 -/
theorem obs_flipTask_B (x : Fin 128) : obs maskB (flipTask x) = obs maskB x := by
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    exact congrArg Fin.val (wOf_flipTask x)
  · apply Fin.ext
    change ((flipTask x).val / 16) &&& (maskB (wOf (flipTask x))).val
        = (x.val / 16) &&& (maskB (wOf x)).val
    rw [wOf_flipTask x]
    have hk : 4 ≤ (hTab (wOf x)).val - 1 := hTab_sub_one_ge_four _
    have hk4 : (hTab (wOf x)).val - 1 - 4 = (hTab (wOf x)).val - 5 := by
      rcases hTab_values (wOf x) with h | h | h <;> rw [h] <;> norm_num
    show ((x.val ^^^ 2 ^ ((hTab (wOf x)).val - 1)) / 16) &&& (maskB (wOf x)).val
        = (x.val / 16) &&& (maskB (wOf x)).val
    rw [xor_div16 x _ hk, hk4, Nat.and_xor_distrib_right, Nat.and_comm (2 ^ ((hTab (wOf x)).val - 5)),
      maskB_hTab_zero (wOf x), Nat.xor_zero]

/-- `flipTask` 是对合。 -/
theorem flipTask_invol (x : Fin 128) : flipTask (flipTask x) = x := by
  apply Fin.ext
  show (flipTask x).val ^^^ 2 ^ ((hTab (wOf (flipTask x))).val - 1) = x.val
  rw [wOf_flipTask x]
  show (x.val ^^^ 2 ^ ((hTab (wOf x)).val - 1)) ^^^ 2 ^ ((hTab (wOf x)).val - 1) = x.val
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- 翻转任务位把任务位取反。 -/
theorem taskBit_flipTask (x : Fin 128) :
    (taskBit (flipTask x)).val = 1 - (taskBit x).val := by
  have hw : wOf (flipTask x) = wOf x := wOf_flipTask x
  show ((flipTask x).val / 2 ^ ((hTab (wOf (flipTask x))).val - 1)) % 2
      = 1 - (x.val / 2 ^ ((hTab (wOf x)).val - 1)) % 2
  rw [hw]
  set j : ℕ := (hTab (wOf x)).val - 1 with hj
  have hk : 4 ≤ j := hTab_sub_one_ge_four _
  show (((x.val ^^^ 2 ^ j) / 2 ^ j) % 2) = 1 - (x.val / 2 ^ j) % 2
  rw [Nat.xor_div_two_pow]
  have hdiv : 2 ^ j / 2 ^ j = 1 := Nat.div_self (Nat.two_pow_pos j)
  rw [hdiv]
  -- (a ⊕ 1) % 2 = 1 - a % 2
  have h2 : (x.val / 2 ^ j ^^^ 1) % 2 = ((x.val / 2 ^ j) % 2) ^^^ 1 := by
    rw [show (2 : ℕ) = 2 ^ 1 by norm_num, Nat.xor_mod_two_pow]
  rw [h2]
  have hlt : (x.val / 2 ^ j) % 2 = 0 ∨ (x.val / 2 ^ j) % 2 = 1 := by omega
  rcases hlt with h | h
  · rw [h]; decide
  · rw [h]; decide

/-! ## 四、乙机单份纤维：翻转配对，任务位各占一半 -/

/-- 乙机状态 `q` 的七位历史纤维。 -/
def fiberB (q : SpecStB) : Finset (Fin 128) :=
  Finset.univ.filter (fun x => obs maskB x = q)

lemma fiberB_card (q : SpecStB) : (fiberB q).card = fiberCard maskB q := rfl

lemma fiberB_nonempty (q : SpecStB) : (fiberB q).Nonempty := by
  refine ⟨fetchHist maskB q, ?_⟩
  simp only [fiberB, Finset.mem_filter, Finset.mem_univ, true_and]
  exact obs_fetch maskB q

lemma flipTask_mem_fiberB {q : SpecStB} {x : Fin 128} (hx : x ∈ fiberB q) :
    flipTask x ∈ fiberB q := by
  simp only [fiberB, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  rw [obs_flipTask_B, hx]

/-- 乙机状态 `q` 的纤维中任务位等于 `y` 的历史。 -/
def fiberBY (q : SpecStB) (y : Fin 2) : Finset (Fin 128) :=
  (fiberB q).filter (fun x => taskBit x = y)

lemma fiberBY_disjoint (q : SpecStB) : Disjoint (fiberBY q 0) (fiberBY q 1) := by
  rw [Finset.disjoint_left]
  intro x hx0 hx1
  simp only [fiberBY, Finset.mem_filter] at hx0 hx1
  exact absurd (hx0.2.symm.trans hx1.2) (by decide)

lemma fiberBY_union (q : SpecStB) : fiberBY q 0 ∪ fiberBY q 1 = fiberB q := by
  ext x
  simp only [fiberBY, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro hx
    have hlt : (taskBit x).val = 0 ∨ (taskBit x).val = 1 := by
      have := (taskBit x).isLt; omega
    rcases hlt with h | h
    · left
      exact ⟨hx, Fin.ext h⟩
    · right
      exact ⟨hx, Fin.ext h⟩

/-- 翻转给出 `fiberBY q 0` 与 `fiberBY q 1` 之间的双射。 -/
lemma fiberBY_card_eq (q : SpecStB) : (fiberBY q 0).card = (fiberBY q 1).card := by
  refine Finset.card_bij (fun x _ => flipTask x) ?_ ?_ ?_
  · intro x hx
    simp only [fiberBY, Finset.mem_filter] at hx ⊢
    refine ⟨flipTask_mem_fiberB hx.1, ?_⟩
    apply Fin.ext
    rw [taskBit_flipTask, hx.2]
    norm_num
  · intro x1 _ x2 _ h
    have := congrArg flipTask h
    rwa [flipTask_invol, flipTask_invol] at this
  · intro y hy
    refine ⟨flipTask y, ?_, flipTask_invol y⟩
    simp only [fiberBY, Finset.mem_filter] at hy ⊢
    refine ⟨flipTask_mem_fiberB hy.1, ?_⟩
    apply Fin.ext
    rw [taskBit_flipTask, hy.2]
    norm_num

/-- 单份纤维中任一任务值恰占一半：`2 * |fiberBY q y| = |fiberB q|`。 -/
lemma fiberBY_card_half (q : SpecStB) (y : Fin 2) :
    2 * (fiberBY q y).card = (fiberB q).card := by
  rw [← fiberBY_union q, Finset.card_union_of_disjoint (fiberBY_disjoint q)]
  have heq := fiberBY_card_eq q
  have hy : y = 0 ∨ y = 1 := by
    have hlt := y.isLt
    have hv : y.val = 0 ∨ y.val = 1 := by omega
    rcases hv with h | h
    · left; exact Fin.ext h
    · right; exact Fin.ext h
  rcases hy with rfl | rfl <;> omega

lemma fiberBY_nonempty (q : SpecStB) (y : Fin 2) : (fiberBY q y).Nonempty := by
  obtain ⟨x, hx⟩ := fiberB_nonempty q
  by_cases h : taskBit x = y
  · exact ⟨x, by simp only [fiberBY, Finset.mem_filter]; exact ⟨hx, h⟩⟩
  · refine ⟨flipTask x, ?_⟩
    simp only [fiberBY, Finset.mem_filter]
    refine ⟨flipTask_mem_fiberB hx, ?_⟩
    apply Fin.ext
    rw [taskBit_flipTask]
    have hxlt := (taskBit x).isLt
    have hylt := y.isLt
    have hne : (taskBit x).val ≠ y.val := fun hh => h (Fin.ext hh)
    omega

/-! ## 五、k 份副本的纤维计数与条件均匀 -/

/-- `k` 份副本的七位历史元组。 -/
abbrev Hist (k : ℕ) := Fin k → Fin 128

/-- 乙机 `k` 份副本在宏状态分量 `q` 下的历史纤维（各副本纤维的笛卡尔积）。 -/
def histFiberB (q : Fin k → SpecStB) : Finset (Hist k) :=
  Fintype.piFinset (fun i => fiberB (q i))

/-- 乙机 `k` 份副本在宏状态分量 `q` 且任务族取 `y` 下的历史纤维。 -/
def histFiberBY (q : Fin k → SpecStB) (y : Fin k → Fin 2) : Finset (Hist k) :=
  Fintype.piFinset (fun i => fiberBY (q i) (y i))

lemma histFiberB_card (q : Fin k → SpecStB) :
    (histFiberB q).card = ∏ i : Fin k, (fiberB (q i)).card :=
  Fintype.card_piFinset _

lemma histFiberBY_card (q : Fin k → SpecStB) (y : Fin k → Fin 2) :
    (histFiberBY q y).card = ∏ i : Fin k, (fiberBY (q i) (y i)).card :=
  Fintype.card_piFinset _

lemma histFiberB_nonempty (q : Fin k → SpecStB) : (histFiberB q).Nonempty := by
  rw [histFiberB, Fintype.piFinset_nonempty]
  exact fun i => fiberB_nonempty (q i)

lemma histFiberBY_nonempty (q : Fin k → SpecStB) (y : Fin k → Fin 2) :
    (histFiberBY q y).Nonempty := by
  rw [histFiberBY, Fintype.piFinset_nonempty]
  exact fun i => fiberBY_nonempty (q i) (y i)

/-- 关键计数：每个任务值 `y` 的历史纤维大小乘以 `2^k` 等于总纤维大小。 -/
theorem histFiberBY_mul (q : Fin k → SpecStB) (y : Fin k → Fin 2) :
    (histFiberBY q y).card * 2 ^ k = (histFiberB q).card := by
  rw [histFiberBY_card, histFiberB_card]
  have h2 : (2 : ℕ) ^ k = ∏ _i : Fin k, 2 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h2, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_comm]
  exact fiberBY_card_half (q i) (y i)

/-- **条件均匀（计数形式）**：给定宏状态，任务族 `Y` 的每个值恰占 `2^{-k}`。 -/
theorem condTask_uniform_B (q : Fin k → SpecStB) (y : Fin k → Fin 2) :
    ((histFiberBY q y).card : ℚ) / ((histFiberB q).card : ℚ) = 1 / (2 : ℚ) ^ k := by
  have hmul := histFiberBY_mul q y
  have hpos : (0 : ℕ) < (histFiberBY q y).card := Finset.card_pos.mpr (histFiberBY_nonempty q y)
  have htotal : ((histFiberB q).card : ℚ) = ((histFiberBY q y).card : ℚ) * 2 ^ k := by
    exact_mod_cast hmul.symm
  have hne : ((histFiberBY q y).card : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [htotal]
  have h2 : ((2 : ℚ) ^ k) ≠ 0 := by positivity
  field_simp

/-! ## 六、宏机的平稳律 -/

/-- 通用一步：把 `step` 作用于 `phase` 副本，相位加一。 -/
def macroStepWith (m : Fin 16 → Fin 8) (step : SpecSt m → SpecSt m)
    (s : Macro m k) : Macro m k :=
  (Function.update s.1 s.2 (step (s.1 s.2)), nextPhase s.2)

lemma macroStep0_eq (m : Fin 16 → Fin 8) (step0 step1 : SpecSt m → SpecSt m) :
    macroStep0 (k := k) m step0 step1 = macroStepWith (k := k) m step0 := by
  funext s
  simp [macroStep0, macroStepWith, macroStep]

lemma macroStep1_eq (m : Fin 16 → Fin 8) (step0 step1 : SpecSt m → SpecSt m) :
    macroStep1 (k := k) m step0 step1 = macroStepWith (k := k) m step1 := by
  funext s
  simp [macroStep1, macroStepWith, macroStep]

/-- 更新一个坐标后乘积分解。 -/
lemma prod_update (m : Fin 16 → Fin 8) (π : SpecSt m → ℚ) (q : Fin k → SpecSt m)
    (ph : Fin k) (v : SpecSt m) :
    (∏ i : Fin k, π (Function.update q ph v i))
      = π v * ∏ i ∈ Finset.univ.erase ph, π (q i) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun i => π (Function.update q ph v i)) (Finset.mem_univ ph)]
  rw [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

lemma update_update (q : Fin k → SpecSt m) (ph : Fin k) (v w : SpecSt m) :
    Function.update (Function.update q ph v) ph w = Function.update q ph w := by
  funext i
  by_cases hi : i = ph
  · subst hi; simp
  · simp [Function.update_of_ne hi]

/-- 对“恰好更新坐标 `ph` 后到达 `q`”的历史求和，化为对旧值 `x` 的求和。 -/
lemma sum_step_fiber (m : Fin 16 → Fin 8) (step : SpecSt m → SpecSt m) (π : SpecSt m → ℚ)
    (q : Fin k → SpecSt m) (ph : Fin k) :
    (∑ r : Fin k → SpecSt m,
        (if Function.update r ph (step (r ph)) = q then (1 : ℚ) else 0) * ∏ i : Fin k, π (r i))
      = (∑ x : SpecSt m, if step x = q ph then π x else 0) *
        ∏ i ∈ Finset.univ.erase ph, π (q i) := by
  have hfilt : (∑ r : Fin k → SpecSt m,
        (if Function.update r ph (step (r ph)) = q then (1 : ℚ) else 0) * ∏ i : Fin k, π (r i))
      = ∑ r ∈ Finset.univ.filter (fun r : Fin k → SpecSt m =>
            Function.update r ph (step (r ph)) = q), ∏ i : Fin k, π (r i) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    split_ifs <;> simp
  rw [hfilt]
  have hbij : (∑ r ∈ Finset.univ.filter (fun r : Fin k → SpecSt m =>
        Function.update r ph (step (r ph)) = q), ∏ i : Fin k, π (r i))
      = ∑ x ∈ Finset.univ.filter (fun x : SpecSt m => step x = q ph),
          ∏ i : Fin k, π (Function.update q ph x i) := by
    refine Finset.sum_bij (fun r _ => r ph) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      have := congrFun hr ph
      simpa [Function.update_self] using this
    · intro r1 hr1 r2 hr2 h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
      funext i
      by_cases hi : i = ph
      · subst hi; exact h
      · rw [← Function.update_of_ne hi (step (r1 ph)) r1, hr1,
            ← Function.update_of_ne hi (step (r2 ph)) r2, hr2]
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨Function.update q ph x, ?_, by simp [Function.update_self]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Function.update_self, update_update, hx]
      exact Function.update_eq_self ph q
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hr' : r = Function.update q ph (r ph) := by
        funext i
        by_cases hi : i = ph
        · subst hi; simp
        · rw [Function.update_of_ne hi]
          have := congrFun hr i
          rw [Function.update_of_ne hi] at this
          exact this
      conv_lhs => rw [hr']
  rw [hbij]
  rw [Finset.sum_congr rfl (fun x _ => prod_update m π q ph x)]
  rw [← Finset.sum_mul]
  congr 1
  rw [Finset.sum_filter]

/-- **宏机平稳律**：若 `π` 是单副本 `step0/step1` 的平稳分布，则
`macroPi (q, phase) = (1/k) * ∏_i π(q_i)` 是宏机的平稳分布。 -/
theorem macroPi_isStationary {m : Fin 16 → Fin 8} {step0 step1 : SpecSt m → SpecSt m}
    {π : SpecSt m → ℚ} (hstat : QIsStationary step0 step1 π) :
    QIsStationary (macroStep0 (k := k) m step0 step1) (macroStep1 (k := k) m step0 step1)
      (macroPi (k := k) m π) := by
  intro t
  obtain ⟨q, ph'⟩ := t
  set ph : Fin k := (finRotate k).symm ph' with hph
  have hnext : nextPhase ph = ph' := by
    rw [hph]
    exact (finRotate k).apply_symm_apply ph'
  have hnext_inj : Function.Injective (fun p : Fin k => nextPhase (k := k) p) := by
    intro a b h
    exact (finRotate k).injective h
  have hstep : ∀ (step : SpecSt m → SpecSt m),
      (∑ p : Macro m k, macroPi m π p * (if macroStepWith m step p = (q, ph') then 1 else 0))
        = (1 / (k : ℚ)) * ((∑ x : SpecSt m, if step x = q ph then π x else 0) *
            ∏ i ∈ Finset.univ.erase ph, π (q i)) := by
    intro step
    rw [show (∑ p : Macro m k, macroPi m π p *
          (if macroStepWith m step p = (q, ph') then 1 else 0))
        = ∑ ph0 : Fin k, ∑ r : Fin k → SpecSt m,
            macroPi m π (r, ph0) * (if macroStepWith m step (r, ph0) = (q, ph') then 1 else 0) from
          Fintype.sum_prod_type_right _]
    rw [Finset.sum_eq_single ph]
    · have hinner : ∀ r : Fin k → SpecSt m,
          (if macroStepWith m step (r, ph) = (q, ph') then (1 : ℚ) else 0)
            = (if Function.update r ph (step (r ph)) = q then 1 else 0) := by
        intro r
        by_cases h : Function.update r ph (step (r ph)) = q
        · have h' : macroStepWith m step (r, ph) = (q, ph') := by
            apply Prod.ext
            · simpa [macroStepWith, hnext] using h
            · simp [macroStepWith, hnext]
          simp [h, h']
        · have h' : macroStepWith m step (r, ph) ≠ (q, ph') := by
            intro hh
            apply h
            have := congrArg Prod.fst hh
            simpa [macroStepWith, hnext] using this
          simp [h, h']
      simp only [hinner, macroPi]
      have hring : ∀ r : Fin k → SpecSt m,
          (1 / (k : ℚ) * ∏ i : Fin k, π (r i)) *
              (if Function.update r ph (step (r ph)) = q then (1 : ℚ) else 0)
            = (1 / (k : ℚ)) * ((if Function.update r ph (step (r ph)) = q then (1 : ℚ) else 0) *
                ∏ i : Fin k, π (r i)) := by
        intro r; ring
      rw [Finset.sum_congr rfl (fun r _ => hring r)]
      rw [← Finset.mul_sum]
      congr 1
      exact sum_step_fiber m step π q ph
    · intro ph0 _ hph0
      apply Finset.sum_eq_zero
      intro r _
      have hne : nextPhase ph0 ≠ ph' := by
        intro hh
        apply hph0
        apply hnext_inj
        show nextPhase ph0 = nextPhase ph
        rw [hh, hnext]
      have hne' : macroStepWith m step (r, ph0) ≠ (q, ph') := by
        intro hh
        exact hne (congrArg Prod.snd hh)
      simp [hne']
    · intro h
      exact absurd (Finset.mem_univ ph) h
  have hstat' := hstat (q ph)
  have hA : ∀ (step : SpecSt m → SpecSt m),
      (∑ x : SpecSt m, if step x = q ph then π x else 0)
        = ∑ x : SpecSt m, π x * (if step x = q ph then 1 else 0) := by
    intro step
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> simp
  rw [macroStep0_eq, macroStep1_eq, hstep step0, hstep step1, hA step0, hA step1]
  have hE : (∏ i : Fin k, π (q i)) = π (q ph) * ∏ i ∈ Finset.univ.erase ph, π (q i) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => π (q i)) (Finset.mem_univ ph)]
  rw [macroPi, hE]
  rw [← hstat']
  ring

/-! ## 七、宏状态计数：平稳权 = 历史纤维 / (k · 128^k) -/

/-- 甲机状态 `q` 的七位历史纤维。 -/
def fiberA (q : SpecStA) : Finset (Fin 128) :=
  Finset.univ.filter (fun x => obs maskA x = q)

lemma fiberA_card (q : SpecStA) : (fiberA q).card = fiberCard maskA q := rfl

lemma fiberA_nonempty (q : SpecStA) : (fiberA q).Nonempty := by
  refine ⟨fetchHist maskA q, ?_⟩
  simp only [fiberA, Finset.mem_filter, Finset.mem_univ, true_and]
  exact obs_fetch maskA q

/-- 甲机 `k` 份副本在宏状态分量 `q` 下的历史纤维。 -/
def histFiberA (q : Fin k → SpecStA) : Finset (Hist k) :=
  Fintype.piFinset (fun i => fiberA (q i))

lemma histFiberA_card (q : Fin k → SpecStA) :
    (histFiberA q).card = ∏ i : Fin k, (fiberA (q i)).card :=
  Fintype.card_piFinset _

lemma histFiberA_nonempty (q : Fin k → SpecStA) : (histFiberA q).Nonempty := by
  rw [histFiberA, Fintype.piFinset_nonempty]
  exact fun i => fiberA_nonempty (q i)

/-- `k` 份历史按状态纤维划分：`∑_q |histFiberA q| = 128^k`。 -/
lemma sum_histFiberA_card :
    (∑ q : Fin k → SpecStA, (histFiberA q).card) = 128 ^ k := by
  have h := Finset.card_eq_sum_card_fiberwise
      (f := fun x : Hist k => fun i : Fin k => obs maskA (x i))
      (s := (Finset.univ : Finset (Hist k))) (t := Finset.univ)
      (H := by intro x _; exact Finset.mem_univ _)
  have hfib : ∀ q : Fin k → SpecStA,
      (Finset.univ.filter (fun x : Hist k => (fun i : Fin k => obs maskA (x i)) = q)).card
        = (histFiberA q).card := by
    intro q
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, histFiberA, fiberA,
      Fintype.mem_piFinset, funext_iff]
  have hcard : (Finset.univ : Finset (Hist k)).card = 128 ^ k := by
    rw [Finset.card_univ, Fintype.card_fun]
    simp [Fintype.card_fin]
  rw [← hcard, h]
  apply Finset.sum_congr rfl
  intro q _
  exact (hfib q).symm

/-- `k` 份历史按乙机状态纤维划分：`∑_q |histFiberB q| = 128^k`。 -/
lemma sum_histFiberB_card :
    (∑ q : Fin k → SpecStB, (histFiberB q).card) = 128 ^ k := by
  have h := Finset.card_eq_sum_card_fiberwise
      (f := fun x : Hist k => fun i : Fin k => obs maskB (x i))
      (s := (Finset.univ : Finset (Hist k))) (t := Finset.univ)
      (H := by intro x _; exact Finset.mem_univ _)
  have hfib : ∀ q : Fin k → SpecStB,
      (Finset.univ.filter (fun x : Hist k => (fun i : Fin k => obs maskB (x i)) = q)).card
        = (histFiberB q).card := by
    intro q
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, histFiberB, fiberB,
      Fintype.mem_piFinset, funext_iff]
  have hcard : (Finset.univ : Finset (Hist k)).card = 128 ^ k := by
    rw [Finset.card_univ, Fintype.card_fun]
    simp [Fintype.card_fin]
  rw [← hcard, h]
  apply Finset.sum_congr rfl
  intro q _
  exact (hfib q).symm

/-- 乙机历史的 `Y` 值划分：`∑_y |histFiberBY q y| = |histFiberB q|`。 -/
lemma sum_histFiberBY_card (q : Fin k → SpecStB) :
    (∑ y : Fin k → Fin 2, (histFiberBY q y).card) = (histFiberB q).card := by
  have h := Finset.card_eq_sum_card_fiberwise
      (f := fun x : Hist k => fun i : Fin k => taskBit (x i))
      (s := histFiberB q) (t := Finset.univ) (H := by intro x _; exact Finset.mem_univ _)
  have hfib : ∀ y : Fin k → Fin 2,
      ((histFiberB q).filter (fun x : Hist k => (fun i : Fin k => taskBit (x i)) = y)).card
        = (histFiberBY q y).card := by
    intro y
    congr 1
    ext x
    simp only [Finset.mem_filter, histFiberB, histFiberBY, fiberBY, fiberB,
      Fintype.mem_piFinset, funext_iff]
    constructor
    · rintro ⟨hx, hy⟩ i
      exact ⟨hx i, hy i⟩
    · intro h
      exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  rw [h]
  apply Finset.sum_congr rfl
  intro y _
  exact (hfib y).symm

/-- 甲机宏平稳权 = 历史纤维计数 / (`k · 128^k`)。 -/
theorem macroPi_A_eq (q : Fin k → SpecStA) (ph : Fin k) :
    macroPi maskA piA (q, ph) = ((histFiberA q).card : ℚ) / ((k : ℚ) * 128 ^ k) := by
  rw [macroPi, histFiberA_card]
  have hpi : ∀ i : Fin k, piA (q i) = ((fiberA (q i)).card : ℚ) / 128 := by
    intro i
    rw [fiberA_card]
    exact spec40_pi_eq_fiber_A (q i)
  simp only [hpi]
  rw [Finset.prod_div_distrib]
  have hc : (∏ _i : Fin k, (128 : ℚ)) = 128 ^ k := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hc]
  rw [Nat.cast_prod]
  have hk : (k : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne k
  have h128 : (128 : ℚ) ^ k ≠ 0 := by positivity
  field_simp

/-- 乙机宏平稳权 = 历史纤维计数 / (`k · 128^k`)。 -/
theorem macroPi_B_eq (q : Fin k → SpecStB) (ph : Fin k) :
    macroPi maskB piB (q, ph) = ((histFiberB q).card : ℚ) / ((k : ℚ) * 128 ^ k) := by
  rw [macroPi, histFiberB_card]
  have hpi : ∀ i : Fin k, piB (q i) = ((fiberB (q i)).card : ℚ) / 128 := by
    intro i
    rw [fiberB_card]
    exact spec40_pi_eq_fiber_B (q i)
  simp only [hpi]
  rw [Finset.prod_div_distrib]
  have hc : (∏ _i : Fin k, (128 : ℚ)) = 128 ^ k := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hc]
  rw [Nat.cast_prod]
  have hk : (k : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne k
  have h128 : (128 : ℚ) ^ k ≠ 0 := by positivity
  field_simp

/-- **甲机平稳律**（具体宏机）。 -/
theorem macroA_stationary :
    QIsStationary (macroStep0 (k := k) maskA stepA0 stepA1)
      (macroStep1 (k := k) maskA stepA0 stepA1) (macroPi (k := k) maskA piA) :=
  macroPi_isStationary spec40_stationary_A

/-- **乙机平稳律**（具体宏机）。 -/
theorem macroB_stationary :
    QIsStationary (macroStep0 (k := k) maskB stepB0 stepB1)
      (macroStep1 (k := k) maskB stepB0 stepB1) (macroPi (k := k) maskB piB) :=
  macroPi_isStationary spec40_stationary_B

/-! ## 八、联合分布、条件均匀与熵 -/

lemma k_cast_pos (k : ℕ) [NeZero k] : (0 : ℝ) < (k : ℝ) := by
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)

lemma k_cast_ne_zero (k : ℕ) [NeZero k] : (k : ℝ) ≠ 0 :=
  ne_of_gt (k_cast_pos k)

lemma arithD_ne_zero (k : ℕ) [NeZero k] : ((k : ℝ) * 128 ^ k) ≠ 0 := by
  have hk : (0 : ℝ) < (k : ℝ) := k_cast_pos k
  positivity

/-- 甲机 `k` 份：任务族 `Y` 与宏状态（含相位）的联合分布。 -/
noncomputable def jointA (s : MacroA k) (y : Fin k → Fin 2) : ℝ :=
  if y = taskA s.1 then ((histFiberA s.1).card : ℝ) / ((k : ℝ) * 128 ^ k) else 0

/-- 乙机 `k` 份：任务族 `Y` 与宏状态（含相位）的联合分布（按历史计数）。 -/
noncomputable def jointB (s : MacroB k) (y : Fin k → Fin 2) : ℝ :=
  ((histFiberBY s.1 y).card : ℝ) / ((k : ℝ) * 128 ^ k)

lemma margX_jointA (q : Fin k → SpecStA) (ph : Fin k) :
    MathlibEnv.margX jointA (q, ph) = ((histFiberA q).card : ℝ) / ((k : ℝ) * 128 ^ k) := by
  rw [MathlibEnv.margX]
  rw [Finset.sum_eq_single (taskA q)]
  · simp [jointA]
  · intro y _ hy
    simp [jointA, hy]
  · intro h
    exact absurd (Finset.mem_univ (taskA q)) h

lemma margX_jointB (q : Fin k → SpecStB) (ph : Fin k) :
    MathlibEnv.margX jointB (q, ph) = ((histFiberB q).card : ℝ) / ((k : ℝ) * 128 ^ k) := by
  rw [MathlibEnv.margX]
  simp only [jointB]
  rw [← Finset.sum_div]
  congr 1
  rw [← Nat.cast_sum, sum_histFiberBY_card]

/-- 乙机：宏状态边缘分布总和为 1。 -/
lemma sum_margX_jointB : (∑ s : MacroB k, MathlibEnv.margX jointB s) = 1 := by
  rw [show (∑ s : MacroB k, MathlibEnv.margX jointB s)
      = ∑ q : Fin k → SpecStB, ∑ ph : Fin k, MathlibEnv.margX jointB (q, ph) from
        Fintype.sum_prod_type _]
  calc (∑ q : Fin k → SpecStB, ∑ ph : Fin k, MathlibEnv.margX jointB (q, ph))
      = ∑ q : Fin k → SpecStB,
          (k : ℝ) * (((histFiberB q).card : ℝ) / ((k : ℝ) * 128 ^ k)) := by
        apply Finset.sum_congr rfl
        intro q _
        rw [Finset.sum_congr rfl (fun ph _ => margX_jointB q ph)]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ q : Fin k → SpecStB,
          ((k : ℝ) / ((k : ℝ) * 128 ^ k)) * ((histFiberB q).card : ℝ) := by
        apply Finset.sum_congr rfl
        intro q _
        ring
    _ = ((k : ℝ) / ((k : ℝ) * 128 ^ k)) *
          ∑ q : Fin k → SpecStB, ((histFiberB q).card : ℝ) := by
        rw [Finset.mul_sum]
    _ = 1 := by
        have hsumB : (∑ q : Fin k → SpecStB, ((histFiberB q).card : ℝ)) = (128 : ℝ) ^ k := by
          rw [← Nat.cast_sum, sum_histFiberB_card, Nat.cast_pow]
          norm_num
        rw [hsumB]
        have hk : (k : ℝ) ≠ 0 := k_cast_ne_zero k
        have h128 : (128 : ℝ) ^ k ≠ 0 := by positivity
        field_simp

/-- 乙机：`Y` 的每个值在给定状态后恰占 `2^{-k}`（概率形式）。 -/
theorem condProb_uniform_B (q : Fin k → SpecStB) (ph : Fin k) (y : Fin k → Fin 2) :
    jointB (q, ph) y / MathlibEnv.margX jointB (q, ph) = 1 / (2 : ℝ) ^ k := by
  have h1 : jointB (q, ph) y / MathlibEnv.margX jointB (q, ph)
      = ((histFiberBY q y).card : ℝ) / ((histFiberB q).card : ℝ) := by
    rw [jointB, margX_jointB]
    have hD : ((k : ℝ) * 128 ^ k) ≠ 0 := arithD_ne_zero k
    have hB : ((histFiberB q).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr (histFiberB_nonempty q)).ne'
    have hk : (k : ℝ) ≠ 0 := k_cast_ne_zero k
    have h128 : (128 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
  rw [h1]
  have hq := condTask_uniform_B q y
  have hq' := congrArg (fun x : ℚ => (x : ℝ)) hq
  push_cast at hq'
  exact hq'

/-- 甲机：给定状态，`Y = taskA q` 的概率为 1，其余为 0。 -/
theorem condProb_det_A (q : Fin k → SpecStA) (ph : Fin k) (y : Fin k → Fin 2) :
    jointA (q, ph) y / MathlibEnv.margX jointA (q, ph) = if y = taskA q then 1 else 0 := by
  have hD : ((k : ℝ) * 128 ^ k) ≠ 0 := arithD_ne_zero k
  have hc : ((histFiberA q).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (histFiberA_nonempty q)).ne'
  by_cases h : y = taskA q
  · rw [if_pos h]
    have hjy : jointA (q, ph) y = ((histFiberA q).card : ℝ) / ((k : ℝ) * 128 ^ k) := by
      simp [jointA, h]
    have hmarg : MathlibEnv.margX jointA (q, ph)
        = ((histFiberA q).card : ℝ) / ((k : ℝ) * 128 ^ k) := margX_jointA q ph
    rw [hjy, hmarg]
    exact div_self (div_ne_zero hc hD)
  · rw [if_neg h]
    have hjy : jointA (q, ph) y = 0 := by simp [jointA, h]
    rw [hjy]
    simp

/-- 对数：`logb 2 (2^{-k}) = -k`。 -/
lemma logb_two_inv_pow (k : ℕ) : Real.logb 2 (1 / (2 : ℝ) ^ k) = -(k : ℝ) := by
  rw [one_div, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  ring

/-- 对数：`logb 2 ((2^k)⁻¹) = -k`。 -/
lemma logb_two_inv_pow' (k : ℕ) : Real.logb 2 (((2 : ℝ) ^ k)⁻¹) = -(k : ℝ) := by
  rw [← one_div, logb_two_inv_pow]

/-- **甲机条件熵**：`H(Y | Q) = 0`。 -/
theorem condEntropy_jointA :
    MathlibEnv.condEntropy (ι := MacroA k) (κ := Fin k → Fin 2) jointA = 0 := by
  unfold MathlibEnv.condEntropy
  have hzero : ∀ s : MacroA k,
      (∑ y : Fin k → Fin 2,
        jointA s y * Real.logb 2 (jointA s y / (∑ y', jointA s y'))) = 0 := by
    intro s
    obtain ⟨q, ph⟩ := s
    have hD : ((k : ℝ) * 128 ^ k) ≠ 0 := arithD_ne_zero k
    have hc : ((histFiberA q).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr (histFiberA_nonempty q)).ne'
    have hsum : (∑ y' : Fin k → Fin 2, jointA (q, ph) y')
        = MathlibEnv.margX jointA (q, ph) := rfl
    rw [hsum]
    apply Finset.sum_eq_zero
    intro y _
    by_cases h : y = taskA q
    · have hjy : jointA (q, ph) y
          = ((histFiberA q).card : ℝ) / ((k : ℝ) * 128 ^ k) := by simp [jointA, h]
      have hmarg : MathlibEnv.margX jointA (q, ph)
          = ((histFiberA q).card : ℝ) / ((k : ℝ) * 128 ^ k) := margX_jointA q ph
      rw [hjy, hmarg]
      have hr : (((histFiberA q).card : ℝ) / ((k : ℝ) * 128 ^ k)) /
          (((histFiberA q).card : ℝ) / ((k : ℝ) * 128 ^ k)) = 1 :=
        div_self (div_ne_zero hc hD)
      rw [hr, Real.logb_one, mul_zero]
    · have hjy : jointA (q, ph) y = 0 := by simp [jointA, h]
      simp [hjy]
  rw [Finset.sum_eq_zero (fun s _ => hzero s), neg_zero]

/-- **乙机条件熵**：`H(Y | Q) = k` bit。 -/
theorem condEntropy_jointB :
    MathlibEnv.condEntropy (ι := MacroB k) (κ := Fin k → Fin 2) jointB = (k : ℝ) := by
  unfold MathlibEnv.condEntropy
  have hinner : ∀ s : MacroB k,
      (∑ y : Fin k → Fin 2,
        jointB s y * Real.logb 2 (jointB s y / (∑ y', jointB s y')))
        = -(k : ℝ) * MathlibEnv.margX jointB s := by
    intro s
    obtain ⟨q, ph⟩ := s
    have hmarg : (∑ y' : Fin k → Fin 2, jointB (q, ph) y')
        = MathlibEnv.margX jointB (q, ph) := rfl
    rw [hmarg]
    have hterm : ∀ y : Fin k → Fin 2,
        jointB (q, ph) y * Real.logb 2 (jointB (q, ph) y / MathlibEnv.margX jointB (q, ph))
          = jointB (q, ph) y * (-(k : ℝ)) := by
      intro y
      rw [condProb_uniform_B q ph y, logb_two_inv_pow k]
    rw [Finset.sum_congr rfl (fun y _ => hterm y)]
    rw [← Finset.sum_mul]
    have hm : MathlibEnv.margX jointB (q, ph)
        = ∑ y : Fin k → Fin 2, jointB (q, ph) y := rfl
    rw [hm]
    ring
  rw [Finset.sum_congr rfl (fun s _ => hinner s)]
  rw [← Finset.mul_sum]
  have hsum : (∑ s : MacroB k, MathlibEnv.margX jointB s) = 1 := by
    rw [show (∑ s : MacroB k, MathlibEnv.margX jointB s)
        = ∑ q : Fin k → SpecStB, ∑ ph : Fin k, MathlibEnv.margX jointB (q, ph) from
          Fintype.sum_prod_type _]
    calc (∑ q : Fin k → SpecStB, ∑ ph : Fin k, MathlibEnv.margX jointB (q, ph))
        = ∑ q : Fin k → SpecStB,
            (k : ℝ) * (((histFiberB q).card : ℝ) / ((k : ℝ) * 128 ^ k)) := by
          apply Finset.sum_congr rfl
          intro q _
          rw [Finset.sum_congr rfl (fun ph _ => margX_jointB q ph)]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ q : Fin k → SpecStB,
            ((k : ℝ) / ((k : ℝ) * 128 ^ k)) * ((histFiberB q).card : ℝ) := by
          apply Finset.sum_congr rfl
          intro q _
          ring
      _ = ((k : ℝ) / ((k : ℝ) * 128 ^ k)) *
            ∑ q : Fin k → SpecStB, ((histFiberB q).card : ℝ) := by
          rw [Finset.mul_sum]
      _ = 1 := by
          have hsumB : (∑ q : Fin k → SpecStB, ((histFiberB q).card : ℝ)) = (128 : ℝ) ^ k := by
            rw [← Nat.cast_sum, sum_histFiberB_card, Nat.cast_pow]
            norm_num
          rw [hsumB]
          have hk : (k : ℝ) ≠ 0 := k_cast_ne_zero k
          have h128 : (128 : ℝ) ^ k ≠ 0 := by positivity
          field_simp
  rw [hsum]
  ring

/-! ## 九、`Y` 的边缘分布、联合熵与互信息 -/

/-- 均匀分布在 `Fin k → Fin 2` 上的熵等于 `k` bit。 -/
lemma entropy_uniform_bits (k : ℕ) :
    MathlibEnv.entropy (fun _ : Fin k → Fin 2 => ((2 : ℝ) ^ k)⁻¹) = (k : ℝ) := by
  unfold MathlibEnv.entropy
  have hcard : Fintype.card (Fin k → Fin 2) = 2 ^ k := by
    rw [Fintype.card_fun]; simp [Fintype.card_fin]
  have hlog : Real.logb 2 (((2 : ℝ) ^ k)⁻¹) = -(k : ℝ) := by
    rw [Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    ring
  rw [Finset.sum_congr rfl (fun y _ => by rw [hlog])]
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  push_cast
  have h2 : ((2 : ℝ) ^ k) ≠ 0 := by positivity
  field_simp

/-- 算术：`(k / (k * 128^k)) * 64^k = 2^{-k}`。 -/
lemma arith_ratio (k : ℕ) [NeZero k] :
    ((k : ℝ) / ((k : ℝ) * 128 ^ k)) * (64 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ := by
  have hk : (k : ℝ) ≠ 0 := k_cast_ne_zero k
  have h128 : (128 : ℝ) ^ k ≠ 0 := by positivity
  have h2 : ((2 : ℝ) ^ k) ≠ 0 := by positivity
  have h64 : ((64 : ℝ) ^ k) * (2 : ℝ) ^ k = (128 : ℝ) ^ k := by
    rw [← mul_pow]; norm_num
  rw [show ((k : ℝ) / ((k : ℝ) * 128 ^ k)) = 1 / (128 : ℝ) ^ k by field_simp]
  rw [one_div, ← div_eq_inv_mul, div_eq_iff h128, ← h64]
  field_simp

/-- 任务族取值为 `y` 的 `k` 份历史集合。 -/
def taskSet (y : Fin k → Fin 2) : Finset (Hist k) :=
  Finset.univ.filter (fun x : Hist k => (fun i : Fin k => taskBit (x i)) = y)

/-- 逐坐标翻转：在 `y i ≠ y' i` 的坐标翻转任务位，把 `Y = y` 送到 `Y = y'`。 -/
def flipTaskHist (y y' : Fin k → Fin 2) (x : Hist k) : Hist k :=
  fun i => if y i = y' i then x i else flipTask (x i)

lemma flipTaskHist_invol (y y' : Fin k → Fin 2) (x : Hist k) :
    flipTaskHist y' y (flipTaskHist y y' x) = x := by
  funext i
  show (if y' i = y i then (if y i = y' i then x i else flipTask (x i))
      else flipTask (if y i = y' i then x i else flipTask (x i))) = x i
  by_cases h : y i = y' i
  · rw [if_pos h.symm, if_pos h]
  · have h' : ¬ y' i = y i := fun hh => h hh.symm
    rw [if_neg h', if_neg h, flipTask_invol]

lemma taskBit_flipTask_eq (x : Fin 128) (y y' : Fin 2) (hx : taskBit x = y) (hne : y ≠ y') :
    taskBit (flipTask x) = y' := by
  apply Fin.ext
  rw [taskBit_flipTask, hx]
  have hy := y.isLt
  have hy' := y'.isLt
  have hne' : y.val ≠ y'.val := fun h => hne (Fin.ext h)
  omega

lemma taskSet_card_eq (y y' : Fin k → Fin 2) : (taskSet y).card = (taskSet y').card := by
  refine Finset.card_bij (fun x _ => flipTaskHist y y' x) ?_ ?_ ?_
  · intro x hx
    simp only [taskSet, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff] at hx ⊢
    intro i
    show taskBit (if y i = y' i then x i else flipTask (x i)) = y' i
    by_cases h : y i = y' i
    · simp only [if_pos h]
      exact (hx i).trans h
    · simp only [if_neg h]
      exact taskBit_flipTask_eq (x i) (y i) (y' i) (hx i) h
  · intro x1 hx1 x2 hx2 h
    have := congrArg (flipTaskHist y' y) h
    rwa [flipTaskHist_invol, flipTaskHist_invol] at this
  · intro z hz
    refine ⟨flipTaskHist y' y z, ?_, flipTaskHist_invol y' y z⟩
    simp only [taskSet, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff] at hz ⊢
    intro i
    show taskBit (if y' i = y i then z i else flipTask (z i)) = y i
    by_cases h : y' i = y i
    · simp only [if_pos h]
      exact (hz i).trans h
    · simp only [if_neg h]
      exact taskBit_flipTask_eq (z i) (y' i) (y i) (hz i) h

/-- 全部 `Y` 值上的历史和：`∑_y |taskSet y| = 128^k`。 -/
lemma sum_taskSet_card : (∑ y : Fin k → Fin 2, (taskSet y).card) = 128 ^ k := by
  have h := Finset.card_eq_sum_card_fiberwise
      (f := fun x : Hist k => fun i : Fin k => taskBit (x i))
      (s := (Finset.univ : Finset (Hist k))) (t := Finset.univ)
      (H := by intro x _; exact Finset.mem_univ _)
  have hcard : (Finset.univ : Finset (Hist k)).card = 128 ^ k := by
    rw [Finset.card_univ, Fintype.card_fun]; simp [Fintype.card_fin]
  rw [← hcard, h]
  apply Finset.sum_congr rfl
  intro y _
  rfl

/-- 每个 `Y` 值恰有 `64^k` 个历史：`|taskSet y| = 64^k`。 -/
lemma taskSet_card (y : Fin k → Fin 2) : (taskSet y).card = 64 ^ k := by
  have hsum := sum_taskSet_card (k := k)
  have heq : ∀ y' : Fin k → Fin 2, (taskSet y').card = (taskSet y).card :=
    fun y' => taskSet_card_eq y' y
  rw [Finset.sum_congr rfl (fun y' _ => heq y')] at hsum
  rw [Finset.sum_const, Finset.card_univ] at hsum
  have hcard : Fintype.card (Fin k → Fin 2) = 2 ^ k := by
    rw [Fintype.card_fun]; simp [Fintype.card_fin]
  rw [hcard, nsmul_eq_mul] at hsum
  have h128 : (128 : ℕ) ^ k = 2 ^ k * 64 ^ k := by
    rw [← mul_pow]; norm_num
  rw [h128] at hsum
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) hsum

/-- 乙机：按 `Y = y` 汇总历史纤维，得到 `|taskSet y|`。 -/
lemma sum_histFiberBY_card_eq (y : Fin k → Fin 2) :
    (∑ q : Fin k → SpecStB, (histFiberBY q y).card) = (taskSet y).card := by
  have h := Finset.card_eq_sum_card_fiberwise
      (f := fun x : Hist k => fun i : Fin k => obs maskB (x i))
      (s := taskSet y) (t := Finset.univ) (H := by intro x _; exact Finset.mem_univ _)
  have hfib : ∀ q : Fin k → SpecStB,
      ((taskSet y).filter (fun x : Hist k => (fun i : Fin k => obs maskB (x i)) = q)).card
        = (histFiberBY q y).card := by
    intro q
    congr 1
    ext x
    simp only [Finset.mem_filter, taskSet, histFiberBY, fiberBY, fiberB,
      Fintype.mem_piFinset, funext_iff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hY, hq⟩ i
      exact ⟨hq i, hY i⟩
    · intro h
      exact ⟨fun i => (h i).2, fun i => (h i).1⟩
  rw [h]
  apply Finset.sum_congr rfl
  intro q _
  exact (hfib q).symm

/-- 乙机：`Y` 在 `Fin k → Fin 2` 上均匀（`margY jointB y = 2^{-k}`）。 -/
lemma margY_jointB (y : Fin k → Fin 2) :
    MathlibEnv.margY jointB y = ((2 : ℝ) ^ k)⁻¹ := by
  rw [MathlibEnv.margY]
  rw [show (∑ s : MacroB k, jointB s y)
      = ∑ q : Fin k → SpecStB, ∑ ph : Fin k, jointB (q, ph) y from Fintype.sum_prod_type _]
  simp only [jointB]
  have hinner : ∀ q : Fin k → SpecStB,
      (∑ ph : Fin k, ((histFiberBY q y).card : ℝ) / ((k : ℝ) * 128 ^ k))
        = (k : ℝ) * (((histFiberBY q y).card : ℝ) / ((k : ℝ) * 128 ^ k)) := by
    intro q
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_congr rfl (fun q _ => hinner q)]
  have hrew : (∑ q : Fin k → SpecStB,
        (k : ℝ) * (((histFiberBY q y).card : ℝ) / ((k : ℝ) * 128 ^ k)))
      = ((k : ℝ) / ((k : ℝ) * 128 ^ k)) *
          ∑ q : Fin k → SpecStB, ((histFiberBY q y).card : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [hrew, ← Nat.cast_sum, sum_histFiberBY_card_eq y, taskSet_card y, Nat.cast_pow]
  exact arith_ratio k

/-- 甲机：`Y` 在 `Fin k → Fin 2` 上同样均匀（`margY jointA y = 2^{-k}`）。 -/
lemma margY_jointA (y : Fin k → Fin 2) :
    MathlibEnv.margY jointA y = ((2 : ℝ) ^ k)⁻¹ := by
  have hpart := Finset.card_eq_sum_card_fiberwise
      (f := fun x : Hist k => fun i : Fin k => obs maskA (x i))
      (s := taskSet y) (t := Finset.univ) (H := by intro x _; exact Finset.mem_univ _)
  have hfibA : ∀ q : Fin k → SpecStA,
      ((taskSet y).filter (fun x : Hist k => (fun i : Fin k => obs maskA (x i)) = q)).card
        = if taskA q = y then (histFiberA q).card else 0 := by
    intro q
    by_cases h : taskA q = y
    · rw [if_pos h]
      congr 1
      ext x
      simp only [Finset.mem_filter, taskSet, histFiberA, fiberA, Fintype.mem_piFinset,
        Finset.mem_univ, true_and, funext_iff]
      constructor
      · rintro ⟨hY, hq⟩ i
        exact hq i
      · intro hx
        refine ⟨fun i => ?_, fun i => hx i⟩
        have hY' : (fun j : Fin k => taskBit (x j)) = taskA q := by
          rw [taskFamily_obs_A x, funext_iff.mpr hx]
        exact congrFun (hY'.trans h) i
    · rw [if_neg h, Finset.card_eq_zero]
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      simp only [Finset.mem_filter, taskSet, Finset.mem_univ, true_and, funext_iff] at hx
      obtain ⟨hY, hq⟩ := hx
      have hY' : (fun j : Fin k => taskBit (x j)) = taskA q := by
        rw [taskFamily_obs_A x, funext_iff.mpr hq]
      have hpt : taskA q = y := by
        funext i
        exact (congrFun hY' i).symm.trans (hY i)
      exact h hpt
  have hsum : (∑ q : Fin k → SpecStA, (if taskA q = y then (histFiberA q).card else 0))
      = (taskSet y).card := by
    rw [hpart]
    apply Finset.sum_congr rfl
    intro q _
    exact (hfibA q).symm
  rw [MathlibEnv.margY]
  rw [show (∑ s : MacroA k, jointA s y)
      = ∑ q : Fin k → SpecStA, ∑ ph : Fin k, jointA (q, ph) y from Fintype.sum_prod_type _]
  simp only [jointA]
  have hinner : ∀ q : Fin k → SpecStA,
      (∑ ph : Fin k,
          (if y = taskA q then ((histFiberA q).card : ℝ) / ((k : ℝ) * 128 ^ k) else 0))
        = if taskA q = y then
            (k : ℝ) * (((histFiberA q).card : ℝ) / ((k : ℝ) * 128 ^ k)) else 0 := by
    intro q
    by_cases h : y = taskA q
    · rw [if_pos h, if_pos h.symm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · rw [if_neg h, if_neg (fun hh => h hh.symm)]
      simp
  rw [Finset.sum_congr rfl (fun q _ => hinner q)]
  have hstep : (∑ q : Fin k → SpecStA,
        (if taskA q = y then
          (k : ℝ) * (((histFiberA q).card : ℝ) / ((k : ℝ) * 128 ^ k)) else 0))
      = ((k : ℝ) / ((k : ℝ) * 128 ^ k)) * (taskSet y).card := by
    rw [← hsum, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : taskA q = y
    · simp only [if_pos h]
      ring
    · simp [h]
  rw [hstep, taskSet_card y, Nat.cast_pow]
  exact arith_ratio k

lemma entropy_margY_jointA :
    MathlibEnv.entropy (ι := Fin k → Fin 2)
      (MathlibEnv.margY (ι := MacroA k) (κ := Fin k → Fin 2) jointA) = (k : ℝ) := by
  rw [show MathlibEnv.margY (ι := MacroA k) (κ := Fin k → Fin 2) jointA
      = (fun _ : Fin k → Fin 2 => ((2 : ℝ) ^ k)⁻¹) from funext margY_jointA]
  exact entropy_uniform_bits k

lemma entropy_margY_jointB :
    MathlibEnv.entropy (ι := Fin k → Fin 2)
      (MathlibEnv.margY (ι := MacroB k) (κ := Fin k → Fin 2) jointB) = (k : ℝ) := by
  rw [show MathlibEnv.margY (ι := MacroB k) (κ := Fin k → Fin 2) jointB
      = (fun _ : Fin k → Fin 2 => ((2 : ℝ) ^ k)⁻¹) from funext margY_jointB]
  exact entropy_uniform_bits k

/-- 甲机：`Y` 是 `Q` 的函数，故联合熵等于 `Q` 的熵。 -/
lemma jointEntropy_jointA :
    MathlibEnv.jointEntropy (ι := MacroA k) (κ := Fin k → Fin 2) jointA
      = MathlibEnv.entropy (MathlibEnv.margX (ι := MacroA k) (κ := Fin k → Fin 2) jointA) := by
  unfold MathlibEnv.jointEntropy MathlibEnv.entropy
  rw [show (∑ z : MacroA k × (Fin k → Fin 2),
        jointA z.1 z.2 * Real.logb 2 (jointA z.1 z.2))
      = ∑ s : MacroA k, ∑ y : Fin k → Fin 2,
          jointA s y * Real.logb 2 (jointA s y) from Fintype.sum_prod_type _]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  obtain ⟨q, ph⟩ := s
  have hterm : ∀ y : Fin k → Fin 2,
      jointA (q, ph) y * Real.logb 2 (jointA (q, ph) y)
        = if y = taskA q then
            MathlibEnv.margX jointA (q, ph) * Real.logb 2 (MathlibEnv.margX jointA (q, ph))
          else 0 := by
    intro y
    by_cases h : y = taskA q
    · rw [if_pos h]
      have hjy : jointA (q, ph) y = MathlibEnv.margX jointA (q, ph) := by
        rw [margX_jointA]; simp [jointA, h]
      rw [hjy]
    · rw [if_neg h]
      have hjy : jointA (q, ph) y = 0 := by simp [jointA, h]
      rw [hjy]; simp
  rw [Finset.sum_congr rfl (fun y _ => hterm y)]
  rw [Finset.sum_ite_eq']
  simp

/-- 乙机：联合熵 = `Q` 的熵 + 条件熵 `k`。 -/
lemma jointEntropy_jointB :
    MathlibEnv.jointEntropy (ι := MacroB k) (κ := Fin k → Fin 2) jointB
      = MathlibEnv.entropy (MathlibEnv.margX (ι := MacroB k) (κ := Fin k → Fin 2) jointB)
        + (k : ℝ) := by
  unfold MathlibEnv.jointEntropy MathlibEnv.entropy
  rw [show (∑ z : MacroB k × (Fin k → Fin 2),
        jointB z.1 z.2 * Real.logb 2 (jointB z.1 z.2))
      = ∑ s : MacroB k, ∑ y : Fin k → Fin 2,
          jointB s y * Real.logb 2 (jointB s y) from Fintype.sum_prod_type _]
  have hterm : ∀ (q : Fin k → SpecStB) (ph : Fin k) (y : Fin k → Fin 2),
      jointB (q, ph) y * Real.logb 2 (jointB (q, ph) y)
        = jointB (q, ph) y * (Real.logb 2 (MathlibEnv.margX jointB (q, ph)) - (k : ℝ)) := by
    intro q ph y
    have hmpos : 0 < MathlibEnv.margX jointB (q, ph) := by
      rw [margX_jointB]
      have hc : (0 : ℝ) < ((histFiberB q).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (histFiberB_nonempty q)
      have hk : (0 : ℝ) < (k : ℝ) := k_cast_pos k
      positivity
    have hjp : jointB (q, ph) y = MathlibEnv.margX jointB (q, ph) * ((2 : ℝ) ^ k)⁻¹ := by
      have h := condProb_uniform_B q ph y
      have hmne : MathlibEnv.margX jointB (q, ph) ≠ 0 := ne_of_gt hmpos
      rw [div_eq_iff hmne, one_div] at h
      rw [h]
      ring
    rw [hjp, Real.logb_mul (ne_of_gt hmpos) (by positivity : ((2 : ℝ) ^ k)⁻¹ ≠ 0),
      logb_two_inv_pow' k]
    ring
  have hsummand : ∀ s : MacroB k,
      (∑ y : Fin k → Fin 2, jointB s y * Real.logb 2 (jointB s y))
        = MathlibEnv.margX jointB s * Real.logb 2 (MathlibEnv.margX jointB s)
          - (k : ℝ) * MathlibEnv.margX jointB s := by
    intro s
    obtain ⟨q, ph⟩ := s
    rw [Finset.sum_congr rfl (fun y _ => hterm q ph y)]
    rw [← Finset.sum_mul]
    have hm : (∑ y : Fin k → Fin 2, jointB (q, ph) y) = MathlibEnv.margX jointB (q, ph) := rfl
    rw [hm]
    ring
  rw [Finset.sum_congr rfl (fun s _ => hsummand s)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_margX_jointB]
  ring

/-- **甲机互信息**：`I(Y; Q) = k` bit。 -/
theorem mutualInfo_jointA :
    MathlibEnv.mutualInfo (ι := MacroA k) (κ := Fin k → Fin 2) jointA = (k : ℝ) := by
  unfold MathlibEnv.mutualInfo
  rw [jointEntropy_jointA, entropy_margY_jointA]
  ring

/-- **乙机互信息**：`I(Y; Q) = 0`。 -/
theorem mutualInfo_jointB :
    MathlibEnv.mutualInfo (ι := MacroB k) (κ := Fin k → Fin 2) jointB = 0 := by
  unfold MathlibEnv.mutualInfo
  rw [jointEntropy_jointB, entropy_margY_jointB]
  ring

/-! ## 十、强连通：7 位同步词的交错调度 -/

variable {k : ℕ} [NeZero k]

open scoped Fin.NatCast

/-! ### 相位算术 -/

open scoped Fin.NatCast in
lemma nextPhase_iterate (p : Fin k) (n : ℕ) :
    (nextPhase)^[n] p = p + (n : Fin k) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, nextPhase, finRotate_apply]
      push_cast
      abel

open scoped Fin.NatCast in
lemma nextPhase_iterate_succ (p : Fin k) (n : ℕ) :
    (nextPhase)^[n] (nextPhase p) = (nextPhase)^[n + 1] p := by
  rw [nextPhase_iterate, nextPhase_iterate]
  have h1 : nextPhase p = p + 1 := finRotate_apply p
  rw [h1]
  push_cast
  abel

open scoped Fin.NatCast in
lemma nextPhase_iterate_k (p : Fin k) : (nextPhase)^[k] p = p := by
  rw [nextPhase_iterate]
  have hk : (k : Fin k) = 0 := by
    apply Fin.ext
    rw [Fin.val_natCast]
    exact Nat.mod_self k
  rw [hk, add_zero]

open scoped Fin.NatCast in
lemma nextPhase_iterate_inj {p : Fin k} {i j : ℕ} (hi : i < k) (hj : j < k)
    (h : (nextPhase)^[i] p = (nextPhase)^[j] p) : i = j := by
  rw [nextPhase_iterate, nextPhase_iterate] at h
  have h1 := add_left_cancel h
  have h2 := congrArg Fin.val h1
  rw [Fin.val_natCast, Fin.val_natCast] at h2
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2
  exact h2

open scoped Fin.NatCast in
lemma nextPhase_iterate_ne {p : Fin k} {i j : ℕ} (hi : i < k) (hj : j < k) (hij : i ≠ j) :
    (nextPhase)^[i] p ≠ (nextPhase)^[j] p := by
  intro h
  exact hij (nextPhase_iterate_inj hi hj h)

/-! ### 单步演化与可达性 -/

/-- 单个副本读入位 `b` 的后继。 -/
def applyBit {m : Fin 16 → Fin 8} (step0 step1 : SpecSt m → SpecSt m) (b : Fin 2)
    (q : SpecSt m) : SpecSt m :=
  if b = 0 then step0 q else step1 q

lemma fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  have h := b.isLt
  have h' : b.val = 0 ∨ b.val = 1 := by omega
  rcases h' with h0 | h1
  · left; exact Fin.ext h0
  · right; exact Fin.ext h1

lemma macroStep_fst (m : Fin 16 → Fin 8) (step0 step1 : SpecSt m → SpecSt m)
    (s : Macro m k) (b : Fin 2) :
    (macroStep m step0 step1 s b).1
      = Function.update s.1 s.2 (applyBit step0 step1 b (s.1 s.2)) := rfl

lemma macroStep_snd (m : Fin 16 → Fin 8) (step0 step1 : SpecSt m → SpecSt m)
    (s : Macro m k) (b : Fin 2) :
    (macroStep m step0 step1 s b).2 = nextPhase s.2 := rfl

lemma macroStep_apply (m : Fin 16 → Fin 8) (step0 step1 : SpecSt m → SpecSt m)
    (s : Macro m k) (b : Fin 2) (i : Fin k) :
    (macroStep m step0 step1 s b).1 i
      = if i = s.2 then applyBit step0 step1 b (s.1 i) else s.1 i := by
  rw [macroStep_fst]
  by_cases h : i = s.2
  · rw [if_pos h, h, Function.update_self]
  · rw [if_neg h, Function.update_of_ne h]

lemma macroStep_reach (m : Fin 16 → Fin 8) (step0 step1 : SpecSt m → SpecSt m)
    (s : Macro m k) (b : Fin 2) :
    Relation.ReflTransGen
      (fun a b : Macro m k => macroStep0 m step0 step1 a = b ∨ macroStep1 m step0 step1 a = b)
      s (macroStep m step0 step1 s b) := by
  rcases fin2_cases b with rfl | rfl
  · exact Relation.ReflTransGen.single (Or.inl rfl)
  · exact Relation.ReflTransGen.single (Or.inr rfl)

/-! ### 一轮：从当前相位起连续 `n` 步，每步把 `bits (当前相位)` 送给当前相位副本 -/

/-- 从当前状态起，连续 `n` 步，每步把 `bits (当前相位)` 送给当前相位的副本。 -/
def roundRun (m : Fin 16 → Fin 8) (step0 step1 : SpecSt m → SpecSt m)
    (bits : Fin k → Fin 2) : ℕ → Macro m k → Macro m k
  | 0, s => s
  | n + 1, s => roundRun m step0 step1 bits n (macroStep m step0 step1 s (bits s.2))

lemma roundRun_succ (m : Fin 16 → Fin 8) (step0 step1 : SpecSt m → SpecSt m)
    (bits : Fin k → Fin 2) (n : ℕ) (s : Macro m k) :
    roundRun m step0 step1 bits (n + 1) s
      = roundRun m step0 step1 bits n (macroStep m step0 step1 s (bits s.2)) := rfl

lemma roundRun_phase (m : Fin 16 → Fin 8) (step0 step1 : SpecSt m → SpecSt m)
    (bits : Fin k → Fin 2) :
    ∀ (n : ℕ) (s : Macro m k),
      (roundRun m step0 step1 bits n s).2 = (nextPhase)^[n] s.2 := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
      intro s
      rw [roundRun_succ, ih, macroStep_snd]
      rw [Function.iterate_succ_apply]

/-- 连续 `n ≤ k` 步（每步把 `bits (当前相位)` 送给当前相位副本）后，各副本状态：
若副本 `i` 的相位 `nextPhase^[j] s.2 = i` 在 `j < n` 中出现过，则它收到了 `bits i`。 -/
lemma roundRun_effect (m : Fin 16 → Fin 8) (step0 step1 : SpecSt m → SpecSt m)
    (bits : Fin k → Fin 2) :
    ∀ (n : ℕ) (s : Macro m k), n ≤ k →
      (roundRun m step0 step1 bits n s).1
        = fun i : Fin k =>
            if ∃ j : Fin k, j.val < n ∧ (nextPhase)^[j] s.2 = i
            then applyBit step0 step1 (bits i) (s.1 i)
            else s.1 i := by
  intro n
  induction n with
  | zero =>
      intro s _
      funext i
      have h : ¬ ∃ j : Fin k, j.val < 0 ∧ (nextPhase)^[j] s.2 = i := by
        rintro ⟨j, hj, _⟩; omega
      simp only [roundRun]
      rw [if_neg h]
  | succ n ih =>
      intro s hn
      have hn' : n ≤ k := by omega
      have hnk : n < k := by omega
      rw [roundRun_succ]
      have h := ih (macroStep m step0 step1 s (bits s.2)) hn'
      rw [h]
      funext i
      simp only [macroStep_snd]
      have hiter : ∀ j : Fin k, (nextPhase)^[j] (nextPhase s.2) = (nextPhase)^[j.val + 1] s.2 := by
        intro j
        exact nextPhase_iterate_succ s.2 j.val
      simp only [hiter]
      rw [macroStep_apply]
      -- 目标：if Q then applyBit (bits i) (if i = s.2 then applyBit (bits s.2) (s.1 i) else s.1 i) else (if ... )
      --       = if P then applyBit (bits i) (s.1 i) else s.1 i
      by_cases hi : i = s.2
      · -- i = s.2：Q 假、P 真
        have hP : ∃ j : Fin k, j.val < n + 1 ∧ (nextPhase)^[j] s.2 = i := by
          refine ⟨0, ?_, ?_⟩
          · have h0 : (0 : Fin k).val = 0 := Fin.val_zero k
            omega
          · rw [hi]
            rfl
        have hQ : ¬ ∃ j : Fin k, j.val < n ∧ (nextPhase)^[j.val + 1] s.2 = i := by
          rintro ⟨j, hj, hjeq⟩
          have hlt : j.val + 1 < k := by omega
          have h0 : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
          have hne : j.val + 1 ≠ 0 := by omega
          have hj' : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
          have hcontr := nextPhase_iterate_ne (p := s.2) (i := j.val + 1) (j := 0) hlt h0 hne
          apply hcontr
          rw [hjeq, hi]
          rfl
        rw [if_neg hQ, if_pos hP, if_pos hi, hi]
      · -- i ≠ s.2：P ↔ Q
        have hPQ : (∃ j : Fin k, j.val < n + 1 ∧ (nextPhase)^[j] s.2 = i)
            ↔ (∃ j : Fin k, j.val < n ∧ (nextPhase)^[j.val + 1] s.2 = i) := by
          constructor
          · rintro ⟨j, hj, hjeq⟩
            have hj0 : j.val ≠ 0 := by
              intro h0
              apply hi
              rw [← hjeq]
              have : j = 0 := Fin.ext h0
              rw [this]
              rfl
            refine ⟨⟨j.val - 1, by omega⟩, by simp; omega, ?_⟩
            simp only [Fin.val_mk]
            have hsub : j.val - 1 + 1 = j.val := by omega
            rw [hsub]
            exact hjeq
          · rintro ⟨j, hj, hjeq⟩
            refine ⟨⟨j.val + 1, by omega⟩, by simp; omega, ?_⟩
            simp only [Fin.val_mk]
            exact hjeq
        rw [if_neg hi]
        by_cases hQ : ∃ j : Fin k, j.val < n ∧ (nextPhase)^[j.val + 1] s.2 = i
        · rw [if_pos hQ, if_pos (hPQ.mpr hQ)]
        · rw [if_neg hQ, if_neg (fun hp => hQ (hPQ.mp hp))]

/-- 一轮 `k` 步：每副本 `i` 恰被访问一次（当前相位遍历全部副本），收到 `bits i`，相位复原。 -/
lemma roundRun_k (m : Fin 16 → Fin 8) (step0 step1 : SpecSt m → SpecSt m)
    (bits : Fin k → Fin 2) (s : Macro m k) :
    roundRun m step0 step1 bits k s
      = (fun i : Fin k => applyBit step0 step1 (bits i) (s.1 i), s.2) := by
  apply Prod.ext
  · rw [roundRun_effect m step0 step1 bits k s (le_refl k)]
    funext i
    have h : ∃ j : Fin k, j.val < k ∧ (nextPhase)^[j] s.2 = i := by
      refine ⟨i - s.2, (i - s.2).isLt, ?_⟩
      rw [nextPhase_iterate]
      have hcast : (((i - s.2).val : ℕ) : Fin k) = i - s.2 := by
        apply Fin.ext
        rw [Fin.val_natCast, Nat.mod_eq_of_lt (i - s.2).isLt]
      rw [hcast, add_sub_cancel]
    rw [if_pos h]
  · rw [roundRun_phase, nextPhase_iterate_k]

lemma roundRun_reach (m : Fin 16 → Fin 8) (step0 step1 : SpecSt m → SpecSt m)
    (bits : Fin k → Fin 2) :
    ∀ (n : ℕ) (s : Macro m k),
      Relation.ReflTransGen
        (fun a b : Macro m k => macroStep0 m step0 step1 a = b ∨ macroStep1 m step0 step1 a = b)
        s (roundRun m step0 step1 bits n s) := by
  intro n
  induction n with
  | zero => intro s; exact Relation.ReflTransGen.refl
  | succ n ih =>
      intro s
      rw [roundRun_succ]
      exact (macroStep_reach m step0 step1 s (bits s.2)).trans
        (ih (macroStep m step0 step1 s (bits s.2)))

/-! ### 单副本喂同步位 -/

/-- 依次喂入 `x` 的同步位 `bitAt x 6, bitAt x 5, …, bitAt x (6-(n-1))` 共 `n` 位。 -/
def feedBits {m : Fin 16 → Fin 8} (step0 step1 : SpecSt m → SpecSt m) :
    (n : ℕ) → SpecSt m → Fin 128 → SpecSt m
  | 0, q, _ => q
  | n + 1, q, x => applyBit step0 step1 (bitAt x (6 - n)) (feedBits step0 step1 n q x)

/-- 7 轮同步：第 `m` 轮（从 0 数）给每份副本 `i` 喂 `fetchHist m (q' i)` 的第 `m` 个同步位。 -/
def syncRounds (m : Fin 16 → Fin 8) (step0 step1 : SpecSt m → SpecSt m)
    (q' : Fin k → SpecSt m) : ℕ → Macro m k → Macro m k
  | 0, s => s
  | n + 1, s => roundRun m step0 step1 (fun i => bitAt (fetchHist m (q' i)) (6 - n)) k
      (syncRounds m step0 step1 q' n s)

lemma syncRounds_effect (m : Fin 16 → Fin 8) (step0 step1 : SpecSt m → SpecSt m)
    (q' : Fin k → SpecSt m) :
    ∀ (n : ℕ) (s : Macro m k),
      (syncRounds m step0 step1 q' n s).1
        = fun i => feedBits step0 step1 n (s.1 i) (fetchHist m (q' i)) := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
      intro s
      rw [syncRounds, roundRun_k, ih]
      funext i
      rw [feedBits]

lemma syncRounds_phase (m : Fin 16 → Fin 8) (step0 step1 : SpecSt m → SpecSt m)
    (q' : Fin k → SpecSt m) :
    ∀ (n : ℕ) (s : Macro m k),
      (syncRounds m step0 step1 q' n s).2 = s.2 := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
      intro s
      rw [syncRounds, roundRun_k]
      exact ih s

lemma syncRounds_reach (m : Fin 16 → Fin 8) (step0 step1 : SpecSt m → SpecSt m)
    (q' : Fin k → SpecSt m) :
    ∀ (n : ℕ) (s : Macro m k),
      Relation.ReflTransGen
        (fun a b : Macro m k => macroStep0 m step0 step1 a = b ∨ macroStep1 m step0 step1 a = b)
        s (syncRounds m step0 step1 q' n s) := by
  intro n
  induction n with
  | zero => intro s; exact Relation.ReflTransGen.refl
  | succ n ih =>
      intro s
      rw [syncRounds]
      exact (ih s).trans (roundRun_reach m step0 step1 _ k (syncRounds m step0 step1 q' n s))

/-! ### 一般强连通定理与 A/B 实例 -/

/-- **宏机强连通（一般同步机）**：若单副本有 7 位同步性质且 `applyBit` 与 `nextSt` 一致，
则 `k` 份交错宏机强连通。 -/
theorem macroStronglyConnected_of_sync
    (m : Fin 16 → Fin 8) (step0 step1 : SpecSt m → SpecSt m)
    (happly : ∀ (b : Fin 2) (q : SpecSt m), applyBit step0 step1 b q = nextSt m q b)
    (hsync : ∀ (q : SpecSt m) (x : Fin 128), run7 m q x = obs m x) :
    QStronglyConnected (macroStep0 (k := k) m step0 step1) (macroStep1 (k := k) m step0 step1) := by
  have hfeed : ∀ (n : ℕ) (q : SpecSt m) (x : Fin 128),
      feedBits step0 step1 n q x = runAux m q x n := by
    intro n
    induction n with
    | zero => intro q x; rfl
    | succ n ih =>
        intro q x
        rw [feedBits, ih, runAux, happly]
  have hseven : ∀ (q' : Fin k → SpecSt m) (s : Macro m k),
      syncRounds m step0 step1 q' 7 s = (q', s.2) := by
    intro q' s
    apply Prod.ext
    · funext i
      rw [syncRounds_effect]
      change feedBits step0 step1 7 (s.1 i) (fetchHist m (q' i)) = q' i
      rw [hfeed, ← run7, hsync, obs_fetch]
    · rw [syncRounds_phase]
  intro p q
  let r : ℕ := (q.2 - p.2).val
  let pad : Macro m k := roundRun m step0 step1 (fun _ => 0) r p
  have hpad_phase : pad.2 = q.2 := by
    rw [roundRun_phase, nextPhase_iterate]
    have hr : (r : Fin k) = q.2 - p.2 := by
      apply Fin.ext
      rw [Fin.val_natCast, Nat.mod_eq_of_lt (q.2 - p.2).isLt]
    rw [hr, add_sub_cancel]
  have hreach1 : Relation.ReflTransGen
      (fun a b : Macro m k => macroStep0 m step0 step1 a = b ∨ macroStep1 m step0 step1 a = b)
      p pad := roundRun_reach m step0 step1 (fun _ => 0) r p
  have hreach2 : Relation.ReflTransGen
      (fun a b : Macro m k => macroStep0 m step0 step1 a = b ∨ macroStep1 m step0 step1 a = b)
      pad (syncRounds m step0 step1 q.1 7 pad) :=
    syncRounds_reach m step0 step1 q.1 7 pad
  have hfin : syncRounds m step0 step1 q.1 7 pad = q := by
    rw [hseven, hpad_phase]
  rw [← hfin]
  exact hreach1.trans hreach2

lemma applyBit_A (b : Fin 2) (q : SpecStA) :
    applyBit stepA0 stepA1 b q = nextSt maskA q b := by
  rcases fin2_cases b with rfl | rfl
  · rfl
  · rfl

lemma applyBit_B (b : Fin 2) (q : SpecStB) :
    applyBit stepB0 stepB1 b q = nextSt maskB q b := by
  rcases fin2_cases b with rfl | rfl
  · rfl
  · rfl

/-- **甲机 `k` 份交错宏机强连通**（`k ≥ 1`）：任意两个宏状态 `(q, ph)`、`(q', ph')` 互达。 -/
theorem macroStronglyConnected_A :
    QStronglyConnected (macroStep0 (k := k) maskA stepA0 stepA1)
      (macroStep1 (k := k) maskA stepA0 stepA1) :=
  macroStronglyConnected_of_sync maskA stepA0 stepA1 applyBit_A spec40_sync_A

/-- **乙机 `k` 份交错宏机强连通**（`k ≥ 1`）。 -/
theorem macroStronglyConnected_B :
    QStronglyConnected (macroStep0 (k := k) maskB stepB0 stepB1)
      (macroStep1 (k := k) maskB stepB0 stepB1) :=
  macroStronglyConnected_of_sync maskB stepB0 stepB1 applyBit_B spec40_sync_B
