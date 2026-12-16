/-
# MathlibEnv.V6R22.Spec40

R22 Spectrum 组：两台 40 态机（甲 `maskA`、乙 `maskB`）的反例，独立于 202 位主线。

本文件从 128 个七位历史直接构造状态划分，验证：
* 两台机器各有 40 个状态、80 条带标号后继、掩码移位一致性；
* 每个七位词把全部初态同步到同一个状态（`spec40_sync_A` / `spec40_sync_B`），由此强连通
  （`spec40_stronglyConnected_A/B`）；
* 平稳律 `π(q) = 2^(3-|mask w|)/128`（`spec40_stationary_A` / `spec40_stationary_B`，经
  `QIsStationary`；`spec40_pi_eq_fiber_A/B`、`spec40_fiber_A/B`）；
* 任意非空有限滞后集 `A` 的闭式后验均值 `zVal` 的分布两机逐题相同
  （`spec40_parity_law`、`spec40_all_parity_laws`；`zVal = E[χ_A|Q]` 的桥引理见 `SpecBridge.lean`）；
* 固定任务 `Y = X_{H(w)}`：甲由状态决定、乙给定状态公平（`spec40_fixed_task`）。

后续模块：
* `SpecGram.lean`（import 本文件）：Gram 非对角 `G_甲({5},{1,5}) = 1/8`、`G_乙 = 0`，
  组合任务得分 `3/2` 对 `5/4`（`spec40_gram_offdiag`、`spec40_combined_task`），以及任意 `A` 的
  `e_A`、最优猜对率、互信息（`spec40_same_scorecard` 等）。
* `SpecBridge.lean`（import `SpecGram`）：`spec40_zVal_eq_condMean` 把 `zVal` 等同于七位历史纤维上的
  条件平均 `E[χ_A|Q]`（`chiA`），并给出 `combinedScore` 的条件均值解释与 `specPi` 正性。
* `SpecSmall.lean`：N=32 / N=17 的更小 Gram 反例。

所有有限检查均用 `decide`。本文件不使用占位证明或非安全特性。
-/
import Mathlib
import MathlibEnv.V6R22.LagBridge

set_option linter.unusedSectionVars false

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R22

open MathlibEnv.V6R22 (QIsStationary QStronglyConnected)

/-! ## 一、掩码表、状态类型与转移 -/

section Tables

/-- 甲机掩码表 `M`：`w` 的位 0..2 分别表示是否保留滞后 5,6,7。 -/
def maskA : Fin 16 → Fin 8 := ![3, 2, 4, 5, 1, 1, 2, 3, 1, 2, 2, 1, 1, 1, 4, 3]

/-- 乙机掩码表 `N`。 -/
def maskB : Fin 16 → Fin 8 := ![1, 1, 3, 3, 2, 2, 1, 1, 4, 1, 5, 4, 2, 2, 3, 1]

/-- 固定任务表 `H`：`Y = X_{H(w)}`，`H(w) ∈ {5,6,7}`。 -/
def hTab : Fin 16 → Fin 8 := ![6, 6, 7, 7, 5, 5, 6, 6, 5, 6, 6, 5, 5, 5, 7, 6]

/-- 状态类型：`w : Fin 16` 是最近四位（位 `i` 是滞后 `i+1`），`s : Fin 8` 保存
滞后 5,6,7 中由 `mask w` 允许的那些位（`s` 的位 0,1,2 ↔ 滞后 5,6,7），
并要求 `s` 只在掩码位内非零。 -/
abbrev SpecSt (m : Fin 16 → Fin 8) :=
  {q : Fin 16 × Fin 8 // q.2.val &&& (7 - (m q.1).val) = 0}

/-- 甲机状态类型。 -/
abbrev SpecStA := SpecSt maskA

/-- 乙机状态类型。 -/
abbrev SpecStB := SpecSt maskB

/-- 位运算小引理：`(x &&& b) &&& (7 - b) = 0`（`b < 8`）。 -/
theorem land_compl (x : ℕ) (b : Fin 8) : (x &&& b.val) &&& (7 - b.val) = 0 := by
  rw [Nat.and_assoc]
  have h : b.val &&& (7 - b.val) = 0 := by revert b; decide
  rw [h, Nat.and_zero]

/-- `a &&& b < 8`（`a, b : Fin 8`）。 -/
theorem land_lt (a : Fin 8) (b : Fin 8) : a.val &&& b.val < 8 := by
  have h := Nat.and_le_right (n := a.val) (m := b.val)
  have hb : b.val < 8 := b.isLt
  omega

/-- 若 `s` 只在掩码位内非零，则用掩码取回不改变 `s`。 -/
theorem land_eq_of_compl (a b : Fin 8) (h : a.val &&& (7 - b.val) = 0) :
    a.val &&& b.val = a.val := by
  revert h; revert a b; decide

/-- 由 `(w, s)` 构造状态：把 `s` 截到掩码位内。 -/
def mkSt (m : Fin 16 → Fin 8) (w : Fin 16) (s : Fin 8) : SpecSt m :=
  ⟨(w, ⟨s.val &&& (m w).val, land_lt s (m w)⟩), by
    show (s.val &&& (m w).val) &&& (7 - (m w).val) = 0
    exact land_compl s.val (m w)⟩

/-- 七位历史 `x` 的状态：最近四位 `x % 16`，旧三位 `x / 16` 截到掩码位。 -/
def obs (m : Fin 16 → Fin 8) (x : Fin 128) : SpecSt m :=
  mkSt m ⟨x.val % 16, Nat.mod_lt _ (by norm_num)⟩ ⟨x.val / 16, by omega⟩

/-- 把状态映回一个七位历史（补零）。 -/
def fetchHist (m : Fin 16 → Fin 8) (q : SpecSt m) : Fin 128 :=
  ⟨q.1.1.val + 16 * q.1.2.val, by
    have h1 : q.1.1.val < 16 := q.1.1.isLt
    have h2 : q.1.2.val < 8 := q.1.2.isLt
    omega⟩

/-- `obs` 与 `fetchHist` 互逆（左逆）：每个状态都是某个七位词的像。 -/
theorem obs_fetch (m : Fin 16 → Fin 8) (q : SpecSt m) : obs m (fetchHist m q) = q := by
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    change (q.1.1.val + 16 * q.1.2.val) % 16 = q.1.1.val
    omega
  · apply Fin.ext
    have hlow : (⟨(fetchHist m q).val % 16, Nat.mod_lt _ (by norm_num)⟩ : Fin 16) = q.1.1 := by
      apply Fin.ext; change (q.1.1.val + 16 * q.1.2.val) % 16 = q.1.1.val; omega
    have hhigh : (⟨(fetchHist m q).val / 16, by omega⟩ : Fin 8) = q.1.2 := by
      apply Fin.ext; change (q.1.1.val + 16 * q.1.2.val) / 16 = q.1.2.val; omega
    change (⟨(fetchHist m q).val / 16, by omega⟩ : Fin 8).val
        &&& (m ⟨(fetchHist m q).val % 16, Nat.mod_lt _ (by norm_num)⟩).val = q.1.2.val
    rw [hlow, hhigh]
    exact land_eq_of_compl q.1.2 (m q.1.1) (by simpa using q.2)

/-- 新的最近四位：`w' = (2w + b) mod 16`。 -/
def nextW (w : Fin 16) (b : Fin 2) : Fin 16 :=
  ⟨(2 * w.val + b.val) % 16, Nat.mod_lt _ (by norm_num)⟩

/-- 新的保存位：旧保存位左移一位（滞后 6,7 来自旧 5,6），最低位是旧 `w` 的位 3
（旧滞后 4 成为新滞后 5），再按新掩码截断。 -/
def nextS (m : Fin 16 → Fin 8) (w : Fin 16) (s : Fin 8) (b : Fin 2) : Fin 8 :=
  ⟨(2 * s.val + w.val / 8) &&& (m (nextW w b)).val, by
    have h1 : (2 * s.val + w.val / 8) &&& (m (nextW w b)).val ≤ (m (nextW w b)).val :=
      Nat.and_le_right
    have h2 : (m (nextW w b)).val < 8 := (m (nextW w b)).isLt
    omega⟩

/-- 状态转移 `q ↦ nextSt m q b`。 -/
def nextSt (m : Fin 16 → Fin 8) (q : SpecSt m) (b : Fin 2) : SpecSt m :=
  ⟨(nextW q.1.1 b, nextS m q.1.1 q.1.2 b), by
    show ((2 * q.1.2.val + q.1.1.val / 8) &&& (m (nextW q.1.1 b)).val)
        &&& (7 - (m (nextW q.1.1 b)).val) = 0
    exact land_compl _ (m (nextW q.1.1 b))⟩

/-- 甲机读入位 0 / 1 的后继。 -/
def stepA0 : SpecStA → SpecStA := fun q => nextSt maskA q 0
def stepA1 : SpecStA → SpecStA := fun q => nextSt maskA q 1
/-- 乙机读入位 0 / 1 的后继。 -/
def stepB0 : SpecStB → SpecStB := fun q => nextSt maskB q 0
def stepB1 : SpecStB → SpecStB := fun q => nextSt maskB q 1

/-- 移位七位历史：`x ↦ (2x + b) mod 128`。 -/
def pushBit (x : Fin 128) (b : Fin 2) : Fin 128 :=
  ⟨(2 * x.val + b.val) % 128, Nat.mod_lt _ (by norm_num)⟩

/-- **移位一致性**（甲）：`(M(w') >> 1) & M(w) = M(w') >> 1`，逐列检查 32 种。 -/
theorem spec40_shift_consistent_A :
    ∀ (w : Fin 16) (b : Fin 2),
      ((maskA (nextW w b)).val >>> 1) &&& (maskA w).val
        = (maskA (nextW w b)).val >>> 1 := by
  decide

/-- **移位一致性**（乙）。 -/
theorem spec40_shift_consistent_B :
    ∀ (w : Fin 16) (b : Fin 2),
      ((maskB (nextW w b)).val >>> 1) &&& (maskB w).val
        = (maskB (nextW w b)).val >>> 1 := by
  decide

/-- 一步转移与七位历史移位相容（甲）：`step(obs x, b) = obs(pushBit x b)`。 -/
theorem spec40_step_obs_A :
    ∀ (x : Fin 128) (b : Fin 2),
      nextSt maskA (obs maskA x) b = obs maskA (pushBit x b) := by
  decide

/-- 一步转移与七位历史移位相容（乙）。 -/
theorem spec40_step_obs_B :
    ∀ (x : Fin 128) (b : Fin 2),
      nextSt maskB (obs maskB x) b = obs maskB (pushBit x b) := by
  decide

/-- 两台机器各有 40 个状态。 -/
theorem spec40_card_A : Fintype.card SpecStA = 40 := by decide
theorem spec40_card_B : Fintype.card SpecStB = 40 := by decide

/-- 带标号后继：40 个状态 × 2 个输入 = 80 条边（两台机器相同）。 -/
theorem spec40_edges_A : Fintype.card (SpecStA × Fin 2) = 80 := by
  rw [Fintype.card_prod, spec40_card_A]; rfl
theorem spec40_edges_B : Fintype.card (SpecStB × Fin 2) = 80 := by
  rw [Fintype.card_prod, spec40_card_B]; rfl

end Tables

/-! ## 二、七位同步与强连通 -/

section Sync

/-- 七位词 `x` 的第 `k` 位（`k = 0` 为最新位）。 -/
def bitAt (x : Fin 128) (k : ℕ) : Fin 2 :=
  ⟨(x.val / 2 ^ k) % 2, Nat.mod_lt _ (by norm_num)⟩

/-- 从状态 `q` 出发，依次读入七位词 `x` 的位 6,5,...,0。 -/
def runAux (m : Fin 16 → Fin 8) (q : SpecSt m) (x : Fin 128) : ℕ → SpecSt m
  | 0 => q
  | n + 1 => nextSt m (runAux m q x n) (bitAt x (6 - n))

/-- 七位同步的运行 `runAux ... 7`。 -/
def run7 (m : Fin 16 → Fin 8) (q : SpecSt m) (x : Fin 128) : SpecSt m :=
  runAux m q x 7

/-- 算术引理：`2 * (x / 2^(k+1)) + (x / 2^k) % 2 = x / 2^k`。 -/
theorem div_pow_step (x k : ℕ) :
    2 * (x / 2 ^ (k + 1)) + (x / 2 ^ k) % 2 = x / 2 ^ k := by
  have h := Nat.div_add_mod (x / 2 ^ k) 2
  have h2 : (x / 2 ^ k) / 2 = x / 2 ^ (k + 1) := by
    rw [Nat.div_div_eq_div_mul]
    congr 1
  omega

/-- 算术引理：`2 * (A % 128) + b` 与 `2 * A + b` 模 128 同余。 -/
theorem two_mod (A b : ℕ) : (2 * (A % 128) + b) % 128 = (2 * A + b) % 128 := by
  have hA : A = 128 * (A / 128) + A % 128 := (Nat.div_add_mod A 128).symm
  have h : 2 * A + b = (2 * (A % 128) + b) + 128 * (2 * (A / 128)) := by omega
  rw [h, Nat.add_mul_mod_self_left]

/-- 从 `obs x0` 出发读入 `x` 的高 `n` 位后，状态是 `obs` 于
`(2^n * x0 + x / 2^(7-n)) mod 128`。 -/
theorem runAux_obs (m : Fin 16 → Fin 8)
    (hstep : ∀ (x : Fin 128) (b : Fin 2), nextSt m (obs m x) b = obs m (pushBit x b))
    (x0 x : Fin 128) : ∀ n ≤ 7,
      runAux m (obs m x0) x n
        = obs m ⟨(2 ^ n * x0.val + x.val / 2 ^ (7 - n)) % 128,
            Nat.mod_lt _ (by norm_num)⟩ := by
  intro n hn
  induction n with
  | zero =>
    simp only [runAux, pow_zero, one_mul]
    congr 1
    apply Fin.ext
    change x0.val = (x0.val + x.val / 128) % 128
    rw [Nat.div_eq_of_lt x.isLt, Nat.add_zero, Nat.mod_eq_of_lt x0.isLt]
  | succ n ih =>
    have hn7 : n < 7 := by omega
    have ih' := ih (by omega)
    rw [runAux, ih', hstep]
    congr 1
    apply Fin.ext
    set A : ℕ := 2 ^ n * x0.val + x.val / 2 ^ (7 - n) with hAdef
    have hb : (bitAt x (6 - n)).val = (x.val / 2 ^ (6 - n)) % 2 := rfl
    have hd : 2 * (x.val / 2 ^ (7 - n)) + (x.val / 2 ^ (6 - n)) % 2
        = x.val / 2 ^ (6 - n) := by
      have h := div_pow_step x.val (6 - n)
      have he : 6 - n + 1 = 7 - n := by omega
      rwa [he] at h
    have hA : 2 * A + (x.val / 2 ^ (6 - n)) % 2
        = 2 ^ (n + 1) * x0.val + x.val / 2 ^ (6 - n) := by
      have hp : 2 * (2 ^ n * x0.val) = 2 ^ (n + 1) * x0.val := by
        rw [Nat.pow_succ]; ring
      calc 2 * A + (x.val / 2 ^ (6 - n)) % 2
          = 2 * (2 ^ n * x0.val)
              + (2 * (x.val / 2 ^ (7 - n)) + (x.val / 2 ^ (6 - n)) % 2) := by
            rw [hAdef]; ring
        _ = 2 ^ (n + 1) * x0.val + x.val / 2 ^ (6 - n) := by rw [hp, hd]
    simp only [pushBit, Fin.val_mk]
    change (2 * (A % 128) + (bitAt x (6 - n)).val) % 128
      = (2 ^ (n + 1) * x0.val + x.val / 2 ^ (7 - (n + 1))) % 128
    rw [hb, show 7 - (n + 1) = 6 - n by omega, ← hA]
    exact two_mod A ((x.val / 2 ^ (6 - n)) % 2)

/-- 七位同步（一般形式）：每个七位词把每个初态送到 `obs x`。 -/
theorem run7_eq_obs (m : Fin 16 → Fin 8)
    (hstep : ∀ (x : Fin 128) (b : Fin 2), nextSt m (obs m x) b = obs m (pushBit x b))
    (q : SpecSt m) (x : Fin 128) : run7 m q x = obs m x := by
  rw [run7, ← obs_fetch m q]
  have h := runAux_obs m hstep (fetchHist m q) x 7 (le_refl 7)
  rw [h]
  congr 1
  apply Fin.ext
  rw [Nat.sub_self, pow_zero, Nat.div_one]
  change (2 ^ 7 * (fetchHist m q).val + x.val) % 128 = x.val
  rw [show (2 : ℕ) ^ 7 = 128 by norm_num, Nat.add_comm, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt x.isLt]

/-- **七位同步**（甲）：每个七位词把全部 40 个初态送到同一个状态。 -/
theorem spec40_sync_A :
    ∀ (q : SpecStA) (x : Fin 128), run7 maskA q x = obs maskA x :=
  fun q x => run7_eq_obs maskA spec40_step_obs_A q x

/-- **七位同步**（乙）。 -/
theorem spec40_sync_B :
    ∀ (q : SpecStB) (x : Fin 128), run7 maskB q x = obs maskB x :=
  fun q x => run7_eq_obs maskB spec40_step_obs_B q x

/-- `runAux` 走过的是一条合法的带标号路径。 -/
theorem runAux_reach (m : Fin 16 → Fin 8) (q : SpecSt m) (x : Fin 128) :
    ∀ n : ℕ, Relation.ReflTransGen
      (fun a b : SpecSt m => nextSt m a 0 = b ∨ nextSt m a 1 = b)
      q (runAux m q x n) := by
  intro n
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    refine ih.tail ?_
    have hb : bitAt x (6 - n) = 0 ∨ bitAt x (6 - n) = 1 := by
      have hlt := (bitAt x (6 - n)).isLt
      omega
    rcases hb with h | h
    · left
      show nextSt m (runAux m q x n) 0 = runAux m q x (n + 1)
      rw [runAux, h]
    · right
      show nextSt m (runAux m q x n) 1 = runAux m q x (n + 1)
      rw [runAux, h]

/-- **强连通**（甲）：由七位同步 + 每个状态都是某个七位词的像推出。 -/
theorem spec40_stronglyConnected_A : QStronglyConnected stepA0 stepA1 := by
  intro p q
  have h := runAux_reach maskA p (fetchHist maskA q) 7
  have hx : runAux maskA p (fetchHist maskA q) 7 = q := by
    rw [← run7, spec40_sync_A p (fetchHist maskA q), obs_fetch]
  have h' : Relation.ReflTransGen (fun a b : SpecStA => stepA0 a = b ∨ stepA1 a = b) p q := by
    rwa [hx] at h
  exact h'

/-- **强连通**（乙）。 -/
theorem spec40_stronglyConnected_B : QStronglyConnected stepB0 stepB1 := by
  intro p q
  have h := runAux_reach maskB p (fetchHist maskB q) 7
  have hx : runAux maskB p (fetchHist maskB q) 7 = q := by
    rw [← run7, spec40_sync_B p (fetchHist maskB q), obs_fetch]
  have h' : Relation.ReflTransGen (fun a b : SpecStB => stepB0 a = b ∨ stepB1 a = b) p q := by
    rwa [hx] at h
  exact h'

end Sync

/-! ## 三、计数、平稳律与平稳分布 -/

section Stationary

/-- `s : Fin 8` 的 3 位 popcount。 -/
def pop3 (s : Fin 8) : ℕ := (s.val % 2) + ((s.val / 2) % 2) + ((s.val / 4) % 2)

/-- 状态 `q` 的七位历史原像个数。 -/
def fiberCard (m : Fin 16 → Fin 8) (q : SpecSt m) : ℕ :=
  (Finset.univ.filter (fun x : Fin 128 => obs m x = q)).card

/-- 平稳权：`π(q) = 2^(3-|mask w|)/128`（`|mask w| = pop3`）。 -/
def specPi (m : Fin 16 → Fin 8) (q : SpecSt m) : ℚ :=
  (2 : ℚ) ^ (3 - pop3 (m q.1.1)) / 128

def piA : SpecStA → ℚ := specPi maskA
def piB : SpecStB → ℚ := specPi maskB

/-- 甲机：每个状态恰有 `2^(3-|mask w|)` 个七位历史原像。 -/
theorem spec40_fiber_A :
    ∀ q : SpecStA, fiberCard maskA q = 2 ^ (3 - pop3 (maskA q.1.1)) := by
  decide

/-- 乙机：每个状态恰有 `2^(3-|mask w|)` 个七位历史原像。 -/
theorem spec40_fiber_B :
    ∀ q : SpecStB, fiberCard maskB q = 2 ^ (3 - pop3 (maskB q.1.1)) := by
  decide

/-- 平稳权等于归一化的原像个数（甲）。 -/
theorem spec40_pi_eq_fiber_A :
    ∀ q : SpecStA, piA q = (fiberCard maskA q : ℚ) / 128 := by
  intro q
  rw [spec40_fiber_A q]
  simp [piA, specPi]

/-- 平稳权等于归一化的原像个数（乙）。 -/
theorem spec40_pi_eq_fiber_B :
    ∀ q : SpecStB, piB q = (fiberCard maskB q : ℚ) / 128 := by
  intro q
  rw [spec40_fiber_B q]
  simp [piB, specPi]

/-- 计数形式的平稳方程（甲）：`2 * |fiber q| = Σ_{p→q} |fiber p|`（两条边合计）。 -/
theorem spec40_count_stat_A :
    ∀ q : SpecStA,
      (∑ p : SpecStA, fiberCard maskA p * (if stepA0 p = q then 1 else 0)) +
      (∑ p : SpecStA, fiberCard maskA p * (if stepA1 p = q then 1 else 0))
        = 2 * fiberCard maskA q := by
  decide

/-- 计数形式的平稳方程（乙）。 -/
theorem spec40_count_stat_B :
    ∀ q : SpecStB,
      (∑ p : SpecStB, fiberCard maskB p * (if stepB0 p = q then 1 else 0)) +
      (∑ p : SpecStB, fiberCard maskB p * (if stepB1 p = q then 1 else 0))
        = 2 * fiberCard maskB q := by
  decide

/-- 由原像计数得到 `π` 满足平稳方程（一般 `m`、`step0/step1`、`specPi` 的抽象引理）。 -/
theorem QIsStationary_of_fiberCount {Q : Type*} [Fintype Q] [DecidableEq Q]
    (step0 step1 : Q → Q) (fiber : Q → ℕ) (π : Q → ℚ)
    (hpi : ∀ q, π q = (fiber q : ℚ) / 128)
    (hcount : ∀ q,
      (∑ p, fiber p * (if step0 p = q then 1 else 0)) +
      (∑ p, fiber p * (if step1 p = q then 1 else 0)) = 2 * fiber q) :
    QIsStationary step0 step1 π := by
  intro q
  have hterm : ∀ (p : Q) (b : Q → Q),
      π p * (if b p = q then (1 : ℚ) else 0)
        = ((fiber p * (if b p = q then 1 else 0) : ℕ) : ℚ) / 128 := by
    intro p b
    rw [hpi p]
    by_cases hb : b p = q <;> simp [hb]
  have hsum : ∀ b : Q → Q,
      (∑ p, π p * (if b p = q then (1 : ℚ) else 0))
        = ((∑ p, fiber p * (if b p = q then 1 else 0) : ℕ) : ℚ) / 128 := by
    intro b
    rw [Finset.sum_congr rfl (fun p _ => hterm p b)]
    rw [← Finset.sum_div, ← Nat.cast_sum]
  change (∑ p, π p * (if step0 p = q then (1 : ℚ) else 0) +
      ∑ p, π p * (if step1 p = q then (1 : ℚ) else 0)) / 2 = π q
  rw [hsum step0, hsum step1, hpi q]
  have hc : ((∑ p, fiber p * (if step0 p = q then 1 else 0) : ℕ) : ℚ) +
      ((∑ p, fiber p * (if step1 p = q then 1 else 0) : ℕ) : ℚ)
      = 2 * (fiber q : ℚ) := by
    rw [← Nat.cast_add]
    exact_mod_cast hcount q
  rw [← add_div, hc]
  ring

/-- **平稳律**（甲）：`π(q) = 2^(3-|mask w|)/128` 是 `stepA0, stepA1` 的平稳分布。 -/
theorem spec40_stationary_A : QIsStationary stepA0 stepA1 piA :=
  QIsStationary_of_fiberCount stepA0 stepA1 (fiberCard maskA) piA
    spec40_pi_eq_fiber_A spec40_count_stat_A

/-- **平稳律**（乙）。 -/
theorem spec40_stationary_B : QIsStationary stepB0 stepB1 piB :=
  QIsStationary_of_fiberCount stepB0 stepB1 (fiberCard maskB) piB
    spec40_pi_eq_fiber_B spec40_count_stat_B

end Stationary

/-! ## 四、任意有限非空奇偶任务：后验均值与分布 -/

section Posterior

/-! ### 4.1 掩码与符号的有限计数 -/

/-- 符号位：`bitSign n i` 是 `n` 的第 `i` 位对应的 `±1`（位为 1 取 `+1`）。 -/
def bitSign (n i : ℕ) : ℚ := if (n / 2 ^ i) % 2 = 1 then (1 : ℚ) else -1

/-- 整数版符号位，用于有限计数（`ℤ` 的等式可判定归约）。 -/
def bsign (n i : ℕ) : ℤ := if (n / 2 ^ i) % 2 = 1 then (1 : ℤ) else -1

/-- 保存位 `s` 在掩码 `S` 指定的位上的符号乘积（`S` 的位 0,1,2 ↔ 滞后 5,6,7）。 -/
def gMaskI (S s : Fin 8) : ℤ :=
  (if (S.val / 1) % 2 = 1 then bsign s.val 0 else 1) *
  (if (S.val / 2) % 2 = 1 then bsign s.val 1 else 1) *
  (if (S.val / 4) % 2 = 1 then bsign s.val 2 else 1)

/-- 最近四位 `w` 在掩码 `T` 指定的位上的符号乘积（`T` 的位 0..3 ↔ 滞后 1..4）。 -/
def g4I (T w : Fin 16) : ℤ :=
  (if (T.val / 1) % 2 = 1 then bsign w.val 0 else 1) *
  (if (T.val / 2) % 2 = 1 then bsign w.val 1 else 1) *
  (if (T.val / 4) % 2 = 1 then bsign w.val 2 else 1) *
  (if (T.val / 8) % 2 = 1 then bsign w.val 3 else 1)

/-- `gMask` 的 `ℚ` 版本。 -/
def gMask (S s : Fin 8) : ℚ := (gMaskI S s : ℚ)

/-- `g4` 的 `ℚ` 版本。 -/
def g4 (T w : Fin 16) : ℚ := (g4I T w : ℚ)

/-- 掩码截断不改变 `gMask`（只读 `S` 指定的位）。 -/
theorem gMaskI_and_mask (S mw s : Fin 8) (h : S.val &&& (7 - mw.val) = 0) :
    gMaskI S (⟨s.val &&& mw.val, land_lt s mw⟩ : Fin 8) = gMaskI S s := by
  revert h; revert S mw s; decide

theorem gMask_and_mask (S mw s : Fin 8) (h : S.val &&& (7 - mw.val) = 0) :
    gMask S (⟨s.val &&& mw.val, land_lt s mw⟩ : Fin 8) = gMask S s := by
  unfold gMask
  rw [gMaskI_and_mask S mw s h]

/-- 非空 `S` 下，`gMask S` 在 8 个 `s` 上取 `+1` 与 `-1` 各 4 次。 -/
theorem gMaskI_card (S : Fin 8) (hS : S.val ≠ 0) :
    (Finset.univ.filter (fun s : Fin 8 => gMaskI S s = 1)).card = 4 ∧
    (Finset.univ.filter (fun s : Fin 8 => gMaskI S s = -1)).card = 4 := by
  revert hS; revert S; decide

/-- 非空 `T` 下，`g4 T` 在 16 个 `w` 上取 `+1` 与 `-1` 各 8 次。 -/
theorem g4I_card (T : Fin 16) (hT : T.val ≠ 0) :
    (Finset.univ.filter (fun w : Fin 16 => g4I T w = 1)).card = 8 ∧
    (Finset.univ.filter (fun w : Fin 16 => g4I T w = -1)).card = 8 := by
  revert hT; revert T; decide

theorem gMask_card (S : Fin 8) (hS : S.val ≠ 0) :
    (Finset.univ.filter (fun s : Fin 8 => gMask S s = 1)).card = 4 ∧
    (Finset.univ.filter (fun s : Fin 8 => gMask S s = -1)).card = 4 := by
  have h := gMaskI_card S hS
  have e1 : (Finset.univ.filter (fun s : Fin 8 => gMask S s = 1))
      = (Finset.univ.filter (fun s : Fin 8 => gMaskI S s = 1)) := by
    refine Finset.filter_congr (fun s _ => ?_)
    unfold gMask
    rw [Int.cast_eq_one]
  have e2 : (Finset.univ.filter (fun s : Fin 8 => gMask S s = -1))
      = (Finset.univ.filter (fun s : Fin 8 => gMaskI S s = -1)) := by
    refine Finset.filter_congr (fun s _ => ?_)
    unfold gMask
    rw [show (-1 : ℚ) = ((-1 : ℤ) : ℚ) by norm_num, Int.cast_inj]
  rw [e1, e2]; exact h

theorem g4_card (T : Fin 16) (hT : T.val ≠ 0) :
    (Finset.univ.filter (fun w : Fin 16 => g4 T w = 1)).card = 8 ∧
    (Finset.univ.filter (fun w : Fin 16 => g4 T w = -1)).card = 8 := by
  have h := g4I_card T hT
  have e1 : (Finset.univ.filter (fun w : Fin 16 => g4 T w = 1))
      = (Finset.univ.filter (fun w : Fin 16 => g4I T w = 1)) := by
    refine Finset.filter_congr (fun w _ => ?_)
    unfold g4
    rw [Int.cast_eq_one]
  have e2 : (Finset.univ.filter (fun w : Fin 16 => g4 T w = -1))
      = (Finset.univ.filter (fun w : Fin 16 => g4I T w = -1)) := by
    refine Finset.filter_congr (fun w _ => ?_)
    unfold g4
    rw [show (-1 : ℚ) = ((-1 : ℤ) : ℚ) by norm_num, Int.cast_inj]
  rw [e1, e2]; exact h

theorem gMaskI_eq_pm (S s : Fin 8) : gMaskI S s = 1 ∨ gMaskI S s = -1 := by
  revert S s; decide

theorem g4I_eq_pm (T w : Fin 16) : g4I T w = 1 ∨ g4I T w = -1 := by
  revert T w; decide

theorem gMask_eq_pm (S s : Fin 8) : gMask S s = 1 ∨ gMask S s = -1 := by
  have h := gMaskI_eq_pm S s
  unfold gMask
  rcases h with h | h
  · left; rw [h]; norm_num
  · right; rw [h]; norm_num

theorem g4_eq_pm (T w : Fin 16) : g4 T w = 1 ∨ g4 T w = -1 := by
  have h := g4I_eq_pm T w
  unfold g4
  rcases h with h | h
  · left; rw [h]; norm_num
  · right; rw [h]; norm_num

theorem gMask_ne_zero (S s : Fin 8) : gMask S s ≠ 0 := by
  rcases gMask_eq_pm S s with h | h <;> rw [h] <;> norm_num

theorem g4_ne_zero (T w : Fin 16) : g4 T w ≠ 0 := by
  rcases g4_eq_pm T w with h | h <;> rw [h] <;> norm_num

/-- 最近四位中由 `A` 决定的低掩码位（滞后 1..4 ↔ 位 0..3）。 -/
def lowMask (A : Finset ℕ) : Fin 16 :=
  ⟨(if 1 ∈ A then 1 else 0) + (if 2 ∈ A then 2 else 0) +
    (if 3 ∈ A then 4 else 0) + (if 4 ∈ A then 8 else 0), by
    split_ifs <;> omega⟩

/-- `A` 在滞后 5,6,7 上的掩码位。 -/
def lagMask (A : Finset ℕ) : Fin 8 :=
  ⟨(if 5 ∈ A then 1 else 0) + (if 6 ∈ A then 2 else 0) + (if 7 ∈ A then 4 else 0), by
    split_ifs <;> omega⟩

/-- `A` 是否含窗口外滞后（`0` 或 `≥ 8`）。 -/
abbrev isHigh (A : Finset ℕ) : Prop := 0 ∈ A ∨ 7 < A.sup id

/-- `.` 低掩码为零等价于 `A` 不含 1..4。 -/
theorem lowMask_eq_zero_iff (A : Finset ℕ) :
    lowMask A = 0 ↔ (1 ∉ A ∧ 2 ∉ A ∧ 3 ∉ A ∧ 4 ∉ A) := by
  constructor
  · intro h
    have hv : (lowMask A).val = 0 := by rw [h]; rfl
    simp only [lowMask, Fin.val_mk] at hv
    refine ⟨fun h1 => ?_, fun h2 => ?_, fun h3 => ?_, fun h4 => ?_⟩
    · simp only [h1, if_true] at hv; split_ifs at hv <;> omega
    · simp only [h2, if_true] at hv; split_ifs at hv <;> omega
    · simp only [h3, if_true] at hv; split_ifs at hv <;> omega
    · simp only [h4, if_true] at hv; split_ifs at hv <;> omega
  · intro h
    apply Fin.ext
    simp only [lowMask, Fin.val_mk, Fin.val_zero]
    have h1 : 1 ∉ A := h.1
    have h2 : 2 ∉ A := h.2.1
    have h3 : 3 ∉ A := h.2.2.1
    have h4 : 4 ∉ A := h.2.2.2
    simp [h1, h2, h3, h4]

/-- `.` 滞后掩码为零等价于 `A` 不含 5,6,7。 -/
theorem lagMask_eq_zero_iff (A : Finset ℕ) :
    lagMask A = 0 ↔ (5 ∉ A ∧ 6 ∉ A ∧ 7 ∉ A) := by
  constructor
  · intro h
    have hv : (lagMask A).val = 0 := by rw [h]; rfl
    simp only [lagMask, Fin.val_mk] at hv
    refine ⟨fun h5 => ?_, fun h6 => ?_, fun h7 => ?_⟩
    · simp only [h5, if_true] at hv; split_ifs at hv <;> omega
    · simp only [h6, if_true] at hv; split_ifs at hv <;> omega
    · simp only [h7, if_true] at hv; split_ifs at hv <;> omega
  · intro h
    apply Fin.ext
    simp only [lagMask, Fin.val_mk, Fin.val_zero]
    have h5 : 5 ∉ A := h.1
    have h6 : 6 ∉ A := h.2.1
    have h7 : 7 ∉ A := h.2.2
    simp [h5, h6, h7]

/-- 窗口内任务的闭式后验均值：含窗口外滞后为 0；否则若所需保存位齐全，
取由 `w` 与保存位算出的 `±1`；否则 0。 -/
def zVal (m : Fin 16 → Fin 8) (A : Finset ℕ) (q : SpecSt m) : ℚ :=
  if isHigh A then 0
  else if (lagMask A).val &&& (7 - (m q.1.1).val) = 0 then
    g4 (lowMask A) q.1.1 * gMask (lagMask A) q.1.2
  else 0

/-- `zVal` 在 `mkSt m w s` 上的展开。 -/
theorem zVal_mkSt (m : Fin 16 → Fin 8) (A : Finset ℕ) (w : Fin 16) (s : Fin 8) :
    zVal m A (mkSt m w s) =
      (if isHigh A then 0
       else if (lagMask A).val &&& (7 - (m w).val) = 0 then
         g4 (lowMask A) w * gMask (lagMask A) s
       else 0) := by
  unfold zVal
  by_cases hout : isHigh A
  · simp [hout]
  · simp only [hout, if_false]
    by_cases hsub : (lagMask A).val &&& (7 - (m w).val) = 0
    · have h1 : (mkSt m w s).1.1 = w := rfl
      have h2 : (mkSt m w s).1.2 = (⟨s.val &&& (m w).val, land_lt s (m w)⟩ : Fin 8) := rfl
      rw [h1, h2, gMask_and_mask (lagMask A) (m w) s hsub]
    · have h1 : (mkSt m w s).1.1 = w := rfl
      rw [h1]
      simp [hsub]

/-- 列 `w` 是否保存 `S` 指定的所有位。 -/
abbrev condS (m : Fin 16 → Fin 8) (S : Fin 8) (w : Fin 16) : Prop :=
  S.val &&& (7 - (m w).val) = 0

/-- `S` 被掩码表 `m` 保存的列数：`m_S = #{w : S ⊆ mask(w)}`。 -/
def mLag (m : Fin 16 → Fin 8) (S : Fin 8) : ℕ :=
  (Finset.univ.filter (condS m S)).card

theorem mLag_zero (m : Fin 16 → Fin 8) : mLag m 0 = 16 := by
  unfold mLag
  have h : (Finset.univ.filter (fun w : Fin 16 => (0 : Fin 8).val &&& (7 - (m w).val) = 0))
      = Finset.univ := by
    refine Finset.filter_true_of_mem (fun w _ => ?_)
    norm_num
  rw [h, Finset.card_univ, Fintype.card_fin]

/-- 有限和的指示函数形式：`Σ_{w : Fin 16} if p w then c else 0 = c * #p`。 -/
theorem sum_ite_card16 (p : Fin 16 → Prop) [DecidablePred p] (c : ℚ) :
    (∑ w : Fin 16, if p w then c else 0) = c * ((Finset.univ.filter p).card : ℚ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- 有限和的指示函数形式（`Fin 8`）。 -/
theorem sum_ite_card8 (p : Fin 8 → Prop) [DecidablePred p] (c : ℚ) :
    (∑ s : Fin 8, if p s then c else 0) = c * ((Finset.univ.filter p).card : ℚ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- 0/1 指示和等于过滤集基数（`Fin 8`）。 -/
theorem sum_boole8 (p : Fin 8 → Prop) [DecidablePred p] :
    (∑ s : Fin 8, if p s then (1 : ℚ) else 0) = ((Finset.univ.filter p).card : ℚ) := by
  simpa using Finset.sum_boole (R := ℚ) p (Finset.univ : Finset (Fin 8))

/-- 0/1 指示和等于过滤集基数（`Fin 16`）。 -/
theorem sum_boole16 (p : Fin 16 → Prop) [DecidablePred p] :
    (∑ w : Fin 16, if p w then (1 : ℚ) else 0) = ((Finset.univ.filter p).card : ℚ) := by
  simpa using Finset.sum_boole (R := ℚ) p (Finset.univ : Finset (Fin 16))

/-! ### 4.2 七位历史推前与后验分布 -/

/-- 状态的七位历史原像计数之和为 128。 -/
theorem sum_fiberCard (m : Fin 16 → Fin 8) :
    (∑ q : SpecSt m, fiberCard m q) = 128 := by
  have h := Finset.sum_fiberwise (Finset.univ : Finset (Fin 128)) (obs m)
    (fun _ : Fin 128 => (1 : ℕ))
  simpa [fiberCard] using h

/-- 平稳权之和为 1。 -/
theorem spec40_pi_sum_A : (∑ q : SpecStA, piA q) = 1 := by
  have h := sum_fiberCard maskA
  calc (∑ q : SpecStA, piA q)
      = ∑ q : SpecStA, (fiberCard maskA q : ℚ) / 128 := by
        refine Finset.sum_congr rfl (fun q _ => ?_); exact spec40_pi_eq_fiber_A q
    _ = ((∑ q : SpecStA, fiberCard maskA q : ℕ) : ℚ) / 128 := by
        rw [← Finset.sum_div, ← Nat.cast_sum]
    _ = 1 := by rw [h]; norm_num

theorem spec40_pi_sum_B : (∑ q : SpecStB, piB q) = 1 := by
  have h := sum_fiberCard maskB
  calc (∑ q : SpecStB, piB q)
      = ∑ q : SpecStB, (fiberCard maskB q : ℚ) / 128 := by
        refine Finset.sum_congr rfl (fun q _ => ?_); exact spec40_pi_eq_fiber_B q
    _ = ((∑ q : SpecStB, fiberCard maskB q : ℕ) : ℚ) / 128 := by
        rw [← Finset.sum_div, ← Nat.cast_sum]
    _ = 1 := by rw [h]; norm_num

/-- 推前公式：`Σ_q π(q) F(q) = (1/128) Σ_x F(obs x)`。 -/
theorem sum_pi_mul_of (m : Fin 16 → Fin 8)
    (hpi : ∀ q : SpecSt m, specPi m q = (fiberCard m q : ℚ) / 128)
    (F : SpecSt m → ℚ) :
    (∑ q : SpecSt m, specPi m q * F q) = (1 / 128) * ∑ x : Fin 128, F (obs m x) := by
  have hfib := Finset.sum_fiberwise (Finset.univ : Finset (Fin 128)) (obs m)
    (fun x => F (obs m x))
  have hinner : ∀ q : SpecSt m,
      (∑ x ∈ Finset.univ.filter (fun x : Fin 128 => obs m x = q), F (obs m x))
        = (fiberCard m q : ℚ) * F q := by
    intro q
    have hc : (Finset.univ.filter (fun x : Fin 128 => obs m x = q)).card = fiberCard m q := rfl
    calc (∑ x ∈ Finset.univ.filter (fun x : Fin 128 => obs m x = q), F (obs m x))
        = ∑ x ∈ Finset.univ.filter (fun x : Fin 128 => obs m x = q), F q := by
          refine Finset.sum_congr rfl (fun x hx => ?_)
          rw [(Finset.mem_filter.mp hx).2]
      _ = (fiberCard m q : ℚ) * F q := by
          rw [Finset.sum_const, nsmul_eq_mul, hc]
  calc (∑ q : SpecSt m, specPi m q * F q)
      = ∑ q : SpecSt m, ((fiberCard m q : ℚ) / 128) * F q := by
          refine Finset.sum_congr rfl (fun q _ => ?_); rw [hpi q]
    _ = (1 / 128) * ∑ q : SpecSt m, (fiberCard m q : ℚ) * F q := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun q _ => ?_); ring
    _ = (1 / 128) * ∑ x : Fin 128, F (obs m x) := by
          congr 1
          rw [← hfib]
          exact Finset.sum_congr rfl (fun q _ => (hinner q).symm)

/-- `Fin 128 ≃ Fin 16 × Fin 8`：`x ↦ (x % 16, x / 16)`。 -/
def histEquiv : Fin 128 ≃ Fin 16 × Fin 8 where
  toFun x := (⟨x.val % 16, Nat.mod_lt _ (by norm_num)⟩, ⟨x.val / 16, by omega⟩)
  invFun p := ⟨p.1.val + 16 * p.2.val, by
    have h1 : p.1.val < 16 := p.1.isLt
    have h2 : p.2.val < 8 := p.2.isLt
    omega⟩
  left_inv x := by
    apply Fin.ext
    change x.val % 16 + 16 * (x.val / 16) = x.val
    rw [Nat.add_comm]
    exact Nat.div_add_mod x.val 16
  right_inv p := by
    apply Prod.ext
    · apply Fin.ext
      change (p.1.val + 16 * p.2.val) % 16 = p.1.val
      omega
    · apply Fin.ext
      change (p.1.val + 16 * p.2.val) / 16 = p.2.val
      omega

/-- `obs` 在配对历史 `w + 16 s` 上等于 `mkSt m w s`。 -/
theorem obs_pair (m : Fin 16 → Fin 8) (w : Fin 16) (s : Fin 8) :
    obs m (⟨w.val + 16 * s.val, by
      have h1 : w.val < 16 := w.isLt
      have h2 : s.val < 8 := s.isLt
      omega⟩ : Fin 128) = mkSt m w s := by
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    change (w.val + 16 * s.val) % 16 = w.val
    omega
  · apply Fin.ext
    change (⟨(w.val + 16 * s.val) / 16, by omega⟩ : Fin 8).val
        &&& (m ⟨(w.val + 16 * s.val) % 16, Nat.mod_lt _ (by norm_num)⟩).val
      = s.val &&& (m w).val
    have hw : (⟨(w.val + 16 * s.val) % 16, Nat.mod_lt _ (by norm_num)⟩ : Fin 16) = w := by
      apply Fin.ext
      change (w.val + 16 * s.val) % 16 = w.val
      omega
    have hs : (⟨(w.val + 16 * s.val) / 16, by omega⟩ : Fin 8) = s := by
      apply Fin.ext
      change (w.val + 16 * s.val) / 16 = s.val
      omega
    rw [hw, hs]

/-- 把对 128 个七位历史的和换成对 `(w, s)` 的双重和。 -/
theorem sum_obs_eq_pair (m : Fin 16 → Fin 8) (F : SpecSt m → ℚ) :
    (∑ x : Fin 128, F (obs m x)) = ∑ w : Fin 16, ∑ s : Fin 8, F (mkSt m w s) := by
  have hprod : (∑ p : Fin 16 × Fin 8, F (mkSt m p.1 p.2))
      = ∑ w : Fin 16, ∑ s : Fin 8, F (mkSt m w s) :=
    Fintype.sum_prod_type (fun p : Fin 16 × Fin 8 => F (mkSt m p.1 p.2))
  rw [← hprod]
  refine Fintype.sum_equiv histEquiv (fun x => F (obs m x))
    (fun p => F (mkSt m p.1 p.2)) ?_
  intro x
  have h : obs m x = mkSt m (histEquiv x).1 (histEquiv x).2 := by
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext; rfl
    · apply Fin.ext; rfl
  rw [h]

/-- 任务 `A` 的后验均值落在 `v` 的概率（按平稳律 `π`）。 -/
def probZ (m : Fin 16 → Fin 8) (A : Finset ℕ) (v : ℚ) : ℚ :=
  ∑ q : SpecSt m, specPi m q * (if zVal m A q = v then (1 : ℚ) else 0)

/-- 内层和（固定最近四位 `w`，对 8 个保存位模式求和）。 -/
def innerZ (m : Fin 16 → Fin 8) (A : Finset ℕ) (v : ℚ) (w : Fin 16) : ℚ :=
  ∑ s : Fin 8, if zVal m A (mkSt m w s) = v then (1 : ℚ) else 0

/-- 概率的推前表示：`probZ = (1/128) Σ_w innerZ`。 -/
theorem probZ_eq_of (m : Fin 16 → Fin 8)
    (hpi : ∀ q : SpecSt m, specPi m q = (fiberCard m q : ℚ) / 128)
    (A : Finset ℕ) (v : ℚ) :
    probZ m A v = (1 / 128) * ∑ w : Fin 16, innerZ m A v w := by
  unfold probZ
  rw [sum_pi_mul_of m hpi]
  congr 1
  change (∑ x : Fin 128, (fun q => if zVal m A q = v then (1 : ℚ) else 0) (obs m x))
      = ∑ w : Fin 16, innerZ m A v w
  rw [sum_obs_eq_pair m (fun q => if zVal m A q = v then (1 : ℚ) else 0)]
  rfl

/-! ### 4.3 窗口内分布 -/

theorem sum_const_fin8 (c : ℚ) : (∑ _s : Fin 8, c) = 8 * c := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

theorem sum_const_fin16 (c : ℚ) : (∑ _w : Fin 16, c) = 16 * c := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

/-- 所需位齐全时，`zVal` 在 `mkSt m w s` 上等于低因子乘保存位因子。 -/
theorem zVal_of_cond (m : Fin 16 → Fin 8) (A : Finset ℕ) (hout : ¬ isHigh A) (w : Fin 16)
    (hcond : (lagMask A).val &&& (7 - (m w).val) = 0) (s : Fin 8) :
    zVal m A (mkSt m w s) = g4 (lowMask A) w * gMask (lagMask A) s := by
  rw [zVal_mkSt]
  simp [hout, hcond]

/-- 非空掩码、所需位齐全时，`innerZ _ 1 w = 4`。 -/
theorem innerZ_pos_sub (m : Fin 16 → Fin 8) (A : Finset ℕ) (hout : ¬ isHigh A)
    (hS : lagMask A ≠ 0) (w : Fin 16)
    (hcond : (lagMask A).val &&& (7 - (m w).val) = 0) :
    innerZ m A 1 w = 4 := by
  have hSval : (lagMask A).val ≠ 0 := by
    intro h; exact hS (Fin.ext (by simpa using h))
  unfold innerZ
  rw [Finset.sum_congr rfl (fun s _ => by rw [zVal_of_cond m A hout w hcond s])]
  have hpt : ∀ s : Fin 8,
      (if g4 (lowMask A) w * gMask (lagMask A) s = 1 then (1 : ℚ) else 0)
        = (if gMask (lagMask A) s = g4 (lowMask A) w then (1 : ℚ) else 0) := by
    intro s
    rcases g4_eq_pm (lowMask A) w with hc | hc <;> rw [hc]
    · by_cases h : gMask (lagMask A) s = 1
      · rw [if_pos (by rw [h]; norm_num), if_pos h]
      · rw [if_neg (by intro hh; apply h; linarith), if_neg h]
    · by_cases h : gMask (lagMask A) s = -1
      · rw [if_pos (by rw [h]; norm_num), if_pos h]
      · rw [if_neg (by intro hh; apply h; linarith), if_neg h]
  rw [Finset.sum_congr rfl (fun s _ => hpt s)]
  rcases g4_eq_pm (lowMask A) w with hc | hc
  · rw [hc, sum_boole8 (fun s : Fin 8 => gMask (lagMask A) s = 1),
      (gMask_card (lagMask A) hSval).1]
    norm_num
  · rw [hc, sum_boole8 (fun s : Fin 8 => gMask (lagMask A) s = -1),
      (gMask_card (lagMask A) hSval).2]
    norm_num

/-- 非空掩码、所需位齐全时，`innerZ _ (-1) w = 4`。 -/
theorem innerZ_neg_sub (m : Fin 16 → Fin 8) (A : Finset ℕ) (hout : ¬ isHigh A)
    (hS : lagMask A ≠ 0) (w : Fin 16)
    (hcond : (lagMask A).val &&& (7 - (m w).val) = 0) :
    innerZ m A (-1) w = 4 := by
  have hSval : (lagMask A).val ≠ 0 := by
    intro h; exact hS (Fin.ext (by simpa using h))
  unfold innerZ
  rw [Finset.sum_congr rfl (fun s _ => by rw [zVal_of_cond m A hout w hcond s])]
  have hpt : ∀ s : Fin 8,
      (if g4 (lowMask A) w * gMask (lagMask A) s = -1 then (1 : ℚ) else 0)
        = (if gMask (lagMask A) s = -(g4 (lowMask A) w) then (1 : ℚ) else 0) := by
    intro s
    rcases g4_eq_pm (lowMask A) w with hc | hc <;> rw [hc]
    · by_cases h : gMask (lagMask A) s = -1
      · rw [if_pos (by rw [h]; norm_num), if_pos (by norm_num; exact h)]
      · rw [if_neg (by intro hh; apply h; linarith), if_neg (by intro hh; apply h; linarith)]
    · by_cases h : gMask (lagMask A) s = 1
      · rw [if_pos (by rw [h]; norm_num), if_pos (by norm_num; exact h)]
      · rw [if_neg (by intro hh; apply h; linarith), if_neg (by intro hh; apply h; linarith)]
  rw [Finset.sum_congr rfl (fun s _ => hpt s)]
  rcases g4_eq_pm (lowMask A) w with hc | hc
  · rw [hc, sum_boole8 (fun s : Fin 8 => gMask (lagMask A) s = -1),
      (gMask_card (lagMask A) hSval).2]
    norm_num
  · rw [hc, show -(-1 : ℚ) = 1 by norm_num,
      sum_boole8 (fun s : Fin 8 => gMask (lagMask A) s = 1),
      (gMask_card (lagMask A) hSval).1]
    norm_num

/-- 所需位齐全时，`innerZ _ 0 w = 0`。 -/
theorem innerZ_zero_sub (m : Fin 16 → Fin 8) (A : Finset ℕ) (hout : ¬ isHigh A)
    (w : Fin 16) (hcond : (lagMask A).val &&& (7 - (m w).val) = 0) :
    innerZ m A 0 w = 0 := by
  unfold innerZ
  rw [Finset.sum_congr rfl (fun s _ => by rw [zVal_of_cond m A hout w hcond s])]
  have hzero : ∀ s : Fin 8,
      (if g4 (lowMask A) w * gMask (lagMask A) s = 0 then (1 : ℚ) else 0) = 0 := by
    intro s
    rw [if_neg (mul_ne_zero (g4_ne_zero _ _) (gMask_ne_zero _ _))]
  rw [Finset.sum_congr rfl (fun s _ => hzero s)]
  simp

/-- 所需位不齐全时，`zVal` 恒为 0，故内层和为 `(0,0,8)`。 -/
theorem innerZ_not_cond (m : Fin 16 → Fin 8) (A : Finset ℕ) (hout : ¬ isHigh A) (w : Fin 16)
    (hcond : ¬ ((lagMask A).val &&& (7 - (m w).val) = 0)) :
    innerZ m A 1 w = 0 ∧ innerZ m A (-1) w = 0 ∧ innerZ m A 0 w = 8 := by
  have hz : ∀ s : Fin 8, zVal m A (mkSt m w s) = 0 := by
    intro s; rw [zVal_mkSt]; simp [hout, hcond]
  have hsum : ∀ v : ℚ,
      innerZ m A v w = ∑ s : Fin 8, if (0 : ℚ) = v then (1 : ℚ) else 0 := by
    intro v; unfold innerZ
    refine Finset.sum_congr rfl (fun s _ => ?_); rw [hz s]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum 1]; norm_num
  · rw [hsum (-1)]; norm_num
  · rw [hsum 0]
    have : ∀ s : Fin 8, (if (0 : ℚ) = 0 then (1 : ℚ) else 0) = 1 := by intro s; norm_num
    rw [Finset.sum_congr rfl (fun s _ => this s), sum_const_fin8]; norm_num

/-- 掩码全空（`lagMask A = 0`）时，内层和由 `g4` 决定。 -/
theorem innerZ_low (m : Fin 16 → Fin 8) (A : Finset ℕ) (hout : ¬ isHigh A)
    (hS : lagMask A = 0) (w : Fin 16) :
    innerZ m A 1 w = (if g4 (lowMask A) w = 1 then 8 else 0) ∧
    innerZ m A (-1) w = (if g4 (lowMask A) w = -1 then 8 else 0) ∧
    innerZ m A 0 w = 0 := by
  have hcond : (lagMask A).val &&& (7 - (m w).val) = 0 := by rw [hS]; norm_num
  have hz : ∀ s : Fin 8, zVal m A (mkSt m w s) = g4 (lowMask A) w := by
    intro s
    rw [zVal_of_cond m A hout w hcond s, hS]
    have h0 : gMask 0 s = 1 := by unfold gMask gMaskI; norm_num
    rw [h0, mul_one]
  have hsum : ∀ v : ℚ, innerZ m A v w = ∑ s : Fin 8,
      if g4 (lowMask A) w = v then (1 : ℚ) else 0 := by
    intro v; unfold innerZ
    refine Finset.sum_congr rfl (fun s _ => ?_); rw [hz s]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum 1]
    by_cases hc : g4 (lowMask A) w = 1
    · have : ∀ s : Fin 8, (if g4 (lowMask A) w = 1 then (1 : ℚ) else 0) = 1 := by
        intro s; rw [if_pos hc]
      rw [Finset.sum_congr rfl (fun s _ => this s), sum_const_fin8]
      simp [hc]
    · have : ∀ s : Fin 8, (if g4 (lowMask A) w = 1 then (1 : ℚ) else 0) = 0 := by
        intro s; rw [if_neg hc]
      rw [Finset.sum_congr rfl (fun s _ => this s)]
      simp [hc]
  · rw [hsum (-1)]
    by_cases hc : g4 (lowMask A) w = -1
    · have : ∀ s : Fin 8, (if g4 (lowMask A) w = -1 then (1 : ℚ) else 0) = 1 := by
        intro s; rw [if_pos hc]
      rw [Finset.sum_congr rfl (fun s _ => this s), sum_const_fin8]
      simp [hc]
    · have : ∀ s : Fin 8, (if g4 (lowMask A) w = -1 then (1 : ℚ) else 0) = 0 := by
        intro s; rw [if_neg hc]
      rw [Finset.sum_congr rfl (fun s _ => this s)]
      simp [hc]
  · rw [hsum 0]
    have hne : g4 (lowMask A) w ≠ 0 := g4_ne_zero _ _
    have : ∀ s : Fin 8, (if g4 (lowMask A) w = 0 then (1 : ℚ) else 0) = 0 := by
      intro s; rw [if_neg hne]
    rw [Finset.sum_congr rfl (fun s _ => this s)]
    simp

/-- 概率的闭式：`pLag m A = P(A 中所有需保存位都被保存)`（窗口外为 0）。 -/
def pLag (m : Fin 16 → Fin 8) (A : Finset ℕ) : ℚ :=
  if isHigh A then 0 else (mLag m (lagMask A) : ℚ) / 16

/-- 窗口内、`lagMask A = 0`（即 `A ⊆ {1..4}`）时的分布。 -/
theorem spec40_law_low (m : Fin 16 → Fin 8)
    (hpi : ∀ q : SpecSt m, specPi m q = (fiberCard m q : ℚ) / 128)
    (A : Finset ℕ) (hA : A.Nonempty) (hout : ¬ isHigh A) (hS : lagMask A = 0) :
    probZ m A 1 = 1 / 2 ∧ probZ m A (-1) = 1 / 2 ∧ probZ m A 0 = 0 := by
  have hT : lowMask A ≠ 0 := by
    intro hT
    have hlow := (lowMask_eq_zero_iff A).mp hT
    have hlag := (lagMask_eq_zero_iff A).mp hS
    obtain ⟨k, hk⟩ := hA
    have hk0 : k ≠ 0 := by intro h; exact hout (Or.inl (h ▸ hk))
    have hk7 : k ≤ 7 := by
      have hle : k ≤ A.sup id := Finset.le_sup (f := id) hk
      have hsup : A.sup id ≤ 7 := Nat.le_of_not_lt (fun h => hout (Or.inr h))
      omega
    interval_cases k <;> simp_all
  have hTval : (lowMask A).val ≠ 0 := by
    intro h; exact hT (Fin.ext (by simpa using h))
  have hc : ∀ w : Fin 16, (lagMask A).val &&& (7 - (m w).val) = 0 := by
    intro w; rw [hS]; norm_num
  have hp1 : probZ m A 1 = (1 / 128) * ∑ w : Fin 16, innerZ m A 1 w :=
    probZ_eq_of m hpi A 1
  have hpm : probZ m A (-1) = (1 / 128) * ∑ w : Fin 16, innerZ m A (-1) w :=
    probZ_eq_of m hpi A (-1)
  have hp0 : probZ m A 0 = (1 / 128) * ∑ w : Fin 16, innerZ m A 0 w :=
    probZ_eq_of m hpi A 0
  have hg1 : (∑ w : Fin 16, (if g4 (lowMask A) w = 1 then (8 : ℚ) else 0))
      = 8 * ((Finset.univ.filter (fun w : Fin 16 => g4 (lowMask A) w = 1)).card : ℚ) :=
    sum_ite_card16 (fun w : Fin 16 => g4 (lowMask A) w = 1) 8
  have hgm : (∑ w : Fin 16, (if g4 (lowMask A) w = -1 then (8 : ℚ) else 0))
      = 8 * ((Finset.univ.filter (fun w : Fin 16 => g4 (lowMask A) w = -1)).card : ℚ) :=
    sum_ite_card16 (fun w : Fin 16 => g4 (lowMask A) w = -1) 8
  rw [hp1]
  have hs1 : (∑ w : Fin 16, innerZ m A 1 w)
      = ∑ w : Fin 16, (if g4 (lowMask A) w = 1 then (8 : ℚ) else 0) := by
    refine Finset.sum_congr rfl (fun w _ => ?_)
    exact (innerZ_low m A hout hS w).1
  rw [hs1, hg1, (g4_card (lowMask A) hTval).1]
  norm_num
  rw [hpm]
  have hsm : (∑ w : Fin 16, innerZ m A (-1) w)
      = ∑ w : Fin 16, (if g4 (lowMask A) w = -1 then (8 : ℚ) else 0) := by
    refine Finset.sum_congr rfl (fun w _ => ?_)
    exact (innerZ_low m A hout hS w).2.1
  rw [hsm, hgm, (g4_card (lowMask A) hTval).2]
  norm_num
  rw [hp0]
  have hs0 : (∑ w : Fin 16, innerZ m A 0 w) = 0 := by
    rw [Finset.sum_congr rfl (fun w _ => (innerZ_low m A hout hS w).2.2)]
    simp
  rw [hs0]
  norm_num

/-- 窗口内、`lagMask A ≠ 0` 时的分布（由 7 个计数 `m_S` 决定）。 -/
theorem spec40_law_mid (m : Fin 16 → Fin 8)
    (hpi : ∀ q : SpecSt m, specPi m q = (fiberCard m q : ℚ) / 128)
    (A : Finset ℕ) (hout : ¬ isHigh A) (hS : lagMask A ≠ 0) :
    probZ m A 1 = (mLag m (lagMask A) : ℚ) / 32 ∧
    probZ m A (-1) = (mLag m (lagMask A) : ℚ) / 32 ∧
    probZ m A 0 = 1 - (mLag m (lagMask A) : ℚ) / 16 := by
  have hsum1 : (∑ w : Fin 16, innerZ m A 1 w)
      = ∑ w : Fin 16, (if condS m (lagMask A) w then (4 : ℚ) else 0) := by
    refine Finset.sum_congr rfl (fun w _ => ?_)
    by_cases hw : condS m (lagMask A) w
    · rw [if_pos hw, innerZ_pos_sub m A hout hS w hw]
    · rw [if_neg hw, (innerZ_not_cond m A hout w hw).1]
  have hsumm : (∑ w : Fin 16, innerZ m A (-1) w)
      = ∑ w : Fin 16, (if condS m (lagMask A) w then (4 : ℚ) else 0) := by
    refine Finset.sum_congr rfl (fun w _ => ?_)
    by_cases hw : condS m (lagMask A) w
    · rw [if_pos hw, innerZ_neg_sub m A hout hS w hw]
    · rw [if_neg hw, (innerZ_not_cond m A hout w hw).2.1]
  have hsum0 : (∑ w : Fin 16, innerZ m A 0 w)
      = ∑ w : Fin 16, (if condS m (lagMask A) w then (0 : ℚ) else 8) := by
    refine Finset.sum_congr rfl (fun w _ => ?_)
    by_cases hw : condS m (lagMask A) w
    · rw [if_pos hw, innerZ_zero_sub m A hout w hw]
    · rw [if_neg hw, (innerZ_not_cond m A hout w hw).2.2]
  have hcard : (Finset.univ.filter (condS m (lagMask A))).card = mLag m (lagMask A) := rfl
  have hsumCond : (∑ w : Fin 16, (if condS m (lagMask A) w then (4 : ℚ) else 0))
      = 4 * (mLag m (lagMask A) : ℚ) := by
    rw [sum_ite_card16 (condS m (lagMask A)) 4, hcard]
  have hnotCond : (Finset.univ.filter (fun w => ¬ condS m (lagMask A) w)).card
      = 16 - mLag m (lagMask A) := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 16))) (condS m (lagMask A))
    rw [Finset.card_univ, Fintype.card_fin, hcard] at h
    omega
  have hsum0' : (∑ w : Fin 16, (if condS m (lagMask A) w then (0 : ℚ) else 8))
      = 8 * ((Finset.univ.filter (fun w => ¬ condS m (lagMask A) w)).card : ℚ) := by
    have h : (∑ w : Fin 16, (if condS m (lagMask A) w then (0 : ℚ) else 8))
        = ∑ w : Fin 16, (if ¬ condS m (lagMask A) w then (8 : ℚ) else 0) := by
      refine Finset.sum_congr rfl (fun w _ => ?_)
      by_cases hw : condS m (lagMask A) w <;> simp [hw]
    rw [h]
    exact sum_ite_card16 (fun w => ¬ condS m (lagMask A) w) 8
  have hp1 := probZ_eq_of m hpi A 1
  have hpm := probZ_eq_of m hpi A (-1)
  have hp0 := probZ_eq_of m hpi A 0
  refine ⟨?_, ?_, ?_⟩
  · rw [hp1, hsum1, hsumCond]; ring
  · rw [hpm, hsumm, hsumCond]; ring
  · rw [hp0, hsum0, hsum0', hnotCond]
    have hle : mLag m (lagMask A) ≤ 16 := by
      unfold mLag
      exact le_trans (Finset.card_filter_le _ _) (by simp)
    rw [Nat.cast_sub hle]
    ring

/-- **后验分布主定理（单机）**：对任意非空有限 `A`，`Z_A` 在 `{-1,0,1}` 上的分布为
`P(+1)=P(-1)=pLag/2`、`P(0)=1-pLag`。 -/
theorem spec40_parity_law (m : Fin 16 → Fin 8)
    (hpi : ∀ q : SpecSt m, specPi m q = (fiberCard m q : ℚ) / 128)
    (A : Finset ℕ) (hA : A.Nonempty) :
    probZ m A 1 = pLag m A / 2 ∧
    probZ m A (-1) = pLag m A / 2 ∧
    probZ m A 0 = 1 - pLag m A := by
  by_cases hout : isHigh A
  · have hz : ∀ q : SpecSt m, zVal m A q = 0 := by
      intro q; unfold zVal; simp [hout]
    have hp : ∀ v : ℚ, probZ m A v = (1 / 128) * ∑ w : Fin 16, innerZ m A v w :=
      fun v => probZ_eq_of m hpi A v
    have h1 : probZ m A 1 = 0 := by
      rw [hp 1]
      have : ∀ w : Fin 16, innerZ m A 1 w = 0 := by
        intro w; unfold innerZ
        have h : ∀ s : Fin 8,
            (if zVal m A (mkSt m w s) = 1 then (1 : ℚ) else 0) = 0 := by
          intro s; rw [hz]; norm_num
        rw [Finset.sum_congr rfl (fun s _ => h s)]; simp
      rw [Finset.sum_congr rfl (fun w _ => this w)]; simp
    have hm1 : probZ m A (-1) = 0 := by
      rw [hp (-1)]
      have : ∀ w : Fin 16, innerZ m A (-1) w = 0 := by
        intro w; unfold innerZ
        have h : ∀ s : Fin 8,
            (if zVal m A (mkSt m w s) = -1 then (1 : ℚ) else 0) = 0 := by
          intro s; rw [hz]; norm_num
        rw [Finset.sum_congr rfl (fun s _ => h s)]; simp
      rw [Finset.sum_congr rfl (fun w _ => this w)]; simp
    have h0 : probZ m A 0 = 1 := by
      rw [hp 0]
      have : ∀ w : Fin 16, innerZ m A 0 w = 8 := by
        intro w; unfold innerZ
        have h : ∀ s : Fin 8,
            (if zVal m A (mkSt m w s) = 0 then (1 : ℚ) else 0) = 1 := by
          intro s; rw [hz]; norm_num
        rw [Finset.sum_congr rfl (fun s _ => h s), sum_const_fin8]; norm_num
      rw [Finset.sum_congr rfl (fun w _ => this w), sum_const_fin16]; norm_num
    simp [pLag, hout, h1, hm1, h0]
  · have hpLag : pLag m A = (mLag m (lagMask A) : ℚ) / 16 := by simp [pLag, hout]
    by_cases hS : lagMask A = 0
    · have hl := spec40_law_low m hpi A hA hout hS
      rw [hpLag, hS, mLag_zero]
      refine ⟨?_, ?_, ?_⟩
      · rw [hl.1]; norm_num
      · rw [hl.2.1]; norm_num
      · rw [hl.2.2]; norm_num
    · have hm := spec40_law_mid m hpi A hout hS
      rw [hpLag]
      refine ⟨?_, ?_, ?_⟩
      · rw [hm.1]; ring
      · rw [hm.2.1]; ring
      · rw [hm.2.2]

/-! ### 4.4 两机逐题相同 -/

/-- 两台机器的 7 个掩码计数 `m_S` 完全相同（`S` 为滞后 5,6,7 的非空子集：位掩码 1..7）。 -/
theorem spec40_mLag_eq : ∀ S : Fin 8, mLag maskA S = mLag maskB S := by
  decide

/-- 两台机器 `pLag` 相同，从而所有奇偶题的 `Z_A` 分布相同。 -/
theorem spec40_pLag_eq (A : Finset ℕ) : pLag maskA A = pLag maskB A := by
  unfold pLag
  rw [spec40_mLag_eq (lagMask A)]

/-- **127 题定律 / 任意有限非空奇偶任务**：两机的后验均值 `Z_A` 在 `{-1,0,1}` 上
逐题同分布；特别 `e_A`、最优猜对率、互信息相同。 -/
theorem spec40_all_parity_laws (A : Finset ℕ) (hA : A.Nonempty) :
    probZ maskA A 1 = probZ maskB A 1 ∧
    probZ maskA A (-1) = probZ maskB A (-1) ∧
    probZ maskA A 0 = probZ maskB A 0 := by
  have hA' := spec40_parity_law maskA spec40_pi_eq_fiber_A A hA
  have hB' := spec40_parity_law maskB spec40_pi_eq_fiber_B A hA
  have hp := spec40_pLag_eq A
  rw [hA'.1, hB'.1, hA'.2.1, hB'.2.1, hA'.2.2, hB'.2.2, hp]
  exact ⟨rfl, rfl, rfl⟩

/-- 7 个掩码计数表：`m_S = #{w : S ⊆ mask(w)}`（`S` 的位 0,1,2 ↔ 滞后 5,6,7）。 -/
theorem spec40_mLag_table :
    mLag maskA 1 = 10 ∧ mLag maskA 2 = 7 ∧ mLag maskA 3 = 3 ∧
    mLag maskA 4 = 3 ∧ mLag maskA 5 = 1 ∧ mLag maskA 6 = 0 ∧ mLag maskA 7 = 0 ∧
    mLag maskB 1 = 10 ∧ mLag maskB 2 = 7 ∧ mLag maskB 3 = 3 ∧
    mLag maskB 4 = 3 ∧ mLag maskB 5 = 1 ∧ mLag maskB 6 = 0 ∧ mLag maskB 7 = 0 := by
  decide

end Posterior

/-! ## 五、固定任务 `Y = X_{H(w)}`：甲完全可知 vs 乙完全未知 -/

section FixedTask

/-- 七位历史 `x` 的最近四位。 -/
def wOf (x : Fin 128) : Fin 16 := ⟨x.val % 16, Nat.mod_lt _ (by norm_num)⟩

/-- 固定任务 `Y = X_{H(w)}` 在七位历史 `x` 上的取值（`±1`，整数版）。 -/
def ySignI (x : Fin 128) : ℤ := bsign x.val ((hTab (wOf x)).val - 1)

/-- 固定任务 `Y` 的 `ℚ` 版本。 -/
def ySign (x : Fin 128) : ℚ := (ySignI x : ℚ)

/-- 甲机由状态读出的 `Y`（整数版）：`H(w)` 是甲保存的位。 -/
def yStateAI (q : SpecStA) : ℤ := bsign q.1.2.val ((hTab q.1.1).val - 5)

/-- 甲机由状态读出的 `Y`。 -/
def yStateA (q : SpecStA) : ℚ := (yStateAI q : ℚ)

/-- `bsign` 只取 `±1`。 -/
theorem bsign_eq_pm (n i : ℕ) : bsign n i = 1 ∨ bsign n i = -1 := by
  unfold bsign
  split_ifs <;> simp

/-- **甲机：`Y` 由状态决定**（`Y` 是 `obs x` 的函数 `yStateA`）。 -/
theorem spec40_taskA_determined : ∀ x : Fin 128, ySign x = yStateA (obs maskA x) := by
  have h : ∀ x : Fin 128, ySignI x = yStateAI (obs maskA x) := by decide
  intro x
  unfold ySign yStateA
  rw [h x]

/-- 甲机的状态函数 `yStateA` 只取 `±1`，故甲可无误差回答。 -/
theorem spec40_taskA_pm (q : SpecStA) : yStateA q = 1 ∨ yStateA q = -1 := by
  rcases bsign_eq_pm q.1.2.val ((hTab q.1.1).val - 5) with h | h
  · left; unfold yStateA yStateAI; rw [h]; norm_num
  · right; unfold yStateA yStateAI; rw [h]; norm_num

/-- **乙机：给定状态 `Y` 公平**：每个状态的原像中恰有一半历史给出 `Y = 1`。 -/
theorem spec40_taskB_fair :
    ∀ q : SpecStB,
      2 * (Finset.univ.filter (fun x : Fin 128 => obs maskB x = q ∧ ySignI x = 1)).card
        = fiberCard maskB q := by
  decide

/-- 乙机每个状态上 `Y` 的 `±1` 和为零（配对/计数形式）。 -/
theorem spec40_taskB_sum_zero :
    ∀ q : SpecStB,
      (∑ x ∈ Finset.univ.filter (fun x : Fin 128 => obs maskB x = q), ySignI x) = 0 := by
  decide

/-- 由七位历史均匀分布算得 `Y` 公平：128 个七位词中恰有 64 个给出 `Y = 1`。 -/
theorem spec40_y_fair_count :
    (Finset.univ.filter (fun x : Fin 128 => ySignI x = 1)).card = 64 := by
  decide

/-- 条件均值 `E[y | Q = q]`（`y` 是七位历史函数）。 -/
def condMeanY (m : Fin 16 → Fin 8) (y : Fin 128 → ℚ) (q : SpecSt m) : ℚ :=
  (∑ x ∈ Finset.univ.filter (fun x : Fin 128 => obs m x = q), y x) / (fiberCard m q : ℚ)

theorem fiberCard_pos_A (q : SpecStA) : 0 < fiberCard maskA q := by
  rw [spec40_fiber_A q]; positivity

theorem fiberCard_pos_B (q : SpecStB) : 0 < fiberCard maskB q := by
  rw [spec40_fiber_B q]; positivity

/-- 甲机给定状态 `Y` 完全确定：`E[Y | q] = yStateA q`。 -/
theorem spec40_taskA_condMean (q : SpecStA) :
    condMeanY maskA ySign q = yStateA q := by
  unfold condMeanY
  have hterm : ∀ x ∈ Finset.univ.filter (fun x : Fin 128 => obs maskA x = q),
      ySign x = yStateA q := by
    intro x hx
    rw [spec40_taskA_determined x, (Finset.mem_filter.mp hx).2]
  have hcard : (Finset.univ.filter (fun x : Fin 128 => obs maskA x = q)).card
      = fiberCard maskA q := rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard]
  have hpos : (fiberCard maskA q : ℚ) ≠ 0 := by
    have := fiberCard_pos_A q; exact_mod_cast (ne_of_gt this)
  field_simp

/-- 乙机给定状态 `Y` 公平：`E[Y | q] = 0`。 -/
theorem spec40_taskB_condMean (q : SpecStB) :
    condMeanY maskB ySign q = 0 := by
  unfold condMeanY
  have hsum : (∑ x ∈ Finset.univ.filter (fun x : Fin 128 => obs maskB x = q), ySign x) = 0 := by
    have h := spec40_taskB_sum_zero q
    have hcast : ((∑ x ∈ Finset.univ.filter (fun x : Fin 128 => obs maskB x = q), ySignI x : ℤ) : ℚ) = 0 := by
      rw [h]; rfl
    rw [Int.cast_sum] at hcast
    simpa [ySign] using hcast
  rw [hsum]
  simp

/-- 给定状态下 `P(Y = 1 | q)`。 -/
def pYone (m : Fin 16 → Fin 8) (q : SpecSt m) : ℚ :=
  (1 + condMeanY m ySign q) / 2

/-- 甲机每状态 `P(Y = 1 | q) ∈ {0, 1}`；故正确率为 1、条件熵为 0。 -/
theorem spec40_taskA_pYone (q : SpecStA) : pYone maskA q = 1 ∨ pYone maskA q = 0 := by
  unfold pYone
  rw [spec40_taskA_condMean q]
  rcases spec40_taskA_pm q with h | h
  · left; rw [h]; norm_num
  · right; rw [h]; norm_num

/-- 乙机每状态 `P(Y = 1 | q) = 1/2`。 -/
theorem spec40_taskB_pYone (q : SpecStB) : pYone maskB q = 1 / 2 := by
  unfold pYone
  rw [spec40_taskB_condMean q]
  norm_num

/-- 最优正确率（以条件均值符号猜）：`(1/2) Σ_q π(q) (1 + |E[Y|q]|)`。 -/
def accY (m : Fin 16 → Fin 8) : ℚ :=
  (1 / 2) * ∑ q : SpecSt m, specPi m q * (1 + |condMeanY m ySign q|)

/-- 甲机正确率 = 1。 -/
theorem spec40_taskA_acc : accY maskA = 1 := by
  unfold accY
  have hterm : ∀ q : SpecStA, (1 + |condMeanY maskA ySign q|) = 2 := by
    intro q; rw [spec40_taskA_condMean q]
    rcases spec40_taskA_pm q with h | h <;> rw [h] <;> norm_num
  rw [Finset.sum_congr rfl (fun q _ => by rw [hterm q])]
  have hsumA : (∑ q : SpecStA, specPi maskA q) = 1 := by simpa [piA] using spec40_pi_sum_A
  have h2 : (∑ q : SpecStA, specPi maskA q * 2) = 2 := by
    calc (∑ q : SpecStA, specPi maskA q * 2) = (∑ q : SpecStA, specPi maskA q) * 2 := by
          rw [Finset.sum_mul]
      _ = 2 := by rw [hsumA]; norm_num
  rw [h2]; norm_num

/-- 乙机正确率 = 1/2。 -/
theorem spec40_taskB_acc : accY maskB = 1 / 2 := by
  unfold accY
  have hterm : ∀ q : SpecStB, (1 + |condMeanY maskB ySign q|) = 1 := by
    intro q; rw [spec40_taskB_condMean q]; norm_num
  rw [Finset.sum_congr rfl (fun q _ => by rw [hterm q])]
  have h1 : (∑ q : SpecStB, specPi maskB q * 1) = 1 := by
    simpa [piB] using spec40_pi_sum_B
  rw [h1]; norm_num

/-- 二元熵（单位：bit；以 2 为底）。 -/
noncomputable def hBin (p : ℝ) : ℝ :=
  -(p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p))

theorem hBin_zero : hBin 0 = 0 := by unfold hBin; norm_num [Real.logb]
theorem hBin_one : hBin 1 = 0 := by unfold hBin; norm_num [Real.logb]

theorem hBin_half : hBin (1 / 2) = 1 := by
  have h2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hlog : Real.log (1 / 2) = -Real.log 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  unfold hBin
  rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]
  simp only [Real.logb]
  rw [hlog]
  field_simp
  ring

/-- 给定状态后 `Y` 的条件熵（单位 bit）：`Σ_q π(q) h_2(P(Y=1|q))`。 -/
noncomputable def condEntropyY (m : Fin 16 → Fin 8) : ℝ :=
  ∑ q : SpecSt m, (specPi m q : ℝ) * hBin ((pYone m q : ℝ))

/-- 甲机 `H(Y | Q) = 0` bit。 -/
theorem spec40_taskA_entropy : condEntropyY maskA = 0 := by
  unfold condEntropyY
  have hterm : ∀ q : SpecStA, hBin ((pYone maskA q : ℝ)) = 0 := by
    intro q
    rcases spec40_taskA_pYone q with h | h
    · rw [h]; norm_num; exact hBin_one
    · rw [h]; norm_num; exact hBin_zero
  rw [Finset.sum_congr rfl (fun q _ => by rw [hterm q, mul_zero])]
  simp

/-- 乙机 `H(Y | Q) = 1` bit。 -/
theorem spec40_taskB_entropy : condEntropyY maskB = 1 := by
  unfold condEntropyY
  have hterm : ∀ q : SpecStB, hBin ((pYone maskB q : ℝ)) = 1 := by
    intro q; rw [spec40_taskB_pYone q]; norm_num; exact hBin_half
  rw [Finset.sum_congr rfl (fun q _ => by rw [hterm q, mul_one])]
  have hcast : ((∑ q : SpecStB, piB q : ℚ) : ℝ) = 1 := by
    rw [spec40_pi_sum_B]; norm_num
  rw [← hcast]
  push_cast
  rfl

/-- 平稳下 `P(Y = 1)`。 -/
def probY1 (m : Fin 16 → Fin 8) : ℚ :=
  ∑ q : SpecSt m, specPi m q * pYone m q

/-- 甲机 `P(Y = 1) = 1/2`（`Y` 公平）。 -/
theorem spec40_probY1_A : probY1 maskA = 1 / 2 := by
  unfold probY1 pYone
  rw [sum_pi_mul_of maskA spec40_pi_eq_fiber_A]
  have hpt : ∀ x : Fin 128, ((1 + condMeanY maskA ySign (obs maskA x)) / 2)
      = (if ySignI x = 1 then (1 : ℚ) else 0) := by
    intro x
    rw [spec40_taskA_condMean (obs maskA x), ← spec40_taskA_determined x]
    unfold ySign ySignI
    rcases bsign_eq_pm x.val ((hTab (wOf x)).val - 1) with h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
  rw [Finset.sum_congr rfl (fun x _ => hpt x)]
  have hsum : (∑ x : Fin 128, (if ySignI x = 1 then (1 : ℚ) else 0))
      = ((Finset.univ.filter (fun x : Fin 128 => ySignI x = 1)).card : ℚ) := by
    simpa using Finset.sum_boole (R := ℚ) (p := fun x : Fin 128 => ySignI x = 1)
      (Finset.univ : Finset (Fin 128))
  rw [hsum, spec40_y_fair_count]
  norm_num

/-- 乙机 `P(Y = 1) = 1/2`（`Y` 公平）。 -/
theorem spec40_probY1_B : probY1 maskB = 1 / 2 := by
  unfold probY1 pYone
  have hterm : ∀ q : SpecStB, (1 + condMeanY maskB ySign q) / 2 = 1 / 2 := by
    intro q; rw [spec40_taskB_condMean q]; norm_num
  rw [Finset.sum_congr rfl (fun q _ => by rw [hterm q])]
  have : (∑ q : SpecStB, specPi maskB q * (1 / 2)) = (1 / 2) * (∑ q : SpecStB, specPi maskB q) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_); ring
  have hsumB : (∑ q : SpecStB, specPi maskB q) = 1 := by simpa [piB] using spec40_pi_sum_B
  rw [this, hsumB]; norm_num

/-- `Y` 的熵（bit）：由公平性 `P(Y=1)=1/2`，两机均为 1 bit。 -/
noncomputable def HY (m : Fin 16 → Fin 8) : ℝ := hBin ((probY1 m : ℝ))

theorem spec40_HY_A : HY maskA = 1 := by
  unfold HY; rw [spec40_probY1_A]; norm_num; exact hBin_half

theorem spec40_HY_B : HY maskB = 1 := by
  unfold HY; rw [spec40_probY1_B]; norm_num; exact hBin_half

/-- 互信息 `I(Y; Q) = H(Y) - H(Y|Q)`（bit）。 -/
noncomputable def IY (m : Fin 16 → Fin 8) : ℝ := HY m - condEntropyY m

/-- 甲机：`H(Y|Q) = 0` bit、`I(Y;Q) = 1` bit。 -/
theorem spec40_taskA_mutualInfo : IY maskA = 1 := by
  unfold IY; rw [spec40_HY_A, spec40_taskA_entropy]; norm_num

/-- 乙机：`H(Y|Q) = 1` bit、`I(Y;Q) = 0` bit。 -/
theorem spec40_taskB_mutualInfo : IY maskB = 0 := by
  unfold IY; rw [spec40_HY_B, spec40_taskB_entropy]; norm_num

/-- **固定任务分离**：同一任务 `Y = X_{H(w)}`，甲正确率 1、乙 1/2；条件熵 0 vs 1 bit。 -/
theorem spec40_fixed_task :
    (∀ x : Fin 128, ySign x = yStateA (obs maskA x)) ∧
    (accY maskA = 1 ∧ accY maskB = 1 / 2) ∧
    (condEntropyY maskA = 0 ∧ condEntropyY maskB = 1) ∧
    (IY maskA = 1 ∧ IY maskB = 0) :=
  ⟨spec40_taskA_determined, ⟨spec40_taskA_acc, spec40_taskB_acc⟩,
    ⟨spec40_taskA_entropy, spec40_taskB_entropy⟩,
    ⟨spec40_taskA_mutualInfo, spec40_taskB_mutualInfo⟩⟩

end FixedTask
end MathlibEnv.V6R22
