/-
# MathlibEnv.V6.LocalTables

P3 的**精确小例**（`n ≤ 3`）：用显式点表 + 整数（统一放大 16 倍的权重）做全量有限检验。
所有结论都由 `decide` 的有限计算给出，**只证明它跑过的范围**（点表是全部点，窗口表是全窗口）。

1. `n = 3`、标签 `y = parity3 s` 的均匀表 `P`（放大权重 `wPar3`，支撑上每点 2）与
   扩大后的全空间均匀表 `P'`（`wFull3`，每点 1；`r = 1` 时 `L'` 恰为全空间）：
   * 候选标签集 `r ∈ {0,1}` 时恒为全体（`|C| = 2 = |V|·2^(d-d_r) = 1·2^1`），
     `r = 3` 时退化为真正的条件支撑（`|C| = 1 = 1·2^0`）；
   * **每个 `|J| ≤ 1` 的 `(S_J,Y)` 联表相同**（`tableZ P = tableZ P'`），
     而 `|J| = 3` 的联表**不同** —— 这是 P1 `p1_local_tables_agree` 的最小非平凡实例，
     也说明联表相等只在允许的窗口阶数内成立。
2. `n = 2`、`r = 1`、`|Y| = 2` 的 P3 扰动例 `wP3a`（行内条件分布不均匀）与"候选集上均匀"
   `wP3b`：两者候选集都恒为全体（mask 上界 `B_1` 相同）但**窗口联表不同**
   （见证：`J = {0}`、`a = (true,_)`、`y = false` 处 `3 ≠ 4`，放大 16 倍后）。

本文件不使用占位证明与非安全特性。
-/
import MathlibEnv.V6.Core

open Finset
open scoped BigOperators

namespace MathlibEnv.V6

/-! ## 1. 显式点表、窗口表与可计算计数 -/

/-- `n = 2` 的全部点。 -/
def pts2 : List (V4.Cube 2) :=
  [![false, false], ![true, false], ![false, true], ![true, true]]

/-- `n = 3` 的全部点。 -/
def pts3 : List (V4.Cube 3) :=
  [![false, false, false], ![true, false, false], ![false, true, false], ![false, false, true],
    ![true, true, false], ![true, false, true], ![false, true, true], ![true, true, true]]

/-- `n = 2` 的窗口表，`|J| ≤ 1`。 -/
def wins2r1 : List (Finset (Fin 2)) := [∅, {0}, {1}]

/-- `n = 3` 的窗口表，`|J| ≤ 1`。 -/
def wins3r1 : List (Finset (Fin 3)) := [∅, {0}, {1}, {2}]

/-- `n = 3` 的全部窗口（`r = 3`）。 -/
def wins3r3 : List (Finset (Fin 3)) :=
  [∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}]

/-- `(S_J,Y)` 的联表（整数权重版本；权重统一放大 16 倍，故可直接比较）。 -/
def tableZ {n : ℕ} (pts : List (V4.Cube n)) (w : V4.Cube n → Bool → ℕ)
    (J : Finset (Fin n)) (a : V4.Cube n) (y : Bool) : ℕ :=
  (pts.map (fun s => if (∀ i ∈ J, s i = a i) then w s y else 0)).sum

/-- 候选标签集（可计算版本，逐窗定义；`wins` 是允许的窗口表）。 -/
def candL {n : ℕ} (pts : List (V4.Cube n)) (wins : List (Finset (Fin n)))
    (w : V4.Cube n → Bool → ℕ) (s : V4.Cube n) : List Bool :=
  [false, true].filter
    (fun y => wins.all (fun J => pts.any (fun s' =>
      decide (0 < w s' y) && decide (∀ i ∈ J, s' i = s i))))

/-! ## 2. `n = 3`：奇偶校验表的候选集与联表 -/

/-- `3` 位奇偶校验。 -/
def parity3 (s : V4.Cube 3) : Bool := Bool.xor (Bool.xor (s 0) (s 1)) (s 2)

/-- `P` 的放大 16 倍权重：支撑 `(s, parity3 s)` 上每点 `2`（即概率 `1/8`）。 -/
def wPar3 : V4.Cube 3 → Bool → ℕ := fun s y => if parity3 s = y then 2 else 0

/-- `P'` 的放大 16 倍权重：全空间均匀（即概率 `1/16`）。 -/
def wFull3 : V4.Cube 3 → Bool → ℕ := fun _ _ => 1

theorem mass_wPar3 : (pts3.map (fun s => wPar3 s false + wPar3 s true)).sum = 16 := by decide

theorem mass_wFull3 : (pts3.map (fun s => wFull3 s false + wFull3 s true)).sum = 16 := by decide

/-- `r = 1` 时候选集是全体（`|C_1(s)| = 2 = |V|·2^(d-d_1) = 1·2^1`）。 -/
theorem cand_wPar3_r1 (s : V4.Cube 3) : candL pts3 wins3r1 wPar3 s = [false, true] := by
  decide +revert

theorem card_cand_wPar3_r1 (s : V4.Cube 3) : (candL pts3 wins3r1 wPar3 s).length = 2 := by
  decide +revert

/-- `r = 0`（只有空窗口）时候选集仍是全体。 -/
theorem cand_wPar3_r0 (s : V4.Cube 3) : candL pts3 [∅] wPar3 s = [false, true] := by
  decide +revert

/-- `r = 3` 时候选集退化为真正的条件支撑（`|C_3(s)| = 1 = |V|·2^(d-d_3)`）。 -/
theorem cand_wPar3_r3 (s : V4.Cube 3) : candL pts3 wins3r3 wPar3 s = [parity3 s] := by
  decide +revert

theorem card_cand_wPar3_r3 (s : V4.Cube 3) : (candL pts3 wins3r3 wPar3 s).length = 1 := by
  decide +revert

/-- **充分性方向的 `n = 3` 精确实例**：`r = 1` 时 `P` 与 `P'` 的所有 `|J| ≤ 1`
窗口–标签联表相同（放大后 `|L|` 的因子 `2 = 16/8` 已折进权重）。 -/
theorem tables_agree_wPar3_r1 :
    ∀ (J : Finset (Fin 3)) (a : V4.Cube 3) (y : Bool), J.card ≤ 1 →
      tableZ pts3 wPar3 J a y = tableZ pts3 wFull3 J a y := by decide

/-- 对照：`r = 3`（全窗口）时联表**不**相同。 -/
theorem tables_differ_wPar3_r3 :
    ∃ (J : Finset (Fin 3)) (a : V4.Cube 3) (y : Bool),
      J.card ≤ 3 ∧ tableZ pts3 wPar3 J a y ≠ tableZ pts3 wFull3 J a y := by decide

/-- `r = 3` 的见证：`J = univ`、`a = (false,false,false)`、`y = false` 时两表值为 `2` 与 `1`。 -/
theorem tables_differ_wPar3_r3_witness :
    tableZ pts3 wPar3 {0, 1, 2} (fun _ => false) false = 2 ∧
      tableZ pts3 wFull3 {0, 1, 2} (fun _ => false) false = 1 := by decide

/-! ## 3. `n = 2`：P3 的扰动小例（行内条件分布不均匀） -/

/-- `n = 2` 的不均匀表（放大 16 倍）：`(00) ↦ (2,2)`、`(01) ↦ (3,1)`、
`(10) ↦ (1,3)`、`(11) ↦ (2,2)`。 -/
def wP3a : V4.Cube 2 → Bool → ℕ := fun s y =>
  if decide (s 0 = false ∧ s 1 = false) then (if y = false then 2 else 2)
  else if decide (s 0 = false ∧ s 1 = true) then (if y = false then 3 else 1)
  else if decide (s 0 = true ∧ s 1 = false) then (if y = false then 1 else 3)
  else (if y = false then 2 else 2)

/-- 保留 `P_S`、在候选集上均匀的读出 `Q`（放大 16 倍：每点 `2`）。 -/
def wP3b : V4.Cube 2 → Bool → ℕ := fun _ _ => 2

theorem mass_wP3a : (pts2.map (fun s => wP3a s false + wP3a s true)).sum = 16 := by decide

theorem mass_wP3b : (pts2.map (fun s => wP3b s false + wP3b s true)).sum = 16 := by decide

/-- `P` 与 `Q` 在 `r = 1` 时候选集都是全体（故 mask 上界相同，`B_1 = 1`）。 -/
theorem cand_wP3a_r1 (s : V4.Cube 2) : candL pts2 wins2r1 wP3a s = [false, true] := by
  decide +revert

theorem cand_wP3b_r1 (s : V4.Cube 2) : candL pts2 wins2r1 wP3b s = [false, true] := by
  decide +revert

/-- **P3 的精确小例**：`P` 与 `Q` 有相同的候选集（`B_1` 相同）、相同的 `P_S`，
但窗口–标签联表**不同**。 -/
theorem tables_differ_wP3a :
    ∃ (J : Finset (Fin 2)) (a : V4.Cube 2) (y : Bool),
      J.card ≤ 1 ∧ tableZ pts2 wP3a J a y ≠ tableZ pts2 wP3b J a y := by decide

/-- 具体见证：`J = {0}`、`a = (true,true)`、`y = false` 时联表值分别为 `3` 与 `4`。 -/
theorem tables_differ_wP3a_witness :
    tableZ pts2 wP3a {0} (fun _ => true) false = 3 ∧
      tableZ pts2 wP3b {0} (fun _ => true) false = 4 := by decide

/-- 对照：`J = ∅`（只有空窗口）时两表的行质量相同（都是 `2`）。 -/
theorem tables_agree_wP3a_empty (a : V4.Cube 2) (y : Bool) :
    tableZ pts2 wP3a ∅ a y = tableZ pts2 wP3b ∅ a y := by decide +revert

end MathlibEnv.V6
