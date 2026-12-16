/-
# MathlibEnv.V6R22.TierB

R22 `tier` 组：**乙表 / A=49152 最小 R 反例**的整机形式化（独立自包含）。

* 表 `t = (11,11,8,7,7,5,4,3,2,2,1,0,0,0,0)`，状态数 `A = ∑_j 2^{j+t_j} = 48·2^10 = 49152`，
  `R = 2^110·A = 3·2^124 < 2^126`（族内最小 R 反例）；平稳权 `π(q) = 1/(15·2^(110+j+t_j))`。
* 读头 `g`、残片符号 `partSign`、`unitsVal` 表 `[0,1,2,3,4,5,6,8,9,10,12,15]` 与甲/乙相同；
  `unitsPhase` 逐相位 `(15,15,9,8,8,5,4,3,2,2,1,0,0,0,0)`（`∑ = 72`）；
  逐状态平方和 `j + 150·49/64 + (49/64)·unitsPhase j`；得分
  `= 7 + 150·49/64 + (49/64)·72/15 = 20083/160 = 251/2 + 3/160 > 251/2 = F(R)`。
* 强连通：从任意状态清前缀 → 20 完整块 → 目标前缀（`TierB.tier_sc`）。
* 平稳律：`j > 0` 唯一层 + `j = 0` 的 16-纤维 `sealWord14`（`TierB.tier_stat`）。
* 主定理：`TierB.tier_minR_counterexample`（`R = 3·2^124`，`> 251/2`），精确形式
  `TierB.tier_minR_exact`（前 179 项 `= 20083/160`、`m > 166` 尾部为零、`lamM 166 > 0`）。
* 最后非零滞后 `= 166`（相位 1、`s=165`、坐标 0；`prof 1 = 11` 全可定位）；`167` 起恒零。

全部声明位于子命名空间 `MathlibEnv.V6R22.TierB`，只依赖 `LagBridge`、`Code15`、`Mathlib`；
不含占位证明或非安全特性。（本文件由 `tier-read` 的 `gen_tier_b.py` 从甲机四文件机械改写；
`prof` 表、基数/得分/尾部常数相应更新。）
-/
import Mathlib
import MathlibEnv.V6R21.Basic
import MathlibEnv.V6R22.LagBridge
import MathlibEnv.V6R22.Code15

set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1000000

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R22.TierB

open MathlibEnv.V6R22

/-! ## 第一部分：状态、转移、基数、平稳权与组装（源自 `Tier`） -/

/-! ## 一、保留顺序、删除形状与状态类型 -/

/-- 甲的信息坐标保留顺序 `DATA = (15,14,13,12,11,10,9,7,6,5,3)`（0 基坐标）。 -/
def DATA (i : Fin 11) : Fin 15 := dataCoord ⟨10 - i.val, by have := i.isLt; omega⟩

/-- 保留顺序为 `DATA` 时，标签在保留坐标 `DATA i` 上的比特。 -/
theorem coord_decode_DATA (a : Fin 2048) (i : Fin 11) :
    coord (decode a) (DATA i) = a.val.testBit (10 - i.val) := by
  unfold DATA
  exact labelBit_data a ⟨10 - i.val, by omega⟩

/-- 甲的逐相位保留位数 `t_0..t_14`。 -/
def prof (j : Fin 15) : ℕ :=
  match j.val with
  | 0 => 11 | 1 => 11 | 2 => 8 | 3 => 7 | 4 => 7 | 5 => 5 | 6 => 4 | 7 => 3
  | 8 => 2 | 9 => 2 | 10 => 1 | 11 => 0 | _ => 0

@[simp] theorem prof_zero : prof 0 = 11 := rfl
@[simp] theorem prof_one : prof 1 = 11 := rfl
@[simp] theorem prof_two : prof 2 = 8 := rfl
@[simp] theorem prof_three : prof 3 = 7 := rfl
@[simp] theorem prof_four : prof 4 = 7 := rfl
@[simp] theorem prof_five : prof 5 = 5 := rfl
@[simp] theorem prof_six : prof 6 = 4 := rfl
@[simp] theorem prof_seven : prof 7 = 3 := rfl
@[simp] theorem prof_eight : prof 8 = 2 := rfl
@[simp] theorem prof_nine : prof 9 = 2 := rfl
@[simp] theorem prof_ten : prof 10 = 1 := rfl
@[simp] theorem prof_eleven : prof 11 = 0 := rfl
@[simp] theorem prof_twelve : prof 12 = 0 := rfl
@[simp] theorem prof_thirteen : prof 13 = 0 := rfl
@[simp] theorem prof_fourteen : prof 14 = 0 := rfl

/-- `prof` 单调不增。 -/
theorem prof_anti (j : Fin 15) (h : j.val < 14) :
    prof ⟨j.val + 1, by omega⟩ ≤ prof j := by
  fin_cases j <;> simp [prof] at h ⊢

/-- `prof` 处处 ≤ 11。 -/
theorem prof_le_eleven : ∀ j : Fin 15, prof j ≤ 11 := by
  decide

/-- 状态类型：相位 `j`，10 个完整标签，`prof j` 位较老标签残片，`j` 位前缀。 -/
abbrev St : Type :=
  Σ j : Fin 15, (Fin 10 → Fin 2048) × Fin (2 ^ prof j) × Fin (2 ^ (j : ℕ))

/-- 队首压入新标签：新标签下标 0，旧 `qs i` 移到下标 `i+1`，旧 `qs 9` 离开队列。 -/
def push (a : Fin 2048) (qs : Fin 10 → Fin 2048) : Fin 10 → Fin 2048 :=
  fun i => if i.val = 0 then a else qs ⟨i.val - 1, by have := i.isLt; omega⟩

@[simp] theorem push_zero (a : Fin 2048) (qs : Fin 10 → Fin 2048) : push a qs 0 = a := by
  simp [push]

theorem push_succ (a : Fin 2048) (qs : Fin 10 → Fin 2048) (i : Fin 9) :
    push a qs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ = qs i.castSucc := by
  simp only [push]
  rw [if_neg (by have := i.isLt; omega)]
  exact congrArg qs (by
    apply Fin.ext
    simp)

@[simp] theorem push_last (a : Fin 2048) (qs : Fin 10 → Fin 2048) :
    push a qs ⟨9, by norm_num⟩ = qs ⟨8, by norm_num⟩ := by
  simp only [push]
  rw [if_neg (by omega)]

/-- 把完整标签的 11 个信息位按保留顺序 `DATA` 打包成 `r = ∑_{i<11} bit(DATA i)·2^i`。 -/
def dataBits (a : Fin 2048) : Fin 2048 :=
  ⟨packN 11 (fun i : Fin 11 => bitVal (a.val.testBit (10 - i.val))), by
    have h := packN_lt 11 (fun i : Fin 11 => bitVal (a.val.testBit (10 - i.val)))
    norm_num at h ⊢
    exact h⟩

theorem dataBits_testBit (a : Fin 2048) (i : Fin 11) :
    (dataBits a).val.testBit i.val = a.val.testBit (10 - i.val) := by
  unfold dataBits
  rw [packN_testBit]
  cases a.val.testBit (10 - i.val) <;> decide

theorem dataBits_invol (a : Fin 2048) : dataBits (dataBits a) = a := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 11
  · let i : Fin 11 := ⟨k, hk⟩
    have h1 := dataBits_testBit (dataBits a) i
    have h2 := dataBits_testBit a ⟨10 - i.val, by have := i.isLt; omega⟩
    rw [h1, h2]
    simp only [Fin.val_mk]
    have hi : i.val = k := rfl
    rw [hi]
    congr 1
    omega
  · have h1 : (2 : ℕ) ^ 11 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (dataBits (dataBits a)).val.testBit k = false := by
      apply Nat.testBit_lt_two_pow
      calc (dataBits (dataBits a)).val < 2 ^ 11 := (dataBits (dataBits a)).isLt
        _ ≤ 2 ^ k := h1
    have h3 : a.val.testBit k = false := by
      apply Nat.testBit_lt_two_pow
      calc a.val < 2 ^ 11 := by norm_num [a.isLt]
        _ ≤ 2 ^ k := h1
    rw [h2, h3]

/-! ## 二、在线转移（无回读） -/

/-- 一步转移：`j < 14` 追加并删位；`j = 14` 封块，旧 `q_9` 变为较老标签残片。 -/
noncomputable def stepT (q : St) (b : Bool) : St :=
  if h : q.1.val < 14 then
    let j' : Fin 15 := ⟨q.1.val + 1, by omega⟩
    ⟨j', q.2.1,
      ⟨q.2.2.1.val % 2 ^ prof j', Nat.mod_lt _ (by positivity)⟩,
      ⟨2 * q.2.2.2.val + (if b then 1 else 0), by
        have hw : q.2.2.2.val + 1 ≤ 2 ^ q.1.val := Nat.succ_le_of_lt q.2.2.2.isLt
        have hb : (if b then (1 : ℕ) else 0) < 2 := by cases b <;> norm_num
        have hpow : (2 : ℕ) ^ (q.1.val + 1) = 2 ^ q.1.val * 2 := pow_succ _ _
        rw [hpow]
        omega⟩⟩
  else
    ⟨0, push (labelOf ⟨2 * q.2.2.2.val + (if b then 1 else 0), by
        have hw : q.2.2.2.val + 1 ≤ 2 ^ q.1.val := Nat.succ_le_of_lt q.2.2.2.isLt
        have hb : (if b then (1 : ℕ) else 0) < 2 := by cases b <;> norm_num
        have hj : q.1.val ≤ 14 := by have := q.1.isLt; omega
        have hle2 : (2 : ℕ) ^ q.1.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by norm_num) hj
        have hw14 : q.2.2.2.val < 2 ^ 14 := lt_of_lt_of_le q.2.2.2.isLt hle2
        have h2 : (2 : ℕ) ^ 15 = 2 ^ 14 * 2 := by norm_num
        rw [h2]
        omega⟩) q.2.1,
      dataBits (q.2.1 ⟨9, by omega⟩),
      ⟨0, by norm_num⟩⟩

/-- 输入 `false` / `true` 的转移。 -/
noncomputable def stepT0 (q : St) : St := stepT q false
noncomputable def stepT1 (q : St) : St := stepT q true

/-- 平稳权：每态 `2^(-110-j-t_j)/15 = 1/(15·2^(110+j+t_j))`。 -/
def piT (q : St) : ℚ := 1 / (15 * 2 ^ (110 + q.1.val + prof q.1))

/-! ## 三、基数：状态数 = 2^126 -/

theorem card_St : Fintype.card St = 3 * 2 ^ 124 := by
  rw [Fintype.card_sigma]
  have hterm : ∀ j : Fin 15,
      Fintype.card ((Fin 10 → Fin 2048) × Fin (2 ^ prof j) × Fin (2 ^ (j : ℕ)))
        = (2 : ℕ) ^ (110 + (j : ℕ) + prof j) := by
    intro j
    have hcard : Fintype.card ((Fin 10 → Fin 2048) × Fin (2 ^ prof j) × Fin (2 ^ (j : ℕ)))
        = (2048 : ℕ) ^ 10 * 2 ^ prof j * 2 ^ (j : ℕ) := by
      simp [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      ring
    rw [hcard]
    have h2048 : (2048 : ℕ) = 2 ^ 11 := by norm_num
    rw [h2048, ← pow_mul, show (11 * 10 : ℕ) = 110 by norm_num, ← pow_add, ← pow_add]
    rw [show 110 + prof j + (j : ℕ) = 110 + (j : ℕ) + prof j by omega]
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  have hsum : (∑ j : Fin 15, (2 : ℕ) ^ (110 + (j : ℕ) + prof j)) = 3 * 2 ^ 124 := by
    decide
  exact hsum

/-! ## 四、平稳权的正性与归一 -/

theorem piT_pos (q : St) : 0 < piT q := by
  unfold piT
  positivity

theorem piT_nonneg (q : St) : 0 ≤ piT q := le_of_lt (piT_pos q)

/-- 固定队列与相位时，所有 `r,w` 的总权为 `1/(15·2^110)`。 -/
theorem sum_pi_layer (qs : Fin 10 → Fin 2048) (j : Fin 15) :
    (∑ r : Fin (2 ^ prof j), ∑ w : Fin (2 ^ (j : ℕ)), piT ⟨j, qs, r, w⟩)
      = 1 / (15 * 2 ^ (110 : ℕ)) := by
  have hconst : ∀ (r : Fin (2 ^ prof j)) (w : Fin (2 ^ (j : ℕ))),
      piT ⟨j, qs, r, w⟩ = 1 / (15 * 2 ^ (110 + (j : ℕ) + prof j)) := by
    intro r w
    rfl
  rw [Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun w _ => hconst r w))]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have h1 : (2 : ℚ) ^ (110 + (j : ℕ) + prof j) =
      (2 : ℚ) ^ (110 : ℕ) * (2 : ℚ) ^ (j : ℕ) * (2 : ℚ) ^ prof j := by
    rw [← pow_add, ← pow_add]
  rw [h1]
  have h2 : (2 : ℚ) ^ prof j ≠ 0 := by positivity
  have h3 : (2 : ℚ) ^ (j : ℕ) ≠ 0 := by positivity
  have h4 : (2 : ℚ) ^ (110 : ℕ) ≠ 0 := by positivity
  have h5 : (15 : ℚ) ≠ 0 := by norm_num
  field_simp

/-- 固定相位时，全部队列/残片/前缀的总权为 `1/15`。 -/
theorem sum_pi_qs (j : Fin 15) :
    (∑ qs : Fin 10 → Fin 2048,
      ∑ r : Fin (2 ^ prof j), ∑ w : Fin (2 ^ (j : ℕ)), piT ⟨j, qs, r, w⟩)
      = 1 / 15 := by
  rw [Finset.sum_congr rfl (fun qs _ => sum_pi_layer qs j)]
  have hcard : Fintype.card (Fin 10 → Fin 2048) = 2048 ^ 10 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  norm_num

/-- 平稳权归一：`∑ π = 1`。 -/
theorem piT_sum : (∑ q : St, piT q) = 1 := by
  rw [Fintype.sum_sigma]
  have hinner : ∀ j : Fin 15,
      (∑ x : (Fin 10 → Fin 2048) × Fin (2 ^ prof j) × Fin (2 ^ (j : ℕ)),
        piT ⟨j, x⟩) = 1 / 15 := by
    intro j
    simp only [Fintype.sum_prod_type]
    exact sum_pi_qs j
  rw [Finset.sum_congr rfl (fun j _ => hinner j)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- `St` 与 `Fin (2^126)` 的编号等价（供 LagBridge 搬运）。 -/
noncomputable def eSt : St ≃ Fin (3 * 2 ^ 124) := Fintype.equivFinOfCardEq card_St


/-! ## 一、符号函数与单位表 -/

/-- 布尔位到 `±1`：真记 `1`，假记 `-1`。 -/
def bitSign (b : Bool) : ℚ := if b then 1 else -1

/-- `prof` 对应的单位表 `unitsVal t = units(t)`，`t = 0..11`；其余置零（不会用到）。 -/
def unitsVal : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 6
  | 7 => 8
  | 8 => 9
  | 9 => 10
  | 10 => 12
  | 11 => 15
  | _ => 0

/-- 相位 `j` 的可定位坐标数：`unitsVal (prof j)`。 -/
def unitsPhase (j : Fin 15) : ℕ := unitsVal (prof j)

theorem unitsVal_table :
    unitsVal 0 = 0 ∧ unitsVal 1 = 1 ∧ unitsVal 2 = 2 ∧ unitsVal 3 = 3 ∧
      unitsVal 4 = 4 ∧ unitsVal 5 = 5 ∧ unitsVal 6 = 6 ∧ unitsVal 7 = 8 ∧
      unitsVal 8 = 9 ∧ unitsVal 9 = 10 ∧ unitsVal 10 = 12 ∧ unitsVal 11 = 15 := by
  decide

/-- `unitsPhase` 逐相位的值：`(units(prof j)) = (15,15,9,8,8,5,4,3,2,2,1,0,0,0,0)`。 -/
theorem unitsPhase_table :
    unitsPhase 0 = 15 ∧ unitsPhase 1 = 15 ∧ unitsPhase 2 = 9 ∧ unitsPhase 3 = 8 ∧
      unitsPhase 4 = 8 ∧ unitsPhase 5 = 5 ∧ unitsPhase 6 = 4 ∧ unitsPhase 7 = 3 ∧
      unitsPhase 8 = 2 ∧ unitsPhase 9 = 2 ∧ unitsPhase 10 = 1 ∧ unitsPhase 11 = 0 ∧
      unitsPhase 12 = 0 ∧ unitsPhase 13 = 0 ∧ unitsPhase 14 = 0 := by
  decide

@[simp] theorem unitsPhase_zero : unitsPhase 0 = 15 := by decide
@[simp] theorem unitsPhase_one : unitsPhase 1 = 15 := by decide
@[simp] theorem unitsPhase_two : unitsPhase 2 = 9 := by decide
@[simp] theorem unitsPhase_three : unitsPhase 3 = 8 := by decide
@[simp] theorem unitsPhase_four : unitsPhase 4 = 8 := by decide
@[simp] theorem unitsPhase_five : unitsPhase 5 = 5 := by decide
@[simp] theorem unitsPhase_six : unitsPhase 6 = 4 := by decide
@[simp] theorem unitsPhase_seven : unitsPhase 7 = 3 := by decide
@[simp] theorem unitsPhase_eight : unitsPhase 8 = 2 := by decide
@[simp] theorem unitsPhase_nine : unitsPhase 9 = 2 := by decide
@[simp] theorem unitsPhase_ten : unitsPhase 10 = 1 := by decide
@[simp] theorem unitsPhase_eleven : unitsPhase 11 = 0 := by decide
@[simp] theorem unitsPhase_twelve : unitsPhase 12 = 0 := by decide
@[simp] theorem unitsPhase_thirteen : unitsPhase 13 = 0 := by decide
@[simp] theorem unitsPhase_fourteen : unitsPhase 14 = 0 := by decide

/-- `bitSign (W.val.testBit m) = signCoord W ⟨14 - m⟩`（`m ≤ 14`）：位 `m` 即坐标 `14 - m`。 -/
theorem bitSign_testBit (W : Word15) {m : ℕ} (hm : m ≤ 14) :
    bitSign (W.val.testBit m) = signCoord W ⟨14 - m, by omega⟩ := by
  unfold bitSign signCoord coord
  have hc : 14 - (⟨14 - m, by omega⟩ : Fin 15).val = m := by simp; omega
  rw [hc]

/-! ## 二、坐标的支撑与可定位性 -/

/-- 校验坐标 `parityCoord e` 的信息位支撑：`{i : DATA i 的 1 基坐标第 e 位为 1}`。 -/
def parSupport (e : Fin 4) : Finset (Fin 11) :=
  Finset.univ.filter (fun i : Fin 11 => ((DATA i).val + 1).testBit e.val = true)

/-- 任意坐标 `c` 的支撑：数据坐标为单点 `{i}`，校验坐标为其 syndrome 支撑。 -/
def suppAt (c : Fin 15) : Finset (Fin 11) :=
  Finset.univ.filter (fun i : Fin 11 =>
    DATA i = c ∨ ∃ e : Fin 4, parityCoord e = c ∧ i ∈ parSupport e)

/-- 坐标 `c` 在保留前 `t` 位时可定位：其支撑全部落在 `{0,..,t-1}` 内。 -/
def readableAt (t : ℕ) (c : Fin 15) : Bool :=
  decide (∀ i ∈ suppAt c, i.val < t)

theorem DATA_inj : Function.Injective DATA := by
  intro i i' h
  unfold DATA at h
  have h1 := dataCoord_inj h
  apply Fin.ext
  have := congrArg Fin.val h1
  simp at this
  omega

theorem DATA_ne_parity (i : Fin 11) (e : Fin 4) : DATA i ≠ parityCoord e := by
  intro h
  exact dataCoord_ne_parityCoord ⟨10 - i.val, by have := i.isLt; omega⟩ e h

theorem mem_suppAt_data (i i' : Fin 11) : i ∈ suppAt (DATA i') ↔ i = i' := by
  unfold suppAt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h | ⟨e, he, _⟩)
    · exact DATA_inj h
    · exact absurd he.symm (DATA_ne_parity i' e)
  · intro h; exact Or.inl (by rw [h])

theorem mem_suppAt_parity (i : Fin 11) (e : Fin 4) :
    i ∈ suppAt (parityCoord e) ↔ i ∈ parSupport e := by
  unfold suppAt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h | ⟨e', he', hi⟩)
    · exact absurd h (DATA_ne_parity i e)
    · have : e' = e := parityCoord_inj he'
      subst this
      exact hi
  · intro hi; exact Or.inr ⟨e, rfl, hi⟩

theorem readableAt_mono {t t' : ℕ} (h : t ≤ t') {c : Fin 15}
    (hc : readableAt t c = true) : readableAt t' c = true := by
  unfold readableAt at *
  rw [decide_eq_true_eq] at hc ⊢
  intro i hi
  exact lt_of_lt_of_le (hc i hi) h

theorem readableAt_iff {t : ℕ} {c : Fin 15} :
    readableAt t c = true ↔ ∀ i ∈ suppAt c, i.val < t := by
  unfold readableAt
  simp

/-- 可定位坐标计数 = `unitsVal (prof j)`。 -/
theorem units_count : ∀ j : Fin 15,
    (Finset.univ.filter (fun c : Fin 15 => readableAt (prof j) c = true)).card
      = unitsVal (prof j) := by
  decide

/-- 可定位坐标计数（`unitsPhase` 形式）。 -/
theorem units_count_phase (j : Fin 15) :
    (Finset.univ.filter (fun c : Fin 15 => readableAt (prof j) c = true)).card
      = unitsPhase j :=
  units_count j

/-- `t = 11` 时全部 15 个坐标可定位。 -/
theorem readableAt_eleven : ∀ c : Fin 15, readableAt 11 c = true := by
  decide

/-- `t = 0` 时没有坐标可定位。 -/
theorem readableAt_zero : ∀ c : Fin 15, readableAt 0 c = false := by
  decide

/-! ## 三、残片符号 `partSign` 与读头 `g` -/

/-- 把 `t` 位残片 `r` 读成 11 位标签整数（高位补零；`t ≤ 11` 时就是 `r` 本身）。 -/
def bitsToWord (t : ℕ) (r : Fin (2 ^ t)) : Fin 2048 :=
  ⟨r.val % 2048, Nat.mod_lt _ (by norm_num)⟩

theorem bitsToWord_of_le {t : ℕ} (ht : t ≤ 11) (r : Fin (2 ^ t)) :
    bitsToWord t r = ⟨r.val, by
      have h := r.isLt
      have h2 : (2 : ℕ) ^ t ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) ht
      norm_num at h2 ⊢
      omega⟩ := by
  apply Fin.ext
  unfold bitsToWord
  simp only
  rw [Nat.mod_eq_of_lt]
  have h := r.isLt
  have h2 : (2 : ℕ) ^ t ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) ht
  norm_num at h2 ⊢
  omega

/-- `t` 位残片按 `DATA` 顺序扩展成标签（高位补零）。 -/
noncomputable def labelBits (t : ℕ) (r : Fin (2 ^ t)) : Fin 2048 :=
  dataBits (bitsToWord t r)

/-- 用残片 `r` 的第 `i` 位（`i < 11`）算出的坐标 `c` 的符号（不考虑可定位性门控）。 -/
noncomputable def signAt (t : ℕ) (r : Fin (2 ^ t)) (c : Fin 15) : ℚ :=
  signCoord (decode (labelBits t r)) c

/-- `t` 层残片对坐标 `c` 的符号：可定位时为 `±1`，否则 0。 -/
noncomputable def partSignN (t : ℕ) (r : Fin (2 ^ t)) (c : Fin 15) : ℚ :=
  if readableAt t c then signAt t r c else 0

/-- 相位 `j` 的残片符号 `partSign j r c`。 -/
noncomputable def partSign (j : Fin 15) (r : Fin (2 ^ prof j)) (c : Fin 15) : ℚ :=
  partSignN (prof j) r c

theorem partSignN_of_readable {t : ℕ} {r : Fin (2 ^ t)} {c : Fin 15}
    (h : readableAt t c = true) : partSignN t r c = signAt t r c := by
  unfold partSignN
  rw [if_pos h]

theorem partSignN_of_not_readable {t : ℕ} {r : Fin (2 ^ t)} {c : Fin 15}
    (h : readableAt t c = false) : partSignN t r c = 0 := by
  unfold partSignN
  rw [if_neg (by simp [h])]

/-- 可定位时 `partSign` 取值 `±1`，故平方为 1；不可定位时为 0。 -/
theorem partSignN_sq (t : ℕ) (r : Fin (2 ^ t)) (c : Fin 15) :
    (partSignN t r c) ^ 2 = if readableAt t c then 1 else 0 := by
  unfold partSignN
  split_ifs with h
  · unfold signAt signCoord
    split_ifs <;> norm_num
  · norm_num

theorem partSign_sq (j : Fin 15) (r : Fin (2 ^ prof j)) (c : Fin 15) :
    (partSign j r c) ^ 2 = if readableAt (prof j) c then 1 else 0 :=
  partSignN_sq (prof j) r c

theorem lt_2048_of_prof0 (r : Fin (2 ^ prof 0)) : r.val < 2048 := by
  calc r.val < 2 ^ prof 0 := r.isLt
    _ = 2 ^ 11 := by rw [prof_zero]
    _ = 2048 := by norm_num

/-- `prof 0 = 11` 的残片（即完整 11 位标签整数）。 -/
def fullOfR (r : Fin (2 ^ prof 0)) : Fin 2048 := ⟨r.val, lt_2048_of_prof0 r⟩

/-- 完整标签（`t = 11`）的残片符号就是码字坐标符号：`partSign` 在 `prof j = 11` 时读完整个标签。 -/
theorem partSign_zero_eq (r : Fin (2 ^ prof 0)) (c : Fin 15) :
    partSign 0 r c = signCoord (decode (dataBits (fullOfR r))) c := by
  have hr : readableAt (prof 0) c = true := by
    rw [prof_zero]; exact readableAt_eleven c
  unfold partSign
  rw [partSignN_of_readable hr]
  unfold signAt
  have hbits : labelBits (prof 0) r = dataBits (fullOfR r) := by
    unfold labelBits
    congr 1
    apply Fin.ext
    simp only [bitsToWord, fullOfR]
    exact Nat.mod_eq_of_lt (lt_2048_of_prof0 r)
  rw [hbits]

/-- 相位 14 的残片为空（`prof 14 = 0`），残片符号恒为 0。 -/
theorem partSign_fourteen_eq_zero (r : Fin (2 ^ prof 14)) (c : Fin 15) :
    partSign 14 r c = 0 := by
  have hr : readableAt (prof 14) c = false := by
    rw [prof_fourteen]; exact readableAt_zero c
  unfold partSign
  exact partSignN_of_not_readable hr

/-- 15 位块读头：`s = 1..150` 时读完整标签 `(s-1)/15` 的坐标 `14 - (s-1)%15`。 -/
noncomputable def gBlock (qs : Fin 10 → Fin 2048) (s : ℕ) : ℚ :=
  if hs : 1 ≤ s ∧ s ≤ 150 then
    (7 / 8) * signCoord (decode (qs ⟨(s - 1) / 15, by
      rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 15)]
      omega⟩))
      ⟨14 - (s - 1) % 15, by
        have h := Nat.mod_lt (s - 1) (show 0 < 15 by norm_num); omega⟩
  else 0

/-- 残片读头：`s = 151..165` 时读残片坐标 `14 - (s-151)`。 -/
noncomputable def gPart (j : Fin 15) (r : Fin (2 ^ prof j)) (s : ℕ) : ℚ :=
  if hs : 151 ≤ s ∧ s - 151 < 15 then
    (7 / 8) * partSign j r ⟨14 - (s - 151), by omega⟩
  else 0

/-- 读头 `g m q`（`m = 0` 及 `m > 179` 为 0；`m ≤ j` 读前缀位；其后读 10 个完整块与残片）。 -/
noncomputable def g (m : ℕ) (q : St) : ℚ :=
  if m = 0 then 0
  else if m ≤ q.1.val then bitSign (q.2.2.2.val.testBit (m - 1))
  else
    let s := m - q.1.val
    if s ≤ 150 then gBlock q.2.1 s
    else if s ≤ 165 then gPart q.1 q.2.2.1 s
    else 0

@[simp] theorem g_zero (q : St) : g 0 q = 0 := by simp [g]

theorem g_of_le {q : St} {m : ℕ} (hm0 : 1 ≤ m) (hmj : m ≤ q.1.val) :
    g m q = bitSign (q.2.2.2.val.testBit (m - 1)) := by
  unfold g
  rw [if_neg (by omega), if_pos hmj]

theorem g_of_gt {q : St} {m : ℕ} (hmj : q.1.val < m) :
    g m q = if m - q.1.val ≤ 150 then gBlock q.2.1 (m - q.1.val)
      else if m - q.1.val ≤ 165 then gPart q.1 q.2.2.1 (m - q.1.val) else 0 := by
  unfold g
  rw [if_neg (by omega), if_neg (by omega)]

theorem g_of_block {q : St} {m : ℕ} (hmj : q.1.val < m) (hs : m - q.1.val ≤ 150) :
    g m q = gBlock q.2.1 (m - q.1.val) := by
  rw [g_of_gt hmj, if_pos hs]

theorem g_of_part {q : St} {m : ℕ} (hmj : q.1.val < m) (hs151 : 151 ≤ m - q.1.val)
    (hs : m - q.1.val ≤ 165) :
    g m q = gPart q.1 q.2.2.1 (m - q.1.val) := by
  rw [g_of_gt hmj, if_neg (by omega), if_pos hs]

theorem g_of_far {q : St} {m : ℕ} (hmj : q.1.val < m) (hs : 166 ≤ m - q.1.val) :
    g m q = 0 := by
  rw [g_of_gt hmj, if_neg (by omega), if_neg (by omega)]

theorem gBlock_of_le {qs : Fin 10 → Fin 2048} {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ 150) :
    gBlock qs s = (7 / 8) * signCoord (decode (qs ⟨(s - 1) / 15, by
      rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 15)]
      omega⟩))
      ⟨14 - (s - 1) % 15, by
        have h := Nat.mod_lt (s - 1) (show 0 < 15 by norm_num); omega⟩ := by
  unfold gBlock
  rw [dif_pos ⟨hs1, hs⟩]

theorem gPart_of_lt {j : Fin 15} {r : Fin (2 ^ prof j)} {s : ℕ} (hs1 : 151 ≤ s)
    (hs : s - 151 < 15) :
    gPart j r s = (7 / 8) * partSign j r ⟨14 - (s - 151), by omega⟩ := by
  unfold gPart
  rw [dif_pos ⟨hs1, hs⟩]

/-! ## 四、坐标符号公式：数据坐标直接读位，校验坐标取支撑异或 -/

/-- 11 个信息位的反序置换 `j ↦ 10 - j`（用于把 `dataCoord` 换成 `DATA`）。 -/
def rev11 : Fin 11 ≃ Fin 11 where
  toFun i := ⟨10 - i.val, by have := i.isLt; omega⟩
  invFun i := ⟨10 - i.val, by have := i.isLt; omega⟩
  left_inv i := by apply Fin.ext; simp; omega
  right_inv i := by apply Fin.ext; simp; omega

theorem rev11_val (i : Fin 11) : (rev11 i).val = 10 - i.val := rfl

theorem rev11_invol (i : Fin 11) : rev11 (rev11 i) = i := by
  apply Fin.ext
  simp [rev11_val]
  have := i.isLt; omega

/-- 支撑上的异或值：`xorBits S r = 1` 当且仅当 `S` 中取值为 1 的位个数为奇数。 -/
def xorBits (S : Finset (Fin 11)) (r : Fin 2048) : Bool :=
  decide ((∑ i ∈ S, if r.val.testBit i.val then (1 : ZMod 2) else 0) = 1)

theorem infoBit_dataBits (r : Fin 2048) (j : Fin 11) :
    infoBit (dataBits r) j = bitVal (r.val.testBit (10 - j.val)) := by
  unfold infoBit
  rw [dataBits_testBit r j]

/-- `stepT` 前驱的常用换算。 -/
theorem dataCoord_eq_DATA_rev (i : Fin 11) : dataCoord i = DATA (rev11 i) := by
  unfold DATA
  congr 1
  apply Fin.ext
  simp [rev11_val]
  have := i.isLt; omega

/-- 校验列在 `DATA` 顺序下的指标：`colVec (DATA i) e = 1 ⟺ i ∈ parSupport e`。 -/
theorem colVec_DATA_eq_indicator :
    ∀ (i : Fin 11) (e : Fin 4),
      colVec (DATA i) e = if i ∈ parSupport e then (1 : ZMod 2) else 0 := by
  decide

/-- 码字 `decode (dataBits r)` 在 `DATA i` 处的坐标就是 `r` 的第 `i` 位。 -/
theorem coord_decode_dataBits_data (r : Fin 2048) (i : Fin 11) :
    coord (decode (dataBits r)) (DATA i) = r.val.testBit i.val := by
  rw [coord_decode_DATA]
  have h := dataBits_testBit r ⟨10 - i.val, by have := i.isLt; omega⟩
  simp only [Fin.val_mk] at h
  rw [h]
  congr 1
  omega

/-- 校验坐标 `parityCoord e` 的位就是支撑 `parSupport e` 上残片位的异或。 -/
theorem parityBit_dataBits_support (r : Fin 2048) (e : Fin 4) :
    parityBit (dataBits r) e =
      ∑ i ∈ parSupport e, if r.val.testBit i.val then (1 : ZMod 2) else 0 := by
  unfold parityBit
  have hterm : ∀ j : Fin 11, infoBit (dataBits r) j * colVec (dataCoord j) e
      = (if r.val.testBit (10 - j.val) then (1 : ZMod 2) else 0) * colVec (DATA (rev11 j)) e := by
    intro j
    rw [infoBit_dataBits]
    have hdc : dataCoord j = DATA (rev11 j) := by
      unfold DATA
      congr 1
      apply Fin.ext
      simp [rev11]
      omega
    rw [hdc]
    rfl
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  have hre : (∑ j : Fin 11,
        (if r.val.testBit (10 - j.val) then (1 : ZMod 2) else 0) * colVec (DATA (rev11 j)) e)
      = ∑ i : Fin 11,
        (if r.val.testBit i.val then (1 : ZMod 2) else 0) * colVec (DATA i) e := by
    exact Fintype.sum_equiv rev11 _ _ (fun _ => rfl)
  rw [hre]
  have hterm2 : ∀ i : Fin 11,
      (if r.val.testBit i.val then (1 : ZMod 2) else 0) * colVec (DATA i) e
        = if i ∈ parSupport e then (if r.val.testBit i.val then (1 : ZMod 2) else 0) else 0 := by
    intro i
    rw [colVec_DATA_eq_indicator]
    by_cases hb : r.val.testBit i.val <;> by_cases hs : i ∈ parSupport e <;> simp [hb, hs]
  rw [Finset.sum_congr rfl (fun i _ => hterm2 i)]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp

/-- 码字在 `parityCoord e` 处的坐标 = 支撑异或。 -/
theorem coord_decode_dataBits_parity (r : Fin 2048) (e : Fin 4) :
    coord (decode (dataBits r)) (parityCoord e) = xorBits (parSupport e) r := by
  rw [coord_decode_parity]
  unfold xorBits
  rw [parityBit_dataBits_support]

/-! ## 五、翻转一个数据位：支撑内翻转坐标，支撑外不变 -/

/-- 翻转 `r : Fin 2048` 的第 `i` 个数据位（`0 ≤ i < 11`）。 -/
def flipData (i : Fin 11) (r : Fin 2048) : Fin 2048 :=
  ⟨r.val ^^^ 2 ^ i.val,
    Nat.xor_lt_two_pow r.isLt (Nat.pow_lt_pow_right (by norm_num : 1 < 2) i.isLt)⟩

theorem flipData_testBit_mem {i : Fin 11} {r : Fin 2048} {j : Fin 11} (h : j = i) :
    (flipData i r).val.testBit j.val = !(r.val.testBit j.val) := by
  subst h
  unfold flipData
  simp only
  rw [Nat.testBit_xor, Nat.testBit_two_pow_self]
  cases r.val.testBit j.val <;> simp

theorem flipData_testBit_not_mem {i : Fin 11} {r : Fin 2048} {j : Fin 11} (h : j ≠ i) :
    (flipData i r).val.testBit j.val = r.val.testBit j.val := by
  unfold flipData
  simp only
  rw [Nat.testBit_xor, Nat.testBit_two_pow, decide_eq_false (by intro hh; exact h (Fin.ext hh.symm))]
  simp

theorem xorBits_flip_mem {S : Finset (Fin 11)} {r : Fin 2048} {i : Fin 11} (h : i ∈ S) :
    xorBits S (flipData i r) = !xorBits S r := by
  unfold xorBits
  have hterm : ∀ j : Fin 11,
      (if (flipData i r).val.testBit j.val then (1 : ZMod 2) else 0)
        = (if r.val.testBit j.val then (1 : ZMod 2) else 0) + (if j = i then 1 else 0) := by
    intro j
    by_cases hj : j = i
    · subst hj
      rw [flipData_testBit_mem rfl]
      cases r.val.testBit j.val <;> simp <;> decide
    · rw [flipData_testBit_not_mem hj, if_neg hj]
      simp
  have hcalc : (∑ j ∈ S, if (flipData i r).val.testBit j.val then (1 : ZMod 2) else 0)
      = (∑ j ∈ S, if r.val.testBit j.val then (1 : ZMod 2) else 0) + 1 := by
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · intro hi; exact absurd h hi
  rw [hcalc]
  exact decide_add_one_eq_one _

theorem xorBits_flip_not_mem {S : Finset (Fin 11)} {r : Fin 2048} {i : Fin 11} (h : i ∉ S) :
    xorBits S (flipData i r) = xorBits S r := by
  unfold xorBits
  have hsum : (∑ j ∈ S, if (flipData i r).val.testBit j.val then (1 : ZMod 2) else 0)
      = ∑ j ∈ S, if r.val.testBit j.val then (1 : ZMod 2) else 0 := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hji : j ≠ i := fun he => h (he ▸ hj)
    rw [flipData_testBit_not_mem hji]
  rw [hsum]

theorem coord_decode_dataBits_flip (r : Fin 2048) {i : Fin 11} {c : Fin 15}
    (h : i ∈ suppAt c) :
    coord (decode (dataBits (flipData i r))) c = !coord (decode (dataBits r)) c := by
  have hc : c ∈ Finset.univ.image dataCoord ∪ Finset.univ.image parityCoord := by
    rw [data_union_parity]; exact Finset.mem_univ c
  rcases Finset.mem_union.mp hc with hc | hc
  · obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hc
    rw [dataCoord_eq_DATA_rev i'] at h ⊢
    rw [coord_decode_dataBits_data, coord_decode_dataBits_data]
    have hi : i = rev11 i' := (mem_suppAt_data i (rev11 i')).mp h
    rw [hi, flipData_testBit_mem rfl]
  · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hc
    rw [coord_decode_dataBits_parity, coord_decode_dataBits_parity]
    exact xorBits_flip_mem ((mem_suppAt_parity i e).mp h)

theorem coord_decode_dataBits_flip_not_mem (r : Fin 2048) {i : Fin 11} {c : Fin 15}
    (h : i ∉ suppAt c) :
    coord (decode (dataBits (flipData i r))) c = coord (decode (dataBits r)) c := by
  have hc : c ∈ Finset.univ.image dataCoord ∪ Finset.univ.image parityCoord := by
    rw [data_union_parity]; exact Finset.mem_univ c
  rcases Finset.mem_union.mp hc with hc | hc
  · obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hc
    rw [dataCoord_eq_DATA_rev i'] at h ⊢
    rw [coord_decode_dataBits_data, coord_decode_dataBits_data]
    have hi : i ≠ rev11 i' := by
      intro he; exact h (by rw [he]; exact (mem_suppAt_data (rev11 i') (rev11 i')).mpr rfl)
    rw [flipData_testBit_not_mem (Ne.symm hi)]
  · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hc
    rw [coord_decode_dataBits_parity, coord_decode_dataBits_parity]
    exact xorBits_flip_not_mem (fun hm => h ((mem_suppAt_parity i e).mpr hm))

theorem signCoord_decode_dataBits_flip (r : Fin 2048) {i : Fin 11} {c : Fin 15}
    (h : i ∈ suppAt c) :
    signCoord (decode (dataBits (flipData i r))) c = - signCoord (decode (dataBits r)) c := by
  unfold signCoord
  rw [coord_decode_dataBits_flip r h]
  cases coord (decode (dataBits r)) c <;> norm_num

/-- 只依赖支撑位的符号相等引理。 -/
theorem signCoord_dataBits_eq_of_agree {r r' : Fin 2048} {c : Fin 15}
    (h : ∀ i ∈ suppAt c, r.val.testBit i.val = r'.val.testBit i.val) :
    signCoord (decode (dataBits r)) c = signCoord (decode (dataBits r')) c := by
  have hc : c ∈ Finset.univ.image dataCoord ∪ Finset.univ.image parityCoord := by
    rw [data_union_parity]; exact Finset.mem_univ c
  rcases Finset.mem_union.mp hc with hc | hc
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    rw [dataCoord_eq_DATA_rev i] at h ⊢
    unfold signCoord
    rw [coord_decode_dataBits_data, coord_decode_dataBits_data]
    rw [h (rev11 i) ((mem_suppAt_data (rev11 i) (rev11 i)).mpr rfl)]
  · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hc
    unfold signCoord
    rw [coord_decode_dataBits_parity, coord_decode_dataBits_parity]
    unfold xorBits
    have hsum : (∑ i ∈ parSupport e, if r.val.testBit i.val then (1 : ZMod 2) else 0)
        = ∑ i ∈ parSupport e, if r'.val.testBit i.val then (1 : ZMod 2) else 0 := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [h i ((mem_suppAt_parity i e).mpr hi)]
    rw [hsum]

/-! ## 六、残片扩展与平均引理 -/

/-- `t ≤ 11` 时 `bitsToWord t r` 的数值就是 `r.val`。 -/
theorem bitsToWord_val_of_le {t : ℕ} (ht : t ≤ 11) (r : Fin (2 ^ t)) :
    (bitsToWord t r).val = r.val := by
  unfold bitsToWord
  simp only
  exact Nat.mod_eq_of_lt (by
    calc r.val < 2 ^ t := r.isLt
      _ ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) ht
      _ = 2048 := by norm_num)

theorem signAt_eq (t : ℕ) (r : Fin (2 ^ t)) (c : Fin 15) :
    signAt t r c = signCoord (decode (dataBits (bitsToWord t r))) c := rfl

/-- `t ≤ 11` 的 `Fin (2^t)` 元素数值 < 2048。 -/
theorem fin_lt_2048_of_le {t : ℕ} (ht : t ≤ 11) (x : Fin (2 ^ t)) : x.val < 2048 := by
  calc x.val < 2 ^ t := x.isLt
    _ ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) ht
    _ = 2048 := by norm_num

/-- 扩展：把 `lo` 位残片 `r` 与 `u : Fin (2^(hi-lo))` 拼成 `hi` 位残片 `r + 2^lo·u`。 -/
def ext (lo hi : ℕ) (hle : lo ≤ hi) (r : Fin (2 ^ lo)) (u : Fin (2 ^ (hi - lo))) :
    Fin (2 ^ hi) :=
  ⟨r.val + 2 ^ lo * u.val, by
    have hpow : 2 ^ hi = 2 ^ lo * 2 ^ (hi - lo) := by rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hpow]
    calc r.val + 2 ^ lo * u.val < 2 ^ lo + 2 ^ lo * u.val := by
          have := r.isLt; omega
      _ = 2 ^ lo * (u.val + 1) := by ring
      _ ≤ 2 ^ lo * 2 ^ (hi - lo) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt u.isLt)⟩

theorem ext_val (lo hi : ℕ) (hle : lo ≤ hi) (r : Fin (2 ^ lo))
    (u : Fin (2 ^ (hi - lo))) :
    (ext lo hi hle r u).val = r.val + 2 ^ lo * u.val := rfl

theorem ext_testBit (lo hi : ℕ) (hle : lo ≤ hi) (r : Fin (2 ^ lo))
    (u : Fin (2 ^ (hi - lo))) (j : ℕ) :
    (ext lo hi hle r u).val.testBit j =
      if j < lo then r.val.testBit j else u.val.testBit (j - lo) := by
  unfold ext
  simp only
  rw [show r.val + 2 ^ lo * u.val = 2 ^ lo * u.val + r.val by omega]
  exact Nat.testBit_two_pow_mul_add u.val r.isLt j

theorem ext_testBit_lt {lo hi : ℕ} (hle : lo ≤ hi) (r : Fin (2 ^ lo))
    (u : Fin (2 ^ (hi - lo))) {j : ℕ} (hj : j < lo) :
    (ext lo hi hle r u).val.testBit j = r.val.testBit j := by
  rw [ext_testBit lo hi hle r u j, if_pos hj]

/-- `Δ` 位下标上的翻转 `u ↦ u xor 2^k`。 -/
def xorFin (Δ k : ℕ) (hk : k < Δ) (u : Fin (2 ^ Δ)) : Fin (2 ^ Δ) :=
  ⟨u.val ^^^ 2 ^ k,
    Nat.xor_lt_two_pow u.isLt (Nat.pow_lt_pow_right (by norm_num : 1 < 2) hk)⟩

theorem xorFin_ne (Δ k : ℕ) (hk : k < Δ) (u : Fin (2 ^ Δ)) : xorFin Δ k hk u ≠ u := by
  intro h
  have hval : u.val ^^^ 2 ^ k = u.val := congrArg Fin.val h
  have h2 : 2 ^ k = 0 := by
    have := congrArg (fun x => x ^^^ u.val) hval
    simpa [Nat.xor_assoc, Nat.xor_comm] using this
  exact absurd h2 (by positivity)

theorem xorFin_invol (Δ k : ℕ) (hk : k < Δ) (u : Fin (2 ^ Δ)) :
    xorFin Δ k hk (xorFin Δ k hk u) = u := by
  apply Fin.ext
  unfold xorFin
  simp only
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- 下标翻转对应到残片高位翻转：`ext (u xor 2^k) = ext u xor 2^{lo+k}`。 -/
theorem ext_flip (lo hi : ℕ) (hle : lo ≤ hi) (r : Fin (2 ^ lo))
    (u : Fin (2 ^ (hi - lo))) {k : ℕ} (hk : k < hi - lo) :
    (ext lo hi hle r (xorFin (hi - lo) k hk u)).val =
      (ext lo hi hle r u).val ^^^ 2 ^ (lo + k) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [ext_testBit lo hi hle r (xorFin (hi - lo) k hk u) j]
  rw [Nat.testBit_xor, ext_testBit lo hi hle r u j, Nat.testBit_two_pow]
  by_cases hj : j < lo
  · simp only [hj, if_true]
    have hne : ¬ (lo + k = j) := by omega
    rw [decide_eq_false hne]
    simp
  · simp only [hj, if_false]
    unfold xorFin
    simp only
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    have hdec : decide (k = j - lo) = decide (lo + k = j) := by
      by_cases h : k = j - lo
      · have h' : lo + (j - lo) = j := by omega
        simp [h, h']
      · have h' : ¬ (lo + k = j) := by omega
        simp [h, h']
    rw [hdec]

/-- 在 `hi` 层翻转一个自由支撑位 `i0`（`lo ≤ i0 < hi`）使 `signAt` 变号。 -/
theorem signAt_ext_xor {lo hi : ℕ} (hle : lo ≤ hi) (hhi : hi ≤ 11)
    (r : Fin (2 ^ lo)) (u : Fin (2 ^ (hi - lo))) {i0 : Fin 11}
    (hlo : lo ≤ i0.val) (hi0lt : i0.val < hi) {c : Fin 15} (hmem : i0 ∈ suppAt c) :
    signAt hi (ext lo hi hle r (xorFin (hi - lo) (i0.val - lo) (by omega) u)) c
      = - signAt hi (ext lo hi hle r u) c := by
  have hk : i0.val - lo < hi - lo := by omega
  rw [signAt_eq, signAt_eq]
  set v := ext lo hi hle r u
  set v' := ext lo hi hle r (xorFin (hi - lo) (i0.val - lo) hk u)
  have hv' : v'.val = v.val ^^^ 2 ^ i0.val := by
    have h := ext_flip lo hi hle r u hk
    have hsum : lo + (i0.val - lo) = i0.val := by omega
    simpa [v, v', hsum] using h
  have hbw : bitsToWord hi v' = flipData i0 (bitsToWord hi v) := by
    apply Fin.ext
    simp only [bitsToWord, flipData]
    rw [Nat.mod_eq_of_lt (fin_lt_2048_of_le hhi v'), Nat.mod_eq_of_lt (fin_lt_2048_of_le hhi v), hv']
  rw [hbw]
  exact signCoord_decode_dataBits_flip (bitsToWord hi v) hmem

/-- 一般残片扩展平均：`lo ≤ hi ≤ 11` 时，`hi` 层扩展在 `u` 上平均等于 `2^Δ · lo` 层符号。 -/
theorem partSignN_extend {lo hi : ℕ} (hle : lo ≤ hi) (hhi : hi ≤ 11)
    (r : Fin (2 ^ lo)) (c : Fin 15) :
    (∑ u : Fin (2 ^ (hi - lo)), partSignN hi (ext lo hi hle r u) c)
      = 2 ^ (hi - lo) * partSignN lo r c := by
  by_cases hlo : readableAt lo c = true
  · -- 情形 A：`lo` 层已可定位，全部扩展同值
    have hhi_read : readableAt hi c = true := readableAt_mono hle hlo
    have hconst : ∀ u, partSignN hi (ext lo hi hle r u) c = partSignN lo r c := by
      intro u
      rw [partSignN_of_readable hhi_read, partSignN_of_readable hlo]
      rw [signAt_eq, signAt_eq]
      apply signCoord_dataBits_eq_of_agree
      intro i hi_mem
      have hilt : i.val < lo := (readableAt_iff.mp hlo) i hi_mem
      have h1 : (bitsToWord hi (ext lo hi hle r u)).val = (ext lo hi hle r u).val :=
        bitsToWord_val_of_le hhi _
      have h2 : (bitsToWord lo r).val = r.val :=
        bitsToWord_val_of_le (le_trans hle hhi) r
      rw [h1, h2]
      exact ext_testBit_lt hle r u hilt
    calc (∑ u : Fin (2 ^ (hi - lo)), partSignN hi (ext lo hi hle r u) c)
        = ∑ u : Fin (2 ^ (hi - lo)), partSignN lo r c :=
          Finset.sum_congr rfl (fun u _ => hconst u)
      _ = 2 ^ (hi - lo) * partSignN lo r c := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  · have hnotlo : readableAt lo c = false := by
      cases h : readableAt lo c <;> simp_all
    by_cases hhi_read : readableAt hi c = true
    · -- 情形 B：`lo` 层不可定位、`hi` 层可定位；自由位翻转配对求和为 0
      have hnotall : ∃ i, i ∈ suppAt c ∧ ¬ i.val < lo := by
        by_contra hcon
        have hall : ∀ i ∈ suppAt c, i.val < lo := by
          intro i hi
          by_contra hlt
          exact hcon ⟨i, hi, hlt⟩
        exact hlo (readableAt_iff.mpr hall)
      obtain ⟨i0, hi0mem, hi0ge⟩ := hnotall
      have hi0lt : i0.val < hi := (readableAt_iff.mp hhi_read) i0 hi0mem
      have hk : i0.val - lo < hi - lo := by omega
      let f : Fin (2 ^ (hi - lo)) → ℚ := fun u => partSignN hi (ext lo hi hle r u) c
      have hf_neg : ∀ u, f (xorFin (hi - lo) (i0.val - lo) hk u) = - f u := by
        intro u
        show partSignN hi (ext lo hi hle r (xorFin (hi - lo) (i0.val - lo) hk u)) c = - partSignN hi (ext lo hi hle r u) c
        rw [partSignN_of_readable hhi_read, partSignN_of_readable hhi_read]
        exact signAt_ext_xor hle hhi r u (by omega) hi0lt hi0mem
      have hf_ne : ∀ u, f u ≠ 0 := by
        intro u
        show partSignN hi (ext lo hi hle r u) c ≠ 0
        rw [partSignN_of_readable hhi_read]
        unfold signAt signCoord
        split_ifs <;> norm_num
      have hsum0 : (∑ u : Fin (2 ^ (hi - lo)), f u) = 0 := by
        have h := Finset.sum_ninvolution (s := Finset.univ) (f := f)
          (g := xorFin (hi - lo) (i0.val - lo) hk)
          (fun u => by rw [hf_neg u]; ring)
          (fun u _ => xorFin_ne (hi - lo) (i0.val - lo) hk u)
          (fun _ => Finset.mem_univ _)
          (fun u => xorFin_invol (hi - lo) (i0.val - lo) hk u)
        simpa using h
      show (∑ u : Fin (2 ^ (hi - lo)), f u) = 2 ^ (hi - lo) * partSignN lo r c
      rw [hsum0, partSignN_of_not_readable hnotlo, mul_zero]
    · have hnothi : readableAt hi c = false := by
        cases h : readableAt hi c <;> simp_all
      show (∑ u : Fin (2 ^ (hi - lo)), partSignN hi (ext lo hi hle r u) c)
        = 2 ^ (hi - lo) * partSignN lo r c
      rw [Finset.sum_eq_zero (fun u _ => partSignN_of_not_readable hnothi),
        partSignN_of_not_readable hnotlo, mul_zero]

/-! ## 七、相位前驱 `predPhase` 与残片扩展平均的相位版本 -/

/-- 相位 `j` 的前驱相位 `j-1`（`j = 0` 时约定为 0，仅在 `j ≥ 1` 时使用）。 -/
def predPhase (j : Fin 15) : Fin 15 := ⟨j.val - 1, by have := j.isLt; omega⟩

theorem predPhase_val (j : Fin 15) : (predPhase j).val = j.val - 1 := rfl

/-- `prof` 沿前驱相位单调：`prof j ≤ prof (predPhase j)`。 -/
theorem prof_predPhase_le (j : Fin 15) : prof j ≤ prof (predPhase j) := by
  rcases Nat.eq_zero_or_pos j.val with h0 | hpos
  · have hj0 : j = 0 := Fin.ext h0
    subst hj0
    rfl
  · have h := prof_anti (predPhase j) (by have h := predPhase_val j; have := j.isLt; omega)
    have hjeq : (⟨(predPhase j).val + 1, by have h := predPhase_val j; have := j.isLt; omega⟩ : Fin 15) = j := by
      apply Fin.ext
      show (predPhase j).val + 1 = j.val
      have h := predPhase_val j
      omega
    rwa [hjeq] at h

/-- 相位 `j` 的残片扩展位数 `Δ = prof(j-1) - prof j`。 -/
abbrev dprof (j : Fin 15) : ℕ := prof (predPhase j) - prof j

/-- 相位 `j` 的残片扩展平均：`∑_u partSign (j-1) (r + 2^{t_j}·u) c = 2^Δ · partSign j r c`。 -/
theorem partSign_extend (j : Fin 15) (r : Fin (2 ^ prof j)) (c : Fin 15) :
    (∑ u : Fin (2 ^ dprof j),
        partSign (predPhase j) (ext (prof j) (prof (predPhase j)) (prof_predPhase_le j) r u) c)
      = 2 ^ dprof j * partSign j r c := by
  have hhi : prof (predPhase j) ≤ 11 := prof_le_eleven (predPhase j)
  have h := partSignN_extend (prof_predPhase_le j) hhi r c
  simpa [partSign] using h

/-! ## 八、逐状态平方和与总分 `20083/160` -/

theorem gBlock_sq {qs : Fin 10 → Fin 2048} {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ 150) :
    (gBlock qs s) ^ 2 = 49 / 64 := by
  rw [gBlock_of_le hs1 hs]
  unfold signCoord
  split_ifs <;> norm_num

theorem gPart_sq {j : Fin 15} {r : Fin (2 ^ prof j)} {s : ℕ} (hs1 : 151 ≤ s)
    (hs : s - 151 < 15) :
    (gPart j r s) ^ 2 =
      if readableAt (prof j) ⟨14 - (s - 151), by omega⟩ then (49 / 64 : ℚ) else 0 := by
  rw [gPart_of_lt hs1 hs, mul_pow, partSign_sq]
  split_ifs <;> norm_num

/-- 坐标反序 `i ↦ 14 - i`（残片坐标遍历的换元）。 -/
def rev15 : Fin 15 ≃ Fin 15 where
  toFun i := ⟨14 - i.val, by have := i.isLt; omega⟩
  invFun i := ⟨14 - i.val, by have := i.isLt; omega⟩
  left_inv i := by apply Fin.ext; simp; have := i.isLt; omega
  right_inv i := by apply Fin.ext; simp; have := i.isLt; omega

/-- 可定位坐标的指示和 = `unitsPhase j`。 -/
theorem sum_readable_indicator (j : Fin 15) :
    (∑ c : Fin 15, (if readableAt (prof j) c then (1 : ℚ) else 0)) = unitsPhase j := by
  rw [← units_count_phase j]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- 逐状态前 179 项平方和：`j + 150·49/64 + (49/64)·unitsPhase j`。 -/
theorem sum_sq_per_state (q : St) :
    (∑ m ∈ Finset.range 179, (g (m + 1) q) ^ 2)
      = (q.1.val : ℚ) + 150 * 49 / 64 + (49 / 64) * unitsPhase q.1 := by
  obtain ⟨j, qs, r, w⟩ := q
  have hsplit : 179 = j.val + 150 + 15 + (14 - j.val) := by have := j.isLt; omega
  rw [hsplit, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  have hA : (∑ i ∈ Finset.range j.val, (g (i + 1) ⟨j, qs, r, w⟩) ^ 2) = (j.val : ℚ) := by
    have hcongr : (∑ i ∈ Finset.range j.val, (g (i + 1) ⟨j, qs, r, w⟩) ^ 2)
        = ∑ i ∈ Finset.range j.val, (1 : ℚ) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Finset.mem_range] at hi
      rw [g_of_le (q := ⟨j, qs, r, w⟩) (m := i + 1) (by omega) (by show i + 1 ≤ j.val; omega)]
      unfold bitSign
      split_ifs <;> norm_num
    rw [hcongr]
    simp
  have hB : (∑ i ∈ Finset.range 150, (g (j.val + i + 1) ⟨j, qs, r, w⟩) ^ 2)
      = 150 * 49 / 64 := by
    have hcongr : (∑ i ∈ Finset.range 150, (g (j.val + i + 1) ⟨j, qs, r, w⟩) ^ 2)
        = ∑ i ∈ Finset.range 150, (49 / 64 : ℚ) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Finset.mem_range] at hi
      have hmj : (⟨j, qs, r, w⟩ : St).1.val < j.val + i + 1 := by
        show j.val < j.val + i + 1; omega
      have hs : j.val + i + 1 - (⟨j, qs, r, w⟩ : St).1.val ≤ 150 := by
        show j.val + i + 1 - j.val ≤ 150; omega
      rw [g_of_block hmj hs]
      exact gBlock_sq (by omega) (by omega)
    rw [hcongr]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num
  have hC : (∑ i ∈ Finset.range 15, (g (j.val + 150 + i + 1) ⟨j, qs, r, w⟩) ^ 2)
      = (49 / 64) * unitsPhase j := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun k => (g (j.val + 150 + k + 1) ⟨j, qs, r, w⟩) ^ 2) 15]
    have hterm : ∀ i : Fin 15,
        (g (j.val + 150 + (i : ℕ) + 1) ⟨j, qs, r, w⟩) ^ 2
          = (49 / 64 : ℚ) * (if readableAt (prof j) (rev15 i) then (1 : ℚ) else 0) := by
      intro i
      have hmj : (⟨j, qs, r, w⟩ : St).1.val < j.val + 150 + i.val + 1 := by
        show j.val < j.val + 150 + i.val + 1; omega
      have hs151 : 151 ≤ j.val + 150 + i.val + 1 - (⟨j, qs, r, w⟩ : St).1.val := by
        show 151 ≤ j.val + 150 + i.val + 1 - j.val; omega
      have hs165 : j.val + 150 + i.val + 1 - (⟨j, qs, r, w⟩ : St).1.val ≤ 165 := by
        show j.val + 150 + i.val + 1 - j.val ≤ 165; omega
      rw [g_of_part hmj hs151 hs165]
      have hs : j.val + 150 + i.val + 1 - (⟨j, qs, r, w⟩ : St).1.val = 151 + i.val := by
        show j.val + 150 + i.val + 1 - j.val = 151 + i.val; omega
      rw [hs, gPart_of_lt (s := 151 + i.val) (by omega) (by omega)]
      have hc : (⟨14 - (151 + i.val - 151), by omega⟩ : Fin 15) = rev15 i := by
        apply Fin.ext; simp [rev15]
      rw [hc, mul_pow, partSign_sq]
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum]
    have hsum : (∑ i : Fin 15, (if readableAt (prof j) (rev15 i) then (1 : ℚ) else 0))
        = unitsPhase j := by
      have heq : (∑ i : Fin 15, (if readableAt (prof j) (rev15 i) then (1 : ℚ) else 0))
          = ∑ c : Fin 15, (if readableAt (prof j) c then (1 : ℚ) else 0) :=
        Fintype.sum_equiv rev15 _ _ (fun _ => rfl)
      rw [heq, sum_readable_indicator j]
    rw [hsum]
  have hD : (∑ i ∈ Finset.range (14 - j.val),
        (g (j.val + 150 + 15 + i + 1) ⟨j, qs, r, w⟩) ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    have hfar : 166 ≤ j.val + 150 + 15 + i + 1 - (⟨j, qs, r, w⟩ : St).1.val := by
      show 166 ≤ j.val + 150 + 15 + i + 1 - j.val; omega
    rw [g_of_far (m := j.val + 150 + 15 + i + 1)
      (by show j.val < j.val + 150 + 15 + i + 1; omega) hfar]
    norm_num
  rw [hA, hB, hC, hD]
  ring

/-- 固定相位分层的权和：`∑_{q} π(q)·F(j_q) = (1/15)∑_j F(j)`。 -/
theorem sum_pi_phase (F : Fin 15 → ℚ) :
    (∑ q : St, piT q * F q.1) = (1 / 15) * ∑ j : Fin 15, F j := by
  rw [Fintype.sum_sigma]
  have hinner : ∀ j : Fin 15,
      (∑ x : (Fin 10 → Fin 2048) × Fin (2 ^ prof j) × Fin (2 ^ (j : ℕ)), piT ⟨j, x⟩ * F j)
        = (1 / 15) * F j := by
    intro j
    rw [← Finset.sum_mul]
    have hsum : (∑ x : (Fin 10 → Fin 2048) × Fin (2 ^ prof j) × Fin (2 ^ (j : ℕ)), piT ⟨j, x⟩)
        = 1 / 15 := by
      simp only [Fintype.sum_prod_type]
      exact sum_pi_qs j
    rw [hsum]
  rw [Finset.sum_congr rfl (fun j _ => hinner j), ← Finset.mul_sum]

theorem sum_phase_j : (∑ j : Fin 15, (j : ℚ)) = 105 := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (j : ℚ)) 15]
  norm_num [Finset.sum_range_succ]

theorem sum_phase_units : (∑ j : Fin 15, (unitsPhase j : ℚ)) = 72 := by
  simp [Fin.sum_univ_succ, unitsPhase, prof, unitsVal]
  norm_num

theorem sum_phase_units_mul :
    (∑ j : Fin 15, (49 / 64 : ℚ) * unitsPhase j) = (49 / 64) * 72 := by
  rw [← Finset.mul_sum, sum_phase_units]

/-- 相位平均得分：`(1/15)∑_j [j + 150·49/64 + (49/64)·unitsPhase j] = 3787/30`。 -/
theorem hscore :
    (∑ j : Fin 15, ((j : ℚ) + 150 * 49 / 64 + (49 / 64) * unitsPhase j)) / 15 = 20083 / 160 := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hconst : (∑ j : Fin 15, (150 * 49 / 64 : ℚ)) = 15 * (150 * 49 / 64) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  rw [hconst, sum_phase_units_mul, sum_phase_j]
  norm_num

/-- 前 179 项总和 `= 3787/30 = 126 + 7/30`。 -/
theorem sum_sq_total :
    (∑ i ∈ Finset.range 179, ∑ q : St, piT q * (g (i + 1) q) ^ 2) = 20083 / 160 := by
  rw [Finset.sum_comm]
  have hinner : ∀ q : St,
      (∑ i ∈ Finset.range 179, piT q * (g (i + 1) q) ^ 2)
        = piT q * ((q.1.val : ℚ) + 150 * 49 / 64 + (49 / 64) * unitsPhase q.1) := by
    intro q
    rw [← Finset.mul_sum, sum_sq_per_state q]
  rw [Finset.sum_congr rfl (fun q _ => hinner q)]
  have hexp : ∀ q : St,
      piT q * ((q.1.val : ℚ) + 150 * 49 / 64 + (49 / 64) * unitsPhase q.1)
        = piT q * (q.1.val : ℚ) + piT q * (150 * 49 / 64)
          + piT q * ((49 / 64) * unitsPhase q.1) := by
    intro q; ring
  rw [Finset.sum_congr rfl (fun q _ => hexp q), Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [sum_pi_phase (fun j => (j : ℚ)), sum_pi_phase (fun _ => (150 * 49 / 64 : ℚ)),
    sum_pi_phase (fun j => (49 / 64) * unitsPhase j)]
  have h1 : (1 / 15 : ℚ) * ∑ j : Fin 15, (j : ℚ) = 7 := by rw [sum_phase_j]; norm_num
  have h2 : (1 / 15 : ℚ) * ∑ j : Fin 15, (150 * 49 / 64 : ℚ) = 150 * 49 / 64 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
  have h3 : (1 / 15 : ℚ) * ∑ j : Fin 15, (49 / 64 : ℚ) * unitsPhase j = (49 / 64) * 72 / 15 := by
    rw [sum_phase_units_mul]; norm_num
  rw [h1, h2, h3]
  norm_num

/-- 总分严格超过 `F(R) = 251/2`：`20083/160 = 251/2 + 3/160`。 -/
theorem hscore_gt :
    (251 / 2 : ℚ) < ∑ i ∈ Finset.range 179, ∑ q : St, piT q * (g (i + 1) q) ^ 2 := by
  rw [sum_sq_total]
  norm_num

/-! ## 九、`stepT` 的前驱刻画：正相位 `j ≥ 1` -/

theorem two_mul_add_lt_pow_succ {n : ℕ} (w : Fin (2 ^ n)) (b : Bool) :
    2 * w.val + (if b then 1 else 0) < 2 ^ (n + 1) := by
  have hb : (if b then (1 : ℕ) else 0) < 2 := by cases b <;> norm_num
  have hw := w.isLt
  have h2 : (2 : ℕ) ^ (n + 1) = 2 ^ n * 2 := pow_succ _ _
  rw [h2]
  omega

theorem bitVal_testBit_zero (n : ℕ) : (if n.testBit 0 then 1 else 0) = n % 2 := by
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

theorem div_two_mul_add (w b : ℕ) (hb : b < 2) : (2 * w + b) / 2 = w := by
  rw [Nat.mul_add_div (by norm_num : 0 < 2), Nat.div_eq_of_lt hb]
  omega

theorem mod_two_mul_add (w b : ℕ) (hb : b < 2) : (2 * w + b) % 2 = b := by
  have h : 2 * w + b = b + 2 * w := by ring
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

theorem mod_two_of_testBit_zero {n : ℕ} {b : Bool} (h : n.testBit 0 = b) :
    n % 2 = if b then 1 else 0 := by
  rw [Nat.testBit_zero] at h
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
  · rw [h2]; cases b <;> simp_all
  · rw [h2]; cases b <;> simp_all

/-- `St` 的相等判据：逐分量比较相位、队列、残片数值、前缀数值。 -/
theorem st_ext {j j' : Fin 15} {qs qs' : Fin 10 → Fin 2048}
    {r : Fin (2 ^ prof j)} {r' : Fin (2 ^ prof j')} {w : Fin (2 ^ j.val)} {w' : Fin (2 ^ j'.val)}
    (hj : j = j') (hq : qs = qs') (hr : r.val = r'.val) (hw : w.val = w'.val) :
    (⟨j, qs, r, w⟩ : St) = ⟨j', qs', r', w'⟩ := by
  subst hj
  subst hq
  exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Prod.ext (Fin.ext hr) (Fin.ext hw))))

/-- `stepT` 在 `j < 14` 分支的展开（追加并删位）。 -/
theorem stepT_of_lt {p : St} {b : Bool} (hp : p.1.val < 14) :
    stepT p b = ⟨⟨p.1.val + 1, by omega⟩, p.2.1,
      ⟨p.2.2.1.val % 2 ^ prof ⟨p.1.val + 1, by omega⟩, Nat.mod_lt _ (by positivity)⟩,
      ⟨2 * p.2.2.2.val + (if b then 1 else 0), by
        have hw := p.2.2.2.isLt
        have h2 : (2 : ℕ) ^ (p.1.val + 1) = 2 ^ p.1.val * 2 := pow_succ _ _
        have hb : (if b then (1 : ℕ) else 0) < 2 := by cases b <;> norm_num
        rw [h2]; omega⟩⟩ := by
  unfold stepT
  rw [dif_pos hp]

/-- `stepT` 在 `j = 14` 分支的展开（封块）。 -/
theorem stepT_of_ge14 {p : St} {b : Bool} (hp : ¬ p.1.val < 14) :
    stepT p b = ⟨0, push (labelOf ⟨2 * p.2.2.2.val + (if b then 1 else 0), by
        have hj : p.1.val = 14 := by have := p.1.isLt; omega
        have hw14 : p.2.2.2.val < 2 ^ 14 := by
          calc p.2.2.2.val < 2 ^ p.1.val := p.2.2.2.isLt
            _ = 2 ^ 14 := by rw [hj]
        have h2 : (2 : ℕ) ^ 15 = 2 ^ 14 * 2 := by norm_num
        have hb : (if b then (1 : ℕ) else 0) < 2 := by cases b <;> norm_num
        rw [h2]; omega⟩) p.2.1,
      dataBits (p.2.1 ⟨9, by omega⟩), ⟨0, by norm_num⟩⟩ := by
  unfold stepT
  rw [dif_neg hp]

/-- 前驱前缀 `(j-1, w/2)`。 -/
abbrev predW (j : Fin 15) (w : Fin (2 ^ j.val)) : Fin (2 ^ (predPhase j).val) :=
  ⟨w.val / 2, by
    rcases Nat.eq_zero_or_pos j.val with h0 | hpos
    · have hw0 : w.val = 0 := by
        have h := w.isLt
        have h1 : (2 : ℕ) ^ j.val = 1 := by rw [h0]; norm_num
        omega
      have hp : (predPhase j).val = 0 := by rw [predPhase_val, h0]
      rw [hw0, hp]; norm_num
    · rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
      have h2 : (2 : ℕ) ^ j.val = 2 ^ (predPhase j).val * 2 := by
        rw [show j.val = (predPhase j).val + 1 by rw [predPhase_val]; omega, pow_succ]
      rw [← h2]; exact w.isLt⟩

/-- 前驱输入位：`w` 的最低位（滞后 1 的原始位）。 -/
def predB {j : Fin 15} (w : Fin (2 ^ j.val)) : Bool := w.val.testBit 0

/-- 前驱残片 `r + 2^{prof j}·u`（扩展回 `prof(j-1)` 位）。 -/
abbrev predR (j : Fin 15) (r : Fin (2 ^ prof j)) (u : Fin (2 ^ dprof j)) :
    Fin (2 ^ prof (predPhase j)) :=
  ext (prof j) (prof (predPhase j)) (prof_predPhase_le j) r u

/-- 正相位目标 `⟨j, qs, r, w⟩` 的第 `u` 个前驱。 -/
abbrev predSt (j : Fin 15) (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof j))
    (w : Fin (2 ^ j.val)) (u : Fin (2 ^ dprof j)) : St :=
  ⟨predPhase j, qs, predR j r u, predW j w⟩

theorem predSt_phase (j : Fin 15) (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof j))
    (w : Fin (2 ^ j.val)) (u : Fin (2 ^ dprof j)) :
    (predSt j qs r w u).1.val = j.val - 1 := rfl

theorem predSt_qs (j : Fin 15) (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof j))
    (w : Fin (2 ^ j.val)) (u : Fin (2 ^ dprof j)) :
    (predSt j qs r w u).2.1 = qs := rfl

theorem predSt_r_val (j : Fin 15) (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof j))
    (w : Fin (2 ^ j.val)) (u : Fin (2 ^ dprof j)) :
    (predSt j qs r w u).2.2.1.val = r.val + 2 ^ prof j * u.val := rfl

theorem predSt_w_val (j : Fin 15) (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof j))
    (w : Fin (2 ^ j.val)) (u : Fin (2 ^ dprof j)) :
    (predSt j qs r w u).2.2.2.val = w.val / 2 := rfl

/-- `predSt` 确实是 `stepT` 的前驱（输入位 `predB w`，`j ≥ 1`）。 -/
theorem stepT_predSt (j : Fin 15) (hj : 0 < j.val) (qs : Fin 10 → Fin 2048)
    (r : Fin (2 ^ prof j)) (w : Fin (2 ^ j.val)) (u : Fin (2 ^ dprof j)) :
    stepT (predSt j qs r w u) (predB w) = ⟨j, qs, r, w⟩ := by
  have hlt : (predSt j qs r w u).1.val < 14 := by
    show (predPhase j).val < 14
    rw [predPhase_val]; have := j.isLt; omega
  rw [stepT_of_lt hlt]
  apply st_ext
  · apply Fin.ext
    show (predPhase j).val + 1 = j.val
    rw [predPhase_val]; omega
  · rfl
  · -- 残片取模 = r
    show (predR j r u).val % 2 ^ prof ⟨(predPhase j).val + 1, _⟩ = r.val
    have hjeq : (⟨(predPhase j).val + 1, by have h := predPhase_val j; have := j.isLt; omega⟩ : Fin 15) = j := by
      apply Fin.ext
      show (predPhase j).val + 1 = j.val
      rw [predPhase_val]; omega
    rw [hjeq]
    show (predR j r u).val % 2 ^ prof j = r.val
    have hv : (predR j r u).val = r.val + 2 ^ prof j * u.val := rfl
    rw [hv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
  · -- 前缀位复原
    show 2 * (predW j w).val + (if predB w then 1 else 0) = w.val
    show 2 * (w.val / 2) + (if w.val.testBit 0 then 1 else 0) = w.val
    rw [bitVal_testBit_zero, Nat.div_add_mod]

/-- 正相位目标的**所有**前驱恰为 `predSt j qs r w u`（`u : Fin (2^Δ)`），输入位必为 `predB w`。 -/
theorem stepT_eq_iff_pred {j : Fin 15} (hj : 0 < j.val) {qs : Fin 10 → Fin 2048}
    {r : Fin (2 ^ prof j)} {w : Fin (2 ^ j.val)} (b : Bool) (p : St) :
    stepT p b = ⟨j, qs, r, w⟩ ↔
      ∃ u : Fin (2 ^ dprof j), p = predSt j qs r w u ∧ b = predB w := by
  constructor
  · intro h
    obtain ⟨j', qs', r', w'⟩ := p
    have hlt : j'.val < 14 := by
      by_contra hge
      have hp14 : ¬ j'.val < 14 := by omega
      rw [stepT_of_ge14 (p := ⟨j', qs', r', w'⟩) (b := b) hp14] at h
      have h0 : (0 : ℕ) = j.val := by
        have := congrArg (fun q : St => q.1.val) h
        simpa using this
      omega
    rw [stepT_of_lt (p := ⟨j', qs', r', w'⟩) (b := b) hlt] at h
    have h1 : j'.val + 1 = j.val := by
      have := congrArg (fun q : St => q.1.val) h
      simpa using this
    have hjnext : (⟨j'.val + 1, by omega⟩ : Fin 15) = j := Fin.ext h1
    have hq : qs' = qs := by
      have := congrArg (fun q : St => q.2.1) h
      simpa using this
    have hr : r'.val % 2 ^ prof ⟨j'.val + 1, by omega⟩ = r.val := by
      have := congrArg (fun q : St => q.2.2.1.val) h
      simpa using this
    rw [hjnext] at hr
    have hw : 2 * w'.val + (if b then 1 else 0) = w.val := by
      have := congrArg (fun q : St => q.2.2.2.val) h
      simpa using this
    have hj'eq : j' = predPhase j := by
      apply Fin.ext
      show j'.val = j.val - 1
      omega
    have hr'lt : r'.val < 2 ^ prof (predPhase j) := by
      calc r'.val < 2 ^ prof j' := r'.isLt
        _ = 2 ^ prof (predPhase j) := by rw [hj'eq]
    have hpow : 2 ^ prof (predPhase j) = 2 ^ dprof j * 2 ^ prof j := by
      rw [← pow_add]; congr 1
      simp only [dprof]; have := prof_predPhase_le j; omega
    have hu : r'.val / 2 ^ prof j < 2 ^ dprof j := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (prof j))]
      rw [hpow] at hr'lt; exact hr'lt
    let u : Fin (2 ^ dprof j) := ⟨r'.val / 2 ^ prof j, hu⟩
    refine ⟨u, ?_, ?_⟩
    · apply st_ext
      · exact hj'eq
      · exact hq
      · show r'.val = (predR j r u).val
        show r'.val = r.val + 2 ^ prof j * (r'.val / 2 ^ prof j)
        rw [← hr, Nat.add_comm, Nat.div_add_mod]
      · show w'.val = (predW j w).val
        show w'.val = w.val / 2
        rw [← hw]
        exact (div_two_mul_add w'.val _ (by cases b <;> norm_num)).symm
    · have hmod : w.val % 2 = if b then 1 else 0 := by
        rw [← hw]
        exact mod_two_mul_add w'.val _ (by cases b <;> norm_num)
      unfold predB
      rw [Nat.testBit_zero, hmod]
      cases b <;> simp
  · rintro ⟨u, rfl, rfl⟩
    exact stepT_predSt j hj qs r w u

/-- 正相位目标的分输入前驱和：只有 `b = predB w` 时有前驱，且为 `∑_u F(predSt u)`。 -/
theorem sum_step_preimage_pos_b {j : Fin 15} (hj : 0 < j.val) {qs : Fin 10 → Fin 2048}
    {r : Fin (2 ^ prof j)} {w : Fin (2 ^ j.val)} (b : Bool) (F : St → ℚ) :
    (∑ p : St, if stepT p b = ⟨j, qs, r, w⟩ then F p else 0)
      = if predB w = b then
          ∑ u : Fin (2 ^ dprof j), F (predSt j qs r w u)
        else 0 := by
  by_cases hb : predB w = b
  · rw [if_pos hb]
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_nbij (fun u : Fin (2 ^ dprof j) => predSt j qs r w u) ?_ ?_ ?_ ?_
    · intro u _
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hb]
      exact stepT_predSt j hj qs r w u
    · intro u1 _ u2 _ h
      have hval := congrArg (fun p : St => p.2.2.1.val) h
      have hval' : r.val + 2 ^ prof j * u1.val = r.val + 2 ^ prof j * u2.val := by
        simpa [predSt, predR, ext] using hval
      have h2 : 2 ^ prof j * u1.val = 2 ^ prof j * u2.val := Nat.add_left_cancel hval'
      have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (prof j)) h2
      exact Fin.ext this
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨u, hpu, _⟩ := (stepT_eq_iff_pred hj b p).mp hp
      exact ⟨u, Finset.mem_univ _, hpu.symm⟩
    · intro u _
      rfl
  · rw [if_neg hb]
    apply Finset.sum_eq_zero
    intro p _
    by_cases h : stepT p b = ⟨j, qs, r, w⟩
    · exfalso
      obtain ⟨u, _, hb'⟩ := (stepT_eq_iff_pred hj b p).mp h
      exact hb hb'.symm
    · simp [h]

/-! ## 十、`stepT` 的前驱刻画：封块目标 `j = 0` -/

/-- 封块前驱的队列：`(qs 1, …, qs 9, dataBits r)`。 -/
abbrev sealQueue (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof 0)) : Fin 10 → Fin 2048 :=
  fun i => if hi : i.val < 9 then qs ⟨i.val + 1, by omega⟩
    else dataBits (fullOfR r)

theorem sealQueue_lt9 (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof 0)) (i : Fin 10)
    (hi : i.val < 9) : sealQueue qs r i = qs ⟨i.val + 1, by omega⟩ := by
  unfold sealQueue
  rw [dif_pos hi]

theorem sealQueue_nine (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof 0)) :
    sealQueue qs r ⟨9, by norm_num⟩ = dataBits (fullOfR r) := by
  unfold sealQueue
  rw [dif_neg (by norm_num)]

/-- 封块目标 `⟨0, qs, r, w⟩` 的 `W`-前驱。 -/
abbrev sealSt (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof 0)) (W : Word15) : St :=
  ⟨14, sealQueue qs r, ⟨0, by rw [prof_fourteen]; norm_num⟩, ⟨W.val / 2, by
    have hw := W.isLt
    have h2 : (2 : ℕ) ^ ((14 : Fin 15).val) * 2 = 2 ^ 15 := by norm_num
    rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2), h2]; exact hw⟩⟩

theorem sealSt_phase (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof 0)) (W : Word15) :
    (sealSt qs r W).1 = 14 := rfl

theorem sealSt_qs (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof 0)) (W : Word15) :
    (sealSt qs r W).2.1 = sealQueue qs r := rfl

theorem sealSt_r (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof 0)) (W : Word15) :
    (sealSt qs r W).2.2.1.val = 0 := rfl

theorem sealSt_w_val (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof 0)) (W : Word15) :
    (sealSt qs r W).2.2.2.val = W.val / 2 := rfl

/-- 封块前驱的队列压入：`labelOf W = qs 0` 时 `push (labelOf W) (sealQueue qs r) = qs`。 -/
theorem push_sealQueue {qs : Fin 10 → Fin 2048} {r : Fin (2 ^ prof 0)} {W : Word15}
    (hW : labelOf W = qs 0) : push (labelOf W) (sealQueue qs r) = qs := by
  funext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
  · rw [push_zero, hW]
  · change push (labelOf W) (sealQueue qs r) ⟨k.val + 1, by have := k.isLt; omega⟩ = qs k.succ
    rw [push_succ]
    rw [sealQueue_lt9 qs r k.castSucc (by have := k.isLt; simp)]
    congr 1

theorem dataBits_sealQueue_nine (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof 0)) :
    dataBits (sealQueue qs r ⟨9, by norm_num⟩) = r := by
  rw [sealQueue_nine]
  have h := dataBits_invol (fullOfR r)
  rw [h]
  apply Fin.ext
  rfl

/-- 封块前驱 `sealSt qs r W` 在输入 `W` 的最低位下确实到达目标 `⟨0, qs, r, w⟩`。 -/
theorem stepT_sealSt {qs : Fin 10 → Fin 2048} {r : Fin (2 ^ prof 0)} (W : Word15)
    (hW : labelOf W = qs 0) (w : Fin (2 ^ (0 : Fin 15).val)) :
    stepT (sealSt qs r W) (W.val.testBit 0) = ⟨0, qs, r, w⟩ := by
  have hge : ¬ (sealSt qs r W).1.val < 14 := by
    show ¬ (14 : Fin 15).val < 14; norm_num
  rw [stepT_of_ge14 hge]
  have hlab : (⟨2 * (sealSt qs r W).2.2.2.val + (if W.val.testBit 0 then 1 else 0), by
      have hj14 : (sealSt qs r W).1.val = 14 := rfl
      have hw14 : (sealSt qs r W).2.2.2.val < 2 ^ 14 := by
        calc (sealSt qs r W).2.2.2.val < 2 ^ (sealSt qs r W).1.val := (sealSt qs r W).2.2.2.isLt
          _ = 2 ^ 14 := by rw [hj14]
      have h2 : (2 : ℕ) ^ 15 = 2 ^ 14 * 2 := by norm_num
      have hb : (if W.val.testBit 0 then (1 : ℕ) else 0) < 2 := by
        split_ifs <;> norm_num
      omega⟩ : Word15) = W := by
    apply Fin.ext
    show 2 * (sealSt qs r W).2.2.2.val + (if W.val.testBit 0 then 1 else 0) = W.val
    rw [sealSt_w_val, bitVal_testBit_zero, Nat.div_add_mod]
  rw [hlab]
  apply st_ext
  · rfl
  · exact push_sealQueue hW
  · show (dataBits (sealQueue qs r ⟨9, by omega⟩)).val = r.val
    rw [dataBits_sealQueue_nine]
  · show (0 : ℕ) = w.val
    have hwlt := w.isLt
    have h2 : (2 : ℕ) ^ ((0 : Fin 15).val) = 1 := by norm_num
    omega

/-- 封块目标的**所有**前驱恰为 `sealSt qs r W`，`W` 取遍 `labelOf W = qs 0` 的 16-纤维。 -/
theorem stepT_eq_iff_seal {qs : Fin 10 → Fin 2048} {r : Fin (2 ^ prof 0)}
    {w : Fin (2 ^ (0 : Fin 15).val)} (b : Bool) (p : St) :
    stepT p b = ⟨0, qs, r, w⟩ ↔
      ∃ W : Word15, labelOf W = qs 0 ∧ p = sealSt qs r W ∧ b = W.val.testBit 0 := by
  constructor
  · intro h
    obtain ⟨j', qs', r', w'⟩ := p
    have hnotlt : ¬ j'.val < 14 := by
      intro hlt
      rw [stepT_of_lt (p := ⟨j', qs', r', w'⟩) (b := b) hlt] at h
      have h0 : j'.val + 1 = 0 := by
        have := congrArg (fun q : St => q.1.val) h
        simpa using this
      omega
    rw [stepT_of_ge14 (p := ⟨j', qs', r', w'⟩) (b := b) hnotlt] at h
    have hj14 : j'.val = 14 := by have := j'.isLt; omega
    let W : Word15 := ⟨2 * w'.val + (if b then 1 else 0), by
      have hw14 : w'.val < 2 ^ 14 := by
        calc w'.val < 2 ^ j'.val := w'.isLt
          _ = 2 ^ 14 := by rw [hj14]
      have h2 : (2 : ℕ) ^ 15 = 2 ^ 14 * 2 := by norm_num
      have hb : (if b then (1 : ℕ) else 0) < 2 := by cases b <;> norm_num
      rw [h2]; omega⟩
    have hlab : (⟨2 * w'.val + (if b then 1 else 0), by
        have hw14 : w'.val < 2 ^ 14 := by
          calc w'.val < 2 ^ j'.val := w'.isLt
            _ = 2 ^ 14 := by rw [hj14]
        have h2 : (2 : ℕ) ^ 15 = 2 ^ 14 * 2 := by norm_num
        have hb : (if b then (1 : ℕ) else 0) < 2 := by cases b <;> norm_num
        rw [h2]; omega⟩ : Word15) = W := rfl
    rw [hlab] at h
    have hpush : push (labelOf W) qs' = qs := by
      have := congrArg (fun q : St => q.2.1) h
      simpa using this
    have hdatval : (dataBits (qs' ⟨9, by omega⟩)).val = r.val := by
      have := congrArg (fun q : St => q.2.2.1.val) h
      simpa using this
    have hdat : dataBits (qs' ⟨9, by omega⟩) = r := Fin.ext hdatval
    have hlab0 : labelOf W = qs 0 := by
      have := congrArg (fun f : Fin 10 → Fin 2048 => f 0) hpush
      simpa using this
    have hqseq : qs' = sealQueue qs r := by
      funext i
      by_cases hi : i.val < 9
      · have h1 := congrArg (fun f : Fin 10 → Fin 2048 => f ⟨i.val + 1, by have := i.isLt; omega⟩) hpush
        rw [push_succ (labelOf W) qs' ⟨i.val, hi⟩] at h1
        have hcast : (⟨i.val, hi⟩ : Fin 9).castSucc = i := by apply Fin.ext; rfl
        rw [hcast] at h1
        rw [sealQueue_lt9 qs r i hi]
        exact h1
      · have hi9 : i.val = 9 := by have := i.isLt; omega
        have hi_eq : i = ⟨9, by norm_num⟩ := Fin.ext hi9
        rw [hi_eq, sealQueue_nine]
        have hq9 : qs' ⟨9, by norm_num⟩ = dataBits r := by
          have h2 := congrArg dataBits hdat
          rw [dataBits_invol] at h2
          exact h2
        rw [hq9, show fullOfR r = r from Fin.ext rfl]
    have hwval : (0 : ℕ) = w.val := by
      have := congrArg (fun q : St => q.2.2.2.val) h
      simpa using this
    have hb_eq : b = W.val.testBit 0 := by
      have hmod : W.val % 2 = if b then 1 else 0 := by
        rw [show W.val = 2 * w'.val + (if b then 1 else 0) from rfl]
        exact mod_two_mul_add w'.val _ (by cases b <;> norm_num)
      rw [Nat.testBit_zero, hmod]
      cases b <;> simp
    refine ⟨W, hlab0, ?_, hb_eq⟩
    apply st_ext
    · exact Fin.ext hj14
    · exact hqseq
    · show r'.val = 0
      have hj'14 : j' = 14 := Fin.ext hj14
      have hr'lt : r'.val < 1 := by
        calc r'.val < 2 ^ prof j' := r'.isLt
          _ = 2 ^ prof 14 := by rw [hj'14]
          _ = 1 := by rw [prof_fourteen]; norm_num
      omega
    · show w'.val = W.val / 2
      rw [show W.val = 2 * w'.val + (if b then 1 else 0) from rfl]
      exact (div_two_mul_add w'.val _ (by cases b <;> norm_num)).symm
  · rintro ⟨W, hW, rfl, rfl⟩
    exact stepT_sealSt W hW w

/-- 封块目标的分输入前驱和：在前驱纤维上求和。 -/
theorem sum_step_preimage_seal_b {qs : Fin 10 → Fin 2048} {r : Fin (2 ^ prof 0)}
    {w : Fin (2 ^ (0 : Fin 15).val)} (b : Bool) (F : St → ℚ) :
    (∑ p : St, if stepT p b = ⟨0, qs, r, w⟩ then F p else 0)
      = ∑ W : Word15,
          if labelOf W = qs 0 ∧ W.val.testBit 0 = b then F (sealSt qs r W) else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  symm
  refine Finset.sum_nbij (fun W : Word15 => sealSt qs r W) ?_ ?_ ?_ ?_
  · intro W hW
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hW
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hW.2]
    exact stepT_sealSt W hW.1 w
  · intro W1 hW1 W2 hW2 h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hW1 hW2
    have hval : W1.val / 2 = W2.val / 2 := by
      have := congrArg (fun p : St => p.2.2.2.val) h
      simpa [sealSt_w_val] using this
    have hb1 : W1.val % 2 = if b then 1 else 0 := mod_two_of_testBit_zero hW1.2
    have hb2 : W2.val % 2 = if b then 1 else 0 := mod_two_of_testBit_zero hW2.2
    have h1 := Nat.mod_add_div W1.val 2
    have h2 := Nat.mod_add_div W2.val 2
    apply Fin.ext
    omega
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨W, hW, hpW, hb⟩ := (stepT_eq_iff_seal b p).mp hp
    refine ⟨W, ?_, hpW.symm⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hW, hb.symm⟩
  · intro W _
    rfl

/-! ## 十一、`h1`：一阶带符号流 `QU = π · g 1` -/

theorem sum_const_fin (Δ : ℕ) (a : ℚ) :
    (∑ _u : Fin (2 ^ Δ), a) = 2 ^ Δ * a := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- 正相位前驱的平稳权：`π(predSt) = 2π(target)/2^Δ`。 -/
theorem piT_predSt {j : Fin 15} (hj : 0 < j.val) (qs : Fin 10 → Fin 2048)
    (r : Fin (2 ^ prof j)) (w : Fin (2 ^ j.val)) (u : Fin (2 ^ dprof j)) :
    piT (predSt j qs r w u) = 2 * piT ⟨j, qs, r, w⟩ / 2 ^ dprof j := by
  unfold piT predSt
  change 1 / (15 * 2 ^ (110 + (predPhase j).val + prof (predPhase j))) =
    2 * (1 / (15 * 2 ^ (110 + j.val + prof j))) / 2 ^ dprof j
  have hEq : (2 : ℚ) ^ (110 + (predPhase j).val + prof (predPhase j)) * 2 =
      2 ^ (110 + j.val + prof j) * 2 ^ dprof j := by
    rw [← pow_succ, ← pow_add]
    congr 1
    rw [show (predPhase j).val = j.val - 1 from rfl]
    simp only [dprof]
    have := prof_predPhase_le j
    omega
  have hstep : (2 : ℚ) * (1 / ((15 : ℚ) * 2 ^ (110 + j.val + prof j))) / (2 : ℚ) ^ dprof j
      = 2 / ((15 : ℚ) * 2 ^ (110 + j.val + prof j) * 2 ^ dprof j) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    field_simp
  rw [hstep, div_eq_div_iff (by positivity) (by positivity)]
  have heq' : (2 : ℚ) ^ (110 + j.val + prof j) * 2 ^ dprof j =
      (2 : ℚ) ^ (110 + (predPhase j).val + prof (predPhase j)) * 2 := hEq.symm
  calc (1 : ℚ) * (15 * (2 : ℚ) ^ (110 + j.val + prof j) * (2 : ℚ) ^ dprof j)
      = 15 * ((2 : ℚ) ^ (110 + j.val + prof j) * (2 : ℚ) ^ dprof j) := by ring
    _ = 15 * ((2 : ℚ) ^ (110 + (predPhase j).val + prof (predPhase j)) * 2) := by rw [heq']
    _ = 2 * (15 * (2 : ℚ) ^ (110 + (predPhase j).val + prof (predPhase j))) := by ring

/-- 封块前驱的平稳权：`π(sealSt) = π(target)/8`。 -/
theorem piT_sealSt {qs : Fin 10 → Fin 2048} {r : Fin (2 ^ prof 0)} (W : Word15)
    (w : Fin (2 ^ (0 : Fin 15).val)) :
    piT (sealSt qs r W) = piT ⟨0, qs, r, w⟩ / 8 := by
  unfold piT sealSt
  norm_num [prof_fourteen, prof_zero]

/-- 空前缀（相位 0）目标的 `g 1`：读队首标签坐标 15。 -/
theorem g_one_zero (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof 0))
    (w : Fin (2 ^ (0 : Fin 15).val)) :
    g 1 ⟨0, qs, r, w⟩ = (7 / 8) * signCoord (decode (qs 0)) (14 : Fin 15) := by
  have hmj : (⟨0, qs, r, w⟩ : St).1.val < 1 := by show (0 : Fin 15).val < 1; norm_num
  rw [g_of_block (m := 1) hmj (by show 1 - (0 : Fin 15).val ≤ 150; norm_num)]
  have hs : 1 - (⟨0, qs, r, w⟩ : St).1.val = 1 := by show 1 - (0 : Fin 15).val = 1; norm_num
  rw [hs, gBlock_of_le (by norm_num) (by norm_num)]
  simp only [Nat.sub_self, Nat.zero_div, Nat.zero_mod, Nat.sub_zero]
  rfl

/-- 正相位（`j ≥ 1`）的 `QU`：前驱质量 `2^Δ · (2π/2^Δ) = 2π`，符号由最低位定。 -/
theorem QU_pos {j : Fin 15} (hj : 0 < j.val) (qs : Fin 10 → Fin 2048)
    (r : Fin (2 ^ prof j)) (w : Fin (2 ^ j.val)) :
    QU stepT0 stepT1 piT ⟨j, qs, r, w⟩ = piT ⟨j, qs, r, w⟩ * g 1 ⟨j, qs, r, w⟩ := by
  set P := piT ⟨j, qs, r, w⟩ with hP
  have hS : (∑ u : Fin (2 ^ dprof j), piT (predSt j qs r w u)) = 2 * P := by
    rw [Finset.sum_congr rfl (fun u _ => piT_predSt hj qs r w u)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have hD : (2 : ℚ) ^ dprof j ≠ 0 := by positivity
    field_simp
    ring
  rw [QU_unfold]
  change ((∑ p : St, if stepT p true = ⟨j, qs, r, w⟩ then piT p else 0)
      - (∑ p : St, if stepT p false = ⟨j, qs, r, w⟩ then piT p else 0)) / 2 = _
  rw [sum_step_preimage_pos_b hj true piT, sum_step_preimage_pos_b hj false piT, hS]
  have hg : g 1 ⟨j, qs, r, w⟩ = bitSign (w.val.testBit 0) := by
    rw [g_of_le (q := ⟨j, qs, r, w⟩) (m := 1) (by norm_num) (by show 1 ≤ j.val; omega)]
  rw [hg, hP]
  have hbit : ((if predB w = true then (1 : ℚ) else 0) - (if predB w = false then 1 else 0))
      = bitSign (predB w) := by
    cases hb : predB w <;> simp [hb, bitSign]
  calc ((if predB w = true then 2 * P else 0) - (if predB w = false then 2 * P else 0)) / 2
      = P * ((if predB w = true then (1 : ℚ) else 0) - (if predB w = false then 1 else 0)) := by
        cases hb : predB w <;> simp [hb] <;> ring
    _ = P * bitSign (predB w) := by rw [hbit]
    _ = P * bitSign (w.val.testBit 0) := rfl

/-- 封块（`j = 0`）的 `QU`：16-纤维符号和 `sum_fiber_sign`，系数 `(1/2)(14/16)=7/8`。 -/
theorem QU_seal (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof 0))
    (w : Fin (2 ^ (0 : Fin 15).val)) :
    QU stepT0 stepT1 piT ⟨0, qs, r, w⟩ = piT ⟨0, qs, r, w⟩ * g 1 ⟨0, qs, r, w⟩ := by
  set P := piT ⟨0, qs, r, w⟩ with hP
  rw [QU_unfold]
  change ((∑ p : St, if stepT p true = ⟨0, qs, r, w⟩ then piT p else 0)
      - (∑ p : St, if stepT p false = ⟨0, qs, r, w⟩ then piT p else 0)) / 2 = _
  rw [sum_step_preimage_seal_b (qs := qs) (r := r) (w := w) true piT,
    sum_step_preimage_seal_b (qs := qs) (r := r) (w := w) false piT]
  have hpi : ∀ W : Word15, piT (sealSt qs r W) = P / 8 := fun W => piT_sealSt W w
  have hpt : ∀ W : Word15,
      ((if labelOf W = qs 0 ∧ W.val.testBit 0 = true then piT (sealSt qs r W) else 0)
        - (if labelOf W = qs 0 ∧ W.val.testBit 0 = false then piT (sealSt qs r W) else 0))
        = if labelOf W = qs 0 then (P / 8) * bitSign (W.val.testBit 0) else 0 := by
    intro W
    rw [hpi W]
    by_cases hW : labelOf W = qs 0 <;> cases hb : W.val.testBit 0 <;> simp [hW, hb, bitSign]
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun W _ => hpt W)]
  have hfiber : (∑ W : Word15, if labelOf W = qs 0 then bitSign (W.val.testBit 0) else 0)
      = 14 * signCoord (decode (qs 0)) (14 : Fin 15) := by
    rw [← sum_fiber_sign (qs 0) (14 : Fin 15)]
    refine Finset.sum_congr rfl (fun W _ => ?_)
    by_cases hW : labelOf W = qs 0
    · rw [if_pos hW, if_pos hW]
      simpa using (bitSign_testBit W (m := 0) (by norm_num))
    · rw [if_neg hW, if_neg hW]
  have hsum : (∑ W : Word15,
        if labelOf W = qs 0 then (P / 8) * bitSign (W.val.testBit 0) else 0)
      = (P / 8) * (14 * signCoord (decode (qs 0)) (14 : Fin 15)) := by
    have hpt2 : ∀ W : Word15,
        (if labelOf W = qs 0 then (P / 8) * bitSign (W.val.testBit 0) else 0)
          = (P / 8) * (if labelOf W = qs 0 then bitSign (W.val.testBit 0) else 0) := by
      intro W; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun W _ => hpt2 W), ← Finset.mul_sum, hfiber]
  rw [hsum, hP, g_one_zero qs r w]
  ring

theorem h1 : ∀ q : St, QU stepT0 stepT1 piT q = piT q * g 1 q := by
  intro q
  obtain ⟨j, qs, r, w⟩ := q
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst hj0
    exact QU_seal qs r w
  · exact QU_pos (Nat.pos_of_ne_zero hj) qs r w

/-! ## 十二、`hstep`：带符号流的一步递推 `QAdvance (π · g_m) = π · g_{m+1}` -/

theorem div15_sub15 {m : ℕ} (h15 : 15 ≤ m) : (m - 15) / 15 + 1 = m / 15 := by
  have hm : m = 15 * (m / 15) + m % 15 := (Nat.div_add_mod m 15).symm
  have hq : 1 ≤ m / 15 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 15)]
    omega
  have hr : m % 15 < 15 := Nat.mod_lt m (by norm_num)
  have hm' : m - 15 = 15 * (m / 15 - 1) + m % 15 := by omega
  rw [hm', Nat.mul_add_div (by norm_num : 0 < 15), Nat.div_eq_of_lt hr]
  omega

theorem mod15_sub15 {m : ℕ} (h15 : 15 ≤ m) : (m - 15) % 15 = m % 15 := by
  have hm : m = 15 * (m / 15) + m % 15 := (Nat.div_add_mod m 15).symm
  have hq : 1 ≤ m / 15 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 15)]
    omega
  have hr : m % 15 < 15 := Nat.mod_lt m (by norm_num)
  have hm' : m - 15 = 15 * (m / 15 - 1) + m % 15 := by omega
  rw [hm', Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

theorem predSt_phase_val (j : Fin 15) (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof j))
    (w : Fin (2 ^ j.val)) (u : Fin (2 ^ dprof j)) :
    (predSt j qs r w u).1.val = j.val - 1 := rfl

theorem sealSt_phase_val (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof 0)) (W : Word15) :
    (sealSt qs r W).1.val = 14 := rfl

/-- 正相位前缀情形：`predSt` 的 `g_m` 与目标的 `g_{m+1}` 都读前缀同一一位。 -/
theorem g_pred_of_le (j : Fin 15) (hj : 0 < j.val) (qs : Fin 10 → Fin 2048)
    (r : Fin (2 ^ prof j)) (w : Fin (2 ^ j.val)) (u : Fin (2 ^ dprof j))
    {m : ℕ} (hm : 1 ≤ m) (hmj : m ≤ j.val - 1) :
    g m (predSt j qs r w u) = bitSign (w.val.testBit m) := by
  rw [g_of_le (q := predSt j qs r w u) (m := m) hm (by
      show m ≤ (predPhase j).val; rw [predPhase_val]; omega)]
  show bitSign ((predW j w).val.testBit (m - 1)) = bitSign (w.val.testBit m)
  congr 1
  have h := Nat.testBit_succ w.val (m - 1)
  rw [show (m - 1).succ = m by omega] at h
  exact h.symm

/-- 封块前驱在 `15 ≤ m ≤ 164` 时读队列完整块 `(m-14)`（队列为 `sealQueue`）。 -/
theorem g_sealSt_mid {qs : Fin 10 → Fin 2048} {r : Fin (2 ^ prof 0)} (W : Word15)
    {m : ℕ} (hm15 : 15 ≤ m) (hm164 : m ≤ 164) :
    g m (sealSt qs r W) = gBlock (sealQueue qs r) (m - 14) := by
  have hlt : (sealSt qs r W).1.val < m := by rw [sealSt_phase_val]; omega
  have hle : m - (sealSt qs r W).1.val ≤ 150 := by rw [sealSt_phase_val]; omega
  rw [g_of_block (q := sealSt qs r W) (m := m) hlt hle]
  have hsp : m - (sealSt qs r W).1.val = m - 14 := by rw [sealSt_phase_val]
  rw [hsp]

/-- 中位完整块下标的平移：`gBlock (sealQueue (m-14)) = gBlock qs (m+1)`（`15 ≤ m ≤ 149`）。 -/
theorem gBlock_sealQueue_mid {qs : Fin 10 → Fin 2048} {r : Fin (2 ^ prof 0)} {m : ℕ}
    (h15 : 15 ≤ m) (h149 : m ≤ 149) :
    gBlock (sealQueue qs r) (m - 14) = gBlock qs (m + 1) := by
  have hs1 : 1 ≤ m - 14 := by omega
  have hs : m - 14 ≤ 150 := by omega
  rw [gBlock_of_le hs1 hs, gBlock_of_le (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ 150)]
  change (7 / 8) * signCoord (decode (sealQueue qs r ⟨(m - 14 - 1) / 15, by omega⟩))
      ⟨14 - (m - 14 - 1) % 15, by omega⟩ =
    (7 / 8) * signCoord (decode (qs ⟨(m + 1 - 1) / 15, by omega⟩))
      ⟨14 - (m + 1 - 1) % 15, by omega⟩
  have hslot : (m - 14 - 1) / 15 + 1 = (m + 1 - 1) / 15 := by
    rw [show m - 14 - 1 = m - 15 by omega, show m + 1 - 1 = m by omega]
    exact div15_sub15 (by omega)
  have hmod : (m - 14 - 1) % 15 = (m + 1 - 1) % 15 := by
    rw [show m - 14 - 1 = m - 15 by omega, show m + 1 - 1 = m by omega]
    exact mod15_sub15 (by omega)
  have hlt9 : (m - 14 - 1) / 15 < 9 := by
    rw [show m - 14 - 1 = m - 15 by omega]
    rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 15)]
    omega
  have hq : sealQueue qs r ⟨(m - 14 - 1) / 15, by omega⟩ = qs ⟨(m + 1 - 1) / 15, by omega⟩ := by
    rw [sealQueue_lt9 qs r _ hlt9]
    congr 1
    apply Fin.ext
    exact hslot
  have hc : (⟨14 - (m - 14 - 1) % 15, by omega⟩ : Fin 15) =
      ⟨14 - (m + 1 - 1) % 15, by omega⟩ := by
    apply Fin.ext
    show 14 - (m - 14 - 1) % 15 = 14 - (m + 1 - 1) % 15
    rw [hmod]
  rw [hq, hc]

/-- `m = 150`：前驱读完整标签 `dataBits r` 的坐标 15。 -/
theorem gBlock_sealQueue_150 {qs : Fin 10 → Fin 2048} {r : Fin (2 ^ prof 0)} :
    gBlock (sealQueue qs r) 136 = (7 / 8) * signCoord (decode (dataBits r)) (14 : Fin 15) := by
  rw [gBlock_of_le (s := 136) (by norm_num) (by norm_num)]
  change (7 / 8) * signCoord (decode (sealQueue qs r ⟨(136 - 1) / 15, by omega⟩))
      ⟨14 - (136 - 1) % 15, by omega⟩ = (7 / 8) * signCoord (decode (dataBits r)) (14 : Fin 15)
  have hidx : (⟨(136 - 1) / 15, by omega⟩ : Fin 10) = (⟨9, by norm_num⟩ : Fin 10) := by
    apply Fin.ext; norm_num
  have hco : (⟨14 - (136 - 1) % 15, by omega⟩ : Fin 15) = (14 : Fin 15) := by
    apply Fin.ext; norm_num
  rw [hidx, hco, sealQueue_nine]
  rfl

/-- `151 ≤ m ≤ 164`：前驱读完整标签 `dataBits r` 的坐标 `164 - m`。 -/
theorem gBlock_sealQueue_high {qs : Fin 10 → Fin 2048} {r : Fin (2 ^ prof 0)} {m : ℕ}
    (h151 : 151 ≤ m) (h164 : m ≤ 164) :
    gBlock (sealQueue qs r) (m - 14) =
      (7 / 8) * signCoord (decode (dataBits r)) ⟨164 - m, by omega⟩ := by
  rw [gBlock_of_le (s := m - 14) (by omega) (by omega)]
  change (7 / 8) * signCoord (decode (sealQueue qs r ⟨(m - 14 - 1) / 15, by omega⟩))
      ⟨14 - (m - 14 - 1) % 15, by omega⟩ =
    (7 / 8) * signCoord (decode (dataBits r)) ⟨164 - m, by omega⟩
  have hdiv : (m - 14 - 1) / 15 = 9 := by
    rw [show m - 14 - 1 = m - 15 by omega]
    exact Nat.div_eq_of_lt_le (n := 15) (k := 9) (m := m - 15) (by omega) (by omega)
  have hmod : (m - 14 - 1) % 15 = m - 150 := by
    rw [show m - 14 - 1 = m - 15 by omega]
    rw [show m - 15 = (m - 150) + 15 * 9 by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  have hidx : (⟨(m - 14 - 1) / 15, by omega⟩ : Fin 10) = (⟨9, by norm_num⟩ : Fin 10) := by
    apply Fin.ext; exact hdiv
  have hco : (⟨14 - (m - 14 - 1) % 15, by omega⟩ : Fin 15) = ⟨164 - m, by omega⟩ := by
    apply Fin.ext
    show 14 - (m - 14 - 1) % 15 = 164 - m
    rw [hmod]
    omega
  rw [hidx, sealQueue_nine, hco]
  rfl

theorem sum_g_pred (j : Fin 15) (hj : 0 < j.val) (qs : Fin 10 → Fin 2048)
    (r : Fin (2 ^ prof j)) (w : Fin (2 ^ j.val)) {m : ℕ} (hm : 1 ≤ m) :
    (∑ u : Fin (2 ^ dprof j), g m (predSt j qs r w u))
      = 2 ^ dprof j * g (m + 1) ⟨j, qs, r, w⟩ := by
  by_cases h1 : m ≤ j.val - 1
  · -- 前缀
    have htarget : g (m + 1) ⟨j, qs, r, w⟩ = bitSign (w.val.testBit m) := by
      have hm0 : 1 ≤ m + 1 := by omega
      have hmj : m + 1 ≤ j.val := by omega
      rw [g_of_le (q := ⟨j, qs, r, w⟩) (m := m + 1) hm0 hmj]
      have hs : m + 1 - 1 = m := by omega
      rw [hs]
    rw [Finset.sum_congr rfl (fun u _ => g_pred_of_le j hj qs r w u hm h1), htarget]
    exact sum_const_fin (dprof j) (bitSign (w.val.testBit m))
  · by_cases hmeq : m = j.val
    · -- `m = j`：两边都读完整块 0 的坐标 15
      have htarget : g (m + 1) ⟨j, qs, r, w⟩ = gBlock qs 1 := by
        have hlt : j.val < m + 1 := by omega
        have hle : m + 1 - j.val ≤ 150 := by omega
        rw [g_of_block (q := ⟨j, qs, r, w⟩) (m := m + 1) hlt hle]
        have hs : m + 1 - j.val = 1 := by omega
        rw [hs]
      have hpred : ∀ u : Fin (2 ^ dprof j), g m (predSt j qs r w u) = gBlock qs 1 := by
        intro u
        have hlt : (predSt j qs r w u).1.val < m := by
          rw [predSt_phase_val]; omega
        have hle : m - (predSt j qs r w u).1.val ≤ 150 := by
          rw [predSt_phase_val]; omega
        rw [g_of_block (q := predSt j qs r w u) (m := m) hlt hle]
        have hs : m - (predSt j qs r w u).1.val = 1 := by
          rw [predSt_phase_val]; omega
        rw [hs]
      rw [Finset.sum_congr rfl (fun u _ => hpred u), htarget]
      exact sum_const_fin (dprof j) (gBlock qs 1)
    · -- `m > j`：`s = m+1-j`
      have hmj : j.val < m := by omega
      have hsp : m - (predPhase j).val = m + 1 - j.val := by rw [predPhase_val]; omega
      by_cases hs150 : m + 1 - j.val ≤ 150
      · -- 完整块
        have htarget : g (m + 1) ⟨j, qs, r, w⟩ = gBlock qs (m + 1 - j.val) := by
          have hlt : j.val < m + 1 := by omega
          rw [g_of_block (q := ⟨j, qs, r, w⟩) (m := m + 1) hlt hs150]
        have hpred : ∀ u : Fin (2 ^ dprof j),
            g m (predSt j qs r w u) = gBlock qs (m + 1 - j.val) := by
          intro u
          have hlt : (predSt j qs r w u).1.val < m := by rw [predSt_phase_val]; omega
          have hle : m - (predSt j qs r w u).1.val ≤ 150 := by rw [predSt_phase_val]; omega
          rw [g_of_block (q := predSt j qs r w u) (m := m) hlt hle]
          have hs : m - (predSt j qs r w u).1.val = m + 1 - j.val := by
            rw [predSt_phase_val]; omega
          rw [hs]
        rw [Finset.sum_congr rfl (fun u _ => hpred u), htarget]
        exact sum_const_fin (dprof j) (gBlock qs (m + 1 - j.val))
      · by_cases hs165 : m + 1 - j.val ≤ 165
        · -- 残片：用扩展平均 `partSign_extend`
          set s := m + 1 - j.val with hsdef
          have hs151 : 151 ≤ s := by omega
          have hs165' : s ≤ 165 := hs165
          let c : Fin 15 := ⟨14 - (s - 151), by omega⟩
          have htarget : g (m + 1) ⟨j, qs, r, w⟩ = (7 / 8) * partSign j r c := by
            have hlt : j.val < m + 1 := by omega
            have h151 : 151 ≤ m + 1 - j.val := by omega
            rw [g_of_part (q := ⟨j, qs, r, w⟩) (m := m + 1) hlt h151 hs165]
            rw [gPart_of_lt (s := m + 1 - j.val) h151 (by omega)]
          have hpred : ∀ u : Fin (2 ^ dprof j),
              g m (predSt j qs r w u) = (7 / 8) * partSign (predPhase j) (predR j r u) c := by
            intro u
            have hlt : (predSt j qs r w u).1.val < m := by rw [predSt_phase_val]; omega
            have h151 : 151 ≤ m - (predSt j qs r w u).1.val := by rw [predSt_phase_val]; omega
            have h165 : m - (predSt j qs r w u).1.val ≤ 165 := by rw [predSt_phase_val]; omega
            rw [g_of_part (q := predSt j qs r w u) (m := m) hlt h151 h165]
            have hs : m - (predSt j qs r w u).1.val = s := by rw [predSt_phase_val]; omega
            rw [hs, gPart_of_lt (s := s) hs151 (by omega)]
          calc (∑ u : Fin (2 ^ dprof j), g m (predSt j qs r w u))
              = ∑ u : Fin (2 ^ dprof j), (7 / 8) * partSign (predPhase j) (predR j r u) c :=
                Finset.sum_congr rfl (fun u _ => hpred u)
            _ = (7 / 8) * ∑ u : Fin (2 ^ dprof j), partSign (predPhase j) (predR j r u) c := by
                rw [Finset.mul_sum]
            _ = (7 / 8) * (2 ^ dprof j * partSign j r c) := by
                rw [partSign_extend j r c]
            _ = 2 ^ dprof j * g (m + 1) ⟨j, qs, r, w⟩ := by
                rw [htarget]; ring
        · -- 超出 179：两边 0
          have hfar : 166 ≤ m + 1 - j.val := by omega
          have htarget : g (m + 1) ⟨j, qs, r, w⟩ = 0 := by
            have hlt : j.val < m + 1 := by omega
            rw [g_of_far (q := ⟨j, qs, r, w⟩) (m := m + 1) hlt hfar]
          have hpred : ∀ u : Fin (2 ^ dprof j), g m (predSt j qs r w u) = 0 := by
            intro u
            have hlt : (predSt j qs r w u).1.val < m := by rw [predSt_phase_val]; omega
            have hfar' : 166 ≤ m - (predSt j qs r w u).1.val := by rw [predSt_phase_val]; omega
            rw [g_of_far (q := predSt j qs r w u) (m := m) hlt hfar']
          rw [Finset.sum_eq_zero (fun u _ => hpred u), htarget, mul_zero]

/-- 正相位的一步递推。 -/
theorem QAdvance_pos {j : Fin 15} (hj : 0 < j.val) (qs : Fin 10 → Fin 2048)
    (r : Fin (2 ^ prof j)) (w : Fin (2 ^ j.val)) {m : ℕ} (hm : 1 ≤ m) :
    QAdvance stepT0 stepT1 (fun p => piT p * g m p) ⟨j, qs, r, w⟩
      = piT ⟨j, qs, r, w⟩ * g (m + 1) ⟨j, qs, r, w⟩ := by
  set P := piT ⟨j, qs, r, w⟩ with hP
  have hS : (∑ u : Fin (2 ^ dprof j), piT (predSt j qs r w u) * g m (predSt j qs r w u))
      = 2 * P * g (m + 1) ⟨j, qs, r, w⟩ := by
    have hterm : ∀ u : Fin (2 ^ dprof j),
        piT (predSt j qs r w u) * g m (predSt j qs r w u)
          = (2 * P / 2 ^ dprof j) * g m (predSt j qs r w u) := by
      intro u; rw [piT_predSt hj qs r w u, hP]
    rw [Finset.sum_congr rfl (fun u _ => hterm u), ← Finset.mul_sum, sum_g_pred j hj qs r w hm]
    have hD : (2 : ℚ) ^ dprof j ≠ 0 := by positivity
    field_simp
    try ring
  rw [QAdvance_unfold]
  change ((∑ p : St, if stepT p false = ⟨j, qs, r, w⟩ then piT p * g m p else 0)
      + (∑ p : St, if stepT p true = ⟨j, qs, r, w⟩ then piT p * g m p else 0)) / 2 = _
  rw [sum_step_preimage_pos_b hj false (fun p => piT p * g m p),
    sum_step_preimage_pos_b hj true (fun p => piT p * g m p), hS]
  have hcomb : ((if predB w = false then 2 * P * g (m + 1) ⟨j, qs, r, w⟩ else 0)
      + (if predB w = true then 2 * P * g (m + 1) ⟨j, qs, r, w⟩ else 0)) / 2
      = P * g (m + 1) ⟨j, qs, r, w⟩ := by
    cases hb : predB w <;> simp [hb] <;> ring
  rw [hcomb, hP]

/-! ### 封块目标（`j = 0`）的递推 -/

/-- 封块前驱的低位情形（`1 ≤ m ≤ 14`）：`g_m(sealSt) = signCoord W ⟨14-m⟩`。 -/
theorem g_sealSt_low {qs : Fin 10 → Fin 2048} {r : Fin (2 ^ prof 0)} (W : Word15)
    {m : ℕ} (hm1 : 1 ≤ m) (hm14 : m ≤ 14) :
    g m (sealSt qs r W) = signCoord W ⟨14 - m, by omega⟩ := by
  have hmj : m ≤ (sealSt qs r W).1.val := by rw [sealSt_phase_val]; omega
  rw [g_of_le (q := sealSt qs r W) (m := m) hm1 hmj]
  show bitSign ((sealSt qs r W).2.2.2.val.testBit (m - 1)) = signCoord W ⟨14 - m, by omega⟩
  rw [sealSt_w_val]
  rw [← bitSign_testBit W (m := m) (by omega)]
  congr 1
  have h := Nat.testBit_succ W.val (m - 1)
  rw [show (m - 1).succ = m by omega] at h
  exact h.symm

/-- 封块前驱在 `m ≥ 165` 时读头为零（残片为空 `prof 14 = 0`，之后超出范围）。 -/
theorem g_sealSt_ge165 {qs : Fin 10 → Fin 2048} {r : Fin (2 ^ prof 0)} (W : Word15)
    {m : ℕ} (hm165 : 165 ≤ m) : g m (sealSt qs r W) = 0 := by
  have hmj : (sealSt qs r W).1.val < m := by rw [sealSt_phase_val]; omega
  by_cases h179 : m ≤ 179
  · have h151 : 151 ≤ m - (sealSt qs r W).1.val := by rw [sealSt_phase_val]; omega
    have h165 : m - (sealSt qs r W).1.val ≤ 165 := by rw [sealSt_phase_val]; omega
    rw [g_of_part (q := sealSt qs r W) (m := m) hmj h151 h165]
    have hsp : m - (sealSt qs r W).1.val = m - 14 := by rw [sealSt_phase_val]
    rw [hsp, gPart_of_lt (s := m - 14) (by omega) (by omega)]
    have hz := partSign_fourteen_eq_zero (sealSt qs r W).2.2.1
      (⟨14 - (m - 14 - 151), by omega⟩ : Fin 15)
    rw [hz, mul_zero]
  · have hfar : 166 ≤ m - (sealSt qs r W).1.val := by rw [sealSt_phase_val]; omega
    rw [g_of_far (q := sealSt qs r W) (m := m) hmj hfar]

/-- 相位 0 目标在 `m ≥ 166` 时读头为零。 -/
theorem g_zero_phase_far {qs : Fin 10 → Fin 2048} {r : Fin (2 ^ prof 0)}
    (w : Fin (2 ^ (0 : Fin 15).val)) {m : ℕ} (hm166 : 166 ≤ m) :
    g m ⟨0, qs, r, w⟩ = 0 := by
  have hlt : (0 : Fin 15).val < m := by omega
  have hle : 166 ≤ m - (0 : Fin 15).val := by omega
  rw [g_of_far (q := ⟨0, qs, r, w⟩) (m := m) hlt hle]

/-- 封块目标纤维上的 `g_m` 和：`∑_{W∈fiber} g_m(sealSt W) = 16 · g_{m+1}(target)`。 -/
theorem sum_g_seal (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof 0))
    (w : Fin (2 ^ (0 : Fin 15).val)) {m : ℕ} (hm : 1 ≤ m) :
    (∑ W : Word15, if labelOf W = qs 0 then g m (sealSt qs r W) else 0)
      = 16 * g (m + 1) ⟨0, qs, r, w⟩ := by
  by_cases h14 : m ≤ 14
  · -- 低位：16-纤维平均用 `sum_fiber_sign`
    have htarget : g (m + 1) ⟨0, qs, r, w⟩ =
        (7 / 8) * signCoord (decode (qs 0)) ⟨14 - m, by omega⟩ := by
      have hlt : (0 : Fin 15).val < m + 1 := by omega
      have hle : m + 1 - (0 : Fin 15).val ≤ 150 := by omega
      rw [g_of_block (q := ⟨0, qs, r, w⟩) (m := m + 1) hlt hle]
      have hs : m + 1 - (⟨0, qs, r, w⟩ : St).1.val = m + 1 := by
        show m + 1 - (0 : Fin 15).val = m + 1; omega
      rw [hs, gBlock_of_le (by omega) (by omega)]
      change (7 / 8) * signCoord (decode (qs ⟨(m + 1 - 1) / 15, by omega⟩))
          ⟨14 - (m + 1 - 1) % 15, by omega⟩ =
        (7 / 8) * signCoord (decode (qs 0)) ⟨14 - m, by omega⟩
      have hq : (⟨(m + 1 - 1) / 15, by omega⟩ : Fin 10) = 0 := by
        apply Fin.ext
        show (m + 1 - 1) / 15 = 0
        rw [show m + 1 - 1 = m by omega]
        exact Nat.div_eq_of_lt (by omega)
      have hc : (⟨14 - (m + 1 - 1) % 15, by omega⟩ : Fin 15) = ⟨14 - m, by omega⟩ := by
        apply Fin.ext
        show 14 - (m + 1 - 1) % 15 = 14 - m
        rw [show m + 1 - 1 = m by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hq, hc]
    have hpred : ∀ W : Word15, g m (sealSt qs r W) = signCoord W ⟨14 - m, by omega⟩ :=
      fun W => g_sealSt_low W hm h14
    calc (∑ W : Word15, if labelOf W = qs 0 then g m (sealSt qs r W) else 0)
        = ∑ W : Word15, if labelOf W = qs 0 then signCoord W ⟨14 - m, by omega⟩ else 0 :=
          Finset.sum_congr rfl (fun W _ => by rw [hpred W])
      _ = 14 * signCoord (decode (qs 0)) ⟨14 - m, by omega⟩ :=
          sum_fiber_sign (qs 0) ⟨14 - m, by omega⟩
      _ = 16 * g (m + 1) ⟨0, qs, r, w⟩ := by rw [htarget]; ring
  · by_cases h149 : m ≤ 149
    · -- 中位：`15 ≤ m ≤ 149`，队列下标整体后移一格
      have htarget : g (m + 1) ⟨0, qs, r, w⟩ = gBlock qs (m + 1) := by
        have hlt : (0 : Fin 15).val < m + 1 := by omega
        have hle : m + 1 - (0 : Fin 15).val ≤ 150 := by omega
        rw [g_of_block (q := ⟨0, qs, r, w⟩) (m := m + 1) hlt hle]
        rfl
      have hpred : ∀ W : Word15, g m (sealSt qs r W) = gBlock qs (m + 1) := by
        intro W
        rw [g_sealSt_mid W (by omega) (by omega), gBlock_sealQueue_mid (by omega) (by omega)]
      calc (∑ W : Word15, if labelOf W = qs 0 then g m (sealSt qs r W) else 0)
          = ∑ W : Word15, if labelOf W = qs 0 then gBlock qs (m + 1) else 0 :=
            Finset.sum_congr rfl (fun W _ => by rw [hpred W])
        _ = 16 * g (m + 1) ⟨0, qs, r, w⟩ := by
            rw [htarget]
            have hpt : ∀ W : Word15,
                (if labelOf W = qs 0 then gBlock qs (m + 1) else 0)
                  = gBlock qs (m + 1) * (if labelOf W = qs 0 then (1 : ℚ) else 0) := by
              intro W; split_ifs <;> ring
            rw [Finset.sum_congr rfl (fun W _ => hpt W), ← Finset.mul_sum, sum_fiber_one]
            ring
    · by_cases h150 : m = 150
      · -- `m = 150`：前驱读完整标签 `dataBits r`，目标读残片坐标 15
        have htarget : g (m + 1) ⟨0, qs, r, w⟩ =
            (7 / 8) * signCoord (decode (dataBits r)) (14 : Fin 15) := by
          have hlt : (0 : Fin 15).val < m + 1 := by omega
          have h151 : 151 ≤ m + 1 - (0 : Fin 15).val := by omega
          have h165 : m + 1 - (0 : Fin 15).val ≤ 165 := by omega
          rw [g_of_part (q := ⟨0, qs, r, w⟩) (m := m + 1) hlt h151 h165]
          have hs : m + 1 - (⟨0, qs, r, w⟩ : St).1.val = 151 := by
            show m + 1 - (0 : Fin 15).val = 151; omega
          rw [hs, gPart_of_lt (s := 151) (by norm_num) (by norm_num), partSign_zero_eq]
          change (7 / 8) * signCoord (decode (dataBits (fullOfR r))) (14 : Fin 15) =
            (7 / 8) * signCoord (decode (dataBits r)) (14 : Fin 15)
          rfl
        have hpred : ∀ W : Word15, g m (sealSt qs r W) =
            (7 / 8) * signCoord (decode (dataBits r)) (14 : Fin 15) := by
          intro W
          rw [show m = 150 from h150]
          rw [g_sealSt_mid W (by omega) (by omega), gBlock_sealQueue_150]
        calc (∑ W : Word15, if labelOf W = qs 0 then g m (sealSt qs r W) else 0)
            = ∑ W : Word15,
                if labelOf W = qs 0 then (7 / 8) * signCoord (decode (dataBits r)) (14 : Fin 15) else 0 :=
              Finset.sum_congr rfl (fun W _ => by rw [hpred W])
          _ = 16 * g (m + 1) ⟨0, qs, r, w⟩ := by
              rw [htarget]
              have hpt : ∀ W : Word15,
                  (if labelOf W = qs 0 then (7 / 8) * signCoord (decode (dataBits r)) (14 : Fin 15) else 0)
                    = ((7 / 8) * signCoord (decode (dataBits r)) (14 : Fin 15))
                        * (if labelOf W = qs 0 then (1 : ℚ) else 0) := by
                intro W; split_ifs <;> ring
              rw [Finset.sum_congr rfl (fun W _ => hpt W), ← Finset.mul_sum, sum_fiber_one]
              ring
      · by_cases h164 : m ≤ 164
        · -- `151 ≤ m ≤ 164`：前驱读完整标签 `dataBits r` 的坐标 `164 - m`
          have htarget : g (m + 1) ⟨0, qs, r, w⟩ =
              (7 / 8) * signCoord (decode (dataBits r)) ⟨164 - m, by omega⟩ := by
            have hlt : (0 : Fin 15).val < m + 1 := by omega
            have h151 : 151 ≤ m + 1 - (0 : Fin 15).val := by omega
            have h165 : m + 1 - (0 : Fin 15).val ≤ 165 := by omega
            rw [g_of_part (q := ⟨0, qs, r, w⟩) (m := m + 1) hlt h151 h165]
            have hs : m + 1 - (⟨0, qs, r, w⟩ : St).1.val = m + 1 := by
              show m + 1 - (0 : Fin 15).val = m + 1; omega
            rw [hs, gPart_of_lt (s := m + 1) (by omega) (by omega), partSign_zero_eq]
            change (7 / 8) * signCoord (decode (dataBits (fullOfR r)))
                ⟨14 - (m + 1 - 151), by omega⟩ =
              (7 / 8) * signCoord (decode (dataBits r)) ⟨164 - m, by omega⟩
            have hc : (⟨14 - (m + 1 - 151), by omega⟩ : Fin 15) = ⟨164 - m, by omega⟩ := by
              apply Fin.ext
              show 14 - (m + 1 - 151) = 164 - m
              omega
            rw [hc]
            rfl
          have hpred : ∀ W : Word15, g m (sealSt qs r W) =
              (7 / 8) * signCoord (decode (dataBits r)) ⟨164 - m, by omega⟩ := by
            intro W
            rw [g_sealSt_mid W (by omega) (by omega), gBlock_sealQueue_high (by omega) (by omega)]
          calc (∑ W : Word15, if labelOf W = qs 0 then g m (sealSt qs r W) else 0)
              = ∑ W : Word15,
                  if labelOf W = qs 0 then
                    (7 / 8) * signCoord (decode (dataBits r)) ⟨164 - m, by omega⟩ else 0 :=
                Finset.sum_congr rfl (fun W _ => by rw [hpred W])
            _ = 16 * g (m + 1) ⟨0, qs, r, w⟩ := by
                rw [htarget]
                have hpt : ∀ W : Word15,
                    (if labelOf W = qs 0 then
                        (7 / 8) * signCoord (decode (dataBits r)) ⟨164 - m, by omega⟩ else 0)
                      = ((7 / 8) * signCoord (decode (dataBits r)) ⟨164 - m, by omega⟩)
                          * (if labelOf W = qs 0 then (1 : ℚ) else 0) := by
                  intro W; split_ifs <;> ring
                rw [Finset.sum_congr rfl (fun W _ => hpt W), ← Finset.mul_sum, sum_fiber_one]
                ring
        · -- `m ≥ 165`：两侧 0
          have hm165 : 165 ≤ m := by omega
          have htarget : g (m + 1) ⟨0, qs, r, w⟩ = 0 := g_zero_phase_far w (by omega)
          have hzero : (∑ W : Word15, if labelOf W = qs 0 then g m (sealSt qs r W) else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro W _
            by_cases hW : labelOf W = qs 0
            · rw [if_pos hW, g_sealSt_ge165 W hm165]
            · rw [if_neg hW]
          rw [hzero, htarget, mul_zero]

/-- 封块目标的一步递推。 -/
theorem QAdvance_seal (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof 0))
    (w : Fin (2 ^ (0 : Fin 15).val)) {m : ℕ} (hm : 1 ≤ m) :
    QAdvance stepT0 stepT1 (fun p => piT p * g m p) ⟨0, qs, r, w⟩
      = piT ⟨0, qs, r, w⟩ * g (m + 1) ⟨0, qs, r, w⟩ := by
  set P := piT ⟨0, qs, r, w⟩ with hP
  rw [QAdvance_unfold]
  change ((∑ p : St, if stepT p false = ⟨0, qs, r, w⟩ then piT p * g m p else 0)
      + (∑ p : St, if stepT p true = ⟨0, qs, r, w⟩ then piT p * g m p else 0)) / 2 = _
  rw [sum_step_preimage_seal_b (qs := qs) (r := r) (w := w) false,
    sum_step_preimage_seal_b (qs := qs) (r := r) (w := w) true]
  have hcomb : ∀ W : Word15,
      ((if labelOf W = qs 0 ∧ W.val.testBit 0 = false then piT (sealSt qs r W) * g m (sealSt qs r W) else 0)
        + (if labelOf W = qs 0 ∧ W.val.testBit 0 = true then piT (sealSt qs r W) * g m (sealSt qs r W) else 0))
        = if labelOf W = qs 0 then piT (sealSt qs r W) * g m (sealSt qs r W) else 0 := by
    intro W
    by_cases hW : labelOf W = qs 0 <;> cases hb : W.val.testBit 0 <;> simp [hW, hb]
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun W _ => hcomb W)]
  have hpi : ∀ W : Word15, piT (sealSt qs r W) = P / 8 := fun W => piT_sealSt W w
  have hsum : (∑ W : Word15, if labelOf W = qs 0 then piT (sealSt qs r W) * g m (sealSt qs r W) else 0)
      = (P / 8) * (∑ W : Word15, if labelOf W = qs 0 then g m (sealSt qs r W) else 0) := by
    have hpt : ∀ W : Word15,
        (if labelOf W = qs 0 then piT (sealSt qs r W) * g m (sealSt qs r W) else 0)
          = (P / 8) * (if labelOf W = qs 0 then g m (sealSt qs r W) else 0) := by
      intro W; rw [hpi W]; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun W _ => hpt W), ← Finset.mul_sum]
  rw [hsum, sum_g_seal qs r w hm, hP]
  ring

theorem hstep : ∀ m : ℕ, 1 ≤ m → ∀ q : St,
    QAdvance stepT0 stepT1 (fun p => piT p * g m p) q = piT q * g (m + 1) q := by
  intro m hm q
  obtain ⟨j, qs, r, w⟩ := q
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst hj0
    exact QAdvance_seal qs r w hm
  · exact QAdvance_pos (Nat.pos_of_ne_zero hj) qs r w hm

/-! ## 十三、旧接口 `lamM` 的精确和、尾部为零与甲的最后非零滞后 -/

/-- `lamM` 与读头平方和的等价（`m ≥ 1`）：`lamM π m = ∑_q π(q)·g_m(q)^2`。 -/
theorem tier_lamM_eq_g (m : ℕ) (hm : 1 ≤ m) :
    (toMachine eSt stepT0 stepT1).lamM (pushPi eSt piT) m = ∑ q : St, piT q * (g m q) ^ 2 :=
  lamM_eq_of_readheadQ eSt stepT0 stepT1 piT g (fun q => ne_of_gt (piT_pos q)) h1 hstep m hm

/-- **精确 M₁（前 179 项 `lamM` 和）**：`∑_{i<179} lamM (i+1) = 3787/30 = 126 + 7/30`。 -/
theorem tier_lamM_sum_eq :
    (∑ i ∈ Finset.range 179, (toMachine eSt stepT0 stepT1).lamM (pushPi eSt piT) (i + 1))
      = 20083 / 160 := by
  calc (∑ i ∈ Finset.range 179, (toMachine eSt stepT0 stepT1).lamM (pushPi eSt piT) (i + 1))
      = ∑ i ∈ Finset.range 179, ∑ q : St, piT q * (g (i + 1) q) ^ 2 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact tier_lamM_eq_g (i + 1) (by omega)
    _ = 20083 / 160 := sum_sq_total

/-- `m ≥ 180` 时读头恒零（`166 ≤ m - j`，`j ≤ 14`）。 -/
theorem g_eq_zero_of_ge180 {q : St} {m : ℕ} (hm : 180 ≤ m) : g m q = 0 := by
  have hlt : q.1.val < m := by have := q.1.isLt; omega
  have hfar : 166 ≤ m - q.1.val := by have := q.1.isLt; omega
  exact g_of_far hlt hfar

/-- **尾部为零（`m > 179`）**：`lamM m = 0`。 -/
theorem tier_lamM_zero_after (m : ℕ) (hm : 179 < m) :
    (toMachine eSt stepT0 stepT1).lamM (pushPi eSt piT) m = 0 := by
  rw [tier_lamM_eq_g m (by omega)]
  apply Finset.sum_eq_zero
  intro q _
  rw [g_eq_zero_of_ge180 (by omega : 180 ≤ m)]
  norm_num

/-! ### 乙表的实际最后非零滞后：`166`（`167` 起恒零） -/

/-- 若 `j + k ≥ 16`，则坐标 `14 - k` 在 `prof j` 层不可定位（`225` 个组合的有限检查）。 -/
theorem readableAt_far : ∀ (j : Fin 15) (k : Fin 15), 16 ≤ j.val + k.val →
    readableAt (prof j) ⟨14 - k.val, by have := k.isLt; omega⟩ = false := by
  decide

/-- `m ≥ 167` 时乙表读头恒零（残片区间 `s ≤ 165` 要求 `j + (s-151) ≤ 15`）。 -/
theorem g_zero_of_ge167 (m : ℕ) (hm : 167 ≤ m) (q : St) : g m q = 0 := by
  obtain ⟨j, qs, r, w⟩ := q
  have hjlt : j.val < m := by have := j.isLt; omega
  by_cases hs150 : m - j.val ≤ 150
  · have := j.isLt; omega
  · by_cases hs165 : m - j.val ≤ 165
    · have h151 : 151 ≤ m - j.val := by omega
      rw [g_of_part (q := ⟨j, qs, r, w⟩) (m := m) hjlt h151 hs165]
      have hsp : m - (⟨j, qs, r, w⟩ : St).1.val = m - j.val := rfl
      rw [hsp, gPart_of_lt (s := m - j.val) h151 (by omega)]
      have hk15 : m - j.val - 151 < 15 := by omega
      have hjk : 16 ≤ j.val + (m - j.val - 151) := by omega
      have hread : readableAt (prof j) (⟨14 - (m - j.val - 151), by omega⟩ : Fin 15) = false := by
        have h := readableAt_far j ⟨m - j.val - 151, hk15⟩ hjk
        simpa using h
      unfold partSign
      rw [partSignN_of_not_readable hread, mul_zero]
    · have hfar : 166 ≤ m - (⟨j, qs, r, w⟩ : St).1.val := by show 166 ≤ m - j.val; omega
      exact g_of_far hjlt hfar

/-- 相位 1 的残片坐标 0 在 `prof 1 = 11` 层可定位，故 `g 166 ≠ 0`（`166` 确为最后非零滞后）。 -/
theorem g_166_ne_zero : ∃ q : St, g 166 q ≠ 0 := by
  let q : St := ⟨1, fun _ => 0, ⟨0, by positivity⟩, ⟨0, by positivity⟩⟩
  refine ⟨q, ?_⟩
  have hq1 : q.1.val = 1 := rfl
  have hlt : q.1.val < 166 := by rw [hq1]; norm_num
  have h151 : 151 ≤ 166 - q.1.val := by rw [hq1]; norm_num
  have h165 : 166 - q.1.val ≤ 165 := by rw [hq1]
  rw [g_of_part (q := q) (m := 166) hlt h151 h165]
  have hsp : 166 - q.1.val = 165 := by rw [hq1]
  rw [hsp, gPart_of_lt (s := 165) (by norm_num) (by norm_num)]
  have hc : (⟨14 - (165 - 151), by omega⟩ : Fin 15) = (0 : Fin 15) := by
    apply Fin.ext; norm_num
  rw [hc]
  have hread : readableAt (prof 1) (0 : Fin 15) = true := by
    rw [show prof 1 = 11 from rfl]
    exact readableAt_eleven 0
  unfold partSign
  rw [partSignN_of_readable hread]
  unfold signAt signCoord
  split_ifs <;> norm_num

/-- 乙表 `m ≥ 167` 时 `lamM` 恒零（把 `tier_lamM_zero_after` 的 `179` 收紧到 `167`）。 -/
theorem tier_lamM_zero_after_167 (m : ℕ) (hm : 166 < m) :
    (toMachine eSt stepT0 stepT1).lamM (pushPi eSt piT) m = 0 := by
  rw [tier_lamM_eq_g m (by omega)]
  apply Finset.sum_eq_zero
  intro q _
  rw [g_zero_of_ge167 m (by omega) q]
  norm_num

/-- `lamM 166 > 0`：乙表的最后一个非零矩恰在 `m = 166`。 -/
theorem tier_lamM_166_pos :
    0 < (toMachine eSt stepT0 stepT1).lamM (pushPi eSt piT) 166 := by
  rw [tier_lamM_eq_g 166 (by norm_num)]
  obtain ⟨q, hq⟩ := g_166_ne_zero
  have hnonneg : ∀ q : St, 0 ≤ piT q * (g 166 q) ^ 2 := fun q =>
    mul_nonneg (le_of_lt (piT_pos q)) (sq_nonneg _)
  have hpos : 0 < piT q * (g 166 q) ^ 2 :=
    mul_pos (piT_pos q) (sq_pos_of_ne_zero hq)
  have hle : piT q * (g 166 q) ^ 2 ≤ ∑ q' : St, piT q' * (g 166 q') ^ 2 := by
    rw [← Finset.add_sum_erase _ (fun q' : St => piT q' * (g 166 q') ^ 2)
      (by simp : q ∈ (Finset.univ : Finset St))]
    have h : 0 ≤ ∑ x ∈ Finset.univ.erase q, piT x * (g 166 x) ^ 2 :=
      Finset.sum_nonneg (fun x _ => hnonneg x)
    linarith
  exact lt_of_lt_of_le hpos hle


/-! ## 一、基本位编码 -/

/-- `Bool` 的 0/1 数值。 -/
def b2n (b : Bool) : ℕ := if b then 1 else 0

@[simp] theorem b2n_false : b2n false = 0 := rfl
@[simp] theorem b2n_true : b2n true = 1 := rfl

theorem b2n_lt_two (b : Bool) : b2n b < 2 := by cases b <;> simp [b2n]
theorem b2n_le_one (b : Bool) : b2n b ≤ 1 := by cases b <;> simp [b2n]

/-- 由目标 `w` 的奇偶恢复输入位。 -/
def bOfParity (w : ℕ) : Bool := decide (w % 2 = 1)

theorem b2n_bOfParity (w : ℕ) : b2n (bOfParity w) = w % 2 := by
  rcases Nat.mod_two_eq_zero_or_one w with h | h <;> simp [bOfParity, h]

theorem div_two_mul_add_stat (w b : ℕ) (hb : b < 2) : (2 * w + b) / 2 = w := by
  rw [Nat.mul_add_div (by norm_num : 0 < 2), Nat.div_eq_of_lt hb]
  omega

theorem mod_two_mul_add_stat (w b : ℕ) (hb : b < 2) : (2 * w + b) % 2 = b := by
  have h : 2 * w + b = b + 2 * w := by ring
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

/-- 封块时的 15 位字 `2w + b`（`w : Fin (2^14)`）。 -/
def sealWord14 (w : Fin (2 ^ 14)) (b : Bool) : Word15 :=
  ⟨2 * w.val + b2n b, by
    have h2 : (2 : ℕ) ^ 15 = 2 ^ 14 * 2 := by norm_num
    rw [h2]
    have hb : b2n b < 2 := b2n_lt_two b
    have := w.isLt
    omega⟩

theorem sealWord14_val (w : Fin (2 ^ 14)) (b : Bool) :
    (sealWord14 w b).val = 2 * w.val + b2n b := rfl

/-! ## 二、`stepT` 两分支的投影展开 -/

theorem stepT_normal_fst (j' : Fin 15) (qs' : Fin 10 → Fin 2048)
    (r' : Fin (2 ^ prof j')) (w' : Fin (2 ^ (j' : ℕ))) (hj' : j'.val < 14) (b : Bool) :
    (stepT ⟨j', qs', r', w'⟩ b).1 = ⟨j'.val + 1, by omega⟩ := by
  unfold stepT
  rw [dif_pos hj'] <;> (dsimp only; rfl)

theorem stepT_normal_qs (j' : Fin 15) (qs' : Fin 10 → Fin 2048)
    (r' : Fin (2 ^ prof j')) (w' : Fin (2 ^ (j' : ℕ))) (hj' : j'.val < 14) (b : Bool) :
    (stepT ⟨j', qs', r', w'⟩ b).2.1 = qs' := by
  unfold stepT
  rw [dif_pos hj'] <;> (dsimp only; rfl)

theorem stepT_normal_r_val (j' : Fin 15) (qs' : Fin 10 → Fin 2048)
    (r' : Fin (2 ^ prof j')) (w' : Fin (2 ^ (j' : ℕ))) (hj' : j'.val < 14) (b : Bool) :
    (stepT ⟨j', qs', r', w'⟩ b).2.2.1.val =
      r'.val % 2 ^ prof ⟨j'.val + 1, by omega⟩ := by
  unfold stepT
  rw [dif_pos hj'] <;> (dsimp only; rfl)

theorem stepT_normal_w_val (j' : Fin 15) (qs' : Fin 10 → Fin 2048)
    (r' : Fin (2 ^ prof j')) (w' : Fin (2 ^ (j' : ℕ))) (hj' : j'.val < 14) (b : Bool) :
    (stepT ⟨j', qs', r', w'⟩ b).2.2.2.val = 2 * w'.val + b2n b := by
  unfold stepT
  rw [dif_pos hj'] <;> (dsimp only; rfl)

theorem stepT_seal_fst (qs' : Fin 10 → Fin 2048)
    (r' : Fin (2 ^ prof (14 : Fin 15))) (w' : Fin (2 ^ ((14 : Fin 15) : ℕ))) (b : Bool) :
    (stepT ⟨(14 : Fin 15), qs', r', w'⟩ b).1 = 0 := by
  unfold stepT
  rw [dif_neg (by norm_num : ¬ (14 : Fin 15).val < 14)] <;> (dsimp only; rfl)

theorem stepT_seal_qs (qs' : Fin 10 → Fin 2048)
    (r' : Fin (2 ^ prof (14 : Fin 15))) (w' : Fin (2 ^ ((14 : Fin 15) : ℕ))) (b : Bool) :
    (stepT ⟨(14 : Fin 15), qs', r', w'⟩ b).2.1 =
      push (labelOf (sealWord14 w' b)) qs' := by
  unfold stepT
  rw [dif_neg (by norm_num : ¬ (14 : Fin 15).val < 14)] <;> (dsimp only; rfl)

theorem stepT_seal_w_val (qs' : Fin 10 → Fin 2048)
    (r' : Fin (2 ^ prof (14 : Fin 15))) (w' : Fin (2 ^ ((14 : Fin 15) : ℕ))) (b : Bool) :
    (stepT ⟨(14 : Fin 15), qs', r', w'⟩ b).2.2.2.val = 0 := by
  unfold stepT
  rw [dif_neg (by norm_num : ¬ (14 : Fin 15).val < 14)] <;> (dsimp only; rfl)

theorem stepT_seal_r_val (qs' : Fin 10 → Fin 2048)
    (r' : Fin (2 ^ prof (14 : Fin 15))) (w' : Fin (2 ^ ((14 : Fin 15) : ℕ))) (b : Bool) :
    (stepT ⟨(14 : Fin 15), qs', r', w'⟩ b).2.2.1.val =
      (dataBits (qs' ⟨9, by omega⟩)).val := by
  unfold stepT
  rw [dif_neg (by norm_num : ¬ (14 : Fin 15).val < 14)] <;> (dsimp only; rfl)

/-- 状态构造的外延引理（用数值相等比较各分量）。 -/
theorem mk_St_eq {j₁ j₂ : Fin 15} (hj : j₁ = j₂)
    {qs₁ qs₂ : Fin 10 → Fin 2048} (hq : qs₁ = qs₂)
    {r₁ : Fin (2 ^ prof j₁)} {r₂ : Fin (2 ^ prof j₂)} (hr : r₁.val = r₂.val)
    {w₁ : Fin (2 ^ (j₁ : ℕ))} {w₂ : Fin (2 ^ (j₂ : ℕ))} (hw : w₁.val = w₂.val) :
    (⟨j₁, qs₁, r₁, w₁⟩ : St) = ⟨j₂, qs₂, r₂, w₂⟩ := by
  subst hj
  subst hq
  rw [Fin.ext hr, Fin.ext hw]

/-! ## 三、`j > 0` 目标的前驱 -/

/-- 正相位目标的唯一前驱相位 `j-1`。 -/
def predJ (j : Fin 15) (hj : 0 < j.val) : Fin 15 :=
  ⟨j.val - 1, by have := j.isLt; omega⟩

theorem predJ_val (j : Fin 15) (hj : 0 < j.val) : (predJ j hj).val = j.val - 1 := rfl

theorem predJ_lt_14 (j : Fin 15) (hj : 0 < j.val) : (predJ j hj).val < 14 := by
  show j.val - 1 < 14
  have := j.isLt
  omega

theorem predJ_succ_eq (j : Fin 15) (hj : 0 < j.val) :
    (⟨(predJ j hj).val + 1, by
      rw [predJ_val j hj]
      have := j.isLt
      omega⟩ : Fin 15) = j := by
  apply Fin.ext
  show j.val - 1 + 1 = j.val
  omega

theorem prof_predJ_ge (j : Fin 15) (hj : 0 < j.val) : prof j ≤ prof (predJ j hj) := by
  have h := prof_anti (predJ j hj) (predJ_lt_14 j hj)
  have hs : (⟨(predJ j hj).val + 1, by
      rw [predJ_val j hj]
      have := j.isLt
      omega⟩ : Fin 15) = j := predJ_succ_eq j hj
  simpa [hs] using h

/-- 目标前缀值 `w` 的前驱前缀值 `w / 2`。 -/
def wPred (j : Fin 15) (hj : 0 < j.val) (w : Fin (2 ^ (j : ℕ))) :
    Fin (2 ^ ((predJ j hj) : ℕ)) :=
  ⟨w.val / 2, by
    rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
    have h2 : (2 : ℕ) ^ ((predJ j hj) : ℕ) * 2 = 2 ^ (j : ℕ) := by
      rw [← pow_succ]
      congr 1
      have := predJ_val j hj
      omega
    rw [h2]
    exact w.isLt⟩

theorem wPred_val (j : Fin 15) (hj : 0 < j.val) (w : Fin (2 ^ (j : ℕ))) :
    (wPred j hj w).val = w.val / 2 := rfl

/-- 正相位目标的前驱特征（前向）：任何一步到达正相位目标的源必在 `j-1` 层。 -/
theorem stepT_pos_forward {j' : Fin 15} {qs' : Fin 10 → Fin 2048}
    {r' : Fin (2 ^ prof j')} {w' : Fin (2 ^ (j' : ℕ))} {q : St} {b : Bool}
    (h : stepT ⟨j', qs', r', w'⟩ b = q) (hj : 0 < q.1.val) :
    j'.val + 1 = q.1.val ∧ q.2.1 = qs' ∧
      q.2.2.1.val = r'.val % 2 ^ prof q.1 ∧
      q.2.2.2.val = 2 * w'.val + b2n b := by
  by_cases hlt : j'.val < 14
  · have h1 : (stepT ⟨j', qs', r', w'⟩ b).1 = q.1 := congrArg (fun x : St => x.1) h
    rw [stepT_normal_fst j' qs' r' w' hlt b] at h1
    have hv : j'.val + 1 = q.1.val := congrArg Fin.val h1
    have hprof : prof (⟨j'.val + 1, by omega⟩ : Fin 15) = prof q.1 := congrArg prof h1
    refine ⟨hv, ?_, ?_, ?_⟩
    · have h2 : (stepT ⟨j', qs', r', w'⟩ b).2.1 = q.2.1 :=
        congrArg (fun x : St => x.2.1) h
      rw [stepT_normal_qs j' qs' r' w' hlt b] at h2
      exact h2.symm
    · have h3 : (stepT ⟨j', qs', r', w'⟩ b).2.2.1.val = q.2.2.1.val :=
        congrArg (fun x : St => x.2.2.1.val) h
      rw [stepT_normal_r_val j' qs' r' w' hlt b] at h3
      rw [← h3, hprof]
    · have h4 : (stepT ⟨j', qs', r', w'⟩ b).2.2.2.val = q.2.2.2.val :=
        congrArg (fun x : St => x.2.2.2.val) h
      rw [stepT_normal_w_val j' qs' r' w' hlt b] at h4
      exact h4.symm
  · have hj14 : j'.val = 14 := by have := j'.isLt; omega
    have hje : j' = (14 : Fin 15) := Fin.ext hj14
    subst hje
    have h1 : (stepT ⟨(14 : Fin 15), qs', r', w'⟩ b).1.val = q.1.val :=
      congrArg (fun x : St => x.1.val) h
    rw [stepT_seal_fst qs' r' w' b] at h1
    omega

/-- 正相位目标的后向构造：满足数值条件的源一步到达目标。 -/
theorem stepT_pred_hit (j : Fin 15) (hj : 0 < j.val) (qs : Fin 10 → Fin 2048)
    (r : Fin (2 ^ prof j)) (w : Fin (2 ^ (j : ℕ)))
    (r' : Fin (2 ^ prof (predJ j hj))) (b : Bool)
    (hmod : r'.val % 2 ^ prof j = r.val) (hb : w.val % 2 = b2n b) :
    stepT ⟨predJ j hj, qs, r', wPred j hj w⟩ b = ⟨j, qs, r, w⟩ := by
  have hlt := predJ_lt_14 j hj
  have hs : (⟨(predJ j hj).val + 1, by
      rw [predJ_val j hj]; have := j.isLt; omega⟩ : Fin 15) = j := predJ_succ_eq j hj
  have hprof : prof (⟨(predJ j hj).val + 1, by
      rw [predJ_val j hj]; have := j.isLt; omega⟩ : Fin 15) = prof j := by rw [hs]
  change (⟨(stepT ⟨predJ j hj, qs, r', wPred j hj w⟩ b).1,
      (stepT ⟨predJ j hj, qs, r', wPred j hj w⟩ b).2.1,
      (stepT ⟨predJ j hj, qs, r', wPred j hj w⟩ b).2.2.1,
      (stepT ⟨predJ j hj, qs, r', wPred j hj w⟩ b).2.2.2⟩ : St) =
    ⟨j, qs, r, w⟩
  apply mk_St_eq
  · rw [stepT_normal_fst (predJ j hj) qs r' (wPred j hj w) hlt b]
    exact hs
  · rw [stepT_normal_qs (predJ j hj) qs r' (wPred j hj w) hlt b]
  · rw [stepT_normal_r_val (predJ j hj) qs r' (wPred j hj w) hlt b]
    rw [hprof]
    exact hmod
  · rw [stepT_normal_w_val (predJ j hj) qs r' (wPred j hj w) hlt b]
    show 2 * (wPred j hj w).val + b2n b = w.val
    rw [wPred_val, ← hb]
    exact Nat.div_add_mod w.val 2

/-- 正相位前驱的质量比：纤维大小 `2^Δ` 乘以前驱层质量恰为 `2π(q)`。 -/
theorem piT_pred_ratio (j : Fin 15) (hj : 0 < j.val) (qs : Fin 10 → Fin 2048)
    (r : Fin (2 ^ prof j)) (w : Fin (2 ^ (j : ℕ)))
    (r' : Fin (2 ^ prof (predJ j hj))) (w' : Fin (2 ^ ((predJ j hj) : ℕ))) :
    (2 : ℚ) ^ (prof (predJ j hj) - prof j) * piT ⟨predJ j hj, qs, r', w'⟩ =
      2 * piT ⟨j, qs, r, w⟩ := by
  have hle : prof j ≤ prof (predJ j hj) := prof_predJ_ge j hj
  have hpred : (predJ j hj).val + 1 = j.val := by
    rw [predJ_val j hj]
    omega
  have hexp : (prof (predJ j hj) - prof j) + (110 + j.val + prof j) =
      110 + (predJ j hj).val + prof (predJ j hj) + 1 := by
    rw [← hpred]
    have hsum : prof j + (prof (predJ j hj) - prof j) = prof (predJ j hj) :=
      Nat.add_sub_cancel' hle
    omega
  unfold piT
  have h15 : (15 : ℚ) ≠ 0 := by norm_num
  field_simp
  rw [← pow_succ, ← pow_add, hexp]

theorem b2n_inj {b₁ b₂ : Bool} (h : b2n b₁ = b2n b₂) : b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp_all [b2n]

theorem two_mul_div_add_eq (w : ℕ) (b : Bool) :
    (2 * (w / 2) + b2n b = w) ↔ (w % 2 = b2n b) := by
  constructor
  · intro h
    have h2 := congrArg (fun x => x % 2) h
    rw [mod_two_mul_add_stat (w / 2) (b2n b) (b2n_lt_two b)] at h2
    exact h2.symm
  · intro h
    rw [← h]
    exact Nat.div_add_mod w 2

/-! ## 四、`mod` 纤维的计数与常数和 -/

theorem pow_sub_add {P p : ℕ} (hp : p ≤ P) : 2 ^ (P - p) * 2 ^ p = 2 ^ P := by
  rw [← pow_add]
  congr 1
  omega

/-- 纤维参数 `r + 2^p·t` 落在 `Fin (2^P)` 内。 -/
theorem add_mul_pow_lt {P p : ℕ} (hp : p ≤ P) (r : Fin (2 ^ p))
    (t : Fin (2 ^ (P - p))) : r.val + 2 ^ p * t.val < 2 ^ P := by
  have ht : t.val + 1 ≤ 2 ^ (P - p) := Nat.succ_le_of_lt t.isLt
  have h2 : 2 ^ (P - p) * 2 ^ p = 2 ^ P := pow_sub_add hp
  calc r.val + 2 ^ p * t.val < 2 ^ p + 2 ^ p * t.val := by
        have := r.isLt
        omega
    _ = 2 ^ p * (t.val + 1) := by ring
    _ ≤ 2 ^ p * 2 ^ (P - p) := Nat.mul_le_mul_left _ ht
    _ = 2 ^ P := by rw [mul_comm, h2]

/-- 纤维 `{r' : Fin (2^P) // r' ≡ r (mod 2^p)}` 恰是区间 `r + 2^p·t`（`t < 2^(P-p)`）。 -/
theorem fiber_mod_eq_image {P p : ℕ} (hp : p ≤ P) (r : Fin (2 ^ p)) :
    Finset.univ.filter (fun r' : Fin (2 ^ P) => r'.val % 2 ^ p = r.val) =
      Finset.image (fun t : Fin (2 ^ (P - p)) =>
        (⟨r.val + 2 ^ p * t.val, add_mul_pow_lt hp r t⟩ : Fin (2 ^ P))) Finset.univ := by
  ext r'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hr
    refine ⟨⟨r'.val / 2 ^ p, ?_⟩, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (by positivity)]
      rw [pow_sub_add hp]
      exact r'.isLt
    · apply Fin.ext
      show r.val + 2 ^ p * (r'.val / 2 ^ p) = r'.val
      have h := Nat.div_add_mod r'.val (2 ^ p)
      rw [hr] at h
      omega
  · rintro ⟨t, rfl⟩
    show (r.val + 2 ^ p * t.val) % 2 ^ p = r.val
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]

theorem fiber_mod_card {P p : ℕ} (hp : p ≤ P) (r : Fin (2 ^ p)) :
    (Finset.univ.filter (fun r' : Fin (2 ^ P) => r'.val % 2 ^ p = r.val)).card =
      2 ^ (P - p) := by
  rw [fiber_mod_eq_image hp r, Finset.card_image_of_injective]
  · simp
  · intro t₁ t₂ h
    have h' : r.val + 2 ^ p * t₁.val = r.val + 2 ^ p * t₂.val := congrArg Fin.val h
    have h2 : 2 ^ p * t₁.val = 2 ^ p * t₂.val := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by positivity) h2)

theorem sum_fiber_const {P p : ℕ} (hp : p ≤ P) (r : Fin (2 ^ p)) (c : ℚ) :
    (∑ r' : Fin (2 ^ P), if r'.val % 2 ^ p = r.val then c else 0) =
      (2 : ℚ) ^ (P - p) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, fiber_mod_card hp r, nsmul_eq_mul]
  push_cast
  ring

/-! ## 五、正相位目标的一步入质量 -/

/-- 正相位目标的一步前驱和：`j > 0` 时 `A_b(q) = [w 奇偶 = b] · 2π(q)`。 -/
theorem sum_preimage_lt (j : Fin 15) (hj : 0 < j.val) (qs : Fin 10 → Fin 2048)
    (r : Fin (2 ^ prof j)) (w : Fin (2 ^ (j : ℕ))) (b : Bool) :
    (∑ p : St, if stepT p b = ⟨j, qs, r, w⟩ then piT p else 0) =
      if w.val % 2 = b2n b then 2 * piT ⟨j, qs, r, w⟩ else 0 := by
  have hqj : (0 : ℕ) < (⟨j, qs, r, w⟩ : St).1.val := hj
  -- 层内条件特征
  have hcond : ∀ (r' : Fin (2 ^ prof (predJ j hj)))
      (w' : Fin (2 ^ ((predJ j hj) : ℕ))),
      (stepT ⟨predJ j hj, qs, r', w'⟩ b = ⟨j, qs, r, w⟩) ↔
        (r'.val % 2 ^ prof j = r.val ∧ 2 * w'.val + b2n b = w.val) := by
    intro r' w'
    constructor
    · intro hstep
      have hf := stepT_pos_forward (q := (⟨j, qs, r, w⟩ : St)) hstep hqj
      exact ⟨hf.2.2.1.symm, hf.2.2.2.symm⟩
    · rintro ⟨hmod, hw⟩
      have hw' : w' = wPred j hj w := by
        apply Fin.ext
        show w'.val = (wPred j hj w).val
        rw [wPred_val]
        have h3 := congrArg (fun x => x / 2) hw
        rw [div_two_mul_add_stat w'.val (b2n b) (b2n_lt_two b)] at h3
        exact h3
      have hb : w.val % 2 = b2n b := by
        have h2 := congrArg (fun x => x % 2) hw
        rw [mod_two_mul_add_stat w'.val (b2n b) (b2n_lt_two b)] at h2
        exact h2.symm
      rw [hw']
      exact stepT_pred_hit j hj qs r w r' b hmod hb
  rw [Fintype.sum_sigma]
  refine (Fintype.sum_eq_single (predJ j hj) ?_).trans ?_
  · intro j' hj'
    refine Finset.sum_eq_zero (fun x _ => ?_)
    obtain ⟨qs', r', w'⟩ := x
    apply if_neg
    intro hstep
    have hf := stepT_pos_forward (q := (⟨j, qs, r, w⟩ : St)) hstep hqj
    have hval : j'.val + 1 = j.val := hf.1
    have : j' = predJ j hj := by
      apply Fin.ext
      show j'.val = j.val - 1
      omega
    exact hj' this
  · simp only [Fintype.sum_prod_type]
    refine (Fintype.sum_eq_single qs ?_).trans ?_
    · intro qs' hqs'
      refine Finset.sum_eq_zero (fun r' _ => ?_)
      refine Finset.sum_eq_zero (fun w' _ => ?_)
      apply if_neg
      intro hstep
      have hf := stepT_pos_forward (q := (⟨j, qs, r, w⟩ : St)) hstep hqj
      exact hqs' hf.2.1.symm
    · have hinner_w : ∀ r' : Fin (2 ^ prof (predJ j hj)),
          (∑ w' : Fin (2 ^ ((predJ j hj) : ℕ)),
              (if stepT ⟨predJ j hj, qs, r', w'⟩ b = ⟨j, qs, r, w⟩ then
                piT ⟨predJ j hj, qs, r', w'⟩ else (0 : ℚ)))
            = if (r'.val % 2 ^ prof j = r.val ∧ w.val % 2 = b2n b) then
                piT ⟨predJ j hj, qs, r', wPred j hj w⟩ else 0 := by
        intro r'
        have hpar : (2 * (wPred j hj w).val + b2n b = w.val) ↔
            (w.val % 2 = b2n b) := by
          rw [wPred_val]
          exact two_mul_div_add_eq w.val b
        have hside : ∀ w' : Fin (2 ^ ((predJ j hj) : ℕ)), w' ≠ wPred j hj w →
            (if stepT ⟨predJ j hj, qs, r', w'⟩ b = ⟨j, qs, r, w⟩ then
              piT ⟨predJ j hj, qs, r', w'⟩ else (0 : ℚ)) = 0 := by
          intro w' hw'
          apply if_neg
          rw [hcond r' w']
          rintro ⟨-, h2⟩
          apply hw'
          apply Fin.ext
          show w'.val = (wPred j hj w).val
          rw [wPred_val]
          have h3 := congrArg (fun x => x / 2) h2
          rw [div_two_mul_add_stat w'.val (b2n b) (b2n_lt_two b)] at h3
          exact h3
        refine (Fintype.sum_eq_single (wPred j hj w) hside).trans ?_
        by_cases hQ : r'.val % 2 ^ prof j = r.val ∧ w.val % 2 = b2n b
        · have hP : stepT ⟨predJ j hj, qs, r', wPred j hj w⟩ b = ⟨j, qs, r, w⟩ :=
            (hcond r' (wPred j hj w)).mpr ⟨hQ.1, hpar.mpr hQ.2⟩
          simp [hP, hQ]
        · have hP : ¬ (stepT ⟨predJ j hj, qs, r', wPred j hj w⟩ b = ⟨j, qs, r, w⟩) := by
            intro h
            exact hQ ⟨((hcond r' (wPred j hj w)).mp h).1,
              hpar.mp ((hcond r' (wPred j hj w)).mp h).2⟩
          simp [hP, hQ]
      rw [Finset.sum_congr rfl (fun r' _ => hinner_w r')]
      have hle : prof j ≤ prof (predJ j hj) := prof_predJ_ge j hj
      by_cases hp : w.val % 2 = b2n b
      · rw [if_pos hp]
        have hcongr : ∀ r' : Fin (2 ^ prof (predJ j hj)),
            (if (r'.val % 2 ^ prof j = r.val ∧ w.val % 2 = b2n b) then
              piT ⟨predJ j hj, qs, r', wPred j hj w⟩ else (0 : ℚ))
              = (if r'.val % 2 ^ prof j = r.val then
                piT ⟨predJ j hj, qs, r', wPred j hj w⟩ else (0 : ℚ)) := by
          intro r'
          by_cases hr : r'.val % 2 ^ prof j = r.val <;> simp [hr, hp]
        rw [Finset.sum_congr rfl (fun r' _ => hcongr r')]
        have hconst : ∀ r' : Fin (2 ^ prof (predJ j hj)),
            (if r'.val % 2 ^ prof j = r.val then
              piT ⟨predJ j hj, qs, r', wPred j hj w⟩ else (0 : ℚ))
              = (if r'.val % 2 ^ prof j = r.val then
                piT ⟨predJ j hj, qs, ⟨0, by positivity⟩, wPred j hj w⟩ else (0 : ℚ)) := by
          intro r'
          by_cases hr : r'.val % 2 ^ prof j = r.val
          · rw [if_pos hr, if_pos hr]
            simp [piT]
          · rw [if_neg hr, if_neg hr]
        rw [Finset.sum_congr rfl (fun r' _ => hconst r')]
        rw [sum_fiber_const hle r
          (piT ⟨predJ j hj, qs, ⟨0, by positivity⟩, wPred j hj w⟩)]
        exact piT_pred_ratio j hj qs r w ⟨0, by positivity⟩ (wPred j hj w)
      · rw [if_neg hp]
        refine Finset.sum_eq_zero (fun r' _ => ?_)
        simp [hp]

/-- **`j > 0` 的平稳推进**：正相位处 `QAdvance` 保持 `π`（封块层 `j=0` 见下）。 -/
theorem tier_stat_pos (q : St) (hj : 0 < q.1.val) :
    QAdvance stepT0 stepT1 piT q = piT q := by
  obtain ⟨j, qs, r, w⟩ := q
  have hs0 : (∑ p : St, if stepT0 p = (⟨j, qs, r, w⟩ : St) then piT p else 0) =
      (∑ p : St, if stepT p false = (⟨j, qs, r, w⟩ : St) then piT p else 0) := rfl
  have hs1 : (∑ p : St, if stepT1 p = (⟨j, qs, r, w⟩ : St) then piT p else 0) =
      (∑ p : St, if stepT p true = (⟨j, qs, r, w⟩ : St) then piT p else 0) := rfl
  rw [QAdvance_unfold, hs0, hs1, sum_preimage_lt j hj qs r w false,
    sum_preimage_lt j hj qs r w true]
  rcases Nat.mod_two_eq_zero_or_one w.val with h | h
  · rw [h]
    norm_num [b2n]
  · rw [h]
    norm_num [b2n]

/-! ## 六、封块层（`j = 0` 目标） -/

/-- `Fin (2 ^ prof 0)` 与 `Fin 2048` 的同一性（`prof 0 = 11`）。 -/
def rcast (r : Fin (2 ^ prof (0 : Fin 15))) : Fin 2048 := r

theorem rcast_val (r : Fin (2 ^ prof (0 : Fin 15))) : (rcast r).val = r.val := rfl

/-- 由目标队列与残片反推旧队列：`0..8` 格后移一格，第 9 格由 `dataBits r` 恢复。 -/
def unpush (qs : Fin 10 → Fin 2048) (r : Fin 2048) : Fin 10 → Fin 2048 :=
  fun i => if h : i.val = 9 then dataBits r
    else qs ⟨i.val + 1, by have := i.isLt; omega⟩

theorem unpush_apply_lt {qs : Fin 10 → Fin 2048} {r : Fin 2048}
    {i : Fin 10} (hi : i.val ≠ 9) :
    unpush qs r i = qs ⟨i.val + 1, by have := i.isLt; omega⟩ := by
  unfold unpush
  rw [dif_neg hi]

theorem unpush_apply_last (qs : Fin 10 → Fin 2048) (r : Fin 2048) :
    unpush qs r ⟨9, by norm_num⟩ = dataBits r := by
  unfold unpush
  rw [dif_pos rfl]

theorem dataBits_unpush (qs : Fin 10 → Fin 2048) (r : Fin 2048) :
    dataBits (unpush qs r ⟨9, by norm_num⟩) = r := by
  rw [unpush_apply_last, dataBits_invol]

theorem push_unpush (qs : Fin 10 → Fin 2048) (r : Fin 2048)
    (W : Word15) (hW : labelOf W = qs 0) :
    push (labelOf W) (unpush qs r) = qs := by
  funext i
  fin_cases i <;> simp [push, unpush, hW]

/-- 封块层前向：从相位 14 封块后的目标的分量。 -/
theorem stepT_zero_forward {qs' : Fin 10 → Fin 2048}
    {r' : Fin (2 ^ prof (14 : Fin 15))} {w' : Fin (2 ^ ((14 : Fin 15) : ℕ))}
    {q : St} {b : Bool} (h : stepT ⟨(14 : Fin 15), qs', r', w'⟩ b = q) :
    q.1 = 0 ∧ q.2.1 = push (labelOf (sealWord14 w' b)) qs' ∧
      q.2.2.1.val = (dataBits (qs' ⟨9, by omega⟩)).val ∧ q.2.2.2.val = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : (stepT ⟨(14 : Fin 15), qs', r', w'⟩ b).1 = q.1 :=
      congrArg (fun x : St => x.1) h
    rw [stepT_seal_fst qs' r' w' b] at h1
    exact h1.symm
  · have h2 : (stepT ⟨(14 : Fin 15), qs', r', w'⟩ b).2.1 = q.2.1 :=
      congrArg (fun x : St => x.2.1) h
    rw [stepT_seal_qs qs' r' w' b] at h2
    exact h2.symm
  · have h3 : (stepT ⟨(14 : Fin 15), qs', r', w'⟩ b).2.2.1.val = q.2.2.1.val :=
      congrArg (fun x : St => x.2.2.1.val) h
    rw [stepT_seal_r_val qs' r' w' b] at h3
    exact h3.symm
  · have h4 : (stepT ⟨(14 : Fin 15), qs', r', w'⟩ b).2.2.2.val = q.2.2.2.val :=
      congrArg (fun x : St => x.2.2.2.val) h
    rw [stepT_seal_w_val qs' r' w' b] at h4
    exact h4.symm

/-- 封块层后向：满足条件的旧状态一步封到目标。 -/
theorem stepT_zero_hit (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof (0 : Fin 15)))
    (w' : Fin (2 ^ ((14 : Fin 15) : ℕ))) (b : Bool)
    (hW : labelOf (sealWord14 w' b) = qs 0) :
    stepT ⟨(14 : Fin 15), unpush qs (rcast r), ⟨0, by norm_num⟩, w'⟩ b =
      ⟨(0 : Fin 15), qs, r, (0 : Fin (2 ^ ((0 : Fin 15) : ℕ)))⟩ := by
  change (⟨(stepT ⟨(14 : Fin 15), unpush qs (rcast r), ⟨0, by norm_num⟩, w'⟩ b).1,
      (stepT ⟨(14 : Fin 15), unpush qs (rcast r), ⟨0, by norm_num⟩, w'⟩ b).2.1,
      (stepT ⟨(14 : Fin 15), unpush qs (rcast r), ⟨0, by norm_num⟩, w'⟩ b).2.2.1,
      (stepT ⟨(14 : Fin 15), unpush qs (rcast r), ⟨0, by norm_num⟩, w'⟩ b).2.2.2⟩ : St) =
    ⟨(0 : Fin 15), qs, r, (0 : Fin (2 ^ ((0 : Fin 15) : ℕ)))⟩
  apply mk_St_eq
  · rw [stepT_seal_fst]
  · rw [stepT_seal_qs]
    exact push_unpush qs (rcast r) (sealWord14 w' b) hW
  · rw [stepT_seal_r_val]
    rw [dataBits_unpush]
    exact rcast_val r
  · rw [stepT_seal_w_val]
    rfl

/-- 每个输入位 `b` 的封块前驱个数和（两支合计 16）。 -/
theorem sum_seal_count (a0 : Fin 2048) :
    (∑ b : Bool, ∑ w : Fin (2 ^ 14),
        if labelOf (sealWord14 w b) = a0 then (1 : ℚ) else 0) = 16 := by
  have hbool : (∑ b : Bool, ∑ w : Fin (2 ^ 14),
        if labelOf (sealWord14 w b) = a0 then (1 : ℚ) else 0) =
      (∑ w : Fin (2 ^ 14), if labelOf (sealWord14 w false) = a0 then (1 : ℚ) else 0) +
      (∑ w : Fin (2 ^ 14), if labelOf (sealWord14 w true) = a0 then (1 : ℚ) else 0) := by
    rw [Fintype.univ_bool, Finset.sum_pair (by decide : (true : Bool) ≠ false)]
    ring
  rw [hbool]
  have hchange : (∑ w : Fin (2 ^ 14), if labelOf (sealWord14 w false) = a0 then (1 : ℚ) else 0) +
      (∑ w : Fin (2 ^ 14), if labelOf (sealWord14 w true) = a0 then (1 : ℚ) else 0) =
      ∑ W : Word15, if labelOf W = a0 then (1 : ℚ) else 0 := by
    have h2 : ∀ w : Fin (2 ^ 14),
        (if labelOf (sealWord14 w false) = a0 then (1 : ℚ) else 0) +
        (if labelOf (sealWord14 w true) = a0 then (1 : ℚ) else 0) =
          ∑ i : Fin 2,
            if labelOf (sealWord14 w (decide (i.val = 1))) = a0 then (1 : ℚ) else 0 := by
      intro w
      rw [Fin.sum_univ_two]
      norm_num
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun w _ => h2 w)]
    let e : Fin (2 ^ 14) × Fin 2 ≃ Word15 :=
      (finProdFinEquiv (m := 2 ^ 14) (n := 2)).trans
        (finCongr (by norm_num : 2 ^ 14 * 2 = 2 ^ 15))
    have he : ∀ p : Fin (2 ^ 14) × Fin 2, (e p).val = 2 * p.1.val + p.2.val := by
      intro p
      obtain ⟨w, i⟩ := p
      simp [e, finProdFinEquiv]
      omega
    have hcongr : ∀ p : Fin (2 ^ 14) × Fin 2,
        (if labelOf (sealWord14 p.1 (decide (p.2.val = 1))) = a0 then (1 : ℚ) else 0)
          = (if labelOf (e p) = a0 then (1 : ℚ) else 0) := by
      intro p
      obtain ⟨w, i⟩ := p
      have hs : sealWord14 w (decide (i.val = 1)) = e (w, i) := by
        apply Fin.ext
        show 2 * w.val + b2n (decide (i.val = 1)) = (e (w, i)).val
        rw [he (w, i)]
        congr 1
        have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
        rcases hi with h | h <;> simp [b2n, h]
      rw [hs]
    have hrew : (∑ w : Fin (2 ^ 14), ∑ i : Fin 2,
          if labelOf (sealWord14 w (decide (i.val = 1))) = a0 then (1 : ℚ) else 0)
        = ∑ w : Fin (2 ^ 14), ∑ i : Fin 2,
          (if labelOf (e (w, i)) = a0 then (1 : ℚ) else 0) := by
      refine Finset.sum_congr rfl (fun w _ => ?_)
      refine Finset.sum_congr rfl (fun i _ => ?_)
      exact hcongr (w, i)
    rw [hrew]
    rw [← Fintype.sum_prod_type (f := fun p : Fin (2 ^ 14) × Fin 2 =>
      if labelOf (e p) = a0 then (1 : ℚ) else 0)]
    exact Equiv.sum_comp e (fun W : Word15 => if labelOf W = a0 then (1 : ℚ) else 0)
  rw [hchange, sum_fiber_one]

/-- 封块层的一步前驱和。 -/
theorem sum_preimage_zero (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof (0 : Fin 15)))
    (b : Bool) :
    (∑ p : St, if stepT p b = ⟨(0 : Fin 15), qs, r, (0 : Fin (2 ^ ((0 : Fin 15) : ℕ)))⟩ then piT p else 0) =
      ∑ w' : Fin (2 ^ 14),
        if labelOf (sealWord14 w' b) = qs 0 then
          piT ⟨(14 : Fin 15), unpush qs (rcast r), ⟨0, by norm_num⟩, w'⟩ else 0 := by
  have hcond0 : ∀ (qs' : Fin 10 → Fin 2048) (r' : Fin (2 ^ prof (14 : Fin 15)))
      (w' : Fin (2 ^ ((14 : Fin 15) : ℕ))),
      (stepT ⟨(14 : Fin 15), qs', r', w'⟩ b = ⟨(0 : Fin 15), qs, r, (0 : Fin (2 ^ ((0 : Fin 15) : ℕ)))⟩) ↔
        (qs' = unpush qs (rcast r) ∧ labelOf (sealWord14 w' b) = qs 0) := by
    intro qs' r' w'
    constructor
    · intro hstep
      have hf := stepT_zero_forward (q := (⟨(0 : Fin 15), qs, r, (0 : Fin (2 ^ ((0 : Fin 15) : ℕ)))⟩ : St)) hstep
      have hpush : push (labelOf (sealWord14 w' b)) qs' = qs := hf.2.1.symm
      have hW : labelOf (sealWord14 w' b) = qs 0 := by
        have hp := congrFun hpush 0
        rw [push_zero] at hp
        exact hp
      have hdata : qs' ⟨9, by norm_num⟩ = dataBits (rcast r) := by
        have h := hf.2.2.1
        have h1 : dataBits (qs' ⟨9, by norm_num⟩) = rcast r := by
          apply Fin.ext
          rw [rcast_val]
          exact h.symm
        rw [← h1, dataBits_invol]
      have hqs : qs' = unpush qs (rcast r) := by
        funext i
        by_cases h9 : i.val = 9
        · have hi : i = ⟨9, by norm_num⟩ := Fin.ext h9
          rw [hi, unpush_apply_last]
          exact hdata
        · have hlt : i.val < 9 := by have := i.isLt; omega
          obtain ⟨k, hk⟩ : ∃ k : Fin 9, k.val = i.val := ⟨⟨i.val, hlt⟩, rfl⟩
          have hi : i = k.castSucc := Fin.ext (by simp [hk])
          rw [hi, unpush_apply_lt (by have := k.isLt; omega)]
          have hp := congrFun hpush ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
          rw [push_succ] at hp
          rw [hp]
          rfl
      exact ⟨hqs, hW⟩
    · rintro ⟨rfl, hW⟩
      have hr0 : r' = (⟨0, by norm_num⟩ : Fin (2 ^ prof (14 : Fin 15))) := by
        apply Fin.ext
        show r'.val = 0
        have h2 : (2 : ℕ) ^ prof (14 : Fin 15) = 1 := by
          rw [prof_fourteen]
          norm_num
        have := r'.isLt
        omega
      rw [hr0]
      exact stepT_zero_hit qs r w' b hW
  rw [Fintype.sum_sigma]
  refine (Fintype.sum_eq_single (14 : Fin 15) ?_).trans ?_
  · intro j' hj'
    refine Finset.sum_eq_zero (fun x _ => ?_)
    obtain ⟨qs', r', w'⟩ := x
    apply if_neg
    intro hstep
    by_cases hlt : j'.val < 14
    · have h1 : (stepT ⟨j', qs', r', w'⟩ b).1 =
          ((⟨(0 : Fin 15), qs, r, (0 : Fin (2 ^ ((0 : Fin 15) : ℕ)))⟩ : St)).1 :=
        congrArg (fun x : St => x.1) hstep
      rw [stepT_normal_fst j' qs' r' w' hlt b] at h1
      have hz : ((⟨(0 : Fin 15), qs, r, (0 : Fin (2 ^ ((0 : Fin 15) : ℕ)))⟩ : St)).1.val = 0 := rfl
      have h2 := congrArg Fin.val h1
      simp only [Fin.val_mk] at h2
      omega
    · have hj14 : j'.val = 14 := by have := j'.isLt; omega
      exact hj' (Fin.ext hj14)
  · rw [Fintype.sum_prod_type]
    refine (Fintype.sum_eq_single (unpush qs (rcast r)) ?_).trans ?_
    · intro qs' hqs'
      refine Finset.sum_eq_zero (fun x _ => ?_)
      obtain ⟨r', w'⟩ := x
      apply if_neg
      intro hstep
      exact hqs' ((hcond0 qs' r' w').mp hstep).1
    · rw [Fintype.sum_prod_type]
      refine (Fintype.sum_eq_single
        (⟨0, by norm_num⟩ : Fin (2 ^ prof (14 : Fin 15))) ?_).trans ?_
      · intro r' hr'
        have hr'0 : r' = (⟨0, by norm_num⟩ : Fin (2 ^ prof (14 : Fin 15))) := by
          apply Fin.ext
          show r'.val = 0
          have h2 : (2 : ℕ) ^ prof (14 : Fin 15) = 1 := by
            norm_num [prof_fourteen]
          have hlt := r'.isLt
          omega
        exact absurd hr'0 hr'
      · refine Finset.sum_congr rfl (fun w' _ => ?_)
        by_cases hW : labelOf (sealWord14 w' b) = qs 0
        · have hstep := stepT_zero_hit qs r w' b hW
          rw [if_pos hstep, if_pos hW]
        · have hstep : stepT ⟨(14 : Fin 15), unpush qs (rcast r), ⟨0, by norm_num⟩, w'⟩ b ≠
              ⟨(0 : Fin 15), qs, r, (0 : Fin (2 ^ ((0 : Fin 15) : ℕ)))⟩ := by
            intro h
            exact hW ((hcond0 (unpush qs (rcast r)) ⟨0, by norm_num⟩ w').mp h).2
          rw [if_neg hstep, if_neg hW]

/-- 封块前驱的质量比：每个前驱质量 `π(q)/8`。 -/
theorem piT_zero_ratio (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof (0 : Fin 15)))
    (w' : Fin (2 ^ ((14 : Fin 15) : ℕ))) (b : Bool) :
    piT ⟨(14 : Fin 15), unpush qs (rcast r), ⟨0, by norm_num⟩, w'⟩ =
      piT ⟨(0 : Fin 15), qs, r, (0 : Fin (2 ^ ((0 : Fin 15) : ℕ)))⟩ / 8 := by
  unfold piT
  norm_num [prof_zero, prof_fourteen]

/-- **`j = 0` 的平稳推进**。 -/
theorem tier_stat_zero (q : St) (h0 : q.1.val = 0) :
    QAdvance stepT0 stepT1 piT q = piT q := by
  obtain ⟨j, qs, r, w⟩ := q
  obtain rfl : j = (0 : Fin 15) := Fin.ext h0
  obtain rfl : w = (0 : Fin (2 ^ ((0 : Fin 15) : ℕ))) := by
    apply Fin.ext
    show w.val = 0
    have h2 : (2 : ℕ) ^ ((0 : Fin 15) : ℕ) = 1 := by norm_num
    have := w.isLt
    omega
  have hs0 : (∑ p : St, if stepT0 p = (⟨(0 : Fin 15), qs, r, 0⟩ : St) then piT p else 0) =
      (∑ p : St, if stepT p false = (⟨(0 : Fin 15), qs, r, 0⟩ : St) then piT p else 0) := rfl
  have hs1 : (∑ p : St, if stepT1 p = (⟨(0 : Fin 15), qs, r, 0⟩ : St) then piT p else 0) =
      (∑ p : St, if stepT p true = (⟨(0 : Fin 15), qs, r, 0⟩ : St) then piT p else 0) := rfl
  rw [QAdvance_unfold, hs0, hs1, sum_preimage_zero qs r false,
    sum_preimage_zero qs r true]
  have hfac : ∀ b : Bool,
      (∑ w' : Fin (2 ^ 14),
        if labelOf (sealWord14 w' b) = qs 0 then
          piT ⟨(14 : Fin 15), unpush qs (rcast r), ⟨0, by norm_num⟩, w'⟩ else 0)
        = piT ⟨(0 : Fin 15), qs, r, 0⟩ / 8 *
            ∑ w' : Fin (2 ^ 14),
              if labelOf (sealWord14 w' b) = qs 0 then (1 : ℚ) else 0 := by
    intro b
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w' _ => ?_)
    by_cases hW : labelOf (sealWord14 w' b) = qs 0
    · have hs := piT_zero_ratio qs r w' b
      rw [if_pos hW, if_pos hW, hs]
      ring
    · rw [if_neg hW, if_neg hW, mul_zero]
  rw [hfac false, hfac true]
  have hbf : (∑ w' : Fin (2 ^ 14),
        if labelOf (sealWord14 w' false) = qs 0 then (1 : ℚ) else 0) +
      (∑ w' : Fin (2 ^ 14),
        if labelOf (sealWord14 w' true) = qs 0 then (1 : ℚ) else 0) = 16 := by
    have hc := sum_seal_count (qs 0)
    rw [← hc, Fintype.univ_bool, Finset.sum_pair (by decide : (true : Bool) ≠ false)]
    ring
  set a : ℚ := piT ⟨(0 : Fin 15), qs, r, (0 : Fin (2 ^ ((0 : Fin 15) : ℕ)))⟩ / 8 with ha
  set cf : ℚ := ∑ w' : Fin (2 ^ 14),
    if labelOf (sealWord14 w' false) = qs 0 then (1 : ℚ) else 0 with hcf
  set ct : ℚ := ∑ w' : Fin (2 ^ 14),
    if labelOf (sealWord14 w' true) = qs 0 then (1 : ℚ) else 0 with hct
  have hbf' : cf + ct = 16 := by rw [hcf, hct]; exact hbf
  calc (a * cf + a * ct) / 2 = a * (cf + ct) / 2 := by ring
    _ = a * 16 / 2 := by rw [hbf']
    _ = 8 * a := by ring
    _ = piT ⟨(0 : Fin 15), qs, r, (0 : Fin (2 ^ ((0 : Fin 15) : ℕ)))⟩ := by
        rw [ha]; ring

/-- **Tier 126 位机平稳律**（题书 §5 的 `hstat` 组件）。 -/
theorem tier_stat : QIsStationary stepT0 stepT1 piT := by
  intro q
  have hconv : (∑ p, piT p * (if stepT0 p = q then (1 : ℚ) else 0) +
      ∑ p, piT p * (if stepT1 p = q then (1 : ℚ) else 0)) / 2 =
        QAdvance stepT0 stepT1 piT q := by
    rw [QAdvance_unfold]
    have h0 : (∑ p, piT p * (if stepT0 p = q then (1 : ℚ) else 0)) =
        ∑ p, (if stepT0 p = q then piT p else 0) := by
      refine Finset.sum_congr rfl (fun p _ => ?_)
      split_ifs <;> ring
    have h1 : (∑ p, piT p * (if stepT1 p = q then (1 : ℚ) else 0)) =
        ∑ p, (if stepT1 p = q then piT p else 0) := by
      refine Finset.sum_congr rfl (fun p _ => ?_)
      split_ifs <;> ring
    rw [h0, h1]
  rw [hconv]
  by_cases hj : q.1.val = 0
  · exact tier_stat_zero q hj
  · exact tier_stat_pos q (Nat.pos_of_ne_zero hj)

/-! ## 一、位与数值辅助 -/

/-- `Bool` 的数值编码（`false ↦ 0`，`true ↦ 1`）。 -/
def bitNat (b : Bool) : ℕ := if b then 1 else 0

@[simp] theorem bitNat_false : bitNat false = 0 := rfl
@[simp] theorem bitNat_true : bitNat true = 1 := rfl

theorem bitNat_lt_two (b : Bool) : bitNat b < 2 := by cases b <;> simp [bitNat]
theorem bitNat_le_one (b : Bool) : bitNat b ≤ 1 := by cases b <;> simp [bitNat]

theorem two_mul_add_lt_pow_succ_sc {n : ℕ} (w : Fin (2 ^ n)) (b : Bool) :
    2 * w.val + bitNat b < 2 ^ (n + 1) := by
  have hw := w.isLt
  have hb := bitNat_lt_two b
  rw [pow_succ]
  omega

/-- `prof` 对任意两个相位单调不增。 -/
theorem prof_mono : ∀ j j' : Fin 15, j.val ≤ j'.val → prof j' ≤ prof j := by decide

/-! ## 二、状态相等判据与 `stepT` 的分支展开 -/

/-- 两个 `St` 元素相等的充分条件（按相位、队列、残片、前缀的数值）。 -/
theorem state_ext {j₁ j₂ : Fin 15} {qs₁ qs₂ : Fin 10 → Fin 2048}
    {r₁ : Fin (2 ^ prof j₁)} {r₂ : Fin (2 ^ prof j₂)}
    {w₁ : Fin (2 ^ (j₁ : ℕ))} {w₂ : Fin (2 ^ (j₂ : ℕ))}
    (hj : j₁.val = j₂.val) (hqs : qs₁ = qs₂) (hr : r₁.val = r₂.val) (hw : w₁.val = w₂.val) :
    (⟨j₁, qs₁, r₁, w₁⟩ : St) = ⟨j₂, qs₂, r₂, w₂⟩ := by
  have hj' : j₁ = j₂ := Fin.ext hj
  subst hj'
  have hr' : r₁ = r₂ := Fin.ext hr
  have hw' : w₁ = w₂ := Fin.ext hw
  subst hqs
  subst hr'
  subst hw'
  rfl

/-- 普通步（`j < 14`）的展开：追加一位，残片截到 `prof (j+1)` 位。 -/
theorem stepT_normal (j : Fin 15) (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof j))
    (w : Fin (2 ^ (j : ℕ))) (hj : j.val < 14) (b : Bool) :
    stepT (⟨j, qs, r, w⟩ : St) b =
      (⟨⟨j.val + 1, by omega⟩, qs,
        (⟨r.val % 2 ^ prof ⟨j.val + 1, by omega⟩, Nat.mod_lt _ (by positivity)⟩ :
          Fin (2 ^ prof ⟨j.val + 1, by omega⟩)),
        (⟨2 * w.val + bitNat b, by
          have hw := w.isLt
          have hb := bitNat_lt_two b
          rw [show (2 : ℕ) ^ (j.val + 1) = 2 ^ j.val * 2 from pow_succ 2 j.val]
          omega⟩ : Fin (2 ^ (⟨j.val + 1, by omega⟩ : Fin 15).val))⟩ : St) := by
  unfold stepT
  dsimp only
  rw [dite_eq_left hj]
  rfl

/-- 封块步（`j = 14`）的展开：新标签进队首，旧 `q_9` 经 `dataBits` 变新残片，前缀清空。 -/
theorem stepT_seal (j : Fin 15) (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof j))
    (w : Fin (2 ^ (j : ℕ))) (hj : j.val = 14) (b : Bool) :
    stepT (⟨j, qs, r, w⟩ : St) b =
      (⟨0, push (labelOf (⟨2 * w.val + bitNat b, by
            have hw' : w.val < 2 ^ 14 := by
              calc w.val < 2 ^ (j : ℕ) := w.isLt
                _ = 2 ^ 14 := by rw [hj]
            have hb := bitNat_lt_two b
            have h2 : (2 : ℕ) ^ 15 = 2 ^ 14 * 2 := by norm_num
            rw [h2]
            omega⟩ : Word15)) qs,
        dataBits (qs ⟨9, by omega⟩), ⟨0, by norm_num⟩⟩ : St) := by
  unfold stepT
  dsimp only
  rw [dite_eq_right (by omega)]
  rfl

/-! ## 三、输入词与可达性 -/

/-- 依次读入输入词后的状态。 -/
noncomputable def feed (q : St) : List Bool → St
  | [] => q
  | b :: l => feed (stepT q b) l

@[simp] theorem feed_nil (q : St) : feed q [] = q := rfl

@[simp] theorem feed_cons (q : St) (b : Bool) (l : List Bool) :
    feed q (b :: l) = feed (stepT q b) l := rfl

theorem feed_append (q : St) (l₁ l₂ : List Bool) :
    feed q (l₁ ++ l₂) = feed (feed q l₁) l₂ := by
  induction l₁ generalizing q with
  | nil => simp
  | cons b l ih =>
    simp only [List.cons_append, feed_cons]
    exact ih (stepT q b)

/-- 读入一个词的可达性：`feed q l = q'` 蕴含 `q →* q'`（两个字母的边）。 -/
theorem reach_of_feed (q q' : St) (l : List Bool) (h : feed q l = q') :
    Relation.ReflTransGen (fun a b => stepT0 a = b ∨ stepT1 a = b) q q' := by
  induction l generalizing q with
  | nil =>
    simp only [feed_nil] at h
    subst h
    exact Relation.ReflTransGen.refl
  | cons b l ih =>
    rw [feed_cons] at h
    have hstep : Relation.ReflTransGen (fun a b => stepT0 a = b ∨ stepT1 a = b) q (stepT q b) := by
      cases b
      · exact Relation.ReflTransGen.single (Or.inl rfl)
      · exact Relation.ReflTransGen.single (Or.inr rfl)
    exact hstep.trans (ih (stepT q b) h)

/-! ## 四、二进制位展开（先读高位） -/

/-- 位串按“先读高位”的数值：`[b₀,…,b_{n-1}] ↦ ∑ b_i 2^{n-1-i}`。 -/
def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: l => bitNat b * 2 ^ l.length + bitsVal l

theorem bitsVal_lt (l : List Bool) : bitsVal l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsVal]
  | cons b l ih =>
    simp only [bitsVal, List.length_cons, pow_succ]
    have hb := bitNat_le_one b
    have hpos : 0 < 2 ^ l.length := pow_pos (by norm_num) _
    have h1 : bitNat b * 2 ^ l.length ≤ 2 ^ l.length := by
      simpa using Nat.mul_le_mul_right (2 ^ l.length) hb
    omega

theorem bitsVal_append_single (l : List Bool) (b : Bool) :
    bitsVal (l ++ [b]) = 2 * bitsVal l + bitNat b := by
  induction l with
  | nil => simp [bitsVal, bitNat]
  | cons c l ih =>
    have h1 : (l ++ [b]).length = l.length + 1 := by simp
    show bitNat c * 2 ^ (l ++ [b]).length + bitsVal (l ++ [b]) =
      2 * (bitNat c * 2 ^ l.length + bitsVal l) + bitNat b
    rw [h1, ih, pow_succ]
    ring

theorem bitNat_decide_mod_two (x : ℕ) : bitNat (decide (x % 2 = 1)) = x % 2 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

theorem mod_two_pow_succ_eq (v n : ℕ) :
    (v / 2 ^ n) % 2 * 2 ^ n + v % 2 ^ n = v % 2 ^ (n + 1) := by
  have hq : 2 * (v / 2 ^ n / 2) + (v / 2 ^ n) % 2 = v / 2 ^ n := Nat.div_add_mod _ 2
  have hv : 2 ^ n * (v / 2 ^ n) + v % 2 ^ n = v := Nat.div_add_mod v (2 ^ n)
  have hr : v % 2 ^ n < 2 ^ n := Nat.mod_lt _ (pow_pos (by norm_num) n)
  have hmod : (v / 2 ^ n) % 2 ≤ 1 := by
    have := Nat.mod_lt (v / 2 ^ n) (by norm_num : 0 < 2)
    omega
  have hlt : (v / 2 ^ n) % 2 * 2 ^ n + v % 2 ^ n < 2 ^ (n + 1) := by
    rw [pow_succ]
    have h1 : (v / 2 ^ n) % 2 * 2 ^ n ≤ 2 ^ n := by
      simpa using Nat.mul_le_mul_right (2 ^ n) hmod
    omega
  have h1 : 2 ^ n * (v / 2 ^ n) =
      2 ^ n * (2 * (v / 2 ^ n / 2) + (v / 2 ^ n) % 2) := by
    rw [hq]
  have hdecomp : v = (2 ^ n * 2) * (v / 2 ^ n / 2) +
      ((v / 2 ^ n) % 2 * 2 ^ n + v % 2 ^ n) := by
    calc v = 2 ^ n * (v / 2 ^ n) + v % 2 ^ n := hv.symm
      _ = 2 ^ n * (2 * (v / 2 ^ n / 2) + (v / 2 ^ n) % 2) + v % 2 ^ n := by rw [h1]
      _ = (2 ^ n * 2) * (v / 2 ^ n / 2) +
            ((v / 2 ^ n) % 2 * 2 ^ n + v % 2 ^ n) := by ring
  rw [pow_succ]
  conv_rhs => rw [hdecomp]
  rw [show (2 ^ n * 2) * (v / 2 ^ n / 2) +
        ((v / 2 ^ n) % 2 * 2 ^ n + v % 2 ^ n) =
      ((v / 2 ^ n) % 2 * 2 ^ n + v % 2 ^ n) + (2 ^ n * 2) * (v / 2 ^ n / 2)
      from Nat.add_comm _ _]
  rw [Nat.add_mul_mod_self_left]
  rw [pow_succ] at hlt
  exact (Nat.mod_eq_of_lt hlt).symm

theorem bitsVal_ofFn_digits (n v : ℕ) :
    bitsVal (List.ofFn (fun k : Fin n => decide ((v / 2 ^ (n - 1 - k.val)) % 2 = 1)))
      = v % 2 ^ n := by
  induction n generalizing v with
  | zero =>
    rw [List.ofFn_zero]
    simp [bitsVal, Nat.mod_one]
  | succ n ih =>
    rw [List.ofFn_succ]
    have hlen : (List.ofFn (fun i : Fin n =>
        (fun k : Fin (n + 1) => decide ((v / 2 ^ (n + 1 - 1 - k.val)) % 2 = 1)) i.succ)).length = n :=
      List.length_ofFn
    rw [bitsVal, hlen]
    have htail : List.ofFn (fun i : Fin n =>
        (fun k : Fin (n + 1) => decide ((v / 2 ^ (n + 1 - 1 - k.val)) % 2 = 1)) i.succ)
        = List.ofFn (fun k : Fin n => decide ((v / 2 ^ (n - 1 - k.val)) % 2 = 1)) := by
      congr 1
      funext i
      have h : n + 1 - 1 - (i.succ : Fin (n + 1)).val = n - 1 - i.val := by
        simp
        omega
      simp only [h]
    rw [htail, ih v]
    have hexp : n + 1 - 1 - (0 : Fin (n + 1)).val = n := by simp
    rw [hexp, bitNat_decide_mod_two, mod_two_pow_succ_eq]

/-- 15 位字 `W` 的输入位：从位 14 到 0（先读 MSB）。 -/
def wordBits (W : Word15) : List Bool :=
  List.ofFn (fun k : Fin 15 => decide ((W.val / 2 ^ (14 - k.val)) % 2 = 1))

theorem wordBits_length (W : Word15) : (wordBits W).length = 15 := List.length_ofFn

theorem bitsVal_wordBits (W : Word15) : bitsVal (wordBits W) = W.val := by
  have h := bitsVal_ofFn_digits 15 W.val
  have h15 : W.val % 2 ^ 15 = W.val := Nat.mod_eq_of_lt W.isLt
  rw [h15] at h
  exact h

/-- `j` 位前缀 `w` 的输入位：从最高位到最低位（长度 `j`）。 -/
def prefixBits (j : Fin 15) (w : Fin (2 ^ (j : ℕ))) : List Bool :=
  List.ofFn (fun k : Fin j.val => decide ((w.val / 2 ^ (j.val - 1 - k.val)) % 2 = 1))

theorem prefixBits_length (j : Fin 15) (w : Fin (2 ^ (j : ℕ))) :
    (prefixBits j w).length = j.val := List.length_ofFn

theorem bitsVal_prefixBits (j : Fin 15) (w : Fin (2 ^ (j : ℕ))) :
    bitsVal (prefixBits j w) = w.val := by
  have h := bitsVal_ofFn_digits j.val w.val
  have hj : w.val % 2 ^ j.val = w.val := Nat.mod_eq_of_lt w.isLt
  rw [hj] at h
  exact h

theorem bitsVal_replicate_false (n : ℕ) : bitsVal (List.replicate n false) = 0 := by
  induction n with
  | zero => simp [bitsVal]
  | succ n ih => rw [List.replicate_succ]; simp [bitsVal, ih]

/-! ## 五、从任意相位读入短词 -/

/-- 从相位 `j` 读入 `l`（不封块，`j+|l| ≤ 14`）：相位变 `j+|l|`，前缀值 `2^{|l|}w + bitsVal l`，
残片截到 `prof (j+|l|)` 位，队列不变。 -/
theorem feed_bits_phase (j : Fin 15) (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof j))
    (w : Fin (2 ^ (j : ℕ))) (l : List Bool) (h : j.val + l.length ≤ 14) :
    ∃ (r' : Fin (2 ^ prof ⟨j.val + l.length, by omega⟩))
      (w' : Fin (2 ^ (⟨j.val + l.length, by omega⟩ : Fin 15).val)),
      feed (⟨j, qs, r, w⟩ : St) l =
        (⟨⟨j.val + l.length, by omega⟩, qs, r', w'⟩ : St) ∧
      r'.val = r.val % 2 ^ prof ⟨j.val + l.length, by omega⟩ ∧
      w'.val = 2 ^ l.length * w.val + bitsVal l := by
  induction l generalizing j r w with
  | nil =>
    refine ⟨⟨r.val % 2 ^ prof ⟨j.val + 0, by omega⟩, Nat.mod_lt _ (by positivity)⟩,
      ⟨2 ^ 0 * w.val + bitsVal [], by simp [bitsVal]⟩, ?_, ?_, ?_⟩
    · rw [feed_nil]
      refine state_ext (hj := by simp) (hqs := rfl) ?_ ?_
      · simp [Nat.mod_eq_of_lt r.isLt]
      · simp [bitsVal]
    · simp
    · simp
  | cons b l' ih =>
    have hlen : (b :: l').length = l'.length + 1 := rfl
    have hj : j.val < 14 := by have h' := h; rw [hlen] at h'; omega
    rw [feed_cons, stepT_normal j qs r w hj b]
    have hh : (⟨j.val + 1, by omega⟩ : Fin 15).val + l'.length ≤ 14 := by
      show j.val + 1 + l'.length ≤ 14
      have h' := h; rw [hlen] at h'; omega
    obtain ⟨r'', w'', hfeed, hr'', hw''⟩ := ih (j := ⟨j.val + 1, by omega⟩)
      (r := (⟨r.val % 2 ^ prof ⟨j.val + 1, by omega⟩, Nat.mod_lt _ (by positivity)⟩ :
        Fin (2 ^ prof ⟨j.val + 1, by omega⟩)))
      (w := (⟨2 * w.val + bitNat b, by
        have hw := w.isLt
        have hb := bitNat_lt_two b
        rw [show (2 : ℕ) ^ (j.val + 1) = 2 ^ j.val * 2 from pow_succ 2 j.val]
        omega⟩ : Fin (2 ^ (⟨j.val + 1, by omega⟩ : Fin 15).val))) hh
    have hjt : (⟨j.val + (b :: l').length, by omega⟩ : Fin 15) =
        ⟨j.val + 1 + l'.length, by omega⟩ := by
      apply Fin.ext
      simp only [List.length_cons]
      omega
    refine ⟨⟨r''.val, by
        rw [show prof ⟨j.val + (b :: l').length, by omega⟩ =
          prof ⟨j.val + 1 + l'.length, by omega⟩ from congrArg prof hjt]
        exact r''.isLt⟩,
      ⟨w''.val, by
        rw [show (⟨j.val + (b :: l').length, by omega⟩ : Fin 15).val =
          (⟨j.val + 1 + l'.length, by omega⟩ : Fin 15).val from congrArg Fin.val hjt]
        exact w''.isLt⟩, ?_, ?_, ?_⟩
    · rw [hfeed]
      refine state_ext (hj := by simp only [List.length_cons]; omega) (hqs := rfl) ?_ ?_
      · rfl
      · rfl
    · change r''.val = r.val % 2 ^ prof ⟨j.val + (b :: l').length, by omega⟩
      rw [hr'', show prof ⟨j.val + 1 + l'.length, by omega⟩ =
          prof ⟨j.val + (b :: l').length, by omega⟩ from (congrArg prof hjt).symm]
      exact Nat.mod_mod_of_dvd r.val (pow_dvd_pow 2 (prof_mono ⟨j.val + 1, by omega⟩
        ⟨j.val + (b :: l').length, by omega⟩ (by simp only [List.length_cons]; omega)))
    · change w''.val = 2 ^ (l'.length + 1) * w.val + bitsVal (b :: l')
      rw [hw'', show bitsVal (b :: l') = bitNat b * 2 ^ l'.length + bitsVal l' from rfl]
      have hp : (2 : ℕ) ^ (l'.length + 1) = 2 ^ l'.length * 2 := pow_succ 2 l'.length
      rw [hp]
      ring

/-- 从空前缀读入 `wordBits W`：恰好封一块，压入 `labelOf W`，残片为旧 `q_9` 的 `dataBits`。 -/
theorem feed_wordBits (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof 0)) (W : Word15) :
    feed (⟨0, qs, r, ⟨0, by norm_num⟩⟩ : St) (wordBits W) =
      (⟨0, push (labelOf W) qs, dataBits (qs ⟨9, by omega⟩), ⟨0, by norm_num⟩⟩ : St) := by
  let f : Fin 15 → Bool := fun k => decide ((W.val / 2 ^ (14 - k.val)) % 2 = 1)
  have hw : wordBits W = List.ofFn f := rfl
  set l14 : List Bool := List.ofFn (fun i : Fin 14 => f i.castSucc) with hl14_def
  set b0 : Bool := f (Fin.last 14) with hb0_def
  have hl14_len : l14.length = 14 := List.length_ofFn
  have hsplit : wordBits W = l14 ++ [b0] := by
    rw [hw, List.ofFn_succ', List.concat_eq_append]
  have hbits : 2 * bitsVal l14 + bitNat b0 = W.val := by
    rw [← bitsVal_append_single l14 b0, ← hsplit, bitsVal_wordBits]
  obtain ⟨r14, w14, hfeed14, hr14, hw14⟩ := feed_bits_phase (0 : Fin 15) qs r ⟨0, by norm_num⟩ l14
    (by rw [hl14_len]; simp)
  rw [hsplit, feed_append, hfeed14, feed_cons, feed_nil]
  have hj14 : (⟨(0 : Fin 15).val + l14.length, by omega⟩ : Fin 15).val = 14 := by
    show (0 : ℕ) + l14.length = 14
    omega
  have hw14' : w14.val = bitsVal l14 := by
    rw [hw14]; simp
  have hseal : (⟨2 * w14.val + bitNat b0, by
      have hw' : w14.val < 2 ^ 14 := by rw [hw14']; exact bitsVal_lt l14
      have hb := bitNat_lt_two b0
      have h2 : (2 : ℕ) ^ 15 = 2 ^ 14 * 2 := by norm_num
      omega⟩ : Word15) = W := by
    apply Fin.ext
    simp only [Fin.val_mk]
    rw [hw14', hbits]
  rw [stepT_seal (⟨(0 : Fin 15).val + l14.length, by omega⟩ : Fin 15) qs r14 w14 hj14 b0, hseal]

/-! ## 六、清前缀 -/

/-- 从任意状态读 `15 - j` 个 `false`：补满当前块并封块，回到相位 `0`。 -/
theorem feed_clear_prefix (q : St) :
    (feed q (List.replicate (15 - q.1.val) false)).1 = 0 := by
  obtain ⟨j, qs, r, w⟩ := q
  set n : ℕ := 14 - j.val with hn_def
  have hjle : j.val ≤ 14 := by have := j.isLt; omega
  have h15 : 15 - j.val = n + 1 := by omega
  have hrep : List.replicate (n + 1) false = List.replicate n false ++ [false] :=
    List.replicate_succ'
  have hlen : (List.replicate n false).length = n := List.length_replicate
  obtain ⟨r', w', hfeed, hr', hw'⟩ :=
    feed_bits_phase j qs r w (List.replicate n false) (by rw [hlen]; omega)
  rw [h15, hrep, feed_append, hfeed, feed_cons, feed_nil]
  have hj14 : (⟨j.val + (List.replicate n false).length, by rw [hlen]; omega⟩ : Fin 15).val = 14 := by
    show j.val + (List.replicate n false).length = 14
    rw [hlen]
    omega
  rw [stepT_seal (⟨j.val + (List.replicate n false).length, by rw [hlen]; omega⟩ : Fin 15) qs r'
    w' hj14 false]

/-! ## 七、完整块、标签表与 20 块覆盖 -/

/-- 完整标签 `a` 的输入块：码字 `decode a` 的 15 位（先读高位）。 -/
def blockWord (a : Fin 2048) : List Bool := wordBits (decode a)

/-- 从相位 0 读入一个完整块：压入标签 `a`，残片变为旧 `q_9` 的 `dataBits`，回到相位 0。 -/
theorem feed_block (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof 0)) (a : Fin 2048) :
    feed (⟨0, qs, r, ⟨0, by norm_num⟩⟩ : St) (blockWord a) =
      (⟨0, push a qs, dataBits (qs ⟨9, by omega⟩), ⟨0, by norm_num⟩⟩ : St) := by
  have h := feed_wordBits qs r (decode a)
  rw [labelOf_decode] at h
  exact h

/-- 依次压入标签表 `L`（先 `L` 头，后 `L` 尾）。 -/
def pushAll (qs : Fin 10 → Fin 2048) : List (Fin 2048) → (Fin 10 → Fin 2048)
  | [] => qs
  | a :: L => pushAll (push a qs) L

/-- 压入标签表 `L` 后的残片（`[]` 时保留原残片；否则为最后一压前的 `q_9` 的 `dataBits`）。 -/
def resAfter (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof 0)) : List (Fin 2048) → Fin (2 ^ prof 0)
  | [] => r
  | a :: L => resAfter (push a qs) (dataBits (qs ⟨9, by omega⟩)) L

/-- 标签表对应的输入位（每块 15 位）。 -/
def blocksOf (L : List (Fin 2048)) : List Bool := L.flatMap blockWord

/-- 从相位 0 依次读入标签表 `L` 的全部块：队列为 `pushAll`，残片为 `resAfter`。 -/
theorem feed_blocks (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof 0)) (L : List (Fin 2048)) :
    feed (⟨0, qs, r, ⟨0, by norm_num⟩⟩ : St) (blocksOf L) =
      (⟨0, pushAll qs L, resAfter qs r L, ⟨0, by norm_num⟩⟩ : St) := by
  induction L generalizing qs r with
  | nil => rfl
  | cons a L ih =>
    rw [show blocksOf (a :: L) = blockWord a ++ blocksOf L from rfl, feed_append, feed_block]
    exact ih (push a qs) (dataBits (qs ⟨9, by omega⟩))

/-- 前 10 块后的队列：`q_0 = dataBits r`，其余为 0。 -/
def Q10 (r : Fin (2 ^ prof 0)) : Fin 10 → Fin 2048 :=
  fun i => if i.val = 0 then dataBits r else 0

/-- 前 10 个标签：九个 0，再 `dataBits r`。 -/
def firstLabels (r : Fin (2 ^ prof 0)) : List (Fin 2048) :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, dataBits r]

/-- 后 10 个标签：`qs 9, qs 8, …, qs 0`（先推最老）。 -/
def targetLabels (qs : Fin 10 → Fin 2048) : List (Fin 2048) :=
  [qs 9, qs 8, qs 7, qs 6, qs 5, qs 4, qs 3, qs 2, qs 1, qs 0]

/-- 推入前 10 个标签后队列为 `Q10 r`。 -/
theorem pushAll_firstLabels (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof 0)) :
    pushAll qs (firstLabels r) = Q10 r := by
  funext i
  fin_cases i <;> simp [pushAll, firstLabels, Q10, push]

/-- 推入后 10 个标签（`qs 9` 先、`qs 0` 后）后队列恰为 `qs`（覆盖任意旧队列）。 -/
theorem pushAll_targetLabels (Q : Fin 10 → Fin 2048) (qs : Fin 10 → Fin 2048) :
    pushAll Q (targetLabels qs) = qs := by
  funext i
  fin_cases i <;> simp [pushAll, targetLabels, push]

/-- 推入后 10 个标签后的残片为 `dataBits (Q 0)`。 -/
theorem resAfter_targetLabels (Q : Fin 10 → Fin 2048) (r : Fin (2 ^ prof 0))
    (qs : Fin 10 → Fin 2048) :
    resAfter Q r (targetLabels qs) = dataBits (Q 0) := by
  simp [resAfter, targetLabels, push]

/-- 从空前缀读入目标前缀位：得到相位 `j`、残片截到 `prof j` 位、前缀值 `w`。 -/
theorem feed_prefix (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof 0)) (j : Fin 15)
    (w : Fin (2 ^ (j : ℕ))) :
    feed (⟨0, qs, r, ⟨0, by norm_num⟩⟩ : St) (prefixBits j w) =
      (⟨j, qs, (⟨r.val % 2 ^ prof j, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ prof j)), w⟩ : St) := by
  have hlen : (prefixBits j w).length = j.val := prefixBits_length j w
  have hle : (0 : Fin 15).val + (prefixBits j w).length ≤ 14 := by
    rw [hlen]; have := j.isLt; omega
  obtain ⟨r', w', hfeed, hr', hw'⟩ :=
    feed_bits_phase (0 : Fin 15) qs r ⟨0, by norm_num⟩ (prefixBits j w) hle
  rw [hfeed]
  have hj : (⟨(0 : Fin 15).val + (prefixBits j w).length, by omega⟩ : Fin 15) = j := by
    apply Fin.ext
    show (0 : ℕ) + (prefixBits j w).length = j.val
    rw [hlen]; omega
  refine state_ext (hj := by
    show (0 : ℕ) + (prefixBits j w).length = j.val
    rw [hlen]; omega) (hqs := rfl) ?_ ?_
  · show r'.val = r.val % 2 ^ prof j
    rw [hr', show prof ⟨(0 : Fin 15).val + (prefixBits j w).length, by omega⟩ = prof j from
      congrArg prof hj]
  · show w'.val = w.val
    rw [hw', hlen, Nat.mul_zero, zero_add, bitsVal_prefixBits]

/-! ## 八、任意状态到任意目标状态 -/

/-- 任意状态可到任意目标状态：清前缀 → 20 块（9 个 0、`dataBits r*`、`qs* 9 … qs* 0`）→ 目标前缀。 -/
theorem feed_reach_target (q qt : St) : ∃ l : List Bool, feed q l = qt := by
  obtain ⟨j, qs, r, w⟩ := q
  obtain ⟨jt, qst, rt, wt⟩ := qt
  let rtBig : Fin (2 ^ prof 0) := ⟨rt.val, by
    have h := rt.isLt
    have hle : 2 ^ prof jt ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) (prof_le_eleven jt)
    have h20 : (2 : ℕ) ^ prof 0 = 2 ^ 11 := by rw [prof_zero]
    rw [h20]
    exact lt_of_lt_of_le h hle⟩
  let clear : List Bool := List.replicate (15 - j.val) false
  set qc : St := feed (⟨j, qs, r, w⟩ : St) clear with hqc_def
  obtain ⟨j', qs0, r0, w'⟩ := qc
  have hqc1 : (⟨j', qs0, r0, w'⟩ : St).1 = 0 := by
    rw [hqc_def]; exact feed_clear_prefix _
  have hj' : j' = 0 := hqc1
  subst hj'
  have hw' : w' = (⟨0, by norm_num⟩ : Fin (2 ^ ((0 : Fin 15) : ℕ))) := by
    apply Fin.ext
    have h : w'.val < 1 := by
      calc w'.val < 2 ^ ((0 : Fin 15) : ℕ) := w'.isLt
        _ = 1 := by norm_num
    show w'.val = 0
    omega
  subst hw'
  refine ⟨clear ++ (blocksOf (firstLabels rtBig ++ targetLabels qst) ++ prefixBits jt wt), ?_⟩
  rw [feed_append, feed_append, ← hqc_def]
  rw [show blocksOf (firstLabels rtBig ++ targetLabels qst) =
      blocksOf (firstLabels rtBig) ++ blocksOf (targetLabels qst) from by
    simp [blocksOf, List.flatMap_append]]
  rw [feed_append]
  have hA : feed (⟨0, qs0, r0, ⟨0, by norm_num⟩⟩ : St) (blocksOf (firstLabels rtBig)) =
      (⟨0, Q10 rtBig, resAfter qs0 r0 (firstLabels rtBig), ⟨0, by norm_num⟩⟩ : St) := by
    rw [feed_blocks, pushAll_firstLabels]
  rw [hA]
  have hB : feed (⟨0, Q10 rtBig, resAfter qs0 r0 (firstLabels rtBig), ⟨0, by norm_num⟩⟩ : St)
      (blocksOf (targetLabels qst)) = (⟨0, qst, rtBig, ⟨0, by norm_num⟩⟩ : St) := by
    rw [feed_blocks]
    have hpush : pushAll (Q10 rtBig) (targetLabels qst) = qst :=
      pushAll_targetLabels (Q10 rtBig) qst
    have hres : resAfter (Q10 rtBig) (resAfter qs0 r0 (firstLabels rtBig)) (targetLabels qst) =
        rtBig := by
      rw [resAfter_targetLabels]
      have h0 : Q10 rtBig 0 = dataBits rtBig := by simp [Q10]
      rw [h0]
      exact dataBits_invol rtBig
    rw [hpush, hres]
  rw [hB]
  rw [feed_prefix]
  refine state_ext (hj := rfl) (hqs := rfl) ?_ (by simp)
  show rtBig.val % 2 ^ prof jt = rt.val
  rw [show rtBig.val = rt.val from rfl, Nat.mod_eq_of_lt rt.isLt]

/-- **强连通**：126 位机（甲）的 `stepT0/stepT1` 在有向图上强连通。 -/
theorem tier_sc : QStronglyConnected stepT0 stepT1 := by
  intro q q'
  obtain ⟨l, hl⟩ := feed_reach_target q q'
  exact reach_of_feed q q' l hl


/-! ## 最终组装：乙表（`A = 49152 = 48·2^10`，`R = 3·2^124 < 2^126`，`score = 20083/160 = 251/2 + 3/160`） -/

open MathlibEnv.V6R21 (Machine)

/-- **最小 R 反例（条件组装）**：若乙表的平稳律已证，则存在 `R = 3·2^124`（族内最小 R）的
强连通、严格正平稳机，前 179 个滞后的一阶记忆和严格超过 `F(R) = 251/2`。 -/
theorem tier_minR_of_components (g : ℕ → St → ℚ)
    (hstat : QIsStationary stepT0 stepT1 piT)
    (hsc : QStronglyConnected stepT0 stepT1)
    (h1 : ∀ q : St, QU stepT0 stepT1 piT q = piT q * g 1 q)
    (hstep : ∀ m : ℕ, 1 ≤ m → ∀ q : St,
      QAdvance stepT0 stepT1 (fun p => piT p * g m p) q = piT q * g (m + 1) q)
    (hscore : (251 / 2 : ℚ) <
      ∑ i ∈ Finset.range 179, ∑ q : St, piT q * (g (i + 1) q) ^ 2) :
    ∃ R : ℕ, 2 ≤ R ∧ R = 3 * 2 ^ 124 ∧
      ∃ (G : Machine R) (π : Fin R → ℚ),
        G.StronglyConnected ∧ G.IsStationary π ∧ (∀ q, 0 < π q) ∧
        (251 / 2 : ℚ) < ∑ i ∈ Finset.range 179, G.lamM π (i + 1) := by
  refine ⟨3 * 2 ^ 124, by norm_num, rfl, toMachine eSt stepT0 stepT1, pushPi eSt piT,
    toMachine_stronglyConnected eSt stepT0 stepT1 hsc,
    toMachine_isStationary eSt stepT0 stepT1 piT (fun q => le_of_lt (piT_pos q)) piT_sum hstat,
    (fun q => piT_pos (eSt.symm q)), ?_⟩
  have hlam : ∀ m : ℕ, 1 ≤ m →
      (toMachine eSt stepT0 stepT1).lamM (pushPi eSt piT) m =
        ∑ q : St, piT q * (g m q) ^ 2 :=
    lamM_eq_of_readheadQ eSt stepT0 stepT1 piT g
      (fun q => ne_of_gt (piT_pos q)) h1 hstep
  calc (251 / 2 : ℚ) < ∑ i ∈ Finset.range 179, ∑ q : St, piT q * (g (i + 1) q) ^ 2 := hscore
    _ = ∑ i ∈ Finset.range 179,
          (toMachine eSt stepT0 stepT1).lamM (pushPi eSt piT) (i + 1) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact (hlam (i + 1) (by omega)).symm

/-- **最小 R 反例（无条件）**：`R = 3·2^124`（族内最小 R），强连通、严格正平稳，
前 179 项 `lamM` 和 `= 20083/160 = 251/2 + 3/160 > 251/2 = F(R)`。 -/
theorem tier_minR_counterexample :
    ∃ R : ℕ, 2 ≤ R ∧ R = 3 * 2 ^ 124 ∧
      ∃ (G : Machine R) (π : Fin R → ℚ),
        G.StronglyConnected ∧ G.IsStationary π ∧ (∀ q, 0 < π q) ∧
        (251 / 2 : ℚ) < ∑ i ∈ Finset.range 179, G.lamM π (i + 1) :=
  tier_minR_of_components g tier_stat tier_sc h1 hstep hscore_gt

/-- **最小 R 反例（精确形式）**：在 `R = 3·2^124` 上同时给出前 179 项精确和 `20083/160`、
`m > 166` 尾部为零、`lamM 166 > 0`（故 `166` 是最后非零滞后）。 -/
theorem tier_minR_exact :
    ∃ (G : Machine (3 * 2 ^ 124)) (π : Fin (3 * 2 ^ 124) → ℚ),
      G.StronglyConnected ∧ G.IsStationary π ∧ (∀ q, 0 < π q) ∧
      (∑ i ∈ Finset.range 179, G.lamM π (i + 1)) = 20083 / 160 ∧
      (∀ m : ℕ, 166 < m → G.lamM π m = 0) ∧
      0 < G.lamM π 166 := by
  refine ⟨toMachine eSt stepT0 stepT1, pushPi eSt piT,
    toMachine_stronglyConnected eSt stepT0 stepT1 tier_sc,
    toMachine_isStationary eSt stepT0 stepT1 piT (fun q => le_of_lt (piT_pos q)) piT_sum tier_stat,
    (fun q => piT_pos (eSt.symm q)), ?_, ?_, ?_⟩
  · exact tier_lamM_sum_eq
  · exact tier_lamM_zero_after_167
  · exact tier_lamM_166_pos

/-- 乙表 `R = 3·2^124` 的 `lamM` 精确定理（别名，前 179 项 = `20083/160`）。 -/
theorem tier_minR_lamM_sum_eq :
    (∑ i ∈ Finset.range 179, (toMachine eSt stepT0 stepT1).lamM (pushPi eSt piT) (i + 1))
      = 20083 / 160 :=
  tier_lamM_sum_eq

end MathlibEnv.V6R22.TierB
