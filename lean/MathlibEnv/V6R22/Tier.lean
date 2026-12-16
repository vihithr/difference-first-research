/-
# MathlibEnv.V6R22.Tier

R22 `tier` 组：**126 位在线反例（甲）**。

状态（相位 `j = 0..14`）：10 个完整标签 `q_0..q_9`（`q_0` 最新）+ 较老标签的
前 `t_j` 个信息位 + `j` 位前缀；`t = (11,11,11,8,7,7,5,4,3,2,1,1,0,0,0)`，
保留顺序为 `DATA = (15,14,13,12,11,10,9,7,6,5,3)`，第 `i` 个保留位存为
`r` 的第 `i` 位（`∑_{i<t} bit(DATA i)·2^i`）。状态数
`2^110 · ∑_j 2^(j+t_j) = 2^126`，平稳律每态质量 `2^(-110-j-t_j)/15`，
得分 `M_1 = 10·735/64 + 7 + (1/15)∑_j W_{t_j} = 3787/30 > 126 = F(2^126)`。

本文件只使用 `MathlibEnv.V6R22.Code15` 的 `labelOf/decode/coord/sum_fiber` 等公开接口。
全部定义与定理位于子命名空间 `MathlibEnv.V6R22.Tier`，避免与其它组的通用名冲突。
-/
import Mathlib
import MathlibEnv.V6R22.LagBridge
import MathlibEnv.V6R22.Code15

set_option linter.unusedSectionVars false

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R22.Tier

open MathlibEnv.V6R22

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
  | 0 => 11 | 1 => 11 | 2 => 11 | 3 => 8 | 4 => 7 | 5 => 7 | 6 => 5 | 7 => 4
  | 8 => 3 | 9 => 2 | 10 => 1 | 11 => 1 | _ => 0

@[simp] theorem prof_zero : prof 0 = 11 := rfl
@[simp] theorem prof_one : prof 1 = 11 := rfl
@[simp] theorem prof_two : prof 2 = 11 := rfl
@[simp] theorem prof_three : prof 3 = 8 := rfl
@[simp] theorem prof_four : prof 4 = 7 := rfl
@[simp] theorem prof_five : prof 5 = 7 := rfl
@[simp] theorem prof_six : prof 6 = 5 := rfl
@[simp] theorem prof_seven : prof 7 = 4 := rfl
@[simp] theorem prof_eight : prof 8 = 3 := rfl
@[simp] theorem prof_nine : prof 9 = 2 := rfl
@[simp] theorem prof_ten : prof 10 = 1 := rfl
@[simp] theorem prof_eleven : prof 11 = 1 := rfl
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

theorem card_St : Fintype.card St = 2 ^ 126 := by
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
  have hsum : (∑ j : Fin 15, (2 : ℕ) ^ (110 + (j : ℕ) + prof j)) = 2 ^ 126 := by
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
noncomputable def eSt : St ≃ Fin (2 ^ 126) := Fintype.equivFinOfCardEq card_St

open MathlibEnv.V6R21 (Machine)

/-- 组装：若提供平稳律、强连通、读头递推与前 179 项平方和 `>126`，即得 126 位反例。 -/
theorem tier126_of_components (g : ℕ → St → ℚ)
    (hstat : QIsStationary stepT0 stepT1 piT)
    (hsc : QStronglyConnected stepT0 stepT1)
    (h1 : ∀ q : St, QU stepT0 stepT1 piT q = piT q * g 1 q)
    (hstep : ∀ m : ℕ, 1 ≤ m → ∀ q : St,
      QAdvance stepT0 stepT1 (fun p => piT p * g m p) q = piT q * g (m + 1) q)
    (hscore : (126 : ℚ) <
      ∑ i ∈ Finset.range 179, ∑ q : St, piT q * (g (i + 1) q) ^ 2) :
    ∃ R : ℕ, 2 ≤ R ∧ R ≤ 2 ^ 126 ∧
      ∃ (G : Machine R) (π : Fin R → ℚ),
        G.StronglyConnected ∧ G.IsStationary π ∧ (∀ q, 0 < π q) ∧
        (126 : ℚ) < ∑ i ∈ Finset.range 179, G.lamM π (i + 1) := by
  refine ⟨2 ^ 126, by norm_num, le_rfl, toMachine eSt stepT0 stepT1, pushPi eSt piT,
    toMachine_stronglyConnected eSt stepT0 stepT1 hsc,
    toMachine_isStationary eSt stepT0 stepT1 piT (fun q => le_of_lt (piT_pos q)) piT_sum hstat,
    (fun q => piT_pos (eSt.symm q)), ?_⟩
  have hlam : ∀ m : ℕ, 1 ≤ m →
      (toMachine eSt stepT0 stepT1).lamM (pushPi eSt piT) m =
        ∑ q : St, piT q * (g m q) ^ 2 :=
    lamM_eq_of_readheadQ eSt stepT0 stepT1 piT g
      (fun q => ne_of_gt (piT_pos q)) h1 hstep
  calc (126 : ℚ) < ∑ i ∈ Finset.range 179, ∑ q : St, piT q * (g (i + 1) q) ^ 2 := hscore
    _ = ∑ i ∈ Finset.range 179,
          (toMachine eSt stepT0 stepT1).lamM (pushPi eSt piT) (i + 1) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      exact (hlam (i + 1) (by omega)).symm

end MathlibEnv.V6R22.Tier
