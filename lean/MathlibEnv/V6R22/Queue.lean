/-
# MathlibEnv.V6R22.Queue

R22（题书 22 号）P0 核心 `queue` 组：**202 位固定块机**的状态、转移、基数、平稳律与强连通。

* 15 位字 `Word15 := Fin (2^15)`（由 `Code15.lean` 提供）；
* 状态 `Queue := Fin 17 → Fin 2048`（下标 0 最新、16 最老），前缀
  `Prefix := Σ j : Fin 15, Fin (2^j.val)`（`j` 位前缀，位 `i` 是滞后 `i+1` 的符号，位 0 最新）；
* `step`：`j < 14` 时追加一位 `w' = 2w + b`；`j = 14` 时封块：`W = 2w + b`，
  新标签 `labelOf W` 压入队首（旧 `a i` 移到下标 `i+1`，旧最老 `a 16` 丢弃），前缀清空；
* `π(a,(j,w)) = 1 / (15 * 2048^17 * 2^j)`；
* 平稳律 `Q_stat`、强连通 `Q_sc`，以及供 `Profile.lean` 使用的 `step` 展开/前驱结构引理。

字面约定见 `plan_v6/runs/R22/INTERFACES.md` §3；本文件不使用占位证明或非安全特性。
-/
import Mathlib
import MathlibEnv.V6R22.LagBridge
import MathlibEnv.V6R22.Code15

set_option linter.unusedSectionVars false

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R22

/-! ## 一、位与指数辅助 -/

/-- `Bool` 的数值编码（`false ↦ 0`，`true ↦ 1`）。 -/
def bitNat (b : Bool) : ℕ := if b then 1 else 0

@[simp] theorem bitNat_false : bitNat false = 0 := rfl
@[simp] theorem bitNat_true : bitNat true = 1 := rfl

theorem bitNat_lt_two (b : Bool) : bitNat b < 2 := by cases b <;> simp [bitNat]
theorem bitNat_le_one (b : Bool) : bitNat b ≤ 1 := by cases b <;> simp [bitNat]

theorem two_mul_add_lt_pow_succ {n : ℕ} (w : Fin (2 ^ n)) (b : Bool) :
    2 * w.val + bitNat b < 2 ^ (n + 1) := by
  have hw := w.isLt
  have hb := bitNat_lt_two b
  rw [pow_succ]
  omega

/-! ## 二、状态类型与转移 -/

/-- 17 个已封存标签的队列；下标 0 最新，16 最老。 -/
abbrev Queue := Fin 17 → Fin 2048

/-- 未完成块的前缀：`j` 位，值 `w`（位 `i` 是滞后 `i+1` 的符号，位 0 最新）。 -/
abbrev Prefix := Σ j : Fin 15, Fin (2 ^ j.val)

/-- 状态 = 标签队列 × 前缀。 -/
abbrev Q := Queue × Prefix

/-- 状态总数 `2048^17 * (2^15 - 1)`。 -/
def R22 : ℕ := 2048 ^ 17 * 32767

/-- 空队列：全部标签为 0。 -/
def zeroQueue : Queue := fun _ => 0

/-- 队首压入新标签 `x`：新标签下标 0，旧 `a i` 移到 `i+1`，旧最老 `a 16` 丢弃。 -/
def shift (x : Fin 2048) (a : Queue) : Queue :=
  Fin.cons x (fun k : Fin 16 => a k.castSucc)

@[simp] theorem shift_apply_zero (x : Fin 2048) (a : Queue) : shift x a 0 = x :=
  Fin.cons_zero _ _

@[simp] theorem shift_apply_succ (x : Fin 2048) (a : Queue) (k : Fin 16) :
    shift x a k.succ = a k.castSucc :=
  Fin.cons_succ _ _ k

/-- 空前缀 `(0, 0)`。 -/
def emptyPrefix : Prefix := ⟨0, 0⟩

/-- 追加一位后的前缀（`j < 14`）：`(j, w) ↦ (j+1, 2w + b)`。第二个证明参数是 `j < 14`。 -/
def appendPrefix (j : Fin 15) (w : Fin (2 ^ j.val)) (b : Bool) (hj : j.val < 14) : Prefix :=
  ⟨⟨j.val + 1, by omega⟩,
    ⟨2 * w.val + bitNat b, two_mul_add_lt_pow_succ w b⟩⟩

/-- 封块时的 15 位字 `W = 2w + b`（`j = 14`，但定义对任意 `j : Fin 15` 都给出合法 `Word15`）。 -/
def sealWord (j : Fin 15) (w : Fin (2 ^ j.val)) (b : Bool) : Word15 :=
  ⟨2 * w.val + bitNat b, by
    have hw := w.isLt
    have hb := bitNat_lt_two b
    have hj : j.val ≤ 14 := by have := j.isLt; omega
    have hle : 2 ^ j.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by norm_num) hj
    have h2 : (2 : ℕ) ^ 15 = 2 ^ 14 * 2 := by norm_num
    omega⟩

/-- 一步转移。 -/
noncomputable def step (q : Q) (b : Bool) : Q :=
  if _h : q.2.1.val < 14 then
    (q.1, appendPrefix q.2.1 q.2.2 b _h)
  else
    (shift (labelOf (sealWord q.2.1 q.2.2 b)) q.1, emptyPrefix)

/-- 输入 `false` 的转移。 -/
noncomputable def step0 (q : Q) : Q := step q false

/-- 输入 `true` 的转移。 -/
noncomputable def step1 (q : Q) : Q := step q true

@[simp] theorem step0_unfold (q : Q) : step0 q = step q false := rfl
@[simp] theorem step1_unfold (q : Q) : step1 q = step q true := rfl

/-- 平稳权：`π(a,(j,w)) = 1 / (15 * 2048^17 * 2^j)`。 -/
def pi (q : Q) : ℚ := 1 / (15 * 2048 ^ 17 * 2 ^ q.2.1.val)

/-! ## 三、`step` 的展开引理 -/

/-- 前缀相等判据（值相等即相等）。 -/
theorem prefix_eq_iff {p q : Prefix} :
    p = q ↔ p.1 = q.1 ∧ p.2.val = q.2.val := by
  constructor
  · intro h
    subst h
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    cases p with
    | mk j w =>
      cases q with
      | mk j' w' =>
        simp only at h1 h2
        subst h1
        exact Sigma.ext rfl (heq_of_eq (Fin.ext h2))

/-- `appendPrefix` 的显式坐标。 -/
theorem appendPrefix_eq {j : Fin 15} {w : Fin (2 ^ j.val)} {b : Bool} (hj : j.val < 14) :
    appendPrefix j w b hj =
      (⟨⟨j.val + 1, by omega⟩, ⟨2 * w.val + bitNat b, two_mul_add_lt_pow_succ w b⟩⟩ : Prefix) := by
  apply prefix_eq_iff.mpr
  exact ⟨Fin.ext rfl, rfl⟩

theorem appendPrefix_first_val (j : Fin 15) (w : Fin (2 ^ j.val)) (b : Bool)
    (hj : j.val < 14) :
    (appendPrefix j w b hj).1.val = j.val + 1 := rfl

theorem appendPrefix_second_val (j : Fin 15) (w : Fin (2 ^ j.val)) (b : Bool)
    (hj : j.val < 14) :
    (appendPrefix j w b hj).2.val = 2 * w.val + bitNat b := rfl

/-- `step` 在 `j < 14` 时的展开（追加一位）。 -/
theorem step_normal {a : Queue} {j : Fin 15} {w : Fin (2 ^ j.val)}
    (hj : j.val < 14) (b : Bool) :
    step (a, ⟨j, w⟩) b = (a, appendPrefix j w b hj) := by
  unfold step
  rw [dif_pos hj]

/-- `step` 在 `j < 14` 时的展开（显式前缀坐标）。 -/
theorem step_normal_eq {a : Queue} {j : Fin 15} {w : Fin (2 ^ j.val)}
    (hj : j.val < 14) (b : Bool) :
    step (a, ⟨j, w⟩) b =
      (a, (⟨⟨j.val + 1, by omega⟩,
        ⟨2 * w.val + bitNat b, two_mul_add_lt_pow_succ w b⟩⟩ : Prefix)) := by
  rw [step_normal hj b, appendPrefix_eq hj]

/-- `step` 在 `j = 14`（用 `j.val = 14` 表述）时的展开（封块）。 -/
theorem step_seal {a : Queue} {j : Fin 15} {w : Fin (2 ^ j.val)}
    (hj : j.val = 14) (b : Bool) :
    step (a, ⟨j, w⟩) b = (shift (labelOf (sealWord j w b)) a, emptyPrefix) := by
  have hnot : ¬ (a, (⟨j, w⟩ : Prefix)).2.1.val < 14 := by
    show ¬ j.val < 14
    omega
  unfold step
  rw [dif_neg hnot]

/-- `step` 在 `j = 14` 时的展开（`(14, w)` 字面形式）。 -/
theorem step_seal_14 {a : Queue} {w : Fin (2 ^ (14 : Fin 15).val)} (b : Bool) :
    step (a, ⟨(14 : Fin 15), w⟩) b =
      (shift (labelOf (sealWord (14 : Fin 15) w b)) a, emptyPrefix) :=
  step_seal rfl b

/-- 封块时的字：`sealWord j w b` 的数值。 -/
theorem sealWord_val (j : Fin 15) (w : Fin (2 ^ j.val)) (b : Bool) :
    (sealWord j w b).val = 2 * w.val + bitNat b := rfl

/-- `j = 14` 时 `step` 的结果就是：队首压入纠错后的标签。 -/
theorem step_seal_prefix {a : Queue} {j : Fin 15} {w : Fin (2 ^ j.val)}
    (hj : j.val = 14) (b : Bool) :
    (step (a, ⟨j, w⟩) b).2 = emptyPrefix := by
  rw [step_seal hj b]

/-! ## 四、基数与状态数 -/

theorem card_Prefix : Fintype.card Prefix = 32767 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => 2 ^ j) 15]
  have h : (∑ j ∈ Finset.range 15, 2 ^ j) = 32767 := by
    norm_num [Finset.sum_range_succ]
  exact h

theorem card_Queue : Fintype.card Queue = 2048 ^ 17 := by
  rw [Fintype.card_fun]
  simp

theorem card_Q : Fintype.card Q = R22 := by
  rw [Fintype.card_prod, card_Queue, card_Prefix, R22]

theorem R22_eq : R22 = 2 ^ 187 * 32767 := by
  rw [R22, show (2048 : ℕ) = 2 ^ 11 by norm_num, ← pow_mul]

theorem R22_le : R22 ≤ 2 ^ 202 := by
  rw [R22_eq]
  calc 2 ^ 187 * 32767 ≤ 2 ^ 187 * 2 ^ 15 := by
        gcongr
        norm_num
    _ = 2 ^ 202 := by rw [← pow_add]

/-! ## 五、平稳权的正性与归一 -/

theorem pi_pos : ∀ q : Q, 0 < pi q := by
  intro q
  unfold pi
  positivity

theorem pi_nonneg (q : Q) : 0 ≤ pi q := le_of_lt (pi_pos q)

/-- 给定前缀长度 `j`，所有前缀的总权为 `1 / (15 * 2048^17)`。 -/
theorem sum_prefix_pi_layer (a : Queue) (j : Fin 15) :
    (∑ w : Fin (2 ^ j.val), pi (a, ⟨j, w⟩)) = 1 / (15 * 2048 ^ 17) := by
  have hconst : ∀ w : Fin (2 ^ j.val),
      pi (a, ⟨j, w⟩) = 1 / (15 * 2048 ^ 17 * 2 ^ j.val) := fun w => rfl
  rw [Finset.sum_congr rfl (fun w _ => hconst w)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcast : (((2 ^ j.val : ℕ)) : ℚ) = (2 : ℚ) ^ j.val := by push_cast; rfl
  rw [hcast]
  have h2 : (2 : ℚ) ^ j.val ≠ 0 := by positivity
  have h15 : (15 : ℚ) ≠ 0 := by norm_num
  have h2048 : (2048 : ℚ) ^ 17 ≠ 0 := by positivity
  field_simp

/-- 给定队列 `a`，所有前缀的总权为 `1 / 2048^17`。 -/
theorem sum_prefix_pi (a : Queue) :
    (∑ p : Prefix, pi (a, p)) = 1 / 2048 ^ 17 := by
  rw [Fintype.sum_sigma]
  rw [Finset.sum_congr rfl (fun j _ => sum_prefix_pi_layer a j)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h15 : (15 : ℚ) ≠ 0 := by norm_num
  have h2048 : (2048 : ℚ) ^ 17 ≠ 0 := by positivity
  field_simp
  norm_num

theorem pi_sum : (∑ q : Q, pi q) = 1 := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ a : Queue, (∑ p : Prefix, pi (a, p)) = 1 / 2048 ^ 17 := sum_prefix_pi
  rw [Finset.sum_congr rfl (fun a _ => h1 a)]
  rw [Finset.sum_const, Finset.card_univ, card_Queue, nsmul_eq_mul]
  have hcast : (((2048 ^ 17 : ℕ)) : ℚ) = (2048 : ℚ) ^ 17 := by push_cast; rfl
  rw [hcast]
  have h2048 : (2048 : ℚ) ^ 17 ≠ 0 := by positivity
  field_simp

/-- `Q` 与 `Fin R22` 的编号等价（供 `Witness.lean` 搬运到旧接口）。 -/
noncomputable def eQ : Q ≃ Fin R22 := Fintype.equivFinOfCardEq card_Q

/-! ## 六、除二与取模（`2w + b` 的反解） -/

theorem div_two_mul_add (w b : ℕ) (hb : b < 2) : (2 * w + b) / 2 = w := by
  rw [Nat.mul_add_div (by norm_num : 0 < 2), Nat.div_eq_of_lt hb]
  omega

theorem mod_two_mul_add (w b : ℕ) (hb : b < 2) : (2 * w + b) % 2 = b := by
  have h : 2 * w + b = b + 2 * w := by ring
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

/-! ## 七、正相位（`j > 0`）的唯一前驱 -/

/-- 正相位目标前缀 `(j, w)` 的唯一前驱前缀：`(j-1, w/2)`。 -/
def predPrefix (j : Fin 15) (w : Fin (2 ^ j.val)) : Prefix :=
  ⟨⟨j.val - 1, by have := j.isLt; omega⟩,
    ⟨w.val / 2, by
      have hw := w.isLt
      have hj : j.val < 15 := j.isLt
      rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
      rcases Nat.eq_zero_or_pos j.val with h0 | hpos
      · have h1 : 2 ^ j.val = 1 := by rw [h0]; norm_num
        have hw0 : w.val < 1 := lt_of_lt_of_eq hw h1
        have h2' : 2 ^ (j.val - 1) * 2 = 2 := by rw [h0]; norm_num
        exact lt_of_lt_of_le hw0 (by rw [h2']; norm_num)
      · have h2 : 2 ^ (j.val - 1) * 2 = 2 ^ j.val := by
          rw [← pow_succ, Nat.sub_add_cancel hpos]
        rw [h2]
        exact hw⟩⟩

theorem predPrefix_first_val (j : Fin 15) (w : Fin (2 ^ j.val)) :
    (predPrefix j w).1.val = j.val - 1 := rfl

theorem predPrefix_second_val (j : Fin 15) (w : Fin (2 ^ j.val)) :
    (predPrefix j w).2.val = w.val / 2 := rfl

/-- `j > 0` 目标的前驱判据：`step b p = (a, (j,w))` 当且仅当
`p = (a, (j-1, w/2))` 且最低位 `w % 2` 等于输入位 `b`。 -/
theorem step_eq_pred_iff {a : Queue} {j : Fin 15} {w : Fin (2 ^ j.val)}
    (hj : 0 < j.val) (b : Bool) (p : Q) :
    step p b = (a, ⟨j, w⟩) ↔
      p = (a, predPrefix j w) ∧ w.val % 2 = bitNat b := by
  constructor
  · intro h
    obtain ⟨a', j', w'⟩ := p
    by_cases hlt : j'.val < 14
    · rw [step_normal hlt b] at h
      have ha : a' = a := congrArg Prod.fst h
      have hp : appendPrefix j' w' b hlt = ⟨j, w⟩ := congrArg Prod.snd h
      have hfirst : j'.val + 1 = j.val := congrArg (fun p : Prefix => p.1.val) hp
      have hsecond : 2 * w'.val + bitNat b = w.val := congrArg (fun p : Prefix => p.2.val) hp
      have hj'eq : j'.val = j.val - 1 := by omega
      have hw'eq : w'.val = w.val / 2 := by
        rw [← hsecond]
        exact (div_two_mul_add w'.val (bitNat b) (bitNat_lt_two b)).symm
      have hbit : w.val % 2 = bitNat b := by
        rw [← hsecond]
        exact mod_two_mul_add w'.val (bitNat b) (bitNat_lt_two b)
      have hpeq : (⟨j', w'⟩ : Prefix) = predPrefix j w := by
        apply prefix_eq_iff.mpr
        exact ⟨Fin.ext hj'eq, hw'eq⟩
      exact ⟨by rw [ha, hpeq], hbit⟩
    · have hj'eq : j'.val = 14 := by have := j'.isLt; omega
      rw [step_seal hj'eq b] at h
      have hp : emptyPrefix = (⟨j, w⟩ : Prefix) := congrArg Prod.snd h
      have hv := congrArg (fun p : Prefix => p.1.val) hp
      simp [emptyPrefix] at hv
      omega
  · rintro ⟨rfl, hbit⟩
    have hlt : (predPrefix j w).1.val < 14 := by
      show j.val - 1 < 14
      have := j.isLt; omega
    rw [step_normal hlt b, appendPrefix_eq hlt]
    congr 1
    apply prefix_eq_iff.mpr
    constructor
    · apply Fin.ext
      show j.val - 1 + 1 = j.val
      omega
    · show 2 * (w.val / 2) + bitNat b = w.val
      rw [← hbit]
      exact Nat.div_add_mod w.val 2

/-- 正相位目标的分输入前驱和：
`∑ p, [step b p = q] · f p = [w % 2 = bit b] · f (a, (j-1, w/2))`。 -/
theorem sum_step_preimage_pos {a : Queue} {j : Fin 15} {w : Fin (2 ^ j.val)}
    (hj : 0 < j.val) (b : Bool) (f : Q → ℚ) :
    (∑ p : Q, if step p b = (a, ⟨j, w⟩) then f p else 0) =
      if w.val % 2 = bitNat b then f (a, predPrefix j w) else 0 := by
  by_cases hb : w.val % 2 = bitNat b
  · have hstep : step (a, predPrefix j w) b = (a, ⟨j, w⟩) :=
      (step_eq_pred_iff hj b _).2 ⟨rfl, hb⟩
    rw [Fintype.sum_eq_single (a, predPrefix j w)]
    · simp [hstep, hb]
    · intro p hp
      have hne : step p b ≠ (a, ⟨j, w⟩) := by
        intro h
        exact hp ((step_eq_pred_iff hj b p).1 h).1
      simp [hne]
  · have hne : ∀ p : Q, step p b ≠ (a, ⟨j, w⟩) := by
      intro p h
      exact hb ((step_eq_pred_iff hj b p).1 h).2
    simp [hb, hne]

/-- 正相位前驱的质量是目标质量的两倍。 -/
theorem pi_pred (a : Queue) (j : Fin 15) (w : Fin (2 ^ j.val)) (hj : 0 < j.val) :
    pi (a, predPrefix j w) = 2 * pi (a, ⟨j, w⟩) := by
  unfold pi
  have hpred : (predPrefix j w).1.val = j.val - 1 := rfl
  rw [hpred]
  have h2 : 2 * (2 : ℚ) ^ (j.val - 1) = (2 : ℚ) ^ j.val := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hj]
  have hd1 : (15 : ℚ) * 2048 ^ 17 * 2 ^ (j.val - 1) ≠ 0 := by positivity
  have hd2 : (15 : ℚ) * 2048 ^ 17 * 2 ^ j.val ≠ 0 := by positivity
  field_simp
  rw [← h2]
  ring

/-- 平稳性在正相位（`j > 0`）的推进等式。 -/
theorem advance_pos (a : Queue) (j : Fin 15) (w : Fin (2 ^ j.val)) (hj : 0 < j.val) :
    QAdvance step0 step1 pi (a, ⟨j, w⟩) = pi (a, ⟨j, w⟩) := by
  have hs0 : (∑ p : Q, if step0 p = (a, ⟨j, w⟩) then pi p else 0) =
      (∑ p : Q, if step p false = (a, ⟨j, w⟩) then pi p else 0) := rfl
  have hs1 : (∑ p : Q, if step1 p = (a, ⟨j, w⟩) then pi p else 0) =
      (∑ p : Q, if step p true = (a, ⟨j, w⟩) then pi p else 0) := rfl
  rw [QAdvance_unfold, hs0, hs1, sum_step_preimage_pos hj false pi,
    sum_step_preimage_pos hj true pi]
  rcases Nat.mod_two_eq_zero_or_one w.val with hpar | hpar
  · rw [hpar]
    simp only [bitNat_false, bitNat_true]
    norm_num
    rw [pi_pred a j w hj]
    ring
  · rw [hpar]
    simp only [bitNat_false, bitNat_true]
    norm_num
    rw [pi_pred a j w hj]
    ring

/-- 一般 `f` 在正相位处的 `QAdvance`：唯一前驱 `(a, (j-1, w/2))` 的一半。 -/
theorem QAdvance_pos_apply {a : Queue} {j : Fin 15} {w : Fin (2 ^ j.val)}
    (hj : 0 < j.val) (f : Q → ℚ) :
    QAdvance step0 step1 f (a, ⟨j, w⟩) = f (a, predPrefix j w) / 2 := by
  have hs0 : (∑ p : Q, if step0 p = (a, ⟨j, w⟩) then f p else 0) =
      (∑ p : Q, if step p false = (a, ⟨j, w⟩) then f p else 0) := rfl
  have hs1 : (∑ p : Q, if step1 p = (a, ⟨j, w⟩) then f p else 0) =
      (∑ p : Q, if step p true = (a, ⟨j, w⟩) then f p else 0) := rfl
  rw [QAdvance_unfold, hs0, hs1, sum_step_preimage_pos hj false f,
    sum_step_preimage_pos hj true f]
  rcases Nat.mod_two_eq_zero_or_one w.val with h | h
  · rw [h]; simp only [bitNat_false, bitNat_true]; norm_num
  · rw [h]; simp only [bitNat_false, bitNat_true]; norm_num

/-! ## 八、封块前驱（`j = 0`） -/

/-- `(w, i) ↦ 2w + i`：`Fin (2^14) × Fin 2 ≃ Word15`。 -/
def pairWordEquiv : Fin (2 ^ 14) × Fin 2 ≃ Word15 :=
  (finProdFinEquiv (m := 2 ^ 14) (n := 2)).trans
    (finCongr (by norm_num : 2 ^ 14 * 2 = 2 ^ 15))

theorem pairWordEquiv_apply (w : Fin (2 ^ 14)) (i : Fin 2) :
    (pairWordEquiv (w, i)).val = 2 * w.val + i.val := by
  simp [pairWordEquiv, finProdFinEquiv]
  omega

/-- 封块字 `sealWord 14 w false/true` 与 `pairWordEquiv` 的对应。 -/
theorem sealWord_14_false (w : Fin (2 ^ 14)) :
    sealWord (14 : Fin 15) w false = pairWordEquiv (w, 0) := by
  apply Fin.ext
  rw [sealWord_val, pairWordEquiv_apply]
  simp [bitNat]

theorem sealWord_14_true (w : Fin (2 ^ 14)) :
    sealWord (14 : Fin 15) w true = pairWordEquiv (w, 1) := by
  apply Fin.ext
  rw [sealWord_val, pairWordEquiv_apply]
  simp [bitNat]

/-- 队首压入与“拆出最老格”的对应：`shift x (snoc g z) = cons x g`（`z` 是被丢弃的最老标签）。 -/
theorem shift_snoc (x z : Fin 2048) (g : Fin 16 → Fin 2048) :
    shift x (Fin.snoc g z) = Fin.cons x g := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [shift]
  · intro k
    rw [shift_apply_succ, Fin.snoc_castSucc]
    rfl

/-- 队列上的求和按“最老格 + 前 16 格”拆分。 -/
theorem sum_queue_eq (F : Queue → ℚ) :
    (∑ a : Queue, F a) = ∑ z : Fin 2048, ∑ g : Fin 16 → Fin 2048, F (Fin.snoc g z) := by
  rw [← Fintype.sum_prod_type (f := fun p : Fin 2048 × (Fin 16 → Fin 2048) =>
    F (Fin.snoc p.2 p.1))]
  exact (Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin 17 => Fin 2048))
    (fun p : Fin 2048 × (Fin 16 → Fin 2048) => F (Fin.snoc p.2 p.1)) F (fun p => rfl)).symm

/-- 固定新标签 `x`，统计 `shift x a' = a` 的队列 `a'` 个数：若 `x = a 0` 则为 `2048`（最老格任意）。 -/
theorem sum_queue_shift_eq (x : Fin 2048) (a : Queue) (c : ℚ) :
    (∑ a' : Queue, if shift x a' = a then c else 0) =
      if x = a 0 then 2048 * c else 0 := by
  rw [sum_queue_eq]
  have hinner : ∀ z : Fin 2048,
      (∑ g : Fin 16 → Fin 2048, if shift x (Fin.snoc g z) = a then c else 0) =
        if x = a 0 then c else 0 := by
    intro z
    simp only [shift_snoc]
    by_cases hx : x = a 0
    · rw [if_pos hx]
      have hg : ∀ g : Fin 16 → Fin 2048, (Fin.cons x g = a) ↔ g = Fin.tail a := by
        intro g
        constructor
        · intro h
          funext k
          have hk := congrFun h k.succ
          exact hk
        · intro h
          rw [h, hx]
          exact Fin.cons_self_tail a
      rw [Fintype.sum_eq_single (Fin.tail a)]
      · have hcons : Fin.cons x (Fin.tail a) = a := by rw [hx]; exact Fin.cons_self_tail a
        simp [hcons]
      · intro g hg'
        have hne : Fin.cons x g ≠ a := fun h => hg' ((hg g).1 h)
        simp [hne]
    · rw [if_neg hx]
      have hne : ∀ g : Fin 16 → Fin 2048, Fin.cons x g ≠ a := by
        intro g h
        exact hx (by have h0 := congrFun h 0; simpa using h0)
      simp [hne]
  rw [Finset.sum_congr rfl (fun z _ => hinner z)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hx : x = a 0 <;> simp [hx]

/-- 15 位字的前 14 位（`W / 2`），即封块前一瞬的前缀值。 -/
def halfWord (W : Word15) : Fin (2 ^ 14) :=
  ⟨W.val / 2, by have := W.isLt; norm_num at this; omega⟩

theorem halfWord_val (W : Word15) : (halfWord W).val = W.val / 2 := rfl

theorem halfWord_pairWordEquiv (w : Fin (2 ^ 14)) (i : Fin 2) :
    halfWord (pairWordEquiv (w, i)) = w := by
  apply Fin.ext
  rw [halfWord_val, pairWordEquiv_apply]
  exact div_two_mul_add w.val i.val i.isLt

/-- 若 `W % 2 = bitNat b`，则 `W` 是前缀 `halfWord W` 追加 `b` 后封出的字。 -/
theorem sealWord_halfWord {W : Word15} {b : Bool} (hb : W.val % 2 = bitNat b) :
    sealWord (14 : Fin 15) (halfWord W) b = W := by
  apply Fin.ext
  rw [sealWord_val]
  show 2 * (W.val / 2) + bitNat b = W.val
  rw [← hb]
  exact Nat.div_add_mod W.val 2

/-- 一般 `f : Q → ℚ`：把 `b = false/true` 两支合并成对全部 `W : Word15` 的求和。 -/
theorem sum_seal_words_gen (a' a : Queue) (f : Q → ℚ) :
    (∑ w : Fin (2 ^ 14),
        if shift (labelOf (sealWord (14 : Fin 15) w false)) a' = a then
          f (a', ⟨(14 : Fin 15), w⟩) else 0) +
    (∑ w : Fin (2 ^ 14),
        if shift (labelOf (sealWord (14 : Fin 15) w true)) a' = a then
          f (a', ⟨(14 : Fin 15), w⟩) else 0)
      = ∑ W : Word15,
          if shift (labelOf W) a' = a then
            f (a', ⟨(14 : Fin 15), halfWord W⟩) else 0 := by
  rw [← Finset.sum_add_distrib]
  have h2 : ∀ w : Fin (2 ^ 14),
      (if shift (labelOf (sealWord (14 : Fin 15) w false)) a' = a then
          f (a', ⟨(14 : Fin 15), w⟩) else 0) +
      (if shift (labelOf (sealWord (14 : Fin 15) w true)) a' = a then
          f (a', ⟨(14 : Fin 15), w⟩) else 0) =
        ∑ i : Fin 2,
          if shift (labelOf (pairWordEquiv (w, i))) a' = a then
            f (a', ⟨(14 : Fin 15), w⟩) else 0 := by
    intro w
    rw [Fin.sum_univ_two]
    simp only [sealWord_14_false, sealWord_14_true]
  rw [Finset.sum_congr rfl (fun w _ => h2 w)]
  rw [← Fintype.sum_prod_type (f := fun p : Fin (2 ^ 14) × Fin 2 =>
    if shift (labelOf (pairWordEquiv p)) a' = a then
      f (a', ⟨(14 : Fin 15), p.1⟩) else 0)]
  refine Fintype.sum_equiv pairWordEquiv
    (fun p : Fin (2 ^ 14) × Fin 2 =>
      if shift (labelOf (pairWordEquiv p)) a' = a then
        f (a', ⟨(14 : Fin 15), p.1⟩) else 0)
    (fun W : Word15 =>
      if shift (labelOf W) a' = a then
        f (a', ⟨(14 : Fin 15), halfWord W⟩) else 0) ?_
  intro p
  obtain ⟨w, i⟩ := p
  rw [halfWord_pairWordEquiv w i]

/-- 常数 `1` 的换元形式（`sum_seal_words_gen` 的推论）。 -/
theorem sum_seal_words (a' a : Queue) :
    (∑ w : Fin (2 ^ 14),
        if shift (labelOf (sealWord (14 : Fin 15) w false)) a' = a then (1 : ℚ) else 0) +
    (∑ w : Fin (2 ^ 14),
        if shift (labelOf (sealWord (14 : Fin 15) w true)) a' = a then (1 : ℚ) else 0)
      = ∑ W : Word15, if shift (labelOf W) a' = a then (1 : ℚ) else 0 :=
  sum_seal_words_gen a' a (fun _ : Q => (1 : ℚ))

/-- 封块输入 `b` 的**一般**前驱和（对任意 `f : Q → ℚ`）。 -/
theorem sum_step_seal_gen (a : Queue) (b : Bool) (f : Q → ℚ) :
    (∑ p : Q, if step p b = (a, emptyPrefix) then f p else 0)
      = ∑ a' : Queue, ∑ w : Fin (2 ^ 14),
          if shift (labelOf (sealWord (14 : Fin 15) w b)) a' = a then
            f (a', ⟨(14 : Fin 15), w⟩) else 0 := by
  rw [Fintype.sum_prod_type]
  have hlayer : ∀ a' : Queue,
      (∑ p' : Prefix, if step (a', p') b = (a, emptyPrefix) then f (a', p') else 0)
        = ∑ w : Fin (2 ^ 14),
            if shift (labelOf (sealWord (14 : Fin 15) w b)) a' = a then
              f (a', ⟨(14 : Fin 15), w⟩) else 0 := by
    intro a'
    rw [Fintype.sum_sigma]
    rw [Fintype.sum_eq_single (14 : Fin 15)]
    · refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [step_seal_14 b]
      by_cases h : shift (labelOf (sealWord (14 : Fin 15) w b)) a' = a
      · have hst : (shift (labelOf (sealWord (14 : Fin 15) w b)) a', emptyPrefix) =
            (a, emptyPrefix) := by simp [h]
        simp [h, hst]
      · have hst : (shift (labelOf (sealWord (14 : Fin 15) w b)) a', emptyPrefix) ≠
            (a, emptyPrefix) := fun heq => h (congrArg Prod.fst heq)
        simp [h, hst]
    · intro j' hj'
      have hjlt : j'.val < 14 := by
        have := j'.isLt
        have hne : j'.val ≠ 14 := fun h => hj' (Fin.ext h)
        omega
      refine Finset.sum_eq_zero (fun w _ => ?_)
      have hne : step (a', ⟨j', w⟩) b ≠ (a, emptyPrefix) := by
        rw [step_normal hjlt b]
        intro h
        have hp : appendPrefix j' w b hjlt = emptyPrefix :=
          (Prod.mk.injEq _ _ _ _).mp h |>.2
        have hv := congrArg (fun p : Prefix => p.1.val) hp
        simp [appendPrefix, emptyPrefix] at hv
      simp [hne]
  rw [Finset.sum_congr rfl (fun a' _ => hlayer a')]

/-- 封块输入 `b` 的 `pi` 前驱和（`sum_step_seal_gen` 的常数特化）。 -/
theorem sum_step_seal (a : Queue) (b : Bool) :
    (∑ p : Q, if step p b = (a, emptyPrefix) then pi p else 0)
      = (1 / (15 * 2048 ^ 17 * 2 ^ 14)) *
        ∑ a' : Queue, ∑ w : Fin (2 ^ 14),
          if shift (labelOf (sealWord (14 : Fin 15) w b)) a' = a then (1 : ℚ) else 0 := by
  rw [sum_step_seal_gen a b pi, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a' _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  have hpi : pi (a', ⟨(14 : Fin 15), w⟩) = 1 / (15 * 2048 ^ 17 * 2 ^ 14) := rfl
  rw [hpi]
  split_ifs <;> ring

/-- 封块两支合用（一般 `f`）：换元成对全部 `W : Word15` 的求和。 -/
theorem sum_step_seal_add_gen (a : Queue) (f : Q → ℚ) :
    (∑ p : Q, if step p false = (a, emptyPrefix) then f p else 0) +
    (∑ p : Q, if step p true = (a, emptyPrefix) then f p else 0)
      = ∑ a' : Queue, ∑ W : Word15,
          if shift (labelOf W) a' = a then
            f (a', ⟨(14 : Fin 15), halfWord W⟩) else 0 := by
  rw [sum_step_seal_gen a false f, sum_step_seal_gen a true f, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a' _ => ?_)
  exact sum_seal_words_gen a' a f

/-- 一般 `f` 在空前缀处的 `QAdvance`：封块两支合并后的公式。 -/
theorem QAdvance_seal_apply (a : Queue) (f : Q → ℚ) :
    QAdvance step0 step1 f (a, emptyPrefix) =
      (1 / 2) * ∑ a' : Queue, ∑ W : Word15,
        if shift (labelOf W) a' = a then
          f (a', ⟨(14 : Fin 15), halfWord W⟩) else 0 := by
  have hs0 : (∑ p : Q, if step0 p = (a, emptyPrefix) then f p else 0) =
      (∑ p : Q, if step p false = (a, emptyPrefix) then f p else 0) := rfl
  have hs1 : (∑ p : Q, if step1 p = (a, emptyPrefix) then f p else 0) =
      (∑ p : Q, if step p true = (a, emptyPrefix) then f p else 0) := rfl
  rw [QAdvance_unfold, hs0, hs1, sum_step_seal_add_gen a f]
  ring

/-- 平稳性在空前缀（`j = 0`）的推进等式：封块前驱计数 `16 × 2048`，总流 `= 2π`。 -/
theorem advance_seal (a : Queue) :
    QAdvance step0 step1 pi (a, emptyPrefix) = pi (a, emptyPrefix) := by
  have hs0 : (∑ p : Q, if step0 p = (a, emptyPrefix) then pi p else 0) =
      (∑ p : Q, if step p false = (a, emptyPrefix) then pi p else 0) := rfl
  have hs1 : (∑ p : Q, if step1 p = (a, emptyPrefix) then pi p else 0) =
      (∑ p : Q, if step p true = (a, emptyPrefix) then pi p else 0) := rfl
  rw [QAdvance_unfold, hs0, hs1, sum_step_seal a false, sum_step_seal a true]
  set c : ℚ := 1 / (15 * 2048 ^ 17 * 2 ^ 14) with hc_def
  set A_f : ℚ := ∑ a' : Queue, ∑ w : Fin (2 ^ 14),
      if shift (labelOf (sealWord (14 : Fin 15) w false)) a' = a then (1 : ℚ) else 0 with hA_def
  set A_t : ℚ := ∑ a' : Queue, ∑ w : Fin (2 ^ 14),
      if shift (labelOf (sealWord (14 : Fin 15) w true)) a' = a then (1 : ℚ) else 0 with hA2_def
  have hA : A_f + A_t = 32768 := by
    rw [hA_def, hA2_def, ← Finset.sum_add_distrib]
    have h1 : ∀ a' : Queue,
        (∑ w : Fin (2 ^ 14),
            if shift (labelOf (sealWord (14 : Fin 15) w false)) a' = a then (1 : ℚ) else 0) +
        (∑ w : Fin (2 ^ 14),
            if shift (labelOf (sealWord (14 : Fin 15) w true)) a' = a then (1 : ℚ) else 0)
          = ∑ W : Word15, if shift (labelOf W) a' = a then (1 : ℚ) else 0 :=
      fun a' => sum_seal_words a' a
    rw [Finset.sum_congr rfl (fun a' _ => h1 a')]
    rw [Finset.sum_comm]
    have h2 : ∀ W : Word15,
        (∑ a' : Queue, if shift (labelOf W) a' = a then (1 : ℚ) else 0) =
          if labelOf W = a 0 then 2048 else 0 := by
      intro W
      have h := sum_queue_shift_eq (labelOf W) a 1
      rw [mul_one] at h
      exact h
    rw [Finset.sum_congr rfl (fun W _ => h2 W)]
    have h3 : (∑ W : Word15, if labelOf W = a 0 then (2048 : ℚ) else 0) =
        2048 * ∑ W : Word15, if labelOf W = a 0 then (1 : ℚ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun W _ => ?_)
      split_ifs <;> ring
    rw [h3, sum_fiber_one]
    norm_num
  have hc : c = pi (a, emptyPrefix) / (2 : ℚ) ^ 14 := by
    rw [hc_def]
    unfold pi
    have h0 : emptyPrefix.1.val = 0 := rfl
    rw [h0, pow_zero, mul_one]
    have h2 : (2 : ℚ) ^ 14 ≠ 0 := by positivity
    have h15 : (15 : ℚ) ≠ 0 := by norm_num
    have h2048 : (2048 : ℚ) ^ 17 ≠ 0 := by positivity
    field_simp
  have hring : (c * A_f + c * A_t) / 2 = c * (A_f + A_t) / 2 := by ring
  rw [hring, hA, hc]
  norm_num
  ring

/-! ## 九、输入词、前缀读数与强连通 -/

/-- 依次读入输入词后的状态。 -/
noncomputable def feed (q : Q) : List Bool → Q
  | [] => q
  | b :: l => feed (step q b) l

@[simp] theorem feed_nil (q : Q) : feed q [] = q := rfl

@[simp] theorem feed_cons (q : Q) (b : Bool) (l : List Bool) :
    feed q (b :: l) = feed (step q b) l := rfl

theorem feed_append (q : Q) (l₁ l₂ : List Bool) :
    feed q (l₁ ++ l₂) = feed (feed q l₁) l₂ := by
  induction l₁ generalizing q with
  | nil => simp
  | cons b l ih =>
    simp only [List.cons_append, feed_cons]
    exact ih (step q b)

/-- 读入一个词的可达性：`feed q l = q'` 蕴含 `q →* q'`（两个字母的边）。 -/
theorem reach_of_feed (q q' : Q) (l : List Bool) (h : feed q l = q') :
    Relation.ReflTransGen (fun a b => step0 a = b ∨ step1 a = b) q q' := by
  induction l generalizing q with
  | nil =>
    simp only [feed_nil] at h
    subst h
    exact Relation.ReflTransGen.refl
  | cons b l ih =>
    rw [feed_cons] at h
    have hstep : Relation.ReflTransGen (fun a b => step0 a = b ∨ step1 a = b) q (step q b) := by
      cases b
      · exact Relation.ReflTransGen.single (Or.inl rfl)
      · exact Relation.ReflTransGen.single (Or.inr rfl)
    exact hstep.trans (ih (step q b) h)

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

/-- 从任意前缀 `(j,w)` 读入 `l`（只要不满 15 位）：前缀长 `j+|l|`，值 `2^{|l|} w + bitsVal l`，队列不变。 -/
theorem feed_bits_phase (a : Queue) (l : List Bool) (j : Fin 15) (w : Fin (2 ^ j.val))
    (h : j.val + l.length ≤ 14) :
    feed (a, ⟨j, w⟩) l =
      (a, (⟨⟨j.val + l.length, by omega⟩,
        ⟨2 ^ l.length * w.val + bitsVal l, by
          have hw := w.isLt
          have hb := bitsVal_lt l
          have hpow : 2 ^ (j.val + l.length) = 2 ^ j.val * 2 ^ l.length :=
            pow_add 2 j.val l.length
          rw [hpow]
          calc 2 ^ l.length * w.val + bitsVal l
              < 2 ^ l.length * w.val + 2 ^ l.length := Nat.add_lt_add_left hb _
            _ = 2 ^ l.length * (w.val + 1) := by ring
            _ ≤ 2 ^ l.length * 2 ^ j.val :=
                Nat.mul_le_mul_left _ (by omega : w.val + 1 ≤ 2 ^ j.val)
            _ = 2 ^ j.val * 2 ^ l.length := by ring⟩⟩ : Prefix)) := by
  induction l generalizing j w with
  | nil =>
    simp only [List.length_nil, add_zero, pow_zero, one_mul, bitsVal, zero_add, feed_nil]
    apply Prod.ext
    · rfl
    · apply prefix_eq_iff.mpr
      exact ⟨Fin.ext rfl, rfl⟩
  | cons b l' ih =>
    have hlen1 : (b :: l').length = l'.length + 1 := rfl
    have hj : j.val < 14 := by
      have h' := h
      rw [hlen1] at h'
      omega
    rw [feed_cons, step_normal hj b, appendPrefix_eq hj]
    have hh : (⟨j.val + 1, by omega⟩ : Fin 15).val + l'.length ≤ 14 := by
      show j.val + 1 + l'.length ≤ 14
      have h' := h
      rw [hlen1] at h'
      omega
    have hrec := ih ⟨j.val + 1, by omega⟩
      ⟨2 * w.val + bitNat b, by
        show 2 * w.val + bitNat b < 2 ^ (j.val + 1)
        exact two_mul_add_lt_pow_succ w b⟩ hh
    rw [hrec]
    apply Prod.ext
    · rfl
    · apply prefix_eq_iff.mpr
      constructor
      · apply Fin.ext
        show (⟨j.val + 1, by omega⟩ : Fin 15).val + l'.length = j.val + (l'.length + 1)
        simp
        omega
      · show 2 ^ l'.length * (2 * w.val + bitNat b) + bitsVal l' =
          2 ^ (l'.length + 1) * w.val + bitsVal (b :: l')
        rw [show bitsVal (b :: l') = bitNat b * 2 ^ l'.length + bitsVal l' from rfl]
        rw [pow_succ]
        ring

/-! ### 二进制位展开 -/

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

/-- 把队列 `a` 的第 0..15 格换成 `a 1..16`，第 16 格设为 `z`：`shift x a' = a` 的队列参数化。 -/
def substQueue (a : Queue) (z : Fin 2048) : Queue :=
  Fin.snoc (fun k : Fin 16 => a k.succ) z

theorem shift_substQueue (x : Fin 2048) (a : Queue) (z : Fin 2048) :
    shift x (substQueue a z) = a ↔ x = a 0 := by
  have h : shift x (substQueue a z) = Fin.cons x (fun k : Fin 16 => a k.succ) := by
    rw [substQueue]
    exact shift_snoc x z (fun k : Fin 16 => a k.succ)
  rw [h]
  constructor
  · intro hx
    have h0 := congrFun hx 0
    simpa using h0
  · intro hx
    rw [hx]
    exact Fin.cons_self_tail a

/-- 队列纤维上的换元（一般 `f`）：`shift x a' = a` 的解由最老格 `z` 参数化。 -/
theorem sum_queue_shift_gen (x : Fin 2048) (a : Queue) (f : Queue → ℚ) :
    (∑ a' : Queue, if shift x a' = a then f a' else 0) =
      if x = a 0 then ∑ z : Fin 2048, f (substQueue a z) else 0 := by
  rw [sum_queue_eq]
  by_cases hx : x = a 0
  · rw [if_pos hx]
    simp only [shift_snoc]
    have hinner : ∀ z : Fin 2048,
        (∑ g : Fin 16 → Fin 2048, if Fin.cons x g = a then f (Fin.snoc g z) else 0) =
          f (substQueue a z) := by
      intro z
      rw [Fintype.sum_eq_single (Fin.tail a)]
      · have hcons : Fin.cons x (Fin.tail a) = a := by
          rw [hx]
          exact Fin.cons_self_tail a
        have htail : (Fin.tail a) = (fun k : Fin 16 => a k.succ) := by
          funext k
          rfl
        rw [hcons, htail]
        simp [substQueue]
      · intro g hg
        have hne : Fin.cons x g ≠ a := by
          intro h
          apply hg
          funext k
          have hk := congrFun h k.succ
          exact hk
        simp [hne]
    rw [Finset.sum_congr rfl (fun z _ => hinner z)]
  · rw [if_neg hx]
    have hne : ∀ a' : Queue, shift x a' ≠ a := by
      intro a' h
      exact hx (by have h0 := congrFun h 0; simpa using h0)
    simp [hne]

/-- `j` 位前缀 `w` 的输入位：从最高位到最低位（长度 `j`）。 -/
def prefixBits (j : Fin 15) (w : Fin (2 ^ j.val)) : List Bool :=
  List.ofFn (fun k : Fin j.val => decide ((w.val / 2 ^ (j.val - 1 - k.val)) % 2 = 1))

theorem prefixBits_length (j : Fin 15) (w : Fin (2 ^ j.val)) :
    (prefixBits j w).length = j.val := List.length_ofFn

theorem bitsVal_prefixBits (j : Fin 15) (w : Fin (2 ^ j.val)) :
    bitsVal (prefixBits j w) = w.val := by
  have h := bitsVal_ofFn_digits j.val w.val
  have hj : w.val % 2 ^ j.val = w.val := Nat.mod_eq_of_lt w.isLt
  rw [hj] at h
  exact h

/-- 封块步（用 `p.1.val = 14` 表述，不要求 `p` 显式写成 `(14,w)`）。 -/
theorem step_seal_prefix_val {a : Queue} {p : Prefix} (hp : p.1.val = 14) (b : Bool) :
    step (a, p) b = (shift (labelOf (sealWord p.1 p.2 b)) a, emptyPrefix) := by
  unfold step
  rw [dif_neg (by simp [hp])]

/-- 从空前缀读入长度 14 的词：得到某个满前缀（长度 14，值 `bitsVal l`），队列不变。 -/
theorem feed_14_bits (a : Queue) (l : List Bool) (hl : l.length = 14) :
    ∃ p : Prefix, p.1.val = 14 ∧ p.2.val = bitsVal l ∧ feed (a, emptyPrefix) l = (a, p) := by
  have h := feed_bits_phase a l 0 (0 : Fin (2 ^ (0 : Fin 15).val)) (by simp [hl])
  refine ⟨(⟨⟨0 + l.length, by omega⟩,
    ⟨2 ^ l.length * (0 : Fin (2 ^ (0 : Fin 15).val)).val + bitsVal l, by
      simpa [hl] using bitsVal_lt l⟩⟩ : Prefix), ?_, ?_, ?_⟩
  · show (0 + l.length) = 14
    omega
  · show 2 ^ l.length * (0 : Fin (2 ^ (0 : Fin 15).val)).val + bitsVal l = bitsVal l
    simp
  · refine h.trans ?_
    apply Prod.ext
    · rfl
    · apply prefix_eq_iff.mpr
      constructor
      · apply Fin.ext
        simp
      · rfl

/-- 从空前缀读入 `wordBits W`：恰好封一块，压入 `labelOf W` 并回到空前缀。 -/
theorem feed_wordBits (a : Queue) (W : Word15) :
    feed (a, emptyPrefix) (wordBits W) = (shift (labelOf W) a, emptyPrefix) := by
  let f : Fin 15 → Bool := fun k => decide ((W.val / 2 ^ (14 - k.val)) % 2 = 1)
  have hw : wordBits W = List.ofFn f := rfl
  set l14 : List Bool := List.ofFn (fun i : Fin 14 => f i.castSucc) with hl14_def
  set b0 : Bool := f (Fin.last 14) with hb0_def
  have hl14_len : l14.length = 14 := List.length_ofFn
  have hsplit : wordBits W = l14 ++ [b0] := by
    rw [hw, List.ofFn_succ', List.concat_eq_append]
  have hbits : 2 * bitsVal l14 + bitNat b0 = W.val := by
    rw [← bitsVal_append_single l14 b0, ← hsplit, bitsVal_wordBits]
  obtain ⟨p, hp1, hp2, hphase⟩ := feed_14_bits a l14 hl14_len
  rw [hsplit, feed_append, hphase, feed_cons, feed_nil]
  have hseal : sealWord p.1 p.2 b0 = W := by
    apply Fin.ext
    rw [sealWord_val, hp2]
    exact hbits
  rw [step_seal_prefix_val hp1 b0, hseal]

/-! ### 清空前缀与写入目标队列 -/

theorem bitsVal_replicate_false (n : ℕ) : bitsVal (List.replicate n false) = 0 := by
  induction n with
  | zero => simp [bitsVal]
  | succ n ih => rw [List.replicate_succ]; simp [bitsVal, ih]

/-- 从任意前缀 `(j,w)` 读入 `n` 个 `false`（`j+n ≤ 14`）：前缀值变为 `2^n w`。 -/
theorem feed_false_phase (a : Queue) (j : Fin 15) (w : Fin (2 ^ j.val)) (n : ℕ)
    (h : j.val + n ≤ 14) :
    ∃ p : Prefix, p.1.val = j.val + n ∧ p.2.val = 2 ^ n * w.val ∧
      feed (a, ⟨j, w⟩) (List.replicate n false) = (a, p) := by
  have hmain := feed_bits_phase a (List.replicate n false) j w (by
    rw [List.length_replicate]; exact h)
  refine ⟨(⟨⟨j.val + n, by omega⟩, ⟨2 ^ n * w.val, by
      have hw := w.isLt
      have hpow : 2 ^ (j.val + n) = 2 ^ j.val * 2 ^ n := pow_add 2 j.val n
      rw [hpow]
      calc 2 ^ n * w.val < 2 ^ n * 2 ^ j.val :=
            Nat.mul_lt_mul_of_pos_left hw (pow_pos (by norm_num) n)
        _ = 2 ^ j.val * 2 ^ n := by ring⟩⟩ : Prefix), ?_, ?_, ?_⟩
  · rfl
  · rfl
  · refine hmain.trans ?_
    apply Prod.ext
    · rfl
    · apply prefix_eq_iff.mpr
      constructor
      · apply Fin.ext
        simp [List.length_replicate]
      · show 2 ^ (List.replicate n false).length * w.val +
            bitsVal (List.replicate n false) = 2 ^ n * w.val
        rw [List.length_replicate, bitsVal_replicate_false]
        ring

/-- 任意状态补满当前块（读 `15 - j` 个 `false`）后前缀为空。 -/
theorem feed_clear_prefix (q : Q) :
    (feed q (List.replicate (15 - q.2.1.val) false)).2 = emptyPrefix := by
  obtain ⟨a, j, w⟩ := q
  set n : ℕ := 14 - j.val with hn_def
  have hjle : j.val ≤ 14 := by have := j.isLt; omega
  have h15 : 15 - j.val = n + 1 := by omega
  have hrep : List.replicate (n + 1) false = List.replicate n false ++ [false] :=
    List.replicate_succ'
  have hphase := feed_false_phase a j w n (by omega)
  obtain ⟨p, hp1, hp2, hfeed⟩ := hphase
  rw [h15, hrep, feed_append, hfeed, feed_cons, feed_nil]
  have hp14 : p.1.val = 14 := by rw [hp1]; omega
  rw [step_seal_prefix_val hp14 false]

/-- 目标队列 `t` 的最老到最新的输入块：`decode (t 16), decode (t 15), …, decode (t 0)`。 -/
def targetBlocksAux (t : Queue) : ℕ → List Bool
  | 0 => []
  | k + 1 => targetBlocksAux t k ++ wordBits (decode (t ⟨16 - k, by omega⟩))

/-- 读入 `k` 个目标块（从老到新）后的队列。 -/
def pushTargetAux (t : Queue) : ℕ → Queue → Queue
  | 0, a => a
  | k + 1, a => shift (t ⟨16 - k, by omega⟩) (pushTargetAux t k a)

theorem feed_targetBlocksAux (a t : Queue) (k : ℕ) (hk : k ≤ 17) :
    feed (a, emptyPrefix) (targetBlocksAux t k) = (pushTargetAux t k a, emptyPrefix) := by
  induction k with
  | zero => simp [targetBlocksAux, pushTargetAux]
  | succ k ih =>
    rw [show targetBlocksAux t (k + 1) =
        targetBlocksAux t k ++ wordBits (decode (t ⟨16 - k, by omega⟩)) from rfl]
    rw [feed_append, ih (by omega), feed_wordBits, labelOf_decode]
    rfl

theorem pushTargetAux_eq (t : Queue) (k : ℕ) (hk : k ≤ 17) (a : Queue) :
    pushTargetAux t k a = fun i : Fin 17 =>
      if h : i.val < k then t ⟨17 - k + i.val, by omega⟩
      else a ⟨i.val - k, by omega⟩ := by
  induction k with
  | zero =>
    funext i
    simp [pushTargetAux]
  | succ k ih =>
    have hk' : k ≤ 17 := by omega
    funext i
    rw [pushTargetAux, ih hk']
    refine Fin.cases ?_ ?_ i
    · rw [shift_apply_zero]
      have h0 : (↑((0 : Fin 17)) : ℕ) < k + 1 := by simp
      rw [dif_pos h0]
      congr 1
      apply Fin.ext
      simp only [Fin.val_mk]
      omega
    · intro j
      rw [shift_apply_succ]
      simp only [Fin.val_castSucc, Fin.val_succ]
      by_cases h : j.val < k
      · rw [dif_pos h]
        have h' : j.val + 1 < k + 1 := by omega
        rw [dif_pos h']
        congr 1
        apply Fin.ext
        simp only [Fin.val_mk]
        omega
      · rw [dif_neg h]
        have h' : ¬ j.val + 1 < k + 1 := by omega
        rw [dif_neg h']
        congr 1
        apply Fin.ext
        simp only [Fin.val_mk]
        omega

theorem pushTargetAux_seventeen (t : Queue) (a : Queue) :
    pushTargetAux t 17 a = t := by
  rw [pushTargetAux_eq t 17 (by norm_num) a]
  funext i
  have hi : i.val < 17 := i.isLt
  rw [dif_pos hi]
  congr 1
  apply Fin.ext
  simp

/-- 从任意队列、空前缀读入 17 个目标块：队列恰为 `t`。 -/
theorem feed_targetBlocks (a t : Queue) :
    feed (a, emptyPrefix) (targetBlocksAux t 17) = (t, emptyPrefix) := by
  rw [feed_targetBlocksAux a t 17 (by norm_num), pushTargetAux_seventeen]

/-- 从任意队列、空前缀读入目标前缀位：得到目标前缀（长度与值正确）。 -/
theorem feed_prefix (a : Queue) (j : Fin 15) (w : Fin (2 ^ j.val)) :
    ∃ p : Prefix, p.1 = j ∧ p.2.val = w.val ∧
      feed (a, emptyPrefix) (prefixBits j w) = (a, p) := by
  have h0val : ((0 : Fin (2 ^ (0 : Fin 15).val))).val = 0 := rfl
  have hmain := feed_bits_phase a (prefixBits j w) 0 (0 : Fin (2 ^ (0 : Fin 15).val)) (by
    rw [prefixBits_length]
    have := j.isLt
    omega)
  refine ⟨(⟨⟨0 + (prefixBits j w).length, by
      rw [prefixBits_length]
      have := j.isLt
      omega⟩,
    ⟨2 ^ (prefixBits j w).length * (0 : Fin (2 ^ (0 : Fin 15).val)).val +
      bitsVal (prefixBits j w), by
      show 2 ^ (prefixBits j w).length * (0 : Fin (2 ^ (0 : Fin 15).val)).val +
        bitsVal (prefixBits j w) < 2 ^ (0 + (prefixBits j w).length)
      rw [Nat.zero_add, prefixBits_length, h0val, mul_zero, zero_add, bitsVal_prefixBits]
      exact w.isLt⟩⟩ : Prefix), ?_, ?_, ?_⟩
  · apply Fin.ext
    show 0 + (prefixBits j w).length = j.val
    rw [prefixBits_length]
    omega
  · show 2 ^ (prefixBits j w).length * (0 : Fin (2 ^ (0 : Fin 15).val)).val +
      bitsVal (prefixBits j w) = w.val
    rw [prefixBits_length, bitsVal_prefixBits, h0val]
    ring
  · refine hmain.trans ?_
    apply Prod.ext
    · rfl
    · apply prefix_eq_iff.mpr
      exact ⟨Fin.ext rfl, rfl⟩

/-- 任意状态读某个词可达任意目标状态（先补满当前块，再写 17 个目标块，最后写目标前缀）。 -/
theorem feed_reach_target (q : Q) (t : Queue) (j : Fin 15) (w : Fin (2 ^ j.val)) :
    ∃ l : List Bool, feed q l = (t, ⟨j, w⟩) := by
  obtain ⟨a0, p0⟩ := q
  let clear : List Bool := List.replicate (15 - p0.1.val) false
  let qc : Q := feed (a0, p0) clear
  have hqc : qc.2 = emptyPrefix := by
    have h := feed_clear_prefix (a0, p0)
    simpa [clear, qc] using h
  have hqc_eq : qc = (qc.1, emptyPrefix) := by
    rw [← hqc]
  refine ⟨clear ++ (targetBlocksAux t 17 ++ prefixBits j w), ?_⟩
  rw [feed_append, feed_append]
  rw [show feed (a0, p0) clear = qc from rfl, hqc_eq, feed_targetBlocks]
  obtain ⟨p, hpj, hpw, hfeed⟩ := feed_prefix t j w
  rw [hfeed]
  apply Prod.ext
  · rfl
  · apply prefix_eq_iff.mpr
    exact ⟨hpj, hpw⟩

/-- **强连通**：`step0/step1` 的边在有向图上强连通。 -/
theorem Q_sc : QStronglyConnected step0 step1 := by
  intro q q'
  obtain ⟨l, hl⟩ := feed_reach_target q q'.1 q'.2.1 q'.2.2
  exact reach_of_feed q q' l hl

/-- **平稳性**：`π(a,(j,w)) = 1 / (15 * 2048^17 * 2^j)` 是 `step0/step1` 的平稳律。 -/
theorem Q_stat : QIsStationary step0 step1 pi := by
  intro q
  have hconv : (∑ p, pi p * (if step0 p = q then (1 : ℚ) else 0) +
      ∑ p, pi p * (if step1 p = q then (1 : ℚ) else 0)) / 2 = QAdvance step0 step1 pi q := by
    rw [QAdvance_unfold]
    have h0 : (∑ p, pi p * (if step0 p = q then (1 : ℚ) else 0)) =
        ∑ p, (if step0 p = q then pi p else 0) := by
      refine Finset.sum_congr rfl (fun p _ => ?_); split_ifs <;> ring
    have h1 : (∑ p, pi p * (if step1 p = q then (1 : ℚ) else 0)) =
        ∑ p, (if step1 p = q then pi p else 0) := by
      refine Finset.sum_congr rfl (fun p _ => ?_); split_ifs <;> ring
    rw [h0, h1]
  rw [hconv]
  obtain ⟨a, j, w⟩ := q
  by_cases hj : j.val = 0
  · have hw0 : w.val = 0 := by
      have h := w.isLt
      have h1 : 2 ^ j.val = 1 := by rw [hj]; norm_num
      have h2 : w.val < 1 := lt_of_lt_of_eq h h1
      omega
    have hq : (⟨j, w⟩ : Prefix) = emptyPrefix := by
      apply prefix_eq_iff.mpr
      exact ⟨Fin.ext hj, by simp [emptyPrefix, hw0]⟩
    rw [show (a, (⟨j, w⟩ : Prefix)) = (a, emptyPrefix) from by rw [hq]]
    exact advance_seal a
  · exact advance_pos a j w (Nat.pos_of_ne_zero hj)

end MathlibEnv.V6R22
