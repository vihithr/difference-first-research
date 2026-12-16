/-
# MathlibEnv.V6R22.Sync

R22 同步等待机（题书 §4）：在 202 位分块机上，若新标签解码后首坐标为 0，封存后进入等待，
下一位丢弃再开新块；否则直接开新块。等待时最新标签已入队，相应废位尚未到来。

本文件（子命名空间 `MathlibEnv.V6R22.Sync`，避免与 `Queue.lean` 顶层名冲突）交付：

* 状态 `QS := (SyncQueue × SyncPrefix) ⊕ SyncWait`、转移 `syncStep`、平稳权 `syncPi`；
* `Fintype`/基数 `card_QS`、平稳 `sync_stationary`；
* 已定位读头 `g`（前缀位 ±1、17 块各 15 坐标 ×7/8、未定位 = 0）与 `Located m q`、
  定位引理 `g_eq_prefix/g_eq_block_norm/g_eq_block_wait/g_eq_zero_*`、平移引理
  `g_append_shift/seal_block_preds_*/located_b2`；
* **已定位条件均值** `sync_loc_mean : Located m q → u (m - 1) q = syncPi q * g m q`
  （`u 0 = QU π`，`u (n+1) = QAdvance (u n)`）：已定位位置的真实条件均值就是 `g`；
* **704 词复位** `sync_reset : ∀ q, syncFeed q syncWord = qReset`（`qReset` = 队列全 `2047`、
  空前缀）：`proj_feed` + `beforeFlush_clean` 归零到空前缀，再由 `17` 个 `1^15` 块覆盖队列；
* **强连通** `sync_stronglyConnected : QStronglyConnected syncStep0 syncStep1`：
  任意 `p → qReset`（`sync_reset`），`qReset → q`（`qReset_reach`：
  `queueBlocks`/`writeWord`/`prefixBits`/`wordBits` 写入任意标签队列与前缀）。

**分数下界**（`sync_score_lower`）与真读头恒等式（`lamM m = ∑ π (u (m-1)/π)^2`）
由 `SyncScore.lean` 基于本文件的 `u`/`sync_loc_mean`/`QU`/`syncPi`/`eQS` 证明；
本文件不声明 `G/piS/sync_score_lower`，避免重名。

**注意（与初版设计不同）**：等待机的「已定位读头」`g` 并不是真实条件均值——被丢弃旧块的首坐标
决定其自身废位，从而使 `L_16(q)+29`、`L_16(q)+30` 等边界滞后出现非零真实条件均值；
故 `Λ(m) = ∑ π g_m^2` 不成立，真实 `Λ(m)` 在 `m > 286` 后仍非零。`g` 只用于下界，
证明走 `sync_loc_mean` + 逐点不等式，不依赖 `g` 的递推。详见 `runs/R22/sync/RESULT.md`。

字面约定见 `plan_v6/runs/R22/INTERFACES.md` §3.1/§4；本文件不使用占位证明或非安全特性。
-/
import Mathlib
import MathlibEnv.V6R22.Code15
import MathlibEnv.V6R22.LagBridge
import MathlibEnv.V6R22.SyncControl

set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R22.Sync

open MathlibEnv.V6R22

/-! ## 一、Code15 ↔ SyncControl 的桥 -/

/-- 等待判定：标签解码后首坐标（坐标 1，最老位）为 0 则封存后等待。 -/
def labelFirst (a : Fin 2048) : Bool := coord (decode a) 0

theorem ctlBitAt_eq_coord (W : Word15) (c : Fin 15) : ctlBitAt W.val c = coord W c := by
  unfold ctlBitAt
  rw [coord_eq_div_mod]

theorem ctlSyn_eq_syn (W : Word15) : ctlSyn W.val = syn W := by
  funext i
  rw [syn_apply]
  unfold ctlSyn
  apply Finset.sum_congr rfl
  intro c _
  rw [ctlBitAt_eq_coord W c]
  rfl

theorem ctlFirstCoord_eq_firstCoord (W : Word15) :
    ctlFirstCoord W.val = firstCoord W := by
  rw [ctlFirstCoord, firstCoord, ctlBitAt_eq_coord W 0, ctlSyn_eq_syn W]
  rfl

theorem labelFirst_labelOf (W : Word15) :
    labelFirst (labelOf W) = ctlFirstCoord W.val := by
  unfold labelFirst
  rw [coord_decode_labelOf_zero W, ctlFirstCoord_eq_firstCoord W]

theorem firstCoord_allOnes : firstCoord allOnes = true := by
  unfold firstCoord
  rw [coord_allOnes, syn_allOnes]
  have hne : (0 : Fin 4 → ZMod 2) ≠ colVec 0 := (colVec_ne_zero 0).symm
  simp [hne]

theorem labelFirst_allOnes : labelFirst (labelOf allOnes) = true := by
  rw [labelFirst_labelOf, allOnes, ctlFirstCoord_allOnes]

theorem labelFirst_flipLabel (a : Fin 2048) :
    labelFirst (flipLabel a) = !labelFirst a := by
  unfold labelFirst
  rw [coord_decode_flipLabel_zero]

/-! ## 二、状态类型与转移 -/

/-- `Bool` 的数值编码（`false ↦ 0`，`true ↦ 1`）。 -/
def bitNat (b : Bool) : ℕ := if b then 1 else 0

@[simp] theorem bitNat_false : bitNat false = 0 := rfl
@[simp] theorem bitNat_true : bitNat true = 1 := rfl

theorem bitNat_lt_two (b : Bool) : bitNat b < 2 := by cases b <;> simp

theorem two_mul_add_lt_pow_succ {n : ℕ} (w : Fin (2 ^ n)) (b : Bool) :
    2 * w.val + bitNat b < 2 ^ (n + 1) := by
  have hw := w.isLt
  have hb := bitNat_lt_two b
  rw [pow_succ]
  omega

/-- 17 个已封存标签的队列；下标 0 最新，16 最老。 -/
abbrev SyncQueue := Fin 17 → Fin 2048

/-- 未完成块的前缀：`j` 位，值 `w`（位 `i` 是滞后 `i+1` 的符号，位 0 最新）。 -/
abbrev SyncPrefix := Σ j : Fin 15, Fin (2 ^ j.val)

/-- 等待态：最新标签首坐标为 0 的队列（废位尚未到来）。 -/
abbrev SyncWait := {a : SyncQueue // labelFirst (a 0) = false}

/-- 等待机状态：普通态（队列 × 前缀）或等待态。 -/
abbrev QS := (SyncQueue × SyncPrefix) ⊕ SyncWait

/-- 队首压入新标签 `x`。 -/
def shift (x : Fin 2048) (a : SyncQueue) : SyncQueue :=
  Fin.cons x (fun k : Fin 16 => a k.castSucc)

@[simp] theorem shift_apply_zero (x : Fin 2048) (a : SyncQueue) : shift x a 0 = x :=
  Fin.cons_zero _ _

@[simp] theorem shift_apply_succ (x : Fin 2048) (a : SyncQueue) (k : Fin 16) :
    shift x a k.succ = a k.castSucc :=
  Fin.cons_succ _ _ k

/-- 空前缀 `(0, 0)`。 -/
def emptyPrefix : SyncPrefix := ⟨0, 0⟩

/-- 追加一位后的前缀（`j < 14`）。 -/
def appendPrefix (j : Fin 15) (w : Fin (2 ^ j.val)) (b : Bool) (hj : j.val < 14) : SyncPrefix :=
  ⟨⟨j.val + 1, by omega⟩, ⟨2 * w.val + bitNat b, two_mul_add_lt_pow_succ w b⟩⟩

/-- 封块时的 15 位字 `W = 2w + b`。 -/
def sealWord (j : Fin 15) (w : Fin (2 ^ j.val)) (b : Bool) : Word15 :=
  ⟨2 * w.val + bitNat b, by
    have hw := w.isLt
    have hb := bitNat_lt_two b
    have hj : j.val ≤ 14 := by have := j.isLt; omega
    have hle : 2 ^ j.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by norm_num) hj
    have h2 : (2 : ℕ) ^ 15 = 2 ^ 14 * 2 := by norm_num
    omega⟩

/-- 一步转移：普通态追加/封块（首坐标 0 则等待），等待态丢一位后回空前缀。 -/
noncomputable def syncStep (q : QS) (b : Bool) : QS :=
  match q with
  | .inl (a, p) =>
    if h : p.1.val < 14 then
      .inl (a, appendPrefix p.1 p.2 b h)
    else
      let a' := labelOf (sealWord p.1 p.2 b)
      let aNew := shift a' a
      if hf : labelFirst a' = true then .inl (aNew, emptyPrefix)
      else
        .inr ⟨aNew, by
          have hf' : labelFirst a' = false := by simpa using hf
          simpa [aNew] using hf'⟩
  | .inr w => .inl (w.1, emptyPrefix)

/-- 输入 `false` 的转移。 -/
noncomputable def syncStep0 (q : QS) : QS := syncStep q false

/-- 输入 `true` 的转移。 -/
noncomputable def syncStep1 (q : QS) : QS := syncStep q true

@[simp] theorem syncStep0_unfold (q : QS) : syncStep0 q = syncStep q false := rfl
@[simp] theorem syncStep1_unfold (q : QS) : syncStep1 q = syncStep q true := rfl

/-- 前缀相等判据。 -/
theorem prefix_eq_iff {p q : SyncPrefix} :
    p = q ↔ p.1 = q.1 ∧ p.2.val = q.2.val := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    cases p with
    | mk j w =>
      cases q with
      | mk j' w' =>
        simp only at h1 h2
        subst h1
        exact Sigma.ext rfl (heq_of_eq (Fin.ext h2))

theorem appendPrefix_eq {j : Fin 15} {w : Fin (2 ^ j.val)} {b : Bool} (hj : j.val < 14) :
    appendPrefix j w b hj =
      ⟨⟨j.val + 1, by omega⟩, ⟨2 * w.val + bitNat b, two_mul_add_lt_pow_succ w b⟩⟩ := rfl

theorem appendPrefix_first_val (j : Fin 15) (w : Fin (2 ^ j.val)) (b : Bool)
    (hj : j.val < 14) : (appendPrefix j w b hj).1.val = j.val + 1 := rfl

theorem appendPrefix_second_val (j : Fin 15) (w : Fin (2 ^ j.val)) (b : Bool)
    (hj : j.val < 14) : (appendPrefix j w b hj).2.val = 2 * w.val + bitNat b := rfl

theorem sealWord_val (j : Fin 15) (w : Fin (2 ^ j.val)) (b : Bool) :
    (sealWord j w b).val = 2 * w.val + bitNat b := rfl

theorem syncStep_normal {a : SyncQueue} {j : Fin 15} {w : Fin (2 ^ j.val)}
    (hj : j.val < 14) (b : Bool) :
    syncStep (.inl (a, ⟨j, w⟩)) b = .inl (a, appendPrefix j w b hj) := by
  simp [syncStep, hj]

theorem syncStep_normal_eq {a : SyncQueue} {j : Fin 15} {w : Fin (2 ^ j.val)}
    (hj : j.val < 14) (b : Bool) :
    syncStep (.inl (a, ⟨j, w⟩)) b =
      .inl (a, ⟨⟨j.val + 1, by omega⟩, ⟨2 * w.val + bitNat b, two_mul_add_lt_pow_succ w b⟩⟩) := by
  rw [syncStep_normal hj b, appendPrefix_eq hj]

theorem syncStep_seal_true {a : SyncQueue} {j : Fin 15} {w : Fin (2 ^ j.val)}
    (hj : j.val = 14) (b : Bool)
    (hf : labelFirst (labelOf (sealWord j w b)) = true) :
    syncStep (.inl (a, ⟨j, w⟩)) b =
      .inl (shift (labelOf (sealWord j w b)) a, emptyPrefix) := by
  have hnot : ¬ j.val < 14 := by omega
  simp [syncStep, hnot, hf]

theorem syncStep_seal_false {a : SyncQueue} {j : Fin 15} {w : Fin (2 ^ j.val)}
    (hj : j.val = 14) (b : Bool)
    (hf : labelFirst (labelOf (sealWord j w b)) = false) :
    syncStep (.inl (a, ⟨j, w⟩)) b =
      .inr ⟨shift (labelOf (sealWord j w b)) a,
        by rw [shift_apply_zero]; exact hf⟩ := by
  have hnot : ¬ j.val < 14 := by omega
  have hnt : ¬ labelFirst (labelOf (sealWord j w b)) = true := by rw [hf]; decide
  simp [syncStep, hnot, hnt]

theorem syncStep_wait (w : SyncWait) (b : Bool) :
    syncStep (.inr w) b = .inl (w.1, emptyPrefix) := rfl

/-- 封块目标前缀是空前缀（当且仅当坐标 1 的比特与 wait 标志相应）。 -/
theorem syncStep_seal_prefix {a : SyncQueue} {j : Fin 15} {w : Fin (2 ^ j.val)}
    (hj : j.val = 14) (b : Bool) (hf : labelFirst (labelOf (sealWord j w b)) = true) :
    (syncStep (.inl (a, ⟨j, w⟩)) b) =
      .inl (shift (labelOf (sealWord j w b)) a, emptyPrefix) :=
  syncStep_seal_true hj b hf

/-! ## 三、基数与状态数 -/

theorem card_SyncPrefix : Fintype.card SyncPrefix = 32767 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => 2 ^ j) 15]
  have h : (∑ j ∈ Finset.range 15, 2 ^ j) = 32767 := by
    norm_num [Finset.sum_range_succ]
  exact h

theorem card_SyncQueue : Fintype.card SyncQueue = 2048 ^ 17 := by
  rw [Fintype.card_fun]
  simp

/-- 首坐标为 0 / 1 的标签各占一半。 -/
def waitLabelEquiv : {a : Fin 2048 // labelFirst a = false} ≃
    {a : Fin 2048 // labelFirst a = true} where
  toFun x := ⟨flipLabel x.1, by
    have h := labelFirst_flipLabel x.1
    rw [x.2] at h
    simpa using h⟩
  invFun y := ⟨flipLabel y.1, by
    have h := labelFirst_flipLabel y.1
    rw [y.2] at h
    simpa using h⟩
  left_inv x := by apply Subtype.ext; exact flipLabel_invol x.1
  right_inv y := by apply Subtype.ext; exact flipLabel_invol y.1

theorem card_waitLabel : Fintype.card {a : Fin 2048 // labelFirst a = false} = 1024 := by
  have hcard : Fintype.card {a : Fin 2048 // labelFirst a = true} =
      Fintype.card {a : Fin 2048 // labelFirst a = false} :=
    (Fintype.card_congr waitLabelEquiv).symm
  let e : {a : Fin 2048 // labelFirst a = false} ⊕
      {a : Fin 2048 // labelFirst a = true} ≃ Fin 2048 :=
    { toFun := fun x => match x with
        | .inl y => y.1
        | .inr y => y.1
      invFun := fun a => if h : labelFirst a = false then .inl ⟨a, h⟩
        else .inr ⟨a, by
          have h' : labelFirst a ≠ false := h
          cases hb : labelFirst a <;> simp_all⟩
      left_inv := by
        rintro (⟨a, ha⟩ | ⟨a, ha⟩) <;> simp [ha]
      right_inv := by
        intro a
        by_cases h : labelFirst a = false <;> simp [h] }
  have hsum : Fintype.card {a : Fin 2048 // labelFirst a = false} +
      Fintype.card {a : Fin 2048 // labelFirst a = true} = 2048 := by
    rw [← Fintype.card_sum, Fintype.card_congr e, Fintype.card_fin]
  omega

/-- 等待队列 = （首坐标 0 的标签）×（其余 16 格）。 -/
def waitQueueEquiv : SyncWait ≃
    ({a : Fin 2048 // labelFirst a = false} × (Fin 16 → Fin 2048)) where
  toFun a := (⟨a.1 0, a.2⟩, fun i : Fin 16 => a.1 i.succ)
  invFun p := ⟨fun i => Fin.cases p.1.1 p.2 i, by
    have h := p.1.2
    simpa [Fin.cases_zero] using h⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by
    obtain ⟨⟨x, hx⟩, g⟩ := p
    apply Prod.ext
    · apply Subtype.ext; simp
    · funext k; simp

theorem card_SyncWait : Fintype.card SyncWait = 2048 ^ 16 * 1024 := by
  rw [Fintype.card_congr waitQueueEquiv, Fintype.card_prod, card_waitLabel,
    Fintype.card_fun]
  simp

/-- 等待机状态总数 `2048^17 * 32767 + 2048^16 * 1024`。 -/
def RS : ℕ := 2048 ^ 17 * 32767 + 2048 ^ 16 * 1024

theorem card_QS : Fintype.card QS = RS := by
  rw [Fintype.card_sum, Fintype.card_prod, card_SyncQueue, card_SyncPrefix,
    card_SyncWait, RS]

theorem RS_eq : RS = 2048 ^ 17 * 32767 + 2048 ^ 17 / 2 := by
  unfold RS
  have h : (2048 : ℕ) ^ 17 = 2 * (2048 ^ 16 * 1024) := by
    rw [show (17 : ℕ) = 16 + 1 from rfl, pow_succ]
    ring
  omega

theorem RS_eq_pow : RS = 2 ^ 186 * 65535 := by
  unfold RS
  have h1 : (2048 : ℕ) ^ 17 = 2 ^ 187 := by
    rw [show (2048 : ℕ) = 2 ^ 11 by norm_num, ← pow_mul]
  have h2 : (2048 : ℕ) ^ 16 * 1024 = 2 ^ 186 := by
    rw [show (2048 : ℕ) = 2 ^ 11 by norm_num, ← pow_mul]
    norm_num
  rw [h1, h2]
  norm_num

theorem RS_le : RS ≤ 2 ^ 202 := by
  rw [RS_eq_pow]
  calc 2 ^ 186 * 65535 ≤ 2 ^ 186 * 65536 := by gcongr <;> norm_num
    _ = 2 ^ 202 := by
        rw [show (65536 : ℕ) = 2 ^ 16 by norm_num, ← pow_add]

/-- 状态重编号 `QS ≃ Fin RS`。 -/
noncomputable def eQS : QS ≃ Fin RS := Fintype.equivFinOfCardEq card_QS

/-! ## 四、平稳权 -/

/-- 平稳权：普通态 `2/(31·2048^17·2^j)`，等待态 `2/(31·2048^17)`。 -/
def syncPi : QS → ℚ
  | .inl (_, p) => 2 / (31 * 2048 ^ 17 * 2 ^ p.1.val)
  | .inr _ => 2 / (31 * 2048 ^ 17)

theorem syncPi_pos : ∀ q : QS, 0 < syncPi q := by
  rintro (⟨a, p⟩ | w) <;> unfold syncPi <;> positivity

theorem syncPi_nonneg (q : QS) : 0 ≤ syncPi q := le_of_lt (syncPi_pos q)

theorem syncPi_ne_zero (q : QS) : syncPi q ≠ 0 := ne_of_gt (syncPi_pos q)

/-! ## 五、前缀、封块与求和辅助 -/

/-- 正相位目标前缀 `(j, w)` 的唯一前驱前缀：`(j-1, w/2)`。 -/
def predPrefix (j : Fin 15) (w : Fin (2 ^ j.val)) : SyncPrefix :=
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

/-- 15 位字的前 14 位（`W / 2`）。 -/
def halfWord (W : Word15) : Fin (2 ^ 14) :=
  ⟨W.val / 2, by have := W.isLt; norm_num at this; omega⟩

theorem halfWord_val (W : Word15) : (halfWord W).val = W.val / 2 := rfl

/-- `(w, i) ↦ 2w + i`：`Fin (2^14) × Fin 2 ≃ Word15`。 -/
def pairWordEquiv : Fin (2 ^ 14) × Fin 2 ≃ Word15 :=
  (finProdFinEquiv (m := 2 ^ 14) (n := 2)).trans
    (finCongr (by norm_num : 2 ^ 14 * 2 = 2 ^ 15))

theorem pairWordEquiv_apply (w : Fin (2 ^ 14)) (i : Fin 2) :
    (pairWordEquiv (w, i)).val = 2 * w.val + i.val := by
  simp [pairWordEquiv, finProdFinEquiv]
  omega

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

theorem halfWord_pairWordEquiv (w : Fin (2 ^ 14)) (i : Fin 2) :
    halfWord (pairWordEquiv (w, i)) = w := by
  apply Fin.ext
  rw [halfWord_val, pairWordEquiv_apply, Nat.mul_add_div (by norm_num : 0 < 2)]
  have hi : i.val / 2 = 0 := Nat.div_eq_of_lt i.isLt
  rw [hi, Nat.add_zero]

theorem sealWord_halfWord {W : Word15} {b : Bool} (hb : W.val % 2 = bitNat b) :
    sealWord (14 : Fin 15) (halfWord W) b = W := by
  apply Fin.ext
  rw [sealWord_val]
  show 2 * (W.val / 2) + bitNat b = W.val
  rw [← hb]
  exact Nat.div_add_mod W.val 2

/-- 队首压入与「拆出最老格」的对应。 -/
theorem shift_snoc (x z : Fin 2048) (g : Fin 16 → Fin 2048) :
    shift x (Fin.snoc g z) = Fin.cons x g := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [shift]
  · intro k
    rw [shift_apply_succ, Fin.snoc_castSucc]
    rfl

/-- 固定目标队列时，`shift x a' = a` 的前驱：`prevQueue a c = (a 1, …, a 16, c)`。 -/
def prevQueue (a : SyncQueue) (c : Fin 2048) : SyncQueue :=
  fun i => if h : i.val < 16 then a ⟨i.val + 1, by omega⟩ else c

theorem shift_prevQueue (a : SyncQueue) (c : Fin 2048) :
    shift (a 0) (prevQueue a c) = a := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [shift, prevQueue]
  · intro k
    have hk : k.val < 16 := k.isLt
    simp only [shift_apply_succ, prevQueue, Fin.val_castSucc, hk, dif_pos]
    congr 1

theorem snoc_tail_eq_prevQueue (a : SyncQueue) (z : Fin 2048) :
    Fin.snoc (Fin.tail a) z = prevQueue a z := by
  funext i
  by_cases hi : i.val < 16
  · rw [show i = (Fin.castLT i hi).castSucc from (Fin.castSucc_castLT i hi).symm,
      Fin.snoc_castSucc]
    simp [Fin.tail, prevQueue, hi]
    congr 1
  · have hlast : i = Fin.last 16 := Fin.ext (by
      have := i.isLt
      simp only [Fin.val_last]
      omega)
    rw [hlast, Fin.snoc_last, prevQueue]
    simp

/-- 队列上的求和按「最老格 + 前 16 格」拆分。 -/
theorem sum_queue_eq (F : SyncQueue → ℚ) :
    (∑ a : SyncQueue, F a) = ∑ z : Fin 2048, ∑ g : Fin 16 → Fin 2048, F (Fin.snoc g z) := by
  rw [← Fintype.sum_prod_type (f := fun p : Fin 2048 × (Fin 16 → Fin 2048) =>
    F (Fin.snoc p.2 p.1))]
  exact (Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin 17 => Fin 2048))
    (fun p : Fin 2048 × (Fin 16 → Fin 2048) => F (Fin.snoc p.2 p.1)) F (fun p => rfl)).symm

/-- 固定新标签 `x`，统计 `shift x a' = a` 的队列 `a'`：若 `x = a 0` 则为 `∑ c, F (prevQueue a c)`。 -/
theorem sum_queue_shift_eq (x : Fin 2048) (a : SyncQueue) (F : SyncQueue → ℚ) :
    (∑ a' : SyncQueue, if shift x a' = a then F a' else 0) =
      if x = a 0 then ∑ c : Fin 2048, F (prevQueue a c) else 0 := by
  rw [sum_queue_eq]
  have hinner : ∀ z : Fin 2048,
      (∑ g : Fin 16 → Fin 2048, if shift x (Fin.snoc g z) = a then F (Fin.snoc g z) else 0) =
        if x = a 0 then F (Fin.snoc (Fin.tail a) z) else 0 := by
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
  by_cases hx : x = a 0
  · simp only [if_pos hx]
    exact Finset.sum_congr rfl (fun z _ => by rw [snoc_tail_eq_prevQueue])
  · simp only [if_neg hx, Finset.sum_const_zero]

/-- 封块两支合并（一般 `F`）：`∑_w [b=0] + ∑_w [b=1]` 换成对全部 `W : Word15` 求和。 -/
theorem sum_seal_words_gen' (x : SyncQueue) (a : SyncQueue) (F : Fin (2 ^ 14) → ℚ) :
    (∑ w : Fin (2 ^ 14),
        if shift (labelOf (sealWord (14 : Fin 15) w false)) x = a then F w else 0) +
    (∑ w : Fin (2 ^ 14),
        if shift (labelOf (sealWord (14 : Fin 15) w true)) x = a then F w else 0)
      = ∑ W : Word15,
          if shift (labelOf W) x = a then F (halfWord W) else 0 := by
  rw [← Finset.sum_add_distrib]
  have h2 : ∀ w : Fin (2 ^ 14),
      (if shift (labelOf (sealWord (14 : Fin 15) w false)) x = a then F w else 0) +
      (if shift (labelOf (sealWord (14 : Fin 15) w true)) x = a then F w else 0) =
        ∑ i : Fin 2,
          if shift (labelOf (pairWordEquiv (w, i))) x = a then F w else 0 := by
    intro w
    rw [Fin.sum_univ_two]
    simp only [sealWord_14_false, sealWord_14_true]
  rw [Finset.sum_congr rfl (fun w _ => h2 w)]
  rw [← Fintype.sum_prod_type (f := fun p : Fin (2 ^ 14) × Fin 2 =>
    if shift (labelOf (pairWordEquiv p)) x = a then F p.1 else 0)]
  refine Fintype.sum_equiv pairWordEquiv
    (fun p : Fin (2 ^ 14) × Fin 2 =>
      if shift (labelOf (pairWordEquiv p)) x = a then F p.1 else 0)
    (fun W : Word15 =>
      if shift (labelOf W) x = a then F (halfWord W) else 0) ?_
  intro p
  obtain ⟨w, i⟩ := p
  rw [halfWord_pairWordEquiv w i]

/-- 坐标 15（0-based `14`，最低位）的符号：`W % 2 = 1 ↦ 1`，否则 `-1`。 -/
theorem signCoord_fourteen (W : Word15) :
    signCoord W 14 = if W.val % 2 = 1 then (1 : ℚ) else -1 := by
  unfold signCoord coord
  change (if W.val.testBit 0 then (1 : ℚ) else -1) = _
  rw [Nat.testBit_zero]
  by_cases h2 : W.val % 2 = 1 <;> simp [h2]

/-- 封块两支带符号合并：`b=1` 减 `b=0`，符号为坐标 15 的符号。 -/
theorem sum_seal_words_signed' (x : SyncQueue) (a : SyncQueue) (F : Fin (2 ^ 14) → ℚ) :
    (∑ w : Fin (2 ^ 14),
        if shift (labelOf (sealWord (14 : Fin 15) w true)) x = a then F w else 0) -
    (∑ w : Fin (2 ^ 14),
        if shift (labelOf (sealWord (14 : Fin 15) w false)) x = a then F w else 0)
      = ∑ W : Word15,
          if shift (labelOf W) x = a then signCoord W 14 * F (halfWord W) else 0 := by
  have hstep : ∀ w : Fin (2 ^ 14),
      (if shift (labelOf (sealWord (14 : Fin 15) w true)) x = a then F w else 0) -
      (if shift (labelOf (sealWord (14 : Fin 15) w false)) x = a then F w else 0)
      = ∑ i : Fin 2,
          if shift (labelOf (pairWordEquiv (w, i))) x = a then
            (if i = 1 then F w else -F w) else 0 := by
    intro w
    rw [Fin.sum_univ_two]
    have ht : shift (labelOf (sealWord (14 : Fin 15) w true)) x =
        shift (labelOf (pairWordEquiv (w, 1))) x := by rw [sealWord_14_true]
    have hf : shift (labelOf (sealWord (14 : Fin 15) w false)) x =
        shift (labelOf (pairWordEquiv (w, 0))) x := by rw [sealWord_14_false]
    rw [ht, hf]
    have h01 : ((0 : Fin 2) = 1) = False := by decide
    have h11 : ((1 : Fin 2) = 1) = True := by decide
    simp only [h01, h11, if_false, if_true]
    by_cases h1 : shift (labelOf (pairWordEquiv (w, 1))) x = a <;>
      by_cases h0 : shift (labelOf (pairWordEquiv (w, 0))) x = a <;>
      simp [h1, h0] <;> ring
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun w _ => hstep w)]
  rw [← Fintype.sum_prod_type (f := fun p : Fin (2 ^ 14) × Fin 2 =>
    if shift (labelOf (pairWordEquiv p)) x = a then
      (if p.2 = 1 then F p.1 else -F p.1) else 0)]
  refine Fintype.sum_equiv pairWordEquiv
    (fun p : Fin (2 ^ 14) × Fin 2 =>
      if shift (labelOf (pairWordEquiv p)) x = a then
        (if p.2 = 1 then F p.1 else -F p.1) else 0)
    (fun W : Word15 =>
      if shift (labelOf W) x = a then signCoord W 14 * F (halfWord W) else 0) ?_
  intro p
  obtain ⟨w, i⟩ := p
  rw [halfWord_pairWordEquiv w i, signCoord_fourteen, pairWordEquiv_apply]
  by_cases hs : shift (labelOf (pairWordEquiv (w, i))) x = a
  · rw [if_pos hs, if_pos hs]
    have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
    rcases hi with h | h
    · have hi0 : i = 0 := Fin.ext h
      subst hi0
      simp
    · have hi1 : i = 1 := Fin.ext h
      subst hi1
      norm_num
  · rw [if_neg hs, if_neg hs]

theorem div_two_mul_add (w b : ℕ) (hb : b < 2) : (2 * w + b) / 2 = w := by
  rw [Nat.mul_add_div (by norm_num : 0 < 2), Nat.div_eq_of_lt hb, Nat.add_zero]

theorem mod_two_mul_add (w b : ℕ) (hb : b < 2) : (2 * w + b) % 2 = b := by
  have h : 2 * w + b = b + 2 * w := by ring
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

/-- 正相位目标的前驱判据。 -/
theorem syncStep_eq_pred_iff {a : SyncQueue} {j : Fin 15} {w : Fin (2 ^ j.val)}
    (hj : 0 < j.val) (b : Bool) (p : QS) :
    syncStep p b = .inl (a, ⟨j, w⟩) ↔
      p = .inl (a, predPrefix j w) ∧ w.val % 2 = bitNat b := by
  constructor
  · intro h
    rcases p with ⟨a', p'⟩ | ⟨a', h'⟩
    · obtain ⟨j', w'⟩ := p'
      by_cases hlt : j'.val < 14
      · rw [syncStep_normal_eq hlt b] at h
        have hpair := Sum.inl.inj h
        have ha : a' = a := congrArg Prod.fst hpair
        have hp : (⟨⟨j'.val + 1, _⟩, ⟨2 * w'.val + bitNat b, _⟩⟩ : SyncPrefix) = ⟨j, w⟩ :=
          congrArg Prod.snd hpair
        have h1 : j'.val + 1 = j.val := congrArg (fun p : SyncPrefix => p.1.val) hp
        have h2 : 2 * w'.val + bitNat b = w.val :=
          congrArg (fun p : SyncPrefix => p.2.val) hp
        have hj'eq : j'.val = j.val - 1 := by omega
        have hw'eq : w'.val = w.val / 2 := by
          rw [← h2]
          exact (div_two_mul_add w'.val (bitNat b) (bitNat_lt_two b)).symm
        have hbit : w.val % 2 = bitNat b := by
          rw [← h2]
          exact mod_two_mul_add w'.val (bitNat b) (bitNat_lt_two b)
        have hpeq : (⟨j', w'⟩ : SyncPrefix) = predPrefix j w := by
          apply prefix_eq_iff.mpr
          exact ⟨Fin.ext hj'eq, hw'eq⟩
        exact ⟨by rw [ha, hpeq], hbit⟩
      · have hj'eq : j'.val = 14 := by have := j'.isLt; omega
        by_cases hf : labelFirst (labelOf (sealWord j' w' b)) = true
        · rw [syncStep_seal_true hj'eq b hf] at h
          have hp : emptyPrefix = (⟨j, w⟩ : SyncPrefix) :=
            congrArg Prod.snd (Sum.inl.inj h)
          have hv := congrArg (fun p : SyncPrefix => p.1.val) hp
          simp [emptyPrefix] at hv
          omega
        · have hf' : labelFirst (labelOf (sealWord j' w' b)) = false := by simpa using hf
          rw [syncStep_seal_false hj'eq b hf'] at h
          simp at h
    · rw [syncStep_wait] at h
      have hp : emptyPrefix = (⟨j, w⟩ : SyncPrefix) := congrArg Prod.snd (Sum.inl.inj h)
      have hv := congrArg (fun p : SyncPrefix => p.1.val) hp
      simp [emptyPrefix] at hv
      omega
  · rintro ⟨rfl, hbit⟩
    have hlt : (predPrefix j w).1.val < 14 := by
      show j.val - 1 < 14
      have := j.isLt
      omega
    rw [syncStep_normal_eq hlt b]
    simp only [Sum.inl.injEq, Prod.mk.injEq, true_and]
    apply prefix_eq_iff.mpr
    constructor
    · apply Fin.ext
      show j.val - 1 + 1 = j.val
      omega
    · show 2 * (w.val / 2) + bitNat b = w.val
      rw [← hbit]
      exact Nat.div_add_mod w.val 2

/-- 正相位目标的分输入前驱和。 -/
theorem sum_preimage_normal_pos {a : SyncQueue} {j : Fin 15} {w : Fin (2 ^ j.val)}
    (hj : 0 < j.val) (b : Bool) (f : QS → ℚ) :
    (∑ p : QS, if syncStep p b = .inl (a, ⟨j, w⟩) then f p else 0) =
      if w.val % 2 = bitNat b then f (.inl (a, predPrefix j w)) else 0 := by
  by_cases hb : w.val % 2 = bitNat b
  · have hstep : syncStep (.inl (a, predPrefix j w)) b = .inl (a, ⟨j, w⟩) :=
      (syncStep_eq_pred_iff hj b _).2 ⟨rfl, hb⟩
    rw [Fintype.sum_eq_single (.inl (a, predPrefix j w))]
    · simp [hstep, hb]
    · intro p hp
      have hne : syncStep p b ≠ .inl (a, ⟨j, w⟩) := by
        intro h
        exact hp ((syncStep_eq_pred_iff hj b p).1 h).1
      simp [hne]
  · have hne : ∀ p : QS, syncStep p b ≠ .inl (a, ⟨j, w⟩) := by
      intro p h
      exact hb ((syncStep_eq_pred_iff hj b p).1 h).2
    simp [hb, hne]

/-! ## 六、封块前驱求和 -/

/-- 封块到「普通空前缀」目标（首坐标 1）的普通态前驱（固定输入位 `b`）。 -/
theorem sum_normal_seal_true_b (a : SyncQueue) (ha : labelFirst (a 0) = true)
    (b : Bool) (f : QS → ℚ) :
    (∑ p : SyncQueue × SyncPrefix,
        if syncStep (.inl p) b = .inl (a, emptyPrefix) then f (.inl p) else 0) =
      ∑ a' : SyncQueue, ∑ w : Fin (2 ^ 14),
        if shift (labelOf (sealWord (14 : Fin 15) w b)) a' = a then
          f (.inl (a', ⟨(14 : Fin 15), w⟩)) else 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a' _ => ?_)
  rw [Fintype.sum_sigma]
  rw [Fintype.sum_eq_single (14 : Fin 15)]
  · refine Finset.sum_congr rfl (fun w _ => ?_)
    by_cases hshift : shift (labelOf (sealWord (14 : Fin 15) w b)) a' = a
    · have hlabel : labelFirst (labelOf (sealWord (14 : Fin 15) w b)) = true := by
        have h0 := congrFun hshift 0
        rw [shift_apply_zero] at h0
        rw [h0]
        exact ha
      rw [syncStep_seal_true rfl b hlabel]
      simp [hshift]
    · have hnot : syncStep (.inl (a', ⟨(14 : Fin 15), w⟩)) b ≠ .inl (a, emptyPrefix) := by
        intro h
        by_cases hf : labelFirst (labelOf (sealWord (14 : Fin 15) w b)) = true
        · rw [syncStep_seal_true rfl b hf] at h
          exact hshift (congrArg Prod.fst (Sum.inl.inj h))
        · have hf' : labelFirst (labelOf (sealWord (14 : Fin 15) w b)) = false := by
            simpa using hf
          rw [syncStep_seal_false rfl b hf'] at h
          simp at h
      simp [hshift, hnot]
  · intro j' hj'
    have hjlt : j'.val < 14 := by
      have := j'.isLt
      have hne : j'.val ≠ 14 := fun h => hj' (Fin.ext h)
      omega
    refine Finset.sum_eq_zero (fun w _ => ?_)
    have hne : syncStep (.inl (a', ⟨j', w⟩)) b ≠ .inl (a, emptyPrefix) := by
      rw [syncStep_normal_eq hjlt b]
      intro h
      have hp : (⟨⟨j'.val + 1, _⟩, ⟨2 * w.val + bitNat b, _⟩⟩ : SyncPrefix) = emptyPrefix :=
        congrArg Prod.snd (Sum.inl.inj h)
      have hv := congrArg (fun p : SyncPrefix => p.1.val) hp
      simp [emptyPrefix] at hv
    simp [hne]

/-- 封块到等待目标 `w` 的普通态前驱（固定输入位 `b`）。 -/
theorem sum_normal_seal_wait_b (w : SyncWait) (b : Bool) (f : QS → ℚ) :
    (∑ p : SyncQueue × SyncPrefix,
        if syncStep (.inl p) b = .inr w then f (.inl p) else 0) =
      ∑ a' : SyncQueue, ∑ w' : Fin (2 ^ 14),
        if shift (labelOf (sealWord (14 : Fin 15) w' b)) a' = w.1 then
          f (.inl (a', ⟨(14 : Fin 15), w'⟩)) else 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a' _ => ?_)
  rw [Fintype.sum_sigma]
  rw [Fintype.sum_eq_single (14 : Fin 15)]
  · refine Finset.sum_congr rfl (fun w' _ => ?_)
    by_cases hshift : shift (labelOf (sealWord (14 : Fin 15) w' b)) a' = w.1
    · have hlabel : labelFirst (labelOf (sealWord (14 : Fin 15) w' b)) = false := by
        have h0 := congrFun hshift 0
        rw [shift_apply_zero] at h0
        rw [h0]
        exact w.2
      have hres : syncStep (.inl (a', ⟨(14 : Fin 15), w'⟩)) b = .inr w := by
        rw [syncStep_seal_false rfl b hlabel]
        simp only [Sum.inr.injEq]
        exact Subtype.ext hshift
      simp [hres, hshift]
    · have hnot : syncStep (.inl (a', ⟨(14 : Fin 15), w'⟩)) b ≠ .inr w := by
        intro h
        by_cases hlabel : labelFirst (labelOf (sealWord (14 : Fin 15) w' b)) = true
        · rw [syncStep_seal_true rfl b hlabel] at h
          simp at h
        · have hlabel' : labelFirst (labelOf (sealWord (14 : Fin 15) w' b)) = false := by
            simpa using hlabel
          rw [syncStep_seal_false rfl b hlabel'] at h
          have hpair := Sum.inr.inj h
          exact hshift (congrArg Subtype.val hpair)
      simp [hshift, hnot]
  · intro j' hj'
    have hjlt : j'.val < 14 := by
      have := j'.isLt
      have hne : j'.val ≠ 14 := fun h => hj' (Fin.ext h)
      omega
    refine Finset.sum_eq_zero (fun w' _ => ?_)
    have hne : syncStep (.inl (a', ⟨j', w'⟩)) b ≠ .inr w := by
      rw [syncStep_normal_eq hjlt b]
      simp
    simp [hne]

/-- 等待态前驱：仅当目标队列首坐标 0 时，唯一等待前驱（两个输入都到它）。 -/
theorem sum_wait_to_normal_empty (a : SyncQueue) (b : Bool) (f : QS → ℚ) :
    (∑ p : SyncWait, if syncStep (.inr p) b = .inl (a, emptyPrefix) then f (.inr p) else 0) =
      if h : labelFirst (a 0) = false then f (.inr ⟨a, h⟩) else 0 := by
  by_cases h : labelFirst (a 0) = false
  · rw [dif_pos h]
    rw [Fintype.sum_eq_single (⟨a, h⟩ : SyncWait)]
    · simp [syncStep_wait]
    · intro p hp
      have hne : syncStep (.inr p) b ≠ .inl (a, emptyPrefix) := by
        rw [syncStep_wait]
        intro heq
        have hval : p.1 = a := congrArg Prod.fst (Sum.inl.inj heq)
        exact hp (Subtype.ext hval)
      simp [hne]
  · rw [dif_neg h]
    refine Finset.sum_eq_zero (fun p _ => ?_)
    have hne : syncStep (.inr p) b ≠ .inl (a, emptyPrefix) := by
      rw [syncStep_wait]
      intro heq
      have hval : p.1 = a := congrArg Prod.fst (Sum.inl.inj heq)
      have hp2 := p.2
      rw [hval] at hp2
      exact h hp2
    simp [hne]

theorem sum_wait_to_wait_zero (w : SyncWait) (b : Bool) (f : QS → ℚ) :
    (∑ p : SyncWait, if syncStep (.inr p) b = .inr w then f (.inr p) else 0) = 0 := by
  refine Finset.sum_eq_zero (fun p _ => ?_)
  simp [syncStep_wait]

/-- 普通空前缀目标（首坐标 1）的两输入合并前驱和。 -/
theorem sum_preimage_normal_empty_add (a : SyncQueue) (ha : labelFirst (a 0) = true)
    (f : QS → ℚ) :
    (∑ p : QS, if syncStep p false = .inl (a, emptyPrefix) then f p else 0) +
    (∑ p : QS, if syncStep p true = .inl (a, emptyPrefix) then f p else 0)
      = ∑ W : Word15, if labelOf W = a 0 then
          ∑ c : Fin 2048, f (.inl (prevQueue a c, ⟨(14 : Fin 15), halfWord W⟩)) else 0 := by
  have hsplit : ∀ b : Bool,
      (∑ p : QS, if syncStep p b = .inl (a, emptyPrefix) then f p else 0)
        = (∑ p : SyncQueue × SyncPrefix,
            if syncStep (.inl p) b = .inl (a, emptyPrefix) then f (.inl p) else 0) := by
    intro b
    rw [Fintype.sum_sum_type]
    have hwait : (∑ p : SyncWait,
        if syncStep (.inr p) b = .inl (a, emptyPrefix) then f (.inr p) else 0) = 0 := by
      rw [sum_wait_to_normal_empty a b f]
      simp [ha]
    rw [hwait, add_zero]
  rw [hsplit false, hsplit true, sum_normal_seal_true_b a ha false f,
    sum_normal_seal_true_b a ha true f, ← Finset.sum_add_distrib]
  have hinner : ∀ a' : SyncQueue,
      (∑ w : Fin (2 ^ 14), if shift (labelOf (sealWord (14 : Fin 15) w false)) a' = a then
          f (.inl (a', ⟨(14 : Fin 15), w⟩)) else 0) +
      (∑ w : Fin (2 ^ 14), if shift (labelOf (sealWord (14 : Fin 15) w true)) a' = a then
          f (.inl (a', ⟨(14 : Fin 15), w⟩)) else 0)
      = ∑ W : Word15, if shift (labelOf W) a' = a then
          f (.inl (a', ⟨(14 : Fin 15), halfWord W⟩)) else 0 := by
    intro a'
    exact sum_seal_words_gen' a' a (fun w => f (.inl (a', ⟨(14 : Fin 15), w⟩)))
  rw [Finset.sum_congr rfl (fun a' _ => hinner a')]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun W _ => ?_)
  exact sum_queue_shift_eq (labelOf W) a
    (fun a' => f (.inl (a', ⟨(14 : Fin 15), halfWord W⟩)))

/-- 等待目标的两输入合并前驱和。 -/
theorem sum_preimage_wait_add (w : SyncWait) (f : QS → ℚ) :
    (∑ p : QS, if syncStep p false = .inr w then f p else 0) +
    (∑ p : QS, if syncStep p true = .inr w then f p else 0)
      = ∑ W : Word15, if labelOf W = w.1 0 then
          ∑ c : Fin 2048, f (.inl (prevQueue w.1 c, ⟨(14 : Fin 15), halfWord W⟩)) else 0 := by
  have hsplit : ∀ b : Bool,
      (∑ p : QS, if syncStep p b = .inr w then f p else 0)
        = (∑ p : SyncQueue × SyncPrefix,
            if syncStep (.inl p) b = .inr w then f (.inl p) else 0) := by
    intro b
    rw [Fintype.sum_sum_type]
    have hwait : (∑ p : SyncWait,
        if syncStep (.inr p) b = .inr w then f (.inr p) else 0) = 0 :=
      sum_wait_to_wait_zero w b f
    rw [hwait, add_zero]
  rw [hsplit false, hsplit true, sum_normal_seal_wait_b w false f,
    sum_normal_seal_wait_b w true f, ← Finset.sum_add_distrib]
  have hinner : ∀ a' : SyncQueue,
      (∑ w' : Fin (2 ^ 14), if shift (labelOf (sealWord (14 : Fin 15) w' false)) a' = w.1 then
          f (.inl (a', ⟨(14 : Fin 15), w'⟩)) else 0) +
      (∑ w' : Fin (2 ^ 14), if shift (labelOf (sealWord (14 : Fin 15) w' true)) a' = w.1 then
          f (.inl (a', ⟨(14 : Fin 15), w'⟩)) else 0)
      = ∑ W : Word15, if shift (labelOf W) a' = w.1 then
          f (.inl (a', ⟨(14 : Fin 15), halfWord W⟩)) else 0 := by
    intro a'
    exact sum_seal_words_gen' a' w.1 (fun w' => f (.inl (a', ⟨(14 : Fin 15), w'⟩)))
  rw [Finset.sum_congr rfl (fun a' _ => hinner a')]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun W _ => ?_)
  exact sum_queue_shift_eq (labelOf W) w.1
    (fun a' => f (.inl (a', ⟨(14 : Fin 15), halfWord W⟩)))

/-- 普通空前缀目标（首坐标 1）的带符号前驱和（`b=1` 减 `b=0`）。 -/
theorem sum_preimage_normal_empty_signed (a : SyncQueue) (ha : labelFirst (a 0) = true)
    (f : QS → ℚ) :
    (∑ p : QS, if syncStep p true = .inl (a, emptyPrefix) then f p else 0) -
    (∑ p : QS, if syncStep p false = .inl (a, emptyPrefix) then f p else 0)
      = ∑ W : Word15, if labelOf W = a 0 then
          signCoord W 14 * ∑ c : Fin 2048,
            f (.inl (prevQueue a c, ⟨(14 : Fin 15), halfWord W⟩)) else 0 := by
  have hsplit : ∀ b : Bool,
      (∑ p : QS, if syncStep p b = .inl (a, emptyPrefix) then f p else 0)
        = (∑ p : SyncQueue × SyncPrefix,
            if syncStep (.inl p) b = .inl (a, emptyPrefix) then f (.inl p) else 0) := by
    intro b
    rw [Fintype.sum_sum_type]
    have hwait : (∑ p : SyncWait,
        if syncStep (.inr p) b = .inl (a, emptyPrefix) then f (.inr p) else 0) = 0 := by
      rw [sum_wait_to_normal_empty a b f]
      simp [ha]
    rw [hwait, add_zero]
  rw [hsplit true, hsplit false, sum_normal_seal_true_b a ha true f,
    sum_normal_seal_true_b a ha false f, ← Finset.sum_sub_distrib]
  have hinner : ∀ a' : SyncQueue,
      (∑ w : Fin (2 ^ 14), if shift (labelOf (sealWord (14 : Fin 15) w true)) a' = a then
          f (.inl (a', ⟨(14 : Fin 15), w⟩)) else 0) -
      (∑ w : Fin (2 ^ 14), if shift (labelOf (sealWord (14 : Fin 15) w false)) a' = a then
          f (.inl (a', ⟨(14 : Fin 15), w⟩)) else 0)
      = ∑ W : Word15, if shift (labelOf W) a' = a then
          signCoord W 14 * f (.inl (a', ⟨(14 : Fin 15), halfWord W⟩)) else 0 := by
    intro a'
    exact sum_seal_words_signed' a' a (fun w => f (.inl (a', ⟨(14 : Fin 15), w⟩)))
  rw [Finset.sum_congr rfl (fun a' _ => hinner a')]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun W _ => ?_)
  rw [sum_queue_shift_eq (labelOf W) a
    (fun a' => signCoord W 14 * f (.inl (a', ⟨(14 : Fin 15), halfWord W⟩)))]
  by_cases h : labelOf W = a 0
  · rw [if_pos h, if_pos h, Finset.mul_sum]
  · rw [if_neg h, if_neg h]

/-- 等待目标的带符号前驱和（`b=1` 减 `b=0`）。 -/
theorem sum_preimage_wait_signed (w : SyncWait) (f : QS → ℚ) :
    (∑ p : QS, if syncStep p true = .inr w then f p else 0) -
    (∑ p : QS, if syncStep p false = .inr w then f p else 0)
      = ∑ W : Word15, if labelOf W = w.1 0 then
          signCoord W 14 * ∑ c : Fin 2048,
            f (.inl (prevQueue w.1 c, ⟨(14 : Fin 15), halfWord W⟩)) else 0 := by
  have hsplit : ∀ b : Bool,
      (∑ p : QS, if syncStep p b = .inr w then f p else 0)
        = (∑ p : SyncQueue × SyncPrefix,
            if syncStep (.inl p) b = .inr w then f (.inl p) else 0) := by
    intro b
    rw [Fintype.sum_sum_type]
    have hwait : (∑ p : SyncWait,
        if syncStep (.inr p) b = .inr w then f (.inr p) else 0) = 0 :=
      sum_wait_to_wait_zero w b f
    rw [hwait, add_zero]
  rw [hsplit true, hsplit false, sum_normal_seal_wait_b w true f,
    sum_normal_seal_wait_b w false f, ← Finset.sum_sub_distrib]
  have hinner : ∀ a' : SyncQueue,
      (∑ w' : Fin (2 ^ 14), if shift (labelOf (sealWord (14 : Fin 15) w' true)) a' = w.1 then
          f (.inl (a', ⟨(14 : Fin 15), w'⟩)) else 0) -
      (∑ w' : Fin (2 ^ 14), if shift (labelOf (sealWord (14 : Fin 15) w' false)) a' = w.1 then
          f (.inl (a', ⟨(14 : Fin 15), w'⟩)) else 0)
      = ∑ W : Word15, if shift (labelOf W) a' = w.1 then
          signCoord W 14 * f (.inl (a', ⟨(14 : Fin 15), halfWord W⟩)) else 0 := by
    intro a'
    exact sum_seal_words_signed' a' w.1 (fun w' => f (.inl (a', ⟨(14 : Fin 15), w'⟩)))
  rw [Finset.sum_congr rfl (fun a' _ => hinner a')]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun W _ => ?_)
  rw [sum_queue_shift_eq (labelOf W) w.1
    (fun a' => signCoord W 14 * f (.inl (a', ⟨(14 : Fin 15), halfWord W⟩)))]
  by_cases h : labelOf W = w.1 0
  · rw [if_pos h, if_pos h, Finset.mul_sum]
  · rw [if_neg h, if_neg h]

/-- 普通空前缀目标（首坐标 0）的分输入前驱和：唯一等待前驱。 -/
theorem sum_preimage_normal_empty_false_b (a : SyncQueue) (ha : labelFirst (a 0) = false)
    (b : Bool) (f : QS → ℚ) :
    (∑ p : QS, if syncStep p b = .inl (a, emptyPrefix) then f p else 0) =
      f (.inr ⟨a, ha⟩) := by
  rw [Fintype.sum_sum_type]
  have hwait : (∑ p : SyncWait,
      if syncStep (.inr p) b = .inl (a, emptyPrefix) then f (.inr p) else 0) =
      f (.inr ⟨a, ha⟩) := by
    rw [sum_wait_to_normal_empty a b f, dif_pos ha]
  rw [hwait]
  have hnorm : (∑ p : SyncQueue × SyncPrefix,
      if syncStep (.inl p) b = .inl (a, emptyPrefix) then f (.inl p) else 0) = 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero (fun a' _ => ?_)
    rw [Fintype.sum_sigma]
    refine Finset.sum_eq_zero (fun j' _ => ?_)
    refine Finset.sum_eq_zero (fun w' _ => ?_)
    by_cases hlt : j'.val < 14
    · have hne : syncStep (.inl (a', ⟨j', w'⟩)) b ≠ .inl (a, emptyPrefix) := by
        rw [syncStep_normal_eq hlt b]
        intro h
        have hp : (⟨⟨j'.val + 1, _⟩, ⟨2 * w'.val + bitNat b, _⟩⟩ : SyncPrefix) = emptyPrefix :=
          congrArg Prod.snd (Sum.inl.inj h)
        have hv := congrArg (fun p : SyncPrefix => p.1.val) hp
        simp [emptyPrefix] at hv
      simp [hne]
    · have hj'eq : j'.val = 14 := by have := j'.isLt; omega
      have hne : syncStep (.inl (a', ⟨j', w'⟩)) b ≠ .inl (a, emptyPrefix) := by
        intro h
        by_cases hf : labelFirst (labelOf (sealWord j' w' b)) = true
        · rw [syncStep_seal_true hj'eq b hf] at h
          have hs : shift (labelOf (sealWord j' w' b)) a' = a :=
            congrArg Prod.fst (Sum.inl.inj h)
          have h0 := congrFun hs 0
          rw [shift_apply_zero] at h0
          rw [h0] at hf
          exact absurd hf (by simp [ha])
        · have hf' : labelFirst (labelOf (sealWord j' w' b)) = false := by simpa using hf
          rw [syncStep_seal_false hj'eq b hf'] at h
          simp at h
      simp [hne]
  rw [hnorm, zero_add]


/-! ## 七、平稳律 -/

theorem sum_prefix_syncPi (a : SyncQueue) :
    (∑ p : SyncPrefix, syncPi (.inl (a, p))) = 30 / (31 * 2048 ^ 17) := by
  rw [Fintype.sum_sigma]
  have hlayer : ∀ j : Fin 15,
      (∑ w : Fin (2 ^ j.val), syncPi (.inl (a, ⟨j, w⟩))) = 2 / (31 * 2048 ^ 17) := by
    intro j
    have hconst : ∀ w : Fin (2 ^ j.val),
        syncPi (.inl (a, ⟨j, w⟩)) = 2 / (31 * 2048 ^ 17 * 2 ^ j.val) := fun w => rfl
    rw [Finset.sum_congr rfl (fun w _ => hconst w)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcast : (((2 ^ j.val : ℕ)) : ℚ) = (2 : ℚ) ^ j.val := by push_cast; rfl
    rw [hcast]
    have h2 : (2 : ℚ) ^ j.val ≠ 0 := by positivity
    have h31 : (31 : ℚ) ≠ 0 := by norm_num
    have h2048 : (2048 : ℚ) ^ 17 ≠ 0 := by positivity
    field_simp
  rw [Finset.sum_congr rfl (fun j _ => hlayer j)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem syncPi_sum : (∑ q : QS, syncPi q) = 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h1 : ∀ a : SyncQueue, (∑ p : SyncPrefix, syncPi (.inl (a, p))) =
      30 / (31 * 2048 ^ 17) := sum_prefix_syncPi
  rw [Finset.sum_congr rfl (fun a _ => h1 a)]
  rw [Finset.sum_const, Finset.card_univ, card_SyncQueue, nsmul_eq_mul]
  have h2 : (∑ w : SyncWait, syncPi (.inr w)) =
      (2048 ^ 16 * 1024 : ℕ) * (2 / (31 * 2048 ^ 17)) := by
    have hconst : ∀ w : SyncWait, syncPi (.inr w) = 2 / (31 * 2048 ^ 17) := fun w => rfl
    rw [Finset.sum_congr rfl (fun w _ => hconst w)]
    rw [Finset.sum_const, Finset.card_univ, card_SyncWait, nsmul_eq_mul]
  rw [h2]
  have hcast1 : (((2048 ^ 17 : ℕ)) : ℚ) = (2048 : ℚ) ^ 17 := by push_cast; rfl
  have hcast2 : (((2048 ^ 16 * 1024 : ℕ)) : ℚ) = (2048 : ℚ) ^ 16 * 1024 := by norm_num
  rw [hcast1, hcast2]
  have h2048 : (2048 : ℚ) ^ 17 ≠ 0 := by positivity
  have h31 : (31 : ℚ) ≠ 0 := by norm_num
  field_simp
  ring

theorem syncPi_pred (a : SyncQueue) (j : Fin 15) (w : Fin (2 ^ j.val)) (hj : 0 < j.val) :
    syncPi (.inl (a, predPrefix j w)) = 2 * syncPi (.inl (a, ⟨j, w⟩)) := by
  simp only [syncPi]
  have h1 : (predPrefix j w).1.val = j.val - 1 := rfl
  rw [h1]
  have h2 : 2 * (2 : ℚ) ^ (j.val - 1) = (2 : ℚ) ^ j.val := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hj]
  have hd1 : (31 : ℚ) * 2048 ^ 17 * 2 ^ (j.val - 1) ≠ 0 := by positivity
  have hd2 : (31 : ℚ) * 2048 ^ 17 * 2 ^ j.val ≠ 0 := by positivity
  field_simp
  rw [← h2]

/-- 封块前驱中 `c` 的求和：2048 个丢老标签，权为 `2/(31·2048^17·2^14)`。 -/
theorem sum_c_syncPi_seal (a : SyncQueue) (W : Word15) :
    (∑ c : Fin 2048, syncPi (.inl (prevQueue a c, ⟨(14 : Fin 15), halfWord W⟩))) =
      2048 * (2 / (31 * 2048 ^ 17 * 2 ^ 14)) := by
  have hconst : ∀ c : Fin 2048,
      syncPi (.inl (prevQueue a c, ⟨(14 : Fin 15), halfWord W⟩)) =
        2 / (31 * 2048 ^ 17 * 2 ^ 14) := fun c => rfl
  rw [Finset.sum_congr rfl (fun c _ => hconst c)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- 纤维上的常量和：每纤维 16 个原像。 -/
theorem sum_W_const_fiber (a : SyncQueue) (C : ℚ) :
    (∑ W : Word15, if labelOf W = a 0 then C else 0) = 16 * C := by
  rw [← sum_fiber_one (a 0), Finset.sum_mul]
  refine Finset.sum_congr rfl (fun W _ => ?_)
  split_ifs <;> ring

/-- **平稳性（`QAdvance` 形式）**。 -/
theorem sync_advance_stationary (q : QS) :
    QAdvance syncStep0 syncStep1 syncPi q = syncPi q := by
  rcases q with ⟨a, p⟩ | w
  · obtain ⟨j, w⟩ := p
    by_cases hj : j.val = 0
    · have hw0 : w.val = 0 := by
        have h := w.isLt
        have h1 : 2 ^ j.val = 1 := by rw [hj]; norm_num
        have h2 : w.val < 1 := lt_of_lt_of_eq h h1
        omega
      have hq : (⟨j, w⟩ : SyncPrefix) = emptyPrefix := by
        apply prefix_eq_iff.mpr
        exact ⟨Fin.ext hj, by simp [emptyPrefix, hw0]⟩
      rw [show (Sum.inl (a, (⟨j, w⟩ : SyncPrefix)) : QS) = Sum.inl (a, emptyPrefix) from by rw [hq]]
      by_cases ha : labelFirst (a 0) = true
      · rw [QAdvance_unfold]
        change ((∑ p : QS, if syncStep p false = (Sum.inl (a, emptyPrefix) : QS) then syncPi p else 0) +
          ∑ p : QS, if syncStep p true = (Sum.inl (a, emptyPrefix) : QS) then syncPi p else 0) / 2 =
          syncPi (Sum.inl (a, emptyPrefix))
        rw [sum_preimage_normal_empty_add a ha syncPi]
        rw [Finset.sum_congr rfl (fun W _ => by rw [sum_c_syncPi_seal a W])]
        rw [sum_W_const_fiber a (2048 * (2 / (31 * 2048 ^ 17 * 2 ^ 14)))]
        have hpi : syncPi (.inl (a, emptyPrefix)) = 2 / (31 * 2048 ^ 17) := by
          simp [syncPi, emptyPrefix]
        rw [hpi]
        have h2 : (2 : ℚ) ^ 14 ≠ 0 := by positivity
        have h31 : (31 : ℚ) ≠ 0 := by norm_num
        have h2048 : (2048 : ℚ) ^ 17 ≠ 0 := by positivity
        field_simp
        ring
      · have haf : labelFirst (a 0) = false := by simpa using ha
        rw [QAdvance_unfold]
        change ((∑ p : QS, if syncStep p false = (Sum.inl (a, emptyPrefix) : QS) then syncPi p else 0) +
          ∑ p : QS, if syncStep p true = (Sum.inl (a, emptyPrefix) : QS) then syncPi p else 0) / 2 =
          syncPi (Sum.inl (a, emptyPrefix))
        rw [sum_preimage_normal_empty_false_b a haf false syncPi,
          sum_preimage_normal_empty_false_b a haf true syncPi]
        have hpi : syncPi (.inl (a, emptyPrefix)) = syncPi (.inr ⟨a, haf⟩) := by
          simp [syncPi, emptyPrefix]
        rw [hpi]
        ring
    · have hpos : 0 < j.val := Nat.pos_of_ne_zero hj
      rw [QAdvance_unfold]
      change ((∑ p : QS, if syncStep p false = (Sum.inl (a, ⟨j, w⟩) : QS) then syncPi p else 0) +
        ∑ p : QS, if syncStep p true = (Sum.inl (a, ⟨j, w⟩) : QS) then syncPi p else 0) / 2 =
        syncPi (Sum.inl (a, ⟨j, w⟩))
      rw [sum_preimage_normal_pos hpos false syncPi, sum_preimage_normal_pos hpos true syncPi]
      rcases Nat.mod_two_eq_zero_or_one w.val with hpar | hpar
      · rw [hpar]
        simp only [bitNat_false, bitNat_true]
        norm_num
        rw [syncPi_pred a j w hpos]
        ring
      · rw [hpar]
        simp only [bitNat_false, bitNat_true]
        norm_num
        rw [syncPi_pred a j w hpos]
        ring
  · rw [QAdvance_unfold]
    change ((∑ p : QS, if syncStep p false = (Sum.inr w : QS) then syncPi p else 0) +
      ∑ p : QS, if syncStep p true = (Sum.inr w : QS) then syncPi p else 0) / 2 =
      syncPi (Sum.inr w)
    rw [sum_preimage_wait_add w syncPi]
    rw [Finset.sum_congr rfl (fun W _ => by rw [sum_c_syncPi_seal w.1 W])]
    rw [sum_W_const_fiber w.1 (2048 * (2 / (31 * 2048 ^ 17 * 2 ^ 14)))]
    have hpi : syncPi (.inr w) = 2 / (31 * 2048 ^ 17) := rfl
    rw [hpi]
    have h2 : (2 : ℚ) ^ 14 ≠ 0 := by positivity
    have h31 : (31 : ℚ) ≠ 0 := by norm_num
    have h2048 : (2048 : ℚ) ^ 17 ≠ 0 := by positivity
    field_simp
    ring

/-- **平稳律**：`syncPi` 是等待机的平稳分布。 -/
theorem sync_stationary : QIsStationary syncStep0 syncStep1 syncPi := by
  intro q
  have hconv : (∑ p, syncPi p * (if syncStep0 p = q then (1 : ℚ) else 0) +
      ∑ p, syncPi p * (if syncStep1 p = q then (1 : ℚ) else 0)) / 2 =
      QAdvance syncStep0 syncStep1 syncPi q := by
    rw [QAdvance_unfold]
    have h0 : (∑ p, syncPi p * (if syncStep0 p = q then (1 : ℚ) else 0)) =
        ∑ p, (if syncStep0 p = q then syncPi p else 0) := by
      refine Finset.sum_congr rfl (fun p _ => ?_); split_ifs <;> ring
    have h1 : (∑ p, syncPi p * (if syncStep1 p = q then (1 : ℚ) else 0)) =
        ∑ p, (if syncStep1 p = q then syncPi p else 0) := by
      refine Finset.sum_congr rfl (fun p _ => ?_); split_ifs <;> ring
    rw [h0, h1]
  rw [hconv, sync_advance_stationary q]

/-! ## 八、一阶流的读头值（`m = 1`） -/

/-- 正相位首项：`QU π = π · (前缀最新位符号)`。 -/
theorem QU_normal_pos (a : SyncQueue) (j : Fin 15) (w : Fin (2 ^ j.val)) (hj : 0 < j.val) :
    QU syncStep0 syncStep1 syncPi (.inl (a, ⟨j, w⟩)) =
      syncPi (.inl (a, ⟨j, w⟩)) *
        (if w.val % 2 = 1 then (1 : ℚ) else -1) := by
  rw [QU_unfold]
  change ((∑ p : QS, if syncStep p true = (Sum.inl (a, ⟨j, w⟩) : QS) then syncPi p else 0) -
    ∑ p : QS, if syncStep p false = (Sum.inl (a, ⟨j, w⟩) : QS) then syncPi p else 0) / 2 =
    syncPi (Sum.inl (a, ⟨j, w⟩)) * (if w.val % 2 = 1 then (1 : ℚ) else -1)
  rw [sum_preimage_normal_pos hj false syncPi, sum_preimage_normal_pos hj true syncPi]
  rcases Nat.mod_two_eq_zero_or_one w.val with hpar | hpar
  · rw [hpar]; simp only [bitNat_false, bitNat_true]; norm_num
    rw [syncPi_pred a j w hj]; ring
  · rw [hpar]; simp only [bitNat_false, bitNat_true]; norm_num
    rw [syncPi_pred a j w hj]; ring

/-- 封块到普通空前缀（首坐标 1）的 `m = 1` 读头值：`(7/8)·signCoord (decode (a 0)) 14`。 -/
theorem QU_normal_empty_true (a : SyncQueue) (ha : labelFirst (a 0) = true) :
    QU syncStep0 syncStep1 syncPi (.inl (a, emptyPrefix)) =
      syncPi (.inl (a, emptyPrefix)) *
        ((7 : ℚ) / 8 * signCoord (decode (a 0)) 14) := by
  rw [QU_unfold]
  change ((∑ p : QS, if syncStep p true = (Sum.inl (a, emptyPrefix) : QS) then syncPi p else 0) -
    ∑ p : QS, if syncStep p false = (Sum.inl (a, emptyPrefix) : QS) then syncPi p else 0) / 2 =
    syncPi (Sum.inl (a, emptyPrefix)) * ((7 : ℚ) / 8 * signCoord (decode (a 0)) 14)
  rw [sum_preimage_normal_empty_signed a ha syncPi]
  rw [Finset.sum_congr rfl (fun W _ => by rw [sum_c_syncPi_seal a W])]
  have hfac : (∑ W : Word15, if labelOf W = a 0 then
      signCoord W 14 * (2048 * (2 / (31 * 2048 ^ 17 * 2 ^ 14))) else 0) =
      (2048 * (2 / (31 * 2048 ^ 17 * 2 ^ 14))) *
        ∑ W : Word15, if labelOf W = a 0 then signCoord W 14 else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun W _ => ?_)
    split_ifs <;> ring
  rw [hfac, sum_fiber_sign (a 0) 14]
  have hpi : syncPi (.inl (a, emptyPrefix)) = 2 / (31 * 2048 ^ 17) := by
    simp [syncPi, emptyPrefix]
  rw [hpi]
  have h2 : (2 : ℚ) ^ 14 ≠ 0 := by positivity
  have h31 : (31 : ℚ) ≠ 0 := by norm_num
  have h2048 : (2048 : ℚ) ^ 17 ≠ 0 := by positivity
  field_simp
  ring

/-- 等待态 `m = 1` 读头值。 -/
theorem QU_wait (w : SyncWait) :
    QU syncStep0 syncStep1 syncPi (.inr w) =
      syncPi (.inr w) * ((7 : ℚ) / 8 * signCoord (decode (w.1 0)) 14) := by
  rw [QU_unfold]
  change ((∑ p : QS, if syncStep p true = (Sum.inr w : QS) then syncPi p else 0) -
    ∑ p : QS, if syncStep p false = (Sum.inr w : QS) then syncPi p else 0) / 2 =
    syncPi (Sum.inr w) * ((7 : ℚ) / 8 * signCoord (decode (w.1 0)) 14)
  rw [sum_preimage_wait_signed w syncPi]
  rw [Finset.sum_congr rfl (fun W _ => by rw [sum_c_syncPi_seal w.1 W])]
  have hfac : (∑ W : Word15, if labelOf W = w.1 0 then
      signCoord W 14 * (2048 * (2 / (31 * 2048 ^ 17 * 2 ^ 14))) else 0) =
      (2048 * (2 / (31 * 2048 ^ 17 * 2 ^ 14))) *
        ∑ W : Word15, if labelOf W = w.1 0 then signCoord W 14 else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun W _ => ?_)
    split_ifs <;> ring
  rw [hfac, sum_fiber_sign (w.1 0) 14]
  have hpi : syncPi (.inr w) = 2 / (31 * 2048 ^ 17) := rfl
  rw [hpi]
  have h2 : (2 : ℚ) ^ 14 ≠ 0 := by positivity
  have h31 : (31 : ℚ) ≠ 0 := by norm_num
  have h2048 : (2048 : ℚ) ^ 17 ≠ 0 := by positivity
  field_simp
  ring


/-! ## 九、已定位读头与滞后定位 -/

/-- 块 `b` 的废位延迟：首坐标为 0 时延迟 1，否则 0。 -/
def delay (a : SyncQueue) (b : Fin 17) : ℕ := if labelFirst (a b) then 0 else 1

theorem delay_le_one (a : SyncQueue) (b : Fin 17) : delay a b ≤ 1 := by
  unfold delay; split_ifs <;> omega

/-- 普通态：块 `b` 的累计延迟 `∑_{i≤b} delay_i`。 -/
def cumDelayNorm (a : SyncQueue) (b : Fin 17) : ℕ :=
  ∑ i : Fin 17, if i.val ≤ b.val then delay a i else 0

/-- 普通态：块 `b` 最新位滞后 `L_b = j+1+15b+∑_{i≤b} delay_i`。 -/
def Lnorm (a : SyncQueue) (j : ℕ) (b : Fin 17) : ℕ :=
  j + 1 + 15 * b.val + cumDelayNorm a b

/-- 等待态：块 `b` 的累计延迟 `∑_{1≤i≤b} delay_i`（不含 `delay_0`）。 -/
def cumDelayWait (a : SyncQueue) (b : Fin 17) : ℕ :=
  ∑ i : Fin 17, if 1 ≤ i.val ∧ i.val ≤ b.val then delay a i else 0

/-- 等待态：块 `b` 最新位滞后 `L_b = 1+15b+∑_{1≤i≤b} delay_i`。 -/
def Lwait (a : SyncQueue) (b : Fin 17) : ℕ :=
  1 + 15 * b.val + cumDelayWait a b

/-- 前缀位符号：`w` 的位 `m-1`（`1 ≤ m`）。 -/
def prefixBit (w : ℕ) (m : ℕ) : ℚ := if (w / 2 ^ (m - 1)) % 2 = 1 then 1 else -1

theorem prefixBit_sq (w m : ℕ) : (prefixBit w m) ^ 2 = 1 := by
  unfold prefixBit; split_ifs <;> norm_num

theorem signCoord_sq (W : Word15) (c : Fin 15) : (signCoord W c) ^ 2 = 1 := by
  unfold signCoord; cases coord W c <;> norm_num

theorem prefixBit_halfWord {W : Word15} {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 14) :
    prefixBit (halfWord W).val m = signCoord W ⟨14 - m, by omega⟩ := by
  unfold prefixBit signCoord
  have hdiv : (halfWord W).val / 2 ^ (m - 1) = W.val / 2 ^ m := by
    rw [halfWord_val]
    have h2 : 2 ^ m = 2 ^ (m - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hm1]
    rw [h2, Nat.div_div_eq_div_mul, mul_comm]
  rw [hdiv]
  have hcoord : coord W ⟨14 - m, by omega⟩ =
      decide ((W.val / 2 ^ (14 - (14 - m))) % 2 = 1) := coord_eq_div_mod W _
  have hsub : 14 - (14 - m) = m := by omega
  rw [hcoord, hsub]
  by_cases h : (W.val / 2 ^ m) % 2 = 1 <;> simp [h]

/-- 已定位读头 `g m q`：前缀位 ±1、17 块各 15 坐标 ×7/8、未定位为 0。 -/
noncomputable def g (m : ℕ) : QS → ℚ
  | .inl (a, p) =>
      if m ≤ p.1.val then prefixBit p.2.val m
      else ∑ b : Fin 17,
        if h : Lnorm a p.1.val b ≤ m ∧ m ≤ Lnorm a p.1.val b + 14 then
          (7 : ℚ) / 8 * signCoord (decode (a b)) ⟨14 - (m - Lnorm a p.1.val b), by omega⟩
        else 0
  | .inr w =>
      ∑ b : Fin 17,
        if h : Lwait w.1 b ≤ m ∧ m ≤ Lwait w.1 b + 14 then
          (7 : ℚ) / 8 * signCoord (decode (w.1 b)) ⟨14 - (m - Lwait w.1 b), by omega⟩
        else 0

/-- 已定位谓词：读头 `g m q` 的位置属于前缀或某个块区间。 -/
def Located (m : ℕ) : QS → Prop
  | .inl (a, p) =>
      m ≤ p.1.val ∨ ∃ b : Fin 17, Lnorm a p.1.val b ≤ m ∧ m ≤ Lnorm a p.1.val b + 14
  | .inr w => ∃ b : Fin 17, Lwait w.1 b ≤ m ∧ m ≤ Lwait w.1 b + 14

theorem cumDelayNorm_mono (a : SyncQueue) {b1 b2 : Fin 17} (h : b1.val ≤ b2.val) :
    cumDelayNorm a b1 ≤ cumDelayNorm a b2 := by
  unfold cumDelayNorm
  refine Finset.sum_le_sum (fun i _ => ?_)
  by_cases h2 : i.val ≤ b2.val
  · by_cases h1 : i.val ≤ b1.val
    · simp [h1, h2]
    · simp [h1, h2, delay]
  · have h1 : ¬ i.val ≤ b1.val := by omega
    simp [h1, h2]

theorem cumDelayWait_mono (a : SyncQueue) {b1 b2 : Fin 17} (h : b1.val ≤ b2.val) :
    cumDelayWait a b1 ≤ cumDelayWait a b2 := by
  unfold cumDelayWait
  refine Finset.sum_le_sum (fun i _ => ?_)
  by_cases h1 : 1 ≤ i.val ∧ i.val ≤ b1.val
  · have h2 : 1 ≤ i.val ∧ i.val ≤ b2.val := ⟨h1.1, by omega⟩
    rw [if_pos h1, if_pos h2]
  · by_cases h2 : 1 ≤ i.val ∧ i.val ≤ b2.val
    · rw [if_neg h1, if_pos h2]
      exact Nat.zero_le _
    · rw [if_neg h1, if_neg h2]

theorem Lnorm_ge (a : SyncQueue) (j : ℕ) (b : Fin 17) : j + 1 ≤ Lnorm a j b := by
  unfold Lnorm
  have : 0 ≤ cumDelayNorm a b := Nat.zero_le _
  omega

theorem Lnorm_le (a : SyncQueue) (j : Fin 15) (b : Fin 17) :
    Lnorm a j.val b + 14 ≤ 286 := by
  unfold Lnorm cumDelayNorm
  have hcum : (∑ i : Fin 17, if i.val ≤ b.val then delay a i else 0) ≤ 17 := by
    calc (∑ i : Fin 17, if i.val ≤ b.val then delay a i else 0)
        ≤ ∑ _i : Fin 17, (1 : ℕ) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          split_ifs
          · exact delay_le_one a i
          · omega
      _ = 17 := by simp
  have hj : j.val ≤ 14 := by have := j.isLt; omega
  have hb : b.val ≤ 16 := by have := b.isLt; omega
  omega

theorem Lwait_ge (a : SyncQueue) (b : Fin 17) : 1 ≤ Lwait a b := by
  unfold Lwait
  have : 0 ≤ cumDelayWait a b := Nat.zero_le _
  omega

theorem Lwait_le (a : SyncQueue) (b : Fin 17) : Lwait a b + 14 ≤ 286 := by
  unfold Lwait cumDelayWait
  have hcum : (∑ i : Fin 17, if 1 ≤ i.val ∧ i.val ≤ b.val then delay a i else 0) ≤ 16 := by
    calc (∑ i : Fin 17, if 1 ≤ i.val ∧ i.val ≤ b.val then delay a i else 0)
        ≤ ∑ i : Fin 17, if 1 ≤ i.val then (1 : ℕ) else 0 := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          by_cases h : 1 ≤ i.val ∧ i.val ≤ b.val
          · rw [if_pos h, if_pos h.1]; exact delay_le_one a i
          · rw [if_neg h]
            by_cases h1 : 1 ≤ i.val
            · rw [if_pos h1]; omega
            · rw [if_neg h1]
      _ ≤ 16 := by
          have hsum : (∑ i : Fin 17, if 1 ≤ i.val then (1 : ℕ) else 0) = 16 := by
            rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if 1 ≤ i then (1 : ℕ) else 0) 17]
            decide
          omega
  have hb : b.val ≤ 16 := by have := b.isLt; omega
  omega

theorem Lnorm_strict (a : SyncQueue) (j : ℕ) {b1 b2 : Fin 17} (h : b1.val < b2.val) :
    Lnorm a j b1 + 14 < Lnorm a j b2 := by
  unfold Lnorm
  have hc : cumDelayNorm a b1 ≤ cumDelayNorm a b2 := cumDelayNorm_mono a (le_of_lt h)
  have hb : 15 * b1.val + 15 ≤ 15 * b2.val := by omega
  omega

theorem Lwait_strict (a : SyncQueue) {b1 b2 : Fin 17} (h : b1.val < b2.val) :
    Lwait a b1 + 14 < Lwait a b2 := by
  unfold Lwait
  have hc : cumDelayWait a b1 ≤ cumDelayWait a b2 := cumDelayWait_mono a (le_of_lt h)
  have hb : 15 * b1.val + 15 ≤ 15 * b2.val := by omega
  omega

/-- 普通态：前缀位读头。 -/
theorem g_eq_prefix {a : SyncQueue} {j : Fin 15} {w : Fin (2 ^ j.val)} {m : ℕ}
    (hm : m ≤ j.val) : g m (.inl (a, ⟨j, w⟩)) = prefixBit w.val m := by
  simp only [g]
  simp [hm]

/-- 普通态：块区间读头。 -/
theorem g_eq_block_norm {a : SyncQueue} {j : Fin 15} {w : Fin (2 ^ j.val)} {m : ℕ}
    {b : Fin 17} (hlt : ¬ m ≤ j.val) (hb : Lnorm a j.val b ≤ m ∧ m ≤ Lnorm a j.val b + 14) :
    g m (.inl (a, ⟨j, w⟩)) =
      (7 : ℚ) / 8 * signCoord (decode (a b)) ⟨14 - (m - Lnorm a j.val b), by omega⟩ := by
  simp only [g]
  rw [if_neg hlt]
  rw [Finset.sum_eq_single b]
  · rw [dif_pos hb]
  · intro b' _ hb'
    rw [dif_neg]
    intro h'
    have hne : b' ≠ b := hb'
    have hval : b'.val ≠ b.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval with hlt' | hgt'
    · have := Lnorm_strict a j.val hlt'; omega
    · have := Lnorm_strict a j.val hgt'; omega
  · intro h; exact absurd (Finset.mem_univ b) h

/-- 普通态：块区间之外、前缀之外的读头为 0。 -/
theorem g_eq_zero_norm {a : SyncQueue} {j : Fin 15} {w : Fin (2 ^ j.val)} {m : ℕ}
    (hlt : ¬ m ≤ j.val)
    (hno : ∀ b : Fin 17, ¬ (Lnorm a j.val b ≤ m ∧ m ≤ Lnorm a j.val b + 14)) :
    g m (.inl (a, ⟨j, w⟩)) = 0 := by
  simp only [g]
  rw [if_neg hlt]
  refine Finset.sum_eq_zero (fun b _ => ?_)
  rw [dif_neg (hno b)]

/-- 等待态：块区间读头。 -/
theorem g_eq_block_wait {a : SyncQueue} {h : labelFirst (a 0) = false} {m : ℕ}
    {b : Fin 17} (hb : Lwait a b ≤ m ∧ m ≤ Lwait a b + 14) :
    g m (.inr (⟨a, h⟩ : SyncWait)) =
      (7 : ℚ) / 8 * signCoord (decode (a b)) ⟨14 - (m - Lwait a b), by omega⟩ := by
  simp only [g]
  rw [Finset.sum_eq_single b]
  · rw [dif_pos hb]
  · intro b' _ hb'
    rw [dif_neg]
    intro h'
    have hne : b' ≠ b := hb'
    have hval : b'.val ≠ b.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval with hlt' | hgt'
    · have := Lwait_strict a hlt'; omega
    · have := Lwait_strict a hgt'; omega
  · intro h; exact absurd (Finset.mem_univ b) h

/-- 等待态：块区间之外的读头为 0。 -/
theorem g_eq_zero_wait {a : SyncQueue} {h : labelFirst (a 0) = false} {m : ℕ}
    (hno : ∀ b : Fin 17, ¬ (Lwait a b ≤ m ∧ m ≤ Lwait a b + 14)) :
    g m (.inr (⟨a, h⟩ : SyncWait)) = 0 := by
  simp only [g]
  refine Finset.sum_eq_zero (fun b _ => ?_)
  rw [dif_neg (hno b)]

theorem g_eq_zero_of_not_located {m : ℕ} {q : QS} (h : ¬ Located m q) : g m q = 0 := by
  cases q with
  | inl ap =>
    obtain ⟨a, p⟩ := ap
    obtain ⟨j, w⟩ := p
    rw [g_eq_zero_norm]
    · intro hm; exact h (Or.inl hm)
    · intro b hb
      exact h (Or.inr ⟨b, hb⟩)
  | inr w =>
    rw [g_eq_zero_wait]
    intro b hb
    exact h ⟨b, hb⟩

theorem located_of_g_ne_zero {m : ℕ} {q : QS} (h : g m q ≠ 0) : Located m q := by
  by_contra hloc
  exact h (g_eq_zero_of_not_located hloc)


/-! ## 十、`L` 的递推与换队首关系 -/

theorem cumDelayNorm_zero (a : SyncQueue) : cumDelayNorm a 0 = delay a 0 := by
  unfold cumDelayNorm
  rw [Finset.sum_eq_single (0 : Fin 17)]
  · simp
  · intro i _ hi
    have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
    rw [if_neg]
    intro h
    exact hne (by simpa using h)
  · intro h; exact absurd (Finset.mem_univ 0) h

theorem cumDelayWait_zero (a : SyncQueue) : cumDelayWait a 0 = 0 := by
  unfold cumDelayWait
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [if_neg]
  intro h
  have h2 : i.val ≤ 0 := by simpa using h.2
  omega

theorem cumDelayWait_one (a : SyncQueue) : cumDelayWait a 1 = delay a 1 := by
  unfold cumDelayWait
  rw [Finset.sum_eq_single (1 : Fin 17)]
  · simp
  · intro i _ hi
    have hne : i.val ≠ 1 := fun h => hi (Fin.ext h)
    rw [if_neg]
    intro h
    have h2 : i.val ≤ 1 := by simpa using h.2
    exact hne (by omega)
  · intro h; exact absurd (Finset.mem_univ 1) h

theorem cumDelayNorm_succ (a : SyncQueue) {n : ℕ} (hn : n + 1 < 17) :
    cumDelayNorm a ⟨n + 1, hn⟩ = cumDelayNorm a ⟨n, by omega⟩ + delay a ⟨n + 1, hn⟩ := by
  unfold cumDelayNorm
  have hsplit : ∀ i : Fin 17,
      (if i.val ≤ n + 1 then delay a i else 0) =
        (if i.val ≤ n then delay a i else 0) + (if i.val = n + 1 then delay a i else 0) := by
    intro i
    by_cases h1 : i.val ≤ n
    · have h2 : i.val ≤ n + 1 := by omega
      have h3 : i.val ≠ n + 1 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : i.val = n + 1
      · have hi : i = ⟨n + 1, hn⟩ := Fin.ext h2
        subst hi; simp
      · have h3 : ¬ i.val ≤ n + 1 := by omega
        simp [h1, h2, h3]
  rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib]
  have hfirst : (∑ i : Fin 17, if i.val ≤ n then delay a i else 0) = cumDelayNorm a ⟨n, by omega⟩ := rfl
  rw [hfirst, Finset.sum_eq_single (⟨n + 1, hn⟩ : Fin 17)]
  · simp
  · intro i _ hi
    have : i.val ≠ n + 1 := fun h => hi (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem cumDelayWait_succ (a : SyncQueue) {n : ℕ} (hn : n + 1 < 17) :
    cumDelayWait a ⟨n + 1, hn⟩ = cumDelayWait a ⟨n, by omega⟩ + delay a ⟨n + 1, hn⟩ := by
  unfold cumDelayWait
  have hsplit : ∀ i : Fin 17,
      (if 1 ≤ i.val ∧ i.val ≤ n + 1 then delay a i else 0) =
        (if 1 ≤ i.val ∧ i.val ≤ n then delay a i else 0) +
          (if i.val = n + 1 then delay a i else 0) := by
    intro i
    by_cases h1 : 1 ≤ i.val ∧ i.val ≤ n
    · have h2 : 1 ≤ i.val ∧ i.val ≤ n + 1 := ⟨h1.1, by omega⟩
      have h3 : i.val ≠ n + 1 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : i.val = n + 1
      · have hi : i = ⟨n + 1, hn⟩ := Fin.ext h2
        subst hi
        by_cases h1' : 1 ≤ n + 1
        · simp [h1', h1]
        · omega
      · have h3 : ¬ (1 ≤ i.val ∧ i.val ≤ n + 1) := by omega
        simp [h1, h2, h3]
  rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib]
  have hfirst : (∑ i : Fin 17, if 1 ≤ i.val ∧ i.val ≤ n then delay a i else 0) =
      cumDelayWait a ⟨n, by omega⟩ := rfl
  rw [hfirst, Finset.sum_eq_single (⟨n + 1, hn⟩ : Fin 17)]
  · simp
  · intro i _ hi
    have : i.val ≠ n + 1 := fun h => hi (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem cumDelayNorm_eq_delay0_add_wait (a : SyncQueue) (b : Fin 17) :
    cumDelayNorm a b = delay a 0 + cumDelayWait a b := by
  unfold cumDelayNorm cumDelayWait
  have h0 : delay a 0 = ∑ i : Fin 17, if i.val = 0 then delay a 0 else 0 := by
    rw [Finset.sum_eq_single (0 : Fin 17)]
    · simp
    · intro i _ hi
      have : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ 0) h
  rw [h0, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : i.val = 0
  · have hi' : i = 0 := Fin.ext hi
    subst hi'; simp
  · have h1 : 1 ≤ i.val := by omega
    by_cases hb : i.val ≤ b.val <;> simp [hi, h1, hb]

theorem Lnorm_zero_eq_Lwait (a : SyncQueue) (b : Fin 17) :
    Lnorm a 0 b = Lwait a b + delay a 0 := by
  unfold Lnorm Lwait
  rw [cumDelayNorm_eq_delay0_add_wait]
  ring

theorem Lnorm_zero_of_true {a : SyncQueue} (ha : labelFirst (a 0) = true) (b : Fin 17) :
    Lnorm a 0 b = Lwait a b := by
  rw [Lnorm_zero_eq_Lwait]
  unfold delay
  simp [ha]

theorem Lnorm_zero_of_false {a : SyncQueue} (ha : labelFirst (a 0) = false) (b : Fin 17) :
    Lnorm a 0 b = Lwait a b + 1 := by
  rw [Lnorm_zero_eq_Lwait]
  unfold delay
  simp [ha]

/-- `prevQueue` 在非最老格就是目标的下一格。 -/
theorem prevQueue_apply_lt (a : SyncQueue) (c : Fin 2048) (i : Fin 17) (hi : i.val < 16) :
    prevQueue a c i = a ⟨i.val + 1, by have := i.isLt; omega⟩ := by
  simp [prevQueue, hi]

theorem prevQueue_block (a : SyncQueue) (c : Fin 2048) {b : Fin 17} (hb : 0 < b.val) :
    prevQueue a c ⟨b.val - 1, by have := b.isLt; omega⟩ = a b := by
  have hlt : b.val - 1 < 16 := by have := b.isLt; omega
  rw [prevQueue_apply_lt a c _ hlt]
  congr 1
  apply Fin.ext
  have hb1 : 0 < b.val := hb
  have hltb := b.isLt
  simp only [Fin.val_mk]
  omega

/-- 换队首后 `cumDelayNorm` 与目标的 `cumDelayWait` 相等（块号减一）。 -/
theorem cumDelayNorm_prevQueue (a : SyncQueue) (c : Fin 2048) {n : ℕ} (hn : n < 17)
    (hn0 : 0 < n) :
    cumDelayNorm (prevQueue a c) ⟨n - 1, by omega⟩ = cumDelayWait a ⟨n, hn⟩ := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have h1 : (⟨1 - 1, by omega⟩ : Fin 17) = 0 := rfl
      have h2 : (⟨1, hn⟩ : Fin 17) = 1 := rfl
      rw [h1, h2, cumDelayNorm_zero, cumDelayWait_one]
      have hprev : prevQueue a c 0 = a 1 := by
        simpa using prevQueue_apply_lt a c 0 (by decide)
      unfold delay
      rw [hprev]
    | succ k =>
      have hsucc : (⟨k + 2, hn⟩ : Fin 17) = ⟨(k + 1) + 1, by omega⟩ := rfl
      have hprev : (⟨k + 2 - 1, by omega⟩ : Fin 17) = ⟨k + 1, by omega⟩ := rfl
      have hprev2 : (⟨k, by omega⟩ : Fin 17) = ⟨k + 1 - 1, by omega⟩ := rfl
      rw [hsucc, cumDelayWait_succ a (by omega), hprev, cumDelayNorm_succ (prevQueue a c) (by omega),
        hprev2, ih (by omega) (by omega)]
      have hq : prevQueue a c ⟨k + 1, by omega⟩ = a ⟨k + 2, hn⟩ := by
        have hlt : k + 1 < 16 := by omega
        rw [prevQueue_apply_lt a c _ hlt]
      unfold delay
      rw [hq]

theorem Lnorm_prevQueue (a : SyncQueue) (c : Fin 2048) {b : Fin 17} (hb : b.val ≠ 0) :
    Lnorm (prevQueue a c) 14 ⟨b.val - 1, by have := b.isLt; omega⟩ = Lwait a b - 1 := by
  unfold Lnorm Lwait
  rw [cumDelayNorm_prevQueue a c (by have := b.isLt; omega) (by omega)]
  have hL : (14 : ℕ) + 1 + 15 * (b.val - 1) + cumDelayWait a b =
      1 + 15 * b.val + cumDelayWait a b - 1 := by
    have hb1 : 1 ≤ b.val := Nat.pos_of_ne_zero hb
    have hmul : 15 * (b.val - 1) + 15 = 15 * b.val := by
      have h1 : (15 : ℕ) = 15 * 1 := (Nat.mul_one 15).symm
      rw [h1, ← Nat.mul_add, Nat.sub_add_cancel hb1]
    omega
  simpa only [Fin.val_mk] using hL




/-! ## 十一、读头在追加/封块边上的平移 -/

/-- 直接对空前缀目标的块区间读头（`emptyPrefix` 展开形式）。 -/
theorem g_eq_block_norm_empty {a : SyncQueue} {m : ℕ} {b : Fin 17}
    (hlt : ¬ m ≤ (0 : Fin 15).val) (hb : Lnorm a 0 b ≤ m ∧ m ≤ Lnorm a 0 b + 14) :
    g m (.inl (a, emptyPrefix)) =
      (7 : ℚ) / 8 * signCoord (decode (a b)) ⟨14 - (m - Lnorm a 0 b), by omega⟩ := by
  change g m (.inl (a, ⟨(0 : Fin 15), (0 : Fin (2 ^ (0 : Fin 15).val))⟩)) =
    (7 : ℚ) / 8 * signCoord (decode (a b)) ⟨14 - (m - Lnorm a 0 b), by omega⟩
  exact g_eq_block_norm (a := a) (j := (0 : Fin 15))
    (w := (0 : Fin (2 ^ (0 : Fin 15).val))) hlt hb

/-- 坐标平移：块最新位滞后整体减一，坐标 `14 - (m - L)` 不变。 -/
theorem block_coord_shift {L1 L2 m : ℕ} (hL : L1 = L2 - 1) (hL2 : 1 ≤ L2)
    (h1 : L2 ≤ m + 1) (h2 : m + 1 ≤ L2 + 14) :
    (⟨14 - (m - L1), by omega⟩ : Fin 15) = ⟨14 - ((m + 1) - L2), by omega⟩ := by
  apply Fin.ext
  simp only [Fin.val_mk]
  omega

/-- 正相位追加一步：读头滞后整体平移一。 -/
theorem g_append_shift {a : SyncQueue} {j : Fin 15} (hj : 0 < j.val)
    (w : Fin (2 ^ j.val)) {m : ℕ} (hm : 1 ≤ m) :
    g m (.inl (a, predPrefix j w)) = g (m + 1) (.inl (a, ⟨j, w⟩)) := by
  have hL : ∀ b : Fin 17, Lnorm a (predPrefix j w).1.val b = Lnorm a j.val b - 1 := by
    intro b
    unfold Lnorm
    rw [predPrefix_first_val]
    omega
  by_cases hlt : m + 1 ≤ j.val
  · have hm' : m ≤ (predPrefix j w).1.val := by show m ≤ j.val - 1; omega
    rw [g_eq_prefix hm', g_eq_prefix hlt]
    unfold prefixBit
    have hdiv : (predPrefix j w).2.val / 2 ^ (m - 1) = w.val / 2 ^ (m + 1 - 1) := by
      rw [predPrefix_second_val]
      have h2 : 2 ^ (m + 1 - 1) = 2 ^ (m - 1) * 2 := by
        rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ]
      rw [h2, Nat.div_div_eq_div_mul, mul_comm]
    rw [hdiv]
  · have hltm : ¬ m ≤ (predPrefix j w).1.val := by show ¬ m ≤ j.val - 1; omega
    by_cases hex : ∃ b : Fin 17, Lnorm a j.val b ≤ m + 1 ∧ m + 1 ≤ Lnorm a j.val b + 14
    · obtain ⟨b, hb⟩ := hex
      rw [g_eq_block_norm (b := b) hlt hb]
      have hb' : Lnorm a (predPrefix j w).1.val b ≤ m ∧
          m ≤ Lnorm a (predPrefix j w).1.val b + 14 := by
        rw [hL b]
        have hL2 : 1 ≤ Lnorm a j.val b := by have := Lnorm_ge a j.val b; omega
        omega
      rw [g_eq_block_norm (b := b) hltm hb']
      rw [block_coord_shift (L1 := Lnorm a (predPrefix j w).1.val b) (L2 := Lnorm a j.val b)
        (m := m) (hL b) (by have := Lnorm_ge a j.val b; omega) hb.1 hb.2]
    · have hno : ∀ b : Fin 17, ¬ (Lnorm a (predPrefix j w).1.val b ≤ m ∧
          m ≤ Lnorm a (predPrefix j w).1.val b + 14) := by
        intro b hb
        apply hex
        refine ⟨b, ?_⟩
        rw [hL b] at hb
        have hL2 : 1 ≤ Lnorm a j.val b := by have := Lnorm_ge a j.val b; omega
        omega
      rw [g_eq_zero_norm hlt (by intro b hb; exact hex ⟨b, hb⟩)]
      rw [g_eq_zero_norm hltm hno]

theorem located_append {a : SyncQueue} {j : Fin 15} (hj : 0 < j.val)
    (w : Fin (2 ^ j.val)) {m : ℕ} (hm : 1 ≤ m)
    (hloc : Located (m + 1) (.inl (a, ⟨j, w⟩))) :
    Located m (.inl (a, predPrefix j w)) := by
  rcases hloc with hpre | ⟨b, hb⟩
  · change m + 1 ≤ j.val at hpre
    left
    show m ≤ j.val - 1
    omega
  · change Lnorm a j.val b ≤ m + 1 ∧ m + 1 ≤ Lnorm a j.val b + 14 at hb
    right
    refine ⟨b, ?_⟩
    have hL : Lnorm a (predPrefix j w).1.val b = Lnorm a j.val b - 1 := by
      unfold Lnorm
      rw [predPrefix_first_val]
      omega
    have hL2 : 1 ≤ Lnorm a j.val b := by have := Lnorm_ge a j.val b; omega
    rw [hL]
    omega

/-- 封块到首坐标 1 的空前缀（`b ≥ 1` 的块）：前驱上的读头等于目标读头。 -/
theorem seal_block_preds_true {a : SyncQueue} (ha : labelFirst (a 0) = true) {m : ℕ}
    (hm : 1 ≤ m) {b : Fin 17} (hb : 0 < b.val)
    (hL : Lnorm a 0 b ≤ m + 1 ∧ m + 1 ≤ Lnorm a 0 b + 14) (W : Word15) (c : Fin 2048) :
    Located m (.inl (prevQueue a c, ⟨(14 : Fin 15), halfWord W⟩)) ∧
    g m (.inl (prevQueue a c, ⟨(14 : Fin 15), halfWord W⟩)) =
      g (m + 1) (.inl (a, emptyPrefix)) := by
  have hL0 : Lnorm a 0 b = Lwait a b := Lnorm_zero_of_true ha b
  have hge : 16 ≤ Lnorm a 0 b := by
    rw [hL0]
    unfold Lwait
    have hb1 : 1 ≤ b.val := hb
    have : 0 ≤ cumDelayWait a b := Nat.zero_le _
    omega
  have hm15 : 15 ≤ m := by omega
  have hLp : Lnorm (prevQueue a c) ((14 : Fin 15).val)
      ⟨b.val - 1, by have := b.isLt; omega⟩ = Lnorm a 0 b - 1 := by
    rw [hL0]
    exact Lnorm_prevQueue a c (by omega)
  have hltp : ¬ m ≤ (14 : Fin 15).val := by
    show ¬ m ≤ 14
    omega
  have hltq : ¬ m + 1 ≤ (0 : Fin 15).val := by
    show ¬ m + 1 ≤ 0
    omega
  have hbp : Lnorm (prevQueue a c) ((14 : Fin 15).val)
        ⟨b.val - 1, by have := b.isLt; omega⟩ ≤ m ∧
      m ≤ Lnorm (prevQueue a c) ((14 : Fin 15).val)
        ⟨b.val - 1, by have := b.isLt; omega⟩ + 14 := by
    rw [hLp]; omega
  constructor
  · exact Or.inr ⟨⟨b.val - 1, by have := b.isLt; omega⟩, hbp⟩
  · rw [g_eq_block_norm (j := (14 : Fin 15)) (w := halfWord W) hltp hbp]
    rw [g_eq_block_norm_empty (a := a) (m := m + 1) (b := b) hltq hL]
    have hprev : prevQueue a c ⟨b.val - 1, by have := b.isLt; omega⟩ = a b :=
      prevQueue_block a c hb
    rw [hprev]
    have hcoord : (⟨14 - (m - Lnorm (prevQueue a c) ((14 : Fin 15).val)
          ⟨b.val - 1, by have := b.isLt; omega⟩), by omega⟩ : Fin 15) =
        ⟨14 - ((m + 1) - Lnorm a 0 b), by omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_mk]
      rw [hLp]
      omega
    rw [hcoord]

/-- 封块到等待态（`b ≥ 1` 的块）：前驱上的读头等于目标读头。 -/
theorem seal_block_preds_wait (w : SyncWait) {m : ℕ} (hm : 1 ≤ m) {b : Fin 17}
    (hb : 0 < b.val) (hL : Lwait w.1 b ≤ m + 1 ∧ m + 1 ≤ Lwait w.1 b + 14)
    (W : Word15) (c : Fin 2048) :
    Located m (.inl (prevQueue w.1 c, ⟨(14 : Fin 15), halfWord W⟩)) ∧
    g m (.inl (prevQueue w.1 c, ⟨(14 : Fin 15), halfWord W⟩)) =
      g (m + 1) (.inr w) := by
  have hge : 16 ≤ Lwait w.1 b := by
    unfold Lwait
    have hb1 : 1 ≤ b.val := hb
    have : 0 ≤ cumDelayWait w.1 b := Nat.zero_le _
    omega
  have hm15 : 15 ≤ m := by omega
  have hLp : Lnorm (prevQueue w.1 c) ((14 : Fin 15).val)
      ⟨b.val - 1, by have := b.isLt; omega⟩ = Lwait w.1 b - 1 :=
    Lnorm_prevQueue w.1 c (by omega)
  have hltp : ¬ m ≤ (14 : Fin 15).val := by
    show ¬ m ≤ 14
    omega
  have hbp : Lnorm (prevQueue w.1 c) ((14 : Fin 15).val)
        ⟨b.val - 1, by have := b.isLt; omega⟩ ≤ m ∧
      m ≤ Lnorm (prevQueue w.1 c) ((14 : Fin 15).val)
        ⟨b.val - 1, by have := b.isLt; omega⟩ + 14 := by
    rw [hLp]; omega
  constructor
  · exact Or.inr ⟨⟨b.val - 1, by have := b.isLt; omega⟩, hbp⟩
  · rw [g_eq_block_norm (j := (14 : Fin 15)) (w := halfWord W) hltp hbp]
    rw [g_eq_block_wait (a := w.1) (h := w.2) hL]
    have hprev : prevQueue w.1 c ⟨b.val - 1, by have := b.isLt; omega⟩ = w.1 b :=
      prevQueue_block w.1 c hb
    rw [hprev]
    have hcoord : (⟨14 - (m - Lnorm (prevQueue w.1 c) ((14 : Fin 15).val)
          ⟨b.val - 1, by have := b.isLt; omega⟩), by omega⟩ : Fin 15) =
        ⟨14 - ((m + 1) - Lwait w.1 b), by omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_mk]
      rw [hLp]
      omega
    rw [hcoord]

/-- 封块前缀（`b = 0`，`m ≤ 14`）：前驱在读头前缀上，值为原字坐标 `14-m`。 -/
theorem seal_prefix_preds {a : SyncQueue} {m : ℕ} (hm : 1 ≤ m) (hm14 : m ≤ 14)
    (W : Word15) (c : Fin 2048) :
    Located m (.inl (prevQueue a c, ⟨(14 : Fin 15), halfWord W⟩)) ∧
    g m (.inl (prevQueue a c, ⟨(14 : Fin 15), halfWord W⟩)) =
      signCoord W ⟨14 - m, by omega⟩ := by
  constructor
  · exact Or.inl (by show m ≤ (14 : Fin 15).val; omega)
  · rw [g_eq_prefix (by show m ≤ (14 : Fin 15).val; omega)]
    exact prefixBit_halfWord hm hm14

/-- 首坐标 1 的空前缀目标、`b = 0` 时的 `m+1` 读头值。 -/
theorem g_seal_true_block0 {a : SyncQueue} (ha : labelFirst (a 0) = true) {m : ℕ}
    (hm : 1 ≤ m) (hm14 : m ≤ 14) :
    g (m + 1) (.inl (a, emptyPrefix)) =
      (7 : ℚ) / 8 * signCoord (decode (a 0)) ⟨14 - m, by omega⟩ := by
  have hL : Lnorm a 0 0 = 1 := by
    rw [Lnorm_zero_of_true ha]
    unfold Lwait
    rw [cumDelayWait_zero]
    norm_num
  have hlt : ¬ m + 1 ≤ (0 : Fin 15).val := by
    show ¬ m + 1 ≤ 0
    omega
  have hb : Lnorm a 0 0 ≤ m + 1 ∧ m + 1 ≤ Lnorm a 0 0 + 14 := by
    rw [hL]; omega
  rw [g_eq_block_norm_empty (a := a) (m := m + 1) (b := 0) hlt hb]
  have hcoord : (⟨14 - ((m + 1) - Lnorm a 0 0), by omega⟩ : Fin 15) =
      ⟨14 - m, by omega⟩ := by
    apply Fin.ext
    simp only [Fin.val_mk]
    rw [hL]
    omega
  rw [hcoord]

/-- 等待目标、`b = 0` 时的 `m+1` 读头值。 -/
theorem g_wait_block0 {a : SyncQueue} (ha : labelFirst (a 0) = false) {m : ℕ}
    (hm14 : m ≤ 14) :
    g (m + 1) (.inr (⟨a, ha⟩ : SyncWait)) =
      (7 : ℚ) / 8 * signCoord (decode (a 0)) ⟨14 - m, by omega⟩ := by
  have hL : Lwait a 0 = 1 := by
    unfold Lwait
    rw [cumDelayWait_zero]
    norm_num
  have hb : Lwait a 0 ≤ m + 1 ∧ m + 1 ≤ Lwait a 0 + 14 := by
    rw [hL]; omega
  rw [g_eq_block_wait (a := a) (h := ha) hb]
  have hcoord : (⟨14 - ((m + 1) - Lwait a 0), by omega⟩ : Fin 15) =
      ⟨14 - m, by omega⟩ := by
    apply Fin.ext
    simp only [Fin.val_mk]
    rw [hL]
    omega
  rw [hcoord]

/-- 首坐标 0 的空前缀目标：`m+1` 已定位时，等待前驱已定位且读头相同。 -/
theorem located_b2 {a : SyncQueue} (haf : labelFirst (a 0) = false) {m : ℕ}
    (hloc : Located (m + 1) (.inl (a, emptyPrefix))) :
    Located m (.inr (⟨a, haf⟩ : SyncWait)) ∧
    g m (.inr (⟨a, haf⟩ : SyncWait)) = g (m + 1) (.inl (a, emptyPrefix)) := by
  rcases hloc with hpre | ⟨b, hb⟩
  · simp [emptyPrefix] at hpre
  · change Lnorm a 0 b ≤ m + 1 ∧ m + 1 ≤ Lnorm a 0 b + 14 at hb
    have hLw : Lnorm a 0 b = Lwait a b + 1 := Lnorm_zero_of_false haf b
    have hbw : Lwait a b ≤ m ∧ m ≤ Lwait a b + 14 := by omega
    constructor
    · exact ⟨b, hbw⟩
    · rw [g_eq_block_wait (a := a) (h := haf) hbw]
      have hlt : ¬ m + 1 ≤ (0 : Fin 15).val := by
        show ¬ m + 1 ≤ 0
        omega
      rw [g_eq_block_norm_empty (a := a) (m := m + 1) (b := b) hlt hb]
      rw [block_coord_shift (L1 := Lwait a b) (L2 := Lnorm a 0 b) (m := m)
        (by omega) (by have := Lnorm_ge a 0 b; omega) hb.1 hb.2]




set_option maxHeartbeats 150000
set_option maxRecDepth 4000

/-- 迭代向量：`u 0 = QU π`，`u (n+1) = QAdvance (u n)`；`v_m = u (m-1)`。 -/
noncomputable def u : ℕ → QS → ℚ
  | 0 => QU syncStep0 syncStep1 syncPi
  | n + 1 => QAdvance syncStep0 syncStep1 (u n)

theorem u_zero : u 0 = QU syncStep0 syncStep1 syncPi := rfl

theorem u_succ (n : ℕ) : u (n + 1) = QAdvance syncStep0 syncStep1 (u n) := rfl

/-- 已定位条件均值：`Located m q` 处 `v_m(q) = u (m-1)(q) = π(q) g_m(q)`。 -/
theorem sync_loc_mean : ∀ m : ℕ, 1 ≤ m → ∀ q : QS, Located m q →
    u (m - 1) q = syncPi q * g m q := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro hm q hloc
    by_cases hm0 : m = 0
    · -- 目标 m+1 = 1
      subst hm0
      change QU syncStep0 syncStep1 syncPi q = syncPi q * g 1 q
      rcases q with ⟨a, p⟩ | w
      · obtain ⟨j, w⟩ := p
        by_cases hj0 : j.val = 0
        · have hw0 : w.val = 0 := by
            have h := w.isLt
            have h1 : 2 ^ j.val = 1 := by rw [hj0]; norm_num
            have h2 : w.val < 1 := lt_of_lt_of_eq h h1
            omega
          have hq : (⟨j, w⟩ : SyncPrefix) = emptyPrefix := by
            apply prefix_eq_iff.mpr
            exact ⟨Fin.ext hj0, by simp [emptyPrefix, hw0]⟩
          rw [hq] at hloc ⊢
          by_cases ha : labelFirst (a 0) = true
          · rcases hloc with hpre | ⟨b, hb⟩
            · simp [emptyPrefix] at hpre
            · change Lnorm a 0 b ≤ 1 ∧ 1 ≤ Lnorm a 0 b + 14 at hb
              have hb0 : b = 0 := by
                by_contra hne
                have hb1 : 1 ≤ b.val := by have := b.isLt; omega
                have hge : 16 ≤ Lnorm a 0 b := by
                  rw [Lnorm_zero_of_true ha]
                  unfold Lwait
                  have : 0 ≤ cumDelayWait a b := Nat.zero_le _
                  omega
                omega
              subst hb0
              have hL00 : Lnorm a 0 0 = 1 := by
                rw [Lnorm_zero_of_true ha]
                unfold Lwait
                rw [cumDelayWait_zero]
                norm_num
              have hg1 : g 1 (.inl (a, emptyPrefix)) =
                  (7 : ℚ) / 8 * signCoord (decode (a 0)) (14 : Fin 15) := by
                have hlt : ¬ 1 ≤ (0 : Fin 15).val := by
                  show ¬ 1 ≤ 0
                  omega
                have hb' : Lnorm a 0 0 ≤ 1 ∧ 1 ≤ Lnorm a 0 0 + 14 := by
                  rw [hL00]; omega
                rw [g_eq_block_norm_empty (a := a) (m := 1) (b := 0) hlt hb']
                have hcoord : (⟨14 - (1 - Lnorm a 0 0), by omega⟩ : Fin 15) =
                    (14 : Fin 15) := by
                  apply Fin.ext
                  change 14 - (1 - Lnorm a 0 0) = 14
                  rw [hL00]
                rw [hcoord]
              rw [QU_normal_empty_true a ha, hg1]
          · have haf : labelFirst (a 0) = false := by simpa using ha
            exfalso
            rcases hloc with hpre | ⟨b, hb⟩
            · simp [emptyPrefix] at hpre
            · change Lnorm a 0 b ≤ 1 ∧ 1 ≤ Lnorm a 0 b + 14 at hb
              have hL := Lnorm_zero_of_false haf b
              have hge : 2 ≤ Lnorm a 0 b := by
                rw [hL]
                unfold Lwait
                have := Lwait_ge a b
                omega
              omega
        · have hpos : 0 < j.val := Nat.pos_of_ne_zero hj0
          rw [QU_normal_pos a j w hpos]
          have hg : g 1 (.inl (a, ⟨j, w⟩)) = if w.val % 2 = 1 then (1 : ℚ) else -1 := by
            rw [g_eq_prefix (by omega)]
            unfold prefixBit
            norm_num
          rw [hg]
      · rcases hloc with ⟨b, hb⟩
        change Lwait w.1 b ≤ 1 ∧ 1 ≤ Lwait w.1 b + 14 at hb
        have hb0 : b = 0 := by
          by_contra hne
          have hb1 : 1 ≤ b.val := by have := b.isLt; omega
          unfold Lwait at hb
          have : 0 ≤ cumDelayWait w.1 b := Nat.zero_le _
          omega
        subst hb0
        have hL0 : Lwait w.1 0 = 1 := by
          unfold Lwait
          rw [cumDelayWait_zero]
          norm_num
        rw [QU_wait w]
        have hg : g 1 (.inr w) = (7 : ℚ) / 8 * signCoord (decode (w.1 0)) (14 : Fin 15) := by
          have hb' : Lwait w.1 0 ≤ 1 ∧ 1 ≤ Lwait w.1 0 + 14 := by
            rw [hL0]; omega
          rw [g_eq_block_wait (a := w.1) (h := w.2) hb']
          have hcoord : (⟨14 - (1 - Lwait w.1 0), by omega⟩ : Fin 15) =
              (14 : Fin 15) := by
            apply Fin.ext
            change 14 - (1 - Lwait w.1 0) = 14
            rw [hL0]
          rw [hcoord]
        rw [hg]
    · -- 目标 m+1 ≥ 2
      have hm1 : 1 ≤ m := by omega
      have ihm := ih hm1
      have hu : u (m + 1 - 1) = QAdvance syncStep0 syncStep1 (u (m - 1)) := by
        have h1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
        have h2 : m = (m - 1) + 1 := by omega
        rw [h1]
        conv_lhs => rw [h2]
        rw [u_succ]
      rw [hu]
      rcases q with ⟨a, p⟩ | w
      · obtain ⟨j, w⟩ := p
        by_cases hj0 : j.val = 0
        · -- 空前缀目标
          have hw0 : w.val = 0 := by
            have h := w.isLt
            have h1 : 2 ^ j.val = 1 := by rw [hj0]; norm_num
            have h2 : w.val < 1 := lt_of_lt_of_eq h h1
            omega
          have hq : (⟨j, w⟩ : SyncPrefix) = emptyPrefix := by
            apply prefix_eq_iff.mpr
            exact ⟨Fin.ext hj0, by simp [emptyPrefix, hw0]⟩
          rw [hq] at hloc ⊢
          by_cases ha : labelFirst (a 0) = true
          · -- 首坐标 1：封块前驱
            rcases hloc with hpre | ⟨b, hb⟩
            · simp [emptyPrefix] at hpre
            · change Lnorm a 0 b ≤ m + 1 ∧ m + 1 ≤ Lnorm a 0 b + 14 at hb
              rw [QAdvance_unfold]
              change ((∑ p : QS, if syncStep p false = (Sum.inl (a, emptyPrefix) : QS)
                    then u (m - 1) p else 0) +
                  ∑ p : QS, if syncStep p true = (Sum.inl (a, emptyPrefix) : QS)
                    then u (m - 1) p else 0) / 2 =
                syncPi (.inl (a, emptyPrefix)) * g (m + 1) (.inl (a, emptyPrefix))
              rw [sum_preimage_normal_empty_add a ha (u (m - 1))]
              rcases Nat.eq_zero_or_pos b.val with hb0 | hbpos
              · -- b = 0：前缀读头
                have hb_eq : b = 0 := Fin.ext hb0
                subst hb_eq
                have hL00 : Lnorm a 0 0 = 1 := by
                  rw [Lnorm_zero_of_true ha]
                  unfold Lwait
                  rw [cumDelayWait_zero]
                  norm_num
                have hm14 : m ≤ 14 := by rw [hL00] at hb; omega
                have hterm : ∀ (W : Word15) (c : Fin 2048),
                    u (m - 1) (.inl (prevQueue a c, ⟨(14 : Fin 15), halfWord W⟩)) =
                      (2 / (31 * 2048 ^ 17 * 2 ^ 14)) * signCoord W ⟨14 - m, by omega⟩ := by
                  intro W c
                  rw [ihm _ (seal_prefix_preds hm1 hm14 W c).1,
                    (seal_prefix_preds hm1 hm14 W c).2]
                  rfl
                have hinner : ∀ W : Word15,
                    (∑ c : Fin 2048, u (m - 1) (.inl (prevQueue a c, ⟨(14 : Fin 15), halfWord W⟩))) =
                      2048 * (2 / (31 * 2048 ^ 17 * 2 ^ 14)) * signCoord W ⟨14 - m, by omega⟩ := by
                  intro W
                  rw [Finset.sum_congr rfl (fun c _ => hterm W c)]
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  ring
                rw [Finset.sum_congr rfl (fun W _ => by rw [hinner W])]
                have hfac : (∑ W : Word15, if labelOf W = a 0 then
                    (2048 * (2 / (31 * 2048 ^ 17 * 2 ^ 14))) *
                      signCoord W ⟨14 - m, by omega⟩ else 0) =
                    (2048 * (2 / (31 * 2048 ^ 17 * 2 ^ 14))) *
                      ∑ W : Word15, if labelOf W = a 0 then
                        signCoord W ⟨14 - m, by omega⟩ else 0 := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun W _ => ?_)
                  split_ifs <;> ring
                rw [hfac, sum_fiber_sign (a 0) ⟨14 - m, by omega⟩]
                rw [g_seal_true_block0 (a := a) ha hm1 hm14]
                have hpi : syncPi (.inl (a, emptyPrefix)) = 2 / (31 * 2048 ^ 17) := by
                  simp [syncPi, emptyPrefix]
                rw [hpi]
                have h2 : (2 : ℚ) ^ 14 ≠ 0 := by positivity
                have h31 : (31 : ℚ) ≠ 0 := by norm_num
                have h2048 : (2048 : ℚ) ^ 17 ≠ 0 := by positivity
                field_simp
                ring
              · -- b ≥ 1：块读头
                have hge16 : 16 ≤ Lnorm a 0 b := by
                  rw [Lnorm_zero_of_true ha]
                  unfold Lwait
                  have hb1 : 1 ≤ b.val := hbpos
                  have : 0 ≤ cumDelayWait a b := Nat.zero_le _
                  omega
                have hterm : ∀ (W : Word15) (c : Fin 2048),
                    u (m - 1) (.inl (prevQueue a c, ⟨(14 : Fin 15), halfWord W⟩)) =
                      (2 / (31 * 2048 ^ 17 * 2 ^ 14)) * g (m + 1) (.inl (a, emptyPrefix)) := by
                  intro W c
                  rw [ihm _ (seal_block_preds_true ha hm1 hbpos hb W c).1,
                    (seal_block_preds_true ha hm1 hbpos hb W c).2]
                  rfl
                have hinner : ∀ W : Word15,
                    (∑ c : Fin 2048, u (m - 1) (.inl (prevQueue a c, ⟨(14 : Fin 15), halfWord W⟩))) =
                      2048 * ((2 / (31 * 2048 ^ 17 * 2 ^ 14)) * g (m + 1) (.inl (a, emptyPrefix))) := by
                  intro W
                  rw [Finset.sum_congr rfl (fun c _ => hterm W c)]
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  ring
                rw [Finset.sum_congr rfl (fun W _ => by rw [hinner W])]
                rw [sum_W_const_fiber a
                  (2048 * ((2 / (31 * 2048 ^ 17 * 2 ^ 14)) * g (m + 1) (.inl (a, emptyPrefix))))]
                have hpi : syncPi (.inl (a, emptyPrefix)) = 2 / (31 * 2048 ^ 17) := by
                  simp [syncPi, emptyPrefix]
                rw [hpi]
                have h2 : (2 : ℚ) ^ 14 ≠ 0 := by positivity
                have h31 : (31 : ℚ) ≠ 0 := by norm_num
                have h2048 : (2048 : ℚ) ^ 17 ≠ 0 := by positivity
                field_simp
                ring
          · -- 首坐标 0：等待前驱
            have haf : labelFirst (a 0) = false := by simpa using ha
            have hb2 := located_b2 haf hloc
            rw [QAdvance_unfold]
            change ((∑ p : QS, if syncStep p false = (Sum.inl (a, emptyPrefix) : QS)
                  then u (m - 1) p else 0) +
                ∑ p : QS, if syncStep p true = (Sum.inl (a, emptyPrefix) : QS)
                  then u (m - 1) p else 0) / 2 =
              syncPi (.inl (a, emptyPrefix)) * g (m + 1) (.inl (a, emptyPrefix))
            rw [sum_preimage_normal_empty_false_b a haf false (u (m - 1)),
              sum_preimage_normal_empty_false_b a haf true (u (m - 1))]
            rw [ihm _ hb2.1, hb2.2]
            have hpi : syncPi (.inl (a, emptyPrefix)) = syncPi (.inr (⟨a, haf⟩ : SyncWait)) := by
              simp [syncPi, emptyPrefix]
            rw [hpi]
            ring
        · -- 正相位目标
          have hpos : 0 < j.val := Nat.pos_of_ne_zero hj0
          rw [QAdvance_unfold]
          change ((∑ p : QS, if syncStep p false = (Sum.inl (a, ⟨j, w⟩) : QS)
                then u (m - 1) p else 0) +
              ∑ p : QS, if syncStep p true = (Sum.inl (a, ⟨j, w⟩) : QS)
                then u (m - 1) p else 0) / 2 =
            syncPi (.inl (a, ⟨j, w⟩)) * g (m + 1) (.inl (a, ⟨j, w⟩))
          rw [sum_preimage_normal_pos hpos false (u (m - 1)),
            sum_preimage_normal_pos hpos true (u (m - 1))]
          have hlocp := located_append hpos w hm1 hloc
          rcases Nat.mod_two_eq_zero_or_one w.val with hpar | hpar
          · rw [hpar]; simp only [bitNat_false, bitNat_true]; norm_num
            rw [ihm _ hlocp, g_append_shift hpos w hm1, syncPi_pred a j w hpos]
            ring
          · rw [hpar]; simp only [bitNat_false, bitNat_true]; norm_num
            rw [ihm _ hlocp, g_append_shift hpos w hm1, syncPi_pred a j w hpos]
            ring
      · -- 等待目标
        rcases hloc with ⟨b, hb⟩
        change Lwait w.1 b ≤ m + 1 ∧ m + 1 ≤ Lwait w.1 b + 14 at hb
        rw [QAdvance_unfold]
        change ((∑ p : QS, if syncStep p false = (Sum.inr w : QS) then u (m - 1) p else 0) +
            ∑ p : QS, if syncStep p true = (Sum.inr w : QS) then u (m - 1) p else 0) / 2 =
          syncPi (.inr w) * g (m + 1) (.inr w)
        rw [sum_preimage_wait_add w (u (m - 1))]
        rcases Nat.eq_zero_or_pos b.val with hb0 | hbpos
        · have hb_eq : b = 0 := Fin.ext hb0
          subst hb_eq
          have hL0 : Lwait w.1 0 = 1 := by
            unfold Lwait
            rw [cumDelayWait_zero]
            norm_num
          have hm14 : m ≤ 14 := by rw [hL0] at hb; omega
          have hterm : ∀ (W : Word15) (c : Fin 2048),
              u (m - 1) (.inl (prevQueue w.1 c, ⟨(14 : Fin 15), halfWord W⟩)) =
                (2 / (31 * 2048 ^ 17 * 2 ^ 14)) * signCoord W ⟨14 - m, by omega⟩ := by
            intro W c
            rw [ihm _ (seal_prefix_preds hm1 hm14 W c).1, (seal_prefix_preds hm1 hm14 W c).2]
            rfl
          have hinner : ∀ W : Word15,
              (∑ c : Fin 2048, u (m - 1) (.inl (prevQueue w.1 c, ⟨(14 : Fin 15), halfWord W⟩))) =
                2048 * (2 / (31 * 2048 ^ 17 * 2 ^ 14)) * signCoord W ⟨14 - m, by omega⟩ := by
            intro W
            rw [Finset.sum_congr rfl (fun c _ => hterm W c)]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
          rw [Finset.sum_congr rfl (fun W _ => by rw [hinner W])]
          have hfac : (∑ W : Word15, if labelOf W = w.1 0 then
              (2048 * (2 / (31 * 2048 ^ 17 * 2 ^ 14))) *
                signCoord W ⟨14 - m, by omega⟩ else 0) =
              (2048 * (2 / (31 * 2048 ^ 17 * 2 ^ 14))) *
                ∑ W : Word15, if labelOf W = w.1 0 then
                  signCoord W ⟨14 - m, by omega⟩ else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun W _ => ?_)
            split_ifs <;> ring
          rw [hfac, sum_fiber_sign (w.1 0) ⟨14 - m, by omega⟩]
          rw [g_wait_block0 (a := w.1) w.2 hm14]
          have hpi : syncPi (.inr w) = 2 / (31 * 2048 ^ 17) := rfl
          rw [hpi]
          have h2 : (2 : ℚ) ^ 14 ≠ 0 := by positivity
          have h31 : (31 : ℚ) ≠ 0 := by norm_num
          have h2048 : (2048 : ℚ) ^ 17 ≠ 0 := by positivity
          field_simp
          ring
        · have hge16 : 16 ≤ Lwait w.1 b := by
            unfold Lwait
            have hb1 : 1 ≤ b.val := hbpos
            have : 0 ≤ cumDelayWait w.1 b := Nat.zero_le _
            omega
          have hterm : ∀ (W : Word15) (c : Fin 2048),
              u (m - 1) (.inl (prevQueue w.1 c, ⟨(14 : Fin 15), halfWord W⟩)) =
                (2 / (31 * 2048 ^ 17 * 2 ^ 14)) * g (m + 1) (.inr w) := by
            intro W c
            rw [ihm _ (seal_block_preds_wait w hm1 hbpos hb W c).1,
              (seal_block_preds_wait w hm1 hbpos hb W c).2]
            rfl
          have hinner : ∀ W : Word15,
              (∑ c : Fin 2048, u (m - 1) (.inl (prevQueue w.1 c, ⟨(14 : Fin 15), halfWord W⟩))) =
                2048 * ((2 / (31 * 2048 ^ 17 * 2 ^ 14)) * g (m + 1) (.inr w)) := by
            intro W
            rw [Finset.sum_congr rfl (fun c _ => hterm W c)]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
          rw [Finset.sum_congr rfl (fun W _ => by rw [hinner W])]
          rw [sum_W_const_fiber w.1
            (2048 * ((2 / (31 * 2048 ^ 17 * 2 ^ 14)) * g (m + 1) (.inr w)))]
          have hpi : syncPi (.inr w) = 2 / (31 * 2048 ^ 17) := rfl
          rw [hpi]
          have h2 : (2 : ℚ) ^ 14 ≠ 0 := by positivity
          have h31 : (31 : ℚ) ≠ 0 := by norm_num
          have h2048 : (2048 : ℚ) ^ 17 ≠ 0 := by positivity
          field_simp
          ring




set_option maxHeartbeats 300000
set_option maxRecDepth 4000

/-! ## 十二、喂词、控制投影与 704 词复位 -/

/-- 同步等待机喂词。 -/
noncomputable def syncFeed (q : QS) (w : List Bool) : QS := w.foldl syncStep q

@[simp] theorem syncFeed_nil (q : QS) : syncFeed q [] = q := rfl

@[simp] theorem syncFeed_cons (q : QS) (b : Bool) (w : List Bool) :
    syncFeed q (b :: w) = syncFeed (syncStep q b) w := rfl

theorem syncFeed_append (q : QS) (l₁ l₂ : List Bool) :
    syncFeed q (l₁ ++ l₂) = syncFeed (syncFeed q l₁) l₂ := by
  simp [syncFeed, List.foldl_append]

/-- 704 词（取自 `SyncControl`）。 -/
abbrev syncWord : List Bool := MathlibEnv.V6R22.syncWord

/-- 449 词（取自 `SyncControl`）。 -/
abbrev beforeFlush : List Bool := MathlibEnv.V6R22.beforeFlush

/-- 复位目标：队列全为全 1 码字标签 `2047`，空前缀。 -/
def qResetQueue : SyncQueue := fun _ => 2047

def qReset : QS := .inl (qResetQueue, emptyPrefix)

/-- 控制投影：普通态 `(a,(j,w)) ↦ 2^j + w`（二进制 `1w`）；等待态 `↦ 0`。 -/
noncomputable def proj : QS → Control
  | .inl (_, p) => ⟨2 ^ p.1.val + p.2.val, by
      have hj : p.1.val ≤ 14 := by have := p.1.isLt; omega
      have hpow : 2 ^ p.1.val ≤ 16384 := by
        calc 2 ^ p.1.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by norm_num) hj
          _ = 16384 := by norm_num
      have hw : p.2.val < 2 ^ p.1.val := p.2.isLt
      omega⟩
  | .inr _ => 0

theorem proj_step (q : QS) (b : Bool) :
    proj (syncStep q b) = ctrlStep (proj q) b := by
  have hbto : b.toNat = bitNat b := by cases b <;> rfl
  rcases q with ⟨a, p⟩ | w
  · obtain ⟨j, w⟩ := p
    by_cases hj : j.val < 14
    · -- 追加
      rw [syncStep_normal_eq hj b]
      have hval : ctrlStepNat (2 ^ j.val + w.val) b =
          2 ^ (j.val + 1) + (2 * w.val + bitNat b) := by
        unfold ctrlStepNat
        rw [hbto]
        have h0 : 2 ^ j.val + w.val ≠ 0 := by
          have : 1 ≤ 2 ^ j.val := Nat.one_le_pow j.val 2 (by norm_num)
          omega
        have hlt : 2 * (2 ^ j.val + w.val) + bitNat b < 32768 := by
          have hw := w.isLt
          have h2 : 2 ^ j.val * 2 ≤ 2 ^ 14 := by
            calc 2 ^ j.val * 2 = 2 ^ (j.val + 1) := by rw [pow_succ]
              _ ≤ 2 ^ 14 := Nat.pow_le_pow_right (by norm_num) (by omega)
          have hb := bitNat_lt_two b
          omega
        rw [if_neg h0, if_pos hlt]
        rw [pow_succ]
        ring
      apply Fin.ext
      simp only [proj, ctrlStep, Fin.val_mk]
      rw [hval]
    · -- 封块
      have hj14 : j.val = 14 := by have := j.isLt; omega
      have hWval : 2 * (2 ^ j.val + w.val) + bitNat b - 32768 =
          (sealWord j w b).val := by
        rw [sealWord_val]
        have h2j : 2 ^ j.val = 16384 := by rw [hj14]; norm_num
        have hw := w.isLt
        have hb := bitNat_lt_two b
        omega
      have h2j : 2 ^ j.val = 16384 := by rw [hj14]; norm_num
      by_cases hf : labelFirst (labelOf (sealWord j w b)) = true
      · rw [syncStep_seal_true hj14 b hf]
        have hbridge : ctlFirstCoord (sealWord j w b).val = true := by
          rw [← labelFirst_labelOf (sealWord j w b)]
          exact hf
        have hval : ctrlStepNat (2 ^ j.val + w.val) b = 1 := by
          unfold ctrlStepNat
          rw [hbto]
          have h0 : 2 ^ j.val + w.val ≠ 0 := by
            have : 1 ≤ 2 ^ j.val := Nat.one_le_pow j.val 2 (by norm_num)
            omega
          have hge : ¬ (2 * (2 ^ j.val + w.val) + bitNat b < 32768) := by
            have hw := w.isLt
            have hb := bitNat_lt_two b
            omega
          rw [if_neg h0, if_neg hge, hWval, hbridge]
          simp
        apply Fin.ext
        simp only [proj, ctrlStep, Fin.val_mk]
        rw [hval]
        simp [emptyPrefix]
      · have hf' : labelFirst (labelOf (sealWord j w b)) = false := by simpa using hf
        rw [syncStep_seal_false hj14 b hf']
        have hbridge : ctlFirstCoord (sealWord j w b).val = false := by
          rw [← labelFirst_labelOf (sealWord j w b)]
          exact hf'
        have hval : ctrlStepNat (2 ^ j.val + w.val) b = 0 := by
          unfold ctrlStepNat
          rw [hbto]
          have h0 : 2 ^ j.val + w.val ≠ 0 := by
            have : 1 ≤ 2 ^ j.val := Nat.one_le_pow j.val 2 (by norm_num)
            omega
          have hge : ¬ (2 * (2 ^ j.val + w.val) + bitNat b < 32768) := by
            have hw := w.isLt
            have hb := bitNat_lt_two b
            omega
          rw [if_neg h0, if_neg hge, hWval, hbridge]
          simp
        apply Fin.ext
        simp only [proj, ctrlStep, Fin.val_mk]
        rw [hval]
        rfl
  · -- 等待态
    rw [syncStep_wait]
    apply Fin.ext
    simp [proj, ctrlStep, ctrlStepNat, emptyPrefix]

theorem proj_feed (q : QS) (w : List Bool) :
    proj (syncFeed q w) = ctlFeed (proj q) w := by
  induction w generalizing q with
  | nil => rfl
  | cons b rest ih =>
    rw [syncFeed_cons]
    rw [show ctlFeed (proj q) (b :: rest) = ctlFeed (ctrlStep (proj q) b) rest from rfl]
    rw [ih (syncStep q b), proj_step]

theorem proj_eq_one_iff (q : QS) :
    proj q = 1 ↔ ∃ a : SyncQueue, q = .inl (a, emptyPrefix) := by
  constructor
  · intro h
    rcases q with ⟨a, p⟩ | w
    · obtain ⟨j, w⟩ := p
      have hv : 2 ^ j.val + w.val = 1 := by
        have := congrArg Fin.val h
        simpa [proj] using this
      have hj0 : j.val = 0 := by
        by_contra hne
        have h1 : 1 ≤ j.val := by omega
        have h2 : 2 ^ 1 ≤ 2 ^ j.val := Nat.pow_le_pow_right (by norm_num) h1
        norm_num at h2
        have := w.isLt
        omega
      have hw0 : w.val = 0 := by
        have hw := w.isLt
        have h1 : (2 : ℕ) ^ j.val = 1 := by rw [hj0]; norm_num
        omega
      have hp : (⟨j, w⟩ : SyncPrefix) = emptyPrefix := by
        apply prefix_eq_iff.mpr
        exact ⟨Fin.ext hj0, by simp [emptyPrefix, hw0]⟩
      refine ⟨a, ?_⟩
      rw [hp]
    · simp [proj] at h
  · rintro ⟨a, rfl⟩
    simp [proj, emptyPrefix]

/-- `k` 个 `1` 的前缀：`(k, 2^k - 1)`。 -/
def onesPrefix (k : ℕ) (hk : k ≤ 14) : SyncPrefix :=
  ⟨⟨k, by omega⟩, ⟨2 ^ k - 1, by
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by norm_num)
    exact Nat.sub_lt hpos (by norm_num)⟩⟩

theorem onesPrefix_zero : onesPrefix 0 (by norm_num) = emptyPrefix := by
  apply prefix_eq_iff.mpr
  exact ⟨rfl, by simp [onesPrefix, emptyPrefix]⟩

/-- 从普通空前缀状态喂 `k` 个 `1`（`k ≤ 14`）：前缀为 `(k, 2^k-1)`。 -/
theorem feed_ones_prefix (a : SyncQueue) (k : ℕ) (hk : k ≤ 14) :
    syncFeed (.inl (a, emptyPrefix)) (List.replicate k true) =
      .inl (a, onesPrefix k hk) := by
  induction k with
  | zero =>
    rw [onesPrefix_zero]
    simp [syncFeed]
  | succ k ih =>
    have hk' : k ≤ 14 := by omega
    rw [show List.replicate (k + 1) true = List.replicate k true ++ [true] by
      rw [show (k + 1 : ℕ) = k + 1 from rfl, List.replicate_succ']]
    rw [syncFeed_append, ih hk']
    rw [show syncFeed (.inl (a, onesPrefix k hk')) [true] =
        syncStep (.inl (a, onesPrefix k hk')) true from rfl]
    have hklt : (onesPrefix k hk').1.val < 14 := by
      simp [onesPrefix]
      omega
    rw [syncStep_normal_eq hklt true]
    have hpeq : (⟨⟨(onesPrefix k hk').1.val + 1, by omega⟩,
        ⟨2 * (onesPrefix k hk').2.val + bitNat true, by
          have hw := (onesPrefix k hk').2.isLt
          have hb := bitNat_lt_two true
          have h2 : 2 ^ ((onesPrefix k hk').1.val + 1) = 2 ^ (onesPrefix k hk').1.val * 2 :=
            pow_succ _ _
          rw [h2]
          omega⟩⟩ : SyncPrefix) = onesPrefix (k + 1) hk := by
      apply prefix_eq_iff.mpr
      constructor
      · apply Fin.ext
        simp [onesPrefix]
      · show 2 * (onesPrefix k hk').2.val + bitNat true = (onesPrefix (k + 1) hk).2.val
        simp only [onesPrefix, bitNat_true]
        rw [pow_succ, mul_comm]
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        omega
    rw [hpeq]

/-- 从普通空前缀喂 15 个 `1`：封出全 1 字 `2047`，不等待，前缀清空。 -/
theorem feedBlock15 (a : SyncQueue) :
    syncFeed (.inl (a, emptyPrefix)) (List.replicate 15 true) =
      .inl (shift 2047 a, emptyPrefix) := by
  have h14 := feed_ones_prefix a 14 (le_refl 14)
  rw [show List.replicate 15 true = List.replicate 14 true ++ [true] by
    rw [show (15 : ℕ) = 14 + 1 from rfl, List.replicate_succ']]
  rw [syncFeed_append, h14]
  rw [show syncFeed (.inl (a, onesPrefix 14 (le_refl 14))) [true] =
      syncStep (.inl (a, onesPrefix 14 (le_refl 14))) true from rfl]
  have hjval : (onesPrefix 14 (le_refl 14)).1.val = 14 := rfl
  have hwval : (onesPrefix 14 (le_refl 14)).2.val = 2 ^ 14 - 1 := rfl
  have hseal : sealWord (onesPrefix 14 (le_refl 14)).1
      (onesPrefix 14 (le_refl 14)).2 true = allOnes := by
    apply Fin.ext
    rw [sealWord_val, allOnes, hwval]
    norm_num
  have hlf : labelFirst (labelOf (sealWord (onesPrefix 14 (le_refl 14)).1
      (onesPrefix 14 (le_refl 14)).2 true)) = true := by
    rw [hseal, labelFirst_allOnes]
  have hlabel : labelOf (sealWord (onesPrefix 14 (le_refl 14)).1
      (onesPrefix 14 (le_refl 14)).2 true) = 2047 := by
    rw [hseal, labelOf_allOnes]
  rw [syncStep_seal_true (j := (onesPrefix 14 (le_refl 14)).1)
    (w := (onesPrefix 14 (le_refl 14)).2) hjval true hlf, hlabel]

/-- 压入 `k` 个全 1 标签后的队列：前 `k` 格为 `2047`，其余右移。 -/
def queueAfter (k : ℕ) (a : SyncQueue) : SyncQueue :=
  fun i => if h : i.val < k then 2047 else a ⟨i.val - k, by have := i.isLt; omega⟩

theorem queueAfter_zero (a : SyncQueue) : queueAfter 0 a = a := by
  funext i
  have hi : ¬ i.val < 0 := by omega
  simp [queueAfter, hi]

theorem shift_queueAfter (k : ℕ) (hk : k < 17) (a : SyncQueue) :
    shift 2047 (queueAfter k a) = queueAfter (k + 1) a := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [shift, queueAfter]
  · intro j
    have hj : j.val < 16 := j.isLt
    rw [shift_apply_succ]
    by_cases h : j.val < k
    · have h' : j.val + 1 < k + 1 := by omega
      rw [show queueAfter k a j.castSucc = 2047 from by simp [queueAfter, h]]
      rw [show queueAfter (k + 1) a j.succ = 2047 from by simp [queueAfter, h']]
    · have h' : ¬ (j.val + 1 < k + 1) := by omega
      rw [show queueAfter k a j.castSucc =
          a ⟨j.val - k, by have := j.isLt; omega⟩ from by simp [queueAfter, h]]
      rw [show queueAfter (k + 1) a j.succ =
          a ⟨j.val + 1 - (k + 1), by have := j.isLt; omega⟩ from by simp [queueAfter, h']]
      congr 1
      apply Fin.ext
      simp only [Fin.val_mk]
      omega

theorem queueAfter_17 (a : SyncQueue) : queueAfter 17 a = qResetQueue := by
  funext i
  have hi := i.isLt
  simp [queueAfter, qResetQueue, hi]

/-- 喂 `k` 块全 1（`k ≤ 17`）：队列变为 `queueAfter k a`，前缀清空。 -/
theorem feedBlock_k (k : ℕ) (hk : k ≤ 17) (a : SyncQueue) :
    syncFeed (.inl (a, emptyPrefix)) (List.replicate (15 * k) true) =
      .inl (queueAfter k a, emptyPrefix) := by
  induction k with
  | zero =>
    simp [syncFeed, queueAfter_zero]
  | succ k ih =>
    have hk' : k ≤ 17 := by omega
    rw [show 15 * (k + 1) = 15 * k + 15 by ring, List.replicate_add, syncFeed_append]
    rw [ih hk']
    rw [feedBlock15 (queueAfter k a)]
    rw [shift_queueAfter k (by omega)]

/-- 喂 `17` 块全 1：队列被 `2047` 完全覆盖，前缀清空。 -/
theorem feedBlock17 (a : SyncQueue) :
    syncFeed (.inl (a, emptyPrefix)) (List.replicate 255 true) =
      .inl (qResetQueue, emptyPrefix) := by
  have h := feedBlock_k 17 (le_refl 17) a
  rw [show 15 * 17 = 255 by norm_num] at h
  rw [h, queueAfter_17]

/-- **复位定理**：704 词 `syncWord` 把任意初态送到 `qReset`。 -/
theorem sync_reset (q : QS) : syncFeed q syncWord = qReset := by
  rw [show syncWord = beforeFlush ++ List.replicate 255 true from rfl]
  rw [syncFeed_append]
  have hproj : proj (syncFeed q beforeFlush) = 1 := by
    rw [proj_feed]
    exact beforeFlush_clean (proj q)
  obtain ⟨a, ha⟩ := (proj_eq_one_iff _).mp hproj
  rw [ha]
  exact feedBlock17 a




set_option maxHeartbeats 500000
set_option maxRecDepth 6000

/-! ## 十三、写入任意队列与前缀：强连通 -/

/-- 除以 2 的幂的二进制拆分。 -/
theorem div_pow_pred (w a : ℕ) (ha : 1 ≤ a) :
    w / 2 ^ (a - 1) = 2 * (w / 2 ^ a) + (w / 2 ^ (a - 1)) % 2 := by
  have h2 : 2 ^ a = 2 ^ (a - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel ha]
  rw [h2, ← Nat.div_div_eq_div_mul]
  have h := Nat.div_add_mod (w / 2 ^ (a - 1)) 2
  omega

/-- `w < 2^n` 时，`w / 2^(n-k) < 2^k`（`k ≤ n`）。 -/
theorem div_lt_pow {w n k : ℕ} (hw : w < 2 ^ n) (hk : k ≤ n) :
    w / 2 ^ (n - k) < 2 ^ k := by
  rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ (n - k))]
  have h2 : 2 ^ k * 2 ^ (n - k) = 2 ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  rw [h2]
  exact hw

/-- 坐标位转 `bitNat`。 -/
theorem bitNat_coord (W : Word15) (c : Fin 15) :
    bitNat (coord W c) = (W.val / 2 ^ (14 - c.val)) % 2 := by
  rw [coord_eq_div_mod]
  have hlt : (W.val / 2 ^ (14 - c.val)) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  by_cases h : (W.val / 2 ^ (14 - c.val)) % 2 = 1
  · simp [bitNat, h]
  · have h0 : (W.val / 2 ^ (14 - c.val)) % 2 = 0 := by omega
    simp [bitNat, h, h0]

theorem bitNat_decide_mod (x : ℕ) : bitNat (decide (x % 2 = 1)) = x % 2 := by
  have hlt : x % 2 < 2 := Nat.mod_lt _ (by norm_num)
  by_cases h : x % 2 = 1
  · simp [bitNat, h]
  · have h0 : x % 2 = 0 := by omega
    simp [bitNat, h, h0]

/-- 取 15 位字前 `k` 个坐标（坐标 1..k，老到新）的位词。 -/
def wordBitsTake (k : ℕ) (hk : k ≤ 15) (W : Word15) : List Bool :=
  List.ofFn (fun i : Fin k => coord W ⟨i.val, by have := i.isLt; omega⟩)

/-- 15 位字按坐标 1..15（老到新）展开的位词。 -/
def wordBits (W : Word15) : List Bool := wordBitsTake 15 (le_refl 15) W

theorem wordBitsTake_succ (k : ℕ) (hk : k + 1 ≤ 15) (W : Word15) :
    wordBitsTake (k + 1) hk W = wordBitsTake k (by omega) W ++ [coord W ⟨k, by omega⟩] := by
  unfold wordBitsTake
  rw [List.ofFn_succ_last]
  rfl

theorem wordBits_eq_14 (W : Word15) :
    wordBits W = wordBitsTake 14 (by norm_num) W ++ [coord W 14] := by
  unfold wordBits
  rw [wordBitsTake_succ 14 (by norm_num) W]
  rfl

/-- 从任意普通空前缀状态喂 `wordBitsTake k W`：前缀为 `(k, W / 2^(15-k))`。 -/
theorem feed_wordBitsTake (b : SyncQueue) (W : Word15) (k : ℕ) (hk : k ≤ 14) :
    syncFeed (.inl (b, emptyPrefix)) (wordBitsTake k (by omega) W) =
      .inl (b, ⟨⟨k, by omega⟩, ⟨W.val / 2 ^ (15 - k), div_lt_pow W.isLt (by omega)⟩⟩) := by
  induction k with
  | zero =>
    have hW : W.val / 2 ^ (15 - 0) = 0 := by
      rw [Nat.sub_zero]
      exact Nat.div_eq_of_lt W.isLt
    rw [show wordBitsTake 0 (by omega) W = [] from rfl, syncFeed_nil]
    apply congrArg (fun p : SyncPrefix => (Sum.inl (b, p) : QS))
    apply prefix_eq_iff.mpr
    exact ⟨rfl, by simp only [emptyPrefix, Fin.val_mk]; exact hW.symm⟩
  | succ k ih =>
    have hk' : k ≤ 14 := by omega
    have hstep := ih hk'
    rw [wordBitsTake_succ k (by omega) W, syncFeed_append, hstep]
    rw [show syncFeed (.inl (b, ⟨⟨k, by omega⟩,
        ⟨W.val / 2 ^ (15 - k), div_lt_pow W.isLt (by omega)⟩⟩)) [coord W ⟨k, by omega⟩] =
        syncStep (.inl (b, ⟨⟨k, by omega⟩,
          ⟨W.val / 2 ^ (15 - k), div_lt_pow W.isLt (by omega)⟩⟩)) (coord W ⟨k, by omega⟩) from rfl]
    have hklt : k < 14 := by omega
    rw [syncStep_normal_eq hklt (coord W ⟨k, by omega⟩)]
    apply congrArg (fun p : SyncPrefix => (Sum.inl (b, p) : QS))
    apply prefix_eq_iff.mpr
    constructor
    · apply Fin.ext
      rfl
    · show 2 * (W.val / 2 ^ (15 - k)) + bitNat (coord W ⟨k, by omega⟩) =
          W.val / 2 ^ (15 - (k + 1))
      rw [show 15 - (k + 1) = 15 - k - 1 by omega]
      rw [bitNat_coord W ⟨k, by omega⟩]
      have hsub : 14 - (⟨k, by omega⟩ : Fin 15).val = 15 - k - 1 := by
        simp only [Fin.val_mk]; omega
      rw [hsub]
      exact (div_pow_pred W.val (15 - k) (by omega)).symm

theorem feed_wordBits_true (b : SyncQueue) (W : Word15)
    (hf : labelFirst (labelOf W) = true) :
    syncFeed (.inl (b, emptyPrefix)) (wordBits W) =
      .inl (shift (labelOf W) b, emptyPrefix) := by
  rw [wordBits_eq_14, syncFeed_append]
  have h14 := feed_wordBitsTake b W 14 (le_refl 14)
  rw [h14]
  have hw14 : (⟨W.val / 2 ^ (15 - 14), div_lt_pow W.isLt (by omega)⟩ :
      Fin (2 ^ (⟨14, by omega⟩ : Fin 15).val)) = halfWord W := by
    apply Fin.ext
    rfl
  rw [hw14]
  have hseal : sealWord (⟨14, by omega⟩ : Fin 15) (halfWord W) (coord W 14) = W := by
    apply Fin.ext
    rw [sealWord_val]
    show 2 * (halfWord W).val + bitNat (coord W 14) = W.val
    rw [halfWord_val, bitNat_coord W (14 : Fin 15)]
    have hsub : 14 - (14 : Fin 15).val = 0 := rfl
    rw [hsub, Nat.pow_zero, Nat.div_one]
    have hdm := Nat.div_add_mod W.val 2
    omega
  have hlf : labelFirst (labelOf (sealWord (⟨14, by omega⟩ : Fin 15) (halfWord W) (coord W 14))) = true := by
    rw [hseal]; exact hf
  rw [show syncFeed (.inl (b, ⟨⟨14, by omega⟩, halfWord W⟩)) [coord W 14] =
      syncStep (.inl (b, ⟨⟨14, by omega⟩, halfWord W⟩)) (coord W 14) from rfl]
  rw [syncStep_seal_true (j := (⟨14, by omega⟩ : Fin 15)) (w := halfWord W) rfl (coord W 14) hlf,
    hseal]

theorem feed_wordBits_false (b : SyncQueue) (W : Word15)
    (hf : labelFirst (labelOf W) = false) :
    syncFeed (.inl (b, emptyPrefix)) (wordBits W) =
      .inr ⟨shift (labelOf W) b, by rw [shift_apply_zero]; exact hf⟩ := by
  rw [wordBits_eq_14, syncFeed_append]
  have h14 := feed_wordBitsTake b W 14 (le_refl 14)
  rw [h14]
  have hw14 : (⟨W.val / 2 ^ (15 - 14), div_lt_pow W.isLt (by omega)⟩ :
      Fin (2 ^ (⟨14, by omega⟩ : Fin 15).val)) = halfWord W := by
    apply Fin.ext
    rfl
  rw [hw14]
  have hseal : sealWord (⟨14, by omega⟩ : Fin 15) (halfWord W) (coord W 14) = W := by
    apply Fin.ext
    rw [sealWord_val]
    show 2 * (halfWord W).val + bitNat (coord W 14) = W.val
    rw [halfWord_val, bitNat_coord W (14 : Fin 15)]
    have hsub : 14 - (14 : Fin 15).val = 0 := rfl
    rw [hsub, Nat.pow_zero, Nat.div_one]
    have hdm := Nat.div_add_mod W.val 2
    omega
  have hlf : labelFirst (labelOf (sealWord (⟨14, by omega⟩ : Fin 15) (halfWord W) (coord W 14))) = false := by
    rw [hseal]; exact hf
  rw [show syncFeed (.inl (b, ⟨⟨14, by omega⟩, halfWord W⟩)) [coord W 14] =
      syncStep (.inl (b, ⟨⟨14, by omega⟩, halfWord W⟩)) (coord W 14) from rfl]
  rw [syncStep_seal_false (j := (⟨14, by omega⟩ : Fin 15)) (w := halfWord W) rfl (coord W 14) hlf]
  apply congrArg Sum.inr
  apply Subtype.ext
  show shift (labelOf (sealWord (⟨14, by omega⟩ : Fin 15) (halfWord W) (coord W 14))) b =
    shift (labelOf W) b
  rw [hseal]

/-- 写一个块并保证回到普通空前缀：等待时补一个废位。 -/
noncomputable def writeWord (W : Word15) : List Bool :=
  if labelFirst (labelOf W) = true then wordBits W else wordBits W ++ [false]

theorem feed_writeWord (b : SyncQueue) (W : Word15) :
    syncFeed (.inl (b, emptyPrefix)) (writeWord W) =
      .inl (shift (labelOf W) b, emptyPrefix) := by
  by_cases hf : labelFirst (labelOf W) = true
  · have hw : writeWord W = wordBits W := by
      unfold writeWord
      rw [if_pos hf]
    rw [hw]
    exact feed_wordBits_true b W hf
  · have hf' : labelFirst (labelOf W) = false := by simpa using hf
    have hw : writeWord W = wordBits W ++ [false] := by
      unfold writeWord
      rw [if_neg hf]
    rw [hw, syncFeed_append, feed_wordBits_false b W hf']
    simp [syncFeed, syncStep_wait]

/-- 按从老到新的顺序写 `n` 个块（写的是 `a` 的第 `17-n` 到第 `17` 格标签）。 -/
noncomputable def queueBlocks (a : SyncQueue) : ℕ → List Bool
  | 0 => []
  | n + 1 => queueBlocks a n ++ writeWord (decode (a ⟨16 - n, by omega⟩))

/-- 写 `n` 块后队列：前 `n` 格为 `a` 的最老 `n` 个标签按序移入，其余为旧队列 `b`。 -/
def wqAfter (n : ℕ) (a b : SyncQueue) : SyncQueue :=
  fun i => if h : i.val < n then a ⟨17 - n + i.val, by have := i.isLt; omega⟩
    else b ⟨i.val - n, by have := i.isLt; omega⟩

theorem wqAfter_zero (a b : SyncQueue) : wqAfter 0 a b = b := by
  funext i
  have hi : ¬ i.val < 0 := by omega
  simp [wqAfter, hi]

theorem shift_wqAfter (n : ℕ) (hn : n < 17) (a b : SyncQueue) :
    shift (a ⟨16 - n, by omega⟩) (wqAfter n a b) = wqAfter (n + 1) a b := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp only [shift_apply_zero, wqAfter]
    have h0 : (0 : Fin 17).val < n + 1 := by simp
    rw [dif_pos h0]
    congr 1
    apply Fin.ext
    simp only [Fin.val_mk]
    omega
  · intro k
    have hk : k.val < 16 := k.isLt
    rw [shift_apply_succ]
    by_cases h : k.val < n
    · have h' : k.val + 1 < n + 1 := by omega
      rw [show wqAfter n a b k.castSucc = a ⟨17 - n + k.val, by have := k.isLt; omega⟩ from by
        simp [wqAfter, h]]
      rw [show wqAfter (n + 1) a b k.succ = a ⟨17 - (n + 1) + (k.val + 1), by have := k.isLt; omega⟩ from by
        simp [wqAfter, h']]
      congr 1
      apply Fin.ext
      simp only [Fin.val_mk]
      omega
    · have h' : ¬ (k.val + 1 < n + 1) := by omega
      rw [show wqAfter n a b k.castSucc = b ⟨k.val - n, by have := k.isLt; omega⟩ from by
        simp [wqAfter, h]]
      rw [show wqAfter (n + 1) a b k.succ = b ⟨k.val + 1 - (n + 1), by have := k.isLt; omega⟩ from by
        simp [wqAfter, h']]
      congr 1
      apply Fin.ext
      simp only [Fin.val_mk]
      omega

theorem wqAfter_17 (a b : SyncQueue) : wqAfter 17 a b = a := by
  funext i
  have hi := i.isLt
  simp [wqAfter, hi]

theorem feed_queueBlocks (n : ℕ) (hn : n ≤ 17) (a b : SyncQueue) :
    syncFeed (.inl (b, emptyPrefix)) (queueBlocks a n) = .inl (wqAfter n a b, emptyPrefix) := by
  induction n with
  | zero =>
    simp [queueBlocks, syncFeed, wqAfter_zero]
  | succ n ih =>
    have hn' : n ≤ 17 := by omega
    rw [queueBlocks, syncFeed_append, ih hn']
    rw [feed_writeWord (wqAfter n a b) (decode (a ⟨16 - n, by omega⟩)), labelOf_decode]
    rw [shift_wqAfter n (by omega)]

/-- 前缀 `(j,w)` 的位词（从老到新）。 -/
def prefixBits (j : Fin 15) (w : Fin (2 ^ j.val)) : List Bool :=
  List.ofFn (fun i : Fin j.val => decide ((w.val / 2 ^ (j.val - 1 - i.val)) % 2 = 1))

theorem prefixBits_eq_take (j : Fin 15) (w : Fin (2 ^ j.val)) :
    prefixBits j w = List.ofFn (fun i : Fin j.val =>
      decide ((w.val / 2 ^ (j.val - 1 - i.val)) % 2 = 1)) := rfl

/-- `prefixBits` 的前 `k` 位。 -/
def prefixBitsTake (j : Fin 15) (w : Fin (2 ^ j.val)) (k : ℕ) (hk : k ≤ j.val) : List Bool :=
  List.ofFn (fun i : Fin k => decide ((w.val / 2 ^ (j.val - 1 - i.val)) % 2 = 1))

theorem prefixBitsTake_succ (j : Fin 15) (w : Fin (2 ^ j.val)) (k : ℕ) (hk : k + 1 ≤ j.val) :
    prefixBitsTake j w (k + 1) hk =
      prefixBitsTake j w k (by omega) ++
        [decide ((w.val / 2 ^ (j.val - 1 - k)) % 2 = 1)] := by
  unfold prefixBitsTake
  rw [List.ofFn_succ_last]
  rfl

/-- 从任意普通空前缀状态喂前 `k` 位：前缀为 `(k, w / 2^(j-k))`。 -/
theorem feed_prefixBitsTake (b : SyncQueue) (j : Fin 15) (w : Fin (2 ^ j.val)) (k : ℕ)
    (hk : k ≤ j.val) :
    syncFeed (.inl (b, emptyPrefix)) (prefixBitsTake j w k hk) =
      .inl (b, ⟨⟨k, by omega⟩, ⟨w.val / 2 ^ (j.val - k), div_lt_pow w.isLt hk⟩⟩) := by
  induction k with
  | zero =>
    have hW : w.val / 2 ^ (j.val - 0) = 0 := by
      rw [Nat.sub_zero]
      exact Nat.div_eq_of_lt w.isLt
    rw [show prefixBitsTake j w 0 (by omega) = [] from rfl, syncFeed_nil]
    apply congrArg (fun p : SyncPrefix => (Sum.inl (b, p) : QS))
    apply prefix_eq_iff.mpr
    exact ⟨rfl, by simp only [emptyPrefix, Fin.val_mk]; exact hW.symm⟩
  | succ k ih =>
    have hk' : k ≤ j.val := by omega
    have hstep := ih hk'
    rw [prefixBitsTake_succ j w k (by omega), syncFeed_append, hstep]
    rw [show syncFeed (.inl (b, ⟨⟨k, by omega⟩,
        ⟨w.val / 2 ^ (j.val - k), div_lt_pow w.isLt hk'⟩⟩))
        [decide ((w.val / 2 ^ (j.val - 1 - k)) % 2 = 1)] =
        syncStep (.inl (b, ⟨⟨k, by omega⟩,
          ⟨w.val / 2 ^ (j.val - k), div_lt_pow w.isLt hk'⟩⟩))
          (decide ((w.val / 2 ^ (j.val - 1 - k)) % 2 = 1)) from rfl]
    have hklt : k < 14 := by have := j.isLt; omega
    rw [syncStep_normal_eq hklt (decide ((w.val / 2 ^ (j.val - 1 - k)) % 2 = 1))]
    apply congrArg (fun p : SyncPrefix => (Sum.inl (b, p) : QS))
    apply prefix_eq_iff.mpr
    constructor
    · apply Fin.ext
      rfl
    · show 2 * (w.val / 2 ^ (j.val - k)) +
          bitNat (decide ((w.val / 2 ^ (j.val - 1 - k)) % 2 = 1)) =
        w.val / 2 ^ (j.val - (k + 1))
      rw [bitNat_decide_mod]
      have hk1 : 1 ≤ j.val - k := by omega
      have h := div_pow_pred w.val (j.val - k) hk1
      have hsub : j.val - 1 - k = j.val - k - 1 := by omega
      rw [hsub, show j.val - (k + 1) = j.val - k - 1 by omega]
      omega

theorem feed_prefixBits (b : SyncQueue) (j : Fin 15) (w : Fin (2 ^ j.val)) :
    syncFeed (.inl (b, emptyPrefix)) (prefixBits j w) = .inl (b, ⟨j, w⟩) := by
  change syncFeed (.inl (b, emptyPrefix)) (prefixBitsTake j w j.val (le_refl _)) = .inl (b, ⟨j, w⟩)
  rw [feed_prefixBitsTake b j w j.val (le_refl _)]
  apply congrArg (fun p : SyncPrefix => (Sum.inl (b, p) : QS))
  apply prefix_eq_iff.mpr
  constructor
  · apply Fin.ext
    rfl
  · show w.val / 2 ^ (j.val - j.val) = w.val
    rw [Nat.sub_self, Nat.pow_zero, Nat.div_one]

/-- 从 `qReset` 可达任意普通态。 -/
theorem qReset_reach_normal (a : SyncQueue) (j : Fin 15) (w : Fin (2 ^ j.val)) :
    syncFeed qReset (queueBlocks a 17 ++ prefixBits j w) = .inl (a, ⟨j, w⟩) := by
  rw [show qReset = (.inl (qResetQueue, emptyPrefix) : QS) from rfl]
  rw [syncFeed_append]
  rw [feed_queueBlocks 17 (le_refl 17) a qResetQueue, wqAfter_17]
  exact feed_prefixBits a j w

/-- 从 `qReset` 可达任意等待态。 -/
theorem qReset_reach_wait (w : SyncWait) :
    syncFeed qReset (queueBlocks w.1 16 ++ wordBits (decode (w.1 0))) = .inr w := by
  rw [show qReset = (.inl (qResetQueue, emptyPrefix) : QS) from rfl]
  rw [syncFeed_append]
  rw [feed_queueBlocks 16 (by norm_num) w.1 qResetQueue]
  rw [feed_wordBits_false (wqAfter 16 w.1 qResetQueue) (decode (w.1 0))
    (by rw [labelOf_decode]; exact w.2)]
  have hshift : shift (labelOf (decode (w.1 0))) (wqAfter 16 w.1 qResetQueue) = w.1 := by
    rw [labelOf_decode]
    funext i
    refine Fin.cases ?_ ?_ i
    · simp [shift, wqAfter]
    · intro k
      have hk : k.val < 16 := k.isLt
      rw [shift_apply_succ]
      have hcond : k.castSucc.val < 16 := k.isLt
      have hX : (⟨17 - 16 + k.val, by have := k.isLt; omega⟩ : Fin 17) = k.succ := by
        apply Fin.ext
        simp only [Fin.val_mk, Fin.val_succ]
        omega
      rw [show wqAfter 16 w.1 qResetQueue k.castSucc = w.1 k.succ from by
        rw [show wqAfter 16 w.1 qResetQueue k.castSucc =
            w.1 ⟨17 - 16 + k.val, by have := k.isLt; omega⟩ from by
          simp [wqAfter, hcond]]
        rw [hX]]
  have hres : shift (labelOf (decode (w.1 0))) (wqAfter 16 w.1 qResetQueue) = w.1 := hshift
  apply congrArg Sum.inr
  apply Subtype.ext
  exact hres

/-- 从 `qReset` 可达任意状态。 -/
theorem qReset_reach (q : QS) : ∃ w : List Bool, syncFeed qReset w = q := by
  rcases q with ⟨a, p⟩ | w
  · obtain ⟨j, w⟩ := p
    exact ⟨queueBlocks a 17 ++ prefixBits j w, qReset_reach_normal a j w⟩
  · exact ⟨queueBlocks w.1 16 ++ wordBits (decode (w.1 0)), qReset_reach_wait w⟩

/-- 喂词可达蕴含 `ReflTransGen` 可达。 -/
theorem reach_of_feed {p q : QS} {w : List Bool} (h : syncFeed p w = q) :
    Relation.ReflTransGen (fun a b => syncStep0 a = b ∨ syncStep1 a = b) p q := by
  induction w generalizing p with
  | nil =>
    simp only [syncFeed_nil] at h
    subst h
    exact Relation.ReflTransGen.refl
  | cons b rest ih =>
    rw [syncFeed_cons] at h
    have hb : (fun a b => syncStep0 a = b ∨ syncStep1 a = b) p (syncStep p b) := by
      cases b
      · left; rfl
      · right; rfl
    exact Relation.ReflTransGen.head hb (ih h)

/-- **强连通**：等待机（`syncStep0/1`）强连通。 -/
theorem sync_stronglyConnected : QStronglyConnected syncStep0 syncStep1 := by
  intro p q
  have h1 : Relation.ReflTransGen (fun a b => syncStep0 a = b ∨ syncStep1 a = b) p qReset :=
    reach_of_feed (sync_reset p)
  obtain ⟨w, hw⟩ := qReset_reach q
  exact h1.trans (reach_of_feed hw)


end MathlibEnv.V6R22.Sync
