/-
# MathlibEnv.V6R23.SyncBlock

V6R23 P1-E（`e-sync`）：**同步旗标+正文块机**的有限控制、公共同步词、强连通、平稳律与同机逐滞后下界。

参数：`n ≥ 1`（正文位数）、`k ≥ 2`、`K ≥ 1`（队列槽数）、满射 `f : (Fin n → Bool) → Fin k`，`L = n + 1`。
每块先读 1 位公平旗标 `φ`，再读 `n` 位正文 `y`，封存 `(φ, f y)`；`φ = 0` 时封块后进入等待态并额外
消费/丢弃 1 位（跳过位），`φ = 1` 时立即开始新块。队列保留最近 `K` 个 `(旗标, 标签)` 对
（槽 `0` 最新）。普通态记录当前块已读的 `0..n` 位真实前缀；合法等待态要求队列最新旗标为 `0`。

本文件内容：
1. 状态类型、单步转移、状态数 `≤ (2k)^K * 2^{n+1}`（精确公式见 `card_syncQ`）；
2. 候选同步词 `1^{L+1} (0 1^L)^{L-1} 1^{K L}` 的唯一终态 `qStar`、强连通；
3. 逐态正平稳律 `syncPi` 与一步不变；
4. 定位读头 `g`、条件均值恒等式 `u_m = π · g_m`（`1 ≤ m ≤ K L`）、
   同机逐滞后下界 `∀ 1 ≤ m ≤ K L, Λ(m) ≥ blockW f / (n + 3/2)`，
   以及旗标加强 `Λ(m) ≥ (1 + blockW f) / (n + 3/2)`（对 `n ≤ m ≤ K L`）。

主声明见文件末尾汇总。本文件不使用占位证明或非安全特性。
-/
import Mathlib
import MathlibEnv.V6R22.Rate
import MathlibEnv.V6R22.RateC

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R23
namespace SyncBlock

open MathlibEnv.V6R22
open MathlibEnv.V6R22.RateBlock

variable {n k K : ℕ}

/-! ## 一、状态类型、转移与状态数 -/

/-- 队列：`Fin K → Bool × Fin k`，下标 `0` 最新、`K-1` 最老。 -/
abbrev Queue (k K : ℕ) := Fin K → Bool × Fin k

/-- 合法等待队列：最新（下标 0）旗标为 `0`。 -/
def WaitLegit (a : Queue k K) : Prop := ∀ i : Fin K, i.val = 0 → (a i).1 = false

instance (a : Queue k K) : Decidable (WaitLegit a) := by
  unfold WaitLegit
  infer_instance

/-- 合法等待态队列（子类型）。 -/
abbrev WaitQ (k K : ℕ) := {a : Queue k K // WaitLegit a}

/-- 控制状态（阶段）：`fresh`（块间，等待读旗标）、`wait`（等待丢弃位）、
`run φ w`（已读旗标 `φ` 与 `j = |w|` 位正文前缀，`j : Fin n`）。 -/
inductive Ctl (n : ℕ) where
  | fresh : Ctl n
  | wait : Ctl n
  | run : Bool → Prefix n → Ctl n
  deriving DecidableEq, Fintype

/-- 同步旗标块机状态：普通态（`fresh` / `run`，队列任意）或合法等待态。 -/
inductive SyncQ (n k K : ℕ) where
  | fresh (a : Queue k K) : SyncQ n k K
  | run (φ : Bool) (w : Prefix n) (a : Queue k K) : SyncQ n k K
  | wait (a : WaitQ k K) : SyncQ n k K
  deriving DecidableEq

/-- 状态与和类型 `Queue ⊕ (Bool × Prefix × Queue) ⊕ WaitQ` 的等价。 -/
def syncQEquiv : SyncQ n k K ≃ (Queue k K ⊕ (Bool × Prefix n × Queue k K)) ⊕ WaitQ k K where
  toFun
    | .fresh a => .inl (.inl a)
    | .run φ w a => .inl (.inr (φ, w, a))
    | .wait a => .inr a
  invFun
    | .inl (.inl a) => .fresh a
    | .inl (.inr (φ, w, a)) => .run φ w a
    | .inr a => .wait a
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro ((_ | _) | _) <;> rfl

instance : Fintype (SyncQ n k K) :=
  Fintype.ofEquiv ((Queue k K ⊕ (Bool × Prefix n × Queue k K)) ⊕ WaitQ k K) syncQEquiv.symm

/-- 队首压入 `x`：新 `x` 在槽 `0`，旧 `a i` 移到 `i+1`，旧最老被丢弃。 -/
def pushPair (x : Bool × Fin k) (a : Queue k K) : Queue k K :=
  fun i => if h : i.val = 0 then x else a ⟨i.val - 1, by have := i.isLt; omega⟩

@[simp] theorem pushPair_zero (x : Bool × Fin k) (a : Queue k K) {i : Fin K} (hi : i.val = 0) :
    pushPair x a i = x := by simp [pushPair, hi]

theorem pushPair_pos (x : Bool × Fin k) (a : Queue k K) {i : Fin K} (hi : i.val ≠ 0) :
    pushPair x a i = a ⟨i.val - 1, by have := i.isLt; omega⟩ := by
  simp [pushPair, hi]

theorem pushPair_waitLegit (x : Bool × Fin k) (hx : x.1 = false) (a : Queue k K) :
    WaitLegit (pushPair x a) := by
  intro i hi
  rw [pushPair_zero x a hi, hx]

/-- 封块时的长度 `n` 词：前缀 `w` 后追加 `b`。 -/
def sealWord (w : Prefix n) (b : Bool) : Fin n → Bool :=
  sealWordFrom (n := n) w.2 b

/-- 全 1 的词。 -/
def allOnes (n : ℕ) : Fin n → Bool := fun _ => true

/-- 全 1 前缀（长度 `j`）。 -/
abbrev onesP (j : Fin n) : Prefix n := ⟨j, fun _ => true⟩

/-- 空前缀（`n ≥ 1`）。 -/
def emptyP (hn : 1 ≤ n) : Prefix n := emptyPrefix hn

theorem emptyP_eq_onesP_zero (hn : 1 ≤ n) : emptyP hn = onesP (n := n) ⟨0, hn⟩ := by
  refine prefix_ext rfl ?_
  intro i
  exact Fin.elim0 i

theorem snoc_onesP {j : Fin n} (h : j.val + 1 < n) :
    Fin.snoc (onesP j).2 true = (onesP (n := n) ⟨j.val + 1, h⟩).2 := by
  funext i
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · rw [Fin.snoc_last]
  · rw [Fin.snoc_castSucc]

theorem sealWord_onesP_true (j : Fin n) : sealWord (onesP j) true = allOnes n := by
  funext i
  unfold sealWord sealWordFrom allOnes
  split_ifs <;> rfl

/-- 一步转移。 -/
def step (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (b : Bool) : SyncQ n k K → SyncQ n k K
  | .fresh a => .run b (emptyP hn) a
  | .run φ w a =>
      if h : w.1.val + 1 < n then
        .run φ ⟨⟨w.1.val + 1, h⟩, Fin.snoc w.2 b⟩ a
      else
        let x : Bool × Fin k := (φ, f (sealWord w b))
        let a' := pushPair x a
        if hφ : φ then .fresh a' else .wait ⟨a', pushPair_waitLegit x (by simp [x, hφ]) a⟩
  | .wait a => .fresh a.1

/-- 输入 `false` 的转移。 -/
def step0 (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) : SyncQ n k K → SyncQ n k K := step hn f false

/-- 输入 `true` 的转移。 -/
def step1 (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) : SyncQ n k K → SyncQ n k K := step hn f true

@[simp] theorem step0_unfold (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (q : SyncQ n k K) :
    step0 hn f q = step hn f false q := rfl

@[simp] theorem step1_unfold (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (q : SyncQ n k K) :
    step1 hn f q = step hn f true q := rfl

@[simp] theorem step_fresh (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (b : Bool) (a : Queue k K) :
    step hn f b (.fresh a) = .run b (emptyP hn) a := rfl

theorem step_run_append (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) {φ : Bool} {j : Fin n}
    {w : Fin j.val → Bool} (h : j.val + 1 < n) (a : Queue k K) (b : Bool) :
    step hn f b (.run φ ⟨j, w⟩ a) =
      .run φ ⟨⟨j.val + 1, h⟩, Fin.snoc w b⟩ a := by
  unfold step
  simp only
  rw [dif_pos h]

theorem step_run_seal (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) {φ : Bool} {j : Fin n}
    {w : Fin j.val → Bool} (h : ¬ j.val + 1 < n) (a : Queue k K) (b : Bool) :
    step hn f b (.run φ ⟨j, w⟩ a) =
      if hφ : φ then
        .fresh (pushPair (φ, f (sealWord (n := n) ⟨j, w⟩ b)) a)
      else
        .wait ⟨pushPair (φ, f (sealWord (n := n) ⟨j, w⟩ b)) a,
          pushPair_waitLegit (φ, f (sealWord (n := n) ⟨j, w⟩ b)) (by simp [hφ]) a⟩ := by
  unfold step
  simp only
  rw [dif_neg h]

@[simp] theorem step_wait (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (b : Bool) (a : WaitQ k K) :
    step hn f b (.wait a) = .fresh a.1 := rfl

/-! ## 二、基数与状态数 -/

theorem card_prefix_fiber (j : Fin n) : Fintype.card (Fin j.val → Bool) = 2 ^ j.val := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

theorem sum_two_pow_fin (n : ℕ) : (∑ j : Fin n, 2 ^ j.val) = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, pow_succ]
    omega

theorem card_prefix (n : ℕ) : Fintype.card (Prefix n) = 2 ^ n - 1 := by
  unfold Prefix
  rw [Fintype.card_sigma]
  simp only [card_prefix_fiber]
  exact sum_two_pow_fin n

theorem card_queue (k K : ℕ) : Fintype.card (Queue k K) = (2 * k) ^ K := by
  unfold Queue
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin]

/-- `Ctl n ≃ Unit ⊕ Unit ⊕ (Bool × Prefix n)`。 -/
def ctlEquiv : Ctl n ≃ Unit ⊕ Unit ⊕ (Bool × Prefix n) where
  toFun
    | .fresh => .inl ()
    | .wait => .inr (.inl ())
    | .run φ w => .inr (.inr (φ, w))
  invFun
    | .inl () => .fresh
    | .inr (.inl ()) => .wait
    | .inr (.inr (φ, w)) => .run φ w
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

theorem card_ctl (n : ℕ) : Fintype.card (Ctl n) = 2 ^ (n + 1) := by
  rw [Fintype.card_congr ctlEquiv]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_bool,
    card_prefix]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h2n : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    rw [pow_succ]
    omega

/-- `{x : Bool × Fin k // x.1 = false} ≃ Fin k`。 -/
def waitFlagEquiv (k : ℕ) : {x : Bool × Fin k // x.1 = false} ≃ Fin k where
  toFun x := x.1.2
  invFun a := ⟨(false, a), rfl⟩
  left_inv x := by
    obtain ⟨⟨φ, a⟩, hx⟩ := x
    simp only at hx
    subst hx
    rfl
  right_inv a := rfl

theorem card_waitFlag (k : ℕ) : Fintype.card {x : Bool × Fin k // x.1 = false} = k := by
  rw [Fintype.card_congr (waitFlagEquiv k), Fintype.card_fin]

/-- `WaitQ k (K+1) ≃ {x : Bool × Fin k // x.1 = false} × (Fin K → Bool × Fin k)`。 -/
def waitQEquivSucc (k K : ℕ) :
    WaitQ k (K + 1) ≃ {x : Bool × Fin k // x.1 = false} × (Fin K → Bool × Fin k) where
  toFun a := (⟨a.1 0, a.2 0 rfl⟩, fun i : Fin K => a.1 i.succ)
  invFun p :=
    ⟨fun i => Fin.cases p.1.1 p.2 i, by
      intro i hi
      have h0 : i = 0 := Fin.ext hi
      subst h0
      simpa using p.1.2⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro i'
      simp
  right_inv p := by
    obtain ⟨⟨⟨φ, a⟩, hx⟩, g⟩ := p
    simp only at hx
    subst hx
    apply Prod.ext
    · apply Subtype.ext; simp
    · funext i; simp

theorem card_waitQ_succ (k K : ℕ) : Fintype.card (WaitQ k (K + 1)) = k * (2 * k) ^ K := by
  rw [Fintype.card_congr (waitQEquivSucc k K), Fintype.card_prod, card_waitFlag,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

theorem card_waitQ {K : ℕ} (hK : 1 ≤ K) : Fintype.card (WaitQ k K) = k * (2 * k) ^ (K - 1) := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  simpa using card_waitQ_succ k K'

/-- **状态数公式**：`(2k)^K * (2^{n+1} - 1) + k * (2k)^{K-1}`。 -/
theorem card_syncQ (hn : 1 ≤ n) (hK : 1 ≤ K) :
    Fintype.card (SyncQ n k K) = (2 * k) ^ K * (2 ^ (n + 1) - 1) + k * (2 * k) ^ (K - 1) := by
  rw [Fintype.card_congr syncQEquiv]
  have h1 : Fintype.card (Queue k K ⊕ (Bool × Prefix n × Queue k K)) =
      (2 * k) ^ K + 2 * ((2 ^ n - 1) * (2 * k) ^ K) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
      card_prefix, card_queue]
  rw [Fintype.card_sum, h1, card_waitQ hK]
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  rw [h2]
  have hsub : 2 * 2 ^ n - 1 = 1 + 2 * (2 ^ n - 1) := by omega
  rw [hsub]
  ring

/-- **状态数上界**：`#Q ≤ (2k)^K * 2^{n+1}`。 -/
theorem card_syncQ_le (hn : 1 ≤ n) (hK : 1 ≤ K) :
    Fintype.card (SyncQ n k K) ≤ (2 * k) ^ K * 2 ^ (n + 1) := by
  rw [card_syncQ hn hK]
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  have hpow : (2 * k) ^ (K' + 1) = (2 * k) * (2 * k) ^ K' := by rw [pow_succ, mul_comm]
  have hmid : k * (2 * k) ^ K' * 2 = (2 * k) ^ (K' + 1) := by rw [hpow]; ring
  have hle1 : k * (2 * k) ^ K' ≤ (2 * k) ^ (K' + 1) := by
    calc k * (2 * k) ^ K' ≤ k * (2 * k) ^ K' * 2 := by omega
      _ = (2 * k) ^ (K' + 1) := hmid
  have hsub : 2 ^ (n + 1) - 1 + 1 = 2 ^ (n + 1) := by
    have : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    omega
  rw [show K' + 1 - 1 = K' by omega]
  calc (2 * k) ^ (K' + 1) * (2 ^ (n + 1) - 1) + k * (2 * k) ^ K'
      ≤ (2 * k) ^ (K' + 1) * (2 ^ (n + 1) - 1) + (2 * k) ^ (K' + 1) := by
        exact Nat.add_le_add_left hle1 _
    _ = (2 * k) ^ (K' + 1) * ((2 ^ (n + 1) - 1) + 1) := by ring
    _ = (2 * k) ^ (K' + 1) * 2 ^ (n + 1) := by rw [hsub]

/-! ## 三、控制层：状态、喂词与同步段 -/

/-- 状态的控制分量。 -/
def ctlOf : SyncQ n k K → Ctl n
  | .fresh _ => .fresh
  | .run φ w _ => .run φ w
  | .wait _ => .wait

/-- 控制层一步转移。 -/
def ctlStep (hn : 1 ≤ n) (b : Bool) : Ctl n → Ctl n
  | .fresh => .run b (emptyP hn)
  | .wait => .fresh
  | .run φ w =>
      if h : w.1.val + 1 < n then .run φ ⟨⟨w.1.val + 1, h⟩, Fin.snoc w.2 b⟩
      else if φ then .fresh else .wait

theorem ctlOf_step (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (b : Bool) (q : SyncQ n k K) :
    ctlOf (step hn f b q) = ctlStep hn b (ctlOf q) := by
  cases q with
  | fresh a => rfl
  | wait a => rfl
  | run φ w a =>
      obtain ⟨j, w⟩ := w
      unfold ctlOf step ctlStep
      dsimp only
      by_cases h : j.val + 1 < n
      · rw [dif_pos h, dif_pos h]
      · rw [dif_neg h, dif_neg h]
        cases φ <;> rfl

/-- 按词喂入状态。 -/
def feed (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) :
    SyncQ n k K → List Bool → SyncQ n k K
  | q, [] => q
  | q, b :: l => feed hn f (step hn f b q) l

/-- 按词喂入控制状态。 -/
def feedCtl (hn : 1 ≤ n) : Ctl n → List Bool → Ctl n
  | c, [] => c
  | c, b :: l => feedCtl hn (ctlStep hn b c) l

@[simp] theorem feed_nil (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (q : SyncQ n k K) :
    feed hn f q [] = q := rfl

@[simp] theorem feed_cons (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (q : SyncQ n k K)
    (b : Bool) (l : List Bool) : feed hn f q (b :: l) = feed hn f (step hn f b q) l := rfl

@[simp] theorem feedCtl_nil (hn : 1 ≤ n) (c : Ctl n) : feedCtl hn c [] = c := rfl

@[simp] theorem feedCtl_cons (hn : 1 ≤ n) (c : Ctl n) (b : Bool) (l : List Bool) :
    feedCtl hn c (b :: l) = feedCtl hn (ctlStep hn b c) l := rfl

theorem feed_append (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (q : SyncQ n k K)
    (l₁ l₂ : List Bool) :
    feed hn f q (l₁ ++ l₂) = feed hn f (feed hn f q l₁) l₂ := by
  induction l₁ generalizing q with
  | nil => simp
  | cons b l ih => simp [feed, ih]

theorem feedCtl_append (hn : 1 ≤ n) (c : Ctl n) (l₁ l₂ : List Bool) :
    feedCtl hn c (l₁ ++ l₂) = feedCtl hn (feedCtl hn c l₁) l₂ := by
  induction l₁ generalizing c with
  | nil => simp
  | cons b l ih => simp [feedCtl, ih]

theorem ctlOf_feed (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (q : SyncQ n k K)
    (l : List Bool) : ctlOf (feed hn f q l) = feedCtl hn (ctlOf q) l := by
  induction l generalizing q with
  | nil => rfl
  | cons b l ih =>
      simp only [feed_cons, feedCtl_cons]
      rw [ih, ctlOf_step]

/-- 全 1 词 `1^t`。 -/
def ones (t : ℕ) : List Bool := List.replicate t true

@[simp] theorem ones_zero : ones 0 = [] := rfl

theorem ones_succ (t : ℕ) : ones (t + 1) = true :: ones t := List.replicate_succ

theorem ones_add (a b : ℕ) : ones (a + b) = ones a ++ ones b := List.replicate_add a b true

theorem ones_one : ones 1 = [true] := rfl

/-- 干净控制态：`fresh` 或 `run true (全 1 前缀)`。 -/
def IsClean (c : Ctl n) : Prop := c = .fresh ∨ ∃ j : Fin n, c = .run true (onesP j)

/-- 阶段：`fresh ↦ 0`，`run φ w ↦ |w|+1`。 -/
def phase : Ctl n → ℕ
  | .fresh => 0
  | .wait => 0
  | .run _ w => w.1.val + 1

theorem phase_zero_clean {c : Ctl n} (hc : IsClean c) (h0 : phase c = 0) : c = .fresh := by
  rcases hc with rfl | ⟨j, rfl⟩
  · rfl
  · simp [phase] at h0

theorem clean_run_phase {j : Fin n} : phase (n := n) (.run true (onesP j)) = j.val + 1 := rfl


/-- `fresh` 读入 `1`：进入 `run true (onesP 0)`。 -/
theorem ctlStep_fresh_true (hn : 1 ≤ n) :
    ctlStep hn true (.fresh : Ctl n) = .run true (onesP (n := n) ⟨0, hn⟩) := by
  show Ctl.run true (emptyP hn) = _
  rw [emptyP_eq_onesP_zero hn]

/-- 从 `run φ (onesP j)` 喂 `t` 个 `1`（`j+t ≤ n`）。 -/
theorem feedCtl_run_ones (hn : 1 ≤ n) {φ : Bool} (t : ℕ) :
    ∀ (j : Fin n), j.val + t ≤ n →
      feedCtl hn (.run φ (onesP j)) (ones t) =
        if h : j.val + t < n then .run φ (onesP (n := n) ⟨j.val + t, h⟩)
        else if φ then .fresh else .wait := by
  induction t with
  | zero =>
      intro j ht
      simp only [ones_zero, feedCtl_nil]
      have hlt : j.val + 0 < n := by simpa using j.isLt
      rw [dif_pos hlt]
      congr 1
  | succ t ih =>
      intro j ht
      rw [ones_succ, feedCtl_cons]
      by_cases h : j.val + 1 < n
      · have hstep : ctlStep hn true (.run φ (onesP j)) =
            .run φ (onesP (n := n) ⟨j.val + 1, h⟩) := by
          unfold ctlStep
          dsimp only
          rw [dif_pos h]
          congr 1
          exact prefix_ext rfl (fun i => by rw [snoc_onesP h])
        rw [hstep]
        have ht' : (⟨j.val + 1, h⟩ : Fin n).val + t ≤ n := by simp only; omega
        rw [ih ⟨j.val + 1, h⟩ ht']
        by_cases hlt : j.val + 1 + t < n
        · have hlt' : j.val + (t + 1) < n := by omega
          rw [dif_pos hlt, dif_pos hlt']
          congr 1 <;> exact prefix_ext (by simp only; omega) (fun i => rfl)
        · have hlt' : ¬ j.val + (t + 1) < n := by omega
          rw [dif_neg hlt, dif_neg hlt']
      · have hj : j.val + 1 = n := by omega
        have ht0 : t = 0 := by omega
        rw [ht0]
        simp only [ones_zero, feedCtl_nil]
        have hstep : ctlStep hn true (.run φ (onesP j)) = if φ then .fresh else .wait := by
          unfold ctlStep
          dsimp only
          rw [dif_neg h]
        rw [hstep]
        have hlt' : ¬ j.val + (0 + 1) < n := by omega
        rw [dif_neg hlt']

/-- 从 `fresh` 喂 `t` 个 `1`（`1 ≤ t ≤ n`）。 -/
theorem feedCtl_fresh_ones (hn : 1 ≤ n) {t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) :
    feedCtl hn .fresh (ones t) = .run true (onesP (n := n) ⟨t - 1, by omega⟩) := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  rw [ones_succ, feedCtl_cons, ctlStep_fresh_true]
  have h := feedCtl_run_ones hn (φ := true) t' (⟨0, hn⟩ : Fin n) (by simp only; omega)
  rw [h]
  have hlt : 0 + t' < n := by omega
  rw [dif_pos hlt]
  congr 1
  exact prefix_ext (by simp) (fun i => rfl)

/-- 从 `fresh` 喂 `n+1` 个 `1` 回到 `fresh`。 -/
theorem feedCtl_fresh_ones_full (hn : 1 ≤ n) :
    feedCtl hn .fresh (ones (n + 1)) = .fresh := by
  rw [ones_succ, feedCtl_cons, ctlStep_fresh_true]
  have h := feedCtl_run_ones hn (φ := true) n (⟨0, hn⟩ : Fin n) (by simp only; omega)
  rw [h]
  have hlt : ¬ 0 + n < n := by omega
  rw [dif_neg hlt]
  simp

/-- 从 `run φ w` 喂 `n − |w|` 个 `1`：封块。 -/
theorem feedCtl_run_ones_seal_aux (hn : 1 ≤ n) (φ : Bool) :
    ∀ (t : ℕ) (j : ℕ) (hj : j < n) (w : Fin j → Bool), j + t = n → 1 ≤ t →
      feedCtl hn (.run φ (⟨⟨j, hj⟩, w⟩ : Prefix n)) (ones t) =
        if φ then .fresh else .wait := by
  intro t
  induction t with
  | zero => intro j hj w ht ht1; omega
  | succ t ih =>
      intro j hj w ht ht1
      rw [ones_succ, feedCtl_cons]
      by_cases h : j + 1 < n
      · have hstep : ctlStep hn true (.run φ (⟨⟨j, hj⟩, w⟩ : Prefix n)) =
            .run φ (⟨⟨j + 1, h⟩, Fin.snoc w true⟩ : Prefix n) := by
          unfold ctlStep
          dsimp only
          rw [dif_pos h]
        rw [hstep]
        have ht' : j + 1 + t = n := by omega
        rw [ih (j + 1) h (Fin.snoc w true) ht' (by omega)]
      · have hj1 : j + 1 = n := by omega
        have ht0 : t = 0 := by omega
        rw [ht0]
        simp only [ones_zero, feedCtl_nil]
        have hstep : ctlStep hn true (.run φ (⟨⟨j, hj⟩, w⟩ : Prefix n)) =
            if φ then .fresh else .wait := by
          unfold ctlStep
          dsimp only
          rw [dif_neg h]
        rw [hstep]

theorem feedCtl_run_ones_seal (hn : 1 ≤ n) (φ : Bool) {j : Fin n} (w : Fin j.val → Bool) :
    feedCtl hn (.run φ (⟨j, w⟩ : Prefix n)) (ones (n - j.val)) =
      if φ then .fresh else .wait :=
  feedCtl_run_ones_seal_aux hn φ (n - j.val) j.val j.isLt w (by omega) (by omega)

/-- 干净态喂一个 `1` 仍干净。 -/
theorem ctlStep_true_clean (hn : 1 ≤ n) {c : Ctl n} (hc : IsClean c) :
    IsClean (ctlStep hn true c) := by
  rcases hc with rfl | ⟨j, rfl⟩
  · exact Or.inr ⟨⟨0, hn⟩, ctlStep_fresh_true hn⟩
  · by_cases h : j.val + 1 < n
    · refine Or.inr ⟨⟨j.val + 1, h⟩, ?_⟩
      unfold ctlStep
      dsimp only
      rw [dif_pos h]
      congr 1
      exact prefix_ext rfl (fun i => by rw [snoc_onesP h])
    · refine Or.inl ?_
      unfold ctlStep
      dsimp only
      rw [dif_neg h]
      rfl

/-- **引理 S1**：`1^L`（`L = n+1`）把任意控制态送入干净集。 -/
theorem feedCtl_ones_L_clean (hn : 1 ≤ n) (c : Ctl n) :
    IsClean (feedCtl hn c (ones (n + 1))) := by
  cases c with
  | fresh =>
      exact Or.inl (feedCtl_fresh_ones_full hn)
  | wait =>
      rw [ones_succ, feedCtl_cons]
      have hstep : ctlStep hn true (.wait : Ctl n) = .fresh := rfl
      rw [hstep]
      exact Or.inr ⟨⟨n - 1, by omega⟩, feedCtl_fresh_ones hn (by omega) (by omega)⟩
  | run φ w =>
      obtain ⟨j, w⟩ := w
      have hsplit : n + 1 = (n - j.val) + (j.val + 1) := by omega
      rw [show ones (n + 1) = ones (n - j.val) ++ ones (j.val + 1) by
        rw [← ones_add, hsplit]]
      rw [feedCtl_append, feedCtl_run_ones_seal hn φ w]
      cases φ with
      | true =>
          simp only [if_true]
          have h := feedCtl_fresh_ones hn (t := j.val + 1) (by omega) (by omega)
          rw [h]
          refine Or.inr ⟨j, ?_⟩
          congr 1 <;> exact prefix_ext (by simp) (fun i => rfl)
      | false =>
          simp only [Bool.false_eq_true, if_false]
          rw [ones_succ, feedCtl_cons]
          have hstep : ctlStep hn true (.wait : Ctl n) = .fresh := rfl
          rw [hstep]
          rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
          · rw [show j.val = 0 from hj0, ones_zero, feedCtl_nil]
            exact Or.inl rfl
          · rw [feedCtl_fresh_ones hn (t := j.val) (by omega) (by omega)]
            refine Or.inr ⟨⟨j.val - 1, by omega⟩, ?_⟩
            congr 1 <;> exact prefix_ext (by simp) (fun i => rfl)

/-- **引理 S1（加长版）**：`1^{L+1}` 也把任意控制态送入干净集。 -/
theorem feedCtl_ones_L1_clean (hn : 1 ≤ n) (c : Ctl n) :
    IsClean (feedCtl hn c (ones (n + 2))) := by
  have h : n + 2 = (n + 1) + 1 := by omega
  rw [h, ones_add, ones_one, feedCtl_append]
  exact ctlStep_true_clean hn (feedCtl_ones_L_clean hn c)






/-! ## 四、引理 S2：宏 `0 1^L` 的相位作用 -/

/-- 宏词 `0 1^L`（`L = n+1`）。 -/
def macroWord (n : ℕ) : List Bool := false :: ones (n + 1)

/-- `t` 个连续宏词。 -/
def macroWords (n : ℕ) : ℕ → List Bool
  | 0 => []
  | t + 1 => macroWords n t ++ macroWord n

@[simp] theorem macroWords_zero (n : ℕ) : macroWords n 0 = [] := rfl

theorem macroWords_succ (n t : ℕ) : macroWords n (t + 1) = macroWords n t ++ macroWord n := rfl

/-- 从 `fresh` 喂一个宏词回到 `fresh`。 -/
theorem feedCtl_macro_fresh (hn : 1 ≤ n) :
    feedCtl hn (.fresh : Ctl n) (macroWord n) = .fresh := by
  unfold macroWord
  rw [feedCtl_cons]
  have hstep : ctlStep hn false (.fresh : Ctl n) = .run false (emptyP hn) := rfl
  rw [hstep, emptyP_eq_onesP_zero hn]
  rw [show ones (n + 1) = ones n ++ ones 1 by rw [← ones_add]]
  rw [feedCtl_append]
  have hseal : feedCtl hn (.run false (onesP (n := n) ⟨0, hn⟩)) (ones n) = .wait := by
    have h := feedCtl_run_ones_seal hn false (j := (⟨0, hn⟩ : Fin n))
      (w := (onesP (n := n) ⟨0, hn⟩).2)
    simpa using h
  rw [hseal, ones_one, feedCtl_cons]
  rfl

/-- 从 `run true (onesP j)` 喂一个宏词：相位前进一格或归零。 -/
theorem feedCtl_macro_run_true (hn : 1 ≤ n) (j : Fin n) :
    feedCtl hn (.run true (onesP j)) (macroWord n) =
      if h : j.val + 1 < n then .run true (onesP (n := n) ⟨j.val + 1, h⟩) else .fresh := by
  unfold macroWord
  rw [feedCtl_cons]
  by_cases h : j.val + 1 < n
  · have hstep : ctlStep hn false (.run true (onesP j)) =
        .run true (⟨⟨j.val + 1, h⟩, Fin.snoc (onesP j).2 false⟩ : Prefix n) := by
      unfold ctlStep
      dsimp only
      rw [dif_pos h]
    rw [hstep]
    have hsplit : n + 1 = (n - (j.val + 1)) + (j.val + 2) := by omega
    rw [show ones (n + 1) = ones (n - (j.val + 1)) ++ ones (j.val + 2) by
      rw [← ones_add, hsplit]]
    rw [feedCtl_append]
    have hseal : feedCtl hn
        (.run true (⟨⟨j.val + 1, h⟩, Fin.snoc (onesP j).2 false⟩ : Prefix n))
        (ones (n - (j.val + 1))) = .fresh := by
      have hh := feedCtl_run_ones_seal hn true (j := (⟨j.val + 1, h⟩ : Fin n))
        (w := Fin.snoc (onesP j).2 false)
      simpa using hh
    rw [hseal, dif_pos h]
    have hf := feedCtl_fresh_ones hn (t := j.val + 2) (by omega) (by omega)
    rw [hf]
    congr 1 <;> exact prefix_ext (by simp) (fun i => rfl)
  · have hstep : ctlStep hn false (.run true (onesP j)) = .fresh := by
      unfold ctlStep
      dsimp only
      rw [dif_neg h]
      rfl
    rw [hstep, dif_neg h]
    exact feedCtl_fresh_ones_full hn

/-- 相位后缀 `runPhase p`：若 `p < n` 则为 `run true (全 1 前缀 p)`，否则 `fresh`。 -/
def runPhase (p : ℕ) : Ctl n :=
  if h : p < n then .run true (onesP (n := n) ⟨p, h⟩) else .fresh

theorem runPhase_of_lt {p : ℕ} (hp : p < n) :
    runPhase (n := n) p = .run true (onesP (n := n) ⟨p, hp⟩) := by
  unfold runPhase
  rw [dif_pos hp]

/-- 干净态喂一个宏词：阶段 `0→0`，`1≤p≤n−1` 时 `p→p+1`，`p=n` 时 `→0`。 -/
theorem feedCtl_macro_clean (hn : 1 ≤ n) {c : Ctl n} (hc : IsClean c) :
    feedCtl hn c (macroWord n) =
      if h0 : phase c = 0 then .fresh
      else if h1 : phase c + 1 ≤ n then runPhase (n := n) (phase c)
      else .fresh := by
  rcases hc with rfl | ⟨j, rfl⟩
  · simp [phase, feedCtl_macro_fresh hn]
  · change feedCtl hn (.run true (onesP j)) (macroWord n) =
      if h0 : j.val + 1 = 0 then .fresh
      else if h1 : j.val + 1 + 1 ≤ n then runPhase (n := n) (j.val + 1)
      else .fresh
    rw [feedCtl_macro_run_true hn j]
    by_cases h : j.val + 1 < n
    · have hne : j.val + 1 ≠ 0 := by omega
      have hle : j.val + 1 + 1 ≤ n := by omega
      rw [dif_pos h, dif_neg hne, dif_pos hle, runPhase_of_lt (by omega)]
    · have hne : j.val + 1 ≠ 0 := by omega
      have hle : ¬ j.val + 1 + 1 ≤ n := by omega
      rw [dif_neg h, dif_neg hne, dif_neg hle]

/-- 干净态是 `fresh` 或 `run true (onesP ⟨phase−1⟩)`。 -/
theorem clean_form {c : Ctl n} (hc : IsClean c) (hp : 1 ≤ phase c) :
    ∃ h : phase c - 1 < n, c = .run true (onesP (n := n) ⟨phase c - 1, h⟩) := by
  rcases hc with rfl | ⟨j, rfl⟩
  · simp [phase] at hp
  · refine ⟨by simp only [phase]; omega, ?_⟩
    congr 1

theorem clean_phase_le {c : Ctl n} (hc : IsClean c) : phase c ≤ n := by
  rcases hc with rfl | ⟨j, rfl⟩
  · simp [phase]
  · simp only [phase]; omega

/-- **宏迭代**：`t` 个宏词把干净态按相位推进，越过 `n` 后归零。 -/
theorem feedCtl_macroWords_clean (hn : 1 ≤ n) :
    ∀ (t : ℕ) (c : Ctl n), IsClean c →
      feedCtl hn c (macroWords n t) =
        if h0 : phase c = 0 then .fresh
        else if h1 : phase c + t ≤ n then runPhase (n := n) (phase c + t - 1)
        else .fresh := by
  intro t
  induction t with
  | zero =>
      intro c hc
      simp only [macroWords_zero, feedCtl_nil]
      by_cases h0 : phase c = 0
      · rw [dif_pos h0]
        exact phase_zero_clean hc h0
      · have hle0 : phase c + 0 ≤ n := by have := clean_phase_le hc; omega
        rw [dif_neg h0, dif_pos hle0]
        obtain ⟨h, hc'⟩ := clean_form hc (by omega : 1 ≤ phase c)
        conv_lhs => rw [hc']
        rw [show phase c + 0 - 1 = phase c - 1 by omega, runPhase_of_lt h]
  | succ t ih =>
      intro c hc
      rw [macroWords_succ, feedCtl_append]
      set c₁ : Ctl n := feedCtl hn c (macroWords n t) with hc₁def
      have hc₁eq : c₁ =
          if h0 : phase c = 0 then .fresh
          else if h1 : phase c + t ≤ n then runPhase (n := n) (phase c + t - 1)
          else .fresh := ih c hc
      have hc₁ : IsClean c₁ := by
        rw [hc₁eq]
        by_cases h0 : phase c = 0
        · rw [dif_pos h0]; exact Or.inl rfl
        · rw [dif_neg h0]
          by_cases h1 : phase c + t ≤ n
          · rw [dif_pos h1]
            have hlt : phase c + t - 1 < n := by omega
            exact Or.inr ⟨⟨phase c + t - 1, hlt⟩, by rw [runPhase_of_lt hlt]⟩
          · rw [dif_neg h1]; exact Or.inl rfl
      have hphase_runPhase {p : ℕ} (hp : p < n) : phase (runPhase (n := n) p) = p + 1 := by
        rw [runPhase_of_lt hp]; rfl
      rw [feedCtl_macro_clean hn hc₁]
      by_cases h0 : phase c = 0
      · have hc1 : c₁ = .fresh := by rw [hc₁eq, dif_pos h0]
        have hp1 : phase c₁ = 0 := by rw [hc1]; rfl
        rw [dif_pos hp1, dif_pos h0]
      · by_cases hle : phase c + t ≤ n
        · have hc1 : c₁ = runPhase (n := n) (phase c + t - 1) := by
            rw [hc₁eq, dif_neg h0, dif_pos hle]
          have hlt : phase c + t - 1 < n := by omega
          have hp1 : phase c₁ = phase c + t := by
            rw [hc1, hphase_runPhase hlt]; omega
          have hp1ne : phase c₁ ≠ 0 := by omega
          rw [dif_neg hp1ne, dif_neg h0]
          by_cases hle' : phase c + (t + 1) ≤ n
          · have hp1le : phase c₁ + 1 ≤ n := by omega
            rw [dif_pos hp1le, dif_pos hle']
            rw [show phase c + (t + 1) - 1 = phase c + t by omega, hp1]
          · have hp1le : ¬ phase c₁ + 1 ≤ n := by omega
            rw [dif_neg hp1le, dif_neg hle']
        · have hc1 : c₁ = .fresh := by rw [hc₁eq, dif_neg h0, dif_neg hle]
          have hp1 : phase c₁ = 0 := by rw [hc1]; rfl
          have hnle : ¬ phase c + (t + 1) ≤ n := by omega
          rw [dif_pos hp1, dif_neg h0, dif_neg hnle]

/-- `n` 个宏词把任意干净态送到 `fresh`。 -/
theorem feedCtl_macroWords_fresh (hn : 1 ≤ n) {c : Ctl n} (hc : IsClean c) :
    feedCtl hn c (macroWords n n) = .fresh := by
  rw [feedCtl_macroWords_clean hn n c hc]
  by_cases h0 : phase c = 0
  · rw [dif_pos h0]
  · rw [dif_neg h0, dif_neg (by omega : ¬ phase c + n ≤ n)]
/-- 同步词前缀 `1^{L+1} (0 1^L)^{L-1}`（`L = n+1`）。 -/
def W0 (n : ℕ) : List Bool := ones (n + 2) ++ macroWords n n

/-- 完整候选同步词 `1^{L+1} (0 1^L)^{L-1} 1^{K L}`。 -/
def syncWord (n K : ℕ) : List Bool := W0 n ++ ones (K * (n + 1))

theorem feedCtl_W0_fresh (hn : 1 ≤ n) (c : Ctl n) :
    feedCtl hn c (W0 n) = .fresh := by
  rw [W0, feedCtl_append]
  exact feedCtl_macroWords_fresh hn (feedCtl_ones_L1_clean hn c)

/-- 状态层：`W0` 把任意状态送到某个 `fresh` 状态。 -/
theorem feed_W0_eq_fresh (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (q : SyncQ n k K) :
    ∃ a : Queue k K, feed hn f q (W0 n) = .fresh a := by
  have h := ctlOf_feed hn f q (W0 n)
  rw [feedCtl_W0_fresh hn] at h
  cases hq : feed hn f q (W0 n) with
  | fresh a => exact ⟨a, rfl⟩
  | run φ w a => rw [hq] at h; simp [ctlOf] at h
  | wait a => rw [hq] at h; simp [ctlOf] at h

/-! ## 五、末段 `1^{K L}` 与唯一终态 -/

/-- 常值队列。 -/
def constQ (x : Bool × Fin k) : Queue k K := fun _ => x

theorem pushPair_constQ (x : Bool × Fin k) : pushPair x (constQ (K := K) x) = constQ x := by
  funext i
  by_cases hi : i.val = 0
  · rw [pushPair_zero _ _ hi]; rfl
  · rw [pushPair_pos _ _ hi]; rfl

/-- 从 `run true (onesP j)` 喂 `n − j` 个 `1` 封出全 1 块。 -/
theorem feed_run_true_onesP_aux (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (a : Queue k K) :
    ∀ (t : ℕ) (j : Fin n), j.val + t = n → 1 ≤ t →
      feed hn f (.run true (onesP j) a) (ones t) =
        .fresh (pushPair (true, f (allOnes n)) a) := by
  intro t
  induction t with
  | zero => intro j hj ht; omega
  | succ t ih =>
      intro j hj ht
      rw [ones_succ, feed_cons]
      by_cases h : j.val + 1 < n
      · have hstep : step hn f true (.run true (onesP j) a) =
            .run true (onesP (n := n) ⟨j.val + 1, h⟩) a := by
          rw [step_run_append hn f h a true]
          congr 1 <;> exact prefix_ext rfl (fun i => by rw [snoc_onesP h])
        rw [hstep]
        exact ih ⟨j.val + 1, h⟩ (by simp only; omega) (by omega)
      · have hj1 : j.val + 1 = n := by omega
        have ht0 : t = 0 := by omega
        rw [ht0]
        simp only [ones_zero, feed_nil]
        have hstep : step hn f true (.run true (onesP j) a) =
            .fresh (pushPair (true, f (sealWord (onesP j) true)) a) := by
          rw [step_run_seal hn f (by omega) a true]
          simp
        rw [hstep, sealWord_onesP_true]

theorem feed_run_true_onesP (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (a : Queue k K)
    (j : Fin n) :
    feed hn f (.run true (onesP j) a) (ones (n - j.val)) =
      .fresh (pushPair (true, f (allOnes n)) a) :=
  feed_run_true_onesP_aux hn f a (n - j.val) j (by omega) (by omega)

/-- 从 `fresh` 喂一个全 1 块 `1^{n+1}`：压入 `(true, f(1^n))` 并回到 `fresh`。 -/
theorem feed_ones_fresh_block (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (a : Queue k K) :
    feed hn f (.fresh a) (ones (n + 1)) =
      .fresh (pushPair (true, f (allOnes n)) a) := by
  rw [ones_succ, feed_cons, step_fresh, emptyP_eq_onesP_zero hn]
  exact feed_run_true_onesP hn f a (⟨0, hn⟩ : Fin n)

/-- 连续压入 `t` 次同一对 `x`。 -/
def pushN (x : Bool × Fin k) : ℕ → Queue k K → Queue k K
  | 0, a => a
  | t + 1, a => pushPair x (pushN x t a)

theorem pushN_apply_lt (x : Bool × Fin k) (a : Queue k K) :
    ∀ (t : ℕ) (j : Fin K), j.val < t → pushN x t a j = x := by
  intro t
  induction t with
  | zero => intro j hj; omega
  | succ t ih =>
      intro j hj
      rw [pushN]
      by_cases h0 : j.val = 0
      · rw [pushPair_zero _ _ h0]
      · rw [pushPair_pos _ _ h0]
        exact ih ⟨j.val - 1, by omega⟩ (by simp only; omega)

theorem pushN_constQ (x : Bool × Fin k) (a : Queue k K) (t : ℕ) (ht : K ≤ t) :
    pushN x t a = constQ (K := K) x := by
  funext j
  exact pushN_apply_lt x a t j (by omega)

/-- 从 `fresh` 喂 `t` 个全 1 块。 -/
theorem feed_fresh_ones_mul (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (a : Queue k K) :
    ∀ t : ℕ, feed hn f (.fresh a) (ones (t * (n + 1))) =
      .fresh (pushN (true, f (allOnes n)) t a) := by
  intro t
  induction t with
  | zero => simp [pushN]
  | succ t ih =>
      have hmul : (t + 1) * (n + 1) = t * (n + 1) + (n + 1) := by ring
      rw [hmul, ones_add, feed_append, ih, pushN]
      exact feed_ones_fresh_block hn f _

/-- 末段 `1^{K L}` 覆盖全部 `K` 个槽。 -/
theorem feed_fresh_ones_KL (hn : 1 ≤ n) (hK : 1 ≤ K) (f : (Fin n → Bool) → Fin k)
    (a : Queue k K) :
    feed hn f (.fresh a) (ones (K * (n + 1))) =
      .fresh (constQ (K := K) (true, f (allOnes n))) := by
  rw [feed_fresh_ones_mul hn f a K]
  rw [pushN_constQ _ _ K (by omega)]

/-- **唯一终态**。 -/
def qStar (f : (Fin n → Bool) → Fin k) : SyncQ n k K :=
  .fresh (constQ (K := K) (true, f (allOnes n)))

theorem syncWord_eq_qStar (hn : 1 ≤ n) (hK : 1 ≤ K) (f : (Fin n → Bool) → Fin k)
    (q : SyncQ n k K) :
    feed hn f q (syncWord n K) = qStar f := by
  obtain ⟨a, ha⟩ := feed_W0_eq_fresh hn f q
  rw [syncWord, feed_append, ha]
  exact feed_fresh_ones_KL hn hK f a

/-- **同步性**：`syncWord` 把任意状态送到同一状态 `qStar`。 -/
theorem feed_syncWord_unique (hn : 1 ≤ n) (hK : 1 ≤ K) (f : (Fin n → Bool) → Fin k)
    (p q : SyncQ n k K) :
    feed hn f p (syncWord n K) = feed hn f q (syncWord n K) := by
  rw [syncWord_eq_qStar hn hK, syncWord_eq_qStar hn hK]







/-! ## 六、强连通性 -/

/-- 以 `u : Fin n → Bool` 的前 `j` 位为前缀。 -/
abbrev prefixOf (u : Fin n → Bool) (j : Fin n) : Prefix n :=
  ⟨j, fun i => u ⟨i.val, by have := i.isLt; omega⟩⟩

/-- 按 `Fin t → Bool` 的位序喂入状态。 -/
def feedFin (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (q : SyncQ n k K) :
    (t : ℕ) → (Fin t → Bool) → SyncQ n k K
  | 0, _ => q
  | t + 1, u => step hn f (u (Fin.last t)) (feedFin hn f q t (fun i => u i.castSucc))

@[simp] theorem feedFin_zero (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (q : SyncQ n k K)
    (u : Fin 0 → Bool) : feedFin hn f q 0 u = q := rfl

theorem feedFin_succ (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (q : SyncQ n k K) (t : ℕ)
    (u : Fin (t + 1) → Bool) :
    feedFin hn f q (t + 1) u = step hn f (u (Fin.last t))
      (feedFin hn f q t (fun i => u i.castSucc)) := rfl

theorem feedFin_succ' (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (q : SyncQ n k K) {m : ℕ}
    (hm : 0 < m) (u : Fin m → Bool) :
    feedFin hn f q m u = step hn f (u ⟨m - 1, by omega⟩)
      (feedFin hn f q (m - 1) (fun i : Fin (m - 1) => u ⟨i.val, by omega⟩)) := by
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
  exact feedFin_succ hn f q t u


theorem reach_of_feed (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (q : SyncQ n k K) :
    ∀ (t : ℕ) (u : Fin t → Bool),
      Relation.ReflTransGen
        (fun a b => step0 hn f a = b ∨ step1 hn f a = b) q (feedFin hn f q t u) := by
  intro t
  induction t with
  | zero => intro u; exact Relation.ReflTransGen.refl
  | succ t ih =>
      intro u
      rw [feedFin_succ]
      refine (ih (fun i => u i.castSucc)).tail ?_
      cases u (Fin.last t) <;> simp

theorem prefixOf_zero (u : Fin n → Bool) (hn : 1 ≤ n) :
    prefixOf u ⟨0, hn⟩ = emptyP hn := by
  refine prefix_ext rfl ?_
  intro i
  exact Fin.elim0 i

theorem prefixOf_ext {u : Fin n → Bool} {j j' : Fin n} (h : j.val = j'.val) :
    prefixOf u j = prefixOf u j' := by
  refine prefix_ext h ?_
  intro i
  rfl

theorem prefixOf_snoc (u : Fin n → Bool) (j : Fin n) (h : j.val + 1 < n) :
    (prefixOf u ⟨j.val + 1, h⟩).2 =
      Fin.snoc (prefixOf u j).2 (u ⟨j.val, by omega⟩) := by
  have hfun : (fun i : Fin (j.val + 1) => u ⟨i.val, by omega⟩) =
      Fin.snoc (prefixOf u j).2 (u ⟨j.val, by omega⟩) := by
    funext i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · rw [Fin.snoc_last]; rfl
    · rw [Fin.snoc_castSucc]; rfl
  exact hfun

theorem feedFin_prefixOf_lt (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (a : Queue k K)
    (φ : Bool) (u : Fin n → Bool) (j : Fin n) :
    ∀ (t : ℕ) (ht : j.val + t < n),
      feedFin hn f (.run φ (prefixOf u j) a) t (fun i : Fin t => u ⟨j.val + i.val, by omega⟩) =
        .run φ (prefixOf u ⟨j.val + t, ht⟩) a := by
  intro t
  induction t with
  | zero =>
      intro ht
      simp only [feedFin_zero]
      congr 1
  | succ t ih =>
      intro ht
      rw [feedFin_succ]
      simp only [Fin.val_castSucc, Fin.val_last]
      have ht' : j.val + t < n := by omega
      rw [ih ht']
      rw [step_run_append hn f (j := ⟨j.val + t, ht'⟩)
        (w := (prefixOf u ⟨j.val + t, ht'⟩).2) (by dsimp; omega)]
      have hsn : Fin.snoc (prefixOf u ⟨j.val + t, ht'⟩).2 (u ⟨j.val + t, by omega⟩) =
          (prefixOf u ⟨(j.val + t) + 1, by omega⟩).2 :=
        (prefixOf_snoc u ⟨j.val + t, ht'⟩ (by dsimp; omega)).symm
      rw [hsn]
      congr 1

theorem feedFin_prefixOf_seal (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (a : Queue k K)
    (φ : Bool) (u : Fin n → Bool) (j : Fin n) :
    feedFin hn f (.run φ (prefixOf u j) a) (n - j.val)
        (fun i : Fin (n - j.val) => u ⟨j.val + i.val, by omega⟩) =
      if hφ : φ then .fresh (pushPair (φ, f u) a)
      else .wait ⟨pushPair (φ, f u) a, pushPair_waitLegit (φ, f u) (by simp [hφ]) a⟩ := by
  have hjlt : j.val < n := j.isLt
  have hm : 0 < n - j.val := by omega
  rw [feedFin_succ' hn f (.run φ (prefixOf u j) a) hm]
  have hlt : j.val + (n - j.val - 1) < n := by omega
  rw [feedFin_prefixOf_lt hn f a φ u j (n - j.val - 1) hlt]
  rw [step_run_seal hn f (j := ⟨j.val + (n - j.val - 1), hlt⟩)
    (w := (prefixOf u ⟨j.val + (n - j.val - 1), hlt⟩).2) (by dsimp; omega)]
  have hword : sealWord (n := n) (prefixOf u ⟨j.val + (n - j.val - 1), hlt⟩)
      (u ⟨j.val + (n - j.val - 1), by omega⟩) = u := by
    funext i
    unfold sealWord sealWordFrom
    dsimp only
    split_ifs with hi
    · rfl
    · have hieq : i.val = j.val + (n - j.val - 1) := by omega
      congr 1
      exact Fin.ext hieq.symm
  rw [hword]


/-- 从 `run φ (emptyP hn)` 喂 `n` 位正文 `u`：封块。 -/
theorem feedFin_run_empty_seal (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (a : Queue k K)
    (φ : Bool) (u : Fin n → Bool) :
    feedFin hn f (.run φ (emptyP hn) a) n u =
      if hφ : φ then .fresh (pushPair (φ, f u) a)
      else .wait ⟨pushPair (φ, f u) a, pushPair_waitLegit (φ, f u) (by simp [hφ]) a⟩ := by
  rw [← prefixOf_zero u hn]
  have h := feedFin_prefixOf_seal hn f a φ u ⟨0, hn⟩
  have hbits : (fun i : Fin (n - (⟨0, hn⟩ : Fin n).val) => u ⟨(⟨0, hn⟩ : Fin n).val + i.val, by omega⟩) = u := by
    funext i; congr 1; exact Fin.ext (by simp)
  rw [hbits] at h
  simpa using h

theorem feedFin_run_empty_true (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (a : Queue k K)
    (u : Fin n → Bool) :
    feedFin hn f (.run true (emptyP hn) a) n u = .fresh (pushPair (true, f u) a) := by
  have h := feedFin_run_empty_seal hn f a true u
  simpa using h

theorem feedFin_run_empty_false (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (a : Queue k K)
    (u : Fin n → Bool) :
    feedFin hn f (.run false (emptyP hn) a) n u =
      .wait ⟨pushPair (false, f u) a, pushPair_waitLegit (false, f u) rfl a⟩ := by
  have h := feedFin_run_empty_seal hn f a false u
  simpa using h

/-- 可达关系（两字母边）。 -/
abbrev Reach (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (p q : SyncQ n k K) : Prop :=
  Relation.ReflTransGen (fun a b => step0 hn f a = b ∨ step1 hn f a = b) p q

theorem reach_fresh_step (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (a : Queue k K) (φ : Bool) :
    Reach hn f (.fresh a) (.run φ (emptyP hn) a) := by
  have h : feedFin hn f (.fresh a) 1 (fun _ => φ) = .run φ (emptyP hn) a := by
    rw [feedFin_succ]; simp [feedFin_zero, step_fresh]
  have r := reach_of_feed hn f (.fresh a) 1 (fun _ => φ)
  rwa [h] at r

theorem reach_wait_fresh (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (a : WaitQ k K) :
    Reach hn f (.wait a) (.fresh a.1) := by
  have h : feedFin hn f (.wait a) 1 (fun _ => true) = .fresh a.1 := by
    rw [feedFin_succ]; simp [feedFin_zero, step_wait]
  have r := reach_of_feed hn f (.wait a) 1 (fun _ => true)
  rwa [h] at r

theorem reach_wait_fresh' (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (a : WaitQ k K) :
    Reach hn f (.wait a) (.fresh a.1) := reach_wait_fresh hn f a

/-- 按列表顺序压入若干 `(旗标, 标签)` 对。 -/
def pushPairList : List (Bool × Fin k) → Queue k K → Queue k K
  | [], a => a
  | x :: l, a => pushPairList l (pushPair x a)

theorem pushPairList_append (l₁ l₂ : List (Bool × Fin k)) (a : Queue k K) :
    pushPairList (K := K) (l₁ ++ l₂) a = pushPairList l₂ (pushPairList l₁ a) := by
  induction l₁ generalizing a with
  | nil => rfl
  | cons x l ih => simp [pushPairList, ih]

/-- `a : Fin (K+1) → _` 可写成首项与尾项。 -/
theorem pushPair_cons_self (a : Fin (K + 1) → Bool × Fin k) :
    pushPair (a 0)
        (fun i : Fin (K + 1) => if h : i.val < K then a ⟨i.val + 1, by omega⟩ else a 0) = a := by
  funext i
  by_cases hi0 : i.val = 0
  · rw [pushPair_zero _ _ hi0]
    congr 1
    exact Fin.ext (by simp [hi0])
  · rw [pushPair_pos _ _ hi0]
    have hj : i.val - 1 < K := by omega
    simp only [dif_pos hj]
    congr 1
    exact Fin.ext (by simp only; omega)

/-- 逆序块表：先最老槽，后最新槽。 -/
def revBlocks : (K : ℕ) → (Fin K → Bool × Fin k) → List (Bool × Fin k)
  | 0, _ => []
  | K + 1, a => revBlocks K (fun i : Fin K => a ⟨i.val + 1, by omega⟩) ++ [a 0]

/-- 把 `revBlocks K a` 压到任意 `L ≥ K` 槽队列上：前 `K` 槽恰为 `a`，其余保持。 -/
theorem pushPairList_revBlocks_append :
    ∀ (K L : ℕ) (h : K ≤ L) (a : Fin K → Bool × Fin k) (b : Fin L → Bool × Fin k),
      pushPairList (K := L) (revBlocks K a) b =
        fun i : Fin L => if hi : i.val < K then a ⟨i.val, hi⟩
          else b ⟨i.val - K, by omega⟩ := by
  intro K
  induction K with
  | zero =>
      intro L h a b
      funext i
      simp [revBlocks, pushPairList]
  | succ K ih =>
      intro L h a b
      rw [revBlocks, pushPairList_append]
      have hK : K ≤ L := by omega
      have hc := ih L hK (fun i : Fin K => a ⟨i.val + 1, by omega⟩) b
      rw [hc]
      have hstep : pushPairList (K := L) [a 0]
          (fun i : Fin L => if hi : i.val < K then a ⟨i.val + 1, by omega⟩
            else b ⟨i.val - K, by omega⟩) =
          pushPair (a 0)
            (fun i : Fin L => if hi : i.val < K then a ⟨i.val + 1, by omega⟩
              else b ⟨i.val - K, by omega⟩) := rfl
      rw [hstep]
      funext i
      by_cases hi0 : i.val = 0
      · rw [pushPair_zero _ _ hi0]
        have hlt : i.val < K + 1 := by omega
        simp only [dif_pos hlt]
        congr 1
        exact Fin.ext (by simp [hi0])
      · rw [pushPair_pos _ _ hi0]
        simp only
        by_cases hi : i.val < K + 1
        · have hj : i.val - 1 < K := by omega
          have hik : i.val = (i.val - 1) + 1 := by omega
          simp only [dif_pos hi, dif_pos hj]
          congr 1
          exact Fin.ext (by simp only; omega)
        · have hj : ¬ i.val - 1 < K := by omega
          have hik : i.val - (K + 1) = i.val - 1 - K := by omega
          simp only [dif_neg hi, dif_neg hj]
          congr 1
          exact Fin.ext (by simp only; omega)

theorem pushPairList_revBlocks (a b : Queue k K) :
    pushPairList (K := K) (revBlocks K a) b = a := by
  have h := pushPairList_revBlocks_append K K le_rfl a b
  funext i
  have hi : i.val < K := i.isLt
  simpa [hi] using congrFun h i

/-- 从 `fresh a` 压入一个旗标为 `true`、标签为 `x` 的块。 -/
theorem reach_fresh_push_true (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k)
    (hf : Function.Surjective f) (a : Queue k K) (x : Fin k) :
    Reach hn f (.fresh a) (.fresh (pushPair (true, x) a)) := by
  obtain ⟨u, rfl⟩ := hf x
  refine (reach_fresh_step hn f a true).trans ?_
  have h : feedFin hn f (.run true (emptyP hn) a) n u = .fresh (pushPair (true, f u) a) :=
    feedFin_run_empty_true hn f a u
  have r := reach_of_feed hn f (.run true (emptyP hn) a) n u
  rwa [h] at r

/-- 从 `fresh a` 压入一个旗标为 `false`、标签为 `x` 的块（并丢弃跳过位）。 -/
theorem reach_fresh_push_false (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k)
    (hf : Function.Surjective f) (a : Queue k K) (x : Fin k) :
    Reach hn f (.fresh a) (.fresh (pushPair (false, x) a)) := by
  obtain ⟨u, rfl⟩ := hf x
  refine (reach_fresh_step hn f a false).trans ?_
  have h : feedFin hn f (.run false (emptyP hn) a) n u =
      .wait ⟨pushPair (false, f u) a, pushPair_waitLegit (false, f u) rfl a⟩ :=
    feedFin_run_empty_false hn f a u
  have r1 := reach_of_feed hn f (.run false (emptyP hn) a) n u
  rw [h] at r1
  exact r1.trans (reach_wait_fresh hn f _)

/-- 从 `fresh a` 到达任意 `fresh b`（用满射性选每个块的原像）。 -/
theorem reach_fresh_fill (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k)
    (hf : Function.Surjective f) :
    ∀ (l : List (Bool × Fin k)) (b : Queue k K),
      Reach hn f (.fresh b) (.fresh (pushPairList (K := K) l b)) := by
  intro l
  induction l with
  | nil => intro b; exact Relation.ReflTransGen.refl
  | cons x l ih =>
      intro b
      have hx : ∀ (x : Bool × Fin k), ∃ y : Fin n → Bool, f y = x.2 := fun x => hf x.2
      -- 先压 `x`，再压余下的列表
      have hfirst : Reach hn f (.fresh b) (.fresh (pushPair x b)) := by
        rcases x with ⟨φ, x⟩
        cases φ
        · exact reach_fresh_push_false hn f hf b x
        · exact reach_fresh_push_true hn f hf b x
      have hrest := ih (pushPair x b)
      -- 注意 `pushPairList` 的定义顺序
      simpa only [pushPairList] using hfirst.trans hrest






/-- 从 `fresh` 到达任意 `fresh` 队列。 -/
theorem reach_fresh_any (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k)
    (hf : Function.Surjective f) (a b : Queue k K) :
    Reach hn f (.fresh b) (.fresh a) := by
  have h := reach_fresh_fill hn f hf (revBlocks K a) b
  rwa [pushPairList_revBlocks a b] at h

/-- 从 `run φ (emptyP hn)` 喂 `j` 位前缀 `w`。 -/
theorem feedFin_run_empty_prefix (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k)
    (a : Queue k K) (φ : Bool) {j : Fin n} (w : Fin j.val → Bool) :
    feedFin hn f (.run φ (emptyP hn) a) j.val w = .run φ (⟨j, w⟩ : Prefix n) a := by
  set u : Fin n → Bool := sealWord (⟨j, w⟩ : Prefix n) false with hu
  have h := feedFin_prefixOf_lt hn f a φ u ⟨0, hn⟩ j.val (by dsimp; omega)
  have hbits : (fun i : Fin j.val => u ⟨(⟨0, hn⟩ : Fin n).val + i.val, by simp only; omega⟩) = w := by
    funext i
    rw [hu]
    unfold sealWord sealWordFrom
    simp only [Nat.zero_add]
    rw [dif_pos i.isLt]
  rw [hbits] at h
  have h0 : prefixOf u ⟨0, hn⟩ = emptyP hn := prefixOf_zero u hn
  have hj : prefixOf u j = (⟨j, w⟩ : Prefix n) := by
    refine prefix_ext rfl ?_
    intro i
    rw [hu]
    unfold prefixOf sealWord sealWordFrom
    dsimp only
    rw [dif_pos i.isLt]
  have hjeq : (⟨0 + j.val, by omega⟩ : Fin n) = j := Fin.ext (by simp)
  rw [h0, hjeq, hj] at h
  exact h

/-- 从 `fresh b` 到达任意 `run φ w a`。 -/
theorem reach_run_target (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k)
    (hf : Function.Surjective f) (a b : Queue k K) (φ : Bool) {j : Fin n}
    (w : Fin j.val → Bool) :
    Reach hn f (.fresh b) (.run φ (⟨j, w⟩ : Prefix n) a) := by
  refine (reach_fresh_any hn f hf a b).trans ?_
  refine (reach_fresh_step hn f a φ).trans ?_
  have h : feedFin hn f (.run φ (emptyP hn) a) j.val w = .run φ (⟨j, w⟩ : Prefix n) a :=
    feedFin_run_empty_prefix hn f a φ w
  have r := reach_of_feed hn f (.run φ (emptyP hn) a) j.val w
  rwa [h] at r

/-- 前驱队列：`pushPair (a 0) (predQueue a c) = a`。 -/
def predQueue (a : Queue k K) (c : Bool × Fin k) : Queue k K :=
  fun i => if h : i.val + 1 < K then a ⟨i.val + 1, h⟩ else c

theorem pushPair_predQueue (a : Queue k K) (c : Bool × Fin k) (hK : 1 ≤ K) :
    pushPair (a ⟨0, by omega⟩) (predQueue a c) = a := by
  funext i
  by_cases hi : i.val = 0
  · rw [pushPair_zero _ _ hi]
    congr 1
    exact Fin.ext (by simp only; omega)
  · rw [pushPair_pos _ _ hi]
    simp only [predQueue]
    have hlt : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin K).val + 1 < K := by
      simp only; have := i.isLt; omega
    rw [dif_pos hlt]
    congr 1
    exact Fin.ext (by simp only; have := i.isLt; omega)

/-- 从 `fresh b` 到达任意合法等待态 `wait a`。 -/
theorem reach_wait_target (hn : 1 ≤ n) (hK : 1 ≤ K) (f : (Fin n → Bool) → Fin k)
    (hf : Function.Surjective f) (a : WaitQ k K) (b : Queue k K) :
    Reach hn f (.fresh b) (.wait a) := by
  obtain ⟨q, hq⟩ := a
  let x0 : Bool × Fin k := q ⟨0, by omega⟩
  let c : Bool × Fin k := x0
  have hx0f : x0.1 = false := hq ⟨0, by omega⟩ rfl
  obtain ⟨y, hy⟩ := hf x0.2
  refine (reach_fresh_any hn f hf (predQueue q c) b).trans ?_
  refine (reach_fresh_step hn f (predQueue q c) false).trans ?_
  have h := feedFin_run_empty_false hn f (predQueue q c) y
  have r := reach_of_feed hn f (.run false (emptyP hn) (predQueue q c)) n y
  rw [h] at r
  have hpair : (false, f y) = x0 := by
    rw [hy]
    exact Prod.ext hx0f.symm rfl
  have hqeq : pushPair (false, f y) (predQueue q c) = q := by
    rw [hpair]
    exact pushPair_predQueue q c hK
  have hsub : (⟨pushPair (false, f y) (predQueue q c),
      pushPair_waitLegit (false, f y) rfl (predQueue q c)⟩ : WaitQ k K) = ⟨q, hq⟩ :=
    Subtype.ext hqeq
  rw [hsub] at r
  exact r

/-- 按 `List Bool` 喂入的可达性。 -/
theorem reach_of_feed_list (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (q : SyncQ n k K) :
    ∀ (l : List Bool), Reach hn f q (feed hn f q l) := by
  intro l
  induction l generalizing q with
  | nil => exact Relation.ReflTransGen.refl
  | cons b l ih =>
      rw [feed_cons]
      have hstep : (fun a b => step0 hn f a = b ∨ step1 hn f a = b) q (step hn f b q) := by
        cases b <;> simp
      exact Relation.ReflTransGen.head hstep (ih (step hn f b q))

/-- **强连通性**：任意两状态互达。 -/
theorem sync_stronglyConnected (hn : 1 ≤ n) (hK : 1 ≤ K) (f : (Fin n → Bool) → Fin k)
    (hf : Function.Surjective f) :
    QStronglyConnected (Q := SyncQ n k K) (step0 hn f) (step1 hn f) := by
  intro p q
  have hp : Reach hn f p (qStar f) := by
    have := reach_of_feed_list hn f p (syncWord n K)
    rwa [syncWord_eq_qStar hn hK] at this
  set b : Queue k K := constQ (K := K) (true, f (allOnes n)) with hb
  cases q with
  | fresh a => exact hp.trans (reach_fresh_any hn f hf a b)
  | run φ w a =>
      obtain ⟨j, w⟩ := w
      exact hp.trans (reach_run_target hn f hf a b φ w)
  | wait a => exact hp.trans (reach_wait_target hn hK f hf a b)



/-! ## 七、平稳律 `syncPi` -/

/-- 平均块长 `D = n + 3/2`。 -/
abbrev Davg (n : ℕ) : ℚ := (n : ℚ) + 3 / 2

/-- 单个 `(旗标, 标签)` 对在队列中的权重 `p_a / 2`。 -/
noncomputable def pairW (f : (Fin n → Bool) → Fin k) (x : Bool × Fin k) : ℚ := pOf f x.2 / 2

/-- 队列的乘积权重。 -/
noncomputable def qWeight (f : (Fin n → Bool) → Fin k) (a : Queue k K) : ℚ :=
  ∏ i : Fin K, pairW f (a i)

/-- 平稳权：`fresh` 质量 `1/D`、`wait` 质量 `1/D`、`run φ w` 质量 `2^{-(|w|+1)}/D`，均乘队列权重。 -/
noncomputable def syncPi (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) : SyncQ n k K → ℚ
  | .fresh a => (1 / Davg n) * qWeight f a
  | .run _ w a => ((2 : ℚ) ^ (w.1.val + 1))⁻¹ / Davg n * qWeight f a
  | .wait a => (1 / Davg n) * qWeight f a.1

theorem Davg_pos (n : ℕ) : 0 < Davg n := by unfold Davg; positivity

theorem pairW_pos {f : (Fin n → Bool) → Fin k} (hf : Function.Surjective f) (x : Bool × Fin k) :
    0 < pairW f x := by
  unfold pairW
  exact div_pos (pOf_pos hf x.2) (by norm_num)

theorem pairW_nonneg (f : (Fin n → Bool) → Fin k) (x : Bool × Fin k) : 0 ≤ pairW f x := by
  unfold pairW
  exact div_nonneg (pOf_nonneg f x.2) (by norm_num)

theorem qWeight_pos {f : (Fin n → Bool) → Fin k} (hf : Function.Surjective f) (a : Queue k K) :
    0 < qWeight f a := by
  unfold qWeight
  exact Finset.prod_pos (fun i _ => pairW_pos hf (a i))

theorem qWeight_nonneg (f : (Fin n → Bool) → Fin k) (a : Queue k K) : 0 ≤ qWeight f a := by
  unfold qWeight
  exact Finset.prod_nonneg (fun i _ => pairW_nonneg f (a i))

theorem inv_Davg_pos (n : ℕ) : 0 < (Davg n)⁻¹ := inv_pos.mpr (Davg_pos n)

theorem syncPi_pos {f : (Fin n → Bool) → Fin k} (hn : 1 ≤ n) (hf : Function.Surjective f) :
    ∀ q : SyncQ n k K, 0 < syncPi hn f q := by
  rintro (_ | ⟨φ, w, a⟩ | a)
  · unfold syncPi
    exact mul_pos (by simpa [one_div] using inv_Davg_pos n) (qWeight_pos hf _)
  · unfold syncPi
    refine mul_pos ?_ (qWeight_pos hf _)
    rw [div_eq_mul_inv]
    exact mul_pos (inv_pos.mpr (pow_pos (by norm_num) _)) (inv_Davg_pos n)
  · unfold syncPi
    exact mul_pos (by simpa [one_div] using inv_Davg_pos n) (qWeight_pos hf _)

theorem syncPi_nonneg (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) :
    ∀ q : SyncQ n k K, 0 ≤ syncPi hn f q := by
  rintro (_ | ⟨φ, w, a⟩ | a)
  · unfold syncPi
    exact mul_nonneg (by simpa [one_div] using le_of_lt (inv_Davg_pos n)) (qWeight_nonneg f _)
  · unfold syncPi
    refine mul_nonneg ?_ (qWeight_nonneg f _)
    rw [div_eq_mul_inv]
    exact mul_nonneg (le_of_lt (inv_pos.mpr (pow_pos (by norm_num) _))) (le_of_lt (inv_Davg_pos n))
  · unfold syncPi
    exact mul_nonneg (by simpa [one_div] using le_of_lt (inv_Davg_pos n)) (qWeight_nonneg f _)

/-- 单对权重之和为 1。 -/
theorem sum_pairW (f : (Fin n → Bool) → Fin k) :
    (∑ x : Bool × Fin k, pairW f x) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, pairW]
  have h : (∑ a : Fin k, pOf f a / 2) = 1 / 2 := by
    rw [← Finset.sum_div, sum_pOf]
  rw [h]; norm_num

/-- 固定槽权重之和。 -/
theorem sum_pairW_false (f : (Fin n → Bool) → Fin k) :
    (∑ x : {x : Bool × Fin k // x.1 = false}, pairW f x.1) = 1 / 2 := by
  rw [Fintype.sum_equiv (waitFlagEquiv k) (fun x => pairW f x.1) (fun a => pOf f a / 2)
    (fun x => by
      obtain ⟨⟨φ, a⟩, hx⟩ := x
      simp only at hx
      subst hx
      rfl)]
  rw [← Finset.sum_div, sum_pOf]

/-- 队列权重之和对全部队列为 1。 -/
theorem sum_qWeight (f : (Fin n → Bool) → Fin k) :
    (∑ a : Queue k K, qWeight f a) = 1 := by
  unfold qWeight
  rw [← Fintype.prod_sum (f := fun (_ : Fin K) (x : Bool × Fin k) => pairW f x)]
  simp [sum_pairW]

/-- `Fin K` 求和分裂：`∑ a, ∏ pairW = (∑ pairW) ^ K` 形式已由 `sum_qWeight` 给出；
对等待队列（槽 0 旗标为 0）求和为 `1/2`。 -/
theorem sum_qWeight_waitQ (f : (Fin n → Bool) → Fin k) {K : ℕ} (hK : 1 ≤ K) :
    (∑ a : WaitQ k K, qWeight f a.1) = 1 / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  rw [Fintype.sum_equiv (waitQEquivSucc k m) (fun a : WaitQ k (m + 1) => qWeight f a.1)
    (fun p : {x : Bool × Fin k // x.1 = false} × (Fin m → Bool × Fin k) =>
      pairW f p.1.1 * ∏ i : Fin m, pairW f (p.2 i))
    (fun a => by
      unfold qWeight
      rw [Fin.prod_univ_succ]
      rfl)]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ x : {x : Bool × Fin k // x.1 = false},
      (∑ r : Fin m → Bool × Fin k, pairW f x.1 * ∏ i : Fin m, pairW f (r i)) =
        pairW f x.1 := by
    intro x
    have hsum : (∑ r : Fin m → Bool × Fin k, ∏ i : Fin m, pairW f (r i)) = 1 := by
      rw [← Fintype.prod_sum (f := fun (_ : Fin m) (x : Bool × Fin k) => pairW f x)]
      simp [sum_pairW]
    rw [← Finset.mul_sum, hsum, mul_one]
  simp_rw [h1]
  exact sum_pairW_false f

/-- 状态分解求和。 -/
theorem sum_syncQ (F : SyncQ n k K → ℚ) :
    (∑ q : SyncQ n k K, F q) =
      (∑ a : Queue k K, F (.fresh a)) +
      (∑ φ : Bool, ∑ w : Prefix n, ∑ a : Queue k K, F (.run φ w a)) +
      (∑ a : WaitQ k K, F (.wait a)) := by
  rw [Fintype.sum_equiv syncQEquiv (fun q => F q) (fun y => F (syncQEquiv.symm y))
    (fun q => by simp)]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type]
  change (∑ a : Queue k K, F (.fresh a)) +
      (∑ φ : Bool, ∑ w : Prefix n, ∑ a : Queue k K, F (.run φ w a)) +
      (∑ a : WaitQ k K, F (.wait a)) = _
  rfl



/-- 全 1 权重和：`∑_{w : Prefix n} 2^{-(|w|+1)} = n/2`。 -/
theorem sum_prefix_pow (n : ℕ) :
    (∑ w : Prefix n, ((2 : ℚ) ^ (w.1.val + 1))⁻¹) = (n : ℚ) / 2 := by
  rw [Fintype.sum_sigma]
  have hterm : ∀ j : Fin n,
      (∑ w : Fin j.val → Bool, ((2 : ℚ) ^ (j.val + 1))⁻¹) = (1 / 2 : ℚ) := by
    intro j
    rw [Finset.sum_const, Finset.card_univ, card_prefix_fiber, nsmul_eq_mul]
    have hpow : ((2 : ℚ) ^ (j.val + 1))⁻¹ = (1 / 2) * ((2 : ℚ) ^ j.val)⁻¹ := by
      rw [pow_succ, mul_inv]
      ring
    rw [hpow]
    have h2 : ((2 : ℚ) ^ j.val) ≠ 0 := by positivity
    field_simp
    norm_num
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **平稳权归一**：`∑_q syncPi q = 1`。 -/
theorem syncPi_sum (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (hK : 1 ≤ K) :
    (∑ q : SyncQ n k K, syncPi hn f q) = 1 := by
  rw [sum_syncQ]
  have hfresh : (∑ a : Queue k K, syncPi hn f (.fresh a)) = 1 / Davg n := by
    simp only [syncPi]
    rw [← Finset.mul_sum, sum_qWeight, mul_one]
  have hrun : (∑ φ : Bool, ∑ w : Prefix n, ∑ a : Queue k K, syncPi hn f (.run φ w a)) =
      (n : ℚ) / Davg n := by
    have hinner : ∀ (φ : Bool) (w : Prefix n),
        (∑ a : Queue k K, syncPi hn f (.run φ w a)) =
          ((2 : ℚ) ^ (w.1.val + 1))⁻¹ / Davg n := by
      intro φ w
      simp only [syncPi]
      rw [← Finset.mul_sum, sum_qWeight, mul_one]
    simp_rw [hinner]
    calc (∑ φ : Bool, ∑ w : Prefix n, ((2 : ℚ) ^ (w.1.val + 1))⁻¹ / Davg n)
        = (∑ φ : Bool, ∑ w : Prefix n, ((2 : ℚ) ^ (w.1.val + 1))⁻¹) / Davg n := by
          simp only [Finset.sum_div]
      _ = (2 * (∑ w : Prefix n, ((2 : ℚ) ^ (w.1.val + 1))⁻¹)) / Davg n := by
          rw [Fintype.sum_bool]; ring
      _ = (2 * ((n : ℚ) / 2)) / Davg n := by rw [sum_prefix_pow]
      _ = (n : ℚ) / Davg n := by ring
  have hwait : (∑ a : WaitQ k K, syncPi hn f (.wait a)) = 1 / (2 * Davg n) := by
    simp only [syncPi]
    rw [← Finset.mul_sum, sum_qWeight_waitQ f hK]
    field_simp
  rw [hfresh, hrun, hwait]
  unfold Davg
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp
  ring



/-! ## 八、前驱求和与平稳性 -/

theorem predQueue_apply_last (a : Queue k K) (c : Bool × Fin k) (hK : 1 ≤ K) :
    predQueue a c ⟨K - 1, by omega⟩ = c := by
  simp only [predQueue]
  rw [dif_neg (by show ¬ (K - 1 + 1 < K); omega)]

theorem eq_predQueue_of_pushPair {a a' : Queue k K} {x : Bool × Fin k} (hK : 1 ≤ K)
    (h : pushPair x a' = a) :
    a' = predQueue a (a' ⟨K - 1, by omega⟩) ∧ x = a ⟨0, by omega⟩ := by
  constructor
  · funext i
    by_cases hi : i.val + 1 < K
    · have hpos : (⟨i.val + 1, by omega⟩ : Fin K).val ≠ 0 := by simp
      have hval := congrFun h ⟨i.val + 1, by omega⟩
      rw [pushPair_pos _ _ hpos] at hval
      have hidx : (⟨i.val + 1 - 1, by omega⟩ : Fin K) = i :=
        Fin.ext (Nat.add_sub_cancel i.val 1)
      rw [hidx] at hval
      simp only [predQueue]
      rw [dif_pos hi]
      simpa using hval
    · have hiK : i.val = K - 1 := by have := i.isLt; omega
      simp only [predQueue]
      rw [dif_neg hi]
      congr 1
      exact Fin.ext (by omega)
  · have h0 := congrFun h ⟨0, by omega⟩
    rw [pushPair_zero _ _ rfl] at h0
    exact h0

/-- 前驱队列求和：`pushPair x a' = a` 的前驱恰为全部 `predQueue a c`。 -/
theorem sum_queue_push (a : Queue k K) (hK : 1 ≤ K) (x : Bool × Fin k)
    (C : Queue k K → ℚ) :
    (∑ a' : Queue k K, if pushPair x a' = a then C a' else 0)
      = if hx : x = a ⟨0, by omega⟩ then ∑ c : Bool × Fin k, C (predQueue a c) else 0 := by
  by_cases hx : x = a ⟨0, by omega⟩
  · rw [dif_pos hx]
    let e : (Bool × Fin k) ≃ {a' : Queue k K // pushPair x a' = a} :=
      { toFun := fun c => ⟨predQueue a c, by rw [hx]; exact pushPair_predQueue a c hK⟩
        invFun := fun a' => a'.1 ⟨K - 1, by omega⟩
        left_inv := fun c => predQueue_apply_last a c hK
        right_inv := fun a' => by
          apply Subtype.ext
          exact (eq_predQueue_of_pushPair hK a'.2).1.symm }
    have hsum : (∑ a' : Queue k K, if pushPair x a' = a then C a' else 0)
        = ∑ a' : {a' : Queue k K // pushPair x a' = a}, C a'.1 := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype (p := fun a' => pushPair x a' = a)
        (Finset.univ.filter (fun a' => pushPair x a' = a)) (by intro a'; simp) C
    rw [hsum]
    exact (Fintype.sum_equiv e (fun c => C (predQueue a c))
      (fun a' : {a' : Queue k K // pushPair x a' = a} => C a'.1)
      (fun c => rfl)).symm
  · rw [dif_neg hx]
    refine Finset.sum_eq_zero (fun a' _ => ?_)
    by_cases h : pushPair x a' = a
    · exfalso
      exact hx (eq_predQueue_of_pushPair hK h).2
    · simp [h]

/-- 前驱队列乘积和。 -/
theorem sum_predQueue_prod_pairW (f : (Fin n → Bool) → Fin k) {K : ℕ} (hK : 1 ≤ K)
    (a : Queue k K) :
    (∑ c : Bool × Fin k, ∏ i : Fin K, pairW f (predQueue a c i)) =
      ∏ i : Fin (K - 1), pairW f (a ⟨i.val + 1, by have := i.isLt; omega⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  have hpred : ∀ c : Bool × Fin k, predQueue a c = Fin.snoc (fun i : Fin m => a i.succ) c := by
    intro c
    funext i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp [predQueue, Fin.snoc_last]
    · simp [predQueue, Fin.snoc_castSucc, Fin.succ]
  have hprod : ∀ c : Bool × Fin k, (∏ i : Fin (m + 1), pairW f (predQueue a c i)) =
      pairW f c * ∏ i : Fin m, pairW f (a i.succ) := by
    intro c
    rw [hpred c, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.succ]
    rw [mul_comm]
  calc (∑ c : Bool × Fin k, ∏ i : Fin (m + 1), pairW f (predQueue a c i))
      = ∑ c : Bool × Fin k, (pairW f c * ∏ i : Fin m, pairW f (a i.succ)) :=
        Finset.sum_congr rfl (fun c _ => hprod c)
    _ = (∑ c : Bool × Fin k, pairW f c) * ∏ i : Fin m, pairW f (a i.succ) := by
        rw [Finset.sum_mul]
    _ = ∏ i : Fin m, pairW f (a i.succ) := by rw [sum_pairW, one_mul]

/-- 封块词换元 `(w,b) ↦ sealWordFrom w b`。 -/
def sealEquiv (n : ℕ) (hn : 1 ≤ n) : (Fin (n - 1) → Bool) × Bool ≃ (Fin n → Bool) where
  toFun p := sealWordFrom (n := n) p.1 p.2
  invFun u := (fun i => u ⟨i.val, by omega⟩, u ⟨n - 1, by omega⟩)
  left_inv := by
    rintro ⟨w, b⟩
    apply Prod.ext
    · funext i
      simp only [sealWordFrom]
      rw [dif_pos i.isLt]
    · simp only [sealWordFrom]
      rw [dif_neg (by omega : ¬ (n - 1 < n - 1))]
  right_inv := by
    intro u
    funext i
    simp only [sealWordFrom]
    by_cases hi : i.val < n - 1
    · rw [dif_pos hi]
    · rw [dif_neg hi]
      congr 1
      exact Fin.ext (by simp only; have := i.isLt; omega)

theorem sealWordFrom_last (hn : 1 ≤ n) (w : Fin (n - 1) → Bool) (b : Bool) :
    sealWordFrom (n := n) w b ⟨n - 1, by omega⟩ = b := by
  simp only [sealWordFrom]
  rw [dif_neg (by simp)]

theorem sealWordFrom_init (hn : 1 ≤ n) (w : Fin (n - 1) → Bool) (b : Bool) (i : Fin (n - 1)) :
    sealWordFrom (n := n) w b ⟨i.val, by omega⟩ = w i := by
  simp only [sealWordFrom]
  rw [dif_pos i.isLt]

/-- 纤维指示和。 -/
theorem sum_fiber_indicator (f : (Fin n → Bool) → Fin k) (a : Fin k) :
    (∑ u : Fin n → Bool, if f u = a then (1 : ℚ) else 0) = (fiberCard f a : ℚ) := by
  rw [fiberCard, Finset.sum_boole, Fintype.card_subtype]



/-- `Fin.snoc` 等式判据。 -/
theorem snoc_eq_iff {m : ℕ} {w : Fin m → Bool} {w' : Fin (m + 1) → Bool} {b : Bool} :
    Fin.snoc w b = w' ↔ (∀ i : Fin m, w i = w' i.castSucc) ∧ b = w' (Fin.last m) := by
  constructor
  · intro h
    constructor
    · intro i
      rw [← h, Fin.snoc_castSucc]
    · rw [← h, Fin.snoc_last]
  · rintro ⟨h1, h2⟩
    funext i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · rw [Fin.snoc_last, h2]
    · rw [Fin.snoc_castSucc, h1 i']

/-! ## 构造子注入与互斥 -/

theorem run_inj {φ1 φ2 : Bool} {w1 w2 : Prefix n} {a1 a2 : Queue k K}
    (h : (SyncQ.run φ1 w1 a1 : SyncQ n k K) = .run φ2 w2 a2) :
    φ1 = φ2 ∧ w1 = w2 ∧ a1 = a2 := by
  cases h
  exact ⟨rfl, rfl, rfl⟩

theorem fresh_inj {a1 a2 : Queue k K} (h : (SyncQ.fresh a1 : SyncQ n k K) = .fresh a2) :
    a1 = a2 := by
  cases h
  rfl

theorem wait_inj {a1 a2 : WaitQ k K} (h : (SyncQ.wait a1 : SyncQ n k K) = .wait a2) :
    a1 = a2 := by
  cases h
  rfl

theorem run_ne_fresh {φ : Bool} {w : Prefix n} {a a' : Queue k K}
    (h : (SyncQ.run φ w a : SyncQ n k K) = .fresh a') : False := by cases h

theorem run_ne_wait {φ : Bool} {w : Prefix n} {a : Queue k K} {a' : WaitQ k K}
    (h : (SyncQ.run φ w a : SyncQ n k K) = .wait a') : False := by cases h

theorem fresh_ne_run {a : Queue k K} {φ : Bool} {w : Prefix n} {a' : Queue k K}
    (h : (SyncQ.fresh a : SyncQ n k K) = .run φ w a') : False := by cases h

theorem fresh_ne_wait {a : Queue k K} {a' : WaitQ k K}
    (h : (SyncQ.fresh a : SyncQ n k K) = .wait a') : False := by cases h

theorem wait_ne_fresh {a : WaitQ k K} {a' : Queue k K}
    (h : (SyncQ.wait a : SyncQ n k K) = .fresh a') : False := by cases h

theorem wait_ne_run {a : WaitQ k K} {φ : Bool} {w : Prefix n} {a' : Queue k K}
    (h : (SyncQ.wait a : SyncQ n k K) = .run φ w a') : False := by cases h

/-- `pushPair x (predQueue a c) = a` 当且仅当 `x = a 0`。 -/
theorem pushPair_predQueue_eq_iff (a : Queue k K) (c : Bool × Fin k) (hK : 1 ≤ K)
    (x : Bool × Fin k) : pushPair x (predQueue a c) = a ↔ x = a ⟨0, by omega⟩ := by
  constructor
  · intro h
    have h0 := congrFun h ⟨0, by omega⟩
    rw [pushPair_zero _ _ rfl] at h0
    exact h0
  · intro hx
    rw [hx]
    exact pushPair_predQueue a c hK

/-- 封块词双支合并（对任意 `G`）。 -/
theorem sum_seal_words_both (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) (x : Fin k)
    (G : Bool → (Fin (n - 1) → Bool) → ℚ) :
    (∑ w : Fin (n - 1) → Bool,
        if f (sealWordFrom (n := n) w false) = x then G false w else 0)
      + (∑ w : Fin (n - 1) → Bool,
        if f (sealWordFrom (n := n) w true) = x then G true w else 0)
      = ∑ u : Fin n → Bool, if f u = x then
          G (u ⟨n - 1, by omega⟩) (fun i : Fin (n - 1) => u ⟨i.val, by omega⟩) else 0 := by
  have h := Fintype.sum_equiv (sealEquiv n hn)
    (fun p : (Fin (n - 1) → Bool) × Bool =>
      if f (sealWordFrom (n := n) p.1 p.2) = x then G p.2 p.1 else 0)
    (fun u : Fin n → Bool =>
      if f u = x then
        G (u ⟨n - 1, by omega⟩) (fun i : Fin (n - 1) => u ⟨i.val, by omega⟩) else 0)
    (fun p => by
      rcases p with ⟨w, b⟩
      have hlast : sealWordFrom (n := n) w b ⟨n - 1, by omega⟩ = b := sealWordFrom_last hn w b
      have hinit : (fun i : Fin (n - 1) => sealWordFrom (n := n) w b ⟨i.val, by omega⟩) = w := by
        funext i
        exact sealWordFrom_init hn w b i
      change (if f (sealWordFrom (n := n) w b) = x then G b w else 0) =
        if f (sealWordFrom (n := n) w b) = x then
          G (sealWordFrom (n := n) w b ⟨n - 1, by omega⟩)
            (fun i : Fin (n - 1) => sealWordFrom (n := n) w b ⟨i.val, by omega⟩) else 0
      rw [hlast, hinit])
  rw [← h]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  rw [Finset.sum_add_distrib]
  exact add_comm _ _

/-- 前驱下标 `j-1`（`n` 中）。 -/
def predJ (j : Fin n) : Fin n := ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩

/-- 前驱前缀词：`w` 去掉末位。 -/
def initW {j : Fin n} (w : Fin j.val → Bool) : Fin (predJ j).val → Bool :=
  fun i => w ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le j.val 1)⟩

/-- 末位（`j` 非零时）。 -/
def lastW {j : Fin n} (w : Fin j.val → Bool) (hj : 0 < j.val) : Bool :=
  w ⟨j.val - 1, by omega⟩

/-- 正相位 `run` 目标的前驱判据。 -/
theorem step_eq_run_pred_iff (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k)
    {φ : Bool} {a : Queue k K} {j : Fin n} {w : Fin j.val → Bool} (hj : 0 < j.val) (b : Bool)
    (p : SyncQ n k K) :
    step hn f b p = .run φ ⟨j, w⟩ a ↔
      p = .run φ ⟨predJ j, initW w⟩ a ∧ b = lastW w hj := by
  constructor
  · intro hstepEq
    cases p with
    | fresh a' =>
        rw [step_fresh] at hstepEq
        obtain ⟨hφ, hw, ha⟩ := run_inj hstepEq
        have hval := congrArg (fun x : Prefix n => x.1.val) hw
        simp [emptyP, emptyPrefix] at hval
        omega
    | wait a' =>
        rw [step_wait] at hstepEq
        exact absurd hstepEq (fun h => fresh_ne_run h)
    | run φ' w' a' =>
        obtain ⟨j', w'⟩ := w'
        by_cases hlt : j'.val + 1 < n
        · rw [step_run_append hn f hlt] at hstepEq
          obtain ⟨hφ, hw, ha⟩ := run_inj hstepEq
          have hlen : j'.val + 1 = j.val := by
            have := congrArg (fun x : Prefix n => x.1.val) hw
            simpa using this
          have hword := prefix_word_eq hw
          have hw' : ∀ i : Fin j'.val, w' i = w ⟨i.val, by omega⟩ := by
            intro i
            have hi := hword i.castSucc
            simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.val_mk] at hi
            exact hi
          have hb : b = lastW w hj := by
            have hi := hword (Fin.last j'.val)
            simp only [Fin.snoc_last, Fin.val_last, Fin.val_mk] at hi
            have hlen' : j'.val = j.val - 1 := by omega
            have hlast : (⟨j'.val, by omega⟩ : Fin j.val) =
                ⟨j.val - 1, by omega⟩ := Fin.ext hlen'
            unfold lastW
            rw [← hlast]
            exact hi
          refine ⟨?_, hb⟩
          rw [ha]
          congr 1
          refine prefix_ext (p := ⟨j', w'⟩) (q := ⟨predJ j, initW w⟩) ?_ ?_
          · show j'.val = j.val - 1; omega
          · intro i
            exact hw' i
        · have hseal : j'.val + 1 = n := by have := j'.isLt; omega
          rw [step_run_seal hn f (by omega) a' b] at hstepEq
          split_ifs at hstepEq <;> cases hstepEq
  · rintro ⟨rfl, rfl⟩
    have hlt : (predJ j).val + 1 < n := by
      show j.val - 1 + 1 < n
      have := j.isLt; omega
    rw [step_run_append hn f hlt]
    congr 1
    refine prefix_ext ?_ ?_
    · show (predJ j).val + 1 = j.val
      show j.val - 1 + 1 = j.val
      omega
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · dsimp only
        rw [Fin.snoc_last]
        unfold lastW predJ
        rfl
      · dsimp only
        rw [Fin.snoc_castSucc]
        unfold initW
        rfl

/-- 零相位 `run` 目标的前驱判据。 -/
theorem step_eq_run_empty_iff (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k)
    {φ : Bool} {a : Queue k K} (b : Bool) (p : SyncQ n k K) :
    step hn f b p = .run φ (emptyP hn) a ↔ p = .fresh a ∧ b = φ := by
  constructor
  · intro hstepEq
    cases p with
    | fresh a' =>
        rw [step_fresh] at hstepEq
        obtain ⟨hφ, hw, ha⟩ := run_inj hstepEq
        exact ⟨by rw [ha], by rw [hφ]⟩
    | wait a' =>
        rw [step_wait] at hstepEq
        exact absurd hstepEq (fun h => fresh_ne_run h)
    | run φ' w' a' =>
        obtain ⟨j', w'⟩ := w'
        by_cases hlt : j'.val + 1 < n
        · rw [step_run_append hn f hlt] at hstepEq
          obtain ⟨hφ, hw, ha⟩ := run_inj hstepEq
          have hval := congrArg (fun x : Prefix n => x.1.val) hw
          simp [emptyP, emptyPrefix] at hval
        · have hseal : j'.val + 1 = n := by have := j'.isLt; omega
          rw [step_run_seal hn f (by omega) a' b] at hstepEq
          split_ifs at hstepEq <;> cases hstepEq
  · rintro ⟨rfl, rfl⟩
    rw [step_fresh]

/-! ## 辅助 -/

/-- 长度 `n-1` 的固定下标。 -/
abbrev hm1 (n : ℕ) (hn : 1 ≤ n) : Fin n := ⟨n - 1, by omega⟩

theorem hm1_val (n : ℕ) (hn : 1 ≤ n) : (hm1 n hn).val = n - 1 := rfl

theorem hm1_not_lt (n : ℕ) (hn : 1 ≤ n) : ¬ (hm1 n hn).val + 1 < n := by
  show ¬ (n - 1 + 1 < n); omega

theorem hm1_add (n : ℕ) (hn : 1 ≤ n) : (hm1 n hn).val + 1 = n := by
  show n - 1 + 1 = n; omega

theorem fresh_eq_fresh_iff {a1 a2 : Queue k K} :
    (SyncQ.fresh a1 : SyncQ n k K) = .fresh a2 ↔ a1 = a2 :=
  ⟨fresh_inj, fun h => by rw [h]⟩

theorem wait_eq_wait_iff {a1 a2 : WaitQ k K} :
    (SyncQ.wait a1 : SyncQ n k K) = .wait a2 ↔ a1 = a2 :=
  ⟨wait_inj, fun h => by rw [h]⟩

theorem ite_sum {α : Type*} (P : Prop) [Decidable P] (s : Finset α) (F : α → ℚ) :
    (if P then ∑ c ∈ s, F c else 0) = ∑ c ∈ s, if P then F c else 0 := by
  by_cases h : P <;> simp [h]

/-- 等待态构造（由槽 0 旗标为 0）。 -/
def waitOf (a : Queue k K) (hK : 1 ≤ K) (hflag : (a ⟨0, by omega⟩).1 = false) :
    SyncQ n k K :=
  .wait ⟨a, by
    intro i hi
    have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [hi0]; exact hflag⟩

theorem waitOf_wait {a : Queue k K} (hK : 1 ≤ K) (hflag : (a ⟨0, by omega⟩).1 = false) :
    waitOf (n := n) a hK hflag =
      .wait ⟨a, by intro i hi; have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi; rw [hi0]; exact hflag⟩ := rfl

/-- `run true` 在 `|w|+1 = n` 时封块到 `fresh`。 -/
theorem step_run_seal_true (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k)
    {j' : Fin n} (h : ¬ j'.val + 1 < n) (u : Fin j'.val → Bool) (a' : Queue k K) (b : Bool) :
    step hn f b (.run true ⟨j', u⟩ a') =
      .fresh (pushPair (true, f (sealWordFrom (n := n) u b)) a') := by
  rw [step_run_seal hn f h a' b]
  simp [sealWord]

/-- `run false` 在 `|w|+1 = n` 时封块到 `wait`。 -/
theorem step_run_seal_false (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k)
    {j' : Fin n} (h : ¬ j'.val + 1 < n) (u : Fin j'.val → Bool) (a' : Queue k K) (b : Bool) :
    step hn f b (.run false ⟨j', u⟩ a') =
      .wait ⟨pushPair (false, f (sealWordFrom (n := n) u b)) a',
        pushPair_waitLegit _ rfl a'⟩ := by
  rw [step_run_seal hn f h a' b]
  simp [sealWord]

/-! ## 各目标类型的前驱和 -/

/-- 零相位 `run` 目标的前驱和。 -/
theorem sum_pre_run_empty_b (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k)
    {φ : Bool} {a : Queue k K} (b : Bool) :
    (∑ p : SyncQ n k K, if step hn f b p = .run φ (emptyP hn) a then syncPi hn f p else 0)
      = if b = φ then syncPi hn f (.fresh a) else 0 := by
  by_cases hb : b = φ
  · rw [if_pos hb]
    rw [Finset.sum_eq_single (.fresh a)]
    · rw [if_pos ((step_eq_run_empty_iff hn f b (.fresh a)).2 ⟨rfl, hb⟩)]
    · intro p _ hp
      have hne : step hn f b p ≠ .run φ (emptyP hn) a := by
        intro h
        exact hp ((step_eq_run_empty_iff hn f b p).1 h).1
      rw [if_neg hne]
    · intro h; simp at h
  · rw [if_neg hb]
    refine Finset.sum_eq_zero (fun p _ => ?_)
    have hne : step hn f b p ≠ .run φ (emptyP hn) a := by
      intro h
      exact hb ((step_eq_run_empty_iff hn f b p).1 h).2
    rw [if_neg hne]

/-- 正相位 `run` 目标的前驱和。 -/
theorem sum_pre_run_pos_b (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k)
    {φ : Bool} {a : Queue k K} {j : Fin n} {w : Fin j.val → Bool} (hj : 0 < j.val) (b : Bool) :
    (∑ p : SyncQ n k K, if step hn f b p = .run φ ⟨j, w⟩ a then syncPi hn f p else 0)
      = if b = lastW w hj then
          syncPi hn f (.run φ ⟨predJ j, initW w⟩ a) else 0 := by
  by_cases hb : b = lastW w hj
  · rw [if_pos hb]
    rw [Finset.sum_eq_single (.run φ ⟨predJ j, initW w⟩ a)]
    · have hstep : step hn f b (.run φ ⟨predJ j, initW w⟩ a) = .run φ ⟨j, w⟩ a :=
        (step_eq_run_pred_iff hn f hj b _).2 ⟨rfl, hb⟩
      rw [if_pos hstep]
    · intro p _ hp
      have hne : step hn f b p ≠ .run φ ⟨j, w⟩ a := by
        intro h
        have hh := (step_eq_run_pred_iff hn f hj b p).1 h
        exact hp hh.1
      rw [if_neg hne]
    · intro h; simp at h
  · rw [if_neg hb]
    refine Finset.sum_eq_zero (fun p _ => ?_)
    have hne : step hn f b p ≠ .run φ ⟨j, w⟩ a := by
      intro h
      exact hb ((step_eq_run_pred_iff hn f hj b p).1 h).2
    rw [if_neg hne]

/-- 封块到 `fresh` 目标（槽 0 旗标 1）：固定输入位 `b` 的前驱和。 -/
theorem sum_pre_fresh_true_b (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k)
    (hK : 1 ≤ K) (a : Queue k K) (b : Bool)
    (hflag : (a ⟨0, by omega⟩).1 = true) :
    (∑ p : SyncQ n k K, if step hn f b p = .fresh a then syncPi hn f p else 0)
      = ∑ w : Fin (n - 1) → Bool, ∑ c : Bool × Fin k,
          if f (sealWordFrom (n := n) w b) = (a ⟨0, by omega⟩).2 then
            syncPi hn f (.run true ⟨hm1 n hn, w⟩ (predQueue a c)) else 0 := by
  have hK0 : 0 < K := by omega
  rw [sum_syncQ]
  have hfresh : (∑ a' : Queue k K,
      (if step hn f b (.fresh a') = .fresh a then syncPi hn f (.fresh a') else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun a' _ => ?_)
    rw [step_fresh, if_neg (fun h => run_ne_fresh h)]
  have hwait : (∑ a' : WaitQ k K,
      (if step hn f b (.wait a') = .fresh a then syncPi hn f (.wait a') else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun a' _ => ?_)
    rw [step_wait]
    have hne : (SyncQ.fresh a'.1 : SyncQ n k K) ≠ .fresh a := by
      intro h
      have h1 : a'.1 = a := fresh_inj h
      have hf : (a'.1 ⟨0, hK0⟩).1 = false := a'.2 ⟨0, hK0⟩ rfl
      rw [h1, hflag] at hf
      exact Bool.noConfusion hf
    rw [if_neg hne]
  have hrun : (∑ φ' : Bool, ∑ w' : Prefix n, ∑ a' : Queue k K,
      (if step hn f b (.run φ' w' a') = .fresh a then syncPi hn f (.run φ' w' a') else 0))
      = ∑ w : Fin (n - 1) → Bool, ∑ c : Bool × Fin k,
          if f (sealWordFrom (n := n) w b) = (a ⟨0, by omega⟩).2 then
            syncPi hn f (.run true ⟨hm1 n hn, w⟩ (predQueue a c)) else 0 := by
    rw [Fintype.sum_bool]
    have hfalse : (∑ w' : Prefix n, ∑ a' : Queue k K,
        (if step hn f b (.run false w' a') = .fresh a then syncPi hn f (.run false w' a') else 0)) = 0 := by
      refine Finset.sum_eq_zero (fun w' _ => Finset.sum_eq_zero (fun a' _ => ?_))
      obtain ⟨j', u⟩ := w'
      by_cases hlt : j'.val + 1 < n
      · rw [step_run_append hn f hlt, if_neg (fun h => run_ne_fresh h)]
      · have hseal : j'.val + 1 = n := by have := j'.isLt; omega
        rw [step_run_seal_false hn f (by omega) u a' b]
        rw [if_neg (fun h => wait_ne_fresh h)]
    have htrue : (∑ w' : Prefix n, ∑ a' : Queue k K,
        (if step hn f b (.run true w' a') = .fresh a then syncPi hn f (.run true w' a') else 0))
        = ∑ w : Fin (n - 1) → Bool, ∑ c : Bool × Fin k,
            if f (sealWordFrom (n := n) w b) = (a ⟨0, by omega⟩).2 then
              syncPi hn f (.run true ⟨hm1 n hn, w⟩ (predQueue a c)) else 0 := by
      rw [Fintype.sum_sigma]
      rw [Finset.sum_eq_single (hm1 n hn)]
      · have hstep_all : ∀ (u : Fin (hm1 n hn).val → Bool) (a' : Queue k K),
            step hn f b (.run true ⟨hm1 n hn, u⟩ a') =
              .fresh (pushPair (true, f (sealWordFrom (n := n) u b)) a') := by
          intro u a'
          rw [step_run_seal_true hn f (hm1_not_lt n hn) u a' b]
        have hinner : ∀ u : Fin (hm1 n hn).val → Bool,
            (∑ a' : Queue k K, if step hn f b (.run true ⟨hm1 n hn, u⟩ a') = .fresh a
                then syncPi hn f (.run true ⟨hm1 n hn, u⟩ a') else 0)
            = if f (sealWordFrom (n := n) u b) = (a ⟨0, by omega⟩).2 then
                ∑ c : Bool × Fin k,
                  syncPi hn f (.run true ⟨hm1 n hn, u⟩ (predQueue a c)) else 0 := by
          intro u
          simp_rw [hstep_all u]
          simp only [fresh_eq_fresh_iff]
          rw [sum_queue_push a hK (true, f (sealWordFrom (n := n) u b))
            (fun a' => syncPi hn f (.run true ⟨hm1 n hn, u⟩ a'))]
          by_cases hx : (true, f (sealWordFrom (n := n) u b)) = a ⟨0, by omega⟩
          · have hc : f (sealWordFrom (n := n) u b) = (a ⟨0, by omega⟩).2 := by
              have h := congrArg Prod.snd hx
              simpa using h
            rw [dif_pos hx, if_pos hc]
          · have hc : f (sealWordFrom (n := n) u b) ≠ (a ⟨0, by omega⟩).2 := by
              intro hc
              exact hx (Prod.ext hflag.symm hc)
            rw [dif_neg hx, if_neg hc]
        simp_rw [hinner]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [ite_sum]
      · intro j' _ hj'
        refine Finset.sum_eq_zero (fun u _ => Finset.sum_eq_zero (fun a' _ => ?_))
        have hlt : j'.val + 1 < n := by
          have := j'.isLt
          have hne : j'.val ≠ (hm1 n hn).val := fun h => hj' (Fin.ext h)
          have hv : (hm1 n hn).val = n - 1 := hm1_val n hn
          omega
        rw [step_run_append hn f hlt, if_neg (fun h => run_ne_fresh h)]
      · intro h; simp at h
    rw [hfalse, htrue, add_zero]
  rw [hfresh, hwait, hrun]
  ring

/-- 封块到 `wait` 目标：固定输入位 `b` 的前驱和。 -/
theorem sum_pre_wait_b (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k)
    (hK : 1 ≤ K) (a : Queue k K) (b : Bool)
    (hflag : (a ⟨0, by omega⟩).1 = false) :
    (∑ p : SyncQ n k K, if step hn f b p = waitOf (n := n) a hK hflag then syncPi hn f p else 0)
      = ∑ w : Fin (n - 1) → Bool, ∑ c : Bool × Fin k,
          if f (sealWordFrom (n := n) w b) = (a ⟨0, by omega⟩).2 then
            syncPi hn f (.run false ⟨hm1 n hn, w⟩ (predQueue a c)) else 0 := by
  have hK0 : 0 < K := by omega
  have hlegit : WaitLegit a := by
    intro i hi
    have hi0 : i = ⟨0, hK0⟩ := Fin.ext hi
    rw [hi0]; exact hflag
  have hwaitEq : waitOf (n := n) a hK hflag = .wait ⟨a, hlegit⟩ := by
    unfold waitOf
    rfl
  rw [hwaitEq]
  rw [sum_syncQ]
  have hfresh : (∑ a' : Queue k K,
      (if step hn f b (.fresh a') = .wait ⟨a, hlegit⟩ then syncPi hn f (.fresh a') else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun a' _ => ?_)
    rw [step_fresh, if_neg (fun h => run_ne_wait h)]
  have hwait : (∑ a' : WaitQ k K,
      (if step hn f b (.wait a') = .wait ⟨a, hlegit⟩ then syncPi hn f (.wait a') else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun a' _ => ?_)
    rw [step_wait, if_neg (fun h => fresh_ne_wait h)]
  have hrun : (∑ φ' : Bool, ∑ w' : Prefix n, ∑ a' : Queue k K,
      (if step hn f b (.run φ' w' a') = .wait ⟨a, hlegit⟩ then syncPi hn f (.run φ' w' a') else 0))
      = ∑ w : Fin (n - 1) → Bool, ∑ c : Bool × Fin k,
          if f (sealWordFrom (n := n) w b) = (a ⟨0, by omega⟩).2 then
            syncPi hn f (.run false ⟨hm1 n hn, w⟩ (predQueue a c)) else 0 := by
    rw [Fintype.sum_bool]
    have htrue : (∑ w' : Prefix n, ∑ a' : Queue k K,
        (if step hn f b (.run true w' a') = .wait ⟨a, hlegit⟩ then syncPi hn f (.run true w' a') else 0)) = 0 := by
      refine Finset.sum_eq_zero (fun w' _ => Finset.sum_eq_zero (fun a' _ => ?_))
      obtain ⟨j', u⟩ := w'
      by_cases hlt : j'.val + 1 < n
      · rw [step_run_append hn f hlt, if_neg (fun h => run_ne_wait h)]
      · have hseal : j'.val + 1 = n := by have := j'.isLt; omega
        rw [step_run_seal_true hn f (by omega) u a' b]
        rw [if_neg (fun h => fresh_ne_wait h)]
    have hfalse : (∑ w' : Prefix n, ∑ a' : Queue k K,
        (if step hn f b (.run false w' a') = .wait ⟨a, hlegit⟩ then syncPi hn f (.run false w' a') else 0))
        = ∑ w : Fin (n - 1) → Bool, ∑ c : Bool × Fin k,
            if f (sealWordFrom (n := n) w b) = (a ⟨0, by omega⟩).2 then
              syncPi hn f (.run false ⟨hm1 n hn, w⟩ (predQueue a c)) else 0 := by
      rw [Fintype.sum_sigma]
      rw [Finset.sum_eq_single (hm1 n hn)]
      · have hstep_all : ∀ (u : Fin (hm1 n hn).val → Bool) (a' : Queue k K),
            step hn f b (.run false ⟨hm1 n hn, u⟩ a') =
              .wait ⟨pushPair (false, f (sealWordFrom (n := n) u b)) a',
                pushPair_waitLegit _ rfl a'⟩ := by
          intro u a'
          rw [step_run_seal_false hn f (hm1_not_lt n hn) u a' b]
        have hinner : ∀ u : Fin (hm1 n hn).val → Bool,
            (∑ a' : Queue k K, if step hn f b (.run false ⟨hm1 n hn, u⟩ a') = .wait ⟨a, hlegit⟩
                then syncPi hn f (.run false ⟨hm1 n hn, u⟩ a') else 0)
            = if f (sealWordFrom (n := n) u b) = (a ⟨0, by omega⟩).2 then
                ∑ c : Bool × Fin k,
                  syncPi hn f (.run false ⟨hm1 n hn, u⟩ (predQueue a c)) else 0 := by
          intro u
          simp_rw [hstep_all u]
          have hcond : ∀ a' : Queue k K,
              (.wait ⟨pushPair (false, f (sealWordFrom (n := n) u b)) a',
                  pushPair_waitLegit _ rfl a'⟩ : SyncQ n k K) = .wait ⟨a, hlegit⟩ ↔
                pushPair (false, f (sealWordFrom (n := n) u b)) a' = a := by
            intro a'
            rw [wait_eq_wait_iff, Subtype.ext_iff]
          simp_rw [hcond]
          rw [sum_queue_push a hK (false, f (sealWordFrom (n := n) u b))
            (fun a' => syncPi hn f (.run false ⟨hm1 n hn, u⟩ a'))]
          by_cases hx : (false, f (sealWordFrom (n := n) u b)) = a ⟨0, by omega⟩
          · have hc : f (sealWordFrom (n := n) u b) = (a ⟨0, by omega⟩).2 := by
              have h := congrArg Prod.snd hx
              simpa using h
            rw [dif_pos hx, if_pos hc]
          · have hc : f (sealWordFrom (n := n) u b) ≠ (a ⟨0, by omega⟩).2 := by
              intro hc
              exact hx (Prod.ext hflag.symm hc)
            rw [dif_neg hx, if_neg hc]
        simp_rw [hinner]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [ite_sum]
      · intro j' _ hj'
        refine Finset.sum_eq_zero (fun u _ => Finset.sum_eq_zero (fun a' _ => ?_))
        have hlt : j'.val + 1 < n := by
          have := j'.isLt
          have hne : j'.val ≠ (hm1 n hn).val := fun h => hj' (Fin.ext h)
          have hv : (hm1 n hn).val = n - 1 := hm1_val n hn
          omega
        rw [step_run_append hn f hlt, if_neg (fun h => run_ne_wait h)]
      · intro h; simp at h
    rw [htrue, hfalse, zero_add]
  rw [hfresh, hwait, hrun]
  ring

/-- `fresh` 目标（槽 0 旗标 0）：固定输入位 `b` 的前驱和 = 等待态质量。 -/
theorem sum_pre_fresh_false_b (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k)
    (hK : 1 ≤ K) (a : Queue k K) (b : Bool)
    (hflag : (a ⟨0, by omega⟩).1 = false) :
    (∑ p : SyncQ n k K, if step hn f b p = .fresh a then syncPi hn f p else 0)
      = syncPi hn f (waitOf (n := n) a hK hflag) := by
  have hK0 : 0 < K := by omega
  have hlegit : WaitLegit a := by
    intro i hi
    have hi0 : i = ⟨0, hK0⟩ := Fin.ext hi
    rw [hi0]; exact hflag
  have hwaitEq : waitOf (n := n) a hK hflag = .wait ⟨a, hlegit⟩ := by
    unfold waitOf
    rfl
  rw [sum_syncQ]
  have hfresh : (∑ a' : Queue k K,
      (if step hn f b (.fresh a') = .fresh a then syncPi hn f (.fresh a') else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun a' _ => ?_)
    rw [step_fresh, if_neg (fun h => run_ne_fresh h)]
  have hrun : (∑ φ' : Bool, ∑ w' : Prefix n, ∑ a' : Queue k K,
      (if step hn f b (.run φ' w' a') = .fresh a then syncPi hn f (.run φ' w' a') else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun φ' _ => Finset.sum_eq_zero (fun w' _ =>
      Finset.sum_eq_zero (fun a' _ => ?_)))
    obtain ⟨j', u⟩ := w'
    by_cases hlt : j'.val + 1 < n
    · rw [step_run_append hn f hlt, if_neg (fun h => run_ne_fresh h)]
    · have hseal : j'.val + 1 = n := by have := j'.isLt; omega
      cases φ' with
      | true =>
          rw [step_run_seal_true hn f (by omega) u a' b]
          have hne : (SyncQ.fresh (pushPair (true, f (sealWordFrom (n := n) u b)) a') : SyncQ n k K)
              ≠ .fresh a := by
            intro h
            have ha := fresh_inj h
            have h0 := congrFun ha ⟨0, hK0⟩
            rw [pushPair_zero _ _ rfl] at h0
            have hfst := congrArg Prod.fst h0
            simp only at hfst
            have hf : (a ⟨0, hK0⟩).1 = false := hflag
            rw [hf] at hfst
            exact Bool.noConfusion hfst
          rw [if_neg hne]
      | false =>
          rw [step_run_seal_false hn f (by omega) u a' b]
          rw [if_neg (fun h => wait_ne_fresh h)]
  have hwait : (∑ a' : WaitQ k K,
      (if step hn f b (.wait a') = .fresh a then syncPi hn f (.wait a') else 0))
      = syncPi hn f (.wait ⟨a, hlegit⟩) := by
    rw [Finset.sum_eq_single (⟨a, hlegit⟩ : WaitQ k K)]
    · rw [if_pos (by rw [step_wait])]
    · intro a' _ ha'
      have hne : step hn f b (.wait a') ≠ .fresh a := by
        rw [step_wait]
        intro h
        have h1 : a'.1 = a := fresh_inj h
        exact ha' (Subtype.ext h1)
      rw [if_neg hne]
    · intro h; simp at h
  rw [hfresh, hrun, hwaitEq]
  rw [hwait]
  ring



/-! ## 平稳质量配平 -/

theorem fiberCard_eq (f : (Fin n → Bool) → Fin k) (x : Fin k) :
    (fiberCard f x : ℚ) = (2 : ℚ) ^ n * pOf f x := by
  unfold pOf
  have h2 : ((2 : ℚ) ^ n) ≠ 0 := by positivity
  field_simp

theorem qWeight_split (f : (Fin n → Bool) → Fin k) (hK : 1 ≤ K) (a : Queue k K) :
    qWeight f a = pairW f (a ⟨0, by omega⟩) *
      ∏ i : Fin (K - 1), pairW f (a ⟨i.val + 1, by have := i.isLt; omega⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  unfold qWeight
  rw [Fin.prod_univ_succ]
  rfl

/-- 封块双支合并的公共计算：`∑ u, if f u = x then C else 0 = (fiberCard x) * C`。 -/
theorem sum_fiber_const (f : (Fin n → Bool) → Fin k) (x : Fin k) (C : ℚ) :
    (∑ u : Fin n → Bool, if f u = x then C else 0) = (fiberCard f x : ℚ) * C := by
  have h : (∑ u : Fin n → Bool, if f u = x then C else 0) =
      (∑ u : Fin n → Bool, if f u = x then (1 : ℚ) else 0) * C := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    by_cases h : f u = x <;> simp [h]
  rw [h, sum_fiber_indicator]

theorem sum_step_mass_fresh_true (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k)
    (hK : 1 ≤ K) (a : Queue k K) (hflag : (a ⟨0, by omega⟩).1 = true) :
    (∑ p : SyncQ n k K,
        if step0 hn f p = .fresh a then syncPi hn f p else 0) +
    (∑ p : SyncQ n k K,
        if step1 hn f p = .fresh a then syncPi hn f p else 0)
      = 2 * syncPi hn f (.fresh a) := by
  have hK0 : 0 < K := by omega
  unfold step0 step1
  rw [sum_pre_fresh_true_b hn f hK a false hflag, sum_pre_fresh_true_b hn f hK a true hflag]
  -- 把 ∑c 提出 if
  have hpull : ∀ (b : Bool),
      (∑ w : Fin (n - 1) → Bool, ∑ c : Bool × Fin k,
        if f (sealWordFrom (n := n) w b) = (a ⟨0, by omega⟩).2 then
          syncPi hn f (.run true ⟨hm1 n hn, w⟩ (predQueue a c)) else 0)
      = ∑ w : Fin (n - 1) → Bool,
        if f (sealWordFrom (n := n) w b) = (a ⟨0, by omega⟩).2 then
          ∑ c : Bool × Fin k,
            syncPi hn f (.run true ⟨hm1 n hn, w⟩ (predQueue a c)) else 0 := by
    intro b
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [← ite_sum]
  rw [hpull false, hpull true]
  rw [sum_seal_words_both f hn (a ⟨0, by omega⟩).2
    (fun b w => ∑ c : Bool × Fin k,
      syncPi hn f (.run true ⟨hm1 n hn, w⟩ (predQueue a c)))]
  -- 内层和
  have hinner : ∀ u : Fin n → Bool,
      (∑ c : Bool × Fin k,
        syncPi hn f (.run true ⟨hm1 n hn, fun i : Fin (n - 1) => u ⟨i.val, by omega⟩⟩
          (predQueue a c)))
      = ((2 : ℚ) ^ n)⁻¹ / Davg n *
          ∏ i : Fin (K - 1), pairW f (a ⟨i.val + 1, by have := i.isLt; omega⟩) := by
    intro u
    have hterm : ∀ c : Bool × Fin k,
        syncPi hn f (.run true ⟨hm1 n hn, fun i : Fin (n - 1) => u ⟨i.val, by omega⟩⟩
          (predQueue a c))
        = ((2 : ℚ) ^ n)⁻¹ / Davg n * qWeight f (predQueue a c) := by
      intro c
      simp only [syncPi]
      rw [hm1_add n hn]
    simp_rw [hterm, qWeight]
    rw [← Finset.mul_sum, sum_predQueue_prod_pairW f hK a]
  simp_rw [hinner]
  rw [sum_fiber_const f (a ⟨0, by omega⟩).2
    (((2 : ℚ) ^ n)⁻¹ / Davg n *
      ∏ i : Fin (K - 1), pairW f (a ⟨i.val + 1, by have := i.isLt; omega⟩))]
  -- 算术：fiberCard * C = 2 * π(fresh a)
  set p0 : ℚ := pOf f (a ⟨0, by omega⟩).2 with hp0
  set T : ℚ := ∏ i : Fin (K - 1), pairW f (a ⟨i.val + 1, by have := i.isLt; omega⟩) with hT
  have hfc : (fiberCard f (a ⟨0, by omega⟩).2 : ℚ) = (2 : ℚ) ^ n * p0 := fiberCard_eq f _
  have hpi : syncPi hn f (.fresh a) = (1 / Davg n) * (p0 / 2 * T) := by
    simp only [syncPi]
    rw [qWeight_split f hK a, hT]
    simp only [pairW]
    rw [← hp0]
  rw [hfc, hpi]
  have hpow : (2 : ℚ) ^ n * ((2 : ℚ) ^ n)⁻¹ = 1 := by
    have h2 : ((2 : ℚ) ^ n) ≠ 0 := by positivity
    field_simp
  calc (2 : ℚ) ^ n * p0 * (((2 : ℚ) ^ n)⁻¹ / Davg n * T)
      = (p0 * T) * ((2 : ℚ) ^ n * ((2 : ℚ) ^ n)⁻¹ / Davg n) := by ring
    _ = (p0 * T) * (1 / Davg n) := by rw [hpow]
    _ = 2 * ((1 / Davg n) * (p0 / 2 * T)) := by ring

theorem sum_step_mass_wait (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k)
    (hK : 1 ≤ K) (a : Queue k K) (hflag : (a ⟨0, by omega⟩).1 = false) :
    (∑ p : SyncQ n k K,
        if step0 hn f p = waitOf (n := n) a hK hflag then syncPi hn f p else 0) +
    (∑ p : SyncQ n k K,
        if step1 hn f p = waitOf (n := n) a hK hflag then syncPi hn f p else 0)
      = 2 * syncPi hn f (waitOf (n := n) a hK hflag) := by
  have hK0 : 0 < K := by omega
  have hlegit : WaitLegit a := by
    intro i hi
    have hi0 : i = ⟨0, hK0⟩ := Fin.ext hi
    rw [hi0]; exact hflag
  unfold step0 step1
  rw [sum_pre_wait_b hn f hK a false hflag, sum_pre_wait_b hn f hK a true hflag]
  have hpull : ∀ (b : Bool),
      (∑ w : Fin (n - 1) → Bool, ∑ c : Bool × Fin k,
        if f (sealWordFrom (n := n) w b) = (a ⟨0, by omega⟩).2 then
          syncPi hn f (.run false ⟨hm1 n hn, w⟩ (predQueue a c)) else 0)
      = ∑ w : Fin (n - 1) → Bool,
        if f (sealWordFrom (n := n) w b) = (a ⟨0, by omega⟩).2 then
          ∑ c : Bool × Fin k,
            syncPi hn f (.run false ⟨hm1 n hn, w⟩ (predQueue a c)) else 0 := by
    intro b
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [← ite_sum]
  rw [hpull false, hpull true]
  rw [sum_seal_words_both f hn (a ⟨0, by omega⟩).2
    (fun b w => ∑ c : Bool × Fin k,
      syncPi hn f (.run false ⟨hm1 n hn, w⟩ (predQueue a c)))]
  have hinner : ∀ u : Fin n → Bool,
      (∑ c : Bool × Fin k,
        syncPi hn f (.run false ⟨hm1 n hn, fun i : Fin (n - 1) => u ⟨i.val, by omega⟩⟩
          (predQueue a c)))
      = ((2 : ℚ) ^ n)⁻¹ / Davg n *
          ∏ i : Fin (K - 1), pairW f (a ⟨i.val + 1, by have := i.isLt; omega⟩) := by
    intro u
    have hterm : ∀ c : Bool × Fin k,
        syncPi hn f (.run false ⟨hm1 n hn, fun i : Fin (n - 1) => u ⟨i.val, by omega⟩⟩
          (predQueue a c))
        = ((2 : ℚ) ^ n)⁻¹ / Davg n * qWeight f (predQueue a c) := by
      intro c
      simp only [syncPi]
      rw [hm1_add n hn]
    simp_rw [hterm, qWeight]
    rw [← Finset.mul_sum, sum_predQueue_prod_pairW f hK a]
  simp_rw [hinner]
  rw [sum_fiber_const f (a ⟨0, by omega⟩).2
    (((2 : ℚ) ^ n)⁻¹ / Davg n *
      ∏ i : Fin (K - 1), pairW f (a ⟨i.val + 1, by have := i.isLt; omega⟩))]
  set p0 : ℚ := pOf f (a ⟨0, by omega⟩).2 with hp0
  set T : ℚ := ∏ i : Fin (K - 1), pairW f (a ⟨i.val + 1, by have := i.isLt; omega⟩) with hT
  have hfc : (fiberCard f (a ⟨0, by omega⟩).2 : ℚ) = (2 : ℚ) ^ n * p0 := fiberCard_eq f _
  have hpi : syncPi hn f (waitOf (n := n) a hK hflag) = (1 / Davg n) * (p0 / 2 * T) := by
    simp only [syncPi, waitOf_wait]
    rw [qWeight_split f hK a, hT]
    simp only [pairW]
    rw [← hp0]
  rw [hfc, hpi]
  have hpow : (2 : ℚ) ^ n * ((2 : ℚ) ^ n)⁻¹ = 1 := by
    have h2 : ((2 : ℚ) ^ n) ≠ 0 := by positivity
    field_simp
  calc (2 : ℚ) ^ n * p0 * (((2 : ℚ) ^ n)⁻¹ / Davg n * T)
      = (p0 * T) * ((2 : ℚ) ^ n * ((2 : ℚ) ^ n)⁻¹ / Davg n) := by ring
    _ = (p0 * T) * (1 / Davg n) := by rw [hpow]
    _ = 2 * ((1 / Davg n) * (p0 / 2 * T)) := by ring

theorem sum_step_mass_fresh_false (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k)
    (hK : 1 ≤ K) (a : Queue k K) (hflag : (a ⟨0, by omega⟩).1 = false) :
    (∑ p : SyncQ n k K,
        if step0 hn f p = .fresh a then syncPi hn f p else 0) +
    (∑ p : SyncQ n k K,
        if step1 hn f p = .fresh a then syncPi hn f p else 0)
      = 2 * syncPi hn f (.fresh a) := by
  unfold step0 step1
  rw [sum_pre_fresh_false_b hn f hK a false hflag, sum_pre_fresh_false_b hn f hK a true hflag]
  have hpeq : syncPi hn f (waitOf (n := n) a hK hflag) = syncPi hn f (.fresh a) := by
    simp only [syncPi, waitOf_wait]
  rw [hpeq]
  ring

theorem sum_step_mass_run_empty (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k)
    {φ : Bool} {a : Queue k K} :
    (∑ p : SyncQ n k K,
        if step0 hn f p = .run φ (emptyP hn) a then syncPi hn f p else 0) +
    (∑ p : SyncQ n k K,
        if step1 hn f p = .run φ (emptyP hn) a then syncPi hn f p else 0)
      = 2 * syncPi hn f (.run φ (emptyP hn) a) := by
  have hmain : 2 * syncPi hn f (.run φ (emptyP hn) a) = syncPi hn f (.fresh a) := by
    simp only [syncPi]
    have hw : (emptyP hn : Prefix n).1.val = 0 := rfl
    rw [hw]
    norm_num
    ring
  unfold step0 step1
  rw [sum_pre_run_empty_b hn f false, sum_pre_run_empty_b hn f true]
  cases φ <;> simp [hmain]

theorem sum_step_mass_run_pos (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k)
    {φ : Bool} {a : Queue k K} {j : Fin n} {w : Fin j.val → Bool} (hj : 0 < j.val) :
    (∑ p : SyncQ n k K,
        if step0 hn f p = .run φ ⟨j, w⟩ a then syncPi hn f p else 0) +
    (∑ p : SyncQ n k K,
        if step1 hn f p = .run φ ⟨j, w⟩ a then syncPi hn f p else 0)
      = 2 * syncPi hn f (.run φ ⟨j, w⟩ a) := by
  have hp : syncPi hn f (.run φ ⟨predJ j, initW w⟩ a) =
      2 * syncPi hn f (.run φ ⟨j, w⟩ a) := by
    simp only [syncPi]
    have hjeq : (predJ j).val + 1 = j.val := by
      show j.val - 1 + 1 = j.val; omega
    have h2 : ((2 : ℚ) ^ (j.val + 1))⁻¹ = (1 / 2) * ((2 : ℚ) ^ j.val)⁻¹ := by
      rw [pow_succ, mul_inv]; ring
    rw [hjeq, h2]
    ring
  unfold step0 step1
  rw [sum_pre_run_pos_b hn f hj false, sum_pre_run_pos_b hn f hj true]
  cases hlast : lastW w hj <;> simp [hlast, hp]

/-- **平稳律**：`QIsStationary (step0 hn f) (step1 hn f) (syncPi hn f)`。 -/
theorem sync_stationary (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (hK : 1 ≤ K) :
    QIsStationary (Q := SyncQ n k K) (step0 hn f) (step1 hn f) (syncPi hn f) := by
  have hK0 : 0 < K := by omega
  intro q
  have h0 : (∑ p : SyncQ n k K,
      syncPi hn f p * (if step0 hn f p = q then (1 : ℚ) else 0))
      = ∑ p : SyncQ n k K, if step0 hn f p = q then syncPi hn f p else 0 := by
    refine Finset.sum_congr rfl (fun p _ => ?_)
    by_cases h : step0 hn f p = q
    · rw [if_pos h, if_pos h]; ring
    · rw [if_neg h, if_neg h]; ring
  have h1 : (∑ p : SyncQ n k K,
      syncPi hn f p * (if step1 hn f p = q then (1 : ℚ) else 0))
      = ∑ p : SyncQ n k K, if step1 hn f p = q then syncPi hn f p else 0 := by
    refine Finset.sum_congr rfl (fun p _ => ?_)
    by_cases h : step1 hn f p = q
    · rw [if_pos h, if_pos h]; ring
    · rw [if_neg h, if_neg h]; ring
  rw [h0, h1]
  cases q with
  | fresh a =>
      by_cases hflag : (a ⟨0, hK0⟩).1 = true
      · rw [sum_step_mass_fresh_true hn f hK a hflag]; ring
      · have hff : (a ⟨0, hK0⟩).1 = false := by
          cases h : (a ⟨0, hK0⟩).1 <;> simp_all
        rw [sum_step_mass_fresh_false hn f hK a hff]; ring
  | run φ w a =>
      obtain ⟨j, w⟩ := w
      by_cases hj : 0 < j.val
      · rw [sum_step_mass_run_pos hn f hj]; ring
      · have hj0 : j.val = 0 := by omega
        have hw : (⟨j, w⟩ : Prefix n) = emptyP hn := by
          refine prefix_ext ?_ ?_
          · show j.val = 0; exact hj0
          · intro i
            exact Fin.elim0 (Fin.cast (by omega : j.val = 0) i)
        rw [hw, sum_step_mass_run_empty hn f]; ring
  | wait a =>
      obtain ⟨a', hlegit⟩ := a
      have hflag : (a' ⟨0, hK0⟩).1 = false := hlegit ⟨0, hK0⟩ rfl
      have hwEq : waitOf (n := n) a' hK hflag = .wait ⟨a', hlegit⟩ := by
        unfold waitOf
        rfl
      rw [← hwEq, sum_step_mass_wait hn f hK a' hflag]; ring

end SyncBlock
end MathlibEnv.V6R23
