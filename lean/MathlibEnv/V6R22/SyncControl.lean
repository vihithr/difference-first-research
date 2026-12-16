/-
# MathlibEnv.V6R22.SyncControl

R22 同步等待机的**控制投影**（不依赖 `Code15`）。

* `Control := Fin 32768`：`0` = 等待；正数 `c` 的二进制 `1w` 是未完成前缀（长度 `j = bit_length - 1`，值 `w`）。
* `clean j = 2^(j+1) - 1`（`j = 0` 即 `1` = 空前缀，前缀位全 1）。
* `ctrlStep`：`0 → 1`；否则 `v = 2c + b`；`v < 2^15` 时留在 `v`；否则把 `v - 2^15` 看作 15 位字，
  用纠正后首坐标决定 `1`（空前缀，不进等待）或 `0`（等待）。
* 词：`wordA = [true]`；`wordB = [false, false] ++ replicate 28 true`（长 30）；
  `routeMacro = "BBAABBAABBAABBAABBAABBAABBA"`（27 个宏：13 个 `A`、14 个 `B`）；
  `beforeFlush = replicate 16 true ++ expand routeMacro`（长 449）；
  `syncWord = beforeFlush ++ replicate 255 true`（长 704）。
* 定理：`warm_clean`、`macroA`、`macroB`、`route_clean`、`beforeFlush_clean`、`syncWord_length`。

本文件只用可计算定义与 `decide`（对 15 个相位的有限验证），不使用非安全特性。
-/
import Mathlib

namespace MathlibEnv.V6R22

open Finset
open scoped BigOperators

/-! ## 一、15 位字约定与纠正后首坐标（本地定义） -/

/-- 15 位字 `W` 的坐标 `c : Fin 15`（0-based，对应 1-based 坐标 `c.val + 1`；坐标 1 最老 = 位 14）。 -/
def ctlBitAt (W : ℕ) (c : Fin 15) : Bool :=
  (W / 2 ^ (14 - c.val)) % 2 = 1

/-- 列向量：1-based 坐标 `c.val + 1` 的 4 位二进制编号（与 `Code15.colVec` 逐字一致）。 -/
def ctlColVec (c : Fin 15) : Fin 4 → ZMod 2 :=
  fun i => (((c.val + 1) / 2 ^ i.val % 2 : ℕ) : ZMod 2)

/-- 综合征：所有为 1 的坐标的列编号异或。 -/
def ctlSyn (W : ℕ) : Fin 4 → ZMod 2 :=
  fun i => ∑ c : Fin 15, if ctlBitAt W c then ctlColVec c i else 0

/-- 纠正后首坐标：位 14（坐标 1）异或 `[ctlSyn = ctlColVec 0]`；syndrome 为 1 时翻坐标 1。 -/
def ctlFirstCoord (W : ℕ) : Bool :=
  ctlBitAt W 0 != decide (ctlSyn W = ctlColVec 0)

/-- 全 1 字的纠正后首坐标为 1（全 1 字 syndrome 为 0）。 -/
theorem ctlFirstCoord_allOnes : ctlFirstCoord (2 ^ 15 - 1) = true := by
  show ctlFirstCoord 32767 = true
  decide

/-! ## 二、控制状态与转移 -/

/-- 控制转移（未截断的 `ℕ` 版本）：`0` = 等待；正数 `c` 二进制 `1w` = 前缀 `w`。 -/
def ctrlStepNat (c : ℕ) (b : Bool) : ℕ :=
  if c = 0 then 1
  else if 2 * c + b.toNat < 32768 then 2 * c + b.toNat
  else if ctlFirstCoord (2 * c + b.toNat - 32768) then 1 else 0

/-- 控制状态：`0` = 等待，正数 `1w` = 未完成前缀。 -/
abbrev Control := Fin 32768

theorem ctrlStepNat_lt (c : ℕ) (b : Bool) : ctrlStepNat c b < 32768 := by
  unfold ctrlStepNat
  split_ifs <;> omega

/-- 控制转移（`Fin 32768` 版本）。 -/
def ctrlStep (c : Control) (b : Bool) : Control :=
  ⟨ctrlStepNat c.val b, ctrlStepNat_lt c.val b⟩

@[simp] theorem ctrlStep_val (c : Control) (b : Bool) :
    (ctrlStep c b).val = ctrlStepNat c.val b := rfl

/-- clean phase：`clean j = 2^(j+1) - 1`，即前缀长度 `j` 且前缀位全 1。 -/
def clean (j : Fin 15) : Control :=
  ⟨2 ^ (j.val + 1) - 1, by
    have hle : j.val + 1 ≤ 15 := by omega
    have h : 2 ^ (j.val + 1) ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) hle
    have h15 : (2 : ℕ) ^ 15 = 32768 := by norm_num
    omega⟩

@[simp] theorem clean_val (j : Fin 15) : (clean j).val = 2 ^ (j.val + 1) - 1 := rfl

theorem clean_zero : clean 0 = 1 := by decide

/-- `A` 对相位的映射：`j ↦ j + 1 mod 15`。 -/
def aPhase (j : Fin 15) : Fin 15 :=
  ⟨(j.val + 1) % 15, Nat.mod_lt _ (by norm_num)⟩

/-- 延迟集 `D = {0, 1, 3, 5, 7, 9, 11, 13}`：`B` 把这些相位减一。 -/
def D : Finset (Fin 15) := {0, 1, 3, 5, 7, 9, 11, 13}

/-- `B` 对相位的映射：`j ∈ D` 时 `j - 1 mod 15`，否则 `j`。 -/
def bPhase (j : Fin 15) : Fin 15 :=
  if j ∈ D then ⟨(j.val + 14) % 15, Nat.mod_lt _ (by norm_num)⟩ else j

/-- 从 clean phase 喂一个 `1` 得到下一个 clean phase。 -/
theorem cleanStep_true (j : Fin 15) :
    ctrlStep (clean j) true = clean (aPhase j) := by
  fin_cases j <;> decide

/-! ## 三、喂词与 `ℕ` 层递推 -/

/-- `ℕ` 层的喂词（折叠 `ctrlStepNat`）。 -/
def ctlFeedN (c : ℕ) (w : List Bool) : ℕ := w.foldl ctrlStepNat c

/-- 控制层喂词。 -/
def ctlFeed (c : Control) (w : List Bool) : Control := w.foldl ctrlStep c

@[simp] theorem ctlFeed_nil (c : Control) : ctlFeed c [] = c := rfl

@[simp] theorem ctlFeed_cons (c : Control) (b : Bool) (w : List Bool) :
    ctlFeed c (b :: w) = ctlFeed (ctrlStep c b) w := rfl

@[simp] theorem ctlFeedN_nil (c : ℕ) : ctlFeedN c [] = c := rfl

@[simp] theorem ctlFeedN_cons (c : ℕ) (b : Bool) (w : List Bool) :
    ctlFeedN c (b :: w) = ctlFeedN (ctrlStepNat c b) w := rfl

theorem ctlFeedN_single (x : ℕ) (b : Bool) : ctlFeedN x [b] = ctrlStepNat x b := rfl

theorem ctlFeedN_append (c : ℕ) (l₁ l₂ : List Bool) :
    ctlFeedN c (l₁ ++ l₂) = ctlFeedN (ctlFeedN c l₁) l₂ := by
  simp [ctlFeedN, List.foldl_append]

theorem ctlFeed_append (c : Control) (l₁ l₂ : List Bool) :
    ctlFeed c (l₁ ++ l₂) = ctlFeed (ctlFeed c l₁) l₂ := by
  simp [ctlFeed, List.foldl_append]

theorem ctlFeed_val (c : Control) (w : List Bool) :
    (ctlFeed c w).val = ctlFeedN c.val w := by
  induction w generalizing c with
  | nil => rfl
  | cons b rest ih =>
    simp only [ctlFeed, List.foldl_cons, ctlFeedN]
    exact ih (ctrlStep c b)

theorem ctlFeedN_lt {c : ℕ} (hc : c < 32768) (w : List Bool) : ctlFeedN c w < 32768 := by
  induction w generalizing c with
  | nil => simpa using hc
  | cons b rest ih =>
    simp only [ctlFeedN_cons]
    exact ih (ctrlStepNat_lt c b)

/-- 一步 `1` 在小前缀（`< 2^14`）上就是普通追加。 -/
theorem ctrlStepNat_true_of_lt (x : ℕ) (hx : x < 16384) :
    ctrlStepNat x true = 2 * x + 1 := by
  unfold ctrlStepNat
  simp only [Bool.toNat_true]
  by_cases h0 : x = 0
  · subst h0; simp
  · have hlt : 2 * x + 1 < 32768 := by omega
    simp [h0, hlt]

/-- 一步 `1` 在长度 14 的前缀上封块，落点只看纠正后首坐标。 -/
theorem ctrlStepNat_true_of_ge (x : ℕ) (hx : 16384 ≤ x) :
    ctrlStepNat x true =
      if ctlFirstCoord (2 * x + 1 - 32768) then 1 else 0 := by
  unfold ctrlStepNat
  simp only [Bool.toNat_true]
  have hx0 : x ≠ 0 := by omega
  have hlt : ¬ (2 * x + 1 < 32768) := by omega
  simp [hx0, hlt]

/-- 填前缀：从 `c` 喂 `k` 个 `1`（不封块）后 `+1 = 2^k (c+1)`。 -/
theorem ctlFeedN_trues_fill (c : ℕ) (k : ℕ)
    (hk : k ≤ 14 - Nat.log 2 c) :
    ctlFeedN c (List.replicate k true) + 1 = 2 ^ k * (c + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ 14 - Nat.log 2 c := by omega
    have hik := ih hk'
    rw [List.replicate_succ', ctlFeedN_append, ctlFeedN_single]
    -- 当前值 `x` 仍小于 `2^14`，故下一步还是普通追加
    have hxlt : ctlFeedN c (List.replicate k true) < 16384 := by
      have hc1 : c + 1 ≤ 2 ^ (Nat.log 2 c + 1) := by
        rcases Nat.eq_zero_or_pos c with hc0 | hcpos
        · subst hc0; norm_num
        · have hcne : c ≠ 0 := by omega
          have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) c
          omega
      have hbound : 2 ^ k * (c + 1) ≤ 2 ^ 14 := by
        calc 2 ^ k * (c + 1) ≤ 2 ^ k * 2 ^ (Nat.log 2 c + 1) :=
              Nat.mul_le_mul_left _ hc1
          _ = 2 ^ (k + (Nat.log 2 c + 1)) := by rw [← pow_add]
          _ ≤ 2 ^ 14 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [ctrlStepNat_true_of_lt _ hxlt]
    have h2 : 2 * ctlFeedN c (List.replicate k true) + 1 + 1 =
        2 * (ctlFeedN c (List.replicate k true) + 1) := by ring
    rw [h2, hik, pow_succ]
    ring

/-- 从 `1` 喂 `m` 个 `1`（`m ≤ 14`）依次到达 clean phase。 -/
theorem ctlFeedN_one_trues (m : ℕ) (hm : m ≤ 14) :
    ctlFeedN 1 (List.replicate m true) = (clean ⟨m, by omega⟩).val := by
  induction m with
  | zero =>
    have h : (⟨0, by omega⟩ : Fin 15) = 0 := rfl
    rw [h, clean_zero]
    rfl
  | succ m ih =>
    rw [List.replicate_succ', ctlFeedN_append, ih (by omega)]
    have ha : aPhase ⟨m, by omega⟩ = ⟨m + 1, by omega⟩ := by
      apply Fin.ext
      simp only [aPhase]
      exact Nat.mod_eq_of_lt (by omega)
    rw [ctlFeedN_single, ← ctrlStep_val, cleanStep_true, ha]

/-- 从 `1` 喂 15 个 `1`：封出全 1 字，回到 `1`（clean 0）。 -/
theorem ctlFeedN_one_15 : ctlFeedN 1 (List.replicate 15 true) = 1 := by
  rw [show (15 : ℕ) = 14 + 1 from rfl, List.replicate_succ', ctlFeedN_append,
    ctlFeedN_one_trues 14 (by omega)]
  have ha : aPhase ⟨14, by omega⟩ = 0 := by
    apply Fin.ext
    decide
  rw [ctlFeedN_single, ← ctrlStep_val, cleanStep_true, ha, clean_zero]
  rfl

/-- 从等待 (`0`) 喂 `m+1` 个 `1`（`m ≤ 14`）到达 clean phase `m`。 -/
theorem ctlFeedN_zero_trues (m : ℕ) (hm : m ≤ 14) :
    ctlFeedN 0 (List.replicate (m + 1) true) = (clean ⟨m, by omega⟩).val := by
  rw [List.replicate_succ]
  have h0 : ctrlStepNat 0 true = 1 := rfl
  rw [ctlFeedN_cons, h0]
  exact ctlFeedN_one_trues m hm

/-- `ℕ` 层的热身后 clean 性质。 -/
theorem warmN (c : ℕ) (hc : c < 32768) :
    ∃ j : Fin 15, ctlFeedN c (List.replicate 16 true) = (clean j).val := by
  rcases Nat.eq_zero_or_pos c with h0 | hpos
  · -- `c = 0`：第一位把等待变成空前缀
    subst h0
    refine ⟨0, ?_⟩
    have h16 : List.replicate 16 true = true :: List.replicate 15 true := by
      rw [show (16 : ℕ) = 15 + 1 from rfl, List.replicate_succ]
    rw [h16, ctlFeedN_cons]
    have hs : ctrlStepNat 0 true = 1 := rfl
    rw [hs, ctlFeedN_one_15, clean_zero]
    rfl
  · -- `c > 0`：`j = log2 c`，先填到长度 14，封一块，再喂 `j+1` 个 `1` 落回 clean
    have hc0 : c ≠ 0 := by omega
    have hj14 : Nat.log 2 c ≤ 14 := by
      have hc15 : c < 2 ^ 15 := by
        have h : (2 : ℕ) ^ 15 = 32768 := by norm_num
        omega
      have hlt15 : Nat.log 2 c < 15 :=
        Nat.log_lt_of_lt_pow (b := 2) (x := 15) (y := c) hc0 hc15
      omega
    set k : ℕ := 14 - Nat.log 2 c with hkdef
    set x : ℕ := ctlFeedN c (List.replicate k true) with hxdef
    have hfill : x + 1 = 2 ^ k * (c + 1) := by
      rw [hxdef]
      exact ctlFeedN_trues_fill c k (by omega)
    -- `x ≥ 2^14`：因为 `c ≥ 2^j`
    have hxge : 16384 ≤ x := by
      have hpow : 2 ^ Nat.log 2 c ≤ c := Nat.pow_log_le_self 2 hc0
      have hkadd : k + Nat.log 2 c = 14 := by omega
      have h2 : 2 ^ k * 2 ^ Nat.log 2 c = 2 ^ 14 := by
        rw [← pow_add, hkadd]
      have hc1 : 2 ^ Nat.log 2 c + 1 ≤ c + 1 := by omega
      have hmul : 2 ^ k * (2 ^ Nat.log 2 c + 1) ≤ 2 ^ k * (c + 1) :=
        Nat.mul_le_mul_left _ hc1
      rw [Nat.mul_add, Nat.mul_one, h2] at hmul
      have hposk : 0 < 2 ^ k := Nat.pow_pos (by norm_num)
      have h16384 : (2 : ℕ) ^ 14 = 16384 := by norm_num
      omega
    -- 封块一步
    have hstepx : ctrlStepNat x true = if ctlFirstCoord (2 * x + 1 - 32768) then 1 else 0 :=
      ctrlStepNat_true_of_ge x hxge
    have hd : ctrlStepNat x true = 0 ∨ ctrlStepNat x true = 1 := by
      rw [hstepx]
      by_cases hf : ctlFirstCoord (2 * x + 1 - 32768) = true <;> simp
    -- 拆分 16 个 `1`：填 `k` 个、封块 1 个、余 `j+1` 个
    have hsplit : List.replicate 16 true =
        List.replicate k true ++
          (true :: List.replicate (Nat.log 2 c + 1) true) := by
      have hlen : (16 : ℕ) = k + (1 + (Nat.log 2 c + 1)) := by omega
      rw [hlen, List.replicate_add]
      congr 1
      rw [show 1 + (Nat.log 2 c + 1) = (Nat.log 2 c + 1) + 1 from by omega,
        List.replicate_succ]
    have hxctlFeed : ctlFeedN c (List.replicate k true) = x := hxdef.symm
    rw [hsplit, ctlFeedN_append, hxctlFeed, ctlFeedN_cons]
    rcases hd with hd0 | hd1
    · -- 封块后等待：再喂 `j+1` 个 `1` 到 clean `j`
      rw [hd0]
      exact ⟨⟨Nat.log 2 c, by omega⟩, ctlFeedN_zero_trues (Nat.log 2 c) hj14⟩
    · -- 封块后空前缀：再喂 `j+1` 个 `1` 到 clean `(j+1) mod 15`
      rw [hd1]
      by_cases hj : Nat.log 2 c = 14
      · -- `j = 14`：15 个 `1` 封全 1 字回到 clean 0
        refine ⟨0, ?_⟩
        rw [hj, ctlFeedN_one_15, clean_zero]
        rfl
      · -- `j < 14`：`j+1 ≤ 14`，用 `ctlFeedN_one_trues`
        have hle : Nat.log 2 c + 1 ≤ 14 := by omega
        exact ⟨⟨Nat.log 2 c + 1, by omega⟩, ctlFeedN_one_trues _ hle⟩

/-- **热身后必在 clean phase**：任意初值喂 16 个 `1` 都落在某个 clean phase。 -/
theorem warm_clean (c : Control) :
    ∃ j : Fin 15, ctlFeed c (List.replicate 16 true) = clean j := by
  obtain ⟨j, hj⟩ := warmN c.val c.isLt
  exact ⟨j, Fin.ext (by rw [ctlFeed_val, hj])⟩

/-! ## 四、宏词、路线与同步词 -/

/-- 宏 `A = [true]`。 -/
def wordA : List Bool := [true]

/-- 宏 `B = [false, false] ++ replicate 28 true`（长 30）。 -/
def wordB : List Bool := [false, false] ++ List.replicate 28 true

/-- 宏类型。 -/
inductive Macro : Type
  | A : Macro
  | B : Macro
  deriving DecidableEq, Repr

/-- 宏展开为位词。 -/
def Macro.expand : Macro → List Bool
  | .A => wordA
  | .B => wordB

/-- 路线 `BBAABBAABBAABBAABBAABBAABBA`（27 个宏：13 个 `A`、14 个 `B`）。 -/
def routeMacro : List Macro :=
  [.B, .B, .A, .A, .B, .B, .A, .A, .B, .B, .A, .A,
   .B, .B, .A, .A, .B, .B, .A, .A, .B, .B, .A, .A,
   .B, .B, .A]

/-- 把宏列表展开成位词。 -/
def expand (ms : List Macro) : List Bool := ms.flatMap Macro.expand

/-- 路线前同步前缀：`16` 个 `1` 接 `expand routeMacro`（长 449）。 -/
def beforeFlush : List Bool := List.replicate 16 true ++ expand routeMacro

/-- 同步词：`beforeFlush` 接 255 个 `1`（长 704）。 -/
def syncWord : List Bool := beforeFlush ++ List.replicate 255 true

/-- 单宏对 clean phase 的作用：`A` 加一，`B` 按延迟集 `D` 减一。 -/
def macroPhase : Macro → Fin 15 → Fin 15
  | .A => aPhase
  | .B => bPhase

/-- 路线对 clean phase 的合成作用。 -/
def routePhase (j : Fin 15) : Fin 15 :=
  routeMacro.foldl (fun j m => macroPhase m j) j

/-- **宏 `A`**：`ctlFeed (clean j) A = clean (j + 1 mod 15)`。 -/
theorem macroA (j : Fin 15) : ctlFeed (clean j) wordA = clean (aPhase j) := by
  fin_cases j <;> decide

/-- **宏 `B`**：`ctlFeed (clean j) B = clean (j - [j ∈ D])`。 -/
theorem macroB (j : Fin 15) : ctlFeed (clean j) wordB = clean (bPhase j) := by
  fin_cases j <;> decide

/-- 逐宏复合：`ctlFeed (clean j) (expand ms) = clean (ms 的相位复合)`. -/
theorem ctlFeed_clean_expand (ms : List Macro) (j : Fin 15) :
    ctlFeed (clean j) (expand ms) =
      clean (ms.foldl (fun j m => macroPhase m j) j) := by
  induction ms generalizing j with
  | nil => rfl
  | cons m rest ih =>
    have hcons : expand (m :: rest) = Macro.expand m ++ expand rest := rfl
    rw [hcons]
    cases m with
    | A =>
      change ctlFeed (clean j) (wordA ++ expand rest) = _
      rw [ctlFeed_append, macroA, ih]
      rfl
    | B =>
      change ctlFeed (clean j) (wordB ++ expand rest) = _
      rw [ctlFeed_append, macroB, ih]
      rfl

/-- 路线把 15 个 clean phase 全部送到 clean 0（有限验证，15 个初相位）。 -/
theorem routePhase_all (j : Fin 15) : routePhase j = 0 := by
  fin_cases j <;> decide

/-- **路线归零**：从任意 clean phase 喂 `expand routeMacro` 到 clean 0 = 1。 -/
theorem route_clean (j : Fin 15) : ctlFeed (clean j) (expand routeMacro) = 1 := by
  rw [ctlFeed_clean_expand]
  have h : routeMacro.foldl (fun j m => macroPhase m j) j = routePhase j := rfl
  rw [h, routePhase_all j, clean_zero]

/-- **`beforeFlush` 归零**：任意控制值经 `beforeFlush` 到 `1`（空前缀、非等待）。 -/
theorem beforeFlush_clean (c : Control) : ctlFeed c beforeFlush = 1 := by
  obtain ⟨j, hj⟩ := warm_clean c
  unfold beforeFlush
  rw [ctlFeed_append, hj, route_clean]

/-- 宏的展开长度。 -/
def macroLen : Macro → ℕ
  | .A => 1
  | .B => 30

theorem expand_length (ms : List Macro) :
    (expand ms).length = (ms.map macroLen).sum := by
  induction ms with
  | nil => rfl
  | cons m rest ih =>
    have hcons : expand (m :: rest) = Macro.expand m ++ expand rest := rfl
    rw [hcons, List.length_append, ih]
    cases m <;> simp [Macro.expand, macroLen, wordA, wordB, List.sum_cons]

theorem route_expand_length : (expand routeMacro).length = 433 := by
  rw [expand_length]
  decide

/-- `beforeFlush` 长度 449。 -/
theorem beforeFlush_length : beforeFlush.length = 449 := by
  unfold beforeFlush
  rw [List.length_append, List.length_replicate, route_expand_length]

/-- `syncWord` 长度 704。 -/
theorem syncWord_length : syncWord.length = 704 := by
  unfold syncWord
  rw [List.length_append, List.length_replicate, beforeFlush_length]

/-- `syncWord_len` 别名（INTERFACES §4 用名）。 -/
theorem syncWord_len : syncWord.length = 704 := syncWord_length

/-- 宏 `B` 长 30。 -/
theorem wordB_length : wordB.length = 30 := by decide

/-- 宏 `A` 长 1。 -/
theorem wordA_length : wordA.length = 1 := by decide

/-- 路线恰有 27 个宏（13 个 `A`，14 个 `B`）。 -/
theorem routeMacro_length : routeMacro.length = 27 := by decide

theorem routeMacro_countA : routeMacro.count .A = 13 := by decide

theorem routeMacro_countB : routeMacro.count .B = 14 := by decide

end MathlibEnv.V6R22
