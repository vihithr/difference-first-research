/-
# MathlibEnv.V6R22.TierSC

R22 `tier` 组：**126 位机（甲）的强连通性**。

本文件证明 `TierSC.tier_sc : QStronglyConnected Tier.stepT0 Tier.stepT1`，即从任意状态
`q = ⟨j, qs, r, w⟩` 到任意目标状态 `q* = ⟨j*, qs*, r*, w*⟩` 存在输入词：

1. 清前缀：若 `j > 0`，喂 `15 - j` 个 `false` 补满当前块并封块，回到相位 `0`；
2. 写 20 个完整块（每块 15 位，标签 `a_1..a_20`）：
   `a_1..a_9 = 0`，`a_10 = dataBits r*`，`a_11..a_20 = qs* 9, qs* 8, …, qs* 0`；
   20 次封块后队列为 `qs*`、残片为 `dataBits (dataBits r*) = r*`、相位为 `0`；
3. 喂 `w*` 的 `j*` 位前缀（先高位后低位），到达目标状态。

全部证明在子命名空间 `MathlibEnv.V6R22.TierSC`；不修改 `Tier.lean`，不含占位证明或非安全特性。
-/
import Mathlib
import MathlibEnv.V6R22.LagBridge
import MathlibEnv.V6R22.Code15
import MathlibEnv.V6R22.Tier

set_option linter.unusedSectionVars false

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R22.TierSC

open MathlibEnv.V6R22
open MathlibEnv.V6R22.Tier

/-! ## 一、位与数值辅助 -/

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
    have h20 : (2 : ℕ) ^ prof 0 = 2 ^ 11 := by simp [prof]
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

end MathlibEnv.V6R22.TierSC
