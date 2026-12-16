/-
# MathlibEnv.V6R23.Window

P0-B 阶段一：**真实历史窗口、窗口外老位翻转、空集约定、七位单纤维**。

本文件把 R22 的 `zVal`（闭式后验均值）升格为「对任意长度 `L ≥ 7` 的均匀历史窗口、
给定末态 `q` 时的真实条件平均」：

* `runWord m L q x`：从任意初态 `q` 按时间正序（旧位先读）运行 `L` 位词 `x`；
  `runWord_eq_obs_A/B` 证明 `L ≥ 7` 时末态就是末七位的 `obs`（经 `run7_eq_obs` /
  `spec40_sync_A/B`），因此均匀输入下给定状态的条件历史恰是 `windowFiber`。
* `windowMean_eq_zVal`：对任意 `L ≥ 7`、任意 `A ⊆ {1..L}` 与任意状态 `q`，
  `∏_{a∈A} S_a` 在窗口纤维上的平均等于 `zVal m A q`。
  - 空集：全部因子为 `+1`，故为常数 `+1`（`zVal_empty`）。
  - 老位（`A` 含 `a > 7`）：翻转那一位是对合、保持末七位（故保持状态）、翻转符号积；
    在窗口纤维上用 `Finset.sum_involution` 配对求和得 `0`；同时 `zVal = 0`（`isHigh`）。
  - `A ⊆ {1..7}`：去掉高 `L-7` 个自由位后化为 7 位纤维上的平均，接
    `spec40_zVal_eq_condMean` / `spec40_chiA_eq`。
* 窗口纤维基数（`windowFiber_card`）与单纤维非空（`windowFiber_nonempty`）。

依赖：`MathlibEnv.V6R22.SpecBridge`（`zVal` 的纤维平均桥）、`MathlibEnv.V6R22.SpecCopies`
（`run7`/`spec40_sync_A/B` 等；只为取 `bitAt` 风格与纤维事实，不复制大字库）。
所有量为 `ℚ`，无占位证明。
-/
import MathlibEnv.V6R22.SpecBridge
import MathlibEnv.V6R22.SpecCopies

set_option linter.unusedSectionVars false

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R23

open MathlibEnv.V6R22

/-! ## 一、低七位、位提取与拆分双射 -/

/-- 自然数 `n` 的低七位（看作 `Fin 128`）。 -/
def low7 (n : ℕ) : Fin 128 := ⟨n % 128, Nat.mod_lt _ (by norm_num)⟩

/-- 低 `L` 位截断。 -/
def lowBits (L : ℕ) (x : Fin (2 ^ (L + 1))) : Fin (2 ^ L) :=
  ⟨x.val % 2 ^ L, Nat.mod_lt _ (by positivity)⟩

/-- `L` 位词 `x` 的第 `i` 位（0 为最新位）。 -/
def bitOfWord (L : ℕ) (x : Fin (2 ^ L)) (i : ℕ) : Fin 2 :=
  ⟨(x.val / 2 ^ i) % 2, Nat.mod_lt _ (by norm_num)⟩

lemma two_pow_seven : (2 : ℕ) ^ 7 = 128 := by norm_num

lemma eq_mul {L : ℕ} (hL : 7 ≤ L) : 128 * 2 ^ (L - 7) = 2 ^ L := by
  calc 128 * 2 ^ (L - 7) = 2 ^ 7 * 2 ^ (L - 7) := by rw [two_pow_seven]
    _ = 2 ^ (7 + (L - 7)) := by rw [pow_add]
    _ = 2 ^ L := by rw [show 7 + (L - 7) = L by omega]

/-- `L` 位词拆成（低七位，高 `L-7` 位）。 -/
def splitF (L : ℕ) (hL : 7 ≤ L) (p : Fin 128 × Fin (2 ^ (L - 7))) : Fin (2 ^ L) :=
  ⟨p.1.val + 128 * p.2.val, by
    have h1 : p.1.val < 128 := p.1.isLt
    have h2 : p.2.val < 2 ^ (L - 7) := p.2.isLt
    have he := eq_mul hL
    have : 128 * p.2.val < 128 * 2 ^ (L - 7) :=
      Nat.mul_lt_mul_of_pos_left h2 (by norm_num)
    omega⟩

def splitG (L : ℕ) (hL : 7 ≤ L) (x : Fin (2 ^ L)) : Fin 128 × Fin (2 ^ (L - 7)) :=
  (low7 x.val, ⟨x.val / 128, by
    have hx' : x.val < 128 * 2 ^ (L - 7) := by
      rw [eq_mul hL]; exact x.isLt
    exact Nat.div_lt_of_lt_mul hx'⟩)

lemma splitG_splitF (L : ℕ) (hL : 7 ≤ L) (p : Fin 128 × Fin (2 ^ (L - 7))) :
    splitG L hL (splitF L hL p) = p := by
  apply Prod.ext
  · apply Fin.ext
    simp only [splitG, splitF, low7, Fin.val_mk]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt]
  · apply Fin.ext
    simp only [splitG, splitF, Fin.val_mk]
    rw [Nat.add_mul_div_left _ _ (by norm_num : 0 < 128), Nat.div_eq_of_lt p.1.isLt,
      Nat.zero_add]

lemma splitF_splitG (L : ℕ) (hL : 7 ≤ L) (x : Fin (2 ^ L)) :
    splitF L hL (splitG L hL x) = x := by
  apply Fin.ext
  simp only [splitF, splitG, low7, Fin.val_mk]
  have h := Nat.div_add_mod x.val 128
  omega

/-- 拆分双射 `Fin 128 × Fin (2^(L-7)) ≃ Fin (2^L)`（`L ≥ 7`）。 -/
def splitEquiv (L : ℕ) (hL : 7 ≤ L) : Fin 128 × Fin (2 ^ (L - 7)) ≃ Fin (2 ^ L) where
  toFun := splitF L hL
  invFun := splitG L hL
  left_inv := splitG_splitF L hL
  right_inv := splitF_splitG L hL

lemma low7_splitF (L : ℕ) (hL : 7 ≤ L) (y : Fin 128) (t : Fin (2 ^ (L - 7))) :
    low7 (splitF L hL (y, t)).val = y := by
  apply Fin.ext
  simp only [splitF, low7, Fin.val_mk]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.isLt]

lemma low7_lowBits {L : ℕ} (hL : 7 ≤ L) (x : Fin (2 ^ (L + 1))) :
    low7 (lowBits L x).val = low7 x.val := by
  apply Fin.ext
  simp only [low7, lowBits, Fin.val_mk]
  rw [show (128 : ℕ) = 2 ^ 7 by norm_num]
  exact Nat.mod_mod_of_dvd x.val (Nat.pow_dvd_pow 2 hL)

/-! ## 二、位翻转及其对符号的影响 -/

/-- 自然数 `a` 与 `1` 异或后的最低位：`(a xor 1) % 2 = 1 - a % 2`。 -/
lemma xor_one_mod_two (a : ℕ) : (a ^^^ 1) % 2 = 1 - a % 2 := by
  have h := Nat.xor_mod_two_pow (a := a) (b := 1) (n := 1)
  rw [show (2 : ℕ) ^ 1 = 2 by norm_num] at h
  rw [Nat.mod_eq_of_lt (by norm_num : 1 < 2)] at h
  rw [h]
  have ha : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
  rcases ha with h0 | h1
  · rw [h0]; norm_num
  · rw [h1]; norm_num

lemma xor_two_pow_div (x i : ℕ) : (x ^^^ 2 ^ i) / 2 ^ i = (x / 2 ^ i) ^^^ 1 := by
  rw [Nat.xor_div_two_pow]
  rw [Nat.div_self (by positivity : 0 < 2 ^ i)]

lemma xor_two_pow_mod_two (x i : ℕ) :
    ((x ^^^ 2 ^ i) / 2 ^ i) % 2 = 1 - (x / 2 ^ i) % 2 := by
  rw [xor_two_pow_div, xor_one_mod_two]

/-- 翻转 `L` 位词的第 `i` 位（`i < L`）。 -/
def flipBit (L i : ℕ) (hi : i < L) (x : Fin (2 ^ L)) : Fin (2 ^ L) :=
  ⟨x.val ^^^ 2 ^ i, Nat.xor_lt_two_pow x.isLt (Nat.pow_lt_pow_right (by norm_num) hi)⟩

lemma flipBit_invol (L i : ℕ) (hi : i < L) (x : Fin (2 ^ L)) :
    flipBit L i hi (flipBit L i hi x) = x := by
  apply Fin.ext
  simp only [flipBit, Fin.val_mk]
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

lemma low7_flipBit (L i : ℕ) (hi : i < L) (hi7 : 7 ≤ i) (x : Fin (2 ^ L)) :
    low7 ((flipBit L i hi x).val) = low7 x.val := by
  apply Fin.ext
  simp only [low7, flipBit, Fin.val_mk]
  rw [show (128 : ℕ) = 2 ^ 7 by norm_num, Nat.xor_mod_two_pow]
  have hdvd : 2 ^ 7 ∣ 2 ^ i := Nat.pow_dvd_pow 2 hi7
  have hmod : 2 ^ i % 2 ^ 7 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rw [hmod, Nat.xor_zero]

lemma bitSign_flipBit (L i : ℕ) (hi : i < L) (x : Fin (2 ^ L)) :
    bitSign ((flipBit L i hi x).val) i = - bitSign x.val i := by
  unfold bitSign
  show (if ((x.val ^^^ 2 ^ i) / 2 ^ i) % 2 = 1 then (1 : ℚ) else -1)
      = -(if (x.val / 2 ^ i) % 2 = 1 then (1 : ℚ) else -1)
  rw [xor_two_pow_mod_two]
  have hx : (x.val / 2 ^ i) % 2 = 0 ∨ (x.val / 2 ^ i) % 2 = 1 :=
    Nat.mod_two_eq_zero_or_one _
  rcases hx with h | h <;> rw [h] <;> norm_num

lemma bitSign_flipBit_ne (L i : ℕ) (hi : i < L) (x : Fin (2 ^ L)) {j : ℕ} (hj : j ≠ i) :
    bitSign ((flipBit L i hi x).val) j = bitSign x.val j := by
  unfold bitSign
  show (if ((x.val ^^^ 2 ^ i) / 2 ^ j) % 2 = 1 then (1 : ℚ) else -1)
      = (if (x.val / 2 ^ j) % 2 = 1 then (1 : ℚ) else -1)
  rw [Nat.xor_div_two_pow]
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · have hsub : 2 ^ i / 2 ^ j = 2 ^ (i - j) := by
      rw [Nat.pow_div (le_of_lt hlt) (by norm_num : 0 < 2)]
    rw [hsub]
    have h2 : 2 ^ (i - j) % 2 = 0 := by
      have hd : (2 : ℕ) ^ 1 ∣ 2 ^ (i - j) := Nat.pow_dvd_pow 2 (by omega)
      have hd' : (2 : ℕ) ∣ 2 ^ (i - j) := by simpa using hd
      exact Nat.mod_eq_zero_of_dvd hd'
    have hx' : ((x.val / 2 ^ j) ^^^ 2 ^ (i - j)) % 2 = (x.val / 2 ^ j) % 2 := by
      have hx := Nat.xor_mod_two_pow (a := x.val / 2 ^ j) (b := 2 ^ (i - j)) (n := 1)
      change ((x.val / 2 ^ j) ^^^ 2 ^ (i - j)) % 2
          = (x.val / 2 ^ j) % 2 ^^^ 2 ^ (i - j) % 2 at hx
      rw [h2] at hx
      simpa using hx
    rw [hx']
  · have h0 : 2 ^ i / 2 ^ j = 0 :=
      Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hgt)
    rw [h0, Nat.xor_zero]

lemma bit_low7 (x i : ℕ) (hi : i < 7) : ((x % 128) / 2 ^ i) % 2 = (x / 2 ^ i) % 2 := by
  have hpos : 0 < 2 ^ i := by positivity
  have hsum : i + (7 - i) = 7 := by omega
  have h128 : (128 : ℕ) = 2 ^ i * 2 ^ (7 - i) := by
    calc (128 : ℕ) = 2 ^ 7 := by norm_num
      _ = 2 ^ (i + (7 - i)) := by rw [hsum]
      _ = 2 ^ i * 2 ^ (7 - i) := by rw [pow_add]
  have hdiv : x / 2 ^ i = 2 ^ (7 - i) * (x / 128) + (x % 128) / 2 ^ i := by
    calc x / 2 ^ i = (128 * (x / 128) + x % 128) / 2 ^ i := by rw [Nat.div_add_mod x 128]
      _ = (2 ^ i * (2 ^ (7 - i) * (x / 128)) + x % 128) / 2 ^ i := by rw [h128]; ring_nf
      _ = 2 ^ (7 - i) * (x / 128) + (x % 128) / 2 ^ i := by
            rw [Nat.add_comm, Nat.add_mul_div_left _ _ hpos, Nat.add_comm]
  have h2 : 2 ^ (7 - i) = 2 * 2 ^ (6 - i) := by
    rw [show 7 - i = (6 - i) + 1 by omega, pow_succ']
  have hmod : (2 ^ (7 - i) * (x / 128) + (x % 128) / 2 ^ i) % 2
      = ((x % 128) / 2 ^ i) % 2 := by
    rw [h2, show 2 * 2 ^ (6 - i) * (x / 128) = 2 * (2 ^ (6 - i) * (x / 128)) by ring]
    rw [Nat.add_comm, Nat.add_mul_mod_self_left]
  rw [hdiv, hmod]

lemma bitSign_low7 (x a : ℕ) (ha : a ≤ 7) :
    bitSign x (a - 1) = bitSign (x % 128) (a - 1) := by
  unfold bitSign
  rw [bit_low7 x (a - 1) (by omega)]

/-! ## 三、符号积与窗口纤维 -/

/-- 词 `x`（`L` 位，位 0 为最新位）上滞后集 `A` 的真实符号积。 -/
def signWord (L : ℕ) (A : Finset ℕ) (x : Fin (2 ^ L)) : ℚ :=
  ∏ a ∈ A, bitSign x.val (a - 1)

lemma signWord_empty (L : ℕ) (x : Fin (2 ^ L)) : signWord L ∅ x = 1 := by
  simp [signWord]

lemma signWord_low7 (L : ℕ) (A : Finset ℕ) (hA : ∀ a ∈ A, a ≤ 7) (x : Fin (2 ^ L)) :
    signWord L A x = signWord 7 A (low7 x.val) := by
  unfold signWord
  apply Finset.prod_congr rfl
  intro a ha
  exact bitSign_low7 x.val a (hA a ha)

/-- 七位纤维：`obs m y = q` 的七位词 `y`。 -/
def fiber7 (m : Fin 16 → Fin 8) (q : SpecSt m) : Finset (Fin 128) :=
  Finset.univ.filter (fun y : Fin 128 => obs m y = q)

/-- 七位纤维非空。 -/
lemma fiberCard_pos (m : Fin 16 → Fin 8) (q : SpecSt m) : 0 < fiberCard m q := by
  unfold fiberCard
  apply Finset.card_pos.mpr
  refine ⟨fetchHist m q, ?_⟩
  simp [obs_fetch]

/-- `L` 位窗口纤维：末态为 `q` 的 `L` 位词。 -/
def windowFiber (m : Fin 16 → Fin 8) (L : ℕ) (q : SpecSt m) : Finset (Fin (2 ^ L)) :=
  Finset.univ.filter (fun x : Fin (2 ^ L) => obs m (low7 x.val) = q)

/-- 窗口纤维上的条件平均。 -/
def windowMean (m : Fin 16 → Fin 8) (L : ℕ) (A : Finset ℕ) (q : SpecSt m) : ℚ :=
  (1 / (windowFiber m L q).card : ℚ) *
    ∑ x ∈ windowFiber m L q, signWord L A x

lemma sum_windowFiber_eq (m : Fin 16 → Fin 8) {L : ℕ} (hL : 7 ≤ L) (q : SpecSt m)
    (F : Fin 128 → ℚ) :
    (∑ x ∈ windowFiber m L q, F (low7 x.val))
      = (2 : ℚ) ^ (L - 7) * ∑ y ∈ fiber7 m q, F y := by
  unfold windowFiber fiber7
  rw [Finset.sum_filter]
  have he : ∀ p : Fin 128 × Fin (2 ^ (L - 7)),
      low7 ((splitEquiv L hL p).val) = p.1 := fun p => low7_splitF L hL p.1 p.2
  have h1 : (∑ x : Fin (2 ^ L), (if obs m (low7 x.val) = q then F (low7 x.val) else 0))
      = ∑ p : Fin 128 × Fin (2 ^ (L - 7)),
          (if obs m (low7 ((splitEquiv L hL p).val)) = q
            then F (low7 ((splitEquiv L hL p).val)) else 0) := by
    refine Fintype.sum_equiv (splitEquiv L hL).symm _ _ (fun x => ?_)
    simp
  rw [h1, Fintype.sum_prod_type]
  have h2 : ∀ y : Fin 128,
      (∑ t : Fin (2 ^ (L - 7)),
          (if obs m (low7 ((splitEquiv L hL (y, t)).val)) = q
            then F (low7 ((splitEquiv L hL (y, t)).val)) else 0))
        = (2 : ℚ) ^ (L - 7) * (if obs m y = q then F y else 0) := by
    intro y
    have hconst : ∀ t : Fin (2 ^ (L - 7)),
        (if obs m (low7 ((splitEquiv L hL (y, t)).val)) = q
          then F (low7 ((splitEquiv L hL (y, t)).val)) else 0)
          = (if obs m y = q then F y else 0) := by
      intro t; rw [he (y, t)]
    rw [Finset.sum_congr rfl (fun t _ => hconst t)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun y _ => h2 y)]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_filter]

lemma windowFiber_sum_low (m : Fin 16 → Fin 8) {L : ℕ} (hL : 7 ≤ L) (A : Finset ℕ)
    (hA : ∀ a ∈ A, a ≤ 7) (q : SpecSt m) :
    (∑ x ∈ windowFiber m L q, signWord L A x)
      = (2 : ℚ) ^ (L - 7) * ∑ y ∈ fiber7 m q, signWord 7 A y := by
  rw [← sum_windowFiber_eq m hL q (fun y : Fin 128 => signWord 7 A y)]
  apply Finset.sum_congr rfl
  intro x _
  exact signWord_low7 L A hA x

lemma windowFiber_card (m : Fin 16 → Fin 8) {L : ℕ} (hL : 7 ≤ L) (q : SpecSt m) :
    (windowFiber m L q).card = 2 ^ (L - 7) * fiberCard m q := by
  have h := sum_windowFiber_eq m hL q (fun _ : Fin 128 => (1 : ℚ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have h' : ((windowFiber m L q).card : ℚ)
      = ((2 ^ (L - 7) * fiberCard m q : ℕ) : ℚ) := by
    rw [show (fiber7 m q).card = fiberCard m q from rfl] at h
    rw [h]
    push_cast
    ring
  exact_mod_cast h'

lemma windowFiber_nonempty (m : Fin 16 → Fin 8) {L : ℕ} (hL : 7 ≤ L) (q : SpecSt m) :
    (windowFiber m L q).Nonempty := by
  rw [← Finset.card_pos, windowFiber_card m hL q]
  exact Nat.mul_pos (by positivity) (fiberCard_pos m q)

/-! ## 四、老位翻转：符号积在窗口纤维上和为零 -/

/-- 若 `A` 含老位 `a > 7`，翻转该位使符号积变号，其余因子不变。 -/
lemma signWord_flipBit (L i : ℕ) (hi : i < L) (x : Fin (2 ^ L)) (A : Finset ℕ)
    (hpos : ∀ b ∈ A, 1 ≤ b) (haA : i + 1 ∈ A) :
    signWord L A (flipBit L i hi x) = - signWord L A x := by
  have hmem : i + 1 ∈ A := haA
  have h1 : (∏ b ∈ A, bitSign (flipBit L i hi x).val (b - 1))
      = bitSign (flipBit L i hi x).val i
          * ∏ b ∈ A.erase (i + 1), bitSign (flipBit L i hi x).val (b - 1) := by
    rw [← Finset.mul_prod_erase A (fun b => bitSign (flipBit L i hi x).val (b - 1)) hmem]
    rw [show i + 1 - 1 = i by omega]
  have h2 : (∏ b ∈ A, bitSign x.val (b - 1))
      = bitSign x.val i * ∏ b ∈ A.erase (i + 1), bitSign x.val (b - 1) := by
    rw [← Finset.mul_prod_erase A (fun b => bitSign x.val (b - 1)) hmem]
    rw [show i + 1 - 1 = i by omega]
  show (∏ b ∈ A, bitSign (flipBit L i hi x).val (b - 1))
      = -(∏ b ∈ A, bitSign x.val (b - 1))
  rw [h1, h2]
  have hrest : (∏ b ∈ A.erase (i + 1), bitSign (flipBit L i hi x).val (b - 1))
      = ∏ b ∈ A.erase (i + 1), bitSign x.val (b - 1) := by
    apply Finset.prod_congr rfl
    intro b hb
    have hbne : b ≠ i + 1 := (Finset.mem_erase.mp hb).1
    have hbpos : 1 ≤ b := hpos b (Finset.mem_of_mem_erase hb)
    have hne : b - 1 ≠ i := by omega
    exact bitSign_flipBit_ne L i hi x hne
  rw [bitSign_flipBit, hrest]
  ring

/-- 老位配对求和：若 `A` 含滞后 `a > 7`（且 `a ≤ L`），窗口纤维上的符号和为零。 -/
lemma windowFiber_sum_eq_zero_of_old (m : Fin 16 → Fin 8) {L : ℕ} (hL : 7 ≤ L)
    (A : Finset ℕ) {a : ℕ} (haA : a ∈ A) (ha7 : 7 < a) (haL : a ≤ L)
    (hpos : ∀ b ∈ A, 1 ≤ b) (q : SpecSt m) :
    (∑ x ∈ windowFiber m L q, signWord L A x) = 0 := by
  set i : ℕ := a - 1 with hi_def
  have hi : i < L := by omega
  have hi7 : 7 ≤ i := by omega
  have haeq : i + 1 = a := by omega
  have hmem : i + 1 ∈ A := by rw [haeq]; exact haA
  have hmem_fiber : ∀ x ∈ windowFiber m L q, flipBit L i hi x ∈ windowFiber m L q := by
    intro x hx
    simp only [windowFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [low7_flipBit L i hi hi7 x]
    exact hx
  refine Finset.sum_involution (s := windowFiber m L q)
    (f := fun x => signWord L A x) (g := fun x _ => flipBit L i hi x) ?_ ?_ ?_ ?_
  · intro x _
    rw [signWord_flipBit L i hi x A hpos hmem]
    ring
  · intro x _ hf hfix
    apply hf
    have h := signWord_flipBit L i hi x A hpos hmem
    rw [hfix] at h
    linarith
  · intro x hx
    exact hmem_fiber x hx
  · intro x _
    exact flipBit_invol L i hi x

/-! ## 五、空集、七位桥与主窗口引理 -/

/-- 空集的闭式后验均值为常数 `+1`。 -/
lemma zVal_empty (m : Fin 16 → Fin 8) (q : SpecSt m) : zVal m ∅ q = 1 := by
  unfold zVal
  have hnot : ¬ isHigh (∅ : Finset ℕ) := by decide
  have hlag : lagMask (∅ : Finset ℕ) = 0 := by decide
  have hlow : lowMask (∅ : Finset ℕ) = 0 := by decide
  rw [if_neg hnot, if_pos (by rw [hlag]; norm_num), hlow, hlag]
  have hg4 : g4 0 q.1.1 = 1 := g4_zero q.1.1
  have hg8 : gMask 0 q.1.2 = 1 := by
    unfold gMask gMaskI
    norm_num
  rw [hg4, hg8, one_mul]

/-- 七位窗口平均等于 `zVal`（窗口内 `A ⊆ {1..7}`，含空集）。 -/
lemma windowMean7_eq_zVal (m : Fin 16 → Fin 8) (A : Finset ℕ)
    (hpos : ∀ a ∈ A, 1 ≤ a) (hA : ∀ a ∈ A, a ≤ 7) (q : SpecSt m) :
    (1 / (fiberCard m q : ℚ)) * (∑ y ∈ fiber7 m q, signWord 7 A y) = zVal m A q := by
  by_cases hAe : A = ∅
  · subst hAe
    rw [zVal_empty]
    have hsum : (∑ y ∈ fiber7 m q, signWord 7 ∅ y) = (fiberCard m q : ℚ) := by
      have : ∀ y ∈ fiber7 m q, signWord 7 ∅ y = (1 : ℚ) := by
        intro y _; exact signWord_empty 7 y
      rw [Finset.sum_congr rfl this]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      rfl
    rw [hsum]
    have hposc : (fiberCard m q : ℚ) ≠ 0 := by
      exact_mod_cast (fiberCard_pos m q).ne'
    field_simp
  · have hne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAe
    have h0 : 0 ∉ A := by
      intro h0
      have := hpos 0 h0
      omega
    have hchi : ∀ y : Fin 128, signWord 7 A y = chiA A y := by
      intro y
      rw [signWord, ← spec40_chiA_eq A h0 hA y]
    have hsum : (∑ y ∈ fiber7 m q, signWord 7 A y) = ∑ y ∈ fiber7 m q, chiA A y := by
      apply Finset.sum_congr rfl
      intro y _; exact hchi y
    rw [hsum]
    have hbridge := spec40_zVal_eq_condMean m A hne q
    have hf : fiber7 m q = Finset.univ.filter (fun x : Fin 128 => obs m x = q) := rfl
    rw [hf]
    rw [hbridge]

/-- **主窗口引理**：`L ≥ 7`、`A ⊆ {1..L}` 时，窗口纤维上的符号积平均等于 `zVal`。 -/
theorem windowMean_eq_zVal (m : Fin 16 → Fin 8) {L : ℕ} (hL : 7 ≤ L)
    (A : Finset ℕ) (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ L) (q : SpecSt m) :
    windowMean m L A q = zVal m A q := by
  by_cases hold : ∃ a ∈ A, 7 < a
  · obtain ⟨a, haA, ha7⟩ := hold
    have haL : a ≤ L := (hA a haA).2
    have hpos : ∀ b ∈ A, 1 ≤ b := fun b hb => (hA b hb).1
    have hzero : (∑ x ∈ windowFiber m L q, signWord L A x) = 0 :=
      windowFiber_sum_eq_zero_of_old m hL A haA ha7 haL hpos q
    have hsup : 7 < A.sup id := lt_of_lt_of_le ha7 (Finset.le_sup (f := id) haA)
    have hhigh : isHigh A := Or.inr hsup
    rw [windowMean, hzero, mul_zero]
    unfold zVal
    rw [if_pos hhigh]
  · push_neg at hold
    have hpos : ∀ a ∈ A, 1 ≤ a := fun a ha => (hA a ha).1
    have hlow : ∑ x ∈ windowFiber m L q, signWord L A x
        = (2 : ℚ) ^ (L - 7) * ∑ y ∈ fiber7 m q, signWord 7 A y :=
      windowFiber_sum_low m hL A hold q
    have hcard : ((windowFiber m L q).card : ℚ)
        = (2 : ℚ) ^ (L - 7) * (fiberCard m q : ℚ) := by
      rw [windowFiber_card m hL q]
      push_cast
      ring
    have hf2 : (2 : ℚ) ^ (L - 7) ≠ 0 := by positivity
    have hfc : (fiberCard m q : ℚ) ≠ 0 := by
      exact_mod_cast (fiberCard_pos m q).ne'
    rw [windowMean, hlow, hcard, ← windowMean7_eq_zVal m A hpos hold q]
    field_simp

/-! ## 六、真实历史运行：任意 `L ≥ 7` 位词把末态送到末七位 `obs` -/

/-- `runDown m q y n`：依次读入 `y` 的第 `n-1, n-2, …, 0` 位。 -/
def runDown (m : Fin 16 → Fin 8) (q : SpecSt m) (y : Fin 128) : ℕ → SpecSt m
  | 0 => q
  | n + 1 => runDown m (nextSt m q (bitAt y n)) y n

/-- 从任意初态按时间正序（旧位先读）运行 `L` 位词 `x`。 -/
def runWord (m : Fin 16 → Fin 8) : (L : ℕ) → SpecSt m → Fin (2 ^ L) → SpecSt m
  | 0, q, _ => q
  | L + 1, q, x => runWord m L (nextSt m q (bitOfWord (L + 1) x L)) (lowBits L x)

lemma runDown_seven_eq_runAux (m : Fin 16 → Fin 8) (q : SpecSt m) (y : Fin 128) :
    runDown m q y 7 = runAux m q y 7 := by
  simp only [runDown, runAux, bitAt]

/-- 位提取：`((y % 2^(n+1)) / 2^n) % 2 = (y / 2^n) % 2`。 -/
lemma mod_pow_div_mod_two (y n : ℕ) :
    ((y % 2 ^ (n + 1)) / 2 ^ n) % 2 = (y / 2 ^ n) % 2 := by
  have hpos : 0 < 2 ^ n := by positivity
  have hq := Nat.div_add_mod y (2 ^ (n + 1))
  have h2 : (2 : ℕ) ^ (n + 1) = 2 ^ n * 2 := by ring
  have hdiv : y / 2 ^ n = 2 * (y / 2 ^ (n + 1)) + (y % 2 ^ (n + 1)) / 2 ^ n := by
    have hy : y = (y % 2 ^ (n + 1)) + 2 ^ n * (2 * (y / 2 ^ (n + 1))) := by
      rw [h2] at hq
      conv_lhs => rw [← hq]
      ring
    conv_lhs => rw [hy]
    rw [Nat.add_mul_div_left _ _ hpos]
    ring
  rw [hdiv]
  rw [show 2 * (y / 2 ^ (n + 1)) + y % 2 ^ (n + 1) / 2 ^ n
      = y % 2 ^ (n + 1) / 2 ^ n + 2 * (y / 2 ^ (n + 1)) by ring]
  rw [Nat.add_mul_mod_self_left]

/-- 对 `n ≤ 7`，`runWord` 在低 `n` 位上与 `runDown` 一致。 -/
lemma runWord_lowBits_eq_runDown (m : Fin 16 → Fin 8) :
    ∀ n ≤ 7, ∀ (q : SpecSt m) (y : Fin 128),
      runWord m n q (⟨y.val % 2 ^ n, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ n))
        = runDown m q y n := by
  intro n
  induction n with
  | zero => intro _ q y; rfl
  | succ n ih =>
      intro hn q y
      have hn' : n ≤ 7 := by omega
      rw [runWord]
      have hbit : bitOfWord (n + 1)
          (⟨y.val % 2 ^ (n + 1), Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ (n + 1))) n
          = bitAt y n := by
        apply Fin.ext
        simp only [bitOfWord, bitAt, Fin.val_mk]
        exact mod_pow_div_mod_two y.val n
      have hlow : lowBits n (⟨y.val % 2 ^ (n + 1), Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ (n + 1)))
          = (⟨y.val % 2 ^ n, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ n)) := by
        apply Fin.ext
        simp only [lowBits, Fin.val_mk]
        exact Nat.mod_mod_of_dvd y.val (Nat.pow_dvd_pow 2 (Nat.le_succ n))
      rw [hbit, hlow, ih hn' (nextSt m q (bitAt y n)) y]
      rfl

lemma runWord_seven_eq_run7 (m : Fin 16 → Fin 8) (q : SpecSt m) (x : Fin 128) :
    runWord m 7 q x = run7 m q x := by
  have h := runWord_lowBits_eq_runDown m 7 le_rfl q x
  have hx : (⟨x.val % 2 ^ 7, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ 7)) = x := by
    apply Fin.ext
    show x.val % 2 ^ 7 = x.val
    exact Nat.mod_eq_of_lt (by simpa using x.isLt)
  rw [hx] at h
  rw [h, runDown_seven_eq_runAux]
  rfl

lemma runWord_seven_eq_obs_A (q : SpecStA) (x : Fin 128) :
    runWord maskA 7 q x = obs maskA x := by
  rw [runWord_seven_eq_run7]; exact spec40_sync_A q x

lemma runWord_seven_eq_obs_B (q : SpecStB) (x : Fin 128) :
    runWord maskB 7 q x = obs maskB x := by
  rw [runWord_seven_eq_run7]; exact spec40_sync_B q x

/-- 一般同步机：任意 `L ≥ 7` 位词把任意初态送到末七位的 `obs`。 -/
theorem runWord_eq_obs_of_sync (m : Fin 16 → Fin 8)
    (hsync : ∀ (q : SpecSt m) (x : Fin 128), runWord m 7 q x = obs m x) :
    ∀ (L : ℕ), 7 ≤ L → ∀ (q : SpecSt m) (x : Fin (2 ^ L)),
      runWord m L q x = obs m (low7 x.val) := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base =>
      intro q x
      have hx : low7 x.val = x := by
        apply Fin.ext
        show x.val % 128 = x.val
        exact Nat.mod_eq_of_lt x.isLt
      rw [hx]
      exact hsync q x
  | succ L hL ih =>
      intro q x
      rw [runWord]
      rw [ih (nextSt m q (bitOfWord (L + 1) x L)) (lowBits L x)]
      rw [low7_lowBits hL x]

/-- 甲机真实历史：`L ≥ 7` 时末态为末七位的 `obs`。 -/
theorem runWord_eq_obs_A (L : ℕ) (hL : 7 ≤ L) (q : SpecStA) (x : Fin (2 ^ L)) :
    runWord maskA L q x = obs maskA (low7 x.val) :=
  runWord_eq_obs_of_sync maskA runWord_seven_eq_obs_A L hL q x

/-- 乙机真实历史：`L ≥ 7` 时末态为末七位的 `obs`。 -/
theorem runWord_eq_obs_B (L : ℕ) (hL : 7 ≤ L) (q : SpecStB) (x : Fin (2 ^ L)) :
    runWord maskB L q x = obs maskB (low7 x.val) :=
  runWord_eq_obs_of_sync maskB runWord_seven_eq_obs_B L hL q x

end MathlibEnv.V6R23







