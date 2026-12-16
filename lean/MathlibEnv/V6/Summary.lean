/-
# MathlibEnv.V6.Summary

V6「摘要」包（题 Q1–Q3）：语义投影与摘要的精确结果。

* **Q1**：联合训练损失（整表 CE + 语义分组 CE）的期望超额风险的 KL 分解；
* **Q2**：一位瓶颈的 8 张确定性编码表（翻灯去重）与三个 λ 区间的最优灯表；
* **Q3**：只保留单点二元投影熵时的可恢复性分类，以及两点交换的碰撞见证。

约定：本文件只用 `Real.logb` 这一种对数；`L3 L5 L7` 分别是 `log₂ 3, log₂ 5, log₂ 7`。
**精确 vs 数值**：8 张表的值与区间端点 `q2lam1 q2lam2` 都用 `logb` **精确**表达（无浮点）；
三个区间的最优性证明只用到有限条 `log₂` 的**有理不等式**，每条都在 `q2_L*` 引理里
给出整数幂证书（例如 `3^5 ≤ 2^8` 证明 `log₂3 ≤ 8/5`），因此也不需要数值近似。
-/
import MathlibEnv.V6.Core

open Finset
open scoped BigOperators

namespace MathlibEnv.V6

noncomputable section

set_option maxHeartbeats 1000000

/-! ## 0. 熵与对数工具 -/

/-- 二元熵 `h₂(p) = -p log₂ p - (1-p) log₂(1-p)`。 -/
def h2 (p : ℝ) : ℝ := -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p)

/-- 二元熵关于 `p ↦ 1-p` 对称。 -/
theorem h2_one_sub (p : ℝ) : h2 (1 - p) = h2 p := by
  unfold h2
  rw [show 1 - (1 - p) = p by ring]
  ring

/-- 有限分布的香农熵 `H(w) = -∑ w_i log₂ w_i`。 -/
def Hpmf {ι : Type*} [Fintype ι] (w : ι → ℝ) : ℝ := ∑ i, -w i * Real.logb 2 (w i)

/-- `log₂ 3`。 -/
def L3 : ℝ := Real.logb 2 3

/-- `log₂ 5`。 -/
def L5 : ℝ := Real.logb 2 5

/-- `log₂ 7`。 -/
def L7 : ℝ := Real.logb 2 7

theorem logb2_one : Real.logb 2 (1 : ℝ) = 0 := Real.logb_one (b := 2)

theorem logb2_two : Real.logb 2 (2 : ℝ) = 1 :=
  Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)

theorem logb2_three : Real.logb 2 (3 : ℝ) = L3 := rfl

theorem logb2_four : Real.logb 2 (4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, logb2_two]
  ring

theorem logb2_five : Real.logb 2 (5 : ℝ) = L5 := rfl

theorem logb2_six : Real.logb 2 (6 : ℝ) = 1 + L3 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num,
    Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0), logb2_two]
  rfl

theorem logb2_seven : Real.logb 2 (7 : ℝ) = L7 := rfl

theorem logb2_eight : Real.logb 2 (8 : ℝ) = 3 := by
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.logb_pow, logb2_two]
  ring

/-! ### 0.1 分母为 8 的对数项（`c * logb c` 与 `logb c * (-c)` 两种写法各一条） -/

theorem plog_1_8 : ((1 : ℝ) / 8) * Real.logb 2 ((1 : ℝ) / 8) = -(3 / 8) := by
  rw [Real.logb_div (by norm_num) (by norm_num), logb2_eight, logb2_one]
  ring

theorem plog_1_4 : ((1 : ℝ) / 4) * Real.logb 2 ((1 : ℝ) / 4) = -(1 / 2) := by
  rw [Real.logb_div (by norm_num) (by norm_num), logb2_four, logb2_one]
  ring

theorem plog_3_8 : ((3 : ℝ) / 8) * Real.logb 2 ((3 : ℝ) / 8) = -(3 / 8) * (3 - L3) := by
  rw [Real.logb_div (by norm_num) (by norm_num), logb2_eight, logb2_three]
  ring

theorem plog_1_2 : ((1 : ℝ) / 2) * Real.logb 2 ((1 : ℝ) / 2) = -(1 / 2) := by
  rw [Real.logb_div (by norm_num) (by norm_num), logb2_two, logb2_one]
  ring

theorem plog_5_8 : ((5 : ℝ) / 8) * Real.logb 2 ((5 : ℝ) / 8) = -(5 / 8) * (3 - L5) := by
  rw [Real.logb_div (by norm_num) (by norm_num), logb2_eight, logb2_five]
  ring

theorem plog_3_4 : ((3 : ℝ) / 4) * Real.logb 2 ((3 : ℝ) / 4) = -(3 / 4) * (2 - L3) := by
  have h6 : ((3 : ℝ) / 4) = 6 / 8 := by norm_num
  rw [h6, Real.logb_div (by norm_num) (by norm_num), logb2_eight, logb2_six]
  ring

theorem plog_7_8 : ((7 : ℝ) / 8) * Real.logb 2 ((7 : ℝ) / 8) = -(7 / 8) * (3 - L7) := by
  rw [Real.logb_div (by norm_num) (by norm_num), logb2_eight, logb2_seven]
  ring

theorem plog_1 : (1 : ℝ) * Real.logb 2 (1 : ℝ) = 0 := by
  rw [logb2_one]
  ring

theorem plogN_1_8 : Real.logb 2 ((1 : ℝ) / 8) * (-(1 / 8)) = 3 / 8 := by
  rw [show Real.logb 2 ((1 : ℝ) / 8) * (-(1 / 8))
      = -(((1 : ℝ) / 8) * Real.logb 2 ((1 : ℝ) / 8)) by ring, plog_1_8]
  ring

theorem plogN_1_4 : Real.logb 2 ((1 : ℝ) / 4) * (-(1 / 4)) = 1 / 2 := by
  rw [show Real.logb 2 ((1 : ℝ) / 4) * (-(1 / 4))
      = -(((1 : ℝ) / 4) * Real.logb 2 ((1 : ℝ) / 4)) by ring, plog_1_4]
  ring

theorem plogN_3_8 : Real.logb 2 ((3 : ℝ) / 8) * (-(3 / 8)) = (3 / 8) * (3 - L3) := by
  rw [show Real.logb 2 ((3 : ℝ) / 8) * (-(3 / 8))
      = -(((3 : ℝ) / 8) * Real.logb 2 ((3 : ℝ) / 8)) by ring, plog_3_8]
  ring

theorem plogN_1_2 : Real.logb 2 ((1 : ℝ) / 2) * (-(1 / 2)) = 1 / 2 := by
  rw [show Real.logb 2 ((1 : ℝ) / 2) * (-(1 / 2))
      = -(((1 : ℝ) / 2) * Real.logb 2 ((1 : ℝ) / 2)) by ring, plog_1_2]
  ring

theorem plogN_5_8 : Real.logb 2 ((5 : ℝ) / 8) * (-(5 / 8)) = (5 / 8) * (3 - L5) := by
  rw [show Real.logb 2 ((5 : ℝ) / 8) * (-(5 / 8))
      = -(((5 : ℝ) / 8) * Real.logb 2 ((5 : ℝ) / 8)) by ring, plog_5_8]
  ring

theorem plogN_3_4 : Real.logb 2 ((3 : ℝ) / 4) * (-(3 / 4)) = (3 / 4) * (2 - L3) := by
  rw [show Real.logb 2 ((3 : ℝ) / 4) * (-(3 / 4))
      = -(((3 : ℝ) / 4) * Real.logb 2 ((3 : ℝ) / 4)) by ring, plog_3_4]
  ring

theorem plogN_7_8 : Real.logb 2 ((7 : ℝ) / 8) * (-(7 / 8)) = (7 / 8) * (3 - L7) := by
  rw [show Real.logb 2 ((7 : ℝ) / 8) * (-(7 / 8))
      = -(((7 : ℝ) / 8) * Real.logb 2 ((7 : ℝ) / 8)) by ring, plog_7_8]
  ring

/-! ### 0.2 有理指数幂与整数幂证书 -/

/-- `((2 : ℝ) ^ (m/n)) ^ n = 2 ^ m`。 -/
theorem rpow_div_pow {m n : ℕ} (hn : 0 < n) :
    ((2 : ℝ) ^ ((m : ℝ) / n)) ^ n = (2 : ℝ) ^ m := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have hmn : (m : ℝ) / n * (n : ℝ) = (m : ℝ) := by field_simp
  rw [← Real.rpow_natCast ((2 : ℝ) ^ ((m : ℝ) / n)) n]
  rw [← Real.rpow_mul h2 ((m : ℝ) / n) (n : ℝ)]
  rw [hmn, Real.rpow_natCast]

/-- 整数幂证书 `x ^ n ≤ 2 ^ m` ⇒ `log₂ x ≤ m/n`。**精确**（无浮点）。 -/
theorem logb2_le_rat {x : ℝ} (hx : 0 < x) {m n : ℕ} (hn : 0 < n)
    (h : x ^ n ≤ (2 : ℝ) ^ m) : Real.logb 2 x ≤ (m : ℝ) / n := by
  rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hx]
  exact (pow_le_pow_iff_left₀ (le_of_lt hx) (by positivity) hn.ne').mp (by
    rw [rpow_div_pow hn]
    exact h)

/-- 整数幂证书 `2 ^ m ≤ x ^ n` ⇒ `m/n ≤ log₂ x`。**精确**（无浮点）。 -/
theorem rat_le_logb2 {x : ℝ} (hx : 0 < x) {m n : ℕ} (hn : 0 < n)
    (h : (2 : ℝ) ^ m ≤ x ^ n) : (m : ℝ) / n ≤ Real.logb 2 x := by
  rw [← Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2),
    Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hx]
  exact (pow_le_pow_iff_left₀ (by positivity) (le_of_lt hx) hn.ne').mp (by
    rw [rpow_div_pow hn]
    exact h)

/-- `log₂ x ≤ m` 的整数幂证书。**精确**。 -/
theorem logb2_le_nat {x : ℝ} (hx : 0 < x) {m : ℕ} (h : x ≤ (2 : ℝ) ^ m) :
    Real.logb 2 x ≤ m := by
  rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hx]
  rwa [Real.rpow_natCast]

/-! ## 1. Q2：一位编码器、翻灯去重与恰 8 张表 -/

/-- 状态质量：`(00,01,10,11)` 按 `(3,1,3,1)/8`；第二位是稀有语义位，故质量只看第二位。 -/
def q2mass (p : Bool × Bool) : ℝ := if p.2 then 1 / 8 else 3 / 8

/-- 语义位 `D`：状态第二位。 -/
def q2d (p : Bool × Bool) : Bool := p.2

/-- 一位确定性编码器：把四状态映到一位。 -/
abbrev Q2Enc := Bool × Bool → Bool

/-- 整体翻灯（两位码字互换）。 -/
def q2flip (z : Q2Enc) : Q2Enc := fun p => !z p

/-- 翻灯是自逆的。 -/
theorem q2flip_involutive : Function.Involutive q2flip := by
  intro z
  funext p
  simp [q2flip]

/-- 翻灯没有不动点。 -/
theorem q2flip_ne (z : Q2Enc) : q2flip z ≠ z := by
  intro h
  have h0 := congrFun h (false, false)
  simp [q2flip] at h0

/-- `Q2Enc` 有 16 个元素。 -/
theorem q2_enc_card : Fintype.card Q2Enc = 16 := by
  simp [Q2Enc]

/-- 规范代表元：`z (false,false) = false`。 -/
def Q2Canon := {z : Q2Enc // z (false, false) = false}

instance : Fintype Q2Canon := inferInstanceAs (Fintype {z : Q2Enc // z (false, false) = false})

instance : DecidableEq Q2Canon :=
  inferInstanceAs (DecidableEq {z : Q2Enc // z (false, false) = false})

/-- `Q2Canon` 恰有 8 张（三个自由位）。 -/
theorem q2_canon_card : Fintype.card Q2Canon = 8 := by
  have h : Fintype.card Q2Canon = Fintype.card (Bool × Bool × Bool) := by
    refine Fintype.card_congr ?_
    refine
      { toFun := fun k => (k.1 (false, true), k.1 (true, false), k.1 (true, true))
        invFun := fun t => ⟨fun p => if p.1 = true then (if p.2 = true then t.2.2 else t.2.1) else p.2 && t.1,
          by simp⟩
        left_inv := ?_
        right_inv := ?_ }
    · intro k
      apply Subtype.ext
      funext p
      rcases p with ⟨a, b⟩
      cases a <;> cases b
      · show (false : Bool) = k.1 (false, false)
        exact k.2.symm
      · rfl
      · rfl
      · rfl
    · intro t
      rcases t with ⟨t1, t2, t3⟩
      cases t1 <;> cases t2 <;> cases t3 <;> rfl
  rw [h]
  simp

/-- 每个编码器恰在 `{z, 翻灯 z}` 中有一个规范代表元。 -/
theorem q2_orbit_rep (z : Q2Enc) :
    (z (false, false) = false ∧ q2flip z (false, false) = true) ∨
      (z (false, false) = true ∧ q2flip z (false, false) = false) := by
  cases h : z (false, false) <;> simp [q2flip, h]

/-- **Q2 编码器计数**：16 个一位确定性编码器，整体翻灯去重后恰 8 张。 -/
theorem q2_encoder_eight :
    Fintype.card Q2Enc = 16 ∧ Fintype.card Q2Canon = 8 ∧
      Function.Involutive q2flip ∧ (∀ z : Q2Enc, q2flip z ≠ z) ∧
      (∀ z : Q2Enc, z (false, false) = false ∨ q2flip z (false, false) = false) := by
  refine ⟨q2_enc_card, q2_canon_card, q2flip_involutive, q2flip_ne, ?_⟩
  intro z
  rcases q2_orbit_rep z with ⟨h, -⟩ | ⟨-, h⟩
  · exact Or.inl h
  · exact Or.inr h

/-! ### 1.1 熵的定义：链式法则形式（Z 是 Y 的确定性函数） -/

/-- 桶权重 `W_b(z) = P(Z = b)`。 -/
def q2bw (z : Q2Enc) (b : Bool) : ℝ := ∑ p, if z p = b then q2mass p else 0

/-- 联合权重 `P(Z=b, D=c)`。 -/
def q2joint (z : Q2Enc) (b c : Bool) : ℝ :=
  ∑ p, if z p = b ∧ q2d p = c then q2mass p else 0

/-- 整表条件熵 `H(Y|Z) = H(Y) - H(Z)`（链式法则；`Z` 是 `Y` 的函数）。 -/
def q2Hfull (z : Q2Enc) : ℝ := Hpmf q2mass - Hpmf (q2bw z)

/-- 语义条件熵 `H(D|Z) = H(D,Z) - H(Z)`。 -/
def q2Hsem (z : Q2Enc) : ℝ :=
  (∑ b : Bool, ∑ c : Bool, -(q2joint z b c) * Real.logb 2 (q2joint z b c)) - Hpmf (q2bw z)

/-- 目标函数 `H(Y|Z) + λ H(D|Z)`。 -/
def q2cost (lam : ℝ) (z : Q2Enc) : ℝ := q2Hfull z + lam * q2Hsem z

/-! ### 1.2 翻灯不变性（配对） -/

theorem q2bw_flip (z : Q2Enc) (b : Bool) : q2bw (q2flip z) b = q2bw z (!b) := by
  unfold q2bw q2flip
  refine Finset.sum_congr rfl (fun p _ => ?_)
  cases h : z p <;> cases b <;> simp

theorem q2Hpmf_bw_flip (z : Q2Enc) : Hpmf (q2bw (q2flip z)) = Hpmf (q2bw z) := by
  unfold Hpmf
  simp only [Fintype.sum_bool, q2bw_flip, Bool.not_true, Bool.not_false]
  ring

theorem q2joint_flip (z : Q2Enc) (b c : Bool) : q2joint (q2flip z) b c = q2joint z (!b) c := by
  unfold q2joint q2flip
  refine Finset.sum_congr rfl (fun p _ => ?_)
  cases h : z p <;> cases b <;> simp

theorem q2_pair_full (z : Q2Enc) : q2Hfull (q2flip z) = q2Hfull z := by
  unfold q2Hfull
  rw [q2Hpmf_bw_flip z]

theorem q2_pair_sem (z : Q2Enc) : q2Hsem (q2flip z) = q2Hsem z := by
  unfold q2Hsem
  have h : (∑ b : Bool, ∑ c : Bool,
      -(q2joint (q2flip z) b c) * Real.logb 2 (q2joint (q2flip z) b c))
      = (∑ b : Bool, ∑ c : Bool, -(q2joint z b c) * Real.logb 2 (q2joint z b c)) := by
    simp only [Fintype.sum_bool, q2joint_flip, Bool.not_true, Bool.not_false]
    ring
  rw [h, q2Hpmf_bw_flip z]

theorem q2_pair_cost (lam : ℝ) (z : Q2Enc) : q2cost lam (q2flip z) = q2cost lam z := by
  unfold q2cost
  rw [q2_pair_full, q2_pair_sem]

/-! ### 1.3 8 张规范表 -/

/-- 编码 `0000`（恒 0）：两位都丢。 -/
def enc0000 : Q2Enc := fun _ => false

/-- 编码 `0001`：只有 `11` 报 1。 -/
def enc0001 : Q2Enc := fun p => p.1 && p.2

/-- 编码 `0010`：只有 `10` 报 1。 -/
def enc0010 : Q2Enc := fun p => p.1 && !p.2

/-- 编码 `0011`：报第一位。 -/
def enc0011 : Q2Enc := fun p => p.1

/-- 编码 `0100`：只有 `01` 报 1。 -/
def enc0100 : Q2Enc := fun p => !p.1 && p.2

/-- 编码 `0101`：报第二位（即语义位 `D`）。 -/
def enc0101 : Q2Enc := fun p => p.2

/-- 编码 `0110`：报两位是否不同。 -/
def enc0110 : Q2Enc := fun p => p.1 != p.2

/-- 编码 `0111`：除 `00` 外都报 1。 -/
def enc0111 : Q2Enc := fun p => p.1 || p.2

/-! ### 1.4 8 张表的精确值（`q2Hfull, q2Hsem` 用 `L3 L5 L7` 精确表达） -/

/-- 全表熵 `H(Y)`。 -/
def q2HY : ℝ := 3 - 3 / 4 * L3

/-- 语义熵 `H(D) = h₂(1/4)`。 -/
def q2HD : ℝ := 2 - 3 / 4 * L3

/-- 表 `0011/0110`（报第一位）的损失对。 -/
def q2h : ℝ := 2 - 3 / 4 * L3

/-- 表 `0010/0111` 的整表损失。 -/
def q2a : ℝ := 5 / 8 * L5 - 3 / 8 * L3

/-- 表 `0010/0111` 的语义损失。 -/
def q2b : ℝ := 5 / 8 * L5 - 3 / 8 * L3 - 1 / 4

/-- 表 `0001/0100` 的整表损失。 -/
def q2Bf : ℝ := 7 / 8 * L7 - 3 / 4 * L3

/-- 表 `0001/0100` 的语义损失。 -/
def q2Bs : ℝ := 7 / 8 * L7 - 3 / 4 * L3 - 3 / 4

/-- 中间区间的下界 `λ₁ = (a-h)/(h-b)`。 -/
def q2lam1 : ℝ := (q2a - q2h) / (q2h - q2b)

/-- 中间区间的上界 `λ₂ = (1-a)/b`。 -/
def q2lam2 : ℝ := (1 - q2a) / q2b

/-- 8 张表逐项求值的统一计算块。 -/
macro "q2_ent_calc" : tactic =>
  `(tactic|
    (simp only [q2Hfull, q2Hsem, q2HY, q2HD, q2h, q2a, q2b, q2Bf, q2Bs, Hpmf, q2bw, q2joint,
        q2mass, q2d, enc0000, enc0001, enc0010, enc0011, enc0100, enc0101, enc0110, enc0111,
        Fintype.sum_prod_type, Fintype.sum_bool] <;>
      norm_num <;>
      simp only [plog_1_8, plog_1_4, plog_3_8, plog_1_2, plog_5_8, plog_3_4, plog_7_8, plog_1,
        plogN_1_8, plogN_1_4, plogN_3_8, plogN_1_2, plogN_5_8, plogN_3_4, plogN_7_8,
        logb2_three, logb2_five, logb2_seven, Real.logb_zero] <;>
      ring))

theorem q2_full_0000 : q2Hfull enc0000 = q2HY := by q2_ent_calc

theorem q2_sem_0000 : q2Hsem enc0000 = q2HD := by q2_ent_calc

theorem q2_full_0001 : q2Hfull enc0001 = q2Bf := by q2_ent_calc

theorem q2_sem_0001 : q2Hsem enc0001 = q2Bs := by q2_ent_calc

theorem q2_full_0010 : q2Hfull enc0010 = q2a := by q2_ent_calc

theorem q2_sem_0010 : q2Hsem enc0010 = q2b := by q2_ent_calc

theorem q2_full_0011 : q2Hfull enc0011 = q2h := by q2_ent_calc

theorem q2_sem_0011 : q2Hsem enc0011 = q2h := by q2_ent_calc

theorem q2_full_0100 : q2Hfull enc0100 = q2Bf := by q2_ent_calc

theorem q2_sem_0100 : q2Hsem enc0100 = q2Bs := by q2_ent_calc

theorem q2_full_0101 : q2Hfull enc0101 = 1 := by q2_ent_calc

theorem q2_sem_0101 : q2Hsem enc0101 = 0 := by q2_ent_calc

theorem q2_full_0110 : q2Hfull enc0110 = q2h := by q2_ent_calc

theorem q2_sem_0110 : q2Hsem enc0110 = q2h := by q2_ent_calc

theorem q2_full_0111 : q2Hfull enc0111 = q2a := by q2_ent_calc

theorem q2_sem_0111 : q2Hsem enc0111 = q2b := by q2_ent_calc

/-- 8 张表的完整值对。 -/
theorem q2_table :
    (q2Hfull enc0000 = q2HY ∧ q2Hsem enc0000 = q2HD) ∧
    (q2Hfull enc0001 = q2Bf ∧ q2Hsem enc0001 = q2Bs) ∧
    (q2Hfull enc0010 = q2a ∧ q2Hsem enc0010 = q2b) ∧
    (q2Hfull enc0011 = q2h ∧ q2Hsem enc0011 = q2h) ∧
    (q2Hfull enc0100 = q2Bf ∧ q2Hsem enc0100 = q2Bs) ∧
    (q2Hfull enc0101 = 1 ∧ q2Hsem enc0101 = 0) ∧
    (q2Hfull enc0110 = q2h ∧ q2Hsem enc0110 = q2h) ∧
    (q2Hfull enc0111 = q2a ∧ q2Hsem enc0111 = q2b) :=
  ⟨⟨q2_full_0000, q2_sem_0000⟩, ⟨q2_full_0001, q2_sem_0001⟩,
   ⟨q2_full_0010, q2_sem_0010⟩, ⟨q2_full_0011, q2_sem_0011⟩,
   ⟨q2_full_0100, q2_sem_0100⟩, ⟨q2_full_0101, q2_sem_0101⟩,
   ⟨q2_full_0110, q2_sem_0110⟩, ⟨q2_full_0111, q2_sem_0111⟩⟩

/-! ### 1.5 三个区间的端点：`log₂` 的有理界与整数幂证书 -/

theorem q2_L3_le : L3 ≤ 8 / 5 := by
  have h := logb2_le_rat (x := 3) (by norm_num) (m := 8) (n := 5) (by norm_num) (by norm_num)
  simp only [L3] at h ⊢
  norm_num at h ⊢
  exact h

theorem q2_L3_ge : (3 : ℝ) / 2 ≤ L3 := by
  have h := rat_le_logb2 (x := 3) (by norm_num) (m := 3) (n := 2) (by norm_num) (by norm_num)
  simp only [L3] at h ⊢
  norm_num at h ⊢
  exact h

theorem q2_L5_ge : (2 : ℝ) ≤ L5 := by
  have h := rat_le_logb2 (x := 5) (by norm_num) (m := 2) (n := 1) (by norm_num) (by norm_num)
  simp only [L5] at h ⊢
  norm_num at h ⊢
  exact h

theorem q2_L5_le : L5 ≤ 7 / 3 := by
  have h := logb2_le_rat (x := 5) (by norm_num) (m := 7) (n := 3) (by norm_num) (by norm_num)
  simp only [L5] at h ⊢
  norm_num at h ⊢
  exact h

theorem q2_L7_ge : (11 : ℝ) / 4 ≤ L7 := by
  have h := rat_le_logb2 (x := 7) (by norm_num) (m := 11) (n := 4) (by norm_num) (by norm_num)
  simp only [L7] at h ⊢
  norm_num at h ⊢
  exact h

theorem q2_L7_le : L7 ≤ 3 := by
  have h := logb2_le_nat (x := 7) (by norm_num) (m := 3) (by norm_num)
  simp only [L7] at h ⊢
  norm_num at h ⊢
  exact h

/-- `log₂5 ≥ 58/25`（由 `2^{58} ≤ 5^{25}` 得到）。 -/
theorem q2_L5_tight : (58 : ℝ) / 25 ≤ L5 := by
  have h := rat_le_logb2 (x := 5) (by norm_num) (m := 58) (n := 25) (by norm_num) (by norm_num)
  simp only [L5] at h ⊢
  norm_num at h ⊢
  exact h

/-- `10 log₂5 + 3 log₂3 ≤ 28`。 -/
theorem q2_log_cert : 10 * L5 + 3 * L3 ≤ 28 := by
  have h : 10 * L5 + 3 * L3 = Real.logb 2 ((5 : ℝ) ^ 10 * 3 ^ 3) := by
    simp only [L3, L5]
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow]
    push_cast
    ring
  rw [h]
  have := logb2_le_nat (x := (5 : ℝ) ^ 10 * 3 ^ 3) (by positivity) (m := 28) (by norm_num)
  exact this

/-! ### 1.6 端点与代价的初等界 -/

theorem q2_h_pos : 0 < q2h := by
  simp only [q2h]
  nlinarith [q2_L3_le]

theorem q2_h_ge : 4 / 5 ≤ q2h := by
  simp only [q2h]
  nlinarith [q2_L3_le]

theorem q2_h_le : q2h ≤ 7 / 8 := by
  simp only [q2h]
  nlinarith [q2_L3_ge]

theorem q2_h_sub_b_pos : 0 < q2h - q2b := by
  simp only [q2h, q2b, q2a]
  nlinarith [q2_L3_le, q2_L5_le]

theorem q2_b_pos : 0 < q2b := by
  simp only [q2b, q2a]
  nlinarith [q2_L5_tight, q2_L3_le]

theorem q2_a_le : q2a ≤ 43 / 48 := by
  simp only [q2a]
  nlinarith [q2_L5_le, q2_L3_ge]

theorem q2_a_ge : (17 : ℝ) / 20 ≤ q2a := by
  simp only [q2a]
  nlinarith [q2_L5_tight, q2_L3_le]

theorem q2_b_le_31_48 : q2b ≤ 31 / 48 := by
  have hb : q2b = q2a - 1 / 4 := rfl
  rw [hb]
  linarith [q2_a_le]

theorem q2_Bf_ge : 1 ≤ q2Bf := by
  simp only [q2Bf]
  nlinarith [q2_L7_ge, q2_L3_le]

theorem q2_Bs_ge : 0 ≤ q2Bs := by
  have hb : q2Bs = q2Bf - 3 / 4 := rfl
  rw [hb]
  linarith [q2_Bf_ge]

theorem q2_HY_ge : 1 ≤ q2HY := by
  simp only [q2HY]
  nlinarith [q2_L3_le]

theorem q2_HD_ge : 0 ≤ q2HD := by
  simp only [q2HD]
  nlinarith [q2_L3_le]

theorem q2_a_le_HY : q2a ≤ q2HY := by
  linarith [q2_a_le, q2_HY_ge]

theorem q2_b_le_h : q2b ≤ q2h := by
  linarith [q2_b_le_31_48, q2_h_ge]

/-- `λ₁ ≤ 7/23`（由 `h-b ≥ 23/120` 与 `a-h = 1/4-(h-b)` 得到）。 -/
theorem q2_lam1_le_107 : q2lam1 ≤ 7 / 23 := by
  have hd : 0 < q2h - q2b := q2_h_sub_b_pos
  have hdel : (23 : ℝ) / 120 ≤ q2h - q2b := by
    simp only [q2h, q2b, q2a]
    nlinarith [q2_L3_le, q2_L5_le]
  have ha : q2a - q2h = 1 / 4 - (q2h - q2b) := by
    simp only [q2a, q2b, q2h]
    ring
  rw [q2lam1, ha, div_le_iff₀ hd]
  nlinarith

/-- `λ₁ ≤ (1-h)/h`。 -/
theorem q2_lam1_le_ratio : q2lam1 ≤ (1 - q2h) / q2h := by
  have hd : 0 < q2h - q2b := q2_h_sub_b_pos
  have hh : 0 < q2h := q2_h_pos
  rw [q2lam1, div_le_div_iff₀ hd hh]
  simp only [q2a, q2b, q2h]
  nlinarith [q2_log_cert]

/-- `(1-h)/h ≤ λ₂`。 -/
theorem q2_ratio_le_lam2 : (1 - q2h) / q2h ≤ q2lam2 := by
  have hh : 0 < q2h := q2_h_pos
  have hb : 0 < q2b := q2_b_pos
  rw [q2lam2, div_le_div_iff₀ hh hb]
  simp only [q2a, q2b, q2h]
  nlinarith [q2_log_cert]

/-- `λ₂ ≤ 1/4`。 -/
theorem q2_lam2_le_quarter : q2lam2 ≤ 1 / 4 := by
  have hb : 0 < q2b := q2_b_pos
  have ha : (17 : ℝ) / 20 ≤ q2a := q2_a_ge
  rw [q2lam2, div_le_iff₀ hb]
  simp only [q2b, q2a] at ha ⊢
  nlinarith

/-! ### 1.7 两两比较：8 张表的下包络 -/

/-- `0011 ≤ 0000`（对所有 `λ`）。 -/
theorem q2_D_le_A (lam : ℝ) : q2h + lam * q2h ≤ q2HY + lam * q2HD := by
  simp only [q2h, q2HY, q2HD]
  nlinarith [q2_HD_ge]

/-- `0011 ≤ 0010` 在 `λ ≤ λ₁` 时。 -/
theorem q2_D_le_C (lam : ℝ) (h : lam ≤ q2lam1) : q2h + lam * q2h ≤ q2a + lam * q2b := by
  have hd : 0 < q2h - q2b := q2_h_sub_b_pos
  have h' : lam ≤ (q2a - q2h) / (q2h - q2b) := h
  have key : lam * (q2h - q2b) ≤ q2a - q2h := (le_div_iff₀ hd).mp h'
  simp only [q2h, q2a, q2b] at *
  nlinarith [key]

/-- `0010 ≤ 0011` 在 `λ ≥ λ₁` 时。 -/
theorem q2_C_le_D (lam : ℝ) (h : q2lam1 ≤ lam) : q2a + lam * q2b ≤ q2h + lam * q2h := by
  have hd : 0 < q2h - q2b := q2_h_sub_b_pos
  have h' : (q2a - q2h) / (q2h - q2b) ≤ lam := h
  have key : q2a - q2h ≤ lam * (q2h - q2b) := (div_le_iff₀ hd).mp h'
  simp only [q2h, q2a, q2b] at *
  nlinarith [key]

/-- `0010 ≤ 0101` 在 `λ ≤ λ₂` 时。 -/
theorem q2_C_le_E (lam : ℝ) (h : lam ≤ q2lam2) : q2a + lam * q2b ≤ 1 := by
  have hb : 0 < q2b := q2_b_pos
  have h' : lam ≤ (1 - q2a) / q2b := h
  have key : lam * q2b ≤ 1 - q2a := (le_div_iff₀ hb).mp h'
  simp only [q2a, q2b] at *
  nlinarith [key]

/-- `0101 ≤ 0010` 在 `λ ≥ λ₂` 时。 -/
theorem q2_E_le_C (lam : ℝ) (h : q2lam2 ≤ lam) : 1 ≤ q2a + lam * q2b := by
  have hb : 0 < q2b := q2_b_pos
  have h' : (1 - q2a) / q2b ≤ lam := h
  have key : 1 - q2a ≤ lam * q2b := (div_le_iff₀ hb).mp h'
  simp only [q2a, q2b] at *
  nlinarith [key]

/-- `0011 ≤ 0101` 在 `λ ≤ λ₁` 时。 -/
theorem q2_D_le_E (lam : ℝ) (h : lam ≤ q2lam1) : q2h + lam * q2h ≤ 1 := by
  have hh : 0 < q2h := q2_h_pos
  have key0 : lam ≤ (1 - q2h) / q2h := le_trans h q2_lam1_le_ratio
  have key : lam * q2h ≤ 1 - q2h := (le_div_iff₀ hh).mp key0
  simp only [q2h] at *
  nlinarith [key]

/-- `0101 ≤ 0011` 在 `λ ≥ λ₂` 时。 -/
theorem q2_E_le_D (lam : ℝ) (h : q2lam2 ≤ lam) : 1 ≤ q2h + lam * q2h := by
  have hh : 0 < q2h := q2_h_pos
  have key0 : (1 - q2h) / q2h ≤ lam := le_trans q2_ratio_le_lam2 h
  have key : 1 - q2h ≤ lam * q2h := (div_le_iff₀ hh).mp key0
  simp only [q2h] at *
  nlinarith [key]

/-- `0011 ≤ 0001/0100` 在 `λ ≤ λ₁` 时。 -/
theorem q2_D_le_B (lam : ℝ) (h0 : 0 ≤ lam) (h : lam ≤ q2lam1) :
    q2h + lam * q2h ≤ q2Bf + lam * q2Bs := by
  have key : lam ≤ 7 / 23 := le_trans h q2_lam1_le_107
  have hBf : q2h - q2Bf ≤ -(13 / 32) := by
    simp only [q2h, q2Bf]
    nlinarith [q2_L7_ge]
  by_cases hneg : q2h - q2Bs ≤ 0
  · have hmul : lam * (q2h - q2Bs) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 hneg
    simp only [q2h, q2Bf, q2Bs] at hmul hBf ⊢
    nlinarith
  · have hpos : 0 < q2h - q2Bs := lt_of_not_ge hneg
    have hcoef : q2h - q2Bs ≤ 11 / 32 := by
      simp only [q2h, q2Bs]
      nlinarith [q2_L7_ge]
    have hmul : lam * (q2h - q2Bs) ≤ (7 / 23) * (11 / 32) :=
      mul_le_mul key hcoef hpos.le (by norm_num)
    simp only [q2h, q2Bf, q2Bs] at hmul hBf ⊢
    nlinarith

/-- `0010 ≤ 0000`（对所有 `λ ≥ 0`）。 -/
theorem q2_C_le_A (lam : ℝ) (h0 : 0 ≤ lam) : q2a + lam * q2b ≤ q2HY + lam * q2HD := by
  have ha : q2a ≤ q2HY := q2_a_le_HY
  have hb : q2b ≤ q2HD := q2_b_le_h
  have hmul : lam * q2b ≤ lam * q2HD := by nlinarith [h0]
  simp only [q2a, q2b, q2h, q2HY, q2HD] at *
  nlinarith

/-- `0010 ≤ 0001/0100` 在 `[0, λ₂]` 上。 -/
theorem q2_C_le_B (lam : ℝ) (h0 : 0 ≤ lam) (h : lam ≤ q2lam2) :
    q2a + lam * q2b ≤ q2Bf + lam * q2Bs := by
  have key : lam ≤ 1 / 4 := le_trans h q2_lam2_le_quarter
  have h1 : q2a - q2Bf ≤ -(149 / 480) := by
    have hB : (193 : ℝ) / 160 ≤ q2Bf := by
      simp only [q2Bf]
      nlinarith [q2_L7_ge, q2_L3_le]
    linarith [q2_a_le, hB]
  by_cases hneg : q2b - q2Bs ≤ 0
  · have hmul : lam * (q2b - q2Bs) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 hneg
    simp only [q2a, q2b, q2Bf, q2Bs] at hmul h1 ⊢
    nlinarith
  · have hpos : 0 < q2b - q2Bs := lt_of_not_ge hneg
    have hBs : (73 : ℝ) / 160 ≤ q2Bs := by
      have hB : (193 : ℝ) / 160 ≤ q2Bf := by
        simp only [q2Bf]
        nlinarith [q2_L7_ge, q2_L3_le]
      have hb_eq : q2Bs = q2Bf - 3 / 4 := rfl
      rw [hb_eq]
      linarith
    have hcoef : q2b - q2Bs ≤ 91 / 480 := by
      linarith [q2_b_le_31_48, hBs]
    have hmul : lam * (q2b - q2Bs) ≤ (1 / 4) * (91 / 480) :=
      mul_le_mul key hcoef hpos.le (by norm_num)
    simp only [q2a, q2b, q2Bf, q2Bs] at hmul h1 ⊢
    nlinarith

/-- `0101 ≤ 0000`（对所有 `λ ≥ 0`）。 -/
theorem q2_E_le_A (lam : ℝ) (h0 : 0 ≤ lam) : 1 ≤ q2HY + lam * q2HD := by
  have hd : 0 ≤ q2HD := q2_HD_ge
  nlinarith [q2_HY_ge, mul_nonneg h0 hd]

/-- `0101 ≤ 0001/0100`（对所有 `λ ≥ 0`）。 -/
theorem q2_E_le_B (lam : ℝ) (h0 : 0 ≤ lam) : 1 ≤ q2Bf + lam * q2Bs := by
  have hd : 0 ≤ q2Bs := q2_Bs_ge
  nlinarith [q2_Bf_ge, mul_nonneg h0 hd]

/-! ### 1.8 规范代表元的 5 个等价类（8 张表 → 5 个值对） -/

/-- 8 张规范表的值对只可能是 `(H(Y),H(D))`、`B`、`C`、`D`、`E=(1,0)` 五种。 -/
theorem q2_canon_classified (k : Q2Canon) :
    (q2Hfull k.1 = q2HY ∧ q2Hsem k.1 = q2HD) ∨
    (q2Hfull k.1 = q2Bf ∧ q2Hsem k.1 = q2Bs) ∨
    (q2Hfull k.1 = q2a ∧ q2Hsem k.1 = q2b) ∨
    (q2Hfull k.1 = q2h ∧ q2Hsem k.1 = q2h) ∨
    (q2Hfull k.1 = 1 ∧ q2Hsem k.1 = 0) := by
  rcases h1 : k.1 (false, true) with _ | _ <;>
    rcases h2 : k.1 (true, false) with _ | _ <;>
    rcases h3 : k.1 (true, true) with _ | _
  · have hk : k.1 = enc0000 := by
      funext p
      rcases p with ⟨a, b⟩
      cases a <;> cases b <;> simp [enc0000, k.2, h1, h2, h3]
    rw [hk]
    exact Or.inl ⟨q2_full_0000, q2_sem_0000⟩
  · have hk : k.1 = enc0001 := by
      funext p
      rcases p with ⟨a, b⟩
      cases a <;> cases b <;> simp [enc0001, k.2, h1, h2, h3]
    rw [hk]
    exact Or.inr (Or.inl ⟨q2_full_0001, q2_sem_0001⟩)
  · have hk : k.1 = enc0010 := by
      funext p
      rcases p with ⟨a, b⟩
      cases a <;> cases b <;> simp [enc0010, k.2, h1, h2, h3]
    rw [hk]
    exact Or.inr (Or.inr (Or.inl ⟨q2_full_0010, q2_sem_0010⟩))
  · have hk : k.1 = enc0011 := by
      funext p
      rcases p with ⟨a, b⟩
      cases a <;> cases b <;> simp [enc0011, k.2, h1, h2, h3]
    rw [hk]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q2_full_0011, q2_sem_0011⟩)))
  · have hk : k.1 = enc0100 := by
      funext p
      rcases p with ⟨a, b⟩
      cases a <;> cases b <;> simp [enc0100, k.2, h1, h2, h3]
    rw [hk]
    exact Or.inr (Or.inl ⟨q2_full_0100, q2_sem_0100⟩)
  · have hk : k.1 = enc0101 := by
      funext p
      rcases p with ⟨a, b⟩
      cases a <;> cases b <;> simp [enc0101, k.2, h1, h2, h3]
    rw [hk]
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q2_full_0101, q2_sem_0101⟩)))
  · have hk : k.1 = enc0110 := by
      funext p
      rcases p with ⟨a, b⟩
      cases a <;> cases b <;> simp [enc0110, k.2, h1, h2, h3]
    rw [hk]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q2_full_0110, q2_sem_0110⟩)))
  · have hk : k.1 = enc0111 := by
      funext p
      rcases p with ⟨a, b⟩
      cases a <;> cases b <;> simp [enc0111, k.2, h1, h2, h3]
    rw [hk]
    exact Or.inr (Or.inr (Or.inl ⟨q2_full_0111, q2_sem_0111⟩))

/-! ### 1.9 三个区间的最优灯表 -/

/-- 低区间 `[0, λ₁]`：`0011/0110` 在规范代表元中最优。 -/
theorem q2_low_canon (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ q2lam1) (k : Q2Canon) :
    q2cost lam enc0011 ≤ q2cost lam k.1 := by
  rcases q2_canon_classified k with ⟨hf, hs⟩ | ⟨hf, hs⟩ | ⟨hf, hs⟩ | ⟨hf, hs⟩ | ⟨hf, hs⟩
  · rw [q2cost, q2cost, q2_full_0011, q2_sem_0011, hf, hs]
    simpa using q2_D_le_A lam
  · rw [q2cost, q2cost, q2_full_0011, q2_sem_0011, hf, hs]
    simpa using q2_D_le_B lam h0 h1
  · rw [q2cost, q2cost, q2_full_0011, q2_sem_0011, hf, hs]
    simpa using q2_D_le_C lam h1
  · rw [q2cost, q2cost, q2_full_0011, q2_sem_0011, hf, hs]
  · rw [q2cost, q2cost, q2_full_0011, q2_sem_0011, hf, hs]
    simpa using q2_D_le_E lam h1

/-- 中间区间 `[λ₁, λ₂]`：`0010/0111` 在规范代表元中最优。 -/
theorem q2_mid_canon (lam : ℝ) (h0 : 0 ≤ lam) (h1 : q2lam1 ≤ lam) (h2 : lam ≤ q2lam2)
    (k : Q2Canon) : q2cost lam enc0010 ≤ q2cost lam k.1 := by
  rcases q2_canon_classified k with ⟨hf, hs⟩ | ⟨hf, hs⟩ | ⟨hf, hs⟩ | ⟨hf, hs⟩ | ⟨hf, hs⟩
  · rw [q2cost, q2cost, q2_full_0010, q2_sem_0010, hf, hs]
    simpa using q2_C_le_A lam h0
  · rw [q2cost, q2cost, q2_full_0010, q2_sem_0010, hf, hs]
    simpa using q2_C_le_B lam h0 h2
  · rw [q2cost, q2cost, q2_full_0010, q2_sem_0010, hf, hs]
  · rw [q2cost, q2cost, q2_full_0010, q2_sem_0010, hf, hs]
    simpa using q2_C_le_D lam h1
  · rw [q2cost, q2cost, q2_full_0010, q2_sem_0010, hf, hs]
    simpa using q2_C_le_E lam h2

/-- 高区间 `[λ₂, ∞)`：`0101` 在规范代表元中最优。 -/
theorem q2_high_canon (lam : ℝ) (h0 : 0 ≤ lam) (h1 : q2lam2 ≤ lam) (k : Q2Canon) :
    q2cost lam enc0101 ≤ q2cost lam k.1 := by
  rcases q2_canon_classified k with ⟨hf, hs⟩ | ⟨hf, hs⟩ | ⟨hf, hs⟩ | ⟨hf, hs⟩ | ⟨hf, hs⟩
  · rw [q2cost, q2cost, q2_full_0101, q2_sem_0101, hf, hs]
    simpa using q2_E_le_A lam h0
  · rw [q2cost, q2cost, q2_full_0101, q2_sem_0101, hf, hs]
    simpa using q2_E_le_B lam h0
  · rw [q2cost, q2cost, q2_full_0101, q2_sem_0101, hf, hs]
    simpa using q2_E_le_C lam h1
  · rw [q2cost, q2cost, q2_full_0101, q2_sem_0101, hf, hs]
    simpa using q2_E_le_D lam h1
  · rw [q2cost, q2cost, q2_full_0101, q2_sem_0101, hf, hs]

/-- **Q2 低区间**：`0 ≤ λ ≤ λ₁` 时 `0011`（及翻灯等价的 `0110`）对所有编码器最优。 -/
theorem q2_low_optimal (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ q2lam1) (z : Q2Enc) :
    q2cost lam enc0011 ≤ q2cost lam z := by
  by_cases hz : z (false, false) = false
  · exact q2_low_canon lam h0 h1 ⟨z, hz⟩
  · have hf : q2flip z (false, false) = false := by simp [q2flip, hz]
    have hcan := q2_low_canon lam h0 h1 ⟨q2flip z, hf⟩
    rwa [q2_pair_cost] at hcan

/-- **Q2 中间区间**：`λ₁ ≤ λ ≤ λ₂` 时 `0010`（及 `0111`）最优。 -/
theorem q2_mid_optimal (lam : ℝ) (h0 : 0 ≤ lam) (h1 : q2lam1 ≤ lam) (h2 : lam ≤ q2lam2)
    (z : Q2Enc) : q2cost lam enc0010 ≤ q2cost lam z := by
  by_cases hz : z (false, false) = false
  · exact q2_mid_canon lam h0 h1 h2 ⟨z, hz⟩
  · have hf : q2flip z (false, false) = false := by simp [q2flip, hz]
    have hcan := q2_mid_canon lam h0 h1 h2 ⟨q2flip z, hf⟩
    rwa [q2_pair_cost] at hcan

/-- **Q2 高区间**：`λ ≥ λ₂` 时 `0101`（只报语义位）最优。 -/
theorem q2_high_optimal (lam : ℝ) (h0 : 0 ≤ lam) (h1 : q2lam2 ≤ lam) (z : Q2Enc) :
    q2cost lam enc0101 ≤ q2cost lam z := by
  by_cases hz : z (false, false) = false
  · exact q2_high_canon lam h0 h1 ⟨z, hz⟩
  · have hf : q2flip z (false, false) = false := by simp [q2flip, hz]
    have hcan := q2_high_canon lam h0 h1 ⟨q2flip z, hf⟩
    rwa [q2_pair_cost] at hcan

/-- 翻灯等价的两张表代价恒等（`0011 ↔ 0110`、`0010 ↔ 0111` 等）。 -/
theorem q2_pair_0011_0110 (lam : ℝ) : q2cost lam enc0110 = q2cost lam enc0011 := by
  rw [q2cost, q2cost, q2_full_0110, q2_sem_0110, q2_full_0011, q2_sem_0011]

theorem q2_pair_0010_0111 (lam : ℝ) : q2cost lam enc0111 = q2cost lam enc0010 := by
  rw [q2cost, q2cost, q2_full_0111, q2_sem_0111, q2_full_0010, q2_sem_0010]

/-- 端点 `λ₁` 处低/中两张表并列。 -/
theorem q2_tie_lam1 : q2cost q2lam1 enc0011 = q2cost q2lam1 enc0010 := by
  rw [q2cost, q2cost, q2_full_0011, q2_sem_0011, q2_full_0010, q2_sem_0010]
  have hd : q2h - q2b ≠ 0 := ne_of_gt q2_h_sub_b_pos
  have hkey : q2lam1 * (q2h - q2b) = q2a - q2h := by
    rw [q2lam1]
    field_simp
  nlinarith [hkey]

/-- 端点 `λ₂` 处中/高两张表并列。 -/
theorem q2_tie_lam2 : q2cost q2lam2 enc0010 = q2cost q2lam2 enc0101 := by
  rw [q2cost, q2cost, q2_full_0010, q2_sem_0010, q2_full_0101, q2_sem_0101]
  have hb : q2b ≠ 0 := ne_of_gt q2_b_pos
  have hkey : q2lam2 * q2b = 1 - q2a := by
    rw [q2lam2]
    field_simp
  nlinarith [hkey]


/-! ## 2. Q1：联合训练损失与语义投影的 KL 分解 -/

/-- 投影 `π_j` 下的分组概率：对完整概率头**求和**（不是把 logits 求和）。 -/
def pushFwd {Y : Type*} [Fintype Y] {J : Type*} (A : J → Type*)
    [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    (π : ∀ j, Y → A j) (w : Y → ℝ) (j : J) : A j → ℝ :=
  fun a => ∑ y, if π j y = a then w y else 0

/-- 离散 KL 散度 `D(P‖q) = ∑_i P_i log₂(P_i/q_i)`。 -/
def KL {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ := ∑ i, p i * Real.logb 2 (p i / q i)

/-- 联合训练损失 `ℓ(q,y) = -λ₀ log₂ q_y - ∑_j λ_j log₂ q_j(π_j y)`，`q_j` 是求和得到的推前。 -/
def jointLoss {Y : Type*} [Fintype Y] {J : Type*} [Fintype J] (A : J → Type*)
    [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    (π : ∀ j, Y → A j) (lam0 : ℝ) (lam : J → ℝ) (q : Y → ℝ) (y : Y) : ℝ :=
  -lam0 * Real.logb 2 (q y) - ∑ j, lam j * Real.logb 2 (pushFwd A π q j (π j y))

/-- 推前求和换序：`∑_a (π_#w)(a) f(a) = ∑_y w(y) f(π y)`。 -/
theorem pushFwd_sum {Y : Type*} [Fintype Y] {J : Type*} (A : J → Type*)
    [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    (π : ∀ j, Y → A j) (w : Y → ℝ) (j : J) (f : A j → ℝ) :
    ∑ a, pushFwd A π w j a * f a = ∑ y, w y * f (π j y) := by
  simp only [pushFwd, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  simp only [mul_ite, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

/-- 若某分组概率非零，则同一分组的参考分布概率也非零（纤维非空）。 -/
theorem pushFwd_pos_of_ne_zero {Y : Type*} [Fintype Y] {J : Type*} (A : J → Type*)
    [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    (π : ∀ j, Y → A j) (P q : Y → ℝ) (hq : ∀ y, 0 < q y) (j : J) (a : A j)
    (ha : pushFwd A π P j a ≠ 0) : 0 < pushFwd A π q j a := by
  have hex : ∃ y, π j y = a := by
    by_contra h
    apply ha
    simp only [pushFwd]
    refine Finset.sum_eq_zero (fun y _ => ?_)
    rw [if_neg]
    exact fun hy => h ⟨y, hy⟩
  obtain ⟨y0, hy0⟩ := hex
  have hle : q y0 ≤ pushFwd A π q j a := by
    have hsingle := Finset.single_le_sum
      (f := fun y => if π j y = a then q y else 0) (by
        intro y _
        split_ifs
        · exact le_of_lt (hq y)
        · exact le_refl 0) (Finset.mem_univ y0)
    simp only [pushFwd]
    simpa [hy0] using hsingle
  exact lt_of_lt_of_le (hq y0) hle

/-- 推前之间的 KL 展开成对分组概率的求和（用的还是同一张概率表）。 -/
theorem KL_pushFwd {Y : Type*} [Fintype Y] {J : Type*} (A : J → Type*)
    [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    (π : ∀ j, Y → A j) (P q : Y → ℝ) (hP : ∀ y, 0 < P y) (hq : ∀ y, 0 < q y) (j : J) :
    KL (pushFwd A π P j) (pushFwd A π q j) =
      ∑ y, P y * (Real.logb 2 (pushFwd A π P j (π j y)) -
        Real.logb 2 (pushFwd A π q j (π j y))) := by
  have h1 : (∑ y, P y * Real.logb 2 (pushFwd A π P j (π j y)))
      = ∑ a, pushFwd A π P j a * Real.logb 2 (pushFwd A π P j a) :=
    (pushFwd_sum A π P j (fun a => Real.logb 2 (pushFwd A π P j a))).symm
  have h2 : (∑ y, P y * Real.logb 2 (pushFwd A π q j (π j y)))
      = ∑ a, pushFwd A π P j a * Real.logb 2 (pushFwd A π q j a) :=
    (pushFwd_sum A π P j (fun a => Real.logb 2 (pushFwd A π q j a))).symm
  rw [KL]
  rw [show (∑ y, P y * (Real.logb 2 (pushFwd A π P j (π j y)) -
        Real.logb 2 (pushFwd A π q j (π j y))))
      = (∑ y, P y * Real.logb 2 (pushFwd A π P j (π j y))) -
        (∑ y, P y * Real.logb 2 (pushFwd A π q j (π j y))) by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    ring]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases ha : pushFwd A π P j a = 0
  · rw [ha]
    simp [Real.logb_zero]
  · have hPpos : 0 < pushFwd A π P j a :=
      lt_of_le_of_ne
        (Finset.sum_nonneg (fun y _ => by
          split_ifs
          · exact le_of_lt (hP y)
          · exact le_refl 0)) (Ne.symm ha)
    have hqpos : 0 < pushFwd A π q j a := pushFwd_pos_of_ne_zero A π P q hq j a ha
    rw [Real.logb_div (ne_of_gt hPpos) (ne_of_gt hqpos)]
    ring

/-- 整表项：`∑ P (log P - log q) = KL(P‖q)`。 -/
theorem KL_own {Y : Type*} [Fintype Y] (P q : Y → ℝ) (hP : ∀ y, 0 < P y)
    (hq : ∀ y, 0 < q y) :
    ∑ y, P y * (Real.logb 2 (P y) - Real.logb 2 (q y)) = KL P q := by
  rw [KL]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Real.logb_div (ne_of_gt (hP y)) (ne_of_gt (hq y))] <;> ring

/-- 投影项：`∑_y P_y ∑_j λ_j (log P_j(π_j y) - log q_j(π_j y)) = ∑_j λ_j KL(P_j‖q_j)`。 -/
theorem KL_proj {Y : Type*} [Fintype Y] {J : Type*} [Fintype J] (A : J → Type*)
    [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    (π : ∀ j, Y → A j) (lam : J → ℝ) (P q : Y → ℝ) (hP : ∀ y, 0 < P y)
    (hq : ∀ y, 0 < q y) :
    ∑ y, P y * (∑ j, lam j * (Real.logb 2 (pushFwd A π P j (π j y)) -
        Real.logb 2 (pushFwd A π q j (π j y)))) =
      ∑ j, lam j * KL (pushFwd A π P j) (pushFwd A π q j) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [KL_pushFwd A π P q hP hq j]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  ring

/-- **Q1：联合训练损失的 KL 分解**。有限标签；投影概率是**求和**（不是 logits 求和）。
期望超额风险 `E_P[ℓ(q,Y) - ℓ(P,Y)] = λ₀ D(P‖q) + ∑_j λ_j D(P_j‖q_j)`。 -/
theorem q1_kl_decomposition {Y : Type*} [Fintype Y] {J : Type*} [Fintype J]
    (A : J → Type*) [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    (π : ∀ j, Y → A j) (lam0 : ℝ) (lam : J → ℝ)
    (P q : Y → ℝ) (hP : ∀ y, 0 < P y) (hq : ∀ y, 0 < q y) :
    ∑ y, P y * (jointLoss A π lam0 lam q y - jointLoss A π lam0 lam P y) =
      lam0 * KL P q + ∑ j, lam j * KL (pushFwd A π P j) (pushFwd A π q j) := by
  have hexp : ∀ y, jointLoss A π lam0 lam q y - jointLoss A π lam0 lam P y =
      lam0 * (Real.logb 2 (P y) - Real.logb 2 (q y)) +
        ∑ j, lam j * (Real.logb 2 (pushFwd A π P j (π j y)) -
          Real.logb 2 (pushFwd A π q j (π j y))) := by
    intro y
    simp only [jointLoss]
    have hs : (∑ j, lam j * Real.logb 2 (pushFwd A π P j (π j y))) -
        (∑ j, lam j * Real.logb 2 (pushFwd A π q j (π j y))) =
        ∑ j, lam j * (Real.logb 2 (pushFwd A π P j (π j y)) -
          Real.logb 2 (pushFwd A π q j (π j y))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    linarith [hs]
  calc ∑ y, P y * (jointLoss A π lam0 lam q y - jointLoss A π lam0 lam P y)
      = (∑ y, P y * (lam0 * (Real.logb 2 (P y) - Real.logb 2 (q y)))) +
          ∑ y, P y * (∑ j, lam j * (Real.logb 2 (pushFwd A π P j (π j y)) -
            Real.logb 2 (pushFwd A π q j (π j y)))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [hexp y]
        ring
    _ = lam0 * KL P q + ∑ j, lam j * KL (pushFwd A π P j) (pushFwd A π q j) := by
        rw [KL_proj A π lam P q hP hq, ← KL_own P q hP hq, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun y _ => ?_)
        ring

/-! ## 3. Q3：只保留单点二元投影熵时的可恢复性（支撑 ≥3 唯一恢复；两点交换碰撞） -/
def q3key {n : ℕ} (p : Fin n → ℝ) (i : Fin n) : ℝ := min (p i) (1 - p i)

def q3two {n : ℕ} (a b : Fin n) (t : ℝ) : Fin n → ℝ :=
  fun i => if i = a then t else if i = b then 1 - t else 0

def Hpush {n : ℕ} {Z : Type*} [Fintype Z] [DecidableEq Z] (f : Fin n → Z) (p : Fin n → ℝ) : ℝ :=
  ∑ z, -(∑ i, if f i = z then p i else 0) * Real.logb 2 (∑ i, if f i = z then p i else 0)

theorem q3_value_cases {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (h : min a (1 - a) = min b (1 - b)) : b = a ∨ b = 1 - a := by
  have hma : min a (1 - a) = a ∨ min a (1 - a) = 1 - a := by
    by_cases hle : a ≤ 1 - a
    · left; exact min_eq_left hle
    · right; exact min_eq_right (le_of_not_ge hle)
  have hmb : min b (1 - b) = b ∨ min b (1 - b) = 1 - b := by
    by_cases hle : b ≤ 1 - b
    · left; exact min_eq_left hle
    · right; exact min_eq_right (le_of_not_ge hle)
  rcases hma with hma | hma <;> rcases hmb with hmb | hmb
  · left; linarith
  · right; linarith
  · right; linarith
  · left; linarith

theorem q3_two_point_collision {n : ℕ} {a b : Fin n} (hab : a ≠ b) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hne : t ≠ 1 / 2) :
    (∀ i, q3key (q3two a b t) i = q3key (q3two a b (1 - t)) i) ∧
      q3two a b t ≠ q3two a b (1 - t) := by
  refine ⟨?_, ?_⟩
  · intro i
    simp only [q3key, q3two]
    by_cases h1 : i = a
    · subst h1
      simp [q3two, min_comm]
    · by_cases h2 : i = b
      · subst h2
        simp [q3two, h1]
        exact min_comm _ _
      · simp [q3two, h1, h2]
  · intro h
    have h1 := congrFun h a
    simp only [q3two, if_pos rfl] at h1
    simp only [hab, ite_false] at h1
    simp at h1
    exact hne (by linarith)

-- uniqueness: full-support version first, as a probe
theorem q3_unique_of_three_support {n : ℕ} {p p' : Fin n → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hp'0 : ∀ i, 0 ≤ p' i) (hp'1 : ∑ i, p' i = 1)
    (hkey : ∀ i, min (p i) (1 - p i) = min (p' i) (1 - p' i))
    (hsupp : 3 ≤ (Finset.univ.filter (fun i => p i ≠ 0)).card) :
    p' = p := by
  have hp_le : ∀ i, p i ≤ 1 := fun i => by
    have h := Finset.single_le_sum (f := p) (fun j _ => hp0 j) (Finset.mem_univ i)
    rw [hp1] at h
    exact h
  have hp'_le : ∀ i, p' i ≤ 1 := fun i => by
    have h := Finset.single_le_sum (f := p') (fun j _ => hp'0 j) (Finset.mem_univ i)
    rw [hp'1] at h
    exact h
  set D : Finset (Fin n) := Finset.univ.filter (fun i => p' i ≠ p i) with hDdef
  have hDmem : ∀ i, i ∈ D ↔ p' i ≠ p i := by
    intro i
    rw [hDdef]
    simp
  by_cases hD0 : D = ∅
  · funext i
    by_contra hne
    have hmem : i ∈ D := (hDmem i).mpr hne
    rw [hD0] at hmem
    simpa using hmem
  · exfalso
    have hflip : ∀ i ∈ D, p' i = 1 - p i := by
      intro i hi
      rcases q3_value_cases (hp0 i) (hp_le i) (hp'0 i) (hp'_le i) (hkey i) with h | h
      · exact absurd h ((hDmem i).mp hi)
      · exact h
    have hsum0 : ∑ i ∈ D, (p' i - p i) = 0 := by
      have hsub : ∑ i ∈ D, (p' i - p i) = ∑ i, (p' i - p i) := by
        refine Finset.sum_subset (Finset.subset_univ D) (fun i _ hi => ?_)
        have h1 : ¬ (p' i ≠ p i) := by
          intro hne
          exact hi ((hDmem i).mpr hne)
        rw [not_not] at h1
        rw [h1]
        ring
      rw [hsub, Finset.sum_sub_distrib, hp'1, hp1]
      ring
    have hcard : (D.card : ℝ) = 2 * ∑ i ∈ D, p i := by
      have h1 : ∑ i ∈ D, (1 - 2 * p i) = 0 := by
        rw [← hsum0]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [hflip i hi]
        ring
      have h2 : ∑ i ∈ D, (1 - 2 * p i) = (D.card : ℝ) - 2 * ∑ i ∈ D, p i := by
        rw [Finset.sum_sub_distrib]
        congr 1
        · simp
        · rw [← Finset.mul_sum]
      linarith
    have hs_le : ∑ i ∈ D, p i ≤ 1 := by
      have h := Finset.sum_le_sum_of_subset_of_nonneg (s := D) (t := Finset.univ)
        (Finset.subset_univ D) (fun i _ _ => hp0 i)
      rw [hp1] at h
      exact h
    have hcard_le : D.card ≤ 2 := by
      have h2 : (D.card : ℝ) ≤ 2 := by
        rw [hcard]
        linarith
      exact_mod_cast h2
    have hcards : D.card = 0 ∨ D.card = 1 ∨ D.card = 2 := by omega
    rcases hcards with hc | hc | hc
    · exact hD0 (Finset.card_eq_zero.mp hc)
    · obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hc
      have hsp : ∑ i ∈ D, p i = p i0 := by
        rw [hi0]
        simp
      have hhalf : p i0 = 1 / 2 := by
        rw [hc, hsp] at hcard
        norm_num at hcard
        linarith
      have hmem : i0 ∈ D := by rw [hi0]; simp
      have hne := (hDmem i0).mp hmem
      rw [hflip i0 hmem, hhalf] at hne
      norm_num at hne
    · have hsD : ∑ i ∈ D, p i = 1 := by
        rw [hc] at hcard
        norm_num at hcard
        linarith
      have hcomp : ∑ i ∈ Finset.univ \ D, p i = 0 := by
        have hsplit := Finset.sum_sdiff (Finset.subset_univ D) (f := p)
        rw [hsD, hp1] at hsplit
        linarith
      have hvanish : ∀ i ∉ D, p i = 0 := by
        intro i hi
        have hnn : ∀ j ∈ Finset.univ \ D, 0 ≤ p j := by
          intro j _
          exact hp0 j
        have hle := Finset.single_le_sum (f := p) hnn
          (s := Finset.univ \ D) (by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, ?_⟩
            exact hi)
        rw [hcomp] at hle
        exact le_antisymm hle (hp0 i)
      have hsupp' : (Finset.univ.filter (fun i => p i ≠ 0)).card ≤ D.card := by
        refine Finset.card_le_card (fun i hi => ?_)
        rw [Finset.mem_filter] at hi
        by_contra hmem
        exact hi.2 (hvanish i hmem)
      rw [hc] at hsupp'
      omega



/-- 两点分布的推前熵只依赖于两个质量（与标签无关）：`H(f_#p) = (f a = f b ? 0 : h₂ t)`。 -/
theorem Hpush_two_point {n : ℕ} {a b : Fin n} (hab : a ≠ b) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) {Z : Type*} [Fintype Z] [DecidableEq Z] (f : Fin n → Z) :
    Hpush f (q3two a b t) = if f a = f b then 0 else h2 t := by
  have hg : ∀ z : Z, (∑ i, if f i = z then q3two a b t i else 0)
      = (if f a = z then t else 0) + (if f b = z then 1 - t else 0) := by
    intro z
    have hsub : (∑ i ∈ ({a, b} : Finset (Fin n)),
          (if f i = z then q3two a b t i else 0))
        = ∑ i, (if f i = z then q3two a b t i else 0) := by
      refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
      have hia : i ≠ a := by intro h; exact hi (by rw [h]; simp)
      have hib : i ≠ b := by intro h; exact hi (by rw [h]; simp)
      simp [q3two, hia, hib]
    rw [← hsub, Finset.sum_pair hab]
    simp [q3two, Ne.symm hab]
  unfold Hpush
  by_cases hfab : f a = f b
  · have hg1 : ∀ z : Z, (∑ i, if f i = z then q3two a b t i else 0)
        = if f a = z then 1 else 0 := by
      intro z
      rw [hg z]
      by_cases h1 : f a = z
      · have h2 : f b = z := hfab.symm.trans h1
        rw [if_pos h1, if_pos h2, if_pos h1]
        ring
      · have h2 : f b ≠ z := fun h => h1 (hfab.trans h)
        simp only [if_neg h1, if_neg h2]
        ring
    simp only [hg1, if_pos hfab]
    rw [Finset.sum_eq_single (f a)]
    · simp
    · intro z _ hz
      rw [if_neg (fun h => hz h.symm)]
      simp [Real.logb_zero]
    · intro h
      exact absurd (Finset.mem_univ (f a)) h
  · have hrest : ∀ z : Z, z ≠ f a → z ≠ f b →
        (∑ i, if f i = z then q3two a b t i else 0) = 0 := by
      intro z h1 h2
      rw [hg z, if_neg (fun h => h1 h.symm), if_neg (fun h => h2 h.symm)]
      ring
    have hsub2 : (∑ z ∈ ({f a, f b} : Finset Z),
          -(∑ i, if f i = z then q3two a b t i else 0) *
            Real.logb 2 (∑ i, if f i = z then q3two a b t i else 0))
        = ∑ z, -(∑ i, if f i = z then q3two a b t i else 0) *
            Real.logb 2 (∑ i, if f i = z then q3two a b t i else 0) := by
      refine Finset.sum_subset (Finset.subset_univ _) (fun z _ hz => ?_)
      have h1 : z ≠ f a := by intro h; exact hz (by rw [h]; simp)
      have h2 : z ≠ f b := by intro h; exact hz (by rw [h]; simp)
      rw [hrest z h1 h2]
      simp
    rw [← hsub2, Finset.sum_pair hfab, if_neg hfab]
    have hga : (∑ i, if f i = f a then q3two a b t i else 0) = t := by
      rw [hg (f a), if_pos rfl, if_neg (Ne.symm hfab)]
      ring
    have hgb : (∑ i, if f i = f b then q3two a b t i else 0) = 1 - t := by
      rw [hg (f b), if_neg hfab, if_pos rfl]
      ring
    rw [hga, hgb]
    unfold h2
    ring

/-- **Q3 碰撞见证（完整版）**：两点不等概率交换权重，单点熵键相同、分布不同、
**任意**确定性投影的推前熵相同。 -/
theorem q3_two_point_collision_full {n : ℕ} {a b : Fin n} (hab : a ≠ b) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hne : t ≠ 1 / 2) :
    (∀ i, q3key (q3two a b t) i = q3key (q3two a b (1 - t)) i) ∧
      q3two a b t ≠ q3two a b (1 - t) ∧
      ∀ (Z : Type*) [Fintype Z] [DecidableEq Z] (f : Fin n → Z),
        Hpush f (q3two a b t) = Hpush f (q3two a b (1 - t)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp only [q3key, q3two]
    by_cases h1 : i = a
    · subst h1
      simp [min_comm]
    · by_cases h2 : i = b
      · subst h2
        simp [h1]
        exact min_comm _ _
      · simp [h1, h2]
  · intro h
    have h1 := congrFun h a
    simp only [q3two, if_pos rfl] at h1
    simp only [hab, ite_false] at h1
    simp at h1
    exact hne (by linarith)
  · intro Z _ _ f
    have h1' : 0 ≤ 1 - t := by linarith
    have h2' : 1 - t ≤ 1 := by linarith
    rw [Hpush_two_point hab ht0 ht1 f, Hpush_two_point hab h1' h2' f]
    by_cases hfab : f a = f b
    · rw [if_pos hfab, if_pos hfab]
    · rw [if_neg hfab, if_neg hfab]
      exact (h2_one_sub t).symm

end

end MathlibEnv.V6
