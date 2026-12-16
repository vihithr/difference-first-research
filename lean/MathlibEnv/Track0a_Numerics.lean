/-
# MathlibEnv.Track0a_Numerics

Track 0（认知直觉理解包）的 U1 / U2 / U4 机检：
* U1：10 次抛硬币（9 正 1 反）的对数证据累加、精确整数不等式 `9^9 > 5^10`
  与 KL 方向非对称（`9^7 < 5^10`）。
* U2：倾斜分布降低平均熵（`H(P) < H(U) = 2`），但抬高稀有事件单次惊讶度
  （`-log₂P(1) = log₂30 > 2`）。
* U4：信息论四大安全护栏（确定性粗粒化不增熵及等号刻画、联合熵
  `max(HX,HY) ≤ H(X,Y) ≤ HX+HY`、互信息的非负/对称/上界）。

全部证明仅使用 `propext` / `Classical.choice` / `Quot.sound`。
-/
import MathlibEnv.Common

open Finset
open scoped BigOperators
open Classical
open MathlibEnv

namespace MathlibEnv.Track0a

/-! ## 0. 两个基础对数恒等式（bit 单位） -/

theorem logb_two_four : Real.logb 2 (4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)]
  norm_num

theorem logb_two_quarter : Real.logb 2 (1 / 4 : ℝ) = -2 := by
  rw [show (1 : ℝ) / 4 = (4 : ℝ)⁻¹ by norm_num, Real.logb_inv]
  linarith [logb_two_four]

/-! ## 1. U1：抛硬币对数证据累加与 KL 方向非对称

公平币 `P1 = (1/2, 1/2)`、偏币 `P2 = (9/10, 1/10)`（`true = H`, `false = T`）。 -/

/-- 公平币：`P1 true = P1 false = 1/2`。 -/
noncomputable def P1 : Bool → ℝ := fun _ => 1 / 2

/-- 偏币：`P2 true = 9/10`，`P2 false = 1/10`。 -/
noncomputable def P2 : Bool → ℝ
  | true => 9 / 10
  | false => 1 / 10

theorem P1_isPMF : IsPMF P1 := by
  constructor
  · intro b; unfold P1; norm_num
  · unfold P1
    rw [Fintype.sum_bool]
    norm_num

theorem P2_isPMF : IsPMF P2 := by
  constructor
  · intro b; cases b <;> norm_num [P2]
  · rw [Fintype.sum_bool]
    norm_num [P2]

/-- 精确整数不等式 `9^9 > 5^10`（机检）。 -/
theorem u1_int_pow_nine_gt : (9 : ℝ) ^ 9 > 5 ^ 10 := by norm_num

/-- 精确整数不等式 `9^7 < 5^10`（KL 非对称的数值内核）。 -/
theorem u1_int_pow_seven_lt : (9 : ℝ) ^ 7 < 5 ^ 10 := by norm_num

/-- **U1.1（证据累加）**：10 次独立观测「9 正 1 反」的对数似然比
精确等于单次对数比之和。 -/
theorem u1_loglik_ratio_eq :
    Real.logb 2 (P2 true ^ 9 * P2 false / (P1 true ^ 9 * P1 false)) =
      9 * Real.logb 2 (P2 true / P1 true) + Real.logb 2 (P2 false / P1 false) := by
  have h : P2 true ^ 9 * P2 false / (P1 true ^ 9 * P1 false)
      = (9 / 10 : ℝ) ^ 9 * (1 / 10) / ((1 / 2 : ℝ) ^ 9 * (1 / 2)) := by
    rw [show P2 true = 9 / 10 from rfl, show P2 false = 1 / 10 from rfl,
      show P1 true = 1 / 2 from rfl, show P1 false = 1 / 2 from rfl]
  have h2 : P2 true / P1 true = (9 / 5 : ℝ) := by
    rw [show P2 true = 9 / 10 from rfl, show P1 true = 1 / 2 from rfl]
    norm_num
  have h3 : P2 false / P1 false = (1 / 5 : ℝ) := by
    rw [show P2 false = 1 / 10 from rfl, show P1 false = 1 / 2 from rfl]
    norm_num
  rw [h, h2, h3]
  have key : (9 / 10 : ℝ) ^ 9 * (1 / 10) / ((1 / 2 : ℝ) ^ 9 * (1 / 2))
      = (9 / 5) ^ 9 * (1 / 5) := by
    field_simp
    ring
  rw [key]
  have ha : (9 / 5 : ℝ) ≠ 0 := by norm_num
  have hb : (1 / 5 : ℝ) ≠ 0 := by norm_num
  rw [Real.logb_mul (pow_ne_zero 9 ha) hb, Real.logb_pow]
  push_cast
  ring

/-- **U1.1（精确值）**：上述对数似然比恰为 `log₂(9^9 / 5^10)`。 -/
theorem u1_loglik_value :
    Real.logb 2 (P2 true ^ 9 * P2 false / (P1 true ^ 9 * P1 false))
      = Real.logb 2 ((9 : ℝ) ^ 9 / 5 ^ 10) := by
  have h : P2 true ^ 9 * P2 false / (P1 true ^ 9 * P1 false)
      = (9 / 10 : ℝ) ^ 9 * (1 / 10) / ((1 / 2 : ℝ) ^ 9 * (1 / 2)) := by
    rw [show P2 true = 9 / 10 from rfl, show P2 false = 1 / 10 from rfl,
      show P1 true = 1 / 2 from rfl, show P1 false = 1 / 2 from rfl]
  rw [h]
  have key : (9 / 10 : ℝ) ^ 9 * (1 / 10) / ((1 / 2 : ℝ) ^ 9 * (1 / 2))
      = (9 : ℝ) ^ 9 / 5 ^ 10 := by
    field_simp
    ring
  rw [key]

/-- **U1.1（正性）**：观测到「9 正 1 反」时对数证据 > 0，线性累加支持偏币。 -/
theorem u1_loglik_ratio_pos :
    0 < Real.logb 2 (P2 true ^ 9 * P2 false / (P1 true ^ 9 * P1 false)) := by
  rw [u1_loglik_value]
  refine Real.logb_pos (by norm_num) ?_
  have := u1_int_pow_nine_gt
  have hpos : (0 : ℝ) < 5 ^ 10 := by positivity
  rw [lt_div_iff₀ hpos]
  linarith

/-- **U1.2（KL 严格非对称）**：`D(P2 ‖ P1) < D(P1 ‖ P2)`，由 `9^7 < 5^10` 推出。 -/
theorem u1_kl_asymmetry : klDiv P2 P1 < klDiv P1 P2 := by
  have h1 : klDiv P2 P1 = (9 / 10 : ℝ) * Real.logb 2 ((9 : ℝ) / 5)
      + (1 / 10 : ℝ) * Real.logb 2 ((1 : ℝ) / 5) := by
    unfold klDiv
    rw [Fintype.sum_bool]
    rw [show P2 true = 9 / 10 from rfl, show P2 false = 1 / 10 from rfl,
      show P1 true = 1 / 2 from rfl, show P1 false = 1 / 2 from rfl]
    norm_num
  have h2 : klDiv P1 P2 = (1 / 2 : ℝ) * Real.logb 2 ((5 : ℝ) / 9)
      + (1 / 2 : ℝ) * Real.logb 2 ((5 : ℝ)) := by
    unfold klDiv
    rw [Fintype.sum_bool]
    rw [show P2 true = 9 / 10 from rfl, show P2 false = 1 / 10 from rfl,
      show P1 true = 1 / 2 from rfl, show P1 false = 1 / 2 from rfl]
    norm_num
  have hA : Real.logb 2 ((9 : ℝ) / 5) = Real.logb 2 9 - Real.logb 2 5 := by
    rw [Real.logb_div (by norm_num) (by norm_num)]
  have hB : Real.logb 2 ((1 : ℝ) / 5) = - Real.logb 2 5 := by
    rw [show (1 : ℝ) / 5 = (5 : ℝ)⁻¹ by norm_num, Real.logb_inv]
  have hC : Real.logb 2 ((5 : ℝ) / 9) = Real.logb 2 5 - Real.logb 2 9 := by
    rw [Real.logb_div (by norm_num) (by norm_num)]
  rw [h1, h2, hA, hB, hC]
  have hlog : (7 : ℝ) * Real.logb 2 9 < 10 * Real.logb 2 5 := by
    have h := Real.logb_lt_logb (b := 2) (by norm_num)
      (by positivity : (0 : ℝ) < 9 ^ 7) u1_int_pow_seven_lt
    rwa [Real.logb_pow, Real.logb_pow] at h
  linarith

/-! ## 2. U2：平均熵降低 ≠ 逐点惊讶度降低

在 `Fin 4` 上：均匀 `U = (1/4,1/4,1/4,1/4)`；倾斜 `P = (9/10,1/30,1/30,1/30)`。 -/

/-- `Fin 4` 上均匀分布。 -/
noncomputable def U : Fin 4 → ℝ := fun _ => 1 / 4

/-- `Fin 4` 上倾斜分布 `(9/10, 1/30, 1/30, 1/30)`。 -/
noncomputable def P : Fin 4 → ℝ := fun i => if i = 0 then 9 / 10 else 1 / 30

theorem U_isPMF : IsPMF U := by
  constructor
  · intro i; unfold U; norm_num
  · unfold U
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num

theorem P_isPMF : IsPMF P := by
  constructor
  · intro i; unfold P; split_ifs <;> norm_num
  · unfold P
    rw [Fin.sum_univ_four]
    norm_num

/-- 均匀分布的平均熵恰为 2 bit。 -/
theorem u2_entropy_unif : entropy U = 2 := by
  unfold entropy U
  rw [Fin.sum_univ_four]
  rw [show Real.logb 2 ((fun _ : Fin 4 => (1 : ℝ) / 4) 0) = -2 from by
    simpa using logb_two_quarter]
  norm_num

/-- 交叉熵 `H(P, U) = 2`（因为 `U` 处处是 `1/4`）。 -/
theorem u2_crossEntropy_eq : crossEntropy P U = 2 := by
  have hq : ∀ i, Real.logb 2 (U i) = -2 := by
    intro i
    have hi : U i = (4 : ℝ)⁻¹ := by unfold U; norm_num
    rw [hi, Real.logb_inv]
    linarith [logb_two_four]
  unfold crossEntropy
  rw [Finset.sum_congr rfl (fun i _ => by rw [hq i])]
  rw [← Finset.sum_mul]
  rw [P_isPMF.sum_eq_one]
  norm_num

/-- **U2.1（平均层）**：倾斜分布的平均熵严格小于均匀分布的 2 bit。 -/
theorem u2_entropy_lt : entropy P < entropy U := by
  have hqpos : ∀ i, P i ≠ 0 → 0 < U i := by
    intro i _
    unfold U
    norm_num
  have hdecomp : crossEntropy P U = entropy P + klDiv P U :=
    crossEntropy_eq_entropy_add_kl P U hqpos
  have hkl : 0 ≤ klDiv P U := klDiv_nonneg P U P_isPMF U_isPMF hqpos
  have hklne : klDiv P U ≠ 0 := by
    intro hzero
    have heq := (klDiv_eq_zero_iff P U P_isPMF U_isPMF hqpos).mp hzero
    have h0 : P (0 : Fin 4) = U (0 : Fin 4) := heq 0 (by unfold P; norm_num)
    unfold P U at h0
    norm_num at h0
  have hklpos : 0 < klDiv P U := lt_of_le_of_ne hkl (Ne.symm hklne)
  have hce := u2_crossEntropy_eq
  rw [u2_entropy_unif]
  linarith

/-- **U2.1（合并陈述）**：`H(P) < H(U)` 且 `H(U) = 2`。 -/
theorem u2_avg_layer : entropy P < entropy U ∧ entropy U = 2 :=
  ⟨u2_entropy_lt, u2_entropy_unif⟩

/-- **U2.2（单点层）**：稀有状态上的惊讶度反而更高：
`-log₂P(1) = log₂30 > 2 = -log₂U(1)`。 -/
theorem u2_point_layer :
    - Real.logb 2 (P 1) = Real.logb 2 30 ∧ (2 : ℝ) < Real.logb 2 30 := by
  have hP1 : P (1 : Fin 4) = 1 / 30 := by unfold P; norm_num
  constructor
  · rw [hP1, show (1 : ℝ) / 30 = (30 : ℝ)⁻¹ by norm_num, Real.logb_inv]
    ring
  · have hlt : Real.logb 2 (4 : ℝ) < Real.logb 2 30 :=
      Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
    rw [logb_two_four] at hlt
    exact hlt

/-! ## 3. U4：信息论四大安全护栏（确定性粗粒化 / 联合熵 / 互信息）

核心引擎：Common 的次概率 Gibbs 不等式 `klDiv_subprob_nonneg`。粗粒化与联合熵
上下界都归约到「纤维内对数比求和 ≤ 0」（身份 `∑ₓ Pₓ log₂(Pₓ/(f_*P)(f x))
= H(f_*P) - H(P)`），等号刻画再用纤维版严格性；联合熵上界用乘积分布
`P_X ⊗ P_Y` 的交叉熵 = `H(X) + H(Y)`。 -/

section Coarsening
variable {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq γ]

omit [Fintype γ] in
theorem le_pushforward_self (P : α → ℝ) (hP0 : ∀ x, 0 ≤ P x) (f : α → γ) (x : α) :
    P x ≤ pushforward P f (f x) := by
  unfold pushforward
  have hmain : (if f x = f x then P x else 0)
      ≤ ∑ z, if f z = f x then P z else 0 :=
    Finset.single_le_sum (f := fun z => if f z = f x then P z else 0)
      (fun z _ => by split_ifs with hz <;> [exact hP0 z; exact le_refl 0])
      (Finset.mem_univ x)
  simpa using hmain
omit [Fintype γ] in
theorem pushforward_eq_sum_fiber (P : α → ℝ) (f : α → γ) (y : γ) :
    pushforward P f y = ∑ i : {x : α // f x = y}, P i := by
  unfold pushforward
  have h : (∑ x, if f x = y then P x else 0)
      = ∑ x ∈ (Finset.univ.filter (fun x => f x = y)), P x := by
    rw [Finset.sum_filter]
  rw [h]
  exact Finset.sum_subtype (Finset.univ.filter (fun x => f x = y)) (fun x => by simp) P

theorem sum_mul_comp (P : α → ℝ) (f : α → γ) (h : γ → ℝ) :
    ∑ x, P x * h (f x) = ∑ y, pushforward P f y * h y := by
  rw [← Fintype.sum_fiberwise f (fun x => P x * h (f x))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [pushforward_eq_sum_fiber, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [i.2]

end Coarsening

section FiberIneq
variable {ι : Type*} [Fintype ι]

theorem sum_mul_logb_div_sum_nonpos (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∑ i, a i * Real.logb 2 (a i / ∑ j, a j) ≤ 0 := by
  set S := ∑ j, a j with hS
  have hSnonneg : (0 : ℝ) ≤ S := Finset.sum_nonneg (fun j _ => ha j)
  rcases eq_or_lt_of_le hSnonneg with h0 | hpos
  · have hsum0 : ∑ i, a i = 0 := h0.symm
    have hzero : ∀ i, a i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => ha j)).mp hsum0 i (Finset.mem_univ i)
    have hterm : ∀ i, a i * Real.logb 2 (a i / S) = 0 := by
      intro i
      have hS0 : S = 0 := h0.symm
      rw [hzero i, hS0]
      simp
    rw [Finset.sum_eq_zero (fun i _ => hterm i)]
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hterm : ∀ i, a i * Real.logb 2 (a i / S) ≤ (a i * (a i / S - 1)) / Real.log 2 := by
      intro i
      rcases eq_or_lt_of_le (ha i) with h0 | hposi
      · rw [← h0]
        simp
      · have hlog : Real.log (a i / S) ≤ a i / S - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hposi hpos)
        have hmul : a i * Real.log (a i / S) ≤ a i * (a i / S - 1) :=
          mul_le_mul_of_nonneg_left hlog (le_of_lt hposi)
        have hconv : a i * Real.logb 2 (a i / S) = a i * Real.log (a i / S) / Real.log 2 := by
          unfold Real.logb
          ring
        rw [hconv]
        exact div_le_div_of_nonneg_right hmul hlog2.le
    have hsq : ∑ i, a i * a i ≤ S * S := by
      have h1 : ∀ i, a i * a i ≤ a i * S := fun i =>
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := a) (fun j _ => ha j) (Finset.mem_univ i)) (ha i)
      calc ∑ i, a i * a i ≤ ∑ i, a i * S := Finset.sum_le_sum (fun i _ => h1 i)
        _ = S * S := by
          rw [← Finset.sum_mul, ← hS]
    have hnum : ∑ i, a i * (a i / S - 1) = (∑ i, a i * a i) / S - S := by
      have h1 : ∀ i, a i * (a i / S - 1) = a i * a i / S - a i := by
        intro i
        field_simp
      rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_sub_distrib, Finset.sum_div,
        ← hS]
    have hU : ∑ i, (a i * (a i / S - 1)) / Real.log 2 ≤ 0 := by
      rw [← Finset.sum_div, hnum]
      apply div_nonpos_of_nonpos_of_nonneg _ hlog2.le
      have hSle : (∑ i, a i * a i) / S ≤ S := by
        rw [div_le_iff₀ hpos]
        linarith
      linarith
    have hsum_le : ∑ i, a i * Real.logb 2 (a i / S)
        ≤ ∑ i, (a i * (a i / S - 1)) / Real.log 2 :=
      Finset.sum_le_sum (fun i _ => hterm i)
    linarith

/-- 纤维内对数比求和为零的刻画：恰好在纤维的支撑上「没有两个非零元」。 -/
theorem sum_mul_logb_div_sum_eq_zero_iff (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∑ i, a i * Real.logb 2 (a i / ∑ j, a j) = 0 ↔
      ∀ i j, a i ≠ 0 → a j ≠ 0 → i = j := by
  set S := ∑ j, a j with hS
  have hSnonneg : (0 : ℝ) ≤ S := Finset.sum_nonneg (fun j _ => ha j)
  rcases eq_or_lt_of_le hSnonneg with h0 | hpos
  · have hsum0 : ∑ i, a i = 0 := h0.symm
    have hzero : ∀ i, a i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => ha j)).mp hsum0 i (Finset.mem_univ i)
    have hzeroL : ∑ i, a i * Real.logb 2 (a i / S) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hS0 : S = 0 := h0.symm
      rw [hzero i, hS0]
      simp
    constructor
    · intro _ i j hi _; exact absurd (hzero i) hi
    · intro _; exact hzeroL
  · have hle := sum_mul_logb_div_sum_nonpos a ha
    -- 记录精细上界
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hterm : ∀ i, a i * Real.logb 2 (a i / S) ≤ (a i * (a i / S - 1)) / Real.log 2 := by
      intro i
      rcases eq_or_lt_of_le (ha i) with h0' | hposi
      · rw [← h0']
        simp
      · have hlog : Real.log (a i / S) ≤ a i / S - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hposi hpos)
        have hmul : a i * Real.log (a i / S) ≤ a i * (a i / S - 1) :=
          mul_le_mul_of_nonneg_left hlog (le_of_lt hposi)
        have hconv : a i * Real.logb 2 (a i / S) = a i * Real.log (a i / S) / Real.log 2 := by
          unfold Real.logb
          ring
        rw [hconv]
        exact div_le_div_of_nonneg_right hmul hlog2.le
    have hnum : ∑ i, a i * (a i / S - 1) = (∑ i, a i * a i) / S - S := by
      have h1 : ∀ i, a i * (a i / S - 1) = a i * a i / S - a i := by
        intro i
        field_simp
      rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_sub_distrib, Finset.sum_div,
        ← hS]
    have hsq : ∑ i, a i * a i ≤ S * S := by
      have h1 : ∀ i, a i * a i ≤ a i * S := fun i =>
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := a) (fun j _ => ha j) (Finset.mem_univ i)) (ha i)
      calc ∑ i, a i * a i ≤ ∑ i, a i * S := Finset.sum_le_sum (fun i _ => h1 i)
        _ = S * S := by
          rw [← Finset.sum_mul, ← hS]
    constructor
    · intro hz i j hi hj
      have hsum_le : ∑ k, a k * Real.logb 2 (a k / S)
          ≤ ∑ k, (a k * (a k / S - 1)) / Real.log 2 :=
        Finset.sum_le_sum (fun k _ => hterm k)
      have hUle : ∑ k, (a k * (a k / S - 1)) / Real.log 2 ≤ 0 := by
        rw [← Finset.sum_div, hnum]
        apply div_nonpos_of_nonpos_of_nonneg _ hlog2.le
        have hSle : (∑ k, a k * a k) / S ≤ S := by
          rw [div_le_iff₀ hpos]
          linarith
        linarith
      -- 从上界得到 ∑ a² = S²
      have hU0' : ∑ k, (a k * (a k / S - 1)) / Real.log 2 = 0 := by
        refine le_antisymm hUle ?_
        exact le_trans (le_of_eq hz.symm) hsum_le
      have hnum0 : ∑ k, a k * (a k / S - 1) = 0 := by
        have h2 : (∑ k, a k * (a k / S - 1)) / Real.log 2 = 0 := by
          rwa [← Finset.sum_div] at hU0'
        exact (div_eq_zero_iff.mp h2).resolve_right (ne_of_gt hlog2)
      have hsqeq : ∑ k, a k * a k = S * S := by
        rw [hnum] at hnum0
        rw [sub_eq_zero] at hnum0
        rw [div_eq_iff (ne_of_gt hpos)] at hnum0
        linarith
      -- 每个 a k * (S - a k) = 0
      have hprod : ∑ k, a k * (S - a k) = 0 := by
        have h1 : ∀ k, a k * (S - a k) = a k * S - a k * a k := by intro k; ring
        rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_sub_distrib, ← Finset.sum_mul, ← hS,
          hsqeq]
        ring
      have hnn : ∀ k, 0 ≤ a k * (S - a k) := fun k =>
        mul_nonneg (ha k) (by
          have := Finset.single_le_sum (f := a) (fun j _ => ha j) (Finset.mem_univ k)
          linarith)
      have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hnn k)).mp hprod
      -- a i = S 且 a j = S，与 S = ∑ a 矛盾（除非 i = j）
      have hiS : a i = S := by
        have := hk i (Finset.mem_univ i)
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hi
        · linarith
      by_contra hne
      have hjS : a j = S := by
        have := hk j (Finset.mem_univ j)
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hj
        · linarith
      -- S ≥ a i + a j = 2S
      have hsplit : S = a i + ∑ k ∈ Finset.univ.erase i, a k := by
        rw [hS]
        exact (Finset.add_sum_erase _ a (Finset.mem_univ i)).symm
      have hge : a j ≤ ∑ k ∈ Finset.univ.erase i, a k :=
        Finset.single_le_sum (fun k _ => ha k)
          (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩)
      rw [hiS] at hsplit
      rw [hjS] at hge
      linarith
    · intro hinj
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : a k = 0
      · rw [hk]; simp
      · have hSval : S = a k := by
          rw [hS]
          exact Finset.sum_eq_single k (fun b _ hb => by
            by_contra hbn
            exact hb (hinj b k hbn hk)) (fun h => absurd (Finset.mem_univ k) h)
        rw [hSval, div_self hk, Real.logb_one, mul_zero]

end FiberIneq

section CoarseningMain
variable {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq γ]

/-- 核心恒等式：`∑ₓ Pₓ log₂(Pₓ / (f_*P)(f x)) = H(f_*P) - H(P)`。 -/
theorem sum_mul_logb_div_pushforward_eq (P : α → ℝ) (f : α → γ) (hP : IsPMF P) :
    ∑ x, P x * Real.logb 2 (P x / pushforward P f (f x))
      = entropy (pushforward P f) - entropy P := by
  have hterm : ∀ x, P x * Real.logb 2 (P x / pushforward P f (f x))
      = P x * Real.logb 2 (P x) - P x * Real.logb 2 (pushforward P f (f x)) := by
    intro x
    rcases eq_or_lt_of_le (hP.nonneg x) with h0 | hpos
    · rw [← h0]
      simp
    · have hQ : 0 < pushforward P f (f x) :=
        lt_of_lt_of_le hpos (le_pushforward_self P hP.nonneg f x)
      rw [Real.logb_div (ne_of_gt hpos) (ne_of_gt hQ), mul_sub]
  calc ∑ x, P x * Real.logb 2 (P x / pushforward P f (f x))
      = ∑ x, (P x * Real.logb 2 (P x)
          - P x * Real.logb 2 (pushforward P f (f x))) :=
        Finset.sum_congr rfl fun x _ => hterm x
    _ = -entropy P - (-entropy (pushforward P f)) := by
        rw [Finset.sum_sub_distrib,
          sum_mul_comp P f (fun y => Real.logb 2 (pushforward P f y))]
        unfold entropy
        ring
    _ = entropy (pushforward P f) - entropy P := by ring

/-- 按纤维 `f⁻¹(y)` 重排求和。 -/
theorem sum_fiber_logb_ratio_eq (P : α → ℝ) (f : α → γ) :
    (∑ y, ∑ i : {x : α // f x = y}, P i * Real.logb 2 (P i / pushforward P f y))
      = ∑ x, P x * Real.logb 2 (P x / pushforward P f (f x)) := by
  rw [← Fintype.sum_fiberwise f (fun x => P x * Real.logb 2 (P x / pushforward P f (f x)))]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [i.2]

omit [Fintype γ] in
/-- 每个纤维内的对数比求和 ≤ 0。 -/
theorem fiber_sum_nonpos (P : α → ℝ) (f : α → γ) (hP : IsPMF P) (y : γ) :
    (∑ i : {x : α // f x = y}, P i * Real.logb 2 (P i / pushforward P f y)) ≤ 0 := by
  have h := sum_mul_logb_div_sum_nonpos (a := fun i : {x : α // f x = y} => P i)
    (fun i => hP.nonneg i)
  rwa [← pushforward_eq_sum_fiber P f y] at h

/-- **确定性粗粒化不增熵**：`H(f_*P) ≤ H(P)`。 -/
theorem entropy_pushforward_le (P : α → ℝ) (f : α → γ) (hP : IsPMF P) :
    entropy (pushforward P f) ≤ entropy P := by
  have hid := sum_mul_logb_div_pushforward_eq P f hP
  have hdec := sum_fiber_logb_ratio_eq P f
  have hle : (∑ y, ∑ i : {x : α // f x = y}, P i * Real.logb 2 (P i / pushforward P f y))
      ≤ 0 := Finset.sum_nonpos (fun y _ => fiber_sum_nonpos P f hP y)
  rw [hdec, hid] at hle
  linarith

/-- **等号刻画**：粗粒化保熵当且仅当 `f` 在 `P` 的支撑上单射。 -/
theorem entropy_pushforward_eq_iff (P : α → ℝ) (f : α → γ) (hP : IsPMF P) :
    entropy (pushforward P f) = entropy P ↔
      ∀ x₁ x₂, P x₁ ≠ 0 → P x₂ ≠ 0 → f x₁ = f x₂ → x₁ = x₂ := by
  have hid := sum_mul_logb_div_pushforward_eq P f hP
  have hdec := sum_fiber_logb_ratio_eq P f
  constructor
  · intro heq
    have hT0 : (∑ y, ∑ i : {x : α // f x = y},
        P i * Real.logb 2 (P i / pushforward P f y)) = 0 := by
      rw [hdec, hid, heq]
      ring
    have hall : ∀ y, (∑ i : {x : α // f x = y},
        P i * Real.logb 2 (P i / pushforward P f y)) = 0 := by
      have hneg : (∑ y, -(∑ i : {x : α // f x = y},
          P i * Real.logb 2 (P i / pushforward P f y))) = 0 := by
        rw [Finset.sum_neg_distrib, hT0]
        ring
      have hall' := (Finset.sum_eq_zero_iff_of_nonneg
        (fun y _ => neg_nonneg.mpr (fiber_sum_nonpos P f hP y))).mp hneg
      intro y
      have hy := hall' y (Finset.mem_univ y)
      linarith
    intro x₁ x₂ h1 h2 hf
    have hz := hall (f x₁)
    have hz' : (∑ i : {x : α // f x = f x₁},
        P i * Real.logb 2 (P i / ∑ j : {x : α // f x = f x₁}, P j)) = 0 := by
      rw [pushforward_eq_sum_fiber P f (f x₁)] at hz
      exact hz
    have hinj := (sum_mul_logb_div_sum_eq_zero_iff
      (fun i : {x : α // f x = f x₁} => P i) (fun i => hP.nonneg i)).mp hz'
    have hsub : (⟨x₁, rfl⟩ : {x : α // f x = f x₁}) = ⟨x₂, hf.symm⟩ :=
      hinj ⟨x₁, rfl⟩ ⟨x₂, hf.symm⟩ h1 h2
    exact congrArg Subtype.val hsub
  · intro hinj
    have hzero : ∀ x, P x * Real.logb 2 (P x / pushforward P f (f x)) = 0 := by
      intro x
      rcases eq_or_lt_of_le (hP.nonneg x) with h0 | hpos
      · rw [← h0]
        simp
      · have hS : pushforward P f (f x) = P x := by
          rw [pushforward_eq_sum_fiber]
          refine Finset.sum_eq_single (⟨x, rfl⟩ : {z : α // f z = f x}) ?_ ?_
          · intro b _ hb
            by_contra hbn
            have hbx : b.val = x := hinj b.val x hbn (ne_of_gt hpos) b.2
            exact hb (Subtype.ext hbx)
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        rw [hS, div_self (ne_of_gt hpos), Real.logb_one, mul_zero]
    have hsum0 : (∑ x, P x * Real.logb 2 (P x / pushforward P f (f x))) = 0 :=
      Finset.sum_eq_zero (fun x _ => hzero x)
    rw [hid] at hsum0
    linarith

end CoarseningMain

/-! ### U4.2 / U4.3：联合分布、联合熵与互信息 -/

section JointEntropy
variable {α β : Type*} [Fintype α] [Fintype β]

/-- 联合分布 `p : α → β → ℝ` 视为乘积类型上的概率分布。 -/
theorem jointFun_isPMF {p : α → β → ℝ} (hp : IsJointPMF p) :
    IsPMF (fun z : α × β => p z.1 z.2) where
  nonneg z := hp.nonneg z.1 z.2
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    exact hp.sum_eq_one

/-- `X` 的边缘分布就是联合分布沿 `Prod.fst` 的前推。 -/
theorem margX_eq_pushforward {p : α → β → ℝ} :
    margX p = pushforward (fun z : α × β => p z.1 z.2) Prod.fst := by
  funext x
  unfold margX pushforward
  rw [Fintype.sum_prod_type]
  have h1 : ∀ a, (∑ b, if a = x then p a b else 0) = (if a = x then ∑ b, p a b else 0) := by
    intro a
    by_cases h : a = x <;> simp [h]
  rw [Finset.sum_congr rfl (fun a _ => h1 a), Finset.sum_ite_eq']
  simp

/-- `Y` 的边缘分布就是联合分布沿 `Prod.snd` 的前推。 -/
theorem margY_eq_pushforward {p : α → β → ℝ} :
    margY p = pushforward (fun z : α × β => p z.1 z.2) Prod.snd := by
  funext y
  unfold margY pushforward
  rw [Fintype.sum_prod_type]
  have h1 : ∀ a, (∑ b, if b = y then p a b else 0) = p a y := by
    intro a
    rw [Finset.sum_ite_eq']
    simp
  rw [Finset.sum_congr rfl (fun a _ => h1 a)]

/-- **联合熵下界（X 侧）**：`H(X) ≤ H(X,Y)`。 -/
theorem margX_entropy_le_joint {p : α → β → ℝ} (hp : IsJointPMF p) :
    entropy (margX p) ≤ jointEntropy p := by
  have h := entropy_pushforward_le (fun z : α × β => p z.1 z.2) Prod.fst (jointFun_isPMF hp)
  rwa [← margX_eq_pushforward] at h

/-- **联合熵下界（Y 侧）**：`H(Y) ≤ H(X,Y)`。 -/
theorem margY_entropy_le_joint {p : α → β → ℝ} (hp : IsJointPMF p) :
    entropy (margY p) ≤ jointEntropy p := by
  have h := entropy_pushforward_le (fun z : α × β => p z.1 z.2) Prod.snd (jointFun_isPMF hp)
  rwa [← margY_eq_pushforward] at h

/-- 边缘分布在某点非零即为正。 -/
theorem margX_pos_of_ne_zero {p : α → β → ℝ} (hp : IsJointPMF p) {a : α} {b : β}
    (h : p a b ≠ 0) : 0 < margX p a := by
  have hpos : 0 < p a b := lt_of_le_of_ne (hp.nonneg a b) (Ne.symm h)
  have hle : p a b ≤ margX p a := by
    unfold margX
    exact Finset.single_le_sum (fun b' _ => hp.nonneg a b') (Finset.mem_univ b)
  linarith

/-- 边缘分布在某点非零即为正。 -/
theorem margY_pos_of_ne_zero {p : α → β → ℝ} (hp : IsJointPMF p) {a : α} {b : β}
    (h : p a b ≠ 0) : 0 < margY p b := by
  have hpos : 0 < p a b := lt_of_le_of_ne (hp.nonneg a b) (Ne.symm h)
  have hle : p a b ≤ margY p b := by
    unfold margY
    exact Finset.single_le_sum (fun a' _ => hp.nonneg a' b) (Finset.mem_univ a)
  linarith

/-- 乘积分布 `P_X ⊗ P_Y` 是概率分布。 -/
theorem prod_marg_isPMF {p : α → β → ℝ} (hp : IsJointPMF p) :
    IsPMF (fun z : α × β => margX p z.1 * margY p z.2) where
  nonneg z := mul_nonneg ((margX_isPMF hp).nonneg z.1) ((margY_isPMF hp).nonneg z.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ a, (∑ b, margX p a * margY p b) = margX p a * (∑ b, margY p b) :=
      fun a => (Finset.mul_sum ..).symm
    rw [Finset.sum_congr rfl (fun a _ => h1 a)]
    simp [(margY_isPMF hp).sum_eq_one, (margX_isPMF hp).sum_eq_one]

/-- 乘积分布在联合分布的支撑上严格为正。 -/
theorem prod_marg_pos_of_joint_ne_zero {p : α → β → ℝ} (hp : IsJointPMF p)
    (z : α × β) (hz : p z.1 z.2 ≠ 0) :
    0 < margX p z.1 * margY p z.2 :=
  mul_pos (margX_pos_of_ne_zero hp hz) (margY_pos_of_ne_zero hp hz)

/-- 交叉熵 `H(joint, P_X ⊗ P_Y) = H(X) + H(Y)`。 -/
theorem crossEntropy_prod_marg {p : α → β → ℝ} (hp : IsJointPMF p) :
    crossEntropy (fun z : α × β => p z.1 z.2)
        (fun z : α × β => margX p z.1 * margY p z.2)
      = entropy (margX p) + entropy (margY p) := by
  have hterm : ∀ z : α × β,
      (fun z : α × β => p z.1 z.2) z
          * Real.logb 2 ((fun z : α × β => margX p z.1 * margY p z.2) z)
        = p z.1 z.2 * Real.logb 2 (margX p z.1)
          + p z.1 z.2 * Real.logb 2 (margY p z.2) := by
    intro z
    by_cases hp0 : p z.1 z.2 = 0
    · simp [hp0]
    · have hX0 : margX p z.1 ≠ 0 := ne_of_gt (margX_pos_of_ne_zero hp hp0)
      have hY0 : margY p z.2 ≠ 0 := ne_of_gt (margY_pos_of_ne_zero hp hp0)
      rw [Real.logb_mul hX0 hY0, mul_add]
  have hA : (∑ z : α × β, p z.1 z.2 * Real.logb 2 (margX p z.1))
      = ∑ a, (∑ b, p a b) * Real.logb 2 (∑ b, p a b) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (∑ b, p (a, b).1 (a, b).2 * Real.logb 2 (margX p (a, b).1))
        = ∑ b, p a b * Real.logb 2 (margX p a) from by simp]
    rw [← Finset.sum_mul]
    simp [margX]
  have hB : (∑ z : α × β, p z.1 z.2 * Real.logb 2 (margY p z.2))
      = ∑ b, (∑ a, p a b) * Real.logb 2 (∑ a, p a b) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show (∑ x, p (x, b).1 (x, b).2 * Real.logb 2 (margY p (x, b).2))
        = ∑ x, p x b * Real.logb 2 (margY p b) from by simp]
    rw [← Finset.sum_mul]
    simp [margY]
  unfold crossEntropy entropy
  rw [Finset.sum_congr rfl (fun z _ => hterm z), Finset.sum_add_distrib, hA, hB]
  unfold margX margY
  ring

/-- **联合熵上界**：`H(X,Y) ≤ H(X) + H(Y)`。 -/
theorem joint_le_sum_marg {p : α → β → ℝ} (hp : IsJointPMF p) :
    jointEntropy p ≤ entropy (margX p) + entropy (margY p) := by
  have h := entropy_le_crossEntropy (fun z : α × β => p z.1 z.2)
    (fun z : α × β => margX p z.1 * margY p z.2) (jointFun_isPMF hp)
    (prod_marg_isPMF hp) (fun z => prod_marg_pos_of_joint_ne_zero hp z)
  rw [crossEntropy_prod_marg hp] at h
  exact h

/-- 互信息非负。 -/
theorem mutualInfo_nonneg {p : α → β → ℝ} (hp : IsJointPMF p) : 0 ≤ mutualInfo p := by
  have h := joint_le_sum_marg hp
  unfold mutualInfo
  linarith

/-- 互信息不超过 `H(X)`。 -/
theorem mutualInfo_le_margX {p : α → β → ℝ} (hp : IsJointPMF p) :
    mutualInfo p ≤ entropy (margX p) := by
  have h := margY_entropy_le_joint hp
  unfold mutualInfo
  linarith

/-- 互信息不超过 `H(Y)`。 -/
theorem mutualInfo_le_margY {p : α → β → ℝ} (hp : IsJointPMF p) :
    mutualInfo p ≤ entropy (margY p) := by
  have h := margX_entropy_le_joint hp
  unfold mutualInfo
  linarith

/-- 互信息上界：`I(X;Y) ≤ min(H(X), H(Y))`。 -/
theorem mutualInfo_le_min {p : α → β → ℝ} (hp : IsJointPMF p) :
    mutualInfo p ≤ min (entropy (margX p)) (entropy (margY p)) :=
  le_min (mutualInfo_le_margX hp) (mutualInfo_le_margY hp)

/-- 联合熵在转置下不变。 -/
theorem jointEntropy_swap {p : α → β → ℝ} :
    jointEntropy (fun y x => p x y) = jointEntropy p := by
  unfold jointEntropy entropy
  congr 1
  have h1 : (∑ z : β × α, (fun y x => p x y) z.1 z.2
        * Real.logb 2 ((fun y x => p x y) z.1 z.2))
      = ∑ y : β, ∑ x : α, p x y * Real.logb 2 (p x y) :=
    Fintype.sum_prod_type _
  have h2 : (∑ z : α × β, p z.1 z.2 * Real.logb 2 (p z.1 z.2))
      = ∑ x : α, ∑ y : β, p x y * Real.logb 2 (p x y) :=
    Fintype.sum_prod_type _
  rw [h1, h2, Finset.sum_comm]

/-- **互信息对称性**：`I(X;Y) = I(Y;X)`。 -/
theorem mutualInfo_symm {p : α → β → ℝ} :
    mutualInfo p = mutualInfo (fun y x => p x y) := by
  have h1 : margX (fun y x => p x y) = margY p := rfl
  have h2 : margY (fun y x => p x y) = margX p := rfl
  unfold mutualInfo
  rw [h1, h2, jointEntropy_swap]
  ring

end JointEntropy

/-! ### U4 汇总定理（题面形式） -/

section U4Statements
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]

/-- **U4.1a（确定性粗粒化不增熵）**。 -/
theorem u4_coarse_entropy_le (p : α → β → ℝ) (hp : IsJointPMF p) (f : α → γ) :
    entropy (pushforward (margX p) f) ≤ entropy (margX p) :=
  entropy_pushforward_le (margX p) f (margX_isPMF hp)

/-- **U4.1b（等号刻画：保熵 ⟺ 支撑上单射）**。 -/
theorem u4_coarse_entropy_eq_iff (p : α → β → ℝ) (hp : IsJointPMF p) (f : α → γ) :
    entropy (pushforward (margX p) f) = entropy (margX p) ↔
      ∀ x₁ x₂, margX p x₁ ≠ 0 → margX p x₂ ≠ 0 → f x₁ = f x₂ → x₁ = x₂ :=
  entropy_pushforward_eq_iff (margX p) f (margX_isPMF hp)

/-- **U4.2（联合熵文氏图上下界）**。 -/
theorem u4_joint_entropy_bounds (p : α → β → ℝ) (hp : IsJointPMF p) :
    max (entropy (margX p)) (entropy (margY p)) ≤ jointEntropy p ∧
      jointEntropy p ≤ entropy (margX p) + entropy (margY p) :=
  ⟨max_le (margX_entropy_le_joint hp) (margY_entropy_le_joint hp), joint_le_sum_marg hp⟩

/-- **U4.3a（互信息非负 + 上界）**。 -/
theorem u4_mutualInfo_nonneg_and_le (p : α → β → ℝ) (hp : IsJointPMF p) :
    0 ≤ mutualInfo p ∧
      mutualInfo p ≤ min (entropy (margX p)) (entropy (margY p)) :=
  ⟨mutualInfo_nonneg hp, mutualInfo_le_min hp⟩

/-- **U4.3b（互信息对称性）**。 -/
theorem u4_mutualInfo_symm (p : α → β → ℝ) :
    mutualInfo p = mutualInfo (fun y x => p x y) :=
  mutualInfo_symm

end U4Statements

end MathlibEnv.Track0a
