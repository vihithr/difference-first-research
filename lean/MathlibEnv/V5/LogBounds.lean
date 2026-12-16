/-
# MathlibEnv.V5.LogBounds

题书 15 号 §2.3、§3、§4 的纯实数分析界（`Real.logb` / `Real.log`，不涉及任何协议定义）。

内容分层：

* §1 底数与对数基本事实（`h = log₂ 6` 的恒等式与正性）；
* §2 二项式和估计：`t^k ∑_{j≤k} C(N,j) ≤ (1+t)^N ≤ e^k`（题书 §2.3 的 (L) 不等式）；
* §3 支撑下界 `S_m = 3^m(2^m-1)` 的配套估计与实指数反演；
* §4 显式的「充分大 m」门槛；
* §5 L1：下界反演（题书 §4.1，`lower_from_binomial`）；
* §6 L2：上界块宽估计（题书 §3、§4.2，`upper_block_count`）；
* §7 L3：预算复核（题书 §4.2 末，`budget_ok`）；
* §8 L4：比值夹逼（题书 §4.3，`ratio_tendsto_one`）。

所有量词均为「存在只依赖参数的常数」形式，不使用任何有限实例替代一般命题。
-/
import Mathlib

open Finset
open scoped BigOperators

set_option maxHeartbeats 4000000

namespace MathlibEnv.V5

/-! ## 1. 底数与对数基本事实 -/

private lemma one_lt_two_real : (1 : ℝ) < 2 := by norm_num

private lemma logb_two_two : Real.logb 2 (2 : ℝ) = 1 :=
  Real.logb_self_eq_one one_lt_two_real

private lemma logb_two_six : Real.logb 2 (6 : ℝ) = Real.logb 2 3 + 1 := by
  have h6 : (6 : ℝ) = 3 * 2 := by norm_num
  rw [h6, Real.logb_mul (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
    logb_two_two]

private lemma logb_two_six_pos : 0 < Real.logb 2 (6 : ℝ) :=
  Real.logb_pos one_lt_two_real (by norm_num)

private lemma two_lt_logb_two_six : 2 < Real.logb 2 (6 : ℝ) := by
  have h4 : Real.logb 2 (4 : ℝ) = 2 := by
    have h : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h, Real.logb_pow, logb_two_two]
    norm_num
  have hlt : Real.logb 2 (4 : ℝ) < Real.logb 2 (6 : ℝ) :=
    Real.logb_lt_logb one_lt_two_real (by norm_num) (by norm_num)
  linarith

/-! ## 2. 二项式和估计（题书 §2.3 的 (L) 不等式） -/

/-- 对 `0 < t ≤ 1` 与 `k ≤ K₀ ≤ N`：`t^K₀ * ∑_{j≤k} C(N,j) ≤ (1+t)^N`。 -/
private lemma pow_mul_sum_choose_le {N : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    {k K0 : ℕ} (hkK : k ≤ K0) (hK0N : K0 ≤ N) :
    t ^ K0 * (∑ j ∈ Finset.range (k + 1), (N.choose j : ℝ)) ≤ (1 + t) ^ N := by
  have hsub : Finset.range (k + 1) ⊆ Finset.range (N + 1) := by
    intro j hj
    simp only [Finset.mem_range] at hj ⊢
    omega
  have h1 : t ^ K0 * (∑ j ∈ Finset.range (k + 1), (N.choose j : ℝ))
      = ∑ j ∈ Finset.range (k + 1), t ^ K0 * (N.choose j : ℝ) := by
    rw [Finset.mul_sum]
  have h2 : ∑ j ∈ Finset.range (k + 1), t ^ K0 * (N.choose j : ℝ)
      ≤ ∑ j ∈ Finset.range (k + 1), t ^ j * (N.choose j : ℝ) := by
    apply Finset.sum_le_sum
    intro j hj
    have hjle : j ≤ K0 := by
      simp only [Finset.mem_range] at hj
      omega
    have hp : t ^ K0 ≤ t ^ j := pow_le_pow_of_le_one (le_of_lt ht0) ht1 hjle
    have hc : (0 : ℝ) ≤ (N.choose j : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_right hp hc
  have h3 : ∑ j ∈ Finset.range (k + 1), t ^ j * (N.choose j : ℝ)
      ≤ ∑ j ∈ Finset.range (N + 1), t ^ j * (N.choose j : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro i _ _
    positivity
  have h4 : ∑ j ∈ Finset.range (N + 1), t ^ j * (N.choose j : ℝ) = (1 + t) ^ N := by
    have hadd := add_pow t (1 : ℝ) N
    rw [show t + 1 = 1 + t from by ring] at hadd
    rw [hadd]
    apply Finset.sum_congr rfl
    intro j _
    simp
  calc t ^ K0 * (∑ j ∈ Finset.range (k + 1), (N.choose j : ℝ))
      = ∑ j ∈ Finset.range (k + 1), t ^ K0 * (N.choose j : ℝ) := h1
    _ ≤ ∑ j ∈ Finset.range (k + 1), t ^ j * (N.choose j : ℝ) := h2
    _ ≤ ∑ j ∈ Finset.range (N + 1), t ^ j * (N.choose j : ℝ) := h3
    _ = (1 + t) ^ N := h4

/-- `(1+t)^N ≤ exp(N t)`（`t ≥ 0`）。 -/
private lemma one_add_pow_le_exp (t : ℝ) (ht : 0 ≤ t) (N : ℕ) :
    (1 + t) ^ N ≤ Real.exp ((N : ℝ) * t) := by
  have h1 : (1 + t) ≤ Real.exp t := by
    have := Real.add_one_le_exp t
    linarith
  have h2 : (0 : ℝ) ≤ 1 + t := by linarith
  have h3 : (1 + t) ^ N ≤ (Real.exp t) ^ N := pow_le_pow_left₀ h2 h1 N
  rwa [← Real.exp_nat_mul] at h3

/-- `2 ≤ 2^m`（`m ≥ 1`）。 -/
private lemma two_le_two_pow {m : ℕ} (hm : 1 ≤ m) : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
  have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := one_le_pow₀ (by norm_num)
  have hmul : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1) * 2 := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [pow_succ]
  nlinarith

/-- `3^m (2^m - 1)` 的对数下界：`m log₂6 - 1 ≤ log₂(3^m (2^m - 1))`（`m ≥ 1`）。 -/
private lemma logb_S_lower (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) * Real.logb 2 6 - 1 ≤ Real.logb 2 ((3 : ℝ) ^ m * ((2 : ℝ) ^ m - 1)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (j + 1) := by positivity
  have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := two_le_two_pow (by omega)
  have h2m : (2 : ℝ) ^ (j + 1) - 1 ≠ 0 := by
    have h : (0 : ℝ) < (2 : ℝ) ^ (j + 1) - 1 := by linarith
    exact h.ne'
  rw [Real.logb_mul h3pos.ne' h2m]
  have hbase : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) - 1 := by
    have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hs : (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ j * 2 := pow_succ 2 j
    nlinarith
  have hmono : Real.logb 2 ((2 : ℝ) ^ j) ≤ Real.logb 2 ((2 : ℝ) ^ (j + 1) - 1) :=
    Real.logb_le_logb_of_le one_lt_two_real (pow_pos (by norm_num) j) hbase
  rw [Real.logb_pow, logb_two_two, mul_one] at hmono
  have hup : Real.logb 2 ((3 : ℝ) ^ (j + 1)) = ((j + 1 : ℕ) : ℝ) * Real.logb 2 3 :=
    Real.logb_pow 2 3 (j + 1)
  rw [hup]
  have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
  rw [hcast, logb_two_six]
  have hgoal : ((j : ℝ) + 1) * (Real.logb 2 3 + 1) - 1
      = ((j : ℝ) + 1) * Real.logb 2 3 + (j : ℝ) := by ring
  rw [hgoal]
  linarith [hmono]

/-- 核心二项式对数不等式（题书 §2.3 的 (L)）：
`S_m = 3^m (2^m - 1) ≤ ∑_{j≤k} C(N,j)`，`1 ≤ k ≤ N` ⇒ `m log₂6 - 1 ≤ k log₂(eN/k)`。 -/
private lemma binomial_log_le {m k N : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hkN : k ≤ N)
    (hS : (3 : ℝ) ^ m * ((2 : ℝ) ^ m - 1) ≤ ∑ j ∈ Finset.range (k + 1), (N.choose j : ℝ)) :
    (m : ℝ) * Real.logb 2 6 - 1 ≤ (k : ℝ) * Real.logb 2 (Real.exp 1 * (N : ℝ) / (k : ℝ)) := by
  have hN0 : (0 : ℕ) < N := lt_of_lt_of_le hk hkN
  have hkN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  set t : ℝ := (k : ℝ) / (N : ℝ) with htdef
  have ht0 : 0 < t := by rw [htdef]; positivity
  have ht1 : t ≤ 1 := by
    rw [htdef, div_le_one hkN']
    exact_mod_cast hkN
  have hstep1 : t ^ k * ((3 : ℝ) ^ m * ((2 : ℝ) ^ m - 1)) ≤ (1 + t) ^ N := by
    have hpow : (0 : ℝ) < t ^ k := pow_pos ht0 k
    have hA : t ^ k * ((3 : ℝ) ^ m * ((2 : ℝ) ^ m - 1))
        ≤ t ^ k * (∑ j ∈ Finset.range (k + 1), (N.choose j : ℝ)) :=
      mul_le_mul_of_nonneg_left hS hpow.le
    have hB : t ^ k * (∑ j ∈ Finset.range (k + 1), (N.choose j : ℝ)) ≤ (1 + t) ^ N :=
      pow_mul_sum_choose_le ht0 ht1 le_rfl hkN
    exact le_trans hA hB
  have hnt : (N : ℝ) * t = (k : ℝ) := by
    rw [htdef]
    field_simp
  have hstep2 : t ^ k * ((3 : ℝ) ^ m * ((2 : ℝ) ^ m - 1)) ≤ Real.exp (k : ℝ) := by
    have hle := one_add_pow_le_exp t ht0.le N
    rw [hnt] at hle
    exact le_trans hstep1 hle
  have hexp : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
    have h := Real.exp_nat_mul (1 : ℝ) k
    simpa using h
  have hstep3 : (3 : ℝ) ^ m * ((2 : ℝ) ^ m - 1) ≤ (Real.exp 1 / t) ^ k := by
    have h4 : t ^ k * ((3 : ℝ) ^ m * ((2 : ℝ) ^ m - 1)) ≤ Real.exp 1 ^ k := by
      rw [← hexp]
      exact hstep2
    have htk : (0 : ℝ) < t ^ k := pow_pos ht0 k
    rw [div_pow, le_div_iff₀ htk]
    calc (3 : ℝ) ^ m * ((2 : ℝ) ^ m - 1) * t ^ k
        = t ^ k * ((3 : ℝ) ^ m * ((2 : ℝ) ^ m - 1)) := by ring
      _ ≤ Real.exp 1 ^ k := h4
  have hSpos : (0 : ℝ) < (3 : ℝ) ^ m * ((2 : ℝ) ^ m - 1) := by
    have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ m := two_le_two_pow hm
    have h : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by linarith
    positivity
  have hRpos : (0 : ℝ) < (Real.exp 1 / t) ^ k := by positivity
  have hlog := (Real.logb_le_logb one_lt_two_real hSpos hRpos).mpr hstep3
  rw [Real.logb_pow] at hlog
  have hbt : Real.exp 1 / t = Real.exp 1 * (N : ℝ) / (k : ℝ) := by
    rw [htdef]
    field_simp
  rw [hbt] at hlog
  have hlow := logb_S_lower m hm
  linarith

/-! ## 3. 支撑下界 `S_m` 的配套估计 -/

private lemma S_pos {m : ℕ} (hm : 1 ≤ m) : (0 : ℝ) < (3 : ℝ) ^ m * ((2 : ℝ) ^ m - 1) := by
  have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ m := two_le_two_pow hm
  have h : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by linarith
  positivity

/-- `∑_{j≤k} C(N,j) ≤ 2^N`（`k ≤ N`）。 -/
private lemma sum_choose_le_two_pow {N k : ℕ} (hkN : k ≤ N) :
    (∑ j ∈ Finset.range (k + 1), (N.choose j : ℝ)) ≤ (2 : ℝ) ^ N := by
  have hsub : Finset.range (k + 1) ⊆ Finset.range (N + 1) := by
    intro j hj
    simp only [Finset.mem_range] at hj ⊢
    omega
  have hle : (∑ j ∈ Finset.range (k + 1), (N.choose j : ℝ))
      ≤ (∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
  have htwo : (∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ)) = (2 : ℝ) ^ N := by
    have hadd := add_pow (1 : ℝ) 1 N
    rw [show (1 : ℝ) + 1 = 2 from by norm_num] at hadd
    rw [hadd]
    apply Finset.sum_congr rfl
    intro j _
    simp
  linarith

/-- 由 `S_m ≤ 2^N` 得 `m log₂6 - 1 ≤ N`。 -/
private lemma hm_sub_one_le_N_of {m N : ℕ} (hm : 1 ≤ m)
    (h : (3 : ℝ) ^ m * ((2 : ℝ) ^ m - 1) ≤ (2 : ℝ) ^ N) :
    (m : ℝ) * Real.logb 2 6 - 1 ≤ (N : ℝ) := by
  have hlow := logb_S_lower m hm
  have hSpos := S_pos hm
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hmono : Real.logb 2 ((3 : ℝ) ^ m * ((2 : ℝ) ^ m - 1)) ≤ Real.logb 2 ((2 : ℝ) ^ N) :=
    (Real.logb_le_logb one_lt_two_real hSpos h2N).mpr h
  have hN : Real.logb 2 ((2 : ℝ) ^ N) = (N : ℝ) := by
    rw [Real.logb_pow, logb_two_two, mul_one]
  linarith

/-- `log₂(y^r) = r log₂ y`（`y > 0`）。 -/
private lemma logb_two_rpow {y : ℝ} (hy : 0 < y) (r : ℝ) :
    Real.logb 2 (y ^ r) = r * Real.logb 2 y := by
  rw [show Real.logb 2 (y ^ r) = Real.log (y ^ r) / Real.log 2 from
      (Real.log_div_log).symm, Real.log_rpow hy]
  rw [show Real.logb 2 y = Real.log y / Real.log 2 from (Real.log_div_log).symm]
  ring

/-- `2^D = m^a · log₂ m`（`D = a log₂m + log₂(log₂m)`，`m > 1`）。 -/
private lemma two_pow_D_eq {m : ℕ} {a : ℝ} (hm : 1 < (m : ℝ))
    (hL : 0 < Real.logb 2 (m : ℝ)) :
    (2 : ℝ) ^ (a * Real.logb 2 (m : ℝ) + Real.logb 2 (Real.logb 2 (m : ℝ)))
      = ((m : ℝ) ^ a) * Real.logb 2 (m : ℝ) := by
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have h1 : (2 : ℝ) ^ (a * Real.logb 2 (m : ℝ))
      = ((m : ℝ)) ^ a := by
    rw [show a * Real.logb 2 (m : ℝ) = Real.logb 2 (m : ℝ) * a from by ring]
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
  have h2 : (2 : ℝ) ^ Real.logb 2 (Real.logb 2 (m : ℝ)) = Real.logb 2 (m : ℝ) :=
    Real.rpow_logb (by norm_num) (by norm_num) hL
  rw [h1, h2]

/-- `log₂ x ≤ 4 √x`（`x ≥ 1`）。 -/
private lemma logb_two_le_four_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.logb 2 x ≤ 4 * Real.sqrt x := by
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  have hsqrt0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hlogx : Real.log x = 2 * Real.log (Real.sqrt x) := by
    have h : x = (Real.sqrt x) ^ 2 := (Real.sq_sqrt hx0.le).symm
    rw [h, Real.log_pow]
    norm_num
  have hle : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hsqrt0
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlogx_le : Real.log x ≤ 2 * Real.sqrt x := by
    rw [hlogx]
    linarith
  have hdiv : Real.log x / Real.log 2 ≤ (2 * Real.sqrt x) / (1 / 2 : ℝ) :=
    div_le_div₀ (by positivity) hlogx_le (by norm_num) hlog2.le
  have hval : (2 * Real.sqrt x) / (1 / 2 : ℝ) = 4 * Real.sqrt x := by ring
  rw [show Real.logb 2 x = Real.log x / Real.log 2 from (Real.log_div_log).symm]
  linarith [hdiv, hval]

/-- 实指数版二项式估计：`0 < t ≤ 1`，`k ≤ K₀ ≤ N` ⇒ `t^K₀ ∑_{j≤k} C(N,j) ≤ (1+t)^N`。 -/
private lemma rpow_mul_sum_choose_le {N : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    {k : ℕ} {K0 : ℝ} (hkK : (k : ℝ) ≤ K0) (hK0N : K0 ≤ (N : ℝ)) :
    t ^ K0 * (∑ j ∈ Finset.range (k + 1), (N.choose j : ℝ)) ≤ (1 + t) ^ N := by
  have hsub : Finset.range (k + 1) ⊆ Finset.range (N + 1) := by
    intro j hj
    simp only [Finset.mem_range] at hj ⊢
    have hjk : j ≤ k := by omega
    have hjk' : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
    have hK0 : (j : ℝ) ≤ (N : ℝ) := le_trans (le_trans hjk' hkK) hK0N
    have hKN : j ≤ N := by exact_mod_cast hK0
    omega
  have h1 : t ^ K0 * (∑ j ∈ Finset.range (k + 1), (N.choose j : ℝ))
      = ∑ j ∈ Finset.range (k + 1), t ^ K0 * (N.choose j : ℝ) := by
    rw [Finset.mul_sum]
  have h2 : ∑ j ∈ Finset.range (k + 1), t ^ K0 * (N.choose j : ℝ)
      ≤ ∑ j ∈ Finset.range (k + 1), t ^ j * (N.choose j : ℝ) := by
    apply Finset.sum_le_sum
    intro j hj
    have hjk : j ≤ k := by
      simp only [Finset.mem_range] at hj
      omega
    have hjK : (j : ℝ) ≤ K0 := le_trans (by exact_mod_cast hjk) hkK
    have hp : t ^ K0 ≤ t ^ j := by
      have h := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hjK
      rwa [Real.rpow_natCast] at h
    exact mul_le_mul_of_nonneg_right hp (by positivity)
  have h3 : ∑ j ∈ Finset.range (k + 1), t ^ j * (N.choose j : ℝ)
      ≤ ∑ j ∈ Finset.range (N + 1), t ^ j * (N.choose j : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro i _ _
    positivity
  have h4 : ∑ j ∈ Finset.range (N + 1), t ^ j * (N.choose j : ℝ) = (1 + t) ^ N := by
    have hadd := add_pow t (1 : ℝ) N
    rw [show t + 1 = 1 + t from by ring] at hadd
    rw [hadd]
    apply Finset.sum_congr rfl
    intro j _
    simp
  calc t ^ K0 * (∑ j ∈ Finset.range (k + 1), (N.choose j : ℝ))
      = ∑ j ∈ Finset.range (k + 1), t ^ K0 * (N.choose j : ℝ) := h1
    _ ≤ ∑ j ∈ Finset.range (k + 1), t ^ j * (N.choose j : ℝ) := h2
    _ ≤ ∑ j ∈ Finset.range (N + 1), t ^ j * (N.choose j : ℝ) := h3
    _ = (1 + t) ^ N := h4

/-- 实指数反演：假设 `k ≤ K₀ ≤ N`，则 `m log₂6 - 1 ≤ K₀ log₂(eN/K₀)`。 -/
private lemma L_ineq_k0 {m k N : ℕ} {K0 : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hkN : k ≤ N)
    (hK0k : (k : ℝ) ≤ K0) (hK0N : K0 ≤ (N : ℝ)) (hK0pos : 0 < K0)
    (hS : (3 : ℝ) ^ m * ((2 : ℝ) ^ m - 1) ≤ ∑ j ∈ Finset.range (k + 1), (N.choose j : ℝ)) :
    (m : ℝ) * Real.logb 2 6 - 1 ≤ K0 * Real.logb 2 (Real.exp 1 * (N : ℝ) / K0) := by
  have hN0 : (0 : ℕ) < N := lt_of_lt_of_le hk hkN
  have hkN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
  set t : ℝ := K0 / (N : ℝ) with htdef
  have ht0 : 0 < t := by rw [htdef]; positivity
  have ht1 : t ≤ 1 := by
    rw [htdef, div_le_one hkN']
    exact hK0N
  have hstep1 : t ^ K0 * ((3 : ℝ) ^ m * ((2 : ℝ) ^ m - 1)) ≤ (1 + t) ^ N := by
    have hpow : (0 : ℝ) < t ^ K0 := Real.rpow_pos_of_pos ht0 K0
    have hA : t ^ K0 * ((3 : ℝ) ^ m * ((2 : ℝ) ^ m - 1))
        ≤ t ^ K0 * (∑ j ∈ Finset.range (k + 1), (N.choose j : ℝ)) :=
      mul_le_mul_of_nonneg_left hS hpow.le
    have hB : t ^ K0 * (∑ j ∈ Finset.range (k + 1), (N.choose j : ℝ)) ≤ (1 + t) ^ N :=
      rpow_mul_sum_choose_le ht0 ht1 hK0k hK0N
    exact le_trans hA hB
  have hnt : (N : ℝ) * t = K0 := by
    rw [htdef]
    field_simp
  have hstep2 : t ^ K0 * ((3 : ℝ) ^ m * ((2 : ℝ) ^ m - 1)) ≤ Real.exp K0 := by
    have hle := one_add_pow_le_exp t ht0.le N
    rw [hnt] at hle
    exact le_trans hstep1 hle
  have hexp : Real.exp K0 = Real.exp 1 ^ K0 := by
    have h := Real.exp_mul (1 : ℝ) K0
    simpa using h
  have hstep3 : (3 : ℝ) ^ m * ((2 : ℝ) ^ m - 1) ≤ (Real.exp 1 / t) ^ K0 := by
    have h4 : t ^ K0 * ((3 : ℝ) ^ m * ((2 : ℝ) ^ m - 1)) ≤ Real.exp 1 ^ K0 := by
      rw [← hexp]
      exact hstep2
    rw [Real.div_rpow (le_of_lt (Real.exp_pos 1)) ht0.le,
      le_div_iff₀ (Real.rpow_pos_of_pos ht0 K0)]
    calc (3 : ℝ) ^ m * ((2 : ℝ) ^ m - 1) * t ^ K0
        = t ^ K0 * ((3 : ℝ) ^ m * ((2 : ℝ) ^ m - 1)) := by ring
      _ ≤ Real.exp 1 ^ K0 := h4
  have hSpos := S_pos hm
  have hRpos : (0 : ℝ) < (Real.exp 1 / t) ^ K0 := Real.rpow_pos_of_pos (by positivity) K0
  have hlog := (Real.logb_le_logb one_lt_two_real hSpos hRpos).mpr hstep3
  rw [logb_two_rpow (by positivity : (0 : ℝ) < Real.exp 1 / t) K0] at hlog
  have hbt : Real.exp 1 / t = Real.exp 1 * (N : ℝ) / K0 := by
    rw [htdef]
    field_simp
  rw [hbt] at hlog
  have hlow := logb_S_lower m hm
  linarith

/-! ## 4. 显式的「充分大 m」门槛 -/

/-- 对任意实数 `T`，最终 `T ≤ log₂ m`。 -/
private lemma exists_m0_logb_ge (T : ℝ) :
    ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m → T ≤ Real.logb 2 (m : ℝ) := by
  refine ⟨⌈(2 : ℝ) ^ T⌉₊, fun m hm => ?_⟩
  have hceil : (2 : ℝ) ^ T ≤ ((⌈(2 : ℝ) ^ T⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hm' : ((⌈(2 : ℝ) ^ T⌉₊ : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h2T : (0 : ℝ) < (2 : ℝ) ^ T := Real.rpow_pos_of_pos (by norm_num) T
  have hmpos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le h2T (le_trans hceil hm')
  exact (Real.le_logb_iff_rpow_le one_lt_two_real hmpos).mpr (le_trans hceil hm')

/-- 对任意 `T ≥ 0`，最终 `T ≤ √m`。 -/
private lemma exists_m0_sqrt_ge (T : ℝ) (hT : 0 ≤ T) :
    ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m → T ≤ Real.sqrt (m : ℝ) := by
  refine ⟨⌈T ^ 2⌉₊, fun m hm => ?_⟩
  have hceil : T ^ 2 ≤ ((⌈T ^ 2⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hm' : ((⌈T ^ 2⌉₊ : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsq : Real.sqrt (T ^ 2) = T := Real.sqrt_sq hT
  rw [← hsq]
  exact Real.sqrt_le_sqrt (le_trans hceil hm')

/-- 对 `a > 0` 与 `B ≥ 0`，最终 `B ≤ m^a`。 -/
private lemma exists_m0_rpow_ge (a : ℝ) (ha : 0 < a) (B : ℝ) (hB : 0 ≤ B) :
    ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m → B ≤ (m : ℝ) ^ a := by
  obtain ⟨m0, hm0⟩ := exists_nat_gt (B ^ a⁻¹)
  refine ⟨m0, fun m hm => ?_⟩
  have hm0' : B ^ a⁻¹ ≤ (m0 : ℝ) := le_of_lt hm0
  have hBnn : (0 : ℝ) ≤ B ^ a⁻¹ := Real.rpow_nonneg hB _
  have h1 : (B ^ a⁻¹) ^ a ≤ ((m0 : ℝ)) ^ a := Real.rpow_le_rpow hBnn hm0' ha.le
  have h2 : (B ^ a⁻¹) ^ a = B := by
    rw [← Real.rpow_mul hB]
    rw [inv_mul_cancel₀ ha.ne', Real.rpow_one]
  have h3 : ((m0 : ℝ)) ^ a ≤ (m : ℝ) ^ a :=
    Real.rpow_le_rpow (Nat.cast_nonneg m0) (by exact_mod_cast hm) ha.le
  rw [h2] at h1
  exact le_trans h1 h3

/-- `∑_{j≤N} C(N,j) = 2^N`。 -/
private lemma sum_range_choose_eq (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ)) = (2 : ℝ) ^ N := by
  have hadd := add_pow (1 : ℝ) 1 N
  rw [show (1 : ℝ) + 1 = 2 from by norm_num] at hadd
  rw [hadd]
  apply Finset.sum_congr rfl
  intro j _
  simp

/-- 若 `N ≤ k`，则 `∑_{j≤k} C(N,j) = 2^N`（超出部分为 0）。 -/
private lemma sum_choose_eq_two_pow_of_le {N k : ℕ} (h : N ≤ k) :
    (∑ j ∈ Finset.range (k + 1), (N.choose j : ℝ)) = (2 : ℝ) ^ N := by
  have hsub : Finset.range (N + 1) ⊆ Finset.range (k + 1) := by
    intro j hj
    simp only [Finset.mem_range] at hj ⊢
    omega
  have hzero : ∀ x ∈ Finset.range (k + 1), x ∉ Finset.range (N + 1) →
      (N.choose x : ℝ) = 0 := by
    intro x hx hxnot
    simp only [Finset.mem_range] at hx hxnot
    have hxN : N < x := by omega
    rw [Nat.choose_eq_zero_of_lt hxN]
    norm_num
  rw [← sum_range_choose_eq N]
  exact (Finset.sum_subset hsub hzero).symm

/-- `∑_{j≤k} C(N,j) ≤ 2^N`（无 `k ≤ N` 限制；超出 `N` 的项为 0）。 -/
private lemma sum_choose_le_two_pow' {N k : ℕ} :
    (∑ j ∈ Finset.range (k + 1), (N.choose j : ℝ)) ≤ (2 : ℝ) ^ N := by
  set M : ℕ := max N k with hMdef
  have hNM : N ≤ M := le_max_left _ _
  have hkM : k ≤ M := le_max_right _ _
  have hsub : Finset.range (k + 1) ⊆ Finset.range (M + 1) := by
    intro j hj
    simp only [Finset.mem_range] at hj ⊢
    omega
  calc (∑ j ∈ Finset.range (k + 1), (N.choose j : ℝ))
      ≤ ∑ j ∈ Finset.range (M + 1), (N.choose j : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
    _ = (2 : ℝ) ^ N := sum_choose_eq_two_pow_of_le hNM

private lemma logb_two_four : Real.logb 2 (4 : ℝ) = 2 := by
  have h : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
  rw [h, Real.logb_pow, logb_two_two]
  norm_num

/-! ## 5. L1：二项式下界反演（题书 §4.1） -/

/-- **L1（下界反演）**：存在只依赖 `c` 的常数 `K > 1`、`C > 0` 与 `m₀`，使得对任意 `m ≥ m₀`、
任意满足二项式约束 `S_m ≤ ∑_{j≤k} C(N,j)`（`1 ≤ k`，`N ≤ m^c + 4m`）的 `k`，都有
`k ≥ hm/D - C m/L²`，其中 `h = log₂6`、`L = log₂m`、`D = (c-1)L + log₂L`。 -/
theorem lower_from_binomial {c : ℝ} (hc : 1 < c) :
    ∃ (K C : ℝ) (m0 : ℕ), 1 < K ∧ 0 < C ∧
      ∀ (m k N : ℕ), m0 ≤ m →
        1 ≤ k →
        (3 : ℝ) ^ m * ((2 : ℝ) ^ m - 1) ≤ ∑ j ∈ Finset.range (k + 1), (N.choose j : ℝ) →
        (N : ℝ) ≤ (m : ℝ) ^ c + 4 * (m : ℝ) →
        (Real.logb 2 6 /
            ((c - 1) * Real.logb 2 (m : ℝ) + Real.logb 2 (Real.logb 2 (m : ℝ)))
          - C / (Real.logb 2 (m : ℝ)) ^ 2) * (m : ℝ) ≤ (k : ℝ) := by
  set a : ℝ := c - 1 with hadef
  have ha : 0 < a := by rw [hadef]; linarith
  have hh : 0 < Real.logb 2 6 := logb_two_six_pos
  have ha2 : 0 < a ^ 2 := pow_pos ha 2
  set K : ℝ := 2 + |Real.logb 2 (2 * Real.exp 1 * a / Real.logb 2 6)| with hKdef
  have hKabs : 0 ≤ |Real.logb 2 (2 * Real.exp 1 * a / Real.logb 2 6)| := abs_nonneg _
  have hK1 : 1 < K := by rw [hKdef]; linarith
  have hK2 : 2 ≤ K := by rw [hKdef]; linarith
  have hKpos : 0 < K := lt_trans one_pos hK1
  have hKlog : Real.logb 2 (2 * Real.exp 1 * a / Real.logb 2 6) ≤ K - 1 := by
    have h1 := le_abs_self (Real.logb 2 (2 * Real.exp 1 * a / Real.logb 2 6))
    rw [hKdef]
    linarith
  obtain ⟨m0L, hm0L⟩ := exists_m0_logb_ge (max 2 (max (8 * K / a) ((32 / a) ^ 2)))
  obtain ⟨m0S, hm0S⟩ := exists_m0_sqrt_ge (16 * a / Real.logb 2 6) (by positivity)
  obtain ⟨m0R, hm0R⟩ := exists_m0_rpow_ge a ha 16 (by norm_num)
  refine ⟨K, Real.logb 2 6 * K / a ^ 2, max 1 (max m0L (max m0S m0R)), hK1, ?_, ?_⟩
  · exact div_pos (mul_pos hh hKpos) ha2
  · intro m k N hm0 hk hS hN
    have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm0
    have hmL : m0L ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm0)
    have hmS : m0S ≤ m :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm0))
    have hmR : m0R ≤ m :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm0))
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm1)
    have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    set L : ℝ := Real.logb 2 (m : ℝ) with hLdef
    set D : ℝ := a * L + Real.logb 2 L with hDdef
    have hTL : max 2 (max (8 * K / a) ((32 / a) ^ 2)) ≤ L := hm0L m hmL
    have hL2 : 2 ≤ L := le_trans (le_max_left _ _) hTL
    have hLpos : 0 < L := by linarith
    have hL1 : 1 ≤ L := by linarith
    have hLlogpos : 0 < Real.logb 2 L := Real.logb_pos one_lt_two_real (by linarith)
    have hLlog0 : 0 ≤ Real.logb 2 L := le_of_lt hLlogpos
    have h8K : 8 * K / a ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hTL
    have h32 : (32 / a) ^ 2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hTL
    have hm_a : (16 : ℝ) ≤ (m : ℝ) ^ a := hm0R m hmR
    have hm_a_pos : (0 : ℝ) < (m : ℝ) ^ a := Real.rpow_pos_of_pos hmpos a
    have haL4 : 4 ≤ a * L := by
      have hlog16 : Real.logb 2 (16 : ℝ) = 4 := by
        have h : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        rw [h, Real.logb_pow, logb_two_two]
        norm_num
      have hmono :=
        (Real.logb_le_logb one_lt_two_real (by norm_num : (0 : ℝ) < 16) hm_a_pos).mpr hm_a
      rw [hlog16, logb_two_rpow hmpos a, ← hLdef] at hmono
      exact hmono
    have hDpos : 0 < D := by rw [hDdef]; nlinarith [haL4, hLlog0]
    have hD2 : 2 ≤ D := by rw [hDdef]; nlinarith [haL4, hLlog0]
    have hlogL : Real.logb 2 L ≤ a * L / 8 := by
      have h4sqrt : Real.logb 2 L ≤ 4 * Real.sqrt L := logb_two_le_four_sqrt hL1
      have hsqrtL : 32 / a ≤ Real.sqrt L := by
        have hsq : Real.sqrt ((32 / a) ^ 2) = 32 / a := Real.sqrt_sq (by positivity)
        rw [← hsq]
        exact Real.sqrt_le_sqrt h32
      have h4 : 4 * Real.sqrt L ≤ a * L / 8 := by
        have hspos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
        have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (le_of_lt hLpos)
        have h32le : 32 ≤ a * Real.sqrt L := by
          have h := mul_le_mul_of_nonneg_left hsqrtL ha.le
          have heq : a * (32 / a) = 32 := by field_simp
          rw [heq] at h
          exact h
        nlinarith [h32le, hsq, hspos]
      linarith
    have hKaL8 : K ≤ a * L / 8 := by
      have h8K' : 8 * K ≤ L * a := by
        rw [div_le_iff₀ ha] at h8K
        linarith
      linarith
    have haL_hm : a * L ≤ Real.logb 2 6 * (m : ℝ) / 4 := by
      have hlogm : L ≤ 4 * Real.sqrt (m : ℝ) := by
        rw [hLdef]
        exact logb_two_le_four_sqrt hm1'
      have hsqrtm : 16 * a / Real.logb 2 6 ≤ Real.sqrt (m : ℝ) := hm0S m hmS
      have hsqm : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hmpos)
      have h16 : 16 * a ≤ Real.logb 2 6 * Real.sqrt (m : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hsqrtm (le_of_lt hh)
        have heq : Real.logb 2 6 * (16 * a / Real.logb 2 6) = 16 * a := by field_simp
        rw [heq] at h
        exact h
      have hmul : 16 * a * Real.sqrt (m : ℝ)
          ≤ Real.logb 2 6 * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by
        calc 16 * a * Real.sqrt (m : ℝ)
            ≤ Real.logb 2 6 * Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
              mul_le_mul_of_nonneg_right h16 (Real.sqrt_nonneg _)
          _ = Real.logb 2 6 * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by ring
      rw [hsqm] at hmul
      have h4 : 4 * a * Real.sqrt (m : ℝ) ≤ Real.logb 2 6 * (m : ℝ) / 4 := by
        linarith
      have := mul_le_mul_of_nonneg_left hlogm ha.le
      linarith
    have hm_ge2 : 2 ≤ Real.logb 2 6 * (m : ℝ) := by
      nlinarith [two_lt_logb_two_six, hm1']
    have hm_pos' : 0 < Real.logb 2 6 * (m : ℝ) := by positivity
    have hDK_lt : D + K < Real.logb 2 6 * (m : ℝ) := by
      rw [hDdef]
      have h3 : a * L + Real.logb 2 L + K ≤ a * L + a * L / 8 + a * L / 8 := by
        linarith [hlogL, hKaL8]
      have h4 : a * L + a * L / 8 + a * L / 8 ≤ 5 * (Real.logb 2 6 * (m : ℝ)) / 16 := by
        linarith [haL_hm]
      have h5 : 5 * (Real.logb 2 6 * (m : ℝ)) / 16 < Real.logb 2 6 * (m : ℝ) := by
        linarith [hm_pos']
      linarith
    have hDKpos : 0 < D + K := by linarith [hDpos]
    have hk0pos : 0 < Real.logb 2 6 * (m : ℝ) / (D + K) := by positivity
    have hk0_gt1 : 1 < Real.logb 2 6 * (m : ℝ) / (D + K) := by
      rw [lt_div_iff₀ hDKpos]
      simpa using hDK_lt
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have hS3 : (3 : ℝ) ≤ (3 : ℝ) ^ m * ((2 : ℝ) ^ m - 1) := by
        have h3m : (3 : ℝ) ≤ (3 : ℝ) ^ m := by
          calc (3 : ℝ) = (3 : ℝ) ^ 1 := by norm_num
            _ ≤ (3 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm1
        have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m - 1 := by
          have h := two_le_two_pow hm1
          linarith
        nlinarith [h3m, h2m]
      have hle : (3 : ℝ) ≤ (2 : ℝ) ^ N :=
        le_trans hS3 (le_trans hS (sum_choose_le_two_pow' (N := N) (k := k)))
      rcases Nat.eq_zero_or_pos N with h | h
      · rw [h] at hle
        norm_num at hle
      · exact_mod_cast h
    have hlogY :
        Real.logb 2 (Real.exp 1 * (N : ℝ) / (Real.logb 2 6 * (m : ℝ) / (D + K)))
          ≤ D + K - 1 := by
      have hYpos : 0 < Real.exp 1 * (N : ℝ) / (Real.logb 2 6 * (m : ℝ) / (D + K)) :=
        div_pos (mul_pos (Real.exp_pos 1) hNpos) hk0pos
      have hNmlt : (N : ℝ) ≤ ((m : ℝ) ^ a + 4) * (m : ℝ) := by
        have hrp : (m : ℝ) ^ c = (m : ℝ) ^ a * (m : ℝ) := by
          have h := Real.rpow_add hmpos a 1
          rw [show a + 1 = c from by rw [hadef]; ring, Real.rpow_one] at h
          exact h
        calc (N : ℝ) ≤ (m : ℝ) ^ c + 4 * (m : ℝ) := hN
          _ = ((m : ℝ) ^ a + 4) * (m : ℝ) := by rw [hrp]; ring
      have hden : (0 : ℝ) < Real.logb 2 6 * (m : ℝ) := by positivity
      have hYeq : Real.exp 1 * (N : ℝ) / (Real.logb 2 6 * (m : ℝ) / (D + K))
          = Real.exp 1 * (N : ℝ) * (D + K) / (Real.logb 2 6 * (m : ℝ)) := by
        field_simp
      have hnum1 : Real.exp 1 * (N : ℝ) * (D + K)
          ≤ Real.exp 1 * (((m : ℝ) ^ a + 4) * (m : ℝ)) * (D + K) := by
        have h1 : Real.exp 1 * (N : ℝ) ≤ Real.exp 1 * (((m : ℝ) ^ a + 4) * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hNmlt (le_of_lt (Real.exp_pos 1))
        exact mul_le_mul_of_nonneg_right h1 (le_of_lt hDKpos)
      have hY1 : Real.exp 1 * (N : ℝ) / (Real.logb 2 6 * (m : ℝ) / (D + K))
          ≤ Real.exp 1 * ((m : ℝ) ^ a + 4) * (D + K) / Real.logb 2 6 := by
        have hS1 : Real.exp 1 * (N : ℝ) * (D + K) / (Real.logb 2 6 * (m : ℝ))
            ≤ Real.exp 1 * (((m : ℝ) ^ a + 4) * (m : ℝ)) * (D + K)
                / (Real.logb 2 6 * (m : ℝ)) := by
          rw [div_le_div_iff₀ hden hden]
          exact mul_le_mul_of_nonneg_right hnum1 (le_of_lt hden)
        have hS2 : Real.exp 1 * (((m : ℝ) ^ a + 4) * (m : ℝ)) * (D + K)
                / (Real.logb 2 6 * (m : ℝ))
            = Real.exp 1 * ((m : ℝ) ^ a + 4) * (D + K) / Real.logb 2 6 := by
          field_simp; try ring
        rw [hYeq]
        linarith [hS1, hS2]
      have hm4le : (m : ℝ) ^ a + 4 ≤ (5 / 4) * (m : ℝ) ^ a := by linarith [hm_a]
      have hDKle : D + K ≤ 5 * a * L / 4 := by
        rw [hDdef]
        nlinarith [hlogL, hKaL8]
      have hY2 : Real.exp 1 * ((m : ℝ) ^ a + 4) * (D + K) / Real.logb 2 6
          ≤ Real.exp 1 * ((5 / 4) * (m : ℝ) ^ a) * (5 * a * L / 4) / Real.logb 2 6 := by
        have hA5 : Real.exp 1 * ((m : ℝ) ^ a + 4) ≤ Real.exp 1 * ((5 / 4) * (m : ℝ) ^ a) :=
          mul_le_mul_of_nonneg_left hm4le (le_of_lt (Real.exp_pos 1))
        have hnum2 : Real.exp 1 * ((m : ℝ) ^ a + 4) * (D + K)
            ≤ Real.exp 1 * ((5 / 4) * (m : ℝ) ^ a) * (5 * a * L / 4) := by
          calc Real.exp 1 * ((m : ℝ) ^ a + 4) * (D + K)
              ≤ Real.exp 1 * ((5 / 4) * (m : ℝ) ^ a) * (D + K) :=
                mul_le_mul_of_nonneg_right hA5 (le_of_lt hDKpos)
            _ ≤ Real.exp 1 * ((5 / 4) * (m : ℝ) ^ a) * (5 * a * L / 4) :=
                mul_le_mul_of_nonneg_left hDKle (by positivity)
        rw [div_le_div_iff₀ hh hh]
        exact mul_le_mul_of_nonneg_right hnum2 (le_of_lt hh)
      have hm_gt1 : 1 < (m : ℝ) := by
        have hm4 : (4 : ℝ) ≤ (m : ℝ) := by
          have hmono : Real.logb 2 (4 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
            rw [logb_two_four]
            exact hL2
          exact (Real.logb_le_logb one_lt_two_real (by norm_num) hmpos).mp hmono
        linarith
      have hLlogpos' : 0 < Real.logb 2 (m : ℝ) := by rw [← hLdef]; exact hLpos
      have hpowD : (2 : ℝ) ^ D = ((m : ℝ) ^ a) * L := two_pow_D_eq hm_gt1 hLlogpos'
      have hY3 : Real.exp 1 * ((5 / 4) * (m : ℝ) ^ a) * (5 * a * L / 4) / Real.logb 2 6
          = (25 / 16) * ((Real.exp 1 * a / Real.logb 2 6) * (2 : ℝ) ^ D) := by
        rw [hpowD]
        field_simp; try ring
      have hcoef_pos : 0 < (Real.exp 1 * a / Real.logb 2 6) * (2 : ℝ) ^ D := by positivity
      have hY4 : (25 / 16) * ((Real.exp 1 * a / Real.logb 2 6) * (2 : ℝ) ^ D)
          ≤ 2 * ((Real.exp 1 * a / Real.logb 2 6) * (2 : ℝ) ^ D) := by linarith
      have hWpos : 0 < 2 * ((Real.exp 1 * a / Real.logb 2 6) * (2 : ℝ) ^ D) := by positivity
      have hmono := (Real.logb_le_logb one_lt_two_real hYpos hWpos).mpr
        (by linarith [hY1, hY2, hY3, hY4])
      have hWlog : Real.logb 2 (2 * ((Real.exp 1 * a / Real.logb 2 6) * (2 : ℝ) ^ D))
          = D + Real.logb 2 (2 * Real.exp 1 * a / Real.logb 2 6) := by
        rw [show 2 * ((Real.exp 1 * a / Real.logb 2 6) * (2 : ℝ) ^ D)
            = (2 * Real.exp 1 * a / Real.logb 2 6) * (2 : ℝ) ^ D from by ring]
        rw [Real.logb_mul (by positivity) (by positivity)]
        rw [Real.logb_rpow (by norm_num) (by norm_num)]
        ring
      rw [hWlog] at hmono
      linarith [hmono, hKlog]
    have hdiv_le :
        (Real.logb 2 6 / D - (Real.logb 2 6 * K / a ^ 2) / L ^ 2) * (m : ℝ)
          ≤ Real.logb 2 6 * (m : ℝ) / (D + K) := by
      have heq1 : Real.logb 2 6 * (m : ℝ) / D - Real.logb 2 6 * (m : ℝ) / (D + K)
          = Real.logb 2 6 * K * (m : ℝ) / (D * (D + K)) := by
        field_simp; try ring
      have hDprod : a ^ 2 * L ^ 2 ≤ D * (D + K) := by
        have h1 : a * L ≤ D := by rw [hDdef]; linarith [hLlog0]
        have h2 : 0 ≤ K := le_of_lt hKpos
        have haLnn : 0 ≤ a * L := by positivity
        nlinarith [h1, h2, haLnn]
      have hLsq_pos : 0 < a ^ 2 * L ^ 2 := by positivity
      have hDprod_pos : 0 < D * (D + K) := mul_pos hDpos hDKpos
      have hA_nonneg : 0 ≤ Real.logb 2 6 * K * (m : ℝ) := by positivity
      have hle2 : Real.logb 2 6 * K * (m : ℝ) / (D * (D + K))
          ≤ Real.logb 2 6 * K * (m : ℝ) / (a ^ 2 * L ^ 2) := by
        rw [div_le_div_iff₀ hDprod_pos hLsq_pos]
        exact mul_le_mul_of_nonneg_left hDprod hA_nonneg
      have htargetEq : (Real.logb 2 6 / D - (Real.logb 2 6 * K / a ^ 2) / L ^ 2) * (m : ℝ)
          = Real.logb 2 6 * (m : ℝ) / D - Real.logb 2 6 * K * (m : ℝ) / (a ^ 2 * L ^ 2) := by
        field_simp; try ring
      have hD' : Real.logb 2 6 * (m : ℝ) / D - Real.logb 2 6 * (m : ℝ) / (D + K)
          ≤ Real.logb 2 6 * K * (m : ℝ) / (a ^ 2 * L ^ 2) := by
        rw [heq1]
        exact hle2
      rw [htargetEq]
      linarith only [hD']
    by_cases hkN : k ≤ N
    · have hNlow : (m : ℝ) * Real.logb 2 6 - 1 ≤ (N : ℝ) :=
        hm_sub_one_le_N_of hm1 (le_trans hS (sum_choose_le_two_pow hkN))
      have hk0N : Real.logb 2 6 * (m : ℝ) / (D + K) ≤ (N : ℝ) := by
        have h1 : Real.logb 2 6 * (m : ℝ) / (D + K) ≤ Real.logb 2 6 * (m : ℝ) / 2 := by
          rw [div_le_div_iff₀ hDKpos (by norm_num : (0 : ℝ) < 2)]
          nlinarith [hD2, hm_pos']
        have h2 : Real.logb 2 6 * (m : ℝ) / 2 ≤ Real.logb 2 6 * (m : ℝ) - 1 := by
          linarith [hm_ge2, hm_pos']
        linarith
      have hnotlt : ¬ (k : ℝ) < Real.logb 2 6 * (m : ℝ) / (D + K) := by
        intro hlt
        have hk0le : (k : ℝ) ≤ Real.logb 2 6 * (m : ℝ) / (D + K) := le_of_lt hlt
        have hL := L_ineq_k0 hm1 hk hkN hk0le hk0N hk0pos hS
        have h2 : Real.logb 2 6 * (m : ℝ) / (D + K) *
            Real.logb 2 (Real.exp 1 * (N : ℝ) / (Real.logb 2 6 * (m : ℝ) / (D + K)))
            ≤ Real.logb 2 6 * (m : ℝ) / (D + K) * (D + K - 1) :=
          mul_le_mul_of_nonneg_left hlogY (le_of_lt hk0pos)
        have h3 : Real.logb 2 6 * (m : ℝ) / (D + K) * (D + K - 1)
            = Real.logb 2 6 * (m : ℝ) - Real.logb 2 6 * (m : ℝ) / (D + K) := by
          field_simp; try ring
        rw [h3] at h2
        linarith [hL, h2, hk0_gt1]
      have hk0le : Real.logb 2 6 * (m : ℝ) / (D + K) ≤ (k : ℝ) := le_of_not_gt hnotlt
      linarith only [hdiv_le, hk0le]
    · push_neg at hkN
      have hsum2 : (∑ j ∈ Finset.range (k + 1), (N.choose j : ℝ)) = (2 : ℝ) ^ N :=
        sum_choose_eq_two_pow_of_le (le_of_lt hkN)
      have hNlow : (m : ℝ) * Real.logb 2 6 - 1 ≤ (N : ℝ) :=
        hm_sub_one_le_N_of hm1 (le_trans hS (le_of_eq hsum2))
      have hkle : (N : ℝ) + 1 ≤ (k : ℝ) := by
        have hnk : N + 1 ≤ k := hkN
        exact_mod_cast hnk
      have htarget_hm2 :
          (Real.logb 2 6 / D - (Real.logb 2 6 * K / a ^ 2) / L ^ 2) * (m : ℝ)
            ≤ Real.logb 2 6 * (m : ℝ) / 2 := by
        have hCle : 0 ≤ (Real.logb 2 6 * K / a ^ 2) / L ^ 2 := by positivity
        have h1 : (Real.logb 2 6 / D - (Real.logb 2 6 * K / a ^ 2) / L ^ 2) * (m : ℝ)
            ≤ (Real.logb 2 6 / D) * (m : ℝ) := by
          have hsub := sub_le_self (Real.logb 2 6 / D) hCle
          exact mul_le_mul_of_nonneg_right hsub (le_of_lt hmpos)
        have h2 : (Real.logb 2 6 / D) * (m : ℝ) ≤ Real.logb 2 6 * (m : ℝ) / 2 := by
          have heq : (Real.logb 2 6 / D) * (m : ℝ) = Real.logb 2 6 * (m : ℝ) / D := by
            field_simp; try ring
          rw [heq, div_le_div_iff₀ hDpos (by norm_num : (0 : ℝ) < 2)]
          nlinarith [hD2, hm_pos']
        linarith
      have htarget_le_hm :
          (Real.logb 2 6 / D - (Real.logb 2 6 * K / a ^ 2) / L ^ 2) * (m : ℝ)
            ≤ Real.logb 2 6 * (m : ℝ) - 1 := by
        linarith [htarget_hm2, hm_ge2]
      linarith

/-! ## 6. L2：上界块宽估计（题书 §3、§4.2） -/

/-- 换底：`log₃ W = log₂ W / log₂ 3`。 -/
private lemma logb_three_eq_div (W : ℝ) :
    Real.logb 3 W = Real.logb 2 W / Real.logb 2 3 := by
  have h2 : Real.log 2 ≠ 0 := by
    have := Real.log_two_gt_d9
    linarith
  have h3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [show Real.logb 3 W = Real.log W / Real.log 3 from (Real.log_div_log).symm,
    show Real.logb 2 W = Real.log W / Real.log 2 from (Real.log_div_log).symm,
    show Real.logb 2 3 = Real.log 3 / Real.log 2 from (Real.log_div_log).symm]
  field_simp; try ring

/-- 平移除法差估计：`m ≥ 0`、`D > 0`、`|δ| ≤ D/4` ⇒
`m/(D+δ) ≤ m/D + 2|δ| m / D²`。 -/
private lemma div_shift_bound {m D δ : ℝ} (hm : 0 ≤ m) (hD : 0 < D)
    (hδ : |δ| ≤ D / 4) :
    m / (D + δ) ≤ m / D + 2 * |δ| * m / D ^ 2 := by
  have hDδ : 0 < D + δ := by nlinarith [neg_abs_le δ, abs_nonneg δ]
  have hden : 0 < D * (D + δ) := mul_pos hD hDδ
  have hden2 : 0 < D * (D / 2) := mul_pos hD (by linarith)
  have hkey : m / (D + δ) - m / D = -(m * δ) / (D * (D + δ)) := by
    field_simp; try ring
  have h1 : -(m * δ) ≤ m * |δ| := by nlinarith [neg_abs_le δ, abs_nonneg δ]
  have h2 : -(m * δ) / (D * (D + δ)) ≤ m * |δ| / (D * (D + δ)) :=
    div_le_div_of_nonneg_right h1 (le_of_lt hden)
  have h3 : m * |δ| / (D * (D + δ)) ≤ m * |δ| / (D * (D / 2)) := by
    apply div_le_div_of_nonneg_left (by positivity) hden2
    have hle : D / 2 ≤ D + δ := by nlinarith [neg_abs_le δ, abs_nonneg δ]
    exact mul_le_mul_of_nonneg_left hle (le_of_lt hD)
  have h4 : m * |δ| / (D * (D / 2)) = 2 * |δ| * m / D ^ 2 := by
    field_simp; try ring
  linarith

/-- **L2（上界块宽）**：取 `W = η m^a L`（`η = a/(4h)`，`a = c-1`，`h = log₂6`，`L = log₂m`），
`D = aL + log₂L`，`s₁ = ⌊log₃W⌋`、`s₂ = ⌊log₂W⌋`，两种块数 `kᵢ = ⌈m/sᵢ⌉`，则
`k₁ + k₂ ≤ hm/D + C m/L²`。 -/
theorem upper_block_count {c : ℝ} (hc : 1 < c) :
    ∃ C : ℝ, 0 < C ∧
      ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
        let L := Real.logb 2 (m : ℝ)
        let D := (c - 1) * L + Real.logb 2 L
        let W := (c - 1) / (4 * Real.logb 2 6) * (m : ℝ) ^ (c - 1) * L
        let s1 := Nat.floor (Real.logb 3 W)
        let s2 := Nat.floor (Real.logb 2 W)
        let k1 := Nat.ceil ((m : ℝ) / (s1 : ℝ))
        let k2 := Nat.ceil ((m : ℝ) / (s2 : ℝ))
        (k1 : ℝ) + (k2 : ℝ) ≤
          Real.logb 2 6 * (m : ℝ) / D + C * (m : ℝ) / L ^ 2 := by
  set a : ℝ := c - 1 with hadef
  set h : ℝ := Real.logb 2 6 with hhdef
  have ha : 0 < a := by rw [hadef]; linarith
  have hh : 0 < h := by rw [hhdef]; exact logb_two_six_pos
  have hv : 0 < Real.logb 2 3 := Real.logb_pos one_lt_two_real (by norm_num)
  set η : ℝ := a / (4 * h) with hηdef
  have hηpos : 0 < η := by rw [hηdef]; positivity
  set δ2 : ℝ := Real.logb 2 η - 1 with hδ2def
  set δ1 : ℝ := Real.logb 2 η - Real.logb 2 3 with hδ1def
  set C1 : ℝ := 2 * Real.logb 2 3 * |δ1| / a ^ 2 with hC1def
  set C2 : ℝ := 2 * |δ2| / a ^ 2 with hC2def
  set C : ℝ := 33 + C1 + C2 with hCdef
  have hCpos : 0 < C := by rw [hCdef]; positivity
  obtain ⟨m0, hm0⟩ :=
    exists_m0_logb_ge (max 2 (max (4 * |δ2| / a) (4 * |δ1| / a)))
  refine ⟨C, hCpos, max m0 1, fun m hm => ?_⟩
  dsimp only
  set L : ℝ := Real.logb 2 (m : ℝ) with hLdef
  set D : ℝ := a * L + Real.logb 2 L with hDdef
  set W : ℝ := η * (m : ℝ) ^ a * L with hWdef
  set s1 : ℕ := Nat.floor (Real.logb 3 W) with hs1def
  set s2 : ℕ := Nat.floor (Real.logb 2 W) with hs2def
  set k1 : ℕ := Nat.ceil ((m : ℝ) / (s1 : ℝ)) with hk1def
  set k2 : ℕ := Nat.ceil ((m : ℝ) / (s2 : ℝ)) with hk2def
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hm0' : m0 ≤ m := le_trans (le_max_left _ _) hm
  have hTL : max 2 (max (4 * |δ2| / a) (4 * |δ1| / a)) ≤ L := hm0 m hm0'
  have hL2 : 2 ≤ L := le_trans (le_max_left _ _) hTL
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLlog0 : 0 ≤ Real.logb 2 L := Real.logb_nonneg one_lt_two_real hL1
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm1)
  have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hDpos : 0 < D := by
    rw [hDdef]
    have : 0 < a * L := by positivity
    linarith
  have hDL : a * L ≤ D := by rw [hDdef]; linarith [hLlog0]
  have haLpos : 0 < a * L := by positivity
  have hDabs2 : |δ2| ≤ D / 4 := by
    have hT2 : 4 * |δ2| / a ≤ L :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hTL
    rw [div_le_iff₀ ha] at hT2
    rw [hDdef]
    nlinarith [hLlog0]
  have hDabs1 : |δ1| ≤ D / 4 := by
    have hT1 : 4 * |δ1| / a ≤ L :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hTL
    rw [div_le_iff₀ ha] at hT1
    rw [hDdef]
    nlinarith [hLlog0]
  have hDδ2pos : 0 < D + δ2 := by nlinarith [neg_abs_le δ2, abs_nonneg δ2, hDabs2]
  have hDδ1pos : 0 < D + δ1 := by nlinarith [neg_abs_le δ1, abs_nonneg δ1, hDabs1]
  have hWpos : 0 < W := by rw [hWdef]; positivity
  have hlog2W : Real.logb 2 W = D + Real.logb 2 η := by
    have hsplit : W = η * ((m : ℝ) ^ a * L) := by rw [hWdef]; ring
    rw [hsplit, Real.logb_mul hηpos.ne' (by positivity),
      Real.logb_mul (Real.rpow_pos_of_pos hmpos a).ne' hLpos.ne', logb_two_rpow hmpos a,
      hDdef]
    ring
  have hlog3W : Real.logb 3 W = (D + Real.logb 2 η) / Real.logb 2 3 := by
    rw [logb_three_eq_div, hlog2W]
  -- s2 的下界
  have hs2ub : Real.logb 2 W < (s2 : ℝ) + 1 := by
    rw [hs2def]
    exact Nat.lt_floor_add_one _
  have hs2lb : D + δ2 < (s2 : ℝ) := by
    rw [hlog2W] at hs2ub
    rw [hδ2def]
    linarith
  have hs2pos : 0 < (s2 : ℝ) := lt_trans hDδ2pos hs2lb
  -- s1 的下界
  have hs1ub : Real.logb 3 W < (s1 : ℝ) + 1 := by
    rw [hs1def]
    exact Nat.lt_floor_add_one _
  have hδ1eq : (D + Real.logb 2 η) / Real.logb 2 3 - 1 = (D + δ1) / Real.logb 2 3 := by
    rw [hδ1def]
    field_simp; try ring
  have hs1lb : (D + δ1) / Real.logb 2 3 < (s1 : ℝ) := by
    rw [hlog3W] at hs1ub
    rw [← hδ1eq]
    linarith
  have hs1pos : 0 < (s1 : ℝ) := lt_trans (div_pos hDδ1pos hv) hs1lb
  -- k 的上界
  have hk2ub : (k2 : ℝ) < (m : ℝ) / (s2 : ℝ) + 1 := by
    rw [hk2def]
    exact Nat.ceil_lt_add_one (div_nonneg (le_of_lt hmpos) (le_of_lt hs2pos))
  have hk1ub : (k1 : ℝ) < (m : ℝ) / (s1 : ℝ) + 1 := by
    rw [hk1def]
    exact Nat.ceil_lt_add_one (div_nonneg (le_of_lt hmpos) (le_of_lt hs1pos))
  have hrec2 : (m : ℝ) / (s2 : ℝ) ≤ (m : ℝ) / (D + δ2) := by
    apply div_le_div_of_nonneg_left (le_of_lt hmpos) hDδ2pos
    linarith [hs2lb]
  have hdb2 := div_shift_bound (m := (m : ℝ)) (D := D) (δ := δ2) (le_of_lt hmpos) hDpos hDabs2
  have hsq_le : (a * L) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (le_of_lt haLpos) hDL 2
  have hD2a2 : (m : ℝ) / D ^ 2 ≤ (m : ℝ) / (a ^ 2 * L ^ 2) := by
    apply div_le_div_of_nonneg_left (le_of_lt hmpos) (by positivity)
    nlinarith [hsq_le]
  have hterm2 : 2 * |δ2| * (m : ℝ) / D ^ 2 ≤ C2 * (m : ℝ) / L ^ 2 := by
    have hD2a2' : 2 * |δ2| * (m : ℝ) / D ^ 2 ≤ 2 * |δ2| * (m : ℝ) / (a ^ 2 * L ^ 2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith [hsq_le]
    have heq : 2 * |δ2| * (m : ℝ) / (a ^ 2 * L ^ 2) = C2 * (m : ℝ) / L ^ 2 := by
      rw [hC2def]
      field_simp; try ring
    linarith [hD2a2', heq]
  have hk2 : (k2 : ℝ) ≤ (m : ℝ) / D + C2 * (m : ℝ) / L ^ 2 + 1 := by
    linarith [hk2ub, hrec2, hdb2, hterm2]
  -- k1 的上界
  have hrec1 : (m : ℝ) / (s1 : ℝ) ≤ (m : ℝ) * Real.logb 2 3 / (D + δ1) := by
    have hsinv : (1 : ℝ) / (s1 : ℝ) ≤ Real.logb 2 3 / (D + δ1) := by
      have hpos : 0 < (D + δ1) / Real.logb 2 3 := div_pos hDδ1pos hv
      have h1 := one_div_le_one_div_of_le hpos hs1lb.le
      have heq : (1 : ℝ) / ((D + δ1) / Real.logb 2 3) = Real.logb 2 3 / (D + δ1) := by
        field_simp; try ring
      rwa [heq] at h1
    calc (m : ℝ) / (s1 : ℝ) = (m : ℝ) * ((1 : ℝ) / (s1 : ℝ)) := by ring
      _ ≤ (m : ℝ) * (Real.logb 2 3 / (D + δ1)) :=
          mul_le_mul_of_nonneg_left hsinv (le_of_lt hmpos)
      _ = (m : ℝ) * Real.logb 2 3 / (D + δ1) := by ring
  have hdb1 := div_shift_bound (m := (m : ℝ) * Real.logb 2 3) (D := D) (δ := δ1)
    (by positivity) hDpos hDabs1
  have hD2a1 : ((m : ℝ) * Real.logb 2 3) / D ^ 2 ≤ ((m : ℝ) * Real.logb 2 3) / (a ^ 2 * L ^ 2) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [hsq_le]
  have hterm1 : 2 * |δ1| * ((m : ℝ) * Real.logb 2 3) / D ^ 2 ≤ C1 * (m : ℝ) / L ^ 2 := by
    have hD2a1' : 2 * |δ1| * ((m : ℝ) * Real.logb 2 3) / D ^ 2
        ≤ 2 * |δ1| * ((m : ℝ) * Real.logb 2 3) / (a ^ 2 * L ^ 2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith [hsq_le]
    have heq : 2 * |δ1| * ((m : ℝ) * Real.logb 2 3) / (a ^ 2 * L ^ 2)
        = C1 * (m : ℝ) / L ^ 2 := by
      rw [hC1def]
      field_simp; try ring
    linarith [hD2a1', heq]
  have hk1 : (k1 : ℝ) ≤ (m : ℝ) * Real.logb 2 3 / D + C1 * (m : ℝ) / L ^ 2 + 1 := by
    linarith [hk1ub, hrec1, hdb1, hterm1]
  -- 收尾：常数项吸收
  have hL2le16 : L ^ 2 ≤ 16 * (m : ℝ) := by
    have hlogm : L ≤ 4 * Real.sqrt (m : ℝ) := by
      rw [hLdef]
      exact logb_two_le_four_sqrt hm1'
    have hsqm2 : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hmpos)
    have hLs : L ^ 2 ≤ (4 * Real.sqrt (m : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hLpos) hlogm 2
    have h4 : (4 * Real.sqrt (m : ℝ)) ^ 2 = 16 * (m : ℝ) := by
      rw [show (4 * Real.sqrt (m : ℝ)) ^ 2 = 16 * (Real.sqrt (m : ℝ)) ^ 2 from by ring, hsqm2]
    linarith [hLs, h4]
  have hratio : (1 : ℝ) / 16 ≤ (m : ℝ) / L ^ 2 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < L ^ 2)]
    nlinarith [hL2le16]
  have h2le : (2 : ℝ) ≤ 33 * (m : ℝ) / L ^ 2 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < L ^ 2)]
    nlinarith [hL2le16]
  have hsix : Real.logb 2 3 + 1 = Real.logb 2 6 := logb_two_six.symm
  have hcomb : (m : ℝ) * Real.logb 2 3 / D + (m : ℝ) / D = Real.logb 2 6 * (m : ℝ) / D := by
    rw [← hsix]
    field_simp; try ring
  have hCexp : C * (m : ℝ) / L ^ 2
      = 33 * (m : ℝ) / L ^ 2 + C1 * (m : ℝ) / L ^ 2 + C2 * (m : ℝ) / L ^ 2 := by
    rw [hCdef]
    ring
  have hstep : ((m : ℝ) * Real.logb 2 3 / D + C1 * (m : ℝ) / L ^ 2 + 1) +
      ((m : ℝ) / D + C2 * (m : ℝ) / L ^ 2 + 1)
      ≤ Real.logb 2 6 * (m : ℝ) / D + C * (m : ℝ) / L ^ 2 := by
    rw [← hcomb, hCexp]
    linarith only [h2le]
  calc (k1 : ℝ) + (k2 : ℝ)
      ≤ ((m : ℝ) * Real.logb 2 3 / D + C1 * (m : ℝ) / L ^ 2 + 1) +
          ((m : ℝ) / D + C2 * (m : ℝ) / L ^ 2 + 1) := by linarith only [hk1, hk2]
    _ ≤ Real.logb 2 6 * (m : ℝ) / D + C * (m : ℝ) / L ^ 2 := hstep
/-! ## 7. L3：预算复核（题书 §4.2 末） -/

/-- **L3（预算复核）**：`(b(W+1)+2)/m^c → hη/a = 1/4 < 1`，故充分大时整数预算可行。 -/
theorem budget_ok {c : ℝ} (hc : 1 < c) :
    ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
      let L : ℝ := Real.logb 2 (m : ℝ)
      let W : ℝ := (c - 1) / (4 * Real.logb 2 6) * (m : ℝ) ^ (c - 1) * L
      let k1 : ℕ := Nat.ceil ((m : ℝ) / ((Nat.floor (Real.logb 3 W) : ℕ) : ℝ))
      let k2 : ℕ := Nat.ceil ((m : ℝ) / ((Nat.floor (Real.logb 2 W) : ℕ) : ℝ))
      ((k1 + k2 : ℕ) : ℝ) * (W + 1) + 2 ≤ (m : ℝ) ^ c := by
  set a : ℝ := c - 1 with hadef
  set h : ℝ := Real.logb 2 6 with hhdef
  have ha : 0 < a := by rw [hadef]; linarith
  have hh : 0 < h := by rw [hhdef]; exact logb_two_six_pos
  set η : ℝ := a / (4 * h) with hηdef
  have hηpos : 0 < η := by rw [hηdef]; positivity
  obtain ⟨C, hCpos, m0u, hupper⟩ := upper_block_count hc
  obtain ⟨m0L, hm0L⟩ :=
    exists_m0_logb_ge (max 1 (max (4 * (h / a + C)) (4 * (η * C))))
  obtain ⟨m0R, hm0R⟩ := exists_m0_rpow_ge a ha 16 (by norm_num)
  refine ⟨max 1 (max (max m0u m0L) m0R), fun m hm => ?_⟩
  dsimp only
  set L : ℝ := Real.logb 2 (m : ℝ) with hLdef
  set D : ℝ := a * L + Real.logb 2 L with hDdef
  set W : ℝ := η * (m : ℝ) ^ a * L with hWdef
  set s1 : ℕ := Nat.floor (Real.logb 3 W) with hs1def
  set s2 : ℕ := Nat.floor (Real.logb 2 W) with hs2def
  set k1 : ℕ := Nat.ceil ((m : ℝ) / (s1 : ℝ)) with hk1def
  set k2 : ℕ := Nat.ceil ((m : ℝ) / (s2 : ℝ)) with hk2def
  have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
  have hm0u' : m0u ≤ m :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm))
  have hm0L' : m0L ≤ m :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm))
  have hm0R' : m0R ≤ m :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm1)
  have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hTL : max 1 (max (4 * (h / a + C)) (4 * (η * C))) ≤ L := hm0L m hm0L'
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hTL
  have hLpos : 0 < L := by linarith
  have hthr1 : 4 * (h / a + C) ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hTL
  have hthr2 : 4 * (η * C) ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hTL
  have hm_a16 : (16 : ℝ) ≤ (m : ℝ) ^ a := hm0R m hm0R'
  have hDpos : 0 < D := by
    rw [hDdef]
    have hlog0 : 0 ≤ Real.logb 2 L := Real.logb_nonneg one_lt_two_real hL1
    have : 0 < a * L := by positivity
    linarith
  have hDL : a * L ≤ D := by
    rw [hDdef]
    have hlog0 : 0 ≤ Real.logb 2 L := Real.logb_nonneg one_lt_two_real hL1
    linarith
  have hWpos : 0 < W := by rw [hWdef]; positivity
  have hc_div : (m : ℝ) ^ c = (m : ℝ) ^ a * (m : ℝ) := by
    have h1 := Real.rpow_add hmpos a 1
    rw [show a + 1 = c from by rw [hadef]; ring, Real.rpow_one] at h1
    exact h1
  -- 由 L2 的上界得到 b := k1 + k2 的显式估计
  have hb : (k1 : ℝ) + (k2 : ℝ)
      ≤ Real.logb 2 6 * (m : ℝ) / D + C * (m : ℝ) / L ^ 2 := by
    have hu := hupper m hm0u'
    dsimp only at hu
    rw [hk1def, hs1def, hk2def, hs2def, hWdef, hDdef, hηdef, hadef, hhdef, hLdef]
    exact hu
  have hb1 : (k1 : ℝ) + (k2 : ℝ) ≤ (h / a) * ((m : ℝ) / L) + C * (m : ℝ) / L ^ 2 := by
    have hkey1 : Real.logb 2 6 * (m : ℝ) / D ≤ (h / a) * ((m : ℝ) / L) := by
      have h1 : Real.logb 2 6 * (m : ℝ) / D ≤ Real.logb 2 6 * (m : ℝ) / (a * L) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity) hDL
      have h2 : Real.logb 2 6 * (m : ℝ) / (a * L) = (h / a) * ((m : ℝ) / L) := by
        rw [hhdef]
        field_simp; try ring
      linarith [h1, h2]
    linarith [hb, hkey1]
  have hb_shift : (k1 : ℝ) + (k2 : ℝ)
      ≤ (m : ℝ) * ((h / a) / L + C / L ^ 2) := by
    have he : (h / a) * ((m : ℝ) / L) + C * (m : ℝ) / L ^ 2
        = (m : ℝ) * ((h / a) / L + C / L ^ 2) := by ring
    linarith [hb1, he]
  -- b ≤ m^c / 4
  have hbound : (h / a) / L + C / L ^ 2 ≤ (m : ℝ) ^ a / 4 := by
    have hCL : C / L ^ 2 ≤ C / L := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hLsq : L ≤ L ^ 2 := by nlinarith [hL1, hLpos]
      exact mul_le_mul_of_nonneg_left hLsq (le_of_lt hCpos)
    have hsum : (h / a) / L + C / L ^ 2 ≤ (h / a + C) / L := by
      have he : (h / a + C) / L = (h / a) / L + C / L := by ring
      linarith [hCL, he]
    have hquarter : (h / a + C) / L ≤ 1 / 4 := by
      rw [div_le_iff₀ hLpos]
      linarith [hthr1]
    have h16 : (1 : ℝ) / 4 ≤ (m : ℝ) ^ a / 4 := by linarith [hm_a16]
    linarith
  have hb2 : (k1 : ℝ) + (k2 : ℝ) ≤ (m : ℝ) ^ c / 4 := by
    have h1 : (k1 : ℝ) + (k2 : ℝ) ≤ (m : ℝ) * ((m : ℝ) ^ a / 4) := by
      have := mul_le_mul_of_nonneg_left hbound (le_of_lt hmpos)
      linarith [hb_shift, this]
    rw [hc_div]
    linarith [h1]
  -- b · W ≤ m^c / 2
  have hbW : ((k1 : ℝ) + (k2 : ℝ)) * W ≤ (m : ℝ) ^ c / 2 := by
    have hW1 : ((k1 : ℝ) + (k2 : ℝ)) * W
        ≤ (m : ℝ) * ((h / a) / L + C / L ^ 2) * (η * (m : ℝ) ^ a * L) := by
      have h1 := mul_le_mul_of_nonneg_right hb_shift (le_of_lt hWpos)
      rw [hWdef] at h1 ⊢
      linarith [h1]
    have hEq : (m : ℝ) * ((h / a) / L + C / L ^ 2) * (η * (m : ℝ) ^ a * L)
        = η * (m : ℝ) ^ c * ((h / a) + C / L) := by
      rw [hc_div]
      field_simp; try ring
    have hcoef : η * ((h / a) + C / L) ≤ 1 / 2 := by
      have h1 : η * (h / a) = 1 / 4 := by
        rw [hηdef]
        field_simp; try ring
      have h2 : η * C / L ≤ 1 / 4 := by
        rw [div_le_iff₀ hLpos]
        linarith [hthr2]
      have h3 : η * ((h / a) + C / L) = η * (h / a) + η * C / L := by ring
      linarith [h1, h2, h3]
    have h4 : (m : ℝ) ^ c * (η * ((h / a) + C / L)) ≤ (m : ℝ) ^ c * (1 / 2) :=
      mul_le_mul_of_nonneg_left hcoef (le_of_lt (Real.rpow_pos_of_pos hmpos c))
    calc ((k1 : ℝ) + (k2 : ℝ)) * W
        ≤ (m : ℝ) * ((h / a) / L + C / L ^ 2) * (η * (m : ℝ) ^ a * L) := hW1
      _ = η * (m : ℝ) ^ c * ((h / a) + C / L) := hEq
      _ = (m : ℝ) ^ c * (η * ((h / a) + C / L)) := by ring
      _ ≤ (m : ℝ) ^ c * (1 / 2) := h4
      _ = (m : ℝ) ^ c / 2 := by ring
  -- 常数项 2 ≤ m^c/4
  have h2le : (2 : ℝ) ≤ (m : ℝ) ^ c / 4 := by
    rw [hc_div]
    nlinarith [hm_a16, hm1']
  have hcast : (((k1 + k2 : ℕ)) : ℝ) = (k1 : ℝ) + (k2 : ℝ) := by push_cast; ring
  have hexp : (((k1 : ℝ) + (k2 : ℝ)) * (W + 1))
      = ((k1 : ℝ) + (k2 : ℝ)) * W + ((k1 : ℝ) + (k2 : ℝ)) := by ring
  calc ((k1 + k2 : ℕ) : ℝ) * (W + 1) + 2
      = ((k1 : ℝ) + (k2 : ℝ)) * W + ((k1 : ℝ) + (k2 : ℝ)) + 2 := by rw [hcast, hexp]
    _ ≤ (m : ℝ) ^ c := by linarith [hbW, hb2, h2le]
/-! ## 8. L4：比值夹逼（题书 §4.3） -/

/-- `log₂ L ≤ a L / 8`（`L ≥ (8/a)²` 时）。 -/
private lemma logb_two_logb_le_eighth {a L : ℝ} (ha : 0 < a) (hLpos : 0 < L)
    (hL1 : 1 ≤ L) (h32 : (32 / a) ^ 2 ≤ L) : Real.logb 2 L ≤ a * L / 8 := by
  have h4sqrt : Real.logb 2 L ≤ 4 * Real.sqrt L := logb_two_le_four_sqrt hL1
  have hsqrtL : 32 / a ≤ Real.sqrt L := by
    have hsq : Real.sqrt ((32 / a) ^ 2) = 32 / a := Real.sqrt_sq (by positivity)
    rw [← hsq]
    exact Real.sqrt_le_sqrt h32
  have h4 : 4 * Real.sqrt L ≤ a * L / 8 := by
    have hspos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
    have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (le_of_lt hLpos)
    have h32le : 32 ≤ a * Real.sqrt L := by
      have h := mul_le_mul_of_nonneg_left hsqrtL ha.le
      have heq : a * (32 / a) = 32 := by field_simp
      rwa [heq] at h
    nlinarith [h32le, hsq, hspos]
  linarith

/-- **L4（比值夹逼）**：两条被 `hm/D ± C m/L²` 夹住的数列，其比值趋于 `1`。 -/
theorem ratio_tendsto_one {b1 bs : ℕ → ℝ} {c C : ℝ} (hc : 1 < c) (hC : 0 < C)
    (hle : ∀ᶠ (m : ℕ) in Filter.atTop, bs m ≤ b1 m)
    (hlow : ∀ᶠ (m : ℕ) in Filter.atTop,
      (Real.logb 2 6 / ((c - 1) * Real.logb 2 (m : ℝ) + Real.logb 2 (Real.logb 2 (m : ℝ)))
        - C / (Real.logb 2 (m : ℝ)) ^ 2) * (m : ℝ) ≤ bs m)
    (hup : ∀ᶠ (m : ℕ) in Filter.atTop,
      b1 m ≤ (Real.logb 2 6 / ((c - 1) * Real.logb 2 (m : ℝ) + Real.logb 2 (Real.logb 2 (m : ℝ)))
        + C / (Real.logb 2 (m : ℝ)) ^ 2) * (m : ℝ)) :
    Filter.Tendsto (fun m : ℕ => b1 m / bs m) Filter.atTop (nhds 1) := by
  set a : ℝ := c - 1 with hadef
  have ha : 0 < a := by rw [hadef]; linarith
  set h : ℝ := Real.logb 2 6 with hhdef
  have hh : 0 < h := by rw [hhdef]; exact logb_two_six_pos
  have hT : ∀ᶠ m : ℕ in Filter.atTop,
      max 2 (max ((32 / a) ^ 2) (4 * a * C / h)) ≤ Real.logb 2 (m : ℝ) :=
    Filter.eventually_atTop.mpr (exists_m0_logb_ge _)
  have hkey : ∀ᶠ m : ℕ in Filter.atTop,
      0 ≤ b1 m / bs m - 1 ∧
        b1 m / bs m - 1 ≤ 8 * a * C / (h * Real.logb 2 (m : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), hT, hle, hlow, hup] with m hm1 hTL hle' hlow' hup'
    have hmpos : (0 : ℝ) < (m : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm1)
    set L : ℝ := Real.logb 2 (m : ℝ) with hLdef
    set D : ℝ := a * L + Real.logb 2 L with hDdef
    have hTL' : max 2 (max ((32 / a) ^ 2) (4 * a * C / h)) ≤ L := hTL
    have hL2 : 2 ≤ L := le_trans (le_max_left _ _) hTL'
    have hLpos : 0 < L := by linarith
    have hL1 : 1 ≤ L := by linarith
    have h32 : (32 / a) ^ 2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hTL'
    have h4aC : 4 * a * C / h ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hTL'
    have hLlog0 : 0 ≤ Real.logb 2 L := Real.logb_nonneg one_lt_two_real hL1
    have hlogL : Real.logb 2 L ≤ a * L / 8 := logb_two_logb_le_eighth ha hLpos hL1 h32
    have hDpos : 0 < D := by
      rw [hDdef]
      have : 0 < a * L := by positivity
      linarith
    have hDle : D ≤ 2 * a * L := by rw [hDdef]; nlinarith [hlogL]
    have hlow2 : (h / D - C / L ^ 2) * (m : ℝ) ≤ bs m := hlow'
    have hup2 : b1 m ≤ (h / D + C / L ^ 2) * (m : ℝ) := hup'
    -- 主项主导：C/L² ≤ h/(2D)
    have hCL : C / L ^ 2 ≤ h / (2 * D) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 2 * C * D ≤ 4 * a * C * L := by nlinarith [hDle]
      have h2 : 4 * a * C ≤ h * L := by
        rw [div_le_iff₀ hh] at h4aC
        linarith
      have h3 : 4 * a * C * L ≤ h * L ^ 2 := by nlinarith [h2, hLpos]
      linarith
    have hCLm : C * (m : ℝ) / L ^ 2 ≤ h * (m : ℝ) / (2 * D) := by
      have hh1 := mul_le_mul_of_nonneg_right hCL (le_of_lt hmpos)
      have e1 : C / L ^ 2 * (m : ℝ) = C * (m : ℝ) / L ^ 2 := by ring
      have e2 : h / (2 * D) * (m : ℝ) = h * (m : ℝ) / (2 * D) := by ring
      rwa [e1, e2] at hh1
    have hbase_pos : 0 < h * (m : ℝ) / (2 * D) := by positivity
    have hQlow : h * (m : ℝ) / (2 * D) ≤ (h / D - C / L ^ 2) * (m : ℝ) := by
      have e : (h / D - C / L ^ 2) * (m : ℝ) = h * (m : ℝ) / D - C * (m : ℝ) / L ^ 2 := by ring
      have e2 : h * (m : ℝ) / D - h * (m : ℝ) / (2 * D) = h * (m : ℝ) / (2 * D) := by
        field_simp; try ring
      rw [e]
      linarith [hCLm, e2]
    have hbs_pos : 0 < bs m := lt_of_lt_of_le (lt_of_lt_of_le hbase_pos hQlow) hlow2
    have hble : bs m ≤ b1 m := hle'
    have hble1 : 1 ≤ b1 m / bs m := by
      rw [le_div_iff₀ hbs_pos]
      linarith
    have hb1sub : b1 m - bs m ≤ 2 * C * (m : ℝ) / L ^ 2 := by
      have e : (h / D + C / L ^ 2) * (m : ℝ) - (h / D - C / L ^ 2) * (m : ℝ)
          = 2 * C * (m : ℝ) / L ^ 2 := by ring
      linarith [hlow2, hup2, e]
    have hdiff_eq : b1 m / bs m - 1 = (b1 m - bs m) / bs m := by
      field_simp; try ring
    have hbound : b1 m / bs m - 1 ≤ 8 * a * C / (h * L) := by
      rw [hdiff_eq]
      have hstep1 : (b1 m - bs m) / bs m ≤ (2 * C * (m : ℝ) / L ^ 2) / bs m :=
        div_le_div_of_nonneg_right hb1sub (le_of_lt hbs_pos)
      have hXnn : 0 ≤ 2 * C * (m : ℝ) / L ^ 2 := by positivity
      have hstep2 : (2 * C * (m : ℝ) / L ^ 2) / bs m
          ≤ (2 * C * (m : ℝ) / L ^ 2) / (h * (m : ℝ) / (2 * D)) :=
        div_le_div_of_nonneg_left hXnn hbase_pos (le_trans hQlow hlow2)
      have heq : (2 * C * (m : ℝ) / L ^ 2) / (h * (m : ℝ) / (2 * D))
          = 4 * C * D / (h * L ^ 2) := by
        field_simp; try ring
      have hstep3 : 4 * C * D / (h * L ^ 2) ≤ 8 * a * C / (h * L) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : 4 * C * D ≤ 8 * a * C * L := by nlinarith [hDle]
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (mul_pos hh hLpos))
        nlinarith [h2]
      linarith [hstep1, hstep2, heq, hstep3]
    exact ⟨by linarith [hble1], hbound⟩
  -- 上界趋于 0
  have hlogatTop : Filter.Tendsto (fun m : ℕ => Real.logb 2 (m : ℝ)) Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop one_lt_two_real).comp tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun m : ℕ => (Real.logb 2 (m : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hlogatTop
  have hbound_tendsto :
      Filter.Tendsto (fun m : ℕ => 8 * a * C / (h * Real.logb 2 (m : ℝ))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun m : ℕ => (8 * a * C / h) * ((Real.logb 2 (m : ℝ))⁻¹))
        Filter.atTop (nhds 0) := by
      have := hinv.const_mul (8 * a * C / h)
      simpa using this
    refine h1.congr' ?_
    filter_upwards with m
    field_simp; try ring
  have hdiff_zero :
      Filter.Tendsto (fun m : ℕ => b1 m / bs m - 1) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tendsto
      (hkey.mono (fun m h => h.1)) (hkey.mono (fun m h => h.2))
  have hratio : Filter.Tendsto (fun m : ℕ => (b1 m / bs m - 1) + 1) Filter.atTop (nhds (0 + 1)) :=
    hdiff_zero.add tendsto_const_nhds
  have hnhds : nhds (1 : ℝ) = nhds (0 + 1) := by norm_num
  rw [hnhds]
  refine hratio.congr' ?_
  filter_upwards with m
  ring
end MathlibEnv.V5
