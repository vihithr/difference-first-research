/-
# MathlibEnv.V6.GradMoments

L5 / L6：梯度的有限阶矩能否分开两个世界？

三位立方体 `{±1}^3` 上的两个世界（用 `Side n = Fin n → Bool`，`false ↦ +1`）：

* 世界 P：`Y = χ_[n](X)`（标签完全由奇偶决定）；
* 世界 Q：`X` 均匀、`Y` 为独立公平符号。

打分 `a = θ · φ`，`φ = (χ_J)_{|J| ≤ r}` 含常数（`r < n`），单样本损失
`ℓ = ln(1 + e^{-Ya})`。本模块把 `plan_v6/dl_oracle.py` 的精确分数结论形式化：

* L5a：任何允许打分与全奇偶正交（`l5_population_loss_orthogonal`），
  因而两世界在每个参数值上总体损失相同（`l5_population_loss_equal`，实数版）；
* L5b：`θ = 0` 处 `g_J = -Y χ_J / 2`；`k` 阶随机梯度矩差为零当且仅当
  `k` 奇且所取子集对称差为全集（`l5_moment_gap`）；第一个可见阶数是
  `k_* = min{k 奇 : k r ≥ n}`（`l5_visible_iff`、`l5_first_visible_order`），
  三位一阶情形 `k_* = 3`（`kStar_three_one`）；
* L5b 精确值：三阶矩差 `= -1/8`（`l5_third_gap`）；
* L6：若第三坐标权重取 `ln 3`，则 `tanh(a/2)` 恰为 `χ_3 / 2`（`tanh_ln3_half`
  把超越数部分隔离掉），于是两坐标二阶协方差差 `= -1/4`（`l6_covariance_gap`）；
  有放回 `b` 个样本的批均值协方差差 `= -1/(4b)`（`l6_covariance_gap_batch`，
  归约 `batchSecond_gap`：批平均把信号按 `1/b` 稀释）。

全部用 `ℤ` / `ℚ` 的精确有限和；除 `tanh_ln3_half`（单点超越等式）外不出现超越函数。
-/
import MathlibEnv.V6.Core

open Finset
open scoped BigOperators

namespace MathlibEnv.V6

set_option maxHeartbeats 2000000

/-! ## 1　V6 符号与特征的桥接 -/

/-- `sgn` 与 V4 的 `signBit` 是同一个字面定义。 -/
theorem sgn_eq_signBit {n : ℕ} (x : Side n) (i : Fin n) :
    sgn x i = MathlibEnv.V4.signBit (x i) := rfl

/-- V6 的 `chi` 就是 V4 的 `character`。 -/
theorem chi_eq_character {n : ℕ} (T : Finset (Fin n)) (x : Side n) :
    chi T x = MathlibEnv.V4.character T x := by
  rw [chi_unfold, MathlibEnv.V4.character_eq_prod]
  exact Finset.prod_congr rfl fun i _ => sgn_eq_signBit x i

/-- V6 的 `chi` 就是 V4 的 `chi`（以 `suppZ` 为指数的形式）。 -/
theorem chi_eq_v4chi {n : ℕ} (T : Finset (Fin n)) (x : Side n) :
    chi T x = MathlibEnv.V4.chi (MathlibEnv.V4.suppZ T) x := by
  rw [chi_eq_character]
  rfl

/-- 空支撑的特征恒为 `1`。 -/
@[simp] theorem chi_empty {n : ℕ} (x : Side n) : chi (∅ : Finset (Fin n)) x = 1 := by
  rw [chi_unfold]
  simp

/-- 单点支撑的特征取值 `±1`。 -/
theorem chi_singleton_eq_one_or_neg_one {n : ℕ} (i : Fin n) (x : Side n) :
    chi {i} x = 1 ∨ chi {i} x = -1 := by
  rw [chi_unfold, Finset.prod_singleton]
  unfold sgn
  cases x i <;> simp

/-- `±1` 的有限乘积仍为 `±1`。 -/
theorem prod_signBit_eq_one_or_neg_one {n : ℕ} (s : Finset (Fin n)) (x : Side n) :
    (∏ i ∈ s, MathlibEnv.V4.signBit (x i)) = 1 ∨
      (∏ i ∈ s, MathlibEnv.V4.signBit (x i)) = -1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      rcases ih with h | h
      · rw [h, mul_one]
        exact MathlibEnv.V4.signBit_eq_one_or_neg_one (x a)
      · rw [h, mul_neg_one]
        rcases MathlibEnv.V4.signBit_eq_one_or_neg_one (x a) with h' | h'
        · rw [h']; norm_num
        · rw [h']; norm_num

/-- 全奇偶 `χ_[n]` 取 `±1`。 -/
theorem chi_univ_eq_one_or_neg_one {n : ℕ} (x : Side n) :
    chi Finset.univ x = 1 ∨ chi Finset.univ x = -1 := by
  have h : (∏ i ∈ Finset.univ, sgn x i) = ∏ i ∈ Finset.univ, MathlibEnv.V4.signBit (x i) :=
    Finset.prod_congr rfl (fun i _ => sgn_eq_signBit x i)
  rw [chi_unfold, h]
  exact prod_signBit_eq_one_or_neg_one _ x

/-- `suppZ` 在 `Finset (Fin n)` 上单射。 -/
theorem suppZ_inj {n : ℕ} {S T : Finset (Fin n)}
    (h : MathlibEnv.V4.suppZ S = MathlibEnv.V4.suppZ T) : S = T := by
  ext i
  have hh := congr_fun h i
  rw [MathlibEnv.V4.suppZ_apply, MathlibEnv.V4.suppZ_apply] at hh
  constructor
  · intro hi
    by_contra hT
    rw [if_pos hi, if_neg hT] at hh
    exact absurd hh (by decide)
  · intro hi
    by_contra hS
    rw [if_neg hS, if_pos hi] at hh
    exact absurd hh.symm (by decide)

/-- `signBit` 的平方为 `1`（有理数版）。 -/
theorem signBit_sq_Q {n : ℕ} (z : Side n × Bool) :
    (MathlibEnv.V4.signBit z.2 : ℚ) * (MathlibEnv.V4.signBit z.2 : ℚ) = 1 := by
  rw [← Int.cast_mul, MathlibEnv.V4.signBit_mul_self]
  norm_num

/-! ## 2　立方体上的 Walsh 正交性 -/

/-- 特征的标准正交性（整数版）：`T = S` 时为 `2^n`，否则为 `0`。 -/
theorem sum_chi_mul_chi_Z {n : ℕ} (T S : Finset (Fin n)) :
    ∑ x : Side n, chi T x * chi S x = if T = S then (2 : ℤ) ^ n else 0 := by
  have hconv : (∑ x : Side n, chi T x * chi S x) =
      ∑ x : Side n, MathlibEnv.V4.chi (MathlibEnv.V4.suppZ T) x *
        MathlibEnv.V4.chi (MathlibEnv.V4.suppZ S) x :=
    Finset.sum_congr rfl (fun x _ => by rw [chi_eq_v4chi T x, chi_eq_v4chi S x])
  rw [hconv, MathlibEnv.V4.sum_chi_mul_chi]
  have hiff : (MathlibEnv.V4.suppZ T = MathlibEnv.V4.suppZ S) ↔ T = S :=
    ⟨fun hh => suppZ_inj hh, fun hh => by rw [hh]⟩
  by_cases h : T = S
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun hh => h (hiff.mp hh)), if_neg h]

/-- 单个特征在立方体上的和：空支撑为 `2^n`，否则为 `0`。 -/
theorem sum_chi_Z {n : ℕ} (S : Finset (Fin n)) :
    ∑ x : Side n, chi S x = if S = ∅ then (2 : ℤ) ^ n else 0 := by
  have hconv : (∑ x : Side n, chi S x) =
      ∑ x : Side n, MathlibEnv.V4.chi (MathlibEnv.V4.suppZ S) x :=
    Finset.sum_congr rfl (fun x _ => chi_eq_v4chi S x)
  rw [hconv, MathlibEnv.V4.sum_chi]
  by_cases h : S = ∅
  · rw [MathlibEnv.V4.suppZ_eq_zero_iff.mpr h, if_pos rfl, if_pos h]
  · rw [if_neg h]
    rw [if_neg]
    exact fun hh => h (MathlibEnv.V4.suppZ_eq_zero_iff.mp hh)

/-- 有理数版：`∑_x χ_S(x)`。 -/
theorem sum_chi_Q {n : ℕ} (S : Finset (Fin n)) :
    ∑ x : Side n, (chi S x : ℚ) = if S = ∅ then (2 : ℚ) ^ n else 0 := by
  have hL : (∑ x : Side n, (chi S x : ℚ)) = ((∑ x : Side n, chi S x : ℤ) : ℚ) := by
    rw [Int.cast_sum]
  rw [hL, sum_chi_Z]
  by_cases hS : S = ∅
  · rw [if_pos hS, if_pos hS]
    push_cast
    norm_num
  · rw [if_neg hS, if_neg hS]
    norm_num

/-- 有理数版：`∑_x χ_T(x) χ_S(x)`。 -/
theorem sum_chi_mul_chi_Q {n : ℕ} (T S : Finset (Fin n)) :
    ∑ x : Side n, (chi T x : ℚ) * (chi S x : ℚ) = if T = S then (2 : ℚ) ^ n else 0 := by
  have hL : (∑ x : Side n, (chi T x : ℚ) * (chi S x : ℚ)) =
      ((∑ x : Side n, chi T x * chi S x : ℤ) : ℚ) := by
    rw [Int.cast_sum]
    exact Finset.sum_congr rfl (fun x _ => by push_cast; ring)
  rw [hL, sum_chi_mul_chi_Z]
  by_cases hTS : T = S
  · rw [if_pos hTS, if_pos hTS]
    push_cast
    norm_num
  · rw [if_neg hTS, if_neg hTS]
    norm_num

/-- `∑_x χ_[n](x) χ_S(x)`：`S = [n]` 时为 `2^n`。 -/
theorem sum_chi_univ_mul_Q {n : ℕ} (S : Finset (Fin n)) :
    ∑ x : Side n, (chi Finset.univ x : ℚ) * (chi S x : ℚ) =
      if S = Finset.univ then (2 : ℚ) ^ n else 0 := by
  rw [sum_chi_mul_chi_Q]
  by_cases hS : S = Finset.univ
  · rw [if_pos hS.symm, if_pos hS]
  · rw [if_neg (fun hh => hS hh.symm), if_neg hS]

/-! ## 3　两个世界的权重与通用期望 -/

/-- 世界 P 的权重：`(1 + σ χ_[n](x)) / 2 / 2^n`（`σ = ±1` 时它正是示性函数）。 -/
noncomputable def worldP (n : ℕ) (z : Side n × Bool) : ℚ :=
  (1 + (MathlibEnv.V4.signBit z.2 : ℚ) * (chi Finset.univ z.1 : ℚ)) / 2 / 2 ^ n

/-- 世界 Q 的权重：`X` 均匀、`Y` 独立公平。 -/
noncomputable def worldQ (n : ℕ) (_z : Side n × Bool) : ℚ :=
  (1 : ℚ) / 2 ^ (n + 1)

/-- 两世界权重之差（正是 P 相对 Q 的标签关联）。 -/
noncomputable def worldDiff (n : ℕ) (z : Side n × Bool) : ℚ :=
  (MathlibEnv.V4.signBit z.2 : ℚ) * (chi Finset.univ z.1 : ℚ) / 2 / 2 ^ n

/-- 有限期望。 -/
noncomputable def expect {n : ℕ} (w : Side n × Bool → ℚ) (F : Side n × Bool → ℚ) : ℚ :=
  ∑ z, w z * F z

theorem worldDiff_eq {n : ℕ} (z : Side n × Bool) :
    worldP n z - worldQ n z = worldDiff n z := by
  unfold worldP worldQ worldDiff
  have hs := signBit_sq_Q z
  have hpow : ((2 : ℚ) ^ (n + 1)) = 2 * 2 ^ n := by rw [pow_succ]; ring
  rw [hpow]
  field_simp
  ring

/-- 任意观测量的两世界期望差等于对 `worldDiff` 求和。 -/
theorem expect_gap {n : ℕ} (F : Side n × Bool → ℚ) :
    expect (worldP n) F - expect (worldQ n) F = ∑ z, worldDiff n z * F z := by
  unfold expect
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun z _ => by rw [← worldDiff_eq]; ring)

/-- `worldDiff` 加权求和：把标签约束化成 `χ_[n]` 的因子。 -/
theorem sum_worldDiff_mul {n : ℕ} (G : Side n × Bool → ℚ) :
    ∑ z : Side n × Bool, worldDiff n z * G z =
      (1 / (2 * 2 ^ n)) *
        ∑ x : Side n,
          (chi Finset.univ x : ℚ) * (∑ σ : Bool, (MathlibEnv.V4.signBit σ : ℚ) * G (x, σ)) := by
  unfold worldDiff
  rw [Fintype.sum_prod_type]
  have hterm : ∀ x : Side n,
      (∑ σ : Bool,
          (MathlibEnv.V4.signBit σ : ℚ) * (chi Finset.univ x : ℚ) / 2 / 2 ^ n * G (x, σ)) =
        (1 / (2 * 2 ^ n)) *
          ((chi Finset.univ x : ℚ) * ∑ σ : Bool, (MathlibEnv.V4.signBit σ : ℚ) * G (x, σ)) := by
    intro x
    have h2 : (∑ σ : Bool,
          (MathlibEnv.V4.signBit σ : ℚ) * ((chi Finset.univ x : ℚ) * G (x, σ))) =
        (chi Finset.univ x : ℚ) * ∑ σ : Bool, (MathlibEnv.V4.signBit σ : ℚ) * G (x, σ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun σ _ => by ring)
    calc (∑ σ : Bool,
            (MathlibEnv.V4.signBit σ : ℚ) * (chi Finset.univ x : ℚ) / 2 / 2 ^ n * G (x, σ))
        = (1 / (2 * 2 ^ n)) *
            ∑ σ : Bool, (MathlibEnv.V4.signBit σ : ℚ) * ((chi Finset.univ x : ℚ) * G (x, σ)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun σ _ => by ring)
      _ = (1 / (2 * 2 ^ n)) *
            ((chi Finset.univ x : ℚ) * ∑ σ : Bool, (MathlibEnv.V4.signBit σ : ℚ) * G (x, σ)) := by
          rw [h2]
  simp_rw [hterm]
  rw [Finset.mul_sum]

/-! ### 3.1　`Bool` 上的权重和（`σ = ±1` 的两点求和） -/

/-- P 世界权重在标签上的和（无标签因子）。 -/
theorem sumBool_P (n : ℕ) (Y c : ℚ) :
    (∑ σ : Bool, (1 + (MathlibEnv.V4.signBit σ : ℚ) * Y) / 2 / 2 ^ n * c) = c / 2 ^ n := by
  rw [Fintype.sum_bool]
  simp only [MathlibEnv.V4.signBit_true, MathlibEnv.V4.signBit_false]
  field_simp
  ring

/-- P 世界权重在标签上的和（`c = 1` 的特例）。 -/
theorem sumBool_P_one (n : ℕ) (Y : ℚ) :
    (∑ σ : Bool, (1 + (MathlibEnv.V4.signBit σ : ℚ) * Y) / 2 / 2 ^ n) = 1 / 2 ^ n := by
  rw [Fintype.sum_bool]
  simp only [MathlibEnv.V4.signBit_true, MathlibEnv.V4.signBit_false]
  field_simp
  ring

/-- Q 世界权重在标签上的和（`c = 1` 的特例）。 -/
theorem sumBool_Q_one (n : ℕ) :
    (∑ _σ : Bool, (1 : ℚ) / 2 ^ (n + 1)) = 1 / 2 ^ n := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, pow_succ]
  field_simp
  ring

/-- P 世界权重在标签上的和（带一个标签因子）。 -/
theorem sumBool_P_label (n : ℕ) (Y c : ℚ) :
    (∑ σ : Bool, (1 + (MathlibEnv.V4.signBit σ : ℚ) * Y) / 2 / 2 ^ n *
      (MathlibEnv.V4.signBit σ : ℚ) * c) = (Y * c) / 2 ^ n := by
  rw [Fintype.sum_bool]
  simp only [MathlibEnv.V4.signBit_true, MathlibEnv.V4.signBit_false]
  field_simp
  ring

/-- Q 世界权重在标签上的和（无标签因子）。 -/
theorem sumBool_Q (n : ℕ) (c : ℚ) :
    (∑ _σ : Bool, (1 : ℚ) / 2 ^ (n + 1) * c) = c / 2 ^ n := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, pow_succ]
  field_simp
  ring

/-- Q 世界权重在标签上的和（带一个标签因子）：公平符号使关联消失。 -/
theorem sumBool_Q_label (n : ℕ) (c : ℚ) :
    (∑ σ : Bool, (1 : ℚ) / 2 ^ (n + 1) * (MathlibEnv.V4.signBit σ : ℚ) * c) = 0 := by
  have h0 : (∑ σ : Bool, (MathlibEnv.V4.signBit σ : ℚ)) = 0 := by
    rw [Fintype.sum_bool]
    simp only [MathlibEnv.V4.signBit_true, MathlibEnv.V4.signBit_false]
    norm_num
  rw [show (∑ σ : Bool, (1 : ℚ) / 2 ^ (n + 1) * (MathlibEnv.V4.signBit σ : ℚ) * c) =
      ((1 : ℚ) / 2 ^ (n + 1) * c) * ∑ σ : Bool, (MathlibEnv.V4.signBit σ : ℚ) from by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun σ _ => by ring)]
  rw [h0, mul_zero]

/-- 世界 P 下与标签无关的观测量：均匀平均。 -/
theorem expect_worldP_of_x {n : ℕ} (F : Side n → ℚ) :
    expect (worldP n) (fun z => F z.1) = (1 / 2 ^ n) * ∑ x : Side n, F x := by
  unfold expect worldP
  rw [Fintype.sum_prod_type]
  have hterm : ∀ x : Side n,
      (∑ σ : Bool, (1 + (MathlibEnv.V4.signBit σ : ℚ) * (chi Finset.univ x : ℚ)) / 2 / 2 ^ n *
        F x) = (1 / 2 ^ n) * F x := by
    intro x
    rw [sumBool_P]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]

/-- 世界 Q 下与标签无关的观测量：均匀平均。 -/
theorem expect_worldQ_of_x {n : ℕ} (F : Side n → ℚ) :
    expect (worldQ n) (fun z => F z.1) = (1 / 2 ^ n) * ∑ x : Side n, F x := by
  unfold expect worldQ
  rw [Fintype.sum_prod_type]
  have hterm : ∀ x : Side n,
      (∑ _σ : Bool, (1 : ℚ) / 2 ^ (n + 1) * F x) = (1 / 2 ^ n) * F x := by
    intro x
    rw [sumBool_Q]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]

/-- 世界 P 下标签与观测量的关联。 -/
theorem expect_worldP_label_of_x {n : ℕ} (F : Side n → ℚ) :
    expect (worldP n) (fun z => (MathlibEnv.V4.signBit z.2 : ℚ) * F z.1) =
      (1 / 2 ^ n) * ∑ x : Side n, (chi Finset.univ x : ℚ) * F x := by
  unfold expect worldP
  rw [Fintype.sum_prod_type]
  have hterm : ∀ x : Side n,
      (∑ σ : Bool, (1 + (MathlibEnv.V4.signBit σ : ℚ) * (chi Finset.univ x : ℚ)) / 2 / 2 ^ n *
        ((MathlibEnv.V4.signBit σ : ℚ) * F x)) =
        (1 / 2 ^ n) * ((chi Finset.univ x : ℚ) * F x) := by
    intro x
    rw [show (∑ σ : Bool, (1 + (MathlibEnv.V4.signBit σ : ℚ) * (chi Finset.univ x : ℚ)) / 2 / 2 ^ n *
        ((MathlibEnv.V4.signBit σ : ℚ) * F x)) =
        ∑ σ : Bool, (1 + (MathlibEnv.V4.signBit σ : ℚ) * (chi Finset.univ x : ℚ)) / 2 / 2 ^ n *
          (MathlibEnv.V4.signBit σ : ℚ) * F x from
      Finset.sum_congr rfl (fun σ _ => by ring)]
    rw [sumBool_P_label]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]

/-- 世界 Q 下标签与观测量独立。 -/
theorem expect_worldQ_label_of_x {n : ℕ} (F : Side n → ℚ) :
    expect (worldQ n) (fun z => (MathlibEnv.V4.signBit z.2 : ℚ) * F z.1) = 0 := by
  unfold expect worldQ
  rw [Fintype.sum_prod_type]
  have hterm : ∀ x : Side n,
      (∑ σ : Bool, (1 : ℚ) / 2 ^ (n + 1) * ((MathlibEnv.V4.signBit σ : ℚ) * F x)) = 0 := by
    intro x
    rw [show (∑ σ : Bool, (1 : ℚ) / 2 ^ (n + 1) * ((MathlibEnv.V4.signBit σ : ℚ) * F x)) =
        ∑ σ : Bool, (1 : ℚ) / 2 ^ (n + 1) * (MathlibEnv.V4.signBit σ : ℚ) * F x from
      Finset.sum_congr rfl (fun σ _ => by ring)]
    rw [sumBool_Q_label]
  simp_rw [hterm]
  rw [Finset.sum_const_zero]

/-- 世界 P 下 `E_P[χ_S] = [S = ∅]`。 -/
theorem expect_worldP_chi {n : ℕ} (S : Finset (Fin n)) :
    expect (worldP n) (fun z => (chi S z.1 : ℚ)) = if S = ∅ then 1 else 0 := by
  have h := expect_worldP_of_x (n := n) (F := fun x : Side n => (chi S x : ℚ))
  rw [h, sum_chi_Q]
  by_cases hS : S = ∅
  · rw [if_pos hS, if_pos hS]
    field_simp
  · rw [if_neg hS, if_neg hS]
    ring

/-- 世界 P 下 `E_P[σ χ_S] = [S = [n]]`。 -/
theorem expect_worldP_label_chi {n : ℕ} (S : Finset (Fin n)) :
    expect (worldP n) (fun z => (MathlibEnv.V4.signBit z.2 : ℚ) * (chi S z.1 : ℚ)) =
      if S = Finset.univ then 1 else 0 := by
  have h := expect_worldP_label_of_x (n := n) (F := fun x : Side n => (chi S x : ℚ))
  rw [h, sum_chi_univ_mul_Q]
  by_cases hS : S = Finset.univ
  · rw [if_pos hS, if_pos hS]
    field_simp
  · rw [if_neg hS, if_neg hS]
    ring

/-- 世界 Q 下 `E_Q[χ_S] = [S = ∅]`（与 P 相同）。 -/
theorem expect_worldQ_chi {n : ℕ} (S : Finset (Fin n)) :
    expect (worldQ n) (fun z => (chi S z.1 : ℚ)) = if S = ∅ then 1 else 0 := by
  have h := expect_worldQ_of_x (n := n) (F := fun x : Side n => (chi S x : ℚ))
  rw [h, sum_chi_Q]
  by_cases hS : S = ∅
  · rw [if_pos hS, if_pos hS]
    field_simp
  · rw [if_neg hS, if_neg hS]
    ring

/-- 世界 Q 下 `E_Q[σ χ_S] = 0`。 -/
theorem expect_worldQ_label_chi {n : ℕ} (S : Finset (Fin n)) :
    expect (worldQ n) (fun z => (MathlibEnv.V4.signBit z.2 : ℚ) * (chi S z.1 : ℚ)) = 0 :=
  expect_worldQ_label_of_x (n := n) (F := fun x : Side n => (chi S x : ℚ))

/-- 两个世界权重各自总和为 1。 -/
theorem sum_worldP (n : ℕ) : ∑ z : Side n × Bool, worldP n z = 1 := by
  unfold worldP
  rw [Fintype.sum_prod_type]
  have hterm : ∀ x : Side n,
      (∑ σ : Bool, (1 + (MathlibEnv.V4.signBit σ : ℚ) * (chi Finset.univ x : ℚ)) / 2 / 2 ^ n) =
        (1 : ℚ) / 2 ^ n := by
    intro x
    exact sumBool_P_one n (chi Finset.univ x)
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, MathlibEnv.V4.card_cube, nsmul_eq_mul]
  push_cast
  field_simp

theorem sum_worldQ (n : ℕ) : ∑ z : Side n × Bool, worldQ n z = 1 := by
  unfold worldQ
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, MathlibEnv.V4.card_cube,
    Fintype.card_bool, nsmul_eq_mul]
  push_cast
  rw [pow_succ]
  field_simp
  try ring

/-! ## 4　允许打分与总体正交性（L5a） -/

/-- 允许的指标族 `φ`：所有 `|J| ≤ r` 的 Walsh 特征（含常数 `χ_∅ = 1`）。 -/
def allowedFamily (n r : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun J => J.card ≤ r)

/-- 允许打分 `a = θ · φ`。 -/
noncomputable def score {n : ℕ} (r : ℕ) (θ : Finset (Fin n) → ℚ) (x : Side n) : ℚ :=
  ∑ J ∈ allowedFamily n r, θ J * (chi J x : ℚ)

/-- **L5a**：任何允许打分都与全奇偶 `χ_[n]` 正交：`∑_x χ_[n](x) a(x) = 0`。 -/
theorem l5_population_loss_orthogonal {n r : ℕ} (hr : r < n) (θ : Finset (Fin n) → ℚ) :
    ∑ x : Side n, (chi Finset.univ x : ℚ) * score r θ x = 0 := by
  unfold score
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun J hJ => ?_)
  have hcard : J.card ≤ r := (Finset.mem_filter.mp hJ).2
  have hne : J ≠ Finset.univ := by
    intro h
    have hc : J.card = n := by rw [h, Finset.card_univ, Fintype.card_fin]
    omega
  have hsum : (∑ x : Side n, (chi Finset.univ x : ℚ) * (chi J x : ℚ)) = 0 := by
    rw [sum_chi_univ_mul_Q, if_neg hne]
  rw [show (∑ x : Side n, (chi Finset.univ x : ℚ) * (θ J * (chi J x : ℚ))) =
      θ J * ∑ x : Side n, (chi Finset.univ x : ℚ) * (chi J x : ℚ) from by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ => by ring)]
  rw [hsum, mul_zero]

/-- 单样本 logistic 损失（自然对数）：`ℓ(y,a) = ln(1 + e^{-y a})`。 -/
noncomputable def logLoss (y a : ℝ) : ℝ := Real.log (1 + Real.exp (-(y * a)))

/-- `ℓ(1,a) - ℓ(-1,a) = -a`（成对反对称）。 -/
theorem logLoss_pair_sub (a : ℝ) : logLoss 1 a - logLoss (-1) a = -a := by
  unfold logLoss
  simp only [one_mul, neg_neg]
  have hkey : 1 + Real.exp (-a) = Real.exp (-a) * (1 + Real.exp a) := by
    rw [mul_add, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    ring
  have h2 : (0 : ℝ) < 1 + Real.exp a := by positivity
  have h1 : (0 : ℝ) < Real.exp (-a) := Real.exp_pos _
  rw [show (-1 * a : ℝ) = -a from by ring]
  rw [hkey, Real.log_mul (ne_of_gt h1) (ne_of_gt h2), Real.log_exp]
  ring

/-- **L5a（实数版）**：两世界在每个参数值上的总体损失相同。 -/
theorem l5_population_loss_equal {n r : ℕ} (hr : r < n) (θ : Finset (Fin n) → ℚ) :
    (∑ x : Side n, logLoss (chi Finset.univ x : ℝ) ((score r θ x : ℚ) : ℝ)) =
      ∑ x : Side n,
        (logLoss 1 ((score r θ x : ℚ) : ℝ) + logLoss (-1) ((score r θ x : ℚ) : ℝ)) / 2 := by
  have horth : (∑ x : Side n, ((chi Finset.univ x : ℝ) * ((score r θ x : ℚ) : ℝ))) = 0 := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (l5_population_loss_orthogonal hr θ)
    push_cast at h
    exact h
  have hterm : ∀ x : Side n,
      logLoss (chi Finset.univ x : ℝ) ((score r θ x : ℚ) : ℝ) -
        (logLoss 1 ((score r θ x : ℚ) : ℝ) + logLoss (-1) ((score r θ x : ℚ) : ℝ)) / 2 =
      -(((chi Finset.univ x : ℝ) * ((score r θ x : ℚ) : ℝ)) / 2) := by
    intro x
    have hy : (chi Finset.univ x : ℝ) = 1 ∨ (chi Finset.univ x : ℝ) = -1 := by
      rcases chi_univ_eq_one_or_neg_one x with h | h
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr (by exact_mod_cast h)
    have hp := logLoss_pair_sub ((score r θ x : ℚ) : ℝ)
    rcases hy with h | h
    · rw [h]; linarith
    · rw [h]; linarith
  have hzero : (∑ x : Side n,
      (logLoss (chi Finset.univ x : ℝ) ((score r θ x : ℚ) : ℝ) -
        (logLoss 1 ((score r θ x : ℚ) : ℝ) + logLoss (-1) ((score r θ x : ℚ) : ℝ)) / 2)) = 0 := by
    simp_rw [hterm]
    rw [show (∑ x : Side n, -(((chi Finset.univ x : ℝ) * ((score r θ x : ℚ) : ℝ)) / 2)) =
        -((1 / 2) * ∑ x : Side n, ((chi Finset.univ x : ℝ) * ((score r θ x : ℚ) : ℝ))) from by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun x _ => by ring)]
    rw [horth, mul_zero, neg_zero]
  rw [Finset.sum_sub_distrib] at hzero
  linarith

/-! ## 5　`θ = 0` 处的单样本梯度与随机梯度矩（L5b） -/

/-- 单样本 logistic 梯度的第 `J` 坐标：`g_J = (tanh(a/2) - Y) χ_J / 2`。 -/
noncomputable def gradTau {n : ℕ} (τ : Side n → ℚ) (J : Finset (Fin n))
    (z : Side n × Bool) : ℚ :=
  (τ z.1 - (MathlibEnv.V4.signBit z.2 : ℚ)) * (chi J z.1 : ℚ) / 2

/-- `θ = 0` 处 `g_J = -Y χ_J / 2`。 -/
theorem gradTau_zero {n : ℕ} (J : Finset (Fin n)) (z : Side n × Bool) :
    gradTau (fun _ => 0) J z = -(MathlibEnv.V4.signBit z.2 : ℚ) * (chi J z.1 : ℚ) / 2 := by
  unfold gradTau
  ring

/-- 允许的指标元组：每个子集大小不超过 `r`。 -/
def allowedTuple {n : ℕ} (r : ℕ) {k : ℕ} (J : Fin k → Finset (Fin n)) : Prop :=
  ∀ i, (J i).card ≤ r

/-- `k` 个指标子集的对称差支撑。 -/
noncomputable def xorSupp {n : ℕ} {k : ℕ} (J : Fin k → Finset (Fin n)) : Finset (Fin n) :=
  MathlibEnv.V4.supportZ (∑ i : Fin k, MathlibEnv.V4.suppZ (J i))

/-- 特征的乘积等于对称差支撑的特征。 -/
theorem prod_chi_eq_chi_xor {n k : ℕ} (J : Fin k → Finset (Fin n)) (x : Side n) :
    (∏ i : Fin k, chi (J i) x) = chi (xorSupp J) x := by
  have h1 : (∏ i : Fin k, chi (J i) x) = ∏ i : Fin k, MathlibEnv.V4.character (J i) x :=
    Finset.prod_congr rfl (fun i _ => chi_eq_character (J i) x)
  rw [h1]
  have h2 := MathlibEnv.V4.prod_character_eq_chi_sum' (fun i : Fin k => J i) Finset.univ x
  rw [h2]
  have hR : chi (xorSupp J) x = MathlibEnv.V4.chi (∑ i : Fin k, MathlibEnv.V4.suppZ (J i)) x := by
    rw [chi_eq_v4chi]
    unfold xorSupp
    rw [MathlibEnv.V4.suppZ_supportZ]
  rw [hR]

/-- 有理数版的乘法合并：`∏ χ_{J_i} = χ_{⊕ J_i}`。 -/
theorem prod_chi_eq_chi_xor_Q {n k : ℕ} (J : Fin k → Finset (Fin n)) (x : Side n) :
    (∏ i : Fin k, (chi (J i) x : ℚ)) = (chi (xorSupp J) x : ℚ) := by
  have h := congrArg (fun t : ℤ => (t : ℚ)) (prod_chi_eq_chi_xor J x)
  push_cast at h
  exact h

/-- `k` 阶随机梯度矩（`θ = 0`，允许同一个随机梯度向量内坐标重复）。 -/
noncomputable def gradMoment {n : ℕ} (w : Side n × Bool → ℚ) (k : ℕ)
    (J : Fin k → Finset (Fin n)) : ℚ :=
  ∑ z, w z * ∏ i : Fin k, gradTau (fun _ => 0) (J i) z

/-- `(-s/2)^2 = 1/4`，`s = ±1`。 -/
theorem gradTau_zero_sq {n : ℕ} (z : Side n × Bool) :
    (-(MathlibEnv.V4.signBit z.2 : ℚ) / 2) ^ 2 = 1 / 4 := by
  have hs := signBit_sq_Q z
  calc (-(MathlibEnv.V4.signBit z.2 : ℚ) / 2) ^ 2
      = ((MathlibEnv.V4.signBit z.2 : ℚ) * (MathlibEnv.V4.signBit z.2 : ℚ)) / 4 := by ring
    _ = 1 / 4 := by rw [hs]

/-- `(1/2)^(2t+1) = (1/2) (1/4)^t`。 -/
theorem half_pow_odd (t : ℕ) : ((1 : ℚ) / 2) ^ (2 * t + 1) = (1 / 2) * ((1 : ℚ) / 4) ^ t := by
  rw [pow_succ, pow_mul]
  norm_num
  ring

/-- 偶阶矩化成与标签无关的立方体和。 -/
theorem gradMoment_even {n : ℕ} (w : Side n × Bool → ℚ) (t : ℕ)
    (J : Fin (2 * t) → Finset (Fin n)) :
    gradMoment w (2 * t) J = ((1 : ℚ) / 4) ^ t * expect w (fun z => (chi (xorSupp J) z.1 : ℚ)) := by
  unfold gradMoment expect
  have hprod : ∀ z : Side n × Bool,
      (∏ i : Fin (2 * t), gradTau (fun _ => 0) (J i) z) =
        (-(MathlibEnv.V4.signBit z.2 : ℚ) / 2) ^ (2 * t) * (chi (xorSupp J) z.1 : ℚ) := by
    intro z
    have hstep : ∀ i : Fin (2 * t), gradTau (fun _ => 0) (J i) z =
        (-(MathlibEnv.V4.signBit z.2 : ℚ) / 2) * (chi (J i) z.1 : ℚ) := by
      intro i
      unfold gradTau
      ring
    simp_rw [hstep]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      prod_chi_eq_chi_xor_Q, pow_mul]
  simp_rw [hprod]
  have h4 : ∀ z : Side n × Bool,
      (-(MathlibEnv.V4.signBit z.2 : ℚ) / 2) ^ (2 * t) = ((1 : ℚ) / 4) ^ t := by
    intro z
    rw [pow_mul, gradTau_zero_sq]
  simp_rw [h4]
  rw [show (∑ z : Side n × Bool, w z * (((1 : ℚ) / 4) ^ t * (chi (xorSupp J) z.1 : ℚ))) =
      ∑ z : Side n × Bool, ((1 : ℚ) / 4) ^ t * (w z * (chi (xorSupp J) z.1 : ℚ)) from
    Finset.sum_congr rfl (fun z _ => by ring)]
  rw [← Finset.mul_sum]

/-- 奇阶矩化成与标签线性相关的立方体和。 -/
theorem gradMoment_odd {n : ℕ} (w : Side n × Bool → ℚ) (t : ℕ)
    (J : Fin (2 * t + 1) → Finset (Fin n)) :
    gradMoment w (2 * t + 1) J =
      -(((1 : ℚ) / 2) ^ (2 * t + 1)) *
        expect w (fun z => (MathlibEnv.V4.signBit z.2 : ℚ) * (chi (xorSupp J) z.1 : ℚ)) := by
  unfold gradMoment expect
  have hprod : ∀ z : Side n × Bool,
      (∏ i : Fin (2 * t + 1), gradTau (fun _ => 0) (J i) z) =
        (-(MathlibEnv.V4.signBit z.2 : ℚ) / 2) ^ (2 * t + 1) * (chi (xorSupp J) z.1 : ℚ) := by
    intro z
    have hstep : ∀ i : Fin (2 * t + 1), gradTau (fun _ => 0) (J i) z =
        (-(MathlibEnv.V4.signBit z.2 : ℚ) / 2) * (chi (J i) z.1 : ℚ) := by
      intro i
      unfold gradTau
      ring
    simp_rw [hstep]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      prod_chi_eq_chi_xor_Q]
  simp_rw [hprod]
  have hodd : ∀ z : Side n × Bool,
      (-(MathlibEnv.V4.signBit z.2 : ℚ) / 2) ^ (2 * t + 1) =
        -(((1 : ℚ) / 2) ^ (2 * t + 1)) * (MathlibEnv.V4.signBit z.2 : ℚ) := by
    intro z
    have h2 : (-(MathlibEnv.V4.signBit z.2 : ℚ) / 2) ^ 2 = 1 / 4 := gradTau_zero_sq z
    calc (-(MathlibEnv.V4.signBit z.2 : ℚ) / 2) ^ (2 * t + 1)
        = (-(MathlibEnv.V4.signBit z.2 : ℚ) / 2) ^ (2 * t) *
            (-(MathlibEnv.V4.signBit z.2 : ℚ) / 2) := by rw [pow_succ]
      _ = ((-(MathlibEnv.V4.signBit z.2 : ℚ) / 2) ^ 2) ^ t *
            (-(MathlibEnv.V4.signBit z.2 : ℚ) / 2) := by rw [pow_mul]
      _ = ((1 : ℚ) / 4) ^ t * (-(MathlibEnv.V4.signBit z.2 : ℚ) / 2) := by rw [h2]
      _ = -(((1 : ℚ) / 2) ^ (2 * t + 1)) * (MathlibEnv.V4.signBit z.2 : ℚ) := by
          rw [half_pow_odd]
          ring
  simp_rw [hodd]
  rw [show (∑ z : Side n × Bool, w z *
      (-(((1 : ℚ) / 2) ^ (2 * t + 1)) * (MathlibEnv.V4.signBit z.2 : ℚ) *
        (chi (xorSupp J) z.1 : ℚ))) =
      ∑ z : Side n × Bool, -(((1 : ℚ) / 2) ^ (2 * t + 1)) *
        (w z * ((MathlibEnv.V4.signBit z.2 : ℚ) * (chi (xorSupp J) z.1 : ℚ))) from
    Finset.sum_congr rfl (fun z _ => by ring)]
  rw [← Finset.mul_sum]

/-- **L5b 主定理**：`k` 阶随机梯度矩差。偶阶为零；奇阶当且仅当对称差为全集时非零，
值恰为 `-2^{-k}`。 -/
theorem l5_moment_gap {n : ℕ} (k : ℕ) (J : Fin k → Finset (Fin n)) :
    gradMoment (worldP n) k J - gradMoment (worldQ n) k J =
      if Odd k then (if xorSupp J = Finset.univ then -((1 : ℚ) / 2) ^ k else 0) else 0 := by
  rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hk : k = 2 * t := by omega
    subst hk
    rw [gradMoment_even, gradMoment_even, expect_worldP_chi, expect_worldQ_chi]
    rw [if_neg (by rintro ⟨s, hs⟩; omega : ¬ Odd (2 * t))]
    ring
  · have hk : k = 2 * t + 1 := by omega
    subst hk
    rw [gradMoment_odd, gradMoment_odd, expect_worldP_label_chi, expect_worldQ_label_chi]
    rw [if_pos (by exact ⟨t, rfl⟩ : Odd (2 * t + 1))]
    by_cases hS : xorSupp J = Finset.univ
    · rw [if_pos hS, if_pos hS]
      ring
    · rw [if_neg hS, if_neg hS]
      ring

/-! ## 6　第一个可见阶数（L5b 的阶数判据） -/

/-- 对称差支撑包含在下标族的并里。 -/
theorem xorSupp_subset_biUnion {n k : ℕ} (J : Fin k → Finset (Fin n)) :
    xorSupp J ⊆ Finset.univ.biUnion J := by
  intro i hi
  unfold xorSupp at hi
  simp only [MathlibEnv.V4.supportZ, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rw [Finset.mem_biUnion]
  by_contra hcon
  push_neg at hcon
  rw [Finset.sum_apply] at hi
  exact hi (Finset.sum_eq_zero (fun j _ => by
    rw [MathlibEnv.V4.suppZ_apply, if_neg (hcon j (Finset.mem_univ j))]))

/-- 对称差支撑的基数不超过各子集基数之和。 -/
theorem xorSupp_card_le_sum {n k : ℕ} (J : Fin k → Finset (Fin n)) :
    (xorSupp J).card ≤ ∑ i : Fin k, (J i).card := by
  calc (xorSupp J).card ≤ (Finset.univ.biUnion J).card :=
        Finset.card_le_card (xorSupp_subset_biUnion J)
    _ ≤ ∑ i : Fin k, (J i).card := Finset.card_biUnion_le

/-- 阶数不足时所有矩差为零。 -/
theorem l5_below_order_zero {n k r : ℕ} (J : Fin k → Finset (Fin n))
    (hJ : ∀ i, (J i).card ≤ r) (hk : k * r < n) :
    gradMoment (worldP n) k J - gradMoment (worldQ n) k J = 0 := by
  have hS : xorSupp J ≠ Finset.univ := by
    intro hEq
    have h1 : (xorSupp J).card = n := by rw [hEq, Finset.card_univ, Fintype.card_fin]
    have h2 := xorSupp_card_le_sum J
    have h3 : (∑ i : Fin k, (J i).card) ≤ ∑ _i : Fin k, r :=
      Finset.sum_le_sum (fun i _ => hJ i)
    have h4 : (∑ _i : Fin k, r) = k * r := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  rw [l5_moment_gap]
  by_cases hkodd : Odd k <;> simp [hkodd, hS]

/-- 覆盖构造：`n ≤ k r`、`k > 0` 时，存在 `k` 个大小 `≤ r` 的子集其对称差为全集。 -/
theorem exists_cover {n r k : ℕ} (hr : 0 < r) (hk : 0 < k) (hn : n ≤ k * r) :
    ∃ J : Fin k → Finset (Fin n), (∀ i, (J i).card ≤ r) ∧ xorSupp J = Finset.univ := by
  classical
  refine ⟨fun i => Finset.univ.filter (fun j : Fin n => j.val / r = i.val), ?_, ?_⟩
  · intro i
    have hinj : Set.InjOn (fun j : Fin n => j.val % r)
        ↑(Finset.univ.filter (fun j : Fin n => j.val / r = i.val)) := by
      intro a ha b hb hmod
      have ha' : a.val / r = i.val := (Finset.mem_filter.mp ha).2
      have hb' : b.val / r = i.val := (Finset.mem_filter.mp hb).2
      have hae : a.val = r * (a.val / r) + a.val % r := (Nat.div_add_mod a.val r).symm
      have hbe : b.val = r * (b.val / r) + b.val % r := (Nat.div_add_mod b.val r).symm
      have hmod' : a.val % r = b.val % r := hmod
      have hab : a.val = b.val := by rw [hae, hbe, ha', hb', hmod']
      exact Fin.ext hab
    have hmaps : Set.MapsTo (fun j : Fin n => j.val % r)
        ↑(Finset.univ.filter (fun j : Fin n => j.val / r = i.val)) ↑(Finset.range r) := by
      intro a _
      exact Finset.mem_range.mpr (Nat.mod_lt _ hr)
    calc (Finset.univ.filter (fun j : Fin n => j.val / r = i.val)).card
        ≤ (Finset.range r).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = r := Finset.card_range r
  · unfold xorSupp
    have hvec : (∑ i : Fin k, MathlibEnv.V4.suppZ
        (Finset.univ.filter (fun j : Fin n => j.val / r = i.val))) =
        MathlibEnv.V4.suppZ (Finset.univ : Finset (Fin n)) := by
      funext j
      have hjlt : j.val / r < k := by
        apply Nat.div_lt_of_lt_mul
        exact lt_of_lt_of_le j.isLt (by rw [Nat.mul_comm]; exact hn)
      rw [Finset.sum_apply]
      have hsingle : (∑ i : Fin k, MathlibEnv.V4.suppZ
          (Finset.univ.filter (fun j' : Fin n => j'.val / r = i.val)) j) = 1 := by
        rw [Finset.sum_eq_single (⟨j.val / r, hjlt⟩ : Fin k)]
        · rw [MathlibEnv.V4.suppZ_apply, if_pos]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        · intro i _ hi
          rw [MathlibEnv.V4.suppZ_apply, if_neg]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact fun heq => hi (Fin.ext heq.symm)
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hsingle]
      simp only [MathlibEnv.V4.suppZ_apply, Finset.mem_univ, if_true]
    rw [hvec]
    refine Finset.eq_univ_iff_forall.mpr (fun j => ?_)
    simp only [MathlibEnv.V4.supportZ, Finset.mem_filter, Finset.mem_univ, true_and,
      MathlibEnv.V4.suppZ_apply, if_true]
    exact one_ne_zero

/-- `k_*` 的存在性：至少有一个奇阶可见。 -/
theorem exists_odd_ge (n r : ℕ) (hr : 1 ≤ r) : ∃ k : ℕ, Odd k ∧ n ≤ k * r := by
  refine ⟨2 * (n + 1) + 1, ⟨n + 1, by ring⟩, ?_⟩
  calc n ≤ n + 1 := Nat.le_succ n
    _ ≤ (n + 1) * r := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ (2 * (n + 1) + 1) * r := by
        apply Nat.mul_le_mul_right
        omega

/-- 第一个可见阶数 `k_* = min{k 奇 : k r ≥ n}`（无定义时取 0）。 -/
noncomputable def kStar (n r : ℕ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, Odd k ∧ n ≤ k * r then Nat.find h else 0

theorem kStar_spec {n r : ℕ} (hr : 1 ≤ r) :
    Odd (kStar n r) ∧ n ≤ kStar n r * r ∧
      ∀ j : ℕ, j < kStar n r → ¬ (Odd j ∧ n ≤ j * r) := by
  have h := exists_odd_ge n r hr
  have hfind : kStar n r = Nat.find h := by
    unfold kStar
    rw [dite_eq_left h]
  rw [hfind]
  exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun j hj => Nat.find_min h hj⟩

/-- **L5b 阶数判据**：存在允许的 `k` 元指标族使矩差非零，当且仅当 `k` 奇且 `k r ≥ n`。 -/
theorem l5_visible_iff {n r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    (∃ J : Fin k → Finset (Fin n), allowedTuple r J ∧
        gradMoment (worldP n) k J - gradMoment (worldQ n) k J ≠ 0) ↔
      Odd k ∧ n ≤ k * r := by
  constructor
  · rintro ⟨J, hJ, hne⟩
    unfold allowedTuple at hJ
    have hodd : Odd k := by
      by_contra h
      rw [l5_moment_gap, if_neg h] at hne
      exact hne rfl
    have huniv : xorSupp J = Finset.univ := by
      by_contra hS
      rw [l5_moment_gap, if_pos hodd, if_neg hS] at hne
      exact hne rfl
    refine ⟨hodd, ?_⟩
    have h1 : (xorSupp J).card = n := by rw [huniv, Finset.card_univ, Fintype.card_fin]
    have h2 := xorSupp_card_le_sum J
    have h3 : (∑ i : Fin k, (J i).card) ≤ ∑ _i : Fin k, r :=
      Finset.sum_le_sum (fun i _ => hJ i)
    have h4 : (∑ _i : Fin k, r) = k * r := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  · rintro ⟨hodd, hkr⟩
    have hk : 0 < k := by
      obtain ⟨t, ht⟩ := hodd
      omega
    obtain ⟨J, hJ, hS⟩ := exists_cover (n := n) (r := r) (k := k) (by omega) hk hkr
    refine ⟨J, hJ, ?_⟩
    rw [l5_moment_gap, if_pos hodd, if_pos hS]
    exact neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))

/-- **L5b 阶数判据（`k_*` 形式）**：可见当且仅当 `k` 奇且 `k ≥ k_*`。 -/
theorem l5_first_visible_order {n r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    (∃ J : Fin k → Finset (Fin n), allowedTuple r J ∧
        gradMoment (worldP n) k J - gradMoment (worldQ n) k J ≠ 0) ↔
      Odd k ∧ kStar n r ≤ k := by
  rw [l5_visible_iff hr k]
  obtain ⟨hodd, hmul, hmin⟩ := kStar_spec (n := n) (r := r) hr
  constructor
  · rintro ⟨hoddk, hkr⟩
    refine ⟨hoddk, ?_⟩
    by_contra hlt
    push_neg at hlt
    exact hmin k hlt ⟨hoddk, hkr⟩
  · rintro ⟨hoddk, hle⟩
    refine ⟨hoddk, ?_⟩
    calc n ≤ kStar n r * r := hmul
      _ ≤ k * r := Nat.mul_le_mul_right r hle

/-- `k_*` 以下的阶数全部不可见。 -/
theorem l5_invisible_below {n r : ℕ} (hr : 1 ≤ r) {k : ℕ} (hk : k < kStar n r)
    (J : Fin k → Finset (Fin n)) (hJ : allowedTuple r J) :
    gradMoment (worldP n) k J - gradMoment (worldQ n) k J = 0 := by
  by_contra hne
  obtain ⟨-, hle⟩ := (l5_first_visible_order (n := n) (r := r) hr k).mp ⟨J, hJ, hne⟩
  omega

/-- `k_*` 处存在精确可见的指标族，矩差为 `-2^{-k_*}`。 -/
theorem l5_visible_at_kStar {n r : ℕ} (hr : 1 ≤ r) :
    ∃ J : Fin (kStar n r) → Finset (Fin n), allowedTuple r J ∧
      gradMoment (worldP n) (kStar n r) J - gradMoment (worldQ n) (kStar n r) J =
        -((1 : ℚ) / 2) ^ (kStar n r) := by
  obtain ⟨hodd, hmul, -⟩ := kStar_spec (n := n) (r := r) hr
  have hk : 0 < kStar n r := by
    obtain ⟨t, ht⟩ := hodd
    omega
  obtain ⟨J, hJ, hS⟩ := exists_cover (n := n) (r := r) (k := kStar n r) (by omega) hk hmul
  refine ⟨J, hJ, ?_⟩
  rw [l5_moment_gap, if_pos hodd, if_pos hS]

/-- **三位的第一个可见阶数**：`k_* = 3`。 -/
theorem kStar_three_one : kStar 3 1 = 3 := by
  have h := exists_odd_ge 3 1 (by norm_num)
  have hfind : kStar 3 1 = Nat.find h := by
    unfold kStar
    rw [dite_eq_left h]
  rw [hfind, Nat.find_eq_iff]
  refine ⟨⟨⟨1, by norm_num⟩, by norm_num⟩, ?_⟩
  intro j hj
  interval_cases j <;> decide

/-- **L5b 三位一阶**：一阶、二阶矩差全为零，三阶可见且恰为 `-1/8`。 -/
theorem l5_first_visible_order_three :
    (∀ (k : ℕ), k < 3 → ∀ J : Fin k → Finset (Fin 3), allowedTuple 1 J →
        gradMoment (worldP 3) k J - gradMoment (worldQ 3) k J = 0) ∧
      (∃ J : Fin 3 → Finset (Fin 3), allowedTuple 1 J ∧
        gradMoment (worldP 3) 3 J - gradMoment (worldQ 3) 3 J = -(1 / 8)) := by
  constructor
  · intro k hk J hJ
    exact l5_below_order_zero J hJ (by omega)
  · obtain ⟨J, hJ, hS⟩ := exists_cover (n := 3) (r := 1) (k := 3)
      (by norm_num) (by norm_num) (by norm_num)
    refine ⟨J, hJ, ?_⟩
    rw [l5_moment_gap, if_pos (by exact ⟨1, rfl⟩ : Odd 3), if_pos hS]
    norm_num

/-- **L5b 三阶差**：三位、`r = 1`、三坐标各取一次时，两世界三阶矩差恰为 `-1/8`。 -/
theorem l5_third_gap :
    gradMoment (worldP 3) 3 (fun i : Fin 3 => {i}) -
      gradMoment (worldQ 3) 3 (fun i : Fin 3 => {i}) = -(1 / 8) := by
  have hsupp : xorSupp (fun i : Fin 3 => ({i} : Finset (Fin 3))) = Finset.univ := by
    unfold xorSupp
    decide
  rw [l5_moment_gap, if_pos (by exact ⟨1, rfl⟩ : Odd 3), if_pos hsupp]
  norm_num

/-! ## 7　主动探测：把高阶信号降到二阶（L6） -/

/-- 探针打分 `a = (ln 3) χ_i` 下的精确有理量 `tanh(a/2)`（见 `probeTau_eq_tanh`）。 -/
noncomputable def probeTau {n : ℕ} (i : Fin n) (x : Side n) : ℚ := (chi {i} x : ℚ) / 2

/-- 超越数部分（唯一一处）：`tanh(ln 3 / 2) = 1/2`。 -/
theorem tanh_ln3_half : Real.tanh (Real.log 3 / 2) = 1 / 2 := by
  have hsq : Real.exp (Real.log 3 / 2) * Real.exp (Real.log 3 / 2) = 3 := by
    rw [← Real.exp_add]
    rw [show Real.log 3 / 2 + Real.log 3 / 2 = Real.log 3 from by ring]
    exact Real.exp_log (by norm_num)
  have hpos : (0 : ℝ) < Real.exp (Real.log 3 / 2) := Real.exp_pos _
  rw [Real.tanh_eq, Real.exp_neg]
  have hE : (Real.exp (Real.log 3 / 2)) ≠ 0 := ne_of_gt hpos
  have hEq : (Real.exp (Real.log 3 / 2) - (Real.exp (Real.log 3 / 2))⁻¹) /
      (Real.exp (Real.log 3 / 2) + (Real.exp (Real.log 3 / 2))⁻¹) =
      (Real.exp (Real.log 3 / 2) * Real.exp (Real.log 3 / 2) - 1) /
        (Real.exp (Real.log 3 / 2) * Real.exp (Real.log 3 / 2) + 1) := by
    field_simp
    try ring
  rw [hEq, hsq]
  norm_num

/-- 探针下 `tanh(a/2)` 的精确有理表示：`tanh((ln 3 · χ_i)/2) = χ_i / 2`。 -/
theorem probeTau_eq_tanh {n : ℕ} (i : Fin n) (x : Side n) :
    ((probeTau i x : ℚ) : ℝ) = Real.tanh ((Real.log 3 * (chi {i} x : ℝ)) / 2) := by
  rcases chi_singleton_eq_one_or_neg_one i x with h | h
  · rw [probeTau, h]
    push_cast
    rw [show Real.log 3 * (1 : ℝ) / 2 = Real.log 3 / 2 from by ring, tanh_ln3_half]
  · rw [probeTau, h]
    push_cast
    rw [show Real.log 3 * (-1 : ℝ) / 2 = -(Real.log 3 / 2) from by ring, Real.tanh_neg,
      tanh_ln3_half]
    norm_num

/-- 两个指标子集的对称差（把 `χ_J χ_K` 合并成单个特征）。 -/
noncomputable def xorPair {n : ℕ} (J K : Finset (Fin n)) : Finset (Fin n) :=
  MathlibEnv.V4.supportZ (MathlibEnv.V4.suppZ J + MathlibEnv.V4.suppZ K)

/-- `χ_J · χ_K = χ_{J ⊕ K}`（有理数版）。 -/
theorem chi_mul_chi_Q {n : ℕ} (J K : Finset (Fin n)) (x : Side n) :
    (chi J x : ℚ) * (chi K x : ℚ) = (chi (xorPair J K) x : ℚ) := by
  have hZ : chi J x * chi K x = chi (xorPair J K) x := by
    rw [chi_eq_v4chi J x, chi_eq_v4chi K x, MathlibEnv.V4.chi_mul]
    rw [chi_eq_v4chi]
    unfold xorPair
    rw [MathlibEnv.V4.suppZ_supportZ]
  have h := congrArg (fun t : ℤ => (t : ℚ)) hZ
  push_cast at h
  exact h

/-- 探针下的三特征和：`∑_x χ_[n] · (χ_i/2) · χ_S`。 -/
theorem sum_probe_Q {n : ℕ} (i : Fin n) (S : Finset (Fin n)) :
    ∑ x : Side n, (chi Finset.univ x : ℚ) * (probeTau i x * (chi S x : ℚ)) =
      (1 / 2) * (if xorPair Finset.univ {i} = S then (2 : ℚ) ^ n else 0) := by
  have h : ∀ x : Side n, (chi Finset.univ x : ℚ) * (probeTau i x * (chi S x : ℚ)) =
      (1 / 2) * ((chi (xorPair Finset.univ {i}) x : ℚ) * (chi S x : ℚ)) := by
    intro x
    have h1 : (chi Finset.univ x : ℚ) * (chi {i} x : ℚ) =
        (chi (xorPair Finset.univ {i}) x : ℚ) := chi_mul_chi_Q _ _ x
    unfold probeTau
    rw [← h1]
    ring
  simp_rw [h]
  rw [← Finset.mul_sum, sum_chi_mul_chi_Q]

/-- 探针坐标与单个特征的内积。 -/
theorem probeTau_sum_mul {n : ℕ} (i : Fin n) (J : Finset (Fin n)) :
    ∑ x : Side n, probeTau i x * (chi J x : ℚ) =
      (1 / 2) * (if {i} = J then (2 : ℚ) ^ n else 0) := by
  have h : ∀ x : Side n, probeTau i x * (chi J x : ℚ) =
      (1 / 2) * ((chi {i} x : ℚ) * (chi J x : ℚ)) := by
    intro x
    unfold probeTau
    ring
  simp_rw [h]
  rw [← Finset.mul_sum, sum_chi_mul_chi_Q]

/-- 单样本坐标的二阶矩（两世界通用）。 -/
noncomputable def secondGrad {n : ℕ} (w : Side n × Bool → ℚ) (τ : Side n → ℚ)
    (J K : Finset (Fin n)) : ℚ :=
  expect w (fun z => gradTau τ J z * gradTau τ K z)

/-- 单样本坐标的一阶矩（均值）。 -/
noncomputable def meanGrad {n : ℕ} (w : Side n × Bool → ℚ) (τ : Side n → ℚ)
    (J : Finset (Fin n)) : ℚ :=
  expect w (fun z => gradTau τ J z)

/-- 单样本两坐标的协方差。 -/
noncomputable def covGrad {n : ℕ} (w : Side n × Bool → ℚ) (τ : Side n → ℚ)
    (J K : Finset (Fin n)) : ℚ :=
  secondGrad w τ J K - meanGrad w τ J * meanGrad w τ K

/-- 常系数提取。 -/
theorem expect_const_mul {n : ℕ} (w : Side n × Bool → ℚ) (c : ℚ) (F : Side n × Bool → ℚ) :
    expect w (fun z => c * F z) = c * expect w F := by
  unfold expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun z _ => by ring)

/-- 两世界的二阶矩差（L6 的公式形式）。 -/
theorem secondGrad_gap {n : ℕ} (τ : Side n → ℚ) (J K : Finset (Fin n)) :
    secondGrad (worldP n) τ J K - secondGrad (worldQ n) τ J K =
      -((1 : ℚ) / 2 ^ (n + 1)) *
        ∑ x : Side n, (chi Finset.univ x : ℚ) * (τ x * (chi (xorPair J K) x : ℚ)) := by
  have hprod : ∀ z : Side n × Bool, gradTau τ J z * gradTau τ K z =
      (1 / 4) * ((τ z.1 * τ z.1 - 2 * τ z.1 * (MathlibEnv.V4.signBit z.2 : ℚ) +
        (MathlibEnv.V4.signBit z.2 : ℚ) * (MathlibEnv.V4.signBit z.2 : ℚ)) *
          (chi (xorPair J K) z.1 : ℚ)) := by
    intro z
    have h1 : (chi J z.1 : ℚ) * (chi K z.1 : ℚ) = (chi (xorPair J K) z.1 : ℚ) :=
      chi_mul_chi_Q J K z.1
    unfold gradTau
    rw [show (τ z.1 - (MathlibEnv.V4.signBit z.2 : ℚ)) * (chi J z.1 : ℚ) / 2 *
        ((τ z.1 - (MathlibEnv.V4.signBit z.2 : ℚ)) * (chi K z.1 : ℚ) / 2) =
        (1 / 4) * ((τ z.1 - (MathlibEnv.V4.signBit z.2 : ℚ)) *
          (τ z.1 - (MathlibEnv.V4.signBit z.2 : ℚ))) *
          ((chi J z.1 : ℚ) * (chi K z.1 : ℚ)) from by ring]
    rw [h1]
    ring
  have hinner : ∀ x : Side n,
      (∑ σ : Bool, (MathlibEnv.V4.signBit σ : ℚ) * (gradTau τ J (x, σ) * gradTau τ K (x, σ))) =
        -(τ x * (chi (xorPair J K) x : ℚ)) := by
    intro x
    simp_rw [hprod]
    rw [Fintype.sum_bool]
    simp only [MathlibEnv.V4.signBit_true, MathlibEnv.V4.signBit_false]
    norm_num
    ring
  rw [show secondGrad (worldP n) τ J K - secondGrad (worldQ n) τ J K =
      ∑ z : Side n × Bool, worldDiff n z *
        (gradTau τ J z * gradTau τ K z) from expect_gap _]
  rw [sum_worldDiff_mul]
  simp_rw [hinner]
  rw [show (∑ x : Side n, (chi Finset.univ x : ℚ) * -(τ x * (chi (xorPair J K) x : ℚ))) =
      -(∑ x : Side n, (chi Finset.univ x : ℚ) * (τ x * (chi (xorPair J K) x : ℚ))) from by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)]
  rw [show (1 / (2 * 2 ^ n) : ℚ) = 1 / 2 ^ (n + 1) from by rw [pow_succ]; ring]
  ring

/-- 两世界的一阶矩（均值）差：`τ` 项相消，只剩全奇偶项。 -/
theorem meanGrad_gap {n : ℕ} (τ : Side n → ℚ) (J : Finset (Fin n)) :
    meanGrad (worldP n) τ J - meanGrad (worldQ n) τ J =
      -((1 : ℚ) / 2 ^ (n + 1)) *
        ∑ x : Side n, (chi Finset.univ x : ℚ) * (chi J x : ℚ) := by
  have hterm : ∀ z : Side n × Bool, gradTau τ J z =
      (1 / 2) * (τ z.1 * (chi J z.1 : ℚ)) -
        (1 / 2) * ((MathlibEnv.V4.signBit z.2 : ℚ) * (chi J z.1 : ℚ)) := by
    intro z
    unfold gradTau
    ring
  have hinner : ∀ x : Side n,
      (∑ σ : Bool, (MathlibEnv.V4.signBit σ : ℚ) * gradTau τ J (x, σ)) =
        -(chi J x : ℚ) := by
    intro x
    have h2 : ∀ σ : Bool, gradTau τ J (x, σ) =
        (1 / 2) * (τ x * (chi J x : ℚ)) -
          (1 / 2) * ((MathlibEnv.V4.signBit σ : ℚ) * (chi J x : ℚ)) := by
      intro σ
      unfold gradTau
      dsimp only
      ring
    simp_rw [h2]
    rw [Fintype.sum_bool]
    simp only [MathlibEnv.V4.signBit_true, MathlibEnv.V4.signBit_false]
    norm_num
    ring
  rw [show meanGrad (worldP n) τ J - meanGrad (worldQ n) τ J =
      ∑ z : Side n × Bool, worldDiff n z * gradTau τ J z from expect_gap _]
  rw [sum_worldDiff_mul]
  simp_rw [hinner]
  rw [show (∑ x : Side n, (chi Finset.univ x : ℚ) * -(chi J x : ℚ)) =
      -(∑ x : Side n, (chi Finset.univ x : ℚ) * (chi J x : ℚ)) from by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)]
  rw [show (1 / (2 * 2 ^ n) : ℚ) = 1 / 2 ^ (n + 1) from by rw [pow_succ]; ring]
  ring

/-- 世界 Q 下探针坐标的均值为零（`J ≠ {i}`）。 -/
theorem meanGrad_worldQ_probe_zero {n : ℕ} (i : Fin n) (J : Finset (Fin n)) (hJ : J ≠ {i}) :
    meanGrad (worldQ n) (probeTau i) J = 0 := by
  have hstep : meanGrad (worldQ n) (probeTau i) J =
      expect (worldQ n) (fun z => (1 / 2) * (probeTau i z.1 * (chi J z.1 : ℚ))) -
        expect (worldQ n) (fun z =>
          (1 / 2) * ((MathlibEnv.V4.signBit z.2 : ℚ) * (chi J z.1 : ℚ))) := by
    unfold meanGrad expect
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun z _ => by unfold gradTau; ring)
  rw [hstep, expect_const_mul, expect_const_mul]
  have h1 : expect (worldQ n) (fun z => probeTau i z.1 * (chi J z.1 : ℚ)) =
      (1 / 2 ^ n) * ∑ x : Side n, probeTau i x * (chi J x : ℚ) :=
    expect_worldQ_of_x (F := fun x : Side n => probeTau i x * (chi J x : ℚ))
  have h2 : expect (worldQ n) (fun z => (MathlibEnv.V4.signBit z.2 : ℚ) * (chi J z.1 : ℚ)) = 0 :=
    expect_worldQ_label_of_x (F := fun x : Side n => (chi J x : ℚ))
  rw [h1, h2, probeTau_sum_mul]
  rw [if_neg (fun h => hJ h.symm)]
  ring

/-- 世界 P 下探针坐标的均值为零（`J ∉ {{i}, [n]}`）。 -/
theorem meanGrad_worldP_probe_zero {n : ℕ} (i : Fin n) (J : Finset (Fin n))
    (hJi : J ≠ {i}) (hJu : J ≠ Finset.univ) :
    meanGrad (worldP n) (probeTau i) J = 0 := by
  have hstep : meanGrad (worldP n) (probeTau i) J =
      expect (worldP n) (fun z => (1 / 2) * (probeTau i z.1 * (chi J z.1 : ℚ))) -
        expect (worldP n) (fun z =>
          (1 / 2) * ((MathlibEnv.V4.signBit z.2 : ℚ) * (chi J z.1 : ℚ))) := by
    unfold meanGrad expect
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun z _ => by unfold gradTau; ring)
  rw [hstep, expect_const_mul, expect_const_mul]
  have h1 : expect (worldP n) (fun z => probeTau i z.1 * (chi J z.1 : ℚ)) =
      (1 / 2 ^ n) * ∑ x : Side n, probeTau i x * (chi J x : ℚ) :=
    expect_worldP_of_x (F := fun x : Side n => probeTau i x * (chi J x : ℚ))
  have h2 : expect (worldP n) (fun z => (MathlibEnv.V4.signBit z.2 : ℚ) * (chi J z.1 : ℚ)) =
      (1 / 2 ^ n) * ∑ x : Side n, (chi Finset.univ x : ℚ) * (chi J x : ℚ) :=
    expect_worldP_label_of_x (F := fun x : Side n => (chi J x : ℚ))
  rw [h1, h2, probeTau_sum_mul, sum_chi_univ_mul_Q]
  rw [if_neg (fun h => hJi h.symm), if_neg hJu]
  ring

/-- **L6 一般公式**：探针下两坐标的二阶矩差，只在 `J ⊕ K = [n] ⊕ {i}` 时非零。 -/
theorem l6_second_gap_probe {n : ℕ} (i : Fin n) (J K : Finset (Fin n)) :
    secondGrad (worldP n) (probeTau i) J K - secondGrad (worldQ n) (probeTau i) J K =
      -((1 : ℚ) / 2 ^ (n + 2)) *
        (if xorPair Finset.univ {i} = xorPair J K then (2 : ℚ) ^ n else 0) := by
  have hpow : ((1 : ℚ) / 2 ^ (n + 1)) * (1 / 2) = 1 / 2 ^ (n + 2) := by
    rw [show (2 : ℚ) ^ (n + 2) = 2 ^ (n + 1) * 2 from by
      rw [show n + 2 = n + 1 + 1 from by ring, pow_succ]]
    field_simp
  calc secondGrad (worldP n) (probeTau i) J K - secondGrad (worldQ n) (probeTau i) J K
      = -((1 : ℚ) / 2 ^ (n + 1)) *
          ((1 / 2) * (if xorPair Finset.univ {i} = xorPair J K then (2 : ℚ) ^ n else 0)) := by
        rw [secondGrad_gap, sum_probe_Q]
    _ = -((1 : ℚ) / 2 ^ (n + 2)) *
          (if xorPair Finset.univ {i} = xorPair J K then (2 : ℚ) ^ n else 0) := by
        rw [← hpow]
        ring

/-- **L6 主定理**：三位立方体、第三坐标权重取 `ln 3`、两坐标 `{0}` 与 `{1}`，
两世界二阶协方差差恰为 `-1/4`。 -/
theorem l6_covariance_gap :
    covGrad (worldP 3) (probeTau 2) {0} {1} - covGrad (worldQ 3) (probeTau 2) {0} {1} =
      -(1 / 4) := by
  have hm0P : meanGrad (worldP 3) (probeTau 2) {0} = 0 :=
    meanGrad_worldP_probe_zero 2 {0} (by decide) (by decide)
  have hm1P : meanGrad (worldP 3) (probeTau 2) {1} = 0 :=
    meanGrad_worldP_probe_zero 2 {1} (by decide) (by decide)
  have hm0Q : meanGrad (worldQ 3) (probeTau 2) {0} = 0 :=
    meanGrad_worldQ_probe_zero 2 {0} (by decide)
  have hm1Q : meanGrad (worldQ 3) (probeTau 2) {1} = 0 :=
    meanGrad_worldQ_probe_zero 2 {1} (by decide)
  have hxor : xorPair (Finset.univ : Finset (Fin 3)) {2} =
      xorPair ({0} : Finset (Fin 3)) {1} := by decide
  rw [show covGrad (worldP 3) (probeTau 2) {0} {1} - covGrad (worldQ 3) (probeTau 2) {0} {1} =
      (secondGrad (worldP 3) (probeTau 2) {0} {1} - secondGrad (worldQ 3) (probeTau 2) {0} {1}) -
        (meanGrad (worldP 3) (probeTau 2) {0} * meanGrad (worldP 3) (probeTau 2) {1} -
          meanGrad (worldQ 3) (probeTau 2) {0} * meanGrad (worldQ 3) (probeTau 2) {1}) from by
    unfold covGrad
    ring]
  rw [l6_second_gap_probe, hxor]
  rw [if_pos rfl, hm0P, hm1P, hm0Q, hm1Q]
  norm_num


/-! ## 8　有放回批次：批均值的二阶矩（L6 的 `b` 依赖） -/

/-- 批均值：`(1/b) ∑_{i<b} g_J(z_i)`。 -/
noncomputable def batchMeanGrad {n b : ℕ} (τ : Side n → ℚ) (J : Finset (Fin n))
    (z : Fin b → Side n × Bool) : ℚ :=
  (1 / b) * ∑ i, gradTau τ J (z i)

/-- 批均值的二阶矩（按有放回独立批次的乘积律加权）。 -/
noncomputable def batchSecond {n : ℕ} (w : Side n × Bool → ℚ) (b : ℕ) (τ : Side n → ℚ)
    (J K : Finset (Fin n)) : ℚ :=
  ∑ z : Fin b → Side n × Bool,
    (∏ i, w (z i)) * (batchMeanGrad τ J z * batchMeanGrad τ K z)

/-- 逐坐标乘积求和因子化。 -/
theorem sum_batch_prod {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (g : ι → α → ℚ) : ∑ z : ι → α, ∏ i, g i (z i) = ∏ i, ∑ a, g i a := by
  have h := Finset.sum_prod_piFinset (κ := α) (ι := ι) (Finset.univ) g
  rw [Fintype.piFinset_univ] at h
  exact h

/-- 对角项：同一坐标上 `F·G` 的批期望。 -/
theorem batch_diag {n b : ℕ} (w : Side n × Bool → ℚ) (hw : ∑ a, w a = 1)
    (F G : Side n × Bool → ℚ) (p : Fin b) :
    ∑ z : Fin b → Side n × Bool, (∏ i, w (z i)) * (F (z p) * G (z p)) =
      ∑ a, w a * F a * G a := by
  have hprod : ∀ z : Fin b → Side n × Bool,
      ∏ i, (w (z i) * (if i = p then F (z i) * G (z i) else 1)) =
        (∏ i, w (z i)) * (F (z p) * G (z p)) := by
    intro z
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp
  simp_rw [← hprod]
  rw [sum_batch_prod (g := fun i a => w a * (if i = p then F a * G a else 1))]
  have hfac : ∀ i : Fin b, (∑ a, w a * (if i = p then F a * G a else 1)) =
      if i = p then (∑ a, w a * F a * G a) else ∑ a, w a := by
    intro i
    by_cases h : i = p
    · subst i
      rw [show (∑ a, w a * (if p = p then F a * G a else 1)) = ∑ a, w a * (F a * G a) from by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [if_pos rfl]]
      rw [if_pos rfl]
      exact Finset.sum_congr rfl (fun a _ => by ring)
    · rw [show (∑ a, w a * (if i = p then F a * G a else 1)) = ∑ a, w a from by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [if_neg h, mul_one]]
      rw [if_neg h]
  rw [Finset.prod_congr rfl (fun i _ => hfac i)]
  rw [Finset.prod_eq_single p
    (fun i _ hi => by rw [if_neg hi, hw])
    (fun hmem => absurd (Finset.mem_univ p) hmem)]
  rw [if_pos rfl]

/-- 非对角项：两个不同坐标上 `F`、`G` 的批期望。 -/
theorem batch_offdiag {n b : ℕ} (w : Side n × Bool → ℚ) (hw : ∑ a, w a = 1)
    (F G : Side n × Bool → ℚ) {p q : Fin b} (hpq : p ≠ q) :
    ∑ z : Fin b → Side n × Bool, (∏ i, w (z i)) * (F (z p) * G (z q)) =
      (∑ a, w a * F a) * (∑ a, w a * G a) := by
  have hpq' : q ≠ p := fun h => hpq h.symm
  have hprod : ∀ z : Fin b → Side n × Bool,
      ∏ i, (w (z i) * (if i = p then F (z i) else 1) * (if i = q then G (z i) else 1)) =
        (∏ i, w (z i)) * (F (z p) * G (z q)) := by
    intro z
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq',
      Finset.prod_ite_eq']
    simp
    ring
  simp_rw [← hprod]
  rw [sum_batch_prod (g := fun i a =>
    w a * (if i = p then F a else 1) * (if i = q then G a else 1))]
  have hfac : ∀ i : Fin b,
      (∑ a, w a * (if i = p then F a else 1) * (if i = q then G a else 1)) =
      if i = p then (∑ a, w a * F a) else if i = q then (∑ a, w a * G a) else ∑ a, w a := by
    intro i
    by_cases hp : i = p
    · subst i
      rw [show (∑ a, w a * (if p = p then F a else 1) * (if p = q then G a else 1)) =
          ∑ a, w a * F a from by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [if_pos rfl, if_neg hpq, mul_one]]
      rw [if_pos rfl]
    · rw [show (∑ a, w a * (if i = p then F a else 1) * (if i = q then G a else 1)) =
          if i = q then (∑ a, w a * G a) else ∑ a, w a from by
        by_cases hq : i = q
        · subst i
          rw [if_pos rfl]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [if_neg hpq', if_pos rfl, mul_one]
        · rw [if_neg hq]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [if_neg hp, if_neg hq, mul_one, mul_one]]
      rw [if_neg hp]
  rw [Finset.prod_congr rfl (fun i _ => hfac i)]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i => if i = p then (∑ a, w a * F a) else if i = q then (∑ a, w a * G a) else ∑ a, w a)
    (Finset.mem_univ p)]
  rw [Finset.prod_eq_single q
    (fun i hi hiq => by rw [if_neg (Finset.ne_of_mem_erase hi), if_neg hiq, hw])
    (fun hmem => absurd (Finset.mem_erase.mpr ⟨hpq', Finset.mem_univ q⟩) hmem)]
  rw [if_pos rfl, if_neg hpq', if_pos rfl]

/-- 批均值的二阶矩展开成坐标对的二重和。 -/
theorem batchSecond_unfold {n b : ℕ} (w : Side n × Bool → ℚ) (hb : 0 < b) (τ : Side n → ℚ)
    (J K : Finset (Fin n)) :
    batchSecond w b τ J K = (1 / (b : ℚ)) * (1 / (b : ℚ)) *
      ∑ p : Fin b, ∑ q : Fin b,
        ∑ z : Fin b → Side n × Bool,
          (∏ i, w (z i)) * (gradTau τ J (z p) * gradTau τ K (z q)) := by
  unfold batchSecond batchMeanGrad
  rw [show (∑ z : Fin b → Side n × Bool,
        (∏ i, w (z i)) * (((1 / (b : ℚ)) * ∑ i, gradTau τ J (z i)) *
          ((1 / (b : ℚ)) * ∑ i, gradTau τ K (z i)))) =
      (1 / (b : ℚ)) * (1 / (b : ℚ)) *
        ∑ z : Fin b → Side n × Bool,
          (∏ i, w (z i)) * ((∑ i, gradTau τ J (z i)) * (∑ i, gradTau τ K (z i))) from by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun z _ => by ring)]
  rw [show (∑ z : Fin b → Side n × Bool,
        (∏ i, w (z i)) * ((∑ i, gradTau τ J (z i)) * (∑ i, gradTau τ K (z i)))) =
      ∑ p : Fin b, ∑ q : Fin b, ∑ z : Fin b → Side n × Bool,
        (∏ i, w (z i)) * (gradTau τ J (z p) * gradTau τ K (z q)) from by
    rw [show (∑ z : Fin b → Side n × Bool,
          (∏ i, w (z i)) * ((∑ p, gradTau τ J (z p)) * (∑ q, gradTau τ K (z q)))) =
        ∑ z : Fin b → Side n × Bool, ∑ p : Fin b, ∑ q : Fin b,
          (∏ i, w (z i)) * (gradTau τ J (z p) * gradTau τ K (z q)) from by
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun p _ => by rw [Finset.mul_sum])]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.sum_comm]]

/-- 单位分解：`∑_q` 拆成 `q = p` 与 `q ∈ erase p`。 -/
theorem batch_split_sum {n b : ℕ} (w : Side n × Bool → ℚ) (F G : Side n × Bool → ℚ)
    (p : Fin b) :
    (∑ q : Fin b, ∑ z : Fin b → Side n × Bool, (∏ i, w (z i)) * (F (z p) * G (z q))) =
      (∑ z : Fin b → Side n × Bool, (∏ i, w (z i)) * (F (z p) * G (z p))) +
        ∑ q ∈ Finset.univ.erase p,
          ∑ z : Fin b → Side n × Bool, (∏ i, w (z i)) * (F (z p) * G (z q)) := by
  rw [← Finset.add_sum_erase Finset.univ
    (fun q => ∑ z : Fin b → Side n × Bool, (∏ i, w (z i)) * (F (z p) * G (z q)))
    (Finset.mem_univ p)]

/-- 两世界批均值二阶矩之差的归约（均值相同时为单样本差的 `1/b` 倍）。 -/
theorem batchSecond_gap {n : ℕ} (τ : Side n → ℚ) (b : ℕ) (hb : 0 < b)
    (J K : Finset (Fin n))
    (hmeans : meanGrad (worldP n) τ J * meanGrad (worldP n) τ K =
      meanGrad (worldQ n) τ J * meanGrad (worldQ n) τ K) :
    batchSecond (worldP n) b τ J K - batchSecond (worldQ n) b τ J K =
      (1 / (b : ℚ)) * (secondGrad (worldP n) τ J K - secondGrad (worldQ n) τ J K) := by
  have hP : ∑ a, worldP n a = 1 := sum_worldP n
  have hQ : ∑ a, worldQ n a = 1 := sum_worldQ n
  have hmeans' : (∑ a, worldP n a * gradTau τ J a) * (∑ a, worldP n a * gradTau τ K a) =
      (∑ a, worldQ n a * gradTau τ J a) * (∑ a, worldQ n a * gradTau τ K a) := hmeans
  have hSP : (secondGrad (worldP n) τ J K) = ∑ a, worldP n a * gradTau τ J a * gradTau τ K a := by
    unfold secondGrad expect
    exact Finset.sum_congr rfl (fun a _ => by ring)
  have hSQ : (secondGrad (worldQ n) τ J K) = ∑ a, worldQ n a * gradTau τ J a * gradTau τ K a := by
    unfold secondGrad expect
    exact Finset.sum_congr rfl (fun a _ => by ring)
  have hper : ∀ p : Fin b,
      (∑ q : Fin b, ∑ z : Fin b → Side n × Bool,
          (∏ i, worldP n (z i)) * (gradTau τ J (z p) * gradTau τ K (z q))) -
        (∑ q : Fin b, ∑ z : Fin b → Side n × Bool,
          (∏ i, worldQ n (z i)) * (gradTau τ J (z p) * gradTau τ K (z q))) =
      secondGrad (worldP n) τ J K - secondGrad (worldQ n) τ J K := by
    intro p
    have hoff : ∀ q ∈ Finset.univ.erase p,
        (∑ z : Fin b → Side n × Bool,
            (∏ i, worldP n (z i)) * (gradTau τ J (z p) * gradTau τ K (z q))) -
          (∑ z : Fin b → Side n × Bool,
            (∏ i, worldQ n (z i)) * (gradTau τ J (z p) * gradTau τ K (z q))) = 0 := by
      intro q hq
      rw [batch_offdiag (worldP n) hP (gradTau τ J) (gradTau τ K)
          (Finset.ne_of_mem_erase hq).symm,
        batch_offdiag (worldQ n) hQ (gradTau τ J) (gradTau τ K)
          (Finset.ne_of_mem_erase hq).symm,
        hmeans', sub_self]
    have hoff' : (∑ q ∈ Finset.univ.erase p, ∑ z : Fin b → Side n × Bool,
          (∏ i, worldP n (z i)) * (gradTau τ J (z p) * gradTau τ K (z q))) -
        (∑ q ∈ Finset.univ.erase p, ∑ z : Fin b → Side n × Bool,
          (∏ i, worldQ n (z i)) * (gradTau τ J (z p) * gradTau τ K (z q))) = 0 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero hoff
    rw [batch_split_sum (worldP n) (gradTau τ J) (gradTau τ K) p,
      batch_split_sum (worldQ n) (gradTau τ J) (gradTau τ K) p,
      batch_diag (worldP n) hP (gradTau τ J) (gradTau τ K) p,
      batch_diag (worldQ n) hQ (gradTau τ J) (gradTau τ K) p,
      ← hSP, ← hSQ]
    linarith [hoff']
  rw [batchSecond_unfold (worldP n) hb τ J K, batchSecond_unfold (worldQ n) hb τ J K,
    ← mul_sub, ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl (fun p _ => hper p)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hbne : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp
  try ring

/-- **L6 一般批大小**：三位、`ln3` 探针、坐标 `{0},{1}`，`b` 个有放回样本时
两世界批均值协方差差为 `-1/(4b)`。 -/
theorem l6_covariance_gap_batch (b : ℕ) (hb : 0 < b) :
    (batchSecond (worldP 3) b (probeTau 2) {0} {1} -
        meanGrad (worldP 3) (probeTau 2) {0} * meanGrad (worldP 3) (probeTau 2) {1}) -
      (batchSecond (worldQ 3) b (probeTau 2) {0} {1} -
        meanGrad (worldQ 3) (probeTau 2) {0} * meanGrad (worldQ 3) (probeTau 2) {1}) =
      -((1 : ℚ) / (4 * (b : ℚ))) := by
  have hm0P : meanGrad (worldP 3) (probeTau 2) {0} = 0 :=
    meanGrad_worldP_probe_zero 2 {0} (by decide) (by decide)
  have hm1P : meanGrad (worldP 3) (probeTau 2) {1} = 0 :=
    meanGrad_worldP_probe_zero 2 {1} (by decide) (by decide)
  have hm0Q : meanGrad (worldQ 3) (probeTau 2) {0} = 0 :=
    meanGrad_worldQ_probe_zero 2 {0} (by decide)
  have hm1Q : meanGrad (worldQ 3) (probeTau 2) {1} = 0 :=
    meanGrad_worldQ_probe_zero 2 {1} (by decide)
  have hmeans : meanGrad (worldP 3) (probeTau 2) {0} * meanGrad (worldP 3) (probeTau 2) {1} =
      meanGrad (worldQ 3) (probeTau 2) {0} * meanGrad (worldQ 3) (probeTau 2) {1} := by
    rw [hm0P, hm1P, hm0Q, hm1Q]
  rw [show (batchSecond (worldP 3) b (probeTau 2) {0} {1} -
        meanGrad (worldP 3) (probeTau 2) {0} * meanGrad (worldP 3) (probeTau 2) {1}) -
      (batchSecond (worldQ 3) b (probeTau 2) {0} {1} -
        meanGrad (worldQ 3) (probeTau 2) {0} * meanGrad (worldQ 3) (probeTau 2) {1}) =
      (batchSecond (worldP 3) b (probeTau 2) {0} {1} -
        batchSecond (worldQ 3) b (probeTau 2) {0} {1}) -
      (meanGrad (worldP 3) (probeTau 2) {0} * meanGrad (worldP 3) (probeTau 2) {1} -
        meanGrad (worldQ 3) (probeTau 2) {0} * meanGrad (worldQ 3) (probeTau 2) {1}) from by
    ring]
  rw [batchSecond_gap (probeTau 2) b hb {0} {1} hmeans,
    show (secondGrad (worldP 3) (probeTau 2) {0} {1} - secondGrad (worldQ 3) (probeTau 2) {0} {1}) =
      -(1 / 4) from by
      have := l6_second_gap_probe (n := 3) 2 ({0} : Finset (Fin 3)) {1}
      rw [show xorPair (Finset.univ : Finset (Fin 3)) {2} =
          xorPair ({0} : Finset (Fin 3)) {1} from by decide] at this
      rw [if_pos rfl] at this
      norm_num at this
      exact this,
    hm0P, hm1P, hm0Q, hm1Q]
  have hbne : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp
  ring

end MathlibEnv.V6
