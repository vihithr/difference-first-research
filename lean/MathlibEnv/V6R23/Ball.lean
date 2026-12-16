/-
# MathlibEnv.V6R23.Ball

V6R23 P0-C2（分析）的**球体积与熵损失**部分（PLAN §C.3 第 1–2 条与 `d` 上下界）。

本文件负责（全部在子命名空间 `MathlibEnv.V6R23.Ball`）：

* 二项式体积 `binomVol n D = ∑ i ∈ range (D+1), Nat.choose n i`：
  `choose_le_binomVol`、`one_le_binomVol`、`binomVol_le_two_pow`、`binomVol_mono`。
* 有理二项分布 `binomProb n q i = C(n,i) q^i (1-q)^(n-i)`：二项式公式 `sum_binomProb`、
  相邻比 `binomProb_succ_mul`、众数单调性 `binomProb_succ_ge_of_lt` / `binomProb_succ_le_of_le`、
  众数界 `binomProb_le_mode`、`one_le_succ_mul_binomProb`、`inv_succ_le_binomProb`（`p_D ≥ 1/(n+1)`）。
* 二元熵 `hEnt q = -q ln q - (1-q) ln(1-q)` 与旧 `d` 的恒等式
  `d_eq_log2_sub_hEnt : d (1 - 2q) = ln 2 - hEnt q`（`0 < q < 1`）。
* 体积下界 `log_binomVol_ge : n·hEnt q - ln(n+1) ≤ ln V`（`D = n q`, `0 < q < 1/2`）。
* `d` 的上下界：`d_bounds : t²/2 ≤ d t ≤ t²/(2(1-t²))`（`0 ≤ t < 1`），
  下界直接复用 R22 `d_ge_sq`，上界复用 `hasDerivAt_d` / `hasDerivAt_dSlope`；
  另给 `d_pos`。
* 众数界的实数形式 `exp`-free 版本在 `Efficiency.lean` 中与 `cover_to_block` 组合。

依赖：`Mathlib`、`MathlibEnv.V6R22.Rate`（旧 `d`、`hasDerivAt_d`、`hasDerivAt_dSlope`、`d_ge_sq`）。
本文件不引用 C1，也不声明主出口 `exists_efficient_block`（在 `Efficiency.lean`）。
-/
import Mathlib
import MathlibEnv.V6R22.Rate

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R23

namespace Ball

open MathlibEnv.V6R22

/-! ## 一、二项式体积 -/

/-- 半径为 `D` 的汉明球体积：`V = ∑_{i=0}^{D} C(n,i)`。 -/
def binomVol (n D : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (D + 1), Nat.choose n i

theorem binomVol_eq_sum (n D : ℕ) :
    binomVol n D = ∑ i ∈ Finset.range (D + 1), Nat.choose n i := rfl

/-- 体积至少包含中心项 `C(n,D)`。 -/
theorem choose_le_binomVol (n D : ℕ) : Nat.choose n D ≤ binomVol n D := by
  unfold binomVol
  exact Finset.single_le_sum (fun i _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_self D))

/-- 体积至少为 `1`（`i=0` 项为 `C(n,0)=1`）。 -/
theorem one_le_binomVol (n D : ℕ) : 1 ≤ binomVol n D := by
  unfold binomVol
  have h := Finset.single_le_sum (s := Finset.range (D + 1))
    (f := fun i => Nat.choose n i) (fun i _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.succ_pos D))
  simpa using h

/-- 体积为正。 -/
theorem binomVol_pos (n D : ℕ) : 0 < binomVol n D :=
  lt_of_lt_of_le Nat.zero_lt_one (one_le_binomVol n D)

/-- 体积关于半径 `D` 单调。 -/
theorem binomVol_mono {n D₁ D₂ : ℕ} (h : D₁ ≤ D₂) :
    binomVol n D₁ ≤ binomVol n D₂ := by
  unfold binomVol
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    (fun _ _ _ => Nat.zero_le _)

/-- 体积至多 `2^n`（二项式公式）。 -/
theorem binomVol_le_two_pow (n D : ℕ) : binomVol n D ≤ 2 ^ n := by
  rcases le_total D n with hDn | hnD
  · calc binomVol n D
        ≤ ∑ i ∈ Finset.range (n + 1), Nat.choose n i := by
          unfold binomVol
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            (fun _ _ _ => Nat.zero_le _)
      _ = 2 ^ n := Nat.sum_range_choose n
  · have hEq : binomVol n n = binomVol n D := by
      unfold binomVol
      apply Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ D + 1))
      intro i hi hin
      simp only [Finset.mem_range] at hi hin
      exact Nat.choose_eq_zero_of_lt (by omega)
    rw [← hEq]
    unfold binomVol
    rw [Nat.sum_range_choose n]

/-! ## 二、有理二项分布、相邻比与众数 -/

/-- 有理二项概率 `p_i = C(n,i) q^i (1-q)^{n-i}`。 -/
noncomputable def binomProb (n : ℕ) (q : ℚ) (i : ℕ) : ℚ :=
  (Nat.choose n i : ℚ) * q ^ i * (1 - q) ^ (n - i)

/-- 二项式公式：`∑_{i=0}^{n} p_i = 1`。 -/
theorem sum_binomProb (n : ℕ) (q : ℚ) :
    (∑ i ∈ Finset.range (n + 1), binomProb n q i) = 1 := by
  calc (∑ i ∈ Finset.range (n + 1), binomProb n q i)
      = ∑ i ∈ Finset.range (n + 1), q ^ i * (1 - q) ^ (n - i) * (Nat.choose n i : ℚ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold binomProb
        ring
    _ = (q + (1 - q)) ^ n := (add_pow q (1 - q) n).symm
    _ = 1 := by rw [show q + (1 - q) = (1 : ℚ) by ring, one_pow]

/-- 相邻比（清分母形式），`i < n`：
`p_{i+1} · (i+1)(1-q) = p_i · (n-i) q`。 -/
theorem binomProb_succ_mul (n : ℕ) (q : ℚ) {i : ℕ} (hi : i < n) :
    binomProb n q (i + 1) * (((i + 1 : ℕ) : ℚ) * (1 - q)) =
      binomProb n q i * (((n - i : ℕ) : ℚ) * q) := by
  have hc : ((n.choose (i + 1) : ℚ) * ((i + 1 : ℕ) : ℚ)) =
      (n.choose i : ℚ) * ((n - i : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_succ_right_eq n i
  have hpow1 : (1 - q) ^ (n - i) = (1 - q) ^ (n - (i + 1)) * (1 - q) := by
    have h1 : n - (i + 1) + 1 = n - i := by omega
    rw [← h1, pow_succ]
  unfold binomProb
  rw [pow_succ q i, hpow1]
  calc (n.choose (i + 1) : ℚ) * (q ^ i * q) * (1 - q) ^ (n - (i + 1)) *
        (((i + 1 : ℕ) : ℚ) * (1 - q))
      = ((n.choose (i + 1) : ℚ) * ((i + 1 : ℕ) : ℚ)) *
          (q ^ i * q * ((1 - q) ^ (n - (i + 1)) * (1 - q))) := by ring
    _ = ((n.choose i : ℚ) * ((n - i : ℕ) : ℚ)) *
          (q ^ i * q * ((1 - q) ^ (n - (i + 1)) * (1 - q))) := by rw [hc]
    _ = (n.choose i : ℚ) * q ^ i * ((1 - q) ^ (n - (i + 1)) * (1 - q)) *
          (((n - i : ℕ) : ℚ) * q) := by ring

/-- 在 `i < D = n q` 时相邻比至少 `1`，即 `p_i ≤ p_{i+1}`。 -/
theorem binomProb_succ_ge_of_lt {n D : ℕ} {q : ℚ} (hn : 1 ≤ n)
    (hDq : (D : ℚ) = (n : ℚ) * q) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    {i : ℕ} (hi : i < D) :
    binomProb n q i ≤ binomProb n q (i + 1) := by
  have hDn : D < n := by
    have hDnq : (D : ℚ) < (n : ℚ) := by
      have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
      nlinarith [hDq, hq0, hq1, hnq]
    exact_mod_cast hDnq
  have hin : i < n := lt_trans hi hDn
  have hq1' : q < 1 := by linarith
  have hr := binomProb_succ_mul n q hin
  have hpos : (0 : ℚ) < (((i + 1 : ℕ) : ℚ) * (1 - q)) := by
    have h1 : (0 : ℚ) < 1 - q := by linarith
    positivity
  have hcoef : (((i + 1 : ℕ) : ℚ) * (1 - q)) ≤ (((n - i : ℕ) : ℚ) * q) := by
    have hiD : (i : ℚ) + 1 ≤ (D : ℚ) := by exact_mod_cast Nat.succ_le_of_lt hi
    have hni : ((n - i : ℕ) : ℚ) = (n : ℚ) - (i : ℚ) := by
      rw [Nat.cast_sub (le_of_lt hin)]
    rw [hni]
    have hstep : (n : ℚ) * q + q ≥ (i : ℚ) + 1 := by nlinarith [hDq, hq0, hiD]
    push_cast
    nlinarith [hstep]
  have hp0 : (0 : ℚ) ≤ binomProb n q i := by
    unfold binomProb
    have h1 : (0 : ℚ) ≤ 1 - q := by linarith
    positivity
  have hle : binomProb n q i * (((i + 1 : ℕ) : ℚ) * (1 - q)) ≤
      binomProb n q (i + 1) * (((i + 1 : ℕ) : ℚ) * (1 - q)) := by
    rw [hr]
    exact mul_le_mul_of_nonneg_left hcoef hp0
  exact le_of_mul_le_mul_right hle hpos

/-- 在 `D ≤ i < n` 时相邻比至多 `1`，即 `p_{i+1} ≤ p_i`。 -/
theorem binomProb_succ_le_of_le {n D : ℕ} {q : ℚ} (_hn : 1 ≤ n)
    (hDq : (D : ℚ) = (n : ℚ) * q) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    {i : ℕ} (hDi : D ≤ i) (hin : i < n) :
    binomProb n q (i + 1) ≤ binomProb n q i := by
  have hq1' : q < 1 := by linarith
  have hr := binomProb_succ_mul n q hin
  have hpos : (0 : ℚ) < (((i + 1 : ℕ) : ℚ) * (1 - q)) := by
    have h1 : (0 : ℚ) < 1 - q := by linarith
    positivity
  have hcoef : (((n - i : ℕ) : ℚ) * q) ≤ (((i + 1 : ℕ) : ℚ) * (1 - q)) := by
    have hDi' : (D : ℚ) ≤ (i : ℚ) := by exact_mod_cast hDi
    have hni : ((n - i : ℕ) : ℚ) = (n : ℚ) - (i : ℚ) := by
      rw [Nat.cast_sub (le_of_lt hin)]
    rw [hni]
    have hstep : (n : ℚ) * q + q ≤ (i : ℚ) + 1 := by nlinarith [hDq, hDi', hq1]
    push_cast
    nlinarith [hstep]
  have hp0 : (0 : ℚ) ≤ binomProb n q i := by
    unfold binomProb
    have h1 : (0 : ℚ) ≤ 1 - q := by linarith
    positivity
  have hle : binomProb n q (i + 1) * (((i + 1 : ℕ) : ℚ) * (1 - q)) ≤
      binomProb n q i * (((i + 1 : ℕ) : ℚ) * (1 - q)) := by
    rw [hr]
    exact mul_le_mul_of_nonneg_left hcoef hp0
  exact le_of_mul_le_mul_right hle hpos

/-- 众数性质：对 `i ≤ n`，`p_i ≤ p_D`（`D = n q`, `0 < q < 1/2`）。 -/
theorem binomProb_le_mode {n D : ℕ} {q : ℚ} (hn : 1 ≤ n)
    (hDq : (D : ℚ) = (n : ℚ) * q) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    {i : ℕ} (hin : i ≤ n) :
    binomProb n q i ≤ binomProb n q D := by
  have hDn : D < n := by
    have hDnq : (D : ℚ) < (n : ℚ) := by
      have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
      nlinarith [hDq, hq0, hq1, hnq]
    exact_mod_cast hDnq
  rcases le_total i D with hiD | hDi
  · -- `i ≤ D`：沿 `p_k ≤ p_{k+1}` 上升
    have hup : ∀ m, i ≤ m → m ≤ D → binomProb n q i ≤ binomProb n q m := by
      intro m him
      induction m, him using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ m hmm ih =>
          intro hmd
          have hlt : m < D := by omega
          exact le_trans (ih (by omega)) (binomProb_succ_ge_of_lt hn hDq hq0 hq1 hlt)
    exact hup D hiD le_rfl
  · -- `D ≤ i ≤ n`：沿 `p_{k+1} ≤ p_k` 下降
    have hdown : ∀ m, D ≤ m → m ≤ i → binomProb n q m ≤ binomProb n q D := by
      intro m hDm
      induction m, hDm using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ m hDm ih =>
          intro hmi
          have hmn : m < n := lt_of_lt_of_le (by omega) hin
          exact le_trans (binomProb_succ_le_of_le hn hDq hq0 hq1 hDm hmn) (ih (by omega))
    exact hdown i hDi le_rfl

/-- 众数下界（乘法形式）：`1 ≤ (n+1) p_D`。 -/
theorem one_le_succ_mul_binomProb {n D : ℕ} {q : ℚ} (hn : 1 ≤ n)
    (hDq : (D : ℚ) = (n : ℚ) * q) (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    (1 : ℚ) ≤ ((n + 1 : ℕ) : ℚ) * binomProb n q D := by
  have hsum := sum_binomProb n q
  have hle : (∑ i ∈ Finset.range (n + 1), binomProb n q i) ≤
      ∑ i ∈ Finset.range (n + 1), binomProb n q D := by
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_range] at hi
    exact binomProb_le_mode hn hDq hq0 hq1 (by omega : i ≤ n)
  rw [hsum] at hle
  have hcard : (∑ i ∈ Finset.range (n + 1), binomProb n q D) =
      ((n + 1 : ℕ) : ℚ) * binomProb n q D := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rwa [hcard] at hle

/-- 众数下界（除法形式）：`p_D ≥ 1/(n+1)`。 -/
theorem inv_succ_le_binomProb {n D : ℕ} {q : ℚ} (hn : 1 ≤ n)
    (hDq : (D : ℚ) = (n : ℚ) * q) (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    (1 : ℚ) / ((n + 1 : ℕ) : ℚ) ≤ binomProb n q D := by
  have hmode := one_le_succ_mul_binomProb hn hDq hq0 hq1
  have hpos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by positivity
  rw [div_le_iff₀ hpos]
  linarith

/-! ## 三、二元熵与 `d` 的恒等式 -/

/-- 二元熵（自然对数）：`h_e(q) = -q ln q - (1-q) ln(1-q)`。 -/
noncomputable def hEnt (q : ℝ) : ℝ := -q * Real.log q - (1 - q) * Real.log (1 - q)

/-- 熵恒等式：`t = 1 - 2q` 时 `d(t) = ln 2 - h_e(q)`。 -/
theorem d_eq_log2_sub_hEnt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    d (1 - 2 * q) = Real.log 2 - hEnt q := by
  unfold d hEnt
  have hA : 1 + (1 - 2 * q) = 2 * (1 - q) := by ring
  have hB : 1 - (1 - 2 * q) = 2 * q := by ring
  have hlogA : Real.log (1 + (1 - 2 * q)) = Real.log 2 + Real.log (1 - q) := by
    rw [hA, Real.log_mul (by norm_num) (by linarith)]
  have hlogB : Real.log (1 - (1 - 2 * q)) = Real.log 2 + Real.log q := by
    rw [hB, Real.log_mul (by norm_num) (by linarith)]
  rw [hlogA, hlogB]
  ring

/-! ## 四、体积的对数下界（熵下界） -/

/-- `ln V ≥ n·h_e(q) - ln(n+1)`（`D = n q`, `0 < q < 1/2`）。
证明：众数 `p_D ≥ 1/(n+1)`、`V ≥ C(n,D)`、二项式公式与清分母取对数。 -/
theorem log_binomVol_ge {n D : ℕ} {q : ℚ} (hn : 1 ≤ n)
    (hDq : (D : ℚ) = (n : ℚ) * q) (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    (n : ℝ) * hEnt (q : ℝ) - Real.log ((n : ℝ) + 1) ≤ Real.log (binomVol n D : ℝ) := by
  have hqR0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  have hqR1 : (q : ℝ) < 1 := by
    have h : (q : ℝ) < ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hq1
    have h2 : ((1 / 2 : ℚ) : ℝ) = (1 : ℝ) / 2 := by norm_num
    linarith
  have hDn : D ≤ n := by
    have h1 : (D : ℚ) ≤ (n : ℚ) := by
      have hnq : (0 : ℚ) ≤ (n : ℚ) := by positivity
      nlinarith [hDq, hq0, hq1, hnq]
    exact_mod_cast h1
  have hmode : (1 : ℚ) ≤ ((n + 1 : ℕ) : ℚ) * binomProb n q D :=
    one_le_succ_mul_binomProb hn hDq hq0 hq1
  have hmodeR : (1 : ℝ) ≤ ((n : ℝ) + 1) *
      ((Nat.choose n D : ℝ) * (q : ℝ) ^ D * (1 - (q : ℝ)) ^ (n - D)) := by
    have h : ((1 : ℚ) : ℝ) ≤ ((((n + 1 : ℕ) : ℚ) * binomProb n q D : ℚ) : ℝ) := by
      exact_mod_cast hmode
    have hcast : ((((n + 1 : ℕ) : ℚ) * binomProb n q D : ℚ) : ℝ) =
        ((n : ℝ) + 1) * ((Nat.choose n D : ℝ) * (q : ℝ) ^ D * (1 - (q : ℝ)) ^ (n - D)) := by
      unfold binomProb
      push_cast
      ring
    rwa [hcast] at h
  have hchoose_pos : (0 : ℝ) < (Nat.choose n D : ℝ) := by
    exact_mod_cast Nat.choose_pos hDn
  have h1qRpos : (0 : ℝ) < 1 - (q : ℝ) := by linarith
  have hlogprod : 0 ≤ Real.log (((n : ℝ) + 1) *
      ((Nat.choose n D : ℝ) * (q : ℝ) ^ D * (1 - (q : ℝ)) ^ (n - D))) :=
    Real.log_nonneg hmodeR
  have hexpand : Real.log (((n : ℝ) + 1) *
      ((Nat.choose n D : ℝ) * (q : ℝ) ^ D * (1 - (q : ℝ)) ^ (n - D))) =
      Real.log ((n : ℝ) + 1) + Real.log (Nat.choose n D : ℝ) +
        (D : ℝ) * Real.log (q : ℝ) + ((n : ℝ) - D) * Real.log (1 - (q : ℝ)) := by
    have hch : (Nat.choose n D : ℝ) ≠ 0 := ne_of_gt hchoose_pos
    rw [show ((n : ℝ) + 1) * ((Nat.choose n D : ℝ) * (q : ℝ) ^ D * (1 - (q : ℝ)) ^ (n - D))
        = ((n : ℝ) + 1) * ((Nat.choose n D : ℝ) * ((q : ℝ) ^ D * (1 - (q : ℝ)) ^ (n - D))) by ring]
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_mul hch (by positivity)]
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_pow, Real.log_pow]
    rw [Nat.cast_sub hDn]
    ring
  rw [hexpand] at hlogprod
  have hDqR : (D : ℝ) = (n : ℝ) * (q : ℝ) := by exact_mod_cast hDq
  have hcomb : (D : ℝ) * Real.log (q : ℝ) + ((n : ℝ) - D) * Real.log (1 - (q : ℝ)) =
      -((n : ℝ) * hEnt (q : ℝ)) := by
    rw [hDqR]
    unfold hEnt
    ring
  have hchoose_ge : (n : ℝ) * hEnt (q : ℝ) - Real.log ((n : ℝ) + 1) ≤
      Real.log (Nat.choose n D : ℝ) := by
    linarith [hlogprod, hcomb]
  have hlogV_ge : Real.log (Nat.choose n D : ℝ) ≤ Real.log (binomVol n D : ℝ) := by
    apply Real.log_le_log hchoose_pos
    exact_mod_cast choose_le_binomVol n D
  linarith

/-! ## 五、`d` 的上下界 -/

/-- `d` 的导数写成 `dSlope + x`（旧 `dSlope = d' - x`）。 -/
theorem hasDerivAt_d_eq {x : ℝ} (h1 : -1 < x) (h2 : x < 1) :
    HasDerivAt d (dSlope x + x) x := by
  have h := MathlibEnv.V6R22.hasDerivAt_d h1 h2
  convert h using 1
  unfold dSlope
  ring

/-- `d` 在 `[0,1]` 上的下界 `t²/2 ≤ d(t)`（复用 R22 `d_ge_sq`）。 -/
theorem d_ge_sq_half {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t ^ 2 / 2 ≤ d t :=
  MathlibEnv.V6R22.d_ge_sq h0 h1

/-- 在 `[0,t]` 上 `dSlope x ≤ x · t²/(1-t²)`（用于 `d` 的上界）。 -/
theorem dSlope_le_mul {t x : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hx0 : 0 ≤ x) (hxt : x ≤ t) :
    dSlope x ≤ x * (t ^ 2 / (1 - t ^ 2)) := by
  let c : ℝ := t ^ 2 / (1 - t ^ 2)
  have hderiv : ∀ y : ℝ, 0 < y → y < t →
      HasDerivAt (fun z : ℝ => z * c - dSlope z) (c - y ^ 2 / (1 - y ^ 2)) y := by
    intro y hy0 hyt
    have hy1 : y < 1 := lt_trans hyt ht1
    have hlin : HasDerivAt (fun z : ℝ => z * c) c y := by
      simpa using (hasDerivAt_id y).mul_const c
    have hds := MathlibEnv.V6R22.hasDerivAt_dSlope (by linarith) hy1
    exact hlin.sub hds
  have hmono : MonotoneOn (fun z : ℝ => z * c - dSlope z) (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
    · have hlin : ContinuousOn (fun z : ℝ => z * c) (Set.Icc 0 t) :=
        (continuous_id.mul continuous_const).continuousOn
      have hds : ContinuousOn dSlope (Set.Icc 0 t) :=
        MathlibEnv.V6R22.continuousOn_dSlope.mono
          (fun z hz => ⟨hz.1, lt_of_le_of_lt hz.2 ht1⟩)
      exact hlin.sub hds
    · intro y hy
      rw [interior_Icc] at hy
      exact (hderiv y hy.1 hy.2).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      have hy0 : 0 < y := hy.1
      have hyt : y < t := hy.2
      have hy1 : y < 1 := lt_trans hyt ht1
      rw [(hderiv y hy0 hyt).deriv]
      have hfrac : y ^ 2 / (1 - y ^ 2) ≤ c := by
        unfold c
        have hden : 0 < 1 - y ^ 2 := by nlinarith
        have hdent : 0 < 1 - t ^ 2 := by nlinarith
        rw [div_le_div_iff₀ hden hdent]
        nlinarith [sq_nonneg (t - y), hy0, hyt]
      linarith
  have h0mem : (0 : ℝ) ∈ Set.Icc 0 t := ⟨le_rfl, ht0.le⟩
  have hxmem : x ∈ Set.Icc 0 t := ⟨hx0, hxt⟩
  have h := hmono h0mem hxmem hx0
  have hd0 : dSlope 0 = 0 := by unfold dSlope; norm_num
  simp only [zero_mul, hd0, sub_zero] at h
  have hle' : dSlope x ≤ x * c := by linarith
  simpa [c] using hle'

/-- `d` 的上界 `d(t) ≤ t²/(2(1-t²))`（`0 < t < 1`），复用 `hasDerivAt_d`、`hasDerivAt_dSlope`。 -/
theorem d_le_sq_div {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    d t ≤ t ^ 2 / (2 * (1 - t ^ 2)) := by
  let c : ℝ := t ^ 2 / (1 - t ^ 2)
  have hc1 : 1 + c = 1 / (1 - t ^ 2) := by
    unfold c
    have h : (1 - t ^ 2) ≠ 0 := by nlinarith
    field_simp
    ring
  have hderiv : ∀ y : ℝ, 0 < y → y < t →
      HasDerivAt (fun z : ℝ => d z - z ^ 2 * (1 + c) / 2) (dSlope y - y * c) y := by
    intro y hy0 hyt
    have hy1 : y < 1 := lt_trans hyt ht1
    have hd := hasDerivAt_d_eq (by linarith) hy1
    have hq : HasDerivAt (fun z : ℝ => z ^ 2 * (1 + c) / 2) (y * (1 + c)) y := by
      have h1 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y := by
        simpa using hasDerivAt_pow (𝕜 := ℝ) 2 y
      have h2 := (h1.mul_const (1 + c)).div_const 2
      convert h2 using 1
      ring
    have hsub := hd.sub hq
    convert hsub using 1
    unfold dSlope
    ring
  have hcont : ContinuousOn (fun z : ℝ => d z - z ^ 2 * (1 + c) / 2) (Set.Icc 0 t) := by
    have hp : Continuous fun z : ℝ => z ^ 2 * (1 + c) / 2 := by fun_prop
    exact (MathlibEnv.V6R22.continuous_d.continuousOn).sub hp.continuousOn
  have hanti : AntitoneOn (fun z : ℝ => d z - z ^ 2 * (1 + c) / 2) (Set.Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hcont ?_ ?_
    · intro y hy
      rw [interior_Icc] at hy
      exact (hderiv y hy.1 hy.2).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      have hy0 : 0 < y := hy.1
      have hyt : y < t := hy.2
      rw [(hderiv y hy0 hyt).deriv]
      have hle : dSlope y ≤ y * c := by
        have := dSlope_le_mul (t := t) ht0 ht1 hy0.le hyt.le
        simpa [c] using this
      linarith
  have h0mem : (0 : ℝ) ∈ Set.Icc 0 t := ⟨le_rfl, ht0.le⟩
  have htmem : t ∈ Set.Icc 0 t := ⟨ht0.le, le_rfl⟩
  have h := hanti h0mem htmem ht0.le
  have hF0 : (fun z : ℝ => d z - z ^ 2 * (1 + c) / 2) 0 = 0 := by simp
  rw [hF0] at h
  change d t - t ^ 2 * (1 + c) / 2 ≤ 0 at h
  have hval : t ^ 2 * (1 + c) / 2 = t ^ 2 / (2 * (1 - t ^ 2)) := by
    rw [hc1]
    have h : (1 - t ^ 2) ≠ 0 := by nlinarith
    field_simp
  linarith [h, hval]

/-- `d` 的上下界：`0 ≤ t < 1` 时 `t²/2 ≤ d(t) ≤ t²/(2(1-t²))`。 -/
theorem d_bounds {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    t ^ 2 / 2 ≤ d t ∧ d t ≤ t ^ 2 / (2 * (1 - t ^ 2)) := by
  constructor
  · exact MathlibEnv.V6R22.d_ge_sq h0 h1.le
  · rcases eq_or_lt_of_le h0 with rfl | ht0
    · norm_num
    · exact d_le_sq_div ht0 h1

/-- `0 < t < 1` 时 `d(t) > 0`。 -/
theorem d_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 < d t := by
  have h := MathlibEnv.V6R22.d_ge_sq h0.le h1.le
  nlinarith [sq_pos_of_pos h0]

end Ball

end MathlibEnv.V6R23

