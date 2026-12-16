/-
# MathlibEnv.V6R23.Budget

V6R23 P0-C3（`c-budget`）：**纯预算引理**，不含任何机器细节。

给定整数 `a ≥ 2`、`b ≥ 1` 与实数 `c > 0`，令预算档 `R_K = b * a^K`（`K : ℕ`）。
若单调函数 `F : ℕ → ℝ` 满足 `K * c ≤ F (R_K)` 对所有 `K` 成立，则对任意 `r ≥ R_1`，
取最大档 `K = budgetIndex a b r`（满足 `R_K ≤ r` 且 `R_{K+1} > r`），由单调性
`F r ≥ F (R_K) ≥ K c`，又 `ln r < ln R_{K+1} = ln b + (K+1) ln a`，故

    F r / ln r ≥ K c / (ln b + (K+1) ln a) → c / ln a.

结论对**所有足够大的 `r`** 成立，而非只沿子列 `r = R_K`：

    ∀ η > 0, ∀ᶠ r, c / ln a - η ≤ F r / ln r.

本文件还证明档位函数 `budgetIndex` 趋于无穷（`budgetIndex_tendsto_atTop`）以及
比值 `(1 + 1/K) ln a + ln b / K → ln a`（`budget_ratio_tendsto`），
并可给 `liminf` 形式（`budget_liminf_lower`，需 `F r / ln r` 最终有上界）。

主声明（全限定名）：
- `MathlibEnv.V6R23.Budget.budgetR`
- `MathlibEnv.V6R23.Budget.budgetIndex`
- `MathlibEnv.V6R23.Budget.budgetIndex_tendsto_atTop`
- `MathlibEnv.V6R23.Budget.budget_ratio_tendsto`
- `MathlibEnv.V6R23.Budget.budget_eventually_lower`
- `MathlibEnv.V6R23.Budget.budget_liminf_lower`

依赖：仅 Mathlib。`Capacity.lean` 将用 `F = rateC` 实例化。
-/
import Mathlib

open Filter
open scoped BigOperators Topology

namespace MathlibEnv.V6R23

namespace Budget

/-! ## 一、预算档 `R_K = b * a^K` 与最大档 `budgetIndex` -/

/-- 预算档 `R_K = b * a^K`。 -/
def budgetR (a b K : ℕ) : ℕ := b * a ^ K

/-- 不超过 `r` 的最大档 `K`（`r ≥ R_1` 时即 `max {K : R_K ≤ r}`）。 -/
def budgetIndex (a b r : ℕ) : ℕ :=
  Nat.findGreatest (fun K : ℕ => budgetR a b K ≤ r) r

@[simp] theorem budgetR_zero (a b : ℕ) : budgetR a b 0 = b := by simp [budgetR]

theorem budgetR_succ (a b K : ℕ) : budgetR a b (K + 1) = budgetR a b K * a := by
  simp [budgetR, pow_succ, mul_assoc]

theorem budgetR_pos {a b K : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) : 0 < budgetR a b K :=
  Nat.mul_pos (by omega) (pow_pos (by omega) K)

/-- `R_K ≥ 2^K`。 -/
theorem budgetR_ge_two_pow {a b K : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) :
    2 ^ K ≤ budgetR a b K := by
  unfold budgetR
  calc 2 ^ K ≤ a ^ K := Nat.pow_le_pow_left ha K
    _ = 1 * a ^ K := (one_mul _).symm
    _ ≤ b * a ^ K := Nat.mul_le_mul_right (a ^ K) hb

/-- 档位严格小于对应预算：`K < R_K`。 -/
theorem budgetR_gt_index {a b K : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) :
    K < budgetR a b K :=
  lt_of_lt_of_le Nat.lt_two_pow_self (budgetR_ge_two_pow ha hb)

/-- `R_K` 严格递增（`a ≥ 2`、`b ≥ 1`）。 -/
theorem budgetR_strictMono {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) :
    StrictMono (fun K => budgetR a b K) := by
  intro K L hKL
  unfold budgetR
  refine Nat.mul_lt_mul_of_pos_left ?_ (by omega)
  exact Nat.pow_lt_pow_right (by omega : 1 < a) hKL

theorem budgetR_mono {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) :
    Monotone (fun K => budgetR a b K) :=
  (budgetR_strictMono ha hb).monotone

/-- `R_1 = b * a ≥ b`。 -/
theorem budgetR_one_ge_b (a b : ℕ) (ha : 2 ≤ a) : b ≤ budgetR a b 1 := by
  unfold budgetR
  simpa using Nat.mul_le_mul_left b (show 1 ≤ a by omega)

/-- `R_1 = b * a ≥ 2`。 -/
theorem two_le_budgetR_one {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) :
    2 ≤ budgetR a b 1 := by
  have h1 : 2 = 1 * 2 := by norm_num
  rw [h1]
  unfold budgetR
  simpa using Nat.mul_le_mul hb ha

/-! ## 二、`budgetIndex` 的基本性质 -/

/-- 若 `b ≤ r`，则 `R_{budgetIndex a b r} ≤ r`（最大档确实可行）。 -/
theorem budgetIndex_spec {a b r : ℕ} (hr : b ≤ r) :
    budgetR a b (budgetIndex a b r) ≤ r := by
  have h0 : budgetR a b 0 ≤ r := by simpa [budgetR] using hr
  exact Nat.findGreatest_spec (P := fun K : ℕ => budgetR a b K ≤ r) (m := 0) (n := r)
    (Nat.zero_le r) h0

theorem budgetIndex_le (a b r : ℕ) : budgetIndex a b r ≤ r :=
  Nat.findGreatest_le r

/-- 任何可行档 `K`（`R_K ≤ r`）都不超过最大档。 -/
theorem le_budgetIndex {a b r K : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b)
    (h : budgetR a b K ≤ r) : K ≤ budgetIndex a b r := by
  have hKr : K ≤ r := le_trans (le_of_lt (budgetR_gt_index ha hb)) h
  exact Nat.le_findGreatest hKr h

/-- `r ≥ R_1` 时最大档至少为 `1`。 -/
theorem budgetIndex_pos {a b r : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hr : budgetR a b 1 ≤ r) : 1 ≤ budgetIndex a b r :=
  le_budgetIndex ha hb hr

/-- `r ≥ R_1` 时最大档严格小于 `r`（故 `K+1 ≤ r`）。 -/
theorem budgetIndex_lt {a b r : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hr : budgetR a b 1 ≤ r) : budgetIndex a b r < r := by
  have hspec : budgetR a b (budgetIndex a b r) ≤ r :=
    budgetIndex_spec (le_trans (budgetR_one_ge_b a b ha) hr)
  exact lt_of_lt_of_le (budgetR_gt_index ha hb) hspec

/-- `r ≥ R_1` 时下一档严格越过 `r`：`r < R_{K+1}`。 -/
theorem budgetIndex_next {a b r : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) :
    r < budgetR a b (budgetIndex a b r + 1) := by
  by_contra hle
  push Not at hle
  have h := le_budgetIndex ha hb hle
  omega

/-- 最大档 `K(r) → ∞`。 -/
theorem budgetIndex_tendsto_atTop {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) :
    Tendsto (fun r : ℕ => budgetIndex a b r) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro N
  refine ⟨budgetR a b N, fun r hr => ?_⟩
  exact le_budgetIndex ha hb hr

/-- 比值极限：`(1 + 1/K) ln a + ln b / K → ln a`。 -/
theorem budget_ratio_tendsto {a b : ℕ} (_ha : 2 ≤ a) (_hb : 1 ≤ b) :
    Tendsto (fun K : ℕ =>
        (1 + 1 / (K : ℝ)) * Real.log (a : ℝ) + Real.log (b : ℝ) / (K : ℝ))
      atTop (𝓝 (Real.log (a : ℝ))) := by
  set A : ℝ := Real.log (a : ℝ) with hA
  set B : ℝ := Real.log (b : ℝ) with hB
  have hlim : Tendsto (fun K : ℕ => A + (A + B) / (K : ℝ)) atTop (𝓝 A) := by
    have hdiv : Tendsto (fun K : ℕ => (A + B) / (K : ℝ)) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := A)).add hdiv
  have hEq : (fun K : ℕ => A + (A + B) / (K : ℝ)) =ᶠ[atTop]
      (fun K : ℕ => (1 + 1 / (K : ℝ)) * A + B / (K : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with K hK
    have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
    field_simp
    ring
  have hEq2 : (fun K : ℕ => (1 + 1 / (K : ℝ)) * A + B / (K : ℝ)) =ᶠ[atTop]
      (fun K : ℕ => (1 + 1 / (K : ℝ)) * Real.log (a : ℝ) + Real.log (b : ℝ) / (K : ℝ)) := by
    filter_upwards with K
    rw [← hA, ← hB]
  exact Tendsto.congr' hEq2 (Tendsto.congr' hEq hlim)

/-! ## 三、主预算引理：所有足够大的 `r` -/

/-- **纯预算主引理**：若 `K * c ≤ F (b * a^K)` 对所有 `K` 成立，`F` 单调，`a ≥ 2`、`b ≥ 1`、
`c > 0`，则 `F r / ln r` 的下极限至少为 `c / ln a`，且该下界对**所有足够大的 `r`** 成立：

    ∀ η > 0, ∀ᶠ r in atTop, c / ln a - η ≤ F r / ln r.

证明不依赖 `r` 落在档位上：对任意大 `r`，取最大可行档 `K = budgetIndex a b r`，
有 `R_K ≤ r < R_{K+1}`，由单调性 `F r ≥ F R_K ≥ K c`，且
`ln r < ln R_{K+1} = ln b + (K+1) ln a`，于是
`F r / ln r ≥ K c / (ln b + (K+1) ln a) ≥ c / ln a - η`（对 `K ≥ K0(η)`）。
-/
theorem budget_eventually_lower {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) {F : ℕ → ℝ}
    (hmono : Monotone F) {c : ℝ} (hc : 0 < c)
    (hF : ∀ K : ℕ, (K : ℝ) * c ≤ F (budgetR a b K)) :
    ∀ η : ℝ, 0 < η → ∀ᶠ r : ℕ in atTop,
      c / Real.log (a : ℝ) - η ≤ F r / Real.log (r : ℝ) := by
  intro η hη
  set A : ℝ := Real.log (a : ℝ) with hAdef
  set B : ℝ := Real.log (b : ℝ) with hBdef
  have hA : 0 < A := by
    rw [hAdef]
    exact Real.log_pos (by exact_mod_cast (show 1 < a by omega))
  have hB : 0 ≤ B := by
    rw [hBdef]
    exact Real.log_nonneg (by exact_mod_cast hb)
  have habpos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hbbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  -- 取 `K0` 使 `c (B + A) / (A^2 η) < K0`。
  obtain ⟨K0, hK0⟩ := exists_nat_gt (c * (B + A) / (A ^ 2 * η))
  -- 阈值：`r ≥ max R_1 R_{K0}`。
  refine Filter.eventually_atTop.mpr
    ⟨max (budgetR a b 1) (budgetR a b K0), fun r hr => ?_⟩
  have hr1 : budgetR a b 1 ≤ r := le_trans (le_max_left _ _) hr
  have hrK0 : budgetR a b K0 ≤ r := le_trans (le_max_right _ _) hr
  have hb_le_r : b ≤ r := le_trans (budgetR_one_ge_b a b ha) hr1
  have hr2 : 2 ≤ r := le_trans (two_le_budgetR_one ha hb) hr1
  set K : ℕ := budgetIndex a b r with hKdef
  have hKspec : budgetR a b K ≤ r := budgetIndex_spec hb_le_r
  have hKpos : 1 ≤ K := budgetIndex_pos ha hb hr1
  have hKnext : r < budgetR a b (K + 1) := budgetIndex_next ha hb
  have hK0le : K0 ≤ K := le_budgetIndex ha hb hrK0
  -- `F r ≥ K c`
  have hFr : (K : ℝ) * c ≤ F r := by
    have h1 : F (budgetR a b K) ≤ F r := hmono hKspec
    exact le_trans (hF K) h1
  -- `ln r ≤ B + (K+1) A`
  have hlnr_le : Real.log (r : ℝ) ≤ B + ((K : ℝ) + 1) * A := by
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hlt : (r : ℝ) < (budgetR a b (K + 1) : ℕ) := by exact_mod_cast hKnext
    have hlog : Real.log (r : ℝ) ≤ Real.log (budgetR a b (K + 1) : ℝ) :=
      le_of_lt (Real.log_lt_log hrpos hlt)
    have hcast : (budgetR a b (K + 1) : ℝ) = (b : ℝ) * (a : ℝ) ^ (K + 1) := by
      unfold budgetR
      push_cast
      ring
    rw [hcast, Real.log_mul hbbpos.ne' (pow_ne_zero _ habpos.ne'), Real.log_pow] at hlog
    have hKcast : (((K + 1 : ℕ)) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
    rw [hKcast] at hlog
    rw [← hAdef, ← hBdef] at hlog
    exact hlog
  have hln_pos : 0 < Real.log (r : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < r by omega)
  have hden_pos : 0 < B + ((K : ℝ) + 1) * A := by positivity
  -- 关键实不等式
  have hkey : c / A - η ≤ (K : ℝ) * c / (B + ((K : ℝ) + 1) * A) := by
    have hfrac_lt : c * (B + A) / (A * (B + ((K : ℝ) + 1) * A)) < η := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : c * (B + A) < η * (A ^ 2 * ((K : ℝ) + 1)) := by
        have hx : c * (B + A) / (A ^ 2 * η) < (K : ℝ) + 1 := by
          have hK0le' : (K0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK0le
          linarith
        have hx' : c * (B + A) < ((K : ℝ) + 1) * (A ^ 2 * η) := by
          rwa [div_lt_iff₀ (by positivity : (0 : ℝ) < A ^ 2 * η)] at hx
        calc c * (B + A) < ((K : ℝ) + 1) * (A ^ 2 * η) := hx'
          _ = η * (A ^ 2 * ((K : ℝ) + 1)) := by ring
      have h2 : η * (A ^ 2 * ((K : ℝ) + 1)) ≤ η * (A * (B + ((K : ℝ) + 1) * A)) := by
        apply mul_le_mul_of_nonneg_left _ hη.le
        nlinarith [mul_nonneg hA.le hB]
      linarith
    have hEq : c / A - (K : ℝ) * c / (B + ((K : ℝ) + 1) * A)
        = c * (B + A) / (A * (B + ((K : ℝ) + 1) * A)) := by
      field_simp
      ring
    linarith
  -- `K c / (B + (K+1) A) ≤ F r / ln r`
  have hstep : (K : ℝ) * c / (B + ((K : ℝ) + 1) * A) ≤ F r / Real.log (r : ℝ) := by
    rw [div_le_div_iff₀ hden_pos hln_pos]
    calc (K : ℝ) * c * Real.log (r : ℝ)
        ≤ (K : ℝ) * c * (B + ((K : ℝ) + 1) * A) :=
          mul_le_mul_of_nonneg_left hlnr_le (by positivity)
      _ ≤ F r * (B + ((K : ℝ) + 1) * A) :=
          mul_le_mul_of_nonneg_right hFr hden_pos.le
  exact le_trans hkey hstep

/-- `liminf` 形式：若 `F r / ln r` 最终有上界，则 `c / ln a ≤ liminf F r / ln r`。 -/
theorem budget_liminf_lower {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) {F : ℕ → ℝ}
    (hmono : Monotone F) {c : ℝ} (hc : 0 < c)
    (hF : ∀ K : ℕ, (K : ℝ) * c ≤ F (budgetR a b K))
    (hbdd : ∃ M : ℝ, ∀ᶠ r : ℕ in atTop, F r / Real.log (r : ℝ) ≤ M)
    (hlbdd : ∀ᶠ r : ℕ in atTop, 0 ≤ F r / Real.log (r : ℝ)) :
    c / Real.log (a : ℝ) ≤
      Filter.liminf (fun r : ℕ => F r / Real.log (r : ℝ)) Filter.atTop := by
  obtain ⟨M, hM⟩ := hbdd
  refine (Filter.le_liminf_iff
    (u := fun r : ℕ => F r / Real.log (r : ℝ))
    (isCoboundedUnder_ge_of_eventually_le Filter.atTop hM)
    ⟨0, hlbdd⟩).mpr ?_
  intro y hy
  have hη : 0 < (c / Real.log (a : ℝ) - y) / 2 := by linarith
  filter_upwards [budget_eventually_lower ha hb hmono hc hF _ hη] with r hr
  linarith

end Budget

end MathlibEnv.V6R23
