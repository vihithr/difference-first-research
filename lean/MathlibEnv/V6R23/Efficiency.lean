/-
# MathlibEnv.V6R23.Efficiency

V6R23 P0-C2（分析）：从 C1 有限覆盖码到**无条件高效率静态码本**（PLAN §C.3 第 2–3 条）。

本文件负责：

* `exists_log_overhead`：对数开销可被任意线性项摊薄：对 `C ≥ 0`、`δ > 0`，充分大的 `n` 满足
  `C (2 ln(n+1) + ln 2) < n δ`（初等证明：`ln(n+1) ≤ 2√(n+1) ≤ 4√n`，`ln 2 ≤ 1`）。
* `Efficiency.efficient_block_param`（有限参数版，E 组与 C.5 用）：固定有理 `q = a/b`（`0 < a`, `2a < b`），
  令 `t = 1 - 2a/b`、`n = m b`、`D = m a`；对**所有** `m ≥ 1` 有满射码本 `f : (Fin (m b) → Bool) → Fin k` 满足
  - `2 ≤ k`、`f` 满射；
  - `(blockW f : ℝ) ≥ (m b) t²`；
  - `ln k ≤ (m b) d(t) + 2 ln(m b + 1) + ln 2`。
  （两个界对一切 `m ≥ 1` 成立；无需阈值。）
* `Efficiency.efficient_block_param_rat`：同一结论按 `q : ℚ` 的分母倍数 `n = m * q.den` 表述。
* `Efficiency.efficient_block_param_t`：同一结论按**固定有理 `t ∈ (0,1)`** 表述（C.5 / E 组最直接：
  `t` 为有理阈值时取 `a = t.den − t.num`, `b = 2 t.den`，`n = m b` 沿分母倍数，`W ≥ n t²`、`ln k ≤ n d(t)+2ln(n+1)+ln2`）。
* 根 `MathlibEnv.V6R23.exists_efficient_block`：
  `∀ ε > 0, ∃ n k f, 1 ≤ n ∧ 2 ≤ k ∧ Surjective f ∧ (2 − ε) ln k < (blockW f : ℝ)`。

证明要点：取 `B` 使 `t = 1/B` 足够小（`t² < ε/4`），令 `q = (B−1)/(2B)`。
由 `d(t) ≤ t²/[2(1−t²)]` 得 `t²/d(t) ≥ 2(1−t²) > 2 − ε`，故 `δ := t² − (2−ε)d(t) > 0`；
`efficient_block_param` 给 `W ≥ n t²`、`ln k ≤ n d(t) + 2ln(n+1) + ln2`；
取 `n` 充分大使 `(2−ε)(2ln(n+1)+ln2) < nδ`，于是
`(2−ε) ln k ≤ (2−ε)n d(t) + (2−ε)(2ln(n+1)+ln2) < n t² ≤ W`。

依赖：`Mathlib`、`MathlibEnv.V6R22.Rate`（`d`、`blockW`）、`MathlibEnv.V6R23.Ball`（球体积/熵/d 界）、
C1 `MathlibEnv.V6R23.Cover` 的根定理 `MathlibEnv.V6R23.cover_to_block`。
本文件不修改任何 R22/R23 其他模块；禁用词 0 命中；公理仅白名单。
-/
import Mathlib
import MathlibEnv.V6R22.Rate
import MathlibEnv.V6R23.Ball
import MathlibEnv.V6R23.Cover

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R23

open MathlibEnv.V6R22 (d blockW)
open MathlibEnv.V6R23.Ball

namespace Efficiency

/-! ## 一、对数开销摊薄引理 -/

/-- 对 `C ≥ 0`、`δ > 0`，充分大的 `n` 满足 `C (2 ln(n+1) + ln 2) < n δ`。 -/
theorem exists_log_overhead (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      C * (2 * Real.log ((n : ℝ) + 1) + Real.log 2) < (n : ℝ) * δ := by
  rcases eq_or_lt_of_le hC with hC0 | hCpos
  · subst hC0
    refine ⟨1, le_rfl, fun n hn => ?_⟩
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    simp only [zero_mul]
    exact mul_pos hnpos hδ
  · obtain ⟨N0, hN0⟩ := exists_nat_gt ((9 * C / δ) ^ 2)
    refine ⟨max N0 1, le_max_right _ _, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnN0 : N0 ≤ n := le_trans (le_max_left _ _) hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hnge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hN0' : (9 * C / δ) ^ 2 < (n : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast hnN0)
    have hxpos : 0 < 9 * C / δ := by positivity
    have hsqrtpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
    have hlt : 9 * C / δ < Real.sqrt (n : ℝ) := by
      rw [Real.lt_sqrt hxpos.le]
      exact hN0'
    have hlt2 : 9 * C < Real.sqrt (n : ℝ) * δ := by
      have h := mul_lt_mul_of_pos_right hlt hδ
      have h' : (9 * C / δ) * δ = 9 * C := by field_simp
      linarith [h, h']
    have hlog1 : Real.log ((n : ℝ) + 1) ≤ 2 * Real.sqrt ((n : ℝ) + 1) := by
      have hsq : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have hsge : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        linarith
      have hlog_s : Real.log (Real.sqrt ((n : ℝ) + 1)) ≤ Real.sqrt ((n : ℝ) + 1) - 1 :=
        Real.log_le_sub_one_of_pos (by linarith)
      have hlog_eq : Real.log ((n : ℝ) + 1) = 2 * Real.log (Real.sqrt ((n : ℝ) + 1)) := by
        rw [← hsq, Real.log_pow]
        norm_num
      rw [hlog_eq]
      linarith
    have hsqrt2 : Real.sqrt ((n : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · rw [mul_pow, Real.sq_sqrt hnpos.le]
        linarith
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      simpa using hnge1
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hbound : 2 * Real.log ((n : ℝ) + 1) + Real.log 2 ≤ 9 * Real.sqrt (n : ℝ) := by
      linarith [hlog1, hsqrt2, hsqrt1, hlog2]
    have hCbound : C * (2 * Real.log ((n : ℝ) + 1) + Real.log 2) ≤ C * (9 * Real.sqrt (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hbound hCpos.le
    have hlt3 : 9 * C * Real.sqrt (n : ℝ) < (n : ℝ) * δ := by
      have h := mul_lt_mul_of_pos_right hlt2 hsqrtpos
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := by
        rw [← sq, Real.sq_sqrt hnpos.le]
      calc 9 * C * Real.sqrt (n : ℝ) < (Real.sqrt (n : ℝ) * δ) * Real.sqrt (n : ℝ) := h
        _ = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * δ := by ring
        _ = (n : ℝ) * δ := by rw [hsq]
    have hC9 : C * (9 * Real.sqrt (n : ℝ)) = 9 * C * Real.sqrt (n : ℝ) := by ring
    linarith [hCbound, hC9, hlt3]

/-! ## 二、有限参数版码本（消费 C1 + 球体积） -/

/-- **有限参数版**：固定 `a, b`（`q = a/b ∈ (0,1/2)`，`t = 1 - 2a/b`），
对每个 `m ≥ 1`，码长 `n = m b`、半径 `D = m a` 存在满射码本，得分 `≥ n t²`，
且 `ln k ≤ n d(t) + 2 ln(n+1) + ln 2`。 -/
theorem efficient_block_param (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : 2 * a < b) :
    ∀ m : ℕ, 1 ≤ m →
      ∃ k : ℕ, ∃ f : (Fin (m * b) → Bool) → Fin k,
        2 ≤ k ∧ Function.Surjective f ∧
        (blockW f : ℝ) ≥ (m * b : ℝ) * (1 - 2 * (a : ℝ) / (b : ℝ)) ^ 2 ∧
        Real.log (k : ℝ) ≤ (m * b : ℝ) * d (1 - 2 * (a : ℝ) / (b : ℝ)) +
          2 * Real.log ((m * b : ℕ) + 1) + Real.log 2 := by
  intro m hm
  have hm0 : 0 < m := hm
  have hn1 : 1 ≤ m * b := Nat.mul_pos hm0 hb
  have hD : 2 * (m * a) < m * b := by
    have h := Nat.mul_lt_mul_of_pos_left hab hm0
    rw [show 2 * (m * a) = m * (2 * a) by ring]
    exact h
  -- 有理参数 `q = a/b`
  have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  have hq0 : (0 : ℚ) < (a : ℚ) / (b : ℚ) := by
    exact div_pos (by exact_mod_cast ha) hbQ
  have hq1 : (a : ℚ) / (b : ℚ) < 1 / 2 := by
    rw [div_lt_iff₀ hbQ]
    have h2 : (2 : ℚ) * (a : ℚ) < (b : ℚ) := by exact_mod_cast hab
    linarith
  have hDq : ((m * a : ℕ) : ℚ) = ((m * b : ℕ) : ℚ) * ((a : ℚ) / (b : ℚ)) := by
    push_cast
    field_simp
  -- C1
  obtain ⟨k, hk2, f, hf, hkbound, hW⟩ := cover_to_block (m * b) (m * a) hn1 hD
  -- W 下界（ℚ → ℝ）
  have hWq : (blockW f : ℚ) ≥ ((m * b : ℕ) : ℚ) * (1 - 2 * (a : ℚ) / (b : ℚ)) ^ 2 := by
    have hratio : (2 * ((m * a : ℕ) : ℚ)) / ((m * b : ℕ) : ℚ) = 2 * (a : ℚ) / (b : ℚ) := by
      push_cast
      field_simp
    have h := hW
    rw [hratio] at h
    exact h
  have hW_R : (blockW f : ℝ) ≥ (m * b : ℝ) * (1 - 2 * (a : ℝ) / (b : ℝ)) ^ 2 := by
    have h : ((blockW f : ℚ) : ℝ) ≥
        ((((m * b : ℕ) : ℚ) * (1 - 2 * (a : ℚ) / (b : ℚ)) ^ 2 : ℚ) : ℝ) := by
      exact_mod_cast hWq
    push_cast at h
    simpa [Nat.cast_mul] using h
  -- 体积与 `k` 的界
  have hVpos : 0 < binomVol (m * b) (m * a) := binomVol_pos (m * b) (m * a)
  have hV1 : 1 ≤ binomVol (m * b) (m * a) := one_le_binomVol (m * b) (m * a)
  have hVle : binomVol (m * b) (m * a) ≤ 2 ^ (m * b) := binomVol_le_two_pow (m * b) (m * a)
  have hkbound' : k ≤ (m * b + 1) *
      ((2 ^ (m * b) + binomVol (m * b) (m * a) - 1) / binomVol (m * b) (m * a)) := by
    simpa only [binomVol] using hkbound
  have hnum : 2 ^ (m * b) + binomVol (m * b) (m * a) - 1 ≤ 2 ^ (m * b + 1) := by
    have hpow : 2 ^ (m * b + 1) = 2 ^ (m * b) + 2 ^ (m * b) := by rw [pow_succ]; ring
    omega
  have hdiv : (2 ^ (m * b) + binomVol (m * b) (m * a) - 1) / binomVol (m * b) (m * a) ≤
      2 ^ (m * b + 1) / binomVol (m * b) (m * a) :=
    Nat.div_le_div_right hnum
  have hkbound2 : k ≤ (m * b + 1) * (2 ^ (m * b + 1) / binomVol (m * b) (m * a)) :=
    le_trans hkbound' (Nat.mul_le_mul_left _ hdiv)
  have hkV : k * binomVol (m * b) (m * a) ≤ (m * b + 1) * 2 ^ (m * b + 1) := by
    calc k * binomVol (m * b) (m * a)
        ≤ ((m * b + 1) * (2 ^ (m * b + 1) / binomVol (m * b) (m * a))) *
            binomVol (m * b) (m * a) :=
          Nat.mul_le_mul_right _ hkbound2
      _ = (m * b + 1) * ((2 ^ (m * b + 1) / binomVol (m * b) (m * a)) *
            binomVol (m * b) (m * a)) := by ring
      _ ≤ (m * b + 1) * 2 ^ (m * b + 1) :=
          Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  -- 取对数
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    have hk0 : 0 < k := lt_of_lt_of_le (by norm_num : 0 < 2) hk2
    exact_mod_cast hk0
  have hVposR : (0 : ℝ) < (binomVol (m * b) (m * a) : ℝ) := by exact_mod_cast hVpos
  have hkVR : (k : ℝ) * (binomVol (m * b) (m * a) : ℝ) ≤
      (((m * b : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (m * b + 1) := by
    exact_mod_cast hkV
  have hlog_le : Real.log ((k : ℝ) * (binomVol (m * b) (m * a) : ℝ)) ≤
      Real.log ((((m * b : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (m * b + 1)) :=
    Real.log_le_log (by positivity) hkVR
  have hlogk_split : Real.log ((k : ℝ) * (binomVol (m * b) (m * a) : ℝ)) =
      Real.log (k : ℝ) + Real.log (binomVol (m * b) (m * a) : ℝ) :=
    Real.log_mul (ne_of_gt hkpos) (ne_of_gt hVposR)
  have hlogrhs : Real.log ((((m * b : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (m * b + 1)) =
      Real.log (((m * b : ℕ) : ℝ) + 1) + (((m * b : ℕ) : ℝ) + 1) * Real.log 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log (((m * b : ℕ) : ℝ) + 1) +
      (((m * b : ℕ) : ℝ) + 1) * Real.log 2 -
        Real.log (binomVol (m * b) (m * a) : ℝ) := by
    linarith [hlog_le, hlogk_split, hlogrhs]
  -- 熵下界
  have hlogV := log_binomVol_ge (q := (a : ℚ) / (b : ℚ)) hn1 hDq hq0 hq1
  have hqcast : (((a : ℚ) / (b : ℚ)) : ℝ) = (a : ℝ) / (b : ℝ) := by
    push_cast
    ring
  have hlogV' : ((m * b : ℕ) : ℝ) * hEnt ((a : ℝ) / (b : ℝ)) -
      Real.log (((m * b : ℕ) : ℝ) + 1) ≤
        Real.log (binomVol (m * b) (m * a) : ℝ) := by
    simpa [hqcast] using hlogV
  have hlogk_le2 : Real.log (k : ℝ) ≤ 2 * Real.log (((m * b : ℕ) : ℝ) + 1) +
      (((m * b : ℕ) : ℝ) + 1) * Real.log 2 -
        ((m * b : ℕ) : ℝ) * hEnt ((a : ℝ) / (b : ℝ)) := by
    linarith [hlogk_le, hlogV']
  -- 熵恒等式
  have hqR0 : (0 : ℝ) < (a : ℝ) / (b : ℝ) := by positivity
  have hqR1 : (a : ℝ) / (b : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]
    have h2 : (2 : ℝ) * (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    linarith
  have hd_eq : d (1 - 2 * ((a : ℝ) / (b : ℝ))) = Real.log 2 - hEnt ((a : ℝ) / (b : ℝ)) :=
    d_eq_log2_sub_hEnt hqR0 hqR1
  have halg : (((m * b : ℕ) : ℝ) + 1) * Real.log 2 -
      ((m * b : ℕ) : ℝ) * hEnt ((a : ℝ) / (b : ℝ)) =
      ((m * b : ℕ) : ℝ) * d (1 - 2 * ((a : ℝ) / (b : ℝ))) + Real.log 2 := by
    rw [hd_eq]
    ring
  have hlogk_final : Real.log (k : ℝ) ≤
      ((m * b : ℕ) : ℝ) * d (1 - 2 * ((a : ℝ) / (b : ℝ))) +
        2 * Real.log (((m * b : ℕ) : ℝ) + 1) + Real.log 2 := by
    linarith [hlogk_le2, halg]
  refine ⟨k, f, hk2, hf, hW_R, ?_⟩
  have h := hlogk_final
  have hdarg : (1 - 2 * (a : ℝ) / (b : ℝ)) = 1 - 2 * ((a : ℝ) / (b : ℝ)) := by
    rw [mul_div_assoc]
  rw [hdarg]
  push_cast at h ⊢
  exact h

/-- **有限参数版（有理 `q` 的分母倍数）**：固定 `q : ℚ` 且 `0 < q < 1/2`，对每个 `m ≥ 1`，
码长 `n = m * q.den` 存在满射码本，得分 `≥ n (1-2q)²`，`ln k ≤ n d(1-2q) + 2 ln(n+1) + ln 2`。 -/
theorem efficient_block_param_rat (q : ℚ) (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    ∀ m : ℕ, 1 ≤ m →
      ∃ k : ℕ, ∃ f : (Fin (m * q.den) → Bool) → Fin k,
        2 ≤ k ∧ Function.Surjective f ∧
        (blockW f : ℝ) ≥ (m * q.den : ℝ) * (1 - 2 * (q : ℝ)) ^ 2 ∧
        Real.log (k : ℝ) ≤ (m * q.den : ℝ) * d (1 - 2 * (q : ℝ)) +
          2 * Real.log ((m * q.den : ℕ) + 1) + Real.log 2 := by
  have hnumpos : 0 < q.num := Rat.num_pos.mpr hq0
  have htoNat : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg (le_of_lt hnumpos)
  have ha : 0 < q.num.toNat := by omega
  have hb : 0 < q.den := Rat.den_pos q
  have hab : 2 * q.num.toNat < q.den := by
    have hqden_pos : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast Rat.den_pos q
    have h2q : 2 * (q : ℚ) < 1 := by linarith [hq1]
    have h2num : (2 * q.num : ℤ) < (q.den : ℤ) := by
      have h := mul_lt_mul_of_pos_right h2q hqden_pos
      have hnum : (q.num : ℚ) = (q : ℚ) * (q.den : ℚ) := (Rat.mul_den_eq_num q).symm
      have hQ : (((2 * q.num : ℤ) : ℚ)) < ((q.den : ℤ) : ℚ) := by
        push_cast
        rw [hnum]
        linarith [h]
      exact_mod_cast hQ
    have h2nat : ((2 * q.num.toNat : ℕ) : ℤ) < (q.den : ℤ) := by
      push_cast
      rw [htoNat]
      exact h2num
    exact_mod_cast h2nat
  have hqR : ((q.num.toNat : ℝ) / (q.den : ℝ)) = (q : ℝ) := by
    have h1 : ((q.num.toNat : ℚ) / (q.den : ℚ)) = q := by
      have h2 : (q.num.toNat : ℚ) = (q.num : ℚ) := by exact_mod_cast htoNat
      rw [h2]
      exact Rat.num_div_den q
    have h2 : (((q.num.toNat : ℚ) / (q.den : ℚ) : ℚ) : ℝ) = (q : ℝ) := by rw [h1]
    push_cast at h2
    exact h2
  intro m hm
  obtain ⟨k, f, hk2, hf, hW, hlog⟩ := efficient_block_param q.num.toNat q.den ha hb hab m hm
  have h1 : (2 * (q.num.toNat : ℝ) / (q.den : ℝ)) = 2 * (q : ℝ) := by
    rw [mul_div_assoc, hqR]
  refine ⟨k, f, hk2, hf, ?_, ?_⟩
  · rwa [h1] at hW
  · rwa [h1] at hlog

/-- **有限参数版（固定有理 `t ∈ (0,1)` 形式，C.5 / E 组可直接用）**：
对每个 `m ≥ 1`，取 `a = t.den − t.num`, `b = 2 t.den`（`n = m b` 沿分母倍数），
存在满射码本 `f : (Fin (m * (2 * t.den)) → Bool) → Fin k` 使
`(blockW f : ℝ) ≥ n t²` 且 `ln k ≤ n d(t) + 2 ln(n+1) + ln 2`。 -/
theorem efficient_block_param_t (t : ℚ) (ht0 : 0 < t) (ht1 : t < 1) :
    ∀ m : ℕ, 1 ≤ m →
      ∃ k : ℕ, ∃ f : (Fin (m * (2 * t.den)) → Bool) → Fin k,
        2 ≤ k ∧ Function.Surjective f ∧
        (blockW f : ℝ) ≥ (m * (2 * t.den) : ℝ) * (t : ℝ) ^ 2 ∧
        Real.log (k : ℝ) ≤ (m * (2 * t.den) : ℝ) * d (t : ℝ) +
          2 * Real.log ((m * (2 * t.den) : ℕ) + 1) + Real.log 2 := by
  have hnumpos : 0 < t.num := Rat.num_pos.mpr ht0
  have htoNat : (t.num.toNat : ℤ) = t.num := Int.toNat_of_nonneg (le_of_lt hnumpos)
  have hnum_lt : t.num.toNat < t.den := by
    have hdenpos : (0 : ℚ) < (t.den : ℚ) := by exact_mod_cast Rat.den_pos t
    have hlt : (t.num : ℚ) / (t.den : ℚ) < 1 := by
      rw [Rat.num_div_den t]
      exact ht1
    rw [div_lt_one hdenpos] at hlt
    have hnat : ((t.num.toNat : ℕ) : ℚ) < (t.den : ℚ) := by
      have h : (t.num.toNat : ℚ) = (t.num : ℚ) := by exact_mod_cast htoNat
      rw [h]
      exact hlt
    exact_mod_cast hnat
  have ha : 0 < t.den - t.num.toNat := by omega
  have hb : 0 < 2 * t.den := by have := Rat.den_pos t; omega
  have hab : 2 * (t.den - t.num.toNat) < 2 * t.den := by omega
  have htR : (t : ℝ) = (t.num.toNat : ℝ) / (t.den : ℝ) := by
    have hnum : (t.num.toNat : ℝ) = (t.num : ℝ) := by exact_mod_cast htoNat
    rw [Rat.cast_def, hnum]
  have ht' : (1 : ℝ) - 2 * ((t.den - t.num.toNat : ℕ) : ℝ) / ((2 * t.den : ℕ) : ℝ) =
      (t : ℝ) := by
    have hsub : ((t.den - t.num.toNat : ℕ) : ℝ) = (t.den : ℝ) - (t.num.toNat : ℝ) := by
      rw [Nat.cast_sub (by omega : t.num.toNat ≤ t.den)]
    have hden : (t.den : ℝ) ≠ 0 := by
      have := Rat.den_pos t
      exact_mod_cast (Nat.pos_iff_ne_zero.mp this)
    rw [hsub, htR]
    push_cast
    field_simp
    ring
  intro m hm
  obtain ⟨k, f, hk2, hf, hW, hlog⟩ :=
    efficient_block_param (t.den - t.num.toNat) (2 * t.den) ha hb hab m hm
  refine ⟨k, f, hk2, hf, ?_, ?_⟩
  · have hcast : ((m : ℝ) * ↑(2 * t.den) : ℝ) = ((m : ℝ) * (2 * ↑t.den) : ℝ) := by
      push_cast
      ring
    rw [ht'] at hW
    rwa [hcast] at hW
  · have hcast : ((m : ℝ) * ↑(2 * t.den) : ℝ) = ((m : ℝ) * (2 * ↑t.den) : ℝ) := by
      push_cast
      ring
    rw [ht'] at hlog
    rwa [hcast] at hlog

end Efficiency

/-! ## 三、根主定理：无条件高效率码本 -/

/-- **主出口 `exists_efficient_block`**：对任意 `ε > 0`，存在满射静态码本
`f : (Fin n → Bool) → Fin k`，`1 ≤ n`, `2 ≤ k`，使 `(2 − ε) ln k < blockW f`。
即码本率 `blockW f / ln k` 可任意接近 `2`（首项最优）。 -/
theorem exists_efficient_block :
    ∀ ε : ℝ, 0 < ε → ∃ n k : ℕ, ∃ f : (Fin n → Bool) → Fin k,
      1 ≤ n ∧ 2 ≤ k ∧ Function.Surjective f ∧
      (2 - ε) * Real.log (k : ℝ) < (blockW f : ℝ) := by
  intro ε hε
  by_cases hε2 : 2 ≤ ε
  · -- `ε ≥ 2`：左端 `≤ 0`，任取 `n=3, D=1` 的覆盖码即得正得分
    obtain ⟨k, hk2, f, hf, -, hW⟩ := cover_to_block 3 1 (by norm_num) (by norm_num)
    refine ⟨3, k, f, by norm_num, hk2, hf, ?_⟩
    have hW' : (blockW f : ℝ) ≥ 1 / 3 := by
      have h : ((blockW f : ℚ) : ℝ) ≥ ((3 : ℚ) * (1 - (2 * (1 : ℚ)) / 3) ^ 2 : ℚ) := by
        exact_mod_cast hW
      norm_num at h
      simpa using h
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hln : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk1
    have h2ε : 2 - ε ≤ 0 := by linarith
    have hL : (2 - ε) * Real.log (k : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h2ε hln
    linarith
  · have hε2lt : ε < 2 := lt_of_not_ge hε2
    have hε2pos : 0 < 2 - ε := by linarith
    -- 取 `B` 使 `t = 1/B` 足够小：`4 < ε B`
    obtain ⟨B, hB⟩ := exists_nat_gt (max 2 (4 / ε))
    have hB2 : 2 ≤ B := by
      have h : (2 : ℝ) < (B : ℝ) := lt_of_le_of_lt (le_max_left _ _) hB
      exact_mod_cast h.le
    have hB4 : 4 < ε * (B : ℝ) := by
      have h : 4 / ε < (B : ℝ) := lt_of_le_of_lt (le_max_right _ _) hB
      have h' := (div_lt_iff₀ hε).mp h
      linarith
    have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
    -- `t = 1/B`
    let t : ℝ := 1 / (B : ℝ)
    have ht0 : 0 < t := by dsimp only [t]; positivity
    have ht1 : t < 1 := by
      dsimp only [t]
      rw [div_lt_one hBpos]
      have h : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
      exact h
    have ht_sq_le : t ^ 2 ≤ t := by
      have h : 0 < t * (1 - t) := mul_pos ht0 (by linarith)
      nlinarith
    have ht_sq_lt : t ^ 2 < ε / 4 := by
      have ht_lt : t < ε / 4 := by
        dsimp only [t]
        rw [div_lt_div_iff₀ hBpos (by norm_num : (0 : ℝ) < 4)]
        norm_num
        exact hB4
      exact lt_of_le_of_lt ht_sq_le ht_lt
    -- `δ = t² − (2−ε)d(t) > 0`
    let δ : ℝ := t ^ 2 - (2 - ε) * d t
    have hδ : 0 < δ := by
      have hdpos : 0 < d t := d_pos ht0 ht1
      have hdub : d t ≤ t ^ 2 / (2 * (1 - t ^ 2)) := (d_bounds ht0.le ht1).2
      have hden : 0 < 2 * (1 - t ^ 2) := by nlinarith
      have h2eps : 2 - ε < 2 * (1 - t ^ 2) := by nlinarith [ht_sq_lt, hε]
      have h1 : (2 - ε) * d t < (2 * (1 - t ^ 2)) * d t :=
        mul_lt_mul_of_pos_right h2eps hdpos
      have h2 : (2 * (1 - t ^ 2)) * d t ≤ (2 * (1 - t ^ 2)) * (t ^ 2 / (2 * (1 - t ^ 2))) :=
        mul_le_mul_of_nonneg_left hdub hden.le
      have hne : (1 - t ^ 2) ≠ 0 := by nlinarith [ht0, ht1]
      have h3 : (2 * (1 - t ^ 2)) * (t ^ 2 / (2 * (1 - t ^ 2))) = t ^ 2 := by
        field_simp
      dsimp only [δ]
      linarith
    -- 对数开销阈值
    obtain ⟨N, hN1, hN⟩ := Efficiency.exists_log_overhead (2 - ε) δ hε2pos.le hδ
    -- 取 `m = max N 1`，码长 `n = m * (2B)`
    set m : ℕ := max N 1 with hm_def
    have hm1 : 1 ≤ m := by rw [hm_def]; exact le_max_right N 1
    have hNm : N ≤ m := by rw [hm_def]; exact le_max_left N 1
    obtain ⟨k, f, hk2, hf, hW, hlog⟩ :=
      Efficiency.efficient_block_param (B - 1) (2 * B) (by omega) (by omega) (by omega) m hm1
    -- 参数相等：`1 − 2(B−1)/(2B) = 1/B = t`
    have ht' : (1 : ℝ) - 2 * ((B - 1 : ℕ) : ℝ) / ((2 * B : ℕ) : ℝ) = t := by
      dsimp only [t]
      have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBpos
      have hBsub : ((B - 1 : ℕ) : ℝ) = (B : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ B)]
        norm_num
      push_cast
      rw [hBsub]
      field_simp
      ring
    set M : ℝ := (↑m * ↑(2 * B) : ℝ) with hMdef
    have hM : M = ((m * (2 * B) : ℕ) : ℝ) := by
      rw [hMdef]
      push_cast
      ring
    have hW_M : (blockW f : ℝ) ≥ M * t ^ 2 := by
      have h := hW
      rw [ht'] at h
      exact h
    have hlog_M : Real.log (k : ℝ) ≤ M * d t + 2 * Real.log (M + 1) + Real.log 2 := by
      have h := hlog
      rw [ht'] at h
      rwa [← hM] at h
    -- 阈值应用
    have hnN : N ≤ m * (2 * B) := by
      have h2 : m ≤ m * (2 * B) := Nat.le_mul_of_pos_right m (by omega)
      omega
    have hov : (2 - ε) * (2 * Real.log (M + 1) + Real.log 2) < M * δ := by
      have h := hN (m * (2 * B)) hnN
      rwa [← hM] at h
    have hδ' : (2 - ε) * d t = t ^ 2 - δ := by dsimp only [δ]; ring
    have hL : (2 - ε) * Real.log (k : ℝ) ≤
        (2 - ε) * (M * d t + 2 * Real.log (M + 1) + Real.log 2) :=
      mul_le_mul_of_nonneg_left hlog_M hε2pos.le
    have hmain : (2 - ε) * (M * d t + 2 * Real.log (M + 1) + Real.log 2) < M * t ^ 2 := by
      have hterm : (2 - ε) * (M * d t) = M * (t ^ 2 - δ) := by
        rw [show (2 - ε) * (M * d t) = M * ((2 - ε) * d t) by ring, hδ']
      calc (2 - ε) * (M * d t + 2 * Real.log (M + 1) + Real.log 2)
          = (2 - ε) * (M * d t) + (2 - ε) * (2 * Real.log (M + 1) + Real.log 2) := by ring
        _ = M * (t ^ 2 - δ) + (2 - ε) * (2 * Real.log (M + 1) + Real.log 2) := by rw [hterm]
        _ < M * (t ^ 2 - δ) + M * δ := by linarith [hov]
        _ = M * t ^ 2 := by ring
    refine ⟨m * (2 * B), k, f, ?_, hk2, hf, ?_⟩
    · have hpos : 0 < m * (2 * B) := Nat.mul_pos (by omega) (by omega)
      omega
    · linarith [hL, hmain, hW_M]

end MathlibEnv.V6R23


