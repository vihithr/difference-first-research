/-
# MathlibEnv.V6R23Close.SyncEfficiency

V6R23 终审收尾 E 分析组：**静态高效率码本的存在性**（不含任何 `SyncBlockFamily` 假设），
并把该码本喂给全称的 `SyncBlockFamily` 接口，消去条件主定理里的 `hgood`。

## 主出口

* `exists_efficient_block_strict`：
  对每个 `δ > 0`，存在满射静态码本 `f : (Fin n → Bool) → Fin k`（`1 ≤ n`, `2 ≤ k`），
  `blockW f > 0` 且
  `(2 − δ) < (n+1)/(n+3/2) · blockW f / ln(2k)`。
  即块率 `(n+1)/(n+3/2) · W(f)/ln(2k)` 可任意接近 `2`。
* `good_blocks_of_all_family`：若每个满射码本都满足 `SyncBlockFamily`，则
  「对每个 `δ > 0` 存在满射码本满足 `SyncBlockFamily` 且上述不等式」成立，
  即 `MathlibEnv.V6R23.syncRateC_div_log_tendsto_of_good_blocks` 的 `hgood` 假设自动成立。

## 证明结构（PLAN §2.4）

1. 先把 `δ` 换成 `ε = min δ 1`（`2 − δ ≤ 2 − ε`，故关于 `ε` 的结论更松即可推出原结论）。
2. 取 `c = 2 − ε/2`（`ε ≤ 1` 时 `c ≥ 3/2`）。
3. 取充分大整数 `B`，令 `t = 1/B`（有理），使 `t² < ε/4`；于是
   `d t ≤ t²/(2(1−t²))` 给 `d t < t²/c`，即 `η := t² − c · d t > 0`。
4. 用 `Efficiency.efficient_block_param`（`a = B−1`, `b = 2B`）取 `m` 充分大，
   得码长 `n = m·(2B)`、满射码本 `f`，满足 `W ≥ n t²`、`ln k ≤ n d t + 2 ln(n+1) + ln 2`。
5. 用 `Efficiency.exists_log_overhead (C := 2c) (δ := η)` 取 `m` 更大，使
   `2c[2 ln(n+1) + ln 2] < n η`；再用 `2/ε < n` 保证 `(2−ε)(1 + 1/(2(n+1))) ≤ c`。
6. 拼装：`c ln(2k) = c ln 2 + c ln k ≤ n(t²−η) + 2c(ln(n+1)+ln 2) < n t² ≤ W`，
   即 `c < W/ln(2k)`，与 `(2−ε)(1 + 1/(2(n+1))) ≤ c` 合起来给出结论。

依赖：`Mathlib`、`MathlibEnv.V6R22.Rate`（`d`、`blockW`）、`MathlibEnv.V6R23.Ball`（`d` 的界）、
`MathlibEnv.V6R23.Efficiency`（参数化码本与对数摊薄）、`MathlibEnv.V6R23.SyncRate`（`SyncBlockFamily`）。
本文件不修改冻结模块；无占位证明，无额外公理。
-/
import Mathlib
import MathlibEnv.V6R22.Rate
import MathlibEnv.V6R23.Ball
import MathlibEnv.V6R23.Efficiency
import MathlibEnv.V6R23.SyncRate
import MathlibEnv.V6R23.SyncLower

open Finset Filter
open scoped BigOperators Topology

namespace MathlibEnv.V6R23Close

open MathlibEnv.V6R22 (d blockW)
open MathlibEnv.V6R23.Ball
open MathlibEnv.V6R23 (SyncBlockFamily)

namespace SyncEfficiency

set_option maxHeartbeats 1000000 in
/-- **静态高效率码本（`ε ≤ 1` 版）**：对 `0 < ε ≤ 1`，存在满射码本使
`(2 − ε) < (n+1)/(n+3/2) · W(f)/ln(2k)` 且 `W(f) > 0`。 -/
theorem exists_efficient_block_strict_aux (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ n k : ℕ, ∃ f : (Fin n → Bool) → Fin k,
      1 ≤ n ∧ 2 ≤ k ∧ Function.Surjective f ∧ 0 < (blockW f : ℝ) ∧
      (2 - ε) < ((n : ℝ) + 1) / ((n : ℝ) + 3 / 2) *
        ((blockW f : ℝ) / Real.log ((2 : ℝ) * (k : ℝ))) := by
  classical
  -- 取充分大 `B`，使 `t = 1/B` 足够小
  obtain ⟨B, hB⟩ := exists_nat_gt (max 2 (4 / ε))
  have hB2 : 2 ≤ B := by
    have h : (2 : ℝ) < (B : ℝ) := lt_of_le_of_lt (le_max_left _ _) hB
    exact_mod_cast h.le
  have hB4 : 4 < ε * (B : ℝ) := by
    have h : 4 / ε < (B : ℝ) := lt_of_le_of_lt (le_max_right _ _) hB
    have h' := (div_lt_iff₀ hε0).mp h
    linarith
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  set t : ℝ := 1 / (B : ℝ) with ht_def
  have ht0 : 0 < t := by rw [ht_def]; positivity
  have ht1 : t < 1 := by
    rw [ht_def, div_lt_one hBpos]
    exact_mod_cast (by omega : 1 < B)
  have ht_sq_le : t ^ 2 ≤ t := by
    have h : 0 < t * (1 - t) := mul_pos ht0 (by linarith)
    nlinarith
  have ht_sq_lt : t ^ 2 < ε / 4 := by
    have ht_lt : t < ε / 4 := by
      rw [ht_def, div_lt_div_iff₀ hBpos (by norm_num : (0 : ℝ) < 4)]
      norm_num
      exact hB4
    exact lt_of_le_of_lt ht_sq_le ht_lt
  -- `c = 2 − ε/2`
  set c : ℝ := 2 - ε / 2 with hc_def
  have hc_pos : 0 < c := by rw [hc_def]; linarith
  have hc_nonneg : 0 ≤ c := hc_pos.le
  -- `η = t² − c·d(t) > 0`
  set η : ℝ := t ^ 2 - c * d t with heta_def
  have hη : 0 < η := by
    have hdpos : 0 < d t := MathlibEnv.V6R23.Ball.d_pos ht0 ht1
    have hdub : d t ≤ t ^ 2 / (2 * (1 - t ^ 2)) :=
      (MathlibEnv.V6R23.Ball.d_bounds ht0.le ht1).2
    have hden : 0 < 2 * (1 - t ^ 2) := by nlinarith
    have ht2pos : 0 < t ^ 2 := by nlinarith
    -- `d t ≤ t²/(2(1−t²)) < t²/c`
    have hsplit : t ^ 2 / (2 * (1 - t ^ 2)) < t ^ 2 / c := by
      rw [div_lt_div_iff₀ hden hc_pos]
      rw [hc_def]
      nlinarith
    have hdlt : d t < t ^ 2 / c := lt_of_le_of_lt hdub hsplit
    have hmul : c * d t < c * (t ^ 2 / c) := mul_lt_mul_of_pos_left hdlt hc_pos
    have hcancel : c * (t ^ 2 / c) = t ^ 2 := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ (ne_of_gt hc_pos)
    rw [heta_def]
    linarith
  -- 对数开销阈值
  have h2c_nonneg : 0 ≤ 2 * c := by linarith
  obtain ⟨N, hN1, hN⟩ :=
    MathlibEnv.V6R23.Efficiency.exists_log_overhead (2 * c) η h2c_nonneg hη
  -- `m` 还要大到 `2/ε < n`
  obtain ⟨Nl, hNl⟩ := exists_nat_gt (2 / ε)
  set mb : ℕ := max (max N Nl) 1 with hmb_def
  have hmb1 : 1 ≤ mb := by rw [hmb_def]; omega
  have hNmb : N ≤ mb := by rw [hmb_def]; omega
  have hNlmb : Nl ≤ mb := by rw [hmb_def]; omega
  obtain ⟨k, f, hk2, hf, hW, hlog⟩ :=
    MathlibEnv.V6R23.Efficiency.efficient_block_param (B - 1) (2 * B)
      (by omega) (by omega) (by omega) mb hmb1
  -- 参数相等：`1 − 2(B−1)/(2B) = 1/B = t`
  have ht' : (1 : ℝ) - 2 * ((B - 1 : ℕ) : ℝ) / ((2 * B : ℕ) : ℝ) = t := by
    rw [ht_def]
    have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBpos
    have hBsub : ((B - 1 : ℕ) : ℝ) = (B : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ B)]
      norm_num
    push_cast
    rw [hBsub]
    field_simp
    ring
  -- 实数值 `M = mb·(2B)` 与两个进位
  set M : ℝ := (mb : ℝ) * ((2 * B : ℕ) : ℝ) with hMdef
  have hMpos : 0 < M := by
    rw [hMdef]
    have h2 : (0 : ℝ) < ((2 * B : ℕ) : ℝ) := by positivity
    have h1 : (0 : ℝ) < (mb : ℝ) := by positivity
    exact mul_pos h1 h2
  have hMc : ((mb * (2 * B) : ℕ) : ℝ) = M := by
    rw [hMdef]
    push_cast
    ring
  have hMc1 : ((mb * (2 * B) : ℕ) : ℝ) + 1 = M + 1 := by rw [hMc]
  -- 得分下界与对数上界（用 `M` 表述）
  have hW_M : (blockW f : ℝ) ≥ M * t ^ 2 := by
    have h := hW
    rw [ht'] at h
    exact h
  have hlog_M : Real.log (k : ℝ) ≤ M * d t + 2 * Real.log (M + 1) + Real.log 2 := by
    have h := hlog
    rw [ht'] at h
    rw [hMc1] at h
    exact h
  -- 对数开销的应用
  have hmb_le_n : mb ≤ mb * (2 * B) :=
    Nat.le_mul_of_pos_right mb (by omega : 0 < 2 * B)
  have hNn : N ≤ mb * (2 * B) := le_trans hNmb hmb_le_n
  have hov_raw := hN (mb * (2 * B)) hNn
  rw [hMc1, hMc] at hov_raw
  -- `2/ε < M`
  have hNl_le : (Nl : ℝ) ≤ M := by
    have h1 : (Nl : ℝ) ≤ (mb : ℝ) := by exact_mod_cast hNlmb
    have h2 : (mb : ℝ) ≤ M := by
      rw [hMdef]
      have h3 : (1 : ℝ) ≤ ((2 * B : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * B)
      have h0 : (0 : ℝ) ≤ (mb : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h3 h0]
    linarith
  have hM_gt : 2 / ε < M := lt_of_lt_of_le hNl hNl_le
  have hmul_eps : 2 < ε * M := by
    have h : 2 < M * ε := (div_lt_iff₀ hε0).mp hM_gt
    linarith [show M * ε = ε * M from mul_comm _ _]
  -- 第四步：`(2−ε)(1 + 1/(2(M+1))) ≤ c`
  have hstep4 : (2 - ε) * (1 + 1 / (2 * (M + 1))) ≤ c := by
    have hM1pos : (0 : ℝ) < 2 * (M + 1) := by nlinarith
    have hkey : (2 - ε) / (2 * (M + 1)) ≤ ε / 2 := by
      rw [div_le_div_iff₀ hM1pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have hexp : (2 - ε) * (1 + 1 / (2 * (M + 1))) =
        (2 - ε) + (2 - ε) / (2 * (M + 1)) := by
      field_simp
    have hmid : (2 - ε) + (2 - ε) / (2 * (M + 1)) ≤ 2 - ε / 2 := by linarith
    linarith [hexp, hmid, hc_def]
  -- 主链：`c·ln(2k) < W`
  have hkeyc : c * Real.log ((2 : ℝ) * (k : ℝ)) < (blockW f : ℝ) := by
    have hkpos : (0 : ℝ) < (k : ℝ) := by
      exact_mod_cast (show 0 < k by omega)
    have hlog2k : Real.log ((2 : ℝ) * (k : ℝ)) = Real.log 2 + Real.log (k : ℝ) :=
      Real.log_mul (by norm_num) (ne_of_gt hkpos)
    have hdt : c * d t = t ^ 2 - η := by rw [heta_def]; ring
    have hlogNN : 0 ≤ Real.log (M + 1) := Real.log_nonneg (by linarith)
    calc c * Real.log ((2 : ℝ) * (k : ℝ))
        = c * Real.log 2 + c * Real.log (k : ℝ) := by rw [hlog2k]; ring
      _ ≤ c * Real.log 2 + c * (M * d t + 2 * Real.log (M + 1) + Real.log 2) := by
          have := mul_le_mul_of_nonneg_left hlog_M hc_nonneg
          linarith
      _ = M * (t ^ 2 - η) + 2 * c * (Real.log (M + 1) + Real.log 2) := by
          rw [← hdt]; ring
      _ ≤ M * (t ^ 2 - η) + 2 * c * (2 * Real.log (M + 1) + Real.log 2) := by
          have hle : Real.log (M + 1) + Real.log 2 ≤
              2 * Real.log (M + 1) + Real.log 2 := by linarith
          have := mul_le_mul_of_nonneg_left hle h2c_nonneg
          linarith
      _ < M * (t ^ 2 - η) + M * η := by
          have h' : M * (t ^ 2 - η) + 2 * c * (2 * Real.log (M + 1) + Real.log 2) <
              M * (t ^ 2 - η) + M * η := by linarith [hov_raw]
          exact h'
      _ = M * t ^ 2 := by ring
      _ ≤ (blockW f : ℝ) := hW_M
  -- `W > 0`
  have hWpos : 0 < (blockW f : ℝ) := by
    have : 0 < M * t ^ 2 := mul_pos hMpos (by nlinarith)
    linarith
  -- `c < W/ln(2k)`
  have hLpos : 0 < Real.log ((2 : ℝ) * (k : ℝ)) := by
    have h4 : (1 : ℝ) < (2 : ℝ) * (k : ℝ) := by
      have h2k : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      nlinarith
    exact Real.log_pos h4
  have hratio : c < (blockW f : ℝ) / Real.log ((2 : ℝ) * (k : ℝ)) :=
    (lt_div_iff₀ hLpos).mpr hkeyc
  -- 由 `(2−ε)(1 + 1/(2(M+1))) ≤ c < W/ln` 得结论
  have hcomb : (2 - ε) * (1 + 1 / (2 * (M + 1))) <
      (blockW f : ℝ) / Real.log ((2 : ℝ) * (k : ℝ)) :=
    lt_of_le_of_lt hstep4 hratio
  have hratio_eq : (1 + 1 / (2 * (M + 1))) = (M + 3 / 2) / (M + 1) := by
    field_simp
    ring
  have hgoal_M : (2 - ε) < (M + 1) / (M + 3 / 2) *
      ((blockW f : ℝ) / Real.log ((2 : ℝ) * (k : ℝ))) := by
    have hposr : 0 < 1 + 1 / (2 * (M + 1)) := by positivity
    have hdiv : (2 - ε) < ((blockW f : ℝ) / Real.log ((2 : ℝ) * (k : ℝ))) /
        (1 + 1 / (2 * (M + 1))) := by
      rw [lt_div_iff₀ hposr]
      exact hcomb
    have heq : ((blockW f : ℝ) / Real.log ((2 : ℝ) * (k : ℝ))) /
        (1 + 1 / (2 * (M + 1))) =
        (M + 1) / (M + 3 / 2) *
          ((blockW f : ℝ) / Real.log ((2 : ℝ) * (k : ℝ))) := by
      rw [hratio_eq]
      field_simp
    rw [heq] at hdiv
    exact hdiv
  refine ⟨mb * (2 * B), k, f, ?_, hk2, hf, hWpos, ?_⟩
  · exact Nat.mul_pos hmb1 (by omega)
  · rw [hMc]
    exact hgoal_M

set_option maxHeartbeats 1000000 in
/-- **主出口**：对每个 `δ > 0`，存在满射静态码本使
`(2 − δ) < (n+1)/(n+3/2) · W(f)/ln(2k)` 且 `W(f) > 0`。
即块率可任意接近同步容量上限 `2`。 -/
theorem exists_efficient_block_strict :
    ∀ δ : ℝ, 0 < δ → ∃ n k : ℕ, ∃ f : (Fin n → Bool) → Fin k,
      1 ≤ n ∧ 2 ≤ k ∧ Function.Surjective f ∧ 0 < (blockW f : ℝ) ∧
      (2 - δ) < ((n : ℝ) + 1) / ((n : ℝ) + 3 / 2) *
        ((blockW f : ℝ) / Real.log ((2 : ℝ) * (k : ℝ))) := by
  intro δ hδ
  have hmin_pos : 0 < min δ 1 := lt_min hδ (by norm_num)
  have hmin_le : min δ 1 ≤ 1 := min_le_right δ 1
  obtain ⟨n, k, f, hn, hk, hf, hW, hratio⟩ :=
    exists_efficient_block_strict_aux (min δ 1) hmin_pos hmin_le
  refine ⟨n, k, f, hn, hk, hf, hW, ?_⟩
  have hle : 2 - δ ≤ 2 - min δ 1 := by
    have := min_le_left δ 1
    linarith
  exact lt_of_le_of_lt hle hratio

/-- **消费引理**：若每个满射码本都满足 `SyncBlockFamily`，则对每个 `δ > 0` 存在
满射码本同时满足 `SyncBlockFamily` 与 `(2−δ) < (n+1)/(n+3/2)·W(f)/ln(2k)`。
这正是 `syncRateC_div_log_tendsto_of_good_blocks` 的 `hgood` 假设。 -/
theorem good_blocks_of_all_family
    (hfam : ∀ (n k : ℕ) (f : (Fin n → Bool) → Fin k),
      1 ≤ n → 2 ≤ k → Function.Surjective f → SyncBlockFamily n k f) :
    ∀ δ : ℝ, 0 < δ → ∃ n k : ℕ, ∃ f : (Fin n → Bool) → Fin k,
      1 ≤ n ∧ 2 ≤ k ∧ Function.Surjective f ∧ SyncBlockFamily n k f ∧
      (2 - δ) < ((n : ℝ) + 1) / ((n : ℝ) + 3 / 2) *
        ((blockW f : ℝ) / Real.log ((2 : ℝ) * (k : ℝ))) := by
  intro δ hδ
  obtain ⟨n, k, f, hn, hk, hf, hW, hratio⟩ := exists_efficient_block_strict δ hδ
  exact ⟨n, k, f, hn, hk, hf, hfam n k f hn hk hf, hratio⟩

end SyncEfficiency

end MathlibEnv.V6R23Close
