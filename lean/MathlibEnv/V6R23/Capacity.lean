/-
# MathlibEnv.V6R23.Capacity

V6R23 P0-C3（`c-budget`）：总记忆量 `rateC` 的无穷和刻画与全预算渐近。

主出口（根命名空间 `MathlibEnv.V6R23`）：

* `rateC_eq_sSup_tsum`：对 `r ≥ 1`，`rateC r` 等于「所有状态数 `≤ r` 的强连通、严格正平稳
  机器的无穷和 `∑' m, Λ(m+1)`」的上确界。可和性由 `Λ(m) ≥ 0` 与有限窗口上界
  `rate_window_sum_le`（`h = 0` 边界单独处理）先证；非负级数的 `tsum` 等于部分和上确界，
  再对机器集合取上确界；空集问题由单状态机 `oneMachine` 消除。
* `rateC_div_log_tendsto`：`rateC r / ln r → 2`（沿 `r → ∞`）。上界为 `rateC_le_two_log`；
  下界对任意 `b < 2`，取 `ε = (2−b)/2`，由 C2 `exists_efficient_block` 固定码本 `(n,k,f)` 后
  应用纯预算引理 `Budget.budget_eventually_lower`，得到**所有充分大 `r`** 的
  `b < rateC r / ln r`；再用 `tendsto_order` 夹逼。不只沿 `r = R_K`。

辅助声明（`MathlibEnv.V6R23.Capacity`）：
`lamM_nonneg`、`oneMachine_lamM_zero`、`tsum_eq_sSup_range_of_nonneg`、`summable_lamM`、
`rateCTsumSet`、`rateC_eventually_lower`、`rateC_ge_of_block_K_le`。

依赖：`MathlibEnv.V6R22.Rate`、`MathlibEnv.V6R22.RateC`、`MathlibEnv.V6R23.Budget`、
`MathlibEnv.V6R23.Efficiency`（C2，`exists_efficient_block`）。
-/
import Mathlib
import MathlibEnv.V6R22.Rate
import MathlibEnv.V6R22.RateC
import MathlibEnv.V6R23.Budget
import MathlibEnv.V6R23.Efficiency

open Finset Filter
open scoped BigOperators Topology

namespace MathlibEnv.V6R23

open MathlibEnv.V6R22
open MathlibEnv.V6R21 (Machine)
open MathlibEnv.V6R21.Machine

namespace Capacity

open MathlibEnv.V6R21 (Machine)
open MathlibEnv.V6R21.Machine

/-! ## 一、`Λ(m)` 非负、单状态机与可和性 -/

/-- 每个滞后得分非负：`0 ≤ Λ(m)`（`π` 严格正）。 -/
theorem lamM_nonneg {r : ℕ} (M : Machine r) (π : Fin r → ℚ) (hpos : ∀ q, 0 < π q) (m : ℕ) :
    0 ≤ M.lamM π m := by
  rw [lamM_eq_iterVec]
  unfold wNormSq
  exact Finset.sum_nonneg (fun q _ => div_nonneg (sq_nonneg _) (le_of_lt (hpos q)))

/-- 实数版：`0 ≤ (Λ(m) : ℝ)`。 -/
theorem lamM_nonneg_real {r : ℕ} (M : Machine r) (π : Fin r → ℚ) (hpos : ∀ q, 0 < π q)
    (m : ℕ) : (0 : ℝ) ≤ (M.lamM π m : ℝ) := by
  exact_mod_cast lamM_nonneg M π hpos m

/-- 单状态机的 `uVec` 为零。 -/
theorem oneMachine_uVec_eq_zero :
    oneMachine.uVec (fun _ : Fin 1 => (1 : ℚ)) = 0 := by
  funext j
  fin_cases j
  simp [MathlibEnv.V6R21.Machine.uVec_unfold, MathlibEnv.V6R21.Machine.Dmat_unfold,
    MathlibEnv.V6R21.Machine.Tmat_unfold, oneMachine]

/-- 单状态机的迭代向量恒为零。 -/
theorem oneMachine_iterVec_eq_zero (n : ℕ) :
    iterVec oneMachine (fun _ : Fin 1 => (1 : ℚ)) n = 0 := by
  induction n with
  | zero => simpa using oneMachine_uVec_eq_zero
  | succ n ih =>
    rw [iterVec_succ, ih]
    funext j
    simp [advance_apply]

/-- 单状态机的每个滞后得分为零。 -/
theorem oneMachine_lamM_zero (m : ℕ) :
    oneMachine.lamM (fun _ : Fin 1 => (1 : ℚ)) m = 0 := by
  rw [lamM_eq_iterVec, oneMachine_iterVec_eq_zero]
  simp [wNormSq]

/-- 平稳分布 `∑ π = 1` 强制状态数非零。 -/
theorem one_le_of_stationary {r : ℕ} {π : Fin r → ℚ} (hsum : ∑ q, π q = 1) : 1 ≤ r := by
  by_contra h
  have h0 : r = 0 := by omega
  subst h0
  simp at hsum

/-- 非负级数的 `tsum` 等于部分和的上确界。 -/
theorem tsum_eq_sSup_range_of_nonneg {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hsum : Summable f) :
    ∑' n, f n = sSup { y : ℝ | ∃ N : ℕ, y = ∑ n ∈ Finset.range N, f n } := by
  set S : ℝ := ∑' n, f n with hSdef
  have hten : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, f n) atTop (𝓝 S) :=
    hsum.hasSum.tendsto_sum_nat
  have hbdd : BddAbove { y : ℝ | ∃ N : ℕ, y = ∑ n ∈ Finset.range N, f n } := by
    refine ⟨S, ?_⟩
    rintro y ⟨N, rfl⟩
    exact hsum.sum_le_tsum (Finset.range N) (fun n _ => hf n)
  have hne : ({ y : ℝ | ∃ N : ℕ, y = ∑ n ∈ Finset.range N, f n }).Nonempty :=
    ⟨0, 0, by simp⟩
  refine le_antisymm ?_ ?_
  · refine le_of_tendsto hten (Eventually.of_forall fun N => ?_)
    exact le_csSup hbdd ⟨N, rfl⟩
  · refine csSup_le hne ?_
    rintro y ⟨N, rfl⟩
    exact hsum.sum_le_tsum (Finset.range N) (fun n _ => hf n)

/-- 合法机器（强连通、平稳、严格正、`r' ≥ 1`）的 `Λ(m+1)` 级数可和：
非负性加有限窗口上界 `2 ln r'`。 -/
theorem summable_lamM {r' : ℕ} (M : Machine r') (π : Fin r' → ℚ)
    (hstat : M.IsStationary π) (hpos : ∀ q, 0 < π q) :
    Summable (fun m : ℕ => (M.lamM π (m + 1) : ℝ)) := by
  have hr'1 : 1 ≤ r' := one_le_of_stationary hstat.2.1
  refine summable_of_sum_range_le (c := 2 * Real.log (r' : ℝ))
    (fun m => lamM_nonneg_real M π hpos (m + 1)) ?_
  intro N
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have hlog : 0 ≤ Real.log (r' : ℝ) := Real.log_nonneg (by exact_mod_cast hr'1)
    simp only [Finset.range_zero, Finset.sum_empty]
    linarith
  · exact rate_window_sum_le hr'1 M π hstat hpos N hN

/-! ## 二、`rateC` 的无穷和刻画 -/

/-- `rateC` 的「无穷和」定义集。 -/
noncomputable def rateCTsumSet (r : ℕ) : Set ℝ :=
  { x : ℝ | ∃ (r' : ℕ) (M : Machine r') (π : Fin r' → ℚ),
      r' ≤ r ∧ M.StronglyConnected ∧ M.IsStationary π ∧ (∀ q, 0 < π q) ∧
        Summable (fun m : ℕ => (M.lamM π (m + 1) : ℝ)) ∧
          x = ∑' m : ℕ, (M.lamM π (m + 1) : ℝ) }

end Capacity

open Capacity

/-- **`rateC` 的无穷和刻画**（`r ≥ 1`）：有限窗口和的上确界等于所有合法机器无穷和的上确界。

证明分三层：
1. 每台合法机器 `∑_m Λ(m+1)` 可和（`summable_lamM`），且其部分和是 `rateCSet r` 的成员，
   故 `tsum ≤ rateC r`；
2. 每个有限窗口和不超过同一台机器的 `tsum`（非负尾项），故 `rateC r ≤ sSup` 无穷和集；
3. 单状态机给出非空性与零元，消除空集/`sSup ∅` 问题。 -/
theorem rateC_eq_sSup_tsum (r : ℕ) (hr : 1 ≤ r) :
    rateC r = sSup { x : ℝ | ∃ (r' : ℕ) (M : Machine r') (π : Fin r' → ℚ),
      r' ≤ r ∧ M.StronglyConnected ∧ M.IsStationary π ∧ (∀ q, 0 < π q) ∧
        Summable (fun m : ℕ => (M.lamM π (m + 1) : ℝ)) ∧
          x = ∑' m : ℕ, (M.lamM π (m + 1) : ℝ) } := by
  change rateC r = sSup (rateCTsumSet r)
  -- (1) 每个无穷和成员 `≤ rateC r`
  have htsum_le : ∀ x ∈ rateCTsumSet r, x ≤ rateC r := by
    rintro x ⟨r', M, π, hr', hsc, hstat, hpos, hsum, rfl⟩
    have hten : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, (M.lamM π (m + 1) : ℝ))
        atTop (𝓝 (∑' m : ℕ, (M.lamM π (m + 1) : ℝ))) := hsum.hasSum.tendsto_sum_nat
    refine le_of_tendsto hten (Eventually.of_forall fun N => ?_)
    exact RateC.rateC_member_le hr ⟨r', M, π, hr', hsc, hstat, hpos, N, rfl⟩
  -- 非空：单状态机，`tsum = 0`
  have hTne : (rateCTsumSet r).Nonempty := by
    have hzero : (fun m : ℕ => (oneMachine.lamM (fun _ : Fin 1 => (1 : ℚ)) (m + 1) : ℝ)) =
        fun _ => 0 := by
      funext m
      simp [oneMachine_lamM_zero]
    refine ⟨0, 1, oneMachine, fun _ : Fin 1 => (1 : ℚ), hr,
      oneMachine_stronglyConnected, oneMachine_isStationary, ?_, ?_, ?_⟩
    · intro q; norm_num
    · rw [hzero]; exact summable_zero
    · rw [hzero]; simp
  have hTle : sSup (rateCTsumSet r) ≤ rateC r := csSup_le hTne htsum_le
  have hbddT : BddAbove (rateCTsumSet r) := ⟨rateC r, htsum_le⟩
  -- (2) `rateC r ≤ sSup`：有限窗口和 ≤ 同机 `tsum`
  have hrate_le : rateC r ≤ sSup (rateCTsumSet r) := by
    rw [RateC.rateC_eq_sSup]
    refine csSup_le ?_ ?_
    · -- `rateCSet r` 非空：单状态机 + 空窗口
      refine ⟨0, 1, oneMachine, fun _ : Fin 1 => (1 : ℚ), hr,
        oneMachine_stronglyConnected, oneMachine_isStationary, ?_, 0, ?_⟩
      · intro q; norm_num
      · simp
    · rintro y ⟨r', M, π, hr', hsc, hstat, hpos, h, rfl⟩
      have hsumm : Summable (fun m : ℕ => (M.lamM π (m + 1) : ℝ)) :=
        summable_lamM M π hstat hpos
      have hmemT : (∑' m : ℕ, (M.lamM π (m + 1) : ℝ)) ∈ rateCTsumSet r :=
        ⟨r', M, π, hr', hsc, hstat, hpos, hsumm, rfl⟩
      have hle_tsum : (∑ m ∈ Finset.range h, (M.lamM π (m + 1) : ℝ)) ≤
          ∑' m : ℕ, (M.lamM π (m + 1) : ℝ) :=
        hsumm.sum_le_tsum (Finset.range h) (fun m _ => lamM_nonneg_real M π hpos (m + 1))
      exact le_trans hle_tsum (le_csSup hbddT hmemT)
  exact le_antisymm hrate_le hTle

/-! ## 三、由纯预算引理得到 `rateC` 的所有大预算下界 -/

namespace Capacity

/-- 任意 `c > 0`、`a ≥ 2`、`b ≥ 1`，若 `K c ≤ rateC (b a^K)` 对所有 `K` 成立，则
`rateC r / ln r` 的下极限至少为 `c / ln a`；下界对所有充分大的 `r` 成立。 -/
theorem rateC_eventually_lower {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) {c : ℝ} (hc : 0 < c)
    (hF : ∀ K : ℕ, (K : ℝ) * c ≤ rateC (b * a ^ K)) :
    ∀ η : ℝ, 0 < η → ∀ᶠ r : ℕ in atTop,
      c / Real.log (a : ℝ) - η ≤ rateC r / Real.log (r : ℝ) :=
  Budget.budget_eventually_lower (F := rateC) ha hb (fun _ _ h => RateC.rateC_mono h) hc hF

/-- `rateC` 的下极限形式：`c / ln a ≤ liminf (rateC r / ln r)`。
（上/下有界性由 `rateC_le_two_log`、`rateC_nonneg` 与 `r ≥ 2` 提供。） -/
theorem rateC_liminf_lower {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) {c : ℝ} (hc : 0 < c)
    (hF : ∀ K : ℕ, (K : ℝ) * c ≤ rateC (b * a ^ K)) :
    c / Real.log (a : ℝ) ≤
      Filter.liminf (fun r : ℕ => rateC r / Real.log (r : ℝ)) Filter.atTop := by
  refine Budget.budget_liminf_lower (F := rateC) ha hb
    (fun _ _ h => RateC.rateC_mono h) hc hF ?_ ?_
  · refine ⟨2, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 2] with r hr
    have hr1 : 1 ≤ r := by omega
    have hlog : 0 < Real.log (r : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < r by omega))
    rw [div_le_iff₀ hlog]
    have h := rateC_le_two_log hr1
    nlinarith [hlog]
  · filter_upwards [Filter.eventually_ge_atTop 2] with r hr
    have hlog : 0 < Real.log (r : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < r by omega))
    exact div_nonneg (RateC.rateC_nonneg r) hlog.le

/-- C2 码本的预算下界（`K ≥ 1`，`r = k^K (2^n − 1)`）。 -/
theorem rateC_ge_of_block_K_le {n k K : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (hK : 1 ≤ K)
    (f : (Fin n → Bool) → Fin k) (hf : Function.Surjective f) :
    (K : ℝ) * (blockW f : ℝ) ≤ rateC (k ^ K * (2 ^ n - 1)) :=
  RateC.rateC_ge_of_block_K_of_le hn hk hK f hf le_rfl

end Capacity

open Capacity

/-- **全预算极限**：`rateC r / ln r → 2`（`r → ∞`）。

上界由 `rateC_le_two_log`；下界：对任意 `b < 2`，取 `ε = (2−b)/2 > 0`，由 C2
`exists_efficient_block` 固定码本 `(n,k,f)` 使 `((2+b)/2) ln k < W`，则 `W > 0`、
`W / ln k > b`。对 `a = k`、`bb = 2^n − 1`、`c = W`，`hF` 对所有 `K` 成立
（`K = 0` 用 `rateC_nonneg`，`K ≥ 1` 用 `rateC_ge_of_block_K_of_le`）；
由 `rateC_eventually_lower`（η 取 `(W/ln k − b)/2`）得所有充分大 `r` 有
`b < rateC r / ln r`。最后与上界用 `tendsto_order` 夹逼。 -/
theorem rateC_div_log_tendsto :
    Filter.Tendsto (fun r : ℕ => rateC r / Real.log (r : ℝ))
      Filter.atTop (nhds (2 : ℝ)) := by
  -- 上界：最终 `≤ 2`
  have hupper : ∀ᶠ r : ℕ in atTop, rateC r / Real.log (r : ℝ) ≤ 2 := by
    filter_upwards [Filter.eventually_ge_atTop 2] with r hr
    have hr1 : 1 ≤ r := by omega
    have hlog : 0 < Real.log (r : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < r by omega))
    rw [div_le_iff₀ hlog]
    have h := rateC_le_two_log hr1
    nlinarith [hlog]
  -- 下界：对每个 `b < 2`，最终 `b < rateC r / ln r`
  have hlower : ∀ b : ℝ, b < 2 → ∀ᶠ r : ℕ in atTop, b < rateC r / Real.log (r : ℝ) := by
    intro b hb
    -- C2：取 `ε = min ((2−b)/2) 1`（保证 `0 < ε ≤ 1` 且 `b < 2 − ε`），得码本 `(n, k, f)`
    set ε : ℝ := min ((2 - b) / 2) 1 with hεdef
    have hεpos : 0 < ε := lt_min (by linarith) (by norm_num)
    have hεle1 : ε ≤ 1 := min_le_right _ _
    have hεle : ε ≤ (2 - b) / 2 := min_le_left _ _
    have hb_lt : b < 2 - ε := by
      have h3 : b < (2 + b) / 2 := by linarith
      linarith
    obtain ⟨n, k, f, hn, hk, hf, hW⟩ := exists_efficient_block ε hεpos
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlnk : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
    have hc : 0 < (blockW f : ℝ) := by
      have h2ε : (1 : ℝ) ≤ 2 - ε := by linarith
      have h1 : (1 : ℝ) * Real.log (k : ℝ) ≤ (2 - ε) * Real.log (k : ℝ) :=
        mul_le_mul_of_nonneg_right h2ε hlnk.le
      rw [one_mul] at h1
      linarith
    have hc_gt : b < (blockW f : ℝ) / Real.log (k : ℝ) := by
      rw [lt_div_iff₀ hlnk]
      have h1 : b * Real.log (k : ℝ) < (2 - ε) * Real.log (k : ℝ) :=
        mul_lt_mul_of_pos_right hb_lt hlnk
      linarith
    -- `1 ≤ 2^n − 1`
    have hb1 : 1 ≤ 2 ^ n - 1 := by
      have h2 : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      omega
    -- 所有档位的预算下界
    have hF : ∀ K : ℕ, (K : ℝ) * (blockW f : ℝ) ≤ rateC ((2 ^ n - 1) * k ^ K) := by
      intro K
      rcases Nat.eq_zero_or_pos K with hK0 | hKpos
      · subst hK0
        simp only [Nat.cast_zero, zero_mul]
        exact RateC.rateC_nonneg _
      · have h := rateC_ge_of_block_K_le hn hk hKpos f hf
        rwa [Nat.mul_comm (k ^ K) (2 ^ n - 1)] at h
    -- 纯预算引理，η 取 `(W / ln k − b)/2`
    have hη : 0 < ((blockW f : ℝ) / Real.log (k : ℝ) - b) / 2 := by linarith
    have hEv := Budget.budget_eventually_lower (F := rateC)
      (a := k) (b := 2 ^ n - 1) hk hb1 (fun _ _ h => RateC.rateC_mono h) hc hF
      (((blockW f : ℝ) / Real.log (k : ℝ) - b) / 2) hη
    filter_upwards [hEv] with r hr
    have heq : (blockW f : ℝ) / Real.log (k : ℝ) -
        ((blockW f : ℝ) / Real.log (k : ℝ) - b) / 2 =
        ((blockW f : ℝ) / Real.log (k : ℝ) + b) / 2 := by ring
    rw [heq] at hr
    linarith
  -- 夹逼
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    exact hlower b hb
  · intro b hb
    filter_upwards [hupper] with r hr
    linarith

/-! ## 四、子命名空间别名（兼容 `Capacity.*` 与根命名空间两套名字） -/

namespace Capacity

alias rateC_eq_sSup_tsum := MathlibEnv.V6R23.rateC_eq_sSup_tsum
alias rateC_div_log_tendsto := MathlibEnv.V6R23.rateC_div_log_tendsto

end Capacity

end MathlibEnv.V6R23
