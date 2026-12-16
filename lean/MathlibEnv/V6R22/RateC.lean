/-
# MathlibEnv.V6R22.RateC

R22 第三轮：从无条件分块下界 `rate_block_lower` 到 `C(r)` 的确定性下界。

* `rateCSet`/`rateC_eq_sSup`：把 `rateC` 的定义集显式化；
* `rateCSet_bddAbove`/`rateC_member_le`：成员上界（`2 ln r`）与 `sSup` 成员下界；
* `rateC_zero`/`rateC_nonneg`/`rateC_mono`：`rateC` 非负、单调；
* `rateC_ge_window_sum`：任一状态数 ≤r 的强连通平稳正机，其任意窗口和 ≤ `rateC r`；
* `rateC_ge_of_block`：**任意静态码本 `f` 的线性下界**：
  `(h:ℝ) * ((blockW f : ℚ)/n : ℝ) ≤ rateC (k^K * (2^n − 1))`；
* `rateC_ge_of_block_K`：取 `h = K*n` 的干净版 `(K:ℝ) * (blockW f : ℝ) ≤ rateC (k^K*(2^n−1))`；
* `rateC_ge_of_block_of_le`：任意 `r ≥ k^K*(2^n−1)` 的 `r` 形式；
* `rateC_ge_of_block_K_of_le`：同上取干净版；
* `rateC_div_block_lower_eventually`：沿 `K` 的极限骨架（`∀ᶠ K, blockW f ≤ rateC(...)/K`）；
* `tendsto_log_blockR_div`：`log(k^K*(2^n−1))/K → log k`；
* `rateC_div_block_eventually_squeeze`：沿 `K` 的夹逼骨架：
  `∀ᶠ K, blockW f ≤ rateC(...)/K ≤ 2 ln k + ε`（对任意 `ε>0`）。

随机码本存在性（把 `blockW f / n` 提到 `t² − o(1)`）仍是纸面 REPORT §3；本文件只给
「任意静态码本 `f` 的确定性线性下界」，不含任何概率/码本存在性假设。
-/
import MathlibEnv.V6R22.Rate

open Finset
open Filter
open scoped BigOperators Topology

namespace MathlibEnv.V6R22

namespace RateC

open MathlibEnv.V6R21 (Machine)
open MathlibEnv.V6R22

/-- `rateC` 的定义集（与 `Rate.lean` 中 `rateC` 的定义逐字一致）。 -/
noncomputable def rateCSet (r : ℕ) : Set ℝ :=
  { x : ℝ | ∃ (r' : ℕ) (M : Machine r') (π : Fin r' → ℚ),
      r' ≤ r ∧ M.StronglyConnected ∧ M.IsStationary π ∧ (∀ q, 0 < π q) ∧
        ∃ h : ℕ, x = ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ) }

theorem rateC_eq_sSup (r : ℕ) : rateC r = sSup (rateCSet r) := rfl

/-- 每个成员（状态数 `r' ≤ r` 的机器窗口和）都被 `2 ln r` 控制。 -/
theorem rateCSet_member_log_bound {r r' : ℕ} (hr' : r' ≤ r) (M : Machine r') (π : Fin r' → ℚ)
    (hstat : M.IsStationary π) (hpos : ∀ q, 0 < π q) (h : ℕ) :
    (∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ)) ≤ 2 * Real.log r := by
  have hr'1 : 1 ≤ r' := by
    by_contra hlt
    have h0 : r' = 0 := by omega
    subst h0
    have hsum := hstat.2.1
    simp at hsum
  rcases Nat.eq_zero_or_pos h with h0 | hp
  · subst h0
    have hlog : 0 ≤ Real.log r := by
      apply Real.log_nonneg
      exact_mod_cast (le_trans hr'1 hr')
    simp
    linarith
  · have h1 := rate_window_sum_le hr'1 M π hstat hpos h hp
    have hrr : Real.log (r' : ℝ) ≤ Real.log r := by
      apply Real.log_le_log
      · exact_mod_cast hr'1
      · exact_mod_cast hr'
    have h2 : 2 * Real.log (r' : ℝ) ≤ 2 * Real.log r := by linarith
    exact le_trans h1 h2

/-- `rateCSet r` 有上界 `2 ln r`（`r ≥ 1`）。 -/
theorem rateCSet_bddAbove {r : ℕ} (hr : 1 ≤ r) : BddAbove (rateCSet r) := by
  refine ⟨2 * Real.log r, ?_⟩
  rintro x ⟨r', M, π, hr', hsc, hstat, hpos, h, rfl⟩
  exact rateCSet_member_log_bound hr' M π hstat hpos h

/-- `rateC r` 是定义集的上确界，故每个成员 `≤ rateC r`。 -/
theorem rateC_member_le {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : x ∈ rateCSet r) :
    x ≤ rateC r := by
  rw [rateC_eq_sSup]
  exact le_csSup (rateCSet_bddAbove hr) hx

/-- `rateC 0 = 0`：`Fin 0` 上不存在平稳概率分布，定义集为空。 -/
theorem rateC_zero : rateC 0 = 0 := by
  rw [rateC_eq_sSup]
  have hempty : rateCSet 0 = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro x ⟨r', M, π, hr', hsc, hstat, hpos, h, rfl⟩
    have h0 : r' = 0 := by omega
    subst h0
    have hsum := hstat.2.1
    simp at hsum
  rw [hempty]
  simp

/-- `rateC r ≥ 0`（对所有 `r`）。 -/
theorem rateC_nonneg (r : ℕ) : 0 ≤ rateC r := by
  by_cases hr : 1 ≤ r
  · have hmem : (0 : ℝ) ∈ rateCSet r := by
      refine ⟨1, oneMachine, fun _ => 1, hr, oneMachine_stronglyConnected,
        oneMachine_isStationary, ?_, 0, ?_⟩
      · intro q
        norm_num
      · simp
    exact rateC_member_le hr hmem
  · have hr0 : r = 0 := by omega
    subst hr0
    rw [rateC_zero]

/-- `rateC` 单调（对 `r1 ≤ r2`，含 `r1 = 0`）。 -/
theorem rateC_mono {r1 r2 : ℕ} (h : r1 ≤ r2) : rateC r1 ≤ rateC r2 := by
  by_cases hr1 : 1 ≤ r1
  · have hr2 : 1 ≤ r2 := le_trans hr1 h
    refine csSup_le ?_ ?_
    · refine ⟨0, 1, oneMachine, fun _ => 1, hr1, oneMachine_stronglyConnected,
        oneMachine_isStationary, ?_, 0, ?_⟩
      · intro q
        norm_num
      · simp
    · rintro x ⟨r', M, π, hr', hsc, hstat, hpos, hh, rfl⟩
      exact rateC_member_le hr2 ⟨r', M, π, le_trans hr' h, hsc, hstat, hpos, hh, rfl⟩
  · have hr10 : r1 = 0 := by omega
    subst hr10
    rw [rateC_zero]
    exact rateC_nonneg r2

/-- 任一状态数 `R ≤ r` 的强连通、平稳、正权机器的**任意窗口和**都 ≤ `rateC r`。 -/
theorem rateC_ge_window_sum {r : ℕ} (hr : 1 ≤ r) {R : ℕ} (M : Machine R) (π : Fin R → ℚ)
    (hR : R ≤ r) (hsc : M.StronglyConnected) (hstat : M.IsStationary π) (hpos : ∀ q, 0 < π q)
    {h : ℕ} :
    (∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ)) ≤ rateC r := by
  refine rateC_member_le hr ?_
  exact ⟨R, M, π, hR, hsc, hstat, hpos, h, rfl⟩

/-- 分块机状态数 `R = k^K (2^n − 1)` 至少为 1（`n ≥ 1, k ≥ 2, K ≥ 1`）。 -/
theorem blockR_one_le {n k K : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (hK : 1 ≤ K) :
    1 ≤ k ^ K * (2 ^ n - 1) := by
  have h2n : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hkK : 2 ≤ k ^ K := by
    calc 2 ≤ k := hk
      _ = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ K := Nat.pow_le_pow_right (by omega) hK
  have h2n1 : 1 ≤ 2 ^ n - 1 := by omega
  have hmul : k ^ K * 1 ≤ k ^ K * (2 ^ n - 1) := Nat.mul_le_mul_left _ h2n1
  omega

/-- 有理数除法嵌入实数：`↑(blockW f / n) = ↑(blockW f) / ↑n`。 -/
theorem rat_div_cast (q : ℚ) (n : ℕ) :
    ((q : ℝ) / ((n : ℚ) : ℝ)) = (q : ℝ) / (n : ℝ) := by
  norm_num

/-- **确定性下界桥（主定理，`h` 形式）**：
对任意 `n k K h f`，`1 ≤ n → 2 ≤ k → 1 ≤ K → h ≤ K*n → Surjective f`，
`rateC (k^K * (2^n − 1)) ≥ (h:ℝ) * ((blockW f : ℚ) / n : ℝ)`。
（`rateC` 的参数正是 `rate_block_lower` 给出的状态数；任意静态码本 `f` 的线性下界。） -/
theorem rateC_ge_of_block {n k K h : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (hK : 1 ≤ K)
    (hh : h ≤ K * n) (f : (Fin n → Bool) → Fin k) (hf : Function.Surjective f) :
    (h : ℝ) * (((blockW f : ℚ) / (n : ℚ)) : ℝ) ≤ rateC (k ^ K * (2 ^ n - 1)) := by
  have hR1 : 1 ≤ k ^ K * (2 ^ n - 1) := blockR_one_le hn hk hK
  have hcastQ := rat_div_cast (blockW f) n
  rw [hcastQ]
  obtain ⟨R, M, π, hR, hsc, hstat, hpos, hlow⟩ := rate_block_lower hn hk hK hh f hf
  have hR1' : 1 ≤ R := by rw [hR]; exact hR1
  have hsum_le : (∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ)) ≤ rateC (k ^ K * (2 ^ n - 1)) := by
    rw [← hR]
    exact rateC_ge_window_sum hR1' M π le_rfl hsc hstat hpos
  have hterm : ∀ i ∈ Finset.range h, ((blockW f : ℝ) / (n : ℝ)) ≤ (M.lamM π (i + 1) : ℝ) := by
    intro i hi
    have hi1 : i + 1 ≤ h := by
      have := Finset.mem_range.mp hi
      omega
    have h1 : blockW f / (n : ℚ) ≤ M.lamM π (i + 1) := hlow (i + 1) (by omega) hi1
    have h2 : (((blockW f / (n : ℚ) : ℚ) : ℝ)) ≤ (M.lamM π (i + 1) : ℝ) := by
      exact_mod_cast h1
    rw [Rat.cast_div] at h2
    rwa [hcastQ] at h2
  have hconst : (∑ _i ∈ Finset.range h, ((blockW f : ℝ) / (n : ℝ))) =
      (h : ℝ) * ((blockW f : ℝ) / (n : ℝ)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc (h : ℝ) * ((blockW f : ℝ) / (n : ℝ))
      = (∑ _i ∈ Finset.range h, ((blockW f : ℝ) / (n : ℝ))) := hconst.symm
    _ ≤ (∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ)) := Finset.sum_le_sum hterm
    _ ≤ rateC (k ^ K * (2 ^ n - 1)) := hsum_le

/-- **干净版（`h = K*n`）**：`rateC (k^K*(2^n−1)) ≥ K * blockW f`。 -/
theorem rateC_ge_of_block_K {n k K : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (hK : 1 ≤ K)
    (f : (Fin n → Bool) → Fin k) (hf : Function.Surjective f) :
    (K : ℝ) * (blockW f : ℝ) ≤ rateC (k ^ K * (2 ^ n - 1)) := by
  have h := rateC_ge_of_block (h := K * n) hn hk hK le_rfl f hf
  have hcast1 : (((K * n : ℕ) : ℝ)) = (K : ℝ) * (n : ℝ) := by push_cast; ring
  have hcastQ := rat_div_cast (blockW f) n
  rw [hcast1, hcastQ] at h
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have heq : (K : ℝ) * (n : ℝ) * ((blockW f : ℝ) / (n : ℝ)) = (K : ℝ) * (blockW f : ℝ) := by
    field_simp
  rwa [heq] at h

/-- **`r` 形式（`h` 版）**：对任意 `r ≥ k^K*(2^n−1)`，同样的线性下界对 `rateC r` 成立。 -/
theorem rateC_ge_of_block_of_le {n k K h r : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (hK : 1 ≤ K)
    (hh : h ≤ K * n) (f : (Fin n → Bool) → Fin k) (hf : Function.Surjective f)
    (hr : k ^ K * (2 ^ n - 1) ≤ r) :
    (h : ℝ) * (((blockW f : ℚ) / (n : ℚ)) : ℝ) ≤ rateC r :=
  le_trans (rateC_ge_of_block hn hk hK hh f hf) (rateC_mono hr)

/-- **`r` 形式（干净版）**：对任意 `r ≥ k^K*(2^n−1)`，`rateC r ≥ K * blockW f`。 -/
theorem rateC_ge_of_block_K_of_le {n k K r : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (hK : 1 ≤ K)
    (f : (Fin n → Bool) → Fin k) (hf : Function.Surjective f)
    (hr : k ^ K * (2 ^ n - 1) ≤ r) :
    (K : ℝ) * (blockW f : ℝ) ≤ rateC r :=
  le_trans (rateC_ge_of_block_K hn hk hK f hf) (rateC_mono hr)

/-- **极限骨架（沿 `K`）**：固定 `n,k,f` 后，对所有充分大的 `K`（实际所有 `K ≥ 1`），
`rateC (k^K*(2^n−1)) / K ≥ blockW f`。 -/
theorem rateC_div_block_lower_eventually (n k : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k)
    (f : (Fin n → Bool) → Fin k) (hf : Function.Surjective f) :
    ∀ᶠ K : ℕ in Filter.atTop,
      (blockW f : ℝ) ≤ rateC (k ^ K * (2 ^ n - 1)) / (K : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop 1] with K hK
  have h := rateC_ge_of_block_K hn hk hK f hf
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  rw [le_div_iff₀ hKpos]
  calc (blockW f : ℝ) * (K : ℝ) = (K : ℝ) * (blockW f : ℝ) := mul_comm _ _
    _ ≤ rateC (k ^ K * (2 ^ n - 1)) := h

/-- `log(k^K*(2^n−1))/K → log k`（沿 `K → ∞`）。 -/
theorem tendsto_log_blockR_div (n k : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k) :
    Tendsto (fun K : ℕ => Real.log (((k ^ K * (2 ^ n - 1) : ℕ) : ℝ)) / (K : ℝ))
      atTop (𝓝 (Real.log k)) := by
  have hcpos : (0 : ℝ) < ((2 ^ n - 1 : ℕ) : ℝ) := by
    have h2n : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have h1 : 1 ≤ 2 ^ n - 1 := by omega
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one h1)
  have hconst : Tendsto (fun _ : ℕ => Real.log (((2 ^ n - 1 : ℕ) : ℝ))) atTop
      (𝓝 (Real.log (((2 ^ n - 1 : ℕ) : ℝ)))) := tendsto_const_nhds
  have hdiv : Tendsto (fun K : ℕ => Real.log (((2 ^ n - 1 : ℕ) : ℝ)) / (K : ℝ)) atTop (𝓝 0) :=
    Tendsto.div_atTop hconst tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun K : ℕ => Real.log k + Real.log (((2 ^ n - 1 : ℕ) : ℝ)) / (K : ℝ))
      atTop (𝓝 (Real.log k)) := by
    simpa using (tendsto_const_nhds (x := Real.log k)).add hdiv
  have hEq : (fun K : ℕ => Real.log k + Real.log (((2 ^ n - 1 : ℕ) : ℝ)) / (K : ℝ)) =ᶠ[atTop]
      (fun K : ℕ => Real.log (((k ^ K * (2 ^ n - 1) : ℕ) : ℝ)) / (K : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with K hK
    have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
    have hkK : (k : ℝ) ^ K ≠ 0 := by positivity
    have hcast : ((k ^ K * (2 ^ n - 1) : ℕ) : ℝ) =
        (k : ℝ) ^ K * (((2 ^ n - 1 : ℕ) : ℝ)) := by
      push_cast
      ring
    rw [hcast, Real.log_mul hkK hcpos.ne', Real.log_pow]
    field_simp
  exact Tendsto.congr' hEq hlim

/-- **沿 `K` 的极限夹逼骨架**：对任意 `ε > 0`，最终有
`blockW f ≤ rateC(k^K*(2^n−1))/K ≤ 2 ln k + ε`。
（下界来自 `rate_block_lower` + `rateC_ge_of_block_K`；上界来自 `rateC_le_two_log` 与
`log(k^K*(2^n−1))/K → log k`。） -/
theorem rateC_div_block_eventually_squeeze (n k : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k)
    (f : (Fin n → Bool) → Fin k) (hf : Function.Surjective f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in Filter.atTop,
      (blockW f : ℝ) ≤ rateC (k ^ K * (2 ^ n - 1)) / (K : ℝ) ∧
      rateC (k ^ K * (2 ^ n - 1)) / (K : ℝ) ≤ 2 * Real.log k + ε := by
  have hlow := rateC_div_block_lower_eventually n k hn hk f hf
  have hloglim := tendsto_log_blockR_div n k hn hk
  have h2lim : Tendsto (fun K : ℕ =>
      2 * (Real.log (((k ^ K * (2 ^ n - 1) : ℕ) : ℝ)) / (K : ℝ))) atTop (𝓝 (2 * Real.log k)) :=
    hloglim.const_mul 2
  have hup : ∀ᶠ K : ℕ in Filter.atTop,
      rateC (k ^ K * (2 ^ n - 1)) / (K : ℝ) ≤ 2 * Real.log k + ε := by
    have hmem : Set.Iio (2 * Real.log k + ε) ∈ 𝓝 (2 * Real.log k) :=
      Iio_mem_nhds (by linarith)
    filter_upwards [Filter.eventually_ge_atTop 1, h2lim.eventually hmem] with K hK hI
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hr1 : 1 ≤ k ^ K * (2 ^ n - 1) := blockR_one_le hn hk hK
    have h1 : rateC (k ^ K * (2 ^ n - 1)) ≤
        2 * Real.log (((k ^ K * (2 ^ n - 1) : ℕ) : ℝ)) := by
      simpa using rateC_le_two_log (r := k ^ K * (2 ^ n - 1)) hr1
    have h2 : rateC (k ^ K * (2 ^ n - 1)) / (K : ℝ) ≤
        2 * (Real.log (((k ^ K * (2 ^ n - 1) : ℕ) : ℝ)) / (K : ℝ)) := by
      rw [div_le_iff₀ hKpos]
      have hh : 2 * (Real.log (((k ^ K * (2 ^ n - 1) : ℕ) : ℝ)) / (K : ℝ)) * (K : ℝ) =
          2 * Real.log (((k ^ K * (2 ^ n - 1) : ℕ) : ℝ)) := by
        field_simp
      rw [hh]
      exact h1
    exact le_trans h2 (le_of_lt hI)
  filter_upwards [hlow, hup] with K h1 h2
  exact ⟨h1, h2⟩

end RateC

end MathlibEnv.V6R22
