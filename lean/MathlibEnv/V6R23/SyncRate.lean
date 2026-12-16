/-
# MathlibEnv.V6R23.SyncRate

V6R23 P1-E（`e-sync`）：**同步机类的码率极限**（消费 C2/C3 的预算引理；同步机下界为接口假设）。

* `IsSyncWord M w`：公共词 `w` 把 `M` 的任意状态送到同一终态；
* `syncRateC r`：在 `rateC r` 的定义集上**只多加同步条件**（同一 `Machine`/`IsStationary`/正权/窗口和），
  为其上确界；`syncRateC_le_rateC`：`syncRateC r ≤ rateC r`；
* `syncRateC_nonneg`/`syncRateC_mono`/`syncRateC_ge_window_sum`；
* `SyncBlockFamily n k f`：**接口谓词**——对每个 `K ≥ 1`，存在同步机 `M`（状态数 `≤ (2k)^K 2^{n+1}`）、
  严格正平稳 `π`、公共词 `w`，且同一台机 `∀ 1 ≤ m ≤ K(n+1), Λ(m) ≥ W(f)/(n+3/2)`。
  这正是 `SyncBlock.lean` 的同机逐滞后下界尚待闭合的唯一外部输入；
* `syncRateC_ge_of_family`：固定码本 `(n,k,f)` 下 `K (n+1) W(f)/(n+3/2) ≤ syncRateC ((2k)^K 2^{n+1})`；
* `syncRateC_eventually_lower_of_family`：固定码本下 `syncRateC r / ln r` 的所有大 `r` 下界
  `((n+1) W(f)/(n+3/2)) / ln(2k)`；
* `syncRateC_div_log_tendsto_of_good_blocks`：**条件版主定理**——若对任意 `δ>0` 存在满射码本
  `(n,k,f)` 满足 `SyncBlockFamily` 且 `(n+1)/(n+3/2) · W(f)/ln(2k) > 2−δ`，则
  `syncRateC r / ln r → 2`；上界 `syncRateC ≤ rateC ≤ 2 ln r` 为无条件机检。
  由 C2 `Efficiency.efficient_block_param_t` 可把 `∀ n k f, SyncBlockFamily` 化为此假设（纸面，见 `runs\R23\e\RESULT.md`）。

依赖：`MathlibEnv.V6R23.SyncBlock`（本组）、`MathlibEnv.V6R23.Budget`（C3 纯预算）、
`MathlibEnv.V6R22.Rate`/`RateC`（`rateC`/`rateC_le_two_log`/`rateCSet`）。
-/
import Mathlib
import MathlibEnv.V6R22.Rate
import MathlibEnv.V6R22.RateC
import MathlibEnv.V6R23.Budget
import MathlibEnv.V6R23.SyncBlock

open Finset Filter
open scoped BigOperators Topology

namespace MathlibEnv.V6R23

open MathlibEnv.V6R21 (Machine)
open MathlibEnv.V6R22

/-! ## 一、同步词与同步机类的码率 -/

/-- 按词喂入机器。 -/
def mfeed {r : ℕ} (M : Machine r) : Fin r → List Bool → Fin r
  | q, [] => q
  | q, b :: l => mfeed M (if b then M.step1 q else M.step0 q) l

/-- `w` 是机器 `M` 的公共同步词：存在终态 `q0`，所有状态喂 `w` 后都到 `q0`。 -/
def IsSyncWord {r : ℕ} (M : Machine r) (w : List Bool) : Prop :=
  ∃ q0 : Fin r, ∀ q : Fin r, mfeed M q w = q0

/-- `syncRateC` 的定义集：在 `rateCSet` 上只多加同步词条件。 -/
def syncRateCSet (r : ℕ) : Set ℝ :=
  { x : ℝ | ∃ (r' : ℕ) (M : Machine r') (π : Fin r' → ℚ),
      r' ≤ r ∧ M.StronglyConnected ∧ M.IsStationary π ∧ (∀ q, 0 < π q) ∧
        (∃ w : List Bool, IsSyncWord M w) ∧
        ∃ h : ℕ, x = ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ) }

/-- 同步机类的总记忆量（至多 `r` 态）。 -/
noncomputable def syncRateC (r : ℕ) : ℝ := sSup (syncRateCSet r)

theorem one_le_of_stationary' {r : ℕ} {π : Fin r → ℚ} (hsum : ∑ q, π q = 1) : 1 ≤ r := by
  by_contra h
  have h0 : r = 0 := by omega
  subst h0
  simp at hsum

/-- `syncRateC` 的定义集有上界 `2 ln r`（`r ≥ 1`）。 -/
theorem syncRateCSet_bddAbove {r : ℕ} (hr : 1 ≤ r) : BddAbove (syncRateCSet r) := by
  refine ⟨2 * Real.log r, ?_⟩
  rintro x ⟨r', M, π, hr', hsc, hstat, hpos, hsync, h, rfl⟩
  exact RateC.rateCSet_member_log_bound hr' M π hstat hpos h

/-- `syncRateC 0 = 0`：`Fin 0` 上不存在平稳概率分布。 -/
theorem syncRateC_zero : syncRateC 0 = 0 := by
  have hempty : syncRateCSet 0 = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro x ⟨r', M, π, hr', hsc, hstat, hpos, hsync, h, rfl⟩
    have h0 : r' = 0 := by omega
    subst h0
    have hsum := hstat.2.1
    simp at hsum
  unfold syncRateC
  rw [hempty, Real.sSup_empty]

/-- **同步机类是全部强连通机的子类**：`syncRateC r ≤ rateC r`。 -/
theorem syncRateC_le_rateC (r : ℕ) : syncRateC r ≤ rateC r := by
  by_cases hr : 1 ≤ r
  · have hne : (syncRateCSet r).Nonempty := by
      refine ⟨0, 1, oneMachine, fun _ => 1, hr, oneMachine_stronglyConnected,
        oneMachine_isStationary, ?_, ?_, 0, ?_⟩
      · intro q; norm_num
      · exact ⟨[], 0, fun q => Subsingleton.elim _ _⟩
      · simp
    refine csSup_le hne ?_
    rintro x ⟨r', M, π, hr', hsc, hstat, hpos, hsync, h, rfl⟩
    exact RateC.rateC_member_le hr ⟨r', M, π, hr', hsc, hstat, hpos, h, rfl⟩
  · have hr0 : r = 0 := by omega
    subst hr0
    rw [syncRateC_zero]
    exact RateC.rateC_nonneg 0

/-- `syncRateC` 非负。 -/
theorem syncRateC_nonneg (r : ℕ) : 0 ≤ syncRateC r := by
  by_cases hr : 1 ≤ r
  · have hmem : (0 : ℝ) ∈ syncRateCSet r := by
      refine ⟨1, oneMachine, fun _ => 1, hr, oneMachine_stronglyConnected,
        oneMachine_isStationary, ?_, ?_, 0, ?_⟩
      · intro q; norm_num
      · exact ⟨[], 0, fun q => Subsingleton.elim _ _⟩
      · simp
    exact le_csSup (syncRateCSet_bddAbove hr) hmem
  · have hr0 : r = 0 := by omega
    subst hr0
    rw [syncRateC_zero]

/-- `syncRateC` 单调。 -/
theorem syncRateC_mono {r1 r2 : ℕ} (h : r1 ≤ r2) : syncRateC r1 ≤ syncRateC r2 := by
  by_cases hr1 : 1 ≤ r1
  · have hr2 : 1 ≤ r2 := le_trans hr1 h
    refine csSup_le ?_ ?_
    · refine ⟨0, 1, oneMachine, fun _ => 1, hr1, oneMachine_stronglyConnected,
        oneMachine_isStationary, ?_, ?_, 0, ?_⟩
      · intro q; norm_num
      · exact ⟨[], 0, fun q => Subsingleton.elim _ _⟩
      · simp
    · rintro x ⟨r', M, π, hr', hsc, hstat, hpos, hsync, hh, rfl⟩
      exact le_csSup (syncRateCSet_bddAbove hr2)
        ⟨r', M, π, le_trans hr' h, hsc, hstat, hpos, hsync, hh, rfl⟩
  · have hr10 : r1 = 0 := by omega
    subst hr10
    rw [syncRateC_zero]
    exact syncRateC_nonneg r2

/-- 任一状态数 `R ≤ r` 的同步、强连通、平稳正权机器的任意窗口和 `≤ syncRateC r`。 -/
theorem syncRateC_ge_window_sum {r R : ℕ} (hr : 1 ≤ r) (M : Machine R) (π : Fin R → ℚ)
    (hR : R ≤ r) (hsc : M.StronglyConnected) (hstat : M.IsStationary π)
    (hpos : ∀ q, 0 < π q) (hsync : ∃ w : List Bool, IsSyncWord M w) {h : ℕ} :
    (∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ)) ≤ syncRateC r :=
  le_csSup (syncRateCSet_bddAbove hr) ⟨R, M, π, hR, hsc, hstat, hpos, hsync, h, rfl⟩

/-! ## 二、固定码本的同步预算下界 -/

/-- **同步块族接口**：对每个 `K ≥ 1`，存在状态数 `≤ (2k)^K 2^{n+1}` 的同步机，
同一台机逐滞后下界 `Λ(m) ≥ W(f)/(n+3/2)` 对 `1 ≤ m ≤ K(n+1)` 成立。 -/
def SyncBlockFamily (n k : ℕ) (f : (Fin n → Bool) → Fin k) : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ (R : ℕ) (M : Machine R) (π : Fin R → ℚ) (w : List Bool),
    R ≤ (2 * k) ^ K * 2 ^ (n + 1) ∧
    M.StronglyConnected ∧ M.IsStationary π ∧ (∀ q, 0 < π q) ∧
    IsSyncWord M w ∧
    ∀ m : ℕ, 1 ≤ m → m ≤ K * (n + 1) →
      (blockW f : ℝ) / ((n : ℝ) + 3 / 2) ≤ (M.lamM π m : ℝ)

/-- **固定码本的预算下界**：`K (n+1) W/(n+3/2) ≤ syncRateC ((2k)^K 2^{n+1})`。 -/
theorem syncRateC_ge_of_family {n k : ℕ} {f : (Fin n → Bool) → Fin k}
    (hn : 1 ≤ n) (hk : 2 ≤ k) (hfam : SyncBlockFamily n k f) {K : ℕ} (hK : 1 ≤ K) :
    (K : ℝ) * ((n : ℝ) + 1) * ((blockW f : ℝ) / ((n : ℝ) + 3 / 2)) ≤
      syncRateC ((2 * k) ^ K * 2 ^ (n + 1)) := by
  obtain ⟨R, M, π, w, hR, hsc, hstat, hpos, hsync, hlow⟩ := hfam K hK
  have hbudget : 1 ≤ (2 * k) ^ K * 2 ^ (n + 1) := by
    have h2k : 2 ≤ 2 * k := by omega
    have hpow : 2 ≤ (2 * k) ^ K := by
      calc 2 ≤ 2 * k := by omega
        _ = (2 * k) ^ 1 := (pow_one _).symm
        _ ≤ (2 * k) ^ K := Nat.pow_le_pow_right (by omega) hK
    calc 1 ≤ (2 * k) ^ K := by omega
      _ ≤ (2 * k) ^ K * 2 ^ (n + 1) := Nat.le_mul_of_pos_right _ (by positivity)
  have hsum := syncRateC_ge_window_sum (r := (2 * k) ^ K * 2 ^ (n + 1)) hbudget M π hR
    hsc hstat hpos ⟨w, hsync⟩ (h := K * (n + 1))
  have hterm : ∀ i ∈ Finset.range (K * (n + 1)),
      (blockW f : ℝ) / ((n : ℝ) + 3 / 2) ≤ (M.lamM π (i + 1) : ℝ) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact hlow (i + 1) (by omega) (by omega)
  have hconst : (∑ _i ∈ Finset.range (K * (n + 1)),
      (blockW f : ℝ) / ((n : ℝ) + 3 / 2)) =
      (K : ℝ) * ((n : ℝ) + 1) * ((blockW f : ℝ) / ((n : ℝ) + 3 / 2)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  calc (K : ℝ) * ((n : ℝ) + 1) * ((blockW f : ℝ) / ((n : ℝ) + 3 / 2))
      = (∑ _i ∈ Finset.range (K * (n + 1)), (blockW f : ℝ) / ((n : ℝ) + 3 / 2)) :=
        hconst.symm
    _ ≤ (∑ i ∈ Finset.range (K * (n + 1)), (M.lamM π (i + 1) : ℝ)) :=
        Finset.sum_le_sum hterm
    _ ≤ syncRateC ((2 * k) ^ K * 2 ^ (n + 1)) := hsum

/-- 固定码本下 `syncRateC r / ln r` 的所有大 `r` 下界。 -/
theorem syncRateC_eventually_lower_of_family {n k : ℕ} {f : (Fin n → Bool) → Fin k}
    (hn : 1 ≤ n) (hk : 2 ≤ k) (hfam : SyncBlockFamily n k f)
    (hW : 0 < (blockW f : ℝ)) :
    ∀ η : ℝ, 0 < η → ∀ᶠ r : ℕ in atTop,
      (((n : ℝ) + 1) * ((blockW f : ℝ) / ((n : ℝ) + 3 / 2))) /
          Real.log ((2 * k : ℕ) : ℝ) - η ≤ syncRateC r / Real.log (r : ℝ) := by
  intro η hη
  set c : ℝ := ((n : ℝ) + 1) * ((blockW f : ℝ) / ((n : ℝ) + 3 / 2)) with hcdef
  have hc : 0 < c := by
    rw [hcdef]
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hden : (0 : ℝ) < (n : ℝ) + 3 / 2 := by positivity
    exact mul_pos hn1 (div_pos hW hden)
  have ha : 2 ≤ 2 * k := by omega
  have hb : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
  have hF : ∀ K : ℕ, (K : ℝ) * c ≤ syncRateC (2 ^ (n + 1) * (2 * k) ^ K) := by
    intro K
    rcases Nat.eq_zero_or_pos K with hK0 | hKpos
    · subst hK0
      simp only [Nat.cast_zero, zero_mul]
      exact syncRateC_nonneg _
    · have h := syncRateC_ge_of_family hn hk hfam hKpos
      have hcomm : (2 * k) ^ K * 2 ^ (n + 1) = 2 ^ (n + 1) * (2 * k) ^ K :=
        mul_comm _ _
      rw [hcomm] at h
      simpa only [hcdef, mul_assoc] using h
  have hEv := Budget.budget_eventually_lower (F := syncRateC) ha hb
    (fun _ _ h => syncRateC_mono h) hc hF η hη
  exact hEv

/-! ## 三、条件版极限定理 -/

/-- **条件版主定理**：若对任意 `δ > 0` 存在满射码本 `(n,k,f)`，满足同步块族接口且
`(n+1)/(n+3/2) · W(f)/ln(2k) > 2 − δ`，则 `syncRateC r / ln r → 2`。

（`∀ n k f, SyncBlockFamily` + C2 `efficient_block_param_t` 可推出此假设；见 RESULT。） -/
theorem syncRateC_div_log_tendsto_of_good_blocks
    (hgood : ∀ δ : ℝ, 0 < δ → ∃ n k : ℕ, ∃ f : (Fin n → Bool) → Fin k,
      1 ≤ n ∧ 2 ≤ k ∧ Function.Surjective f ∧ SyncBlockFamily n k f ∧
      (2 - δ) < ((n : ℝ) + 1) / ((n : ℝ) + 3 / 2) *
        ((blockW f : ℝ) / Real.log ((2 : ℝ) * (k : ℝ)))) :
    Tendsto (fun r : ℕ => syncRateC r / Real.log (r : ℝ)) atTop (nhds (2 : ℝ)) := by
  -- 上界：syncRateC ≤ rateC ≤ 2 ln r
  have hupper : ∀ᶠ r : ℕ in atTop, syncRateC r / Real.log (r : ℝ) ≤ 2 := by
    filter_upwards [Filter.eventually_ge_atTop 2] with r hr
    have hr1 : 1 ≤ r := by omega
    have hlog : 0 < Real.log (r : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < r by omega))
    rw [div_le_iff₀ hlog]
    have h1 : syncRateC r ≤ rateC r := syncRateC_le_rateC r
    have h2 : rateC r ≤ 2 * Real.log r := rateC_le_two_log hr1
    nlinarith [hlog]
  -- 下界：对每个 b < 2，最终 b < syncRateC r / ln r
  have hlower : ∀ b : ℝ, b < 2 → ∀ᶠ r : ℕ in atTop,
      b < syncRateC r / Real.log (r : ℝ) := by
    intro b hb
    set bp : ℝ := max b 0 with hbp
    have hbp_lt : bp < 2 := max_lt hb (by norm_num)
    have hbp_nonneg : 0 ≤ bp := le_max_right _ _
    have hδ : 0 < (2 - bp) / 2 := by linarith
    obtain ⟨n, k, f, hn, hk, hf, hfam, hratio⟩ := hgood ((2 - bp) / 2) hδ
    set ratio : ℝ := ((n : ℝ) + 1) / ((n : ℝ) + 3 / 2) *
      ((blockW f : ℝ) / Real.log ((2 : ℝ) * (k : ℝ))) with hratioDef
    have h2 : 2 - (2 - bp) / 2 = (2 + bp) / 2 := by ring
    have hratio' : (2 + bp) / 2 < ratio := by rw [← h2]; exact hratio
    have hratio_gt : bp < ratio := lt_trans (by linarith) hratio'
    have hratio_pos : 0 < ratio := lt_trans (by linarith : (0 : ℝ) < (2 + bp) / 2) hratio'
    -- 从 ratio>0 得 W>0
    have hlogpos : 0 < Real.log ((2 : ℝ) * (k : ℝ)) := by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have : (1 : ℝ) < (2 : ℝ) * (k : ℝ) := by nlinarith
      exact Real.log_pos this
    have hfacpos : 0 < ((n : ℝ) + 1) / ((n : ℝ) + 3 / 2) := by positivity
    have hW : 0 < (blockW f : ℝ) := by
      have hr0 : 0 < ((blockW f : ℝ) / Real.log ((2 : ℝ) * (k : ℝ))) := by
        by_contra hle
        push_neg at hle
        have : ratio ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hfacpos.le hle
        linarith
      exact (div_pos_iff_of_pos_right hlogpos).mp hr0
    have hlog2k : Real.log ((2 * k : ℕ) : ℝ) = Real.log ((2 : ℝ) * (k : ℝ)) := by
      push_cast; ring_nf
    -- 预算下界
    have hEv := syncRateC_eventually_lower_of_family hn hk hfam hW
      ((ratio - bp) / 2) (by linarith)
    have hratio_eq : (((n : ℝ) + 1) * ((blockW f : ℝ) / ((n : ℝ) + 3 / 2))) /
        Real.log ((2 * k : ℕ) : ℝ) = ratio := by
      rw [hratioDef, hlog2k]
      field_simp
    filter_upwards [hEv] with r hr
    rw [hratio_eq] at hr
    have hstep : ratio - (ratio - bp) / 2 = (ratio + bp) / 2 := by ring
    rw [hstep] at hr
    have hb_le : b ≤ bp := le_max_left _ _
    linarith
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    exact hlower b hb
  · intro b hb
    filter_upwards [hupper] with r hr
    linarith

end MathlibEnv.V6R23
