/-
# MathlibEnv.V6R23.WindowRate

V6R23 P0-C3（`c-budget`）**可选**项 C.5：同一合格机器类上的最差滞后与平均滞后极限。

对预算函数 `r : ℕ → ℕ`（`r h ≥ 1`）与 `a ≥ 0`，若 `ln (r h) / h → a`，定义
* `avgLag (r h) h`：所有状态数 `≤ r h` 的强连通、严格正平稳机器上
  `(1/h) ∑_{m=1}^h Λ(m)` 的上确界；
* `worstLag (r h) h`：同一集合上 `min_{1≤m≤h} Λ(m)` 的上确界。

主结论（`WindowRate.worstLag_tendsto`、`WindowRate.avgLag_tendsto`）：
两者都趋于 `t_a²`，其中 `d(t_a) = min(a, ln 2)`、`t_a ∈ [0,1]`（`d` 为 R22 的
`d(t) = ((1+t)ln(1+t)+(1−t)ln(1−t))/2`）。

证明：
* 上侧：`avgLag` 用 `rate_window_upper`：`h g(avg) ≤ ln r`，`g(x)=d(√x)` 在 `[0,1]` 严格递增；
  `g(avg) ≤ ln r/h → a`；对 `a < ln 2` 取 `t' > t_a` 使 `t'² ≤ t_a² + ε`，最终 `avg ≤ t'²`；
  `a ≥ ln 2` 时 `avg ≤ 1 = t_a²`。`worstLag` 用 `min ≤ avg`。
* 下侧：固定 `t ∈ (0,1)` 有理且 `d(t) < a`、`t² > t_a² − ε`，由 C2 有限参数版
  `Efficiency.efficient_block_param`（n 沿分母倍数、`W ≥ n t²`、`ln k ≤ n d(t)+2ln(n+1)+ln2`）
  取大 `n` 使 `ln k/n < a`；对 `K = ⌈h/n⌉` 用 `rate_block_lower` 得同一机器全窗口
  `Λ(m) ≥ W/n ≥ t²`（`1 ≤ m ≤ h`）；状态数 `R = k^K(2^n−1)` 满足 `ln R/h → ln k/n < a`，
  故最终 `R ≤ r h`，机器可入集合；`t ↑ t_a` 得下界。`a = 0` 用非负性。

本文件中的 `*_of_param` 把 C2 有限参数版作为显式假设 `hparam`；文件末尾的
`worstLag_tendsto`/`avgLag_tendsto` 用 `MathlibEnv.V6R23.Efficiency.efficient_block_param` 实例化。
-/
import Mathlib
import MathlibEnv.V6R22.Rate
import MathlibEnv.V6R23.Efficiency

open Finset Filter
open scoped BigOperators Topology

namespace MathlibEnv.V6R23

open MathlibEnv.V6R22
open MathlibEnv.V6R21 (Machine)
open MathlibEnv.V6R21.Machine

namespace WindowRate

/-! ## 一、`d`、`g` 的严格单调性与阈值 `t_a` -/

/-- `d` 在 `(0,1)` 上导数严格正。 -/
theorem d_deriv_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < deriv d x := by
  rw [(hasDerivAt_d (by linarith) hx1).deriv]
  have h1 : Real.log (1 - x) < Real.log (1 + x) :=
    Real.log_lt_log (by linarith) (by linarith)
  linarith

/-- `d` 在 `[0,1]` 上严格递增。 -/
theorem d_strictMonoOn : StrictMonoOn d (Set.Icc (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) continuous_d.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  exact d_deriv_pos hx.1 hx.2

/-- `d` 在 `[0,1]` 上取遍 `[0, ln 2]`。 -/
theorem exists_d_eq {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ Real.log 2) :
    ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧ d t = a := by
  rcases eq_or_lt_of_le h0 with h0' | h0'
  · refine ⟨0, by constructor <;> norm_num, ?_⟩
    rw [← h0']; simp
  rcases eq_or_lt_of_le h1 with h1' | h1'
  · refine ⟨1, by constructor <;> norm_num, ?_⟩
    rw [h1']; simp
  have hmem : a ∈ Set.Icc (d 0) (d 1) := by
    rw [d_zero, d_one]
    exact ⟨h0'.le, h1'.le⟩
  obtain ⟨t, ht, hdt⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    (continuous_d.continuousOn) hmem
  exact ⟨t, ht, hdt⟩

/-- `t_a` 的存在唯一性：`d t = a` 在 `[0,1]` 中恰有一解。 -/
theorem existsUnique_d_eq {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ Real.log 2) :
    ∃! t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧ d t = a := by
  obtain ⟨t, ht, hdt⟩ := exists_d_eq h0 h1
  refine ⟨t, ⟨ht, hdt⟩, ?_⟩
  rintro s ⟨hs, hds⟩
  exact d_strictMonoOn.injOn hs ht (hds.trans hdt.symm)

/-- 阈值 `t_a ∈ [0,1]`：`a < ln 2` 时取 `d t = a` 的唯一解；否则取 `1`。 -/
noncomputable def tOf (a : ℝ) (ha : 0 ≤ a) : ℝ :=
  if h : a < Real.log 2 then (existsUnique_d_eq ha h.le).choose else 1

theorem tOf_mem_Icc {a : ℝ} (ha : 0 ≤ a) : tOf a ha ∈ Set.Icc (0 : ℝ) 1 := by
  unfold tOf
  split_ifs with h
  · exact ((existsUnique_d_eq ha h.le).choose_spec).1.1
  · constructor <;> norm_num

theorem d_tOf {a : ℝ} (ha : 0 ≤ a) : d (tOf a ha) = min a (Real.log 2) := by
  unfold tOf
  split_ifs with h
  · rw [((existsUnique_d_eq ha h.le).choose_spec).1.2, min_eq_left h.le]
  · rw [d_one, min_eq_right (le_of_not_gt h)]

theorem tOf_eq_one_of_not_lt {a : ℝ} (ha : 0 ≤ a) (h : ¬ a < Real.log 2) :
    tOf a ha = 1 := by
  simp [tOf, h]

/-- `a < ln 2` 时阈值严格小于 `1`。 -/
theorem tOf_lt_one {a : ℝ} (ha : 0 ≤ a) (h : a < Real.log 2) : tOf a ha < 1 := by
  have hmem := tOf_mem_Icc ha
  have hd := d_tOf ha
  rw [min_eq_left h.le] at hd
  refine lt_of_le_of_ne hmem.2 ?_
  intro heq
  rw [heq, d_one] at hd
  linarith

/-- `0 < a` 时阈值严格为正。 -/
theorem tOf_pos {a : ℝ} (ha : 0 ≤ a) (ha0 : 0 < a) : 0 < tOf a ha := by
  by_cases h : a < Real.log 2
  · have hmem := tOf_mem_Icc ha
    have hd := d_tOf ha
    rw [min_eq_left h.le] at hd
    refine lt_of_le_of_ne hmem.1 ?_
    intro h0
    rw [← h0, d_zero] at hd
    linarith
  · rw [tOf_eq_one_of_not_lt ha h]
    norm_num

/-- `g x = d (√x)` 在 `[0,1]` 上严格递增。 -/
theorem g_strictMonoOn : StrictMonoOn g (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hsx : Real.sqrt x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg x, Real.sqrt_le_one.mpr hx.2⟩
  have hsy : Real.sqrt y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg y, Real.sqrt_le_one.mpr hy.2⟩
  have hlt : Real.sqrt x < Real.sqrt y := Real.sqrt_lt_sqrt hx.1 hxy
  exact d_strictMonoOn hsx hsy hlt

/-- `t ≥ 0` 时 `g(t²) = d t`。 -/
theorem g_sq (t : ℝ) (ht : 0 ≤ t) : g (t ^ 2) = d t := by
  unfold g
  rw [Real.sqrt_sq ht]

/-! ## 二、`Λ` 的上下界、机器平均与 `avgLag`/`worstLag` 的定义 -/

theorem lamM_nonneg {r' : ℕ} (M : Machine r') (π : Fin r' → ℚ) (hpos : ∀ q, 0 < π q) (m : ℕ) :
    0 ≤ M.lamM π m := by
  rw [lamM_eq_iterVec]
  unfold wNormSq
  exact Finset.sum_nonneg (fun q _ => div_nonneg (sq_nonneg _) (le_of_lt (hpos q)))

theorem lamM_nonneg_real {r' : ℕ} (M : Machine r') (π : Fin r' → ℚ) (hpos : ∀ q, 0 < π q)
    (m : ℕ) : (0 : ℝ) ≤ (M.lamM π m : ℝ) := by
  exact_mod_cast lamM_nonneg M π hpos m

theorem lamM_le_one_real {r' : ℕ} (M : Machine r') (π : Fin r' → ℚ)
    (hstat : M.IsStationary π) (hpos : ∀ q, 0 < π q) (m : ℕ) :
    (M.lamM π m : ℝ) ≤ 1 := by
  exact_mod_cast lamM_le_one M hstat hpos m

theorem one_le_of_stationary {r' : ℕ} {π : Fin r' → ℚ} (hsum : ∑ q, π q = 1) : 1 ≤ r' := by
  by_contra h
  have h0 : r' = 0 := by omega
  subst h0
  simp at hsum

theorem oneMachine_lamM_zero (m : ℕ) :
    oneMachine.lamM (fun _ : Fin 1 => (1 : ℚ)) m = 0 := by
  rw [lamM_eq_iterVec]
  have hvec : ∀ n : ℕ, iterVec oneMachine (fun _ : Fin 1 => (1 : ℚ)) n = 0 := by
    intro n
    induction n with
    | zero =>
      funext j
      fin_cases j
      simp [MathlibEnv.V6R21.Machine.uVec_unfold, MathlibEnv.V6R21.Machine.Dmat_unfold,
        MathlibEnv.V6R21.Machine.Tmat_unfold, oneMachine]
    | succ n ih =>
      rw [iterVec_succ, ih]
      funext j
      simp [advance_apply]
  rw [hvec]
  simp [wNormSq]

/-- 平均滞后：同一合格机器类上 `(1/h) ∑_{m=1}^h Λ(m)` 的上确界。 -/
noncomputable def avgLag (r h : ℕ) : ℝ :=
  sSup { x : ℝ | ∃ (r' : ℕ) (M : Machine r') (π : Fin r' → ℚ),
      r' ≤ r ∧ M.StronglyConnected ∧ M.IsStationary π ∧ (∀ q, 0 < π q) ∧
        x = (1 / (h : ℝ)) * ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ) }

/-- 最差滞后：同一合格机器类上 `min_{1≤m≤h} Λ(m)` 的上确界；
`min` 写作 `sInf (Set.range (fun m : Fin h => Λ(m+1)))`（`h ≥ 1` 时即窗口最小值）。 -/
noncomputable def worstLag (r h : ℕ) : ℝ :=
  sSup { x : ℝ | ∃ (r' : ℕ) (M : Machine r') (π : Fin r' → ℚ),
      r' ≤ r ∧ M.StronglyConnected ∧ M.IsStationary π ∧ (∀ q, 0 < π q) ∧
        x = sInf (Set.range (fun m : Fin h => (M.lamM π (m.val + 1) : ℝ))) }

/-- 合法机器（`r' ≤ r`）的窗口平均属于 `[0,1]`。 -/
theorem avg_mem_Icc {r' : ℕ} (M : Machine r') (π : Fin r' → ℚ)
    (hstat : M.IsStationary π) (hpos : ∀ q, 0 < π q) {h : ℕ} (hh : 1 ≤ h) :
    (1 / (h : ℝ)) * ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  constructor
  · exact mul_nonneg (by positivity)
      (Finset.sum_nonneg (fun i _ => lamM_nonneg_real M π hpos (i + 1)))
  · rw [div_mul_eq_mul_div, one_mul, div_le_one hhpos]
    calc ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ)
        ≤ ∑ _i ∈ Finset.range h, (1 : ℝ) :=
          Finset.sum_le_sum (fun i _ => lamM_le_one_real M π hstat hpos (i + 1))
      _ = (h : ℝ) := by simp

/-- 窗口上界（机器版）：`h g(avg) ≤ ln r`（对 `r' ≤ r`）。 -/
theorem window_upper_le {r r' : ℕ} (hr' : r' ≤ r) (M : Machine r') (π : Fin r' → ℚ)
    (hstat : M.IsStationary π) (hpos : ∀ q, 0 < π q) {h : ℕ} (hh : 1 ≤ h) :
    (h : ℝ) * g ((1 / (h : ℝ)) * ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ)) ≤
      Real.log (r : ℝ) := by
  have hr'1 : 1 ≤ r' := one_le_of_stationary hstat.2.1
  have hup := rate_window_upper hr'1 M π hstat hpos h hh
  have hlog : Real.log (r' : ℝ) ≤ Real.log (r : ℝ) :=
    Real.log_le_log (by exact_mod_cast hr'1) (by exact_mod_cast hr')
  linarith

/-- 由 `g(avg) ≤ g(t'²)` 与 `avg, t'² ∈ [0,1]` 得 `avg ≤ t'²`（`g` 在 `[0,1]` 严格递增）。 -/
theorem avg_le_of_g_le {avg t' : ℝ} (havg0 : 0 ≤ avg) (havg1 : avg ≤ 1)
    (ht'0 : 0 ≤ t') (ht'1 : t' ≤ 1) (h : g avg ≤ g (t' ^ 2)) : avg ≤ t' ^ 2 := by
  by_contra hlt
  push Not at hlt
  have ht'2_0 : 0 ≤ t' ^ 2 := sq_nonneg t'
  have ht'2_1 : t' ^ 2 ≤ 1 := by
    have h1 : t' * t' ≤ 1 * 1 := mul_le_mul ht'1 ht'1 ht'0 zero_le_one
    nlinarith [h1]
  have h2 : g (t' ^ 2) < g avg :=
    g_strictMonoOn ⟨ht'2_0, ht'2_1⟩ ⟨havg0, havg1⟩ hlt
  linarith

/-- `min_{1≤m≤h} Λ(m) ≤ (1/h)∑_{m=1}^h Λ(m)`（`h ≥ 1`）。 -/
theorem inf_le_avg {r' : ℕ} (M : Machine r') (π : Fin r' → ℚ) (hpos : ∀ q, 0 < π q)
    {h : ℕ} (hh : 1 ≤ h) :
    sInf (Set.range (fun m : Fin h => (M.lamM π (m.val + 1) : ℝ))) ≤
      (1 / (h : ℝ)) * ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ) := by
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  set f : Fin h → ℝ := fun m => (M.lamM π (m.val + 1) : ℝ) with hf
  set y : ℝ := sInf (Set.range f) with hy
  have hbdd : BddBelow (Set.range f) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; exact lamM_nonneg_real M π hpos (m.val + 1)⟩
  -- 每个 `Λ(m+1) ≥ y`
  have hterm : ∀ m : Fin h, y ≤ f m := fun m => csInf_le hbdd ⟨m, rfl⟩
  have hsum : (h : ℝ) * y ≤ ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ) := by
    calc (h : ℝ) * y = ∑ _m : Fin h, y := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ m : Fin h, f m := Finset.sum_le_sum (fun m _ => hterm m)
      _ = ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ) :=
          Fin.sum_univ_eq_sum_range (fun i => (M.lamM π (i + 1) : ℝ)) h
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hhpos]
  calc y * (h : ℝ) = (h : ℝ) * y := mul_comm _ _
    _ ≤ ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ) := hsum

/-- 单状态机给出 `avgLag` 定义集中的零元（非空性）。 -/
theorem zero_mem_avgLag {r h : ℕ} (hr : 1 ≤ r) :
    (0 : ℝ) ∈ { x : ℝ | ∃ (r' : ℕ) (M : Machine r') (π : Fin r' → ℚ),
      r' ≤ r ∧ M.StronglyConnected ∧ M.IsStationary π ∧ (∀ q, 0 < π q) ∧
        x = (1 / (h : ℝ)) * ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ) } := by
  refine ⟨1, oneMachine, fun _ : Fin 1 => (1 : ℚ), hr, oneMachine_stronglyConnected,
    oneMachine_isStationary, ?_, ?_⟩
  · intro q; norm_num
  · have hzero : ∑ i ∈ Finset.range h,
        (oneMachine.lamM (fun _ : Fin 1 => (1 : ℚ)) (i + 1) : ℝ) = 0 :=
      Finset.sum_eq_zero (fun i _ => by simp [oneMachine_lamM_zero])
    rw [hzero, mul_zero]

theorem zero_mem_worstLag {r h : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h) :
    (0 : ℝ) ∈ { x : ℝ | ∃ (r' : ℕ) (M : Machine r') (π : Fin r' → ℚ),
      r' ≤ r ∧ M.StronglyConnected ∧ M.IsStationary π ∧ (∀ q, 0 < π q) ∧
        x = sInf (Set.range (fun m : Fin h => (M.lamM π (m.val + 1) : ℝ))) } := by
  refine ⟨1, oneMachine, fun _ : Fin 1 => (1 : ℚ), hr, oneMachine_stronglyConnected,
    oneMachine_isStationary, ?_, ?_⟩
  · intro q; norm_num
  · have h0 : ∀ m : Fin h, (oneMachine.lamM (fun _ : Fin 1 => (1 : ℚ)) (m.val + 1) : ℝ) = 0 :=
      fun m => by simp [oneMachine_lamM_zero]
    have hrange : Set.range (fun m : Fin h => (oneMachine.lamM (fun _ : Fin 1 => (1 : ℚ)) (m.val + 1) : ℝ)) = {0} := by
      ext y
      constructor
      · rintro ⟨m, rfl⟩
        simp [h0 m]
      · rintro rfl
        exact ⟨⟨0, by omega⟩, h0 ⟨0, by omega⟩⟩
    rw [hrange]
    simp

/-! ## 三、上界：`avgLag`、`worstLag` 最终 `≤ t_a² + ε` -/

/-- 上界（平均滞后）：`ln (r h)/h → a` ⇒ 最终 `avgLag (r h) h ≤ t_a² + ε`。 -/
theorem avgLag_le_eventually {r : ℕ → ℕ} {a : ℝ} (ha0 : 0 ≤ a)
    (hr : ∀ h, 1 ≤ r h) (htend : Tendsto (fun h : ℕ => Real.log (r h) / (h : ℝ)) atTop (𝓝 a))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, avgLag (r h) h ≤ tOf a ha0 ^ 2 + ε := by
  by_cases hlt : a < Real.log 2
  · -- `t := t_a < 1`；取 `t' = t + δ` 使 `t'² ≤ t² + ε` 且 `d t' > a`
    set t : ℝ := tOf a ha0 with htdef
    have htmem : t ∈ Set.Icc (0 : ℝ) 1 := tOf_mem_Icc ha0
    have ht1 : t < 1 := tOf_lt_one ha0 hlt
    have hdt : d t = a := by
      have h := d_tOf ha0
      rw [min_eq_left hlt.le] at h
      exact h
    set δ : ℝ := min ((1 - t) / 2) (ε / (2 * (t + 1))) with hδdef
    have hδpos : 0 < δ := by
      refine lt_min ?_ ?_
      · linarith [htmem.2]
      · exact div_pos hε (by linarith [htmem.1])
    have hδle1 : δ ≤ (1 - t) / 2 := min_le_left _ _
    have hδle2 : δ ≤ ε / (2 * (t + 1)) := min_le_right _ _
    have htpos1 : 0 < t + 1 := by linarith [htmem.1]
    set t' : ℝ := t + δ with ht'def
    have ht'mem : t' ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · linarith [htmem.1, hδpos]
      · linarith [hδle1, htmem.2]
    have hδle_one : δ ≤ 1 := by linarith [hδle1, htmem.1]
    have ht'sq_le : t' ^ 2 ≤ t ^ 2 + ε := by
      have h2tδ : 2 * t + δ ≤ 2 * (t + 1) := by linarith [hδle_one]
      have hprod : δ * (2 * t + δ) ≤ δ * (2 * (t + 1)) :=
        mul_le_mul_of_nonneg_left h2tδ hδpos.le
      have hprod2 : δ * (2 * (t + 1)) ≤ ε := by
        have h := mul_le_mul_of_nonneg_left hδle2 (by positivity : (0 : ℝ) ≤ 2 * (t + 1))
        have h3 : 2 * (t + 1) * (ε / (2 * (t + 1))) = ε := by
          have hne : (2 * (t + 1)) ≠ 0 := by positivity
          field_simp
        have h2 : δ * (2 * (t + 1)) = 2 * (t + 1) * δ := by ring
        rw [h2]
        rwa [h3] at h
      have hexp : t' ^ 2 = t ^ 2 + δ * (2 * t + δ) := by
        rw [ht'def]; ring
      linarith
    have hdt_gt : a < d t' := by
      have h1 : d t < d t' := d_strictMonoOn htmem ht'mem (by linarith [hδpos])
      linarith
    have hgt : ∀ᶠ h : ℕ in atTop, Real.log (r h) / (h : ℝ) < d t' :=
      htend.eventually (Iio_mem_nhds hdt_gt)
    filter_upwards [hgt, Filter.eventually_ge_atTop 1] with h hh hg1
    have hSle : avgLag (r h) h ≤ t' ^ 2 := by
      refine csSup_le ?_ ?_
      · exact ⟨0, zero_mem_avgLag (hr h)⟩
      · rintro x ⟨r', M, π, hr', hsc, hstat, hpos, rfl⟩
        have havg := avg_mem_Icc M π hstat hpos hg1
        have hup := window_upper_le hr' M π hstat hpos (r := r h) hg1
        have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
        have hgle : g ((1 / (h : ℝ)) * ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ)) ≤
            Real.log (r h) / (h : ℝ) := by
          rw [le_div_iff₀ hhpos]
          nlinarith [hup]
        have hltg : g ((1 / (h : ℝ)) * ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ)) <
            g (t' ^ 2) := by
          calc g ((1 / (h : ℝ)) * ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ))
              ≤ Real.log (r h) / (h : ℝ) := hgle
            _ < d t' := hh
            _ = g (t' ^ 2) := by rw [g_sq t' ht'mem.1]
        exact avg_le_of_g_le havg.1 havg.2 ht'mem.1 ht'mem.2 hltg.le
    linarith
  · -- `a ≥ ln 2`：`t_a = 1`，`avgLag ≤ 1`
    have ht1 : tOf a ha0 = 1 := tOf_eq_one_of_not_lt ha0 hlt
    filter_upwards [Filter.eventually_ge_atTop 1] with h hg1
    rw [ht1]
    have hSle : avgLag (r h) h ≤ 1 := by
      refine csSup_le ?_ ?_
      · exact ⟨0, zero_mem_avgLag (hr h)⟩
      · rintro x ⟨r', M, π, hr', hsc, hstat, hpos, rfl⟩
        exact (avg_mem_Icc M π hstat hpos hg1).2
    nlinarith [hSle, hε]

/-- `min_{1≤m≤h} Λ(m)` 的上确界不超过平均滞后的上确界（`h ≥ 1`）。 -/
theorem worstLag_le_avgLag {r h : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h) :
    worstLag r h ≤ avgLag r h := by
  refine csSup_le ⟨0, zero_mem_worstLag hr hh⟩ ?_
  rintro x ⟨r', M, π, hr', hsc, hstat, hpos, rfl⟩
  have h1 : sInf (Set.range (fun m : Fin h => (M.lamM π (m.val + 1) : ℝ))) ≤
      (1 / (h : ℝ)) * ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ) :=
    inf_le_avg M π hpos hh
  have hmem : (1 / (h : ℝ)) * ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ) ∈
      { x : ℝ | ∃ (r' : ℕ) (M : Machine r') (π : Fin r' → ℚ), r' ≤ r ∧
        M.StronglyConnected ∧ M.IsStationary π ∧ (∀ q, 0 < π q) ∧
          x = (1 / (h : ℝ)) * ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ) } :=
    ⟨r', M, π, hr', hsc, hstat, hpos, rfl⟩
  have hbdd : BddAbove { x : ℝ | ∃ (r' : ℕ) (M : Machine r') (π : Fin r' → ℚ), r' ≤ r ∧
      M.StronglyConnected ∧ M.IsStationary π ∧ (∀ q, 0 < π q) ∧
        x = (1 / (h : ℝ)) * ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ) } := by
    refine ⟨1, ?_⟩
    rintro y ⟨r'', M', π', hr'', hsc', hstat', hpos', rfl⟩
    exact (avg_mem_Icc M' π' hstat' hpos' hh).2
  exact le_trans h1 (le_csSup hbdd hmem)

/-- 上界（最差滞后）：由 `min ≤ avg` 与 `avgLag` 上界。 -/
theorem worstLag_le_eventually {r : ℕ → ℕ} {a : ℝ} (ha0 : 0 ≤ a)
    (hr : ∀ h, 1 ≤ r h) (htend : Tendsto (fun h : ℕ => Real.log (r h) / (h : ℝ)) atTop (𝓝 a))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, worstLag (r h) h ≤ tOf a ha0 ^ 2 + ε := by
  filter_upwards [avgLag_le_eventually ha0 hr htend hε, Filter.eventually_ge_atTop 1]
    with h hle hg1
  exact le_trans (worstLag_le_avgLag (hr h) hg1) hle

/-! ## 四、下界所需的实分析与有理参数工具 -/

/-- 若 `δ ≤ ε / (2(t+1))`、`t ≥ 0`，则 `δ (2(t+1)) ≤ ε`。 -/
theorem delta_mul_le {t δ ε : ℝ} (ht : 0 ≤ t)
    (hδ1 : δ ≤ ε / (2 * (t + 1))) : δ * (2 * (t + 1)) ≤ ε := by
  have hpos : 0 < 2 * (t + 1) := by linarith
  have h := mul_le_mul_of_nonneg_left hδ1 hpos.le
  have h3 : 2 * (t + 1) * (ε / (2 * (t + 1))) = ε := by
    have hne : (2 * (t + 1)) ≠ 0 := hpos.ne'
    field_simp
  have h2 : δ * (2 * (t + 1)) = 2 * (t + 1) * δ := by ring
  rw [h2]
  rwa [h3] at h

/-- 有理数 `q ∈ (0,1)` 写成 `1 − 2 a / b`（`a,b : ℕ`, `0<a`, `0<b`, `2a<b`）。 -/
theorem rat_eq_one_sub {q : ℚ} (h0 : 0 < q) (h1 : q < 1) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ 2 * a < b ∧ (1 - 2 * (a : ℝ) / (b : ℝ)) = (q : ℝ) := by
  set m := q.num.toNat with hmdef
  set n := q.den with hndef
  have hqpos : 0 < q.num := Rat.num_pos.mpr h0
  have hm_int : (m : ℤ) = q.num := Int.toNat_of_nonneg hqpos.le
  have hnpos : 0 < n := q.pos
  have hmlt : m < n := by
    have h := Rat.num_div_den q
    have hq' : (q.num : ℚ) / (q.den : ℚ) < 1 := by rw [h]; exact h1
    rw [div_lt_one (by exact_mod_cast hnpos)] at hq'
    have hq'' : q.num < (q.den : ℤ) := by exact_mod_cast hq'
    omega
  refine ⟨n - m, 2 * n, by omega, by omega, by omega, ?_⟩
  have hmR : (m : ℝ) = (q.num : ℝ) := by
    have h : (m : ℤ) = q.num := hm_int
    exact_mod_cast h
  have hnR : (n : ℝ) = (q.den : ℝ) := by rw [hndef]
  have hqR : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  rw [hqR]
  have hsub : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := by
    rw [Nat.cast_sub (le_of_lt hmlt)]
  have h2n : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
  rw [hsub, h2n, hmR, hnR]
  field_simp
  ring

/-- 给定 `0 < a`、`ε > 0`，存在有理 `q ∈ (0,1)` 使 `d q < a` 且 `q² > t_a² − ε`。 -/
theorem exists_rat_between_of_tOf {a : ℝ} (ha0 : 0 ≤ a) (hapos : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) < 1 ∧ d (q : ℝ) < a ∧ tOf a ha0 ^ 2 - ε < (q : ℝ) ^ 2 := by
  by_cases hlt : a < Real.log 2
  · -- `t_a ∈ (0,1)`；在 `(t_a − δ, t_a)` 中取有理数
    set t0 : ℝ := tOf a ha0 with ht0def
    have ht0mem : t0 ∈ Set.Icc (0 : ℝ) 1 := tOf_mem_Icc ha0
    have ht0pos : 0 < t0 := tOf_pos ha0 hapos
    have ht0lt1 : t0 < 1 := tOf_lt_one ha0 hlt
    have ht0d : d t0 = a := by
      have h := d_tOf ha0
      rw [min_eq_left hlt.le] at h
      exact h
    set δ : ℝ := min (t0 / 2) (ε / (2 * (t0 + 1))) with hδdef
    have hδpos : 0 < δ := by
      refine lt_min ?_ ?_
      · linarith
      · exact div_pos hε (by linarith [ht0mem.1])
    have hδle1 : δ ≤ t0 / 2 := min_le_left _ _
    have hδle2 : δ ≤ ε / (2 * (t0 + 1)) := min_le_right _ _
    obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn (show t0 - δ < t0 by linarith)
    have hq0R : (0 : ℝ) < (q : ℝ) := by linarith [hqlo, hδle1, ht0pos]
    have hq1R : (q : ℝ) < 1 := by linarith [hqhi, ht0lt1]
    refine ⟨q, hq0R, hq1R, ?_, ?_⟩
    · have hqmem : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hq0R, le_of_lt hq1R⟩
      have h1 : d (q : ℝ) < d t0 := d_strictMonoOn hqmem ht0mem (by exact_mod_cast hqhi)
      rwa [ht0d] at h1
    · have h1 : t0 - (q : ℝ) < δ := by linarith [hqlo]
      have h2 : t0 + (q : ℝ) ≤ 2 * (t0 + 1) := by linarith [ht0mem.1, hqhi]
      have h3 : t0 ^ 2 - (q : ℝ) ^ 2 = (t0 - (q : ℝ)) * (t0 + (q : ℝ)) := by ring
      have h4 : (t0 - (q : ℝ)) * (t0 + (q : ℝ)) < δ * (2 * (t0 + 1)) :=
        mul_lt_mul h1 h2 (by linarith [hqlo, hδle1, ht0pos]) hδpos.le
      have h5 : δ * (2 * (t0 + 1)) ≤ ε := delta_mul_le ht0mem.1 hδle2
      linarith
  · -- `a ≥ ln 2`：`t_a = 1`；在 `(1 − δ, 1)` 中取有理数
    have ht0eq : tOf a ha0 = 1 := tOf_eq_one_of_not_lt ha0 hlt
    set δ : ℝ := min (1 / 2 : ℝ) (ε / 2) with hδdef
    have hδpos : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδle1 : δ ≤ (1 / 2 : ℝ) := min_le_left _ _
    have hδle2 : δ ≤ ε / 2 := min_le_right _ _
    obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn (show (1 : ℝ) - δ < 1 by linarith)
    have hq0R : (0 : ℝ) < (q : ℝ) := by linarith [hqlo, hδle1]
    have hq1R : (q : ℝ) < 1 := hqhi
    refine ⟨q, hq0R, hq1R, ?_, ?_⟩
    · have hqmem : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hq0R, le_of_lt hq1R⟩
      have h1 : d (q : ℝ) < d 1 := d_strictMonoOn hqmem ⟨by norm_num, by norm_num⟩ hq1R
      rw [d_one] at h1
      exact lt_of_lt_of_le h1 (le_of_not_gt hlt)
    · rw [ht0eq]
      norm_num
      rcases le_total ε 2 with hε2 | hε2
      · have hqgt : 1 - ε / 2 ≤ (q : ℝ) := by linarith [hqlo, hδle2]
        have hq0 : 0 ≤ (q : ℝ) := le_of_lt hq0R
        nlinarith [hqgt, hq0, hε]
      · have hqhalf : (1 / 2 : ℝ) ≤ (q : ℝ) := by linarith [hqlo, hδle1]
        nlinarith [hqhalf, hε2]

/-! ## 五、分块机状态数 `R = k^K (2^n − 1)`（`K = ⌈h/n⌉`）的对数极限 -/

theorem le_mul_ceilDiv {h n : ℕ} (hh : 1 ≤ h) (hn : 1 ≤ n) :
    h ≤ ((h + n - 1) / n) * n := by
  have hdm := Nat.div_add_mod (h + n - 1) n
  have hmod := Nat.mod_lt (h + n - 1) (show 0 < n by omega)
  rw [Nat.mul_comm ((h + n - 1) / n) n]
  omega

theorem ceilDiv_mul_lt {h n : ℕ} (hn : 1 ≤ n) :
    ((h + n - 1) / n) * n < h + n := by
  have hdm := Nat.div_add_mod (h + n - 1) n
  have : n * ((h + n - 1) / n) ≤ h + n - 1 := by omega
  rw [Nat.mul_comm ((h + n - 1) / n) n]
  omega

theorem ceilDiv_pos {h n : ℕ} (hh : 1 ≤ h) (hn : 1 ≤ n) : 1 ≤ (h + n - 1) / n := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  omega

/-- `ln(2^n − 1) ≤ n ln 2`。 -/
theorem log_two_pow_sub_one_le (n : ℕ) : Real.log (((2 ^ n - 1 : ℕ)) : ℝ) ≤ (n : ℝ) * Real.log 2 := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    simp
  · have h2n : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have h1 : (1 : ℝ) ≤ ((2 ^ n - 1 : ℕ) : ℝ) := by
      have : 1 ≤ 2 ^ n - 1 := by omega
      exact_mod_cast this
    have hle : ((2 ^ n - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
      have : 2 ^ n - 1 ≤ 2 ^ n := Nat.sub_le _ _
      exact_mod_cast this
    calc Real.log (((2 ^ n - 1 : ℕ)) : ℝ)
        ≤ Real.log ((2 : ℝ) ^ n) := Real.log_le_log (by linarith) hle
      _ = (n : ℝ) * Real.log 2 := Real.log_pow 2 n

/-- `ln(m b') / (m b') → 0`。 -/
theorem tendsto_log_nat_mul_div (b' : ℕ) (hb' : 0 < b') :
    Tendsto (fun m : ℕ => Real.log (((m * b' : ℕ)) : ℝ) / ((m * b' : ℕ) : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hb'pos : (0 : ℝ) < (b' : ℝ) := by exact_mod_cast hb'
  have h2 : Tendsto (fun m : ℕ => (m : ℝ) * (b' : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hb'pos
  have h3 := h1.comp h2
  refine h3.congr' ?_
  filter_upwards with m
  have hcast : ((m * b' : ℕ) : ℝ) = (m : ℝ) * (b' : ℝ) := by push_cast; ring
  rw [hcast]
  rfl

/-- 误差项 `(2 ln(m b' + 1) + ln 2) / (m b') → 0`。 -/
theorem tendsto_error (b' : ℕ) (hb' : 0 < b') :
    Tendsto (fun m : ℕ =>
        (2 * Real.log (((m * b' : ℕ)) + 1) + Real.log 2) / ((m * b' : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hb'pos : (0 : ℝ) < (b' : ℝ) := by exact_mod_cast hb'
  have hn_tendsto : Tendsto (fun m : ℕ => ((m * b' : ℕ) : ℝ)) atTop atTop := by
    have h := tendsto_natCast_atTop_atTop.atTop_mul_const hb'pos
    refine h.congr' ?_
    filter_upwards with m
    push_cast
    ring
  have hlog_div := tendsto_log_nat_mul_div b' hb'
  have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / ((m * b' : ℕ) : ℝ)) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds hn_tendsto
  have hupper : Tendsto (fun m : ℕ =>
      (3 * Real.log 2) * (1 / ((m * b' : ℕ) : ℝ)) +
        2 * (Real.log (((m * b' : ℕ)) : ℝ) / ((m * b' : ℕ) : ℝ))) atTop (𝓝 0) := by
    have h := (hinv.const_mul (3 * Real.log 2)).add (hlog_div.const_mul 2)
    simpa using h
  have hnonneg : ∀ᶠ m : ℕ in atTop,
      0 ≤ (2 * Real.log (((m * b' : ℕ)) + 1) + Real.log 2) / ((m * b' : ℕ) : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm1 : 1 ≤ m * b' := Nat.mul_pos (by omega) hb'
    have hn1 : (1 : ℝ) ≤ ((m * b' : ℕ) : ℝ) := by exact_mod_cast hm1
    have hlog0 : 0 ≤ Real.log ((((m * b' : ℕ)) : ℝ) + 1) :=
      Real.log_nonneg (by linarith)
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    exact div_nonneg (by linarith) (by linarith)
  have hle : ∀ᶠ m : ℕ in atTop,
      (2 * Real.log (((m * b' : ℕ)) + 1) + Real.log 2) / ((m * b' : ℕ) : ℝ) ≤
        (3 * Real.log 2) * (1 / ((m * b' : ℕ) : ℝ)) +
          2 * (Real.log (((m * b' : ℕ)) : ℝ) / ((m * b' : ℕ) : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm1 : 1 ≤ m * b' := Nat.mul_pos (by omega) hb'
    have hn1 : (1 : ℝ) ≤ ((m * b' : ℕ) : ℝ) := by exact_mod_cast hm1
    have hnpos : (0 : ℝ) < ((m * b' : ℕ) : ℝ) := by linarith
    have hle2n : (((m * b' : ℕ)) : ℝ) + 1 ≤ 2 * ((m * b' : ℕ) : ℝ) := by linarith
    have hpos : (0 : ℝ) < (((m * b' : ℕ)) : ℝ) + 1 := by linarith
    have hlog_le : Real.log (((m * b' : ℕ)) + 1 : ℝ) ≤
        Real.log 2 + Real.log (((m * b' : ℕ)) : ℝ) := by
      calc Real.log (((m * b' : ℕ)) + 1 : ℝ)
          ≤ Real.log (2 * (((m * b' : ℕ)) : ℝ)) := Real.log_le_log hpos hle2n
        _ = Real.log 2 + Real.log (((m * b' : ℕ)) : ℝ) := by
            rw [Real.log_mul (by norm_num) hnpos.ne']
    have hnum_le : 2 * Real.log (((m * b' : ℕ)) + 1 : ℝ) + Real.log 2 ≤
        3 * Real.log 2 + 2 * Real.log (((m * b' : ℕ)) : ℝ) := by linarith
    have h1 := div_le_div_of_nonneg_right hnum_le hnpos.le
    have h2 : (3 * Real.log 2 + 2 * Real.log (((m * b' : ℕ)) : ℝ)) / ((m * b' : ℕ) : ℝ) =
        (3 * Real.log 2) * (1 / ((m * b' : ℕ) : ℝ)) +
          2 * (Real.log (((m * b' : ℕ)) : ℝ) / ((m * b' : ℕ) : ℝ)) := by
      field_simp
    rwa [h2] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ hle
  filter_upwards [hnonneg] with m hm
  simpa using hm

/-- 分块机状态数对数除以 `h` 的极限：`ln(k^{⌈h/n⌉}(2^n−1))/h → ln k / n`。 -/
theorem tendsto_log_blockR_div (n k : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k) :
    Tendsto (fun h : ℕ =>
        Real.log (((k ^ ((h + n - 1) / n) * (2 ^ n - 1) : ℕ)) : ℝ) / (h : ℝ))
      atTop (𝓝 (Real.log (k : ℝ) / (n : ℝ))) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hlnk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk1
  have hln2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  -- 上界函数
  have hupper : Tendsto (fun h : ℕ =>
      Real.log (k : ℝ) / (n : ℝ) + (Real.log (k : ℝ) + (n : ℝ) * Real.log 2) / (h : ℝ))
      atTop (𝓝 (Real.log (k : ℝ) / (n : ℝ))) := by
    have hdiv : Tendsto (fun h : ℕ => (Real.log (k : ℝ) + (n : ℝ) * Real.log 2) / (h : ℝ))
        atTop (𝓝 0) := Tendsto.div_atTop tendsto_const_nhds tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := Real.log (k : ℝ) / (n : ℝ))).add hdiv
  -- 下界：`ln k / n ≤ ln R / h`
  have hlower : ∀ᶠ h : ℕ in atTop,
      Real.log (k : ℝ) / (n : ℝ) ≤
        Real.log (((k ^ ((h + n - 1) / n) * (2 ^ n - 1) : ℕ)) : ℝ) / (h : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with h hh
    have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
    set K := (h + n - 1) / n with hK
    have hle : h ≤ K * n := le_mul_ceilDiv hh hn
    have hleR : (h : ℝ) * Real.log (k : ℝ) ≤
        (n : ℝ) * Real.log (((k ^ K * (2 ^ n - 1) : ℕ)) : ℝ) := by
      have h1 : (h : ℝ) ≤ (K : ℝ) * (n : ℝ) := by exact_mod_cast hle
      have h2 : (h : ℝ) * Real.log (k : ℝ) ≤ (K : ℝ) * (n : ℝ) * Real.log (k : ℝ) := by
        nlinarith [hlnk]
      have h3 : (K : ℝ) * (n : ℝ) * Real.log (k : ℝ) =
          (n : ℝ) * ((K : ℝ) * Real.log (k : ℝ)) := by ring
      have h4 : (K : ℝ) * Real.log (k : ℝ) ≤
          Real.log (((k ^ K * (2 ^ n - 1) : ℕ)) : ℝ) := by
        -- `k^K ≤ k^K (2^n - 1)`
        have hb1 : (1 : ℝ) ≤ ((2 ^ n - 1 : ℕ) : ℝ) := by
          have h2n : 2 ≤ 2 ^ n := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
          have : 1 ≤ 2 ^ n - 1 := by omega
          exact_mod_cast this
        have hkKpos : (0 : ℝ) < (k : ℝ) ^ K := by positivity
        have hcast : ((k ^ K * (2 ^ n - 1) : ℕ) : ℝ) =
            (k : ℝ) ^ K * ((2 ^ n - 1 : ℕ) : ℝ) := by push_cast; ring
        have hle' : (k : ℝ) ^ K ≤ (k : ℝ) ^ K * ((2 ^ n - 1 : ℕ) : ℝ) := by
          nlinarith [hb1, hkKpos]
        calc (K : ℝ) * Real.log (k : ℝ) = Real.log ((k : ℝ) ^ K) := (Real.log_pow k K).symm
          _ ≤ Real.log (((k ^ K * (2 ^ n - 1) : ℕ)) : ℝ) := by
              rw [hcast]
              exact Real.log_le_log hkKpos hle'
      calc (h : ℝ) * Real.log (k : ℝ)
          ≤ (n : ℝ) * ((K : ℝ) * Real.log (k : ℝ)) := by rw [h3] at h2; exact h2
        _ ≤ (n : ℝ) * Real.log (((k ^ K * (2 ^ n - 1) : ℕ)) : ℝ) :=
            mul_le_mul_of_nonneg_left h4 (le_of_lt hnpos)
    rw [div_le_div_iff₀ hnpos hhpos]
    have h5 : (h : ℝ) * Real.log (k : ℝ) ≤
        (n : ℝ) * Real.log (((k ^ K * (2 ^ n - 1) : ℕ)) : ℝ) := hleR
    -- goal: ln k * h ≤ ln R * n
    nlinarith [h5]
  -- 上界：`ln R / h ≤ ln k/n + (ln k + n ln2)/h`
  have hupper2 : ∀ᶠ h : ℕ in atTop,
      Real.log (((k ^ ((h + n - 1) / n) * (2 ^ n - 1) : ℕ)) : ℝ) / (h : ℝ) ≤
        Real.log (k : ℝ) / (n : ℝ) + (Real.log (k : ℝ) + (n : ℝ) * Real.log 2) / (h : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with h hh
    have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
    set K := (h + n - 1) / n with hK
    have hlt : K * n < h + n := ceilDiv_mul_lt (h := h) hn
    have hltR : (K : ℝ) * (n : ℝ) < (h : ℝ) + (n : ℝ) := by exact_mod_cast hlt
    have hcast : ((k ^ K * (2 ^ n - 1) : ℕ) : ℝ) =
        (k : ℝ) ^ K * ((2 ^ n - 1 : ℕ) : ℝ) := by push_cast; ring
    have hbpos : (0 : ℝ) < ((2 ^ n - 1 : ℕ) : ℝ) := by
      have h2n : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      have : 1 ≤ 2 ^ n - 1 := by omega
      exact_mod_cast (show 0 < 2 ^ n - 1 by omega)
    have hlogR : Real.log (((k ^ K * (2 ^ n - 1) : ℕ)) : ℝ) ≤
        (K : ℝ) * Real.log (k : ℝ) + (n : ℝ) * Real.log 2 := by
      rw [hcast, Real.log_mul (by positivity) hbpos.ne', Real.log_pow]
      have := log_two_pow_sub_one_le n
      linarith
    -- 除以 h
    have h1 : Real.log (((k ^ K * (2 ^ n - 1) : ℕ)) : ℝ) / (h : ℝ) ≤
        ((K : ℝ) * Real.log (k : ℝ) + (n : ℝ) * Real.log 2) / (h : ℝ) :=
      div_le_div_of_nonneg_right hlogR hhpos.le
    have h2 : ((K : ℝ) * Real.log (k : ℝ) + (n : ℝ) * Real.log 2) / (h : ℝ) ≤
        Real.log (k : ℝ) / (n : ℝ) + (Real.log (k : ℝ) + (n : ℝ) * Real.log 2) / (h : ℝ) := by
      have hKle : (K : ℝ) * Real.log (k : ℝ) ≤
          ((h : ℝ) + (n : ℝ)) * Real.log (k : ℝ) / (n : ℝ) := by
        rw [le_div_iff₀ hnpos]
        nlinarith [hltR, hlnk]
      rw [add_div, add_div]
      have e1 : (K : ℝ) * Real.log (k : ℝ) / (h : ℝ) ≤
          (((h : ℝ) + (n : ℝ)) * Real.log (k : ℝ) / (n : ℝ)) / (h : ℝ) :=
        div_le_div_of_nonneg_right hKle hhpos.le
      have e2 : (((h : ℝ) + (n : ℝ)) * Real.log (k : ℝ) / (n : ℝ)) / (h : ℝ) =
          Real.log (k : ℝ) / (n : ℝ) + Real.log (k : ℝ) / (h : ℝ) := by
        field_simp
      have e3 : (n : ℝ) * Real.log 2 / (h : ℝ) = (n : ℝ) * Real.log 2 / (h : ℝ) := rfl
      linarith [e1, e2]
    linarith [h1, h2]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hlower] with h hh
    simpa using hh
  · exact hupper2

/-! ## 六、下界：分块机与 `efficient_block_param` -/

theorem avgLag_nonneg {r h : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h) : 0 ≤ avgLag r h := by
  refine le_csSup ?_ (zero_mem_avgLag hr)
  refine ⟨1, ?_⟩
  rintro y ⟨r', M, π, hr', hsc, hstat, hpos, rfl⟩
  exact (avg_mem_Icc M π hstat hpos hh).2

theorem worstLag_nonneg {r h : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h) : 0 ≤ worstLag r h := by
  have hbdd : BddAbove { x : ℝ | ∃ (r' : ℕ) (M : Machine r') (π : Fin r' → ℚ), r' ≤ r ∧
      M.StronglyConnected ∧ M.IsStationary π ∧ (∀ q, 0 < π q) ∧
        x = sInf (Set.range (fun m : Fin h => (M.lamM π (m.val + 1) : ℝ))) } := by
    refine ⟨1, ?_⟩
    rintro y ⟨r', M, π, hr', hsc, hstat, hpos, rfl⟩
    have hbdd' : BddBelow (Set.range (fun m : Fin h => (M.lamM π (m.val + 1) : ℝ))) :=
      ⟨0, by rintro _ ⟨m, rfl⟩; exact lamM_nonneg_real M π hpos (m.val + 1)⟩
    have hle : sInf (Set.range (fun m : Fin h => (M.lamM π (m.val + 1) : ℝ))) ≤ (M.lamM π 1 : ℝ) :=
      csInf_le hbdd' ⟨⟨0, by omega⟩, by simp⟩
    have hle1 : (M.lamM π 1 : ℝ) ≤ 1 := lamM_le_one_real M π hstat hpos 1
    linarith
  exact le_csSup hbdd (zero_mem_worstLag hr hh)

/-- 分块机下界（`rate_block_lower` + `W ≥ n t²`）：同一台机器上
`min_{1≤m≤h} Λ(m)` 与 `(1/h)∑_{m=1}^h Λ(m)` 都至少为 `t²`，从而 `avgLag`、`worstLag` 均 `≥ t²`。 -/
theorem lag_ge_of_block {n k K h r : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (hK : 1 ≤ K)
    (hhK : h ≤ K * n) (f : (Fin n → Bool) → Fin k) (hf : Function.Surjective f)
    (hh : 1 ≤ h) (hRr : k ^ K * (2 ^ n - 1) ≤ r) {t : ℝ}
    (hW : (n : ℝ) * t ^ 2 ≤ (blockW f : ℝ)) :
    t ^ 2 ≤ avgLag r h ∧ t ^ 2 ≤ worstLag r h := by
  obtain ⟨R, M, π, hReq, hsc, hstat, hpos, hlow⟩ := rate_block_lower hn hk hK hhK f hf
  have hRr' : R ≤ r := by rw [hReq]; exact hRr
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  -- 逐点：`t² ≤ Λ(m)`（`1 ≤ m ≤ h`）
  have hterm : ∀ m : ℕ, 1 ≤ m → m ≤ h → t ^ 2 ≤ (M.lamM π m : ℝ) := by
    intro m hm1 hmh
    have h1 : blockW f / (n : ℚ) ≤ M.lamM π m := hlow m hm1 hmh
    have h2 : ((blockW f / (n : ℚ) : ℚ) : ℝ) ≤ (M.lamM π m : ℝ) := by exact_mod_cast h1
    have h3 : ((blockW f / (n : ℚ) : ℚ) : ℝ) = (blockW f : ℝ) / (n : ℝ) := by
      push_cast; ring
    rw [h3] at h2
    have hWn : t ^ 2 ≤ (blockW f : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hnpos]
      linarith [hW]
    linarith
  -- 平均下界
  have havg_ge : t ^ 2 ≤ (1 / (h : ℝ)) * ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ) := by
    have hsum : (h : ℝ) * t ^ 2 ≤ ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ) := by
      calc (h : ℝ) * t ^ 2 = ∑ _i ∈ Finset.range h, t ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ) :=
            Finset.sum_le_sum (fun i hi => hterm (i + 1) (by omega)
              (by have := Finset.mem_range.mp hi; omega))
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hhpos]
    linarith [hsum]
  -- 最小值下界
  have hmin_ge : t ^ 2 ≤ sInf (Set.range (fun m : Fin h => (M.lamM π (m.val + 1) : ℝ))) := by
    have hne : (Set.range (fun m : Fin h => (M.lamM π (m.val + 1) : ℝ))).Nonempty :=
      ⟨_, ⟨⟨0, by omega⟩, rfl⟩⟩
    refine le_csInf hne ?_
    rintro y ⟨m, rfl⟩
    exact hterm (m.val + 1) (by omega) (by omega)
  -- 成员关系与上界
  have hmem_avg : (1 / (h : ℝ)) * ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ) ∈
      { x : ℝ | ∃ (r' : ℕ) (M : Machine r') (π : Fin r' → ℚ), r' ≤ r ∧ M.StronglyConnected ∧
        M.IsStationary π ∧ (∀ q, 0 < π q) ∧
          x = (1 / (h : ℝ)) * ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ) } :=
    ⟨R, M, π, hRr', hsc, hstat, hpos, rfl⟩
  have hmem_worst : sInf (Set.range (fun m : Fin h => (M.lamM π (m.val + 1) : ℝ))) ∈
      { x : ℝ | ∃ (r' : ℕ) (M : Machine r') (π : Fin r' → ℚ), r' ≤ r ∧ M.StronglyConnected ∧
        M.IsStationary π ∧ (∀ q, 0 < π q) ∧
          x = sInf (Set.range (fun m : Fin h => (M.lamM π (m.val + 1) : ℝ))) } :=
    ⟨R, M, π, hRr', hsc, hstat, hpos, rfl⟩
  have hbdd_avg : BddAbove { x : ℝ | ∃ (r' : ℕ) (M : Machine r') (π : Fin r' → ℚ), r' ≤ r ∧
      M.StronglyConnected ∧ M.IsStationary π ∧ (∀ q, 0 < π q) ∧
        x = (1 / (h : ℝ)) * ∑ i ∈ Finset.range h, (M.lamM π (i + 1) : ℝ) } := by
    refine ⟨1, ?_⟩
    rintro y ⟨r', M', π', hr'', hsc', hstat', hpos', rfl⟩
    exact (avg_mem_Icc M' π' hstat' hpos' (show 1 ≤ h by omega)).2
  have hbdd_worst : BddAbove { x : ℝ | ∃ (r' : ℕ) (M : Machine r') (π : Fin r' → ℚ), r' ≤ r ∧
      M.StronglyConnected ∧ M.IsStationary π ∧ (∀ q, 0 < π q) ∧
        x = sInf (Set.range (fun m : Fin h => (M.lamM π (m.val + 1) : ℝ))) } := by
    refine ⟨1, ?_⟩
    rintro y ⟨r'', M', π', hr'', hsc', hstat', hpos', rfl⟩
    have hbdd' : BddBelow (Set.range (fun m : Fin h => (M'.lamM π' (m.val + 1) : ℝ))) :=
      ⟨0, by rintro _ ⟨m, rfl⟩; exact lamM_nonneg_real M' π' hpos' (m.val + 1)⟩
    have hle : sInf (Set.range (fun m : Fin h => (M'.lamM π' (m.val + 1) : ℝ))) ≤
        (M'.lamM π' 1 : ℝ) := csInf_le hbdd' ⟨⟨0, by omega⟩, by simp⟩
    have hle1 : (M'.lamM π' 1 : ℝ) ≤ 1 := lamM_le_one_real M' π' hstat' hpos' 1
    linarith
  exact ⟨le_trans havg_ge (le_csSup hbdd_avg hmem_avg),
    le_trans hmin_ge (le_csSup hbdd_worst hmem_worst)⟩

/-- C2 有限参数版（`Efficiency.efficient_block_param`）的显式陈述。 -/
theorem efficient_block_param_holds :
    ∀ (a' b' : ℕ), 0 < a' → 0 < b' → 2 * a' < b' → ∀ m : ℕ, 1 ≤ m →
      ∃ k : ℕ, ∃ f : (Fin (m * b') → Bool) → Fin k,
        2 ≤ k ∧ Function.Surjective f ∧
        (blockW f : ℝ) ≥ (m : ℝ) * (b' : ℝ) * (1 - 2 * (a' : ℝ) / (b' : ℝ)) ^ 2 ∧
        Real.log (k : ℝ) ≤ (m : ℝ) * (b' : ℝ) * d (1 - 2 * (a' : ℝ) / (b' : ℝ)) +
          2 * Real.log (((m * b' : ℕ)) + 1) + Real.log 2 := by
  intro a' b' ha hb hab m hm
  obtain ⟨k, f, hk, hf, hW, hlog⟩ := Efficiency.efficient_block_param a' b' ha hb hab m hm
  exact ⟨k, f, hk, hf, hW, hlog⟩

/-- 主下界（同时给 `avgLag` 与 `worstLag`）：对任意 `ε > 0`，最终
`t_a² − ε ≤ avgLag (r h) h` 且 `t_a² − ε ≤ worstLag (r h) h`。 -/
theorem lag_ge_eventually_of_param
    (hparam : ∀ (a' b' : ℕ), 0 < a' → 0 < b' → 2 * a' < b' → ∀ m : ℕ, 1 ≤ m →
      ∃ k : ℕ, ∃ f : (Fin (m * b') → Bool) → Fin k,
        2 ≤ k ∧ Function.Surjective f ∧
        (blockW f : ℝ) ≥ (m : ℝ) * (b' : ℝ) * (1 - 2 * (a' : ℝ) / (b' : ℝ)) ^ 2 ∧
        Real.log (k : ℝ) ≤ (m : ℝ) * (b' : ℝ) * d (1 - 2 * (a' : ℝ) / (b' : ℝ)) +
          2 * Real.log (((m * b' : ℕ)) + 1) + Real.log 2)
    {r : ℕ → ℕ} {a : ℝ} (ha0 : 0 ≤ a)
    (hr : ∀ h, 1 ≤ r h) (htend : Tendsto (fun h : ℕ => Real.log (r h) / (h : ℝ)) atTop (𝓝 a))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, tOf a ha0 ^ 2 - ε ≤ avgLag (r h) h ∧
      tOf a ha0 ^ 2 - ε ≤ worstLag (r h) h := by
  by_cases ha : a = 0
  · -- `a = 0`：`t_a = 0`，用非负性
    subst ha
    have ht0 : tOf 0 ha0 = 0 := by
      have hmem := tOf_mem_Icc (a := 0) ha0
      have hd := d_tOf (a := 0) ha0
      rw [min_eq_left (by positivity : (0 : ℝ) ≤ Real.log 2)] at hd
      refine le_antisymm ?_ hmem.1
      by_contra hlt
      push Not at hlt
      have h2 : d 0 < d (tOf 0 ha0) := d_strictMonoOn ⟨le_refl 0, by norm_num⟩ hmem hlt
      rw [d_zero] at h2
      linarith
    filter_upwards [Filter.eventually_ge_atTop 1] with h hh
    rw [ht0]
    have h1 : 0 ≤ avgLag (r h) h := avgLag_nonneg (hr h) hh
    have h2 : 0 ≤ worstLag (r h) h := worstLag_nonneg (hr h) hh
    norm_num
    exact ⟨by linarith, by linarith⟩
  · -- `a > 0`
    have hapos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
    obtain ⟨q, hq0, hq1, hdq_lt, hqsq_gt⟩ := exists_rat_between_of_tOf ha0 hapos hε
    obtain ⟨a', b', ha'pos, hb'pos, hab', ht_eq⟩ := rat_eq_one_sub (q := q)
      (by exact_mod_cast hq0) (by exact_mod_cast hq1)
    set t : ℝ := (q : ℝ) with htdef
    have ht_pos : 0 < t := hq0
    have ht_eq' : (1 - 2 * (a' : ℝ) / (b' : ℝ)) = t := ht_eq
    -- 取 `m` 使 `d t + error(m) < a`
    have herr := tendsto_error b' hb'pos
    have hEv : ∀ᶠ m : ℕ in atTop,
        d t + (2 * Real.log (((m * b' : ℕ)) + 1) + Real.log 2) / ((m * b' : ℕ) : ℝ) < a := by
      have hcont : Tendsto (fun m : ℕ => d t +
          (2 * Real.log (((m * b' : ℕ)) + 1) + Real.log 2) / ((m * b' : ℕ) : ℝ)) atTop (𝓝 (d t + 0)) :=
        tendsto_const_nhds.add herr
      exact hcont.eventually (Iio_mem_nhds (by rw [add_zero]; rw [htdef]; linarith [hdq_lt]))
    obtain ⟨m0, hm0⟩ := Filter.eventually_atTop.mp (hEv.and (Filter.eventually_ge_atTop 1))
    set m : ℕ := max m0 1 with hmdef
    have hm_ge : m0 ≤ m := le_max_left _ _
    have hm1 : 1 ≤ m := le_max_right _ _
    have hm_err : d t + (2 * Real.log (((m * b' : ℕ)) + 1) + Real.log 2) / ((m * b' : ℕ) : ℝ) < a :=
      (hm0 m hm_ge).1
    -- 应用 C2 有限参数版
    obtain ⟨k, f, hk, hf, hW, hlogk⟩ := hparam a' b' ha'pos hb'pos hab' m hm1
    have hmn : ((m * b' : ℕ) : ℝ) = (m : ℝ) * (b' : ℝ) := by push_cast; ring
    have hn1 : 1 ≤ m * b' := Nat.mul_pos (by omega) hb'pos
    have hnpos : (0 : ℝ) < ((m * b' : ℕ) : ℝ) := by exact_mod_cast (show 0 < m * b' by omega)
    have hW' : (((m * b' : ℕ)) : ℝ) * t ^ 2 ≤ (blockW f : ℝ) := by
      have h := hW
      rw [ht_eq'] at h
      simpa only [hmn] using h
    have hlogk' : Real.log (k : ℝ) ≤ ((m * b' : ℕ) : ℝ) * d t +
        2 * Real.log (((m * b' : ℕ)) + 1) + Real.log 2 := by
      simpa only [ht_eq', hmn] using hlogk
    -- `c := ln k / (m b') < a`
    set c : ℝ := Real.log (k : ℝ) / ((m * b' : ℕ) : ℝ) with hcdef
    have hc_lt : c < a := by
      have h1 : c ≤ d t + (2 * Real.log (((m * b' : ℕ)) + 1) + Real.log 2) /
          ((m * b' : ℕ) : ℝ) := by
        rw [hcdef, div_le_iff₀ hnpos]
        have hE : (d t + (2 * Real.log (((m * b' : ℕ)) + 1) + Real.log 2) /
            ((m * b' : ℕ) : ℝ)) * ((m * b' : ℕ) : ℝ) = ((m * b' : ℕ) : ℝ) * d t +
              2 * Real.log (((m * b' : ℕ)) + 1) + Real.log 2 := by
          field_simp
          ring
        rw [hE]
        exact hlogk'
      linarith
    -- 极限：`ln r/h → a`，`ln R/h → c`，故最终 `R ≤ r h`
    have hmid1 : ∀ᶠ h : ℕ in atTop, (a + c) / 2 < Real.log (r h) / (h : ℝ) :=
      htend.eventually (Ioi_mem_nhds (by linarith))
    have hmid2 : ∀ᶠ h : ℕ in atTop,
        Real.log (((k ^ ((h + m * b' - 1) / (m * b')) * (2 ^ (m * b') - 1) : ℕ)) : ℝ) / (h : ℝ) <
          (a + c) / 2 :=
      (tendsto_log_blockR_div (m * b') k hn1 hk).eventually (Iio_mem_nhds (by linarith))
    have hRge1 : ∀ h : ℕ, 1 ≤ h →
        1 ≤ k ^ ((h + m * b' - 1) / (m * b')) * (2 ^ (m * b') - 1) := by
      intro h hh
      have hK1 : 1 ≤ (h + m * b' - 1) / (m * b') := ceilDiv_pos hh hn1
      have h2n : 2 ≤ 2 ^ (m * b') := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (m * b') := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hkK : 2 ≤ k ^ ((h + m * b' - 1) / (m * b')) := by
        calc 2 ≤ k := hk
          _ = k ^ 1 := (pow_one k).symm
          _ ≤ k ^ ((h + m * b' - 1) / (m * b')) := Nat.pow_le_pow_right (by omega) hK1
      have hb1 : 1 ≤ 2 ^ (m * b') - 1 := by omega
      have := Nat.mul_le_mul hkK hb1
      omega
    filter_upwards [hmid1, hmid2, Filter.eventually_ge_atTop 1] with h h1 h2 hh
    have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
    have hRr : k ^ ((h + m * b' - 1) / (m * b')) * (2 ^ (m * b') - 1) ≤ r h := by
      by_contra hle
      push Not at hle
      have hr1 : 1 ≤ r h := hr h
      have hrpos : (0 : ℝ) < (r h : ℝ) := by exact_mod_cast (show 0 < r h by omega)
      have hR1 : 1 ≤ k ^ ((h + m * b' - 1) / (m * b')) * (2 ^ (m * b') - 1) := hRge1 h hh
      have hRpos : (0 : ℝ) <
          ((k ^ ((h + m * b' - 1) / (m * b')) * (2 ^ (m * b') - 1) : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < k ^ ((h + m * b' - 1) / (m * b')) * (2 ^ (m * b') - 1) from
          lt_of_lt_of_le Nat.zero_lt_one hR1)
      have e1 : Real.log (((k ^ ((h + m * b' - 1) / (m * b')) * (2 ^ (m * b') - 1) : ℕ)) : ℝ) <
          ((a + c) / 2) * (h : ℝ) := by
        have := mul_lt_mul_of_pos_right h2 hhpos
        rwa [div_mul_cancel₀ _ hhpos.ne'] at this
      have e2 : ((a + c) / 2) * (h : ℝ) < Real.log (r h : ℝ) := by
        have := mul_lt_mul_of_pos_right h1 hhpos
        rwa [div_mul_cancel₀ _ hhpos.ne'] at this
      have e3 : Real.log (r h : ℝ) <
          Real.log (((k ^ ((h + m * b' - 1) / (m * b')) * (2 ^ (m * b') - 1) : ℕ)) : ℝ) :=
        Real.log_lt_log hrpos (by exact_mod_cast hle)
      linarith
    -- 分块机下界
    have hK1 : 1 ≤ (h + m * b' - 1) / (m * b') := ceilDiv_pos hh hn1
    have hhK : h ≤ ((h + m * b' - 1) / (m * b')) * (m * b') := le_mul_ceilDiv hh hn1
    have hlag := lag_ge_of_block (n := m * b') hn1 hk hK1 hhK f hf hh hRr
      (t := t) hW'
    constructor
    · linarith [hlag.1, hqsq_gt]
    · linarith [hlag.2, hqsq_gt]

/-- C.5 平均滞后下界（实例化 `efficient_block_param`）。 -/
theorem avgLag_ge_eventually {r : ℕ → ℕ} {a : ℝ} (ha0 : 0 ≤ a)
    (hr : ∀ h, 1 ≤ r h) (htend : Tendsto (fun h : ℕ => Real.log (r h) / (h : ℝ)) atTop (𝓝 a))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, tOf a ha0 ^ 2 - ε ≤ avgLag (r h) h :=
  (lag_ge_eventually_of_param efficient_block_param_holds ha0 hr htend hε).mono
    (fun _ hh => hh.1)

/-- C.5 最差滞后下界（实例化 `efficient_block_param`）。 -/
theorem worstLag_ge_eventually {r : ℕ → ℕ} {a : ℝ} (ha0 : 0 ≤ a)
    (hr : ∀ h, 1 ≤ r h) (htend : Tendsto (fun h : ℕ => Real.log (r h) / (h : ℝ)) atTop (𝓝 a))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, tOf a ha0 ^ 2 - ε ≤ worstLag (r h) h :=
  (lag_ge_eventually_of_param efficient_block_param_holds ha0 hr htend hε).mono
    (fun _ hh => hh.2)

/-! ## 七、主结论：最差/平均滞后极限 `t_a²` -/

/-- **C.5 平均滞后极限**：若 `r h ≥ 1` 且 `ln (r h) / h → a`（`a ≥ 0`），则
`(1/h)∑_{m=1}^h Λ(m)` 在合格机器类上的上确界趋于 `t_a²`，`d(t_a) = min(a, ln 2)`。 -/
theorem avgLag_tendsto {r : ℕ → ℕ} {a : ℝ} (ha0 : 0 ≤ a)
    (hr : ∀ h, 1 ≤ r h) (htend : Tendsto (fun h : ℕ => Real.log (r h) / (h : ℝ)) atTop (𝓝 a)) :
    Tendsto (fun h : ℕ => avgLag (r h) h) atTop (𝓝 (tOf a ha0 ^ 2)) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    have hε : 0 < (tOf a ha0 ^ 2 - b) / 2 := by linarith
    filter_upwards [avgLag_ge_eventually (r := r) ha0 hr htend hε] with h hh
    linarith
  · intro b hb
    have hε : 0 < (b - tOf a ha0 ^ 2) / 2 := by linarith
    filter_upwards [avgLag_le_eventually (r := r) ha0 hr htend hε] with h hh
    linarith

/-- **C.5 最差滞后极限**：同一假设下 `min_{1≤m≤h} Λ(m)` 的上确界也趋于 `t_a²`。 -/
theorem worstLag_tendsto {r : ℕ → ℕ} {a : ℝ} (ha0 : 0 ≤ a)
    (hr : ∀ h, 1 ≤ r h) (htend : Tendsto (fun h : ℕ => Real.log (r h) / (h : ℝ)) atTop (𝓝 a)) :
    Tendsto (fun h : ℕ => worstLag (r h) h) atTop (𝓝 (tOf a ha0 ^ 2)) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    have hε : 0 < (tOf a ha0 ^ 2 - b) / 2 := by linarith
    filter_upwards [worstLag_ge_eventually (r := r) ha0 hr htend hε] with h hh
    linarith
  · intro b hb
    have hε : 0 < (b - tOf a ha0 ^ 2) / 2 := by linarith
    filter_upwards [worstLag_le_eventually (r := r) ha0 hr htend hε] with h hh
    linarith

end WindowRate

end MathlibEnv.V6R23
