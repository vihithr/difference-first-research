/-
# MathlibEnv.V6R22.WitnessCore

R22（题书 22 号）收口核心：给定抽象有限状态类型 `Q`、转移 `s0 s1`、平稳权 `π`、读头 `g`
和等价 `e : Q ≃ Fin R`，只要在 `Q` 上验证了
* 强连通、平稳、正权；
* 读头递推 `QU π = π · g 1`、`QAdvance (π · g m) = π · g (m+1)`；
* 前 269 项平方和 `> 202`（或 `= 12943/64` 且 269 后 g 为零），
就得到旧接口 `Machine R` / `lamM` 上的闭合存在命题、精确值与无限和反例。

本文件由主代理维护（收口接口）；具体机器的验证在 `Queue.lean` / `Profile.lean`。
-/
import Mathlib
import MathlibEnv.V6R21.Basic
import MathlibEnv.V6R22.LagBridge

set_option linter.unusedSectionVars false

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R22

open MathlibEnv.V6R21 (Machine)
open MathlibEnv.V6R21.Machine (wNormSq)

section Closing

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- 读头递推与 269 项和给出闭合的有限反例。 -/
theorem exists_witness_of_equiv (R : ℕ) (e : Q ≃ Fin R)
    (s0 s1 : Q → Q) (π : Q → ℚ) (g : ℕ → Q → ℚ)
    (hR2 : 2 ≤ R) (hRle : R ≤ 2 ^ 202)
    (hpos : ∀ q, 0 < π q) (hsum : ∑ q, π q = 1)
    (hstat : QIsStationary s0 s1 π) (hsc : QStronglyConnected s0 s1)
    (h1 : ∀ q, QU s0 s1 π q = π q * g 1 q)
    (hstep : ∀ m : ℕ, 1 ≤ m → ∀ q, QAdvance s0 s1 (fun p => π p * g m p) q = π q * g (m + 1) q)
    (hsum269 : (202 : ℚ) < ∑ i ∈ Finset.range 269, (∑ q, π q * (g (i + 1) q) ^ 2)) :
    ∃ R' : ℕ, 2 ≤ R' ∧ R' ≤ 2 ^ 202 ∧
      ∃ (G : Machine R') (π' : Fin R' → ℚ),
        G.StronglyConnected ∧ G.IsStationary π' ∧ (∀ q, 0 < π' q) ∧
        (202 : ℚ) < ∑ i ∈ Finset.range 269, G.lamM π' (i + 1) := by
  refine ⟨R, hR2, hRle, toMachine e s0 s1, pushPi e π, ?_, ?_, ?_, ?_⟩
  · exact toMachine_stronglyConnected e s0 s1 hsc
  · exact toMachine_isStationary e s0 s1 π (fun q => le_of_lt (hpos q)) hsum hstat
  · intro q
    exact hpos (e.symm q)
  · have hlam : ∀ m : ℕ, 1 ≤ m →
        (toMachine e s0 s1).lamM (pushPi e π) m = ∑ q : Q, π q * (g m q) ^ 2 :=
      lamM_eq_of_readheadQ e s0 s1 π g (fun q => ne_of_gt (hpos q)) h1 hstep
    calc (202 : ℚ) < ∑ i ∈ Finset.range 269, (∑ q : Q, π q * (g (i + 1) q) ^ 2) := hsum269
      _ = ∑ i ∈ Finset.range 269, (toMachine e s0 s1).lamM (pushPi e π) (i + 1) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact (hlam (i + 1) (by omega)).symm

/-- 精确值版本：前 269 项和 `= 12943/64`，且 269 后读头为零（故尾项为零）。 -/
theorem exact_value_of_equiv (R : ℕ) (e : Q ≃ Fin R)
    (s0 s1 : Q → Q) (π : Q → ℚ) (g : ℕ → Q → ℚ)
    (hpos : ∀ q, 0 < π q) (hsum : ∑ q, π q = 1)
    (hstat : QIsStationary s0 s1 π) (hsc : QStronglyConnected s0 s1)
    (h1 : ∀ q, QU s0 s1 π q = π q * g 1 q)
    (hstep : ∀ m : ℕ, 1 ≤ m → ∀ q, QAdvance s0 s1 (fun p => π p * g m p) q = π q * g (m + 1) q)
    (hsum269 : (∑ i ∈ Finset.range 269, (∑ q, π q * (g (i + 1) q) ^ 2)) = 12943 / 64)
    (hzero : ∀ m : ℕ, 269 < m → ∀ q : Q, g m q = 0) :
    ∃ (G : Machine R) (π' : Fin R → ℚ),
      G.StronglyConnected ∧ G.IsStationary π' ∧ (∀ q, 0 < π' q) ∧
      (∑ i ∈ Finset.range 269, G.lamM π' (i + 1) = 12943 / 64) ∧
      (∀ m : ℕ, 269 < m → G.lamM π' m = 0) := by
  have hlam : ∀ m : ℕ, 1 ≤ m →
      (toMachine e s0 s1).lamM (pushPi e π) m = ∑ q : Q, π q * (g m q) ^ 2 :=
    lamM_eq_of_readheadQ e s0 s1 π g (fun q => ne_of_gt (hpos q)) h1 hstep
  refine ⟨toMachine e s0 s1, pushPi e π, toMachine_stronglyConnected e s0 s1 hsc,
    toMachine_isStationary e s0 s1 π (fun q => le_of_lt (hpos q)) hsum hstat,
    fun q => hpos (e.symm q), ?_, ?_⟩
  · calc (∑ i ∈ Finset.range 269, (toMachine e s0 s1).lamM (pushPi e π) (i + 1))
        = ∑ i ∈ Finset.range 269, (∑ q : Q, π q * (g (i + 1) q) ^ 2) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          exact hlam (i + 1) (by omega)
      _ = 12943 / 64 := hsum269
  · intro m hm
    rw [hlam m (by omega)]
    simp [hzero m hm]

/-- 无限和版本：把有理项送入 `ℝ`，证 `Summable`、`tsum = 12943/64 > 202`。 -/
theorem tsum_counterexample_of_equiv (R : ℕ) (e : Q ≃ Fin R)
    (s0 s1 : Q → Q) (π : Q → ℚ) (g : ℕ → Q → ℚ)
    (hpos : ∀ q, 0 < π q) (hsum : ∑ q, π q = 1)
    (hstat : QIsStationary s0 s1 π) (hsc : QStronglyConnected s0 s1)
    (h1 : ∀ q, QU s0 s1 π q = π q * g 1 q)
    (hstep : ∀ m : ℕ, 1 ≤ m → ∀ q, QAdvance s0 s1 (fun p => π p * g m p) q = π q * g (m + 1) q)
    (hsum269 : (∑ i ∈ Finset.range 269, (∑ q, π q * (g (i + 1) q) ^ 2)) = 12943 / 64)
    (hzero : ∀ m : ℕ, 269 < m → ∀ q : Q, g m q = 0) :
    ∃ (G : Machine R) (π' : Fin R → ℚ),
      G.StronglyConnected ∧ G.IsStationary π' ∧ (∀ q, 0 < π' q) ∧
      (∑ i ∈ Finset.range 269, G.lamM π' (i + 1) = 12943 / 64) ∧
      Summable (fun m : ℕ => ((G.lamM π' (m + 1) : ℚ) : ℝ)) ∧
      (∑' m : ℕ, ((G.lamM π' (m + 1) : ℚ) : ℝ)) = 12943 / 64 ∧
      (202 : ℝ) < ∑' m : ℕ, ((G.lamM π' (m + 1) : ℚ) : ℝ) := by
  have hlam : ∀ m : ℕ, 1 ≤ m →
      (toMachine e s0 s1).lamM (pushPi e π) m = ∑ q : Q, π q * (g m q) ^ 2 :=
    lamM_eq_of_readheadQ e s0 s1 π g (fun q => ne_of_gt (hpos q)) h1 hstep
  have hzero' : ∀ m : ℕ, 269 < m → (toMachine e s0 s1).lamM (pushPi e π) m = 0 := by
    intro m hm
    rw [hlam m (by omega)]
    simp [hzero m hm]
  have hsum_eq : (∑ i ∈ Finset.range 269, (toMachine e s0 s1).lamM (pushPi e π) (i + 1))
      = 12943 / 64 := by
    calc (∑ i ∈ Finset.range 269, (toMachine e s0 s1).lamM (pushPi e π) (i + 1))
        = ∑ i ∈ Finset.range 269, (∑ q : Q, π q * (g (i + 1) q) ^ 2) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          exact hlam (i + 1) (by omega)
      _ = 12943 / 64 := hsum269
  have hfzero : ∀ m : ℕ, 269 ≤ m →
      (((toMachine e s0 s1).lamM (pushPi e π) (m + 1) : ℚ) : ℝ) = 0 := by
    intro m hm
    have hm' : 269 < m + 1 := by omega
    rw [hzero' (m + 1) hm']
    simp
  have hsumm : Summable (fun m : ℕ =>
      (((toMachine e s0 s1).lamM (pushPi e π) (m + 1) : ℚ) : ℝ)) :=
    (summable_and_tsum_eq_sum_of_eventually_zero (f := fun m : ℕ =>
      (((toMachine e s0 s1).lamM (pushPi e π) (m + 1) : ℚ) : ℝ)) (M := 269) (by
        intro m hm
        rw [hfzero m hm])).1
  have htsum : (∑' m : ℕ, (((toMachine e s0 s1).lamM (pushPi e π) (m + 1) : ℚ) : ℝ))
      = 12943 / 64 := by
    have h := (summable_and_tsum_eq_sum_of_eventually_zero (f := fun m : ℕ =>
      (((toMachine e s0 s1).lamM (pushPi e π) (m + 1) : ℚ) : ℝ)) (M := 269) (by
        intro m hm
        rw [hfzero m hm])).2
    rw [h]
    have hcast : (∑ m ∈ Finset.range 269,
        (((toMachine e s0 s1).lamM (pushPi e π) (m + 1) : ℚ) : ℝ))
        = (((∑ m ∈ Finset.range 269, (toMachine e s0 s1).lamM (pushPi e π) (m + 1)) : ℚ) : ℝ) := by
      push_cast
      rfl
    rw [hcast, hsum_eq]
    norm_num
  refine ⟨toMachine e s0 s1, pushPi e π, toMachine_stronglyConnected e s0 s1 hsc,
    toMachine_isStationary e s0 s1 π (fun q => le_of_lt (hpos q)) hsum hstat,
    fun q => hpos (e.symm q), hsum_eq, hsumm, htsum, ?_⟩
  rw [htsum]
  norm_num

end Closing

end MathlibEnv.V6R22





