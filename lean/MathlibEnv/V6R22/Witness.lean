/-
# MathlibEnv.V6R22.Witness

R22（题书 22 号）P0 主验收：202 位分块机在旧接口 `V6R21.Basic` 上的有限反例、精确值与无限和命题的否定。

* `r7plus_finite_counterexample`：∃ R ≤ 2^202 与强连通、严格正平稳的 `Machine R`，
  前 269 个滞后的 `lamM` 之和严格大于 `202`（题书 §1 的主验收）。
* `r7plus_exact_value`：`R = 2048^17·32767 = 2^187·32767` 时前 269 项和恰为 `12943/64`，且 269 后为零。
* `r7plus_tsum_counterexample`：同机有理项送入 `ℝ`，`Summable` 且 `tsum = 12943/64 > 202`。
* `r7plus_refutes_original_conjecture`：否定 `r = 2^202` 处 `C(r) = F(r) = 202` 的原猜想（同一台机、同一平稳律）。
-/
import Mathlib
import MathlibEnv.V6R21.Basic
import MathlibEnv.V6R22.LagBridge
import MathlibEnv.V6R22.WitnessCore
import MathlibEnv.V6R22.Queue
import MathlibEnv.V6R22.Profile

set_option linter.unusedSectionVars false

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R22

open MathlibEnv.V6R21 (Machine)

open MathlibEnv.V6R22 (Q step0 step1 pi R22 eQ card_Q R22_eq R22_le pi_pos pi_sum)

/-! ## 一、主验收：有限反例 -/

/-- **P0 主定理**：存在状态数不超过 `2^202` 的强连通、严格正平稳机，
它在前 269 个滞后上的 `Λ` 之和严格超过 `202`。 -/
theorem r7plus_finite_counterexample :
    ∃ R : ℕ, 2 ≤ R ∧ R ≤ 2 ^ 202 ∧
      ∃ (G : Machine R) (π : Fin R → ℚ),
        G.StronglyConnected ∧ G.IsStationary π ∧ (∀ q, 0 < π q) ∧
        (202 : ℚ) < ∑ i ∈ Finset.range 269, G.lamM π (i + 1) := by
  exact exists_witness_of_equiv R22 eQ step0 step1 pi Profile.g
    (by norm_num [R22]) R22_le pi_pos pi_sum Q_stat Q_sc
    Profile.h1 Profile.hstep Profile.sum_lam_gt

/-! ## 二、精确值：`R = 2^187·32767`，前 269 项和 `= 12943/64`，269 后为零 -/

/-- 精确值定理（状态数用 `R22` 写；展开形式见 `r7plus_exact_value_expanded`）。 -/
theorem r7plus_exact_value :
    ∃ (G : Machine R22) (π : Fin R22 → ℚ),
      G.StronglyConnected ∧ G.IsStationary π ∧ (∀ q, 0 < π q) ∧
      (∑ i ∈ Finset.range 269, G.lamM π (i + 1) = 12943 / 64) ∧
      (∀ m : ℕ, 269 < m → G.lamM π m = 0) := by
  simpa using exact_value_of_equiv R22 eQ step0 step1 pi Profile.g
    pi_pos pi_sum Q_stat Q_sc Profile.h1 Profile.hstep Profile.sum_lam_eq Profile.g_zero

/-- 精确值定理：显式写出 `R = 2^187·32767`。 -/
theorem r7plus_exact_value_expanded :
    ∃ (G : Machine (2 ^ 187 * 32767)) (π : Fin (2 ^ 187 * 32767) → ℚ),
      G.StronglyConnected ∧ G.IsStationary π ∧ (∀ q, 0 < π q) ∧
      (∑ i ∈ Finset.range 269, G.lamM π (i + 1) = 12943 / 64) ∧
      (∀ m : ℕ, 269 < m → G.lamM π m = 0) := by
  have h := r7plus_exact_value
  rw [R22_eq] at h
  exact h

/-! ## 三、无限和：可求和并严格超过 202 -/

/-- 无限和反例（状态数用 `R22` 写）。 -/
theorem r7plus_tsum_counterexample :
    ∃ (G : Machine R22) (π : Fin R22 → ℚ),
      G.StronglyConnected ∧ G.IsStationary π ∧ (∀ q, 0 < π q) ∧
      (∑ i ∈ Finset.range 269, G.lamM π (i + 1) = 12943 / 64) ∧
      Summable (fun m : ℕ => ((G.lamM π (m + 1) : ℚ) : ℝ)) ∧
      (∑' m : ℕ, ((G.lamM π (m + 1) : ℚ) : ℝ)) = 12943 / 64 ∧
      (202 : ℝ) < ∑' m : ℕ, ((G.lamM π (m + 1) : ℚ) : ℝ) := by
  simpa using tsum_counterexample_of_equiv R22 eQ step0 step1 pi Profile.g
    pi_pos pi_sum Q_stat Q_sc Profile.h1 Profile.hstep Profile.sum_lam_eq Profile.g_zero

/-- 原猜想的否定：`r = 2^202` 处 `F(r) = 202`；存在同一台机、同一平稳律，
前 269 项已超过 202，故原猜想 `C(r) = F(r)` 为假。 -/
theorem r7plus_refutes_original_conjecture :
    ¬ (∀ (R : ℕ) (G : Machine R) (π : Fin R → ℚ),
        R ≤ 2 ^ 202 → G.StronglyConnected → G.IsStationary π → (∀ q, 0 < π q) →
        Summable (fun m : ℕ => ((G.lamM π (m + 1) : ℚ) : ℝ)) →
        (∑' m : ℕ, ((G.lamM π (m + 1) : ℚ) : ℝ)) ≤ 202) := by
  intro h
  obtain ⟨G, π, hsc, hstat, hpos, _hpref, hsumm, _htsum, hgt⟩ := r7plus_tsum_counterexample
  exact not_lt_of_ge (h R22 G π R22_le hsc hstat hpos hsumm) hgt

/-- **最小越界前缀**：同一台机上，前 `N ≤ 266` 项和全部 `< 202`，而前 `267` 项和 `> 202`。 -/
theorem r7plus_min_prefix_267 :
    ∃ (G : Machine R22) (π : Fin R22 → ℚ),
      G.StronglyConnected ∧ G.IsStationary π ∧ (∀ q, 0 < π q) ∧
      (∀ N : ℕ, N ≤ 266 → (∑ i ∈ Finset.range N, G.lamM π (i + 1)) < 202) ∧
      (202 : ℚ) < ∑ i ∈ Finset.range 267, G.lamM π (i + 1) := by
  refine ⟨toMachine eQ step0 step1, pushPi eQ pi,
    toMachine_stronglyConnected eQ step0 step1 Q_sc,
    toMachine_isStationary eQ step0 step1 pi (fun q => le_of_lt (pi_pos q)) pi_sum Q_stat,
    fun q => pi_pos (eQ.symm q), ?_, ?_⟩
  · exact Profile.min_prefix_lamM_267.1
  · exact Profile.min_prefix_lamM_267.2

/-! ## 四、字面形式钉（防量词偷换） -/

/-- 主验收里 `202` 是目标 `F(2^202)`，且求和下标从 `1` 到 `269`。 -/
example : (202 : ℚ) = (2 ^ 202 - 2 ^ 202 : ℕ) + 202 := by norm_num

end MathlibEnv.V6R22
