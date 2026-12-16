/-
# MathlibEnv.V6R22.TierFinal

R22（题书 22 号）§5 缩小反例的最终组装：把
* `Tier`：126 位状态、转移、基数 `2^126`、平稳权、组装定理；
* `TierSC`：强连通 `tier_sc`；
* `TierRead`：读头 `g`、`h1`、`hstep`、`hscore_gt`
拼成旧接口 `Machine R` 上的 126 位越界反例。

当前 `TierStat` 的 j>0 部分已机检、j=0 封块层在收尾；因此先交付
「给定平稳律 `hstat` 的条件组装」`tier126_of_hstat`。`tier_stat` 完成后只需一行
`tier126_of_hstat TierStat.tier_stat` 即得无条件 `tier126_counterexample`。
-/
import Mathlib
import MathlibEnv.V6R21.Basic
import MathlibEnv.V6R22.Tier
import MathlibEnv.V6R22.TierStat
import MathlibEnv.V6R22.TierSC
import MathlibEnv.V6R22.TierRead
import MathlibEnv.V6R22.TierAlt
import MathlibEnv.V6R22.TierB

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R22

open MathlibEnv.V6R21 (Machine)

/-- **126 位反例（条件组装）**：若 Tier 机的平稳律已证，则存在 `R ≤ 2^126` 的强连通、
严格正平稳机，前 179 个滞后的一阶记忆和严格超过 `126`（`F(2^126)=126`）。 -/
theorem tier126_of_hstat
    (hstat : QIsStationary Tier.stepT0 Tier.stepT1 Tier.piT) :
    ∃ R : ℕ, 2 ≤ R ∧ R ≤ 2 ^ 126 ∧
      ∃ (G : Machine R) (π : Fin R → ℚ),
        G.StronglyConnected ∧ G.IsStationary π ∧ (∀ q, 0 < π q) ∧
        (126 : ℚ) < ∑ i ∈ Finset.range 179, G.lamM π (i + 1) := by
  exact Tier.tier126_of_components TierRead.g hstat TierSC.tier_sc
    TierRead.h1 TierRead.hstep TierRead.hscore_gt

/-- **126 位反例（无条件）**：`TierStat.tier_stat` 已证，故条件组装的平稳性假设被消去。 -/
theorem tier126_counterexample :
    ∃ R : ℕ, 2 ≤ R ∧ R ≤ 2 ^ 126 ∧
      ∃ (G : Machine R) (π : Fin R → ℚ),
        G.StronglyConnected ∧ G.IsStationary π ∧ (∀ q, 0 < π q) ∧
        (126 : ℚ) < ∑ i ∈ Finset.range 179, G.lamM π (i + 1) :=
  tier126_of_hstat TierStat.tier_stat

/-- **126 位反例的精确值**：恰好 `R = 2^126` 个状态，前 179 项和恰为 `3787/30 = 126 + 7/30`，
`167` 后全为零，且 `Λ(167) > 0`（实际最后非零滞后为 167）。 -/
theorem tier126_exact :
    ∃ (G : Machine (2 ^ 126)) (π : Fin (2 ^ 126) → ℚ),
      G.StronglyConnected ∧ G.IsStationary π ∧ (∀ q, 0 < π q) ∧
      (∑ i ∈ Finset.range 179, G.lamM π (i + 1) = 3787 / 30) ∧
      (∀ m : ℕ, 167 < m → G.lamM π m = 0) ∧
      0 < G.lamM π 167 := by
  refine ⟨toMachine Tier.eSt Tier.stepT0 Tier.stepT1, pushPi Tier.eSt Tier.piT,
    toMachine_stronglyConnected Tier.eSt Tier.stepT0 Tier.stepT1 TierSC.tier_sc,
    toMachine_isStationary Tier.eSt Tier.stepT0 Tier.stepT1 Tier.piT
      (fun q => le_of_lt (Tier.piT_pos q)) Tier.piT_sum TierStat.tier_stat,
    fun q => Tier.piT_pos (Tier.eSt.symm q),
    TierRead.tier_lamM_sum_eq, TierRead.tier_lamM_zero_after_168,
    TierRead.tier_lamM_167_pos⟩

/-- **A=59392 表（比甲少 5 个二进制位）的精确值**：`R = 29·2^121 < 2^126`，
前 179 项和恰为 `30247/240 = 126 + 7/240`，`166` 后全为零且 `Λ(166) > 0`
（实际最后非零滞后为 166）。这是「不到 `2^126` 态即可超过 126 分」的 Lean 无条件和。 -/
theorem tier126_alt_exact :
    ∃ (G : Machine (29 * 2 ^ 121)) (π : Fin (29 * 2 ^ 121) → ℚ),
      G.StronglyConnected ∧ G.IsStationary π ∧ (∀ q, 0 < π q) ∧
      (∑ i ∈ Finset.range 179, G.lamM π (i + 1) = 30247 / 240) ∧
      (∀ m : ℕ, 166 < m → G.lamM π m = 0) ∧
      0 < G.lamM π 166 := by
  refine ⟨toMachine TierAlt.eSt TierAlt.stepT0 TierAlt.stepT1, pushPi TierAlt.eSt TierAlt.piT,
    toMachine_stronglyConnected TierAlt.eSt TierAlt.stepT0 TierAlt.stepT1 TierAlt.tier_sc,
    toMachine_isStationary TierAlt.eSt TierAlt.stepT0 TierAlt.stepT1 TierAlt.piT
      (fun q => le_of_lt (TierAlt.piT_pos q)) TierAlt.piT_sum TierAlt.tier_stat,
    fun q => TierAlt.piT_pos (TierAlt.eSt.symm q),
    TierAlt.tier_alt_lamM_sum_eq, TierAlt.tier_lamM_zero_after_167,
    TierAlt.tier_lamM_166_pos⟩

/-- **乙表（A=49152）最小 R 反例**：`R = 3·2^124 < 2^126`，前 179 项和恰
`20083/160 = 251/2 + 3/160`，大于 `F(R)=251/2`；最后非零滞后 166。
这是族内最小 R 的 `C(R)=F(R)` 反例（搜索最优性仍为证书+全枚举，机器本身已 Lean 机检）。 -/
theorem tier_minR_counterexample :
    ∃ R : ℕ, 2 ≤ R ∧ R = 3 * 2 ^ 124 ∧
      ∃ (G : Machine R) (π : Fin R → ℚ),
        G.StronglyConnected ∧ G.IsStationary π ∧ (∀ q, 0 < π q) ∧
        (251 / 2 : ℚ) < ∑ i ∈ Finset.range 179, G.lamM π (i + 1) :=
  TierB.tier_minR_counterexample

/-- **乙表最小 R 反例的精确值**：`R = 3·2^124`、`M₁ = 20083/160`、`166` 后为零且 `Λ(166)>0`。 -/
theorem tier_minR_exact :
    ∃ (G : Machine (3 * 2 ^ 124)) (π : Fin (3 * 2 ^ 124) → ℚ),
      G.StronglyConnected ∧ G.IsStationary π ∧ (∀ q, 0 < π q) ∧
      (∑ i ∈ Finset.range 179, G.lamM π (i + 1) = 20083 / 160) ∧
      (∀ m : ℕ, 166 < m → G.lamM π m = 0) ∧
      0 < G.lamM π 166 :=
  TierB.tier_minR_exact

end MathlibEnv.V6R22
