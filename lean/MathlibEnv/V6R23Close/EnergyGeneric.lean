/-
# MathlibEnv.V6R23Close.EnergyGeneric

V6R23 终审收尾 E 增量：`PLAN §2.3` 的“新捷径”里那段**与具体机器无关**的代数恒等式。

同步机逐滞后下界 `SyncMachineLower` 的证明卡在两处：
(a) 定位读头 `g` 的 `h1`/`hstep`（组合部分，须逐构造子展开）；
(b) 由 `h1`/`hstep` 推出能量递推与损失预算（代数部分）。

本文件把 (b) 完全**通用化**：对任意有限状态两字母链 `(s0, s1, π)` 证明

* `half_preMass_sq`：`∑_p (π_p/2)[G(s0 p)² + G(s1 p)²] = ∑_q π_q G(q)²`（只需平稳性）；
* `stepLoss_zero`：首步 `π·g = QU π`、`∑π = 1` 时
  `1 − ∑π(g)² = ∑_p (π_p/2)[(1 − g(s1 p))² + (−1 − g(s0 p))²]`；
* `stepLoss_two`：`π·g q = QAdvance (π·f) q` 时
  `∑π f² − ∑π g² = ∑_p (π_p/2)[(f p − g(s0 p))² + (f p − g(s1 p))²]`；
* `energy_telescope`：`E M = E 0 − ∑_{t<M} L_t`。

于是“只算哪一步损失了平方”从经验做法变成机检恒等式；剩下只是组合计数
（哪些边损失、损失多少），不必再重复展开平方与交叉项。

本文件不使用占位证明或非安全特性。
-/
import Mathlib
import MathlibEnv.V6R22.Rate

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R23Close

open MathlibEnv.V6R21 (Machine)
open MathlibEnv.V6R22

namespace EnergyGeneric

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-! ## 一、前驱质量与求和搬运 -/

/-- **求和展开**：逐点 `F = a + b - c + d` 时，和也按同一组合展开。 -/
lemma sum_four_expand {ι : Type*} [Fintype ι] (F a b c d : ι → ℚ)
    (h : ∀ i, F i = a i + b i - c i + d i) :
    (∑ i, F i) = (∑ i, a i) + (∑ i, b i) - (∑ i, c i) + (∑ i, d i) := by
  rw [Finset.sum_congr rfl fun i _ => h i]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- **求和展开（三项）**：逐点 `F = a - b + c`。 -/
lemma sum_three_expand {ι : Type*} [Fintype ι] (F a b c : ι → ℚ)
    (h : ∀ i, F i = a i - b i + c i) :
    (∑ i, F i) = (∑ i, a i) - (∑ i, b i) + (∑ i, c i) := by
  rw [Finset.sum_congr rfl fun i _ => h i]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- 前驱质量 `A_s(q) = ∑_{p : s p = q} π p`。 -/
noncomputable def preMass (s : Q → Q) (π : Q → ℚ) (q : Q) : ℚ :=
  ∑ p, if s p = q then π p else 0

/-- 带权前驱质量 `∑_{p : s p = q} v p`。 -/
noncomputable def preMassV (s : Q → Q) (v : Q → ℚ) (q : Q) : ℚ :=
  ∑ p, if s p = q then v p else 0

/-- **求和搬运**：`∑_q (∑_{p : s p = q} F p) * G q = ∑_p F p * G (s p)`。 -/
lemma sum_preMassV_mul (s : Q → Q) (F G : Q → ℚ) :
    (∑ q, preMassV s F q * G q) = ∑ p, F p * G (s p) := by
  unfold preMassV
  have hswap : (∑ q, (∑ p, if s p = q then F p else 0) * G q)
      = ∑ p, (∑ q, (if s p = q then F p else 0) * G q) := by
    rw [← Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
  rw [hswap]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single (s p)]
  · simp
  · intro q _ hq
    rw [ite_eq_right (by exact Ne.symm hq : ¬ (s p = q)), zero_mul]
  · intro h; exact absurd (Finset.mem_univ (s p)) h

/-- `∑_p π_p * (if s p = q then 1 else 0)` 恰为前驱质量。 -/
lemma preMass_eq (s : Q → Q) (π : Q → ℚ) (q : Q) :
    (∑ p, π p * (if s p = q then (1 : ℚ) else 0)) = preMass s π q := by
  unfold preMass
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : s p = q <;> simp [h]

/-- **平稳性**化为前驱质量：`(A_{s0}(q) + A_{s1}(q)) / 2 = π q`。 -/
lemma preMass_stationary (s0 s1 : Q → Q) (π : Q → ℚ)
    (h : QIsStationary s0 s1 π) (q : Q) :
    (preMass s0 π q + preMass s1 π q) / 2 = π q := by
  have hq := h q
  rwa [preMass_eq s0 π q, preMass_eq s1 π q] at hq

/-- 单字母能量搬运：`∑_p (π_p/2)·G(s p)² = ∑_q (A_s(q)/2)·G(q)²`。 -/
lemma sum_half_preMass_sq (s : Q → Q) (π : Q → ℚ) (G : Q → ℚ) :
    (∑ p, π p / 2 * (G (s p)) ^ 2) = ∑ q, preMass s π q / 2 * (G q) ^ 2 := by
  have hkey := sum_preMassV_mul s (fun p => π p / 2) (fun q => (G q) ^ 2)
  rw [← hkey]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hsplit : preMassV s (fun p => π p / 2) q = preMass s π q / 2 := by
    unfold preMassV preMass
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : s p = q <;> simp [h]
  rw [hsplit]

/-- **双字母平方项之和等于能量**（只需平稳性）。 -/
theorem half_preMass_sq (s0 s1 : Q → Q) (π : Q → ℚ)
    (h : QIsStationary s0 s1 π) (G : Q → ℚ) :
    (∑ p, π p / 2 * ((G (s0 p)) ^ 2 + (G (s1 p)) ^ 2))
      = ∑ q, π q * (G q) ^ 2 := by
  have hmerge : (∑ p, π p / 2 * ((G (s0 p)) ^ 2 + (G (s1 p)) ^ 2))
      = (∑ p, π p / 2 * (G (s0 p)) ^ 2) + (∑ p, π p / 2 * (G (s1 p)) ^ 2) := by
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hmerge, sum_half_preMass_sq s0 π G, sum_half_preMass_sq s1 π G]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hstat := preMass_stationary s0 s1 π h q
  calc preMass s0 π q / 2 * (G q) ^ 2 + preMass s1 π q / 2 * (G q) ^ 2
      = ((preMass s0 π q + preMass s1 π q) / 2) * (G q) ^ 2 := by ring
    _ = π q * (G q) ^ 2 := by rw [hstat]

/-! ## 二、首步（`QU` 版） -/

/-- 单字母交叉项搬运：`∑_p π_p·g(s p) = ∑_q A_s(q)·g q`。 -/
lemma sum_pre_mul_eq (s : Q → Q) (π : Q → ℚ) (g : Q → ℚ) :
    (∑ p, π p * g (s p)) = ∑ q, preMass s π q * g q := by
  have h := sum_preMassV_mul s (fun p => π p) g
  rw [← h]
  rfl

/-- **首步能量恒等式**：首步读头由 `QU` 给出（`π·g = QU π`），输入符号取 `±1`，
则 `1 − E₁ = ∑_p (π_p/2)[(1 − g(s1 p))² + (−1 − g(s0 p))²]`。 -/
theorem stepLoss_zero (s0 s1 : Q → Q) (π : Q → ℚ) (g : Q → ℚ)
    (hstat : QIsStationary s0 s1 π) (hsum : (∑ q, π q) = 1)
    (h1 : ∀ q, QU s0 s1 π q = π q * g q) :
    (1 : ℚ) - (∑ q, π q * (g q) ^ 2) =
      (∑ p, π p / 2 * (((1 : ℚ) - g (s1 p)) ^ 2 + ((-1 : ℚ) - g (s0 p)) ^ 2)) := by
  -- 由 `h1` 得每点前驱质量差
  have hdiff : ∀ q, preMass s0 π q - preMass s1 π q = -2 * (π q * g q) := by
    intro q
    have hq := h1 q
    unfold QU at hq
    unfold preMass
    linarith [hq]
  -- 逐点展开后求和
  have hpt : ∀ p : Q,
      π p / 2 * (((1 : ℚ) - g (s1 p)) ^ 2 + ((-1 : ℚ) - g (s0 p)) ^ 2)
        = π p / 2 * (2 : ℚ) + π p * g (s0 p) - π p * g (s1 p)
          + π p / 2 * ((g (s0 p)) ^ 2 + (g (s1 p)) ^ 2) := by
    intro p; ring
  have hconst : (∑ p, π p / 2 * (2 : ℚ)) = 1 := by
    have : (∑ p, π p / 2 * (2 : ℚ)) = ∑ p, π p := by
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    rw [this, hsum]
  have hA0 : (∑ p, π p * g (s0 p)) = ∑ q, preMass s0 π q * g q :=
    sum_pre_mul_eq s0 π g
  have hA1 : (∑ p, π p * g (s1 p)) = ∑ q, preMass s1 π q * g q :=
    sum_pre_mul_eq s1 π g
  have hlast : (∑ p, π p / 2 * ((g (s0 p)) ^ 2 + (g (s1 p)) ^ 2))
      = ∑ q, π q * (g q) ^ 2 := half_preMass_sq s0 s1 π hstat g
  -- 交叉项之差
  have hAD : (∑ q, preMass s0 π q * g q) - (∑ q, preMass s1 π q * g q)
      = -2 * (∑ q, π q * (g q) ^ 2) := by
    have hsplit : (∑ q, preMass s0 π q * g q) - (∑ q, preMass s1 π q * g q)
        = ∑ q, (preMass s0 π q - preMass s1 π q) * g q := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      ring
    rw [hsplit]
    calc (∑ q, (preMass s0 π q - preMass s1 π q) * g q)
        = ∑ q, (-2 * (π q * g q)) * g q := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [hdiff q]
      _ = -2 * (∑ q, π q * (g q) ^ 2) := by
          rw [Finset.mul_sum]
          refine Eq.symm ?_
          refine Finset.sum_congr rfl fun q _ => ?_
          ring
  -- 求和：用展开引理
  have hfin := sum_four_expand
    (fun p => π p / 2 * (((1 : ℚ) - g (s1 p)) ^ 2 + ((-1 : ℚ) - g (s0 p)) ^ 2))
    (fun p => π p / 2 * (2 : ℚ)) (fun p => π p * g (s0 p)) (fun p => π p * g (s1 p))
    (fun p => π p / 2 * ((g (s0 p)) ^ 2 + (g (s1 p)) ^ 2)) hpt
  rw [hfin, hconst, hA0, hA1, hlast]
  -- 交叉项：`A0 - A1 = -2 E_g`
  have hc : (∑ q, preMass s0 π q * g q) - (∑ q, preMass s1 π q * g q)
      = -2 * (∑ q, π q * (g q) ^ 2) := by
    have hsplit : (∑ q, preMass s0 π q * g q) - (∑ q, preMass s1 π q * g q)
        = ∑ q, (preMass s0 π q - preMass s1 π q) * g q := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      ring
    rw [hsplit]
    calc (∑ q, (preMass s0 π q - preMass s1 π q) * g q)
        = ∑ q, (-2 * (π q * g q)) * g q := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [hdiff q]
      _ = -2 * (∑ q, π q * (g q) ^ 2) := by
          rw [Finset.mul_sum]
          refine Eq.symm ?_
          refine Finset.sum_congr rfl fun q _ => ?_
          ring
  linarith [hc]

/-! ## 三、后续步（`QAdvance` 版） -/

/-- **单步能量恒等式**：若 `π·g = QAdvance (π·f)`，则
`E_f − E_g = ∑_p (π_p/2)[(f p − g(s0 p))² + (f p − g(s1 p))²]`。 -/
theorem stepLoss_two (s0 s1 : Q → Q) (π : Q → ℚ) (f g : Q → ℚ)
    (hstat : QIsStationary s0 s1 π)
    (hrec : ∀ q, QAdvance s0 s1 (fun p => π p * f p) q = π q * g q) :
    (∑ q, π q * (f q) ^ 2) - (∑ q, π q * (g q) ^ 2) =
      (∑ p, π p / 2 * ((f p - g (s0 p)) ^ 2 + (f p - g (s1 p)) ^ 2)) := by
  -- 由 `hrec` 得每点前驱质量之和
  have hsum2 : ∀ q, preMassV s0 (fun p => π p * f p) q
      + preMassV s1 (fun p => π p * f p) q = 2 * (π q * g q) := by
    intro q
    have hq := hrec q
    unfold QAdvance at hq
    unfold preMassV
    linarith [hq]
  -- 交叉项：`∑_p π_p f_p (g(s0 p) + g(s1 p)) = 2 E_g`
  have hX : (∑ p, π p * f p * (g (s0 p) + g (s1 p)))
      = 2 * (∑ q, π q * (g q) ^ 2) := by
    have hsplit : (∑ p, π p * f p * (g (s0 p) + g (s1 p)))
        = (∑ p, π p * f p * g (s0 p)) + (∑ p, π p * f p * g (s1 p)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    have hB0 : (∑ p, π p * f p * g (s0 p))
        = ∑ q, preMassV s0 (fun p => π p * f p) q * g q :=
      (sum_preMassV_mul s0 (fun p => π p * f p) g).symm
    have hB1 : (∑ p, π p * f p * g (s1 p))
        = ∑ q, preMassV s1 (fun p => π p * f p) q * g q :=
      (sum_preMassV_mul s1 (fun p => π p * f p) g).symm
    rw [hsplit, hB0, hB1]
    calc (∑ q, preMassV s0 (fun p => π p * f p) q * g q)
          + (∑ q, preMassV s1 (fun p => π p * f p) q * g q)
        = ∑ q, (preMassV s0 (fun p => π p * f p) q * g q
            + preMassV s1 (fun p => π p * f p) q * g q) := by
          rw [Finset.sum_add_distrib]
      _ = ∑ q, (preMassV s0 (fun p => π p * f p) q
            + preMassV s1 (fun p => π p * f p) q) * g q := by
          refine Finset.sum_congr rfl fun q _ => ?_
          ring
      _ = ∑ q, (2 * (π q * g q)) * g q := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [hsum2 q]
      _ = 2 * (∑ q, π q * (g q) ^ 2) := by
          rw [Finset.mul_sum]
          refine Eq.symm ?_
          refine Finset.sum_congr rfl fun q _ => ?_
          ring
  -- 平方项
  have hEf : (∑ p, π p / 2 * ((f p) ^ 2 + (f p) ^ 2)) = ∑ p, π p * (f p) ^ 2 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have hlast : (∑ p, π p / 2 * ((g (s0 p)) ^ 2 + (g (s1 p)) ^ 2))
      = ∑ q, π q * (g q) ^ 2 := half_preMass_sq s0 s1 π hstat g
  -- 逐点展开
  have hpt : ∀ p : Q,
      π p / 2 * ((f p - g (s0 p)) ^ 2 + (f p - g (s1 p)) ^ 2)
        = π p / 2 * ((f p) ^ 2 + (f p) ^ 2) - π p * f p * (g (s0 p) + g (s1 p))
          + π p / 2 * ((g (s0 p)) ^ 2 + (g (s1 p)) ^ 2) := by
    intro p; ring
  -- 逐点展开后合并成单和
  have hfin := sum_three_expand
    (fun p => π p / 2 * ((f p - g (s0 p)) ^ 2 + (f p - g (s1 p)) ^ 2))
    (fun p => π p / 2 * ((f p) ^ 2 + (f p) ^ 2))
    (fun p => π p * f p * (g (s0 p) + g (s1 p)))
    (fun p => π p / 2 * ((g (s0 p)) ^ 2 + (g (s1 p)) ^ 2)) hpt
  rw [hfin, hEf, hX, hlast]
  ring

/-! ## 四、望远镜求和 -/

/-- **望远镜**：若每步损失满足 `E t − E (t+1) = L t`，则 `E M = E 0 − ∑_{t<M} L t`。 -/
theorem energy_telescope (E L : ℕ → ℚ) (hstep : ∀ t, E t - E (t + 1) = L t) (M : ℕ) :
    E M = E 0 - ∑ t ∈ Finset.range M, L t := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Finset.sum_range_succ]
      have h := hstep M
      linarith [ih, h]

end EnergyGeneric

end MathlibEnv.V6R23Close

