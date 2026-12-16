/-
# MathlibEnv.V6R22.SpecGram

R22 Spectrum 组（续）：Gram 非对角、组合任务、任意 `A` 的 `e_A`/正确率/互信息。
依赖 `MathlibEnv.V6R22.Spec40` 的状态机、平稳律与 parity law；不重复声明 Spec40 中的名字。
-/
import MathlibEnv.V6R22.Spec40

set_option linter.unusedSectionVars false

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R22


/-! ## 六、Gram 非对角与组合任务 -/

section Gram

/-- Gram 矩阵元 `G(A,B) = E[Z_A Z_B]`。 -/
def gramZ (m : Fin 16 → Fin 8) (A B : Finset ℕ) : ℚ :=
  ∑ q : SpecSt m, specPi m q * (zVal m A q * zVal m B q)

theorem bitSign_eq_bsign (n i : ℕ) : bitSign n i = (bsign n i : ℚ) := by
  unfold bitSign bsign
  split_ifs <;> norm_num

theorem g4_zero (w : Fin 16) : g4 0 w = 1 := by
  unfold g4 g4I
  norm_num

theorem g4_one (w : Fin 16) : g4 1 w = bitSign w.val 0 := by
  have hI : g4I 1 w = bsign w.val 0 := by unfold g4I; norm_num
  unfold g4
  rw [hI, bitSign_eq_bsign]

theorem gMask_one (s : Fin 8) : gMask 1 s = bitSign s.val 0 := by
  have hI : gMaskI 1 s = bsign s.val 0 := by unfold gMaskI; norm_num
  unfold gMask
  rw [hI, bitSign_eq_bsign]

/-- `zVal {5}` 在 `mkSt m w s` 上的值。 -/
theorem zVal_5_mkSt (m : Fin 16 → Fin 8) (w : Fin 16) (s : Fin 8) :
    zVal m ({5} : Finset ℕ) (mkSt m w s)
      = (if condS m 1 w then bitSign s.val 0 else 0) := by
  rw [zVal_mkSt]
  have hnot : ¬ isHigh ({5} : Finset ℕ) := by decide
  have hlow : lowMask ({5} : Finset ℕ) = 0 := by decide
  have hlag : lagMask ({5} : Finset ℕ) = 1 := by decide
  simp only [hnot, hlow, hlag, g4_zero, gMask_one, if_false, one_mul]

/-- `zVal {1,5}` 在 `mkSt m w s` 上的值。 -/
theorem zVal_15_mkSt (m : Fin 16 → Fin 8) (w : Fin 16) (s : Fin 8) :
    zVal m ({1, 5} : Finset ℕ) (mkSt m w s)
      = (if condS m 1 w then bitSign w.val 0 * bitSign s.val 0 else 0) := by
  rw [zVal_mkSt]
  have hnot : ¬ isHigh ({1, 5} : Finset ℕ) := by decide
  have hlow : lowMask ({1, 5} : Finset ℕ) = 1 := by decide
  have hlag : lagMask ({1, 5} : Finset ℕ) = 1 := by decide
  simp only [hnot, hlow, hlag, g4_one, gMask_one, if_false]

/-- 两个读头乘积在 `mkSt m w s` 上的值：`condS` 成立时等于 `w` 的最低位符号。 -/
theorem zVal_5_15_product (m : Fin 16 → Fin 8) (w : Fin 16) (s : Fin 8) :
    zVal m ({5} : Finset ℕ) (mkSt m w s) * zVal m ({1, 5} : Finset ℕ) (mkSt m w s)
      = (if condS m 1 w then bitSign w.val 0 else 0) := by
  rw [zVal_5_mkSt, zVal_15_mkSt]
  have hs : bitSign s.val 0 * bitSign s.val 0 = 1 := by
    unfold bitSign; split_ifs <;> norm_num
  by_cases hc : condS m 1 w
  · rw [if_pos hc, if_pos hc, if_pos hc]
    calc bitSign s.val 0 * (bitSign w.val 0 * bitSign s.val 0)
        = bitSign w.val 0 * (bitSign s.val 0 * bitSign s.val 0) := by ring
      _ = bitSign w.val 0 := by rw [hs, mul_one]
  · rw [if_neg hc, if_neg hc, if_neg hc]; norm_num

/-- 对保存位 `s` 求和后，只有一个列因子。 -/
theorem sum_s_zVal_product (m : Fin 16 → Fin 8) (w : Fin 16) :
    (∑ s : Fin 8, zVal m ({5} : Finset ℕ) (mkSt m w s) * zVal m ({1, 5} : Finset ℕ) (mkSt m w s))
      = (if condS m 1 w then 8 * bitSign w.val 0 else 0) := by
  rw [Finset.sum_congr rfl (fun s _ => zVal_5_15_product m w s)]
  by_cases hc : condS m 1 w
  · rw [if_pos hc, if_pos hc, sum_const_fin8]
  · rw [if_neg hc, if_neg hc]; simp

/-- 交叉项化为 16 个列符号和。 -/
theorem gramZ_5_15 (m : Fin 16 → Fin 8)
    (hpi : ∀ q : SpecSt m, specPi m q = (fiberCard m q : ℚ) / 128) :
    gramZ m ({5} : Finset ℕ) ({1, 5} : Finset ℕ)
      = (1 / 16) * (∑ w : Fin 16, (if condS m 1 w then bitSign w.val 0 else 0)) := by
  unfold gramZ
  rw [sum_pi_mul_of m hpi]
  rw [sum_obs_eq_pair m (fun q => zVal m ({5} : Finset ℕ) q * zVal m ({1, 5} : Finset ℕ) q)]
  rw [Finset.sum_congr rfl (fun w _ => sum_s_zVal_product m w)]
  rw [show (∑ w : Fin 16, (if condS m 1 w then 8 * bitSign w.val 0 else 0))
      = 8 * (∑ w : Fin 16, (if condS m 1 w then bitSign w.val 0 else 0)) by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        by_cases hc : condS m 1 w <;> simp [hc]]
  ring

theorem signW_A :
    (∑ w : Fin 16, (if condS maskA 1 w then bitSign w.val 0 else 0)) = 2 := by
  have hI : (∑ w : Fin 16, (if condS maskA 1 w then bsign w.val 0 else 0 : ℤ)) = 2 := by
    decide
  have hcast : ((∑ w : Fin 16, (if condS maskA 1 w then bsign w.val 0 else 0 : ℤ)) : ℚ) = 2 := by
    exact_mod_cast hI
  push_cast at hcast
  trans (∑ x : Fin 16, (if condS maskA 1 x then (bsign x.val 0 : ℚ) else 0))
  · refine Finset.sum_congr rfl (fun w _ => ?_)
    by_cases hc : condS maskA 1 w
    · rw [if_pos hc, if_pos hc]; exact bitSign_eq_bsign w.val 0
    · rw [if_neg hc, if_neg hc]
  · exact hcast

theorem signW_B :
    (∑ w : Fin 16, (if condS maskB 1 w then bitSign w.val 0 else 0)) = 0 := by
  have hI : (∑ w : Fin 16, (if condS maskB 1 w then bsign w.val 0 else 0 : ℤ)) = 0 := by
    decide
  have hcast : ((∑ w : Fin 16, (if condS maskB 1 w then bsign w.val 0 else 0 : ℤ)) : ℚ) = 0 := by
    exact_mod_cast hI
  push_cast at hcast
  trans (∑ x : Fin 16, (if condS maskB 1 x then (bsign x.val 0 : ℚ) else 0))
  · refine Finset.sum_congr rfl (fun w _ => ?_)
    by_cases hc : condS maskB 1 w
    · rw [if_pos hc, if_pos hc]; exact bitSign_eq_bsign w.val 0
    · rw [if_neg hc, if_neg hc]
  · exact hcast

/-- **Gram 非对角分离**：`G_甲({5},{1,5}) = 1/8`，`G_乙({5},{1,5}) = 0`。 -/
theorem spec40_gram_offdiag :
    gramZ maskA ({5} : Finset ℕ) ({1, 5} : Finset ℕ) = 1 / 8 ∧
    gramZ maskB ({5} : Finset ℕ) ({1, 5} : Finset ℕ) = 0 := by
  constructor
  · rw [gramZ_5_15 maskA spec40_pi_eq_fiber_A, signW_A]; norm_num
  · rw [gramZ_5_15 maskB spec40_pi_eq_fiber_B, signW_B]; norm_num

/-! ### 6.1 对角元 `e_A`、最优猜对率、互信息 -/

/-- `Z_A` 只取 `1, -1, 0`。 -/
theorem spec40_zVal_pm_or_zero (m : Fin 16 → Fin 8) (A : Finset ℕ) (q : SpecSt m) :
    zVal m A q = 1 ∨ zVal m A q = -1 ∨ zVal m A q = 0 := by
  unfold zVal
  by_cases hout : isHigh A
  · right; right; simp [hout]
  · by_cases hc : (lagMask A).val &&& (7 - (m q.1.1).val) = 0
    · simp only [hout, if_false, hc, if_true]
      rcases g4_eq_pm (lowMask A) q.1.1 with h1 | h1 <;>
        rcases gMask_eq_pm (lagMask A) q.1.2 with h2 | h2 <;>
        rw [h1, h2] <;> norm_num
    · right; right; simp [hout, hc]

theorem specPi_sum_of (m : Fin 16 → Fin 8)
    (hpi : ∀ q : SpecSt m, specPi m q = (fiberCard m q : ℚ) / 128) :
    (∑ q : SpecSt m, specPi m q) = 1 := by
  have h := sum_fiberCard m
  calc (∑ q : SpecSt m, specPi m q)
      = ∑ q : SpecSt m, (fiberCard m q : ℚ) / 128 := by
        refine Finset.sum_congr rfl (fun q _ => ?_); exact hpi q
    _ = ((∑ q : SpecSt m, fiberCard m q : ℕ) : ℚ) / 128 := by
        rw [← Finset.sum_div, ← Nat.cast_sum]
    _ = 1 := by rw [h]; norm_num

/-- `e_A = E[Z_A²]`。 -/
def eZ (m : Fin 16 → Fin 8) (A : Finset ℕ) : ℚ := gramZ m A A

/-- `e_A = pLag`（从而两机相同）。 -/
theorem spec40_eZ_eq (m : Fin 16 → Fin 8)
    (hpi : ∀ q : SpecSt m, specPi m q = (fiberCard m q : ℚ) / 128)
    (A : Finset ℕ) (hA : A.Nonempty) : eZ m A = pLag m A := by
  unfold eZ gramZ
  have hsq : ∀ q : SpecSt m, zVal m A q * zVal m A q
      = (if zVal m A q = 1 then (1 : ℚ) else 0) + (if zVal m A q = -1 then (1 : ℚ) else 0) := by
    intro q
    rcases spec40_zVal_pm_or_zero m A q with h | h | h <;> rw [h] <;> norm_num
  rw [Finset.sum_congr rfl (fun q _ => by rw [hsq q])]
  simp only [mul_add]
  rw [Finset.sum_add_distrib]
  have h1 : (∑ q : SpecSt m, specPi m q * (if zVal m A q = 1 then (1 : ℚ) else 0))
      = probZ m A 1 := rfl
  have hm1 : (∑ q : SpecSt m, specPi m q * (if zVal m A q = -1 then (1 : ℚ) else 0))
      = probZ m A (-1) := rfl
  rw [h1, hm1, (spec40_parity_law m hpi A hA).1, (spec40_parity_law m hpi A hA).2.1]
  ring

theorem spec40_eZ_eq_A (A : Finset ℕ) (hA : A.Nonempty) :
    eZ maskA A = pLag maskA A :=
  spec40_eZ_eq maskA spec40_pi_eq_fiber_A A hA

theorem spec40_eZ_eq_B (A : Finset ℕ) (hA : A.Nonempty) :
    eZ maskB A = pLag maskB A :=
  spec40_eZ_eq maskB spec40_pi_eq_fiber_B A hA

/-- 两机所有 `e_A` 相同。 -/
theorem spec40_eZ_eq_both (A : Finset ℕ) (hA : A.Nonempty) :
    eZ maskA A = eZ maskB A := by
  rw [spec40_eZ_eq_A A hA, spec40_eZ_eq_B A hA, spec40_pLag_eq A]

/-- 最优猜对率：`(1/2) Σ_q π(q)(1 + |Z_A(q)|) = (1 + pLag)/2`。 -/
def optAccZ (m : Fin 16 → Fin 8) (A : Finset ℕ) : ℚ :=
  ∑ q : SpecSt m, specPi m q * ((1 + |zVal m A q|) / 2)

theorem spec40_optAccZ_eq (m : Fin 16 → Fin 8)
    (hpi : ∀ q : SpecSt m, specPi m q = (fiberCard m q : ℚ) / 128)
    (A : Finset ℕ) (hA : A.Nonempty) : optAccZ m A = (1 + pLag m A) / 2 := by
  unfold optAccZ
  have habs : ∀ q : SpecSt m, |zVal m A q|
      = (if zVal m A q = 1 then (1 : ℚ) else 0) + (if zVal m A q = -1 then (1 : ℚ) else 0) := by
    intro q
    rcases spec40_zVal_pm_or_zero m A q with h | h | h <;> rw [h] <;> norm_num
  have hterm : ∀ q : SpecSt m, specPi m q * ((1 + |zVal m A q|) / 2)
      = specPi m q / 2
        + (specPi m q * (if zVal m A q = 1 then (1 : ℚ) else 0)
           + specPi m q * (if zVal m A q = -1 then (1 : ℚ) else 0)) / 2 := by
    intro q; rw [habs q]; ring
  rw [Finset.sum_congr rfl (fun q _ => hterm q)]
  rw [Finset.sum_add_distrib]
  have hsum : (∑ q : SpecSt m, specPi m q / 2) = 1 / 2 := by
    rw [← Finset.sum_div, specPi_sum_of m hpi]
  have hsecond : (∑ q : SpecSt m,
      (specPi m q * (if zVal m A q = 1 then (1 : ℚ) else 0)
       + specPi m q * (if zVal m A q = -1 then (1 : ℚ) else 0)) / 2)
      = pLag m A / 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    have h1 : (∑ q : SpecSt m, specPi m q * (if zVal m A q = 1 then (1 : ℚ) else 0))
        = probZ m A 1 := rfl
    have hm1 : (∑ q : SpecSt m, specPi m q * (if zVal m A q = -1 then (1 : ℚ) else 0))
        = probZ m A (-1) := rfl
    rw [h1, hm1, (spec40_parity_law m hpi A hA).1, (spec40_parity_law m hpi A hA).2.1]
    ring
  rw [hsum, hsecond]; ring

theorem spec40_optAccZ_eq_both (A : Finset ℕ) (hA : A.Nonempty) :
    optAccZ maskA A = optAccZ maskB A := by
  rw [spec40_optAccZ_eq maskA spec40_pi_eq_fiber_A A hA,
    spec40_optAccZ_eq maskB spec40_pi_eq_fiber_B A hA, spec40_pLag_eq A]

/-- 奇偶任务 `χ_A` 的条件熵（bit）：`Σ_q π(q) h_2((1+Z_A(q))/2)`。 -/
noncomputable def condEntropyChi (m : Fin 16 → Fin 8) (A : Finset ℕ) : ℝ :=
  ∑ q : SpecSt m, (specPi m q : ℝ) * hBin ((1 + (zVal m A q : ℝ)) / 2)

/-- `H(χ_A | Q) = 1 - pLag` bit（`Z_A=0` 时完全未知，否则完全确定）。 -/
theorem spec40_condEntropyChi_eq (m : Fin 16 → Fin 8)
    (hpi : ∀ q : SpecSt m, specPi m q = (fiberCard m q : ℚ) / 128)
    (A : Finset ℕ) (hA : A.Nonempty) :
    condEntropyChi m A = ((1 - pLag m A : ℚ) : ℝ) := by
  unfold condEntropyChi
  have hterm : ∀ q : SpecSt m,
      hBin ((1 + (zVal m A q : ℝ)) / 2) = (if zVal m A q = 0 then (1 : ℝ) else 0) := by
    intro q
    rcases spec40_zVal_pm_or_zero m A q with h | h | h
    · rw [h]; norm_num; exact hBin_one
    · rw [h]; norm_num; exact hBin_zero
    · rw [h]; norm_num; exact hBin_half
  rw [Finset.sum_congr rfl (fun q _ => by rw [hterm q])]
  have h0 : (∑ q : SpecSt m, (specPi m q : ℝ) * (if zVal m A q = 0 then (1 : ℝ) else 0))
      = ((probZ m A 0 : ℚ) : ℝ) := by
    unfold probZ
    push_cast
    refine Finset.sum_congr rfl (fun q _ => ?_)
    by_cases h : zVal m A q = 0 <;> simp [h]
  rw [h0, (spec40_parity_law m hpi A hA).2.2]

/-- 互信息 `I(χ_A; Q)`（bit）。

* `0 ∉ A`（题书原义，含 `A` 有 `≥ 8` 滞后）：`χ_A` 是公平位乘积，`H(χ_A) = 1`，故
  `I = H(χ_A) - H(χ_A|Q) = 1 - condEntropyChi`；`condEntropyChi = 1 - pLag`，所以 `I = pLag`
  （`≥ 8` 时 `pLag=0, I=0`）。
* `0 ∈ A`：模型没有 `S_0`；`chiA` 总化为 0（见 `SpecBridge.lean`），这里把 `zVal=0` 解释为
  “未知公平位”的约定，从而 `condEntropyChi = 1`、`I = 1 - 1 = 0`。该约定下熵分解
  `H(χ_A)=0, H(χ_A|Q)=0` 不逐项成立，但 `I` 的值仍为 0，等于 `pLag=0`，且两机相等；
  因此下面的恒等式 `mutualInfoChi = pLag` 对所有非空 `A` 成立，`0 ∉ A` 时是真正的互信息。
-/
noncomputable def mutualInfoChi (m : Fin 16 → Fin 8) (A : Finset ℕ) : ℝ :=
  1 - condEntropyChi m A

theorem spec40_mutualInfoChi_eq (m : Fin 16 → Fin 8)
    (hpi : ∀ q : SpecSt m, specPi m q = (fiberCard m q : ℚ) / 128)
    (A : Finset ℕ) (hA : A.Nonempty) :
    mutualInfoChi m A = (pLag m A : ℝ) := by
  unfold mutualInfoChi
  rw [spec40_condEntropyChi_eq m hpi A hA]
  push_cast
  ring

theorem spec40_mutualInfoChi_eq_both (A : Finset ℕ) (hA : A.Nonempty) :
    mutualInfoChi maskA A = mutualInfoChi maskB A := by
  rw [spec40_mutualInfoChi_eq maskA spec40_pi_eq_fiber_A A hA,
    spec40_mutualInfoChi_eq maskB spec40_pi_eq_fiber_B A hA, spec40_pLag_eq A]

/-- **同分成绩单**：任意非空 `A`，两机的 `e_A`、最优猜对率、互信息全同。 -/
theorem spec40_same_scorecard (A : Finset ℕ) (hA : A.Nonempty) :
    eZ maskA A = eZ maskB A ∧
    optAccZ maskA A = optAccZ maskB A ∧
    mutualInfoChi maskA A = mutualInfoChi maskB A ∧
    probZ maskA A 1 = probZ maskB A 1 ∧
    probZ maskA A (-1) = probZ maskB A (-1) ∧
    probZ maskA A 0 = probZ maskB A 0 := by
  have hl := spec40_all_parity_laws A hA
  exact ⟨spec40_eZ_eq_both A hA, spec40_optAccZ_eq_both A hA,
    spec40_mutualInfoChi_eq_both A hA, hl.1, hl.2.1, hl.2.2⟩

/-- 组合任务 `f = χ_{5} + χ_{1,5}` 的得分 `E[(E[f|Q])²]`。 -/
def combinedScore (m : Fin 16 → Fin 8) : ℚ :=
  ∑ q : SpecSt m, specPi m q * (zVal m ({5} : Finset ℕ) q + zVal m ({1, 5} : Finset ℕ) q) ^ 2

theorem combinedScore_expand (m : Fin 16 → Fin 8) :
    combinedScore m
      = eZ m ({5} : Finset ℕ) + 2 * gramZ m ({5} : Finset ℕ) ({1, 5} : Finset ℕ)
        + eZ m ({1, 5} : Finset ℕ) := by
  unfold combinedScore eZ gramZ
  have hterm : ∀ q : SpecSt m,
      specPi m q * (zVal m ({5} : Finset ℕ) q + zVal m ({1, 5} : Finset ℕ) q) ^ 2
        = specPi m q * (zVal m ({5} : Finset ℕ) q * zVal m ({5} : Finset ℕ) q)
          + 2 * (specPi m q * (zVal m ({5} : Finset ℕ) q * zVal m ({1, 5} : Finset ℕ) q))
          + specPi m q * (zVal m ({1, 5} : Finset ℕ) q * zVal m ({1, 5} : Finset ℕ) q) := by
    intro q; ring
  rw [Finset.sum_congr rfl (fun q _ => hterm q)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem pLag_5_A : pLag maskA ({5} : Finset ℕ) = 5 / 8 := by
  unfold pLag
  have hnot : ¬ isHigh ({5} : Finset ℕ) := by decide
  have hlag : lagMask ({5} : Finset ℕ) = 1 := by decide
  rw [if_neg hnot, hlag]
  have h := spec40_mLag_table
  rw [h.1]; norm_num

theorem pLag_15_A : pLag maskA ({1, 5} : Finset ℕ) = 5 / 8 := by
  unfold pLag
  have hnot : ¬ isHigh ({1, 5} : Finset ℕ) := by decide
  have hlag : lagMask ({1, 5} : Finset ℕ) = 1 := by decide
  rw [if_neg hnot, hlag]
  have h := spec40_mLag_table
  rw [h.1]; norm_num

theorem pLag_5_B : pLag maskB ({5} : Finset ℕ) = 5 / 8 := by
  rw [← spec40_pLag_eq ({5} : Finset ℕ)]; exact pLag_5_A

theorem pLag_15_B : pLag maskB ({1, 5} : Finset ℕ) = 5 / 8 := by
  rw [← spec40_pLag_eq ({1, 5} : Finset ℕ)]; exact pLag_15_A

theorem eZ_5_A : eZ maskA ({5} : Finset ℕ) = 5 / 8 := by
  rw [spec40_eZ_eq_A _ (by simp)]; exact pLag_5_A

theorem eZ_15_A : eZ maskA ({1, 5} : Finset ℕ) = 5 / 8 := by
  rw [spec40_eZ_eq_A _ (by simp)]; exact pLag_15_A

theorem eZ_5_B : eZ maskB ({5} : Finset ℕ) = 5 / 8 := by
  rw [spec40_eZ_eq_B _ (by simp)]; exact pLag_5_B

theorem eZ_15_B : eZ maskB ({1, 5} : Finset ℕ) = 5 / 8 := by
  rw [spec40_eZ_eq_B _ (by simp)]; exact pLag_15_B

/-- **组合任务分离**：同一组对角元 `e_{5}=e_{1,5}=5/8`，因非对角元不同，
`f = χ_{5} + χ_{1,5}` 的得分甲 `3/2`、乙 `5/4`。 -/
theorem spec40_combined_task :
    combinedScore maskA = 3 / 2 ∧ combinedScore maskB = 5 / 4 := by
  have hA := spec40_gram_offdiag
  constructor
  · rw [combinedScore_expand maskA, eZ_5_A, eZ_15_A, hA.1]; norm_num
  · rw [combinedScore_expand maskB, eZ_5_B, eZ_15_B, hA.2]; norm_num

/-- 汇总：Gram 非对角与组合任务。 -/
theorem spec40_gram_summary :
    (gramZ maskA ({5} : Finset ℕ) ({1, 5} : Finset ℕ) = 1 / 8 ∧
      gramZ maskB ({5} : Finset ℕ) ({1, 5} : Finset ℕ) = 0) ∧
    (eZ maskA ({5} : Finset ℕ) = 5 / 8 ∧ eZ maskB ({5} : Finset ℕ) = 5 / 8) ∧
    (eZ maskA ({1, 5} : Finset ℕ) = 5 / 8 ∧ eZ maskB ({1, 5} : Finset ℕ) = 5 / 8) ∧
    (combinedScore maskA = 3 / 2 ∧ combinedScore maskB = 5 / 4) :=
  ⟨spec40_gram_offdiag, ⟨eZ_5_A, eZ_5_B⟩, ⟨eZ_15_A, eZ_15_B⟩, spec40_combined_task⟩

end Gram

end MathlibEnv.V6R22
