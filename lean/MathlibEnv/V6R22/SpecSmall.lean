/-
# MathlibEnv.V6R22.SpecSmall

R22 Spectrum 组（加分项）：更小的 **Gram 非对角** 反例 Lean 化。

* `N = 32`：掩码族 `L=4, t=3`，允许的掩码 1,2（全部非空）：
  甲 `maskG32A = [1,2,1,...,1]`、乙 `maskG32B = [1,1,2,1,...,1]`；状态数 `16*2 = 32`。
  两台的所有 127 道（乃至任意非空 `A`）后验分布仍逐题相同，但
  `G_甲({6},{1,6}) = 1/16`、`G_乙({6},{1,6}) = -1/16`。
* `N = 17`：允许空掩码（mask 0 表示不保存旧位）：
  甲 `maskG17A = [1,0,...,0]`、乙 `maskG17B = [0,1,0,...,0]`；状态数 `2 + 15*1 = 17`。
  所有后验分布相同，但 `G_甲({5},{1,5}) = -1/16`、`G_乙({5},{1,5}) = 1/16`。

表来自 search 组见证（`search/witness_4_3_gram{32,17}.json`），本文件独立用 `decide` 验证
（另见 `runs/R22/spectrum/verify_small.py`，不 import search 代码）。复用 `Spec40` 的泛型定义
`SpecSt/obs/mkSt/nextSt/specPi/zVal/gramZ` 与 `SpecGram` 的 `g4_zero/g4_one/gMask_one` 等。
-/
import MathlibEnv.V6R22.SpecGram

set_option linter.unusedSectionVars false

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R22

/-! ## 一、四张掩码表与通用同步/强连通引理 -/

def maskG32A : Fin 16 → Fin 8 := ![1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def maskG32B : Fin 16 → Fin 8 := ![1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def maskG17A : Fin 16 → Fin 8 := ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def maskG17B : Fin 16 → Fin 8 := ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- 一般掩码表：一步相容 + 七位同步 ⇒ 强连通（`obs` 满射由 `obs_fetch`；`runAux_reach`）。 -/
theorem stronglyConnected_of_step_obs (m : Fin 16 → Fin 8)
    (hstep : ∀ (x : Fin 128) (b : Fin 2), nextSt m (obs m x) b = obs m (pushBit x b)) :
    QStronglyConnected (fun q : SpecSt m => nextSt m q 0) (fun q : SpecSt m => nextSt m q 1) := by
  intro p q
  have h := runAux_reach m p (fetchHist m q) 7
  have hx : runAux m p (fetchHist m q) 7 = q := by
    rw [← run7, run7_eq_obs m hstep p (fetchHist m q), obs_fetch]
  have h' : Relation.ReflTransGen
      (fun a b : SpecSt m => nextSt m a 0 = b ∨ nextSt m a 1 = b) p q := by
    rwa [hx] at h
  exact h'

/-- 一般掩码表：`specPi` 等于归一化原像计数（由原像数公式）。 -/
theorem pi_eq_fiber_of (m : Fin 16 → Fin 8)
    (hfib : ∀ q : SpecSt m, fiberCard m q = 2 ^ (3 - pop3 (m q.1.1))) :
    ∀ q : SpecSt m, specPi m q = (fiberCard m q : ℚ) / 128 := by
  intro q
  rw [hfib q]
  simp [specPi]

/-- 一般掩码表：由原像数公式与计数平稳方程得 `QIsStationary`。 -/
theorem stationary_of (m : Fin 16 → Fin 8)
    (hfib : ∀ q : SpecSt m, fiberCard m q = 2 ^ (3 - pop3 (m q.1.1)))
    (hcount : ∀ q : SpecSt m,
      (∑ p : SpecSt m, fiberCard m p * (if nextSt m p 0 = q then 1 else 0)) +
      (∑ p : SpecSt m, fiberCard m p * (if nextSt m p 1 = q then 1 else 0))
        = 2 * fiberCard m q) :
    QIsStationary (fun q : SpecSt m => nextSt m q 0) (fun q : SpecSt m => nextSt m q 1) (specPi m) :=
  QIsStationary_of_fiberCount _ _ (fiberCard m) (specPi m) (pi_eq_fiber_of m hfib) hcount

/-! ## 二、N = 32 见证（全掩码非空；两机状态数 32） -/

theorem card_G32A : Fintype.card (SpecSt maskG32A) = 32 := by decide
theorem card_G32B : Fintype.card (SpecSt maskG32B) = 32 := by decide

theorem cons_G32A : ∀ (w : Fin 16) (b : Fin 2),
    ((maskG32A (nextW w b)).val >>> 1) &&& (maskG32A w).val = (maskG32A (nextW w b)).val >>> 1 := by
  decide
theorem cons_G32B : ∀ (w : Fin 16) (b : Fin 2),
    ((maskG32B (nextW w b)).val >>> 1) &&& (maskG32B w).val = (maskG32B (nextW w b)).val >>> 1 := by
  decide

theorem step_obs_G32A : ∀ (x : Fin 128) (b : Fin 2),
    nextSt maskG32A (obs maskG32A x) b = obs maskG32A (pushBit x b) := by decide
theorem step_obs_G32B : ∀ (x : Fin 128) (b : Fin 2),
    nextSt maskG32B (obs maskG32B x) b = obs maskG32B (pushBit x b) := by decide

theorem sync_G32A : ∀ (q : SpecSt maskG32A) (x : Fin 128), run7 maskG32A q x = obs maskG32A x :=
  fun q x => run7_eq_obs maskG32A step_obs_G32A q x
theorem sync_G32B : ∀ (q : SpecSt maskG32B) (x : Fin 128), run7 maskG32B q x = obs maskG32B x :=
  fun q x => run7_eq_obs maskG32B step_obs_G32B q x

theorem sc_G32A : QStronglyConnected (fun q : SpecSt maskG32A => nextSt maskG32A q 0)
    (fun q : SpecSt maskG32A => nextSt maskG32A q 1) :=
  stronglyConnected_of_step_obs maskG32A step_obs_G32A
theorem sc_G32B : QStronglyConnected (fun q : SpecSt maskG32B => nextSt maskG32B q 0)
    (fun q : SpecSt maskG32B => nextSt maskG32B q 1) :=
  stronglyConnected_of_step_obs maskG32B step_obs_G32B

theorem fiber_G32A : ∀ q : SpecSt maskG32A, fiberCard maskG32A q = 2 ^ (3 - pop3 (maskG32A q.1.1)) := by
  decide
theorem fiber_G32B : ∀ q : SpecSt maskG32B, fiberCard maskG32B q = 2 ^ (3 - pop3 (maskG32B q.1.1)) := by
  decide

theorem count_G32A : ∀ q : SpecSt maskG32A,
    (∑ p : SpecSt maskG32A, fiberCard maskG32A p * (if nextSt maskG32A p 0 = q then 1 else 0)) +
    (∑ p : SpecSt maskG32A, fiberCard maskG32A p * (if nextSt maskG32A p 1 = q then 1 else 0))
      = 2 * fiberCard maskG32A q := by decide
theorem count_G32B : ∀ q : SpecSt maskG32B,
    (∑ p : SpecSt maskG32B, fiberCard maskG32B p * (if nextSt maskG32B p 0 = q then 1 else 0)) +
    (∑ p : SpecSt maskG32B, fiberCard maskG32B p * (if nextSt maskG32B p 1 = q then 1 else 0))
      = 2 * fiberCard maskG32B q := by decide

theorem stat_G32A : QIsStationary (fun q : SpecSt maskG32A => nextSt maskG32A q 0)
    (fun q : SpecSt maskG32A => nextSt maskG32A q 1) (specPi maskG32A) :=
  stationary_of maskG32A fiber_G32A count_G32A
theorem stat_G32B : QIsStationary (fun q : SpecSt maskG32B => nextSt maskG32B q 0)
    (fun q : SpecSt maskG32B => nextSt maskG32B q 1) (specPi maskG32B) :=
  stationary_of maskG32B fiber_G32B count_G32B

theorem pi_eq_G32A : ∀ q : SpecSt maskG32A, specPi maskG32A q = (fiberCard maskG32A q : ℚ) / 128 :=
  pi_eq_fiber_of maskG32A fiber_G32A
theorem pi_eq_G32B : ∀ q : SpecSt maskG32B, specPi maskG32B q = (fiberCard maskG32B q : ℚ) / 128 :=
  pi_eq_fiber_of maskG32B fiber_G32B

/-! #### N=32 的 Gram 计算（任务 `{6}` 与 `{1,6}`，即掩码位 `2`） -/

theorem gMask_two (s : Fin 8) : gMask 2 s = bitSign s.val 1 := by
  have hI : gMaskI 2 s = bsign s.val 1 := by unfold gMaskI; norm_num
  unfold gMask
  rw [hI, bitSign_eq_bsign]

theorem zVal_6_mkSt (m : Fin 16 → Fin 8) (w : Fin 16) (s : Fin 8) :
    zVal m ({6} : Finset ℕ) (mkSt m w s)
      = (if condS m 2 w then bitSign s.val 1 else 0) := by
  rw [zVal_mkSt]
  have hnot : ¬ isHigh ({6} : Finset ℕ) := by decide
  have hlow : lowMask ({6} : Finset ℕ) = 0 := by decide
  have hlag : lagMask ({6} : Finset ℕ) = 2 := by decide
  simp only [hnot, hlow, hlag, g4_zero, gMask_two, if_false, one_mul]

theorem zVal_16_mkSt (m : Fin 16 → Fin 8) (w : Fin 16) (s : Fin 8) :
    zVal m ({1, 6} : Finset ℕ) (mkSt m w s)
      = (if condS m 2 w then bitSign w.val 0 * bitSign s.val 1 else 0) := by
  rw [zVal_mkSt]
  have hnot : ¬ isHigh ({1, 6} : Finset ℕ) := by decide
  have hlow : lowMask ({1, 6} : Finset ℕ) = 1 := by decide
  have hlag : lagMask ({1, 6} : Finset ℕ) = 2 := by decide
  simp only [hnot, hlow, hlag, g4_one, gMask_two, if_false]

theorem zVal_6_16_product (m : Fin 16 → Fin 8) (w : Fin 16) (s : Fin 8) :
    zVal m ({6} : Finset ℕ) (mkSt m w s) * zVal m ({1, 6} : Finset ℕ) (mkSt m w s)
      = (if condS m 2 w then bitSign w.val 0 else 0) := by
  rw [zVal_6_mkSt, zVal_16_mkSt]
  have hs : bitSign s.val 1 * bitSign s.val 1 = 1 := by
    unfold bitSign; split_ifs <;> norm_num
  by_cases hc : condS m 2 w
  · rw [if_pos hc, if_pos hc, if_pos hc]
    calc bitSign s.val 1 * (bitSign w.val 0 * bitSign s.val 1)
        = bitSign w.val 0 * (bitSign s.val 1 * bitSign s.val 1) := by ring
      _ = bitSign w.val 0 := by rw [hs, mul_one]
  · rw [if_neg hc, if_neg hc, if_neg hc]; norm_num

theorem sum_s_6_16 (m : Fin 16 → Fin 8) (w : Fin 16) :
    (∑ s : Fin 8, zVal m ({6} : Finset ℕ) (mkSt m w s) * zVal m ({1, 6} : Finset ℕ) (mkSt m w s))
      = (if condS m 2 w then 8 * bitSign w.val 0 else 0) := by
  rw [Finset.sum_congr rfl (fun s _ => zVal_6_16_product m w s)]
  by_cases hc : condS m 2 w
  · rw [if_pos hc, if_pos hc, sum_const_fin8]
  · rw [if_neg hc, if_neg hc]; simp

theorem gramZ_6_16 (m : Fin 16 → Fin 8)
    (hpi : ∀ q : SpecSt m, specPi m q = (fiberCard m q : ℚ) / 128) :
    gramZ m ({6} : Finset ℕ) ({1, 6} : Finset ℕ)
      = (1 / 16) * (∑ w : Fin 16, (if condS m 2 w then bitSign w.val 0 else 0)) := by
  unfold gramZ
  rw [sum_pi_mul_of m hpi]
  rw [sum_obs_eq_pair m (fun q => zVal m ({6} : Finset ℕ) q * zVal m ({1, 6} : Finset ℕ) q)]
  rw [Finset.sum_congr rfl (fun w _ => sum_s_6_16 m w)]
  rw [show (∑ w : Fin 16, (if condS m 2 w then 8 * bitSign w.val 0 else 0))
      = 8 * (∑ w : Fin 16, (if condS m 2 w then bitSign w.val 0 else 0)) by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        by_cases hc : condS m 2 w <;> simp [hc]]
  ring

theorem signW2_G32A :
    (∑ w : Fin 16, (if condS maskG32A 2 w then bitSign w.val 0 else 0)) = 1 := by
  have hI : (∑ w : Fin 16, (if condS maskG32A 2 w then bsign w.val 0 else 0 : ℤ)) = 1 := by
    decide
  have hcast : ((∑ w : Fin 16, (if condS maskG32A 2 w then bsign w.val 0 else 0 : ℤ)) : ℚ) = 1 := by
    exact_mod_cast hI
  push_cast at hcast
  trans (∑ x : Fin 16, (if condS maskG32A 2 x then (bsign x.val 0 : ℚ) else 0))
  · refine Finset.sum_congr rfl (fun w _ => ?_)
    by_cases hc : condS maskG32A 2 w
    · rw [if_pos hc, if_pos hc]; exact bitSign_eq_bsign w.val 0
    · rw [if_neg hc, if_neg hc]
  · exact hcast

theorem signW2_G32B :
    (∑ w : Fin 16, (if condS maskG32B 2 w then bitSign w.val 0 else 0)) = -1 := by
  have hI : (∑ w : Fin 16, (if condS maskG32B 2 w then bsign w.val 0 else 0 : ℤ)) = -1 := by
    decide
  have hcast : ((∑ w : Fin 16, (if condS maskG32B 2 w then bsign w.val 0 else 0 : ℤ)) : ℚ) = -1 := by
    exact_mod_cast hI
  push_cast at hcast
  trans (∑ x : Fin 16, (if condS maskG32B 2 x then (bsign x.val 0 : ℚ) else 0))
  · refine Finset.sum_congr rfl (fun w _ => ?_)
    by_cases hc : condS maskG32B 2 w
    · rw [if_pos hc, if_pos hc]; exact bitSign_eq_bsign w.val 0
    · rw [if_neg hc, if_neg hc]
  · exact hcast

/-- **N=32 Gram 分离**：同一组 `m_S`（故所有 127 题后验分布相同），非对角元 `1/16` vs `-1/16`。 -/
theorem specSmall_gram32 :
    gramZ maskG32A ({6} : Finset ℕ) ({1, 6} : Finset ℕ) = 1 / 16 ∧
    gramZ maskG32B ({6} : Finset ℕ) ({1, 6} : Finset ℕ) = -1 / 16 := by
  constructor
  · rw [gramZ_6_16 maskG32A pi_eq_G32A, signW2_G32A]; norm_num
  · rw [gramZ_6_16 maskG32B pi_eq_G32B, signW2_G32B]; norm_num

/-- 两机 `m_S` 完全相同。 -/
theorem mLag_eq_G32 : ∀ S : Fin 8, mLag maskG32A S = mLag maskG32B S := by decide

/-- 任意非空 `A`：N=32 两机的 `Z_A` 分布仍逐题相同。 -/
theorem specSmall_all_laws_32 (A : Finset ℕ) (hA : A.Nonempty) :
    probZ maskG32A A 1 = probZ maskG32B A 1 ∧
    probZ maskG32A A (-1) = probZ maskG32B A (-1) ∧
    probZ maskG32A A 0 = probZ maskG32B A 0 := by
  have hA' := spec40_parity_law maskG32A pi_eq_G32A A hA
  have hB' := spec40_parity_law maskG32B pi_eq_G32B A hA
  have hp : pLag maskG32A A = pLag maskG32B A := by
    unfold pLag
    rw [mLag_eq_G32 (lagMask A)]
  rw [hA'.1, hB'.1, hA'.2.1, hB'.2.1, hA'.2.2, hB'.2.2, hp]
  exact ⟨rfl, rfl, rfl⟩

/-! ## 三、N = 17 见证（允许空掩码；两机状态数 17） -/

theorem card_G17A : Fintype.card (SpecSt maskG17A) = 17 := by decide
theorem card_G17B : Fintype.card (SpecSt maskG17B) = 17 := by decide

theorem cons_G17A : ∀ (w : Fin 16) (b : Fin 2),
    ((maskG17A (nextW w b)).val >>> 1) &&& (maskG17A w).val = (maskG17A (nextW w b)).val >>> 1 := by
  decide
theorem cons_G17B : ∀ (w : Fin 16) (b : Fin 2),
    ((maskG17B (nextW w b)).val >>> 1) &&& (maskG17B w).val = (maskG17B (nextW w b)).val >>> 1 := by
  decide

theorem step_obs_G17A : ∀ (x : Fin 128) (b : Fin 2),
    nextSt maskG17A (obs maskG17A x) b = obs maskG17A (pushBit x b) := by decide
theorem step_obs_G17B : ∀ (x : Fin 128) (b : Fin 2),
    nextSt maskG17B (obs maskG17B x) b = obs maskG17B (pushBit x b) := by decide

theorem sync_G17A : ∀ (q : SpecSt maskG17A) (x : Fin 128), run7 maskG17A q x = obs maskG17A x :=
  fun q x => run7_eq_obs maskG17A step_obs_G17A q x
theorem sync_G17B : ∀ (q : SpecSt maskG17B) (x : Fin 128), run7 maskG17B q x = obs maskG17B x :=
  fun q x => run7_eq_obs maskG17B step_obs_G17B q x

theorem sc_G17A : QStronglyConnected (fun q : SpecSt maskG17A => nextSt maskG17A q 0)
    (fun q : SpecSt maskG17A => nextSt maskG17A q 1) :=
  stronglyConnected_of_step_obs maskG17A step_obs_G17A
theorem sc_G17B : QStronglyConnected (fun q : SpecSt maskG17B => nextSt maskG17B q 0)
    (fun q : SpecSt maskG17B => nextSt maskG17B q 1) :=
  stronglyConnected_of_step_obs maskG17B step_obs_G17B

theorem fiber_G17A : ∀ q : SpecSt maskG17A, fiberCard maskG17A q = 2 ^ (3 - pop3 (maskG17A q.1.1)) := by
  decide
theorem fiber_G17B : ∀ q : SpecSt maskG17B, fiberCard maskG17B q = 2 ^ (3 - pop3 (maskG17B q.1.1)) := by
  decide

theorem count_G17A : ∀ q : SpecSt maskG17A,
    (∑ p : SpecSt maskG17A, fiberCard maskG17A p * (if nextSt maskG17A p 0 = q then 1 else 0)) +
    (∑ p : SpecSt maskG17A, fiberCard maskG17A p * (if nextSt maskG17A p 1 = q then 1 else 0))
      = 2 * fiberCard maskG17A q := by decide
theorem count_G17B : ∀ q : SpecSt maskG17B,
    (∑ p : SpecSt maskG17B, fiberCard maskG17B p * (if nextSt maskG17B p 0 = q then 1 else 0)) +
    (∑ p : SpecSt maskG17B, fiberCard maskG17B p * (if nextSt maskG17B p 1 = q then 1 else 0))
      = 2 * fiberCard maskG17B q := by decide

theorem stat_G17A : QIsStationary (fun q : SpecSt maskG17A => nextSt maskG17A q 0)
    (fun q : SpecSt maskG17A => nextSt maskG17A q 1) (specPi maskG17A) :=
  stationary_of maskG17A fiber_G17A count_G17A
theorem stat_G17B : QIsStationary (fun q : SpecSt maskG17B => nextSt maskG17B q 0)
    (fun q : SpecSt maskG17B => nextSt maskG17B q 1) (specPi maskG17B) :=
  stationary_of maskG17B fiber_G17B count_G17B

theorem pi_eq_G17A : ∀ q : SpecSt maskG17A, specPi maskG17A q = (fiberCard maskG17A q : ℚ) / 128 :=
  pi_eq_fiber_of maskG17A fiber_G17A
theorem pi_eq_G17B : ∀ q : SpecSt maskG17B, specPi maskG17B q = (fiberCard maskG17B q : ℚ) / 128 :=
  pi_eq_fiber_of maskG17B fiber_G17B

theorem signW_G17A :
    (∑ w : Fin 16, (if condS maskG17A 1 w then bitSign w.val 0 else 0)) = -1 := by
  have hI : (∑ w : Fin 16, (if condS maskG17A 1 w then bsign w.val 0 else 0 : ℤ)) = -1 := by
    decide
  have hcast : ((∑ w : Fin 16, (if condS maskG17A 1 w then bsign w.val 0 else 0 : ℤ)) : ℚ) = -1 := by
    exact_mod_cast hI
  push_cast at hcast
  trans (∑ x : Fin 16, (if condS maskG17A 1 x then (bsign x.val 0 : ℚ) else 0))
  · refine Finset.sum_congr rfl (fun w _ => ?_)
    by_cases hc : condS maskG17A 1 w
    · rw [if_pos hc, if_pos hc]; exact bitSign_eq_bsign w.val 0
    · rw [if_neg hc, if_neg hc]
  · exact hcast

theorem signW_G17B :
    (∑ w : Fin 16, (if condS maskG17B 1 w then bitSign w.val 0 else 0)) = 1 := by
  have hI : (∑ w : Fin 16, (if condS maskG17B 1 w then bsign w.val 0 else 0 : ℤ)) = 1 := by
    decide
  have hcast : ((∑ w : Fin 16, (if condS maskG17B 1 w then bsign w.val 0 else 0 : ℤ)) : ℚ) = 1 := by
    exact_mod_cast hI
  push_cast at hcast
  trans (∑ x : Fin 16, (if condS maskG17B 1 x then (bsign x.val 0 : ℚ) else 0))
  · refine Finset.sum_congr rfl (fun w _ => ?_)
    by_cases hc : condS maskG17B 1 w
    · rw [if_pos hc, if_pos hc]; exact bitSign_eq_bsign w.val 0
    · rw [if_neg hc, if_neg hc]
  · exact hcast

/-- **N=17 Gram 分离**（允许空掩码；复用 `SpecGram.gramZ_5_15`）：`-1/16` vs `1/16`。 -/
theorem specSmall_gram17 :
    gramZ maskG17A ({5} : Finset ℕ) ({1, 5} : Finset ℕ) = -1 / 16 ∧
    gramZ maskG17B ({5} : Finset ℕ) ({1, 5} : Finset ℕ) = 1 / 16 := by
  constructor
  · rw [gramZ_5_15 maskG17A pi_eq_G17A, signW_G17A]; norm_num
  · rw [gramZ_5_15 maskG17B pi_eq_G17B, signW_G17B]; norm_num

theorem mLag_eq_G17 : ∀ S : Fin 8, mLag maskG17A S = mLag maskG17B S := by decide

/-- 任意非空 `A`：N=17 两机的 `Z_A` 分布仍逐题相同。 -/
theorem specSmall_all_laws_17 (A : Finset ℕ) (hA : A.Nonempty) :
    probZ maskG17A A 1 = probZ maskG17B A 1 ∧
    probZ maskG17A A (-1) = probZ maskG17B A (-1) ∧
    probZ maskG17A A 0 = probZ maskG17B A 0 := by
  have hA' := spec40_parity_law maskG17A pi_eq_G17A A hA
  have hB' := spec40_parity_law maskG17B pi_eq_G17B A hA
  have hp : pLag maskG17A A = pLag maskG17B A := by
    unfold pLag
    rw [mLag_eq_G17 (lagMask A)]
  rw [hA'.1, hB'.1, hA'.2.1, hB'.2.1, hA'.2.2, hB'.2.2, hp]
  exact ⟨rfl, rfl, rfl⟩

/-- **更小 Gram 反例汇总**：N=32 与 N=17 都保持全部后验分布相同，但 Gram 非对角不同。 -/
theorem specSmall_summary :
    (Fintype.card (SpecSt maskG32A) = 32 ∧ Fintype.card (SpecSt maskG32B) = 32 ∧
      gramZ maskG32A ({6} : Finset ℕ) ({1, 6} : Finset ℕ) = 1 / 16 ∧
      gramZ maskG32B ({6} : Finset ℕ) ({1, 6} : Finset ℕ) = -1 / 16) ∧
    (Fintype.card (SpecSt maskG17A) = 17 ∧ Fintype.card (SpecSt maskG17B) = 17 ∧
      gramZ maskG17A ({5} : Finset ℕ) ({1, 5} : Finset ℕ) = -1 / 16 ∧
      gramZ maskG17B ({5} : Finset ℕ) ({1, 5} : Finset ℕ) = 1 / 16) := by
  exact ⟨⟨card_G32A, card_G32B, specSmall_gram32.1, specSmall_gram32.2⟩,
    ⟨card_G17A, card_G17B, specSmall_gram17.1, specSmall_gram17.2⟩⟩

end MathlibEnv.V6R22
