/-
# MathlibEnv.V6R23Close.EnergyBudget

V6R23 终审收尾 E 增量（第二块）：`PLAN §2.3` 的**损失预算表**所需的静止律质量算术。

`EnergyGeneric` 已把“单步能量损失 = 对有损失边的平方差求和”变成机检恒等式。
本文件给出该恒等式右侧在同步块机上按事件类型计数时要用到的**质量常数**：

* `Davg_mul_syncPi_fresh` / `_wait` / `_run`：`D·π(状态) = 对应队列权重`；
* `Davg_sum_run`：`∑_{run} D·π = n/2`；
* `sealLoss_nonneg` / `sealLoss_le_one`：封块损失在 `[0,1]`；
* `sealBudget`：`∑_{t<n} 封块损失 = n − W`。

即“事件质量 × 事件内平均损失”这张表的**质量列**与封块列的算术部分，
不依赖定位读头的具体形状。逐步损失界本身仍需组合计数（见 `FINAL.md §4`）。

本文件不使用占位证明或非安全特性。
-/
import Mathlib
import MathlibEnv.V6R23.SyncBlock
import MathlibEnv.V6R23Close.EnergyBound

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R23Close

open MathlibEnv.V6R22
open MathlibEnv.V6R22.RateBlock
open MathlibEnv.V6R23.SyncBlock

namespace EnergyBudget

variable {n k K : ℕ}

/-! ## 一、封块损失 -/

/-- `∑_{t<n} 封块损失 = n − W`。 -/
theorem sealBudget (f : (Fin n → Bool) → Fin k) :
    (Finset.range n).sum (fun t => Energy.sealLoss f t)
      = (n : ℚ) - MathlibEnv.V6R22.RateBlock.blockW f :=
  Energy.total_loss f

/-- 满射时封块损失非负。 -/
theorem sealLoss_nonneg {f : (Fin n → Bool) → Fin k} (hf : Function.Surjective f) (t : ℕ) :
    0 ≤ Energy.sealLoss f t := by
  unfold Energy.sealLoss
  split_ifs with h
  · exact sub_nonneg.mpr (phase_wCoord_le_one hf _)
  · exact le_refl 0

/-- 封块损失 `≤ 1`。 -/
theorem sealLoss_le_one (f : (Fin n → Bool) → Fin k) (t : ℕ) : Energy.sealLoss f t ≤ 1 := by
  unfold Energy.sealLoss
  split_ifs with h
  · have hw : (0 : ℚ) ≤ wCoord f (Fin.revPerm ⟨t, h⟩) := by
      unfold wCoord
      exact Finset.sum_nonneg fun a _ => mul_nonneg (pOf_nonneg f a) (sq_nonneg _)
    linarith
  · norm_num

/-! ## 二、静止律质量常数 -/

/-- `D·π(fresh a) = qWeight a`。 -/
theorem Davg_mul_syncPi_fresh (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (a : Queue k K) :
    Davg n * syncPi hn f (.fresh a) = qWeight f a := by
  unfold syncPi
  have hD : Davg n ≠ 0 := ne_of_gt (Davg_pos n)
  field_simp

/-- `D·π(wait a) = qWeight a.1`。 -/
theorem Davg_mul_syncPi_wait (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (a : WaitQ k K) :
    Davg n * syncPi hn f (.wait a) = qWeight f a.1 := by
  unfold syncPi
  have hD : Davg n ≠ 0 := ne_of_gt (Davg_pos n)
  field_simp

/-- `D·π(run φ w a) = 2^{-(|w|+1)}·qWeight a`。 -/
theorem Davg_mul_syncPi_run (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k)
    (φ : Bool) (w : Prefix n) (a : Queue k K) :
    Davg n * syncPi hn f (.run φ w a)
      = ((2 : ℚ) ^ (w.1.val + 1))⁻¹ * qWeight f a := by
  unfold syncPi
  have hD : Davg n ≠ 0 := ne_of_gt (Davg_pos n)
  field_simp

/-- 前缀权重和：`∑_{w : Prefix n} 2^{-(|w|+1)} = n/2`。 -/
theorem sum_prefix_weight (n : ℕ) :
    (∑ w : Prefix n, ((2 : ℚ) ^ (w.1.val + 1))⁻¹) = (n : ℚ) / 2 := by
  unfold Prefix
  rw [Fintype.sum_sigma]
  have hterm : ∀ j : Fin n,
      (∑ _w : Fin j.val → Bool, ((2 : ℚ) ^ (j.val + 1))⁻¹) = (1 / 2 : ℚ) := by
    intro j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool]
    have hfac : ((2 : ℚ) ^ (j.val + 1))⁻¹ = ((2 : ℚ) ^ j.val)⁻¹ * (2 : ℚ)⁻¹ := by
      rw [pow_succ, mul_inv]
    rw [nsmul_eq_mul, hfac]
    norm_num
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **未封块总质量**：`∑_{run} D·π = n`（`run` 态总质量为 `n/D`，两个相位各 `n/(2D)`）。 -/
theorem Davg_sum_run (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) (hK : 1 ≤ K) :
    (∑ φ : Bool, ∑ w : Prefix n, ∑ a : Queue k K,
        Davg n * syncPi hn f (.run φ w a)) = (n : ℚ) := by
  -- 先化到 `2^{-(|w|+1)}·qWeight`
  have hstep : ∀ (φ : Bool) (w : Prefix n) (a : Queue k K),
      Davg n * syncPi hn f (.run φ w a)
        = ((2 : ℚ) ^ (w.1.val + 1))⁻¹ * qWeight f a := by
    intro φ w a
    exact Davg_mul_syncPi_run hn f φ w a
  simp only [hstep]
  -- 队列求和归约为 1
  have hq : ∀ w : Prefix n,
      (∑ a : Queue k K, ((2 : ℚ) ^ (w.1.val + 1))⁻¹ * qWeight f a)
        = ((2 : ℚ) ^ (w.1.val + 1))⁻¹ := by
    intro w
    rw [← Finset.mul_sum, sum_qWeight, mul_one]
  simp only [hq]
  -- 相位求和
  have hph : (∑ _φ : Bool, ∑ w : Prefix n, ((2 : ℚ) ^ (w.1.val + 1))⁻¹)
      = 2 * ∑ w : Prefix n, ((2 : ℚ) ^ (w.1.val + 1))⁻¹ := by
    rw [Fintype.sum_bool]
    ring
  rw [hph, sum_prefix_weight]
  ring_nf

end EnergyBudget

end MathlibEnv.V6R23Close

