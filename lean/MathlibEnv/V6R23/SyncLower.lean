/-
# MathlibEnv.V6R23.SyncLower

V6R23 P1-E（`e-sync`）增量：把 `SyncBlock.lean` 的 `SyncQ` 层结果**实例化为一台真实 `Machine`**，
证明它满足 `SyncRate.SyncBlockFamily` 除“同机逐滞后下界”以外的**全部**字段：
强连通、严格正平稳 `IsStationary`、公共词 `IsSyncWord`、状态数 `≤ (2k)^K 2^{n+1}`。

* `eSync` / `syncMachine` / `syncMachinePi`：`SyncQ n k K ≃ Fin (card)`，经 `LagBridge.toMachine`
  搬运 `step0/step1` 与 `syncPi`；
* `mfeed_toMachine`：`mfeed (toMachine e s0 s1) (e q) l = e (feed hn f q l)`（按词归纳），
  故 `feed_syncWord_unique` 给出 `syncMachine_isSyncWord : IsSyncWord (syncMachine …) (syncWord n K)`；
* `syncMachine_stronglyConnected`、`syncMachine_isStationary`、`syncMachine_pi_pos`、`syncMachine_card_le`；
* `SyncMachineLower`：**唯一剩余接口**——对这台 `syncMachine` 的同机逐滞后下界
  `∀ 1 ≤ m ≤ K(n+1), W(f)/(n+3/2) ≤ (M.lamM π m : ℝ)`；
* `syncBlockFamily_of_lower : SyncMachineLower → SyncBlockFamily n k f`（把 `SyncBlockFamily`
  化到唯一剩余下界）；
* `syncBlockFamily_all_of_lower : (∀ n k f, … → SyncMachineLower n k f) → ∀ n k f, … → SyncBlockFamily n k f`。

**未证**：`SyncMachineLower` 本身（同机逐滞后下界；见 `runs\R23\e\LOWER_STATUS.md` 与 `RESULT.md §5`）。
本文件不使用占位证明或非安全特性。
-/
import Mathlib
import MathlibEnv.V6R22.Rate
import MathlibEnv.V6R22.RateC
import MathlibEnv.V6R23.Budget
import MathlibEnv.V6R23.SyncBlock
import MathlibEnv.V6R23.SyncRate

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R23

open MathlibEnv.V6R21 (Machine)
open MathlibEnv.V6R22

namespace SyncLower

open SyncBlock

variable {n k K : ℕ}

/-! ## 一、状态类型与 `Machine` 的搬运 -/

/-- `SyncQ n k K` 到 `Fin (Fintype.card …)` 的标准等价。 -/
noncomputable def eSync (n k K : ℕ) :
    SyncQ n k K ≃ Fin (Fintype.card (SyncQ n k K)) :=
  Fintype.equivFinOfCardEq rfl

/-- 同步块机（`Machine` 层）。 -/
noncomputable def syncMachine (hn : 1 ≤ n) (hK : 1 ≤ K) (f : (Fin n → Bool) → Fin k) :
    Machine (Fintype.card (SyncQ n k K)) :=
  toMachine (eSync n k K) (step0 hn f) (step1 hn f)

/-- 同步块机的平稳权（`Machine` 层）。 -/
noncomputable def syncMachinePi (hn : 1 ≤ n) (hK : 1 ≤ K) (f : (Fin n → Bool) → Fin k) :
    Fin (Fintype.card (SyncQ n k K)) → ℚ :=
  pushPi (eSync n k K) (syncPi hn f)

theorem syncMachine_card_le (hn : 1 ≤ n) (hK : 1 ≤ K) (f : (Fin n → Bool) → Fin k) :
    Fintype.card (SyncQ n k K) ≤ (2 * k) ^ K * 2 ^ (n + 1) :=
  card_syncQ_le hn hK

theorem syncMachine_stronglyConnected (hn : 1 ≤ n) (hK : 1 ≤ K)
    (f : (Fin n → Bool) → Fin k) (hf : Function.Surjective f) :
    (syncMachine hn hK f).StronglyConnected :=
  toMachine_stronglyConnected (eSync n k K) _ _ (sync_stronglyConnected hn hK f hf)

theorem syncMachine_isStationary (hn : 1 ≤ n) (hK : 1 ≤ K)
    (f : (Fin n → Bool) → Fin k) :
    (syncMachine hn hK f).IsStationary (syncMachinePi hn hK f) :=
  toMachine_isStationary (eSync n k K) _ _ (syncPi hn f)
    (fun q => syncPi_nonneg hn f q) (syncPi_sum hn f hK) (sync_stationary hn f hK)

theorem syncMachine_pi_pos (hn : 1 ≤ n) (hk : 2 ≤ k) (hK : 1 ≤ K)
    (f : (Fin n → Bool) → Fin k) (hf : Function.Surjective f) :
    ∀ q : Fin (Fintype.card (SyncQ n k K)), 0 < syncMachinePi hn hK f q := by
  intro i
  exact syncPi_pos (K := K) hn hf ((eSync n k K).symm i)

/-! ## 二、公共同步词 -/

/-- 按词喂入 `Machine` 与 `SyncQ` 的对应。 -/
theorem mfeed_syncMachine (hn : 1 ≤ n) (hK : 1 ≤ K) (f : (Fin n → Bool) → Fin k)
    (q : SyncQ n k K) (l : List Bool) :
    mfeed (syncMachine hn hK f) (eSync n k K q) l = eSync n k K (feed hn f q l) := by
  induction l generalizing q with
  | nil => rfl
  | cons b l ih =>
      rw [feed_cons]
      have hstep : (if b then (syncMachine hn hK f).step1 (eSync n k K q)
            else (syncMachine hn hK f).step0 (eSync n k K q))
          = eSync n k K (step hn f b q) := by
        cases b
        · simp [syncMachine, step0, toMachine_step0]
        · simp [syncMachine, step1, toMachine_step1]
      rw [mfeed, hstep]
      exact ih (step hn f b q)

/-- **同步块机有公共词 `syncWord n K`**。 -/
theorem syncMachine_isSyncWord (hn : 1 ≤ n) (hK : 1 ≤ K)
    (f : (Fin n → Bool) → Fin k) :
    IsSyncWord (syncMachine hn hK f) (syncWord n K) := by
  refine ⟨eSync n k K (qStar f), fun i => ?_⟩
  have h1 := mfeed_syncMachine hn hK f ((eSync n k K).symm i) (syncWord n K)
  have h2 : feed hn f ((eSync n k K).symm i) (syncWord n K) = qStar f :=
    syncWord_eq_qStar hn hK f _
  rw [h2] at h1
  have h3 : eSync n k K ((eSync n k K).symm i) = i := Equiv.apply_symm_apply _ i
  rw [h3] at h1
  exact h1

/-! ## 三、唯一剩余接口：同机逐滞后下界 -/

/-- **唯一剩余接口**：`syncMachine` 上的同机逐滞后下界
`∀ 1 ≤ m ≤ K(n+1), W(f)/(n+3/2) ≤ Λ(m)`。 -/
def SyncMachineLower (hn : 1 ≤ n) (f : (Fin n → Bool) → Fin k) : Prop :=
  ∀ (K : ℕ) (hK : 1 ≤ K) (m : ℕ), 1 ≤ m → m ≤ K * (n + 1) →
    (blockW f : ℝ) / ((n : ℝ) + 3 / 2) ≤
      ((syncMachine hn hK f).lamM (syncMachinePi hn hK f) m : ℝ)

/-- `SyncBlockFamily` 的全部非下界字段已无条件机检；下界即 `SyncMachineLower`。 -/
theorem syncBlockFamily_of_lower (hn : 1 ≤ n) (hk : 2 ≤ k)
    (f : (Fin n → Bool) → Fin k) (hf : Function.Surjective f)
    (hlow : SyncMachineLower hn f) :
    SyncBlockFamily n k f := by
  intro K hK
  refine ⟨Fintype.card (SyncQ n k K), syncMachine hn hK f, syncMachinePi hn hK f,
    syncWord n K, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact syncMachine_card_le hn hK f
  · exact syncMachine_stronglyConnected hn hK f hf
  · exact syncMachine_isStationary hn hK f
  · exact syncMachine_pi_pos hn hk hK f hf
  · exact syncMachine_isSyncWord hn hK f
  · exact hlow K hK

/-- 全码本版本：若每个满射码本都满足 `SyncMachineLower`，则 `SyncBlockFamily` 对所有码本成立。 -/
theorem syncBlockFamily_all_of_lower
    (hlow : ∀ (n k : ℕ) (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) (hk : 2 ≤ k),
      Function.Surjective f → SyncMachineLower hn f) :
    ∀ (n k : ℕ) (f : (Fin n → Bool) → Fin k),
      1 ≤ n → 2 ≤ k → Function.Surjective f → SyncBlockFamily n k f := by
  intro n k f hn hk hf
  exact syncBlockFamily_of_lower hn hk f hf (hlow n k f hn hk hf)

/-! ## 四、把同机下界化到“定位读头”接口 -/

/-- **读头 → 同机逐滞后下界**（`RateBlock.lamM_eq_of_readheadQ_upTo` 的同步块机版）。

输入：对每个 `K ≥ 1`，一个候选定位读头 `g : ℕ → SyncQ n k K → ℚ`，满足
- 基例 `h1 : QU π = π · g 1`；
- 递推 `hstep : QAdvance (π · g m) = π · g (m+1)`（`m < K(n+1)`）；
- 值下界 `hval : W/D ≤ ∑ q, π q * (g m q)²`（`1 ≤ m ≤ K(n+1)`）。
结论：`SyncMachineLower`（同一台 `syncMachine` 上 `∀ 1 ≤ m ≤ K(n+1), W/D ≤ Λ(m)`）。
即：**唯一剩余工作**是构造 `g` 并证明 `h1/hstep/hval`（见 `LOWER_STATUS.md`）。 -/
theorem syncMachineLower_of_readhead (hn : 1 ≤ n) (hk : 2 ≤ k)
    (f : (Fin n → Bool) → Fin k) (hf : Function.Surjective f)
    (g : ∀ (K : ℕ) (hK : 1 ≤ K), ℕ → SyncQ n k K → ℚ)
    (h1 : ∀ (K : ℕ) (hK : 1 ≤ K) (q : SyncQ n k K),
      QU (step0 hn f) (step1 hn f) (syncPi hn f) q =
        syncPi hn f q * g K hK 1 q)
    (hstep : ∀ (K : ℕ) (hK : 1 ≤ K) (m : ℕ), 1 ≤ m → m < K * (n + 1) →
      ∀ q : SyncQ n k K,
        QAdvance (step0 hn f) (step1 hn f) (fun p => syncPi hn f p * g K hK m p) q =
          syncPi hn f q * g K hK (m + 1) q)
    (hval : ∀ (K : ℕ) (hK : 1 ≤ K) (m : ℕ), 1 ≤ m → m ≤ K * (n + 1) →
      (blockW f : ℝ) / ((n : ℝ) + 3 / 2) ≤
        ∑ q : SyncQ n k K, (syncPi hn f q : ℝ) * (g K hK m q : ℝ) ^ 2) :
    SyncMachineLower hn f := by
  intro K hK m hm hmH
  have hpos : ∀ q : SyncQ n k K, syncPi hn f q ≠ 0 :=
    fun q => ne_of_gt (syncPi_pos hn hf q)
  have hread := RateBlock.lamM_eq_of_readheadQ_upTo (eSync n k K)
    (step0 hn f) (step1 hn f) (syncPi hn f) (g K hK) (K * (n + 1))
    hpos (h1 K hK) (hstep K hK) m hm hmH
  have hEq : ((syncMachine hn hK f).lamM (syncMachinePi hn hK f) m : ℝ) =
      ∑ q : SyncQ n k K, (syncPi hn f q : ℝ) * (g K hK m q : ℝ) ^ 2 := by
    unfold syncMachine syncMachinePi
    rw [show (((toMachine (eSync n k K) (step0 hn f) (step1 hn f)).lamM
        (pushPi (eSync n k K) (syncPi hn f)) m : ℚ) : ℝ) =
        ((∑ q : SyncQ n k K, syncPi hn f q * (g K hK m q) ^ 2 : ℚ) : ℝ) from by rw [hread]]
    push_cast
    rfl
  rw [hEq]
  exact hval K hK m hm hmH

end SyncLower

end MathlibEnv.V6R23
