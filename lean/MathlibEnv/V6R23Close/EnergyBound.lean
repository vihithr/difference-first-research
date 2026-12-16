import MathlibEnv.V6R23.SyncBlock

open MathlibEnv.V6R22.RateBlock
open MathlibEnv.V6R23.SyncBlock
open Finset

namespace MathlibEnv.V6R23Close.Energy

variable {n k : ℕ}

/-- 封块时，滞后 t 对应正文坐标 n−1−t。越过正文后不再计封块损失。 -/
def sealLoss (f : (Fin n → Bool) → Fin k) (t : ℕ) : ℚ :=
  if h : t < n then 1 - wCoord f (Fin.revPerm ⟨t, h⟩) else 0

theorem total_loss (f : (Fin n → Bool) → Fin k) :
    ∑ t ∈ range n, sealLoss f t = (n : ℚ) - blockW f := by
  let a : Fin n → ℚ := fun i => 1 - wCoord f i
  calc
    _ = ∑ i : Fin n, a (Fin.revPerm i) := by
      rw [sum_fin_eq_sum_range]; rfl
    _ = ∑ i : Fin n, a i := Equiv.sum_comp Fin.revPerm a
    _ = _ := by simp [a, sum_sub_distrib, blockW]

/-- E 0 是输入前的单位基线，E m (m ≥ 1) 是读头的平稳平方和。
    只要逐步损失不超过封块损失（第零步还可损失一个等待半单位），
    就得到带旗标的加强下界。逐步不等式仍须由具体机器证明。 -/
theorem lower_of_loss (f : (Fin n → Bool) → Fin k) (hf : Function.Surjective f)
    (E : ℕ → ℚ) (h0 : E 0 = 1) (M : ℕ) (hM : 1 ≤ M)
    (loss : ∀ t < M, Davg n * (E t - E (t+1)) ≤
      (if t = 0 then (1 : ℚ)/2 else 0) + sealLoss f t) :
    (1 + blockW f) / Davg n ≤ E M := by
  have hb : ∑ t ∈ range M, sealLoss f t ≤ (n : ℚ) - blockW f := by
    rw [← total_loss f]
    rcases le_total M n with h|h
    · apply sum_le_sum_of_subset_of_nonneg (range_mono h)
      intro i hi _
      simp only [sealLoss, dite_eq_left (mem_range.mp hi)]
      exact sub_nonneg.mpr (phase_wCoord_le_one hf _)
    · exact le_of_eq (sum_subset (range_mono h) (by
        intro i _ hi
        simp [sealLoss, show ¬i < n from fun ht => hi (mem_range.mpr ht)])).symm
  have stepSum := sum_le_sum (s := range M)
    (fun i hi => loss i (mem_range.mp hi))
  have hz : (∑ i ∈ range M, if i = 0 then (1 : ℚ)/2 else 0) = 1/2 := by
    simp [show 0 < M by omega]
  rw [← mul_sum, sum_range_sub', h0, sum_add_distrib, hz] at stepSum
  apply (div_le_iff₀ (Davg_pos n)).2
  unfold Davg at *
  linarith only [stepSum, hb]

end MathlibEnv.V6R23Close.Energy
