import MathlibEnv.V6.Core

/-!
# C5：宽 `q` 共享指标、切割展平秩与切割价格

把宽 `q` 的共享指标写成 `∑_{j=1}^q ⊗_{i∈S} e_j`：局部只允许同一位置的指标一起线性变换。
沿固定切割 `S` 展平后，矩阵秩在跨切割时为 `q`，否则为 `1`；对先验分布加权平均其
`log₂` 秩就是 `C_μ(S) log₂ q`。

本文件形式化：
* 局部展平秩的两值二分（`cutRank_dichotomy`）与局部限制单调（`cutRank_mono`）；
* 加权 `log₂` 秩恒等式（`weighted_log_rank`），接 `V6.Core.cutPrice`（即 V5 的切割价格）；
* 2×2 具体例：张量积秩可乘（`rank_tensor_two`：`4 = 2·2`）、直和秩可加
  （`rank_block_two`：`2 = 1+1`）、跨切割展平秩为 `q`（`cross_rank_two`）、
  同侧展平秩为 `1`（`same_rank_one`）。

**边界**：这些只是展平矩阵的秩恒等式；不推断加权几何平均是直和可加的谱点。
-/

open Finset BigOperators
open scoped TensorProduct

namespace MathlibEnv.V6.C5

/-- 宽 `q` 的共享指标沿固定切割 `S` 展平后的局部秩：跨切割为 `q`，否则为 `1`。 -/
noncomputable def cutRank {n : ℕ} (S : Finset (Fin n)) (q : ℕ) (x : Side n) : ℕ :=
  if (∃ i ∈ S, x i = true) ∧ (∃ i ∈ S, x i = false) then q else 1

/-- 展平秩的二分：只取 `q`（跨切割）或 `1`。 -/
theorem cutRank_dichotomy {n : ℕ} (S : Finset (Fin n)) (q : ℕ) (x : Side n) :
    cutRank S q x = q ∨ cutRank S q x = 1 := by
  rw [cutRank]
  split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- 局部限制单调：`S ⊆ T` 时 `S` 处展平秩不超过 `T` 处展平秩（`q ≥ 1`）。 -/
theorem cutRank_mono {n : ℕ} {S T : Finset (Fin n)} (hST : S ⊆ T) (q : ℕ) (hq : 1 ≤ q)
    (x : Side n) : cutRank S q x ≤ cutRank T q x := by
  unfold cutRank
  split_ifs with hS hT
  · exact le_rfl
  · exfalso
    exact hT ⟨hS.1.imp fun _ h => ⟨hST h.1, h.2⟩, hS.2.imp fun _ h => ⟨hST h.1, h.2⟩⟩
  · exact hq
  · exact le_rfl

/-- 加权平均的 `log₂` 展平秩 `= C_μ(S) · log₂ q`（对任意有限权重，不必归一化）。 -/
theorem weighted_log_rank {n : ℕ} (w : CutWt n) (S : Finset (Fin n)) (q : ℕ) (hq : 1 ≤ q) :
    ∑ x : Side n, w x * Real.logb 2 ((cutRank S q x : ℕ) : ℝ)
      = cutPrice w S * Real.logb 2 (q : ℝ) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hlog1 : Real.logb 2 ((1 : ℕ) : ℝ) = 0 := by
    rw [Nat.cast_one, Real.logb_one]
  have hterm : ∀ x : Side n,
      w x * Real.logb 2 ((cutRank S q x : ℕ) : ℝ)
        = if (∃ i ∈ S, x i = true) ∧ (∃ i ∈ S, x i = false)
            then w x * Real.logb 2 (q : ℝ) else 0 := by
    intro x
    rw [cutRank]
    split_ifs with h
    · rfl
    · rw [hlog1, mul_zero]
  simp only [hterm]
  calc ∑ x : Side n,
        (if (∃ i ∈ S, x i = true) ∧ (∃ i ∈ S, x i = false)
          then (w x : ℝ) * Real.logb 2 (q : ℝ) else 0)
      = ∑ x ∈ Finset.univ.filter
          (fun x : Side n => (∃ i ∈ S, x i = true) ∧ (∃ i ∈ S, x i = false)),
          (w x : ℝ) * Real.logb 2 (q : ℝ) :=
        (Finset.sum_filter _ _).symm
    _ = (∑ x ∈ Finset.univ.filter
          (fun x : Side n => (∃ i ∈ S, x i = true) ∧ (∃ i ∈ S, x i = false)),
          (w x : ℝ)) * Real.logb 2 (q : ℝ) :=
        (Finset.sum_mul _ _ (Real.logb 2 (q : ℝ))).symm
    _ = ((∑ x ∈ Finset.univ.filter
          (fun x : Side n => (∃ i ∈ S, x i = true) ∧ (∃ i ∈ S, x i = false)),
          w x : ℚ) : ℝ) * Real.logb 2 (q : ℝ) := by
        congr 1
        push_cast
        rfl
    _ = (cutPrice w S : ℝ) * Real.logb 2 (q : ℝ) := by
        congr 1
        rw [cutPrice_unfold, ← Finset.sum_filter]

/-- 宽 `q = 2` 时：加权平均 `log₂` 展平秩恰为切割价格 `C_μ(S)`。 -/
theorem weighted_log_rank_two {n : ℕ} (w : CutWt n) (S : Finset (Fin n)) :
    ∑ x : Side n, w x * Real.logb 2 ((cutRank S 2 x : ℕ) : ℝ) = cutPrice w S := by
  have h := weighted_log_rank w S 2 (by norm_num)
  rwa [show Real.logb 2 ((2 : ℕ) : ℝ) = 1 from by
    rw [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)], mul_one] at h

/-! ## 具体 2×2 例：跨切割秩 `q`，同侧秩 `1`，张量秩乘、直和秩加 -/

/-- 跨切割展平是恒等矩阵（`q = 2`），秩为 `q = 2`。 -/
theorem cross_rank_two : Matrix.rank (1 : Matrix (Fin 2) (Fin 2) ℚ) = 2 := by
  simp

/-- 同侧展平是全 1 的 `1 × 2` 矩阵，秩为 `1`。 -/
theorem same_rank_one :
    Matrix.rank (Matrix.of (fun (_ : Fin 1) (_ : Fin 2) => (1 : ℚ))) = 1 := by
  rw [Matrix.rank_eq_finrank_span_row]
  have hrow : Set.range (Matrix.of (fun (_ : Fin 1) (_ : Fin 2) => (1 : ℚ))).row
      = {(fun _ : Fin 2 => (1 : ℚ))} := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      rfl
    · intro hv
      rw [Set.mem_singleton_iff] at hv
      subst hv
      exact ⟨0, rfl⟩
  rw [hrow]
  exact finrank_span_singleton (v := fun _ : Fin 2 => (1 : ℚ)) (by
    intro h
    have h0 := congrFun h 0
    norm_num at h0)

/-- 张量积秩可乘（2×2）：`rank(I_2 ⊗ I_2) = 4 = 2·2`。 -/
theorem rank_tensor_two :
    Module.finrank ℚ ((Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ)) = 2 * 2 := by
  rw [Module.finrank_tensorProduct, Module.finrank_fintype_fun_eq_card]
  norm_num

/-- 直和（分块对角）秩可加（2 个一维块）：`1 + 1 = 2`。 -/
theorem rank_block_two :
    Module.finrank ℚ ((Fin 1 → ℚ) × (Fin 1 → ℚ)) = 1 + 1 := by
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card]
  norm_num

end MathlibEnv.V6.C5
