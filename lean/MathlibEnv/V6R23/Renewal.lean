/-
# MathlibEnv.V6R23.Renewal

R23 §D.2 的**纯数列**部分：等待尾的更新核 `w` 及其势函数 `b, L, V`。

本文件只做纯有理数列，不涉及机器（真实带符号流的接通在 `SyncExact.lean`）：

* `b : ℤ → ℚ`：`b_i = 0 (i < 0)`，`b_0 = 1`，`b_k = (b_{k-15}+b_{k-16})/2 (k ≥ 1)`；
* `w : ℕ → ℚ`：`w_k = (b_{k-15} - b_{k-16})/2`（`w_1..w_14 = 0`，`w_15 = 1/2`，`w_16 = -1/2`，
  `w_k = (w_{k-15}+w_{k-16})/2` 对 `k ≥ 17`）；
* `L_k = ∑_{i=1}^{15} b_{k-i} + (1/2) b_{k-16}`，`V_k = ∑_{i=1}^{15} b_{k-i}² + (1/2) b_{k-16}²`；
* `L_k = 1`（`k ≥ 1`），`V_1 = 1`，`V_k - V_{k+1} = w_k²`；
* 望远镜：`∑_{k=1}^{N} w_k² = 1 - V_{N+1} ≤ 1`，故 `w_k → 0`；
* 由 `b_j - b_{j-1} = 2 w_{j+15}` 得相邻差 `→ 0`；再用 `L_k = 1` 与权重和 `31/2`
  得 `b_j → 2/31`（不是仅由相邻差趋零）；
* 于是 `V_k → 2/31`，望远镜和 `∑_{k≥1} w_k² = 29/31`（实 `HasSum` 与 `tsum`）；
* `w` 不可能有连续 16 项全零（反推 `b` 最终恒定 → `L` 钉住常数为 `2/31` → 反推 `b_0` 冲突）。

所有 `ℚ` 恒等式在 `ℚ` 中证明；极限/无穷和用 `ℝ` 中的标准 `Filter.Tendsto` / `HasSum`
陈述（经有理数强制转换）。全部证明由 `propext`/`Classical.choice`/`Quot.sound` 支撑。
-/
import Mathlib

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

open Finset Filter
open scoped BigOperators Topology

namespace MathlibEnv.V6R23.Renewal

/-! ## 一、数列 `b` 与 `w` -/

/-- 非负索引的 `b`：`b_0 = 1`，`b_k = (b_{k-15} + b_{k-16})/2`（负下标视为 0）。 -/
noncomputable def bNat (k : ℕ) : ℚ :=
  if k = 0 then 1
  else
    ((if 15 ≤ k then bNat (k - 15) else 0) +
      (if 16 ≤ k then bNat (k - 16) else 0)) / 2
termination_by k
decreasing_by all_goals omega

/-- 整数索引的 `b`：负下标为 0。 -/
noncomputable def b (k : ℤ) : ℚ := if 0 ≤ k then bNat k.toNat else 0

/-- 递推核 `w_k = (b_{k-15} - b_{k-16})/2`。 -/
noncomputable def w (k : ℕ) : ℚ := (b ((k : ℤ) - 15) - b ((k : ℤ) - 16)) / 2

lemma b_of_nonneg (n : ℕ) : b (n : ℤ) = bNat n := by
  simp [b]

lemma b_of_neg {k : ℤ} (hk : k < 0) : b k = 0 := by
  simp [b, not_le.mpr hk]

lemma b_zero : b 0 = 1 := by
  simp [b, bNat]

lemma bNat_succ (k : ℕ) :
    bNat (k + 1) =
      ((if 15 ≤ k + 1 then bNat (k + 1 - 15) else 0) +
        (if 16 ≤ k + 1 then bNat (k + 1 - 16) else 0)) / 2 := by
  rw [bNat]
  simp

lemma b_succ {k : ℤ} (hk : 1 ≤ k) : b k = (b (k - 15) + b (k - 16)) / 2 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = (n : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
  have hA : b ((n : ℤ) + 1 - 15) = (if 15 ≤ n + 1 then bNat (n + 1 - 15) else 0) := by
    by_cases h : 15 ≤ n + 1
    · have h' : ((n : ℤ) + 1 - 15) = ((n + 1 - 15 : ℕ) : ℤ) := by omega
      rw [h', b_of_nonneg, if_pos h]
    · have hlt : ((n : ℤ) + 1 - 15) < 0 := by omega
      rw [b_of_neg hlt, if_neg h]
  have hB : b ((n : ℤ) + 1 - 16) = (if 16 ≤ n + 1 then bNat (n + 1 - 16) else 0) := by
    by_cases h : 16 ≤ n + 1
    · have h' : ((n : ℤ) + 1 - 16) = ((n + 1 - 16 : ℕ) : ℤ) := by omega
      rw [h', b_of_nonneg, if_pos h]
    · have hlt : ((n : ℤ) + 1 - 16) < 0 := by omega
      rw [b_of_neg hlt, if_neg h]
  rw [hA, hB, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; try ring,
    b_of_nonneg, bNat_succ n]
  try ring

lemma b_sub_eq (n : ℕ) : b ((n : ℤ) + 1) - b (n : ℤ) = 2 * w (n + 16) := by
  unfold w
  have e1 : ((n + 16 : ℕ) : ℤ) - 15 = (n : ℤ) + 1 := by push_cast; ring
  have e2 : ((n + 16 : ℕ) : ℤ) - 16 = (n : ℤ) := by push_cast; ring
  rw [e1, e2]
  ring

/-! ### `w` 的初值与递推 -/

lemma w_eq (k : ℕ) : w k = (b ((k : ℤ) - 15) - b ((k : ℤ) - 16)) / 2 := rfl

lemma w_of_lt_15 {k : ℕ} (hk : k < 15) : w k = 0 := by
  unfold w
  have h1 : (k : ℤ) - 15 < 0 := by omega
  have h2 : (k : ℤ) - 16 < 0 := by omega
  rw [b_of_neg h1, b_of_neg h2]
  ring

lemma w_15 : w 15 = 1 / 2 := by
  norm_num [w, b, bNat]

lemma w_16 : w 16 = -1 / 2 := by
  norm_num [w, b, bNat]

/-- `w` 的递推：`w_k = (w_{k-15} + w_{k-16})/2`（`k ≥ 17`）。 -/
lemma w_succ {k : ℕ} (hk : 17 ≤ k) : w k = (w (k - 15) + w (k - 16)) / 2 := by
  have hk15 : 15 ≤ k := by omega
  have hk16 : 16 ≤ k := by omega
  have h1 : (1 : ℤ) ≤ (k : ℤ) - 15 := by omega
  have h2 : (1 : ℤ) ≤ (k : ℤ) - 16 := by omega
  have e1 : ((k : ℤ) - 15 - 15) = (k : ℤ) - 30 := by ring
  have e2 : ((k : ℤ) - 15 - 16) = (k : ℤ) - 31 := by ring
  have e3 : ((k : ℤ) - 16 - 15) = (k : ℤ) - 31 := by ring
  have e4 : ((k : ℤ) - 16 - 16) = (k : ℤ) - 32 := by ring
  have c1 : ((k - 15 : ℕ) : ℤ) - 15 = (k : ℤ) - 30 := by
    rw [Nat.cast_sub hk15]; ring
  have c2 : ((k - 15 : ℕ) : ℤ) - 16 = (k : ℤ) - 31 := by
    rw [Nat.cast_sub hk15]; ring
  have c3 : ((k - 16 : ℕ) : ℤ) - 15 = (k : ℤ) - 31 := by
    rw [Nat.cast_sub hk16]; ring
  have c4 : ((k - 16 : ℕ) : ℤ) - 16 = (k : ℤ) - 32 := by
    rw [Nat.cast_sub hk16]; ring
  unfold w
  rw [b_succ h1, b_succ h2, e1, e2, e3, e4]
  rw [c1, c2, c3, c4]
  ring


/-! ## 二、守恒量 `L` 与势函数 `V` -/

/-- 线性守恒量：`L_k = ∑_{i=1}^{15} b_{k-i} + (1/2) b_{k-16}`。 -/
noncomputable def L (k : ℤ) : ℚ :=
  (∑ i ∈ Finset.range 15, b (k - ((i : ℤ) + 1))) + (1 / 2) * b (k - 16)

/-- 平方势函数：`V_k = ∑_{i=1}^{15} b_{k-i}² + (1/2) b_{k-16}²`。 -/
noncomputable def V (k : ℤ) : ℚ :=
  (∑ i ∈ Finset.range 15, (b (k - ((i : ℤ) + 1))) ^ 2) + (1 / 2) * (b (k - 16)) ^ 2

lemma L_succ {k : ℤ} (hk : 1 ≤ k) : L (k + 1) = L k := by
  unfold L
  have hA :
      (∑ i ∈ Finset.range 15, b (k + 1 - ((i : ℤ) + 1))) =
        ∑ i ∈ Finset.range 15, b (k - (i : ℤ)) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 1
    ring
  have hB :
      (∑ i ∈ Finset.range 15, b (k - (i : ℤ))) =
        (∑ i ∈ Finset.range 14, b (k - ((i : ℤ) + 1))) + b k := by
    rw [Finset.sum_range_succ' (fun i : ℕ => b (k - (i : ℤ))) 14]
    have hs : (∑ x ∈ Finset.range 14, b (k - ((x + 1 : ℕ) : ℤ))) =
        ∑ x ∈ Finset.range 14, b (k - ((x : ℤ) + 1)) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      congr 1 <;> push_cast <;> try ring
    rw [hs]
    have h0 : b (k - ((0 : ℕ) : ℤ)) = b k := by norm_num
    rw [h0]
  have hC :
      (∑ i ∈ Finset.range 15, b (k - ((i : ℤ) + 1))) =
        (∑ i ∈ Finset.range 14, b (k - ((i : ℤ) + 1))) + b (k - 15) := by
    rw [Finset.sum_range_succ (fun i : ℕ => b (k - ((i : ℤ) + 1))) 14]
    have h14 : b (k - (((14 : ℕ) : ℤ) + 1)) = b (k - 15) := by norm_num
    rw [h14]
  rw [hA, hB, hC]
  have hb : b k = (b (k - 15) + b (k - 16)) / 2 := b_succ hk
  rw [hb]
  ring

lemma L_one : L 1 = 1 := by
  unfold L
  have hsum : (∑ i ∈ Finset.range 15, b (1 - ((i : ℤ) + 1))) = 1 := by
    rw [Finset.sum_eq_single 0]
    · norm_num [b, bNat]
    · intro i _ hi
      have hneg : (1 : ℤ) - ((i : ℤ) + 1) < 0 := by
        have : (i : ℤ) ≥ 1 := by exact_mod_cast Nat.pos_of_ne_zero hi
        omega
      rw [b_of_neg hneg]
    · intro h
      exact absurd (Finset.mem_range.mpr (by norm_num)) h
  have h16 : b ((1 : ℤ) - 16) = 0 := by
    have hneg : (1 : ℤ) - 16 < 0 := by norm_num
    exact b_of_neg hneg
  rw [hsum, h16]
  norm_num

lemma L_eq_one {k : ℤ} (hk : 1 ≤ k) : L k = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = 1 + n := ⟨(k - 1).toNat, by omega⟩
  clear hk
  induction n with
  | zero => norm_num [L_one]
  | succ n ih =>
    have : (1 : ℤ) + ((n + 1 : ℕ) : ℤ) = (1 + (n : ℤ)) + 1 := by push_cast; ring
    rw [this, L_succ (by omega)]
    exact ih

lemma V_nonneg (k : ℤ) : 0 ≤ V k := by
  unfold V
  apply add_nonneg
  · exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  · exact mul_nonneg (by norm_num) (sq_nonneg _)

lemma V_one : V 1 = 1 := by
  unfold V
  have hsum : (∑ i ∈ Finset.range 15, (b (1 - ((i : ℤ) + 1))) ^ 2) = 1 := by
    rw [Finset.sum_eq_single 0]
    · norm_num [b, bNat]
    · intro i _ hi
      have hneg : (1 : ℤ) - ((i : ℤ) + 1) < 0 := by
        have : (i : ℤ) ≥ 1 := by exact_mod_cast Nat.pos_of_ne_zero hi
        omega
      rw [b_of_neg hneg]
      norm_num
    · intro h
      exact absurd (Finset.mem_range.mpr (by norm_num)) h
  have h16 : b ((1 : ℤ) - 16) = 0 := by
    have hneg : (1 : ℤ) - 16 < 0 := by norm_num
    exact b_of_neg hneg
  rw [hsum, h16]
  norm_num

/-- 平方势差：`V_k - V_{k+1} = w_k²`（`k ≥ 1`）。 -/
lemma V_diff (n : ℕ) (hn : 1 ≤ n) : V (n : ℤ) - V ((n : ℤ) + 1) = (w n) ^ 2 := by
  unfold V w
  have hA :
      (∑ i ∈ Finset.range 15, (b ((n : ℤ) + 1 - ((i : ℤ) + 1))) ^ 2) =
        ∑ i ∈ Finset.range 15, (b ((n : ℤ) - (i : ℤ))) ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 2
    ring
  have hB :
      (∑ i ∈ Finset.range 15, (b ((n : ℤ) - (i : ℤ))) ^ 2) =
        (∑ i ∈ Finset.range 14, (b ((n : ℤ) - ((i : ℤ) + 1))) ^ 2) + (b (n : ℤ)) ^ 2 := by
    rw [Finset.sum_range_succ' (fun i : ℕ => (b ((n : ℤ) - (i : ℤ))) ^ 2) 14]
    have hs : (∑ x ∈ Finset.range 14, (b ((n : ℤ) - ((x + 1 : ℕ) : ℤ))) ^ 2) =
        ∑ x ∈ Finset.range 14, (b ((n : ℤ) - ((x : ℤ) + 1))) ^ 2 := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      congr 2 <;> push_cast <;> try ring
    rw [hs]
    have h0 : (b ((n : ℤ) - ((0 : ℕ) : ℤ))) ^ 2 = (b (n : ℤ)) ^ 2 := by norm_num
    rw [h0]
  have hC :
      (∑ i ∈ Finset.range 15, (b ((n : ℤ) - ((i : ℤ) + 1))) ^ 2) =
        (∑ i ∈ Finset.range 14, (b ((n : ℤ) - ((i : ℤ) + 1))) ^ 2) + (b ((n : ℤ) - 15)) ^ 2 := by
    rw [Finset.sum_range_succ (fun i : ℕ => (b ((n : ℤ) - ((i : ℤ) + 1))) ^ 2) 14]
    have h14 : (b ((n : ℤ) - (((14 : ℕ) : ℤ) + 1))) ^ 2 = (b ((n : ℤ) - 15)) ^ 2 := by
      norm_num
    rw [h14]
  rw [hA, hB, hC]
  have hb : b (n : ℤ) = (b ((n : ℤ) - 15) + b ((n : ℤ) - 16)) / 2 := b_succ (by omega)
  rw [hb]
  ring

/-- 望远镜：`∑_{k=1}^{N} w_k² = 1 - V_{N+1}`。 -/
lemma telescope (N : ℕ) : (∑ k ∈ Finset.range N, (w (k + 1)) ^ 2) = 1 - V ((N : ℤ) + 1) := by
  induction N with
  | zero => simp [V_one]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hcast : ((N + 1 : ℕ) : ℤ) = (N : ℤ) + 1 := by push_cast; ring
    have hdiff := V_diff (N + 1) (by omega)
    rw [hcast] at hdiff
    rw [hcast]
    linarith

lemma sum_sq_le_one (N : ℕ) : (∑ k ∈ Finset.range N, (w (k + 1)) ^ 2) ≤ 1 := by
  rw [telescope N]
  have hV := V_nonneg ((N : ℤ) + 1)
  linarith

/-! ## 三、极限：`w → 0`，`b → 2/31`，`V → 2/31` -/

/-- 实数化的 `b`。 -/
noncomputable def bR (n : ℕ) : ℝ := (b (n : ℤ) : ℝ)

/-- 实数化的 `w`。 -/
noncomputable def wR (n : ℕ) : ℝ := (w n : ℝ)

lemma sum_wR_sq_eq (N : ℕ) :
    (∑ k ∈ Finset.range N, (wR (k + 1)) ^ 2) = 1 - (V ((N : ℤ) + 1) : ℝ) := by
  have hcast :
      (∑ k ∈ Finset.range N, (wR (k + 1)) ^ 2) =
        ((∑ k ∈ Finset.range N, (w (k + 1)) ^ 2 : ℚ) : ℝ) := by
    rw [Rat.cast_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Rat.cast_pow]
    rfl
  rw [hcast, telescope N]
  push_cast
  ring

lemma wR_sq_summable : Summable (fun k : ℕ => (wR (k + 1)) ^ 2) := by
  refine summable_of_sum_range_le (fun k => sq_nonneg _) (c := 1) (fun N => ?_)
  rw [sum_wR_sq_eq N]
  have hV : (0 : ℝ) ≤ (V ((N : ℤ) + 1) : ℝ) := by exact_mod_cast V_nonneg ((N : ℤ) + 1)
  linarith

/-- `w_k → 0`（实数列）。 -/
lemma wR_tendsto_zero : Tendsto wR atTop (𝓝 0) := by
  have hsq : Tendsto (fun k : ℕ => (wR (k + 1)) ^ 2) atTop (𝓝 0) :=
    wR_sq_summable.tendsto_atTop_zero
  have habs : Tendsto (fun k : ℕ => |wR (k + 1)|) atTop (𝓝 0) := by
    have h := hsq.sqrt
    simpa [Real.sqrt_sq_eq_abs] using h
  have h1 : Tendsto (fun n : ℕ => wR (n + 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    simpa [Function.comp_def] using habs
  exact (tendsto_add_atTop_iff_nat (f := wR) (l := 𝓝 (0 : ℝ)) 1).mp h1

lemma bR_diff (n : ℕ) : bR (n + 1) - bR n = 2 * wR (n + 16) := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (b_sub_eq n)
  push_cast at h
  simpa [bR, wR, Nat.cast_add, Nat.cast_one] using h

/-- 由 `w_k → 0` 得相邻差 `b_{n+1} - b_n → 0`。 -/
lemma bR_diff_tendsto_zero : Tendsto (fun n : ℕ => bR (n + 1) - bR n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 2 * wR (n + 16)) atTop (𝓝 (2 * 0)) :=
    (tendsto_const_nhds (x := (2 : ℝ))).mul (wR_tendsto_zero.comp (tendsto_add_atTop_nat 16))
  simpa [bR_diff] using h

lemma L_cast (m : ℕ) :
    ((L ((m : ℤ) + 16) : ℚ) : ℝ) =
      (∑ i ∈ Finset.range 15, bR (m + 15 - i)) + (1 / 2) * bR m := by
  unfold L
  push_cast
  congr 1
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi14 : i ≤ 14 := by
      have := Finset.mem_range.mp hi
      omega
    have hidx : ((m : ℤ) + 16 - ((i : ℤ) + 1)) = ((m + 15 - i : ℕ) : ℤ) := by
      rw [show ((m + 15 - i : ℕ) : ℤ) = (m : ℤ) + 15 - i by
        push_cast [show i ≤ m + 15 by omega]; ring]
      ring
    rw [hidx]
    rfl
  · have hidx : ((m : ℤ) + 16 - 16) = (m : ℤ) := by ring
    rw [hidx]
    rfl

lemma V_cast (m : ℕ) :
    ((V ((m : ℤ) + 16) : ℚ) : ℝ) =
      (∑ i ∈ Finset.range 15, (bR (m + 15 - i)) ^ 2) + (1 / 2) * (bR m) ^ 2 := by
  unfold V
  push_cast
  congr 1
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi14 : i ≤ 14 := by
      have := Finset.mem_range.mp hi
      omega
    have hidx : ((m : ℤ) + 16 - ((i : ℤ) + 1)) = ((m + 15 - i : ℕ) : ℤ) := by
      rw [show ((m + 15 - i : ℕ) : ℤ) = (m : ℤ) + 15 - i by
        push_cast [show i ≤ m + 15 by omega]; ring]
      ring
    rw [hidx]
    rfl
  · have hidx : ((m : ℤ) + 16 - 16) = (m : ℤ) := by ring
    rw [hidx]
    rfl

/-- `b_n → 2/31`：由 `w → 0` 给相邻差小，再用 `L_k = 1` 钉住极限。 -/
lemma bR_tendsto : Tendsto bR atTop (𝓝 (2 / 31 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε * 31 / 1800 := by positivity
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp wR_tendsto_zero) (ε * 31 / 1800) hδ
  refine ⟨N0 + 31, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have hstep : ∀ j : ℕ, N0 ≤ j → |bR (j + 1) - bR j| < ε * 31 / 900 := by
    intro j hj
    rw [bR_diff j, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hw := hN0 (j + 16) (by omega)
    rw [Real.dist_eq] at hw
    have hw' : |wR (j + 16)| < ε * 31 / 1800 := by simpa using hw
    nlinarith [hw']
  have hdist : ∀ d : ℕ, d ≤ 15 → |bR (n + d) - bR n| ≤ d * (ε * 31 / 900) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp
    | succ d ih =>
      intro hd
      have hrew : bR (n + (d + 1)) - bR n =
          (bR (n + d + 1) - bR (n + d)) + (bR (n + d) - bR n) := by
        rw [show n + (d + 1) = n + d + 1 by omega]
        ring
      rw [hrew]
      have h2 : |bR (n + d + 1) - bR (n + d)| < ε * 31 / 900 := hstep (n + d) (by omega)
      have h3 : |bR (n + d) - bR n| ≤ d * (ε * 31 / 900) := ih (by omega)
      have h4 := abs_add_le (bR (n + d + 1) - bR (n + d)) (bR (n + d) - bR n)
      have h5 : ((d + 1 : ℕ) : ℝ) * (ε * 31 / 900) = d * (ε * 31 / 900) + ε * 31 / 900 := by
        push_cast
        ring
      rw [h5]
      linarith
  have hLcast : (∑ i ∈ Finset.range 15, bR (n + 15 - i)) + (1 / 2) * bR n = 1 := by
    have h := L_cast n
    rw [L_eq_one (k := (n : ℤ) + 16) (by omega)] at h
    push_cast at h
    exact h.symm
  have hsumdiff :
      (∑ i ∈ Finset.range 15, (bR (n + 15 - i) - bR n)) = 1 - (31 / 2) * bR n := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h1 : (∑ i ∈ Finset.range 15, bR (n + 15 - i)) = 1 - (1 / 2) * bR n := by
      linarith [hLcast]
    rw [h1]
    ring
  have habs : |1 - (31 / 2) * bR n| ≤ 225 * (ε * 31 / 900) := by
    rw [← hsumdiff]
    calc |∑ i ∈ Finset.range 15, (bR (n + 15 - i) - bR n)|
        ≤ ∑ i ∈ Finset.range 15, |bR (n + 15 - i) - bR n| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range 15, (15 * (ε * 31 / 900)) := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          have hi14 : i ≤ 14 := by
            have := Finset.mem_range.mp hi
            omega
          have h := hdist (15 - i) (by omega)
          rw [show n + (15 - i) = n + 15 - i by omega] at h
          have hle : ((15 - i : ℕ) : ℝ) * (ε * 31 / 900) ≤ 15 * (ε * 31 / 900) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast (show 15 - i ≤ 15 by omega)
          linarith
      _ = 225 * (ε * 31 / 900) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          norm_num
          ring
  have h31 : |bR n - 2 / 31| = (2 / 31) * |1 - (31 / 2) * bR n| := by
    have heq : bR n - 2 / 31 = -(2 / 31) * (1 - (31 / 2) * bR n) := by ring
    rw [heq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 31)]
  rw [h31]
  have hfin : (2 / 31) * (225 * (ε * 31 / 900)) = ε / 2 := by ring
  calc (2 / 31) * |1 - (31 / 2) * bR n|
      ≤ (2 / 31) * (225 * (ε * 31 / 900)) :=
        mul_le_mul_of_nonneg_left habs (by norm_num)
    _ = ε / 2 := hfin
    _ < ε := by linarith

/-- `b_j → 2/31`（`ℤ` 索引、实数值）。 -/
lemma b_tendsto : Tendsto (fun j : ℤ => (b j : ℝ)) atTop (𝓝 (2 / 31 : ℝ)) := by
  have h : Tendsto (fun n : ℕ => (b (n : ℤ) : ℝ)) atTop (𝓝 (2 / 31 : ℝ)) := bR_tendsto
  have hnat : Tendsto (fun j : ℤ => j.toNat) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    rw [Filter.eventually_atTop]
    refine ⟨(B : ℤ), fun j hj => ?_⟩
    have h0 : 0 ≤ j := by omega
    have hje : (j.toNat : ℤ) = j := Int.toNat_of_nonneg h0
    omega
  have hcomp := h.comp hnat
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_atTop.2 ⟨(0 : ℤ), fun j hj => hj⟩] with j hj
  have h0 : 0 ≤ j := hj
  have hje : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg h0
  simp [bR, hje]

/-- `V_k → 2/31`（实数列）。 -/
lemma V_tendsto : Tendsto (fun n : ℕ => (V (n : ℤ) : ℝ)) atTop (𝓝 (2 / 31 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set c : ℝ := 2 / 31 with hcdef
  set δ : ℝ := min (ε / 40) (1 / 40) with hδdef
  have hδpos : 0 < δ := by rw [hδdef]; positivity
  have hδle : δ ≤ ε / 40 := min_le_left _ _
  have hδle1 : δ ≤ 1 / 40 := min_le_right _ _
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp bR_tendsto) δ hδpos
  refine ⟨N0 + 16, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 16 := ⟨n - 16, by omega⟩
  rw [Real.dist_eq]
  have hV := V_cast m
  rw [show ((m + 16 : ℕ) : ℤ) = (m : ℤ) + 16 by push_cast; ring, hV]
  have hclose : ∀ x : ℕ, m ≤ x → |bR x - c| < δ := by
    intro x hx
    have h := hN0 x (by omega)
    rw [Real.dist_eq] at h
    have h' : |bR x - 2 / 31| < δ := by simpa using h
    simpa [hcdef] using h'
  have hterm : ∀ x : ℕ, m ≤ x → |(bR x) ^ 2 - c ^ 2| ≤ δ * (191 / 1240) := by
    intro x hx
    have hb := hclose x hx
    have hsum : |bR x + c| ≤ δ + 4 / 31 := by
      have heq : bR x + c = (bR x - c) + 2 * c := by ring
      rw [heq]
      have h2c : |2 * c| = 4 / 31 := by
        rw [hcdef, abs_of_pos (by norm_num : (0 : ℝ) < 2 * (2 / 31))]
        norm_num
      calc |(bR x - c) + 2 * c| ≤ |bR x - c| + |2 * c| := abs_add_le _ _
        _ ≤ δ + 4 / 31 := by rw [h2c]; linarith
    have hsq : (bR x) ^ 2 - c ^ 2 = (bR x - c) * (bR x + c) := by ring
    rw [hsq, abs_mul]
    have h3 : δ + 4 / 31 ≤ 191 / 1240 := by
      have : δ ≤ 1 / 40 := hδle1
      norm_num at this ⊢
      linarith
    calc |bR x - c| * |bR x + c|
        ≤ δ * (δ + 4 / 31) :=
          mul_le_mul (le_of_lt hb) hsum (abs_nonneg _) hδpos.le
      _ ≤ δ * (191 / 1240) := mul_le_mul_of_nonneg_left h3 hδpos.le
  have hA : |(∑ i ∈ Finset.range 15, (bR (m + 15 - i)) ^ 2) - 15 * c ^ 2| ≤
      15 * (δ * (191 / 1240)) := by
    have hsum15 :
        (∑ i ∈ Finset.range 15, (bR (m + 15 - i)) ^ 2) - 15 * c ^ 2 =
          ∑ i ∈ Finset.range 15, ((bR (m + 15 - i)) ^ 2 - c ^ 2) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      norm_num
    rw [hsum15]
    calc |∑ i ∈ Finset.range 15, ((bR (m + 15 - i)) ^ 2 - c ^ 2)|
        ≤ ∑ i ∈ Finset.range 15, |(bR (m + 15 - i)) ^ 2 - c ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range 15, (δ * (191 / 1240)) :=
          Finset.sum_le_sum (fun i hi => hterm (m + 15 - i) (by
            have := Finset.mem_range.mp hi
            omega))
      _ = 15 * (δ * (191 / 1240)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          norm_num
  have hB : |(1 / 2) * ((bR m) ^ 2 - c ^ 2)| ≤ (1 / 2) * (δ * (191 / 1240)) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left (hterm m le_rfl) (by norm_num)
  have hc : 15 * c ^ 2 + (1 / 2) * c ^ 2 = c := by
    rw [hcdef]
    norm_num
  have hdecomp :
      (∑ i ∈ Finset.range 15, (bR (m + 15 - i)) ^ 2) + (1 / 2) * (bR m) ^ 2 - c =
        ((∑ i ∈ Finset.range 15, (bR (m + 15 - i)) ^ 2) - 15 * c ^ 2) +
          (1 / 2) * ((bR m) ^ 2 - c ^ 2) := by
    rw [← hc]
    ring
  have htotal :
      |(∑ i ∈ Finset.range 15, (bR (m + 15 - i)) ^ 2) + (1 / 2) * (bR m) ^ 2 - c| ≤
        (31 / 2) * (δ * (191 / 1240)) := by
    rw [hdecomp]
    calc |((∑ i ∈ Finset.range 15, (bR (m + 15 - i)) ^ 2) - 15 * c ^ 2) +
            (1 / 2) * ((bR m) ^ 2 - c ^ 2)|
        ≤ |(∑ i ∈ Finset.range 15, (bR (m + 15 - i)) ^ 2) - 15 * c ^ 2| +
            |(1 / 2) * ((bR m) ^ 2 - c ^ 2)| := abs_add_le _ _
      _ ≤ 15 * (δ * (191 / 1240)) + (1 / 2) * (δ * (191 / 1240)) := add_le_add hA hB
      _ = (31 / 2) * (δ * (191 / 1240)) := by ring
  have hfinal : (31 / 2) * (δ * (191 / 1240)) < ε := by
    have h1 : δ * (191 / 1240) ≤ (ε / 40) * (191 / 1240) :=
      mul_le_mul_of_nonneg_right hδle (by norm_num)
    have h2 : (31 / 2) * (δ * (191 / 1240)) ≤ (31 / 2) * ((ε / 40) * (191 / 1240)) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    have h3 : (31 / 2) * ((ε / 40) * (191 / 1240)) = (5921 / 99200) * ε := by ring
    have h4 : (5921 / 99200 : ℝ) < 1 := by norm_num
    have h5 : (5921 / 99200 : ℝ) * ε < 1 * ε := mul_lt_mul_of_pos_right h4 hε
    linarith
  linarith

/-- `∑_{k≥1} w_k² = 29/31`（实数 `HasSum`）。 -/
theorem wR_sq_hasSum : HasSum (fun k : ℕ => (wR (k + 1)) ^ 2) (29 / 31 : ℝ) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => sq_nonneg _)]
  have hV : Tendsto (fun N : ℕ => (V ((N : ℤ) + 1) : ℝ)) atTop (𝓝 (2 / 31 : ℝ)) := by
    have h := V_tendsto.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using h
  have h1 : Tendsto (fun N : ℕ => (1 : ℝ) - (V ((N : ℤ) + 1) : ℝ)) atTop
      (𝓝 (29 / 31 : ℝ)) := by
    have h : Tendsto (fun N : ℕ => (1 : ℝ) - (V ((N : ℤ) + 1) : ℝ)) atTop
        (𝓝 ((1 : ℝ) - 2 / 31)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub hV
    have h3 : (1 : ℝ) - 2 / 31 = 29 / 31 := by norm_num
    rwa [h3] at h
  refine h1.congr' ?_
  filter_upwards with N
  exact (sum_wR_sq_eq N).symm

/-- `∑_{k≥1} w_k² = 29/31`（`tsum` 形式）。 -/
theorem wR_sq_tsum : (∑' k : ℕ, (wR (k + 1)) ^ 2) = 29 / 31 :=
  wR_sq_hasSum.tsum_eq

/-! ## 四、`w` 不可能连续 16 项全零 -/

/-- 若 `w` 在 `[k, k+15]` 上全零，则此后全零（正向递推）。 -/
lemma w_zero_of_16 {k : ℕ} (hk : 1 ≤ k) (h0 : ∀ j, k ≤ j → j ≤ k + 15 → w j = 0) :
    ∀ j, k ≤ j → w j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    by_cases hjle : j ≤ k + 15
    · exact h0 j hj hjle
    · have hj17 : 17 ≤ j := by omega
      rw [w_succ hj17]
      have h1 : w (j - 15) = 0 := ih (j - 15) (by omega) (by omega)
      have h2 : w (j - 16) = 0 := ih (j - 16) (by omega) (by omega)
      rw [h1, h2]
      ring

/-- 若 `w` 从 `k` 起全零（`k ≥ 16`），则 `b` 从 `k-16` 起恒定。 -/
lemma b_const_of_w_zero {k : ℕ} (hk : 16 ≤ k) (hw : ∀ j, k ≤ j → w j = 0) :
    ∀ j : ℕ, k - 16 ≤ j → b (j : ℤ) = b ((k - 16 : ℕ) : ℤ) := by
  intro j hj
  obtain ⟨d, rfl⟩ : ∃ d, j = (k - 16) + d := ⟨j - (k - 16), by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have hprev : b (((k - 16) + d : ℕ) : ℤ) = b ((k - 16 : ℕ) : ℤ) := ih (by omega)
    have hstep : b (((k - 16) + (d + 1) : ℕ) : ℤ) = b (((k - 16) + d : ℕ) : ℤ) := by
      have h := b_sub_eq ((k - 16) + d)
      have hw0 : w (((k - 16) + d) + 16) = 0 := hw (((k - 16) + d) + 16) (by omega)
      rw [hw0] at h
      have hcast : ((((k - 16) + d : ℕ) : ℤ) + 1) = (((k - 16) + (d + 1) : ℕ) : ℤ) := by
        push_cast
        ring
      rw [hcast] at h
      linarith
    rw [hstep, hprev]

/-- 反推一步：若 `b` 从 `m` 起恒为 `C`，则 `b_{m-1} = C`。 -/
lemma b_back {C : ℚ} {m : ℕ} (hm : 1 ≤ m) (h : ∀ j : ℕ, m ≤ j → b (j : ℤ) = C) :
    b ((m - 1 : ℕ) : ℤ) = C := by
  have h1 : b ((m + 15 : ℕ) : ℤ) = C := h (m + 15) (by omega)
  have h2 : b (m : ℤ) = C := h m (by omega)
  have hb : b ((m + 15 : ℕ) : ℤ) = (b (m : ℤ) + b ((m - 1 : ℕ) : ℤ)) / 2 := by
    have hsucc := b_succ (k := ((m + 15 : ℕ) : ℤ)) (by omega)
    have e1 : (((m + 15 : ℕ) : ℤ) - 15) = (m : ℤ) := by push_cast; ring
    have e2 : (((m + 15 : ℕ) : ℤ) - 16) = ((m - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hm]
      push_cast
      ring
    rw [e1, e2] at hsucc
    exact hsucc
  rw [h1, h2] at hb
  linarith

/-- 若 `b` 从某处起恒为 `C`，则 `b` 处处为 `C`（逐步反推）。 -/
lemma b_all_eq_of_tail {C : ℚ} {m : ℕ} (h : ∀ j : ℕ, m ≤ j → b (j : ℤ) = C) :
    ∀ j : ℕ, b (j : ℤ) = C := by
  have hmain : ∀ r : ℕ, r ≤ m → ∀ j : ℕ, m - r ≤ j → b (j : ℤ) = C := by
    intro r
    induction r with
    | zero =>
      intro _ j hj
      exact h j (by simpa using hj)
    | succ r ih =>
      intro hr j hj
      by_cases hjeq : j = m - (r + 1)
      · have hmr : 1 ≤ m - r := by omega
        have hprev : ∀ j' : ℕ, m - r ≤ j' → b (j' : ℤ) = C :=
          fun j' hj' => ih (by omega) j' hj'
        have hb := b_back (C := C) hmr hprev
        have heq : m - r - 1 = m - (r + 1) := by omega
        rw [heq] at hb
        rw [hjeq]
        exact hb
      · exact ih (by omega) j (by omega)
  intro j
  exact hmain m (le_refl m) j (by omega)

/-- **`w` 无连续 16 项全零**：对任意 `k ≥ 1`，`w_k, …, w_{k+15}` 不全为零。 -/
theorem w_no_16_zero {k : ℕ} (hk : 1 ≤ k) :
    ¬ (∀ j, k ≤ j → j ≤ k + 15 → w j = 0) := by
  intro h0
  by_cases hk15 : k ≤ 15
  · have hw : w 15 = 0 := h0 15 (by omega) (by omega)
    rw [w_15] at hw
    norm_num at hw
  · have hk16 : 16 ≤ k := by omega
    have hw : ∀ j, k ≤ j → w j = 0 := w_zero_of_16 hk h0
    have hconst := b_const_of_w_zero hk16 hw
    have hL := L_eq_one (k := ((k : ℤ) + 1)) (by omega)
    have hLval : L ((k : ℤ) + 1) =
        (∑ i ∈ Finset.range 15, b ((k : ℤ) - (i : ℤ))) + (1 / 2) * b ((k : ℤ) - 15) := by
      unfold L
      congr 1
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        congr 1
        ring
      · congr 1
        ring
    have hterm : ∀ i ∈ Finset.range 15, b ((k : ℤ) - (i : ℤ)) = b ((k - 16 : ℕ) : ℤ) := by
      intro i hi
      have hi14 : i ≤ 14 := by
        have := Finset.mem_range.mp hi
        omega
      have hcast : ((k : ℤ) - (i : ℤ)) = ((k - i : ℕ) : ℤ) := by
        rw [Nat.cast_sub (show i ≤ k by omega)]
        try ring
      rw [hcast]
      exact hconst (k - i) (by omega)
    have hterm15 : b ((k : ℤ) - 15) = b ((k - 16 : ℕ) : ℤ) := by
      have hcast : ((k : ℤ) - 15) = ((k - 15 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (show 15 ≤ k by omega)]
        try ring
      rw [hcast]
      exact hconst (k - 15) (by omega)
    have hCeq : (31 / 2) * b ((k - 16 : ℕ) : ℤ) = 1 := by
      rw [hLval, Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, hterm15] at hL
      norm_num at hL ⊢
      linarith
    have hC : b ((k - 16 : ℕ) : ℤ) = 2 / 31 := by linarith
    by_cases hk16eq : k = 16
    · have h0' : (0 : ℕ) = k - 16 := by omega
      have : b ((0 : ℕ) : ℤ) = 2 / 31 := by rw [h0']; exact hC
      rw [show ((0 : ℕ) : ℤ) = 0 by norm_num, b_zero] at this
      norm_num at this
    · have hk17 : 17 ≤ k := by omega
      have htail : ∀ j : ℕ, k - 16 ≤ j → b (j : ℤ) = 2 / 31 := by
        intro j hj
        rw [← hC]
        exact hconst j hj
      have hall := b_all_eq_of_tail htail
      have hb0 : b ((0 : ℕ) : ℤ) = 2 / 31 := hall 0
      rw [show ((0 : ℕ) : ℤ) = 0 by norm_num, b_zero] at hb0
      norm_num at hb0

end MathlibEnv.V6R23.Renewal
