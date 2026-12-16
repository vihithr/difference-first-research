/-
# MathlibEnv.Track6b_SanovPinsker

主线六 Track 6 的 T6.4（有限 Pinsker 不等式）与 T6.3（型类法与有限 Sanov 上界）。

## 内容

* `two_mul_sub_div_le_log`：标量对数下界 `2(u-1)/(u+1) ≤ log u`（`u ≥ 1`）。
* `sum_mul_log_div_ge`：对数求和不增（合并分箱）`A log(A/B) ≤ ∑ aᵢ log(aᵢ/bᵢ)`。
* `binary_pinsker`：二元单变量 Pinsker `2(p-q)² ≤ p log(p/q) + (1-p) log((1-p)/(1-q))`。
* `pinsker_inequality`：有限 Pinsker 不等式
  `klDiv P Q ≥ (1/(2 log 2)) (∑ |Pᵢ-Qᵢ|)²`。

熵与 KL 均以 bit 为单位（`Real.logb 2`）。
-/
import MathlibEnv.Common

noncomputable section

open Finset
open scoped BigOperators
open Classical

namespace MathlibEnv.Track6b

/-! ## 0. 标量对数工具 -/

/-- 对 `u ≥ 1` 有 `2(u-1)/(u+1) ≤ log u`（atanh 形式的一阶下界，来自 `Real.sum_range_le_log_div`）。 -/
theorem two_mul_sub_div_le_log {u : ℝ} (hu : 1 ≤ u) :
    2 * (u - 1) / (u + 1) ≤ Real.log u := by
  rcases eq_or_lt_of_le hu with h | h
  · rw [← h]; norm_num
  · have h1 : (0 : ℝ) < u + 1 := by linarith
    have hx0 : 0 ≤ (u - 1) / (u + 1) := by positivity
    have hx1 : (u - 1) / (u + 1) < 1 := by
      rw [div_lt_one h1]; linarith
    have key := Real.sum_range_le_log_div hx0 hx1 1
    rw [Finset.sum_range_one] at key
    norm_num at key
    have hxval : (1 + (u - 1) / (u + 1)) / (1 - (u - 1) / (u + 1)) = u := by
      field_simp
      ring
    rw [hxval] at key
    have h2 : 2 * ((u - 1) / (u + 1)) ≤ Real.log u := by linarith
    calc 2 * (u - 1) / (u + 1) = 2 * ((u - 1) / (u + 1)) := by ring
      _ ≤ Real.log u := h2

/-! ## 1. 合并分箱：对数求和不增 -/

/-- **对数求和不增**：若 `a ≥ 0`、`b ≥ 0`，且在 `a ≠ 0` 处 `b > 0`，则
`(∑ aᵢ) log((∑ aᵢ)/(∑ bᵢ)) ≤ ∑ aᵢ log(aᵢ/bᵢ)`。 -/
theorem sum_mul_log_div_ge {ι : Type*} [Fintype ι] (s : Finset ι) (a b : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (hb0 : ∀ i ∈ s, 0 ≤ b i)
    (hbpos : ∀ i ∈ s, a i ≠ 0 → 0 < b i)
    (hA : 0 < ∑ i ∈ s, a i) (hB : 0 < ∑ i ∈ s, b i) :
    (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / (∑ i ∈ s, b i))
      ≤ ∑ i ∈ s, a i * Real.log (a i / b i) := by
  set A := ∑ i ∈ s, a i with hAdef
  set B := ∑ i ∈ s, b i with hBdef
  have hterm : ∀ i ∈ s,
      a i - b i * A / B ≤ a i * Real.log (a i / b i) - a i * Real.log (A / B) := by
    intro i hi
    by_cases hai : a i = 0
    · have hbA : 0 ≤ b i * A / B := div_nonneg (mul_nonneg (hb0 i hi) hA.le) hB.le
      rw [hai]
      simp only [zero_mul, zero_sub]
      linarith
    · have hai0 : 0 < a i := lt_of_le_of_ne (ha0 i hi) (Ne.symm hai)
      have hbi : 0 < b i := hbpos i hi hai
      have hx : 0 < (a i * B) / (b i * A) := by positivity
      have hxlog : Real.log ((a i * B) / (b i * A))
          = Real.log (a i / b i) - Real.log (A / B) := by
        have hfrac : (a i * B) / (b i * A) = (a i / b i) / (A / B) := by
          field_simp
        rw [hfrac, Real.log_div (div_ne_zero hai hbi.ne') (div_ne_zero hA.ne' hB.ne')]
      have h1 := Real.one_sub_inv_le_log_of_pos hx
      rw [hxlog] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 hai0.le
      have hxinv : a i * ((a i * B) / (b i * A))⁻¹ = b i * A / B := by
        field_simp
      linarith
  have hsum := Finset.sum_le_sum hterm
  have hleft : ∑ i ∈ s, (a i - b i * A / B) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hbmul : ∑ i ∈ s, b i * A / B = A := by
      have hcongr : ∑ i ∈ s, b i * A / B = ∑ i ∈ s, b i * (A / B) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        ring
      rw [hcongr, ← Finset.sum_mul, ← hBdef]
      field_simp
    rw [hbmul, ← hAdef, sub_self]
  have hright : ∑ i ∈ s, (a i * Real.log (a i / b i) - a i * Real.log (A / B))
      = (∑ i ∈ s, a i * Real.log (a i / b i)) - A * Real.log (A / B) := by
    rw [Finset.sum_sub_distrib]
    have : ∑ i ∈ s, a i * Real.log (A / B) = A * Real.log (A / B) := by
      rw [← Finset.sum_mul, ← hAdef]
    rw [this]
  rw [hleft, hright] at hsum
  have hfin : A * Real.log (A / B) ≤ ∑ i ∈ s, a i * Real.log (a i / b i) := by linarith
  simpa only [hAdef, hBdef] using hfin

/-! ## 2. 二元单变量 Pinsker -/

/-- 二元 KL 的辅助函数 `G(s) = s log s + (1-s) log(1-s) - s log q - (1-s) log(1-q) - 2(s-q)²`。 -/
private noncomputable def baux (q : ℝ) : ℝ → ℝ := fun s =>
  (s * Real.log s + (1 - s) * Real.log (1 - s))
    - (s * Real.log q + (1 - s) * Real.log (1 - q)) - 2 * (s - q) ^ 2

private theorem baux_continuous (q : ℝ) : Continuous (baux q) := by
  have h1 : Continuous fun s : ℝ => s * Real.log s := Real.continuous_mul_log
  have h2 : Continuous fun s : ℝ => (1 - s) * Real.log (1 - s) :=
    h1.comp (continuous_const.sub continuous_id)
  have h3 : Continuous fun s : ℝ => s * Real.log q := by fun_prop
  have h4 : Continuous fun s : ℝ => (1 - s) * Real.log (1 - q) := by fun_prop
  have h5 : Continuous fun s : ℝ => 2 * (s - q) ^ 2 := by fun_prop
  have hfun : baux q = fun s : ℝ => (s * Real.log s + (1 - s) * Real.log (1 - s))
      - (s * Real.log q + (1 - s) * Real.log (1 - q)) - 2 * (s - q) ^ 2 := rfl
  rw [hfun]
  exact ((h1.add h2).sub (h3.add h4)).sub h5

/-- `baux` 的导数：`log(s/q) - log((1-s)/(1-q)) - 4(s-q)`。 -/
private theorem baux_hasDerivAt {q s : ℝ} (hq : 0 < q) (hqs : q < s) (hs1 : s < 1) :
    HasDerivAt (baux q) (Real.log (s / q) - Real.log ((1 - s) / (1 - q)) - 4 * (s - q)) s := by
  have hq1 : q < 1 := lt_trans hqs hs1
  have hs0 : (0 : ℝ) < s := lt_trans hq hqs
  have h1s : (0 : ℝ) < 1 - s := by linarith
  have h1q : (0 : ℝ) < 1 - q := by linarith
  have hA : HasDerivAt (fun s : ℝ => s * Real.log s) (Real.log s + 1) s :=
    Real.hasDerivAt_mul_log hs0.ne'
  have hB : HasDerivAt (fun s : ℝ => (1 - s) * Real.log (1 - s))
      (-(Real.log (1 - s) + 1)) s := by
    have hinner : HasDerivAt (fun s : ℝ => 1 - s) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub 1
    have hcomp := (Real.hasDerivAt_mul_log h1s.ne').comp s hinner
    have hval : (Real.log (1 - s) + 1) * (-1) = -(Real.log (1 - s) + 1) := by ring
    rw [hval] at hcomp
    simpa [Function.comp_def] using hcomp
  have hC : HasDerivAt (fun s : ℝ => s * Real.log q) (Real.log q) s := by
    simpa using (hasDerivAt_id s).mul_const (Real.log q)
  have hD : HasDerivAt (fun s : ℝ => (1 - s) * Real.log (1 - q)) (-(Real.log (1 - q))) s := by
    have hinner : HasDerivAt (fun s : ℝ => 1 - s) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub 1
    have hmc := hinner.mul_const (Real.log (1 - q))
    simpa using hmc
  have hE : HasDerivAt (fun s : ℝ => 2 * (s - q) ^ 2) (4 * (s - q)) s := by
    have hinner : HasDerivAt (fun s : ℝ => s - q) 1 s := by
      simpa using (hasDerivAt_id s).sub_const q
    have hm : HasDerivAt (fun s : ℝ => (s - q) * (s - q)) (1 * (s - q) + (s - q) * 1) s :=
      hinner.mul hinner
    have hv1 : 1 * (s - q) + (s - q) * 1 = 2 * (s - q) := by ring
    rw [hv1] at hm
    have h2 := hm.const_mul 2
    have hv2 : 2 * (2 * (s - q)) = 4 * (s - q) := by ring
    rw [hv2] at h2
    simpa [pow_two] using h2
  have hG := ((hA.add hB).sub (hC.add hD)).sub hE
  have hval : (Real.log s + 1) + (-(Real.log (1 - s) + 1)) - (Real.log q + -(Real.log (1 - q)))
      - 4 * (s - q) = Real.log (s / q) - Real.log ((1 - s) / (1 - q)) - 4 * (s - q) := by
    rw [Real.log_div hs0.ne' hq.ne', Real.log_div h1s.ne' h1q.ne']
    ring
  have hfun : baux q = fun s : ℝ => (s * Real.log s + (1 - s) * Real.log (1 - s))
      - (s * Real.log q + (1 - s) * Real.log (1 - q)) - 2 * (s - q) ^ 2 := rfl
  rw [hfun]
  exact hG.congr_deriv hval

/-- **二元 Pinsker（`p < 1` 情形）**：`2(p-q)² ≤ p log(p/q) + (1-p) log((1-p)/(1-q))`。 -/
theorem binary_pinsker_lt {p q : ℝ} (hq : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    2 * (p - q) ^ 2 ≤ p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  have hp0 : 0 < p := lt_trans hq hqp
  have hmono : MonotoneOn (baux q) (Set.Icc q p) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (D := Set.Icc q p) (f := baux q)
      (f' := fun s => Real.log (s / q) - Real.log ((1 - s) / (1 - q)) - 4 * (s - q))
      (convex_Icc q p) (Continuous.continuousOn (baux_continuous q)) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (baux_hasDerivAt hq hs.1 (lt_trans hs.2 hp1)).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨hsq, hsp⟩ := hs
      have hs1 : s < 1 := lt_trans hsp hp1
      have hsq0 : s + q > 0 := by linarith
      have hbq : 0 < 2 - s - q := by linarith
      have h2q : 1 - q > 0 := by linarith
      have h1s : 1 - s > 0 := by linarith
      have hlog1 : 2 * (s - q) / (s + q) ≤ Real.log (s / q) := by
        have hu : (1 : ℝ) ≤ s / q := by
          rw [le_div_iff₀ hq]; linarith
        have hb := two_mul_sub_div_le_log hu
        have heq : 2 * (s / q - 1) / (s / q + 1) = 2 * (s - q) / (s + q) := by
          field_simp
        rwa [heq] at hb
      have hlog2 : 2 * (s - q) / (2 - s - q) ≤ Real.log ((1 - q) / (1 - s)) := by
        have hu : (1 : ℝ) ≤ (1 - q) / (1 - s) := by
          rw [le_div_iff₀ h1s]; linarith
        have hb := two_mul_sub_div_le_log hu
        have heq : 2 * ((1 - q) / (1 - s) - 1) / ((1 - q) / (1 - s) + 1)
            = 2 * (s - q) / (2 - s - q) := by
          field_simp
          ring
        rwa [heq] at hb
      have hswap : Real.log ((1 - q) / (1 - s)) = -Real.log ((1 - s) / (1 - q)) := by
        rw [Real.log_div (ne_of_gt h2q) (ne_of_gt h1s),
          Real.log_div (ne_of_gt h1s) (ne_of_gt h2q)]
        ring
      have hkey : 0 ≤ 1 / (s + q) + 1 / (2 - s - q) - 2 := by
        have hab : (s + q) * (2 - s - q) ≤ 1 := by
          nlinarith [sq_nonneg ((s + q) - (1 : ℝ))]
        have hprod : 0 < (s + q) * (2 - s - q) := by nlinarith
        have heq : 1 / (s + q) + 1 / (2 - s - q) - 2
            = 2 * (1 - (s + q) * (2 - s - q)) / ((s + q) * (2 - s - q)) := by
          field_simp
          ring
        rw [heq]
        apply div_nonneg _ hprod.le
        linarith
      have hcomb : 0 ≤ 2 * (s - q) * (1 / (s + q) + 1 / (2 - s - q) - 2) :=
        mul_nonneg (by linarith) hkey
      have hsplit : 2 * (s - q) * (1 / (s + q) + 1 / (2 - s - q) - 2)
          = 2 * (s - q) / (s + q) + 2 * (s - q) / (2 - s - q) - 4 * (s - q) := by
        field_simp
        ring
      rw [hsplit] at hcomb
      linarith
  have hmemq : q ∈ Set.Icc q p := ⟨le_rfl, hqp.le⟩
  have hmemp : p ∈ Set.Icc q p := ⟨hqp.le, le_rfl⟩
  have hmonoapp := hmono hmemq hmemp hqp.le
  have hqq : baux q q = 0 := by
    simp [baux, sub_self]
  rw [hqq] at hmonoapp
  have hpval : baux q p = p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))
      - 2 * (p - q) ^ 2 := by
    simp only [baux]
    rw [Real.log_div hp0.ne' hq.ne', Real.log_div (by linarith : (1 : ℝ) - p ≠ 0)
      (by linarith : (1 : ℝ) - q ≠ 0)]
    ring
  rw [hpval] at hmonoapp
  linarith

/-- **二元 Pinsker（`p = 1` 情形）**。 -/
theorem binary_pinsker_one {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    2 * ((1 : ℝ) - q) ^ 2 ≤ 1 * Real.log (1 / q) + (1 - 1) * Real.log ((1 - 1) / (1 - q)) := by
  have hlog : Real.log (1 / q) = -Real.log q := by
    rw [Real.log_div one_ne_zero hq.ne', Real.log_one]
    ring
  have hu : (1 : ℝ) ≤ 1 / q := by
    rw [le_div_iff₀ hq]; linarith
  have hb := two_mul_sub_div_le_log hu
  have heq : 2 * (1 / q - 1) / (1 / q + 1) = 2 * (1 - q) / (1 + q) := by
    field_simp
  rw [heq, hlog] at hb
  have hkey : (1 : ℝ) - q ≤ 1 / (1 + q) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have hstep : 2 * ((1 : ℝ) - q) ^ 2 ≤ 2 * (1 - q) / (1 + q) := by
    have hm := mul_le_mul_of_nonneg_left hkey (by linarith : (0 : ℝ) ≤ 2 * (1 - q))
    have hrw : 2 * (1 - q) * (1 / (1 + q)) = 2 * (1 - q) / (1 + q) := by field_simp
    rw [← hrw]
    nlinarith [hm]
  have hz : (1 : ℝ) - 1 = 0 := by ring
  rw [hz]
  have hsimp : 1 * Real.log (1 / q) + 0 * Real.log (0 / (1 - q)) = -Real.log q := by
    rw [hlog]; ring
  rw [hsimp]
  linarith

/-- **二元单变量 Pinsker 不等式**：`0 < q < p ≤ 1` 时
`2(p-q)² ≤ p log(p/q) + (1-p) log((1-p)/(1-q))`。 -/
theorem binary_pinsker {p q : ℝ} (hq : 0 < q) (hqp : q < p) (hp1 : p ≤ 1) :
    2 * (p - q) ^ 2 ≤ p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  rcases lt_or_eq_of_le hp1 with hp | hp
  · exact binary_pinsker_lt hq hqp hp
  · subst hp
    exact binary_pinsker_one hq (by linarith)

/-! ## 3. 有限 Pinsker 不等式（主定理 T6.4） -/

/-- **有限 Pinsker 不等式**：`P, Q` 是有限集上的概率分布，`Q` 在 `P` 的支撑上严格正，则
`D(P‖Q) ≥ (1/(2 log 2)) (∑ |Pᵢ-Qᵢ|)²`。 -/
theorem pinsker_inequality {ι : Type*} [Fintype ι] (P Q : ι → ℝ) (hP : IsPMF P) (hQ : IsPMF Q)
    (hQpos : ∀ i, P i ≠ 0 → 0 < Q i) :
    (1 / (2 * Real.log 2)) * (∑ i, |P i - Q i|) ^ 2 ≤ klDiv P Q := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkl_nonneg : 0 ≤ klDiv P Q := klDiv_nonneg P Q hP hQ hQpos
  -- 自然对数形式的 KL 和
  set S := ∑ i, P i * Real.log (P i / Q i) with hSdef
  have hS_eq : klDiv P Q = S / Real.log 2 := by
    unfold klDiv
    have hterm : ∀ i, P i * Real.logb 2 (P i / Q i)
        = (P i * Real.log (P i / Q i)) / Real.log 2 := by
      intro i
      by_cases hi : P i = 0
      · simp [hi]
      · rw [Real.logb]
        ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    rw [hSdef, Finset.sum_div]
  -- 分割
  set A : Finset ι := Finset.univ.filter (fun i => Q i < P i) with hAdef
  set B : Finset ι := Finset.univ.filter (fun i => ¬ Q i < P i) with hBdef
  set pA := ∑ i ∈ A, P i with hpAdef
  set qA := ∑ i ∈ A, Q i with hqAdef
  set pB := ∑ i ∈ B, P i with hpBdef
  set qB := ∑ i ∈ B, Q i with hqBdef
  set t := pA - qA with htdef
  -- 基本恒等式
  have hPsum : pA + pB = 1 := by
    have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset ι))
      (p := fun i => Q i < P i) (f := P)
    rw [← hpAdef, ← hpBdef] at h
    rw [h, hP.sum_eq_one]
  have hQsum : qA + qB = 1 := by
    have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset ι))
      (p := fun i => Q i < P i) (f := Q)
    rw [← hqAdef, ← hqBdef] at h
    rw [h, hQ.sum_eq_one]
  have hpA0 : 0 ≤ pA := Finset.sum_nonneg fun i _ => hP.nonneg i
  have hqA0 : 0 ≤ qA := Finset.sum_nonneg fun i _ => hQ.nonneg i
  have hpB0 : 0 ≤ pB := Finset.sum_nonneg fun i _ => hP.nonneg i
  have hqB0 : 0 ≤ qB := Finset.sum_nonneg fun i _ => hQ.nonneg i
  have hpA1 : pA ≤ 1 := by
    rw [hpAdef]
    have h := Finset.sum_le_sum_of_subset_of_nonneg (s := A) (t := (Finset.univ : Finset ι))
      (Finset.filter_subset _ _) (fun x _ _ => hP.nonneg x) (f := P)
    rw [hP.sum_eq_one] at h
    exact h
  have ht_nonneg : 0 ≤ t := by
    have hfromA : t = ∑ i ∈ A, (P i - Q i) := by
      rw [htdef, hpAdef, hqAdef, Finset.sum_sub_distrib]
    rw [hfromA]
    exact Finset.sum_nonneg fun i hi => by
      have hlt : Q i < P i := (Finset.mem_filter.mp hi).2
      linarith
  have htB : pB - qB = -t := by linarith
  -- 差值绝对值之和
  have hdelta : ∑ i, |P i - Q i| = 2 * t := by
    have hsplit : ∑ i, |P i - Q i| = (∑ i ∈ A, |P i - Q i|) + ∑ i ∈ B, |P i - Q i| := by
      have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset ι))
        (p := fun i => Q i < P i) (f := fun i => |P i - Q i|)
      rw [← hAdef, ← hBdef] at h
      rw [h]
    rw [hsplit]
    have hAabs : ∑ i ∈ A, |P i - Q i| = pA - qA := by
      have hcongr : ∑ i ∈ A, |P i - Q i| = ∑ i ∈ A, (P i - Q i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hlt : Q i < P i := (Finset.mem_filter.mp hi).2
        rw [abs_of_pos (by linarith)]
      rw [hcongr, hpAdef, hqAdef, Finset.sum_sub_distrib]
    have hBabs : ∑ i ∈ B, |P i - Q i| = qB - pB := by
      have hcongr : ∑ i ∈ B, |P i - Q i| = ∑ i ∈ B, (Q i - P i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hle : P i ≤ Q i := by
          have hnp : ¬ Q i < P i := (Finset.mem_filter.mp hi).2
          linarith
        rw [abs_of_nonpos (by linarith)]
        ring
      rw [hcongr, hpBdef, hqBdef, Finset.sum_sub_distrib]
    rw [hAabs, hBabs, htdef]
    linarith
  -- 主论证
  rcases eq_or_lt_of_le ht_nonneg with ht0 | htpos
  · -- t = 0 情形
    rw [hdelta, ← ht0]
    have hzero : (1 / (2 * Real.log 2)) * (2 * 0) ^ 2 = 0 := by norm_num
    rw [hzero]
    exact hkl_nonneg
  · -- t > 0 情形
    have hpApos : 0 < pA := by linarith
    have hqApos : 0 < qA := by
      have hAne : A.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hempty
        have hz : pA = 0 := by rw [hpAdef, hempty, Finset.sum_empty]
        linarith
      obtain ⟨i, hi⟩ := hAne
      have hpt : (0 : ℝ) < P i := by
        have hlt : Q i < P i := (Finset.mem_filter.mp hi).2
        have hQ0 : 0 ≤ Q i := hQ.nonneg i
        linarith
      have hQi : 0 < Q i := hQpos i hpt.ne'
      have hle : Q i ≤ qA := by
        have hs := Finset.single_le_sum (f := Q) (fun j _ => hQ.nonneg j) hi
        rw [← hqAdef] at hs
        exact hs
      linarith
    have hqBpos : 0 < qB := by linarith
    -- 两个分箱的对数求和估计
    have hlogA : pA * Real.log (pA / qA) ≤ ∑ i ∈ A, P i * Real.log (P i / Q i) := by
      have h := sum_mul_log_div_ge A P Q
        (fun i _ => hP.nonneg i) (fun i _ => hQ.nonneg i)
        (fun i hi hPi => by
          have hlt : Q i < P i := (Finset.mem_filter.mp hi).2
          by_contra hcon
          have hQ0 : Q i = 0 := le_antisymm (not_lt.mp hcon) (hQ.nonneg i)
          have hpos := hQpos i hPi
          rw [hQ0] at hpos
          linarith)
        (by rw [← hpAdef]; exact hpApos) (by rw [← hqAdef]; exact hqApos)
      rwa [← hpAdef, ← hqAdef] at h
    have hlogB : pB * Real.log (pB / qB) ≤ ∑ i ∈ B, P i * Real.log (P i / Q i) := by
      rcases eq_or_lt_of_le hpB0 with hpB0' | hpBpos
      · have hSB0 : ∑ i ∈ B, P i * Real.log (P i / Q i) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hle : P i ≤ pB := by
            have hs := Finset.single_le_sum (f := P) (fun j _ => hP.nonneg j) hi
            rw [← hpBdef] at hs
            exact hs
          have hPi : P i = 0 := le_antisymm (by linarith) (hP.nonneg i)
          rw [hPi, zero_div, Real.log_zero, mul_zero]
        rw [hSB0, ← hpB0']
        simp
      · have h := sum_mul_log_div_ge B P Q
          (fun i _ => hP.nonneg i) (fun i _ => hQ.nonneg i)
          (fun i hi hPi => by
            have hnp : ¬ Q i < P i := (Finset.mem_filter.mp hi).2
            have hle : P i ≤ Q i := by linarith
            exact lt_of_lt_of_le (lt_of_le_of_ne (hP.nonneg i) (Ne.symm hPi)) hle)
          (by rw [← hpBdef]; exact hpBpos) (by rw [← hqBdef]; exact hqBpos)
        rwa [← hpBdef, ← hqBdef] at h
    -- 二元 Pinsker
    have hpB_eq : pB = 1 - pA := by linarith
    have hqB_eq : qB = 1 - qA := by linarith
    have hbin := binary_pinsker hqApos (by linarith : qA < pA) hpA1
    rw [← hpB_eq, ← hqB_eq] at hbin
    have hSsplit : S = (∑ i ∈ A, P i * Real.log (P i / Q i))
        + ∑ i ∈ B, P i * Real.log (P i / Q i) := by
      have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset ι))
        (p := fun i => Q i < P i) (f := fun i => P i * Real.log (P i / Q i))
      rw [← hAdef, ← hBdef] at h
      rw [hSdef, h]
    have hS_lower : 2 * t ^ 2 ≤ S := by
      rw [hSsplit]
      nlinarith [hbin, hlogA, hlogB]
    -- 收尾
    rw [hS_eq]
    have hrhs : (1 / (2 * Real.log 2)) * (∑ i, |P i - Q i|) ^ 2 = 2 * t ^ 2 / Real.log 2 := by
      rw [hdelta]
      field_simp
    rw [hrhs]
    exact div_le_div_of_nonneg_right hS_lower hlog2.le

/-! ## 4. 型类法与有限 Sanov 上界（T6.3） -/

section Sanov

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- 序列 `x : Fin N → α` 中字母 `a` 出现的次数。 -/
noncomputable def cnt {N : ℕ} (x : Fin N → α) (a : α) : ℕ :=
  (Finset.univ.filter (fun t : Fin N => x t = a)).card

/-- 经验分布（型）：`P̂_x(a) = (#{t | x t = a}) / N`。 -/
noncomputable def Phat {N : ℕ} (x : Fin N → α) : α → ℝ :=
  fun a => (cnt x a : ℝ) / N

/-- 乘积分布下单个序列的概率 `Q^{⊗N}(x) = ∏ t, Q (x t)`。 -/
noncomputable def QpowN {N : ℕ} (Q : α → ℝ) (x : Fin N → α) : ℝ :=
  ∏ t : Fin N, Q (x t)

/-- 型类：与 `x` 有相同经验计数的所有序列。 -/
noncomputable def typeClass {N : ℕ} (x : Fin N → α) : Finset (Fin N → α) :=
  Finset.univ.filter (fun y => ∀ a, cnt y a = cnt x a)

/-- 各字母计数之和等于序列长度。 -/
theorem sum_cnt_cast {N : ℕ} (x : Fin N → α) : ∑ a, (cnt x a : ℝ) = N := by
  have h := Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin N))) (g := x)
    (f := fun _ : Fin N => (1 : ℝ))
  simpa [cnt, Finset.sum_const, nsmul_eq_mul] using h

/-- 经验分布是概率分布（`N > 0`）。 -/
theorem Phat_isPMF {N : ℕ} (hN : 0 < N) (x : Fin N → α) : IsPMF (Phat x) where
  nonneg a := by
    simp only [Phat]
    positivity
  sum_eq_one := by
    simp only [Phat]
    rw [← Finset.sum_div, sum_cnt_cast]
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp

/-- 乘积的纤维分解：`∏ t, f (x t) = ∏ a, f a ^ (#{t | x t = a})`。 -/
theorem prod_eq_prod_pow_cnt {N : ℕ} {M : Type*} [CommMonoid M] (f : α → M)
    (x : Fin N → α) :
    ∏ t : Fin N, f (x t) = ∏ a, f a ^ cnt x a := by
  rw [← Finset.prod_fiberwise (s := (Finset.univ : Finset (Fin N))) (g := x)
    (f := fun t => f (x t))]
  refine Finset.prod_congr rfl fun a _ => ?_
  have hinner : ∀ t ∈ Finset.univ.filter (fun t : Fin N => x t = a), f (x t) = f a := by
    intro t ht
    rw [(Finset.mem_filter.mp ht).2]
  rw [Finset.prod_congr rfl hinner, Finset.prod_const, cnt]

/-- `H(P̂) + D(P̂‖Q) = -∑_a P̂(a) log₂ Q(a)`。 -/
theorem entropy_add_klDiv_eq {N : ℕ} (Q : α → ℝ) (hQpos : ∀ a, 0 < Q a) (x : Fin N → α) :
    entropy (Phat x) + klDiv (Phat x) Q = -∑ a, Phat x a * Real.logb 2 (Q a) := by
  have hterm : ∀ a, Phat x a * Real.logb 2 (Phat x a / Q a)
      - Phat x a * Real.logb 2 (Phat x a) = -(Phat x a * Real.logb 2 (Q a)) := by
    intro a
    by_cases h0 : Phat x a = 0
    · simp [h0, Real.logb, Real.log_zero]
    · have hQne : Q a ≠ 0 := (hQpos a).ne'
      rw [Real.logb_div h0 hQne]
      ring
  unfold entropy klDiv
  calc -∑ a, Phat x a * Real.logb 2 (Phat x a) + ∑ a, Phat x a * Real.logb 2 (Phat x a / Q a)
      = ∑ a, (Phat x a * Real.logb 2 (Phat x a / Q a)
          - Phat x a * Real.logb 2 (Phat x a)) := by
        rw [Finset.sum_sub_distrib]
        ring
    _ = ∑ a, -(Phat x a * Real.logb 2 (Q a)) := Finset.sum_congr rfl fun a _ => hterm a
    _ = -∑ a, Phat x a * Real.logb 2 (Q a) := by rw [Finset.sum_neg_distrib]

/-- `Q^{⊗N}(x) = 2 ^ (∑_a #{t | x t = a} log₂ Q(a))`。 -/
theorem QpowN_eq_rpow {N : ℕ} (Q : α → ℝ) (hQpos : ∀ a, 0 < Q a) (x : Fin N → α) :
    QpowN Q x = (2 : ℝ) ^ (∑ a, (cnt x a : ℝ) * Real.logb 2 (Q a)) := by
  have hfac : ∀ a, Q a ^ cnt x a = (2 : ℝ) ^ ((cnt x a : ℝ) * Real.logb 2 (Q a)) := by
    intro a
    have hQa : 0 < Q a := hQpos a
    have hbase : Q a = (2 : ℝ) ^ Real.logb 2 (Q a) :=
      (Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hQa).symm
    calc Q a ^ cnt x a = ((2 : ℝ) ^ Real.logb 2 (Q a)) ^ cnt x a := by conv_lhs => rw [hbase]
      _ = ((2 : ℝ) ^ Real.logb 2 (Q a)) ^ ((cnt x a : ℝ)) := by rw [← Real.rpow_natCast]
      _ = (2 : ℝ) ^ (Real.logb 2 (Q a) * (cnt x a : ℝ)) :=
          (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
      _ = (2 : ℝ) ^ ((cnt x a : ℝ) * Real.logb 2 (Q a)) := by rw [mul_comm]
  rw [QpowN, prod_eq_prod_pow_cnt (f := Q) (x := x)]
  rw [Finset.prod_congr rfl fun a _ => hfac a]
  exact (Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)
    (fun a => (cnt x a : ℝ) * Real.logb 2 (Q a)) (Finset.univ : Finset α)).symm

/-- **T6.3.1（单序列精确概率）**：`Q^{⊗N}(x) = 2 ^ (-N (H(P̂_x) + D(P̂_x‖Q)))`。 -/
theorem sequence_probability_eq {N : ℕ} (hN : 0 < N) (Q : α → ℝ) (hQpos : ∀ a, 0 < Q a)
    (x : Fin N → α) :
    QpowN Q x = (2 : ℝ) ^ (-(N : ℝ) * (entropy (Phat x) + klDiv (Phat x) Q)) := by
  rw [QpowN_eq_rpow Q hQpos x]
  congr 1
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h := entropy_add_klDiv_eq Q hQpos x
  have hsplit : ∑ a, Phat x a * Real.logb 2 (Q a)
      = (1 / (N : ℝ)) * ∑ a, (cnt x a : ℝ) * Real.logb 2 (Q a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Phat]
    field_simp
  rw [h, hsplit]
  field_simp

/-- **T6.3.2（型类大小上界）**：`|T_N(P̂_x)| ≤ 2 ^ (N H(P̂_x))`。 -/
theorem typeClass_card_le {N : ℕ} (hN : 0 < N) (x : Fin N → α) :
    ((typeClass x).card : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * entropy (Phat x)) := by
  classical
  have hPN : IsPMF (Phat x) := Phat_isPMF hN x
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set c := ∏ a, (Phat x a) ^ cnt x a with hcdef
  -- 1. 多项式展开给出 `∑_y ∏_t P̂(y t) = 1`
  have hpow : (1 : ℝ) = ∑ y : Fin N → α, ∏ t : Fin N, Phat x (y t) := by
    have h := Fintype.sum_pow (f := Phat x) N
    rw [hPN.sum_eq_one, one_pow] at h
    exact h
  -- 2. 型类上的被积函数等于常数 `c`
  have hconst : ∀ y ∈ typeClass x, ∏ t : Fin N, Phat x (y t) = c := by
    intro y hy
    have hcy : ∀ a, cnt y a = cnt x a := (Finset.mem_filter.mp hy).2
    rw [prod_eq_prod_pow_cnt (f := Phat x) (x := y), hcdef]
    exact Finset.prod_congr rfl fun a _ => by rw [hcy a]
  -- 3. 非负性与下界
  have hnn : ∀ y : Fin N → α, 0 ≤ ∏ t : Fin N, Phat x (y t) := fun y =>
    Finset.prod_nonneg fun t _ => by
      simp only [Phat]
      positivity
  have hsumT : (∑ y ∈ typeClass x, ∏ t : Fin N, Phat x (y t)) = ((typeClass x).card : ℝ) * c := by
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hkey : ((typeClass x).card : ℝ) * c ≤ 1 := by
    rw [← hsumT, hpow]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
    intro y _ _
    exact hnn y
  -- 4. 常数 `c` 的指数表示
  have hfac : ∀ a, Phat x a ^ cnt x a = (2 : ℝ) ^ ((cnt x a : ℝ) * Real.logb 2 (Phat x a)) := by
    intro a
    by_cases h0 : Phat x a = 0
    · have hcnt0 : cnt x a = 0 := by
        have hval : (cnt x a : ℝ) / (N : ℝ) = 0 := h0
        have hcast : (cnt x a : ℝ) = 0 := by
          rcases (div_eq_zero_iff.mp hval) with h | h
          · exact h
          · exact absurd h hNne
        exact Nat.cast_eq_zero.mp hcast
      rw [h0, hcnt0, pow_zero]
      simp [Real.logb, Real.log_zero]
    · have hpos : 0 < Phat x a :=
        lt_of_le_of_ne (by simp only [Phat]; positivity) (Ne.symm h0)
      have hbase : Phat x a = (2 : ℝ) ^ Real.logb 2 (Phat x a) :=
        (Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hpos).symm
      calc Phat x a ^ cnt x a = ((2 : ℝ) ^ Real.logb 2 (Phat x a)) ^ cnt x a := by
            conv_lhs => rw [hbase]
        _ = ((2 : ℝ) ^ Real.logb 2 (Phat x a)) ^ ((cnt x a : ℝ)) := by rw [← Real.rpow_natCast]
        _ = (2 : ℝ) ^ (Real.logb 2 (Phat x a) * (cnt x a : ℝ)) :=
            (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
        _ = (2 : ℝ) ^ ((cnt x a : ℝ) * Real.logb 2 (Phat x a)) := by rw [mul_comm]
  have hexp : -(N : ℝ) * entropy (Phat x)
      = ∑ a, (cnt x a : ℝ) * Real.logb 2 (Phat x a) := by
    unfold entropy
    have hsplit : ∑ a, Phat x a * Real.logb 2 (Phat x a)
        = (1 / (N : ℝ)) * ∑ a, (cnt x a : ℝ) * Real.logb 2 (Phat x a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Phat]
      field_simp
    rw [hsplit]
    field_simp
  have hc_eq : c = (2 : ℝ) ^ (-(N : ℝ) * entropy (Phat x)) := by
    rw [hcdef, hexp]
    rw [Finset.prod_congr rfl fun a _ => hfac a]
    exact (Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)
      (fun a => (cnt x a : ℝ) * Real.logb 2 (Phat x a)) (Finset.univ : Finset α)).symm
  -- 5. `c > 0`，从而 `|T| ≤ 1/c = 2^{NH}`
  have hcpos : 0 < c := by
    rw [hcdef]
    refine Finset.prod_pos fun a _ => ?_
    by_cases h0 : cnt x a = 0
    · rw [h0, pow_zero]; exact one_pos
    · have hp : 0 < Phat x a := by
        simp only [Phat]
        apply div_pos _ (by exact_mod_cast hN)
        exact_mod_cast Nat.pos_of_ne_zero h0
      exact pow_pos hp _
  have hcard : ((typeClass x).card : ℝ) ≤ c⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hcpos).mpr hkey
  have hexp2 : -(N : ℝ) * entropy (Phat x) = -((N : ℝ) * entropy (Phat x)) := by ring
  rw [hc_eq, hexp2, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv] at hcard
  exact hcard

/-- **T6.3.3（有限 Sanov 上界）**：`∑_{y ∈ T_N(P̂_x)} Q^{⊗N}(y) ≤ 2 ^ (-N D(P̂_x‖Q))`。 -/
theorem sanov_upper {N : ℕ} (hN : 0 < N) (Q : α → ℝ) (_hQ : IsPMF Q) (hQpos : ∀ a, 0 < Q a)
    (x : Fin N → α) :
    (∑ y ∈ typeClass x, QpowN Q y) ≤ (2 : ℝ) ^ (-(N : ℝ) * klDiv (Phat x) Q) := by
  classical
  have hconst : ∀ y ∈ typeClass x, QpowN Q y = QpowN Q x := by
    intro y hy
    have hcy : ∀ a, cnt y a = cnt x a := (Finset.mem_filter.mp hy).2
    rw [QpowN, QpowN, prod_eq_prod_pow_cnt (f := Q) (x := y),
      prod_eq_prod_pow_cnt (f := Q) (x := x)]
    exact Finset.prod_congr rfl fun a _ => by rw [hcy a]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard := typeClass_card_le (N := N) hN x
  have hprob := sequence_probability_eq hN Q hQpos x
  have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (-(N : ℝ) * (entropy (Phat x) + klDiv (Phat x) Q)) :=
    le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
  have hstep : ((typeClass x).card : ℝ) * QpowN Q x
      ≤ (2 : ℝ) ^ ((N : ℝ) * entropy (Phat x))
        * (2 : ℝ) ^ (-(N : ℝ) * (entropy (Phat x) + klDiv (Phat x) Q)) := by
    rw [hprob]
    exact mul_le_mul hcard le_rfl hnonneg (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
  refine le_trans hstep ?_
  have hexp : (N : ℝ) * entropy (Phat x)
      + (-(N : ℝ) * (entropy (Phat x) + klDiv (Phat x) Q)) = -(N : ℝ) * klDiv (Phat x) Q := by
    ring
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hexp]

end Sanov


end MathlibEnv.Track6b
