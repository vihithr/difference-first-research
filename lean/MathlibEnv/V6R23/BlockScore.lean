/-
# MathlibEnv.V6R23.BlockScore

本文件负责 C1 的**得分部分**：把「每个词与所属纤维的中心距离 ≤ D」这一覆盖证据，
转成 R22 分块机的静态得分下界 `blockW f ≥ n (1 − 2D/n)^2`。

依赖：
* `Mathlib`（`hammingDist`、`Finset.sum_mul_sq_le_sq_mul_sq` 等）；
* `MathlibEnv.V6R22.Rate` 的 `RateBlock.signWord / condMean / pOf / fiberCard / blockW / sum_pOf`。

主声明（全限定名）：
* `MathlibEnv.V6R23.BlockScore.sgnDot`
* `MathlibEnv.V6R23.BlockScore.sgnDot_ge_of_hammingDist_le`
* `MathlibEnv.V6R23.BlockScore.fiber_mean_norm`
* `MathlibEnv.V6R23.BlockScore.blockW_ge_of_cover`

全部为无条件机检，无占位证明；公理仅白名单。
-/
import Mathlib
import MathlibEnv.V6R22.Rate

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R23.BlockScore

open MathlibEnv.V6R22 (blockW)
open MathlibEnv.V6R22.RateBlock (signWord condMean pOf fiberCard sum_pOf pOf_nonneg wCoord)

variable {n : ℕ}

/-! ## 一、±1 向量的几何：内积与汉明距离 -/

/-- 两个词的 ±1 向量内积 `⟨x, c⟩ = ∑_i signWord x i * signWord c i`。 -/
noncomputable def sgnDot (x c : Fin n → Bool) : ℚ :=
  ∑ i : Fin n, signWord x i * signWord c i

lemma signWord_mul_self (x : Fin n → Bool) (i : Fin n) : signWord x i * signWord x i = 1 := by
  cases h : x i <;> simp [signWord, h]

lemma sgnDot_self (x : Fin n → Bool) : sgnDot x x = (n : ℚ) := by
  unfold sgnDot
  simp only [signWord_mul_self]
  simp

lemma sgnDot_eq_sub (x c : Fin n → Bool) :
    sgnDot x c = (n : ℚ) - 2 * (hammingDist x c : ℚ) := by
  have hterm : ∀ i : Fin n,
      signWord x i * signWord c i = 1 - 2 * (if x i ≠ c i then (1 : ℚ) else 0) := by
    intro i
    cases hx : x i <;> cases hc : c i <;> simp [signWord, hx, hc] <;> norm_num
  have h1 : (∑ i : Fin n, (1 : ℚ)) = (n : ℚ) := by simp
  have h2 : (∑ i : Fin n, (if x i ≠ c i then (1 : ℚ) else 0)) = (hammingDist x c : ℚ) := by
    rw [Finset.sum_boole]
    congr 1
  unfold sgnDot
  calc ∑ i : Fin n, signWord x i * signWord c i
      = ∑ i : Fin n, (1 - 2 * (if x i ≠ c i then (1 : ℚ) else 0)) :=
        Finset.sum_congr rfl (fun i _ => hterm i)
    _ = ∑ i : Fin n, (1 : ℚ) - 2 * ∑ i : Fin n, (if x i ≠ c i then (1 : ℚ) else 0) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = (n : ℚ) - 2 * (hammingDist x c : ℚ) := by
        rw [h1, h2]

/-- 距离 ≤ D 蕴含内积 ≥ n − 2D。 -/
lemma sgnDot_ge_of_hammingDist_le (x c : Fin n → Bool) {D : ℕ}
    (h : hammingDist x c ≤ D) :
    (n : ℚ) - 2 * (D : ℚ) ≤ sgnDot x c := by
  rw [sgnDot_eq_sub]
  have hcast : (hammingDist x c : ℚ) ≤ (D : ℚ) := by exact_mod_cast h
  linarith

/-! ## 二、纤维上的均值向量 -/

/-- 满射时每个纤维非空。 -/
lemma fiberCard_pos {k : ℕ} {f : (Fin n → Bool) → Fin k} (hf : Function.Surjective f)
    (a : Fin k) : 0 < fiberCard f a := by
  unfold fiberCard
  obtain ⟨x, hx⟩ := hf a
  exact Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩

lemma fiberCard_eq_filter {k : ℕ} (f : (Fin n → Bool) → Fin k) (a : Fin k) :
    fiberCard f a = (Finset.univ.filter (fun x : Fin n → Bool => f x = a)).card := by
  unfold fiberCard
  rw [Fintype.card_subtype]

/-- 纤维均值的内积恒等式：`∑_i condMean a i * sign(c_a)_i = (∑_{x∈F_a} ⟨x,c_a⟩)/|F_a|`。 -/
lemma sum_condMean_mul {k : ℕ} (f : (Fin n → Bool) → Fin k) (a : Fin k) (c : Fin n → Bool) :
    (∑ i : Fin n, condMean f a i * signWord c i)
      = (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => f x = a), sgnDot x c) /
          (fiberCard f a : ℚ) := by
  set F : Finset (Fin n → Bool) := Finset.univ.filter (fun x : Fin n → Bool => f x = a) with hF
  have h1 : ∀ i : Fin n, condMean f a i =
      (∑ x ∈ F, signWord x i) / (fiberCard f a : ℚ) := by
    intro i
    unfold condMean
    congr 1
    exact (Finset.sum_filter (s := Finset.univ) (p := fun x : Fin n → Bool => f x = a)
      (f := fun x => signWord x i)).symm
  calc (∑ i : Fin n, condMean f a i * signWord c i)
      = ∑ i : Fin n, ((∑ x ∈ F, signWord x i) / (fiberCard f a : ℚ)) * signWord c i :=
        Finset.sum_congr rfl (fun i _ => by rw [h1 i])
    _ = ∑ i : Fin n, ((∑ x ∈ F, signWord x i) * signWord c i) / (fiberCard f a : ℚ) :=
        Finset.sum_congr rfl (fun i _ => by ring)
    _ = (∑ i : Fin n, (∑ x ∈ F, signWord x i) * signWord c i) / (fiberCard f a : ℚ) := by
        rw [Finset.sum_div]
    _ = (∑ x ∈ F, sgnDot x c) / (fiberCard f a : ℚ) := by
        congr 1
        calc ∑ i : Fin n, (∑ x ∈ F, signWord x i) * signWord c i
            = ∑ i : Fin n, ∑ x ∈ F, signWord x i * signWord c i :=
              Finset.sum_congr rfl (fun i _ => Finset.sum_mul _ _ _)
          _ = ∑ x ∈ F, ∑ i : Fin n, signWord x i * signWord c i := Finset.sum_comm
          _ = ∑ x ∈ F, sgnDot x c := rfl

/-- 每个纤维均值与中心的内积至少 `n − 2D`。 -/
lemma fiber_condMean_dot_ge {k D : ℕ} {f : (Fin n → Bool) → Fin k}
    {center : Fin k → (Fin n → Bool)} (hf : Function.Surjective f)
    (hc : ∀ x, hammingDist x (center (f x)) ≤ D) (a : Fin k) :
    (n : ℚ) - 2 * (D : ℚ) ≤ ∑ i : Fin n, condMean f a i * signWord (center a) i := by
  rw [sum_condMean_mul f a (center a)]
  set F : Finset (Fin n → Bool) :=
    Finset.univ.filter (fun x : Fin n → Bool => f x = a) with hF
  have hmpos : 0 < (fiberCard f a : ℚ) := by exact_mod_cast fiberCard_pos hf a
  have hFcard : (F.card : ℚ) = (fiberCard f a : ℚ) := by
    rw [hF]
    exact_mod_cast (fiberCard_eq_filter f a).symm
  have hlow : (F.card : ℚ) * ((n : ℚ) - 2 * (D : ℚ)) ≤ ∑ x ∈ F, sgnDot x (center a) := by
    calc (F.card : ℚ) * ((n : ℚ) - 2 * (D : ℚ))
        = ∑ x ∈ F, ((n : ℚ) - 2 * (D : ℚ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ F, sgnDot x (center a) := by
          refine Finset.sum_le_sum (fun x hx => ?_)
          have hxa : f x = a := (Finset.mem_filter.mp hx).2
          have hdist : hammingDist x (center a) ≤ D := by
            have h := hc x
            rwa [hxa] at h
          exact sgnDot_ge_of_hammingDist_le x (center a) hdist
  rw [hFcard] at hlow
  calc (n : ℚ) - 2 * (D : ℚ)
      = ((fiberCard f a : ℚ) * ((n : ℚ) - 2 * (D : ℚ))) / (fiberCard f a : ℚ) := by
        field_simp
    _ ≤ (∑ x ∈ F, sgnDot x (center a)) / (fiberCard f a : ℚ) := by
        rw [div_le_div_iff_of_pos_right hmpos]
        exact hlow

/-- 纤维均值的范数平方下界：`‖μ_a‖² ≥ (n−2D)²/n`。 -/
lemma fiber_mean_norm {k D : ℕ} {f : (Fin n → Bool) → Fin k}
    {center : Fin k → (Fin n → Bool)} (hn : 1 ≤ n) (hD : 2 * D < n)
    (hf : Function.Surjective f) (hc : ∀ x, hammingDist x (center (f x)) ≤ D) (a : Fin k) :
    ((n : ℚ) - 2 * (D : ℚ)) ^ 2 / n ≤ ∑ i : Fin n, (condMean f a i) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun i => condMean f a i) (fun i => signWord (center a) i)
  have hnorm : (∑ i : Fin n, (signWord (center a) i) ^ 2) = (n : ℚ) := by
    rw [← sgnDot_self (center a)]
    unfold sgnDot
    exact Finset.sum_congr rfl (fun i _ => by rw [sq])
  have hdot := fiber_condMean_dot_ge hf hc a
  have hpos : (0 : ℚ) < (n : ℚ) - 2 * (D : ℚ) := by
    have hDq : (2 * (D : ℚ)) < (n : ℚ) := by exact_mod_cast hD
    linarith
  have hsq : ((n : ℚ) - 2 * (D : ℚ)) ^ 2 ≤
      (∑ i : Fin n, condMean f a i * signWord (center a) i) ^ 2 :=
    pow_le_pow_left₀ hpos.le hdot 2
  have hbound : ((n : ℚ) - 2 * (D : ℚ)) ^ 2 ≤
      (∑ i : Fin n, (condMean f a i) ^ 2) * (n : ℚ) := by
    calc ((n : ℚ) - 2 * (D : ℚ)) ^ 2
        ≤ (∑ i : Fin n, condMean f a i * signWord (center a) i) ^ 2 := hsq
      _ ≤ (∑ i : Fin n, (condMean f a i) ^ 2) *
            (∑ i : Fin n, (signWord (center a) i) ^ 2) := by
          simpa using hcs
      _ = (∑ i : Fin n, (condMean f a i) ^ 2) * (n : ℚ) := by rw [hnorm]
  have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  rwa [div_le_iff₀ hnq]

/-! ## 三、总得分：按真实纤维权重求和 -/

/-- 交换两重和：`blockW f = ∑_a p_a * ‖μ_a‖²`。 -/
lemma blockW_eq_sum {k : ℕ} (f : (Fin n → Bool) → Fin k) :
    blockW f = ∑ a : Fin k, pOf f a * ∑ i : Fin n, (condMean f a i) ^ 2 := by
  show (∑ i : Fin n, wCoord f i) = ∑ a : Fin k, pOf f a * ∑ i : Fin n, (condMean f a i) ^ 2
  unfold wCoord
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.mul_sum]

/-- **覆盖 ⇒ 得分下界**：若每个词与所属标签中心距离 ≤ D（且满射），则
`blockW f ≥ n (1 − 2D/n)^2`。 -/
theorem blockW_ge_of_cover {k D : ℕ} {f : (Fin n → Bool) → Fin k}
    {center : Fin k → (Fin n → Bool)} (hn : 1 ≤ n) (hD : 2 * D < n)
    (hf : Function.Surjective f) (hc : ∀ x, hammingDist x (center (f x)) ≤ D) :
    (blockW f : ℚ) ≥ (n : ℚ) * (1 - (2 * (D : ℚ)) / n) ^ 2 := by
  have hfib : ∀ a : Fin k,
      ((n : ℚ) - 2 * (D : ℚ)) ^ 2 / n ≤ ∑ i : Fin n, (condMean f a i) ^ 2 :=
    fun a => fiber_mean_norm hn hD hf hc a
  rw [blockW_eq_sum]
  calc ∑ a : Fin k, pOf f a * ∑ i : Fin n, (condMean f a i) ^ 2
      ≥ ∑ a : Fin k, pOf f a * (((n : ℚ) - 2 * (D : ℚ)) ^ 2 / n) := by
        refine Finset.sum_le_sum (fun a _ => ?_)
        exact mul_le_mul_of_nonneg_left (hfib a) (pOf_nonneg f a)
    _ = (((n : ℚ) - 2 * (D : ℚ)) ^ 2 / n) * ∑ a : Fin k, pOf f a := by
        rw [← Finset.sum_mul]
        ring
    _ = ((n : ℚ) - 2 * (D : ℚ)) ^ 2 / n := by rw [sum_pOf, mul_one]
    _ = (n : ℚ) * (1 - (2 * (D : ℚ)) / n) ^ 2 := by
        have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        field_simp

end MathlibEnv.V6R23.BlockScore
