/-
# MathlibEnv.Track1b: Track 1 信息论主桥（T1.5 / T1.6 / T1.7）

本模块证明总规划（主线一）中的三个信息论命题：

* **T1.5** 条件互信息 `I(V₁;V₂|U)=0` 与「每个 `u` 切片上支撑是矩形」的单向桥，
  以及两盏灯 `45/45/5/5` 这个「支撑矩形 ⇏ 条件独立」的严格反例。
* **T1.6** 熵链式法则（复用 `MathlibEnv.Entropy`）、强次可加性
  `H(X,Y,Z)+H(Y) ≤ H(X,Y)+H(Y,Z)`、三灯偶校验纯协同（成对互信息全 0、
  `I(X₃;(X₁,X₂))=1`、交互信息 `=-1`）。
* **T1.7** 支撑落在非空有限集 `W` 上的最大熵原理
  `H(P) ≤ log₂|W|`，且取等当且仅当 `P` 是 `W` 上的均匀分布。

熵一律以 bit 为单位（`Real.logb 2`），KL 一律复用 `MathlibEnv.Common` 的
`klDiv_subprob_nonneg`（次概率 Gibbs 不等式）。
-/
import MathlibEnv.Common
import MathlibEnv.EntropyAlgebra

open Finset
open scoped BigOperators
open Classical

namespace MathlibEnv.Track1b

noncomputable section

/-! ## T1.5 : conditional mutual information and the support bridge -/

/-- 三元联合分布 `p u v₁ v₂`。 -/
structure IsJointPMF3 {U V1 V2 : Type*} [Fintype U] [Fintype V1] [Fintype V2]
    (p : U → V1 → V2 → ℝ) : Prop where
  nonneg : ∀ u v1 v2, 0 ≤ p u v1 v2
  sum_eq_one : ∑ u, ∑ v1, ∑ v2, p u v1 v2 = 1

variable {U V1 V2 : Type*} [Fintype U] [Fintype V1] [Fintype V2]

/-- `U` 的边缘。 -/
def margU (p : U → V1 → V2 → ℝ) : U → ℝ := fun u => ∑ v1, ∑ v2, p u v1 v2

/-- `(U,V₁)` 的边缘。 -/
def margUV1 (p : U → V1 → V2 → ℝ) : U → V1 → ℝ := fun u v1 => ∑ v2, p u v1 v2

/-- `(U,V₂)` 的边缘。 -/
def margUV2 (p : U → V1 → V2 → ℝ) : U → V2 → ℝ := fun u v2 => ∑ v1, p u v1 v2

/-- `(V₁,V₂) | U=u` 的条件分布。 -/
def condJoint (p : U → V1 → V2 → ℝ) (u : U) : V1 × V2 → ℝ :=
  fun v => p u v.1 v.2 / margU p u

/-- 条件独立时 `(V₁,V₂)|u` 应有的乘积分布。 -/
def condProd (p : U → V1 → V2 → ℝ) (u : U) : V1 × V2 → ℝ :=
  fun v => (margUV1 p u v.1 / margU p u) * (margUV2 p u v.2 / margU p u)

/-- 条件互信息 `I(V₁;V₂|U) = ∑_u p(u) D(p(v₁,v₂|u) ‖ p(v₁|u)p(v₂|u))`。 -/
def condMI (p : U → V1 → V2 → ℝ) : ℝ :=
  ∑ u, margU p u * klDiv (condJoint p u) (condProd p u)

/-! ### 求和工具 -/

theorem sum_prod_univ {α β : Type*} [Fintype α] [Fintype β] {M : Type*} [AddCommMonoid M]
    (f : α → β → M) : (∑ z : α × β, f z.1 z.2) = ∑ x, ∑ y, f x y :=
  Fintype.sum_prod_type (fun z : α × β => f z.1 z.2)

theorem sum_div_const {ι : Type*} [Fintype ι] (f : ι → ℝ) (m : ℝ) :
    (∑ i, f i / m) = (∑ i, f i) / m :=
  (Finset.sum_div Finset.univ f m).symm

theorem sum_div_nested {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → κ → ℝ) (m : ℝ) :
    (∑ i, ∑ j, f i j / m) = (∑ i, ∑ j, f i j) / m := by
  rw [show (∑ i, ∑ j, f i j / m) = ∑ i, (∑ j, f i j) / m from
    Finset.sum_congr rfl (fun i _ => sum_div_const (fun j => f i j) m)]
  exact sum_div_const (fun i => ∑ j, f i j) m

/-! ### 边缘测度的基本性质 -/

theorem margU_nonneg {p : U → V1 → V2 → ℝ} (hp : IsJointPMF3 p) (u : U) : 0 ≤ margU p u :=
  Finset.sum_nonneg fun v1 _ => Finset.sum_nonneg fun v2 _ => hp.nonneg u v1 v2

theorem margUV1_nonneg {p : U → V1 → V2 → ℝ} (hp : IsJointPMF3 p) (u : U) (v1 : V1) :
    0 ≤ margUV1 p u v1 :=
  Finset.sum_nonneg fun v2 _ => hp.nonneg u v1 v2

theorem margUV2_nonneg {p : U → V1 → V2 → ℝ} (hp : IsJointPMF3 p) (u : U) (v2 : V2) :
    0 ≤ margUV2 p u v2 :=
  Finset.sum_nonneg fun v1 _ => hp.nonneg u v1 v2

omit [Fintype U] in
theorem sum_margUV1 (p : U → V1 → V2 → ℝ) (u : U) : ∑ v1, margUV1 p u v1 = margU p u := rfl

omit [Fintype U] in
theorem sum_margUV2 (p : U → V1 → V2 → ℝ) (u : U) : ∑ v2, margUV2 p u v2 = margU p u := by
  unfold margUV2 margU
  rw [Finset.sum_comm]

theorem sum_margU {p : U → V1 → V2 → ℝ} (hp : IsJointPMF3 p) : ∑ u, margU p u = 1 :=
  hp.sum_eq_one

theorem margU_isPMF {p : U → V1 → V2 → ℝ} (hp : IsJointPMF3 p) : IsPMF (margU p) where
  nonneg := margU_nonneg hp
  sum_eq_one := sum_margU hp

theorem p_le_margU {p : U → V1 → V2 → ℝ} (hp : IsJointPMF3 p) (u : U) (v1 : V1) (v2 : V2) :
    p u v1 v2 ≤ margU p u := by
  have h1 : p u v1 v2 ≤ ∑ v2', p u v1 v2' :=
    Finset.single_le_sum (f := fun v2' => p u v1 v2') (fun j _ => hp.nonneg u v1 j)
      (Finset.mem_univ v2)
  have h2 : (∑ v2', p u v1 v2') ≤ ∑ v1', ∑ v2', p u v1' v2' :=
    Finset.single_le_sum (f := fun v1' => ∑ v2', p u v1' v2')
      (fun j _ => Finset.sum_nonneg fun v2' _ => hp.nonneg u j v2') (Finset.mem_univ v1)
  exact le_trans h1 h2

theorem p_le_margUV1 {p : U → V1 → V2 → ℝ} (hp : IsJointPMF3 p) (u : U) (v1 : V1) (v2 : V2) :
    p u v1 v2 ≤ margUV1 p u v1 :=
  Finset.single_le_sum (f := fun v2' => p u v1 v2') (fun j _ => hp.nonneg u v1 j)
    (Finset.mem_univ v2)

theorem p_le_margUV2 {p : U → V1 → V2 → ℝ} (hp : IsJointPMF3 p) (u : U) (v1 : V1) (v2 : V2) :
    p u v1 v2 ≤ margUV2 p u v2 :=
  Finset.single_le_sum (f := fun v1' => p u v1' v2) (fun j _ => hp.nonneg u j v2)
    (Finset.mem_univ v1)

/-! ### 条件分布是概率分布 -/

omit [Fintype U] in
theorem sum_condJoint (p : U → V1 → V2 → ℝ) (u : U) (hm : margU p u ≠ 0) :
    ∑ v : V1 × V2, condJoint p u v = 1 := by
  unfold condJoint
  rw [sum_prod_univ (fun a b => p u a b / margU p u)]
  rw [sum_div_nested]
  rw [show (∑ x, ∑ y, p u x y) = margU p u from rfl]
  exact div_self hm

theorem condJoint_isPMF {p : U → V1 → V2 → ℝ} (hp : IsJointPMF3 p) (u : U)
    (hm : margU p u ≠ 0) : IsPMF (condJoint p u) where
  nonneg v := div_nonneg (hp.nonneg u v.1 v.2) (margU_nonneg hp u)
  sum_eq_one := sum_condJoint p u hm

omit [Fintype U] in
theorem sum_condProd (p : U → V1 → V2 → ℝ) (u : U) (hm : margU p u ≠ 0) :
    ∑ v : V1 × V2, condProd p u v = 1 := by
  unfold condProd
  rw [sum_prod_univ (fun a b => (margUV1 p u a / margU p u) * (margUV2 p u b / margU p u))]
  have h1 : ∀ a : V1, (∑ b : V2, (margUV1 p u a / margU p u) * (margUV2 p u b / margU p u))
      = (margUV1 p u a / margU p u) * (∑ b : V2, margUV2 p u b / margU p u) := by
    intro a
    rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun a _ => h1 a)]
  rw [← Finset.sum_mul]
  have h2 : (∑ b : V2, margUV2 p u b / margU p u) = 1 := by
    rw [sum_div_const, sum_margUV2]
    exact div_self hm
  have h3 : (∑ a : V1, margUV1 p u a / margU p u) = 1 := by
    rw [sum_div_const, sum_margUV1]
    exact div_self hm
  rw [h2, h3, mul_one]

theorem condProd_isPMF (p : U → V1 → V2 → ℝ) (hp : IsJointPMF3 p) (u : U)
    (hm : margU p u ≠ 0) : IsPMF (condProd p u) where
  nonneg v := mul_nonneg (div_nonneg (margUV1_nonneg hp u v.1) (margU_nonneg hp u))
    (div_nonneg (margUV2_nonneg hp u v.2) (margU_nonneg hp u))
  sum_eq_one := sum_condProd p u hm

/-- 条件分布的乘积在条件联合分布的支撑上严格为正。 -/
theorem condProd_pos {p : U → V1 → V2 → ℝ} (hp : IsJointPMF3 p) (u : U)
    (hm : margU p u ≠ 0) (v : V1 × V2) (hv : condJoint p u v ≠ 0) : 0 < condProd p u v := by
  have hmpos : 0 < margU p u := lt_of_le_of_ne (margU_nonneg hp u) (Ne.symm hm)
  have hp0 : p u v.1 v.2 ≠ 0 := by
    intro h
    exact hv (by simp [condJoint, h])
  have hp1 : 0 < p u v.1 v.2 := lt_of_le_of_ne (hp.nonneg u v.1 v.2) (Ne.symm hp0)
  have hb : 0 < margUV1 p u v.1 := lt_of_lt_of_le hp1 (p_le_margUV1 hp u v.1 v.2)
  have hc : 0 < margUV2 p u v.2 := lt_of_lt_of_le hp1 (p_le_margUV2 hp u v.1 v.2)
  exact mul_pos (div_pos hb hmpos) (div_pos hc hmpos)

/-! ### 条件互信息非负 -/

theorem condMI_term_nonneg {p : U → V1 → V2 → ℝ} (hp : IsJointPMF3 p) (u : U) :
    0 ≤ margU p u * klDiv (condJoint p u) (condProd p u) := by
  by_cases hm : margU p u = 0
  · simp [hm]
  · have := klDiv_nonneg (condJoint p u) (condProd p u) (condJoint_isPMF hp u hm)
      (condProd_isPMF p hp u hm) (condProd_pos hp u hm)
    exact mul_nonneg (margU_nonneg hp u) this

theorem condMI_nonneg {p : U → V1 → V2 → ℝ} (hp : IsJointPMF3 p) : 0 ≤ condMI p :=
  Finset.sum_nonneg fun u _ => condMI_term_nonneg hp u

theorem condMI_term_eq_zero {p : U → V1 → V2 → ℝ} (hp : IsJointPMF3 p) (h : condMI p = 0)
    (u : U) : margU p u * klDiv (condJoint p u) (condProd p u) = 0 := by
  have hnonneg : ∀ u' ∈ (Finset.univ : Finset U),
      0 ≤ margU p u' * klDiv (condJoint p u') (condProd p u') :=
    fun u' _ => condMI_term_nonneg hp u'
  exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 h u (Finset.mem_univ u)

theorem klDiv_eq_zero_off_support {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : IsPMF p) (hq : IsPMF q) (hqpos : ∀ i, p i ≠ 0 → 0 < q i)
    (h : klDiv p q = 0) : ∀ i, p i = 0 → q i = 0 := by
  have hEq : ∀ i, p i ≠ 0 → p i = q i := (klDiv_eq_zero_iff p q hp hq hqpos).1 h
  have hSsub : (Finset.univ.filter (fun j : ι => p j ≠ 0)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hsum_q : ∑ j ∈ (Finset.univ.filter (fun j : ι => p j ≠ 0)), q j = 1 := by
    have h1 : ∑ j ∈ (Finset.univ.filter (fun j : ι => p j ≠ 0)), q j
        = ∑ j ∈ (Finset.univ.filter (fun j : ι => p j ≠ 0)), p j :=
      Finset.sum_congr rfl (fun j hj => (hEq j (Finset.mem_filter.mp hj).2).symm)
    rw [h1]
    rw [Finset.sum_subset hSsub (s₂ := Finset.univ) (f := p)]
    · exact hp.sum_eq_one
    · intro x _ hx
      simpa using hx
  have hsplit := Finset.sum_sdiff (s₁ := Finset.univ.filter (fun j : ι => p j ≠ 0))
    (s₂ := Finset.univ) hSsub (f := q)
  rw [hq.sum_eq_one, hsum_q] at hsplit
  have hzero : ∑ x ∈ Finset.univ \ (Finset.univ.filter (fun j : ι => p j ≠ 0)), q x = 0 := by
    linarith
  have hpoint : ∀ x ∈ Finset.univ \ (Finset.univ.filter (fun j : ι => p j ≠ 0)), q x = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hq.nonneg x)).1 hzero
  intro i hi
  have hiS : i ∉ Finset.univ.filter (fun j : ι => p j ≠ 0) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun h => h hi
  exact hpoint i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩)

theorem div_eq_prod_div_iff {a b c m : ℝ} (hm : m ≠ 0) :
    a / m = (b / m) * (c / m) ↔ a * m = b * c := by
  constructor
  · intro h
    have h2 : (a / m) * (m * m) = ((b / m) * (c / m)) * (m * m) := by rw [h]
    have e1 : (a / m) * (m * m) = a * m := by field_simp
    have e2 : ((b / m) * (c / m)) * (m * m) = b * c := by field_simp
    rw [e1, e2] at h2
    exact h2
  · intro h
    have ha : a / m = (a * m) / (m * m) := by field_simp
    have hb : (b * c) / (m * m) = (b / m) * (c / m) := by field_simp
    rw [ha, ← hb, h]

/-- **T1.5 (1)**：条件互信息为零 `↔` 支撑上的乘积条件 `p(u,v₁,v₂)p(u) = p(u,v₁)p(u,v₂)`。 -/
theorem condMI_eq_zero_iff {p : U → V1 → V2 → ℝ} (hp : IsJointPMF3 p) :
    condMI p = 0 ↔ ∀ u v1 v2, p u v1 v2 ≠ 0 →
      p u v1 v2 * margU p u = margUV1 p u v1 * margUV2 p u v2 := by
  constructor
  · intro h u v1 v2 hp0
    have hm : margU p u ≠ 0 := by
      intro h0
      have hle := p_le_margU hp u v1 v2
      rw [h0] at hle
      exact hp0 (le_antisymm hle (hp.nonneg u v1 v2))
    have hterm := condMI_term_eq_zero hp h u
    have hkl : klDiv (condJoint p u) (condProd p u) = 0 := by
      rcases mul_eq_zero.1 hterm with h' | h'
      · exact absurd h' hm
      · exact h'
    have hq := (klDiv_eq_zero_iff (condJoint p u) (condProd p u) (condJoint_isPMF hp u hm)
      (condProd_isPMF p hp u hm) (condProd_pos hp u hm)).1 hkl
    have hne : condJoint p u (v1, v2) ≠ 0 := by
      simp only [condJoint]
      exact div_ne_zero hp0 hm
    exact (div_eq_prod_div_iff hm).1 (hq (v1, v2) hne)
  · intro h
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hm : margU p u = 0
    · simp [hm]
    · have hkl : klDiv (condJoint p u) (condProd p u) = 0 := by
        rw [klDiv_eq_zero_iff (condJoint p u) (condProd p u) (condJoint_isPMF hp u hm)
          (condProd_isPMF p hp u hm) (condProd_pos hp u hm)]
        intro v hv
        have hp0 : p u v.1 v.2 ≠ 0 := by
          intro hh
          exact hv (by simp [condJoint, hh])
        exact (div_eq_prod_div_iff hm).2 (h u v.1 v.2 hp0)
      rw [hkl, mul_zero]

/-- 支撑的单向包含（无条件成立）：联合支撑包含于乘积支撑。 -/
theorem supp_subset_prod {p : U → V1 → V2 → ℝ} (hp : IsJointPMF3 p) (u : U) (v1 : V1)
    (v2 : V2) (h : p u v1 v2 ≠ 0) :
    margUV1 p u v1 ≠ 0 ∧ margUV2 p u v2 ≠ 0 ∧ margU p u ≠ 0 := by
  have hp1 : 0 < p u v1 v2 := lt_of_le_of_ne (hp.nonneg u v1 v2) (Ne.symm h)
  exact ⟨ne_of_gt (lt_of_lt_of_le hp1 (p_le_margUV1 hp u v1 v2)),
    ne_of_gt (lt_of_lt_of_le hp1 (p_le_margUV2 hp u v1 v2)),
    ne_of_gt (lt_of_lt_of_le hp1 (p_le_margU hp u v1 v2))⟩

/-- **T1.5 (2)** 支撑版重叠块闭包桥：条件独立 `⇒` 每个 `u` 切片上的支撑是矩形。 -/
theorem supp_rect_of_condMI_zero {p : U → V1 → V2 → ℝ} (hp : IsJointPMF3 p)
    (h : condMI p = 0) (u : U) (v1 : V1) (v2 : V2) :
    (p u v1 v2 ≠ 0 ↔ (margUV1 p u v1 ≠ 0 ∧ margUV2 p u v2 ≠ 0 ∧ margU p u ≠ 0)) := by
  constructor
  · intro h0
    exact supp_subset_prod hp u v1 v2 h0
  · rintro ⟨hb, hc, hm⟩
    by_contra hcon
    have hpz : p u v1 v2 = 0 := hcon
    have hmpos : 0 < margU p u := lt_of_le_of_ne (margU_nonneg hp u) (Ne.symm hm)
    have hterm := condMI_term_eq_zero hp h u
    have hkl : klDiv (condJoint p u) (condProd p u) = 0 := by
      rcases mul_eq_zero.1 hterm with h' | h'
      · exact absurd h' hm
      · exact h'
    have hq0 : condJoint p u (v1, v2) = 0 := by
      simp only [condJoint, hpz]
      exact zero_div _
    have hr0 := klDiv_eq_zero_off_support (condJoint_isPMF hp u hm) (condProd_isPMF p hp u hm)
      (condProd_pos hp u hm) hkl (v1, v2) hq0
    have hbpos : 0 < margUV1 p u v1 := lt_of_le_of_ne (margUV1_nonneg hp u v1) (Ne.symm hb)
    have hcpos : 0 < margUV2 p u v2 := lt_of_le_of_ne (margUV2_nonneg hp u v2) (Ne.symm hc)
    have hpos : 0 < condProd p u (v1, v2) :=
      mul_pos (div_pos hbpos hmpos) (div_pos hcpos hmpos)
    linarith

/-! ### 两盏灯 `45/45/5/5`：支撑矩形但**不**条件独立 -/

/-- 两盏灯联合分布：`45/45/5/5`（即 `9/20, 9/20, 1/20, 1/20`）。 -/
noncomputable def lampP : Unit → Bool → Bool → ℝ
  | (), false, false => 9 / 20
  | (), false, true => 1 / 20
  | (), true, false => 1 / 20
  | (), true, true => 9 / 20

theorem lampP_isJointPMF3 : IsJointPMF3 lampP := by
  constructor
  · intro u v1 v2
    cases u
    cases v1 <;> cases v2 <;> simp [lampP] <;> norm_num
  · simp [lampP]
    norm_num

theorem lampP_margU : margU lampP () = 1 := by
  simp [margU, lampP]
  norm_num

theorem lampP_supp_rect : ∀ u v1 v2,
    (lampP u v1 v2 ≠ 0 ↔
      (margUV1 lampP u v1 ≠ 0 ∧ margUV2 lampP u v2 ≠ 0 ∧ margU lampP u ≠ 0)) := by
  intro u v1 v2
  cases u
  cases v1 <;> cases v2 <;> simp [lampP, margUV1, margUV2, margU] <;> norm_num

/-- 两盏灯分布**不**条件独立：`I(V₁;V₂|U) > 0`。 -/
theorem lampP_condMI_pos : 0 < condMI lampP := by
  have hp := lampP_isJointPMF3
  have hm : margU lampP () = 1 := lampP_margU
  have hm' : margU lampP () ≠ 0 := by rw [hm]; norm_num
  rcases lt_or_eq_of_le (condMI_nonneg hp) with h | h
  · exact h
  · exfalso
    have hterm := condMI_term_eq_zero hp h.symm ()
    have hkl : klDiv (condJoint lampP ()) (condProd lampP ()) = 0 := by
      rw [hm, one_mul] at hterm
      exact hterm
    have hq := (klDiv_eq_zero_iff (condJoint lampP ()) (condProd lampP ())
      (condJoint_isPMF hp () hm') (condProd_isPMF lampP hp () hm')
      (condProd_pos hp () hm')).1 hkl
    have hne : condJoint lampP () (false, false) ≠ 0 := by
      simp only [condJoint, hm, lampP]
      norm_num
    have heq := hq (false, false) hne
    have h1 : condJoint lampP () (false, false) = 9 / 20 := by
      simp only [condJoint, hm, lampP]
      norm_num
    have h2 : condProd lampP () (false, false) = 1 / 4 := by
      simp only [condProd, hm, margUV1, margUV2, lampP]
      norm_num
    rw [h1, h2] at heq
    norm_num at heq

/-- 支撑矩形性**不能**推出条件独立（T1.5 的严格反例）。 -/
theorem supp_rect_not_implies_condMI_zero :
    (∀ u v1 v2, (lampP u v1 v2 ≠ 0 ↔
      (margUV1 lampP u v1 ≠ 0 ∧ margUV2 lampP u v2 ≠ 0 ∧ margU lampP u ≠ 0)))
    ∧ ¬ (condMI lampP = 0) :=
  ⟨lampP_supp_rect, ne_of_gt lampP_condMI_pos⟩

/-! ## T1.6.1 熵链式法则（复用簇级引擎 `MathlibEnv.Entropy`） -/

/-- **T1.6 (1)** 链式法则：`H(X,Y) = H(X) + H(Y|X)`。 -/
theorem chainRule_XY {X Y : Type*} [Fintype X] [Fintype Y] {p : X → Y → ℝ}
    (hp : IsJointPMF p) : jointEntropy p = entropy (margX p) + condEntropy p :=
  MathlibEnv.Entropy.jointEntropy_eq_entropy_margX_add_condEntropy hp

/-- **T1.6 (1)** 链式法则（另一写法）：`H(Y|X) = H(X,Y) - H(X)`。 -/
theorem condEntropy_eq_jointEntropy_sub {X Y : Type*} [Fintype X] [Fintype Y]
    {p : X → Y → ℝ} (hp : IsJointPMF p) :
    condEntropy p = jointEntropy p - entropy (margX p) := by
  rw [chainRule_XY hp]
  ring

/-! ## T1.6.2 强次可加性 `H(X,Y,Z) + H(Y) ≤ H(X,Y) + H(Y,Z)` -/

section StrongSubadd

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- 三元联合熵 `H(X,Y,Z)`（三元分布按 `X × Y × Z` 联合分布取熵）。 -/
def H3 (p : X → Y → Z → ℝ) : ℝ :=
  entropy (fun w : X × Y × Z => p w.1 w.2.1 w.2.2)

/-- 二元联合熵 `H(X,Y)`。 -/
def H2XY (p : X → Y → Z → ℝ) : ℝ :=
  entropy (fun w : X × Y => ∑ z, p w.1 w.2 z)

/-- 二元联合熵 `H(Y,Z)`。 -/
def H2YZ (p : X → Y → Z → ℝ) : ℝ :=
  entropy (fun w : Y × Z => ∑ x, p x w.1 w.2)

/-- 一元熵 `H(Y)`。 -/
def H1Y (p : X → Y → Z → ℝ) : ℝ := entropy (fun y => ∑ x, ∑ z, p x y z)

/-- 强次可加性证明中的次概率权重 `p(x,y)p(y,z)/p(y)`。 -/
def ssaQ (p : X → Y → Z → ℝ) : X × Y × Z → ℝ :=
  fun w => (∑ z, p w.1 w.2.1 z) * (∑ x, p x w.2.1 w.2.2) / (∑ x, ∑ z, p x w.2.1 z)

/-- 三元求和改写：`∑_{x×y×z} f = ∑_x ∑_y ∑_z f`。 -/
theorem sum_triple {M : Type*} [AddCommMonoid M] (f : X × Y × Z → M) :
    (∑ w : X × Y × Z, f w) = ∑ x, ∑ y, ∑ z, f (x, y, z) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]

/-- 三元求和换序：`∑_y ∑_x ∑_z = ∑_x ∑_y ∑_z`。 -/
theorem sum3_reorder_yxz {M : Type*} [AddCommMonoid M] (f : X → Y → Z → M) :
    (∑ y, ∑ x, ∑ z, f x y z) = ∑ x, ∑ y, ∑ z, f x y z := by
  rw [show (∑ y, ∑ x, ∑ z, f x y z) = ∑ a : Y, ∑ b : X, ∑ z, f b a z from rfl]
  exact Finset.sum_comm (f := fun (a : Y) (b : X) => ∑ z, f b a z)

/-- 三元求和换序：`∑_y ∑_z ∑_x = ∑_x ∑_y ∑_z`。 -/
theorem sum3_reorder_yzx {M : Type*} [AddCommMonoid M] (f : X → Y → Z → M) :
    (∑ y, ∑ z, ∑ x, f x y z) = ∑ x, ∑ y, ∑ z, f x y z := by
  rw [show (∑ y, ∑ z, ∑ x, f x y z) = ∑ y, ∑ x, ∑ z, f x y z from
    Finset.sum_congr rfl (fun y _ => Finset.sum_comm (f := fun z x => f x y z))]
  exact sum3_reorder_yxz f

theorem margY3_nonneg {p : X → Y → Z → ℝ} (hp : IsJointPMF3 p) (y : Y) :
    0 ≤ ∑ x, ∑ z, p x y z :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ => hp.nonneg x y z

theorem margXY3_nonneg {p : X → Y → Z → ℝ} (hp : IsJointPMF3 p) (x : X) (y : Y) :
    0 ≤ ∑ z, p x y z :=
  Finset.sum_nonneg fun z _ => hp.nonneg x y z

theorem margYZ3_nonneg {p : X → Y → Z → ℝ} (hp : IsJointPMF3 p) (y : Y) (z : Z) :
    0 ≤ ∑ x, p x y z :=
  Finset.sum_nonneg fun x _ => hp.nonneg x y z

theorem p_le_margXY3 {p : X → Y → Z → ℝ} (hp : IsJointPMF3 p) (x : X) (y : Y) (z : Z) :
    p x y z ≤ ∑ z', p x y z' :=
  Finset.single_le_sum (f := fun z' => p x y z') (fun j _ => hp.nonneg x y j)
    (Finset.mem_univ z)

theorem p_le_margYZ3 {p : X → Y → Z → ℝ} (hp : IsJointPMF3 p) (x : X) (y : Y) (z : Z) :
    p x y z ≤ ∑ x', p x' y z :=
  Finset.single_le_sum (f := fun x' => p x' y z) (fun j _ => hp.nonneg j y z)
    (Finset.mem_univ x)

theorem p_le_margY3 {p : X → Y → Z → ℝ} (hp : IsJointPMF3 p) (x : X) (y : Y) (z : Z) :
    p x y z ≤ ∑ x', ∑ z', p x' y z' := by
  have h1 := p_le_margXY3 hp x y z
  have h2 : (∑ z', p x y z') ≤ ∑ x', ∑ z', p x' y z' :=
    Finset.single_le_sum (f := fun x' => ∑ z', p x' y z')
      (fun j _ => Finset.sum_nonneg fun z' _ => hp.nonneg j y z') (Finset.mem_univ x)
  exact le_trans h1 h2

/-- 三元联合分布在 `Y` 优先的求和顺序下仍归一。 -/
theorem sum_joint_eq_one {p : X → Y → Z → ℝ} (hp : IsJointPMF3 p) :
    (∑ y, ∑ x, ∑ z, p x y z) = 1 := by
  rw [sum3_reorder_yxz]
  exact hp.sum_eq_one

theorem H3_eq (p : X → Y → Z → ℝ) :
    H3 p = -∑ x, ∑ y, ∑ z, p x y z * Real.logb 2 (p x y z) := by
  unfold H3 entropy
  rw [sum_triple]

theorem H2XY_eq (p : X → Y → Z → ℝ) :
    H2XY p = -∑ x, ∑ y, ∑ z, p x y z * Real.logb 2 (∑ z', p x y z') := by
  unfold H2XY entropy
  rw [Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul]

theorem H2YZ_eq (p : X → Y → Z → ℝ) :
    H2YZ p = -∑ x, ∑ y, ∑ z, p x y z * Real.logb 2 (∑ x', p x' y z) := by
  unfold H2YZ entropy
  rw [Fintype.sum_prod_type]
  congr 1
  rw [show (∑ y, ∑ z, (∑ x, p x y z) * Real.logb 2 (∑ x, p x y z))
      = ∑ y, ∑ z, ∑ x, p x y z * Real.logb 2 (∑ x', p x' y z) from by
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_mul]]
  exact sum3_reorder_yzx (fun x y z => p x y z * Real.logb 2 (∑ x', p x' y z))

theorem H1Y_eq (p : X → Y → Z → ℝ) :
    H1Y p = -∑ x, ∑ y, ∑ z, p x y z * Real.logb 2 (∑ x', ∑ z', p x' y z') := by
  unfold H1Y entropy
  congr 1
  rw [show (∑ y, (∑ x, ∑ z, p x y z) * Real.logb 2 (∑ x, ∑ z, p x y z))
      = ∑ y, ∑ x, ∑ z, p x y z * Real.logb 2 (∑ x', ∑ z', p x' y z') from by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]]
  exact sum3_reorder_yxz (fun x y z => p x y z * Real.logb 2 (∑ x', ∑ z', p x' y z'))

theorem triple_isPMF {p : X → Y → Z → ℝ} (hp : IsJointPMF3 p) :
    IsPMF (fun w : X × Y × Z => p w.1 w.2.1 w.2.2) where
  nonneg w := hp.nonneg w.1 w.2.1 w.2.2
  sum_eq_one := by
    rw [sum_triple]
    exact hp.sum_eq_one

theorem ssaQ_nonneg {p : X → Y → Z → ℝ} (hp : IsJointPMF3 p) (w : X × Y × Z) :
    0 ≤ ssaQ p w :=
  div_nonneg (mul_nonneg (margXY3_nonneg hp w.1 w.2.1) (margYZ3_nonneg hp w.2.1 w.2.2))
    (margY3_nonneg hp w.2.1)

theorem ssaQ_pos {p : X → Y → Z → ℝ} (hp : IsJointPMF3 p) (w : X × Y × Z)
    (hw : p w.1 w.2.1 w.2.2 ≠ 0) : 0 < ssaQ p w := by
  have hp1 : 0 < p w.1 w.2.1 w.2.2 := lt_of_le_of_ne (hp.nonneg w.1 w.2.1 w.2.2) (Ne.symm hw)
  exact div_pos
    (mul_pos (lt_of_lt_of_le hp1 (p_le_margXY3 hp w.1 w.2.1 w.2.2))
      (lt_of_lt_of_le hp1 (p_le_margYZ3 hp w.1 w.2.1 w.2.2)))
    (lt_of_lt_of_le hp1 (p_le_margY3 hp w.1 w.2.1 w.2.2))

/-- `ssaQ` 的权重和为 `1`（次概率权重，Gibbs 引擎只用 `≤ 1`）。 -/
theorem sum_ssaQ {p : X → Y → Z → ℝ} (hp : IsJointPMF3 p) :
    ∑ w : X × Y × Z, ssaQ p w = 1 := by
  rw [sum_triple]
  have hinner : ∀ y, (∑ x, ∑ z, ssaQ p (x, y, z)) = ∑ x', ∑ z', p x' y z' := by
    intro y
    unfold ssaQ
    by_cases hy : (∑ x', ∑ z', p x' y z') = 0
    · have h1 : ∀ x, (∑ z', p x y z') = 0 := fun x =>
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun x _ => Finset.sum_nonneg fun z _ => hp.nonneg x y z)).1 hy x (Finset.mem_univ x)
      have h2 : ∀ x z, p x y z = 0 := fun x z =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hp.nonneg x y z)).1 (h1 x) z
          (Finset.mem_univ z)
      have hYZ0 : ∀ z, (∑ x', p x' y z) = 0 := fun z =>
        Finset.sum_eq_zero fun x _ => h2 x z
      simp [h1, hYZ0]
    · have hx : (∑ x, ∑ z', p x y z') = ∑ x', ∑ z', p x' y z' := rfl
      have hz : (∑ z, ∑ x', p x' y z) = ∑ x', ∑ z', p x' y z' := Finset.sum_comm
      have hstep : ∀ x, (∑ z, (∑ z', p x y z') * (∑ x', p x' y z) / (∑ x', ∑ z', p x' y z'))
          = (∑ z', p x y z') * ((∑ z, ∑ x', p x' y z) / (∑ x', ∑ z', p x' y z')) := by
        intro x
        rw [show (∑ z, (∑ z', p x y z') * (∑ x', p x' y z) / (∑ x', ∑ z', p x' y z'))
            = ∑ z, (∑ z', p x y z') * ((∑ x', p x' y z) / (∑ x', ∑ z', p x' y z')) from
          Finset.sum_congr rfl (fun z _ => by ring)]
        rw [← Finset.mul_sum, sum_div_const]
      rw [Finset.sum_congr rfl (fun x _ => hstep x)]
      rw [← Finset.sum_mul, hx, hz, div_self hy, mul_one]
  have hstep : (∑ y, ∑ x, ∑ z, ssaQ p (x, y, z)) = ∑ y, ∑ x', ∑ z', p x' y z' :=
    Finset.sum_congr rfl (fun y _ => hinner y)
  have h1 : (∑ x, ∑ y, ∑ z, ssaQ p (x, y, z)) = ∑ y, ∑ x, ∑ z, ssaQ p (x, y, z) :=
    (sum3_reorder_yxz (fun x y z => ssaQ p (x, y, z))).symm
  rw [h1, hstep]
  exact sum_joint_eq_one hp

/-- **T1.6 (2) 核心恒等式**：熵差 = 条件 KL 散度（单个三重和的形式）。 -/
theorem ssa_identity (p : X → Y → Z → ℝ) (hp : IsJointPMF3 p) :
    H2XY p + H2YZ p - H3 p - H1Y p
      = klDiv (fun w : X × Y × Z => p w.1 w.2.1 w.2.2) (ssaQ p) := by
  have hXY := H2XY_eq p
  have hYZ := H2YZ_eq p
  have h3 := H3_eq p
  have h1 := H1Y_eq p
  have hcomb : (-∑ x, ∑ y, ∑ z, p x y z * Real.logb 2 (∑ z', p x y z'))
      + (-∑ x, ∑ y, ∑ z, p x y z * Real.logb 2 (∑ x', p x' y z))
      - (-∑ x, ∑ y, ∑ z, p x y z * Real.logb 2 (p x y z))
      - (-∑ x, ∑ y, ∑ z, p x y z * Real.logb 2 (∑ x', ∑ z', p x' y z'))
      = ∑ x, ∑ y, ∑ z, (p x y z * Real.logb 2 (p x y z)
          + p x y z * Real.logb 2 (∑ x', ∑ z', p x' y z')
          - p x y z * Real.logb 2 (∑ z', p x y z')
          - p x y z * Real.logb 2 (∑ x', p x' y z)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have hpoint : ∀ x y z, (p x y z * Real.logb 2 (p x y z)
        + p x y z * Real.logb 2 (∑ x', ∑ z', p x' y z')
        - p x y z * Real.logb 2 (∑ z', p x y z')
        - p x y z * Real.logb 2 (∑ x', p x' y z))
      = p x y z * Real.logb 2
          (p x y z / ((∑ z', p x y z') * (∑ x', p x' y z) / (∑ x', ∑ z', p x' y z'))) := by
    intro x y z
    by_cases hp0 : p x y z = 0
    · simp [hp0]
    · have hp1 : 0 < p x y z := lt_of_le_of_ne (hp.nonneg x y z) (Ne.symm hp0)
      have hmY : 0 < ∑ x', ∑ z', p x' y z' := lt_of_lt_of_le hp1 (p_le_margY3 hp x y z)
      have hmXY : 0 < ∑ z', p x y z' := lt_of_lt_of_le hp1 (p_le_margXY3 hp x y z)
      have hmYZ : 0 < ∑ x', p x' y z := lt_of_lt_of_le hp1 (p_le_margYZ3 hp x y z)
      have hmYne : (∑ x', ∑ z', p x' y z') ≠ 0 := hmY.ne'
      have hmXYne : (∑ z', p x y z') ≠ 0 := hmXY.ne'
      have hmYZne : (∑ x', p x' y z) ≠ 0 := hmYZ.ne'
      have hdiv : (p x y z * (∑ x', ∑ z', p x' y z')) / ((∑ z', p x y z') * (∑ x', p x' y z))
          = p x y z / ((∑ z', p x y z') * (∑ x', p x' y z) / (∑ x', ∑ z', p x' y z')) := by
        field_simp
      rw [← hdiv, Real.logb_div (mul_ne_zero hp0 hmYne) (mul_ne_zero hmXYne hmYZne),
        Real.logb_mul hp0 hmYne, Real.logb_mul hmXYne hmYZne]
      ring
  calc H2XY p + H2YZ p - H3 p - H1Y p
      = (-∑ x, ∑ y, ∑ z, p x y z * Real.logb 2 (∑ z', p x y z'))
        + (-∑ x, ∑ y, ∑ z, p x y z * Real.logb 2 (∑ x', p x' y z))
        - (-∑ x, ∑ y, ∑ z, p x y z * Real.logb 2 (p x y z))
        - (-∑ x, ∑ y, ∑ z, p x y z * Real.logb 2 (∑ x', ∑ z', p x' y z')) := by
          rw [hXY, hYZ, h3, h1]
    _ = ∑ x, ∑ y, ∑ z, (p x y z * Real.logb 2 (p x y z)
          + p x y z * Real.logb 2 (∑ x', ∑ z', p x' y z')
          - p x y z * Real.logb 2 (∑ z', p x y z')
          - p x y z * Real.logb 2 (∑ x', p x' y z)) := hcomb
    _ = ∑ x, ∑ y, ∑ z, p x y z * Real.logb 2
          (p x y z / ((∑ z', p x y z') * (∑ x', p x' y z) / (∑ x', ∑ z', p x' y z'))) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
            Finset.sum_congr rfl fun z _ => hpoint x y z
    _ = klDiv (fun w : X × Y × Z => p w.1 w.2.1 w.2.2) (ssaQ p) := by
          unfold klDiv ssaQ
          rw [sum_triple (f := fun w : X × Y × Z =>
            p w.1 w.2.1 w.2.2 * Real.logb 2 (p w.1 w.2.1 w.2.2
              / ((∑ z', p w.1 w.2.1 z') * (∑ x', p x' w.2.1 w.2.2)
                / (∑ x', ∑ z', p x' w.2.1 z'))))]

/-- **T1.6 (2)** 强次可加性：`H(X,Y,Z) + H(Y) ≤ H(X,Y) + H(Y,Z)`。 -/
theorem strong_subadditive {p : X → Y → Z → ℝ} (hp : IsJointPMF3 p) :
    H3 p + H1Y p ≤ H2XY p + H2YZ p := by
  have hid := ssa_identity p hp
  have hnn : 0 ≤ klDiv (fun w : X × Y × Z => p w.1 w.2.1 w.2.2) (ssaQ p) :=
    klDiv_subprob_nonneg (fun w : X × Y × Z => p w.1 w.2.1 w.2.2) (ssaQ p)
      (triple_isPMF hp) (ssaQ_nonneg hp) (ssaQ_pos hp) (le_of_eq (sum_ssaQ hp))
  linarith

end StrongSubadd

/-! ## 数值辅助：`logb 2` 的精确值 -/

theorem logb_two_self : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)

theorem logb_two_four : Real.logb 2 (4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, logb_two_self]
  norm_num

theorem logb_two_half : Real.logb 2 (1 / 2 : ℝ) = -1 := by
  rw [show (1 / 2 : ℝ) = ((2 : ℝ) ^ 1)⁻¹ by norm_num, Real.logb_inv, Real.logb_pow, logb_two_self]
  norm_num

theorem logb_two_quarter : Real.logb 2 (1 / 4 : ℝ) = -2 := by
  rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.logb_inv, Real.logb_pow, logb_two_self]
  norm_num

theorem logb_two_eighth : Real.logb 2 (1 / 8 : ℝ) = -3 := by
  rw [show (1 / 8 : ℝ) = ((2 : ℝ) ^ 3)⁻¹ by norm_num, Real.logb_inv, Real.logb_pow, logb_two_self]
  norm_num

/-! ## T1.7 支撑受约束的最大熵原理 -/

section MaxEntropy

variable {κ : Type*} [Fintype κ]

omit [Fintype κ] in
/-- `W.card` 作为实数严格为正（`W` 非空）。 -/
theorem card_pos_real {W : Finset κ} (hW : W.Nonempty) : (0 : ℝ) < (W.card : ℝ) := by
  exact_mod_cast Finset.card_pos.mpr hW

/-- 两个概率分布的乘积是乘积空间上的概率分布。 -/
theorem isPMF_prod {α β : Type*} [Fintype α] [Fintype β] {p : α → ℝ} {q : β → ℝ}
    (hp : IsPMF p) (hq : IsPMF q) : IsPMF (fun z : α × β => p z.1 * q z.2) where
  nonneg z := mul_nonneg (hp.nonneg z.1) (hq.nonneg z.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl
      (fun a _ => (Finset.mul_sum (s := Finset.univ) (f := q) (a := p a)).symm)]
    simp [hq.sum_eq_one, hp.sum_eq_one]

/-- 全空间均匀分布的熵：`H(U_κ) = log₂ |κ|`。 -/
theorem entropy_uniform [Nonempty κ] :
    entropy (fun _ : κ => ((Fintype.card κ : ℝ))⁻¹) = Real.logb 2 (Fintype.card κ) := by
  have hcpos : (0 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos
  have hu : IsPMF (fun _ : κ => ((Fintype.card κ : ℝ))⁻¹) := isPMF_uniform
  have hpos : ∀ i, (fun _ : κ => ((Fintype.card κ : ℝ))⁻¹) i ≠ 0 →
      0 < ((Fintype.card κ : ℝ))⁻¹ := fun i _ => inv_pos.mpr hcpos
  have hce : crossEntropy (fun _ : κ => ((Fintype.card κ : ℝ))⁻¹)
      (fun _ : κ => ((Fintype.card κ : ℝ))⁻¹) = Real.logb 2 (Fintype.card κ) := by
    unfold crossEntropy
    have hconst : ∀ i : κ, ((Fintype.card κ : ℝ))⁻¹ * Real.logb 2 (((Fintype.card κ : ℝ))⁻¹)
        = -(((Fintype.card κ : ℝ))⁻¹ * Real.logb 2 (Fintype.card κ)) := by
      intro i
      rw [Real.logb_inv]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hconst i), Finset.sum_neg_distrib, ← Finset.sum_mul,
      hu.sum_eq_one, one_mul]
    ring
  have hkl : klDiv (fun _ : κ => ((Fintype.card κ : ℝ))⁻¹)
      (fun _ : κ => ((Fintype.card κ : ℝ))⁻¹) = 0 := by
    rw [klDiv_eq_zero_iff _ _ hu hu hpos]
    intro i _
    rfl
  rw [crossEntropy_eq_entropy_add_kl _ _ hpos, hkl, add_zero] at hce
  exact hce

/-- 非空有限集 `W` 上的均匀分布（以指示函数写在环境空间上）是概率分布。 -/
theorem isPMF_uniformOn [DecidableEq κ] (W : Finset κ) (hW : W.Nonempty) :
    IsPMF (fun i => if i ∈ W then ((W.card : ℝ))⁻¹ else 0) := by
  have hcpos : (0 : ℝ) < (W.card : ℝ) := card_pos_real hW
  refine ⟨?_, ?_⟩
  · intro i
    by_cases hi : i ∈ W
    · rw [ite_eq_left hi]; exact inv_nonneg.mpr hcpos.le
    · rw [ite_eq_right hi]
  · rw [← Finset.sum_subset (Finset.subset_univ W) (fun x _ hx => by rw [ite_eq_right hx])]
    rw [Finset.sum_congr rfl (fun x hx => ite_eq_left hx)]
    rw [Finset.sum_const, nsmul_eq_mul]
    rw [show ((W.card : ℕ) : ℝ) = ((W.card : ℝ)) by norm_num]
    exact mul_inv_cancel₀ hcpos.ne'

/-- 在非空有限集 `W` 上均匀分布的熵：`H(U_W) = log₂ |W|`。 -/
theorem entropy_uniform_on [DecidableEq κ] (W : Finset κ) (hW : W.Nonempty) :
    entropy (fun i => if i ∈ W then ((W.card : ℝ))⁻¹ else 0) = Real.logb 2 (W.card) := by
  set c : ℝ := (W.card : ℝ) with hc
  have hcpos : 0 < c := by
    rw [hc]
    exact card_pos_real hW
  have hval : ∀ i ∈ W, (if i ∈ W then c⁻¹ else 0) = c⁻¹ := fun i hi => ite_eq_left hi
  have hout : ∀ i, i ∉ W → (if i ∈ W then c⁻¹ else 0) = 0 := fun i hi => ite_eq_right hi
  have hsum : ∑ i, (if i ∈ W then c⁻¹ else 0) = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ W) (fun x _ hx => hout x hx)]
    rw [Finset.sum_congr rfl (fun x hx => hval x hx)]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((W.card : ℕ) : ℝ) = c := hc.symm
    rw [hcard, mul_inv_cancel₀ hcpos.ne']
  have hpmf : IsPMF (fun i => if i ∈ W then c⁻¹ else 0) := by
    refine ⟨?_, hsum⟩
    intro i
    by_cases hi : i ∈ W
    · rw [ite_eq_left hi]; exact inv_nonneg.mpr hcpos.le
    · rw [ite_eq_right hi]
  have hpos : ∀ i, (if i ∈ W then c⁻¹ else 0) ≠ 0 → 0 < (if i ∈ W then c⁻¹ else 0) := by
    intro i hi
    by_cases hiW : i ∈ W
    · rw [ite_eq_left hiW] at *; exact inv_pos.mpr hcpos
    · rw [ite_eq_right hiW] at hi; exact absurd rfl hi
  have hkl : klDiv (fun i => if i ∈ W then c⁻¹ else 0) (fun i => if i ∈ W then c⁻¹ else 0)
      = 0 := by
    rw [klDiv_eq_zero_iff _ _ hpmf hpmf hpos]
    intro i _
    rfl
  have hce : crossEntropy (fun i => if i ∈ W then c⁻¹ else 0)
      (fun i => if i ∈ W then c⁻¹ else 0) = Real.logb 2 c := by
    unfold crossEntropy
    rw [← Finset.sum_subset (Finset.subset_univ W) (fun x _ hx => by
      simp [hout x hx])]
    have hterm : ∀ i ∈ W, (if i ∈ W then c⁻¹ else 0) * Real.logb 2 (if i ∈ W then c⁻¹ else 0)
        = -(c⁻¹ * Real.logb 2 c) := by
      intro i hi
      rw [hval i hi, Real.logb_inv]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((W.card : ℕ) : ℝ) = c := hc.symm
    rw [hcard]
    rw [show c * (-(c⁻¹ * Real.logb 2 c)) = -(c * (c⁻¹ * Real.logb 2 c)) by ring,
      show c * (c⁻¹ * Real.logb 2 c) = (c * c⁻¹) * Real.logb 2 c by ring,
      mul_inv_cancel₀ hcpos.ne', one_mul]
    ring
  rw [crossEntropy_eq_entropy_add_kl _ _ hpos] at hce
  rw [hkl, add_zero] at hce
  exact hce

/-- 支撑落在 `W` 上的分布与非空集 `W` 上均匀分布的交叉熵恰为 `log₂ |W|`。 -/
theorem crossEntropy_uniformOn_of_support [DecidableEq κ] {W : Finset κ} {P : κ → ℝ}
    (hP : IsPMF P) (hsupp : ∀ x, x ∉ W → P x = 0) :
    crossEntropy P (fun i => if i ∈ W then ((W.card : ℝ))⁻¹ else 0) = Real.logb 2 (W.card) := by
  unfold crossEntropy
  have hpoint : ∀ i, P i * Real.logb 2 (if i ∈ W then ((W.card : ℝ))⁻¹ else 0)
      = P i * Real.logb 2 (((W.card : ℝ))⁻¹) := by
    intro i
    by_cases hi : i ∈ W
    · rw [ite_eq_left hi]
    · rw [ite_eq_right hi, hsupp i hi, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl (fun i _ => hpoint i), ← Finset.sum_mul, hP.sum_eq_one, one_mul,
    Real.logb_inv]
  ring

/-- **T1.7 (不等式部分)**：支撑落在非空有限集 `W` 内的分布满足 `H(P) ≤ log₂ |W|`。 -/
theorem entropy_le_logb_card_of_support [DecidableEq κ] {W : Finset κ} (hW : W.Nonempty)
    {P : κ → ℝ} (hP : IsPMF P) (hsupp : ∀ x, x ∉ W → P x = 0) :
    entropy P ≤ Real.logb 2 (W.card) := by
  have hq : IsPMF (fun i => if i ∈ W then ((W.card : ℝ))⁻¹ else 0) := isPMF_uniformOn W hW
  have hqpos : ∀ i, P i ≠ 0 → 0 < (if i ∈ W then ((W.card : ℝ))⁻¹ else 0) := by
    intro i hi
    have hiW : i ∈ W := by
      by_contra h
      exact hi (hsupp i h)
    rw [ite_eq_left hiW]
    exact inv_pos.mpr (card_pos_real hW)
  have h := entropy_le_crossEntropy P (fun i => if i ∈ W then ((W.card : ℝ))⁻¹ else 0)
    hP hq hqpos
  rw [crossEntropy_uniformOn_of_support hP hsupp] at h
  exact h

/-- **T1.7 (取等部分)**：取等 `H(P) = log₂ |W|` 当且仅当 `P` 是 `W` 上的均匀分布。 -/
theorem entropy_eq_logb_card_iff [DecidableEq κ] {W : Finset κ} (hW : W.Nonempty)
    {P : κ → ℝ} (hP : IsPMF P) (hsupp : ∀ x, x ∉ W → P x = 0) :
    entropy P = Real.logb 2 (W.card) ↔ ∀ x ∈ W, P x = ((W.card : ℝ))⁻¹ := by
  set c : ℝ := (W.card : ℝ) with hc
  have hcpos : 0 < c := by rw [hc]; exact card_pos_real hW
  set q : κ → ℝ := fun i => if i ∈ W then ((W.card : ℝ))⁻¹ else 0 with hq_eq
  have hq : IsPMF q := isPMF_uniformOn W hW
  have hqpos : ∀ i, P i ≠ 0 → 0 < q i := by
    intro i hi
    have hiW : i ∈ W := by
      by_contra h
      exact hi (hsupp i h)
    have : q i = ((W.card : ℝ))⁻¹ := by rw [hq_eq]; exact ite_eq_left hiW
    rw [this]
    exact inv_pos.mpr (card_pos_real hW)
  have hce : crossEntropy P q = Real.logb 2 (W.card) := by
    rw [hq_eq]
    exact crossEntropy_uniformOn_of_support hP hsupp
  have hsumW : ∑ x ∈ W, P x = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ W) (fun x _ hx => hsupp x hx)]
    exact hP.sum_eq_one
  have hsumWq : ∑ x ∈ W, q x = 1 := by
    have hcongr : ∀ x ∈ W, q x = ((W.card : ℝ))⁻¹ := by
      intro x hx
      rw [hq_eq]
      exact ite_eq_left hx
    rw [Finset.sum_congr rfl hcongr]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((W.card : ℕ) : ℝ) = c := hc.symm
    rw [hcard, mul_inv_cancel₀ hcpos.ne']
  constructor
  · intro heq
    have hkl : klDiv P q = 0 := by
      have h := crossEntropy_eq_entropy_add_kl P q hqpos
      rw [hce, heq] at h
      linarith
    have hEqv : ∀ i, P i ≠ 0 → P i = q i := (klDiv_eq_zero_iff P q hP hq hqpos).1 hkl
    intro x hx
    have hnonneg : ∀ y ∈ W, 0 ≤ q y - P y := by
      intro y hy
      by_cases hyP : P y = 0
      · have hqy : q y = ((W.card : ℝ))⁻¹ := by rw [hq_eq]; exact ite_eq_left hy
        rw [hyP, hqy, sub_zero]
        exact (inv_pos.mpr (card_pos_real hW)).le
      · rw [hEqv y hyP]; simp
    have hzero : ∑ y ∈ W, (q y - P y) = 0 := by
      rw [Finset.sum_sub_distrib, hsumWq, hsumW]
      ring
    have hall : ∀ y ∈ W, q y - P y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (s := W) (f := fun y => q y - P y) hnonneg).1 hzero
    have hx0 := hall x hx
    have hqx : q x = ((W.card : ℝ))⁻¹ := by rw [hq_eq]; exact ite_eq_left hx
    linarith
  · intro hunif
    have hPq : P = q := by
      funext i
      by_cases hi : i ∈ W
      · have : q i = ((W.card : ℝ))⁻¹ := by rw [hq_eq]; exact ite_eq_left hi
        rw [hunif i hi, this]
      · have : q i = 0 := by rw [hq_eq]; exact ite_eq_right hi
        rw [hsupp i hi, this]
    rw [hPq, hq_eq, entropy_uniform_on W hW]

/-- **T1.7** 约束整体 `W` 的最大熵原理（`W ⊆ {0,1}^n`）：`H(P) ≤ log₂ |W|`。 -/
theorem max_entropy_principle {n : ℕ} {W : Finset (Fin n → Bool)} (hW : W.Nonempty)
    {P : (Fin n → Bool) → ℝ} (hP : IsPMF P) (hsupp : ∀ x, x ∉ W → P x = 0) :
    entropy P ≤ Real.logb 2 (W.card) :=
  entropy_le_logb_card_of_support hW hP hsupp

/-- **T1.7** 最大熵取等刻画（`W ⊆ {0,1}^n`）：取等当且仅当 `P` 在 `W` 上均匀。 -/
theorem max_entropy_equality_iff {n : ℕ} {W : Finset (Fin n → Bool)} (hW : W.Nonempty)
    {P : (Fin n → Bool) → ℝ} (hP : IsPMF P) (hsupp : ∀ x, x ∉ W → P x = 0) :
    entropy P = Real.logb 2 (W.card) ↔ ∀ x ∈ W, P x = ((W.card : ℝ))⁻¹ :=
  entropy_eq_logb_card_iff hW hP hsupp

end MaxEntropy

/-! ## T1.6.3 三灯偶校验：成对独立但整体强相关的纯协同 -/

section ThreeLamps

/-- 三灯偶校验联合分布：在 `x₁ ⊕ x₂ ⊕ x₃ = 0` 的 4 个点上各 `1/4`，其余为 `0`。 -/
noncomputable def parityP : Bool → Bool → Bool → ℝ
  | false, false, false => 1 / 4
  | false, false, true => 0
  | false, true, false => 0
  | false, true, true => 1 / 4
  | true, false, false => 0
  | true, false, true => 1 / 4
  | true, true, false => 1 / 4
  | true, true, true => 0

/-- 偶校验支撑集：`Bool³` 中满足 `x₁ ⊕ x₂ ⊕ x₃ = 0` 的 4 个点。 -/
def paritySet : Finset (Bool × Bool × Bool) :=
  {(false, false, false), (false, true, true), (true, false, true), (true, true, false)}

theorem paritySet_card : paritySet.card = 4 := by
  simp [paritySet]

theorem paritySet_nonempty : paritySet.Nonempty :=
  ⟨(false, false, false), by simp [paritySet]⟩

theorem parityP_eq_indicator (w : Bool × Bool × Bool) :
    parityP w.1 w.2.1 w.2.2 = if w ∈ paritySet then (1 / 4 : ℝ) else 0 := by
  rcases w with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> simp [parityP, paritySet]

theorem parityP_isJointPMF3 : IsJointPMF3 parityP := by
  refine ⟨?_, ?_⟩
  · intro u v1 v2
    cases u <;> cases v1 <;> cases v2 <;> simp [parityP]
  · simp [parityP]
    norm_num

/-! ### 边缘分布 -/

theorem parityP_margU_val (u : Bool) : margU parityP u = 1 / 2 := by
  cases u <;> simp [margU, parityP] <;> norm_num

theorem parityP_margUV1_val (u v1 : Bool) : margUV1 parityP u v1 = 1 / 4 := by
  cases u <;> cases v1 <;> simp [margUV1, parityP]

theorem parityP_margUV2_val (u v2 : Bool) : margUV2 parityP u v2 = 1 / 4 := by
  cases u <;> cases v2 <;> simp [margUV2, parityP]

theorem parityP_marg23_val (b c : Bool) : (∑ a : Bool, parityP a b c) = 1 / 4 := by
  cases b <;> cases c <;> simp [parityP]

theorem parityP_marg_b_val (b : Bool) : (∑ a : Bool, ∑ c : Bool, parityP a b c) = 1 / 2 := by
  cases b <;> simp [parityP] <;> norm_num

theorem parityP_marg_c_val (c : Bool) : (∑ a : Bool, ∑ b : Bool, parityP a b c) = 1 / 2 := by
  cases c <;> simp [parityP] <;> norm_num

/-! ### 常值熵辅助（`Bool` 上与 `Bool × Bool` 上的均匀分布） -/

/-- `Bool` 上常数 `1/2` 分布的熵为 `1`。 -/
theorem entropy_const_half {f : Bool → ℝ} (h : ∀ x, f x = 1 / 2) : entropy f = 1 := by
  have hf : f = fun _ : Bool => ((Fintype.card Bool : ℝ))⁻¹ := by
    funext x
    rw [h x]
    norm_num [Fintype.card_bool]
  rw [hf, entropy_uniform]
  norm_num [Fintype.card_bool, logb_two_self]

/-- `Bool × Bool` 上常数 `1/4` 分布的熵为 `2`。 -/
theorem entropy_const_quarter {f : Bool × Bool → ℝ} (h : ∀ z, f z = 1 / 4) : entropy f = 2 := by
  have hf : f = fun _ : Bool × Bool => ((Fintype.card (Bool × Bool) : ℝ))⁻¹ := by
    funext z
    rw [h z]
    norm_num [Fintype.card_prod, Fintype.card_bool]
  rw [hf, entropy_uniform]
  simp [Fintype.card_prod, Fintype.card_bool, logb_two_four]

/-- 三灯联合熵 `H(X₁,X₂,X₃) = 2`（4 个偶校验点上的均匀分布）。 -/
theorem H3_parityP : H3 parityP = 2 := by
  unfold H3
  have h : (fun w : Bool × Bool × Bool => parityP w.1 w.2.1 w.2.2)
      = fun w => if w ∈ paritySet then ((paritySet.card : ℝ))⁻¹ else 0 := by
    funext w
    rw [parityP_eq_indicator w, paritySet_card]
    norm_num
  rw [h, entropy_uniform_on paritySet paritySet_nonempty, paritySet_card]
  simp [logb_two_four]

/-! ### 三个成对互信息全为 `0` -/

theorem parityP_pair12_margX (a : Bool) : margX (fun a b => margUV1 parityP a b) a = 1 / 2 := by
  unfold margX
  have h : ∀ b : Bool, margUV1 parityP a b = 1 / 4 := fun b => parityP_margUV1_val a b
  rw [Finset.sum_congr rfl (fun b _ => h b)]
  simp only [Fintype.sum_bool]
  norm_num

theorem parityP_pair12_margY (b : Bool) : margY (fun a b => margUV1 parityP a b) b = 1 / 2 := by
  unfold margY
  have h : ∀ a : Bool, margUV1 parityP a b = 1 / 4 := fun a => parityP_margUV1_val a b
  rw [Finset.sum_congr rfl (fun a _ => h a)]
  simp only [Fintype.sum_bool]
  norm_num

theorem parityP_jointEntropy12 : jointEntropy (fun a b => margUV1 parityP a b) = 2 := by
  unfold jointEntropy
  exact entropy_const_quarter (fun z => by
    rcases z with ⟨a, b⟩
    exact parityP_margUV1_val a b)

/-- **T1.6 (3)** 前两灯成对互信息为 `0`。 -/
theorem parityP_mutualInfo12 : mutualInfo (fun a b => margUV1 parityP a b) = 0 := by
  unfold mutualInfo
  rw [entropy_const_half (f := margX (fun a b => margUV1 parityP a b))
      (fun a => parityP_pair12_margX a),
    entropy_const_half (f := margY (fun a b => margUV1 parityP a b))
      (fun b => parityP_pair12_margY b),
    parityP_jointEntropy12]
  norm_num

theorem parityP_pair13_margX (a : Bool) : margX (fun a c => margUV2 parityP a c) a = 1 / 2 := by
  unfold margX
  have h : ∀ c : Bool, margUV2 parityP a c = 1 / 4 := fun c => parityP_margUV2_val a c
  rw [Finset.sum_congr rfl (fun c _ => h c)]
  simp only [Fintype.sum_bool]
  norm_num

theorem parityP_pair13_margY (c : Bool) : margY (fun a c => margUV2 parityP a c) c = 1 / 2 := by
  unfold margY
  have h : ∀ a : Bool, margUV2 parityP a c = 1 / 4 := fun a => parityP_margUV2_val a c
  rw [Finset.sum_congr rfl (fun a _ => h a)]
  simp only [Fintype.sum_bool]
  norm_num

theorem parityP_jointEntropy13 : jointEntropy (fun a c => margUV2 parityP a c) = 2 := by
  unfold jointEntropy
  exact entropy_const_quarter (fun z => by
    rcases z with ⟨a, c⟩
    exact parityP_margUV2_val a c)

/-- **T1.6 (3)** 第一、三灯成对互信息为 `0`。 -/
theorem parityP_mutualInfo13 : mutualInfo (fun a c => margUV2 parityP a c) = 0 := by
  unfold mutualInfo
  rw [entropy_const_half (f := margX (fun a c => margUV2 parityP a c))
      (fun a => parityP_pair13_margX a),
    entropy_const_half (f := margY (fun a c => margUV2 parityP a c))
      (fun c => parityP_pair13_margY c),
    parityP_jointEntropy13]
  norm_num

theorem parityP_pair23_margX (b : Bool) :
    margX (fun b c => ∑ a, parityP a b c) b = 1 / 2 := by
  unfold margX
  have h : ∀ c : Bool, (∑ a : Bool, parityP a b c) = 1 / 4 := fun c => parityP_marg23_val b c
  rw [Finset.sum_congr rfl (fun c _ => h c)]
  simp only [Fintype.sum_bool]
  norm_num

theorem parityP_pair23_margY (c : Bool) :
    margY (fun b c => ∑ a, parityP a b c) c = 1 / 2 := by
  unfold margY
  have h : ∀ b : Bool, (∑ a : Bool, parityP a b c) = 1 / 4 := fun b => parityP_marg23_val b c
  rw [Finset.sum_congr rfl (fun b _ => h b)]
  simp only [Fintype.sum_bool]
  norm_num

theorem parityP_jointEntropy23 : jointEntropy (fun b c => ∑ a, parityP a b c) = 2 := by
  unfold jointEntropy
  exact entropy_const_quarter (fun z => by
    rcases z with ⟨b, c⟩
    exact parityP_marg23_val b c)

/-- **T1.6 (3)** 第二、三灯成对互信息为 `0`。 -/
theorem parityP_mutualInfo23 : mutualInfo (fun b c => ∑ a, parityP a b c) = 0 := by
  unfold mutualInfo
  rw [entropy_const_half (f := margX (fun b c => ∑ a, parityP a b c))
      (fun b => parityP_pair23_margX b),
    entropy_const_half (f := margY (fun b c => ∑ a, parityP a b c))
      (fun c => parityP_pair23_margY c),
    parityP_jointEntropy23]
  norm_num

/-! ### `I(X₃;(X₁,X₂)) = 1`：整体强相关 -/

/-- 把后两灯打包成一个变量：`(x₁,x₂) ↦ x₃` 的联合分布。 -/
noncomputable def parityPairP : (Bool × Bool) → Bool → ℝ := fun z c => parityP z.1 z.2 c

/-- `(X₁,X₂,X₃)` 偶校验支撑在 `((x₁,x₂),x₃)` 空间中的 4 个点。 -/
def parityPairSet : Finset ((Bool × Bool) × Bool) :=
  {((false, false), false), ((false, true), true), ((true, false), true), ((true, true), false)}

theorem parityPairSet_card : parityPairSet.card = 4 := by
  simp [parityPairSet]

theorem parityPairSet_nonempty : parityPairSet.Nonempty :=
  ⟨((false, false), false), by simp [parityPairSet]⟩

theorem parityPairP_eq_indicator (w : (Bool × Bool) × Bool) :
    parityPairP w.1 w.2 = if w ∈ parityPairSet then (1 / 4 : ℝ) else 0 := by
  rcases w with ⟨⟨a, b⟩, c⟩
  cases a <;> cases b <;> cases c <;> simp [parityPairP, parityP, parityPairSet]

theorem parityPairP_margX (z : Bool × Bool) : margX parityPairP z = 1 / 4 := by
  unfold margX
  rcases z with ⟨a, b⟩
  cases a <;> cases b <;> simp [parityPairP, parityP]

theorem parityPairP_margY (c : Bool) : margY parityPairP c = 1 / 2 := by
  unfold margY
  rw [Fintype.sum_prod_type]
  cases c <;> simp [parityPairP, parityP] <;> norm_num

theorem parityPairP_jointEntropy : jointEntropy parityPairP = 2 := by
  unfold jointEntropy
  have h : (fun w : (Bool × Bool) × Bool => parityPairP w.1 w.2)
      = fun w => if w ∈ parityPairSet then ((parityPairSet.card : ℝ))⁻¹ else 0 := by
    funext w
    rw [parityPairP_eq_indicator w, parityPairSet_card]
    norm_num
  rw [h, entropy_uniform_on parityPairSet parityPairSet_nonempty, parityPairSet_card]
  simp [logb_two_four]

/-- 互信息关于两个变量的次序对称：`I(X;Y) = I(Y;X)`。 -/
theorem mutualInfo_comm {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ι → κ → ℝ) :
    mutualInfo (fun y x => p x y) = mutualInfo p := by
  have hmX : margX (fun y x => p x y) = margY p := by
    funext y
    rfl
  have hmY : margY (fun y x => p x y) = margX p := by
    funext x
    rfl
  have hJ : jointEntropy (fun y x => p x y) = jointEntropy p := by
    unfold jointEntropy entropy
    congr 1
    exact (Fintype.sum_equiv (Equiv.prodComm ι κ)
      (fun w : ι × κ => p w.1 w.2 * Real.logb 2 (p w.1 w.2))
      (fun v : κ × ι => p v.2 v.1 * Real.logb 2 (p v.2 v.1))
      (fun w => by rcases w with ⟨x, y⟩; rfl)).symm
  unfold mutualInfo
  rw [hmX, hmY, hJ]
  ring

/-- **T1.6 (3)** 整体协同：`I(X₃;(X₁,X₂)) = 1`。 -/
theorem parityP_mutualInfo_X3_pair : mutualInfo parityPairP = 1 := by
  unfold mutualInfo
  rw [entropy_const_quarter (f := margX parityPairP) (fun z => parityPairP_margX z),
    entropy_const_half (f := margY parityPairP) (fun c => parityPairP_margY c),
    parityPairP_jointEntropy]
  norm_num

/-- **T1.6 (3)** 整体协同（`X₃` 写在第一分量）：`I(X₃;(X₁,X₂)) = 1`。 -/
theorem parityP_mutualInfo_pair_X3 : mutualInfo (fun c z => parityPairP z c) = 1 := by
  rw [mutualInfo_comm]
  exact parityP_mutualInfo_X3_pair

/-! ### 交互信息 `= -1` -/

/-- **T1.6 (3)** 交互信息 `H₁+H₂+H₃-H₁₂-H₁₃-H₂₃+H₁₂₃ = -1 < 0`（纯协同）。 -/
theorem parityP_interaction_information :
    (entropy (fun a => ∑ b, ∑ c, parityP a b c)
      + entropy (fun b => ∑ a, ∑ c, parityP a b c)
      + entropy (fun c => ∑ a, ∑ b, parityP a b c)
      - entropy (fun w : Bool × Bool => ∑ c, parityP w.1 w.2 c)
      - entropy (fun w : Bool × Bool => ∑ b, parityP w.1 b w.2)
      - entropy (fun w : Bool × Bool => ∑ a, parityP a w.1 w.2)
      + entropy (fun w : Bool × Bool × Bool => parityP w.1 w.2.1 w.2.2)) = -1 := by
  have h1 : entropy (fun a => ∑ b, ∑ c, parityP a b c) = 1 :=
    entropy_const_half parityP_margU_val
  have h2 : entropy (fun b => ∑ a, ∑ c, parityP a b c) = 1 :=
    entropy_const_half parityP_marg_b_val
  have h3 : entropy (fun c => ∑ a, ∑ b, parityP a b c) = 1 :=
    entropy_const_half parityP_marg_c_val
  have h4 : entropy (fun w : Bool × Bool => ∑ c, parityP w.1 w.2 c) = 2 :=
    entropy_const_quarter (fun z => by
      rcases z with ⟨a, b⟩
      exact parityP_margUV1_val a b)
  have h5 : entropy (fun w : Bool × Bool => ∑ b, parityP w.1 b w.2) = 2 :=
    entropy_const_quarter (fun z => by
      rcases z with ⟨a, c⟩
      exact parityP_margUV2_val a c)
  have h6 : entropy (fun w : Bool × Bool => ∑ a, parityP a w.1 w.2) = 2 :=
    entropy_const_quarter (fun z => by
      rcases z with ⟨b, c⟩
      exact parityP_marg23_val b c)
  have h7 : entropy (fun w : Bool × Bool × Bool => parityP w.1 w.2.1 w.2.2) = 2 :=
    H3_parityP
  rw [h1, h2, h3, h4, h5, h6, h7]
  norm_num

end ThreeLamps

end
end MathlibEnv.Track1b
