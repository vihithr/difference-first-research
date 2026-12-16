/-
# Track 6: 自然 → 机械转义的同余、缺损与编码伪影

本文件证 3 组定理（题号 ↔ 定理名 ↔ 一句话数学内容）：

* V6.1① `v6_1_i_quotient_dynamics_iff`
    量化映射 `q : X → B` 上存在确定性商动力学 `fbar : B → B`（使 `q ∘ f = fbar ∘ q`）
    ⇔ `q` 是 `f`-同余（同纤维的点在 `f` 下仍落在同一纤维）。
* V6.1② `v6_1_ii_condEntropy_eq_zero_iff`（通用自证引理）
    对任意有限联合分布 `P`：`condEntropy P = 0` ⇔ 每个条件行的支撑退化，即
    `∀ x y, P x y ≠ 0 → P x y = ∑ y', P x y'`。
* V6.1② `v6_1_ii_joint_condEntropy_eq_zero_iff`（主定理）
    满支撑分布 `P` 下的量化联合分布 `J(b₁, b₂) = Pr_P[q(X) = b₁ ∧ q(f X) = b₂]`：
    `condEntropy J = 0` ⇔ `q` 为 `f`-同余。故量化一旦切穿同余边界，确定性世界在
    机械矩阵里必然涌现严格正条件熵（伪随机性）。
* V6.1③ `v6_1_iii_min_counterexample` / `v6_1_iii_pos_condEntropy`
    `Fin 3` 上的移位动力学 + 2 格量化给出最小非同余反例，且其条件熵严格为正（非空真）；
    `v6_1_iii_condEntropy_exact` 进一步给出该反例条件熵的精确值 `2/3`。
* V6.2① `v6_2_i_lostPairs_mono` —— 缺损差异对在任意确定性后处理下只增不减。
* V6.2② `v6_2_ii_lostPairs_eq_empty_iff` —— 零缺损 ⇔ 单射（无损）。
* V6.3① `v6_3_i_natural_gap` / `v6_3_i_bin4_hamming_cliff`
    `7` 与 `8` 自然序距离为 1，但 `bin4` 编码下汉明距离高达 4（自然序相邻的编码断崖）。
* V6.3② `v6_3_ii_gray4_injective` / `v6_3_ii_gray4_bijective` / `v6_3_ii_gray4_adjacent`
    4 位格雷码为双射，且相邻码字汉明距离恒为 1（换编码消除断崖）。

桥：引擎来自 `MathlibEnv.Common`（`IsPMF`/`IsJointPMF`/`condEntropy`）与
`MathlibEnv.EntropyAlgebra`（`condEntropy_nonneg`）。recon 已确认 Mathlib 无条件熵
定义与「条件熵为零」的现成引理，故本文件自证该刻画（V6.1②的通用引理）。
-/
import Mathlib
import MathlibEnv.Common
import MathlibEnv.EntropyAlgebra

open Finset
open scoped BigOperators

namespace MathlibEnv.V3.Track6

noncomputable section

/-! ## 0. 定义 -/

/-- `q` 是 `f`-同余：同纤维的点在 `f` 下仍落在同一纤维。 -/
def IsFCongruence {X B : Type*} (f : X → X) (q : X → B) : Prop :=
  ∀ x₁ x₂, q x₁ = q x₂ → q (f x₁) = q (f x₂)

/-- 满支撑分布 `P` 下，量化映射 `q` 与动力学 `f` 诱导的联合分布
`J(b₁, b₂) = Pr_P[q(X) = b₁ ∧ q(f X) = b₂]`。 -/
def jointOf {X B : Type*} [Fintype X] [DecidableEq B]
    (P : X → ℝ) (f : X → X) (q : X → B) : B → B → ℝ :=
  fun b₁ b₂ => ∑ x, if q x = b₁ ∧ q (f x) = b₂ then P x else 0

/-! ## 1. V6.1① 商动力学存在 ⇔ 同余 -/

/-- **V6.1①（量化同余 / 商动力学存在性）**：量化映射 `q : X → B` 上存在确定性
商动力学 `fbar : B → B` 使 `∀ x, q (f x) = fbar (q x)`，当且仅当 `q` 是 `f`-同余。
（正向：同纤维直接用；反向：`fbar b := if h : ∃ x, q x = b then q (f (choose h)) else b`，
用同余证良定义。） -/
theorem v6_1_i_quotient_dynamics_iff {X B : Type*} [Fintype X] [DecidableEq X]
    [Fintype B] [DecidableEq B] (f : X → X) (q : X → B) :
    (∃ fbar : B → B, ∀ x, q (f x) = fbar (q x)) ↔
      ∀ x₁ x₂, q x₁ = q x₂ → q (f x₁) = q (f x₂) := by
  constructor
  · rintro ⟨fbar, hf⟩ x₁ x₂ hq
    rw [hf x₁, hf x₂, hq]
  · intro hc
    classical
    refine ⟨fun b => if h : ∃ x, q x = b then q (f (Classical.choose h)) else b, ?_⟩
    intro x
    have hsome : ∃ x', q x' = q x := ⟨x, rfl⟩
    show q (f x) = (if h : ∃ x', q x' = q x then q (f (Classical.choose h)) else q x)
    rw [dite_eq_left hsome]
    exact (hc _ _ (Classical.choose_spec hsome)).symm

/-! ## 2. V6.1② 条件熵为零的通用刻画 -/

/-- 两个不同下标项之和不超过总和（非负权）。 -/
theorem v6_aux_two_terms_le_total {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℝ)
    (hg : ∀ i, 0 ≤ g i) {a b : ι} (hab : a ≠ b) : g a + g b ≤ ∑ i, g i := by
  have ha : a ∈ (Finset.univ : Finset ι) := Finset.mem_univ a
  have hb : b ∈ (Finset.univ : Finset ι).erase a :=
    Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
  have h₁ : g b ≤ ∑ i ∈ (Finset.univ : Finset ι).erase a, g i :=
    Finset.single_le_sum (fun i _ => hg i) hb
  have h₂ : g a + ∑ i ∈ (Finset.univ : Finset ι).erase a, g i = ∑ i, g i :=
    Finset.add_sum_erase Finset.univ g ha
  linarith

/-- **V6.1②的通用自证引理（条件熵零刻画）**：有限联合分布的条件熵为零
当且仅当每个条件行的支撑退化：每个非零项都等于所在行的行和
（等价地，每行至多一个非零项）。 -/
theorem v6_1_ii_condEntropy_eq_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : ι → κ → ℝ) (hP : IsJointPMF P) :
    condEntropy P = 0 ↔ ∀ x y, P x y ≠ 0 → P x y = ∑ y', P x y' := by
  -- 每一项 `t x y = -(P x y * logb 2 (P x y / 行和))` 非负
  have ht_nonneg : ∀ x y, 0 ≤ -(P x y * Real.logb 2 (P x y / (∑ y', P x y'))) := by
    intro x y
    have hm_nonneg : 0 ≤ ∑ y', P x y' := Finset.sum_nonneg fun y' _ => hP.nonneg x y'
    have hle : P x y ≤ ∑ y', P x y' :=
      Finset.single_le_sum (f := fun y' => P x y') (fun j _ => hP.nonneg x j)
        (Finset.mem_univ y)
    by_cases h0 : P x y = 0
    · simp [h0]
    · have hpos : 0 < P x y := lt_of_le_of_ne (hP.nonneg x y) (Ne.symm h0)
      have hmpos : 0 < ∑ y', P x y' := lt_of_lt_of_le hpos hle
      have hratio_nonneg : 0 ≤ P x y / (∑ y', P x y') := div_nonneg hpos.le hmpos.le
      have hratio_le_one : P x y / (∑ y', P x y') ≤ 1 :=
        (div_le_one hmpos).mpr hle
      have hlog : Real.logb 2 (P x y / (∑ y', P x y')) ≤ 0 :=
        Real.logb_nonpos (by norm_num) hratio_nonneg hratio_le_one
      have hprod : P x y * Real.logb 2 (P x y / (∑ y', P x y')) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hpos.le hlog
      exact neg_nonneg.mpr hprod
  have hcond : condEntropy P =
      ∑ x, ∑ y, -(P x y * Real.logb 2 (P x y / (∑ y', P x y'))) := by
    unfold condEntropy
    simp only [Finset.sum_neg_distrib]
  -- 每项为零的刻画
  have hterm_zero : ∀ x y,
      (-(P x y * Real.logb 2 (P x y / (∑ y', P x y'))) = 0) ↔
        (P x y ≠ 0 → P x y = ∑ y', P x y') := by
    intro x y
    constructor
    · intro hz h0
      have hle : P x y ≤ ∑ y', P x y' :=
        Finset.single_le_sum (f := fun y' => P x y') (fun j _ => hP.nonneg x j)
          (Finset.mem_univ y)
      have hpos : 0 < P x y := lt_of_le_of_ne (hP.nonneg x y) (Ne.symm h0)
      have hmpos : 0 < ∑ y', P x y' := lt_of_lt_of_le hpos hle
      have hprod : P x y * Real.logb 2 (P x y / (∑ y', P x y')) = 0 := by
        have := hz
        linarith
      have hlog : Real.logb 2 (P x y / (∑ y', P x y')) = 0 := by
        rcases mul_eq_zero.mp hprod with h | h
        · exact absurd h (ne_of_gt hpos)
        · exact h
      have hratio_pos : 0 < P x y / (∑ y', P x y') := div_pos hpos hmpos
      have hone : P x y / (∑ y', P x y') = 1 :=
        Real.eq_one_of_pos_of_logb_eq_zero (by norm_num) hratio_pos hlog
      rw [div_eq_one_iff_eq hmpos.ne'] at hone
      exact hone
    · intro h
      by_cases h0 : P x y = 0
      · simp [h0]
      · have heq : P x y = ∑ y', P x y' := h h0
        have hmpos : 0 < ∑ y', P x y' := by
          rw [← heq]
          exact lt_of_le_of_ne (hP.nonneg x y) (Ne.symm h0)
        rw [heq, div_self hmpos.ne']
        simp
  have hsum_zero_iff :
      (∑ x, ∑ y, -(P x y * Real.logb 2 (P x y / (∑ y', P x y')))) = 0 ↔
        ∀ x y, -(P x y * Real.logb 2 (P x y / (∑ y', P x y'))) = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg
      (fun x _ => Finset.sum_nonneg fun y _ => ht_nonneg x y)]
    constructor
    · intro h x y
      have hx := h x (Finset.mem_univ x)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => ht_nonneg x y)).mp hx y
        (Finset.mem_univ y)
    · intro h x _
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => ht_nonneg x y)).mpr
        (fun y _ => h x y)
  rw [hcond, hsum_zero_iff]
  constructor
  · intro h x y hny
    exact (hterm_zero x y).mp (h x y) hny
  · intro h x y
    exact (hterm_zero x y).mpr (h x y)

/-! ## 3. V6.1② 量化联合分布：条件熵为零 ⇔ `f`-同余 -/

/-- 量化联合分布 `J(b₁, b₂) = Pr_P[q(X) = b₁ ∧ q(f X) = b₂]` 是联合概率分布。 -/
theorem v6_1_ii_jointOf_isJointPMF {X B : Type*} [Fintype X] [DecidableEq X]
    [Fintype B] [DecidableEq B] (P : X → ℝ) (hP : IsPMF P) (f : X → X) (q : X → B) :
    IsJointPMF (jointOf P f q) where
  nonneg b₁ b₂ := by
    unfold jointOf
    refine Finset.sum_nonneg fun x _ => ?_
    by_cases h : q x = b₁ ∧ q (f x) = b₂
    · simp [h, hP.nonneg x]
    · simp [h]
  sum_eq_one := by
    unfold jointOf
    have hswap :
        (∑ b₁, ∑ b₂, ∑ x, (if q x = b₁ ∧ q (f x) = b₂ then P x else 0 : ℝ)) =
          ∑ x, P x := by
      calc (∑ b₁, ∑ b₂, ∑ x, (if q x = b₁ ∧ q (f x) = b₂ then P x else 0 : ℝ))
          = ∑ b₁, ∑ x, ∑ b₂, (if q x = b₁ ∧ q (f x) = b₂ then P x else 0 : ℝ) := by
            refine Finset.sum_congr rfl fun b₁ _ => ?_
            rw [Finset.sum_comm]
        _ = ∑ x, ∑ b₁, ∑ b₂, (if q x = b₁ ∧ q (f x) = b₂ then P x else 0 : ℝ) := by
            rw [Finset.sum_comm]
        _ = ∑ x, P x := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Fintype.sum_eq_single (q x)]
            · rw [Fintype.sum_eq_single (q (f x))]
              · simp
              · intro b₂ hb₂
                have hne : ¬ (q (f x) = b₂) := fun h => hb₂ h.symm
                simp [hne]
            · intro b₁ hb₁
              have hne : ¬ (q x = b₁) := fun h => hb₁ h.symm
              refine Finset.sum_eq_zero fun b₂ _ => ?_
              simp [hne]
    rw [hswap, hP.sum_eq_one]

/-- **V6.1②（量化同余与"确定性动力学涌现随机性"精确充要定理）**：设 `P` 为 `X` 上
满支撑分布，`J(b₁, b₂) = Pr_P[q(X) = b₁ ∧ q(f X) = b₂]`，则
`condEntropy J = 0` 当且仅当 `q` 是 `f`-同余。
（⇒：若存在同 `q` 但 `q∘f` 不同的两点，则同一条件行有两个不同正项且都等于行和，
与行和为正矛盾。⇐：同余时该行的所有质量落在同一个 `b₂` 上，行退化，条件熵为零。） -/
theorem v6_1_ii_joint_condEntropy_eq_zero_iff {X B : Type*} [Fintype X] [DecidableEq X]
    [Fintype B] [DecidableEq B] (P : X → ℝ) (hP : IsPMF P) (hPpos : ∀ x, 0 < P x)
    (f : X → X) (q : X → B) :
    condEntropy (jointOf P f q) = 0 ↔ IsFCongruence f q := by
  have hJ : IsJointPMF (jointOf P f q) := v6_1_ii_jointOf_isJointPMF P hP f q
  constructor
  · intro hzero
    have hchar := (v6_1_ii_condEntropy_eq_zero_iff (jointOf P f q) hJ).mp hzero
    intro x₁ x₂ hq
    by_contra hne
    have hx₂ : q x₂ = q x₁ := hq.symm
    have hJ1pos : 0 < jointOf P f q (q x₁) (q (f x₁)) := by
      unfold jointOf
      have hsingle := Finset.single_le_sum
        (f := fun x => (if q x = q x₁ ∧ q (f x) = q (f x₁) then P x else 0 : ℝ))
        (fun x _ => by
          by_cases h : q x = q x₁ ∧ q (f x) = q (f x₁)
          · simp [h, hP.nonneg x]
          · simp [h])
        (Finset.mem_univ x₁)
      have hval : (if q x₁ = q x₁ ∧ q (f x₁) = q (f x₁) then P x₁ else 0 : ℝ) = P x₁ := by
        simp
      rw [hval] at hsingle
      exact lt_of_lt_of_le (hPpos x₁) hsingle
    have hJ2pos : 0 < jointOf P f q (q x₁) (q (f x₂)) := by
      unfold jointOf
      have hsingle := Finset.single_le_sum
        (f := fun x => (if q x = q x₁ ∧ q (f x) = q (f x₂) then P x else 0 : ℝ))
        (fun x _ => by
          by_cases h : q x = q x₁ ∧ q (f x) = q (f x₂)
          · simp [h, hP.nonneg x]
          · simp [h])
        (Finset.mem_univ x₂)
      have hval :
          (if q x₂ = q x₁ ∧ q (f x₂) = q (f x₂) then P x₂ else 0 : ℝ) = P x₂ := by
        rw [hx₂]
        simp
      rw [hval] at hsingle
      exact lt_of_lt_of_le (hPpos x₂) hsingle
    have hne₂ : q (f x₁) ≠ q (f x₂) := hne
    have h1 : jointOf P f q (q x₁) (q (f x₁)) =
        ∑ b, jointOf P f q (q x₁) b := hchar (q x₁) (q (f x₁)) (ne_of_gt hJ1pos)
    have h2 : jointOf P f q (q x₁) (q (f x₂)) =
        ∑ b, jointOf P f q (q x₁) b := hchar (q x₁) (q (f x₂)) (ne_of_gt hJ2pos)
    have hle := v6_aux_two_terms_le_total (fun b => jointOf P f q (q x₁) b)
      (fun b => hJ.nonneg (q x₁) b) hne₂
    linarith
  · intro hc
    have hJchar : ∀ b₁ b₂, jointOf P f q b₁ b₂ ≠ 0 →
        jointOf P f q b₁ b₂ = ∑ b₂', jointOf P f q b₁ b₂' := by
      intro b₁ b₂ hb
      have hwit : ∃ x, q x = b₁ ∧ q (f x) = b₂ := by
        by_contra h
        have hzero : jointOf P f q b₁ b₂ = 0 := by
          unfold jointOf
          refine Finset.sum_eq_zero fun x _ => ?_
          have hx : ¬ (q x = b₁ ∧ q (f x) = b₂) := fun hc' => h ⟨x, hc'⟩
          simp [hx]
        exact hb hzero
      obtain ⟨x₀, hx₀₁, hx₀₂⟩ := hwit
      refine (Fintype.sum_eq_single b₂ ?_).symm
      intro b hbne
      by_contra hbnz
      have hwit' : ∃ x, q x = b₁ ∧ q (f x) = b := by
        by_contra h
        have hzero : jointOf P f q b₁ b = 0 := by
          unfold jointOf
          refine Finset.sum_eq_zero fun x _ => ?_
          have hx : ¬ (q x = b₁ ∧ q (f x) = b) := fun hc' => h ⟨x, hc'⟩
          simp [hx]
        exact hbnz hzero
      obtain ⟨x, hx₁, hx₂⟩ := hwit'
      have hfx : q (f x) = q (f x₀) := hc x x₀ (by rw [hx₁, hx₀₁])
      rw [hx₂, hx₀₂] at hfx
      exact hbne hfx
    exact (v6_1_ii_condEntropy_eq_zero_iff (jointOf P f q) hJ).mpr hJchar

/-! ## 4. V6.1③ 最小非同余反例（`Fin 3` 移位 + 2 格量化） -/

/-- `Fin 3` 上的移位动力学 `k ↦ k + 1 (mod 3)`。 -/
def f3 : Fin 3 → Fin 3 := fun k => ⟨(k.val + 1) % 3, Nat.mod_lt _ (by norm_num)⟩

/-- 2 格量化：`2 ↦ true`，`0, 1 ↦ false`。 -/
def q3 : Fin 3 → Bool := fun k => if k = 2 then true else false

/-- `Fin 3` 上的均匀分布。 -/
def unif3 : Fin 3 → ℝ := fun _ => 1 / 3

theorem v6_1_iii_unif3_isPMF : IsPMF unif3 where
  nonneg i := by norm_num [unif3]
  sum_eq_one := by
    simp [unif3, Finset.sum_const, Fintype.card_fin]

theorem v6_1_iii_unif3_pos : ∀ i, 0 < unif3 i := by
  intro i
  norm_num [unif3]

/-- **V6.1③（最小非同余反例）**：`Fin 3` 移位 + 2 格量化确实非同余：
`0` 与 `1` 同量化格，但一步之后 `1` 与 `2` 分居两格。 -/
theorem v6_1_iii_min_counterexample :
    ∃ x₁ x₂ : Fin 3, q3 x₁ = q3 x₂ ∧ q3 (f3 x₁) ≠ q3 (f3 x₂) := by
  refine ⟨0, 1, by decide, by decide⟩

/-- 上述反例的量化映射不是 `f`-同余。 -/
theorem v6_1_iii_not_congruence : ¬ IsFCongruence f3 q3 := by
  intro hc
  obtain ⟨x₁, x₂, hq, hne⟩ := v6_1_iii_min_counterexample
  exact hne (hc x₁ x₂ hq)

/-- 辅助计算：`Real.logb 2 (1/2) = -1`（bit 单位）。 -/
private theorem track6_logb_two_half : Real.logb 2 (1 / 2 : ℝ) = -1 := by
  have h : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
  rw [h, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]

/-- **V6.1③（精确值）**：该最小非同余反例的量化联合分布条件熵恰为 `2/3`：
量化格 `false` 的条件行退化为 `(1/2, 1/2)`（熵 1 bit，权重 `2/3`），
量化格 `true` 的条件行退化（熵 0，权重 `1/3`），故 `H = (2/3)·1 + (1/3)·0 = 2/3`。 -/
theorem v6_1_iii_condEntropy_exact :
    condEntropy (jointOf unif3 f3 q3) = 2 / 3 := by
  have hJ : IsJointPMF (jointOf unif3 f3 q3) :=
    v6_1_ii_jointOf_isJointPMF unif3 v6_1_iii_unif3_isPMF f3 q3
  -- 有限条件的逐点求值（`decide` 决定）
  have hq0 : q3 (0 : Fin 3) = false := by decide
  have hq1 : q3 (1 : Fin 3) = false := by decide
  have hq2 : q3 (2 : Fin 3) = true := by decide
  have hf0 : f3 0 = 1 := by decide
  have hf1 : f3 1 = 2 := by decide
  have hf2 : f3 2 = 0 := by decide
  -- 联合分布的四个格子
  have hFF : jointOf unif3 f3 q3 false false = 1 / 3 := by
    unfold jointOf
    rw [Fin.sum_univ_three]
    simp [unif3, hq0, hq1, hq2, hf0, hf1, hf2]
  have hFT : jointOf unif3 f3 q3 false true = 1 / 3 := by
    unfold jointOf
    rw [Fin.sum_univ_three]
    simp [unif3, hq0, hq1, hq2, hf0, hf1, hf2]
  have hTF : jointOf unif3 f3 q3 true false = 1 / 3 := by
    unfold jointOf
    rw [Fin.sum_univ_three]
    simp [unif3, hq0, hq1, hq2, hf0, hf1, hf2]
  have hTT : jointOf unif3 f3 q3 true true = 0 := by
    unfold jointOf
    rw [Fin.sum_univ_three]
    simp [hq0, hq1, hq2, hf0, hf1, hf2]
  -- 行和
  have hsumF : (∑ y : Bool, jointOf unif3 f3 q3 false y) = 2 / 3 := by
    rw [Fintype.sum_bool, hFF, hFT]
    norm_num
  have hsumT : (∑ y : Bool, jointOf unif3 f3 q3 true y) = 1 / 3 := by
    rw [Fintype.sum_bool, hTF, hTT]
    norm_num
  -- 条件行
  have hrowF :
      (fun y : Bool => jointOf unif3 f3 q3 false y /
        (∑ y', jointOf unif3 f3 q3 false y')) = fun _ => (1 / 2 : ℝ) := by
    funext y
    rw [hsumF]
    cases y with
    | false => rw [hFF]; norm_num
    | true => rw [hFT]; norm_num
  have hrowT :
      (fun y : Bool => jointOf unif3 f3 q3 true y /
        (∑ y', jointOf unif3 f3 q3 true y')) = fun y : Bool => if y then (0 : ℝ) else 1 := by
    funext y
    rw [hsumT]
    cases y with
    | false => rw [hTF]; norm_num
    | true => rw [hTT]; norm_num
  -- 条件行的熵
  have hHF : entropy (fun y : Bool => jointOf unif3 f3 q3 false y /
      (∑ y', jointOf unif3 f3 q3 false y')) = 1 := by
    rw [hrowF]
    unfold entropy
    rw [Fintype.sum_bool, track6_logb_two_half]
    ring
  have hHT : entropy (fun y : Bool => jointOf unif3 f3 q3 true y /
      (∑ y', jointOf unif3 f3 q3 true y')) = 0 := by
    rw [hrowT]
    unfold entropy
    rw [Fintype.sum_bool]
    simp [Real.logb, Real.log_zero]
  -- 逐行分解并代入
  rw [MathlibEnv.Entropy.condEntropy_eq_sum_mul_entropy hJ]
  rw [Fintype.sum_bool, hHF, hHT, hsumF, hsumT]
  norm_num

/-- **V6.1③（非空真）**：该最小反例的量化联合分布条件熵严格为正，
即确定性移位动力学在 2 格量化下确实涌现出严格正的伪随机性。 -/
theorem v6_1_iii_pos_condEntropy :
    0 < condEntropy (jointOf unif3 f3 q3) := by
  rw [v6_1_iii_condEntropy_exact]
  norm_num

/-! ## 5. V6.2 差异缺损的不可逆单调累积 -/

/-- 映射 `f` 的缺损差异对：被 `f` 合并的两个不同输入。 -/
def lostPairs {X Y : Type*} (f : X → Y) : Set (X × X) :=
  {p | p.1 ≠ p.2 ∧ f p.1 = f p.2}

/-- **V6.2①（不可逆单调累积）**：对任意确定性后续映射 `g : Y → Z`，
`lostPairs f ⊆ lostPairs (g ∘ f)`：一旦被合并，后续确定性计算无法恢复。 -/
theorem v6_2_i_lostPairs_mono {X Y Z : Type*} (f : X → Y) (g : Y → Z) :
    lostPairs f ⊆ lostPairs (fun x => g (f x)) := by
  rintro ⟨x, y⟩ ⟨hxy, hf⟩
  exact ⟨hxy, by show g (f x) = g (f y); rw [hf]⟩

/-- **V6.2②（零缺损 ⇔ 无损单射）**：`lostPairs f = ∅` 当且仅当 `f` 单射。 -/
theorem v6_2_ii_lostPairs_eq_empty_iff {X Y : Type*} (f : X → Y) :
    lostPairs f = ∅ ↔ Function.Injective f := by
  constructor
  · intro h x y hxy
    by_contra hne
    have hmem : (x, y) ∈ lostPairs f := ⟨hne, hxy⟩
    rw [h] at hmem
    exact hmem
  · intro hinj
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨x, y⟩ ⟨hne, hf⟩
    exact hne (hinj hf)

/-! ## 6. V6.3 编码伪影账：标准二进制汉明断崖 vs 格雷码保邻接 -/

/-- 4 位标准二进制编码：第 `i` 个分量是 `k` 的二进制第 `3 - i` 位（高位在前）。 -/
def bin4 (k : Fin 16) : Fin 4 → Bool :=
  fun i => Nat.testBit k.val (3 - i.val)

/-- 格雷码的数值层：`k ↦ k ^^^ (k >>> 1)`（仍在 `Fin 16` 内）。 -/
def grayShift (k : Fin 16) : Fin 16 :=
  ⟨k.val ^^^ (k.val >>> 1), by
    have hk : k.val < 2 ^ 4 := k.isLt
    exact Nat.xor_lt_two_pow hk (lt_of_le_of_lt (Nat.shiftRight_le k.val 1) hk)⟩

/-- 4 位格雷码：`gray4 k := bin4 (k ^^^ (k >>> 1))`。 -/
def gray4 (k : Fin 16) : Fin 4 → Bool :=
  bin4 (grayShift k)

/-- 汉明距离：两个 4 位码字逐位比较，不同则记 1。

注意：本文件局部定义与 Mathlib 根命名空间 `hammingDist`（`InformationTheory/Hamming.lean`）
**同名遮蔽**；下游若同时 open 两边会产生 Ambiguous，请使用全限定名
（`MathlibEnv.V3.Track6.hammingDist`）。 -/
def hammingDist (a b : Fin 4 → Bool) : ℕ :=
  ∑ i, if a i = b i then 0 else 1

/-- **V6.3①（自然序相邻）**：`7` 与 `8` 在自然序上距离为 `1`。 -/
theorem v6_3_i_natural_gap : (8 : ℕ) - 7 = 1 := by
  norm_num

/-- **V6.3①（标准二进制汉明断崖）**：`7` 与 `8` 在自然序上相邻（距离 1，见
`v6_3_i_natural_gap`），但在标准 4 位二进制编码下两个码字的汉明距离高达 4 ——
这是编码选择制造的人为断崖伪影。 -/
theorem v6_3_i_bin4_hamming_cliff : hammingDist (bin4 7) (bin4 8) = 4 := by
  decide

/-- 格雷码的数值层是单射（16 个码字互不相同）。 -/
theorem v6_3_ii_grayShift_injective : Function.Injective grayShift := by
  decide

/-- **V6.3②（格雷码双射，单射形式）**：`gray4` 为单射。 -/
theorem v6_3_ii_gray4_injective : Function.Injective gray4 := by
  decide

/-- 4 位格雷码是双射（16 个 4 位码字恰好一一覆盖全部 16 种 4 位串）。 -/
theorem v6_3_ii_gray4_bijective : Function.Bijective gray4 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨v6_3_ii_gray4_injective, ?_⟩
  rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  norm_num

/-- **V6.3②（格雷码保邻接）**：对所有 `k < 15`，自然序相邻码字 `gray4 k` 与
`gray4 (k+1)` 的汉明距离恒为 1 —— 换编码即消除断崖伪影。 -/
theorem v6_3_ii_gray4_adjacent :
    ∀ k : Fin 15, hammingDist (gray4 k.castSucc) (gray4 (Fin.succ k)) = 1 := by
  decide

end
end MathlibEnv.V3.Track6
