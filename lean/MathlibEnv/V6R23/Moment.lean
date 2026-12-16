/-
# MathlibEnv.V6R23.Moment

P0-A 联合读出（PLAN §A.2 第一、三、四步的分析与矩部分）。

本文件负责：
* 均匀期望 `E` 及其线性性/单调性；
* 影响度恒等式给出 `I = ∑_j E s_j = ∑_i E w_i = ∑_{j,S} |S| fhat_j(S)^2`（`I_eq_degree`）；
* 谱矩恒等式 `V = ∑_{j,S} (|S|−2)^2 fhat_j(S)^2`（`V_eq_spectral`）；
* 长边代价与二阶矩上界 `V ≤ 2703 + 751 u`（`V_le`）；
* 度数分配 `I ≤ 510 + L`、Cauchy–Schwarz `L^2 ≤ H V`；
* 反设 `H ≤ 5/16` 的算术矛盾，得到 `highEnergy_gt : 5/16 < H`。

依赖：`MathlibEnv.V6R23.Packing`、`MathlibEnv.V6R22.ReadoutJoint`。
主声明：`MathlibEnv.V6R23.Moment.highEnergy_gt`。
-/
import MathlibEnv.V6R23.Packing

set_option linter.unusedSectionVars false

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R23

namespace Moment

open MathlibEnv.V6R22
open MathlibEnv.V6R22.ReadoutJoint
open MathlibEnv.V6R23.Packing

/-! ## 1. 期望与符号坐标函数 -/

/-- 对均匀输入 `x : Fin 187 → Bool` 的期望（ℚ 值）。 -/
noncomputable def E (F : (Fin 187 → Bool) → ℚ) : ℚ :=
  ((2 : ℚ) ^ 187)⁻¹ * ∑ x : Fin 187 → Bool, F x

/-- 第 `j` 个符号坐标函数 `φ_j(x) = sgn(jointBit Φ j x)`。 -/
def phi (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) (j : Fin 255) :
    (Fin 187 → Bool) → ℚ :=
  fun x => sgn (jointBit Φ j x)

lemma phi_eq (Φ) (j) : phi Φ j = fun x => sgn (jointBit Φ j x) := rfl

lemma phi_sq (Φ) (j) (x) : phi Φ j x ^ 2 = 1 := by
  unfold phi
  cases jointBit Φ j x <;> norm_num [sgn]

lemma sum_one_cube_187 : (∑ _x : Fin 187 → Bool, (1 : ℚ)) = (2 : ℚ) ^ 187 := by
  rw [Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card (Fin 187 → Bool) = 2 ^ 187 := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hcard, nsmul_eq_mul, mul_one]
  push_cast
  norm_num

lemma E_add (F G : (Fin 187 → Bool) → ℚ) :
    E (fun x => F x + G x) = E F + E G := by
  simp only [E, Finset.sum_add_distrib]
  ring

lemma E_sub (F G : (Fin 187 → Bool) → ℚ) :
    E (fun x => F x - G x) = E F - E G := by
  simp only [E, Finset.sum_sub_distrib]
  ring

lemma E_mul_left (c : ℚ) (F : (Fin 187 → Bool) → ℚ) :
    E (fun x => c * F x) = c * E F := by
  simp only [E, ← Finset.mul_sum]
  ring

lemma E_const (c : ℚ) : E (fun _ : Fin 187 → Bool => c) = c := by
  unfold E
  rw [Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card (Fin 187 → Bool) = 2 ^ 187 := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hcard, nsmul_eq_mul]
  have hcast : ((2 ^ 187 : ℕ) : ℚ) = 2 ^ 187 := by norm_num
  rw [hcast, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

lemma E_sum {ι : Type*} [Fintype ι] (F : ι → (Fin 187 → Bool) → ℚ) :
    E (fun x => ∑ i, F i x) = ∑ i, E (F i) := by
  unfold E
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

lemma E_le {F G : (Fin 187 → Bool) → ℚ} (h : ∀ x, F x ≤ G x) : E F ≤ E G := by
  unfold E
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun x _ => h x

lemma E_nonneg {F : (Fin 187 → Bool) → ℚ} (h : ∀ x, 0 ≤ F x) : 0 ≤ E F := by
  unfold E
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => h x)

/-! ## 2. 短边计数与影响度：`E s_j = ∑_S |S| fhat_j(S)^2` -/

/-- 指示函数求和，把 `E s_j` 写成翻转概率。 -/
lemma s_eq_indicator (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (j : Fin 255) (x : Fin 187 → Bool) :
    (s Φ x j : ℚ)
      = ∑ i : Fin 187,
          if jointBit Φ j x = jointBit Φ j (ReadoutJoint.flip i x) then (0 : ℚ) else 1 := by
  have h := sum_indicator_eq_card_gen (fun i : Fin 187 => j ∈ adj Φ x i)
  rw [s]
  change ((Finset.univ.filter (fun i : Fin 187 => j ∈ adj Φ x i)).card : ℚ) = _
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hh : jointBit Φ j x = jointBit Φ j (ReadoutJoint.flip i x)
  · have hnot : ¬ (j ∈ adj Φ x i) := by rw [mem_adj]; exact fun h => h hh
    rw [if_neg hnot, if_pos hh]
  · have hyes : j ∈ adj Φ x i := by rw [mem_adj]; exact hh
    rw [if_pos hyes, if_neg hh]

/-- `E s_j = ∑_i Inf_i(φ_j) = ∑_S |S| fhat_j(S)^2`。 -/
lemma E_s_eq_degree (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (j : Fin 255) :
    E (fun x => (s Φ x j : ℚ))
      = ∑ S : Finset (Fin 187), (S.card : ℚ) * fhat (phi Φ j) S ^ 2 := by
  have hE : E (fun x => (s Φ x j : ℚ)) = ∑ i : Fin 187, infAt (phi Φ j) i := by
    unfold E
    simp_rw [s_eq_indicator Φ j]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    exact (infAt_sgn_eq (fun x => jointBit Φ j x) i).symm
  rw [hE]
  simp_rw [infAt_eq_sum_fhat]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-! ## 3. 差分函数 `h_j` 与 `E s_j^2` 的谱恒等式 -/

/-- `h_j(x) = ∑_i (φ_j(x) − φ_j(x^i)) / 2 = φ_j(x) s_j(x)`。 -/
noncomputable def hfun (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (j : Fin 255) : (Fin 187 → Bool) → ℚ :=
  fun x => ∑ i : Fin 187, (phi Φ j x - phi Φ j (ReadoutJoint.flip i x)) / 2

lemma diff_eq_sgn_mul_indicator (f : (Fin 187 → Bool) → Bool) (i : Fin 187)
    (x : Fin 187 → Bool) :
    (sgn (f x) - sgn (f (ReadoutJoint.flip i x))) / 2
      = sgn (f x) * (if f x = f (ReadoutJoint.flip i x) then (0 : ℚ) else 1) := by
  by_cases h : f x = f (ReadoutJoint.flip i x)
  · rw [if_pos h, mul_zero, h, sub_self, zero_div]
  · have hflip : f (ReadoutJoint.flip i x) = !(f x) := by
      cases hx : f x <;> cases hy : f (ReadoutJoint.flip i x) <;> simp_all
    rw [if_neg h, mul_one, hflip, sgn_not]
    ring

lemma hfun_eq (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (j : Fin 255) (x : Fin 187 → Bool) :
    hfun Φ j x = phi Φ j x * (s Φ x j : ℚ) := by
  have h1 := s_eq_indicator Φ j x
  calc hfun Φ j x
      = ∑ i : Fin 187, phi Φ j x *
          (if jointBit Φ j x = jointBit Φ j (ReadoutJoint.flip i x) then (0 : ℚ) else 1) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact diff_eq_sgn_mul_indicator (fun x => jointBit Φ j x) i x
    _ = phi Φ j x * ∑ i : Fin 187,
          (if jointBit Φ j x = jointBit Φ j (ReadoutJoint.flip i x) then (0 : ℚ) else 1) := by
        rw [Finset.mul_sum]
    _ = phi Φ j x * (s Φ x j : ℚ) := by rw [← h1]

lemma hfun_sq (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (j : Fin 255) (x : Fin 187 → Bool) :
    (hfun Φ j x) ^ 2 = (s Φ x j : ℚ) ^ 2 := by
  rw [hfun_eq]
  calc (phi Φ j x * (s Φ x j : ℚ)) ^ 2
      = phi Φ j x ^ 2 * (s Φ x j : ℚ) ^ 2 := by ring
    _ = (s Φ x j : ℚ) ^ 2 := by rw [phi_sq, one_mul]

lemma fhat_sum {ι : Type*} [Fintype ι]
    (d : ι → (Fin 187 → Bool) → ℚ) (S : Finset (Fin 187)) :
    fhat (fun x => ∑ i, d i x) S = ∑ i, fhat (d i) S := by
  unfold fhat
  rw [Finset.mul_sum]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma fhat_hfun (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (j : Fin 255) (S : Finset (Fin 187)) :
    fhat (hfun Φ j) S = (S.card : ℚ) * fhat (phi Φ j) S := by
  have hh : hfun Φ j = fun x => ∑ i : Fin 187,
      (phi Φ j x - phi Φ j (ReadoutJoint.flip i x)) / 2 := rfl
  rw [hh, fhat_sum]
  simp_rw [fhat_half_sub]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

lemma sum_fhat_sq_one (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (j : Fin 255) :
    (∑ S : Finset (Fin 187), fhat (phi Φ j) S ^ 2) = 1 := by
  rw [parseval_self]
  have h : (∑ x : Fin 187 → Bool, phi Φ j x ^ 2) = (2 : ℚ) ^ 187 := by
    simp_rw [phi_sq]
    exact sum_one_cube_187
  rw [h, inv_mul_cancel₀ (by positivity)]

/-- `E s_j^2 = ∑_S |S|^2 fhat_j(S)^2`。 -/
lemma E_s_sq (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (j : Fin 255) :
    E (fun x => (s Φ x j : ℚ) ^ 2)
      = ∑ S : Finset (Fin 187), ((S.card : ℚ) ^ 2) * fhat (phi Φ j) S ^ 2 := by
  have hE : E (fun x => (hfun Φ j x) ^ 2)
      = ∑ S : Finset (Fin 187), fhat (hfun Φ j) S ^ 2 := by
    unfold E
    rw [← parseval_self (hfun Φ j)]
  have hEq : (fun x : Fin 187 → Bool => (s Φ x j : ℚ) ^ 2)
      = fun x => (hfun Φ j x) ^ 2 := by
    funext x
    exact (hfun_sq Φ j x).symm
  rw [hEq, hE]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fhat_hfun]
  ring

/-! ## 4. 全局量 `I, V, H, u, B, L` -/

/-- 总高阶能量 `H`。 -/
noncomputable def H (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) : ℚ :=
  ∑ j : Fin 255, highEnergy (phi Φ j)

/-- 总度数 `I = ∑_j E s_j`。 -/
noncomputable def I (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) : ℚ :=
  ∑ j : Fin 255, E (fun x => (s Φ x j : ℚ))

/-- 超额 `u = I − 561`。 -/
noncomputable def u (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) : ℚ :=
  I Φ - 561

/-- 二阶矩 `V = ∑_j E (s_j − 2)^2`。 -/
noncomputable def V (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) : ℚ :=
  ∑ j : Fin 255, E (fun x => ((s Φ x j : ℚ) - 2) ^ 2)

/-- 长边总贡献 `B = ∑_j E b_j`。 -/
noncomputable def B (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) : ℚ :=
  ∑ j : Fin 255, E (fun x => (b Φ x j : ℚ))

/-- 高阶度数下界 `L = ∑_{j, |S|≥3} (|S|−2) fhat_j(S)^2`。 -/
noncomputable def L (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) : ℚ :=
  ∑ j : Fin 255, ∑ S : Finset (Fin 187),
    if 3 ≤ S.card then ((S.card : ℚ) - 2) * fhat (phi Φ j) S ^ 2 else 0

/-! ## 5. `I` 的两种表示与上界 -/

lemma I_eq_degree (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) :
    I Φ = ∑ j : Fin 255, ∑ S : Finset (Fin 187),
      (S.card : ℚ) * fhat (phi Φ j) S ^ 2 := by
  unfold I
  exact Finset.sum_congr rfl fun j _ => E_s_eq_degree Φ j

lemma I_eq_sum_w (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) :
    I Φ = ∑ i : Fin 187, E (fun x => (w Φ x i : ℚ)) := by
  unfold I
  rw [← E_sum, ← E_sum]
  congr 1
  funext x
  exact sum_s_eq_sum_w Φ x

/-- 基本下界 `I ≥ 3·187 = 561`。 -/
lemma I_ge_561 (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) : 561 ≤ I Φ := by
  rw [I_eq_sum_w]
  have h : ∀ i : Fin 187, (3 : ℚ) ≤ E (fun x => (w Φ x i : ℚ)) := by
    intro i
    have hw : ∀ x : Fin 187 → Bool, (3 : ℚ) ≤ (w Φ x i : ℚ) := by
      intro x
      have h3 := jointBit_hdist Φ i x
      exact_mod_cast h3
    calc (3 : ℚ) = E (fun _ : Fin 187 → Bool => (3 : ℚ)) := (E_const 3).symm
      _ ≤ E (fun x => (w Φ x i : ℚ)) := E_le hw
  calc (561 : ℚ) = ∑ _i : Fin 187, (3 : ℚ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
    _ ≤ ∑ i : Fin 187, E (fun x => (w Φ x i : ℚ)) := Finset.sum_le_sum fun i _ => h i

/-- 能量分配 `I ≤ 510 + 185 H`。 -/
lemma I_le (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) :
    I Φ ≤ 510 + 185 * H Φ := by
  rw [I_eq_degree]
  have h1 : ∀ j : Fin 255,
      (∑ S : Finset (Fin 187), (S.card : ℚ) * fhat (phi Φ j) S ^ 2)
        ≤ 2 * lowEnergy (phi Φ j) + 187 * highEnergy (phi Φ j) := fun j =>
    sum_degree_mul_le (phi Φ j)
  have hlow : (∑ j : Fin 255, lowEnergy (phi Φ j)) = 255 - H Φ := by
    have htot : (∑ j : Fin 255, (lowEnergy (phi Φ j) + highEnergy (phi Φ j))) = 255 := by
      have hone : ∀ j : Fin 255, lowEnergy (phi Φ j) + highEnergy (phi Φ j) = 1 :=
        fun j => lowEnergy_add_highEnergy (phi Φ j) (fun x => phi_sq Φ j x)
      simp_rw [hone]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [Finset.sum_add_distrib] at htot
    unfold H
    linarith
  calc (∑ j : Fin 255, ∑ S : Finset (Fin 187), (S.card : ℚ) * fhat (phi Φ j) S ^ 2)
      ≤ ∑ j : Fin 255, (2 * lowEnergy (phi Φ j) + 187 * highEnergy (phi Φ j)) :=
        Finset.sum_le_sum fun j _ => h1 j
    _ = 2 * (∑ j : Fin 255, lowEnergy (phi Φ j)) + 187 * H Φ := by
        unfold H
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 510 + 185 * H Φ := by
        rw [hlow]
        ring

/-! ## 6. 长边代价 `B ≤ 4u` 与二阶矩 `V ≤ 2703 + 751u` -/

lemma B_eq_sum_long (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) :
    B Φ = ∑ i : Fin 187,
      E (fun x => if 4 ≤ w Φ x i then (w Φ x i : ℚ) else 0) := by
  unfold B
  rw [← E_sum, ← E_sum]
  congr 1
  funext x
  exact sum_b_eq_sum_w_long Φ x

lemma B_le (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) : B Φ ≤ 4 * u Φ := by
  rw [B_eq_sum_long, u, I_eq_sum_w]
  have hpoint : ∀ i : Fin 187,
      E (fun x => if 4 ≤ w Φ x i then (w Φ x i : ℚ) else 0)
        ≤ E (fun x => 4 * ((w Φ x i : ℚ) - 3)) :=
    fun i => E_le (fun x => long_weight_le Φ x i)
  have hE4 : ∀ i : Fin 187,
      E (fun x => 4 * ((w Φ x i : ℚ) - 3))
        = 4 * (E (fun x => (w Φ x i : ℚ)) - 3) := by
    intro i
    rw [E_mul_left, E_sub, E_const]
  calc (∑ i : Fin 187, E (fun x => if 4 ≤ w Φ x i then (w Φ x i : ℚ) else 0))
      ≤ ∑ i : Fin 187, E (fun x => 4 * ((w Φ x i : ℚ) - 3)) :=
        Finset.sum_le_sum fun i _ => hpoint i
    _ = 4 * ((∑ i : Fin 187, E (fun x => (w Φ x i : ℚ))) - 3 * 187) := by
        simp_rw [hE4]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        norm_num
    _ = 4 * ((∑ i : Fin 187, E (fun x => (w Φ x i : ℚ))) - 561) := by norm_num

/-- 二阶矩上界 `V ≤ 2703 + 751 u`。 -/
lemma V_le (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) :
    V Φ ≤ 2703 + 751 * u Φ := by
  have hV : V Φ ≤ 3 * I Φ + 187 * B Φ + 1020 := by
    unfold V
    have hpoint : ∀ j : Fin 255,
        E (fun x => ((s Φ x j : ℚ) - 2) ^ 2)
          ≤ 3 * E (fun x => (s Φ x j : ℚ))
            + 187 * E (fun x => (b Φ x j : ℚ)) + 4 := by
      intro j
      calc E (fun x => ((s Φ x j : ℚ) - 2) ^ 2)
          ≤ E (fun x => 3 * (s Φ x j : ℚ) + 187 * (b Φ x j : ℚ) + 4) :=
            E_le (fun x => s_sub_sq_le Φ x j)
        _ = 3 * E (fun x => (s Φ x j : ℚ))
              + 187 * E (fun x => (b Φ x j : ℚ)) + 4 := by
            rw [E_add, E_add, E_mul_left, E_mul_left, E_const]
    calc V Φ = ∑ j : Fin 255, E (fun x => ((s Φ x j : ℚ) - 2) ^ 2) := rfl
      _ ≤ ∑ j : Fin 255,
            (3 * E (fun x => (s Φ x j : ℚ))
              + 187 * E (fun x => (b Φ x j : ℚ)) + 4) :=
          Finset.sum_le_sum fun j _ => hpoint j
      _ = 3 * I Φ + 187 * B Φ + 1020 := by
          unfold I B
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum]
          have h4 : (∑ _j : Fin 255, (4 : ℚ)) = 1020 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            norm_num
          rw [h4]
  have hB := B_le Φ
  have hIu : I Φ = 561 + u Φ := by unfold u; ring
  linarith [hV, hB, hIu]

/-! ## 7. 谱矩恒等式 `V = ∑ (|S|−2)^2 fhat^2` -/

lemma V_eq_spectral (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) :
    V Φ = ∑ j : Fin 255, ∑ S : Finset (Fin 187),
      ((S.card : ℚ) - 2) ^ 2 * fhat (phi Φ j) S ^ 2 := by
  unfold V
  refine Finset.sum_congr rfl fun j _ => ?_
  have hlin : E (fun x => ((s Φ x j : ℚ) - 2) ^ 2)
      = E (fun x => (s Φ x j : ℚ) ^ 2) - 4 * E (fun x => (s Φ x j : ℚ)) + 4 := by
    have hfun : (fun x : Fin 187 → Bool => ((s Φ x j : ℚ) - 2) ^ 2)
        = fun x => (s Φ x j : ℚ) ^ 2 - 4 * (s Φ x j : ℚ) + 4 := by
      funext x; ring
    rw [hfun, E_add, E_sub, E_mul_left, E_const]
  rw [hlin, E_s_sq, E_s_eq_degree]
  have hsum4 : (4 : ℚ) = 4 * (∑ S : Finset (Fin 187), fhat (phi Φ j) S ^ 2) := by
    rw [sum_fhat_sq_one, mul_one]
  nth_rewrite 2 [hsum4]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  ring

/-! ## 8. `I − 510 ≤ L` 与 Cauchy–Schwarz `L^2 ≤ H V` -/

lemma I_le_510_add_L (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) :
    I Φ ≤ 510 + L Φ := by
  rw [I_eq_degree]
  unfold L
  have hpoint : ∀ j : Fin 255,
      (∑ S : Finset (Fin 187), (S.card : ℚ) * fhat (phi Φ j) S ^ 2)
        ≤ 2 + ∑ S : Finset (Fin 187),
            (if 3 ≤ S.card then ((S.card : ℚ) - 2) * fhat (phi Φ j) S ^ 2 else 0) := by
    intro j
    have hS : ∀ S : Finset (Fin 187),
        (S.card : ℚ) * fhat (phi Φ j) S ^ 2
          ≤ 2 * (if S.card ≤ 2 then fhat (phi Φ j) S ^ 2 else 0)
              + (if 3 ≤ S.card then ((S.card : ℚ) - 2) * fhat (phi Φ j) S ^ 2 else 0)
              + 2 * (if 3 ≤ S.card then fhat (phi Φ j) S ^ 2 else 0) := by
      intro S
      have hsq : 0 ≤ fhat (phi Φ j) S ^ 2 := sq_nonneg _
      by_cases h : S.card ≤ 2
      · have h3 : ¬ 3 ≤ S.card := by omega
        rw [if_pos h, if_neg h3, if_neg h3]
        have hc : (S.card : ℚ) ≤ 2 := by exact_mod_cast h
        nlinarith
      · have h3 : 3 ≤ S.card := by omega
        rw [if_neg h, if_pos h3, if_pos h3]
        apply le_of_eq
        ring
    have hA : (∑ S : Finset (Fin 187),
          2 * (if S.card ≤ 2 then fhat (phi Φ j) S ^ 2 else 0)) = 2 * lowEnergy (phi Φ j) := by
      rw [← Finset.mul_sum]
      simp only [lowEnergy]
    have hC : (∑ S : Finset (Fin 187),
          2 * (if 3 ≤ S.card then fhat (phi Φ j) S ^ 2 else 0)) = 2 * highEnergy (phi Φ j) := by
      rw [← Finset.mul_sum]
      simp only [highEnergy]
    calc (∑ S : Finset (Fin 187), (S.card : ℚ) * fhat (phi Φ j) S ^ 2)
        ≤ ∑ S : Finset (Fin 187),
            (2 * (if S.card ≤ 2 then fhat (phi Φ j) S ^ 2 else 0)
              + (if 3 ≤ S.card then ((S.card : ℚ) - 2) * fhat (phi Φ j) S ^ 2 else 0)
              + 2 * (if 3 ≤ S.card then fhat (phi Φ j) S ^ 2 else 0)) :=
          Finset.sum_le_sum fun S _ => hS S
      _ = 2 * lowEnergy (phi Φ j)
              + (∑ S : Finset (Fin 187),
                  (if 3 ≤ S.card then ((S.card : ℚ) - 2) * fhat (phi Φ j) S ^ 2 else 0))
              + 2 * highEnergy (phi Φ j) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hA, hC]
      _ = 2 + ∑ S : Finset (Fin 187),
              (if 3 ≤ S.card then ((S.card : ℚ) - 2) * fhat (phi Φ j) S ^ 2 else 0) := by
          have hsum := lowEnergy_add_highEnergy (phi Φ j) (fun x => phi_sq Φ j x)
          linarith
  calc (∑ j : Fin 255, ∑ S : Finset (Fin 187), (S.card : ℚ) * fhat (phi Φ j) S ^ 2)
      ≤ ∑ j : Fin 255, (2 + ∑ S : Finset (Fin 187),
          (if 3 ≤ S.card then ((S.card : ℚ) - 2) * fhat (phi Φ j) S ^ 2 else 0)) :=
        Finset.sum_le_sum fun j _ => hpoint j
    _ = 510 + L Φ := by
        rw [Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num

lemma H_nonneg (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) : 0 ≤ H Φ := by
  unfold H highEnergy
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun S _ => ?_
  by_cases h : 3 ≤ S.card <;> simp [h, sq_nonneg]

lemma V_nonneg (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) : 0 ≤ V Φ := by
  unfold V
  refine Finset.sum_nonneg fun j _ => E_nonneg fun x => sq_nonneg _

lemma L_nonneg (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) : 0 ≤ L Φ := by
  unfold L
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun S _ => ?_
  by_cases h : 3 ≤ S.card
  · rw [if_pos h]
    have hc : (0 : ℚ) ≤ (S.card : ℚ) - 2 := by
      have h3 : (3 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast h
      linarith
    exact mul_nonneg hc (sq_nonneg _)
  · rw [if_neg h]

/-- 有限和 Cauchy–Schwarz 的平方形式：`L^2 ≤ H V`。 -/
lemma L_sq_le_HV (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) :
    L Φ ^ 2 ≤ H Φ * V Φ := by
  let A : Fin 255 → Finset (Fin 187) → ℚ := fun j S =>
    if 3 ≤ S.card then ((S.card : ℚ) - 2) * fhat (phi Φ j) S else 0
  let Bf : Fin 255 → Finset (Fin 187) → ℚ := fun j S =>
    if 3 ≤ S.card then fhat (phi Φ j) S else 0
  have hL : L Φ = ∑ p : Fin 255 × Finset (Fin 187), A p.1 p.2 * Bf p.1 p.2 := by
    unfold L
    rw [Fintype.sum_prod_type' (fun j S => A j S * Bf j S)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun S _ => ?_
    dsimp only [A, Bf]
    by_cases h : 3 ≤ S.card
    · simp only [if_pos h]; ring
    · simp [h]
  have hA : (∑ p : Fin 255 × Finset (Fin 187), (A p.1 p.2) ^ 2) ≤ V Φ := by
    rw [V_eq_spectral, Fintype.sum_prod_type' (fun j S => (A j S) ^ 2)]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun S _ => ?_
    dsimp only [A]
    by_cases h : 3 ≤ S.card
    · rw [if_pos h]
      apply le_of_eq
      ring
    · rw [if_neg h]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hB : (∑ p : Fin 255 × Finset (Fin 187), (Bf p.1 p.2) ^ 2) = H Φ := by
    rw [Fintype.sum_prod_type' (fun j S => (Bf j S) ^ 2)]
    unfold H highEnergy
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun S _ => ?_
    dsimp only [Bf]
    by_cases h : 3 ≤ S.card
    · simp only [if_pos h]
    · simp [h]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin 255 × Finset (Fin 187)))
    (fun p => A p.1 p.2) (fun p => Bf p.1 p.2)
  have hLsum : (∑ i ∈ (Finset.univ : Finset (Fin 255 × Finset (Fin 187))),
      A i.1 i.2 * Bf i.1 i.2) = L Φ := by
    rw [hL]
  have hAsum : (∑ i ∈ (Finset.univ : Finset (Fin 255 × Finset (Fin 187))),
      (A i.1 i.2) ^ 2) = ∑ p : Fin 255 × Finset (Fin 187), (A p.1 p.2) ^ 2 := by simp
  have hBsum : (∑ i ∈ (Finset.univ : Finset (Fin 255 × Finset (Fin 187))),
      (Bf i.1 i.2) ^ 2) = H Φ := by
    rw [← hB]
  rw [hLsum, hAsum, hBsum] at hcs
  calc L Φ ^ 2 ≤ V Φ * H Φ :=
        le_trans hcs (mul_le_mul_of_nonneg_right hA (H_nonneg Φ))
    _ = H Φ * V Φ := by ring

/-! ## 9. 反设 `H ≤ 5/16` 的算术矛盾 -/

/-- 主分析结论：`H > 5/16`。 -/
theorem highEnergy_gt (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) :
    (5 : ℚ) / 16 < H Φ := by
  by_contra hnot
  have hHle : H Φ ≤ 5 / 16 := le_of_not_gt hnot
  have hD1 : 51 ≤ I Φ - 510 := by
    have := I_ge_561 Φ
    linarith
  have hD2 : I Φ - 510 ≤ L Φ := by
    have := I_le_510_add_L Φ
    linarith
  have hu0 : 0 ≤ u Φ := by
    unfold u
    have := I_ge_561 Φ
    linarith
  have hu_le : u Φ ≤ 109 / 16 := by
    unfold u
    have := I_le Φ
    nlinarith [hHle]
  have hVle : V Φ ≤ 2703 + 751 * (109 / 16) := by
    have hV := V_le Φ
    nlinarith [hu_le]
  have hHV : H Φ * V Φ ≤ 625535 / 256 := by
    have h1 : H Φ * V Φ ≤ (5 / 16) * V Φ :=
      mul_le_mul_of_nonneg_right hHle (V_nonneg Φ)
    have h2 : (5 / 16) * V Φ ≤ (5 / 16) * (2703 + 751 * (109 / 16)) :=
      mul_le_mul_of_nonneg_left hVle (by norm_num)
    have h3 : ((5 : ℚ) / 16) * (2703 + 751 * (109 / 16)) = 625535 / 256 := by norm_num
    calc H Φ * V Φ ≤ (5 / 16) * V Φ := h1
      _ ≤ (5 / 16) * (2703 + 751 * (109 / 16)) := h2
      _ = 625535 / 256 := h3
  have hLsq := L_sq_le_HV Φ
  have hDnn : 0 ≤ I Φ - 510 := by linarith
  have hLnn := L_nonneg Φ
  have hDsq1 : 2601 ≤ (I Φ - 510) ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 51) hD1 2
    norm_num at h
    exact h
  have hDsq2 : (I Φ - 510) ^ 2 ≤ L Φ ^ 2 := pow_le_pow_left₀ hDnn hD2 2
  have hlt : (625535 / 256 : ℚ) < 2601 := by norm_num
  linarith [hDsq1, hDsq2, hLsq, hHV, hlt]

end Moment

end MathlibEnv.V6R23
