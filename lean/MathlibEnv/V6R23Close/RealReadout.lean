import MathlibEnv.V6R23.ReadoutBridge
import MathlibEnv.V6R23Close.PathWeights

set_option linter.unusedSectionVars false
set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 2000000

open Finset
open scoped BigOperators
open MathlibEnv.V6R22
open MathlibEnv.V6R22.ReadoutJoint
open MathlibEnv.V6R23
open MathlibEnv.V6R23.ReadoutBridge

/-!
# MathlibEnv.V6R23Close.RealReadout

把 R23 `ReadoutBridge` 的**有理系数**读出桥升级为**实系数**读出桥，
并接到附件 `PathWeights` 的真实输入路径。

固定对象仍是 R22 原队列机（相位 `j = 0..14`；相位 `j` 下的变量是 187 个队列
符号位加 `j` 个前缀符号位，总次数 `≤ d`，`d ≥ 1`）。本文件给出：

* 实读头类 `ReadheadR`、实取值 `evalFamilyR`、实读头族 `FamilyReadheadR`、
  实滞后得分 `scoreLagR`、实相位得分 `phaseScoreR`；
* 有理 → 实一致性（`phaseScoreR_of_rat`、`scoreLagR_of_rat`、`scoreLagR_cast`）；
* `phaseScoreR_le_phaseSup`：**任意实系数**读头在固定相位、固定滞后上的得分不超过
  有理版的显式相位上确界 `phaseSup`（显式 ε 逼近：逐坐标有理化 + Lipschitz 稳定性）；
* `scoreLagR_eq_layers` 与 `real_bridge_sum_eq_JdPhi`：全局上界对任意合法实读头族成立，
  有理达到者经典型嵌入达到上界，故实系数上确界恰为 `JdPhi` 的实数像；
* `wordScore_evalFamilyR` 与 `path_sup_sum_eq_JdPhi`：同一结论直接用
  `PathWeights.wordScore` 陈述（真实输入路径 `i.val = 269 - m`）。

不修改任何冻结文件。
-/

namespace MathlibEnv.V6R23Close

namespace RealReadout

/-! ## 0. 预备事实 -/

lemma sum_const_univ_real {α : Type*} [Fintype α] (c : ℝ) :
    (∑ _a : α, c) = (Fintype.card α : ℝ) * c := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma card_finset_cast (n : ℕ) : ((Fintype.card (Finset (Fin n)) : ℕ) : ℝ) = (2 : ℝ) ^ n := by
  rw [Fintype.card_finset, Fintype.card_fin]
  push_cast
  norm_num

lemma sum_cube_const_real {N : ℕ} (c : ℝ) :
    (∑ _x : Fin N → Bool, c) = (2 : ℝ) ^ N * c := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun]
  simp only [Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Walsh 特征的实数绝对值恒为 1。 -/
lemma char_abs_cast {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    |((char S x : ℚ) : ℝ)| = 1 := by
  have hsq : ((char S x : ℚ) : ℝ) ^ 2 = 1 := by
    rw [← Rat.cast_pow, JointCode.char_sq]
    norm_num
  have h2 : |((char S x : ℚ) : ℝ)| ^ 2 = 1 := by rw [sq_abs, hsq]
  rcases sq_eq_one_iff.mp h2 with h | h <;> linarith [abs_nonneg ((char S x : ℚ) : ℝ)]

/-- `Profile.g` 的实数绝对值不超过 1。 -/
lemma abs_g_cast_le_one (m : ℕ) (q : Q) :
    |((Profile.g m q : ℚ) : ℝ)| ≤ 1 := by
  have hq : |Profile.g m q| ≤ 1 := by
    rcases eq_or_ne m 0 with h0 | h0
    · subst h0; simp [Profile.g]
    · rw [Profile.g, dite_eq_right h0]
      by_cases hj : m ≤ q.2.1.val
      · rw [dite_eq_left hj]
        split_ifs <;> norm_num
      · rw [dite_eq_right hj]
        rw [Profile.gQueue]
        split_ifs with hs
        · norm_num
        · have hs1 : |signCoord (decode (q.1 ⟨(m - q.2.1.val - 1) / 15, by omega⟩))
              ⟨14 - (m - q.2.1.val - 1) % 15, by omega⟩| = 1 := by
            unfold signCoord
            split_ifs <;> norm_num
          rw [abs_mul, hs1]
          norm_num
  exact_mod_cast hq

lemma factor_out_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ℝ) (F : ι → κ → ℝ) :
    (∑ i, ∑ k, c * F i k) = c * ∑ i, ∑ k, F i k := by
  simp only [Finset.mul_sum]

/-- 双层求和中的常数项提取。 -/
lemma sum_add_const {n m : ℕ} (f : Finset (Fin n) → Finset (Fin m) → ℝ) (c : ℝ) :
    (∑ S : Finset (Fin n), ∑ T : Finset (Fin m), (f S T + c))
      = (∑ S : Finset (Fin n), ∑ T : Finset (Fin m), f S T)
        + (2 : ℝ) ^ n * (2 : ℝ) ^ m * c := by
  have cardm : ((Fintype.card (Finset (Fin m)) : ℕ) : ℝ) = (2 : ℝ) ^ m := card_finset_cast m
  have cardn : ((Fintype.card (Finset (Fin n)) : ℕ) : ℝ) = (2 : ℝ) ^ n := card_finset_cast n
  have h1 : ∀ S : Finset (Fin n),
      (∑ T : Finset (Fin m), (f S T + c))
        = (∑ T : Finset (Fin m), f S T) + (2 : ℝ) ^ m * c := by
    intro S
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cardm]
  simp only [h1, Finset.sum_add_distrib]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cardn]
  ring

/-! ## 1. 实读头类、实取值与实得分 -/

/-- 相位 `j` 的**实**读头：187 位队列符号位加 `j` 位前缀符号位的实多线性多项式，
总次数 `≤ d`。 -/
def ReadheadR (d j : ℕ) (h : (Fin 187 → Bool) → (Fin j → Bool) → ℝ) : Prop :=
  ∃ c : Finset (Fin 187) → Finset (Fin j) → ℝ,
    (∀ S T, d < S.card + T.card → c S T = 0) ∧
    ∀ y w, h y w = ∑ S : Finset (Fin 187), ∑ T : Finset (Fin j),
      c S T * ((char S y : ℚ) : ℝ) * ((char T w : ℚ) : ℝ)

/-- 由实系数表给出的显式双块 Walsh 多项式。 -/
noncomputable def walshR {j : ℕ} (c : Finset (Fin 187) → Finset (Fin j) → ℝ)
    (y : Fin 187 → Bool) (b : Fin j → Bool) : ℝ :=
  ∑ S : Finset (Fin 187), ∑ T : Finset (Fin j),
    c S T * ((char S y : ℚ) : ℝ) * ((char T b : ℚ) : ℝ)

/-- 有理系数表的显式双块 Walsh 多项式。 --/
noncomputable def walshQ {j : ℕ} (c : Finset (Fin 187) → Finset (Fin j) → ℚ)
    (y : Fin 187 → Bool) (b : Fin j → Bool) : ℚ :=
  ∑ S : Finset (Fin 187), ∑ T : Finset (Fin j),
    c S T * char S y * char T b

/-- 实读头族在真实状态上的取值（队列经 `Φ.symm`、前缀经 `prefixEquiv.symm` 解释）。 -/
noncomputable def evalFamilyR (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (h : ∀ j : Fin 15, (Fin 187 → Bool) → (Fin j.val → Bool) → ℝ) (q : Q) : ℝ :=
  h q.2.1 (Φ.symm q.1) ((prefixEquiv q.2.1.val).symm q.2.2)

/-- 实读头族谓词。 -/
def FamilyReadheadR (d : ℕ)
    (h : ∀ j : Fin 15, (Fin 187 → Bool) → (Fin j.val → Bool) → ℝ) : Prop :=
  ∀ j : Fin 15, ReadheadR d j.val (h j)

/-- 真实平稳律下、滞后 `m` 的实读头得分 `E_π[2 g_m H - H²]`。 -/
noncomputable def scoreLagR (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) (m : ℕ)
    (h : ∀ j : Fin 15, (Fin 187 → Bool) → (Fin j.val → Bool) → ℝ) : ℝ :=
  ∑ q : Q, ((MathlibEnv.V6R22.pi q : ℚ) : ℝ) *
    (2 * ((Profile.g m q : ℚ) : ℝ) * evalFamilyR Φ h q - (evalFamilyR Φ h q) ^ 2)

/-- 相位 `j` 条件化后的实相位得分。 -/
noncomputable def phaseScoreR (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (j : Fin 15) (m : ℕ) (h : (Fin 187 → Bool) → (Fin j.val → Bool) → ℝ) : ℝ :=
  ((2 : ℝ) ^ 187)⁻¹ * ((2 : ℝ) ^ j.val)⁻¹ *
    ∑ y : Fin 187 → Bool, ∑ b : Fin j.val → Bool,
      (2 * ((Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) : ℚ) : ℝ) * h y b - h y b ^ 2)

/-! ## 2. 有理嵌入一致性 -/

/-- 由有理读头得到实读头（系数逐项嵌入）。 -/
lemma readheadR_of_readheadLE {d j : ℕ} {h : (Fin 187 → Bool) → (Fin j → Bool) → ℚ}
    (hh : ReadheadLE d j h) :
    ReadheadR d j (fun y b => ((h y b : ℚ) : ℝ)) := by
  obtain ⟨c, hc, hrep⟩ := hh
  refine ⟨fun S T => ((c S T : ℚ) : ℝ), ?_, ?_⟩
  · intro S T hST
    dsimp only
    rw [hc S T hST]
    norm_num
  · intro y w
    dsimp only
    rw [hrep y w]
    push_cast
    rfl

lemma evalFamilyR_cast (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (h : ∀ j : Fin 15, (Fin 187 → Bool) → (Fin j.val → Bool) → ℚ) (q : Q) :
    evalFamilyR Φ (fun j y b => ((h j y b : ℚ) : ℝ)) q = ((evalFamily Φ h q : ℚ) : ℝ) := by
  unfold evalFamilyR evalFamily
  rfl

lemma phaseScoreR_of_rat (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (j : Fin 15) (m : ℕ) (h : (Fin 187 → Bool) → (Fin j.val → Bool) → ℚ) :
    phaseScoreR Φ j m (fun y b => ((h y b : ℚ) : ℝ)) = ((phaseScore Φ j m h : ℚ) : ℝ) := by
  unfold phaseScoreR phaseScore
  push_cast
  rfl

lemma scoreLagR_of_rat (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) (m : ℕ)
    (h : ∀ j : Fin 15, (Fin 187 → Bool) → (Fin j.val → Bool) → ℚ) :
    scoreLagR Φ m (fun j y b => ((h j y b : ℚ) : ℝ)) = ((scoreLag Φ m h : ℚ) : ℝ) := by
  unfold scoreLagR scoreLag
  simp_rw [evalFamilyR_cast]
  push_cast
  rfl

/-! ## 3. 系数表的点值界 -/

lemma walshR_sub {j : ℕ} (c c' : Finset (Fin 187) → Finset (Fin j) → ℝ)
    (y : Fin 187 → Bool) (b : Fin j → Bool) :
    walshR c y b - walshR c' y b = walshR (fun S T => c S T - c' S T) y b := by
  unfold walshR
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  ring

lemma abs_walshR_le {j : ℕ} (c : Finset (Fin 187) → Finset (Fin j) → ℝ)
    (y : Fin 187 → Bool) (b : Fin j → Bool) :
    |walshR c y b| ≤ ∑ S : Finset (Fin 187), ∑ T : Finset (Fin j), |c S T| := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum fun S _ => ?_
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum fun T _ => ?_
  rw [abs_mul, abs_mul, char_abs_cast, char_abs_cast]
  simp

lemma abs_walshR_sub_le {j : ℕ} (c c' : Finset (Fin 187) → Finset (Fin j) → ℝ)
    (y : Fin 187 → Bool) (b : Fin j → Bool) :
    |walshR c y b - walshR c' y b| ≤
      ∑ S : Finset (Fin 187), ∑ T : Finset (Fin j), |c S T - c' S T| := by
  rw [walshR_sub]
  exact abs_walshR_le _ y b

lemma sum_abs_coeff_le {j : ℕ} {c c' : Finset (Fin 187) → Finset (Fin j) → ℝ} {η : ℝ}
    (hη : 0 ≤ η) (h : ∀ S T, |c S T - c' S T| ≤ η) :
    (∑ S : Finset (Fin 187), ∑ T : Finset (Fin j), |c S T - c' S T|)
      ≤ (2 : ℝ) ^ 187 * (2 : ℝ) ^ j * η := by
  calc (∑ S : Finset (Fin 187), ∑ T : Finset (Fin j), |c S T - c' S T|)
      ≤ ∑ _S : Finset (Fin 187), ∑ _T : Finset (Fin j), η :=
        Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun T _ => h S T
    _ = ∑ _S : Finset (Fin 187), (2 : ℝ) ^ j * η := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [sum_const_univ_real, card_finset_cast]
    _ = (2 : ℝ) ^ 187 * (2 : ℝ) ^ j * η := by
        rw [sum_const_univ_real, card_finset_cast]
        ring

/-- 任意实系数表可由有理系数表逐坐标逼近。 -/
lemma exists_rat_table_approx {j : ℕ} (c : Finset (Fin 187) → Finset (Fin j) → ℝ)
    {η : ℝ} (_hη : 0 < η) :
    ∃ q : Finset (Fin 187) → Finset (Fin j) → ℚ, ∀ S T, |c S T - ((q S T : ℚ) : ℝ)| ≤ η := by
  have key : ∀ S : Finset (Fin 187), ∃ f : Finset (Fin j) → ℚ,
      ∀ T, |c S T - ((f T : ℚ) : ℝ)| ≤ η := by
    intro S
    choose f hf using fun T : Finset (Fin j) =>
      exists_rat_btwn (show c S T - η < c S T by linarith)
    refine ⟨f, fun T => ?_⟩
    have h1 : c S T - η < ((f T : ℚ) : ℝ) := (hf T).1
    have h2 : ((f T : ℚ) : ℝ) < c S T := (hf T).2
    have hpos : 0 < c S T - ((f T : ℚ) : ℝ) := by linarith
    rw [abs_of_pos hpos]
    linarith
  choose q hq using key
  exact ⟨q, fun S T => hq S T⟩

/-- 实读头存在不依赖状态的点值界（系数绝对值之和）。 -/
lemma exists_readheadR_bound {d j : ℕ} {h : (Fin 187 → Bool) → (Fin j → Bool) → ℝ}
    (hh : ReadheadR d j h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y b, |h y b| ≤ C := by
  obtain ⟨c, -, hrep⟩ := hh
  refine ⟨∑ S : Finset (Fin 187), ∑ T : Finset (Fin j), |c S T|, ?_, ?_⟩
  · exact Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun T _ => abs_nonneg _
  · intro y b
    rw [hrep y b]
    exact abs_walshR_le c y b

lemma phaseScoreR_close {Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)} {j : Fin 15} {m : ℕ}
    {h h' : (Fin 187 → Bool) → (Fin j.val → Bool) → ℝ} {B B' δ : ℝ}
    (hδ0 : 0 ≤ δ)
    (hB : ∀ y b, |h y b| ≤ B) (hB' : ∀ y b, |h' y b| ≤ B')
    (hδ : ∀ y b, |h y b - h' y b| ≤ δ) :
    |phaseScoreR Φ j m h - phaseScoreR Φ j m h'| ≤ δ * (2 + B + B') := by
  have hpt : ∀ y b,
      |(2 * ((Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) : ℚ) : ℝ) * h y b - h y b ^ 2)
        - (2 * ((Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) : ℚ) : ℝ) * h' y b
            - h' y b ^ 2)| ≤ δ * (2 + B + B') := by
    intro y b
    have hg : |((Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) : ℚ) : ℝ)| ≤ 1 :=
      abs_g_cast_le_one m _
    have heq : (2 * ((Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) : ℚ) : ℝ) * h y b - h y b ^ 2)
        - (2 * ((Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) : ℚ) : ℝ) * h' y b - h' y b ^ 2)
        = (h y b - h' y b) *
          (2 * ((Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) : ℚ) : ℝ) - (h y b + h' y b)) := by
      ring
    have hfac : |2 * ((Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) : ℚ) : ℝ)
        - (h y b + h' y b)| ≤ 2 + B + B' := by
      have h1 : |2 * ((Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) : ℚ) : ℝ)
          - (h y b + h' y b)|
          ≤ |2 * ((Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) : ℚ) : ℝ)| + |h y b + h' y b| := by
        rw [sub_eq_add_neg]
        exact le_trans (abs_add_le _ _) (by rw [abs_neg])
      calc |2 * ((Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) : ℚ) : ℝ) - (h y b + h' y b)|
          ≤ |2 * ((Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) : ℚ) : ℝ)| + |h y b + h' y b| := h1
        _ ≤ 2 * |((Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) : ℚ) : ℝ)|
              + (|h y b| + |h' y b|) := by
            rw [abs_mul, abs_two]
            linarith [abs_add_le (h y b) (h' y b)]
        _ ≤ 2 + B + B' := by linarith [hg, hB y b, hB' y b]
    rw [heq, abs_mul]
    have hδn : (0 : ℝ) ≤ |h y b - h' y b| := abs_nonneg _
    have hfacn : (0 : ℝ) ≤ |2 * ((Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) : ℚ) : ℝ)
        - (h y b + h' y b)| := abs_nonneg _
    calc |h y b - h' y b| * |2 * ((Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) : ℚ) : ℝ) - (h y b + h' y b)|
        ≤ δ * |2 * ((Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) : ℚ) : ℝ) - (h y b + h' y b)| :=
          mul_le_mul_of_nonneg_right (hδ y b) hfacn
      _ ≤ δ * (2 + B + B') := mul_le_mul_of_nonneg_left hfac hδ0
  have hsum : |(∑ y : Fin 187 → Bool, ∑ b : Fin j.val → Bool,
        (2 * ((Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) : ℚ) : ℝ) * h y b - h y b ^ 2))
      - (∑ y : Fin 187 → Bool, ∑ b : Fin j.val → Bool,
        (2 * ((Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) : ℚ) : ℝ) * h' y b - h' y b ^ 2))|
      ≤ δ * (2 + B + B') * ((2 : ℝ) ^ 187 * (2 : ℝ) ^ j.val) := by
    have hsub : (∑ y : Fin 187 → Bool, ∑ b : Fin j.val → Bool,
        (2 * ((Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) : ℚ) : ℝ) * h y b - h y b ^ 2))
      - (∑ y : Fin 187 → Bool, ∑ b : Fin j.val → Bool,
        (2 * ((Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) : ℚ) : ℝ) * h' y b - h' y b ^ 2))
      = ∑ y : Fin 187 → Bool, ∑ b : Fin j.val → Bool,
        ((2 * ((Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) : ℚ) : ℝ) * h y b - h y b ^ 2)
        - (2 * ((Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) : ℚ) : ℝ) * h' y b - h' y b ^ 2)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_sub_distrib]
    rw [hsub]
    calc |∑ y : Fin 187 → Bool, ∑ b : Fin j.val → Bool,
          ((2 * ((Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) : ℚ) : ℝ) * h y b - h y b ^ 2)
          - (2 * ((Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) : ℚ) : ℝ) * h' y b - h' y b ^ 2))|
        ≤ ∑ _y : Fin 187 → Bool, ∑ _b : Fin j.val → Bool, δ * (2 + B + B') := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          refine Finset.sum_le_sum fun y _ => ?_
          exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun b _ => hpt y b)
      _ = δ * (2 + B + B') * ((2 : ℝ) ^ 187 * (2 : ℝ) ^ j.val) := by
          rw [sum_cube_const_real, sum_cube_const_real]
          ring
  have hμ : (0 : ℝ) ≤ ((2 : ℝ) ^ 187)⁻¹ * ((2 : ℝ) ^ j.val)⁻¹ := by positivity
  unfold phaseScoreR
  have hrew : ((2 : ℝ) ^ 187)⁻¹ * ((2 : ℝ) ^ j.val)⁻¹ *
        (∑ y : Fin 187 → Bool, ∑ b : Fin j.val → Bool,
          (2 * ((Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) : ℚ) : ℝ) * h y b - h y b ^ 2))
      - ((2 : ℝ) ^ 187)⁻¹ * ((2 : ℝ) ^ j.val)⁻¹ *
        (∑ y : Fin 187 → Bool, ∑ b : Fin j.val → Bool,
          (2 * ((Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) : ℚ) : ℝ) * h' y b - h' y b ^ 2))
      = ((2 : ℝ) ^ 187)⁻¹ * ((2 : ℝ) ^ j.val)⁻¹ *
        ((∑ y : Fin 187 → Bool, ∑ b : Fin j.val → Bool,
          (2 * ((Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) : ℚ) : ℝ) * h y b - h y b ^ 2))
        - (∑ y : Fin 187 → Bool, ∑ b : Fin j.val → Bool,
          (2 * ((Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) : ℚ) : ℝ) * h' y b - h' y b ^ 2))) := by
    ring
  rw [hrew, abs_mul, abs_of_nonneg hμ]
  refine le_trans (mul_le_mul_of_nonneg_left hsum hμ) ?_
  have h187 : (2 : ℝ) ^ 187 ≠ 0 := pow_ne_zero _ (by norm_num)
  have hj : (2 : ℝ) ^ j.val ≠ 0 := pow_ne_zero _ (by norm_num)
  have hval : ((2 : ℝ) ^ 187)⁻¹ * ((2 : ℝ) ^ j.val)⁻¹ *
        (δ * (2 + B + B') * ((2 : ℝ) ^ 187 * (2 : ℝ) ^ j.val)) = δ * (2 + B + B') := by
    field_simp
  rw [hval]


/-- 把任意系数表截断到总次数 ≤ d（超阶项置 0）。 -/
def truncTable {j : ℕ} (d : ℕ) (q₀ : Finset (Fin 187) → Finset (Fin j) → ℚ) :
    Finset (Fin 187) → Finset (Fin j) → ℚ :=
  fun S T => if S.card + T.card ≤ d then q₀ S T else 0

lemma truncTable_deg {j : ℕ} (d : ℕ) (q₀ : Finset (Fin 187) → Finset (Fin j) → ℚ) :
    ∀ S T, d < S.card + T.card → truncTable d q₀ S T = 0 := by
  intro S T hST
  show (if S.card + T.card ≤ d then q₀ S T else 0) = 0
  rw [if_neg (by omega)]

lemma truncTable_close {j : ℕ} {d : ℕ} {c : Finset (Fin 187) → Finset (Fin j) → ℝ}
    (hc : ∀ S T, d < S.card + T.card → c S T = 0)
    {q₀ : Finset (Fin 187) → Finset (Fin j) → ℚ} {η : ℝ} (hη : 0 ≤ η)
    (hq₀ : ∀ S T, |c S T - ((q₀ S T : ℚ) : ℝ)| ≤ η) :
    ∀ S T, |c S T - ((truncTable d q₀ S T : ℚ) : ℝ)| ≤ η := by
  intro S T
  show |c S T - ((if S.card + T.card ≤ d then q₀ S T else 0 : ℚ) : ℝ)| ≤ η
  by_cases hST : S.card + T.card ≤ d
  · rw [if_pos hST]
    exact hq₀ S T
  · rw [if_neg hST, hc S T (by omega)]
    simp only [Rat.cast_zero, sub_zero, abs_zero]
    exact hη



/-! ## 5. 精度桥：逐坐标有理逼近 + Lipschitz 稳定性 ⇒ 实系数上界 -/

/-- 双块 Walsh 和的绝对值不超过系数绝对值之和（不用 `walshR` 折叠，避免深展开）。 -/
lemma abs_char_sum_le {j : ℕ} (c : Finset (Fin 187) → Finset (Fin j) → ℝ)
    (y : Fin 187 → Bool) (b : Fin j → Bool) :
    |(∑ S : Finset (Fin 187), ∑ T : Finset (Fin j),
        c S T * ((char S y : ℚ) : ℝ) * ((char T b : ℚ) : ℝ))|
      ≤ ∑ S : Finset (Fin 187), ∑ T : Finset (Fin j), |c S T| := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum fun S _ => ?_
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum fun T _ => ?_
  rw [abs_mul, abs_mul, char_abs_cast, char_abs_cast]
  simp

/-- 两个双块 Walsh 和之差的界（同上，展开形式）。 -/
lemma abs_char_sum_sub_le {j : ℕ}
    (c c' : Finset (Fin 187) → Finset (Fin j) → ℝ)
    (y : Fin 187 → Bool) (b : Fin j → Bool) :
    |(∑ S : Finset (Fin 187), ∑ T : Finset (Fin j),
        c S T * ((char S y : ℚ) : ℝ) * ((char T b : ℚ) : ℝ))
      - (∑ S : Finset (Fin 187), ∑ T : Finset (Fin j),
        c' S T * ((char S y : ℚ) : ℝ) * ((char T b : ℚ) : ℝ))|
      ≤ ∑ S : Finset (Fin 187), ∑ T : Finset (Fin j), |c S T - c' S T| := by
  have h : (∑ S : Finset (Fin 187), ∑ T : Finset (Fin j),
        c S T * ((char S y : ℚ) : ℝ) * ((char T b : ℚ) : ℝ))
      - (∑ S : Finset (Fin 187), ∑ T : Finset (Fin j),
        c' S T * ((char S y : ℚ) : ℝ) * ((char T b : ℚ) : ℝ))
      = ∑ S : Finset (Fin 187), ∑ T : Finset (Fin j),
        (c S T - c' S T) * ((char S y : ℚ) : ℝ) * ((char T b : ℚ) : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    ring
  rw [h]
  exact abs_char_sum_le (fun S T => c S T - c' S T) y b


/-! ## 5. 实系数逐相位上界 -/

/-- 有理双块 Walsh 和（`walshQ`）的实数像就是显式实和（不经过 `walshR` 折叠）。 -/
lemma walshQ_cast_explicit {j : ℕ} (c : Finset (Fin 187) → Finset (Fin j) → ℚ)
    (y : Fin 187 → Bool) (b : Fin j → Bool) :
    ((walshQ c y b : ℚ) : ℝ)
      = ∑ S : Finset (Fin 187), ∑ T : Finset (Fin j),
          ((c S T : ℚ) : ℝ) * ((char S y : ℚ) : ℝ) * ((char T b : ℚ) : ℝ) := by
  show ((∑ S : Finset (Fin 187), ∑ T : Finset (Fin j),
    c S T * char S y * char T b : ℚ) : ℝ) = _
  push_cast
  rfl

/-- 逼近核心：逐坐标有理逼近 + Lipschitz 稳定性 ⇒ 相位上界 + `ε`。 -/
lemma phaseScoreR_le_add (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (d : ℕ) (hd : 1 ≤ d) (m : ℕ) (hm1 : 1 ≤ m) (j : Fin 15)
    {c : Finset (Fin 187) → Finset (Fin j.val) → ℝ}
    (hc : ∀ S T, d < S.card + T.card → c S T = 0)
    {C δ₀ η ε : ℝ} (hC0 : 0 ≤ C)
    (hCs : (∑ S : Finset (Fin 187), ∑ T : Finset (Fin j.val), |c S T|) = C)
    (hδnonneg : 0 ≤ δ₀) (hδle1 : δ₀ ≤ 1)
    (hδε : δ₀ * (3 + 2 * C) ≤ ε)
    (hηpos : 0 < η)
    (hηeq : (2 : ℝ) ^ 187 * (2 : ℝ) ^ j.val * η = δ₀)
    {h : (Fin 187 → Bool) → (Fin j.val → Bool) → ℝ}
    (hrep : ∀ y w, h y w = ∑ S : Finset (Fin 187), ∑ T : Finset (Fin j.val),
      c S T * ((char S y : ℚ) : ℝ) * ((char T w : ℚ) : ℝ))
    {q₀ : Finset (Fin 187) → Finset (Fin j.val) → ℚ}
    (hq₀ : ∀ S T, |c S T - ((q₀ S T : ℚ) : ℝ)| ≤ η) :
    phaseScoreR Φ j m h ≤ ((phaseSup Φ d m j : ℚ) : ℝ) + ε := by
  have hbase : ∀ y b, |h y b| ≤ C := by
    intro y b
    rw [hrep y b, ← hCs]
    exact abs_char_sum_le c y b
  have hle : ReadheadLE d j.val (walshQ (truncTable d q₀)) :=
    ⟨truncTable d q₀, truncTable_deg d q₀, fun y w => rfl⟩
  have hdiff : ∀ y b, |h y b - ((walshQ (truncTable d q₀) y b : ℚ) : ℝ)| ≤ δ₀ := by
    intro y b
    have hsub : h y b - ((walshQ (truncTable d q₀) y b : ℚ) : ℝ)
        = (∑ S : Finset (Fin 187), ∑ T : Finset (Fin j.val),
            c S T * ((char S y : ℚ) : ℝ) * ((char T b : ℚ) : ℝ))
          - (∑ S : Finset (Fin 187), ∑ T : Finset (Fin j.val),
            ((truncTable d q₀ S T : ℚ) : ℝ) * ((char S y : ℚ) : ℝ) * ((char T b : ℚ) : ℝ)) := by
      rw [hrep y b, walshQ_cast_explicit]
    rw [hsub]
    calc |(∑ S : Finset (Fin 187), ∑ T : Finset (Fin j.val),
            c S T * ((char S y : ℚ) : ℝ) * ((char T b : ℚ) : ℝ))
          - (∑ S : Finset (Fin 187), ∑ T : Finset (Fin j.val),
            ((truncTable d q₀ S T : ℚ) : ℝ) * ((char S y : ℚ) : ℝ) * ((char T b : ℚ) : ℝ))|
        ≤ ∑ S : Finset (Fin 187), ∑ T : Finset (Fin j.val),
            |c S T - ((truncTable d q₀ S T : ℚ) : ℝ)| :=
          abs_char_sum_sub_le _ _ y b
      _ ≤ (2 : ℝ) ^ 187 * (2 : ℝ) ^ j.val * η :=
          sum_abs_coeff_le hηpos.le (truncTable_close hc hηpos.le hq₀)
      _ = δ₀ := hηeq
  have hBnd : ∀ y b, |((walshQ (truncTable d q₀) y b : ℚ) : ℝ)| ≤ C + δ₀ := by
    intro y b
    rw [walshQ_cast_explicit]
    have h2 : |(∑ S : Finset (Fin 187), ∑ T : Finset (Fin j.val),
        ((truncTable d q₀ S T : ℚ) : ℝ) * ((char S y : ℚ) : ℝ) * ((char T b : ℚ) : ℝ))|
        ≤ ∑ S : Finset (Fin 187), ∑ T : Finset (Fin j.val),
          |((truncTable d q₀ S T : ℚ) : ℝ)| := abs_char_sum_le _ y b
    have h3 : (∑ S : Finset (Fin 187), ∑ T : Finset (Fin j.val),
        |((truncTable d q₀ S T : ℚ) : ℝ)|)
        ≤ ∑ S : Finset (Fin 187), ∑ T : Finset (Fin j.val), (|c S T| + η) := by
      refine Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun T _ => ?_
      have hcl := truncTable_close hc hηpos.le hq₀ S T
      have hab := abs_add_le (((truncTable d q₀ S T : ℚ) : ℝ) - c S T) (c S T)
      have he : ((truncTable d q₀ S T : ℚ) : ℝ) - c S T + c S T
          = ((truncTable d q₀ S T : ℚ) : ℝ) := by ring
      rw [he] at hab
      rw [abs_sub_comm] at hab
      linarith [hab, hcl]
    have h7 : (∑ S : Finset (Fin 187), ∑ T : Finset (Fin j.val), (|c S T| + η))
        = (∑ S : Finset (Fin 187), ∑ T : Finset (Fin j.val), (|c S T| : ℝ))
          + (2 : ℝ) ^ 187 * (2 : ℝ) ^ j.val * η :=
      sum_add_const (fun S T => |c S T|) η
    calc |(∑ S : Finset (Fin 187), ∑ T : Finset (Fin j.val),
        ((truncTable d q₀ S T : ℚ) : ℝ) * ((char S y : ℚ) : ℝ) * ((char T b : ℚ) : ℝ))|
        ≤ ∑ S : Finset (Fin 187), ∑ T : Finset (Fin j.val),
            |((truncTable d q₀ S T : ℚ) : ℝ)| := h2
      _ ≤ ∑ S : Finset (Fin 187), ∑ T : Finset (Fin j.val), (|c S T| + η) := h3
      _ = (∑ S : Finset (Fin 187), ∑ T : Finset (Fin j.val), (|c S T| : ℝ))
          + (2 : ℝ) ^ 187 * (2 : ℝ) ^ j.val * η := h7
      _ = C + δ₀ := by rw [hηeq, hCs]
  have hclose : phaseScoreR Φ j m h
      ≤ phaseScoreR Φ j m (fun y b => ((walshQ (truncTable d q₀) y b : ℚ) : ℝ))
        + δ₀ * (2 + C + (C + δ₀)) := by
    have h := phaseScoreR_close (Φ := Φ) (j := j) (m := m) (h := h)
      (h' := fun y b => ((walshQ (truncTable d q₀) y b : ℚ) : ℝ))
      (B := C) (B' := C + δ₀) (δ := δ₀) hδnonneg hbase hBnd hdiff
    have h1 := (abs_le.mp h).2
    linarith only [h1]
  have hrat : phaseScoreR Φ j m (fun y b => ((walshQ (truncTable d q₀) y b : ℚ) : ℝ))
      ≤ ((phaseSup Φ d m j : ℚ) : ℝ) := by
    rw [phaseScoreR_of_rat]
    exact_mod_cast phaseScore_le_phaseSup Φ d hd m hm1 j hle
  have hstep : δ₀ * (2 + C + (C + δ₀)) ≤ ε := by
    have h7 : 2 + C + (C + δ₀) ≤ 3 + 2 * C := by linarith only [hδle1]
    exact (mul_le_mul_of_nonneg_left h7 hδnonneg).trans hδε
  exact le_trans hclose (add_le_add hrat hstep)



/-- 任意实系数表都存在逐坐标 `η` 有理逼近。 -/
theorem exists_rat_table_approx' {j : ℕ} (c : Finset (Fin 187) → Finset (Fin j) → ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ q : Finset (Fin 187) → Finset (Fin j) → ℚ, ∀ S T, |c S T - ((q S T : ℚ) : ℝ)| ≤ η :=
  exists_rat_table_approx c hη

/-- 逼近步长选取的标准算术：给定 `K > 0` 与 `ε > 0`，取 `δ₀ = min 1 (ε/K)`
与 `η = δ₀/(2^187·2^j)`，则 `δ₀ ≤ 1`、`δ₀·K ≤ ε` 且 `(2^187·2^j)·η = δ₀`。 -/
lemma exists_step (j : ℕ) {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ δ₀ η : ℝ, 0 ≤ δ₀ ∧ δ₀ ≤ 1 ∧ δ₀ * K ≤ ε ∧ 0 < η
      ∧ (2 : ℝ) ^ 187 * (2 : ℝ) ^ j * η = δ₀ := by
  have hNpos : 0 < (2 : ℝ) ^ 187 * (2 : ℝ) ^ j := by positivity
  have hδpos : 0 < min 1 (ε / K) := lt_min one_pos (div_pos hε hK)
  refine ⟨min 1 (ε / K), min 1 (ε / K) / ((2 : ℝ) ^ 187 * (2 : ℝ) ^ j),
    le_of_lt hδpos, min_le_left _ _, ?_, div_pos hδpos hNpos, ?_⟩
  · have hle : min 1 (ε / K) ≤ ε / K := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle hK.le
    have hdiv : ε / K * K = ε := div_mul_cancel₀ ε (ne_of_gt hK)
    linarith only [hmul, hdiv]
  · field_simp

/-- **实系数逐相位上界**：任意总次数 `≤ d` 的实读头在固定相位与滞后上的得分
不超过有理版显式上确界 `phaseSup` 的实数像。 -/
theorem phaseScoreR_le_phaseSup (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (d : ℕ) (hd : 1 ≤ d) (m : ℕ) (hm1 : 1 ≤ m) (j : Fin 15)
    {h : (Fin 187 → Bool) → (Fin j.val → Bool) → ℝ}
    (hh : ReadheadR d j.val h) :
    phaseScoreR Φ j m h ≤ ((phaseSup Φ d m j : ℚ) : ℝ) := by
  obtain ⟨c, hc, hrep⟩ := hh
  obtain ⟨C, hCs, hC0⟩ : ∃ C : ℝ,
      (∑ S : Finset (Fin 187), ∑ T : Finset (Fin j.val), |c S T|) = C ∧ 0 ≤ C := by
    refine ⟨∑ S : Finset (Fin 187), ∑ T : Finset (Fin j.val), |c S T|, rfl, ?_⟩
    exact Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun T _ => abs_nonneg _
  have hKpos : (0 : ℝ) < 3 + 2 * C := by linarith only [hC0]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ₀, η, hδnonneg, hδle1, hδε, hηpos, hηeq⟩ :=
    exists_step (j := j.val) (K := 3 + 2 * C) hKpos hε
  obtain ⟨q₀, hq₀⟩ := exists_rat_table_approx c hηpos
  exact phaseScoreR_le_add Φ d hd m hm1 j hc hC0 hCs hδnonneg hδle1 hδε
    hηpos hηeq hrep (q₀ := q₀) hq₀
/-! ## 6. 相位分层与全局实系数桥 -/

/-- `Q` 上的求和按相位/前缀/队列分层。 -/
lemma sum_Q_eq_layers (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) (F : Q → ℝ) :
    (∑ q : Q, F q)
      = ∑ j : Fin 15, ∑ y : Fin 187 → Bool, ∑ b : Fin j.val → Bool,
          F (Φ y, ⟨j, prefixEquiv j.val b⟩) := by
  have hreindex : ∀ j : Fin 15, (∑ a : Queue, ∑ w : Fin (2 ^ j.val), F (a, ⟨j, w⟩))
      = ∑ y : Fin 187 → Bool, ∑ b : Fin j.val → Bool,
          F (Φ y, ⟨j, prefixEquiv j.val b⟩) := by
    intro j
    have h1 : (∑ a : Queue, ∑ w : Fin (2 ^ j.val), F (a, ⟨j, w⟩))
        = ∑ y : Fin 187 → Bool, ∑ w : Fin (2 ^ j.val), F (Φ y, ⟨j, w⟩) := by
      simpa using (Equiv.sum_comp Φ.symm (fun y : Fin 187 → Bool =>
        ∑ w : Fin (2 ^ j.val), F (Φ y, ⟨j, w⟩)))
    rw [h1]
    refine Finset.sum_congr rfl fun y _ => ?_
    exact (Equiv.sum_comp (prefixEquiv j.val) (fun w : Fin (2 ^ j.val) => F (Φ y, ⟨j, w⟩))).symm
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sigma]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => hreindex j

/-- 平稳权求和按相位分层的实数版。 -/
lemma sum_pi_mul_eq_layers_real (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) (F : Q → ℝ) :
    (∑ q : Q, ((MathlibEnv.V6R22.pi q : ℚ) : ℝ) * F q)
      = (1 / 15 : ℝ) * ∑ j : Fin 15, ((2 : ℝ) ^ 187)⁻¹ * ((2 : ℝ) ^ j.val)⁻¹ *
          ∑ y : Fin 187 → Bool, ∑ b : Fin j.val → Bool,
            F (Φ y, ⟨j, prefixEquiv j.val b⟩) := by
  have hconst : ∀ (a : Queue) (j : Fin 15) (w : Fin (2 ^ j.val)),
      ((MathlibEnv.V6R22.pi (a, ⟨j, w⟩) : ℚ) : ℝ) * F (a, ⟨j, w⟩)
        = (1 / 15 : ℝ) * ((2 : ℝ) ^ 187)⁻¹ * ((2 : ℝ) ^ j.val)⁻¹ * F (a, ⟨j, w⟩) := by
    intro a j w
    rw [pi_apply_phase]
    push_cast
    ring
  have hsum := sum_Q_eq_layers Φ (fun q => ((MathlibEnv.V6R22.pi q : ℚ) : ℝ) * F q)
  rw [hsum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [hconst]
  rw [factor_out_sum]
  ring

/-- 实滞后得分等于各相位得分按 `1/15` 平均。 -/
lemma scoreLagR_eq_layers (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) (m : ℕ)
    (h : ∀ j : Fin 15, (Fin 187 → Bool) → (Fin j.val → Bool) → ℝ) :
    scoreLagR Φ m h = (1 / 15 : ℝ) * ∑ j : Fin 15, phaseScoreR Φ j m (h j) := by
  unfold scoreLagR
  rw [sum_pi_mul_eq_layers_real Φ (fun q =>
    2 * ((Profile.g m q : ℚ) : ℝ) * evalFamilyR Φ h q - (evalFamilyR Φ h q) ^ 2)]
  have hinside : ∀ j : Fin 15,
      ((2 : ℝ) ^ 187)⁻¹ * ((2 : ℝ) ^ j.val)⁻¹ *
          ∑ y : Fin 187 → Bool, ∑ b : Fin j.val → Bool,
            (2 * ((Profile.g m (Φ y, ⟨j, prefixEquiv j.val b⟩) : ℚ) : ℝ) *
                evalFamilyR Φ h (Φ y, ⟨j, prefixEquiv j.val b⟩)
              - (evalFamilyR Φ h (Φ y, ⟨j, prefixEquiv j.val b⟩)) ^ 2)
        = phaseScoreR Φ j m (h j) := by
    intro j
    unfold phaseScoreR
    apply congrArg (fun z => ((2 : ℝ) ^ 187)⁻¹ * ((2 : ℝ) ^ j.val)⁻¹ * z)
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => ?_
    unfold evalFamilyR
    simp [Equiv.symm_apply_apply]
  rw [Finset.sum_congr rfl fun j _ => hinside j]

/-- 逐滞后实系数上界。 -/
theorem scoreLagR_le_layers (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (d : ℕ) (hd : 1 ≤ d) (m : ℕ) (hm1 : 1 ≤ m)
    {h : ∀ j : Fin 15, (Fin 187 → Bool) → (Fin j.val → Bool) → ℝ}
    (hh : FamilyReadheadR d h) :
    scoreLagR Φ m h ≤ (1 / 15 : ℝ) * ∑ j : Fin 15, ((phaseSup Φ d m j : ℚ) : ℝ) := by
  rw [scoreLagR_eq_layers]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact Finset.sum_le_sum fun j _ =>
    phaseScoreR_le_phaseSup Φ d hd m hm1 j (hh j)

/-- 相位/滞后求和等于 `JdPhi` 的实数像。 -/
lemma sum_layers_phaseSup_real (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) (d : ℕ) :
    (∑ m ∈ Finset.range 269, (1 / 15 : ℝ) * ∑ j : Fin 15,
        ((phaseSup Φ d (m + 1) j : ℚ) : ℝ)) = ((JdPhi Φ d : ℚ) : ℝ) := by
  have h : (∑ m ∈ Finset.range 269, (1 / 15 : ℝ) * ∑ j : Fin 15,
        ((phaseSup Φ d (m + 1) j : ℚ) : ℝ))
      = ((∑ m ∈ Finset.range 269, (1 / 15 : ℚ) * ∑ j : Fin 15,
          phaseSup Φ d (m + 1) j : ℚ) : ℝ) := by
    push_cast
    rfl
  rw [h, sum_layers_phaseSup]

/-! ## 7. 全局实系数桥与真实输入路径 -/

/-- **目标 1(a)：实系数全局上界。** -/
theorem real_bridge_sum_le_JdPhi (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (d : ℕ) (hd : 1 ≤ d) {hh : ℕ → ∀ j : Fin 15,
      (Fin 187 → Bool) → (Fin j.val → Bool) → ℝ}
    (hread : ∀ m j, ReadheadR d j.val (hh m j)) :
    (∑ m ∈ Finset.range 269, scoreLagR Φ (m + 1) (hh (m + 1))) ≤ ((JdPhi Φ d : ℚ) : ℝ) := by
  have hlayer : ∀ m ∈ Finset.range 269,
      scoreLagR Φ (m + 1) (hh (m + 1))
        ≤ (1 / 15 : ℝ) * ∑ j : Fin 15, ((phaseSup Φ d (m + 1) j : ℚ) : ℝ) := by
    intro m _
    exact scoreLagR_le_layers Φ d hd (m + 1) (by omega) fun j => hread (m + 1) j
  calc (∑ m ∈ Finset.range 269, scoreLagR Φ (m + 1) (hh (m + 1)))
      ≤ ∑ m ∈ Finset.range 269, (1 / 15 : ℝ) * ∑ j : Fin 15,
          ((phaseSup Φ d (m + 1) j : ℚ) : ℝ) := Finset.sum_le_sum hlayer
    _ = ((JdPhi Φ d : ℚ) : ℝ) := sum_layers_phaseSup_real Φ d

/-- 有理达到者取实数像后，其滞后得分就是有理得分的实数像。 -/
lemma scoreLagR_of_rat_family (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) (m : ℕ)
    (h : ∀ j : Fin 15, (Fin 187 → Bool) → (Fin j.val → Bool) → ℚ) :
    scoreLagR Φ m (fun j y b => ((h j y b : ℚ) : ℝ)) = ((scoreLag Φ m h : ℚ) : ℝ) := by
  unfold scoreLagR scoreLag
  simp_rw [evalFamilyR_cast]
  push_cast
  rfl

/-- **目标 1(b)：实系数上界可达到；实系数上确界恰为 `JdPhi` 的实数像。** -/
theorem real_bridge_sum_eq_JdPhi (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (d : ℕ) (hd : 1 ≤ d) :
    (∀ hh : ℕ → ∀ j : Fin 15, (Fin 187 → Bool) → (Fin j.val → Bool) → ℝ,
        (∀ m j, ReadheadR d j.val (hh m j)) →
        (∑ m ∈ Finset.range 269, scoreLagR Φ (m + 1) (hh (m + 1))) ≤ ((JdPhi Φ d : ℚ) : ℝ)) ∧
    (∃ hh : ℕ → ∀ j : Fin 15, (Fin 187 → Bool) → (Fin j.val → Bool) → ℝ,
        (∀ m j, ReadheadR d j.val (hh m j)) ∧
        (∑ m ∈ Finset.range 269, scoreLagR Φ (m + 1) (hh (m + 1))) = ((JdPhi Φ d : ℚ) : ℝ)) := by
  refine ⟨fun hh hread => real_bridge_sum_le_JdPhi Φ d hd (hh := hh) hread, ?_⟩
  obtain ⟨hhq, hqread, hqeq⟩ := (bridge_sum_eq_JdPhi Φ d hd).2
  refine ⟨fun m j y b => ((hhq m j y b : ℚ) : ℝ), ?_, ?_⟩
  · intro m j
    exact readheadR_of_readheadLE (hqread m j)
  · have hcongr : (∑ m ∈ Finset.range 269,
        scoreLagR Φ (m + 1) (fun j y b => ((hhq (m + 1) j y b : ℚ) : ℝ)))
        = ((∑ m ∈ Finset.range 269, scoreLag Φ (m + 1) (hhq (m + 1)) : ℚ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun m _ => ?_
      exact scoreLagR_of_rat_family Φ (m + 1) (hhq (m + 1))
    rw [hcongr, hqeq]

/-! ### 7.1 接到真实输入路径 `PathWeights.wordScore` -/

/-- 真实路径上按终态分组的得分等于实滞后得分。 -/
lemma wordScore_eq_scoreLagR (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ 269)
    (h : ∀ j : Fin 15, (Fin 187 → Bool) → (Fin j.val → Bool) → ℝ) :
    PathWeights.wordScore 269 ⟨269 - m, by omega⟩ (evalFamilyR Φ h)
      = scoreLagR Φ m h := by
  rw [PathWeights.wordScore_eq]
  unfold scoreLagR
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [show 269 - (⟨269 - m, by omega⟩ : Fin 269).val = m by
    simp only [Fin.val_mk]
    omega]

/-- **目标 2：真实输入路径的逐滞后上确界之和恰为 `JdPhi` 的实数像。**
    索引：`m ∈ range 269` 对应 `i.val = 269 - (m+1) = 268 - m : Fin 269`。 -/
theorem path_sup_sum_eq_JdPhi (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048))
    (d : ℕ) (hd : 1 ≤ d) :
    (∀ hh : ℕ → ∀ j : Fin 15, (Fin 187 → Bool) → (Fin j.val → Bool) → ℝ,
        (∀ m j, ReadheadR d j.val (hh m j)) →
        (∑ m ∈ Finset.range 269,
          PathWeights.wordScore 269 ⟨268 - m, by omega⟩
            (evalFamilyR Φ (hh (m + 1)))) ≤ ((JdPhi Φ d : ℚ) : ℝ)) ∧
    (∃ hh : ℕ → ∀ j : Fin 15, (Fin 187 → Bool) → (Fin j.val → Bool) → ℝ,
        (∀ m j, ReadheadR d j.val (hh m j)) ∧
        (∑ m ∈ Finset.range 269,
          PathWeights.wordScore 269 ⟨268 - m, by omega⟩
            (evalFamilyR Φ (hh (m + 1)))) = ((JdPhi Φ d : ℚ) : ℝ)) := by
  have hkey : ∀ m ∈ Finset.range 269,
      (⟨268 - m, by omega⟩ : Fin 269) = ⟨269 - (m + 1), by omega⟩ := by
    intro m hm
    apply Fin.ext
    simp only [Fin.val_mk]
    omega
  have htrans : ∀ hh : ℕ → ∀ j : Fin 15,
      (Fin 187 → Bool) → (Fin j.val → Bool) → ℝ,
      (∑ m ∈ Finset.range 269,
          PathWeights.wordScore 269 ⟨268 - m, by omega⟩ (evalFamilyR Φ (hh (m + 1))))
        = ∑ m ∈ Finset.range 269, scoreLagR Φ (m + 1) (hh (m + 1)) := by
    intro hh
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hkey m hm, wordScore_eq_scoreLagR Φ (m + 1) (by omega) (by
      rw [Finset.mem_range] at hm; omega)]
  refine ⟨?_, ?_⟩
  · intro hh hread
    rw [htrans hh]
    exact real_bridge_sum_le_JdPhi Φ d hd (hh := hh) hread
  · obtain ⟨hh, hread, heq⟩ := (real_bridge_sum_eq_JdPhi Φ d hd).2
    refine ⟨hh, hread, ?_⟩
    rw [htrans hh, heq]

end RealReadout

end MathlibEnv.V6R23Close
