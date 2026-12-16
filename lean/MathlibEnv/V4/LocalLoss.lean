/-
# MathlibEnv.V4.LocalLoss

V4 题书 §6.D1：一般分布下的局部加性 Softmax 交叉熵上界与候选标签集。

## 主要定义

* `winOK` / `localCand`：逐窗候选标签集 `C_r(s) = {y | ∀ |J| ≤ r, s_J 与某条 y 类点相容}`；
  `mem_localCand_iff_locReconSet` 把它接到 `Track5b.LocReconSet`（**不使用**被禁用的
  `Common.ReconSet`）。
* `localB`：`B_r = ∑_s P_S(s) log₂ |C_r(s)|`。
* `IsLocalScore` / `zfun` / `sm` / `expCE` / `dualCE`：联合标签 Softmax 的局部加性打分族
  （`a_y(s) = b_y + ∑_{|J|≤r} u_{J,y}(s_J)`）及其期望交叉熵。
* `Lstar`：`L_r^* = inf_a E_P[-log₂ q_a(Y|S)]`（`sInf`，故允许有限参数族达不到的极限）。

## 已证明目标

1. **D1 主定理（完整，非 PARTIAL）**
   * `condEntropy_le_expCE`：任意预测器 `E[-log₂ q] ≥ H_P(Y|S)`（Gibbs / KL 非负，逐行）。
   * `condEntropy_le_Lstar`：`H_P(Y|S) ≤ L_r^*`。
   * `maskScore*` / `mask_zfun_le` / `mask_row_bound` / `mask_dualCE_eq`：
     掩码打分 `-M·#{不相容窗口}` 给出 `E[-log₂ q_M] ≤ B_r + |Y| e^{-M}/ln 2`，
     并证明 `mask_isLocalScore`；`exists_exp_neg_le` 取 `M → ∞`。
   * `Lstar_le_localB`：`L_r^* ≤ B_r`。
   * `d1_mask_bound_sharp`：`H_P(Y|S) ≤ L_r^* ≤ B_r`。
   * `d1_mask_bound`：`H_P(Y|S) ≤ L_r^* ≤ H_P(Y|S) + B_r`。
2. **取等条件 `d1_mask_tight_iff`：未形式化（PARTIAL）**。题书的
   `L_r^* = B_r ⟺ ∀|J|≤r, (Q_r)_{S_J,Y} = P_{S_J,Y}` 需要“必要性”方向的扰动/一阶导数论证，
   本文件只交付了它能依赖的全部机器（上界 `Lstar_le_localB` 与下界 `condEntropy_le_Lstar`）。
3. **反例对照：三位奇偶 vs 三位多数（部分完成）**
   * `d1_counterexample_B1`：两任务的 `B_1` 都 `= 1`（`detP` 均匀确定性任务；
     `cand_detP_parity3` / `cand_detP_majority3` 用 `decide` 完成有限验证）。
   * `localScore_affine`：一阶局部加性打分的标签差必为立方体上的仿射函数。
   * `parity3_no_strict_separation`：奇偶任务**不能**被一阶局部加性打分严格分离。
   * `majority3_degree_one_separable`：多数任务**可以**被一阶局部加性打分严格分离。
   * PARTIAL：两个任务“最优交叉熵分别为 1 bit 与 0”的定量值尚未形式化
     （奇偶需要 AM-GM 型乘积下界，多数需要对打分整体放大后取 `t → ∞` 的极限），
     本文件只给出上述分离/不可分离的结构性对比。

全部为完整量词、无 `sorry`/`axiom`/`native_decide`；导入仅
`V4.Core + Track5b_BellMoore + Common + EntropyAlgebra`。
-/
import MathlibEnv.V4.Core
import MathlibEnv.Track5b_BellMoore
import MathlibEnv.Common
import MathlibEnv.EntropyAlgebra

open Finset
open scoped BigOperators
open Classical

namespace MathlibEnv.V4

/-! ## 1. 定义：窗口、候选标签集、`B_r` -/

section Defs

variable {n : ℕ} {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]

/-- 联合表 `P : Cube n → Y → ℝ` 在 `s` 处的 `S`-边缘质量 `P_S(s) = ∑_y P(s,y)`。 -/
noncomputable def rowMass (P : Cube n → Y → ℝ) (s : Cube n) : ℝ := ∑ y, P s y

/-- 全部 `|J| ≤ r` 的窗口族。 -/
noncomputable def winFam (n r : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun J => J.card ≤ r)

theorem mem_winFam {J : Finset (Fin n)} {r : ℕ} : J ∈ winFam n r ↔ J.card ≤ r := by
  unfold winFam
  rw [Finset.mem_filter]
  simp

/-- 窗口 `J` 与标签 `y` 在 `s` 处相容：存在正质量点 `s'`，其标签为 `y` 且在 `J` 上与 `s`
一致。即 `s ∈ LocReconSet (类支撑) {J | |J| ≤ r}` 的单窗版本。 -/
def winOK (P : Cube n → Y → ℝ) (J : Finset (Fin n)) (y : Y) (s : Cube n) : Prop :=
  ∃ s' : Cube n, 0 < P s' y ∧ ∀ i ∈ J, s i = s' i

/-- 标签 `y` 的类支撑。 -/
def classSupp (P : Cube n → Y → ℝ) (y : Y) : Set (Cube n) := {s | 0 < P s y}

/-- 候选标签集 `C_r(s) = {y | 每个 |J| ≤ r 的窗口都排除不了 y}`。 -/
def localCand (P : Cube n → Y → ℝ) (r : ℕ) (s : Cube n) : Set Y :=
  {y | ∀ J : Finset (Fin n), J.card ≤ r → winOK P J y s}

/-- 候选标签集的 `LocReconSet` 表述（`Track5b.LocReconSet`，逐窗语义闭包；不使用被禁用的
`Common.ReconSet`）：`y ∈ C_r(s)` 当且仅当 `s` 在标签 `y` 的类支撑的逐窗重构集里。 -/
theorem mem_localCand_iff_locReconSet (P : Cube n → Y → ℝ) (r : ℕ) (y : Y) (s : Cube n) :
    y ∈ localCand P r s ↔
      s ∈ Track5b.LocReconSet (classSupp P y) {J : Finset (Fin n) | J.card ≤ r} := by
  unfold localCand winOK classSupp Track5b.LocReconSet
  simp only [Set.mem_setOf_eq]

/-- 候选标签集的有限计数版本。 -/
noncomputable def candFinset (P : Cube n → Y → ℝ) (r : ℕ) (s : Cube n) : Finset Y :=
  Finset.univ.filter (fun y => y ∈ localCand P r s)

theorem mem_candFinset {P : Cube n → Y → ℝ} {r : ℕ} {s : Cube n} {y : Y} :
    y ∈ candFinset P r s ↔ ∀ J : Finset (Fin n), J.card ≤ r → winOK P J y s := by
  unfold candFinset
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- `B_r = ∑_s P_S(s) · log₂ |C_r(s)|`。 -/
noncomputable def localB (P : Cube n → Y → ℝ) (r : ℕ) : ℝ :=
  ∑ s : Cube n, rowMass P s * Real.logb 2 ((candFinset P r s).card : ℝ)

/-- 局部加性打分族：`a_y(s) = b_y + ∑_{|J|≤r} u_{J,y}(s_J)`，每个 `u_{J,y}` 只依赖窗口 `J`
上的坐标。 -/
def IsLocalScore (n r : ℕ) {Y : Type*} (a : Y → Cube n → ℝ) : Prop :=
  ∃ (b : Y → ℝ) (u : Finset (Fin n) → Y → Cube n → ℝ),
    (∀ J : Finset (Fin n), J.card ≤ r → ∀ y x x',
      (∀ i ∈ J, x i = x' i) → u J y x = u J y x') ∧
    ∀ y s, a y s = b y + ∑ J ∈ winFam n r, u J y s

/-- Softmax 的分母（配分函数）。 -/
noncomputable def zfun (a : Y → Cube n → ℝ) (s : Cube n) : ℝ := ∑ y, Real.exp (a y s)

/-- Softmax 归一化后的标签概率 `q_a(y|s)`。 -/
noncomputable def sm (a : Y → Cube n → ℝ) (y : Y) (s : Cube n) : ℝ :=
  Real.exp (a y s) / zfun a s

/-- 期望交叉熵（bit），按行分解。 -/
noncomputable def expCE (P : Cube n → Y → ℝ) (a : Y → Cube n → ℝ) : ℝ :=
  ∑ s : Cube n, rowMass P s * crossEntropy (fun y => P s y / rowMass P s) (fun y => sm a y s)

/-- 把交叉熵写成对 `P(s,y) log q(y|s)` 的双重求和（对偶形式）。 -/
noncomputable def dualCE (P : Cube n → Y → ℝ) (a : Y → Cube n → ℝ) : ℝ :=
  -∑ s : Cube n, ∑ y, P s y * Real.logb 2 (sm a y s)

/-- 局部加性 Softmax 的最优交叉熵下确界 `L_r^*`。 -/
noncomputable def Lstar (P : Cube n → Y → ℝ) (r : ℕ) : ℝ :=
  sInf {c : ℝ | ∃ a : Y → Cube n → ℝ, IsLocalScore n r a ∧ c = expCE P a}

end Defs

/-! ## 2. 基本引理 -/

section Basic

variable {n : ℕ} {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
variable {P : Cube n → Y → ℝ}

theorem rowMass_nonneg (hp : IsJointPMF P) (s : Cube n) : 0 ≤ rowMass P s :=
  Finset.sum_nonneg fun y _ => hp.nonneg s y

theorem rowMass_eq_zero_iff (hp : IsJointPMF P) (s : Cube n) :
    rowMass P s = 0 ↔ ∀ y, P s y = 0 := by
  unfold rowMass
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hp.nonneg s y)]
  constructor
  · intro h y
    exact h y (Finset.mem_univ y)
  · intro h y _
    exact h y

theorem rowMass_sum (hp : IsJointPMF P) : ∑ s : Cube n, rowMass P s = 1 :=
  hp.sum_eq_one

theorem rowMass_pos_of_pos (hp : IsJointPMF P) {s : Cube n} {y : Y} (h : 0 < P s y) :
    0 < rowMass P s :=
  lt_of_lt_of_le h (Finset.single_le_sum (f := fun y' => P s y')
    (fun j _ => hp.nonneg s j) (Finset.mem_univ y))

theorem exists_pos_of_rowMass_pos (hp : IsJointPMF P) {s : Cube n} (h : 0 < rowMass P s) :
    ∃ y, 0 < P s y := by
  by_contra hc
  push Not at hc
  have hzero : ∀ y, P s y = 0 := fun y => le_antisymm (hc y) (hp.nonneg s y)
  have : rowMass P s = 0 := by
    unfold rowMass
    exact Finset.sum_eq_zero fun y _ => hzero y
  linarith

/-! ### 2.1 窗口相容性的基本性质 -/

theorem winOK_self {J : Finset (Fin n)} {y : Y} {s : Cube n} (h : 0 < P s y) :
    winOK P J y s :=
  ⟨s, h, fun i _ => rfl⟩

theorem winOK_congr {J : Finset (Fin n)} {y : Y} {x x' : Cube n}
    (h : ∀ i ∈ J, x i = x' i) : winOK P J y x ↔ winOK P J y x' := by
  constructor
  · rintro ⟨s', hp, hag⟩
    exact ⟨s', hp, fun i hi => by rw [← h i hi]; exact hag i hi⟩
  · rintro ⟨s', hp, hag⟩
    exact ⟨s', hp, fun i hi => by rw [h i hi]; exact hag i hi⟩

theorem mem_localCand_of_pos {r : ℕ} {s : Cube n} {y : Y} (h : 0 < P s y) :
    y ∈ localCand P r s :=
  fun J _ => winOK_self h

theorem candFinset_card_pos (hp : IsJointPMF P) (r : ℕ) {s : Cube n}
    (h : 0 < rowMass P s) : 0 < (candFinset P r s).card := by
  obtain ⟨y, hy⟩ := exists_pos_of_rowMass_pos hp h
  exact Finset.card_pos.mpr ⟨y, mem_candFinset.mpr (mem_localCand_of_pos hy)⟩

theorem candFinset_card_le {r : ℕ} {s : Cube n} :
    (candFinset P r s).card ≤ Fintype.card Y :=
  Finset.card_le_univ _

/-- 正质量行的候选集非空，从而 `log₂ |C_r(s)| ≥ 0`。 -/
theorem card_candFinset_ge_one (hp : IsJointPMF P) (r : ℕ) {s : Cube n}
    (h : 0 < rowMass P s) : (1 : ℝ) ≤ ((candFinset P r s).card : ℝ) := by
  have hpos : 0 < (candFinset P r s).card := candFinset_card_pos hp r h
  exact_mod_cast hpos

/-! ### 2.2 Softmax 是概率分布 -/

theorem zfun_pos {a : Y → Cube n → ℝ} (s : Cube n) : 0 < zfun a s :=
  Finset.sum_pos (fun y _ => Real.exp_pos (a y s)) Finset.univ_nonempty

theorem zfun_ne_zero {a : Y → Cube n → ℝ} (s : Cube n) : zfun a s ≠ 0 :=
  (zfun_pos s).ne'

theorem zfun_eq {a : Y → Cube n → ℝ} (s : Cube n) :
    zfun a s = ∑ y, Real.exp (a y s) := rfl

theorem sm_pos {a : Y → Cube n → ℝ} (y : Y) (s : Cube n) : 0 < sm a y s :=
  div_pos (Real.exp_pos _) (zfun_pos s)

theorem sm_sum_eq_one {a : Y → Cube n → ℝ} (s : Cube n) : ∑ y, sm a y s = 1 := by
  unfold sm
  rw [← Finset.sum_div, zfun_eq]
  exact div_self (zfun_ne_zero s)

theorem sm_isPMF {a : Y → Cube n → ℝ} (s : Cube n) : IsPMF (fun y => sm a y s) where
  nonneg y := (sm_pos y s).le
  sum_eq_one := sm_sum_eq_one s

/-! ### 2.3 交叉熵的对偶形式 -/

theorem expCE_eq_dualCE {a : Y → Cube n → ℝ} (hp : IsJointPMF P) :
    expCE P a = dualCE P a := by
  unfold expCE dualCE crossEntropy
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hpos : rowMass P s = 0
  · have hzero : ∀ y, P s y = 0 := (rowMass_eq_zero_iff hp s).mp hpos
    simp [hpos, hzero]
  · have hpos' : 0 < rowMass P s :=
      lt_of_le_of_ne (rowMass_nonneg hp s) (Ne.symm hpos)
    have hcancel : ∀ y, rowMass P s * (P s y / rowMass P s) = P s y := by
      intro y
      rw [mul_comm, div_mul_cancel₀ (P s y) hpos]
    calc rowMass P s * (-∑ y, (P s y / rowMass P s) * Real.logb 2 (sm a y s))
        = -(rowMass P s * ∑ y, (P s y / rowMass P s) * Real.logb 2 (sm a y s)) := by
          rw [mul_neg]
      _ = -(∑ y, rowMass P s * ((P s y / rowMass P s) * Real.logb 2 (sm a y s))) := by
          rw [Finset.mul_sum]
      _ = -(∑ y, P s y * Real.logb 2 (sm a y s)) := by
          congr 1
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← mul_assoc, hcancel y]

/-- 单点的 `-log₂ q_a(y|s)` 展开：`-log₂ softmax = (ln Z - a_y(s)) / ln 2`。 -/
theorem neg_logb_sm {a : Y → Cube n → ℝ} (y : Y) (s : Cube n) :
    -Real.logb 2 (sm a y s) = (Real.log (zfun a s) - a y s) / Real.log 2 := by
  have hZ : 0 < zfun a s := zfun_pos s
  have hexp : 0 < Real.exp (a y s) := Real.exp_pos _
  unfold sm
  rw [Real.logb, Real.log_div hexp.ne' hZ.ne', Real.log_exp]
  ring

/-! ### 2.4 逐行条件分布 -/

theorem rowPMF (hp : IsJointPMF P) {s : Cube n} (hpos : 0 < rowMass P s) :
    IsPMF (fun y => P s y / rowMass P s) where
  nonneg y := div_nonneg (hp.nonneg s y) hpos.le
  sum_eq_one := by
    rw [← Finset.sum_div]
    exact div_self hpos.ne'

/-! ### 2.5 下界（Gibbs 不等式）：`H(Y|S) ≤ E[-log₂ q]` -/

theorem condEntropy_le_expCE (hp : IsJointPMF P) (a : Y → Cube n → ℝ) :
    condEntropy P ≤ expCE P a := by
  rw [MathlibEnv.Entropy.condEntropy_eq_sum_mul_entropy hp]
  unfold expCE
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases h0 : rowMass P s = 0
  · show rowMass P s * entropy (fun y => P s y / rowMass P s) ≤
      rowMass P s * crossEntropy (fun y => P s y / rowMass P s) (fun y => sm a y s)
    rw [h0]
    simp
  · have hpos : 0 < rowMass P s := lt_of_le_of_ne (rowMass_nonneg hp s) (Ne.symm h0)
    exact mul_le_mul_of_nonneg_left
      (entropy_le_crossEntropy _ _ (rowPMF hp hpos) (sm_isPMF s) (fun y _ => sm_pos y s))
      hpos.le

/-! ## 3. 掩码预测器：`M → ∞` 的极限 -/

section Mask

/-- 不良窗口数：`#{J : |J| ≤ r, s_J 与 y 不相容}`。 -/
noncomputable def maskCount (P : Cube n → Y → ℝ) (r : ℕ) (y : Y) (s : Cube n) : ℕ :=
  ((winFam n r).filter (fun J => ¬ winOK P J y s)).card

/-- 掩码打分：每个局部不相容窗口扣 `M` 分。 -/
noncomputable def maskScore (P : Cube n → Y → ℝ) (r M : ℕ) (y : Y) (s : Cube n) : ℝ :=
  -((M : ℝ) * (maskCount P r y s : ℝ))

theorem maskScore_eq_sum (P : Cube n → Y → ℝ) (r M : ℕ) (y : Y) (s : Cube n) :
    maskScore P r M y s =
      -((M : ℝ) * ∑ J ∈ winFam n r, (if winOK P J y s then (0 : ℝ) else 1)) := by
  have hcard : (maskCount P r y s : ℝ) =
      ∑ J ∈ winFam n r, (if winOK P J y s then (0 : ℝ) else 1) := by
    unfold maskCount
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases h : winOK P J y s <;> simp [h]
  unfold maskScore
  rw [hcard]

/-- 候选标签的打分为 `0`：所有窗口都相容。 -/
theorem maskScore_eq_zero_of_mem {r M : ℕ} {s : Cube n} {y : Y}
    (hy : y ∈ candFinset P r s) : maskScore P r M y s = 0 := by
  rw [maskScore_eq_sum]
  have hsum : ∑ J ∈ winFam n r, (if winOK P J y s then (0 : ℝ) else 1) = 0 := by
    refine Finset.sum_eq_zero fun J hJ => ?_
    rw [if_pos (mem_candFinset.mp hy J (mem_winFam.mp hJ))]
  rw [hsum, mul_zero, neg_zero]

/-- 非候选标签至少被一个窗口扣分，打分 `≤ -M`。 -/
theorem maskScore_le_neg_of_not_mem {r M : ℕ} {s : Cube n} {y : Y}
    (hy : y ∉ candFinset P r s) : maskScore P r M y s ≤ -(M : ℝ) := by
  have hex : ∃ J : Finset (Fin n), J ∈ winFam n r ∧ ¬ winOK P J y s := by
    by_contra h
    push Not at h
    exact hy (mem_candFinset.mpr fun J hJ => h J (mem_winFam.mpr hJ))
  obtain ⟨J, hJ, hnot⟩ := hex
  have hcard : 1 ≤ maskCount P r y s := by
    unfold maskCount
    exact Finset.card_pos.mpr ⟨J, by rw [Finset.mem_filter]; exact ⟨hJ, hnot⟩⟩
  have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hmul : ((M : ℝ) * 1) ≤ (M : ℝ) * (maskCount P r y s : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hM
  unfold maskScore
  linarith

/-- `Z_s = ∑_y exp(掩码打分) ≤ |C_r(s)| + |Y| e^{-M}`。 -/
theorem mask_zfun_le {r M : ℕ} (s : Cube n) :
    zfun (maskScore P r M) s ≤
      ((candFinset P r s).card : ℝ) + (Fintype.card Y : ℝ) * Real.exp (-(M : ℝ)) := by
  have he : (0 : ℝ) ≤ Real.exp (-(M : ℝ)) := (Real.exp_pos _).le
  have hterm : ∀ y ∈ (Finset.univ : Finset Y),
      Real.exp (maskScore P r M y s) ≤
        if y ∈ candFinset P r s then (1 : ℝ) else Real.exp (-(M : ℝ)) := by
    intro y _
    by_cases hy : y ∈ candFinset P r s
    · rw [if_pos hy, maskScore_eq_zero_of_mem hy, Real.exp_zero]
    · rw [if_neg hy]
      exact Real.exp_le_exp.mpr (maskScore_le_neg_of_not_mem hy)
  have hsum : zfun (maskScore P r M) s ≤
      ∑ y : Y, (if y ∈ candFinset P r s then (1 : ℝ) else Real.exp (-(M : ℝ))) := by
    rw [zfun_eq]
    exact Finset.sum_le_sum hterm
  have hkey : ∀ y : Y,
      (if y ∈ candFinset P r s then (1 : ℝ) else Real.exp (-(M : ℝ))) =
        Real.exp (-(M : ℝ)) +
          (if y ∈ candFinset P r s then (1 - Real.exp (-(M : ℝ))) else 0) := by
    intro y
    by_cases hy : y ∈ candFinset P r s <;> simp [hy]
  have hcalc : ∑ y : Y, (if y ∈ candFinset P r s then (1 : ℝ) else Real.exp (-(M : ℝ))) =
      (Fintype.card Y : ℝ) * Real.exp (-(M : ℝ)) +
        ((candFinset P r s).card : ℝ) * (1 - Real.exp (-(M : ℝ))) := by
    rw [Finset.sum_congr rfl fun y _ => hkey y, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · rw [← Finset.sum_filter]
      have hfilter : (Finset.univ.filter (fun y : Y => y ∈ candFinset P r s)) =
          candFinset P r s := by
        ext y
        simp
      rw [hfilter, Finset.sum_const, nsmul_eq_mul]
  have hcardY : ((candFinset P r s).card : ℝ) ≤ (Fintype.card Y : ℝ) := by
    exact_mod_cast candFinset_card_le (P := P) (r := r) (s := s)
  have hcard0 : (0 : ℝ) ≤ ((candFinset P r s).card : ℝ) := Nat.cast_nonneg _
  rw [hcalc] at hsum
  nlinarith

/-- 初等不等式 `log₂ (1+t) ≤ t / ln 2`（`t ≥ 0`）。 -/
theorem logb2_one_add_le (t : ℝ) (ht : 0 ≤ t) :
    Real.logb 2 (1 + t) ≤ t / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < 1 + t := by linarith
  have h1 : Real.log (1 + t) ≤ t := by
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  rw [Real.logb]
  exact div_le_div_of_nonneg_right h1 hlog2.le

/-- 正质量行的配分函数对数上界。 -/
theorem mask_row_bound (hp : IsJointPMF P) {r M : ℕ} {s : Cube n}
    (hpos : 0 < rowMass P s) :
    Real.logb 2 (zfun (maskScore P r M) s) ≤
      Real.logb 2 ((candFinset P r s).card : ℝ) +
        (Fintype.card Y : ℝ) * Real.exp (-(M : ℝ)) / Real.log 2 := by
  set t : ℝ := (Fintype.card Y : ℝ) * Real.exp (-(M : ℝ)) with ht
  have ht0 : 0 ≤ t := by
    rw [ht]
    positivity
  have hZpos : 0 < zfun (maskScore P r M) s := zfun_pos s
  have hc1 : (1 : ℝ) ≤ ((candFinset P r s).card : ℝ) := card_candFinset_ge_one hp r hpos
  have hcpos : (0 : ℝ) < ((candFinset P r s).card : ℝ) := lt_of_lt_of_le one_pos hc1
  have hZle : zfun (maskScore P r M) s ≤ ((candFinset P r s).card : ℝ) * (1 + t) := by
    have h1 := mask_zfun_le (P := P) (r := r) (M := M) s
    rw [ht]
    nlinarith
  calc Real.logb 2 (zfun (maskScore P r M) s)
      ≤ Real.logb 2 (((candFinset P r s).card : ℝ) * (1 + t)) :=
        Real.logb_le_logb_of_le (by norm_num) hZpos hZle
    _ = Real.logb 2 ((candFinset P r s).card : ℝ) + Real.logb 2 (1 + t) :=
        Real.logb_mul hcpos.ne' (by positivity)
    _ ≤ Real.logb 2 ((candFinset P r s).card : ℝ) + t / Real.log 2 := by
        linarith [logb2_one_add_le t ht0]

/-- 掩码预测器的交叉熵恒等式：对偶形式只剩下配分函数项（支撑上的打分全为 `0`）。 -/
theorem mask_dualCE_eq (hp : IsJointPMF P) (r M : ℕ) :
    dualCE P (maskScore P r M) =
      ∑ s : Cube n, rowMass P s * Real.logb 2 (zfun (maskScore P r M) s) := by
  have hsupp : ∀ s : Cube n, ∑ y, P s y * maskScore P r M y s = 0 := by
    intro s
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hp0 : P s y = 0
    · simp [hp0]
    · have hpos : 0 < P s y := lt_of_le_of_ne (hp.nonneg s y) (Ne.symm hp0)
      rw [maskScore_eq_zero_of_mem (mem_candFinset.mpr (mem_localCand_of_pos hpos)), mul_zero]
  unfold dualCE
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_neg_distrib]
  have hterm : ∀ y : Y, -(P s y * Real.logb 2 (sm (maskScore P r M) y s)) =
      P s y * ((Real.log (zfun (maskScore P r M) s) - maskScore P r M y s) /
        Real.log 2) := by
    intro y
    rw [← mul_neg, neg_logb_sm]
  rw [Finset.sum_congr rfl fun y _ => hterm y]
  calc ∑ y, P s y * ((Real.log (zfun (maskScore P r M) s) - maskScore P r M y s) /
        Real.log 2)
      = ∑ y, (P s y * (Real.log (zfun (maskScore P r M) s) - maskScore P r M y s)) *
          (Real.log 2)⁻¹ := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [div_eq_mul_inv]
        ring
    _ = (∑ y, P s y * (Real.log (zfun (maskScore P r M) s) - maskScore P r M y s)) *
          (Real.log 2)⁻¹ := by
        rw [Finset.sum_mul]
    _ = (Real.log (zfun (maskScore P r M) s) * ∑ y, P s y -
          ∑ y, P s y * maskScore P r M y s) * (Real.log 2)⁻¹ := by
        congr 1
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib]
        congr 1
        · rw [mul_comm (Real.log (zfun (maskScore P r M) s)) (∑ y, P s y), Finset.sum_mul]
    _ = (Real.log (zfun (maskScore P r M) s) * ∑ y, P s y) * (Real.log 2)⁻¹ := by
        rw [hsupp s, sub_zero]
    _ = rowMass P s * Real.logb 2 (zfun (maskScore P r M) s) := by
        unfold rowMass Real.logb
        rw [div_eq_mul_inv]
        ring

/-- 掩码打分属于局部加性打分类（每个窗口的扣分只依赖该窗口上的坐标）。 -/
theorem mask_isLocalScore (P : Cube n → Y → ℝ) (r M : ℕ) :
    IsLocalScore n r (maskScore P r M) := by
  refine ⟨fun _ => 0,
    fun J y s => if J ∈ winFam n r then -((M : ℝ) * (if winOK P J y s then 0 else 1)) else 0,
    ?_, ?_⟩
  · intro J hJ y x x' hag
    have hwin : winOK P J y x ↔ winOK P J y x' := winOK_congr hag
    have hmem : J ∈ winFam n r := mem_winFam.mpr hJ
    dsimp only
    rw [if_pos hmem, if_pos hmem]
    by_cases hx : winOK P J y x
    · rw [if_pos hx, if_pos (hwin.mp hx)]
    · rw [if_neg hx, if_neg (fun h => hx (hwin.mpr h))]
  · intro y s
    rw [zero_add]
    have h1 : ∑ J ∈ winFam n r,
          (if J ∈ winFam n r then -((M : ℝ) * (if winOK P J y s then 0 else 1)) else 0) =
        ∑ J ∈ winFam n r, -((M : ℝ) * (if winOK P J y s then 0 else 1)) := by
      refine Finset.sum_congr rfl fun J hJ => ?_
      rw [if_pos hJ]
    rw [h1]
    have h2 : ∑ J ∈ winFam n r, -((M : ℝ) * (if winOK P J y s then 0 else 1)) =
        -((M : ℝ) * ∑ J ∈ winFam n r, (if winOK P J y s then 0 else 1)) := by
      rw [Finset.sum_neg_distrib, Finset.mul_sum]
    rw [h2]
    exact maskScore_eq_sum P r M y s

/-- 掩码预测器的期望交叉熵上界：`B_r + |Y| e^{-M} / ln 2`。 -/
theorem mask_expCE_le (hp : IsJointPMF P) (r M : ℕ) :
    expCE P (maskScore P r M) ≤
      localB P r + (Fintype.card Y : ℝ) * Real.exp (-(M : ℝ)) / Real.log 2 := by
  rw [expCE_eq_dualCE hp, mask_dualCE_eq hp]
  unfold localB
  have hstep : ∑ s : Cube n, rowMass P s * Real.logb 2 (zfun (maskScore P r M) s) ≤
      ∑ s : Cube n, rowMass P s *
        (Real.logb 2 ((candFinset P r s).card : ℝ) +
          (Fintype.card Y : ℝ) * Real.exp (-(M : ℝ)) / Real.log 2) := by
    refine Finset.sum_le_sum fun s _ => ?_
    by_cases h0 : rowMass P s = 0
    · rw [h0]
      simp
    · have hpos : 0 < rowMass P s := lt_of_le_of_ne (rowMass_nonneg hp s) (Ne.symm h0)
      exact mul_le_mul_of_nonneg_left (mask_row_bound hp hpos) hpos.le
  refine le_trans hstep ?_
  have hsplit : ∑ s : Cube n, rowMass P s *
        (Real.logb 2 ((candFinset P r s).card : ℝ) +
          (Fintype.card Y : ℝ) * Real.exp (-(M : ℝ)) / Real.log 2) =
      (∑ s : Cube n, rowMass P s * Real.logb 2 ((candFinset P r s).card : ℝ)) +
        (∑ s : Cube n, rowMass P s) *
          ((Fintype.card Y : ℝ) * Real.exp (-(M : ℝ)) / Real.log 2) := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, Finset.sum_mul]
  rw [hsplit, rowMass_sum hp, one_mul]

end Mask

/-! ## 4. `sInf` 指数收敛与技术引理 -/

/-- 对任意 `c ≥ 0`、`ε > 0`，可取 `M` 使 `c e^{-M} / ln 2 ≤ ε`。 -/
theorem exists_exp_neg_le (c : ℝ) (hc : 0 ≤ c) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, c * Real.exp (-(M : ℝ)) / Real.log 2 ≤ ε := by
  by_cases hc0 : c = 0
  · refine ⟨0, ?_⟩
    rw [hc0]
    simp only [zero_mul, zero_div]
    exact hε.le
  · have hlim : Filter.Tendsto (fun M : ℕ => c * Real.exp (-(M : ℝ)) / Real.log 2)
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun M : ℕ => ((M : ℝ))) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop
      have h2 : Filter.Tendsto (fun M : ℕ => -(M : ℝ)) Filter.atTop Filter.atBot := by
        rw [Filter.tendsto_atTop_atBot]
        intro b
        obtain ⟨i, hi⟩ := exists_nat_ge (-b)
        refine ⟨i, fun a ha => ?_⟩
        have hcast : (i : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
        linarith
      have h3 : Filter.Tendsto (fun M : ℕ => Real.exp (-(M : ℝ))) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp h2
      simpa using (h3.const_mul c).div_const (Real.log 2)
    have hev : ∀ᶠ M : ℕ in Filter.atTop,
        c * Real.exp (-(M : ℝ)) / Real.log 2 < ε :=
      (tendsto_order.1 hlim).2 ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
    exact ⟨N, (hN N (le_refl N)).le⟩

/-! ## 5. 主定理 -/

/-- 常值零打分是局部加性打分（保证 `L_r^*` 的下确界集合非空）。 -/
theorem isLocalScore_zero (n r : ℕ) :
    IsLocalScore n r (fun (_ : Y) (_ : Cube n) => (0 : ℝ)) := by
  refine ⟨fun _ => 0, fun _ _ _ => 0, ?_, ?_⟩
  · intro J _ y x x' _
    rfl
  · intro y s
    simp

/-- 下界：`H_P(Y|S) ≤ L_r^*`。 -/
theorem condEntropy_le_Lstar (hp : IsJointPMF P) (r : ℕ) :
    condEntropy P ≤ Lstar P r := by
  unfold Lstar
  refine le_csInf ?_ ?_
  · exact ⟨expCE P (fun _ _ => 0), fun _ _ => 0, isLocalScore_zero n r, rfl⟩
  · rintro c ⟨a, ha, rfl⟩
    exact condEntropy_le_expCE hp a

/-- 上界：`L_r^* ≤ B_r`（掩码预测器 `M → ∞` 的极限）。 -/
theorem Lstar_le_localB (hp : IsJointPMF P) (r : ℕ) : Lstar P r ≤ localB P r := by
  have hne : {c : ℝ | ∃ a : Y → Cube n → ℝ, IsLocalScore n r a ∧ c = expCE P a}.Nonempty :=
    ⟨expCE P (fun _ _ => 0), fun _ _ => 0, isLocalScore_zero n r, rfl⟩
  have hbdd : BddBelow {c : ℝ | ∃ a : Y → Cube n → ℝ, IsLocalScore n r a ∧ c = expCE P a} :=
    ⟨condEntropy P, by rintro c ⟨a, ha, rfl⟩; exact condEntropy_le_expCE hp a⟩
  unfold Lstar
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  obtain ⟨M, hM⟩ := exists_exp_neg_le (Fintype.card Y : ℝ) (Nat.cast_nonneg _) ε hε
  have hmem : expCE P (maskScore P r M) ∈
      {c : ℝ | ∃ a : Y → Cube n → ℝ, IsLocalScore n r a ∧ c = expCE P a} :=
    ⟨maskScore P r M, mask_isLocalScore P r M, rfl⟩
  have h1 : sInf {c : ℝ | ∃ a : Y → Cube n → ℝ, IsLocalScore n r a ∧ c = expCE P a} ≤
      expCE P (maskScore P r M) := csInf_le hbdd hmem
  have h2 : expCE P (maskScore P r M) ≤ localB P r + ε := by
    have h3 := mask_expCE_le hp r M
    linarith
  linarith

/-- **D1 主定理（精确版）**：`H_P(Y|S) ≤ L_r^* ≤ B_r`。 -/
theorem d1_mask_bound_sharp (hp : IsJointPMF P) (r : ℕ) :
    condEntropy P ≤ Lstar P r ∧ Lstar P r ≤ localB P r :=
  ⟨condEntropy_le_Lstar hp r, Lstar_le_localB hp r⟩

/-- **D1 主定理（题书形式）**：`H_P(Y|S) ≤ L_r^* ≤ H_P(Y|S) + B_r`。 -/
theorem d1_mask_bound (hp : IsJointPMF P) (r : ℕ) :
    condEntropy P ≤ Lstar P r ∧ Lstar P r ≤ condEntropy P + localB P r := by
  obtain ⟨h1, h2⟩ := d1_mask_bound_sharp hp r
  have h3 : 0 ≤ condEntropy P := MathlibEnv.Entropy.condEntropy_nonneg hp
  exact ⟨h1, le_trans h2 (by linarith)⟩

end Basic

/-! ## 6. 反例对照：三位奇偶 vs 三位多数 -/

section Counterexample

/-- 三位奇偶任务。 -/
def parity3 (s : Cube 3) : Bool := Bool.xor (Bool.xor (s 0) (s 1)) (s 2)

/-- 三位多数任务。 -/
def majority3 (s : Cube 3) : Bool := (s 0 && s 1) || (s 0 && s 2) || (s 1 && s 2)

/-- 确定性任务 `f` 的联合表：输入均匀、标签由 `f` 给出。 -/
noncomputable def detP (f : Cube 3 → Bool) : Cube 3 → Bool → ℝ :=
  fun s y => if f s = y then (1 / 8 : ℝ) else 0

theorem detP_nonneg (f : Cube 3 → Bool) (s : Cube 3) (y : Bool) : 0 ≤ detP f s y := by
  unfold detP
  split_ifs <;> norm_num

theorem detP_pos_iff (f : Cube 3 → Bool) (s : Cube 3) (y : Bool) :
    0 < detP f s y ↔ f s = y := by
  unfold detP
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => by norm_num⟩
  · exact ⟨fun h' => absurd h' (by norm_num), fun h' => absurd h' h⟩

theorem detP_rowMass (f : Cube 3 → Bool) (s : Cube 3) : rowMass (detP f) s = 1 / 8 := by
  unfold rowMass
  rw [Fintype.sum_bool]
  unfold detP
  cases h : f s <;> simp [h]

theorem detP_isJointPMF (f : Cube 3 → Bool) : IsJointPMF (detP f) := by
  refine ⟨detP_nonneg f, ?_⟩
  calc ∑ s : Cube 3, ∑ y : Bool, detP f s y = ∑ _s : Cube 3, (1 / 8 : ℝ) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        simpa only [rowMass] using detP_rowMass f s
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul]
        norm_num

theorem winOK_detP (f : Cube 3 → Bool) (J : Finset (Fin 3)) (y : Bool) (s : Cube 3) :
    winOK (detP f) J y s ↔ ∃ s' : Cube 3, f s' = y ∧ ∀ i ∈ J, s i = s' i := by
  unfold winOK
  constructor
  · rintro ⟨s', hp, hag⟩
    exact ⟨s', (detP_pos_iff f s' y).mp hp, hag⟩
  · rintro ⟨s', hf, hag⟩
    exact ⟨s', (detP_pos_iff f s' y).mpr hf, hag⟩

theorem mem_candFinset_detP (f : Cube 3 → Bool) (s : Cube 3) (y : Bool) :
    y ∈ candFinset (detP f) 1 s ↔
      ∀ J : Finset (Fin 3), J.card ≤ 1 →
        ∃ s' : Cube 3, f s' = y ∧ ∀ i ∈ J, s i = s' i := by
  rw [mem_candFinset]
  constructor
  · intro h J hJ
    exact (winOK_detP f J y s).mp (h J hJ)
  · intro h J hJ
    exact (winOK_detP f J y s).mpr (h J hJ)

theorem cand_detP_parity3 : ∀ (s : Cube 3) (y : Bool),
    y ∈ candFinset (detP parity3) 1 s := by
  have h : ∀ (s : Cube 3) (y : Bool), ∀ J : Finset (Fin 3), J.card ≤ 1 →
      ∃ s' : Cube 3, parity3 s' = y ∧ ∀ i ∈ J, s i = s' i := by decide
  intro s y
  rw [mem_candFinset_detP]
  exact h s y

theorem cand_detP_majority3 : ∀ (s : Cube 3) (y : Bool),
    y ∈ candFinset (detP majority3) 1 s := by
  have h : ∀ (s : Cube 3) (y : Bool), ∀ J : Finset (Fin 3), J.card ≤ 1 →
      ∃ s' : Cube 3, majority3 s' = y ∧ ∀ i ∈ J, s i = s' i := by decide
  intro s y
  rw [mem_candFinset_detP]
  exact h s y

theorem card_cand_detP (f : Cube 3 → Bool)
    (h : ∀ (s : Cube 3) (y : Bool), y ∈ candFinset (detP f) 1 s) (s : Cube 3) :
    (candFinset (detP f) 1 s).card = 2 := by
  have huniv : candFinset (detP f) 1 s = Finset.univ := by
    ext y
    simp [h s y]
  rw [huniv, Finset.card_univ, Fintype.card_bool]

theorem localB_detP_eq_one (f : Cube 3 → Bool)
    (h : ∀ (s : Cube 3) (y : Bool), y ∈ candFinset (detP f) 1 s) :
    localB (detP f) 1 = 1 := by
  unfold localB
  have hterm : ∀ s : Cube 3,
      rowMass (detP f) s * Real.logb 2 ((candFinset (detP f) 1 s).card : ℝ) = 1 / 8 := by
    intro s
    rw [card_cand_detP f h s, detP_rowMass f s]
    have h2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [h2, Real.logb_self_eq_one (by norm_num)]
    norm_num
  calc ∑ s : Cube 3, rowMass (detP f) s * Real.logb 2 ((candFinset (detP f) 1 s).card : ℝ)
      = ∑ _s : Cube 3, (1 / 8 : ℝ) := Finset.sum_congr rfl fun s _ => hterm s
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul]
        norm_num

/-- **反例对照 (a)**：三位奇偶与三位多数任务的 `B_1` 都等于 `1`（一阶窗口下每个类别都扩张
到全部 8 个点，故候选标签集大小恒为 2）。 -/
theorem d1_counterexample_B1 :
    localB (detP parity3) 1 = 1 ∧ localB (detP majority3) 1 = 1 :=
  ⟨localB_detP_eq_one parity3 cand_detP_parity3,
   localB_detP_eq_one majority3 cand_detP_majority3⟩

/-! ### 6.1 一阶局部加性打分的仿射形式 -/

/-- `|J| ≤ 1` 的窗口族只有空集与三个单点窗口。 -/
theorem winFam_three_one :
    winFam 3 1 = ({∅, {0}, {1}, {2}} : Finset (Finset (Fin 3))) := by
  decide

/-- 在 `winFam 3 1` 上求和展开为四项。 -/
theorem sum_winFam_three_one (f : Finset (Fin 3) → ℝ) :
    ∑ J ∈ winFam 3 1, f J = f ∅ + f {0} + f {1} + f {2} := by
  rw [winFam_three_one]
  simp [Finset.sum_insert]
  ring

/-- `Fin 3` 求和展开。 -/
theorem sum_univ_three (g : Fin 3 → ℝ) : ∑ i : Fin 3, g i = g 0 + g 1 + g 2 :=
  Fin.sum_univ_three g

/-- 一阶局部加性打分族的标签差是立方体上的仿射函数。 -/
theorem localScore_affine {a : Bool → Cube 3 → ℝ} (ha : IsLocalScore 3 1 a) :
    ∃ (c : ℝ) (u : Fin 3 → ℝ), ∀ s : Cube 3,
      a true s - a false s = c + ∑ i : Fin 3, u i * (if s i then (1 : ℝ) else 0) := by
  obtain ⟨b, u0, hloc, hform⟩ := ha
  have hsingle : ∀ (i : Fin 3) (y : Bool) (s : Cube 3),
      u0 {i} y s = if s i then u0 {i} y (fun _ => true) else u0 {i} y (fun _ => false) := by
    intro i y s
    by_cases h : s i = true
    · have hag : ∀ j ∈ ({i} : Finset (Fin 3)), s j = (fun _ => true : Cube 3) j := by
        intro j hj
        rw [Finset.mem_singleton.mp hj]
        exact h
      rw [hloc {i} (by simp) y s (fun _ => true) hag, if_pos h]
    · have hfalse : s i = false := by cases hs : s i <;> simp_all
      have hag : ∀ j ∈ ({i} : Finset (Fin 3)), s j = (fun _ => false : Cube 3) j := by
        intro j hj
        rw [Finset.mem_singleton.mp hj]
        exact hfalse
      rw [hloc {i} (by simp) y s (fun _ => false) hag, if_neg h]
  refine ⟨b true - b false + (u0 ∅ true (fun _ => false) - u0 ∅ false (fun _ => false)) +
      ∑ i : Fin 3, (u0 {i} true (fun _ => false) - u0 {i} false (fun _ => false)),
    fun i => (u0 {i} true (fun _ => true) - u0 {i} false (fun _ => true)) -
      (u0 {i} true (fun _ => false) - u0 {i} false (fun _ => false)), ?_⟩
  intro s
  have hnil : ∀ y : Bool, u0 ∅ y s = u0 ∅ y (fun _ => false) := by
    intro y
    refine hloc ∅ (by simp) y s (fun _ => false) (fun i hi => ?_)
    simp at hi
  rw [hform true s, hform false s]
  rw [sum_winFam_three_one (fun J => u0 J true s),
    sum_winFam_three_one (fun J => u0 J false s)]
  rw [hsingle 0 true s, hsingle 0 false s, hsingle 1 true s, hsingle 1 false s,
    hsingle 2 true s, hsingle 2 false s, hnil true, hnil false]
  rw [sum_univ_three (fun i => u0 {i} true (fun _ => false) - u0 {i} false (fun _ => false)),
    sum_univ_three (fun i => ((u0 {i} true (fun _ => true) - u0 {i} false (fun _ => true)) -
      (u0 {i} true (fun _ => false) - u0 {i} false (fun _ => false))) *
        (if s i then (1 : ℝ) else 0))]
  cases h0 : s 0 <;> cases h1 : s 1 <;> cases h2 : s 2 <;> simp [h0, h1, h2] <;> ring

/-! ### 6.2 奇偶任务不能被一阶局部加性打分严格分离 -/

/-- 单点支撑的立方体点（第 `i` 位为真，其余为假）。 -/
def pt1 (i : Fin 3) : Cube 3 := fun j => if j = i then true else false

/-- 双点支撑的立方体点（第 `i` 位为假，其余为真）。 -/
def pt2 (i : Fin 3) : Cube 3 := fun j => if j = i then false else true

theorem parity3_zero : parity3 (fun _ => false) = false := by decide

theorem parity3_one : parity3 (fun _ => true) = true := by decide

theorem parity3_pt1 (i : Fin 3) : parity3 (pt1 i) = true := by
  fin_cases i <;> decide

theorem parity3_pt2 (i : Fin 3) : parity3 (pt2 i) = false := by
  fin_cases i <;> decide

/-- **反例对照 (b-奇偶)**：奇偶任务不能由一阶局部加性联合 Softmax 严格分离
（任何一阶打分在某点把正确标签排到不超过错误标签）。 -/
theorem parity3_no_strict_separation :
    ¬ ∃ a : Bool → Cube 3 → ℝ, IsLocalScore 3 1 a ∧
      (∀ s : Cube 3, parity3 s = true → a false s < a true s) ∧
      (∀ s : Cube 3, parity3 s = false → a true s < a false s) := by
  rintro ⟨a, ha, hpos, hneg⟩
  obtain ⟨c, u, haff⟩ := localScore_affine ha
  have hval0 : a true (fun _ => false) - a false (fun _ => false) = c := by
    rw [haff (fun _ => false)]
    simp
  have hval1 : ∀ i : Fin 3, a true (pt1 i) - a false (pt1 i) = c + u i := by
    intro i
    rw [haff (pt1 i)]
    have hs : ∑ j : Fin 3, u j * (if pt1 i j then (1 : ℝ) else 0) = u i := by
      fin_cases i <;> simp [pt1, sum_univ_three] <;> ring
    rw [hs]
  have hval2 : ∀ i : Fin 3,
      a true (pt2 i) - a false (pt2 i) = c + (u 0 + u 1 + u 2 - u i) := by
    intro i
    rw [haff (pt2 i)]
    have hs : ∑ j : Fin 3, u j * (if pt2 i j then (1 : ℝ) else 0) = u 0 + u 1 + u 2 - u i := by
      fin_cases i <;> simp [pt2, sum_univ_three] <;> ring
    rw [hs]
  have hval3 : a true (fun _ => true) - a false (fun _ => true) = c + (u 0 + u 1 + u 2) := by
    rw [haff (fun _ => true)]
    simp only [if_true, mul_one]
    rw [sum_univ_three]
  have hc : c < 0 := by
    have h := hneg (fun _ => false) parity3_zero
    linarith [hval0]
  have hui : ∀ i : Fin 3, -c < u i := by
    intro i
    have h := hpos (pt1 i) (parity3_pt1 i)
    linarith [hval1 i]
  have hui2 : ∀ i : Fin 3, u 0 + u 1 + u 2 - u i < -c := by
    intro i
    have h := hneg (pt2 i) (parity3_pt2 i)
    linarith [hval2 i]
  have hS : -c < u 0 + u 1 + u 2 := by
    have h := hpos (fun _ => true) parity3_one
    linarith [hval3]
  have hA := hui 0
  have hB := hui 1
  have hC := hui 2
  have hD := hui2 0
  have hE := hui2 1
  have hF := hui2 2
  linarith

/-! ### 6.3 多数任务可被一阶局部加性打分严格分离 -/

/-- 整数票数 `σ(s_0)+σ(s_1)+σ(s_2)`，其中 `σ(true)=1, σ(false)=-1`。 -/
def voteZ (s : Cube 3) : ℤ :=
  (if s 0 then 1 else -1) + (if s 1 then 1 else -1) + (if s 2 then 1 else -1)

theorem majority3_iff_voteZ : ∀ s : Cube 3, majority3 s = true ↔ 0 < voteZ s := by
  decide

theorem majority3_false_iff_voteZ : ∀ s : Cube 3, majority3 s = false ↔ voteZ s < 0 := by
  decide

/-- 实数票数。 -/
noncomputable def voteR (s : Cube 3) : ℝ := ((voteZ s : ℤ) : ℝ)

/-- 多数任务的一阶打分：正确类得分 `+票数`，错误类得分 `-票数`。 -/
noncomputable def majScore (y : Bool) (s : Cube 3) : ℝ :=
  (if y = true then (1 : ℝ) else -1) * voteR s

/-- 单点窗口上的符号。 -/
noncomputable def sigmaR (b : Bool) : ℝ := if b = true then (1 : ℝ) else -1

theorem sum_sigmaR (s : Cube 3) : sigmaR (s 0) + sigmaR (s 1) + sigmaR (s 2) = voteR s := by
  unfold sigmaR voteR voteZ
  split_ifs <;> norm_num

/-- `majScore` 属于一阶局部加性打分类。 -/
theorem majScore_isLocalScore : IsLocalScore 3 1 majScore := by
  refine ⟨fun _ => 0, fun J y s =>
    if J.card = 1 then (∑ i ∈ J, sigmaR (s i)) * (if y = true then (1 : ℝ) else -1) else 0,
    ?_, ?_⟩
  · intro J hJ y x x' hag
    by_cases hc : J.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
      simp only [Finset.card_singleton, Finset.sum_singleton,
        hag i (Finset.mem_singleton_self i)]
    · simp [hc]
  · intro y s
    rw [zero_add,
      sum_winFam_three_one (fun J =>
        if J.card = 1 then (∑ i ∈ J, sigmaR (s i)) * (if y = true then (1 : ℝ) else -1) else 0)]
    simp only [Finset.card_empty, Finset.card_singleton, Nat.reduceEqDiff, if_true, if_false,
      Finset.sum_singleton, add_zero]
    unfold majScore
    rw [← sum_sigmaR s]
    ring

/-- **反例对照 (b-多数)**：多数任务存在一阶局部加性打分的严格分离（正确标签得分严格更大）。 -/
theorem majority3_degree_one_separable :
    ∃ a : Bool → Cube 3 → ℝ, IsLocalScore 3 1 a ∧
      ∀ s : Cube 3, a (!(majority3 s)) s < a (majority3 s) s := by
  refine ⟨majScore, majScore_isLocalScore, ?_⟩
  intro s
  have hsum := sum_sigmaR s
  cases h : majority3 s
  · have hv : voteZ s < 0 := (majority3_false_iff_voteZ s).mp h
    have hvR : voteR s < 0 := by
      unfold voteR
      exact_mod_cast hv
    simp only [h, Bool.not_false]
    unfold majScore
    norm_num
    linarith
  · have hv : 0 < voteZ s := (majority3_iff_voteZ s).mp h
    have hvR : 0 < voteR s := by
      unfold voteR
      exact_mod_cast hv
    simp only [h, Bool.not_true]
    unfold majScore
    norm_num
    linarith

end Counterexample

end MathlibEnv.V4
