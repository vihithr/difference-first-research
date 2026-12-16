/-
# MathlibEnv.V6.Core

V6 **冻结接口**（并行派工前锁定）。本文件只做三件事：

1. **统一入口**：把 V6 各模块要复用的 V4 / V5 / Kiro 模块集中 import，避免各模块自行猜路径；
2. **字面形式钉住**：用 `iface_*` 定理把被复用声明的**完整类型**逐字重述一遍（证明是
   `:= @原名`，故一旦上游签名变化，本文件编译失败，而不是派工后才发现）。这些是接口钉，
   **不是**研究结果，统计产量时单列；
3. **新增共享定义**：C 线（切割价格）与 Q7（差分联合分布）共用的 `Side` / `sgn` / `chi` /
   `cutPrice` / `cutMoment`，并同样用 `rfl` 引理钉住展开式。

## 命名空间纪律

* 本文件在 `MathlibEnv.V6`。
* 交付模块一律写 `namespace MathlibEnv.V6`（或 `MathlibEnv.V6.<模块名>`），**一个名字只在一处声明**；
  集成前跑 `plan_v6/detect_collisions_v6.py`。
* V6R20 / V6R21 两个独立附包用各自的 `MathlibEnv.V6R20.*` / `MathlibEnv.V6R21.*`，不 import 本文件。

## 复用接口（已核实的完整类型，见下方 `iface_*`）

* V5：`Vec`、`suppCard`、`Latin`、`Latin.delta`、`Latin.val`、`Latin.Wset`、`commCount`、
  `HasRankAtMost`、`IsAbelianIsotope`、`comm_iff_abelian_isotope`、`commCount_relabel`、
  `Protocol`、`Protocol.eval`、`Protocol.Realizes`、`Protocol.forward/back/cost`、
  `feedback_support_le`；
* V4：`Cube`、`F2`、`Cube n ≃ F2 n`（`cubeEquiv`）、`Wsub/Vsub/Wdual/Wlow/Wr`、`dDef/drDef`、
  `d2_rank_gap`、`d2_local_counts_window`、`IsLocalScore`、`expCE`、`Lstar`、`localB`、
  `d1_mask_bound_sharp`、`winFam`、`b1_common_source_iff`、`SignedSource`、`JointMoment`、
  `e1_coarsest_stable_refinement`、`StableRefines`、`SameForever`、`f2_min_state_count_eq_K`、
  `Log`、`MooreMachine`、`K`、`HasK`、`w1`、`StrictLTF`；
* 根命名空间 `MathlibEnv`：`IsJointPMF`、`condEntropy`；
* Kiro：`m6_eq_eight`、`rank_gt_of_commCount_ne`、`rankN_implies_comm`、
  `rankN_implies_abelianIsotope`。

本文件不使用占位证明，也不使用非安全特性。
-/
import MathlibEnv.V4.LinearGap
import MathlibEnv.V4.LocalLoss
import MathlibEnv.V4.B1Suff2
import MathlibEnv.V4.Dynamics
import MathlibEnv.V4.Discovery
import MathlibEnv.V5.Core
import MathlibEnv.V5.Latin
import MathlibEnv.V5.Protocol
import MathlibEnv.V5.Eliminate
import MathlibEnv.V5.Rank
import MathlibEnv.Kiro.Capacity
import MathlibEnv.Kiro.RankComm
import MathlibEnv.Kiro.GapSix

open Finset
open scoped BigOperators

namespace MathlibEnv.V6

/-! ## 1. 切割模型（C 线 / Q7 共用） -/

/-- `n` 位有标号位置的两侧划分：`x i = true` 表示位置 `i` 在正侧。 -/
abbrev Side (n : ℕ) := Fin n → Bool

/-- 符号向量 `±1`：`true ↦ -1`、`false ↦ +1`。 -/
def sgn {n : ℕ} (x : Side n) (i : Fin n) : ℤ := if x i then -1 else 1

/-- Walsh 字符 `χ_T(x) = ∏_{i ∈ T} sgn_i(x)`。 -/
noncomputable def chi {n : ℕ} (T : Finset (Fin n)) (x : Side n) : ℤ := ∏ i ∈ T, sgn x i

/-- 切割权重：有标号两侧上的（可为未归一化的）有理权重。 -/
abbrev CutWt (n : ℕ) := Side n → ℚ

/-- 共享价格 `C_w(S)`：`S` 同时碰到两侧的权重和。 -/
noncomputable def cutPrice {n : ℕ} (w : CutWt n) (S : Finset (Fin n)) : ℚ :=
  ∑ x, if (∃ i ∈ S, x i = true) ∧ (∃ i ∈ S, x i = false) then w x else 0

/-- Walsh 矩 `m_T = ∑_x w x · χ_T(x)`。 -/
noncomputable def cutMoment {n : ℕ} (w : CutWt n) (T : Finset (Fin n)) : ℚ :=
  ∑ x, w x * (chi T x : ℚ)

/-- 切割分布的四条约定：非负、对称提升、总质量 1、两常值向量质量为 0。 -/
def IsCutWt {n : ℕ} (w : CutWt n) : Prop :=
  (∀ x, 0 ≤ w x) ∧
  (∀ x, w x = w (fun i => !x i)) ∧
  (∑ x, w x = 1) ∧
  w (fun _ => false) = 0

/-- 字面形式钉住：`cutPrice` 的展开式（冻结用；交付模块不得改用等价写法）。 -/
theorem cutPrice_unfold {n : ℕ} (w : CutWt n) (S : Finset (Fin n)) :
    cutPrice w S =
      ∑ x, if (∃ i ∈ S, x i = true) ∧ (∃ i ∈ S, x i = false) then w x else 0 := rfl

/-- 字面形式钉住：`cutMoment` 的展开式。 -/
theorem cutMoment_unfold {n : ℕ} (w : CutWt n) (T : Finset (Fin n)) :
    cutMoment w T = ∑ x, w x * (chi T x : ℚ) := rfl

/-- 字面形式钉住：`chi` 的展开式（空集为 1）。 -/
theorem chi_unfold {n : ℕ} (T : Finset (Fin n)) (x : Side n) :
    chi T x = ∏ i ∈ T, sgn x i := rfl

/-- 单点价格恒为 0（与权重无关）。 -/
theorem cutPrice_singleton {n : ℕ} (w : CutWt n) (i : Fin n) : cutPrice w {i} = 0 := by
  refine Finset.sum_eq_zero (fun x _ => ?_)
  by_cases h : x i = true
  · rw [if_neg]
    rintro ⟨-, ⟨j, hj, hjf⟩⟩
    rw [Finset.mem_singleton] at hj
    subst hj
    rw [h] at hjf
    simp at hjf
  · rw [if_neg]
    rintro ⟨⟨j, hj, hjt⟩, -⟩
    rw [Finset.mem_singleton] at hj
    subst hj
    exact h hjt

/-! ## 2. 接口钉（重述上游完整类型；不是研究结果） -/

/-- V5：`commCount L = N^4 ↔ 阿贝尔群同位表`。 -/
theorem iface_comm_iff_abelian_isotope :
    ∀ {N : ℕ}, 0 < N → ∀ (L : MathlibEnv.V5.Latin N),
      MathlibEnv.V5.commCount L = N ^ 4 ↔ MathlibEnv.V5.IsAbelianIsotope L :=
  @MathlibEnv.V5.comm_iff_abelian_isotope

/-- V5：重命名保持交换计数。 -/
theorem iface_commCount_relabel :
    ∀ {N : ℕ} (L : MathlibEnv.V5.Latin N) (α β γ : Equiv.Perm (Fin N)),
      MathlibEnv.V5.commCount (L.relabel α β γ) = MathlibEnv.V5.commCount L :=
  @MathlibEnv.V5.commCount_relabel

/-- Kiro：交换计数非满 ⇒ 秩严格大于 `N`。 -/
theorem iface_rank_gt_of_commCount_ne :
    ∀ {N : ℕ} (L : MathlibEnv.V5.Latin N), MathlibEnv.V5.commCount L ≠ N ^ 4 →
      ∀ r : ℕ, r ≤ N → ¬ MathlibEnv.V5.HasRankAtMost L r :=
  @MathlibEnv.Kiro.rank_gt_of_commCount_ne

/-- Kiro：秩 `N` ⇒ 阿贝尔群同位表。 -/
theorem iface_rankN_implies_abelianIsotope :
    ∀ {N : ℕ}, 0 < N → ∀ (L : MathlibEnv.V5.Latin N),
      MathlibEnv.V5.HasRankAtMost L N → MathlibEnv.V5.IsAbelianIsotope L :=
  @MathlibEnv.Kiro.rankN_implies_abelianIsotope

/-- V5：`Ω4.3-N` 的支撑上界。 -/
theorem iface_feedback_support_le :
    ∀ {n : ℕ} (P : MathlibEnv.V5.Protocol n),
      MathlibEnv.V5.suppCard P.eval ≤
        ∑ j ∈ Finset.range (P.back + 2), Nat.choose (n + P.forward) j :=
  @MathlibEnv.V5.feedback_support_le

/-- V4：`d2_rank_gap` 的四项合取（维度、基数、比值、`logb`）。 -/
theorem iface_d2_rank_gap :
    ∀ {n k : ℕ} (L : Submodule (ZMod 2) (MathlibEnv.V4.F2 n × MathlibEnv.V4.F2 k)) (r : ℕ),
      Nat.card ↥(MathlibEnv.V4.Wr L r) = 2 ^ (n - MathlibEnv.V4.drDef L r) ∧
        Nat.card ↥(MathlibEnv.V4.Wsub L) = 2 ^ (n - MathlibEnv.V4.dDef L) ∧
        ((Nat.card ↥(MathlibEnv.V4.Wr L r) : ℝ) / (Nat.card ↥(MathlibEnv.V4.Wsub L) : ℝ)
          = (2 : ℝ) ^ (MathlibEnv.V4.dDef L - MathlibEnv.V4.drDef L r)) ∧
        (Real.logb 2 ((Nat.card ↥(MathlibEnv.V4.Wr L r) : ℝ)
            / (Nat.card ↥(MathlibEnv.V4.Wsub L) : ℝ))
          = (MathlibEnv.V4.dDef L : ℝ) - (MathlibEnv.V4.drDef L r : ℝ)) :=
  @MathlibEnv.V4.d2_rank_gap

/-- V4：局部窗口计数在两空间上一致。 -/
theorem iface_d2_local_counts_window :
    ∀ {n k : ℕ} (L : Submodule (ZMod 2) (MathlibEnv.V4.F2 n × MathlibEnv.V4.F2 k))
      (r : ℕ) (J : Finset (Fin n)), J.card ≤ r → ∀ (a : MathlibEnv.V4.F2 n),
        (∃ x ∈ MathlibEnv.V4.Wr L r, ∀ i ∈ J, x i = a i) ↔
          ∃ w ∈ MathlibEnv.V4.Wsub L, ∀ i ∈ J, w i = a i :=
  @MathlibEnv.V4.d2_local_counts_window

/-- V4：`L_r^*` 的 mask 上下界。 -/
theorem iface_d1_mask_bound_sharp :
    ∀ {n : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y]
      {P : MathlibEnv.V4.Cube n → Y → ℝ}, MathlibEnv.IsJointPMF P → ∀ (r : ℕ),
        MathlibEnv.condEntropy P ≤ MathlibEnv.V4.Lstar P r ∧
          MathlibEnv.V4.Lstar P r ≤ MathlibEnv.V4.localB P r :=
  @MathlibEnv.V4.d1_mask_bound_sharp

/-- V4：B1 共同源判据（联合矩形式）。 -/
theorem iface_b1_common_source_iff :
    ∀ {n m : ℕ}, 2 ≤ m → ∀ (g : Fin m → MathlibEnv.V4.Cube n → ℤ),
      (∀ (i : Fin m) (z : MathlibEnv.V4.Cube n), g i z = 1 ∨ g i z = -1) →
      (∀ (i : Fin m), ∃ z z', g i z ≠ g i z') →
      MathlibEnv.V4.PairwiseDistinctUpToSign g →
      (MathlibEnv.V4.SignedSource g ↔
        ∀ (J : Finset (Fin m)), J.Nonempty →
          MathlibEnv.V4.JointMoment g J = 0 ∨ |MathlibEnv.V4.JointMoment g J| = 2 ^ n) :=
  @MathlibEnv.V4.b1_common_source_iff

/-- V4：最粗稳定细化的存在唯一性。 -/
theorem iface_e1_coarsest_stable_refinement :
    ∀ {X : Type} {B : Type} (f : X → X) (q : X → B),
      MathlibEnv.V4.StableRefines f q (MathlibEnv.V4.SameForever f q) ∧
        ∀ (P : X → X → Prop), MathlibEnv.V4.StableRefines f q P →
          ∀ (x y : X), P x y → MathlibEnv.V4.SameForever f q x y :=
  @MathlibEnv.V4.e1_coarsest_stable_refinement

/-- V4：给定日志的最小状态数。 -/
theorem iface_f2_min_state_count_eq_K :
    ∀ {A : Type} {O : Type} [DecidableEq A] [Nonempty O] (L : MathlibEnv.V4.Log A O),
      IsLeast {k : ℕ | ∃ (Q : Type) (_ : Fintype Q) (M : MathlibEnv.V4.MooreMachine Q A O),
        Fintype.card Q = k ∧ MathlibEnv.V4.Realizes L M} (MathlibEnv.V4.K L) :=
  @MathlibEnv.V4.f2_min_state_count_eq_K

/-- Kiro：`M(6) = 8`（带外部证书假设）。 -/
theorem iface_m6_eq_eight :
    (∀ g : MathlibEnv.V4.Cube 6 → ℤ, (∀ z, g z = 1 ∨ g z = -1) → ∑ z, g z = 0 →
      MathlibEnv.V4.StrictLTF g → (43 : ℝ) / 64 ≤ MathlibEnv.V4.w1 g) →
      MathlibEnv.V4.HasK 6 8 ∧ ∀ k : ℕ, 9 ≤ k → ¬ MathlibEnv.V4.HasK 6 k :=
  @MathlibEnv.Kiro.m6_eq_eight

end MathlibEnv.V6
