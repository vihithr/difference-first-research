/-
# MathlibEnv.V4.Thresholds

V4 C1（plan_v4 §5 C1，`plan_v4/11` §5-C1；策略见 `plan_v4/recon/STRATEGY_BRIEFS.md` §G）：
四盏灯的四个门槛 `r_sig = 1`、`r_cls = 2`、`r_rec = 3`、`r_prob = 4`。

## 对象

独立等频符号 `A, B, C, D`（`x : Cube 4`，`A = signBit (x 0)` 等）。干净标签

`f = Maj (A, B, CD) = sgn (A + B + CD) = 1/2 (A + B + CD - ABCD)`

其中 `CD = signBit (x 2) * signBit (x 3)`：前两盏各投一票，第三、四盏“是否相同”合投一票。
`cb x = A + B + CD` 是 `±1` 算术下的分数；它恒为奇数，故永不为零。

## 本文件交付（四个门槛的上下界均已证明，无 PARTIAL）

* (A) 察觉门槛 `c1_signal_one : SignalAtMost 1 ∧ ¬ SignalAtMost 0`
  （`informative` = 存在仅在该窗口上一致、标签不同的两点；`singleton_informative`：每个单点窗口都有信息量）；
* (B) 判对门槛 `c1_class_degree_two : SepByDegree 2 ∧ ¬ SepByDegree 1`
  （上界 `sepByDegree_two`：`A + B + CD` 二阶严格分离；下界 `not_sepByDegree_one`：
  一阶仿射分数在两组 `CD` 上的分数和相消，一边严格正、一边严格负，矛盾）；
* (C) 重构门槛
  `c1_recon_counts`：`r = 1,2,3,4` 时两个干净类别的逐窗闭包基数都是 `16, 12, 8, 8`；
  `c1_rec_three : Reconstructs Wpos 3 ∧ Reconstructs Wneg 3 ∧ ¬ Reconstructs Wpos 2 ∧ ¬ Reconstructs Wneg 2`
  （`r_rec = 3` 最小；负类见证 `p3 ∈ Wneg` 但 `reconB Wpos 2 p3 = true`，即
  “二阶能判对不代表二阶局部规则能排除全部假配置”）；
  以及把 `reconB` 接到 V2 真接口的桥引理
  `reconB_iff_LocReconSet` / `closureOf_eq_LocReconSet`（`Track5b.LocReconSet`，
  窗口族 `{S | S.card ≤ r}`），使重构结论落实在 V2 界面上而非同名重定义；
* (D) 报准门槛 `c1_prob_four {η} (h0 : 0 < η) (h1 : η < 1/2) :
  LogitDegree η 4 ∧ ¬ LogitDegree η 3`
  （上界 `logitDegree_four`：`L = (c/2)(A + B + CD - ABCD)`，`c = ln((1-η)/η)`；
  下界 `not_logitDegree_three`：`σ` 单射 ⟹ `L = c·f`；三阶多项式的全支撑系数泛函
  `topCoeff` 为 `0`（`topCoeff_poly`，用 `character` 正交性 `sum_character_mul_four`），
  而 `topCoeff (c·f) = -8c ≠ 0`（`topCoeff_target` + `sum_label_fullprod`），矛盾）。

所有陈述为完整量词；不使用 `sorry / admit / axiom / native_decide / unsafe / implemented_by / extern`。
布尔/Finset 的有限计算用 `decide` 反射（`Real` 比较不作 `decide`，均先反射到 `ℤ` 再 `linarith`/`ring`）。
`#print axioms` 检查：全部主要定理只依赖 `propext / Classical.choice / Quot.sound`。
-/
import Mathlib
import MathlibEnv.V4.Core
import MathlibEnv.Track5b_BellMoore

open Finset
open scoped BigOperators

namespace MathlibEnv.V4

/-! ## 1. 四盏灯：干净标签 -/

/-- `±1` 算术下的分数 `A + B + CD`，其中 `A = signBit (x 0)`、`B = signBit (x 1)`、
`CD = signBit (x 2) * signBit (x 3)`。恒为奇数，故永不为 `0`。 -/
def cb (x : Cube 4) : ℤ := signBit (x 0) + signBit (x 1) + signBit (x 2) * signBit (x 3)

/-- 干净标签 `f = sgn (A + B + CD) = Maj (A, B, CD)`：多数票严格为正取 `true`。 -/
def f (x : Cube 4) : Bool := decide (0 < cb x)

theorem f_eq_true_iff (x : Cube 4) : f x = true ↔ 0 < cb x := by
  simp [f]

theorem cb_ne_zero : ∀ x : Cube 4, cb x ≠ 0 := by decide

theorem cb_nonpos_iff_false (x : Cube 4) : cb x ≤ 0 ↔ f x = false := by
  constructor
  · intro hc
    cases hf : f x with
    | false => rfl
    | true => exact absurd ((f_eq_true_iff x).mp hf) (by omega)
  · intro hf
    have h1 : ¬ 0 < cb x := by
      intro hp
      have h2 : f x = true := (f_eq_true_iff x).mpr hp
      rw [hf] at h2
      exact Bool.noConfusion h2
    omega

/-- 标签的实数符号：`f = true ↦ 1`，`f = false ↦ -1`。 -/
def lab (x : Cube 4) : ℝ := if f x then (1 : ℝ) else -1

theorem lab_true {x : Cube 4} (h : f x = true) : lab x = 1 := by simp [lab, h]

theorem lab_false {x : Cube 4} (h : f x = false) : lab x = -1 := by simp [lab, h]

/-- 四个负类/正类见证点（都固定 `A = 1`、`B = -1`，于是标签只由 `CD` 决定）：
`p1, p2` 是 `CD = +1` 的两个正类点，`p3, p4` 是 `CD = -1` 的两个负类点。
`p1` 与 `p2` 只在第 2、3 坐标上不同，`p1` 与 `p3` 只在第 3 坐标上不同。 -/
def p1 : Cube 4 := ![false, true, false, false]

def p2 : Cube 4 := ![false, true, true, true]

def p3 : Cube 4 := ![false, true, false, true]

def p4 : Cube 4 := ![false, true, true, false]

theorem f_p1 : f p1 = true := by decide

theorem f_p2 : f p2 = true := by decide

theorem f_p3 : f p3 = false := by decide

theorem f_p4 : f p4 = false := by decide

/-! ## 2. (A) 察觉门槛 `r_sig = 1` -/

/-- 窗口 `J` 是**有信息量的**：存在两个仅在 `J` 上一致的点，其干净标签不同。 -/
abbrev informative (J : Finset (Fin 4)) : Prop :=
  ∃ x x' : Cube 4, (∀ i ∈ J, x i = x' i) ∧ f x ≠ f x'

/-- 存在大小不超过 `r` 的有信息量非空窗口。 -/
def SignalAtMost (r : ℕ) : Prop :=
  ∃ J : Finset (Fin 4), J.Nonempty ∧ J.card ≤ r ∧ informative J

/-- 每个单点窗口都是有信息量的。 -/
theorem singleton_informative : ∀ i : Fin 4, informative {i} := by decide

/-- **(A) 察觉门槛**：单点窗口已经能察觉差异（上界 `r_sig ≤ 1`），
而空窗口没有大小为正的非空窗口可用（下界 `r_sig ≥ 1`）。 -/
theorem c1_signal_one : SignalAtMost 1 ∧ ¬ SignalAtMost 0 := by
  constructor
  · refine ⟨{0}, by simp, by simp, ?_⟩
    exact singleton_informative 0
  · rintro ⟨J, hne, h0, -⟩
    have hpos : 0 < J.card := Finset.card_pos.mpr hne
    omega

/-! ## 3. (B) 判对门槛 `r_cls = 2` -/

/-- `d` 阶**严格符号分离**：存在一个只含次数 `≤ d` 单项式的实值多重线性多项式，使
`(if f x then 1 else -1) * L x > 0` 对所有点成立（即 `f = sgn ∘ L`）。 -/
def SepByDegree (d : ℕ) : Prop :=
  ∃ (w : Finset (Fin 4) → ℝ) (b : ℝ),
    (∀ S, w S ≠ 0 → S.card ≤ d) ∧
      ∀ x : Cube 4, 0 < (if f x then (1 : ℝ) else -1) *
        (b + ∑ S : Finset (Fin 4), w S * ∏ i ∈ S, (signBit (x i) : ℝ))

/-- `A + B + CD` 的整数系数（`b = 0`，支撑在 `{0}`, `{1}`, `{2,3}` 上）。 -/
def w2Z (S : Finset (Fin 4)) : ℤ :=
  if S = {0} then 1 else if S = {1} then 1 else if S = {2, 3} then 1 else 0

/-- 上述整数系数的实数版本。 -/
def w2 (S : Finset (Fin 4)) : ℝ := (w2Z S : ℝ)

theorem w2Z_supp : ∀ S : Finset (Fin 4), w2Z S ≠ 0 → S.card ≤ 2 := by decide

theorem sum_w2Z : ∀ x : Cube 4,
    (∑ S : Finset (Fin 4), w2Z S * ∏ i ∈ S, signBit (x i)) = cb x := by decide

/-- `w2` 对应的多项式在每点的值就是 `A + B + CD`。 -/
theorem sum_w2_real (x : Cube 4) :
    (∑ S : Finset (Fin 4), w2 S * ∏ i ∈ S, (signBit (x i) : ℝ)) = (cb x : ℝ) := by
  have hcast : (∑ S : Finset (Fin 4), w2 S * ∏ i ∈ S, (signBit (x i) : ℝ)) =
      ((∑ S : Finset (Fin 4), w2Z S * ∏ i ∈ S, signBit (x i) : ℤ) : ℝ) := by
    simp only [w2]
    push_cast
    rfl
  rw [hcast, sum_w2Z]

theorem w2_supp (S : Finset (Fin 4)) (h : w2 S ≠ 0) : S.card ≤ 2 := by
  apply w2Z_supp S
  intro hz
  exact h (by simp [w2, hz])

/-- **(B) 上界**：二阶分数 `A + B + CD` 严格分离干净标签。 -/
theorem sepByDegree_two : SepByDegree 2 := by
  refine ⟨w2, 0, w2_supp, ?_⟩
  intro x
  have hsum := sum_w2_real x
  have hne : cb x ≠ 0 := cb_ne_zero x
  change 0 < lab x * (0 + ∑ S : Finset (Fin 4), w2 S * ∏ i ∈ S, (signBit (x i) : ℝ))
  rw [hsum]
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hf : f x = false := (cb_nonpos_iff_false x).mp (le_of_lt hneg)
    rw [lab_false hf]
    have hv : (cb x : ℝ) < 0 := by exact_mod_cast hneg
    linarith
  · have hf : f x = true := (f_eq_true_iff x).mpr hpos
    rw [lab_true hf]
    have hv : (0 : ℝ) < (cb x : ℝ) := by exact_mod_cast hpos
    linarith

/-- 支撑只落在空集与单点集上的多项式是仿射的：`L x = w ∅ + ∑ i, w {i} · signBit (x i)`。 -/
theorem sum_support_le_one {n : ℕ} (w : Finset (Fin n) → ℝ) (x : Cube n)
    (hw : ∀ S, w S ≠ 0 → S.card ≤ 1) :
    (∑ S : Finset (Fin n), w S * ∏ i ∈ S, (signBit (x i) : ℝ)) =
      w ∅ + ∑ i : Fin n, w {i} * (signBit (x i) : ℝ) := by
  classical
  have hzero : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))),
      S ∉ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ 1) →
      w S * ∏ i ∈ S, (signBit (x i) : ℝ) = 0 := by
    intro S _ hS
    have hc : ¬ S.card ≤ 1 := by simpa using hS
    have hw0 : w S = 0 := by
      by_contra h
      exact hc (hw S h)
    rw [hw0, zero_mul]
  have hT : (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ 1)) =
      insert ∅ (Finset.univ.image (fun i : Fin n => ({i} : Finset (Fin n)))) := by
    ext S
    constructor
    · intro hS
      have hc : S.card ≤ 1 := by simpa using hS
      rcases Finset.eq_empty_or_nonempty S with h | hne
      · simp [h]
      · have hpos : 0 < S.card := Finset.card_pos.mpr hne
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
        simp
    · intro hS
      rcases Finset.mem_insert.mp hS with h | h
      · simp [h]
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp h
        simp
  have hnot : (∅ : Finset (Fin n)) ∉
      Finset.univ.image (fun i : Fin n => ({i} : Finset (Fin n))) := by
    simp
  have hsum : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ 1),
        w S * ∏ i ∈ S, (signBit (x i) : ℝ)) =
      w ∅ + ∑ i : Fin n, w {i} * (signBit (x i) : ℝ) := by
    rw [hT, Finset.sum_insert hnot]
    rw [Finset.sum_image (fun a _ b _ hab => Finset.singleton_injective hab)]
    simp
  rw [← hsum]
  exact (Finset.sum_subset (Finset.filter_subset _ _) hzero).symm

/-- 四个见证点的仿射展开（用于下界：`A = 1, B = -1` 时两组 `CD` 的分数和相等）。 -/
theorem sum_s1 (w : Finset (Fin 4) → ℝ) :
    (∑ i : Fin 4, w {i} * (signBit (p1 i) : ℝ)) =
      w {0} - w {1} + w {2} + w {3} := by
  rw [Fin.sum_univ_four]
  simp [p1, signBit]
  ring

theorem sum_s2 (w : Finset (Fin 4) → ℝ) :
    (∑ i : Fin 4, w {i} * (signBit (p2 i) : ℝ)) =
      w {0} - w {1} - w {2} - w {3} := by
  rw [Fin.sum_univ_four]
  simp [p2, signBit]
  ring

theorem sum_s3 (w : Finset (Fin 4) → ℝ) :
    (∑ i : Fin 4, w {i} * (signBit (p3 i) : ℝ)) =
      w {0} - w {1} + w {2} - w {3} := by
  rw [Fin.sum_univ_four]
  simp [p3, signBit]
  ring

theorem sum_s4 (w : Finset (Fin 4) → ℝ) :
    (∑ i : Fin 4, w {i} * (signBit (p4 i) : ℝ)) =
      w {0} - w {1} - w {2} + w {3} := by
  rw [Fin.sum_univ_four]
  simp [p4, signBit]
  ring

/-- **(B) 下界**：一阶分数不能严格分离。

证明：设分数为仿射函数 `L x = c + ∑ i a_i · signBit (x i)`。四个见证点都固定 `A = 1, B = -1`，
标签只由 `CD` 决定。把 `C, D` 同时翻号的两个点配对：`p1 ↔ p2`（都是正类），`p3 ↔ p4`
（都是负类）。配对内部 `C, D` 的一次项相消，故两组分数和都等于 `2 (c + a_0 - a_1)`
——一边严格为正、一边严格为负，矛盾。 -/
theorem not_sepByDegree_one : ¬ SepByDegree 1 := by
  rintro ⟨w, b, hsupp, hpos⟩
  have hL1 := sum_support_le_one w p1 hsupp
  have hL2 := sum_support_le_one w p2 hsupp
  have hL3 := sum_support_le_one w p3 hsupp
  have hL4 := sum_support_le_one w p4 hsupp
  -- 记四个点的分数
  set L1 : ℝ := b + ∑ S : Finset (Fin 4), w S * ∏ i ∈ S, (signBit (p1 i) : ℝ) with hL1eq
  set L2 : ℝ := b + ∑ S : Finset (Fin 4), w S * ∏ i ∈ S, (signBit (p2 i) : ℝ) with hL2eq
  set L3 : ℝ := b + ∑ S : Finset (Fin 4), w S * ∏ i ∈ S, (signBit (p3 i) : ℝ) with hL3eq
  set L4 : ℝ := b + ∑ S : Finset (Fin 4), w S * ∏ i ∈ S, (signBit (p4 i) : ℝ) with hL4eq
  -- 配对分数和相等
  have hpairs : L1 + L2 = L3 + L4 := by
    rw [hL1eq, hL2eq, hL3eq, hL4eq]
    rw [hL1, hL2, hL3, hL4]
    rw [sum_s1, sum_s2, sum_s3, sum_s4]
    ring
  -- 正类点分数为正
  have hpos1 : 0 < L1 := by
    have h := hpos p1
    have h' : 0 < lab p1 * (b + ∑ S : Finset (Fin 4),
        w S * ∏ i ∈ S, (signBit (p1 i) : ℝ)) := h
    rw [lab_true f_p1] at h'
    rw [hL1eq]
    simpa using h'
  have hpos2 : 0 < L2 := by
    have h := hpos p2
    have h' : 0 < lab p2 * (b + ∑ S : Finset (Fin 4),
        w S * ∏ i ∈ S, (signBit (p2 i) : ℝ)) := h
    rw [lab_true f_p2] at h'
    rw [hL2eq]
    simpa using h'
  -- 负类点分数为负
  have hneg3 : L3 < 0 := by
    have h := hpos p3
    have h' : 0 < lab p3 * (b + ∑ S : Finset (Fin 4),
        w S * ∏ i ∈ S, (signBit (p3 i) : ℝ)) := h
    rw [lab_false f_p3] at h'
    rw [hL3eq]
    linarith
  have hneg4 : L4 < 0 := by
    have h := hpos p4
    have h' : 0 < lab p4 * (b + ∑ S : Finset (Fin 4),
        w S * ∏ i ∈ S, (signBit (p4 i) : ℝ)) := h
    rw [lab_false f_p4] at h'
    rw [hL4eq]
    linarith
  linarith

/-- **(B) 判对门槛**：二阶可达、一阶不可达。 -/
theorem c1_class_degree_two : SepByDegree 2 ∧ ¬ SepByDegree 1 :=
  ⟨sepByDegree_two, not_sepByDegree_one⟩

/-! ## 4. (C) 重构门槛 `r_rec = 3`

逐窗局部重构（V2 `Track5b.LocReconSet` 语义）：`x` 在闭包中当且仅当对族中每个窗口 `S`，
都存在一个**类内点** `w`，使 `x` 与 `w` 在 `S` 上一致（每个窗口各自一个见证）。
下面先把这一 Prop 语义反射成可计算的 `Bool`，于是所有基数/重构判断都由 `decide` 计算。 -/

/-- 所有大小不超过 `r` 的窗口。 -/
def winF (r : ℕ) : Finset (Finset (Fin 4)) :=
  Finset.univ.filter (fun S => S.card ≤ r)

/-- 逐窗局部重构的 Bool 反射：`x` 的每个 `r` 阶窗口都能由 `W` 中某个点实现。 -/
def reconB (W : Finset (Cube 4)) (r : ℕ) (x : Cube 4) : Bool :=
  decide (∀ S ∈ winF r, ∃ w ∈ W, ∀ i ∈ S, x i = w i)

/-- 正类 `W₊ = {x | f x = true}`。 -/
def Wpos : Finset (Cube 4) := Finset.univ.filter (fun x => f x = true)

/-- 负类 `W₋ = {x | f x = false}`。 -/
def Wneg : Finset (Cube 4) := Finset.univ.filter (fun x => f x = false)

/-- `r` 阶逐窗闭包 `Ŵ_r`（把 `reconB` 反射回 `Finset`）。 -/
def closureOf (W : Finset (Cube 4)) (r : ℕ) : Finset (Cube 4) :=
  Finset.univ.filter (fun x => reconB W r x = true)

theorem mem_winF {r : ℕ} {S : Finset (Fin 4)} : S ∈ winF r ↔ S.card ≤ r := by
  simp [winF]

theorem mem_closureOf {W : Finset (Cube 4)} {r : ℕ} {x : Cube 4} :
    x ∈ closureOf W r ↔ reconB W r x = true := by
  simp [closureOf]

theorem Wpos_card : Wpos.card = 8 := by decide

theorem Wneg_card : Wneg.card = 8 := by decide

/-- **(C) 闭包基数**：`r = 1, 2, 3, 4` 时正类与负类的逐窗闭包基数都是 `16, 12, 8, 8`。
（`|W₊| = |W₋| = 8`：`r ≥ 3` 时闭包等于类别本身，`r ≤ 2` 时严格扩张。） -/
theorem c1_recon_counts :
    (closureOf Wpos 1).card = 16 ∧ (closureOf Wpos 2).card = 12 ∧
    (closureOf Wpos 3).card = 8 ∧ (closureOf Wpos 4).card = 8 ∧
    (closureOf Wneg 1).card = 16 ∧ (closureOf Wneg 2).card = 12 ∧
    (closureOf Wneg 3).card = 8 ∧ (closureOf Wneg 4).card = 8 := by
  decide

/-- 「精确重构一个类别」：逐窗闭包恰等于该类别本身。 -/
abbrev Reconstructs (W : Finset (Cube 4)) (r : ℕ) : Prop :=
  ∀ x : Cube 4, reconB W r x = true ↔ x ∈ W

/-- **(C) 重构门槛**：`r = 3` 精确重构两个干净类别；`r = 2` 对两者都失败
（故 `r_rec = 3` 是最小的成功阶数；`r ≥ 3` 仍成功但不影响最小性）。 -/
theorem c1_rec_three :
    Reconstructs Wpos 3 ∧ Reconstructs Wneg 3 ∧ ¬ Reconstructs Wpos 2 ∧ ¬ Reconstructs Wneg 2 := by
  decide

/-- 计划中的负类见证：`p3` 属于负类，但它的每个二元窗口都能在正类中找到见证
（这就是“二阶能判对不代表二阶局部规则能排除全部假配置”的具体实例）。 -/
theorem p3_mem_Wneg : p3 ∈ Wneg := by decide

theorem p3_reconB_Wpos_two : reconB Wpos 2 p3 = true := by decide

theorem p1_mem_Wpos : p1 ∈ Wpos := by decide

theorem p1_reconB_Wneg_two : reconB Wneg 2 p1 = true := by decide

/-- **(C) 与 V2 真接口对接**：`reconB` 就是 `Track5b.LocReconSet` 在窗口族
`{S | S.card ≤ r}` 上的可计算反射。 -/
theorem reconB_iff_LocReconSet (W : Finset (Cube 4)) (r : ℕ) (x : Cube 4) :
    reconB W r x = true ↔
      x ∈ MathlibEnv.Track5b.LocReconSet (↑W : Set (Cube 4)) {S : Finset (Fin 4) | S.card ≤ r} := by
  constructor
  · intro h
    rw [reconB] at h
    simp only [decide_eq_true_iff] at h
    intro S hS
    exact h S (mem_winF.mpr hS)
  · intro h
    rw [reconB]
    simp only [decide_eq_true_iff]
    intro S hS
    exact h S (mem_winF.mp hS)

/-- 闭包与 V2 接口的集合重合形式。 -/
theorem closureOf_eq_LocReconSet (W : Finset (Cube 4)) (r : ℕ) :
    (↑(closureOf W r) : Set (Cube 4)) =
      MathlibEnv.Track5b.LocReconSet (↑W : Set (Cube 4)) {S : Finset (Fin 4) | S.card ≤ r} := by
  ext x
  rw [Finset.mem_coe, mem_closureOf, reconB_iff_LocReconSet]

/-! ## 5. (D) 报准门槛 `r_prob = 4`

标签独立翻转概率 `0 < η < 1/2`。真实后验

`P (Y = 1 | x) = if f x then 1 - η else η`，

真实 logit 是 `c · f`，`c = ln ((1-η)/η) > 0`。一个 `d` 阶 logit 是次数 `≤ d` 的实多重线性
多项式 `L`；要求 `σ (L x)` 逐点等于真实后验（`σ` 为标准 sigmoid）。

* 上界（本文件已证）：`L = (c/2)(A + B + CD - ABCD)` 是四阶，故 `r_prob ≤ 4`；
* 下界（本文件已证）：三阶不可能。由 `σ` 单射，`L` 必须逐点等于 `c · f`；
  但 `f` 在**全支撑** Walsh 系数上的分量非零（`= -1/2`），而三阶多项式全支撑系数为 `0`，
  两边的全支撑系数泛函（乘 `χ_[4]` 求和）给出 `0 = -8 c`，与 `c > 0` 矛盾。
-/

noncomputable section Probability

/-- 标准 sigmoid `σ (t) = 1 / (1 + exp (-t))`。 -/
noncomputable def sigmoid (t : ℝ) : ℝ := 1 / (1 + Real.exp (-t))

/-- 带噪后验 `P (Y = 1 | x)`。 -/
noncomputable def post (η : ℝ) (x : Cube 4) : ℝ := if f x then 1 - η else η

/-- `d` 阶 logit 门槛：存在次数 `≤ d` 的实多重线性多项式，其 sigmoid 逐点等于真实后验。 -/
def LogitDegree (η : ℝ) (d : ℕ) : Prop :=
  ∃ (w : Finset (Fin 4) → ℝ) (b : ℝ),
    (∀ S, w S ≠ 0 → S.card ≤ d) ∧
      ∀ x : Cube 4,
        sigmoid (b + ∑ S : Finset (Fin 4), w S * ∏ i ∈ S, (signBit (x i) : ℝ)) = post η x

/-- sigmoid 单射（由 `exp` 单射）。 -/
theorem sigmoid_injective : Function.Injective sigmoid := by
  intro a b hab
  have ha : (1 + Real.exp (-a)) ≠ 0 := by positivity
  have hb : (1 + Real.exp (-b)) ≠ 0 := by positivity
  simp only [sigmoid] at hab
  rw [div_eq_div_iff ha hb] at hab
  have h : Real.exp (-a) = Real.exp (-b) := by linarith
  have h2 := Real.exp_injective h
  linarith

/-- `σ (ln ((1-η)/η)) = 1 - η`（正类后验）。 -/
theorem sigmoid_log_ratio_pos {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 2) :
    sigmoid (Real.log ((1 - η) / η)) = 1 - η := by
  have hpos : 0 < (1 - η) / η := div_pos (by linarith) h0
  have hexp : Real.exp (Real.log ((1 - η) / η)) = (1 - η) / η := Real.exp_log hpos
  have hexpneg : Real.exp (-Real.log ((1 - η) / η)) = η / (1 - η) := by
    rw [Real.exp_neg, hexp, inv_div]
  have hne : 1 - η ≠ 0 := by linarith
  unfold sigmoid
  rw [hexpneg]
  field_simp
  ring

/-- `σ (-ln ((1-η)/η)) = η`（负类后验）。 -/
theorem sigmoid_log_ratio_neg {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 2) :
    sigmoid (-Real.log ((1 - η) / η)) = η := by
  have hpos : 0 < (1 - η) / η := div_pos (by linarith) h0
  have hexp : Real.exp (Real.log ((1 - η) / η)) = (1 - η) / η := Real.exp_log hpos
  have hexp2 : Real.exp (-(-Real.log ((1 - η) / η))) = (1 - η) / η := by
    rw [neg_neg]; exact hexp
  have hne : 1 - η ≠ 0 := by linarith
  unfold sigmoid
  rw [hexp2]
  field_simp
  ring

/-- 真实后验就是 `c · (±1)` 的 sigmoid，`c = ln ((1-η)/η)`。 -/
theorem post_eq_sigmoid {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 2) (x : Cube 4) :
    post η x = sigmoid (Real.log ((1 - η) / η) * (if f x then (1 : ℝ) else -1)) := by
  unfold post
  by_cases hx : f x = true
  · rw [ite_eq_left hx, ite_eq_left hx, mul_one]
    exact (sigmoid_log_ratio_pos h0 h1).symm
  · rw [ite_eq_right hx, ite_eq_right hx]
    have : Real.log ((1 - η) / η) * -1 = -Real.log ((1 - η) / η) := by ring
    rw [this]
    exact (sigmoid_log_ratio_neg h0 h1).symm

/-- `A + B + CD - ABCD` 的整数系数（支撑在 `{0}`, `{1}`, `{2,3}`, `[4]` 上）。 -/
def uZ (S : Finset (Fin 4)) : ℤ :=
  if S = {0} then 1 else if S = {1} then 1 else
    if S = {2, 3} then 1 else if S = Finset.univ then -1 else 0

/-- 四阶 logit 的系数：`(c/2) · uZ`。 -/
noncomputable def w4 (c : ℝ) (S : Finset (Fin 4)) : ℝ := (c / 2) * (uZ S : ℝ)

theorem sum_uZ : ∀ x : Cube 4,
    (∑ S : Finset (Fin 4), uZ S * ∏ i ∈ S, signBit (x i)) =
      cb x - ∏ i : Fin 4, signBit (x i) := by decide

theorem cb_sub_fullprod : ∀ x : Cube 4,
    cb x - ∏ i : Fin 4, signBit (x i) = 2 * (if f x then (1 : ℤ) else -1) := by decide

/-- 四阶多项式在每点的值就是 `c · f`（`±1` 形式）。 -/
theorem sum_w4_real (c : ℝ) (x : Cube 4) :
    (∑ S : Finset (Fin 4), w4 c S * ∏ i ∈ S, (signBit (x i) : ℝ)) =
      c * (if f x then (1 : ℝ) else -1) := by
  have hsub := cb_sub_fullprod x
  have hcast : (∑ S : Finset (Fin 4), w4 c S * ∏ i ∈ S, (signBit (x i) : ℝ)) =
      (c / 2) * ((∑ S : Finset (Fin 4), uZ S * ∏ i ∈ S, signBit (x i) : ℤ) : ℝ) := by
    have step1 : (∑ S : Finset (Fin 4), w4 c S * ∏ i ∈ S, (signBit (x i) : ℝ)) =
        (c / 2) * (∑ S : Finset (Fin 4), (uZ S : ℝ) * ∏ i ∈ S, (signBit (x i) : ℝ)) := by
      simp only [w4]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => by ring
    have step2 : (∑ S : Finset (Fin 4), (uZ S : ℝ) * ∏ i ∈ S, (signBit (x i) : ℝ)) =
        ((∑ S : Finset (Fin 4), uZ S * ∏ i ∈ S, signBit (x i) : ℤ) : ℝ) := by
      push_cast
      rfl
    rw [step1, step2]
  rw [hcast, sum_uZ, hsub]
  push_cast
  ring

/-- **(D) 上界**：四阶 logit 可以逐点报准真实后验。 -/
theorem logitDegree_four {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 2) : LogitDegree η 4 := by
  refine ⟨w4 (Real.log ((1 - η) / η)), 0, ?_, ?_⟩
  · intro S _
    simpa using Finset.card_le_univ S
  · intro x
    rw [zero_add, sum_w4_real]
    exact (post_eq_sigmoid h0 h1 x).symm

/-! ### 下界：三阶 logit 不可能

用 Walsh（`ℤ` 系数 `character`）正交性。关键量是「全支撑系数泛函」

`topCoeff p = ∑ x, p x · χ_[4](x)`：

对三阶多项式它恒为 `0`；对真实 logit `c · f` 它等于 `-8 c ≠ 0`，矛盾。 -/

/-- 集合支撑的 Walsh 特征就是乘积 `∏ i ∈ S, signBit (x i)`。 -/
theorem character_eq_prod_th {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    character S x = ∏ i ∈ S, signBit (x i) := by
  have h1 : ∀ i : Fin n,
      (if suppZ S i = 0 then (1 : ℤ) else signBit (x i)) =
        if i ∈ S then signBit (x i) else 1 := by
    intro i
    by_cases hi : i ∈ S <;> simp [suppZ, hi]
  show (∏ i : Fin n, if suppZ S i = 0 then (1 : ℤ) else signBit (x i)) = ∏ i ∈ S, signBit (x i)
  calc (∏ i : Fin n, if suppZ S i = 0 then (1 : ℤ) else signBit (x i))
      = ∏ i : Fin n, if i ∈ S then signBit (x i) else 1 := Finset.prod_congr rfl fun i _ => h1 i
    _ = ∏ i ∈ S, signBit (x i) := by
        rw [← Finset.prod_filter]
        simp

/-- 特征函数的乘法律（`character` 版本）。 -/
theorem character_mul {n : ℕ} (S T : Finset (Fin n)) (x : Cube n) :
    character S x * character T x = chi (suppZ S + suppZ T) x :=
  chi_mul (suppZ S) (suppZ T) x

/-- `suppZ` 是单射。 -/
theorem suppZ_injective {n : ℕ} : Function.Injective (suppZ (n := n)) := by
  intro S T h
  ext i
  have hi := congr_fun h i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all [suppZ]

/-- `suppZ S + suppZ T = 0 ↔ S = T`。 -/
theorem suppZ_add_eq_zero_iff {n : ℕ} (S T : Finset (Fin n)) :
    suppZ S + suppZ T = 0 ↔ S = T := by
  rw [zmod2_add_eq_zero_iff]
  exact ⟨fun h => suppZ_injective h, fun h => by rw [h]⟩

/-- `character` 的正交性（`n = 4`）：`∑ x, χ_S x · χ_T x = 16 δ_{S,T}`。 -/
theorem sum_character_mul_four (S T : Finset (Fin 4)) :
    (∑ x : Cube 4, (character S x : ℝ) * (character T x : ℝ)) =
      if S = T then 16 else 0 := by
  have hcast : (∑ x : Cube 4, (character S x : ℝ) * (character T x : ℝ)) =
      ((∑ x : Cube 4, character S x * character T x : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [hcast]
  have hcongr : ∀ x : Cube 4, character S x * character T x = chi (suppZ S + suppZ T) x :=
    fun x => character_mul S T x
  simp only [hcongr]
  rw [sum_chi]
  by_cases hST : S = T
  · rw [ite_eq_left (suppZ_add_eq_zero_iff S T |>.mpr hST), ite_eq_left hST]
    norm_num
  · rw [ite_eq_right (fun hh => hST ((suppZ_add_eq_zero_iff S T).mp hh)), ite_eq_right hST]
    norm_num

/-- 全支撑系数泛函 `p ↦ ∑ x, p x · χ_[4](x)`（未归一化）。 -/
noncomputable def topCoeff (p : Cube 4 → ℝ) : ℝ :=
  ∑ x : Cube 4, p x * (character (Finset.univ : Finset (Fin 4)) x : ℝ)

theorem topCoeff_character (S : Finset (Fin 4)) :
    topCoeff (fun x : Cube 4 => (character S x : ℝ)) =
      if S = Finset.univ then 16 else 0 :=
  sum_character_mul_four S Finset.univ

theorem topCoeff_one : topCoeff (fun _ : Cube 4 => (1 : ℝ)) = 0 := by
  have h : (fun _ : Cube 4 => (1 : ℝ)) =
      (fun x => (character (∅ : Finset (Fin 4)) x : ℝ)) := by
    funext x
    rw [character_eq_prod_th]
    simp
  have hne : (∅ : Finset (Fin 4)) ≠ Finset.univ := by
    intro hc
    have hcard := congrArg Finset.card hc
    simp at hcard
  rw [h, topCoeff_character, ite_eq_right hne]

theorem topCoeff_add (p q : Cube 4 → ℝ) : topCoeff (p + q) = topCoeff p + topCoeff q := by
  unfold topCoeff
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by simp only [Pi.add_apply, add_mul]

theorem topCoeff_const_mul (c : ℝ) (p : Cube 4 → ℝ) :
    topCoeff (fun x => c * p x) = c * topCoeff p := by
  unfold topCoeff
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem topCoeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Cube 4 → ℝ) :
    topCoeff (∑ i ∈ s, f i) = ∑ i ∈ s, topCoeff (f i) := by
  unfold topCoeff
  have h1 : (∑ x : Cube 4, (∑ i ∈ s, f i) x * (character Finset.univ x : ℝ)) =
      ∑ x : Cube 4, ∑ i ∈ s, f i x * (character Finset.univ x : ℝ) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_apply, Finset.sum_mul]
  rw [h1, Finset.sum_comm]

/-- **三阶多项式的全支撑系数为 `0`**（`χ_[4]` 与任何 `|S| ≤ 3` 的特征正交）。 -/
theorem topCoeff_poly (w : Finset (Fin 4) → ℝ) (b : ℝ)
    (hw : ∀ S, w S ≠ 0 → S.card ≤ 3) :
    topCoeff (fun x : Cube 4 => b +
      ∑ S : Finset (Fin 4), w S * ∏ i ∈ S, (signBit (x i) : ℝ)) = 0 := by
  have hprod : ∀ x : Cube 4,
      (∑ S : Finset (Fin 4), w S * ∏ i ∈ S, (signBit (x i) : ℝ)) =
        ∑ S : Finset (Fin 4), w S * (character S x : ℝ) := by
    intro x
    exact Finset.sum_congr rfl fun S _ => by rw [character_eq_prod_th, Int.cast_prod]
  have hsplit : (fun x : Cube 4 => b +
        ∑ S : Finset (Fin 4), w S * ∏ i ∈ S, (signBit (x i) : ℝ)) =
      (fun _ : Cube 4 => b) +
        (∑ S : Finset (Fin 4), fun x : Cube 4 => w S * (character S x : ℝ)) := by
    funext x
    rw [hprod x]
    simp [Finset.sum_apply]
  rw [hsplit, topCoeff_add, topCoeff_finset_sum]
  have hb : topCoeff (fun _ : Cube 4 => b) = 0 := by
    have hfun : (fun _ : Cube 4 => b) = (fun x => b * (1 : ℝ)) := by
      funext x
      ring
    rw [hfun, topCoeff_const_mul, topCoeff_one, mul_zero]
  rw [hb, zero_add]
  refine Finset.sum_eq_zero fun S _ => ?_
  rw [topCoeff_const_mul]
  by_cases hwS : w S = 0
  · rw [hwS, zero_mul]
  · have hcard : S.card ≤ 3 := hw S hwS
    have hne : S ≠ Finset.univ := by
      intro h
      rw [h] at hcard
      simp at hcard
    rw [topCoeff_character, ite_eq_right hne, mul_zero]

/-- `ln ((1-η)/η) > 0`（`0 < η < 1/2`）。 -/
theorem log_ratio_pos {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 2) :
    0 < Real.log ((1 - η) / η) := by
  apply Real.log_pos
  rw [lt_div_iff₀ h0]
  linarith

theorem character_univ_eq_prod (x : Cube 4) :
    character (Finset.univ : Finset (Fin 4)) x = ∏ i : Fin 4, signBit (x i) := by
  rw [character_eq_prod_th]

/-- 标签的整数形式 `±1`。 -/
def gZ (x : Cube 4) : ℤ := if f x then 1 else -1

/-- 标签的实数形式 `±1`。 -/
noncomputable def gR (x : Cube 4) : ℝ := if f x then 1 else -1

theorem gR_eq_gZ (x : Cube 4) : gR x = (gZ x : ℝ) := by
  unfold gR gZ
  split <;> norm_num

/-- 立方体上的整数和（显式命名，便于与 `ℝ` 强转交互）。 -/
def sumCube (f : Cube 4 → ℤ) : ℤ := ∑ x : Cube 4, f x

theorem cast_sumCube (f : Cube 4 → ℤ) :
    ((sumCube f : ℤ) : ℝ) = ∑ x : Cube 4, (f x : ℝ) := by
  unfold sumCube
  push_cast
  rfl

/-- `∑ x, (±1) · ∏ i, signBit (x i) = -8`（干净标签的全支撑谱和）。 -/
theorem sum_label_fullprod :
    sumCube (fun x : Cube 4 => gZ x * ∏ i : Fin 4, signBit (x i)) = -8 := by
  unfold sumCube
  decide

/-- **真实 logit 的全支撑系数**：`topCoeff (c · f) = -8 c`（对任意 `η`）。 -/
theorem topCoeff_target (η : ℝ) :
    topCoeff (fun x : Cube 4 => Real.log ((1 - η) / η) * gR x) =
      -8 * Real.log ((1 - η) / η) := by
  have key : (∑ x : Cube 4, gR x * (character Finset.univ x : ℝ)) =
      ((sumCube (fun x : Cube 4 => gZ x * character Finset.univ x) : ℤ) : ℝ) := by
    rw [cast_sumCube]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [gR_eq_gZ x]
    push_cast
    ring
  have key2 : sumCube (fun x : Cube 4 => gZ x * character Finset.univ x) =
      sumCube (fun x : Cube 4 => gZ x * ∏ i : Fin 4, signBit (x i)) := by
    unfold sumCube
    refine Finset.sum_congr rfl fun x _ => ?_
    change gZ x * character Finset.univ x = gZ x * ∏ i : Fin 4, signBit (x i)
    rw [character_univ_eq_prod]
  unfold topCoeff
  calc (∑ x : Cube 4, (Real.log ((1 - η) / η) * gR x) *
        (character Finset.univ x : ℝ))
      = Real.log ((1 - η) / η) *
          (∑ x : Cube 4, gR x * (character Finset.univ x : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ = Real.log ((1 - η) / η) *
          ((sumCube (fun x : Cube 4 => gZ x * character Finset.univ x) : ℤ) : ℝ) := by
        rw [key]
    _ = Real.log ((1 - η) / η) *
          ((sumCube (fun x : Cube 4 => gZ x * ∏ i : Fin 4, signBit (x i)) : ℤ) : ℝ) := by
        rw [key2]
    _ = Real.log ((1 - η) / η) * (-8 : ℝ) := by
        rw [sum_label_fullprod]
        norm_num
    _ = -8 * Real.log ((1 - η) / η) := by ring

/-- **(D) 下界**：三阶 logit 不可能逐点报准真实后验。

证明：由 `σ` 单射，任何解 `L` 必须逐点等于 `c · f`。三阶多项式的全支撑系数泛函为 `0`
（`topCoeff_poly`），而 `c · f` 的为 `-8 c ≠ 0`（`topCoeff_target`），矛盾。 -/
theorem not_logitDegree_three {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 2) :
    ¬ LogitDegree η 3 := by
  rintro ⟨w, b, hw, heq⟩
  set cR : ℝ := Real.log ((1 - η) / η) with hcR
  have hcpos : 0 < cR := by
    rw [hcR]
    exact log_ratio_pos h0 h1
  have hL : ∀ x : Cube 4, b + ∑ S : Finset (Fin 4), w S * ∏ i ∈ S, (signBit (x i) : ℝ) =
      cR * gR x := by
    intro x
    have hpost : post η x = sigmoid (cR * gR x) := by
      rw [hcR]
      exact post_eq_sigmoid h0 h1 x
    have hx := heq x
    rw [hpost] at hx
    exact sigmoid_injective hx
  have e1 : topCoeff (fun x : Cube 4 => b +
      ∑ S : Finset (Fin 4), w S * ∏ i ∈ S, (signBit (x i) : ℝ)) = 0 := topCoeff_poly w b hw
  have e2 : topCoeff (fun x : Cube 4 => cR * gR x) = -8 * cR := by
    rw [hcR]
    exact topCoeff_target η
  have e3 : topCoeff (fun x : Cube 4 => b +
      ∑ S : Finset (Fin 4), w S * ∏ i ∈ S, (signBit (x i) : ℝ)) =
      topCoeff (fun x : Cube 4 => cR * gR x) := by
    unfold topCoeff
    refine Finset.sum_congr rfl fun x _ => ?_
    change (b + ∑ S : Finset (Fin 4), w S * ∏ i ∈ S, (signBit (x i) : ℝ)) *
        (character Finset.univ x : ℝ) = (cR * gR x) * (character Finset.univ x : ℝ)
    rw [hL x]
  rw [e1, e2] at e3
  linarith

/-- **(D) 报准门槛**：`0 < η < 1/2` 时 `r_prob = 4`——四阶可达、三阶不可达。 -/
theorem c1_prob_four {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 2) :
    LogitDegree η 4 ∧ ¬ LogitDegree η 3 :=
  ⟨logitDegree_four h0 h1, not_logitDegree_three h0 h1⟩

end Probability

end MathlibEnv.V4
