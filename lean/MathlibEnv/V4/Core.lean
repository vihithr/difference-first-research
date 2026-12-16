/-
# MathlibEnv.V4.Core

V4 共享底座（plan_v4 §1「Lean 4 共同约定」）。

包含：
* `Cube n = Fin n → Bool`、符号转换 `signBit`、`ZMod 2` 转换 `toZMod`；
* 特征函数 `chi`（以 `Fin n → ZMod 2` 为指数）与 `character`（以 `Finset` 为支撑），
  以及求和、乘积、翻转、正交、一阶矩等基本引理；
* 因子化 `FactorsOn`、动态同余 `Cong`；
* 严格线性阈值 `StrictLTF`、共享编码可读任务 `Readable`、`HasK`；
* 联合矩 `JointMoment`、符号公共来源 `SignedSource`；
* 差异边 `DiffSet` 与 XOR 切分引理 `base_xor_cut_symmDiff`、`base_new_edge_iff_not_factorsOn`。

本文件只依赖 Mathlib 与只读 V2 模块；V1–V3 的既有模块不被修改。
所有陈述为完整量词；`#print axioms` 允许集为 `propext / Classical.choice / Quot.sound`。
-/
import Mathlib
import MathlibEnv.Track3_Fourier
import MathlibEnv.Track5b_BellMoore

open Finset
open scoped BigOperators

namespace MathlibEnv.V4

/-! ## 1. 立方体、符号与 ZMod 2 -/

/-- `n` 维布尔立方体。 -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- Bool 的符号：`true ↦ -1`，`false ↦ 1`。 -/
def signBit (b : Bool) : ℤ := if b then -1 else 1

@[simp] theorem signBit_false : signBit false = 1 := rfl

@[simp] theorem signBit_true : signBit true = -1 := rfl

@[simp] theorem signBit_not (b : Bool) : signBit (!b) = -signBit b := by
  cases b <;> rfl

theorem signBit_ne_zero (b : Bool) : signBit b ≠ 0 := by
  cases b <;> decide

theorem signBit_mul_self (b : Bool) : signBit b * signBit b = 1 := by
  cases b <;> decide

theorem signBit_eq_one_or_neg_one (b : Bool) : signBit b = 1 ∨ signBit b = -1 := by
  cases b <;> simp

theorem signBit_injective : Function.Injective signBit := by
  intro a b h
  cases a <;> cases b <;> simp_all

/-- Bool 到 `ZMod 2` 的转换。 -/
def toZMod (b : Bool) : ZMod 2 := if b then 1 else 0

@[simp] theorem toZMod_false : toZMod false = 0 := rfl

@[simp] theorem toZMod_true : toZMod true = 1 := rfl

/-- `ZMod 2` 的元素只有 `0` 与 `1`。 -/
theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h := ZMod.val_lt a
  have h2 : a.val = 0 ∨ a.val = 1 := by omega
  rcases h2 with h0 | h1
  · exact Or.inl ((ZMod.val_eq_zero a).mp h0)
  · exact Or.inr ((ZMod.val_eq_one (by decide) a).mp h1)

/-- `ZMod 2` 中每个元素的二倍为零。 -/
theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · rfl
  · decide

/-- `ZMod 2` 中 `c + d = 0 ↔ c = d`。 -/
theorem zmod2_add_eq_zero_iff {n : ℕ} {c d : Fin n → ZMod 2} : c + d = 0 ↔ c = d := by
  constructor
  · intro h
    funext i
    have hi := congr_fun h i
    simp only [Pi.add_apply, Pi.zero_apply] at hi
    rcases zmod2_eq_zero_or_one (c i) with hc | hc <;>
      rcases zmod2_eq_zero_or_one (d i) with hd | hd
    · rw [hc, hd]
    · rw [hc, hd] at hi; exact absurd hi (by decide)
    · rw [hc, hd] at hi; exact absurd hi (by decide)
    · rw [hc, hd]
  · intro h
    funext i
    simp only [Pi.add_apply, Pi.zero_apply]
    rw [congr_fun h i, zmod2_add_self]

/-! ## 2. 特征函数 -/

/-- 以 `ZMod 2` 系数为指数的 Walsh 特征：`χ_c(x) = ∏ i, signBit (x i) ^ (c i)`。 -/
def chi {n : ℕ} (c : Fin n → ZMod 2) (x : Cube n) : ℤ :=
  ∏ i : Fin n, if c i = 0 then 1 else signBit (x i)

/-- 集合支撑的指示函数（取值 `0/1`）。 -/
def suppZ {n : ℕ} (S : Finset (Fin n)) : Fin n → ZMod 2 := fun i => if i ∈ S then 1 else 0

/-- 集合支撑的 Walsh 特征 `χ_S(x) = ∏_{i ∈ S} signBit (x i)`。 -/
def character {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℤ := chi (suppZ S) x

/-- 单坐标指示向量。 -/
def coordZ {n : ℕ} (i : Fin n) : Fin n → ZMod 2 := Pi.single i 1

theorem coordZ_apply {n : ℕ} (i j : Fin n) : coordZ i j = if j = i then 1 else 0 := by
  simp [coordZ, Pi.single_apply]

theorem suppZ_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    suppZ S i = if i ∈ S then 1 else 0 := rfl

@[simp] theorem chi_zero {n : ℕ} (x : Cube n) : chi (0 : Fin n → ZMod 2) x = 1 := by
  simp [chi]

theorem chi_factor_mul (a b : ZMod 2) (s : ℤ) (hs : s * s = 1) :
    (if a = 0 then 1 else s) * (if b = 0 then 1 else s) =
      (if a + b = 0 then 1 else s) := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp
  · simp
  · simp
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11]
    simp [h10, hs]

/-- 特征的乘积律：`χ_c · χ_d = χ_{c+d}`。 -/
theorem chi_mul {n : ℕ} (c d : Fin n → ZMod 2) (x : Cube n) :
    chi c x * chi d x = chi (c + d) x := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact chi_factor_mul (c i) (d i) (signBit (x i)) (signBit_mul_self (x i))

/-- 坐标特征正好是单坐标符号。 -/
theorem chi_coordZ {n : ℕ} (i : Fin n) (x : Cube n) :
    chi (coordZ i) x = signBit (x i) := by
  unfold chi
  rw [Finset.prod_eq_single i]
  · simp [coordZ_apply]
  · intro j _ hji
    have h : coordZ i j = 0 := by rw [coordZ_apply]; simp [hji]
    simp [h]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- 翻转第 `i` 个坐标。 -/
def flipAt {n : ℕ} (i : Fin n) (x : Cube n) : Cube n := Function.update x i (!x i)

theorem flipAt_involutive {n : ℕ} (i : Fin n) : Function.Involutive (flipAt i) := by
  intro x
  funext j
  unfold flipAt
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- 非零系数特征在翻转某个非零坐标后变号。 -/
theorem chi_flipAt {n : ℕ} {c : Fin n → ZMod 2} {i : Fin n} (hi : c i ≠ 0)
    (x : Cube n) : chi c (flipAt i x) = -chi c x := by
  have hci1 : c i = 1 := by
    rcases zmod2_eq_zero_or_one (c i) with h | h
    · exact absurd h hi
    · exact h
  unfold chi flipAt
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j => if c j = 0 then 1 else signBit ((Function.update x i (!x i)) j)) (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j => if c j = 0 then 1 else signBit (x j)) (Finset.mem_univ i)]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hFi : (if c i = 0 then 1 else signBit ((Function.update x i (!x i)) i)) =
      -(if c i = 0 then 1 else signBit (x i)) := by
    rw [hci1]
    simp [h10, Function.update_self, signBit_not]
  have hprod : ∏ j ∈ Finset.univ.erase i,
        (if c j = 0 then 1 else signBit ((Function.update x i (!x i)) j)) =
      ∏ j ∈ Finset.univ.erase i, (if c j = 0 then 1 else signBit (x j)) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    rw [Function.update_of_ne hji]
  rw [hFi, hprod]
  ring

/-- 非零特征在立方体上的和为零。 -/
theorem sum_chi_eq_zero {n : ℕ} {c : Fin n → ZMod 2} (hc : c ≠ 0) :
    ∑ x : Cube n, chi c x = 0 := by
  have h_exists : ∃ i, c i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hc (funext fun i => by simpa using h i)
  obtain ⟨i, hi⟩ := h_exists
  have hcomp : ∑ x : Cube n, chi c (flipAt i x) = ∑ x : Cube n, chi c x := by
    have := Equiv.sum_comp (flipAt_involutive i).toPerm (chi c)
    simpa using this
  have hflip : ∑ x : Cube n, chi c (flipAt i x) = ∑ x : Cube n, -chi c x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    exact chi_flipAt hi x
  rw [hflip, Finset.sum_neg_distrib] at hcomp
  linarith

/-- 立方体基数：`2^n`。 -/
theorem card_cube (n : ℕ) : Fintype.card (Cube n) = 2 ^ n := by
  rw [Fintype.card_pi]
  simp [Fintype.card_bool]

/-- 立方体上常值 `1` 的和为 `2^n`。 -/
theorem sum_one_cube (n : ℕ) : ∑ _x : Cube n, (1 : ℤ) = (2 : ℤ) ^ n := by
  rw [Finset.sum_const, Finset.card_univ, card_cube]
  simp [nsmul_eq_mul, Nat.cast_pow]

/-- 任意特征的立方体和：`c = 0` 时为 `2^n`，否则为 `0`。 -/
theorem sum_chi {n : ℕ} (c : Fin n → ZMod 2) :
    ∑ x : Cube n, chi c x = if c = 0 then (2 : ℤ) ^ n else 0 := by
  by_cases h : c = 0
  · rw [if_pos h, h]
    simp [chi, sum_one_cube]
  · rw [if_neg h]
    exact sum_chi_eq_zero h

/-- `ZMod 2` 中 `1 ≠ 0`。 -/
theorem zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

/-- `ZMod 2` 中 `1 + 1 = 0`。 -/
theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

/-- 特征的正交性：`∑_x χ_c(x) χ_d(x)` 在 `c = d` 时为 `2^n`，否则为 `0`。 -/
theorem sum_chi_mul_chi {n : ℕ} (c d : Fin n → ZMod 2) :
    ∑ x : Cube n, chi c x * chi d x = if c = d then (2 : ℤ) ^ n else 0 := by
  have hcongr : ∀ x : Cube n, chi c x * chi d x = chi (c + d) x := fun x => chi_mul c d x
  simp_rw [hcongr]
  rw [sum_chi]
  have hiff : c + d = 0 ↔ c = d := zmod2_add_eq_zero_iff
  by_cases h : c = d
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun hh => h (hiff.mp hh)), if_neg h]

theorem suppZ_eq_zero_iff {n : ℕ} {S : Finset (Fin n)} : suppZ S = 0 ↔ S = ∅ := by
  constructor
  · intro h
    ext i
    by_cases hi : i ∈ S
    · have := congr_fun h i
      simp [suppZ, hi] at this
    · simp [hi]
  · intro h
    rw [h]
    funext i
    simp [suppZ]

/-- 集合支撑特征：非空支撑上立方体和为零。 -/
theorem sum_character_eq_zero {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    ∑ x : Cube n, character S x = 0 := by
  unfold character
  apply sum_chi_eq_zero
  intro h
  exact hS.ne_empty (suppZ_eq_zero_iff.mp h)

/-- `suppZ S + 单点指示 = 0 ↔ S = {i}`。 -/
theorem suppZ_add_coordZ_eq_zero_iff {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    suppZ S + coordZ i = 0 ↔ S = {i} := by
  constructor
  · intro h
    have hi : i ∈ S := by
      by_contra hi
      have h1 := congr_fun h i
      rw [Pi.add_apply, suppZ_apply, coordZ_apply, if_neg hi, if_pos rfl] at h1
      rw [zero_add] at h1
      exact absurd h1 zmod2_one_ne_zero
    have hsub : S ⊆ {i} := by
      intro j hj
      by_contra hji
      have hne : j ≠ i := by simpa using hji
      have h1 := congr_fun h j
      rw [Pi.add_apply, suppZ_apply, coordZ_apply, if_pos hj, if_neg hne] at h1
      rw [add_zero] at h1
      exact absurd h1 zmod2_one_ne_zero
    exact (Finset.eq_singleton_iff_unique_mem).mpr ⟨hi, fun j hj => by simpa using hsub hj⟩
  · intro h
    subst h
    funext j
    rw [Pi.add_apply, suppZ_apply, coordZ_apply]
    by_cases hji : j = i
    · rw [hji, if_pos (Finset.mem_singleton_self i), if_pos rfl]
      exact zmod2_one_add_one
    · rw [if_neg (by simpa using hji), if_neg hji]
      rfl

/-- 特征与坐标符号的乘积是一阶矩特征。 -/
theorem character_mul_signBit {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (x : Cube n) :
    character S x * signBit (x i) = chi (suppZ S + coordZ i) x := by
  unfold character
  rw [← chi_coordZ i x, ← chi_mul]

/-- 一阶矩和：`∑_x χ_S(x) · signBit(x i)` 当 `S = {i}` 时为 `2^n`，否则为 `0`。 -/
theorem sum_character_mul_signBit {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    ∑ x : Cube n, character S x * signBit (x i) =
      if S = {i} then (2 : ℤ) ^ n else 0 := by
  have hcongr : ∀ x : Cube n, character S x * signBit (x i) =
      chi (suppZ S + coordZ i) x := fun x => character_mul_signBit S i x
  simp_rw [hcongr]
  rw [sum_chi]
  by_cases h : S = {i}
  · rw [if_pos (suppZ_add_coordZ_eq_zero_iff S i |>.mpr h), if_pos h]
  · rw [if_neg (fun hh => h ((suppZ_add_coordZ_eq_zero_iff S i).mp hh)), if_neg h]

/-! ## 3. 因子化与动态同余 -/

/-- 在允许整体 `W` 上，`g` 由 `q` 决定。 -/
def FactorsOn {X : Type*} {B : Type*} {C : Type*} (W : Set X) (g : X → C) (q : X → B) : Prop :=
  ∀ ⦃x x'⦄, x ∈ W → x' ∈ W → q x = q x' → g x = g x'

/-- 动态同余：`f` 保持 `q` 的纤维。 -/
def Cong {X : Type*} {B : Type*} (f : X → X) (q : X → B) : Prop :=
  ∀ x x', q x = q x' → q (f x) = q (f x')

theorem factorsOn_univ_iff {X : Type*} {B : Type*} {C : Type*} (g : X → C) (q : X → B) :
    FactorsOn Set.univ g q ↔ Function.FactorsThrough g q := by
  constructor
  · intro h a b hab
    exact h trivial trivial hab
  · intro h x x' _ _ hq
    exact h hq

theorem factorsThrough_trans {α : Type*} {β : Type*} {γ : Type*} {δ : Type*}
    {q : α → β} {r : α → γ} {s : α → δ}
    (h1 : Function.FactorsThrough r q) (h2 : Function.FactorsThrough s r) :
    Function.FactorsThrough s q := by
  intro a b hab
  exact h2 (h1 hab)

/-! ## 4. 严格线性阈值、可读任务与共享编码 -/

/-- 整数符号函数（三值）。 -/
def sgn (z : ℤ) : ℤ := if 0 < z then 1 else if z < 0 then -1 else 0

/-- 严格线性阈值函数：存在实权重与偏置使所有点严格同号。 -/
def StrictLTF {n : ℕ} (g : Cube n → ℤ) : Prop :=
  ∃ (w : Fin n → ℝ) (b : ℝ), ∀ z : Cube n,
    0 < (g z : ℝ) * (b + ∑ i, w i * (signBit (z i) : ℝ))

/-- 在编码 `e` 下，任务 `S` 可用一个严格线性头读出。 -/
def Readable {n : ℕ} (e : Equiv.Perm (Cube n)) (S : Finset (Fin n)) : Prop :=
  StrictLTF (fun z => character S (e.symm z))

/-- `HasK n k`：存在一个立方体双射，使至少 `k` 个非空 Walsh 任务同时可读。 -/
def HasK (n k : ℕ) : Prop :=
  ∃ (e : Equiv.Perm (Cube n)) (tasks : Finset (Finset (Fin n))),
    tasks.card = k ∧ ∀ S ∈ tasks, S.Nonempty ∧ Readable e S

/-- `k` 阶联合矩。 -/
def JointMoment {n m : ℕ} (g : Fin m → Cube n → ℤ) (J : Finset (Fin m)) : ℤ :=
  ∑ z : Cube n, ∏ j ∈ J, g j z

/-- 全部读数为 `±1`。 -/
def IsSignReadout {n : ℕ} (g : Cube n → ℤ) : Prop :=
  ∀ z, g z = 1 ∨ g z = -1

/-- 读数两两不同且不互为相反数。 -/
def PairwiseDistinctUpToSign {n m : ℕ} (g : Fin m → Cube n → ℤ) : Prop :=
  ∀ i j, i ≠ j → g i ≠ g j ∧ g i ≠ -g j

/-- 公共符号来源：存在一个立方体双射、互不相同的非空支撑与翻号。 -/
def SignedSource {n m : ℕ} (g : Fin m → Cube n → ℤ) : Prop :=
  ∃ (e : Equiv.Perm (Cube n)) (S : Fin m → Finset (Fin n)) (flip : Fin m → Bool),
    (∀ i, (S i).Nonempty) ∧ Function.Injective S ∧
      ∀ i z, g i z = signBit (flip i) * character (S i) (e z)

/-! ## 5. 差异边与 XOR 切分 -/

/-- 二元读数的差异边集合。 -/
def DiffSet {X : Type*} (g : X → Bool) : X → X → Prop := fun x y => g x ≠ g y

/-- XOR 切分的边满足 `D(a ⊕ b) = D(a) △ D(b)`（逐点形式）。 -/
theorem base_xor_cut_symmDiff {X : Type*} (f g : X → Bool) (x y : X) :
    (Bool.xor (f x) (g x) ≠ Bool.xor (f y) (g y)) ↔
      ((f x ≠ f y) ∧ ¬(g x ≠ g y)) ∨ ((g x ≠ g y) ∧ ¬(f x ≠ f y)) := by
  rcases f x <;> rcases f y <;> rcases g x <;> rcases g y <;> simp

/-- 新的切分边存在，等价于旧读数 `q` 不能决定新读数 `g`。 -/
theorem base_new_edge_iff_not_factorsOn {X : Type*} (q g : X → Bool) :
    (∃ x x', q x = q x' ∧ g x ≠ g x') ↔ ¬ FactorsOn Set.univ g q := by
  constructor
  · rintro ⟨x, x', hq, hg⟩ h
    exact hg (h trivial trivial hq)
  · intro h
    unfold FactorsOn at h
    push Not at h
    obtain ⟨x, x', -, -, hq, hg⟩ := h
    exact ⟨x, x', hq, hg⟩

/-! ## 6. 严格线性阈值的矩障碍 -/

/-- 零阶矩。 -/
def zerothMoment {n : ℕ} (g : Cube n → ℤ) : ℤ := ∑ z : Cube n, g z

/-- 第 `i` 个一阶矩。 -/
def firstMoment {n : ℕ} (g : Cube n → ℤ) (i : Fin n) : ℤ := ∑ z : Cube n, g z * signBit (z i)

/-- 有限和的仿射展开（线性性）：`∑ G·(b + ∑ w_i S_i) = b∑G + ∑ w_i ∑ G·S_i`。 -/
theorem sum_affine_expand {n : ℕ} (G : Cube n → ℝ) (w : Fin n → ℝ) (b : ℝ)
    (S : Fin n → Cube n → ℝ) :
    ∑ z : Cube n, G z * (b + ∑ i, w i * S i z) =
      b * (∑ z : Cube n, G z) + ∑ i, w i * (∑ z : Cube n, G z * S i z) := by
  have h1 : ∑ z : Cube n, G z * (b + ∑ i, w i * S i z) =
      (∑ z : Cube n, G z * b) + ∑ z : Cube n, G z * (∑ i, w i * S i z) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => by ring
  rw [h1]
  have h2 : ∑ z : Cube n, G z * b = b * ∑ z : Cube n, G z := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  have h3 : ∑ z : Cube n, G z * (∑ i, w i * S i z) =
      ∑ i, w i * (∑ z : Cube n, G z * S i z) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [h2, h3]

/-- 若零阶矩与全部一阶矩为零，则 `g` 不是严格线性阈值。 -/
theorem not_strictLTF_of_moments_zero {n : ℕ} {g : Cube n → ℤ}
    (h0 : zerothMoment g = 0) (h1 : ∀ i, firstMoment g i = 0) : ¬ StrictLTF g := by
  rintro ⟨w, b, hpos⟩
  have hsumpos : 0 < ∑ z : Cube n, (g z : ℝ) * (b + ∑ i, w i * (signBit (z i) : ℝ)) :=
    Finset.sum_pos (fun z _ => hpos z) Finset.univ_nonempty
  have hcast0 : ((zerothMoment g : ℤ) : ℝ) = ∑ z : Cube n, (g z : ℝ) := by
    unfold zerothMoment
    push_cast
    ring
  have hcast1 : ∀ i : Fin n,
      ((firstMoment g i : ℤ) : ℝ) = ∑ z : Cube n, (g z : ℝ) * (signBit (z i) : ℝ) := by
    intro i
    unfold firstMoment
    push_cast
    ring
  have hid : ∑ z : Cube n, (g z : ℝ) * (b + ∑ i, w i * (signBit (z i) : ℝ)) =
      b * ((zerothMoment g : ℤ) : ℝ) + ∑ i, w i * ((firstMoment g i : ℤ) : ℝ) := by
    rw [sum_affine_expand (fun z => (g z : ℝ)) w b (fun i z => (signBit (z i) : ℝ))]
    rw [← hcast0]
    simp only [hcast1]
  rw [hid] at hsumpos
  have h0' : ((zerothMoment g : ℤ) : ℝ) = 0 := by rw [h0]; norm_num
  have h1' : ∀ i, ((firstMoment g i : ℤ) : ℝ) = 0 := by
    intro i; rw [h1 i]; norm_num
  simp only [h0', h1', mul_zero, Finset.sum_const_zero, add_zero] at hsumpos
  exact absurd hsumpos (lt_irrefl (0 : ℝ))

/-- 非空支撑特征的和为零。 -/
theorem zerothMoment_character {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    zerothMoment (fun z => character S z) = 0 :=
  sum_character_eq_zero hS

/-- 特征的一阶矩。 -/
theorem firstMoment_character {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    firstMoment (fun z => character S z) i = if S = {i} then (2 : ℤ) ^ n else 0 :=
  sum_character_mul_signBit S i

/-- 支撑大小至少二的 Walsh 特征不是严格线性阈值。 -/
theorem character_not_strictLTF {n : ℕ} {S : Finset (Fin n)} (hS : 2 ≤ S.card) :
    ¬ StrictLTF (fun z => character S z) := by
  apply not_strictLTF_of_moments_zero
  · exact zerothMoment_character (Finset.card_pos.mp (by omega))
  · intro i
    rw [firstMoment_character]
    have hne : S ≠ {i} := by
      intro h
      rw [h] at hS
      simp at hS
    simp [hne]

end MathlibEnv.V4
