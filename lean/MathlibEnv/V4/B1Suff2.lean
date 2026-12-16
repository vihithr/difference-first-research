/-
Copyright (c) 2025 V4 project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# B1 充分方向（`m ≥ 2`）：最终拼装

本文件交付题书 `11` §B1 的**充分方向**并在两个方向齐备后给出完整充要判据：

* `b1_common_source_suffices`：若一组取值 `±1`、非常值、两两不同且不互为相反数的
  读数 `g : Fin m → Cube n → ℤ`（`m ≥ 2`）满足乘积矩条件
  `∀ 非空 J, JointMoment g J ∈ {0, ±2^n}`，则存在公共符号来源 `SignedSource g`。
* `b1_common_source_iff`：在上述假设下，`SignedSource g` 当且仅当乘积矩条件成立
  （必要方向由 `Compatibility.b1_product_necessary` 提供）。

## 证明结构

1. `signProfile` / `coordProfile` / `profile_fibre_card`：把 `±1` 读数族编码成
   布尔模式映射，用 `B1Suff.uniform_fibre_of_balanced_moments` 得到每个模式的
   纤维基数乘以 `2^m` 恰为立方体点数。
2. `signedSource_of_balanced_family`（情形 (a)）：若所有非空联合矩为零，由均匀性
   得到 `m ≤ n`；取坐标投影模型 `χ_{castLE i}`，对其再用一次均匀性，用
   `B1Suff.exists_perm_of_fibre_card_eq` 逐纤维编号得到公共立方体双射。
3. `signedSource_lift_peel`（情形 (b) 的抬升）：若 `g i₀ = c · ∏_{j∈K} g j`
   （`c = ±1`）且剩余指标（经 `Fin.succAbove i₀` 重标号）已有公共符号来源，
   则把 `g i₀` 的支撑取为剩余支撑的对称差、符号取为 `c` 乘剩余翻号，
   并借 `hd` 说明该新支撑与其余支撑互异，从而拼回 `g` 的公共来源。
   （辅助：`character_empty`。）
4. `b1_common_source_suffices_aux`：对 `m` 作强归纳拼装 (a)、(b)：要么所有非空
   联合矩为零，要么某个非空乘积恒为常数 `±1` 并剥离一个指标递归。
5. `b1_common_source_suffices`（`m ≥ 2`）与 `b1_common_source_iff`
   （仅当方向调用 `Compatibility.b1_product_necessary`）。

## 状态（COMPLETE）

* `b1_common_source_suffices`：已证明，无额外假设、未弱化量词。
* `b1_common_source_iff`：已证明（两个方向）。
* 本文件编译通过（`lake env lean MathlibEnv/V4/B1Suff2.lean`，exit 0，0 error），
  不含任何被禁用的占位证明、公理声明、外部实现或编译期求值机制
  （任务书 FORBIDDEN 清单逐项为零）；公理依赖经 `#print` 核查仅为
  `[propext, Classical.choice, Quot.sound]`。
* 可选的“不许翻号”变体（情形 (b) 中 `flip` 恒为 `false`）**未**形式化；
  它不属于本次交付的充要判据。
-/
import MathlibEnv.V4.Core
import MathlibEnv.V4.B1Suff
import MathlibEnv.V4.Compatibility

open Finset
open scoped BigOperators

namespace MathlibEnv.V4

/-! ## 1. 符号模式与坐标投影模型 -/

/-- 符号模式：把一组取 `±1` 的读数编码成布尔向量（`1 ↦ false`，`-1 ↦ true`）。 -/
def signProfile {n m : ℕ} (g : Fin m → Cube n → ℤ) (x : Cube n) : Fin m → Bool :=
  fun i => if g i x = 1 then false else true

/-- 坐标投影模式：取 `n` 维立方体的前 `m` 个坐标（`h : m ≤ n`）。 -/
def coordProfile {n m : ℕ} (h : m ≤ n) (x : Cube n) : Fin m → Bool :=
  fun i => x (Fin.castLE h i)

/-- 坐标投影模型：支撑为 `{castLE h i}` 的 Walsh 特征族。 -/
def coordModel {n m : ℕ} (h : m ≤ n) : Fin m → Cube n → ℤ :=
  fun i x => character ({Fin.castLE h i} : Finset (Fin n)) x

/-- 符号模式精确还原读数。 -/
theorem signProfile_spec {n m : ℕ} {g : Fin m → Cube n → ℤ}
    (hs : ∀ i z, g i z = 1 ∨ g i z = -1) (i : Fin m) (z : Cube n) :
    g i z = signBit (signProfile g z i) :=
  (signBit_ite_eq (hs i z)).symm

/-- 坐标投影模型等于对应投影模式的符号。 -/
theorem coordModel_spec {n m : ℕ} (h : m ≤ n) (i : Fin m) (x : Cube n) :
    coordModel h i x = signBit (coordProfile h x i) :=
  character_singleton_b1suff (Fin.castLE h i) x

/-- **纤维基数引理**：若读数族 `f` 的每个值都是模式 `p` 的符号，且所有非空联合矩
为零，则每个模式的纤维基数乘以 `2^m` 恰为空间点数。 -/
theorem profile_fibre_card {m : ℕ} {α : Type*} [Fintype α]
    (f : Fin m → α → ℤ) (p : α → Fin m → Bool)
    (hp : ∀ i x, f i x = signBit (p x i))
    (hf : ∀ i x, f i x = 1 ∨ f i x = -1)
    (hmom : ∀ J : Finset (Fin m), J.Nonempty → ∑ x : α, ∏ i ∈ J, f i x = 0)
    (b : Fin m → Bool) :
    Fintype.card {x : α // p x = b} * 2 ^ m = Fintype.card α := by
  have h := uniform_fibre_of_balanced_moments m f hf hmom b
  rw [← h]
  congr 1
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  constructor
  · intro hx i
    rw [hp i x, hx]
  · intro hx
    funext i
    exact signBit_injective ((hp i x).symm.trans (hx i))

/-! ## 2. 情形 (a)：所有非空乘积都平衡 -/

/-- **情形 (a)**：若一族 `±1` 读数的所有非空联合矩为零，则它有公共符号来源。
取 `n` 维立方体的前 `m` 个坐标作模型，均匀性给出 `m ≤ n`，再逐纤维编号。 -/
theorem signedSource_of_balanced_family {n m : ℕ} (g : Fin m → Cube n → ℤ)
    (hs : ∀ i z, g i z = 1 ∨ g i z = -1)
    (hmom : ∀ J : Finset (Fin m), J.Nonempty → JointMoment g J = 0) :
    SignedSource g := by
  classical
  have hmom' : ∀ J : Finset (Fin m), J.Nonempty → ∑ x : Cube n, ∏ i ∈ J, g i x = 0 :=
    fun J hJ => hmom J hJ
  -- 每个模式的纤维基数乘以 `2^m` 为 `2^n`
  have hcard_g : ∀ b : Fin m → Bool,
      Fintype.card {x : Cube n // signProfile g x = b} * 2 ^ m = 2 ^ n := by
    intro b
    have h := profile_fibre_card g (signProfile g) (signProfile_spec hs) hs hmom' b
    rwa [card_cube] at h
  -- 由此推出 `m ≤ n`
  have hle : m ≤ n := by
    have hb := hcard_g (fun _ => false)
    have hpos : 0 < Fintype.card {x : Cube n // signProfile g x = (fun _ => false)} := by
      by_contra h0
      have hzero : Fintype.card {x : Cube n // signProfile g x = (fun _ => false)} = 0 := by
        omega
      rw [hzero, Nat.zero_mul] at hb
      exact (by positivity : (2 : ℕ) ^ n ≠ 0) hb.symm
    have h1 : 2 ^ m ≤ 2 ^ n := by
      have h2 : 1 * 2 ^ m ≤
          Fintype.card {x : Cube n // signProfile g x = (fun _ => false)} * 2 ^ m :=
        Nat.mul_le_mul_right _ (by omega)
      rwa [one_mul, hb] at h2
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h1
  -- 坐标投影模型的所有非空联合矩为零
  have hψ_mom : ∀ J : Finset (Fin m), J.Nonempty →
      ∑ x : Cube n, ∏ i ∈ J, coordModel hle i x = 0 := by
    intro J hJ
    have hSne : (J.image (Fin.castLE hle)).Nonempty := hJ.image _
    have hprod : ∀ x : Cube n,
        ∏ i ∈ J, coordModel hle i x = character (J.image (Fin.castLE hle)) x := by
      intro x
      calc ∏ i ∈ J, coordModel hle i x
          = ∏ i ∈ J, signBit (x (Fin.castLE hle i)) :=
            Finset.prod_congr rfl (fun i _ => coordModel_spec hle i x)
        _ = ∏ j ∈ J.image (Fin.castLE hle), signBit (x j) := by
            rw [Finset.prod_image (f := fun j : Fin n => signBit (x j))
              (s := J) (g := Fin.castLE hle)
              ((Fin.castLE_injective hle).injOn.mono (Set.subset_univ _))]
        _ = character (J.image (Fin.castLE hle)) x := (character_eq_prod _ _).symm
    rw [Finset.sum_congr rfl (fun x _ => hprod x)]
    exact sum_character_eq_zero hSne
  -- 两族在每个模式上的纤维基数相同
  have hfib : ∀ b : Fin m → Bool,
      Fintype.card {x : Cube n // coordProfile hle x = b} =
      Fintype.card {x : Cube n // signProfile g x = b} := by
    intro b
    have h1 : Fintype.card {x : Cube n // coordProfile hle x = b} * 2 ^ m = 2 ^ n := by
      have h := profile_fibre_card (coordModel hle) (coordProfile hle) (coordModel_spec hle)
        (fun i x => character_eq_one_or_neg_one _ _) hψ_mom b
      rwa [card_cube] at h
    exact Nat.mul_right_cancel (by positivity) (h1.trans (hcard_g b).symm)
  obtain ⟨e, he⟩ := exists_perm_of_fibre_card_eq (coordProfile hle) (signProfile g) hfib
  refine ⟨e.symm, fun i => {Fin.castLE hle i}, fun _ => false, ?_, ?_, ?_⟩
  · intro i
    exact ⟨Fin.castLE hle i, Finset.mem_singleton_self _⟩
  · intro i j hij
    exact Fin.castLE_injective hle (Finset.singleton_inj.mp hij)
  · intro i z
    rw [signBit_false, one_mul]
    have h1 : signProfile g z i = coordProfile hle (e.symm z) i := by
      have h := congrFun (he (e.symm z)) i
      simpa using h
    calc g i z = signBit (signProfile g z i) := signProfile_spec hs i z
      _ = signBit (coordProfile hle (e.symm z) i) := by rw [h1]
      _ = coordModel hle i (e.symm z) := (coordModel_spec hle i (e.symm z)).symm
      _ = character ({Fin.castLE hle i} : Finset (Fin n)) (e.symm z) := rfl

/-! ## 3. 情形 (b)：剥离一个指标 -/

/-- 空支撑的特征恒为 `1`。 -/
theorem character_empty {n : ℕ} (x : Cube n) :
    character (∅ : Finset (Fin n)) x = 1 := by
  have h : suppZ (∅ : Finset (Fin n)) = 0 := by
    funext i
    simp [suppZ]
  unfold character
  rw [h, chi_zero]

/-- **情形 (b) 的抬升**：若 `g` 在指标 `i₀` 处被剥离成其余指标的乘积乘常数，
且其余指标（经 `Fin.succAbove i₀` 重标号）已有公共符号来源，则 `g` 也有。
`K` 是剥离时用到的指标集（不含 `i₀`）。 -/
theorem signedSource_lift_peel {n m' : ℕ} {g : Fin (m' + 1) → Cube n → ℤ}
    (hn : ∀ i, ∃ z z', g i z ≠ g i z')
    (hd : PairwiseDistinctUpToSign g)
    (i₀ : Fin (m' + 1)) (K : Finset (Fin (m' + 1)))
    (hK : ∀ j ∈ K, j ≠ i₀)
    (c : ℤ) (hcpm : c = 1 ∨ c = -1)
    (hrel : ∀ z, g i₀ z = c * ∏ j ∈ K, g j z)
    (g' : Fin m' → Cube n → ℤ)
    (hg'def : ∀ k z, g' k z = g (Fin.succAbove i₀ k) z)
    (hsrc' : SignedSource g') : SignedSource g := by
  classical
  obtain ⟨e, S', flip', hne', hinj', hprop'⟩ := hsrc'
  -- 补集指标到 `Fin m'` 的逆标号
  let kOf : (j : Fin (m' + 1)) → j ≠ i₀ → Fin m' :=
    fun j hj => Classical.choose (Fin.exists_succAbove_eq hj)
  have hkOf : ∀ (j : Fin (m' + 1)) (hj : j ≠ i₀),
      Fin.succAbove i₀ (kOf j hj) = j :=
    fun j hj => Classical.choose_spec (Fin.exists_succAbove_eq hj)
  -- 在所有指标上定义的“若等于 `i₀` 则用默认值”的版本
  let STilde : Fin (m' + 1) → Finset (Fin n) := fun j =>
    if hj : j = i₀ then ∅ else S' (kOf j hj)
  let flipTilde : Fin (m' + 1) → Bool := fun j =>
    if hj : j = i₀ then false else flip' (kOf j hj)
  have hSTilde : ∀ (j : Fin (m' + 1)) (hj : j ≠ i₀), STilde j = S' (kOf j hj) := by
    intro j hj
    dsimp only [STilde]
    rw [dif_neg hj]
  have hflipTilde : ∀ (j : Fin (m' + 1)) (hj : j ≠ i₀),
      flipTilde j = flip' (kOf j hj) := by
    intro j hj
    dsimp only [flipTilde]
    rw [dif_neg hj]
  -- 剥离后 `i₀` 的支撑与符号
  set Snew : Finset (Fin n) := supportZ (∑ j ∈ K, suppZ (STilde j)) with hSnewdef
  set const : ℤ := c * ∏ j ∈ K, signBit (flipTilde j) with hconstdef
  have hconstpm : const = 1 ∨ const = -1 := by
    have hp : (∏ j ∈ K, signBit (flipTilde j)) = 1 ∨
        (∏ j ∈ K, signBit (flipTilde j)) = -1 :=
      prod_eq_one_or_neg_one (fun j => signBit (flipTilde j))
        (fun j => signBit_eq_one_or_neg_one _) K
    rw [hconstdef]
    rcases hcpm with hc | hc <;> rcases hp with hp | hp <;> rw [hc, hp] <;> norm_num
  let flipNew : Bool := if const = 1 then false else true
  have hflipNew : signBit flipNew = const := signBit_ite_eq hconstpm
  -- 剩余指标的来源表示
  have hother : ∀ (j : Fin (m' + 1)) (hj : j ≠ i₀) (z : Cube n),
      g j z = signBit (flipTilde j) * character (STilde j) (e z) := by
    intro j hj z
    rw [hSTilde j hj, hflipTilde j hj]
    have h := hprop' (kOf j hj) z
    rw [hg'def (kOf j hj) z, hkOf j hj] at h
    exact h
  -- 字符乘积是对称差支撑的字符
  have hchar : ∀ x : Cube n,
      ∏ j ∈ K, character (STilde j) x = character Snew x := by
    intro x
    rw [hSnewdef]
    exact prod_character_eq_character_supportZ STilde K x
  -- `i₀` 处的来源表示
  have hi₀prop : ∀ z : Cube n,
      g i₀ z = signBit flipNew * character Snew (e z) := by
    intro z
    rw [hflipNew]
    calc g i₀ z = c * ∏ j ∈ K, g j z := hrel z
      _ = c * ∏ j ∈ K,
            (signBit (flipTilde j) * character (STilde j) (e z)) := by
          congr 1
          exact Finset.prod_congr rfl (fun j hj => hother j (hK j hj) z)
      _ = c * ((∏ j ∈ K, signBit (flipTilde j)) *
            ∏ j ∈ K, character (STilde j) (e z)) := by
          rw [Finset.prod_mul_distrib]
      _ = const * character Snew (e z) := by
          rw [hchar (e z)]
          rw [hconstdef]
          ring
  -- 若 `Snew` 恰为某个剩余支撑，则 `g i₀` 与相应读数只差整体符号，违反 `hd`
  have hcontr : ∀ (j : Fin (m' + 1)) (hj : j ≠ i₀),
      Snew = S' (kOf j hj) → False := by
    intro j hj heq
    have hgij : ∀ z : Cube n,
        g i₀ z = (const * signBit (flipTilde j)) * g j z := by
      intro z
      have h1 := hi₀prop z
      rw [heq, hflipNew] at h1
      have hsz : character (S' (kOf j hj)) (e z) = signBit (flipTilde j) * g j z := by
        have h := hother j hj z
        rw [hSTilde j hj] at h
        calc character (S' (kOf j hj)) (e z)
            = (signBit (flipTilde j) * signBit (flipTilde j)) *
                character (S' (kOf j hj)) (e z) := by
              rw [signBit_mul_self, one_mul]
          _ = signBit (flipTilde j) * (signBit (flipTilde j) *
                character (S' (kOf j hj)) (e z)) := by ring
          _ = signBit (flipTilde j) * g j z := by rw [← h]
      rw [h1, hsz]
      ring
    have hdpm : (const * signBit (flipTilde j)) = 1 ∨
        (const * signBit (flipTilde j)) = -1 := by
      rcases hconstpm with hc | hc <;>
        rcases signBit_eq_one_or_neg_one (flipTilde j) with hs1 | hs1 <;>
          rw [hc, hs1] <;> norm_num
    have hne : i₀ ≠ j := fun h => hj h.symm
    rcases hd i₀ j hne with ⟨h1', h2'⟩
    rcases hdpm with hd1 | hd1
    · exact h1' (funext fun z => by
        calc g i₀ z = (const * signBit (flipTilde j)) * g j z := hgij z
          _ = 1 * g j z := by rw [hd1]
          _ = g j z := one_mul _)
    · refine h2' (funext fun z => ?_)
      calc g i₀ z = (const * signBit (flipTilde j)) * g j z := hgij z
        _ = -1 * g j z := by rw [hd1]
        _ = -(g j z) := by ring
  -- 拼装
  let S : Fin (m' + 1) → Finset (Fin n) := fun i =>
    if hi : i = i₀ then Snew else STilde i
  let flip : Fin (m' + 1) → Bool := fun i =>
    if hi : i = i₀ then flipNew else flipTilde i
  have hS_i0 : S i₀ = Snew := by
    dsimp only [S]
    rw [dif_pos rfl]
  have hS_ne : ∀ (i : Fin (m' + 1)) (hi : i ≠ i₀), S i = STilde i := by
    intro i hi
    dsimp only [S]
    rw [dif_neg hi]
  have hflip_i0 : flip i₀ = flipNew := by
    dsimp only [flip]
    rw [dif_pos rfl]
  have hflip_ne : ∀ (i : Fin (m' + 1)) (hi : i ≠ i₀), flip i = flipTilde i := by
    intro i hi
    dsimp only [flip]
    rw [dif_neg hi]
  refine ⟨e, S, flip, ?_, ?_, ?_⟩
  · -- 支撑非空
    intro i
    by_cases hi : i = i₀
    · rw [hi, hS_i0]
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      obtain ⟨z, z', hzz⟩ := hn i₀
      exact hzz (by
        have h1 := hi₀prop z
        have h2 := hi₀prop z'
        rw [hemp, character_empty, mul_one] at h1 h2
        rw [h1, h2])
    · rw [hS_ne i hi, hSTilde i hi]
      exact hne' _
  · -- 支撑单射
    intro i j hij
    by_cases hi : i = i₀
    · by_cases hj : j = i₀
      · rw [hi, hj]
      · exfalso
        rw [hi, hS_i0, hS_ne j hj, hSTilde j hj] at hij
        exact hcontr j hj hij
    · by_cases hj : j = i₀
      · exfalso
        rw [hj, hS_i0, hS_ne i hi, hSTilde i hi] at hij
        exact hcontr i hi hij.symm
      · rw [hS_ne i hi, hS_ne j hj, hSTilde i hi, hSTilde j hj] at hij
        have hk : kOf i hi = kOf j hj := hinj' hij
        rw [← hkOf i hi, ← hkOf j hj, hk]
  · -- 来源表示
    intro i z
    by_cases hi : i = i₀
    · rw [hi, hS_i0, hflip_i0]
      exact hi₀prop z
    · rw [hS_ne i hi, hflip_ne i hi]
      exact hother i hi z

/-! ## 4. 强归纳拼装 -/

/-- 辅助定理：对任意 `m`，满足全部乘积矩条件的 `±1` 读数族有公共符号来源。
对 `m` 作强归纳：要么所有非空联合矩为零（情形 (a)），要么某个非空乘积恒为常数
`±1`（情形 (b)：剥离一个指标后递归）。 -/
theorem b1_common_source_suffices_aux (m : ℕ) :
    ∀ {n : ℕ} (g : Fin m → Cube n → ℤ),
      (∀ i z, g i z = 1 ∨ g i z = -1) →
      (∀ i, ∃ z z', g i z ≠ g i z') →
      PairwiseDistinctUpToSign g →
      (∀ J : Finset (Fin m), J.Nonempty →
        JointMoment g J = 0 ∨ |JointMoment g J| = (2 : ℤ) ^ n) →
      SignedSource g := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro n g hs hn hd hmom
    rcases m with _ | m'
    · -- `m = 0`：空族，来源平凡
      exact ⟨Equiv.refl _, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    · -- `m = m' + 1`
      by_cases hall : ∀ J : Finset (Fin (m' + 1)), J.Nonempty → JointMoment g J = 0
      · -- 情形 (a)：所有非空乘积都平衡
        exact signedSource_of_balanced_family g hs hall
      · -- 情形 (b)：存在非空的常数乘积
        push_neg at hall
        obtain ⟨J₀, hJ₀ne, hJ₀nz⟩ := hall
        -- 该乘积恒为常数 `±1`
        have hmf : (∑ z : Cube n, ∏ j ∈ J₀, g j z) = 0 ∨
            |∑ z : Cube n, ∏ j ∈ J₀, g j z| = (2 : ℤ) ^ n :=
          hmom J₀ hJ₀ne
        have hconst : IsConstSign (fun z => ∏ j ∈ J₀, g j z) := by
          rcases isConstSign_or_balanced_of_moment (fun z => ∏ j ∈ J₀, g j z)
            (fun z => prod_eq_one_or_neg_one (fun j => g j z) (fun j => hs j z) J₀)
            hmf with h | h
          · exact h
          · exact absurd h hJ₀nz
        obtain ⟨c, hcpm, hcz⟩ :
            ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ z, ∏ j ∈ J₀, g j z = c := by
          rcases hconst with h | h
          · exact ⟨1, Or.inl rfl, h⟩
          · exact ⟨-1, Or.inr rfl, h⟩
        -- 取剥离指标
        obtain ⟨i₀, hi₀⟩ := hJ₀ne
        -- 剥离关系
        have hrel : ∀ z : Cube n,
            g i₀ z = c * ∏ j ∈ J₀.erase i₀, g j z := by
          intro z
          have h1 : g i₀ z * ∏ j ∈ J₀.erase i₀, g j z = c := by
            rw [Finset.mul_prod_erase J₀ (fun j => g j z) hi₀, hcz z]
          have hP : (∏ j ∈ J₀.erase i₀, g j z) = 1 ∨
              (∏ j ∈ J₀.erase i₀, g j z) = -1 :=
            prod_eq_one_or_neg_one (fun j => g j z) (fun j => hs j z) (J₀.erase i₀)
          calc g i₀ z = g i₀ z * ((∏ j ∈ J₀.erase i₀, g j z) *
                (∏ j ∈ J₀.erase i₀, g j z)) := by
                rw [pm_one_mul_self hP, mul_one]
            _ = (g i₀ z * ∏ j ∈ J₀.erase i₀, g j z) *
                (∏ j ∈ J₀.erase i₀, g j z) := by ring
            _ = c * ∏ j ∈ J₀.erase i₀, g j z := by rw [h1]
        -- 剩余指标族
        let g' : Fin m' → Cube n → ℤ := fun k z => g (Fin.succAbove i₀ k) z
        have hg'def : ∀ k z, g' k z = g (Fin.succAbove i₀ k) z := fun k z => rfl
        have hs' : ∀ k z, g' k z = 1 ∨ g' k z = -1 := fun k z => hs _ _
        have hn' : ∀ k, ∃ z z', g' k z ≠ g' k z' := fun k => hn _
        have hd' : PairwiseDistinctUpToSign g' := by
          intro k l hkl
          have hne : Fin.succAbove i₀ k ≠ Fin.succAbove i₀ l :=
            fun h => hkl (@Fin.succAbove_right_injective m' i₀ k l h)
          rcases hd _ _ hne with ⟨h1, h2⟩
          constructor
          · intro h
            apply h1
            funext z
            exact (hg'def k z).symm.trans ((congrFun h z).trans (hg'def l z))
          · intro h
            apply h2
            funext z
            have hz := congrFun h z
            simp only [Pi.neg_apply] at hz
            calc g (Fin.succAbove i₀ k) z = g' k z := (hg'def k z).symm
              _ = -(g' l z) := hz
              _ = -(g (Fin.succAbove i₀ l) z) := by rw [hg'def l z]
        have hmom' : ∀ J : Finset (Fin m'), J.Nonempty →
            JointMoment g' J = 0 ∨ |JointMoment g' J| = (2 : ℤ) ^ n := by
          intro J hJ
          have hJ' : (J.image (Fin.succAbove i₀)).Nonempty := hJ.image _
          have hinjOn : Set.InjOn (Fin.succAbove i₀) (J : Set (Fin m')) :=
            fun x _ y _ h => @Fin.succAbove_right_injective m' i₀ x y h
          have hjm : JointMoment g' J = JointMoment g (J.image (Fin.succAbove i₀)) := by
            unfold JointMoment
            apply Finset.sum_congr rfl
            intro z _
            rw [Finset.prod_image (f := fun j : Fin (m' + 1) => g j z) (s := J)
              (g := Fin.succAbove i₀) hinjOn]
          rw [hjm]
          exact hmom _ hJ'
        -- 递归
        have hsrc' : SignedSource g' := ih m' (by omega) g' hs' hn' hd' hmom'
        exact signedSource_lift_peel hn hd i₀ (J₀.erase i₀)
          (fun j hj => (Finset.mem_erase.mp hj).1) c hcpm hrel g' hg'def hsrc'

/-! ## 5. 主定理 -/

/-- **B1 充分方向（`m ≥ 2`）**：取值 `±1`、非常值、两两不同且不互为相反数的读数族
若其所有非空联合矩都属于 `{0, ±2^n}`，则存在公共符号来源。 -/
theorem b1_common_source_suffices {n m : ℕ} (hm : 2 ≤ m) (g : Fin m → Cube n → ℤ)
    (hs : ∀ i z, g i z = 1 ∨ g i z = -1)
    (hn : ∀ i, ∃ z z', g i z ≠ g i z')
    (hd : PairwiseDistinctUpToSign g)
    (hmom : ∀ J : Finset (Fin m), J.Nonempty →
      JointMoment g J = 0 ∨ |JointMoment g J| = (2 : ℤ) ^ n) :
    SignedSource g :=
  b1_common_source_suffices_aux m g hs hn hd hmom

/-- **B1 充要判据（`m ≥ 2`）**：在 `±1`、非常值、两两不同且不互为相反数的假设下，
公共符号来源存在当且仅当所有非空联合矩都属于 `{0, ±2^n}`。
（“仅当”方向来自 `Compatibility.b1_product_necessary`。） -/
theorem b1_common_source_iff {n m : ℕ} (hm : 2 ≤ m) (g : Fin m → Cube n → ℤ)
    (hs : ∀ i z, g i z = 1 ∨ g i z = -1)
    (hn : ∀ i, ∃ z z', g i z ≠ g i z')
    (hd : PairwiseDistinctUpToSign g) :
    SignedSource g ↔ ∀ J : Finset (Fin m), J.Nonempty →
      JointMoment g J = 0 ∨ |JointMoment g J| = (2 : ℤ) ^ n := by
  constructor
  · intro hsrc J hJ
    exact b1_product_necessary hsrc J hJ
  · intro hmom
    exact b1_common_source_suffices hm g hs hn hd hmom

end MathlibEnv.V4

