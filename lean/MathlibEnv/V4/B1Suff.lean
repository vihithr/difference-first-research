/-
Copyright (c) 2025 V4 project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# B1 充分方向（`m ≥ 2`）：共同来源的乘积判据

本文件证明题书 B1 的**充分方向**：若一组取值 `±1`、非常值、两两不同且不互为
相反数的读数 `g : Fin m → Cube n → ℤ` 满足乘积矩条件

  `∀ J, J.Nonempty → JointMoment g J = 0 ∨ |JointMoment g J| = 2^n`，

则它们有一个公共符号来源（`SignedSource g`）。

## 证明架构

1. `isConstSign_or_balanced_of_moment`：矩条件等价于——每个非空指标集 `J` 上的
   乘积函数 `∏_{i∈J} g_i` 要么恒为常数 `±1`，要么平衡（和为 `0`）。
2. `uniform_fibre_of_balanced_moments`（Walsh 反演的初等替换）：若一族 `±1`
   函数的**所有**非空联合矩为零，则值映射 `z ↦ (f_i z)_i` 在 `{±1}^m` 上均匀，
   每个值的纤维恰有点数除以 `2^m`。
3. `exists_perm_of_fibre_card_eq`：两个映射若在每个值上的纤维大小相同，则存在
   一个置换把其中一个变成另一个（“逐纤维编号”）。
4. `signedSource_of_balanced_family`：所有非空乘积都平衡时，用坐标投影作模型，
   经第 2、3 步得到一个公共立方体置换与字符支撑。
5. `signedSource_aux`：对指标集做归纳（“剥离”）——存在非空乘积恒为常数的关系
   时，消去一个指标（把该读数表示成其余读数的乘积乘以符号）；否则归约到第 4 步。
6. `b1_common_source_suffices`：拼装，并用两两不同（不互为相反）得到支撑互异。

## 状态（PARTIAL — 精确的已完成部分与剩余缺口）

本文件是**局部的**：`b1_common_source_suffices`（`m ≥ 2` 充分方向）**没有**
被陈述，更没有被证明——按“不弱化顶层目标”的规则，缺口不以任何同名或弱化
定理代替。文件编译通过（0 error），且不含 `sorry`/`admit`/`axiom`/
`native_decide`/`unsafe`/`implemented_by`/`extern`。

### 已严格证明（本文件，均已编译）

* `isConstSign_or_balanced_of_moment`：矩条件（`0` 或 `±2^n`）推出：每个非空
  `J` 上的乘积 `∏_{i∈J} g_i` 或恒为常数 `±1`，或平衡。即题书 STEP A 的
  “矩 ⟹ 常数/平衡”二分。
* `prod_character_eq_chi_sum'` / `prod_character_eq_character_supportZ`：
  特征乘积 = 支撑对称差上的特征（STEP A 的“关系空间”与 STEP B 的代数核心）。
* `suppZ_supportZ` / `chi_eq_character_supportZ` / `supportZ_nonempty_iff`：
  `ZMod 2` 系数向量与其坐标支撑的互相换算，含“支撑非空 ⟺ 读数非常值”。
* `uniform_fibre_of_balanced_moments`（**STEP A 的核心**）：若一族 `±1`
  函数的**所有**非空联合矩为零，则对任意符号模式 `t`，
  `# {x | ∀ i, f_i x = signBit (t i)} * 2^m = # α`。即值映射在 `{±1}^m`
  上均匀、纤维大小恰为点数除以 `2^m`（Walsh 反演的初等归纳证明，辅助引理
  `subtype_moment_zero`、`subtype_card_two_mul`）。
* `exists_perm_of_fibre_card_eq`（**STEP B 的核心工具**）：若两个映射
  `f g : α → β` 在每个值上的纤维基数相同，则存在 `α` 的置换 `e` 使
  `g (e a) = f a`。即“逐纤维编号拼接成一个公共双射”。

### 剩余缺口（未证明，已定位）

1. `signedSource_of_balanced_family`（未陈述）：在
   `uniform_fibre_of_balanced_moments` 的假设下，取指标重标号
   `ι ≃ Fin m`，由均匀性推出 `m ≤ n`；令模型
   `ψ x k := x (Fin.castLE h k)`，对 `ψ` 再用一次
   `uniform_fibre_of_balanced_moments`（其非空联合矩皆为零，因为
   `∑_x χ_S = 0`，`S` 非空）得到相同纤维基数，然后由
   `exists_perm_of_fibre_card_eq` 取 `e`，并置
   `S_k := {Fin.castLE h k}`、`flip := false`。
2. `signedSource_aux`（未陈述，“剥离”归纳）：对指标集基数作强归纳。
   若存在非空 `J₀` 使 `∏_{J₀} g ≡ c ∈ {±1}`，取 `i₀ ∈ J₀`（`|J₀| ≥ 2`，
   否则 `g_{i₀}` 为常数、违反 `hn`），用
   `g_{i₀} = c · ∏_{J₀.erase i₀} g` 消去 `i₀`，对剩余指标递归；
   否则所有非空乘积平衡，归约到第 1 条。
3. `b1_common_source_suffices`（未陈述）：由第 2 条得到 `e, S, flip`
   （`S` 非空）后，用 `hd` 得 `S` 单射：若 `S i = S j`（`i ≠ j`）则
   `g_i = ± g_j`，与 `PairwiseDistinctUpToSign` 矛盾。
4. “不许翻号”变体（未陈述）：把上述所有“常数 `±1`”处专化为常数 `+1`，
   `flip` 恒为 `false`；对应 `b1_product_no_flip_necessary` 的逆。

上述 1–4 的数学论证已完成（见对应步骤的完整草图），但**未**在 Lean 中
形式化，因此本文件不陈述任何相关定理，以免弱化顶层目标。
-/
import MathlibEnv.V4.Core
import MathlibEnv.V4.Compatibility

open Finset
open scoped BigOperators

namespace MathlibEnv.V4

/-! ## 0. 基本符号辅助引理 -/

/-- 取值为 `±1` 的整数乘自己等于 `1`。 -/
theorem pm_one_mul_self {a : ℤ} (ha : a = 1 ∨ a = -1) : a * a = 1 := by
  rcases ha with rfl | rfl <;> norm_num

/-- 取值为 `±1`、和等于总点数的函数恒为 `1`。 -/
theorem eq_one_of_sum_eq_card {α : Type*} [Fintype α] (f : α → ℤ)
    (hf : ∀ a, f a = 1 ∨ f a = -1) (h : ∑ a, f a = (Fintype.card α : ℤ)) :
    ∀ a, f a = 1 := by
  have hnonneg : ∀ a ∈ (Finset.univ : Finset α), (0 : ℤ) ≤ 1 - f a := by
    intro a _
    rcases hf a with h1 | h1 <;> simp [h1]
  have hzero : ∑ a : α, (1 - f a) = 0 := by
    rw [Finset.sum_sub_distrib]
    simp [h]
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (s := (Finset.univ : Finset α))
    (f := fun a => (1 : ℤ) - f a) hnonneg).mp hzero
  intro a
  have ha := h0 a (Finset.mem_univ a)
  linarith

/-- 取值为 `±1`、和等于总点数的相反数的函数恒为 `-1`。 -/
theorem eq_neg_one_of_sum_eq_neg_card {α : Type*} [Fintype α] (f : α → ℤ)
    (hf : ∀ a, f a = 1 ∨ f a = -1) (h : ∑ a, f a = -(Fintype.card α : ℤ)) :
    ∀ a, f a = -1 := by
  have hnonneg : ∀ a ∈ (Finset.univ : Finset α), (0 : ℤ) ≤ f a + 1 := by
    intro a _
    rcases hf a with h1 | h1 <;> simp [h1]
  have hzero : ∑ a : α, (f a + 1) = 0 := by
    rw [Finset.sum_add_distrib]
    simp [h]
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (s := (Finset.univ : Finset α))
    (f := fun a => f a + 1) hnonneg).mp hzero
  intro a
  have ha := h0 a (Finset.mem_univ a)
  linarith

/-- “乘积恒为常数 `±1`”的谓词。 -/
def IsConstSign {n : ℕ} (f : Cube n → ℤ) : Prop :=
  (∀ z, f z = 1) ∨ ∀ z, f z = -1

/-- 联合矩条件（取值为 `0` 或 `±2^n`）把非空乘积分为“常数”或“平衡”两类。 -/
theorem isConstSign_or_balanced_of_moment {n : ℕ} (f : Cube n → ℤ)
    (hf : ∀ z, f z = 1 ∨ f z = -1)
    (hm : (∑ z : Cube n, f z) = 0 ∨ |∑ z : Cube n, f z| = (2 : ℤ) ^ n) :
    IsConstSign f ∨ (∑ z : Cube n, f z) = 0 := by
  rcases hm with h0 | habs
  · exact Or.inr h0
  · have hcard : (Fintype.card (Cube n) : ℤ) = (2 : ℤ) ^ n := by
      rw [card_cube]
      push_cast
      ring
    rcases (abs_eq (show (0 : ℤ) ≤ (2 : ℤ) ^ n by positivity)).mp habs with h | h
    · exact Or.inl (Or.inl (eq_one_of_sum_eq_card f hf (by rw [h, hcard])))
    · exact Or.inl (Or.inr (eq_neg_one_of_sum_eq_neg_card f hf (by rw [h, hcard])))

/-- `signBit` 与“若 `s = 1` 则 `false` 否则 `true`”的互逆关系。 -/
theorem signBit_ite_eq {s : ℤ} (hs : s = 1 ∨ s = -1) :
    signBit (if s = 1 then false else true) = s := by
  rcases hs with h | h <;> simp [h]

/-- 特征在单点支撑上等于该点的符号。 -/
theorem character_singleton_b1suff {n : ℕ} (j : Fin n) (x : Cube n) :
    character ({j} : Finset (Fin n)) x = signBit (x j) := by
  rw [character_eq_prod, Finset.prod_singleton]

/-! ## 1. `ZMod 2` 系数向量的支撑与特征换算 -/

/-- 一个 `ZMod 2` 系数向量的支撑（作为坐标子集）。 -/
def supportZ {n : ℕ} (c : Fin n → ZMod 2) : Finset (Fin n) :=
  Finset.univ.filter (fun i => c i ≠ 0)

/-- 支撑的 `suppZ` 还原原向量。 -/
theorem suppZ_supportZ {n : ℕ} (c : Fin n → ZMod 2) : suppZ (supportZ c) = c := by
  funext i
  rw [suppZ_apply]
  by_cases h : i ∈ supportZ c
  · rw [if_pos h]
    simp only [supportZ, Finset.mem_filter, Finset.mem_univ, true_and] at h
    rcases zmod2_eq_zero_or_one (c i) with h0 | h1
    · exact absurd h0 h
    · exact h1.symm
  · rw [if_neg h]
    simp only [supportZ, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not,
      not_ne_iff] at h
    exact h.symm

/-- `chi` 可写成其支撑上的 `character`。 -/
theorem chi_eq_character_supportZ {n : ℕ} (c : Fin n → ZMod 2) (x : Cube n) :
    chi c x = character (supportZ c) x := by
  unfold character
  rw [suppZ_supportZ]

/-- 支撑非空当且仅当向量非零。 -/
theorem supportZ_nonempty_iff {n : ℕ} (c : Fin n → ZMod 2) :
    (supportZ c).Nonempty ↔ c ≠ 0 := by
  constructor
  · rintro ⟨i, hi⟩ hc
    simp only [supportZ, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi (by rw [hc]; rfl)
  · intro hc
    by_contra hne
    apply hc
    funext i
    by_contra hi
    have hmem : i ∈ supportZ c := by
      simp only [supportZ, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hi
    exact hne ⟨i, hmem⟩

/-- 任意指标类型下，特征的乘积等于支撑之和的特征。 -/
theorem prod_character_eq_chi_sum' {n : ℕ} {ι : Type*} [DecidableEq ι]
    (S : ι → Finset (Fin n)) :
    ∀ J : Finset ι, ∀ x : Cube n,
      ∏ j ∈ J, character (S j) x = chi (∑ j ∈ J, suppZ (S j)) x := by
  intro J
  induction J using Finset.induction_on with
  | empty => intro x; simp
  | insert a s ha ih =>
      intro x
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih x]
      simp only [character]
      rw [chi_mul]

/-- 任意指标类型下，特征乘积仍是某个（支撑为对称差的）特征。 -/
theorem prod_character_eq_character_supportZ {n : ℕ} {ι : Type*} [DecidableEq ι]
    (S : ι → Finset (Fin n)) (J : Finset ι) (x : Cube n) :
    ∏ j ∈ J, character (S j) x =
      character (supportZ (∑ j ∈ J, suppZ (S j))) x := by
  rw [prod_character_eq_chi_sum' S J x, chi_eq_character_supportZ]

/-! ## 2. 纤维大小相等 ⟹ 存在连接两个映射的置换 -/

/-- 若两个映射 `f g : α → β` 在每个值上的纤维大小相同，则存在 `α` 的置换 `e`
使 `g (e a) = f a`（“逐纤维编号”拼接）。 -/
theorem exists_perm_of_fibre_card_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f g : α → β)
    (h : ∀ b : β, Fintype.card {a : α // f a = b} = Fintype.card {a : α // g a = b}) :
    ∃ e : Equiv.Perm α, ∀ a, g (e a) = f a := by
  classical
  let φ : ∀ b : β, {a : α // f a = b} ≃ {a : α // g a = b} :=
    fun b => Fintype.equivOfCardEq (h b)
  exact ⟨Equiv.ofFiberEquiv φ, fun a => Equiv.ofFiberEquiv_map φ a⟩

/-! ## 3. Walsh 反演的初等形式：所有非空联合矩为零 ⟹ 均匀纤维 -/

/-- 辅助引理：若最后坐标在子类型 `q` 上恒为常数 `ε`（在补集上为 `-ε`），则
`q` 上的“前 `m` 个坐标”联合矩仍全为零。

证明：用全空间上的矩 `∑_x ∏_{J'} f` 与 `∑_x f_last · ∏_{J'} f`（`J'` 为 `J`
在 `castSucc` 下的像）两式相减，即可把补集部分消掉。 -/
theorem subtype_moment_zero {m : ℕ} {α : Type*} [Fintype α]
    (f : Fin (m + 1) → α → ℤ) (hpm : ∀ i x, f i x = 1 ∨ f i x = -1)
    (hmom : ∀ J : Finset (Fin (m + 1)), J.Nonempty → ∑ x : α, ∏ i ∈ J, f i x = 0)
    (q : α → Prop) [DecidablePred q] (ε : ℤ) (hε1 : ε = 1 ∨ ε = -1)
    (hq : ∀ x, q x → f (Fin.last m) x = ε)
    (hq' : ∀ x, ¬ q x → f (Fin.last m) x = -ε)
    (J : Finset (Fin m)) (hJ : J.Nonempty) :
    ∑ x : {x : α // q x}, ∏ i ∈ J, f (Fin.castSucc i) x.1 = 0 := by
  classical
  set J' : Finset (Fin (m + 1)) := J.map Fin.castSuccEmb with hJ'def
  have hJ' : J'.Nonempty := by
    rw [hJ'def]
    obtain ⟨j, hj⟩ := hJ
    exact ⟨Fin.castSuccEmb j, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩
  have hlast_not : (Fin.last m) ∉ J' := by
    intro hmem
    obtain ⟨j, -, hj⟩ := Finset.mem_map.mp hmem
    have hv := congrArg Fin.val hj
    simp only [Fin.coe_castSuccEmb, Fin.val_last, Fin.val_castSucc] at hv
    omega
  have hJ'' : (insert (Fin.last m) J').Nonempty := ⟨Fin.last m, Finset.mem_insert_self _ _⟩
  have hA : ∑ x : α, ∏ i ∈ J', f i x = 0 := hmom J' hJ'
  have hB : ∑ x : α, f (Fin.last m) x * ∏ i ∈ J', f i x = 0 := by
    rw [← hmom (insert (Fin.last m) J') hJ'']
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.prod_insert hlast_not]
  -- 把两个和按 `q` 与补集拆分
  set Aq : ℤ := ∑ x : {x : α // q x}, ∏ i ∈ J', f i x.1 with hAqdef
  set Abar : ℤ := ∑ x : {x : α // ¬ q x}, ∏ i ∈ J', f i x.1 with hAbardef
  have hsA := Fintype.sum_subtype_add_sum_subtype q (fun x => ∏ i ∈ J', f i x)
  have hsB := Fintype.sum_subtype_add_sum_subtype q
    (fun x => f (Fin.last m) x * ∏ i ∈ J', f i x)
  have h1 : Aq + Abar = 0 := by
    simpa [hAqdef, hAbardef] using hsA.trans hA
  have hBq : ∑ x : {x : α // q x}, f (Fin.last m) x.1 * ∏ i ∈ J', f i x.1 = ε * Aq := by
    rw [hAqdef, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [hq x x.2]
  have hBbar : ∑ x : {x : α // ¬ q x}, f (Fin.last m) x.1 * ∏ i ∈ J', f i x.1
      = (-ε) * Abar := by
    rw [hAbardef, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [hq' x x.2]
  have h2 : ε * Aq + (-ε) * Abar = 0 := by
    have h := hsB.trans hB
    rw [hBq, hBbar] at h
    exact h
  have hAq_zero : Aq = 0 := by
    rcases hε1 with rfl | rfl
    · linarith
    · linarith
  have hrel : Aq = ∑ x : {x : α // q x}, ∏ i ∈ J, f (Fin.castSucc i) x.1 := by
    rw [hAqdef, hJ'def]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.prod_map]
    rfl
  rw [← hrel]
  exact hAq_zero

/-- 辅助引理：上述情形下子类型恰占一半（`2 · #q = #α`）。 -/
theorem subtype_card_two_mul {m : ℕ} {α : Type*} [Fintype α]
    (f : Fin (m + 1) → α → ℤ) (hpm : ∀ i x, f i x = 1 ∨ f i x = -1)
    (hmom : ∀ J : Finset (Fin (m + 1)), J.Nonempty → ∑ x : α, ∏ i ∈ J, f i x = 0)
    (q : α → Prop) [DecidablePred q] (ε : ℤ) (hε1 : ε = 1 ∨ ε = -1)
    (hq : ∀ x, q x → f (Fin.last m) x = ε)
    (hq' : ∀ x, ¬ q x → f (Fin.last m) x = -ε) :
    2 * Fintype.card {x : α // q x} = Fintype.card α := by
  classical
  have hsum_last : ∑ x : α, f (Fin.last m) x = 0 := by
    simpa using hmom {Fin.last m} (Finset.singleton_nonempty _)
  have hs := Fintype.sum_subtype_add_sum_subtype q (fun x => f (Fin.last m) x)
  have hqsum : ∑ x : {x : α // q x}, f (Fin.last m) x.1 =
      ε * (Fintype.card {x : α // q x} : ℤ) := by
    calc ∑ x : {x : α // q x}, f (Fin.last m) x.1 = ∑ _x : {x : α // q x}, ε :=
          Finset.sum_congr rfl (fun x _ => hq x x.2)
      _ = ε * (Fintype.card {x : α // q x} : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hbarsum : ∑ x : {x : α // ¬ q x}, f (Fin.last m) x.1 =
      (-ε) * (Fintype.card {x : α // ¬ q x} : ℤ) := by
    calc ∑ x : {x : α // ¬ q x}, f (Fin.last m) x.1 = ∑ _x : {x : α // ¬ q x}, (-ε) :=
          Finset.sum_congr rfl (fun x _ => hq' x x.2)
      _ = (-ε) * (Fintype.card {x : α // ¬ q x} : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hzero : ε * (Fintype.card {x : α // q x} : ℤ) +
      (-ε) * (Fintype.card {x : α // ¬ q x} : ℤ) = 0 := by
    rw [← hqsum, ← hbarsum, hs, hsum_last]
  have heqZ : (Fintype.card {x : α // q x} : ℤ) = (Fintype.card {x : α // ¬ q x} : ℤ) := by
    rcases hε1 with h | h <;> rw [h] at hzero <;> linarith
  have heq : Fintype.card {x : α // q x} = Fintype.card {x : α // ¬ q x} := by
    exact_mod_cast heqZ
  have hcompl := Fintype.card_subtype_compl q
  omega

/-- **均匀纤维引理**（Walsh 反演的初等形式）：若一族取值为 `±1` 的函数所有
非空联合矩都为零，则对每个符号模式 `t`，取该模式的点数乘以 `2^m` 恰为全空间
点数——即值映射在 `{±1}^m` 上均匀。 -/
theorem uniform_fibre_of_balanced_moments (m : ℕ) :
    ∀ {α : Type*} [Fintype α] (f : Fin m → α → ℤ),
      (∀ i x, f i x = 1 ∨ f i x = -1) →
      (∀ J : Finset (Fin m), J.Nonempty → ∑ x : α, ∏ i ∈ J, f i x = 0) →
      ∀ t : Fin m → Bool,
        Fintype.card {x : α // ∀ i : Fin m, f i x = signBit (t i)} * 2 ^ m = Fintype.card α := by
  induction m with
  | zero =>
      intro α _ f hpm hmom t
      have hcard : Fintype.card {x : α // ∀ i : Fin 0, f i x = signBit (t i)} =
          Fintype.card α := by
        apply Fintype.card_congr
        exact
          { toFun := fun x => x.1
            invFun := fun x => ⟨x, by intro i; exact i.elim0⟩
            left_inv := fun x => rfl
            right_inv := fun x => rfl }
      rw [hcard, pow_zero, mul_one]
  | succ m ih =>
      intro α _ f hpm hmom t
      classical
      let p : α → Prop := fun x => f (Fin.last m) x = 1
      have hq'p : ∀ x, ¬ p x → f (Fin.last m) x = -1 := by
        intro x hx
        rcases hpm (Fin.last m) x with h | h
        · exact absurd h hx
        · exact h
      have hq'np : ∀ x : α, ¬ (¬ p x) → f (Fin.last m) x = -(-1) := by
        intro x hx
        have hpx : p x := not_not.mp hx
        simpa using hpx
      -- 两个子类型上的矩条件
      have hmom_plus : ∀ J : Finset (Fin m), J.Nonempty →
          ∑ x : {x : α // p x}, ∏ i ∈ J, f (Fin.castSucc i) x.1 = 0 := by
        intro J hJ
        exact subtype_moment_zero f hpm hmom p 1 (Or.inl rfl) (fun x hx => hx) hq'p J hJ
      have hmom_minus : ∀ J : Finset (Fin m), J.Nonempty →
          ∑ x : {x : α // ¬ p x}, ∏ i ∈ J, f (Fin.castSucc i) x.1 = 0 := by
        intro J hJ
        exact subtype_moment_zero f hpm hmom (fun x => ¬ p x) (-1) (Or.inr rfl)
          (fun x hx => by
            rcases hpm (Fin.last m) x with h | h
            · exact absurd h hx
            · exact h)
          (fun x hx => by
            have : p x := not_not.mp hx
            simpa using this) J hJ
      -- 两个子类型各占一半
      have hcard_plus : 2 * Fintype.card {x : α // p x} = Fintype.card α :=
        subtype_card_two_mul f hpm hmom p 1 (Or.inl rfl) (fun x hx => hx) hq'p
      -- 模式映射
      have hpm_plus : ∀ i (x : {x : α // p x}),
          f (Fin.castSucc i) x.1 = 1 ∨ f (Fin.castSucc i) x.1 = -1 :=
        fun i x => hpm _ _
      have hpm_minus : ∀ i (x : {x : α // ¬ p x}),
          f (Fin.castSucc i) x.1 = 1 ∨ f (Fin.castSucc i) x.1 = -1 :=
        fun i x => hpm _ _
      cases hb : t (Fin.last m)
      · -- `t` 在末位取 `false`：纤维落在 `p` 上
        have hfib : Fintype.card {x : α // ∀ i : Fin (m + 1), f i x = signBit (t i)}
            = Fintype.card {x : {x : α // p x} //
                ∀ i : Fin m, f (Fin.castSucc i) x.1 = signBit (t (Fin.castSucc i))} := by
          apply Fintype.card_congr
          exact
            { toFun := fun x =>
                ⟨⟨x.1, by
                    have hx := x.2 (Fin.last m)
                    rw [hb] at hx
                    simpa using hx⟩,
                 fun i => x.2 (Fin.castSucc i)⟩
              invFun := fun y =>
                ⟨y.1.1, fun i =>
                  Fin.lastCases (motive := fun i => f i y.1.1 = signBit (t i))
                    (by rw [hb]; simpa using y.1.2)
                    (fun j => y.2 j) i⟩
              left_inv := fun x => rfl
              right_inv := fun y => rfl }
        rw [hfib]
        have hIH := ih (α := {x : α // p x}) (fun i x => f (Fin.castSucc i) x.1)
          hpm_plus hmom_plus (fun i => t (Fin.castSucc i))
        calc Fintype.card {x : {x : α // p x} //
              ∀ i : Fin m, f (Fin.castSucc i) x.1 = signBit (t (Fin.castSucc i))} * 2 ^ (m + 1)
            = (Fintype.card {x : {x : α // p x} //
                ∀ i : Fin m, f (Fin.castSucc i) x.1 = signBit (t (Fin.castSucc i))} * 2 ^ m) * 2 := by
                rw [pow_succ]; ring
          _ = Fintype.card {x : α // p x} * 2 := by rw [hIH]
          _ = 2 * Fintype.card {x : α // p x} := by ring
          _ = Fintype.card α := hcard_plus
      · -- `t` 在末位取 `true`：纤维落在补集 `¬p` 上
        have hfib : Fintype.card {x : α // ∀ i : Fin (m + 1), f i x = signBit (t i)}
            = Fintype.card {x : {x : α // ¬ p x} //
                ∀ i : Fin m, f (Fin.castSucc i) x.1 = signBit (t (Fin.castSucc i))} := by
          apply Fintype.card_congr
          exact
            { toFun := fun x =>
                ⟨⟨x.1, by
                    have hx := x.2 (Fin.last m)
                    rw [hb] at hx
                    simp only [signBit_true] at hx
                    change ¬(f (Fin.last m) x.1 = 1)
                    rw [hx]
                    norm_num⟩,
                 fun i => x.2 (Fin.castSucc i)⟩
              invFun := fun y =>
                ⟨y.1.1, fun i =>
                  Fin.lastCases (motive := fun i => f i y.1.1 = signBit (t i))
                    (by
                      rw [hb]
                      simp only [signBit_true]
                      rcases hpm (Fin.last m) y.1.1 with h | h
                      · exact absurd h y.1.2
                      · exact h)
                    (fun j => y.2 j) i⟩
              left_inv := fun x => rfl
              right_inv := fun y => rfl }
        rw [hfib]
        have hIH := ih (α := {x : α // ¬ p x}) (fun i x => f (Fin.castSucc i) x.1)
          hpm_minus hmom_minus (fun i => t (Fin.castSucc i))
        have hcard_minus : 2 * Fintype.card {x : α // ¬ p x} = Fintype.card α :=
          subtype_card_two_mul f hpm hmom (fun x => ¬ p x) (-1) (Or.inr rfl)
            (fun x hx => by
              rcases hpm (Fin.last m) x with h | h
              · exact absurd h hx
              · exact h)
            (fun x hx => by
              have : p x := not_not.mp hx
              simpa using this)
        calc Fintype.card {x : {x : α // ¬ p x} //
              ∀ i : Fin m, f (Fin.castSucc i) x.1 = signBit (t (Fin.castSucc i))} * 2 ^ (m + 1)
            = (Fintype.card {x : {x : α // ¬ p x} //
                ∀ i : Fin m, f (Fin.castSucc i) x.1 = signBit (t (Fin.castSucc i))} * 2 ^ m) * 2 := by
                rw [pow_succ]; ring
          _ = Fintype.card {x : α // ¬ p x} * 2 := by rw [hIH]
          _ = 2 * Fintype.card {x : α // ¬ p x} := by ring
          _ = Fintype.card α := hcard_minus

end MathlibEnv.V4
