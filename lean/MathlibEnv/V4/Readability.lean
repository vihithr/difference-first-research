/-
# MathlibEnv.V4.Readability

V4 A1 / A2：一个编码、多种线性读数（可读任务的计数与下界），以及一阶谱预算恒等式。

## 记号约定

`Cube n = Fin n → Bool`；`signBit : Bool → ℤ` 取 `true ↦ -1, false ↦ 1`（与 Core 一致），
实数化后的坐标是 `±1`。`Readable e S = StrictLTF (fun z => character S (e.symm z))`，
`HasK n k` 表示存在一个立方体双射使至少 `k` 个非空 Walsh 任务同时可读。

## 内容与交付

* §0 `character_eq_prod_rd`：`character S x = ∏_{i∈S} signBit (x i)` 等逐点乘积形式，
  以及单点/二元支撑的显式展开（供后续证书使用）。

* §1 **`a1_identity_exact`（恒等编码恰有 `n` 个可读任务）**
  `(univ.filter (fun S => S.Nonempty ∧ Readable (Equiv.refl (Cube n)) S)).card = n`。
  证明：`Readable refl S ↔ StrictLTF (character S)`；单点 `S = {i}` 的证书是
  `w = e_i, b = 0`（`strictLTF_character_singleton`），支撑大小 ≥ 2 由 Core 的
  `character_not_strictLTF`（零阶/一阶矩障碍）排除；再用
  `filter = univ.image (fun i => {i})` 计数。附带 `hasK_self : HasK n n`。

* §2 `swap3`：只交换 `000 ↔ 111` 的立方体置换（`swap3Fun`、`a1_swap3_involution`、
  `swap3`），以及符号翻转公式 `swap3_signBit_eq`、`character_swap3`。

* §3 **`a1_swap3_exact_four`（三灯：3 → 4）**
  `(univ.filter (fun S : Finset (Fin 3) => S.Nonempty ∧ Readable swap3 S)).card = 4`，
  且恰为 `{0}, {1}, {2}, {0,1,2}`。四个显式整数权重证书（均 `b = 0`）：
  `{0}` 用 `(1,-1,-1)`、`{1}` 用 `(-1,1,-1)`、`{2}` 用 `(-1,-1,1)`、全支撑用 `(-1,-1,-1)`；
  经 `strictLTF_of_int_cert` 把 `ℤ` 上的有限判定（`decide`）转成 `ℝ` 上的严格线性阈值。
  三个二元对任务的不可分证书：`swap3_inseparable_01/02/12` 给出零阶矩与全部一阶矩为零
  （`decide`），结构上是因为 `character S ∘ swap3 = character S`（`character_swap3_card_two`），
  故由 Core 的矩障碍 `character_not_strictLTF` 立即不可读（`not_readable_swap3_pair`）。
  附带 `a1_swap3_gives_HasK : HasK 3 4`。

* §3.5 **`a1_block_lower`（分块下界）**：`HasK n (n + n/3)`（即 `M(n) ≥ n + ⌊n/3⌋`）。
  关键工具：直积编码 `cubeProdPerm`（用 `Fin.append`/`Fin.castAdd`/`Fin.natAdd` 把两块拼起来）、
  拉回引理 `strictLTF_precomp_castAdd/natAdd`、任务嵌入 `castAddTasksEmb/natAddTasksEmb`，
  得到可加性 **`HasK.add : HasK n k → HasK m l → HasK (n+m) (k+l)`**；
  再由 `hasK_three_mul : HasK (3m) (4m)`、`a1_swap3_gives_HasK` 与余数块 `HasK (n%3) (n%3)`
  组合，用 `Nat.div_add_mod` 收尾。

* §5 **A2（一阶谱预算恒等式）**：`w1(g) = ∑ᵢ (2^{-n} ∑_z g(z)·signBit(zᵢ))²`。
  **口径修正（重要，供报告）**：计划 §A2 的方框恒等式
  `∑_{S ≠ ∅} w1(χ_S ∘ e⁻¹) = n` 对**任意**立方体双射 `e` 都为真，
  因此任务书中“任意双射下为假、需给 `n = 2` 反例”的预期**不成立**（见下）。
  * `a2_parseval_general`：对任意 `e : Equiv.Perm (Cube n)`，
    `∑_{S ≠ ∅} w1 (χ_S ∘ e.symm) = n`。证明走 **Parseval**：
    `sum_character_mul_character`（`∑_S χ_S(x)χ_S(y) = 2^n δ_{xy}`，由 `sum_prod_subset` 得到）
    ⟹ `sum_sq_walsh`（`∑_S ⟨χ_S, f⟩² = 2^n ‖f‖²`）；对每个坐标 `i`，
    `Vᵢ(x) = signBit(e(x)ᵢ)` 满足 `‖Vᵢ‖² = 2^n` 且均值 `∑_x Vᵢ = 0`（故 `S = ∅` 项为零），
    于是 `∑_S (2^{-n}⟨χ_S, Vᵢ⟩)² = 1`，逐 `i` 求和即得 `n`。
  * `a2_parseval_affine`：坐标置换编码 `coordPerm σ` 的特例（`a2_parseval_general` 的直接推论）。
  * `w1_character`：`w1 (character S) = if S.card = 1 then 1 else 0`。
  * **“错的理由、对的结论”**：计划给出的理由“双射只把 Walsh 基的行重新排列”是**错误**的
    —— 一般双射不是 Walsh 基的置换，逐任务的 `w1` 值确实会变：
    `a2_per_task_weights_not_preserved` 给出 `n = 2` 的显式见证 `swap2`（交换 `00 ↔ 01`），
    使任务 `{1}` 的 `w1` 从 `1`（恒等编码，`w1_character_two_one`）变为 `0`
    （`w1_swap2_character_one`）；但总和仍守恒：`a2_parseval_two_swap` 给出 `= 2 = n`。
    结论对任意双射成立的原因是 **Parseval/重标号不变性**，而非“行置换”。
    这解释了 A2 的原意“任务多了一个，什么没变”：一阶谱预算 `n` 不随重编码改变，
    所以可读任务每增加一个，其最小一阶权重就必须相应下降（`M(n)·c ≤ n` 的容量论证）。

## 质量

不使用 `sorry` / `admit` / `axiom` / `native_decide` / `unsafe` / `implemented_by` / `extern`；
有限闭式（`Cube 3` 上的整数等式与不等式、集合基数）用 `decide` 判定。
公理审计（`#print axioms`）对全部 64 条公开定理均为允许集
`{propext, Classical.choice, Quot.sound}`。
-/
import MathlibEnv.V4.Core

open Finset
open scoped BigOperators

set_option linter.deprecated false

namespace MathlibEnv.V4

/- 本文件的 `Finset.filter` 陈述中出现 `Readable`（含实数存在量词，不可判定）作为过滤谓词，
因此需要经典可判定性；这是纯陈述层面的实例，不影响 `decide` 在具体有限命题上的计算。 -/
attribute [local instance] Classical.propDecidable

/-! ## 0. 特征函数的逐点乘积形式 -/

/-- `character S` 就是 `S` 上各坐标符号的乘积。 -/
theorem character_eq_prod_rd {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    character S x = ∏ i ∈ S, signBit (x i) := by
  unfold character chi
  have hterm : ∀ i : Fin n, (if suppZ S i = 0 then (1 : ℤ) else signBit (x i)) =
      (if i ∈ S then signBit (x i) else 1) := by
    intro i
    rw [suppZ_apply]
    by_cases hi : i ∈ S <;> simp [hi]
  simp_rw [hterm]
  exact Fintype.prod_ite_mem S (fun i => signBit (x i))

/-- 空支撑的特征恒为 `1`。 -/
@[simp] theorem character_empty {n : ℕ} (x : Cube n) : character ∅ x = 1 := by
  rw [character_eq_prod_rd]
  simp

/-- 单点支撑的特征就是该坐标的符号。 -/
theorem character_singleton {n : ℕ} (i : Fin n) (x : Cube n) :
    character ({i} : Finset (Fin n)) x = signBit (x i) := by
  rw [character_eq_prod_rd]
  simp

/-- 两个不同点支撑的特征是两坐标符号之积。 -/
theorem character_pair {n : ℕ} {i j : Fin n} (hij : i ≠ j) (x : Cube n) :
    character ({i, j} : Finset (Fin n)) x = signBit (x i) * signBit (x j) := by
  rw [character_eq_prod_rd]
  simp [hij]

/-! ## 1. 恒等编码：恰有 `n` 个可读任务 -/

/-- 单点任务的显式严格线性阈值证书：`w = e_i`（即 `Pi.single i 1`），`b = 0`。 -/
theorem strictLTF_character_singleton {n : ℕ} (i : Fin n) :
    StrictLTF (fun z : Cube n => character ({i} : Finset (Fin n)) z) := by
  refine ⟨fun j => if j = i then (1 : ℝ) else 0, 0, fun z => ?_⟩
  have hchar : character ({i} : Finset (Fin n)) z = signBit (z i) := character_singleton i z
  have hsum : ∑ j : Fin n, (if j = i then (1 : ℝ) else 0) * (signBit (z j) : ℝ) =
      (signBit (z i) : ℝ) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [if_neg hji]
      simp
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hsq : (signBit (z i) : ℝ) * (signBit (z i) : ℝ) = 1 := by
    rw [← Int.cast_mul, signBit_mul_self, Int.cast_one]
  simp only [hchar, hsum, zero_add]
  rw [hsq]
  norm_num

/-- 恒等编码下，非空任务 `S` 可读当且仅当 `S` 是单点集。 -/
theorem readable_refl_iff {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) :
    Readable (Equiv.refl (Cube n)) S ↔ S.card = 1 := by
  constructor
  · intro hr
    have hr' : StrictLTF (fun z : Cube n => character S z) := by
      simpa [Readable] using hr
    by_contra h1
    have hpos : 0 < S.card := Finset.card_pos.mpr hS
    have h2 : 2 ≤ S.card := by omega
    exact character_not_strictLTF h2 hr'
  · intro hcard
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
    unfold Readable
    simpa using strictLTF_character_singleton (n := n) i

/-- **A1（恒等编码）**：恒等编码下恰有 `n` 个非空 Walsh 任务可读。 -/
theorem a1_identity_exact (n : ℕ) :
    (Finset.univ.filter (fun S : Finset (Fin n) =>
      S.Nonempty ∧ Readable (Equiv.refl (Cube n)) S)).card = n := by
  have hset : Finset.univ.filter (fun S : Finset (Fin n) =>
        S.Nonempty ∧ Readable (Equiv.refl (Cube n)) S)
      = Finset.univ.image (fun i : Fin n => ({i} : Finset (Fin n))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hne, hr⟩
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp ((readable_refl_iff S hne).mp hr)
      exact ⟨i, hi.symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨Finset.singleton_nonempty i,
        (readable_refl_iff ({i} : Finset (Fin n)) (Finset.singleton_nonempty i)).mpr (by simp)⟩
  rw [hset, Finset.card_image_of_injective _ (fun i j h => by simpa using h),
    Finset.card_univ, Fintype.card_fin]

/-- 恒等编码给出 `HasK n n`。 -/
theorem hasK_self (n : ℕ) : HasK n n := by
  refine ⟨Equiv.refl (Cube n),
    Finset.univ.filter (fun S : Finset (Fin n) =>
      S.Nonempty ∧ Readable (Equiv.refl (Cube n)) S), a1_identity_exact n, ?_⟩
  intro S hS
  simpa using hS

/-! ## 2. 交换 `000` 与 `111` 的立方体置换 -/

/-- 全 `false` 顶点 `000`。 -/
def swap3Zero : Cube 3 := fun _ => false

/-- 全 `true` 顶点 `111`。 -/
def swap3One : Cube 3 := fun _ => true

theorem swap3Zero_ne_swap3One : swap3Zero ≠ swap3One := by
  intro h
  have h0 : swap3Zero 0 = swap3One 0 := congr_fun h 0
  simp [swap3Zero, swap3One] at h0

/-- 只交换 `000 ↔ 111`、其余六点不动的映射。 -/
def swap3Fun (x : Cube 3) : Cube 3 :=
  if x = swap3Zero then swap3One else if x = swap3One then swap3Zero else x

theorem swap3Fun_zero : swap3Fun swap3Zero = swap3One := by
  simp [swap3Fun]

theorem swap3Fun_one : swap3Fun swap3One = swap3Zero := by
  have h : swap3One ≠ swap3Zero := Ne.symm swap3Zero_ne_swap3One
  simp [swap3Fun, h]

theorem swap3Fun_of_ne (x : Cube 3) (h0 : x ≠ swap3Zero) (h1 : x ≠ swap3One) :
    swap3Fun x = x := by
  simp [swap3Fun, h0, h1]

/-- `000 ↔ 111` 交换是对合。 -/
theorem a1_swap3_involution : Function.Involutive swap3Fun := by
  intro x
  by_cases h0 : x = swap3Zero
  · rw [h0, swap3Fun_zero, swap3Fun_one]
  · by_cases h1 : x = swap3One
    · rw [h1, swap3Fun_one, swap3Fun_zero]
    · rw [swap3Fun_of_ne x h0 h1, swap3Fun_of_ne x h0 h1]

/-- 由对合得到的立方体置换（编码 `e`）。 -/
def swap3 : Equiv.Perm (Cube 3) := a1_swap3_involution.toPerm

@[simp] theorem swap3_apply (x : Cube 3) : swap3 x = swap3Fun x := rfl

/-- 对合置换的逆等于自身（`Readable` 用 `e.symm`）。 -/
theorem swap3_symm : swap3.symm = swap3 := rfl

@[simp] theorem swap3_symm_apply (x : Cube 3) : swap3.symm x = swap3Fun x := by
  rw [swap3_symm]
  rfl

/-! ### 2.1 符号翻转公式 -/

/-- 交换 `000 ↔ 111` 后各坐标符号：恰在两极点处整体翻号。 -/
theorem swap3_signBit_eq (z : Cube 3) (i : Fin 3) :
    signBit (swap3 z i) =
      if z = swap3Zero ∨ z = swap3One then -signBit (z i) else signBit (z i) := by
  by_cases h : z = swap3Zero ∨ z = swap3One
  · rw [if_pos h]
    rcases h with h0 | h1
    · rw [h0, swap3_apply, swap3Fun_zero]
      simp [swap3Zero, swap3One]
    · rw [h1, swap3_apply, swap3Fun_one]
      simp [swap3Zero, swap3One]
  · rw [if_neg h]
    have h0 : z ≠ swap3Zero := fun hh => h (Or.inl hh)
    have h1 : z ≠ swap3One := fun hh => h (Or.inr hh)
    rw [swap3_apply, swap3Fun_of_ne z h0 h1]

/-- 交换 `000 ↔ 111` 后的特征函数：在两极点上乘 `(-1)^{|S|}`，其余点不变。 -/
theorem character_swap3 (S : Finset (Fin 3)) (z : Cube 3) :
    character S (swap3 z) =
      if z = swap3Zero ∨ z = swap3One then (-1) ^ S.card * character S z else character S z := by
  rw [character_eq_prod_rd, character_eq_prod_rd]
  split_ifs with h
  · rw [← Finset.prod_neg]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [swap3_signBit_eq z i, if_pos h]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [swap3_signBit_eq z i, if_neg h]

/-- 二元对任务在 `swap3` 下逐点不变（两个符号同时翻转）。 -/
theorem character_swap3_card_two {S : Finset (Fin 3)} (hS : S.card = 2) (z : Cube 3) :
    character S (swap3 z) = character S z := by
  rw [character_swap3]
  split_ifs with h
  · rw [hS]
    have h2 : (-1 : ℤ) ^ 2 = 1 := by norm_num
    rw [h2, one_mul]
  · rfl

/-- 二元对任务在 `swap3` 下不可读：其读数作为 `z` 的函数仍是该二重特征本身。 -/
theorem not_readable_swap3_pair {S : Finset (Fin 3)} (hS : S.card = 2) :
    ¬ Readable swap3 S := by
  unfold Readable
  have hfun : (fun z : Cube 3 => character S (swap3.symm z)) = fun z => character S z := by
    funext z
    rw [swap3_symm_apply]
    exact character_swap3_card_two hS z
  rw [hfun]
  exact character_not_strictLTF (by omega)

/-! ### 2.2 正例：四个显式整数权重证书 -/

/-- 从整数权重证书得到严格线性阈值：整数量词的判定可完全用 `decide` 完成。 -/
theorem strictLTF_of_int_cert {n : ℕ} {g : Cube n → ℤ} (W : Fin n → ℤ) (B : ℤ)
    (h : ∀ z : Cube n, 0 < g z * (B + ∑ i, W i * signBit (z i))) : StrictLTF g := by
  refine ⟨fun i => (W i : ℝ), (B : ℝ), fun z => ?_⟩
  have hz : (0 : ℤ) < g z * (B + ∑ i, W i * signBit (z i)) := h z
  have hcast : ((g z * (B + ∑ i, W i * signBit (z i)) : ℤ) : ℝ) =
      (g z : ℝ) * ((B : ℝ) + ∑ i, (W i : ℝ) * (signBit (z i) : ℝ)) := by
    push_cast
    ring
  rw [← hcast]
  exact_mod_cast hz

/-- 单点任务 `{0}` 可读：`w = (1,-1,-1)`，`b = 0`。 -/
theorem swap3_readable_zero : Readable swap3 ({0} : Finset (Fin 3)) := by
  unfold Readable
  refine strictLTF_of_int_cert (![1, -1, -1] : Fin 3 → ℤ) 0 ?_
  simp only [swap3_symm_apply]
  decide

/-- 单点任务 `{1}` 可读：`w = (-1,1,-1)`，`b = 0`。 -/
theorem swap3_readable_one : Readable swap3 ({1} : Finset (Fin 3)) := by
  unfold Readable
  refine strictLTF_of_int_cert (![-1, 1, -1] : Fin 3 → ℤ) 0 ?_
  simp only [swap3_symm_apply]
  decide

/-- 单点任务 `{2}` 可读：`w = (-1,-1,1)`，`b = 0`。 -/
theorem swap3_readable_two : Readable swap3 ({2} : Finset (Fin 3)) := by
  unfold Readable
  refine strictLTF_of_int_cert (![-1, -1, 1] : Fin 3 → ℤ) 0 ?_
  simp only [swap3_symm_apply]
  decide

/-- 三重任务 `{0,1,2}` 可读：`w = (-1,-1,-1)`，`b = 0`。 -/
theorem swap3_readable_univ : Readable swap3 (Finset.univ : Finset (Fin 3)) := by
  unfold Readable
  refine strictLTF_of_int_cert (![-1, -1, -1] : Fin 3 → ℤ) 0 ?_
  simp only [swap3_symm_apply]
  decide

/-! ### 2.3 不可分证书：三个二元对任务的零阶/一阶矩全为零 -/

/-- `{0,1}` 的不可分证书：零阶矩与全部一阶矩为零（`decide` 判定）。 -/
theorem swap3_inseparable_01 :
    zerothMoment (fun z : Cube 3 => character ({0, 1} : Finset (Fin 3)) (swap3 z)) = 0 ∧
      ∀ k : Fin 3,
        firstMoment (fun z : Cube 3 => character ({0, 1} : Finset (Fin 3)) (swap3 z)) k = 0 := by
  refine ⟨?_, fun k => ?_⟩
  · decide
  · fin_cases k <;> decide

/-- `{0,2}` 的不可分证书。 -/
theorem swap3_inseparable_02 :
    zerothMoment (fun z : Cube 3 => character ({0, 2} : Finset (Fin 3)) (swap3 z)) = 0 ∧
      ∀ k : Fin 3,
        firstMoment (fun z : Cube 3 => character ({0, 2} : Finset (Fin 3)) (swap3 z)) k = 0 := by
  refine ⟨?_, fun k => ?_⟩
  · decide
  · fin_cases k <;> decide

/-- `{1,2}` 的不可分证书。 -/
theorem swap3_inseparable_12 :
    zerothMoment (fun z : Cube 3 => character ({1, 2} : Finset (Fin 3)) (swap3 z)) = 0 ∧
      ∀ k : Fin 3,
        firstMoment (fun z : Cube 3 => character ({1, 2} : Finset (Fin 3)) (swap3 z)) k = 0 := by
  refine ⟨?_, fun k => ?_⟩
  · decide
  · fin_cases k <;> decide

/-! ### 2.4 恰有四个非空任务可读 -/

/-- 三个二元对任务都不可读。 -/
theorem not_readable_swap3_01 : ¬ Readable swap3 ({0, 1} : Finset (Fin 3)) :=
  not_readable_swap3_pair (by decide)

theorem not_readable_swap3_02 : ¬ Readable swap3 ({0, 2} : Finset (Fin 3)) :=
  not_readable_swap3_pair (by decide)

theorem not_readable_swap3_12 : ¬ Readable swap3 ({1, 2} : Finset (Fin 3)) :=
  not_readable_swap3_pair (by decide)

/-- **A1（三灯）**：交换 `000 ↔ 111` 下恰有 4 个非空 Walsh 任务可读：
`{0}, {1}, {2}, {0,1,2}`。 -/
theorem a1_swap3_exact_four :
    (Finset.univ.filter (fun S : Finset (Fin 3) =>
      S.Nonempty ∧ Readable swap3 S)).card = 4 := by
  have hset : Finset.univ.filter (fun S : Finset (Fin 3) => S.Nonempty ∧ Readable swap3 S)
      = ({({0} : Finset (Fin 3)), {1}, {2}, Finset.univ} : Finset (Finset (Fin 3))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hne, hr⟩
      by_cases h2 : S.card = 2
      · exact absurd hr (not_readable_swap3_pair h2)
      · have hpos : 0 < S.card := Finset.card_pos.mpr hne
        have hle : S.card ≤ 3 := by simpa using S.card_le_univ
        have h13 : S.card = 1 ∨ S.card = 3 := by omega
        rcases h13 with h1 | h3
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
          fin_cases i <;> simp
        · have hun : S = Finset.univ :=
            (Finset.card_eq_iff_eq_univ S).mp (by simpa using h3)
          subst hun
          simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨Finset.singleton_nonempty 0, swap3_readable_zero⟩
      · exact ⟨Finset.singleton_nonempty 1, swap3_readable_one⟩
      · exact ⟨Finset.singleton_nonempty 2, swap3_readable_two⟩
      · exact ⟨Finset.univ_nonempty, swap3_readable_univ⟩
  rw [hset]
  decide

/-- `swap3` 给出 `HasK 3 4`：四个可读任务即见证。 -/
theorem a1_swap3_gives_HasK : HasK 3 4 := by
  refine ⟨swap3, Finset.univ.filter (fun S : Finset (Fin 3) => S.Nonempty ∧ Readable swap3 S),
    a1_swap3_exact_four, ?_⟩
  intro S hS
  simpa using hS

/-! ## 3.5 直积编码：`HasK` 的可加性 -/

/-- 第一块坐标（前 `n` 个）的嵌入。 -/
def castAddEmb (n m : ℕ) : Fin n ↪ Fin (n + m) :=
  ⟨Fin.castAdd m, Fin.castAdd_injective n m⟩

/-- 第二块坐标（后 `m` 个）的嵌入。 -/
def natAddEmb (n m : ℕ) : Fin m ↪ Fin (n + m) :=
  ⟨Fin.natAdd n, Fin.natAdd_injective m n⟩

@[simp] theorem castAddEmb_apply (n m : ℕ) (i : Fin n) :
    castAddEmb n m i = Fin.castAdd m i := rfl

@[simp] theorem natAddEmb_apply (n m : ℕ) (i : Fin m) :
    natAddEmb n m i = Fin.natAdd n i := rfl

/-- 任务集在第一块上的嵌入。 -/
def castAddTasksEmb (n m : ℕ) : Finset (Fin n) ↪ Finset (Fin (n + m)) :=
  ⟨fun S => S.map (castAddEmb n m), Finset.map_injective (castAddEmb n m)⟩

/-- 任务集在第二块上的嵌入。 -/
def natAddTasksEmb (n m : ℕ) : Finset (Fin m) ↪ Finset (Fin (n + m)) :=
  ⟨fun S => S.map (natAddEmb n m), Finset.map_injective (natAddEmb n m)⟩

/-- 直积编码：两个立方体上的置换按前后两块拼成一个置换。 -/
def cubeProdPerm {n m : ℕ} (e1 : Equiv.Perm (Cube n)) (e2 : Equiv.Perm (Cube m)) :
    Equiv.Perm (Cube (n + m)) where
  toFun z := Fin.append (e1 (fun i => z (Fin.castAdd m i))) (e2 (fun j => z (Fin.natAdd n j)))
  invFun z :=
    Fin.append (e1.symm (fun i => z (Fin.castAdd m i))) (e2.symm (fun j => z (Fin.natAdd n j)))
  left_inv z := by
    funext k
    refine Fin.addCases ?_ ?_ k
    · intro i
      simp [Fin.append_left]
    · intro j
      simp [Fin.append_right]
  right_inv z := by
    funext k
    refine Fin.addCases ?_ ?_ k
    · intro i
      simp [Fin.append_left]
    · intro j
      simp [Fin.append_right]

/-- 直积编码的逆作用：前后两块分别是两个因子的逆。 -/
theorem cubeProdPerm_symm_apply {n m : ℕ} (e1 : Equiv.Perm (Cube n))
    (e2 : Equiv.Perm (Cube m)) (z : Cube (n + m)) :
    (cubeProdPerm e1 e2).symm z =
      Fin.append (e1.symm (fun i => z (Fin.castAdd m i)))
        (e2.symm (fun j => z (Fin.natAdd n j))) := rfl

/-- 沿第一块投影拉回的严格线性阈值仍是严格线性阈值（权重第二块补零）。 -/
theorem strictLTF_precomp_castAdd {n m : ℕ} {g : Cube n → ℤ} (hg : StrictLTF g) :
    StrictLTF (fun z : Cube (n + m) => g (fun i => z (Fin.castAdd m i))) := by
  obtain ⟨w, b, h⟩ := hg
  refine ⟨Fin.append w (fun _ => (0 : ℝ)), b, fun z => ?_⟩
  have hsum : ∑ i : Fin (n + m), Fin.append w (fun _ => (0 : ℝ)) i * (signBit (z i) : ℝ)
      = ∑ i : Fin n, w i * (signBit (z (Fin.castAdd m i)) : ℝ) := by
    rw [Fin.sum_univ_add
      (f := fun i => Fin.append w (fun _ => (0 : ℝ)) i * (signBit (z i) : ℝ))]
    simp
  rw [hsum]
  exact h (fun i => z (Fin.castAdd m i))

/-- 沿第二块投影拉回的严格线性阈值仍是严格线性阈值（权重第一块补零）。 -/
theorem strictLTF_precomp_natAdd {n m : ℕ} {g : Cube m → ℤ} (hg : StrictLTF g) :
    StrictLTF (fun z : Cube (n + m) => g (fun j => z (Fin.natAdd n j))) := by
  obtain ⟨w, b, h⟩ := hg
  refine ⟨Fin.append (fun _ => (0 : ℝ)) w, b, fun z => ?_⟩
  have hsum : ∑ i : Fin (n + m), Fin.append (fun _ => (0 : ℝ)) w i * (signBit (z i) : ℝ)
      = ∑ j : Fin m, w j * (signBit (z (Fin.natAdd n j)) : ℝ) := by
    rw [Fin.sum_univ_add
      (f := fun i => Fin.append (fun _ => (0 : ℝ)) w i * (signBit (z i) : ℝ))]
    simp
  rw [hsum]
  exact h (fun j => z (Fin.natAdd n j))

/-- 直积编码下，第一块的任务保持可读。 -/
theorem readable_prod_fst {n m : ℕ} (e1 : Equiv.Perm (Cube n)) (e2 : Equiv.Perm (Cube m))
    {S : Finset (Fin n)} (hS : Readable e1 S) :
    Readable (cubeProdPerm e1 e2) (S.map (castAddEmb n m)) := by
  unfold Readable at hS ⊢
  have hchar : (fun z : Cube (n + m) =>
      character (S.map (castAddEmb n m)) ((cubeProdPerm e1 e2).symm z))
      = fun z : Cube (n + m) =>
        character S (e1.symm (fun i => z (Fin.castAdd m i))) := by
    funext z
    rw [character_eq_prod_rd, character_eq_prod_rd, Finset.prod_map, cubeProdPerm_symm_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Fin.append_left]
  rw [hchar]
  exact strictLTF_precomp_castAdd (m := m) (g := fun z => character S (e1.symm z)) hS

/-- 直积编码下，第二块的任务保持可读。 -/
theorem readable_prod_snd {n m : ℕ} (e1 : Equiv.Perm (Cube n)) (e2 : Equiv.Perm (Cube m))
    {S : Finset (Fin m)} (hS : Readable e2 S) :
    Readable (cubeProdPerm e1 e2) (S.map (natAddEmb n m)) := by
  unfold Readable at hS ⊢
  have hchar : (fun z : Cube (n + m) =>
      character (S.map (natAddEmb n m)) ((cubeProdPerm e1 e2).symm z))
      = fun z : Cube (n + m) =>
        character S (e2.symm (fun j => z (Fin.natAdd n j))) := by
    funext z
    rw [character_eq_prod_rd, character_eq_prod_rd, Finset.prod_map, cubeProdPerm_symm_apply]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [Fin.append_right]
  rw [hchar]
  exact strictLTF_precomp_natAdd (n := n) (g := fun z => character S (e2.symm z)) hS

/-- **直积编码的加性**：`M(n+m) ≥ M(n) + M(m)`，即在 `HasK` 语言下 `HasK (n+m) (k+l)`。 -/
theorem HasK.add {n m k l : ℕ} (h1 : HasK n k) (h2 : HasK m l) : HasK (n + m) (k + l) := by
  obtain ⟨e1, T1, hc1, hT1⟩ := h1
  obtain ⟨e2, T2, hc2, hT2⟩ := h2
  refine ⟨cubeProdPerm e1 e2,
    (T1.map (castAddTasksEmb n m)) ∪ (T2.map (natAddTasksEmb n m)), ?_, ?_⟩
  · have hdisj : Disjoint (T1.map (castAddTasksEmb n m)) (T2.map (natAddTasksEmb n m)) := by
      rw [Finset.disjoint_left]
      intro A hA1 hA2
      obtain ⟨S1, hS1, hA1eq⟩ := Finset.mem_map.mp hA1
      obtain ⟨S2, hS2, hA2eq⟩ := Finset.mem_map.mp hA2
      have hA1' : S1.map (castAddEmb n m) = A := hA1eq
      have hA2' : S2.map (natAddEmb n m) = A := hA2eq
      obtain ⟨a, ha⟩ := (hT1 S1 hS1).1
      have hmem : castAddEmb n m a ∈ S1.map (castAddEmb n m) :=
        Finset.mem_map_of_mem (castAddEmb n m) ha
      rw [hA1', ← hA2'] at hmem
      obtain ⟨b, -, hbeq⟩ := Finset.mem_map.mp hmem
      have heq : n + b.val = a.val := by
        have hv := congrArg Fin.val hbeq
        simpa [natAddEmb, castAddEmb, Fin.val_natAdd, Fin.val_castAdd] using hv
      have hlt : a.val < n := a.isLt
      omega
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, hc1, hc2]
  · intro S hS
    rw [Finset.mem_union] at hS
    rcases hS with hS | hS
    · obtain ⟨S0, hS0, hSeq⟩ := Finset.mem_map.mp hS
      have hSeq' : S = S0.map (castAddEmb n m) := hSeq.symm
      refine ⟨?_, ?_⟩
      · rw [hSeq']
        obtain ⟨a, ha⟩ := (hT1 S0 hS0).1
        exact ⟨castAddEmb n m a, Finset.mem_map_of_mem (castAddEmb n m) ha⟩
      · rw [hSeq']
        exact readable_prod_fst e1 e2 (hT1 S0 hS0).2
    · obtain ⟨S0, hS0, hSeq⟩ := Finset.mem_map.mp hS
      have hSeq' : S = S0.map (natAddEmb n m) := hSeq.symm
      refine ⟨?_, ?_⟩
      · rw [hSeq']
        obtain ⟨a, ha⟩ := (hT2 S0 hS0).1
        exact ⟨natAddEmb n m a, Finset.mem_map_of_mem (natAddEmb n m) ha⟩
      · rw [hSeq']
        exact readable_prod_snd e1 e2 (hT2 S0 hS0).2

/-- `m` 个三灯分块：`HasK (3m) (4m)`（每块 4 个可读任务）。 -/
theorem hasK_three_mul : ∀ m : ℕ, HasK (3 * m) (4 * m)
  | 0 => by simpa using hasK_self 0
  | m + 1 => by
      have h := HasK.add (hasK_three_mul m) a1_swap3_gives_HasK
      simpa [Nat.mul_succ] using h

/-- **A1（分块下界）**：`M(n) ≥ n + ⌊n/3⌋`，即 `HasK n (n + n/3)`。 -/
theorem a1_block_lower (n : ℕ) : HasK n (n + n / 3) := by
  have h1 : HasK (3 * (n / 3)) (4 * (n / 3)) := hasK_three_mul (n / 3)
  have h2 : HasK (n % 3) (n % 3) := hasK_self (n % 3)
  have h := HasK.add h1 h2
  have hmod : n % 3 < 3 := Nat.mod_lt n (by norm_num)
  have hdiv : 3 * (n / 3) + n % 3 = n := Nat.div_add_mod n 3
  have e1 : 3 * (n / 3) + n % 3 = n := by omega
  have e2 : 4 * (n / 3) + n % 3 = n + n / 3 := by omega
  simpa [e1, e2] using h

/-! ## 5. A2：一阶谱预算恒等式

计划 §A2 的方框恒等式（对 `e` 为立方体双射）：

`∑_{S ≠ ∅} w1(χ_S ∘ e⁻¹) = n`，其中 `w1(g) = ∑ᵢ (2^{-n} ∑_z g(z)·zᵢ)²`。

**口径修正（重要）**：计划给出的“理由”——*双射只把 Walsh 基的行重新排列*——是**错的**
（一般双射不是 Walsh 基的置换：逐任务的 `w1` 值确实会变，见 §5.4 的 `n = 2` 见证），
但**结论本身对任意双射都为真**，理由不是“行置换”而是 **Parseval 恒等式**：
`{χ_S}` 是 `ℝ^{Cube n}` 的一组正交基（`∑_S χ_S(x)χ_S(y) = 2^n δ_{xy}`），
而把求值点用任意双射 `e` 重标号（`x ↦ e(x)`）不改变内积结构，于是对每个坐标 `i`：
`∑_S (2^{-n}⟨χ_S, Vᵢ⟩)² = 2^{-n}‖Vᵢ‖² = 1`（`Vᵢ(x) = signBit(e(x)ᵢ)`），
`S = ∅` 项为 `(2^{-n}∑_x Vᵢ)² = 0`。故 `a2_budget_parseval` 无需任何仿射/线性假设：
`a2_parseval_general` 对**任意**双射成立，`a2_parseval_affine`（坐标置换）只是其特例。

因此本文件**不**提供（也不存在）“任意双射下恒等式为假的 `n=2` 反例”；
取而代之交付：一般 Parseval 定理、坐标置换推论、以及“逐任务权重不守恒但总和守恒”的
`n=2` 显式见证 `a2_per_task_weights_not_preserved` + `a2_parseval_two_swap`。
-/

/-- 一阶谱权重：`w1(g) = ∑ᵢ (2^{-n} ∑_z g(z)·signBit(zᵢ))²`。 -/
noncomputable def w1 {n : ℕ} (g : Cube n → ℤ) : ℝ :=
  ∑ i : Fin n, ((1 / (2 : ℝ) ^ n) * ∑ z : Cube n, (g z : ℝ) * (signBit (z i) : ℝ)) ^ 2

/-! ### 5.1 子集求和公式与 Walsh 正交性 -/

/-- `∏ᵢ (1 + tᵢ) = ∑_S ∏_{i∈S} tᵢ`（子集展开）。 -/
theorem sum_prod_subset {n : ℕ} (t : Fin n → ℝ) :
    ∑ S : Finset (Fin n), ∏ i ∈ S, t i = ∏ i : Fin n, (1 + t i) := by
  have h := Finset.prod_add t (fun _ : Fin n => (1 : ℝ)) (Finset.univ : Finset (Fin n))
  simp only [Finset.prod_const_one, mul_one] at h
  rw [Finset.powerset_univ] at h
  have hprod : (∏ i : Fin n, (1 + t i)) = ∏ i : Fin n, (t i + 1) :=
    Finset.prod_congr rfl fun i _ => by ring
  rw [hprod, ← h]

/-- Walsh 特征的正交性（实值形式）：`∑_S χ_S(x)χ_S(y) = 2^n δ_{xy}`。 -/
theorem sum_character_mul_character {n : ℕ} (x y : Cube n) :
    ∑ S : Finset (Fin n), (character S x : ℝ) * (character S y : ℝ) =
      if x = y then (2 : ℝ) ^ n else 0 := by
  have hterm : ∀ S : Finset (Fin n), (character S x : ℝ) * (character S y : ℝ) =
      ∏ i ∈ S, ((signBit (x i) : ℝ) * (signBit (y i) : ℝ)) := by
    intro S
    rw [character_eq_prod_rd, character_eq_prod_rd]
    push_cast
    rw [Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [sum_prod_subset]
  by_cases hxy : x = y
  · rw [if_pos hxy, hxy]
    have h2 : ∀ i : Fin n, (1 + (signBit (y i) : ℝ) * (signBit (y i) : ℝ)) = 2 := by
      intro i
      have hs : (signBit (y i) : ℝ) * (signBit (y i) : ℝ) = 1 := by
        rw [← Int.cast_mul, signBit_mul_self, Int.cast_one]
      rw [hs]
      norm_num
    simp_rw [h2]
    simp
  · rw [if_neg hxy]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hc
      push Not at hc
      exact hxy (funext hc)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hzero : (signBit (x i) : ℝ) * (signBit (y i) : ℝ) = -1 := by
      cases hx : x i <;> cases hy : y i <;> simp_all [signBit]
    rw [hzero]
    norm_num

/-- **Walsh Parseval 恒等式**：`∑_S ⟨χ_S, f⟩² = 2^n ‖f‖²`。 -/
theorem sum_sq_walsh {n : ℕ} (f : Cube n → ℝ) :
    ∑ S : Finset (Fin n), (∑ z : Cube n, (character S z : ℝ) * f z) ^ 2 =
      (2 : ℝ) ^ n * ∑ z : Cube n, (f z) ^ 2 := by
  have hexp : ∀ S : Finset (Fin n),
      (∑ z : Cube n, (character S z : ℝ) * f z) ^ 2 =
        ∑ z : Cube n, ∑ z' : Cube n,
          ((character S z : ℝ) * (character S z' : ℝ)) * (f z * f z') := by
    intro S
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ z : Cube n,
      ∑ S : Finset (Fin n), ∑ z' : Cube n,
          ((character S z : ℝ) * (character S z' : ℝ)) * (f z * f z')
        = ∑ z' : Cube n, ((if z = z' then (2 : ℝ) ^ n else 0) * (f z * f z')) := by
    intro z
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z' _ => ?_
    rw [← Finset.sum_mul, sum_character_mul_character]
  simp_rw [hinner]
  have hdiag : ∀ z : Cube n,
      ∑ z' : Cube n, ((if z = z' then (2 : ℝ) ^ n else 0) * (f z * f z'))
        = (2 : ℝ) ^ n * (f z * f z) := by
    intro z
    have hsplit : ∀ z' : Cube n,
        ((if z = z' then (2 : ℝ) ^ n else 0) * (f z * f z'))
          = (if z = z' then (2 : ℝ) ^ n * (f z * f z') else 0) := by
      intro z'
      by_cases h : z = z' <;> simp [h]
    simp_rw [hsplit]
    rw [Finset.sum_ite_eq]
    simp
  simp_rw [hdiag]
  rw [← Finset.mul_sum]
  exact congrArg (fun t => (2 : ℝ) ^ n * t)
    (Finset.sum_congr rfl fun z _ => by ring)

/-! ### 5.2 任意双射下的谱预算恒等式（结论为真，理由需更正） -/

/-- 把 `w1` 的实数和换成整数和：只需给出每个坐标上的整数一阶矩。 -/
theorem w1_eq_inners {n : ℕ} {g : Cube n → ℤ} {A : Fin n → ℤ}
    (h : ∀ i : Fin n, ∑ z : Cube n, g z * signBit (z i) = A i) :
    w1 g = ∑ i : Fin n, ((1 / (2 : ℝ) ^ n) * (A i : ℝ)) ^ 2 := by
  rw [w1]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcast : ∑ z : Cube n, (g z : ℝ) * (signBit (z i) : ℝ) = (A i : ℝ) := by
    rw [← h i]
    push_cast
    ring
  rw [hcast]

/-- **A2（谱预算恒等式，任意双射）**：对任意立方体双射 `e`，
`∑_{S ≠ ∅} w1(χ_S ∘ e^{-1}) = n`。这是 Parseval 恒等式的重标号形式。 -/
theorem a2_parseval_general (n : ℕ) (e : Equiv.Perm (Cube n)) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty),
      w1 (fun z : Cube n => character S (e.symm z)) = (n : ℝ) := by
  have hchange : ∀ (S : Finset (Fin n)) (i : Fin n),
      (∑ z : Cube n, (character S (e.symm z) : ℝ) * (signBit (z i) : ℝ))
        = ∑ x : Cube n, (character S x : ℝ) * (signBit (e x i) : ℝ) := by
    intro S i
    rw [← Equiv.sum_comp e
      (fun z => (character S (e.symm z) : ℝ) * (signBit (z i) : ℝ))]
    simp
  have hper : ∀ i : Fin n,
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty),
        ((1 / (2 : ℝ) ^ n) * ∑ z : Cube n,
          (character S (e.symm z) : ℝ) * (signBit (z i) : ℝ)) ^ 2 = 1 := by
    intro i
    -- 坐标函数 `Vᵢ(x) = signBit(e x i)` 在立方体上的均值为零
    have hvx : ∑ x : Cube n, (signBit (e x i) : ℝ) = 0 := by
      rw [Equiv.sum_comp e (fun z => (signBit (z i) : ℝ))]
      have h : ∑ z : Cube n, signBit (z i) = 0 := by
        have hz : ∑ z : Cube n, chi (coordZ i) z = 0 :=
          sum_chi_eq_zero (n := n) (c := coordZ i) (by
            intro hc
            have h1 : coordZ i i = (0 : Fin n → ZMod 2) i := congr_fun hc i
            have h2 : coordZ i i = (1 : ZMod 2) := by simp [coordZ]
            rw [h2] at h1
            simp at h1)
        simpa [chi_coordZ] using hz
      rw [← Int.cast_sum, h]
      norm_num
    -- 去掉 `S = ∅` 的过滤（该项为零）
    have hif : ∀ S : Finset (Fin n),
        (if S.Nonempty then ((1 / (2 : ℝ) ^ n) *
            ∑ x : Cube n, (character S x : ℝ) * (signBit (e x i) : ℝ)) ^ 2 else 0)
          = ((1 / (2 : ℝ) ^ n) *
            ∑ x : Cube n, (character S x : ℝ) * (signBit (e x i) : ℝ)) ^ 2 := by
      intro S
      by_cases hS : S.Nonempty
      · rw [if_pos hS]
      · rw [if_neg hS, Finset.not_nonempty_iff_eq_empty.mp hS]
        simp [character_empty, hvx]
    simp only [hchange]
    rw [Finset.sum_filter]
    simp_rw [hif]
    -- 因子 `(2^{-n})²` 提出
    have hfac : ∑ S : Finset (Fin n),
        ((1 / (2 : ℝ) ^ n) *
          ∑ x : Cube n, (character S x : ℝ) * (signBit (e x i) : ℝ)) ^ 2
        = (1 / (2 : ℝ) ^ n) ^ 2 * ∑ S : Finset (Fin n),
          (∑ x : Cube n, (character S x : ℝ) * (signBit (e x i) : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => by ring
    rw [hfac, sum_sq_walsh (f := fun x => (signBit (e x i) : ℝ))]
    -- `∑_x Vᵢ(x)² = 2^n`
    have hv2 : ∑ x : Cube n, ((signBit (e x i) : ℝ)) ^ 2 = (2 : ℝ) ^ n := by
      have h1 : ∀ x : Cube n, ((signBit (e x i) : ℝ)) ^ 2 = 1 := by
        intro x
        rcases signBit_eq_one_or_neg_one (e x i) with h | h <;> rw [h] <;> norm_num
      simp_rw [h1]
      simp
    rw [hv2]
    have hx2 : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
  simp only [w1]
  rw [Finset.sum_comm]
  trans ∑ i : Fin n, (1 : ℝ)
  · exact Finset.sum_congr rfl fun i _ => hper i
  · simp

/-- 坐标置换编码：`e z = z ∘ σ`。 -/
def coordPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Cube n) where
  toFun z := fun i => z (σ i)
  invFun z := fun i => z (σ.symm i)
  left_inv z := by
    funext i
    simp
  right_inv z := by
    funext i
    simp

/-- **A2（仿射/坐标置换特例）**：坐标置换改码下谱预算恒等式仍为 `n`。
（作为 `a2_parseval_general` 的直接推论；一般双射也成立。） -/
theorem a2_parseval_affine (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty),
      w1 (fun z : Cube n => character S ((coordPerm σ).symm z)) = (n : ℝ) :=
  a2_parseval_general n (coordPerm σ)

/-! ### 5.3 特征任务的 `w1` 只取决于支撑大小是否为 1 -/

/-- 非空 Walsh 特征的一阶谱权重：单点支撑为 `1`，其余为 `0`。 -/
theorem w1_character {n : ℕ} (S : Finset (Fin n)) :
    w1 (fun z => character S z) = if S.card = 1 then 1 else 0 := by
  have hA : ∀ i : Fin n, ∑ z : Cube n, character S z * signBit (z i) =
      (if S = {i} then (2 : ℤ) ^ n else 0) := fun i => sum_character_mul_signBit S i
  rw [w1_eq_inners hA]
  by_cases hS : S.card = 1
  · rw [if_pos hS]
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hS
    rw [Finset.sum_eq_single j]
    · have hcast : (((2 : ℤ) ^ n : ℤ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
      have hif : (if ({j} : Finset (Fin n)) = {j} then (2 : ℤ) ^ n else 0) = (2 : ℤ) ^ n :=
        if_pos rfl
      rw [hif, hcast]
      have hcancel : (1 / (2 : ℝ) ^ n) * (2 : ℝ) ^ n = 1 :=
        div_mul_cancel₀ 1 (pow_ne_zero _ (by norm_num))
      rw [hcancel]
      norm_num
    · intro i _ hij
      have hif : (if ({j} : Finset (Fin n)) = {i} then (2 : ℤ) ^ n else 0) = 0 := by
        rw [if_neg]
        intro h
        have hmem : j ∈ ({i} : Finset (Fin n)) := by
          rw [← h]
          simp
        have hji : j = i := by simpa using hmem
        exact hij hji.symm
      rw [hif]
      ring
    · intro h
      exact absurd (Finset.mem_univ j) h
  · rw [if_neg hS]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hif : (if S = {i} then (2 : ℤ) ^ n else 0) = 0 := by
      rw [if_neg]
      intro h
      exact hS (by rw [h]; simp)
    rw [hif]
    ring

/-! ### 5.4 逐任务权重不守恒但总和守恒（`n = 2` 显式见证）

取 `n = 2` 与交换 `00 ↔ 01`（固定 `10, 11`）的双射 `swap2`。恒等编码下任务 `{1}` 的
`w1 = 1`；而经 `swap2` 重标号后同一任务 `{1}` 的 `w1 = 0`。**逐任务权重确实改变**，
这否证了计划中“双射只把 Walsh 基的行重新排列”的理由；但总和仍为 `2 = n`
（`a2_parseval_two_swap`），结论无误。 -/

/-- `Cube 2` 的顶点 `00`。 -/
def swap2A : Cube 2 := ![false, false]

/-- `Cube 2` 的顶点 `01`。 -/
def swap2B : Cube 2 := ![false, true]

theorem swap2A_ne_swap2B : swap2A ≠ swap2B := by
  intro h
  have h0 : swap2A 1 = swap2B 1 := congr_fun h 1
  simp [swap2A, swap2B] at h0

/-- 只交换 `00 ↔ 01`、其余两点不动的映射。 -/
def swap2Fun (x : Cube 2) : Cube 2 :=
  if x = swap2A then swap2B else if x = swap2B then swap2A else x

theorem swap2Fun_A : swap2Fun swap2A = swap2B := by simp [swap2Fun]

theorem swap2Fun_B : swap2Fun swap2B = swap2A := by
  have h : swap2B ≠ swap2A := Ne.symm swap2A_ne_swap2B
  simp [swap2Fun, h]

theorem swap2Fun_of_ne (x : Cube 2) (h0 : x ≠ swap2A) (h1 : x ≠ swap2B) :
    swap2Fun x = x := by simp [swap2Fun, h0, h1]

/-- `00 ↔ 01` 交换是对合。 -/
theorem a1_swap2_involution : Function.Involutive swap2Fun := by
  intro x
  by_cases h0 : x = swap2A
  · rw [h0, swap2Fun_A, swap2Fun_B]
  · by_cases h1 : x = swap2B
    · rw [h1, swap2Fun_B, swap2Fun_A]
    · rw [swap2Fun_of_ne x h0 h1, swap2Fun_of_ne x h0 h1]

/-- 由对合得到的 `Cube 2` 置换。 -/
def swap2 : Equiv.Perm (Cube 2) := a1_swap2_involution.toPerm

@[simp] theorem swap2_apply (x : Cube 2) : swap2 x = swap2Fun x := rfl

theorem swap2_symm : swap2.symm = swap2 := rfl

@[simp] theorem swap2_symm_apply (x : Cube 2) : swap2.symm x = swap2Fun x := by
  rw [swap2_symm]
  rfl

/-- 恒等编码下任务 `{1}` 的谱权重为 `1`。 -/
theorem w1_character_two_one :
    w1 (fun z : Cube 2 => character ({1} : Finset (Fin 2)) z) = 1 := by
  have hA : ∀ i : Fin 2, ∑ z : Cube 2,
      character ({1} : Finset (Fin 2)) z * signBit (z i) = (if i = 0 then 0 else 4) := by
    intro i
    fin_cases i <;> decide
  rw [w1_eq_inners hA, Fin.sum_univ_two]
  norm_num

/-- `swap2` 重标号后，同一任务 `{1}` 的谱权重变为 `0`。 -/
theorem w1_swap2_character_one :
    w1 (fun z : Cube 2 => character ({1} : Finset (Fin 2)) (swap2.symm z)) = 0 := by
  have hfun : (fun z : Cube 2 => character ({1} : Finset (Fin 2)) (swap2.symm z))
      = fun z : Cube 2 => character ({1} : Finset (Fin 2)) (swap2Fun z) := by
    funext z
    rw [swap2_symm_apply]
  rw [hfun]
  have hA : ∀ i : Fin 2, ∑ z : Cube 2,
      character ({1} : Finset (Fin 2)) (swap2Fun z) * signBit (z i) = 0 := by
    intro i
    fin_cases i <;> decide
  rw [w1_eq_inners hA]
  simp

/-- **逐任务权重不守恒**：`n = 2` 的一个显式双射使 `{1}` 的 `w1` 从 `1` 变为 `0`。 -/
theorem a2_per_task_weights_not_preserved :
    w1 (fun z : Cube 2 => character ({1} : Finset (Fin 2)) (swap2.symm z)) ≠
      w1 (fun z : Cube 2 => character ({1} : Finset (Fin 2)) z) := by
  rw [w1_swap2_character_one, w1_character_two_one]
  norm_num

/-- 同一双射下总和仍为 `2 = n`：`a2_parseval_general` 的直接实例。 -/
theorem a2_parseval_two_swap :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 2) => S.Nonempty),
      w1 (fun z : Cube 2 => character S (swap2.symm z)) = 2 :=
  a2_parseval_general 2 swap2


end MathlibEnv.V4









