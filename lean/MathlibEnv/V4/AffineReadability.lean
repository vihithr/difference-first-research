/-
# MathlibEnv.V4.AffineReadability

V4 A1 第 1 条的后半部分：**任意可逆 `F2` 仿射改码仍恰有 `n` 个可读任务**。

## 建模

* `Vec n := Fin n → ZMod 2`，布尔立方体 `Cube n = Fin n → Bool` 通过
  `toVec : Cube n → Vec n`（`true ↦ 1`，`false ↦ 0`）与 `ofVec : Vec n → Cube n`
  （`0 ↦ false`，非零 `↦ true`）互相转换，`cubeVecEquiv : Cube n ≃ Vec n`。
* 仿射改码由矩阵 `M : Matrix (Fin n) (Fin n) (ZMod 2)` 与平移 `t` 给出：
  `A v = M *ᵥ v + t`。若 `A` 双射（`hM`），则立方体上的置换
  `affPerm M t hM : Equiv.Perm (Cube n)` 定义为使
  `(affPerm M t hM).symm z = ofVec (M *ᵥ toVec z + t)`
  的那个置换。由于仿射双射的逆仍是仿射双射，这正好覆盖“任意可逆 `F2` 仿射改码”：
  任何仿射改码 `e` 都满足 `e = affPerm M t hM`（其中 `A = e.symm` 在坐标下的矩阵表示）。
* 特征拉回（核心计算）：设 `D c := Mᵀ *ᵥ c`，则
  `character S ((affPerm M t hM).symm z) = zsign (suppZ S ⬝ᵥ t) * chi (D (suppZ S)) z`
  （`character_affPerm_symm`）；写成“符号 × 特征”形式即
  `character S ∘ (affPerm M t hM).symm = signBit flip * character T`，其中
  `T = vecSupp (Mᵀ *ᵥ suppZ S)`（`character_affPerm_symm_character_form`）。
  即仿射改码把 Walsh 特征族在“相差整体符号”意义下置换为 `c ↦ Mᵀ c` 的参数族。
* 由于 `M` 可逆（`M *ᵥ ·` 双射 ⟹ `Mᵀ *ᵥ ·` 双射），可读的非空支撑恰为
  `S = vecSupp (D⁻¹ (coordZ i))`（`i : Fin n`），这些支撑两两不同，故恰有 `n` 个：
  `a1_affine_count`。

## 质量

不使用 `sorry` / `admit` / `axiom` / `native_decide` / `unsafe` / `implemented_by` / `extern`。
`#print axioms` 审计显示 `a1_affine_count`、`character_affPerm_symm`、
`readable_affPerm_iff`、`strictLTF_chi_iff`、`transpose_mulVec_injective` 均只依赖
`{propext, Classical.choice, Quot.sound}`。
-/
import MathlibEnv.V4.Core
import MathlibEnv.V4.Readability

open Finset
open Matrix
open scoped BigOperators

set_option linter.deprecated false

namespace MathlibEnv.V4

attribute [local instance] Classical.propDecidable

/-! ## 0. 布尔立方体与 `ZMod 2` 向量的互相转换 -/

/-- `ZMod 2` 向量空间（坐标取值 `0/1`）。 -/
abbrev Vec (n : ℕ) := Fin n → ZMod 2

/-- 布尔立方体到 `ZMod 2` 向量的转换：`true ↦ 1`，`false ↦ 0`。 -/
def toVec {n : ℕ} (b : Cube n) : Vec n := fun i => toZMod (b i)

/-- `ZMod 2` 向量到布尔立方体的转换：`0 ↦ false`，非零 `↦ true`。 -/
def ofVec {n : ℕ} (v : Vec n) : Cube n := fun i => if v i = 0 then false else true

@[simp] theorem toVec_apply {n : ℕ} (b : Cube n) (i : Fin n) : toVec b i = toZMod (b i) := rfl

@[simp] theorem ofVec_apply {n : ℕ} (v : Vec n) (i : Fin n) :
    ofVec v i = if v i = 0 then false else true := rfl

theorem ofVec_toVec {n : ℕ} (b : Cube n) : ofVec (toVec b) = b := by
  funext i
  cases hb : b i <;> simp [ofVec, toVec, hb]

theorem toVec_ofVec {n : ℕ} (v : Vec n) : toVec (ofVec v) = v := by
  funext i
  rw [toVec_apply, ofVec_apply]
  by_cases h : v i = 0
  · rw [if_pos h, toZMod_false, h]
  · rw [if_neg h]
    rcases zmod2_eq_zero_or_one (v i) with h0 | h1
    · exact absurd h0 h
    · rw [h1, toZMod_true]

/-- 布尔立方体与 `ZMod 2` 向量之间的（`true ↦ 1` 的）双射。 -/
def cubeVecEquiv (n : ℕ) : Cube n ≃ Vec n where
  toFun := toVec
  invFun := ofVec
  left_inv := ofVec_toVec
  right_inv := toVec_ofVec

/-- `ZMod 2` 上的符号：`0 ↦ 1`，`1 ↦ -1`（即 `(-1)^{a}`）。 -/
def zsign (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

theorem zsign_zero : zsign (0 : ZMod 2) = 1 := if_pos rfl

theorem zsign_one : zsign (1 : ZMod 2) = -1 := by
  rw [zsign, if_neg zmod2_one_ne_zero]

theorem zsign_add (a b : ZMod 2) : zsign (a + b) = zsign a * zsign b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [zsign_zero, zsign_one, zmod2_one_add_one]

theorem zsign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    zsign (s.sum f) = s.prod (fun i => zsign (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zsign_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zsign_add, ih]

theorem zsign_sum_univ {n : ℕ} (f : Fin n → ZMod 2) :
    zsign (∑ i, f i) = ∏ i, zsign (f i) := zsign_sum Finset.univ f

theorem zsign_eq_one_or_neg_one (a : ZMod 2) : zsign a = 1 ∨ zsign a = -1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · exact Or.inl zsign_zero
  · exact Or.inr zsign_one

/-- 把 `±1` 的 `zsign` 写成布尔符号 `signBit`。 -/
theorem signBit_decide_zsign (a : ZMod 2) :
    signBit (decide (zsign a = -1)) = zsign a := by
  rcases zsign_eq_one_or_neg_one a with h | h
  · rw [h]
    have h1 : decide ((1 : ℤ) = -1) = false := by decide
    rw [h1]
    rfl
  · rw [h]
    have h1 : decide ((-1 : ℤ) = -1) = true := by decide
    rw [h1]
    rfl

/-- 布尔坐标的符号与 `ZMod 2` 坐标的符号一致。 -/
theorem signBit_ofVec {n : ℕ} (v : Vec n) (i : Fin n) : signBit (ofVec v i) = zsign (v i) := by
  rw [ofVec_apply]
  by_cases h : v i = 0
  · rw [if_pos h, signBit_false, h, zsign_zero]
  · rw [if_neg h]
    have h1 : v i = 1 := by
      rcases zmod2_eq_zero_or_one (v i) with h0 | h1
      · exact absurd h0 h
      · exact h1
    rw [signBit_true, h1, zsign_one]

/-- 以 `c` 为指数的 Walsh 特征在布尔向量上的值等于符号和。 -/
theorem chi_ofVec {n : ℕ} (c v : Vec n) : chi c (ofVec v) = zsign (c ⬝ᵥ v) := by
  unfold chi dotProduct
  rw [zsign_sum_univ]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases zmod2_eq_zero_or_one (c i) with h | h
  · rw [h]
    simp [zsign_zero]
  · rw [h]
    rw [if_neg zmod2_one_ne_zero]
    rw [one_mul, signBit_ofVec]

/-! ## 1. 支撑向量的两种搬运 -/

/-- 向量 `c` 的非零坐标集合。 -/
def vecSupp {n : ℕ} (c : Vec n) : Finset (Fin n) := Finset.univ.filter (fun i => c i ≠ 0)

theorem mem_vecSupp {n : ℕ} (c : Vec n) (i : Fin n) : i ∈ vecSupp c ↔ c i ≠ 0 := by
  simp [vecSupp]

theorem suppZ_vecSupp {n : ℕ} (c : Vec n) : suppZ (vecSupp c) = c := by
  funext i
  rw [suppZ_apply]
  by_cases h : c i = 0
  · have hi : i ∉ vecSupp c := by simp [vecSupp, h]
    rw [if_neg hi, h]
  · have hi : i ∈ vecSupp c := by simp [vecSupp, h]
    rw [if_pos hi]
    rcases zmod2_eq_zero_or_one (c i) with h0 | h1
    · exact absurd h0 h
    · exact h1.symm

theorem vecSupp_suppZ {n : ℕ} (S : Finset (Fin n)) : vecSupp (suppZ S) = S := by
  ext i
  rw [mem_vecSupp, suppZ_apply]
  by_cases hi : i ∈ S <;> simp [hi]

theorem vecSupp_eq_empty_iff {n : ℕ} {c : Vec n} : vecSupp c = ∅ ↔ c = 0 := by
  constructor
  · intro h
    funext i
    by_contra hi
    have hmem : i ∈ vecSupp c := by
      rw [mem_vecSupp]
      exact hi
    rw [h] at hmem
    exact absurd hmem (by simp)
  · intro h
    rw [h]
    ext i
    simp [vecSupp]

theorem vecSupp_nonempty_iff {n : ℕ} {c : Vec n} : (vecSupp c).Nonempty ↔ c ≠ 0 := by
  constructor
  · rintro ⟨i, hi⟩ hc
    rw [mem_vecSupp, hc] at hi
    exact hi rfl
  · intro h
    rw [Finset.nonempty_iff_ne_empty]
    intro hne
    exact h (vecSupp_eq_empty_iff.mp hne)

theorem vecSupp_coordZ {n : ℕ} (i : Fin n) : vecSupp (coordZ i) = {i} := by
  ext j
  rw [mem_vecSupp, coordZ_apply]
  by_cases h : j = i <;> simp [h]

theorem suppZ_singleton_eq_coordZ {n : ℕ} (i : Fin n) :
    suppZ ({i} : Finset (Fin n)) = coordZ i := by
  ext j
  rw [suppZ_apply, coordZ_apply]
  by_cases h : j = i <;> simp [h]

theorem coordZ_ne_zero {n : ℕ} (i : Fin n) : coordZ i ≠ 0 := by
  intro h
  have hh := congr_fun h i
  rw [coordZ_apply, Pi.zero_apply] at hh
  rw [if_pos rfl] at hh
  exact zmod2_one_ne_zero hh

theorem coordZ_injective {n : ℕ} : Function.Injective (coordZ (n := n)) := by
  intro i j h
  have hh := congr_fun h i
  rw [coordZ_apply, coordZ_apply] at hh
  rw [if_pos rfl] at hh
  by_cases hij : i = j
  · exact hij
  · rw [if_neg hij] at hh
    exact absurd hh zmod2_one_ne_zero

/-! ## 2. 线性阈值与特征：只有 `0` 与单坐标特征可读 -/

/-- 权和取负。 -/
theorem sum_neg_weights {n : ℕ} (w : Fin n → ℝ) (z : Cube n) :
    (∑ i, (-w i) * (signBit (z i) : ℝ)) = -(∑ i, w i * (signBit (z i) : ℝ)) := by
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- 特征函数取负不改变是否为严格线性阈值函数。 -/
theorem strictLTF_neg_iff {n : ℕ} {g : Cube n → ℤ} :
    StrictLTF (fun z => -g z) ↔ StrictLTF g := by
  constructor
  · rintro ⟨w, b, h⟩
    refine ⟨fun i => -w i, -b, fun z => ?_⟩
    dsimp only
    have hs := sum_neg_weights w z
    have heq : ↑(g z) * (-b + ∑ i, (-w i) * (signBit (z i) : ℝ)) =
        ↑(-g z) * (b + ∑ i, w i * (signBit (z i) : ℝ)) := by
      rw [hs, Int.cast_neg]
      ring
    rw [heq]
    exact h z
  · rintro ⟨w, b, h⟩
    refine ⟨fun i => -w i, -b, fun z => ?_⟩
    dsimp only
    have hs := sum_neg_weights w z
    have heq : ↑(-g z) * (-b + ∑ i, (-w i) * (signBit (z i) : ℝ)) =
        ↑(g z) * (b + ∑ i, w i * (signBit (z i) : ℝ)) := by
      rw [Int.cast_neg, hs]
      ring
    rw [heq]
    exact h z

/-- 乘上 `±1` 不改变是否为严格线性阈值函数。 -/
theorem strictLTF_zsign_mul_iff {n : ℕ} (a : ZMod 2) (g : Cube n → ℤ) :
    StrictLTF (fun z => zsign a * g z) ↔ StrictLTF g := by
  rcases zsign_eq_one_or_neg_one a with h | h
  · have hfun : (fun z => zsign a * g z) = fun z => g z := by
      funext z; rw [h, one_mul]
    rw [hfun]
  · have hfun : (fun z => zsign a * g z) = fun z => -g z := by
      funext z; rw [h, neg_one_mul]
    rw [hfun, strictLTF_neg_iff]

/-- 特征 `chi c` 是严格线性阈值函数当且仅当 `c` 为空或单坐标。 -/
theorem strictLTF_chi_iff {n : ℕ} (c : Vec n) :
    StrictLTF (fun z : Cube n => chi c z) ↔ c = 0 ∨ ∃ i, c = coordZ i := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨hc0, hcoord⟩ := hc
    have hTne : (vecSupp c).Nonempty := vecSupp_nonempty_iff.mpr hc0
    have hTc : c = suppZ (vecSupp c) := (suppZ_vecSupp c).symm
    have hcard : (vecSupp c).card ≠ 1 := by
      intro h1
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
      exact hcoord i (by rw [hTc, hi, suppZ_singleton_eq_coordZ])
    have h2 : 2 ≤ (vecSupp c).card := by
      have hpos : 0 < (vecSupp c).card := Finset.card_pos.mpr hTne
      omega
    have hchar : StrictLTF (fun z : Cube n => character (vecSupp c) z) := by
      have hh : (fun z : Cube n => character (vecSupp c) z) = fun z => chi c z := by
        funext z
        unfold character
        rw [suppZ_vecSupp (c := c)]
      rw [hh]
      exact h
    exact character_not_strictLTF h2 hchar
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨0, 1, fun z => by simp⟩
    · have hch : (fun z : Cube n => chi (coordZ i) z) =
          fun z => character ({i} : Finset (Fin n)) z := by
        funext z
        rw [chi_coordZ, character_singleton]
      rw [hch]
      exact strictLTF_character_singleton i

/-! ## 3. 仿射改码：线性部分、转置与可逆性 -/

/-- 伴随关系：`c ⬝ᵥ (M *ᵥ u) = (Mᵀ *ᵥ c) ⬝ᵥ u`。 -/
theorem dotProduct_mulVec_adj {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (c u : Vec n) :
    c ⬝ᵥ (M *ᵥ u) = Mᵀ *ᵥ c ⬝ᵥ u := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- 可逆仿射映射的线性部分是满射。 -/
theorem mulVec_surjective_of_affine_bijective {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (t : Vec n) (hM : Function.Bijective (fun v : Vec n => M *ᵥ v + t)) :
    Function.Surjective (fun v : Vec n => M *ᵥ v) := by
  intro w
  obtain ⟨v, hv⟩ := hM.surjective (w + t)
  exact ⟨v, add_right_cancel hv⟩

/-- 可逆仿射映射的线性部分是单射。 -/
theorem mulVec_injective_of_affine_bijective {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (t : Vec n) (hM : Function.Bijective (fun v : Vec n => M *ᵥ v + t)) :
    Function.Injective (fun v : Vec n => M *ᵥ v) := by
  intro u v h
  have h' : M *ᵥ u = M *ᵥ v := h
  exact hM.injective (by rw [h'])

/-- 转置作用 `c ↦ Mᵀ *ᵥ c` 的核是平凡的。 -/
theorem transpose_mulVec_eq_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (t : Vec n)
    (hM : Function.Bijective (fun v : Vec n => M *ᵥ v + t)) {c : Vec n}
    (hc : Mᵀ *ᵥ c = 0) : c = 0 := by
  have hsurj := mulVec_surjective_of_affine_bijective M t hM
  by_contra hc0
  have hex : ∃ i : Fin n, c i ≠ 0 := by
    by_contra h
    push Not at h
    exact hc0 (funext fun i => by simpa using h i)
  obtain ⟨i, hi⟩ := hex
  have hdot : c ⬝ᵥ coordZ i = c i := by
    rw [dotProduct]
    rw [Finset.sum_eq_single i]
    · rw [coordZ_apply, if_pos rfl, mul_one]
    · intro j _ hji
      rw [coordZ_apply, if_neg hji, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  obtain ⟨u, hu⟩ := hsurj (coordZ i)
  have hu' : M *ᵥ u = coordZ i := hu
  have h3 : c ⬝ᵥ (M *ᵥ u) = 0 := by
    rw [dotProduct_mulVec_adj, hc]
    simp
  rw [hu', hdot] at h3
  exact hi h3

/-- 转置作用 `c ↦ Mᵀ *ᵥ c` 是单射（从而有限维下双射）。 -/
theorem transpose_mulVec_injective {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (t : Vec n)
    (hM : Function.Bijective (fun v : Vec n => M *ᵥ v + t)) :
    Function.Injective (fun c : Vec n => Mᵀ *ᵥ c) := by
  intro c1 c2 h
  have h' : Mᵀ *ᵥ c1 = Mᵀ *ᵥ c2 := h
  have hsum : Mᵀ *ᵥ (c1 + c2) = 0 := by
    rw [Matrix.mulVec_add, h']
    funext i
    exact zmod2_add_self _
  have hz : c1 + c2 = 0 := transpose_mulVec_eq_zero M t hM hsum
  exact zmod2_add_eq_zero_iff.mp hz

/-- 可逆 `F2` 仿射改码在立方体上诱导的置换（其逆映射为
`z ↦ ofVec (M *ᵥ toVec z + t)`）。 -/
noncomputable def affPerm (n : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 2)) (t : Vec n)
    (hM : Function.Bijective (fun v : Vec n => M *ᵥ v + t)) : Equiv.Perm (Cube n) :=
  ((cubeVecEquiv n).trans
    ((Equiv.ofBijective (fun v : Vec n => M *ᵥ v + t) hM).trans (cubeVecEquiv n).symm)).symm

theorem affPerm_symm_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (t : Vec n)
    (hM : Function.Bijective (fun v : Vec n => M *ᵥ v + t)) (z : Cube n) :
    (affPerm n M t hM).symm z = ofVec (M *ᵥ toVec z + t) := rfl

/-- **特征拉回恒等式**：仿射改码把支撑 `S` 的 Walsh 特征拉回成
支撑为 `Mᵀ *ᵥ suppZ S` 的特征（相差一个整体符号）。 -/
theorem character_affPerm_symm {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (t : Vec n)
    (hM : Function.Bijective (fun v : Vec n => M *ᵥ v + t)) (S : Finset (Fin n))
    (z : Cube n) :
    character S ((affPerm n M t hM).symm z) =
      zsign (suppZ S ⬝ᵥ t) * chi (Mᵀ *ᵥ suppZ S) z := by
  rw [affPerm_symm_apply, character, chi_ofVec]
  rw [dotProduct_add, dotProduct_mulVec_adj, zsign_add]
  have hz : chi (Mᵀ *ᵥ suppZ S) z = zsign (Mᵀ *ᵥ suppZ S ⬝ᵥ toVec z) := by
    nth_rewrite 1 [show z = ofVec (toVec z) from (ofVec_toVec z).symm]
    rw [chi_ofVec]
  rw [hz]
  ring

/-- 特征拉回的“符号 × 特征”形式：仿射改码的拉回把一个 Walsh 任务变成另一个
Walsh 任务（相差一个整体符号），支撑由转置矩阵作用给出。 -/
theorem character_affPerm_symm_character_form {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) (t : Vec n)
    (hM : Function.Bijective (fun v : Vec n => M *ᵥ v + t)) (S : Finset (Fin n)) :
    ∃ (flip : Bool) (T : Finset (Fin n)), ∀ z : Cube n,
      character S ((affPerm n M t hM).symm z) = signBit flip * character T z := by
  refine ⟨decide (zsign (suppZ S ⬝ᵥ t) = -1), vecSupp (Mᵀ *ᵥ suppZ S), fun z => ?_⟩
  rw [character_affPerm_symm]
  congr 1
  · exact (signBit_decide_zsign (suppZ S ⬝ᵥ t)).symm
  · rw [character, suppZ_vecSupp]

/-- 仿射改码下，任务 `S` 可读当且仅当拉回特征的支撑满足严格线性阈值条件。 -/
theorem readable_affPerm_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (t : Vec n)
    (hM : Function.Bijective (fun v : Vec n => M *ᵥ v + t)) (S : Finset (Fin n)) :
    Readable (affPerm n M t hM) S ↔ StrictLTF (fun z : Cube n => chi (Mᵀ *ᵥ suppZ S) z) := by
  unfold Readable
  simp only [character_affPerm_symm]
  exact strictLTF_zsign_mul_iff _ _

/-! ## 4. 主定理：可逆仿射改码恰有 `n` 个可读任务 -/

/-- 非空任务 `S` 在仿射改码下可读当且仅当 `Mᵀ *ᵥ suppZ S` 是单坐标向量。 -/
theorem readable_affPerm_iff_exists_coordZ {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (t : Vec n) (hM : Function.Bijective (fun v : Vec n => M *ᵥ v + t))
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    Readable (affPerm n M t hM) S ↔ ∃ i : Fin n, Mᵀ *ᵥ suppZ S = coordZ i := by
  rw [readable_affPerm_iff, strictLTF_chi_iff]
  have hker : ∀ c : Vec n, Mᵀ *ᵥ c = 0 → c = 0 := fun c => transpose_mulVec_eq_zero M t hM
  constructor
  · rintro (h0 | ⟨i, hi⟩)
    · exact absurd (suppZ_eq_zero_iff.mp (hker (suppZ S) h0)) hS.ne_empty
    · exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    exact Or.inr ⟨i, hi⟩

/-- **A1 仿射半部**：任意可逆 `F2` 仿射改码恰有 `n` 个非空可读任务。 -/
theorem a1_affine_count (n : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 2)) (t : Vec n)
    (hM : Function.Bijective (fun v : Vec n => M *ᵥ v + t)) :
    (Finset.univ.filter (fun S : Finset (Fin n) =>
      S.Nonempty ∧ Readable (affPerm n M t hM) S)).card = n := by
  classical
  have hDin : Function.Injective (fun c : Vec n => Mᵀ *ᵥ c) :=
    transpose_mulVec_injective M t hM
  have hD : Function.Bijective (fun c : Vec n => Mᵀ *ᵥ c) :=
    Finite.injective_iff_bijective.mp hDin
  have hleft : ∀ c : Vec n, Function.invFun (fun c : Vec n => Mᵀ *ᵥ c) (Mᵀ *ᵥ c) = c :=
    fun c => Function.leftInverse_invFun hDin c
  have hright : ∀ w : Vec n,
      Mᵀ *ᵥ Function.invFun (fun c : Vec n => Mᵀ *ᵥ c) w = w :=
    fun w => Function.rightInverse_invFun hD.surjective w
  have hset : Finset.univ.filter (fun S : Finset (Fin n) =>
        S.Nonempty ∧ Readable (affPerm n M t hM) S)
      = Finset.univ.image (fun i : Fin n =>
          vecSupp (Function.invFun (fun c : Vec n => Mᵀ *ᵥ c) (coordZ i))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hne, hr⟩
      obtain ⟨i, hi⟩ := (readable_affPerm_iff_exists_coordZ M t hM hne).mp hr
      refine ⟨i, ?_⟩
      have hc : Function.invFun (fun c : Vec n => Mᵀ *ᵥ c) (coordZ i) = suppZ S := by
        rw [← hi, hleft]
      rw [hc, vecSupp_suppZ]
    · rintro ⟨i, rfl⟩
      have hDc : Mᵀ *ᵥ Function.invFun (fun c : Vec n => Mᵀ *ᵥ c) (coordZ i) = coordZ i :=
        hright (coordZ i)
      have hcne : Function.invFun (fun c : Vec n => Mᵀ *ᵥ c) (coordZ i) ≠ 0 := by
        intro hc
        rw [hc, Matrix.mulVec_zero] at hDc
        exact coordZ_ne_zero i hDc.symm
      have hne : (vecSupp (Function.invFun (fun c : Vec n => Mᵀ *ᵥ c) (coordZ i))).Nonempty :=
        vecSupp_nonempty_iff.mpr hcne
      refine ⟨hne, ?_⟩
      refine (readable_affPerm_iff_exists_coordZ M t hM hne).mpr ⟨i, ?_⟩
      rw [suppZ_vecSupp]
      exact hDc
  rw [hset, Finset.card_image_of_injective _ ?hinj, Finset.card_univ, Fintype.card_fin]
  intro i j hij
  have hij' : vecSupp (Function.invFun (fun c : Vec n => Mᵀ *ᵥ c) (coordZ i))
      = vecSupp (Function.invFun (fun c : Vec n => Mᵀ *ᵥ c) (coordZ j)) := hij
  have h1 : suppZ (vecSupp (Function.invFun (fun c : Vec n => Mᵀ *ᵥ c) (coordZ i)))
      = suppZ (vecSupp (Function.invFun (fun c : Vec n => Mᵀ *ᵥ c) (coordZ j))) := by
    rw [hij']
  rw [suppZ_vecSupp, suppZ_vecSupp] at h1
  have h2 : Mᵀ *ᵥ Function.invFun (fun c : Vec n => Mᵀ *ᵥ c) (coordZ i)
      = Mᵀ *ᵥ Function.invFun (fun c : Vec n => Mᵀ *ᵥ c) (coordZ j) := by
    rw [h1]
  rw [hright (coordZ i), hright (coordZ j)] at h2
  exact coordZ_injective h2

end MathlibEnv.V4
