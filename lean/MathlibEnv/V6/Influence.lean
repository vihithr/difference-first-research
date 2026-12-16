/-
# MathlibEnv.V6.Influence

B1：把「敏感坐标 = 单点上造成差别的差别」接进 V1 的**证书成本**语言。

## 定义（本文件冻结）

* `BoolFun n = Cube n → Bool`：`n` 位布尔函数；
* `flipAt x i`：把输入 `x` 的第 `i` 位翻转（`x ⊕ e_i`）；
* `sensSet f x`：输入 `x` 处的**敏感坐标集** `{ i : f (x ⊕ e_i) ≠ f x }`；
* `totalInfluence f`：**总影响度** `I(f) = 2^{-n} · ∑_x |sensSet f x|`（ℚ 值，精确分数）；
* `avgCertCost f`：**平均证书成本** `E[C(f,X)] = 2^{-n} · ∑_x certCost f x`，`X` 均匀。

## 与 V1 语言的对应关系（重要，别误读）

分母 `certCost`、谓词 `Certifies` 直接取自 V1 的 `MathlibEnv.Common`（`certCost g x` 是点态最小
证书规模，`Certifies g x S` 表示 `S` 是 `g` 在 `x` 处的证书），本文件**不重新定义**它们，因此两套
语言在同一对象上逐字对齐：

| V1 语言 | 本文件 |
|---|---|
| `MathlibEnv.Certifies f x S` | 同一谓词（`f : BoolFun n` 经 `Cube n = Fin n → Bool` 直接可传） |
| `MathlibEnv.certCost f x` | 同一函数（点态最小证书规模） |
| `E_P[certCost(f,X)]`（`P` 均匀） | `avgCertCost f` |

**V1 已有的结论是另一个方向**：`MathlibEnv.entropy_pushforward_le_certCost`
（`Track1a_CertChain` 的 T1.2 第一段）给 `H_P(f(X)) ≤ E_P[certCost(f,X)]`，即**标签熵**被平均
证书成本控制。本文件证明的是**总影响度**被平均证书成本控制（`b1_expected_cert_ge_influence`），
两者都从下方控制 `E[C]`，但对象不同（标签熵 vs 敏感度平均），**V1 并没有证明后一条**。

本文件不含占位证明，不使用非安全特性与非标准公理；只依赖 `propext`/`Classical.choice`/`Quot.sound`。
-/
import MathlibEnv.V6.Core

open Finset
open scoped BigOperators

namespace MathlibEnv.V6

/-! ## 1. 定义 -/

/-- `n` 位布尔函数。`Cube n` 是 V4 的 `Fin n → Bool`。 -/
abbrev BoolFun (n : ℕ) := MathlibEnv.V4.Cube n → Bool

/-- 翻转第 `i` 位：`x ⊕ e_i`。 -/
def flipAt {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!x i)

/-- 输入 `x` 处的敏感坐标集：`{ i : f (x ⊕ e_i) ≠ f x }`。 -/
def sensSet {n : ℕ} (f : BoolFun n) (x : Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun i => f (flipAt x i) ≠ f x

/-- 总影响度 `I(f) = 2^{-n} ∑_x |sensSet f x|`（精确有理数）。 -/
noncomputable def totalInfluence {n : ℕ} (f : BoolFun n) : ℚ :=
  (∑ x : Fin n → Bool, ((sensSet f x).card : ℚ)) / (2 : ℚ) ^ n

/-- 平均证书成本 `E[C(f,X)] = 2^{-n} ∑_x certCost f x`（`X` 均匀，精确有理数）。 -/
noncomputable def avgCertCost {n : ℕ} (f : BoolFun n) : ℚ :=
  (∑ x : Fin n → Bool, ((MathlibEnv.certCost f x : ℕ) : ℚ)) / (2 : ℚ) ^ n

/-- 立方体点数：`|{0,1}^n| = 2^n`。故上面两式里的 `2^n` 就是"输入个数"，
`totalInfluence f` 确实是均匀平均（不是只在符号上写 `2^n`）。 -/
theorem card_cube (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp

/-! ## 2. 翻转的基本引理 -/

/-- 翻转第 `i` 位在 `i` 处取反。 -/
theorem flipAt_self {n : ℕ} (x : Fin n → Bool) (i : Fin n) : flipAt x i i = !x i := by
  simp [flipAt]

/-- 翻转第 `i` 位不动其它坐标。 -/
theorem flipAt_ne {n : ℕ} (x : Fin n → Bool) {i j : Fin n} (h : j ≠ i) :
    flipAt x i j = x j := by
  simp [flipAt, h]

/-- 翻转是对合：`x ⊕ e_i ⊕ e_i = x`。 -/
theorem flipAt_involutive {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    flipAt (flipAt x i) i = x := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [flipAt]
  · simp [flipAt, hj]

/-- 敏感关系对称：`f (x ⊕ e_i) ≠ f x ↔ f x ≠ f (x ⊕ e_i)`。 -/
theorem sensSet_iff {n : ℕ} (f : BoolFun n) (x : Fin n → Bool) (i : Fin n) :
    i ∈ sensSet f x ↔ f (flipAt x i) ≠ f x := by
  simp [sensSet]

/-! ## 3. B1 主定理：证书必含全部敏感坐标 -/

/-- **B1（逐点，精确）**：`S` 是 `f` 在 `x` 处的证书（V1 谓词 `MathlibEnv.Certifies`）⇒
`S` 含 `x` 处的**全部**敏感坐标，即 `sensSet f x ⊆ S`。

证明：若敏感坐标 `i ∉ S`，令 `y = x ⊕ e_i`；`y` 与 `x` 在 `S` 上一致，故 `f y = f x`，
与 `i` 的敏感性 `f y ≠ f x` 矛盾。 -/
theorem b1_cert_contains_sensitive {n : ℕ} (f : BoolFun n) (x : Fin n → Bool)
    (S : Finset (Fin n)) (hS : MathlibEnv.Certifies f x S) : sensSet f x ⊆ S := by
  intro i hi
  rw [sensSet_iff] at hi
  by_contra hcon
  exact hi (hS (flipAt x i) fun j hj => by
    have hji : j ≠ i := fun h => hcon (h ▸ hj)
    exact flipAt_ne x hji)

/-- 逐点推论：`|sensSet f x| ≤ certCost f x`（最小证书至少覆盖全部敏感坐标）。 -/
theorem b1_sens_card_le_certCost {n : ℕ} (f : BoolFun n) (x : Fin n → Bool) :
    (sensSet f x).card ≤ MathlibEnv.certCost f x := by
  obtain ⟨S, hS, hcard⟩ := MathlibEnv.certCost_spec f x
  calc (sensSet f x).card ≤ S.card := Finset.card_le_card (b1_cert_contains_sensitive f x S hS)
    _ = MathlibEnv.certCost f x := hcard

/-- **B1（有限和形式）**：期望证书成本 ≥ 总影响度。

`n` 位、`X` 均匀：`∑_x certCost f x ≥ ∑_x |sensSet f x|`（两边都是精确整数和；除以 `2^n` 得
`E[C(f,X)] ≥ I(f)`）。 -/
theorem b1_expected_cert_ge_influence {n : ℕ} (f : BoolFun n) :
    ∑ x : Fin n → Bool, ((sensSet f x).card : ℚ) ≤
      ∑ x : Fin n → Bool, ((MathlibEnv.certCost f x : ℕ) : ℚ) := by
  refine Finset.sum_le_sum fun x _ => ?_
  exact_mod_cast b1_sens_card_le_certCost f x

/-- **B1（归一化形式）**：`I(f) ≤ E[C(f,X)]`（ℚ 上的精确不等式）。 -/
theorem b1_influence_le_avgCertCost {n : ℕ} (f : BoolFun n) :
    totalInfluence f ≤ avgCertCost f := by
  unfold totalInfluence avgCertCost
  have h := b1_expected_cert_ge_influence f
  have hpos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  rw [div_le_div_iff₀ hpos hpos]
  exact mul_le_mul_of_nonneg_right h (le_of_lt hpos)

/-! ## 4. 敏感坐标集本身不必是证书（B1 的必要说明） -/

/-- 非恒定函数在任一点的最小证书成本为正。（`∅` 若是证书则函数恒定。） -/
theorem certCost_pos_of_not_const {n : ℕ} (f : BoolFun n) (x : Fin n → Bool)
    (hf : ∃ y z : Fin n → Bool, f y ≠ f z) : 0 < MathlibEnv.certCost f x := by
  rw [Nat.pos_iff_ne_zero]
  intro hzero
  obtain ⟨S, hS, hcard⟩ := MathlibEnv.certCost_spec f x
  have hempty : S = ∅ := Finset.card_eq_zero.mp (hcard.trans hzero)
  subst hempty
  obtain ⟨y, z, hyz⟩ := hf
  have hy : f y = f x := hS y (by intro i hi; simp at hi)
  have hz : f z = f x := hS z (by intro i hi; simp at hi)
  exact hyz (hy.trans hz.symm)

/-- `2` 位与函数（AND）。 -/
def andFun : BoolFun 2 := fun x => x 0 && x 1

/-- 在 `x = 00` 处，AND 的两个坐标都**不**敏感。 -/
theorem andFun_sensSet_zero : sensSet andFun (fun _ => false) = ∅ := by
  ext i
  fin_cases i <;> simp [sensSet, flipAt, andFun]

/-- AND 非常数（最小证书成本为正）。 -/
theorem andFun_not_const : ∃ y z : Fin 2 → Bool, andFun y ≠ andFun z :=
  ⟨fun _ => true, fun _ => false, by decide⟩

/-- **B1 的反面说明**：敏感坐标集本身**不必**是证书（故 `I(f)` 不能改成 `E[C]` 的恒等式）。
最小见证：`n = 2` 的 AND 在 `x = 00` 处敏感集为空，但函数非常数，`∅` 不是证书。 -/
theorem b1_sens_not_cert :
    ∃ (f : BoolFun 2) (x : Fin 2 → Bool), ¬ MathlibEnv.Certifies f x (sensSet f x) := by
  refine ⟨andFun, fun _ => false, ?_⟩
  intro hcert
  have hle : MathlibEnv.certCost andFun (fun _ => false) ≤
      (sensSet andFun (fun _ => false)).card :=
    MathlibEnv.certCost_le_of_certifies _ _ hcert
  rw [andFun_sensSet_zero] at hle
  simp at hle
  have hpos := certCost_pos_of_not_const andFun (fun _ => false) andFun_not_const
  omega

/-- 敏感坐标数严格小于最小证书成本：`n = 2` 的 AND 在 `x = 00` 处（`0 < 1`）。 -/
theorem b1_sens_card_lt_certCost_at_and :
    (sensSet andFun (fun _ => false)).card < MathlibEnv.certCost andFun (fun _ => false) := by
  rw [andFun_sensSet_zero]
  simp only [Finset.card_empty]
  exact certCost_pos_of_not_const andFun (fun _ => false) andFun_not_const

/-- **B1 的严格间隙（逐点）**：存在函数与输入使敏感坐标数**严格**小于最小证书成本。 -/
theorem b1_sens_card_lt_certCost_exists :
    ∃ (f : BoolFun 2) (x : Fin 2 → Bool),
      (sensSet f x).card < MathlibEnv.certCost f x :=
  ⟨andFun, fun _ => false, b1_sens_card_lt_certCost_at_and⟩

/-- **B1 的严格间隙（平均）**：存在函数使 `I(f) < E[C(f,X)]`（`f = AND₂`）。

逐点 `|sensSet| ≤ certCost` 且至少在 `x = 00` 处严格，求和后严格；再除以 `2^n`。 -/
theorem b1_avg_strict_gap : ∃ f : BoolFun 2, totalInfluence f < avgCertCost f := by
  refine ⟨andFun, ?_⟩
  unfold totalInfluence avgCertCost
  have hpos : (0 : ℚ) < (2 : ℚ) ^ 2 := by norm_num
  rw [div_lt_div_iff₀ hpos hpos]
  have hle : ∀ x ∈ (univ : Finset (Fin 2 → Bool)),
      ((sensSet andFun x).card : ℚ) ≤ ((MathlibEnv.certCost andFun x : ℕ) : ℚ) := fun x _ => by
    exact_mod_cast b1_sens_card_le_certCost andFun x
  have hlt : ∃ x ∈ (univ : Finset (Fin 2 → Bool)),
      ((sensSet andFun x).card : ℚ) < ((MathlibEnv.certCost andFun x : ℕ) : ℚ) := by
    refine ⟨fun _ => false, Finset.mem_univ _, ?_⟩
    exact_mod_cast b1_sens_card_lt_certCost_at_and
  have hsum : (∑ x : Fin 2 → Bool, ((sensSet andFun x).card : ℚ))
      < ∑ x : Fin 2 → Bool, ((MathlibEnv.certCost andFun x : ℕ) : ℚ) :=
    Finset.sum_lt_sum hle hlt
  exact mul_lt_mul_of_pos_right hsum hpos

/-! ## 5. 坐标分解：总影响度 = 各坐标影响度之和（B1 的可重放形式） -/

/-- `∑_x |sensSet f x|` 等于按坐标分别计数再求和，即 `2^n · I(f) = ∑_i 2^n · Inf_i(f)`。
这是「总影响度 = 影响度之和」的精确有限和形式（不除以 `2^n`）。 -/
theorem b1_sens_total_eq_coord_sum {n : ℕ} (f : BoolFun n) :
    (∑ x : Fin n → Bool, (sensSet f x).card) =
      ∑ i : Fin n,
        (univ.filter (fun x : Fin n → Bool => f (flipAt x i) ≠ f x)).card := by
  simp only [sensSet, Finset.card_filter]
  rw [Finset.sum_comm]

end MathlibEnv.V6

