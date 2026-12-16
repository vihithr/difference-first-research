/-
# MathlibEnv.V4.Cycle (B3 环形构造)

plan_v4 §4 B3「低阶检查可以一直通过到最后一步」的 Lean 实现。

## 对象

取 `m ≥ 1` 个环形位置 `i : Fin m`，后继 `next i = finRotate m i`（模 `m` 加一）。
每个位置有六个独立取遍 `±1` 的硬币 `a_i, b_i, u_i, v_i, w_i, r_i`（以 `Bool` 表示，
`±1` 经 `Core.signBit` 转换）。定义

* `cycS a b i = a_i + b_i + a_{i+1} - b_{i+1}`（偶数，`|·| ≤ 4`），
* `cycF ... i = sgn (s_i + 2u_i + 2v_i + 2w_i + r_i)`，
* `cycG ... i = sgn (s_i - 2u_i - 2v_i + 3w_i - 2r_i)`。

四个私有硬币 `(u_i, v_i, w_i, r_i)` 打包为类型 `Priv = Bool × Bool × Bool × Bool`。

## 已证明

* `cycle_F_sign`、`cycle_G_sign`：每个读数恒为 `±1`（分数为奇数，`sgn` 不为零）；
* `private4_table_neg4/neg2/zero/two/four`：固定 `s ∈ {-4,-2,0,2,4}` 时 16 个私有四位
  组合上的精确整数求和表 `∑F`、`∑G`、`∑F·G`（即 plan 表中均值的 16 倍）；
* `privFG_local`、`privFG_sum_cyc`：局部求和恒等式 `∑_{四位} F·G = -4·U_i·U_{i+1}`；
* `b3_cycle_full_bias`：**一般 `m` 的全乘积恒等式**
  `∑_{6m 个硬币} ∏_i F_i·G_i = (-1)^m · 2^(4m)`（等价于全体乘积平均 `(-1/4)^m`）。
  证明路线：折叠四个私有族 → 逐位置乘积因子化 → 局部恒等式 → `∏_i U_i·U_{i+1} = 1`
  → 对 `a,b` 求和；
* `b3_cycle_full_bias_m1`、`b3_cycle_full_bias_m2`：`m=1` 得 `-16`（64 个硬币），
  `m=2` 得 `256`（4096 个硬币），与 plan 的 `-1/4`、`1/16` 平均值一致；
* `prod_character_eq`、`prod_signBit_eq_one_or_neg_one`、`signedSource_full_jointMoment`：
  B1 必要方向——`SignedSource` 的全乘积矩只能是 `0` 或 `±2^n`；
* `not_signedSource_of_fullMoment`：由全乘积矩数值排除 `SignedSource` 的判据；
* `cycle_value_not_admissible`：对 `m ≥ 1`，`(-1)^m·2^(4m)` 非零且 `≠ ±2^(6m)`；
* `cycle_not_signedSource_of_moment`：若头族在 `Cube (6m)` 上的全乘积矩等于
  `(-1)^m·2^(4m)`，则 `m ≥ 1` 时它不是 `SignedSource`（把 B3 数值与 B1 判据接起来）。

所有定理只依赖 `propext / Classical.choice / Quot.sound`（已用 `#print axioms` 核对），
文件中没有 `sorry / axiom / native_decide / unsafe / implemented_by / extern`。

## PARTIAL（未证明，如实记录）

* **非空真子族乘积和为零**（plan 的 `b3_cycle_all_proper_uniform`）：未证明。
  plan 的归纳思路（固定 `U_i = a_i b_i`，每对 `(a_i,b_i)` 的剩余符号只流向相邻两处之一，
  环上非空真子集必有奇度端点，对该端点符号求和即消掉）未形式化。
* **具体头族不是 `SignedSource` 的无条件版本**：需要把六个函数族的自然硬币空间
  `(Fin m → Bool)^6`（即 `b3_cycle_full_bias` 的求和域）按标准分块双射重编码为
  `Core.Cube (6*m)`，再把 `b3_cycle_full_bias` 的数值代入
  `cycle_not_signedSource_of_moment`。该重编码（`Fin (6*m) ≃ Fin 6 × Fin m` 加
  `Equiv.curry` 等）是常规的双射搬运，本文件未形式化，故只给出条件形式
  `cycle_not_signedSource_of_moment`。
* plan 中 `m=2`、`m=3` 的「每个输出画面的原像数 240/272、4032/4160」与「文件大小」
  等纯枚举计数未在此文件形式化（本文件聚焦均值/矩的证明）。
-/
import MathlibEnv.V4.Core

open Finset
open scoped BigOperators

namespace MathlibEnv.V4

/-! ## 1. 环形位置与六族硬币 -/

/-- 四个私有硬币的打包类型：`(u, v, w, r)`。 -/
abbrev Priv : Type := Bool × Bool × Bool × Bool

/-- 环上的后继：`i ↦ i + 1`（模 `m`）。 -/
def cycNext (m : ℕ) : Fin m → Fin m := finRotate m

/-- 位置 `i` 的公共分数 `s_i = a_i + b_i + a_{i+1} - b_{i+1}`。 -/
def cycS {m : ℕ} (a b : Fin m → Bool) (i : Fin m) : ℤ :=
  signBit (a i) + signBit (b i) + signBit (a (cycNext m i)) - signBit (b (cycNext m i))

/-- `U_i = a_i · b_i`。 -/
def cycU {m : ℕ} (a b : Fin m → Bool) (i : Fin m) : ℤ :=
  signBit (a i) * signBit (b i)

/-- `F` 的分数（公共部分 `s` 加私有部分）。 -/
def privScoreF (s : ℤ) (q : Priv) : ℤ :=
  s + 2 * signBit q.1 + 2 * signBit q.2.1 + 2 * signBit q.2.2.1 + signBit q.2.2.2

/-- `G` 的分数。 -/
def privScoreG (s : ℤ) (q : Priv) : ℤ :=
  s - 2 * signBit q.1 - 2 * signBit q.2.1 + 3 * signBit q.2.2.1 - 2 * signBit q.2.2.2

/-- 位置读数 `F(s, u, v, w, r) = sgn (s + 2u + 2v + 2w + r)`。 -/
def privF (s : ℤ) (q : Priv) : ℤ := sgn (privScoreF s q)

/-- 位置读数 `G(s, u, v, w, r) = sgn (s - 2u - 2v + 3w - 2r)`。 -/
def privG (s : ℤ) (q : Priv) : ℤ := sgn (privScoreG s q)

/-- 位置的 `F·G` 乘积。 -/
def privFG (s : ℤ) (q : Priv) : ℤ := privF s q * privG s q

/-- 环上的读数 `F_i`（六族硬币版本）。 -/
def cycF {m : ℕ} (a b u v w r : Fin m → Bool) (i : Fin m) : ℤ :=
  privF (cycS a b i) (u i, v i, w i, r i)

/-- 环上的读数 `G_i`（六族硬币版本）。 -/
def cycG {m : ℕ} (a b u v w r : Fin m → Bool) (i : Fin m) : ℤ :=
  privG (cycS a b i) (u i, v i, w i, r i)

/-- 环上的读数 `F_i`（私有硬币打包为单族版本）。 -/
def cycFp {m : ℕ} (a b : Fin m → Bool) (p : Fin m → Priv) (i : Fin m) : ℤ :=
  privF (cycS a b i) (p i)

/-- 环上的读数 `G_i`（私有硬币打包为单族版本）。 -/
def cycGp {m : ℕ} (a b : Fin m → Bool) (p : Fin m → Priv) (i : Fin m) : ℤ :=
  privG (cycS a b i) (p i)

/-! ## 2. 符号与奇偶性引理 -/

/-- 非零整数的 `sgn` 只能是 `±1`。 -/
theorem sgn_eq_one_or_neg_one {z : ℤ} (hz : z ≠ 0) : sgn z = 1 ∨ sgn z = -1 := by
  unfold sgn
  split_ifs with h1 h2
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exfalso
    omega

/-- `signBit b = ±1` 都是奇数。 -/
theorem odd_signBit (b : Bool) : Odd (signBit b) := by
  cases b
  · exact odd_one
  · exact odd_neg_one

/-- 奇数非零。 -/
theorem odd_ne_zero {z : ℤ} (h : Odd z) : z ≠ 0 := by
  obtain ⟨k, hk⟩ := h
  omega

/-- 公共分数 `s_i` 是偶数。 -/
theorem even_cycS {m : ℕ} (a b : Fin m → Bool) (i : Fin m) : Even (cycS a b i) := by
  have h1 : Even (signBit (a i) + signBit (b i)) :=
    (odd_signBit (a i)).add_odd (odd_signBit (b i))
  have h2 : Even (signBit (a (cycNext m i)) - signBit (b (cycNext m i))) :=
    (odd_signBit (a (cycNext m i))).sub_odd (odd_signBit (b (cycNext m i)))
  change Even (signBit (a i) + signBit (b i) + signBit (a (cycNext m i))
      - signBit (b (cycNext m i)))
  rw [show signBit (a i) + signBit (b i) + signBit (a (cycNext m i))
        - signBit (b (cycNext m i))
      = (signBit (a i) + signBit (b i))
        + (signBit (a (cycNext m i)) - signBit (b (cycNext m i))) by ring]
  exact Int.even_add.mpr (iff_of_true h1 h2)

/-- `F` 的分数恒为奇数。 -/
theorem odd_privScoreF {s : ℤ} (hs : Even s) (q : Priv) : Odd (privScoreF s q) := by
  have hδ : Odd (signBit q.2.2.2) := odd_signBit _
  have hE : Even (s + (2 * signBit q.1 + 2 * signBit q.2.1 + 2 * signBit q.2.2.1)) := by
    rw [show 2 * signBit q.1 + 2 * signBit q.2.1 + 2 * signBit q.2.2.1
          = 2 * (signBit q.1 + signBit q.2.1 + signBit q.2.2.1) by ring]
    exact Int.even_add.mpr (iff_of_true hs (even_two_mul _))
  rw [privScoreF,
    show s + 2 * signBit q.1 + 2 * signBit q.2.1 + 2 * signBit q.2.2.1 + signBit q.2.2.2
        = (s + (2 * signBit q.1 + 2 * signBit q.2.1 + 2 * signBit q.2.2.1))
            + signBit q.2.2.2 by ring]
  exact hE.add_odd hδ

/-- `G` 的分数恒为奇数。 -/
theorem odd_privScoreG {s : ℤ} (hs : Even s) (q : Priv) : Odd (privScoreG s q) := by
  have h3 : Odd (3 * signBit q.2.2.1) := by
    rw [show 3 * signBit q.2.2.1 = 2 * signBit q.2.2.1 + signBit q.2.2.1 by ring]
    exact (even_two_mul _).add_odd (odd_signBit _)
  have hE : Even (s + (-2 * signBit q.1 - 2 * signBit q.2.1 - 2 * signBit q.2.2.2)) := by
    rw [show -2 * signBit q.1 - 2 * signBit q.2.1 - 2 * signBit q.2.2.2
          = 2 * ((-1) * signBit q.1 - signBit q.2.1 - signBit q.2.2.2) by ring]
    exact Int.even_add.mpr (iff_of_true hs (even_two_mul _))
  rw [privScoreG,
    show s - 2 * signBit q.1 - 2 * signBit q.2.1 + 3 * signBit q.2.2.1 - 2 * signBit q.2.2.2
        = (s + (-2 * signBit q.1 - 2 * signBit q.2.1 - 2 * signBit q.2.2.2))
            + 3 * signBit q.2.2.1 by ring]
  exact hE.add_odd h3

/-- 读数 `F_i` 恒为 `±1`。 -/
theorem cycle_F_sign {m : ℕ} (a b u v w r : Fin m → Bool) (i : Fin m) :
    cycF a b u v w r i = 1 ∨ cycF a b u v w r i = -1 := by
  unfold cycF privF
  exact sgn_eq_one_or_neg_one
    (odd_ne_zero (odd_privScoreF (even_cycS a b i) (u i, v i, w i, r i)))

/-- 读数 `G_i` 恒为 `±1`。 -/
theorem cycle_G_sign {m : ℕ} (a b u v w r : Fin m → Bool) (i : Fin m) :
    cycG a b u v w r i = 1 ∨ cycG a b u v w r i = -1 := by
  unfold cycG privG
  exact sgn_eq_one_or_neg_one
    (odd_ne_zero (odd_privScoreG (even_cycS a b i) (u i, v i, w i, r i)))

/-! ## 3. 四个私有位的精确求和表

固定公共分数 `s`，对 16 个私有四位组合 `(u,v,w,r) ∈ {±1}^4` 求和。
下表是 plan_v4 §4 B3 表中均值的 16 倍（整数形式）：
`∑ F = 3s`，而 `∑ G` 与 `∑ F·G` 的取值见 `private4_table_*`。 -/

/-- 固定 `s` 时 `F` 在 16 个私有四位组合上的和。 -/
def privFsum (s : ℤ) : ℤ := ∑ q : Priv, privF s q

/-- 固定 `s` 时 `G` 的和。 -/
def privGsum (s : ℤ) : ℤ := ∑ q : Priv, privG s q

/-- 固定 `s` 时 `F·G` 的和。 -/
def privFGsum (s : ℤ) : ℤ := ∑ q : Priv, privFG s q

theorem private4_table_neg4 :
    privFsum (-4) = -12 ∧ privGsum (-4) = -8 ∧ privFGsum (-4) = 4 :=
  ⟨by decide, by decide, by decide⟩

theorem private4_table_neg2 :
    privFsum (-2) = -6 ∧ privGsum (-2) = -6 ∧ privFGsum (-2) = -4 :=
  ⟨by decide, by decide, by decide⟩

theorem private4_table_zero :
    privFsum 0 = 0 ∧ privGsum 0 = 0 ∧ privFGsum 0 = 4 :=
  ⟨by decide, by decide, by decide⟩

theorem private4_table_two :
    privFsum 2 = 6 ∧ privGsum 2 = 6 ∧ privFGsum 2 = -4 :=
  ⟨by decide, by decide, by decide⟩

theorem private4_table_four :
    privFsum 4 = 12 ∧ privGsum 4 = 8 ∧ privFGsum 4 = 4 :=
  ⟨by decide, by decide, by decide⟩

/-! ## 4. 局部求和恒等式：`∑_{priv} F·G = -4 · U_i · U_{i+1}` -/

/-- 由四个环绕符号给出的公共分数。 -/
def sOf (a b a' b' : Bool) : ℤ := signBit a + signBit b + signBit a' - signBit b'

/-- 16 个 `(a_i, b_i, a_{i+1}, b_{i+1})` 组合上逐一验证的局部恒等式：
固定外围四符号后，`F·G` 在 16 个私有四位组合上的和等于 `-4 U_i U_{i+1}`。 -/
theorem privFG_local (a b a' b' : Bool) :
    (∑ q : Priv, privFG (sOf a b a' b') q)
      = -4 * (signBit a * signBit b) * (signBit a' * signBit b') := by
  cases a <;> cases b <;> cases a' <;> cases b' <;> decide

/-- 局部恒等式的环上形式。 -/
theorem privFG_sum_cyc {m : ℕ} (a b : Fin m → Bool) (i : Fin m) :
    (∑ q : Priv, privFG (cycS a b i) q)
      = -4 * (cycU a b i * cycU a b (cycNext m i)) := by
  rw [show cycS a b i = sOf (a i) (b i) (a (cycNext m i)) (b (cycNext m i)) from rfl]
  rw [privFG_local (a i) (b i) (a (cycNext m i)) (b (cycNext m i))]
  unfold cycU
  ring

/-! ## 5. 结构引理：函数族与打包族的等价、求和折叠、乘积因子化 -/

/-- 打包私有硬币的函数空间与四个独立 `Bool` 函数族的积之间的标准等价。 -/
def privEquiv (ι : Type*) :
    (ι → Priv) ≃ ((ι → Bool) × (ι → Bool) × (ι → Bool) × (ι → Bool)) :=
  (Equiv.arrowProdEquivProdArrow ι (fun _ => Bool) (fun _ => Bool × Bool × Bool)).trans
    (Equiv.prodCongr (Equiv.refl (ι → Bool))
      ((Equiv.arrowProdEquivProdArrow ι (fun _ => Bool) (fun _ => Bool × Bool)).trans
        (Equiv.prodCongr (Equiv.refl (ι → Bool))
          (Equiv.arrowProdEquivProdArrow ι (fun _ => Bool) (fun _ => Bool)))))

/-- 把四个独立函数族上的嵌套求和折叠为打包函数空间上的单一求和。 -/
theorem sum_four_family {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → Bool) → (ι → Bool) → (ι → Bool) → (ι → Bool) → ℤ) :
    (∑ u : ι → Bool, ∑ v : ι → Bool, ∑ w : ι → Bool, ∑ r : ι → Bool, F u v w r)
      = ∑ p : ι → Priv,
          F (fun i => (p i).1) (fun i => (p i).2.1) (fun i => (p i).2.2.1)
            (fun i => (p i).2.2.2) := by
  have hfold : (∑ u : ι → Bool, ∑ v : ι → Bool, ∑ w : ι → Bool, ∑ r : ι → Bool, F u v w r)
      = ∑ t : (ι → Bool) × (ι → Bool) × (ι → Bool) × (ι → Bool),
          F t.1 t.2.1 t.2.2.1 t.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  rw [hfold]
  rw [← Equiv.sum_comp (privEquiv ι)
    (fun t : (ι → Bool) × (ι → Bool) × (ι → Bool) × (ι → Bool) =>
      F t.1 t.2.1 t.2.2.1 t.2.2.2)]
  rfl

/-- 乘积因子化：`ι → κ` 上的求和把逐位置因子拆成乘积。 -/
theorem sum_pi_factor {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (g : ι → κ → ℤ) :
    (∑ p : ι → κ, ∏ i, g i (p i)) = ∏ i, ∑ q : κ, g i q := by
  have h := Finset.sum_prod_piFinset (s := (Finset.univ : Finset κ)) g
  simpa using h

/-! ## 6. 全乘积偏差：`∑ ∏ F_i G_i = (-1)^m · 2^{4m}` -/

/-- 与环无关的幂次算术：`(2^m) * (2^m * (-4)^m) = (-1)^m * 2^{4m}`。 -/
theorem two_pow_mul_neg_four_pow (m : ℕ) :
    (2 : ℤ) ^ m * ((2 : ℤ) ^ m * (-4) ^ m) = (-1) ^ m * 2 ^ (4 * m) := by
  have h4 : (-4 : ℤ) = (-1) * 2 ^ 2 := by norm_num
  calc (2 : ℤ) ^ m * ((2 : ℤ) ^ m * (-4) ^ m)
      = (2 : ℤ) ^ m * ((2 : ℤ) ^ m * ((-1) ^ m * 2 ^ (2 * m))) := by
        rw [h4, mul_pow, ← pow_mul]
    _ = (-1) ^ m * ((2 : ℤ) ^ m * (2 : ℤ) ^ m * 2 ^ (2 * m)) := by ring
    _ = (-1) ^ m * 2 ^ (4 * m) := by
        rw [← pow_add, ← pow_add]
        have hexp : m + m + 2 * m = 4 * m := by ring
        rw [hexp]

/-- **B3 全乘积偏差。** 在所有 `6m` 个硬币上，`∏_i F_i·G_i` 的和为 `(-1)^m · 2^{4m}`，
即全体乘积平均为 `(-1/4)^m`。 -/
theorem b3_cycle_full_bias (m : ℕ) :
    (∑ a : Fin m → Bool, ∑ b : Fin m → Bool, ∑ u : Fin m → Bool, ∑ v : Fin m → Bool,
        ∑ w : Fin m → Bool, ∑ r : Fin m → Bool,
        ∏ i : Fin m, cycF a b u v w r i * cycG a b u v w r i)
      = (-1) ^ m * 2 ^ (4 * m) := by
  classical
  -- (i) 把四个私有函数族的嵌套求和折叠为打包函数空间上的单一求和
  have hfold : ∀ a b : Fin m → Bool,
      (∑ u : Fin m → Bool, ∑ v : Fin m → Bool, ∑ w : Fin m → Bool, ∑ r : Fin m → Bool,
        ∏ i : Fin m, cycF a b u v w r i * cycG a b u v w r i)
      = ∑ p : Fin m → Priv,
          ∏ i : Fin m, privF (cycS a b i) (p i) * privG (cycS a b i) (p i) := by
    intro a b
    exact sum_four_family (ι := Fin m)
      (F := fun u v w r => ∏ i : Fin m, cycF a b u v w r i * cycG a b u v w r i)
  simp only [hfold]
  -- (ii) 逐位置乘积因子化
  have hfactor : ∀ a b : Fin m → Bool,
      (∑ p : Fin m → Priv, ∏ i : Fin m,
          privF (cycS a b i) (p i) * privG (cycS a b i) (p i))
        = ∏ i : Fin m, ∑ q : Priv, privFG (cycS a b i) q := by
    intro a b
    exact sum_pi_factor (g := fun i q => privFG (cycS a b i) q)
  simp only [hfactor]
  -- (iii) 局部恒等式：每个位置贡献 `-4 U_i U_{i+1}`
  have hlocal : ∀ a b : Fin m → Bool,
      (∏ i : Fin m, ∑ q : Priv, privFG (cycS a b i) q)
        = ∏ i : Fin m, (-4 * (cycU a b i * cycU a b (cycNext m i))) := by
    intro a b
    exact Finset.prod_congr rfl fun i _ => privFG_sum_cyc a b i
  simp only [hlocal]
  -- (iv) 乘积化简为常数 `(-4)^m`
  have hprod : ∀ a b : Fin m → Bool,
      (∏ i : Fin m, (-4 * (cycU a b i * cycU a b (cycNext m i)))) = (-4) ^ m := by
    intro a b
    have hnext : (∏ i : Fin m, cycU a b (cycNext m i)) = ∏ i : Fin m, cycU a b i := by
      simp only [cycNext]
      exact Equiv.prod_comp (finRotate m) (cycU a b)
    have hsq : (∏ i : Fin m, cycU a b i) * (∏ i : Fin m, cycU a b i) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ => ?_
      unfold cycU
      rw [show signBit (a i) * signBit (b i) * (signBit (a i) * signBit (b i))
            = (signBit (a i) * signBit (a i)) * (signBit (b i) * signBit (b i)) by ring,
        signBit_mul_self, signBit_mul_self, mul_one]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_mul_distrib, hnext, hsq, mul_one]
  simp only [hprod]
  -- (v) 对 `a, b` 求和，得到 `2^m · (2^m · (-4)^m)`
  have hcard : Fintype.card (Fin m → Bool) = 2 ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow]
  exact two_pow_mul_neg_four_pow m

/-! ## 7. B1 必要方向：`SignedSource` 的全乘积矩只能是 `0` 或 `±2^n` -/

/-- 特征的乘积等于支撑（模 2）之和的特征。 -/
theorem prod_chi_eq_chi_sum {n : ℕ} {ι : Type*} (s : Finset ι) (c : ι → Fin n → ZMod 2)
    (x : Cube n) :
    (∏ j ∈ s, chi (c j) x) = chi (∑ j ∈ s, c j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, chi_mul, Finset.sum_insert ha]

/-- 一族集合特征之积等于其对称差支撑的特征。 -/
theorem prod_character_eq {n m : ℕ} (S : Fin m → Finset (Fin n)) (x : Cube n) :
    (∏ j : Fin m, character (S j) x) = chi (∑ j : Fin m, suppZ (S j)) x := by
  simpa [character] using prod_chi_eq_chi_sum (Finset.univ) (fun j => suppZ (S j)) x

/-- 任意多个 `±1` 的乘积是 `1` 或 `-1`。 -/
theorem prod_signBit_eq_one_or_neg_one {ι : Type*} (s : Finset ι) (flip : ι → Bool) :
    (∏ j ∈ s, signBit (flip j)) = 1 ∨ (∏ j ∈ s, signBit (flip j)) = -1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      rcases ih with h | h <;> rcases signBit_eq_one_or_neg_one (flip a) with h2 | h2
      · rw [h, h2]; left; norm_num
      · rw [h, h2]; right; norm_num
      · rw [h, h2]; right; norm_num
      · rw [h, h2]; left; norm_num

/-- **B1 必要方向。** 若一族读数来自公共符号来源（`SignedSource`），则其全乘积矩
（所有读数的乘积对全立方体求和）只能是 `0`、`2^n` 或 `-2^n`。 -/
theorem signedSource_full_jointMoment {n m : ℕ} {g : Fin m → Cube n → ℤ}
    (h : SignedSource g) :
    JointMoment g Finset.univ = 0 ∨ JointMoment g Finset.univ = (2 : ℤ) ^ n ∨
      JointMoment g Finset.univ = -((2 : ℤ) ^ n) := by
  classical
  obtain ⟨e, S, flip, -, -, hg⟩ := h
  -- 全乘积逐点化简为「常数 × 一个特征」
  have hprod : ∀ z : Cube n, (∏ j : Fin m, g j z)
      = (∏ j : Fin m, signBit (flip j)) * chi (∑ j : Fin m, suppZ (S j)) (e z) := by
    intro z
    simp only [hg]
    rw [Finset.prod_mul_distrib, prod_character_eq]
  unfold JointMoment
  rw [Finset.sum_congr rfl fun z _ => hprod z, ← Finset.mul_sum,
    Equiv.sum_comp e (fun x => chi (∑ j : Fin m, suppZ (S j)) x), sum_chi]
  rcases prod_signBit_eq_one_or_neg_one Finset.univ flip with hC | hC
  · by_cases hc : (∑ j : Fin m, suppZ (S j)) = 0
    · rw [ite_eq_left hc, hC]; right; left; ring
    · rw [ite_eq_right hc, hC]; left; ring
  · by_cases hc : (∑ j : Fin m, suppZ (S j)) = 0
    · rw [ite_eq_left hc, hC]; right; right; ring
    · rw [ite_eq_right hc, hC]; left; ring

/-- 由全乘积矩的数值排除 `SignedSource` 的判据。 -/
theorem not_signedSource_of_fullMoment {n m : ℕ} {g : Fin m → Cube n → ℤ}
    (h0 : JointMoment g Finset.univ ≠ 0)
    (hpos : JointMoment g Finset.univ ≠ (2 : ℤ) ^ n)
    (hneg : JointMoment g Finset.univ ≠ -((2 : ℤ) ^ n)) :
    ¬ SignedSource g := by
  intro h
  rcases signedSource_full_jointMoment h with h' | h' | h'
  · exact h0 h'
  · exact hpos h'
  · exact hneg h'

/-! ## 8. 全乘积值的算术常距离（用于 `m ≥ 1` 的排除） -/

/-- `(-1)^m · 2^{4m}` 的绝对值是 `2^{4m}`。 -/
theorem abs_cycle_value (m : ℕ) :
    |((-1) ^ m * 2 ^ (4 * m) : ℤ)| = 2 ^ (4 * m) := by
  rw [abs_mul, abs_pow, abs_pow]
  have h1 : |(-1 : ℤ)| = 1 := by norm_num
  have h2 : |(2 : ℤ)| = 2 := by norm_num
  rw [h1, h2]
  simp

/-- 对 `m ≥ 1`，`(-1)^m · 2^{4m}` 既不为零也不同于 `±2^{6m}`。 -/
theorem cycle_value_not_admissible (m : ℕ) (hm : 0 < m) :
    ((-1) ^ m * 2 ^ (4 * m) : ℤ) ≠ 0 ∧
      ((-1) ^ m * 2 ^ (4 * m) : ℤ) ≠ 2 ^ (6 * m) ∧
      ((-1) ^ m * 2 ^ (4 * m) : ℤ) ≠ -(2 ^ (6 * m)) := by
  have hlt : (2 : ℤ) ^ (4 * m) < 2 ^ (6 * m) := by
    refine pow_lt_pow_right₀ (by norm_num) ?_
    omega
  have h4 : (2 : ℤ) ^ (4 * m) ≠ 2 ^ (6 * m) := ne_of_lt hlt
  have h40 : ((-1) ^ m * 2 ^ (4 * m) : ℤ) ≠ 0 := by
    apply mul_ne_zero
    · exact pow_ne_zero _ (by norm_num)
    · exact pow_ne_zero _ (by norm_num)
  refine ⟨h40, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun z : ℤ => |z|) h
    rw [abs_cycle_value, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ (6 * m))] at h1
    exact h4 h1
  · intro h
    have h1 := congrArg (fun z : ℤ => |z|) h
    rw [abs_cycle_value, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ (6 * m))] at h1
    exact h4 h1

/-! ## 9. 有限情形：m = 1、m = 2 的全乘积值 -/

/-- m = 1：64 个硬币，全乘积和 -16（平均 -1/4）。 -/
theorem b3_cycle_full_bias_m1 :
    (∑ a : Fin 1 → Bool, ∑ b : Fin 1 → Bool, ∑ u : Fin 1 → Bool, ∑ v : Fin 1 → Bool,
        ∑ w : Fin 1 → Bool, ∑ r : Fin 1 → Bool,
        ∏ i : Fin 1, cycF a b u v w r i * cycG a b u v w r i) = -16 := by
  simpa using b3_cycle_full_bias 1

/-- m = 2：4096 个硬币，全乘积和 256（平均 1/16）。 -/
theorem b3_cycle_full_bias_m2 :
    (∑ a : Fin 2 → Bool, ∑ b : Fin 2 → Bool, ∑ u : Fin 2 → Bool, ∑ v : Fin 2 → Bool,
        ∑ w : Fin 2 → Bool, ∑ r : Fin 2 → Bool,
        ∏ i : Fin 2, cycF a b u v w r i * cycG a b u v w r i) = 256 := by
  simpa using b3_cycle_full_bias 2

/-- 若头族的全乘积矩（在 2m 个读数头、6m 个坐标的立方体上）恰为 (-1)^m·2^{4m}，
则对 m ≥ 1 它不是 SignedSource。

3_cycle_full_bias 已在六个函数族的自然硬币空间上证明了该矩值；本定理表明，
把该硬币空间按标准分块双射重编码到 Cube (6*m) 之后即可排除 SignedSource。
这个重编码本身在本文件中**未形式化**（见文件末尾 PARTIAL 说明）。 -/
theorem cycle_not_signedSource_of_moment {m : ℕ} (hm : 0 < m)
    {G : Fin (2 * m) → Cube (6 * m) → ℤ}
    (hmoment : JointMoment G Finset.univ = (-1) ^ m * 2 ^ (4 * m)) :
    ¬ SignedSource G := by
  refine not_signedSource_of_fullMoment ?_ ?_ ?_
  · rw [hmoment]
    exact (cycle_value_not_admissible m hm).1
  · rw [hmoment]
    exact (cycle_value_not_admissible m hm).2.1
  · rw [hmoment]
    exact (cycle_value_not_admissible m hm).2.2

end MathlibEnv.V4

