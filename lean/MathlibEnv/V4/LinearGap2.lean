/-
# MathlibEnv.V4.LinearGap2

D2 必做 **3-bit 验毒单测**（plan_v4/13 §二.3）的工程底座与**已证部分**。
本次为集成冻结窗口产物：依赖仅 `MathlibEnv.V4.Core` + `MathlibEnv.Common`
（`LinearGap` 在当前 `.lake` 构建中尚无 `.olean`，故未导入；其结构性结论按
同一坐标口径在下文引用，见 PARTIAL 清单）。

## 设定（与 `LinearGap.L3` 同一口径）

`S = (A,B,C) ∈ F₂³` 均匀、`U ∈ F₂` 均匀独立、`P = A ⊕ B`、
`Y = (Y₀,Y₁,Y₂) = (P, P ⊕ C, U)`，窗口半径 `r = 1`：

* 联合支撑 `L = {(s,y) | y₀ = s₀⊕s₁ ∧ y₁ = y₀⊕s₂}`（`|L| = 16`）；
* `W = {000,110}`（`|W| = 2`），`W₁ = {s : s₂ = 0}`（`|W₁| = 4`），`d = 2`，`d₁ = 1`，
  结构缺损 `= d - d₁ = 1 bit`；
* 扩大子空间 `L' = L + (W₁×{0}) = {(s,y) | y₁ = y₀⊕s₂}`（`|L'| = 32`）；
* 纤维：`V(s) = {y : (s,y) ∈ L}` 有 `2` 点，`V'(s) = {y : (s,y) ∈ L'}` 有 `4` 点；
  即 `H(Y|S) = log₂ 2 = 1 bit`，`H_{P'}(Y|S) = log₂ 4 = 2 bit`。

## 本文件状态（诚实记录）

**已证（本文件内，无 `sorry / admit / axiom / native_decide / unsafe`）：**
* `L ⊆ L'`：`memLp_of_memL3`；显式判定式与有限集定义
  `memL3`、`memLp`、`L3fin`、`Lpfin`，及成员桥 `mem_L3fin_iff`、`mem_Lpfin_iff`；
* `L3fin ⊆ Lpfin`（`L3fin_subset_Lpfin`）、`L3fin/Lpfin` 非空；
* **容量单测（`decide`）**：`|L| = 16`（`card_L3fin`）、`|L'| = 32`（`card_Lpfin`）、
  任意 `s` 的纤维 `|V(s)| = 2`（`fibre_card`）、`|V'(s)| = 4`（`fibreP_card`）
  ——即 `H(Y|S) = 1 bit`、`H_{P'}(Y|S) = 2 bit` 的计数形式已形式化；
* 实值 bit 嵌入 `bval` 的基本性质（`bval_nonneg`、`bval_lt_two`、`bval_xor`）；
* **一阶局部加性打分族** `AdditiveScore`（`a(y,s) = b_y + Σⱼ uⱼ y · [sⱼ]`，
  `[·] ∈ {0,1}` 为实值嵌入）、基 2 softmax `softmaxB`、交叉熵 `ceB`；
* softmax 的正性与归一性：`softmaxB_pos`、`softmaxB_nonneg`、`sum_softmaxB`；
* 两个参照分布 `wP`（`L` 上均匀 `1/16`）、`wPp`（`L'` 上均匀 `1/32`）已定义且非负
  （`nonneg_wP`、`nonneg_wPp`）；归一化 `∑ = 1`（`isPMF_P`、`isPMF_Pp`）与
  `S`-边缘 `1/8` 的证明仍为 PARTIAL（需 `Finset.sum_ite_mem` 的求和簿记，
  本冻结窗口内未完成；其所需的基数事实 `card_L3fin`/`card_Lpfin`/
  `fibre_card`/`fibreP_card` 均已证）。

**PARTIAL（未形式化，不得当作已证；数值结论来自外部脚本验证）：**
1. **正例**：`L₁^* = inf_{a：一阶加性} E_P[-log₂ q_a] = 2 bit`（超额 `1 bit`）。
   下界需转移引理 `CE_P(a) = CE_{P'}(a)`：
   `L' = L ⊔ (L + (e₀,0))`（因 `W₁ = W ∪ (e₀+W)`、`(W,0) ⊆ L`），故
   `E_P[a] = (1/16)Σ_L a = (1/32)Σ_{L'} a = E_{P'}[a]`，
   其中用到单坐标平衡性 `Σ_{s∈V(y)} (1-2[s₀]) = 0` 与两侧相同的 `S`-边缘 `1/8`；
   再叠 `Common.entropy_le_crossEntropy`（逐 `s` 条件化，`H_{P'}(Y|S) = 2`）。
   上界用 mask 打分 `a_M(y,s) = M·[y₀⊕y₁ = s₂]`（加性实现：
   `b_y = M·[y₀=y₁]`、`u₂ y = M·(y₀≠y₁ ? 1 : -1)`、`u₀ = u₁ = 0`），
   其 `CE = log₂(4 + 4·2^{-M}) → 2`（`M → +∞`），故 `sInf = 2`。
2. **负例 1**（3 个独立一阶 sigmoid 头）：`inf = 3 bit`（超额 `2 bit`）。
   注意：单比特下界 `CE_i ≥ H(Y_i) = 1` **不能**用「`Y_i` 的 Gibbs」直接得到
   （预测器依赖 `S`，且 `H(Y₁|S) = 0`）；正确证法是逐点
   `ln(1+e^l) ≥ ln 2 + l/2`（AMB：`1+e^l ≥ 2e^{l/2}`）加**正交性**
   `Σ_s (2Y_s-1)(α + Σⱼ wⱼ[sⱼ]) = 0`——`Y_i` 均匀且与每个单坐标不相关
   （`Y₁ = s₀⊕s₁`、`Y₂ = s₀⊕s₁⊕s₂` 均如此），常数 `1/2` 预测器恰达 `3`。
3. **负例 2**（同支撑、`P(A⊕B=1) = 3/4`）：结构缺损仍 `1 bit`（与分布无关，
   同 `LinearGap.d2_poison_structure` 口径）；联合一阶 softmax 超额降为
   `h₂(3/4) = -(3/4)log₂(3/4) - (1/4)log₂(1/4) ≈ 0.811278 < 1`
   （mask 打分 + 先验 `2^{λ[y₀=1]}`，`λ = log₂ 3` 时
   `CE → 1 + h₂(3/4)`，故超额 `< 1`）。**精确最优值未形式化**。

## 为什么必须做这两个验毒单测

D2-B 的等式 `L_r^* - H(Y|S) = log₂(|Ŵ_r|/|W|)` 依赖两个易写歪的口径：
（i）读出器必须是**联合** softmax，而非逐比特独立 sigmoid
——负例 1 显示两者下确界相差 `2 bit`；
（ii）分布必须在 `L` 上**均匀**，否则 `L_r^*` 数值改变
——负例 2 显示均匀前提不可删（超额从 `1` 降到 `h₂(3/4)`）。
本文件把支撑、纤维基数、打分族固定为可计算对象，并为上述结论留出形式化接口。
-/
import MathlibEnv.V4.Core
import MathlibEnv.Common

open Finset
open scoped BigOperators

namespace MathlibEnv.V4

/-! ## 1. 3-bit 例的显式有限对象（Bool 坐标） -/

/-- 3 位布尔向量（`S` 与 `Y` 的坐标载体）。 -/
abbrev B3 : Type := Fin 3 → Bool

/-- Bool 的实值嵌入 `false ↦ 0`、`true ↦ 1`。 -/
def bval (b : Bool) : ℝ := if b then 1 else 0

@[simp] theorem bval_false : bval false = 0 := rfl

@[simp] theorem bval_true : bval true = 1 := rfl

theorem bval_nonneg (b : Bool) : 0 ≤ bval b := by
  cases b <;> simp [bval]

theorem bval_lt_two (b : Bool) : bval b < 2 := by
  cases b <;> simp [bval]

/-- 实值嵌入下 `xor` 的加法公式：`[a⊕b] = [a] + [b] - 2[a][b]`。 -/
theorem bval_xor (a b : Bool) : bval (Bool.xor a b) = bval a + bval b - 2 * bval a * bval b := by
  cases a <;> cases b <;> norm_num [bval, Bool.xor]

/-- 联合支撑 `L`：`y₀ = s₀⊕s₁ ∧ y₁ = y₀⊕s₂`。 -/
abbrev memL3 (s y : B3) : Prop :=
  y 0 = Bool.xor (s 0) (s 1) ∧ y 1 = Bool.xor (y 0) (s 2)

/-- 扩大支撑 `L' = L + (W₁×{0})`：`y₁ = y₀⊕s₂`（`W₁ = {s₂ = 0}` 消去了 `y₀` 约束）。 -/
abbrev memLp (s y : B3) : Prop :=
  y 1 = Bool.xor (y 0) (s 2)

/-- `L` 作为有限集。 -/
abbrev L3fin : Finset (B3 × B3) := Finset.univ.filter (fun p => memL3 p.1 p.2)

/-- `L'` 作为有限集。 -/
abbrev Lpfin : Finset (B3 × B3) := Finset.univ.filter (fun p => memLp p.1 p.2)

theorem mem_L3fin_iff {p : B3 × B3} : p ∈ L3fin ↔ memL3 p.1 p.2 := by
  simp [L3fin]

theorem mem_Lpfin_iff {p : B3 × B3} : p ∈ Lpfin ↔ memLp p.1 p.2 := by
  simp [Lpfin]

/-- `L ⊆ L'`（`L'` 的约束是 `L` 约束的第二条）。 -/
theorem memLp_of_memL3 {s y : B3} (h : memL3 s y) : memLp s y := h.2

/-- `L ⊆ L'` 的有限集形式。 -/
theorem L3fin_subset_Lpfin : L3fin ⊆ Lpfin := by
  intro p hp
  rw [mem_Lpfin_iff, mem_L3fin_iff] at *
  exact memLp_of_memL3 hp

theorem L3fin_nonempty : L3fin.Nonempty := by
  refine ⟨(fun _ => false, fun _ => false), ?_⟩
  rw [mem_L3fin_iff]
  exact ⟨rfl, rfl⟩

theorem Lpfin_nonempty : Lpfin.Nonempty := L3fin_nonempty.mono L3fin_subset_Lpfin

/-! ## 2. 两个参照分布（`L`、`L'` 上的均匀分布） -/

/-- `L` 上均匀分布（权重 `1/16`）。 -/
noncomputable def wP (p : B3 × B3) : ℝ := if p ∈ L3fin then 1 / 16 else 0

/-- `L'` 上均匀分布（权重 `1/32`）。 -/
noncomputable def wPp (p : B3 × B3) : ℝ := if p ∈ Lpfin then 1 / 32 else 0

theorem nonneg_wP (p : B3 × B3) : 0 ≤ wP p := by
  unfold wP; split_ifs <;> norm_num

theorem nonneg_wPp (p : B3 × B3) : 0 ≤ wPp p := by
  unfold wPp; split_ifs <;> norm_num

/-! ## 3. 一阶局部加性打分族与基 2 softmax -/

/-- **一阶局部加性打分**：`a(y,s) = b y + Σⱼ uⱼ y · [sⱼ]`，
`sⱼ` 取 `{0,1}` 实值嵌入；系数 `b`、`uⱼ` 对每个 `y` 自由。 -/
structure AdditiveScore where
  b : B3 → ℝ
  u : Fin 3 → B3 → ℝ

/-- 打分求值。 -/
noncomputable def AdditiveScore.a (A : AdditiveScore) (y s : B3) : ℝ :=
  A.b y + A.u 0 y * bval (s 0) + A.u 1 y * bval (s 1) + A.u 2 y * bval (s 2)

/-- 基 2 softmax：`q_a(y|s) = 2^{a(y,s)} / Σ_{y'} 2^{a(y',s)}`（实指数）。 -/
noncomputable def softmaxB (A : AdditiveScore) (s y : B3) : ℝ :=
  (2 : ℝ) ^ (A.a y s) / ∑ y', (2 : ℝ) ^ (A.a y' s)

/-- 交叉熵（bit）：`CE_P(a) = ∑_p P(p)·(-log₂ q_a(p))`。 -/
noncomputable def ceB (A : AdditiveScore) (P : B3 × B3 → ℝ) : ℝ :=
  ∑ p, P p * (-Real.logb 2 (softmaxB A p.1 p.2))

theorem pow2_pos (x : ℝ) : 0 < (2 : ℝ) ^ x :=
  Real.rpow_pos_of_pos (by norm_num) x

theorem sum_pow2_pos (A : AdditiveScore) (s : B3) : 0 < ∑ y', (2 : ℝ) ^ (A.a y' s) :=
  Finset.sum_pos (fun y _ => pow2_pos (A.a y s)) Finset.univ_nonempty

/-- softmax 归一：`∑_y softmaxB A s y = 1`。 -/
theorem sum_softmaxB (A : AdditiveScore) (s : B3) : ∑ y, softmaxB A s y = 1 := by
  have hZ := (sum_pow2_pos A s).ne'
  unfold softmaxB
  rw [← Finset.sum_div]
  exact div_self hZ

/-- 每个 `softmaxB` 值严格正。 -/
theorem softmaxB_pos (A : AdditiveScore) (s y : B3) : 0 < softmaxB A s y := by
  unfold softmaxB
  exact div_pos (pow2_pos (A.a y s)) (sum_pow2_pos A s)

/-- 每个 `softmaxB` 值非负。 -/
theorem softmaxB_nonneg (A : AdditiveScore) (s y : B3) : 0 ≤ softmaxB A s y :=
  (softmaxB_pos A s y).le

/-! ## 4. 容量单测（可判定有限集上的基数） -/

/-- `|L| = 16`（`dim L = 4` 的计数形式）。 -/
theorem card_L3fin : L3fin.card = 16 := by decide

/-- `|L'| = 32`（`dim L' = 5` 的计数形式）。 -/
theorem card_Lpfin : Lpfin.card = 32 := by decide

/-- 任意 `s` 的 `Y`-纤维 `V(s)` 有 2 点（`H(Y|S) = 1 bit` 的计数形式）。 -/
theorem fibre_card (s : B3) : (Finset.univ.filter (fun y => memL3 s y)).card = 2 := by
  revert s
  decide

/-- 任意 `s` 的扩大纤维 `V'(s)` 有 4 点（`H_{P'}(Y|S) = 2 bit` 的计数形式）。 -/
theorem fibreP_card (s : B3) : (Finset.univ.filter (fun y => memLp s y)).card = 4 := by
  revert s
  decide

end MathlibEnv.V4
