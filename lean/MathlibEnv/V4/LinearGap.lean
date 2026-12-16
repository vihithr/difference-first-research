/-
# MathlibEnv.V4.LinearGap

D2（线性系统中三把尺子恰好对齐）的形式化，依据
`plan_v4/11_plan_v4_差异的生成、共同实现与认识边界.md` §6 D2 与
`plan_v4/13_v4_proof_hints_and_slim_deps.md` §二（D2-A / D2-B 拆解与 3-bit 验毒单测）。

## 记号

* `F2 n := Fin n → ZMod 2` 表示 `𝔽₂ⁿ`；
* 联合空间 `F2 n × F2 k`，线性子空间 `L ≤ 𝔽₂ⁿ × 𝔽₂ᵏ`，双投影满射；
* `Wsub L = {s | (s,0) ∈ L}`，`Vsub L = {y | (0,y) ∈ L}`；
* `Wdual L = (Wsub L)^⊥`，`Wlow L r = span{h ∈ Wdual L | wt h ≤ r}`，
  `Wr L r = approx (Wsub L) r = (Wlow L r)^⊥`（复用只读的 `Track2_LinearF2`）；
* `dDef L = dim (Wdual L)`，`drDef L r = dim (Wlow L r)`。

## 已证内容

* `d2_rank_gap`（D2-A，结构＝代数）：`|W_r| = 2^(n-d_r)`，`|W| = 2^(n-d)`，
  从而 `log₂(|W_r|/|W|) = d - d_r`（`Nat.card` 形式 + 实数对数形式）。
* `d2_coset_closure`：标签纤维 `{s | (s,y) ∈ L}` 是 `W` 的平移（`s ∈ W_y ↔ s + s₀ ∈ W`），
  对偶的输入纤维 `{y | (s,y) ∈ L}` 是 `V` 的平移；逐窗闭包与平移交换——
  `Track5b.LocReconSet (a ⊕ W) J = a ⊕ LocReconSet W J`（真实 Moore 闭包版，
  见 `locReconSet_coset`），以及 `ZMod 2` 侧的 `approxSet (a + W) r = a + approxSet W r`
  （`approxSet_coset`），并通过坐标双射 `cubeEquiv` 把线性码的逐窗闭包接到真实
  `Track5b.LocReconSet` 上（`preimage_fibre_eq_coset`）。
* `d2_local_counts_window`：`W_r` 的每个 `|J| ≤ r` 窗口投影集合与 `W` 的完全相同
  （`∃ x ∈ W_r, x|_J = a ↔ ∃ w ∈ W, w|_J = a`），这是 D2-B「局部联表一致」的
  窗口可达性一半。
* `d2_three_way`：`log₂(|W_r|/|W|) = d - d_r`（三把尺子等式的结构半边）。
* `d2_usable_rank_arith`：`|W| = 2^(n-d)`、`|W_r| = 2^(n-d_r)`、`|𝔽₂ⁿ| = 2^n`、
  `|𝔽₂ᵏ| = 2^k`；`d2_usable_rank_example`：3-bit 例中 `d = 2`、`d₁ = 1`、
  `k - d = 1`、`k - d₁ = 2`、`|V| = 2^(k-d)`。
* 3-bit 验毒单测的结构部分（`d2_poison_structure`）：
  `W = span{(1,1,0)} = {000,110}`，`W₁ = {x | x₂ = 0}`，`|W| = 2`，`|W₁| = 4`，
  `d = 2`，`d₁ = 1`，结构缺损 `log₂(|W₁|/|W|) = 1 bit`；隐藏位计数 `|V| = 2`
  （即均匀分布下 `H(Y|S) = log₂|V| = 1 bit`）。

## PARTIAL（未完成，精确缺口）

* `d2_local_counts` 的完整计数等式（每个窗口与标签的联合计数按同一倍数扩大）：
  本文件只证了窗口可达性一半 `d2_local_counts_window`；完整计数需要 `W_r` 关于 `W`
  的陪集分解与「`|W_r ∩ vanish_J| · |W| = |W ∩ vanish_J| · |W_r|`」，尚未形式化。
* `d2_three_way` 的预测半边：`L_r^* - H(Y|S) = log₂(|W_r|/|W|)` 未形式化。
  精确缺口：(i) 上述完整局部计数（用于 `P` 与 `P' = L + (W_r×{0})` 的 `S`-边缘
  及全部 `|J| ≤ r` 的 `(S_J,Y)` 联表一致）；(ii) 对任意局部加性打分的期望得分/配分
  函数在 `P` 与 `P'` 下相等（`Track5b`/`Track2` 已有逐窗语义，未接交叉熵）；
  (iii) 掩码极限 `M → +∞` 的上界（下确界非有限参数可达）。`H(Y|S)` 的熵形式
  与 `I(Y;S) = d` 的互信息形式同样未形式化（本文件只到 `|V| = 2^(k-d)` 计数）。
* 3-bit 验毒的**数值下确界**未形式化：联合一阶 Softmax 下确界 `= 2 bit`、
  三个独立一阶 sigmoid 头下确界 `= 3 bit`、非均匀 `P(A⊕B=1)=3/4` 时超额
  下确界 `= h₂(3/4) ≈ 0.811278 bit`。精确缺口：需要连续参数（`Real.exp` 参数的
  Softmax 族）上的下界（用 `P`/`P'` 联表一致 + Gibbs）与上界（掩码 `M → +∞`）；
  本文件只交付了结构部分与 `|V|`/`W`/`W₁` 的精确计数。

所有陈述为完整量词；无 `sorry / admit / axiom / native_decide / unsafe`。
-/
import MathlibEnv.V4.Core
import MathlibEnv.Track2_LinearF2

open Finset
open scoped BigOperators

namespace MathlibEnv.V4

/-! ## 1. `𝔽₂ⁿ` 与联合空间 -/

/-- `𝔽₂ⁿ`：`n` 位二进制向量（`ZMod 2` 系数）。 -/
abbrev F2 (n : ℕ) : Type := Fin n → ZMod 2

/-- `𝔽₂ⁿ` 的维数是 `n`。 -/
theorem finrank_F2 (n : ℕ) : Module.finrank (ZMod 2) (F2 n) = n := by
  rw [Module.finrank_pi, Fintype.card_fin]

/-! ## 2. D2 的基本对象 -/

/-- `W = {s | (s,0) ∈ L}`：零标签纤维。 -/
noncomputable def Wsub {n k : ℕ} (L : Submodule (ZMod 2) (F2 n × F2 k)) :
    Submodule (ZMod 2) (F2 n) :=
  L.comap (LinearMap.inl (ZMod 2) (F2 n) (F2 k))

theorem mem_Wsub {n k : ℕ} {L : Submodule (ZMod 2) (F2 n × F2 k)} {s : F2 n} :
    s ∈ Wsub L ↔ (s, 0) ∈ L := Iff.rfl

/-- `V = {y | (0,y) ∈ L}`：输入零纤维（即投影 `L → S` 的核）。 -/
noncomputable def Vsub {n k : ℕ} (L : Submodule (ZMod 2) (F2 n × F2 k)) :
    Submodule (ZMod 2) (F2 k) :=
  L.comap (LinearMap.inr (ZMod 2) (F2 n) (F2 k))

theorem mem_Vsub {n k : ℕ} {L : Submodule (ZMod 2) (F2 n × F2 k)} {y : F2 k} :
    y ∈ Vsub L ↔ (0, y) ∈ L := Iff.rfl

/-- `W^⊥`。 -/
noncomputable def Wdual {n k : ℕ} (L : Submodule (ZMod 2) (F2 n × F2 k)) :
    Submodule (ZMod 2) (F2 n) :=
  Track2.dual (Wsub L)

/-- `span{h ∈ W^⊥ | wt h ≤ r}`。 -/
noncomputable def Wlow {n k : ℕ} (L : Submodule (ZMod 2) (F2 n × F2 k)) (r : ℕ) :
    Submodule (ZMod 2) (F2 n) :=
  Track2.lowWeight (Wsub L) r

/-- 逐窗重构闭包 `W_r = (span of low-weight dual words)^⊥`。 -/
noncomputable def Wr {n k : ℕ} (L : Submodule (ZMod 2) (F2 n × F2 k)) (r : ℕ) :
    Submodule (ZMod 2) (F2 n) :=
  Track2.approx (Wsub L) r

/-- `d = dim W^⊥`。 -/
noncomputable def dDef {n k : ℕ} (L : Submodule (ZMod 2) (F2 n × F2 k)) : ℕ :=
  Module.finrank (ZMod 2) (Wdual L)

/-- `d_r = dim span{h ∈ W^⊥ | wt h ≤ r}`。 -/
noncomputable def drDef {n k : ℕ} (L : Submodule (ZMod 2) (F2 n × F2 k)) (r : ℕ) : ℕ :=
  Module.finrank (ZMod 2) (Wlow L r)

/-! 有限子空间上的 `Fintype` 实例（`ZMod 2` 系数、环境有限类型时子空间自动有限）。 -/

noncomputable instance instFintypeWsub {n k : ℕ} (L : Submodule (ZMod 2) (F2 n × F2 k)) :
    Fintype (Wsub L) :=
  Fintype.ofInjective (Subtype.val) Subtype.val_injective

noncomputable instance instFintypeVsub {n k : ℕ} (L : Submodule (ZMod 2) (F2 n × F2 k)) :
    Fintype (Vsub L) :=
  Fintype.ofInjective (Subtype.val) Subtype.val_injective

noncomputable instance instFintypeWr {n k : ℕ} (L : Submodule (ZMod 2) (F2 n × F2 k)) (r : ℕ) :
    Fintype (Wr L r) :=
  Fintype.ofInjective (Subtype.val) Subtype.val_injective

noncomputable instance instFintypeWdual {n k : ℕ} (L : Submodule (ZMod 2) (F2 n × F2 k)) :
    Fintype (Wdual L) :=
  Fintype.ofInjective (Subtype.val) Subtype.val_injective

noncomputable instance instFintypeWlow {n k : ℕ} (L : Submodule (ZMod 2) (F2 n × F2 k)) (r : ℕ) :
    Fintype (Wlow L r) :=
  Fintype.ofInjective (Subtype.val) Subtype.val_injective

/-- `W_r` 的逐窗口语义（`Track2` 的桥定理 `t23_approx_local`）。 -/
theorem mem_Wr_iff {n k : ℕ} (L : Submodule (ZMod 2) (F2 n × F2 k)) (r : ℕ) (x : F2 n) :
    x ∈ Wr L r ↔ ∀ S : Finset (Fin n), S.card ≤ r → ∃ y ∈ Wsub L, ∀ i ∈ S, y i = x i :=
  Track2.t23_approx_local (Wsub L) r x

/-- `W_r = W` 当且仅当低重对偶生成整个对偶（`Track2` 的 `t23_approx_eq_self_iff`）。 -/
theorem d2_Wr_eq_W_iff {n k : ℕ} (L : Submodule (ZMod 2) (F2 n × F2 k)) (r : ℕ) :
    Wr L r = Wsub L ↔ Wdual L = Wlow L r :=
  Track2.t23_approx_eq_self_iff (Wsub L) r

/-! ## 3. D2-A：秩与基数的结构恒等式 -/

theorem finrank_Wsub_le (L : Submodule (ZMod 2) (F2 n × F2 k)) :
    Module.finrank (ZMod 2) (Wsub L) ≤ n := by
  have h := Submodule.finrank_le (Wsub L)
  rwa [finrank_F2] at h

theorem finrank_Wdual_eq (L : Submodule (ZMod 2) (F2 n × F2 k)) :
    Module.finrank (ZMod 2) (Wdual L) = n - Module.finrank (ZMod 2) (Wsub L) := by
  have h := LinearMap.BilinForm.finrank_orthogonal (B := Track2.dotB n)
    (Track2.dotB_nondegenerate n) (Wsub L)
  rw [finrank_F2] at h
  exact h

theorem finrank_Wr_eq (L : Submodule (ZMod 2) (F2 n × F2 k)) (r : ℕ) :
    Module.finrank (ZMod 2) (Wr L r) = n - drDef L r := by
  have h := LinearMap.BilinForm.finrank_orthogonal (B := Track2.dotB n)
    (Track2.dotB_nondegenerate n) (Wlow L r)
  rw [finrank_F2] at h
  exact h

theorem dDef_le_n (L : Submodule (ZMod 2) (F2 n × F2 k)) : dDef L ≤ n := by
  have h := finrank_Wdual_eq L
  have h2 := finrank_Wsub_le L
  unfold dDef
  omega

theorem Wlow_le_Wdual (L : Submodule (ZMod 2) (F2 n × F2 k)) (r : ℕ) :
    Wlow L r ≤ Wdual L := by
  unfold Wlow Wdual
  refine Submodule.span_le.mpr ?_
  rintro c ⟨hc, -⟩
  exact hc

theorem drDef_le_dDef (L : Submodule (ZMod 2) (F2 n × F2 k)) (r : ℕ) :
    drDef L r ≤ dDef L :=
  Submodule.finrank_mono (Wlow_le_Wdual L r)

theorem drDef_le_n (L : Submodule (ZMod 2) (F2 n × F2 k)) (r : ℕ) : drDef L r ≤ n :=
  le_trans (drDef_le_dDef L r) (dDef_le_n L)

theorem finrank_Wsub_eq (L : Submodule (ZMod 2) (F2 n × F2 k)) :
    Module.finrank (ZMod 2) (Wsub L) = n - dDef L := by
  have h := finrank_Wdual_eq L
  have h2 := finrank_Wsub_le L
  rw [show dDef L = n - Module.finrank (ZMod 2) (Wsub L) from h, Nat.sub_sub_self h2]

/-- `log₂ (2^k) = k`。 -/
theorem logb_two_pow (k : ℕ) : Real.logb 2 ((2 : ℝ) ^ k) = (k : ℝ) := by
  rw [Real.logb_pow]
  have h : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  rw [h, mul_one]

/-- `Nat.card (ZMod 2) = 2`。 -/
theorem natCard_zmod2 : Nat.card (ZMod 2) = 2 := by
  rw [Nat.card_eq_fintype_card, ZMod.card]

/-- `|W| = 2^(n-d)`。 -/
theorem card_Wsub (L : Submodule (ZMod 2) (F2 n × F2 k)) :
    Nat.card ↥(Wsub L) = 2 ^ (n - dDef L) := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_Wsub_eq, natCard_zmod2]

/-- `|W_r| = 2^(n-d_r)`。 -/
theorem card_Wr (L : Submodule (ZMod 2) (F2 n × F2 k)) (r : ℕ) :
    Nat.card ↥(Wr L r) = 2 ^ (n - drDef L r) := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_Wr_eq, natCard_zmod2]

/-- 基数的比恰好是 `2^(d-d_r)`。 -/
theorem card_ratio_Wr_W (L : Submodule (ZMod 2) (F2 n × F2 k)) (r : ℕ) :
    (Nat.card ↥(Wr L r) : ℝ) / (Nat.card ↥(Wsub L) : ℝ)
      = (2 : ℝ) ^ (dDef L - drDef L r) := by
  have hdr : drDef L r ≤ dDef L := drDef_le_dDef L r
  have hd : dDef L ≤ n := dDef_le_n L
  rw [card_Wr, card_Wsub, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  have h1 : n - drDef L r = (n - dDef L) + (dDef L - drDef L r) := by omega
  rw [h1, pow_add]
  field_simp

/-- **D2-A（结构＝代数）**：`|W_r| = 2^(n-d_r)`，`|W| = 2^(n-d)`，
且 `log₂(|W_r|/|W|) = d - d_r`。 -/
theorem d2_rank_gap (L : Submodule (ZMod 2) (F2 n × F2 k)) (r : ℕ) :
    Nat.card ↥(Wr L r) = 2 ^ (n - drDef L r) ∧
      Nat.card ↥(Wsub L) = 2 ^ (n - dDef L) ∧
      ((Nat.card ↥(Wr L r) : ℝ) / (Nat.card ↥(Wsub L) : ℝ)
        = (2 : ℝ) ^ (dDef L - drDef L r)) ∧
      (Real.logb 2 ((Nat.card ↥(Wr L r) : ℝ) / (Nat.card ↥(Wsub L) : ℝ))
        = (dDef L : ℝ) - (drDef L r : ℝ)) := by
  have h1 := card_Wr L r
  have h2 := card_Wsub L
  have h3 := card_ratio_Wr_W L r
  refine ⟨h1, h2, h3, ?_⟩
  rw [h3]
  have hlog : Real.logb 2 ((2 : ℝ) ^ (dDef L - drDef L r))
      = ((dDef L - drDef L r : ℕ) : ℝ) := logb_two_pow _
  rw [hlog, Nat.cast_sub (drDef_le_dDef L r)]

/-! ## 4. D2：纤维的陪集结构与逐窗闭包的平移交换 -/

/-- 集合 `W` 沿 `a` 的平移（特征 2：`a + w`）。 -/
def coset {n : ℕ} (a : F2 n) (W : Set (F2 n)) : Set (F2 n) := (fun w => a + w) '' W

theorem mem_coset {n : ℕ} {a w : F2 n} {W : Set (F2 n)} :
    w ∈ coset a W ↔ ∃ v ∈ W, a + v = w := Iff.rfl

theorem zmod2_add_self_add (a x : ZMod 2) : a + (a + x) = x := by
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

theorem zmod2_add_self_add' (a x : ZMod 2) : a + (x + a) = x := by
  rw [add_comm x a, zmod2_add_self_add]

theorem zmod2_add_eq_iff (a w x : ZMod 2) : a + w = x ↔ w = a + x := by
  constructor
  · intro h
    rw [← zmod2_add_self_add a w, h]
  · intro h
    rw [h, zmod2_add_self_add]

theorem add_self_add {n : ℕ} (a x : F2 n) : a + (a + x) = x := by
  funext i
  simp only [Pi.add_apply]
  exact zmod2_add_self_add (a i) (x i)

theorem add_add_self {n : ℕ} (a x : F2 n) : a + (x + a) = x := by
  rw [add_comm x a, add_self_add]

/-- 逐窗口闭包（任意集合版本，与 `Track2.approx` 的语义一致）。 -/
def approxSet {n : ℕ} (W : Set (F2 n)) (r : ℕ) : Set (F2 n) :=
  {x | ∀ S : Finset (Fin n), S.card ≤ r → ∃ y ∈ W, ∀ i ∈ S, y i = x i}

/-- `approxSet` 在子空间上与只读模块 `Track2.approx` 语义一致。 -/
theorem approxSet_of_submodule {n : ℕ} (W : Submodule (ZMod 2) (F2 n)) (r : ℕ) :
    approxSet (W : Set (F2 n)) r = (Track2.approx W r : Set (F2 n)) := by
  ext x
  exact (Track2.t23_approx_local W r x).symm

/-- 逐窗口闭包与平移交换（`ZMod 2` 版本）。 -/
theorem approxSet_coset {n : ℕ} (a : F2 n) (W : Set (F2 n)) (r : ℕ) :
    approxSet (coset a W) r = coset a (approxSet W r) := by
  ext x
  constructor
  · intro hx
    refine mem_coset.mpr ⟨a + x, ?_, add_self_add a x⟩
    intro S hS
    obtain ⟨y, hy, hxy⟩ := hx S hS
    obtain ⟨w, hw, rfl⟩ := hy
    refine ⟨w, hw, fun i hi => ?_⟩
    have h1 : a i + w i = x i := hxy i hi
    simp only [Pi.add_apply] at h1 ⊢
    exact (zmod2_add_eq_iff (a i) (w i) (x i)).mp h1
  · rintro ⟨z, hz, rfl⟩
    intro S hS
    obtain ⟨w, hw, hzw⟩ := hz S hS
    refine ⟨a + w, mem_coset.mpr ⟨w, hw, rfl⟩, fun i hi => ?_⟩
    simp only [Pi.add_apply]
    rw [hzw i hi]

/-- **D2 纤维＝陪集（标签纤维）**：给定 `(s₀,y) ∈ L`，`{s | (s,y) ∈ L}` 是 `W` 的平移。 -/
theorem d2_fibre_coset {n k : ℕ} {L : Submodule (ZMod 2) (F2 n × F2 k)}
    {y : F2 k} {s₀ : F2 n} (h : (s₀, y) ∈ L) :
    {s : F2 n | (s, y) ∈ L} = coset s₀ (Wsub L : Set (F2 n)) := by
  ext s
  constructor
  · intro hs
    have hm : (s + s₀, y + y) ∈ L := L.add_mem hs h
    have hyy : y + y = 0 := by
      funext i
      exact CharTwo.add_self_eq_zero (y i)
    have hW : (s + s₀, (0 : F2 k)) ∈ L := by
      have hEq : (s + s₀, y + y) = (s + s₀, (0 : F2 k)) := by rw [hyy]
      rwa [hEq] at hm
    exact mem_coset.mpr ⟨s + s₀, mem_Wsub.mpr hW, add_add_self s₀ s⟩
  · rintro ⟨w, hw, rfl⟩
    have hw0 : (w, (0 : F2 k)) ∈ L := mem_Wsub.mp hw
    have hm0 : (s₀, y) + (w, (0 : F2 k)) ∈ L := L.add_mem h hw0
    have hm : (s₀ + w, y) ∈ L := by simpa using hm0
    exact hm

/-- **D2 纤维＝陪集（输入纤维）**：给定 `(s,y₀) ∈ L`，`{y | (s,y) ∈ L}` 是 `V` 的平移。 -/
theorem d2_Sfibre_coset {n k : ℕ} {L : Submodule (ZMod 2) (F2 n × F2 k)}
    {s : F2 n} {y₀ : F2 k} (h : (s, y₀) ∈ L) :
    {y : F2 k | (s, y) ∈ L} = coset y₀ (Vsub L : Set (F2 k)) := by
  ext y
  constructor
  · intro hy
    have hm : (s + s, y + y₀) ∈ L := L.add_mem hy h
    have hss : s + s = 0 := by
      funext i
      exact CharTwo.add_self_eq_zero (s i)
    have hV : ((0 : F2 n), y + y₀) ∈ L := by
      have hEq : (s + s, y + y₀) = ((0 : F2 n), y + y₀) := by rw [hss]
      rwa [hEq] at hm
    exact mem_coset.mpr ⟨y + y₀, mem_Vsub.mpr hV, add_add_self y₀ y⟩
  · rintro ⟨v, hv, rfl⟩
    have hv0 : ((0 : F2 n), v) ∈ L := mem_Vsub.mp hv
    have hm0 : (s, y₀) + ((0 : F2 n), v) ∈ L := L.add_mem h hv0
    have hm : (s, y₀ + v) ∈ L := by simpa using hm0
    exact hm

/-- 逐窗闭包（标签纤维）是 `W` 逐窗闭包的平移。 -/
theorem d2_fibre_closure_coset {n k : ℕ} {L : Submodule (ZMod 2) (F2 n × F2 k)}
    {y : F2 k} {s₀ : F2 n} (h : (s₀, y) ∈ L) (r : ℕ) :
    approxSet {s : F2 n | (s, y) ∈ L} r
      = coset s₀ (approxSet (Wsub L : Set (F2 n)) r) := by
  rw [d2_fibre_coset h, approxSet_coset]

/-- `W ⊆ W_r`。 -/
theorem Wsub_le_Wr {n k : ℕ} (L : Submodule (ZMod 2) (F2 n × F2 k)) (r : ℕ) :
    Wsub L ≤ Wr L r := by
  intro x hx
  rw [mem_Wr_iff]
  intro S _hS
  exact ⟨x, hx, fun _ _ => rfl⟩

/-- **D2-B 的窗口可达性一半**：`W_r` 在任意 `|J| ≤ r` 窗口上的投影集合与 `W` 相同。 -/
theorem d2_local_counts_window {n k : ℕ} (L : Submodule (ZMod 2) (F2 n × F2 k))
    (r : ℕ) (J : Finset (Fin n)) (hJ : J.card ≤ r) (a : F2 n) :
    (∃ x ∈ Wr L r, ∀ i ∈ J, x i = a i) ↔
      (∃ w ∈ Wsub L, ∀ i ∈ J, w i = a i) := by
  constructor
  · rintro ⟨x, hx, hxJ⟩
    obtain ⟨w, hw, hwJ⟩ := (mem_Wr_iff L r x).mp hx J hJ
    exact ⟨w, hw, fun i hi => by rw [hwJ i hi, hxJ i hi]⟩
  · rintro ⟨w, hw, hwJ⟩
    exact ⟨w, Wsub_le_Wr L r hw, hwJ⟩

/-! ## 5. 真实 `Track5b.LocReconSet`：逐窗闭包与平移交换 -/

/-- 立方体上的平移（异或）。 -/
def xorPt {n : ℕ} (a x : Cube n) : Cube n := fun i => Bool.xor (a i) (x i)

theorem xorPt_apply {n : ℕ} (a x : Cube n) (i : Fin n) : xorPt a x i = Bool.xor (a i) (x i) :=
  rfl

theorem xorPt_involutive {n : ℕ} (a : Cube n) : Function.Involutive (xorPt a) := by
  intro x
  funext i
  simp only [xorPt]
  cases a i <;> cases x i <;> rfl

theorem xorPt_apply_eq_iff {n : ℕ} (a x w : Cube n) (i : Fin n) :
    xorPt a x i = w i ↔ x i = xorPt a w i := by
  simp only [xorPt]
  cases a i <;> cases x i <;> cases w i <;> simp [Bool.xor]

/-- **逐窗闭包与平移交换（真实 `Track5b.LocReconSet`）**：
`LocReconSet (a ⊕ W) J = a ⊕ LocReconSet W J`。 -/
theorem locReconSet_coset {n : ℕ} (W : Set (Cube n)) (J : Set (Finset (Fin n)))
    (a : Cube n) :
    MathlibEnv.Track5b.LocReconSet ((fun w => xorPt a w) '' W) J
      = (fun z => xorPt a z) '' (MathlibEnv.Track5b.LocReconSet W J) := by
  ext x
  rw [Set.mem_image]
  constructor
  · intro hx
    refine ⟨xorPt a x, ?_, xorPt_involutive a x⟩
    intro S hS
    obtain ⟨w', hw', hag⟩ := hx S hS
    obtain ⟨w, hw, rfl⟩ := hw'
    exact ⟨w, hw, fun i hi => (xorPt_apply_eq_iff a x w i).mpr (hag i hi)⟩
  · rintro ⟨z, hz, rfl⟩
    intro S hS
    obtain ⟨w, hw, hzw⟩ := hz S hS
    refine ⟨xorPt a w, ⟨w, hw, rfl⟩, fun i hi => ?_⟩
    have hb : z i = w i := hzw i hi
    simp only [xorPt]
    rw [hb]


/-! ## 6. 坐标双射：把线性码的逐窗闭包接到真实 `Track5b.LocReconSet` 上 -/

theorem toZMod_injective : Function.Injective toZMod := by
  intro a b h
  cases a <;> cases b <;> simp_all

theorem toZMod_surjective : Function.Surjective toZMod := by
  intro z
  rcases zmod2_eq_zero_or_one z with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

/-- 逐坐标双射 `Bool ≃ ZMod 2`。 -/
noncomputable def boolZModEquiv : Bool ≃ ZMod 2 :=
  Equiv.ofBijective toZMod ⟨toZMod_injective, toZMod_surjective⟩

/-- 立方体与 `𝔽₂ⁿ` 的逐坐标双射。 -/
noncomputable def cubeEquiv (n : ℕ) : Cube n ≃ F2 n :=
  Equiv.piCongrRight (fun _ : Fin n => boolZModEquiv)

theorem cubeEquiv_apply (n : ℕ) (x : Cube n) (i : Fin n) :
    cubeEquiv n x i = toZMod (x i) := rfl

theorem toZMod_xor (a b : Bool) : toZMod (Bool.xor a b) = toZMod a + toZMod b := by
  cases a <;> cases b <;> decide

theorem cubeEquiv_xor (n : ℕ) (a x : Cube n) :
    cubeEquiv n (xorPt a x) = cubeEquiv n a + cubeEquiv n x := by
  funext i
  simp only [cubeEquiv_apply, xorPt, Pi.add_apply, toZMod_xor]

/-- 标签纤维在 `Bool` 立方体上的原像正好是 `W` 的平移（`a₀ = cubeEquiv⁻¹ s₀`）。 -/
theorem preimage_fibre_eq_coset {n k : ℕ} {L : Submodule (ZMod 2) (F2 n × F2 k)}
    {y : F2 k} {s₀ : F2 n} (h : (s₀, y) ∈ L) :
    (cubeEquiv n) ⁻¹' {s : F2 n | (s, y) ∈ L}
      = (fun w => xorPt ((cubeEquiv n).symm s₀) w) ''
          ((cubeEquiv n) ⁻¹' (Wsub L : Set (F2 n))) := by
  ext x
  constructor
  · intro hx
    have hxcos : cubeEquiv n x ∈ coset s₀ (Wsub L : Set (F2 n)) := by
      rw [← d2_fibre_coset h]
      exact hx
    obtain ⟨w, hw, heq⟩ := mem_coset.mp hxcos
    rw [Set.mem_image]
    refine ⟨xorPt ((cubeEquiv n).symm s₀) x, ?_, xorPt_involutive _ x⟩
    change cubeEquiv n (xorPt ((cubeEquiv n).symm s₀) x) ∈ Wsub L
    have hcx : cubeEquiv n (xorPt ((cubeEquiv n).symm s₀) x) = s₀ + cubeEquiv n x := by
      rw [cubeEquiv_xor, Equiv.apply_symm_apply]
    have hsum : s₀ + cubeEquiv n x = w := by
      rw [← heq, add_self_add]
    rw [hcx, hsum]
    exact hw
  · rintro ⟨w, hw, rfl⟩
    change (cubeEquiv n (xorPt ((cubeEquiv n).symm s₀) w), y) ∈ L
    have hcx : cubeEquiv n (xorPt ((cubeEquiv n).symm s₀) w) = s₀ + cubeEquiv n w := by
      rw [cubeEquiv_xor, Equiv.apply_symm_apply]
    rw [hcx]
    have hm0 : (s₀, y) + (cubeEquiv n w, (0 : F2 k)) ∈ L :=
      L.add_mem h (mem_Wsub.mp hw)
    have hm : (s₀ + cubeEquiv n w, y) ∈ L := by simpa using hm0
    exact hm

/-- **D2 `d2_coset_closure`**：标签纤维是 `W` 的平移；逐窗闭包与平移交换
（`ZMod 2` 侧与真实 `Track5b.LocReconSet` 侧），平移点为任一 `(a,0) ∈ L` 的 `a`。 -/
theorem d2_coset_closure {n k : ℕ} (L : Submodule (ZMod 2) (F2 n × F2 k))
    (r : ℕ) (J : Set (Finset (Fin n))) (y : F2 k) (s₀ : F2 n) (h : (s₀, y) ∈ L) :
    ({s : F2 n | (s, y) ∈ L} = coset s₀ (Wsub L : Set (F2 n))) ∧
      (approxSet {s : F2 n | (s, y) ∈ L} r
        = coset s₀ (approxSet (Wsub L : Set (F2 n)) r)) ∧
      (MathlibEnv.Track5b.LocReconSet ((cubeEquiv n) ⁻¹' {s : F2 n | (s, y) ∈ L}) J
        = (fun z => xorPt ((cubeEquiv n).symm s₀) z) ''
            (MathlibEnv.Track5b.LocReconSet ((cubeEquiv n) ⁻¹' (Wsub L : Set (F2 n))) J)) := by
  refine ⟨d2_fibre_coset h, d2_fibre_closure_coset h r, ?_⟩
  rw [preimage_fibre_eq_coset h]
  exact locReconSet_coset _ J _


/-! ## 7. MANDATORY 3-bit 验毒单测（结构部分）

设定：`S = (A,B,C) ∈ 𝔽₂³`，隐藏公平位 `U ∈ 𝔽₂`，`P = A ⊕ B`，
`Y = (P, P ⊕ C, U)`，`r = 1`。联合子空间为下述 `L3`。
-/

/-- 3-bit 例的 `(1,1,0)` 向量。 -/
def w110 : F2 3 := fun i => if i = 0 then 1 else if i = 1 then 1 else 0

theorem w110_zero : w110 0 = 1 := by simp [w110]

theorem w110_one : w110 1 = 1 := by simp [w110]

theorem w110_two : w110 2 = 0 := by simp [w110]

theorem w110_ne_zero : w110 ≠ 0 := by
  intro h
  have := congrFun h 0
  rw [w110_zero] at this
  exact zmod2_one_ne_zero this

/-- 第一个线性约束 `Y₀ = S₀ + S₁ ⇔ Y₀ + S₀ + S₁ = 0`。 -/
noncomputable def phi3 : (F2 3 × F2 3) →ₗ[ZMod 2] ZMod 2 where
  toFun p := p.2 0 + p.1 0 + p.1 1
  map_add' := by
    intro a b
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    abel
  map_smul' := by
    intro c a
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- 第二个线性约束 `Y₁ = Y₀ + S₂ ⇔ Y₁ + Y₀ + S₂ = 0`。 -/
noncomputable def psi3 : (F2 3 × F2 3) →ₗ[ZMod 2] ZMod 2 where
  toFun p := p.2 1 + p.2 0 + p.1 2
  map_add' := by
    intro a b
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    abel
  map_smul' := by
    intro c a
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- 3-bit 验毒例的联合线性子空间：`{ (S,Y) | Y₀ = S₀+S₁, Y₁ = Y₀+S₂ }`。 -/
noncomputable def L3 : Submodule (ZMod 2) (F2 3 × F2 3) :=
  LinearMap.ker phi3 ⊓ LinearMap.ker psi3

theorem mem_L3 {p : F2 3 × F2 3} :
    p ∈ L3 ↔ p.2 0 + p.1 0 + p.1 1 = 0 ∧ p.2 1 + p.2 0 + p.1 2 = 0 := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp h
    exact ⟨LinearMap.mem_ker.mp h1, LinearMap.mem_ker.mp h2⟩
  · rintro ⟨h1, h2⟩
    exact Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr h1, LinearMap.mem_ker.mpr h2⟩

/-- `W = {000, 110}`。 -/
theorem Wsub_L3 : Wsub L3 = Submodule.span (ZMod 2) {w110} := by
  ext x
  constructor
  · intro hx
    rw [mem_Wsub] at hx
    obtain ⟨h1, h2⟩ := mem_L3.mp hx
    have hx01 : x 0 = x 1 := by
      have h10 : x 0 + x 1 = 0 := by simpa using h1
      exact MathlibEnv.Track2.zmod_two_add_eq_zero_iff.mp h10
    have hx2 : x 2 = 0 := by simpa using h2
    rw [Submodule.mem_span_singleton]
    refine ⟨x 0, ?_⟩
    funext i
    fin_cases i <;> simp [w110, hx01, hx2]
  · intro hx
    rw [Submodule.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [mem_Wsub, mem_L3]
    constructor
    · simpa [w110] using CharTwo.add_self_eq_zero c
    · simp [w110]

theorem finrank_Wsub_L3 : Module.finrank (ZMod 2) (Wsub L3) = 1 := by
  rw [Wsub_L3]
  exact finrank_span_singleton w110_ne_zero

theorem dDef_L3 : dDef L3 = 2 := by
  have h := finrank_Wdual_eq L3
  rw [finrank_Wsub_L3] at h
  unfold dDef
  omega

/-- `W₁ = {x | x₂ = 0}`。 -/
theorem Wr_L3_one : Wr L3 1 = LinearMap.ker (LinearMap.proj (2 : Fin 3)) := by
  ext x
  constructor
  · intro hx
    rw [mem_Wr_iff] at hx
    obtain ⟨y, hy, hyx⟩ := hx {2} (by simp)
    rw [Wsub_L3, Submodule.mem_span_singleton] at hy
    obtain ⟨c, rfl⟩ := hy
    rw [LinearMap.mem_ker]
    have h2 : (c • w110) 2 = x 2 := hyx 2 (by simp)
    simp only [Pi.smul_apply] at h2 ⊢
    rw [w110_two] at h2
    simpa using h2.symm
  · intro hx
    rw [LinearMap.mem_ker] at hx
    rw [mem_Wr_iff]
    intro S hS
    rcases Finset.card_le_one.mp hS with _
    by_cases hS0 : S = ∅
    · exact ⟨0, Submodule.zero_mem _, by simp [hS0]⟩
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
      have hsingle : S = {i} := by
        ext j
        constructor
        · intro hj
          have : j = i := Finset.card_le_one.mp hS j hj i hi
          simp [this]
        · intro hj
          rw [Finset.mem_singleton] at hj
          rw [hj]
          exact hi
      refine ⟨x i • w110, ?_, ?_⟩
      · rw [Wsub_L3, Submodule.mem_span_singleton]
        exact ⟨x i, rfl⟩
      · intro j hj
        rw [hsingle, Finset.mem_singleton] at hj
        have hji : j = i := hj
        rw [hji]
        simp only [Pi.smul_apply]
        fin_cases i
        · simp [w110]
        · simp [w110]
        · simpa [w110] using hx.symm

/-- 单位向量 ₂。 -/
def e2v : F2 3 := Pi.single (2 : Fin 3) (1 : ZMod 2)

theorem e2v_ne_zero : e2v ≠ 0 := by
  intro h
  have := congrFun h 2
  simp [e2v] at this

/-- ker (proj 2) = (span{e₂})^⊥。 -/
theorem ker_proj2_eq_dual :
    LinearMap.ker (LinearMap.proj (2 : Fin 3) : F2 3 →ₗ[ZMod 2] ZMod 2)
      = Track2.dual (Submodule.span (ZMod 2) {e2v}) := by
  ext x
  rw [LinearMap.mem_ker, Track2.mem_dual]
  constructor
  · intro hx v hv
    rw [Submodule.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv
    have hx2 : x 2 = 0 := by simpa using hx
    rw [Track2.fdot]
    rw [Finset.sum_eq_single 2]
    · simp [e2v, Pi.smul_apply, hx2]
    · intro j _ hj
      simp [e2v, hj]
    · intro h
      simp at h
  · intro h
    have h2 := h e2v (Submodule.mem_span_singleton.mpr ⟨1, by simp [e2v]⟩)
    rw [Track2.fdot] at h2
    rw [Finset.sum_eq_single 2] at h2
    · simpa [e2v] using h2
    · intro j _ hj
      simp [e2v, hj]
    · intro h
      simp at h

theorem finrank_Wr_L3 : Module.finrank (ZMod 2) (Wr L3 1) = 2 := by
  rw [Wr_L3_one, ker_proj2_eq_dual]
  have h := LinearMap.BilinForm.finrank_orthogonal (B := Track2.dotB 3)
    (Track2.dotB_nondegenerate 3) (Submodule.span (ZMod 2) {e2v})
  rw [finrank_F2, finrank_span_singleton e2v_ne_zero] at h
  exact h

theorem drDef_L3 : drDef L3 1 = 1 := by
  have h := finrank_Wr_eq L3 1
  rw [finrank_Wr_L3] at h
  omega

theorem card_Wsub_L3 : Nat.card ↥(Wsub L3) = 2 := by
  rw [card_Wsub, dDef_L3]
  norm_num

theorem card_Wr_L3 : Nat.card ↥(Wr L3 1) = 4 := by
  rw [card_Wr, drDef_L3]
  norm_num

/-- `V = {y | (0,y) ∈ L3} = {000, 001}`，基数 2。 -/
theorem Vsub_L3 : Vsub L3 = Submodule.span (ZMod 2) {(fun i : Fin 3 => if i = 2 then 1 else 0)} := by
  ext y
  constructor
  · intro hy
    rw [mem_Vsub] at hy
    obtain ⟨h1, h2⟩ := mem_L3.mp hy
    have hy0 : y 0 = 0 := by simpa using h1
    have hy1 : y 1 = 0 := by
      have : y 1 + y 0 = 0 := by simpa using h2
      rw [hy0, add_zero] at this
      exact this
    rw [Submodule.mem_span_singleton]
    refine ⟨y 2, ?_⟩
    funext i
    fin_cases i <;> simp [hy0, hy1]
  · intro hy
    rw [Submodule.mem_span_singleton] at hy
    obtain ⟨c, rfl⟩ := hy
    rw [mem_Vsub, mem_L3]
    constructor <;> simp

theorem card_Vsub_L3 : Nat.card ↥(Vsub L3) = 2 := by
  have hfin : Module.finrank (ZMod 2) (Vsub L3) = 1 := by
    rw [Vsub_L3]
    apply finrank_span_singleton
    intro h
    have := congrFun h 2
    simp at this
  have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := ↥(Vsub L3))
  rw [hfin, natCard_zmod2] at h
  exact h

/-- **3-bit 验毒结构单测**：`W = span{110}`，`W₁ = {x₂ = 0}`，
`d = 2`，`d₁ = 1`，结构缺损 `= 1 bit`，且 `H(Y|S) = 1 bit`（后者的
计数形式为 `|V| = 2`）。 -/
theorem d2_poison_structure :
    Wsub L3 = Submodule.span (ZMod 2) {w110} ∧
      Wr L3 1 = LinearMap.ker (LinearMap.proj (2 : Fin 3)) ∧
      dDef L3 = 2 ∧ drDef L3 1 = 1 ∧
      Nat.card ↥(Wsub L3) = 2 ∧ Nat.card ↥(Wr L3 1) = 4 ∧
      Nat.card ↥(Vsub L3) = 2 ∧
      Real.logb 2 ((Nat.card ↥(Wr L3 1) : ℝ) / (Nat.card ↥(Wsub L3) : ℝ)) = 1 := by
  refine ⟨Wsub_L3, Wr_L3_one, dDef_L3, drDef_L3, card_Wsub_L3, card_Wr_L3, card_Vsub_L3, ?_⟩
  rw [card_Wr_L3, card_Wsub_L3]
  norm_num [Real.logb]



/-! ## 8. 三把尺子的等式（结构半边）与可用秩的算术 -/

/-- **D2 三把尺子（结构半边）**：log₂(|W_r|/|W|) = d - d_r。
预测半边 L_r^* - H(Y|S) = log₂(|W_r|/|W|)（D2-B）在本文件中标记为 PARTIAL，
见文件头。 -/
theorem d2_three_way {n k : ℕ} (L : Submodule (ZMod 2) (F2 n × F2 k)) (r : ℕ) :
    Real.logb 2 ((Nat.card ↥(Wr L r) : ℝ) / (Nat.card ↥(Wsub L) : ℝ))
      = (dDef L : ℝ) - (drDef L r : ℝ) :=
  (d2_rank_gap L r).2.2.2

/-- 可用秩的算术恒等式（一般线性系统，结构部分）：
|W| = 2^(n-d)，|W_r| = 2^(n-d_r)，故「补标签位数」d 与「可用位数」d_r
的差正好是重构前后的对数体积比。 -/
theorem d2_usable_rank_arith {n k : ℕ} (L : Submodule (ZMod 2) (F2 n × F2 k)) (r : ℕ) :
    Nat.card ↥(Wsub L) = 2 ^ (n - dDef L) ∧
      Nat.card ↥(Wr L r) = 2 ^ (n - drDef L r) ∧
      Fintype.card (F2 n) = 2 ^ n ∧
      Fintype.card (F2 k) = 2 ^ k := by
  refine ⟨card_Wsub L, card_Wr L r, ?_, ?_⟩
  · rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2),
      finrank_F2, natCard_zmod2]
  · rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2),
      finrank_F2, natCard_zmod2]

/-- **3-bit 验毒例的可用秩算术**：k = 3，d = 2，d₁ = 1，
故 H(Y|S) = k - d = 1、L₁^* = k - d₁ = 2、可用信息 = d₁ = 1
（前两者的概率形式见文件头 PARTIAL；H(Y|S) 的计数体现为 |V| = 2^(k-d)）。 -/
theorem d2_usable_rank_example :
    dDef L3 = 2 ∧ drDef L3 1 = 1 ∧
      3 - dDef L3 = 1 ∧ 3 - drDef L3 1 = 2 ∧
      Nat.card ↥(Vsub L3) = 2 ^ (3 - dDef L3) := by
  refine ⟨dDef_L3, drDef_L3, ?_, ?_, ?_⟩
  · norm_num [dDef_L3]
  · norm_num [drDef_L3]
  · rw [dDef_L3, card_Vsub_L3]
    norm_num


end MathlibEnv.V4
