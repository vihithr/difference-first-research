/-
# MathlibEnv.V4.Generation

V4 生成/筛选模块（plan_v4 §2-G）：

* `g1_restrict_fixed_readout` / `g1_restrict_fixed_readout_converse` / `g1_restrict_kernel`
  —— 何时“先生成后筛选”等于“先筛选后生成”；
* `g1_component_split` —— 三点路径删中点：旧读数仍合并 `a,c`，新的连通性读数把它们分开；
* `g2_cycle_anchor` —— 有向 `n` 环只允许旋转：单锚点把可行旋转数 `n → 1`、位置角色数 `1 → n`；
* `g3_orbits_not_submodular` —— 锚点的价值不满足收益递减：
  `H = F₂²` 作用于三对点 `P, Q, R`，逐点固定锚点后的轨道数
  `R(∅) = 3`、`R({p}) = R({q}) = 4`、`R({p,q}) = 6`，新增 `q` 的收益 `1 → 2`；同一对内的
  两个锚点给出反向边际 `1 → 0`。

所有定义均为可计算的显式有限对象（`Fin 4` 编码 `F₂²`，`Fin 6` 编码六个位置），
闭式有限判定一律由 `decide`（核内归约）完成；不使用 `sorry`/`native_decide`。
-/
import MathlibEnv.V4.Core

open Finset

namespace MathlibEnv.V4

/-! ## G3：`F₂²` 在三对点上的作用，锚点轨道数不次模 -/

/-- 交换 `P` 对（位置 `0, 1`）。 -/
def flipP (v : Fin 6) : Fin 6 := if v = 0 then 1 else if v = 1 then 0 else v

/-- 交换 `Q` 对（位置 `2, 3`）。 -/
def flipQ (v : Fin 6) : Fin 6 := if v = 2 then 3 else if v = 3 then 2 else v

/-- 交换 `R` 对（位置 `4, 5`）。 -/
def flipR (v : Fin 6) : Fin 6 := if v = 4 then 5 else if v = 5 then 4 else v

/-- `F₂²` 的 4 个元素用 `Fin 4` 编码：
`0 = (0,0)`，`1 = (1,0)`，`2 = (0,1)`，`3 = (1,1)`（第一位 `a`，第二位 `b`）。

位置集 `V = P ∪ Q ∪ R` 用 `Fin 6` 编码：`0,1 ∈ P`，`2,3 ∈ Q`，`4,5 ∈ R`。
元素 `(a,b)` 翻转 `P` 当且仅当 `a = 1`，翻转 `Q` 当且仅当 `b = 1`，
翻转 `R` 当且仅当 `a + b = 1`（即 `a ≠ b`；在 `F₂` 中 `1 + 1 = 0`）。 -/
def act (h : Fin 4) (v : Fin 6) : Fin 6 :=
  if h = 0 then v
  else if h = 1 then flipR (flipP v)
  else if h = 2 then flipR (flipQ v)
  else flipQ (flipP v)

/-- 逐点稳定子：固定 `A` 中每个点的 `H` 元素。 -/
def stabs (A : Finset (Fin 6)) : Finset (Fin 4) :=
  Finset.univ.filter (fun h => ∀ v ∈ A, act h v = v)

/-- `v` 在 `Stab(A)` 下的轨道，用 `Finset` 显式表示（避免商类型）。 -/
def orbitOf (A : Finset (Fin 6)) (v : Fin 6) : Finset (Fin 6) :=
  Finset.univ.filter (fun w => ∃ h ∈ stabs A, act h v = w)

/-- 逐点固定锚点集 `A` 后，`Stab(A)` 在位置集 `V` 上的轨道数。
`Finset.image` 自动去重：不同的 `v` 若给出同一个轨道 `Finset` 只计一次。 -/
def R (A : Finset (Fin 6)) : ℕ := (Finset.univ.image (fun v => orbitOf A v)).card

/-- 作用表自检：`(1,0)` 翻转 `P` 与 `R`、固定 `Q`。 -/
theorem act_one : act 1 0 = 1 ∧ act 1 1 = 0 ∧ act 1 2 = 2 ∧ act 1 4 = 5 := by decide

/-- 作用表自检：`(0,1)` 翻转 `Q` 与 `R`、固定 `P`。 -/
theorem act_two : act 2 2 = 3 ∧ act 2 0 = 0 ∧ act 2 4 = 5 := by decide

/-- 作用表自检：`(1,1)` 翻转 `P` 与 `Q`、固定 `R`（因为 `1 + 1 = 0`）。 -/
theorem act_three : act 3 0 = 1 ∧ act 3 2 = 3 ∧ act 3 4 = 4 ∧ act 3 5 = 5 := by decide

/-- 显式作用表确为 `F₂²` 的作用：每个复合仍等于表中某个元素。 -/
theorem act_compose : ∀ h k : Fin 4, ∃ m : Fin 4, ∀ v : Fin 6, act h (act k v) = act m v := by
  decide

/-- 零锚点时稳定子是整个群。 -/
theorem stabs_empty : stabs (∅ : Finset (Fin 6)) = Finset.univ := by decide

/-- 锚定 `P` 中一点后稳定子为 `{(0,0), (0,1)} = {0, 2}`。 -/
theorem stabs_single_p : stabs ({0} : Finset (Fin 6)) = {0, 2} := by decide

/-- 锚定 `Q` 中一点后稳定子为 `{(0,0), (1,0)} = {0, 1}`。 -/
theorem stabs_single_q : stabs ({2} : Finset (Fin 6)) = {0, 1} := by decide

/-- 不同对的两个锚点（`p ∈ P`、`q ∈ Q`）后稳定子平凡。 -/
theorem stabs_pair_pq : stabs ({0} ∪ {2}) = {0} := by decide

/-- 同一对的两个锚点后稳定子与单锚点时相同：为 `{(0,0), (0,1)} = {0, 2}`。 -/
theorem stabs_pair_pp' : stabs ({0} ∪ {1}) = {0, 2} := by decide

/-- 零锚点：三个配对各自成一个轨道，故 `R(∅) = 3`。 -/
theorem R_empty : R (∅ : Finset (Fin 6)) = 3 := by decide

/-- 锚定 `P` 中一点：稳定子是 `{(0,0), (0,1)}`，轨道为 `{0},{1},{2,3},{4,5}`，故 `R = 4`。 -/
theorem R_single_p : R {0} = 4 := by decide

/-- `P` 中另一点给出同样的数：`R({p'}) = 4`。 -/
theorem R_single_p' : R {1} = 4 := by decide

/-- 锚定 `Q` 中一点：稳定子是 `{(0,0), (1,0)}`，故 `R = 4`。 -/
theorem R_single_q : R {2} = 4 := by decide

/-- 不同对的两个锚点：稳定子平凡，六个位置各自成轨，故 `R({p,q}) = 6`。 -/
theorem R_pair_pq : R ({0} ∪ {2}) = 6 := by decide

/-- 同一对的两个锚点：稳定子仍为 `{(0,0), (0,1)}`，故 `R({p,p'}) = 4`（边际为 `0`）。 -/
theorem R_pair_pp' : R ({0} ∪ {1}) = 4 := by decide

/-- **G3 主定理**：锚点轨道数 `R` 不次模。

* 不同对的两个锚点：`R(∅) = 3`、`R({p}) = R({q}) = 4`、`R({p,q}) = 6`；
  新增 `q` 的收益在已有 `p` 时为 `6 - 4 = 2`，单独加入时只有 `4 - 3 = 1`，即收益递增；
* 同一对的两个锚点：`R({p}) = 4`、`R({p,p'}) = 4`，边际为 `0`（反向）。
* 结论：存在 `A = {p}`、`B = {q}` 使
  `R(A ∪ B) + R(A ∩ B) = 6 + 3 = 9 > 4 + 4 = R(A) + R(B)`。 -/
theorem g3_orbits_not_submodular :
    R (∅ : Finset (Fin 6)) = 3 ∧
      R {0} = 4 ∧ R {1} = 4 ∧ R {2} = 4 ∧
      R ({0} ∪ {2}) = 6 ∧ R ({0} ∪ {1}) = 4 ∧
      (∃ p q : Fin 6, R {p} = 4 ∧ R {q} = 4 ∧ R ({p} ∪ {q}) = 6 ∧
        R (∅ : Finset (Fin 6)) = 3) ∧
      ¬ (∀ A B : Finset (Fin 6), R (A ∪ B) + R (A ∩ B) ≤ R A + R B) := by
  refine ⟨R_empty, R_single_p, R_single_p', R_single_q, R_pair_pq, R_pair_pp',
    ⟨0, 2, R_single_p, R_single_q, R_pair_pq, R_empty⟩, ?_⟩
  intro hsub
  have h := hsub {0} {2}
  have hdisj : ({0} : Finset (Fin 6)) ∩ {2} = ∅ := by decide
  rw [R_pair_pq, hdisj, R_empty, R_single_p, R_single_q] at h
  omega

/-! ## G1：先生成后筛选 vs 先筛选后生成 -/

section G1

/-- 只比较读数的**划分**（核关系），不比较标签取值。 -/
def SameRead {X C : Type*} (f : X → C) (x x' : X) : Prop := f x = f x'

/-- 路径 1（先生成后筛选）：先在整体 `W` 上生成读数 `g|_W : W → C`，
再沿 `W ∩ A ⊆ W` 把它拉回成 `W ∩ A` 上的读数。 -/
def genThenFilter {X C : Type*} (g : X → C) (W A : Set X) : ↥(W ∩ A) → C :=
  Set.domRestrict₂ (Set.inter_subset_left) (W.domRestrict g)

/-- 路径 2（先筛选后生成）：先筛选到 `W ∩ A`，再在筛选后的状态上生成读数。 -/
def filterThenGen {X C : Type*} (g : X → C) (W A : Set X) : ↥(W ∩ A) → C :=
  (W ∩ A).domRestrict g

/-- **G1-1（正向）**：若每个子集上的读数 `g_W` 都是同一个**固定全局函数** `g` 的限制，
则“先生成后筛选”与“先筛选后生成”在共同保留点 `W ∩ A` 上逐点相同
（Mathlib 的 `Set.domRestrict₂_comp_domRestrict`：`(·|_W)|_{W∩A} = ·|_{W∩A}`）。 -/
theorem g1_restrict_fixed_readout {X C : Type*} (g : X → C) (W A : Set X) :
    genThenFilter g W A = filterThenGen g W A := by
  funext x
  rfl

/-- **G1-1（只要求划分相同时的版本）**：两条路径给出的核关系（读数相同的点对）一致。 -/
theorem g1_restrict_kernel {X C : Type*} (g : X → C) (W A : Set X) (x x' : ↥(W ∩ A)) :
    SameRead (genThenFilter g W A) x x' ↔ SameRead (filterThenGen g W A) x x' := by
  simp only [SameRead]
  rw [g1_restrict_fixed_readout g W A]

/-- **G1-1（反向）**：若每个子集 `s` 上的局部读数 `F s` 都与顶层 `Set.univ` 上的读数
在重叠点相容，则存在一个固定全局函数 `g : X → C`，使每个 `F s` 都恰是 `g` 的限制
（取 `g := F univ` 即可）。 -/
theorem g1_restrict_fixed_readout_converse {X C : Type*} (F : ∀ s : Set X, s → C)
    (hcompat : ∀ (s : Set X) (x : X) (hx : x ∈ s),
      F s ⟨x, hx⟩ = F Set.univ ⟨x, Set.mem_univ x⟩) :
    ∃ g : X → C, ∀ s : Set X, s.domRestrict g = F s := by
  refine ⟨fun x => F Set.univ ⟨x, Set.mem_univ x⟩, fun s => ?_⟩
  funext x
  exact (hcompat s x.1 x.2).symm

/-- 三点路径 `0 — 1 — 2` 的相邻关系（可计算版本）。 -/
def path3Adj (i j : Fin 3) : Bool :=
  decide (i = 0 ∧ j = 1) || decide (i = 1 ∧ j = 0) ||
    decide (i = 1 ∧ j = 2) || decide (i = 2 ∧ j = 1)

/-- 三点路径 `0 — 1 — 2` 的诱导子图 `S ↦ (S, E ∩ (S × S))` 上的连通分量标号。

* 中点 `1 ∈ S` 时，`0` 与 `2` 都经由 `1` 与 `S` 中每个点相连，标号恒为 `1`；
* `1 ∉ S` 时诱导子图没有边，`0` 与 `2` 各自孤立，标号为 `10`、`12`。

（只对 `v ∈ S` 有意义；`v ∉ S` 时的占位值不影响任何陈述。） -/
def compId (S : Finset (Fin 3)) (v : Fin 3) : ℕ :=
  if 1 ∈ S then (if v ∈ S then 1 else 0)
  else if v = 0 then 10 else if v = 2 then 12 else 0

/-- `S` 中顶点的连通分量个数（按 `compId` 的标签去重计数）。 -/
def compCount (S : Finset (Fin 3)) : ℕ := (S.image (fun v => compId S v)).card

/-- `compId` 确实尊重诱导子图的边：`S` 内相邻的两点标号相同。 -/
theorem compId_adj :
    ∀ (S : Finset (Fin 3)) (i j : Fin 3),
      path3Adj i j = true → i ∈ S → j ∈ S → compId S i = compId S j := by
  decide

/-- 删去中点 `b = 1` 后剩下的点集正好是 `{a, c} = {0, 2}`。 -/
theorem erase_mid : (Finset.univ.erase 1 : Finset (Fin 3)) = {0, 2} := by
  decide

/-- **G1-2**：三点路径 `a — b — c`（位置 `0 — 1 — 2`），旧读数（全图的连通分量）
把 `a` 与 `c` 合在一起；先删去中点 `b` 再在诱导子图上算，`a` 与 `c` 被分开。
同时顶点数 `3 → 2`、连通分量数 `1 → 2`。 -/
theorem g1_component_split :
    compId (Finset.univ : Finset (Fin 3)) 0 = compId Finset.univ 2 ∧
      compId ({0, 2} : Finset (Fin 3)) 0 ≠ compId ({0, 2} : Finset (Fin 3)) 2 ∧
      compCount (Finset.univ : Finset (Fin 3)) = 1 ∧
      compCount ({0, 2} : Finset (Fin 3)) = 2 ∧
      (Finset.univ : Finset (Fin 3)).card = 3 := by
  decide

/-- 同一事实的“只在保留点上比较”版本：旧读数限制到保留点 `{a, c}` 后仍合并 `a, c`，
而新的（删点后重算的）连通性读数把它们分开。 -/
theorem g1_component_split_witness :
    (compId (Finset.univ : Finset (Fin 3)) 0 = compId Finset.univ 2) ∧
      compId ((Finset.univ.erase 1 : Finset (Fin 3))) 0 ≠
        compId (Finset.univ.erase 1 : Finset (Fin 3)) 2 := by
  decide

end G1

/-! ## G2：有向 `n` 环的锚点——可行旋转数 `n → 1`，位置角色数 `1 → n` -/

section G2

/-- 有向 `n` 环上的旋转（`Fin n` 自带模 `n` 的加法群结构）：`k` 把 `v` 送到 `v + k`。 -/
def rotAct {n : ℕ} [NeZero n] (k v : Fin n) : Fin n := v + k

/-- 只允许旋转的群 `H = ℤ/n` 在位置集 `Fin n` 上的逐点稳定子。 -/
def rotStabs {n : ℕ} [NeZero n] (A : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun k => ∀ v ∈ A, rotAct k v = v)

/-- `v` 在 `Stab(A)` 下的轨道。 -/
def rotOrbitOf {n : ℕ} [NeZero n] (A : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun w => ∃ k ∈ rotStabs A, rotAct k v = w)

/-- 位置角色数：`Stab(A)` 在 `Fin n` 上的轨道数。 -/
def Rcycle {n : ℕ} [NeZero n] (A : Finset (Fin n)) : ℕ :=
  (Finset.univ.image (fun v => rotOrbitOf A v)).card

/-- 无锚点时稳定子是整个旋转群。 -/
theorem rotStabs_empty {n : ℕ} [NeZero n] : rotStabs (∅ : Finset (Fin n)) = Finset.univ := by
  ext k
  simp [rotStabs]

/-- 无锚点时的可行旋转数：`n`。 -/
theorem rotStabs_empty_card {n : ℕ} [NeZero n] : (rotStabs (∅ : Finset (Fin n))).card = n := by
  rw [rotStabs_empty, Finset.card_univ, Fintype.card_fin]

/-- 锚定一个位置后稳定子只剩恒等旋转：`{0}`。 -/
theorem rotStabs_single {n : ℕ} [NeZero n] : rotStabs ({0} : Finset (Fin n)) = {0} := by
  ext k
  simp [rotStabs, rotAct]

/-- 锚定一个位置后的可行旋转数：`1`（原为 `n`）。 -/
theorem rotStabs_single_card {n : ℕ} [NeZero n] :
    (rotStabs ({0} : Finset (Fin n))).card = 1 := by
  rw [rotStabs_single, Finset.card_singleton]

/-- 旋转群在 `Fin n` 上可迁：任意两点由一个旋转相连。 -/
theorem rotAct_surj {n : ℕ} [NeZero n] (v w : Fin n) : ∃ k : Fin n, rotAct k v = w :=
  ⟨w - v, by simp [rotAct, add_sub_cancel]⟩

/-- 无锚点时每个位置都在同一个轨道里，故角色数为 `1`（原为 `1`，全环同角色）。 -/
theorem rotOrbitOf_empty {n : ℕ} [NeZero n] (v : Fin n) :
    rotOrbitOf (∅ : Finset (Fin n)) v = Finset.univ := by
  ext w
  simp only [rotOrbitOf, rotStabs, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro _; trivial
  · intro _
    obtain ⟨k, hk⟩ := rotAct_surj v w
    exact ⟨k, by simp, hk⟩

/-- 无锚点时的位置角色数：`1`。 -/
theorem Rcycle_empty {n : ℕ} [NeZero n] : Rcycle (∅ : Finset (Fin n)) = 1 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, Finset.mem_univ _⟩
  have h : ∀ v : Fin n, rotOrbitOf (∅ : Finset (Fin n)) v = Finset.univ := rotOrbitOf_empty
  unfold Rcycle
  simp only [h]
  rw [Finset.image_const hne Finset.univ, Finset.card_singleton]

/-- 锚定一个位置后轨道退化为单点：每个位置各自成为一个角色。 -/
theorem rotOrbitOf_single {n : ℕ} [NeZero n] (v : Fin n) :
    rotOrbitOf ({0} : Finset (Fin n)) v = {v} := by
  ext w
  simp [rotOrbitOf, rotStabs_single, rotAct, eq_comm]

/-- 锚定一个位置后的位置角色数：`n`（原为 `1`）。 -/
theorem Rcycle_single {n : ℕ} [NeZero n] : Rcycle ({0} : Finset (Fin n)) = n := by
  have h : ∀ v : Fin n, rotOrbitOf ({0} : Finset (Fin n)) v = {v} := rotOrbitOf_single
  unfold Rcycle
  simp only [h]
  rw [Finset.card_image_of_injective _ (fun a b hab => by simpa using hab), Finset.card_univ,
    Fintype.card_fin]

/-- **G2 主定理**：有向 `n` 环（`n ≥ 1`，故含 `n ≥ 2`）只允许旋转。
无锚点时可行旋转数 `n`、位置角色数 `1`；指定一个锚点后可行旋转数降为 `1`、
位置角色数升为 `n`。 -/
theorem g2_cycle_anchor {n : ℕ} [NeZero n] :
    (rotStabs (∅ : Finset (Fin n))).card = n ∧
      Rcycle (∅ : Finset (Fin n)) = 1 ∧
      (rotStabs ({0} : Finset (Fin n))).card = 1 ∧
      Rcycle ({0} : Finset (Fin n)) = n :=
  ⟨rotStabs_empty_card, Rcycle_empty, rotStabs_single_card, Rcycle_single⟩

end G2

end MathlibEnv.V4
