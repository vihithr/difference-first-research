/-
# MathlibEnv.V6.ShortWords

题 D5（`plan_v6/17_V6_联合题书.md` §D5）：**从近交换恢复大部分整行**（优先红队的纸面证明）。

本文件的内容与状态：

* **已机检（第 1 步的计数核心）**
  * `relCount`：给定拉丁表 `L` 与置换 `Q`，相对置换 `Δ_{a,b}` 取到 `Q` 的有序行对
    `(a,b)` 的个数；
  * `relCount_le`：`relCount L Q ≤ N`——固定列 `b`，`a ↦ Δ_{a,b}` 是单射，故每个置换的
    权重 `w(Q) = relCount L Q / N² ≤ 1/N`（「随机 `U` 在任一点均匀」的行对版本）；
  * `bad_mass_le`：第 1 步的平均论证（纯计数）：若坏置换的失败概率都 `> 1/16`，则坏置换
    总质量 `≤ 16ε`，其中 `ε = ∑_{Q} w(Q)·Pr(¬Commute Q U)`。
* **已机检（第 3–5 步中可脱离概率的条件定理，NEW）**——详见 §4：
  * `exists_rowEquiv`：好行在 `G` 中的像与坏行做双射，得到行号到正则子群 `G` 的双射
    `R : Fin N ≃ G`，在好行上与 `L.row` 一致（**行分配**）；
  * `regular_eval_bijective`：正则性（传递 + `|G| = N`）⇒ `g ↦ g y` 是双射；
    `regular_free`：由此得“非恒等元无不动点”；
  * `latinOfRowEquiv`：由行双射 `R` 构造拉丁表（行是 `G` 的元素，列双射由正则作用）；
  * `d5_preserves_good_rows`：好行不变 ⇒ 改的整行数 `≤ N - |A|`；
  * `d5_repair_bound`：在 `N-|A| ≤ 16εN` 与 **`G` 阿贝尔**（显式假设 `hComm`）下，存在
    与 `L` 在全部好行上相同的阿贝尔群同位表，且改整行数 `≤ N-|A| ≤ 16εN`
    （“阿贝尔群同位”经 `comm_iff_abelian_isotope` 由 `commCount = N^4` 转接）；
  * `d5_non_group_needs_two_rows`：只改至多一行时，群同位表与原表相同——故非群同位表
    至少需改两行（最后一行被其余行逐列决定）。
* **仍为外部/未机检的部件**
  * `ShortWordUnique`：第 2 步「短词唯一性」的显式陈述（长度 ≤ 6 的乘积词若在一点相等
    则处处相等）——**外部假设**，本文件未证明；
  * `d5_repair_bound` 的 `hComm`（第 4 步“中心化子超过半群 ⇒ 阿贝尔”的概率论证）与
    `htrans`/`hcard`（第 2–3 步把 `Q_i` 全部放进一个正则群 `G`）；这些都由第 2–4 步的
    概率论证给出，**未机检**；
  * `D5RepairStatement`：含“非任何群同位”性格检查的候选主定理，仍是登记用的未证命题。

**PARTIAL 说明**：第 2 步的「随机 `U` 同时与所有字母交换的概率 `≥ 1-6/16 > 1/2`」与轨道传播、
第 4 步的中心化子论证仍未形式化；本文件只把它们的**结论**（存在正则阿贝尔 `G`、
好行在 `G` 中、`N-|A| ≤ 16εN`）作为显式假设，并机检了其余全部推论链。

本文件不含占位证明，也不使用非安全特性。
-/
import MathlibEnv.V6.Core

open Finset
open scoped BigOperators

namespace MathlibEnv.V6

open MathlibEnv.V5

/- 本文件的条件定理部分用经典可判定性（`G : Subgroup ...` 的子类型需要 `Fintype`）。 -/
attribute [local instance] Classical.propDecidable

/-! ## 1. 相对置换的行对计数：单点质量界 -/

section RelCount

variable {N : ℕ}

/-- 相对置换 `Q` 的有序行对计数：`#{(a,b) : Δ_{a,b} = Q}`。 -/
noncomputable def relCount (L : Latin N) (Q : Equiv.Perm (Fin N)) : ℕ :=
  (Finset.univ.filter (fun p : Fin N × Fin N => L.delta p.1 p.2 = Q)).card

/-- 第 1 步的「单点质量」界：任一置换作为相对置换出现的行对数 `≤ N`
（固定列 `b`，`a ↦ Δ_{a,b}` 单射），故权重 `≤ 1/N`。 -/
theorem relCount_le (L : Latin N) (hN : 0 < N) (Q : Equiv.Perm (Fin N)) :
    relCount L Q ≤ N := by
  classical
  have hcard : relCount L Q =
      Fintype.card {p : Fin N × Fin N // L.delta p.1 p.2 = Q} := by
    rw [relCount, Fintype.card_subtype]
  rw [hcard]
  have hinj : Function.Injective
      (fun p : {p : Fin N × Fin N // L.delta p.1 p.2 = Q} => p.1.2) := by
    intro p p' hb
    have hb' : p.1.2 = p'.1.2 := hb
    have hdelta : L.delta p.1.1 p.1.2 = L.delta p'.1.1 p'.1.2 := by rw [p.2, p'.2]
    have hrow : L.row p.1.1 = L.row p'.1.1 := by
      rw [Latin.delta, Latin.delta] at hdelta
      rw [hb'] at hdelta
      have hmul := congrArg (fun z : Equiv.Perm (Fin N) => z * L.row p'.1.2) hdelta
      simpa [mul_assoc] using hmul
    have ha : p.1.1 = p'.1.1 := by
      have hy : L.row p.1.1 ⟨0, hN⟩ = L.row p'.1.1 ⟨0, hN⟩ := by rw [hrow]
      exact (L.col ⟨0, hN⟩).1 hy
    exact Subtype.ext (Prod.ext ha hb')
  calc Fintype.card {p : Fin N × Fin N // L.delta p.1 p.2 = Q}
      ≤ Fintype.card (Fin N) := Fintype.card_le_of_injective _ hinj
    _ = N := Fintype.card_fin N

end RelCount

/-! ## 2. 第 1 步的平均论证（坏置换的总质量 `≤ 16ε`） -/

section BadMass

/-- 第 1 步的平均论证（纯计数）：`w` 是候选置换上的非负权重，`f Q` 是「`Q` 与随机 `U`
不交换」的概率（非负）。若坏置换（`f Q > 1/16`）都满足 `f Q > 1/16`，则坏置换总质量
不超过 `16 ε`，其中 `ε = ∑ Q, w Q * f Q`。 -/
theorem bad_mass_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (w f : ι → ℚ) (B : ι → Prop) [DecidablePred B]
    (hw : ∀ i, 0 ≤ w i) (hf0 : ∀ i, 0 ≤ f i)
    (hf : ∀ i, B i → 1 / 16 < f i)
    (ε : ℚ) (hε : ∑ i, w i * f i ≤ ε) :
    ∑ i ∈ Finset.univ.filter B, w i ≤ 16 * ε := by
  have hstep : ∀ i ∈ Finset.univ.filter B, w i ≤ 16 * (w i * f i) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    have hfi := hf i hi.2
    have hwi := hw i
    nlinarith
  have h1 : ∑ i ∈ Finset.univ.filter B, w i ≤ ∑ i ∈ Finset.univ.filter B, 16 * (w i * f i) :=
    Finset.sum_le_sum hstep
  have h2 : ∑ i ∈ Finset.univ.filter B, 16 * (w i * f i) =
      16 * ∑ i ∈ Finset.univ.filter B, w i * f i := by
    rw [Finset.mul_sum]
  have h3 : ∑ i ∈ Finset.univ.filter B, w i * f i ≤ ∑ i, w i * f i := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
    intro i _ _
    exact mul_nonneg (hw i) (hf0 i)
  calc ∑ i ∈ Finset.univ.filter B, w i
      ≤ ∑ i ∈ Finset.univ.filter B, 16 * (w i * f i) := h1
    _ = 16 * ∑ i ∈ Finset.univ.filter B, w i * f i := h2
    _ ≤ 16 * ∑ i, w i * f i := by
        exact mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ ≤ 16 * ε := by
        exact mul_le_mul_of_nonneg_left hε (by norm_num)

end BadMass

/-! ## 3. D5 的显式命题（PARTIAL：未机检） -/

section Statements

/-- 「改至多 `k` 个整行」：存在行集 `S`（`|S| ≤ k`），使新表 `L'` 与 `L` 在 `S` 外逐行相同
（列标号与输出标号不动）。 -/
def RowsEditAtMost {N : ℕ} (L L' : Latin N) (k : ℕ) : Prop :=
  ∃ S : Finset (Fin N), S.card ≤ k ∧ ∀ a, a ∉ S → L.row a = L'.row a

/-- 第 2 步「短词唯一性」的显式陈述（**外部假设，本文件未机检**）：
`A` 为一族置换（含逆封闭），任何长度 `≤ 6` 的 `A`-乘积词若在某一点相等，则处处相等。 -/
def ShortWordUnique {N : ℕ} (A : Finset (Equiv.Perm (Fin N))) : Prop :=
  (∀ g ∈ A, g⁻¹ ∈ A) ∧
    ∀ w1 w2 : List (Equiv.Perm (Fin N)),
      (∀ g ∈ w1, g ∈ A) → (∀ g ∈ w2, g ∈ A) →
        w1.length ≤ 6 → w2.length ≤ 6 →
          (∃ z : Fin N, w1.prod z = w2.prod z) → w1.prod = w2.prod

/-- D5 候选主定理的显式量词（`ε = 1-p ≤ 1/128` ⇒ 改 `≤ 16εN` 个整行得到阿贝尔群同位表；
输出标号与列标号保持）。**PARTIAL：本命题未机检**，缺第 2–5 步（见模块说明）。 -/
def D5RepairStatement (N : ℕ) : Prop :=
  0 < N → ∀ L : Latin N,
    (1 - (commCount L : ℚ) / (N : ℚ) ^ 4 ≤ 1 / 128) →
      ∃ L' : Latin N, IsAbelianIsotope L' ∧
        ∃ k : ℕ, (k : ℚ) ≤ 16 * (1 - (commCount L : ℚ) / (N : ℚ) ^ 4) * (N : ℚ) ∧
          RowsEditAtMost L L' k

end Statements

/-! ## 4. D5 第 3–5 步：可脱离概率的**条件定理**（NEW，已证）

本节把题书 §D5 第 3–5 步中不依赖概率的部分做成条件定理：

* 设定（全部在 `Fin N` 的置换上，`N ≥ 2`）：`L : Latin N` 是给定拉丁表；`G` 是
  `Equiv.Perm (Fin N)` 的子群，满足 **正则性条件** `htrans`（`G` 在 `Fin N` 上传递）与
  `hcard : |G| = N`；好行集 `A : Finset (Fin N)` 满足 `∀ i ∈ A, L.row i ∈ G`。
* `latinOfRowEquiv`：若 `R : Fin N ≃ G` 把行号双射到 `G` 的元素，则 `row i := R i`
  是拉丁表（行是置换；列双射由 `regular_eval_bijective`：`g ↦ g y` 是 `G ≃ Fin N`）。
* `d5_preserves_good_rows`：若 `L'` 在好行上与 `L` 相同，则改的整行数 `≤ N - |A|`
  （取 `S = Aᶜ`）。
* `d5_repair_bound`（条件版）：`N - |A| ≤ 16εN` 且 **`G` 阿贝尔**（`hComm`，书里由第 4 步
  概率论证给出）时，存在阿贝尔群同位表 `L'` 与 `L` 在全部好行上相同，且改整行数
  `≤ N - |A| ≤ 16εN`。“阿贝尔群同位”用
  `MathlibEnv.V5.comm_iff_abelian_isotope`：`G` 阿贝尔 ⇒ 全部相对置换交换 ⇒
  `commCount L' = N^4`。
* `d5_non_group_needs_two_rows`：若 `L'` 是阿贝尔群同位表且只在至多一行上可能与 `L` 不同，
  则 `L` 本身也是群同位表（拉丁表中最后一行被其余行逐列决定）。

**仍为外部假设的部件**：`ShortWordUnique`（第 2 步随机置换计数：短词唯一性 →
`Q_i ∈ G` 的好行集合与正则群 `G` 的生成，未机检）与 `d5_repair_bound` 的 `hComm`
（第 4 步“中心化子超过半群 ⇒ 阿贝尔”，未机检）。`D5RepairStatement` 仍是登记用的
未证命题；“非任何群同位”这一步（第 5 步的性格检查）仍未机检。 -/

section Conditional

variable {N : ℕ} [NeZero N]

/-- 有限集合的补集基数：`#{i : Fin N // i ∉ A} = N - |A|`。 -/
theorem card_compl_fin (A : Finset (Fin N)) :
    Fintype.card {i : Fin N // i ∉ A} = N - A.card := by
  rw [Fintype.card_subtype]
  rw [show (Finset.univ.filter (fun i : Fin N => i ∉ A)) = Finset.univ \ A by
    ext i; simp]
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

/-- 子群的子集补集基数：`#{g : G // g ∉ s} = |G| - |s|`。 -/
theorem card_compl_subgroup (G : Subgroup (Equiv.Perm (Fin N))) (s : Finset G) :
    Fintype.card {g : G // g ∉ s} = Fintype.card G - s.card := by
  rw [Fintype.card_subtype]
  rw [show (Finset.univ.filter (fun g : G => g ∉ s)) = Finset.univ \ s by
    ext g; simp]
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]

/-- 拉丁表由行决定（`col` 是 Prop 值，证明无关）。 -/
theorem latin_ext {N : ℕ} {L L' : Latin N} (h : L.row = L'.row) : L = L' := by
  rcases L with ⟨r, c⟩
  rcases L' with ⟨r', c'⟩
  dsimp only at h
  subst h
  exact congrArg (fun c => (⟨r, c⟩ : Latin N)) (Subsingleton.elim c c')

/-- 拉丁表的各行互不相同（列双射给出）。 -/
theorem latin_row_injective (L : Latin N) (hN : 0 < N) : Function.Injective L.row := by
  intro a b hab
  by_contra hne
  have h := (L.col ⟨0, hN⟩).1 (show L.row a ⟨0, hN⟩ = L.row b ⟨0, hN⟩ by rw [hab])
  exact hne h

/-- 正则性中的“单点求值双射”：`G` 传递且 `|G| = N` 时，`g ↦ g y` 是 `G ≃ Fin N`。 -/
theorem regular_eval_bijective (G : Subgroup (Equiv.Perm (Fin N)))
    (htrans : ∀ y z : Fin N, ∃ g : G, (g : Equiv.Perm (Fin N)) y = z)
    (hcard : Fintype.card G = N) (y : Fin N) :
    Function.Bijective (fun g : G => (g : Equiv.Perm (Fin N)) y) := by
  have hsurj : Function.Surjective (fun g : G => (g : Equiv.Perm (Fin N)) y) :=
    fun z => htrans y z
  exact (Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨hsurj, by rw [hcard, Fintype.card_fin]⟩

/-- 正则性的另一面：没有非平凡元素固定任一点（由传递 + `|G| = N` 推出）。 -/
theorem regular_free (G : Subgroup (Equiv.Perm (Fin N)))
    (htrans : ∀ y z : Fin N, ∃ g : G, (g : Equiv.Perm (Fin N)) y = z)
    (hcard : Fintype.card G = N) (g : G)
    (hg : ∀ y, (g : Equiv.Perm (Fin N)) y = y) : g = 1 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  let y : Fin N := ⟨0, hN⟩
  have hb := regular_eval_bijective G htrans hcard y
  have h1 : (fun g : G => (g : Equiv.Perm (Fin N)) y) g = (fun g : G => (g : Equiv.Perm (Fin N)) y) 1 := by
    simp [hg y]
  exact hb.1 h1

/-- 由“行号 ↔ `G` 的双射”给出的拉丁表：行是 `G` 的元素，列双射由正则作用。 -/
noncomputable def latinOfRowEquiv (G : Subgroup (Equiv.Perm (Fin N)))
    (htrans : ∀ y z : Fin N, ∃ g : G, (g : Equiv.Perm (Fin N)) y = z)
    (hcard : Fintype.card G = N) (R : Fin N ≃ G) : Latin N where
  row i := (R i : Equiv.Perm (Fin N))
  col y := by
    have hbij := regular_eval_bijective G htrans hcard y
    have hcomp : (fun i : Fin N => (R i : Equiv.Perm (Fin N)) y) =
        (fun g : G => (g : Equiv.Perm (Fin N)) y) ∘ R := rfl
    rw [hcomp]
    exact hbij.comp R.bijective

/-- `latinOfRowEquiv` 的行就是双射 `R` 的值。 -/
theorem latinOfRowEquiv_row (G : Subgroup (Equiv.Perm (Fin N)))
    (htrans : ∀ y z : Fin N, ∃ g : G, (g : Equiv.Perm (Fin N)) y = z)
    (hcard : Fintype.card G = N) (R : Fin N ≃ G) (i : Fin N) :
    (latinOfRowEquiv G htrans hcard R).row i = (R i : Equiv.Perm (Fin N)) := rfl

/-- 行分配引理：好行（`A`）上的行置换落在 `G` 中且互不相同，则存在行号到 `G` 的双射
`R`（即把坏行一一配给 `G` 中剩余的元素），且 `R` 在好行上与 `L.row` 相同。 -/
theorem exists_rowEquiv (G : Subgroup (Equiv.Perm (Fin N)))
    (Q : Fin N → Equiv.Perm (Fin N)) (A : Finset (Fin N))
    (hA : ∀ i ∈ A, Q i ∈ G)
    (hinjA : Set.InjOn Q (↑A : Set (Fin N)))
    (hcard : Fintype.card G = N) :
    ∃ R : Fin N ≃ G, ∀ i ∈ A, (R i : Equiv.Perm (Fin N)) = Q i := by
  classical
  -- 好行在 `G` 中的像
  let fA : {i : Fin N // i ∈ A} → G := fun i => ⟨Q i.1, hA i.1 i.2⟩
  let sA : Finset G := A.attach.image fA
  have hfAinj : Function.Injective fA := by
    intro i j hij
    have hQ : Q i.1 = Q j.1 := Subtype.ext_iff.mp hij
    exact Subtype.ext (hinjA i.2 j.2 hQ)
  have hsAcard : sA.card = A.card := by
    rw [show sA = A.attach.image fA from rfl, Finset.card_image_of_injOn]
    · rw [Finset.card_attach]
    · intro i _ j _ hij
      exact hfAinj hij
  have hcardBad : Fintype.card {i : Fin N // i ∉ A} = Fintype.card {g : G // g ∉ sA} := by
    rw [card_compl_fin, card_compl_subgroup, hsAcard, hcard]
  let eBad : {i : Fin N // i ∉ A} ≃ {g : G // g ∉ sA} := Fintype.equivOfCardEq hcardBad
  let φ : Fin N → G := fun i =>
    if h : i ∈ A then fA ⟨i, h⟩ else (eBad ⟨i, h⟩ : G)
  have hφgood : ∀ (i : Fin N) (h : i ∈ A), φ i = fA ⟨i, h⟩ := by
    intro i h
    show (if h' : i ∈ A then fA ⟨i, h'⟩ else (eBad ⟨i, h'⟩ : G)) = fA ⟨i, h⟩
    rw [dite_eq_left h]
  have hφbad : ∀ (i : Fin N) (h : i ∉ A), φ i = (eBad ⟨i, h⟩ : G) := by
    intro i h
    show (if h' : i ∈ A then fA ⟨i, h'⟩ else (eBad ⟨i, h'⟩ : G)) = (eBad ⟨i, h⟩ : G)
    rw [dite_eq_right h]
  have hmemA : ∀ i : {i : Fin N // i ∈ A}, fA i ∈ sA := by
    intro i
    show fA i ∈ A.attach.image fA
    exact Finset.mem_image.mpr ⟨i, Finset.mem_attach _ _, rfl⟩
  have hφinj : Function.Injective φ := by
    intro i j hij
    by_cases hi : i ∈ A
    · by_cases hj : j ∈ A
      · have hfe : fA ⟨i, hi⟩ = fA ⟨j, hj⟩ := by
          rw [← hφgood i hi, ← hφgood j hj]
          exact hij
        have hsub : (⟨i, hi⟩ : {i : Fin N // i ∈ A}) = ⟨j, hj⟩ := hfAinj hfe
        exact congrArg Subtype.val hsub
      · exfalso
        have hmem : fA ⟨i, hi⟩ ∈ sA := hmemA ⟨i, hi⟩
        have hnmem : (eBad ⟨j, hj⟩ : G) ∉ sA := (eBad ⟨j, hj⟩).2
        rw [hφgood i hi, hφbad j hj] at hij
        exact hnmem (hij ▸ hmem)
    · by_cases hj : j ∈ A
      · exfalso
        have hmem : fA ⟨j, hj⟩ ∈ sA := hmemA ⟨j, hj⟩
        have hnmem : (eBad ⟨i, hi⟩ : G) ∉ sA := (eBad ⟨i, hi⟩).2
        rw [hφbad i hi, hφgood j hj] at hij
        exact hnmem (hij.symm ▸ hmem)
      · have hsub : (⟨i, hi⟩ : {i : Fin N // i ∉ A}) = ⟨j, hj⟩ := by
          apply eBad.injective
          exact Subtype.ext (by rw [hφbad i hi, hφbad j hj] at hij; exact hij)
        exact congrArg Subtype.val hsub
  have hφsurj : Function.Surjective φ := by
    intro g
    by_cases hg : g ∈ sA
    · have hg' : g ∈ A.attach.image fA := hg
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hg'
      exact ⟨i.1, by rw [hφgood i.1 i.2, hi]⟩
    · obtain ⟨j, hj⟩ := eBad.surjective ⟨g, hg⟩
      refine ⟨j.1, ?_⟩
      rw [hφbad j.1 j.2]
      exact congrArg Subtype.val hj
  refine ⟨Equiv.ofBijective φ ⟨hφinj, hφsurj⟩, ?_⟩
  intro i hi
  show (φ i : Equiv.Perm (Fin N)) = Q i
  rw [hφgood i hi]

/-- 第 5 步的“好行保持”计数：`L'` 与 `L` 在 `A` 上逐行相同 ⇒ 只需改 `≤ N - |A|` 个整行。 -/
theorem d5_preserves_good_rows (L L' : Latin N) (A : Finset (Fin N))
    (h : ∀ i ∈ A, L.row i = L'.row i) : RowsEditAtMost L L' (N - A.card) := by
  refine ⟨Finset.univ \ A, ?_, ?_⟩
  · rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  · intro i hi
    apply h
    by_contra hA
    exact hi (by simp [hA])

/-- **D5 条件主定理**（第 3–5 步中可脱离概率的部分）：在正则群 `G`、好行集 `A`、
坏行数界 `N - |A| ≤ 16εN` 与 **`G` 阿贝尔** 的条件下，存在与 `L` 在全部好行上相同的
阿贝尔群同位拉丁表，且改的整行数 `≤ N - |A| ≤ 16εN`。 -/
theorem d5_repair_bound (G : Subgroup (Equiv.Perm (Fin N)))
    (htrans : ∀ y z : Fin N, ∃ g : G, (g : Equiv.Perm (Fin N)) y = z)
    (hcard : Fintype.card G = N)
    (hComm : ∀ g h : G, Commute (g : Equiv.Perm (Fin N)) (h : Equiv.Perm (Fin N)))
    (L : Latin N) (A : Finset (Fin N))
    (hA : ∀ i ∈ A, L.row i ∈ G)
    (hbad : ((N - A.card : ℕ) : ℚ) ≤
      16 * (1 - (commCount L : ℚ) / (N : ℚ) ^ 4) * (N : ℚ)) :
    ∃ L' : Latin N, IsAbelianIsotope L' ∧
      (∀ i ∈ A, L'.row i = L.row i) ∧
        ∃ k : ℕ, (k : ℚ) ≤ 16 * (1 - (commCount L : ℚ) / (N : ℚ) ^ 4) * (N : ℚ) ∧
          RowsEditAtMost L L' k := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨R, hR⟩ :=
    exists_rowEquiv G L.row A hA
      (fun i _ j _ h => latin_row_injective L hN h) hcard
  let L' : Latin N := latinOfRowEquiv G htrans hcard R
  have hrow : ∀ i, L'.row i = (R i : Equiv.Perm (Fin N)) := fun i => rfl
  have hgood : ∀ i ∈ A, L'.row i = L.row i := by
    intro i hi
    rw [hrow]
    exact hR i hi
  have htotal : commCount L' = N ^ 4 := by
    refine MathlibEnv.V5.commCount_eq_total_of_all_commute L' (fun a b c d => ?_)
    have h1 : L'.delta a b = (((R a) * (R b)⁻¹ : G) : Equiv.Perm (Fin N)) := by
      rw [Latin.delta, hrow, hrow, ← Subgroup.coe_inv, ← Subgroup.coe_mul]
    have h2 : L'.delta c d = (((R c) * (R d)⁻¹ : G) : Equiv.Perm (Fin N)) := by
      rw [Latin.delta, hrow, hrow, ← Subgroup.coe_inv, ← Subgroup.coe_mul]
    rw [h1, h2]
    exact hComm _ _
  have hiso : IsAbelianIsotope L' :=
    (MathlibEnv.V5.comm_iff_abelian_isotope hN L').mp htotal
  exact ⟨L', hiso, hgood, N - A.card, hbad,
    d5_preserves_good_rows L L' A (fun i hi => (hgood i hi).symm)⟩

/-! ### 4.1 余力：非群同位表至少需改两行 -/

/-- 双射的“删去一个点后的像”等于“像的删去一个点”。 -/
theorem image_erase_of_bijective {N : ℕ} (f : Fin N → Fin N)
    (hf : Function.Bijective f) (a : Fin N) :
    (Finset.univ.erase a).image f = Finset.univ.erase (f a) := by
  ext z
  rw [Finset.mem_image]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨x, hxa, hfx⟩ hza
    exact hxa (hf.1 (hfx.trans hza))
  · intro hz
    obtain ⟨x, hx⟩ := hf.2 z
    refine ⟨x, ?_, hx⟩
    intro hxa
    exact hz (by rw [← hx, hxa])

/-- 删去一个点后相等 ⇒ 被删的点相等。 -/
theorem erase_univ_injective {N : ℕ} {x y : Fin N}
    (h : (Finset.univ.erase x : Finset (Fin N)) = Finset.univ.erase y) : x = y := by
  by_contra hne
  have hxmem : x ∈ (Finset.univ.erase y : Finset (Fin N)) := by
    rw [Finset.mem_erase]
    exact ⟨hne, Finset.mem_univ _⟩
  rw [← h] at hxmem
  rw [Finset.mem_erase] at hxmem
  exact hxmem.1 rfl

/-- **非群同位表至少需改两行**：若 `L'` 是阿贝尔群同位表，且只在至多一个整行上与 `L`
可能不同，则 `L` 本身也是阿贝尔群同位表。等价地，从非群同位表改到群同位表至少改两行。 -/
theorem d5_non_group_needs_two_rows (L L' : Latin N) (hN : 0 < N)
    (hgrp : IsAbelianIsotope L')
    (hchange : ∃ S : Finset (Fin N), S.card ≤ 1 ∧ ∀ a, a ∉ S → L.row a = L'.row a) :
    IsAbelianIsotope L := by
  obtain ⟨S, hScard, hRow⟩ := hchange
  have hLeq : L = L' := by
    have hrowEq : ∀ a, L.row a = L'.row a := by
      intro a
      by_cases ha : a ∈ S
      · -- `S ⊆ {a}`：至多一行不同，故其余行列双射后只剩它
        have hSsub : S ⊆ {a} := by
          intro b hb
          rw [Finset.mem_singleton]
          by_contra hne
          have h2 : 2 ≤ S.card := by
            have hsub : ({a, b} : Finset (Fin N)) ⊆ S := by
              intro x hx
              rw [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact ha
              · exact hb
            have hc := Finset.card_le_card hsub
            rwa [Finset.card_pair (Ne.symm hne)] at hc
          omega
        refine Equiv.ext (fun y => ?_)
        have himg : (Finset.univ.erase a).image (fun x => L.row x y) =
            (Finset.univ.erase a).image (fun x => L'.row x y) := by
          apply Finset.image_congr
          intro x hx
          rw [Finset.mem_coe] at hx
          rw [Finset.mem_erase] at hx
          have hxS : x ∉ S := fun hxS => hx.1 (by simpa using hSsub hxS)
          exact congrArg (fun e : Equiv.Perm (Fin N) => e y) (hRow x hxS)
        rw [image_erase_of_bijective (fun x => L.row x y) (L.col y) a,
          image_erase_of_bijective (fun x => L'.row x y) (L'.col y) a] at himg
        exact erase_univ_injective himg
      · exact hRow a ha
    exact latin_ext (funext hrowEq)
  rw [hLeq]
  exact hgrp

end Conditional

end MathlibEnv.V6
