/-
# MathlibEnv.Track5a —— C5 硬染色 / 软覆盖 / OR-积色数

对应总规划 Track 5 的 T5.1 与 T5.2。

* T5.1：C5 的非传递容差（存在距离 2 的三点）、`χ(C5) = 3`、任意合法三色硬染色下
  均匀分布的像熵恰为 `log₂5 - 4/5`、5 个极大独立集各权 `1/2` 构成总权 `5/2` 的软覆盖，
  且 `log₂(5/2) < log₂5 - 4/5`。
* T5.2：C5 二次 OR-积（顶点 `Fin 5 × Fin 5`，相邻当且仅当行相邻或列相邻）满足
  `χ(C5 ∨ C5) = 8`：下界用「每行至少 3 色、每色至多占 2 行、双重计数 15 ≤ 2k」，
  上界给出显式的 8-染色表。

顶点统一取 `Fin 5`，边集用显式模 5 运算定义，不引入 `SimpleGraph`。
-/
import MathlibEnv.Common

open Finset
open scoped BigOperators

namespace MathlibEnv.Track5a

/-! ## 0. C5 与 OR-积的组合定义 -/

/-- C5 的邻接关系：两个顶点相差 ±1（模 5）。 -/
abbrev Adj (i j : Fin 5) : Prop :=
  (i.val + 1) % 5 = j.val % 5 ∨ (j.val + 1) % 5 = i.val % 5

/-- C5 上的独立集：集合内任意两点都不邻接。 -/
abbrev IsIndep (A : Finset (Fin 5)) : Prop := ∀ i ∈ A, ∀ j ∈ A, ¬ Adj i j

/-- 极大独立集：独立，且不被任何更大的独立集真包含。 -/
abbrev IsMaxIndep (A : Finset (Fin 5)) : Prop :=
  IsIndep A ∧ ∀ B : Finset (Fin 5), IsIndep B → A ⊆ B → B ⊆ A

/-- C5 的合法染色：相邻顶点颜色不同。 -/
abbrev ProperColoring {k : ℕ} (c : Fin 5 → Fin k) : Prop := ∀ i j, Adj i j → c i ≠ c j

/-- C5 二次 OR-积的邻接关系：行相邻或列相邻。 -/
abbrev AdjOR (p q : Fin 5 × Fin 5) : Prop := Adj p.1 q.1 ∨ Adj p.2 q.2

/-- OR-积的合法染色。 -/
abbrev ProperColoringOR {k : ℕ} (c : Fin 5 × Fin 5 → Fin k) : Prop :=
  ∀ p q, AdjOR p q → c p ≠ c q

/-! ## 1. 基本有限事实 -/

/-- C5 的独立集大小至多 2（最大独立集恰是距离 2 的点对）。 -/
theorem indep_card_le_two : ∀ A : Finset (Fin 5), IsIndep A → A.card ≤ 2 := by decide

/-- C5 中任意三个互不相同的顶点必含一对相邻顶点。 -/
theorem three_vertices_adj (i j l : Fin 5) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    Adj i j ∨ Adj j l ∨ Adj i l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all [Adj]

/-! ## 2. T5.1.1 非传递容差 -/

/-- **T5.1.1**：C5 上存在三点 `i, j, l`，`i` 与 `j` 不相邻、`j` 与 `l` 不相邻，
但 `i` 与 `l` 相邻 —— 非相邻关系不传递。 -/
theorem exists_nontransitive_adj :
    ∃ i j l : Fin 5, ¬ Adj i j ∧ ¬ Adj j l ∧ Adj i l :=
  ⟨0, 2, 4, by decide, by decide, by decide⟩

/-! ## 3. T5.1.2 `χ(C5) = 3` -/

/-- 奇环 C5 不可用至多两种颜色合法染色：合法染色的颜色取值至少 3 个。 -/
theorem proper_image_card_ge_three {K : Type*} [DecidableEq K] (d : Fin 5 → K)
    (hd : ∀ i j : Fin 5, Adj i j → d i ≠ d j) :
    3 ≤ (Finset.univ.image d).card := by
  classical
  set s : Finset K := Finset.univ.image d with hs
  by_contra hge
  have hcard : s.card ≤ 2 := by omega
  have hmem : ∀ k : Fin 5, d k ∈ s := fun k => by
    rw [hs]
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  have h01 : d 0 ≠ d 1 := hd 0 1 (by decide)
  -- 颜色只能取 `d 0` 与 `d 1` 两个值
  have key : ∀ x ∈ s, x = d 0 ∨ x = d 1 := by
    intro x hx
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hx0, hx1⟩ := hcon
    rw [hs] at hx
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hx
    have hsub : ({d 0, d 1, d t} : Finset K) ⊆ s := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz | hz
      · rw [hz]; exact hmem 0
      · rw [hz]; exact hmem 1
      · rw [hz]; exact hmem t
    have h3 : 2 < ({d 0, d 1, d t} : Finset K).card := by
      rw [Finset.two_lt_card_iff]
      exact ⟨d 0, d 1, d t, by simp, by simp, by simp, h01, Ne.symm hx0, Ne.symm hx1⟩
    have hle : ({d 0, d 1, d t} : Finset K).card ≤ s.card := Finset.card_le_card hsub
    omega
  -- 沿 5-圈推出 `d 2 = d 0`、`d 3 = d 1`、`d 4 = d 0`，与 `d 4 ≠ d 0` 矛盾
  have h2 : d 2 = d 0 := by
    rcases key (d 2) (hmem 2) with h | h
    · exact h
    · exact absurd h.symm (hd 1 2 (by decide))
  have h3 : d 3 = d 1 := by
    rcases key (d 3) (hmem 3) with h | h
    · exact absurd (h2.trans h.symm) (hd 2 3 (by decide))
    · exact h
  have h4 : d 4 = d 0 := by
    rcases key (d 4) (hmem 4) with h | h
    · exact h
    · exact absurd (h3.trans h.symm) (hd 3 4 (by decide))
  exact (hd 4 0 (by decide)) h4

/-- **T5.1.2**：C5 不存在 2-染色。 -/
theorem no_two_coloring : ¬ ∃ c : Fin 5 → Fin 2, ProperColoring c := by
  rintro ⟨c, hc⟩
  have h3 : 3 ≤ (Finset.univ.image c).card := proper_image_card_ge_three c hc
  have hle : (Finset.univ.image c).card ≤ 2 := by
    calc (Finset.univ.image c).card ≤ (Finset.univ : Finset (Fin 2)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = 2 := by simp
  omega

/-- **T5.1.2**：C5 的显式 3-染色 `0 ↦ 0, 1 ↦ 1, 2 ↦ 0, 3 ↦ 1, 4 ↦ 2`。 -/
theorem exists_three_coloring : ∃ c : Fin 5 → Fin 3, ProperColoring c :=
  ⟨![0, 1, 0, 1, 2], by decide⟩

/-- **T5.1.2**：`χ(C5) = 3`（下界 3 与上界 3 合并表述）。 -/
theorem chi_C5_eq_three :
    ¬ (∃ c : Fin 5 → Fin 2, ProperColoring c) ∧ ∃ c : Fin 5 → Fin 3, ProperColoring c :=
  ⟨no_two_coloring, exists_three_coloring⟩

/-! ## 4. T5.1.3 硬染色下像分布的熵 -/

/-- 颜色类：所有取颜色 `y` 的顶点。 -/
def colorClass {k : ℕ} (c : Fin 5 → Fin k) (y : Fin k) : Finset (Fin 5) :=
  Finset.univ.filter (fun x => c x = y)

/-- 颜色类是独立集。 -/
theorem colorClass_indep {k : ℕ} (c : Fin 5 → Fin k) (hc : ProperColoring c) (y : Fin k) :
    IsIndep (colorClass c y) := by
  intro i hi j hj hadj
  simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  exact (hc i j hadj) (hi.trans hj.symm)

/-- 颜色类大小至多 2。 -/
theorem colorClass_card_le_two {k : ℕ} (c : Fin 5 → Fin k) (hc : ProperColoring c) (y : Fin k) :
    (colorClass c y).card ≤ 2 :=
  indep_card_le_two _ (colorClass_indep c hc y)

/-- 三色合法染色必然用到全部三种颜色（否则只用了 ≤ 2 种颜色）。 -/
theorem colorClass_nonempty (c : Fin 5 → Fin 3) (hc : ProperColoring c) (y : Fin 3) :
    (colorClass c y).Nonempty := by
  have h3 : 3 ≤ (Finset.univ.image c).card := proper_image_card_ge_three c hc
  have himg : Finset.univ.image c = (Finset.univ : Finset (Fin 3)) := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    simpa using h3
  have hy : y ∈ Finset.univ.image c := by rw [himg]; exact Finset.mem_univ y
  obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hy
  exact ⟨x, by simp [colorClass, hx]⟩

/-- 三色合法染色的每个颜色类大小只能是 1 或 2。 -/
theorem colorClass_card_eq_one_or_two (c : Fin 5 → Fin 3) (hc : ProperColoring c) (y : Fin 3) :
    (colorClass c y).card = 1 ∨ (colorClass c y).card = 2 := by
  have hle := colorClass_card_le_two c hc y
  have hpos : 0 < (colorClass c y).card := Finset.card_pos.mpr (colorClass_nonempty c hc y)
  omega

/-- 三个颜色类的大小之和为 5。 -/
theorem sum_colorClass_card (c : Fin 5 → Fin 3) :
    ∑ y : Fin 3, (colorClass c y).card = 5 := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin 5)))
    (t := (Finset.univ : Finset (Fin 3))) (f := c) (fun x _ => Finset.mem_univ (c x))
  simp only [Finset.card_univ, Fintype.card_fin] at h
  simpa [colorClass] using h.symm

/-- 均匀分布（每个顶点概率 `1/5`）在染色下的前推分布取值：颜色类大小 / 5。 -/
theorem pushforward_uniform_eq (c : Fin 5 → Fin 3) (y : Fin 3) :
    pushforward (fun _ : Fin 5 => (1 / 5 : ℝ)) c y = ((colorClass c y).card : ℝ) / 5 := by
  rw [pushforward, colorClass, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

/-- **T5.1.3（精确值）**：任意合法三色硬染色下，均匀分布像的熵恰为 `log₂5 - 4/5`。 -/
theorem entropy_uniform_pushforward_eq (c : Fin 5 → Fin 3) (hc : ProperColoring c) :
    entropy (pushforward (fun _ : Fin 5 => (1 / 5 : ℝ)) c) = Real.logb 2 5 - 4 / 5 := by
  classical
  set n : Fin 3 → ℕ := fun y => (colorClass c y).card with hn
  have hn12 : ∀ y : Fin 3, n y = 1 ∨ n y = 2 := colorClass_card_eq_one_or_two c hc
  set p : Fin 3 → ℝ := pushforward (fun _ : Fin 5 => (1 / 5 : ℝ)) c with hp
  have hp_eq : ∀ y : Fin 3, p y = (n y : ℝ) / 5 := fun y => pushforward_uniform_eq c y
  set b : Fin 3 → ℝ := fun y => if n y = 1 then 1 else 0 with hb
  set T1 : ℝ := (1 / 5) * Real.logb 2 (1 / 5) with hT1
  set T2 : ℝ := (2 / 5) * Real.logb 2 (2 / 5) with hT2
  have hsum_n : ∑ y : Fin 3, (n y : ℝ) = 5 := by
    exact_mod_cast sum_colorClass_card c
  have hsum_b : ∑ y : Fin 3, b y = 1 := by
    have hpt : ∀ y : Fin 3, (n y : ℝ) + b y = 2 := by
      intro y
      rcases hn12 y with h | h
      · simp [hb, h]
        norm_num
      · simp [hb, h]
    have h6 : ∑ y : Fin 3, ((n y : ℝ) + b y) = 6 := by
      calc ∑ y : Fin 3, ((n y : ℝ) + b y) = ∑ _y : Fin 3, (2 : ℝ) :=
            Finset.sum_congr rfl (fun y _ => hpt y)
        _ = 6 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            norm_num
    have hsplit : ∑ y : Fin 3, ((n y : ℝ) + b y)
        = ∑ y : Fin 3, (n y : ℝ) + ∑ y : Fin 3, b y := by
      simp only [Finset.sum_add_distrib]
    linarith
  have hterm : ∀ y : Fin 3, p y * Real.logb 2 (p y) = T2 + (T1 - T2) * b y := by
    intro y
    rcases hn12 y with h | h
    · have hpy : p y = (1 / 5 : ℝ) := by rw [hp_eq y, h]; norm_num
      have hby : b y = 1 := by simp [hb, h]
      rw [hpy, hby, hT1, hT2]
      ring
    · have hpy : p y = (2 / 5 : ℝ) := by rw [hp_eq y, h]; norm_num
      have hby : b y = 0 := by simp [hb, h]
      rw [hpy, hby, hT2]
      ring
  have hsum_t : ∑ y : Fin 3, (p y * Real.logb 2 (p y)) = T1 + 2 * T2 := by
    have hstep : ∑ y : Fin 3, (p y * Real.logb 2 (p y))
        = ∑ y : Fin 3, (T2 + (T1 - T2) * b y) := Finset.sum_congr rfl (fun y _ => hterm y)
    rw [hstep]
    have hsplit : ∑ y : Fin 3, (T2 + (T1 - T2) * b y)
        = ∑ _y : Fin 3, T2 + ∑ y : Fin 3, (T1 - T2) * b y := by
      simp only [Finset.sum_add_distrib]
    rw [hsplit]
    have hconst : ∑ _y : Fin 3, T2 = 3 * T2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have hmulb : ∑ y : Fin 3, (T1 - T2) * b y = T1 - T2 := by
      have h := Finset.mul_sum (s := (Finset.univ : Finset (Fin 3))) (f := b) (a := T1 - T2)
      rw [hsum_b, mul_one] at h
      exact h.symm
    rw [hconst, hmulb]
    ring
  have hT12 : T1 + 2 * T2 = 4 / 5 - Real.logb 2 5 := by
    have hlog1 : Real.logb 2 (1 / 5 : ℝ) = -Real.logb 2 5 := by
      rw [show (1 / 5 : ℝ) = (5 : ℝ)⁻¹ by norm_num, Real.logb_inv]
    have hlog2 : Real.logb 2 (2 / 5 : ℝ) = 1 - Real.logb 2 5 := by
      rw [Real.logb_div (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (5 : ℝ) ≠ 0)]
      rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    rw [hT1, hT2, hlog1, hlog2]
    ring
  unfold entropy
  rw [hsum_t]
  linarith

/-- **T5.1.3（下界）**：任意合法三色硬染色下，均匀分布的像熵 `≥ log₂5 - 4/5`。 -/
theorem entropy_uniform_pushforward_ge (c : Fin 5 → Fin 3) (hc : ProperColoring c) :
    Real.logb 2 5 - 4 / 5 ≤ entropy (pushforward (fun _ : Fin 5 => (1 / 5 : ℝ)) c) := by
  rw [entropy_uniform_pushforward_eq c hc]

/-! ## 5. T5.1.4 5 个极大独立集的软覆盖 -/

/-- C5 的 5 个极大独立集（距离 2 的点对）。 -/
def maxIndepFamily : Finset (Finset (Fin 5)) :=
  {{0, 2}, {0, 3}, {1, 3}, {1, 4}, {2, 4}}

/-- 极大独立集族恰含 5 个成员。 -/
theorem maxIndepFamily_card : maxIndepFamily.card = 5 := by decide

/-- 族中每个成员都是大小为 2 的极大独立集。 -/
theorem maxIndepFamily_spec : ∀ A ∈ maxIndepFamily, IsMaxIndep A ∧ A.card = 2 := by decide

/-- 反向完备性：C5 的极大独立集只能是族中这 5 个。 -/
theorem maxIndepFamily_complete : ∀ A : Finset (Fin 5), IsMaxIndep A → A ∈ maxIndepFamily := by
  decide

/-- 5 个极大独立集各取权重 `1/2`，总权为 `5/2`。 -/
theorem maxIndepFamily_weight : ∑ _A ∈ maxIndepFamily, (1 / 2 : ℝ) = 5 / 2 := by
  rw [Finset.sum_const, maxIndepFamily_card, nsmul_eq_mul]
  norm_num

/-- 每个顶点恰被族中 2 个集合覆盖（用于软覆盖）。 -/
theorem maxIndepFamily_cover_count (v : Fin 5) :
    (maxIndepFamily.filter (fun A => v ∈ A)).card = 2 := by
  fin_cases v <;> decide

/-- **T5.1.4（软覆盖）**：对每个顶点 `v`，族中覆盖 `v` 的集合权重之和至少为 1
（实际上恰为 1）。 -/
theorem soft_cover (v : Fin 5) :
    1 ≤ ∑ A ∈ maxIndepFamily, (1 / 2 : ℝ) * (if v ∈ A then 1 else 0) := by
  have hind : ∑ A ∈ maxIndepFamily, (if v ∈ A then (1 : ℝ) else 0) = 2 := by
    rw [Finset.sum_boole]
    rw [maxIndepFamily_cover_count v]
    norm_num
  have hmul : ∑ A ∈ maxIndepFamily, (1 / 2 : ℝ) * (if v ∈ A then 1 else 0)
      = (1 / 2 : ℝ) * ∑ A ∈ maxIndepFamily, (if v ∈ A then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
  rw [hmul, hind]
  norm_num

/-- **T5.1.4（鸿沟）**：`log₂(5/2) < log₂5 - 4/5`（软覆盖的总权 `5/2` 严格小于硬染色的
分布大小 `5` 所能提供的熵对应的指数尺度）。 -/
theorem soft_cover_gap : Real.logb 2 (5 / 2 : ℝ) < Real.logb 2 5 - 4 / 5 := by
  have h : Real.logb 2 (5 / 2 : ℝ) = Real.logb 2 5 - 1 := by
    rw [Real.logb_div (by norm_num : (5 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
    rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  rw [h]
  linarith

/-! ## 6. T5.2 C5 二次 OR-积的色数 -/

/-- OR-积的显式 8-染色表（行 `i`、列 `a`）。 -/
def orCol (p : Fin 5 × Fin 5) : Fin 8 :=
  match p.1.val, p.2.val with
  | 0, 0 => 0
  | 0, 1 => 1
  | 0, 2 => 0
  | 0, 3 => 1
  | 0, 4 => 4
  | 1, 0 => 2
  | 1, 1 => 3
  | 1, 2 => 2
  | 1, 3 => 3
  | 1, 4 => 5
  | 2, 0 => 0
  | 2, 1 => 1
  | 2, 2 => 0
  | 2, 3 => 1
  | 2, 4 => 6
  | 3, 0 => 2
  | 3, 1 => 3
  | 3, 2 => 2
  | 3, 3 => 3
  | 3, 4 => 4
  | 4, 0 => 7
  | 4, 1 => 5
  | 4, 2 => 6
  | 4, 3 => 7
  | _, _ => 5

/-- 显式表 `orCol` 是 OR-积的合法 8-染色。 -/
theorem orCol_proper : ProperColoringOR orCol := by decide

/-- **T5.2（上界）**：`χ(C5 ∨ C5) ≤ 8`。 -/
theorem exists_eight_coloring : ∃ c : Fin 5 × Fin 5 → Fin 8, ProperColoringOR c :=
  ⟨orCol, orCol_proper⟩

/-- OR-积的每一行（固定行 `i`，5 个点构成一个 C5）至少要用 3 种颜色。 -/
theorem orProduct_row_colors_ge_three (k : ℕ) (c : Fin 5 × Fin 5 → Fin k)
    (hc : ProperColoringOR c) (i : Fin 5) :
    3 ≤ (Finset.univ.filter (fun y : Fin k => ∃ a : Fin 5, c (i, a) = y)).card := by
  classical
  have hd : ∀ a b : Fin 5, Adj a b → c (i, a) ≠ c (i, b) := by
    intro a b hab
    exact hc (i, a) (i, b) (Or.inr hab)
  have h3 : 3 ≤ (Finset.univ.image (fun a : Fin 5 => c (i, a))).card :=
    proper_image_card_ge_three (fun a : Fin 5 => c (i, a)) hd
  have heq : (Finset.univ.image (fun a : Fin 5 => c (i, a)))
      = Finset.univ.filter (fun y : Fin k => ∃ a : Fin 5, c (i, a) = y) := by
    ext y
    simp [Finset.mem_image]
  rwa [heq] at h3

/-- OR-积中每个颜色至多占用 2 行（若占 3 行则其中两行相邻，导致同色相邻矛盾）。 -/
theorem orProduct_color_rows_le_two (k : ℕ) (c : Fin 5 × Fin 5 → Fin k)
    (hc : ProperColoringOR c) (y : Fin k) :
    (Finset.univ.filter (fun i : Fin 5 => ∃ a : Fin 5, c (i, a) = y)).card ≤ 2 := by
  classical
  have hind : IsIndep (Finset.univ.filter (fun i : Fin 5 => ∃ a : Fin 5, c (i, a) = y)) := by
    intro i hi j hj hadj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    obtain ⟨a, ha⟩ := hi
    obtain ⟨b, hb⟩ := hj
    exact hc (i, a) (j, b) (Or.inl hadj) (ha.trans hb.symm)
  exact indep_card_le_two _ hind

/-- **T5.2（下界）**：`χ(C5 ∨ C5) ≥ 8`，即任何合法染色 `c : Fin 5 × Fin 5 → Fin k`
必有 `8 ≤ k`。双重计数：行-色关联数 ≥ 5·3 = 15，每色至多 2 行，故 15 ≤ 2k。 -/
theorem orProduct_chi_ge_eight (k : ℕ) (c : Fin 5 × Fin 5 → Fin k)
    (hc : ProperColoringOR c) : 8 ≤ k := by
  classical
  have hrows : ∀ y : Fin k,
      (Finset.univ.filter (fun i : Fin 5 => ∃ a : Fin 5, c (i, a) = y)).card ≤ 2 :=
    orProduct_color_rows_le_two k c hc
  have hcols : ∀ i : Fin 5,
      3 ≤ (Finset.univ.filter (fun y : Fin k => ∃ a : Fin 5, c (i, a) = y)).card :=
    orProduct_row_colors_ge_three k c hc
  -- 双重计数：∑_色 #行 = ∑_行 #色
  have hdc : ∑ y : Fin k, (Finset.univ.filter (fun i : Fin 5 => ∃ a : Fin 5, c (i, a) = y)).card
      = ∑ i : Fin 5, (Finset.univ.filter (fun y : Fin k => ∃ a : Fin 5, c (i, a) = y)).card := by
    have hL : ∀ y : Fin k,
        (Finset.univ.filter (fun i : Fin 5 => ∃ a : Fin 5, c (i, a) = y)).card
          = ∑ i : Fin 5, (if (∃ a : Fin 5, c (i, a) = y) then 1 else 0) := by
      intro y
      rw [Finset.card_filter (fun i : Fin 5 => ∃ a : Fin 5, c (i, a) = y) Finset.univ]
    have hR : ∀ i : Fin 5,
        (Finset.univ.filter (fun y : Fin k => ∃ a : Fin 5, c (i, a) = y)).card
          = ∑ y : Fin k, (if (∃ a : Fin 5, c (i, a) = y) then 1 else 0) := by
      intro i
      rw [Finset.card_filter (fun y : Fin k => ∃ a : Fin 5, c (i, a) = y) Finset.univ]
    calc ∑ y : Fin k, (Finset.univ.filter (fun i : Fin 5 => ∃ a : Fin 5, c (i, a) = y)).card
        = ∑ y : Fin k, ∑ i : Fin 5,
            (if (∃ a : Fin 5, c (i, a) = y) then 1 else 0) :=
          Finset.sum_congr rfl (fun y _ => hL y)
      _ = ∑ i : Fin 5, ∑ y : Fin k,
            (if (∃ a : Fin 5, c (i, a) = y) then 1 else 0) := Finset.sum_comm
      _ = ∑ i : Fin 5,
            (Finset.univ.filter (fun y : Fin k => ∃ a : Fin 5, c (i, a) = y)).card :=
          Finset.sum_congr rfl (fun i _ => (hR i).symm)
  have h1 : ∑ y : Fin k,
      (Finset.univ.filter (fun i : Fin 5 => ∃ a : Fin 5, c (i, a) = y)).card ≤ k * 2 := by
    calc ∑ y : Fin k, (Finset.univ.filter (fun i : Fin 5 => ∃ a : Fin 5, c (i, a) = y)).card
        ≤ ∑ _y : Fin k, 2 := Finset.sum_le_sum (fun y _ => hrows y)
      _ = k * 2 := by
          simp [Finset.sum_const, Finset.card_univ]
  have h2 : 5 * 3 ≤ ∑ i : Fin 5,
      (Finset.univ.filter (fun y : Fin k => ∃ a : Fin 5, c (i, a) = y)).card := by
    calc 5 * 3 = ∑ _i : Fin 5, 3 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
      _ ≤ ∑ i : Fin 5,
            (Finset.univ.filter (fun y : Fin k => ∃ a : Fin 5, c (i, a) = y)).card :=
          Finset.sum_le_sum (fun i _ => hcols i)
  have h15 : 15 ≤ ∑ y : Fin k,
      (Finset.univ.filter (fun i : Fin 5 => ∃ a : Fin 5, c (i, a) = y)).card := by
    rw [hdc]
    exact h2
  omega

/-- **T5.2（精确值）**：`χ(C5 ∨ C5) = 8`，即存在 `k`-染色当且仅当 `k ≥ 8`。 -/
theorem orProduct_chi_eq_eight (k : ℕ) :
    (∃ c : Fin 5 × Fin 5 → Fin k, ProperColoringOR c) ↔ 8 ≤ k := by
  constructor
  · rintro ⟨c, hc⟩
    exact orProduct_chi_ge_eight k c hc
  · intro hk
    refine ⟨fun p => Fin.castLE hk (orCol p), ?_⟩
    intro p q hpq
    exact fun h => orCol_proper p q hpq (Fin.castLE_injective hk h)

/-- **T5.2**：7 色不够（精确值 8 的否定侧表述）。 -/
theorem no_seven_coloring : ¬ ∃ c : Fin 5 × Fin 5 → Fin 7, ProperColoringOR c := by
  rintro ⟨c, hc⟩
  have h := orProduct_chi_ge_eight 7 c hc
  omega


/-! ## Hotfix (T5.1): General finite-codomain coloring entropy lower bound on C5 -/

/-- **T5.1（一般有限色集 `γ` 合法染色硬熵下界）**：对任意有限色集 `γ` 上任意合法染色 `c : Fin 5 → γ`
（不限于 3-染色），均匀分布的像熵恒满足 `H(c(X)) ≥ log₂ 5 - 4/5`。 -/
theorem entropy_uniform_pushforward_ge_any {γ : Type*} [Fintype γ] [DecidableEq γ]
    (c : Fin 5 → γ) (hc : ∀ i j : Fin 5, Adj i j → c i ≠ c j) :
    Real.logb 2 5 - 4 / 5 ≤ entropy (pushforward (fun _ : Fin 5 => (1 / 5 : ℝ)) c) := by
  let C : γ → Finset (Fin 5) := fun y => Finset.univ.filter (fun i : Fin 5 => c i = y)
  have hle2 : ∀ y : γ, (C y).card ≤ 2 := by
    intro y
    apply indep_card_le_two
    intro i hi j hj hadj
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hc i j hadj (hi.trans hj.symm)
  have hsum_card : (∑ y : γ, (C y).card) = 5 := by
    have h1 : (∑ y : γ, (C y).card) = (Finset.univ.biUnion C).card := by
      symm
      apply Finset.card_biUnion
      intro y1 _ y2 _ hne
      change Disjoint (C y1) (C y2)
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
    have h2 : Finset.univ.biUnion C = (Finset.univ : Finset (Fin 5)) := by
      ext i
      simp only [C, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
      exact ⟨c i, rfl⟩
    rw [h1, h2]
    decide
  have hpf : ∀ y : γ, pushforward (fun _ : Fin 5 => (1 / 5 : ℝ)) c y = ((C y).card : ℝ) / 5 := by
    intro y
    unfold pushforward
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    simp only [C]
    ring
  have hterm : ∀ y : γ,
      -(pushforward (fun _ : Fin 5 => (1 / 5 : ℝ)) c y *
          Real.logb 2 (pushforward (fun _ : Fin 5 => (1 / 5 : ℝ)) c y)) =
        ((C y).card : ℝ) / 5 * Real.logb 2 5 - if (C y).card = 2 then (2 / 5 : ℝ) else 0 := by
    intro y
    rw [hpf y]
    have hle := hle2 y
    have hcases : (C y).card = 0 ∨ (C y).card = 1 ∨ (C y).card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · simp [h0]
    · simp only [h1, Nat.cast_one, show ¬(1 = 2) by omega, ↓reduceIte, sub_zero]
      rw [Real.logb_div (by norm_num) (by norm_num), Real.logb_one]
      ring
    · simp only [h2, Nat.cast_ofNat, ↓reduceIte]
      rw [Real.logb_div (by norm_num) (by norm_num), Real.logb_self_eq_one (by norm_num)]
      ring
  have hent : entropy (pushforward (fun _ : Fin 5 => (1 / 5 : ℝ)) c) =
      Real.logb 2 5 - ((Finset.univ.filter (fun y : γ => (C y).card = 2)).card : ℝ) * (2 / 5) := by
    unfold entropy
    rw [← Finset.sum_neg_distrib]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib]
    have hfirst : (∑ y : γ, ((C y).card : ℝ) / 5 * Real.logb 2 5) = Real.logb 2 5 := by
      have : (∑ y : γ, ((C y).card : ℝ) / 5 * Real.logb 2 5) =
          ((∑ y : γ, ((C y).card : ℝ)) / 5) * Real.logb 2 5 := by
        rw [Finset.sum_div, Finset.sum_mul]
      rw [this, ← Nat.cast_sum, hsum_card]
      norm_num
    have hsecond : (∑ y : γ, if (C y).card = 2 then (2 / 5 : ℝ) else 0) =
        ((Finset.univ.filter (fun y : γ => (C y).card = 2)).card : ℝ) * (2 / 5) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [hfirst, hsecond]
  have htwo_le : (Finset.univ.filter (fun y : γ => (C y).card = 2)).card ≤ 2 := by
    have hmul : 2 * (Finset.univ.filter (fun y : γ => (C y).card = 2)).card ≤ ∑ y : γ, (C y).card := by
      have hsub : ∑ y ∈ Finset.univ.filter (fun y : γ => (C y).card = 2), (C y).card ≤
          ∑ y : γ, (C y).card :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have heq : ∑ y ∈ Finset.univ.filter (fun y : γ => (C y).card = 2), (C y).card =
          2 * (Finset.univ.filter (fun y : γ => (C y).card = 2)).card := by
        calc ∑ y ∈ Finset.univ.filter (fun y : γ => (C y).card = 2), (C y).card
            = ∑ _y ∈ Finset.univ.filter (fun y : γ => (C y).card = 2), 2 :=
              Finset.sum_congr rfl fun y hy => (Finset.mem_filter.mp hy).2
          _ = (Finset.univ.filter (fun y : γ => (C y).card = 2)).card * 2 := by
              rw [Finset.sum_const, smul_eq_mul]
          _ = 2 * (Finset.univ.filter (fun y : γ => (C y).card = 2)).card := mul_comm _ _
      omega
    omega
  rw [hent]
  have htwo_real : ((Finset.univ.filter (fun y : γ => (C y).card = 2)).card : ℝ) ≤ 2 := by
    exact_mod_cast htwo_le
  linarith

end MathlibEnv.Track5a
