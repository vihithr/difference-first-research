import MathlibEnv.V5.Core

/-!
# `MathlibEnv.V5.IntervalBlocks`

按宽度 `s` 把 `[0, m)` 切成连续区间：第 `i` 块为 `[i*s, min ((i+1)*s, m))`。
块数取 `⌈m/s⌉ = (m + s - 1) / s`（题书 15 号 §3 / §4.2 的 `k_i = ⌈m/s_i⌉`）。

本文件是 `Blocks`（冻结于 `MathlibEnv.V5.Core`）的一个具体实现，交付：

* `intervalBlocks_k`、`intervalBlocks_numBlocks`：块数恰为 `⌈m/s⌉`；
* `numBlocks_eq_ceil`：`⌈m/s⌉` 的另一种写法 `(m + (s-1))/s`；
* `m_le_numBlocks_mul`：`m ≤ ⌈m/s⌉ * s`（左端块的起点不会越界）；
* `intervalBlocks_blockSize_le`：每块宽度 `≤ s`；
* `intervalBlocks_blockSize_eq_or_last`：非末块宽度恰为 `s`，只有末块可能不满宽；
* `intervalBlocks_mem`：每个点 `x` 落在第 `x / s` 号块；
* `intervalBlocks_cover_arbitrary`：诸块覆盖全部 `m` 个位置。

块的和 `∑_i |I_i| = m` 由 `Blocks.sum_blockSize` 直接给出，不在此重复。
-/

open Finset

namespace MathlibEnv.V5

/-! ## 1. 段（连续区间）及其在 `Fin m` 中的像 -/

/-- 块数 `⌈m/s⌉`，按约定写成 `(m + s - 1) / s`。 -/
def intervalK (m s : ℕ) : ℕ := (m + s - 1) / s

/-- 把 `[i*s, min ((i+1)*s, m))` 中的自然数嵌入 `Fin m`。 -/
def intervalChunkEmbed (m s i : ℕ)
    (p : ↥(Finset.Ico (i * s) (min ((i + 1) * s) m))) : Fin m :=
  ⟨p.val, lt_of_lt_of_le (Finset.mem_Ico.mp p.2).2 (min_le_right _ _)⟩

/-- 第 `i` 段 `[i*s, min ((i+1)*s, m))` 在 `Fin m` 中的像。 -/
noncomputable def intervalChunk (m s i : ℕ) : Finset (Fin m) :=
  ((Finset.Ico (i * s) (min ((i + 1) * s) m)).attach).image (intervalChunkEmbed m s i)

/-- 嵌入是单射。 -/
lemma intervalChunkEmbed_injective (m s i : ℕ) :
    Function.Injective (intervalChunkEmbed m s i) := by
  intro a b hab
  have h : (intervalChunkEmbed m s i a).val = (intervalChunkEmbed m s i b).val :=
    congrArg Fin.val hab
  exact Subtype.ext h

/-- 段成员的特征刻画：`x` 在第 `i` 段中当且仅当 `i*s ≤ x < min ((i+1)*s) m`。 -/
lemma mem_intervalChunk {m s i : ℕ} {x : Fin m} :
    x ∈ intervalChunk m s i ↔ i * s ≤ x.val ∧ x.val < min ((i + 1) * s) m := by
  unfold intervalChunk
  rw [Finset.mem_image]
  constructor
  · rintro ⟨p, _hp, rfl⟩
    exact Finset.mem_Ico.mp p.2
  · rintro ⟨h1, h2⟩
    exact ⟨⟨x.val, Finset.mem_Ico.mpr ⟨h1, h2⟩⟩, Finset.mem_attach _ _, Fin.ext rfl⟩

/-- 段的大小：`min ((i+1)*s) m - i*s`。 -/
lemma intervalChunk_card {m s i : ℕ} :
    (intervalChunk m s i).card = min ((i + 1) * s) m - i * s := by
  unfold intervalChunk
  have h := Finset.card_image_of_injective
    (s := (Finset.Ico (i * s) (min ((i + 1) * s) m)).attach)
    (f := intervalChunkEmbed m s i) (intervalChunkEmbed_injective m s i)
  rw [h, Finset.card_attach, Nat.card_Ico]

/-! ## 2. 取整算术 -/

/-- `m ≤ ⌈m/s⌉ * s`：块的起点不会越界。 -/
lemma intervalK_mul_ge (m s : ℕ) (hs : 0 < s) : m ≤ intervalK m s * s := by
  unfold intervalK
  have hdm : s * ((m + s - 1) / s) + (m + s - 1) % s = m + s - 1 := Nat.div_add_mod _ _
  have hr : (m + s - 1) % s < s := Nat.mod_lt _ hs
  have hcomm : s * ((m + s - 1) / s) = (m + s - 1) / s * s := Nat.mul_comm _ _
  omega

/-- `⌈m/s⌉ * s ≤ m + s - 1`。 -/
lemma intervalK_mul_le (m s : ℕ) : intervalK m s * s ≤ m + s - 1 := by
  unfold intervalK
  exact Nat.div_mul_le_self _ _

/-- 第 `i` 段的起点严格小于 `m`（`i` 是合法块指标时）。 -/
lemma intervalBlock_start_lt (m s : ℕ) (hs : 0 < s) (i : Fin (intervalK m s)) :
    i.val * s < m := by
  have h1 : (i.val + 1) * s ≤ intervalK m s * s :=
    Nat.mul_le_mul_right s (by omega)
  have h2 : (i.val + 1) * s = i.val * s + s := by rw [Nat.add_mul, Nat.one_mul]
  have h3 : intervalK m s * s ≤ m + s - 1 := intervalK_mul_le m s
  omega

/-- 点 `x` 所在的块指标 `x / s` 是合法的。 -/
lemma intervalBlock_index_lt (m s : ℕ) (hs : 0 < s) (x : Fin m) :
    x.val / s < intervalK m s := by
  have h2 : x.val < intervalK m s * s :=
    lt_of_lt_of_le x.isLt (intervalK_mul_ge m s hs)
  exact (Nat.div_lt_iff_lt_mul hs).mpr h2

/-- `x` 的商起点不超过 `x`，且 `x` 严格小于下一个商起点。 -/
lemma intervalBlock_lt_succ_mul (m s : ℕ) (hs : 0 < s) (x : Fin m) :
    x.val < (x.val / s + 1) * s := by
  have hdm : (x.val / s) * s + x.val % s = x.val := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod x.val s
  have hmod : x.val % s < s := Nat.mod_lt x.val hs
  have hmul : (x.val / s + 1) * s = (x.val / s) * s + s := by rw [Nat.add_mul, Nat.one_mul]
  omega

/-- 点 `x` 落在第 `x / s` 段中。 -/
lemma mem_intervalChunk_div (m s : ℕ) (hs : 0 < s) (x : Fin m) :
    x ∈ intervalChunk m s (x.val / s) := by
  rw [mem_intervalChunk]
  exact ⟨Nat.div_mul_le_self x.val s, lt_min (intervalBlock_lt_succ_mul m s hs x) x.isLt⟩

/-! ## 3. 按宽度 `s` 的连续区间分块 -/

/-- 把 `[0, m)` 按宽度 `s` 切成连续区间：第 `i` 块为 `[i*s, min((i+1)*s, m))`。 -/
noncomputable def intervalBlocks (m s : ℕ) (hs : 0 < s) : Blocks m where
  k := intervalK m s
  blk i := intervalChunk m s i.val
  nonempty i := by
    refine ⟨⟨i.val * s, intervalBlock_start_lt m s hs i⟩, ?_⟩
    rw [mem_intervalChunk]
    exact ⟨le_rfl, lt_min (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hs)
      (intervalBlock_start_lt m s hs i)⟩
  disjoint i j hij := by
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rw [mem_intervalChunk] at hxi hxj
    rcases lt_or_gt_of_ne hij with h | h
    · have hv : i.val < j.val := Fin.lt_def.mp h
      have hle : (i.val + 1) * s ≤ j.val * s := Nat.mul_le_mul_right s (by omega)
      have hlt : x.val < (i.val + 1) * s := lt_of_lt_of_le hxi.2 (min_le_left _ _)
      omega
    · have hv : j.val < i.val := Fin.lt_def.mp h
      have hle : (j.val + 1) * s ≤ i.val * s := Nat.mul_le_mul_right s (by omega)
      have hlt : x.val < (j.val + 1) * s := lt_of_lt_of_le hxj.2 (min_le_left _ _)
      omega
  cover := by
    ext x
    constructor
    · intro _
      exact Finset.mem_univ x
    · intro _
      rw [Finset.mem_biUnion]
      exact ⟨⟨x.val / s, intervalBlock_index_lt m s hs x⟩, Finset.mem_univ _,
        mem_intervalChunk_div m s hs x⟩

/-- `intervalBlocks` 的块数恰为 `⌈m/s⌉ = (m + s - 1) / s`。 -/
theorem intervalBlocks_k (m s : ℕ) (hs : 0 < s) :
    (intervalBlocks m s hs).k = (m + s - 1) / s := rfl

/-- `intervalBlocks` 的 `numBlocks` 恰为 `⌈m/s⌉`。 -/
theorem intervalBlocks_numBlocks (m s : ℕ) (hs : 0 < s) :
    (intervalBlocks m s hs).numBlocks = (m + s - 1) / s := rfl

/-- `⌈m/s⌉` 的等价写法 `(m + (s-1))/s`。 -/
theorem numBlocks_eq_ceil (m s : ℕ) (hs : 0 < s) :
    (intervalBlocks m s hs).numBlocks = (m + (s - 1)) / s := by
  change intervalK m s = (m + (s - 1)) / s
  unfold intervalK
  exact congrArg (· / s) (by omega : m + s - 1 = m + (s - 1))

/-- 每块宽度不超过 `s`。 -/
theorem intervalBlocks_blockSize_le (m s : ℕ) (hs : 0 < s)
    (i : Fin (intervalBlocks m s hs).k) :
    (intervalBlocks m s hs).blockSize i ≤ s := by
  change (intervalChunk m s i.val).card ≤ s
  rw [intervalChunk_card]
  have h1 : min ((i.val + 1) * s) m ≤ (i.val + 1) * s := min_le_left _ _
  calc min ((i.val + 1) * s) m - i.val * s ≤ (i.val + 1) * s - i.val * s :=
        Nat.sub_le_sub_right h1 _
    _ = s := by rw [Nat.add_mul, Nat.one_mul]; omega

/-- 非末块宽度恰为 `s`；只有末块可能不满宽（即 `m < (i+1)*s` 时）。 -/
theorem intervalBlocks_blockSize_eq_or_last (m s : ℕ) (hs : 0 < s)
    (i : Fin (intervalBlocks m s hs).k) :
    (intervalBlocks m s hs).blockSize i = s ∨ m < (i.val + 1) * s := by
  by_cases hcase : (i.val + 1) * s ≤ m
  · left
    change (intervalChunk m s i.val).card = s
    rw [intervalChunk_card, min_eq_left hcase]
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · right
    omega

/-- 每个点落在第 `x / s` 号块中。 -/
theorem intervalBlocks_mem (m s : ℕ) (hs : 0 < s) (x : Fin m) :
    x ∈ (intervalBlocks m s hs).blk ⟨x.val / s, intervalBlock_index_lt m s hs x⟩ := by
  change x ∈ intervalChunk m s (x.val / s)
  exact mem_intervalChunk_div m s hs x

/-- 诸块覆盖全部 `m` 个位置。 -/
theorem intervalBlocks_cover_arbitrary (m s : ℕ) (hs : 0 < s) :
    (Finset.univ : Finset (Fin m)) ⊆ Finset.univ.biUnion (intervalBlocks m s hs).blk := by
  intro x _
  rw [Finset.mem_biUnion]
  exact ⟨⟨x.val / s, intervalBlock_index_lt m s hs x⟩, Finset.mem_univ _,
    intervalBlocks_mem m s hs x⟩

/-- 分块数与宽度的乘积不小于 `m`：`m ≤ ⌈m/s⌉ * s`。 -/
theorem m_le_numBlocks_mul (m s : ℕ) (hs : 0 < s) :
    m ≤ (intervalBlocks m s hs).numBlocks * s := by
  change m ≤ intervalK m s * s
  exact intervalK_mul_ge m s hs

end MathlibEnv.V5
