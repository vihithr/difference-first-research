import MathlibEnv.V4.Readability

/-
# MathlibEnv.Kiro.Capacity

Kiro 增补 K3（V5 之后，不修改 V1–V5）：V4 题书 11 号 §A2 缺的**条件容量引理**，以及它在 n = 6 的用法。

* `capacity_of_level1_lower`：若每个平衡的 ±1 严格线性阈值函数（LTF）的一阶谱权重都至少 `c`，
  则 `HasK n k ⇒ k·c ≤ n`。证明：可读任务 `χ_S ∘ e⁻¹` 是平衡 ±1 严格 LTF；
  再用 V4 的 `a2_parseval_general`（全体非空任务的一阶权重之和恒为 `n`）与 `w1 ≥ 0`。
* `m6_eq_eight`：在假设 `hcert`（6 元平衡 ±1 严格 LTF 的一阶权重 `≥ 43/64`）下，
  `HasK 6 8` 且对所有 `k ≥ 9` 都 `¬ HasK 6 k`，即 V4 A3 猜想在 n = 6 成立：`M(6) = 8`。

`hcert` 不在 Lean 里证明，而由 `scripts/kiro_m6_certificate.py` 穷举核对：
平衡严格 LTF 必为奇函数（`docs/kiro_play/README.md` K3 节的两行证明），6 元奇 LTF 与 5 元 LTF 一一对应且
`w1(g) = W^{≤1}(f)`；脚本枚举到的 5 元阈值函数恰为经典总数 94,572，最小值恰为 43/64。
-/

open Finset
open scoped BigOperators

namespace MathlibEnv.Kiro

open MathlibEnv.V4

/-- 一阶谱权重非负（平方和）。 -/
theorem w1_nonneg' {n : ℕ} (g : Cube n → ℤ) : 0 ≤ w1 g := by
  unfold w1
  exact Finset.sum_nonneg (fun i _ => sq_nonneg _)

/-- Walsh 特征的平方为 1。 -/
theorem character_mul_self' {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    character S x * character S x = 1 := by
  rw [character_eq_prod_rd, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun i _ => signBit_mul_self (x i))

/-- Walsh 特征只取 `±1`。 -/
theorem character_eq_one_or_neg_one {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    character S x = 1 ∨ character S x = -1 :=
  Int.eq_one_or_neg_one_of_mul_eq_one (character_mul_self' S x)

/-- 非空任务的特征在立方体上平衡。 -/
theorem sum_character_eq_zero' {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    ∑ x : Cube n, character S x = 0 := by
  unfold character
  apply sum_chi_eq_zero
  intro h
  exact hS.ne_empty (suppZ_eq_zero_iff.mp h)

/-- **条件容量引理**（V4 §A2 `a2_capacity_upper` 的条件版）：
每个平衡 ±1 严格 LTF 的一阶权重至少 `c` ⇒ 同一编码下可读任务数 `k` 满足 `k·c ≤ n`。 -/
theorem capacity_of_level1_lower {n k : ℕ} {c : ℝ}
    (hlow : ∀ g : Cube n → ℤ, (∀ z, g z = 1 ∨ g z = -1) → ∑ z, g z = 0 → StrictLTF g →
      c ≤ w1 g)
    (hk : HasK n k) : (k : ℝ) * c ≤ n := by
  obtain ⟨e, tasks, hcard, htasks⟩ := hk
  have hsub : tasks ⊆ Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty) := by
    intro S hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (htasks S hS).1⟩
  have hlowS : ∀ S ∈ tasks, c ≤ w1 (fun z : Cube n => character S (e.symm z)) := by
    intro S hS
    obtain ⟨hne, hread⟩ := htasks S hS
    refine hlow _ (fun z => character_eq_one_or_neg_one S (e.symm z)) ?_ hread
    exact (Equiv.sum_comp e.symm (character S)).trans (sum_character_eq_zero' hne)
  calc (k : ℝ) * c = ∑ _S ∈ tasks, c := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
    _ ≤ ∑ S ∈ tasks, w1 (fun z : Cube n => character S (e.symm z)) := Finset.sum_le_sum hlowS
    _ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty),
          w1 (fun z : Cube n => character S (e.symm z)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun S _ _ => w1_nonneg' _)
    _ = n := a2_parseval_general n e

/-- **K3：`M(6) = 8`**（条件于脚本核对的 `hcert`）。存在 8 个同时可读的任务，不存在 9 个或更多。 -/
theorem m6_eq_eight
    (hcert : ∀ g : Cube 6 → ℤ, (∀ z, g z = 1 ∨ g z = -1) → ∑ z, g z = 0 → StrictLTF g →
      (43 : ℝ) / 64 ≤ w1 g) :
    HasK 6 8 ∧ ∀ k, 9 ≤ k → ¬ HasK 6 k := by
  refine ⟨by simpa using a1_block_lower 6, fun k hk hK => ?_⟩
  have h := capacity_of_level1_lower hcert hK
  have hk' : (9 : ℝ) ≤ k := by exact_mod_cast hk
  push_cast at h
  linarith

end MathlibEnv.Kiro

/-! 公理足迹自检。 -/
#print axioms MathlibEnv.Kiro.capacity_of_level1_lower
#print axioms MathlibEnv.Kiro.m6_eq_eight
