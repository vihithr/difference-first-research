/-
# MathlibEnv.V6R22.TierStat

R22 `tier` 组的 **126 位机平稳律**（由 `p0-queue` 跨组补）：状态、转移、平稳权都来自
`MathlibEnv.V6R22.Tier`，本文件只证明

```lean
theorem tier_stat : QIsStationary Tier.stepT0 Tier.stepT1 Tier.piT
```

做法：按目标相位 `j` 计算 `QAdvance` 的原像和。
* `j > 0`：唯一相位层 `j-1`；`r'` 在 `mod 2^(prof j)` 纤维中取 `2^(prof(j-1)-prof j)` 个值，
  `w' = w/2`，只有与 `w` 奇偶一致的输入位有边；该层总质量 `2 π(q)`。
* `j = 0`：封块前驱：目标队首唯一决定新标签的 16 个 `W` 原像；目标残片经 `dataBits`
  对合唯一决定旧第 10 格；旧残片层大小为 `2^(prof 14)=1`；每个前驱质量 `π(q)/8`，
  两支合计 `2 π(q)`。

本文件不使用占位证明或非安全特性；子命名空间 `MathlibEnv.V6R22.TierStat`。
-/
import Mathlib
import MathlibEnv.V6R22.LagBridge
import MathlibEnv.V6R22.Code15
import MathlibEnv.V6R22.Tier

set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 500000

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R22.TierStat

open MathlibEnv.V6R22
open MathlibEnv.V6R22.Tier

/-! ## 一、基本位编码 -/

/-- `Bool` 的 0/1 数值。 -/
def b2n (b : Bool) : ℕ := if b then 1 else 0

@[simp] theorem b2n_false : b2n false = 0 := rfl
@[simp] theorem b2n_true : b2n true = 1 := rfl

theorem b2n_lt_two (b : Bool) : b2n b < 2 := by cases b <;> simp [b2n]
theorem b2n_le_one (b : Bool) : b2n b ≤ 1 := by cases b <;> simp [b2n]

/-- 由目标 `w` 的奇偶恢复输入位。 -/
def bOfParity (w : ℕ) : Bool := decide (w % 2 = 1)

theorem b2n_bOfParity (w : ℕ) : b2n (bOfParity w) = w % 2 := by
  rcases Nat.mod_two_eq_zero_or_one w with h | h <;> simp [bOfParity, h]

theorem div_two_mul_add (w b : ℕ) (hb : b < 2) : (2 * w + b) / 2 = w := by
  rw [Nat.mul_add_div (by norm_num : 0 < 2), Nat.div_eq_of_lt hb]
  omega

theorem mod_two_mul_add (w b : ℕ) (hb : b < 2) : (2 * w + b) % 2 = b := by
  have h : 2 * w + b = b + 2 * w := by ring
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

/-- 封块时的 15 位字 `2w + b`（`w : Fin (2^14)`）。 -/
def sealWord14 (w : Fin (2 ^ 14)) (b : Bool) : Word15 :=
  ⟨2 * w.val + b2n b, by
    have h2 : (2 : ℕ) ^ 15 = 2 ^ 14 * 2 := by norm_num
    rw [h2]
    have hb : b2n b < 2 := b2n_lt_two b
    have := w.isLt
    omega⟩

theorem sealWord14_val (w : Fin (2 ^ 14)) (b : Bool) :
    (sealWord14 w b).val = 2 * w.val + b2n b := rfl

/-! ## 二、`stepT` 两分支的投影展开 -/

theorem stepT_normal_fst (j' : Fin 15) (qs' : Fin 10 → Fin 2048)
    (r' : Fin (2 ^ prof j')) (w' : Fin (2 ^ (j' : ℕ))) (hj' : j'.val < 14) (b : Bool) :
    (stepT ⟨j', qs', r', w'⟩ b).1 = ⟨j'.val + 1, by omega⟩ := by
  unfold stepT
  rw [dif_pos hj'] <;> (dsimp only; rfl)

theorem stepT_normal_qs (j' : Fin 15) (qs' : Fin 10 → Fin 2048)
    (r' : Fin (2 ^ prof j')) (w' : Fin (2 ^ (j' : ℕ))) (hj' : j'.val < 14) (b : Bool) :
    (stepT ⟨j', qs', r', w'⟩ b).2.1 = qs' := by
  unfold stepT
  rw [dif_pos hj'] <;> (dsimp only; rfl)

theorem stepT_normal_r_val (j' : Fin 15) (qs' : Fin 10 → Fin 2048)
    (r' : Fin (2 ^ prof j')) (w' : Fin (2 ^ (j' : ℕ))) (hj' : j'.val < 14) (b : Bool) :
    (stepT ⟨j', qs', r', w'⟩ b).2.2.1.val =
      r'.val % 2 ^ prof ⟨j'.val + 1, by omega⟩ := by
  unfold stepT
  rw [dif_pos hj'] <;> (dsimp only; rfl)

theorem stepT_normal_w_val (j' : Fin 15) (qs' : Fin 10 → Fin 2048)
    (r' : Fin (2 ^ prof j')) (w' : Fin (2 ^ (j' : ℕ))) (hj' : j'.val < 14) (b : Bool) :
    (stepT ⟨j', qs', r', w'⟩ b).2.2.2.val = 2 * w'.val + b2n b := by
  unfold stepT
  rw [dif_pos hj'] <;> (dsimp only; rfl)

theorem stepT_seal_fst (qs' : Fin 10 → Fin 2048)
    (r' : Fin (2 ^ prof (14 : Fin 15))) (w' : Fin (2 ^ ((14 : Fin 15) : ℕ))) (b : Bool) :
    (stepT ⟨(14 : Fin 15), qs', r', w'⟩ b).1 = 0 := by
  unfold stepT
  rw [dif_neg (by norm_num : ¬ (14 : Fin 15).val < 14)] <;> (dsimp only; rfl)

theorem stepT_seal_qs (qs' : Fin 10 → Fin 2048)
    (r' : Fin (2 ^ prof (14 : Fin 15))) (w' : Fin (2 ^ ((14 : Fin 15) : ℕ))) (b : Bool) :
    (stepT ⟨(14 : Fin 15), qs', r', w'⟩ b).2.1 =
      push (labelOf (sealWord14 w' b)) qs' := by
  unfold stepT
  rw [dif_neg (by norm_num : ¬ (14 : Fin 15).val < 14)] <;> (dsimp only; rfl)

theorem stepT_seal_w_val (qs' : Fin 10 → Fin 2048)
    (r' : Fin (2 ^ prof (14 : Fin 15))) (w' : Fin (2 ^ ((14 : Fin 15) : ℕ))) (b : Bool) :
    (stepT ⟨(14 : Fin 15), qs', r', w'⟩ b).2.2.2.val = 0 := by
  unfold stepT
  rw [dif_neg (by norm_num : ¬ (14 : Fin 15).val < 14)] <;> (dsimp only; rfl)

theorem stepT_seal_r_val (qs' : Fin 10 → Fin 2048)
    (r' : Fin (2 ^ prof (14 : Fin 15))) (w' : Fin (2 ^ ((14 : Fin 15) : ℕ))) (b : Bool) :
    (stepT ⟨(14 : Fin 15), qs', r', w'⟩ b).2.2.1.val =
      (dataBits (qs' ⟨9, by omega⟩)).val := by
  unfold stepT
  rw [dif_neg (by norm_num : ¬ (14 : Fin 15).val < 14)] <;> (dsimp only; rfl)

/-- 状态构造的外延引理（用数值相等比较各分量）。 -/
theorem mk_St_eq {j₁ j₂ : Fin 15} (hj : j₁ = j₂)
    {qs₁ qs₂ : Fin 10 → Fin 2048} (hq : qs₁ = qs₂)
    {r₁ : Fin (2 ^ prof j₁)} {r₂ : Fin (2 ^ prof j₂)} (hr : r₁.val = r₂.val)
    {w₁ : Fin (2 ^ (j₁ : ℕ))} {w₂ : Fin (2 ^ (j₂ : ℕ))} (hw : w₁.val = w₂.val) :
    (⟨j₁, qs₁, r₁, w₁⟩ : St) = ⟨j₂, qs₂, r₂, w₂⟩ := by
  subst hj
  subst hq
  rw [Fin.ext hr, Fin.ext hw]

/-! ## 三、`j > 0` 目标的前驱 -/

/-- 正相位目标的唯一前驱相位 `j-1`。 -/
def predJ (j : Fin 15) (hj : 0 < j.val) : Fin 15 :=
  ⟨j.val - 1, by have := j.isLt; omega⟩

theorem predJ_val (j : Fin 15) (hj : 0 < j.val) : (predJ j hj).val = j.val - 1 := rfl

theorem predJ_lt_14 (j : Fin 15) (hj : 0 < j.val) : (predJ j hj).val < 14 := by
  show j.val - 1 < 14
  have := j.isLt
  omega

theorem predJ_succ_eq (j : Fin 15) (hj : 0 < j.val) :
    (⟨(predJ j hj).val + 1, by
      rw [predJ_val j hj]
      have := j.isLt
      omega⟩ : Fin 15) = j := by
  apply Fin.ext
  show j.val - 1 + 1 = j.val
  omega

theorem prof_predJ_ge (j : Fin 15) (hj : 0 < j.val) : prof j ≤ prof (predJ j hj) := by
  have h := prof_anti (predJ j hj) (predJ_lt_14 j hj)
  have hs : (⟨(predJ j hj).val + 1, by
      rw [predJ_val j hj]
      have := j.isLt
      omega⟩ : Fin 15) = j := predJ_succ_eq j hj
  simpa [hs] using h

/-- 目标前缀值 `w` 的前驱前缀值 `w / 2`。 -/
def wPred (j : Fin 15) (hj : 0 < j.val) (w : Fin (2 ^ (j : ℕ))) :
    Fin (2 ^ ((predJ j hj) : ℕ)) :=
  ⟨w.val / 2, by
    rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
    have h2 : (2 : ℕ) ^ ((predJ j hj) : ℕ) * 2 = 2 ^ (j : ℕ) := by
      rw [← pow_succ]
      congr 1
      have := predJ_val j hj
      omega
    rw [h2]
    exact w.isLt⟩

theorem wPred_val (j : Fin 15) (hj : 0 < j.val) (w : Fin (2 ^ (j : ℕ))) :
    (wPred j hj w).val = w.val / 2 := rfl

/-- 正相位目标的前驱特征（前向）：任何一步到达正相位目标的源必在 `j-1` 层。 -/
theorem stepT_pos_forward {j' : Fin 15} {qs' : Fin 10 → Fin 2048}
    {r' : Fin (2 ^ prof j')} {w' : Fin (2 ^ (j' : ℕ))} {q : St} {b : Bool}
    (h : stepT ⟨j', qs', r', w'⟩ b = q) (hj : 0 < q.1.val) :
    j'.val + 1 = q.1.val ∧ q.2.1 = qs' ∧
      q.2.2.1.val = r'.val % 2 ^ prof q.1 ∧
      q.2.2.2.val = 2 * w'.val + b2n b := by
  by_cases hlt : j'.val < 14
  · have h1 : (stepT ⟨j', qs', r', w'⟩ b).1 = q.1 := congrArg (fun x : St => x.1) h
    rw [stepT_normal_fst j' qs' r' w' hlt b] at h1
    have hv : j'.val + 1 = q.1.val := congrArg Fin.val h1
    have hprof : prof (⟨j'.val + 1, by omega⟩ : Fin 15) = prof q.1 := congrArg prof h1
    refine ⟨hv, ?_, ?_, ?_⟩
    · have h2 : (stepT ⟨j', qs', r', w'⟩ b).2.1 = q.2.1 :=
        congrArg (fun x : St => x.2.1) h
      rw [stepT_normal_qs j' qs' r' w' hlt b] at h2
      exact h2.symm
    · have h3 : (stepT ⟨j', qs', r', w'⟩ b).2.2.1.val = q.2.2.1.val :=
        congrArg (fun x : St => x.2.2.1.val) h
      rw [stepT_normal_r_val j' qs' r' w' hlt b] at h3
      rw [← h3, hprof]
    · have h4 : (stepT ⟨j', qs', r', w'⟩ b).2.2.2.val = q.2.2.2.val :=
        congrArg (fun x : St => x.2.2.2.val) h
      rw [stepT_normal_w_val j' qs' r' w' hlt b] at h4
      exact h4.symm
  · have hj14 : j'.val = 14 := by have := j'.isLt; omega
    have hje : j' = (14 : Fin 15) := Fin.ext hj14
    subst hje
    have h1 : (stepT ⟨(14 : Fin 15), qs', r', w'⟩ b).1.val = q.1.val :=
      congrArg (fun x : St => x.1.val) h
    rw [stepT_seal_fst qs' r' w' b] at h1
    omega

/-- 正相位目标的后向构造：满足数值条件的源一步到达目标。 -/
theorem stepT_pred_hit (j : Fin 15) (hj : 0 < j.val) (qs : Fin 10 → Fin 2048)
    (r : Fin (2 ^ prof j)) (w : Fin (2 ^ (j : ℕ)))
    (r' : Fin (2 ^ prof (predJ j hj))) (b : Bool)
    (hmod : r'.val % 2 ^ prof j = r.val) (hb : w.val % 2 = b2n b) :
    stepT ⟨predJ j hj, qs, r', wPred j hj w⟩ b = ⟨j, qs, r, w⟩ := by
  have hlt := predJ_lt_14 j hj
  have hs : (⟨(predJ j hj).val + 1, by
      rw [predJ_val j hj]; have := j.isLt; omega⟩ : Fin 15) = j := predJ_succ_eq j hj
  have hprof : prof (⟨(predJ j hj).val + 1, by
      rw [predJ_val j hj]; have := j.isLt; omega⟩ : Fin 15) = prof j := by rw [hs]
  change (⟨(stepT ⟨predJ j hj, qs, r', wPred j hj w⟩ b).1,
      (stepT ⟨predJ j hj, qs, r', wPred j hj w⟩ b).2.1,
      (stepT ⟨predJ j hj, qs, r', wPred j hj w⟩ b).2.2.1,
      (stepT ⟨predJ j hj, qs, r', wPred j hj w⟩ b).2.2.2⟩ : St) =
    ⟨j, qs, r, w⟩
  apply mk_St_eq
  · rw [stepT_normal_fst (predJ j hj) qs r' (wPred j hj w) hlt b]
    exact hs
  · rw [stepT_normal_qs (predJ j hj) qs r' (wPred j hj w) hlt b]
  · rw [stepT_normal_r_val (predJ j hj) qs r' (wPred j hj w) hlt b]
    rw [hprof]
    exact hmod
  · rw [stepT_normal_w_val (predJ j hj) qs r' (wPred j hj w) hlt b]
    show 2 * (wPred j hj w).val + b2n b = w.val
    rw [wPred_val, ← hb]
    exact Nat.div_add_mod w.val 2

/-- 正相位前驱的质量比：纤维大小 `2^Δ` 乘以前驱层质量恰为 `2π(q)`。 -/
theorem piT_pred_ratio (j : Fin 15) (hj : 0 < j.val) (qs : Fin 10 → Fin 2048)
    (r : Fin (2 ^ prof j)) (w : Fin (2 ^ (j : ℕ)))
    (r' : Fin (2 ^ prof (predJ j hj))) (w' : Fin (2 ^ ((predJ j hj) : ℕ))) :
    (2 : ℚ) ^ (prof (predJ j hj) - prof j) * piT ⟨predJ j hj, qs, r', w'⟩ =
      2 * piT ⟨j, qs, r, w⟩ := by
  have hle : prof j ≤ prof (predJ j hj) := prof_predJ_ge j hj
  have hpred : (predJ j hj).val + 1 = j.val := by
    rw [predJ_val j hj]
    omega
  have hexp : (prof (predJ j hj) - prof j) + (110 + j.val + prof j) =
      110 + (predJ j hj).val + prof (predJ j hj) + 1 := by
    rw [← hpred]
    have hsum : prof j + (prof (predJ j hj) - prof j) = prof (predJ j hj) :=
      Nat.add_sub_cancel' hle
    omega
  unfold piT
  have h15 : (15 : ℚ) ≠ 0 := by norm_num
  field_simp
  rw [← pow_succ, ← pow_add, hexp]

theorem b2n_inj {b₁ b₂ : Bool} (h : b2n b₁ = b2n b₂) : b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp_all [b2n]

theorem two_mul_div_add_eq (w : ℕ) (b : Bool) :
    (2 * (w / 2) + b2n b = w) ↔ (w % 2 = b2n b) := by
  constructor
  · intro h
    have h2 := congrArg (fun x => x % 2) h
    rw [mod_two_mul_add (w / 2) (b2n b) (b2n_lt_two b)] at h2
    exact h2.symm
  · intro h
    rw [← h]
    exact Nat.div_add_mod w 2

/-! ## 四、`mod` 纤维的计数与常数和 -/

theorem pow_sub_add {P p : ℕ} (hp : p ≤ P) : 2 ^ (P - p) * 2 ^ p = 2 ^ P := by
  rw [← pow_add]
  congr 1
  omega

/-- 纤维参数 `r + 2^p·t` 落在 `Fin (2^P)` 内。 -/
theorem add_mul_pow_lt {P p : ℕ} (hp : p ≤ P) (r : Fin (2 ^ p))
    (t : Fin (2 ^ (P - p))) : r.val + 2 ^ p * t.val < 2 ^ P := by
  have ht : t.val + 1 ≤ 2 ^ (P - p) := Nat.succ_le_of_lt t.isLt
  have h2 : 2 ^ (P - p) * 2 ^ p = 2 ^ P := pow_sub_add hp
  calc r.val + 2 ^ p * t.val < 2 ^ p + 2 ^ p * t.val := by
        have := r.isLt
        omega
    _ = 2 ^ p * (t.val + 1) := by ring
    _ ≤ 2 ^ p * 2 ^ (P - p) := Nat.mul_le_mul_left _ ht
    _ = 2 ^ P := by rw [mul_comm, h2]

/-- 纤维 `{r' : Fin (2^P) // r' ≡ r (mod 2^p)}` 恰是区间 `r + 2^p·t`（`t < 2^(P-p)`）。 -/
theorem fiber_mod_eq_image {P p : ℕ} (hp : p ≤ P) (r : Fin (2 ^ p)) :
    Finset.univ.filter (fun r' : Fin (2 ^ P) => r'.val % 2 ^ p = r.val) =
      Finset.image (fun t : Fin (2 ^ (P - p)) =>
        (⟨r.val + 2 ^ p * t.val, add_mul_pow_lt hp r t⟩ : Fin (2 ^ P))) Finset.univ := by
  ext r'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hr
    refine ⟨⟨r'.val / 2 ^ p, ?_⟩, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (by positivity)]
      rw [pow_sub_add hp]
      exact r'.isLt
    · apply Fin.ext
      show r.val + 2 ^ p * (r'.val / 2 ^ p) = r'.val
      have h := Nat.div_add_mod r'.val (2 ^ p)
      rw [hr] at h
      omega
  · rintro ⟨t, rfl⟩
    show (r.val + 2 ^ p * t.val) % 2 ^ p = r.val
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]

theorem fiber_mod_card {P p : ℕ} (hp : p ≤ P) (r : Fin (2 ^ p)) :
    (Finset.univ.filter (fun r' : Fin (2 ^ P) => r'.val % 2 ^ p = r.val)).card =
      2 ^ (P - p) := by
  rw [fiber_mod_eq_image hp r, Finset.card_image_of_injective]
  · simp
  · intro t₁ t₂ h
    have h' : r.val + 2 ^ p * t₁.val = r.val + 2 ^ p * t₂.val := congrArg Fin.val h
    have h2 : 2 ^ p * t₁.val = 2 ^ p * t₂.val := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by positivity) h2)

theorem sum_fiber_const {P p : ℕ} (hp : p ≤ P) (r : Fin (2 ^ p)) (c : ℚ) :
    (∑ r' : Fin (2 ^ P), if r'.val % 2 ^ p = r.val then c else 0) =
      (2 : ℚ) ^ (P - p) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, fiber_mod_card hp r, nsmul_eq_mul]
  push_cast
  ring

/-! ## 五、正相位目标的一步入质量 -/

/-- 正相位目标的一步前驱和：`j > 0` 时 `A_b(q) = [w 奇偶 = b] · 2π(q)`。 -/
theorem sum_preimage_lt (j : Fin 15) (hj : 0 < j.val) (qs : Fin 10 → Fin 2048)
    (r : Fin (2 ^ prof j)) (w : Fin (2 ^ (j : ℕ))) (b : Bool) :
    (∑ p : St, if stepT p b = ⟨j, qs, r, w⟩ then piT p else 0) =
      if w.val % 2 = b2n b then 2 * piT ⟨j, qs, r, w⟩ else 0 := by
  have hqj : (0 : ℕ) < (⟨j, qs, r, w⟩ : St).1.val := hj
  -- 层内条件特征
  have hcond : ∀ (r' : Fin (2 ^ prof (predJ j hj)))
      (w' : Fin (2 ^ ((predJ j hj) : ℕ))),
      (stepT ⟨predJ j hj, qs, r', w'⟩ b = ⟨j, qs, r, w⟩) ↔
        (r'.val % 2 ^ prof j = r.val ∧ 2 * w'.val + b2n b = w.val) := by
    intro r' w'
    constructor
    · intro hstep
      have hf := stepT_pos_forward (q := (⟨j, qs, r, w⟩ : St)) hstep hqj
      exact ⟨hf.2.2.1.symm, hf.2.2.2.symm⟩
    · rintro ⟨hmod, hw⟩
      have hw' : w' = wPred j hj w := by
        apply Fin.ext
        show w'.val = (wPred j hj w).val
        rw [wPred_val]
        have h3 := congrArg (fun x => x / 2) hw
        rw [div_two_mul_add w'.val (b2n b) (b2n_lt_two b)] at h3
        exact h3
      have hb : w.val % 2 = b2n b := by
        have h2 := congrArg (fun x => x % 2) hw
        rw [mod_two_mul_add w'.val (b2n b) (b2n_lt_two b)] at h2
        exact h2.symm
      rw [hw']
      exact stepT_pred_hit j hj qs r w r' b hmod hb
  rw [Fintype.sum_sigma]
  refine (Fintype.sum_eq_single (predJ j hj) ?_).trans ?_
  · intro j' hj'
    refine Finset.sum_eq_zero (fun x _ => ?_)
    obtain ⟨qs', r', w'⟩ := x
    apply if_neg
    intro hstep
    have hf := stepT_pos_forward (q := (⟨j, qs, r, w⟩ : St)) hstep hqj
    have hval : j'.val + 1 = j.val := hf.1
    have : j' = predJ j hj := by
      apply Fin.ext
      show j'.val = j.val - 1
      omega
    exact hj' this
  · simp only [Fintype.sum_prod_type]
    refine (Fintype.sum_eq_single qs ?_).trans ?_
    · intro qs' hqs'
      refine Finset.sum_eq_zero (fun r' _ => ?_)
      refine Finset.sum_eq_zero (fun w' _ => ?_)
      apply if_neg
      intro hstep
      have hf := stepT_pos_forward (q := (⟨j, qs, r, w⟩ : St)) hstep hqj
      exact hqs' hf.2.1.symm
    · have hinner_w : ∀ r' : Fin (2 ^ prof (predJ j hj)),
          (∑ w' : Fin (2 ^ ((predJ j hj) : ℕ)),
              (if stepT ⟨predJ j hj, qs, r', w'⟩ b = ⟨j, qs, r, w⟩ then
                piT ⟨predJ j hj, qs, r', w'⟩ else (0 : ℚ)))
            = if (r'.val % 2 ^ prof j = r.val ∧ w.val % 2 = b2n b) then
                piT ⟨predJ j hj, qs, r', wPred j hj w⟩ else 0 := by
        intro r'
        have hpar : (2 * (wPred j hj w).val + b2n b = w.val) ↔
            (w.val % 2 = b2n b) := by
          rw [wPred_val]
          exact two_mul_div_add_eq w.val b
        have hside : ∀ w' : Fin (2 ^ ((predJ j hj) : ℕ)), w' ≠ wPred j hj w →
            (if stepT ⟨predJ j hj, qs, r', w'⟩ b = ⟨j, qs, r, w⟩ then
              piT ⟨predJ j hj, qs, r', w'⟩ else (0 : ℚ)) = 0 := by
          intro w' hw'
          apply if_neg
          rw [hcond r' w']
          rintro ⟨-, h2⟩
          apply hw'
          apply Fin.ext
          show w'.val = (wPred j hj w).val
          rw [wPred_val]
          have h3 := congrArg (fun x => x / 2) h2
          rw [div_two_mul_add w'.val (b2n b) (b2n_lt_two b)] at h3
          exact h3
        refine (Fintype.sum_eq_single (wPred j hj w) hside).trans ?_
        by_cases hQ : r'.val % 2 ^ prof j = r.val ∧ w.val % 2 = b2n b
        · have hP : stepT ⟨predJ j hj, qs, r', wPred j hj w⟩ b = ⟨j, qs, r, w⟩ :=
            (hcond r' (wPred j hj w)).mpr ⟨hQ.1, hpar.mpr hQ.2⟩
          simp [hP, hQ]
        · have hP : ¬ (stepT ⟨predJ j hj, qs, r', wPred j hj w⟩ b = ⟨j, qs, r, w⟩) := by
            intro h
            exact hQ ⟨((hcond r' (wPred j hj w)).mp h).1,
              hpar.mp ((hcond r' (wPred j hj w)).mp h).2⟩
          simp [hP, hQ]
      rw [Finset.sum_congr rfl (fun r' _ => hinner_w r')]
      have hle : prof j ≤ prof (predJ j hj) := prof_predJ_ge j hj
      by_cases hp : w.val % 2 = b2n b
      · rw [if_pos hp]
        have hcongr : ∀ r' : Fin (2 ^ prof (predJ j hj)),
            (if (r'.val % 2 ^ prof j = r.val ∧ w.val % 2 = b2n b) then
              piT ⟨predJ j hj, qs, r', wPred j hj w⟩ else (0 : ℚ))
              = (if r'.val % 2 ^ prof j = r.val then
                piT ⟨predJ j hj, qs, r', wPred j hj w⟩ else (0 : ℚ)) := by
          intro r'
          by_cases hr : r'.val % 2 ^ prof j = r.val <;> simp [hr, hp]
        rw [Finset.sum_congr rfl (fun r' _ => hcongr r')]
        have hconst : ∀ r' : Fin (2 ^ prof (predJ j hj)),
            (if r'.val % 2 ^ prof j = r.val then
              piT ⟨predJ j hj, qs, r', wPred j hj w⟩ else (0 : ℚ))
              = (if r'.val % 2 ^ prof j = r.val then
                piT ⟨predJ j hj, qs, ⟨0, by positivity⟩, wPred j hj w⟩ else (0 : ℚ)) := by
          intro r'
          by_cases hr : r'.val % 2 ^ prof j = r.val
          · rw [if_pos hr, if_pos hr]
            simp [piT]
          · rw [if_neg hr, if_neg hr]
        rw [Finset.sum_congr rfl (fun r' _ => hconst r')]
        rw [sum_fiber_const hle r
          (piT ⟨predJ j hj, qs, ⟨0, by positivity⟩, wPred j hj w⟩)]
        exact piT_pred_ratio j hj qs r w ⟨0, by positivity⟩ (wPred j hj w)
      · rw [if_neg hp]
        refine Finset.sum_eq_zero (fun r' _ => ?_)
        simp [hp]

/-- **`j > 0` 的平稳推进**：正相位处 `QAdvance` 保持 `π`（封块层 `j=0` 见下）。 -/
theorem tier_stat_pos (q : St) (hj : 0 < q.1.val) :
    QAdvance stepT0 stepT1 piT q = piT q := by
  obtain ⟨j, qs, r, w⟩ := q
  have hs0 : (∑ p : St, if stepT0 p = (⟨j, qs, r, w⟩ : St) then piT p else 0) =
      (∑ p : St, if stepT p false = (⟨j, qs, r, w⟩ : St) then piT p else 0) := rfl
  have hs1 : (∑ p : St, if stepT1 p = (⟨j, qs, r, w⟩ : St) then piT p else 0) =
      (∑ p : St, if stepT p true = (⟨j, qs, r, w⟩ : St) then piT p else 0) := rfl
  rw [QAdvance_unfold, hs0, hs1, sum_preimage_lt j hj qs r w false,
    sum_preimage_lt j hj qs r w true]
  rcases Nat.mod_two_eq_zero_or_one w.val with h | h
  · rw [h]
    norm_num [b2n]
  · rw [h]
    norm_num [b2n]

/-! ## 六、封块层（`j = 0` 目标） -/

/-- `Fin (2 ^ prof 0)` 与 `Fin 2048` 的同一性（`prof 0 = 11`）。 -/
def rcast (r : Fin (2 ^ prof (0 : Fin 15))) : Fin 2048 := r

theorem rcast_val (r : Fin (2 ^ prof (0 : Fin 15))) : (rcast r).val = r.val := rfl

/-- 由目标队列与残片反推旧队列：`0..8` 格后移一格，第 9 格由 `dataBits r` 恢复。 -/
def unpush (qs : Fin 10 → Fin 2048) (r : Fin 2048) : Fin 10 → Fin 2048 :=
  fun i => if h : i.val = 9 then dataBits r
    else qs ⟨i.val + 1, by have := i.isLt; omega⟩

theorem unpush_apply_lt {qs : Fin 10 → Fin 2048} {r : Fin 2048}
    {i : Fin 10} (hi : i.val ≠ 9) :
    unpush qs r i = qs ⟨i.val + 1, by have := i.isLt; omega⟩ := by
  unfold unpush
  rw [dif_neg hi]

theorem unpush_apply_last (qs : Fin 10 → Fin 2048) (r : Fin 2048) :
    unpush qs r ⟨9, by norm_num⟩ = dataBits r := by
  unfold unpush
  rw [dif_pos rfl]

theorem dataBits_unpush (qs : Fin 10 → Fin 2048) (r : Fin 2048) :
    dataBits (unpush qs r ⟨9, by norm_num⟩) = r := by
  rw [unpush_apply_last, dataBits_invol]

theorem push_unpush (qs : Fin 10 → Fin 2048) (r : Fin 2048)
    (W : Word15) (hW : labelOf W = qs 0) :
    push (labelOf W) (unpush qs r) = qs := by
  funext i
  fin_cases i <;> simp [push, unpush, hW]

/-- 封块层前向：从相位 14 封块后的目标的分量。 -/
theorem stepT_zero_forward {qs' : Fin 10 → Fin 2048}
    {r' : Fin (2 ^ prof (14 : Fin 15))} {w' : Fin (2 ^ ((14 : Fin 15) : ℕ))}
    {q : St} {b : Bool} (h : stepT ⟨(14 : Fin 15), qs', r', w'⟩ b = q) :
    q.1 = 0 ∧ q.2.1 = push (labelOf (sealWord14 w' b)) qs' ∧
      q.2.2.1.val = (dataBits (qs' ⟨9, by omega⟩)).val ∧ q.2.2.2.val = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : (stepT ⟨(14 : Fin 15), qs', r', w'⟩ b).1 = q.1 :=
      congrArg (fun x : St => x.1) h
    rw [stepT_seal_fst qs' r' w' b] at h1
    exact h1.symm
  · have h2 : (stepT ⟨(14 : Fin 15), qs', r', w'⟩ b).2.1 = q.2.1 :=
      congrArg (fun x : St => x.2.1) h
    rw [stepT_seal_qs qs' r' w' b] at h2
    exact h2.symm
  · have h3 : (stepT ⟨(14 : Fin 15), qs', r', w'⟩ b).2.2.1.val = q.2.2.1.val :=
      congrArg (fun x : St => x.2.2.1.val) h
    rw [stepT_seal_r_val qs' r' w' b] at h3
    exact h3.symm
  · have h4 : (stepT ⟨(14 : Fin 15), qs', r', w'⟩ b).2.2.2.val = q.2.2.2.val :=
      congrArg (fun x : St => x.2.2.2.val) h
    rw [stepT_seal_w_val qs' r' w' b] at h4
    exact h4.symm

/-- 封块层后向：满足条件的旧状态一步封到目标。 -/
theorem stepT_zero_hit (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof (0 : Fin 15)))
    (w' : Fin (2 ^ ((14 : Fin 15) : ℕ))) (b : Bool)
    (hW : labelOf (sealWord14 w' b) = qs 0) :
    stepT ⟨(14 : Fin 15), unpush qs (rcast r), ⟨0, by norm_num⟩, w'⟩ b =
      ⟨(0 : Fin 15), qs, r, (0 : Fin (2 ^ ((0 : Fin 15) : ℕ)))⟩ := by
  change (⟨(stepT ⟨(14 : Fin 15), unpush qs (rcast r), ⟨0, by norm_num⟩, w'⟩ b).1,
      (stepT ⟨(14 : Fin 15), unpush qs (rcast r), ⟨0, by norm_num⟩, w'⟩ b).2.1,
      (stepT ⟨(14 : Fin 15), unpush qs (rcast r), ⟨0, by norm_num⟩, w'⟩ b).2.2.1,
      (stepT ⟨(14 : Fin 15), unpush qs (rcast r), ⟨0, by norm_num⟩, w'⟩ b).2.2.2⟩ : St) =
    ⟨(0 : Fin 15), qs, r, (0 : Fin (2 ^ ((0 : Fin 15) : ℕ)))⟩
  apply mk_St_eq
  · rw [stepT_seal_fst]
  · rw [stepT_seal_qs]
    exact push_unpush qs (rcast r) (sealWord14 w' b) hW
  · rw [stepT_seal_r_val]
    rw [dataBits_unpush]
    exact rcast_val r
  · rw [stepT_seal_w_val]
    rfl

/-- 每个输入位 `b` 的封块前驱个数和（两支合计 16）。 -/
theorem sum_seal_count (a0 : Fin 2048) :
    (∑ b : Bool, ∑ w : Fin (2 ^ 14),
        if labelOf (sealWord14 w b) = a0 then (1 : ℚ) else 0) = 16 := by
  have hbool : (∑ b : Bool, ∑ w : Fin (2 ^ 14),
        if labelOf (sealWord14 w b) = a0 then (1 : ℚ) else 0) =
      (∑ w : Fin (2 ^ 14), if labelOf (sealWord14 w false) = a0 then (1 : ℚ) else 0) +
      (∑ w : Fin (2 ^ 14), if labelOf (sealWord14 w true) = a0 then (1 : ℚ) else 0) := by
    rw [Fintype.univ_bool]
    simp [add_comm]
  rw [hbool]
  have hchange : (∑ w : Fin (2 ^ 14), if labelOf (sealWord14 w false) = a0 then (1 : ℚ) else 0) +
      (∑ w : Fin (2 ^ 14), if labelOf (sealWord14 w true) = a0 then (1 : ℚ) else 0) =
      ∑ W : Word15, if labelOf W = a0 then (1 : ℚ) else 0 := by
    have h2 : ∀ w : Fin (2 ^ 14),
        (if labelOf (sealWord14 w false) = a0 then (1 : ℚ) else 0) +
        (if labelOf (sealWord14 w true) = a0 then (1 : ℚ) else 0) =
          ∑ i : Fin 2,
            if labelOf (sealWord14 w (decide (i.val = 1))) = a0 then (1 : ℚ) else 0 := by
      intro w
      rw [Fin.sum_univ_two]
      norm_num
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun w _ => h2 w)]
    let e : Fin (2 ^ 14) × Fin 2 ≃ Word15 :=
      (finProdFinEquiv (m := 2 ^ 14) (n := 2)).trans
        (finCongr (by norm_num : 2 ^ 14 * 2 = 2 ^ 15))
    have he : ∀ p : Fin (2 ^ 14) × Fin 2, (e p).val = 2 * p.1.val + p.2.val := by
      intro p
      obtain ⟨w, i⟩ := p
      simp [e, finProdFinEquiv]
      omega
    have hcongr : ∀ p : Fin (2 ^ 14) × Fin 2,
        (if labelOf (sealWord14 p.1 (decide (p.2.val = 1))) = a0 then (1 : ℚ) else 0)
          = (if labelOf (e p) = a0 then (1 : ℚ) else 0) := by
      intro p
      obtain ⟨w, i⟩ := p
      have hs : sealWord14 w (decide (i.val = 1)) = e (w, i) := by
        apply Fin.ext
        show 2 * w.val + b2n (decide (i.val = 1)) = (e (w, i)).val
        rw [he (w, i)]
        congr 1
        have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
        rcases hi with h | h <;> simp [b2n, h]
      rw [hs]
    have hrew : (∑ w : Fin (2 ^ 14), ∑ i : Fin 2,
          if labelOf (sealWord14 w (decide (i.val = 1))) = a0 then (1 : ℚ) else 0)
        = ∑ w : Fin (2 ^ 14), ∑ i : Fin 2,
          (if labelOf (e (w, i)) = a0 then (1 : ℚ) else 0) := by
      refine Finset.sum_congr rfl (fun w _ => ?_)
      refine Finset.sum_congr rfl (fun i _ => ?_)
      exact hcongr (w, i)
    rw [hrew]
    rw [← Fintype.sum_prod_type (f := fun p : Fin (2 ^ 14) × Fin 2 =>
      if labelOf (e p) = a0 then (1 : ℚ) else 0)]
    exact (Fintype.sum_equiv e
      (fun p : Fin (2 ^ 14) × Fin 2 => if labelOf (e p) = a0 then (1 : ℚ) else 0)
      (fun W : Word15 => if labelOf W = a0 then (1 : ℚ) else 0)
      (fun p => rfl)).symm
  rw [hchange, sum_fiber_one]

/-- 封块层的一步前驱和。 -/
theorem sum_preimage_zero (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof (0 : Fin 15)))
    (b : Bool) :
    (∑ p : St, if stepT p b = ⟨(0 : Fin 15), qs, r, (0 : Fin (2 ^ ((0 : Fin 15) : ℕ)))⟩ then piT p else 0) =
      ∑ w' : Fin (2 ^ 14),
        if labelOf (sealWord14 w' b) = qs 0 then
          piT ⟨(14 : Fin 15), unpush qs (rcast r), ⟨0, by norm_num⟩, w'⟩ else 0 := by
  have hcond0 : ∀ (qs' : Fin 10 → Fin 2048) (r' : Fin (2 ^ prof (14 : Fin 15)))
      (w' : Fin (2 ^ ((14 : Fin 15) : ℕ))),
      (stepT ⟨(14 : Fin 15), qs', r', w'⟩ b = ⟨(0 : Fin 15), qs, r, (0 : Fin (2 ^ ((0 : Fin 15) : ℕ)))⟩) ↔
        (qs' = unpush qs (rcast r) ∧ labelOf (sealWord14 w' b) = qs 0) := by
    intro qs' r' w'
    constructor
    · intro hstep
      have hf := stepT_zero_forward (q := (⟨(0 : Fin 15), qs, r, (0 : Fin (2 ^ ((0 : Fin 15) : ℕ)))⟩ : St)) hstep
      have hpush : push (labelOf (sealWord14 w' b)) qs' = qs := hf.2.1.symm
      have hW : labelOf (sealWord14 w' b) = qs 0 := by
        have hp := congrFun hpush 0
        rw [push_zero] at hp
        exact hp
      have hdata : qs' ⟨9, by norm_num⟩ = dataBits (rcast r) := by
        have h := hf.2.2.1
        have h1 : dataBits (qs' ⟨9, by norm_num⟩) = rcast r := by
          apply Fin.ext
          rw [rcast_val]
          exact h.symm
        rw [← h1, dataBits_invol]
      have hqs : qs' = unpush qs (rcast r) := by
        funext i
        by_cases h9 : i.val = 9
        · have hi : i = ⟨9, by norm_num⟩ := Fin.ext h9
          rw [hi, unpush_apply_last]
          exact hdata
        · have hlt : i.val < 9 := by have := i.isLt; omega
          obtain ⟨k, hk⟩ : ∃ k : Fin 9, k.val = i.val := ⟨⟨i.val, hlt⟩, rfl⟩
          have hi : i = k.castSucc := Fin.ext (by simp [hk])
          rw [hi, unpush_apply_lt (by have := k.isLt; omega)]
          have hp := congrFun hpush ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
          rw [push_succ] at hp
          rw [hp]
          rfl
      exact ⟨hqs, hW⟩
    · rintro ⟨rfl, hW⟩
      have hr0 : r' = (⟨0, by norm_num⟩ : Fin (2 ^ prof (14 : Fin 15))) := by
        apply Fin.ext
        show r'.val = 0
        have h2 : (2 : ℕ) ^ prof (14 : Fin 15) = 1 := by
          rw [prof_fourteen]
          norm_num
        have := r'.isLt
        omega
      rw [hr0]
      exact stepT_zero_hit qs r w' b hW
  rw [Fintype.sum_sigma]
  refine (Fintype.sum_eq_single (14 : Fin 15) ?_).trans ?_
  · intro j' hj'
    refine Finset.sum_eq_zero (fun x _ => ?_)
    obtain ⟨qs', r', w'⟩ := x
    apply if_neg
    intro hstep
    by_cases hlt : j'.val < 14
    · have h1 : (stepT ⟨j', qs', r', w'⟩ b).1 =
          ((⟨(0 : Fin 15), qs, r, (0 : Fin (2 ^ ((0 : Fin 15) : ℕ)))⟩ : St)).1 :=
        congrArg (fun x : St => x.1) hstep
      rw [stepT_normal_fst j' qs' r' w' hlt b] at h1
      have hz : ((⟨(0 : Fin 15), qs, r, (0 : Fin (2 ^ ((0 : Fin 15) : ℕ)))⟩ : St)).1.val = 0 := rfl
      have h2 := congrArg Fin.val h1
      simp only [Fin.val_mk] at h2
      omega
    · have hj14 : j'.val = 14 := by have := j'.isLt; omega
      exact hj' (Fin.ext hj14)
  · rw [Fintype.sum_prod_type]
    refine (Fintype.sum_eq_single (unpush qs (rcast r)) ?_).trans ?_
    · intro qs' hqs'
      refine Finset.sum_eq_zero (fun x _ => ?_)
      obtain ⟨r', w'⟩ := x
      apply if_neg
      intro hstep
      exact hqs' ((hcond0 qs' r' w').mp hstep).1
    · rw [Fintype.sum_prod_type]
      refine (Fintype.sum_eq_single
        (⟨0, by norm_num⟩ : Fin (2 ^ prof (14 : Fin 15))) ?_).trans ?_
      · intro r' hr'
        have hr'0 : r' = (⟨0, by norm_num⟩ : Fin (2 ^ prof (14 : Fin 15))) := by
          apply Fin.ext
          show r'.val = 0
          have h2 : (2 : ℕ) ^ prof (14 : Fin 15) = 1 := by
            norm_num [prof_fourteen]
          have hlt := r'.isLt
          omega
        exact absurd hr'0 hr'
      · refine Finset.sum_congr rfl (fun w' _ => ?_)
        by_cases hW : labelOf (sealWord14 w' b) = qs 0
        · have hstep := stepT_zero_hit qs r w' b hW
          rw [if_pos hstep, if_pos hW]
        · have hstep : stepT ⟨(14 : Fin 15), unpush qs (rcast r), ⟨0, by norm_num⟩, w'⟩ b ≠
              ⟨(0 : Fin 15), qs, r, (0 : Fin (2 ^ ((0 : Fin 15) : ℕ)))⟩ := by
            intro h
            exact hW ((hcond0 (unpush qs (rcast r)) ⟨0, by norm_num⟩ w').mp h).2
          rw [if_neg hstep, if_neg hW]

/-- 封块前驱的质量比：每个前驱质量 `π(q)/8`。 -/
theorem piT_zero_ratio (qs : Fin 10 → Fin 2048) (r : Fin (2 ^ prof (0 : Fin 15)))
    (w' : Fin (2 ^ ((14 : Fin 15) : ℕ))) (b : Bool) :
    piT ⟨(14 : Fin 15), unpush qs (rcast r), ⟨0, by norm_num⟩, w'⟩ =
      piT ⟨(0 : Fin 15), qs, r, (0 : Fin (2 ^ ((0 : Fin 15) : ℕ)))⟩ / 8 := by
  unfold piT
  norm_num [prof_zero, prof_fourteen]

/-- **`j = 0` 的平稳推进**。 -/
theorem tier_stat_zero (q : St) (h0 : q.1.val = 0) :
    QAdvance stepT0 stepT1 piT q = piT q := by
  obtain ⟨j, qs, r, w⟩ := q
  obtain rfl : j = (0 : Fin 15) := Fin.ext h0
  obtain rfl : w = (0 : Fin (2 ^ ((0 : Fin 15) : ℕ))) := by
    apply Fin.ext
    show w.val = 0
    have h2 : (2 : ℕ) ^ ((0 : Fin 15) : ℕ) = 1 := by norm_num
    have := w.isLt
    omega
  have hs0 : (∑ p : St, if stepT0 p = (⟨(0 : Fin 15), qs, r, 0⟩ : St) then piT p else 0) =
      (∑ p : St, if stepT p false = (⟨(0 : Fin 15), qs, r, 0⟩ : St) then piT p else 0) := rfl
  have hs1 : (∑ p : St, if stepT1 p = (⟨(0 : Fin 15), qs, r, 0⟩ : St) then piT p else 0) =
      (∑ p : St, if stepT p true = (⟨(0 : Fin 15), qs, r, 0⟩ : St) then piT p else 0) := rfl
  rw [QAdvance_unfold, hs0, hs1, sum_preimage_zero qs r false,
    sum_preimage_zero qs r true]
  have hfac : ∀ b : Bool,
      (∑ w' : Fin (2 ^ 14),
        if labelOf (sealWord14 w' b) = qs 0 then
          piT ⟨(14 : Fin 15), unpush qs (rcast r), ⟨0, by norm_num⟩, w'⟩ else 0)
        = piT ⟨(0 : Fin 15), qs, r, 0⟩ / 8 *
            ∑ w' : Fin (2 ^ 14),
              if labelOf (sealWord14 w' b) = qs 0 then (1 : ℚ) else 0 := by
    intro b
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w' _ => ?_)
    by_cases hW : labelOf (sealWord14 w' b) = qs 0
    · have hs := piT_zero_ratio qs r w' b
      rw [if_pos hW, if_pos hW, hs]
      ring
    · rw [if_neg hW, if_neg hW, mul_zero]
  rw [hfac false, hfac true]
  have hbf : (∑ w' : Fin (2 ^ 14),
        if labelOf (sealWord14 w' false) = qs 0 then (1 : ℚ) else 0) +
      (∑ w' : Fin (2 ^ 14),
        if labelOf (sealWord14 w' true) = qs 0 then (1 : ℚ) else 0) = 16 := by
    have hc := sum_seal_count (qs 0)
    rw [← hc]
    rw [Fintype.univ_bool]
    simp [add_comm]
  set a : ℚ := piT ⟨(0 : Fin 15), qs, r, (0 : Fin (2 ^ ((0 : Fin 15) : ℕ)))⟩ / 8 with ha
  set cf : ℚ := ∑ w' : Fin (2 ^ 14),
    if labelOf (sealWord14 w' false) = qs 0 then (1 : ℚ) else 0 with hcf
  set ct : ℚ := ∑ w' : Fin (2 ^ 14),
    if labelOf (sealWord14 w' true) = qs 0 then (1 : ℚ) else 0 with hct
  have hbf' : cf + ct = 16 := by rw [hcf, hct]; exact hbf
  calc (a * cf + a * ct) / 2 = a * (cf + ct) / 2 := by ring
    _ = a * 16 / 2 := by rw [hbf']
    _ = 8 * a := by ring
    _ = piT ⟨(0 : Fin 15), qs, r, (0 : Fin (2 ^ ((0 : Fin 15) : ℕ)))⟩ := by
        rw [ha]; ring

/-- **Tier 126 位机平稳律**（题书 §5 的 `hstat` 组件）。 -/
theorem tier_stat : QIsStationary stepT0 stepT1 piT := by
  intro q
  have hconv : (∑ p, piT p * (if stepT0 p = q then (1 : ℚ) else 0) +
      ∑ p, piT p * (if stepT1 p = q then (1 : ℚ) else 0)) / 2 =
        QAdvance stepT0 stepT1 piT q := by
    rw [QAdvance_unfold]
    have h0 : (∑ p, piT p * (if stepT0 p = q then (1 : ℚ) else 0)) =
        ∑ p, (if stepT0 p = q then piT p else 0) := by
      refine Finset.sum_congr rfl (fun p _ => ?_)
      split_ifs <;> ring
    have h1 : (∑ p, piT p * (if stepT1 p = q then (1 : ℚ) else 0)) =
        ∑ p, (if stepT1 p = q then piT p else 0) := by
      refine Finset.sum_congr rfl (fun p _ => ?_)
      split_ifs <;> ring
    rw [h0, h1]
  rw [hconv]
  by_cases hj : q.1.val = 0
  · exact tier_stat_zero q hj
  · exact tier_stat_pos q (Nat.pos_of_ne_zero hj)
