/-
# MathlibEnv.V6R23.SyncExact

R23 §D.1：把 `Sync`/`SyncScore` 的真实带符号流接到等待尾的闭式。

本文件在 `MathlibEnv.V6R23.SyncExact` 命名空间下交付：

* `R : QS → ℕ`（PLAN D.1：普通态 `255+j+∑_{i=0}^{16} d_i`，等待态 `255+∑_{i=1}^{16} d_i`）；
* `Z : ℕ → QS → ℚ`，`Z m q = if m ≤ R q then g m q else (7/8) * w (m - R q)`；
* **`sync_condMean_all`**：`∀ m ≥ 1, ∀ q, u (m-1) q / syncPi q = Z m q`（真实条件均值闭式）；
* **`syncLam_hasSum_exact`**：
  `HasSum (fun m : ℕ => (syncLam (m + 1) : ℝ)) (201103 / 992 : ℝ)`；
* **`sync_tail_all_pos`**：`∀ m ≥ 287, 0 < syncLam m`（`w` 无连续 16 零 + 每个 `R∈[255,286]` 正质量）。

证明路线：对 `M` 强归纳证 `u M q = π q * Z (M+1) q`。`M=0` 用 `QU` 初值；
正相位与 B2 态用 `g_append_shift`/`g_b2_shift` 与 `R` 平移；封块类目标（普通空前缀首坐标 1
或等待态）用前驱和 `sum_preimage_normal_empty_add`/`sum_preimage_wait_add`，越过 `R` 后
按 `w` 的递推分块计数；旧标签首坐标 ±7/8 由 Hamming 码坐标平衡（`labelFirst` 条件符号和为零）
给出。不重定义 `syncLam`，不引入占位证明或非安全特性。
-/
import Mathlib
import MathlibEnv.V6R22.Sync
import MathlibEnv.V6R22.SyncScore
import MathlibEnv.V6R22.SyncTail
import MathlibEnv.V6R22.SyncTail2
import MathlibEnv.V6R23.Renewal

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R23.SyncExact

open MathlibEnv.V6R22
open MathlibEnv.V6R22.Sync
open MathlibEnv.V6R22.SyncScore
open MathlibEnv.V6R22.SyncTail
open MathlibEnv.V6R23.Renewal

/-! ## 一、`R(q)`：最老保留位的滞后 -/

/-- 最老保留位滞后 `R(q)`：普通态 `Rnorm a + j`，等待态 `Lwait a 16 + 14`。 -/
noncomputable def R : QS → ℕ
  | .inl (a, p) => Rnorm a + p.1.val
  | .inr w => Lwait w.1 16 + 14

lemma R_inl (a : SyncQueue) (p : SyncPrefix) : R (.inl (a, p)) = Rnorm a + p.1.val := rfl

lemma R_inr (w : SyncWait) : R (.inr w) = Lwait w.1 16 + 14 := rfl

lemma R_normal_eq (a : SyncQueue) (p : SyncPrefix) :
    R (.inl (a, p)) = 255 + p.1.val + cumDelayNorm a 16 := by
  rw [R_inl]
  unfold Rnorm Lnorm
  have h16 : ((16 : Fin 17) : ℕ) = 16 := by norm_num
  rw [h16]
  ring

lemma R_wait_eq (w : SyncWait) : R (.inr w) = 255 + cumDelayWait w.1 16 := by
  rw [R_inr]
  unfold Lwait
  have h16 : ((16 : Fin 17) : ℕ) = 16 := by norm_num
  rw [h16]
  ring

lemma cumDelayNorm_le_17 (a : SyncQueue) : cumDelayNorm a 16 ≤ 17 := by
  unfold cumDelayNorm
  have h : (∑ i : Fin 17, if i.val ≤ (16 : Fin 17).val then delay a i else 0) ≤
      ∑ _i : Fin 17, (1 : ℕ) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    split_ifs
    · exact delay_le_one a i
    · omega
  simpa using h

lemma cumDelayWait_le_16 (a : SyncQueue) : cumDelayWait a 16 ≤ 16 := by
  unfold cumDelayWait
  have h : (∑ i : Fin 17, if 1 ≤ i.val ∧ i.val ≤ (16 : Fin 17).val then delay a i else 0) ≤
      ∑ i : Fin 17, if 1 ≤ i.val then (1 : ℕ) else 0 := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    by_cases hi : 1 ≤ i.val ∧ i.val ≤ (16 : Fin 17).val
    · rw [if_pos hi, if_pos hi.1]; exact delay_le_one a i
    · rw [if_neg hi]
      by_cases h1 : 1 ≤ i.val
      · rw [if_pos h1]; omega
      · rw [if_neg h1]
  have hsum : (∑ i : Fin 17, if 1 ≤ i.val then (1 : ℕ) else 0) = 16 := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if 1 ≤ i then (1 : ℕ) else 0) 17]
    decide
  omega

lemma R_ge (q : QS) : 255 ≤ R q := by
  rcases q with ⟨a, p⟩ | w
  · rw [R_normal_eq]
    have := cumDelayNorm_le_17 a
    omega
  · rw [R_wait_eq]
    have := cumDelayWait_le_16 w.1
    omega

lemma R_le (q : QS) : R q ≤ 286 := by
  rcases q with ⟨a, p⟩ | w
  · rw [R_normal_eq]
    have := cumDelayNorm_le_17 a
    have := p.1.isLt
    omega
  · rw [R_wait_eq]
    have := cumDelayWait_le_16 w.1
    omega

lemma R_empty (a : SyncQueue) : R (.inl (a, emptyPrefix)) = 255 + cumDelayNorm a 16 := by
  rw [R_normal_eq]
  simp [emptyPrefix]

lemma R_empty_of_true (a : SyncQueue) (ha : labelFirst (a 0) = true) :
    R (.inl (a, emptyPrefix)) = 255 + cumDelayWait a 16 := by
  rw [R_empty, cumDelayNorm_eq_delay0_add_wait]
  have hd : delay a 0 = 0 := by
    unfold delay
    rw [ha]
    rfl
  rw [hd, zero_add]

/-- `B1` 目标 `(a, emptyPrefix)` 与 `B2` 目标 `(a, emptyPrefix)` 的 `R` 平移。 -/
lemma R_empty_false (a : SyncQueue) (haf : labelFirst (a 0) = false) :
    R (.inl (a, emptyPrefix)) = R (.inr (⟨a, haf⟩ : SyncWait)) + 1 := by
  rw [R_empty, R_wait_eq, cumDelayNorm_eq_delay0_add_wait]
  have hd : delay a 0 = 1 := by
    unfold delay
    rw [haf]
    rfl
  rw [hd]
  simp only [Subtype.coe_mk]
  omega

lemma R_predPrefix {a : SyncQueue} {j : Fin 15} (hj : 0 < j.val) (w : Fin (2 ^ j.val)) :
    R (.inl (a, predPrefix j w)) + 1 = R (.inl (a, ⟨j, w⟩)) := by
  rw [R_inl, R_inl]
  have h1 : 1 ≤ j.val := hj
  have h : (predPrefix j w).1.val + 1 = j.val := by
    rw [predPrefix_first_val]
    omega
  rw [add_assoc, h]

lemma located_le_R {m : ℕ} {q : QS} (h : Located m q) : m ≤ R q := by
  rcases q with ⟨a, p⟩ | w
  · obtain ⟨j, w⟩ := p
    rcases h with hpre | ⟨b, hb⟩
    · rw [R_inl, Rnorm]; unfold Lnorm
      have := j.isLt
      have hc : 0 ≤ cumDelayNorm a 16 := Nat.zero_le _
      omega
    · change Lnorm a j.val b ≤ m ∧ m ≤ Lnorm a j.val b + 14 at hb
      rw [R_inl, Rnorm]
      have hle : Lnorm a j.val b ≤ Lnorm a j.val 16 := by
        by_cases hb16 : b.val = 16
        · have : b = 16 := Fin.ext hb16
          subst this; exact le_refl _
        · have hlt : b.val < 16 := by have := b.isLt; omega
          have hst := Lnorm_strict a j.val (b1 := b) (b2 := 16) hlt
          omega
      have hLj : Lnorm a j.val 16 = j.val + Lnorm a 0 16 := by
        unfold Lnorm
        ring
      have hvalj : (⟨j, w⟩ : SyncPrefix).1.val = j.val := rfl
      rw [hvalj]
      omega
  · rcases h with ⟨b, hb⟩
    change Lwait w.1 b ≤ m ∧ m ≤ Lwait w.1 b + 14 at hb
    rw [R_inr]
    have hle : Lwait w.1 b ≤ Lwait w.1 16 := by
      by_cases hb16 : b.val = 16
      · have : b = 16 := Fin.ext hb16
        subst this; exact le_refl _
      · have hlt : b.val < 16 := by have := b.isLt; omega
        have hst := Lwait_strict w.1 (b1 := b) (b2 := 16) hlt
        omega
    omega

/-! ## 二、坐标平衡：给定 `labelFirst`，其余 14 个坐标符号和为零 -/

/-- 对每个非零坐标 `t`，给出一个标签掩码：首坐标为 0、坐标 `t` 为 1。 -/
def maskCoord (t : Fin 15) : Fin 2048 :=
  ![0, 4, 3, 4, 3, 4, 9, 32, 17, 32, 65, 128, 257, 512, 1025] t

lemma maskCoord_spec (t : Fin 15) (ht : t ≠ 0) :
    coord (decode (maskCoord t)) 0 = false ∧ coord (decode (maskCoord t)) t = true := by
  fin_cases t <;> simp [maskCoord] at ht ⊢ <;> decide

lemma sum_T_sign_zero (t : Fin 15) (ht : t ≠ 0) :
    (∑ c : Fin 2048, if labelFirst c = true then signCoord (decode c) t else 0) = 0 := by
  let m : Fin 2048 := maskCoord t
  have h0 : coord (decode m) 0 = false := (maskCoord_spec t ht).1
  have h1 : coord (decode m) t = true := (maskCoord_spec t ht).2
  let e := xorLabelEquiv m
  let f : Fin 2048 → ℚ := fun c =>
    if labelFirst c = true then signCoord (decode c) t else 0
  have hflip : ∀ c, f (e c) = - f c := by
    intro c
    by_cases hc : labelFirst c = true
    · have hc' : labelFirst (e c) = true := by
        show labelFirst (xorLabel c m) = true
        rw [labelFirst_xorLabel, hc, h0]
        rfl
      simp only [f, hc, hc', if_true]
      exact signCoord_xorLabel c m t h1
    · have hcf : labelFirst c = false := by simpa using hc
      have hc' : labelFirst (e c) ≠ true := by
        show labelFirst (xorLabel c m) ≠ true
        rw [labelFirst_xorLabel, hcf, h0]
        decide
      simp only [f, hc, hc', if_false]
      simp
  have h := Fintype.sum_equiv e f (fun c => - f c) (fun c => by
    have hc := hflip c
    linarith)
  rw [Finset.sum_neg_distrib] at h
  linarith

lemma sum_F_sign_zero (t : Fin 15) (ht : t ≠ 0) :
    (∑ c : Fin 2048, if labelFirst c = false then signCoord (decode c) t else 0) = 0 := by
  have hT := sum_T_sign_zero t ht
  have hall := sum_sign_decode t
  have hsplit : (∑ c : Fin 2048, signCoord (decode c) t) =
      (∑ c : Fin 2048, if labelFirst c = true then signCoord (decode c) t else 0) +
        ∑ c : Fin 2048, if labelFirst c = false then signCoord (decode c) t else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    by_cases hc : labelFirst c = true
    · have hc' : labelFirst c ≠ false := by simp [hc]
      simp [hc, hc']
    · have hc' : labelFirst c = false := by simpa using hc
      simp [hc, hc']
  rw [hT, zero_add] at hsplit
  rw [← hsplit, hall]

lemma sum_T_sign_zero0 :
    (∑ c : Fin 2048, if labelFirst c = true then signCoord (decode c) (0 : Fin 15) else 0) = 1024 := by
  have hpt : ∀ c : Fin 2048,
      (if labelFirst c = true then signCoord (decode c) (0 : Fin 15) else 0) =
        (if labelFirst c = true then (1 : ℚ) else 0) := by
    intro c
    by_cases hc : labelFirst c = true
    · have hcoord : coord (decode c) 0 = true := hc
      simp [hc, signCoord, hcoord]
    · simp [hc]
  rw [Finset.sum_congr rfl (fun c _ => hpt c), sum_labelFirst_true]

lemma sum_F_sign_zero0 :
    (∑ c : Fin 2048, if labelFirst c = false then signCoord (decode c) (0 : Fin 15) else 0) = -1024 := by
  have hT := sum_T_sign_zero0
  have hall := sum_sign_decode (0 : Fin 15)
  have hsplit : (∑ c : Fin 2048, signCoord (decode c) (0 : Fin 15)) =
      (∑ c : Fin 2048, if labelFirst c = true then signCoord (decode c) (0 : Fin 15) else 0) +
        ∑ c : Fin 2048, if labelFirst c = false then signCoord (decode c) (0 : Fin 15) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    by_cases hc : labelFirst c = true
    · have hc' : labelFirst c ≠ false := by simp [hc]
      simp [hc, hc']
    · have hc' : labelFirst c = false := by simpa using hc
      simp [hc, hc']
  rw [hT, hall] at hsplit
  linarith

lemma sum_labelFirst_false :
    (∑ c : Fin 2048, if labelFirst c = false then (1 : ℚ) else 0) = 1024 := by
  have htot : (∑ c : Fin 2048, (1 : ℚ)) = 2048 := by simp
  have hsplit : (∑ c : Fin 2048, (1 : ℚ)) =
      (∑ c : Fin 2048, if labelFirst c = true then (1 : ℚ) else 0) +
        ∑ c : Fin 2048, if labelFirst c = false then (1 : ℚ) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    by_cases hc : labelFirst c = true
    · have hc' : labelFirst c ≠ false := by simp [hc]
      simp [hc, hc']
    · have hc' : labelFirst c = false := by simpa using hc
      simp [hc, hc']
  rw [htot, sum_labelFirst_true] at hsplit
  linarith

/-! ## 三、封块目标与前驱的块结构 -/

/-- 封块前驱 `(prevQueue a c, (14, halfWord W))`。 -/
abbrev pSeal (a : SyncQueue) (c : Fin 2048) (W : Word15) : QS :=
  .inl (prevQueue a c, ⟨(14 : Fin 15), halfWord W⟩)

/-- 封块目标的块起始：`Lq b = 1 + 15 b + ∑_{i=1}^{b} d_i`。 -/
def Lq (a : SyncQueue) (b : Fin 17) : ℕ := 1 + 15 * b.val + cumDelayWait a b

lemma Lwait_eq_Lq (a : SyncQueue) (b : Fin 17) : Lwait a b = Lq a b := rfl

lemma Lq_zero (a : SyncQueue) : Lq a 0 = 1 := by
  unfold Lq
  rw [cumDelayWait_zero]
  norm_num

lemma Lq_ge_one (a : SyncQueue) (b : Fin 17) : 1 ≤ Lq a b := by
  unfold Lq
  omega

lemma Lq_ge_16 {a : SyncQueue} {b : Fin 17} (hb : 1 ≤ b.val) : 16 ≤ Lq a b := by
  unfold Lq
  omega

lemma Lq_mono (a : SyncQueue) {b1 b2 : Fin 17} (h : b1.val ≤ b2.val) :
    Lq a b1 ≤ Lq a b2 := by
  unfold Lq
  have := cumDelayWait_mono a h
  omega

lemma Lq_le_16 (a : SyncQueue) (b : Fin 17) : Lq a b ≤ Lq a 16 :=
  Lq_mono a (by have := b.isLt; omega)

lemma Lq_succ (a : SyncQueue) {b : Fin 17} (hb : b.val + 1 < 17) :
    Lq a ⟨b.val + 1, hb⟩ = Lq a b + 15 + delay a ⟨b.val + 1, hb⟩ := by
  unfold Lq
  have hb' : (⟨b.val, by omega⟩ : Fin 17) = b := Fin.ext rfl
  rw [cumDelayWait_succ a (n := b.val) hb, hb']
  ring

/-- `pSeal` 的块 `i < 16` 起始滞后：`Lnorm p i = Lq a (i+1) - 1`。 -/
lemma Lnorm_pSeal_eq (a : SyncQueue) (c : Fin 2048) (W : Word15) (i : Fin 17) (hi : i.val < 16) :
    Lnorm (prevQueue a c) (⟨(14 : Fin 15), halfWord W⟩ : SyncPrefix).1.val i =
      Lq a ⟨i.val + 1, by omega⟩ - 1 := by
  have hc : cumDelayNorm (prevQueue a c) i = cumDelayWait a ⟨i.val + 1, by omega⟩ := by
    have h := cumDelayNorm_prevQueue a c (n := i.val + 1) (by omega) (by omega)
    have hi' : (⟨i.val + 1 - 1, by omega⟩ : Fin 17) = i := Fin.ext (by simp)
    rw [hi'] at h
    exact h
  unfold Lnorm Lq
  rw [hc]
  simp only [Fin.val_mk]
  have h1 : 15 * i.val + 15 = 15 * (i.val + 1) := by ring
  omega

/-- `pSeal` 的块 16 起始滞后：`Lnorm p 16 = R0 a + dc c`。 -/
lemma Lnorm_pSeal_16 (a : SyncQueue) (c : Fin 2048) (W : Word15) :
    Lnorm (prevQueue a c) (⟨(14 : Fin 15), halfWord W⟩ : SyncPrefix).1.val (16 : Fin 17) =
      (255 + cumDelayWait a 16) + dc c := Lnorm_prevQueue_16 a c W

/-- `pSeal` 的最老位滞后：`R(pSeal a c W) = (255 + ∑ d_i) + 14 + d(c)`。 -/
lemma R_pSeal (a : SyncQueue) (c : Fin 2048) (W : Word15) :
    R (pSeal a c W) = (255 + cumDelayWait a 16) + 14 + dc c := by
  have hL16 := Lnorm_prevQueue_16 a c W
  have hL0 : Lnorm (prevQueue a c) 0 16 + 14 =
      Lnorm (prevQueue a c) (⟨(14 : Fin 15), halfWord W⟩ : SyncPrefix).1.val 16 := by
    unfold Lnorm
    have h16 : ((16 : Fin 17) : ℕ) = 16 := by norm_num
    have h14 : (⟨(14 : Fin 15), halfWord W⟩ : SyncPrefix).1.val = 14 := rfl
    rw [h16, h14]
    ring
  show Rnorm (prevQueue a c) + 14 = _
  unfold Rnorm
  rw [hL0, hL16]
  omega

lemma R_pSeal_eq (a : SyncQueue) (c : Fin 2048) (W : Word15) :
    R (pSeal a c W) = (255 + cumDelayWait a 16) + 14 + dc c := R_pSeal a c W

/-- 封块目标的块信息（`B1` 或等待态）：`R`、定位区间与块读头公式。 -/
structure SealData (a : SyncQueue) (q : QS) : Prop where
  hR : R q = 255 + cumDelayWait a 16
  hLoc : ∀ m : ℕ, 1 ≤ m →
    (Located m q ↔ ∃ b : Fin 17, Lq a b ≤ m ∧ m ≤ Lq a b + 14)
  hg : ∀ (b : Fin 17) (m : ℕ), 1 ≤ m → Lq a b ≤ m → m ≤ Lq a b + 14 →
    g m q = (7 : ℚ) / 8 * signCoord (decode (a b)) ⟨14 - (m - Lq a b), by omega⟩

lemma sealData_B1 (a : SyncQueue) (ha : labelFirst (a 0) = true) :
    SealData a (.inl (a, emptyPrefix)) where
  hR := R_empty_of_true a ha
  hLoc := by
    intro m hm
    have hL : ∀ b : Fin 17, Lnorm a 0 b = Lq a b := by
      intro b
      rw [Lnorm_zero_of_true ha b]
      rfl
    simp only [Located, emptyPrefix, Fin.val_zero]
    constructor
    · rintro (h | ⟨b, hb⟩)
      · omega
      · exact ⟨b, by rw [← hL b]; exact hb⟩
    · rintro ⟨b, hb⟩
      exact Or.inr ⟨b, by rw [hL b]; exact hb⟩
  hg := by
    intro b m hm h1 h2
    have hL : Lnorm a 0 b = Lq a b := by
      rw [Lnorm_zero_of_true ha b]
      rfl
    have hlt : ¬ m ≤ (0 : Fin 15).val := by
      show ¬ m ≤ 0
      omega
    have hb : Lnorm a 0 b ≤ m ∧ m ≤ Lnorm a 0 b + 14 := by
      rw [hL]; exact ⟨h1, h2⟩
    rw [g_eq_block_norm_empty (a := a) (m := m) (b := b) hlt hb]
    have hcoord : (⟨14 - (m - Lnorm a 0 b), by omega⟩ : Fin 15) =
        ⟨14 - (m - Lq a b), by omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_mk]
      rw [hL]
    rw [hcoord]

lemma sealData_wait (w : SyncWait) : SealData w.1 (.inr w) where
  hR := R_wait_eq w
  hLoc := by
    intro m hm
    simp only [Located]
    constructor
    · rintro ⟨b, hb⟩; exact ⟨b, hb⟩
    · rintro ⟨b, hb⟩; exact ⟨b, hb⟩
  hg := by
    intro b m hm h1 h2
    rw [g_eq_block_wait (a := w.1) (h := w.2) (by exact ⟨h1, h2⟩)]
    rfl

/-! ### `pSeal` 的块 16 与 `R0` 处的间隙 -/

/-- `pSeal` 的块 16（`dc c = 0` 从 `R0` 起，`dc c = 1` 从 `R0+1` 起）上的读头。 -/
lemma g_pSeal_block16 (a : SyncQueue) (c : Fin 2048) (W : Word15) {t : ℕ} (ht : t ≤ 14) :
    g ((255 + cumDelayWait a 16) + dc c + t) (pSeal a c W) =
      (7 : ℚ) / 8 * signCoord (decode c) ⟨14 - t, by omega⟩ := by
  have hL := Lnorm_prevQueue_16 a c W
  have hL' : Lnorm (prevQueue a c) (⟨(14 : Fin 15), halfWord W⟩ : SyncPrefix).1.val (16 : Fin 17) =
      (255 + cumDelayWait a 16) + dc c := hL
  have hlt : ¬ ((255 + cumDelayWait a 16) + dc c + t) ≤
      (⟨(14 : Fin 15), halfWord W⟩ : SyncPrefix).1.val := by
    show ¬ ((255 + cumDelayWait a 16) + dc c + t) ≤ (14 : Fin 15).val
    omega
  have hb : Lnorm (prevQueue a c) (⟨(14 : Fin 15), halfWord W⟩ : SyncPrefix).1.val (16 : Fin 17) ≤
        (255 + cumDelayWait a 16) + dc c + t ∧
      (255 + cumDelayWait a 16) + dc c + t ≤
        Lnorm (prevQueue a c) (⟨(14 : Fin 15), halfWord W⟩ : SyncPrefix).1.val (16 : Fin 17) + 14 := by
    rw [hL']
    constructor <;> omega
  rw [g_eq_block_norm (a := prevQueue a c) (j := (14 : Fin 15)) (w := halfWord W)
    (m := (255 + cumDelayWait a 16) + dc c + t) (b := 16) hlt hb]
  have hcoord : (⟨14 - ((255 + cumDelayWait a 16) + dc c + t -
      Lnorm (prevQueue a c) (⟨(14 : Fin 15), halfWord W⟩ : SyncPrefix).1.val (16 : Fin 17)),
      by omega⟩ : Fin 15) = ⟨14 - t, by omega⟩ := by
    apply Fin.ext
    simp only [Fin.val_mk]
    rw [hL']
    omega
  rw [hcoord]
  have h16 : prevQueue a c 16 = c := by simp [prevQueue]
  rw [h16]

/-- 当 `dc c = 1` 时，`R0 a` 是 `pSeal` 的间隙：`g (R0 a) = 0`。 -/
lemma not_located_pSeal_R0 (a : SyncQueue) (c : Fin 2048) (W : Word15) (hdc : dc c = 1) :
    ¬ Located (255 + cumDelayWait a 16) (pSeal a c W) := by
  intro hloc
  rcases hloc with hpre | ⟨b, hb⟩
  · have : (255 + cumDelayWait a 16) ≤
        (⟨(14 : Fin 15), halfWord W⟩ : SyncPrefix).1.val := hpre
    simp at this
    omega
  · have hL := Lnorm_prevQueue_16 a c W
    have hL' : Lnorm (prevQueue a c) (⟨(14 : Fin 15), halfWord W⟩ : SyncPrefix).1.val (16 : Fin 17) =
        (255 + cumDelayWait a 16) + dc c := hL
    by_cases hb16 : b.val = 16
    · have hbe : b = 16 := Fin.ext hb16
      subst hbe
      rw [hL', hdc] at hb
      omega
    · have hlt : b.val < 16 := by have := b.isLt; omega
      have hLb := Lnorm_pSeal_eq a c W b hlt
      have hle : Lnorm (prevQueue a c) (⟨(14 : Fin 15), halfWord W⟩ : SyncPrefix).1.val b ≤
          (255 + cumDelayWait a 16) - 15 := by
        rw [hLb]
        have := Lq_le_16 a ⟨b.val + 1, by omega⟩
        have h16v : (16 : Fin 17).val = 16 := rfl
        have hLq16 : Lq a 16 = 241 + cumDelayWait a 16 := by
          unfold Lq; norm_num
        omega
      omega

lemma g_pSeal_R0_of_dc_one (a : SyncQueue) (c : Fin 2048) (W : Word15) (hdc : dc c = 1) :
    g (255 + cumDelayWait a 16) (pSeal a c W) = 0 :=
  g_eq_zero_of_not_located (not_located_pSeal_R0 a c W hdc)

/-- 若 `q` 是封块类目标且 `m ≥ 15`、`m+1` 仍在保留区，则 `pSeal` 在 `m` 已定位蕴含 `q` 在 `m+1` 已定位。 -/
lemma located_pSeal_imp {a : SyncQueue} {q : QS} (hd : SealData a q)
    (c : Fin 2048) (W : Word15) {m : ℕ} (hm : 15 ≤ m) (hmR : m + 1 ≤ 255 + cumDelayWait a 16)
    (h : Located m (pSeal a c W)) : Located (m + 1) q := by
  rcases h with hpre | ⟨i, hi⟩
  · have : m ≤ (⟨(14 : Fin 15), halfWord W⟩ : SyncPrefix).1.val := hpre
    simp at this
    omega
  · by_cases hi16 : i = 16
    · subst hi16
      have hL := Lnorm_prevQueue_16 a c W
      have hL' : Lnorm (prevQueue a c) (⟨(14 : Fin 15), halfWord W⟩ : SyncPrefix).1.val (16 : Fin 17) =
          (255 + cumDelayWait a 16) + dc c := hL
      rw [hL'] at hi
      have := dc_le_one c
      omega
    · have hlt : i.val < 16 := by have := i.isLt; omega
      have hLb := Lnorm_pSeal_eq a c W i hlt
      rw [hLb] at hi
      apply (hd.hLoc (m + 1) (by omega)).2
      refine ⟨⟨i.val + 1, by omega⟩, ?_⟩
      constructor <;> omega

/-! ## 四、`Z` 的定义与 `M = 0` 初值 -/

/-- 候选条件均值：`Z m q = g m q`（`m ≤ R q`），`= (7/8) w (m - R q)`（`m > R q`）。 -/
noncomputable def Z (m : ℕ) (q : QS) : ℚ :=
  if m ≤ R q then g m q else (7 : ℚ) / 8 * w (m - R q)

lemma Z_of_le {m : ℕ} {q : QS} (h : m ≤ R q) : Z m q = g m q := if_pos h

lemma Z_of_gt {m : ℕ} {q : QS} (h : R q < m) : Z m q = (7 : ℚ) / 8 * w (m - R q) := by
  rw [Z, if_neg (by omega)]

/-- `m = 1` 的初值（`u 0 = QU π`）：包括非定位的 B2 态 `(a, emptyPrefix)`（首坐标 0）。 -/
lemma g_one_B2 (a : SyncQueue) (haf : labelFirst (a 0) = false) :
    g 1 (.inl (a, emptyPrefix)) = 0 := by
  rw [g_eq_zero_of_not_located]
  intro h
  rcases h with hpre | ⟨b, hb⟩
  · simp [emptyPrefix] at hpre
  · change Lnorm a 0 b ≤ 1 ∧ 1 ≤ Lnorm a 0 b + 14 at hb
    have hL := Lnorm_zero_of_false haf b
    have hge : 2 ≤ Lnorm a 0 b := by
      rw [hL]
      unfold Lwait
      have := Lwait_ge a b
      omega
    omega

lemma QU_normal_empty_false (a : SyncQueue) (haf : labelFirst (a 0) = false) :
    QU syncStep0 syncStep1 syncPi (.inl (a, emptyPrefix)) = 0 := by
  rw [QU_unfold]
  change ((∑ p : QS, if syncStep p true = (.inl (a, emptyPrefix) : QS) then syncPi p else 0) -
    ∑ p : QS, if syncStep p false = (.inl (a, emptyPrefix) : QS) then syncPi p else 0) / 2 = 0
  rw [sum_preimage_normal_empty_false_b a haf true syncPi,
    sum_preimage_normal_empty_false_b a haf false syncPi]
  ring

/-- 一级流初值：`u 0 q = π(q) * g 1 q`。 -/
lemma z_one (q : QS) : u 0 q = syncPi q * g 1 q := by
  by_cases hloc : Located 1 q
  · exact sync_loc_mean 1 (by norm_num) q hloc
  · rcases q with ⟨a, p⟩ | w
    · obtain ⟨j, w⟩ := p
      by_cases hj0 : j.val = 0
      · have hw0 : w.val = 0 := by
          have h := w.isLt
          have h1 : 2 ^ j.val = 1 := by rw [hj0]; norm_num
          have h2 : w.val < 1 := lt_of_lt_of_eq h h1
          omega
        have hq : (⟨j, w⟩ : SyncPrefix) = emptyPrefix := by
          apply prefix_eq_iff.mpr
          exact ⟨Fin.ext hj0, by simp [emptyPrefix, hw0]⟩
        rw [hq] at hloc ⊢
        have haf : labelFirst (a 0) = false := by
          by_contra h
          have hat : labelFirst (a 0) = true := by simpa using h
          apply hloc
          refine Or.inr ⟨0, ?_⟩
          simp only [emptyPrefix, Fin.val_zero]
          rw [Lnorm_zero_of_true hat 0]
          unfold Lwait
          rw [cumDelayWait_zero]
          norm_num
        show QU syncStep0 syncStep1 syncPi (.inl (a, emptyPrefix)) = _
        rw [QU_normal_empty_false a haf, g_one_B2 a haf]
        ring
      · have hpos : 0 < j.val := Nat.pos_of_ne_zero hj0
        exact absurd (Or.inl hpos) hloc
    · refine absurd ?_ hloc
      refine ⟨0, ?_⟩
      change Lwait w.1 0 ≤ 1 ∧ 1 ≤ Lwait w.1 0 + 14
      have hL : Lwait w.1 0 = 1 := by
        unfold Lwait
        rw [cumDelayWait_zero]
        norm_num
      rw [hL]
      constructor <;> omega

/-- 正相位一步平移：`g` 与 `R` 同步平移。 -/
lemma Z_shift_pos {a : SyncQueue} {j : Fin 15} (hj : 0 < j.val) (w : Fin (2 ^ j.val))
    (M : ℕ) (hM : 1 ≤ M) :
    Z (M + 1) (.inl (a, ⟨j, w⟩)) = Z M (.inl (a, predPrefix j w)) := by
  have hg := g_append_shift (a := a) hj w (m := M) hM
  have hR := R_predPrefix (a := a) hj w
  by_cases hle : M + 1 ≤ R (.inl (a, ⟨j, w⟩))
  · have hle' : M ≤ R (.inl (a, predPrefix j w)) := by omega
    rw [Z_of_le hle, Z_of_le hle', hg]
  · have hgt : R (.inl (a, predPrefix j w)) < M := by omega
    have hgt' : R (.inl (a, ⟨j, w⟩)) < M + 1 := by omega
    rw [Z_of_gt hgt', Z_of_gt hgt]
    have : M - R (.inl (a, predPrefix j w)) = M + 1 - R (.inl (a, ⟨j, w⟩)) := by omega
    rw [this]

lemma located_wait_imp {a : SyncQueue} (haf : labelFirst (a 0) = false) {m : ℕ} (hm : 1 ≤ m)
    (h : Located m (.inr (⟨a, haf⟩ : SyncWait))) :
    Located (m + 1) (.inl (a, emptyPrefix)) := by
  rcases h with ⟨b, hb⟩
  change Lwait a b ≤ m ∧ m ≤ Lwait a b + 14 at hb
  refine Or.inr ⟨b, ?_⟩
  have hL := Lnorm_zero_of_false haf b
  change Lnorm a 0 b ≤ m + 1 ∧ m + 1 ≤ Lnorm a 0 b + 14
  rw [hL]
  constructor <;> omega

/-- B2 态一步平移：等待态到普通空前缀首坐标 0。 -/
lemma g_b2_shift (a : SyncQueue) (haf : labelFirst (a 0) = false) {m : ℕ} (hm : 1 ≤ m) :
    g m (.inr (⟨a, haf⟩ : SyncWait)) = g (m + 1) (.inl (a, emptyPrefix)) := by
  by_cases hloc : Located (m + 1) (.inl (a, emptyPrefix))
  · exact (located_b2 haf hloc).2
  · have hloc' : ¬ Located m (.inr (⟨a, haf⟩ : SyncWait)) :=
      fun h => hloc (located_wait_imp haf hm h)
    rw [g_eq_zero_of_not_located hloc', g_eq_zero_of_not_located hloc]

lemma Z_shift_b2 {a : SyncQueue} (haf : labelFirst (a 0) = false) (M : ℕ) (hM : 1 ≤ M) :
    Z (M + 1) (.inl (a, emptyPrefix)) = Z M (.inr (⟨a, haf⟩ : SyncWait)) := by
  have hg := g_b2_shift a haf (m := M) hM
  have hR := R_empty_false a haf
  by_cases hle : M + 1 ≤ R (.inl (a, emptyPrefix))
  · have hle' : M ≤ R (.inr (⟨a, haf⟩ : SyncWait)) := by omega
    rw [Z_of_le hle, Z_of_le hle', hg]
  · have hgt : R (.inr (⟨a, haf⟩ : SyncWait)) < M := by omega
    have hgt' : R (.inl (a, emptyPrefix)) < M + 1 := by omega
    rw [Z_of_gt hgt', Z_of_gt hgt]
    have : M - R (.inr (⟨a, haf⟩ : SyncWait)) = M + 1 - R (.inl (a, emptyPrefix)) := by omega
    rw [this]

/-! ## 五、封块前驱的 `Z` 值与尾和 -/

lemma Z_pSeal_dc0 {a : SyncQueue} {c : Fin 2048} (hdc : dc c = 0) (W : Word15)
    {k M : ℕ} (hk : 1 ≤ k) (hM : M = (255 + cumDelayWait a 16) + k - 1) :
    Z M (pSeal a c W) =
      if k ≤ 15 then (7 : ℚ) / 8 * signCoord (decode c) ⟨15 - k, by omega⟩
      else (7 : ℚ) / 8 * w (k - 15) := by
  have hR0 : R (pSeal a c W) = (255 + cumDelayWait a 16) + 14 := by
    rw [R_pSeal, hdc]
  by_cases hk15 : k ≤ 15
  · rw [if_pos hk15]
    have hMle : M ≤ R (pSeal a c W) := by omega
    rw [Z_of_le hMle]
    have hg := g_pSeal_block16 a c W (t := k - 1) (by omega)
    rw [hdc, add_zero] at hg
    have hMeq : M = (255 + cumDelayWait a 16) + (k - 1) := by omega
    rw [hMeq, hg]
    congr 2
    apply Fin.ext
    simp only [Fin.val_mk]
    omega
  · rw [if_neg hk15]
    have hMgt : R (pSeal a c W) < M := by omega
    rw [Z_of_gt hMgt]
    have hsub : M - R (pSeal a c W) = k - 15 := by omega
    rw [hsub]

/-- `dc c = 1` 且 `k = 1`：`R0` 处为间隙，`Z = 0`。 -/
lemma Z_pSeal_dc1_one {a : SyncQueue} {c : Fin 2048} (hdc : dc c = 1) (W : Word15) :
    Z (255 + cumDelayWait a 16) (pSeal a c W) = 0 := by
  have hR0 : R (pSeal a c W) = (255 + cumDelayWait a 16) + 15 := by
    rw [R_pSeal, hdc]
  have hMle : (255 + cumDelayWait a 16) ≤ R (pSeal a c W) := by omega
  rw [Z_of_le hMle, g_pSeal_R0_of_dc_one a c W hdc]

/-- `dc c = 1` 且 `k ≥ 2`：块 16 内或尾。 -/
lemma Z_pSeal_dc1_ge2 {a : SyncQueue} {c : Fin 2048} (hdc : dc c = 1) (W : Word15)
    {k M : ℕ} (hk2 : 2 ≤ k) (hM : M = (255 + cumDelayWait a 16) + k - 1) :
    Z M (pSeal a c W) =
      if k ≤ 16 then (7 : ℚ) / 8 * signCoord (decode c) ⟨16 - k, by omega⟩
      else (7 : ℚ) / 8 * w (k - 16) := by
  have hR0 : R (pSeal a c W) = (255 + cumDelayWait a 16) + 15 := by
    rw [R_pSeal, hdc]
  by_cases hk16 : k ≤ 16
  · rw [if_pos hk16]
    have hMle : M ≤ R (pSeal a c W) := by omega
    rw [Z_of_le hMle]
    have hg := g_pSeal_block16 a c W (t := k - 2) (by omega)
    have hMeq : M = (255 + cumDelayWait a 16) + 1 + (k - 2) := by omega
    rw [hdc] at hg
    rw [hMeq, hg]
    congr 2
    apply Fin.ext
    simp only [Fin.val_mk]
    omega
  · rw [if_neg hk16]
    have hMgt : R (pSeal a c W) < M := by omega
    rw [Z_of_gt hMgt]
    have hsub : M - R (pSeal a c W) = k - 16 := by omega
    rw [hsub]

lemma sum_T_of_sign (t : Fin 15) (ht : t ≠ 0) :
    (∑ c : Fin 2048, if labelFirst c = true then (7 : ℚ) / 8 * signCoord (decode c) t else 0) = 0 := by
  have h : (∑ c : Fin 2048, if labelFirst c = true then (7 : ℚ) / 8 * signCoord (decode c) t else 0) =
      (7 : ℚ) / 8 * (∑ c : Fin 2048, if labelFirst c = true then signCoord (decode c) t else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    by_cases hc : labelFirst c = true <;> simp [hc]
  rw [h, sum_T_sign_zero t ht, mul_zero]

lemma sum_F_of_sign (t : Fin 15) (ht : t ≠ 0) :
    (∑ c : Fin 2048, if labelFirst c = false then (7 : ℚ) / 8 * signCoord (decode c) t else 0) = 0 := by
  have h : (∑ c : Fin 2048, if labelFirst c = false then (7 : ℚ) / 8 * signCoord (decode c) t else 0) =
      (7 : ℚ) / 8 * (∑ c : Fin 2048, if labelFirst c = false then signCoord (decode c) t else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    by_cases hc : labelFirst c = false <;> simp [hc]
  rw [h, sum_F_sign_zero t ht, mul_zero]

lemma sum_T_sign0' :
    (∑ c : Fin 2048, if labelFirst c = true then (7 : ℚ) / 8 * signCoord (decode c) (0 : Fin 15) else 0) = 896 := by
  have h : (∑ c : Fin 2048, if labelFirst c = true then (7 : ℚ) / 8 * signCoord (decode c) (0 : Fin 15) else 0) =
      (7 : ℚ) / 8 * (∑ c : Fin 2048, if labelFirst c = true then signCoord (decode c) (0 : Fin 15) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    by_cases hc : labelFirst c = true <;> simp [hc]
  rw [h, sum_T_sign_zero0]
  norm_num

lemma sum_F_sign0' :
    (∑ c : Fin 2048, if labelFirst c = false then (7 : ℚ) / 8 * signCoord (decode c) (0 : Fin 15) else 0) = -896 := by
  have h : (∑ c : Fin 2048, if labelFirst c = false then (7 : ℚ) / 8 * signCoord (decode c) (0 : Fin 15) else 0) =
      (7 : ℚ) / 8 * (∑ c : Fin 2048, if labelFirst c = false then signCoord (decode c) (0 : Fin 15) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    by_cases hc : labelFirst c = false <;> simp [hc]
  rw [h, sum_F_sign_zero0]
  norm_num

lemma sum_T_const' (x : ℚ) :
    (∑ c : Fin 2048, if labelFirst c = true then x else 0) = 1024 * x := by
  have h : (∑ c : Fin 2048, if labelFirst c = true then x else 0) =
      x * (∑ c : Fin 2048, if labelFirst c = true then (1 : ℚ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    by_cases hc : labelFirst c = true <;> simp [hc]
  rw [h, sum_labelFirst_true]
  ring

lemma sum_F_const' (x : ℚ) :
    (∑ c : Fin 2048, if labelFirst c = false then x else 0) = 1024 * x := by
  have h : (∑ c : Fin 2048, if labelFirst c = false then x else 0) =
      x * (∑ c : Fin 2048, if labelFirst c = false then (1 : ℚ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    by_cases hc : labelFirst c = false <;> simp [hc]
  rw [h, sum_labelFirst_false]
  ring

/-- 封块类目标在保留区内的间隙：前驱和为零。 -/
lemma seal_sum_gap {a : SyncQueue} {q : QS} (hd : SealData a q) {M : ℕ} (hM : 1 ≤ M)
    (hgap : ¬ Located (M + 1) q) (hle : M + 1 ≤ R q) :
    (∑ W : Word15, if labelOf W = a 0 then ∑ c : Fin 2048, Z M (pSeal a c W) else 0) = 0 := by
  have hle' : M + 1 ≤ 255 + cumDelayWait a 16 := by rw [← hd.hR]; exact hle
  have hM15 : 15 ≤ M := by
    by_contra hlt
    apply hgap
    apply (hd.hLoc (M + 1) (by omega)).2
    refine ⟨0, ?_⟩
    rw [Lq_zero]
    constructor <;> omega
  refine Finset.sum_eq_zero (fun W _ => ?_)
  have hZ : ∀ c : Fin 2048, Z M (pSeal a c W) = 0 := by
    intro c
    have hMleR : M ≤ R (pSeal a c W) := by
      rw [R_pSeal]
      have := dc_le_one c
      omega
    rw [Z_of_le hMleR]
    apply g_eq_zero_of_not_located
    intro hloc
    exact hgap (located_pSeal_imp hd c W hM15 hle' hloc)
  rw [Finset.sum_eq_zero (fun c _ => hZ c)]
  split_ifs <;> simp

/-- 封块类目标越过保留区后的前驱和：等于 `2^15` 乘以尾部值。 -/
lemma seal_sum_tail {a : SyncQueue} {q : QS} (hd : SealData a q) {M : ℕ} (hM : 1 ≤ M)
    (htail : R q < M + 1) :
    (∑ W : Word15, if labelOf W = a 0 then ∑ c : Fin 2048, Z M (pSeal a c W) else 0) =
      2 ^ 15 * ((7 : ℚ) / 8 * w (M + 1 - R q)) := by
  have hRq : R q = 255 + cumDelayWait a 16 := hd.hR
  set k : ℕ := M + 1 - R q with hkdef
  have hk : 1 ≤ k := by omega
  have hMk : M = (255 + cumDelayWait a 16) + k - 1 := by omega
  have houter : ∀ B : ℚ, (∀ W : Word15, (∑ c : Fin 2048, Z M (pSeal a c W)) = B) →
      (∑ W : Word15, if labelOf W = a 0 then ∑ c : Fin 2048, Z M (pSeal a c W) else 0) = 16 * B := by
    intro B hB
    have hpt : ∀ W : Word15, (if labelOf W = a 0 then ∑ c : Fin 2048, Z M (pSeal a c W) else 0) =
        (if labelOf W = a 0 then B else 0) := by
      intro W
      by_cases hW : labelOf W = a 0
      · rw [if_pos hW, if_pos hW, hB W]
      · rw [if_neg hW, if_neg hW]
    rw [Finset.sum_congr rfl (fun W _ => hpt W)]
    have h2 : (∑ W : Word15, if labelOf W = a 0 then B else (0 : ℚ)) =
        B * (∑ W : Word15, if labelOf W = a 0 then (1 : ℚ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun W _ => ?_)
      by_cases hW : labelOf W = a 0 <;> simp [hW]
    rw [h2, sum_fiber_one]
    ring
  by_cases hk14 : k ≤ 14
  · by_cases hk1 : k = 1
    · -- k = 1：T 给 s_14，F 为间隙 0
      have hB : ∀ W : Word15, (∑ c : Fin 2048, Z M (pSeal a c W)) = 0 := by
        intro W
        have hZc : ∀ c : Fin 2048, Z M (pSeal a c W) =
            if labelFirst c = true then (7 : ℚ) / 8 * signCoord (decode c) (14 : Fin 15) else 0 := by
          intro c
          by_cases hc : labelFirst c = true
          · have hdc0 : dc c = 0 := by unfold dc; rw [hc]; rfl
            rw [if_pos hc, Z_pSeal_dc0 hdc0 W hk hMk, if_pos (by omega : k ≤ 15)]
            try (congr 2; apply Fin.ext; simp only [Fin.val_mk]; omega)
          · have hcf : labelFirst c = false := by simpa using hc
            have hdc1 : dc c = 1 := by unfold dc; rw [hcf]; rfl
            have hM0 : M = 255 + cumDelayWait a 16 := by omega
            rw [if_neg hc, hM0, Z_pSeal_dc1_one hdc1 W]
        rw [Finset.sum_congr rfl (fun c _ => hZc c)]
        exact sum_T_of_sign (14 : Fin 15) (by decide)
      rw [houter 0 hB, hk1]
      have hw0 : w 1 = 0 := w_of_lt_15 (by norm_num)
      rw [hw0]
      ring
    · -- 2 ≤ k ≤ 14：T 给 s_{15-k}、F 给 s_{16-k}，各自平衡
      have hk2 : 2 ≤ k := by omega
      have hB : ∀ W : Word15, (∑ c : Fin 2048, Z M (pSeal a c W)) = 0 := by
        intro W
        have hZc : ∀ c : Fin 2048, Z M (pSeal a c W) =
            if labelFirst c = true then (7 : ℚ) / 8 * signCoord (decode c) ⟨15 - k, by omega⟩
            else (7 : ℚ) / 8 * signCoord (decode c) ⟨16 - k, by omega⟩ := by
          intro c
          by_cases hc : labelFirst c = true
          · have hdc0 : dc c = 0 := by unfold dc; rw [hc]; rfl
            rw [if_pos hc, Z_pSeal_dc0 hdc0 W hk hMk, if_pos (by omega : k ≤ 15)]
          · have hcf : labelFirst c = false := by simpa using hc
            have hdc1 : dc c = 1 := by unfold dc; rw [hcf]; rfl
            rw [if_neg hc, Z_pSeal_dc1_ge2 hdc1 W hk2 hMk, if_pos (by omega : k ≤ 16)]
        rw [Finset.sum_congr rfl (fun c _ => hZc c)]
        have hsplit : ∀ c : Fin 2048,
            (if labelFirst c = true then (7 : ℚ) / 8 * signCoord (decode c) ⟨15 - k, by omega⟩
              else (7 : ℚ) / 8 * signCoord (decode c) ⟨16 - k, by omega⟩) =
            (if labelFirst c = true then (7 : ℚ) / 8 * signCoord (decode c) ⟨15 - k, by omega⟩ else 0) +
            (if labelFirst c = false then (7 : ℚ) / 8 * signCoord (decode c) ⟨16 - k, by omega⟩ else 0) := by
          intro c
          by_cases hc : labelFirst c = true
          · have hcf : labelFirst c ≠ false := by simp [hc]
            rw [if_pos hc, if_pos hc, if_neg hcf, add_zero]
          · have hcf : labelFirst c = false := by simpa using hc
            rw [if_neg hc, if_neg hc, if_pos hcf, zero_add]
        rw [Finset.sum_congr rfl (fun c _ => hsplit c), Finset.sum_add_distrib]
        have hT0 : (∑ c : Fin 2048, if labelFirst c = true then (7 : ℚ) / 8 * signCoord (decode c) ⟨15 - k, by omega⟩ else 0) = 0 := by
          apply sum_T_of_sign
          intro h
          have := congrArg Fin.val h
          simp only [Fin.val_mk, Fin.val_zero] at this
          omega
        have hF0 : (∑ c : Fin 2048, if labelFirst c = false then (7 : ℚ) / 8 * signCoord (decode c) ⟨16 - k, by omega⟩ else 0) = 0 := by
          apply sum_F_of_sign
          intro h
          have := congrArg Fin.val h
          simp only [Fin.val_mk, Fin.val_zero] at this
          omega
        rw [hT0, hF0, add_zero]
      rw [houter 0 hB]
      have hw0 : w k = 0 := w_of_lt_15 (by omega)
      rw [hw0]
      ring
  · by_cases hk15 : k = 15
    · -- k = 15：T 给 s_0 = 1024 个 +1；F 给 s_1 平衡
      have hB : ∀ W : Word15, (∑ c : Fin 2048, Z M (pSeal a c W)) = 896 := by
        intro W
        have hZc : ∀ c : Fin 2048, Z M (pSeal a c W) =
            if labelFirst c = true then (7 : ℚ) / 8 * signCoord (decode c) (0 : Fin 15)
            else (7 : ℚ) / 8 * signCoord (decode c) (1 : Fin 15) := by
          intro c
          by_cases hc : labelFirst c = true
          · have hdc0 : dc c = 0 := by unfold dc; rw [hc]; rfl
            rw [if_pos hc, Z_pSeal_dc0 hdc0 W hk hMk, if_pos (by omega : k ≤ 15)]
            try (congr 2; apply Fin.ext; simp only [Fin.val_mk]; omega)
          · have hcf : labelFirst c = false := by simpa using hc
            have hdc1 : dc c = 1 := by unfold dc; rw [hcf]; rfl
            rw [if_neg hc, Z_pSeal_dc1_ge2 hdc1 W (by omega : 2 ≤ k) hMk,
              if_pos (by omega : k ≤ 16)]
            try (congr 2; apply Fin.ext; simp only [Fin.val_mk]; omega)
        rw [Finset.sum_congr rfl (fun c _ => hZc c)]
        have hsplit : ∀ c : Fin 2048,
            (if labelFirst c = true then (7 : ℚ) / 8 * signCoord (decode c) (0 : Fin 15)
              else (7 : ℚ) / 8 * signCoord (decode c) (1 : Fin 15)) =
            (if labelFirst c = true then (7 : ℚ) / 8 * signCoord (decode c) (0 : Fin 15) else 0) +
            (if labelFirst c = false then (7 : ℚ) / 8 * signCoord (decode c) (1 : Fin 15) else 0) := by
          intro c
          by_cases hc : labelFirst c = true
          · have hcf : labelFirst c ≠ false := by simp [hc]
            rw [if_pos hc, if_pos hc, if_neg hcf, add_zero]
          · have hcf : labelFirst c = false := by simpa using hc
            rw [if_neg hc, if_neg hc, if_pos hcf, zero_add]
        rw [Finset.sum_congr rfl (fun c _ => hsplit c), Finset.sum_add_distrib]
        have hT := sum_T_sign0'
        have hF := sum_F_of_sign (1 : Fin 15) (by decide)
        rw [hT, hF, add_zero]
      rw [houter 896 hB, hk15, w_15]
      norm_num
    · by_cases hk16 : k = 16
      · -- k = 16：T 给尾 w_1 = 0；F 给 s_0 = -896
        have hB : ∀ W : Word15, (∑ c : Fin 2048, Z M (pSeal a c W)) = -896 := by
          intro W
          have hZc : ∀ c : Fin 2048, Z M (pSeal a c W) =
              if labelFirst c = true then (7 : ℚ) / 8 * w 1
              else (7 : ℚ) / 8 * signCoord (decode c) (0 : Fin 15) := by
            intro c
            by_cases hc : labelFirst c = true
            · have hdc0 : dc c = 0 := by unfold dc; rw [hc]; rfl
              rw [if_pos hc, Z_pSeal_dc0 hdc0 W hk hMk, if_neg (by omega : ¬ k ≤ 15)]
              try (congr 2; omega)
            · have hcf : labelFirst c = false := by simpa using hc
              have hdc1 : dc c = 1 := by unfold dc; rw [hcf]; rfl
              rw [if_neg hc, Z_pSeal_dc1_ge2 hdc1 W (by omega : 2 ≤ k) hMk,
                if_pos (by omega : k ≤ 16)]
              try (congr 2; apply Fin.ext; simp only [Fin.val_mk]; omega)
          rw [Finset.sum_congr rfl (fun c _ => hZc c)]
          have hsplit : ∀ c : Fin 2048,
              (if labelFirst c = true then (7 : ℚ) / 8 * w 1
                else (7 : ℚ) / 8 * signCoord (decode c) (0 : Fin 15)) =
              (if labelFirst c = true then (7 : ℚ) / 8 * w 1 else 0) +
              (if labelFirst c = false then (7 : ℚ) / 8 * signCoord (decode c) (0 : Fin 15) else 0) := by
            intro c
            by_cases hc : labelFirst c = true
            · have hcf : labelFirst c ≠ false := by simp [hc]
              rw [if_pos hc, if_pos hc, if_neg hcf, add_zero]
            · have hcf : labelFirst c = false := by simpa using hc
              rw [if_neg hc, if_neg hc, if_pos hcf, zero_add]
          rw [Finset.sum_congr rfl (fun c _ => hsplit c), Finset.sum_add_distrib]
          have hT := sum_T_const' ((7 : ℚ) / 8 * w 1)
          have hF := sum_F_sign0'
          rw [hT, hF]
          have hw1 : w 1 = 0 := w_of_lt_15 (by norm_num)
          rw [hw1]
          ring
        rw [houter (-896) hB, hk16, w_16]
        norm_num
      · -- k ≥ 17：T 给尾 w_{k-15}，F 给尾 w_{k-16}
        have hk17 : 17 ≤ k := by omega
        have hk2 : 2 ≤ k := by omega
        have hB : ∀ W : Word15, (∑ c : Fin 2048, Z M (pSeal a c W)) =
            1024 * ((7 : ℚ) / 8 * w (k - 15)) + 1024 * ((7 : ℚ) / 8 * w (k - 16)) := by
          intro W
          have hZc : ∀ c : Fin 2048, Z M (pSeal a c W) =
              if labelFirst c = true then (7 : ℚ) / 8 * w (k - 15)
              else (7 : ℚ) / 8 * w (k - 16) := by
            intro c
            by_cases hc : labelFirst c = true
            · have hdc0 : dc c = 0 := by unfold dc; rw [hc]; rfl
              rw [if_pos hc, Z_pSeal_dc0 hdc0 W hk hMk, if_neg (by omega : ¬ k ≤ 15)]
            · have hcf : labelFirst c = false := by simpa using hc
              have hdc1 : dc c = 1 := by unfold dc; rw [hcf]; rfl
              rw [if_neg hc, Z_pSeal_dc1_ge2 hdc1 W hk2 hMk, if_neg (by omega : ¬ k ≤ 16)]
          rw [Finset.sum_congr rfl (fun c _ => hZc c)]
          have hsplit : ∀ c : Fin 2048,
              (if labelFirst c = true then (7 : ℚ) / 8 * w (k - 15)
                else (7 : ℚ) / 8 * w (k - 16)) =
              (if labelFirst c = true then (7 : ℚ) / 8 * w (k - 15) else 0) +
              (if labelFirst c = false then (7 : ℚ) / 8 * w (k - 16) else 0) := by
            intro c
            by_cases hc : labelFirst c = true
            · have hcf : labelFirst c ≠ false := by simp [hc]
              rw [if_pos hc, if_pos hc, if_neg hcf, add_zero]
            · have hcf : labelFirst c = false := by simpa using hc
              rw [if_neg hc, if_neg hc, if_pos hcf, zero_add]
          rw [Finset.sum_congr rfl (fun c _ => hsplit c), Finset.sum_add_distrib,
            sum_T_const', sum_F_const']
        rw [houter _ hB, w_succ hk17]
        ring

/-! ## 六、一步推进：正相位、B2、封块类 -/

lemma sum_preimage_pos_pair {a : SyncQueue} {j : Fin 15} {w : Fin (2 ^ j.val)} (hpos : 0 < j.val)
    (f : QS → ℚ) :
    ((∑ p : QS, if syncStep p false = (.inl (a, ⟨j, w⟩) : QS) then f p else 0) +
      (∑ p : QS, if syncStep p true = (.inl (a, ⟨j, w⟩) : QS) then f p else 0)) =
      f (.inl (a, predPrefix j w)) := by
  rw [sum_preimage_normal_pos hpos false f, sum_preimage_normal_pos hpos true f]
  rcases Nat.mod_two_eq_zero_or_one w.val with h | h <;> simp [h, bitNat]

lemma sum_preimage_b2_pair (a : SyncQueue) (haf : labelFirst (a 0) = false) (f : QS → ℚ) :
    ((∑ p : QS, if syncStep p false = (.inl (a, emptyPrefix) : QS) then f p else 0) +
      (∑ p : QS, if syncStep p true = (.inl (a, emptyPrefix) : QS) then f p else 0)) =
      2 * f (.inr (⟨a, haf⟩ : SyncWait) : QS) := by
  rw [sum_preimage_normal_empty_false_b a haf false f,
    sum_preimage_normal_empty_false_b a haf true f]
  ring

lemma u_succ_pos {a : SyncQueue} {j : Fin 15} (hj : 0 < j.val) (w : Fin (2 ^ j.val))
    (M : ℕ) (hM : 1 ≤ M)
    (IH : ∀ p : QS, u (M - 1) p = syncPi p * Z M p) :
    u M (.inl (a, ⟨j, w⟩)) = syncPi (.inl (a, ⟨j, w⟩)) * Z (M + 1) (.inl (a, ⟨j, w⟩)) := by
  have hu : u M = QAdvance syncStep0 syncStep1 (u (M - 1)) := by
    have hM' : M - 1 + 1 = M := by omega
    conv_lhs => rw [← hM']
    exact u_succ (M - 1)
  rw [hu, QAdvance_unfold]
  change ((∑ p : QS, if syncStep p false = (.inl (a, ⟨j, w⟩) : QS) then u (M - 1) p else 0) +
    ∑ p : QS, if syncStep p true = (.inl (a, ⟨j, w⟩) : QS) then u (M - 1) p else 0) / 2 = _
  rw [sum_preimage_pos_pair hj (u (M - 1)), IH, Z_shift_pos hj w M hM, syncPi_pred a j w hj]
  ring

lemma u_succ_b2 (a : SyncQueue) (haf : labelFirst (a 0) = false) (M : ℕ) (hM : 1 ≤ M)
    (IH : ∀ p : QS, u (M - 1) p = syncPi p * Z M p) :
    u M (.inl (a, emptyPrefix)) = syncPi (.inl (a, emptyPrefix)) * Z (M + 1) (.inl (a, emptyPrefix)) := by
  have hu : u M = QAdvance syncStep0 syncStep1 (u (M - 1)) := by
    have hM' : M - 1 + 1 = M := by omega
    conv_lhs => rw [← hM']
    exact u_succ (M - 1)
  rw [hu, QAdvance_unfold]
  change ((∑ p : QS, if syncStep p false = (.inl (a, emptyPrefix) : QS) then u (M - 1) p else 0) +
    ∑ p : QS, if syncStep p true = (.inl (a, emptyPrefix) : QS) then u (M - 1) p else 0) / 2 = _
  rw [sum_preimage_b2_pair a haf (u (M - 1)), IH, Z_shift_b2 haf M hM]
  have hpi : syncPi (.inr (⟨a, haf⟩ : SyncWait) : QS) = syncPi (.inl (a, emptyPrefix) : QS) := by
    simp [syncPi, emptyPrefix]
  rw [hpi]
  ring

lemma u_seal_step {a : SyncQueue} {q : QS} (M : ℕ) (hM : 1 ≤ M)
    (hpiq : syncPi q = 2 / (31 * 2048 ^ 17))
    (IH : ∀ p : QS, u (M - 1) p = syncPi p * Z M p)
    (hu : u M q = (1 / 2) * (∑ W : Word15, if labelOf W = a 0 then
      ∑ c : Fin 2048, u (M - 1) (pSeal a c W) else 0))
    (hS : (∑ W : Word15, if labelOf W = a 0 then
      ∑ c : Fin 2048, Z M (pSeal a c W) else 0) = 2 ^ 15 * Z (M + 1) q) :
    u M q = syncPi q * Z (M + 1) q := by
  rw [hu]
  have hterm : ∀ (W : Word15) (c : Fin 2048),
      u (M - 1) (pSeal a c W) = (2 / (31 * 2048 ^ 17 * 2 ^ 14)) * Z M (pSeal a c W) := by
    intro W c
    rw [IH]
    have hpi : syncPi (pSeal a c W) = 2 / (31 * 2048 ^ 17 * 2 ^ 14) := by
      simp [syncPi, pSeal]
    rw [hpi]
  have hfac : (∑ W : Word15, if labelOf W = a 0 then
        ∑ c : Fin 2048, u (M - 1) (pSeal a c W) else 0) =
      (2 / (31 * 2048 ^ 17 * 2 ^ 14)) * (∑ W : Word15, if labelOf W = a 0 then
        ∑ c : Fin 2048, Z M (pSeal a c W) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun W _ => ?_)
    by_cases hW : labelOf W = a 0
    · rw [if_pos hW, if_pos hW, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      exact hterm W c
    · rw [if_neg hW, if_neg hW, mul_zero]
  rw [hfac, hS, hpiq]
  field_simp
  try ring

/-! ## 七、主定理：真实条件均值闭式 -/

/-- 封块类目标（B1 或等待态）的一步推进：定位/间隙/尾三种情形统一处理。 -/
lemma u_seal_dispatch {a : SyncQueue} {q : QS} (hd : SealData a q) (M : ℕ) (hM : 1 ≤ M)
    (hpiq : syncPi q = 2 / (31 * 2048 ^ 17))
    (IH : ∀ p : QS, u (M - 1) p = syncPi p * Z M p)
    (hu : u M q = (1 / 2) * (∑ W : Word15, if labelOf W = a 0 then
      ∑ c : Fin 2048, u (M - 1) (pSeal a c W) else 0)) :
    u M q = syncPi q * Z (M + 1) q := by
  by_cases hle : M + 1 ≤ R q
  · by_cases hloc : Located (M + 1) q
    · rw [Z_of_le hle]
      have h := sync_loc_mean (M + 1) (by omega) q hloc
      rw [show M + 1 - 1 = M by omega] at h
      exact h
    · have hg0 : g (M + 1) q = 0 := g_eq_zero_of_not_located hloc
      have hS : (∑ W : Word15, if labelOf W = a 0 then
          ∑ c : Fin 2048, Z M (pSeal a c W) else 0) = 2 ^ 15 * Z (M + 1) q := by
        rw [seal_sum_gap hd hM hloc hle, Z_of_le hle, hg0, mul_zero]
      exact u_seal_step M hM hpiq IH hu hS
  · have htail : R q < M + 1 := by omega
    have hS : (∑ W : Word15, if labelOf W = a 0 then
        ∑ c : Fin 2048, Z M (pSeal a c W) else 0) = 2 ^ 15 * Z (M + 1) q := by
      rw [seal_sum_tail hd hM htail, Z_of_gt htail]
    exact u_seal_step M hM hpiq IH hu hS

/-- 核心推进：`u M q = π(q) * Z (M+1) q` 对所有 `M`、`q`。 -/
theorem u_eq_Z : ∀ M : ℕ, ∀ q : QS, u M q = syncPi q * Z (M + 1) q := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro q
    by_cases hM0 : M = 0
    · subst hM0
      have h1R : (1 : ℕ) ≤ R q := le_trans (by norm_num) (R_ge q)
      rw [show (0 : ℕ) + 1 = 1 by norm_num, Z_of_le (m := 1) h1R]
      exact z_one q
    · have hM : 1 ≤ M := by omega
      have IH : ∀ p : QS, u (M - 1) p = syncPi p * Z M p := by
        intro p
        have h := ih (M - 1) (by omega) p
        rwa [show M - 1 + 1 = M by omega] at h
      rcases q with ⟨a, p⟩ | w
      · obtain ⟨j, w⟩ := p
        by_cases hj0 : j.val = 0
        · have hw0 : w.val = 0 := by
            have h := w.isLt
            have h1 : 2 ^ j.val = 1 := by rw [hj0]; norm_num
            have h2 : w.val < 1 := lt_of_lt_of_eq h h1
            omega
          have hq : (⟨j, w⟩ : SyncPrefix) = emptyPrefix := by
            apply prefix_eq_iff.mpr
            exact ⟨Fin.ext hj0, by simp [emptyPrefix, hw0]⟩
          rw [hq] at ⊢
          by_cases ha : labelFirst (a 0) = true
          · have hd : SealData a (.inl (a, emptyPrefix) : QS) := sealData_B1 a ha
            have hpiq : syncPi (.inl (a, emptyPrefix) : QS) = 2 / (31 * 2048 ^ 17) := by
              simp [syncPi, emptyPrefix]
            have hu : u M (.inl (a, emptyPrefix) : QS) =
                (1 / 2) * (∑ W : Word15, if labelOf W = a 0 then
                  ∑ c : Fin 2048, u (M - 1) (pSeal a c W) else 0) := by
              have hM' : M - 1 + 1 = M := by omega
              conv_lhs => rw [← hM']
              rw [u_succ, QAdvance_unfold]
              change ((∑ p : QS, if syncStep p false = (.inl (a, emptyPrefix) : QS) then u (M - 1) p else 0) +
                ∑ p : QS, if syncStep p true = (.inl (a, emptyPrefix) : QS) then u (M - 1) p else 0) / 2 = _
              rw [sum_preimage_normal_empty_add a ha (u (M - 1))]
              ring
            exact u_seal_dispatch hd M hM hpiq IH hu
          · have haf : labelFirst (a 0) = false := by simpa using ha
            exact u_succ_b2 a haf M hM IH
        · have hpos : 0 < j.val := Nat.pos_of_ne_zero hj0
          exact u_succ_pos hpos w M hM IH
      · have hd : SealData w.1 (.inr w : QS) := sealData_wait w
        have hpiq : syncPi (.inr w : QS) = 2 / (31 * 2048 ^ 17) := rfl
        have hu : u M (.inr w : QS) =
            (1 / 2) * (∑ W : Word15, if labelOf W = w.1 0 then
              ∑ c : Fin 2048, u (M - 1) (pSeal w.1 c W) else 0) := by
          have hM' : M - 1 + 1 = M := by omega
          conv_lhs => rw [← hM']
          rw [u_succ, QAdvance_unfold]
          change ((∑ p : QS, if syncStep p false = (.inr w : QS) then u (M - 1) p else 0) +
            ∑ p : QS, if syncStep p true = (.inr w : QS) then u (M - 1) p else 0) / 2 = _
          rw [sum_preimage_wait_add w (u (M - 1))]
          ring
        exact u_seal_dispatch hd M hM hpiq IH hu

/-- **真实条件均值闭式（PLAN D.1）**：
`z_m(q) = u (m-1) q / π(q) = g_m(q)`（`m ≤ R(q)`），`= (7/8) w_{m-R(q)}`（`m > R(q)`）。 -/
theorem sync_condMean_all (m : ℕ) (hm : 1 ≤ m) (q : QS) :
    (u (m - 1) q) / syncPi q = (if m ≤ R q then g m q else (7 / 8) * w (m - R q)) := by
  have h := u_eq_Z (m - 1) q
  rw [show m - 1 + 1 = m by omega] at h
  rw [h]
  have hpi := syncPi_ne_zero q
  rw [mul_div_cancel_left₀ (Z m q) hpi]
  rfl

/-! ## 八、把 `syncLam` 拆成定位项与尾项 -/

/-- 真实得分项的闭式：`syncLam (m+1) = ∑_q π(q) Z (m+1) q²`。 -/
lemma syncLam_succ_eq_sum_Z (m : ℕ) :
    syncLam (m + 1) = ∑ q : QS, syncPi q * (Z (m + 1) q) ^ 2 := by
  rw [syncLam_succ_eq_sum_div m]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  have h := u_eq_Z m q
  rw [h, mul_pow]
  have hpi := syncPi_ne_zero q
  field_simp

/-- 定位部分：`∑_q π q g (m+1) q²`。 -/
noncomputable def Apart (m : ℕ) : ℚ := ∑ q : QS, syncPi q * (g (m + 1) q) ^ 2

/-- 尾部分：`(49/64) ∑_q π q [m+1 > R q] w (m+1-R q)²`。 -/
noncomputable def Bpart (m : ℕ) : ℚ :=
  (49 / 64) * ∑ q : QS, syncPi q * (if R q < m + 1 then (w (m + 1 - R q)) ^ 2 else 0)

lemma syncLam_decomp (m : ℕ) : syncLam (m + 1) = Apart m + Bpart m := by
  rw [syncLam_succ_eq_sum_Z]
  unfold Apart Bpart
  have hpt : ∀ q : QS, syncPi q * (Z (m + 1) q) ^ 2 =
      syncPi q * (g (m + 1) q) ^ 2 +
        (49 / 64) * (syncPi q * (if R q < m + 1 then (w (m + 1 - R q)) ^ 2 else 0)) := by
    intro q
    have hZ : (Z (m + 1) q) ^ 2 =
        (g (m + 1) q) ^ 2 + (if R q < m + 1 then (49 / 64) * (w (m + 1 - R q)) ^ 2 else 0) := by
      by_cases h : m + 1 ≤ R q
      · rw [Z_of_le h, if_neg (by omega : ¬ R q < m + 1)]
        ring
      · have hgt : R q < m + 1 := by omega
        have hg0 : g (m + 1) q = 0 := by
          apply g_eq_zero_of_not_located
          intro hloc
          exact h (located_le_R hloc)
        rw [Z_of_gt hgt, if_pos hgt, hg0]
        ring
    rw [hZ]
    by_cases h : R q < m + 1
    · rw [if_pos h, if_pos h]; ring
    · rw [if_neg h, if_neg h]; ring
  rw [Finset.sum_congr rfl (fun q _ => hpt q), Finset.sum_add_distrib, Finset.mul_sum]

lemma Apart_nonneg (m : ℕ) : 0 ≤ Apart m :=
  Finset.sum_nonneg (fun q _ => mul_nonneg (syncPi_nonneg q) (sq_nonneg _))

lemma Apart_eq_zero_of_ge {m : ℕ} (hm : 286 ≤ m) : Apart m = 0 := by
  unfold Apart
  refine Finset.sum_eq_zero (fun q _ => ?_)
  have hg : g (m + 1) q = 0 := by
    apply g_eq_zero_of_not_located
    intro hloc
    have hle := located_le_R hloc
    have hR := R_le q
    omega
  rw [hg]
  ring

lemma Bpart_nonneg (m : ℕ) : 0 ≤ Bpart m := by
  unfold Bpart
  apply mul_nonneg (by norm_num)
  refine Finset.sum_nonneg (fun q _ => ?_)
  refine mul_nonneg (syncPi_nonneg q) ?_
  split_ifs
  · exact sq_nonneg _
  · exact le_refl 0

/-- 定位项的前 286 项和 = `202 + 17/1984`（`SyncScore.sum_weighted_sq`）。 -/
lemma sum_Apart_range : (∑ m ∈ Finset.range 286, Apart m) = 202 + 17 / 1984 := by
  unfold Apart
  rw [Finset.sum_comm]
  calc (∑ q : QS, ∑ m ∈ Finset.range 286, syncPi q * (g (m + 1) q) ^ 2)
      = ∑ q : QS, syncPi q * ∑ m ∈ Finset.range 286, (g (m + 1) q) ^ 2 := by
        refine Finset.sum_congr rfl (fun q _ => ?_)
        rw [Finset.mul_sum]
    _ = 202 + 17 / 1984 := sum_weighted_sq

lemma sum_Apart_range_cast :
    (∑ m ∈ Finset.range 286, (Apart m : ℝ)) = (202 + 17 / 1984 : ℝ) := by
  rw [← Rat.cast_sum, sum_Apart_range]
  norm_num

lemma hasSum_Apart : HasSum (fun m : ℕ => (Apart m : ℝ)) (202 + 17 / 1984 : ℝ) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (f := fun m : ℕ => (Apart m : ℝ))
    (fun m => by exact_mod_cast Apart_nonneg m)]
  have hconst : ∀ N : ℕ, 286 ≤ N →
      (∑ m ∈ Finset.range N, (Apart m : ℝ)) = (202 + 17 / 1984 : ℝ) := by
    intro N hN
    have hsplit : N = 286 + (N - 286) := by omega
    rw [hsplit, Finset.sum_range_add]
    have hzero : (∑ m ∈ Finset.range (N - 286), (Apart (286 + m) : ℝ)) = 0 := by
      refine Finset.sum_eq_zero (fun m _ => ?_)
      rw [Apart_eq_zero_of_ge (by omega : 286 ≤ 286 + m)]
      simp
    rw [hzero, add_zero, sum_Apart_range_cast]
  refine (tendsto_const_nhds (x := (202 + 17 / 1984 : ℝ))).congr' ?_
  filter_upwards [Filter.eventually_atTop.2 ⟨286, fun N hN => hN⟩] with N hN
  exact (hconst N hN).symm

/-- 单行尾和：固定 `q` 的尾项在 `m<N` 上的和 = `1 - V_{N-R(q)+1}`。 -/
lemma sum_B_row (N : ℕ) (hN : 287 ≤ N) (q : QS) :
    (∑ m ∈ Finset.range N,
        (if R q < m + 1 then (w (m + 1 - R q)) ^ 2 else 0)) =
      1 - V (((N - R q : ℕ) : ℤ) + 1) := by
  have hR := R_le q
  have hqN : R q ≤ N := by omega
  have hNsplit : N = R q + (N - R q) := by omega
  conv_lhs => rw [hNsplit, Finset.sum_range_add]
  have h1 : (∑ m ∈ Finset.range (R q),
      (if R q < m + 1 then (w (m + 1 - R q)) ^ 2 else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun m hm => ?_)
    have hm' : m < R q := Finset.mem_range.mp hm
    rw [if_neg (by omega)]
  have h2 : (∑ k ∈ Finset.range (N - R q),
        (if R q < R q + k + 1 then (w (R q + k + 1 - R q)) ^ 2 else 0)) =
      ∑ k ∈ Finset.range (N - R q), (w (k + 1)) ^ 2 := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hk : R q < R q + k + 1 := by omega
    rw [if_pos hk, show R q + k + 1 - R q = k + 1 by omega]
  rw [h1, zero_add, h2]
  exact telescope (N - R q)

/-- 尾项前 `N` 项和：`(49/64) ∑_q π(q) (1 - V_{N-R(q)+1})`（`N ≥ 287`）。 -/
lemma sum_Bpart_range (N : ℕ) (hN : 287 ≤ N) :
    (∑ m ∈ Finset.range N, Bpart m) =
      (49 / 64) * ∑ q : QS, syncPi q * (1 - V (((N - R q : ℕ) : ℤ) + 1)) := by
  unfold Bpart
  rw [← Finset.mul_sum]
  have hmain : (∑ m ∈ Finset.range N,
        ∑ q : QS, syncPi q * (if R q < m + 1 then (w (m + 1 - R q)) ^ 2 else 0)) =
      ∑ q : QS, syncPi q * (1 - V (((N - R q : ℕ) : ℤ) + 1)) := by
    calc (∑ m ∈ Finset.range N,
          ∑ q : QS, syncPi q * (if R q < m + 1 then (w (m + 1 - R q)) ^ 2 else 0))
        = ∑ q : QS, ∑ m ∈ Finset.range N,
            syncPi q * (if R q < m + 1 then (w (m + 1 - R q)) ^ 2 else 0) := Finset.sum_comm
      _ = ∑ q : QS, syncPi q * ∑ m ∈ Finset.range N,
            (if R q < m + 1 then (w (m + 1 - R q)) ^ 2 else 0) := by
          refine Finset.sum_congr rfl (fun q _ => ?_)
          rw [Finset.mul_sum]
      _ = ∑ q : QS, syncPi q * (1 - V (((N - R q : ℕ) : ℤ) + 1)) := by
          refine Finset.sum_congr rfl (fun q _ => ?_)
          rw [sum_B_row N hN q]
  rw [hmain]

/-- 尾部 `HasSum`：`∑_m Bpart m = (49/64)(29/31)`。 -/
lemma hasSum_Bpart : HasSum (fun m : ℕ => (Bpart m : ℝ)) ((49 / 64) * (29 / 31)) := by
  let fq : QS → ℕ → ℝ := fun q n => if n < R q then 0 else (wR (n - R q + 1)) ^ 2
  have hq : ∀ q : QS,
      HasSum (fun n : ℕ => (syncPi q : ℝ) * fq q n) ((syncPi q : ℝ) * (29 / 31)) := by
    intro q
    have hshift : HasSum (fun n : ℕ => fq q (n + R q)) (29 / 31) := by
      have hseq : (fun n : ℕ => fq q (n + R q)) = fun k : ℕ => (wR (k + 1)) ^ 2 := by
        funext n
        simp only [fq]
        have h1 : ¬ n + R q < R q := by omega
        have h2 : n + R q - R q + 1 = n + 1 := by omega
        rw [if_neg h1, h2]
      rw [hseq]
      exact wR_sq_hasSum
    have h0 : (∑ i ∈ Finset.range (R q), fq q i) = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      simp only [fq]
      rw [if_pos (Finset.mem_range.mp hi)]
    have h1 : HasSum (fq q) (29 / 31 + ∑ i ∈ Finset.range (R q), fq q i) :=
      (hasSum_nat_add_iff (f := fq q) (R q)).mp hshift
    rw [h0, add_zero] at h1
    exact h1.mul_left (syncPi q : ℝ)
  have hsum := hasSum_sum (s := Finset.univ) (fun q _ => hq q)
  have hval : (∑ q : QS, (syncPi q : ℝ) * (29 / 31)) = 29 / 31 := by
    rw [← Finset.sum_mul]
    have h1 : (∑ q : QS, (syncPi q : ℝ)) = 1 := by
      rw [← Rat.cast_sum, syncPi_sum]
      norm_num
    rw [h1, one_mul]
  rw [hval] at hsum
  have hmul := hsum.mul_left ((49 : ℚ) / 64 : ℝ)
  have hcastB : ∀ m : ℕ, (Bpart m : ℝ) =
      ((49 : ℚ) / 64 : ℝ) * ∑ q : QS,
        (syncPi q : ℝ) * (if R q < m + 1 then (wR (m + 1 - R q)) ^ 2 else 0) := by
    intro m
    unfold Bpart
    rw [Rat.cast_mul]
    have hsum_cast : (((∑ q : QS, syncPi q *
        (if R q < m + 1 then (w (m + 1 - R q)) ^ 2 else 0)) : ℚ) : ℝ) =
        ∑ q : QS, (syncPi q : ℝ) *
          (if R q < m + 1 then (wR (m + 1 - R q)) ^ 2 else 0) := by
      rw [Rat.cast_sum]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [Rat.cast_mul]
      by_cases h : R q < m + 1
      · rw [if_pos h, if_pos h, Rat.cast_pow]
        simp [wR]
      · rw [if_neg h, if_neg h]
        simp
    rw [hsum_cast]
    norm_num
  have hfun : (fun m : ℕ => ((49 : ℚ) / 64 : ℝ) * ∑ q : QS, (syncPi q : ℝ) * fq q m) =
      fun m : ℕ => (Bpart m : ℝ) := by
    funext m
    rw [hcastB m]
    rw [Finset.mul_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    by_cases h : m < R q
    · have h2 : ¬ R q < m + 1 := by omega
      simp only [fq]
      rw [if_pos h, if_neg h2]
      try simp
    · have h2 : R q < m + 1 := by omega
      have h3 : m - R q + 1 = m + 1 - R q := by omega
      simp only [fq]
      rw [if_neg h, if_pos h2, h3]
      try simp [wR]
  rw [hfun] at hmul
  exact hmul

/-- **精确无穷和（PLAN D.2）**：`∑_{m≥1} Λ(m) = 201103/992`。 -/
theorem syncLam_hasSum_exact :
    HasSum (fun m : ℕ => (syncLam (m + 1) : ℝ)) (201103 / 992 : ℝ) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (f := fun m : ℕ => (syncLam (m + 1) : ℝ))
    (fun m => by
      have h : 0 ≤ syncLam (m + 1) := by
        rw [syncLam_succ_eq_sum_div m]
        exact Finset.sum_nonneg (fun q _ => div_nonneg (sq_nonneg _) (syncPi_nonneg q))
      exact_mod_cast h)]
  have hA := hasSum_Apart.tendsto_sum_nat
  have hB := hasSum_Bpart.tendsto_sum_nat
  have hsum := hA.add hB
  have htarget : (202 + 17 / 1984 : ℝ) + (49 / 64) * (29 / 31) = 201103 / 992 := by
    norm_num
  rw [htarget] at hsum
  refine hsum.congr' ?_
  filter_upwards with N
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [syncLam_decomp m]
  push_cast
  ring

/-! ## 九、所有 `m ≥ 287` 的得分项严格正 -/

/-- 每格延迟可控的队列：前 `s` 格标签为 0（延迟 1），其余为 `2047`（延迟 0）。 -/
def Qd (s : ℕ) : SyncQueue :=
  fun i => if i.val < s then (0 : Fin 2048) else (2047 : Fin 2048)

lemma delay_Qd (s : ℕ) (i : Fin 17) :
    delay (Qd s) i = if i.val < s then 1 else 0 := by
  unfold delay Qd
  by_cases h : i.val < s
  · rw [if_pos h, if_pos h]
    have h0 : (0 : Fin 2048) = (0 : Fin 2048) := rfl
    have hlf : labelFirst (0 : Fin 2048) = false := by decide
    rw [hlf]; rfl
  · rw [if_neg h, if_neg h]
    have hlf : labelFirst (2047 : Fin 2048) = true := labelFirst_2047
    rw [hlf]; rfl

lemma cumDelayNorm_Qd (s : ℕ) (hs : s ≤ 17) : cumDelayNorm (Qd s) 16 = s := by
  unfold cumDelayNorm
  have hpt : ∀ i : Fin 17,
      (if i.val ≤ (16 : Fin 17).val then delay (Qd s) i else 0) =
        (if i.val < s then 1 else 0) := by
    intro i
    have hi16 : i.val ≤ (16 : Fin 17).val := by
      have := i.isLt
      have h16 : ((16 : Fin 17) : ℕ) = 16 := by norm_num
      omega
    rw [if_pos hi16, delay_Qd]
  rw [Finset.sum_congr rfl (fun i _ => hpt i)]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < s then (1 : ℕ) else 0) 17]
  have hf : (Finset.range 17).filter (fun i => i < s) = Finset.range s := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter, hf, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

/-- 每个 `r ∈ [255, 286]` 都是某个普通态（`inl`）的 `R(q)`。 -/
lemma R_exists_inl (r : ℕ) (hr1 : 255 ≤ r) (hr2 : r ≤ 286) :
    ∃ (a : SyncQueue) (p : SyncPrefix), R (.inl (a, p)) = r := by
  by_cases hle : r - 255 ≤ 14
  · have hjv : min (r - 255) 14 = r - 255 := min_eq_left hle
    refine ⟨Qd 0, ⟨⟨r - 255, by omega⟩, ⟨0, by positivity⟩⟩, ?_⟩
    rw [R_normal_eq]
    change 255 + (r - 255) + cumDelayNorm (Qd 0) 16 = r
    rw [cumDelayNorm_Qd 0 (by norm_num)]
    omega
  · have hjv : min (r - 255) 14 = 14 := min_eq_right (by omega : 14 ≤ r - 255)
    refine ⟨Qd (r - 255 - 14), ⟨⟨14, by norm_num⟩, ⟨0, by positivity⟩⟩, ?_⟩
    rw [R_normal_eq]
    change 255 + 14 + cumDelayNorm (Qd (r - 255 - 14)) 16 = r
    rw [cumDelayNorm_Qd (r - 255 - 14) (by omega)]
    omega

/-- 若 `f ≥ 0` 且在某个普通态 `(a0,p0)` 上严格正，则 `∑_q f(q) > 0`（避免 `QS` 的 `Finset.mem_univ` 递归）。 -/
lemma sum_QS_pos_of_inl {f : QS → ℚ} (hnonneg : ∀ q, 0 ≤ f q)
    (a0 : SyncQueue) (p0 : SyncPrefix) (hpos : 0 < f (.inl (a0, p0))) :
    0 < ∑ q : QS, f q := by
  rw [sum_QS_decomp]
  have h1 : 0 < ∑ p : SyncPrefix, f (.inl (a0, p)) := by
    have hle := Finset.single_le_sum (s := Finset.univ)
      (f := fun p : SyncPrefix => f (.inl (a0, p)))
      (fun p _ => hnonneg (.inl (a0, p))) (Finset.mem_univ p0)
    exact lt_of_lt_of_le hpos hle
  have h2 : 0 < ∑ a : SyncQueue, ∑ p : SyncPrefix, f (.inl (a, p)) := by
    have hle := Finset.single_le_sum (s := Finset.univ)
      (f := fun a : SyncQueue => ∑ p : SyncPrefix, f (.inl (a, p)))
      (fun a _ => Finset.sum_nonneg (fun p _ => hnonneg (.inl (a, p)))) (Finset.mem_univ a0)
    exact lt_of_lt_of_le h1 hle
  have h3 : 0 ≤ ∑ w : SyncWait, f (.inr w) := Finset.sum_nonneg (fun w _ => hnonneg (.inr w))
  linarith

/-- 每个 `r ∈ [255, 286]` 的平稳质量严格正。 -/
lemma R_mass_pos (r : ℕ) (hr1 : 255 ≤ r) (hr2 : r ≤ 286) :
    0 < ∑ q : QS, if R q = r then syncPi q else 0 := by
  obtain ⟨a0, p0, hp0⟩ := R_exists_inl r hr1 hr2
  refine sum_QS_pos_of_inl (f := fun q : QS => if R q = r then syncPi q else 0)
    (fun q => by
      split_ifs
      · exact syncPi_nonneg q
      · exact le_refl 0) a0 p0 ?_
  have hq : (if R (.inl (a0, p0) : QS) = r then syncPi (.inl (a0, p0) : QS) else 0) =
      syncPi (.inl (a0, p0) : QS) := by rw [hp0]; simp
  rw [hq]
  exact syncPi_pos _

lemma syncLam_eq_tail (m : ℕ) (hm : 287 ≤ m) :
    syncLam m = (49 / 64) * ∑ q : QS, syncPi q * (w (m - R q)) ^ 2 := by
  have h := syncLam_succ_eq_sum_Z (m - 1)
  rw [show m - 1 + 1 = m by omega] at h
  rw [h]
  have hpt : ∀ q : QS, syncPi q * (Z m q) ^ 2 =
      (49 / 64) * (syncPi q * (w (m - R q)) ^ 2) := by
    intro q
    have hgt : R q < m := by
      have hR := R_le q
      omega
    rw [Z_of_gt hgt]
    ring
  rw [Finset.sum_congr rfl (fun q _ => hpt q), ← Finset.mul_sum]

/-- **`m ≥ 287` 的得分项全严格正**（`w` 无连续 16 零 + 每个 `R` 取值正质量）。 -/
theorem sync_tail_all_pos (m : ℕ) (hm : 287 ≤ m) : 0 < syncLam m := by
  rw [syncLam_eq_tail m hm]
  have hex : ∃ r : ℕ, 255 ≤ r ∧ r ≤ 286 ∧ w (m - r) ≠ 0 := by
    by_contra h
    have hall : ∀ r : ℕ, 255 ≤ r → r ≤ 286 → w (m - r) = 0 := by
      intro r hr1 hr2
      by_contra hne
      exact h ⟨r, hr1, hr2, hne⟩
    apply w_no_16_zero (k := m - 286) (by omega)
    intro j hj1 hj2
    have hr1 : 255 ≤ m - j := by omega
    have hr2 : m - j ≤ 286 := by omega
    have h0 := hall (m - j) hr1 hr2
    rwa [show m - (m - j) = j by omega] at h0
  obtain ⟨r, hr1, hr2, hwne⟩ := hex
  obtain ⟨a0, p0, hp0⟩ := R_exists_inl r hr1 hr2
  have hSpos : 0 < ∑ q : QS, syncPi q * (w (m - R q)) ^ 2 := by
    refine sum_QS_pos_of_inl (f := fun q : QS => syncPi q * (w (m - R q)) ^ 2)
      (fun q => mul_nonneg (syncPi_nonneg q) (sq_nonneg _)) a0 p0 ?_
    have hq0 : (.inl (a0, p0) : QS) = .inl (a0, p0) := rfl
    show 0 < syncPi (.inl (a0, p0) : QS) * (w (m - R (.inl (a0, p0) : QS))) ^ 2
    rw [hp0]
    exact mul_pos (syncPi_pos _) (sq_pos_of_ne_zero hwne)
  exact mul_pos (by norm_num) hSpos

end MathlibEnv.V6R23.SyncExact
