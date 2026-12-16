/-
# MathlibEnv.V6R22.SyncScore

R22（题书 22 号）§4 同步等待机的**得分下界**（组 `sync-score`，子命名空间 `MathlibEnv.V6R22.SyncScore`）。

本文件只做得分下界，不声称 `lamM m = ∑ π g_m²`。等待机的「已定位读头」`g`（前缀位与按废位延迟
定位的块坐标，未定位处为 0）在已定位位置等于真实条件均值，但未定位处真实条件均值未必为零；
故只证逐点下界 `(v_m)²/π ≥ π g_m²`，再求和。

交付：

* `G : Machine RS`（`Sync.eQS` 搬运后的等待机）、`piS : Fin RS → ℚ`（搬运后的平稳律）、
  `syncLam m : ℚ := G.lamM piS m`（滞后 `m` 的得分项）；
* `iterVec_eq_pushF_u`：`iterVec G piS n = pushF eQS (u n)`（`u` 是 `Sync` 的一阶流递推）；
* `syncLam_eq_sum_div`：`syncLam m = ∑ q, (u (m-1) q)² / syncPi q`（`m ≥ 1`）；
* `block_sq_pointwise` / `sum_block_sq`：17 个两两不交、长度 15、落在 `1..286` 的块区间上
  的块指示平方和通式；
* `sum_sq_per_state`：逐态平方和
  `∑ m ∈ range 286, (g (m+1) q)² = phase(q) + 17*15*49/64`（普通态相位 `j`，等待态 0）；
* `sum_pi_phase`：`∑ q, syncPi q * phase q = 210/31`；总块项 `12495/64`；
* `pointwise_ge`：`(u (m-1) q)² / syncPi q ≥ syncPi q * (g m q)²`（已定位处用
  `Sync.sync_loc_mean`；未定位处 `g = 0` 且左边非负）；
* `sync_score_lower`：`202 + 17/1984 ≤ ∑ m ∈ range 286, syncLam (m+1)`。

全部证明只用 `Sync` 的状态/平稳/读头/定位引理与 `Sync.sync_loc_mean`，不修改 `Sync.lean`。
-/
import Mathlib
import MathlibEnv.V6R22.Sync
import MathlibEnv.V6R22.LagBridge
import MathlibEnv.V6R22.Code15

set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R22.SyncScore

open MathlibEnv.V6R22
open MathlibEnv.V6R22.Sync
open MathlibEnv.V6R21 (Machine)
open MathlibEnv.V6R21.Machine (wNormSq)

/-! ## 一、等待机搬到 `Fin RS` 与得分项 -/

/-- 等待机沿 `eQS` 搬运出的 `Machine`。 -/
noncomputable def G : Machine RS := toMachine eQS syncStep0 syncStep1

/-- 等待机平稳律沿 `eQS` 搬运到 `Fin RS`。 -/
noncomputable def piS : Fin RS → ℚ := pushPi eQS syncPi

/-- 等待机滞后 `m` 的得分项：`lamM` 在搬运后机器上的值。 -/
noncomputable def syncLam (m : ℕ) : ℚ := G.lamM piS m

/-- 搬运后的等待机以 `piS` 为平稳律（直接由 `Sync.sync_stationary` 搬运）。 -/
theorem G_isStationary : G.IsStationary piS :=
  toMachine_isStationary eQS syncStep0 syncStep1 syncPi syncPi_nonneg syncPi_sum sync_stationary

@[simp] theorem G_step0 (i : Fin RS) : G.step0 i = eQS (syncStep0 (eQS.symm i)) := rfl

@[simp] theorem G_step1 (i : Fin RS) : G.step1 i = eQS (syncStep1 (eQS.symm i)) := rfl

/-- `iterVec` 与一阶流递推 `u` 的桥：`iterVec n = pushF eQS (u n)`。 -/
theorem iterVec_eq_pushF_u (n : ℕ) :
    iterVec G piS n = pushF eQS (u n) := by
  induction n with
  | zero =>
    funext i
    rw [iterVec_zero]
    have h := uVec_push eQS syncStep0 syncStep1 syncPi (eQS.symm i)
    simpa [G, piS, pushF, u_zero] using h
  | succ n ih =>
    funext i
    rw [iterVec_succ, ih]
    have h := advance_push eQS syncStep0 syncStep1 (u n) (eQS.symm i)
    simpa [G, pushF, u_succ] using h

/-- `syncLam m` 的逐状态平方和/平稳权形式（`m ≥ 1`）：`Λ(m) = ∑ q, (u (m-1) q)² / π q`。 -/
theorem syncLam_eq_sum_div (m : ℕ) (_hm : 1 ≤ m) :
    syncLam m = ∑ q : QS, (u (m - 1) q) ^ 2 / syncPi q := by
  unfold syncLam
  rw [lamM_eq_iterVec G piS m, iterVec_eq_pushF_u]
  unfold wNormSq
  rw [sum_Fin_eq_sum_Q eQS]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  simp [piS, pushF, pushPi]

/-- `syncLam (m+1)` 的形式（无 `m-1` 减法）。 -/
theorem syncLam_succ_eq_sum_div (m : ℕ) :
    syncLam (m + 1) = ∑ q : QS, (u m q) ^ 2 / syncPi q := by
  simpa using syncLam_eq_sum_div (m + 1) (Nat.succ_le_succ (Nat.zero_le m))

/-! ## 二、17 个块区间的平方和通式 -/

/-- 固定滞后 `n` 的块读头值：坐标 `14 - (n - L b)` 的符号乘 `7/8`。
`n ∉ [L b, L b + 14]` 时该值不被使用（指示为 0）。 -/
noncomputable def blockVal (a : SyncQueue) (L : Fin 17 → ℕ) (n : ℕ) (b : Fin 17) : ℚ :=
  (7 : ℚ) / 8 * signCoord (decode (a b)) ⟨14 - (n - L b), by omega⟩

theorem blockVal_sq (a : SyncQueue) (L : Fin 17 → ℕ) (n : ℕ) (b : Fin 17) :
    (blockVal a L n b) ^ 2 = (49 : ℚ) / 64 := by
  unfold blockVal
  rw [mul_pow, signCoord_sq]
  norm_num

/-- 区间计数：`n ∈ [L, L+14]` 的 `m = n - 1` 恰有 15 个（当 `1 ≤ L` 且 `L + 14 ≤ 286`）。 -/
theorem sum_interval_count (L : ℕ) (hlo : 1 ≤ L) (hhi : L + 14 ≤ 286) (q : ℚ) :
    (∑ m ∈ Finset.range 286, (if L ≤ m + 1 ∧ m + 1 ≤ L + 14 then q else 0)) = 15 * q := by
  have hfilt : (Finset.range 286).filter (fun m => L ≤ m + 1 ∧ m + 1 ≤ L + 14) =
      Finset.Ico (L - 1) (L + 14) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [← Finset.sum_filter, hfilt, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hcard : L + 14 - (L - 1) = 15 := by omega
  rw [hcard]
  norm_num

/-- 固定滞后：两两不交的块区间上，块指示和的平方等于单块平方的指示和。 -/
theorem block_sq_pointwise {L : Fin 17 → ℕ} {c : Fin 17 → ℕ → ℚ}
    (hsep : ∀ b1 b2 : Fin 17, b1.val < b2.val → L b1 + 14 < L b2)
    (m : ℕ)
    (hsq : ∀ b : Fin 17, L b ≤ m + 1 → m + 1 ≤ L b + 14 → (c b m) ^ 2 = (49 : ℚ) / 64) :
    (∑ b : Fin 17, if L b ≤ m + 1 ∧ m + 1 ≤ L b + 14 then c b m else 0) ^ 2 =
      ∑ b : Fin 17, if L b ≤ m + 1 ∧ m + 1 ≤ L b + 14 then (49 : ℚ) / 64 else 0 := by
  by_cases h : ∃ b : Fin 17, L b ≤ m + 1 ∧ m + 1 ≤ L b + 14
  · obtain ⟨b0, hb0⟩ := h
    have hother : ∀ b : Fin 17, b ≠ b0 → ¬ (L b ≤ m + 1 ∧ m + 1 ≤ L b + 14) := by
      intro b hb hb'
      have hne : b.val ≠ b0.val := fun hv => hb (Fin.ext hv)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hsep b b0 hlt; omega
      · have := hsep b0 b hgt; omega
    have h1 : (∑ b : Fin 17, if L b ≤ m + 1 ∧ m + 1 ≤ L b + 14 then c b m else 0) =
        c b0 m := by
      rw [Finset.sum_eq_single b0]
      · simp [hb0]
      · intro b _ hb; rw [ite_eq_right (hother b hb)]
      · intro h'; exact absurd (Finset.mem_univ b0) h'
    have h2 : (∑ b : Fin 17,
        if L b ≤ m + 1 ∧ m + 1 ≤ L b + 14 then (49 : ℚ) / 64 else 0) = (49 : ℚ) / 64 := by
      rw [Finset.sum_eq_single b0]
      · simp [hb0]
      · intro b _ hb; rw [ite_eq_right (hother b hb)]
      · intro h'; exact absurd (Finset.mem_univ b0) h'
    rw [h1, h2, hsq b0 hb0.1 hb0.2]
  · have hno : ∀ b : Fin 17, ¬ (L b ≤ m + 1 ∧ m + 1 ≤ L b + 14) :=
      fun b hb => h ⟨b, hb⟩
    have h1 : (∑ b : Fin 17, if L b ≤ m + 1 ∧ m + 1 ≤ L b + 14 then c b m else 0) = 0 := by
      refine Finset.sum_eq_zero (fun b _ => ?_); rw [ite_eq_right (hno b)]
    have h2 : (∑ b : Fin 17,
        if L b ≤ m + 1 ∧ m + 1 ≤ L b + 14 then (49 : ℚ) / 64 else 0) = 0 := by
      refine Finset.sum_eq_zero (fun b _ => ?_); rw [ite_eq_right (hno b)]
    rw [h1, h2]; norm_num

/-- 17 个块区间的平方和通式：若块最新位滞后 `L b` 严格分离、落在 `1..286`，
每块 15 个坐标的符号平方为 1，则 `g` 的块部分平方和恰为 `17*15*49/64`。 -/
theorem sum_block_sq {L : Fin 17 → ℕ} {c : Fin 17 → ℕ → ℚ}
    (hsep : ∀ b1 b2 : Fin 17, b1.val < b2.val → L b1 + 14 < L b2)
    (hlo : ∀ b : Fin 17, 1 ≤ L b)
    (hhi : ∀ b : Fin 17, L b + 14 ≤ 286)
    (hsq : ∀ b m, L b ≤ m + 1 → m + 1 ≤ L b + 14 → (c b m) ^ 2 = (49 : ℚ) / 64) :
    (∑ m ∈ Finset.range 286,
        (∑ b : Fin 17, if L b ≤ m + 1 ∧ m + 1 ≤ L b + 14 then c b m else 0) ^ 2)
      = 17 * 15 * 49 / 64 := by
  calc
    (∑ m ∈ Finset.range 286,
        (∑ b : Fin 17, if L b ≤ m + 1 ∧ m + 1 ≤ L b + 14 then c b m else 0) ^ 2)
        = ∑ m ∈ Finset.range 286,
            ∑ b : Fin 17,
              if L b ≤ m + 1 ∧ m + 1 ≤ L b + 14 then (49 : ℚ) / 64 else 0 := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          exact block_sq_pointwise hsep m (fun b => hsq b m)
    _ = ∑ b : Fin 17,
          ∑ m ∈ Finset.range 286,
            if L b ≤ m + 1 ∧ m + 1 ≤ L b + 14 then (49 : ℚ) / 64 else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ b : Fin 17, 15 * ((49 : ℚ) / 64) := by
          refine Finset.sum_congr rfl (fun b _ => ?_)
          exact sum_interval_count (L b) (hlo b) (hhi b) ((49 : ℚ) / 64)
    _ = 17 * 15 * 49 / 64 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num

/-! ## 三、`g` 的块展开与逐态平方和 -/

/-- 普通态、`n > j` 时 `g n` 是 17 个块指示之和。 -/
theorem g_block_norm_sum (a : SyncQueue) (j : Fin 15) (w : Fin (2 ^ j.val)) (n : ℕ)
    (hn : ¬ n ≤ j.val) :
    g n (.inl (a, ⟨j, w⟩)) =
      ∑ b : Fin 17,
        if Lnorm a j.val b ≤ n ∧ n ≤ Lnorm a j.val b + 14 then
          blockVal a (Lnorm a j.val) n b else 0 := by
  simp only [g]
  rw [ite_eq_right hn]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  by_cases hb : Lnorm a j.val b ≤ n ∧ n ≤ Lnorm a j.val b + 14
  · simp [hb, blockVal]
  · simp [hb]

/-- 等待态 `g n` 是 17 个块指示之和。 -/
theorem g_block_wait_sum (w : SyncWait) (n : ℕ) :
    g n (.inr w) =
      ∑ b : Fin 17,
        if Lwait w.1 b ≤ n ∧ n ≤ Lwait w.1 b + 14 then
          blockVal w.1 (Lwait w.1) n b else 0 := by
  simp only [g]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  by_cases hb : Lwait w.1 b ≤ n ∧ n ≤ Lwait w.1 b + 14
  · simp [hb, blockVal]
  · simp [hb]

/-- 普通态的相位（前缀长度）；等待态记 0。 -/
def phase : QS → ℚ
  | .inl (_, p) => (p.1.val : ℚ)
  | .inr _ => 0

/-- 普通态逐态平方和：`∑_{m<286} (g (m+1) q)² = j + 17*15*49/64`。 -/
theorem sum_sq_per_state_normal (a : SyncQueue) (j : Fin 15) (w : Fin (2 ^ j.val)) :
    (∑ m ∈ Finset.range 286, (g (m + 1) (.inl (a, ⟨j, w⟩))) ^ 2)
      = (j.val : ℚ) + 17 * 15 * 49 / 64 := by
  have hpt : ∀ m ∈ Finset.range 286,
      (g (m + 1) (.inl (a, ⟨j, w⟩))) ^ 2 =
        (if m < j.val then (1 : ℚ) else 0) +
          (∑ b : Fin 17,
            if Lnorm a j.val b ≤ m + 1 ∧ m + 1 ≤ Lnorm a j.val b + 14 then
              blockVal a (Lnorm a j.val) (m + 1) b else 0) ^ 2 := by
    intro m _
    by_cases hlt : m < j.val
    · have hle : m + 1 ≤ j.val := by omega
      have hg : g (m + 1) (.inl (a, ⟨j, w⟩)) = prefixBit w.val (m + 1) := g_eq_prefix hle
      have hblock : (∑ b : Fin 17,
            if Lnorm a j.val b ≤ m + 1 ∧ m + 1 ≤ Lnorm a j.val b + 14 then
              blockVal a (Lnorm a j.val) (m + 1) b else 0) = 0 := by
        refine Finset.sum_eq_zero (fun b _ => ?_)
        rw [ite_eq_right]
        have hge : j.val + 1 ≤ Lnorm a j.val b := Lnorm_ge a j.val b
        omega
      rw [hg, hblock, ite_eq_left hlt, prefixBit_sq]
      norm_num
    · have hn : ¬ m + 1 ≤ j.val := by omega
      rw [g_block_norm_sum a j w (m + 1) hn, ite_eq_right hlt]
      norm_num
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
  have h1 : (∑ m ∈ Finset.range 286, (if m < j.val then (1 : ℚ) else 0)) = (j.val : ℚ) := by
    have hfilt : (Finset.range 286).filter (fun m => m < j.val) = Finset.range j.val := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num
  have h2 : (∑ m ∈ Finset.range 286,
        (∑ b : Fin 17,
          if Lnorm a j.val b ≤ m + 1 ∧ m + 1 ≤ Lnorm a j.val b + 14 then
            blockVal a (Lnorm a j.val) (m + 1) b else 0) ^ 2)
      = 17 * 15 * 49 / 64 := by
    refine sum_block_sq (c := fun b m => blockVal a (Lnorm a j.val) (m + 1) b) ?_ ?_ ?_ ?_
    · intro b1 b2 h; exact Lnorm_strict a j.val h
    · intro b; have := Lnorm_ge a j.val b; omega
    · intro b; exact Lnorm_le a j b
    · intro b m _ _; exact blockVal_sq a (Lnorm a j.val) (m + 1) b
  rw [h1, h2]

/-- 等待态逐态平方和：`17` 块全部可定位，相位记 0。 -/
theorem sum_sq_per_state_wait (w : SyncWait) :
    (∑ m ∈ Finset.range 286, (g (m + 1) (.inr w)) ^ 2) = 17 * 15 * 49 / 64 := by
  have hpt : ∀ m ∈ Finset.range 286,
      (g (m + 1) (.inr w)) ^ 2 =
        (∑ b : Fin 17,
          if Lwait w.1 b ≤ m + 1 ∧ m + 1 ≤ Lwait w.1 b + 14 then
            blockVal w.1 (Lwait w.1) (m + 1) b else 0) ^ 2 := by
    intro m _; rw [g_block_wait_sum w (m + 1)]
  rw [Finset.sum_congr rfl hpt]
  refine sum_block_sq (c := fun b m => blockVal w.1 (Lwait w.1) (m + 1) b) ?_ ?_ ?_ ?_
  · intro b1 b2 h; exact Lwait_strict w.1 h
  · intro b; exact Lwait_ge w.1 b
  · intro b; exact Lwait_le w.1 b
  · intro b m _ _; exact blockVal_sq w.1 (Lwait w.1) (m + 1) b

/-- 逐态平方和：`∑_{m<286} (g (m+1) q)² = phase(q) + 17*15*49/64`。 -/
theorem sum_sq_per_state (q : QS) :
    (∑ m ∈ Finset.range 286, (g (m + 1) q) ^ 2) = phase q + 17 * 15 * 49 / 64 := by
  rcases q with ⟨a, p⟩ | w
  · obtain ⟨j, w⟩ := p
    simpa [phase] using sum_sq_per_state_normal a j w
  · simpa [phase] using sum_sq_per_state_wait w

/-! ## 四、权重平均：相位项与块项 -/

/-- 相位加权平均：`∑ q, π q * phase q = 210/31`。 -/
theorem sum_pi_phase : (∑ q : QS, syncPi q * phase q) = 210 / 31 := by
  rw [Fintype.sum_sum_type]
  have hwait : (∑ w : SyncWait, syncPi (.inr w) * phase (.inr w)) = 0 := by
    refine Finset.sum_eq_zero (fun w _ => ?_)
    simp [phase]
  rw [hwait, add_zero]
  rw [Fintype.sum_prod_type]
  have hlayer : ∀ a : SyncQueue,
      (∑ p : SyncPrefix, syncPi (.inl (a, p)) * phase (.inl (a, p))) =
        2 / (31 * 2048 ^ 17) * 105 := by
    intro a
    rw [Fintype.sum_sigma]
    have hinner : ∀ j : Fin 15,
        (∑ w : Fin (2 ^ j.val), syncPi (.inl (a, ⟨j, w⟩)) * phase (.inl (a, ⟨j, w⟩))) =
          2 / (31 * 2048 ^ 17) * (j.val : ℚ) := by
      intro j
      have hconst : ∀ w : Fin (2 ^ j.val),
          syncPi (.inl (a, ⟨j, w⟩)) * phase (.inl (a, ⟨j, w⟩)) =
            (j.val : ℚ) * (2 / (31 * 2048 ^ 17 * 2 ^ j.val)) := by
        intro w; simp [syncPi, phase]; ring
      rw [Finset.sum_congr rfl (fun w _ => hconst w)]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcast : (((2 ^ j.val : ℕ)) : ℚ) = (2 : ℚ) ^ j.val := by push_cast; rfl
      rw [hcast]
      have h2 : (2 : ℚ) ^ j.val ≠ 0 := by positivity
      have h31 : (31 : ℚ) ≠ 0 := by norm_num
      have h2048 : (2048 : ℚ) ^ 17 ≠ 0 := by positivity
      field_simp
    rw [Finset.sum_congr rfl (fun j _ => hinner j)]
    have hsumj : (∑ j : Fin 15, (j.val : ℚ)) = 105 := by
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (j : ℚ)) 15]
      norm_num
    rw [← Finset.mul_sum, hsumj]
  rw [Finset.sum_congr rfl (fun a _ => hlayer a)]
  rw [Finset.sum_const, Finset.card_univ, card_SyncQueue, nsmul_eq_mul]
  have hcast : (((2048 ^ 17 : ℕ)) : ℚ) = (2048 : ℚ) ^ 17 := by push_cast; rfl
  rw [hcast]
  have h2048 : (2048 : ℚ) ^ 17 ≠ 0 := by positivity
  have h31 : (31 : ℚ) ≠ 0 := by norm_num
  field_simp
  ring

/-- 常数项加权平均：`∑ q, π q * c = c`（用 `syncPi_sum`）。 -/
theorem sum_pi_const (c : ℚ) : (∑ q : QS, syncPi q * c) = c := by
  rw [← Finset.sum_mul, syncPi_sum, one_mul]

/-- 普通态总质量 `30/31`。 -/
theorem sum_pi_normal : (∑ q : SyncQueue × SyncPrefix, syncPi (.inl q)) = 30 / 31 := by
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl (fun a _ => sum_prefix_syncPi a)]
  rw [Finset.sum_const, Finset.card_univ, card_SyncQueue, nsmul_eq_mul]
  have hcast : (((2048 ^ 17 : ℕ)) : ℚ) = (2048 : ℚ) ^ 17 := by push_cast; rfl
  rw [hcast]
  have h2048 : (2048 : ℚ) ^ 17 ≠ 0 := by positivity
  have h31 : (31 : ℚ) ≠ 0 := by norm_num
  field_simp

/-- 等待态总质量 `1/31`。 -/
theorem sum_pi_wait : (∑ w : SyncWait, syncPi (.inr w)) = 1 / 31 := by
  have hconst : ∀ w : SyncWait, syncPi (.inr w) = 2 / (31 * 2048 ^ 17) := fun w => rfl
  rw [Finset.sum_congr rfl (fun w _ => hconst w)]
  rw [Finset.sum_const, Finset.card_univ, card_SyncWait, nsmul_eq_mul]
  have hcast : (((2048 ^ 16 * 1024 : ℕ)) : ℚ) = (2048 : ℚ) ^ 16 * 1024 := by norm_num
  rw [hcast]
  have h2048 : (2048 : ℚ) ^ 17 ≠ 0 := by positivity
  have h31 : (31 : ℚ) ≠ 0 := by norm_num
  field_simp
  ring

/-- 加权平方和：`∑ q, π q * ∑_{m<286} (g (m+1) q)² = 202 + 17/1984`。 -/
theorem sum_weighted_sq :
    (∑ q : QS, syncPi q * (∑ m ∈ Finset.range 286, (g (m + 1) q) ^ 2)) =
      202 + 17 / 1984 := by
  have h : ∀ q : QS, syncPi q * (∑ m ∈ Finset.range 286, (g (m + 1) q) ^ 2) =
      syncPi q * phase q + syncPi q * (17 * 15 * 49 / 64) := by
    intro q
    rw [sum_sq_per_state q]
    ring
  rw [Finset.sum_congr rfl (fun q _ => h q), Finset.sum_add_distrib, sum_pi_phase,
    sum_pi_const (17 * 15 * 49 / 64)]
  norm_num

/-! ## 五、逐点下界与总下界 -/

/-- 逐点下界：`(u (m-1) q)² / π q ≥ π q * (g m q)²`。
已定位处 `u (m-1) q = π q * g m q`（`Sync.sync_loc_mean`）；未定位处 `g m q = 0`，左边非负。 -/
theorem pointwise_ge (m : ℕ) (hm : 1 ≤ m) (q : QS) :
    (u (m - 1) q) ^ 2 / syncPi q ≥ syncPi q * (g m q) ^ 2 := by
  by_cases h : Located m q
  · have hEq : (u (m - 1) q) ^ 2 / syncPi q = syncPi q * (g m q) ^ 2 := by
      rw [sync_loc_mean m hm q h]
      have hpi : syncPi q ≠ 0 := ne_of_gt (syncPi_pos q)
      field_simp
    rw [hEq]
  · rw [g_eq_zero_of_not_located h]
    have hpi : 0 < syncPi q := syncPi_pos q
    have hnonneg : 0 ≤ (u (m - 1) q) ^ 2 / syncPi q := by positivity
    simpa using hnonneg

/-- **§4 得分下界**：等待机前 286 项得分和 `≥ 202 + 17/1984`。
用 `lamM = ∑ (v_m)²/π` 与逐点不等式 `(v_m)²/π ≥ π g_m²`，再按相位/块项平均；
**不声称** `lamM = ∑ π g_m²`（等待机 `g` 只是下界读头）。 -/
theorem sync_score_lower :
    (202 : ℚ) + 17 / 1984 ≤ ∑ m ∈ Finset.range 286, syncLam (m + 1) := by
  calc
    (202 : ℚ) + 17 / 1984
        = ∑ q : QS, syncPi q * (∑ m ∈ Finset.range 286, (g (m + 1) q) ^ 2) :=
          sum_weighted_sq.symm
    _ = ∑ m ∈ Finset.range 286,
          ∑ q : QS, syncPi q * (g (m + 1) q) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun q _ => ?_)
          rw [Finset.mul_sum]
    _ ≤ ∑ m ∈ Finset.range 286, ∑ q : QS, (u m q) ^ 2 / syncPi q := by
          refine Finset.sum_le_sum (fun m _ => ?_)
          exact Finset.sum_le_sum (fun q _ => pointwise_ge (m + 1) (by omega) q)
    _ = ∑ m ∈ Finset.range 286, syncLam (m + 1) := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          exact (syncLam_succ_eq_sum_div m).symm

/-- `INTERFACES.md` §4 的命名别名：等待机前 286 项得分下界。 -/
theorem sync_score :
    (202 : ℚ) + 17 / 1984 ≤ ∑ m ∈ Finset.range 286, syncLam (m + 1) :=
  sync_score_lower

/-- 等价的和式形式（`lamM` 直接展开）。 -/
theorem sum_lamM_lower :
    (202 : ℚ) + 17 / 1984 ≤
      ∑ m ∈ Finset.range 286, (toMachine eQS syncStep0 syncStep1).lamM
        (pushPi eQS syncPi) (m + 1) :=
  sync_score_lower

end MathlibEnv.V6R22.SyncScore
