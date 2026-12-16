/-
# MathlibEnv.V6R22.SyncTail2

第三轮（Round 5）尾项加强：**`m = 301` 见证（`m > 286`）**。

`m = 301` 是 `> 286` 的最小非零真实尾滞后：`R_max = 286`，`k = m - R = 15`，
而 `w(15) = 1/2`（`m = 287..300` 对应 `k = 1..14`，`w = 0`）。
取具体状态
  `qT = (Qz, prefix (14,0))`,  `Qz := fun _ => 0`（标签 `0`：`labelFirst 0 = false`，延迟全 1），
则 `R(qT) = 14 + 255 + 17 = 286`，`g 301 qT = 0`，且

  `u 300 qT = syncPi qT * (7/16)  = syncPi qT * (7/8) * w(15)`。

证明只对这条具体前驱链做有限步计算（无需一般尾公式/gap-zero）：
1. 前缀链 14 步：`u 300 qT = (1/2)^14 * u 286 (Qz, emptyPrefix)`（`sum_preimage_normal_pos`）；
2. `(Qz, emptyPrefix)` 为首坐标 0 的空前缀态（B2）：`u 286 q0 = u 285 pW`，
   `pW = (.inr ⟨Qz, _⟩)`（`sum_preimage_normal_empty_false_b`）；
3. 等待态 `pW` 的 B2 封块前驱 `p16(W,c) = (prevQueue Qz c, (14, halfWord W))`：
   在 `m-1 = 285` 处**全部已定位**（`R(p16) = 285 + dc c`）；`g 285 p16 = (7/8)·signCoord (decode c) (finDc c)`，
   对 `c` 求和 = `(7/8)·1024 = 896`（`sum_gc`）；`W` 纤维 16 个（`sum_fiber_one`）；
   故 `u 285 pW = (1/2)·16·C14·896 = (7/16)·syncPi pW`；
4. 回代得 `u 300 qT = (7/16)·syncPi qT`，而 `g 301 qT = 0`（`Located ≤ 286`）。

由此机检：`u 300 qT ≠ syncPi qT * g 301 qT`、`syncLam 301 > 0`、
`∑πg_301² < syncLam 301`，以及 `∃ m > 286, 0 < syncLam m` 等。
（`m = 302` 见证仍更难：`k=16` 会落到 `R+1` 尾与保留区 gap，需 gap-zero/k=1 归纳；
本轮选择 `m=301`，已满足“`m>286` 的非零尾见证”。）
-/
import Mathlib
import MathlibEnv.V6R22.Sync
import MathlibEnv.V6R22.SyncScore
import MathlibEnv.V6R22.SyncTail

namespace MathlibEnv.V6R22.SyncTail2

open MathlibEnv.V6R22
open MathlibEnv.V6R22.Sync
open MathlibEnv.V6R22.SyncScore
open MathlibEnv.V6R22.SyncTail
open scoped BigOperators

set_option maxHeartbeats 800000
set_option maxRecDepth 20000

/-! ## 一、状态 `Qz`（全 0 标签）与前缀链 -/

/-- 队列每格标签为 `0`（`decode 0 = 0`，首坐标 0，延迟全 1）。 -/
def Qz : SyncQueue := fun _ => (0 : Fin 2048)

lemma labelFirst_zero : labelFirst (0 : Fin 2048) = false := by decide

lemma labelFirst_Qz (i : Fin 17) : labelFirst (Qz i) = false := labelFirst_zero

lemma labelFirst_Qz0 : labelFirst (Qz 0) = false := labelFirst_zero

lemma delay_Qz (i : Fin 17) : delay Qz i = 1 := by
  unfold delay
  rw [labelFirst_Qz]
  rfl

/-- 普通态：队首全 0，前缀 `(j, 0)`。 -/
def qP (j : ℕ) (hj : j < 15) : QS :=
  .inl (Qz, ⟨⟨j, hj⟩, ⟨0, by positivity⟩⟩)

/-- 目标态：`j = 14`、空前缀为 0，`R = 286`。 -/
def qT : QS := qP 14 (by norm_num)

/-- 等待态：队首全 0。 -/
def pW : SyncWait := ⟨Qz, labelFirst_Qz0⟩

lemma qP_zero : qP 0 (by norm_num) = (.inl (Qz, emptyPrefix) : QS) := by
  apply congrArg (fun p : SyncPrefix => (Sum.inl (Qz, p) : QS))
  apply prefix_eq_iff.mpr
  exact ⟨rfl, by simp [qP, emptyPrefix]⟩

/-- 普通正相位单步：`u (n+1) qP(j+1) = (1/2) u n qP j`（`j < 14`）。 -/
lemma u_prefix_step_Qz (j : ℕ) (hj : j < 14) (n : ℕ) :
    u (n + 1) (qP (j + 1) (by omega)) = (1 / 2 : ℚ) * u n (qP j (by omega)) := by
  have hstep : qP (j + 1) (by omega) =
      (.inl (Qz, ⟨⟨j + 1, by omega⟩, ⟨0, by positivity⟩⟩) : QS) := rfl
  have hstepn : qP j (by omega) =
      (.inl (Qz, ⟨⟨j, by omega⟩, ⟨0, by positivity⟩⟩) : QS) := rfl
  rw [hstep, u_succ, QAdvance_unfold]
  change ((∑ p : QS, if syncStep p false =
        (.inl (Qz, ⟨⟨j + 1, by omega⟩, ⟨0, by positivity⟩⟩) : QS) then u n p else 0) +
      ∑ p : QS, if syncStep p true =
        (.inl (Qz, ⟨⟨j + 1, by omega⟩, ⟨0, by positivity⟩⟩) : QS) then u n p else 0) / 2 =
    (1 / 2 : ℚ) * u n (qP j (by omega))
  have hjpos : 0 < (⟨j + 1, by omega⟩ : Fin 15).val := by
    simp only [Fin.val_mk]
    omega
  rw [sum_preimage_normal_pos (j := (⟨j + 1, by omega⟩ : Fin 15))
      (w := (⟨0, by positivity⟩ : Fin (2 ^ (j + 1)))) hjpos false (u n),
    sum_preimage_normal_pos (j := (⟨j + 1, by omega⟩ : Fin 15))
      (w := (⟨0, by positivity⟩ : Fin (2 ^ (j + 1)))) hjpos true (u n)]
  have hpred : predPrefix (⟨j + 1, by omega⟩ : Fin 15) (⟨0, by positivity⟩ : Fin (2 ^ (j + 1))) =
      (⟨⟨j, by omega⟩, ⟨0, by positivity⟩⟩ : SyncPrefix) := by
    apply prefix_eq_iff.mpr
    constructor
    · apply Fin.ext
      simp [predPrefix]
    · simp [predPrefix]
  simp only [Nat.zero_mod, bitNat_false, bitNat_true]
  rw [hpred, ← hstepn]
  simp
  ring

/-- 前缀链：`u (n+j) qP j = (1/2)^j u n qP 0`。 -/
lemma u_qP_chain (n : ℕ) : ∀ (j : ℕ) (hj : j < 15),
    u (n + j) (qP j hj) = (1 / 2 : ℚ) ^ j * u n (qP 0 (by norm_num)) := by
  intro j
  induction j with
  | zero =>
    intro hj
    simp
  | succ j ih =>
    intro hj
    have hj14 : j < 14 := by omega
    have hj15 : j < 15 := by omega
    have hstep := u_prefix_step_Qz j hj14 (n + j)
    rw [show n + (j + 1) = (n + j) + 1 by omega, hstep, ih hj15, pow_succ]
    ring

/-! ## 二、B2 步与等待态前驱 -/

/-- 首坐标 0 的空前缀态：`u (n+1) q0 = u n pW`。 -/
lemma u_q0_step (n : ℕ) :
    u (n + 1) (.inl (Qz, emptyPrefix)) = u n (.inr pW) := by
  rw [u_succ, QAdvance_unfold]
  change ((∑ p : QS, if syncStep p false = (.inl (Qz, emptyPrefix) : QS)
        then u n p else 0) +
      ∑ p : QS, if syncStep p true = (.inl (Qz, emptyPrefix) : QS)
        then u n p else 0) / 2 = u n (.inr pW)
  rw [sum_preimage_normal_empty_false_b Qz labelFirst_Qz0 false (u n),
    sum_preimage_normal_empty_false_b Qz labelFirst_Qz0 true (u n)]
  change (u n (.inr pW) + u n (.inr pW)) / 2 = u n (.inr pW)
  ring

/-- 等待态 `pW` 的单步展开（B2 封块前驱）。 -/
lemma u_pW_step (n : ℕ) :
    u (n + 1) (.inr pW) = (1 / 2 : ℚ) * ∑ W : Word15, if labelOf W = 0 then
      ∑ c : Fin 2048, u n (.inl (prevQueue Qz c, ⟨(14 : Fin 15), halfWord W⟩)) else 0 := by
  rw [u_succ, QAdvance_unfold]
  change ((∑ p : QS, if syncStep p false = (.inr pW) then u n p else 0) +
      ∑ p : QS, if syncStep p true = (.inr pW) then u n p else 0) / 2 = _
  rw [sum_preimage_wait_add pW (u n)]
  change (∑ W : Word15, if labelOf W = 0 then
      ∑ c : Fin 2048, u n (.inl (prevQueue Qz c, ⟨(14 : Fin 15), halfWord W⟩)) else 0) / 2 = _
  ring

/-! ## 三、B2 封块前驱在 `285` 处已定位 -/

lemma cumDelayWait_Qz (n : ℕ) (hn : n < 17) : cumDelayWait Qz ⟨n, hn⟩ = n := by
  induction n with
  | zero =>
    have h0 : (⟨0, hn⟩ : Fin 17) = (0 : Fin 17) := Fin.ext rfl
    rw [h0, cumDelayWait_zero]
  | succ k ih =>
    rw [cumDelayWait_succ Qz hn]
    have hk : k < 17 := by omega
    have hih : cumDelayWait Qz ⟨k, by omega⟩ = k := ih hk
    rw [show (⟨k, by omega⟩ : Fin 17) = ⟨k, hk⟩ from rfl, hih, delay_Qz]

lemma delay_prevQueue_Qz_lt (c : Fin 2048) (b : Fin 17) (hb : b.val < 16) :
    delay (prevQueue Qz c) b = 1 := by
  unfold delay
  rw [prevQueue_apply_lt Qz c b hb, labelFirst_Qz]
  rfl

lemma delay_prevQueue_Qz (c : Fin 2048) (b : Fin 17) (hb : b.val = 16) :
    delay (prevQueue Qz c) b = dc c := by
  unfold delay dc
  have hb' : ¬ b.val < 16 := by omega
  have h16 : prevQueue Qz c b = c := by simp [prevQueue, hb']
  rw [h16]

lemma cumDelayNorm_prevQueue_Qz (c : Fin 2048) :
    cumDelayNorm (prevQueue Qz c) (16 : Fin 17) = 16 + dc c := by
  change cumDelayNorm (prevQueue Qz c) (⟨15 + 1, by norm_num⟩ : Fin 17) = _
  rw [cumDelayNorm_succ (prevQueue Qz c) (n := 15) (by norm_num)]
  have h15 : (⟨15, by omega⟩ : Fin 17) = ⟨16 - 1, by norm_num⟩ := Fin.ext rfl
  rw [h15, cumDelayNorm_prevQueue Qz c (n := 16) (by norm_num) (by norm_num)]
  have hcw : cumDelayWait Qz (⟨16, by norm_num⟩ : Fin 17) = 16 := by
    simpa using cumDelayWait_Qz 16 (by norm_num)
  rw [hcw]
  have hd : delay (prevQueue Qz c) (⟨15 + 1, by norm_num⟩ : Fin 17) = dc c :=
    delay_prevQueue_Qz c _ rfl
  rw [hd]

lemma Lnorm_prevQueue_Qz_16 (c : Fin 2048) (W : Word15) :
    Lnorm (prevQueue Qz c) (⟨(14 : Fin 15), halfWord W⟩ : SyncPrefix).1.val (16 : Fin 17)
      = 271 + dc c := by
  unfold Lnorm
  rw [cumDelayNorm_prevQueue_Qz]
  norm_num
  ring

lemma located_p16 (c : Fin 2048) (W : Word15) :
    Located 285 (.inl (prevQueue Qz c, ⟨(14 : Fin 15), halfWord W⟩)) := by
  right
  refine ⟨16, ?_⟩
  rw [Lnorm_prevQueue_Qz_16 c W]
  have hdc := dc_le_one c
  constructor <;> omega

/-- `p16(W,c)` 在 `285` 处的读头值：`(7/8) * signCoord (decode c) (finDc c)`（与 `W` 无关）。 -/
lemma g_p16 (c : Fin 2048) (W : Word15) :
    g 285 (.inl (prevQueue Qz c, ⟨(14 : Fin 15), halfWord W⟩)) =
      (7 : ℚ) / 8 * signCoord (decode c) (finDc c) := by
  have hdc := dc_le_one c
  have hlt : ¬ (285 : ℕ) ≤
      (⟨(14 : Fin 15), halfWord W⟩ : SyncPrefix).1.val := by
    show ¬ (285 : ℕ) ≤ (14 : Fin 15).val
    have h14 : ((14 : Fin 15)).val = 14 := rfl
    omega
  have hb : Lnorm (prevQueue Qz c)
        (⟨(14 : Fin 15), halfWord W⟩ : SyncPrefix).1.val (16 : Fin 17) ≤ 285 ∧
      285 ≤ Lnorm (prevQueue Qz c)
        (⟨(14 : Fin 15), halfWord W⟩ : SyncPrefix).1.val (16 : Fin 17) + 14 := by
    rw [Lnorm_prevQueue_Qz_16 c W]
    constructor <;> omega
  rw [g_eq_block_norm (a := prevQueue Qz c) (j := (14 : Fin 15)) (w := halfWord W) hlt hb]
  have hcoord : (⟨14 - (285 - Lnorm (prevQueue Qz c)
      (⟨(14 : Fin 15), halfWord W⟩ : SyncPrefix).1.val (16 : Fin 17)), by omega⟩ : Fin 15) =
      finDc c := by
    apply Fin.ext
    simp only [Fin.val_mk, finDc]
    rw [Lnorm_prevQueue_Qz_16 c W]
    unfold dc
    split_ifs <;> omega
  rw [hcoord]
  have h16 : prevQueue Qz c (16 : Fin 17) = c := by simp [prevQueue]
  rw [h16]

/-- `p16(W,c)` 在 `284` 处的 `u` 值（`sync_loc_mean` 于 `285`）。 -/
lemma u284_p16 (c : Fin 2048) (W : Word15) :
    u 284 (.inl (prevQueue Qz c, ⟨(14 : Fin 15), halfWord W⟩)) =
      (2 / (31 * 2048 ^ 17 * 2 ^ 14)) *
        ((7 : ℚ) / 8 * signCoord (decode c) (finDc c)) := by
  have hsm := sync_loc_mean 285 (by norm_num)
    (.inl (prevQueue Qz c, ⟨(14 : Fin 15), halfWord W⟩)) (located_p16 c W)
  rw [show 285 - 1 = 284 by norm_num] at hsm
  rw [hsm, g_p16 c W]
  have hpi : syncPi (.inl (prevQueue Qz c, ⟨(14 : Fin 15), halfWord W⟩)) =
      2 / (31 * 2048 ^ 17 * 2 ^ 14) := by
    simp only [syncPi]
    norm_num
  rw [hpi]

/-! ## 四、`u 285 pW = (7/16) syncPi pW` 与 `m = 301` 主定理 -/

lemma u285_pW : u 285 (.inr pW) = syncPi (.inr pW) * (7 / 16) := by
  rw [show 285 = 284 + 1 by norm_num, u_pW_step 284]
  set C : ℚ := 2 / (31 * 2048 ^ 17 * 2 ^ 14) * 896 with hCdef
  have hinner : ∀ W : Word15,
      (∑ c : Fin 2048, u 284 (.inl (prevQueue Qz c, ⟨(14 : Fin 15), halfWord W⟩))) = C := by
    intro W
    rw [Finset.sum_congr rfl (fun c _ => u284_p16 c W)]
    rw [← Finset.mul_sum, sum_gc, hCdef]
  have hWcongr : (∑ W : Word15, if labelOf W = 0 then
        ∑ c : Fin 2048, u 284 (.inl (prevQueue Qz c, ⟨(14 : Fin 15), halfWord W⟩)) else 0) =
      ∑ W : Word15, if labelOf W = 0 then C else 0 := by
    refine Finset.sum_congr rfl (fun W _ => ?_)
    by_cases h : labelOf W = 0
    · simp [h, hinner W]
    · simp [h]
  rw [hWcongr]
  have hWsum : (∑ W : Word15, if labelOf W = 0 then C else (0 : ℚ)) = C * 16 := by
    have hpt : ∀ W : Word15, (if labelOf W = 0 then C else (0 : ℚ)) =
        C * (if labelOf W = 0 then (1 : ℚ) else 0) := by
      intro W
      by_cases h : labelOf W = 0 <;> simp [h]
    rw [Finset.sum_congr rfl (fun W _ => hpt W), ← Finset.mul_sum, sum_fiber_one]
  rw [hWsum, hCdef]
  have hpi : syncPi (.inr pW) = 2 / (31 * 2048 ^ 17) := rfl
  rw [hpi]
  have h2 : (2 : ℚ) ^ 14 ≠ 0 := by positivity
  have h31 : (31 : ℚ) ≠ 0 := by norm_num
  have h2048 : (2048 : ℚ) ^ 17 ≠ 0 := by positivity
  field_simp
  ring

/-- **`m = 301` 真实条件均值**：`u 300 qT = syncPi qT * (7/16)`。 -/
theorem u300_qT : u 300 qT = syncPi qT * (7 / 16) := by
  have hchain := u_qP_chain 286 14 (by norm_num)
  have h300 : u 300 (qP 14 (by norm_num)) = u (286 + 14) (qP 14 (by norm_num)) := by
    rw [show (286 : ℕ) + 14 = 300 by norm_num]
  have hq0 : qP 0 (by norm_num) = (.inl (Qz, emptyPrefix) : QS) := qP_zero
  have h286 : u 286 (.inl (Qz, emptyPrefix)) = u 285 (.inr pW) := by
    rw [show 286 = 285 + 1 by norm_num, u_q0_step 285]
  have hqT : qT = qP 14 (by norm_num) := rfl
  rw [hqT, h300, hchain, hq0, h286, u285_pW]
  have hqTeq : qP 14 (by norm_num) = qT := rfl
  have hpi : syncPi qT = 2 / (31 * 2048 ^ 17 * 2 ^ 14) := by
    simp [qT, qP, syncPi]
  have hpiW : syncPi (.inr pW) = 2 / (31 * 2048 ^ 17) := rfl
  rw [hqTeq, hpi, hpiW]
  ring_nf

lemma g301_qT : g 301 qT = 0 := by
  apply g_eq_zero_of_not_located
  intro hloc
  rcases hloc with hpre | ⟨b, hb⟩
  · simp [qT, qP] at hpre
  · change Lnorm Qz ((⟨14, by norm_num⟩ : Fin 15)).val b ≤ 301 ∧
      301 ≤ Lnorm Qz ((⟨14, by norm_num⟩ : Fin 15)).val b + 14 at hb
    have hle := Lnorm_le Qz (⟨14, by norm_num⟩ : Fin 15) b
    omega

/-- **`m = 301` 非零尾见证（`m > 286`）**：
`u 300 qT = π(qT)·7/16`，`g 301 qT = 0`，故 `u 300 qT ≠ π(qT)·g 301 qT`。 -/
theorem sync_tail_witness_301 :
    u 300 qT = syncPi qT * (7 / 16) ∧
    g 301 qT = 0 ∧
    u 300 qT ≠ syncPi qT * g 301 qT := by
  refine ⟨u300_qT, g301_qT, ?_⟩
  rw [u300_qT, g301_qT, mul_zero]
  exact mul_ne_zero (ne_of_gt (syncPi_pos _)) (by norm_num)

/-- `qT` 的前缀分量 `(14, 0)`。 -/
def pT : SyncPrefix := ⟨⟨14, by norm_num⟩, ⟨0, by positivity⟩⟩

lemma qT_eq : qT = (.inl (Qz, pT) : QS) := rfl

/-- `Λ(301) > 0`（`syncLam 301 > 0`）。 -/
theorem syncLam_301_pos : 0 < syncLam 301 := by
  rw [syncLam_eq_sum_div 301 (by norm_num)]
  have hq : 0 < (u 300 qT) ^ 2 / syncPi qT := by
    have hu := u300_qT
    have hπ := syncPi_pos qT
    rw [hu]
    apply div_pos (sq_pos_of_ne_zero _) hπ
    exact mul_ne_zero (ne_of_gt hπ) (by norm_num)
  have hnonneg : ∀ q : QS, 0 ≤ (u 300 q) ^ 2 / syncPi q := fun q =>
    div_nonneg (sq_nonneg _) (syncPi_nonneg_q q)
  rw [sum_QS_decomp (fun q => (u 300 q) ^ 2 / syncPi q)]
  have hinner : 0 < ∑ p : SyncPrefix,
      (u 300 (.inl (Qz, p))) ^ 2 / syncPi (.inl (Qz, p)) := by
    have hle := Finset.single_le_sum (s := Finset.univ)
      (f := fun p : SyncPrefix => (u 300 (.inl (Qz, p))) ^ 2 / syncPi (.inl (Qz, p)))
      (fun p _ => hnonneg (.inl (Qz, p))) (Finset.mem_univ pT)
    rw [qT_eq] at hq
    exact lt_of_lt_of_le hq hle
  have hA : 0 < ∑ a : SyncQueue, ∑ p : SyncPrefix,
      (u 300 (.inl (a, p))) ^ 2 / syncPi (.inl (a, p)) := by
    have hle := Finset.single_le_sum (s := Finset.univ)
      (f := fun a : SyncQueue => ∑ p : SyncPrefix,
        (u 300 (.inl (a, p))) ^ 2 / syncPi (.inl (a, p)))
      (fun a _ => Finset.sum_nonneg (fun p _ => hnonneg (.inl (a, p))))
      (Finset.mem_univ Qz)
    exact lt_of_lt_of_le hinner hle
  have hB : 0 ≤ ∑ w : SyncWait, (u 300 (.inr w)) ^ 2 / syncPi (.inr w) :=
    Finset.sum_nonneg (fun w _ => hnonneg (.inr w))
  linarith

/-- `Λ(301)` 严格大于 located-g 平方和 `∑ π g_301²`。 -/
theorem syncLam_301_gt_located :
    (∑ q : QS, syncPi q * (g 301 q) ^ 2) < syncLam 301 := by
  rw [syncLam_eq_sum_div 301 (by norm_num)]
  let f : QS → ℚ := fun q => syncPi q * (g 301 q) ^ 2
  let h : QS → ℚ := fun q => (u 300 q) ^ 2 / syncPi q
  have hle : ∀ q : QS, f q ≤ h q := fun q => pointwise_ge 301 (by norm_num) q
  have hstrict : f (.inl (Qz, pT) : QS) < h (.inl (Qz, pT) : QS) := by
    have hg : g 301 (.inl (Qz, pT) : QS) = 0 := by
      have hq : (.inl (Qz, pT) : QS) = qT := rfl
      rw [hq]; exact g301_qT
    have hu : u 300 (.inl (Qz, pT) : QS) = syncPi (.inl (Qz, pT) : QS) * (7 / 16) := by
      have hq : (.inl (Qz, pT) : QS) = qT := rfl
      rw [hq]; exact u300_qT
    have hπ := syncPi_pos (.inl (Qz, pT) : QS)
    have hpos : 0 < (syncPi (.inl (Qz, pT) : QS) * (7 / 16)) ^ 2 /
        syncPi (.inl (Qz, pT) : QS) := by
      apply div_pos (sq_pos_of_ne_zero _) hπ
      exact mul_ne_zero (ne_of_gt hπ) (by norm_num)
    show syncPi (.inl (Qz, pT) : QS) * (g 301 (.inl (Qz, pT) : QS)) ^ 2 <
      (u 300 (.inl (Qz, pT) : QS)) ^ 2 / syncPi (.inl (Qz, pT) : QS)
    rw [hg, hu]
    simpa using hpos
  rw [sum_QS_decomp f, sum_QS_decomp h]
  have hA : (∑ a : SyncQueue, ∑ p : SyncPrefix, f (.inl (a, p))) <
      (∑ a : SyncQueue, ∑ p : SyncPrefix, h (.inl (a, p))) := by
    refine Finset.sum_lt_sum
      (fun a _ => Finset.sum_le_sum (fun p _ => hle (.inl (a, p)))) ?_
    refine ⟨Qz, Finset.mem_univ Qz, ?_⟩
    refine Finset.sum_lt_sum (fun p _ => hle (.inl (Qz, p))) ?_
    exact ⟨pT, Finset.mem_univ pT, hstrict⟩
  have hB : (∑ w : SyncWait, f (.inr w)) ≤ (∑ w : SyncWait, h (.inr w)) :=
    Finset.sum_le_sum (fun w _ => hle (.inr w))
  linarith

/-- 存在 `m > 286` 的非零真实尾项：`syncLam 301 > 0`。 -/
theorem sync_tail_exists_gt_286 :
    ∃ m : ℕ, 286 < m ∧ 0 < syncLam m :=
  ⟨301, by norm_num, syncLam_301_pos⟩

/-- 存在 `m > 286` 使真实得分项严格大于 located-g 平方和。 -/
theorem sync_tail_strict_gt_286 :
    ∃ m : ℕ, 286 < m ∧ (∑ q : QS, syncPi q * (g m q) ^ 2) < syncLam m :=
  ⟨301, by norm_num, syncLam_301_gt_located⟩

/-- 存在 `m > 286` 及具体 `q`：真实条件均值不等于 located 读头。 -/
theorem sync_tail_witness_gt_286 :
    ∃ (m : ℕ) (q : QS), 286 < m ∧ u (m - 1) q ≠ syncPi q * g m q :=
  ⟨301, qT, by norm_num, (sync_tail_witness_301).2.2⟩

end MathlibEnv.V6R22.SyncTail2
