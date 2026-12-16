/-
# MathlibEnv.V6R22.SyncTail

等待机**真实条件均值**的尾项：已定位读头 `g` 在 `m > R(q)`（`R(q)` 为最老保留位滞后）
之后不再等于真实条件均值，真实尾部由被丢弃旧块首坐标的「偶极」产生。

本文件机检：

* 标签平移对称（XOR 掩码 `80`）：保持首坐标同时翻转第二坐标，从而
  `∑_{c: labelFirst c = false} signCoord (decode c) 1 = 0`（1024 个标签上第二坐标符号和为零）；
* 尾部族：对任意普通空前缀态 `q = (a, emptyPrefix)`，若 `labelFirst (a 0) = true`，令
  `R = Rnorm a 0 := Lnorm a 0 16 + 14`（`255..271`），则
    `u (R + 14) q = syncPi q * (7/16)`，而 `g (R + 15) q = 0`，
  因为 `R+14` 的每个前驱 `p = (prevQueue a c, (14, halfWord W))` 都在 `R+14` 处已定位，
  其读头值对 `c` 的平均恰为 `(7/8) * (1/2) = 7/16`；
* 特例 `q0 = (fun _ => 2047, emptyPrefix)`（`R = 255`）：
  `u 269 q0 = syncPi q0 * (7/16) ≠ 0 = syncPi q0 * g 270 q0`，
  故 `syncLocMean` 的等式在 `m = 270` 处**失效**；
* `syncLam 270 > 0`，且 `202 + 17/1984 < ∑_{m=1}^{286} syncLam m`（286 项下界严格），
  进而对任意 `N ≥ 286` 也严格。

**未机检的解析部分**（见 `runs/R22/sync/tail/RESULT.md`，Python 精确有理数 + 小 analog 全状态 DP 验证）：
完整尾序列 `w`（`w(15)=1/2,w(16)=-1/2,w(k)=(w(k-15)+w(k-16))/2`）满足
`z_m(q) = g_m(q)`（`m ≤ R(q)`）、`z_m(q) = (7/8) w(m-R(q))`（`m > R(q)`），
故尾从 `m=270` 开始、无有限截断（`Mmax = ∞`）、`S(1)=∑w²=29/31`，
`M₁ = 202 + 17/1984 + (49/64)(29/31) = 201103/992 = 202 + 719/992`，
`Λ(302) = 25682713/4160749568 > 0`。这些（含 `m=302` 见证）尚未在 Lean 中形式化，
本文件只机检 `m=270` 族的非零尾见证与严格性。
-/
import Mathlib
import MathlibEnv.V6R22.Sync
import MathlibEnv.V6R22.SyncScore

namespace MathlibEnv.V6R22.SyncTail

open MathlibEnv.V6R22
open MathlibEnv.V6R22.Sync
open MathlibEnv.V6R22.SyncScore
open scoped BigOperators

set_option maxHeartbeats 800000
set_option maxRecDepth 20000

/-! ## 一、标签 XOR 平移与坐标对称 -/

/-- 标签按位异或平移 `a ⊕ m`。 -/
def xorLabel (a m : Fin 2048) : Fin 2048 :=
  ⟨a.val ^^^ m.val, Nat.xor_lt_two_pow (n := 11) a.isLt m.isLt⟩

lemma xorLabel_invol (a m : Fin 2048) : xorLabel (xorLabel a m) m = a := by
  apply Fin.ext
  simp only [xorLabel]
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- 标签 XOR 平移对应的等价（对合）。 -/
def xorLabelEquiv (m : Fin 2048) : Fin 2048 ≃ Fin 2048 where
  toFun a := xorLabel a m
  invFun a := xorLabel a m
  left_inv a := xorLabel_invol a m
  right_inv a := xorLabel_invol a m

lemma bitVal_xor (a b : Bool) : bitVal (xor a b) = bitVal a + bitVal b := by
  cases a <;> cases b <;> decide

lemma infoBit_xorLabel (a m : Fin 2048) (j : Fin 11) :
    infoBit (xorLabel a m) j = infoBit a j + infoBit m j := by
  unfold infoBit
  simp only [xorLabel]
  rw [Nat.testBit_xor]
  exact bitVal_xor _ _

lemma parityBit_xorLabel (a m : Fin 2048) (i : Fin 4) :
    parityBit (xorLabel a m) i = parityBit a i + parityBit m i := by
  unfold parityBit
  rw [Finset.sum_congr rfl (fun j _ => by rw [infoBit_xorLabel, add_mul]),
    Finset.sum_add_distrib]

lemma decodeBits_xorLabel (a m : Fin 2048) (c : Fin 15) :
    decodeBits (xorLabel a m) c = decodeBits a c + decodeBits m c := by
  have hc : c ∈ Finset.univ.image dataCoord ∪ Finset.univ.image parityCoord := by
    rw [data_union_parity]
    exact Finset.mem_univ c
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hc
  rcases hc with ⟨j, _, rfl⟩ | ⟨i, _, rfl⟩
  · simp only [decodeBits_data, infoBit_xorLabel]
  · simp only [decodeBits_parity, parityBit_xorLabel]

lemma decide_add_one_zmod2 (u v : ZMod 2) :
    decide (u + v = 1) = xor (decide (u = 1)) (decide (v = 1)) := by
  revert u v
  decide

lemma coord_decode_xorLabel (a m : Fin 2048) (c : Fin 15) :
    coord (decode (xorLabel a m)) c = xor (coord (decode a) c) (coord (decode m) c) := by
  change labelBit (xorLabel a m) c = xor (labelBit a c) (labelBit m c)
  rw [labelBit_eq, labelBit_eq, labelBit_eq, decodeBits_xorLabel]
  exact decide_add_one_zmod2 _ _

lemma labelFirst_xorLabel (a m : Fin 2048) :
    labelFirst (xorLabel a m) = xor (labelFirst a) (coord (decode m) (0 : Fin 15)) := by
  unfold labelFirst
  exact coord_decode_xorLabel a m 0

lemma signCoord_xorLabel (a m : Fin 2048) (c : Fin 15)
    (hc : coord (decode m) c = true) :
    signCoord (decode (xorLabel a m)) c = - signCoord (decode a) c := by
  unfold signCoord
  rw [coord_decode_xorLabel, hc]
  cases coord (decode a) c <;> norm_num

/-! 掩码 `80`：`labelBit 80 0 = false`, `labelBit 80 1 = true`（保持首坐标、翻转第二坐标）。 -/

lemma coord_decode_80_zero : coord (decode (80 : Fin 2048)) (0 : Fin 15) = false := by
  decide

lemma coord_decode_80_one : coord (decode (80 : Fin 2048)) (1 : Fin 15) = true := by
  decide

lemma labelFirst_xorLabel_80 (a : Fin 2048) :
    labelFirst (xorLabel a (80 : Fin 2048)) = labelFirst a := by
  rw [labelFirst_xorLabel, coord_decode_80_zero]
  cases labelFirst a <;> rfl

/-- 在 `labelFirst = false` 的 1024 个标签上，第二坐标符号和为零。 -/
lemma sum_sign_coord1_false :
    (∑ c : Fin 2048, if labelFirst c = false then
      signCoord (decode c) (1 : Fin 15) else 0) = 0 := by
  let e := xorLabelEquiv (80 : Fin 2048)
  let f : Fin 2048 → ℚ := fun c =>
    if labelFirst c = false then signCoord (decode c) (1 : Fin 15) else 0
  have hflip : ∀ c : Fin 2048, f (e c) = - f c := by
    intro c
    by_cases hc : labelFirst c = false
    · have hc' : labelFirst (e c) = false := by
        show labelFirst (xorLabel c (80 : Fin 2048)) = false
        rw [labelFirst_xorLabel_80, hc]
      simp only [f, hc, hc', if_true]
      exact signCoord_xorLabel c 80 1 coord_decode_80_one
    · have hcf : labelFirst c = true := by simpa using hc
      have hc' : labelFirst (e c) ≠ false := by
        show labelFirst (xorLabel c (80 : Fin 2048)) ≠ false
        rw [labelFirst_xorLabel_80, hcf]
        norm_num
      simp only [f, hc, hc', if_false]
      simp
  have h := Fintype.sum_equiv e f (fun c => - f c) (fun c => by
    have hc := hflip c
    linarith)
  rw [Finset.sum_neg_distrib] at h
  linarith

/-- 首坐标为 1 的标签有 1024 个。 -/
lemma sum_labelFirst_true :
    (∑ c : Fin 2048, if labelFirst c = true then (1 : ℚ) else 0) = 1024 := by
  have hcard : Fintype.card {a : Fin 2048 // labelFirst a = true} = 1024 := by
    rw [← card_waitLabel]
    refine Fintype.card_congr ?_
    refine { toFun := fun a => ⟨flipLabel a.1, ?_⟩
             invFun := fun a => ⟨flipLabel a.1, ?_⟩
             left_inv := fun a => Subtype.ext (flipLabel_invol a.1)
             right_inv := fun a => Subtype.ext (flipLabel_invol a.1) }
    · show labelFirst (flipLabel a.1) = false
      rw [labelFirst_flipLabel, a.2]
      rfl
    · show labelFirst (flipLabel a.1) = true
      rw [labelFirst_flipLabel, a.2]
      rfl
  have hsum : (∑ c : Fin 2048, if labelFirst c = true then (1 : ℚ) else 0)
      = ((Finset.univ.filter (fun c : Fin 2048 => labelFirst c = true)).card : ℚ) := by
    simpa using Finset.sum_boole (fun c : Fin 2048 => labelFirst c = true) Finset.univ
  have hfilt : (Finset.univ.filter (fun c : Fin 2048 => labelFirst c = true)).card
      = Fintype.card {a : Fin 2048 // labelFirst a = true} := by
    rw [Fintype.card_subtype]
  rw [hsum, hfilt, hcard]
  norm_num

/-! ## 二、派生延迟 `dc` 与 `∑ g` -/

/-- 标签 `c` 对应的延迟：`labelFirst c = true ↦ 0`，否则 `1`。 -/
def dc (c : Fin 2048) : ℕ := if labelFirst c = true then 0 else 1

lemma dc_le_one (c : Fin 2048) : dc c ≤ 1 := by
  unfold dc
  split_ifs <;> omega

/-- 以 `dc` 为值的 `Fin 15` 坐标。 -/
def finDc (c : Fin 2048) : Fin 15 :=
  ⟨dc c, by have := dc_le_one c; omega⟩

lemma signCoord_finDc (c : Fin 2048) :
    signCoord (decode c) (finDc c) =
      (if labelFirst c = true then (1 : ℚ) else signCoord (decode c) (1 : Fin 15)) := by
  by_cases hc : labelFirst c = true
  · have hdc : dc c = 0 := by unfold dc; rw [if_pos hc]
    have hfin : finDc c = (0 : Fin 15) := by
      apply Fin.ext
      simp [finDc, hdc]
    rw [hfin]
    have hc0 : coord (decode c) (0 : Fin 15) = true := hc
    simp only [hc, if_true]
    unfold signCoord
    simp [hc0]
  · have hdc : dc c = 1 := by unfold dc; rw [if_neg hc]
    have hfin : finDc c = (1 : Fin 15) := by
      apply Fin.ext
      simp [finDc, hdc]
    rw [hfin]
    simp [hc]

lemma sum_signCoord_finDc :
    (∑ c : Fin 2048, signCoord (decode c) (finDc c)) = 1024 := by
  rw [Finset.sum_congr rfl (fun c _ => signCoord_finDc c)]
  have hsplit : ∀ c : Fin 2048,
      (if labelFirst c = true then (1 : ℚ) else signCoord (decode c) (1 : Fin 15)) =
      (if labelFirst c = true then (1 : ℚ) else 0) +
      (if labelFirst c = false then signCoord (decode c) (1 : Fin 15) else 0) := by
    intro c
    by_cases h : labelFirst c = true
    · have h' : labelFirst c ≠ false := by simp [h]
      simp [h, h']
    · have h' : labelFirst c = false := by simpa using h
      simp [h, h']
  rw [Finset.sum_congr rfl (fun c _ => hsplit c), Finset.sum_add_distrib,
    sum_labelFirst_true, sum_sign_coord1_false, add_zero]

lemma sum_gc :
    (∑ c : Fin 2048, (7 : ℚ) / 8 * signCoord (decode c) (finDc c)) = 896 := by
  rw [← Finset.mul_sum, sum_signCoord_finDc]
  norm_num

/-! ## 三、普通空前缀态的尾族（`m = R+15` 的首个非零尾） -/

/-- 普通态 `(a, emptyPrefix)` 的最老保留位滞后 `R = Lnorm a 0 16 + 14`。 -/
def Rnorm (a : SyncQueue) : ℕ := Lnorm a 0 16 + 14

lemma Rnorm_zero_eq (a : SyncQueue) (ha : labelFirst (a 0) = true) :
    Rnorm a = 255 + cumDelayWait a 16 := by
  unfold Rnorm
  rw [Lnorm_zero_of_true ha]
  unfold Lwait
  omega

lemma delay_prevQueue_16 (a : SyncQueue) (c : Fin 2048) (b : Fin 17) (hb : b.val = 16) :
    delay (prevQueue a c) b = dc c := by
  unfold delay dc
  have hb16 : prevQueue a c b = c := by
    simp [prevQueue, show ¬ b.val < 16 by omega]
  rw [hb16]

lemma cumDelayNorm_prevQueue_16 (a : SyncQueue) (c : Fin 2048) :
    cumDelayNorm (prevQueue a c) (16 : Fin 17) = cumDelayWait a 16 + dc c := by
  change cumDelayNorm (prevQueue a c) (⟨15 + 1, by norm_num⟩ : Fin 17) = _
  rw [cumDelayNorm_succ (prevQueue a c) (n := 15) (by norm_num)]
  have h15 : (⟨15, by omega⟩ : Fin 17) = ⟨16 - 1, by norm_num⟩ := Fin.ext rfl
  rw [h15, cumDelayNorm_prevQueue a c (n := 16) (by norm_num) (by norm_num)]
  rw [delay_prevQueue_16 a c (⟨15 + 1, by norm_num⟩ : Fin 17) rfl]
  rfl

lemma Lnorm_prevQueue_16 (a : SyncQueue) (c : Fin 2048) (W : Word15) :
    Lnorm (prevQueue a c) (⟨(14 : Fin 15), halfWord W⟩ : SyncPrefix).1.val (16 : Fin 17)
      = 255 + cumDelayWait a 16 + dc c := by
  unfold Lnorm
  rw [cumDelayNorm_prevQueue_16]
  norm_num
  ring

/-- `R+14` 的所有前驱 `(prevQueue a c, (14, halfWord W))` 在 `R+14` 处已定位。 -/
lemma located_prevQueue (a : SyncQueue) (ha : labelFirst (a 0) = true)
    (c : Fin 2048) (W : Word15) :
    Located (Rnorm a + 14)
      (.inl (prevQueue a c, ⟨(14 : Fin 15), halfWord W⟩)) := by
  right
  refine ⟨16, ?_⟩
  rw [Lnorm_prevQueue_16 a c W, Rnorm_zero_eq a ha]
  have hdc := dc_le_one c
  constructor <;> omega

/-- 前驱在 `R+14` 处的读头值（只依赖 `c`）：`(7/8) * signCoord (decode c) (finDc c)`。 -/
lemma g_prevQueue (a : SyncQueue) (ha : labelFirst (a 0) = true)
    (c : Fin 2048) (W : Word15) :
    g (Rnorm a + 14) (.inl (prevQueue a c, ⟨(14 : Fin 15), halfWord W⟩)) =
      (7 : ℚ) / 8 * signCoord (decode c) (finDc c) := by
  have hR := Rnorm_zero_eq a ha
  have hdc := dc_le_one c
  have hlt : ¬ (Rnorm a + 14) ≤
      (⟨(14 : Fin 15), halfWord W⟩ : SyncPrefix).1.val := by
    show ¬ (Rnorm a + 14) ≤ (14 : Fin 15).val
    rw [hR]
    omega
  have hb : Lnorm (prevQueue a c)
        (⟨(14 : Fin 15), halfWord W⟩ : SyncPrefix).1.val (16 : Fin 17) ≤ Rnorm a + 14 ∧
      Rnorm a + 14 ≤ Lnorm (prevQueue a c)
        (⟨(14 : Fin 15), halfWord W⟩ : SyncPrefix).1.val (16 : Fin 17) + 14 := by
    rw [Lnorm_prevQueue_16 a c W, hR]
    constructor <;> omega
  rw [g_eq_block_norm (a := prevQueue a c) (j := (14 : Fin 15)) (w := halfWord W) hlt hb]
  have hcoord : (⟨14 - (Rnorm a + 14 -
      Lnorm (prevQueue a c) (⟨(14 : Fin 15), halfWord W⟩ : SyncPrefix).1.val (16 : Fin 17)),
      by omega⟩ : Fin 15) = finDc c := by
    apply Fin.ext
    simp only [Fin.val_mk, finDc]
    rw [Lnorm_prevQueue_16 a c W, hR]
    unfold dc
    split_ifs <;> omega
  rw [hcoord]
  have h16 : prevQueue a c (16 : Fin 17) = c := by simp [prevQueue]
  rw [h16]

/-- 尾族主引理：普通空前缀、首坐标 1 的态，在 `R+14` 处真实条件均值为 `7/16`。 -/
theorem tail_family (a : SyncQueue) (ha : labelFirst (a 0) = true) :
    u (Rnorm a + 14) (.inl (a, emptyPrefix)) =
      syncPi (.inl (a, emptyPrefix)) * (7 / 16) := by
  have hR := Rnorm_zero_eq a ha
  have hstep : u (Rnorm a + 14) = QAdvance syncStep0 syncStep1 (u (Rnorm a + 13)) := by
    rw [show Rnorm a + 14 = (Rnorm a + 13) + 1 by omega, u_succ]
  rw [hstep, QAdvance_unfold]
  change ((∑ p : QS, if syncStep p false = (.inl (a, emptyPrefix) : QS)
        then u (Rnorm a + 13) p else 0) +
      ∑ p : QS, if syncStep p true = (.inl (a, emptyPrefix) : QS)
        then u (Rnorm a + 13) p else 0) / 2 =
    syncPi (.inl (a, emptyPrefix)) * (7 / 16)
  rw [sum_preimage_normal_empty_add a ha (u (Rnorm a + 13))]
  set C : ℚ := 2 / (31 * 2048 ^ 17 * 2 ^ 14) with hC
  have hterm : ∀ (W : Word15) (c : Fin 2048),
      u (Rnorm a + 13) (.inl (prevQueue a c, ⟨(14 : Fin 15), halfWord W⟩)) =
        C * ((7 : ℚ) / 8 * signCoord (decode c) (finDc c)) := by
    intro W c
    have hsm := sync_loc_mean (Rnorm a + 14) (by omega)
      (.inl (prevQueue a c, ⟨(14 : Fin 15), halfWord W⟩)) (located_prevQueue a ha c W)
    rw [show Rnorm a + 14 - 1 = Rnorm a + 13 by omega] at hsm
    have hpi : syncPi (.inl (prevQueue a c, ⟨(14 : Fin 15), halfWord W⟩)) = C := by
      rw [hC]
      simp only [syncPi]
      norm_num
    rw [hsm, g_prevQueue a ha c W, hpi]
  have hinner : ∀ W : Word15,
      (∑ c : Fin 2048,
        u (Rnorm a + 13) (.inl (prevQueue a c, ⟨(14 : Fin 15), halfWord W⟩))) =
        C * 896 := by
    intro W
    rw [Finset.sum_congr rfl (fun c _ => hterm W c)]
    rw [← Finset.mul_sum, sum_gc]
  have hWcongr : (∑ W : Word15, if labelOf W = a 0 then
        ∑ c : Fin 2048,
          u (Rnorm a + 13) (.inl (prevQueue a c, ⟨(14 : Fin 15), halfWord W⟩)) else 0) =
      ∑ W : Word15, if labelOf W = a 0 then C * 896 else 0 := by
    refine Finset.sum_congr rfl (fun W _ => ?_)
    by_cases h : labelOf W = a 0
    · simp [h, hinner W]
    · simp [h]
  rw [hWcongr]
  have hWsum : (∑ W : Word15, if labelOf W = a 0 then C * 896 else 0) = C * 896 * 16 := by
    have hpt : ∀ W : Word15, (if labelOf W = a 0 then C * 896 else (0 : ℚ)) =
        (C * 896) * (if labelOf W = a 0 then (1 : ℚ) else 0) := by
      intro W
      by_cases h : labelOf W = a 0 <;> simp [h]
    rw [Finset.sum_congr rfl (fun W _ => hpt W), ← Finset.mul_sum, sum_fiber_one]
  rw [hWsum, hC]
  have hpi0 : syncPi (.inl (a, emptyPrefix)) = 2 / (31 * 2048 ^ 17) := by
    simp [syncPi, emptyPrefix]
  rw [hpi0]
  have h2 : (2 : ℚ) ^ 14 ≠ 0 := by positivity
  have h31 : (31 : ℚ) ≠ 0 := by norm_num
  have h2048 : (2048 : ℚ) ^ 17 ≠ 0 := by positivity
  field_simp
  ring

/-! ## 四、`m = 270` 的非零尾见证与严格性 -/

/-- 具体见证态：队首全 `2047`（全 1 码字标签，首坐标 1）、空前缀。 -/
def Q0 : SyncQueue := fun _ => (2047 : Fin 2048)

lemma labelFirst_2047 : labelFirst (2047 : Fin 2048) = true := by
  have h := labelFirst_allOnes
  rw [labelOf_allOnes] at h
  exact h

lemma labelFirst_Q0 : labelFirst (Q0 0) = true := labelFirst_2047

lemma Rnorm_Q0 : Rnorm Q0 = 255 := by
  have hR := Rnorm_zero_eq Q0 labelFirst_Q0
  rw [hR]
  have hcum : cumDelayWait Q0 16 = 0 := by
    unfold cumDelayWait
    apply Finset.sum_eq_zero
    intro i _
    have hd : delay Q0 i = 0 := by
      unfold delay
      show (if labelFirst (2047 : Fin 2048) then 0 else 1) = 0
      rw [labelFirst_2047]
      rfl
    simp [hd]
  rw [hcum]

/-- 普通空前缀态的任何已定位滞后不超过 `Rnorm a`。 -/
lemma located_empty_le (a : SyncQueue) {m : ℕ}
    (h : Located m (.inl (a, emptyPrefix))) : m ≤ Rnorm a := by
  rcases h with hpre | ⟨b, hb⟩
  · simp [emptyPrefix] at hpre
    omega
  · change Lnorm a 0 b ≤ m ∧ m ≤ Lnorm a 0 b + 14 at hb
    have hb16 : b.val ≤ 16 := by have := b.isLt; omega
    have hcum : cumDelayNorm a b ≤ cumDelayNorm a 16 :=
      cumDelayNorm_mono a (by simpa using hb16)
    have hL : Lnorm a 0 b ≤ Lnorm a 0 16 := by
      unfold Lnorm
      omega
    unfold Rnorm
    omega

/-- **非零尾见证（`m = 270`）**：`u 269 q0 = π(q0) * 7/16 ≠ π(q0) * g 270 q0 = 0`。 -/
theorem sync_tail_witness_270 :
    u 269 (.inl (Q0, emptyPrefix)) =
      syncPi (.inl (Q0, emptyPrefix)) * (7 / 16) ∧
    g 270 (.inl (Q0, emptyPrefix)) = 0 ∧
    u 269 (.inl (Q0, emptyPrefix)) ≠
      syncPi (.inl (Q0, emptyPrefix)) * g 270 (.inl (Q0, emptyPrefix)) := by
  have hu : u 269 (.inl (Q0, emptyPrefix)) =
      syncPi (.inl (Q0, emptyPrefix)) * (7 / 16) := by
    have h := tail_family Q0 labelFirst_Q0
    rw [Rnorm_Q0] at h
    exact h
  have hg : g 270 (.inl (Q0, emptyPrefix)) = 0 := by
    apply g_eq_zero_of_not_located
    intro hloc
    have hle : (270 : ℕ) ≤ Rnorm Q0 := located_empty_le Q0 hloc
    rw [Rnorm_Q0] at hle
    omega
  refine ⟨hu, hg, ?_⟩
  rw [hu, hg, mul_zero]
  exact mul_ne_zero (ne_of_gt (syncPi_pos _)) (by norm_num)

/-- `QS` 上的和按 `(SyncQueue × SyncPrefix) ⊕ SyncWait` 分解（避免构造 `QS` 的 `Finset.univ` 成员）。 -/
lemma sum_QS_decomp (f : QS → ℚ) :
    (∑ q : QS, f q) =
      (∑ a : SyncQueue, ∑ p : SyncPrefix, f (.inl (a, p))) +
        ∑ w : SyncWait, f (.inr w) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]

lemma syncPi_nonneg_q (q : QS) : 0 ≤ syncPi q := le_of_lt (syncPi_pos q)

/-- `Λ(270) > 0`（`syncLam 270 > 0`）。 -/
theorem syncLam_270_pos : 0 < syncLam 270 := by
  rw [syncLam_eq_sum_div 270 (by norm_num)]
  have hq0 : 0 < (u 269 (.inl (Q0, emptyPrefix) : QS)) ^ 2 /
      syncPi (.inl (Q0, emptyPrefix) : QS) := by
    have hu : u 269 (.inl (Q0, emptyPrefix) : QS) =
        syncPi (.inl (Q0, emptyPrefix) : QS) * (7 / 16) := (sync_tail_witness_270).1
    have hπ := syncPi_pos (.inl (Q0, emptyPrefix) : QS)
    rw [hu]
    apply div_pos (sq_pos_of_ne_zero _) hπ
    exact mul_ne_zero (ne_of_gt hπ) (by norm_num)
  have hnonneg : ∀ q : QS, 0 ≤ (u 269 q) ^ 2 / syncPi q := fun q =>
    div_nonneg (sq_nonneg _) (syncPi_nonneg_q q)
  rw [sum_QS_decomp (fun q => (u 269 q) ^ 2 / syncPi q)]
  have hinner : 0 < ∑ p : SyncPrefix,
      (u 269 (.inl (Q0, p))) ^ 2 / syncPi (.inl (Q0, p)) := by
    have hle := Finset.single_le_sum (s := Finset.univ)
      (f := fun p : SyncPrefix => (u 269 (.inl (Q0, p))) ^ 2 / syncPi (.inl (Q0, p)))
      (fun p _ => hnonneg (.inl (Q0, p))) (Finset.mem_univ emptyPrefix)
    exact lt_of_lt_of_le hq0 hle
  have hA : 0 < ∑ a : SyncQueue, ∑ p : SyncPrefix,
      (u 269 (.inl (a, p))) ^ 2 / syncPi (.inl (a, p)) := by
    have hle := Finset.single_le_sum (s := Finset.univ)
      (f := fun a : SyncQueue => ∑ p : SyncPrefix,
        (u 269 (.inl (a, p))) ^ 2 / syncPi (.inl (a, p)))
      (fun a _ => Finset.sum_nonneg (fun p _ => hnonneg (.inl (a, p))))
      (Finset.mem_univ Q0)
    exact lt_of_lt_of_le hinner hle
  have hB : 0 ≤ ∑ w : SyncWait, (u 269 (.inr w)) ^ 2 / syncPi (.inr w) :=
    Finset.sum_nonneg (fun w _ => hnonneg (.inr w))
  linarith

/-- `Λ(270)` 严格大于已定位读头平方和 `∑ π g_270²`。 -/
theorem syncLam_270_gt_located :
    (∑ q : QS, syncPi q * (g 270 q) ^ 2) < syncLam 270 := by
  rw [syncLam_eq_sum_div 270 (by norm_num)]
  let f : QS → ℚ := fun q => syncPi q * (g 270 q) ^ 2
  let h : QS → ℚ := fun q => (u 269 q) ^ 2 / syncPi q
  have hle : ∀ q : QS, f q ≤ h q := fun q => pointwise_ge 270 (by norm_num) q
  have hstrict : f (.inl (Q0, emptyPrefix) : QS) < h (.inl (Q0, emptyPrefix) : QS) := by
    have hg : g 270 (.inl (Q0, emptyPrefix) : QS) = 0 := (sync_tail_witness_270).2.1
    have hu : u 269 (.inl (Q0, emptyPrefix) : QS) =
        syncPi (.inl (Q0, emptyPrefix) : QS) * (7 / 16) := (sync_tail_witness_270).1
    have hπ := syncPi_pos (.inl (Q0, emptyPrefix) : QS)
    have hpos : 0 < (syncPi (.inl (Q0, emptyPrefix) : QS) * (7 / 16)) ^ 2 /
        syncPi (.inl (Q0, emptyPrefix) : QS) := by
      apply div_pos (sq_pos_of_ne_zero _) hπ
      exact mul_ne_zero (ne_of_gt hπ) (by norm_num)
    show syncPi (.inl (Q0, emptyPrefix) : QS) * (g 270 (.inl (Q0, emptyPrefix) : QS)) ^ 2 <
      (u 269 (.inl (Q0, emptyPrefix) : QS)) ^ 2 / syncPi (.inl (Q0, emptyPrefix) : QS)
    rw [hg, hu]
    simpa using hpos
  rw [sum_QS_decomp f, sum_QS_decomp h]
  have hA : (∑ a : SyncQueue, ∑ p : SyncPrefix, f (.inl (a, p))) <
      (∑ a : SyncQueue, ∑ p : SyncPrefix, h (.inl (a, p))) := by
    refine Finset.sum_lt_sum
      (fun a _ => Finset.sum_le_sum (fun p _ => hle (.inl (a, p)))) ?_
    refine ⟨Q0, Finset.mem_univ Q0, ?_⟩
    refine Finset.sum_lt_sum (fun p _ => hle (.inl (Q0, p))) ?_
    exact ⟨emptyPrefix, Finset.mem_univ emptyPrefix, hstrict⟩
  have hB : (∑ w : SyncWait, f (.inr w)) ≤ (∑ w : SyncWait, h (.inr w)) :=
    Finset.sum_le_sum (fun w _ => hle (.inr w))
  linarith

/-- 逐状态非零尾见证的存在形式：存在 `m, q` 使真实条件均值不等于 located 读头。 -/
theorem sync_tail_witness_exists :
    ∃ (m : ℕ) (q : QS), u (m - 1) q ≠ syncPi q * g m q := by
  refine ⟨270, (.inl (Q0, emptyPrefix) : QS), ?_⟩
  rw [show 270 - 1 = 269 by norm_num]
  exact (sync_tail_witness_270).2.2

/-- 存在严格大于 located-g 平方和的真实得分项（非零尾）。 -/
theorem sync_tail_exists_strict :
    ∃ m : ℕ, (∑ q : QS, syncPi q * (g m q) ^ 2) < syncLam m :=
  ⟨270, syncLam_270_gt_located⟩

/-- 存在正的真实得分项。 -/
theorem sync_tail_nonzero : ∃ m : ℕ, 0 < syncLam m :=
  ⟨270, syncLam_270_pos⟩

/-- **286 项下界严格**：`202 + 17/1984 < ∑_{m=1}^{286} syncLam m`。 -/
theorem sync_score_lower_strict :
    (202 : ℚ) + 17 / 1984 < ∑ m ∈ Finset.range 286, syncLam (m + 1) := by
  have hloc : (202 : ℚ) + 17 / 1984 =
      ∑ m ∈ Finset.range 286, ∑ q : QS, syncPi q * (g (m + 1) q) ^ 2 := by
    rw [← sum_weighted_sq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Finset.mul_sum]
  rw [hloc, show (∑ m ∈ Finset.range 286, syncLam (m + 1)) =
      ∑ m ∈ Finset.range 286, ∑ q : QS, (u m q) ^ 2 / syncPi q from by
        refine Finset.sum_congr rfl (fun m _ => ?_)
        exact syncLam_succ_eq_sum_div m]
  refine Finset.sum_lt_sum
    (fun m _ => Finset.sum_le_sum (fun q _ => pointwise_ge (m + 1) (by omega) q)) ?_
  refine ⟨269, Finset.mem_range.mpr (by norm_num), ?_⟩
  rw [← syncLam_succ_eq_sum_div 269]
  exact syncLam_270_gt_located

/-- 对任意 `N ≥ 286`，前 `N` 项真实得分和都严格大于 `202 + 17/1984`。 -/
theorem sync_score_lower_strict_all (N : ℕ) (hN : 286 ≤ N) :
    (202 : ℚ) + 17 / 1984 < ∑ m ∈ Finset.range N, syncLam (m + 1) := by
  have hsplit : ∑ m ∈ Finset.range N, syncLam (m + 1) =
      (∑ m ∈ Finset.range 286, syncLam (m + 1)) +
      ∑ m ∈ Finset.range (N - 286), syncLam (286 + m + 1) := by
    have h := Finset.sum_range_add (fun m => syncLam (m + 1)) 286 (N - 286)
    have hN' : 286 + (N - 286) = N := by omega
    rw [hN'] at h
    simpa [add_comm, add_left_comm, add_assoc] using h
  rw [hsplit]
  have hnonneg : 0 ≤ ∑ m ∈ Finset.range (N - 286), syncLam (286 + m + 1) := by
    refine Finset.sum_nonneg (fun m _ => ?_)
    rw [syncLam_succ_eq_sum_div (286 + m)]
    exact Finset.sum_nonneg (fun q _ =>
      div_nonneg (sq_nonneg _) (syncPi_nonneg_q q))
  linarith [sync_score_lower_strict]

end MathlibEnv.V6R22.SyncTail
