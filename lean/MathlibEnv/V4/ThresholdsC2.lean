/-
# MathlibEnv.V4.ThresholdsC2

V4 C2（`plan_v4/11` §5 C2；策略见 `plan_v4/recon/STRATEGY_BRIEFS.md` §G 与
`plan_v4/13_v4_proof_hints_and_slim_deps.md` §三.4）：

族 `f_{m,k} = sgn (∑_{i=1}^{2m} X_i + ∏_{j=1}^{k} Z_j)`（`m ≥ 1`，`k ≥ 2`，独立等频符号）。
四个门槛 `(r_sig, r_cls, r_rec, r_prob) = (1, k, k+m, k+2m)`。

## 对象与记号

坐标总数 `N = m + m + k`（即 `2m + k`）。前 `m+m` 个坐标是 X 票，其位置由
`xcoord : Fin (m+m) → Fin (m+m+k)` 给出；后 `k` 个坐标是 Z 坐标，位置由
`zcoord : Fin k → Fin (m+m+k)` 给出。分数 `mkScore y = sumX y + prodZ y` 是整数，
且恒为奇数，故永不为 `0`（`mkScore_ne_zero`）。标签 `fmk y = sgn (mkScore y) ∈ {1,-1}`。

## 本文件交付（按优先级）

* (1) `c2_signal_one`：最小有信息量窗口大小为 `1`（`SignalAtMostC2 1 ∧ ¬ SignalAtMostC2 0`）。
  辅助：`xcoord_informative`、`zcoord_informative`。
* (2) `c2_threshold_degree`：`r_cls = k`。上界 `c2_threshold_degree_upper`（显式
  `k` 次分数 `∑ X_i + ∏ Z_j` 在低次子空间 `lowDeg (m+m+k) k` 内严格符号分离），下界
  `c2_threshold_degree_lower`（固定 X 票打平后归约到 `Track3_Fourier.minsky_papert`；
  关键胶水引理 `slice_mem_lowDeg`「固定部分变量不增加实多项式（Walsh）次数」，
  由 `chi_slice` + `card_zSupp_le` 给出）。
* (3) `c2_recon_iff_cert`：逐窗重构的充要判据；`c2_recon_excl_cert`：其否定
  （存在 `≤ r` 窗口整体排除 `x`）形式，直接展开 `Track5b.LocReconSet`。
* (4) `c2_recon_order`：`r_rec = k+m`。充分方向 `c2_recon_order_suffices`
  （`ReconstructsC2 (k+m) W₊ ∧ ReconstructsC2 (k+m) W₋`，经强制窗口
  `exists_force_neg`/`exists_force_pos`：非打平点用 `m+1` 张同向票，打平点用
  全部 `Z` 加 `m` 张同向票）；极小性 `c2_recon_order_fails`
  （打平点 `mkComb aTie zPlus` 在 `k+m-1` 阶仍属于负类的逐窗闭包，
  见 `tie_recon_neg`）。
* (5) `c2_full_degree_logit`：`r_prob = k+2m`。
  (a) `exact_logit_form`：sigmoid 单射性 ⇒ 精确 logit 为 `ln((1-η)/η) · f`；
  (b) `fhat_fmk_full`：全阶 Walsh 系数 `(-1)^m C(2m,m)/2^{2m}`（非零，
  `fhat_fmk_full_ne_zero`），关键计算 `sum_full_walsh` / `sum_tie_prod` /
  `sum_z_P_mul_sgn`；
  (c) `c2_full_degree_logit` 的第三分量：`≤ k+2m-1` 次多项式不可能是精确 logit
  （`fhat_univ_eq_zero_of_lowDeg` 与全阶系数非零矛盾）。

## PARTIAL（未完成项，诚实记录）

* (6) `c2_tie_loss`（无噪、等频、`1 ≤ r < k` 时最优平均对数损失下确界
  `= C(2m,m)/2^{2m}` bit；`r ≥ k` 时为 `0`）**未形式化**：本文件没有引入
  决策/损失泛函（窗口策略、对数损失、下确界）的定义与对偶下界，故不陈述该定理。
  已就绪的可复用部件：平局计数 `sum_tie_prod`、内层和 `sum_z_P_mul_sgn`、
  平局切片标签 `fmk_aTie_comb`、逐窗重构判据 `c2_recon_iff_cert`。
  剩余缺口：① 定义「按 `≤ r` 窗口取值的预测器」及平均对数损失；② 上界策略
  （`ΣX` 放大 / 平局时均匀预测）；③ 下界（对偶或"逐个固定平局画面 + 低阶与奇偶正交"）。
* (7) C3（四灯对称平均导致的二、三阶损失平台）**未形式化**：属于 C1 家族的
  数值/凸性分析，本文件不涉及；亦未给出 `c2` 家族的对称化约化。

## 备注

`lowDeg n d` 是 `Track3_Fourier` 中「Walsh 次数 ≤ d 的实多项式」子空间
（次数 ≤ d 的特征张成），因此 (2) 的上下界就是「多重线性实多项式次数」意义下的门槛。

所有陈述为完整量词；不使用 `sorry / admit / axiom / native_decide / unsafe /
implemented_by / extern`。
-/
import Mathlib
import MathlibEnv.V4.Core
import MathlibEnv.Track3_Fourier
import MathlibEnv.Track5b_BellMoore

open Finset
open scoped BigOperators

namespace MathlibEnv.V4

/-! ## 1. 坐标、分数与标签 -/

/-- 第 `i` 张 X 票在联合坐标中的位置（前 `m + m` 个坐标）。 -/
def xcoord (m k : ℕ) (i : Fin (m + m)) : Fin (m + m + k) := Fin.castAdd k i

/-- 第 `j` 个 Z 坐标在联合坐标中的位置（后 `k` 个坐标）。 -/
def zcoord (m k : ℕ) (j : Fin k) : Fin (m + m + k) := Fin.natAdd (m + m) j

/-- 由 X 赋值与 Z 赋值拼成联合赋值。 -/
def mkComb (m k : ℕ) (a : Cube (m + m)) (z : Cube k) : Cube (m + m + k) :=
  Fin.append a z

@[simp] theorem mkComb_xcoord (m k : ℕ) (a : Cube (m + m)) (z : Cube k) (i : Fin (m + m)) :
    mkComb m k a z (xcoord m k i) = a i := by
  simp [mkComb, xcoord]

@[simp] theorem mkComb_zcoord (m k : ℕ) (a : Cube (m + m)) (z : Cube k) (j : Fin k) :
    mkComb m k a z (zcoord m k j) = z j := by
  simp [mkComb, zcoord]

theorem zcoord_injective (m k : ℕ) : Function.Injective (zcoord m k) := by
  intro a b h
  exact (Fin.natAddEmb (m + m)).injective h

theorem xcoord_injective (m k : ℕ) : Function.Injective (xcoord m k) := by
  intro a b h
  exact (Fin.castAddEmb k).injective h

/-- X 票之和（整数）。 -/
def sumX (m k : ℕ) (y : Cube (m + m + k)) : ℤ :=
  ∑ i : Fin (m + m), signBit (y (xcoord m k i))

/-- Z 的乘积（整数，`P = ∏ Z_j`）。 -/
def prodZ (m k : ℕ) (y : Cube (m + m + k)) : ℤ :=
  ∏ j : Fin k, signBit (y (zcoord m k j))

/-- 分数 `∑ X_i + P`（整数，恒为奇数）。 -/
def mkScore (m k : ℕ) (y : Cube (m + m + k)) : ℤ := sumX m k y + prodZ m k y

/-- 干净标签 `fmk = sgn (mkScore) ∈ {1,-1}`。 -/
def fmk (m k : ℕ) (y : Cube (m + m + k)) : ℤ := sgn (mkScore m k y)

@[simp] theorem sumX_comb (m k : ℕ) (a : Cube (m + m)) (z : Cube k) :
    sumX m k (mkComb m k a z) = ∑ i : Fin (m + m), signBit (a i) := by
  simp [sumX]

@[simp] theorem prodZ_comb (m k : ℕ) (a : Cube (m + m)) (z : Cube k) :
    prodZ m k (mkComb m k a z) = ∏ j : Fin k, signBit (z j) := by
  simp [prodZ]

/-- `signBit b = 1 - 2 * (if b then 1 else 0)`（用于奇偶性）。 -/
theorem signBit_eq_one_sub (b : Bool) : signBit b = 1 - 2 * (if b then (1 : ℤ) else 0) := by
  cases b <;> norm_num [signBit]

/-- X 票之和恒为偶数。 -/
theorem sumX_even (m k : ℕ) (y : Cube (m + m + k)) : Even (sumX m k y) := by
  have h : sumX m k y =
      2 * (m : ℤ) - 2 * (∑ i : Fin (m + m), if y (xcoord m k i) then (1 : ℤ) else 0) := by
    unfold sumX
    rw [Finset.sum_congr rfl (fun i _ => signBit_eq_one_sub (y (xcoord m k i)))]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  exact ⟨(m : ℤ) - ∑ i : Fin (m + m), if y (xcoord m k i) then (1 : ℤ) else 0, by rw [h]; ring⟩

/-- `P` 的平方为 `1`。 -/
theorem prodZ_sq (m k : ℕ) (y : Cube (m + m + k)) :
    prodZ m k y * prodZ m k y = 1 := by
  rw [prodZ, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun j _ => signBit_mul_self (y (zcoord m k j)))

/-- `P = ±1`。 -/
theorem prodZ_eq_one_or_neg_one (m k : ℕ) (y : Cube (m + m + k)) :
    prodZ m k y = 1 ∨ prodZ m k y = -1 :=
  mul_self_eq_one_iff.mp (prodZ_sq m k y)

theorem prodZ_ne_zero (m k : ℕ) (y : Cube (m + m + k)) : prodZ m k y ≠ 0 := by
  rcases prodZ_eq_one_or_neg_one m k y with h | h <;> rw [h] <;> norm_num

theorem prodZ_le_one (m k : ℕ) (y : Cube (m + m + k)) : prodZ m k y ≤ 1 := by
  rcases prodZ_eq_one_or_neg_one m k y with h | h <;> rw [h] <;> norm_num

theorem neg_one_le_prodZ (m k : ℕ) (y : Cube (m + m + k)) : -1 ≤ prodZ m k y := by
  rcases prodZ_eq_one_or_neg_one m k y with h | h <;> rw [h] <;> norm_num

/-- 分数恒为奇数，因此永不为 `0`。 -/
theorem mkScore_ne_zero (m k : ℕ) (y : Cube (m + m + k)) : mkScore m k y ≠ 0 := by
  intro h0
  have hcast : ((mkScore m k y : ℤ) : ZMod 2) = 1 := by
    have hx : ∀ i : Fin (m + m), ((signBit (y (xcoord m k i)) : ℤ) : ZMod 2) = 1 := by
      intro i
      rcases signBit_eq_one_or_neg_one (y (xcoord m k i)) with h | h <;>
        rw [h] <;> decide
    have hz : ∀ j : Fin k, ((signBit (y (zcoord m k j)) : ℤ) : ZMod 2) = 1 := by
      intro j
      rcases signBit_eq_one_or_neg_one (y (zcoord m k j)) with h | h <;>
        rw [h] <;> decide
    unfold mkScore sumX prodZ
    push_cast
    rw [Finset.sum_congr rfl (fun i _ => hx i), Finset.prod_congr rfl (fun j _ => hz j)]
    rw [Finset.sum_const, Finset.prod_const, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, mul_one, one_pow]
    have h2 : ((m + m : ℕ) : ZMod 2) = 0 := by
      have h2z : (2 : ZMod 2) = 0 := by decide
      rw [Nat.cast_add, ← two_mul, h2z, zero_mul]
    rw [h2, zero_add]
  have hzero : ((mkScore m k y : ℤ) : ZMod 2) = 0 := by rw [h0]; simp
  rw [hzero] at hcast
  exact zero_ne_one hcast

/-- `sgn z ∈ {1,-1}`（`z ≠ 0`）。 -/
theorem sgn_eq_one_or_neg_one_c2 {z : ℤ} (hz : z ≠ 0) : sgn z = 1 ∨ sgn z = -1 := by
  unfold sgn
  rcases lt_trichotomy z 0 with h | h | h
  · right; rw [if_neg (by omega), if_pos h]
  · exact absurd h hz
  · left; rw [if_pos h]

theorem fmk_eq_one_or_neg_one (m k : ℕ) (y : Cube (m + m + k)) :
    fmk m k y = 1 ∨ fmk m k y = -1 :=
  sgn_eq_one_or_neg_one_c2 (mkScore_ne_zero m k y)

/-- `sgn z * z = |z|`。 -/
theorem sgn_mul_self_eq_abs (z : ℤ) : sgn z * z = |z| := by
  unfold sgn
  rcases lt_trichotomy z 0 with h | h | h
  · rw [if_neg (by omega), if_pos h, abs_of_neg h]; ring
  · subst h; simp
  · rw [if_pos h, abs_of_pos h]; ring

/-- 标签与分数严格同号：`fmk y * mkScore y = |mkScore y| > 0`。 -/
theorem fmk_mul_score_pos (m k : ℕ) (y : Cube (m + m + k)) :
    (0 : ℝ) < (fmk m k y : ℝ) * (mkScore m k y : ℝ) := by
  have hz := mkScore_ne_zero m k y
  have h1 : (0 : ℤ) < |mkScore m k y| := abs_pos.mpr hz
  have h2 : fmk m k y * mkScore m k y = |mkScore m k y| := sgn_mul_self_eq_abs _
  have h3 : (fmk m k y : ℝ) * (mkScore m k y : ℝ)
      = ((fmk m k y * mkScore m k y : ℤ) : ℝ) := by
    push_cast; ring
  rw [h3, h2]
  exact_mod_cast h1

/-! ## 2. 打平赋值与两个 `P` 取值 -/

/-- 打平赋值：前 `m` 张 X 票取符号 `+1`，后 `m` 张取 `-1`，X 票之和为 `0`。 -/
def aTie (m : ℕ) : Cube (m + m) := fun i => decide (m ≤ (i : ℕ))

theorem aTie_castAdd (m : ℕ) (i : Fin m) : aTie m (Fin.castAdd m i) = false := by
  have h1 : ((Fin.castAdd m i : Fin (m + m)) : ℕ) = (i : ℕ) := rfl
  have h2 : ¬ m ≤ (i : ℕ) := by have := i.isLt; omega
  simp [aTie, h1, h2]

theorem aTie_natAdd (m : ℕ) (i : Fin m) : aTie m (Fin.natAdd m i) = true := by
  have h1 : ((Fin.natAdd m i : Fin (m + m)) : ℕ) = m + (i : ℕ) := rfl
  have h2 : m ≤ m + (i : ℕ) := Nat.le_add_right m _
  simp [aTie, h1, h2]

/-- 全 `+1` 的 Z 赋值（`P = 1`）。 -/
def zPlus (k : ℕ) : Cube k := fun _ => false

/-- 把第 `j` 个 Z 坐标翻号（于是 `P` 取反）。 -/
def zFlip (k : ℕ) (j : Fin k) : Cube k := flipAt j (zPlus k)

@[simp] theorem sumX_aTie_comb (m k : ℕ) (z : Cube k) : sumX m k (mkComb m k (aTie m) z) = 0 := by
  have hsplit := Fin.sum_univ_add
    (f := fun i : Fin (m + m) => signBit (aTie m i))
  have h1 : sumX m k (mkComb m k (aTie m) z)
      = ∑ i : Fin m, signBit (aTie m (Fin.castAdd m i))
        + ∑ i : Fin m, signBit (aTie m (Fin.natAdd m i)) := by
    rw [sumX]
    simp only [mkComb_xcoord]
    exact hsplit
  rw [h1]
  have h2 : ∀ i : Fin m, signBit (aTie m (Fin.castAdd m i)) = 1 := by
    intro i; rw [aTie_castAdd]; rfl
  have h3 : ∀ i : Fin m, signBit (aTie m (Fin.natAdd m i)) = -1 := by
    intro i; rw [aTie_natAdd]; rfl
  rw [Finset.sum_congr rfl (fun i _ => h2 i), Finset.sum_congr rfl (fun i _ => h3 i)]
  rw [Finset.sum_const, Finset.sum_const]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem prodZ_comb_zPlus (m k : ℕ) (a : Cube (m + m)) :
    prodZ m k (mkComb m k a (zPlus k)) = 1 := by
  rw [prodZ_comb]
  simp [zPlus]

theorem prodZ_comb_zFlip (m k : ℕ) (a : Cube (m + m)) (j : Fin k) :
    prodZ m k (mkComb m k a (zFlip k j)) = -1 := by
  rw [prodZ_comb]
  have h1 : ∀ i : Fin k, signBit (zFlip k j i) = (if i = j then (-1 : ℤ) else 1) := by
    intro i
    by_cases h : i = j
    · subst h; simp [zFlip, flipAt, zPlus, signBit]
    · simp [zFlip, flipAt, zPlus, h, signBit]
  rw [Finset.prod_congr rfl (fun i _ => h1 i)]
  rw [← Finset.mul_prod_erase (f := fun i : Fin k => (if i = j then (-1 : ℤ) else 1))
    (s := Finset.univ) (a := j) (Finset.mem_univ j)]
  simp

/-- 在打平赋值与 `P = 1` 处，标签为 `1`；在打平赋值与 `P = -1` 处，标签为 `-1`。 -/
theorem fmk_aTie_zPlus (m k : ℕ) : fmk m k (mkComb m k (aTie m) (zPlus k)) = 1 := by
  unfold fmk mkScore
  rw [sumX_aTie_comb, prodZ_comb_zPlus]
  simp [sgn]

theorem fmk_aTie_zFlip (m k : ℕ) (j : Fin k) :
    fmk m k (mkComb m k (aTie m) (zFlip k j)) = -1 := by
  unfold fmk mkScore
  rw [sumX_aTie_comb, prodZ_comb_zFlip]
  simp [sgn]

/-! ## 3. (1) 察觉门槛 `r_sig = 1` -/

/-- 窗口 `J` 有信息量：存在两个仅在 `J` 上一致的点，其干净标签不同。 -/
abbrev informativeC2 (m k : ℕ) (J : Finset (Fin (m + m + k))) : Prop :=
  ∃ x x' : Cube (m + m + k), (∀ i ∈ J, x i = x' i) ∧ fmk m k x ≠ fmk m k x'

/-- 存在大小不超过 `r` 的有信息量非空窗口。 -/
def SignalAtMostC2 (m k r : ℕ) : Prop :=
  ∃ J : Finset (Fin (m + m + k)), J.Nonempty ∧ J.card ≤ r ∧ informativeC2 m k J

/-- 每张 X 票的单点窗口都有信息量：保持该坐标不变、只翻 Z 使 `P = ±1`。 -/
theorem xcoord_informative (m k : ℕ) (hk : 0 < k) (i : Fin (m + m)) :
    informativeC2 m k {xcoord m k i} := by
  refine ⟨mkComb m k (aTie m) (zPlus k), mkComb m k (aTie m) (zFlip k ⟨0, hk⟩), ?_, ?_⟩
  · intro c hc
    rw [Finset.mem_singleton] at hc
    subst hc
    simp
  · rw [fmk_aTie_zPlus, fmk_aTie_zFlip]
    norm_num

/-- 每个 Z 坐标的单点窗口都有信息量：保持该 Z 坐标不变、翻另一个 Z 使 `P = -1`
（需要 `k ≥ 2`）。 -/
theorem zcoord_informative (m k : ℕ) (hk : 2 ≤ k) (j : Fin k) :
    informativeC2 m k {zcoord m k j} := by
  have hne : (Finset.univ.erase j).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have hc : (Finset.univ.erase j).card = 0 := by rw [h]; simp
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin] at hc
    omega
  obtain ⟨j', hj'⟩ := hne
  have hne' : j' ≠ j := Finset.ne_of_mem_erase hj'
  refine ⟨mkComb m k (aTie m) (zPlus k), mkComb m k (aTie m) (zFlip k j'), ?_, ?_⟩
  · intro c hc
    rw [Finset.mem_singleton] at hc
    subst hc
    simp only [mkComb_zcoord]
    by_cases h : j = j'
    · exact absurd h.symm hne'
    · rw [show zFlip k j' j = zPlus k j from by
        simp [zFlip, flipAt, Function.update_of_ne h]]
  · rw [fmk_aTie_zPlus, fmk_aTie_zFlip]
    norm_num

/-- **(1) 察觉门槛**：单点窗口已能察觉差异（`r_sig ≤ 1`），而窗口非空故 `r_sig ≥ 1`。 -/
theorem c2_signal_one (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    SignalAtMostC2 m k 1 ∧ ¬ SignalAtMostC2 m k 0 := by
  constructor
  · refine ⟨{xcoord m k ⟨0, by omega⟩}, by simp, by simp, ?_⟩
    exact xcoord_informative m k (by omega) _
  · rintro ⟨J, hne, h0, -⟩
    have hpos : 0 < J.card := Finset.card_pos.mpr hne
    omega

/-! ## 4. (2) 判对门槛 `r_cls = k`：上界 -/

/-- Z 坐标在联合坐标中的整体位置集合。 -/
def Zall (m k : ℕ) : Finset (Fin (m + m + k)) := Finset.univ.image (zcoord m k)

theorem mem_Zall_iff (m k : ℕ) (i : Fin (m + m + k)) :
    i ∈ Zall m k ↔ ∃ j : Fin k, zcoord m k j = i := by
  simp [Zall, eq_comm]

theorem not_mem_Zall_xcoord (m k : ℕ) (i : Fin (m + m)) : xcoord m k i ∉ Zall m k := by
  rw [mem_Zall_iff]
  rintro ⟨j, hj⟩
  have h1 : (xcoord m k i : ℕ) = (i : ℕ) := rfl
  have h2 : (zcoord m k j : ℕ) = m + m + (j : ℕ) := rfl
  have hi : (i : ℕ) < m + m := i.isLt
  have := congrArg (fun t : Fin (m + m + k) => (t : ℕ)) hj
  simp only [h1, h2] at this
  omega

theorem card_Zall (m k : ℕ) : (Zall m k).card = k := by
  rw [Zall, Finset.card_image_of_injective _ (zcoord_injective m k), Finset.card_univ,
    Fintype.card_fin]

/-- V4 的 `chi` 与 `Track3` 的 `chi` 在集合支撑下一致。 -/
theorem track3_chi_eq_prod (m k : ℕ) (S : Finset (Fin (m + m + k)))
    (y : Cube (m + m + k)) :
    MathlibEnv.Track3.chi S y = ∏ i ∈ S, (signBit (y i) : ℝ) := by
  rw [MathlibEnv.Track3.chi, Finset.prod_ite_mem, Finset.univ_inter]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  cases y i <;> norm_num [MathlibEnv.Track3.eps, signBit]

/-- `∑ X_i + ∏ Z_j` 作为实函数的表示：单点特征之和加全体 Z 特征。 -/
theorem mkScore_real_eq (m k : ℕ) (y : Cube (m + m + k)) :
    (mkScore m k y : ℝ) =
      (∑ i : Fin (m + m),
        MathlibEnv.Track3.chi ({xcoord m k i} : Finset (Fin (m + m + k))) y)
      + MathlibEnv.Track3.chi (Zall m k) y := by
  have hsplit : MathlibEnv.Track3.chi (Zall m k) y =
      ∏ j : Fin k, MathlibEnv.Track3.eps (y (zcoord m k j)) := by
    rw [MathlibEnv.Track3.chi]
    rw [Fin.prod_univ_add]
    have hx : ∀ i : Fin (m + m),
        (if Fin.castAdd k i ∈ Zall m k then MathlibEnv.Track3.eps (y (Fin.castAdd k i)) else 1)
          = 1 := by
      intro i
      rw [if_neg (show ¬ (Fin.castAdd k i ∈ Zall m k) from not_mem_Zall_xcoord m k i)]
    have hz : ∀ j : Fin k,
        (if Fin.natAdd (m + m) j ∈ Zall m k then
            MathlibEnv.Track3.eps (y (Fin.natAdd (m + m) j)) else 1)
          = MathlibEnv.Track3.eps (y (zcoord m k j)) := by
      intro j
      have hm : Fin.natAdd (m + m) j ∈ Zall m k := by
        rw [mem_Zall_iff]; exact ⟨j, rfl⟩
      rw [if_pos hm]
      rfl
    rw [Finset.prod_congr rfl (fun i _ => hx i), Finset.prod_congr rfl (fun j _ => hz j)]
    simp
  rw [hsplit]
  unfold mkScore sumX prodZ
  push_cast
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [MathlibEnv.Track3.chi_singleton]
    cases y (xcoord m k i) <;> norm_num [MathlibEnv.Track3.eps, signBit]
  · refine Finset.prod_congr rfl (fun j _ => ?_)
    cases y (zcoord m k j) <;> norm_num [MathlibEnv.Track3.eps, signBit]

/-- **(2) 上界**：显式 `k` 次分数 `∑ X_i + ∏ Z_j` 落在低次子空间内并严格分离标签。 -/
theorem c2_threshold_degree_upper (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    ∃ p ∈ MathlibEnv.Track3.lowDeg (m + m + k) k,
      ∀ y : Cube (m + m + k), (0 : ℝ) < (fmk m k y : ℝ) * p y := by
  refine ⟨fun y => (mkScore m k y : ℝ), ?_, ?_⟩
  · have hrepr : (fun y : Cube (m + m + k) => (mkScore m k y : ℝ)) =
        (∑ i : Fin (m + m),
          fun y => MathlibEnv.Track3.chi ({xcoord m k i} : Finset (Fin (m + m + k))) y)
        + (fun y => MathlibEnv.Track3.chi (Zall m k) y) := by
      funext y
      simp only [Pi.add_apply, Finset.sum_apply]
      exact mkScore_real_eq m k y
    rw [hrepr]
    refine Submodule.add_mem _ (Submodule.sum_mem _ (fun i _ => ?_)) ?_
    · have hS : ({xcoord m k i} : Finset (Fin (m + m + k))).card ≤ k := by
        rw [Finset.card_singleton]; omega
      exact Submodule.subset_span ⟨⟨_, hS⟩, rfl⟩
    · have hZ : (Zall m k).card ≤ k := by rw [card_Zall]
      exact Submodule.subset_span ⟨⟨Zall m k, hZ⟩, rfl⟩
  · intro y
    exact fmk_mul_score_pos m k y

/-! ## 5. (3) 重构判据 -/

/-- 阶 `≤ r` 的窗口族。 -/
def winSet (m k r : ℕ) : Set (Finset (Fin (m + m + k))) := {J | J.card ≤ r}

/-- 逐窗重构的逐点充要判据（直接展开 `Track5b.LocReconSet`）。 -/
theorem c2_recon_iff_cert (m k r : ℕ) (W : Set (Cube (m + m + k))) (x : Cube (m + m + k)) :
    x ∈ MathlibEnv.Track5b.LocReconSet W (winSet m k r) ↔
      ∀ J : Finset (Fin (m + m + k)), J.card ≤ r → ∃ w ∈ W, ∀ i ∈ J, x i = w i :=
  Iff.rfl

/-- 否定（排除）形式：`x` 不在 `W` 的重构闭包内，当且仅当存在一个 `≤ r` 阶窗口，
它**整体**把 `x` 与 `W` 分开（`W` 中每个元素都在该窗口内与 `x` 有分歧）。 -/
theorem c2_recon_excl_cert (m k r : ℕ) (W : Set (Cube (m + m + k))) (x : Cube (m + m + k)) :
    x ∉ MathlibEnv.Track5b.LocReconSet W (winSet m k r) ↔
      ∃ J : Finset (Fin (m + m + k)), J.card ≤ r ∧ ∀ w ∈ W, ∃ i ∈ J, x i ≠ w i := by
  rw [c2_recon_iff_cert]
  constructor
  · intro h
    push_neg at h
    obtain ⟨J, hJ, hw⟩ := h
    exact ⟨J, hJ, fun w hwW => hw w hwW⟩
  · rintro ⟨J, hJ, hJw⟩ hhall
    obtain ⟨w, hwW, hag⟩ := hhall J hJ
    obtain ⟨i, hiJ, hne⟩ := hJw w hwW
    exact hne (hag i hiJ)

/-- 正类 `W₊ = {y | fmk y = 1}`。 -/
def WposK (m k : ℕ) : Set (Cube (m + m + k)) := {y | fmk m k y = 1}

/-- 负类 `W₋ = {y | fmk y = -1}`。 -/
def WnegK (m k : ℕ) : Set (Cube (m + m + k)) := {y | fmk m k y = -1}

/-- 精确重构一个类别：`r` 阶逐窗闭包恰等于该类别本身。 -/
abbrev ReconstructsC2 (m k r : ℕ) (W : Set (Cube (m + m + k))) : Prop :=
  ∀ x : Cube (m + m + k),
    x ∈ MathlibEnv.Track5b.LocReconSet W (winSet m k r) ↔ x ∈ W

/-! ## 6. (2) 判对门槛 `r_cls = k`：下界（限制到打平切片 + Minsky–Papert） -/

/-- `mkComb` 在前半坐标上的取值。 -/
@[simp] theorem mkComb_castAdd (m k : ℕ) (a : Cube (m + m)) (z : Cube k)
    (i : Fin (m + m)) : mkComb m k a z (Fin.castAdd k i) = a i := by
  simp [mkComb]

/-- `mkComb` 在后半坐标上的取值。 -/
@[simp] theorem mkComb_natAdd (m k : ℕ) (a : Cube (m + m)) (z : Cube k)
    (j : Fin k) : mkComb m k a z (Fin.natAdd (m + m) j) = z j := by
  simp [mkComb]

/-- `S` 在 Z 坐标上的投影。 -/
def zSupp (m k : ℕ) (S : Finset (Fin (m + m + k))) : Finset (Fin k) :=
  Finset.univ.filter (fun j => Fin.natAdd (m + m) j ∈ S)

/-- 固定 X 票后单体的常数因子。 -/
def xConst (m k : ℕ) (a : Cube (m + m)) (S : Finset (Fin (m + m + k))) : ℝ :=
  ∏ i : Fin (m + m), (if Fin.castAdd k i ∈ S then MathlibEnv.Track3.eps (a i) else 1)

theorem mem_zSupp (m k : ℕ) (S : Finset (Fin (m + m + k))) (j : Fin k) :
    j ∈ zSupp m k S ↔ Fin.natAdd (m + m) j ∈ S := by
  simp [zSupp]

theorem card_zSupp_le (m k : ℕ) (S : Finset (Fin (m + m + k))) :
    (zSupp m k S).card ≤ S.card := by
  have himg : (zSupp m k S).image (Fin.natAdd (m + m)) =
      S.filter (fun i => ∃ j : Fin k, Fin.natAdd (m + m) j = i) := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      rw [Finset.mem_filter]
      exact ⟨(mem_zSupp m k S j).mp hj, ⟨j, rfl⟩⟩
    · intro hi
      rw [Finset.mem_filter] at hi
      obtain ⟨hiS, j, hj⟩ := hi
      rw [← hj] at hiS ⊢
      exact Finset.mem_image.mpr ⟨j, (mem_zSupp m k S j).mpr hiS, rfl⟩
  have hcard : ((zSupp m k S).image (Fin.natAdd (m + m))).card = (zSupp m k S).card :=
    Finset.card_image_of_injective _ (Fin.natAddEmb (m + m)).injective
  calc (zSupp m k S).card
      = ((zSupp m k S).image (Fin.natAdd (m + m))).card := hcard.symm
    _ = (S.filter (fun i => ∃ j : Fin k, Fin.natAdd (m + m) j = i)).card := by rw [himg]
    _ ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)

/-- 特征限制到切片后是一个低次特征乘以常数。 -/
theorem chi_slice (m k : ℕ) (a : Cube (m + m)) (S : Finset (Fin (m + m + k)))
    (z : Cube k) :
    MathlibEnv.Track3.chi S (mkComb m k a z) =
      xConst m k a S * MathlibEnv.Track3.chi (zSupp m k S) z := by
  rw [MathlibEnv.Track3.chi, Fin.prod_univ_add]
  simp only [mkComb_castAdd, mkComb_natAdd]
  rw [MathlibEnv.Track3.chi]
  rw [show (∏ j : Fin k,
        (if j ∈ zSupp m k S then MathlibEnv.Track3.eps (z j) else 1)) =
      ∏ j : Fin k, (if Fin.natAdd (m + m) j ∈ S then MathlibEnv.Track3.eps (z j) else 1)
      from by
    refine Finset.prod_congr rfl (fun j _ => ?_)
    by_cases h : j ∈ zSupp m k S
    · rw [if_pos h, if_pos ((mem_zSupp m k S j).mp h)]
    · rw [if_neg h, if_neg (fun hh => h ((mem_zSupp m k S j).mpr hh))]]
  rw [xConst]

/-- 投影后的特征属于低次子空间。 -/
theorem chi_zSupp_mem_lowDeg (m k d : ℕ) (S : Finset (Fin (m + m + k)))
    (hS : S.card ≤ d) :
    MathlibEnv.Track3.chi (zSupp m k S) ∈ MathlibEnv.Track3.lowDeg k d :=
  Submodule.subset_span
    ⟨⟨zSupp m k S, le_trans (card_zSupp_le m k S) hS⟩, rfl⟩

/-- 切片映射：把 `Cube (m+m+k)` 上的实函数限制到固定 X 赋值的 Z 切片。 -/
def sliceMap (m k : ℕ) (a : Cube (m + m)) :
    ((Cube (m + m + k)) → ℝ) →ₗ[ℝ] (Cube k → ℝ) where
  toFun p := fun z => p (mkComb m k a z)
  map_add' p q := by funext z; simp
  map_smul' c p := by funext z; simp

/-- **固定部分变量不增加实多项式次数**：低次子空间在切片下不变。 -/
theorem slice_mem_lowDeg (m k d : ℕ) {p : (Cube (m + m + k)) → ℝ}
    (hp : p ∈ MathlibEnv.Track3.lowDeg (m + m + k) d) :
    sliceMap m k (aTie m) p ∈ MathlibEnv.Track3.lowDeg k d := by
  refine Submodule.span_induction (p := fun x _ => sliceMap m k (aTie m) x ∈
    MathlibEnv.Track3.lowDeg k d) ?_ ?_ ?_ ?_ hp
  · rintro f ⟨S, rfl⟩
    have hmem : sliceMap m k (aTie m) (MathlibEnv.Track3.chi S.1) =
        xConst m k (aTie m) S.1 • MathlibEnv.Track3.chi (zSupp m k S.1) := by
      funext z
      simp only [sliceMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
      rw [chi_slice]
    rw [hmem]
    exact Submodule.smul_mem _ _ (chi_zSupp_mem_lowDeg m k d S.1 S.2)
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx

/-- 打平切片上的干净标签正好是 `k` 元奇偶函数。 -/
theorem fmk_aTie_comb (m k : ℕ) (z : Cube k) :
    fmk m k (mkComb m k (aTie m) z) = ∏ j : Fin k, signBit (z j) := by
  unfold fmk mkScore
  rw [sumX_aTie_comb, prodZ_comb, zero_add]
  have hpm : (∏ j : Fin k, signBit (z j)) = 1 ∨ (∏ j : Fin k, signBit (z j)) = -1 := by
    have h := prodZ_eq_one_or_neg_one m k (mkComb m k (aTie m) z)
    rwa [prodZ_comb] at h
  rcases hpm with h | h <;> rw [h] <;> simp [sgn]

theorem fmk_aTie_comb_real (m k : ℕ) (z : Cube k) :
    (fmk m k (mkComb m k (aTie m) z) : ℝ) = MathlibEnv.Track3.parityFun z := by
  rw [fmk_aTie_comb, MathlibEnv.Track3.parityFun]
  push_cast
  refine Finset.prod_congr rfl (fun j _ => ?_)
  cases z j <;> norm_num [signBit, MathlibEnv.Track3.eps]

/-- **(2) 下界**：次数 `≤ k-1` 的实多项式不能严格分离标签。
证明：固定 X 票打平，切片上的标签变成 `k` 元奇偶函数，切片不增加次数，
与 `Track3_Fourier.minsky_papert` 矛盾。 -/
theorem c2_threshold_degree_lower (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    ¬ ∃ p ∈ MathlibEnv.Track3.lowDeg (m + m + k) (k - 1),
        ∀ y : Cube (m + m + k), (0 : ℝ) < (fmk m k y : ℝ) * p y := by
  rintro ⟨p, hp, hsep⟩
  have hq : sliceMap m k (aTie m) p ∈ MathlibEnv.Track3.lowDeg k (k - 1) :=
    slice_mem_lowDeg m k (k - 1) hp
  refine MathlibEnv.Track3.minsky_papert (n := k) (d := k - 1) (by omega) hq ?_
  intro z
  have h := hsep (mkComb m k (aTie m) z)
  rw [fmk_aTie_comb_real] at h
  simpa only [sliceMap, LinearMap.coe_mk, AddHom.coe_mk, mul_comm] using h

/-- **(2) 判对门槛**：`k` 次可达，`k-1` 次不可达。 -/
theorem c2_threshold_degree (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    (∃ p ∈ MathlibEnv.Track3.lowDeg (m + m + k) k,
        ∀ y : Cube (m + m + k), (0 : ℝ) < (fmk m k y : ℝ) * p y) ∧
      ¬ ∃ p ∈ MathlibEnv.Track3.lowDeg (m + m + k) (k - 1),
        ∀ y : Cube (m + m + k), (0 : ℝ) < (fmk m k y : ℝ) * p y :=
  ⟨c2_threshold_degree_upper m k hm hk, c2_threshold_degree_lower m k hm hk⟩

/-! ## 7. (5) 概率门槛 `r_prob = k + 2m`：全阶 Walsh 系数与 sigmoid 单射 -/

/-- `x` 的 `true` 坐标集合。 -/
def trueSet (n : ℕ) (x : Cube n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i = true)

/-- `trueSet` 给出的双射 `Cube n ≃ Finset (Fin n)`。 -/
def cubeFinsetEquiv (n : ℕ) : Cube n ≃ Finset (Fin n) where
  toFun x := trueSet n x
  invFun s := fun i => decide (i ∈ s)
  left_inv x := by
    funext i
    cases hx : x i <;> simp [trueSet, hx]
  right_inv s := by
    ext i
    simp [trueSet]

/-- 全乘积的符号。 -/
theorem prod_signBit_pm (n : ℕ) (x : Cube n) :
    (∏ i : Fin n, signBit (x i)) = 1 ∨ (∏ i : Fin n, signBit (x i)) = -1 := by
  have h : (∏ i : Fin n, signBit (x i)) * (∏ i : Fin n, signBit (x i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun i _ => signBit_mul_self (x i))
  exact mul_self_eq_one_iff.mp h

/-- 全乘积写成 `(-1)` 的幂。 -/
theorem prod_signBit_eq_pow (n : ℕ) (x : Cube n) :
    (∏ i : Fin n, signBit (x i)) = (-1 : ℤ) ^ (trueSet n x).card := by
  have h1 : ∀ i : Fin n, signBit (x i) = (if x i = true then (-1 : ℤ) else 1) := by
    intro i; cases x i <;> rfl
  simp only [h1]
  rw [← Finset.prod_filter]
  exact (Finset.prod_const (-1)).trans rfl

/-- 全乘积之和（全支撑特征在非空立方体上的和为零）。 -/
theorem sum_prod_signBit_zero (k : ℕ) (hk : 1 ≤ k) :
    ∑ z : Cube k, (∏ j : Fin k, signBit (z j)) = 0 := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have hc : (Finset.univ : Finset (Fin k)).card = 0 := by rw [h]; simp
    rw [Finset.card_univ, Fintype.card_fin] at hc
    omega
  have hchar : ∀ y : Cube k, character (Finset.univ : Finset (Fin k)) y =
      ∏ j : Fin k, signBit (y j) := by
    intro y
    simp [character, chi, suppZ, zmod2_one_ne_zero]
  rw [Finset.sum_congr rfl (fun z _ => (hchar z).symm)]
  exact sum_character_eq_zero hne

/-- `∑_i signBit (x i) = n - 2 * #{i | x i = true}`。 -/
theorem sum_signBit_eq (n : ℕ) (x : Cube n) :
    ∑ i : Fin n, signBit (x i) = (n : ℤ) - 2 * ((trueSet n x).card : ℤ) := by
  have h1 : ∀ i : Fin n, signBit (x i) = 1 - 2 * (if x i = true then (1 : ℤ) else 0) := by
    intro i; cases x i <;> norm_num [signBit]
  simp only [h1]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h2 : (∑ i : Fin n, (if x i = true then (1 : ℤ) else 0)) = ((trueSet n x).card : ℤ) := by
    have := Finset.sum_boole (fun i : Fin n => x i = true) (Finset.univ : Finset (Fin n))
      (R := ℤ)
    simpa [trueSet] using this
  rw [h2]

/-- 偶数 `S` 时 `sgn (S+1) - sgn (S-1) = 2 * [S = 0]`。 -/
theorem sgn_sub_sgn_of_even {S : ℤ} (hS : Even S) :
    sgn (S + 1) - sgn (S - 1) = if S = 0 then 2 else 0 := by
  obtain ⟨w, hw⟩ := hS
  rw [hw]
  rcases lt_trichotomy w 0 with h | h | h
  · have h1 : sgn (w + w + 1) = -1 := by
      unfold sgn; rw [if_neg (by omega), if_pos (by omega)]
    have h2 : sgn (w + w - 1) = -1 := by
      unfold sgn; rw [if_neg (by omega), if_pos (by omega)]
    rw [h1, h2]
    split_ifs with h0 <;> omega
  · subst h
    norm_num [sgn]
  · have h1 : sgn (w + w + 1) = 1 := by
      unfold sgn; rw [if_pos (by omega)]
    have h2 : sgn (w + w - 1) = 1 := by
      unfold sgn; rw [if_pos (by omega)]
    rw [h1, h2]
    split_ifs with h0 <;> omega

/-- Z 部分的内层和：`∑_z P(z) · sgn (S + P(z)) = 2^k · [S = 0]`（`S` 偶数）。 -/
theorem sum_z_P_mul_sgn (k : ℕ) (hk : 1 ≤ k) (S : ℤ) (hS : Even S) :
    ∑ z : Cube k, (∏ j : Fin k, signBit (z j)) *
        sgn (S + ∏ j : Fin k, signBit (z j)) =
      (2 : ℤ) ^ k * (if S = 0 then 1 else 0) := by
  set A : ℤ := sgn (S + 1) with hA
  set B : ℤ := sgn (S - 1) with hB
  have hpt : ∀ z : Cube k,
      2 * ((∏ j : Fin k, signBit (z j)) * sgn (S + ∏ j : Fin k, signBit (z j))) =
        (A + B) * (∏ j : Fin k, signBit (z j)) + (A - B) := by
    intro z
    rcases prod_signBit_pm k z with h | h <;> rw [h] <;> simp [A, B] <;> ring
  have hsum2 : 2 * (∑ z : Cube k, (∏ j : Fin k, signBit (z j)) *
        sgn (S + ∏ j : Fin k, signBit (z j))) =
      (A + B) * (∑ z : Cube k, (∏ j : Fin k, signBit (z j))) + (A - B) * (2 : ℤ) ^ k := by
    rw [Finset.mul_sum]
    simp only [hpt]
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      card_cube, nsmul_eq_mul]
    push_cast
    ring
  rw [sum_prod_signBit_zero k hk, sgn_sub_sgn_of_even hS] at hsum2
  have hfinal : 2 * (∑ z : Cube k, (∏ j : Fin k, signBit (z j)) *
        sgn (S + ∏ j : Fin k, signBit (z j))) =
      2 * ((2 : ℤ) ^ k * (if S = 0 then 1 else 0)) := by
    rw [hsum2]; split_ifs <;> ring
  exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) hfinal

/-- 平局画面上的乘积和：`∑_{S(x)=0} ∏ X_i = (-1)^m C(2m,m)`。 -/
theorem sum_tie_prod (m : ℕ) :
    ∑ x : Cube (m + m),
      (∏ i : Fin (m + m), signBit (x i)) *
        (if (∑ i : Fin (m + m), signBit (x i)) = 0 then (1 : ℤ) else 0) =
      (-1) ^ m * (Nat.choose (m + m) m : ℤ) := by
  have hterm : ∀ x : Cube (m + m),
      (∏ i : Fin (m + m), signBit (x i)) *
        (if (∑ i : Fin (m + m), signBit (x i)) = 0 then (1 : ℤ) else 0) =
      (-1 : ℤ) ^ (trueSet (m + m) x).card *
        (if (trueSet (m + m) x).card = m then 1 else 0) := by
    intro x
    rw [prod_signBit_eq_pow, sum_signBit_eq]
    have hle : (trueSet (m + m) x).card ≤ m + m := by
      have := Finset.card_le_card
        (Finset.filter_subset (fun i : Fin (m + m) => x i = true)
          (Finset.univ : Finset (Fin (m + m))))
      simpa [trueSet] using this
    have hcond : (((m + m : ℕ) : ℤ) - 2 * ((trueSet (m + m) x).card : ℤ) = 0) ↔
        (trueSet (m + m) x).card = m := by
      constructor
      · intro h; omega
      · intro h; rw [h]; push_cast; ring
    by_cases h : (trueSet (m + m) x).card = m
    · rw [if_pos (hcond.mpr h), if_pos h]
    · rw [if_neg (fun hh => h (hcond.mp hh)), if_neg h]
  simp only [hterm]
  rw [Fintype.sum_equiv (cubeFinsetEquiv (m + m))
    (fun x : Cube (m + m) => (-1 : ℤ) ^ (trueSet (m + m) x).card *
      (if (trueSet (m + m) x).card = m then 1 else 0))
    (fun s : Finset (Fin (m + m)) => (-1 : ℤ) ^ s.card *
      (if s.card = m then 1 else 0)) (fun x => rfl)]
  have hstep : (∑ s : Finset (Fin (m + m)), (-1 : ℤ) ^ s.card *
        (if s.card = m then 1 else 0)) =
      ∑ s ∈ (Finset.univ : Finset (Finset (Fin (m + m)))).filter (fun s => s.card = m),
        (-1 : ℤ) ^ s.card := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    by_cases h : s.card = m <;> simp [h]
  rw [hstep]
  have hfilter : (Finset.univ : Finset (Finset (Fin (m + m)))).filter
        (fun s => s.card = m) = (Finset.univ : Finset (Fin (m + m))).powersetCard m := by
    ext s; simp [Finset.mem_powersetCard]
  rw [hfilter]
  rw [Finset.sum_congr rfl (fun s hs => by
    rw [(Finset.mem_powersetCard.mp hs).2])]
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- 由 `x, z` 拼成联合赋值后全乘积分解。 -/
theorem prod_signBit_comb (m k : ℕ) (a : Cube (m + m)) (z : Cube k) :
    (∏ c : Fin (m + m + k), signBit (mkComb m k a z c)) =
      (∏ i : Fin (m + m), signBit (a i)) * ∏ j : Fin k, signBit (z j) := by
  rw [Fin.prod_univ_add]
  simp only [mkComb_castAdd, mkComb_natAdd]

/-- `combEquiv`：`(X 赋值, Z 赋值)` 与联合赋值的双射。 -/
def combEquiv (m k : ℕ) : (Cube (m + m)) × (Cube k) ≃ Cube (m + m + k) where
  toFun p := mkComb m k p.1 p.2
  invFun y := (fun i => y (xcoord m k i), fun j => y (zcoord m k j))
  left_inv p := by
    refine Prod.ext ?_ ?_ <;> funext i <;> simp
  right_inv y := by
    have h := Fin.append_castAdd_natAdd (f := y) (m := m + m) (n := k)
    simpa [mkComb, xcoord, zcoord] using h

/-- 立方体按 `(x, z)` 重组求和。 -/
theorem sum_comb {M : Type*} [AddCommMonoid M] (m k : ℕ) (f : Cube (m + m + k) → M) :
    ∑ y : Cube (m + m + k), f y = ∑ x : Cube (m + m), ∑ z : Cube k, f (mkComb m k x z) := by
  rw [← Equiv.sum_comp (combEquiv m k) f]
  rw [Fintype.sum_prod_type]
  simp [combEquiv]

/-- 全支撑 Walsh 和的计算。 -/
theorem sum_full_walsh (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (∑ y : Cube (m + m + k),
      fmk m k y * ∏ c : Fin (m + m + k), signBit (y c)) =
      (2 : ℤ) ^ k * ((-1) ^ m * (Nat.choose (m + m) m : ℤ)) := by
  rw [sum_comb]
  have hpt : ∀ x : Cube (m + m), ∀ z : Cube k,
      fmk m k (mkComb m k x z) * (∏ c : Fin (m + m + k), signBit (mkComb m k x z c)) =
        (∏ i : Fin (m + m), signBit (x i)) *
          ((∏ j : Fin k, signBit (z j)) *
            sgn ((∑ i : Fin (m + m), signBit (x i)) + ∏ j : Fin k, signBit (z j))) := by
    intro x z
    rw [prod_signBit_comb]
    unfold fmk mkScore
    rw [sumX_comb, prodZ_comb]
    ring
  have hinner : ∀ x : Cube (m + m),
      ∑ z : Cube k, fmk m k (mkComb m k x z) *
          (∏ c : Fin (m + m + k), signBit (mkComb m k x z c)) =
        (∏ i : Fin (m + m), signBit (x i)) *
          ((2 : ℤ) ^ k *
            (if (∑ i : Fin (m + m), signBit (x i)) = 0 then 1 else 0)) := by
    intro x
    have hev : Even (∑ i : Fin (m + m), signBit (x i)) := by
      have h := sumX_even m k (mkComb m k x (zPlus k))
      rwa [sumX_comb] at h
    rw [Finset.sum_congr rfl (fun z _ => hpt x z)]
    rw [← Finset.mul_sum, sum_z_P_mul_sgn k hk _ hev]
  rw [Finset.sum_congr rfl (fun x _ => hinner x)]
  have hfac : ∀ x : Cube (m + m),
      (∏ i : Fin (m + m), signBit (x i)) *
          ((2 : ℤ) ^ k * (if (∑ i : Fin (m + m), signBit (x i)) = 0 then 1 else 0)) =
        (2 : ℤ) ^ k * ((∏ i : Fin (m + m), signBit (x i)) *
          (if (∑ i : Fin (m + m), signBit (x i)) = 0 then 1 else 0)) := by
    intro x; ring
  rw [Finset.sum_congr rfl (fun x _ => hfac x)]
  rw [← Finset.mul_sum, sum_tie_prod]

/-- 全阶 Walsh 系数：`fhat f_{m,k} (univ) = (-1)^m C(2m,m)/2^{2m}`。 -/
theorem fhat_fmk_full (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    MathlibEnv.Track3.fhat (fun y => (fmk m k y : ℝ))
        (Finset.univ : Finset (Fin (m + m + k))) =
      (-1) ^ m * (Nat.choose (m + m) m : ℝ) / (2 : ℝ) ^ (m + m) := by
  have hchi : ∀ y : Cube (m + m + k), MathlibEnv.Track3.chi
      (Finset.univ : Finset (Fin (m + m + k))) y =
      ∏ c : Fin (m + m + k), (signBit (y c) : ℝ) := by
    intro y
    rw [MathlibEnv.Track3.chi]
    simp only [Finset.mem_univ, if_true]
    push_cast
    refine Finset.prod_congr rfl (fun c _ => ?_)
    cases y c <;> norm_num [MathlibEnv.Track3.eps, signBit]
  have hcast : (∑ y : Cube (m + m + k),
        (fmk m k y : ℝ) * MathlibEnv.Track3.chi
          (Finset.univ : Finset (Fin (m + m + k))) y) =
      ((∑ y : Cube (m + m + k),
        fmk m k y * ∏ c : Fin (m + m + k), signBit (y c) : ℤ) : ℝ) := by
    have hpt : ∀ y : Cube (m + m + k),
        (fmk m k y : ℝ) * MathlibEnv.Track3.chi
          (Finset.univ : Finset (Fin (m + m + k))) y =
        ((fmk m k y * ∏ c : Fin (m + m + k), signBit (y c) : ℤ) : ℝ) := by
      intro y
      rw [hchi y]
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun y _ => hpt y)]
    exact (map_sum (Int.castRingHom ℝ)
      (fun y : Cube (m + m + k) => fmk m k y * ∏ c : Fin (m + m + k), signBit (y c))
      Finset.univ).symm
  rw [MathlibEnv.Track3.fhat, MathlibEnv.Track3.innerP, hcast, sum_full_walsh m k hm hk]
  push_cast
  have h2 : (2 : ℝ) ^ (m + m + k) = (2 : ℝ) ^ k * (2 : ℝ) ^ (m + m) := by
    rw [pow_add, mul_comm]
  rw [h2]
  simp only [mul_inv]
  field_simp

/-- 全阶 Walsh 系数非零（`f_{m,k}` 的 Walsh 次数恰为 `k + 2m`）。 -/
theorem fhat_fmk_full_ne_zero (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    MathlibEnv.Track3.fhat (fun y => (fmk m k y : ℝ))
        (Finset.univ : Finset (Fin (m + m + k))) ≠ 0 := by
  rw [fhat_fmk_full m k hm hk]
  have hC : (Nat.choose (m + m) m : ℝ) ≠ 0 := by
    have hpos : 0 < Nat.choose (m + m) m := Nat.choose_pos (by omega)
    exact_mod_cast Nat.pos_iff_ne_zero.mp hpos
  have h2 : (2 : ℝ) ^ (m + m) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsign : ((-1 : ℝ)) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  exact div_ne_zero (mul_ne_zero hsign hC) h2

/-- 低次子空间中的函数在全支撑上的 Walsh 系数为零。 -/
theorem fhat_univ_eq_zero_of_lowDeg (n d : ℕ) {p : Cube n → ℝ}
    (hp : p ∈ MathlibEnv.Track3.lowDeg n d) (hd : d < n) :
    MathlibEnv.Track3.fhat p (Finset.univ : Finset (Fin n)) = 0 := by
  have horth : MathlibEnv.Track3.innerP p
      (MathlibEnv.Track3.chi (Finset.univ : Finset (Fin n))) = 0 := by
    refine MathlibEnv.Track3.lowDeg_orthogonal ?_ hp
    simpa using hd
  rw [MathlibEnv.Track3.fhat, horth]
  ring

/-- 噪声模型：每个标签独立翻转概率 `η`，`ℓ` 是逐点精确的 logit。 -/
def ExactLogit (m k : ℕ) (η : ℝ) (ℓ : Cube (m + m + k) → ℝ) : Prop :=
  (0 < η ∧ η < 1 / 2) ∧ ∀ y : Cube (m + m + k), Real.exp (ℓ y) =
    (if fmk m k y = 1 then (1 - η) / η else η / (1 - η))

/-- **(5a) sigmoid 单射性**：任何精确 logit 都是 `f` 的非零常数倍，
常数为 `ln ((1-η)/η)`。 -/
theorem exact_logit_form (m k : ℕ) {η : ℝ} {ℓ : Cube (m + m + k) → ℝ}
    (h : ExactLogit m k η ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ y, ℓ y = c * (fmk m k y : ℝ) := by
  obtain ⟨⟨hη0, hη1⟩, hlog⟩ := h
  have hpos : 0 < (1 - η) / η := div_pos (by linarith) hη0
  have hcpos : 0 < Real.log ((1 - η) / η) :=
    Real.log_pos (by rw [one_lt_div hη0]; linarith)
  refine ⟨Real.log ((1 - η) / η), hcpos, fun y => ?_⟩
  rcases fmk_eq_one_or_neg_one m k y with hf | hf
  · have he : Real.exp (ℓ y) = Real.exp (Real.log ((1 - η) / η)) := by
      rw [Real.exp_log hpos]
      simpa [hf] using hlog y
    have hℓ := Real.exp_injective he
    rw [hℓ, hf]
    norm_num
  · have hq : η / (1 - η) = ((1 - η) / η)⁻¹ := by
      field_simp
    have he : Real.exp (ℓ y) = Real.exp (-Real.log ((1 - η) / η)) := by
      rw [Real.exp_neg, Real.exp_log hpos, ← hq]
      simpa [hf] using hlog y
    have hℓ := Real.exp_injective he
    rw [hℓ, hf]
    have hfm : ((-1 : ℤ) : ℝ) = -1 := by norm_num
    rw [hfm]; ring

/-- **(5) 概率门槛**：`r_prob = k + 2m`。
(a) 任何精确 logit 是非零常数倍的 `f`；
(b) 全阶 Walsh 系数 `(-1)^m C(2m,m)/2^{2m} ≠ 0`（故 `f` 的次数恰为 `k+2m`）；
(c) 任何 `≤ k+2m-1` 次多项式都不可能是精确 logit。 -/
theorem c2_full_degree_logit (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    (∀ (η : ℝ) (ℓ : Cube (m + m + k) → ℝ), ExactLogit m k η ℓ →
        ∃ c : ℝ, c ≠ 0 ∧ ∀ y, ℓ y = c * (fmk m k y : ℝ)) ∧
      MathlibEnv.Track3.fhat (fun y => (fmk m k y : ℝ))
        (Finset.univ : Finset (Fin (m + m + k))) ≠ 0 ∧
      (∀ (η : ℝ) (ℓ : Cube (m + m + k) → ℝ), ExactLogit m k η ℓ →
        ℓ ∉ MathlibEnv.Track3.lowDeg (m + m + k) (k + (m + m) - 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro η ℓ h
    obtain ⟨c, hc, hform⟩ := exact_logit_form m k h
    exact ⟨c, ne_of_gt hc, hform⟩
  · exact fhat_fmk_full_ne_zero m k hm (by omega : 1 ≤ k)
  · intro η ℓ h hmem
    obtain ⟨c, hc, hform⟩ := exact_logit_form m k h
    have hdeg : k + (m + m) - 1 < m + m + k := by omega
    have h0 : MathlibEnv.Track3.fhat ℓ
        (Finset.univ : Finset (Fin (m + m + k))) = 0 :=
      fhat_univ_eq_zero_of_lowDeg _ _ hmem hdeg
    have hℓ : ℓ = c • (fun y : Cube (m + m + k) => (fmk m k y : ℝ)) := by
      funext y
      simp only [Pi.smul_apply, smul_eq_mul]
      exact hform y
    rw [hℓ, MathlibEnv.Track3.fhat_smul] at h0
    rcases mul_eq_zero.mp h0 with hc0 | hfull
    · exact (ne_of_gt hc) hc0
    · exact fhat_fmk_full_ne_zero m k hm (by omega : 1 ≤ k) hfull

/-! ## 8. (4) 重构门槛 `r_rec = k + m` -/

/-- 每个坐标要么是 X 坐标要么是 Z 坐标。 -/
theorem coord_cases (m k : ℕ) (i : Fin (m + m + k)) :
    (∃ a : Fin (m + m), xcoord m k a = i) ∨ (∃ b : Fin k, zcoord m k b = i) := by
  by_cases h : (i : ℕ) < m + m
  · refine Or.inl ⟨⟨(i : ℕ), h⟩, ?_⟩
    ext
    simp [xcoord]
  · refine Or.inr ⟨⟨(i : ℕ) - (m + m), by omega⟩, ?_⟩
    ext
    simp [zcoord]
    omega

/-- X 票中符号为 `-1` 的位置（`x` 取 `true`）。 -/
def Xtrue (m k : ℕ) (y : Cube (m + m + k)) : Finset (Fin (m + m)) :=
  Finset.univ.filter (fun i => y (xcoord m k i) = true)

/-- X 票中符号为 `+1` 的位置（`x` 取 `false`）。 -/
def Xfalse (m k : ℕ) (y : Cube (m + m + k)) : Finset (Fin (m + m)) :=
  Finset.univ.filter (fun i => y (xcoord m k i) = false)

theorem mem_Xtrue (m k : ℕ) (y : Cube (m + m + k)) (i : Fin (m + m)) :
    i ∈ Xtrue m k y ↔ y (xcoord m k i) = true := by
  simp [Xtrue]

theorem mem_Xfalse (m k : ℕ) (y : Cube (m + m + k)) (i : Fin (m + m)) :
    i ∈ Xfalse m k y ↔ y (xcoord m k i) = false := by
  simp [Xfalse]

/-- `X` 票之和 = `2m - 2 * #{符号为 -1 的票}`。 -/
theorem sumX_eq_card (m k : ℕ) (y : Cube (m + m + k)) :
    sumX m k y = ((m + m : ℕ) : ℤ) - 2 * ((Xtrue m k y).card : ℤ) := by
  have h1 : ∀ i : Fin (m + m),
      signBit (y (xcoord m k i)) = 1 - 2 * (if y (xcoord m k i) = true then (1 : ℤ) else 0) := by
    intro i; cases h : y (xcoord m k i) <;> norm_num [h, signBit]
  simp only [sumX, h1]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h2 : (∑ i : Fin (m + m), (if y (xcoord m k i) = true then (1 : ℤ) else 0)) =
      ((Xtrue m k y).card : ℤ) := by
    have h := Finset.sum_boole (fun i : Fin (m + m) => y (xcoord m k i) = true)
      (Finset.univ : Finset (Fin (m + m))) (R := ℤ)
    simpa [Xtrue] using h
  rw [h2]

/-- `#(符号为 +1 的 X 票) = 2m - #(符号为 -1 的 X 票)`。 -/
theorem card_Xfalse (m k : ℕ) (y : Cube (m + m + k)) :
    (Xfalse m k y).card = m + m - (Xtrue m k y).card := by
  have h1 : Xfalse m k y = Finset.univ \ Xtrue m k y := by
    ext i
    simp [Xtrue, Xfalse]
  rw [h1]
  have h := Finset.card_sdiff_add_card_eq_card (s := Xtrue m k y)
    (t := Finset.univ) (Finset.subset_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h
  omega

/-- `sgn z = -1 ↔ z < 0`。 -/
theorem sgn_eq_neg_one_iff {z : ℤ} : sgn z = -1 ↔ z < 0 := by
  unfold sgn
  constructor
  · intro h
    by_cases h1 : 0 < z
    · rw [if_pos h1] at h; omega
    · by_cases h2 : z < 0
      · exact h2
      · rw [if_neg h1, if_neg h2] at h; omega
  · intro h; rw [if_neg (by omega), if_pos h]

/-- `sgn z = 1 ↔ 0 < z`。 -/
theorem sgn_eq_one_iff {z : ℤ} : sgn z = 1 ↔ 0 < z := by
  unfold sgn
  constructor
  · intro h
    by_cases h1 : 0 < z
    · exact h1
    · rw [if_neg h1] at h
      by_cases h2 : z < 0
      · rw [if_pos h2] at h; omega
      · rw [if_neg h2] at h; omega
  · intro h; rw [if_pos h]

theorem fmk_eq_neg_of_score_neg (m k : ℕ) {y : Cube (m + m + k)}
    (h : mkScore m k y < 0) : fmk m k y = -1 := by
  unfold fmk
  exact sgn_eq_neg_one_iff.mpr h

theorem fmk_eq_pos_of_score_pos (m k : ℕ) {y : Cube (m + m + k)}
    (h : 0 < mkScore m k y) : fmk m k y = 1 := by
  unfold fmk
  exact sgn_eq_one_iff.mpr h

/-- 若 `w` 在 `A` 的每个 X 坐标上都取 `-1`，则 `sumX w ≤ -|A| + (2m - |A|)`。 -/
theorem sumX_le_of_fixed_neg (m k : ℕ) (w : Cube (m + m + k)) (A : Finset (Fin (m + m)))
    (hA : ∀ i ∈ A, w (xcoord m k i) = true) :
    sumX m k w ≤ -((A.card : ℤ)) + ((m + m - A.card : ℕ) : ℤ) := by
  have hS : sumX m k w = ∑ i ∈ Finset.univ \ A, signBit (w (xcoord m k i))
      + ∑ i ∈ A, signBit (w (xcoord m k i)) := by
    rw [sumX]
    exact (Finset.sum_sdiff (s₁ := A) (s₂ := Finset.univ)
      (Finset.subset_univ A)).symm
  have h1 : ∑ i ∈ A, signBit (w (xcoord m k i)) = -((A.card : ℤ)) := by
    have hpt : ∀ i ∈ A, signBit (w (xcoord m k i)) = (-1 : ℤ) := by
      intro i hi; rw [hA i hi]; rfl
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    ring
  have h2 : ∑ i ∈ Finset.univ \ A, signBit (w (xcoord m k i))
      ≤ ((Finset.univ \ A).card : ℤ) := by
    calc ∑ i ∈ Finset.univ \ A, signBit (w (xcoord m k i))
        ≤ ∑ _i ∈ Finset.univ \ A, (1 : ℤ) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          rcases signBit_eq_one_or_neg_one (w (xcoord m k i)) with hh | hh <;> omega
      _ = ((Finset.univ \ A).card : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : ((Finset.univ \ A).card : ℤ) = ((m + m - A.card : ℕ) : ℤ) := by
    have h := Finset.card_sdiff_add_card_eq_card (s := A) (t := Finset.univ)
      (Finset.subset_univ A)
    rw [Finset.card_univ, Fintype.card_fin] at h
    have : (Finset.univ \ A).card = m + m - A.card := by omega
    rw [this]
  rw [h1] at hS
  have h2' : ∑ i ∈ Finset.univ \ A, signBit (w (xcoord m k i))
      ≤ ((m + m - A.card : ℕ) : ℤ) := by rw [← hcard]; exact h2
  rw [hS]
  linarith

/-- 若 `w` 在 `B` 的每个 X 坐标上都取 `+1`，则 `sumX w ≥ |B| - (2m - |B|)`。 -/
theorem sumX_ge_of_fixed_pos (m k : ℕ) (w : Cube (m + m + k)) (B : Finset (Fin (m + m)))
    (hB : ∀ i ∈ B, w (xcoord m k i) = false) :
    ((B.card : ℤ)) - ((m + m - B.card : ℕ) : ℤ) ≤ sumX m k w := by
  have hS : sumX m k w = ∑ i ∈ Finset.univ \ B, signBit (w (xcoord m k i))
      + ∑ i ∈ B, signBit (w (xcoord m k i)) := by
    rw [sumX]
    exact (Finset.sum_sdiff (s₁ := B) (s₂ := Finset.univ)
      (Finset.subset_univ B)).symm
  have h1 : ∑ i ∈ B, signBit (w (xcoord m k i)) = ((B.card : ℤ)) := by
    have hpt : ∀ i ∈ B, signBit (w (xcoord m k i)) = (1 : ℤ) := by
      intro i hi; rw [hB i hi]; rfl
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    ring
  have h2 : -((Finset.univ \ B).card : ℤ) ≤ ∑ i ∈ Finset.univ \ B,
      signBit (w (xcoord m k i)) := by
    calc -((Finset.univ \ B).card : ℤ) = ∑ _i ∈ Finset.univ \ B, (-1 : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ Finset.univ \ B, signBit (w (xcoord m k i)) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          rcases signBit_eq_one_or_neg_one (w (xcoord m k i)) with hh | hh <;> omega
  have hcard : ((Finset.univ \ B).card : ℤ) = ((m + m - B.card : ℕ) : ℤ) := by
    have h := Finset.card_sdiff_add_card_eq_card (s := B) (t := Finset.univ)
      (Finset.subset_univ B)
    rw [Finset.card_univ, Fintype.card_fin] at h
    have : (Finset.univ \ B).card = m + m - B.card := by omega
    rw [this]
  rw [h1] at hS
  have h2' : -((m + m - B.card : ℕ) : ℤ) ≤ ∑ i ∈ Finset.univ \ B,
      signBit (w (xcoord m k i)) := by rw [← hcard]; exact h2
  rw [hS]
  linarith

/-- 若 `w` 与 `x` 在全部 Z 坐标上一致，则 `prodZ` 相等。 -/
theorem prodZ_eq_of_fixed (m k : ℕ) {w x : Cube (m + m + k)}
    (h : ∀ j : Fin k, w (zcoord m k j) = x (zcoord m k j)) : prodZ m k w = prodZ m k x := by
  unfold prodZ
  exact Finset.prod_congr rfl (fun j _ => by rw [h j])

/-! ### 8.1 强制窗口：打平点需要 `k+m`，非打平点 `m+1` 张同向票 -/

/-- `m+1` 张负票固定后，`sumX w ≤ -2`。 -/
theorem sumX_le_two_of_fixed_neg (m k : ℕ) (hm : 1 ≤ m) (w : Cube (m + m + k))
    (A : Finset (Fin (m + m))) (hA : ∀ i ∈ A, w (xcoord m k i) = true)
    (hAcard : A.card = m + 1) : sumX m k w ≤ -2 := by
  have h := sumX_le_of_fixed_neg m k w A hA
  rw [hAcard] at h
  have h1 : m + m - (m + 1) = m - 1 := by omega
  rw [h1, Nat.cast_sub hm] at h
  push_cast at h
  linarith

/-- `m` 张负票固定后，`sumX w ≤ 0`。 -/
theorem sumX_nonpos_of_fixed_neg (m k : ℕ) (w : Cube (m + m + k))
    (A : Finset (Fin (m + m))) (hA : ∀ i ∈ A, w (xcoord m k i) = true)
    (hAcard : A.card = m) : sumX m k w ≤ 0 := by
  have h := sumX_le_of_fixed_neg m k w A hA
  rw [hAcard] at h
  have h1 : m + m - m = m := by omega
  rw [h1] at h
  linarith

/-- `m+1` 张正票固定后，`2 ≤ sumX w`。 -/
theorem le_two_sumX_of_fixed_pos (m k : ℕ) (hm : 1 ≤ m) (w : Cube (m + m + k))
    (B : Finset (Fin (m + m))) (hB : ∀ i ∈ B, w (xcoord m k i) = false)
    (hBcard : B.card = m + 1) : 2 ≤ sumX m k w := by
  have h := sumX_ge_of_fixed_pos m k w B hB
  rw [hBcard] at h
  have h1 : m + m - (m + 1) = m - 1 := by omega
  rw [h1, Nat.cast_sub hm] at h
  push_cast at h
  linarith

/-- `m` 张正票固定后，`0 ≤ sumX w`。 -/
theorem nonneg_sumX_of_fixed_pos (m k : ℕ) (w : Cube (m + m + k))
    (B : Finset (Fin (m + m))) (hB : ∀ i ∈ B, w (xcoord m k i) = false)
    (hBcard : B.card = m) : 0 ≤ sumX m k w := by
  have h := sumX_ge_of_fixed_pos m k w B hB
  rw [hBcard] at h
  have h1 : m + m - m = m := by omega
  rw [h1] at h
  linarith

/-- 负类点的排除证书：存在 `≤ k+m` 的窗口，使其全部延拓都在负类。 -/
theorem exists_force_neg (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k)
    (x : Cube (m + m + k)) (hx : fmk m k x = -1) :
    ∃ J : Finset (Fin (m + m + k)), J.card ≤ k + m ∧
      ∀ w : Cube (m + m + k), (∀ i ∈ J, w i = x i) → fmk m k w = -1 := by
  have hscore : mkScore m k x < 0 := sgn_eq_neg_one_iff.mp hx
  have hSform := sumX_eq_card m k x
  by_cases hScase : sumX m k x ≤ -2
  · -- 非打平：`m+1` 张负票
    have ht : m + 1 ≤ (Xtrue m k x).card := by
      rw [hSform] at hScase; omega
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq ht
    refine ⟨A.image (xcoord m k), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (xcoord_injective m k), hAcard]
      omega
    · intro w hw
      have hAw : ∀ i ∈ A, w (xcoord m k i) = true := by
        intro i hi
        have hmem : xcoord m k i ∈ A.image (xcoord m k) :=
          Finset.mem_image.mpr ⟨i, hi, rfl⟩
        rw [hw _ hmem]
        exact (mem_Xtrue m k x i).mp (hAsub hi)
      have hbound := sumX_le_two_of_fixed_neg m k hm w A hAw hAcard
      have hP := prodZ_le_one m k w
      apply fmk_eq_neg_of_score_neg
      unfold mkScore
      linarith
  · -- 打平：`sumX = 0`、`P = -1`，取全部 Z 加 `m` 张负票
    push_neg at hScase
    have hS0 : sumX m k x = 0 := by
      have hlt : sumX m k x < 1 := by
        have hP := neg_one_le_prodZ m k x
        unfold mkScore at hscore
        linarith
      obtain ⟨t, ht⟩ := sumX_even m k x
      omega
    have ht : (Xtrue m k x).card = m := by
      rw [hS0] at hSform; omega
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq (le_of_eq ht.symm)
    refine ⟨Zall m k ∪ A.image (xcoord m k), ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint]
      · rw [card_Zall, Finset.card_image_of_injective _ (xcoord_injective m k), hAcard]
      · rw [Finset.disjoint_left]
        intro i hiZ hiI
        rw [mem_Zall_iff] at hiZ
        obtain ⟨j, hj⟩ := hiZ
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hiI
        have h1 : ((xcoord m k a : Fin (m + m + k)) : ℕ) = (a : ℕ) := by simp [xcoord]
        have h2 : ((zcoord m k j : Fin (m + m + k)) : ℕ) = m + m + (j : ℕ) := by simp [zcoord]
        have := congrArg (fun t : Fin (m + m + k) => (t : ℕ)) hj
        simp only [h1, h2] at this
        have := a.isLt
        omega
    · intro w hw
      have hAw : ∀ i ∈ A, w (xcoord m k i) = true := by
        intro i hi
        have hmem : xcoord m k i ∈ Zall m k ∪ A.image (xcoord m k) :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
        rw [hw _ hmem]
        exact (mem_Xtrue m k x i).mp (hAsub hi)
      have hbound := sumX_nonpos_of_fixed_neg m k w A hAw hAcard
      have hPw : prodZ m k w = prodZ m k x := by
        apply prodZ_eq_of_fixed
        intro j
        have hmem : zcoord m k j ∈ Zall m k ∪ A.image (xcoord m k) :=
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
        rw [← hw _ hmem]
      apply fmk_eq_neg_of_score_neg
      unfold mkScore at hscore ⊢
      rw [hPw]
      linarith

/-- 正类点的排除证书（对称版本）。 -/
theorem exists_force_pos (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k)
    (x : Cube (m + m + k)) (hx : fmk m k x = 1) :
    ∃ J : Finset (Fin (m + m + k)), J.card ≤ k + m ∧
      ∀ w : Cube (m + m + k), (∀ i ∈ J, w i = x i) → fmk m k w = 1 := by
  have hscore : 0 < mkScore m k x := sgn_eq_one_iff.mp hx
  have hSform := sumX_eq_card m k x
  have hcardF := card_Xfalse m k x
  by_cases hScase : 2 ≤ sumX m k x
  · have ht : m + 1 ≤ (Xfalse m k x).card := by
      rw [hSform] at hScase
      rw [hcardF]
      omega
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq ht
    refine ⟨B.image (xcoord m k), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (xcoord_injective m k), hBcard]
      omega
    · intro w hw
      have hBw : ∀ i ∈ B, w (xcoord m k i) = false := by
        intro i hi
        have hmem : xcoord m k i ∈ B.image (xcoord m k) :=
          Finset.mem_image.mpr ⟨i, hi, rfl⟩
        rw [hw _ hmem]
        exact (mem_Xfalse m k x i).mp (hBsub hi)
      have hbound := le_two_sumX_of_fixed_pos m k hm w B hBw hBcard
      have hP := neg_one_le_prodZ m k w
      apply fmk_eq_pos_of_score_pos
      unfold mkScore
      linarith
  · push_neg at hScase
    have hS0 : sumX m k x = 0 := by
      have hlt : sumX m k x > -1 := by
        have hP := prodZ_le_one m k x
        unfold mkScore at hscore
        linarith
      obtain ⟨t, ht⟩ := sumX_even m k x
      omega
    have ht : (Xfalse m k x).card = m := by
      rw [hS0] at hSform
      rw [hcardF]
      omega
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq (le_of_eq ht.symm)
    refine ⟨Zall m k ∪ B.image (xcoord m k), ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint]
      · rw [card_Zall, Finset.card_image_of_injective _ (xcoord_injective m k), hBcard]
      · rw [Finset.disjoint_left]
        intro i hiZ hiI
        rw [mem_Zall_iff] at hiZ
        obtain ⟨j, hj⟩ := hiZ
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hiI
        have h1 : ((xcoord m k a : Fin (m + m + k)) : ℕ) = (a : ℕ) := by simp [xcoord]
        have h2 : ((zcoord m k j : Fin (m + m + k)) : ℕ) = m + m + (j : ℕ) := by simp [zcoord]
        have := congrArg (fun t : Fin (m + m + k) => (t : ℕ)) hj
        simp only [h1, h2] at this
        have := a.isLt
        omega
    · intro w hw
      have hBw : ∀ i ∈ B, w (xcoord m k i) = false := by
        intro i hi
        have hmem : xcoord m k i ∈ Zall m k ∪ B.image (xcoord m k) :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
        rw [hw _ hmem]
        exact (mem_Xfalse m k x i).mp (hBsub hi)
      have hbound := nonneg_sumX_of_fixed_pos m k w B hBw hBcard
      have hPw : prodZ m k w = prodZ m k x := by
        apply prodZ_eq_of_fixed
        intro j
        have hmem : zcoord m k j ∈ Zall m k ∪ B.image (xcoord m k) :=
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
        rw [← hw _ hmem]
      apply fmk_eq_pos_of_score_pos
      unfold mkScore at hscore ⊢
      rw [hPw]
      linarith

/-- **(4) 充分方向**：`r = k+m` 精确重构两个干净类别。 -/
theorem c2_recon_order_suffices (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    ReconstructsC2 m k (k + m) (WposK m k) ∧ ReconstructsC2 m k (k + m) (WnegK m k) := by
  constructor
  · intro x
    constructor
    · intro hx
      by_contra hnot
      have hneg : fmk m k x = -1 := by
        rcases fmk_eq_one_or_neg_one m k x with h | h
        · exact absurd h hnot
        · exact h
      obtain ⟨J, hJcard, hforce⟩ := exists_force_neg m k hm hk x hneg
      have hxout : x ∉ MathlibEnv.Track5b.LocReconSet (WposK m k) (winSet m k (k + m)) := by
        rw [c2_recon_excl_cert]
        refine ⟨J, hJcard, fun w hwW => ?_⟩
        have hw1 : fmk m k w = 1 := hwW
        by_contra hcon
        push_neg at hcon
        have hfw : fmk m k w = -1 := hforce w (fun i hi => (hcon i hi).symm)
        rw [hfw] at hw1
        norm_num at hw1
      exact hxout hx
    · intro hx
      exact MathlibEnv.Track5b.loc_moore_extensive _ _ _ hx
  · intro x
    constructor
    · intro hx
      by_contra hnot
      have hpos : fmk m k x = 1 := by
        rcases fmk_eq_one_or_neg_one m k x with h | h
        · exact h
        · exact absurd h hnot
      obtain ⟨J, hJcard, hforce⟩ := exists_force_pos m k hm hk x hpos
      have hxout : x ∉ MathlibEnv.Track5b.LocReconSet (WnegK m k) (winSet m k (k + m)) := by
        rw [c2_recon_excl_cert]
        refine ⟨J, hJcard, fun w hwW => ?_⟩
        have hw1 : fmk m k w = -1 := hwW
        by_contra hcon
        push_neg at hcon
        have hfw : fmk m k w = 1 := hforce w (fun i hi => (hcon i hi).symm)
        rw [hfw] at hw1
        norm_num at hw1
      exact hxout hx
    · intro hx
      exact MathlibEnv.Track5b.loc_moore_extensive _ _ _ hx

/-! ### 8.2 极小性：`k+m-1` 阶不够（打平点必须固定全部 `Z` 加 `m` 张同向票） -/

/-- 有限个 `signBit` 之积仍是 `±1`。 -/
theorem prod_signBit_pm_on {ι : Type*} (s : Finset ι) (f : ι → Bool) :
    (∏ i ∈ s, signBit (f i)) = 1 ∨ (∏ i ∈ s, signBit (f i)) = -1 := by
  have h : (∏ i ∈ s, signBit (f i)) * (∏ i ∈ s, signBit (f i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun i _ => signBit_mul_self (f i))
  exact (mul_self_eq_one_iff.mp h)

/-- 打平基点在 `JX` 上固定、其余 X 票取 `-1` 时的 `sumX`：`2p - 2m`。 -/
theorem sumX_tie_free_true (m k : ℕ) (JX : Finset (Fin (m + m))) (z : Cube k) :
    sumX m k (mkComb m k (fun i => if i ∈ JX then aTie m i else true) z) =
      2 * (((JX.filter (fun i => aTie m i = false)).card : ℤ)) - 2 * (m : ℤ) := by
  rw [sumX]
  simp only [mkComb_xcoord]
  have hpt : ∀ i : Fin (m + m),
      signBit ((fun i => if i ∈ JX then aTie m i else true) i)
        = (if i ∈ JX then signBit (aTie m i) else (-1 : ℤ)) := by
    intro i
    by_cases h : i ∈ JX <;> simp [h]
  simp only [hpt]
  set p : ℕ := (JX.filter (fun i => aTie m i = false)).card with hp
  have hA : ∑ i ∈ JX, signBit (aTie m i) = 2 * (p : ℤ) - (JX.card : ℤ) := by
    have hsign : ∀ i : Fin (m + m),
        signBit (aTie m i) = 2 * (if aTie m i = false then (1 : ℤ) else 0) - 1 := by
      intro i
      by_cases h : aTie m i = false
      · simp [h, signBit]
      · have h2 : aTie m i = true := by
          cases hh : aTie m i <;> simp_all
        simp [h2, signBit]
    simp only [hsign]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hboole : (∑ i ∈ JX, (if aTie m i = false then (1 : ℤ) else 0)) = (p : ℤ) := by
      have h := Finset.sum_boole (fun i => aTie m i = false) JX (R := ℤ)
      simpa [p] using h
    rw [hboole]
  have hcomp : ∑ i ∈ Finset.univ \ JX, (-1 : ℤ) = -(((m + m - JX.card : ℕ) : ℤ)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ \ JX).card = m + m - JX.card := by
      have h := Finset.card_sdiff_add_card_eq_card (s := JX) (t := Finset.univ)
        (Finset.subset_univ JX)
      rw [Finset.card_univ, Fintype.card_fin] at h
      omega
    rw [hcard]
    ring
  have hsplit : ∑ i : Fin (m + m), (if i ∈ JX then signBit (aTie m i) else (-1 : ℤ))
      = ∑ i ∈ JX, signBit (aTie m i) + ∑ i ∈ Finset.univ \ JX, (-1 : ℤ) := by
    rw [← Finset.sum_sdiff (s₁ := JX) (s₂ := Finset.univ)
      (f := fun i : Fin (m + m) => (if i ∈ JX then signBit (aTie m i) else (-1 : ℤ)))
      (Finset.subset_univ JX)]
    have h1 : ∑ i ∈ Finset.univ \ JX, (if i ∈ JX then signBit (aTie m i) else (-1 : ℤ))
        = ∑ i ∈ Finset.univ \ JX, (-1 : ℤ) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [if_neg (Finset.mem_sdiff.mp hi).2]
    have h2 : ∑ i ∈ JX, (if i ∈ JX then signBit (aTie m i) else (-1 : ℤ))
        = ∑ i ∈ JX, signBit (aTie m i) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [if_pos hi]
    rw [h1, h2, add_comm]
  rw [hsplit, hA, hcomp]
  have hle : JX.card ≤ m + m := by
    have h := Finset.card_le_card (Finset.subset_univ JX)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h
  rw [Nat.cast_sub hle]
  push_cast
  ring

/-- 打平赋值中取 `+1` 的 X 坐标个数为 `m`。 -/
theorem card_aTie_false (m : ℕ) :
    (Finset.univ.filter (fun i : Fin (m + m) => aTie m i = false)).card = m := by
  have hset : (Finset.univ.filter (fun i : Fin (m + m) => aTie m i = false))
      = Finset.univ.image (Fin.castAdd m) := by
    ext i
    constructor
    · intro hi
      rw [Finset.mem_filter] at hi
      have hdec : aTie m i = false := hi.2
      have hlt : (i : ℕ) < m := by
        by_contra hc
        push_neg at hc
        rw [show aTie m i = true from by simp [aTie, hc]] at hdec
        exact Bool.noConfusion hdec
      refine Finset.mem_image.mpr ⟨⟨(i : ℕ), hlt⟩, Finset.mem_univ _, ?_⟩
      ext
      simp [Fin.castAdd]
    · intro hi
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      show decide (m ≤ ((Fin.castAdd m a : Fin (m + m)) : ℕ)) = false
      have h : ¬ m ≤ ((Fin.castAdd m a : Fin (m + m)) : ℕ) := by
        have hv : ((Fin.castAdd m a : Fin (m + m)) : ℕ) = (a : ℕ) := rfl
        rw [hv]
        exact Nat.not_le.mpr a.isLt
      simp [h]
  rw [hset]
  have hinj : Function.Injective (Fin.castAdd m : Fin m → Fin (m + m)) := by
    intro a b h
    exact Fin.ext (by
      have hv := congrArg (fun t : Fin (m + m) => (t : ℕ)) h
      simpa using hv)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- `Zall` 与 X 坐标的像不相交。 -/
theorem disjoint_Zall_image_xcoord (m k : ℕ) (JX : Finset (Fin (m + m))) :
    Disjoint (Zall m k) (JX.image (xcoord m k)) := by
  rw [Finset.disjoint_left]
  intro i hiZ hiI
  rw [mem_Zall_iff] at hiZ
  obtain ⟨j, hj⟩ := hiZ
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hiI
  have h1 : ((xcoord m k a : Fin (m + m + k)) : ℕ) = (a : ℕ) := by simp [xcoord]
  have h2 : ((zcoord m k j : Fin (m + m + k)) : ℕ) = m + m + (j : ℕ) := by simp [zcoord]
  have := congrArg (fun t : Fin (m + m + k) => (t : ℕ)) hj
  simp only [h1, h2] at this
  have := a.isLt
  omega

/-- 打平基点在任何 `≤ k+m-1` 窗口上都有负类延拓。 -/
theorem tie_recon_neg (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) (zbase : Cube k)
    (J : Finset (Fin (m + m + k))) (hJ : J.card ≤ k + m - 1) :
    ∃ w : Cube (m + m + k), fmk m k w = -1 ∧
      ∀ i ∈ J, w i = mkComb m k (aTie m) zbase i := by
  classical
  set JX : Finset (Fin (m + m)) := Finset.univ.filter (fun i => xcoord m k i ∈ J) with hJX
  set JZ : Finset (Fin k) := Finset.univ.filter (fun j => zcoord m k j ∈ J) with hJZ
  have hp_le : (JX.filter (fun i => aTie m i = false)).card ≤ m := by
    have hsub : JX.filter (fun i => aTie m i = false) ⊆
        Finset.univ.filter (fun i : Fin (m + m) => aTie m i = false) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ i, hi.2⟩
    calc (JX.filter (fun i => aTie m i = false)).card
        ≤ (Finset.univ.filter (fun i : Fin (m + m) => aTie m i = false)).card :=
          Finset.card_le_card hsub
      _ = m := card_aTie_false m
  have hsumXw : ∀ (zw : Cube k),
      sumX m k (mkComb m k (fun i => if i ∈ JX then aTie m i else true) zw)
        = 2 * (((JX.filter (fun i => aTie m i = false)).card : ℤ)) - 2 * (m : ℤ) :=
    fun zw => sumX_tie_free_true m k JX zw
  have hagree : ∀ (zw : Cube k), (∀ c ∈ JZ, zw c = zbase c) →
      (∀ i ∈ J, mkComb m k (fun i => if i ∈ JX then aTie m i else true) zw i
        = mkComb m k (aTie m) zbase i) := by
    intro zw hzw i hi
    rcases coord_cases m k i with ⟨a, rfl⟩ | ⟨c, rfl⟩
    · simp only [mkComb_xcoord]
      have ha : a ∈ JX := by
        rw [hJX]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, hi⟩
      simp [ha]
    · simp only [mkComb_zcoord]
      have hc : c ∈ JZ := by
        rw [hJZ]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, hi⟩
      exact hzw c hc
  by_cases hJZfull : JZ = Finset.univ
  · -- 全部 Z 都被固定
    have hJXbound : JX.card ≤ m - 1 := by
      have hZsub : Zall m k ⊆ J := by
        intro i hi
        rw [mem_Zall_iff] at hi
        obtain ⟨j, rfl⟩ := hi
        have hj : j ∈ JZ := by rw [hJZfull]; exact Finset.mem_univ j
        exact (Finset.mem_filter.mp hj).2
      have hIsub : JX.image (xcoord m k) ⊆ J := by
        intro i hi
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
        exact (Finset.mem_filter.mp ha).2
      have hdisj := disjoint_Zall_image_xcoord m k JX
      have hcard_union : (Zall m k ∪ JX.image (xcoord m k)).card = k + JX.card := by
        rw [Finset.card_union_of_disjoint hdisj, card_Zall,
          Finset.card_image_of_injective _ (xcoord_injective m k)]
      have hle := Finset.card_le_card (Finset.union_subset hZsub hIsub)
      rw [hcard_union] at hle
      omega
    have hp : (JX.filter (fun i => aTie m i = false)).card ≤ m - 1 :=
      le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hJXbound
    refine ⟨mkComb m k (fun i => if i ∈ JX then aTie m i else true) zbase, ?_, ?_⟩
    · have hprod : prodZ m k (mkComb m k (fun i => if i ∈ JX then aTie m i else true) zbase)
          = ∏ j : Fin k, signBit (zbase j) := prodZ_comb m k _ zbase
      apply fmk_eq_neg_of_score_neg
      unfold mkScore
      rw [hsumXw, hprod]
      have hpz : (((JX.filter (fun i => aTie m i = false)).card : ℤ)) ≤ (m : ℤ) - 1 := by
        have h1 : ((JX.filter (fun i => aTie m i = false)).card : ℤ) ≤ ((m - 1 : ℕ) : ℤ) := by
          exact_mod_cast hp
        rw [Nat.cast_sub hm] at h1
        push_cast at h1 ⊢
        linarith
      have hPb : (∏ j : Fin k, signBit (zbase j)) ≤ 1 := by
        rcases prod_signBit_pm_on (Finset.univ) zbase with h | h <;> rw [h] <;> norm_num
      linarith
    · intro i hi
      exact hagree zbase (fun c _ => rfl) i hi
  · -- 存在自由 Z 坐标
    obtain ⟨j0, hj0⟩ : ∃ j0 : Fin k, j0 ∉ JZ := by
      by_contra h
      push_neg at h
      exact hJZfull (Finset.eq_univ_iff_forall.mpr h)
    set s : ℤ := ∏ j ∈ JZ, signBit (zbase j) with hsdef
    have hspm : s = 1 ∨ s = -1 := by
      rw [hsdef]; exact prod_signBit_pm_on JZ zbase
    refine ⟨mkComb m k (fun i => if i ∈ JX then aTie m i else true)
      (fun j => if j ∈ JZ then zbase j else (if j = j0 ∧ s = 1 then true else false)), ?_, ?_⟩
    · have hprod : prodZ m k (mkComb m k (fun i => if i ∈ JX then aTie m i else true)
          (fun j => if j ∈ JZ then zbase j else (if j = j0 ∧ s = 1 then true else false))) = -1 := by
        rw [prodZ_comb]
        rw [show (∏ j : Fin k,
            signBit ((fun j => if j ∈ JZ then zbase j else
              (if j = j0 ∧ s = 1 then true else false)) j))
            = (∏ j ∈ Finset.univ \ JZ,
                signBit ((fun j => if j ∈ JZ then zbase j else
                  (if j = j0 ∧ s = 1 then true else false)) j))
              * (∏ j ∈ JZ, signBit (zbase j)) from by
          rw [← Finset.prod_sdiff (s₁ := JZ) (s₂ := Finset.univ) (Finset.subset_univ JZ)]
          congr 1
          refine Finset.prod_congr rfl (fun j hj => ?_)
          simp [hj]]
        have hJZprod : (∏ j ∈ JZ, signBit (zbase j)) = s := hsdef.symm
        have hfree : (∏ j ∈ Finset.univ \ JZ,
            signBit ((fun j => if j ∈ JZ then zbase j else
              (if j = j0 ∧ s = 1 then true else false)) j)) = -s := by
          have hmem : j0 ∈ Finset.univ \ JZ :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ j0, hj0⟩
          rw [← Finset.mul_prod_erase (f := fun j : Fin k =>
              signBit ((fun j => if j ∈ JZ then zbase j else
                (if j = j0 ∧ s = 1 then true else false)) j))
            (s := Finset.univ \ JZ) (a := j0) hmem]
          have hj0val : signBit ((fun j => if j ∈ JZ then zbase j else
              (if j = j0 ∧ s = 1 then true else false)) j0)
              = (if s = 1 then (-1 : ℤ) else 1) := by
            have : j0 ∉ JZ := hj0
            by_cases hs1 : s = 1 <;> simp [this, hs1]
          have hrest : (∏ j ∈ (Finset.univ \ JZ).erase j0,
              signBit ((fun j => if j ∈ JZ then zbase j else
                (if j = j0 ∧ s = 1 then true else false)) j)) = 1 := by
            refine Finset.prod_eq_one (fun j hj => ?_)
            have hjn : j ∉ JZ := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hj)).2
            have hne : j ≠ j0 := Finset.ne_of_mem_erase hj
            simp [hjn, hne]
          rw [hj0val, hrest]
          rcases hspm with hs1 | hs1
          · rw [if_pos hs1, hs1]; ring
          · rw [if_neg (by rw [hs1]; norm_num), hs1]; ring
        rw [hfree, hJZprod]
        rcases hspm with hs | hs <;> rw [hs] <;> ring
      apply fmk_eq_neg_of_score_neg
      unfold mkScore
      rw [hsumXw, hprod]
      have hpz : (((JX.filter (fun i => aTie m i = false)).card : ℤ)) ≤ (m : ℤ) := by
        exact_mod_cast hp_le
      linarith
    · intro i hi
      refine hagree (fun j => if j ∈ JZ then zbase j else
        (if j = j0 ∧ s = 1 then true else false)) ?_ i hi
      intro c hc
      simp [hc]

/-- **(4) 极小性**：`k+m-1` 阶不能保证两个干净类别的精确重构。 -/
theorem c2_recon_order_fails (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    ¬ (ReconstructsC2 m k (k + m - 1) (WposK m k) ∧
        ReconstructsC2 m k (k + m - 1) (WnegK m k)) := by
  rintro ⟨-, hneg⟩
  have hx0mem : mkComb m k (aTie m) (zPlus k) ∈
      MathlibEnv.Track5b.LocReconSet (WnegK m k) (winSet m k (k + m - 1)) := by
    rw [c2_recon_iff_cert]
    intro J hJ
    obtain ⟨w, hfw, hag⟩ := tie_recon_neg m k hm hk (zPlus k) J hJ
    exact ⟨w, hfw, fun i hi => (hag i hi).symm⟩
  have hx0neg : mkComb m k (aTie m) (zPlus k) ∈ WnegK m k := (hneg _).mp hx0mem
  have hx0pos : fmk m k (mkComb m k (aTie m) (zPlus k)) = 1 := fmk_aTie_zPlus m k
  have : fmk m k (mkComb m k (aTie m) (zPlus k)) = -1 := hx0neg
  rw [hx0pos] at this
  norm_num at this

/-- **(4) 重构门槛**：`r_rec = k+m`（`k+m` 阶精确重构，`k+m-1` 阶不行）。 -/
theorem c2_recon_order (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    ReconstructsC2 m k (k + m) (WposK m k) ∧ ReconstructsC2 m k (k + m) (WnegK m k) ∧
      ¬ (ReconstructsC2 m k (k + m - 1) (WposK m k) ∧
          ReconstructsC2 m k (k + m - 1) (WnegK m k)) :=
  ⟨(c2_recon_order_suffices m k hm hk).1, (c2_recon_order_suffices m k hm hk).2,
    c2_recon_order_fails m k hm hk⟩

end MathlibEnv.V4


