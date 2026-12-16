/-
# MathlibEnv.V5.Sandwich

Ω4.3-S：任意轮与一批回传的共同首项、共同次项与比值极限。

**状态：本文件目前只有定义与最小值的基本性质（骨架）；主定理
`b_c^(i)(m) = (log₂6/(c−1)+o(1))·m/log₂m` 与比值极限在依赖
`Blocks.lean`（上界构造）与 `LogBounds.lean`（实数分析）落地后追加。**

## 定义（题书 `plan_v5/15` §1、§4）

* 预算 `budget c m = ⌊m^c⌋`；
* `bcStar c m`：任意有限无环时序协议中，实现 `F_m` 且在预算内、回传位数为 `back P` 的
  最小值（`sInf`；不可行时取 0，故渐近陈述只依赖充分大处的行为）；
* `bcOne c m`：同一最小值，但限制在 `OneRound`（恰一批回传）协议族内；
* 由 `One ⊆ Any` 立即得 `bcStar ≤ bcOne`（`bcStar_le_bcOne`）。

不使用 `sorry`/`axiom`/`native_decide`/`unsafe`。
-/
import MathlibEnv.V5.Eliminate
import MathlibEnv.V5.Blocks
import MathlibEnv.V5.IntervalBlocks
import MathlibEnv.V5.LogBounds

open Finset
open scoped BigOperators

namespace MathlibEnv.V5

/-- 双向总预算 `Q_c(m) = ⌊m^c⌋`。 -/
noncomputable def budget (c : ℝ) (m : ℕ) : ℕ := ⌊(m : ℝ) ^ c⌋₊

/-- 任意有限无环时序协议、预算内实现 `F_m`、回传位数取 `b` 的可行集。 -/
def feasibleStar (c : ℝ) (m : ℕ) : Set ℕ :=
  {b : ℕ | ∃ P : Protocol (4 * m), P.Realizes (Fm m) ∧ P.cost ≤ budget c m ∧ P.back = b}

/-- 恰一批回传协议、预算内实现 `F_m`、回传位数取 `b` 的可行集。 -/
def feasibleOne (c : ℝ) (m : ℕ) : Set ℕ :=
  {b : ℕ | ∃ P : Protocol (4 * m), P.OneRound ∧ P.Realizes (Fm m) ∧
    P.cost ≤ budget c m ∧ P.back = b}

/-- `b_c^(*)(m)`：任意轮时的最少回传位数（不可行时按 `sInf ∅ = 0` 补值）。 -/
noncomputable def bcStar (c : ℝ) (m : ℕ) : ℕ := sInf (feasibleStar c m)

/-- `b_c^(1)(m)`：恰一批回传时的最少回传位数（不可行时按 `sInf ∅ = 0` 补值）。 -/
noncomputable def bcOne (c : ℝ) (m : ℕ) : ℕ := sInf (feasibleOne c m)

/-- 一批回传协议也是任意轮协议。 -/
theorem feasibleOne_subset_feasibleStar (c : ℝ) (m : ℕ) :
    feasibleOne c m ⊆ feasibleStar c m := by
  rintro b ⟨P, _, hreal, hcost, rfl⟩
  exact ⟨P, hreal, hcost, rfl⟩

/-- `One ⊆ Any` 的代价：当一批回传的可行集非空时，任意轮的最小值不超过一批回传的最小值。

（不能去掉非空假设：题书 §1 明确禁止把空集的下确界当作零成本协议。） -/
theorem bcStar_le_bcOne_of_nonempty (c : ℝ) (m : ℕ)
    (hne : (feasibleOne c m).Nonempty) : bcStar c m ≤ bcOne c m := by
  rw [bcStar, bcOne]
  have hmem : sInf (feasibleOne c m) ∈ feasibleOne c m := Nat.sInf_mem hne
  exact Nat.sInf_le (feasibleOne_subset_feasibleStar c m hmem)

/-- 可行集的补值行为：`sInf ∅ = 0`（只作记录，主定理不使用空集情形）。 -/
theorem sInf_empty_nat : sInf (∅ : Set ℕ) = 0 := Nat.sInf_eq_zero.mpr (Or.inr rfl)

/-- 可行集元素的直接上界。 -/
theorem bcStar_le_of_mem {c : ℝ} {m : ℕ} {b : ℕ} (h : b ∈ feasibleStar c m) :
    bcStar c m ≤ b := Nat.sInf_le h

/-- 用一条具体协议给出 `bcStar` 的上界。 -/
theorem bcStar_le_of_protocol {c : ℝ} {m : ℕ} (P : Protocol (4 * m))
    (hreal : P.Realizes (Fm m)) (hcost : P.cost ≤ budget c m) :
    bcStar c m ≤ P.back :=
  Nat.sInf_le ⟨P, hreal, hcost, rfl⟩

/-- 一批回传协议给的 `bcOne` 上界。 -/
theorem bcOne_le_of_protocol {c : ℝ} {m : ℕ} (P : Protocol (4 * m))
    (hone : P.OneRound) (hreal : P.Realizes (Fm m)) (hcost : P.cost ≤ budget c m) :
    bcOne c m ≤ P.back :=
  Nat.sInf_le ⟨P, hone, hreal, hcost, rfl⟩

/-- 可行集元素的公共下界即 `bcStar` 的下界（需可行集非空）。 -/
theorem le_bcStar {c : ℝ} {m : ℕ} {N : ℕ} (hne : (feasibleStar c m).Nonempty)
    (hall : ∀ b ∈ feasibleStar c m, N ≤ b) : N ≤ bcStar c m :=
  le_csInf hne hall

/-- 可行集元素的公共下界即 `bcOne` 的下界（需可行集非空）。 -/
theorem le_bcOne {c : ℝ} {m : ℕ} {N : ℕ} (hne : (feasibleOne c m).Nonempty)
    (hall : ∀ b ∈ feasibleOne c m, N ≤ b) : N ≤ bcOne c m :=
  le_csInf hne hall

/-! ## 2. 增长率与预算可行性 -/

/-- `log₂ m` 的平方最终被 `m` 压制（用于吸收常数项损失）。 -/
theorem eventually_logb_sq_le :
    ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m → 2 * (Real.logb 2 (m : ℝ)) ^ 2 ≤ (m : ℝ) := by
  have h : (fun x : ℝ => Real.log x ^ (2 : ℝ)) =o[Filter.atTop]
      (fun x : ℝ => x ^ (1 : ℝ)) :=
    isLittleO_log_rpow_rpow_atTop 2 one_pos
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      Real.log x * Real.log x ≤ ((Real.log 2) ^ 2 / 2) * x := by
    have hb := h.bound (show (0 : ℝ) < (Real.log 2) ^ 2 / 2 by positivity)
    filter_upwards [hb, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hxn : ‖x ^ (1 : ℝ)‖ = x := by
      rw [Real.rpow_one, Real.norm_of_nonneg (by linarith)]
    rw [hxn] at hx
    rw [Real.rpow_two] at hx
    rw [Real.norm_of_nonneg (by positivity), pow_two] at hx
    exact hx
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max (Nat.ceil X) 2, fun m hm => ?_⟩
  have hm2 : 2 ≤ m := le_trans (le_max_right _ _) hm
  have hmX : X ≤ (m : ℝ) := by
    have h1 : (Nat.ceil X : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) hm
    have h2 : X ≤ (Nat.ceil X : ℝ) := Nat.le_ceil X
    linarith
  have h1 := hX (m : ℝ) hmX
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlogb : Real.logb 2 (m : ℝ) = Real.log (m : ℝ) / Real.log 2 := rfl
  rw [hlogb]
  have hsq : (Real.log (m : ℝ) / Real.log 2) ^ 2
      = Real.log (m : ℝ) * Real.log (m : ℝ) / (Real.log 2) ^ 2 := by
    rw [div_pow, pow_two, pow_two]
  rw [hsq]
  have h2 : 2 * (Real.log (m : ℝ) * Real.log (m : ℝ) / (Real.log 2) ^ 2)
      ≤ 2 * (((Real.log 2) ^ 2 / 2) * (m : ℝ) / (Real.log 2) ^ 2) := by
    gcongr
  calc 2 * (Real.log (m : ℝ) * Real.log (m : ℝ) / (Real.log 2) ^ 2)
      ≤ 2 * (((Real.log 2) ^ 2 / 2) * (m : ℝ) / (Real.log 2) ^ 2) := h2
    _ = (m : ℝ) := by field_simp

/-- `m^c`（`c > 1`）最终大于 `6m + 2`：单元素分块构造的总成本可行。 -/
theorem eventually_six_m_add_two_le_budget (c : ℝ) (hc : 1 < c) :
    ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m → 6 * m + 2 ≤ budget c m := by
  set a : ℝ := c - 1 with ha
  have hapos : 0 < a := by rw [ha]; linarith
  have htop : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ a) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hapos).comp tendsto_natCast_atTop_atTop
  obtain ⟨m0, hm0⟩ :=
    Filter.eventually_atTop.mp (htop.eventually (Filter.eventually_ge_atTop (7 : ℝ)))
  refine ⟨max m0 2, fun m hm => ?_⟩
  have hm2 : 2 ≤ m := le_trans (le_max_right _ _) hm
  have hm0' : m0 ≤ m := le_trans (le_max_left _ _) hm
  have hpow : (7 : ℝ) ≤ (m : ℝ) ^ a := hm0 m hm0'
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hc' : c = 1 + a := by rw [ha]; ring
  have hsplit : (m : ℝ) ^ c = (m : ℝ) * (m : ℝ) ^ a := by
    rw [hc', Real.rpow_add hmpos, Real.rpow_one]
  have hcast : ((6 * m + 2 : ℕ) : ℝ) ≤ (m : ℝ) ^ c := by
    rw [hsplit]
    have h6 : ((6 * m + 2 : ℕ) : ℝ) = 6 * (m : ℝ) + 2 := by push_cast; ring
    rw [h6]
    calc 6 * (m : ℝ) + 2 ≤ 6 * (m : ℝ) + (m : ℝ) := by
          have h2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
          linarith
      _ = 7 * (m : ℝ) := by ring
      _ ≤ (m : ℝ) * (m : ℝ) ^ a := by
          calc 7 * (m : ℝ) = (m : ℝ) * 7 := by ring
            _ ≤ (m : ℝ) * (m : ℝ) ^ a :=
                mul_le_mul_of_nonneg_left hpow (le_of_lt hmpos)
  exact Nat.le_floor hcast

/-- 单元素分块的 `ForwardTerms`：恰为 `4m`。 -/
theorem ForwardTerms_singletons (m : ℕ) :
    (intervalBlocks m 1 one_pos).ForwardTerms (intervalBlocks m 1 one_pos) = 4 * m := by
  have hk : (intervalBlocks m 1 one_pos).k = m := by
    rw [intervalBlocks_k]; omega
  have hsize : ∀ i : Fin (intervalBlocks m 1 one_pos).k,
      ((intervalBlocks m 1 one_pos).blk i).card = 1 := by
    intro i
    have h1 : ((intervalBlocks m 1 one_pos).blk i).card ≤ 1 :=
      intervalBlocks_blockSize_le m 1 one_pos i
    have h2 : 0 < ((intervalBlocks m 1 one_pos).blk i).card :=
      Finset.card_pos.mpr ((intervalBlocks m 1 one_pos).nonempty i)
    omega
  simp only [Blocks.ForwardTerms, hsize, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, hk]
  ring

/-- 单元素分块：对充分大的 `m`，恰一批回传的可行集非空。 -/
theorem feasibleOne_nonempty_of_budget (c : ℝ) (hc : 1 < c) :
    ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m → (feasibleOne c m).Nonempty := by
  obtain ⟨m0, hm0⟩ := eventually_six_m_add_two_le_budget c hc
  refine ⟨max m0 1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hbudget : 6 * m + 2 ≤ budget c m := hm0 m (le_trans (le_max_left _ _) hm)
  have hpos : 0 < (1 : ℕ) := one_pos
  let I : Blocks m := intervalBlocks m 1 hpos
  have hk : I.k = m := by
    show (intervalBlocks m 1 hpos).k = m
    rw [intervalBlocks_k]; omega
  have hft : I.ForwardTerms I = 4 * m := ForwardTerms_singletons m
  obtain ⟨P, hone, hreal, hback, hfwd, hlast⟩ := fm_one_upper hm1 I I
  refine ⟨P.back, P, hone, hreal, ?_, rfl⟩
  have hcost : P.cost = P.forward + P.back := rfl
  have hback' : P.back = I.k + I.k := hback
  rw [hcost, hfwd, hback', hft, hk]
  omega

/-! ## 3. 整数下界到实数二项和 -/

/-- `fm_any_lower` 的实数形式：整数二项和直接与 `3^m(2^m−1)` 的实数值比较。 -/
theorem fm_any_lower_real {m Q : ℕ} (hm : 1 ≤ m) (P : Protocol (4 * m))
    (hP : P.Realizes (Fm m)) (hc : P.cost ≤ Q) :
    (3 : ℝ) ^ m * ((2 : ℝ) ^ m - 1) ≤
      ∑ j ∈ Finset.range (P.back + 2), ((4 * m + Q).choose j : ℝ) := by
  have hnat := fm_any_lower (m := m) (Q := Q) hm P hP hc
  have h2 : ((2 ^ m - 1 : ℕ) : ℝ) = (2 : ℝ) ^ m - 1 := by
    rw [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow]
    norm_num
  have hL : ((3 ^ m * (2 ^ m - 1) : ℕ) : ℝ) = (3 : ℝ) ^ m * ((2 : ℝ) ^ m - 1) := by
    rw [Nat.cast_mul, Nat.cast_pow, h2]
    norm_num
  rw [← hL, ← Nat.cast_sum]
  exact_mod_cast hnat

/-! ## 4. 任意轮下界（Ω4.3-L 接入实数分析） -/

/-- `x ≤ k` 且 `k` 为整数时给出 `x - 1` 的下取整不超过 `k`。 -/
theorem le_ceil_of_lt_add_one {a : ℝ} {n : ℕ} (h : (n : ℝ) < a + 1) : n ≤ Nat.ceil a := by
  by_contra hc
  push_neg at hc
  have hle : Nat.ceil a ≤ n - 1 := by omega
  have ha : a ≤ ((n - 1 : ℕ) : ℝ) := (Nat.ceil_le (α := ℝ)).mp hle
  have hn : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
    have hn1 : 1 ≤ n := by omega
    rw [Nat.cast_sub hn1]
    norm_num
  linarith

/-- **Ω4.3-S 下界**：任意回合的最少回传位数最终满足 `hm/D - C m/L²` 的下界。 -/
theorem bcStar_lower {c : ℝ} (hc : 1 < c) :
    ∃ C : ℝ, 0 < C ∧ ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
      (Real.logb 2 6 /
          ((c - 1) * Real.logb 2 (m : ℝ) + Real.logb 2 (Real.logb 2 (m : ℝ)))
        - C / (Real.logb 2 (m : ℝ)) ^ 2) * (m : ℝ) ≤ (bcStar c m : ℝ) := by
  obtain ⟨K, C0, m0L, hK, hC0, hbin⟩ := lower_from_binomial hc
  obtain ⟨m0F, hF⟩ := feasibleOne_nonempty_of_budget c hc
  obtain ⟨m0G, hG⟩ := eventually_logb_sq_le
  refine ⟨C0 + 1, by linarith, max (max (max m0L m0F) m0G) 2, fun m hm => ?_⟩
  have hmL : m0L ≤ m :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hm
  have hmF : m0F ≤ m :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hm
  have hmG : m0G ≤ m :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm2 : 2 ≤ m := le_trans (le_max_right _ _) hm
  have hm1 : 1 ≤ m := by omega
  have hmL2 : 2 * (Real.logb 2 (m : ℝ)) ^ 2 ≤ (m : ℝ) := hG m hmG
  set L : ℝ := Real.logb 2 (m : ℝ) with hLdef
  set D : ℝ := (c - 1) * L + Real.logb 2 L with hDdef
  set x : ℝ := (Real.logb 2 6 / D - C0 / L ^ 2) * (m : ℝ) with hxdef
  have hne : (feasibleStar c m).Nonempty :=
    (hF m hmF).mono (feasibleOne_subset_feasibleStar c m)
  have hall : ∀ b ∈ feasibleStar c m, ⌊x - 1⌋₊ ≤ b := by
    rintro b ⟨P, hreal, hcost, hback⟩
    have hk1 : 1 ≤ b + 1 := Nat.succ_le_succ (Nat.zero_le b)
    have hNle : ((4 * m + budget c m : ℕ) : ℝ) ≤ (m : ℝ) ^ c + 4 * (m : ℝ) := by
      have hfloor : (budget c m : ℝ) ≤ (m : ℝ) ^ c := Nat.floor_le (by positivity)
      have : ((4 * m + budget c m : ℕ) : ℝ) = 4 * (m : ℝ) + (budget c m : ℝ) := by push_cast; ring
      rw [this]; linarith
    have hmain : (3 : ℝ) ^ m * ((2 : ℝ) ^ m - 1) ≤
        ∑ j ∈ Finset.range ((b + 1) + 1), (((4 * m + budget c m).choose j) : ℝ) := by
      have := fm_any_lower_real hm1 P hreal hcost
      rwa [hback] at this
    have hxle : x ≤ ((b + 1 : ℕ) : ℝ) := hbin m (b + 1) (4 * m + budget c m) hmL hk1
      hmain hNle
    have hfloor : ⌊x - 1⌋₊ ≤ b := by
      have h1 : ⌊x - 1⌋₊ ≤ ⌊((b + 1 : ℕ) : ℝ) - 1⌋₊ := Nat.floor_mono (by linarith)
      have h2 : ⌊((b + 1 : ℕ) : ℝ) - 1⌋₊ = b := by
        have : ((b + 1 : ℕ) : ℝ) - 1 = (b : ℝ) := by push_cast; ring
        rw [this, Nat.floor_natCast]
      linarith [h1, h2]
    exact hfloor
  have hb := le_bcStar hne hall
  have hfloorle : x - 2 ≤ ((⌊x - 1⌋₊ : ℕ) : ℝ) := by
    have h := Nat.lt_floor_add_one (x - 1)
    have : ((⌊x - 1⌋₊ : ℕ) : ℝ) > x - 2 := by
      have h2 : ((⌊x - 1⌋₊ : ℕ) : ℝ) > (x - 1) - 1 := by linarith
      linarith
    linarith
  have hxc : x - 2 ≤ (bcStar c m : ℝ) := by
    have : ((⌊x - 1⌋₊ : ℕ) : ℝ) ≤ (bcStar c m : ℝ) := by exact_mod_cast hb
    linarith
  have hmL2' : 2 ≤ (m : ℝ) / L ^ 2 := by
    have hLpos : 0 < L := by
      rw [hLdef]
      exact Real.logb_pos one_lt_two (by exact_mod_cast hm2)
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hfinal : (Real.logb 2 6 / D - (C0 + 1) / L ^ 2) * (m : ℝ) ≤ x - 2 := by
    have : (Real.logb 2 6 / D - (C0 + 1) / L ^ 2) * (m : ℝ)
        = x - (m : ℝ) / L ^ 2 := by
      rw [hxdef]; field_simp; ring
    rw [this]
    have : (m : ℝ) / L ^ 2 ≥ 2 := hmL2'
    linarith
  calc (Real.logb 2 6 / D - (C0 + 1) / L ^ 2) * (m : ℝ) ≤ x - 2 := hfinal
    _ ≤ (bcStar c m : ℝ) := hxc

/-! ## 5. 一批回传上界（Ω4.3-U 接入实数分析） -/

/-- `intervalBlocks` 的块数等于 `⌈m/s⌉`。 -/
theorem intervalK_eq_ceil (m s : ℕ) (hs : 0 < s) :
    intervalK m s = Nat.ceil ((m : ℝ) / (s : ℝ)) := by
  apply le_antisymm
  · -- `intervalK * s ≤ m + s - 1 < m + s`
    have hmul : (intervalK m s : ℝ) * (s : ℝ) ≤ ((m + s - 1 : ℕ) : ℝ) := by
      have h := intervalK_mul_le m s
      exact_mod_cast h
    have hlt : (intervalK m s : ℝ) < (m : ℝ) / (s : ℝ) + 1 := by
      have hs1 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
      have hm1 : 1 ≤ m + s := by omega
      have hcast : ((m + s - 1 : ℕ) : ℝ) < (m : ℝ) + (s : ℝ) := by
        have hc1 : ((m + s - 1 : ℕ) : ℝ) = (m : ℝ) + (s : ℝ) - 1 := by
          rw [Nat.cast_sub hm1]; push_cast; ring
        rw [hc1]; linarith
      have h3 : (intervalK m s : ℝ) * (s : ℝ) < (m : ℝ) + (s : ℝ) := lt_of_le_of_lt hmul hcast
      have h4 : (intervalK m s : ℝ) < ((m : ℝ) + (s : ℝ)) / (s : ℝ) :=
        (lt_div_iff₀ hs1).mpr h3
      have h5 : ((m : ℝ) + (s : ℝ)) / (s : ℝ) = (m : ℝ) / (s : ℝ) + 1 := by
        rw [add_div, div_self (ne_of_gt hs1)]
      linarith
    have := le_ceil_of_lt_add_one hlt
    simpa using this
  · refine (Nat.ceil_le (α := ℝ)).mpr ?_
    have h := intervalK_mul_ge m s hs
    rw [div_le_iff₀ (by exact_mod_cast hs)]
    exact_mod_cast h

/-- `W = η m^{c-1} log₂ m` 最终超过 `3`（于是两种块宽至少为 1）。 -/
theorem eventually_W_three {c : ℝ} (hc : 1 < c) :
    ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
      3 ≤ (c - 1) / (4 * Real.logb 2 6) * (m : ℝ) ^ (c - 1) * Real.logb 2 (m : ℝ) := by
  set a : ℝ := c - 1 with ha
  have hapos : 0 < a := by rw [ha]; linarith
  set η : ℝ := a / (4 * Real.logb 2 6) with hη
  have hηpos : 0 < η := by
    rw [hη]
    have h6 : 0 < Real.logb 2 6 := Real.logb_pos (by norm_num) (by norm_num)
    positivity
  have htop : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ a) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hapos).comp tendsto_natCast_atTop_atTop
  obtain ⟨mA, hmA⟩ :=
    Filter.eventually_atTop.mp (htop.eventually (Filter.eventually_ge_atTop (3 / η)))
  refine ⟨max mA 2, fun m hm => ?_⟩
  have hmA' : mA ≤ m := le_trans (le_max_left _ _) hm
  have hm2 : 2 ≤ m := le_trans (le_max_right _ _) hm
  have hpow : 3 / η ≤ (m : ℝ) ^ a := hmA m hmA'
  have hlog : 1 ≤ Real.logb 2 (m : ℝ) := by
    have hmpos0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hiff := (Real.logb_le_logb (b := 2) (x := (2 : ℝ)) (y := (m : ℝ))
      (by norm_num) (by norm_num) hmpos0).mpr (by exact_mod_cast hm2)
    simpa using hiff
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hW : (c - 1) / (4 * Real.logb 2 6) * (m : ℝ) ^ (c - 1) * Real.logb 2 (m : ℝ)
      = η * (m : ℝ) ^ a * Real.logb 2 (m : ℝ) := by
    rw [hη, ha]
  rw [hW]
  have hpowpos : (0 : ℝ) < (m : ℝ) ^ a := Real.rpow_pos_of_pos hmpos a
  have h1 : η * (3 / η) ≤ η * (m : ℝ) ^ a := by
    exact mul_le_mul_of_nonneg_left hpow (le_of_lt hηpos)
  have h2 : η * (3 / η) = 3 := by field_simp
  calc 3 = η * (3 / η) := h2.symm
    _ ≤ η * (m : ℝ) ^ a := h1
    _ ≤ η * (m : ℝ) ^ a * Real.logb 2 (m : ℝ) := by
        have h3 : η * (m : ℝ) ^ a ≤ η * (m : ℝ) ^ a * Real.logb 2 (m : ℝ) := by
          nlinarith [mul_pos hηpos hpowpos, hlog]
        exact h3

/-- 块大小 ≤ 宽对应的底因子数上界：`ForwardTerms ≤ (k1+k2) * W`。 -/
theorem forwardTerms_le_width {m : ℕ} (I J : Blocks m) {s1 s2 : ℕ}
    (hIsize : ∀ i, (I.blk i).card ≤ s1) (hJsize : ∀ j, (J.blk j).card ≤ s2)
    {W : ℝ} (h3W : (3 : ℝ) ^ s1 ≤ W) (h2W : (2 : ℝ) ^ s2 ≤ W) :
    (I.ForwardTerms J : ℝ) ≤ (I.k + J.k : ℕ) * W := by
  have hsum1 : (∑ i : Fin I.k, 3 ^ (I.blk i).card) ≤ I.k * 3 ^ s1 := by
    have h1 : ∀ i : Fin I.k, 3 ^ (I.blk i).card ≤ 3 ^ s1 := by
      intro i
      exact Nat.pow_le_pow_right (by norm_num) (hIsize i)
    calc (∑ i : Fin I.k, 3 ^ (I.blk i).card) ≤ ∑ _i : Fin I.k, 3 ^ s1 := Finset.sum_le_sum (fun i _ => h1 i)
      _ = I.k * 3 ^ s1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum2 : (∑ j : Fin J.k, (2 ^ (J.blk j).card - 1)) ≤ J.k * (2 ^ s2 - 1) := by
    have h1 : ∀ j : Fin J.k, 2 ^ (J.blk j).card - 1 ≤ 2 ^ s2 - 1 := by
      intro j
      exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (hJsize j)) 1
    calc (∑ j : Fin J.k, (2 ^ (J.blk j).card - 1)) ≤ ∑ _j : Fin J.k, (2 ^ s2 - 1) :=
          Finset.sum_le_sum (fun j _ => h1 j)
      _ = J.k * (2 ^ s2 - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hA : ((∑ i : Fin I.k, 3 ^ (I.blk i).card : ℕ) : ℝ) ≤ (I.k : ℝ) * W := by
    have hcast : ((∑ i : Fin I.k, 3 ^ (I.blk i).card : ℕ) : ℝ) ≤ ((I.k * 3 ^ s1 : ℕ) : ℝ) := by
      exact_mod_cast hsum1
    have h3real : ((3 ^ s1 : ℕ) : ℝ) ≤ W := by
      rw [Nat.cast_pow]; exact h3W
    calc ((∑ i : Fin I.k, 3 ^ (I.blk i).card : ℕ) : ℝ) ≤ ((I.k * 3 ^ s1 : ℕ) : ℝ) := hcast
      _ = (I.k : ℝ) * ((3 ^ s1 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (I.k : ℝ) * W := by
          exact mul_le_mul_of_nonneg_left h3real (by positivity)
  have hB : ((∑ j : Fin J.k, (2 ^ (J.blk j).card - 1) : ℕ) : ℝ) ≤ (J.k : ℝ) * W := by
    have hcast : ((∑ j : Fin J.k, (2 ^ (J.blk j).card - 1) : ℕ) : ℝ)
        ≤ ((J.k * (2 ^ s2 - 1) : ℕ) : ℝ) := by exact_mod_cast hsum2
    have h2real : ((2 ^ s2 - 1 : ℕ) : ℝ) ≤ W := by
      have hN : ((2 ^ s2 - 1 : ℕ) : ℝ) = (2 : ℝ) ^ s2 - 1 := by
        rw [Nat.cast_sub (Nat.one_le_pow s2 2 (by norm_num)), Nat.cast_pow]
        norm_num
      rw [hN]
      linarith [h2W]
    calc ((∑ j : Fin J.k, (2 ^ (J.blk j).card - 1) : ℕ) : ℝ)
        ≤ ((J.k * (2 ^ s2 - 1) : ℕ) : ℝ) := hcast
      _ = (J.k : ℝ) * ((2 ^ s2 - 1 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (J.k : ℝ) * W := mul_le_mul_of_nonneg_left h2real (by positivity)
  rw [Blocks.ForwardTerms, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  calc (∑ i : Fin I.k, ((3 ^ (I.blk i).card : ℕ) : ℝ))
        + ∑ j : Fin J.k, ((2 ^ (J.blk j).card - 1 : ℕ) : ℝ)
      ≤ (I.k : ℝ) * W + (J.k : ℝ) * W := by
        have hA' : (∑ i : Fin I.k, ((3 ^ (I.blk i).card : ℕ) : ℝ)) ≤ (I.k : ℝ) * W := by
          rw [← Nat.cast_sum]; exact hA
        have hB' : (∑ j : Fin J.k, ((2 ^ (J.blk j).card - 1 : ℕ) : ℝ)) ≤ (J.k : ℝ) * W := by
          rw [← Nat.cast_sum]; exact hB
        linarith
    _ = ((I.k + J.k : ℕ) : ℝ) * W := by push_cast; ring

/-- **Ω4.3-S 上界**：一批回传协议即可达到 `hm/D + C m/L²` 的回传位数。 -/
theorem bcOne_upper {c : ℝ} (hc : 1 < c) :
    ∃ C : ℝ, 0 < C ∧ ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
      (bcOne c m : ℝ) ≤
        (Real.logb 2 6 /
            ((c - 1) * Real.logb 2 (m : ℝ) + Real.logb 2 (Real.logb 2 (m : ℝ)))
          + C / (Real.logb 2 (m : ℝ)) ^ 2) * (m : ℝ) := by
  obtain ⟨CU, hCU, m0U, hU⟩ := upper_block_count hc
  obtain ⟨m0B, hB⟩ := budget_ok hc
  obtain ⟨m0W, hW⟩ := eventually_W_three hc
  refine ⟨CU, hCU, max (max (max m0U m0B) m0W) 2, fun m hm => ?_⟩
  have hmU : m0U ≤ m :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hm
  have hmB : m0B ≤ m :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hm
  have hmW : m0W ≤ m :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm2 : 2 ≤ m := le_trans (le_max_right _ _) hm
  have hm1 : 1 ≤ m := by omega
  set L : ℝ := Real.logb 2 (m : ℝ) with hLdef
  set D : ℝ := (c - 1) * L + Real.logb 2 L with hDdef
  set W : ℝ := (c - 1) / (4 * Real.logb 2 6) * (m : ℝ) ^ (c - 1) * L with hWdef
  have hW3 : 3 ≤ W := hW m hmW
  have hWpos : (0 : ℝ) < W := by linarith
  -- 两种块宽均至少为 1
  have hlogW3 : 1 ≤ Real.logb 3 W := by
    have h := (Real.logb_le_logb (b := 3) (x := (3 : ℝ)) (y := W)
      (by norm_num) (by norm_num) hWpos).mpr hW3
    simpa using h
  have hlogW2 : 1 ≤ Real.logb 2 W := by
    have h := (Real.logb_le_logb (b := 2) (x := (2 : ℝ)) (y := W)
      (by norm_num) (by norm_num) hWpos).mpr (by linarith)
    simpa using h
  set s1 : ℕ := Nat.floor (Real.logb 3 W) with hs1def
  set s2 : ℕ := Nat.floor (Real.logb 2 W) with hs2def
  have hs1 : 0 < s1 := by
    have h : 1 ≤ s1 := by
      simpa [hs1def] using Nat.le_floor hlogW3
    omega
  have hs2 : 0 < s2 := by
    have h : 1 ≤ s2 := by
      simpa [hs2def] using Nat.le_floor hlogW2
    omega
  -- 块宽对应的底因子数上界 `3^s1 ≤ W`、`2^s2 ≤ W`
  have h3s : (3 : ℝ) ^ s1 ≤ W := by
    have hle : (s1 : ℝ) ≤ Real.logb 3 W := by
      have := Nat.floor_le (le_trans zero_le_one hlogW3)
      simpa [hs1def] using this
    have hmono : (3 : ℝ) ^ (s1 : ℝ) ≤ (3 : ℝ) ^ Real.logb 3 W :=
      (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 3)).mpr hle
    rw [Real.rpow_logb (by norm_num) (by norm_num) hWpos] at hmono
    rwa [Real.rpow_natCast] at hmono
  have h2s : (2 : ℝ) ^ s2 ≤ W := by
    have hle : (s2 : ℝ) ≤ Real.logb 2 W := by
      have := Nat.floor_le (le_trans zero_le_one hlogW2)
      simpa [hs2def] using this
    have hmono : (2 : ℝ) ^ (s2 : ℝ) ≤ (2 : ℝ) ^ Real.logb 2 W :=
      (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr hle
    rw [Real.rpow_logb (by norm_num) (by norm_num) hWpos] at hmono
    rwa [Real.rpow_natCast] at hmono
  -- 构造分块与协议
  let I : Blocks m := intervalBlocks m s1 hs1
  let J : Blocks m := intervalBlocks m s2 hs2
  have hIk : I.k = Nat.ceil ((m : ℝ) / (s1 : ℝ)) := intervalK_eq_ceil m s1 hs1
  have hJk : J.k = Nat.ceil ((m : ℝ) / (s2 : ℝ)) := intervalK_eq_ceil m s2 hs2
  obtain ⟨P, hone, hreal, hback, hfwd, hlast⟩ := fm_one_upper hm1 I J
  have hsizeI : ∀ i, (I.blk i).card ≤ s1 := fun i => intervalBlocks_blockSize_le m s1 hs1 i
  have hsizeJ : ∀ j, (J.blk j).card ≤ s2 := fun j => intervalBlocks_blockSize_le m s2 hs2 j
  have hFT : ((I.ForwardTerms J : ℕ) : ℝ) ≤ (I.k + J.k : ℕ) * W :=
    forwardTerms_le_width I J hsizeI hsizeJ h3s h2s
  have hback' : P.back = I.k + J.k := by
    have h1 : P.back = I.numBlocks + J.numBlocks := hback
    simpa [Blocks.numBlocks] using h1
  have hcostR : (P.cost : ℝ) ≤
      ((Nat.ceil ((m : ℝ) / (s1 : ℝ)) + Nat.ceil ((m : ℝ) / (s2 : ℝ)) : ℕ) : ℝ) * (W + 1) + 2 := by
    have hcost : (P.cost : ℝ) = (P.forward : ℝ) + (P.back : ℝ) := by
      unfold Protocol.cost; push_cast; ring
    have hfwdR : (P.forward : ℝ) = (I.ForwardTerms J : ℝ) + 2 := by
      rw [hfwd]; push_cast; ring
    have hbackR : (P.back : ℝ) = (I.k : ℝ) + (J.k : ℝ) := by
      rw [hback']; push_cast; ring
    have hkk : (I.k : ℝ) + (J.k : ℝ)
        = ((Nat.ceil ((m : ℝ) / (s1 : ℝ)) + Nat.ceil ((m : ℝ) / (s2 : ℝ)) : ℕ) : ℝ) := by
      rw [hIk, hJk]; push_cast; ring
    rw [hcost, hfwdR, hbackR]
    have h1 : ((I.ForwardTerms J : ℕ) : ℝ) ≤ (I.k : ℝ) * W + (J.k : ℝ) * W := by
      have h2 : (I.k + J.k : ℕ) * W = (I.k : ℝ) * W + (J.k : ℝ) * W := by push_cast; ring
      linarith [hFT, h2]
    have h3 : (I.k : ℝ) + (J.k : ℝ)
        = ((Nat.ceil ((m : ℝ) / (s1 : ℝ)) + Nat.ceil ((m : ℝ) / (s2 : ℝ)) : ℕ) : ℝ) := hkk
    nlinarith [h1, h3, hFT]
  -- 预算可行
  have hBval : ((Nat.ceil ((m : ℝ) / (s1 : ℝ)) + Nat.ceil ((m : ℝ) / (s2 : ℝ)) : ℕ) : ℝ) * (W + 1) + 2
      ≤ (m : ℝ) ^ c := by
    have h := hB m hmB
    dsimp only at h
    exact h
  have hbudget : P.cost ≤ budget c m := by
    refine Nat.le_floor ?_
    exact le_trans hcostR hBval
  have hbc : bcOne c m ≤ P.back := bcOne_le_of_protocol P hone hreal hbudget
  have hUb := hU m hmU
  dsimp only at hUb
  have hbackR2 : (P.back : ℝ)
      = ((Nat.ceil ((m : ℝ) / (s1 : ℝ)) : ℝ) + (Nat.ceil ((m : ℝ) / (s2 : ℝ)) : ℝ)) := by
    have h1 : (P.back : ℝ) = (I.k : ℝ) + (J.k : ℝ) := by
      rw [hback']; push_cast; ring
    rw [h1, hIk, hJk]; try push_cast; try ring
  calc (bcOne c m : ℝ) ≤ (P.back : ℝ) := by exact_mod_cast hbc
    _ = (Nat.ceil ((m : ℝ) / (s1 : ℝ)) : ℝ) + (Nat.ceil ((m : ℝ) / (s2 : ℝ)) : ℝ) := hbackR2
    _ ≤ Real.logb 2 6 * (m : ℝ) / D + CU * (m : ℝ) / L ^ 2 := hUb
    _ = (Real.logb 2 6 / D + CU / L ^ 2) * (m : ℝ) := by field_simp; try ring

/-! ## 6. 主定理：两边夹与比值极限 -/

/-- **Ω4.3-S（主定理）**：对固定 `c > 1`，任意轮与一批回传的最少回传位数都被
`hm/D ± C m/L²` 夹住（`h = log₂6`、`D = (c−1)log₂m + log₂log₂m`、`L = log₂m`）。 -/
theorem sandwich {c : ℝ} (hc : 1 < c) :
    ∃ C : ℝ, 0 < C ∧ ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
      (Real.logb 2 6 /
          ((c - 1) * Real.logb 2 (m : ℝ) + Real.logb 2 (Real.logb 2 (m : ℝ)))
        - C / (Real.logb 2 (m : ℝ)) ^ 2) * (m : ℝ) ≤ (bcStar c m : ℝ) ∧
      (bcOne c m : ℝ) ≤
        (Real.logb 2 6 /
            ((c - 1) * Real.logb 2 (m : ℝ) + Real.logb 2 (Real.logb 2 (m : ℝ)))
          + C / (Real.logb 2 (m : ℝ)) ^ 2) * (m : ℝ) := by
  obtain ⟨C1, hC1, m01, h1⟩ := bcStar_lower hc
  obtain ⟨C2, hC2, m02, h2⟩ := bcOne_upper hc
  refine ⟨max C1 C2, lt_of_lt_of_le hC1 (le_max_left _ _), max m01 m02, fun m hm => ?_⟩
  have hm1 : m01 ≤ m := le_trans (le_max_left _ _) hm
  have hm2 : m02 ≤ m := le_trans (le_max_right _ _) hm
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have hL2 : (0 : ℝ) ≤ (Real.logb 2 (m : ℝ)) ^ 2 := sq_nonneg _
  constructor
  · have hsub : (max C1 C2) / (Real.logb 2 (m : ℝ)) ^ 2 * (m : ℝ)
        ≥ C1 / (Real.logb 2 (m : ℝ)) ^ 2 * (m : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hm0
      apply div_le_div_of_nonneg_right (le_max_left _ _) hL2
    have h := h1 m hm1
    nlinarith [hsub, h]
  · have hsub : (max C1 C2) / (Real.logb 2 (m : ℝ)) ^ 2 * (m : ℝ)
        ≥ C2 / (Real.logb 2 (m : ℝ)) ^ 2 * (m : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hm0
      apply div_le_div_of_nonneg_right (le_max_right _ _) hL2
    have h := h2 m hm2
    nlinarith [hsub, h]

/-- **Ω4.3-S（比值极限）**：`b_c^(1)(m) / b_c^(*)(m) → 1`。 -/
theorem bcRatio_tendsto_one {c : ℝ} (hc : 1 < c) :
    Filter.Tendsto (fun m : ℕ => (bcOne c m : ℝ) / (bcStar c m : ℝ))
      Filter.atTop (nhds 1) := by
  obtain ⟨C, hC, m0, hsand⟩ := sandwich hc
  obtain ⟨m0F, hF⟩ := feasibleOne_nonempty_of_budget c hc
  refine ratio_tendsto_one hc hC ?_ ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (max m0 m0F)] with m hm
    have hmF : m0F ≤ m := le_trans (le_max_right _ _) hm
    have hm0 : m0 ≤ m := le_trans (le_max_left _ _) hm
    have hne : (feasibleOne c m).Nonempty := hF m hmF
    have hle := bcStar_le_bcOne_of_nonempty c m hne
    exact_mod_cast hle
  · filter_upwards [Filter.eventually_ge_atTop m0] with m hm
    exact (hsand m hm).1
  · filter_upwards [Filter.eventually_ge_atTop m0] with m hm
    exact (hsand m hm).2

end MathlibEnv.V5
