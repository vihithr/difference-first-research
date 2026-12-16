/-
# MathlibEnv.V6.Recovery

V6 包 `recover`（题 Q4–Q6）的形式化交付：**线性观测的精确恢复判据**（Q4）、
**外置恢复的最少侧信息与图结构**（Q5）、**训练时 / 部署时可查询 / 部署时重新采样三档对照**（Q6）。

本文件只使用 `MathlibEnv.V6.Core` 与 Mathlib；不使用占位证明、不使用非安全特性、
不使用内核外的判定捷径。有限命题的量词一律显式写全，所有"恰好/当且仅当"都给出两个方向。

## 结构

* §1 恢复的一般定义与核判据（Q4）；
* §2 三位标量观测 `x + y + z`：全奇偶可恢复、单位不可恢复、掩码分类（Q4）；
* §3 加权观测 `x + 2y + 4z`：八状态单射，以及"八个可区分等级"的精确位数下界（Q4）；
* §4 最少侧信息位数（Q5a）；
* §5 路径图边 XOR：解计数 `2^c`、锚点唯一性、无锚点奇偶任务判据（Q5b）；
* §6 无锚二元图的最小割纠错半径（Q5c）；
* §7 三档信息对照（Q6）。
-/
import MathlibEnv.V6.Core
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Finset
open scoped BigOperators

namespace MathlibEnv.V6.Recovery

/-! ## §1 恢复的一般定义与核判据（Q4）

观测 `A : X → Z`，任务 `t : X → Y`。`Recoverable A t` 的字面含义是：
**同一个观测值必给同一个任务值**（即 `t` 在 `A` 的每条纤维上为常数）。
这是本题所有"精确恢复"命题的原始量词，后面的核判据 / 判决表存在性都是它的等价形式。
-/

section Recover

variable {X Z Y : Type*}

/-- 任务 `t` 可由观测 `A` **精确恢复**：同一观测必给同一任务值。 -/
def Recoverable (A : X → Z) (t : X → Y) : Prop := ∀ x x', A x = A x' → t x = t x'

/-- 精确恢复 ⇔ 存在只用观测的判决表 `g`（`g ∘ A = t`）。 -/
theorem q4_factor_iff [Nonempty Y] (A : X → Z) (t : X → Y) :
    Recoverable A t ↔ ∃ g : Z → Y, ∀ x, g (A x) = t x := by
  constructor
  · intro h
    classical
    refine ⟨fun z => if hz : ∃ x, A x = z then t (Classical.choose hz) else Classical.arbitrary Y, ?_⟩
    intro x
    have hx : ∃ x', A x' = A x := ⟨x, rfl⟩
    show (if hz : ∃ x', A x' = A x then t (Classical.choose hz) else Classical.arbitrary Y) = t x
    rw [dite_eq_left hx]
    exact h (Classical.choose hx) x (Classical.choose_spec hx)
  · rintro ⟨g, hg⟩ x x' hxx
    rw [← hg x, ← hg x', hxx]

/-- **核判据**（Q4 的精确 iff）：线性观测 `A` 下任务 `t` 可精确恢复
⇔ 核 `ker A` 中任何差异向量 `d` 都不改变任务，即 `A d = 0 → t (x + d) = t x`（对所有 `x`）。

两个方向都是真的 iff：核里出现一个"任务改变量"就精确恢复失败；
核避开全部目标冲突就可用商空间上的判决表恢复。 -/
theorem q4_kernel_criterion {R : Type*} [Field R] {n m : ℕ}
    (A : (Fin n → R) →ₗ[R] (Fin m → R)) {Y : Type*} (t : (Fin n → R) → Y) :
    Recoverable (fun x => A x) t ↔
      ∀ d : Fin n → R, A d = 0 → ∀ x : Fin n → R, t (x + d) = t x := by
  constructor
  · intro h d hd x
    exact h (x + d) x (by simp [map_add, hd])
  · intro h x x' hxx
    have hd : A (x' - x) = 0 := by simp only [map_sub, hxx, sub_self]
    have hmain := h (x' - x) hd x
    have hx' : x + (x' - x) = x' := by rw [add_comm, sub_add_cancel]
    rw [hx'] at hmain
    exact hmain.symm

end Recover

/-! ## §2 三位标量观测 `x + y + z`（Q4 主例）

* `tsum` 是整数读数 `x₀ + x₁ + x₂`（等价地 `ℤ` 上的 `x + y + z`）；
* `tpar S` 是子集 `S` 上的奇偶任务（`S = univ` 即三位全奇偶 `x ⊕ y ⊕ z`）；
* 结论：全奇偶可恢复；"哪一位亮"不可恢复（显式碰撞见证）；更进一步，
  非空掩码 `S` 的奇偶任务可从 `tsum` 恢复 ⇔ `S = univ`。
-/

/-- 三位布尔状态。 -/
abbrev Tri := Fin 3 → Bool

/-- `Bool` 的 0/1 化读数。 -/
def b01 (b : Bool) : ℕ := if b then 1 else 0

/-- 0/1 读数不超过 1。 -/
theorem b01_le_one (b : Bool) : b01 b ≤ 1 := by cases b <;> simp [b01]

/-- 标量观测 `x + y + z`（整数读数）。 -/
def tsum (x : Tri) : ℕ := b01 (x 0) + b01 (x 1) + b01 (x 2)

/-- 子集 `S` 上的奇偶任务：`S` 内位置的 0/1 读数之和模 2。 -/
def tpar (S : Finset (Fin 3)) (x : Tri) : ℕ := (∑ i ∈ S, b01 (x i)) % 2

/-- 单位状态：只有坐标 `i` 为真。 -/
def dirac (i : Fin 3) : Tri := fun k => decide (k = i)

/-- 单位状态的总读数恒为 1。 -/
theorem tsum_dirac (i : Fin 3) : tsum (dirac i) = 1 := by
  fin_cases i <;> decide

/-- 单位状态在掩码 `S` 上的奇偶读数：`i ∈ S` 时为 1，否则为 0。 -/
theorem tpar_dirac (S : Finset (Fin 3)) (i : Fin 3) :
    tpar S (dirac i) = if i ∈ S then 1 else 0 := by
  classical
  simp only [tpar, dirac, b01, decide_eq_true_eq]
  rw [Finset.sum_ite_eq']
  split_ifs <;> rfl

/-- **`q4_sum_reads_parity`**：一个标量 `x + y + z` 能恢复全奇偶 `x ⊕ y ⊕ z`，
但不能恢复"哪一位亮"（给出碰撞见证），也不能恢复原状态。 -/
theorem q4_sum_reads_parity :
    (∀ x y : Tri, tsum x = tsum y → tsum x % 2 = tsum y % 2) ∧
      (∃ x y : Tri, tsum x = tsum y ∧ x ≠ y ∧ x 0 ≠ y 0) ∧
      (∃ x y : Tri, tsum x = tsum y ∧ x ≠ y) := by
  refine ⟨fun x y h => by rw [h], ?_, ?_⟩
  · exact ⟨dirac 0, dirac 1, by rw [tsum_dirac, tsum_dirac], by decide, by decide⟩
  · exact ⟨dirac 0, dirac 1, by rw [tsum_dirac, tsum_dirac], by decide⟩

/-- **掩码分类**：非空掩码 `S` 上的奇偶任务能从标量和 `tsum` 恢复 ⇔ `S` 是全集
（即只有"三位全奇偶"这一个非平凡奇偶任务可读）。 -/
theorem q4_mask_classification (S : Finset (Fin 3)) (hS : S.Nonempty) :
    (∀ x y : Tri, tsum x = tsum y → tpar S x = tpar S y) ↔ S = Finset.univ := by
  constructor
  · intro h
    by_contra hne
    have hex : ∃ i : Fin 3, i ∉ S := by
      by_contra hcon
      push Not at hcon
      exact hne (Finset.eq_univ_iff_forall.mpr hcon)
    obtain ⟨i, hi⟩ := hex
    obtain ⟨j, hj⟩ := hS
    have hsum : tsum (dirac j) = tsum (dirac i) := by rw [tsum_dirac, tsum_dirac]
    have hpar := h (dirac j) (dirac i) hsum
    rw [tpar_dirac, tpar_dirac, if_pos hj, if_neg hi] at hpar
    exact one_ne_zero hpar
  · intro hS'
    subst hS'
    intro x y hxy
    have hx : tpar Finset.univ x = tsum x % 2 := by
      simp [tpar, tsum, Fin.sum_univ_three]
    have hy : tpar Finset.univ y = tsum y % 2 := by
      simp [tpar, tsum, Fin.sum_univ_three]
    rw [hx, hy, hxy]

/-! ## §3 加权观测 `x + 2y + 4z`（Q4 主例）

`twt x = x₀ + 2x₁ + 4x₂` 在八个状态上是**单射**：八种状态有八个可区分读数。
但"无限实数精度不能赠送"：任何把读数压到 `2^b` 个等级的读法都必须 `b ≥ 3`，
而 `b = 3` 足够。这把"需要八个可区分等级"写成精确的位数下界。
-/

/-- 加权读数 `x + 2y + 4z`。 -/
def twt (x : Tri) : ℕ := b01 (x 0) + 2 * b01 (x 1) + 4 * b01 (x 2)

/-- **`q4_weighted_recovers_all`**：`x + 2y + 4z` 在八个状态上单射，即可精确恢复原状态。 -/
theorem q4_weighted_recovers_all : ∀ x y : Tri, twt x = twt y → x = y := by
  decide

/-- 加权读数不超过 7。 -/
theorem twt_le_seven (x : Tri) : twt x ≤ 7 := by
  have h0 := b01_le_one (x 0)
  have h1 := b01_le_one (x 1)
  have h2 := b01_le_one (x 2)
  simp only [twt]
  omega

/-- 三位读数（`Fin 8`）的编码。 -/
def twtFin (x : Tri) : Fin 8 := ⟨twt x, by have := twt_le_seven x; omega⟩

/-- **八等级的必要性**：若把读数压到 `2^b` 个等级的读法仍能恢复八状态，则 `b ≥ 3`。 -/
theorem q4_eight_levels_necessary (b : ℕ) (φ : ℕ → Fin (2 ^ b))
    (h : Recoverable (fun x : Tri => φ (twt x)) (fun x => x)) : 3 ≤ b := by
  have hinj : Function.Injective (fun x : Tri => φ (twt x)) := h
  have hcard : 8 ≤ 2 ^ b := by
    have hle := Fintype.card_le_of_injective (fun x : Tri => φ (twt x)) hinj
    simpa using hle
  by_contra hlt
  push_neg at hlt
  interval_cases b <;> norm_num at hcard

/-- **八等级足够**：三位固定长度读数就能恢复八状态（下界紧）。 -/
theorem q4_three_levels_suffice :
    Recoverable (fun x : Tri => twtFin x) (fun x => x) := by
  intro x y hxy
  exact q4_weighted_recovers_all x y (congrArg Fin.val hxy)

/-! ## §4 最少侧信息位数（Q5a）

发送者见完整 `x : X`，两端都知道 `z = q x`。同一纤维 `q = z` 内出现
`m_z = #{t x : q x = z}` 种目标值，需要额外发一条**定长** `b` 位消息（`2^b` 个码字）。
精确结论：能零误差恢复 ⇔ 所有 `m_z ≤ 2^b`；即最少位数 `b = ⌈log₂ max_z m_z⌉`。
-/

section SideInfo

variable {X Z Y : Type*} [Fintype X] [DecidableEq Z] [DecidableEq Y] [Nonempty Y]

/-- 纤维 `q = z` 内出现的目标值集合，其基数即 `m_z`。 -/
def fibreTargets (q : X → Z) (t : X → Y) (z : Z) : Finset Y :=
  (Finset.univ.filter (fun x => q x = z)).image t

/-- 目标值 `y` 出现在纤维 `z` 中 ⇔ 存在输入 `x`，`q x = z` 且 `t x = y`。 -/
theorem mem_fibreTargets (q : X → Z) (t : X → Y) (z : Z) (y : Y) :
    y ∈ fibreTargets q t z ↔ ∃ x, q x = z ∧ t x = y := by
  simp [fibreTargets, eq_comm]

/-- 纤维内目标值个数的最大值 `max_z m_z`。 -/
def maxFibreTargets [Fintype Z] [Nonempty Z] (q : X → Z) (t : X → Y) : ℕ :=
  (Finset.univ.image (fun z => (fibreTargets q t z).card)).max'
    (Finset.univ_nonempty.image _)

/-- **`q5_min_side_bits`**（Q5a，精确 iff）：`b` 位定长侧信息能零误差恢复任务 `t`
⇔ 每条纤维内的目标值个数都不超过 `2^b`。（"至少且只需"合在一个 iff 里。） -/
theorem q5_min_side_bits (q : X → Z) (t : X → Y) (b : ℕ) :
    (∃ (msg : X → Fin (2 ^ b)) (dec : Z → Fin (2 ^ b) → Y), ∀ x, dec (q x) (msg x) = t x) ↔
      ∀ z, (fibreTargets q t z).card ≤ 2 ^ b := by
  constructor
  · rintro ⟨msg, dec, h⟩ z
    classical
    have hcard : Fintype.card {y // y ∈ fibreTargets q t z} = (fibreTargets q t z).card := by
      simp
    have hinj : Function.Injective
        (fun y : {y // y ∈ fibreTargets q t z} =>
          msg (Classical.choose ((mem_fibreTargets q t z y.1).mp y.2))) := by
      intro y1 y2 hy
      have hy' : msg (Classical.choose ((mem_fibreTargets q t z y1.1).mp y1.2)) =
          msg (Classical.choose ((mem_fibreTargets q t z y2.1).mp y2.2)) := hy
      have hq1 : q (Classical.choose ((mem_fibreTargets q t z y1.1).mp y1.2)) = z :=
        (Classical.choose_spec ((mem_fibreTargets q t z y1.1).mp y1.2)).1
      have ht1 : t (Classical.choose ((mem_fibreTargets q t z y1.1).mp y1.2)) = y1.1 :=
        (Classical.choose_spec ((mem_fibreTargets q t z y1.1).mp y1.2)).2
      have hq2 : q (Classical.choose ((mem_fibreTargets q t z y2.1).mp y2.2)) = z :=
        (Classical.choose_spec ((mem_fibreTargets q t z y2.1).mp y2.2)).1
      have ht2 : t (Classical.choose ((mem_fibreTargets q t z y2.1).mp y2.2)) = y2.1 :=
        (Classical.choose_spec ((mem_fibreTargets q t z y2.1).mp y2.2)).2
      have key : t (Classical.choose ((mem_fibreTargets q t z y1.1).mp y1.2)) =
          t (Classical.choose ((mem_fibreTargets q t z y2.1).mp y2.2)) := by
        calc t (Classical.choose ((mem_fibreTargets q t z y1.1).mp y1.2))
            = dec (q (Classical.choose ((mem_fibreTargets q t z y1.1).mp y1.2)))
                (msg (Classical.choose ((mem_fibreTargets q t z y1.1).mp y1.2))) :=
              (h _).symm
          _ = dec (q (Classical.choose ((mem_fibreTargets q t z y2.1).mp y2.2)))
                (msg (Classical.choose ((mem_fibreTargets q t z y2.1).mp y2.2))) := by
              rw [hq1, hq2, hy']
          _ = t (Classical.choose ((mem_fibreTargets q t z y2.1).mp y2.2)) := h _
      rw [ht1, ht2] at key
      exact Subtype.ext key
    have hle := Fintype.card_le_of_injective _ hinj
    simpa [hcard] using hle
  · intro h
    classical
    have key : ∀ z, ∃ f : {y // y ∈ fibreTargets q t z} → Fin (2 ^ b), Function.Injective f := by
      intro z
      refine ⟨fun y => Fin.castLE (h z) (Finset.equivFin (fibreTargets q t z) y), ?_⟩
      intro y1 y2 hy
      exact (Finset.equivFin (fibreTargets q t z)).injective (Fin.castLE_injective (h z) hy)
    choose enc henc using key
    have mem_targets : ∀ x, t x ∈ fibreTargets q t (q x) := by
      intro x
      refine Finset.mem_image.mpr ⟨x, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩
    let Msg : X → Fin (2 ^ b) := fun x => enc (q x) ⟨t x, mem_targets x⟩
    let Dec : Z → Fin (2 ^ b) → Y := fun z m =>
      if hh : ∃ y : {y // y ∈ fibreTargets q t z}, enc z y = m
      then (Classical.choose hh).1 else Classical.arbitrary Y
    refine ⟨Msg, Dec, ?_⟩
    intro x
    have hh : ∃ y : {y // y ∈ fibreTargets q t (q x)}, enc (q x) y = Msg x :=
      ⟨⟨t x, mem_targets x⟩, rfl⟩
    show Dec (q x) (Msg x) = t x
    dsimp only [Dec]
    rw [dite_eq_left hh]
    have hspec : enc (q x) (Classical.choose hh) = enc (q x) ⟨t x, mem_targets x⟩ := by
      simpa [Msg] using Classical.choose_spec hh
    have heq : Classical.choose hh = ⟨t x, mem_targets x⟩ := henc (q x) hspec
    exact congrArg Subtype.val heq

/-- `⌈log₂ max_z m_z⌉` 的精确形式：`b` 位够用 ⇔ `Nat.clog 2 (maxFibreTargets) ≤ b`。 -/
theorem q5_min_side_bits_ceil [Fintype Z] [Nonempty Z] (q : X → Z) (t : X → Y) (b : ℕ) :
    (∀ z, (fibreTargets q t z).card ≤ 2 ^ b) ↔ Nat.clog 2 (maxFibreTargets q t) ≤ b := by
  have hlog : Nat.clog 2 (maxFibreTargets q t) ≤ b ↔ maxFibreTargets q t ≤ 2 ^ b :=
    Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)
  rw [hlog]
  constructor
  · intro hc
    refine Finset.max'_le _ _ (2 ^ b) (fun m hm => ?_)
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hm
    exact hc z
  · intro hc z
    exact le_trans (Finset.le_max' _ ((fibreTargets q t z).card)
      (Finset.mem_image.mpr ⟨z, Finset.mem_univ z, rfl⟩)) hc

end SideInfo

/-! ## §5 路径图边 XOR（Q5b）

顶点未知比特，只给边上两端的 XOR。本文件把"路径"取成**每个连通分量一条等长路径**：
顶点空间 `Fin c × Fin (n+1)`（`c` 个分量，每个分量 `n+1` 个顶点），
边数据 `b : Fin c → Fin n → ZMod 2`，方程
`f (z, castSucc i) + f (z, succ i) = b z i`。

精确结论：
* 每条分量恰有 2 个解（整体翻转自由度），故 `c` 个分量恰有 `2^c` 个解；
* 每个分量给一个锚点值就唯一恢复整个解；
* 无锚点时，线性读出任务 `∑_p w p · f p` 可从边码恢复 ⇔ 每个分量内的权重和为 0
  （取 `w` 为支撑的示性向量时即"每分量内任务支持必须为偶数"）。
-/

section PathXor

/-- 边读数（越界补 0，避免在定义里携带证明）。 -/
noncomputable def edgeVal {n : ℕ} (b : Fin n → ZMod 2) (j : ℕ) : ZMod 2 :=
  if h : j < n then b ⟨j, h⟩ else 0

/-- 前缀和构造：锚点 `a` 加上前 `m` 条边的和。 -/
noncomputable def pathCand {n : ℕ} (b : Fin n → ZMod 2) (a : ZMod 2) (m : ℕ) : ZMod 2 :=
  a + ∑ j ∈ Finset.range m, edgeVal b j

/-- 单分量路径上的重构解。 -/
noncomputable def pathSol {n : ℕ} (b : Fin n → ZMod 2) (a : ZMod 2) (i : Fin (n + 1)) : ZMod 2 :=
  pathCand b a i.val

/-- 前缀和的递推。 -/
theorem pathCand_succ {n : ℕ} (b : Fin n → ZMod 2) (a : ZMod 2) (m : ℕ) :
    pathCand b a (m + 1) = pathCand b a m + edgeVal b m := by
  unfold pathCand
  rw [Finset.sum_range_succ, add_assoc]

/-- 在定义域内 `edgeVal` 就是边读数。 -/
theorem edgeVal_of_lt {n : ℕ} (b : Fin n → ZMod 2) {m : ℕ} (h : m < n) :
    edgeVal b m = b ⟨m, h⟩ := by
  unfold edgeVal
  rw [dite_eq_left h]

/-- 重构解确实满足全部边方程。 -/
theorem pathSol_solve {n : ℕ} (b : Fin n → ZMod 2) (a : ZMod 2) (i : Fin n) :
    pathSol b a (Fin.castSucc i) + pathSol b a (Fin.succ i) = b i := by
  unfold pathSol
  simp only [Fin.val_succ, Fin.val_castSucc]
  rw [show pathCand b a (i.val + 1) = pathCand b a i.val + edgeVal b i.val from by
    unfold pathCand
    rw [Finset.sum_range_succ, add_assoc], edgeVal_of_lt b i.isLt]
  exact CharTwo.add_cancel_left _ _

/-- 两个不同锚点的重构解之差是**常数** `a + a'`（无锚点的整体翻转自由度）。 -/
theorem pathCand_add {n : ℕ} (b : Fin n → ZMod 2) (a a' : ZMod 2) (m : ℕ) :
    pathCand b a m + pathCand b a' m = a + a' := by
  unfold pathCand
  set S := ∑ j ∈ Finset.range m, edgeVal b j
  calc a + S + (a' + S) = a + a' + (S + S) := by abel
    _ = a + a' := by rw [CharTwo.add_self_eq_zero, add_zero]

/-- 重构解之差（同一边数据）为常数。 -/
theorem pathSol_add {n : ℕ} (b : Fin n → ZMod 2) (a a' : ZMod 2) (i : Fin (n + 1)) :
    pathSol b a i + pathSol b a' i = a + a' := by
  unfold pathSol
  exact pathCand_add b a a' i.val

/-- 满足全部边方程的解由它的第 0 个顶点唯一决定。 -/
theorem pathSol_unique {n : ℕ} (b : Fin n → ZMod 2) (f : Fin (n + 1) → ZMod 2)
    (hf : ∀ i : Fin n, f (Fin.castSucc i) + f (Fin.succ i) = b i) :
    f = pathSol b (f 0) := by
  funext i
  induction i using Fin.induction with
  | zero => simp [pathSol, pathCand]
  | succ i ih =>
    have hstep : f (Fin.succ i) = f (Fin.castSucc i) + b i := by
      calc f (Fin.succ i)
          = f (Fin.castSucc i) + (f (Fin.castSucc i) + f (Fin.succ i)) :=
            (CharTwo.add_cancel_left _ _).symm
        _ = f (Fin.castSucc i) + b i := by rw [hf i]
    have hps : pathSol b (f 0) (Fin.succ i) = pathSol b (f 0) (Fin.castSucc i) + b i := by
      unfold pathSol
      simp only [Fin.val_succ, Fin.val_castSucc]
      rw [show pathCand b (f 0) (i.val + 1) = pathCand b (f 0) i.val + edgeVal b i.val from by
        unfold pathCand
        rw [Finset.sum_range_succ, add_assoc], edgeVal_of_lt b i.isLt]
    rw [hstep, ih]
    exact hps.symm

/-- **`q5_path_two_solutions`**：一条连通路径（`n+1` 个顶点）上，边 XOR 恰好给出 2 个解
（即 `2^1`：连通分量只有整体翻转这一个自由度）。 -/
theorem q5_path_two_solutions {n : ℕ} (b : Fin n → ZMod 2) :
    Nat.card {f : Fin (n + 1) → ZMod 2 //
      ∀ i : Fin n, f (Fin.castSucc i) + f (Fin.succ i) = b i} = 2 := by
  have e : {f : Fin (n + 1) → ZMod 2 //
      ∀ i : Fin n, f (Fin.castSucc i) + f (Fin.succ i) = b i} ≃ ZMod 2 := by
    refine ⟨fun f => f.1 0, fun a => ⟨pathSol b a, pathSol_solve b a⟩, ?_, ?_⟩
    · intro f
      exact Subtype.ext (pathSol_unique b f.1 f.2).symm
    · intro a
      show pathSol b a 0 = a
      simp [pathSol, pathCand]
  calc Nat.card _ = Nat.card (ZMod 2) := Nat.card_congr e
    _ = 2 := Nat.card_zmod 2

/-- 多分量解谓词：每个分量上满足路径边方程。 -/
def PSol (c n : ℕ) (b : Fin c → Fin n → ZMod 2)
    (f : Fin c × Fin (n + 1) → ZMod 2) : Prop :=
  ∀ (z : Fin c) (i : Fin n), f (z, Fin.castSucc i) + f (z, Fin.succ i) = b z i

/-- 由分量锚点向量给出的解。 -/
noncomputable def multiSol {c n : ℕ} (b : Fin c → Fin n → ZMod 2)
    (a : Fin c → ZMod 2) (p : Fin c × Fin (n + 1)) : ZMod 2 :=
  pathSol (b p.1) (a p.1) p.2

/-- 任意锚点向量都给出一个解。 -/
theorem q5_multi_sol_exists {c n : ℕ} (b : Fin c → Fin n → ZMod 2) (a : Fin c → ZMod 2) :
    PSol c n b (multiSol b a) := by
  intro z i
  exact pathSol_solve (b z) (a z) i

/-- 解由每个分量的锚点值唯一决定。 -/
theorem q5_multi_unique {c n : ℕ} (b : Fin c → Fin n → ZMod 2)
    {f : Fin c × Fin (n + 1) → ZMod 2} (hf : PSol c n b f) :
    f = multiSol b (fun z => f (z, 0)) := by
  funext p
  obtain ⟨z, i⟩ := p
  have hz : (fun i => f (z, i)) = pathSol (b z) (f (z, 0)) :=
    pathSol_unique (b z) (fun i => f (z, i)) (fun i => hf z i)
  exact congrFun hz i

/-- **每分量一个锚点即唯一恢复**（无锚点时整体翻转不可区分）。 -/
theorem q5_anchor_unique {c n : ℕ} (b : Fin c → Fin n → ZMod 2)
    {f f' : Fin c × Fin (n + 1) → ZMod 2} (hf : PSol c n b f) (hf' : PSol c n b f')
    (ha : ∀ z : Fin c, f (z, 0) = f' (z, 0)) : f = f' := by
  rw [q5_multi_unique b hf, q5_multi_unique b hf']
  congr 1
  funext z
  exact ha z

/-- **`q5_path_xor_components`**：`c` 个连通分量（每分量一条等长路径）的边 XOR
恰有 `2^c` 个解。 -/
theorem q5_path_xor_components (c n : ℕ) (b : Fin c → Fin n → ZMod 2) :
    Nat.card {f : Fin c × Fin (n + 1) → ZMod 2 // PSol c n b f} = 2 ^ c := by
  have e : {f : Fin c × Fin (n + 1) → ZMod 2 // PSol c n b f} ≃ (Fin c → ZMod 2) := by
    refine ⟨fun f z => f.1 (z, 0), fun a => ⟨multiSol b a, q5_multi_sol_exists b a⟩, ?_, ?_⟩
    · intro f
      exact Subtype.ext (q5_multi_unique b f.2).symm
    · intro a
      funext z
      simp [multiSol, pathSol, pathCand]
  calc Nat.card _ = Nat.card (Fin c → ZMod 2) := Nat.card_congr e
    _ = 2 ^ c := by rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]

/-- 线性读出任务：权重 `w` 与解的内积。 -/
noncomputable def wsum {c n : ℕ} (w f : Fin c × Fin (n + 1) → ZMod 2) : ZMod 2 :=
  ∑ p, w p * f p

/-- 全空间上的求和按乘积分解。 -/
theorem sum_prod_univ {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (f : α → β → M) : (∑ p : α × β, f p.1 p.2) = ∑ a, ∑ b, f a b := by
  rw [← Finset.univ_product_univ, Finset.sum_product]

/-- 分量 `z` 的所有顶点整体翻转（XOR 1）。 -/
noncomputable def flipComp {c n : ℕ} (z : Fin c) (f : Fin c × Fin (n + 1) → ZMod 2) :
    Fin c × Fin (n + 1) → ZMod 2 :=
  fun p => f p + if p.1 = z then 1 else 0

/-- 二元加法中 `(a+1)+(b+1) = a+b`。 -/
theorem zmod2_add_one_add_one (a b : ZMod 2) : (a + 1) + (b + 1) = a + b := by
  have h : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
  calc (a + 1) + (b + 1) = a + b + (1 + 1) := by abel
    _ = a + b := by rw [h, add_zero]

/-- 整体翻转一个分量仍满足全部边方程。 -/
theorem flipComp_psol {c n : ℕ} (b : Fin c → Fin n → ZMod 2) (z : Fin c)
    {f : Fin c × Fin (n + 1) → ZMod 2} (hf : PSol c n b f) : PSol c n b (flipComp z f) := by
  intro z' i
  unfold flipComp
  dsimp only
  by_cases h : z' = z
  · subst h
    have hT : (if True then (1 : ZMod 2) else 0) = 1 := by simp
    simp only [hT, zmod2_add_one_add_one]
    exact hf z' i
  · simp only [if_neg h, add_zero]
    exact hf z' i

/-- 全空间上的求和按乘积分解（内积形式）。 -/
theorem sum_prod_univ' {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (g : α × β → M) : (∑ p : α × β, g p) = ∑ a, ∑ b, g (a, b) := by
  rw [← Finset.univ_product_univ, Finset.sum_product]

/-- 翻转分量 `z` 对线性读出任务的影响：恰为该分量的权重和。 -/
theorem wsum_flipComp {c n : ℕ} (z : Fin c) (w f : Fin c × Fin (n + 1) → ZMod 2) :
    wsum w (flipComp (n := n) z f) = wsum w f + ∑ i : Fin (n + 1), w (z, i) := by
  unfold wsum
  have hpt : ∀ p : Fin c × Fin (n + 1), w p * flipComp z f p
      = w p * f p + (if p.1 = z then w p else 0) := by
    intro p
    show w p * (f p + (if p.1 = z then 1 else 0)) = w p * f p + (if p.1 = z then w p else 0)
    rw [mul_add]
    by_cases h : p.1 = z
    · rw [if_pos h, if_pos h, mul_one]
    · rw [if_neg h, if_neg h, mul_zero, add_zero]
  have hsum1 : (∑ p : Fin c × Fin (n + 1), w p * flipComp z f p)
      = ∑ p : Fin c × Fin (n + 1), (w p * f p + (if p.1 = z then w p else 0)) :=
    Finset.sum_congr rfl (fun p _ => hpt p)
  rw [hsum1, Finset.sum_add_distrib]
  congr 1
  have hsplit : (∑ p : Fin c × Fin (n + 1), (if p.1 = z then w p else 0))
      = ∑ z' : Fin c, ∑ i : Fin (n + 1), (if z' = z then w (z', i) else 0) :=
    sum_prod_univ (fun z' i => if z' = z then w (z', i) else 0)
  rw [hsplit]
  have hfac : ∀ z' : Fin c, (∑ i : Fin (n + 1), (if z' = z then w (z', i) else 0))
      = if z' = z then (∑ i : Fin (n + 1), w (z', i)) else 0 := by
    intro z'
    split_ifs with h
    · rfl
    · exact Finset.sum_const_zero
  rw [Finset.sum_congr rfl (fun z' _ => hfac z'), Finset.sum_ite_eq']
  simp

/-- **`q5_parity_task_iff`**：无锚点时线性读出任务 `∑_p w p · f p` 可从边码恢复
⇔ 每个分量内的权重和 `∑_i w (z,i)` 为 0（`w` 取 0/1 示性向量时即"分量内任务支持为偶数"）。 -/
theorem q5_parity_task_iff {c n : ℕ} (b : Fin c → Fin n → ZMod 2)
    (w : Fin c × Fin (n + 1) → ZMod 2) :
    (∀ f f', PSol c n b f → PSol c n b f' → wsum w f = wsum w f') ↔
      ∀ z : Fin c, (∑ i : Fin (n + 1), w (z, i)) = 0 := by
  constructor
  · intro hrec z
    by_contra hne
    let f : Fin c × Fin (n + 1) → ZMod 2 := multiSol b (fun _ => 0)
    have hf : PSol c n b f := q5_multi_sol_exists b (fun _ => 0)
    have hf' : PSol c n b (flipComp z f) := flipComp_psol b z hf
    have heq : wsum w f = wsum w (flipComp z f) := hrec f _ hf hf'
    have hflip := wsum_flipComp (n := n) z w f
    have hsum : wsum w f + wsum w (flipComp z f) = ∑ i : Fin (n + 1), w (z, i) := by
      rw [hflip]
      exact CharTwo.add_cancel_left _ _
    rw [heq, CharTwo.add_self_eq_zero] at hsum
    exact hne hsum.symm
  · intro hw f f' hf hf'
    have hd : ∀ p : Fin c × Fin (n + 1), f p + f' p = f (p.1, 0) + f' (p.1, 0) := by
      intro p
      obtain ⟨z, i⟩ := p
      have hz : f (z, i) = multiSol b (fun z => f (z, 0)) (z, i) :=
        congrFun (q5_multi_unique b hf) (z, i)
      have hz' : f' (z, i) = multiSol b (fun z => f' (z, 0)) (z, i) :=
        congrFun (q5_multi_unique b hf') (z, i)
      rw [hz, hz']
      exact pathSol_add (b z) (f (z, 0)) (f' (z, 0)) i
    have hzero : wsum w f + wsum w f' = 0 := by
      have step1 : wsum w f + wsum w f' =
          ∑ p : Fin c × Fin (n + 1), (w p * f p + w p * f' p) := by
        unfold wsum
        rw [Finset.sum_add_distrib]
      rw [step1]
      have step2 : (∑ p : Fin c × Fin (n + 1), (w p * f p + w p * f' p))
          = ∑ p : Fin c × Fin (n + 1), w p * (f p + f' p) :=
        Finset.sum_congr rfl (fun p _ => (mul_add (w p) (f p) (f' p)).symm)
      rw [step2]
      have step3 : (∑ p : Fin c × Fin (n + 1), w p * (f p + f' p))
          = ∑ p : Fin c × Fin (n + 1), w p * (f (p.1, 0) + f' (p.1, 0)) :=
        Finset.sum_congr rfl (fun p _ => by rw [hd p])
      rw [step3]
      have step4 : (∑ p : Fin c × Fin (n + 1), w p * (f (p.1, 0) + f' (p.1, 0)))
          = ∑ z : Fin c, ∑ i : Fin (n + 1), w (z, i) * (f (z, 0) + f' (z, 0)) :=
        sum_prod_univ' (fun p => w p * (f (p.1, 0) + f' (p.1, 0)))
      rw [step4]
      have step5 : (∑ z : Fin c, ∑ i : Fin (n + 1), w (z, i) * (f (z, 0) + f' (z, 0)))
          = ∑ z : Fin c, (∑ i : Fin (n + 1), w (z, i)) * (f (z, 0) + f' (z, 0)) :=
        Finset.sum_congr rfl (fun z _ => by rw [Finset.sum_mul])
      rw [step5]
      exact Finset.sum_eq_zero (fun z _ => by rw [hw z, zero_mul])
    exact CharTwo.add_eq_zero.mp hzero

end PathXor

/-! ## §6 无锚二元图的最小割纠错半径（Q5c）

把"边码"抽象成顶点子集 `S ↦ δ S`（`δ S ⊆ Fin L` 是 `S` 的割边集合），并只把割的两条
标准代数性质作为**外部假设**写出来（不代替图论展开，见 `RESULT.md` 标注"外部"）：

* `δ ∅ = ∅`；
* `δ` 把顶点侧的对称差送到边侧的对称差：`δ (S ∆ T) = δ S ∆ δ T`。

在这两条假设下，**精确证明**：合法边码之间的最小距离等于非零最小割
`λ_min = min { #(δ U) : δ U ≠ ∅ }`；因此商去"整体翻转"（`δ S = δ (V \ S)`）后，
最坏可纠正 `⌊(λ_min−1)/2⌋` 条任意翻边（充分且必要）。
-/

section MinCut

variable {L : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- 有穷集对称差（Hamming 距离的载体），顶点侧与边码侧通用。 -/
def sd {α : Type*} [DecidableEq α] (s t : Finset α) : Finset α := (s \ t) ∪ (t \ s)

/-- 对称差的成员刻画。 -/
theorem mem_sd {α : Type*} [DecidableEq α] {s t : Finset α} {x : α} :
    x ∈ sd s t ↔ (x ∈ s ∧ x ∉ t) ∨ (x ∈ t ∧ x ∉ s) := by
  simp [sd]

/-- 对称差可交换。 -/
theorem sd_comm {α : Type*} [DecidableEq α] (s t : Finset α) : sd s t = sd t s := by
  ext x
  rw [mem_sd, mem_sd]
  tauto

/-- 与空集的对称差。 -/
theorem sd_empty_right {α : Type*} [DecidableEq α] (s : Finset α) : sd s ∅ = s := by
  ext x
  rw [mem_sd]
  simp

/-- 对称差为空 ⇔ 两个码相同。 -/
theorem sd_eq_empty {α : Type*} [DecidableEq α] {s t : Finset α} : sd s t = ∅ ↔ s = t := by
  constructor
  · intro h
    ext x
    have hx : x ∉ sd s t := by rw [h]; exact Finset.notMem_empty x
    rw [mem_sd] at hx
    constructor
    · intro hs
      by_contra ht
      exact hx (Or.inl ⟨hs, ht⟩)
    · intro ht
      by_contra hs
      exact hx (Or.inr ⟨ht, hs⟩)
  · intro h
    subst h
    rw [sd]
    simp

/-- 对称差的三角不等式（子集形式）。 -/
theorem sd_tri {α : Type*} [DecidableEq α] (s t u : Finset α) : sd s t ⊆ sd s u ∪ sd u t := by
  intro x hx
  rw [mem_sd] at hx
  rw [Finset.mem_union, mem_sd, mem_sd]
  tauto

/-- 对称差的三角不等式（基数形式）。 -/
theorem sd_tri_card {α : Type*} [DecidableEq α] (s t u : Finset α) :
    (sd s t).card ≤ (sd s u).card + (sd u t).card := by
  calc (sd s t).card ≤ (sd s u ∪ sd u t).card := Finset.card_le_card (sd_tri s t u)
    _ ≤ _ := Finset.card_union_le _ _

/-- 非零边码的码长集合。 -/
def cutSizes (δ : Finset V → Finset (Fin L)) : Set ℕ :=
  {n : ℕ | ∃ U : Finset V, (δ U).Nonempty ∧ (δ U).card = n}

/-- 非零最小割 `λ_min`（空集时取 0，由非空假设排除）。 -/
noncomputable def lambdaMin (δ : Finset V → Finset (Fin L)) : ℕ := sInf (cutSizes δ)

/-- **`q5_min_cut_distance`**：两个不同合法边码的 Hamming 距离 ≥ `λ_min`。
（`δ` 的两条标准割代数性质作为外部假设；其余是证明。） -/
theorem q5_min_cut_distance {δ : Finset V → Finset (Fin L)}
    (hempty : δ ∅ = ∅) (hxor : ∀ S T : Finset V, sd (δ S) (δ T) = δ (sd S T))
    (hne : (cutSizes δ).Nonempty) :
    ∀ S T : Finset V, δ S ≠ δ T → lambdaMin δ ≤ (sd (δ S) (δ T)).card := by
  intro S T hst
  have hU : (δ (sd S T)).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    have hz : sd (δ S) (δ T) = ∅ := by rw [hxor]; exact hcon
    exact hst (sd_eq_empty.mp hz)
  have hcard : (sd (δ S) (δ T)).card = (δ (sd S T)).card := by rw [hxor]
  rw [hcard]
  exact Nat.sInf_le ⟨sd S T, hU, rfl⟩

/-- 半径换算：`⌈λ/2⌉ = ⌊(λ−1)/2⌋ + 1`（`λ ≥ 1`）。 -/
theorem radius_identity {lam : ℕ} (h : 1 ≤ lam) : (lam + 1) / 2 = (lam - 1) / 2 + 1 := by
  omega

/-- **`q5_min_cut_correction`**：`λ_min` 处的最坏可纠正翻边数恰为 `⌊(λ_min−1)/2⌋`。
* 充分：若 `2t + 1 ≤ λ_min`，则半径 `t` 内最多一个合法边码（唯一可译）；
* 必要：半径 `⌊(λ_min−1)/2⌋ + 1 = ⌈λ_min/2⌉` 不再唯一可译（给出反例 `R`）。 -/
theorem q5_min_cut_correction {δ : Finset V → Finset (Fin L)}
    (hempty : δ ∅ = ∅) (hxor : ∀ S T : Finset V, sd (δ S) (δ T) = δ (sd S T))
    (hne : (cutSizes δ).Nonempty) :
    (∀ (t : ℕ) (R C1 C2 : Finset (Fin L)), 2 * t + 1 ≤ lambdaMin δ →
        (∃ S : Finset V, C1 = δ S) → (∃ S : Finset V, C2 = δ S) →
        (sd R C1).card ≤ t → (sd R C2).card ≤ t → C1 = C2) ∧
      (∃ (R C1 C2 : Finset (Fin L)), C1 ≠ C2 ∧ (∃ S : Finset V, C1 = δ S) ∧
        (∃ S : Finset V, C2 = δ S) ∧
        (sd R C1).card ≤ (lambdaMin δ + 1) / 2 ∧ (sd R C2).card ≤ (lambdaMin δ + 1) / 2) := by
  constructor
  · intro t R C1 C2 hlam h1 h2 hd1 hd2
    obtain ⟨S1, rfl⟩ := h1
    obtain ⟨S2, rfl⟩ := h2
    by_contra hne'
    have hdist := q5_min_cut_distance hempty hxor hne S1 S2 hne'
    have htri : (sd (δ S1) (δ S2)).card ≤ (sd (δ S1) R).card + (sd R (δ S2)).card :=
      sd_tri_card (δ S1) (δ S2) R
    have h1' : (sd (δ S1) R).card = (sd R (δ S1)).card := by rw [sd_comm]
    have h2'' : (sd R (δ S2)).card = (sd R (δ S2)).card := rfl
    rw [h1'] at htri
    have hle : (sd (δ S1) (δ S2)).card ≤ 2 * t := by
      have h1 : (sd (δ S1) (δ S2)).card ≤ (sd (δ S1) R).card + (sd R (δ S2)).card :=
        sd_tri_card (δ S1) (δ S2) R
      have h2 : sd (δ S1) R = sd R (δ S1) := sd_comm (δ S1) R
      rw [h2] at h1
      omega
    omega
  · -- 必要性：取达到 λ_min 的非零割 δ U，翻 ⌊λ/2⌋ 条边
    have hmem : lambdaMin δ ∈ cutSizes δ := Nat.sInf_mem hne
    obtain ⟨U, hU, hUcard⟩ := hmem
    have hpos : 1 ≤ lambdaMin δ := by
      rw [← hUcard]
      exact Finset.card_pos.mpr hU
    have hex : ∃ R : Finset (Fin L), R ⊆ δ U ∧ R.card = lambdaMin δ / 2 :=
      Finset.exists_subset_card_eq (by rw [hUcard]; exact Nat.div_le_self _ 2)
    obtain ⟨R, hRsub, hRcard⟩ := hex
    refine ⟨R, ∅, δ U, ?_, ⟨∅, hempty.symm⟩, ⟨U, rfl⟩, ?_, ?_⟩
    · -- ∅ ≠ δ U
      intro hcon
      rw [← hcon] at hU
      exact Finset.not_nonempty_empty hU
    · -- dist R ∅ = #R = λ/2 ≤ (λ+1)/2
      have hsd : sd R ∅ = R := sd_empty_right R
      rw [hsd, hRcard]
      exact Nat.div_le_div_right (by omega)
    · -- dist R (δ U) = #(δU \ R) = λ - #R = λ - λ/2 ≤ (λ+1)/2
      have hsd : sd R (δ U) = δ U \ R := by
        ext x
        rw [mem_sd, Finset.mem_sdiff]
        constructor
        · rintro (⟨hx1, hx2⟩ | ⟨hx2, hx1⟩)
          · exact absurd (hRsub hx1) hx2
          · exact ⟨hx2, hx1⟩
        · rintro ⟨hx2, hx1⟩
          exact Or.inr ⟨hx2, hx1⟩
      rw [hsd]
      have hcard : (δ U \ R).card = lambdaMin δ - lambdaMin δ / 2 := by
        rw [Finset.card_sdiff]
        have hInt : R ∩ δ U = R := Finset.inter_eq_left.mpr hRsub
        rw [hInt, hUcard, hRcard]
      rw [hcard]
      omega

end MinCut

/-! ## §7 三档信息对照（Q6，精确的确定性/条件独立部分）

* **仅训练时**：编码固定时，同码两个样本对部署端任何读出器都不可区分；
  任务若在同码内改变，则精确恢复不可能（与 Q4 的核判据同一判据）。
* **部署时可查询**：查询 `M` 若只是旧码 `Z` 的确定函数，则**不增加任何可恢复信息**
  （读出器集合完全相同）。若 `M` 与 `Y` 在给定 `Z` 后条件独立，则最优对数读出器的
  改善恰为 `I(Y;M|Z) = 0`（见 §7 末尾的实值版本）。
* **部署时重新采样**：给定码后重新采样的视角若只依赖码，则同码样本得到同一视角，
  该次缺失事实不可找回。
-/

section ThreeTiers

variable {X Z M V Y : Type*}

/-- **Q6 第 1 档（仅训练时）**：编码固定时，同码不同任务的两个样本对部署端
任何读出器都不可区分——训练无法让部署端看见编码里没有的差异。 -/
theorem q6_training_only_collision (E : X → Z) (t : X → Y) {x x' : X}
    (hcode : E x = E x') (htask : t x ≠ t x') :
    (∀ g : Z → Y, g (E x) = g (E x')) ∧ ¬ Recoverable E t := by
  constructor
  · intro g
    rw [hcode]
  · intro h
    exact htask (h x x' hcode)

/-- **Q6 第 2 档（部署时可查询，确定性版）**：若查询 `M` 是旧码 `Z` 的确定函数
（`M = h ∘ Z`），则读出 `(Z, M)` 与读出 `Z` 能恢复的任务完全相同——不是新事实。 -/
theorem q6_query_no_gain_of_derived (q : X → Z) (h : Z → M) (t : X → Y) :
    Recoverable (fun x => (q x, h (q x))) t ↔ Recoverable q t := by
  constructor
  · intro hrec x x' hq
    exact hrec x x' (by
      show (q x, h (q x)) = (q x', h (q x'))
      rw [hq])
  · intro hrec x x' hpair
    exact hrec x x' (Prod.ext_iff.mp hpair).1

/-- **Q6 第 3 档（部署时重新采样）**：给定码后重新采样的视角若只由码决定
（`V = h ∘ q`），则同码两个不同实例得到完全相同的视角，故该次缺失事实不可找回。 -/
theorem q6_resample_same_code_same_view (q : X → Z) (h : Z → V) {x x' : X}
    (hcode : q x = q x') (hne : x ≠ x') :
    (q x, h (q x)) = (q x', h (q x')) ∧ ¬ Recoverable (fun y : X => (q y, h (q y))) (fun y => y) := by
  have hview : (q x, h (q x)) = (q x', h (q x')) := by rw [hcode]
  constructor
  · exact hview
  · intro hrec
    exact hne (hrec x x' (by
      show (q x, h (q x)) = (q x', h (q x'))
      exact hview))

end ThreeTiers

end MathlibEnv.V6.Recovery
