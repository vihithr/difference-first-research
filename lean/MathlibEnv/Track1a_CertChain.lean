/-
# MathlibEnv.Track1a_CertChain

主线一（Track 1）T1.1–T1.4 的证书—决策树—信息量链条。

* T1.1 证书版 Kraft 不等式：最小证书成本满足 `∑_{y ∈ im g} 2^{-c_min(y)} ≤ 1`（子立方体不交体积打包）。
* T1.2 三段平均链：`H_P(g(X)) ≤ E[certCost] ≤ E[|Q_T|] ≤ E[pathLen] ≤ depth T`。
* T1.3 平均路径长度的精确三项分解（Kraft 等式 + 熵 + KL）。
* T1.4 均匀缺口双项拆解与五态同熵反例。

全部声明位于 `namespace MathlibEnv.Track1a`。熵以 bit 计（`Real.logb 2`）。
-/
import MathlibEnv.Common
import MathlibEnv.EntropyAlgebra

open Finset
open scoped BigOperators

namespace MathlibEnv.Track1a

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

universe u
variable {n : ℕ}

/-! ## 0. 通用小引理 -/

theorem logb_two_half : Real.logb 2 (1 / 2 : ℝ) = -1 := by
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.logb_inv,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]

/-- `log₂ (1/2)^k = -k`：二进制码字长 `k` 的自信息恰为 `k` bit。 -/
theorem logb_two_half_pow (k : ℕ) : Real.logb 2 ((1 / 2 : ℝ) ^ k) = -(k : ℝ) := by
  rw [Real.logb_pow, logb_two_half]
  ring

/-- `2^(m-c) = 2^m * (1/2)^c`（`c ≤ m`）。 -/
theorem two_pow_sub_mul (c m : ℕ) (h : c ≤ m) :
    (2 : ℝ) ^ (m - c) = (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ c := by
  have hhalf : (1 / 2 : ℝ) ^ c = ((2 : ℝ) ^ c)⁻¹ := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow]
  rw [hhalf, pow_sub₀ (2 : ℝ) (by norm_num) h]

/-- 期望的单调性。 -/
theorem expect_le_expect {ι : Type*} [Fintype ι] {P : ι → ℝ} (hP : IsPMF P)
    {f g : ι → ℝ} (h : ∀ x, f x ≤ g x) : expect P f ≤ expect P g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hP.nonneg x)

/-- 常值函数的期望等于常值。 -/
theorem expect_const {ι : Type*} [Fintype ι] {P : ι → ℝ} (hP : IsPMF P) (c : ℝ) :
    expect P (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, hP.sum_eq_one, one_mul]

/-! ## 1. 子立方体与体积打包 -/

/-- 子立方体：与 `x` 在坐标集 `S` 上一致的所有输入。 -/
noncomputable def subcube (x : Fin n → Bool) (S : Finset (Fin n)) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun z => ∀ i ∈ S, z i = x i)

theorem mem_subcube {x z : Fin n → Bool} {S : Finset (Fin n)} :
    z ∈ subcube x S ↔ ∀ i ∈ S, z i = x i := by
  rw [subcube, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- 子立方体 `subcube x S` 与 `Sᶜ` 上的赋值一一对应。 -/
noncomputable def subcubeEquiv (x : Fin n → Bool) (S : Finset (Fin n)) :
    ↥(subcube x S) ≃ ({i : Fin n // i ∉ S} → Bool) where
  toFun z := fun i => z.1 i.1
  invFun f :=
    ⟨fun i => if h : i ∈ S then x i else f ⟨i, h⟩, by
      rw [mem_subcube]
      intro i hi
      rw [dite_eq_left hi]⟩
  left_inv z := by
    apply Subtype.ext
    funext i
    show (if h : i ∈ S then x i else z.1 i) = z.1 i
    by_cases hi : i ∈ S
    · rw [dite_eq_left hi]
      exact (mem_subcube.mp z.2 i hi).symm
    · rw [dite_eq_right hi]
  right_inv f := by
    funext i
    show (if h : (i : Fin n) ∈ S then x i else f ⟨i, h⟩) = f i
    rw [dite_eq_right i.2]

/-- 子立方体的大小：`|subcube x S| = 2^(n - |S|)`。 -/
theorem card_subcube (x : Fin n → Bool) (S : Finset (Fin n)) :
    (subcube x S).card = 2 ^ (n - S.card) := by
  have h1 : (subcube x S).card = Fintype.card ↥(subcube x S) := (Fintype.card_coe _).symm
  rw [h1, Fintype.card_congr (subcubeEquiv x S), Fintype.card_fun, Fintype.card_bool]
  have h2 : Fintype.card {i : Fin n // i ∉ S} = n - S.card := by
    rw [Fintype.card_subtype]
    have hfil : (Finset.univ.filter (fun i : Fin n => i ∉ S)) = Sᶜ := by
      ext i
      rw [Finset.mem_filter, Finset.mem_compl]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
    rw [hfil, Finset.card_compl, Fintype.card_fin]
  rw [h2]

/-! ## 2. T1.1 证书版 Kraft 不等式 -/

section Kraft

variable {γ : Type*} [DecidableEq γ]

/-- `g` 的像（作为 `Finset`）。 -/
def gimage (g : (Fin n → Bool) → γ) : Finset γ := Finset.univ.image g

theorem mem_gimage {g : (Fin n → Bool) → γ} {y : γ} :
    y ∈ gimage g ↔ ∃ x, g x = y := by
  rw [gimage, Finset.mem_image]
  constructor
  · rintro ⟨x, -, hx⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, Finset.mem_univ x, hx⟩

/-- 输出 `y` 处的最小证书成本 `c_min(y) = min {certCost g x | g x = y}`（像外取 `n`）。 -/
noncomputable def cmin (g : (Fin n → Bool) → γ) (y : γ) : ℕ :=
  if h : y ∈ gimage g then
    ((Finset.univ.filter (fun x => g x = y)).image (fun x => certCost g x)).min'
      (by
        obtain ⟨x, hx⟩ := mem_gimage.mp h
        exact ⟨certCost g x, Finset.mem_image.mpr
          ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩⟩)
  else n

theorem cmin_le {g : (Fin n → Bool) → γ} {y : γ} {x : Fin n → Bool} (hx : g x = y) :
    cmin g y ≤ certCost g x := by
  rw [cmin, dite_eq_left (mem_gimage.mpr ⟨x, hx⟩)]
  exact Finset.min'_le _ (certCost g x)
    (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)

theorem cmin_spec {g : (Fin n → Bool) → γ} {y : γ} (hy : y ∈ gimage g) :
    ∃ x : Fin n → Bool, g x = y ∧ certCost g x = cmin g y := by
  rw [cmin, dite_eq_left hy]
  obtain ⟨x, hx, hcx⟩ := Finset.mem_image.mp
    (Finset.min'_mem ((Finset.univ.filter (fun x => g x = y)).image (fun x => certCost g x)) _)
  exact ⟨x, (Finset.mem_filter.mp hx).2, hcx⟩

/-- **T1.1（证书版 Kraft 不等式）**。 -/
theorem kraft_cert (g : (Fin n → Bool) → γ) :
    ∑ y ∈ gimage g, (1 / 2 : ℝ) ^ (cmin g y) ≤ 1 := by
  classical
  -- 每个像点选一个达到最小证书成本的见证输入
  let rep : γ → Fin n → Bool := fun y =>
    if h : y ∈ gimage g then (cmin_spec (g := g) h).choose else fun _ => false
  have hrep : ∀ y ∈ gimage g, g (rep y) = y := by
    intro y hy
    dsimp only [rep]
    rw [dite_eq_left hy]
    exact (cmin_spec (g := g) hy).choose_spec.1
  have hrepc : ∀ y ∈ gimage g, certCost g (rep y) = cmin g y := by
    intro y hy
    dsimp only [rep]
    rw [dite_eq_left hy]
    exact (cmin_spec (g := g) hy).choose_spec.2
  -- 每个像点选一个达标的证书集
  let cert : γ → Finset (Fin n) := fun y =>
    if h : y ∈ gimage g then (certCost_spec g (rep y)).choose else ∅
  have hcert : ∀ y ∈ gimage g,
      Certifies g (rep y) (cert y) ∧ (cert y).card = certCost g (rep y) := by
    intro y hy
    dsimp only [cert]
    rw [dite_eq_left hy]
    exact (certCost_spec g (rep y)).choose_spec
  -- 相应子立方体
  let T : γ → Finset (Fin n → Bool) := fun y => subcube (rep y) (cert y)
  have hTcard : ∀ y ∈ gimage g, (T y).card = 2 ^ (n - cmin g y) := by
    intro y hy
    dsimp only [T]
    rw [card_subcube, (hcert y hy).2, hrepc y hy]
  -- 不同像点的最小证书子立方体两两不交
  have hdisj : ∀ y ∈ gimage g, ∀ y' ∈ gimage g, y ≠ y' → Disjoint (T y) (T y') := by
    intro y hy y' hy' hne
    refine Finset.disjoint_left.mpr fun z hz hz' => ?_
    have hgy : g z = y := by
      rw [← hrep y hy]
      exact (hcert y hy).1 z (mem_subcube.mp hz)
    have hgy' : g z = y' := by
      rw [← hrep y' hy']
      exact (hcert y' hy').1 z (mem_subcube.mp hz')
    exact hne (hgy.symm.trans hgy')
  have hpd : (↑(gimage g) : Set γ).PairwiseDisjoint T := by
    intro a ha b hb hab
    exact hdisj a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) hab
  -- 打包：体积之和不超过 2^n
  have hnat : ∑ y ∈ gimage g, (T y).card ≤ 2 ^ n := by
    rw [← Finset.card_biUnion hpd]
    have h1 : ((gimage g).biUnion T).card ≤ (Finset.univ : Finset (Fin n → Bool)).card :=
      Finset.card_le_card fun z _ => Finset.mem_univ z
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at h1
    exact h1
  have hreal : ∑ y ∈ gimage g, ((T y).card : ℝ) ≤ (2 : ℝ) ^ n := by
    have h1 : ((∑ y ∈ gimage g, (T y).card : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have h2 : ((∑ y ∈ gimage g, (T y).card : ℕ) : ℝ) = ∑ y ∈ gimage g, ((T y).card : ℝ) := by
      rw [Nat.cast_sum]
    have h3 : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
    rw [h2, h3] at h1
    exact h1
  -- 换写成 `2^n * (1/2)^c`
  have hmin_le : ∀ y ∈ gimage g, cmin g y ≤ n := by
    intro y hy
    rw [← hrepc y hy]
    exact certCost_le_n g (rep y)
  have hconv : ∀ y ∈ gimage g,
      (2 : ℝ) ^ (n - cmin g y) = (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (cmin g y) :=
    fun y hy => two_pow_sub_mul (cmin g y) n (hmin_le y hy)
  have hreal' : (2 : ℝ) ^ n * (∑ y ∈ gimage g, (1 / 2 : ℝ) ^ (cmin g y)) ≤ (2 : ℝ) ^ n := by
    rw [Finset.mul_sum]
    calc (∑ y ∈ gimage g, (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (cmin g y))
        = ∑ y ∈ gimage g, (2 : ℝ) ^ (n - cmin g y) :=
          Finset.sum_congr rfl fun y hy => (hconv y hy).symm
      _ = ∑ y ∈ gimage g, ((T y).card : ℝ) :=
          Finset.sum_congr rfl fun y hy => by rw [hTcard y hy]; push_cast; ring
      _ ≤ (2 : ℝ) ^ n := hreal
  have hfin := (mul_le_mul_iff_of_pos_left (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp
    (by simpa using hreal')
  simpa using hfin

end Kraft

/-! ## 3. T1.2 三段平均链 -/

section Chain

variable {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- 码长概率向量：像内取 `2^{-c_min(y)}`，像外取 `0`。 -/
noncomputable def qcert (g : (Fin n → Bool) → γ) (y : γ) : ℝ :=
  if y ∈ gimage g then (1 / 2 : ℝ) ^ (cmin g y) else 0

theorem qcert_nonneg (g : (Fin n → Bool) → γ) (y : γ) : 0 ≤ qcert g y := by
  rw [qcert]
  split_ifs with h
  · positivity
  · exact le_refl 0

theorem qcert_pos {g : (Fin n → Bool) → γ} {y : γ} (hy : y ∈ gimage g) : 0 < qcert g y := by
  rw [qcert, ite_eq_left hy]
  positivity

/-- `∑ q ≤ 1`（这就是 T1.1 的次概率性）。 -/
theorem qcert_sum_le_one (g : (Fin n → Bool) → γ) : ∑ y, qcert g y ≤ 1 := by
  have hset : (Finset.univ.filter (fun y : γ => y ∈ gimage g)) = gimage g := by
    ext y
    simp
  have h1 : ∑ y : γ, qcert g y =
      ∑ y : γ, (if y ∈ gimage g then (1 / 2 : ℝ) ^ (cmin g y) else 0) :=
    Finset.sum_congr rfl fun y _ => by rw [qcert]
  have h : ∑ y : γ, qcert g y = ∑ y ∈ gimage g, (1 / 2 : ℝ) ^ (cmin g y) := by
    rw [h1, ← Finset.sum_filter, hset]
  rw [h]
  exact kraft_cert g

theorem pushforward_eq_zero_of_not_mem {P : (Fin n → Bool) → ℝ} {g : (Fin n → Bool) → γ}
    {y : γ} (hy : y ∉ gimage g) : pushforward P g y = 0 := by
  unfold pushforward
  refine Finset.sum_eq_zero fun x _ => ?_
  have hxy : g x ≠ y := fun h => hy (mem_gimage.mpr ⟨x, h⟩)
  simp [hxy]

theorem mem_gimage_of_pushforward_ne_zero {P : (Fin n → Bool) → ℝ} {g : (Fin n → Bool) → γ}
    {y : γ} (hy : pushforward P g y ≠ 0) : y ∈ gimage g := by
  by_contra h
  exact hy (pushforward_eq_zero_of_not_mem h)

/-- 交叉熵 `H(Q, q_cert)` 等于最小证书成本的期望。 -/
theorem crossEntropy_pushforward_qcert (P : (Fin n → Bool) → ℝ) (g : (Fin n → Bool) → γ) :
    crossEntropy (pushforward P g) (qcert g) =
      ∑ y, pushforward P g y * (cmin g y : ℝ) := by
  have hterm : ∀ y, pushforward P g y * Real.logb 2 (qcert g y) =
      -(pushforward P g y * (cmin g y : ℝ)) := by
    intro y
    by_cases hy : y ∈ gimage g
    · rw [qcert, ite_eq_left hy, logb_two_half_pow]
      ring
    · rw [qcert, ite_eq_right hy, pushforward_eq_zero_of_not_mem hy]
      simp [Real.logb, Real.log_zero]
  unfold crossEntropy
  rw [Finset.sum_congr rfl fun y _ => hterm y, Finset.sum_neg_distrib, neg_neg]

/-- 前推分布下的加权和换回原分布的加权和。 -/
theorem sum_pushforward_mul (P : (Fin n → Bool) → ℝ) (g : (Fin n → Bool) → γ) (c : γ → ℝ) :
    ∑ y, pushforward P g y * c y = ∑ x, P x * c (g x) := by
  unfold pushforward
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hterm : ∀ y, (if g x = y then P x else 0) * c y = if y = g x then P x * c y else 0 := by
    intro y
    by_cases h : g x = y
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]
      ring
  rw [Finset.sum_congr rfl fun y _ => hterm y, Finset.sum_ite_eq']
  simp

/-- **T1.2 第一段**：`H_P(g(X)) ≤ E_P[certCost(g,X)]`（次概率 Gibbs + T1.1）。 -/
theorem entropy_pushforward_le_certCost {P : (Fin n → Bool) → ℝ} (hP : IsPMF P)
    (g : (Fin n → Bool) → γ) :
    entropy (pushforward P g) ≤ expect P (fun x => (certCost g x : ℝ)) := by
  have hQ : IsPMF (pushforward P g) := pushforward_isPMF g hP
  have hq0 : ∀ y, 0 ≤ qcert g y := qcert_nonneg g
  have hqpos : ∀ y, pushforward P g y ≠ 0 → 0 < qcert g y :=
    fun y hy => qcert_pos (mem_gimage_of_pushforward_ne_zero hy)
  have hqsum : ∑ y, qcert g y ≤ 1 := qcert_sum_le_one g
  have hKL : 0 ≤ klDiv (pushforward P g) (qcert g) :=
    klDiv_subprob_nonneg (pushforward P g) (qcert g) hQ hq0 hqpos hqsum
  have hce : crossEntropy (pushforward P g) (qcert g) =
      entropy (pushforward P g) + klDiv (pushforward P g) (qcert g) :=
    crossEntropy_eq_entropy_add_kl (pushforward P g) (qcert g) hqpos
  have hle : ∑ y, pushforward P g y * (cmin g y : ℝ) ≤
      ∑ x, P x * (cmin g (g x) : ℝ) := by
    rw [sum_pushforward_mul]
  have hle2 : ∑ x, P x * (cmin g (g x) : ℝ) ≤ ∑ x, P x * (certCost g x : ℝ) :=
    Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast cmin_le rfl) (hP.nonneg x)
  calc entropy (pushforward P g)
      ≤ crossEntropy (pushforward P g) (qcert g) := by linarith
    _ = ∑ y, pushforward P g y * (cmin g y : ℝ) := crossEntropy_pushforward_qcert P g
    _ ≤ ∑ x, P x * (cmin g (g x) : ℝ) := hle
    _ ≤ ∑ x, P x * (certCost g x : ℝ) := hle2

/-- **T1.2 第二段**：`E_P[certCost] ≤ E_P[|Q_T(X)|]`。 -/
theorem expect_certCost_le_queries {P : (Fin n → Bool) → ℝ} (hP : IsPMF P)
    (g : (Fin n → Bool) → γ) (t : DTree n γ) (ht : ∀ x, t.eval x = g x) :
    expect P (fun x => (certCost g x : ℝ)) ≤
      expect P (fun x => ((t.queries x).card : ℝ)) :=
  expect_le_expect hP fun x => by
    have h := certCost_le_of_certifies g x (certifies_queries_of_computes t g ht x)
    exact_mod_cast h

/-- **T1.2 第三段**：`E_P[|Q_T(X)|] ≤ E_P[pathLen(T,X)]`（不同坐标不重复计数）。 -/
theorem expect_queries_le_pathLen {P : (Fin n → Bool) → ℝ} (hP : IsPMF P)
    (t : DTree n γ) :
    expect P (fun x => ((t.queries x).card : ℝ)) ≤
      expect P (fun x => (t.pathLen x : ℝ)) :=
  expect_le_expect hP fun x => by
    exact_mod_cast DTree.queries_card_le_pathLen t x

/-- **T1.2 第四段**：`E_P[pathLen(T,X)] ≤ depth(T)`。 -/
theorem expect_pathLen_le_depth {P : (Fin n → Bool) → ℝ} (hP : IsPMF P)
    (t : DTree n γ) :
    expect P (fun x => (t.pathLen x : ℝ)) ≤ (t.depth : ℝ) := by
  have h := expect_le_expect (f := fun x => (t.pathLen x : ℝ)) (g := fun _ => (t.depth : ℝ))
    hP fun x => by exact_mod_cast DTree.pathLen_le_depth t x
  rwa [expect_const hP] at h

/-- **T1.2（证书—决策树—香农熵三段平均链）**。 -/
theorem cert_cost_depth_chain {P : (Fin n → Bool) → ℝ} (hP : IsPMF P)
    (g : (Fin n → Bool) → γ) (t : DTree n γ) (ht : ∀ x, t.eval x = g x) :
    entropy (pushforward P g) ≤ expect P (fun x => (certCost g x : ℝ)) ∧
    expect P (fun x => (certCost g x : ℝ)) ≤
      expect P (fun x => ((t.queries x).card : ℝ)) ∧
    expect P (fun x => ((t.queries x).card : ℝ)) ≤
      expect P (fun x => (t.pathLen x : ℝ)) ∧
    expect P (fun x => (t.pathLen x : ℝ)) ≤ (t.depth : ℝ) :=
  ⟨entropy_pushforward_le_certCost hP g, expect_certCost_le_queries hP g t ht,
    expect_queries_le_pathLen hP t, expect_pathLen_le_depth hP t⟩

end Chain

/-! ## 4. T1.4 均匀缺口双项拆解与五态同熵反例 -/

theorem logb_two_quarter : Real.logb 2 (1 / 4 : ℝ) = -2 := by
  have h := Real.logb_pow 2 (1 / 2 : ℝ) 2
  norm_num at h
  rw [logb_two_half] at h
  linarith

theorem logb_two_eighth : Real.logb 2 (1 / 8 : ℝ) = -3 := by
  have h := Real.logb_pow 2 (1 / 2 : ℝ) 3
  norm_num at h
  rw [logb_two_half] at h
  linarith

theorem logb_two_four : Real.logb 2 (4 : ℝ) = 2 := by
  have h := Real.logb_pow 2 (2 : ℝ) 2
  norm_num at h
  exact h

section UniformGap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **T1.4 (1) 常值参考分布形式**：`log₂ m - H(P) = D(P ‖ (1/m,…,1/m))`。

这是「均匀缺口」的第一项恒等式：`m` 为任意正整数（无需与支撑大小相等）。 -/
theorem uniform_gap_const (P : ι → ℝ) (hP : IsPMF P) (m : ℕ) (hm : 0 < m) :
    Real.logb 2 (m : ℝ) - entropy P = klDiv P (fun _ => ((m : ℝ))⁻¹) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmne : ((m : ℝ)) ≠ 0 := ne_of_gt hmR
  have hdiv : ∀ i, P i * Real.logb 2 (P i / ((m : ℝ))⁻¹) =
      P i * Real.logb 2 (P i) + P i * Real.logb 2 (m : ℝ) := by
    intro i
    by_cases hi : P i = 0
    · simp [hi, Real.logb, Real.log_zero]
    · rw [div_inv_eq_mul, Real.logb_mul hi hmne, mul_add]
  have hsum1 : ∑ i, P i * Real.logb 2 (m : ℝ) = Real.logb 2 (m : ℝ) := by
    rw [← Finset.sum_mul, hP.sum_eq_one, one_mul]
  have hsum2 : ∑ i, P i * Real.logb 2 (P i) = -entropy P := by
    unfold entropy
    ring
  unfold klDiv
  rw [Finset.sum_congr rfl fun i _ => hdiv i, Finset.sum_add_distrib, hsum1, hsum2]
  ring

/-- **T1.4 (1) 支撑上的均匀分布形式**：`log₂ |S| - H(P) = D(P ‖ U_S)`，
其中 `U_S` 是 `S` 上的均匀分布、`P` 支撑在 `S` 上。 -/
theorem uniform_gap (P : ι → ℝ) (hP : IsPMF P) (S : Finset ι) (hS : S.Nonempty)
    (hsupp : ∀ i, P i ≠ 0 → i ∈ S) :
    Real.logb 2 (S.card : ℝ) - entropy P =
      klDiv P (fun i => if i ∈ S then ((S.card : ℝ))⁻¹ else 0) := by
  have hcard : 0 < S.card := Finset.card_pos.mpr hS
  have heq : klDiv P (fun i => if i ∈ S then ((S.card : ℝ))⁻¹ else 0) =
      klDiv P (fun _ => ((S.card : ℝ))⁻¹) := by
    unfold klDiv
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : P i = 0
    · simp [hi]
    · have hmem := hsupp i hi
      dsimp only
      rw [ite_eq_left hmem]
  rw [heq, uniform_gap_const P hP S.card hcard]

/-- **T1.4 (1) 题面精确形式（常值参考）**：`log₂ |S| - H(P) = D(P ‖ (1/s,…,1/s))`，`s = |S|`。 -/
theorem uniform_gap_const_card (P : ι → ℝ) (hP : IsPMF P) (S : Finset ι) (hS : S.Nonempty)
    (hsupp : ∀ i, P i ≠ 0 → i ∈ S) :
    Real.logb 2 (S.card : ℝ) - entropy P = klDiv P (fun _ => ((S.card : ℝ))⁻¹) :=
  uniform_gap_const P hP S.card (Finset.card_pos.mpr hS)

/-- **T1.4 (1) 题面形式**：`log₂ n - H(P) = log₂ (n/|S|) + D(P ‖ U_S)`（`n ≥ |S|`）。 -/
theorem uniform_gap_logb (P : ι → ℝ) (hP : IsPMF P) (S : Finset ι) (hS : S.Nonempty)
    (hsupp : ∀ i, P i ≠ 0 → i ∈ S) (n : ℕ) (hn : S.card ≤ n) :
    Real.logb 2 (n : ℝ) - entropy P =
      Real.logb 2 ((n : ℝ) / (S.card : ℝ)) +
        klDiv P (fun i => if i ∈ S then ((S.card : ℝ))⁻¹ else 0) := by
  have hcard : 0 < S.card := Finset.card_pos.mpr hS
  have hnpos : 0 < n := lt_of_lt_of_le hcard hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hnpos.ne'
  have hcR : ((S.card : ℝ)) ≠ 0 := by exact_mod_cast hcard.ne'
  have h1 := uniform_gap P hP S hS hsupp
  rw [← h1, Real.logb_div hnR hcR]
  ring

end UniformGap

section FiveState

/-- 五态反例 ①：`P₁ = (1/4,1/4,1/4,1/4,0)`（均匀分布少一点）。 -/
noncomputable def P1 : Fin 5 → ℝ := fun i => if (i : ℕ) < 4 then 1 / 4 else 0

/-- 五态反例 ②：`P₂ = (1/2,1/8,1/8,1/8,1/8)`（非均匀）。 -/
noncomputable def P2 : Fin 5 → ℝ := fun i => if (i : ℕ) = 0 then 1 / 2 else 1 / 8

/-- `P₁` 的支撑集 `{0,1,2,3}`。 -/
def support1 : Finset (Fin 5) := Finset.univ.filter (fun i => (i : ℕ) < 4)

/-- `P₁` 支撑上的均匀分布 `U_{S}`。 -/
noncomputable def U1 : Fin 5 → ℝ :=
  fun i => if i ∈ support1 then ((support1.card : ℝ))⁻¹ else 0

theorem P1_zero : P1 0 = 1 / 4 := by simp [P1]
theorem P1_one : P1 1 = 1 / 4 := by simp [P1]
theorem P1_two : P1 2 = 1 / 4 := by simp [P1]
theorem P1_three : P1 3 = 1 / 4 := by simp [P1]
theorem P1_four : P1 4 = 0 := by simp [P1]
theorem P2_zero : P2 0 = 1 / 2 := by simp [P2]
theorem P2_one : P2 1 = 1 / 8 := by simp [P2]
theorem P2_two : P2 2 = 1 / 8 := by simp [P2]
theorem P2_three : P2 3 = 1 / 8 := by simp [P2]
theorem P2_four : P2 4 = 1 / 8 := by simp [P2]

theorem isPMF_P1 : IsPMF P1 where
  nonneg i := by unfold P1; split_ifs <;> norm_num
  sum_eq_one := by
    rw [Fin.sum_univ_five, P1_zero, P1_one, P1_two, P1_three, P1_four]
    norm_num

theorem isPMF_P2 : IsPMF P2 where
  nonneg i := by unfold P2; split_ifs <;> norm_num
  sum_eq_one := by
    rw [Fin.sum_univ_five, P2_zero, P2_one, P2_two, P2_three, P2_four]
    norm_num

/-- `P₁` 支撑集的大小为 4。 -/
theorem card_support1 : support1.card = 4 := by
  rw [support1, Finset.card_filter, Fin.sum_univ_five]
  norm_num

/-- `P₁` 就是支撑上的均匀分布（差分 ①：均匀分布少一点）。 -/
theorem P1_eq_U1 : P1 = U1 := by
  funext i
  by_cases h : (i : ℕ) < 4
  · have hmem : i ∈ support1 := by
      rw [support1, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, h⟩
    rw [P1, U1, ite_eq_left h, ite_eq_left hmem, card_support1]
    norm_num
  · have hmem : i ∉ support1 := by
      rw [support1, Finset.mem_filter]
      exact fun hh => h hh.2
    rw [P1, U1, ite_eq_right h, ite_eq_right hmem]

/-- `P₁` 的香农熵为 `2` bit。 -/
theorem entropy_P1 : entropy P1 = 2 := by
  unfold entropy
  rw [Fin.sum_univ_five, P1_zero, P1_one, P1_two, P1_three, P1_four,
    logb_two_quarter, Real.logb, Real.log_zero]
  norm_num

/-- `P₂` 的香农熵为 `2` bit（与 `P₁` 同熵）。 -/
theorem entropy_P2 : entropy P2 = 2 := by
  unfold entropy
  rw [Fin.sum_univ_five, P2_zero, P2_one, P2_two, P2_three, P2_four,
    logb_two_half, logb_two_eighth]
  norm_num

/-- 五态同熵：`H(P₁) = H(P₂) = 2`。 -/
theorem five_state_same_entropy : entropy P1 = 2 ∧ entropy P2 = 2 :=
  ⟨entropy_P1, entropy_P2⟩

/-- `P₁` 的熵达到其支撑上的最大值 `log₂ |S|`（纯差分 ①：均匀少一点，无缺口）。 -/
theorem entropy_P1_eq_logb_card : entropy P1 = Real.logb 2 (support1.card : ℝ) := by
  rw [entropy_P1, card_support1]
  exact logb_two_four.symm

/-- `P₂` 的熵严格低于五点均匀分布的熵 `log₂ 5`（纯差分 ②：非均匀缺口）。 -/
theorem entropy_P2_lt_logb_five : entropy P2 < Real.logb 2 (5 : ℝ) := by
  rw [entropy_P2]
  have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 4) (by norm_num : (4 : ℝ) < 5)
  rw [logb_two_four] at h
  exact h

/-- 差分 ① 纯属「均匀少一点」：`P₁` 与其支撑上的均匀分布 `U_S` 的 KL 散度为 0。 -/
theorem klDiv_P1_U1_eq_zero : klDiv P1 U1 = 0 := by
  have hS : support1.Nonempty := by
    refine ⟨0, ?_⟩
    rw [support1, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by norm_num⟩
  have hsupp : ∀ i, P1 i ≠ 0 → i ∈ support1 := by
    intro i hi
    by_contra hmem
    apply hi
    rw [P1, ite_eq_right]
    intro hlt
    exact hmem (by rw [support1, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hlt⟩)
  have hgap := uniform_gap P1 isPMF_P1 support1 hS hsupp
  rw [card_support1, entropy_P1] at hgap
  rw [show Real.logb 2 ((4 : ℕ) : ℝ) = 2 from logb_two_four] at hgap
  simp only [sub_self] at hgap
  have hU : U1 = fun i : Fin 5 => if i ∈ support1 then ((support1.card : ℝ))⁻¹ else 0 := rfl
  rw [hU, card_support1]
  exact hgap.symm

/-- 差分 ② 纯属「非均匀」：`P₂` 相对 5 点均匀分布的 KL 散度严格为正。 -/
theorem klDiv_P2_uniform_pos : 0 < klDiv P2 (fun _ : Fin 5 => ((5 : ℝ))⁻¹) := by
  have hgap := uniform_gap_const P2 isPMF_P2 5 (by norm_num)
  rw [entropy_P2] at hgap
  have hlog : 2 < Real.logb 2 (5 : ℝ) := by
    have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 4) (by norm_num : (4 : ℝ) < 5)
    rw [logb_two_four] at h
    exact h
  linarith

end FiveState

/-! ## 5. T1.3 平均路径长度的精确三项分解 -/

section PathDecomp

variable {γ : Type*} [DecidableEq γ]

/-- 沿输入 `x` 从根到叶的方向字（每次查询的分支结果，按顺序）。 -/
def dirWord : DTree n γ → (Fin n → Bool) → List Bool
  | .leaf _, _ => []
  | .node i t0 t1, x => (x i) :: (if x i then dirWord t1 x else dirWord t0 x)

/-- 方向字对应的叶值（不是合法叶字时返回 `none`）。 -/
def valueAt : (t : DTree n γ) → List Bool → Option γ
  | .leaf v, _ => some v
  | .node _ _ _, [] => none
  | .node _ t0 t1, b :: w => if b then valueAt t1 w else valueAt t0 w

/-- 树的所有叶子的方向字列表。 -/
def words : DTree n γ → List (List Bool)
  | .leaf _ => [[]]
  | .node _ t0 t1 => (words t0).map (fun w => false :: w) ++ (words t1).map (fun w => true :: w)

@[simp] theorem dirWord_leaf (v : γ) (x : Fin n → Bool) : dirWord (.leaf v) x = [] := rfl
@[simp] theorem dirWord_node (i : Fin n) (t0 t1 : DTree n γ) (x : Fin n → Bool) :
    dirWord (.node i t0 t1) x = (x i) :: (if x i then dirWord t1 x else dirWord t0 x) := rfl
@[simp] theorem valueAt_leaf (v : γ) (w : List Bool) :
    valueAt (DTree.leaf (n := n) v) w = some v := by
  cases w <;> rfl
@[simp] theorem valueAt_node_nil (i : Fin n) (t0 t1 : DTree n γ) :
    valueAt (.node i t0 t1) [] = none := rfl
@[simp] theorem valueAt_node_cons (i : Fin n) (t0 t1 : DTree n γ) (b : Bool) (w : List Bool) :
    valueAt (.node i t0 t1) (b :: w) = if b then valueAt t1 w else valueAt t0 w := rfl
@[simp] theorem words_leaf (v : γ) : words (.leaf v : DTree n γ) = [[]] := rfl
@[simp] theorem words_node (i : Fin n) (t0 t1 : DTree n γ) :
    words (.node i t0 t1) =
      (words t0).map (fun w => false :: w) ++ (words t1).map (fun w => true :: w) := rfl

/-- 方向字的长度就是路径长度。 -/
theorem dirWord_length (t : DTree n γ) (x : Fin n → Bool) :
    (dirWord t x).length = t.pathLen x := by
  induction t with
  | leaf v => simp
  | node i t0 t1 ih0 ih1 =>
    rw [dirWord_node, DTree.pathLen_node, List.length_cons]
    by_cases hx : x i
    · rw [ite_eq_left hx, ite_eq_left hx, ih1]
      omega
    · rw [ite_eq_right hx, ite_eq_right hx, ih0]
      omega

/-- 方向字决定叶值。 -/
theorem valueAt_dirWord (t : DTree n γ) (x : Fin n → Bool) :
    valueAt t (dirWord t x) = some (t.eval x) := by
  induction t with
  | leaf v => simp
  | node i t0 t1 ih0 ih1 =>
    rw [dirWord_node, DTree.eval_node]
    by_cases hx : x i
    · simp only [hx, ite_true, valueAt_node_cons]
      exact ih1
    · simp only [hx, Bool.false_eq_true, ite_false, valueAt_node_cons]
      exact ih0

/-- 方向字相同则求值相同（叶子决定输出值）。 -/
theorem eval_eq_of_dirWord_eq (t : DTree n γ) {x y : Fin n → Bool}
    (h : dirWord t x = dirWord t y) : t.eval x = t.eval y := by
  have hx := valueAt_dirWord t x
  have hy := valueAt_dirWord t y
  rw [h, hy] at hx
  exact (Option.some.inj hx).symm

/-- 输入的方向字一定出现在叶子方向字列表里。 -/
theorem dirWord_mem_words (t : DTree n γ) (x : Fin n → Bool) : dirWord t x ∈ words t := by
  induction t with
  | leaf v => simp
  | node i t0 t1 ih0 ih1 =>
    rw [dirWord_node, words_node]
    by_cases hx : x i
    · have hmem : true :: dirWord t1 x ∈ (words t1).map (fun w => true :: w) :=
        List.mem_map.mpr ⟨dirWord t1 x, ih1, rfl⟩
      simp only [hx, ite_true, List.mem_append]
      exact Or.inr hmem
    · have hmem : false :: dirWord t0 x ∈ (words t0).map (fun w => false :: w) :=
        List.mem_map.mpr ⟨dirWord t0 x, ih0, rfl⟩
      simp only [hx, Bool.false_eq_true, ite_false, List.mem_append]
      exact Or.inl hmem

/-- 叶子方向字列表无重复（前缀码性质）。 -/
theorem words_nodup (t : DTree n γ) : (words t).Nodup := by
  induction t with
  | leaf v => simp
  | node i t0 t1 ih0 ih1 =>
    rw [words_node]
    refine List.Nodup.append (List.Nodup.map ?_ ih0) (List.Nodup.map ?_ ih1) ?_
    · intro a b h
      simpa using h
    · intro a b h
      simpa using h
    · rw [List.disjoint_left]
      intro a ha hb
      obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
      obtain ⟨b', hb', hbeq⟩ := List.mem_map.mp hb
      simp at hbeq

/-- 叶子方向字的列表和形式的 Kraft 等式 `∑_ℓ 2^{-len} = 1`。 -/
theorem words_kraft_list (t : DTree n γ) :
    ((words t).map (fun w => (1 / 2 : ℝ) ^ w.length)).sum = 1 := by
  induction t with
  | leaf v => simp
  | node i t0 t1 ih0 ih1 =>
    rw [words_node, List.map_append, List.sum_append, List.map_map, List.map_map]
    have hshift : ∀ (b : Bool) (l : List (List Bool)),
        (l.map ((fun w => (1 / 2 : ℝ) ^ w.length) ∘ fun w => b :: w)).sum =
          (1 / 2) * (l.map (fun w => (1 / 2 : ℝ) ^ w.length)).sum := by
      intro b l
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply, List.length_cons, ih]
        ring
    rw [hshift false, hshift true, ih0, ih1]
    ring

/-- 叶子的方向字集合。 -/
noncomputable def leafWords (t : DTree n γ) : Finset (List Bool) := (words t).toFinset

theorem mem_leafWords {t : DTree n γ} {w : List Bool} :
    w ∈ leafWords t ↔ w ∈ words t := by
  rw [leafWords, List.mem_toFinset]

/-- 落在方向字 `j` 上的输入总质量。 -/
noncomputable def leafMass (P : (Fin n → Bool) → ℝ) (t : DTree n γ) (j : List Bool) : ℝ :=
  ∑ x, if dirWord t x = j then P x else 0

/-- 叶子分布 `P_L`（按叶子的方向字索引）。 -/
noncomputable def leafP (P : (Fin n → Bool) → ℝ) (t : DTree n γ) (w : ↥(leafWords t)) : ℝ :=
  leafMass P t w.1

/-- 子类型求和换回原 `Finset` 求和。 -/
theorem sum_subtype_val {α M : Type*} [AddCommMonoid M] [DecidableEq α]
    (s : Finset α) (g : α → M) : (∑ x : ↥s, g x.1) = ∑ x ∈ s, g x := by
  rw [← Finset.attach_eq_univ, Finset.sum_attach]

/-- 叶子分布是概率分布。 -/
theorem leafP_isPMF {P : (Fin n → Bool) → ℝ} (hP : IsPMF P) (t : DTree n γ) :
    IsPMF (leafP P t) where
  nonneg w := by
    rw [leafP, leafMass]
    exact Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hP.nonneg x; exact le_refl 0]
  sum_eq_one := by
    have hmaps : ∀ x ∈ (Finset.univ : Finset (Fin n → Bool)), dirWord t x ∈ leafWords t :=
      fun x _ => mem_leafWords.mpr (dirWord_mem_words t x)
    have h1 := Finset.sum_fiberwise_of_maps_to hmaps (fun x => P x)
    rw [hP.sum_eq_one] at h1
    rw [show (∑ w : ↥(leafWords t), leafP P t w) =
        ∑ w : ↥(leafWords t), leafMass P t w.1 from by simp only [leafP]]
    rw [sum_subtype_val (s := leafWords t) (g := fun j : List Bool => leafMass P t j)]
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [leafMass, Finset.sum_filter]

/-- 叶子分布的加权路径长度 = 平均路径长度。 -/
theorem leafMass_weighted {P : (Fin n → Bool) → ℝ} (hP : IsPMF P) (t : DTree n γ) :
    ∑ j ∈ leafWords t, leafMass P t j * (j.length : ℝ) =
      expect P (fun x => (t.pathLen x : ℝ)) := by
  have hmaps : ∀ x ∈ (Finset.univ : Finset (Fin n → Bool)), dirWord t x ∈ leafWords t :=
    fun x _ => mem_leafWords.mpr (dirWord_mem_words t x)
  unfold expect
  have h1 := Finset.sum_fiberwise_of_maps_to hmaps (fun x => P x * (t.pathLen x : ℝ))
  rw [← h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hterm : ∀ x : Fin n → Bool,
      (if dirWord t x = j then P x else 0) * (j.length : ℝ) =
        if dirWord t x = j then P x * (t.pathLen x : ℝ) else 0 := by
    intro x
    by_cases hx : dirWord t x = j
    · rw [ite_eq_left hx, ite_eq_left hx, ← hx, dirWord_length]
    · rw [ite_eq_right hx, ite_eq_right hx, zero_mul]
  rw [leafMass, Finset.sum_mul, Finset.sum_congr rfl fun x _ => hterm x]
  rw [← Finset.sum_filter]

/-- 叶子方向字满足精确 Kraft 等式（`DTree.leafDepths` 的重述版）。 -/
theorem kraft_leafWords (t : DTree n γ) :
    ∑ w : ↥(leafWords t), (1 / 2 : ℝ) ^ (w.1.length) = 1 := by
  rw [sum_subtype_val (s := leafWords t) (g := fun j : List Bool => (1 / 2 : ℝ) ^ j.length)]
  rw [leafWords, List.sum_toFinset (f := fun w => (1 / 2 : ℝ) ^ w.length) (words_nodup t)]
  exact words_kraft_list t

/-- 交叉熵 `H(P_L, 2^{-d})` 就是平均路径长度。 -/
theorem crossEntropy_leafP (P : (Fin n → Bool) → ℝ) (t : DTree n γ) :
    crossEntropy (leafP P t) (fun w : ↥(leafWords t) => (1 / 2 : ℝ) ^ (w.1.length)) =
      ∑ w : ↥(leafWords t), leafP P t w * (w.1.length : ℝ) := by
  have hterm : ∀ w : ↥(leafWords t),
      leafP P t w * Real.logb 2 ((1 / 2 : ℝ) ^ (w.1.length)) =
        -(leafP P t w * (w.1.length : ℝ)) := by
    intro w
    rw [logb_two_half_pow]
    ring
  unfold crossEntropy
  dsimp only
  rw [Finset.sum_congr rfl fun w _ => hterm w, Finset.sum_neg_distrib, neg_neg]

/-- **T1.3 的核心等式**：`E[pathLen] = H(P_L) + D(P_L ‖ 2^{-d_ℓ})`（Kraft 型精确分解）。 -/
theorem expect_pathLen_eq {P : (Fin n → Bool) → ℝ} (hP : IsPMF P) (t : DTree n γ) :
    expect P (fun x => (t.pathLen x : ℝ)) =
      entropy (leafP P t) +
        klDiv (leafP P t) (fun w : ↥(leafWords t) => (1 / 2 : ℝ) ^ (w.1.length)) := by
  have hqpos : ∀ w : ↥(leafWords t),
      leafP P t w ≠ 0 → 0 < (1 / 2 : ℝ) ^ (w.1.length) := fun w _ => by positivity
  have hce := crossEntropy_eq_entropy_add_kl (leafP P t)
    (fun w : ↥(leafWords t) => (1 / 2 : ℝ) ^ (w.1.length)) hqpos
  have hw : (∑ w : ↥(leafWords t), leafP P t w * (w.1.length : ℝ)) =
      expect P (fun x => (t.pathLen x : ℝ)) := by
    rw [show (∑ w : ↥(leafWords t), leafP P t w * (w.1.length : ℝ)) =
        ∑ w : ↥(leafWords t), leafMass P t w.1 * (w.1.length : ℝ) from by simp only [leafP]]
    rw [sum_subtype_val (s := leafWords t)
      (g := fun j : List Bool => leafMass P t j * (j.length : ℝ))]
    exact leafMass_weighted hP t
  rw [← hw, ← crossEntropy_leafP, hce]

section FintypeCod

variable [Fintype γ]

/-- 叶子的条件熵 `H_P(L | g(X))`：叶子决定 `g(X)`，故等于 `H(P_L) - H_P(g(X))`。 -/
noncomputable def leafCondEntropy (P : (Fin n → Bool) → ℝ) (g : (Fin n → Bool) → γ)
    (t : DTree n γ) : ℝ :=
  entropy (leafP P t) - entropy (pushforward P g)

/-- 叶子确实决定输出 `g(X)`（三项分解中间项的合法性依据）。 -/
theorem leaf_determines_output (g : (Fin n → Bool) → γ) (t : DTree n γ)
    (ht : ∀ x, t.eval x = g x) {x x' : Fin n → Bool} (h : dirWord t x = dirWord t x') :
    g x = g x' := by
  rw [← ht x, ← ht x']
  exact eval_eq_of_dirWord_eq t h

/-- **T1.3（决策树平均路径长度的精确三项分解恒等式）**。

`E_P[pathLen(T,X)] = H_P(g(X)) + H_P(L | g(X)) + D_KL(P_L ‖ 2^{-d_ℓ})`，
其中 `P_L` 是叶子分布（按方向字索引）、`d_ℓ` 是叶子深度、`2^{-d_ℓ}` 为 Kraft 码长。 -/
theorem pathLen_decomposition {P : (Fin n → Bool) → ℝ} (hP : IsPMF P)
    (g : (Fin n → Bool) → γ) (t : DTree n γ) (ht : ∀ x, t.eval x = g x) :
    expect P (fun x => (t.pathLen x : ℝ)) =
      entropy (pushforward P g) + leafCondEntropy P g t +
        klDiv (leafP P t) (fun w : ↥(leafWords t) => (1 / 2 : ℝ) ^ (w.1.length)) := by
  have h := expect_pathLen_eq hP t
  unfold leafCondEntropy
  rw [h]
  ring


/-! ### Hotfix (T1.3): genuine `condEntropy` bridge & nonnegativity for `leafCondEntropy` -/

/-- Joint distribution of `(g(X), leaf(X))` on `γ × ↥(leafWords t)`. -/
noncomputable def jointOutLeaf (P : (Fin n → Bool) → ℝ) (g : (Fin n → Bool) → γ)
    (t : DTree n γ) (y : γ) (w : ↥(leafWords t)) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => g x = y ∧ dirWord t x = w.1), P x

theorem jointOutLeaf_sum_y (P : (Fin n → Bool) → ℝ) (g : (Fin n → Bool) → γ)
    (t : DTree n γ) (w : ↥(leafWords t)) :
    ∑ y : γ, jointOutLeaf P g t y w = leafP P t w := by
  unfold jointOutLeaf leafP leafMass
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hw : dirWord t x = w.1
  · simp [hw]
  · simp [hw]

theorem jointOutLeaf_margX (P : (Fin n → Bool) → ℝ) (g : (Fin n → Bool) → γ)
    (t : DTree n γ) :
    margX (jointOutLeaf P g t) = pushforward P g := by
  funext y
  unfold margX jointOutLeaf pushforward
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hy : g x = y
  · rw [if_pos hy]
    rw [Finset.sum_eq_single ⟨dirWord t x, mem_leafWords.mpr (dirWord_mem_words t x)⟩]
    · simp [hy]
    · intro w _ hne
      have hw : dirWord t x ≠ w.1 := fun h => hne (Subtype.ext h.symm)
      simp [hy, hw]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  · simp [hy]

theorem jointOutLeaf_isJointPMF {P : (Fin n → Bool) → ℝ} (hP : IsPMF P)
    (g : (Fin n → Bool) → γ) (t : DTree n γ) :
    IsJointPMF (jointOutLeaf P g t) where
  nonneg y w := Finset.sum_nonneg fun x _ => hP.nonneg x
  sum_eq_one := by
    have h1 : (∑ y : γ, ∑ w : ↥(leafWords t), jointOutLeaf P g t y w) =
        ∑ y : γ, margX (jointOutLeaf P g t) y := rfl
    rw [h1, jointOutLeaf_margX, pushforward_sum, hP.sum_eq_one]

theorem jointOutLeaf_eq_zero_of_ne_valueAt (P : (Fin n → Bool) → ℝ) (g : (Fin n → Bool) → γ)
    (t : DTree n γ) (ht : ∀ x, t.eval x = g x) (y : γ) (w : ↥(leafWords t))
    (hne : valueAt t w.1 ≠ some y) :
    jointOutLeaf P g t y w = 0 := by
  unfold jointOutLeaf
  apply Finset.sum_eq_zero
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have hv : valueAt t w.1 = some y := by
    rw [← hx.2, valueAt_dirWord, ht x, hx.1]
  exact absurd hv hne

theorem jointOutLeaf_eq_leafP_of_valueAt (P : (Fin n → Bool) → ℝ) (g : (Fin n → Bool) → γ)
    (t : DTree n γ) (ht : ∀ x, t.eval x = g x) (y : γ) (w : ↥(leafWords t))
    (hv : valueAt t w.1 = some y) :
    jointOutLeaf P g t y w = leafP P t w := by
  rw [← jointOutLeaf_sum_y P g t w]
  symm
  apply Finset.sum_eq_single y
  · intro y' _ hy'
    apply jointOutLeaf_eq_zero_of_ne_valueAt P g t ht y' w
    rw [hv]
    intro h
    exact hy' (Option.some.inj h).symm
  · intro hy
    exact absurd (Finset.mem_univ y) hy

theorem jointEntropy_jointOutLeaf (P : (Fin n → Bool) → ℝ) (g : (Fin n → Bool) → γ)
    (t : DTree n γ) (ht : ∀ x, t.eval x = g x) :
    jointEntropy (jointOutLeaf P g t) = entropy (leafP P t) := by
  rw [MathlibEnv.Entropy.jointEntropy_eq_neg_sum, entropy, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  cases hv : valueAt t w.1 with
  | none =>
    have hall : ∀ y : γ, jointOutLeaf P g t y w = 0 := by
      intro y
      apply jointOutLeaf_eq_zero_of_ne_valueAt P g t ht y w
      simp [hv]
    have hl0 : leafP P t w = 0 := by
      rw [← jointOutLeaf_sum_y P g t w]
      simp [hall]
    simp [hall, hl0]
  | some y0 =>
    rw [Finset.sum_eq_single y0]
    · rw [jointOutLeaf_eq_leafP_of_valueAt P g t ht y0 w hv]
    · intro y' _ hy'
      have h0 : jointOutLeaf P g t y' w = 0 := by
        apply jointOutLeaf_eq_zero_of_ne_valueAt P g t ht y' w
        rw [hv]
        intro h
        exact hy' (Option.some.inj h).symm
      simp [h0]
    · intro hy0
      exact absurd (Finset.mem_univ y0) hy0

/-- **T1.3 补强**：`leafCondEntropy P g t` 严格等于 `(g(X), L)` 联合分布的真实条件熵 `condEntropy`。 -/
theorem leafCondEntropy_eq_condEntropy {P : (Fin n → Bool) → ℝ} (hP : IsPMF P)
    (g : (Fin n → Bool) → γ) (t : DTree n γ) (ht : ∀ x, t.eval x = g x) :
    leafCondEntropy P g t = condEntropy (jointOutLeaf P g t) := by
  have hchain := MathlibEnv.Entropy.jointEntropy_eq_entropy_margX_add_condEntropy
    (jointOutLeaf_isJointPMF hP g t)
  rw [jointEntropy_jointOutLeaf P g t ht, jointOutLeaf_margX] at hchain
  unfold leafCondEntropy
  linarith

/-- **T1.3 补强**：`leafCondEntropy P g t ≥ 0`（过度切分浪费恒非负）。 -/
theorem leafCondEntropy_nonneg {P : (Fin n → Bool) → ℝ} (hP : IsPMF P)
    (g : (Fin n → Bool) → γ) (t : DTree n γ) (ht : ∀ x, t.eval x = g x) :
    0 ≤ leafCondEntropy P g t := by
  rw [leafCondEntropy_eq_condEntropy hP g t ht]
  exact MathlibEnv.Entropy.condEntropy_nonneg (jointOutLeaf_isJointPMF hP g t)

/-- **T1.3 完整版**：`E[pathLen] = H(g(X)) + H(L | g(X)) + D_KL(P_L ‖ 2^{-d_ℓ})`，
其中中间项为真实 `condEntropy` 且非负。 -/
theorem pathLen_decomposition_genuine {P : (Fin n → Bool) → ℝ} (hP : IsPMF P)
    (g : (Fin n → Bool) → γ) (t : DTree n γ) (ht : ∀ x, t.eval x = g x) :
    expect P (fun x => (t.pathLen x : ℝ)) =
      entropy (pushforward P g) + condEntropy (jointOutLeaf P g t) +
        klDiv (leafP P t) (fun w : ↥(leafWords t) => (1 / 2 : ℝ) ^ (w.1.length)) := by
  rw [← leafCondEntropy_eq_condEntropy hP g t ht]
  exact pathLen_decomposition hP g t ht

end FintypeCod

end PathDecomp

end MathlibEnv.Track1a
