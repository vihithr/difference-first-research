/-
# MathlibEnv.V5.Rank

V5 模块：拉丁表的精确复双线性秩（B2）、非负实张量秩（B3）与交换率计数引理（C2a 的有限部分）。

共享接口来自 `MathlibEnv.V5.Core`：`Latin`、`Latin.delta`、`commCount`、`HasRankAtMost`。

本文件交付（全部已证，`lake env lean` 退出码 0）：

* `no_rank_below_N`：任意拉丁表的张量 `T_f` 复精确秩至少为 `N`（对 `r < N` 不存在 `r` 项分解）。
  证明只用线性代数：固定一行，切片矩阵是置换矩阵，其 `N` 个标准基列向量都落在
  `span{w_i}` 中，故 `span{w_i}` 是全空间，`finrank = N ≤ r`。
* `count_lower_bound`：C2a 的纯自然数部分（外部 Alder--Strassen 下界不在此处，作为显式假设）。
* `HasNonnegRankAtMost` / `NonnegRank` / `nonnegRank_eq_sq`：B3 的非负实张量秩等于 `N^2`。
  每项的非负支撑是长方体，长方体不能越出合法三元组集合 `W_f`，而拉丁性说明任一含两点
  的长方体必含非法元，故每项至多覆盖一个合法三元组，于是项数至少 `|W_f| = N^2`；
  逐格分解给出 `N^2` 项上界（`hasNonnegRankAtMost_sq`、`nonneg_rank_ge_sq`）。
* `AbelianGroupTable` / `IsAbelianIsotope`：交换群表与「独立重命名后的群表」谓词。
* `commCount_of_isAbelianIsotope`：B2 逆向，「阿贝尔群同位 ⇒ 全部相对变化交换 ⇒ `commCount = N^4`」。
* `isAbelianIsotope_of_commCount`：B2 正向（非空表），`commCount = N^4` ⇒ 阿贝尔群同位。
  固定参考行 `o`，`Q_x = Δ_{x,o}`；`commCount = N^4` 给 `Q_x` 两两交换，用题书 §B2.1 的
  正则阿贝尔置换群构造在行指标集上定义群运算，再由 `γ z = Q_z z₀`、`β = P_o⁻¹γ`
  得到同位（有限性用于补逆元：`y ↦ add x y` 是有限集上的单射，故为满射）。
* `comm_iff_abelian_isotope`：B2 组合主等价（`N > 0`）。
* `commCount_eq_total_iff` / `commCount_eq_total_of_all_commute` / `commCount_le_total`：
  「`commCount = N^4`」与「所有相对变化两两交换」的等价表述及 `≤ N^4` 平凡上界。

未证部分（`PARTIAL`）在文件末尾 docstring 中列出。

不使用 `sorry`/`admit` 之类的占位证明。
-/
import MathlibEnv.V5.Core

open scoped BigOperators
open Finset

namespace MathlibEnv.V5

/-! ## 1. 复精确秩的下界 `N` -/

/-- 任意拉丁表的精确复双线性秩至少为 `N`：不存在项数 `r < N` 的分解。 -/
theorem no_rank_below_N {N : ℕ} (L : Latin N) (r : ℕ) (hr : r < N) :
    ¬ HasRankAtMost L r := by
  rintro ⟨u, v, w, hT⟩
  have hNpos : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  let x : Fin N := ⟨0, hNpos⟩
  have hspan : Submodule.span ℂ (Set.range w) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro f
    rw [pi_eq_sum_univ' f]
    refine Submodule.sum_mem _ (fun z _ => Submodule.smul_mem _ _ ?_)
    set y : Fin N := (L.row x).symm z with hydef
    have hy : L.row x y = z := Equiv.apply_symm_apply _ _
    have hv : (Pi.single z (1 : ℂ) : Fin N → ℂ) =
        ∑ i, (u i x * v i y) • w i := by
      funext z'
      have h := hT x y z'
      rw [hy] at h
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [show ((if z' = z then (1 : ℂ) else 0)) = (if z = z' then (1 : ℂ) else 0) by
        simp [eq_comm]]
      exact h
    rw [hv]
    refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span ⟨i, rfl⟩
  have hfr : Module.finrank ℂ (Fin N → ℂ) = N := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hle : Module.finrank ℂ (Fin N → ℂ) ≤ r := by
    simpa using finrank_le_of_span_eq_top hspan
  omega

/-! ## 2. C2a 的纯自然数部分 -/

/-- C2a 的计数--秩自然数不等式：若交换四元组数 `C = k N^3` 且 `N^3 R + C ≥ 2 N^4`，
则 `R ≥ 2N - k`（等价于 `R + k ≥ 2N`）。外部 Alder--Strassen 下界不在此文件，
这里的 `h` 是它的显式假设。 -/
theorem count_lower_bound (N k R C : ℕ) (hC : C = k * N ^ 3)
    (h : N ^ 3 * R + C ≥ 2 * N ^ 4) : R ≥ 2 * N - k := by
  by_cases hN : N = 0
  · subst hN
    simp
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    have h1 : N ^ 3 * (R + k) ≥ 2 * N ^ 4 := by nlinarith [hC, h]
    have h4 : N ^ 3 * (2 * N) ≤ N ^ 3 * (R + k) := by nlinarith [h1]
    have h3 : 2 * N ≤ R + k := Nat.le_of_mul_le_mul_left h4 (pow_pos hNpos 3)
    omega

/-! ## 3. B3：非负实张量秩等于 `N^2` -/

/-- 非负实张量秩：`T_f` 写成 `r` 个「非负」三因子乘积之和所需项数至多 `r`。 -/
def HasNonnegRankAtMost {N : ℕ} (L : Latin N) (r : ℕ) : Prop :=
  ∃ u v w : Fin r → Fin N → ℝ, (∀ i x, 0 ≤ u i x) ∧ (∀ i y, 0 ≤ v i y) ∧
    (∀ i z, 0 ≤ w i z) ∧
    ∀ x y z : Fin N, (if L.row x y = z then (1 : ℝ) else 0) = ∑ i, u i x * v i y * w i z

/-- 逐格分解给出 `N^2` 项非负分解（每对 `(x,y)` 一项）。 -/
theorem hasNonnegRankAtMost_sq {N : ℕ} (L : Latin N) :
    HasNonnegRankAtMost L (N ^ 2) := by
  classical
  let e : Fin N × Fin N ≃ Fin (N ^ 2) :=
    (finProdFinEquiv (m := N) (n := N)).trans (finCongr (by ring))
  refine ⟨fun i x => if x = (e.symm i).1 then 1 else 0,
          fun i y => if y = (e.symm i).2 then 1 else 0,
          fun i z => if z = L.row (e.symm i).1 (e.symm i).2 then 1 else 0,
          ?_, ?_, ?_, ?_⟩
  · intro i x
    change 0 ≤ (if x = (e.symm i).1 then (1 : ℝ) else 0)
    split_ifs <;> norm_num
  · intro i y
    change 0 ≤ (if y = (e.symm i).2 then (1 : ℝ) else 0)
    split_ifs <;> norm_num
  · intro i z
    change 0 ≤ (if z = L.row (e.symm i).1 (e.symm i).2 then (1 : ℝ) else 0)
    split_ifs <;> norm_num
  · intro x y z
    let F : Fin (N ^ 2) → ℝ := fun i =>
      (if x = (e.symm i).1 then (1 : ℝ) else 0) * (if y = (e.symm i).2 then 1 else 0) *
        (if z = L.row (e.symm i).1 (e.symm i).2 then 1 else 0)
    change (if L.row x y = z then (1 : ℝ) else 0) = ∑ i, F i
    have hsum : (∑ i, F i) = F (e (x, y)) := by
      rw [Fintype.sum_eq_single (e (x, y))]
      intro i hi
      have hp : e.symm i ≠ (x, y) := by
        intro hpe
        exact hi (by rw [← e.apply_symm_apply i, hpe])
      change (if x = (e.symm i).1 then (1 : ℝ) else 0) * (if y = (e.symm i).2 then 1 else 0) *
        (if z = L.row (e.symm i).1 (e.symm i).2 then 1 else 0) = 0
      by_cases hp1 : (e.symm i).1 = x
      · have hp2 : (e.symm i).2 ≠ y := fun h2 => hp (Prod.ext hp1 h2)
        rw [if_neg (Ne.symm hp2)]
        ring
      · rw [if_neg (Ne.symm hp1)]
        ring
    have hFa : F (e (x, y)) = (if z = L.row x y then 1 else 0) := by
      change (if x = (e.symm (e (x, y))).1 then (1 : ℝ) else 0) *
          (if y = (e.symm (e (x, y))).2 then 1 else 0) *
          (if z = L.row (e.symm (e (x, y))).1 (e.symm (e (x, y))).2 then 1 else 0) =
        (if z = L.row x y then 1 else 0)
      rw [e.symm_apply_apply]
      simp
    rw [hsum, hFa]
    by_cases h : L.row x y = z
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]

/-- 存在性：`N^2` 项非负分解存在，故非负秩有定义。 -/
theorem exists_hasNonnegRankAtMost {N : ℕ} (L : Latin N) :
    ∃ r, HasNonnegRankAtMost L r :=
  ⟨N ^ 2, hasNonnegRankAtMost_sq L⟩

/-- 非负实张量秩的最小值（存在性由 `exists_hasNonnegRankAtMost` 给出）。 -/
noncomputable def NonnegRank {N : ℕ} (L : Latin N) : ℕ := by
  classical
  exact Nat.find (exists_hasNonnegRankAtMost L)

/-- B3 的下界：任意非负分解的项数至少为 `N^2`。 -/
theorem nonneg_rank_ge_sq {N : ℕ} (L : Latin N) (r : ℕ) (h : HasNonnegRankAtMost L r) :
    N ^ 2 ≤ r := by
  classical
  obtain ⟨u, v, w, hu, hv, hw, hT⟩ := h
  -- 每对 `(x,y)` 都有某个非零贡献的项
  have exists_wit : ∀ p : Fin N × Fin N,
      ∃ i : Fin r, u i p.1 * v i p.2 * w i (L.row p.1 p.2) ≠ 0 := by
    intro p
    by_contra hc
    push_neg at hc
    have hsum : (∑ i, u i p.1 * v i p.2 * w i (L.row p.1 p.2)) = 1 := by
      simpa using (hT p.1 p.2 (L.row p.1 p.2)).symm
    have hsum0 : (∑ i, u i p.1 * v i p.2 * w i (L.row p.1 p.2)) = 0 :=
      Finset.sum_eq_zero (fun i _ => hc i)
    rw [hsum0] at hsum
    exact zero_ne_one hsum
  let wit : Fin N × Fin N → Fin r := fun p => Classical.choose (exists_wit p)
  have wit_spec : ∀ p : Fin N × Fin N,
      u (wit p) p.1 * v (wit p) p.2 * w (wit p) (L.row p.1 p.2) ≠ 0 :=
    fun p => Classical.choose_spec (exists_wit p)
  have wit_u : ∀ p : Fin N × Fin N, u (wit p) p.1 ≠ 0 := fun p => by
    have hprod := wit_spec p
    intro h0
    exact hprod (by rw [h0]; ring)
  have wit_v : ∀ p : Fin N × Fin N, v (wit p) p.2 ≠ 0 := fun p => by
    have hprod := wit_spec p
    intro h0
    exact hprod (by rw [h0]; ring)
  have wit_w : ∀ p : Fin N × Fin N, w (wit p) (L.row p.1 p.2) ≠ 0 := fun p => by
    have hprod := wit_spec p
    intro h0
    exact hprod (by rw [h0]; ring)
  have wit_pos_u : ∀ p : Fin N × Fin N, 0 < u (wit p) p.1 := fun p =>
    lt_of_le_of_ne (hu _ _) (Ne.symm (wit_u p))
  have wit_pos_v : ∀ p : Fin N × Fin N, 0 < v (wit p) p.2 := fun p =>
    lt_of_le_of_ne (hv _ _) (Ne.symm (wit_v p))
  have wit_pos_w : ∀ p : Fin N × Fin N, 0 < w (wit p) (L.row p.1 p.2) := fun p =>
    lt_of_le_of_ne (hw _ _) (Ne.symm (wit_w p))
  -- 每个项至多见证一个合法三元组
  have hinj : Function.Injective wit := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ hxy
    have hux : 0 < u (wit (x, y)) x := wit_pos_u (x, y)
    have hvy : 0 < v (wit (x, y)) y := wit_pos_v (x, y)
    have hwz : 0 < w (wit (x, y)) (L.row x y) := wit_pos_w (x, y)
    have hux' : 0 < u (wit (x, y)) x' := by
      rw [hxy]
      exact wit_pos_u (x', y')
    have hvy' : 0 < v (wit (x, y)) y' := by
      rw [hxy]
      exact wit_pos_v (x', y')
    -- 第一步：`x' = x`
    have hrow : L.row x' y = L.row x y := by
      by_contra hne
      have hpos : 0 < ∑ j, u j x' * v j y * w j (L.row x y) := by
        refine lt_of_lt_of_le (mul_pos (mul_pos hux' hvy) hwz) ?_
        exact Finset.single_le_sum
          (fun j _ => mul_nonneg (mul_nonneg (hu j x') (hv j y)) (hw j (L.row x y)))
          (Finset.mem_univ _)
      have hif := hT x' y (L.row x y)
      rw [if_neg hne] at hif
      linarith
    have hx' : x' = x := (L.col y).injective hrow
    -- 第二步：`y' = y`
    have hrow2 : L.row x y' = L.row x y := by
      by_contra hne
      have hpos : 0 < ∑ j, u j x * v j y' * w j (L.row x y) := by
        refine lt_of_lt_of_le (mul_pos (mul_pos hux hvy') hwz) ?_
        exact Finset.single_le_sum
          (fun j _ => mul_nonneg (mul_nonneg (hu j x) (hv j y')) (hw j (L.row x y)))
          (Finset.mem_univ _)
      have hif := hT x y' (L.row x y)
      rw [if_neg hne] at hif
      linarith
    have hy' : y' = y := (L.row x).injective hrow2
    exact Prod.ext hx'.symm hy'.symm
  have hcard : N ^ 2 ≤ r := by
    have h1 : Fintype.card (Fin N × Fin N) ≤ Fintype.card (Fin r) :=
      Fintype.card_le_of_injective wit hinj
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
    simpa [pow_two] using h1
  exact hcard

/-- B3 主定理：拉丁表的非负实张量秩恰为 `N^2`。 -/
theorem nonnegRank_eq_sq {N : ℕ} (L : Latin N) : NonnegRank L = N ^ 2 := by
  classical
  refine le_antisymm ?_ ?_
  · exact Nat.find_min' _ (hasNonnegRankAtMost_sq L)
  · exact nonneg_rank_ge_sq L _ (Nat.find_spec _)

/-! ## 4. B2 的交换方向：阿贝尔群同位蕴含 `commCount = N^4` -/

/-- 有限交换群运算表：交换、结合、有单位元、每元有逆（显式公理，不引入 `AddCommGroup` 实例）。 -/
structure AbelianGroupTable (N : ℕ) where
  add : Fin N → Fin N → Fin N
  comm : ∀ a b, add a b = add b a
  assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero : Fin N
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  neg : Fin N → Fin N
  add_neg : ∀ a, add a (neg a) = zero
  neg_add : ∀ a, add (neg a) a = zero

/-- `L` 经行、列、输出三方向独立重命名后成为交换群表（同位）。 -/
def IsAbelianIsotope {N : ℕ} (L : Latin N) : Prop :=
  ∃ (G : AbelianGroupTable N) (α β γ : Equiv.Perm (Fin N)),
    ∀ x y, L.row (α x) (β y) = γ (G.add x y)

namespace RankAux

variable {N : ℕ}

/-- 群表左加法的消去律。 -/
lemma add_left_cancel (G : AbelianGroupTable N) {a b c : Fin N}
    (h : G.add a b = G.add a c) : b = c := by
  have h1 : G.add (G.neg a) (G.add a b) = G.add (G.neg a) (G.add a c) := by rw [h]
  rw [← G.assoc, G.neg_add, G.zero_add, ← G.assoc, G.neg_add, G.zero_add] at h1
  exact h1

/-- 每行 `y ↦ add a y` 是双射（左平移是置换）。 -/
lemma add_left_bijective (G : AbelianGroupTable N) (a : Fin N) :
    Function.Bijective (fun b => G.add a b) := by
  refine ⟨fun b c h => add_left_cancel G h, fun y => ⟨G.add (G.neg a) y, ?_⟩⟩
  change G.add a (G.add (G.neg a) y) = y
  rw [← G.assoc, G.add_neg, G.zero_add]

/-- 左平移作为置换。 -/
noncomputable def T (G : AbelianGroupTable N) (a : Fin N) : Equiv.Perm (Fin N) :=
  Equiv.ofBijective (fun b => G.add a b) (add_left_bijective G a)

lemma T_apply (G : AbelianGroupTable N) (a b : Fin N) : T G a b = G.add a b := rfl

lemma T_mul (G : AbelianGroupTable N) (a b : Fin N) :
    T G a * T G b = T G (G.add a b) := by
  refine Equiv.ext (fun y => ?_)
  rw [Equiv.Perm.mul_apply, T_apply, T_apply, T_apply]
  exact (G.assoc a b y).symm

lemma T_zero (G : AbelianGroupTable N) : T G G.zero = 1 := by
  refine Equiv.ext (fun y => ?_)
  rw [T_apply]
  exact G.zero_add y

lemma T_inv (G : AbelianGroupTable N) (a : Fin N) :
    (T G a)⁻¹ = T G (G.neg a) := by
  have h : T G a * T G (G.neg a) = 1 := by
    rw [T_mul, G.add_neg, T_zero]
  exact (eq_inv_of_mul_eq_one_right h).symm

lemma T_mul_comm (G : AbelianGroupTable N) (a b : Fin N) :
    T G a * T G b = T G b * T G a := by
  rw [T_mul, T_mul, G.comm]

/-- 同位下每一行都是「左平移、列重命名、输出重命名」的复合。 -/
lemma row_eq_of_isotope (L : Latin N) (G : AbelianGroupTable N) (α β γ : Equiv.Perm (Fin N))
    (hyp : ∀ x y, L.row (α x) (β y) = γ (G.add x y)) (a : Fin N) :
    L.row a = γ * T G (α.symm a) * β.symm := by
  refine Equiv.ext (fun y => ?_)
  have h1 : (γ * T G (α.symm a) * β.symm) y = γ (G.add (α.symm a) (β.symm y)) := by
    simp only [Equiv.Perm.mul_apply]
    rw [T_apply]
  rw [h1]
  have h2 := hyp (α.symm a) (β.symm y)
  rwa [α.apply_symm_apply, β.apply_symm_apply] at h2

/-- 相对变化在行索引同为 `α` 像时化为「共轭的左平移」。 -/
lemma delta_alpha (L : Latin N) (G : AbelianGroupTable N) (α β γ : Equiv.Perm (Fin N))
    (hyp : ∀ x y, L.row (α x) (β y) = γ (G.add x y)) (x y : Fin N) :
    L.delta (α x) (α y) = γ * T G (G.add x (G.neg y)) * γ⁻¹ := by
  have hx := row_eq_of_isotope L G α β γ hyp (α x)
  rw [α.symm_apply_apply] at hx
  have hy := row_eq_of_isotope L G α β γ hyp (α y)
  rw [α.symm_apply_apply] at hy
  rw [Latin.delta, hx, hy]
  have hgroup : γ * T G x * β.symm * (γ * T G y * β.symm)⁻¹ =
      γ * T G x * (T G y)⁻¹ * γ⁻¹ := by group
  rw [hgroup, T_inv]
  rw [show γ * T G x * T G (G.neg y) * γ⁻¹ = γ * (T G x * T G (G.neg y)) * γ⁻¹ by group]
  rw [T_mul]

/-- 任意两个相对变化都是共轭的左平移。 -/
lemma delta_eq (L : Latin N) (G : AbelianGroupTable N) (α β γ : Equiv.Perm (Fin N))
    (hyp : ∀ x y, L.row (α x) (β y) = γ (G.add x y)) (a b : Fin N) :
    L.delta a b = γ * T G (G.add (α.symm a) (G.neg (α.symm b))) * γ⁻¹ := by
  have h := delta_alpha L G α β γ hyp (α.symm a) (α.symm b)
  rwa [α.apply_symm_apply, α.apply_symm_apply] at h

end RankAux

/-- 若所有相对变化两两交换，则交换计数达到最大值 `N^4`。 -/
theorem commCount_eq_total_of_all_commute {N : ℕ} (L : Latin N)
    (h : ∀ a b c d : Fin N, Commute (L.delta a b) (L.delta c d)) :
    commCount L = N ^ 4 := by
  classical
  have hcomm : ∀ q : Fin N × Fin N × Fin N × Fin N,
      Commute (L.delta q.1 q.2.1) (L.delta q.2.2.1 q.2.2.2) := by
    rintro ⟨a, b, c, d⟩
    exact h a b c d
  have hcard : Fintype.card {q : Fin N × Fin N × Fin N × Fin N //
      Commute (L.delta q.1 q.2.1) (L.delta q.2.2.1 q.2.2.2)} =
      Fintype.card (Fin N × Fin N × Fin N × Fin N) :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv hcomm)
  have hN4 : Fintype.card (Fin N × Fin N × Fin N × Fin N) = N ^ 4 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  unfold commCount
  rw [hcard, hN4]

/-- B2 的「逆向」：若是阿贝尔群表的同位，则所有相对变化两两交换，`commCount = N^4`。 -/
theorem commCount_of_isAbelianIsotope {N : ℕ} (L : Latin N) (h : IsAbelianIsotope L) :
    commCount L = N ^ 4 := by
  classical
  obtain ⟨G, α, β, γ, hyp⟩ := h
  refine commCount_eq_total_of_all_commute L (fun a b c d => ?_)
  rw [RankAux.delta_eq L G α β γ hyp a b, RankAux.delta_eq L G α β γ hyp c d]
  generalize hU : G.add (α.symm a) (G.neg (α.symm b)) = U
  generalize hV : G.add (α.symm c) (G.neg (α.symm d)) = V
  show (γ * RankAux.T G U * γ⁻¹) * (γ * RankAux.T G V * γ⁻¹) =
      (γ * RankAux.T G V * γ⁻¹) * (γ * RankAux.T G U * γ⁻¹)
  calc (γ * RankAux.T G U * γ⁻¹) * (γ * RankAux.T G V * γ⁻¹)
      = γ * (RankAux.T G U * RankAux.T G V) * γ⁻¹ := by group
    _ = γ * (RankAux.T G V * RankAux.T G U) * γ⁻¹ := by
      rw [RankAux.T_mul_comm G U V]
    _ = (γ * RankAux.T G V * γ⁻¹) * (γ * RankAux.T G U * γ⁻¹) := by group

/-- 交换四元组数不超过全部四元组数 `N^4`。 -/
theorem commCount_le_total {N : ℕ} (L : Latin N) : commCount L ≤ N ^ 4 := by
  classical
  have hN4 : Fintype.card (Fin N × Fin N × Fin N × Fin N) = N ^ 4 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  unfold commCount
  calc Fintype.card {q : Fin N × Fin N × Fin N × Fin N //
        Commute (L.delta q.1 q.2.1) (L.delta q.2.2.1 q.2.2.2)}
      ≤ Fintype.card (Fin N × Fin N × Fin N × Fin N) := Fintype.card_subtype_le _
    _ = N ^ 4 := hN4

/-- `commCount = N^4` 当且仅当所有相对变化两两交换（B2 中「全部四元组交换」的另一表述）。 -/
theorem commCount_eq_total_iff {N : ℕ} (L : Latin N) :
    commCount L = N ^ 4 ↔ ∀ a b c d : Fin N, Commute (L.delta a b) (L.delta c d) := by
  constructor
  · intro h a b c d
    classical
    by_contra hq
    have hN4 : Fintype.card (Fin N × Fin N × Fin N × Fin N) = N ^ 4 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring
    have hlt := Fintype.card_subtype_lt
      (p := fun q : Fin N × Fin N × Fin N × Fin N =>
        Commute (L.delta q.1 q.2.1) (L.delta q.2.2.1 q.2.2.2))
      (x := (a, b, c, d)) hq
    rw [hN4] at hlt
    unfold commCount at h
    omega
  · exact commCount_eq_total_of_all_commute L

/-! ## 5. B2 的正向：全部交换 ⇒ 阿贝尔群表同位

固定参考行 `o`，令 `Q_x = Δ_{x,o}`。由 `commCount = N^4`，所有 `Q_x` 两两交换。
与题书 §B2.1 相同的构造：`Q_x ↦ Q_x z₀` 是双射，`Q_x Q_y` 落在 `{Q_t}` 中，
于是可在行指标集上定义交换群运算 `add x y`（唯一使 `Q_{add x y} = Q_x Q_y` 的 `t`），
行、列、输出重命名后即为群表。有限性用于补逆元：`y ↦ add x y` 是有限集上的单射，
故为满射，从而存在 `y` 使 `add x y = o`。 -/

namespace RankAux

variable {N : ℕ}

/-- 参考行 `o` 下的相对变化 `Q_x = Δ_{x,o}`。 -/
def Q (L : Latin N) (o x : Fin N) : Equiv.Perm (Fin N) := L.delta x o

lemma Q_o (L : Latin N) (o : Fin N) : Q L o o = 1 := by
  simp [Q, Latin.delta]

lemma row_eq_Q (L : Latin N) (o x : Fin N) : L.row x = Q L o x * L.row o := by
  rw [Q, Latin.delta]
  group

lemma Q_injective (L : Latin N) (o : Fin N) (hN : 0 < N) :
    Function.Injective (Q L o) := by
  intro x y hxy
  have hrow : L.row x = L.row y := by
    rw [row_eq_Q L o x, row_eq_Q L o y, hxy]
  have hcol : L.row x ⟨0, hN⟩ = L.row y ⟨0, hN⟩ := by rw [hrow]
  exact (L.col ⟨0, hN⟩).injective hcol

lemma Q_surj_point (L : Latin N) (o : Fin N) (z0 : Fin N) :
    ∀ z : Fin N, ∃ x : Fin N, Q L o x z0 = z := by
  intro z
  obtain ⟨x, hx⟩ := (L.col ((L.row o).symm z0)).2 z
  refine ⟨x, ?_⟩
  have h1 : Q L o x z0 = L.row x ((L.row o).symm z0) := by
    simp [Q, Latin.delta, Equiv.Perm.inv_def]
  rw [h1]
  exact hx

lemma Q_fix_imp_eq_o (L : Latin N) (o : Fin N) (z0 : Fin N) (t : Fin N)
    (h : Q L o t z0 = z0) : t = o := by
  have h1 : Q L o t z0 = L.row t ((L.row o).symm z0) := by
    simp [Q, Latin.delta, Equiv.Perm.inv_def]
  rw [h1] at h
  have h2 : L.row t ((L.row o).symm z0) = L.row o ((L.row o).symm z0) := by
    rw [h]
    exact (Equiv.apply_symm_apply (L.row o) z0).symm
  exact (L.col ((L.row o).symm z0)).injective h2

/-- 交换性推出乘法封闭：`Q_x Q_y = Q_t` 对某个 `t`。 -/
lemma Q_exists_mul (L : Latin N) (o : Fin N) (z0 : Fin N)
    (hcomm : ∀ x y : Fin N, Commute (Q L o x) (Q L o y)) (x y : Fin N) :
    ∃ t : Fin N, Q L o t = Q L o x * Q L o y := by
  obtain ⟨t, ht⟩ := Q_surj_point L o z0 (Q L o x (Q L o y z0))
  refine ⟨t, ?_⟩
  refine Equiv.ext (fun z => ?_)
  obtain ⟨s, rfl⟩ := Q_surj_point L o z0 z
  have hts : Q L o t * Q L o s = Q L o s * Q L o t := (hcomm t s).eq
  have hsq : Q L o s * (Q L o x * Q L o y) = (Q L o x * Q L o y) * Q L o s :=
    ((hcomm s x).mul_right (hcomm s y)).eq
  calc (Q L o t) (Q L o s z0) = (Q L o t * Q L o s) z0 :=
        (Equiv.Perm.mul_apply _ _ _).symm
    _ = (Q L o s * Q L o t) z0 := by rw [hts]
    _ = (Q L o s) ((Q L o t) z0) := Equiv.Perm.mul_apply _ _ _
    _ = (Q L o s) ((Q L o x) ((Q L o y) z0)) := by rw [ht]
    _ = (Q L o s * (Q L o x * Q L o y)) z0 := by
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    _ = ((Q L o x * Q L o y) * Q L o s) z0 := by rw [hsq]
    _ = (Q L o x * Q L o y) (Q L o s z0) := Equiv.Perm.mul_apply _ _ _

/-- 行指标集上的乘法：唯一使 `Q_{add x y} = Q_x Q_y` 的元素。 -/
noncomputable def addOf (L : Latin N) (o : Fin N) (z0 : Fin N)
    (hcomm : ∀ x y : Fin N, Commute (Q L o x) (Q L o y)) (x y : Fin N) : Fin N :=
  Classical.choose (Q_exists_mul L o z0 hcomm x y)

lemma Q_addOf (L : Latin N) (o : Fin N) (z0 : Fin N)
    (hcomm : ∀ x y : Fin N, Commute (Q L o x) (Q L o y)) (x y : Fin N) :
    Q L o (addOf L o z0 hcomm x y) = Q L o x * Q L o y :=
  Classical.choose_spec (Q_exists_mul L o z0 hcomm x y)

lemma addOf_comm (L : Latin N) (o : Fin N) (z0 : Fin N)
    (hcomm : ∀ x y : Fin N, Commute (Q L o x) (Q L o y)) (hN : 0 < N) (x y : Fin N) :
    addOf L o z0 hcomm x y = addOf L o z0 hcomm y x := by
  apply Q_injective L o hN
  rw [Q_addOf, Q_addOf]
  exact (hcomm x y).eq

lemma addOf_assoc (L : Latin N) (o : Fin N) (z0 : Fin N)
    (hcomm : ∀ x y : Fin N, Commute (Q L o x) (Q L o y)) (hN : 0 < N)
    (x y z : Fin N) :
    addOf L o z0 hcomm (addOf L o z0 hcomm x y) z =
      addOf L o z0 hcomm x (addOf L o z0 hcomm y z) := by
  apply Q_injective L o hN
  rw [Q_addOf, Q_addOf, Q_addOf, Q_addOf, mul_assoc]

lemma addOf_zero_add (L : Latin N) (o : Fin N) (z0 : Fin N)
    (hcomm : ∀ x y : Fin N, Commute (Q L o x) (Q L o y)) (hN : 0 < N) (x : Fin N) :
    addOf L o z0 hcomm o x = x := by
  apply Q_injective L o hN
  rw [Q_addOf, Q_o, one_mul]

lemma addOf_add_zero (L : Latin N) (o : Fin N) (z0 : Fin N)
    (hcomm : ∀ x y : Fin N, Commute (Q L o x) (Q L o y)) (hN : 0 < N) (x : Fin N) :
    addOf L o z0 hcomm x o = x := by
  apply Q_injective L o hN
  rw [Q_addOf, Q_o, mul_one]

/-- 逆元存在：`y ↦ add x y` 是有限集上的单射，从而是满射。 -/
lemma exists_addOf_eq_zero (L : Latin N) (o : Fin N) (z0 : Fin N)
    (hcomm : ∀ x y : Fin N, Commute (Q L o x) (Q L o y)) (hN : 0 < N) (x : Fin N) :
    ∃ y : Fin N, addOf L o z0 hcomm x y = o := by
  have hinj : Function.Injective (fun y : Fin N => addOf L o z0 hcomm x y) := by
    intro y1 y2 h
    apply Q_injective L o hN
    change addOf L o z0 hcomm x y1 = addOf L o z0 hcomm x y2 at h
    have hprod : Q L o x * Q L o y1 = Q L o x * Q L o y2 := by
      have hq : Q L o (addOf L o z0 hcomm x y1) = Q L o (addOf L o z0 hcomm x y2) := by
        rw [h]
      rwa [Q_addOf, Q_addOf] at hq
    exact mul_left_cancel hprod
  exact Finite.surjective_of_injective hinj o

/-- 逆元。 -/
noncomputable def negOf (L : Latin N) (o : Fin N) (z0 : Fin N)
    (hcomm : ∀ x y : Fin N, Commute (Q L o x) (Q L o y)) (hN : 0 < N) (x : Fin N) :
    Fin N :=
  Classical.choose (exists_addOf_eq_zero L o z0 hcomm hN x)

lemma addOf_add_negOf (L : Latin N) (o : Fin N) (z0 : Fin N)
    (hcomm : ∀ x y : Fin N, Commute (Q L o x) (Q L o y)) (hN : 0 < N) (x : Fin N) :
    addOf L o z0 hcomm x (negOf L o z0 hcomm hN x) = o :=
  Classical.choose_spec (exists_addOf_eq_zero L o z0 hcomm hN x)

lemma Q_negOf (L : Latin N) (o : Fin N) (z0 : Fin N)
    (hcomm : ∀ x y : Fin N, Commute (Q L o x) (Q L o y)) (hN : 0 < N) (x : Fin N) :
    Q L o (negOf L o z0 hcomm hN x) = (Q L o x)⁻¹ := by
  have h := Q_addOf L o z0 hcomm x (negOf L o z0 hcomm hN x)
  rw [addOf_add_negOf, Q_o] at h
  exact eq_inv_of_mul_eq_one_right h.symm

lemma addOf_negOf_add (L : Latin N) (o : Fin N) (z0 : Fin N)
    (hcomm : ∀ x y : Fin N, Commute (Q L o x) (Q L o y)) (hN : 0 < N) (x : Fin N) :
    addOf L o z0 hcomm (negOf L o z0 hcomm hN x) x = o := by
  apply Q_injective L o hN
  rw [Q_addOf, Q_negOf, inv_mul_cancel, Q_o]

/-- 输出重命名 `γ z = Q_z z₀` 是置换。 -/
lemma gammaOf_bijective (L : Latin N) (o : Fin N) (z0 : Fin N)
    (hcomm : ∀ x y : Fin N, Commute (Q L o x) (Q L o y)) (hN : 0 < N) :
    Function.Bijective (fun z : Fin N => Q L o z z0) := by
  constructor
  · intro x y hxy
    have h2 : (Q L o (addOf L o z0 hcomm (negOf L o z0 hcomm hN y) x)) z0 = z0 := by
      change Q L o x z0 = Q L o y z0 at hxy
      rw [Q_addOf, Equiv.Perm.mul_apply, Q_negOf, hxy, Equiv.Perm.inv_def]
      exact Equiv.symm_apply_apply (Q L o y) z0
    have h3 : addOf L o z0 hcomm (negOf L o z0 hcomm hN y) x = o :=
      Q_fix_imp_eq_o L o z0 _ h2
    have h4 : Q L o (addOf L o z0 hcomm (negOf L o z0 hcomm hN y) x) = Q L o o := by
      rw [h3]
    rw [Q_addOf, Q_negOf, Q_o] at h4
    have h5 : (Q L o y)⁻¹ * Q L o x = (Q L o y)⁻¹ * Q L o y := by
      rw [h4, inv_mul_cancel]
    exact Q_injective L o hN (mul_left_cancel h5)
  · intro z
    obtain ⟨x, hx⟩ := Q_surj_point L o z0 z
    exact ⟨x, hx⟩

/-- 输出重命名。 -/
noncomputable def gammaOf (L : Latin N) (o : Fin N) (z0 : Fin N)
    (hcomm : ∀ x y : Fin N, Commute (Q L o x) (Q L o y)) (hN : 0 < N) :
    Equiv.Perm (Fin N) :=
  Equiv.ofBijective _ (gammaOf_bijective L o z0 hcomm hN)

lemma gammaOf_apply (L : Latin N) (o : Fin N) (z0 : Fin N)
    (hcomm : ∀ x y : Fin N, Commute (Q L o x) (Q L o y)) (hN : 0 < N) (z : Fin N) :
    gammaOf L o z0 hcomm hN z = Q L o z z0 := rfl

/-- 列重命名 `β = P_o⁻¹ ∘ γ`。 -/
noncomputable def betaOf (L : Latin N) (o : Fin N) (z0 : Fin N)
    (hcomm : ∀ x y : Fin N, Commute (Q L o x) (Q L o y)) (hN : 0 < N) :
    Equiv.Perm (Fin N) :=
  (L.row o)⁻¹ * gammaOf L o z0 hcomm hN

lemma row_betaOf (L : Latin N) (o : Fin N) (z0 : Fin N)
    (hcomm : ∀ x y : Fin N, Commute (Q L o x) (Q L o y)) (hN : 0 < N) (y : Fin N) :
    L.row o (betaOf L o z0 hcomm hN y) = gammaOf L o z0 hcomm hN y := by
  unfold betaOf
  rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  exact Equiv.apply_symm_apply (L.row o) _

/-- 同位公式：行 = 输出重命名 ∘ 群表 ∘ 列重命名。 -/
lemma isotopy_formula (L : Latin N) (o : Fin N) (z0 : Fin N)
    (hcomm : ∀ x y : Fin N, Commute (Q L o x) (Q L o y)) (hN : 0 < N) :
    ∀ x y : Fin N, L.row x (betaOf L o z0 hcomm hN y) =
      gammaOf L o z0 hcomm hN (addOf L o z0 hcomm x y) := by
  intro x y
  rw [row_eq_Q L o x, Equiv.Perm.mul_apply, row_betaOf]
  show Q L o x (Q L o y z0) = Q L o (addOf L o z0 hcomm x y) z0
  rw [← Equiv.Perm.mul_apply, ← Q_addOf]

/-- 由上述数据组装交换群表。 -/
noncomputable def tableOf (L : Latin N) (o : Fin N) (z0 : Fin N)
    (hcomm : ∀ x y : Fin N, Commute (Q L o x) (Q L o y)) (hN : 0 < N) :
    AbelianGroupTable N where
  add := addOf L o z0 hcomm
  comm := addOf_comm L o z0 hcomm hN
  assoc := addOf_assoc L o z0 hcomm hN
  zero := o
  zero_add := addOf_zero_add L o z0 hcomm hN
  add_zero := addOf_add_zero L o z0 hcomm hN
  neg := negOf L o z0 hcomm hN
  add_neg := addOf_add_negOf L o z0 hcomm hN
  neg_add := addOf_negOf_add L o z0 hcomm hN

end RankAux

/-- B2 的「正向」：若交换计数达到 `N^4`（非空表），则 `L` 是阿贝尔群表的同位。 -/
theorem isAbelianIsotope_of_commCount {N : ℕ} (L : Latin N) (hN : 0 < N)
    (h : commCount L = N ^ 4) : IsAbelianIsotope L := by
  classical
  let o : Fin N := ⟨0, hN⟩
  let z0 : Fin N := ⟨0, hN⟩
  have hall := (commCount_eq_total_iff L).mp h
  have hcomm : ∀ x y : Fin N, Commute (RankAux.Q L o x) (RankAux.Q L o y) := by
    intro x y
    exact hall x o y o
  refine ⟨RankAux.tableOf L o z0 hcomm hN, Equiv.refl (Fin N),
    RankAux.betaOf L o z0 hcomm hN, RankAux.gammaOf L o z0 hcomm hN, ?_⟩
  intro x y
  simpa [RankAux.tableOf] using RankAux.isotopy_formula L o z0 hcomm hN x y

/-- B2 的组合主等价：`commCount = N^4` 当且仅当 `L` 是阿贝尔群表的同位（`N > 0`）。 -/
theorem comm_iff_abelian_isotope {N : ℕ} (hN : 0 < N) (L : Latin N) :
    commCount L = N ^ 4 ↔ IsAbelianIsotope L :=
  ⟨isAbelianIsotope_of_commCount L hN, commCount_of_isAbelianIsotope L⟩

end MathlibEnv.V5

/- ## PARTIAL 列表（未证条目，不得当作已证）

以下条目在题书 14 号 §B2/§C2a 中陈述，但本文件**没有**证明：

* `comm_implies_rankN`（题书 §B2 第 3 条）：`commCount L = N^4 → HasRankAtMost L N`。
  需要「相互交换的有限阶置换矩阵在 ℂ 上可同时对角化」或有限阿贝尔群特征表；
  本 Mathlib 版本没有现成的「交换族同时对角化」接口，本文件未接入该步骤。
  本文件已证的是它的逆向 `commCount_of_isAbelianIsotope`，以及
  `comm_iff_abelian_isotope`（`commCount = N^4 ↔ IsAbelianIsotope`，`N > 0`）。
* `rankN_implies_comm`（题书 §B2 第 2 条）：`HasRankAtMost L N → commCount L = N^4`。
  题书路线（`M_x = U diag(u_i x) V`，参考片可逆 ⇒ `M_x M_o⁻¹` 同时相似于对角阵）
  需要矩阵可逆性与相似标准形的形式化，本文件未做。
  因此题书 §B2 的三角等价
  「`commCount = N^4` ⇔ 阿贝尔群同位 ⇔ `R_ℂ = N`」在本文件中只完成了前两项
  与 `R_ℂ ≥ N`（`no_rank_below_N`）的方向，`R_ℂ = N` 的两端均未闭合。
* C2a 的外部 Alder--Strassen 下界 `R(A) ≥ 2 dim A − t(A)`：本文件只证了自然数不等式
  `N^3 R + C ≥ 2N^4 ⇒ R ≥ 2N − k`（`count_lower_bound`，外部下界作为**显式假设** `h`），
  没有也不声称机检了外部下界本身；群表计数 `C = kN^3` 留给 `V5/Groups.lean`。
-/


