/-
# MathlibEnv.V6R21.Finite

R21 题书 §S1（S1a/S1b/S1c）与 §S4+① 的有限代数部分，命名空间 `MathlibEnv.V6R21.Finite`。

内容分层：

1. 行向量 `rowMul`、一范数 `l1Norm`、行绝对值和不超过 1 的矩阵类 `RowAbsLeOne`；
   `Tmat/Pmat/Dmat` 属于该类，乘积保持该类 ⇒ 每个矩阵链的行一范数不增。
2. 0/1 词的**有限平均** `avgMat`（长度 `L` 的全部输入词上的平均，带 Walsh 符号），
   以及逐层递推 `avgMat A (L+1) = D * avgMat (A.erase (L+1)) L`（当 `L+1 ∈ A`）/ `P * avgMat A L`。
3. 矩阵链 `chainMat`（按滞后从老到新乘 `D`/`P`）与主定理 `walsh_word_product`：
   `a_A` 的有限平均等于矩阵乘积。附单点 `u P^{m-1}`、双点 `{1,3} = π D P D`、
   从老端切出的递推 `D P^{h-h'-1} * a_{A.erase h}`、以及补齐/平移引理。
4. S1b `no_skipped_order`：按最新被选位 `m = min B` 平移，`a_B = a_C · D · P^{m-1}`，
   故 `s` 阶全零 ⇒ `s+1` 阶全零（再归纳到更高阶）。
5. S1a `lag_one_zero_iff_permutations`：五个条件等价。
6. S4+① `fixed_parity_bayes_bound`：由状态猜 `χ_A` 的最优正确率 `(1+‖a_A‖₁)/2 ≤ (1+‖u‖₁)/2`。
7. S1c `rolling_parity_requires_window`：滚动奇偶报告机的状态数下界 `2^L ≤ r`。

所有结论都是有限代数的（无谱、无极限）；依赖无穷过去/概率空间的解释写在 docstring 里，不作 Lean 断言。
-/
import MathlibEnv.V6R21.Basic

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R21.Finite

variable {r : ℕ}

/-! ## 1. 行向量、一范数、行绝对值和 -/

/-- 行向量乘矩阵：`(v * A) j = ∑ i, v i * A i j`。 -/
def rowMul (v : Fin r → ℚ) (A : Matrix (Fin r) (Fin r) ℚ) : Fin r → ℚ :=
  fun j => ∑ i, v i * A i j

/-- 一范数 `‖v‖₁ = ∑ j |v j|`（题书 §S4+① 用的就是它）。 -/
def l1Norm (v : Fin r → ℚ) : ℚ := ∑ j, |v j|

/-- 行绝对值和不超过 1 的方阵类（确定转移、`P`、`D` 都在其中，且乘积封闭）。 -/
def RowAbsLeOne (A : Matrix (Fin r) (Fin r) ℚ) : Prop := ∀ i, ∑ j, |A i j| ≤ 1

@[simp] theorem rowMul_apply (v : Fin r → ℚ) (A : Matrix (Fin r) (Fin r) ℚ) (j : Fin r) :
    rowMul v A j = ∑ i, v i * A i j := rfl

theorem rowMul_add (v₁ v₂ : Fin r → ℚ) (A : Matrix (Fin r) (Fin r) ℚ) :
    rowMul (v₁ + v₂) A = rowMul v₁ A + rowMul v₂ A := by
  ext j
  simp only [rowMul, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem rowMul_smul (c : ℚ) (v : Fin r → ℚ) (A : Matrix (Fin r) (Fin r) ℚ) :
    rowMul (c • v) A = c • rowMul v A := by
  ext j
  simp only [rowMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => by ring)

theorem rowMul_zero (A : Matrix (Fin r) (Fin r) ℚ) : rowMul 0 A = 0 := by
  funext j
  simp [rowMul]

/-- 行向量的乘法结合律：`(v * A) * B = v * (A * B)`。 -/
theorem rowMul_mul (v : Fin r → ℚ) (A B : Matrix (Fin r) (Fin r) ℚ) :
    rowMul (rowMul v A) B = rowMul v (A * B) := by
  ext k
  simp only [rowMul, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => by ring)

/-- `u = π D` 就是 `rowMul π Dmat`（定义相同）。 -/
theorem rowMul_dmat_eq_uVec (M : Machine r) (π : Fin r → ℚ) :
    rowMul π M.Dmat = M.uVec π := rfl

theorem l1Norm_nonneg (v : Fin r → ℚ) : 0 ≤ l1Norm v :=
  Finset.sum_nonneg (fun j _ => abs_nonneg _)

theorem l1Norm_zero_iff (v : Fin r → ℚ) : l1Norm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext j
    have hsum : ∑ k, |v k| = 0 := h
    have hpos : ∀ k ∈ (Finset.univ : Finset (Fin r)), (0 : ℚ) ≤ |v k| := fun k _ => abs_nonneg _
    have := (Finset.sum_eq_zero_iff_of_nonneg hpos).mp hsum j (Finset.mem_univ j)
    exact abs_eq_zero.mp this
  · intro h
    simp [l1Norm, h]

/-- 单个矩阵的行绝对值和：`Tmat` 每行恰有一个 1。 -/
theorem Tmat_rowAbs_sum (M : Machine r) (a : Bool) (i : Fin r) :
    ∑ j, |M.Tmat a i j| = 1 := by
  rw [Finset.sum_eq_single (if a then M.step1 i else M.step0 i)]
  · simp [Machine.Tmat_unfold]
  · intro j _ hj
    have h : M.Tmat a i j = 0 := by
      rw [Machine.Tmat_unfold]
      exact if_neg (Ne.symm hj)
    simp [h]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem Tmat_rowAbsLeOne (M : Machine r) (a : Bool) : RowAbsLeOne (M.Tmat a) := by
  intro i
  rw [Tmat_rowAbs_sum]

theorem Pmat_rowAbsLeOne (M : Machine r) : RowAbsLeOne M.Pmat := by
  intro i
  have h0 : ∑ j, |M.Tmat false i j| = 1 := Tmat_rowAbs_sum M false i
  have h1 : ∑ j, |M.Tmat true i j| = 1 := Tmat_rowAbs_sum M true i
  calc ∑ j, |M.Pmat i j|
      ≤ ∑ j, (|M.Tmat false i j| + |M.Tmat true i j|) / 2 := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        rw [Machine.Pmat_unfold, abs_div]
        have habs : |M.Tmat false i j + M.Tmat true i j|
            ≤ |M.Tmat false i j| + |M.Tmat true i j| := abs_add_le _ _
        linarith
    _ = 1 := by
        rw [← Finset.sum_div]
        rw [Finset.sum_add_distrib, h0, h1]
        norm_num

theorem Dmat_rowAbsLeOne (M : Machine r) : RowAbsLeOne M.Dmat := by
  intro i
  have h0 : ∑ j, |M.Tmat false i j| = 1 := Tmat_rowAbs_sum M false i
  have h1 : ∑ j, |M.Tmat true i j| = 1 := Tmat_rowAbs_sum M true i
  calc ∑ j, |M.Dmat i j|
      ≤ ∑ j, (|M.Tmat true i j| + |M.Tmat false i j|) / 2 := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        rw [Machine.Dmat_unfold, abs_div]
        have habs : |M.Tmat true i j - M.Tmat false i j|
            ≤ |M.Tmat true i j| + |M.Tmat false i j| := by
          simpa using abs_sub (M.Tmat true i j) (M.Tmat false i j)
        linarith
    _ = 1 := by
        rw [← Finset.sum_div]
        rw [Finset.sum_add_distrib, h0, h1]
        norm_num

theorem one_rowAbsLeOne : RowAbsLeOne (1 : Matrix (Fin r) (Fin r) ℚ) := by
  intro i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have h : (1 : Matrix (Fin r) (Fin r) ℚ) i j = 0 := by
      simp [Matrix.one_apply, Ne.symm hj]
    simp [h]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem RowAbsLeOne.mul {A B : Matrix (Fin r) (Fin r) ℚ}
    (hA : RowAbsLeOne A) (hB : RowAbsLeOne B) : RowAbsLeOne (A * B) := by
  intro i
  calc ∑ j, |(A * B) i j|
      ≤ ∑ j, ∑ k, |A i k| * |B k j| := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        rw [Matrix.mul_apply]
        refine le_trans (abs_sum_le_sum_abs _ _) (le_of_eq ?_)
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [abs_mul]
    _ = ∑ k, |A i k| * (∑ j, |B k j|) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.mul_sum]
    _ ≤ ∑ k, |A i k| * 1 := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        exact mul_le_mul_of_nonneg_left (hB k) (abs_nonneg _)
    _ ≤ 1 := by simpa using hA i

/-- 行绝对值和不超过 1 的矩阵不增大行向量的一范数。 -/
theorem l1Norm_rowMul_le {v : Fin r → ℚ} {A : Matrix (Fin r) (Fin r) ℚ}
    (hA : RowAbsLeOne A) : l1Norm (rowMul v A) ≤ l1Norm v := by
  calc l1Norm (rowMul v A)
      = ∑ j, |∑ i, v i * A i j| := rfl
    _ ≤ ∑ j, ∑ i, |v i| * |A i j| := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        refine le_trans (abs_sum_le_sum_abs _ _) (le_of_eq ?_)
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [abs_mul]
    _ = ∑ i, |v i| * (∑ j, |A i j|) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
    _ ≤ ∑ i, |v i| * 1 := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        exact mul_le_mul_of_nonneg_left (hA i) (abs_nonneg (v i))
    _ = l1Norm v := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [mul_one]

/-! ## 2. 有限输入词、Walsh 符号与有限平均 -/

/-- 长度 `L` 的 0/1 输入词。索引 `0` 是最新一位（滞后 1），索引 `i` 是滞后 `i + 1`。 -/
abbrev Word (L : ℕ) := Fin L → Bool

/-- 滞后 `m` 的 Walsh 符号 `2X - 1`，取自词的索引 `m - 1`。越界（`m - 1 ≥ L`）时取 `0`；
合法范围由假设 `1 ≤ m ≤ L` 保证，因此不影响本文件的所有陈述。 -/
def signAt {L : ℕ} (w : Word L) (m : ℕ) : ℚ :=
  if h : m - 1 < L then (if w ⟨m - 1, h⟩ then (1 : ℚ) else -1) else 0

/-- 滞后集合 `A` 上的 Walsh 符号乘积 `∏_{m ∈ A} S_m`。 -/
def signProd {L : ℕ} (w : Word L) (A : Finset ℕ) : ℚ := ∏ m ∈ A, signAt w m

/-- 词的路径矩阵：按时间顺序乘 `T`，最老一位在最左。 -/
def pathMat (M : Machine r) : (L : ℕ) → Word L → Matrix (Fin r) (Fin r) ℚ
  | 0, _ => 1
  | L + 1, w => M.Tmat (w (Fin.last L)) * pathMat M L (Fin.init w)

/-- 矩阵链：按滞后从老到新，每层乘 `D`（该层滞后属于 `A`）或 `P`。 -/
def chainMat (M : Machine r) (A : Finset ℕ) : ℕ → Matrix (Fin r) (Fin r) ℚ
  | 0 => 1
  | L + 1 => (if L + 1 ∈ A then M.Dmat else M.Pmat) * chainMat M A L

/-- 滞后集合的最大元（空集记为 `0`）。 -/
def maxLag (A : Finset ℕ) : ℕ := A.sup id

theorem pathMat_zero (M : Machine r) (w : Word 0) : pathMat M 0 w = 1 := rfl

theorem pathMat_succ (M : Machine r) {L : ℕ} (w : Word (L + 1)) :
    pathMat M (L + 1) w = M.Tmat (w (Fin.last L)) * pathMat M L (Fin.init w) := rfl

theorem chainMat_zero (M : Machine r) (A : Finset ℕ) : chainMat M A 0 = 1 := rfl

theorem chainMat_succ (M : Machine r) (A : Finset ℕ) (L : ℕ) :
    chainMat M A (L + 1)
      = (if L + 1 ∈ A then M.Dmat else M.Pmat) * chainMat M A L := rfl

/-- 路径矩阵在「最老一位」处的分裂。 -/
theorem pathMat_snoc (M : Machine r) {L : ℕ} (w' : Word L) (x : Bool) :
    pathMat M (L + 1) (Fin.snoc w' x) = M.Tmat x * pathMat M L w' := by
  rw [pathMat_succ, Fin.init_snoc, Fin.snoc_last]

/-! ### 2.1 词按「最老一位」分裂的求和分解 -/

/-- `(Word L × Bool) ≃ Word (L+1)`：把新的一位放在最老（索引 `L`）处。 -/
def snocEquiv (L : ℕ) : (Word L × Bool) ≃ Word (L + 1) where
  toFun p := Fin.snoc (α := fun _ : Fin (L + 1) => Bool) p.1 p.2
  invFun w := (Fin.init w, w (Fin.last L))
  left_inv p := by
    have h1 : Fin.init (Fin.snoc (α := fun _ : Fin (L + 1) => Bool) p.1 p.2) = p.1 := by
      funext i
      exact Fin.snoc_castSucc (α := fun _ : Fin (L + 1) => Bool) p.2 p.1 i
    have h2 : Fin.snoc (α := fun _ : Fin (L + 1) => Bool) p.1 p.2 (Fin.last L) = p.2 :=
      Fin.snoc_last (α := fun _ : Fin (L + 1) => Bool) p.2 p.1
    exact Prod.ext h1 h2
  right_inv w := Fin.snoc_init_self w

/-- 对全部长 `L+1` 的词求和 = 对「前缀 × 最老一位」求和。 -/
theorem sum_snoc {G : Type*} [AddCommMonoid G] {L : ℕ} (f : Word (L + 1) → G) :
    ∑ w : Word (L + 1), f w
      = ∑ w' : Word L, ∑ x : Bool,
          f (Fin.snoc (α := fun _ : Fin (L + 1) => Bool) w' x) := by
  rw [← Equiv.sum_comp (snocEquiv L) f]
  rw [Fintype.sum_prod_type]
  rfl

/-! ### 2.2 Walsh 符号在分裂下的行为 -/

theorem signAt_snoc_of_lt {L : ℕ} (w' : Word L) (x : Bool) {m : ℕ} (h : m - 1 < L) :
    signAt (Fin.snoc w' x) m = signAt w' m := by
  unfold signAt
  have h' : m - 1 < L + 1 := Nat.lt_succ_of_lt h
  rw [dif_pos h', dif_pos h]
  have hval : (⟨m - 1, h'⟩ : Fin (L + 1)) = Fin.castSucc (⟨m - 1, h⟩ : Fin L) := by
    apply Fin.ext
    rfl
  rw [hval, Fin.snoc_castSucc]

theorem signAt_snoc_last {L : ℕ} (w' : Word L) (x : Bool) :
    signAt (Fin.snoc w' x) (L + 1) = if x then (1 : ℚ) else -1 := by
  unfold signAt
  have h : L + 1 - 1 < L + 1 := by omega
  rw [dif_pos h]
  have hval : (⟨L + 1 - 1, h⟩ : Fin (L + 1)) = Fin.last L := by
    apply Fin.ext
    simp
  rw [hval, Fin.snoc_last]

/-- 符号乘积在「最老一位」处的分裂：`A` 的滞后都落在 `[1, L+1]` 内。 -/
theorem signProd_snoc {L : ℕ} (w' : Word L) (x : Bool) (A : Finset ℕ)
    (hA : ∀ m ∈ A, 1 ≤ m) (hAle : ∀ m ∈ A, m ≤ L + 1) :
    signProd (Fin.snoc w' x) A
      = (if L + 1 ∈ A then (if x then (1 : ℚ) else -1) else 1)
          * signProd w' (A.erase (L + 1)) := by
  unfold signProd
  by_cases hmem : L + 1 ∈ A
  · rw [if_pos hmem]
    have hprod1 : ∏ m ∈ A, signAt (Fin.snoc w' x) m
        = signAt (Fin.snoc w' x) (L + 1)
            * ∏ m ∈ A.erase (L + 1), signAt (Fin.snoc w' x) m := by
      conv_lhs => rw [← Finset.insert_erase hmem]
      rw [Finset.prod_insert (by simp : L + 1 ∉ A.erase (L + 1))]
    have hprod2 : ∏ m ∈ A.erase (L + 1), signAt (Fin.snoc w' x) m
        = ∏ m ∈ A.erase (L + 1), signAt w' m := by
      refine Finset.prod_congr rfl (fun m hm => ?_)
      have hmA : m ∈ A := Finset.mem_of_mem_erase hm
      have hmne : m ≠ L + 1 := (Finset.mem_erase.mp hm).1
      have hm1 : 1 ≤ m := hA m hmA
      have hle : m ≤ L := by
        have := hAle m hmA
        omega
      exact signAt_snoc_of_lt w' x (m := m) (by omega)
    rw [hprod1, hprod2, signAt_snoc_last]
  · rw [if_neg hmem, one_mul, Finset.erase_eq_of_notMem hmem]
    refine Finset.prod_congr rfl (fun m hm => ?_)
    have hm1 : 1 ≤ m := hA m hm
    have hmle : m ≤ L + 1 := hAle m hm
    have hmne : m ≠ L + 1 := by
      intro h
      exact hmem (h ▸ hm)
    exact signAt_snoc_of_lt w' x (m := m) (by omega)

/-! ### 2.3 有限平均 `avgMat` 与逐层递推 -/

/-- 长度 `L` 的全部 `0/1` 输入词上的有限 Walsh 平均（矩阵形式）。

它只依赖有限个数的词（`2^L` 个），因此不需要无穷过去或概率空间。 -/
def avgMat (M : Machine r) (A : Finset ℕ) (L : ℕ) : Matrix (Fin r) (Fin r) ℚ :=
  (1 / (2 : ℚ) ^ L) • ∑ w : Word L, signProd w A • pathMat M L w

theorem tmat_add_eq_two_smul_pmat (M : Machine r) :
    M.Tmat true + M.Tmat false = 2 • M.Pmat := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Machine.Pmat_unfold]
  ring

theorem tmat_sub_eq_two_smul_dmat (M : Machine r) :
    M.Tmat true - M.Tmat false = 2 • M.Dmat := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Machine.Dmat_unfold]
  ring

/-- 括号化：`∑ x, s • (T_x * P) = s • (2 • (P * P))`。 -/
theorem sum_bool_smul_tmat (M : Machine r) (s : ℚ) (P : Matrix (Fin r) (Fin r) ℚ) :
    ∑ x : Bool, s • (M.Tmat x * P) = s • ((2 : ℚ) • (M.Pmat * P)) := by
  rw [Fintype.sum_bool]
  rw [← smul_add, ← Matrix.add_mul, tmat_add_eq_two_smul_pmat, Matrix.smul_mul]
  rfl

/-- 带符号的括号化：`∑ x, (2x-1) • (T_x * P) = 2 • (D * P)`。 -/
theorem sum_bool_sign_smul_tmat (M : Machine r) (P : Matrix (Fin r) (Fin r) ℚ) :
    ∑ x : Bool, (if x then (1 : ℚ) else -1) • (M.Tmat x * P)
      = (2 : ℚ) • (M.Dmat * P) := by
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
  rw [show ((-1 : ℚ) • (M.Tmat false * P)) = -(M.Tmat false * P) by simp]
  rw [← sub_eq_add_neg, ← Matrix.sub_mul, tmat_sub_eq_two_smul_dmat, Matrix.smul_mul]
  rfl

/-- `D` 侧的递推：最老一位被选中时。 -/
theorem avgMat_succ_mem (M : Machine r) (A : Finset ℕ) (L : ℕ) (hmem : L + 1 ∈ A)
    (hA : ∀ m ∈ A, 1 ≤ m) (hAle : ∀ m ∈ A, m ≤ L + 1) :
    avgMat M A (L + 1) = M.Dmat * avgMat M (A.erase (L + 1)) L := by
  have hinner : ∀ w' : Word L,
      ∑ x : Bool, signProd (Fin.snoc w' x) A • pathMat M (L + 1) (Fin.snoc w' x)
        = signProd w' (A.erase (L + 1))
            • ((2 : ℚ) • (M.Dmat * pathMat M L w')) := by
    intro w'
    have hs : ∀ x : Bool, signProd (Fin.snoc w' x) A
        = (if x then (1 : ℚ) else -1) * signProd w' (A.erase (L + 1)) := by
      intro x
      rw [signProd_snoc w' x A hA hAle, if_pos hmem]
    calc ∑ x : Bool, signProd (Fin.snoc w' x) A • pathMat M (L + 1) (Fin.snoc w' x)
        = ∑ x : Bool, ((if x then (1 : ℚ) else -1) * signProd w' (A.erase (L + 1)))
            • (M.Tmat x * pathMat M L w') := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [hs x, pathMat_snoc]
      _ = ∑ x : Bool, signProd w' (A.erase (L + 1))
            • ((if x then (1 : ℚ) else -1) • (M.Tmat x * pathMat M L w')) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [mul_comm (if x then (1 : ℚ) else -1) (signProd w' (A.erase (L + 1))),
            smul_smul]
      _ = signProd w' (A.erase (L + 1))
            • ∑ x : Bool, (if x then (1 : ℚ) else -1) • (M.Tmat x * pathMat M L w') :=
          (Finset.smul_sum).symm
      _ = signProd w' (A.erase (L + 1))
            • ((2 : ℚ) • (M.Dmat * pathMat M L w')) := by
          rw [sum_bool_sign_smul_tmat]
  have hW : ∑ w' : Word L, signProd w' (A.erase (L + 1))
        • ((2 : ℚ) • (M.Dmat * pathMat M L w'))
      = (2 : ℚ) • (M.Dmat * ∑ w' : Word L,
          signProd w' (A.erase (L + 1)) • pathMat M L w') := by
    have h1 : ∀ w' : Word L, signProd w' (A.erase (L + 1))
        • ((2 : ℚ) • (M.Dmat * pathMat M L w'))
        = (2 : ℚ) • (signProd w' (A.erase (L + 1)) • (M.Dmat * pathMat M L w')) := by
      intro w'
      rw [smul_smul, smul_smul, mul_comm (signProd w' (A.erase (L + 1))) 2]
    simp only [h1]
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun w' _ => ?_)
    rw [Matrix.mul_smul]
  unfold avgMat
  rw [sum_snoc]
  simp only [hinner, hW]
  have hsc : (1 / (2 : ℚ) ^ (L + 1)) * 2 = 1 / (2 : ℚ) ^ L := by
    rw [pow_succ]
    field_simp
  rw [smul_smul, hsc, Matrix.mul_smul]

/-- `P` 侧的递推：最老一位未被选中时。 -/
theorem avgMat_succ_notMem (M : Machine r) (A : Finset ℕ) (L : ℕ) (hmem : L + 1 ∉ A)
    (hA : ∀ m ∈ A, 1 ≤ m) (hAle : ∀ m ∈ A, m ≤ L + 1) :
    avgMat M A (L + 1) = M.Pmat * avgMat M A L := by
  have hinner : ∀ w' : Word L,
      ∑ x : Bool, signProd (Fin.snoc w' x) A • pathMat M (L + 1) (Fin.snoc w' x)
        = signProd w' A • ((2 : ℚ) • (M.Pmat * pathMat M L w')) := by
    intro w'
    have hs : ∀ x : Bool, signProd (Fin.snoc w' x) A = signProd w' A := by
      intro x
      rw [signProd_snoc w' x A hA hAle, if_neg hmem, one_mul,
        Finset.erase_eq_of_notMem hmem]
    calc ∑ x : Bool, signProd (Fin.snoc w' x) A • pathMat M (L + 1) (Fin.snoc w' x)
        = ∑ x : Bool, signProd w' A • (M.Tmat x * pathMat M L w') := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [hs x, pathMat_snoc]
      _ = signProd w' A • ∑ x : Bool, (M.Tmat x * pathMat M L w') := (Finset.smul_sum).symm
      _ = signProd w' A • ((2 : ℚ) • (M.Pmat * pathMat M L w')) := by
          rw [Fintype.sum_bool, ← Matrix.add_mul, tmat_add_eq_two_smul_pmat,
            Matrix.smul_mul]
          rfl
  have hW : ∑ w' : Word L, signProd w' A • ((2 : ℚ) • (M.Pmat * pathMat M L w'))
      = (2 : ℚ) • (M.Pmat * ∑ w' : Word L, signProd w' A • pathMat M L w') := by
    have h1 : ∀ w' : Word L, signProd w' A • ((2 : ℚ) • (M.Pmat * pathMat M L w'))
        = (2 : ℚ) • (signProd w' A • (M.Pmat * pathMat M L w')) := by
      intro w'
      rw [smul_smul, smul_smul, mul_comm (signProd w' A) 2]
    simp only [h1]
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun w' _ => ?_)
    rw [Matrix.mul_smul]
  unfold avgMat
  rw [sum_snoc]
  simp only [hinner, hW]
  have hsc : (1 / (2 : ℚ) ^ (L + 1)) * 2 = 1 / (2 : ℚ) ^ L := by
    rw [pow_succ]
    field_simp
  rw [smul_smul, hsc, Matrix.mul_smul]

/-- 空滞后集的基础情形：长度 `0` 的平均就是恒等矩阵。 -/
theorem avgMat_zero (M : Machine r) (A : Finset ℕ)
    (hA : ∀ m ∈ A, 1 ≤ m) (h0 : ∀ m ∈ A, m ≤ 0) : avgMat M A 0 = 1 := by
  have hAe : A = ∅ := by
    by_contra hne
    obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have h1 := hA m hm
    have h2 := h0 m hm
    omega
  unfold avgMat
  rw [hAe]
  have hone : ∀ w : Word 0,
      signProd w (∅ : Finset ℕ) • pathMat M 0 w = (1 : Matrix (Fin r) (Fin r) ℚ) := by
    intro w
    rw [pathMat_zero]
    simp [signProd]
  have hcard : Fintype.card (Word 0) = 1 := by
    simp [Word, Fintype.card_fun]
  have hsum : ∑ w : Word 0, signProd w (∅ : Finset ℕ) • pathMat M 0 w = 1 := by
    simp only [hone]
    rw [Finset.sum_const, Finset.card_univ, hcard, one_smul]
  rw [hsum]
  rw [show (1 / (2 : ℚ) ^ 0) = 1 by norm_num, one_smul]

/-- 矩阵链的「同层兼容」改写：只关心 `[1, L]` 内的成员关系。 -/
theorem chainMat_congr (M : Machine r) (A B : Finset ℕ) :
    ∀ L : ℕ, (∀ m, 1 ≤ m → m ≤ L → (m ∈ A ↔ m ∈ B)) →
      chainMat M A L = chainMat M B L
  | 0, _ => rfl
  | L + 1, h => by
      rw [chainMat_succ, chainMat_succ]
      have hmem : L + 1 ∈ A ↔ L + 1 ∈ B := h (L + 1) (by omega) (by omega)
      have hIH : chainMat M A L = chainMat M B L :=
        chainMat_congr M A B L (fun m hm1 hmL => h m hm1 (by omega))
      by_cases hh : L + 1 ∈ A
      · rw [if_pos hh, if_pos (hmem.mp hh), hIH]
      · rw [if_neg hh, if_neg (fun hB => hh (hmem.mpr hB)), hIH]

/-- 有限平均 = 矩阵链（对长度归纳；全部是有限和，没有取极限）。 -/
theorem avgMat_eq_chain (M : Machine r) (A : Finset ℕ) :
    ∀ L : ℕ, (∀ m ∈ A, 1 ≤ m) → (∀ m ∈ A, m ≤ L) → avgMat M A L = chainMat M A L
  | 0, hA, h0 => avgMat_zero M A hA h0
  | L + 1, hA, hAle => by
      by_cases hmem : L + 1 ∈ A
      · rw [avgMat_succ_mem M A L hmem hA hAle, chainMat_succ, if_pos hmem]
        have hcongr : chainMat M A L = chainMat M (A.erase (L + 1)) L := by
          refine chainMat_congr M A (A.erase (L + 1)) L (fun m hm1 hmL => ?_)
          rw [Finset.mem_erase]
          constructor
          · intro hm
            exact ⟨by omega, hm⟩
          · intro hm
            exact hm.2
        rw [hcongr, avgMat_eq_chain M (A.erase (L + 1)) L
          (fun m hm => hA m (Finset.mem_of_mem_erase hm))
          (fun m hm => by
            have hne : m ≠ L + 1 := (Finset.mem_erase.mp hm).1
            have := hAle m (Finset.mem_of_mem_erase hm)
            omega)]
      · rw [avgMat_succ_notMem M A L hmem hA hAle, chainMat_succ, if_neg hmem,
          avgMat_eq_chain M A L hA (fun m hm => by
            have hmne : m ≠ L + 1 := by
              intro h
              exact hmem (h ▸ hm)
            have := hAle m hm
            omega)]

/-! ## 3. Walsh 系数 `a_A`、词乘积定理与显式乘积 -/

/-- 最大滞后在集合中的元素处达到。 -/
theorem le_maxLag (A : Finset ℕ) {m : ℕ} (hm : m ∈ A) : m ≤ maxLag A :=
  Finset.le_sup (f := id) hm

/-- 最大滞后确实是上界。 -/
theorem maxLag_le (A : Finset ℕ) {m : ℕ} (hm : m ∈ A) : m ≤ maxLag A := le_maxLag A hm

theorem maxLag_eq (A : Finset ℕ) {m : ℕ} (hm : m ∈ A) (hle : ∀ k ∈ A, k ≤ m) :
    maxLag A = m := by
  unfold maxLag
  exact le_antisymm (Finset.sup_le hle) (Finset.le_sup (f := id) hm)

theorem maxLag_singleton (m : ℕ) : maxLag {m} = m :=
  maxLag_eq {m} (Finset.mem_singleton_self m) (by
    intro k hk
    rw [Finset.mem_singleton] at hk
    omega)

/-- Walsh 系数向量 `a_A`：长度 `maxLag A` 的全部 0/1 词上的有限平均。

对强连通机与平稳 `π`，它就是 `a_A(j) = E[1{Q_t = j} ∏_{m∈A} S_m]`；
这种无穷过去/概率空间的解释只写在文档里，Lean 中只断言有限平均。 -/
def walshVec (M : Machine r) (π : Fin r → ℚ) (A : Finset ℕ) : Fin r → ℚ :=
  rowMul π (avgMat M A (maxLag A))

/-- **S1 主定理：有限词平均 = 矩阵乘积**（题书 §S1 的 `a_A` 公式）。

`a_A = π · M(A)`，其中 `M(A)` 是 `chainMat`（按滞后从老到新，选中位乘 `D`、未选位乘 `P`）。
证明路线：把长度 `L` 的平均按最老一位分裂，得到 `avgMat` 的递推，再对 `L` 归纳
（`avgMat_eq_chain`）；全程只是有限和，没有取任何极限。 -/
theorem walsh_word_product (M : Machine r) (π : Fin r → ℚ) (A : Finset ℕ)
    (hA : ∀ m ∈ A, 1 ≤ m) :
    walshVec M π A = rowMul π (chainMat M A (maxLag A)) := by
  unfold walshVec
  rw [avgMat_eq_chain M A (maxLag A) hA (fun m hm => le_maxLag A hm)]

/-- 若前 `L` 层都不在 `A` 中，矩阵链退化为 `P^L`。 -/
theorem chainMat_of_notMem (M : Machine r) (A : Finset ℕ) :
    ∀ L : ℕ, (∀ j, 1 ≤ j → j ≤ L → j ∉ A) → chainMat M A L = M.Pmat ^ L
  | 0, _ => rfl
  | L + 1, h => by
      rw [chainMat_succ]
      have hnot : L + 1 ∉ A := h (L + 1) (by omega) (by omega)
      rw [if_neg hnot, chainMat_of_notMem M A L (fun j hj1 hjL => h j hj1 (by omega)),
        pow_succ']

/-- 矩阵链的每个因子行绝对值和都 ≤ 1，故链本身也在 `RowAbsLeOne` 中。 -/
theorem chainMat_rowAbsLeOne (M : Machine r) (A : Finset ℕ) :
    ∀ L : ℕ, RowAbsLeOne (chainMat M A L)
  | 0 => one_rowAbsLeOne
  | L + 1 => by
      rw [chainMat_succ]
      by_cases h : L + 1 ∈ A
      · rw [if_pos h]
        exact (Dmat_rowAbsLeOne M).mul (chainMat_rowAbsLeOne M A L)
      · rw [if_neg h]
        exact (Pmat_rowAbsLeOne M).mul (chainMat_rowAbsLeOne M A L)

/-- 单点的矩阵链：`M({m}) = D P^{m-1}`。 -/
theorem chainMat_single (M : Machine r) (m : ℕ) (hm : 1 ≤ m) :
    chainMat M {m} m = M.Dmat * M.Pmat ^ (m - 1) := by
  cases m with
  | zero => omega
  | succ k =>
      rw [chainMat_succ]
      have hmem : k + 1 ∈ ({k + 1} : Finset ℕ) := Finset.mem_singleton_self (k + 1)
      rw [if_pos hmem]
      congr 1
      rw [chainMat_of_notMem M {k + 1} k]
      · rfl
      · intro j _ hjL hjmem
        rw [Finset.mem_singleton] at hjmem
        omega

/-- 双点 `{1,3}` 的矩阵链：`M({1,3}) = D P D`（题书 §S1 的例子）。 -/
theorem chainMat_pair_one_three (M : Machine r) :
    chainMat M ({1, 3} : Finset ℕ) 3 = M.Dmat * M.Pmat * M.Dmat := by
  rw [chainMat_succ, chainMat_succ, chainMat_succ, chainMat_zero, Matrix.mul_one,
    Matrix.mul_assoc]
  norm_num

/-- 单点系数：`a_{m} = u P^{m-1}`（最新位 `m = 1` 时就是 `u`）。 -/
theorem walshVec_single (M : Machine r) (π : Fin r → ℚ) (m : ℕ) (hm : 1 ≤ m) :
    walshVec M π {m} = rowMul π (M.Dmat * M.Pmat ^ (m - 1)) := by
  have hA : ∀ k ∈ ({m} : Finset ℕ), 1 ≤ k := by
    intro k hk
    rw [Finset.mem_singleton] at hk
    omega
  rw [walsh_word_product M π {m} hA, maxLag_singleton, chainMat_single M m hm]

/-- 最新一位的系数就是 `u = πD`。 -/
theorem walshVec_one (M : Machine r) (π : Fin r → ℚ) : walshVec M π {1} = M.uVec π := by
  rw [walshVec_single M π 1 le_rfl, Nat.sub_self, pow_zero, Matrix.mul_one,
    rowMul_dmat_eq_uVec]

/-- 双点 `{1,3}` 的系数：`a_{1,3} = π D P D`。 -/
theorem walshVec_pair_one_three (M : Machine r) (π : Fin r → ℚ) :
    walshVec M π ({1, 3} : Finset ℕ) = rowMul π (M.Dmat * M.Pmat * M.Dmat) := by
  have hA : ∀ k ∈ ({1, 3} : Finset ℕ), 1 ≤ k := by
    intro k hk
    rw [Finset.mem_insert, Finset.mem_singleton] at hk
    omega
  have hmax : maxLag ({1, 3} : Finset ℕ) = 3 :=
    maxLag_eq {1, 3} (by norm_num) (by
      intro k hk
      rw [Finset.mem_insert, Finset.mem_singleton] at hk
      omega)
  rw [walsh_word_product M π {1, 3} hA, hmax, chainMat_pair_one_three]

/-! ## 4. S1b：不能跳阶（`no_skipped_order`） -/

/-- 把滞后集 `B` 在「最新被选位」`m ∈ B` 处平移：去掉 `m`，其余都减 `m`。 -/
def shiftBelow (B : Finset ℕ) (m : ℕ) : Finset ℕ := (B.erase m).image (fun b => b - m)

theorem mem_shiftBelow {B : Finset ℕ} {m : ℕ} (hmin : ∀ b ∈ B, m ≤ b) {c : ℕ}
    (hc : 1 ≤ c) : c ∈ shiftBelow B m ↔ c + m ∈ B := by
  unfold shiftBelow
  rw [Finset.mem_image]
  constructor
  · rintro ⟨b, hb, hbeq⟩
    rw [Finset.mem_erase] at hb
    have hbge : m ≤ b := hmin b hb.2
    have : b = c + m := by omega
    rw [this] at hb
    exact hb.2
  · intro hmem
    refine ⟨c + m, ?_, by omega⟩
    rw [Finset.mem_erase]
    exact ⟨by omega, hmem⟩

theorem card_shiftBelow {B : Finset ℕ} {m : ℕ} (hm : m ∈ B) (hmin : ∀ b ∈ B, m ≤ b) :
    (shiftBelow B m).card = B.card - 1 := by
  unfold shiftBelow
  rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem hm]
  intro a ha b hb hab
  rw [Finset.mem_coe, Finset.mem_erase] at ha hb
  have ha' : m ≤ a := hmin a ha.2
  have hb' : m ≤ b := hmin b hb.2
  have hab' : a - m = b - m := hab
  calc a = a - m + m := (Nat.sub_add_cancel ha').symm
    _ = b - m + m := by rw [hab']
    _ = b := Nat.sub_add_cancel hb'

theorem maxLag_mem {B : Finset ℕ} (hB : B.Nonempty) : maxLag B ∈ B := by
  have heq : maxLag B = B.max' hB :=
    maxLag_eq B (Finset.max'_mem B hB) (fun k hk => Finset.le_max' B k hk)
  rw [heq]
  exact Finset.max'_mem B hB

theorem maxLag_empty : maxLag (∅ : Finset ℕ) = 0 := by
  unfold maxLag
  simp

theorem maxLag_shiftBelow {B : Finset ℕ} {m : ℕ} (hm : m ∈ B)
    (hmin : ∀ b ∈ B, m ≤ b) (hmpos : 1 ≤ m) :
    maxLag (shiftBelow B m) = maxLag B - m := by
  have hmem : maxLag B ∈ B := maxLag_mem ⟨m, hm⟩
  by_cases hsingle : B = {m}
  · subst hsingle
    have hzero : shiftBelow ({m} : Finset ℕ) m = ∅ := by
      unfold shiftBelow
      rw [Finset.erase_singleton]
      simp
    rw [hzero, maxLag_empty, maxLag_singleton, Nat.sub_self]
  · have hmax_ne : maxLag B ≠ m := by
      intro heq
      apply hsingle
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hm, fun x hx => ?_⟩
      have h1 : m ≤ x := hmin x hx
      have h2 : x ≤ maxLag B := le_maxLag B hx
      omega
    have hupper : maxLag (shiftBelow B m) ≤ maxLag B - m := by
      unfold maxLag
      refine Finset.sup_le (fun c hc => ?_)
      unfold shiftBelow at hc
      rw [Finset.mem_image] at hc
      obtain ⟨b, hb, rfl⟩ := hc
      rw [Finset.mem_erase] at hb
      exact Nat.sub_le_sub_right (le_maxLag B hb.2) m
    have hlower : maxLag B - m ≤ maxLag (shiftBelow B m) := by
      have hmem' : maxLag B - m ∈ shiftBelow B m := by
        unfold shiftBelow
        rw [Finset.mem_image]
        refine ⟨maxLag B, ?_, rfl⟩
        rw [Finset.mem_erase]
        exact ⟨hmax_ne, hmem⟩
      exact le_maxLag (shiftBelow B m) hmem'
    omega

/-- **按最新被选位切开的矩阵链**：`B` 的所有滞后都 ≥ `m = min B`，
则 `M(B) = M(B 平移) · M(B 的前 m 层)`。 -/
theorem chainMat_shift (M : Machine r) (B : Finset ℕ) (m : ℕ) (hm : m ∈ B)
    (hmin : ∀ b ∈ B, m ≤ b) (hmpos : 1 ≤ m) :
    ∀ L : ℕ, m ≤ L → chainMat M B L
      = chainMat M (shiftBelow B m) (L - m) * chainMat M B m
  | 0, hL => by omega
  | L + 1, hL => by
      by_cases heq : L + 1 = m
      · rw [heq, Nat.sub_self, chainMat_zero, Matrix.one_mul]
      · have hmL : m ≤ L := by omega
        have ih := chainMat_shift M B m hm hmin hmpos L hmL
        rw [chainMat_succ, ih, ← Matrix.mul_assoc]
        have hsub : L + 1 - m = (L - m) + 1 := by omega
        rw [hsub, chainMat_succ]
        congr 1
        have hc : 1 ≤ L - m + 1 := by omega
        have hcm : L - m + 1 + m = L + 1 := by omega
        by_cases hB : L + 1 ∈ B
        · rw [if_pos hB,
            if_pos ((mem_shiftBelow hmin hc).mpr (by rw [hcm]; exact hB))]
        · rw [if_neg hB, if_neg (fun hC => hB (by
            have := (mem_shiftBelow hmin hc).mp hC
            rwa [hcm] at this))]

/-- **S1b 核心**：`a_B = a_{B'}` 乘一个只含 `D`、`P` 的右因子，其中 `B'` 少一个元素。 -/
theorem walshVec_split_min (M : Machine r) (π : Fin r → ℚ) (B : Finset ℕ) (m : ℕ)
    (hm : m ∈ B) (hmin : ∀ b ∈ B, m ≤ b) (hB : ∀ b ∈ B, 1 ≤ b) :
    walshVec M π B
      = rowMul (walshVec M π (shiftBelow B m)) (chainMat M B m) := by
  have hmpos : 1 ≤ m := hB m hm
  have hCpos : ∀ c ∈ shiftBelow B m, 1 ≤ c := by
    intro c hc
    unfold shiftBelow at hc
    rw [Finset.mem_image] at hc
    obtain ⟨b, hb, hbeq⟩ := hc
    rw [Finset.mem_erase] at hb
    have hbm : m < b := by
      have h1 : m ≤ b := hmin b hb.2
      have h2 : b ≠ m := hb.1
      omega
    omega
  have hsplit : chainMat M B (maxLag B)
      = chainMat M (shiftBelow B m) (maxLag (shiftBelow B m)) * chainMat M B m := by
    rw [maxLag_shiftBelow hm hmin hmpos]
    exact chainMat_shift M B m hm hmin hmpos (maxLag B) (le_maxLag B hm)
  calc walshVec M π B = rowMul π (chainMat M B (maxLag B)) :=
        walsh_word_product M π B hB
    _ = rowMul π (chainMat M (shiftBelow B m) (maxLag (shiftBelow B m))
          * chainMat M B m) := by rw [hsplit]
    _ = rowMul (rowMul π (chainMat M (shiftBelow B m) (maxLag (shiftBelow B m))))
          (chainMat M B m) := (rowMul_mul π _ _).symm
    _ = rowMul (walshVec M π (shiftBelow B m)) (chainMat M B m) := by
        rw [walsh_word_product M π (shiftBelow B m) hCpos]

/-- **S1b 一步**：`s` 阶系数全零 ⇒ `s+1` 阶系数全零。 -/
theorem no_skipped_order_step (M : Machine r) (π : Fin r → ℚ) (s : ℕ)
    (hzero : ∀ A : Finset ℕ, (∀ m ∈ A, 1 ≤ m) → A.card = s → walshVec M π A = 0) :
    ∀ B : Finset ℕ, (∀ m ∈ B, 1 ≤ m) → B.card = s + 1 → walshVec M π B = 0 := by
  intro B hB hBcard
  have hne : B.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp] at hBcard
    simp at hBcard
  set m : ℕ := B.min' hne with hmdef
  have hm : m ∈ B := Finset.min'_mem B hne
  have hmin : ∀ b ∈ B, m ≤ b := fun b hb => Finset.min'_le B b hb
  have hCpos : ∀ c ∈ shiftBelow B m, 1 ≤ c := by
    intro c hc
    unfold shiftBelow at hc
    rw [Finset.mem_image] at hc
    obtain ⟨b, hb, hbeq⟩ := hc
    rw [Finset.mem_erase] at hb
    have hbm : m < b := by
      have h1 : m ≤ b := hmin b hb.2
      have h2 : b ≠ m := hb.1
      omega
    omega
  have hCcard : (shiftBelow B m).card = s := by
    rw [card_shiftBelow hm hmin]
    omega
  rw [walshVec_split_min M π B m hm hmin hB, hzero (shiftBelow B m) hCpos hCcard,
    rowMul_zero]

/-- **S1b 全称**：若 `s` 阶系数全零，则所有阶数 `≥ s` 的系数全零。 -/
theorem no_skipped_order (M : Machine r) (π : Fin r → ℚ) (s : ℕ)
    (hzero : ∀ A : Finset ℕ, (∀ m ∈ A, 1 ≤ m) → A.card = s → walshVec M π A = 0) :
    ∀ B : Finset ℕ, (∀ m ∈ B, 1 ≤ m) → s ≤ B.card → walshVec M π B = 0 := by
  suffices H : ∀ d : ℕ, ∀ B : Finset ℕ, (∀ m ∈ B, 1 ≤ m) → B.card = s + d →
      walshVec M π B = 0 by
    intro B hB hc
    exact H (B.card - s) B hB (by omega)
  intro d
  induction d with
  | zero =>
      intro B hB hc
      exact hzero B hB (by omega)
  | succ d ih =>
      intro B hB hc
      exact no_skipped_order_step M π (s + d) (fun A hA hAc => ih A hA hAc) B hB (by omega)

/-! ## 5. S1a：一阶零点与「两个字母表都是置换」 -/

/-- 平稳性给出 `π(T_0+T_1)/2 = π` 的逐点形式。 -/
theorem rowMul_sum_half (M : Machine r) (π : Fin r → ℚ) (hstat : M.IsStationary π)
    (j : Fin r) :
    (rowMul π (M.Tmat false) j + rowMul π (M.Tmat true) j) / 2 = π j := by
  have h := hstat.2.2 j
  have hsplit : ∑ i, π i * M.Pmat i j
      = (∑ i, π i * M.Tmat false i j + ∑ i, π i * M.Tmat true i j) / 2 := by
    have h1 : ∑ i, π i * M.Pmat i j
        = ∑ i, (π i * M.Tmat false i j / 2 + π i * M.Tmat true i j / 2) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Machine.Pmat_unfold]
      ring
    rw [h1, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, add_div]
  rw [hsplit] at h
  simpa only [rowMul] using h

/-- `u = πD` 的逐点形式：`u_j = (πT_1 - πT_0)_j / 2`。 -/
theorem uVec_eq_half_sub (M : Machine r) (π : Fin r → ℚ) (j : Fin r) :
    M.uVec π j = (rowMul π (M.Tmat true) j - rowMul π (M.Tmat false) j) / 2 := by
  rw [Machine.uVec_unfold]
  have hsplit : ∑ i, π i * M.Dmat i j
      = (∑ i, π i * M.Tmat true i j - ∑ i, π i * M.Tmat false i j) / 2 := by
    have h1 : ∑ i, π i * M.Dmat i j
        = ∑ i, (π i * M.Tmat true i j / 2 - π i * M.Tmat false i j / 2) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Machine.Dmat_unfold]
      ring
    rw [h1, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, sub_div]
  rw [hsplit]
  rfl

/-- `Λ(1) = 0 ↔ u = 0`（`π` 各分量严格正时）。 -/
theorem firstLag_eq_zero_iff_uVec_eq_zero (M : Machine r) (π : Fin r → ℚ)
    (hpos : ∀ i, 0 < π i) : M.firstLag π = 0 ↔ M.uVec π = 0 := by
  constructor
  · intro h
    funext j
    have hsum : ∑ k, (M.uVec π k) ^ 2 / π k = 0 := by
      simpa [Machine.firstLag, Machine.wNormSq] using h
    have hnn : ∀ k ∈ (Finset.univ : Finset (Fin r)),
        (0 : ℚ) ≤ (M.uVec π k) ^ 2 / π k :=
      fun k _ => div_nonneg (sq_nonneg _) (le_of_lt (hpos k))
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum j (Finset.mem_univ j)
    rcases div_eq_zero_iff.mp hz with h1 | h1
    · exact sq_eq_zero_iff.mp h1
    · exact absurd h1 (ne_of_gt (hpos j))
  · intro h
    unfold Machine.firstLag Machine.wNormSq
    rw [h]
    simp

/-- `u = 0 ↔ πT_0 = πT_1 = π`（用平稳性把「相等」升成「都等于 π」）。 -/
theorem uVec_eq_zero_iff_preserves (M : Machine r) (π : Fin r → ℚ)
    (hstat : M.IsStationary π) :
    M.uVec π = 0 ↔ (rowMul π (M.Tmat false) = π ∧ rowMul π (M.Tmat true) = π) := by
  constructor
  · intro hu0
    have hEq : rowMul π (M.Tmat true) = rowMul π (M.Tmat false) := by
      funext j
      have h := congrFun hu0 j
      rw [uVec_eq_half_sub M π j, Pi.zero_apply] at h
      have h' : rowMul π (M.Tmat true) j - rowMul π (M.Tmat false) j = 0 := by
        rcases div_eq_zero_iff.mp h with h2 | h2
        · exact h2
        · norm_num at h2
      linarith
    have hA0pi : rowMul π (M.Tmat false) = π := by
      funext j
      have h := rowMul_sum_half M π hstat j
      have h1' : rowMul π (M.Tmat true) j = rowMul π (M.Tmat false) j := congrFun hEq j
      linarith
    constructor
    · exact hA0pi
    · funext j
      rw [congrFun hEq j]
      exact congrFun hA0pi j
  · rintro ⟨h0, h1⟩
    funext j
    rw [uVec_eq_half_sub M π j, h0, h1]
    norm_num

/-- 单字母的行向量不变式：`π T_a = π` 时该字母的后继映射必满射（故为双射）。 -/
theorem surjective_of_preserves (M : Machine r) (π : Fin r → ℚ) (hpos : ∀ i, 0 < π i)
    (a : Bool) (step : Fin r → Fin r)
    (heq : ∀ i, (if a then M.step1 i else M.step0 i) = step i)
    (hpi : rowMul π (M.Tmat a) = π) : Function.Surjective step := by
  intro j
  by_contra hne
  have h : ∀ i, step i ≠ j := fun i hij => hne ⟨i, hij⟩
  have hzero : rowMul π (M.Tmat a) j = 0 := by
    simp only [rowMul]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have hz : M.Tmat a i j = 0 := by
      rw [Machine.Tmat_unfold, heq i]
      exact if_neg (h i)
    rw [hz, mul_zero]
  rw [hpi] at hzero
  have hposj : 0 < π j := hpos j
  rw [hzero] at hposj
  exact absurd hposj (lt_irrefl 0)

/-- `πT_0 = πT_1 = π ⇒ 两个字母表都是置换。 -/
theorem bijective_of_preserves (M : Machine r) (π : Fin r → ℚ) (hpos : ∀ i, 0 < π i)
    (h0 : rowMul π (M.Tmat false) = π) (h1 : rowMul π (M.Tmat true) = π) :
    Function.Bijective M.step0 ∧ Function.Bijective M.step1 := by
  have hs0 : Function.Surjective M.step0 :=
    surjective_of_preserves M π hpos false M.step0 (fun i => rfl) h0
  have hs1 : Function.Surjective M.step1 :=
    surjective_of_preserves M π hpos true M.step1 (fun i => rfl) h1
  exact ⟨⟨(Finite.injective_iff_surjective).mpr hs0, hs0⟩,
    ⟨(Finite.injective_iff_surjective).mpr hs1, hs1⟩⟩

/-- 置换字母的显式形式：`π T_a = π(σ⁻¹)`。 -/
theorem rowMul_tmat_eq_of_bijective (M : Machine r) (π : Fin r → ℚ) (a : Bool)
    (step : Fin r → Fin r) (heq : ∀ i, (if a then M.step1 i else M.step0 i) = step i)
    (e : Fin r ≃ Fin r) (he : ∀ i, step i = e i) :
    rowMul π (M.Tmat a) = fun j => π (e.symm j) := by
  funext j
  simp only [rowMul, Machine.Tmat_unfold, heq, he]
  rw [Finset.sum_eq_single (e.symm j)]
  · simp
  · intro i _ hi
    have hne : e i ≠ j := by
      intro h
      exact hi (e.injective (by rw [h, Equiv.apply_symm_apply]))
    rw [if_neg hne, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- 两个字母表都是置换（且 `π` 平稳）⇒ `πT_0 = πT_1 = π`。

证明用平方和：两个行向量都是 `π` 的置换，故平方和相同；由 `A_0 + A_1 = 2π`
可把 `∑ (A_0-π)² + ∑ (A_1-π)²` 展开为 0，故 `A_0 = A_1 = π`。 -/
theorem preserves_of_bijective (M : Machine r) (π : Fin r → ℚ) (hstat : M.IsStationary π)
    (hb0 : Function.Bijective M.step0) (hb1 : Function.Bijective M.step1) :
    rowMul π (M.Tmat false) = π ∧ rowMul π (M.Tmat true) = π := by
  obtain ⟨e0, he0⟩ : ∃ e : Fin r ≃ Fin r, ∀ i, M.step0 i = e i :=
    ⟨Equiv.ofBijective M.step0 hb0,
      fun i => (Equiv.ofBijective_apply M.step0 hb0 i).symm⟩
  obtain ⟨e1, he1⟩ : ∃ e : Fin r ≃ Fin r, ∀ i, M.step1 i = e i :=
    ⟨Equiv.ofBijective M.step1 hb1,
      fun i => (Equiv.ofBijective_apply M.step1 hb1 i).symm⟩
  have hA0 : rowMul π (M.Tmat false) = fun j => π (e0.symm j) :=
    rowMul_tmat_eq_of_bijective M π false M.step0 (fun i => rfl) e0 he0
  have hA1 : rowMul π (M.Tmat true) = fun j => π (e1.symm j) :=
    rowMul_tmat_eq_of_bijective M π true M.step1 (fun i => rfl) e1 he1
  have hS0 : ∑ j, (rowMul π (M.Tmat false) j) ^ 2 = ∑ j, (π j) ^ 2 := by
    rw [hA0]
    exact Equiv.sum_comp e0.symm (fun x => (π x) ^ 2)
  have hS1 : ∑ j, (rowMul π (M.Tmat true) j) ^ 2 = ∑ j, (π j) ^ 2 := by
    rw [hA1]
    exact Equiv.sum_comp e1.symm (fun x => (π x) ^ 2)
  have hzero : ∑ j, ((rowMul π (M.Tmat false) j - π j) ^ 2
      + (rowMul π (M.Tmat true) j - π j) ^ 2) = 0 := by
    have hpt : ∀ j, (rowMul π (M.Tmat false) j - π j) ^ 2
        + (rowMul π (M.Tmat true) j - π j) ^ 2
        = (rowMul π (M.Tmat false) j) ^ 2 + (rowMul π (M.Tmat true) j) ^ 2
            - 2 * (π j) ^ 2 := by
      intro j
      have h := rowMul_sum_half M π hstat j
      have h2 : rowMul π (M.Tmat false) j + rowMul π (M.Tmat true) j = 2 * π j := by
        linarith
      linear_combination (-2 * π j) * h2
    simp only [hpt]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hS0, hS1, ← Finset.mul_sum]
    ring
  have hterm : ∀ j, (rowMul π (M.Tmat false) j - π j) ^ 2
      + (rowMul π (M.Tmat true) j - π j) ^ 2 = 0 := by
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin r)),
        (0 : ℚ) ≤ (rowMul π (M.Tmat false) j - π j) ^ 2
          + (rowMul π (M.Tmat true) j - π j) ^ 2 :=
      fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    exact fun j => (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero j (Finset.mem_univ j)
  constructor
  · funext j
    have h := hterm j
    have h1 : (rowMul π (M.Tmat false) j - π j) ^ 2 = 0 := by
      nlinarith [sq_nonneg (rowMul π (M.Tmat true) j - π j)]
    have h2 := sq_eq_zero_iff.mp h1
    linarith
  · funext j
    have h := hterm j
    have h1 : (rowMul π (M.Tmat true) j - π j) ^ 2 = 0 := by
      nlinarith [sq_nonneg (rowMul π (M.Tmat false) j - π j)]
    have h2 := sq_eq_zero_iff.mp h1
    linarith

/-- `u = 0` 时所有非空系数为零：最老被选位处的左端因子就是 `D`，`(πD) = 0`。 -/
theorem walshVec_eq_zero_of_uVec_eq_zero (M : Machine r) (π : Fin r → ℚ)
    (hu : M.uVec π = 0) (A : Finset ℕ) (hA : ∀ m ∈ A, 1 ≤ m) (hne : A.Nonempty) :
    walshVec M π A = 0 := by
  have hpos : 1 ≤ maxLag A := by
    obtain ⟨m, hm⟩ := hne
    exact le_trans (hA m hm) (le_maxLag A hm)
  have hmmem : maxLag A ∈ A := maxLag_mem hne
  have hstep : chainMat M A (maxLag A) = M.Dmat * chainMat M A (maxLag A - 1) := by
    have heq : maxLag A = maxLag A - 1 + 1 := by omega
    rw [heq, chainMat_succ]
    have hmem' : maxLag A - 1 + 1 ∈ A := by rwa [← heq]
    rw [if_pos hmem']
    have harg : maxLag A - 1 + 1 - 1 = maxLag A - 1 := by omega
    rw [harg]
  rw [walsh_word_product M π A hA, hstep, ← rowMul_mul, rowMul_dmat_eq_uVec M π, hu,
    rowMul_zero]

/-- 两个字母表都是置换 ⇒ 全部非空 Walsh 系数为零。 -/
theorem all_walsh_zero_of_bijective (M : Machine r) (π : Fin r → ℚ)
    (hstat : M.IsStationary π) (hb0 : Function.Bijective M.step0)
    (hb1 : Function.Bijective M.step1) :
    ∀ A : Finset ℕ, (∀ m ∈ A, 1 ≤ m) → A.Nonempty → walshVec M π A = 0 := by
  have hpres := preserves_of_bijective M π hstat hb0 hb1
  have hu : M.uVec π = 0 := (uVec_eq_zero_iff_preserves M π hstat).mpr hpres
  exact fun A hA hne => walshVec_eq_zero_of_uVec_eq_zero M π hu A hA hne

/-- 全部非空 Walsh 系数为零 ⇒ 两个字母表都是置换。 -/
theorem bijective_of_all_walsh_zero (M : Machine r) (π : Fin r → ℚ)
    (hstat : M.IsStationary π) (hpos : ∀ i, 0 < π i)
    (hzero : ∀ A : Finset ℕ, (∀ m ∈ A, 1 ≤ m) → A.Nonempty → walshVec M π A = 0) :
    Function.Bijective M.step0 ∧ Function.Bijective M.step1 := by
  have h1 : walshVec M π ({1} : Finset ℕ) = 0 :=
    hzero {1} (by intro m hm; rw [Finset.mem_singleton] at hm; omega)
      ⟨1, Finset.mem_singleton_self 1⟩
  have hu : M.uVec π = 0 := by rw [← walshVec_one M π]; exact h1
  exact bijective_of_preserves M π hpos ((uVec_eq_zero_iff_preserves M π hstat).mp hu).1
    ((uVec_eq_zero_iff_preserves M π hstat).mp hu).2

/-- **S1a 主定理**：五个条件等价（题书 §S1a）。

1. `Λ(1) = 0`；2. `u = 0`；3. `πT_0 = πT_1 = π`；4. 两个字母表都是置换；
5. 所有非空有限正滞后集 `A` 满足 `a_A = 0`。 -/
theorem lag_one_zero_iff_permutations (M : Machine r) (π : Fin r → ℚ)
    (hstat : M.IsStationary π) (hpos : ∀ i, 0 < π i) :
    (M.firstLag π = 0 ↔ M.uVec π = 0) ∧
    (M.uVec π = 0 ↔ (rowMul π (M.Tmat false) = π ∧ rowMul π (M.Tmat true) = π)) ∧
    ((rowMul π (M.Tmat false) = π ∧ rowMul π (M.Tmat true) = π) ↔
      (Function.Bijective M.step0 ∧ Function.Bijective M.step1)) ∧
    ((Function.Bijective M.step0 ∧ Function.Bijective M.step1) ↔
      (∀ A : Finset ℕ, (∀ m ∈ A, 1 ≤ m) → A.Nonempty → walshVec M π A = 0)) ∧
    ((∀ A : Finset ℕ, (∀ m ∈ A, 1 ≤ m) → A.Nonempty → walshVec M π A = 0) ↔
      M.firstLag π = 0) := by
  refine ⟨firstLag_eq_zero_iff_uVec_eq_zero M π hpos,
    uVec_eq_zero_iff_preserves M π hstat, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨h0, h1⟩
      exact bijective_of_preserves M π hpos h0 h1
    · rintro ⟨hb0, hb1⟩
      exact preserves_of_bijective M π hstat hb0 hb1
  · constructor
    · rintro ⟨hb0, hb1⟩
      exact all_walsh_zero_of_bijective M π hstat hb0 hb1
    · intro hzero
      exact bijective_of_all_walsh_zero M π hstat hpos hzero
  · constructor
    · intro hzero
      apply (firstLag_eq_zero_iff_uVec_eq_zero M π hpos).mpr
      have h1 : walshVec M π ({1} : Finset ℕ) = 0 :=
        hzero {1} (by intro m hm; rw [Finset.mem_singleton] at hm; omega)
          ⟨1, Finset.mem_singleton_self 1⟩
      rw [← walshVec_one M π]
      exact h1
    · intro hlam
      have hz : M.uVec π = 0 := (firstLag_eq_zero_iff_uVec_eq_zero M π hpos).mp hlam
      have hpres := (uVec_eq_zero_iff_preserves M π hstat).mp hz
      have hb := bijective_of_preserves M π hpos hpres.1 hpres.2
      exact all_walsh_zero_of_bijective M π hstat hb.1 hb.2

/-! ## 6. S4+①：由状态猜 `χ_A` 的最优正确率 -/

/-- 只看当前状态的猜测规则 `g : Fin r → Bool` 猜 `χ_A` 的正确率。

按联合律 `Pr[Q_t = j] = π_j`、`E[1{Q_t=j} χ_A] = a_A(j)` 展开：
正确率 `= ∑_j (π_j + s(g_j) a_A(j)) / 2`，其中 `s(true)=1`、`s(false)=-1`。
这里把它作为**有限代数对象**定义；概率解释写在文档里。 -/
def guessAccuracy (π : Fin r → ℚ) (a : Fin r → ℚ) (g : Fin r → Bool) : ℚ :=
  ∑ j, (π j + (if g j then (1 : ℚ) else -1) * a j) / 2

/-- 任意猜测规则的正确率不超过 `(1 + ‖a_A‖₁)/2`。 -/
theorem guessAccuracy_le_of_sum (π : Fin r → ℚ) (hπ : ∑ j, π j = 1)
    (a : Fin r → ℚ) (g : Fin r → Bool) :
    guessAccuracy π a g ≤ (1 + l1Norm a) / 2 := by
  have hnn : ∀ j, π j + (if g j then (1 : ℚ) else -1) * a j ≤ π j + |a j| := by
    intro j
    have h : (if g j then (1 : ℚ) else -1) * a j ≤ |a j| := by
      by_cases hg : g j
      · rw [if_pos hg, one_mul]
        exact le_abs_self _
      · rw [if_neg hg, neg_one_mul]
        exact neg_le_abs _
    linarith
  calc guessAccuracy π a g
      = ∑ j, (π j + (if g j then (1 : ℚ) else -1) * a j) / 2 := rfl
    _ ≤ ∑ j, (π j + |a j|) / 2 := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        linarith [hnn j]
    _ = (1 + l1Norm a) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, hπ]
        rfl

/-- 「按符号猜」的规则：`a_j ≥ 0` 猜 `+1`，否则猜 `-1`。 -/
def signRule (a : Fin r → ℚ) : Fin r → Bool := fun j => decide (0 ≤ a j)

theorem signRule_spec (a : Fin r → ℚ) (j : Fin r) :
    (if signRule a j then (1 : ℚ) else -1) * a j = |a j| := by
  unfold signRule
  by_cases h : 0 ≤ a j
  · have hb : decide (0 ≤ a j) = true := by simp [h]
    rw [hb, if_pos rfl, one_mul, abs_of_nonneg h]
  · have hb : decide (0 ≤ a j) = false := by simp [h]
    rw [hb]
    have hnot : ¬(false = true) := by simp
    rw [if_neg hnot, neg_one_mul]
    have hlt : a j < 0 := by linarith
    rw [abs_of_neg hlt]

/-- 取「按符号猜」的规则时正确率恰为 `(1 + ‖a_A‖₁)/2`（最优性由上一行给出）。 -/
theorem guessAccuracy_sign_eq (π : Fin r → ℚ) (hπ : ∑ j, π j = 1) (a : Fin r → ℚ) :
    guessAccuracy π a (signRule a) = (1 + l1Norm a) / 2 := by
  have hpt : ∀ j, π j + (if signRule a j then (1 : ℚ) else -1) * a j = π j + |a j| := by
    intro j
    have h := signRule_spec a j
    linarith
  calc guessAccuracy π a (signRule a)
      = ∑ j, (π j + |a j|) / 2 := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        show (π j + (if signRule a j then (1 : ℚ) else -1) * a j) / 2 = _
        rw [hpt j]
    _ = (∑ j, π j + ∑ j, |a j|) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ = (1 + l1Norm a) / 2 := by
        rw [hπ]
        rfl

/-- 非空正滞后集的系数一范数不超过 `‖u‖₁`（左端因子是 `D`，其余链的行一范数不增）。 -/
theorem l1Norm_walshVec_le_uVec (M : Machine r) (π : Fin r → ℚ) (A : Finset ℕ)
    (hA : ∀ m ∈ A, 1 ≤ m) (hne : A.Nonempty) :
    l1Norm (walshVec M π A) ≤ l1Norm (M.uVec π) := by
  have hpos : 1 ≤ maxLag A := by
    obtain ⟨m, hm⟩ := hne
    exact le_trans (hA m hm) (le_maxLag A hm)
  have hstep : chainMat M A (maxLag A) = M.Dmat * chainMat M A (maxLag A - 1) := by
    have heq : maxLag A = maxLag A - 1 + 1 := by omega
    rw [heq, chainMat_succ]
    have hmem' : maxLag A - 1 + 1 ∈ A := by
      rw [← heq]
      exact maxLag_mem hne
    rw [if_pos hmem']
    have harg : maxLag A - 1 + 1 - 1 = maxLag A - 1 := by omega
    rw [harg]
  rw [walsh_word_product M π A hA, hstep, ← rowMul_mul, rowMul_dmat_eq_uVec M π]
  exact l1Norm_rowMul_le (chainMat_rowAbsLeOne M A (maxLag A - 1))

/-- **S4+① 主定理**：以状态猜 `χ_A` 的最优正确率是 `(1 + ‖a_A‖₁)/2`，
且不超过 `(1 + ‖u‖₁)/2`（对 Černý 机 `‖u‖₁ = 2/L`，即 `≤ 1/2 + 1/L`）。 -/
theorem fixed_parity_bayes_bound (M : Machine r) (π : Fin r → ℚ)
    (hstat : M.IsStationary π) (A : Finset ℕ) (hA : ∀ m ∈ A, 1 ≤ m) (hne : A.Nonempty) :
    (∀ g : Fin r → Bool,
        guessAccuracy π (walshVec M π A) g ≤ (1 + l1Norm (walshVec M π A)) / 2) ∧
    (guessAccuracy π (walshVec M π A) (signRule (walshVec M π A))
        = (1 + l1Norm (walshVec M π A)) / 2) ∧
    ((1 + l1Norm (walshVec M π A)) / 2 ≤ (1 + l1Norm (M.uVec π)) / 2) := by
  refine ⟨fun g => guessAccuracy_le_of_sum π hstat.2.1 _ g,
    guessAccuracy_sign_eq π hstat.2.1 _, ?_⟩
  have h := l1Norm_walshVec_le_uVec M π A hA hne
  linarith

/-- 若 `‖u‖₁ = 2/L`（Černý 族 `L = 2r−1`），则任何指定关系的最优正确率 `≤ 1/2 + 1/L`。 -/
theorem fixed_parity_bayes_bound_two_over_L (M : Machine r) (π : Fin r → ℚ)
    (hstat : M.IsStationary π) (A : Finset ℕ) (hA : ∀ m ∈ A, 1 ≤ m) (hne : A.Nonempty)
    (L : ℕ) (hL : 0 < L) (hu : l1Norm (M.uVec π) = 2 / (L : ℚ)) :
    (1 + l1Norm (walshVec M π A)) / 2 ≤ 1 / 2 + 1 / (L : ℚ) := by
  have h1 := l1Norm_walshVec_le_uVec M π A hA hne
  rw [hu] at h1
  have hLq : (L : ℚ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hL
  have h2 : 1 / 2 + 1 / (L : ℚ) = (1 + 2 / (L : ℚ)) / 2 := by
    field_simp
  rw [h2]
  linarith

/-- 最新单个位取等：`A = {1}` 时 `a_A = u`，一范数界与 `(1+‖u‖₁)/2` 均取等。 -/
theorem fixed_parity_bayes_bound_latest (M : Machine r) (π : Fin r → ℚ) :
    l1Norm (walshVec M π ({1} : Finset ℕ)) = l1Norm (M.uVec π) := by
  rw [walshVec_one]


/-! ## 7. S1c：滚动奇偶报告机的状态数下界 -/

/-- 位到 `ZMod 2` 的编码：`true ↦ 1`，`false ↦ 0`（异或就成了加法）。 -/
def bitZ (b : Bool) : ZMod 2 := if b then 1 else 0

/-- 词 `w : Fin n → Bool` 最近 `L` 位的异或（`ZMod 2` 和；索引越大越新）。 -/
def windowSum {n : ℕ} (w : Fin n → Bool) (L : ℕ) : ZMod 2 :=
  ∑ i : Fin n, if n - L ≤ (i : ℕ) then bitZ (w i) else 0

/-- 在线滚动奇偶报告机：`r` 个内部态、每态对输入 `0/1` 一个后继、一个初态、
一个把状态读成一位（`ZMod 2`）的输出表。 -/
structure ParityReporter (r : ℕ) where
  /-- 状态转移：`step q x` 是状态 `q` 读入位 `x` 之后的状态。 -/
  step : Fin r → Bool → Fin r
  /-- 初始状态。 -/
  init : Fin r
  /-- 输出表（位以 `ZMod 2` 编码）。 -/
  out : Fin r → ZMod 2

/-- 从状态 `q` 起依次读入词 `w`（索引 `0` 最老）之后的状态。 -/
def runState {r : ℕ} (R : ParityReporter r) (q : Fin r) :
    (n : ℕ) → (Fin n → Bool) → Fin r
  | 0, _ => q
  | n + 1, w => R.step (runState R q n (Fin.init w)) (w (Fin.last n))

theorem runState_succ {r : ℕ} (R : ParityReporter r) (q : Fin r) (n : ℕ)
    (w : Fin (n + 1) → Bool) :
    runState R q (n + 1) w = R.step (runState R q n (Fin.init w)) (w (Fin.last n)) := rfl

/-- 「每步都准确报出最近 `L` 位奇偶」的完整规格：对所有长度 `n ≥ L` 的词，最后一步输出
都等于最近 `L` 位的异或。 -/
def Correct {r : ℕ} (R : ParityReporter r) (L : ℕ) : Prop :=
  ∀ (n : ℕ) (w : Fin n → Bool), L ≤ n → R.out (runState R R.init n w) = windowSum w L

/-- 在窗口 `v` 之后接 `j` 个 `0`（整词长度 `L + j`）。 -/
def extendZeros {L : ℕ} (v : Fin L → Bool) : (j : ℕ) → Fin (L + j) → Bool
  | 0 => v
  | j + 1 => Fin.snoc (α := fun _ : Fin (L + j + 1) => Bool) (extendZeros v j) false

/-- `Fin.snoc` 的字面展开（在非末位时取前缀）。 -/
theorem snoc_apply_of_lt {n : ℕ} (p : Fin n → Bool) (x : Bool) (i : Fin (n + 1))
    (h : (i : ℕ) < n) :
    (Fin.snoc (α := fun _ : Fin (n + 1) => Bool) p x) i = p ⟨(i : ℕ), h⟩ := by
  rw [show (Fin.snoc (α := fun _ : Fin (n + 1) => Bool) p x) i
      = (if h' : (i : ℕ) < n then p ⟨(i : ℕ), h'⟩ else x) from rfl, dif_pos h]

/-- 接零后的词在原窗口位置 `i < L` 处仍是 `v i`。 -/
theorem extendZeros_apply_lt {L : ℕ} (v : Fin L → Bool) :
    ∀ (j : ℕ) (i : Fin (L + j)) (hi : (i : ℕ) < L), extendZeros v j i = v ⟨i, hi⟩
  | 0, i, hi => rfl
  | j + 1, i, hi => by
      rw [show extendZeros v (j + 1) i
          = (Fin.snoc (α := fun _ : Fin (L + j + 1) => Bool) (extendZeros v j) false) i
          from rfl]
      rw [snoc_apply_of_lt (extendZeros v j) false i (by omega)]
      exact extendZeros_apply_lt v j ⟨(i : ℕ), by omega⟩ hi

/-- 接零的词在 `Fin.init` 下恰好退回到接 `j` 个零。 -/
theorem extendZeros_init {L : ℕ} (v : Fin L → Bool) (j : ℕ) :
    Fin.init (extendZeros v (j + 1)) = extendZeros v j := by
  funext i
  rw [show Fin.init (extendZeros v (j + 1)) i
      = (Fin.snoc (α := fun _ : Fin (L + j + 1) => Bool) (extendZeros v j) false) i.castSucc
      from rfl]
  rw [snoc_apply_of_lt (extendZeros v j) false i.castSucc i.isLt]
  exact congrArg (extendZeros v j) (Fin.ext rfl)

/-- 接零的词在末位上是 `false`。 -/
theorem extendZeros_last {L : ℕ} (v : Fin L → Bool) (j : ℕ) :
    extendZeros v (j + 1) (Fin.last (L + j)) = false := by
  rw [show extendZeros v (j + 1) (Fin.last (L + j))
      = (Fin.snoc (α := fun _ : Fin (L + j + 1) => Bool) (extendZeros v j) false)
          (Fin.last (L + j)) from rfl]
  rw [show (Fin.snoc (α := fun _ : Fin (L + j + 1) => Bool) (extendZeros v j) false)
        (Fin.last (L + j))
      = (if h' : ((Fin.last (L + j) : Fin (L + j + 1)) : ℕ) < L + j
          then extendZeros v j ⟨_, h'⟩ else false) from rfl]
  rw [dif_neg (by simp)]

/-- 接零的词确实就是「`v` 再接一位零」。 -/
theorem extendZeros_snoc {L : ℕ} (v : Fin L → Bool) (j : ℕ) :
    extendZeros v (j + 1)
      = Fin.snoc (α := fun _ : Fin (L + j + 1) => Bool) (extendZeros v j) false := rfl

/-- `windowSum` 在「尾部加一位」时的递推：丢掉最老的一位（索引 `n - L`），加上新位。 -/
theorem windowSum_snoc {n L : ℕ} (hL : 1 ≤ L) (hLn : L ≤ n) (w : Fin n → Bool) (x : Bool) :
    windowSum (Fin.snoc (α := fun _ : Fin (n + 1) => Bool) w x) L
      = windowSum w L - (if h : n - L < n then bitZ (w ⟨n - L, h⟩) else 0) + bitZ x := by
  unfold windowSum
  rw [Fin.sum_univ_castSucc]
  have hlast : (if n + 1 - L ≤ ((Fin.last n : Fin (n + 1)) : ℕ)
      then bitZ (Fin.snoc (α := fun _ : Fin (n + 1) => Bool) w x (Fin.last n)) else 0)
      = bitZ x := by
    have hle : n + 1 - L ≤ n := by omega
    rw [show ((Fin.last n : Fin (n + 1)) : ℕ) = n from rfl, if_pos hle]
    rw [show (Fin.snoc (α := fun _ : Fin (n + 1) => Bool) w x) (Fin.last n)
        = (if h' : ((Fin.last n : Fin (n + 1)) : ℕ) < n then w ⟨_, h'⟩ else x) from rfl]
    rw [show ((Fin.last n : Fin (n + 1)) : ℕ) = n from rfl, dif_neg (by simp)]
  rw [hlast]
  have hcast : ∀ i : Fin n,
      (if n + 1 - L ≤ (i.castSucc : ℕ)
        then bitZ (Fin.snoc (α := fun _ : Fin (n + 1) => Bool) w x i.castSucc) else 0)
        = (if n + 1 - L ≤ (i : ℕ) then bitZ (w i) else 0) := by
    intro i
    rw [show (i.castSucc : ℕ) = (i : ℕ) from rfl,
      snoc_apply_of_lt w x i.castSucc i.isLt]
    by_cases hc : n + 1 - L ≤ (i : ℕ)
    · rw [if_pos hc, if_pos hc]
      exact congrArg bitZ (congrArg w (Fin.ext rfl))
    · rw [if_neg hc, if_neg hc]
  rw [Finset.sum_congr rfl (fun i _ => hcast i)]
  have hpt : ∀ i : Fin n,
      (if n + 1 - L ≤ (i : ℕ) then bitZ (w i) else 0)
        = (if n - L ≤ (i : ℕ) then bitZ (w i) else 0)
          - (if i = (⟨n - L, by omega⟩ : Fin n) then bitZ (w i) else 0) := by
    intro i
    have hsub : n + 1 - L = (n - L) + 1 := by omega
    rw [hsub]
    by_cases hlt : (i : ℕ) < n - L
    · rw [if_neg (by omega), if_neg (by omega)]
      have hne' : i ≠ (⟨n - L, by omega⟩ : Fin n) := by
        intro heq
        have hv : (i : ℕ) = n - L := congrArg (fun x : Fin n => (x : ℕ)) heq
        omega
      rw [if_neg hne']
      ring
    · by_cases heq : (i : ℕ) = n - L
      · have hi : i = (⟨n - L, by omega⟩ : Fin n) := Fin.ext heq
        rw [if_neg (by omega), if_pos (by omega), if_pos hi]
        ring
      · rw [if_pos (by omega), if_pos (by omega)]
        have hne' : i ≠ (⟨n - L, by omega⟩ : Fin n) := by
          intro heq'
          have hv : (i : ℕ) = n - L := congrArg (fun x : Fin n => (x : ℕ)) heq'
          omega
        rw [if_neg hne']
        ring
  rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_sub_distrib]
  have hsingle : (∑ i : Fin n, if i = (⟨n - L, by omega⟩ : Fin n) then bitZ (w i) else 0)
      = if h : n - L < n then bitZ (w ⟨n - L, h⟩) else 0 := by
    rw [Finset.sum_ite_eq']
    rw [if_pos (Finset.mem_univ _)]
    by_cases h : n - L < n
    · rw [dif_pos h]
    · exact absurd (show n - L < n by omega) h
  rw [hsingle]

/-- 接 `j` 个零之后，机器状态只依赖「窗口状态」与 `j`。 -/
theorem runState_extendZeros {r : ℕ} (R : ParityReporter r) (q : Fin r) {L : ℕ}
    (v : Fin L → Bool) :
    ∀ j : ℕ, runState R q (L + j) (extendZeros v j)
      = runState R (runState R q L v) j (fun _ => false)
  | 0 => rfl
  | j + 1 => by
      have hLHS : runState R q (L + (j + 1)) (extendZeros v (j + 1))
          = R.step (runState R q (L + j) (Fin.init (extendZeros v (j + 1))))
              ((extendZeros v (j + 1)) (Fin.last (L + j))) := rfl
      rw [hLHS, extendZeros_init, extendZeros_last, runState_extendZeros R q v j]
      rw [show runState R (runState R q L v) (j + 1) (fun _ => false)
          = R.step (runState R (runState R q L v) j (fun _ => false)) false from rfl]

/-- 接零后窗口和之间的相邻差就是原窗口第 `j` 位（`j < L`）。 -/
theorem windowSum_extendZeros_succ {L : ℕ} (v : Fin L → Bool) (j : ℕ) (hj : j < L) :
    windowSum (extendZeros v j) L - windowSum (extendZeros v (j + 1)) L
      = bitZ (v ⟨j, hj⟩) := by
  have hL : 1 ≤ L := by omega
  have hLn : L ≤ L + j := by omega
  have hstep := windowSum_snoc (n := L + j) (L := L) hL hLn (extendZeros v j) false
  have hsub : L + j - L = j := Nat.add_sub_cancel_left L j
  have hdrop : (if h : L + j - L < L + j
      then bitZ ((extendZeros v j) ⟨L + j - L, h⟩) else 0) = bitZ (v ⟨j, hj⟩) := by
    have hlt : L + j - L < L + j := by
      have hle : L + j - L ≤ j := by omega
      omega
    rw [dif_pos hlt]
    have hi : ((⟨L + j - L, hlt⟩ : Fin (L + j)) : ℕ) < L := by
      show L + j - L < L
      omega
    have hit := extendZeros_apply_lt v j ⟨L + j - L, hlt⟩ hi
    rw [hit]
    exact congrArg bitZ (congrArg v (Fin.ext (by
      show L + j - L = j
      exact hsub)))
  rw [hdrop] at hstep
  rw [extendZeros_snoc, hstep]
  rw [show bitZ (false : Bool) = 0 from rfl]
  ring

/-- **S1c 核心（单射 / 状态下界）**：每步准确报最近 `L ≥ 1` 位奇偶的机器，
至少需要 `2^L` 个状态。 -/
theorem rolling_parity_requires_window {r : ℕ} (R : ParityReporter r) (L : ℕ) (hL : 1 ≤ L)
    (h : Correct R L) : 2 ^ L ≤ r := by
  have hinj : Function.Injective (fun v : Fin L → Bool => runState R R.init L v) := by
    intro v v' hEq
    have hEq' : runState R R.init L v = runState R R.init L v' := hEq
    have hW : ∀ j : ℕ, j ≤ L → windowSum (extendZeros v j) L
        = windowSum (extendZeros v' j) L := by
      intro j hj
      have e1 : R.out (runState R (runState R R.init L v) j (fun _ => false))
          = windowSum (extendZeros v j) L := by
        rw [← runState_extendZeros R R.init v j]
        exact h (L + j) (extendZeros v j) (by omega)
      have e2 : R.out (runState R (runState R R.init L v') j (fun _ => false))
          = windowSum (extendZeros v' j) L := by
        rw [← runState_extendZeros R R.init v' j]
        exact h (L + j) (extendZeros v' j) (by omega)
      rw [hEq'] at e1
      rw [e1] at e2
      exact e2
    funext i
    have hi : (i : ℕ) < L := i.isLt
    have h1 := hW (i : ℕ) (by omega)
    have h2 := hW ((i : ℕ) + 1) (by omega)
    have key : windowSum (extendZeros v ↑i) L - windowSum (extendZeros v (↑i + 1)) L
        = windowSum (extendZeros v' ↑i) L - windowSum (extendZeros v' (↑i + 1)) L := by
      rw [h1, h2]
    rw [windowSum_extendZeros_succ v (i : ℕ) hi,
      windowSum_extendZeros_succ v' (i : ℕ) hi] at key
    have hbit : bitZ (v ⟨i, hi⟩) = bitZ (v' ⟨i, hi⟩) := key
    have hbv : v ⟨i, hi⟩ = v' ⟨i, hi⟩ := by
      unfold bitZ at hbit
      by_cases hv : v ⟨i, hi⟩ <;> by_cases hv' : v' ⟨i, hi⟩ <;> simp [hv, hv'] at hbit ⊢
    simpa using hbv
  have hcard := Fintype.card_le_of_injective
    (fun v : Fin L → Bool => runState R R.init L v) hinj
  simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using hcard

end MathlibEnv.V6R21.Finite
