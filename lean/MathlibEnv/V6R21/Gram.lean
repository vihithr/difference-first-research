/-
# MathlibEnv.V6R21.Gram

R21（题书 21 号）§S2、§S2+ 的 **Gram 组**：把"全阶记忆"$M_s=\sum_{|A|=s}\|a_A\|^2_{\pi^{-1}}$ 写成
**有限滞后窗口**上的有限和，并证明矩阵递推。**有限部分全在 $\mathbb{Q}$ 上；极限部分
（`allOrder_budget`）在 $\mathbb{R}$ 上用单调收敛 + 有限和交换，不用测度论/鞅收敛。**

约定（与 `MathlibEnv.V6R21.Basic` 一致）：矩阵行是起点，`T_a(i,j)=1[G_a(i)=j]`，
`P=(T_0+T_1)/2`，`D=(T_1-T_0)/2`，$\pi$ 为平稳行向量；对有限滞后集 $A=\{m_1<\dots<m_s\}$，
$$a_A=\pi\,D P^{m_s-m_{s-1}-1}D\cdots D P^{m_1-1},\qquad
C_{s,L}=\sum_{|A|=s,\ A\subseteq[1,L]} a_A^{\mathsf T}a_A .$$

* `matA`：上式的有序矩阵乘积 $D P^{\cdots}D\cdots P^{m_1-1}$（$A=\varnothing$ 时为单位阵），
  按"去掉最老被选位"递推定义；`aA = π ᵥ* matA`。
* `gramC`：$C_{s,L}$；`gramMs`：$M_s^{(L)}=\sum_{|A|=s,A\subseteq[1,L]}\|a_A\|^2_{\pi^{-1}}$；
  `energy`：$\operatorname{tr}(\Pi^{-1}C)=\sum_j C_{jj}/\pi_j$（逐点展开，不构造矩阵逆）。
* `gram_split_finite`：$C_{s,L+1}=P^{\mathsf T}C_{s,L}P+D^{\mathsf T}C_{s-1,L}D$（$s\ge1$，
  普通转置，行列方向如题书）。证明是纯组合的：按**最新一位**（滞后 $1$）是否选中分拆，
  两个分拆用 `Finset.sum_bij` 重指标，**不需要**任何极限或平稳性假设。
* `one_step_energy_identity`：$M_s^{(L)}=\operatorname{tr}(\Pi^{-1}C_{s,L})$（有限 $L$，无条件）；
  `gramMs_nonneg`：$\pi>0$ 时 $M_s^{(L)}\ge0$。
* `tail_certificate`：对二态/三态 Černý 机器给出**精确有理矩阵见证**：逐项代回受约束的
  Lyapunov 方程、类零和约束与 $\operatorname{tr}(\Pi^{-1}C_s)$ 的精确值，与基线 $2/9$、$28/75$
  等对上。**注意**：见证矩阵是"全阶"解；本文件证明的是"它们满足有限窗口递推所决定的方程、
  并有给出的迹值"，从有限窗口到全阶的极限等号依赖 S2 的唯一性论证（纸面，不在本文件）。
* `budget_finite`（S2+ 有限预算）：$\sum_{s\le L}M_s^{(L)}+U_L=r$（$\mathbb{Q}$ 上，需平稳性+正性）。
* `sum_bits_succ` / `walshCoef_map_castAdd`：位串求和按末位分裂，得 Walsh 系数与新位无关：
  $a^{(L+1)}_{A\mapsto A}=a^{(L)}_A$。进而 `barMs_mono`：$M_s^{(L)}$ 关于 $L$ 单调不减；
  `barMs_nonneg`、`barMs_le_r`。
* `pathMat_rowsum` / `pvec_nonneg` / `pvec_le_one`：$f_{L,j}(b)\in[0,1]$，故 `barU_nonneg`：$U_L\ge0$。
* `MsLim := ⨆_L M_s^{(L)}`、`ULim := ⨅_L U_L`（$\mathbb{R}$）；`tendsto_partial` 手写有限和收敛
  （本版本无 `Filter.Tendsto.sum`）；**`allOrder_budget`**：
  `(⨆_N ∑_{s<N} MsLim s) + ULim = r`。**不需要** $U_L$ 关于 $L$ 的反单调性
  （`barU_antitone` 未证、且本路线不必需），也不引入测度论。

本文件不使用占位证明、自定义公理或原生逃逸；有限部分的矩阵一律用有理数 `ℚ`，极限部分用 `ℝ` 的
上/下确界（`ciSup`/`ciInf`）与单调收敛定理。
-/
import MathlibEnv.V6R21.Basic

open Finset
open scoped BigOperators Matrix

namespace MathlibEnv.V6R21.Gram

open MathlibEnv.V6R21

variable {r : ℕ}

/-! ## 1. `vecMulVec` 的移位代数：`(v P)ᵀ(w P) = Pᵀ (vᵀ w) P` -/

/-- 行向量右乘后的 Gram 阵：`(v ᵥ* M)ᵀ (w ᵥ* M) = Mᵀ (vᵀ w) M`（普通转置）。 -/
theorem vecMulVec_vecMul (v w : Fin r → ℚ) (M : Matrix (Fin r) (Fin r) ℚ) :
    Matrix.vecMulVec (v ᵥ* M) (w ᵥ* M) = Mᵀ * Matrix.vecMulVec v w * M := by
  rw [Matrix.mul_assoc, Matrix.vecMulVec_mul, Matrix.mul_vecMulVec,
    ← Matrix.vecMul_transpose, Matrix.transpose_transpose]

/-! ## 2. 有序乘积 `matA` 与有限 `a_A` -/

/-- 后移一位的嵌入 `n ↦ n+1`（把 `[1,L]` 上的滞后集搬到 `[2,L+1]`）。 -/
def upEmb : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩

@[simp] theorem upEmb_apply (n : ℕ) : upEmb n = n + 1 := rfl

/-- 有序乘积 `D P^{m_s-m_{s-1}-1} ⋯ D P^{m_1-1}`（`A={m_1<⋯<m_s}`，空集为单位阵）。

按"去掉最大元"（最老被选位）递推：最老被选位 `m` 贡献最左因子 `D`，它与次老被选位之间的
未选位贡献 `P^{m - m_{prev} - 1}`。 -/
noncomputable def matA (M : Machine r) : Finset ℕ → Matrix (Fin r) (Fin r) ℚ
  | A => if h : A.Nonempty then
      M.Dmat * (M.Pmat ^ (A.max' h - (if hB : (A.erase (A.max' h)).Nonempty then
        (A.erase (A.max' h)).max' hB else 0) - 1)) * matA M (A.erase (A.max' h))
    else 1
  termination_by A => A.card
  decreasing_by exact Finset.card_erase_lt_of_mem (Finset.max'_mem A h)

/-- 字面钉：`matA` 在空集上为单位阵。 -/
theorem matA_empty (M : Machine r) : matA M ∅ = 1 := by
  rw [matA.eq_1]
  simp

/-- `matA` 的递推步：`insert m B`，`m` 大于 `B` 的一切元素（`B` 非空）。 -/
theorem matA_insert_max (M : Machine r) {m : ℕ} {B : Finset ℕ} (hB : B.Nonempty)
    (hm : ∀ b ∈ B, b < m) :
    matA M (insert m B) = M.Dmat * (M.Pmat ^ (m - B.max' hB - 1)) * matA M B := by
  rw [matA.eq_1, dif_pos (Finset.insert_nonempty m B)]
  have hmax : (insert m B).max' (Finset.insert_nonempty m B) = m := by
    rw [Finset.max'_insert, max_eq_left]
    exact Finset.max'_le B hB m (fun b hb => le_of_lt (hm b hb))
  have hmem : m ∉ B := fun h => (lt_irrefl m) (hm m h)
  rw [hmax, Finset.erase_insert hmem, dif_pos hB]

/-- 单点滞后集：`matA {m} = D P^{m-1}`（即 `a_{m} = u P^{m-1}` 的矩阵部分）。 -/
theorem matA_singleton (M : Machine r) (m : ℕ) :
    matA M {m} = M.Dmat * (M.Pmat ^ (m - 1)) := by
  rw [matA.eq_1, dif_pos (Finset.singleton_nonempty m)]
  rw [Finset.max'_singleton, Finset.erase_singleton]
  simp [matA_empty]

/-- 映射集的最大元：`(B.map up).max' = B.max' + 1`。 -/
theorem max'_map_succ {B : Finset ℕ} (hB : B.Nonempty) :
    (B.map upEmb).max' (Finset.map_nonempty.mpr hB) = B.max' hB + 1 := by
  apply le_antisymm
  · apply Finset.max'_le
    intro y hy
    rw [Finset.mem_map] at hy
    obtain ⟨b, hb, rfl⟩ := hy
    have h1 : b ≤ B.max' hB := Finset.le_max' B b hb
    show b + 1 ≤ B.max' hB + 1
    omega
  · have hmem : B.max' hB ∈ B := Finset.max'_mem B hB
    have hmem' : B.max' hB + 1 ∈ B.map upEmb := by
      rw [Finset.mem_map]
      exact ⟨B.max' hB, hmem, by simp⟩
    exact Finset.le_max' (B.map upEmb) (B.max' hB + 1) hmem'

/-- **核心移位引理**（同时给出两种情形）：对滞后都 ≥ 1 的有限集 `A`，
`matA (A.map up) = matA A * P`（`A` 非空）且 `matA (insert 1 (A.map up)) = matA A * D`。

即：把整段滞后加一（并把新的最新位记为滞后 1）时，未选最新位等价于右乘 `P`，
选中最新位等价于右乘 `D`；这正是按最新一位分拆所需的全部内容。 -/
theorem matA_shift_aux (M : Machine r) :
    ∀ A : Finset ℕ, (∀ m ∈ A, 1 ≤ m) →
      (A.Nonempty → matA M (A.map upEmb) = matA M A * M.Pmat) ∧
      (matA M (insert 1 (A.map upEmb)) = matA M A * M.Dmat) := by
  intro A
  refine Finset.induction_on_max (motive := fun A =>
      (∀ m ∈ A, 1 ≤ m) →
      (A.Nonempty → matA M (A.map upEmb) = matA M A * M.Pmat) ∧
      (matA M (insert 1 (A.map upEmb)) = matA M A * M.Dmat)) A ?_ ?_
  · intro _
    constructor
    · intro h
      exact absurd h Finset.not_nonempty_empty
    · rw [Finset.map_empty, Finset.insert_empty]
      rw [matA_singleton, matA_empty, Matrix.one_mul]
      simp
  · intro a s hlt ih hlag
    have ha : 1 ≤ a := hlag a (Finset.mem_insert_self a s)
    have hs_lag : ∀ m ∈ s, 1 ≤ m := fun m hm => hlag m (Finset.mem_insert_of_mem hm)
    obtain ⟨ih1, ih2⟩ := ih hs_lag
    constructor
    · intro _
      rw [Finset.map_insert]
      simp only [upEmb_apply]
      by_cases hs : s.Nonempty
      · have hmn : (s.map upEmb).Nonempty := Finset.map_nonempty.mpr hs
        have hmlt : ∀ b ∈ s.map upEmb, b < a + 1 := by
          intro b hb
          rw [Finset.mem_map] at hb
          obtain ⟨x, hx, rfl⟩ := hb
          have h1 : x < a := hlt x hx
          show x + 1 < a + 1
          omega
        have hia : matA M (insert a s) =
            M.Dmat * (M.Pmat ^ (a - s.max' hs - 1)) * matA M s :=
          matA_insert_max M hs (fun b hb => hlt b hb)
        rw [matA_insert_max M hmn hmlt, max'_map_succ hs, ih1 hs, hia]
        have he : (a + 1) - (s.max' hs + 1) - 1 = a - s.max' hs - 1 := by omega
        rw [he]
        noncomm_ring
      · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst hs0
        rw [Finset.map_empty]
        simp only [Finset.insert_empty]
        rw [matA_singleton M (a + 1), matA_singleton M a]
        have h1 : a + 1 - 1 = a := by omega
        have h2 : a - 1 + 1 = a := by omega
        rw [h1, Matrix.mul_assoc, ← pow_succ, h2]
    · rw [Finset.map_insert, Finset.insert_comm]
      simp only [upEmb_apply]
      by_cases hs : s.Nonempty
      · have hmn : (s.map upEmb).Nonempty := Finset.map_nonempty.mpr hs
        have hB' : (insert 1 (s.map upEmb)).Nonempty := Finset.insert_nonempty 1 _
        have hmlt : ∀ b ∈ insert 1 (s.map upEmb), b < a + 1 := by
          intro b hb
          rcases Finset.mem_insert.mp hb with rfl | hb'
          · omega
          · rw [Finset.mem_map] at hb'
            obtain ⟨x, hx, rfl⟩ := hb'
            have h1 : x < a := hlt x hx
            show x + 1 < a + 1
            omega
        have hmaxB : (insert 1 (s.map upEmb)).max' hB' = s.max' hs + 1 := by
          rw [Finset.max'_insert 1 (s.map upEmb) hmn]
          have hle : 1 ≤ (s.map upEmb).max' hmn := by
            have hmem : s.max' hs + 1 ∈ s.map upEmb := by
              rw [Finset.mem_map]
              exact ⟨s.max' hs, Finset.max'_mem s hs, by simp⟩
            have h2 : s.max' hs + 1 ≤ (s.map upEmb).max' hmn :=
              Finset.le_max' (s.map upEmb) (s.max' hs + 1) hmem
            omega
          rw [max_eq_right hle]
          exact max'_map_succ hs
        have hia : matA M (insert a s) =
            M.Dmat * (M.Pmat ^ (a - s.max' hs - 1)) * matA M s :=
          matA_insert_max M hs (fun b hb => hlt b hb)
        rw [matA_insert_max M hB' hmlt, hmaxB, ih2, hia]
        have he : (a + 1) - (s.max' hs + 1) - 1 = a - s.max' hs - 1 := by omega
        rw [he]
        noncomm_ring
      · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst hs0
        rw [Finset.map_empty]
        simp only [Finset.insert_empty]
        have h1 : matA M (insert (a + 1) ({1} : Finset ℕ)) =
            M.Dmat * (M.Pmat ^ ((a + 1) - ({1} : Finset ℕ).max' (by simp) - 1)) *
              matA M {1} :=
          matA_insert_max (M := M) (m := a + 1) (B := ({1} : Finset ℕ)) (by simp)
            (by intro b hb; rw [Finset.mem_singleton] at hb; omega)
        rw [h1, Finset.max'_singleton]
        rw [matA_singleton M 1, matA_singleton M a]
        have hz : (1 : ℕ) - 1 = 0 := rfl
        have he : (a + 1) - 1 - 1 = a - 1 := by omega
        rw [hz, pow_zero, Matrix.mul_one, he]
        try noncomm_ring

/-- 移位引理（不含 1 的情形）：滞后 ≥ 1 且非空时 `matA (A.map up) = matA A * P`。 -/
theorem matA_map_succ (M : Machine r) {A : Finset ℕ} (hA : A.Nonempty)
    (hlag : ∀ m ∈ A, 1 ≤ m) :
    matA M (A.map upEmb) = matA M A * M.Pmat :=
  (matA_shift_aux M A hlag).1 hA

/-- 移位引理（含最新一位的情形）：`matA (insert 1 (A.map up)) = matA A * D`。 -/
theorem matA_insert_one_map (M : Machine r) {A : Finset ℕ}
    (hlag : ∀ m ∈ A, 1 ≤ m) :
    matA M (insert 1 (A.map upEmb)) = matA M A * M.Dmat :=
  (matA_shift_aux M A hlag).2

/-- 有限 `a_A`：行向量 `π ᵥ* matA A`（即题书 S1 的 `a_A`，按定义式归一，无前导 `P`）。 -/
noncomputable def aA (M : Machine r) (π : Fin r → ℚ) (A : Finset ℕ) : Fin r → ℚ :=
  π ᵥ* matA M A

/-- 字面钉：`a_A` 的展开式。 -/
theorem aA_unfold (M : Machine r) (π : Fin r → ℚ) (A : Finset ℕ) :
    aA M π A = π ᵥ* matA M A := rfl

/-- `a_A` 在空集处为 `π`（`a_∅ = π`）。 -/
theorem aA_empty (M : Machine r) (π : Fin r → ℚ) : aA M π ∅ = π := by
  rw [aA, matA_empty, Matrix.vecMul_one]

/-- `a_A` 的移位（不带最新位）：`a_{A+1} = a_A P`。 -/
theorem aA_map_succ (M : Machine r) (π : Fin r → ℚ) {A : Finset ℕ} (hA : A.Nonempty)
    (hlag : ∀ m ∈ A, 1 ≤ m) :
    aA M π (A.map upEmb) = aA M π A ᵥ* M.Pmat := by
  rw [aA, aA, matA_map_succ M hA hlag, ← Matrix.vecMul_vecMul]

/-- `a_A` 的移位（带最新位）：`a_{A 加滞后 1 再并 {1}} = a_A D`。 -/
theorem aA_insert_one_map (M : Machine r) (π : Fin r → ℚ) {A : Finset ℕ}
    (hlag : ∀ m ∈ A, 1 ≤ m) :
    aA M π (insert 1 (A.map upEmb)) = aA M π A ᵥ* M.Dmat := by
  rw [aA, aA, matA_insert_one_map M hlag, ← Matrix.vecMul_vecMul]

/-! ## 3. `gramA`、有限和 `C_{s,L}`、能量和 `M_s^{(L)}` -/

/-- 单个关系的 Gram 阵 `a_Aᵀ a_A`（`a_A` 是行向量，普通转置）。 -/
noncomputable def gramA (M : Machine r) (π : Fin r → ℚ) (A : Finset ℕ) :
    Matrix (Fin r) (Fin r) ℚ :=
  Matrix.vecMulVec (aA M π A) (aA M π A)

/-- **有限版 Gram 和**：`C_{s,L}=∑_{|A|=s, A⊆[1,L]} a_Aᵀ a_A`（`s>L` 时为空和 `0`）。 -/
noncomputable def gramC (M : Machine r) (π : Fin r → ℚ) (s L : ℕ) :
    Matrix (Fin r) (Fin r) ℚ :=
  ∑ A ∈ (Finset.Icc 1 L).powersetCard s, gramA M π A

/-- **有限版能量和**：`M_s^{(L)}=∑_{|A|=s, A⊆[1,L]} ‖a_A‖²_{π⁻¹}`。 -/
noncomputable def gramMs (M : Machine r) (π : Fin r → ℚ) (s L : ℕ) : ℚ :=
  ∑ A ∈ (Finset.Icc 1 L).powersetCard s, Machine.wNormSq π (aA M π A)

/-- `tr(Π⁻¹C)` 的逐点展开：`∑_j C_{jj}/π_j`（不构造对角逆矩阵，便于精确计算）。 -/
noncomputable def energy (π : Fin r → ℚ) (C : Matrix (Fin r) (Fin r) ℚ) : ℚ :=
  ∑ j, C j j / π j

/-- `gramA` 的移位：`gramA (A.map up) = Pᵀ gramA A P`。 -/
theorem gramA_map_succ (M : Machine r) (π : Fin r → ℚ) {A : Finset ℕ} (hA : A.Nonempty)
    (hlag : ∀ m ∈ A, 1 ≤ m) :
    gramA M π (A.map upEmb) = M.Pmatᵀ * gramA M π A * M.Pmat := by
  rw [gramA, gramA, aA_map_succ M π hA hlag, vecMulVec_vecMul]

/-- `gramA` 的移位（带最新位）：`gramA (insert 1 (A.map up)) = Dᵀ gramA A D`。 -/
theorem gramA_insert_one_map (M : Machine r) (π : Fin r → ℚ) {A : Finset ℕ}
    (hlag : ∀ m ∈ A, 1 ≤ m) :
    gramA M π (insert 1 (A.map upEmb)) = M.Dmatᵀ * gramA M π A * M.Dmat := by
  rw [gramA, gramA, aA_insert_one_map M π hlag, vecMulVec_vecMul]

/-- `C_{0,L}=πᵀπ`（与窗口长度无关：只有空集这一项）。 -/
theorem gramC_zero (M : Machine r) (π : Fin r → ℚ) (L : ℕ) :
    gramC M π 0 L = Matrix.vecMulVec π π := by
  unfold gramC
  rw [Finset.powersetCard_zero]
  simp [gramA, aA, matA_empty, Matrix.vecMul_one]

/-! ## 4. 按最新一位分拆的有限和重指标

下面把"`[1,L+1]` 的 `s` 元子集"按是否含滞后 `1` 分成两半，用两个显式双射
（`A ↦ A.map up` 与 `A ↦ insert 1 (A.map up)`）把它们分别对应回
"`[1,L]` 的 `s` 元子集"与"`[1,L]` 的 `s-1` 元子集"。这是纯组合事实，对任意加性目标成立。 -/

/-- 向后平移一位把 `[1,L]` 的子集送进 `[1,L+1]`。 -/
theorem map_up_subset_Icc {A : Finset ℕ} {L : ℕ} (hA : A ⊆ Finset.Icc 1 L) :
    A.map upEmb ⊆ Finset.Icc 1 (L + 1) := by
  intro x hx
  rw [Finset.mem_map] at hx
  obtain ⟨b, hb, rfl⟩ := hx
  have h := hA hb
  rw [Finset.mem_Icc] at h ⊢
  simp only [upEmb_apply]
  constructor <;> omega

/-- `A.map up` 不含滞后 `1`（当 `A` 的元素都 ≥ 1）。 -/
theorem not_one_mem_map_up {A : Finset ℕ} (hA : ∀ x ∈ A, 1 ≤ x) : 1 ∉ A.map upEmb := by
  intro h
  rw [Finset.mem_map] at h
  obtain ⟨b, hb, hb1⟩ := h
  simp only [upEmb_apply] at hb1
  have hb' : 1 ≤ b := hA b hb
  omega

/-- 向前平移一位（把 `x` 送到 `x-1`）。 -/
def downSet (B : Finset ℕ) : Finset ℕ := B.image (fun x => x - 1)

/-- `downSet` 的成员刻画。 -/
theorem mem_downSet {B : Finset ℕ} {y : ℕ} : y ∈ downSet B ↔ ∃ x ∈ B, x - 1 = y := by
  rw [downSet, Finset.mem_image]

/-- 向下平移再向上平移回到原集合（`B` 的元素都 ≥ 2）。 -/
theorem downSet_map_up {B : Finset ℕ} (h2 : ∀ x ∈ B, 2 ≤ x) :
    (downSet B).map upEmb = B := by
  ext z
  rw [Finset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [mem_downSet] at ha
    obtain ⟨x, hx, hxa⟩ := ha
    have h2x : 2 ≤ x := h2 x hx
    have hx' : a + 1 = x := by omega
    rw [upEmb_apply, hx']
    exact hx
  · intro hz
    refine ⟨z - 1, ?_, ?_⟩
    · rw [mem_downSet]
      exact ⟨z, hz, rfl⟩
    · rw [upEmb_apply]
      have h2z : 2 ≤ z := h2 z hz
      omega

/-- 向下平移保持基数（元素都 ≥ 2 时）。 -/
theorem card_downSet {B : Finset ℕ} (h2 : ∀ x ∈ B, 2 ≤ x) :
    (downSet B).card = B.card := by
  rw [downSet, Finset.card_image_of_injOn]
  intro x hx y hy hxy
  have hx2 : 2 ≤ x := h2 x hx
  have hy2 : 2 ≤ y := h2 y hy
  have hxy' : x - 1 = y - 1 := hxy
  omega

/-- 向下平移把 `[1,L+1]` 中不含 `1` 的子集送回 `[1,L]`。 -/
theorem downSet_subset_Icc {B : Finset ℕ} {L : ℕ} (hB : B ⊆ Finset.Icc 1 (L + 1))
    (h2 : ∀ x ∈ B, 2 ≤ x) : downSet B ⊆ Finset.Icc 1 L := by
  intro y hy
  rw [mem_downSet] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have h := hB hx
  rw [Finset.mem_Icc] at h
  rw [Finset.mem_Icc]
  have hx2 : 2 ≤ x := h2 x hx
  omega

/-- `[1,L]` 的 `s` 元子集 ↔ `[1,L+1]` 中不含 `1` 的 `s` 元子集。 -/
theorem sum_low {N : Type*} [AddCommMonoid N] (g : Finset ℕ → N) {s L : ℕ} :
    ∑ A ∈ (Finset.Icc 1 L).powersetCard s, g (A.map upEmb)
      = ∑ A ∈ ((Finset.Icc 1 (L + 1)).powersetCard s).filter (fun A => 1 ∉ A), g A := by
  refine Finset.sum_bij (fun A _ => A.map upEmb) ?_ ?_ ?_ ?_
  · intro A hA
    rw [Finset.mem_filter]
    rw [Finset.mem_powersetCard] at hA ⊢
    refine ⟨⟨map_up_subset_Icc hA.1, ?_⟩, ?_⟩
    · rw [Finset.card_map]
      exact hA.2
    · exact not_one_mem_map_up (fun x hx => (Finset.mem_Icc.mp (hA.1 hx)).1)
  · intro A1 _ A2 _ heq
    rw [Finset.map_inj] at heq
    exact heq
  · intro B hB
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hB
    obtain ⟨⟨hsub, hcard⟩, h1B⟩ := hB
    have h2 : ∀ x ∈ B, 2 ≤ x := by
      intro x hx
      have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (hsub hx)).1
      rcases Nat.eq_or_lt_of_le hx1 with h | h
      · exact absurd (h ▸ hx) h1B
      · omega
    refine ⟨downSet B, ?_, downSet_map_up h2⟩
    rw [Finset.mem_powersetCard]
    exact ⟨downSet_subset_Icc hsub h2, by rw [card_downSet h2]; exact hcard⟩
  · intro A _
    rfl

/-- `[1,L]` 的 `s-1` 元子集 ↔ `[1,L+1]` 中含 `1` 的 `s` 元子集（`s ≥ 1`）。 -/
theorem sum_high {N : Type*} [AddCommMonoid N] (g : Finset ℕ → N) {s L : ℕ} (hs : 1 ≤ s) :
    ∑ A ∈ (Finset.Icc 1 L).powersetCard (s - 1), g (insert 1 (A.map upEmb))
      = ∑ A ∈ ((Finset.Icc 1 (L + 1)).powersetCard s).filter (fun A => 1 ∈ A), g A := by
  refine Finset.sum_bij (fun A _ => insert 1 (A.map upEmb)) ?_ ?_ ?_ ?_
  · intro A hA
    rw [Finset.mem_filter]
    rw [Finset.mem_powersetCard] at hA ⊢
    obtain ⟨hsub, hcard⟩ := hA
    have hlag : ∀ x ∈ A, 1 ≤ x := fun x hx => (Finset.mem_Icc.mp (hsub hx)).1
    have hnot : 1 ∉ A.map upEmb := not_one_mem_map_up hlag
    refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self (1 : ℕ) (A.map upEmb)⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [Finset.mem_Icc]
        omega
      · exact map_up_subset_Icc hsub hx
    · rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hcard]
      omega
  · intro A1 h1 A2 h2 heq
    have hlag1 : ∀ x ∈ A1, 1 ≤ x :=
      fun x hx => (Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp h1).1 hx)).1
    have hlag2 : ∀ x ∈ A2, 1 ≤ x :=
      fun x hx => (Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp h2).1 hx)).1
    have hnot1 : 1 ∉ A1.map upEmb := not_one_mem_map_up hlag1
    have hnot2 : 1 ∉ A2.map upEmb := not_one_mem_map_up hlag2
    have h := congrArg (fun S => S.erase 1) heq
    simp only [Finset.erase_insert hnot1, Finset.erase_insert hnot2] at h
    rw [Finset.map_inj] at h
    exact h
  · intro B hB
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hB
    obtain ⟨⟨hsub, hcard⟩, h1B⟩ := hB
    have h2 : ∀ x ∈ B.erase 1, 2 ≤ x := by
      intro x hx
      obtain ⟨hxne, hxB⟩ := Finset.mem_erase.mp hx
      have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (hsub hxB)).1
      omega
    have hsub' : B.erase 1 ⊆ Finset.Icc 1 (L + 1) := fun x hx =>
      hsub (Finset.mem_erase.mp hx).2
    refine ⟨downSet (B.erase 1), ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨downSet_subset_Icc hsub' h2, by
        rw [card_downSet h2, Finset.card_erase_of_mem h1B, hcard]⟩
    · rw [downSet_map_up h2, Finset.insert_erase h1B]
  · intro A _
    rfl

/-- **有限和的分拆恒等式**：对任意加性目标 `g`，
`∑_{A⊆[1,L+1],|A|=s} g A = ∑_{A⊆[1,L],|A|=s} g(A+1) + ∑_{A⊆[1,L],|A|=s-1} g({1}∪(A+1))`
（`s ≥ 1`；`A+1` 表示整段滞后加一）。 -/
theorem sum_powersetCard_split {N : Type*} [AddCommMonoid N] (g : Finset ℕ → N)
    {s L : ℕ} (hs : 1 ≤ s) :
    ∑ A ∈ (Finset.Icc 1 (L + 1)).powersetCard s, g A
      = ∑ A ∈ (Finset.Icc 1 L).powersetCard s, g (A.map upEmb)
        + ∑ A ∈ (Finset.Icc 1 L).powersetCard (s - 1), g (insert 1 (A.map upEmb)) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := ((Finset.Icc 1 (L + 1)).powersetCard s)) (p := fun A => 1 ∈ A) (f := g)
  rw [← hsplit, ← sum_high g hs, ← sum_low g]
  exact add_comm _ _

/-! ## 5. 主定理：有限 Gram 递推与能量恒等式 -/

/-- **`gram_split_finite`（题书 S2 的有限版）**：
$$C_{s,L+1}=P^{\mathsf T}C_{s,L}P+D^{\mathsf T}C_{s-1,L}D\qquad(s\ge 1).$$
普通转置、行列方向如题书；证明只用"按最新一位分拆 + 两个显式双射"，没有极限。 -/
theorem gram_split_finite (M : Machine r) (π : Fin r → ℚ) {s L : ℕ} (hs : 1 ≤ s) :
    gramC M π s (L + 1) = M.Pmatᵀ * gramC M π s L * M.Pmat
      + M.Dmatᵀ * gramC M π (s - 1) L * M.Dmat := by
  unfold gramC
  rw [sum_powersetCard_split (fun A => gramA M π A) hs]
  congr 1
  · rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun A hA => ?_)
    have hmem := Finset.mem_powersetCard.mp hA
    have hlag : ∀ m ∈ A, 1 ≤ m := fun m hm => (Finset.mem_Icc.mp (hmem.1 hm)).1
    have hne : A.Nonempty := by
      rw [← Finset.card_pos, hmem.2]
      omega
    exact gramA_map_succ M π hne hlag
  · rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun A hA => ?_)
    have hmem := Finset.mem_powersetCard.mp hA
    have hlag : ∀ m ∈ A, 1 ≤ m := fun m hm => (Finset.mem_Icc.mp (hmem.1 hm)).1
    exact gramA_insert_one_map M π hlag

/-- `C_s - Pᵀ C_s P = Dᵀ C_{s-1} D` 的有限窗口版（左式只含旧长度的 `C_{s,L}`）。 -/
theorem gram_one_step (M : Machine r) (π : Fin r → ℚ) {s L : ℕ} (hs : 1 ≤ s) :
    gramC M π s (L + 1) - M.Pmatᵀ * gramC M π s L * M.Pmat
      = M.Dmatᵀ * gramC M π (s - 1) L * M.Dmat := by
  rw [gram_split_finite M π hs]
  abel

/-- **`one_step_energy_identity`**：有限窗口下
`M_s^{(L)} = tr(Π⁻¹ C_{s,L}) = ∑_{|A|=s,A⊆[1,L]} ‖a_A‖²_{π⁻¹}`。
（本式对任意 `π` 成立：两边逐项同为 `a_A(j)²/π_j`。） -/
theorem one_step_energy_identity (M : Machine r) (π : Fin r → ℚ) (s L : ℕ) :
    energy π (gramC M π s L) = gramMs M π s L := by
  unfold energy gramC gramMs Machine.wNormSq
  simp only [Matrix.sum_apply]
  have h1 : ∀ x : Fin r, (∑ c ∈ (Finset.Icc 1 L).powersetCard s, gramA M π c x x) / π x
      = ∑ c ∈ (Finset.Icc 1 L).powersetCard s, gramA M π c x x / π x := by
    intro x
    rw [div_eq_mul_inv, Finset.sum_mul]
    simp only [div_eq_mul_inv]
  simp only [h1]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [gramA, Matrix.vecMulVec_apply]
  ring

/-- `tr(Π⁻¹C)` 就是对角逆矩阵乘法的迹（两种坐标 `C_s` 与 `R_s=Π⁻¹C_s` 的桥）。 -/
theorem energy_eq_trace (π : Fin r → ℚ) (C : Matrix (Fin r) (Fin r) ℚ) :
    energy π C = Matrix.trace (Matrix.diagonal (fun j => (π j)⁻¹) * C) := by
  unfold energy
  unfold Matrix.trace
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.diagonal_apply_eq, div_eq_inv_mul]
  · intro k _ hk
    have hd : Matrix.diagonal (fun j => (π j)⁻¹) j k = 0 := by
      rw [Matrix.diagonal_apply, if_neg (Ne.symm hk)]
    rw [hd, zero_mul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- `M_s^{(L)} ≥ 0`（`π > 0` 时；每一项是平方除以正数）。 -/
theorem gramMs_nonneg (M : Machine r) (π : Fin r → ℚ) (hpos : ∀ j, 0 < π j) (s L : ℕ) :
    0 ≤ gramMs M π s L := by
  unfold gramMs Machine.wNormSq
  refine Finset.sum_nonneg (fun A _ => ?_)
  refine Finset.sum_nonneg (fun j _ => ?_)
  exact div_nonneg (sq_nonneg _) (le_of_lt (hpos j))

/-- `M_0^{(L)} = 1`（`π` 为概率向量时；空集项的 `π`-加权范数为 1）。 -/
theorem gramMs_zero (M : Machine r) (π : Fin r → ℚ) (hsum : ∑ j, π j = 1) (L : ℕ) :
    gramMs M π 0 L = 1 := by
  unfold gramMs Machine.wNormSq
  rw [Finset.powersetCard_zero]
  simp only [Finset.sum_singleton, aA_empty]
  have h : ∀ j : Fin r, π j ^ 2 / π j = π j := by
    intro j
    rcases eq_or_ne (π j) 0 with h0 | h0
    · rw [h0]
      simp
    · field_simp
  simp only [h]
  exact hsum

/-! ## 6. 有限窗口与一阶容量的接口

`L = 1, s = 1` 的窗口只剩 `A = {1}`，而 `a_{1} = u = πD`，于是 `M_1^{(1)} = Λ(1)`。
这把本文件的有限和与冻结接口 `Machine.firstLag` 直接对上。 -/

/-- `π ᵥ* D = u = πD`（两种记号的桥）。 -/
theorem vecMul_Dmat_eq_uVec (M : Machine r) (π : Fin r → ℚ) :
    π ᵥ* M.Dmat = M.uVec π := by
  funext j
  rw [Matrix.vecMul_apply_eq_sum]
  rfl

/-- `[1,1]` 的唯一 `1` 元子集是 `{1}`。 -/
theorem powersetCard_Icc_one_one : (Finset.Icc 1 1 : Finset ℕ).powersetCard 1 = {{1}} := by
  rw [Finset.Icc_self]
  ext A
  rw [Finset.mem_powersetCard, Finset.mem_singleton]
  constructor
  · rintro ⟨hsub, hcard⟩
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    have ha : a ∈ ({1} : Finset ℕ) := hsub (Finset.mem_singleton_self a)
    rw [Finset.mem_singleton] at ha
    rw [ha]
  · rintro rfl
    exact ⟨Finset.Subset.refl _, Finset.card_singleton 1⟩

/-- **有限窗口与一阶容量的接口**：`M_1^{(1)} = ‖u‖²_{π⁻¹} = Λ(1)`。 -/
theorem gramMs_one_one (M : Machine r) (π : Fin r → ℚ) :
    gramMs M π 1 1 = M.firstLag π := by
  unfold gramMs
  rw [powersetCard_Icc_one_one]
  simp only [Finset.sum_singleton]
  rw [aA, matA_singleton, show (1 : ℕ) - 1 = 0 from rfl, pow_zero, Matrix.mul_one,
    vecMul_Dmat_eq_uVec]
  rfl

/-! ## 7. 具体小机器的精确尾证书（题书 S2 的 `tail_certificate`）

对二态、三态 Černý 机器，给出**精确有理数**的全阶见证矩阵 `C_s`，并逐项验证：

1. 受约束的 Lyapunov 方程 `C_s = Pᵀ C_s P + Dᵀ C_{s-1} D`（正是 `gram_split_finite` 的极限形式）；
2. 类零和约束 `C_s·1 = 0`（每行和为零；`d=1` 时这就是 `D·1_{E_j}=0` 的逐类和为零空间）；
3. 迹值 `tr(Π⁻¹C_s) = Σ_j C_s(j,j)/π_j` 恰为基线 `2/3, 2/9, 2/27` 与 `28/75, 4/25, 316/1875`，
   部分和 `Σ_{s≤3}M_s` = `26/27` 与 `1316/1875`；
4. 两个平稳分布 `π` 满足 `IsStationary`。

**边界说明**：上面的见证是"全阶"解。本文件证明的是它们满足递推方程、类约束并给出精确迹值；
"有限窗口 `C_{s,L}` 的极限就等于它们"依赖 S2 的谱半径/唯一性论证（纸面），**不在本文件**。
有限窗口的独立数值核对（`L=1..6`，与 `a_A` 定义式逐项对照）见
`plan_v6/runs/R21/gram/sub-num/REPORT.md`。 -/

/-- 二态 Černý 机器（遇 0 复位到 0、遇 1 翻转）：与 `plan_v6/r21_memory.py` 的 `cerny(2)` 一致。 -/
def cerny2 : Machine 2 := ⟨![0, 0], ![1, 0]⟩

/-- 三态 Černý 机器：与 `plan_v6/r21_memory.py` 的 `cerny(3)` 一致。 -/
def cerny3 : Machine 3 := ⟨![0, 1, 0], ![1, 2, 0]⟩

/-- 二态 Černý 的平稳分布 `π = (2/3, 1/3)`。 -/
def cerny2Pi : Fin 2 → ℚ := ![2/3, 1/3]

/-- 三态 Černý 的平稳分布 `π = (2/5, 2/5, 1/5)`。 -/
def cerny3Pi : Fin 3 → ℚ := ![2/5, 2/5, 1/5]

theorem cerny2_Pmat : cerny2.Pmat = !![(1 : ℚ) / 2, 1 / 2; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Machine.Pmat, Machine.Tmat, cerny2]

theorem cerny2_Dmat : cerny2.Dmat = !![-(1 : ℚ) / 2, 1 / 2; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Machine.Dmat, Machine.Tmat, cerny2] <;> norm_num

theorem cerny3_Pmat :
    cerny3.Pmat = !![(1 : ℚ) / 2, 1 / 2, 0; 0, 1 / 2, 1 / 2; 1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Machine.Pmat, Machine.Tmat, cerny3]

theorem cerny3_Dmat :
    cerny3.Dmat = !![-(1 : ℚ) / 2, 1 / 2, 0; 0, -(1 : ℚ) / 2, 1 / 2; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Machine.Dmat, Machine.Tmat, cerny3] <;> norm_num

/-- 二态 Černý 的全阶一阶矩阵 `C_1`。 -/
def cerny2C1 : Matrix (Fin 2) (Fin 2) ℚ := !![(4 : ℚ) / 27, -4 / 27; -4 / 27, 4 / 27]

/-- 二态 Černý 的全阶二阶矩阵 `C_2 = (1/3) C_1`。 -/
def cerny2C2 : Matrix (Fin 2) (Fin 2) ℚ := !![(4 : ℚ) / 81, -4 / 81; -4 / 81, 4 / 81]

/-- 二态 Černý 的全阶三阶矩阵 `C_3 = (1/9) C_1`。 -/
def cerny2C3 : Matrix (Fin 2) (Fin 2) ℚ := !![(4 : ℚ) / 243, -4 / 243; -4 / 243, 4 / 243]

/-- 三态 Černý 的全阶一阶矩阵 `C_1`。 -/
def cerny3C1 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![(4 : ℚ) / 75, -4 / 375, -16 / 375; -4 / 375, 4 / 375, 0; -16 / 375, 0, 16 / 375]

/-- 三态 Černý 的全阶二阶矩阵 `C_2`。 -/
def cerny3C2 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![(44 : ℚ) / 1875, -12 / 625, -8 / 1875; -12 / 625, 44 / 1875, -8 / 1875;
    -8 / 1875, -8 / 1875, 16 / 1875]

/-- 三态 Černý 的全阶三阶矩阵 `C_3`。 -/
def cerny3C3 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![(12 : ℚ) / 625, -148 / 9375, -32 / 9375; -148 / 9375, 76 / 3125, -16 / 1875;
    -32 / 9375, -16 / 1875, 112 / 9375]

theorem cerny2_stationary : cerny2.IsStationary cerny2Pi := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [cerny2Pi] <;> norm_num
  · simp [cerny2Pi, Fin.sum_univ_two]
    norm_num
  · intro j
    rw [cerny2_Pmat]
    fin_cases j <;> simp [cerny2Pi, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem cerny3_stationary : cerny3.IsStationary cerny3Pi := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [cerny3Pi] <;> norm_num
  · simp [cerny3Pi, Fin.sum_univ_three]
    norm_num
  · intro j
    rw [cerny3_Pmat]
    fin_cases j <;> simp [cerny3Pi, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

theorem cerny2_res1 :
    cerny2.Pmatᵀ * cerny2C1 * cerny2.Pmat
      + cerny2.Dmatᵀ * Matrix.vecMulVec cerny2Pi cerny2Pi * cerny2.Dmat = cerny2C1 := by
  rw [cerny2_Pmat, cerny2_Dmat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cerny2C1, cerny2Pi, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.vecMulVec_apply, Matrix.add_apply, Fin.sum_univ_two] <;> norm_num

theorem cerny2_res2 :
    cerny2.Pmatᵀ * cerny2C2 * cerny2.Pmat
      + cerny2.Dmatᵀ * cerny2C1 * cerny2.Dmat = cerny2C2 := by
  rw [cerny2_Pmat, cerny2_Dmat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cerny2C1, cerny2C2, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.add_apply, Fin.sum_univ_two] <;> norm_num

theorem cerny2_res3 :
    cerny2.Pmatᵀ * cerny2C3 * cerny2.Pmat
      + cerny2.Dmatᵀ * cerny2C2 * cerny2.Dmat = cerny2C3 := by
  rw [cerny2_Pmat, cerny2_Dmat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cerny2C2, cerny2C3, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.add_apply, Fin.sum_univ_two] <;> norm_num

theorem cerny3_res1 :
    cerny3.Pmatᵀ * cerny3C1 * cerny3.Pmat
      + cerny3.Dmatᵀ * Matrix.vecMulVec cerny3Pi cerny3Pi * cerny3.Dmat = cerny3C1 := by
  rw [cerny3_Pmat, cerny3_Dmat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cerny3C1, cerny3Pi, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.vecMulVec_apply, Matrix.add_apply, Fin.sum_univ_three] <;> norm_num

theorem cerny3_res2 :
    cerny3.Pmatᵀ * cerny3C2 * cerny3.Pmat
      + cerny3.Dmatᵀ * cerny3C1 * cerny3.Dmat = cerny3C2 := by
  rw [cerny3_Pmat, cerny3_Dmat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cerny3C1, cerny3C2, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.add_apply, Fin.sum_univ_three] <;> norm_num

theorem cerny3_res3 :
    cerny3.Pmatᵀ * cerny3C3 * cerny3.Pmat
      + cerny3.Dmatᵀ * cerny3C2 * cerny3.Dmat = cerny3C3 := by
  rw [cerny3_Pmat, cerny3_Dmat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cerny3C2, cerny3C3, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.add_apply, Fin.sum_univ_three] <;> norm_num

theorem cerny2_energy1 : energy cerny2Pi cerny2C1 = 2 / 3 := by
  unfold energy
  simp [cerny2C1, cerny2Pi, Fin.sum_univ_two]
  norm_num

theorem cerny2_energy2 : energy cerny2Pi cerny2C2 = 2 / 9 := by
  unfold energy
  simp [cerny2C2, cerny2Pi, Fin.sum_univ_two]
  norm_num

theorem cerny2_energy3 : energy cerny2Pi cerny2C3 = 2 / 27 := by
  unfold energy
  simp [cerny2C3, cerny2Pi, Fin.sum_univ_two]
  norm_num

theorem cerny3_energy1 : energy cerny3Pi cerny3C1 = 28 / 75 := by
  unfold energy
  simp [cerny3C1, cerny3Pi, Fin.sum_univ_three]
  norm_num

theorem cerny3_energy2 : energy cerny3Pi cerny3C2 = 4 / 25 := by
  unfold energy
  simp [cerny3C2, cerny3Pi, Fin.sum_univ_three]
  norm_num

theorem cerny3_energy3 : energy cerny3Pi cerny3C3 = 316 / 1875 := by
  unfold energy
  simp [cerny3C3, cerny3Pi, Fin.sum_univ_three]
  norm_num

theorem cerny2_class1 : ∀ i : Fin 2, (∑ j, cerny2C1 i j) = 0 := by
  intro i
  fin_cases i <;> simp [cerny2C1, Fin.sum_univ_two] <;> norm_num

theorem cerny2_class2 : ∀ i : Fin 2, (∑ j, cerny2C2 i j) = 0 := by
  intro i
  fin_cases i <;> simp [cerny2C2, Fin.sum_univ_two] <;> norm_num

theorem cerny3_class1 : ∀ i : Fin 3, (∑ j, cerny3C1 i j) = 0 := by
  intro i
  fin_cases i <;> simp [cerny3C1, Fin.sum_univ_three] <;> norm_num

theorem cerny3_class2 : ∀ i : Fin 3, (∑ j, cerny3C2 i j) = 0 := by
  intro i
  fin_cases i <;> simp [cerny3C2, Fin.sum_univ_three] <;> norm_num

/-- **`tail_certificate`（题书 S2 的有限可复核证书）**：二态与三态 Černý 的
精确有理数全阶见证 —— 平稳性、`s=1,2,3` 的受约束 Lyapunov 方程、类零和约束、
`tr(Π⁻¹C_s)` 与基线的逐项相等、以及部分和 `Σ_{s≤3}M_s` 的值。 -/
theorem tail_certificate :
    cerny2.IsStationary cerny2Pi
      ∧ cerny3.IsStationary cerny3Pi
      ∧ (cerny2.Pmatᵀ * cerny2C1 * cerny2.Pmat
          + cerny2.Dmatᵀ * Matrix.vecMulVec cerny2Pi cerny2Pi * cerny2.Dmat = cerny2C1)
      ∧ (cerny2.Pmatᵀ * cerny2C2 * cerny2.Pmat
          + cerny2.Dmatᵀ * cerny2C1 * cerny2.Dmat = cerny2C2)
      ∧ (cerny2.Pmatᵀ * cerny2C3 * cerny2.Pmat
          + cerny2.Dmatᵀ * cerny2C2 * cerny2.Dmat = cerny2C3)
      ∧ (energy cerny2Pi cerny2C1 = 2 / 3)
      ∧ (energy cerny2Pi cerny2C2 = 2 / 9)
      ∧ (energy cerny2Pi cerny2C3 = 2 / 27)
      ∧ (energy cerny2Pi cerny2C1 + energy cerny2Pi cerny2C2
          + energy cerny2Pi cerny2C3 = 26 / 27)
      ∧ (cerny3.Pmatᵀ * cerny3C1 * cerny3.Pmat
          + cerny3.Dmatᵀ * Matrix.vecMulVec cerny3Pi cerny3Pi * cerny3.Dmat = cerny3C1)
      ∧ (cerny3.Pmatᵀ * cerny3C2 * cerny3.Pmat
          + cerny3.Dmatᵀ * cerny3C1 * cerny3.Dmat = cerny3C2)
      ∧ (cerny3.Pmatᵀ * cerny3C3 * cerny3.Pmat
          + cerny3.Dmatᵀ * cerny3C2 * cerny3.Dmat = cerny3C3)
      ∧ (energy cerny3Pi cerny3C1 = 28 / 75)
      ∧ (energy cerny3Pi cerny3C2 = 4 / 25)
      ∧ (energy cerny3Pi cerny3C3 = 316 / 1875)
      ∧ (energy cerny3Pi cerny3C1 + energy cerny3Pi cerny3C2
          + energy cerny3Pi cerny3C3 = 1316 / 1875)
      ∧ (∀ i : Fin 2, (∑ j, cerny2C1 i j) = 0)
      ∧ (∀ i : Fin 2, (∑ j, cerny2C2 i j) = 0)
      ∧ (∀ i : Fin 3, (∑ j, cerny3C1 i j) = 0)
      ∧ (∀ i : Fin 3, (∑ j, cerny3C2 i j) = 0) :=
  ⟨cerny2_stationary, cerny3_stationary, cerny2_res1, cerny2_res2, cerny2_res3,
    cerny2_energy1, cerny2_energy2, cerny2_energy3, by
      rw [cerny2_energy1, cerny2_energy2, cerny2_energy3]; norm_num,
    cerny3_res1, cerny3_res2, cerny3_res3,
    cerny3_energy1, cerny3_energy2, cerny3_energy3, by
      rw [cerny3_energy1, cerny3_energy2, cerny3_energy3]; norm_num,
    cerny2_class1, cerny2_class2, cerny3_class1, cerny3_class2⟩


/-! ### 位串上的 Walsh 基与均匀测度 -/

/-- 第 `j` 位的符号 `S_j = 2b_j − 1 ∈ {1,−1}`。 -/
def bitSign {L : ℕ} (b : Fin L → Bool) (j : Fin L) : ℚ := if b j then 1 else -1

/-- Walsh 特征 `χ_A = ∏_{j∈A} S_j`（用 `Fin L` 的下标表示滞后）。 -/
def bitChi {L : ℕ} (A : Finset (Fin L)) (b : Fin L → Bool) : ℚ := ∏ j ∈ A, bitSign b j

/-- 位串均匀测度下的期望 `E[g] = 2^{-L} ∑_b g(b)`。 -/
def bitExpect (L : ℕ) (g : (Fin L → Bool) → ℚ) : ℚ := (1 / 2 : ℚ) ^ L * ∑ b, g b

/-- `χ_A` 的乘积形式。 -/
theorem bitChi_mul_eq {L : ℕ} (A : Finset (Fin L)) (b b' : Fin L → Bool) :
    bitChi A b * bitChi A b' = ∏ j ∈ A, (bitSign b j * bitSign b' j) := by
  rw [bitChi, bitChi, Finset.prod_mul_distrib]

/-- 子集求和因子化：`∑_{A⊆s} ∏_{j∈A} t_j = ∏_{j∈s} (1 + t_j)`。 -/
theorem sum_powerset_prod {L : ℕ} (t : Fin L → ℚ) :
    ∑ A ∈ (Finset.univ : Finset (Fin L)).powerset, ∏ j ∈ A, t j
      = ∏ j : Fin L, (1 + t j) := by
  have h := Finset.prod_add t (fun _ => (1 : ℚ)) (Finset.univ : Finset (Fin L))
  have h2 : (∏ j : Fin L, (1 + t j)) = ∏ j ∈ (Finset.univ : Finset (Fin L)), (t j + 1) :=
    Finset.prod_congr rfl (fun j _ => add_comm _ _)
  rw [h2, h]
  simp

/-- 每个因子 `1 + S_j(b)S_j(b')` 在两串该位相同为 `2`，不同为 `0`。 -/
theorem bitSign_factor {L : ℕ} (b b' : Fin L → Bool) (j : Fin L) :
    1 + bitSign b j * bitSign b' j = if b j = b' j then 2 else 0 := by
  cases h1 : b j <;> cases h2 : b' j <;> simp [bitSign, h1, h2] <;> norm_num

/-- **Walsh 正交性**（有限、均匀测度、不归一）：`∑_{A⊆[L]} χ_A(b)χ_A(b') = 2^L δ_{bb'}`。 -/
theorem bitChi_orthogonal (L : ℕ) (b b' : Fin L → Bool) :
    ∑ A ∈ (Finset.univ : Finset (Fin L)).powerset, bitChi A b * bitChi A b'
      = if b = b' then (2 : ℚ) ^ L else 0 := by
  rw [Finset.sum_congr rfl (fun A _ => bitChi_mul_eq A b b')]
  rw [sum_powerset_prod (fun j => bitSign b j * bitSign b' j)]
  rw [Finset.prod_congr rfl (fun j _ => bitSign_factor b b' j)]
  by_cases h : b = b'
  · subst h
    rw [if_pos rfl]
    rw [Finset.prod_congr rfl (fun j _ => if_pos rfl)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [if_neg h]
    have hex : ∃ j : Fin L, b j ≠ b' j := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- 期望与减法相容。 -/
theorem bitExpect_sub (L : ℕ) (g h : (Fin L → Bool) → ℚ) :
    bitExpect L (fun b => g b - h b) = bitExpect L g - bitExpect L h := by
  unfold bitExpect
  rw [Finset.sum_sub_distrib]
  ring

/-- 期望与加法相容。 -/
theorem bitExpect_add (L : ℕ) (g h : (Fin L → Bool) → ℚ) :
    bitExpect L (fun b => g b + h b) = bitExpect L g + bitExpect L h := by
  unfold bitExpect
  rw [Finset.sum_add_distrib]
  ring

/-- 逐点相等则期望相等。 -/
theorem bitExpect_congr (L : ℕ) {g h : (Fin L → Bool) → ℚ} (H : ∀ b, g b = h b) :
    bitExpect L g = bitExpect L h := by
  unfold bitExpect
  rw [Finset.sum_congr rfl (fun b _ => H b)]

/-- 双重和化为对角：`∑_b ∑_{b'} g b g b' (if b = b' then 2^L else 0) = 2^L ∑_b g b ^ 2`。 -/
theorem sum_diag (L : ℕ) (g : (Fin L → Bool) → ℚ) :
    ∑ b : Fin L → Bool, ∑ b' : Fin L → Bool,
        g b * g b' * (if b = b' then (2 : ℚ) ^ L else 0)
      = (2 : ℚ) ^ L * ∑ b : Fin L → Bool, g b ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_eq_single b]
  · rw [if_pos rfl]
    ring
  · intro b' _ hb'
    rw [if_neg (fun hbb => hb' hbb.symm), mul_zero]
  · intro hb
    exact absurd (Finset.mem_univ b) hb

/-- 双重和与正交性：`∑_A (∑_b g b χ_A(b))² = 2^L ∑_b g b²`。 -/
theorem sum_chi_sq (L : ℕ) (g : (Fin L → Bool) → ℚ) :
    ∑ A ∈ (Finset.univ : Finset (Fin L)).powerset,
        (∑ b, g b * bitChi A b) * (∑ b, g b * bitChi A b)
      = (2 : ℚ) ^ L * ∑ b : Fin L → Bool, g b ^ 2 := by
  have step1 : ∑ A ∈ (Finset.univ : Finset (Fin L)).powerset,
        (∑ b, g b * bitChi A b) * (∑ b, g b * bitChi A b)
      = ∑ A ∈ (Finset.univ : Finset (Fin L)).powerset, ∑ b,
          ∑ b', (g b * bitChi A b) * (g b' * bitChi A b') := by
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [Finset.sum_mul_sum (s := (Finset.univ : Finset (Fin L → Bool)))
      (t := (Finset.univ : Finset (Fin L → Bool)))
      (f := fun b => g b * bitChi A b) (g := fun b' => g b' * bitChi A b')]
  rw [step1]
  have step2 : ∑ A ∈ (Finset.univ : Finset (Fin L)).powerset, ∑ b,
        ∑ b', (g b * bitChi A b) * (g b' * bitChi A b')
      = ∑ b : Fin L → Bool, ∑ b' : Fin L → Bool,
          g b * g b' * (∑ A ∈ (Finset.univ : Finset (Fin L)).powerset,
            bitChi A b * bitChi A b') := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b' _ => ?_)
    rw [Finset.sum_congr rfl (fun A _ => by
      ring : ∀ A ∈ (Finset.univ : Finset (Fin L)).powerset,
        (g b * bitChi A b) * (g b' * bitChi A b')
          = (g b * g b') * (bitChi A b * bitChi A b'))]
    rw [← Finset.mul_sum]
  rw [step2]
  have step3 : ∑ b : Fin L → Bool, ∑ b' : Fin L → Bool,
        g b * g b' * (∑ A ∈ (Finset.univ : Finset (Fin L)).powerset,
          bitChi A b * bitChi A b')
      = ∑ b : Fin L → Bool, ∑ b' : Fin L → Bool,
          g b * g b' * (if b = b' then (2 : ℚ) ^ L else 0) := by
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun b' _ => ?_))
    rw [bitChi_orthogonal]
  rw [step3, sum_diag]

/-- **有限 Parseval**：`∑_{A⊆[L]} (E[g χ_A])² = E[g²]`（位串均匀测度）。 -/
theorem parseval_bits (L : ℕ) (g : (Fin L → Bool) → ℚ) :
    ∑ A ∈ (Finset.univ : Finset (Fin L)).powerset,
        (bitExpect L (fun b => g b * bitChi A b)) ^ 2
      = bitExpect L (fun b => g b ^ 2) := by
  have hsq : ∀ A : Finset (Fin L),
      (bitExpect L (fun b => g b * bitChi A b)) ^ 2
        = (1 / 2 : ℚ) ^ L * (1 / 2 : ℚ) ^ L *
            ((∑ b, g b * bitChi A b) * (∑ b, g b * bitChi A b)) := by
    intro A
    unfold bitExpect
    ring
  rw [Finset.sum_congr rfl (fun A _ => hsq A)]
  rw [← Finset.mul_sum]
  rw [sum_chi_sq]
  unfold bitExpect
  have hcancel : (1 / 2 : ℚ) ^ L * (1 / 2 : ℚ) ^ L * (2 : ℚ) ^ L = (1 / 2 : ℚ) ^ L := by
    rw [← mul_pow, ← mul_pow]
    norm_num
  calc (1 / 2 : ℚ) ^ L * (1 / 2 : ℚ) ^ L * ((2 : ℚ) ^ L * ∑ b, g b ^ 2)
      = ((1 / 2 : ℚ) ^ L * (1 / 2 : ℚ) ^ L * (2 : ℚ) ^ L) * ∑ b, g b ^ 2 := by ring
    _ = (1 / 2 : ℚ) ^ L * ∑ b, g b ^ 2 := by rw [hcancel]

/-! ### 条件期望 `f_{L,j}` 与乘积链 -/

/-- 位串对应的乘积链 `T_{b_L} ⋯ T_{b_1}`（下标 0 = 最新位，乘积从最老位开始）。 -/
noncomputable def pathMat (M : Machine r) : (L : ℕ) → (Fin L → Bool) → Matrix (Fin r) (Fin r) ℚ
  | 0, _ => 1
  | L + 1, b => M.Tmat (b (Fin.natAdd L 0)) * pathMat M L (fun i => b (Fin.castAdd 1 i))

theorem pathMat_zero (M : Machine r) (b : Fin 0 → Bool) : pathMat M 0 b = 1 := by
  rw [pathMat]

theorem pathMat_succ (M : Machine r) (L : ℕ) (b : Fin (L + 1) → Bool) :
    pathMat M (L + 1) b
      = M.Tmat (b (Fin.natAdd L 0)) * pathMat M L (fun i => b (Fin.castAdd 1 i)) := by
  rw [pathMat]

/-- 条件期望向量 `f_{L,·}(b) = π T_{b_L} ⋯ T_{b_1}`（行向量）。 -/
noncomputable def pvec (M : Machine r) (π : Fin r → ℚ) (L : ℕ) (b : Fin L → Bool) :
    Fin r → ℚ :=
  π ᵥ* pathMat M L b

/-- `T_0 + T_1 = 2 P`。 -/
theorem Tmat_add_eq (M : Machine r) :
    M.Tmat false + M.Tmat true = (2 : ℚ) • M.Pmat := by
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, Machine.Pmat_unfold]
  ring

/-- 位串上的平均乘积链：`∑_b T_{b_L}⋯T_{b_1} = 2^L • P^L`。 -/
theorem pathMat_sum (M : Machine r) :
    ∀ L : ℕ, (∑ b : Fin L → Bool, pathMat M L b) = (2 : ℚ) ^ L • (M.Pmat ^ L) := by
  intro L
  induction L with
  | zero =>
    rw [pow_zero, one_smul]
    simp [pathMat]
  | succ L ih =>
    rw [Fintype.sum_equiv (Fin.succFunEquiv Bool L) (fun b => pathMat M (L + 1) b)
      (fun p : (Fin L → Bool) × Bool => M.Tmat p.2 * pathMat M L p.1) (fun b => by
        rw [pathMat_succ, Fin.succFunEquiv_apply])]
    rw [Fintype.sum_prod_type (f := fun p : (Fin L → Bool) × Bool =>
      M.Tmat p.2 * pathMat M L p.1)]
    rw [Finset.sum_comm]
    rw [show (∑ a : Bool, ∑ b' : Fin L → Bool, M.Tmat a * pathMat M L b')
        = (∑ a : Bool, M.Tmat a) * (∑ b' : Fin L → Bool, pathMat M L b') from by
      calc ∑ a : Bool, ∑ b' : Fin L → Bool, M.Tmat a * pathMat M L b'
          = ∑ a : Bool, M.Tmat a * (∑ b' : Fin L → Bool, pathMat M L b') := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Finset.mul_sum]
        _ = (∑ a : Bool, M.Tmat a) * (∑ b' : Fin L → Bool, pathMat M L b') := by
            rw [Finset.sum_mul]]
    have hb : (∑ a : Bool, M.Tmat a) = M.Tmat false + M.Tmat true := by
      rw [Fintype.sum_bool (f := fun a : Bool => M.Tmat a)]
      exact add_comm _ _
    rw [hb, Tmat_add_eq, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← pow_succ', ← pow_succ']

/-! ### 有限预算恒等式（S2+，不含极限） -/

/-- 有限窗口 Walsh 系数 `a_A^{(L)}(j) = E[f_{L,j} χ_A]`。 -/
noncomputable def walshCoef (M : Machine r) (π : Fin r → ℚ) (L : ℕ) (A : Finset (Fin L))
    (j : Fin r) : ℚ :=
  bitExpect L (fun b => pvec M π L b j * bitChi A b)

/-- 有限窗口能量 `M_s^{(L)}`（S2+ 版：用 `a_A^{(L)} = E[f χ_A]` 定义）。 -/
noncomputable def barMs (M : Machine r) (π : Fin r → ℚ) (L s : ℕ) : ℚ :=
  ∑ A ∈ (Finset.univ : Finset (Fin L)).powerset,
    if A.card = s then ∑ j, (walshCoef M π L A j) ^ 2 / π j else 0

/-- 不可见残差 `U_L = ∑_j E[f(1−f)]/π_j`（位串均匀测度）。 -/
noncomputable def barU (M : Machine r) (π : Fin r → ℚ) (L : ℕ) : ℚ :=
  ∑ j, bitExpect L (fun b => pvec M π L b j * (1 - pvec M π L b j)) / π j

/-- **第 1 条：有限 Parseval**（`A ⊆ [L]` 的 Walsh 系数平方和 = `E[f²]`）。 -/
theorem finite_parseval (M : Machine r) (π : Fin r → ℚ) (L : ℕ) (j : Fin r) :
    ∑ A ∈ (Finset.univ : Finset (Fin L)).powerset, (walshCoef M π L A j) ^ 2
      = bitExpect L (fun b => pvec M π L b j ^ 2) :=
  parseval_bits L (fun b => pvec M π L b j)

/-- 平稳性：`π ᵥ* P = π`。 -/
theorem vecMul_Pmat_eq (M : Machine r) (π : Fin r → ℚ) (hstat : M.IsStationary π) :
    π ᵥ* M.Pmat = π := by
  funext j
  rw [Matrix.vecMul_apply_eq_sum]
  exact hstat.2.2 j

/-- 平稳性迭代：`π ᵥ* P^L = π`。 -/
theorem vecMul_pow_Pmat (M : Machine r) (π : Fin r → ℚ) (hstat : M.IsStationary π) :
    ∀ L : ℕ, π ᵥ* (M.Pmat ^ L) = π := by
  intro L
  induction L with
  | zero => rw [pow_zero, Matrix.vecMul_one]
  | succ n ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, vecMul_Pmat_eq M π hstat]

/-- **条件期望的期望 = 概率**：`E[f_{L,j}] = π_j`（需平稳性）。 -/
theorem bitExpect_pvec (M : Machine r) (π : Fin r → ℚ) (hstat : M.IsStationary π) (L : ℕ) :
    ∀ j, bitExpect L (fun b => pvec M π L b j) = π j := by
  intro j
  unfold bitExpect pvec
  have h1 : (∑ b : Fin L → Bool, (π ᵥ* pathMat M L b) j)
      = ∑ i, π i * ((∑ b : Fin L → Bool, pathMat M L b) i j) := by
    calc ∑ b, (π ᵥ* pathMat M L b) j
        = ∑ b, ∑ i, π i * pathMat M L b i j := by
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [Matrix.vecMul_apply_eq_sum]
      _ = ∑ i, π i * (∑ b, pathMat M L b i j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
      _ = ∑ i, π i * ((∑ b : Fin L → Bool, pathMat M L b) i j) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Matrix.sum_apply]
  rw [h1, pathMat_sum]
  simp only [Matrix.smul_apply, smul_eq_mul]
  have h2 : (∑ i, π i * ((2 : ℚ) ^ L * (M.Pmat ^ L) i j))
      = (2 : ℚ) ^ L * ∑ i, π i * (M.Pmat ^ L) i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  rw [h2]
  have hc : (1 / 2 : ℚ) ^ L * (2 : ℚ) ^ L = 1 := by
    rw [← mul_pow]
    norm_num
  rw [← mul_assoc, hc, one_mul]
  rw [show (∑ i, π i * (M.Pmat ^ L) i j) = (π ᵥ* (M.Pmat ^ L)) j from by
    rw [Matrix.vecMul_apply_eq_sum]]
  rw [vecMul_pow_Pmat M π hstat L]

/-- `∑_{s≤L} M_s^{(L)}` 等于按全子集求和（按基数分组）。 -/
theorem sum_barMs (M : Machine r) (π : Fin r → ℚ) (L : ℕ) :
    (∑ s ∈ Finset.range (L + 1), barMs M π L s)
      = ∑ A ∈ (Finset.univ : Finset (Fin L)).powerset,
          ∑ j, (walshCoef M π L A j) ^ 2 / π j := by
  unfold barMs
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun A hA => ?_)
  rw [Finset.sum_ite_eq]
  have hcard : A.card ≤ L := by
    have h1 : A.card ≤ (Finset.univ : Finset (Fin L)).card :=
      Finset.card_le_card (Finset.mem_powerset.mp hA)
    rwa [Finset.card_univ, Fintype.card_fin] at h1
  rw [if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le hcard))]

/-- **第 2 条：有限预算恒等式** `∑_{s≤L} M_s^{(L)} + U_L = r`（纯有限，无需极限）。 -/
theorem budget_finite (M : Machine r) (π : Fin r → ℚ) (hstat : M.IsStationary π)
    (hne : ∀ j, π j ≠ 0) (L : ℕ) :
    (∑ s ∈ Finset.range (L + 1), barMs M π L s) + barU M π L = r := by
  have hsumM : (∑ s ∈ Finset.range (L + 1), barMs M π L s)
      = ∑ j, bitExpect L (fun b => pvec M π L b j ^ 2) / π j := by
    rw [sum_barMs, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_div, finite_parseval]
  have hU : barU M π L
      = ∑ j, (bitExpect L (fun b => pvec M π L b j)
          - bitExpect L (fun b => pvec M π L b j ^ 2)) / π j := by
    unfold barU
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    rw [← bitExpect_sub]
    exact bitExpect_congr L (fun b => by ring)
  rw [hsumM, hU, ← Finset.sum_add_distrib]
  have hper : ∀ j : Fin r,
      bitExpect L (fun b => pvec M π L b j ^ 2) / π j
        + (bitExpect L (fun b => pvec M π L b j)
            - bitExpect L (fun b => pvec M π L b j ^ 2)) / π j = 1 := by
    intro j
    rw [← add_div]
    have hnum : bitExpect L (fun b => pvec M π L b j ^ 2)
        + (bitExpect L (fun b => pvec M π L b j)
            - bitExpect L (fun b => pvec M π L b j ^ 2))
        = bitExpect L (fun b => pvec M π L b j) := by ring
    rw [hnum, bitExpect_pvec M π hstat L j, div_self (hne j)]
  rw [Finset.sum_congr rfl (fun j _ => hper j)]
  simp


/-- `Fin.append b a` 的前 `L` 位就是 `b`。 -/
theorem append_rest {L : ℕ} (b : Fin L → Bool) (a : Bool) :
    (fun i => Fin.append b (fun _ => a) (Fin.castAdd 1 i)) = b := by
  funext i
  rw [Fin.append_left]

/-- 乘积链在最后一位上分裂：`pathMat (L+1) (b 接 a) = T_a * pathMat L b`。 -/
theorem pathMat_append_last (M : Machine r) (L : ℕ) (b : Fin L → Bool) (a : Bool) :
    pathMat M (L + 1) (Fin.append b (fun _ => a)) = M.Tmat a * pathMat M L b := by
  rw [pathMat_succ, Fin.append_right, append_rest]

/-- `(1/2) T_1 + (1/2) T_0 = P`。 -/
theorem half_Tmat_add (M : Machine r) :
    (1 / 2 : ℚ) • M.Tmat true + (1 / 2 : ℚ) • M.Tmat false = M.Pmat := by
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Machine.Pmat_unfold,
    Machine.Tmat_unfold, Machine.Tmat_unfold]
  ring

/-- 矩阵层面的鞅平均：对最老一位取平均得到 `P * pathMat L b`。 -/
theorem pathMat_avg_last (M : Machine r) (L : ℕ) (b : Fin L → Bool) :
    (∑ a : Bool, (1 / 2 : ℚ) • pathMat M (L + 1) (Fin.append b (fun _ => a)))
      = M.Pmat * pathMat M L b := by
  rw [Finset.sum_congr rfl (fun a _ => by rw [pathMat_append_last])]
  rw [Fintype.sum_bool]
  rw [← Matrix.smul_mul, ← Matrix.smul_mul]
  rw [← Matrix.add_mul, half_Tmat_add]

/-- **`pvec_martingale_avg`（第 1 条）**：对最老一位取平均回到 `f_{L,j}`：
`∑_{a:Bool} (1/2) f_{L+1,j}(b 接 a) = f_{L,j}(b)`。只用 `IsStationary`。 -/
theorem pvec_martingale_avg (M : Machine r) (π : Fin r → ℚ) (hstat : M.IsStationary π)
    (L : ℕ) (j : Fin r) (b : Fin L → Bool) :
    (∑ a : Bool, (1 / 2) * pvec M π (L + 1) (Fin.append b (fun _ => a)) j)
      = pvec M π L b j := by
  have hentry : ∀ i : Fin r,
      (∑ a : Bool, (1 / 2) * pathMat M (L + 1) (Fin.append b (fun _ => a)) i j)
        = (∑ a : Bool, (1 / 2 : ℚ) • pathMat M (L + 1) (Fin.append b (fun _ => a))) i j := by
    intro i
    rw [Fintype.sum_bool, Fintype.sum_bool, Matrix.add_apply, Matrix.smul_apply,
      Matrix.smul_apply]
    ring
  calc ∑ a : Bool, (1 / 2) * pvec M π (L + 1) (Fin.append b (fun _ => a)) j
      = ∑ a : Bool, (1 / 2) * (∑ i, π i * pathMat M (L + 1) (Fin.append b (fun _ => a)) i j) := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [pvec, Matrix.vecMul_apply_eq_sum]
    _ = ∑ a : Bool, ∑ i,
          (1 / 2) * (π i * pathMat M (L + 1) (Fin.append b (fun _ => a)) i j) := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.mul_sum]
    _ = ∑ i, ∑ a : Bool,
          (1 / 2) * (π i * pathMat M (L + 1) (Fin.append b (fun _ => a)) i j) := by
        rw [Finset.sum_comm]
    _ = ∑ i, π i * (∑ a : Bool, (1 / 2) * pathMat M (L + 1) (Fin.append b (fun _ => a)) i j) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        ring
    _ = ∑ i, π i * ((∑ a : Bool, (1 / 2 : ℚ) • pathMat M (L + 1) (Fin.append b (fun _ => a))) i j) := by
        refine Finset.sum_congr rfl (fun i _ => by rw [hentry i])
    _ = ∑ i, π i * (M.Pmat * pathMat M L b) i j := by
        rw [pathMat_avg_last]
    _ = (π ᵥ* (M.Pmat * pathMat M L b)) j := by
        rw [Matrix.vecMul_apply_eq_sum]
    _ = ((π ᵥ* M.Pmat) ᵥ* pathMat M L b) j := by
        rw [Matrix.vecMul_vecMul]
    _ = (π ᵥ* pathMat M L b) j := by
        rw [vecMul_Pmat_eq M π hstat]
    _ = pvec M π L b j := rfl


/-! ## 全阶极限（ℝ 层）：`barMs` 单调、`f ∈ [0,1]`、主定理 `allOrder_budget` -/

/-- 把 `Fin L` 嵌入 `Fin (L+1)` 的**最老位之后**（即 `i ↦ i`，末位空出）。 -/
def castAddEmb (L : ℕ) : Fin L ↪ Fin (L + 1) :=
  ⟨Fin.castAdd 1, fun a b h => Fin.castAdd_inj.mp h⟩

/-- `(Fin L → Bool) × Bool ≃ (Fin (L+1) → Bool)`：把 `a` 接在末尾。 -/
def appLastEquiv (L : ℕ) : (Fin L → Bool) × Bool ≃ (Fin (L + 1) → Bool) where
  toFun p := Fin.append p.1 (fun _ => p.2)
  invFun b := (fun i => b (Fin.castAdd 1 i), b (Fin.natAdd L 0))
  left_inv p := by
    refine Prod.ext ?_ ?_
    · funext i
      dsimp only
      rw [Fin.append_left]
    · dsimp only
      rw [Fin.append_right]
  right_inv b := by
    dsimp only
    have h1 : (fun i : Fin 1 => b (Fin.natAdd L i)) = (fun _ => b (Fin.natAdd L 0)) := by
      funext i
      rw [show i = 0 from Subsingleton.elim i 0]
    rw [← h1]
    exact Fin.append_castAdd_natAdd

/-- 位串求和按末位分裂。 -/
theorem sum_bits_succ (L : ℕ) (g : (Fin (L + 1) → Bool) → ℚ) :
    (∑ b' : Fin (L + 1) → Bool, g b')
      = ∑ b : Fin L → Bool, ∑ a : Bool, g (Fin.append b (fun _ => a)) := by
  refine (Fintype.sum_equiv (appLastEquiv L) _ g (fun p => rfl)).symm.trans ?_
  exact Fintype.sum_prod_type (fun p : (Fin L → Bool) × Bool => g (Fin.append p.1 (fun _ => p.2)))

/-- `χ` 在嵌入下的拉回：`χ_{A.map e}(b) = χ_A(b ∘ e)`。 -/
theorem bitChi_map_castAdd {L : ℕ} (A : Finset (Fin L)) (b : Fin (L + 1) → Bool) :
    bitChi (A.map (castAddEmb L)) b = bitChi A (fun i => b (Fin.castAdd 1 i)) := by
  unfold bitChi bitSign
  rw [Finset.prod_map]
  rfl

/-- `χ` 与"接末位"相容：`χ_{A.map e}(b 接 a) = χ_A(b)`。 -/
theorem bitChi_append_castAdd {L : ℕ} (A : Finset (Fin L)) (b : Fin L → Bool) (a : Bool) :
    bitChi (A.map (castAddEmb L)) (Fin.append b (fun _ => a)) = bitChi A b := by
  rw [bitChi_map_castAdd, append_rest]

/-- **测试函数引理**：`a_{A.map e}^{(L+1)} = a_A^{(L)}`（Walsh 系数与新位无关）。 -/
theorem walshCoef_map_castAdd (M : Machine r) (π : Fin r → ℚ) (hstat : M.IsStationary π)
    (L : ℕ) (A : Finset (Fin L)) (j : Fin r) :
    walshCoef M π (L + 1) (A.map (castAddEmb L)) j = walshCoef M π L A j := by
  unfold walshCoef bitExpect
  rw [sum_bits_succ]
  have hchi : ∀ (b : Fin L → Bool) (a : Bool),
      bitChi (A.map (castAddEmb L)) (Fin.append b (fun _ => a)) = bitChi A b :=
    fun b a => bitChi_append_castAdd A b a
  rw [Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => by rw [hchi b a]))]
  have hfac : ∀ b : Fin L → Bool,
      (∑ a : Bool, pvec M π (L + 1) (Fin.append b (fun _ => a)) j * bitChi A b)
        = (∑ a : Bool, pvec M π (L + 1) (Fin.append b (fun _ => a)) j) * bitChi A b := by
    intro b
    rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun b _ => hfac b)]
  have hstep : ∀ b : Fin L → Bool,
      (∑ a : Bool, pvec M π (L + 1) (Fin.append b (fun _ => a)) j) = 2 * pvec M π L b j := by
    intro b
    have h := pvec_martingale_avg M π hstat L j b
    calc (∑ a : Bool, pvec M π (L + 1) (Fin.append b (fun _ => a)) j)
        = ∑ a : Bool, 2 * ((1 / 2 : ℚ) * pvec M π (L + 1) (Fin.append b (fun _ => a)) j) := by
          refine Finset.sum_congr rfl (fun a _ => by ring)
      _ = 2 * ∑ a : Bool, (1 / 2 : ℚ) * pvec M π (L + 1) (Fin.append b (fun _ => a)) j := by
          rw [Finset.mul_sum]
      _ = 2 * pvec M π L b j := by rw [h]
  rw [Finset.sum_congr rfl (fun b _ => by rw [hstep b])]
  have h2 : (∑ b : Fin L → Bool, (2 * pvec M π L b j) * bitChi A b)
      = 2 * ∑ b : Fin L → Bool, pvec M π L b j * bitChi A b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => by ring)
  rw [h2, pow_succ]
  ring

/-! ## 第 2 步：`barMs` 非负 + 关于 `L` 单调 -/

/-- `M_s^{(L)} ≥ 0`（`π > 0`）。 -/
theorem barMs_nonneg (M : Machine r) (π : Fin r → ℚ) (hpos : ∀ j, 0 < π j) (L s : ℕ) :
    0 ≤ barMs M π L s := by
  unfold barMs
  refine Finset.sum_nonneg (fun A _ => ?_)
  by_cases h : A.card = s
  · rw [if_pos h]
    exact Finset.sum_nonneg (fun j _ => div_nonneg (sq_nonneg _) (le_of_lt (hpos j)))
  · rw [if_neg h]

/-- `s > L` 时 `M_s^{(L)} = 0`（`Fin L` 上没有 `s` 元子集）。 -/
theorem barMs_eq_zero_of_lt (M : Machine r) (π : Fin r → ℚ) {L s : ℕ} (h : L < s) :
    barMs M π L s = 0 := by
  unfold barMs
  refine Finset.sum_eq_zero (fun A hA => ?_)
  rw [if_neg]
  intro hcard
  have h1 : A.card ≤ (Finset.univ : Finset (Fin L)).card :=
    Finset.card_le_card (Finset.mem_powerset.mp hA)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  omega

/-- **`barMs` 关于 `L` 单调**：`A ↦ A.map (castAddEmb L)` 嵌入，Walsh 系数不变，多出的项非负。 -/
theorem barMs_mono (M : Machine r) (π : Fin r → ℚ) (hstat : M.IsStationary π)
    (hpos : ∀ j, 0 < π j) (L s : ℕ) :
    barMs M π L s ≤ barMs M π (L + 1) s := by
  have hsub : ((Finset.univ : Finset (Fin L)).powerset.image (fun A => A.map (castAddEmb L)))
      ⊆ (Finset.univ : Finset (Fin (L + 1))).powerset := by
    intro A' hA'
    rw [Finset.mem_image] at hA'
    obtain ⟨A, -, rfl⟩ := hA'
    rw [Finset.mem_powerset]
    exact Finset.subset_univ _
  have hnn : ∀ A' ∈ (Finset.univ : Finset (Fin (L + 1))).powerset,
      A' ∉ (Finset.univ : Finset (Fin L)).powerset.image (fun A => A.map (castAddEmb L)) →
      0 ≤ (if A'.card = s then ∑ j, (walshCoef M π (L + 1) A' j) ^ 2 / π j else 0) := by
    intro A' _ _
    by_cases h : A'.card = s
    · rw [if_pos h]
      exact Finset.sum_nonneg (fun j _ => div_nonneg (sq_nonneg _) (le_of_lt (hpos j)))
    · rw [if_neg h]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
  have hinj : Set.InjOn (fun A : Finset (Fin L) => A.map (castAddEmb L))
      ↑((Finset.univ : Finset (Fin L)).powerset) := by
    intro A _ B _ hAB
    exact Finset.map_inj.mp hAB
  rw [Finset.sum_image hinj] at hle
  unfold barMs
  refine (le_of_eq ?_).trans hle
  refine Finset.sum_congr rfl (fun A hA => ?_)
  by_cases h : A.card = s
  · have h' : (A.map (castAddEmb L)).card = s := by rw [Finset.card_map]; exact h
    rw [if_pos h, if_pos h']
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [walshCoef_map_castAdd M π hstat L A j]
  · have h' : (A.map (castAddEmb L)).card ≠ s := by rw [Finset.card_map]; exact h
    rw [if_neg h, if_neg h']

/-! ## 第 3 步：乘积链的行随机性 ⇒ `f ∈ [0,1]` ⇒ `barU ≥ 0` -/

/-- `Tmat` 的元素属于 `{0,1}`，故非负。 -/
theorem Tmat_nonneg (M : Machine r) (a : Bool) (i j : Fin r) : 0 ≤ M.Tmat a i j := by
  rw [Machine.Tmat_unfold]
  split_ifs <;> norm_num

/-- `pathMat` 的每个元素非负。 -/
theorem pathMat_nonneg (M : Machine r) : ∀ (L : ℕ) (b : Fin L → Bool) (i j : Fin r),
    0 ≤ pathMat M L b i j := by
  intro L
  induction L with
  | zero =>
      intro b i j
      rw [pathMat_zero, Matrix.one_apply]
      split_ifs <;> norm_num
  | succ L ih =>
      intro b i j
      rw [pathMat_succ, Matrix.mul_apply]
      refine Finset.sum_nonneg (fun k _ => ?_)
      exact mul_nonneg (Tmat_nonneg M _ i k) (ih _ k j)

/-- `pathMat` 每行和为 `1`（行随机）。 -/
theorem pathMat_rowsum (M : Machine r) : ∀ (L : ℕ) (b : Fin L → Bool) (i : Fin r),
    (∑ j, pathMat M L b i j) = 1 := by
  intro L
  induction L with
  | zero =>
      intro b i
      rw [pathMat_zero]
      simp [Matrix.one_apply]
  | succ L ih =>
      intro b i
      rw [pathMat_succ]
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      have hstep : ∀ k : Fin r,
          (∑ j, M.Tmat (b (Fin.natAdd L 0)) i k * pathMat M L (fun i => b (Fin.castAdd 1 i)) k j)
            = M.Tmat (b (Fin.natAdd L 0)) i k := by
        intro k
        rw [← Finset.mul_sum, ih]
        ring
      rw [Finset.sum_congr rfl (fun k _ => hstep k)]
      rw [Finset.sum_congr rfl (fun k _ => Machine.Tmat_unfold M (b (Fin.natAdd L 0)) i k)]
      rw [Finset.sum_ite_eq]
      simp

/-- `f_{L,j}(b) ≥ 0`。 -/
theorem pvec_nonneg (M : Machine r) (π : Fin r → ℚ) (hstat : M.IsStationary π)
    (L : ℕ) (b : Fin L → Bool) (j : Fin r) : 0 ≤ pvec M π L b j := by
  rw [pvec, Matrix.vecMul_apply_eq_sum]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hstat.1 i) (pathMat_nonneg M L b i j))

/-- `∑_j f_{L,j}(b) = 1`。 -/
theorem pvec_sum_one (M : Machine r) (π : Fin r → ℚ) (hstat : M.IsStationary π)
    (L : ℕ) (b : Fin L → Bool) : (∑ j, pvec M π L b j) = 1 := by
  have h1 : ∀ j : Fin r, pvec M π L b j = ∑ i, π i * pathMat M L b i j := by
    intro j
    rw [pvec, Matrix.vecMul_apply_eq_sum]
  rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_comm]
  have h2 : ∀ i : Fin r, (∑ j, π i * pathMat M L b i j) = π i := by
    intro i
    rw [← Finset.mul_sum, pathMat_rowsum]
    ring
  rw [Finset.sum_congr rfl (fun i _ => h2 i)]
  exact hstat.2.1

/-- `f_{L,j}(b) ≤ 1`。 -/
theorem pvec_le_one (M : Machine r) (π : Fin r → ℚ) (hstat : M.IsStationary π)
    (L : ℕ) (b : Fin L → Bool) (j : Fin r) : pvec M π L b j ≤ 1 := by
  have h1 := pvec_sum_one M π hstat L b
  have h2 : pvec M π L b j ≤ ∑ i, pvec M π L b i :=
    Finset.single_le_sum (fun i _ => pvec_nonneg M π hstat L b i) (Finset.mem_univ j)
  linarith

/-- `U_L ≥ 0`（`f(1−f) ≥ 0` 逐点）。 -/
theorem barU_nonneg (M : Machine r) (π : Fin r → ℚ) (hstat : M.IsStationary π)
    (hpos : ∀ j, 0 < π j) (L : ℕ) : 0 ≤ barU M π L := by
  unfold barU
  refine Finset.sum_nonneg (fun j _ => ?_)
  refine div_nonneg ?_ (le_of_lt (hpos j))
  unfold bitExpect
  refine mul_nonneg (pow_nonneg (by norm_num) L) ?_
  refine Finset.sum_nonneg (fun b _ => ?_)
  exact mul_nonneg (pvec_nonneg M π hstat L b j)
    (by linarith [pvec_le_one M π hstat L b j])

/-- `M_s^{(L)} ≤ r`（有限预算 + `U_L ≥ 0`）。 -/
theorem barMs_le_r (M : Machine r) (π : Fin r → ℚ) (hstat : M.IsStationary π)
    (hpos : ∀ j, 0 < π j) (L s : ℕ) : barMs M π L s ≤ (r : ℚ) := by
  by_cases hs : s ≤ L
  · have hmem : s ∈ Finset.range (L + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hs)
    have h1 : barMs M π L s ≤ ∑ t ∈ Finset.range (L + 1), barMs M π L t :=
      Finset.single_le_sum (fun t _ => barMs_nonneg M π hpos L t) hmem
    have h2 : (∑ t ∈ Finset.range (L + 1), barMs M π L t) = (r : ℚ) - barU M π L := by
      have hb := budget_finite M π hstat (fun j => ne_of_gt (hpos j)) L
      linarith
    have h3 : 0 ≤ barU M π L := barU_nonneg M π hstat hpos L
    linarith
  · push_neg at hs
    rw [barMs_eq_zero_of_lt M π hs]
    exact_mod_cast Nat.zero_le r

/-! ## 第 4 步：ℝ 层极限与主定理 -/

/-- `M_s^∞ := ⨆_L M_s^{(L)}`（ℝ 上确界）。 -/
noncomputable def MsLim (M : Machine r) (π : Fin r → ℚ) (s : ℕ) : ℝ :=
  ⨆ L : ℕ, (barMs M π L s : ℝ)

/-- `U^∞ := ⨅_L U_L`（ℝ 下确界）。 -/
noncomputable def ULim (M : Machine r) (π : Fin r → ℚ) : ℝ :=
  ⨅ L : ℕ, (barU M π L : ℝ)

/-- `barMs · s` 有上界 `r`。 -/
theorem bddAbove_barMs (M : Machine r) (π : Fin r → ℚ) (hstat : M.IsStationary π)
    (hpos : ∀ j, 0 < π j) (s : ℕ) :
    BddAbove (Set.range (fun L : ℕ => (barMs M π L s : ℝ))) := by
  refine ⟨(r : ℝ), ?_⟩
  rintro _ ⟨L, rfl⟩
  show (barMs M π L s : ℝ) ≤ (r : ℝ)
  exact_mod_cast barMs_le_r M π hstat hpos L s

/-- `barMs · s` 关于 `L` 单调。 -/
theorem monotone_barMs (M : Machine r) (π : Fin r → ℚ) (hstat : M.IsStationary π)
    (hpos : ∀ j, 0 < π j) (s : ℕ) : Monotone (fun L : ℕ => (barMs M π L s : ℝ)) := by
  refine monotone_nat_of_le_succ (fun L => ?_)
  show (barMs M π L s : ℝ) ≤ (barMs M π (L + 1) s : ℝ)
  exact_mod_cast barMs_mono M π hstat hpos L s

/-- `barMs · s` 收敛到 `MsLim s`。 -/
theorem tendsto_barMs (M : Machine r) (π : Fin r → ℚ) (hstat : M.IsStationary π)
    (hpos : ∀ j, 0 < π j) (s : ℕ) :
    Filter.Tendsto (fun L : ℕ => (barMs M π L s : ℝ)) Filter.atTop (nhds (MsLim M π s)) := by
  have h := tendsto_atTop_ciSup (monotone_barMs M π hstat hpos s) (bddAbove_barMs M π hstat hpos s)
  simpa only [MsLim] using h

/-- 固定 `N`，前 `N` 项部分和收敛到前 `N` 项 `MsLim` 之和（无 `Tendsto.sum`，手写归纳）。 -/
theorem tendsto_partial (M : Machine r) (π : Fin r → ℚ) (hstat : M.IsStationary π)
    (hpos : ∀ j, 0 < π j) (N : ℕ) :
    Filter.Tendsto (fun L : ℕ => ∑ s ∈ Finset.range N, (barMs M π L s : ℝ))
      Filter.atTop (nhds (∑ s ∈ Finset.range N, MsLim M π s)) := by
  induction N with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact tendsto_const_nhds
  | succ N ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (tendsto_barMs M π hstat hpos N)

/-- `U_L ≥ 0`（ℝ 版）。 -/
theorem barU_nonneg_real (M : Machine r) (π : Fin r → ℚ) (hstat : M.IsStationary π)
    (hpos : ∀ j, 0 < π j) (L : ℕ) : (0 : ℝ) ≤ (barU M π L : ℝ) := by
  exact_mod_cast barU_nonneg M π hstat hpos L

/-- **主定理（全阶预算恒等式，`ℝ` 层）**：
`⨆_N ∑_{s<N} M_s^∞ + U^∞ = r`，其中 `M_s^∞ = ⨆_L M_s^{(L)}`、`U^∞ = ⨅_L U_L`。 -/
theorem allOrder_budget (M : Machine r) (π : Fin r → ℚ) (hstat : M.IsStationary π)
    (hpos : ∀ j, 0 < π j) :
    (⨆ N : ℕ, ∑ s ∈ Finset.range N, MsLim M π s) + ULim M π = (r : ℝ) := by
  have hbddU : BddBelow (Set.range (fun L : ℕ => (barU M π L : ℝ))) :=
    ⟨0, by rintro _ ⟨L, rfl⟩; exact barU_nonneg_real M π hstat hpos L⟩
  -- 有限预算的 ℝ 版本
  have hbudget : ∀ L : ℕ, (∑ s ∈ Finset.range (L + 1), (barMs M π L s : ℝ))
      = (r : ℝ) - (barU M π L : ℝ) := by
    intro L
    have hb := budget_finite M π hstat (fun j => ne_of_gt (hpos j)) L
    have hb2 : (∑ s ∈ Finset.range (L + 1), barMs M π L s) = (r : ℚ) - barU M π L := by linarith
    have h := congrArg (fun x : ℚ => (x : ℝ)) hb2
    push_cast at h
    linarith
  -- 每个部分和有上界 r − U^∞
  have hpart_le : ∀ N : ℕ, (∑ s ∈ Finset.range N, MsLim M π s) ≤ (r : ℝ) - ULim M π := by
    intro N
    refine le_of_tendsto (tendsto_partial M π hstat hpos N) ?_
    filter_upwards [Filter.eventually_ge_atTop N] with L hLN
    have h1 : (∑ s ∈ Finset.range N, (barMs M π L s : ℝ))
        ≤ ∑ s ∈ Finset.range (L + 1), (barMs M π L s : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro x hx
        rw [Finset.mem_range] at hx ⊢
        omega
      · intro i _ _
        exact_mod_cast barMs_nonneg M π hpos L i
    have h3 : (r : ℝ) - (barU M π L : ℝ) ≤ (r : ℝ) - ULim M π := by
      have hle : ULim M π ≤ (barU M π L : ℝ) := by
        rw [ULim]
        exact ciInf_le hbddU L
      linarith
    linarith [hbudget L]
  have hA_ub : (⨆ N : ℕ, ∑ s ∈ Finset.range N, MsLim M π s) ≤ (r : ℝ) - ULim M π :=
    ciSup_le hpart_le
  have hbddA : BddAbove (Set.range (fun N : ℕ => ∑ s ∈ Finset.range N, MsLim M π s)) :=
    ⟨_, by rintro _ ⟨N, rfl⟩; exact hpart_le N⟩
  -- 反向：每个 `r − U_L` 都被部分和的上确界控制
  have hL : ∀ L : ℕ, (r : ℝ) - (barU M π L : ℝ)
      ≤ (⨆ N : ℕ, ∑ s ∈ Finset.range N, MsLim M π s) := by
    intro L
    rw [← hbudget L]
    refine le_trans ?_ (le_ciSup hbddA (L + 1))
    refine Finset.sum_le_sum (fun s _ => ?_)
    exact le_ciSup (bddAbove_barMs M π hstat hpos s) L
  have hA_lb : (r : ℝ) - ULim M π ≤ (⨆ N : ℕ, ∑ s ∈ Finset.range N, MsLim M π s) := by
    have h : (r : ℝ) - (⨆ N : ℕ, ∑ s ∈ Finset.range N, MsLim M π s) ≤ ULim M π := by
      rw [ULim]
      refine le_ciInf (fun L => ?_)
      linarith [hL L]
    linarith
  have hA_eq : (⨆ N : ℕ, ∑ s ∈ Finset.range N, MsLim M π s) = (r : ℝ) - ULim M π :=
    le_antisymm hA_ub hA_lb
  linarith [hA_eq]

/-! ## 第 5 步（R21 收尾）：空集项 `M_0 = 1` 与「去掉 `s = 0`」的人话形式 -/

/-- **空集项的有限平均恒为 `1`**：`M_0^{(L)} = 1`（唯一 `0` 元子集是 `∅`，`a_∅ = π`，
故 `∑_j π_j²/π_j = ∑_j π_j = 1`）。 -/
theorem barMs_zero (M : Machine r) (π : Fin r → ℚ) (hstat : M.IsStationary π)
    (hpos : ∀ j, 0 < π j) (L : ℕ) : barMs M π L 0 = 1 := by
  have hcoef : ∀ j : Fin r, walshCoef M π L (∅ : Finset (Fin L)) j = π j := by
    intro j
    have h1 : walshCoef M π L (∅ : Finset (Fin L)) j
        = bitExpect L (fun b => pvec M π L b j) := by
      unfold walshCoef
      exact bitExpect_congr L (fun b => by simp [bitChi])
    rw [h1]
    exact bitExpect_pvec M π hstat L j
  unfold barMs
  rw [Finset.sum_eq_single (∅ : Finset (Fin L))]
  · rw [Finset.card_empty, if_pos rfl]
    calc ∑ j, (walshCoef M π L (∅ : Finset (Fin L)) j) ^ 2 / π j
        = ∑ j, (π j) ^ 2 / π j := Finset.sum_congr rfl (fun j _ => by rw [hcoef j])
      _ = ∑ j, π j := Finset.sum_congr rfl (fun j _ => by
            rw [pow_two, mul_div_cancel_left₀ (π j) (ne_of_gt (hpos j))])
      _ = 1 := hstat.2.1
  · intro B _ hne
    have hc : B.card ≠ 0 := fun h0 => hne (Finset.card_eq_zero.mp h0)
    rw [if_neg hc]
  · intro hmem
    exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset _)) hmem

/-- **`MsLim 0 = 1`**：`M_0^∞ = ⨆_L M_0^{(L)} = ⨆_L 1 = 1`（`barMs_zero` + `ciSup_const`）。 -/
theorem MsLim_zero (M : Machine r) (π : Fin r → ℚ) (hstat : M.IsStationary π)
    (hpos : ∀ j, 0 < π j) : MsLim M π 0 = 1 := by
  have h : ∀ L : ℕ, (barMs M π L 0 : ℝ) = 1 := by
    intro L
    rw [barMs_zero M π hstat hpos L]
    norm_num
  simp only [MsLim, h]
  exact ciSup_const

/-- 部分和的上界 `∑_{s<N} M_s^∞ ≤ r − U^∞`（`allOrder_budget` 证明里的中间结论，单独提出复用）。 -/
theorem partial_sum_le (M : Machine r) (π : Fin r → ℚ) (hstat : M.IsStationary π)
    (hpos : ∀ j, 0 < π j) (N : ℕ) :
    (∑ s ∈ Finset.range N, MsLim M π s) ≤ (r : ℝ) - ULim M π := by
  have hbddU : BddBelow (Set.range (fun L : ℕ => (barU M π L : ℝ))) :=
    ⟨0, by rintro _ ⟨L, rfl⟩; exact barU_nonneg_real M π hstat hpos L⟩
  refine le_of_tendsto (tendsto_partial M π hstat hpos N) ?_
  filter_upwards [Filter.eventually_ge_atTop N] with L hLN
  have hbudget : (∑ s ∈ Finset.range (L + 1), (barMs M π L s : ℝ))
      = (r : ℝ) - (barU M π L : ℝ) := by
    have hb := budget_finite M π hstat (fun j => ne_of_gt (hpos j)) L
    have hb2 : (∑ s ∈ Finset.range (L + 1), barMs M π L s) = (r : ℚ) - barU M π L := by
      linarith
    have h := congrArg (fun x : ℚ => (x : ℝ)) hb2
    push_cast at h
    linarith
  have h1 : (∑ s ∈ Finset.range N, (barMs M π L s : ℝ))
      ≤ ∑ s ∈ Finset.range (L + 1), (barMs M π L s : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro x hx
      rw [Finset.mem_range] at hx ⊢
      omega
    · intro i _ _
      exact_mod_cast barMs_nonneg M π hpos L i
  have h3 : (r : ℝ) - (barU M π L : ℝ) ≤ (r : ℝ) - ULim M π := by
    have hle : ULim M π ≤ (barU M π L : ℝ) := by
      rw [ULim]
      exact ciInf_le hbddU L
    linarith
  linarith [hbudget]

/-- **人话推论（去掉 `s = 0` 项）**：`(⨆_N ∑_{s<N} M_{s+1}^∞) + U^∞ = r − 1`。
证明用平移恒等式 `∑_{s<N} M_{s+1}^∞ = ∑_{s<N+1} M_s^∞ − M_0^∞`、`MsLim_zero`，
再对 `⨆` 双向夹逼（不依赖 `⨆` 的平移引理）。 -/
theorem allOrder_budget_succ (M : Machine r) (π : Fin r → ℚ) (hstat : M.IsStationary π)
    (hpos : ∀ j, 0 < π j) :
    (⨆ N : ℕ, ∑ s ∈ Finset.range N, MsLim M π (s + 1)) + ULim M π = (r : ℝ) - 1 := by
  have h0 : MsLim M π 0 = 1 := MsLim_zero M π hstat hpos
  have hshift : ∀ N : ℕ, (∑ s ∈ Finset.range N, MsLim M π (s + 1))
      = (∑ s ∈ Finset.range (N + 1), MsLim M π s) - 1 := by
    intro N
    have h := Finset.sum_range_succ' (fun k => MsLim M π k) N
    linarith
  have hbddA : BddAbove (Set.range (fun N : ℕ => ∑ s ∈ Finset.range N, MsLim M π s)) :=
    ⟨(r : ℝ) - ULim M π, by rintro _ ⟨N, rfl⟩; exact partial_sum_le M π hstat hpos N⟩
  have hS : (⨆ N : ℕ, ∑ s ∈ Finset.range N, MsLim M π s) = (r : ℝ) - ULim M π := by
    have h := allOrder_budget M π hstat hpos
    linarith
  have hbddB : BddAbove (Set.range (fun N : ℕ => ∑ s ∈ Finset.range N, MsLim M π (s + 1))) := by
    refine ⟨(r : ℝ) - ULim M π - 1, ?_⟩
    rintro _ ⟨N, rfl⟩
    show (∑ s ∈ Finset.range N, MsLim M π (s + 1)) ≤ (r : ℝ) - ULim M π - 1
    rw [hshift N]
    linarith [partial_sum_le M π hstat hpos (N + 1)]
  have hle1 : (⨆ N : ℕ, ∑ s ∈ Finset.range N, MsLim M π (s + 1))
      ≤ (r : ℝ) - ULim M π - 1 := by
    refine ciSup_le (fun N => ?_)
    show (∑ s ∈ Finset.range N, MsLim M π (s + 1)) ≤ (r : ℝ) - ULim M π - 1
    rw [hshift N]
    linarith [partial_sum_le M π hstat hpos (N + 1)]
  have hsup_nonneg : (0 : ℝ) ≤ ⨆ N : ℕ, ∑ s ∈ Finset.range N, MsLim M π (s + 1) := by
    have h1 := le_ciSup hbddB 0
    simpa using h1
  have hle2 : (r : ℝ) - ULim M π - 1
      ≤ (⨆ N : ℕ, ∑ s ∈ Finset.range N, MsLim M π (s + 1)) := by
    have hbound : ∀ N : ℕ, (∑ s ∈ Finset.range N, MsLim M π s)
        ≤ (⨆ N : ℕ, ∑ s ∈ Finset.range N, MsLim M π (s + 1)) + 1 := by
      intro N
      cases N with
      | zero =>
          have hz : (∑ s ∈ Finset.range 0, MsLim M π s) = 0 := by simp
          rw [hz]
          linarith
      | succ M' =>
          have hB : (∑ s ∈ Finset.range M', MsLim M π (s + 1))
              ≤ ⨆ N : ℕ, ∑ s ∈ Finset.range N, MsLim M π (s + 1) := le_ciSup hbddB M'
          have hAs : (∑ s ∈ Finset.range (M' + 1), MsLim M π s)
              = (∑ s ∈ Finset.range M', MsLim M π (s + 1)) + MsLim M π 0 := by
            have h := Finset.sum_range_succ' (fun k => MsLim M π k) M'
            linarith
          rw [hAs, h0]
          linarith
    have hSle : (⨆ N : ℕ, ∑ s ∈ Finset.range N, MsLim M π s)
        ≤ (⨆ N : ℕ, ∑ s ∈ Finset.range N, MsLim M π (s + 1)) + 1 := ciSup_le hbound
    rw [hS] at hSle
    linarith
  have h_eq : (⨆ N : ℕ, ∑ s ∈ Finset.range N, MsLim M π (s + 1))
      = (r : ℝ) - ULim M π - 1 := le_antisymm hle1 hle2
  rw [h_eq]
  ring

end MathlibEnv.V6R21.Gram
