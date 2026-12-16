/-
# MathlibEnv.V6.Probe

Q0a：随机门槛的**有限模型**与精确命题。全部在 `ℚ` 上做有限求和/计数，不引入测度论。

模型固定为：分辨率 `N`（`0 < N`），第 `n` 个格心门槛是 `t_n = (2n+1)/(2N)`，`n ∈ {0,…,N-1}`；
网格点 `x = a/N` 的一位读数是 `B(x) = 1[t_n ≤ x]`。因为门槛取格心，`B(a/N) = 1[n < a]`，
没有并列（`q0bit_grid` 钉住这一步）。概率取有限均匀分布：相位数除以 `N`。

交付内容：
* `q0_shared_threshold_distance`：两边共用同一门槛时 `Pr[B(x) ≠ B(y)] = |x-y|`（格点）；
* `q0_iid_miss`：`m` 次独立重抽共用门槛的漏检率 `= (1-Δ)^m`；
* `q0_per_side_independent`：两边各抽各的门槛时错开率 `= x+y-2xy`，并给出 `x=y` 的非零值与
  `summary_oracle.py` 对账的 `x=y=0.31` 精确值 `4278/10000`；
* `q0_shifted_grid_hit`：随机平移等距尺子 `m` 把时命中次数落在相邻两个整数上、
  检出率 `= min(1, mΔ)`；对账 `m=34` 必检出与 `m=100` 恒 3 次；
* `q0_finite_diff_variance`：共享门槛下有限差分方差的精确值 `1/h-1`（`0 < h ≤ 1-x`）。

本文件只使用 `ℚ` 的线性算术与 `Finset` 计数，不使用非安全特性，也不使用占位证明。
-/
import MathlibEnv.V6.Core

set_option maxHeartbeats 2000000

namespace MathlibEnv.V6

open Finset
open scoped BigOperators

/-! ## 1. 有限门槛模型 -/

/-- 分辨率 `N` 的格心门槛：第 `n` 个门槛落在 `(2n+1)/(2N)`。 -/
def q0thr (N n : ℕ) : ℚ := (2 * (n : ℚ) + 1) / (2 * (N : ℚ))

/-- 一位随机读数 `B_U(x) = 1[x ≥ U]`（门槛为 `q0thr`）。 -/
def q0bit (N : ℕ) (x : ℚ) (n : ℕ) : Bool := decide (q0thr N n ≤ x)

/-- 网格点 `a/N` 上的读数只依赖下标比较 `n < a`（格心门槛避开并列）。 -/
theorem q0bit_grid (N a : ℕ) (hN : 0 < N) (n : ℕ) :
    q0bit N ((a : ℚ) / N) n = decide (n < a) := by
  unfold q0bit q0thr
  rw [decide_eq_decide]
  have hpos : (0 : ℚ) < 2 * (N : ℚ) := by
    have : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
    positivity
  have heq : (a : ℚ) / (N : ℚ) = (2 * (a : ℚ)) / (2 * (N : ℚ)) := by
    field_simp
  rw [heq, div_le_div_iff_of_pos_right hpos]
  constructor <;> intro h
  · have h' : 2 * n + 1 ≤ 2 * a := by exact_mod_cast h
    omega
  · have h' : 2 * n + 1 ≤ 2 * a := by omega
    exact_mod_cast h'

/-- 一位读数取 `ℚ` 值（`true ↦ 1`，`false ↦ 0`）。 -/
noncomputable def q0resp (N : ℕ) (x : ℚ) (n : ℕ) : ℚ := if (q0bit N x n) then 1 else 0

/-- 网格点上的读数展开成指示函数。 -/
theorem q0resp_grid (N a : ℕ) (hN : 0 < N) (n : ℕ) :
    q0resp N ((a : ℚ) / N) n = if n < a then 1 else 0 := by
  unfold q0resp
  rw [q0bit_grid N a hN n]
  by_cases h : n < a <;> simp [h]

/-- 共享门槛下的单向均值：`E[B_U(a/N)] = a/N`（有序读数直接读出方向）。 -/
theorem q0_resp_mean (N a : ℕ) (hN : 0 < N) (ha : a ≤ N) :
    (∑ n ∈ Finset.range N, q0resp N ((a : ℚ) / N) n) / N = (a : ℚ) / N := by
  have hcongr : ∀ n ∈ Finset.range N, q0resp N ((a : ℚ) / N) n = if n < a then 1 else 0 :=
    fun n _ => q0resp_grid N a hN n
  rw [Finset.sum_congr rfl hcongr]
  rw [← Finset.sum_filter]
  have hset : (Finset.range N).filter (fun n => n < a) = Finset.range a := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hset, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hNq : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
  field_simp

/-! ## 2. 共享门槛：错开概率等于距离 -/

/-- 共享门槛下 `N` 个相位里读数不同的次数（格点 `a/N` 与 `b/N`）。 -/
def q0sharedCount (N a b : ℕ) : ℕ :=
  ((Finset.range N).filter (fun n => decide (n < a) ≠ decide (n < b))).card

/-- 不同次数恰等于两格点下标之差的绝对值。 -/
theorem q0sharedCount_eq (N a b : ℕ) (ha : a ≤ N) (hb : b ≤ N) :
    q0sharedCount N a b = max a b - min a b := by
  unfold q0sharedCount
  have hset : (Finset.range N).filter (fun n => decide (n < a) ≠ decide (n < b))
      = Finset.Ico (min a b) (max a b) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨-, hne⟩
      by_cases h1 : n < a <;> by_cases h2 : n < b <;> simp [h1, h2] at hne ⊢ <;> omega
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, ?_⟩
      by_cases h1' : n < a <;> by_cases h2' : n < b <;> simp [h1', h2'] <;> omega
  rw [hset, Nat.card_Ico]

/-- **Q0a 主命题**：共用同一门槛时 `Pr[B_U(x) ≠ B_U(y)] = |x-y|`（有理格点模型）。 -/
theorem q0_shared_threshold_distance (N a b : ℕ) (hN : 0 < N) (ha : a ≤ N) (hb : b ≤ N) :
    (q0sharedCount N a b : ℚ) / N = |(a : ℚ) / N - (b : ℚ) / N| := by
  rw [q0sharedCount_eq N a b ha hb]
  have hNq : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
  have habs : |(a : ℚ) - (b : ℚ)| = ((max a b - min a b : ℕ) : ℚ) := by
    rcases le_total a b with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (by
        have : (a : ℚ) ≤ b := by exact_mod_cast h
        linarith)]
      push_cast [Nat.cast_sub h]
      ring
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (by
        have : (b : ℚ) ≤ a := by exact_mod_cast h
        linarith)]
      push_cast [Nat.cast_sub h]
      ring
  have hsplit : (a : ℚ) / (N : ℚ) - (b : ℚ) / (N : ℚ) = ((a : ℚ) - (b : ℚ)) / (N : ℚ) := by
    field_simp
  rw [hsplit, abs_div, habs, abs_of_pos hNq]

/-! ## 3. 独立重抽：漏检率 `(1-Δ)^m` -/

/-- `m` 次独立重抽门槛全部漏检的相位数（每次门槛在 `N` 个相位里均匀抽，
击中集合是 `[0, d)`，即 `Δ = d/N`）。 -/
def q0iidMissCount (N d m : ℕ) : ℕ :=
  (Fintype.piFinset (fun _ : Fin m => (Finset.range N).filter (fun n => d ≤ n))).card

/-- 独立重抽的漏检次数 `= (N-d)^m`。 -/
theorem q0iidMissCount_eq (N d m : ℕ) (_hd : d ≤ N) :
    q0iidMissCount N d m = (N - d) ^ m := by
  unfold q0iidMissCount
  rw [Fintype.card_piFinset]
  have hconst : ∀ i : Fin m, ((Finset.range N).filter (fun n => d ≤ n)).card = N - d := by
    intro i
    have hset : (Finset.range N).filter (fun n => d ≤ n) = Finset.Ico d N := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hset, Nat.card_Ico]
  rw [Finset.prod_congr rfl (fun i _ => hconst i)]
  simp [Finset.prod_const, Fintype.card_fin]

/-- **Q0a 独立重抽**：`m` 次独立重抽共用门槛的漏检率 `= (1-Δ)^m`。 -/
theorem q0_iid_miss (N d m : ℕ) (hN : 0 < N) (hd : d ≤ N) :
    (q0iidMissCount N d m : ℚ) / (N : ℚ) ^ m = (1 - (d : ℚ) / N) ^ m := by
  rw [q0iidMissCount_eq N d m hd]
  have hNq : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
  have hbase : (1 : ℚ) - (d : ℚ) / (N : ℚ) = ((N : ℚ) - (d : ℚ)) / (N : ℚ) := by
    field_simp
  rw [hbase, div_pow, Nat.cast_pow, Nat.cast_sub hd]

/-! ## 4. 两边各抽各的门槛：错开率 `x+y-2xy` -/

theorem q0_range_filter_lt (N a : ℕ) (_ha : a ≤ N) :
    (Finset.range N).filter (fun n => n < a) = Finset.range a := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem q0_range_filter_not_lt (N a : ℕ) (_ha : a ≤ N) :
    (Finset.range N).filter (fun n => ¬ n < a) = Finset.Ico a N := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

/-- 两边各抽各的门槛时的错开次数（两个独立相位 `p, q`）。 -/
def q0indepMismatchCount (N a b : ℕ) : ℕ :=
  ((Finset.range N ×ˢ Finset.range N).filter
    (fun p : ℕ × ℕ => decide (p.1 < a) ≠ decide (p.2 < b))).card

/-- 两边独立的错开次数 `= a(N-b) + (N-a)b`。 -/
theorem q0indepMismatchCount_eq (N a b : ℕ) (ha : a ≤ N) (hb : b ≤ N) :
    q0indepMismatchCount N a b = a * (N - b) + (N - a) * b := by
  unfold q0indepMismatchCount
  have hiff : ∀ p : ℕ × ℕ,
      (decide (p.1 < a) ≠ decide (p.2 < b)) ↔
        ((p.1 < a ∧ ¬ p.2 < b) ∨ (¬ p.1 < a ∧ p.2 < b)) := by
    intro p
    by_cases h1 : p.1 < a <;> by_cases h2 : p.2 < b <;> simp [h1, h2]
  rw [Finset.filter_congr (fun p _ => hiff p)]
  rw [Finset.filter_or]
  have e1 : (Finset.range N ×ˢ Finset.range N).filter
        (fun p : ℕ × ℕ => p.1 < a ∧ ¬ p.2 < b)
      = Finset.range a ×ˢ Finset.Ico b N := by
    rw [Finset.filter_product (fun n => n < a) (fun n => ¬ n < b),
      q0_range_filter_lt N a ha, q0_range_filter_not_lt N b hb]
  have e2 : (Finset.range N ×ˢ Finset.range N).filter
        (fun p : ℕ × ℕ => ¬ p.1 < a ∧ p.2 < b)
      = Finset.Ico a N ×ˢ Finset.range b := by
    rw [Finset.filter_product (fun n => ¬ n < a) (fun n => n < b),
      q0_range_filter_not_lt N a ha, q0_range_filter_lt N b hb]
  rw [e1, e2]
  have hdisj : Disjoint (Finset.range a ×ˢ Finset.Ico b N) (Finset.Ico a N ×ˢ Finset.range b) := by
    rw [Finset.disjoint_left]
    rintro p hp hq
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hp hq
    omega
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
    Finset.card_range, Finset.card_range, Nat.card_Ico, Nat.card_Ico]

/-- **Q0a 两边独立**：两边各抽各的门槛时错开率 `= x+y-2xy`。 -/
theorem q0_per_side_independent (N a b : ℕ) (hN : 0 < N) (ha : a ≤ N) (hb : b ≤ N) :
    (q0indepMismatchCount N a b : ℚ) / (N : ℚ) ^ 2
      = (a : ℚ) / N + (b : ℚ) / N - 2 * ((a : ℚ) / N) * ((b : ℚ) / N) := by
  rw [q0indepMismatchCount_eq N a b ha hb]
  have hNq : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
  have hb' : ((N - b : ℕ) : ℚ) = (N : ℚ) - (b : ℚ) := Nat.cast_sub hb
  have ha' : ((N - a : ℕ) : ℚ) = (N : ℚ) - (a : ℚ) := Nat.cast_sub ha
  push_cast
  rw [hb', ha']
  field_simp
  ring

/-- 两边取同一原值时错开率 `= 2x(1-x)`（非零，`x=1/2` 时为 `1/2`）。 -/
theorem q0_per_side_independent_self (N a : ℕ) (hN : 0 < N) (ha : a ≤ N) :
    (q0indepMismatchCount N a a : ℚ) / (N : ℚ) ^ 2
      = 2 * ((a : ℚ) / N) * (1 - (a : ℚ) / N) := by
  rw [q0_per_side_independent N a a hN ha ha]
  ring

/-- 与 `summary_oracle.py` 对账：`x=y=0.31` 时错开率恰为 `4278/10000`。 -/
theorem q0_per_side_self_oracle :
    (q0indepMismatchCount 100 31 31 : ℚ) / (100 : ℚ) ^ 2 = 4278 / 10000 := by
  rw [q0indepMismatchCount_eq 100 31 31 (by norm_num) (by norm_num)]
  norm_num

/-- `x=y=1/2` 时两边独立的错开率为 `1/2`（同一个原值也会被读成不同）。 -/
theorem q0_per_side_self_half :
    (q0indepMismatchCount 100 50 50 : ℚ) / (100 : ℚ) ^ 2 = 1 / 2 := by
  rw [q0indepMismatchCount_eq 100 50 50 (by norm_num) (by norm_num)]
  norm_num

/-! ## 5. 随机平移等距尺子 -/

/-- 随机平移等距尺子：`m` 把尺子、分辨率 `N` 的相位 `p`、间隔长度 `d/N` 内命中的尺数。
门槛 `t_{i,p} = (i + (p+1)/N)/m`，`i ∈ {0,…,m-1}`，命中条件是 `(i+(p+1)/N)/m ≤ d/N`，
即 `N*i + (p+1) ≤ m*d`。 -/
def q0gridCount (m N d p : ℕ) : ℕ :=
  ((Finset.range m).filter (fun i => N * i + (p + 1) ≤ m * d)).card

/-- 至少命中一次的相位数（`p ∈ {0,…,N-1}` 均匀）。 -/
def q0gridHitCount (m N d : ℕ) : ℕ :=
  ((Finset.range N).filter (fun p => 0 < q0gridCount m N d p)).card

/-- **Q0a 平移尺（次数）**：每个相位的命中次数只能是 `⌊mΔ⌋` 或 `⌊mΔ⌋+1`；当 `mΔ` 非整数时
这两者就是 `{⌊mΔ⌋, ⌈mΔ⌉}`。这里以 `(m*d)/N`（非负有理数的下取整）与 `+1` 陈述。 -/
theorem q0_shifted_grid_two_values (m N d : ℕ) (hN : 0 < N) (hd : d ≤ N) (p : ℕ) (_hp : p < N) :
    q0gridCount m N d p = (m * d) / N ∨ q0gridCount m N d p = (m * d) / N + 1 := by
  set q := (m * d) / N with hqdef
  set r := (m * d) % N with hrdef
  have hmod : m * d = q * N + r := by
    have h := Nat.div_add_mod (m * d) N
    rw [hqdef, hrdef]
    rw [Nat.mul_comm] at h
    exact h.symm
  have hr : r < N := Nat.mod_lt _ hN
  have hq_le : q ≤ m := by
    have h1 : q * N ≤ m * N := by
      calc q * N ≤ q * N + r := Nat.le_add_right _ _
        _ = m * d := hmod.symm
        _ ≤ m * N := Nat.mul_le_mul_left m hd
    exact le_of_mul_le_mul_right h1 hN
  have hlower : q ≤ q0gridCount m N d p := by
    unfold q0gridCount
    calc q = (Finset.range q).card := (Finset.card_range q).symm
      _ ≤ ((Finset.range m).filter (fun i => N * i + (p + 1) ≤ m * d)).card := by
        apply Finset.card_le_card
        intro i hi
        rw [Finset.mem_range] at hi
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        have hiq : i + 1 ≤ q := by omega
        have hmul : N * i + N ≤ N * q := by
          calc N * i + N = N * (i + 1) := by ring
            _ ≤ N * q := Nat.mul_le_mul_left N hiq
        have hpN : p + 1 ≤ N := by omega
        have hqmd : N * q ≤ m * d := by
          calc N * q ≤ q * N := by rw [Nat.mul_comm]
            _ ≤ q * N + r := Nat.le_add_right _ _
            _ = m * d := hmod.symm
        calc N * i + (p + 1) ≤ N * i + N := Nat.add_le_add_left hpN _
          _ ≤ N * q := hmul
          _ ≤ m * d := hqmd
  have hupper : q0gridCount m N d p ≤ q + 1 := by
    unfold q0gridCount
    calc ((Finset.range m).filter (fun i => N * i + (p + 1) ≤ m * d)).card
        ≤ (Finset.range (q + 1)).card := by
          apply Finset.card_le_card
          intro i hi
          rw [Finset.mem_filter, Finset.mem_range] at hi
          rw [Finset.mem_range]
          have hlt : N * i < N * (q + 1) := by
            calc N * i ≤ N * i + (p + 1) := Nat.le_add_right _ _
              _ ≤ m * d := hi.2
              _ = q * N + r := hmod
              _ < q * N + N := by omega
              _ = N * (q + 1) := by ring
          exact Nat.lt_of_mul_lt_mul_left hlt
      _ = q + 1 := Finset.card_range (q + 1)
  omega

/-- 命中一次的相位刻画：`0 < 命中次数 ↔ p+1 ≤ m*d`。 -/
theorem q0grid_hit_char (m N d : ℕ) (hm : 0 < m) (p : ℕ) (_hp : p < N) :
    0 < q0gridCount m N d p ↔ p + 1 ≤ m * d := by
  constructor
  · intro hpos
    unfold q0gridCount at hpos
    rw [Finset.card_pos] at hpos
    obtain ⟨i, hi⟩ := hpos
    rw [Finset.mem_filter] at hi
    omega
  · intro hle
    unfold q0gridCount
    rw [Finset.card_pos]
    refine ⟨0, ?_⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨hm, ?_⟩
    simpa using hle

/-- **Q0a 平移尺（检出率）**：检出相位数 `= min(m*d, N)`，检出率 `= min(1, mΔ)`。 -/
theorem q0_shifted_grid_hit (m N d : ℕ) (hm : 0 < m) (hN : 0 < N) (_hd : d ≤ N) :
    q0gridHitCount m N d = min (m * d) N ∧
      (q0gridHitCount m N d : ℚ) / N = min 1 ((m : ℚ) * (d : ℚ) / N) := by
  have hset : (Finset.range N).filter (fun p => 0 < q0gridCount m N d p)
      = Finset.range (min (m * d) N) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro h
      rcases h with ⟨hp, hpos⟩
      have := (q0grid_hit_char m N d hm p hp).mp hpos
      omega
    · intro hp
      refine ⟨by omega, ?_⟩
      exact (q0grid_hit_char m N d hm p (by omega)).mpr (by omega)
  constructor
  · rw [q0gridHitCount, hset, Finset.card_range]
  · rw [q0gridHitCount, hset, Finset.card_range]
    have hNq : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
    rcases le_total (m * d) N with h | h
    · rw [min_eq_left h]
      push_cast
      rw [min_eq_right (by rw [div_le_one hNq]; exact_mod_cast h)]
    · rw [min_eq_right h]
      rw [min_eq_left (by
        rw [le_div_iff₀ hNq, one_mul]
        exact_mod_cast h)]
      field_simp

/-- 与 `summary_oracle.py` 对账：`m=34`、`Δ=3/100`、100 个相位时必检出（命中数 100）。 -/
theorem q0_shifted_grid_oracle_34 :
    q0gridHitCount 34 100 3 = 100 := by
  have h := (q0_shifted_grid_hit 34 100 3 (by norm_num) (by norm_num) (by norm_num)).1
  norm_num at h ⊢
  exact h

/-- 与 `summary_oracle.py` 对账：`m=100`、`Δ=3/100` 时每个相位的命中次数恒为 3。 -/
theorem q0_shifted_grid_oracle_100 : ∀ p : Fin 100, q0gridCount 100 100 3 p.val = 3 := by
  decide

/-! ## 6. 共享门槛下有限差分的方差 -/

/-- 共享门槛下有限差分 `[B_U(x+h)-B_U(x)]/h`，其中 `x = a/N`、`h = s/N`。 -/
noncomputable def q0diff (N a s n : ℕ) : ℚ :=
  (q0resp N (((a + s : ℕ) : ℚ) / N) n - q0resp N ((a : ℚ) / N) n) / ((s : ℚ) / N)

/-- 有限差分逐点取值：只有门槛落在 `(x, x+h]` 时才取 `1/h`。 -/
theorem q0diff_val (N a s n : ℕ) (hN : 0 < N) :
    q0diff N a s n = if a ≤ n ∧ n < a + s then 1 / ((s : ℚ) / N) else 0 := by
  unfold q0diff
  rw [q0resp_grid N (a + s) hN n, q0resp_grid N a hN n]
  by_cases h1 : n < a
  · by_cases h2 : n < a + s
    · have hcon : ¬ (a ≤ n ∧ n < a + s) := by omega
      simp [h1, h2]
    · omega
  · by_cases h2 : n < a + s
    · have hle : a ≤ n := by omega
      have hcon : a ≤ n ∧ n < a + s := ⟨hle, h2⟩
      simp [h1, h2]
    · have hcon : ¬ (a ≤ n ∧ n < a + s) := by omega
      simp [h1, h2]

theorem q0diff_sq_val (N a s n : ℕ) (hN : 0 < N) :
    (q0diff N a s n) ^ 2 =
      if a ≤ n ∧ n < a + s then (1 / ((s : ℚ) / N)) ^ 2 else 0 := by
  rw [q0diff_val N a s n hN]
  by_cases h : a ≤ n ∧ n < a + s <;> simp [h]

theorem q0diff_filter_set (N a s : ℕ) (ha : a + s ≤ N) :
    (Finset.range N).filter (fun n => a ≤ n ∧ n < a + s) = Finset.Ico a (a + s) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

theorem q0diff_sum (N a s : ℕ) (hN : 0 < N) (hs : 0 < s) (ha : a + s ≤ N) :
    (∑ n ∈ Finset.range N, q0diff N a s n) = (s : ℚ) * (1 / ((s : ℚ) / N)) := by
  have hcongr : ∀ n ∈ Finset.range N,
      q0diff N a s n = if a ≤ n ∧ n < a + s then 1 / ((s : ℚ) / N) else 0 :=
    fun n _ => q0diff_val N a s n hN
  rw [Finset.sum_congr rfl hcongr]
  rw [← Finset.sum_filter]
  rw [q0diff_filter_set N a s ha, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hsub : a + s - a = s := by omega
  rw [hsub]

theorem q0diff_sq_sum (N a s : ℕ) (hN : 0 < N) (hs : 0 < s) (ha : a + s ≤ N) :
    (∑ n ∈ Finset.range N, (q0diff N a s n) ^ 2)
      = (s : ℚ) * (1 / ((s : ℚ) / N)) ^ 2 := by
  have hcongr : ∀ n ∈ Finset.range N,
      (q0diff N a s n) ^ 2 =
        if a ≤ n ∧ n < a + s then (1 / ((s : ℚ) / N)) ^ 2 else 0 :=
    fun n _ => q0diff_sq_val N a s n hN
  rw [Finset.sum_congr rfl hcongr]
  rw [← Finset.sum_filter]
  rw [q0diff_filter_set N a s ha, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hsub : a + s - a = s := by omega
  rw [hsub]

/-- **Q0a 有限差分方差**：共享门槛下 `Var[[B_U(x+h)-B_U(x)]/h] = 1/h - 1`
（`0 < h ≤ 1-x`，模型里 `h = s/N`、`x = a/N`、`a+s ≤ N`）。 -/
theorem q0_finite_diff_variance (N a s : ℕ) (hN : 0 < N) (hs : 0 < s) (ha : a + s ≤ N) :
    (∑ n ∈ Finset.range N, (q0diff N a s n) ^ 2) / N
        - ((∑ n ∈ Finset.range N, q0diff N a s n) / N) ^ 2
      = 1 / ((s : ℚ) / N) - 1 := by
  rw [q0diff_sq_sum N a s hN hs ha, q0diff_sum N a s hN hs ha]
  have hNq : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
  have hsq : (0 : ℚ) < (s : ℚ) := by exact_mod_cast hs
  have hh : (s : ℚ) / (N : ℚ) ≠ 0 := by positivity
  field_simp


/-! ## 7. 命中次数的取整刻画（`⌊mΔ⌋ / ⌈mΔ⌉`） -/

/-- 非负有理数 `a/N` 的下取整等于自然数除法 `a / N`。 -/
theorem q0_floor_div (a N : ℕ) (hN : 0 < N) :
    ((a / N : ℕ) : ℚ) = ⌊(a : ℚ) / N⌋₊ := by
  have hNq : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
  have hfloor : ⌊(a : ℚ) / N⌋₊ = a / N :=
    (Nat.floor_eq_iff (show (0 : ℚ) ≤ (a : ℚ) / N by positivity)).mpr ⟨?_, ?_⟩
  · rw [hfloor]
  · rw [le_div_iff₀ hNq]
    exact_mod_cast Nat.div_mul_le_self a N
  · rw [div_lt_iff₀ hNq]
    have hmod := Nat.div_add_mod a N
    have hmodq : (N : ℚ) * ((a / N : ℕ) : ℚ) + ((a % N : ℕ) : ℚ) = (a : ℚ) := by
      exact_mod_cast hmod
    have hlt : ((a % N : ℕ) : ℚ) < (N : ℚ) := by exact_mod_cast Nat.mod_lt a hN
    calc (a : ℚ) = (N : ℚ) * ((a / N : ℕ) : ℚ) + ((a % N : ℕ) : ℚ) := hmodq.symm
      _ < (N : ℚ) * ((a / N : ℕ) : ℚ) + (N : ℚ) := by linarith
      _ = (((a / N : ℕ) : ℚ) + 1) * (N : ℚ) := by ring

/-- 整除分解：`a/N = ⌊a/N⌋ + (a mod N)/N`。 -/
theorem q0_div_decomp (a N : ℕ) (hN : 0 < N) :
    (a : ℚ) / N = ((a / N : ℕ) : ℚ) + ((a % N : ℕ) : ℚ) / N := by
  have hNq : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
  have hmod := Nat.div_add_mod a N
  have hmodq : (N : ℚ) * ((a / N : ℕ) : ℚ) + ((a % N : ℕ) : ℚ) = (a : ℚ) := by
    exact_mod_cast hmod
  field_simp
  linarith

/-- 非整数时上取整 = 下取整 + 1。 -/
theorem q0_ceil_div_ne (a N : ℕ) (hN : 0 < N) (hr : a % N ≠ 0) :
    ⌈(a : ℚ) / N⌉₊ = a / N + 1 := by
  have hNq : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
  have hrpos : (0 : ℚ) < ((a % N : ℕ) : ℚ) := by
    have : 0 < a % N := Nat.pos_of_ne_zero hr
    exact_mod_cast this
  have hlt : ((a % N : ℕ) : ℚ) < (N : ℚ) := by exact_mod_cast Nat.mod_lt a hN
  have hx := q0_div_decomp a N hN
  refine (Nat.ceil_eq_iff (by exact Nat.succ_ne_zero _)).mpr ⟨?_, ?_⟩
  · rw [Nat.add_sub_cancel, hx]
    have hpos : (0 : ℚ) < ((a % N : ℕ) : ℚ) / (N : ℚ) := by positivity
    linarith
  · rw [hx]
    push_cast
    have hle : ((a % N : ℕ) : ℚ) / (N : ℚ) ≤ 1 := by
      rw [div_le_one hNq]
      exact_mod_cast Nat.le_of_lt (Nat.mod_lt a hN)
    linarith

/-- 自然数的上取整等于自身。 -/
theorem q0_ceil_nat (q : ℕ) : ⌈(q : ℚ)⌉₊ = q := by
  have h1 : ⌈(q : ℚ)⌉₊ ≤ q := Nat.ceil_le.mpr le_rfl
  have h2 : q ≤ ⌈(q : ℚ)⌉₊ := by
    have := Nat.le_ceil (q : ℚ)
    exact_mod_cast this
  omega

/-- 命中次数下界：`⌊mΔ⌋ ≤ 命中次数`。 -/
theorem q0gridCount_ge_div (m N d p : ℕ) (hN : 0 < N) (hd : d ≤ N) (_hp : p < N) :
    (m * d) / N ≤ q0gridCount m N d p := by
  set q := (m * d) / N with hqdef
  set r := (m * d) % N with hrdef
  have hmod : m * d = q * N + r := by
    have h := Nat.div_add_mod (m * d) N
    rw [hqdef, hrdef]
    rw [Nat.mul_comm] at h
    exact h.symm
  have hq_le : q ≤ m := by
    have h1 : q * N ≤ m * N := by
      calc q * N ≤ q * N + r := Nat.le_add_right _ _
        _ = m * d := hmod.symm
        _ ≤ m * N := Nat.mul_le_mul_left m hd
    exact le_of_mul_le_mul_right h1 hN
  unfold q0gridCount
  calc q = (Finset.range q).card := (Finset.card_range q).symm
    _ ≤ ((Finset.range m).filter (fun i => N * i + (p + 1) ≤ m * d)).card := by
      apply Finset.card_le_card
      intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have hiq : i + 1 ≤ q := by omega
      have hmul : N * i + N ≤ N * q := by
        calc N * i + N = N * (i + 1) := by ring
          _ ≤ N * q := Nat.mul_le_mul_left N hiq
      have hpN : p + 1 ≤ N := by omega
      have hqmd : N * q ≤ m * d := by
        calc N * q ≤ q * N := by rw [Nat.mul_comm]
          _ ≤ q * N + r := Nat.le_add_right _ _
          _ = m * d := hmod.symm
      calc N * i + (p + 1) ≤ N * i + N := Nat.add_le_add_left hpN _
        _ ≤ N * q := hmul
        _ ≤ m * d := hqmd

/-- `mΔ` 为整数（`(m*d) % N = 0`）时命中次数恰为 `mΔ`。 -/
theorem q0gridCount_le_div_of_mod_zero (m N d p : ℕ) (_hN : 0 < N)
    (hmod : (m * d) % N = 0) :
    q0gridCount m N d p ≤ (m * d) / N := by
  set q := (m * d) / N with hqdef
  have hdiv : m * d = q * N := by
    have h := Nat.div_add_mod (m * d) N
    rw [← hqdef, hmod, Nat.add_zero] at h
    rw [← h, Nat.mul_comm]
  unfold q0gridCount
  calc ((Finset.range m).filter (fun i => N * i + (p + 1) ≤ m * d)).card
      ≤ (Finset.range q).card := by
        apply Finset.card_le_card
        intro i hi
        rw [Finset.mem_filter, Finset.mem_range] at hi
        rw [Finset.mem_range]
        have hle : N * i + (p + 1) ≤ q * N := by rw [← hdiv]; exact hi.2
        have h1 : N * i + 1 ≤ N * i + (p + 1) := by omega
        have h2 : N * i + 1 ≤ q * N := le_trans h1 hle
        have h3 : N * i < q * N := Nat.lt_of_succ_le h2
        have h4 : N * i < N * q := by rwa [Nat.mul_comm q N] at h3
        exact Nat.lt_of_mul_lt_mul_left h4
    _ = q := Finset.card_range q

/-- `mΔ` 为整数时命中次数等于 `⌊mΔ⌋`。 -/
theorem q0gridCount_eq_div_of_mod_zero (m N d p : ℕ) (hN : 0 < N) (hd : d ≤ N) (hp : p < N)
    (hmod : (m * d) % N = 0) :
    q0gridCount m N d p = (m * d) / N := by
  apply Nat.le_antisymm (q0gridCount_le_div_of_mod_zero m N d p hN hmod)
  exact q0gridCount_ge_div m N d p hN hd hp

/-- `⌊mΔ⌋` 的 `ℚ` 形式（`mΔ = m*d/N`）。 -/
theorem q0_floor_frac (m N d : ℕ) (hN : 0 < N) :
    (((m * d) / N : ℕ) : ℚ) = ⌊((m : ℚ) * (d : ℚ) / N)⌋₊ := by
  have hx : (m : ℚ) * (d : ℚ) / N = ((m * d : ℕ) : ℚ) / N := by
    push_cast
    ring
  rw [hx]
  exact q0_floor_div (m * d) N hN

/-- `mΔ` 非整数时 `⌈mΔ⌉ = ⌊mΔ⌋ + 1` 的 `ℚ` 形式。 -/
theorem q0_ceil_frac (m N d : ℕ) (hN : 0 < N) (hr : (m * d) % N ≠ 0) :
    (((m * d) / N + 1 : ℕ) : ℚ) = ⌈((m : ℚ) * (d : ℚ) / N)⌉₊ := by
  have hx : (m : ℚ) * (d : ℚ) / N = ((m * d : ℕ) : ℚ) / N := by
    push_cast
    ring
  rw [hx]
  exact_mod_cast (q0_ceil_div_ne (m * d) N hN hr).symm

/-- **Q0a 平移尺（取整）**：随机平移等距尺子 `m` 把时，不同次数只能是
`⌊mΔ⌋` 或 `⌈mΔ⌉`（`mΔ` 为整数时两者重合）。 -/
theorem q0_shifted_grid_floor_ceil (m N d : ℕ) (hN : 0 < N) (hd : d ≤ N) (p : ℕ) (hp : p < N) :
    (q0gridCount m N d p : ℚ) = ⌊((m : ℚ) * (d : ℚ) / N)⌋₊ ∨
      (q0gridCount m N d p : ℚ) = ⌈((m : ℚ) * (d : ℚ) / N)⌉₊ := by
  have hfloor := q0_floor_frac m N d hN
  by_cases hr : (m * d) % N = 0
  · left
    have hq : q0gridCount m N d p = (m * d) / N :=
      q0gridCount_eq_div_of_mod_zero m N d p hN hd hp hr
    rw [hq]
    exact hfloor
  · have hceil := q0_ceil_frac m N d hN hr
    rcases q0_shifted_grid_two_values m N d hN hd p hp with h | h
    · left
      rw [h]
      exact hfloor
    · right
      rw [h]
      exact hceil

end MathlibEnv.V6
