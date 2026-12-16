/-
# MathlibEnv.V6R23.Rotate

P0-B 阶段二：**去相位的旋转机 `Fin k → SpecSt`**。

单步（无显式相位）：
```
G_b(q_0,…,q_{k-1}) = (g_b(q_{k-1}), q_0, …, q_{k-2}),   g_b = nextSt m · b
```
状态坐标 `j` 存的是「最近一次更新距今 `j` 步」的子流；全局滞后与子流滞后对应
`m = j + 1 + k(ℓ - 1)`。

本文件证明：
1. 真单步图上的动态：`rotRun`（列表词）、`rotRun_append`、`rotRun_list_apply`
   （长度 `t ≤ k` 的显式公式）、`rotRun_round`（`k` 步每坐标更新一次）。
2. 同步与强连通：`roundBits`/`bitsOfStreams` 把 `k` 个七位词按轮交错成 `7k` 位公共词；
   `rotRun_7k_eq_obs` 证明它把任意初态送到 `fun j => obs m (v j)`；
   `rot_sync`、`rot_stronglyConnected`、`rot_card`。
3. 严格正乘积平稳律 `rotPi`（`rotPi_pos`、`rotPi_sum`、`rotPi_stationary`）。
4. 余类分解：`lagClass k j U`、`rotZ m k U q = ∏ j, zVal m (lagClass k j U) (q j)`；
   `rotWindowZ_eq_rotZ` 把它等于真实 `kL` 位窗口条件平均（`L ≥ 7`、`kL ≥ max U`）。
5. 全部有限正滞后集 `U` 的逐项同律：`rotLaw_eq`（用每坐标 `zVal ∈ {0,±1}` 与独立乘积的
   `P(nonzero)`、`E[prod]` 两条矩，接 `spec40_all_parity_laws`）。不含显式相位。

依赖：`MathlibEnv.V6R23.Window`、`MathlibEnv.V6R22.SpecBridge`、`MathlibEnv.V6R22.SpecCopies`。
-/
import MathlibEnv.V6R23.Window
import MathlibEnv.V6R22.SpecGram
import MathlibEnv.V6R22.SpecCopies

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R23

open MathlibEnv.V6R22

/-! ## 一、旋转机的定义 -/

/-- `k` 个坐标，每坐标一个基机状态；无显式相位。 -/
abbrev RotSt (m : Fin 16 → Fin 8) (k : ℕ) := Fin k → SpecSt m

/-- 单步旋转：`G_b(q_0,…,q_{k-1}) = (g_b(q_{k-1}), q_0, …, q_{k-2})`。 -/
def rotStep (m : Fin 16 → Fin 8) {k : ℕ} [NeZero k] (q : RotSt m k) (b : Fin 2) : RotSt m k :=
  fun i => if h : i.val = 0
    then nextSt m (q ⟨k - 1, by have := Nat.pos_of_ne_zero (NeZero.ne k); omega⟩) b
    else q ⟨i.val - 1, by have := i.isLt; omega⟩

def rotStep0 (m : Fin 16 → Fin 8) {k : ℕ} [NeZero k] (q : RotSt m k) : RotSt m k :=
  rotStep m q 0

def rotStep1 (m : Fin 16 → Fin 8) {k : ℕ} [NeZero k] (q : RotSt m k) : RotSt m k :=
  rotStep m q 1

/-- 按时间正序喂入列表词。 -/
def rotRun (m : Fin 16 → Fin 8) {k : ℕ} [NeZero k] : List (Fin 2) → RotSt m k → RotSt m k
  | [], q => q
  | b :: w, q => rotRun m w (rotStep m q b)

lemma rotStep_zero (m : Fin 16 → Fin 8) (n : ℕ) (q : RotSt m (n + 1)) (b : Fin 2) :
    rotStep m q b 0 = nextSt m (q (Fin.last n)) b := by
  simp [rotStep, Fin.last]

lemma rotStep_pos (m : Fin 16 → Fin 8) (n : ℕ) (q : RotSt m (n + 1)) (b : Fin 2) (j : Fin n) :
    rotStep m q b j.succ = q j.castSucc := by
  simp only [rotStep, Fin.val_succ]
  rw [dite_eq_right (Nat.succ_ne_zero j.val)]
  congr 1

/-! ## 二、列表词动态与 `t ≤ k` 的显式公式 -/

lemma rotRun_append (m : Fin 16 → Fin 8) {k : ℕ} [NeZero k] (w1 w2 : List (Fin 2))
    (q : RotSt m k) :
    rotRun m (w1 ++ w2) q = rotRun m w2 (rotRun m w1 q) := by
  induction w1 generalizing q with
  | nil => simp [rotRun]
  | cons a w ih =>
      simp only [List.cons_append, rotRun]
      exact ih (rotStep m q a)

/-- 长度 `t ≤ k` 的列表词：`t` 步后，坐标 `i < t` 取旧坐标 `k-t+i` 并读入第 `t-1-i` 位；
其余坐标取旧坐标 `i-t`。 -/
lemma rotRun_list_apply (m : Fin 16 → Fin 8) (n : ℕ) :
    ∀ (w : List (Fin 2)), w.length ≤ n + 1 → ∀ (q : RotSt m (n + 1)) (i : Fin (n + 1)),
      rotRun m w q i =
        if h : i.val < w.length
        then nextSt m (q ⟨n + 1 - w.length + i.val, by omega⟩)
               (w.get ⟨w.length - 1 - i.val, by omega⟩)
        else q ⟨i.val - w.length, by omega⟩ := by
  intro w
  induction w with
  | nil =>
      intro _ q i
      simp only [rotRun, List.length_nil]
      have hnot : ¬ i.val < 0 := by omega
      rw [dite_eq_right hnot]
      congr 1
  | cons a w ih =>
      intro hw q i
      have hw' : w.length ≤ n + 1 := by simp only [List.length_cons] at hw; omega
      have hlen : (a :: w).length = w.length + 1 := rfl
      rw [rotRun]
      have h := ih hw' (rotStep m q a) i
      rw [h]
      by_cases hi : i.val < w.length
      · have hi' : i.val < (a :: w).length := by rw [hlen]; omega
        rw [dite_eq_left hi, dite_eq_left hi']
        have hpos : ¬ (n + 1 - w.length + i.val = 0) := by omega
        have hstep : rotStep m q a ⟨n + 1 - w.length + i.val, by omega⟩
            = q ⟨n + 1 - w.length + i.val - 1, by omega⟩ := by
          simp only [rotStep]
          rw [dite_eq_right hpos]
        rw [hstep]
        have hqeq : (⟨n + 1 - w.length + i.val - 1, by omega⟩ : Fin (n + 1))
            = ⟨n + 1 - (a :: w).length + i.val, by rw [hlen]; omega⟩ := by
          apply Fin.ext
          simp only [Fin.val_mk, hlen]
          omega
        have hgeq : w.get ⟨w.length - 1 - i.val, by omega⟩
            = (a :: w).get ⟨(a :: w).length - 1 - i.val, by rw [hlen]; omega⟩ := by
          rw [show (⟨(a :: w).length - 1 - i.val, by rw [hlen]; omega⟩ : Fin (a :: w).length)
              = ⟨(w.length - 1 - i.val) + 1, by omega⟩ from by
                apply Fin.ext; simp only [Fin.val_mk]; omega]
          exact (List.get_cons_succ (a := a) (as := w) (i := w.length - 1 - i.val)).symm
        rw [hqeq, hgeq]
      · rw [dite_eq_right hi]
        by_cases heq : i.val = w.length
        · have hi' : i.val < (a :: w).length := by rw [hlen]; omega
          rw [dite_eq_left hi']
          have hpos : (⟨i.val - w.length, by omega⟩ : Fin (n + 1)) = 0 := by
            apply Fin.ext
            simp only [Fin.val_mk, Fin.val_zero]
            omega
          rw [hpos, rotStep_zero]
          have hqeq : (Fin.last n : Fin (n + 1))
              = ⟨n + 1 - (a :: w).length + i.val, by rw [hlen]; omega⟩ := by
            apply Fin.ext
            simp only [Fin.last, Fin.val_mk, hlen]
            omega
          have hgeq : (a :: w).get ⟨(a :: w).length - 1 - i.val, by rw [hlen]; omega⟩ = a := by
            rw [show (⟨(a :: w).length - 1 - i.val, by rw [hlen]; omega⟩ : Fin (a :: w).length)
                = 0 from by apply Fin.ext; simp only [Fin.val_mk, Fin.val_zero, hlen]; omega]
            rfl
          rw [hqeq, hgeq]
        · have hnot'' : ¬ i.val < (a :: w).length := by rw [hlen]; omega
          rw [dite_eq_right hnot'']
          have hpos : ¬ (i.val - w.length = 0) := by omega
          have hstep : rotStep m q a ⟨i.val - w.length, by omega⟩
              = q ⟨i.val - w.length - 1, by omega⟩ := by
            simp only [rotStep]
            rw [dite_eq_right hpos]
          rw [hstep]
          have hqeq : (⟨i.val - w.length - 1, by omega⟩ : Fin (n + 1))
              = ⟨i.val - (a :: w).length, by rw [hlen]; omega⟩ := by
            apply Fin.ext
            simp only [Fin.val_mk, hlen]
            omega
          rw [hqeq]

/-- `k` 位词（长度恰为 `n+1`）每坐标恰更新一次。 -/
lemma rotRun_round (m : Fin 16 → Fin 8) (n : ℕ) (w : List (Fin 2)) (hw : w.length = n + 1)
    (q : RotSt m (n + 1)) (i : Fin (n + 1)) :
    rotRun m w q i = nextSt m (q i) (w.get ⟨n - i.val, by rw [hw]; omega⟩) := by
  have h := rotRun_list_apply m n w (by omega) q i
  have hi : i.val < w.length := by rw [hw]; exact i.isLt
  rw [dite_eq_left hi] at h
  rw [h]
  congr 1
  · apply congrArg q
    apply Fin.ext
    simp only [Fin.val_mk]
    omega
  · apply congrArg (w.get)
    apply Fin.ext
    simp only [Fin.val_mk]
    omega

/-! ## 三、7 轮交错同步词 -/

/-- 第 `r` 轮 `k` 位：按 `s = 0..k-1` 依次把 `v (k-1-s)` 的第 `6-r` 位送入。 -/
def roundBits (k : ℕ) (v : Fin k → Fin 128) (r : ℕ) : List (Fin 2) :=
  List.ofFn (fun s : Fin k => bitAt (v ⟨k - 1 - s.val, by omega⟩) (6 - r))

/-- 七轮交错：总长 `7k` 位的公共同步词。 -/
def bitsOfStreams (k : ℕ) (v : Fin k → Fin 128) : List (Fin 2) :=
  roundBits k v 0 ++ roundBits k v 1 ++ roundBits k v 2 ++ roundBits k v 3
    ++ roundBits k v 4 ++ roundBits k v 5 ++ roundBits k v 6

lemma roundBits_length (k : ℕ) (v : Fin k → Fin 128) (r : ℕ) :
    (roundBits k v r).length = k := by
  simp [roundBits]

lemma roundBits_get (k : ℕ) (v : Fin k → Fin 128) (r : ℕ) (j : Fin k)
    (hj : k - 1 - j.val < k) :
    (roundBits k v r).get ⟨k - 1 - j.val, by rw [roundBits_length]; exact hj⟩
      = bitAt (v j) (6 - r) := by
  simp only [roundBits, List.get_ofFn]
  congr 2
  apply Fin.ext
  simp only [Fin.val_cast, Fin.val_mk]
  omega

lemma bitsOfStreams_length (k : ℕ) (v : Fin k → Fin 128) :
    (bitsOfStreams k v).length = 7 * k := by
  simp only [bitsOfStreams, roundBits_length, List.length_append, List.length_cons,
    List.length_nil]
  ring

/-- 逐次 `nextSt` 七位（按第 `0,1,…,6` 位顺序）。 -/
def feedN (m : Fin 16 → Fin 8) : (R : ℕ) → (Fin R → Fin 2) → SpecSt m → SpecSt m
  | 0, _, q => q
  | R + 1, bits, q => nextSt m (feedN m R (fun i => bits i.castSucc) q) (bits (Fin.last R))

lemma feedN_seven_eq_runDown (m : Fin 16 → Fin 8) (v : Fin 128) (q : SpecSt m) :
    feedN m 7 (fun r : Fin 7 => bitAt v (6 - r.val)) q = runDown m q v 7 := by
  simp only [feedN, runDown, bitAt]
  rfl

/-- 七轮交错后，坐标 `j` 恰读到子流 `v j` 的第 `6,5,…,0` 位。 -/
lemma rotRun_bitsOfStreams (m : Fin 16 → Fin 8) (n : ℕ) (v : Fin (n + 1) → Fin 128)
    (q : RotSt m (n + 1)) (j : Fin (n + 1)) :
    rotRun m (bitsOfStreams (n + 1) v) q j
      = feedN m 7 (fun r : Fin 7 => bitAt (v j) (6 - r.val)) (q j) := by
  have hlen : ∀ r : ℕ, (roundBits (n + 1) v r).length = n + 1 := fun r => roundBits_length _ _ _
  have hround : ∀ (r : ℕ) (s : RotSt m (n + 1)),
      rotRun m (roundBits (n + 1) v r) s j = nextSt m (s j) (bitAt (v j) (6 - r)) := by
    intro r s
    have h := rotRun_round m n (roundBits (n + 1) v r) (hlen r) s j
    rw [h]
    congr 1
    have hj : n + 1 - 1 - j.val < n + 1 := by omega
    have hg := roundBits_get (n + 1) v r j hj
    simpa using hg
  -- 展开 7 轮
  have hsplit : bitsOfStreams (n + 1) v
      = roundBits (n + 1) v 0 ++ (roundBits (n + 1) v 1 ++ (roundBits (n + 1) v 2
        ++ (roundBits (n + 1) v 3 ++ (roundBits (n + 1) v 4
        ++ (roundBits (n + 1) v 5 ++ roundBits (n + 1) v 6))))) := by
    simp only [bitsOfStreams, List.append_assoc]
  rw [hsplit]
  simp only [rotRun_append]
  rw [hround 6, hround 5, hround 4, hround 3, hround 2, hround 1, hround 0]
  simp only [feedN]
  rfl

/-- **7k 位词同步**（任意初态、任意七位词元组）：末态为 `fun j => obs m (v j)`。 -/
theorem rotRun_7k_eq_obs (m : Fin 16 → Fin 8)
    (hsync : ∀ (q : SpecSt m) (x : Fin 128), run7 m q x = obs m x)
    (n : ℕ) (v : Fin (n + 1) → Fin 128) (q : RotSt m (n + 1)) :
    rotRun m (bitsOfStreams (n + 1) v) q = fun j => obs m (v j) := by
  funext j
  rw [rotRun_bitsOfStreams m n v q j, feedN_seven_eq_runDown]
  rw [runDown_seven_eq_runAux, ← run7]
  exact hsync (q j) (v j)

theorem rotRun_7k_eq_obs_A (n : ℕ) (v : Fin (n + 1) → Fin 128) (q : RotSt maskA (n + 1)) :
    rotRun maskA (bitsOfStreams (n + 1) v) q = fun j => obs maskA (v j) :=
  rotRun_7k_eq_obs maskA (fun q x => spec40_sync_A q x) n v q

theorem rotRun_7k_eq_obs_B (n : ℕ) (v : Fin (n + 1) → Fin 128) (q : RotSt maskB (n + 1)) :
    rotRun maskB (bitsOfStreams (n + 1) v) q = fun j => obs maskB (v j) :=
  rotRun_7k_eq_obs maskB (fun q x => spec40_sync_B q x) n v q

/-! ## 四、强连通与状态数 -/

lemma rot_fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  have h := b.isLt
  have hv : b.val = 0 ∨ b.val = 1 := by omega
  rcases hv with h0 | h1
  · left; exact Fin.ext h0
  · right; exact Fin.ext h1

lemma rotRun_reach (m : Fin 16 → Fin 8) (n : ℕ) :
    ∀ (w : List (Fin 2)) (p : RotSt m (n + 1)),
      Relation.ReflTransGen
        (fun a b : RotSt m (n + 1) => rotStep m a 0 = b ∨ rotStep m a 1 = b)
        p (rotRun m w p) := by
  intro w
  induction w with
  | nil => intro p; exact Relation.ReflTransGen.refl
  | cons b w ih =>
      intro p
      rw [rotRun]
      have hstep : Relation.ReflTransGen
          (fun a b : RotSt m (n + 1) => rotStep m a 0 = b ∨ rotStep m a 1 = b)
          p (rotStep m p b) := by
        rcases rot_fin2_cases b with rfl | rfl
        · exact Relation.ReflTransGen.single (Or.inl rfl)
        · exact Relation.ReflTransGen.single (Or.inr rfl)
      exact hstep.trans (ih (rotStep m p b))

/-- **强连通**（真单步图）：任意两态互达。 -/
theorem rot_stronglyConnected (m : Fin 16 → Fin 8)
    (hsync : ∀ (q : SpecSt m) (x : Fin 128), run7 m q x = obs m x)
    (n : ℕ) :
    QStronglyConnected (rotStep0 m (k := n + 1)) (rotStep1 m (k := n + 1)) := by
  intro p q
  let v : Fin (n + 1) → Fin 128 := fun j => fetchHist m (q j)
  have hq : (fun j => obs m (v j)) = q := by
    funext j
    exact obs_fetch m (q j)
  have hsyncword := rotRun_7k_eq_obs m hsync n v p
  rw [hq] at hsyncword
  have hreach := rotRun_reach m n (bitsOfStreams (n + 1) v) p
  rw [hsyncword] at hreach
  -- 边关系与 rotStep0/1 对齐
  have hrel : (fun a b : RotSt m (n + 1) => rotStep m a 0 = b ∨ rotStep m a 1 = b)
      = (fun a b : RotSt m (n + 1) => rotStep0 m a = b ∨ rotStep1 m a = b) := rfl
  rwa [hrel] at hreach

theorem rot_stronglyConnected_A (n : ℕ) :
    QStronglyConnected (rotStep0 maskA (k := n + 1)) (rotStep1 maskA (k := n + 1)) :=
  rot_stronglyConnected maskA (fun q x => spec40_sync_A q x) n

theorem rot_stronglyConnected_B (n : ℕ) :
    QStronglyConnected (rotStep0 maskB (k := n + 1)) (rotStep1 maskB (k := n + 1)) :=
  rot_stronglyConnected maskB (fun q x => spec40_sync_B q x) n

/-- 公共同步词：对每个目标态存在长度 `7k` 的词，从任意初态送到该目标态。 -/
theorem rot_sync (m : Fin 16 → Fin 8)
    (hsync : ∀ (q : SpecSt m) (x : Fin 128), run7 m q x = obs m x)
    (n : ℕ) (target : RotSt m (n + 1)) :
    ∃ w : List (Fin 2), w.length = 7 * (n + 1) ∧
      ∀ p : RotSt m (n + 1), rotRun m w p = target := by
  let v : Fin (n + 1) → Fin 128 := fun j => fetchHist m (target j)
  refine ⟨bitsOfStreams (n + 1) v, bitsOfStreams_length _ _, ?_⟩
  intro p
  have h := rotRun_7k_eq_obs m hsync n v p
  have hq : (fun j => obs m (v j)) = target := by
    funext j; exact obs_fetch m (target j)
  rwa [hq] at h

/-- 状态数：`RotSt m k` 恰 `40^k` 个状态（`m = maskA` 或 `maskB`）。 -/
theorem rot_card_A (k : ℕ) : Fintype.card (RotSt maskA k) = 40 ^ k := by
  rw [Fintype.card_fun, spec40_card_A, Fintype.card_fin]

theorem rot_card_B (k : ℕ) : Fintype.card (RotSt maskB k) = 40 ^ k := by
  rw [Fintype.card_fun, spec40_card_B, Fintype.card_fin]

/-! ## 五、严格正乘积平稳律 `rotPi` -/

/-- 乘积平稳权 `π(q) = ∏ j, specPi m (q j)`（无相位）。 -/
def rotPi (m : Fin 16 → Fin 8) (k : ℕ) (q : RotSt m k) : ℚ :=
  ∏ j : Fin k, specPi m (q j)

lemma rotPi_pos (m : Fin 16 → Fin 8) (k : ℕ) (q : RotSt m k) : 0 < rotPi m k q := by
  unfold rotPi
  exact Finset.prod_pos (fun j _ => specPi_pos m (q j))

lemma rotPi_sum_A (n : ℕ) : (∑ q : RotSt maskA (n + 1), rotPi maskA (n + 1) q) = 1 := by
  have h := Fintype.prod_sum (fun j : Fin (n + 1) => fun a : SpecSt maskA => specPi maskA a)
  unfold rotPi
  rw [← h]
  have h1 : ∀ j : Fin (n + 1), (∑ a : SpecSt maskA, specPi maskA a) = 1 :=
    fun _ => spec40_pi_sum_A
  rw [Finset.prod_congr rfl (fun j _ => h1 j)]
  simp

lemma rotPi_sum_B (n : ℕ) : (∑ q : RotSt maskB (n + 1), rotPi maskB (n + 1) q) = 1 := by
  have h := Fintype.prod_sum (fun j : Fin (n + 1) => fun a : SpecSt maskB => specPi maskB a)
  unfold rotPi
  rw [← h]
  have h1 : ∀ j : Fin (n + 1), (∑ a : SpecSt maskB, specPi maskB a) = 1 :=
    fun _ => spec40_pi_sum_B
  rw [Finset.prod_congr rfl (fun j _ => h1 j)]
  simp

/-- `Fin.snoc` 双射：把状态拆成「最后坐标 + 其余坐标」。 -/
def snocEquiv (m : Fin 16 → Fin 8) (n : ℕ) :
    (Fin n → SpecSt m) × SpecSt m ≃ RotSt m (n + 1) where
  toFun p := Fin.snoc p.1 p.2
  invFun q := (Fin.init q, q (Fin.last n))
  left_inv p := by
    apply Prod.ext
    · simpa using Fin.init_snoc p.2 p.1
    · simpa using Fin.snoc_last p.2 p.1
  right_inv q := Fin.snoc_init_self q

lemma rotPi_snoc (m : Fin 16 → Fin 8) (n : ℕ) (u : Fin n → SpecSt m) (r : SpecSt m) :
    rotPi m (n + 1) (Fin.snoc u r) = (∏ j : Fin n, specPi m (u j)) * specPi m r := by
  unfold rotPi
  rw [Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    rw [Fin.snoc_castSucc]
  · rw [Fin.snoc_last]

lemma rotStep_snoc (m : Fin 16 → Fin 8) (n : ℕ) (u : Fin n → SpecSt m) (r : SpecSt m)
    (b : Fin 2) :
    rotStep m (Fin.snoc u r) b = Fin.cons (nextSt m r b) u := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rw [Fin.cons_zero, rotStep_zero, Fin.snoc_last]
  · intro j
    simp only [rotStep, Fin.cons_succ, Fin.val_succ]
    rw [dite_eq_right (Nat.succ_ne_zero j.val)]
    congr 1
    simp [Fin.snoc]

lemma rotStep_snoc_eq_iff (m : Fin 16 → Fin 8) (n : ℕ) (u : Fin n → SpecSt m)
    (r : SpecSt m) (b : Fin 2) (q : RotSt m (n + 1)) :
    rotStep m (Fin.snoc u r) b = q ↔
      nextSt m r b = q 0 ∧ u = fun j : Fin n => q j.succ := by
  rw [rotStep_snoc]
  constructor
  · intro h
    constructor
    · have := congrFun h 0
      simpa using this
    · funext j
      have := congrFun h j.succ
      simpa using this
  · rintro ⟨h0, hu⟩
    funext i
    refine Fin.cases ?_ ?_ i
    · simpa using h0
    · intro j
      have := congrFun hu j
      simpa using this

/-- 一步前像和：`rotStep` 的一步前像和分解为基机一步前像和 × 其余坐标的乘积。 -/
lemma rotPi_step_sum (m : Fin 16 → Fin 8) (n : ℕ) (b : Fin 2) (q : RotSt m (n + 1)) :
    (∑ p : RotSt m (n + 1), rotPi m (n + 1) p * (if rotStep m p b = q then 1 else 0))
      = (∏ j : Fin n, specPi m (q j.succ))
        * (∑ r : SpecSt m, specPi m r * (if nextSt m r b = q 0 then 1 else 0)) := by
  set u0 : Fin n → SpecSt m := fun j => q j.succ
  set S : ℚ := ∑ r : SpecSt m, specPi m r * (if nextSt m r b = q 0 then 1 else 0)
  let F : RotSt m (n + 1) → ℚ := fun p =>
    rotPi m (n + 1) p * (if rotStep m p b = q then 1 else 0)
  have h1 : (∑ p : RotSt m (n + 1), F p)
      = ∑ u : Fin n → SpecSt m, ∑ r : SpecSt m, F (Fin.snoc u r) := by
    have hre : (∑ p : RotSt m (n + 1), F p)
        = ∑ p : (Fin n → SpecSt m) × SpecSt m, F (Fin.snoc p.1 p.2) := by
      refine Fintype.sum_equiv (snocEquiv m n).symm _ _ (fun p => ?_)
      simp [snocEquiv]
    rw [hre]
    exact Fintype.sum_prod_type' (fun (u : Fin n → SpecSt m) (r : SpecSt m) => F (Fin.snoc u r))
  rw [h1]
  have hterm : ∀ (u : Fin n → SpecSt m) (r : SpecSt m),
      F (Fin.snoc u r)
        = (∏ j : Fin n, specPi m (u j)) * specPi m r
            * (if u = u0 then 1 else 0) * (if nextSt m r b = q 0 then 1 else 0) := by
    intro u r
    simp only [F, rotPi_snoc, rotStep_snoc_eq_iff]
    have hmain : (if nextSt m r b = q 0 ∧ u = u0 then (1 : ℚ) else 0)
        = (if u = u0 then 1 else 0) * (if nextSt m r b = q 0 then 1 else 0) := by
      by_cases hu : u = u0 <;> by_cases hr : nextSt m r b = q 0 <;> simp [hu, hr]
    rw [hmain]
    ring
  simp only [hterm]
  have hinner : ∀ u : Fin n → SpecSt m,
      (∑ r : SpecSt m, (∏ j : Fin n, specPi m (u j)) * specPi m r
          * (if u = u0 then 1 else 0) * (if nextSt m r b = q 0 then 1 else 0))
        = (∏ j : Fin n, specPi m (u j)) * (if u = u0 then 1 else 0) * S := by
    intro u
    have hr : ∀ r : SpecSt m,
        (∏ j : Fin n, specPi m (u j)) * specPi m r
            * (if u = u0 then 1 else 0) * (if nextSt m r b = q 0 then 1 else 0)
          = ((∏ j : Fin n, specPi m (u j)) * (if u = u0 then 1 else 0))
              * (specPi m r * (if nextSt m r b = q 0 then 1 else 0)) := by
      intro r; ring
    rw [Finset.sum_congr rfl (fun r _ => hr r), ← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun u _ => hinner u)]
  have hcollapse : (∑ u : Fin n → SpecSt m,
        (∏ j : Fin n, specPi m (u j)) * (if u = u0 then 1 else 0) * S)
      = (∏ j : Fin n, specPi m (u0 j)) * S := by
    rw [← Finset.sum_mul]
    have h2 : (∑ u : Fin n → SpecSt m,
        (∏ j : Fin n, specPi m (u j)) * (if u = u0 then (1 : ℚ) else 0))
        = ∏ j : Fin n, specPi m (u0 j) := by
      rw [Finset.sum_eq_single u0]
      · simp
      · intro u _ hu; simp [hu]
      · intro h; exact absurd (Finset.mem_univ u0) h
    rw [h2]
  rw [hcollapse]

lemma rotPi_stationary (m : Fin 16 → Fin 8) (n : ℕ)
    (hstat : QIsStationary (fun q : SpecSt m => nextSt m q 0)
      (fun q : SpecSt m => nextSt m q 1) (specPi m)) :
    QIsStationary (rotStep0 m (k := n + 1)) (rotStep1 m (k := n + 1)) (rotPi m (n + 1)) := by
  intro q
  set Pq : ℚ := ∏ j : Fin n, specPi m (q j.succ)
  set A0 : ℚ := ∑ r : SpecSt m, specPi m r * (if nextSt m r 0 = q 0 then 1 else 0)
  set A1 : ℚ := ∑ r : SpecSt m, specPi m r * (if nextSt m r 1 = q 0 then 1 else 0)
  have h0 := rotPi_step_sum m n 0 q
  have h1 := rotPi_step_sum m n 1 q
  have hbase : (A0 + A1) / 2 = specPi m (q 0) := hstat (q 0)
  have hq : rotPi m (n + 1) q = specPi m (q 0) * Pq := by
    unfold rotPi
    rw [Fin.prod_univ_succ]
  have hgoal : (∑ p : RotSt m (n + 1),
        rotPi m (n + 1) p * (if rotStep m p 0 = q then 1 else 0)
      + ∑ p : RotSt m (n + 1),
        rotPi m (n + 1) p * (if rotStep m p 1 = q then 1 else 0)) / 2
      = rotPi m (n + 1) q := by
    rw [h0, h1]
    have : Pq * A0 + Pq * A1 = Pq * (A0 + A1) := by ring
    rw [hq]
    calc (Pq * A0 + Pq * A1) / 2 = (Pq * (A0 + A1)) / 2 := by rw [this]
      _ = Pq * ((A0 + A1) / 2) := by ring
      _ = Pq * specPi m (q 0) := by rw [hbase]
      _ = specPi m (q 0) * Pq := by ring
  change (∑ p : RotSt m (n + 1), rotPi m (n + 1) p * (if rotStep m p 0 = q then 1 else 0)
      + ∑ p : RotSt m (n + 1), rotPi m (n + 1) p * (if rotStep m p 1 = q then 1 else 0)) / 2
      = rotPi m (n + 1) q
  exact hgoal

theorem rotPi_stationary_A (n : ℕ) :
    QIsStationary (rotStep0 maskA (k := n + 1)) (rotStep1 maskA (k := n + 1))
      (rotPi maskA (n + 1)) :=
  rotPi_stationary maskA n spec40_stationary_A

theorem rotPi_stationary_B (n : ℕ) :
    QIsStationary (rotStep0 maskB (k := n + 1)) (rotStep1 maskB (k := n + 1))
      (rotPi maskB (n + 1)) :=
  rotPi_stationary maskB n spec40_stationary_B








/-! ## 六、余类分解与窗口条件平均 -/

/-- 全局滞后 `m` 的余类：`m = j + 1 + k(ℓ - 1)`，故 `j = (m-1) % k`、`ℓ = (m-1)/k + 1`。
`U_j = {ℓ : j+1+k(ℓ-1) ∈ U}`；只取正滞后 `m ≥ 1`。 -/
def lagClass (k : ℕ) [NeZero k] (j : Fin k) (U : Finset ℕ) : Finset ℕ :=
  (U.filter (fun m => 1 ≤ m ∧ (m - 1) % k = j.val)).image (fun m => (m - 1) / k + 1)

lemma mem_lagClass_iff (k : ℕ) [NeZero k] (j : Fin k) (U : Finset ℕ) (ell : ℕ) :
    ell ∈ lagClass k j U ↔
      ∃ m ∈ U, 1 ≤ m ∧ (m - 1) % k = j.val ∧ (m - 1) / k + 1 = ell := by
  unfold lagClass
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨m, ⟨hmU, hm1, hres⟩, rfl⟩
    exact ⟨m, hmU, hm1, hres, rfl⟩
  · rintro ⟨m, hmU, hm1, hres, rfl⟩
    exact ⟨m, ⟨hmU, hm1, hres⟩, rfl⟩

lemma lagClass_pos (k : ℕ) [NeZero k] (j : Fin k) (U : Finset ℕ) {ell : ℕ}
    (h : ell ∈ lagClass k j U) : 1 ≤ ell := by
  obtain ⟨m, _, hm1, _, rfl⟩ := (mem_lagClass_iff k j U ell).mp h
  exact Nat.le_add_left 1 _

lemma lagClass_le (k : ℕ) [NeZero k] (j : Fin k) (U : Finset ℕ) {L : ℕ}
    (hmax : ∀ m ∈ U, m ≤ k * L) {ell : ℕ} (h : ell ∈ lagClass k j U) : ell ≤ L := by
  obtain ⟨m, hm, hm1, _, rfl⟩ := (mem_lagClass_iff k j U ell).mp h
  have hmL : m ≤ L * k := by
    have := hmax m hm
    rwa [Nat.mul_comm k L] at this
  have hmk : m - 1 < L * k := by omega
  have hdiv : (m - 1) / k < L :=
    (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne k))).mpr (by simpa [Nat.mul_comm] using hmk)
  omega

/-- 乘积按余类重排：`∏_{m∈U} = ∏_j ∏_{ℓ∈U_j}`。 -/
lemma prod_lagClass (k : ℕ) [NeZero k] (U : Finset ℕ) (hU : ∀ m ∈ U, 1 ≤ m)
    (g : Fin k → ℕ → ℚ) :
    (∏ j : Fin k, ∏ ell ∈ lagClass k j U, g j (ell - 1))
      = ∏ m ∈ U,
          g ⟨(m - 1) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne k))⟩ ((m - 1) / k) := by
  let T : Finset (Σ j : Fin k, ℕ) :=
    (Finset.univ : Finset (Fin k)).sigma (fun j => lagClass k j U)
  have hT : (∏ p ∈ T, g p.1 (p.2 - 1))
      = ∏ j : Fin k, ∏ ell ∈ lagClass k j U, g j (ell - 1) := by
    rw [Finset.prod_sigma]
  rw [← hT]
  refine (Finset.prod_bij (s := U) (t := T)
    (f := fun m => g ⟨(m - 1) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne k))⟩ ((m - 1) / k))
    (g := fun p : Σ j : Fin k, ℕ => g p.1 (p.2 - 1))
    (i := fun m _ => ⟨⟨(m - 1) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne k))⟩,
      (m - 1) / k + 1⟩) ?_ ?_ ?_ ?_).symm
  · -- membership in T
    intro m hm
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_univ _, ?_⟩
    exact (mem_lagClass_iff k _ U _).mpr ⟨m, hm, hU m hm, rfl, rfl⟩
  · -- injectivity
    intro m1 hm1 m2 hm2 h
    have hres : (m1 - 1) % k = (m2 - 1) % k := by
      have := congrArg (fun p : Σ j : Fin k, ℕ => p.1.val) h
      simpa using this
    have hell : (m1 - 1) / k + 1 = (m2 - 1) / k + 1 := by
      have := congrArg (fun p : Σ j : Fin k, ℕ => p.2) h
      simpa using this
    have hq : (m1 - 1) / k = (m2 - 1) / k := by omega
    have hd1 := Nat.div_add_mod (m1 - 1) k
    have hd2 := Nat.div_add_mod (m2 - 1) k
    rw [hres, hq, hd2] at hd1
    have h1 : 1 ≤ m1 := hU m1 hm1
    have h2 : 1 ≤ m2 := hU m2 hm2
    omega
  · -- surjectivity
    intro p hp
    rcases p with ⟨j, ell⟩
    have hmem : ell ∈ lagClass k j U := by
      simpa [T, Finset.mem_sigma] using hp
    obtain ⟨m, hmU, hm1, hres', hell⟩ := (mem_lagClass_iff k j U ell).mp hmem
    refine ⟨m, hmU, ?_⟩
    apply Sigma.ext
    · apply Fin.ext
      simpa using hres'
    · simpa using hell
  · -- product terms agree
    intro m hm
    simp

/-- 全局滞后符号积（`m ≥ 1`；`m = 0` 时按 `0` 余类占位，主定理不用）。 -/
def globalChi (k : ℕ) [NeZero k] (L : ℕ) (U : Finset ℕ) (v : Fin k → Fin (2 ^ L)) : ℚ :=
  ∏ m ∈ U,
    bitSign ((v ⟨(m - 1) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne k))⟩).val) ((m - 1) / k)

/-- 窗口上的余类分解符号积。 -/
def rotWindowChi (k : ℕ) [NeZero k] (L : ℕ) (U : Finset ℕ)
    (v : Fin k → Fin (2 ^ L)) : ℚ :=
  ∏ j : Fin k, signWord L (lagClass k j U) (v j)

lemma rotWindowChi_eq_global (k : ℕ) [NeZero k] (L : ℕ) (U : Finset ℕ)
    (hU : ∀ m ∈ U, 1 ≤ m) (v : Fin k → Fin (2 ^ L)) :
    rotWindowChi k L U v = globalChi k L U v := by
  unfold rotWindowChi globalChi signWord
  rw [prod_lagClass k U hU (fun j a => bitSign ((v j).val) a)]

/-- 旋转窗口纤维：坐标各自落在 `windowFiber m L (q j)` 的直积。 -/
def rotWindowFiber (m : Fin 16 → Fin 8) (k : ℕ) [NeZero k] (L : ℕ)
    (q : RotSt m k) : Finset (Fin k → Fin (2 ^ L)) :=
  Fintype.piFinset (fun j => windowFiber m L (q j))

/-- 旋转窗口条件平均。 -/
def rotWindowZ (m : Fin 16 → Fin 8) (k : ℕ) [NeZero k] (L : ℕ) (U : Finset ℕ)
    (q : RotSt m k) : ℚ :=
  (1 / (rotWindowFiber m k L q).card : ℚ)
    * ∑ v ∈ rotWindowFiber m k L q, rotWindowChi k L U v

/-- 窗口平均的余类乘积分解：`Z_U = ∏_j Z_{U_j}`（`L ≥ 7`、`kL ≥ max U`）。 -/
theorem rotWindowZ_eq_rotZ (m : Fin 16 → Fin 8) (k : ℕ) [NeZero k] (L : ℕ)
    (hL : 7 ≤ L) (U : Finset ℕ) (hU : ∀ a ∈ U, 1 ≤ a) (hmax : ∀ a ∈ U, a ≤ k * L)
    (q : RotSt m k) :
    rotWindowZ m k L U q = ∏ j : Fin k, zVal m (lagClass k j U) (q j) := by
  unfold rotWindowZ
  set t : Fin k → Finset (Fin (2 ^ L)) := fun j => windowFiber m L (q j)
  have hcard : (rotWindowFiber m k L q).card = ∏ j : Fin k, (t j).card := by
    unfold rotWindowFiber
    exact Fintype.card_piFinset _
  have hsum : (∑ v ∈ rotWindowFiber m k L q, rotWindowChi k L U v)
      = ∏ j : Fin k, ∑ x ∈ t j, signWord L (lagClass k j U) x := by
    unfold rotWindowChi rotWindowFiber
    exact (Finset.prod_univ_sum t (fun j x => signWord L (lagClass k j U) x)).symm
  rw [hcard, hsum]
  have hcardq : ((∏ j : Fin k, (t j).card : ℕ) : ℚ) = ∏ j : Fin k, ((t j).card : ℚ) := by
    push_cast
    ring
  rw [hcardq]
  have hneg : (1 / (∏ j : Fin k, ((t j).card : ℚ)) : ℚ)
      = ∏ j : Fin k, (1 / ((t j).card : ℚ)) := by
    rw [one_div, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [one_div]
  rw [hneg, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  have hbound : ∀ a ∈ lagClass k j U, 1 ≤ a ∧ a ≤ L := by
    intro a ha
    exact ⟨lagClass_pos k j U ha, lagClass_le k j U hmax ha⟩
  exact windowMean_eq_zVal m hL (lagClass k j U) hbound (q j)

/-! ## 七、全部有限正滞后集的逐项边缘律 -/

/-- 平稳权 `rotPi` 的乘积归一化（前提：基机 `specPi` 和为 1）。 -/
lemma rotPi_sum (m : Fin 16 → Fin 8) (k : ℕ) [NeZero k]
    (h : (∑ a : SpecSt m, specPi m a) = 1) :
    (∑ q : RotSt m k, rotPi m k q) = 1 := by
  have hprod := Fintype.prod_sum (fun j : Fin k => fun a : SpecSt m => specPi m a)
  unfold rotPi
  rw [← hprod]
  rw [Finset.prod_congr rfl (fun j _ => h)]
  simp

lemma rotPi_sum_A' (k : ℕ) [NeZero k] :
    (∑ q : RotSt maskA k, rotPi maskA k q) = 1 :=
  rotPi_sum maskA k spec40_pi_sum_A

lemma rotPi_sum_B' (k : ℕ) [NeZero k] :
    (∑ q : RotSt maskB k, rotPi maskB k q) = 1 :=
  rotPi_sum maskB k spec40_pi_sum_B

/-- 单坐标 `zVal` 非零概率（按 `specPi`）。 -/
def baseNZ (m : Fin 16 → Fin 8) (A : Finset ℕ) : ℚ :=
  ∑ q : SpecSt m, specPi m q * (if zVal m A q ≠ 0 then 1 else 0)

/-- 单坐标 `zVal` 的均值（按 `specPi`）。 -/
def baseE (m : Fin 16 → Fin 8) (A : Finset ℕ) : ℚ :=
  ∑ q : SpecSt m, specPi m q * zVal m A q

lemma baseNZ_eq_probZ (m : Fin 16 → Fin 8) (A : Finset ℕ) :
    baseNZ m A = probZ m A 1 + probZ m A (-1) := by
  unfold baseNZ probZ
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  have h := spec40_zVal_pm_or_zero m A q
  rcases h with h | h | h <;> rw [h] <;> norm_num

lemma baseE_eq_probZ (m : Fin 16 → Fin 8) (A : Finset ℕ) :
    baseE m A = probZ m A 1 - probZ m A (-1) := by
  unfold baseE probZ
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _
  have h := spec40_zVal_pm_or_zero m A q
  rcases h with h | h | h <;> rw [h] <;> norm_num

lemma baseNZ_empty (m : Fin 16 → Fin 8) (hsum : (∑ q : SpecSt m, specPi m q) = 1) :
    baseNZ m ∅ = 1 := by
  unfold baseNZ
  have : ∀ q : SpecSt m, specPi m q * (if zVal m ∅ q ≠ 0 then (1 : ℚ) else 0)
      = specPi m q := by
    intro q; rw [zVal_empty]; norm_num
  rw [Finset.sum_congr rfl (fun q _ => this q)]
  exact hsum

lemma baseE_empty (m : Fin 16 → Fin 8) (hsum : (∑ q : SpecSt m, specPi m q) = 1) :
    baseE m ∅ = 1 := by
  unfold baseE
  have : ∀ q : SpecSt m, specPi m q * zVal m ∅ q = specPi m q := by
    intro q; rw [zVal_empty, mul_one]
  rw [Finset.sum_congr rfl (fun q _ => this q)]
  exact hsum

/-- 两机单坐标 `zVal` 的非零概率相同（含空集）。 -/
lemma baseNZ_eq (A : Finset ℕ) : baseNZ maskA A = baseNZ maskB A := by
  by_cases hAe : A = ∅
  · subst hAe
    rw [baseNZ_empty maskA spec40_pi_sum_A, baseNZ_empty maskB spec40_pi_sum_B]
  · have hne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAe
    have h := spec40_all_parity_laws A hne
    rw [baseNZ_eq_probZ, baseNZ_eq_probZ, h.1, h.2.1]

/-- 两机单坐标 `zVal` 的均值相同（含空集）。 -/
lemma baseE_eq (A : Finset ℕ) : baseE maskA A = baseE maskB A := by
  by_cases hAe : A = ∅
  · subst hAe
    rw [baseE_empty maskA spec40_pi_sum_A, baseE_empty maskB spec40_pi_sum_B]
  · have hne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAe
    have h := spec40_all_parity_laws A hne
    rw [baseE_eq_probZ, baseE_eq_probZ, h.1, h.2.1]

/-- `U` 在旋转机上的 `zVal` 乘积（无相位）。 -/
def rotZ (m : Fin 16 → Fin 8) (k : ℕ) [NeZero k] (U : Finset ℕ) (q : RotSt m k) : ℚ :=
  ∏ j : Fin k, zVal m (lagClass k j U) (q j)

/-- `Z_U` 在旋转平稳律下的分布。 -/
def rotLaw (m : Fin 16 → Fin 8) (k : ℕ) [NeZero k] (U : Finset ℕ) (v : ℚ) : ℚ :=
  ∑ q : RotSt m k, rotPi m k q * (if rotZ m k U q = v then 1 else 0)

lemma rotZ_empty (m : Fin 16 → Fin 8) (k : ℕ) [NeZero k] (q : RotSt m k) :
    rotZ m k ∅ q = 1 := by
  unfold rotZ
  have : ∀ j : Fin k, zVal m (lagClass k j ∅) (q j) = 1 := by
    intro j
    have h : lagClass k j ∅ = ∅ := by
      ext ell
      simp [mem_lagClass_iff]
    rw [h, zVal_empty]
  rw [Finset.prod_congr rfl (fun j _ => this j)]
  simp

/-- 乘积非零指示：`∏ [f i ≠ 0] = [∏ f i ≠ 0]`。 -/
lemma prod_ne_zero_indicator {ι : Type*} [Fintype ι] (f : ι → ℚ) :
    (∏ i, (if f i ≠ 0 then (1 : ℚ) else 0)) = if (∏ i, f i) ≠ 0 then 1 else 0 := by
  by_cases h : ∀ i, f i ≠ 0
  · have hprod : (∏ i, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => h i)
    rw [if_pos hprod]
    apply Finset.prod_eq_one
    intro i _
    rw [if_pos (h i)]
  · push_neg at h
    obtain ⟨i, hi⟩ := h
    have hprod : (∏ i, f i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [if_neg (by rw [hprod]; simp)]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- 乘积在 `Fin k` 上取 `{±1, 0}` 值。 -/
lemma prod_fin_pm_or_zero : ∀ (k : ℕ) (f : Fin k → ℚ),
    (∀ i, f i = 1 ∨ f i = -1 ∨ f i = 0) →
    (∏ i, f i = 1 ∨ ∏ i, f i = -1 ∨ ∏ i, f i = 0) := by
  intro k
  induction k with
  | zero =>
      intro f _
      left
      simp
  | succ k ih =>
      intro f h
      rw [Fin.prod_univ_succ]
      have h0 := h 0
      have ht := ih (fun i => f i.succ) (fun i => h i.succ)
      rcases h0 with h0 | h0 | h0 <;> rcases ht with ht | ht | ht <;> rw [h0, ht] <;> norm_num

lemma rotZ_pm_or_zero (m : Fin 16 → Fin 8) (k : ℕ) [NeZero k] (U : Finset ℕ)
    (q : RotSt m k) : rotZ m k U q = 1 ∨ rotZ m k U q = -1 ∨ rotZ m k U q = 0 := by
  unfold rotZ
  exact prod_fin_pm_or_zero k (fun j => zVal m (lagClass k j U) (q j))
    (fun j => spec40_zVal_pm_or_zero m _ _)

/-- 乘积因子分解：`∑_q π(q) ∏_j f_j(q_j) = ∏_j ∑_a specPi(a) f_j(a)`。 -/
lemma sum_pi_prod (m : Fin 16 → Fin 8) (k : ℕ) [NeZero k] (f : Fin k → SpecSt m → ℚ) :
    (∑ q : RotSt m k, rotPi m k q * (∏ j : Fin k, f j (q j)))
      = ∏ j : Fin k, ∑ a : SpecSt m, specPi m a * f j a := by
  have h := Fintype.prod_sum (fun j : Fin k => fun a : SpecSt m => specPi m a * f j a)
  have hL : (∑ q : RotSt m k, rotPi m k q * (∏ j : Fin k, f j (q j)))
      = ∑ q : RotSt m k, ∏ j : Fin k, (specPi m (q j) * f j (q j)) := by
    apply Finset.sum_congr rfl
    intro q _
    unfold rotPi
    rw [Finset.prod_mul_distrib]
  rw [hL, ← h]

/-- 旋转乘积的非零概率：`∑ π [∏ Z_j ≠ 0] = ∏_j baseNZ(U_j)`。 -/
def rotNZ (m : Fin 16 → Fin 8) (k : ℕ) [NeZero k] (U : Finset ℕ) : ℚ :=
  ∏ j : Fin k, baseNZ m (lagClass k j U)

/-- 旋转乘积的均值：`∑ π ∏ Z_j = ∏_j baseE(U_j)`。 -/
def rotE (m : Fin 16 → Fin 8) (k : ℕ) [NeZero k] (U : Finset ℕ) : ℚ :=
  ∏ j : Fin k, baseE m (lagClass k j U)

lemma rotNZ_eq_sum (m : Fin 16 → Fin 8) (k : ℕ) [NeZero k] (U : Finset ℕ) :
    (∑ q : RotSt m k, rotPi m k q * (if rotZ m k U q ≠ 0 then 1 else 0))
      = rotNZ m k U := by
  have h : ∀ q : RotSt m k, (if rotZ m k U q ≠ 0 then (1 : ℚ) else 0)
      = ∏ j : Fin k, (if zVal m (lagClass k j U) (q j) ≠ 0 then (1 : ℚ) else 0) := by
    intro q
    unfold rotZ
    exact (prod_ne_zero_indicator (fun j => zVal m (lagClass k j U) (q j))).symm
  rw [Finset.sum_congr rfl (fun q _ => by rw [h q])]
  rw [sum_pi_prod m k (fun j a => if zVal m (lagClass k j U) a ≠ 0 then (1 : ℚ) else 0)]
  unfold rotNZ baseNZ
  rfl

lemma rotE_eq_sum (m : Fin 16 → Fin 8) (k : ℕ) [NeZero k] (U : Finset ℕ) :
    (∑ q : RotSt m k, rotPi m k q * rotZ m k U q) = rotE m k U := by
  unfold rotZ rotE baseE
  rw [← sum_pi_prod m k (fun j a => zVal m (lagClass k j U) a)]

lemma rotLaw_one (m : Fin 16 → Fin 8) (k : ℕ) [NeZero k] (U : Finset ℕ) :
    rotLaw m k U 1 = (rotNZ m k U + rotE m k U) / 2 := by
  unfold rotLaw
  have h : ∀ q : RotSt m k, rotPi m k q * (if rotZ m k U q = 1 then (1 : ℚ) else 0)
      = (rotPi m k q * (if rotZ m k U q ≠ 0 then 1 else 0)
          + rotPi m k q * rotZ m k U q) / 2 := by
    intro q
    have hz := rotZ_pm_or_zero m k U q
    rcases hz with h1 | h1 | h1 <;> rw [h1] <;> norm_num
  rw [Finset.sum_congr rfl (fun q _ => h q), ← Finset.sum_div, Finset.sum_add_distrib,
    rotNZ_eq_sum, rotE_eq_sum]

lemma rotLaw_neg (m : Fin 16 → Fin 8) (k : ℕ) [NeZero k] (U : Finset ℕ) :
    rotLaw m k U (-1) = (rotNZ m k U - rotE m k U) / 2 := by
  unfold rotLaw
  have h : ∀ q : RotSt m k, rotPi m k q * (if rotZ m k U q = -1 then (1 : ℚ) else 0)
      = (rotPi m k q * (if rotZ m k U q ≠ 0 then 1 else 0)
          - rotPi m k q * rotZ m k U q) / 2 := by
    intro q
    have hz := rotZ_pm_or_zero m k U q
    rcases hz with h1 | h1 | h1 <;> rw [h1] <;> norm_num
  rw [Finset.sum_congr rfl (fun q _ => h q), ← Finset.sum_div, Finset.sum_sub_distrib,
    rotNZ_eq_sum, rotE_eq_sum]

lemma rotLaw_zero (m : Fin 16 → Fin 8) (k : ℕ) [NeZero k] (U : Finset ℕ)
    (hsum : (∑ q : RotSt m k, rotPi m k q) = 1) :
    rotLaw m k U 0 = 1 - rotNZ m k U := by
  unfold rotLaw
  have h : ∀ q : RotSt m k, rotPi m k q * (if rotZ m k U q = 0 then (1 : ℚ) else 0)
      = rotPi m k q - rotPi m k q * (if rotZ m k U q ≠ 0 then 1 else 0) := by
    intro q
    have hz := rotZ_pm_or_zero m k U q
    rcases hz with h1 | h1 | h1 <;> rw [h1] <;> norm_num
  rw [Finset.sum_congr rfl (fun q _ => h q), Finset.sum_sub_distrib, hsum, rotNZ_eq_sum]

lemma rotLaw_other (m : Fin 16 → Fin 8) (k : ℕ) [NeZero k] (U : Finset ℕ) (v : ℚ)
    (hv1 : v ≠ 1) (hvm : v ≠ -1) (hv0 : v ≠ 0) :
    rotLaw m k U v = 0 := by
  unfold rotLaw
  apply Finset.sum_eq_zero
  intro q _
  have hz := rotZ_pm_or_zero m k U q
  rcases hz with h1 | h1 | h1 <;> rw [h1]
  · rw [if_neg (fun h : (1 : ℚ) = v => hv1 h.symm)]; simp
  · rw [if_neg (fun h : (-1 : ℚ) = v => hvm h.symm)]; simp
  · rw [if_neg (fun h : (0 : ℚ) = v => hv0 h.symm)]; simp

/-- **全部有限正滞后集逐项同律**：`Z_U` 在 `A_k,B_k` 下分布相同（`∀U`；含空集）。 -/
theorem rotLaw_eq (k : ℕ) [NeZero k] (U : Finset ℕ) (v : ℚ) :
    rotLaw maskA k U v = rotLaw maskB k U v := by
  have hNZ : rotNZ maskA k U = rotNZ maskB k U := by
    unfold rotNZ
    apply Finset.prod_congr rfl
    intro j _
    exact baseNZ_eq (lagClass k j U)
  have hE : rotE maskA k U = rotE maskB k U := by
    unfold rotE
    apply Finset.prod_congr rfl
    intro j _
    exact baseE_eq (lagClass k j U)
  have hA : (∑ q : RotSt maskA k, rotPi maskA k q) = 1 := rotPi_sum_A' k
  have hB : (∑ q : RotSt maskB k, rotPi maskB k q) = 1 := rotPi_sum_B' k
  by_cases hv1 : v = 1
  · subst hv1
    rw [rotLaw_one maskA, rotLaw_one maskB, hNZ, hE]
  · by_cases hvm : v = -1
    · subst hvm
      rw [rotLaw_neg maskA, rotLaw_neg maskB, hNZ, hE]
    · by_cases hv0 : v = 0
      · subst hv0
        rw [rotLaw_zero maskA k U hA, rotLaw_zero maskB k U hB, hNZ]
      · rw [rotLaw_other maskA k U v hv1 hvm hv0, rotLaw_other maskB k U v hv1 hvm hv0]

/-! ## 八、负对照：子流 Gram 非对角元 -/

/-- 旋转机的 Gram 元：子流 `j = 0` 提升 `U = {1+4k}`、`V = {1, 1+4k}`。 -/
def rotGram (m : Fin 16 → Fin 8) (k : ℕ) [NeZero k] : ℚ :=
  ∑ q : RotSt m k, rotPi m k q * (rotZ m k {1 + 4 * k} q * rotZ m k {1, 1 + 4 * k} q)

lemma lagClass_single_sixteen (k : ℕ) [NeZero k] (j : Fin k) :
    lagClass k j {1 + 4 * k} = if j.val = 0 then {5} else ∅ := by
  ext ell
  rw [mem_lagClass_iff]
  by_cases hj : j.val = 0
  · simp only [hj, if_true]
    constructor
    · rintro ⟨m, hm, hm1, hres, hell⟩
      rw [Finset.mem_singleton] at hm
      subst hm
      have hres0 : (1 + 4 * k - 1) % k = 0 := by
        rw [show 1 + 4 * k - 1 = 4 * k by omega, Nat.mul_mod_left]
      rw [hres0] at hres
      have hquot : (1 + 4 * k - 1) / k = 4 := by
        rw [show 1 + 4 * k - 1 = 4 * k by omega,
          Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (NeZero.ne k))]
      rw [hquot] at hell
      rw [Finset.mem_singleton]
      omega
    · intro hell
      rw [Finset.mem_singleton] at hell
      subst hell
      refine ⟨1 + 4 * k, Finset.mem_singleton_self _, by omega, ?_, ?_⟩
      · rw [show 1 + 4 * k - 1 = 4 * k by omega, Nat.mul_mod_left]
      · rw [show 1 + 4 * k - 1 = 4 * k by omega,
          Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (NeZero.ne k))]
  · simp only [hj, if_false]
    rw [show (ell ∈ (∅ : Finset ℕ)) ↔ False from by simp, iff_false]
    rintro ⟨m, hm, hm1, hres, hell⟩
    rw [Finset.mem_singleton] at hm
    subst hm
    have hres0 : (1 + 4 * k - 1) % k = 0 := by
      rw [show 1 + 4 * k - 1 = 4 * k by omega, Nat.mul_mod_left]
    rw [hres0] at hres
    exact hj hres.symm

lemma lagClass_single_one (k : ℕ) [NeZero k] (j : Fin k) :
    lagClass k j {1} = if j.val = 0 then {1} else ∅ := by
  ext ell
  rw [mem_lagClass_iff]
  by_cases hj : j.val = 0
  · simp only [hj, if_true]
    constructor
    · rintro ⟨m, hm, hm1, hres, hell⟩
      rw [Finset.mem_singleton] at hm
      subst hm
      have hres0 : (1 - 1) % k = 0 := by simp
      rw [hres0] at hres
      have hquot : (1 - 1) / k = 0 := by simp
      rw [hquot] at hell
      rw [Finset.mem_singleton]
      omega
    · intro hell
      rw [Finset.mem_singleton] at hell
      subst hell
      refine ⟨1, Finset.mem_singleton_self _, by omega, ?_, ?_⟩
      · simp [hj]
      · simp
  · simp only [hj, if_false]
    rw [show (ell ∈ (∅ : Finset ℕ)) ↔ False from by simp, iff_false]
    rintro ⟨m, hm, hm1, hres, hell⟩
    rw [Finset.mem_singleton] at hm
    subst hm
    have hres0 : (1 - 1) % k = 0 := by simp
    rw [hres0] at hres
    exact hj hres.symm

lemma lagClass_pair (k : ℕ) [NeZero k] (j : Fin k) :
    lagClass k j {1, 1 + 4 * k} = if j.val = 0 then {1, 5} else ∅ := by
  ext ell
  rw [mem_lagClass_iff]
  by_cases hj : j.val = 0
  · simp only [hj, if_true]
    constructor
    · rintro ⟨m, hm, hm1, hres, hell⟩
      rw [Finset.mem_insert, Finset.mem_singleton] at hm
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hm with rfl | rfl
      · left
        have hquot : (1 - 1) / k = 0 := by simp
        rw [hquot] at hell
        omega
      · right
        have hres0 : (1 + 4 * k - 1) % k = 0 := by
          rw [show 1 + 4 * k - 1 = 4 * k by omega, Nat.mul_mod_left]
        rw [hres0] at hres
        have hquot : (1 + 4 * k - 1) / k = 4 := by
          rw [show 1 + 4 * k - 1 = 4 * k by omega,
            Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (NeZero.ne k))]
        rw [hquot] at hell
        omega
    · intro hell
      rw [Finset.mem_insert, Finset.mem_singleton] at hell
      rcases hell with hell | hell
      · subst hell
        refine ⟨1, by simp, by omega, ?_, ?_⟩
        · simp [hj]
        · simp
      · subst hell
        refine ⟨1 + 4 * k, by simp, by omega, ?_, ?_⟩
        · rw [show 1 + 4 * k - 1 = 4 * k by omega, Nat.mul_mod_left]
        · rw [show 1 + 4 * k - 1 = 4 * k by omega,
            Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (NeZero.ne k))]
  · simp only [hj, if_false]
    rw [show (ell ∈ (∅ : Finset ℕ)) ↔ False from by simp, iff_false]
    rintro ⟨m, hm, hm1, hres, hell⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · have hres0 : (1 - 1) % k = 0 := by simp
      rw [hres0] at hres
      exact hj hres.symm
    · have hres0 : (1 + 4 * k - 1) % k = 0 := by
        rw [show 1 + 4 * k - 1 = 4 * k by omega, Nat.mul_mod_left]
      rw [hres0] at hres
      exact hj hres.symm

lemma rotZ_lift_five (m : Fin 16 → Fin 8) (k : ℕ) [NeZero k] (q : RotSt m k) :
    rotZ m k {1 + 4 * k} q = zVal m {5} (q 0) := by
  unfold rotZ
  rw [Fintype.prod_eq_single (0 : Fin k)]
  · rw [lagClass_single_sixteen k 0]
    simp
  · intro j hj
    rw [lagClass_single_sixteen k j]
    have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [hj0, zVal_empty]

lemma rotZ_lift_fifteen (m : Fin 16 → Fin 8) (k : ℕ) [NeZero k] (q : RotSt m k) :
    rotZ m k {1, 1 + 4 * k} q = zVal m {1, 5} (q 0) := by
  unfold rotZ
  rw [Fintype.prod_eq_single (0 : Fin k)]
  · rw [lagClass_pair k 0]
    simp
  · intro j hj
    rw [lagClass_pair k j]
    have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [hj0, zVal_empty]

/-- 坐标 0 边缘化：只依赖 `q 0` 的期望等于基机期望。 -/
lemma sum_pi_coord0 (m : Fin 16 → Fin 8) (k : ℕ) [NeZero k]
    (hsum : (∑ a : SpecSt m, specPi m a) = 1) (h : SpecSt m → ℚ) :
    (∑ q : RotSt m k, rotPi m k q * h (q 0))
      = ∑ a : SpecSt m, specPi m a * h a := by
  have hprod := sum_pi_prod m k (fun j a => if j = 0 then h a else 1)
  -- rewrite LHS as sum_pi_prod with product
  have hL : (∑ q : RotSt m k, rotPi m k q * h (q 0))
      = ∑ q : RotSt m k, rotPi m k q * (∏ j : Fin k, (if j = 0 then h (q j) else 1)) := by
    apply Finset.sum_congr rfl
    intro q _
    congr 1
    rw [Fintype.prod_eq_single (0 : Fin k)]
    · simp
    · intro j hj; simp [hj]
  rw [hL, hprod]
  rw [Fintype.prod_eq_single (0 : Fin k)]
  · simp
  · intro j hj
    have h1 : (∑ a : SpecSt m, specPi m a * (if j = 0 then h a else (1 : ℚ))) = 1 := by
      have : ∀ a, specPi m a * (if j = 0 then h a else (1 : ℚ)) = specPi m a := by
        intro a; rw [if_neg hj, mul_one]
      rw [Finset.sum_congr rfl (fun a _ => this a)]
      exact hsum
    exact h1

/-- **子流 Gram 负对照**：提升后 `E[Z_U Z_V]` 仍为 `1/8`（甲）与 `0`（乙）。 -/
theorem rotGram_eq_gramZ (k : ℕ) [NeZero k] (m : Fin 16 → Fin 8)
    (hsum : (∑ a : SpecSt m, specPi m a) = 1) :
    rotGram m k = gramZ m ({5} : Finset ℕ) ({1, 5} : Finset ℕ) := by
  have hfun : ∀ q : RotSt m k,
      rotPi m k q * (rotZ m k {1 + 4 * k} q * rotZ m k {1, 1 + 4 * k} q)
        = rotPi m k q * (zVal m {5} (q 0) * zVal m {1, 5} (q 0)) := by
    intro q
    rw [rotZ_lift_five, rotZ_lift_fifteen]
  unfold rotGram gramZ
  rw [Finset.sum_congr rfl (fun q _ => hfun q)]
  exact sum_pi_coord0 m k hsum (fun a => zVal m {5} a * zVal m {1, 5} a)

/-- **Gram 负对照**：子流提升后 `rotGram maskA = 1/8`、`rotGram maskB = 0`。 -/
theorem rotGram_separation (k : ℕ) [NeZero k] :
    rotGram maskA k = 1 / 8 ∧ rotGram maskB k = 0 := by
  have hA := rotGram_eq_gramZ k maskA spec40_pi_sum_A
  have hB := rotGram_eq_gramZ k maskB spec40_pi_sum_B
  have hg := spec40_gram_offdiag
  rw [hA, hB, hg.1, hg.2]
  exact ⟨rfl, rfl⟩

end MathlibEnv.V6R23


