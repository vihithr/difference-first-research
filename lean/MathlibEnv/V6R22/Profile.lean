/-
# MathlibEnv.V6R22.Profile

R22（题书 22 号）P0 核心 `profile` 组：202 位固定块机的**读头**、带符号流递推与得分求和。

* 读头 `g m q`（`m ≥ 1`；`m = 0` 不使用，置零）：
  - `m ≤ j`：读前缀位 `m-1` 的符号（`g_m = 2·bit_{m-1}(w) - 1`），即 `X_m`；
  - `m > j`：令 `s = m - j`，`slot = (s-1)/15`，`index = (s-1)%15`；`slot ≥ 17` 时为零，
    否则 `g_m = (7/8) · signCoord (decode (a slot)) (14 - index)`（坐标 `15 - index`，1-based）。
* `h1`：`QU step0 step1 pi = pi · g 1`；
* `hstep`：`QAdvance step0 step1 (pi · g m) = pi · g (m+1)`（`m ≥ 1`）；
* `sum_sq_per_state`：逐状态前 269 项平方和 `= j + 255·49/64`；
* `sum_lam_eq` / `sum_lam_gt`：前 269 项总和 `= 12943/64 > 202`；
* `g_zero`：`m > 269` 时读头恒为零。

证明路线（INTERFACES §3.3、NOTE §2.2）：正相位 `j > 0` 用唯一前驱 `(a, (j-1, w/2))`；
封块目标 `j = 0` 把前驱 `p = sealPre a W old` 换元成 `(W : Word15, old : Fin 2048)`，
用 `Code15.sum_fiber_sign`、`sum_fiber_one`、`sum_sign_decode` 求纤维和。
字面约定与 `Queue.lean`、`Code15.lean` 一致。
-/
import Mathlib
import MathlibEnv.V6R22.LagBridge
import MathlibEnv.V6R22.Code15
import MathlibEnv.V6R22.Queue

set_option linter.unusedSectionVars false

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R22

open MathlibEnv.V6R22 (Q step0 step1 pi R22 eQ)

namespace Profile

/-! ## 一、读头 `g` 的定义 -/

/-- `m > j` 时读队列槽位：`s = m - j`；`slot = (s-1)/15`，`index = (s-1)%15`；
`slot ≥ 17` 时为零，否则 `(7/8) · signCoord (decode (a slot)) (14 - index)`。 -/
def gQueue (a : Queue) (s : ℕ) : ℚ :=
  if hs : 17 ≤ (s - 1) / 15 then 0
  else
    (7 / 8) * signCoord (decode (a ⟨(s - 1) / 15, by omega⟩))
      ⟨14 - (s - 1) % 15, by
        have h := Nat.mod_lt (s - 1) (show 0 < 15 by norm_num)
        omega⟩

/-- 读头 `g m q`：`m = 0` 不使用（置零）；`m ≤ j` 读前缀位 `m-1` 的符号；
`m > j` 交给 `gQueue`。 -/
def g (m : ℕ) (q : Q) : ℚ :=
  if h0 : m = 0 then 0
  else if hj : m ≤ q.2.1.val then
    (if (q.2.2.val / 2 ^ (m - 1)) % 2 = 1 then (1 : ℚ) else -1)
  else
    gQueue q.1 (m - q.2.1.val)

/-! ## 二、`g` 的展开引理 -/

theorem g_of_le_q (q : Q) {m : ℕ} (hm0 : 1 ≤ m) (hmj : m ≤ q.2.1.val) :
    g m q = if (q.2.2.val / 2 ^ (m - 1)) % 2 = 1 then (1 : ℚ) else -1 := by
  unfold g
  rw [dif_neg (show ¬ m = 0 by omega), dif_pos hmj]

theorem g_of_gt_q (q : Q) {m : ℕ} (hmj : q.2.1.val < m) :
    g m q = gQueue q.1 (m - q.2.1.val) := by
  unfold g
  rw [dif_neg (show ¬ m = 0 by omega), dif_neg (show ¬ m ≤ q.2.1.val by omega)]

theorem g_of_le {a : Queue} {j : Fin 15} {w : Fin (2 ^ j.val)} {m : ℕ}
    (hm0 : 1 ≤ m) (hmj : m ≤ j.val) :
    g m (a, ⟨j, w⟩) = if (w.val / 2 ^ (m - 1)) % 2 = 1 then (1 : ℚ) else -1 := by
  have h := g_of_le_q (a, ⟨j, w⟩) (m := m) hm0 (by simpa using hmj)
  simpa using h

theorem g_of_gt {a : Queue} {j : Fin 15} {w : Fin (2 ^ j.val)} {m : ℕ} (hmj : j.val < m) :
    g m (a, ⟨j, w⟩) = gQueue a (m - j.val) := by
  have h := g_of_gt_q (a, ⟨j, w⟩) (m := m) (by simpa using hmj)
  simpa using h

theorem gQueue_of_ge {a : Queue} {s : ℕ} (hs : 17 ≤ (s - 1) / 15) : gQueue a s = 0 := by
  unfold gQueue
  rw [dif_pos hs]

theorem gQueue_of_lt {a : Queue} {s : ℕ} (hs : (s - 1) / 15 < 17) :
    gQueue a s =
      (7 / 8) * signCoord (decode (a ⟨(s - 1) / 15, by omega⟩))
        ⟨14 - (s - 1) % 15, by
          have h := Nat.mod_lt (s - 1) (show 0 < 15 by norm_num); omega⟩ := by
  unfold gQueue
  rw [dif_neg (show ¬ 17 ≤ (s - 1) / 15 by omega)]

/-! ## 三、15 的除法与取模算术 -/

theorem div15_sub15 {m : ℕ} (h15 : 15 ≤ m) : (m - 15) / 15 + 1 = m / 15 := by
  have hm : m = 15 * (m / 15) + m % 15 := (Nat.div_add_mod m 15).symm
  have hq : 1 ≤ m / 15 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 15)]
    omega
  have hr : m % 15 < 15 := Nat.mod_lt m (by norm_num)
  have hm' : m - 15 = 15 * (m / 15 - 1) + m % 15 := by omega
  rw [hm', Nat.mul_add_div (by norm_num : 0 < 15), Nat.div_eq_of_lt hr]
  omega

theorem mod15_sub15 {m : ℕ} (h15 : 15 ≤ m) : (m - 15) % 15 = m % 15 := by
  have hm : m = 15 * (m / 15) + m % 15 := (Nat.div_add_mod m 15).symm
  have hq : 1 ≤ m / 15 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 15)]
    omega
  have hr : m % 15 < 15 := Nat.mod_lt m (by norm_num)
  have hm' : m - 15 = 15 * (m / 15 - 1) + m % 15 := by omega
  rw [hm', Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

theorem div15_lt17_of_le254 {m : ℕ} (h15 : 15 ≤ m) (h254 : m ≤ 254) :
    (m - 15) / 15 < 17 := by
  rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 15)]
  omega

theorem div15_lt17_of_le254' {m : ℕ} (h254 : m ≤ 254) : m / 15 < 17 := by
  rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 15)]
  omega

theorem div15_eq16_of_between {m : ℕ} (h255 : 255 ≤ m) (h269 : m ≤ 269) :
    (m - 15) / 15 = 16 := by
  have h1 : m - 15 = m - 15 := rfl
  exact Nat.div_eq_of_lt_le (n := 15) (k := 16) (m := m - 15) (by omega) (by omega)

theorem le_div15_of_ge255 {m : ℕ} (h255 : 255 ≤ m) : 17 ≤ m / 15 := by
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 15)]
  omega

theorem le_div15_of_ge270 {m : ℕ} (h270 : 270 ≤ m) : 17 ≤ (m - 15) / 15 := by
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 15)]
  omega

/-! ## 四、前缀位与坐标符号的对应 -/

/-- 字 `W` 的坐标 `14 - m`（`m ≤ 14`）的符号 = 位 `m` 的符号。 -/
theorem signCoord_eq_of_bit (W : Word15) {m : ℕ} (hm : m ≤ 14) :
    signCoord W ⟨14 - m, by omega⟩ =
      if (W.val / 2 ^ m) % 2 = 1 then (1 : ℚ) else -1 := by
  rw [signCoord, coord_eq_div_mod]
  have hc : 14 - (⟨14 - m, by omega⟩ : Fin 15).val = m := by simp; omega
  rw [hc]
  by_cases hb : (W.val / 2 ^ m) % 2 = 1
  · simp [hb]
  · simp [hb]

/-- 低位为 1 与低位为 0 的指示差 = 坐标 15 的符号（`signCoord W 14`）。 -/
theorem ite_parity_sub (W : Word15) :
    (if W.val % 2 = bitNat true then (1 : ℚ) else 0) -
      (if W.val % 2 = bitNat false then (1 : ℚ) else 0) = signCoord W (14 : Fin 15) := by
  rw [signCoord, coord_eq_div_mod]
  have hc : 14 - (14 : Fin 15).val = 0 := rfl
  rw [hc, pow_zero, Nat.div_one]
  rcases Nat.mod_two_eq_zero_or_one W.val with h | h <;> simp [bitNat, h]

/-! ## 五、平方与逐状态求和用的读头事实 -/

theorem g_sq_of_le {a : Queue} {j : Fin 15} {w : Fin (2 ^ j.val)} {m : ℕ}
    (hm0 : 1 ≤ m) (hmj : m ≤ j.val) :
    (g m (a, ⟨j, w⟩)) ^ 2 = 1 := by
  rw [g_of_le hm0 hmj]
  split_ifs <;> norm_num

theorem g_sq_of_gt_slot_lt {a : Queue} {j : Fin 15} {w : Fin (2 ^ j.val)} {m : ℕ}
    (hmj : j.val < m) (hs : (m - j.val - 1) / 15 < 17) :
    (g m (a, ⟨j, w⟩)) ^ 2 = 49 / 64 := by
  rw [g_of_gt (m := m) hmj, gQueue_of_lt (s := m - j.val) hs]
  have hsign :
      (signCoord (decode (a ⟨(m - j.val - 1) / 15, by omega⟩))
        ⟨14 - (m - j.val - 1) % 15, by
          have h := Nat.mod_lt (m - j.val - 1) (show 0 < 15 by norm_num); omega⟩) ^ 2 = 1 := by
    unfold signCoord
    split_ifs <;> norm_num
  rw [mul_pow, hsign]
  norm_num

/-! ## 六、正相位：`j > 0` 的读头平移 -/

/-- 正相位前驱 `(a, predPrefix j w)` 与目标 `(a, ⟨j, w⟩)` 的读头差一位：`g_m(pred) = g_{m+1}(target)`。 -/
theorem g_predPrefix {a : Queue} {j : Fin 15} {w : Fin (2 ^ j.val)} (hj : 0 < j.val)
    {m : ℕ} (hm0 : 1 ≤ m) :
    g m (a, predPrefix j w) = g (m + 1) (a, ⟨j, w⟩) := by
  have hjv : (predPrefix j w).1.val = j.val - 1 := rfl
  have hwv : (predPrefix j w).2.val = w.val / 2 := rfl
  by_cases h1 : m ≤ j.val - 1
  · rw [g_of_le_q (a, predPrefix j w) hm0 (by
      show m ≤ (predPrefix j w).1.val
      rw [hjv]; exact h1)]
    rw [g_of_le_q (a, ⟨j, w⟩) (m := m + 1) (by omega) (by show m + 1 ≤ j.val; omega)]
    rw [hwv]
    have hdiv : w.val / 2 / 2 ^ (m - 1) = w.val / 2 ^ m := by
      rw [Nat.div_div_eq_div_mul]
      congr 1
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hm0]
    rw [hdiv]
    rfl
  · by_cases h2 : m ≤ j.val
    · have hmeq : m = j.val := by omega
      rw [g_of_gt_q (a, predPrefix j w) (m := m) (by
        show (predPrefix j w).1.val < m
        rw [hjv]; omega)]
      rw [g_of_gt_q (a, ⟨j, w⟩) (m := m + 1) (by show j.val < m + 1; omega)]
      rw [hjv, hmeq]
      have e1 : j.val - (j.val - 1) = 1 := by omega
      have e2 : j.val + 1 - j.val = 1 := by omega
      rw [e1, e2]
    · rw [g_of_gt_q (a, predPrefix j w) (m := m) (by
        show (predPrefix j w).1.val < m
        rw [hjv]; omega)]
      rw [g_of_gt_q (a, ⟨j, w⟩) (m := m + 1) (by show j.val < m + 1; omega)]
      rw [hjv]
      have e : m - (j.val - 1) = m + 1 - j.val := by omega
      rw [e]

/-! ## 七、封块前驱 `sealPre` -/

/-- 封块目标 `(a, emptyPrefix)` 的前驱：新标签 `labelOf W`、旧前缀 `halfWord W`、
被丢弃的最老标签 `old`；其余队列格由 `a` 右移一格。 -/
def sealPre (a : Queue) (W : Word15) (old : Fin 2048) : Q :=
  (fun k : Fin 17 => if h : k.val = 16 then old else a ⟨k.val + 1, by omega⟩,
   (⟨(14 : Fin 15), halfWord W⟩ : Prefix))

@[simp] theorem sealPre_prefix_val (a : Queue) (W : Word15) (old : Fin 2048) :
    (sealPre a W old).2.1.val = 14 := rfl

@[simp] theorem sealPre_prefix_w_val (a : Queue) (W : Word15) (old : Fin 2048) :
    (sealPre a W old).2.2.val = W.val / 2 := rfl

@[simp] theorem sealPre_queue_apply (a : Queue) (W : Word15) (old : Fin 2048) (k : Fin 17) :
    (sealPre a W old).1 k = if h : k.val = 16 then old else a ⟨k.val + 1, by omega⟩ := rfl

/-- 封块前驱的低位情形（`1 ≤ m ≤ 14`）：读旧前缀的第 `m-1` 位 = `W` 的坐标 `14 - m`。 -/
theorem g_sealPre_low {a : Queue} {W : Word15} {old : Fin 2048} {m : ℕ}
    (hm0 : 1 ≤ m) (hm14 : m ≤ 14) :
    g m (sealPre a W old) = signCoord W ⟨14 - m, by omega⟩ := by
  have hmj : m ≤ (sealPre a W old).2.1.val := by rw [sealPre_prefix_val]; exact hm14
  rw [g_of_le_q (sealPre a W old) hm0 hmj]
  rw [sealPre_prefix_w_val]
  have hdiv : W.val / 2 / 2 ^ (m - 1) = W.val / 2 ^ m := by
    rw [Nat.div_div_eq_div_mul]
    congr 1
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hm0]
  rw [hdiv, signCoord_eq_of_bit W hm14]

/-- 封块前驱的中间情形（`15 ≤ m ≤ 254`）：`g_m(p) = g_{m+1}(q)` 逐点成立。 -/
theorem g_sealPre_mid {a : Queue} {W : Word15} {old : Fin 2048} {m : ℕ}
    (h15 : 15 ≤ m) (h254 : m ≤ 254) :
    g m (sealPre a W old) = g (m + 1) (a, emptyPrefix) := by
  rw [g_of_gt_q (sealPre a W old) (m := m) (by rw [sealPre_prefix_val]; omega)]
  rw [g_of_gt_q (a, emptyPrefix) (m := m + 1) (by show (0 : ℕ) < m + 1; omega)]
  rw [sealPre_prefix_val]
  change gQueue (sealPre a W old).1 (m - 14) = gQueue a (m + 1)
  have hlt1 : (m - 14 - 1) / 15 < 17 := by
    have h1 : m - 14 - 1 = m - 15 := by omega
    rw [h1]; exact div15_lt17_of_le254 h15 h254
  have hlt2 : (m + 1 - 1) / 15 < 17 := by
    have h1 : m + 1 - 1 = m := by omega
    rw [h1]; exact div15_lt17_of_le254' h254
  rw [gQueue_of_lt (s := m - 14) hlt1, gQueue_of_lt (s := m + 1) hlt2]
  have hslot : (m - 14 - 1) / 15 + 1 = (m + 1 - 1) / 15 := by
    have h1 : m - 14 - 1 = m - 15 := by omega
    have h2 : m + 1 - 1 = m := by omega
    rw [h1, h2]; exact div15_sub15 h15
  have hmod : (m - 14 - 1) % 15 = (m + 1 - 1) % 15 := by
    have h1 : m - 14 - 1 = m - 15 := by omega
    have h2 : m + 1 - 1 = m := by omega
    rw [h1, h2]; exact mod15_sub15 h15
  have hne : (m - 14 - 1) / 15 ≠ 16 := by omega
  have hqeq : (sealPre a W old).1 ⟨(m - 14 - 1) / 15, by omega⟩ =
      a ⟨(m + 1 - 1) / 15, by omega⟩ := by
    rw [sealPre_queue_apply]
    simp only [Fin.val_mk]
    rw [dif_neg hne]
    congr 1
    apply Fin.ext
    exact hslot
  rw [hqeq]
  simp only [hmod]

/-- 封块前驱的高位情形（`255 ≤ m ≤ 269`）：`g_m(p)` 读被丢弃的最老标签 `old` 的坐标。 -/
theorem g_sealPre_high {a : Queue} {W : Word15} {old : Fin 2048} {m : ℕ}
    (h255 : 255 ≤ m) (h269 : m ≤ 269) :
    g m (sealPre a W old) =
      (7 / 8) * signCoord (decode old) ⟨14 - (m - 14 - 1) % 15, by
        have h := Nat.mod_lt (m - 14 - 1) (show 0 < 15 by norm_num); omega⟩ := by
  rw [g_of_gt_q (sealPre a W old) (m := m) (by rw [sealPre_prefix_val]; omega)]
  rw [sealPre_prefix_val]
  have hslice : (m - 14 - 1) / 15 = 16 := by
    have h1 : m - 14 - 1 = m - 15 := by omega
    rw [h1]; exact div15_eq16_of_between h255 h269
  rw [gQueue_of_lt (s := m - 14) (by rw [hslice]; omega)]
  have hq : (sealPre a W old).1 ⟨(m - 14 - 1) / 15, by omega⟩ = old := by
    rw [sealPre_queue_apply]
    simp [hslice]
  rw [hq]

/-- 封块前驱的尾部（`m ≥ 270`）：读头为零。 -/
theorem g_sealPre_gt {a : Queue} {W : Word15} {old : Fin 2048} {m : ℕ} (h270 : 270 ≤ m) :
    g m (sealPre a W old) = 0 := by
  rw [g_of_gt_q (sealPre a W old) (m := m) (by rw [sealPre_prefix_val]; omega)]
  rw [sealPre_prefix_val]
  apply gQueue_of_ge
  exact le_div15_of_ge270 h270

/-- 空前缀目标 `(a, emptyPrefix)` 的 `g_1`：读队列第 0 格的坐标 15。 -/
theorem g_emptyPrefix_one (a : Queue) :
    g 1 (a, emptyPrefix) = (7 / 8) * signCoord (decode (a 0)) (14 : Fin 15) := by
  rw [g_of_gt_q (a, emptyPrefix) (m := 1) (by show (0 : ℕ) < 1; omega)]
  show gQueue a (1 - (0 : ℕ)) = _
  rw [Nat.sub_zero]
  have hlt : (1 - 1) / 15 < 17 := by norm_num
  rw [gQueue_of_lt (s := 1) hlt]
  norm_num

/-- 空前缀目标在 `2 ≤ m+1 ≤ 15` 时的读头：读到队列第 0 格的坐标 `14 - m`。 -/
theorem g_emptyPrefix_of_le15 {a : Queue} {m : ℕ} (hm1 : 1 ≤ m) (hm14 : m ≤ 14) :
    g (m + 1) (a, emptyPrefix) =
      (7 / 8) * signCoord (decode (a 0)) ⟨14 - m, by omega⟩ := by
  rw [g_of_gt_q (a, emptyPrefix) (m := m + 1) (by show (0 : ℕ) < m + 1; omega)]
  show gQueue a (m + 1 - (0 : ℕ)) = _
  rw [Nat.sub_zero]
  have hlt : (m + 1 - 1) / 15 < 17 := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 15)]
    omega
  rw [gQueue_of_lt (s := m + 1) hlt]
  have h1 : m + 1 - 1 = m := by omega
  simp only [h1, Nat.div_eq_of_lt (a := m) (b := 15) (by omega),
    Nat.mod_eq_of_lt (a := m) (b := 15) (by omega)]
  rfl

/-- 空前缀目标在 `m ≥ 256` 时读头为零。 -/
theorem g_emptyPrefix_ge256 {a : Queue} {m : ℕ} (h256 : 256 ≤ m) :
    g m (a, emptyPrefix) = 0 := by
  rw [g_of_gt_q (a, emptyPrefix) (m := m) (by show (0 : ℕ) < m; omega)]
  show gQueue a (m - (0 : ℕ)) = 0
  rw [Nat.sub_zero]
  apply gQueue_of_ge
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 15)]
  omega

/-- `m > 269` 时任意状态的读头为零。 -/
theorem g_eq_zero_of_gt269 {q : Q} {m : ℕ} (hm : 269 < m) : g m q = 0 := by
  obtain ⟨a, j, w⟩ := q
  rw [g_of_gt (a := a) (j := j) (w := w) (m := m) (by have := j.isLt; omega)]
  apply gQueue_of_ge
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 15)]
  have := j.isLt
  omega

/-! ## 八、封块前驱的换元与纤维和 -/

/-- 固定新标签 `x`，满足 `shift x a' = a` 的前驱队列 `a'` 恰为 `Fin.snoc (Fin.tail a) old`。 -/
theorem sum_queue_shift_apply (x : Fin 2048) (a : Queue) (H : Queue → ℚ) :
    (∑ a' : Queue, if shift x a' = a then H a' else 0)
      = if x = a 0 then ∑ old : Fin 2048, H (Fin.snoc (Fin.tail a) old) else 0 := by
  rw [sum_queue_eq (fun a' : Queue => if shift x a' = a then H a' else 0)]
  have hinner : ∀ old : Fin 2048,
      (∑ g : Fin 16 → Fin 2048,
          if shift x (Fin.snoc g old) = a then H (Fin.snoc g old) else 0)
        = if x = a 0 then H (Fin.snoc (Fin.tail a) old) else 0 := by
    intro old
    simp only [shift_snoc]
    by_cases hx : x = a 0
    · rw [if_pos hx]
      have hg : ∀ g : Fin 16 → Fin 2048, (Fin.cons x g = a) ↔ g = Fin.tail a := by
        intro g
        constructor
        · intro h
          funext k
          have hk := congrFun h k.succ
          exact hk
        · intro h
          rw [h, hx]
          exact Fin.cons_self_tail a
      rw [Fintype.sum_eq_single (Fin.tail a)]
      · have hcons : Fin.cons x (Fin.tail a) = a := by rw [hx]; exact Fin.cons_self_tail a
        simp [hcons]
      · intro g hg'
        have hne : Fin.cons x g ≠ a := fun h => hg' ((hg g).1 h)
        simp [hne]
    · rw [if_neg hx]
      have hne : ∀ g : Fin 16 → Fin 2048, Fin.cons x g ≠ a := by
        intro g h
        exact hx (by have h0 := congrFun h 0; simpa using h0)
      simp [hne]
  rw [Finset.sum_congr rfl (fun old _ => hinner old)]
  by_cases hx : x = a 0 <;> simp [hx]

/-- 封块前驱的队列就是 `Fin.snoc (Fin.tail a) old`。 -/
theorem sealPre_queue_eq (a : Queue) (W : Word15) (old : Fin 2048) :
    (sealPre a W old).1 = Fin.snoc (Fin.tail a) old := by
  funext k
  refine Fin.lastCases ?_ ?_ k
  · rw [Fin.snoc_last]
    simp [sealPre]
  · intro k'
    rw [Fin.snoc_castSucc]
    have hne : k'.val ≠ 16 := by omega
    show (if h : k'.val = 16 then old else a ⟨k'.val + 1, by omega⟩) = a k'.succ
    rw [dif_neg hne]
    rfl

theorem sealPre_eq (a : Queue) (W : Word15) (old : Fin 2048) :
    sealPre a W old =
      (Fin.snoc (Fin.tail a) old, (⟨(14 : Fin 15), halfWord W⟩ : Prefix)) := by
  apply Prod.ext
  · exact sealPre_queue_eq a W old
  · rfl

/-- 把 `QAdvance_seal_apply` 的 `(a', W)` 双和塌缩成纤维上的 `(W, old)` 和。 -/
theorem sum_seal_preimage (a : Queue) (f : Q → ℚ) :
    (∑ a' : Queue, ∑ W : Word15,
        if shift (labelOf W) a' = a then f (a', ⟨(14 : Fin 15), halfWord W⟩) else 0)
      = ∑ W : Word15, if labelOf W = a 0 then
          ∑ old : Fin 2048, f (sealPre a W old) else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun W _ => ?_)
  rw [sum_queue_shift_apply (labelOf W) a (fun a' => f (a', ⟨(14 : Fin 15), halfWord W⟩))]
  by_cases hW : labelOf W = a 0
  · simp only [hW, if_true]
    refine Finset.sum_congr rfl (fun old _ => ?_)
    exact congrArg f (sealPre_eq a W old).symm
  · simp [hW]

/-- 单支（固定输入位 `b`）的封块前驱换元：`w ↦ W = sealWord 14 w b` 遍历低位为 `bitNat b` 的字。 -/
theorem sum_fiber_parity (a0 : Fin 2048) (b : Bool) :
    (∑ W : Word15, if labelOf W = a0 ∧ W.val % 2 = bitNat b then (1 : ℚ) else 0)
      = ∑ w : Fin (2 ^ 14), if labelOf (sealWord (14 : Fin 15) w b) = a0 then (1 : ℚ) else 0 := by
  rw [← Fintype.sum_equiv pairWordEquiv
      (fun p : Fin (2 ^ 14) × Fin 2 =>
        if labelOf (pairWordEquiv p) = a0 ∧ (pairWordEquiv p).val % 2 = bitNat b then (1 : ℚ) else 0)
      (fun W : Word15 => if labelOf W = a0 ∧ W.val % 2 = bitNat b then (1 : ℚ) else 0)
      (fun p => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Fin.sum_univ_two]
  have h0 : pairWordEquiv (w, 0) = sealWord (14 : Fin 15) w false := (sealWord_14_false w).symm
  have h1 : pairWordEquiv (w, 1) = sealWord (14 : Fin 15) w true := (sealWord_14_true w).symm
  have hp0 : (pairWordEquiv (w, (0 : Fin 2))).val % 2 = 0 := by
    rw [pairWordEquiv_apply]; norm_num
  have hp1 : (pairWordEquiv (w, (1 : Fin 2))).val % 2 = 1 := by
    rw [pairWordEquiv_apply]; norm_num
  rw [hp0, hp1, h0, h1]
  cases b <;> simp [bitNat]

/-! ## 九、封块前驱的 `pi` 质量与系数 -/

/-- 封块前驱的平稳权（与 `W`、`old` 无关）。 -/
def sealMass : ℚ := 1 / (15 * 2048 ^ 17 * 2 ^ 14)

theorem pi_sealPre (a : Queue) (W : Word15) (old : Fin 2048) :
    pi (sealPre a W old) = sealMass := rfl

theorem pi_emptyPrefix (a : Queue) : pi (a, emptyPrefix) = 1 / (15 * 2048 ^ 17) := by
  unfold pi
  simp [emptyPrefix]

theorem sum_pi_sealPre (a : Queue) (W : Word15) :
    (∑ old : Fin 2048, pi (sealPre a W old)) = 2048 * sealMass := by
  rw [Finset.sum_congr rfl (fun old _ => pi_sealPre a W old)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem coef_low : (1 / 2 : ℚ) * (2048 * sealMass * 14) = (1 / (15 * 2048 ^ 17)) * (7 / 8) := by
  rw [sealMass]
  field_simp
  norm_num

theorem coef_mid : (1 / 2 : ℚ) * (16 * 2048 * sealMass) = 1 / (15 * 2048 ^ 17) := by
  rw [sealMass]
  field_simp
  norm_num

/-! ## 十、`h1`：一阶带符号流 `QU = pi · g 1` -/

/-- 正相位（`j > 0`）的 `QU`：唯一前驱 `(a, predPrefix j w)`，质量 `2π`，符号由最低位定。 -/
theorem QU_pos (a : Queue) {j : Fin 15} {w : Fin (2 ^ j.val)} (hj : 0 < j.val) :
    QU step0 step1 pi (a, ⟨j, w⟩) = pi (a, ⟨j, w⟩) * g 1 (a, ⟨j, w⟩) := by
  have hs0 : (∑ p : Q, if step0 p = (a, ⟨j, w⟩) then pi p else 0) =
      (∑ p : Q, if step p false = (a, ⟨j, w⟩) then pi p else 0) := rfl
  have hs1 : (∑ p : Q, if step1 p = (a, ⟨j, w⟩) then pi p else 0) =
      (∑ p : Q, if step p true = (a, ⟨j, w⟩) then pi p else 0) := rfl
  rw [QU_unfold, hs0, hs1, sum_step_preimage_pos hj false pi, sum_step_preimage_pos hj true pi]
  rw [g_of_le (m := 1) (a := a) (j := j) (w := w) (by norm_num) (by omega)]
  have hg : (if (w.val / 2 ^ (1 - 1)) % 2 = 1 then (1 : ℚ) else -1) =
      if w.val % 2 = 1 then (1 : ℚ) else -1 := by norm_num
  rw [hg]
  rcases Nat.mod_two_eq_zero_or_one w.val with h | h
  · rw [h]
    simp [bitNat]
    rw [pi_pred a j w hj]
    ring
  · rw [h]
    simp [bitNat]
    rw [pi_pred a j w hj]
    ring

/-- 封块（`j = 0`）的 `QU`：对 16 个原像求符号和 `sum_fiber_sign a0 14 = 14·signCoord (decode a0) 14`。 -/
theorem QU_seal (a : Queue) :
    QU step0 step1 pi (a, emptyPrefix) = pi (a, emptyPrefix) * g 1 (a, emptyPrefix) := by
  have hs0 : (∑ p : Q, if step0 p = (a, emptyPrefix) then pi p else 0) =
      (∑ p : Q, if step p false = (a, emptyPrefix) then pi p else 0) := rfl
  have hs1 : (∑ p : Q, if step1 p = (a, emptyPrefix) then pi p else 0) =
      (∑ p : Q, if step p true = (a, emptyPrefix) then pi p else 0) := rfl
  have hA : ∀ b : Bool,
      (∑ p : Q, if step p b = (a, emptyPrefix) then pi p else 0)
        = 2048 * sealMass *
            (∑ W : Word15, if labelOf W = a 0 ∧ W.val % 2 = bitNat b then (1 : ℚ) else 0) := by
    intro b
    rw [sum_step_seal a b]
    rw [show (1 / (15 * 2048 ^ 17 * 2 ^ 14) : ℚ) = sealMass from rfl]
    rw [Finset.sum_comm]
    have hinner : ∀ w : Fin (2 ^ 14),
        (∑ a' : Queue, if shift (labelOf (sealWord (14 : Fin 15) w b)) a' = a then (1 : ℚ) else 0)
          = if labelOf (sealWord (14 : Fin 15) w b) = a 0 then (2048 : ℚ) else 0 := by
      intro w
      have h := sum_queue_shift_eq (labelOf (sealWord (14 : Fin 15) w b)) a 1
      rw [mul_one] at h
      exact h
    rw [Finset.sum_congr rfl (fun w _ => hinner w)]
    have h2 : (∑ w : Fin (2 ^ 14), if labelOf (sealWord (14 : Fin 15) w b) = a 0 then (2048 : ℚ) else 0)
        = 2048 * ∑ w : Fin (2 ^ 14),
            if labelOf (sealWord (14 : Fin 15) w b) = a 0 then (1 : ℚ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      split_ifs <;> ring
    rw [h2, ← sum_fiber_parity (a 0) b]
    ring
  have hdiff :
      (∑ W : Word15, if labelOf W = a 0 ∧ W.val % 2 = bitNat true then (1 : ℚ) else 0) -
        (∑ W : Word15, if labelOf W = a 0 ∧ W.val % 2 = bitNat false then (1 : ℚ) else 0)
        = 14 * signCoord (decode (a 0)) (14 : Fin 15) := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ W : Word15,
        ((if labelOf W = a 0 ∧ W.val % 2 = bitNat true then (1 : ℚ) else 0) -
          (if labelOf W = a 0 ∧ W.val % 2 = bitNat false then (1 : ℚ) else 0))
          = if labelOf W = a 0 then signCoord W (14 : Fin 15) else 0 := by
      intro W
      by_cases hW : labelOf W = a 0
      · simp only [hW, true_and]
        exact ite_parity_sub W
      · simp [hW]
    rw [Finset.sum_congr rfl (fun W _ => hpt W), sum_fiber_sign (a 0) (14 : Fin 15)]
  rw [QU_unfold, hs1, hs0, hA true, hA false]
  have hrew :
      (2048 : ℚ) * sealMass *
          (∑ W : Word15, if labelOf W = a 0 ∧ W.val % 2 = bitNat true then (1 : ℚ) else 0) -
        2048 * sealMass *
          (∑ W : Word15, if labelOf W = a 0 ∧ W.val % 2 = bitNat false then (1 : ℚ) else 0)
        = 2048 * sealMass * (14 * signCoord (decode (a 0)) (14 : Fin 15)) := by
    rw [← mul_sub, hdiff]
  rw [hrew, g_emptyPrefix_one, pi_emptyPrefix]
  have hL : 2048 * sealMass * (14 * signCoord (decode (a 0)) (14 : Fin 15)) / 2
      = ((1 / 2 : ℚ) * (2048 * sealMass * 14)) * signCoord (decode (a 0)) (14 : Fin 15) := by
    ring
  rw [hL, coef_low]
  ring

theorem h1 : ∀ q, QU step0 step1 pi q = pi q * g 1 q := by
  intro q
  obtain ⟨a, j, w⟩ := q
  by_cases hj : j.val = 0
  · have hw0 : w.val = 0 := by
      have h := w.isLt
      have h1 : 2 ^ j.val = 1 := by rw [hj]; norm_num
      have h2 : w.val < 1 := lt_of_lt_of_eq h h1
      omega
    have hq : (⟨j, w⟩ : Prefix) = emptyPrefix := by
      apply prefix_eq_iff.mpr
      exact ⟨Fin.ext hj, by simp [emptyPrefix, hw0]⟩
    rw [show (a, (⟨j, w⟩ : Prefix)) = (a, emptyPrefix) from by rw [hq]]
    exact QU_seal a
  · exact QU_pos a (j := j) (w := w) (Nat.pos_of_ne_zero hj)

/-! ## 十一、`hstep`：带符号流的一步递推 `QAdvance (pi · g_m) = pi · g_{m+1}` -/

/-- 正相位的一步递推。 -/
theorem QAdvance_pos (a : Queue) {j : Fin 15} {w : Fin (2 ^ j.val)} (hj : 0 < j.val)
    {m : ℕ} (hm0 : 1 ≤ m) :
    QAdvance step0 step1 (fun p => pi p * g m p) (a, ⟨j, w⟩)
      = pi (a, ⟨j, w⟩) * g (m + 1) (a, ⟨j, w⟩) := by
  rw [QAdvance_pos_apply hj (fun p => pi p * g m p)]
  rw [g_predPrefix hj hm0]
  rw [pi_pred a j w hj]
  ring

/-- 封块目标的一步递推：低/中/高/尾四段分别归约到 `sum_fiber_sign`、逐点平移、
`sum_sign_decode` 与零读头。 -/
theorem QAdvance_seal (a : Queue) {m : ℕ} (hm0 : 1 ≤ m) :
    QAdvance step0 step1 (fun p => pi p * g m p) (a, emptyPrefix)
      = pi (a, emptyPrefix) * g (m + 1) (a, emptyPrefix) := by
  rw [QAdvance_seal_apply, sum_seal_preimage a (fun p => pi p * g m p)]
  by_cases hlow : m ≤ 14
  · -- 1 ≤ m ≤ 14
    have hsum :
        (∑ W : Word15, if labelOf W = a 0 then
            ∑ old : Fin 2048, pi (sealPre a W old) * g m (sealPre a W old) else 0)
          = 2048 * sealMass * (14 * signCoord (decode (a 0)) ⟨14 - m, by omega⟩) := by
      have hterm : ∀ W : Word15,
          (∑ old : Fin 2048, pi (sealPre a W old) * g m (sealPre a W old))
            = 2048 * sealMass * signCoord W ⟨14 - m, by omega⟩ := by
        intro W
        rw [Finset.sum_congr rfl (fun old _ => by
          rw [g_sealPre_low hm0 hlow, pi_sealPre])]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [Finset.sum_congr rfl (fun W _ => by rw [hterm W])]
      have h3 :
          (∑ W : Word15, if labelOf W = a 0 then
              (2048 * sealMass * signCoord W ⟨14 - m, by omega⟩) else 0)
            = 2048 * sealMass *
                (∑ W : Word15, if labelOf W = a 0 then signCoord W ⟨14 - m, by omega⟩ else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun W _ => ?_)
        split_ifs <;> ring
      rw [h3, sum_fiber_sign (a 0) ⟨14 - m, by omega⟩]
    rw [hsum, g_emptyPrefix_of_le15 hm0 hlow, pi_emptyPrefix]
    have hL : (1 / 2 : ℚ) * (2048 * sealMass * (14 * signCoord (decode (a 0)) ⟨14 - m, by omega⟩))
        = ((1 / 2 : ℚ) * (2048 * sealMass * 14)) *
            signCoord (decode (a 0)) ⟨14 - m, by omega⟩ := by
      ring
    rw [hL, coef_low]
    ring
  · by_cases h254 : m ≤ 254
    · -- 15 ≤ m ≤ 254
      have hsum :
          (∑ W : Word15, if labelOf W = a 0 then
              ∑ old : Fin 2048, pi (sealPre a W old) * g m (sealPre a W old) else 0)
            = 16 * (2048 * sealMass * g (m + 1) (a, emptyPrefix)) := by
        have hterm : ∀ W : Word15,
            (∑ old : Fin 2048, pi (sealPre a W old) * g m (sealPre a W old))
              = 2048 * sealMass * g (m + 1) (a, emptyPrefix) := by
          intro W
          rw [Finset.sum_congr rfl (fun old _ => by
            rw [g_sealPre_mid (by omega) h254, pi_sealPre])]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        rw [Finset.sum_congr rfl (fun W _ => by rw [hterm W])]
        have h3 :
            (∑ W : Word15, if labelOf W = a 0 then
                (2048 * sealMass * g (m + 1) (a, emptyPrefix)) else 0)
              = 16 * (2048 * sealMass * g (m + 1) (a, emptyPrefix)) := by
          have hpt : ∀ W : Word15,
              (if labelOf W = a 0 then (2048 * sealMass * g (m + 1) (a, emptyPrefix)) else 0)
                = (2048 * sealMass * g (m + 1) (a, emptyPrefix)) *
                    (if labelOf W = a 0 then (1 : ℚ) else 0) := by
            intro W; split_ifs <;> ring
          rw [Finset.sum_congr rfl (fun W _ => hpt W), ← Finset.mul_sum, sum_fiber_one (a 0)]
          ring
        rw [h3]
      rw [hsum, pi_emptyPrefix]
      have hL : (1 / 2 : ℚ) * (16 * (2048 * sealMass * g (m + 1) (a, emptyPrefix)))
          = ((1 / 2 : ℚ) * (16 * 2048 * sealMass)) * g (m + 1) (a, emptyPrefix) := by
        ring
      rw [hL, coef_mid]
    · by_cases h269 : m ≤ 269
      · -- 255 ≤ m ≤ 269
        have hsum :
            (∑ W : Word15, if labelOf W = a 0 then
                ∑ old : Fin 2048, pi (sealPre a W old) * g m (sealPre a W old) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro W _
          by_cases hW : labelOf W = a 0
          · rw [if_pos hW]
            have hterm : ∀ old : Fin 2048,
                pi (sealPre a W old) * g m (sealPre a W old)
                  = sealMass * ((7 / 8) * signCoord (decode old)
                      ⟨14 - (m - 14 - 1) % 15, by
                        have h := Nat.mod_lt (m - 14 - 1) (show 0 < 15 by norm_num); omega⟩) := by
              intro old
              rw [g_sealPre_high (by omega) h269, pi_sealPre]
            rw [Finset.sum_congr rfl (fun old _ => hterm old), ← Finset.mul_sum]
            have hzero :
                (∑ old : Fin 2048, (7 / 8 : ℚ) * signCoord (decode old)
                    ⟨14 - (m - 14 - 1) % 15, by
                      have h := Nat.mod_lt (m - 14 - 1) (show 0 < 15 by norm_num); omega⟩) = 0 := by
              rw [← Finset.mul_sum, sum_sign_decode]
              ring
            rw [hzero, mul_zero]
          · rw [if_neg hW]
        rw [hsum, g_emptyPrefix_ge256 (by omega : 256 ≤ m + 1)]
        ring
      · -- m ≥ 270
        have hsum :
            (∑ W : Word15, if labelOf W = a 0 then
                ∑ old : Fin 2048, pi (sealPre a W old) * g m (sealPre a W old) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro W _
          by_cases hW : labelOf W = a 0
          · rw [if_pos hW]
            apply Finset.sum_eq_zero
            intro old _
            rw [g_sealPre_gt (by omega : 270 ≤ m), mul_zero]
          · rw [if_neg hW]
        rw [hsum, g_emptyPrefix_ge256 (by omega : 256 ≤ m + 1)]
        ring

theorem hstep : ∀ m : ℕ, 1 ≤ m → ∀ q : Q,
    QAdvance step0 step1 (fun p => pi p * g m p) q = pi q * g (m + 1) q := by
  intro m hm0 q
  obtain ⟨a, j, w⟩ := q
  by_cases hj : j.val = 0
  · have hw0 : w.val = 0 := by
      have h := w.isLt
      have h1 : 2 ^ j.val = 1 := by rw [hj]; norm_num
      have h2 : w.val < 1 := lt_of_lt_of_eq h h1
      omega
    have hq : (⟨j, w⟩ : Prefix) = emptyPrefix := by
      apply prefix_eq_iff.mpr
      exact ⟨Fin.ext hj, by simp [emptyPrefix, hw0]⟩
    rw [show (a, (⟨j, w⟩ : Prefix)) = (a, emptyPrefix) from by rw [hq]]
    exact QAdvance_seal a (m := m) hm0
  · exact QAdvance_pos a (j := j) (w := w) (Nat.pos_of_ne_zero hj) (m := m) hm0

/-! ## 十二、相位平均：`∑ π q · j_q = 7` -/

/-- 按前缀长度分层：每个 `j` 层总权 `1/(15·2048^17)`，故 `∑ π q · j_q = (1/15)∑_{j<15} j = 7`。 -/
theorem sum_pi_mul_phase : (∑ q : Q, pi q * (q.2.1.val : ℚ)) = 7 := by
  rw [Fintype.sum_prod_type]
  have hlayer : ∀ a : Queue, ∀ j : Fin 15,
      (∑ w : Fin (2 ^ j.val), pi (a, (⟨j, w⟩ : Prefix)) * (j.val : ℚ))
        = (j.val : ℚ) / (15 * 2048 ^ 17) := by
    intro a j
    have hconst : ∀ w : Fin (2 ^ j.val),
        pi (a, (⟨j, w⟩ : Prefix)) * (j.val : ℚ)
          = (1 / (15 * 2048 ^ 17 * 2 ^ j.val)) * (j.val : ℚ) := fun w => rfl
    rw [Finset.sum_congr rfl (fun w _ => hconst w)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcast : ((2 ^ j.val : ℕ) : ℚ) = (2 : ℚ) ^ j.val := by push_cast; rfl
    rw [hcast]
    have h2 : (2 : ℚ) ^ j.val ≠ 0 := by positivity
    have h15 : (15 : ℚ) ≠ 0 := by norm_num
    have h2048 : (2048 : ℚ) ^ 17 ≠ 0 := by positivity
    field_simp
  have hinner : ∀ a : Queue,
      (∑ p : Prefix, pi (a, p) * (p.1.val : ℚ)) = 7 / 2048 ^ 17 := by
    intro a
    rw [Fintype.sum_sigma]
    rw [Finset.sum_congr rfl (fun j _ => hlayer a j)]
    rw [← Finset.sum_div]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (j : ℚ)) 15]
    have hsum : (∑ j ∈ Finset.range 15, (j : ℚ)) = 105 := by
      norm_num [Finset.sum_range_succ]
    rw [hsum]
    have h15 : (15 : ℚ) ≠ 0 := by norm_num
    have h2048 : (2048 : ℚ) ^ 17 ≠ 0 := by positivity
    field_simp
    norm_num
  rw [Finset.sum_congr rfl (fun a _ => hinner a)]
  rw [Finset.sum_const, Finset.card_univ, card_Queue, nsmul_eq_mul]
  have hcast : (((2048 ^ 17 : ℕ)) : ℚ) = (2048 : ℚ) ^ 17 := by push_cast; rfl
  rw [hcast]
  have h2048 : (2048 : ℚ) ^ 17 ≠ 0 := by positivity
  field_simp

/-! ## 十三、逐状态平方和与前 269 项总和 -/

/-- 固定状态 `q = (a, (j, w))`：前 `j` 项（前缀位）每项贡献 `1`；随后 `s = 1..255` 的 255 项各贡献
`(7/8)^2 = 49/64`；`s ≥ 256` 的项为零（因 `j ≤ 14`，`269 - j ≥ 255`）。 -/
theorem sum_sq_per_state (q : Q) :
    (∑ m ∈ Finset.range 269, (g (m + 1) q) ^ 2) = (q.2.1.val : ℚ) + 255 * 49 / 64 := by
  obtain ⟨a, j, w⟩ := q
  have hsplit : 269 = j.val + (269 - j.val) := by have := j.isLt; omega
  rw [hsplit, Finset.sum_range_add]
  have hfirst :
      (∑ i ∈ Finset.range j.val, (g (i + 1) (a, (⟨j, w⟩ : Prefix))) ^ 2) = (j.val : ℚ) := by
    have hcongr :
        (∑ i ∈ Finset.range j.val, (g (i + 1) (a, (⟨j, w⟩ : Prefix))) ^ 2)
          = ∑ i ∈ Finset.range j.val, (1 : ℚ) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Finset.mem_range] at hi
      exact g_sq_of_le (a := a) (j := j) (w := w) (m := i + 1) (by omega) (by omega)
    rw [hcongr]
    simp
  have hsecond :
      (∑ i ∈ Finset.range (269 - j.val), (g (j.val + i + 1) (a, (⟨j, w⟩ : Prefix))) ^ 2)
        = 255 * 49 / 64 := by
    have h269 : 269 - j.val = 255 + (269 - j.val - 255) := by have := j.isLt; omega
    rw [h269, Finset.sum_range_add]
    have hA :
        (∑ i ∈ Finset.range 255, (g (j.val + i + 1) (a, (⟨j, w⟩ : Prefix))) ^ 2)
          = 255 * 49 / 64 := by
      have hcongr :
          (∑ i ∈ Finset.range 255, (g (j.val + i + 1) (a, (⟨j, w⟩ : Prefix))) ^ 2)
            = ∑ i ∈ Finset.range 255, (49 / 64 : ℚ) := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.mem_range] at hi
        have hlt : (j.val + i + 1 - j.val - 1) / 15 < 17 := by
          have h1 : j.val + i + 1 - j.val - 1 = i := by omega
          rw [h1]
          rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 15)]
          omega
        exact g_sq_of_gt_slot_lt (a := a) (j := j) (w := w) (m := j.val + i + 1) (by omega) hlt
      rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      norm_num
    have hB :
        (∑ i ∈ Finset.range (269 - j.val - 255),
            (g (j.val + (255 + i) + 1) (a, (⟨j, w⟩ : Prefix))) ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      have hzero : g (j.val + (255 + i) + 1) (a, (⟨j, w⟩ : Prefix)) = 0 := by
        rw [g_of_gt (a := a) (j := j) (w := w) (m := j.val + (255 + i) + 1) (by omega)]
        apply gQueue_of_ge
        rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 15)]
        have hsub : j.val + (255 + i) + 1 - j.val - 1 = 255 + i := by omega
        rw [hsub]; omega
      rw [hzero]; norm_num
    rw [hA, hB, add_zero]
  rw [hfirst, hsecond]

/-- 前 269 项总和（交换求和，用 `sum_sq_per_state` 与 `∑ π q j_q = 7`）。 -/
theorem sum_lam_eq :
    (∑ i ∈ Finset.range 269, ∑ q : Q, pi q * (g (i + 1) q) ^ 2) = 12943 / 64 := by
  rw [Finset.sum_comm]
  have hinner : ∀ q : Q,
      (∑ i ∈ Finset.range 269, pi q * (g (i + 1) q) ^ 2)
        = pi q * ((q.2.1.val : ℚ) + 255 * 49 / 64) := by
    intro q
    rw [← Finset.mul_sum, sum_sq_per_state q]
  rw [Finset.sum_congr rfl (fun q _ => hinner q)]
  have hexp : ∀ q : Q,
      pi q * ((q.2.1.val : ℚ) + 255 * 49 / 64)
        = pi q * (q.2.1.val : ℚ) + (255 * 49 / 64) * pi q := by
    intro q; ring
  rw [Finset.sum_congr rfl (fun q _ => hexp q)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_pi_mul_phase, pi_sum]
  norm_num

/-- 严格越界：`12943/64 = 202 + 15/64 > 202`。 -/
theorem sum_lam_gt :
    (202 : ℚ) < ∑ i ∈ Finset.range 269, ∑ q : Q, pi q * (g (i + 1) q) ^ 2 := by
  rw [sum_lam_eq]
  norm_num

/-- 读头在 `m > 269` 时恒为零（`s = m - j ≥ 270 - 14 = 256`，`slot ≥ 17`）。 -/
theorem g_zero : ∀ m : ℕ, 269 < m → ∀ q : Q, g m q = 0 := by
  intro m hm q
  exact g_eq_zero_of_gt269 hm

/-! ## 十四、搬运到旧接口的推论（供 `Witness.lean` 直接使用） -/

/-- 读头递推与 `h1`/`hstep` 立即给出搬运后机器的 `lamM` 公式：`Λ(m) = ∑_q π_q · g_m(q)^2`。 -/
theorem lamM_eq_g (m : ℕ) (hm : 1 ≤ m) :
    (toMachine eQ step0 step1).lamM (pushPi eQ pi) m = ∑ q : Q, pi q * (g m q) ^ 2 :=
  lamM_eq_of_readheadQ eQ step0 step1 pi g (fun q => ne_of_gt (pi_pos q)) h1 hstep m hm

/-- 前 269 项在旧接口 `lamM` 上的精确和 `= 12943/64`。 -/
theorem sum_lamM_eq :
    (∑ i ∈ Finset.range 269, (toMachine eQ step0 step1).lamM (pushPi eQ pi) (i + 1))
      = 12943 / 64 := by
  calc (∑ i ∈ Finset.range 269, (toMachine eQ step0 step1).lamM (pushPi eQ pi) (i + 1))
      = ∑ i ∈ Finset.range 269, ∑ q : Q, pi q * (g (i + 1) q) ^ 2 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact lamM_eq_g (i + 1) (by omega)
    _ = 12943 / 64 := sum_lam_eq

/-- 前 269 项在旧接口 `lamM` 上的严格越界 `> 202`。 -/
theorem sum_lamM_gt :
    (202 : ℚ) <
      ∑ i ∈ Finset.range 269, (toMachine eQ step0 step1).lamM (pushPi eQ pi) (i + 1) := by
  rw [sum_lamM_eq]
  norm_num

/-- `m > 269` 时旧接口 `lamM` 为零（零尾项）。 -/
theorem lamM_zero_after (m : ℕ) (hm : 269 < m) :
    (toMachine eQ step0 step1).lamM (pushPi eQ pi) m = 0 := by
  rw [lamM_eq_g m (by omega)]
  simp [g_zero m hm]

/-! ## 十五、最小越界前缀：267 项（对照 266 项）

audit 独立算得前 267 项和 `32333/160 > 202`，而前 266 项和 `64617/320 < 202`（本文件
`verify_prefix267.py` 从 `read202` 独立复核过）。以下把一般前缀长度的逐状态平方和、相位加权、
精确和与最小性机检。 -/

/-! ### 15.1 一般前缀长度的逐状态平方和 -/

/-- 自然数 `min` 与 ℚ 上 `min` 相容。 -/
theorem natCast_min (a b : ℕ) : ((min a b : ℕ) : ℚ) = min (a : ℚ) (b : ℚ) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (by exact_mod_cast h)]
  · rw [min_eq_right h, min_eq_right (by exact_mod_cast h)]

/-- `min 255 (N - j)` 的两种写法（ℕ 截断 vs ℚ 减法）在 `j ≤ N` 时一致。 -/
theorem min_cast_sub (q : Q) {N : ℕ} (hN : q.2.1.val ≤ N) :
    ((min 255 (N - q.2.1.val) : ℕ) : ℚ) = (min 255 (N - q.2.1.val) : ℚ) := by
  have hsub : ((N - q.2.1.val : ℕ) : ℚ) = (N : ℚ) - (q.2.1.val : ℚ) := Nat.cast_sub hN
  rw [natCast_min, hsub]
  norm_num

/-- 对任意 `N ≥ j`：前 `j` 项（前缀位）每项贡献 `1`；剩下 `s = 1..N-j` 的非零项恰为
`s ≤ 255` 的 `min 255 (N-j)` 个，各 `49/64`；`s > 255` 的项为零。 -/
theorem sum_sq_per_state_gen (q : Q) {N : ℕ} (hN : q.2.1.val ≤ N) :
    (∑ m ∈ Finset.range N, (g (m + 1) q) ^ 2)
      = (q.2.1.val : ℚ) + ((min 255 (N - q.2.1.val) : ℕ) : ℚ) * 49 / 64 := by
  obtain ⟨a, j, w⟩ := q
  have hjN : j.val ≤ N := by simpa using hN
  have hj14 : j.val ≤ 14 := by have := j.isLt; omega
  set K : ℕ := min 255 (N - j.val) with hK
  have hKle : K ≤ N - j.val := Nat.min_le_right _ _
  have hKle255 : K ≤ 255 := Nat.min_le_left _ _
  have hsplit : N = j.val + (N - j.val) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hfirst :
      (∑ i ∈ Finset.range j.val, (g (i + 1) (a, (⟨j, w⟩ : Prefix))) ^ 2) = (j.val : ℚ) := by
    have hcongr :
        (∑ i ∈ Finset.range j.val, (g (i + 1) (a, (⟨j, w⟩ : Prefix))) ^ 2)
          = ∑ i ∈ Finset.range j.val, (1 : ℚ) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Finset.mem_range] at hi
      exact g_sq_of_le (a := a) (j := j) (w := w) (m := i + 1) (by omega) (by omega)
    rw [hcongr]
    simp
  have hA :
      (∑ i ∈ Finset.range K, (g (j.val + i + 1) (a, (⟨j, w⟩ : Prefix))) ^ 2)
        = (K : ℚ) * 49 / 64 := by
    have hcongr :
        (∑ i ∈ Finset.range K, (g (j.val + i + 1) (a, (⟨j, w⟩ : Prefix))) ^ 2)
          = ∑ i ∈ Finset.range K, (49 / 64 : ℚ) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Finset.mem_range] at hi
      have hlt : (j.val + i + 1 - j.val - 1) / 15 < 17 := by
        have h1 : j.val + i + 1 - j.val - 1 = i := by omega
        rw [h1]
        rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 15)]
        omega
      exact g_sq_of_gt_slot_lt (a := a) (j := j) (w := w) (m := j.val + i + 1) (by omega) hlt
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hsecond :
      (∑ i ∈ Finset.range (N - j.val), (g (j.val + i + 1) (a, (⟨j, w⟩ : Prefix))) ^ 2)
        = (K : ℚ) * 49 / 64 := by
    by_cases hle : N - j.val ≤ 255
    · have hK' : K = N - j.val := by rw [hK]; exact Nat.min_eq_right hle
      rw [← hK']
      exact hA
    · have hK' : K = 255 := by rw [hK]; exact Nat.min_eq_left (by omega)
      have hsplit2 : N - j.val = K + (N - j.val - K) := by omega
      rw [hsplit2, Finset.sum_range_add, hA]
      have hB :
          (∑ i ∈ Finset.range (N - j.val - K),
              (g (j.val + (K + i) + 1) (a, (⟨j, w⟩ : Prefix))) ^ 2) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [Finset.mem_range] at hi
        have hzero : g (j.val + (K + i) + 1) (a, (⟨j, w⟩ : Prefix)) = 0 := by
          rw [g_of_gt (a := a) (j := j) (w := w) (m := j.val + (K + i) + 1) (by omega)]
          apply gQueue_of_ge
          rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 15)]
          have hsub : j.val + (K + i) + 1 - j.val - 1 = K + i := by omega
          rw [hsub, hK']
          omega
        rw [hzero]; norm_num
      rw [hB, add_zero]
  rw [hfirst, hsecond]

/-- 前 267 项逐状态平方和：`j + min 255 (267-j) · 49/64`（`j ≤ 12` 为 255；`j=13,14` 为 254,253）。 -/
theorem sum_sq_per_state_267 (q : Q) :
    (∑ m ∈ Finset.range 267, (g (m + 1) q) ^ 2)
      = (q.2.1.val : ℚ) + (min 255 (267 - q.2.1.val) : ℚ) * 49 / 64 := by
  have hN : q.2.1.val ≤ 267 := by have := q.2.1.isLt; omega
  rw [sum_sq_per_state_gen q hN]
  exact congrArg (fun x : ℚ => (q.2.1.val : ℚ) + x * 49 / 64)
    (min_cast_sub q (N := 267) hN)

/-- 前 266 项逐状态平方和（对照：`j ≤ 11` 为 255；`j=12,13,14` 为 254,253,252）。 -/
theorem sum_sq_per_state_266 (q : Q) :
    (∑ m ∈ Finset.range 266, (g (m + 1) q) ^ 2)
      = (q.2.1.val : ℚ) + (min 255 (266 - q.2.1.val) : ℚ) * 49 / 64 := by
  have hN : q.2.1.val ≤ 266 := by have := q.2.1.isLt; omega
  rw [sum_sq_per_state_gen q hN]
  exact congrArg (fun x : ℚ => (q.2.1.val : ℚ) + x * 49 / 64)
    (min_cast_sub q (N := 266) hN)

/-! ### 15.2 按相位分层的加权和 -/

/-- 任意只依赖相位 `j` 的量 `F(j)`：`∑_q π_q F(j_q) = (1/15) ∑_{j<15} F(j)`。 -/
theorem sum_pi_layer (F : ℕ → ℚ) :
    (∑ q : Q, pi q * F q.2.1.val) = (1 / 15 : ℚ) * ∑ j : Fin 15, F j.val := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ a : Queue,
      (∑ p : Prefix, pi (a, p) * F p.1.val)
        = (1 / (15 * 2048 ^ 17)) * ∑ j : Fin 15, F j.val := by
    intro a
    rw [Fintype.sum_sigma]
    have hlayer : ∀ j : Fin 15,
        (∑ w : Fin (2 ^ j.val), pi (a, (⟨j, w⟩ : Prefix)) * F j.val)
          = (F j.val) / (15 * 2048 ^ 17) := by
      intro j
      have hconst : ∀ w : Fin (2 ^ j.val),
          pi (a, (⟨j, w⟩ : Prefix)) * F j.val
            = (1 / (15 * 2048 ^ 17 * 2 ^ j.val)) * F j.val := fun w => rfl
      rw [Finset.sum_congr rfl (fun w _ => hconst w)]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcast : ((2 ^ j.val : ℕ) : ℚ) = (2 : ℚ) ^ j.val := by push_cast; rfl
      rw [hcast]
      have h2 : (2 : ℚ) ^ j.val ≠ 0 := by positivity
      have h15 : (15 : ℚ) ≠ 0 := by norm_num
      have h2048 : (2048 : ℚ) ^ 17 ≠ 0 := by positivity
      field_simp
    rw [Finset.sum_congr rfl (fun j _ => hlayer j)]
    rw [← Finset.sum_div]
    rw [div_eq_mul_inv, one_div, mul_comm]
  rw [Finset.sum_congr rfl (fun a _ => hinner a)]
  rw [Finset.sum_const, Finset.card_univ, card_Queue, nsmul_eq_mul]
  have hcast : (((2048 ^ 17 : ℕ)) : ℚ) = (2048 : ℚ) ^ 17 := by push_cast; rfl
  rw [hcast]
  have h2048 : (2048 : ℚ) ^ 17 ≠ 0 := by positivity
  have h15 : (15 : ℚ) ≠ 0 := by norm_num
  field_simp

/-- 267 前缀的加权 `min` 和：`∑_q π_q · min 255 (267-j_q) = 1274/5`。 -/
theorem sum_pi_mul_min_267 :
    (∑ q : Q, pi q * (min 255 (267 - q.2.1.val) : ℚ)) = 1274 / 5 := by
  rw [sum_pi_layer (fun j : ℕ => (min 255 (267 - j) : ℚ))]
  have hsum : (∑ j : Fin 15, (min 255 (267 - j.val) : ℚ)) = 3822 := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (min 255 (267 - j) : ℚ)) 15]
    norm_num [Finset.sum_range_succ]
  rw [hsum]
  norm_num

/-- 266 前缀的加权 `min` 和：`∑_q π_q · min 255 (266-j_q) = 1273/5`。 -/
theorem sum_pi_mul_min_266 :
    (∑ q : Q, pi q * (min 255 (266 - q.2.1.val) : ℚ)) = 1273 / 5 := by
  rw [sum_pi_layer (fun j : ℕ => (min 255 (266 - j) : ℚ))]
  have hsum : (∑ j : Fin 15, (min 255 (266 - j.val) : ℚ)) = 3819 := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (min 255 (266 - j) : ℚ)) 15]
    norm_num [Finset.sum_range_succ]
  rw [hsum]
  norm_num

/-! ### 15.3 前 267 / 266 项的精确和与最小越界 -/

/-- 前 267 项总和精确值：`7 + (49/64)·(1274/5) = 32333/160 = 202 + 13/160 > 202`。 -/
theorem sum_lam_eq_267 :
    (∑ i ∈ Finset.range 267, ∑ q : Q, pi q * (g (i + 1) q) ^ 2) = 32333 / 160 := by
  rw [Finset.sum_comm]
  have hinner : ∀ q : Q,
      (∑ i ∈ Finset.range 267, pi q * (g (i + 1) q) ^ 2)
        = pi q * ((q.2.1.val : ℚ) + (min 255 (267 - q.2.1.val) : ℚ) * 49 / 64) := by
    intro q
    rw [← Finset.mul_sum, sum_sq_per_state_267 q]
  rw [Finset.sum_congr rfl (fun q _ => hinner q)]
  have hexp : ∀ q : Q,
      pi q * ((q.2.1.val : ℚ) + (min 255 (267 - q.2.1.val) : ℚ) * 49 / 64)
        = pi q * (q.2.1.val : ℚ) +
            (49 / 64) * (pi q * (min 255 (267 - q.2.1.val) : ℚ)) := by
    intro q; ring
  rw [Finset.sum_congr rfl (fun q _ => hexp q)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_pi_mul_phase, sum_pi_mul_min_267]
  norm_num

/-- 267 前缀严格越界：`32333/160 = 202 + 13/160 > 202`。 -/
theorem sum_lam_gt_267 :
    (202 : ℚ) < ∑ i ∈ Finset.range 267, ∑ q : Q, pi q * (g (i + 1) q) ^ 2 := by
  rw [sum_lam_eq_267]
  norm_num

/-- 前 266 项总和精确值：`7 + (49/64)·(1273/5) = 64617/320 = 202 - 23/320 < 202`。 -/
theorem sum_lam_eq_266 :
    (∑ i ∈ Finset.range 266, ∑ q : Q, pi q * (g (i + 1) q) ^ 2) = 64617 / 320 := by
  rw [Finset.sum_comm]
  have hinner : ∀ q : Q,
      (∑ i ∈ Finset.range 266, pi q * (g (i + 1) q) ^ 2)
        = pi q * ((q.2.1.val : ℚ) + (min 255 (266 - q.2.1.val) : ℚ) * 49 / 64) := by
    intro q
    rw [← Finset.mul_sum, sum_sq_per_state_266 q]
  rw [Finset.sum_congr rfl (fun q _ => hinner q)]
  have hexp : ∀ q : Q,
      pi q * ((q.2.1.val : ℚ) + (min 255 (266 - q.2.1.val) : ℚ) * 49 / 64)
        = pi q * (q.2.1.val : ℚ) +
            (49 / 64) * (pi q * (min 255 (266 - q.2.1.val) : ℚ)) := by
    intro q; ring
  rw [Finset.sum_congr rfl (fun q _ => hexp q)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_pi_mul_phase, sum_pi_mul_min_266]
  norm_num

/-- 266 前缀仍低于 202：`64617/320 = 202 - 23/320 < 202`。 -/
theorem sum_lam_lt_266 :
    (∑ i ∈ Finset.range 266, ∑ q : Q, pi q * (g (i + 1) q) ^ 2) < 202 := by
  rw [sum_lam_eq_266]
  norm_num

/-- 所有不超过 266 的前缀和都 `< 202`（因每项非负，和单调）。 -/
theorem sum_lam_lt_of_le_266 {N : ℕ} (hN : N ≤ 266) :
    (∑ i ∈ Finset.range N, ∑ q : Q, pi q * (g (i + 1) q) ^ 2) < 202 := by
  have hmono :
      (∑ i ∈ Finset.range N, ∑ q : Q, pi q * (g (i + 1) q) ^ 2)
        ≤ (∑ i ∈ Finset.range 266, ∑ q : Q, pi q * (g (i + 1) q) ^ 2) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) ?_
    intro i _ _
    exact Finset.sum_nonneg (fun q _ => mul_nonneg (le_of_lt (pi_pos q)) (sq_nonneg _))
  exact lt_of_le_of_lt hmono sum_lam_lt_266

/-- **最小越界前缀是 267**：每个 `N ≤ 266` 的前缀和都 `< 202`，而 267 前缀和 `> 202`。 -/
theorem min_prefix_267 :
    (∀ N : ℕ, N ≤ 266 →
      (∑ i ∈ Finset.range N, ∑ q : Q, pi q * (g (i + 1) q) ^ 2) < 202) ∧
    (202 : ℚ) < ∑ i ∈ Finset.range 267, ∑ q : Q, pi q * (g (i + 1) q) ^ 2 :=
  ⟨fun N hN => sum_lam_lt_of_le_266 (N := N) hN, sum_lam_gt_267⟩

/-! ### 15.4 旧接口 `lamM` 上的 267 / 266 结论 -/

/-- 前 267 项在旧接口 `lamM` 上的精确和 `= 32333/160`。 -/
theorem sum_lamM_eq_267 :
    (∑ i ∈ Finset.range 267, (toMachine eQ step0 step1).lamM (pushPi eQ pi) (i + 1))
      = 32333 / 160 := by
  calc (∑ i ∈ Finset.range 267, (toMachine eQ step0 step1).lamM (pushPi eQ pi) (i + 1))
      = ∑ i ∈ Finset.range 267, ∑ q : Q, pi q * (g (i + 1) q) ^ 2 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact lamM_eq_g (i + 1) (by omega)
    _ = 32333 / 160 := sum_lam_eq_267

/-- 前 267 项在旧接口 `lamM` 上严格越界。 -/
theorem sum_lamM_gt_267 :
    (202 : ℚ) <
      ∑ i ∈ Finset.range 267, (toMachine eQ step0 step1).lamM (pushPi eQ pi) (i + 1) := by
  rw [sum_lamM_eq_267]
  norm_num

/-- 前 266 项在旧接口 `lamM` 上的精确和 `= 64617/320`。 -/
theorem sum_lamM_eq_266 :
    (∑ i ∈ Finset.range 266, (toMachine eQ step0 step1).lamM (pushPi eQ pi) (i + 1))
      = 64617 / 320 := by
  calc (∑ i ∈ Finset.range 266, (toMachine eQ step0 step1).lamM (pushPi eQ pi) (i + 1))
      = ∑ i ∈ Finset.range 266, ∑ q : Q, pi q * (g (i + 1) q) ^ 2 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact lamM_eq_g (i + 1) (by omega)
    _ = 64617 / 320 := sum_lam_eq_266

/-- 前 266 项在旧接口 `lamM` 上仍低于 202。 -/
theorem sum_lamM_lt_266 :
    (∑ i ∈ Finset.range 266, (toMachine eQ step0 step1).lamM (pushPi eQ pi) (i + 1)) < 202 := by
  rw [sum_lamM_eq_266]
  norm_num

/-- **旧接口上的最小越界前缀是 267**：`N ≤ 266` 时 `lamM` 前缀和 `< 202`，`N = 267` 时 `> 202`。 -/
theorem min_prefix_lamM_267 :
    (∀ N : ℕ, N ≤ 266 →
      (∑ i ∈ Finset.range N, (toMachine eQ step0 step1).lamM (pushPi eQ pi) (i + 1)) < 202) ∧
    (202 : ℚ) <
      ∑ i ∈ Finset.range 267, (toMachine eQ step0 step1).lamM (pushPi eQ pi) (i + 1) := by
  constructor
  · intro N hN
    have hEq :
        (∑ i ∈ Finset.range N, (toMachine eQ step0 step1).lamM (pushPi eQ pi) (i + 1))
          = (∑ i ∈ Finset.range N, ∑ q : Q, pi q * (g (i + 1) q) ^ 2) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      exact lamM_eq_g (i + 1) (by omega)
    rw [hEq]
    exact sum_lam_lt_of_le_266 hN
  · exact sum_lamM_gt_267

end Profile

end MathlibEnv.V6R22
