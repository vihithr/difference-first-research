/-
# MathlibEnv.V6R20.Grid

R20（题书 20 号）R3：一维计数器 0..n−1、动作 +/− 饱和、读数 `p i = (i+1)/(n+1)`。
本文件在 `Nat`/`Fin` 层面把「同一学生状态能同时拟合的真档位跨度 ≤ w」当共同假设，避开实数与概率测度。
R3 三条价格：快照 `n ≤ k*(w+1)`、在线学生状态数 `≥ n−w`、固定函数在 `w < n−1` 时单射。
-/
import Mathlib

namespace MathlibEnv.V6R20.Grid

/-- 真档位跨度：`SpanLe w i j` 断言 `|i − j| ≤ w`（在 `Nat` 上写成一对齐次不等式，
不引入 ℝ）。这就是题书里「同一学生状态能同时拟合的真档位跨度 ≤ w」的公共接口。 -/
def SpanLe {n : Nat} (w : Nat) (i j : Fin n) : Prop :=
  i.val ≤ j.val + w ∧ j.val ≤ i.val + w

/-- `Nat` 层面的跨度：`|a − b| ≤ w`。 -/
def SpanNat (w a b : Nat) : Prop := a ≤ b + w ∧ b ≤ a + w

/-- **快照下界（计数形式）**：若同一码的纤维跨度都 ≤ `w`，则状态数 `k` 满足
`n ≤ k * (w+1)`，即每态最多覆盖 `w+1` 个连续档位。 -/
theorem grid_snap_lower {n w k : Nat} (c : Fin n → Fin k)
    (hspan : ∀ i j : Fin n, c i = c j → SpanLe w i j) :
    n ≤ k * (w + 1) := by
  classical
  have hfiber : ∀ b : Fin k,
      ((Finset.univ : Finset (Fin n)).filter (fun i => c i = b)).card ≤ w + 1 := by
    intro b
    set A : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter (fun i => c i = b)
    have hA : ∀ x : Fin n, x ∈ A ↔ c x = b := by
      intro x
      simp [A]
    rcases A.eq_empty_or_nonempty with h | hne
    · rw [h]
      simp
    · have hMmem : A.max' hne ∈ A := A.max'_mem hne
      have hsub : A ⊆ (Finset.range (w + 1)).image
          (fun t : Nat => (⟨(A.max' hne).val - t, by omega⟩ : Fin n)) := by
        intro x hx
        have hxM : x.val ≤ (A.max' hne).val := A.le_max' x hx
        have hcx : c (A.max' hne) = c x := by
          rw [(hA _).mp hMmem, (hA x).mp hx]
        have hsp := hspan (A.max' hne) x hcx
        obtain ⟨hsp1, _⟩ := hsp
        refine Finset.mem_image.mpr ⟨(A.max' hne).val - x.val, ?_, ?_⟩
        · simp only [Finset.mem_range]
          omega
        · apply Fin.ext
          show (A.max' hne).val - ((A.max' hne).val - x.val) = x.val
          omega
      calc A.card ≤ ((Finset.range (w + 1)).image
            (fun t : Nat => (⟨(A.max' hne).val - t, by omega⟩ : Fin n))).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.range (w + 1)).card := Finset.card_image_le
        _ = w + 1 := Finset.card_range _
  have hsum := Finset.card_eq_sum_card_image (f := c) (s := (Finset.univ : Finset (Fin n)))
  have hmain :
      n = ∑ b ∈ (Finset.univ : Finset (Fin n)).image c,
        ((Finset.univ : Finset (Fin n)).filter (fun i => c i = b)).card := by
    simpa using hsum
  have hUniv : ((Finset.univ : Finset (Fin n)).image c).card ≤ k := by
    have hle := Finset.card_le_card
      (Finset.subset_univ ((Finset.univ : Finset (Fin n)).image c) :
        ((Finset.univ : Finset (Fin n)).image c) ⊆ (Finset.univ : Finset (Fin k)))
    simpa using hle
  calc n = _ := hmain
    _ ≤ ∑ b ∈ (Finset.univ : Finset (Fin n)).image c, (w + 1) :=
          Finset.sum_le_sum (fun b _ => hfiber b)
    _ = ((Finset.univ : Finset (Fin n)).image c).card * (w + 1) := by
          rw [Finset.sum_const, smul_eq_mul]
    _ ≤ k * (w + 1) := Nat.mul_le_mul_right _ hUniv

/-! ## 在线上界：`K = n − w` 档饱和计数器

真机状态 `i ∈ Fin n`，学生计数器档位 `j ∈ Fin K`，`K + w = n`。
不变式 `CounterInv w i j : j ≤ i ≤ j+w`（题书 §R3「保持 `j ≤ i ≤ j+w`」）。
读数用成对整数比较：真值分子 `2(i+1)`，报告分子 `2(j+1)+w`，两者之差不超过 `w`。 -/

/-- 学生档位 `j` 与真档位 `i` 的跨度不变式 `j ≤ i ≤ j+w`。 -/
def CounterInv (w : Nat) (i j : Nat) : Prop := j ≤ i ∧ i ≤ j + w

/-- 真机 `+`：加一，饱和于 `n−1`。 -/
def cplus {n : Nat} (i : Fin n) : Fin n :=
  ⟨min (i.val + 1) (n - 1), by
    have h1 : min (i.val + 1) (n - 1) ≤ n - 1 := Nat.min_le_right _ _
    omega⟩

/-- 真机 `−`：减一，饱和于 `0`（`Nat` 截断减法正是饱和减一）。 -/
def cminus {n : Nat} (i : Fin n) : Fin n := ⟨i.val - 1, by omega⟩

/-- 学生饱和计数器（`K` 档）的 `+`：加一，饱和于 `K−1`。 -/
def cplusK {K : Nat} (hK : 1 ≤ K) (j : Fin K) : Fin K :=
  ⟨min (j.val + 1) (K - 1), by
    have h1 : min (j.val + 1) (K - 1) ≤ K - 1 := Nat.min_le_right _ _
    omega⟩

/-- 学生饱和计数器（`K` 档）的 `−`：减一，饱和于 `0`。 -/
def cminusK {K : Nat} (j : Fin K) : Fin K := ⟨j.val - 1, by omega⟩

/-- `+` 保持不变式（右端饱和不当作循环）：`min (j+1) (K−1) ≤ min (i+1) (n−1)` 且
`min (i+1) (n−1) ≤ min (j+1) (K−1) + w`。 -/
lemma counterInv_cplus {n K w : Nat} (hK : 1 ≤ K) (hKw : K + w = n)
    {i : Fin n} {j : Fin K} (h : CounterInv w i.val j.val) :
    CounterInv w (cplus i).val (cplusK hK j).val := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · simp only [cplus, cplusK, Fin.val_mk]
    exact min_le_min (by omega) (by omega)
  · simp only [cplus, cplusK, Fin.val_mk]
    rcases le_total (i.val + 1) (n - 1) with hle | hle
    · rw [min_eq_left hle]
      rcases le_total (j.val + 1) (K - 1) with hle2 | hle2
      · rw [min_eq_left hle2]
        omega
      · rw [min_eq_right hle2]
        omega
    · rw [min_eq_right hle]
      have hmin : min (j.val + 1) (K - 1) = K - 1 := by
        rw [min_eq_right]
        omega
      rw [hmin]
      omega

/-- `−` 保持不变式：`j−1 ≤ i−1` 且 `i−1 ≤ (j−1)+w`。 -/
lemma counterInv_cminus {n K w : Nat} {i : Fin n} {j : Fin K}
    (h : CounterInv w i.val j.val) :
    CounterInv w (cminus i).val (cminusK j).val := by
  obtain ⟨h1, h2⟩ := h
  constructor <;> simp only [cminus, cminusK, Fin.val_mk] <;> omega

/-- 读数误差（整数成对形式）：真分子 `2(i+1)` 与报告分子 `2(j+1)+w` 之差在 `[−w, w]` 内。 -/
lemma counter_read_error {n K w : Nat} (_hKw : K + w = n) {i : Fin n} {j : Fin K}
    (h : CounterInv w i.val j.val) :
    (2 * (i.val : ℤ) + 2) - (2 * (j.val : ℤ) + 2 + (w : ℤ)) ≤ (w : ℤ) ∧
    (2 * (j.val : ℤ) + 2 + (w : ℤ)) - (2 * (i.val : ℤ) + 2) ≤ (w : ℤ) := by
  obtain ⟨h1, h2⟩ := h
  constructor <;> omega

/-- **在线上界（R3）**：`K = n − w` 档饱和计数器 `+`/`−` 均保持不变式，读数分子误差 ≤ `w`；
「四种边界分别验」对应 `+` 的 `min` 分支与 `−` 的截断分支。 -/
theorem grid_online_upper {n K w : Nat} (hK : 1 ≤ K) (hKw : K + w = n) :
    ∀ (i : Fin n) (j : Fin K), CounterInv w i.val j.val →
      (CounterInv w (cplus i).val (cplusK hK j).val ∧
       CounterInv w (cminus i).val (cminusK j).val ∧
       ((2 * (i.val : ℤ) + 2) - (2 * (j.val : ℤ) + 2 + (w : ℤ)) ≤ (w : ℤ) ∧
        (2 * (j.val : ℤ) + 2 + (w : ℤ)) - (2 * (i.val : ℤ) + 2) ≤ (w : ℤ))) := by
  intro i j h
  exact ⟨counterInv_cplus hK hKw h, counterInv_cminus h, counter_read_error hKw h⟩

/-- **在线上界（ε 形式）**：取 `ε = A/B` 且题书条件 `w ≤ 2(n+1)ε`
（等价整数形式 `w*B ≤ 2(n+1)A`），则读数误差满足 `|p i − b j| ≤ ε`，
写成整数不等式 `|…| * B ≤ 2(n+1)A` 的两侧。 -/
theorem grid_online_upper_eps {n K w A B : Nat} (_hK : 1 ≤ K) (_hKw : K + w = n)
    (hAB : w * B ≤ 2 * (n + 1) * A) :
    ∀ (i : Fin n) (j : Fin K), CounterInv w i.val j.val →
      (((2 * (i.val : ℤ) + 2) - (2 * (j.val : ℤ) + 2 + (w : ℤ))) * (B : ℤ) ≤
        2 * ((n : ℤ) + 1) * (A : ℤ) ∧
       ((2 * (j.val : ℤ) + 2 + (w : ℤ)) - (2 * (i.val : ℤ) + 2)) * (B : ℤ) ≤
        2 * ((n : ℤ) + 1) * (A : ℤ)) := by
  intro i j h
  obtain ⟨e1, e2⟩ := counter_read_error _hKw h
  constructor
  · calc ((2 * (i.val : ℤ) + 2) - (2 * (j.val : ℤ) + 2 + (w : ℤ))) * (B : ℤ)
        ≤ (w : ℤ) * (B : ℤ) := mul_le_mul_of_nonneg_right e1 (by positivity)
    _ = ((w * B : Nat) : ℤ) := by push_cast; ring
    _ ≤ ((2 * (n + 1) * A : Nat) : ℤ) := by exact_mod_cast hAB
    _ = 2 * ((n : ℤ) + 1) * (A : ℤ) := by push_cast; ring
  · calc ((2 * (j.val : ℤ) + 2 + (w : ℤ)) - (2 * (i.val : ℤ) + 2)) * (B : ℤ)
        ≤ (w : ℤ) * (B : ℤ) := mul_le_mul_of_nonneg_right e2 (by positivity)
    _ = ((w * B : Nat) : ℤ) := by push_cast; ring
    _ ≤ ((2 * (n + 1) * A : Nat) : ℤ) := by exact_mod_cast hAB
    _ = 2 * ((n : ℤ) + 1) * (A : ℤ) := by push_cast; ring

/-! ## 迭代引理：单步交换 ⇒ 迭代交换（三处下界共用） -/

/-- 若单步满足 `f (h x) = g (f x)`，则迭代也满足 `f (h^[c] x) = g^[c] (f x)`。 -/
lemma iterate_map_of_comm {α β : Type*} {h : α → α} {g : β → β} {f : α → β}
    (hf : ∀ x, f (h x) = g (f x)) (c : Nat) (x : α) :
    f ((h^[c]) x) = (g^[c]) (f x) := by
  induction c generalizing x with
  | zero => simp
  | succ c ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hf, ih]

/-- `Nat.succ` 迭代 `d` 次即加 `d`。 -/
lemma succ_iterate (d s : Nat) : (Nat.succ^[d]) s = s + d := by
  induction d generalizing s with
  | zero => simp
  | succ d ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [Nat.succ_eq_add_one]
      omega

/-! ## 在线上界与下界的桥：学生沿 `+` 走 `d` 步 -/
/-- 学生机沿 `+` 走 `d` 步：`F (s+d) = g^[d] (F s)`。 -/
lemma student_step_iterate {m : Nat} {F : Nat → Fin m} {g : Fin m → Fin m}
    (hstep : ∀ s, F (s + 1) = g (F s)) (s d : Nat) :
    F (s + d) = (g^[d]) (F s) := by
  have h := iterate_map_of_comm (h := Nat.succ) (g := g) (f := F)
    (fun x => hstep x) d s
  rwa [succ_iterate] at h

/-! ## 在线下界：`K = n − w` 个可达学生状态两两不同

题书 §R3 下界：取空词到 `+^(K−1)` 的 `K` 个学生状态。若第 `i<j≤K−1` 步重复，
则沿 `+` 周期返回第 `i` 步的状态，直到真机饱和于 `n−1`；该学生状态同时面对
`i` 与 `n−1`，跨度至少 `w+1`，与「同一学生状态跨度 ≤ `w`」矛盾。 -/

/-- 第 `i<j` 步学生状态相等则矛盾：周期回到第 `i` 步状态时真机已饱和。 -/
lemma online_no_merge {n w K m : Nat} (hK : K + w = n) {F : Nat → Fin m}
    {g : Fin m → Fin m} (hstep : ∀ s, F (s + 1) = g (F s))
    (hfits : ∀ s1 s2 : Nat, F s1 = F s2 →
      SpanNat w (min s1 (n - 1)) (min s2 (n - 1)))
    {i j : Nat} (hlt : i < j) (hjK : j < K) (heq : F i = F j) : False := by
  have hd : 1 ≤ j - i := by omega
  have hper : ∀ t, F (i + t * (j - i)) = F i := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
        have he : i + (t + 1) * (j - i) = (i + t * (j - i)) + (j - i) := by ring
        rw [he, student_step_iterate hstep, ih, ← student_step_iterate hstep i (j - i)]
        have hy : i + (j - i) = j := by omega
        rw [hy, heq]
  have hb := hfits i (i + (n - 1) * (j - i)) (hper (n - 1)).symm
  obtain ⟨_, hb2⟩ := hb
  have hmin1 : min i (n - 1) = i := by
    rw [min_eq_left]
    omega
  have hs : n - 1 ≤ i + (n - 1) * (j - i) := by
    have hm := Nat.mul_le_mul_left (n - 1) hd
    omega
  have hmin2 : min (i + (n - 1) * (j - i)) (n - 1) = n - 1 := min_eq_right hs
  rw [hmin1, hmin2] at hb2
  omega

/-- **在线下界（R3）**：满足「同一学生状态跨度 ≤ `w`」的在线学生，沿 `+` 的前 `K = n − w` 个状态两两不同，故 `m ≥ K`。 -/
theorem grid_online_lower {n w K m : Nat} (hK : K + w = n)
    (F : Nat → Fin m) (g : Fin m → Fin m) (hstep : ∀ s, F (s + 1) = g (F s))
    (hfits : ∀ s1 s2 : Nat, F s1 = F s2 →
      SpanNat w (min s1 (n - 1)) (min s2 (n - 1))) :
    K ≤ m := by
  have hinj : Function.Injective (fun t : Fin K => F t.val) := by
    intro x y hxy
    by_contra hne
    have hv : x.val ≠ y.val := fun hv => hne (Fin.ext hv)
    rcases lt_or_gt_of_ne hv with hlt | hgt
    · exact online_no_merge hK hstep hfits hlt y.isLt hxy
    · exact online_no_merge hK hstep hfits hgt x.isLt hxy.symm
  simpa using Fintype.card_le_of_injective (fun t : Fin K => F t.val) hinj

/-! ## 固定函数（同态）下界：`w < n−1` 时固定函数只能单射

题书 §R3：若固定函数合并 `i<j`，同施 `j−1` 次饱和减一就合并 `0` 与 `1`；
依次加一迫使所有相邻档合并，因而只能用一个状态——但那需要跨度 `n−1 ≤ w`。 -/

/-- 饱和减一的 `c` 次迭代就是截断减法：`val = i−c`。 -/
lemma cminus_iterate_val {n : Nat} (c : Nat) (i : Fin n) :
    ((cminus^[c]) i).val = i.val - c := by
  induction c generalizing i with
  | zero => simp
  | succ c ih =>
      rw [Function.iterate_succ_apply']
      simp only [cminus]
      rw [ih]
      omega

/-- 合并 `i<j` 的固定函数必合并 `0` 与 `1`（同施 `j−1` 次减一）。 -/
lemma fin_zero_one_of_merge {n m : Nat} (hn : 2 ≤ n) {f : Fin n → Fin m}
    {gm : Fin m → Fin m} (hm : ∀ i, f (cminus i) = gm (f i))
    {a b : Fin n} (hab : f a = f b) (hlt : a.val < b.val) :
    f ⟨0, by omega⟩ = f ⟨1, by omega⟩ := by
  have h1 := iterate_map_of_comm hm (b.val - 1) a
  have h2 := iterate_map_of_comm hm (b.val - 1) b
  rw [hab] at h1
  have e1 : (cminus^[b.val - 1]) a = ⟨0, by omega⟩ := by
    apply Fin.ext
    rw [cminus_iterate_val]
    show a.val - (b.val - 1) = 0
    omega
  have e2 : (cminus^[b.val - 1]) b = ⟨1, by omega⟩ := by
    apply Fin.ext
    rw [cminus_iterate_val]
    show b.val - (b.val - 1) = 1
    omega
  rw [e1] at h1
  rw [e2] at h2
  exact h1.trans h2.symm

/-- 合并 `0,1` 后沿 `+` 链：固定函数把所有档位都并到 `f 0`。 -/
lemma fin_chain {n m : Nat} (hn : 2 ≤ n) {f : Fin n → Fin m} {gp : Fin m → Fin m}
    (hp : ∀ i, f (cplus i) = gp (f i)) (h01 : f ⟨0, by omega⟩ = f ⟨1, by omega⟩) :
    ∀ (k : Nat) (hk : k < n), f ⟨0, by omega⟩ = f ⟨k, hk⟩ := by
  intro k
  induction k with
  | zero => intro hk; rfl
  | succ k ih =>
      intro hk
      have hk' : k < n := by omega
      have hstep : f ⟨k + 1, hk⟩ = gp (f ⟨k, hk'⟩) := by
        have h := hp (⟨k, hk'⟩ : Fin n)
        have e : cplus (⟨k, hk'⟩ : Fin n) = ⟨k + 1, hk⟩ := by
          apply Fin.ext
          simp only [cplus, Fin.val_mk]
          rw [min_eq_left]
          omega
        rw [e] at h
        exact h
      have hg0 : gp (f ⟨0, by omega⟩) = f ⟨0, by omega⟩ := by
        have h := hp (⟨0, by omega⟩ : Fin n)
        have e : cplus (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := by
          apply Fin.ext
          simp only [cplus, Fin.val_mk]
          rw [min_eq_left]
          omega
        rw [e] at h
        exact h.symm.trans h01.symm
      rw [hstep, ← ih hk']
      exact hg0.symm

/-- **固定函数下界（R3）**：`w < n−1` 时，若学生是固定函数 `f` 且满足同态条件
`f(F_a x) = G_a (f x)` 与跨度条件，则 `f` 必为单射。 -/
theorem grid_hom_lower {n w m : Nat} (hn : 2 ≤ n) (hw : w < n - 1)
    (f : Fin n → Fin m) (gp gm : Fin m → Fin m)
    (hp : ∀ i, f (cplus i) = gp (f i)) (hm : ∀ i, f (cminus i) = gm (f i))
    (hfits : ∀ i j : Fin n, f i = f j → SpanLe w i j) : Function.Injective f := by
  intro a b hab
  by_contra hne
  have hv : a.val ≠ b.val := fun hv => hne (Fin.ext hv)
  have key : ∀ {x y : Fin n}, f x = f y → x.val < y.val → False := by
    intro x y hxy hlt
    have h01 := fin_zero_one_of_merge hn hm hxy hlt
    have hchain := fin_chain hn hp h01 (n - 1) (by omega)
    have hspan := hfits ⟨0, by omega⟩ ⟨n - 1, by omega⟩ hchain
    obtain ⟨_, h2⟩ := hspan
    have h2' : n - 1 ≤ w := by simpa using h2
    omega
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · exact key hab hlt
  · exact key hab.symm hgt

/-- **固定函数下界（状态数形式）**：`w < n−1` 时 `C_hom = n`，即学生状态数 `m ≥ n`。 -/
theorem grid_hom_lower_card {n w m : Nat} (hn : 2 ≤ n) (hw : w < n - 1)
    (f : Fin n → Fin m) (gp gm : Fin m → Fin m)
    (hp : ∀ i, f (cplus i) = gp (f i)) (hm : ∀ i, f (cminus i) = gm (f i))
    (hfits : ∀ i j : Fin n, f i = f j → SpanLe w i j) : n ≤ m := by
  have hinj := grid_hom_lower hn hw f gp gm hp hm hfits
  simpa using Fintype.card_le_of_injective f hinj

end MathlibEnv.V6R20.Grid
