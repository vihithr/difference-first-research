/-
# MathlibEnv.V5.Blocks

Ω4.3-U：单批回传（三批消息）上界构造，对应题书 `plan_v5/15` §3 与 §8.1 的 `fm_one_upper`。

## 构造（题书 §3）

把 `4m` 个坐标按 `Fm` 的约定分四段（`Core.fcIdxFinEquiv` 是 `((x|y)|(u|v))` 的编号）：

* `bxX m i`、`bxY m i`：`x_i`、`y_i`；
* `bxU m i`、`bxV m i`：`u_i`、`v_i`。

对两族分块 `I`、`J`（`Blocks m`，互不约束），协议为三批：

1. **B → A**：第一族每块 `I_i` 的每个三选一赋值 `σ : I_i → Fin 3` 送一条
   `r_{I_i,σ} = ∏_{k∈I_i} w_{k,σ(k)}`（`w = (x, y, xy)`）；
   第二族每块 `J_j` 的每个非空子集 `∅ ≠ U ⊆ J_j` 送一条 `d_{J_j,U} = ∏_{k∈U} u_k v_k`。
2. **A → B**：每块一位，第一族送 `⊕_σ r = R_{I_i}`，第二族送 `1 ⊕ ⊕_U d = D_{J_j}`。
3. **B → A**：恰好两位，送 `∏_I R_I` 与 `(∏_I R_I)(∏_J D_J)`。

A 的末端本地异或 `z' ⊕ z'' = R_m(1+D_m) = F_m`，不计入消息数。

## 交付

* 两个 `ZMod 2` 乘法展开：`∏_{k∈s}(x_k+y_k+x_ky_k) = ∑_{σ} ∏ w`、`∏(1+uv) = 1 + ∑_{∅≠U}`；
* 位数精确：`forward = ForwardTerms I J + 2`、`back = I.numBlocks + J.numBlocks`、`lastBatch = 2`；
* 主定理 `fm_one_upper`。

第一批条数恰为题书 §3 的 `∑_I 3^{|I|} + ∑_J (2^{|J|} − 1)`。
（`Core.ForwardTerms` 早先的写法因 `∑` 体优先级使 `−1` 落在求和之外；root 已把 `Core.lean`
修正为 `∑ j, (2 ^ (J.blk j).card - 1)`。本文件随之删除了旧版为对齐该旧接口而加的
`J.k − 1` 条填充消息，现在 `Fwd` 就是两部分自然之和，直接对应题书 §3。）

全部证明只依赖 Mathlib 标准手段：无占位证明、无自定义公理、无内核外求值、无非安全构造。
-/
import MathlibEnv.V5.Protocol

open Finset
open scoped BigOperators

namespace MathlibEnv.V5

/-! ## 1. 坐标嵌入 -/

/-- `x`/`y` 段：`Fin m ⊕ Fin m → Fin (4m)`。 -/
noncomputable def bxI (m : ℕ) (p : Fin m ⊕ Fin m) : Fin (4 * m) :=
  fcIdxFinEquiv m (Sum.inl p)

/-- `u`/`v` 段：`Fin m ⊕ Fin m → Fin (4m)`。 -/
noncomputable def bxJ (m : ℕ) (p : Fin m ⊕ Fin m) : Fin (4 * m) :=
  fcIdxFinEquiv m (Sum.inr p)

/-- 坐标 `x_i`。 -/
noncomputable def bxX (m : ℕ) (i : Fin m) : Fin (4 * m) := bxI m (Sum.inl i)

/-- 坐标 `y_i`。 -/
noncomputable def bxY (m : ℕ) (i : Fin m) : Fin (4 * m) := bxI m (Sum.inr i)

/-- 坐标 `u_i`。 -/
noncomputable def bxU (m : ℕ) (i : Fin m) : Fin (4 * m) := bxJ m (Sum.inl i)

/-- 坐标 `v_i`。 -/
noncomputable def bxV (m : ℕ) (i : Fin m) : Fin (4 * m) := bxJ m (Sum.inr i)

theorem bxI_inj (m : ℕ) : Function.Injective (bxI m) := by
  intro a b h
  have h' := (fcIdxFinEquiv m).injective h
  simpa using h'

theorem bxJ_inj (m : ℕ) : Function.Injective (bxJ m) := by
  intro a b h
  have h' := (fcIdxFinEquiv m).injective h
  simpa using h'

theorem bxI_ne_bxJ (m : ℕ) (p q : Fin m ⊕ Fin m) : bxI m p ≠ bxJ m q := by
  intro h
  have h' := (fcIdxFinEquiv m).injective h
  exact Sum.inl_ne_inr h'

/-- `F_m` 在四段坐标上的展开形式（核对坐标落点：`x_i, y_i, u_i, v_i` 各就各位）。 -/
theorem bxFm_eq (m : ℕ) (x : Vec (4 * m)) :
    Fm m x =
      (∏ i : Fin m, (x (bxX m i) + x (bxY m i) + x (bxX m i) * x (bxY m i))) *
        (1 + ∏ i : Fin m, (1 + x (bxU m i) * x (bxV m i))) := rfl

/-- 坐标落点核对：`x_i` 与 `y_i` 是**不同**的坐标（`i` 相同）。 -/
example (m : ℕ) (i : Fin m) : bxX m i ≠ bxY m i := by
  intro h
  have h' : (Sum.inl (Sum.inl i) : (Fin m ⊕ Fin m) ⊕ (Fin m ⊕ Fin m)) = Sum.inl (Sum.inr i) :=
    (fcIdxFinEquiv m).injective h
  exact Sum.inl_ne_inr (Sum.inl.inj h')

/-- 坐标落点核对：`u_i` 与 `v_i` 是**不同**的坐标（`i` 相同）。 -/
example (m : ℕ) (i : Fin m) : bxU m i ≠ bxV m i := by
  intro h
  have h' : (Sum.inr (Sum.inl i) : (Fin m ⊕ Fin m) ⊕ (Fin m ⊕ Fin m)) = Sum.inr (Sum.inr i) :=
    (fcIdxFinEquiv m).injective h
  exact Sum.inl_ne_inr (Sum.inr.inj h')

/-- 坐标落点核对：`x/y` 段与 `u/v` 段互不相交。 -/
example (m : ℕ) (i j : Fin m) : bxX m i ≠ bxU m j := bxI_ne_bxJ m _ _

/-- 坐标落点核对：`F_m` 恰好是四段坐标上的 `R_m · T_m`（`rfl` 级，故落点确定）。 -/
example (m : ℕ) (x : Vec (4 * m)) :
    Fm m x =
      (∏ i : Fin m, (x (bxX m i) + x (bxY m i) + x (bxX m i) * x (bxY m i))) *
        (1 + ∏ i : Fin m, (1 + x (bxU m i) * x (bxV m i))) := rfl

/-- 目标函数的两族乘积。 -/
noncomputable def bxR (m : ℕ) (x : Vec (4 * m)) : ZMod 2 :=
  ∏ i : Fin m, (x (bxX m i) + x (bxY m i) + x (bxX m i) * x (bxY m i))

/-- 第二族乘积 `D_m = ∏(1 + u_i v_i)`。 -/
noncomputable def bxD (m : ℕ) (x : Vec (4 * m)) : ZMod 2 :=
  ∏ i : Fin m, (1 + x (bxU m i) * x (bxV m i))

theorem bxFm_eq' (m : ℕ) (x : Vec (4 * m)) : Fm m x = bxR m x * (1 + bxD m x) := rfl

/-! ## 2. 第一族的单项式与乘积恒等式 -/

section Monomials

/-- 三选一单项式的原坐标集：`0 ↦ x_k`、`1 ↦ y_k`、`2 ↦ x_k y_k`。 -/
noncomputable def bxsF (m : ℕ) (k : Fin m) (c : Fin 3) : Finset (Fin m ⊕ Fin m) :=
  if c = 0 then {Sum.inl k} else if c = 1 then {Sum.inr k} else {Sum.inl k, Sum.inr k}

/-- 三选一单项式在 `ZMod 2` 上的值。 -/
noncomputable def bxValF (m : ℕ) (x : Vec (4 * m)) (k : Fin m) (c : Fin 3) : ZMod 2 :=
  if c = 0 then x (bxX m k) else if c = 1 then x (bxY m k) else x (bxX m k) * x (bxY m k)

/-- 三选一单项式落在 `{inl k, inr k}` 内。 -/
theorem bxsF_subset {m : ℕ} (k : Fin m) (c : Fin 3) :
    bxsF m k c ⊆ ({Sum.inl k, Sum.inr k} : Finset (Fin m ⊕ Fin m)) := by
  unfold bxsF
  split_ifs <;> simp

/-- 不同 `k` 的两两配对互不相交。 -/
theorem bxPair_disjoint {m : ℕ} {k k' : Fin m} (h : k ≠ k') :
    Disjoint ({Sum.inl k, Sum.inr k} : Finset (Fin m ⊕ Fin m))
      ({Sum.inl k', Sum.inr k'} : Finset (Fin m ⊕ Fin m)) := by
  rw [Finset.disjoint_left]
  intro a ha ha'
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha ha'
  rcases ha with rfl | rfl <;> rcases ha' with h1 | h1
  · exact h (Sum.inl.inj h1)
  · exact Sum.inl_ne_inr h1
  · exact Sum.inr_ne_inl h1
  · exact h (Sum.inr.inj h1)

theorem bxsF_disjoint {m : ℕ} {k k' : Fin m} (h : k ≠ k') (c c' : Fin 3) :
    Disjoint (bxsF m k c) (bxsF m k' c') :=
  Disjoint.mono (bxsF_subset k c) (bxsF_subset k' c') (bxPair_disjoint h)

theorem bxValF_zero (m : ℕ) (x : Vec (4 * m)) (k : Fin m) :
    bxValF m x k 0 = x (bxX m k) := by
  simp [bxValF]

theorem bxValF_one (m : ℕ) (x : Vec (4 * m)) (k : Fin m) :
    bxValF m x k 1 = x (bxY m k) := by
  have h : ¬((1 : Fin 3) = 0) := by decide
  simp [bxValF, h]

theorem bxValF_two (m : ℕ) (x : Vec (4 * m)) (k : Fin m) :
    bxValF m x k 2 = x (bxX m k) * x (bxY m k) := by
  have h0 : ¬((2 : Fin 3) = 0) := by decide
  have h1 : ¬((2 : Fin 3) = 1) := by decide
  simp [bxValF, h0, h1]

/-- 第一族块的单个单项式坐标集（`Fin (4m)` 上）。 -/
noncomputable def bxWF (m : ℕ) (k : Fin m) (c : Fin 3) : Finset (Fin (4 * m)) :=
  (bxsF m k c).image (bxI m)

/-- 单个单项式在原始坐标上的乘积。 -/
theorem prod_bxsF {m : ℕ} (x : Vec (4 * m)) (k : Fin m) (c : Fin 3) :
    ∏ i ∈ bxsF m k c, x (bxI m i) = bxValF m x k c := by
  have hne01 : ¬((1 : Fin 3) = 0) := by decide
  have hne20 : ¬((2 : Fin 3) = 0) := by decide
  have hne21 : ¬((2 : Fin 3) = 1) := by decide
  fin_cases c <;> simp [bxsF, bxValF, bxX, bxY, hne01, hne20, hne21]

theorem prod_bxWF {m : ℕ} (x : Vec (4 * m)) (k : Fin m) (c : Fin 3) :
    ∏ a ∈ bxWF m k c, x a = bxValF m x k c := by
  have hinj : Set.InjOn (bxI m) ↑(bxsF m k c) := fun a _ b _ h => bxI_inj m h
  unfold bxWF
  rw [Finset.prod_image (f := fun a => x a) hinj]
  exact prod_bxsF x k c

/-- 第一族一个块在全部 `σ` 上的单项式坐标集之并。 -/
noncomputable def bxWI {m : ℕ} (s : Finset (Fin m)) (σ : ↥s → Fin 3) :
    Finset (Fin (4 * m)) :=
  (s.attach.biUnion (fun k => bxsF m k.1 (σ k))).image (bxI m)

theorem prod_bxWI {m : ℕ} (x : Vec (4 * m)) (s : Finset (Fin m)) (σ : ↥s → Fin 3) :
    ∏ a ∈ bxWI s σ, x a = ∏ k : ↥s, bxValF m x k.1 (σ k) := by
  have hinj : Set.InjOn (bxI m) ↑(s.attach.biUnion (fun k => bxsF m k.1 (σ k))) :=
    fun a _ b _ h => bxI_inj m h
  unfold bxWI
  rw [Finset.prod_image (f := fun a => x a) hinj]
  rw [Finset.prod_biUnion]
  · refine Finset.prod_congr rfl (fun k _ => prod_bxsF x k.1 (σ k))
  · intro k _ k' _ hne
    exact bxsF_disjoint (fun h => hne (Subtype.ext h)) (σ k) (σ k')

/-- **第一个乘法展开**：`∏_{k∈s}(x_k+y_k+x_ky_k) = ∑_{σ:s→Fin 3} ∏_{k} w_{k,σ(k)}`。 -/
theorem bx_prod_sum_three {m : ℕ} (s : Finset (Fin m)) (x : Vec (4 * m)) :
    (∏ k ∈ s, (x (bxX m k) + x (bxY m k) + x (bxX m k) * x (bxY m k)))
      = ∑ σ : ↥s → Fin 3, ∏ k : ↥s, bxValF m x k.1 (σ k) := by
  have h1 : ∀ k ∈ s, (x (bxX m k) + x (bxY m k) + x (bxX m k) * x (bxY m k))
      = ∑ c : Fin 3, bxValF m x k c := by
    intro k _
    rw [Fin.sum_univ_three, bxValF_zero, bxValF_one, bxValF_two]
  rw [Finset.prod_congr rfl h1]
  have hattach : (∏ k : ↥s, ∑ c : Fin 3, bxValF m x k.1 c)
      = ∏ k ∈ s, ∑ c : Fin 3, bxValF m x k c := by
    rw [Finset.univ_eq_attach s]
    exact Finset.prod_attach s (fun k => ∑ c : Fin 3, bxValF m x k c)
  rw [← hattach]
  rw [Finset.prod_univ_sum (fun _ : ↥s => (Finset.univ : Finset (Fin 3)))
    (fun (k : ↥s) (c : Fin 3) => bxValF m x k.1 c)]
  rw [Fintype.piFinset_univ]

/-! ## 3. 第二族的单项式与乘积恒等式 -/

/-- 第二族块 `S` 的单项式坐标集（`u_k v_k` 对，`k ∈ S`）。 -/
noncomputable def bxWJ {m : ℕ} (S : Finset (Fin m)) : Finset (Fin (4 * m)) :=
  (S.biUnion (fun k => ({Sum.inl k, Sum.inr k} : Finset (Fin m ⊕ Fin m)))).image (bxJ m)

theorem prod_bxWJ {m : ℕ} (x : Vec (4 * m)) (S : Finset (Fin m)) :
    ∏ a ∈ bxWJ S, x a = ∏ k ∈ S, (x (bxU m k) * x (bxV m k)) := by
  have hinj : Set.InjOn (bxJ m) ↑(S.biUnion (fun k => ({Sum.inl k, Sum.inr k} : Finset (Fin m ⊕ Fin m)))) :=
    fun a _ b _ h => bxJ_inj m h
  unfold bxWJ
  rw [Finset.prod_image (f := fun a => x a) hinj]
  rw [Finset.prod_biUnion]
  · refine Finset.prod_congr rfl (fun k _ => ?_)
    rw [Finset.prod_pair (by simp : (Sum.inl k : Fin m ⊕ Fin m) ≠ Sum.inr k)]
    rfl
  · intro k _ k' _ hne
    exact bxPair_disjoint hne

/-- **第二个乘法展开**：`∏_{k∈S}(1+u_kv_k) = 1 + ∑_{∅≠U⊆S} ∏_{k∈U} u_kv_k`（`ZMod 2` 中 `1+1=0`）。 -/
theorem bx_prod_one_add {m : ℕ} (S : Finset (Fin m)) (x : Vec (4 * m)) :
    (∏ k ∈ S, (1 + x (bxU m k) * x (bxV m k)))
      = 1 + ∑ U ∈ S.powerset.erase ∅, ∏ k ∈ U, (x (bxU m k) * x (bxV m k)) := by
  rw [Finset.prod_one_add]
  rw [← Finset.sum_erase_add (s := S.powerset)
    (f := fun U => ∏ k ∈ U, (x (bxU m k) * x (bxV m k)))
    (a := ∅) (Finset.empty_mem_powerset S)]
  rw [Finset.prod_empty]
  exact add_comm _ _

end Monomials

/-! ## 4. 分块乘积引理 -/

theorem Blocks.prod_blocks {m : ℕ} (I : Blocks m) (f : Fin m → ZMod 2) :
    (∏ i : Fin I.k, ∏ k ∈ I.blk i, f k) = ∏ k : Fin m, f k := by
  have hdisj : ((Finset.univ : Finset (Fin I.k)) : Set (Fin I.k)).PairwiseDisjoint I.blk := by
    intro i _ j _ hij
    exact I.disjoint i j hij
  rw [← Finset.prod_biUnion (s := (Finset.univ : Finset (Fin I.k))) (t := I.blk) (f := f) hdisj]
  rw [I.cover]

/-! ## 5. 协议的消息指数类型与计数 -/

/-- 第一族 B→A 消息：块 `I_i` 的三选一赋值 `σ : ↑(I_i) → Fin 3`。 -/
abbrev bxFamI {m : ℕ} (I : Blocks m) : Type := Σ i : Fin I.k, (↥(I.blk i) → Fin 3)

/-- 第二族 B→A 消息：块 `J_j` 的非空子集 `U`。 -/
abbrev bxFamJ {m : ℕ} (J : Blocks m) : Type := Σ j : Fin J.k, ↥((J.blk j).powerset.erase ∅)

/-- 全部 B→A 消息：第一族 ⊕（第二族 ⊕ 最后两位），**无填充消息**。 -/
abbrev bxFwd {m : ℕ} (I J : Blocks m) : Type :=
  bxFamI I ⊕ (bxFamJ J ⊕ Fin 2)

/-- 第一族消息条数 `∑_I 3^{|I|}`。 -/
theorem bxCardFamI {m : ℕ} (I : Blocks m) :
    Fintype.card (bxFamI I) = ∑ i : Fin I.k, 3 ^ (I.blk i).card := by
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Fintype.card_fun, Fintype.card_coe]
  simp

/-- 第二族消息条数 `∑_J (2^{|J|} − 1)`。 -/
theorem bxCardFamJ {m : ℕ} (J : Blocks m) :
    Fintype.card (bxFamJ J) = ∑ j : Fin J.k, (2 ^ (J.blk j).card - 1) := by
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.empty_mem_powerset (J.blk j)),
    Finset.card_powerset]

/-- `ForwardTerms` 按题书 §3 的展开式：`∑_I 3^{|I|} + ∑_J (2^{|J|} − 1)`。 -/
theorem bxForwardTerms_unfold {m : ℕ} (I J : Blocks m) :
    I.ForwardTerms J =
      (∑ i : Fin I.k, 3 ^ (I.blk i).card) + ∑ j : Fin J.k, (2 ^ (J.blk j).card - 1) := rfl

/-- 分块非空（`m ≥ 1` 时）。 -/
theorem bxBlocks_pos {m : ℕ} (hm : 1 ≤ m) (B : Blocks m) : 0 < B.k := by
  rcases Nat.eq_zero_or_pos B.k with h | h
  · exfalso
    have hz : (∑ i : Fin B.k, (B.blk i).card) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hi : i.val < B.k := i.isLt
      omega
    have hs := Blocks.sum_blockSize B
    omega
  · exact h

/-- 第一族正向消息。 -/
noncomputable def bxFwdIF {m : ℕ} (I J : Blocks m) (i : Fin I.k)
    (σ : ↥(I.blk i) → Fin 3) : bxFwd I J :=
  Sum.inl ⟨i, σ⟩

/-- 第二族正向消息。 -/
noncomputable def bxFwdJF {m : ℕ} (I J : Blocks m) (j : Fin J.k)
    (U : ↥((J.blk j).powerset.erase ∅)) : bxFwd I J :=
  Sum.inr (Sum.inl ⟨j, U⟩)

/-- 第三批（最后两位）的消息。 -/
noncomputable def bxFwdL {m : ℕ} (I J : Blocks m) (k : Fin 2) : bxFwd I J :=
  Sum.inr (Sum.inr k)

theorem bxFwdL_ne {m : ℕ} (I J : Blocks m) : bxFwdL I J 0 ≠ bxFwdL I J 1 := by
  have h : ¬((0 : Fin 2) = 1) := by decide
  simp [bxFwdL, h]

/-! ## 6. 协议各字段 -/

/-- B→A 消息的发送时刻：前两族 `0`，最后两位 `b + 3`。 -/
noncomputable def bxFtime {m : ℕ} (I J : Blocks m) : bxFwd I J → ℕ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr _) => I.k + J.k + 3

/-- B→A 消息引用的原坐标。 -/
noncomputable def bxFxs {m : ℕ} (I J : Blocks m) : bxFwd I J → Finset (Fin (4 * m))
  | Sum.inl s => bxWI (I.blk s.1) s.2
  | Sum.inr (Sum.inl s) => bxWJ s.2.1
  | Sum.inr (Sum.inr _) => ∅

/-- 第三批第一条线引用的回传：全部第一类聚合。 -/
noncomputable def bxDepsL0 {m : ℕ} (I J : Blocks m) : Finset (Fin (I.k + J.k)) :=
  Finset.univ.image (fun i : Fin I.k => finSumFinEquiv (Sum.inl i))

/-- B→A 消息引用的回传编号。 -/
noncomputable def bxFdeps {m : ℕ} (I J : Blocks m) : bxFwd I J → Finset (Fin (I.k + J.k))
  | Sum.inl _ => ∅
  | Sum.inr (Sum.inl _) => ∅
  | Sum.inr (Sum.inr k) => if k = 0 then bxDepsL0 I J else Finset.univ

/-- A→B 消息引用的 B→A 消息。 -/
noncomputable def bxDepsB {m : ℕ} (I J : Blocks m) : Fin I.k ⊕ Fin J.k → Finset (bxFwd I J)
  | Sum.inl i => Finset.univ.image (fun σ : ↥(I.blk i) → Fin 3 => bxFwdIF I J i σ)
  | Sum.inr j => Finset.univ.image (fun U : ↥((J.blk j).powerset.erase ∅) => bxFwdJF I J j U)

/-- A→B 消息的常数位：第一类 `0`，第二类 `1`。 -/
noncomputable def bxBconst {m : ℕ} (I J : Blocks m) : Fin I.k ⊕ Fin J.k → Bool
  | Sum.inl _ => false
  | Sum.inr _ => true

theorem bxBconst_inl {m : ℕ} (I J : Blocks m) (a : Fin I.k) :
    bxBconst I J (Sum.inl a) = false := rfl

theorem bxBconst_inr {m : ℕ} (I J : Blocks m) (b : Fin J.k) :
    bxBconst I J (Sum.inr b) = true := rfl

theorem bxDepsB_inl {m : ℕ} (I J : Blocks m) (a : Fin I.k) :
    bxDepsB I J (Sum.inl a) =
      Finset.univ.image (fun σ : ↥(I.blk a) → Fin 3 => bxFwdIF I J a σ) := rfl

theorem bxDepsB_inr {m : ℕ} (I J : Blocks m) (b : Fin J.k) :
    bxDepsB I J (Sum.inr b) =
      Finset.univ.image (fun U : ↥((J.blk b).powerset.erase ∅) => bxFwdJF I J b U) := rfl

theorem bxFtime_I {m : ℕ} (I J : Blocks m) (i : Fin I.k) (σ : ↥(I.blk i) → Fin 3) :
    bxFtime I J (bxFwdIF I J i σ) = 0 := rfl

theorem bxFtime_J {m : ℕ} (I J : Blocks m) (j : Fin J.k) (U : ↥((J.blk j).powerset.erase ∅)) :
    bxFtime I J (bxFwdJF I J j U) = 0 := rfl

theorem bxFtime_L {m : ℕ} (I J : Blocks m) (k : Fin 2) :
    bxFtime I J (bxFwdL I J k) = I.k + J.k + 3 := rfl

theorem bxFxs_I {m : ℕ} (I J : Blocks m) (i : Fin I.k) (σ : ↥(I.blk i) → Fin 3) :
    bxFxs I J (bxFwdIF I J i σ) = bxWI (I.blk i) σ := rfl

theorem bxFxs_J {m : ℕ} (I J : Blocks m) (j : Fin J.k) (U : ↥((J.blk j).powerset.erase ∅)) :
    bxFxs I J (bxFwdJF I J j U) = bxWJ U.1 := rfl

theorem bxFxs_L {m : ℕ} (I J : Blocks m) (k : Fin 2) : bxFxs I J (bxFwdL I J k) = ∅ := rfl

theorem bxFdeps_I {m : ℕ} (I J : Blocks m) (i : Fin I.k) (σ : ↥(I.blk i) → Fin 3) :
    bxFdeps I J (bxFwdIF I J i σ) = ∅ := rfl

theorem bxFdeps_J {m : ℕ} (I J : Blocks m) (j : Fin J.k) (U : ↥((J.blk j).powerset.erase ∅)) :
    bxFdeps I J (bxFwdJF I J j U) = ∅ := rfl

theorem bxFdeps_L0 {m : ℕ} (I J : Blocks m) :
    bxFdeps I J (bxFwdL I J 0) = bxDepsL0 I J := by
  show (if (0 : Fin 2) = 0 then bxDepsL0 I J else Finset.univ) = bxDepsL0 I J
  simp

theorem bxFdeps_L1 {m : ℕ} (I J : Blocks m) :
    bxFdeps I J (bxFwdL I J 1) = Finset.univ := by
  have h : ¬((1 : Fin 2) = 0) := by decide
  show (if (1 : Fin 2) = 0 then bxDepsL0 I J else Finset.univ) = Finset.univ
  simp [h]

/-! ## 7. 三批协议 -/

/-- **Ω4.3-U 的三批协议**：第一批送两族展开的全部正单项式，第二批每块一位，
第三批恰好两位。 -/
noncomputable abbrev bxProtocol {m : ℕ} (I J : Blocks m) : Protocol (4 * m) where
  Fwd := bxFwd I J
  instF := inferInstance
  decF := inferInstance
  b := I.k + J.k
  ftime := bxFtime I J
  btime := fun i => 2 + i.val
  fconst := fun _ => true
  fxs := bxFxs I J
  fdeps := bxFdeps I J
  bconst := fun i => bxBconst I J (finSumFinEquiv.symm i)
  bxs := fun _ => ∅
  bdeps := fun i => bxDepsB I J (finSumFinEquiv.symm i)
  oconst := false
  oxs := ∅
  odeps := {bxFwdL I J 0, bxFwdL I J 1}
  btime_mono := by
    intro i i' h
    show 2 + i.val < 2 + i'.val
    omega
  fwd_dep_lt := by
    intro j i hi
    rcases j with s | (s | k)
    · exact absurd hi (by simp [bxFdeps])
    · exact absurd hi (by simp [bxFdeps])
    · have hlt : i.val < I.k + J.k := i.isLt
      show 2 + i.val < I.k + J.k + 3
      omega
  bck_dep_lt := by
    intro i j hj
    obtain ⟨p, hp⟩ : ∃ p : Fin I.k ⊕ Fin J.k, finSumFinEquiv p = i :=
      ⟨_, (finSumFinEquiv).apply_symm_apply i⟩
    rw [← hp] at hj ⊢
    simp only [Equiv.symm_apply_apply] at hj
    rcases p with a | b
    · obtain ⟨σ, rfl⟩ : ∃ σ : ↥(I.blk a) → Fin 3, bxFwdIF I J a σ = j := by
        simpa [bxDepsB] using hj
      show (0 : ℕ) < 2 + (finSumFinEquiv (Sum.inl a)).val
      omega
    · obtain ⟨U, rfl⟩ : ∃ U : ↥((J.blk b).powerset.erase ∅), bxFwdJF I J b U = j := by
        simpa [bxDepsB] using hj
      show (0 : ℕ) < 2 + (finSumFinEquiv (Sum.inr b)).val
      omega

/-- 三批协议的正向条数恰为 `ForwardTerms I J + 2`（第一批即题书 §3 的
`∑_I 3^{|I|} + ∑_J (2^{|J|} − 1)` 条，加最后两位）。 -/
theorem bxForward {m : ℕ} (I J : Blocks m) :
    (bxProtocol I J).forward = I.ForwardTerms J + 2 := by
  have hcard : (bxProtocol I J).forward = Fintype.card (bxFwd I J) := rfl
  rw [hcard]
  show Fintype.card (bxFamI I ⊕ (bxFamJ J ⊕ Fin 2)) = _
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, bxCardFamI, bxCardFamJ,
    bxForwardTerms_unfold]
  omega

/-! ## 8. 逐消息求值与 `Realizes` -/

/-- 子类型求和转回 `S.powerset.erase ∅` 上的求和。 -/
theorem sum_subtype_powerset {m : ℕ} (S : Finset (Fin m)) (w : Fin m → ZMod 2) :
    (∑ U : ↥(S.powerset.erase ∅), ∏ k ∈ U.1, w k)
      = ∑ U ∈ S.powerset.erase ∅, ∏ k ∈ U, w k := by
  rw [Finset.univ_eq_attach (S.powerset.erase ∅)]
  exact Finset.sum_attach (S.powerset.erase ∅) (fun U : Finset (Fin m) => ∏ k ∈ U, w k)

/-- 第一族 B→A 消息的值：`∏_{k∈I_i} w_{k,σ(k)}`。 -/
theorem bxValFwdI {m : ℕ} (I J : Blocks m) (x : Vec (4 * m))
    (i : Fin I.k) (σ : ↥(I.blk i) → Fin 3) :
    (bxProtocol I J).val x (Sum.inl (bxFwdIF I J i σ))
      = ∏ k : ↥(I.blk i), bxValF m x k.1 (σ k) := by
  have hf : (bxProtocol I J).fconst (bxFwdIF I J i σ) = true := rfl
  have hx : (bxProtocol I J).fxs (bxFwdIF I J i σ) = bxWI (I.blk i) σ := rfl
  have hd : (bxProtocol I J).fdeps (bxFwdIF I J i σ) = ∅ := rfl
  rw [Protocol.val_fwd, hf, hx, hd]
  simp only [bit_true, Finset.prod_empty, mul_one, one_mul]
  exact prod_bxWI x (I.blk i) σ

/-- 第二族 B→A 消息的值：`∏_{k∈U} u_k v_k`。 -/
theorem bxValFwdJ {m : ℕ} (I J : Blocks m) (x : Vec (4 * m))
    (j : Fin J.k) (U : ↥((J.blk j).powerset.erase ∅)) :
    (bxProtocol I J).val x (Sum.inl (bxFwdJF I J j U))
      = ∏ k ∈ U.1, (x (bxU m k) * x (bxV m k)) := by
  have hf : (bxProtocol I J).fconst (bxFwdJF I J j U) = true := rfl
  have hx : (bxProtocol I J).fxs (bxFwdJF I J j U) = bxWJ U.1 := rfl
  have hd : (bxProtocol I J).fdeps (bxFwdJF I J j U) = ∅ := rfl
  rw [Protocol.val_fwd, hf, hx, hd]
  simp only [bit_true, Finset.prod_empty, mul_one, one_mul]
  exact prod_bxWJ x U.1

/-- 第一类回传：`R_{I_i} = ∏_{k∈I_i}(x_k+y_k+x_ky_k)`。 -/
theorem bxValBckI {m : ℕ} (I J : Blocks m) (x : Vec (4 * m)) (i : Fin I.k) :
    (bxProtocol I J).val x (Sum.inr (finSumFinEquiv (Sum.inl i)))
      = ∏ k ∈ I.blk i,
          (x (bxX m k) + x (bxY m k) + x (bxX m k) * x (bxY m k)) := by
  have hc : (bxProtocol I J).bconst (finSumFinEquiv (Sum.inl i)) = false := by
    show bxBconst I J (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) = false
    rw [Equiv.symm_apply_apply]
    exact bxBconst_inl I J i
  have hx : (bxProtocol I J).bxs (finSumFinEquiv (Sum.inl i)) = ∅ := rfl
  have hd : (bxProtocol I J).bdeps (finSumFinEquiv (Sum.inl i))
      = Finset.univ.image (fun σ : ↥(I.blk i) → Fin 3 => bxFwdIF I J i σ) := by
    show bxDepsB I J (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) = _
    rw [Equiv.symm_apply_apply]
    exact bxDepsB_inl I J i
  have hinj : Set.InjOn (fun σ : ↥(I.blk i) → Fin 3 => bxFwdIF I J i σ)
      ↑(Finset.univ : Finset (↥(I.blk i) → Fin 3)) := by
    intro a _ b _ h
    have h1 : (⟨i, a⟩ : Σ i : Fin I.k, (↥(I.blk i) → Fin 3)) = ⟨i, b⟩ := Sum.inl.inj h
    exact eq_of_heq (Sigma.mk.inj h1).2
  rw [Protocol.val_bck, hc, hx, hd]
  simp only [bit_false, Finset.sum_empty, zero_add]
  rw [Finset.sum_image (s := (Finset.univ : Finset (↥(I.blk i) → Fin 3)))
    (f := fun j => (bxProtocol I J).val x (Sum.inl j)) hinj]
  trans ∑ σ : ↥(I.blk i) → Fin 3, ∏ k : ↥(I.blk i), bxValF m x k.1 (σ k)
  · exact Finset.sum_congr rfl (fun σ _ => bxValFwdI I J x i σ)
  · exact (bx_prod_sum_three (I.blk i) x).symm

/-- 第二类回传：`D_{J_j} = ∏_{k∈J_j}(1+u_kv_k)`。 -/
theorem bxValBckJ {m : ℕ} (I J : Blocks m) (x : Vec (4 * m)) (j : Fin J.k) :
    (bxProtocol I J).val x (Sum.inr (finSumFinEquiv (Sum.inr j)))
      = ∏ k ∈ J.blk j, (1 + x (bxU m k) * x (bxV m k)) := by
  have hc : (bxProtocol I J).bconst (finSumFinEquiv (Sum.inr j)) = true := by
    show bxBconst I J (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = true
    rw [Equiv.symm_apply_apply]
    exact bxBconst_inr I J j
  have hx : (bxProtocol I J).bxs (finSumFinEquiv (Sum.inr j)) = ∅ := rfl
  have hd : (bxProtocol I J).bdeps (finSumFinEquiv (Sum.inr j))
      = Finset.univ.image (fun U : ↥((J.blk j).powerset.erase ∅) => bxFwdJF I J j U) := by
    show bxDepsB I J (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = _
    rw [Equiv.symm_apply_apply]
    exact bxDepsB_inr I J j
  have hinj : Set.InjOn (fun U : ↥((J.blk j).powerset.erase ∅) => bxFwdJF I J j U)
      ↑(Finset.univ : Finset (↥((J.blk j).powerset.erase ∅))) := by
    intro a _ b _ h
    have h1 : (⟨j, a⟩ : Σ j : Fin J.k, ↥((J.blk j).powerset.erase ∅)) = ⟨j, b⟩ :=
      Sum.inl.inj (Sum.inr.inj h)
    exact eq_of_heq (Sigma.mk.inj h1).2
  rw [Protocol.val_bck, hc, hx, hd]
  simp only [bit_true, Finset.sum_empty, add_zero]
  rw [Finset.sum_image (s := (Finset.univ : Finset (↥((J.blk j).powerset.erase ∅))))
    (f := fun j => (bxProtocol I J).val x (Sum.inl j)) hinj]
  trans (1 + ∑ U : ↥((J.blk j).powerset.erase ∅),
      ∏ k ∈ U.1, (x (bxU m k) * x (bxV m k)))
  · congr 1
    exact Finset.sum_congr rfl (fun U _ => bxValFwdJ I J x j U)
  · rw [sum_subtype_powerset]
    exact (bx_prod_one_add (J.blk j) x).symm

/-- 第三批第一条线的值：`R_m`。 -/
theorem bxValL0 {m : ℕ} (I J : Blocks m) (x : Vec (4 * m)) :
    (bxProtocol I J).val x (Sum.inl (bxFwdL I J 0)) = bxR m x := by
  have hf : (bxProtocol I J).fconst (bxFwdL I J 0) = true := rfl
  have hx : (bxProtocol I J).fxs (bxFwdL I J 0) = ∅ := rfl
  have hd : (bxProtocol I J).fdeps (bxFwdL I J 0) = bxDepsL0 I J :=
    bxFdeps_L0 I J
  rw [Protocol.val_fwd, hf, hx, hd]
  simp only [bit_true, Finset.prod_empty, mul_one, one_mul]
  have hinj : Set.InjOn (fun i : Fin I.k => finSumFinEquiv (m := I.k) (n := J.k) (Sum.inl i))
      ↑(Finset.univ : Finset (Fin I.k)) := by
    intro a _ b _ h
    exact Sum.inl.inj ((finSumFinEquiv (m := I.k) (n := J.k)).injective h)
  rw [show bxDepsL0 I J
      = Finset.univ.image (fun i : Fin I.k =>
          finSumFinEquiv (m := I.k) (n := J.k) (Sum.inl i)) from rfl]
  rw [Finset.prod_image (s := (Finset.univ : Finset (Fin I.k)))
    (f := fun i => (bxProtocol I J).val x (Sum.inr i)) hinj]
  unfold bxR
  trans ∏ i : Fin I.k, ∏ k ∈ I.blk i,
      (x (bxX m k) + x (bxY m k) + x (bxX m k) * x (bxY m k))
  · exact Finset.prod_congr rfl (fun i _ => bxValBckI I J x i)
  · exact Blocks.prod_blocks I (fun k => x (bxX m k) + x (bxY m k) + x (bxX m k) * x (bxY m k))

/-- 第三批第二条线的值：`R_m · D_m`。 -/
theorem bxValL1 {m : ℕ} (I J : Blocks m) (x : Vec (4 * m)) :
    (bxProtocol I J).val x (Sum.inl (bxFwdL I J 1)) = bxR m x * bxD m x := by
  have hf : (bxProtocol I J).fconst (bxFwdL I J 1) = true := rfl
  have hx : (bxProtocol I J).fxs (bxFwdL I J 1) = ∅ := rfl
  have hd : (bxProtocol I J).fdeps (bxFwdL I J 1) = Finset.univ := bxFdeps_L1 I J
  rw [Protocol.val_fwd, hf, hx, hd]
  simp only [bit_true, Finset.prod_empty, mul_one, one_mul]
  have hsplit : (∏ i : Fin (I.k + J.k), (bxProtocol I J).val x (Sum.inr i))
      = (∏ i : Fin I.k, (bxProtocol I J).val x (Sum.inr (finSumFinEquiv (Sum.inl i))))
        * ∏ j : Fin J.k, (bxProtocol I J).val x (Sum.inr (finSumFinEquiv (Sum.inr j))) := by
    rw [← Equiv.prod_comp (e := finSumFinEquiv)
      (g := fun i : Fin (I.k + J.k) => (bxProtocol I J).val x (Sum.inr i))]
    rw [Fintype.prod_sum_type]
  show (∏ i ∈ (Finset.univ : Finset (Fin (I.k + J.k))),
      (bxProtocol I J).val x (Sum.inr i)) = bxR m x * bxD m x
  rw [show (∏ i ∈ (Finset.univ : Finset (Fin (I.k + J.k))),
        (bxProtocol I J).val x (Sum.inr i))
      = ∏ i : Fin (I.k + J.k), (bxProtocol I J).val x (Sum.inr i) from rfl, hsplit]
  unfold bxR bxD
  rw [show (∏ i : Fin I.k, (bxProtocol I J).val x (Sum.inr (finSumFinEquiv (Sum.inl i))))
        = ∏ i : Fin I.k, ∏ k ∈ I.blk i,
            (x (bxX m k) + x (bxY m k) + x (bxX m k) * x (bxY m k)) from
          Finset.prod_congr rfl (fun i _ => bxValBckI I J x i),
      show (∏ j : Fin J.k, (bxProtocol I J).val x (Sum.inr (finSumFinEquiv (Sum.inr j))))
        = ∏ j : Fin J.k, ∏ k ∈ J.blk j, (1 + x (bxU m k) * x (bxV m k)) from
          Finset.prod_congr rfl (fun j _ => bxValBckJ I J x j)]
  rw [Blocks.prod_blocks, Blocks.prod_blocks]

/-- **逐输入求值正确**：三批协议实现 `F_m`。 -/
theorem bxRealizes {m : ℕ} (I J : Blocks m) :
    (bxProtocol I J).Realizes (Fm m) := by
  intro x
  have heval : (bxProtocol I J).eval x
      = bit (bxProtocol I J).oconst + (∑ a ∈ (bxProtocol I J).oxs, x a)
        + ∑ j ∈ (bxProtocol I J).odeps, (bxProtocol I J).val x (Sum.inl j) := rfl
  rw [heval]
  have hconst : (bxProtocol I J).oconst = false := rfl
  have hox : (bxProtocol I J).oxs = ∅ := rfl
  have hod : (bxProtocol I J).odeps = ({bxFwdL I J 0, bxFwdL I J 1} : Finset (bxFwd I J)) := rfl
  rw [hconst, hox, hod]
  rw [Finset.sum_pair (bxFwdL_ne I J)]
  simp only [bit_false, Finset.sum_empty, zero_add]
  rw [bxValL0 I J x, bxValL1 I J x]
  rw [bxFm_eq']
  ring

/-! ## 9. 三批形状、位数与主定理 -/

/-- 三批协议是「一批回传」（最后一批恰两位）。 -/
theorem bxOneRound {m : ℕ} (hm : 1 ≤ m) (I J : Blocks m) :
    (bxProtocol I J).OneRound := by
  have hIk : 0 < I.k := bxBlocks_pos hm I
  have hJk : 0 < J.k := bxBlocks_pos hm J
  refine ⟨1, I.k + J.k + 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (1 : ℕ) < I.k + J.k + 2
    omega
  · show (0 : ℕ) < (bxProtocol I J).b
    show (0 : ℕ) < I.k + J.k
    omega
  · intro i
    have hi : i.val < I.k + J.k := i.isLt
    constructor
    · show (1 : ℕ) < (bxProtocol I J).btime i
      show (1 : ℕ) < 2 + i.val
      omega
    · show (bxProtocol I J).btime i < I.k + J.k + 2
      show (2 : ℕ) + i.val < I.k + J.k + 2
      omega
  · intro j
    rcases j with s | (s | k)
    · left
      show (0 : ℕ) < 1
      omega
    · left
      show (0 : ℕ) < 1
      omega
    · right
      show I.k + J.k + 2 < I.k + J.k + 3
      omega
  · refine ⟨bxFwdIF I J ⟨0, hIk⟩ (fun _ => (0 : Fin 3)), ?_⟩
    show (0 : ℕ) < 1
    omega
  · refine ⟨bxFwdL I J 0, ?_⟩
    show I.k + J.k + 2 < I.k + J.k + 3
    omega

/-- 最后一批恰两位。 -/
theorem bxLastBatch {m : ℕ} (hm : 1 ≤ m) (I J : Blocks m) :
    (bxProtocol I J).lastBatch = 2 := by
  have hb : 0 < I.k + J.k := by
    have h1 := bxBlocks_pos hm I
    omega
  have hsup : (Finset.univ.sup (fun i : Fin (I.k + J.k) => 2 + i.val)) = I.k + J.k + 1 := by
    refine le_antisymm ?_ ?_
    · rw [Finset.sup_le_iff]
      intro i _
      have hi := i.isLt
      omega
    · have hmem : (⟨I.k + J.k - 1, by omega⟩ : Fin (I.k + J.k)) ∈
          (Finset.univ : Finset (Fin (I.k + J.k))) := Finset.mem_univ _
      have hle := Finset.le_sup (s := (Finset.univ : Finset (Fin (I.k + J.k))))
        (f := fun i : Fin (I.k + J.k) => 2 + i.val) hmem
      simp only at hle
      omega
  have hfilter : (Finset.univ.filter (fun j : bxFwd I J => I.k + J.k + 1 < bxFtime I J j))
      = ({bxFwdL I J 0, bxFwdL I J 1} : Finset (bxFwd I J)) := by
    ext j
    rcases j with s | (s | k)
    · have hL : ¬(I.k + J.k + 1 < bxFtime I J (Sum.inl s)) := by
        show ¬(I.k + J.k + 1 < 0)
        omega
      have hR : (Sum.inl s) ∉ ({bxFwdL I J 0, bxFwdL I J 1} : Finset (bxFwd I J)) := by
        simp [bxFwdL]
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      exact iff_of_false hL hR
    · have hL : ¬(I.k + J.k + 1 < bxFtime I J (Sum.inr (Sum.inl s))) := by
        show ¬(I.k + J.k + 1 < 0)
        omega
      have hR : (Sum.inr (Sum.inl s)) ∉
          ({bxFwdL I J 0, bxFwdL I J 1} : Finset (bxFwd I J)) := by
        simp [bxFwdL]
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      exact iff_of_false hL hR
    · have hL : I.k + J.k + 1 < bxFtime I J (Sum.inr (Sum.inr k)) := by
        show I.k + J.k + 1 < I.k + J.k + 3
        omega
      have hR : (Sum.inr (Sum.inr k)) ∈
          ({bxFwdL I J 0, bxFwdL I J 1} : Finset (bxFwd I J)) := by
        fin_cases k <;> simp [bxFwdL]
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      exact iff_of_true hL hR
  have hbt : (bxProtocol I J).btime = fun i : Fin (I.k + J.k) => 2 + i.val := rfl
  unfold Protocol.lastBatch
  rw [show (Finset.univ.sup (bxProtocol I J).btime) = I.k + J.k + 1 from by
    rw [hbt]
    exact hsup]
  rw [hfilter, Finset.card_pair (bxFwdL_ne I J)]

/-- **Ω4.3-U（题书 §8.1 的 `fm_one_upper`）**：对任意两族分块 `I`、`J`，存在三批协议
实现 `F_m`，回传位数 `I.numBlocks + J.numBlocks`，正向位数 `ForwardTerms I J + 2`，
最后一批恰两位。 -/
theorem fm_one_upper {m : ℕ} (hm : 1 ≤ m) (I J : Blocks m) :
    ∃ P : Protocol (4 * m), P.OneRound ∧ P.Realizes (Fm m) ∧
      P.back = I.numBlocks + J.numBlocks ∧
      P.forward = I.ForwardTerms J + 2 ∧ P.lastBatch = 2 :=
  ⟨bxProtocol I J, bxOneRound hm I J, bxRealizes I J, rfl, bxForward I J,
    bxLastBatch hm I J⟩

end MathlibEnv.V5

