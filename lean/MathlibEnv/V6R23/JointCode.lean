/-
# MathlibEnv.V6R23.JointCode

R23 P0-A 码级门槛（PLAN §A.3.1）：把 17 个 11 位输入块经 RS 三元生成码 `triWord`
真正拼成合法联合双射 `jointCodePhi : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)`，
并在与 R22 联合读出相同的归一化与坐标顺序下定义三阶读出 `JdJoint`，证明：

* `jointCode_J2`：`JdJoint 2 = J2Joint 187 255 (jointBit jointCodePhi) = 889/8`；
* `jointCode_J3_full`：`JdJoint 3 = 12943/64`（三阶全分）；
* `jointCode_J1`：`JdJoint 1 = 945/16`；
* 低阶排除：`JdJoint 2 = 889/8 < 202` 且 `JdJoint 2 < JdJoint 3`。

证明路线（不是并列单块定理）：
1. 用 `Fin 187 ≃ Fin 17 × Fin 11`（`finProdFinEquiv`）把输入拆成 17 个标签块；
   每块经 `triWord`/`triCode`（`Code15.wordOf` 的 15 位整数字版本）与
   `labelOf`/`decode` 组成逐块双射 `blockPhi : Label ≃ Fin 2048`；
   十七块的乘积得到 `jointCodePhi`。
2. 对坐标 `j = finProdFinEquiv (b, r)`，联合坐标函数
   `sgn (jointBit jointCodePhi j x)` 恰好是 187 位立方体上的单个 Walsh 特征
   `char (embedMask b (triMask r))` 乘以符号 `-(-1)^{|triMask r|}`。
   因此其联合 Walsh 谱只有一个非零系数（平方为 1），
   低阶能量为 `1` 当且仅当 `|triMask r| ≤ d`。
3. 按 `Fin 255 ≃ Fin 17 × Fin 15` 对 255 个坐标求和，得到
   `JdJoint d = 7 + (49/64)·17·#{r : Fin 15 | |triMask r| ≤ d} = JdMask triMask d`，
   再代入 R22 `readout_triple_J_mask` / `readout_triple_J_ge3` 的精确值。

依赖：`MathlibEnv.V6R22.Readout`、`MathlibEnv.V6R22.ReadoutJoint`（及传递的 `Code15`）。
-/
import MathlibEnv.V6R22.Readout
import MathlibEnv.V6R22.ReadoutJoint

set_option linter.unusedSectionVars false

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R23

namespace JointCode

open MathlibEnv.V6R22
open MathlibEnv.V6R22.ReadoutJoint

/-! ## 1. 三元生成码的整数字版本与逐块双射 -/

/-- 三元生成码 `Readout.triWord` 的 `Code15.Word15` 整数字版本：
坐标 `c` 取标签在 `triMask c` 上的奇偶。 -/
noncomputable def triCode (z : Readout.Label) : Word15 :=
  MathlibEnv.V6R22.wordOf (fun c : Fin 15 => Readout.parityZ (Readout.triMask c) z)

/-- `triCode` 的坐标与 `Readout.triWord` 一致。 -/
lemma coord_triCode (z : Readout.Label) (c : Fin 15) :
    coord (triCode z) c = Readout.triWord z c := by
  simp [triCode, coord_wordOf, Readout.triWord, Readout.wordOf]

lemma readout_colVec_eq (c : Fin 15) (b : Fin 4) :
    Readout.colVec c b = colVec c b := rfl

/-- `Code15.syn` 与 `Readout.syn` 在坐标向量上一致。 -/
lemma syn_coord_bridge (W : Word15) :
    syn W = Readout.syn (fun c : Fin 15 => coord W c) := by
  funext b
  rw [syn_apply]
  unfold Readout.syn
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : coord W c <;> simp [h, readout_colVec_eq]

/-- `triCode` 的 syndrome 为零。 -/
lemma syn_triCode (z : Readout.Label) : syn (triCode z) = 0 := by
  rw [syn_coord_bridge]
  have hcoord : (fun c : Fin 15 => coord (triCode z) c) = Readout.triWord z := by
    funext c
    exact coord_triCode z c
  rw [hcoord]
  exact Readout.syn_triWord z

/-- `triCode` 单射（由 `Readout.triWord_injective`）。 -/
lemma triCode_injective : Function.Injective triCode := by
  intro z z' h
  apply Readout.triWord_injective
  funext c
  have := congrArg (fun W : Word15 => coord W c) h
  rwa [coord_triCode, coord_triCode] at this

/-- `decode : Fin 2048 → Word15` 单射（由 `labelOf_decode`）。 -/
lemma decode_injective : Function.Injective decode := by
  intro a b h
  have h' := congrArg labelOf h
  simpa [labelOf_decode] using h'

/-- 每个 syndrome 为零的 15 位字都是某个 `triCode z`。 -/
lemma triCode_surj (W : Word15) (hW : syn W = 0) :
    ∃ z : Readout.Label, triCode z = W := by
  have hv : Readout.syn (fun c : Fin 15 => coord W c) = 0 := by
    rw [← syn_coord_bridge]
    exact hW
  have hmem : (fun c : Fin 15 => coord W c) ∈ Finset.univ.image Readout.triWord := by
    rw [Readout.triWord_image_eq_kernel]
    simp [hv]
  obtain ⟨z, -, hz⟩ := Finset.mem_image.mp hmem
  refine ⟨z, ?_⟩
  apply coord_ext
  intro c
  rw [coord_triCode, hz]

/-- 逐块双射的向前映射：`z ↦ labelOf (triCode z)`。 -/
noncomputable def blockPhiFun (z : Readout.Label) : Fin 2048 :=
  labelOf (triCode z)

/-- 逐块双射的向后映射：先 `decode`，再取 `triCode` 的唯一原像。 -/
noncomputable def blockPhiInv (a : Fin 2048) : Readout.Label :=
  Classical.choose (triCode_surj (decode a) (syn_decode a))

lemma blockPhiInv_blockPhi (z : Readout.Label) : blockPhiInv (blockPhiFun z) = z := by
  have hspec : triCode (blockPhiInv (blockPhiFun z)) = decode (labelOf (triCode z)) := by
    unfold blockPhiInv blockPhiFun
    exact Classical.choose_spec (triCode_surj (decode (labelOf (triCode z)))
      (syn_decode (labelOf (triCode z))))
  rw [decode_labelOf_of_syn_zero (syn_triCode z)] at hspec
  exact triCode_injective hspec

lemma blockPhi_blockPhiInv (a : Fin 2048) : blockPhiFun (blockPhiInv a) = a := by
  have hspec : triCode (blockPhiInv a) = decode a := by
    unfold blockPhiInv
    exact Classical.choose_spec (triCode_surj (decode a) (syn_decode a))
  rw [blockPhiFun, hspec, labelOf_decode]

/-- 逐块双射 `Label ≃ Fin 2048`：三元生成码字经 R22 的 `labelOf` 标签化。 -/
noncomputable def blockPhi : Readout.Label ≃ Fin 2048 where
  toFun := blockPhiFun
  invFun := blockPhiInv
  left_inv := blockPhiInv_blockPhi
  right_inv := blockPhi_blockPhiInv

/-- `Fin 187 ≃ Fin 17 × Fin 11` 的拆块映射。 -/
noncomputable def splitBlock (k : Fin 187) : Fin 17 × Fin 11 :=
  (finProdFinEquiv (m := 17) (n := 11)).symm k

/-- 第 `b` 个 11 位输入块。 -/
noncomputable def blockBits (b : Fin 17) (x : Fin 187 → Bool) : Readout.Label :=
  fun i : Fin 11 => x (finProdFinEquiv (m := 17) (n := 11) (b, i))

/-- 联合双射的向前映射：17 个块各自经 `blockPhi` 编码。 -/
noncomputable def jointCodePhiFun (x : Fin 187 → Bool) : Fin 17 → Fin 2048 :=
  fun b => blockPhi (blockBits b x)

/-- 联合双射的向后映射：按 `splitBlock` 取块、解 `blockPhi`，再读回 11 位。 -/
noncomputable def jointCodePhiInv (a : Fin 17 → Fin 2048) : Fin 187 → Bool :=
  fun k => blockPhi.symm (a (splitBlock k).1) (splitBlock k).2

lemma splitBlock_apply (b : Fin 17) (i : Fin 11) :
    splitBlock (finProdFinEquiv (m := 17) (n := 11) (b, i)) = (b, i) := by
  simp [splitBlock]

lemma finProdFinEquiv_splitBlock (k : Fin 187) :
    finProdFinEquiv (m := 17) (n := 11) (splitBlock k) = k := by
  simp [splitBlock]

/-- 联合双射：把 `Fin 187` 按 `finProdFinEquiv` 拆成 `Fin 17 × Fin 11`，
每个 11 位块经 `blockPhi` 编码，17 块并排。 -/
noncomputable def jointCodePhi : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048) where
  toFun := jointCodePhiFun
  invFun := jointCodePhiInv
  left_inv x := by
    funext k
    change blockPhi.symm (blockPhi (blockBits (splitBlock k).1 x)) (splitBlock k).2 = x k
    rw [Equiv.symm_apply_apply]
    unfold blockBits
    rw [Prod.mk.eta, finProdFinEquiv_splitBlock k]
  right_inv a := by
    funext b
    change blockPhi (blockBits b (jointCodePhiInv a)) = a b
    unfold jointCodePhiInv blockBits
    have hinner : (fun i : Fin 11 =>
        blockPhi.symm (a (splitBlock (finProdFinEquiv (m := 17) (n := 11) (b, i))).1)
          (splitBlock (finProdFinEquiv (m := 17) (n := 11) (b, i))).2)
        = fun i : Fin 11 => blockPhi.symm (a b) i := by
      funext i
      rw [splitBlock_apply]
    rw [hinner]
    change blockPhi (blockPhi.symm (a b)) = a b
    exact Equiv.apply_symm_apply blockPhi (a b)

lemma jointCodePhi_apply (x : Fin 187 → Bool) (b : Fin 17) :
    jointCodePhi x b = blockPhi (blockBits b x) := rfl

/-- 联合坐标函数与逐块三元码坐标的对应（坐标顺序 `finProdFinEquiv` 一致）。 -/
lemma jointBit_jointCodePhi_pair (b : Fin 17) (r : Fin 15) (x : Fin 187 → Bool) :
    jointBit jointCodePhi (finProdFinEquiv (b, r)) x
      = Readout.triWord (blockBits b x) r := by
  rw [jointBit_pair]
  rw [jointCodePhi_apply]
  change coord (decode (labelOf (triCode (blockBits b x)))) r = _
  rw [decode_labelOf_of_syn_zero (syn_triCode _), coord_triCode]

/-! ## 2. 联合立方体上的 Walsh 特征：块嵌入与符号关系 -/

/-- 第 `b` 块的 11 个输入坐标在 `Fin 187` 中的位置（`finProdFinEquiv` 的第一分量）。 -/
noncomputable def blockEmbed (b : Fin 17) (i : Fin 11) : Fin 187 :=
  finProdFinEquiv (m := 17) (n := 11) (b, i)

lemma blockEmbed_injective (b : Fin 17) : Function.Injective (blockEmbed b) := by
  intro i i' h
  have h' := (finProdFinEquiv (m := 17) (n := 11)).injective h
  exact congrArg Prod.snd h'

/-- 把 11 位标签掩码嵌入第 `b` 块的 187 位输入坐标。 -/
noncomputable def embedMask (b : Fin 17) (T : Finset (Fin 11)) : Finset (Fin 187) :=
  T.image (blockEmbed b)

lemma embedMask_card (b : Fin 17) (T : Finset (Fin 11)) :
    (embedMask b T).card = T.card :=
  Finset.card_image_of_injective T (blockEmbed_injective b)

lemma mem_embedMask (b : Fin 17) (T : Finset (Fin 11)) (k : Fin 187) :
    k ∈ embedMask b T ↔ ∃ i ∈ T, blockEmbed b i = k := by
  simp [embedMask]

/-- 符号约定：`ReadoutJoint.sgn b = - Readout.eps b`（两者只差整体负号）。 -/
lemma sgn_eq_neg_eps (b : Bool) : sgn b = - Readout.eps b := by
  cases b <;> norm_num [sgn, Readout.eps]

/-- 块内 Walsh 特征的拉回：`char (embedMask b T) x = (-1)^{|T|} χ_T (blockBits b x)`。 -/
lemma char_embedMask (b : Fin 17) (T : Finset (Fin 11)) (x : Fin 187 → Bool) :
    char (embedMask b T) x
      = (-1 : ℚ) ^ T.card * Readout.chi T (blockBits b x) := by
  rw [char, Readout.chi_eq_prod]
  have hinj : Set.InjOn (blockEmbed b) (T : Set (Fin 11)) :=
    (blockEmbed_injective b).injOn
  rw [embedMask, Finset.prod_image (f := fun k : Fin 187 => sgn (x k))
        (g := blockEmbed b) (s := T) hinj]
  have hterm : ∀ i : Fin 11, sgn (x (blockEmbed b i)) = - Readout.eps (blockBits b x i) := by
    intro i
    rw [sgn_eq_neg_eps]
    rfl
  simp_rw [hterm]
  rw [Finset.prod_neg]

/-- `(-1)^k` 的平方为 1。 -/
lemma neg_one_pow_mul_self (k : ℕ) :
    ((-1 : ℚ) ^ k) * ((-1 : ℚ) ^ k) = 1 := by
  rw [← pow_add]
  have h : k + k = 2 * k := by ring
  rw [h, pow_mul]
  norm_num

/-- 坐标符号常数 `c_T = -(-1)^{|T|}` 的平方为 1。 -/
lemma signCoeff_sq (T : Finset (Fin 11)) :
    (-((-1 : ℚ) ^ T.card)) ^ 2 = 1 := by
  rw [neg_sq, sq]
  exact neg_one_pow_mul_self T.card

/-- 三阶码坐标函数在联合立方体上的谱表示：
它是单个 187 位 Walsh 特征 `char (embedMask b (triMask r))` 乘以 `±1`。 -/
lemma sgn_jointBit_eq (b : Fin 17) (r : Fin 15) (x : Fin 187 → Bool) :
    sgn (jointBit jointCodePhi (finProdFinEquiv (b, r)) x)
      = -((-1 : ℚ) ^ (Readout.triMask r).card)
          * char (embedMask b (Readout.triMask r)) x := by
  rw [jointBit_jointCodePhi_pair]
  change sgn (Readout.wordOf Readout.triMask (blockBits b x) r) = _
  rw [sgn_eq_neg_eps, Readout.eps_wordOf]
  have hchar := char_embedMask b (Readout.triMask r) x
  have hsign : ((-1 : ℚ) ^ (Readout.triMask r).card)
      * ((-1 : ℚ) ^ (Readout.triMask r).card) = 1 :=
    neg_one_pow_mul_self _
  have hchi : Readout.chi (Readout.triMask r) (blockBits b x)
      = ((-1 : ℚ) ^ (Readout.triMask r).card)
          * char (embedMask b (Readout.triMask r)) x := by
    rw [hchar, ← mul_assoc, hsign, one_mul]
  rw [hchi]
  ring

/-! ## 3. 联合 Walsh 谱：低阶能量与字符 -/

/-- 次数不超过 `d` 的联合 Walsh 低阶能量 `∑_{|S|≤d} f̂(S)^2`。 -/
noncomputable def lowEnergyD {n : ℕ} (f : (Fin n → Bool) → ℚ) (d : ℕ) : ℚ :=
  ∑ S : Finset (Fin n), if S.card ≤ d then fhat f S ^ 2 else 0

/-- 联合 Walsh 特征平方为 1（“三阶码坐标是标签特征，平方=1”的联合版）。 -/
lemma char_sq {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    char S x ^ 2 = 1 := by
  rw [sq, char, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => sgn_mul_self (x i)

/-- 单个 Walsh 特征的 Fourier 系数：`f̂_{χ_T}(S) = δ_{S,T}`。 -/
lemma fhat_char {n : ℕ} (T S : Finset (Fin n)) :
    fhat (char T) S = if S = T then 1 else 0 := by
  unfold fhat
  have hN : ((2 : ℚ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  have hsum : (∑ x : Fin n → Bool, char T x * char S x)
      = if S = T then (2 : ℚ) ^ n else 0 := by
    rw [show (∑ x : Fin n → Bool, char T x * char S x)
        = ∑ x : Fin n → Bool, char S x * char T x from
      Finset.sum_congr rfl fun x _ => mul_comm _ _]
    rw [chi_orthogonal S T]
  rw [hsum]
  by_cases h : S = T
  · rw [ite_eq_left h, ite_eq_left h, inv_mul_cancel₀ hN]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- Fourier 系数对函数数乘的线性性。 -/
lemma fhat_mul_left {n : ℕ} (c : ℚ) (f : (Fin n → Bool) → ℚ) (S : Finset (Fin n)) :
    fhat (fun x => c * f x) S = c * fhat f S := by
  unfold fhat
  have hsum : (∑ x : Fin n → Bool, c * f x * char S x)
      = c * ∑ x : Fin n → Bool, f x * char S x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hsum]
  ring

/-- 缩放特征的 Fourier 系数：`f̂_{c χ_T}(S) = c δ_{S,T}`。 -/
lemma fhat_scaled_char {n : ℕ} (T : Finset (Fin n)) (c : ℚ) (S : Finset (Fin n)) :
    fhat (fun x => c * char T x) S = c * (if S = T then 1 else 0) := by
  rw [fhat_mul_left, fhat_char]

/-- 缩放特征 Fourier 系数的平方：`c² = 1` 时恰在 `S = T` 处为 1。 -/
lemma fhat_scaled_char_sq {n : ℕ} (T : Finset (Fin n)) (c : ℚ) (hc : c ^ 2 = 1)
    (S : Finset (Fin n)) :
    fhat (fun x => c * char T x) S ^ 2 = if S = T then 1 else 0 := by
  rw [fhat_scaled_char]
  by_cases h : S = T
  · simp [h, hc]
  · simp [h]

/-- 缩放特征的低阶能量：`1` 当且仅当其次数 `|T| ≤ d`，否则 `0`。 -/
lemma lowEnergyD_scaled_char {n : ℕ} (T : Finset (Fin n)) (c : ℚ) (hc : c ^ 2 = 1)
    (d : ℕ) :
    lowEnergyD (fun x => c * char T x) d = if T.card ≤ d then 1 else 0 := by
  unfold lowEnergyD
  simp_rw [fhat_scaled_char_sq T c hc]
  by_cases hd : T.card ≤ d
  · rw [ite_eq_left hd]
    rw [Finset.sum_eq_single T]
    · simp [hd]
    · intro S _ hST
      by_cases hS : S.card ≤ d <;> simp [hS, hST]
    · intro hTnot
      exact absurd (Finset.mem_univ T) hTnot
  · rw [ite_eq_right hd]
    refine Finset.sum_eq_zero fun S _ => ?_
    by_cases hS : S.card ≤ d
    · have hST : S ≠ T := by
        intro h
        subst h
        exact hd hS
      simp [hS, hST]
    · simp [hS]

/-- 每个联合坐标函数的低阶能量等于逐块三元码坐标的次数指示。 -/
lemma lowEnergyD_jointBit (b : Fin 17) (r : Fin 15) (d : ℕ) :
    lowEnergyD (fun x : Fin 187 → Bool =>
        sgn (jointBit jointCodePhi (finProdFinEquiv (b, r)) x)) d
      = if (Readout.triMask r).card ≤ d then 1 else 0 := by
  have hfun : (fun x : Fin 187 → Bool =>
        sgn (jointBit jointCodePhi (finProdFinEquiv (b, r)) x))
      = fun x : Fin 187 → Bool =>
          (-((-1 : ℚ) ^ (Readout.triMask r).card))
            * char (embedMask b (Readout.triMask r)) x := by
    funext x
    exact sgn_jointBit_eq b r x
  rw [hfun, lowEnergyD_scaled_char _ _ (signCoeff_sq _) d]
  rw [embedMask_card]

/-- 坐标求和的分解：255 个联合坐标按 `finProdFinEquiv` 重排为 `17 × 15`，
低阶能量和等于 `17` 乘以逐块三元码的可恢复坐标数。 -/
lemma sum_lowEnergyD_jointCode (d : ℕ) :
    (∑ j : Fin 255, lowEnergyD (fun x : Fin 187 → Bool =>
        sgn (jointBit jointCodePhi j x)) d)
      = 17 * (Readout.recoverable Readout.triMask d : ℚ) := by
  rw [← Fintype.sum_equiv (finProdFinEquiv (m := 17) (n := 15))
        (fun p : Fin 17 × Fin 15 => lowEnergyD (fun x : Fin 187 → Bool =>
          sgn (jointBit jointCodePhi (finProdFinEquiv (m := 17) (n := 15) p) x)) d)
        (fun j : Fin 255 => lowEnergyD (fun x : Fin 187 → Bool =>
          sgn (jointBit jointCodePhi j x)) d) (fun p => rfl)]
  rw [Fintype.sum_prod_type]
  simp_rw [lowEnergyD_jointBit]
  have hinner : (∑ r : Fin 15,
        (if (Readout.triMask r).card ≤ d then (1 : ℚ) else 0))
        = (Readout.recoverable Readout.triMask d : ℚ) :=
    Readout.sum_ite_card Readout.triMask d
  rw [Finset.sum_congr rfl fun _b _ => hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- `d = 2` 时 `lowEnergyD` 就是 R22 的 `lowEnergy`（联合读出归一化一致）。 -/
lemma lowEnergyD_two_eq_lowEnergy {n : ℕ} (f : (Fin n → Bool) → ℚ) :
    lowEnergyD f 2 = lowEnergy f := rfl

/-- 与 R22 `lowEnergy + highEnergy = 1` 的衔接（`±1` 函数）。 -/
lemma lowEnergyD_add_highEnergy {n : ℕ} (f : (Fin n → Bool) → ℚ)
    (hf : ∀ x, f x ^ 2 = 1) :
    lowEnergyD f 2 + highEnergy f = 1 := by
  rw [lowEnergyD_two_eq_lowEnergy]
  exact lowEnergy_add_highEnergy f hf

/-- 缩放特征的高阶能量：`1` 当且仅当次数 `|T| ≥ 3`。 -/
lemma highEnergy_scaled_char {n : ℕ} (T : Finset (Fin n)) (c : ℚ) (hc : c ^ 2 = 1) :
    highEnergy (fun x => c * char T x) = if 3 ≤ T.card then 1 else 0 := by
  unfold highEnergy
  have hterm : ∀ S : Finset (Fin n),
      (if 3 ≤ S.card then fhat (fun x => c * char T x) S ^ 2 else 0)
        = if S = T then (if 3 ≤ T.card then 1 else 0) else 0 := by
    intro S
    rw [fhat_scaled_char_sq T c hc]
    by_cases hST : S = T
    · subst hST
      by_cases h3 : 3 ≤ S.card <;> simp [h3]
    · simp [hST]
  simp_rw [hterm]
  rw [Finset.sum_eq_single T]
  · simp
  · intro S _ hST
    simp [hST]
  · intro hTnot
    exact absurd (Finset.mem_univ T) hTnot

/-! ## 4. 三阶读出 `JdJoint` 与主定理 -/

/-- 与 R22 联合读出相同归一化/坐标顺序的 `d` 阶读出：
`J_d = 7 + (49/64) ∑_{j:Fin 255} lowEnergyD (sgn ∘ jointBit jointCodePhi j) d`。
`7` 是前缀相位平均贡献，`49/64 = (7/8)²` 来自 16 个原像条件均值；
`255 = 17·15` 是 17 个块的 255 个坐标（无额外 17 倍因子）。 -/
noncomputable def JdJoint (d : ℕ) : ℚ :=
  7 + (49 / 64) * ∑ j : Fin 255, lowEnergyD (fun x : Fin 187 → Bool =>
    sgn (jointBit jointCodePhi j x)) d

/-- 联合 `J_d` 与逐块 `JdMask` 的精确关系（真正的联合谱—逐块分解定理）。 -/
theorem jointCode_JdJoint_eq_JdMask (d : ℕ) :
    JdJoint d = Readout.JdMask Readout.triMask d := by
  unfold JdJoint Readout.JdMask
  rw [sum_lowEnergyD_jointCode]
  ring

/-- 联合读出与逐块 `JdBlock triWord` 的兼容性（同一归一化/坐标顺序）。 -/
theorem jointCode_JdJoint_eq_JdBlock (d : ℕ) :
    JdJoint d = Readout.JdBlock Readout.triWord d := by
  rw [jointCode_JdJoint_eq_JdMask]
  simpa [Readout.triWord] using (Readout.JdBlock_wordOf Readout.triMask d).symm

/-- `J_2` 与 R22 联合读出 `J2Joint` 一致。 -/
theorem jointCode_J2_consistent :
    JdJoint 2 = J2Joint 187 255 (jointBit jointCodePhi) := by
  unfold JdJoint J2Joint
  simp_rw [lowEnergyD_two_eq_lowEnergy]

/-- 三阶码在 `d = 1` 的读出：`J_1 = 945/16`。 -/
theorem jointCode_J1 : JdJoint 1 = 945 / 16 := by
  rw [jointCode_JdJoint_eq_JdMask]
  exact readout_triple_J_mask.1

/-- `J_2` 一致且精确值 `889/8`。 -/
theorem jointCode_J2 :
    JdJoint 2 = J2Joint 187 255 (jointBit jointCodePhi) ∧ JdJoint 2 = 889 / 8 := by
  refine ⟨jointCode_J2_consistent, ?_⟩
  rw [jointCode_JdJoint_eq_JdMask]
  exact readout_triple_J_mask.2.1

/-- 三阶全分：`J_3 = 12943/64`（15 个坐标全部可读，达到原 202 位预算的满值）。 -/
theorem jointCode_J3_full : JdJoint 3 = 12943 / 64 := by
  rw [jointCode_JdJoint_eq_JdMask]
  exact readout_triple_J_mask.2.2

/-- `d ≥ 3` 时恒为全分 `12943/64`。 -/
theorem jointCode_J_ge3 (d : ℕ) (hd : 3 ≤ d) : JdJoint d = 12943 / 64 := by
  rw [jointCode_JdJoint_eq_JdMask]
  exact readout_triple_J_mask_ge3 d hd

/-- 低阶排除：`J_2 = 889/8 < 202`。 -/
theorem jointCode_J2_lt_202 : JdJoint 2 < 202 := by
  rw [jointCode_J2.2]
  norm_num

/-- 必须三阶：`J_2 < J_3`。 -/
theorem jointCode_J2_lt_J3 : JdJoint 2 < JdJoint 3 := by
  rw [jointCode_J2.2, jointCode_J3_full]
  norm_num

/-- 低阶能量对次数单调：`d₁ ≤ d₂ → lowEnergyD f d₁ ≤ lowEnergyD f d₂`（逐项平方非负）。 -/
lemma lowEnergyD_mono {n : ℕ} (f : (Fin n → Bool) → ℚ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    lowEnergyD f d₁ ≤ lowEnergyD f d₂ := by
  unfold lowEnergyD
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hS : S.card ≤ d₁
  · rw [ite_eq_left hS, ite_eq_left (le_trans hS h)]
  · rw [ite_eq_right hS]
    by_cases hS2 : S.card ≤ d₂
    · rw [ite_eq_left hS2]
      exact sq_nonneg _
    · rw [ite_eq_right hS2]

/-- 联合读出得分对次数单调：`d₁ ≤ d₂ → JdJoint d₁ ≤ JdJoint d₂`。 -/
theorem jointCode_JdJoint_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    JdJoint d₁ ≤ JdJoint d₂ := by
  unfold JdJoint
  have hsum : (∑ j : Fin 255, lowEnergyD (fun x : Fin 187 → Bool =>
        sgn (jointBit jointCodePhi j x)) d₁)
      ≤ ∑ j : Fin 255, lowEnergyD (fun x : Fin 187 → Bool =>
        sgn (jointBit jointCodePhi j x)) d₂ :=
    Finset.sum_le_sum fun j _ => lowEnergyD_mono _ h
  have hcoef : (0 : ℚ) ≤ 49 / 64 := by norm_num
  have hmul := mul_le_mul_of_nonneg_left hsum hcoef
  linarith

/-- 低阶排除（全部 `d ≤ 2`）：`JdJoint d ≤ JdJoint 2 = 889/8 < 202`。 -/
theorem jointCode_low_J2_lt_202 (d : ℕ) (hd : d ≤ 2) : JdJoint d < 202 := by
  have hle := jointCode_JdJoint_mono hd
  have hlt := jointCode_J2_lt_202
  linarith

end JointCode

/- 主出口同时暴露到 `MathlibEnv.V6R23` 根命名空间，供入口与审计直接引用。
中间引理保留在 `MathlibEnv.V6R23.JointCode` 子命名空间。 -/
export JointCode (
  triCode blockPhi jointCodePhi lowEnergyD JdJoint
  jointCode_JdJoint_eq_JdMask jointCode_JdJoint_eq_JdBlock jointCode_J2_consistent
  jointCode_J1 jointCode_J2 jointCode_J3_full jointCode_J_ge3
  jointCode_J2_lt_202 jointCode_J2_lt_J3
  jointCode_JdJoint_mono jointCode_low_J2_lt_202)

end MathlibEnv.V6R23
