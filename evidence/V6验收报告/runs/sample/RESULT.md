# Q7（sample 包）结果：差异之间再建立关系——共用一次参照值多少钱？

> 负责人：sample；题号 Q7a/Q7b/Q7c。
> Lean 文件：`mathlib_env/MathlibEnv/V6/RelativeLaw.lean`（独占，727 行，已单文件编译通过；
> Q7a/Q7c 与 Q7b 线性代数核心都在同一个模块，入口不需要新增 import）。
> 运行目录：`plan_v6/runs/sample/`。
> 环境：Lean 4.36.0 + Mathlib v4.36.0，工作根 `<build-workspace>`。
> **入口 `MathlibEnv/V6.lean` 由主代理写**（本包未动；需加 `import MathlibEnv.V6.RelativeLaw`）。

---

## 1. 重放命令与退出码

```powershell
Set-Location <build-workspace>
$env:PATH = "<lean-bin>;$env:PATH"
Set-Location lean
lake env lean MathlibEnv/V6/RelativeLaw.lean          # 实测退出码 0（无 warning、无 error）
Set-Location <build-workspace>
python -B plan_v6\summary_oracle.py                  # 实测退出码 0，末行 V6 SUMMARY CHECKS PASSED
python -B plan_v6\runs\sample\check_q7.py            # 实测退出码 0，末行 ALL Q7 CHECKS PASSED
python -B plan_v6\runs\sample\sub_q7b\verify_q7b.py  # NEW：Q7b 频谱条件，退出码 0，ALL CHECKS PASSED（约 25 s）
# #check / #print axioms 采集（把 RelativeLaw.lean 全文 + 追加的 #check 块编译）：
Set-Location lean
lake env lean <build-workspace>/plan_v6\runs\sample\draft\check.lean   # 退出码 0，输出见 draft\check_out.txt
```

* Lean 单文件编译日志：`plan_v6/runs/sample/lean_build.log`（空，退出码 0）。
* oracle 复跑日志：`plan_v6/runs/sample/summary_oracle_rerun.log`。
* 本包独立数值复核日志：`plan_v6/runs/sample/check_q7_out.log`。
* **NEW：Q7b 验证脚本与日志**：`plan_v6/runs/sample/sub_q7b/verify_q7b.py`、`sub_q7b/verify_q7b.log`。
* 随机性：**无**（全部为有限枚举/精确有理数计算，无随机种子）。
* 禁用词自检：对 `RelativeLaw.lean` 全文 grep `sorry|admit|axiom|native_decide|unsafe|implemented_by|extern` 无命中（退出码 1，仅注释中也不含）。

---

## 2. 结论摘要（人话）

1. **Q7a 已证（Lean，精确 ℚ）**：两世界 `P=(7,3,3,3)/16`、`Q=(1,5,5,5)/16` 在"一对样本的逐位异或差"这一读出下，单边分布都恰是
   `(19,15,15,15)/64`；独立抽任意有限多对样本，任意多条边的联合分布（含两条边 16 格表）在两世界**完全相同**——独立抽样不可区分。
2. **共用一份参照立刻出现差别**：三个样本 `(X1,X2,X3)` 只读 `(X1⊕X2, X1⊕X3)` 时，两条边同时为零的概率是 `∑_x w(x)^3`，P 为 **53/512**、Q 为 **47/512**（Lean 已证）。
3. **精确判别准则（Lean 已证）**：两世界的共参照 16 值联合分布不同，`TV = 9/256`；只给**一次**组抽样时，任何随机化检验的两侧误差之和至少 `∑_z min(P,Q) = 247/256`，且似然比检验恰好达到 `247/256`。也就是说单组抽样"几乎不可区分"（与独立抽样的"完全不可区分"是两种不同强度），要靠重复抽组才能分开：由 TV 次可加性 `n ≥ 10` 才是两侧误差 ≤ 1/3 的必要条件（此步是纸面/数值，未形式化）。
4. **余力：三维例已数值+Lean 核对**：`d=3`、8 状态、计数 `8+s1+s2+s3±s1s2s3`（除以 64），3 个样本的差联合分布两世界相同（Python 全表精确核对；其中 `∑w³ = 19/1024` 两边相等在 Lean 中已证），**4 个样本**才分开且 `∑w⁴` 分别为 **89/32768** 与 **353/131072**（Lean 证），与 oracle 一致。
5. **NEW：Q7b 的线性代数核心已证（Lean，任意维 `d`）**：令 `R = ker(c ↦ ∑ c_a·a)`、`R_{≤m}` = 重量 ≤ m 的关系张成的空间，则
   `R_{≤m} = R ⟺ 所有与 D_m 相容的符号扰动都是平移`（`q7b_iff_core` / `q7b_iff_core_translation`，后者把平移写成 `b_a = a·t`）；
   且 `R_{≤m} ≠ R` 时**存在**非平移的相容符号扰动（`q7b_perturbation_exists`）。反向构造用对偶零化子
   `range Φ* = (ker Φ)ᵒ` 与 `Subspace.dualAnnihilator_inj`，唯一性方向用线性泛函分解。
   d=2 全部 8 个 S、d=3 全部 128 个 S（m=1..5）与分布层全符号扰动枚举（81 + 6561 组）数值全部通过；
   其最小见证恰好复现 Q7a：`d=2, m=2, S={e1,e2,11}` 的符号翻转使 `(7,3,3,3)/16 ↔ (5,5,5,1)/16`，D_2 相同但非平移。

---

## 3. public 定理：全名 + 完整类型（`#check` 原文）

```
MathlibEnv.V6.q7enc_injective : Function.Injective MathlibEnv.V6.q7enc
MathlibEnv.V6.q7enc_surjective : Function.Surjective MathlibEnv.V6.q7enc
MathlibEnv.V6.q7enc_bijective : Function.Bijective MathlibEnv.V6.q7enc
MathlibEnv.V6.q7dec_enc : ∀ (k : Fin 4), MathlibEnv.V6.q7dec (MathlibEnv.V6.q7enc k) = k
MathlibEnv.V6.q7enc_zero : MathlibEnv.V6.q7enc 0 = MathlibEnv.V6.q7zero
MathlibEnv.V6.q7sum_side2 : ∀ (f : MathlibEnv.V6.Side 2 → ℚ), ∑ x, f x = ∑ k, f (MathlibEnv.V6.q7enc k)
@MathlibEnv.V6.q7xor_zero : ∀ {n : ℕ} (x : MathlibEnv.V6.Side n), MathlibEnv.V6.q7xor x MathlibEnv.V6.q7zero = x
MathlibEnv.V6.q7P_nonneg : ∀ (x : MathlibEnv.V6.Side 2), 0 ≤ MathlibEnv.V6.q7P x
MathlibEnv.V6.q7Q_nonneg : ∀ (x : MathlibEnv.V6.Side 2), 0 ≤ MathlibEnv.V6.q7Q x
MathlibEnv.V6.q7P_sum : ∑ x, MathlibEnv.V6.q7P x = 1
MathlibEnv.V6.q7Q_sum : ∑ x, MathlibEnv.V6.q7Q x = 1
MathlibEnv.V6.q7_isPMF : ((∀ (x : MathlibEnv.V6.Side 2), 0 ≤ MathlibEnv.V6.q7P x) ∧ ∑ x, MathlibEnv.V6.q7P x = 1) ∧
  (∀ (x : MathlibEnv.V6.Side 2), 0 ≤ MathlibEnv.V6.q7Q x) ∧ ∑ x, MathlibEnv.V6.q7Q x = 1
MathlibEnv.V6.q7_edge_law_P : ∀ (z : MathlibEnv.V6.Side 2),
  MathlibEnv.V6.q7Edge MathlibEnv.V6.q7P z = if MathlibEnv.V6.q7dec z = 0 then 19 / 64 else 15 / 64
MathlibEnv.V6.q7_edge_law_Q : ∀ (z : MathlibEnv.V6.Side 2),
  MathlibEnv.V6.q7Edge MathlibEnv.V6.q7Q z = if MathlibEnv.V6.q7dec z = 0 then 19 / 64 else 15 / 64
MathlibEnv.V6.q7_single_edge_law : (∀ (z : MathlibEnv.V6.Side 2),
    MathlibEnv.V6.q7Edge MathlibEnv.V6.q7P z = if MathlibEnv.V6.q7dec z = 0 then 19 / 64 else 15 / 64) ∧
  ∀ (z : MathlibEnv.V6.Side 2),
    MathlibEnv.V6.q7Edge MathlibEnv.V6.q7Q z = if MathlibEnv.V6.q7dec z = 0 then 19 / 64 else 15 / 64
MathlibEnv.V6.q7_single_edge_law_table : MathlibEnv.V6.q7Edge MathlibEnv.V6.q7P (MathlibEnv.V6.q7enc 0) = 19 / 64 ∧
  MathlibEnv.V6.q7Edge MathlibEnv.V6.q7P (MathlibEnv.V6.q7enc 1) = 15 / 64 ∧
    MathlibEnv.V6.q7Edge MathlibEnv.V6.q7P (MathlibEnv.V6.q7enc 2) = 15 / 64 ∧
      MathlibEnv.V6.q7Edge MathlibEnv.V6.q7P (MathlibEnv.V6.q7enc 3) = 15 / 64 ∧
        MathlibEnv.V6.q7Edge MathlibEnv.V6.q7Q (MathlibEnv.V6.q7enc 0) = 19 / 64 ∧
          MathlibEnv.V6.q7Edge MathlibEnv.V6.q7Q (MathlibEnv.V6.q7enc 1) = 15 / 64 ∧
            MathlibEnv.V6.q7Edge MathlibEnv.V6.q7Q (MathlibEnv.V6.q7enc 2) = 15 / 64 ∧
              MathlibEnv.V6.q7Edge MathlibEnv.V6.q7Q (MathlibEnv.V6.q7enc 3) = 15 / 64
MathlibEnv.V6.q7_edge_same : ∀ (z : MathlibEnv.V6.Side 2),
  MathlibEnv.V6.q7Edge MathlibEnv.V6.q7P z = MathlibEnv.V6.q7Edge MathlibEnv.V6.q7Q z
MathlibEnv.V6.q7_independent_pairs_same : (∀ (l : List (MathlibEnv.V6.Side 2)),
    MathlibEnv.V6.q7EdgeVec MathlibEnv.V6.q7P l = MathlibEnv.V6.q7EdgeVec MathlibEnv.V6.q7Q l) ∧
  (∀ (a b : MathlibEnv.V6.Side 2),
      MathlibEnv.V6.q7Pair MathlibEnv.V6.q7P a b = MathlibEnv.V6.q7Pair MathlibEnv.V6.q7Q a b) ∧
    ∀ (a b : MathlibEnv.V6.Side 2),
      MathlibEnv.V6.q7Pair MathlibEnv.V6.q7P a b =
        if MathlibEnv.V6.q7dec a = 0 then if MathlibEnv.V6.q7dec b = 0 then 361 / 4096 else 285 / 4096
        else if MathlibEnv.V6.q7dec b = 0 then 285 / 4096 else 225 / 4096
MathlibEnv.V6.q7Triple_zero : ∀ (w : MathlibEnv.V6.Side 2 → ℚ),
  MathlibEnv.V6.q7Triple w (MathlibEnv.V6.q7enc 0, MathlibEnv.V6.q7enc 0) = ∑ x, w x ^ 3
MathlibEnv.V6.q7_shared_reference_third_moment : MathlibEnv.V6.q7Triple MathlibEnv.V6.q7P
      (MathlibEnv.V6.q7enc 0, MathlibEnv.V6.q7enc 0) =
    53 / 512 ∧
  MathlibEnv.V6.q7Triple MathlibEnv.V6.q7Q (MathlibEnv.V6.q7enc 0, MathlibEnv.V6.q7enc 0) = 47 / 512 ∧
    MathlibEnv.V6.q7Triple MathlibEnv.V6.q7P (MathlibEnv.V6.q7enc 0, MathlibEnv.V6.q7enc 0) =
        ∑ x, MathlibEnv.V6.q7P x ^ 3 ∧
      MathlibEnv.V6.q7Triple MathlibEnv.V6.q7Q (MathlibEnv.V6.q7enc 0, MathlibEnv.V6.q7enc 0) =
        ∑ x, MathlibEnv.V6.q7Q x ^ 3
MathlibEnv.V6.q7_triple_law_distinct : MathlibEnv.V6.q7Triple MathlibEnv.V6.q7P
    (MathlibEnv.V6.q7enc 0, MathlibEnv.V6.q7enc 0) ≠
  MathlibEnv.V6.q7Triple MathlibEnv.V6.q7Q (MathlibEnv.V6.q7enc 0, MathlibEnv.V6.q7enc 0)
MathlibEnv.V6.q7_min_law_sum : ∑ z,
    min (MathlibEnv.V6.q7Triple MathlibEnv.V6.q7P z) (MathlibEnv.V6.q7Triple MathlibEnv.V6.q7Q z) =
  247 / 256
@MathlibEnv.V6.q7_pointwise_min_bound : ∀ {p q φ : ℚ}, 0 ≤ φ → φ ≤ 1 → min p q ≤ p * (1 - φ) + q * φ
MathlibEnv.V6.q7_shared_reference_separates : MathlibEnv.V6.q7Triple MathlibEnv.V6.q7P
      (MathlibEnv.V6.q7enc 0, MathlibEnv.V6.q7enc 0) ≠
    MathlibEnv.V6.q7Triple MathlibEnv.V6.q7Q (MathlibEnv.V6.q7enc 0, MathlibEnv.V6.q7enc 0) ∧
  (∀ (φ : MathlibEnv.V6.Side 2 × MathlibEnv.V6.Side 2 → ℚ),
      (∀ (z : MathlibEnv.V6.Side 2 × MathlibEnv.V6.Side 2), 0 ≤ φ z) →
        (∀ (z : MathlibEnv.V6.Side 2 × MathlibEnv.V6.Side 2), φ z ≤ 1) →
          247 / 256 ≤
            ∑ z,
              (MathlibEnv.V6.q7Triple MathlibEnv.V6.q7P z * (1 - φ z) +
                MathlibEnv.V6.q7Triple MathlibEnv.V6.q7Q z * φ z)) ∧
    ∑ z,
        (MathlibEnv.V6.q7Triple MathlibEnv.V6.q7P z * (1 - MathlibEnv.V6.q7LR z) +
          MathlibEnv.V6.q7Triple MathlibEnv.V6.q7Q z * MathlibEnv.V6.q7LR z) =
      247 / 256
MathlibEnv.V6.q7_shared_reference_test_exists : ∃ φ,
  (∀ (z : MathlibEnv.V6.Side 2 × MathlibEnv.V6.Side 2), 0 ≤ φ z) ∧
    (∀ (z : MathlibEnv.V6.Side 2 × MathlibEnv.V6.Side 2), φ z ≤ 1) ∧
      ∑ z, (MathlibEnv.V6.q7Triple MathlibEnv.V6.q7P z * (1 - φ z) + MathlibEnv.V6.q7Triple MathlibEnv.V6.q7Q z * φ z) =
        247 / 256
@MathlibEnv.V6.q7xor_cancel : ∀ {n : ℕ} (x y : MathlibEnv.V6.Side n),
  MathlibEnv.V6.q7xor x (MathlibEnv.V6.q7xor x y) = y
@MathlibEnv.V6.q7xor_eq_iff : ∀ {n : ℕ} (x y a : MathlibEnv.V6.Side n),
  MathlibEnv.V6.q7xor x y = a ↔ y = MathlibEnv.V6.q7xor x a
MathlibEnv.V6.q7indicator_sum : ∀ (x a : MathlibEnv.V6.Side 2) (f : MathlibEnv.V6.Side 2 → ℚ),
  (∑ y, if MathlibEnv.V6.q7xor x y = a then f y else 0) = f (MathlibEnv.V6.q7xor x a)
MathlibEnv.V6.q7double_sum : ∀ (w : MathlibEnv.V6.Side 2 → ℚ) (a : MathlibEnv.V6.Side 2),
  (∑ x1, ∑ x2, if MathlibEnv.V6.q7xor x1 x2 = a then w x1 * w x2 else 0) = MathlibEnv.V6.q7Edge w a
MathlibEnv.V6.q7_pair_law_of_samples : ∀ (w : MathlibEnv.V6.Side 2 → ℚ) (a b : MathlibEnv.V6.Side 2),
  (∑ x1,
      ∑ x2,
        ∑ x3,
          ∑ x4,
            if MathlibEnv.V6.q7xor x1 x2 = a ∧ MathlibEnv.V6.q7xor x3 x4 = b then w x1 * w x2 * w x3 * w x4 else 0) =
    MathlibEnv.V6.q7Pair w a b
MathlibEnv.V6.q7_pair_law_same_of_samples : ∀ (a b : MathlibEnv.V6.Side 2),
  (∑ x1, ∑ x2, ∑ x3, ∑ x4,
      if q7xor x1 x2 = a ∧ q7xor x3 x4 = b then q7P x1 * q7P x2 * q7P x3 * q7P x4 else 0) =
    ∑ x1, ∑ x2, ∑ x3, ∑ x4,
      if q7xor x1 x2 = a ∧ q7xor x3 x4 = b then q7Q x1 * q7Q x2 * q7Q x3 * q7Q x4 else 0
MathlibEnv.V6.q7_three_dim_three_sample_same : ∑ k, MathlibEnv.V6.q7P3 k ^ 3 = ∑ k, MathlibEnv.V6.q7Q3 k ^ 3
MathlibEnv.V6.q7_three_dim_fourth_moment : ∑ k, MathlibEnv.V6.q7P3 k ^ 4 = 89 / 32768 ∧
  ∑ k, MathlibEnv.V6.q7Q3 k ^ 4 = 353 / 131072 ∧ ∑ k, MathlibEnv.V6.q7P3 k ^ 4 ≠ ∑ k, MathlibEnv.V6.q7Q3 k ^ 4
-- NEW（Q7b 线性代数核心；全部对任意维 d 成立）：
@MathlibEnv.V6.q7bDotS : {d : ℕ} → (S : Finset (MathlibEnv.V6.q7bV d)) → (↥S → ZMod 2) → (↥S → ZMod 2) → ZMod 2
@MathlibEnv.V6.q7bDotLin : {d : ℕ} →
  (S : Finset (MathlibEnv.V6.q7bV d)) → (↥S → ZMod 2) → (↥S → ZMod 2) →ₗ[ZMod 2] ZMod 2
@MathlibEnv.V6.q7bPhi : {d : ℕ} → (S : Finset (MathlibEnv.V6.q7bV d)) → (↥S → ZMod 2) →ₗ[ZMod 2] MathlibEnv.V6.q7bV d
@MathlibEnv.V6.q7bRel : {d : ℕ} → (S : Finset (MathlibEnv.V6.q7bV d)) → Submodule (ZMod 2) (↥S → ZMod 2)
@MathlibEnv.V6.q7bWeight : {d : ℕ} → (S : Finset (MathlibEnv.V6.q7bV d)) → (↥S → ZMod 2) → ℕ
@MathlibEnv.V6.q7bRle : {d : ℕ} → (S : Finset (MathlibEnv.V6.q7bV d)) → ℕ → Submodule (ZMod 2) (↥S → ZMod 2)
@MathlibEnv.V6.q7bSignsCompatible : {d : ℕ} → (S : Finset (MathlibEnv.V6.q7bV d)) → ℕ → (↥S → ZMod 2) → Prop
@MathlibEnv.V6.q7bDotV : {d : ℕ} → MathlibEnv.V6.q7bV d → MathlibEnv.V6.q7bV d → ZMod 2
@MathlibEnv.V6.q7bDotVLin : {d : ℕ} → MathlibEnv.V6.q7bV d → MathlibEnv.V6.q7bV d →ₗ[ZMod 2] ZMod 2
@MathlibEnv.V6.q7bRle_le_rel : ∀ {d : ℕ} (S : Finset (MathlibEnv.V6.q7bV d)) (m : ℕ),
  MathlibEnv.V6.q7bRle S m ≤ MathlibEnv.V6.q7bRel S
@MathlibEnv.V6.q7bDotS_single : ∀ {d : ℕ} (S : Finset (MathlibEnv.V6.q7bV d)) (a : ↥S) (b : ↥S → ZMod 2),
  MathlibEnv.V6.q7bDotS S (Pi.single a 1) b = b a
@MathlibEnv.V6.q7bPhi_single : ∀ {d : ℕ} (S : Finset (MathlibEnv.V6.q7bV d)) (a : ↥S),
  (MathlibEnv.V6.q7bPhi S) (Pi.single a 1) = ↑a
@MathlibEnv.V6.q7b_sum_single : ∀ {d : ℕ} (S : Finset (MathlibEnv.V6.q7bV d)) (c : ↥S → ZMod 2),
  ∑ a, c a • Pi.single a 1 = c
@MathlibEnv.V6.q7bDotLin_single : ∀ {d : ℕ} (S : Finset (MathlibEnv.V6.q7bV d)) (a : ↥S) (b : ↥S → ZMod 2),
  (MathlibEnv.V6.q7bDotLin S b) (Pi.single a 1) = b a
@MathlibEnv.V6.q7bDotLin_surjective : ∀ {d : ℕ} (S : Finset (MathlibEnv.V6.q7bV d)),
  Function.Surjective (MathlibEnv.V6.q7bDotLin S)
@MathlibEnv.V6.q7bSignsCompatible_iff : ∀ {d : ℕ} (S : Finset (MathlibEnv.V6.q7bV d)) (m : ℕ) (b : ↥S → ZMod 2),
  MathlibEnv.V6.q7bSignsCompatible S m b ↔ ∀ c ∈ MathlibEnv.V6.q7bRle S m, MathlibEnv.V6.q7bDotS S c b = 0
@MathlibEnv.V6.q7bRange_dualMap : ∀ {d : ℕ} (S : Finset (MathlibEnv.V6.q7bV d)),
  (MathlibEnv.V6.q7bPhi S).dualMap.range = (MathlibEnv.V6.q7bRel S).dualAnnihilator
@MathlibEnv.V6.q7b_exists_char_of_compatible : ∀ {d : ℕ} (S : Finset (MathlibEnv.V6.q7bV d)) (m : ℕ) (b : ↥S → ZMod 2),
  MathlibEnv.V6.q7bSignsCompatible S m b →
    MathlibEnv.V6.q7bRle S m = MathlibEnv.V6.q7bRel S → ∃ h, ∀ (a : ↥S), b a = h ↑a
@MathlibEnv.V6.q7b_iff_core_suff : ∀ {d : ℕ} (S : Finset (MathlibEnv.V6.q7bV d)) (m : ℕ),
  MathlibEnv.V6.q7bRle S m = MathlibEnv.V6.q7bRel S →
    ∀ (b : ↥S → ZMod 2), MathlibEnv.V6.q7bSignsCompatible S m b → ∃ h, ∀ (a : ↥S), b a = h ↑a
@MathlibEnv.V6.q7bRle_eq_rel_of_all_compatible : ∀ {d : ℕ} (S : Finset (MathlibEnv.V6.q7bV d)) (m : ℕ),
  (∀ (b : ↥S → ZMod 2), MathlibEnv.V6.q7bSignsCompatible S m b → ∃ h, ∀ (a : ↥S), b a = h ↑a) →
    MathlibEnv.V6.q7bRle S m = MathlibEnv.V6.q7bRel S
@MathlibEnv.V6.q7b_iff_core : ∀ {d : ℕ} (S : Finset (MathlibEnv.V6.q7bV d)) (m : ℕ),
  MathlibEnv.V6.q7bRle S m = MathlibEnv.V6.q7bRel S ↔
    ∀ (b : ↥S → ZMod 2), MathlibEnv.V6.q7bSignsCompatible S m b → ∃ h, ∀ (a : ↥S), b a = h ↑a
@MathlibEnv.V6.q7b_perturbation_exists : ∀ {d : ℕ} (S : Finset (MathlibEnv.V6.q7bV d)) (m : ℕ),
  MathlibEnv.V6.q7bRle S m ≠ MathlibEnv.V6.q7bRel S →
    ∃ b, MathlibEnv.V6.q7bSignsCompatible S m b ∧ ¬∃ h, ∀ (a : ↥S), b a = h ↑a
@MathlibEnv.V6.q7b_sum_single_fin : ∀ {d : ℕ} (v : MathlibEnv.V6.q7bV d), ∑ i, v i • Pi.single i 1 = v
@MathlibEnv.V6.q7b_char_iff_dot : ∀ {d : ℕ} (S : Finset (MathlibEnv.V6.q7bV d)) (b : ↥S → ZMod 2),
  (∃ h, ∀ (a : ↥S), b a = h ↑a) ↔ ∃ t, ∀ (a : ↥S), b a = MathlibEnv.V6.q7bDotV (↑a) t
@MathlibEnv.V6.q7b_iff_core_translation : ∀ {d : ℕ} (S : Finset (MathlibEnv.V6.q7bV d)) (m : ℕ),
  MathlibEnv.V6.q7bRle S m = MathlibEnv.V6.q7bRel S ↔
    ∀ (b : ↥S → ZMod 2), MathlibEnv.V6.q7bSignsCompatible S m b → ∃ t, ∀ (a : ↥S), b a = MathlibEnv.V6.q7bDotV (↑a) t
@MathlibEnv.V6.q7b_translation_compatible : ∀ {d : ℕ} (S : Finset (MathlibEnv.V6.q7bV d)) (m : ℕ)
  (t : MathlibEnv.V6.q7bV d), MathlibEnv.V6.q7bSignsCompatible S m fun a => MathlibEnv.V6.q7bDotV (↑a) t
```

公理（`#print axioms`）：

```
'q7_single_edge_law'            depends on axioms: [propext, Classical.choice, Quot.sound]
'q7_independent_pairs_same'     depends on axioms: [propext, Classical.choice, Quot.sound]
'q7_pair_law_same_of_samples'   depends on axioms: [propext, Classical.choice, Quot.sound]
'q7_shared_reference_third_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
'q7_shared_reference_separates' depends on axioms: [propext, Classical.choice, Quot.sound]
'q7_shared_reference_test_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'q7_three_dim_fourth_moment'    depends on axioms: [propext, Classical.choice, Quot.sound]
'q7b_iff_core'                  depends on axioms: [propext, Classical.choice, Quot.sound]
'q7b_iff_core_translation'      depends on axioms: [propext, Classical.choice, Quot.sound]
'q7b_perturbation_exists'       depends on axioms: [propext, Classical.choice, Quot.sound]
```

（均在 DISPATCH 允许的三条公理内；无占位、无 `Classical.choice` 之外的额外选择。）

---

## 4. Q7a：已证内容、原始量词与精确数值

定义（`namespace MathlibEnv.V6`）：

* `q7xor x y = fun i => Bool.xor (x i) (y i)`：`F_2^d` 的逐位异或（`Side n = Fin n → Bool`）；
* `q7P x = if x 0 || x 1 then 3/16 else 7/16`，`q7Q x = if x 0 || x 1 then 5/16 else 1/16`
  （状态按 `00,01,10,11` 排序；`q7enc : Fin 4 → Side 2` 是该排序，`q7dec` 是逆编码）；
* `q7Edge w z = ∑_x w x * w (x ⊕ z)`：一对 iid 样本的异或差分布；
* `q7Pair w a b = q7Edge w a * q7Edge w b`（两条边来自两组独立样本）；
* `q7Triple w (z1,z2) = ∑_x w x * w (x⊕z1) * w (x⊕z2)`：共用参照 `X1` 时
  `(X1⊕X2, X1⊕X3) = (z1,z2)` 的概率；
* `q7LR z = if q7Triple q7Q z < q7Triple q7P z then 1 else 0`：似然比检验。

### 4.1 `q7_single_edge_law`（已证；原始量词：∀ 差向量 `z`，两世界各一条全称等式）

`∀ z : Side 2, q7Edge q7P z = if q7dec z = 0 then 19/64 else 15/64`，Q 同。
等价地（`q7_single_edge_law_table`，`q7enc 0..3` 即 `00,01,10,11`）：两世界的 4 值分布都逐项等于
`(19/64, 15/64, 15/64, 15/64)`。`q7dec z = 0` 恰刻画零差（`q7dec` 是 `q7enc` 的逆）。

### 4.2 `q7_independent_pairs_same`（已证；"独立抽样不可区分"的精确陈述）

1. `∀ l : List (Side 2), q7EdgeVec q7P l = q7EdgeVec q7Q l`
   —— **任意有限多条**独立边的联合概率（乘积）两世界相同；
2. `∀ a b, q7Pair q7P a b = q7Pair q7Q a b` —— 两条边 16 格联合分布两世界逐格相同；
3. 逐格精确值（P，Q 同）：`(零,零) = 361/4096`、恰一条零边 `= 285/4096`、其余 `= 225/4096`。

**独立性的诚实核验（同一文件，已证）**：`q7_pair_law_of_samples` 直接从"四重采样和"出发
（不预设分组独立）：
`∀ w a b, (∑_{x1..x4} [x1⊕x2=a ∧ x3⊕x4=b] · w x1 w x2 w x3 w x4) = q7Pair w a b`；
`q7_pair_law_same_of_samples` 直接比较两世界的**原始四重和**，得到逐格相等。
`n` 组独立样本对的同一结论在 Python 中对 `n = 1,2,3` 逐元组精确核对（脚本见 §7）。

### 4.3 `q7_shared_reference_third_moment`（已证；原始量词：三样本共参照、两条边同时为零）

* `∀ w : Side 2 → ℚ, q7Triple w (0,0) = ∑_x w(x)^3`（`q7Triple_zero`，对任意权重成立）；
* `q7Triple q7P (0,0) = 53/512`，`q7Triple q7Q (0,0) = 47/512`，
  且分别等于 `∑_x q7P(x)^3`、`∑_x q7Q(x)^3`。

### 4.4 `q7_shared_reference_separates`（已证；精确判别准则）

一个共参照三联组 `(X1,X2,X3)` 只给 16 值联合分布的一次抽样。把"接受 P"的**任意随机化检验**
写成 `φ : Side 2 × Side 2 → ℚ`（`0 ≤ φ ≤ 1`，`φ z` = 观察到 `z` 时接受 P 的概率），两侧误差为
`errP = ∑_z P(z)(1-φ z)`、`errQ = ∑_z Q(z) φ z`。已证：

1. 两世界联合分布不同：`q7Triple q7P (0,0) ≠ q7Triple q7Q (0,0)`（53/512 ≠ 47/512）；
2. **下界**：`∀ φ, 0 ≤ φ ≤ 1 → errP + errQ ≥ 247/256`；
3. **下界可达**：似然比检验 `q7LR` 使 `errP + errQ = 247/256`；
   存在性形式见 `q7_shared_reference_test_exists`：
   `∃ φ, (∀ z, 0 ≤ φ z) ∧ (∀ z, φ z ≤ 1) ∧ (errP + errQ) = 247/256`。

关键精确数值：`∑_z min(P,Q) = 1 - TV = 247/256`，即 **TV(P,Q) = 9/256**。
故单组抽样下两侧误差之和的最小值就是 `247/256 ≈ 0.965`，**不可能两侧都 ≤ 1/3**；
而独立抽样时两侧误差可同时为 0（§4.2）。两种"不可区分"强度不同。
（由 `TV(P^⊗n,Q^⊗n) ≤ n·TV` 得两侧 ≤ 1/3 的必要条件 `n ≥ ⌈(1/3)/(9/256)⌉ = 10`；
这是纸面推论，未在 Lean 中形式化。）

共参照 16 格精确表（Python 独立枚举核对，P / Q）：

| 差元组 | (0,0) | (0,b≠0) 或 (a≠0,0) | (a,a≠0) | (a≠b, 均非零) |
|---|---|---|---|---|
| P | 53/512 | 33/512 | 33/512 | 27/512 |
| Q | 47/512 | 35/512 | 35/512 | 25/512 |

（分别是 1 / 6 / 3 / 6 格，共 16 格；`∑ = 1`。）

### 4.5 余力：三维例（已证 + 数值）

`d = 3`，8 状态，计数 `8 + s1 + s2 + s3 + s·s1s2s3`（`s=+1` 为 P、`s=-1` 为 Q，除以 64）：

* P 计数 `(12,8,8,8,8,8,8,4)`，Q 计数 `(10,10,10,6,10,6,6,6)`（各和 64）；
* 3 样本：`∑_x P³ = ∑_x Q³ = 19/1024`（`q7_three_dim_three_sample_same`），
  且 Python 精确枚举确认 3 样本的**整个差联合分布**两世界相同（`D_3` 相同）；
* 4 样本：`∑_x P⁴ = 89/32768`、`∑_x Q⁴ = 353/131072`（`q7_three_dim_fourth_moment`），
  两者不等 ⇒ 4 样本可分开（与 oracle 输出一致；`δ = 1/8`、`k = 4`、`kδ = 1/2`）。

---

## 5. Q7b：频谱条件——已证线性代数核心 + 纸面接口（NEW）

题书 §Q7b 的候选等价：设 `S = {a ≠ 0 : φ(a) ≠ 0}`，`R = ker(以 S 为列的二元矩阵)`，
`R_{≤m}` 为重量 ≤ m 的核向量张成的空间；则对 m ≥ 2，**"对这一支持的所有分布都能恢复至平移"
⟺ `R_{≤m} = R`**。

### 5.1 模型（Lean 定义，全部在 `namespace MathlibEnv.V6`，`F2 d := Fin d → ZMod 2`）

* `q7bV d = MathlibEnv.V4.F2 d`；`S : Finset (q7bV d)` 为非零频谱支撑（不要求 span 满）；
* `q7bPhi S : (S → ZMod 2) →ₗ[ZMod 2] F2 d`，`c ↦ ∑_{a∈S} c a • a`；
* `q7bRel S = LinearMap.ker (q7bPhi S)`（关系空间 `R`，系数按 `F_2` 计，即 c 与 "supp(c) 是零和组" 对应）；
* `q7bWeight S c = #{a : c a ≠ 0}`；`q7bRle S m = span{c ∈ R : q7bWeight S c ≤ m}`；
* `q7bDotS S c b = ∑_a c a * b a`（`F_2` 双线性配对）；`q7bSignsCompatible S m b : Prop` 定义为
  `∀ c, q7bPhi S c = 0 → q7bWeight S c ≤ m → q7bDotS S c b = 0` —— 这是 "`D_m` 相同" 的显式频域形式
  （`q7bSignsCompatible_iff` 证明它等价于 "b 与 `R_{≤m}` 正交"）；
* `q7bDotV v t = ∑_i v i * t i`，`q7bDotVLin t : F2 d →ₗ[ZMod 2] ZMod 2`（`v ↦ v·t`）。

### 5.2 已证（Lean，**任意维 d**、任意 S、任意 m；无 m ≥ 2 假设）

| 定理 | 内容 |
|---|---|
| `q7b_iff_core` | `R_{≤m} = R ↔ ∀ b, SignsCompatible → ∃ h : F2 d →ₗ F2, ∀ a, b a = h a` |
| `q7b_iff_core_translation` | 同上，把平移写成 `∃ t : F2 d, ∀ a, b a = a·t` |
| `q7b_iff_core_suff` | 唯一性方向：`R_{≤m} = R` ⇒ 相容符号扰动都是平移 |
| `q7b_perturbation_exists` | 必要性方向：`R_{≤m} ≠ R ⇒ ∃ b` 相容但**不是**平移 |
| `q7b_translation_compatible` | 平移总相容（任意 m，与 `R_{≤m} = R` 无关） |
| `q7bRange_dualMap` | 关键恒等式：`range (q7bPhi S).dualMap = (q7bRel S).dualAnnihilator` |
| `q7b_char_iff_dot` | 线性泛函 `h : F2 d → F2` 恰等于与某 `t` 的点积（`h a = a·t`） |
| `q7bSignsCompatible_iff` | 频域乘积条件 ⟺ 与 `R_{≤m}` 正交（`∀ c ∈ R_{≤m}, ∑ c_a b_a = 0`） |
| `q7bRle_le_rel`、`q7bRle_eq_rel_of_all_compatible` | `R_{≤m} ≤ R`；反向：所有相容扰动是平移 ⇒ `R_{≤m} = R` |

**证明路线**（3 步，全部为标准有限线性代数）：

1. **对偶零化子**：`range Φ* = (ker Φ)ᵒ`（Mathlib `LinearMap.range_dualMap_eq_dualAnnihilator_ker`）。
2. **唯一性**：`b` 与 `R = ker Φ` 正交 ⇒ 线性泛函 `ℓ_b = q7bDotLin b ∈ Rᵒ = range Φ*`，
   故存在 `h : F2 d →ₗ F2` 使 `h ∘ Φ = ℓ_b`；取 `c = e_a`（`q7bPhi_single`）得 `b a = h a`；
   再用 `q7b_char_iff_dot` 把 `h` 写成 `a ↦ a·t`。
3. **必要性（反推）**：若 `R_{≤m} ≠ R`，由单调性 `(R)ᵒ ≤ (R_{≤m})ᵒ`；若两者相等，用
   `Subspace.dualAnnihilator_inj` 与双重零化子得 `R_{≤m} = R`，矛盾。于是可取
   `b ∈ (R_{≤m})ᵒ \ (R)ᵒ`：它相容（与 `D_m` 相容）但不是平移 —— 即 `q7b_perturbation_exists`。

**量词**：`∀ d : ℕ, ∀ S : Finset (F2 d), ∀ m : ℕ` 全称成立（不依赖 `S` 是否 span 满 `F2 d`、不依赖
`2 ≤ m`；统计解释只在 `m ≥ 2` 时使用）。平移按 `t ∈ F2 d` 全称（`q7b_char_iff_dot` 覆盖了
`span S` 不满时 `t` 不唯一的自由度）。

### 5.3 小规模精确验证（`python -B plan_v6/runs/sample/sub_q7b/verify_q7b.py`，退出码 0，约 25 s）

* **线性代数**：d=2 全部 8 个 S、d=3 全部 128 个 S（含空 S），m=1..5，逐一核验
  ①零化子 = 平移集、②`R_{≤m}=R ⟺ (R_{≤m})ᵒ=Rᵒ`、③`R_{≤m}=R ⟺ (R_{≤m})ᵒ ⊆ 平移集`、
  ④`R_{≤m} ≠ R` 时存在非平移相容扰动。**全部 PASS**（失败项 0）。
  满足 `R_{≤m}=R` 的 S 数量：d=2 为 7,7,8,8（m=1..4）；d=3 为 57,57,121,128,128（m=1..5）。
* **分布层**：对每个 S 构造频谱恰为 S、模长 `δ = 1/2^d` 的分布（整数计数
  `2^d + ∑_{a∈S} s_a(-1)^{a·x}`，分母 `2^{2d}`），对 m=2..4 与**全部**符号扰动 `b` 直接按 m 元组
  枚举计算 `D_m` 整数表，验证：`D_m` 表相同 ⟺ `b ⊥ R_{≤m}`；`分布只差平移 ⟺ b 是平移`；
  以及 `R_{≤m}=R` 时 "D_m 相同 ⇒ 只差平移"。d=2 共 81 组、d=3 共 6561 组，**全部 PASS**。
* **最小见证（恰好复现 Q7a）**：`d=2, m=2, S={e1,e2,11}, b=(0,0,1)`：
  `p = (7,3,3,3)/16`、`p' = (5,5,5,1)/16`，两者的 `D_2` 表**完全相同**但互不为平移
  （这是 `R_{≤2} ≠ R` 的非平移扰动的具体实例）；`m=3` 时 `R_{≤3} = R`，唯一性成立
  —— 与 Q7a 的 `53/512 vs 47/512` 现象一致。
* **Q7a 两个实例的关系空间**：d=2 `S={e1,e2,11}` 的 `R` 重量 3（`R_{≤2}≠R`、`R_{≤3}=R`）；
  d=3 `S={e1,e2,e3,111}` 的 `R` 重量 4（`R_{≤2,3}≠R`、`R_{≤4}=R`）。

### 5.4 仍属纸面/未形式化的接口（PARTIAL）

1. **"`D_m` 相同 ⟺ `q7bSignsCompatible`" 未形式化**：需要 `D_m` 的 Fourier 展开
   （`D_m` 在频率组 `(c_2,…,c_m)` 处的系数 = `φ(Σ c_i)∏φ(c_i)`，即所有 m 元零和组的乘积）、
   `m=2` 给出 `|φ|`、以及"补零到长度 m"的自由度。本包按题书许可只交线性代数核心。
2. **非平移符号扰动的"正概率实现"未形式化**：题书要求给所有非零频率同一充分小模长使两次反演
   均为正概率；Lean 只证了符号层面的存在性。纸面：取 `|φ(a)| = δ` 充分小则
   `p(x) ≥ 2^{-d}(1 - Σ_{a∈S}δ) > 0`（脚本的分布层验证正是这样取的 `δ = 1/2^d`）。
3. **指标对齐已核对**：m 个样本给 m-1 条差，但 `D_m` 的频域条件恰是"重量 ≤ m 的关系"
   （0 频率可自由补齐），故题书 `R_{≤m}` 的指标是正确的。
4. **文献**：Pebody 等 `d+1` 阶重构结论按题书引用标注为**外部**，本轮未联网独立核实
   （不把该阶数当新发现）。


---

## 6. Q7c：纸面路线评估

题书 §Q7c：`d ≥ 2` 固定，`k = d+1`，`S = {e1,…,ed,1}`；频谱模长 `δ`，`0 < kδ ≤ 1/2`；
比较"全正"与"仅最后一个符号为负"两世界；每组 `m` 个样本只给 `D_m` 一次抽样，各组独立，
要求两侧错误率 ≤ 1/3。

* **已数值核对（非定理）**：`m < k` 不可能（题书断言，我们未证）；`m = k` 时的卡方能量
  `E_U[(dD_k^+/dU - dD_k^-/dU)^2] = 4·k!·δ^{2k}`。`python -B plan_v6/summary_oracle.py`
  的 Q7 行给出 `d=2,k=3: energy=3/512`（`= 4·3!·(1/4)^6 ✓`）与
  `d=3,k=4: energy=3/524288`（`= 4·4!·(1/8)^8 ✓`），与脚本公式一致。
* **待验猜想**：`m ≥ k` 时最少组数是否为 `Θ_d(max{1, (mδ²)^{-k}})`。
  上界（把每组分成 k 小份取各字符均值再相乘、参照符号相消）与下界（整组加一次均匀平移 +
  按非零频率个数用 Parseval 计数；`mδ² ≤ 1` 时几何平均给统一正下界，再卡方转乘积分布）
  **都未证明**；常数是否随维数失控未验。
* **我们做到的**：d=2、k=3 的单组情形已给出精确统计量（TV = 9/256，单组最小总误差 247/256，
  见 §4.4），可作为 Q7c 的最小实例基准；但"重复抽组所需组数"的下界/上界仍是猜想。
* 文献定位按题书 §Q7（Pebody 等）标注为外部，本轮未联网核对首创性。

---

## 7. 数值复核（脚本、日志、原始表）

### 7.1 `python -B plan_v6/summary_oracle.py`（复跑，退出码 0，末行 `V6 SUMMARY CHECKS PASSED`）

相关行（与题书/任务书核对一致）：

```
Q7 | d=2 k=2 identical=True,  all equal: 19/64 vs 19/64,  energy=0
Q7 | d=2 k=3 identical=False, all equal: 53/512 vs 47/512, energy=3/512
Q7 | d=3 k=2 identical=True,  all equal: 17/128 vs 17/128, energy=0
Q7 | d=3 k=3 identical=True,  all equal: 19/1024 vs 19/1024, energy=0
Q7 | d=3 k=4 identical=False, all equal: 89/32768 vs 353/131072, energy=3/524288
```

### 7.2 `python -B plan_v6/runs/sample/check_q7.py`（本包独立实现，退出码 0）

覆盖并断言了：单边分布 `(19,15,15,15)/64`；n=1,2,3 组独立样本对的联合分布原始枚举
（两世界相同、且等于边分布乘积；n=2 的 16 格表 `361/4096`、`285/4096`、`225/4096`）；
共参照 3 样本的 16 格表与 `53/512`、`47/512`、`TV = 9/256`、`∑min = 247/256`；
事件检验错误率 `459/512` 与 `47/512`；`n ≥ 10` 的必要条件；d=3 的 `k=2..5` 全表相同性
（k≤3 相同、k≥4 不同）与 `∑P⁴ = 89/32768`、`∑Q⁴ = 353/131072`；Q7b 两个关系空间的
`span(R_{≤m})` 核对。全部断言通过（日志 `check_q7_out.log`）。

### 7.3 `python -B plan_v6/runs/sample/sub_q7b/verify_q7b.py`（NEW，退出码 0，约 25 s）

覆盖：d=2（8 个 S）/ d=3（128 个 S）的全部 S、m=1..5 的线性代数等价核验（零化子 = 平移集、
双向等价、非平移扰动存在性）；分布层对每个 S 构造频谱恰为 S 的分布并对全部符号扰动 b、
m=2..4 直接枚举 m 元组计算 `D_m` 整数表（d=2 81 组、d=3 6561 组），验证
`D_m 相同 ⟺ b ⊥ R_{≤m}`、`只差平移 ⟺ b 是平移`、`R_{≤m}=R` 时的唯一性；给出最小见证
`d=2, m=2, S={e1,e2,11}, b=(0,0,1)`：`(7,3,3,3)/16 ↔ (5,5,5,1)/16` 的 `D_2` 表相同但非平移。
全部断言通过（日志 `sub_q7b/verify_q7b.log`）。

---

## 8. 未完成项 / 阻塞

1. **Q7b 的"分布层接口"未形式化（已交线性代数核心）**：`R_{≤m}=R` 的等价性现已在 Lean 中**证明**
   （`q7b_iff_core` / `q7b_iff_core_translation` / `q7b_perturbation_exists`，任意维 d）。
   仍属纸面的是两座"桥"：(a) `D_m` 相同 ⟺ `q7bSignsCompatible`（Fourier 展开 + 补零 +
   `m=2` 给模长）；(b) 非平移扰动的正概率实现（充分小模长使反演为正）。详见 §5.4。
2. **Q7c 组数 `Θ_d(...)` 的上/下界未证明**；只有 `m=k` 能量公式的数值核对。
3. **Q7a 的 `n ≥ 10` 必要组数**是纸面推论（TV 次可加性），未 Lean 形式化；
   且这是必要条件，非充分、非 sharp。若需要，可后续形式化 n 组联合分布（TV 次可加）。
4. **`d ≥ 4` 的数值枚举未做**；三维例只做了 `k=4` 的 `∑w⁴` 判别（未证 d=3 全分布层面的最小样本数定理，
   只证了 3 样本与 4 样本的判别现象）。Q7b 的 Lean 核心本身对任意 d 成立，不受此限制。
5. `q7_pair_law_of_samples` 只做了**两条边**的从采样和到乘积的证明；n 条边的同类证明留作
   product 形式（`q7EdgeVec`）＋"任意有限条边"的乘积陈述，n 条边的原始采样和恒等式未逐条形式化
   （Python 对 n ≤ 3 精确核对了联合分布）。

---

## 9. 文件清单（本包独占写入范围内）

| 文件 | 说明 |
|---|---|
| `mathlib_env/MathlibEnv/V6/RelativeLaw.lean` | 交付 Lean 模块（727 行，`lake env lean` 退出码 0；含 Q7a/Q7c/Q7b） |
| `plan_v6/runs/sample/RESULT.md` | 本报告 |
| `plan_v6/runs/sample/check_q7.py` | 独立精确复核脚本（Fraction，确定性枚举） |
| `plan_v6/runs/sample/check_q7_out.log` | 上述脚本输出日志 |
| `plan_v6/runs/sample/sub_q7b/verify_q7b.py` | **NEW**：Q7b 频谱条件的线性代数 + 分布层精确验证（纯整数枚举） |
| `plan_v6/runs/sample/sub_q7b/verify_q7b.log` | **NEW**：上述脚本输出日志（退出码 0，全 PASS） |
| `plan_v6/runs/sample/summary_oracle_rerun.log` | `summary_oracle.py` 复跑日志 |
| `plan_v6/runs/sample/lean_build.log` | Lean 单文件编译日志（空） |
| `plan_v6/runs/sample/draft/RelativeLaw.lean` | 交付文件的开发副本（Q7b 整合前版本，保留备查） |
| `plan_v6/runs/sample/draft/q7b.lean` | **NEW**：Q7b 部分的开发草稿（已并入交付文件） |
| `plan_v6/runs/sample/draft/check.lean`、`draft/check_out.txt` | `#check`/`#print axioms` 采集文件与输出 |
| `plan_v6/runs/sample/draft/merge_q7b.py` | **NEW**：Q7b 内容并入 `RelativeLaw.lean` 的一次性整合脚本 |
| `plan_v6/runs/sample/draft/probe*.lean`、`draft/q7b_probe.lean` | API/战术探针（草稿，不参与验收） |

未写任何其他文件；未跑 `lake build`；未做 Git；未装包；未外发。
