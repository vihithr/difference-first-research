# Dual 包 RESULT（题 P2、C5）

- 包负责人：`dual`；独占交付 `mathlib_env/MathlibEnv/V6/Dual.lean`、`mathlib_env/MathlibEnv/V6/CutPrice.lean`
- 环境：Lean 4.36.0 + Mathlib v4.36.0；工程 `lean`
- 单文件编译（**未跑 `lake build`**，按纪律）：

```powershell
Set-Location lean
$env:PATH = "<lean-bin>;$env:PATH"
lake env lean MathlibEnv/V6/Dual.lean       # 退出码 0（2026-12-13 实测）
lake env lean MathlibEnv/V6/CutPrice.lean   # 退出码 0（2026-12-13 实测）
lake env lean ..\plan_v6\runs\dual\checks.lean   # 退出码 0，输出见 checks.log
```

- 公理检查：`#print axioms` 全部为 `[propext, Classical.choice, Quot.sound]`（见 `plan_v6/runs/dual/checks.log`），无禁用词（`sorry/admit/axiom/native_decide/unsafe/implemented_by/extern` 均未出现，含注释）。
- 文件均 `import MathlibEnv.V6.Core`，模块 docstring 在 import 之后；命名空间 `MathlibEnv.V6.P2` / `MathlibEnv.V6.C5`，未与其它包重名。

---

## 1. 逐条状态

| 题 | 交付内容 | 状态 |
|---|---|---|
| P2 一般三命题等价 | `p2_three_way`（+ 两个 iff + 三个单向） | **已证（Lean，一般情形，V/E 无有限维假设）** |
| P2 反例（`V=ℂ` 视为 `ℚ` 空间、恒等射入一维复空间） | `Counterexample` 命名空间 9 条 | **已证（含具体核向量与 (a)(b)(c) 三条失败）** |
| P2 自然配对 `Ŵ_r/W ≃ (W^⊥/H_r)^*` | `NaturalPairing` 命名空间 20+ 条，主定理 `p2_natural_pairing` | **已证（显式配对，两侧非退化 + 维数相等）** |
| P2 (a) 的 finrank 等式表述 | 未落成独立 Lean 定理 | **纸面**（见 §2 说明；不改变主定理的等价链） |
| C5 局部展平秩二分 / 局部限制单调 | `cutRank_dichotomy`、`cutRank_mono` | **已证（抽象秩模型）** |
| C5 加权 `log₂` 秩 = `C_μ(S) log₂ q` | `weighted_log_rank`、`weighted_log_rank_two` | **已证（一般 `w : CutWt n`，接 `V6.Core.cutPrice`）** |
| C5 张量积可加（秩乘 / 直和加，2×2 具体例） | `rank_tensor_two`、`rank_block_two` | **已证（具体 2×2 / 2 个一维块）** |
| C5 跨切割秩 `q`、同侧秩 `1`（2×2 矩阵实现） | `cross_rank_two`、`same_rank_one` | **已证（`q=2` 的显式矩阵）** |
| C5 一般 `|S|` 的展平矩阵秩 `=q`/`1` | 未形式化为一般定理 | **纸面**（见 §5，只做 q=2 具体矩阵 + 抽象秩模型） |

---

## 2. P2 一般定理：原始量词、定义与完整类型

### 2.1 设定与量词（原文照录）

原题：`K ⊆ F` 是域扩张，`V` 是 `K` 空间，`E` 是 `F` 空间，`Δ : V →ₗ[K] E` 为 `K` 线性。
Lean 中的完整变量环境（**无有限维假设**）：

```lean
variable {K F V E : Type*}
  [Field K] [Field F] [Algebra K F]
  [AddCommGroup V] [Module K V]
  [AddCommGroup E] [Module F E] [Module K E] [IsScalarTower K F E] [SMulCommClass K F E]
```

（`[Module K E]`、`[IsScalarTower K F E]`、`[SMulCommClass K F E]` 是"`E` 是 `F` 空间因而也是 `K` 空间"的标准接口；在一切 `K ⊆ F` 域扩张上都自动成立。）

### 2.2 三个条件（定义全文）

```lean
def RankPreserving (K F V E : Type*) [Field K] [Field F] [Algebra K F]
    [AddCommGroup V] [Module K V]
    [AddCommGroup E] [Module F E] [Module K E] [IsScalarTower K F E] [SMulCommClass K F E]
    (Δ : V →ₗ[K] E) : Prop :=
  ∀ (ι : Type) [Fintype ι] (v : ι → V), LinearIndependent K v →
    LinearIndependent F fun i => Δ (v i)

def BaseChangeInjective (K F V E : Type*) ... (Δ : V →ₗ[K] E) : Prop :=
  ∀ x y : F ⊗[K] V, baseChangeMap Δ x = baseChangeMap Δ y → x = y

def FunctionalFactorization (K F V E : Type*) ... (Δ : V →ₗ[K] E) : Prop :=
  ∀ f : V →ₗ[K] F, ∃ φ : E →ₗ[F] F, (φ.restrictScalars K).comp Δ = f
```

基扩张映射（定义在 `P2.bilin` 之上）：

```lean
noncomputable def baseChangeMap (Δ : V →ₗ[K] E) : F ⊗[K] V →ₗ[F] E :=
  TensorProduct.AlgebraTensorModule.lift (bilin Δ)

@[simp] theorem baseChangeMap_tmul (Δ : V →ₗ[K] E) (b : F) (v : V) :
    baseChangeMap Δ (b ⊗ₜ[K] v) = b • Δ v
```

### 2.3 定理全名与完整类型

| 全名 | 完整类型（简写为上述环境） |
|---|---|
| `MathlibEnv.V6.P2.rankPreserving_imp_baseChangeInjective` | `∀ (Δ : V →ₗ[K] E), RankPreserving K F V E Δ → BaseChangeInjective K F V E Δ` |
| `MathlibEnv.V6.P2.baseChangeInjective_imp_factorization` | `∀ (Δ : V →ₗ[K] E), BaseChangeInjective K F V E Δ → FunctionalFactorization K F V E Δ` |
| `MathlibEnv.V6.P2.factorization_imp_rankPreserving` | `∀ (Δ : V →ₗ[K] E), FunctionalFactorization K F V E Δ → RankPreserving K F V E Δ` |
| `MathlibEnv.V6.P2.p2_rankPreserving_iff_baseChangeInjective` | `∀ (Δ : V →ₗ[K] E), RankPreserving K F V E Δ ↔ BaseChangeInjective K F V E Δ` |
| `MathlibEnv.V6.P2.p2_baseChangeInjective_iff_factorization` | `∀ (Δ : V →ₗ[K] E), BaseChangeInjective K F V E Δ ↔ FunctionalFactorization K F V E Δ` |
| `MathlibEnv.V6.P2.p2_three_way` | `∀ (Δ : V →ₗ[K] E), RankPreserving K F V E Δ ↔ BaseChangeInjective K F V E Δ ∧ FunctionalFactorization K F V E Δ` |
| `MathlibEnv.V6.P2.baseChangeMap_comp_subtype` | `∀ (Δ) (W : Submodule K V) (z : F ⊗[K] W), baseChangeMap Δ ((LinearMap.lTensor F W.subtype) z) = baseChangeMap (Δ.comp W.subtype) z` |

### 2.4 关于 (a) 的读法（重要，必须写进人话报告）

原题括号写 "rank over K of every finite family"。**若按字面理解成"纯 `K` 秩保持不变"，三命题不等价**：
`Δ` 是 `K` 线性单射 ⇒ 任何有限组的 `K` 秩自然保持，但 (b) 仍可失败（本包反例正是如此）。
因此 P2 中真正有内容的 (a) 必须读作"**像的 `F` 秩等于原有限组的 `K` 秩**"，即
`LinearIndependent K v → LinearIndependent F (Δ ∘ v)`；这也正是题面"单纯 `K` 单射不够"所指。
本包用 2×2 的 `ℚ ⊆ ℂ` 反例把这一点钉死（§3）。

**纸面未形式化项**：由上述 (a) 可推出对每个有限族
`finrank K (span K (range v)) = finrank F (span F (range (Δ ∘ v)))`
（取 `span v` 的 `K` 基 + 像的 `F` 线性无关性）。该 finrank 等式**尚未**单独写成 Lean 定理；
主定理的等价链不依赖它。**不得**把它说成已机检。

### 2.5 证明路线（写进人话报告）

- (a) ⇒ (b)：先用 `TensorProduct.exists_finite_submodule_right_of_setFinite` 把任意 `z : F ⊗[K] V`
  拉进某个有限维 `W ≤ V` 的 `F ⊗[K] W`，再取 `W` 的 `K` 基 `b`、用 `Module.Basis.baseChange`
  把 `z` 写成 `∑ cᵢ · (1 ⊗ bᵢ)`；`(a)` 给出 `Δ bᵢ` 的 `F` 线性无关，故系数全零、`z = 0`。
- (b) ⇒ (c)：给定 `f : V →ₗ[K] F`，构造 `F` 线性泛函 `L_f : F ⊗[K] V →ₗ[F] F`，
  在 `Φ` 的像上用 `Φ` 的可逆性定义 `φ₀`，再用 `LinearMap.exists_extend` 延拓到 `E`；
  验证 `φ(Δ v) = L_f(1 ⊗ v) = f v`。
- (c) ⇒ (a)：对有限 `K` 无关组 `v`，用 `Module.Basis.extend` 把它延拓成 `V` 的基，
  取坐标泛函 `f_j`（`f_j(v_i) = δ_{ij}`）；`(c)` 给 `φ_j`，于是任何
  `∑ gᵢ • Δ vᵢ = 0` 作用 `φ_j` 得 `g_j = 0`。

---

## 3. P2 反例（精确陈述 + 最小见证）

设定：`K = ℚ`、`F = ℂ`、`V = ℂ`（`ℚ` 空间）、`E = ℂ`（一维复空间），`Δ = 恒等`。

| 全名 | 陈述 |
|---|---|
| `Counterexample.delta` | `ℂ →ₗ[ℚ] ℂ := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).restrictScalars ℚ` |
| `Counterexample.delta_apply` | `∀ z, delta z = z` |
| `Counterexample.delta_injective` | `Function.Injective delta`（**单纯 `K` 单射成立**） |
| `Counterexample.q_linearIndependent` | `LinearIndependent ℚ (fun i : Fin 2 => ![1, Complex.I] i)` |
| `Counterexample.c_linearDependent` | `¬ LinearIndependent ℂ (fun i : Fin 2 => ![1, Complex.I] i)`（`ℂ` 在自身上一维） |
| `Counterexample.not_rankPreserving` | `¬ RankPreserving ℚ ℂ ℂ ℂ delta` |
| `Counterexample.kernel_witness_ne_zero` | `Complex.I ⊗ₜ[ℚ] 1 - 1 ⊗ₜ[ℚ] Complex.I ≠ 0` |
| `Counterexample.kernel_witness_maps_zero` | `baseChangeMap delta (I ⊗ₜ 1 - 1 ⊗ₜ I) = 0` |
| `Counterexample.not_baseChangeInjective` | `¬ BaseChangeInjective ℚ ℂ ℂ ℂ delta` |
| `Counterexample.not_functionalFactorization` | `¬ FunctionalFactorization ℚ ℂ ℂ ℂ delta` |

精确结论：`Δ` 是 `ℚ` 线性单射（因而保持所有有限组的 `ℚ` 秩），但
(i) 存在 `ℚ` 无关的 `(1, I)` 其像在 `ℂ` 上线性相关（(a) 失败）；
(ii) 基扩张 `ℂ ⊗[ℚ] ℂ → ℂ` 有非零核向量 `I ⊗ 1 - 1 ⊗ I`（(b) 失败）；
(iii) 共轭等 `ℚ` 线性泛函不能分解为复线性泛函与恒等射的复合（(c) 失败）。

---

## 4. P2 自然配对 `Ŵ_r/W ≃ (W^⊥/H_r)^*`

环境：`L : Submodule (ZMod 2) (F2 n × F2 k)`、`r : ℕ`；`W = V4.Wsub L`、`W^⊥ = V4.Wdual L`、
`H_r = V4.Wlow L r`、`Ŵ_r = V4.Wr L r`（P1/V4 冻结接口，`Wsub ≤ Wr`、`Wlow ≤ Wdual`）。

商用包含映射表达：

```lean
noncomputable def WsubInWr : Submodule (ZMod 2) ↥(V4.Wr L r) :=
  (V4.Wsub L).comap (V4.Wr L r).subtype
noncomputable def WlowInWdual : Submodule (ZMod 2) ↥(V4.Wdual L) :=
  (V4.Wlow L r).comap (V4.Wdual L).subtype
```

主定理（完整类型）：

```lean
theorem MathlibEnv.V6.P2.NaturalPairing.p2_natural_pairing
    {n k : ℕ} (L : Submodule (ZMod 2) (V4.F2 n × V4.F2 k)) (r : ℕ) :
    ∃ e : (↥(V4.Wr L r) ⧸ WsubInWr L r) ≃ₗ[ZMod 2]
        Module.Dual (ZMod 2) (↥(V4.Wdual L) ⧸ WlowInWdual L r),
      ∀ (x : ↥(V4.Wr L r)) (h : ↥(V4.Wdual L)),
        e (Submodule.Quotient.mk x) (Submodule.Quotient.mk h)
          = Track2.fdot (h : V4.F2 n) (x : V4.F2 n)
```

支撑它的关键定理：

| 全名 | 内容 |
|---|---|
| `NaturalPairing.naturalPairing` | 配对 `([x],[h]) ↦ ⟨h,x⟩` 的显式线性映射 `(↥Wr ⧸ WsubInWr) →ₗ Dual (↥Wdual ⧸ WlowInWdual)` |
| `NaturalPairing.naturalPairing_mk` | `naturalPairing (mk x) (mk h) = Track2.fdot h x`（代表元无关） |
| `NaturalPairing.naturalPairing_injective` | `Function.Injective`（左侧非退化：`x ∉ W ⟹ ∃ h ∈ W^⊥, ⟨h,x⟩ ≠ 0`） |
| `NaturalPairing.naturalPairing_surjective` | `Function.Surjective`（右侧非退化；由两侧 `finrank` 相等 + `injective ↔ surjective`） |
| `NaturalPairing.finrank_domain` | `finrank (↥Wr ⧸ WsubInWr) = dDef L - drDef L r` |
| `NaturalPairing.finrank_codomain` | `finrank (Dual (↥Wdual ⧸ WlowInWdual)) = dDef L - drDef L r` |

**不是"等维任选"**：同构由显式配对给出（`naturalPairing_mk` 钉住每个代表元上的取值），
再用"单射 + 两侧维数相等"得到双射；`WsubInWr`/`WlowInWdual` 正是 `Ŵ_r/W` 与 `W^⊥/H_r` 的商表示。

**与 L3 受保护参数空间比较**（纸面，未形式化）：这里的对偶空间是**全体** `ZMod 2` 线性泛函构成的
`Ŵ_r/W` 对偶；L3 的"受保护参数空间"是其中由允许的局部分数张成的子空间，一般严格更小，
故本同构不能替代"受限参数更新"的结论——两者必须在报告中分开陈述。

---

## 5. C5：宽 `q` 共享指标、展平秩与切割价格

文件 `MathlibEnv/V6/CutPrice.lean`（命名空间 `MathlibEnv.V6.C5`）。

### 5.1 抽象局部秩模型

宽 `q` 的共享指标沿固定切割 `S` 展平：跨切割（`S` 同时碰到两侧）时为 `q`，否则为 `1`。

```lean
noncomputable def cutRank (S : Finset (Fin n)) (q : ℕ) (x : Side n) : ℕ :=
  if (∃ i ∈ S, x i = true) ∧ (∃ i ∈ S, x i = false) then q else 1

theorem cutRank_dichotomy (S) (q) (x) : cutRank S q x = q ∨ cutRank S q x = 1
theorem cutRank_mono {S T} (hST : S ⊆ T) (q) (hq : 1 ≤ q) (x) :
    cutRank S q x ≤ cutRank T q x          -- 局部限制单调
theorem weighted_log_rank (w : CutWt n) (S) (q) (hq : 1 ≤ q) :
    ∑ x, w x * Real.logb 2 (cutRank S q x : ℝ) = cutPrice w S * Real.logb 2 (q : ℝ)
theorem weighted_log_rank_two (w : CutWt n) (S) :
    ∑ x, w x * Real.logb 2 (cutRank S 2 x : ℝ) = cutPrice w S     -- q = 2
```

`cutPrice` 是 `V6.Core`（即 V5 切割价格 `C_μ(S)`）的冻结定义，故 `weighted_log_rank` 正是
"**加权平均的 `log₂` 展平秩 = `C_μ(S) log₂ q`**"（权重无需归一化）；`q = 2` 时平均 `log₂` 秩恰为 `C_μ(S)`。

### 5.2 具体 2×2 秩例（`q = 2`）

| 全名 | 陈述 |
|---|---|
| `C5.cross_rank_two` | `Matrix.rank (1 : Matrix (Fin 2) (Fin 2) ℚ) = 2`（跨切割展平 = 恒等矩阵，秩 `q = 2`） |
| `C5.same_rank_one` | `Matrix.rank (Matrix.of (fun (_ : Fin 1) (_ : Fin 2) => (1 : ℚ))) = 1`（同侧展平 = 全 1 的 `1×2` 矩阵，秩 1） |
| `C5.rank_tensor_two` | `Module.finrank ℚ ((Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ)) = 2 * 2`（张量积秩可乘：`4 = 2·2`） |
| `C5.rank_block_two` | `Module.finrank ℚ ((Fin 1 → ℚ) × (Fin 1 → ℚ)) = 1 + 1`（直和/分块对角秩可加：`2 = 1+1`） |

### 5.3 未完成（C5 一般情形，纸面）

对一般 `|S| = m`、切割把 `S` 分成 `A`（正侧）与 `B`（负侧），张量
`T = ∑_{j=1}^q ⊗_{i∈S} e_j` 沿 `(A,B)` 展成 `q^{|A|} × q^{|B|}` 矩阵
`M[(a_i),(b_i)] = 1`（所有坐标同为一个 `j`）否则 `0`：当 `A,B` 均非空秩为 `q`，一边为空时为 `1`。
**这一般矩阵秩陈述尚未形式化**（只做了 `q=2, m=2` 的具体矩阵 + 抽象 `cutRank` 模型）；
一般形式的证明思路同上（向量 `u_j` 是各坐标"全等于 `j`"的指示向量，线性无关）。
**不得**把抽象 `cutRank` 模型当成一般矩阵秩结论。另：本包**不**推断加权几何平均是直和可加的谱点
（题面边界）——`weighted_log_rank` 只是展平矩阵秩的加权 `log` 恒等式。

---

## 6. 未完成项 / 部分项（汇总，供主代理判断）

1. P2 (a) 的 **finrank 等式表述**未单独形式化（纸面，见 §2.4）。
2. P2 与 L3 受保护参数空间的**比较**未落成 Lean 定理（纸面，见 §4）。
3. C5 **一般 `m`** 的展平矩阵秩 `= q / 1` 未形式化（只做 `q=2` 具体例 + 抽象秩模型，见 §5.3）。
4. 未跑 `lake build`、未跑工程验收器（按派工纪律由主代理串行调度）。

## 7. 搜索范围与剪枝（"未找到"必须写清范围）

- **Mathlib 现成定理检索**（`lean\.lake\packages\mathlib\Mathlib`，`rg` 检索）：
  `LinearAlgebra/TensorProduct/*`（Basis/Basic/Tower/Pi/Finiteness/Lift）、
  `LinearAlgebra/Dimension/*`（Constructions/RankNullity/Finrank/Free）、
  `LinearAlgebra/Dual/*`（Defs/Lemmas/Basis）、`LinearAlgebra/Quotient/Basic`、
  `LinearAlgebra/LinearIndependent/*`、`LinearAlgebra/Basis/VectorSpace`、
  `Algebra/Module/Submodule/*`、`LinearAlgebra/BilinearForm/*`、`LinearAlgebra/Matrix/Rank`。
  **没有**现成的"rank-preserving ⟺ base change injective ⟺ functional factorization"整条定理，
  故自行用上述零件构造（`AlgebraTensorModule.lift`、`Basis.baseChange`、
  `exists_finite_submodule_right_of_setFinite`、`LinearMap.exists_extend`、
  `Basis.extend`、`LinearMap.ofInjective` 等）。
- **未使用任何外部定理/外部数据**；P2 的反例与主定理全部自足。
- 未运行 `decide`/大枚举：P2、C5 均为一般命题/小规模显式矩阵，无枚举搜索。
- **C5 代码复用**：`Track2.evalAt/fdot/mem_dual/t23_dual_dual/mem_approx_iff`、
  `V4.Wsub/Wdual/Wlow/Wr/dDef/drDef/finrank_*`、`V6.Core.cutPrice`；未修改这些上游文件。

## 8. 复现清单（重放命令）

```powershell
Set-Location lean
$env:PATH = "<lean-bin>;$env:PATH"
lake env lean MathlibEnv/V6/Dual.lean
lake env lean MathlibEnv/V6/CutPrice.lean
lake env lean ..\plan_v6\runs\dual\checks.lean
```

- `plan_v6/runs/dual/checks.log`：全部 public 定理的 `#check` 输出 + 关键定理 `#print axioms`。
- 交付文件：
  - `mathlib_env/MathlibEnv/V6/Dual.lean`（P2 全部 Lean 内容，约 540 行）
  - `mathlib_env/MathlibEnv/V6/CutPrice.lean`（C5 已证部分）
  - `plan_v6/runs/dual/checks.lean`、`plan_v6/runs/dual/checks.log`
  - `plan_v6/runs/dual/draft/Dual_draft.lean`（编译通过的开发草稿，与交付文件同源）
