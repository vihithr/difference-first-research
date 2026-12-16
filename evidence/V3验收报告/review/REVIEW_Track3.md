# REVIEW_Track3 — 红队零信任复核：`V3/Track3_FDivergenceUnzip.lean`

> 复核人：红队审稿人 R3（独立复跑 + 数学攻击 + 退化/边界攻击 + 诚实度审查）
> 复核时间：2026-12-13 04:16–04:33 ｜ 复核对象：`lean/MathlibEnv\V3\Track3_FDivergenceUnzip.lean`（697 行 / 39 theorem / 7 def，0 error）
> 题面口径：`plan_v3/10_plan_v3_差异多维量化与跨学科结构探索.md` 第 36–39 行（试验场 3，V3.1–V3.3）
> 合约：`plan_v3/V3_AGENT_CONTRACT.md` §6 Track3（技术路线第 170–176 行）、§5 口径铁律
> 声明：本次复核**没有修改任何 `.lean` 源文件**；只新建了探针 `scratch/review3_probe.lean`、`scratch/review3_probe2.lean`、私有验收脚本 `scratch/verify_v3_review3.py`、数值攻击脚本 `scratch/review3_num_attack.py` 与本报告。

---

## 一、结论

**PASS-with-concerns**（0 致命 / 0 重要 / 6 条建议级问题，其中 5 条是文档口径，1 条是签名卫生）

- **V3.1 ①非负 / ②联合凸 / ③DPI**：三条全部忠实于题面口径，机检通过；**没有弱化、没有空真取巧、没有公理污染**。
- **V3.2** 四凸性 + 四归一化 + 8 条「非负 + DPI」实例化，与题面"四大标尺一键实例化"逐字对应，8 条实例化全部为真调用（非重证、非特例化）。
- **V3.3** KL 精确可加、χ² 超可加恒等式与严格超可加数值例、TV 严格次可加反例，**方向与数值全部独立复算正确**（`9/16 = D₁+D₂+D₁D₂`、`5/16 < 2·(1/4)`）。
- **三条已知风险提示逐一核实，均未成立为缺陷**：
  1. 本模块**只声称 DPI 不等式**，全文无任何「等号 ⇔ 充分统计量」刻画（题面也只要求不等式）——**躲避了 TV 反例打假**；
  2. `v3_1_joint_convex` 的"逐坐标 Jensen 后求和"**核查无 gap**：权重和 `a+b=1`、混合点 `a•x+b•y = P̄/Q̄`、乘 `Q̄>0`、`Q̄·a = tQ₁` 四步全部由显式 `field_simp/linarith` 给出（[L197-L228](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L197-L228)），不靠 `simp` 巧合；
  3. `Q i = 0` / `Real.log 0 = 0` 温床**全部被 `0 < Q i` 前提拦住**；`log 0 = 0` 只用在**可证方向**（`p₁=0` 时两边同为 0）。
- **诚实度**：作者自承"V3.1② 中 `hf1` 未用"经复现为真；**另有更重一档的未用假设**：`v3_1_joint_convex` 的 `hQ₁ hQ₂`（两个 `IsPMF Q`）也未被使用（[L176:22/56](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L176) 原样 warning），`v3_1_dpi` 的 `hQ` 同样未用（[L243:20](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L243)）。经手推：**这是"陈述比可证事实弱"，不是掩盖缺口**（联合凸性与 DPI 在点态只需 `Q̄>0`，不需要 `∑Q=1`），无数学风险。
- 无 `sorry/admit/axiom/native_decide/unsafe`，无 `#check/#eval/example` 垃圾；39 条定理公理足迹 = `[propext, Classical.choice, Quot.sound]`。

**规模**：39 theorem = **25 条题号/标题级定理**（V3.1: 3；V3.2: 4 凸性 + 4 `f·_one` + 8 实例化 = 16；V3.3: 2 读数恒等式 + 可加/超可加/次可加 + 3 数值例 = 6）+ **14 条辅助引理**；7 def（`fDiv`、`fKL`、`fTV`、`fChi`、`fHel`、`tP`、`tQ`）。

---

## 二、独立复跑证据（关键输出行）

### 2.1 `lake build`（cwd = `lean`，lean 4.36.0）

```
⚠ [18252/18253] Replayed MathlibEnv.V3.Track3_FDivergenceUnzip
warning: MathlibEnv\V3\Track3_FDivergenceUnzip.lean: imports `Mathlib` ... consider adding `module`
warning: MathlibEnv/V3/Track3_FDivergenceUnzip.lean:176:22: Variable name `hQ₁` is not explicitly referenced.
warning: MathlibEnv/V3/Track3_FDivergenceUnzip.lean:176:56: Variable name `hQ₂` is not explicitly referenced.
warning: MathlibEnv/V3/Track3_FDivergenceUnzip.lean:179:37: Variable name `hf1` is not explicitly referenced.
warning: MathlibEnv/V3/Track3_FDivergenceUnzip.lean:243:20: Variable name `hQ` is not explicitly referenced.
warning: MathlibEnv/V3/Track3_FDivergenceUnzip.lean:244:37: Variable name `hf1` is not explicitly referenced.
Build completed successfully (18253 jobs).
```

0 error。全文件 warning 仅 7 行（5 行未用变量 + 2 行 module-system 提示），无 linter 风格告警。

### 2.2 私有验收脚本（`scratch/verify_v3_review3.py`，仅替换临时探针名，逻辑与原脚本一致）

```
=== Building MathlibEnv.V3.Track3_FDivergenceUnzip via lake build ===
[OK] Built MathlibEnv.V3.Track3_FDivergenceUnzip (697 lines, 39 public theorems, 0 forbidden words)
[PASS] All 39 theorems in MathlibEnv.V3.Track3_FDivergenceUnzip passed axiom audit cleanly (zero-axiom: 0)!
```

注意 `zero-axiom: 0` 表示 39 条**全部**依赖公理（这是 ℝ 上 Mathlib 的正常形态），关键是依赖集合 ⊆ 白名单。

### 2.3 公理足迹抽样（`scratch/review3_probe.lean`，9 条标题定理逐条 `#print axioms`）

```
v3_1_nonneg               : [propext, Classical.choice, Quot.sound]
v3_1_joint_convex         : [propext, Classical.choice, Quot.sound]
v3_1_dpi                  : [propext, Classical.choice, Quot.sound]
convexOn_fTV              : [propext, Classical.choice, Quot.sound]
convexOn_fHel             : [propext, Classical.choice, Quot.sound]
v3_3_kl_additive          : [propext, Classical.choice, Quot.sound]
v3_3_chi_superadditive    : [propext, Classical.choice, Quot.sound]
v3_3_tv_strict_subadditive: [propext, Classical.choice, Quot.sound]
v3_2_hel_dpi              : [propext, Classical.choice, Quot.sound]
```

无 `sorryAx`、无 `Lean.ofReduceBool`、无自定义 axiom。

### 2.4 独立数值反证攻击（`scratch/review3_num_attack.py`，8 个生成元 × 随机 P/Q/g/t，约 1.7 万组）

```
chi: D1 = 0.25  D12 = 0.5625  superadd formula = 0.5625
tv : D1 = 0.25  D12 = 0.3125  2*D1 = 0.5  strictly sub: True
kl : additivity residual = 5.55e-17
OK chi_D1=1/4 / chi_D12=9/16 / chi_formula / chi_strict_super
OK tv_D1=1/4 / tv_D12=5/16 / tv_strict_sub_dir / kl_additive
Q-zero Lean-encoding fDiv = -1.0  (negative => 0<Q premise essential)
total anomalies: 0
```

攻击覆盖：非负性（4 个真实 f + `abs+aff`、`hinge`、`max(3(t-1),t-1)`、`quad-minus-lin`、`const 0`，d=1..5）、联合凸性（随机 t）、DPI（随机 `g : Fin d → Fin k`，含 2-纤维/3-纤维）、四生成元割线凸性检验（各 4000 点）。**零反例**。

### 2.5 Lean 边界探针（`scratch/review3_probe.lean` + `review3_probe2.lean`，全部编译通过）

| 探针 | 结果 |
|---|---|
| `ι = PUnit` 单点：`fDiv (1)(1) fKL = 0`、`fDiv (1)(1) fHel = 0` | ✅ 编译通过（退化到 `f(1)=0`，非空真） |
| `Q = (0,1)`, `P = (1,0)`, `f = (t−1)²+2(t−1)`：`fDiv = -1` | ✅ 编译通过（**前提 `0<Q` 无法去除**，见 §5-B） |
| `D_fChi(tQ ‖ tP) = 7/48`（手算 `1/12+1/16`） | ✅ 编译通过 |
| 混合对 `P̄ = Q̄ = (5/8,3/8)` ⇒ `LHS = 0` | ✅ 编译通过 |
| `v3_1_joint_convex` 在 `t = 1/2`、`(P₁,Q₁)=(tP,tQ)`、`(P₂,Q₂)=(tQ,tP)` 的真实实例（`0 ≤ 19/96`，严格） | ✅ 编译通过 |
| `v3_1_joint_convex` 在 `t = 0` 端点（结论退化为恒等） | ✅ 编译通过 |

---

## 三、逐条核对表

记号：✅＝形式陈述忠实于题面且数学为真且机检通过；⚠＝有口径/文档瑕疵，无数学影响。

### V3.1 三条共有定理

| 编号 | 形式陈述（[源码行](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean)） | 判定 | 核对要点 |
|---|---|---|---|
| V3.1① `v3_1_nonneg` | [`0 ≤ fDiv P Q f`](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L135-L158)，前提 `IsPMF P, IsPMF Q, ∀i 0<Q i, ConvexOn ℝ (Ici 0) f, f 1 = 0` | ✅ | 见 §4-A：`∑ Q i • (P i/Q i) = 1` 是**逐项** `mul_div_cancel₀` 证出（[L146-150](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L146-L150)），非 `simp` 碰巧；`P i/Q i ∈ Ici 0` 由 `hP.nonneg` + `0<Q i` 给出；`∑Q=1` 由 `hQ.sum_eq_one` 传入。 |
| V3.1② `v3_1_joint_convex` | [`fDiv P̄ Q̄ f ≤ t·fDiv P₁Q₁f + (1−t)·fDiv P₂Q₂f`](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L174-L236) | ✅ | 见 §4-B。`v3_1_mix_isPMF`（[L164-171](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L164-L171)）确实证了 `P̄,Q̄` 是 PMF 且 `Q̄ i > 0`；`a+b=1`、`1−a=b` 等价式由 `Q̄ = tQ₁+(1−t)Q₂` 显式 `field_simp+linarith` 得到；**边界 `Q̄ i = 0` 被 `mix_pos` 排除**；`t=0/1` 端点已实测。 |
| V3.1③ `v3_1_dpi` | [`fDiv (g_*P) (g_*Q) f ≤ fDiv P Q f`](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L241-L309) | ✅ | 见 §4-C。逐纤维 `convexOn_sum_weighted_le`（[L101-130](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L101-L130)）是 `map_sum_le` 的"乘权重和"版，正确；`Qg b = 0` 分支用 `single_le_sum` 反证纤维为空后退化为 `0 ≤ 0`；纤维不交拆分用 `sum_filter + sum_comm + sum_ite_eq`（[L292-305](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L292-L305)），无重复计数。 |

### V3.2 四标尺（四凸性 + 四归一化 + 八实例化）

| 条目 | 判定 | 核对要点 |
|---|---|---|
| `convexOn_fKL`（[L327-343](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L327-L343)） | ✅ | `Real.convexOn_mul_log − id(凹) + 1`，`ConcaveOn.sub` 用法正确，定义展开 `t·ln t−t+1 = fKL t` 经 `ring`。 |
| `convexOn_fTV`（[L347-366](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L347-L366)） | ✅ | `convexOn_univ_norm` 在 `Set.univ` 上凸 → `translate_right (-1)` 得 `fun z ↦ ‖(-1)+z‖` → `congr` 到 `|t−1|` → 乘 `1/2` → `subset` 到 `Ici 0`。`t ≥ 0` 从未被用于代数除法，**无 `t=0` 陷阱**。 |
| `convexOn_fChi`（[L369-379](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L369-L379)） | ✅ | `Even.convexOn_pow 2` + 平移 + subset，正确。 |
| `convexOn_fHel`（[L383-409](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L383-L409)） | ✅ | 先改写 `fHel t = t − 2√t + 1`（`nlinarith [Real.mul_self_sqrt ht0]`），再 `strictConcaveOn_sqrt.neg` → 凸 → 乘 2 → 加 id → 加 const。**全程无 `field_simp`、无除 `√t`**，`t=0` 处合法（`√0=0`）；这正是题面风险提示②所指陷阱，**未踩**。 |
| `fKL_one/fTV_one/fChi_one/fHel_one`（[L314-323](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L314-L323)） | ✅ | 均 `simp`，`fTV_one` 用 `|1−1|/2`、`fHel_one` 用 `(√1−1)²`，真。 |
| 8 条实例化 `v3_2_{kl,tv,chi,hel}_{nonneg,dpi}`（[L412-461](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L412-L461)） | ✅ | 每条都是 `v3_1_* ... convexOn_fX fX_one` 的**一行调用**，无重证、无特例化、无额外假设；题面"非负性、凸性与 DPI"全覆盖（凸性以 `convexOn_fX` 独立导出）。 |

### V3.3 可加性公理消融

| 编号 | 判定 | 核对要点 |
|---|---|---|
| V3.3① `v3_3_kl_additive`（[L509-547](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L509-L547)） | ✅ | 先证读数 `fDiv_fKL_eq = ∑ P·ln(P/Q)`（[L467-488](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L467-L488)，`∑P=∑Q=1` 消去 `−P+Q`）；点睛引理 `log_mul_div_split`（[L492-505](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L492-L505)）**先 `by_cases p₁=0`、再 `by_cases p₂=0`**，`simp` 靠 `Real.log_zero` 使两边同为 0（§4-E 手验），非零支才 `Real.log_div/log_mul`。双层和 → `∑ᵢ∑ⱼ` 拆分后乘 `∑P₂=1`、`∑P₁=1`，**数值残差 5.6e-17**。 |
| V3.3② `v3_3_chi_superadditive`（[L587-610](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L587-L610)）+ 恒等式 `fDiv_fChi_eq`（[L553-568](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L553-L568)）/`chi_sq_identity`（[L572-585](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L572-L585)） | ✅ | `∑(P−Q)²/Q = ∑P²/Q − 2∑P + ∑Q = ∑P²/Q − 1` 正确（`field_simp` 后 `ring`，除零由 `0<Q i` 排除）；乘积分解 `∑(P₁P₂)²/(Q₁Q₂) = (∑P₁²/Q₁)(∑P₂²/Q₂)` 正确 ⇒ `D₁₂ = (1+D₁)(1+D₂)−1 = D₁+D₂+D₁D₂`。 |
| 数值例 `v3_3_chi_example / _strict_superadditivity`（[L646-666](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L646-L666)） | ✅ | 手算 `D₁ = (1/4)²/(1/2)·2 = 1/4`；`D₁₂ = D₁+D₂+D₁D₂ = 1/4+1/4+1/16 = 9/16`；`9/16 > 1/2` **严格超可加**。机检 `norm_num` + 我的 Python 独立复算一致。 |
| V3.3③ `v3_3_tv_strict_subadditive`（[L687-693](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L687-L693)）+ `v3_3_tv_example`（[L672-683](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L672-L683)） | ✅ | `TV(P‖Q) = ½·∑|P−Q| = ½(¼+¼) = 1/4`；`TV(P⊗P‖Q⊗Q) = ½(5/16+1/16+1/16+3/16) = 5/16`；`5/16 < 2·(1/4) = 1/2` ⇒ **严格次可加方向正确**（`D(⊗) < 2D`，不是 `>`）。题面风险提示③的"方向易写反"**未发生**（源码 [L690-L692](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L690-L692) 是 `<`，转写后 `norm_num` 判 `5/16 < 1/2`）。 |

### 辅助引理（14 条）

`isPMF_mix`、`mix_pos`、`isPMF_prod`、`convexOn_sum_weighted_le`、`v3_1_mix_isPMF`、`fDiv_fKL_eq`、`log_mul_div_split`、`fDiv_fChi_eq`、`chi_sq_identity`、`tP_zero/tP_one/tQ_apply`、`tP_isPMF/tQ_isPMF` —— 逐条读证，全部正确且被标题定理真实使用（无死引理）。

---

## 四、数学攻击详记（含手算与机检）

### A. V3.1① 非负性：点是否真的化简成 `1`

`map_sum_le` 的点是 `∑ i, Q i • (P i / Q i)`。作者没有用 `simp`，而是：

```lean
have harg : ∑ i, Q i * (P i / Q i) = 1 := by
  rw [← hP.sum_eq_one]
  apply Finset.sum_congr rfl; intro i _
  exact mul_div_cancel₀ _ (ne_of_gt (hQpos i))
```

即**逐项** `Q i * (P i / Q i) = P i`（前提 `Q i ≠ 0`），再 `∑P = 1`。这排除了"`simp` 碰巧把 `∑ Q(P/Q)` 化成 1"的担心 ✅。
`P i / Q i ∈ Set.Ici 0`：`div_nonneg (hP.nonneg i) (le_of_lt (hQpos i))` ✅；`∑Q=1`：`hQ.sum_eq_one` ✅；结论 `f 1 = 0 ≤ ∑ Q f(P/Q)`，最后 `rw [hf1]` ✅。
**退化攻击**：`f ≡ 0` 满足 `ConvexOn` 且 `f 1 = 0`，此时定理退化为 `0 ≤ 0`。但定理对 `f` 是**全称量化**（参数 `f` 为任意凸函数），`f≡0` 只是其中一个实例，**不构成特例化**；对 `f(t)=(t−1)²`、`P≠Q` 有 `fDiv = ∑ (P−Q)²/Q > 0`，我的数值攻击（`quad` 生成元）亦确认严格正。攻击未破 ✅。

### B. V3.1② 联合凸性：最重的一条，逐坐标 Jensen 后求和的每一步核对

设 `a = t Q₁/Q̄`、`b = (1−t) Q₂/Q̄`（`Q̄ = t Q₁ + (1−t)Q₂`）：

1. `a + b = (tQ₁ + (1−t)Q₂)/Q̄ = Q̄/Q̄ = 1`：`field_simp`（用 `Q̄ i ≠ 0`）后 `linarith [Q̄ 定义式]` ✅（[L197-L201](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L197-L201)）。
2. `a,b ≥ 0`：`t ≥ 0`、`1−t ≥ 0`（由 `t ≤ 1`）、`Qⱼ i > 0`、`Q̄ i > 0` ✅。
3. `a • x + b • y = P̄/Q̄`，其中 `x = P₁/Q₁, y = P₂/Q₂`：左 = `(tQ₁·P₁/Q₁ + (1−t)Q₂·P₂/Q₂)/Q̄ = (tP₁ + (1−t)P₂)/Q̄ = P̄/Q̄`，`field_simp` + `ring` 显式给出（[L209-L214](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L209-L214)）✅。
4. 用 `hf.2`（ConvexOn 的两点加权形式，参数顺序 `x∈s, y∈s, 0≤a, 0≤b, a+b=1` 与 Mathlib 签名一致），乘 `Q̄ i > 0`，并用 `Q̄·a = tQ₁`、`Q̄·b = (1−t)Q₂`（`field_simp`，[L218-L223](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L218-L223)）把 `Q̄(a f(x)+b f(y))` 化成 `t(Q₁f(x)) + (1−t)(Q₂f(y))`，再 `sum_le_sum` + 分配律 ✅。
5. **边界 `Q̄ i = 0`**：`mix_pos` 证 `0 < t Q₁ + (1−t) Q₂`（`t=0` 时退化为 `Q₂>0`，`t>0` 时正项 + 非负项）✅ 被排除。
6. **`t = 0/1` 端点**：`a=0,b=1`（或反之），Jensen 退化为 `f(y) ≤ f(y)`，结论退化为等式——机检探针已在 `t=0` 与 `t=1/2` 真实实例化，均通过。
7. **手算校验（d=2, t=1/2, χ²）**：取 `(P₁,Q₁)=(tP,tQ)`、`(P₂,Q₂)=(tQ,tP)`。`D(tP‖tQ)=1/4`，`D(tQ‖tP)=7/48`（手算 `(1/4)²/(3/4)+(1/4)²/(1/4)=1/12+1/16=7/48`，**已机检**）；混合对 `P̄=Q̄=(5/8,3/8)` ⇒ 左 = 0；右 = `½(1/4+7/48)=19/96`。**`0 < 19/96` 严格成立，不等式方向正确，定理非退化** ✅。

**攻击结论**：本条的"逐坐标 Jensen 后求和"**不存在 gap**；唯一可说的是 `hQ₁ hQ₂` 未被使用（见 §5-⑤），属陈述偏弱。

### C. V3.1③ DPI：`Qg b = 0` 与纤维不交拆分

- **`Qg b = 0` 分支**：先用 `single_le_sum` 反证：若纤维非空（`g i = b`），则 `Q i ≤ Qg b = 0`，与 `0 < Q i` 矛盾 ⇒ 纤维 `= ∅`；于是 `Q̄f(P/Q) = 0·f(...) = 0`，右侧空和 = 0，结论 `0 ≤ 0` ✅。**这里 `0 < Q` 是本质前提**（不是装饰）。
- **主分支**：`hsumW : ∑_{fib} Q = Qg b`（`sum_filter` 后 `rfl`，因 `pushforward` 就是 `∑ if g x = b`）、`hnum : ∑_{fib} Q(P/Q) = Pg b`（逐项 `mul_div_cancel₀`）✅；`0 < Qg b` 使加权 Jensen 的权重和为正 ✅。
- **纤维划分**：`∑_b ∑_{i∈fib b} = ∑_i` 通过 `∑_b ∑_i (if g i=b then ... else 0)` + `sum_comm` + `sum_ite_eq` 得到，**这是正确的不交拆分**（每个 `i` 恰贡献给 `b = g i` 一个纤维，无重复、无遗漏）✅。
- **退化攻击**：`g` 常值 ⇒ 单纤维，`D(g_*P‖g_*Q) = fDiv (1)(1) f = f(1) = 0 ≤ D`（**已机检 `fDiv (1)(1) fKL = 0`, `fHel` 同**）；`g` 单射 ⇒ 前推只是重排，`D` 不变，取等（数学显然，形式未单列，属可选增强）。
- DPI 方向 `fDiv (g_*P)(g_*Q) ≤ fDiv P Q` 与信息论一致（粗粒化不增信息）✅。

### D. V3.2 四凸性：`t=0` 与 `√t` 的非法代数逐条排查

- `fHel`：关键等式 `fHel t = t − 2√t + 1` 需要 `(√t)² = t`，用 `Real.mul_self_sqrt ht0`（`ht0 : 0 ≤ t` 来自 `ht : t ∈ Ici 0`），**`nlinarith` 而不是 `field_simp`**，全程没有除以 `√t`、没有除以 `t` ⇒ `t=0` 处合法 ✅。`√` 的严格凹性来自 `Real.strictConcaveOn_sqrt.neg`（`StrictConcaveOn → ConvexOn` 再 `.convexOn`）✅。
- `fTV`：`|t−1|` 是 `|·|` 的平移，`convexOn_univ_norm` 给 `Set.univ` 上凸，`translate_right (-1)` 后 `congr` 用 `ring_nf` 把 `‖(-1)+z‖` 化成 `|z−1|`；最后 `.subset` 降到 `Ici 0`（`Set.univ` 上的凸性弱化为子集上的凸性，方向正确：`subset` 需要 `s' ⊆ s`，这里 `Ici 0 ⊆ univ` ✅）。
- `fKL`：`convexOn_mul_log` 的 `id` 项作为 `ConcaveOn`，`h1.sub h2` 得 `t·ln t − t`，`add_const 1`，`ring` 展开到 `fKL` ✅。
- `fChi`：`Even.convexOn_pow ⟨1, _⟩`（n=2 偶）✅。
- 四个 `f·_one` 全 `simp` 真 ✅。**无数值漂移、无 `norm_num` 蒙混**：四凸性都是结构组合（凸 + 凸 / 凹取负 / 仿射），不是逐点枚举。

### E. V3.3：`log 0 = 0` 与数值例

- **`p=0` 拆分**：`log_mul_div_split` 在 `p₁=0` 时：左 `0·p₂·ln(0/(q₁q₂)) = 0`（`ln 0 = 0`），右 `p₂·(0·ln(0/q₁)) + 0·(...) = 0` ⇒ **两边同为 0** ✅；`p₂=0` 对称 ✅。**不存在"`log 0` 被当成 `−∞` 的假证"**——这只在双方同为零时才被使用。
- **χ² 恒等式**：`∑(P−Q)²/Q = ∑P²/Q − 2∑P + ∑Q = ∑P²/Q − 1`，除零由 `0<Q i` 排除 ✅。
- **数值例手算**：`D=1/4`、`D₁₂=9/16`、`D₁+D₂+D₁D₂=1/4+1/4+1/16=9/16` ✅；TV `5/16 < 1/2` ✅；Python 独立复算 8/8 项 OK。
- **方向检查**：TV 严格次可加写作 `D(⊗) < 2D`（`5/16 < 1/2`），**未写反** ✅；χ² 严格超可加写作 `D₁₂ > D₁+D₂`（`9/16 > 1/2`），**未写反** ✅。

### F. 反例/边界总表

| 边界 | 结论 | 证据 |
|---|---|---|
| `ι` 单点（`PUnit`） | `fDiv (1)(1) f = f(1) = 0`，非负/DPI 均退化为等式，真 | 机检探针 ✅ |
| `Q` 有零 | 结论**会假**：`Q=(0,1), P=(1,0), f=(t−1)²+2(t−1)`（凸、`f(1)=0`）⇒ Lean 中 `P₀/Q₀ = 1/0 = 0`，`fDiv = 0·f(0) + 1·f(0) = −1 < 0` | **机检通过**（`review3_probe2.lean`）⇒ 题面 `∀ i, 0 < Q i` 前提**必要**，不可删 |
| `d = 1` | 数值攻击覆盖 d=1（两分布均为单点必相同 ⇒ `fDiv = f(1) = 0`） | 数值攻击 ✅ |
| `t = 0/1` | 联合凸性端点退化为等式，机检真实实例通过 | 探针 ✅ |
| `f ≡ 0` | 定理全称实例，退化为 `0 ≤ 0`，合法非特例化 | 分析 + 数值攻击 ✅ |
| `g` 常值 / `g` 单射 | 分别退化为 `f(1)=0 ≤ D`（机检）/ 取等（分析） | 探针 + 分析 ✅ |

---

## 五、问题清单

### 致命（Fatal）
**无。**

### 重要（Important）
**无。**

### 建议（Suggestions，6 条，均不影响数学正确性）

① **文件头定理表引用了不存在的定理名**（[L27](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L27)）：表中写 `v3_3_chi_superadditive_example`，实际名字是 `v3_3_chi_example` + `v3_3_chi_strict_superadditivity`。**修法**：改表；或加 `alias`。
② **`fHel` 与 Hellinger 距离的归一化口径不一致**（[L30](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L30) 称"`fHel` 即平方 Hellinger 距离"）：`fDiv_fHel = ∑(√P−√Q)²`，而标准平方 Hellinger 为 `H² = ½∑(√P−√Q)²`；同文件的 `fTV = ½|t−1|` **带了** `½`。即 `fDiv_fHel = 2H²`。**修法**：docstring 明写"未归一化口径（= 2·标准 H²）"，或把 `fHel` 定义改成 `½(√t−1)²`（会牵动 V3.2 八条，不建议动）。
③ **"严格可加"一词过载**（[L13](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L13)）：KL 的定理是**精确等式**，而 χ²/TV 的"严格超/次可加"是**严格不等式**。建议 KL 处改为"精确可加（等号）"。与题面第 39 行"严格可加"一致，属题面固有措辞，可保留但加注。
④ **KL 用自然对数 `Real.log`，与合约 §5 铁律 2（熵一律 bit）冲突**：题面第 38 行明写 `t\ln t`，故**本模块忠于题面**；但 [L30-L31](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L30-L31) 的桥"与 `Common.klDiv` 同量纲，差常数 `ln 2`"**只是注释、未形式化**。关系应为 `fDiv P Q fKL = Real.log 2 * klDiv P Q`（`klDiv` 用 `logb 2`）。**修法（可选）**：加一条 3 行桥定理固化，避免下游按 bit 读数时出错。
⑤ **签名卫生：4 处未用假设**（`hQ₁ hQ₂`@[L176](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L176)、`hQ`@[L243](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L243)、`hf1`@[L179](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L179)/[L244](../../../lean/MathlibEnv/V3/Track3_FDivergenceUnzip.lean#L244)）。经手推这是**数学上应然**（联合凸性/DPI 的点态论证只需 `Q>0`，不需 `∑Q=1`；不等式方向也不需 `f 1 = 0`），属"陈述比可证事实弱"，**不是**掩盖缺口；作者仅自承了 `hf1`，未提 `hQ₁/hQ₂/hQ`。**修法**：改名 `_hQ₁` 等以清 warning，或在报告里补一句完整自承（推荐后者，更诚实）。
⑥ **零 linter 化**：5 条未用变量 warning + 2 条 module-system 提示，建议清理到零 warning（不影响正确性）。

**问题计数**：0 致命 + 0 重要 + 6 建议。

---

## 六、攻击未破点（尝试过但未能击穿）

1. **"逐坐标 Jensen 后求和"藏 gap**（题面最重风险）：四步代数（`a+b=1`、混合点、乘 `Q̄>0`、`Q̄a=tQ₁`）全部显式可核；`t=0/1`、`d=2` 手算、`t=1/2` 严格实例机检——**未破**。
2. **`Q i = 0` / `log 0 = 0` 假证**：所有定理均带 `0 < Q i`；`log 0=0` 只在 `p=0` 且两边同为零处使用；`Qg b = 0` 分支退化为 `0≤0` 且该分支本身被 `0<Q` 反证为空——**未破**。
3. **DPI 方向或纤维重复计数**：`sum_comm + sum_ite_eq` 的不交拆分正确；常值 `g`、单射 `g` 两端退化均对——**未破**。
4. **`fHel` 在 `t=0` 的非法代数**：走 `t−2√t+1` 的 `nlinarith` 路线，无除法——**未破**。
5. **V3.3 数值例写反/算错**：`9/16 > 1/2`、`5/16 < 1/2`、`D(tQ‖tP)=7/48` 全部手算 + 机检 + Python 三重一致——**未破**。
6. **空真/特例化**：`f ≡ 0`、单点 `ι`、`d=1` 均只作为全称实例退化，定理未被特例化——**未破**。
7. **公理污染 / 禁用词 / 垃圾指令**：39 条公理足迹仅 `propext, Classical.choice, Quot.sound`；0 forbidden words；无 `#check/example` 残留——**未破**。

---

## 七、给 Lead 的建议

1. **可作 V3.1/V3.2/V3.3 的封版候选**：数学内核干净，无需返工；建议只做 §5-①②③⑤ 的文档/签名修补（10 分钟内）。
2. **不要**给本模块补"DPI 等号 ⇔ 充分统计量"（该命题在一般凸 `f` 下**假**，TV 是反例）；若下游 Track8 需要充分统计量刻画，应继续用 `mutualInfo/condEntropy` 路线，而非 f-散度等号。
3. 若下游要按 bit 读 KL，请让作者补 §5-④ 的桥定理 `fDiv P Q fKL = Real.log 2 * klDiv P Q`（一条 `rw [fDiv_fKL_eq, ...]` 即可），否则小数常数 `ln2` 会悄悄传播。
4. 可选增强（不阻塞）：`g` 单射时 DPI 取等 `v3_1_dpi_eq_of_injective`；`fDiv_fHel_eq : fDiv P Q fHel = ∑ (√P−√Q)²` 读数定理。
