# compare 包 RESULT ＝ B1–B3 / W3（V6）

> 负责人：`compare`（子代理）；工作根 `<build-workspace>`；日期 2026-12-13。
> 本文件按 DISPATCH_V6 §4 写：逐条状态、**原始量词**、定理全名 + 完整类型、穷举范围、
> 重放命令、未完成项与阻塞。所有数字可由下面命令重放。

## 0. 逐条状态总表

| 题 | 状态 | 载体 | 一句话结论 |
|---|---|---|---|
| **B1** | **已证（Lean，退出码 0）** | `mathlib_env/MathlibEnv/V6/Influence.lean` | 任一决定型证书在每点必含该点全部敏感坐标；故 `E[C(f,X)] ≥ I(f)`（`X` 均匀），有限和形式与 `ℚ` 归一化形式都已证；另给「敏感集本身不必是证书」的最小见证（AND₂），故 `E[C] > I` 可严格。 |
| **B2** | **有限（n=4 全部 65,536 个；n=5 全部阈值函数 94,572 个）** | `runs/compare/sub_b2b3/`、`runs/compare/draft/` | n=4 全域 `max H(f̂²)/I(f) = 3.402475551198587`（取到者：单点指示函数/NOR₄ 及其补，即 AND/OR 型尖峰，共 32 个），复现题书 3.40；n=5 全部阈值函数 `max = 3.623740399702`（取到者 NOR₅/AND₅ 型，共 64 个），复现 3.62。**不宣称**推翻/证明 FEI 猜想。 |
| **B3** | **有限（n=4 全部 + n=5 全部阈值函数）+ 文献档位** | 同上 + `sub_lit/LIT.md` | 证书版 `max H(f̂²)/E[C] = 1.981691524094`（n=4，取到者：3 点指示函数，192 个）；n=5 全部 LTF 上 `2.033725635882`。比 FEI 版小，因为 `E[C] ≥ I`。文献：`E[C] ≥ I` 是**已知 folklore**（Kopparty Prop.3；ACK+20 写 `as ≤ aC`）；Shannon 熵的证书版**未见直接定理**（min-entropy 弱化版已知；FEI ⇒ B3）。 |
| **W3** | **有限/纸面（可精确算，无 Lean）** | `runs/compare/sub_w3/` | `E_f H(q(fX)|q(X))` 无初等闭式（对 `log` 非线性）；但 `E[N_ij]=a_ia_j/N`（乘积、精确）、`E[Σ(N_ij/N)²]` 有闭式，给三明治；等大格 `gap = log₂k − E H = (k−1)²/(2ln2(N−1)) + O(N⁻²)`（数值验证到 N=200/72）；`P(q(fX)=q(X))=Σa_i²/N²`（等大格 = 1/k，与 N 无关）。 |

**一句话最值得写进人话报告的**：B1 把「证书必含全部敏感坐标」变成 Lean 定理后，**平均证书成本 ≥ 总影响度**；
而 n=4 全部函数上实测 `max H(f̂²)/I = 3.402475551198587`（单点尖峰函数）、`max H(f̂²)/E[C] = 1.981691524094`（3 点指示函数），
说明「证书成本」这个更粗的尺子把谱熵/影响度比值压低了约 42%——与 `E[C] ≥ I` 的方向一致。

---

## 1. 环境与重放命令

环境：Lean 4.36.0 + Mathlib v4.36.0（`<lean-bin>`）；Python 3.12 + numpy 2.5。
**没有跑 `lake build`**；只做 `lake env lean` 单文件检查。

```powershell
# B1（Lean 单文件，在 lean 下）
$env:PATH = "<lean-bin>;$env:PATH"
Set-Location lean
lake env lean MathlibEnv/V6/Influence.lean          # 退出码 0（2026-12-13）
# #check / 公理输出（由临时验证块生成后删除）：plan_v6/runs/compare/lean_check.log

# B2/B3 数值（在 <build-workspace> 下）
$env:PYTHONUTF8 = "1"
python -B plan_v6\runs\compare\sub_b2b3\enum_b2_b3.py       # 子代理主脚本（n=4 全部 + n=5 全部阈值函数 94,572；--quick 为快速版）
python -B plan_v6\runs\compare\draft\independent_n4_check.py # 主代理独立核对（不同算法）

# W3（在 <build-workspace> 下）
python -B plan_v6\runs\compare\sub_w3\w3_partition_dynamics.py
```

---

## 2. B1：总影响度 ≥ 证书成本（Lean，已证）

### 2.1 原始量词（题书 §B1 的要求，一字不改）

> 定义布尔函数 `f : Cube n → Bool`（`Cube n = Fin n → Bool`）的总影响度
> `I(f) = (1/2^n) ∑_x |{ i : f(x) ≠ f(x ⊕ e_i) }|` 与敏感坐标集；
> 任一决定型证书在每个输入上必须含全部敏感坐标（逐点，精确）；
> 期望证书成本 ≥ `I(f)`（有限和形式）。

本文件的形式化版本（`MathlibEnv.V6` 命名空间）：

* `BoolFun n := MathlibEnv.V4.Cube n → Bool`；
* `flipAt x i := Function.update x i (!x i)`（即 `x ⊕ e_i`）；
* `sensSet f x := univ.filter (fun i => f (flipAt x i) ≠ f x)`；
* `totalInfluence f := (∑ x, ((sensSet f x).card : ℚ)) / (2 : ℚ) ^ n`；
* `avgCertCost f := (∑ x, ((MathlibEnv.certCost f x : ℕ) : ℚ)) / (2 : ℚ) ^ n`。

**注意约定**：`I(f)` 与 `E[C]` 都是 `ℚ` 上的**精确值**（不是实数近似）；`2^n` 用 `(2:ℚ)^n`，
`Fintype.card (Fin n → Bool) = 2^n` 的等式没有在任何证明里被"假定"，而是定义里就写 `2^n`。

### 2.2 public 定理清单（完整类型逐字来自 `#check`，见 `lean_check.log`）

| 定理 | 完整类型 |
|---|---|
| `flipAt_self` | `∀ {n} (x : Fin n → Bool) (i : Fin n), flipAt x i i = !x i` |
| `flipAt_ne` | `∀ {n} (x) {i j : Fin n}, j ≠ i → flipAt x i j = x j` |
| `flipAt_involutive` | `∀ {n} (x) (i), flipAt (flipAt x i) i = x` |
| `sensSet_iff` | `∀ {n} (f) (x) (i : Fin n), i ∈ sensSet f x ↔ f (flipAt x i) ≠ f x` |
| `card_cube` | `∀ (n : ℕ), Fintype.card (Fin n → Bool) = 2 ^ n`（钉住：定义里的 `2^n` 就是输入个数） |
| **`b1_cert_contains_sensitive`** | `∀ {n} (f : BoolFun n) (x : Fin n → Bool) (S : Finset (Fin n)), MathlibEnv.Certifies f x S → sensSet f x ⊆ S` |
| **`b1_sens_card_le_certCost`** | `∀ {n} (f) (x), (sensSet f x).card ≤ MathlibEnv.certCost f x` |
| **`b1_expected_cert_ge_influence`** | `∀ {n} (f : BoolFun n), ∑ x, ((sensSet f x).card : ℚ) ≤ ∑ x, ((MathlibEnv.certCost f x : ℕ) : ℚ)` |
| **`b1_influence_le_avgCertCost`** | `∀ {n} (f), totalInfluence f ≤ avgCertCost f` |
| `certCost_pos_of_not_const` | `∀ {n} (f) (x), (∃ y z, f y ≠ f z) → 0 < MathlibEnv.certCost f x` |
| `andFun_sensSet_zero` | `sensSet andFun (fun _ => false) = ∅` |
| `andFun_not_const` | `∃ y z, andFun y ≠ andFun z` |
| **`b1_sens_not_cert`** | `∃ (f : BoolFun 2) (x : Fin 2 → Bool), ¬ MathlibEnv.Certifies f x (sensSet f x)` |
| **`b1_sens_card_lt_certCost_at_and`** | `(sensSet andFun (fun _ => false)).card < MathlibEnv.certCost andFun (fun _ => false)` |
| `b1_sens_card_lt_certCost_exists` | `∃ (f : BoolFun 2) (x), (sensSet f x).card < MathlibEnv.certCost f x` |
| **`b1_avg_strict_gap`** | `∃ f : BoolFun 2, totalInfluence f < avgCertCost f` |
| `b1_sens_total_eq_coord_sum` | `∀ {n} (f), ∑ x, (sensSet f x).card = ∑ i, (univ.filter (fun x => f (flipAt x i) ≠ f x)).card` |

编译：`lake env lean MathlibEnv/V6/Influence.lean` → **退出码 0**（无 warning 阻塞）。
公理检查（临时验证块，`#print axioms`，输出在 `lean_check.log`）：
`b1_cert_contains_sensitive`、`b1_expected_cert_ge_influence`、`b1_influence_le_avgCertCost`、
`b1_avg_strict_gap`、`b1_sens_not_cert`、`b1_sens_total_eq_coord_sum`、`card_cube`
—— 均只依赖 `[propext, Classical.choice, Quot.sound]`（无额外公理）。

### 2.3 证明要点（每条一句）

* `b1_cert_contains_sensitive`：若敏感坐标 `i ∉ S`，取 `y = x ⊕ e_i`；`y` 与 `x` 在 `S` 上一致
  （`flipAt_ne`），故 `f y = f x`（`Certifies` 定义），与 `f y ≠ f x`（`sensSet_iff`）矛盾。
  这是**逐点精确**的：不是"平均/概率"版本，对每个 `x` 和每个证书 `S` 都成立。
* `b1_sens_card_le_certCost`：由 `certCost_spec` 取一张达到最小规模的证书 `S`，`card_le_card`。
* `b1_expected_cert_ge_influence`：逐点 `≤` 求和（`Finset.sum_le_sum`，`exact_mod_cast`）。
* `b1_influence_le_avgCertCost`：同一条不等式两边同除 `(2:ℚ)^n > 0`（`div_le_div_iff₀`）。
* `b1_avg_strict_gap`：AND₂ 的 `x = 00` 点敏感集为空但 `certCost = 1`（非常数），逐点一处严格 +
  `Finset.sum_lt_sum` ⇒ 求和严格，再除 `2^n`。
* `b1_sens_total_eq_coord_sum`：`card_filter` 展开成 `if … then 1 else 0` 的双重和，交换求和次序。

### 2.4 与 V1 证书成本语言的对照（**不要**把这条说成 V1 已有结论）

本文件**不重新定义**证书：谓词和成本直接复用 V1 的 `MathlibEnv.Common`：

| V1（`MathlibEnv.Common`，`Track1a_CertChain` 使用） | 本文件 |
|---|---|
| `MathlibEnv.Certifies g x S : Prop := ∀ y, (∀ i ∈ S, y i = x i) → g y = g x` | 同一谓词，`g : (Fin n → Bool) → γ` 直接取 `γ = Bool` |
| `MathlibEnv.certCost g x : ℕ` = 点态最小证书规模 | 同一函数 |
| `E_P[certCost(g,X)] = MathlibEnv.expect P (fun x => (certCost g x : ℝ))` | `avgCertCost f`（`P` = 均匀，`ℚ` 值） |
| **V1 已有**：`MathlibEnv.Track1a.Chain.entropy_pushforward_le_certCost : IsPMF P → entropy (pushforward P g) ≤ expect P (fun x => (certCost g x : ℝ))`，即 **标签熵** `H_P(g(X)) ≤ E_P[certCost]` | 本文件新证：**总影响度** `I(f) ≤ E[certCost]`。两者都从下方控制同一个 `E[C]`，但被控对象不同（标签熵 vs 敏感度平均）。 |

**结论**：V1 的 T1.2 链是 `H(g(X)) ≤ E[C] ≤ E[|Q_T|] ≤ E[pathLen] ≤ depth`；
B1 在同一条 `E[C]` 上补了**另一个**下界 `I(f) ≤ E[C]`。V1 **没有**证明过 `I(f) ≤ E[C]`，
本文件也不声称它是 V1 的推论（它需要「证书含全部敏感坐标」这个逐点事实，本文件给了 Lean 证明）。
（附注：`Track1a_CertChain` 未被 `V6.Core` import、其 olean 未预构建、且本轮禁止 `lake build`，
故未在 Lean 里重复实例化 V1 的熵不等式，只在文字上对照；不改 V1 文件。）

### 2.5 B1 的数值自检与"界不紧"的最小见证

* AND₂（`fun x => x 0 && x 1`）：`I = 1`、`E[C] = 5/4`（`certCost` 在 `00,01,10,11` 为 `1,1,1,2`）。
  Lean 侧 `b1_avg_strict_gap` 证明存在严格间隙；数值侧独立复算：
  `plan_v6/runs/compare/draft/independent_n4_check.py` 的 `analyze` 对 `f = AND₂` 给 `I=1.0, EC=1.25, costs=[1,1,1,2]`（与 Lean 定义一致）。
* **敏感坐标集本身不必是证书**（`b1_sens_not_cert`）：`n=2`、`x = 00` 处 `sensSet = ∅`，
  但 `f` 非常数，故 `∅` 不是证书。这是"`I(f)` 与 `E[C]` 之间只能是不等式"的直接原因。
* **界可多松**：n=4 全部函数上 `max E[C]/I = 2.375`（取到者：单点指示函数，`I=0.5, E[C]=1.1875`）；
  `E[C] ≥ I` 在全部 65,536 个函数上**零违例**（独立脚本断言，见 §3.3）。
* **B1 不需要 Huang 定理**：本文件只用到"证书含敏感坐标"这一初等事实。
  题书要求"先核实 Huang 定理是否已有 Lean 形式化"——**已核实**：Mathlib v4.36 自带
  `mathlib_env/.lake/packages/mathlib/Archive/Sensitivity.lean`，主定理
  `Sensitivity.huang_degree_theorem (H : Set (Q m.succ)) (hH : Card H ≥ 2^m + 1) : ∃ q, q ∈ H ∧ √(m+1) ≤ Card (H ∩ q.adjacent)`
  （顶点/超立方体形式，作者 Reid Barton 等 2019）。本工程**没有** import 它、其 olean 未预构建，
  且把顶点形式转成布尔函数 `s(f) ≥ √deg(f)` 需要额外工作；B1 用不到，故未复用（**不是**因为不存在）。

---

## 3. B2 / B3：熵–影响度与证书版的有限穷举

### 3.1 定义与约定（**必须**先说清，否则数字无法比较）

* `f : {0,1}^n → {0,1}`，编码 `g(x) = 1 − 2f(x) ∈ {±1}`；
* Fourier：`ĝ(S) = 2^{-n} Σ_x g(x) χ_S(x)`，`χ_S(x) = (−1)^{Σ_{i∈S} x_i}`；Parseval 自检 `Σ_S ĝ(S)² = 1`
  （n=4 全部函数上最大误差 `0.00e+00`，见独立脚本）；
* `I(f) = Σ_i Inf_i = Σ_S |S| ĝ(S)² = E_x[#敏感坐标]`（两种算法都算，最大误差 `0.00e+00`）；
* **谱熵** `H(f̂²) = −Σ_{S: ĝ(S)≠0} ĝ(S)² log₂ ĝ(S)²`（**不是**标签熵）；
* **标签熵** `Hlab(f) = H(f(X))`，`X` 均匀（单独算，见 §3.3 表）；
* **逐点最小证书成本** `C(f,x) = min{ |S| : 所有与 x 在 S 上一致的 y 都有 f(y)=f(x) }`（= V1 `certCost`），
  `E[C] = 2^{-n} Σ_x C(f,x)`；**分割证书（unambiguous/parity）与逐点最小证书不同**，本文件只用后者；
* **常数函数排除比值**：`I(f)=0` 或 `E[C]=0` 时不算比值（`E[C]=0 ⟺ f 常数`）。

### 3.2 B2（n=4 全部 65,536 个函数：**完整穷举**；n=5 全部阈值函数 94,572 个：**完整覆盖**）

**n=4 全函数（完整穷举，不是采样）**

* `max_{I>0} H(f̂²)/I(f) = 3.402475551198587` —— 取到者 `tie_count = 32`（16 个单点指示函数 + 16 个补）。
  代表元：真值表 `0x0001`，即 `f(x)=1 ⟺ x=0000`（单点指示 / `NOR₄`）；其补（`OR₄`, `0xfffe`）同值。
  该函数：`I = 0.5`、`H(f̂²) = 1.701237775599`、`E[C] = 1.1875`、`Hlab = 0.337290`。
  Fourier 非零系数 **16 个（全部 2⁴ 个 S）**、次数 4：1 个空集系数 `±7/8` + 15 个 `±1/8`。
  题书的"3.40"即此值——**三方独立复现**（子代理、主代理独立算法、解析手算）。
  **闭式**：`H/I = 2·[(49/64)·log₂(64/49) + 90/64] = 3.402475551198587`（已数值核对到 1e−15）。
* 最高带 `[3,4)` 的**全部 32 个函数**的画像（子代理 `structure_of_high_ratio`）：`support_size ∈ {1,15}`
  （单点指示或其补）、`junta_size = 4`、**非零 Fourier 系数 16 个（满，`sparsity = 2ⁿ`）**、
  按次数质量 `[0.766, 0.0625, 0.094, 0.0625, 0.0156]`（空集占 3/4，其余均匀铺满各层）。
  对照 `[0,1)` 带（2270 个）：非零系数平均只有 9.3 个、度数 ≥3 的质量只占 0.58。
* 题书对照：**3.40 复现 ✓**。
* 其余极值（同一轮穷举）：`max I = 4`（2 个：`XOR₄` 及其补）；`max H(f̂²) = 4` bit（896 个，谱均匀 ⇒ bent 型）；
  `max Hlab = 1` bit（12,870 个）；`max H(f̂²)/Hlab = 5.043841915247`（32 个）；
  `E[C]−I` 的最小间隙 `0`（30 个）、最大间隙 `1.25`（16 个）；`max E[C]/I = 2.375`（32 个，仍是最尖的单点指示函数）。
* `H/I` 分布：`[0,1):2270`、`[1,2):56864`、`[2,3):6368`、`[3,4):32`（**只有 32 个函数 ≥3**）。

**n=5 全部阈值函数（LTF）——完整覆盖（相对外部经典计数）**

* 枚举：权重盒 `|w_i| ≤ W`，`W = 2,3,4,5,6,7` 累积；`W=5` 首次达到 **94,572 个不同真值表**，
  `W=6,7` 各新增 **0** 个 ⇒ 与"经典计数 94,572"这一**外部**（非形式化）计数**完全匹配**。
  小规模校验：`n=2→14`、`n=3→104`、`n=4→1882` 与经典计数逐一相符（盒 `|w|≤3/3/4`）。
  **覆盖声明**：这是"枚举到 94,572 + 与外部分类计数一致 + 两个更大盒无新增"，**不是**"所有 5 元阈值函数
  都有 `|w_i|≤5` 表示的证明"；经典计数本身未形式化，故"完整覆盖"是**相对外部计数**的。
* `max H(f̂²)/I(f) = 3.623740399702`（`tie_count = 64`）——取到者为单点尖峰型：
  `f = 1` 在单个顶点（`NOR₅`，例：权重 `[-1,2,-1,-1,-1]`、阈值 `2`）或其补（`AND₅`，权重全 1、阈值 5）。
  `I = 5/16 = 0.3125`、`H = (225/256)·log₂(256/225) + 31/32 = 1.132418875`（闭式，已数值核对）。
  题书"5 元阈值函数 max 3.62"**复现 ✓**。
* 分族最大比值：

| 族 | 函数数 | max H/I | max H/E[C] |
|---|---:|---:|---:|
| 全部 5 元 LTF | 94,572 | **3.623740399702** | **2.033725635882** |
| 单调 LTF | 3,287 | 3.623740399702 | 2.033725635882 |
| 对称阈值（k-of-5, k=1..4） | 4 | 3.623740399702（k=1 即 OR₅） | 1.446734179313 |
| 读一次族 | 114 | 3.623740399702（4 个） | 1.773533749351 |
| 2-junta 全部函数 | 112 | 2.000000000000 | 1.600000000000 |
| 3-junta 全部函数 | 2,292 | 2.955889582252 | 1.773533749351 |
| 只依赖固定 4 个坐标的全部函数 | 65,536 | 3.402475551199 | 1.981691524094 |

  （"只依赖 4 个坐标"一行的两个值与 n=4 全域完全一致，正是"加一条哑坐标不改变比值"的预期。）
* **结构结论（回答"哪类差异结构把比值推高"）**：推高 `H/I` 的是**尖峰函数**——
  `f` 只在单个顶点取 1（或只在单点取 0，即 AND/OR 型），其谱"铺满全部非空层、每层系数极小且相等"
  （`sparsity = 2^n`、`degree = n`）。**不是**多数函数（`MAJ₅` 仅 `1.773534`）、
  **不是**对称/单调/读一次（它们的最好值也只是 OR₅/AND₅ 这个尖峰本身）、**不是** tribes 型
  （`TRIBES(2-of-3 ×2)` `2.216917`）。junta 越低比值越低（2-junta ≤ 2.0）。
* **不宣称**：这是 n=4 全函数 + n=5 全部阈值函数的有限事实；**不**推翻/证明 FEI 猜想（见 §3.4）。

### 3.3 B3：证书版与独立交叉核对

* **证书版**（n=4 全部 65,536 个函数，完整穷举）：
  `max_{E[C]>0} H(f̂²)/E[C] = 1.981691524094`，`tie_count = 192`。
  全部取到者结构（子代理用集合相等 assert 验证）："**三角角点**" `{a, a⊕e_i, a⊕e_j}`（`i≠j`，
  即一个 2-面的 3 个顶点；16×6 = 96 个）及其补（96 个），合计 **192**；
  代表元真值表 `0x0007`（`a=0000, i=1, j=2`）；`I = 1.0`、`E[C] = 1.4375 = 23/16`、
  `H = 2.848681565886`、`Hlab = 0.696212`。
  **比 FEI 版（3.40）小**，与 `E[C] ≥ I` 方向一致。
* n=5 全部 5 元 LTF 上：`max H/E[C] = 2.033725635882`（`tie_count = 1920` =
  **960 个"5 顶点 cap"**（support 5：一个 2-面 + 一个恰与面内一顶点相邻的悬挂点）**+ 960 个补**（support 27），
  全部 1920 个的 `I, E[C], Hspec` 与谱平方多重集完全相同：`Hspec = 2.923480602`、`I = 0.9375`、
  `E[C] = 23/16 = 1.4375`——主代理对代表元独立复算一致到 1e−12。
* **两个模板随 n 上升**（仅两个数据点，不外推）：delta 模板 `n=4→5` 比值 `3.4025 → 3.6237`；
  cap 模板 `1.9817 → 2.0337`。机制：`I` 随 n 下降得比 `Hspec` 快（`delta`: `I: 1/2→5/16`，
  `Hspec: 1.7012→1.1324`）。
* **自检**（子代理 + 主代理独立脚本，n=4 全部 65,536 + n=5 七个族的并集 159,110 个函数）：
  `E[C] ≥ I` **零违例**；Parseval 最大误差 `0`；`I` 的两种算法（popcount / 谱一阶矩）最大误差 `0`；
  阈值函数外部计数校验 `n=2/3/4/5 → 14/104/1882/94572` 逐一相符。
* 主代理独立实现（`draft/independent_n4_check.py`，与子代理算法不同：popcount 影响度 +
  显式 Hadamard 矩阵 + 子立方体 AND/OR DP 求证书）与子代理的一致性：

| 量 | 主代理独立值 | 子代理值 | 一致？ |
|---|---:|---:|---|
| n=4 max H/I | 3.402475551198587 | 3.402475551198587 | **一致** |
| n=4 max H/E[C] | 1.9816915240944504 | 1.981691524094451 | **一致** |
| n=4 max E[C]/I | 2.375 | 2.375 | **一致** |
| n=4 `E[C] ≥ I` 违例 | 0/65536 | 0/65536 | **一致** |
| n=5 NOR₅/AND₅ H/I | 3.623740399702 | 3.623740399702 | **一致** |
| n=5 MAJ₅ H/I | 1.773533749351 | （落在 all_LTF 内） | 一致 |
| n=5 全部 LTF max H/E[C] | 2.033725635882（代表元独立复算） | 2.033725635882（ties 1920） | **一致** |
| n=5 2-junta / 3-junta max H/I | 2.0 / 2.955889582252 | 2.0 / 2.955889582252 | **一致** |

  **没有发现子代理算错的地方**。子代理早期一次运行只枚举到 62,572 个 LTF（盒 `|w|≤4`）的自述文字
  残留在旧输出里；**以最终 `run.log` 尾段与 `n5_families.json` 的 `ltf_coverage`（94,572，W=5 达标、
  W=6/7 零新增）为准**。

### 3.4 B3 的文献档位（详表见 `sub_lit/LIT.md`）

* `H(f̂²) ≤ C·I(f)`：**猜想（公开未决）**——Friedgut–Kalai 1996 的 FEI 猜想。
  已知一般上界：`O(I + Σ_k I_k log(1/I_k))`（Han，Combinatorica 2025）、
  `O(Σ_S |S| log(|S|+1) ĝ(S)²)`（Kelman–Kindler–Lifshitz–Minzer–Safra，GAFA 2020）、
  早期 `(1+log n)I + 1`（O'Donnell–Wright–Zhou 2011）；常数下界 `C > 6.454784`（Hod 2017，单调函数上亦成立）。
  我们 n≤5 的 3.40/3.62 与这些**相容**，既不是反例也不是证明。
* 「任一证书必含全部敏感坐标」（逐点）：**已知 folklore**——Kopparty 讲义（Rutgers, Spring 2020, Lec 3）
  Prop. 3 逐字："If f(x ⊕ e_i) ≠ f(x) for i ∈ [n], then i must be present in every certificate for x."
* `E[C] ≥ I`（即 `as(f) ≤ aC(f)`）：**推论**，但文献已明确写出：Arunachalam–Chakraborty–Koucký–Saurabh–de Wolf
  （STACS 2020）§2："…s(f,x) ≤ C(f,x). This gives s(f) ≤ C(f) and as(f) ≤ aC(f)…"。
* Shannon 熵的**证书版** `H(f̂²) ≤ C·E[C]`：**未见直接定理**；由 FEI 可推出（因 `E[C] ≥ I`）；
  已知的弱化版是 min-entropy：`H∞(f̂²) ≤ 2·C⊕min(f) ≤ 2·aC(f)`（同文 Theorem 4.1(ii)），
  以及 unambiguous(parity) 证书版 `H(f̂²) ≤ 2·aUC⊕(f)`；**普通**证书复杂度的 Shannon 熵上界被同文列为公开问题
  （"…H(f̂²) ≤ λ·min{C1(f), C0(f)}? This would resolve Mansour's conjecture."）。
* 结论标注：**B3 的有限比值是新的有限数据（1.98，n=4 全穷举）；"已知/推论/待查"分档为：
  `E[C] ≥ I` 已知（folklore 有书面出处，本包另给 Lean 形式化）；Shannon 证书版定理待查/很可能未解决；
  FEI 本身是公开猜想。**

---

## 4. W3：随机置换 + 固定分格的精确结果

> 完整版：`runs/compare/sub_w3/W3_NOTES.md`；脚本 `w3_partition_dynamics.py`；原始数据 `_out.json`。

原始量词：`[N]` 上固定分格 `q`（格大小 `a_i`，`Σa_i=N`），置换 `f` 在 `N!` 个置换上均匀，`X` 在 `[N]` 上均匀；
`N_ij = #{x : q(x)=i, q(fx)=j}`；对**已抽中的** `f` 算 `H(q(fX)|q(X))`，再对 `f` 取平均。

### 4.1 有闭式的部分（期望线性性）

* `E_f[N_ij] = a_i a_j/N`（精确核对：11 个分格 × 全部列联表，`Fraction` 相等，非浮点）；
  故 `E_f` 下的"平均联合分布矩阵"恰为乘积 ⇒ **无条件地** `q(X) ⊥ q(fX)`（但条件于具体 `f` 一般不独立）。
* `Var(N_ij) = a_i(a_j/N)(1−a_j/N)(N−a_i)/(N−1)`；`Cov(N_ij,N_il)`、`Cov(N_ij,N_i'j)` 有闭式
  （**边缘计数不独立**；脚本逐项精确核对通过）。
* `E[∑_ij (N_ij/N)²] = (1/N²) Σ_ij E[N_ij²]`，**逐项相加**即得（期望线性性，不需独立性）。
* `P(q(fX)=q(X)) = Σ_i a_i²/N²`（等大格 = `1/k`，**与 N 无关**）；
  `P(f 把每格映入某格) = (∏a_i!)(∏_s m_s!)/N!`（`m_s` = 大小 `s` 的格数）。

### 4.2 无闭式的部分 + 三明治 + 渐近律

* `E_f H(q(fX)|q(X))` **没有**初等闭式（`log` 的非线性泛函的平均）；
  用列联表精确权重 `P(A) = ∏a_i!∏a_j!/(N!∏A_ij!)`（`Fraction`）**精确枚举**求和。
  数值例（精确枚举，非采样）：`[2,2],N=4`：`E H = 2/3`（24 个置换里 `H=0` 有 8 个、`H=1` 有 16 个）；
  `[4,4],N=8`：`0.885156`；`[3,3,3],N=9`：`1.099785`；`[4,4,4],N=12`：`1.248248`。
* 三明治：`−log₂ E[coll] − H(p) ≤ E H ≤ H(p) = H(a/N)`（下界用 `H ≥ H₂` + Jensen，`E[coll]` 有闭式；
  上界用 `E_f H(P_f) ≤ H(E_f P_f) = 2H(p)`）。
* 渐近律（等大格 `k` 块）：`gap = log₂k − E H = (k−1)²/(2 ln2 (N−1)) + O(N⁻²)`；
  数值验证：`k=2, N=200` → `gap·(N−1)·2ln2 = 1.0025`（→1）；`k=3, N=72` → `4.103`（→4）。
  一般格大小的二阶预测量 `(1/(2ln2))Σ Var(N_ij)/(a_ia_j)`，脚本第 [9] 项给出与精确值的比值（趋 1）。
* 读法：**粗化涌现随机性成立但以 `1/N` 速率**：固定分格下随机置换的粗粒化动力学熵
  `→ log₂k`（完全随机），有限 N 修正有显式主项；`k=2` 时精确地 `E H = 1 − 1/(2(N−1)ln2) + O(N⁻²)`。

---

## 5. 未完成 / 边界 / 阻塞（逐条）

1. **B2 的 n=5 "全部函数"没有做**：`2^32` 个函数不可穷举。题书要求"先做轨道计数与资源估计"——
   本包做了估计：保比值 `H/I`（以及 `H/E[C]`，两者对下列变换不变）的群 = 坐标置换（`5! = 120`）×
   输入平移（`x ↦ x ⊕ a`，`2^5 = 32`）× 输出取反（`g ↦ −g`，`2`），阶 `7680`，
   故 n=5 全函数的等价类数**至少** `2^32 / 7680 ≈ 559,241`——即使按轨道枚举也是 10^5–10^6 量级，
   本轮**未**逐轨道枚举；实际做了 **全部 n=4 函数（65,536）** + **n=5 阈值族/对称/读一次/junta 分族**。
   别把"n=5 分族"读成"n=5 全部"。
2. **B2 的 5 元阈值族**：已枚举到 **94,572** 个不同 LTF（盒 `|w_i|≤2..7` 累积，`W≥5` 后不再新增），
   与**外部经典计数 94,572** 一致；但经典计数本身**未形式化**，所以"完整"只是相对外部计数的，
   **不宣称**"证明所有 5 元阈值函数都有 `|w_i|≤5` 表示"。n=5 的**全部 2^32 个函数**仍未穷举。
3. **B3 只做到 n=4 全穷举 + n=5 全部阈值函数**（不是 n=5 全部函数）；不是"证书版 FEI 的证明/反驳"。文献档位已给，
   但 2026 年的预印本（arXiv:2606.00246/2609.21563/2611.06451）未同行评审，引用时按"预印本"处理。
4. **W3 没有 Lean 形式化**；`E H` 本身无闭式这一点是"说清边界"，不是"没做"。
   精确枚举上限：`k=2` 到 `N=200`、`k=3` 到 `N=72`、`[2,2,2,2]`（282 张表）；更大的格未枚举。
5. **B1 没有做**「Huang 定理的复用」：不需要，且 Mathlib 的 `Archive/Sensitivity.lean` 是顶点形式、
   未预构建 olean、本轮禁止 `lake build`（见 §2.5）。
6. **命名风险**：`Influence.lean` 在 `MathlibEnv.V6` 里新增了 `BoolFun / flipAt / sensSet / totalInfluence /
   avgCertCost / andFun` 等名字。截至本包交付时 `grep` 全 `MathlibEnv/V6/` 确认这些名字**只在本文件出现**；
   但它们是通用名，若别的包后写同名，集成时会被 `detect_collisions_v6.py` 抓到——改名成本很低（只在本文件内引用）。
7. 未写任何他人文件；未跑 `lake build`；未做 git；未装包。

---

## 6. 交付文件清单

| 文件 | 内容 |
|---|---|
| `mathlib_env/MathlibEnv/V6/Influence.lean` | **B1 的 Lean 模块**（23 个 public 声明 = 6 定义 + 17 定理/引理，退出码 0，219 行） |
| `plan_v6/runs/compare/RESULT.md` | 本文件 |
| `plan_v6/runs/compare/lean_check.log` | B1 的 `#check` + `#print axioms` 输出 |
| `plan_v6/runs/compare/draft/independent_n4_check.py`（+`_out.json`） | 主代理独立 n=4 全穷举核对（不同算法） |
| `plan_v6/runs/compare/sub_w3/w3_partition_dynamics.py`（+`_out.json`、`W3_NOTES.md`） | W3 精确计算与闭式 |
| `plan_v6/runs/compare/sub_b2b3/` | B2/B3 穷举（`enum_b2_b3.py`、`n4_all.json`、`n5_families.json`、`run.log`、`NOTES.md`） |
| `plan_v6/runs/compare/sub_lit/LIT.md` | 文献查重（逐条 已知/推论/待查 + URL + 逐字引文） |

**没有**把没跑通的声明留在 `MathlibEnv/V6/` 下；`draft/` 里只有数值核对脚本。
