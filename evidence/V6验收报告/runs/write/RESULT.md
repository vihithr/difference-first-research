# V6 `write` 包结果报告（L3 / L4 / L8）

> 负责人：write 子代理。工作根 `<build-workspace>`。独占 Lean 文件
> `mathlib_env/MathlibEnv/V6/SafeUpdate.lean`；运行目录 `plan_v6/runs/write/`。
> 本报告所有数字都来自本目录下可重放的脚本/日志；Lean 结论均有编译产物与 `#check` 输出。

---

## 0. 一句话结论

**（第二轮 NEW）L3a 的一般最小范数更新已在有限维实内积空间中用正交投影证明：可行集是方向
空间 `K = ker J_o ∩ ker J_n` 的仿射平移，最小范数解 `v* = w − proj_K w` 存在唯一、是唯一
同时可行且落在 `Kᗮ` 中的点，价格 `‖v*‖²` 被唯一取到；不可行时无价格（不是伪逆值）。
第一轮结论不变：一阶保护在正则点只把漂移压到二阶（切向一步漂移恰为 `t²`，可沿 `(t,t²)` 精确
修正），但在秩突变点（`x² = 0`）线性化完全失明、精确可行集为空；L3 的“同一标量控制两条指令”
给出不可同时写的最小反例（目标 `(1,−1)` 不可行，伪逆价格 `0` 是假价格）；数值上 tanh 的
剩余漂移是纯二阶曲率项（一步指数 `η^2.003`），ReLU 的额外漂移由跨门翻转贡献（翻转步的
`漂移/η²` 比不翻步大 4.15 倍），而修复组的机器精度终点完全来自额外的两次最小二乘校正
（去掉投影只保留校正也能到 `2.5e-16`）。**

---

## 1. 交付物

| 文件 | 内容 |
|---|---|
| `mathlib_env/MathlibEnv/V6/SafeUpdate.lean` | **41 条 public 定理 + 14 个定义**（第二轮 NEW 增加 13 条 L3a 定理 + 5 个定义）；`lake env lean` 退出码 **0** |
| `plan_v6/runs/write/check_output.txt` | 每条 public 定理的 `#check` 完整类型 + `#print axioms` |
| `plan_v6/runs/write/check_SafeUpdate.lean` | 生成上述输出的临时复本（含 `#check`/`#print axioms`，不在验收扫描路径内） |
| `plan_v6/runs/write/dl_train_raw.txt` | `python -B plan_v6\dl_train.py` 原始输出（复现题书三方法漂移表） |
| `plan_v6/runs/write/verify_l4_attrib.py` + `.log` + `verify_*.csv` | **独立重写**的 L4 归因实验（一步尺度扫描、跨门计数、校正前后漂移、去投影消融、等预算账） |
| `plan_v6/runs/write/verify_parity_scan.py` | 固定 160 步时端到端奇偶（检验“整段指数被轨迹长度污染”） |
| `plan_v6/runs/write/verify_subnum_spot.py` + `.log` | 对子代理关键结论的独立抽查（跨门比值、480 步等预算） |
| `plan_v6/runs/write/sub-num/` | 子代理 num-l4 的独立实验（`one_step.csv`、`step_scan.csv`、`gate_flips.csv`、`curvature*.csv` 等），本报告只引用、不替代 |
| `plan_v6/runs/write/lean_build*.log` | 第一轮编译迭代日志（1–6） |
| `plan_v6/runs/write/lean_l3a_*.log` | 第二轮 L3a 编译迭代日志（`lean_l3a_5.log` 与 `lean_final2.log` 干净通过，退出码 0） |

环境与命令：

```powershell
Set-Location <build-workspace>
$env:PATH = "<lean-bin>;" + $env:PATH
$env:PYTHONUTF8 = "1"; $env:OPENBLAS_NUM_THREADS = "1"; $env:OMP_NUM_THREADS = "1"; $env:MKL_NUM_THREADS = "1"
Set-Location lean
lake env lean MathlibEnv/V6/SafeUpdate.lean                     # 退出码 0
Set-Location <build-workspace>
python -B plan_v6\dl_train.py                                  # 复现三方法漂移表
python -B plan_v6\runs\write\verify_l4_attrib.py               # 独立归因（含一步尺度/跨门/消融）
python -B plan_v6\runs\write\verify_parity_scan.py             # 固定步数下的端到端奇偶
```

> 未跑 `lake build`（按派工纪律）；未改 `MathlibEnv/V6.lean` 入口；未写别人的文件；未做 Git；
> 未安装任何包；未外发数据。
>
> **集成提醒（给主代理）**：`MathlibEnv/V6.lean` 目前只 `import MathlibEnv.V6.Core`，
> 需要加一行 `import MathlibEnv.V6.SafeUpdate`（入口由主代理独写，本包未动）。
> 单文件检查已通过；`SafeUpdate` 未新增全局实例、未与其他 V6 模块重名同一条名字。

### 依赖与公理

* `import MathlibEnv.V6.Core`（冻结接口）+ `import Mathlib.Analysis.InnerProductSpace.Basic`
  （仅用于一般最小性定理的 `norm_add_sq_real` / `norm_sub_sq_real` / `inner_*`）。
* 41 条定理的 `#print axioms` **全部**为 `[propext, Classical.choice, Quot.sound]`
  （`check_output.txt` 共 41 行 axioms，逐行为允许集合；无禁用记号、无占位证明）。
* 文件内 grep `sorry|admit|axiom|native_decide|unsafe|implemented_by|extern`：**0 命中**。

---

## 2. 逐题状态 + 原始量词 + 定理全名与完整类型

状态记号：**已证**（Lean 编译通过）/ **NEW**（第二轮新增/升级）/ **有限实例** / **PARTIAL**。

### 2.1 L4 切向漂移（题书 §L4 “关键反例”前半）— 已证

原始命题：原点处旧约束 `y − x² = 0`；切向一步 `(t, 0)` 使旧差异漂移 `t²`；
沿 `(t, t²)` 精确保持（ℚ 上精确恒等式）。

* `MathlibEnv.V6.l4_tangential_drift (t : ℚ) : l4Old (t, 0) = -t ^ 2 ∧ l4Old (t, t ^ 2) = 0 ∧ l4Old (0, 0) - l4Old (t, 0) = t ^ 2 ∧ l4Old (0, 0) - l4Old (t, t ^ 2) = 0`
* `MathlibEnv.V6.l4_taylor_exact (v : ℚ × ℚ) : l4Old v - l4Old (0, 0) - l4Jac v = -v.1 ^ 2`
  （一阶 Taylor 精确：线性化看不见切向漂移，漂移是纯二次余项）
* `MathlibEnv.V6.l4_curve_iff (x y : ℚ) : l4Old (x, y) = 0 ↔ y = x ^ 2`（零点集就是抛物线）
* `MathlibEnv.V6.l4_tangent_correction_unique (t y : ℚ) (h : l4Old (t, y) = 0) : y = t ^ 2`
  （修正量唯一：竖直修正恰为 `t²`）
* `MathlibEnv.V6.l4_drift_exact (t : ℚ) : l4Old (t, 0) = -t ^ 2`
* `MathlibEnv.V6.l4_drift_bound_tight (L : ℚ) (hL : L < 2) : L * 1 ^ 2 * (1 ^ 2 + 0 ^ 2) / 2 < l4Old (0, 0) - l4Old (1, 0)`
  （`Lη²‖v‖²/2` 型界在抛物线上被 `L=2, η=1, v=(1,0)` 取到，故 `L<2` 都被违反 → 界不可改进）

最小见证：`t = 1`：旧差异从 `0` 漂到 `−1`；修正点 `(1, 1)` 精确回到 `0`。

### 2.2 L4 秩突变（题书 §L4 “关键反例”后半）— 已证

原始命题：旧约束 `x² = 0` 在原点导数全零，要求新差异 `x = t ≠ 0` 仍然完全不可行。

* `MathlibEnv.V6.l4_singular_rank_jump (t : ℝ) (ht : t ≠ 0) : HasDerivAt (fun x => x ^ 2) 0 0 ∧ (∀ (x : ℝ), x ^ 2 = 0 → x = 0) ∧ (¬∃ x, x ^ 2 = 0 ∧ x = t) ∧ ∀ (x : ℝ), x ^ 2 = 0 → |x - t| = |t|`
* `MathlibEnv.V6.l4_rank_deriv_zero : HasDerivAt (fun x => x ^ 2) 0 0`（原点导数 = 0）
* `MathlibEnv.V6.l4_rank_deriv_nonzero (t : ℝ) (ht : t ≠ 0) : HasDerivAt (fun x => x ^ 2) (2 * t) t ∧ 2 * t ≠ 0`（秩 0→1 跳变）
* `MathlibEnv.V6.l4_rank_linearization_blind : (∀ (v : ℝ), 0 * v = 0) ∧ ∀ (x : ℚ), l4RankOld x = 0 → x = 0`
  （线性化说“任意方向可行”，真实可行集只有单点）
* `MathlibEnv.V6.l4_singular_infeasible_tradeoff (t x : ℚ) : l4RankOld x + (x - t) ^ 2 = 2 * (x - t / 2) ^ 2 + t ^ 2 / 2`
  （定量版本：旧违反 + 新误差的最小联合平方误差 = `t²/2`，精确可行 ⇔ `t = 0`）

### 2.3 L3 同一标量控制两条指令（题书 §L3a 第 3 条最小反例）— 已证

原始命题：两条新指令由同一标量控制、各自可写，但目标 `(1, −1)` 不可同时写（ℚ 精确）。

* `MathlibEnv.V6.l3_shared_scalar_blocked : (∀ (θ : ℚ × ℚ), (l3Shared θ).1 - (l3Shared θ).2 = 0) ∧ (∃ θ, (l3Shared θ).1 = 1) ∧ (∃ θ, (l3Shared θ).2 = -1) ∧ ¬∃ θ, l3Shared θ = (1, -1)`
* `MathlibEnv.V6.l3_shared_image (y : ℚ × ℚ) : (∃ θ, l3Shared θ = y) ↔ y.1 = y.2`
  （可写集 = 对角线：可独立控制的新方向数是 1 不是 2）
* `MathlibEnv.V6.l3_shared_invariant (θ : ℚ × ℚ) : (l3Shared θ).1 - (l3Shared θ).2 = 0`（与网络无关的闭环约束）
* `MathlibEnv.V6.l3_shared_each_writable : (∃ θ, (l3Shared θ).1 = 1) ∧ ∃ θ, (l3Shared θ).2 = -1`
* `MathlibEnv.V6.l3_unwritable_part (θ r : ℚ × ℚ) : (l3Shared θ).2 - r.2 - ((l3Shared θ).1 - r.1) = r.1 - r.2`
  （残差的反对称分量恒等于 `r₁−r₂`，与 `θ` 无关 ⇒ 目标 `(1,−1)` 的不可写分量就是它自己）
* `MathlibEnv.V6.l3_infeasible_price_false (θ : ℚ × ℚ) : l3PinvPrice (1, -1) = 0 ∧ 2 ≤ ((l3Shared θ).1 - 1) ^ 2 + ((l3Shared θ).2 - -1) ^ 2 ∧ ((l3Shared θ).1 - 1) ^ 2 + ((l3Shared θ).2 - -1) ^ 2 = 2 * (θ.1 + θ.2) ^ 2 + 2`
  （**不可行目标只报伪逆价格是错的**：伪逆价格 `0`，实际最小平方残差恒 `≥ 2`）

### 2.4 L3b 参数化价格审计 — 已证

原始命题：`f(x) = a b x`，变换 `(a,b) ↦ (c a, b/c)`，`x = 1` 处输入导数不变、
参数梯度平方范数变为 `c²a² + b²/c²`（精确代数）。

* `MathlibEnv.V6.l3b_reparam_price (a b c : ℚ) (hc : c ≠ 0) : l3bInputGrad (c * a) (b / c) = l3bInputGrad a b ∧ l3bParamPrice (c * a) (b / c) = c ^ 2 * a ^ 2 + b ^ 2 / c ^ 2 ∧ l3bParamPrice (c * a) (b / c) - l3bParamPrice a b = (c ^ 2 - 1) * (c ^ 2 * a ^ 2 - b ^ 2) / c ^ 2`
* `MathlibEnv.V6.l3b_price_numeric_witness : l3bInputGrad (2 * 1) (1 / 2) = l3bInputGrad 1 1 ∧ l3bParamPrice (2 * 1) (1 / 2) = 17 / 4 ∧ l3bParamPrice 1 1 = 2 ∧ 17 / 4 ≠ 2`
  （精确见证：输入导数保持 `1`，参数价格 `2 → 17/4`）
* `MathlibEnv.V6.l3b_metric_price_invariant (a b c : ℚ) (hc : c ≠ 0) : b / c * c ^ 2 * (b / c) + c * a * (1 / c ^ 2) * (c * a) = b * b + a * a`
  （**连同度量一同变换才守恒**：`g' = D⁻¹g`，`M' = D M Dᵀ = diag(c², 1/c²)`，价格精确不变）

### 2.5 L3a 一般最小范数更新与价格 — **NEW：已证（正交投影路线，不用伪逆）**

原始命题：`P = I − J_o†J_o`，`K = J_n P J_nᵀ`；可行 `r ∈ im K` 时唯一最小范数更新
`v* = P J_nᵀ K† r`，平方价格 `rᵀ K† r`；不可写部分 `(I − KK†)r`；**须证明双向**。

**第二轮（NEW）换路线：在有限维实内积空间中用正交投影 `Submodule.starProjection` 直接构造
`v*`，完全绕开 Moore–Penrose 伪逆。以下 13 条全部 `lake env lean` 通过（`lean_l3a_5.log` / `lean_final2.log`（0 字节），
退出码 0），并已进 `check_output.txt`。**

公共设定（类型参数见各条 `#check`）：
`l3aFeasSet A B r = {v | A v = 0 ∧ B v = r}`（可行集，`A = J_o`、`B = J_n`）；
`l3aDir A B = ker A ⊓ ker B`（方向空间，即“既不改变旧对比也不影响新对比”的零代价方向）。

1. **仿射结构**（要求 1）：
   * `MathlibEnv.V6.l3a_feasSet_affine.{u_1, u_2, u_3} ... {w : E} (hw : w ∈ l3aFeasSet A B r) : l3aFeasSet A B r = (fun k => w + k) '' ↑(l3aDir A B)`
     —— 可行集是方向空间 `K` 的平移，即仿射子空间 `w + K`；
   * `MathlibEnv.V6.l3a_mem_dir_iff : v ∈ l3aDir A B ↔ A v = 0 ∧ B v = 0`；
   * `MathlibEnv.V6.l3a_feas_iff : v ∈ l3aFeasSet A B r ↔ A v = 0 ∧ B v = r`；
   * `MathlibEnv.V6.l3a_feasible_iff_map (A) (B) (r) : (l3aFeasSet A B r).Nonempty ↔ r ∈ Submodule.map B A.ker`
     —— 可判定的可行性判据（`r` 在旧核经新对比映射的像中）。
2. **核心分解**：`MathlibEnv.V6.l3a_sq_decomp ... {w : E} (hw : w ∈ l3aFeasSet A B r) {u : E} (hu : u ∈ l3aFeasSet A B r) : ‖u‖ ^ 2 = ‖w - (l3aDir A B).starProjection w‖ ^ 2 + ‖u - (w - (l3aDir A B).starProjection w)‖ ^ 2`
   —— 因为 `u − v* ∈ K` 而 `v* ⊥ K`（`v* = w − proj_K w`），故勾股分解成立。
3. **投影公式**（要求 5 的免伪逆形式）：
   `MathlibEnv.V6.l3a_min_norm_formula ... (hw : w ∈ l3aFeasSet A B r) : (w - (l3aDir A B).starProjection w) ∈ l3aFeasSet A B r ∧ (w - (l3aDir A B).starProjection w) ∈ (l3aDir A B)ᗮ ∧ ∀ u ∈ l3aFeasSet A B r, ‖w - (l3aDir A B).starProjection w‖ ≤ ‖u‖`
4. **存在唯一性**（要求 2）：
   `MathlibEnv.V6.l3a_min_norm_exists_unique.{u_1, u_2, u_3} {E F G} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G] (A : E →ₗ[ℝ] F) (B : E →ₗ[ℝ] G) (r : G) (hne : (l3aFeasSet A B r).Nonempty) : ∃! v, v ∈ l3aFeasSet A B r ∧ ∀ u ∈ l3aFeasSet A B r, ‖v‖ ≤ ‖u‖`
5. **刻画**（要求 3）：`MathlibEnv.V6.l3a_min_norm_char ... : ∃ v ∈ l3aFeasSet A B r, v ∈ (l3aDir A B)ᗮ ∧ (∀ u ∈ l3aFeasSet A B r, ‖v‖ ≤ ‖u‖) ∧ ∀ x ∈ l3aFeasSet A B r, x ∈ (l3aDir A B)ᗮ → x = v`
   —— 最小范数解是**唯一**一个既可行又落在 `Kᗮ` 中的点（“保持旧差异且不影响新目标的零代价方向
   都与它正交”这一刻画是充分必要的），且被唯一确定。
6. **价格**（要求 4）：`MathlibEnv.V6.l3a_price_eq ... : ∃ v ∈ l3aFeasSet A B r, v ∈ (l3aDir A B)ᗮ ∧ (∀ u ∈ l3aFeasSet A B r, ‖v‖ ^ 2 ≤ ‖u‖ ^ 2) ∧ ∀ u ∈ l3aFeasSet A B r, ‖u‖ ^ 2 = ‖v‖ ^ 2 → u = v`
   —— 最小平方价格 `= ‖v*‖²`，在可行集上取到且唯一取到（不是同义反复）。
7. **不可行情形**（要求 4 后半）：`MathlibEnv.V6.l3a_price_infeasible ... (h : l3aFeasSet A B r = ∅) : (∀ v, v ∉ l3aFeasSet A B r) ∧ ¬∃ p : ℝ, ∃ v ∈ l3aFeasSet A B r, p = ‖v‖ ^ 2`
   —— 可行集为空时**无价格**（不能用伪逆值充当价格）；具体反例仍由第 3 节的
   `l3_infeasible_price_false`（伪逆价格 `0`，最小残差恒 `≥ 2`）提供。
8. **二维公式验证**（要求 5）：`MathlibEnv.V6.l3a_k_formula_2d (r : ℚ) : l3aNew2 (l3aProj2 (r, -r)) = 2 * r ∧ l3aProj2 (r / 2, -(r / 2)) = (r / 2, -(r / 2)) ∧ l3aOld2 (r / 2, -(r / 2)) = 0 ∧ l3aNew2 (r / 2, -(r / 2)) = r ∧ (r / 2) ^ 2 + (-(r / 2)) ^ 2 = r ^ 2 / 2`
   —— `J_n P J_nᵀ = 2`，故 `v* = P J_nᵀ (J_n P J_nᵀ)⁻¹ r = (r/2, −r/2)`，平方价格 `r²/2`；
   配套 `l3a_proj2_mem`（`P` 值域 ⊂ `ker J_o`）与 `l3a_proj2_orth`（`x − P x ⊥ ker J_o`，
   即 `P` 确实是正交投影）。

**上一轮（保留）不依赖伪逆的结果**：双向最小性刻画
`l3a_min_norm_minimal`（充分性：可行 + 与 `ker A ∩ ker B` 正交 ⇒ 最小）与
`l3a_min_norm_orthogonal`（必要性：最小范数解必与 `ker A ∩ ker B` 正交；扰动
`v₀ − t w`，`t = ⟪v₀,w⟫/(2‖w‖²)`，使平方范数减少 `3⟪v₀,w⟫²/(4‖w‖²) > 0`）、
打包形式 `l3a_min_norm_minimal_feasible`、有限维精确价格实例
`l3a_min_norm_price`（`K = 2` 可逆，价格 `rᵀK⁻¹r = r²/2`，`u²+v²+w² = 6(u−r/2)² + r²/2`）
与取到性 `l3a_min_norm_attained`。这些与 NEW 的存在唯一性/刻画互相独立、互为校验。

**仍然未形式化的部分（收窄后的 PARTIAL）**：一般（任意维、`K = J_n P J_nᵀ` 奇异）情形下的
**显式闭式** `v* = P J_nᵀ (J_n P J_nᵀ)^{⁻¹} r` 与 `price = rᵀ (J_n P J_nᵀ)^{⁻¹} r` **作为等式**
未证明——NEW 定理证明的是它成立所需要的**存在唯一性、`Kᗮ` 刻画与价格取到性**，以及
`v* = w − proj_K w` 的投影形式（对任意可行 `w`，与闭式解同一对象）。缺的**具体**接口是：
把 `J_n P J_nᵀ : G →ₗ G` 限制到其在 `G` 上的像子空间并构造线性逆（需要
`LinearMap.range`/`Submodule` 上的 `LinearEquiv` 与有限维基），本版本 Mathlib 没有现成的
“受限映射 + 逆”组合引理，因此这一步仍需约 100–200 行构造，本轮未做。
**不使用** `Matrix.pinv`（本版本不存在；`NonsingularInverse.lean:20` 明言不考虑伪逆），
也未用“存在解”定义价格（价格为 `‖v*‖²`，`v*` 由投影构造，取到性与唯一性均已证）。

### 2.6 L8 分块更新验毒（题书 §L8 明确要求）— 已证（余力）

* `MathlibEnv.V6.l8_poison_separate_locked : l8Old 1 0 = 1 ∧ l8Old 0 1 = 1 ∧ l8Old 1 (-1) = 0 ∧ l8New 1 (-1) = 2`
  （旧对比 `u+v`、新对比 `u−v`：单独更新 `(1,0)`、`(0,1)` 都改变旧对比 ⇒ 分别被锁死；
  联合更新 `(1,−1)` 精确保持旧对比、把新对比移动 `2`）
* `MathlibEnv.V6.l8_poison_joint_min_norm : l8Old (1 / 2) (-1 / 2) = 0 ∧ l8New (1 / 2) (-1 / 2) = 1 ∧ ∀ (u v : ℚ), l8Old u v = 0 → l8New u v = 1 → u ^ 2 + v ^ 2 ≥ 1 / 2`
  （唯一联合更新 `(1/2, −1/2)`，平方范数 `1/2`；分块价格不可直接相加）

### 2.7 定义清单（public）

`l4Old : ℚ × ℚ → ℚ`、`l4Jac : ℚ × ℚ → ℚ`、`l4RankOld : ℚ → ℚ`、`l3Shared : ℚ × ℚ → ℚ × ℚ`、
`l3PinvPrice : ℚ × ℚ → ℚ`、`l3bInputGrad : ℚ → ℚ → ℚ`、`l3bParamPrice : ℚ → ℚ → ℚ`、
`l8Old : ℚ → ℚ → ℚ`、`l8New : ℚ → ℚ → ℚ`；
**NEW（第二轮）**：`l3aFeasSet : (E →ₗ[ℝ] F) → (E →ₗ[ℝ] G) → G → Set E`、
`l3aDir : (E →ₗ[ℝ] F) → (E →ₗ[ℝ] G) → Submodule ℝ E`、
`l3aOld2 / l3aNew2 : ℚ × ℚ → ℚ`、`l3aProj2 : ℚ × ℚ → ℚ × ℚ`。

---

## 3. 数值部分：复现三方法漂移表（题书 §L4a / 派工第 6 条）

### 3.1 原始输出（`dl_train_raw.txt`，`seed=17`，160 步，η=0.25，float64/CPU）

```
seed,operator,method,start_parity,safe_gain2,end_parity,peak_old_drift,end_old_drift,max_step
17,linear,gd,0.0000000,1.119625e-32,0.0000000,1.180183e-15,1.180183e-15,1.387779e-17
17,linear,project,0.0000000,1.119625e-32,0.0000000,1.185394e-15,1.185394e-15,1.398579e-17
17,linear,repair,0.0000000,1.119625e-32,-0.0000000,2.482534e-16,0,1.206506e-16
17,tanh,gd,-0.0276102,0.1157007,1.0000000,1.15979,1.15979,0.08794726
17,tanh,project,-0.0276102,0.1157007,0.9999988,0.00568411,0.005321007,0.08738489
17,tanh,repair,-0.0276102,0.1157007,0.9999988,4.611103e-16,5.551115e-17,0.0873841
17,relu,gd,0.0000560,0.1285915,0.9999969,1.574622,1.574622,0.09995363
17,relu,project,0.0000560,0.1285915,0.9999857,0.2084097,0.2084097,0.08968684
17,relu,repair,0.0000560,0.1285915,0.9999786,4.669151e-07,1.570092e-16,0.08950839
```

与题书表对照：tanh `project` 峰值 `0.00568411`（题书 `0.005321` 是**终点**值，本机终点
`0.005321007` 与之逐位一致）；relu `project` `0.2084097` 与题书 `0.208410` 一致；
`gd` 两行与题书 `1.15979 / 1.57462` 一致。**表已复现**（末位随 BLAS 可变，已注明）。

`verify_l4_attrib.py` 用**独立重写的训练循环**（不 import `dl_train.py`）重算，数值逐位一致
（`verify_repro.csv` 与上表 9 行对齐）。

### 3.2 差异来自哪里：跨门 / 曲率 / 步长 / 额外计算

判据设计（关键）：**整段 160 步的 peak 漂移指数不可用来判机制**，因为固定步数下
`η` 减半会让任务没跑完（端到端三阶系数奇偶值见 `verify_parity_scan.py`）：

| η | tanh project 端到端奇偶 | relu project 端到端奇偶 |
|---:|---:|---:|
| 0.25 | 0.9999988 | 0.9999857 |
| 0.125 | 0.9973524 | 0.9940229 |
| 0.0625 | 0.8963523 | 0.8706955 |
| 0.03125 | 0.5342587 | 0.5204475 |

所以整段 peak 对 `η` 的拟合指数 tanh≈1.16、relu≈0.56（本机 4 点拟合 1.008 / 0.374）
**是轨迹长度与固定步数预算的混合**，不是机制。机制要用**同一初始态的一步实验**。

**(A) 一步实验（同一 switch 初始态，只走一步）— `verify_first_step.csv`**

| 激活 | 方法 | `漂移/η²` @η=0.25 → 0.015625 | 指数（全 5 点 / 翻转=0 子集） |
|---|---|---|---|
| tanh | gd | 0.2131 → 3.3600（**∝η**） | 1.005 / 1.005 |
| tanh | project | **0.004979 → 0.004935（常数）** | **2.003 / 2.003** |
| relu | gd | 0.8334 → 13.256（∝η） | 1.002 / 1.002 |
| relu | project | 0.045847(η=.25，**1 次门翻转**) → 0.0110346 → … → **0.0110346**（常数） | **2.411 / 2.000** |

结论：
1. **曲率**：tanh `project` 一步漂移严格 `∝η²`（`漂移/η²` 五点常数 0.00493–0.00498，指数 2.003）
   ⇒ 平滑激活下剩余漂移是**纯二阶曲率项**，与题书 `L_oη²‖v‖²/2` 一致。
2. **跨门**：ReLU `project` 在**不翻转**的步上同样严格 `∝η²`（`漂移/η² = 0.0110346`，
   四个 η 逐位相同，指数 2.000）；而 `η=0.25` 那一步有 1 次隐元翻转，
   `漂移/η² = 0.04585` 是常数的 **4.15 倍**，把全点指数抬到 **2.411**。
   ⇒ ReLU 的额外漂移**来自跨门**（门翻转使旧雅可比不连续跳变，贡献一阶/常数型跳变），
   不是“ReLU 曲率更大”。160 步全程每步都至少 1 次翻转（gd 1092 次、project 1163 次、
   repair 1178 次翻转，`verify_l4_attrib.log` 第 (4) 节）。
   **整段轨迹上的同一 η 对比**（`verify_subnum_spot.log`，增量口径 = 漂移水平之差）：
   relu project 翻转步 vs 不翻步的单步漂移增量均值比 η=0.0625 为 **47.4×**、η=0.015625 为
   **242×**；翻转步增量标度 `p≈0.89`、不翻步 `p≈2.07`（两点估计）
   ⇒ 跨门项**不随 η² 缩**，平滑曲率项才是 η²。子代理用“漂移增量=向量差”口径得 35×/150×
   （`gate_flips_eta.csv`）与 p=0.576/2.026（5 点，`gate_flips_fit.csv`），方向与量级一致
   （其单步绝对值与我的水平差口径差约 1–2 倍）。
3. **步长**：`gd`（不投影）一步漂移 `∝η`（指数 1.005/1.002）⇒ 未保护时是一阶漂移；
   投影把它从一阶降到二阶。`max_step` 随 η 线性（`step_scan_steps.csv` 中
   `step_norm1/η ≈ 0.3518` 常数）⇒ “大步长跑飞”不是原因。
4. **额外计算**：修复组（`repair`）每步做 3 次雅可比计算（1 次更新 + 2 次最小二乘校正），
   `project`/`gd` 各 1 次（预算见 `sub-num/budget.csv`：161 / 161 / 481）。三个独立的判别实验：
   * **多走步 ≠ 有用**（`verify_subnum_spot.log`；子代理 `budget.csv` 的 `project_480`）：
     project 跑 480 步（评估数 481 = repair 的预算）峰值仍为 tanh `5.68411e-3`、relu
     `2.084e-1`（relu 仅多 5.3e-6，因漂移 160 步后已饱和）⇒ 单纯多算/多推进不能降低漂移。
   * **多算不用 ≠ 有用**：`project_waste3`（每步多 2 次丢弃的雅可比）与 project 逐位相同
     （构造性 sanity check，`budget.csv`）。
   * **多算且用于校正 = 有效**（`verify_l4_attrib.log` 第 (7) 节，去投影消融）：把 `repair` 的更新
     方向换成**未投影**的新对比梯度（仍然 2 次校正，评估数仍 481）：终点漂移 tanh `2.483e-16`、
     relu `1.066e-15`，与投影版 `repair` 的 `5.55e-17 / 1.57e-16` 同为机器精度；只有瞬态变大
     （校正前峰值 `5.678e-2` vs 投影版 `3.69e-4`，tanh 约 154 倍）。
   * 校正前漂移（`verify_repair_pre.csv`）：tanh `repair` 每步校正前峰值仅 `3.694e-4`
     （子代理 `repair_pre.csv` 校正前增量峰值 `3.69418e-4`，与 project 单步增量
     `3.68921e-4` 只差 0.13%），而 `project` 整段峰值 `5.684e-3`，比值 **15.4 ≈ √160=12.6**
     （relu：`1.077e-2` vs `2.084e-1`，比值 19.3）⇒ `project` 的漂移是**逐步二阶小漂移的累积**，
     `repair` 每步用校正**清零**了累积，所以整段只剩“一步量级”。
   ⇒ 结论要拆成三句：**（i）修复组终点优势来自“用额外评估做最小二乘校正”，不是来自投影方向
   （去投影仍到机器精度）；（ii）不是来自单纯多算/多走步（480 步 project 峰值不变）；
   （iii）投影的作用只是把步间瞬态压小约 150 倍。** 题书“查清差异来自…额外计算”一项，
   按此口径**归因成立**。

### 3.3 子代理交叉核对（`sub-num/`，独立复制 `dl_train.py` 核心，未改原脚本）

子代理 num-l4 的报告 `sub-num/NOTES.md` 与上述结论一致；本报告**以自己 `verify_*` 的数字为准**，
下列是它的独立复算要点（我抽查了 B2 / C2 / D2.2 三项，抽查脚本 `verify_subnum_spot.py`）：

1. **一步拟合**（`one_step_fit.csv`）：tanh project `p=2.003090`（R²=1.000000）；relu project
   全点 `p=2.4110`、翻转=0 子集 `p=2.0000`；gd 两者 `p≈1.005/1.002`。与我 `verify_first_step.csv`
   逐位一致（我也独立算得 2.003 / 2.411 / 2.000 / 1.005 / 1.002）。
2. **跨门**（`gate_flips_eta.csv` / `gate_flips_buckets.csv`）：η=0.0625 分桶 0 flips `4.13e-5`、
   1 flip `1.04e-3`、2 flips `1.34e-3`、3–5 flips `1.50e-3`、≥6 flips `1.46e-3`；翻转步/不翻步
   均值比 10.3×–150×（其“增量”取向量差，我取漂移水平之差，故单步绝对值差约 1–2 倍、
   方向一致）；翻转步增量 `∝η^0.576`、不翻步 `∝η^2.026`。定性结论与我一致（跨门项非 η²）。
3. **曲率**（`curvature_summary.csv` / `curvature_lscale.csv`）：tanh 的
   `L_emp = ‖ΔJ_o‖_F/‖δ‖` 在 η 上恒定（`0.7039–0.7196`，幂律指数 ≈0），二阶残差/上界比
   ≤ `0.21` ⇒ 平滑曲率上界完整解释 tanh 漂移。relu 的 `L_emp` 在 `131 – 2.3e6` 间无 η 无关界，
   固定 `L=0.72` 的平滑上界在个别跨门步被突破 45×–7.8e5× ⇒ **不存在 η 无关的光滑 Lipschitz 上界**，
   与 3.2 第 2 条互证。该条我未逐格复算（只抽查了趋势与量级），按“子代理数据、待复核”标注。
4. **预算/校正前漂移**（`budget.csv` / `repair_pre.csv`）：gd 161、project 161、repair 481、
   `project_waste3` 481、`project_480` 481；`project_480` 峰值仍 `5.68411e-3 / 0.208415`
   ⇒ 多走步无用；校正前增量峰值 `3.69418e-4`（tanh）与 project 单步增量 `3.68921e-4` 差 0.13%。
   我独立复算：160 步 vs 480 步 project 峰值 tanh `5.68411e-3` 完全相同、relu
   `0.20841 → 0.208415`（`verify_subnum_spot.log`）⇒ 该条成立。

> 口径提醒：子代理 `step_scan_fit.csv` 的整段指数 p=1.165/0.560 与本报告 4 点拟合 1.008/0.374
> 数值不同，但两者都只是“固定 160 步的轨迹伪影”，不能用来判机制（其 NOTES §B 亦如此说明并
> 用 `peak/Σδ²` 归一：tanh project 归一系数 `0.0425–0.0434` 在 2% 内稳定）。结论不受影响。

### 3.4 与题书数字的口径差

题书表里的 `0.005321`、`0.208410` 等是 **end_old_drift**（终点漂移），本报告同时给出
`peak_old_drift`；两个口径都已逐位复现。三方法**步数相同、计算量不同**（161 vs 161 vs 481 次
前向/雅可比评估），比较时必须记账，故修复组优势按 3.2 第 4 条归因到额外计算。

---

## 4. 未完成项 / PARTIAL / 阻塞点

1. **（第二轮已从 PARTIAL 升级为已证）L3a 一般最小范数更新**：存在唯一性、仿射结构、
   `Kᗮ` 刻画、价格取到性与不可行情形**全部已证**（见 2.5 NEW 的 13 条定理，`lean_l3a_5.log`
   退出码 0）。**只剩一项收窄的 PARTIAL**：一般奇异 `K = J_n P J_nᵀ` 下闭式
   `v* = P J_nᵀ (J_n P J_nᵀ)^{⁻¹} r` 的**等式形式**未写（投影形式 `v* = w − proj_K w` 已证，
   二维实例 `l3a_k_formula_2d` 已验）。具体缺的接口：把 `J_n P J_nᵀ : G →ₗ G` 限制到其像
   子空间并构造线性逆（`LinearMap.range` 上的 `LinearEquiv` + 有限维基构造），本版 Mathlib
   没有现成“受限映射+逆”组合引理，估计 100–200 行，本轮未做。**不用** `Matrix.pinv`（本版本
   不存在）。
2. **PARTIAL：L3a 第 3 条“最坏代价 / 随机目标均价 / 逐条单独价格”三者的完整对比**。
   已交：单目标价格（`r²/2`）、不可行目标最小残差（`≥2`）、单独可写但联合不可写。
   未做：以 `r` 所在子空间为范围的“最坏代价 vs 平均价格”显式公式（有限维小例可再加，
   本轮未做；不阻塞上述结论）。
3. **未形式化：L4“常秩/最小非零奇异值条件下何时能把切向更新修正成真实等值曲线”的
   一般定理**。已给抛物线上的精确答案（修正量唯一 = `t²`，且界 `L=2` 紧）；
   一般半径定理未证（题书列为研究问题，非交付硬指标）。
4. **未做：SGD / 动量 / Adam 分开记账、`vᵀMv` 非对角白化的通用定理**（L3b 只做了
   `f(x)=abx` 的精确代数 + 对角度量 `M=1 → M'=diag(c²,1/c²)` 的守恒；Adam 自适应状态
   ≠ 固定度量只作结论性说明，未形式化）。
5. **数值部分只做了 seed=17、宽度 12、深 1、单 η 主表 + 5 档 η 扫描**；未扫 seed 0–9、
   宽 12/48、深 1/3/8（题书 §L9 建议，非本包派工硬指标）。

---

## 5. 自检（派工 §8 清单）

- [x] `lake env lean MathlibEnv/V6/SafeUpdate.lean` 退出码 **0**（第一轮 `lean_build6.log`、第二轮 `lean_l3a_5.log` / `lean_final2.log`）。
- [x] 文件内无禁用记号（含注释，grep 0 命中）；定理名不以 `?` 结尾；docstring 在 `import` 之后。
- [x] 41 条 public 定理的 `#check` 输出与公理清单在 `check_output.txt`。
- [x] 未写别人文件、未跑 `lake build`、未 Git、未装包、未外发。
- [x] 反例给了最小见证；PARTIAL 写清了缺哪个 Mathlib 接口与所查范围。
- [x] 数值原始输出（`dl_train_raw.txt`、`verify_*.csv`、`sub-num/*.csv`）与脚本、种子一起落盘。




