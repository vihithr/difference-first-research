# R21 进度（逐组状态 / 原始量词 / 证据 / 未完成项）

**题书** [21_R7plus_全阶记忆与在线约束.md](../../../plan_v6/21_R7plus_全阶记忆与在线约束.md) · **派工** DISPATCH_R20_R21.md（`../DISPATCH_R20_R21.md`，见私有原始归档）
**执行** 2026-12-14 00:45–02:40（Asia/Shanghai）· 工作根 `<build-workspace>`
人话报告：[给人看的结果.md](给人看的结果.md)

## 0. 冻结接口（`MathlibEnv/V6R21/Basic.lean`，编译通过，7 条定理零公理）

`Machine r`（step0/step1）、`Tmat/Pmat/Dmat`（**逐点**定义，`rfl` 可归约）、`Succ/StronglyConnected`、
`IsStationary`（行向量约定 `∑π_i P i j = π_j`）、`uVec`、`wNormSq`、`lamM`、`firstLag`；
配 `Tmat_unfold/Pmat_unfold/Dmat_unfold/uVec_unfold/wNormSq_unfold` 与 `firstLag_eq_lamM_one`。
入口 `MathlibEnv/V6R21.lean`（主代理独写）import Basic + 四个组模块。

## 1. 验收（真实命令、真实退出码）

| 检查 | 命令 | 结果 |
|---|---|---|
| 全量构建 | `cd mathlib_env; lake build MathlibEnv.V6R21` | **exit 0**（18,261 jobs，日志 `entry_build2.log`） |
| 全量验收 | `python -B plan_v6/verify_lean_v6.py --r21` | **5/5 PASS，exit 0**（379 条定理，日志 `plan_v6/reports/VERIFY_R21_ROUND2.log`） |
| 重名检测 | `python -B plan_v6/detect_collisions_v6.py` | 三棵树 30 模块 / 1,888 声明 / **duplicates=0** |
| 规模（第二轮后） | — | 5 模块 / 4,925 行 / 379 条定理；公理仅 `propext/Classical.choice/Quot.sound` |

## 2. 基线（`runs/R21/baseline_r21_memory.log`，exit 0）

Černý `r=2..8` 前三阶（r=2: 2/3,2/9,2/27；r=3: 28/75,4/25,316/1875）；2/3/4 态图数 6/52/892；
max M₁=1,3/2,2；max M₂=2/9,**8/9**,**4/3**；三/四态 Pareto 前沿。

## 3. 逐组状态

| 组 | 题号 | 独占 Lean | 状态 | 关键结论 |
|---|---|---|---|---|
| finite | S1、S1b、S1c、S4+① | `V6R21/Finite.lean`（1,283 行 / 83 定理） | ✅ exit 0 | `walsh_word_product`（有限平均→矩阵乘积 $a_A=\pi D P^{m_s-m_{s-1}-1}D\cdots D P^{m_1-1}$）、`lag_one_zero_iff_permutations`（5 条环状等价）、`no_skipped_order`、`rolling_parity_requires_window`（$2^L$ 下界）、`fixed_parity_bayes_bound`（$\le1/2+1/L$）；兼维护跨组公用接口 |
| gram | S2、S2+ | `V6R21/Gram.lean`（994 行 / 77 定理） | ✅ exit 0 | `gram_split_finite`（纯组合递推）、`one_step_energy_identity`、`energy_eq_trace`、`gramMs_nonneg`、`tail_certificate`；**第二轮：`finite_parseval` + `bitExpect_pvec` + `budget_finite : ∑_{s≤L}M_s^{(L)}+U_L=r`（纯有限，无极限）** |
| cycle | S4、S4+ | `V6R21/Cerny.lean`（1,170 行 / 99 定理） | ✅ exit 0 | `cerny_reset/stationary/uVec/first_lag`（$3/(2L)$）、`cerny_partial_sum_upper`（$\forall N$）；**第二轮：`cerny_summable`、`cerny_M1_le : ∑' Λ ≤ (5L−3)/(2L²)`、`cerny_lam_tendsto_zero`（投到 ℝ）** |
| frontier | S5、S4+复核 | `V6R21/Frontier.lean`（1,394 行 / 113 定理） | ✅ exit 0 | `counter_three_m2`（$8/9$ + $C_2$ Lyapunov）、`pair_reward_step`、`window_mass_pair_sum`；**第二轮：`two_state_Ms`（∀s≥1 一般两态机）、`two_state_M2_le : M_2≤2/9`（关键：$A=d-e,C=d+e$ 两比特之差 ⇒ 九类 ⇒ $M_1\in\{0,2/3,1\}$）** |
| search | S6、S3 | —（`runs/R21/search/`） | ✅ | S6 重放：静态 $129/16>8$，在线 $256\to3520\to3840$ 得 $95/8$，恰在 R7+ 曲线；8 种列序两种在线值都在曲线；S3 上界：r=5 覆盖 106,390/106,431、r=6 覆盖 3,950,234/3,950,832；**R7+ 越界未找到** |
| audit | 量词审计 | —（`runs/R21/audit/`） | ✅ | **S4+ 量词陷阱**：允许"看状态后挑 A"时 r=3 自适应 $3/4>7/10$；固定初态 ≠ 平稳（两态 XOR $\Lambda(1)=1$ vs 0 等）；`C_all` 只能迭代不能解方程；`gram_one_step` 只是迹恒等式 |

## 4. 本轮必须写死的量词/更正

1. **$\Pr[\text{猜对}]\le1/2+1/L$ 的前提**：先指定 $A$、再看状态、每个 $A$ 可另选最优读头；
   允许"看状态后挑 $A$"时 r=3 最小反例 $((0,1),(1,2),(0,0))$ 给出 $3/4>7/10$（r=4：$79/112>9/14$）。
2. **固定初态 $\ne$ 平稳律**：两态 XOR 机 $\Lambda(1)=1$ vs $0$；三态 PERM 机 $3/2$ vs $0$；$d>1$ 时固定初态极限 $\ne\pi$。
3. **$C_{\rm all}$ 只能迭代求**（$C_0$ 迭代 $\mathcal L(C)=P^{\top}CP+D^{\top}CD$），不能解不动点方程（$\Pi$ 也是解）。
4. **`gram_one_step`/`one_step_energy_identity` 是迹恒等式**；真正的有限递推是 `gram_split_finite`。
5. **`Frontier.IsLyapunovCert` 的"行和为零"只在 d=1 等价逐类零和**。

## 5. 未完成（不许当成已证）

* ✅ 第二轮：$M_1$ 的无穷和/极限已关闭（`cerny_summable`、`cerny_M1_le`、`cerny_lam_tendsto_zero`）；最短同步词仍未证；
* ✅ 第二轮：S2+ 有限预算恒等式已关闭（`budget_finite`）；**但 $C_{\rm all}$ 与 $U$ 的 $L\to\infty$ 极限未完成**（需鞅收敛/测度论），周期 $d>1$ 类空间未完成；
* S1c 的 $M_1\ge L$ 与"最小移位器恰等于 $L$"未做；$a_A$ 的无穷过去语义只在文档；
* ✅ 第二轮：S5 两态一般 $s$ 与全局 $\max M_2\le2/9$ 已关闭（`two_state_Ms`、`two_state_M2_le`）；
  三/四态全局最大值仍是 Python 证书（6/52/892 类）；$H_{1/2}$ 定量界未 Lean；
* R7+ 对 $r\ge8$ 未证明。

## 6. 复现命令

```powershell
Set-Location <build-workspace>
$env:PATH = "<lean-bin>;$env:PATH"
$env:PYTHONUTF8 = "1"
python -B plan_v6\r21_memory.py
Set-Location lean
lake build MathlibEnv.V6R21
Set-Location <build-workspace>
python -B plan_v6\verify_lean_v6.py --r21
# 各组数值
python -B plan_v6\runs\R21\search\s6_static.py
python -B plan_v6\runs\R21\frontier\verify_own.py
python -B plan_v6\runs\R21\audit\audit1_2.py 等
```

## 7. 纪律记录

* 未修改 V6 主轮、V1–V5、Kiro 与旧验收脚本；未 git、未装包、未外发。
* 跨组接口：`Basic.lean`（主代理冻结）+ `Finite.lean`（finite 组维护），主代理把 finite 的中期接口通告转发给 gram/cycle/frontier，避免重复定义。
* 两个子代理（gram 的审计、frontier 的枚举之一）**上下文耗尽无产出**，已如实记入各组 RESULT；主代理用自写复核脚本补位。
* 验收器修过一个真 bug：`#print axioms` 公理列表过长会跨行，旧逐行正则误判；已改整段 DOTALL 正则。
