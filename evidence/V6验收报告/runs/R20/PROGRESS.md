# R20 进度（逐组状态 / 原始量词 / 证据 / 未完成项）

**题书** [20_V6_预测逼近与结构刚性.md](../../../plan_v6/20_V6_预测逼近与结构刚性.md) · **派工** DISPATCH_R20_R21.md（`../DISPATCH_R20_R21.md`，见私有原始归档）
**执行** 2026-12-14 00:45–02:40（Asia/Shanghai）· 工作根 `<build-workspace>` · Lean 4.36.0 + Mathlib v4.36.0
人话报告：[给人看的结果.md](给人看的结果.md)

## 0. 验收（真实命令、真实退出码）

| 检查 | 命令 | 结果 |
|---|---|---|
| 全量构建 | `cd mathlib_env; lake build MathlibEnv.V6R20` | **exit 0**（18,259 jobs，日志 `entry_build.log`） |
| 全量验收 | `python -B plan_v6/verify_lean_v6.py --r20` | **4/4 PASS，exit 0**（173 条定理，日志 `plan_v6/reports/VERIFY_R20_ROUND2.log`） |
| 重名检测 | `python -B plan_v6/detect_collisions_v6.py` | 三棵树 30 模块 / 1,888 声明 / **duplicates=0** |
| 规模（第二轮后） | — | 4 模块 / 3,128 行 / 173 条定理；公理仅 `propext/Classical.choice/Quot.sound` |

入口 `MathlibEnv/V6R20.lean`（主代理独写）import Grid / GridRigid / Cover / Lag。
期望清单 `plan_v6/expected_modules_v6r20.txt`。

## 1. 基线（`runs/R20/baseline_predictive_oracle.log`，exit 0）

R3 九档五态；`(3,3,w=1,1)`→4 态、`(4,3,w=1,1)`→6 态；33 组闭覆盖；R6 有符号矩 −1/14,1/28,−1/56,1/112；
R7 前 32 项单图最大和 r=2,3,4 → 1, 3/2, 2。

## 2. 逐组状态

| 组 | 题号 | 独占 Lean | 状态 | 关键结论 |
|---|---|---|---|---|
| grid-r3 | R3 | `V6R20/Grid.lean`（317 行 / 16 定理） | ✅ exit 0 | 快照下界 `n ≤ k(w+1)`、在线下界 `K ≤ m`、在线上界（四边界）、固定分组下界 `n ≤ m`（`w<n−1`）；价 `C_snap=⌈n/(w+1)⌉、C_on=n−w、C_hom=n` |
| grid-r4 | R4 | `V6R20/GridRigid.lean`（1,212 行 / 50 定理） | ✅ exit 0 | **乘积下界** `∏K_i ≤ |Q|`（学生任意）；目标可达（步数 ≤∑(n_i−1)）；取等时 r 单射；**第二轮补证：取等图刚性完整关闭**（s 对偶、s=r、每步只动一维精确 ±1、`grid_equality_rigid` 图同构） |
| cover | R1–R2、R8 | `V6R20/Cover.lean`（957 行 / 74 定理） | ✅ exit 0 | `2ε<γ` ⇒ 唯一结构满射；`2ε=γ` 精确失效（读数 1/4,3/4 学生恒报 1/2，误差恰 γ/2）；闭覆盖块数 = 在线价；`C_snap≤C_on≤C_hom`；R8 指数界（Pinsker 显式假设） |
| lag | R5–R6 | `V6R20/Lag.lean`（642 行 / 33 定理） | ✅ exit 0 | `lag_separator`（在线 + 全历史 <η ⇒ 2^m 态）；`synchronizes_by_card_pred`；两态奇偶机有符号矩有限窗口精确式 + 余项界（c=3/4 → −1/14,…） |
| stress | R3+/R4+ | —（`runs/R20/stress/`） | ✅ | **R3+ 猜测变定理**：任意实数读数表整体约化到单调情形（合并引理；9,268 实例 0 反例）；R4+ d=1,e=1 全部 ε-好学生恰 K+13 个、max min_bad=1；d=2,(2,2) 直方图 {0:144,1:48,2:4}；**无越界** |
| memory | R7–R7+ | —（`runs/R20/memory/`） | ✅ | **R7+ 在 r≤7 精确成立**：r=5,6,7 全枚举 106,431 / 3,950,832 / 172,325,014 张，max = 9/4, 5/2, 11/4；两态解析 `2^{1−2m}`；ρ_r = c_{r−1}/2（r≤6）；r≥8 无越界但未证 |
| neural | R9 | —（`runs/R20/neural/`） | ✅ | R9b：四态表 4^8 穷举 0 通过、四态最优 1/4；五态唯一根化图=窗口计数器；预算律 `min d∞=(9−r)/20`；训练臂：最坏反例 10/10 学到、自然/均衡 CE 0/10（分布错位机制已定位）；R9a：层 0 末尾 y 探针 1.0000 bit，verb patch 0 flip（可读≠在用） |

## 3. 本轮对题书/派工的更正

1. **R3+ 不是猜测而是定理**（stress）：任意实数读数表约化到单调表，在线价仍 $n-w_{\text{new}}$；
2. **派工说明里 R6 有限和余项有笔误**（lag 组）：应含 $(-c)^{N-m+1}$，本组 Lean 已用正确式；
3. **本机 Lean 不支持 `∑ x in s` 写法**（lag 组实测）——已记入机械坑清单 G 节。

## 4. 未完成（第二轮补证后；不许当成已证）

* ~~**R4 取等图刚性**只到"$r$ 双射"~~ ✅ **第二轮补证已关闭**（`grid_equality_s_eq_r`、`grid_step_rigid_*`、`grid_equality_rigid`）；
* R3 的 $\lceil n/(w+1)\rceil$ 整数除法改写与顺序分组构造为纸面；$C_{\hom}=1$（$w=n-1$）一支未做；
  R3 上界为证书形式，未写"任意词归纳到初态"的词级包装；
* R4+ 的 $e\ge2$、$d=1,K=6$、$d=2,|Q|\ge6$ 未做；
* R5 的 `r5_one_shot`、R6 的 `r6_threshold_m_plus_one` Lean 化未做（缺熵/log）；R6 第二类概率空间未建；
* R8 的"最短到达词 ≤ nr−1 + 二元 Pinsker"为**显式假设**，未机检；
* R7+ 对 $r\ge8$ 未证明（只有结构化族、随机与爬山证据）；
* R9a 逐层/多头扫描、r≥7 态穷举未做。

## 5. 复现命令

```powershell
Set-Location <build-workspace>
$env:PATH = "<lean-bin>;$env:PATH"
$env:PYTHONUTF8 = "1"
python -B plan_v6\predictive_oracle.py
Set-Location lean
lake build MathlibEnv.V6R20
Set-Location <build-workspace>
python -B plan_v6\verify_lean_v6.py --r20
python -B plan_v6\detect_collisions_v6.py
# 各组数值
python -B plan_v6\runs\R20\stress\check_all.py
python -B plan_v6\runs\R20\memory\...（见该组 RESULT §6）
python -B plan_v6\runs\R20\neural\r9b_search.py 等（见该组 RESULT）
```

## 6. 纪律记录

* 未修改 V6 主轮、V1–V5、Kiro 与旧验收脚本；未 git、未装包、未外发。
* 各组只写自己目录与指定 Lean 文件；R20 无共享 Lean 底座（题书允许独立实现）。
* 构建事故：主代理 `lake build` 与验收器内部 `lake build` 并发时曾报 `failed to read ...olean.private`（瞬时），串行重跑即 exit 0。
* `r20-grid` 首个子代理**上下文耗尽无产出**，已拆成 grid-r3 / grid-r4 两个窄任务重派（README 只看指定行区间），两个都完成。
