# V6 · probe（Q0a / Q0b / Q0-DL）结果

**负责人**：probe（Q0）　**日期**：2026-12-13　**工作根**：`<build-workspace>`
**独占 Lean 文件**：[Probe.lean](../../../../lean/MathlibEnv/V6/Probe.lean)（600 行，SHA256 `A7BD9F52…1995DA`）
**运行目录**：`plan_v6/runs/probe/`（本文件、`check_output.txt`、`summary_oracle_raw.txt`、`sub_dl/`、`sub_check/`、`draft/`）
**状态一句话**：Q0a 已在**有限有理门槛模型**里全部形式化（5 条主命题 + 取整/对账定理，编译退出码 0）；Q0b 纸面未形式化；Q0-DL 只交**最小版数值表**（3 权限 + 1 对照 × 2 协议 = 8 行），完整版未做。

---

## 1. Lean 有限模型（先读这一段再读定理）

题书 Q0a 的原始对象是连续 `U ~ Unif(0,1)`、`x,y ∈ [0,1]`。本包**没有引入测度论**（题书要求 ℚ + Finset），
交付的是它的**有理格点模型**；模型在 `1/N` 网格上精确再现 `summary_oracle.py` 的 Q0 数字，
但**不声称**已把连续 `[0,1]` 情形形式化（见 §7 未完成项）。

模型定义（`MathlibEnv.V6` 命名空间，以下都只在 `Probe.lean` 声明一次）：

* 分辨率 `N`（`0 < N`）；**格心门槛** `q0thr N n = (2n+1)/(2N)`，`n ∈ {0,…,N-1}`；
* 一位读数 `q0bit N x n : Bool := decide (q0thr N n ≤ x)`，即 `B_U(x)=1[x≥U]`；
  在格点 `x = a/N` 上 `q0bit N (a/N) n = decide (n < a)`（由 `q0bit_grid` 钉住，格心避开并列）；
* 概率 = 相位个数 / `N`（均匀相位）；两边独立时 = 对数 / `N²`；
* 网格差 `Δ = d/N`，`0 ≤ d ≤ N`。

---

## 2. Q0a 逐条状态（`已证`，有限模型；定理名 + 完整类型见 §3）

| 题书原始命题（原始量词） | 本包形式化 | 状态 |
|---|---|---|
| `∀ x,y∈[0,1], U~Unif(0,1)`: `Pr[B_U(x)≠B_U(y)] = |x−y|`；`E[B_U(x)−B_U(y)] = x−y` | `q0_shared_threshold_distance`：`∀ N a b, 0<N → a≤N → b≤N → (q0sharedCount N a b : ℚ)/N = |a/N − b/N|`（格点 `a/N,b/N`）；`q0_resp_mean` 给 `E[B(a/N)] = a/N`，相减即均值差 | **已证**（有限模型） |
| `m` 次独立重抽共用门槛：漏检率 `(1−Δ)^m`；频率方差 `Δ(1−Δ)/m` | `q0_iid_miss`：`(q0iidMissCount N d m : ℚ)/N^m = (1 − d/N)^m`（先证计数 `=(N−d)^m`）。方差 `Δ(1−Δ)/m` **未形式化** | 漏检率**已证**；方差未做 |
| 两边各抽各的门槛：错开率 `x+y−2xy`；`0.31` 与自身 `42.78%` | `q0_per_side_independent`：`(q0indepMismatchCount N a b : ℚ)/N² = a/N + b/N − 2(a/N)(b/N)`；`q0_per_side_independent_self`：`x=y` 时 `2x(1−x)`；`q0_per_side_self_oracle`：`N=100,a=31` 时恰 `4278/10000`；`q0_per_side_self_half`：`x=y=1/2` 时 `1/2` | **已证**（含对账值） |
| 随机平移等距尺子 `m` 把：不同次数 ∈ `{⌊mΔ⌋,⌈mΔ⌉}`，均值 `mΔ`，检出率 `min(1,mΔ)`，频率误差 `<1/m`；`34` 把必检出，`100` 把恰 `3` 次不同 | `q0_shifted_grid_floor_ceil`：`(count:ℚ) = ⌊mΔ⌋ ∨ (count:ℚ) = ⌈mΔ⌉`（`mΔ = (m*d)/N`）；`q0_shifted_grid_hit`：`q0gridHitCount m N d = min (m*d) N ∧ (…:ℚ)/N = min 1 (m*d/N)`；`q0_shifted_grid_oracle_34 : q0gridHitCount 34 100 3 = 100`；`q0_shifted_grid_oracle_100 : ∀ p : Fin 100, q0gridCount 100 100 3 p = 3`；另有 `q0_shifted_grid_two_values`（`q` 或 `q+1` 的初等版）、`q0gridCount_eq_div_of_mod_zero`（`mΔ` 整数时恰为 `mΔ`）、`q0_floor_div`/`q0_ceil_div_ne`/`q0_floor_frac`/`q0_ceil_frac` 支撑取整。**均值 `mΔ` 与频率误差 `<1/m` 未形式化** | 次数取值 `{⌊⌋,⌈⌉}` 与检出率**已证**；均值/误差界未做 |
| 共享门槛有限差分 `[B_U(x+h)−B_U(x)]/h`（`0<h≤1−x`）方差 `= 1/h−1` | `q0_finite_diff_variance`：`(Σ (q0diff …)²)/N − ((Σ q0diff …)/N)² = 1/(s/N) − 1`（模型里 `x=a/N,h=s/N,a+s≤N`，等价于 `0<h≤1−x`） | **已证** |
| （附）先丢弃再加噪的反证；固定码长 `⌈log₂(m+1)⌉` 等 | 未形式化 | 未做 |

**编译/公理**：`lake env lean MathlibEnv/V6/Probe.lean` 退出码 **0**；`#print axioms` 对全部主定理输出
`[propext, Classical.choice, Quot.sound]`（`check_output.txt` 第 67–74 行），无其它公理；
文件内无禁用词（`sorry/admit/axiom/native_decide/unsafe/implemented_by/extern` 全无匹配）。
主代理还需在 `MathlibEnv/V6.lean` 加一行 `import MathlibEnv.V6.Probe`（入口由主代理写，本包未动）。

---

## 3. 定理全名 + 完整类型（`#check` 原文，`check_output.txt`）

```lean
MathlibEnv.V6.q0thr (N n : ℕ) : ℚ
MathlibEnv.V6.q0bit (N : ℕ) (x : ℚ) (n : ℕ) : Bool
MathlibEnv.V6.q0resp (N : ℕ) (x : ℚ) (n : ℕ) : ℚ
MathlibEnv.V6.q0sharedCount (N a b : ℕ) : ℕ
MathlibEnv.V6.q0iidMissCount (N d m : ℕ) : ℕ
MathlibEnv.V6.q0indepMismatchCount (N a b : ℕ) : ℕ
MathlibEnv.V6.q0gridCount (m N d p : ℕ) : ℕ
MathlibEnv.V6.q0gridHitCount (m N d : ℕ) : ℕ
MathlibEnv.V6.q0diff (N a s n : ℕ) : ℚ
MathlibEnv.V6.q0bit_grid (N a : ℕ) (hN : 0 < N) (n : ℕ) :
  q0bit N (↑a / ↑N) n = decide (n < a)
MathlibEnv.V6.q0resp_grid (N a : ℕ) (hN : 0 < N) (n : ℕ) :
  q0resp N (↑a / ↑N) n = if n < a then 1 else 0
MathlibEnv.V6.q0_resp_mean (N a : ℕ) (hN : 0 < N) (ha : a ≤ N) :
  (∑ n ∈ Finset.range N, q0resp N (↑a / ↑N) n) / ↑N = ↑a / ↑N
MathlibEnv.V6.q0sharedCount_eq (N a b : ℕ) (ha : a ≤ N) (hb : b ≤ N) :
  q0sharedCount N a b = max a b - min a b
MathlibEnv.V6.q0_shared_threshold_distance (N a b : ℕ) (hN : 0 < N) (ha : a ≤ N) (hb : b ≤ N) :
  ↑(q0sharedCount N a b) / ↑N = |↑a / ↑N - ↑b / ↑N|
MathlibEnv.V6.q0iidMissCount_eq (N d m : ℕ) (_hd : d ≤ N) :
  q0iidMissCount N d m = (N - d) ^ m
MathlibEnv.V6.q0_iid_miss (N d m : ℕ) (hN : 0 < N) (hd : d ≤ N) :
  ↑(q0iidMissCount N d m) / ↑N ^ m = (1 - ↑d / ↑N) ^ m
MathlibEnv.V6.q0_range_filter_lt (N a : ℕ) (_ha : a ≤ N) :
  {n ∈ Finset.range N | n < a} = Finset.range a
MathlibEnv.V6.q0_range_filter_not_lt (N a : ℕ) (_ha : a ≤ N) :
  {n ∈ Finset.range N | ¬n < a} = Finset.Ico a N
MathlibEnv.V6.q0indepMismatchCount_eq (N a b : ℕ) (ha : a ≤ N) (hb : b ≤ N) :
  q0indepMismatchCount N a b = a * (N - b) + (N - a) * b
MathlibEnv.V6.q0_per_side_independent (N a b : ℕ) (hN : 0 < N) (ha : a ≤ N) (hb : b ≤ N) :
  ↑(q0indepMismatchCount N a b) / ↑N ^ 2 = ↑a / ↑N + ↑b / ↑N - 2 * (↑a / ↑N) * (↑b / ↑N)
MathlibEnv.V6.q0_per_side_independent_self (N a : ℕ) (hN : 0 < N) (ha : a ≤ N) :
  ↑(q0indepMismatchCount N a a) / ↑N ^ 2 = 2 * (↑a / ↑N) * (1 - ↑a / ↑N)
MathlibEnv.V6.q0_per_side_self_oracle :
  ↑(q0indepMismatchCount 100 31 31) / 100 ^ 2 = 4278 / 10000
MathlibEnv.V6.q0_per_side_self_half :
  ↑(q0indepMismatchCount 100 50 50) / 100 ^ 2 = 1 / 2
MathlibEnv.V6.q0_shifted_grid_two_values (m N d : ℕ) (hN : 0 < N) (hd : d ≤ N) (p : ℕ) (_hp : p < N) :
  q0gridCount m N d p = m * d / N ∨ q0gridCount m N d p = m * d / N + 1
MathlibEnv.V6.q0grid_hit_char (m N d : ℕ) (hm : 0 < m) (p : ℕ) (_hp : p < N) :
  0 < q0gridCount m N d p ↔ p + 1 ≤ m * d
MathlibEnv.V6.q0_shifted_grid_hit (m N d : ℕ) (hm : 0 < m) (hN : 0 < N) (_hd : d ≤ N) :
  q0gridHitCount m N d = min (m * d) N
    ∧ ↑(q0gridHitCount m N d) / ↑N = min 1 (↑m * ↑d / ↑N)
MathlibEnv.V6.q0_shifted_grid_oracle_34 : q0gridHitCount 34 100 3 = 100
MathlibEnv.V6.q0_shifted_grid_oracle_100 (p : Fin 100) :
  q0gridCount 100 100 3 ↑p = 3
MathlibEnv.V6.q0diff_val (N a s n : ℕ) (hN : 0 < N) :
  q0diff N a s n = if a ≤ n ∧ n < a + s then 1 / (↑s / ↑N) else 0
MathlibEnv.V6.q0diff_sq_val (N a s n : ℕ) (hN : 0 < N) :
  q0diff N a s n ^ 2 = if a ≤ n ∧ n < a + s then (1 / (↑s / ↑N)) ^ 2 else 0
MathlibEnv.V6.q0diff_filter_set (N a s : ℕ) (ha : a + s ≤ N) :
  {n ∈ Finset.range N | a ≤ n ∧ n < a + s} = Finset.Ico a (a + s)
MathlibEnv.V6.q0diff_sum (N a s : ℕ) (hN : 0 < N) (hs : 0 < s) (ha : a + s ≤ N) :
  ∑ n ∈ Finset.range N, q0diff N a s n = ↑s * (1 / (↑s / ↑N))
MathlibEnv.V6.q0diff_sq_sum (N a s : ℕ) (hN : 0 < N) (hs : 0 < s) (ha : a + s ≤ N) :
  ∑ n ∈ Finset.range N, q0diff N a s n ^ 2 = ↑s * (1 / (↑s / ↑N)) ^ 2
MathlibEnv.V6.q0_finite_diff_variance (N a s : ℕ) (hN : 0 < N) (hs : 0 < s) (ha : a + s ≤ N) :
  (∑ n ∈ Finset.range N, q0diff N a s n ^ 2) / ↑N
    - ((∑ n ∈ Finset.range N, q0diff N a s n) / ↑N) ^ 2 = 1 / (↑s / ↑N) - 1
MathlibEnv.V6.q0_floor_div (a N : ℕ) (hN : 0 < N) : ↑(a / N) = ↑⌊↑a / ↑N⌋₊
MathlibEnv.V6.q0_div_decomp (a N : ℕ) (hN : 0 < N) : ↑a / ↑N = ↑(a / N) + ↑(a % N) / ↑N
MathlibEnv.V6.q0_ceil_div_ne (a N : ℕ) (hN : 0 < N) (hr : a % N ≠ 0) : ⌈↑a / ↑N⌉₊ = a / N + 1
MathlibEnv.V6.q0_ceil_nat (q : ℕ) : ⌈↑q⌉₊ = q
MathlibEnv.V6.q0gridCount_ge_div (m N d p : ℕ) (hN : 0 < N) (hd : d ≤ N) (_hp : p < N) :
  m * d / N ≤ q0gridCount m N d p
MathlibEnv.V6.q0gridCount_le_div_of_mod_zero (m N d p : ℕ) (_hN : 0 < N) (hmod : m * d % N = 0) :
  q0gridCount m N d p ≤ m * d / N
MathlibEnv.V6.q0gridCount_eq_div_of_mod_zero (m N d p : ℕ) (hN : 0 < N) (hd : d ≤ N) (hp : p < N)
  (hmod : m * d % N = 0) : q0gridCount m N d p = m * d / N
MathlibEnv.V6.q0_floor_frac (m N d : ℕ) (hN : 0 < N) : ↑(m * d / N) = ↑⌊↑m * ↑d / ↑N⌋₊
MathlibEnv.V6.q0_ceil_frac (m N d : ℕ) (hN : 0 < N) (hr : m * d % N ≠ 0) :
  ↑(m * d / N + 1) = ↑⌈↑m * ↑d / ↑N⌉₊
MathlibEnv.V6.q0_shifted_grid_floor_ceil (m N d : ℕ) (hN : 0 < N) (hd : d ≤ N) (p : ℕ) (hp : p < N) :
  ↑(q0gridCount m N d p) = ↑⌊↑m * ↑d / ↑N⌋₊ ∨ ↑(q0gridCount m N d p) = ↑⌈↑m * ↑d / ↑N⌉₊
```

（注：`_hd/_ha/_hp/_hN` 是显式但未被显式引用的假设，保留在签名里以贴合模型前提，不影响定理内容。）

`Probe.lean` 里的 `q0iidMissCount` 用 `Fintype.piFinset` 建 `m` 次独立重抽的乘积空间（`Fin m → ℕ`），
`q0indepMismatchCount` 用 `range N ×ˢ range N` 建两边独立空间，`q0gridCount`/`q0gridHitCount`
是平移尺子的逐相位命中数与检出相位数；全部计数用 `Finset.card`/`Finset.sum`，没有测度论。

---

## 4. Q0b（纸面，未形式化）

题书 Q0b 要求：对标量取不同门槛分布得 `|F(x)−F(y)|`；一般有限标签用二元探针的错开概率得切割距离的混合
（接 17 号 C）；允许常值探针时保留零贡献质量；在关键对权重/禁止误分等价类/探针菜单下比较
独立抽样、共享偏移、固定覆盖、训练学出菜单的最少位数；并指出 `Ax=Ax'` 时换门槛分不开。
**状态：纸面**。本包未写 Q0b 的 Lean 定理，也未做 Q0b 的枚举数值；只把 Q0b 会复用的“门槛-错开”语言在
Q0a 里钉成精确引理，供 summary/cut 线引用（若主代理需要，可在下一轮把 `|F(x)−F(y)|` 的有限分布版本形式化）。
**未完成原因**：优先级给了 Q0a 与 Q0-DL；Q0b 的“最少位数 + 权重/菜单优化”需要先与 17 号 C 线对齐切割距离
的混合权重定义，属跨包接口，未在本轮单方面假设。

---

## 5. Q0-DL 最小版（NumPy CPU，8 行全表）

**同一层**：`dl_train.py` 的 seed=17 tanh 预训练层（复刻核对通过：`check_jac` PASS，
`old_goal_norm = 2.048e-15`，`θ` 范数 `3.898`，与 `dl_train.py` 一致）。
标量读数 `f(x)=a(x)@w[:,4]`，按训练集（8 点）冻结量程 `lo=-1.310493289…, hi=2.044727093…`，
归一化 `g∈[0,1]`，`truncation_rate=0`；另报 4+4 参考截断率 0.75/0.50（合并 0.625）。
真值：28 个无序对的 `Δ=|g(x)−g(y)|`（均值 0.398502），56 个有序对方向标签；`Δ<0.1` 的 6 对，最小对 `(1,6)`，`Δ=0.013346`。
**指标**：每个 (方法, 协议) 跑 32 个独立蒙特卡洛重复（`default_rng(2026+rep)`），报均值±std。
**协议**：`P1 = 固定比较次数 m=16`；`P2 = 固定最终码长 1 bit/点（m=1）`。

| 方法（权限） | 协议 | 差异误差 mae | 方向误分率 | 小差检出率 |
|---|---|---|---|---|
| `retain_response`（先保留响应再统计，共用门槛） | P1/m16 | **0.074524 ± 0.030982** | **0.049665 ± 0.025145** | 0.562500 |
| `retain_response` | P2/1bit | 0.340430 ± 0.037198 | 0.279576 ± 0.063921 | 0.072917 |
| `average_then_quantize`（先平均后量化） | P1/m16 | 0.371968 ± 0.042826 | 0.236049 ± 0.024313 | 0.296875 |
| `average_then_quantize` | P2/1bit | 0.422918 ± 0.054345 | 0.287946 ± 0.055319 | 0.463542 |
| `train_noise_only`（只在训练注噪，确定性部署） | P1/m16 | 0.308702 | 0.232143 | 0.000000 |
| `train_noise_only` | P2/1bit | 0.308702 | 0.232143 | 0.000000 |
| `post_quantize_jitter`（固定量化后才抖动，对照） | P1/m16 | 0.224916 ± 0.015608 | 0.223214 ± 0.067733 | 0.973958 |
| `post_quantize_jitter` | P2/1bit | 0.390769 ± 0.071111 | 0.300223 ± 0.063084 | 0.171875 |

原始 CSV / JSON / 全 stdout：`sub_dl/q0_dl_table.csv`、`sub_dl/q0_dl_raw.json`（含每重复原始指标）、
`sub_dl/q0_dl_stdout.txt`、协议说明 `sub_dl/README_dl.md`、脚本 `sub_dl/q0_dl_probe.py`。
`train_noise_only` 的重训层（隐层输入加 `N(0,0.25²)`，seed 1701，其余不变）`old_goal_norm = 8.978e-02`
（噪声使重训不再精确拟合旧对比，已如实记录），`θ_T` 相对差 0.292816。
**结论（精确数字）**：保留共用门槛响应再统计在 P1/m16 下把 Δ 误差压到 **0.074524**、方向误分 **4.97%**，
约为“先平均后量化”（0.371968 / 23.6%）的五分之一、训练注噪（0.308702 / 23.2%）的四分之一；
但固定 1 bit 码长（P2）时该优势显著缩小（mae 0.340430）。
**与题书完整 Q0-DL 的差距**：题书还要求“四类门槛分别施加 + 固定量化后才抖动的对照”、
`L4` 同一层的截断率按训练/测试分离、梯度估计偏差、固定比较次数与固定码长**分别**做、
离散部署成绩与“样本导数几乎处处为零 vs `dE B_U/dx=1` 不可交换”的解释；
本包只做了 3 权限 + 1 对照 × 2 协议的最小表，梯度偏差与四类门槛未做。

---

## 6. 数值复跑与独立核对

1. `summary_oracle.py` 复跑（`summary_oracle_raw.txt`，退出码 0），Q0 行：
   `m=1/10/33/34/100` 的 iid 检出率分别 0.030000 / 0.262576 / 0.634012 / **0.644991** / 0.952447；
   平移尺检出率 3/100、3/10、99/100、**1（m=34 必检出）**、1，`m=100` 时 `mismatches=[3]`（恰 3 次不同）。
   与题书给的三个数完全一致。
2. `sub_check/`（纯 `Fraction` 精确穷举，我独立复跑，两次 SHA256 相同、退出码 0）：
   C1 共享距离 2108 组、C2 iid 漏检 311 组、C3 平移尺 1680 组、C4 两边独立 818 组、
   C5 有限差分方差 363 组全部 PASS，共 20388 条断言、无反例（C6 空）。
   其中 `1−(97/100)^34 = 0.6449913254595652`、`q0indepMismatchCount 100 31 31 = 4278`、
   `m=34` 时逐相位计数 `∈{1,2}` 且检出率 1、`m=100` 时每相位恰 3 —— 与 Lean 定理逐条对齐。
3. `sub_dl/` 我独立复跑（两次 SHA256 全部相同、退出码 0），并用独立脚本从 `dl_train.py` 重建层核对
   `θ 范数 3.8979989…`、`old_goal_norm 2.048e-15`、`f/g/lo/hi` 全字段一致；
   又从 `q0_dl_raw.json` 的每重复指标重算 8 行 CSV 的 mae / direction_error，与 CSV 完全一致（8/8）。

---

## 7. 未完成项与阻塞

| 未完成 | 原因/阻塞 | 下轮起点 |
|---|---|---|
| 连续 `[0,1]` / `U~Unif(0,1)` 版本（不是格点模型） | 题书要求 ℚ+Finset，不引入测度论；连续极限需要测度/积分接口，本轮未建 | 用 `N→∞` 的格点族与 `Filter` 极限陈述“误差 ≤1/N”，或另开测度论模块 |
| iid 频率方差 `Δ(1−Δ)/m` | 优先级让给主命题；计数框架已有（`q0iidMissCount`） | 加“命中次数”的 `Finset.sum` 与方差恒等式 |
| 平移尺均值 `= mΔ`、频率误差 `<1/m` 的显式界 | 需要把逐相位计数求和；已证 `∈{⌊⌋,⌈⌉}` 与检出率，均值/误差界未做 | 由 `q0_shifted_grid_two_values` + 求和引理推 |
| Q0b 全部 | 跨包（17 号 C 切割距离混合权重）接口未定；优先级低于 Q0a/Q0-DL | 与 summary/cut 对齐 `|F(x)−F(y)|` 与混合权重后做 |
| Q0-DL 完整版（四类门槛、梯度偏差、截断率分离、固定码长/部署成绩） | 时间与优先级；本轮只交最小 8 行表 | 在 `sub_dl/q0_dl_probe.py` 上扩协议 |
| 其它小项 | “先丢弃再加噪”的反证、固定码长 `⌈log₂(m+1)⌉`、两边独立的“分别估计各自原值” | 未做 |

没有阻塞主流程的硬错误：`Probe.lean` 单文件编译通过、公理干净、禁用词干净；主代理只需在入口
`MathlibEnv/V6.lean` 加 `import MathlibEnv.V6.Probe`（入口不归本包写）。本包未跑 `lake build`、未做 Git、
未装包、未联网、未写他人文件。

---

## 8. 重放命令

```powershell
Set-Location <build-workspace>
$env:PYTHONUTF8 = "1"; $env:OPENBLAS_NUM_THREADS = "1"; $env:OMP_NUM_THREADS = "1"; $env:MKL_NUM_THREADS = "1"

# 1) Lean 单文件（在 mathlib_env 下；退出码应为 0）
Set-Location lean
$env:PATH = "<lean-bin>;$env:PATH"
lake env lean MathlibEnv/V6/Probe.lean
# #check + #print axioms 清单（临时 harness，不交付）：
lake env lean ..\plan_v6\runs\probe\draft\Probe_check.lean *> ..\plan_v6\runs\probe\check_output.txt

# 2) Q0 数值 oracle
Set-Location <build-workspace>
python -B plan_v6\summary_oracle.py *> plan_v6\runs\probe\summary_oracle_raw.txt

# 3) 模型独立精确核对（Fraction，穷举；应打印 PASS、退出码 0）
python -B plan_v6\runs\probe\sub_check\q0_model_check.py

# 4) Q0-DL 最小版 8 行表（NumPy CPU；应打印 [PASS]、退出码 0）
python -B plan_v6\runs\probe\sub_dl\q0_dl_probe.py
```

---

## 9. 自检清单（DISPATCH §8）

- [x] `lake env lean MathlibEnv/V6/Probe.lean` 退出码 0（在 `mathlib_env` 下）。
- [x] 文件里没有禁用词（含注释）；无 `private` 之外的重复声明；一个名字只在一处。
- [x] 每条 public 定理名与 `#check` 输出已记进本文件（§3）。
- [x] 没写别人的文件；没跑 `lake build`；没做 Git；没装包；没联网。
- [x] “未找到/未完成”写了范围与原因（§7）；对账数字给了原始输出（§6）。
- [x] 公理只有 `propext` / `Classical.choice` / `Quot.sound`（`check_output.txt` 第 67–74 行）。
