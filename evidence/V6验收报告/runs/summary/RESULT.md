# V6 包 `summary`（题 Q1–Q3）交付报告

- 交付 Lean 模块：`mathlib_env/MathlibEnv/V6/Summary.lean`（**只** import `MathlibEnv.V6.Core`，未改入口）
- 单文件检查（在 `lean` 下）：`lake env lean MathlibEnv/V6/Summary.lean` → **退出码 0**（无 error；只有 unused-simp / 弃用名警告）。日志：`lean_check_final.log`
- 公理：`#print axioms` 六条主定理均为 `[propext, Classical.choice, Quot.sound]`（见 `checks_with_check_commands.log` 末尾）
- 禁用词扫描：`sorry / admit / axiom / native_decide / unsafe / implemented_by / extern` 全文件 **0 命中**（含注释）
- 独占写入：本报告只写 `mathlib_env/MathlibEnv/V6/Summary.lean` 与 `plan_v6/runs/summary/**`；未跑 `lake build`、未 git、未装包、未外发

---

## 0. 逐题状态总表

| 题 | 目标 | Lean 状态 | 关键定理 |
|---|---|---|---|
| Q2-计数 | 16 个一位编码器，翻灯去重后恰 8 张 | **已证** | `q2_encoder_eight` |
| Q2-表 | 8 张表的 (H(Y\|Z), H(D\|Z)) 精确值 | **已证**（全 16 条逐项） | `q2_table` + `q2_full_* / q2_sem_*` |
| Q2-配对 | 翻灯两种代价相同 | **已证** | `q2_pair_full, q2_pair_sem, q2_pair_cost` |
| Q2-阈值 | λ₁=(a−h)/(h−b)、λ₂=(1−a)/b，用 log₂ 精确表达 | **已证** | `q2lam1, q2lam2, q2_lam1_le_ratio, q2_ratio_le_lam2, q2_lam2_le_quarter` |
| Q2-区间 | 三段最优灯表（对所有编码器） | **已证** | `q2_low_optimal, q2_mid_optimal, q2_high_optimal`，端点并列 `q2_tie_lam1, q2_tie_lam2` |
| Q3-唯一 | 支撑 ≥3 时单点熵键唯一恢复 | **已证** | `q3_unique_of_three_support` |
| Q3-碰撞 | 两点不等概率交换：q 相同、分布不同、**任意**确定性投影熵相同 | **已证** | `q3_two_point_collision_full`（含 `Hpush_two_point` 通式） |
| Q3-分类结构 | ∑q=1 或唯一过半标签折叠 | **未单独形式化**（数值全量核验成立；见 §4 未完成项） | — |
| Q1 | 联合训练损失期望超额风险 = λ₀KL(P‖q)+∑λ_j KL(P_j‖q_j) | **已证** | `q1_kl_decomposition` |

---

## 1. Q2：一位灯泡

### 1.1 模型与原始量词

四状态按 `00,01,10,11` 排，概率 `(3,1,3,1)/8`（第一位公平，第二位独立且为 1 的概率 1/4）。
编码器 `z : Bool × Bool → Bool`（看完整状态、只发一位）；`D` = 状态第二位（语义位）。
整表损失 `H(Y|Z)`，语义损失 `H(D|Z)`，目标 `cost λ z = H(Y|Z) + λ·H(D|Z)`，`λ ≥ 0`。

**定义说明（诚实标注）**：Lean 中 `H(Y|Z)` 取**链式法则形式**
`H(Y) - H(Z)`（`Z` 是 `Y` 的确定性函数），`H(D|Z)` 取 `H(D,Z) - H(Z)`；
其中所有熵都是 `-∑ p log₂ p` 的显式有限和（`Real.logb`，无浮点）。
"链式法则形式 = 逐桶条件化公式" 这一步（标准事实）**未单独形式化**（见 §4）。

### 1.2 恰 8 张（定理全名 + 完整类型）

```
q2_encoder_eight :
  Fintype.card Q2Enc = 16 ∧ Fintype.card Q2Canon = 8 ∧
    Function.Involutive q2flip ∧ (∀ z : Q2Enc, q2flip z ≠ z) ∧
    (∀ z : Q2Enc, z (false, false) = false ∨ q2flip z (false, false) = false)
```
其中 `Q2Canon = {z // z (false,false) = false}`（每个翻灯轨道恰有一个规范代表元）。

### 1.3 8 张表的精确值（`h = 2 - 3/4·L3`，`L3=log₂3, L5=log₂5, L7=log₂7`）

| 灯表（`z`，`z(00)=0`） | `H(Y\|Z)` 精确值 | `H(D\|Z)` 精确值 | 小数（sub2 复核） |
|---|---|---:|---:|
| `0000`（常 0） | `3 - 3/4·L3` = `q2HY` | `2 - 3/4·L3` = `q2HD` | 1.811278124 / 0.811278124 |
| `0001`, `0100` | `7/8·L7 - 3/4·L3` = `q2Bf` | `7/8·L7 - 3/4·L3 - 3/4` = `q2Bs` | 1.267713681 / 0.517713681 |
| `0010`, `0111` | `5/8·L5 - 3/8·L3` = `q2a` | `5/8·L5 - 3/8·L3 - 1/4` = `q2b` | 0.856844122 / 0.606844122 |
| `0011`, `0110` | `2 - 3/4·L3` = `q2h` | `2 - 3/4·L3` = `q2h` | 0.811278124 / 0.811278124 |
| `0101`（报语义位 D） | `1` | `0` | 1 / 0 |

逐项定理：`q2_full_0000, q2_sem_0000, …, q2_full_0111, q2_sem_0111`（16 条），
汇总为 `q2_table`（8 个合取）。翻灯配对：`q2_pair_full, q2_pair_sem, q2_pair_cost`。

### 1.4 临界点与三段区间（定理类型逐字）

```
q2lam1 : ℝ := (q2a - q2h) / (q2h - q2b)
q2lam2 : ℝ := (1 - q2a) / q2b

q2_low_optimal  : ∀ (lam : ℝ), 0 ≤ lam → lam ≤ q2lam1 → ∀ z : Q2Enc, q2cost lam enc0011 ≤ q2cost lam z
q2_mid_optimal  : ∀ (lam : ℝ), 0 ≤ lam → q2lam1 ≤ lam → lam ≤ q2lam2 → ∀ z : Q2Enc, q2cost lam enc0010 ≤ q2cost lam z
q2_high_optimal : ∀ (lam : ℝ), 0 ≤ lam → q2lam2 ≤ lam → ∀ z : Q2Enc, q2cost lam enc0101 ≤ q2cost lam z
q2_tie_lam1 : q2cost q2lam1 enc0011 = q2cost q2lam1 enc0010
q2_tie_lam2 : q2cost q2lam2 enc0010 = q2cost q2lam2 enc0101
```
即：`[0,λ₁]` → `0011/0110`（张量对角线，`q2_pair_0011_0110`）；`[λ₁,λ₂]` → `0010/0111`（`q2_pair_0010_0111`）；`λ₂,∞)` → `0101`。
**最优性对全部 16 个编码器**成立（先对 8 个规范代表元证明 `q2_low_canon/q2_mid_canon/q2_high_canon`，再用翻灯不变性 `q2_pair_cost` 覆盖另外 8 个）。

**数值端点**（sub2 用 Decimal 120 位独立复核，见 [sub2/REPORT.md（`sub2/REPORT.md`，见私有原始归档））：
`λ₁ = 0.222888543114618193927597724248`，`λ₂ = 0.235902224946858642581681897114`，
严格排序 `λ₁ < (1-h)/h = 0.232622906807311267617595857759 < λ₂`；
`(1-h)/h` 落在中间窗口内但被 `0010/0111` 全程压住（不改变前沿）。

**证明只用了 5 条 log₂ 有理不等式，全部给整数幂证书（精确，无浮点）**：

| Lean 引理 | 结论 | 整数幂证书 |
|---|---|---|
| `q2_L3_le` | `L3 ≤ 8/5` | `3^5 = 243 ≤ 256 = 2^8` |
| `q2_L3_ge` | `3/2 ≤ L3` | `2^3 = 8 ≤ 9 = 3^2` |
| `q2_L5_ge` | `2 ≤ L5` | `2^2 = 4 ≤ 5` |
| `q2_L5_le` | `L5 ≤ 7/3` | `5^3 = 125 ≤ 128 = 2^7` |
| `q2_L7_ge` | `11/4 ≤ L7` | `2^11 = 2048 ≤ 2401 = 7^4` |
| `q2_L7_le` | `L7 ≤ 3` | `7 < 8 = 2^3` |
| `q2_L5_tight` | `58/25 ≤ L5` | `2^58 ≤ 5^25` |
| `q2_log_cert` | `10·L5 + 3·L3 ≤ 28`（三段排序的关键；由 `5^10·3^3 ≤ 2^28`） | `263,671,875 ≤ 268,435,456` |

机制：`logb2_le_rat / rat_le_logb2 / logb2_le_nat` 把 `log₂` 的比较化为整数幂比较，
再交给 `norm_num`（**全部精确**，不依赖浮点）。

---

## 2. Q3：只保留单点二元投影熵

### 2.1 唯一恢复（已证）

```
q3_unique_of_three_support :
  ∀ {n : ℕ} {p p' : Fin n → ℝ},
    (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
    (∀ i, 0 ≤ p' i) → ∑ i, p' i = 1 →
    (∀ i, min (p i) (1 - p i) = min (p' i) (1 - p' i)) →
    3 ≤ (univ.filter (fun i => p i ≠ 0)).card → p' = p
```
含义：只给 `h₂(p_i)`（等价地 `q_i = min(p_i,1-p_i)`，标签顺序已知、方向未知）时，
**支撑 ≥3 点的分布唯一恢复**。证明用翻转集 `D = {i | p'ᵢ ≠ pᵢ}`：
`|D| = 2·∑_{i∈D} pᵢ ≤ 2`；`|D|=1` 迫使 `pᵢ=1/2`（与 `i∈D` 矛盾），
`|D|=2` 迫使 `∑_{i∈D}pᵢ=1` ⇒ 支撑 ⊆ D ⇒ 支撑 ≤2，与 ≥3 矛盾，故 `D=∅`。

### 2.2 两点交换碰撞（已证，含"任意确定性投影"）

```
Hpush_two_point (hab : a ≠ b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (f : Fin n → Z) :
  Hpush f (q3two a b t) = if f a = f b then 0 else h2 t

q3_two_point_collision_full (hab : a ≠ b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hne : t ≠ 1/2) :
  (∀ i, q3key (q3two a b t) i = q3key (q3two a b (1-t)) i) ∧
  q3two a b t ≠ q3two a b (1-t) ∧
  ∀ (Z : Type*) [Fintype Z] [DecidableEq Z] (f : Fin n → Z),
    Hpush f (q3two a b t) = Hpush f (q3two a b (1-t))
```
其中 `q3two a b t` 是"`a` 得 `t`、`b` 得 `1-t`、其余 0"的两点分布，
`Hpush f p = -∑_z q(z) log₂ q(z)`，`q(z)=∑_{i: f i = z} p i`（**求和**）。
关键通式 `Hpush_two_point`：推前熵只依赖两个质量，`= h₂(t)`；再用 `h2_one_sub` 得交换不变。
即 **任意**确定性投影（不只是单点投影）的熵完全相同 —— "标签顺序已知"救不了两点交换。

### 2.3 数值侧（sub3 独立核验；详见 `sub3/REPORT.md`）

- 主枚举：`n=3..6`、分母 `D∈{4,6,8,10,12}`，共 **15932 个分布 / 15352 个 key**（`Fraction` 精确比较）；
- 支撑 ≥3 碰撞 **0**；歧义 key **530 = 510 两点交换 + 20 点质量退化**；
- 两点交换的投影熵相等检查 **55080 次**，80 位 Decimal 下差 **精确为 0**；
- **Q3-3 字面为假**（`q=0` 有 `n` 个原像，即"单点质量无法确定标签"）：最小见证 `n=2, D=4`，
  `p=(1,0)` 与 `p'=(0,1)` 同为 `q=(0,0)`。本 Lean 文件**不声称**支撑 ≤1 的唯一性（见 §4）。

---

## 3. Q1：联合训练损失的 KL 分解

### 3.1 定理全名 + 完整类型（#check 逐字）

```
@q1_kl_decomposition :
  ∀ {Y : Type} [Fintype Y] {J : Type} [Fintype J] (A : J → Type)
    [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)] (π : ∀ j, Y → A j) (lam0 : ℝ)
    (lam : J → ℝ) (P q : Y → ℝ),
    (∀ y, 0 < P y) → (∀ y, 0 < q y) →
    ∑ y, P y * (jointLoss A π lam0 lam q y - jointLoss A π lam0 lam P y)
      = lam0 * KL P q + ∑ j, lam j * KL (pushFwd A π P j) (pushFwd A π q j)
```
其中
```
pushFwd A π w j a  = ∑ y, if π j y = a then w y else 0      -- 分组概率 = 求和（不是 logits 求和）
KL p q             = ∑ i, p i * Real.logb 2 (p i / q i)
jointLoss A π lam0 lam q y
                   = -lam0 * log₂(q y) - ∑ j, lam j * log₂(q_j(π_j y))
```
辅助定理：`pushFwd_sum`（换序）、`pushFwd_pos_of_ne_zero`、`KL_pushFwd`（投影项 KL 展开）、
`KL_own`、`KL_proj`。

### 3.2 量词与边界

- 有限标签 `Y`、有限投影族 `J`，投影可以是**不同**有限靶集（依赖类型 `A : J → Type`）；
- 假设 `P_y>0, q_y>0`（正分布；零质量/参数下确界的极限版本**未做**，见 §4）；
- 权重 `λ₀, λ_j` 在定理中是任意实数（分解对任意权重成立，最优性才需要非负）；
- 投影是**求和**得到的边缘：`q_j = (π_j)_# q`，`pushFwd` 的定义即"求和，不对 logits 求和"。

---

## 4. 未完成项 / 明确不声称的东西

1. **链式法则未形式化**：Q2 中 `H(Y|Z)` 定义为 `H(Y)-H(Z)`（`H(D|Z)` 定义为 `H(D,Z)-H(Z)`），
   没有单独证明它等于逐桶条件化公式 `∑_b W_b·H(Y|Z=b)`（标准事实，纸面）。
   8 张表的数值与 oracle 的浮点值完全吻合（0.811278/0.856844/0.606844/1 等）。
2. **Q3 分类结构未单独形式化**：即"要么 ∑qᵢ=1（p=q），要么唯一过半标签 i₀ 被折叠且
   `q_{i₀} = ∑_{i≠i₀} q_i`（严格最大）"没有独立 theorem。已证的是它的**推论**（唯一恢复），
   分类结构本身只在 sub3 的全量枚举中核验（15932 个分布 0 违例）。若需要，可下轮补成显式定理。
3. **Q3 支撑 ≤1 不声称唯一**：`q=0` 有 `n` 个原像（单点质量无法仅凭熵定标签），sub3 给出最小见证
   （`n=2, D=4`，`(1,0)` vs `(0,1)`）；本文件刻意不写"支撑 ≤1 唯一"。
4. **Q1 零质量/下确界极限版本未做**：定理要求 `P_y>0, q_y>0`。
5. **未跑 `lake build`**（按派工纪律）：`MathlibEnv/V6/Summary.lean` 的 olean 未生成，入口
   `MathlibEnv/V6.lean` 未改（由主代理串行构建并加 import）。
6. `plan_v6/runs/summary/` 下保留了若干 `probe*.lean`、`q1_part.lean`、`q3_final.lean` 等草稿
   （都在 runs 下，**不在** `MathlibEnv/V6/`，验收器不会扫到）；若主代理希望干净，可整体删除。

---

## 5. 重放命令

```powershell
Set-Location <build-workspace>
$env:PATH = "<lean-bin>;$env:PATH"
$env:PYTHONUTF8 = "1"

# 1) Lean 单文件检查（退出码 0；日志见 runs\summary\lean_check_final.log）
Set-Location lean
lake env lean MathlibEnv/V6/Summary.lean

# 2) oracle 复跑（λ=0.23 → 0010/0111；Q3 歧义键统计）
Set-Location <build-workspace>
python -B plan_v6\summary_oracle.py

# 3) 8 张表精确值（L3/L5/L7 有理组合）
python -B plan_v6\runs\summary\exact_table.py

# 4) 两个独立数值子核查
python -B plan_v6\runs\summary\sub2\q2_numeric_check.py > plan_v6\runs\summary\sub2\q2_numeric_check.log
python -B plan_v6\runs\summary\sub3\q3_check.py > plan_v6\runs\summary\sub3\run.log
```

## 6. 原始产物清单（本目录）

| 文件 | 内容 |
|---|---|
| `lean_check_final.log` | 最终 `lake env lean` 输出（217 行，全为警告；退出码 0） |
| `checks_with_check_commands.log` | 临时追加 `#check`/`#print axioms` 后的编译日志（含 12 条公开定理签名与 6 条公理依赖） |
| `oracle_rerun_1.log` | `summary_oracle.py` 复跑原始输出（`Q2 | lambda=0.23 … encoders=['0010','0111']`；`Q3 | … ambiguous keys=…`） |
| `exact_table.py` / `exact_table.log` | 8 张表按 `L3/L5/L7` 有理线性组合的精确推导与小数 |
| `sub2/` | λ₁/λ₂ 30 位、200001 点稠密扫描、28 对交点、8 条整数证书（43 PASS/0 FAIL） |
| `sub3/` | Q3 全量枚举（15932 分布）、歧义 key 统计、投影熵相等 55080 次检查 |
| `probe*.lean`, `q1_part.lean`, `q3_final.lean` | 开发期探针/草稿（可删） |

## 7. Q2 oracle 复跑结论（原文摘要）

```
Q2 | lambda=0.00000000: optimum=0.81127812 bits, encoders=['0011', '0110']
Q2 | lambda=0.22288854: optimum=0.99210272 bits, encoders=['0010', '0011', '0110', '0111']
Q2 | lambda=0.23000000: optimum=0.99641827 bits, encoders=['0010', '0111']
Q2 | lambda=0.23590222: optimum=1.00000000 bits, encoders=['0010', '0101', '0111']
Q2 | lambda=1.00000000: optimum=1.00000000 bits, encoders=['0101']
Q3 | n=3 denominator=4: ambiguous keys=4, all support <=2
...
V6 SUMMARY CHECKS PASSED
```
