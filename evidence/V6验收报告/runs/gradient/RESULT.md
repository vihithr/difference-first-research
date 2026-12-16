# V6 · gradient 包（L5–L6）交付报告

**工作根** `<build-workspace>`；Lean 工程 `lean`（Lean 4.36.0 + Mathlib v4.36.0）。
**独占 Lean 文件**：`mathlib_env/MathlibEnv/V6/GradMoments.lean`（唯一交付模块，1382 行）。
**运行目录**：`plan_v6/runs/gradient/`（本文件所在目录）。

---

## 0　一句话结论

* L5 的两个世界（`Y = χ_[n](X)` vs 公平符号）在**整张总体损失曲面**上相同（精确有限和证明），
  但 `θ = 0` 处的**随机梯度矩**在阶数 `k_* = min{k 奇 : k r ≥ n}` 处分开；三位一阶即 `k_* = 3`，
  三阶矩差**恰为 `-1/8`**。
* L6：把第三坐标权重设为 `ln 3`，`tanh(a/2)` 精确退化成有理量 `χ_3/2`（超越部分被隔离成一个
  独立引理），两坐标 `{0},{1}` 的二阶**协方差差恰为 `-1/4`**（`b = 1`）；有放回 `b` 个样本的
  批均值协方差差为 **`-1/(4b)`**（一般 `b`，Lean 已证）。
* 未做（不在本轮交付清单）：L5c（批次 `b^{1-k_*}` 倍）、L6a（锋利上界）、去偏置变体。

**编译状态**：`lake env lean MathlibEnv/V6/GradMoments.lean` 在 `mathlib_env` 下**退出码 0**
（日志 `logs/final_check3.log`；含批次章节的版本为 `logs/final_check2.log`）；文件内无任何禁用词
（`sorry/admit/axiom/native_decide/unsafe/implemented_by/extern` 均无匹配）。
**公理审计**：35 条 public 定理的 `#print axioms` 全部只有
`[propext, Classical.choice, Quot.sound]`，输出全文见 `checks_out2.txt`（生成器 `draft/mkcheck.py`）。

---

## 1　逐条状态

| 题 | 内容 | 状态 | Lean 定理 |
|---|---|---|---|
| L5a | 允许打分与全奇偶正交（一般 `n`、`r < n`） | **已证** | `l5_population_loss_orthogonal` |
| L5a | 两世界总体损失逐参数相同（实数 `ln(1+e^{-Ya})`） | **已证** | `l5_population_loss_equal` |
| L5b | `θ = 0` 处 `g_J = -Y χ_J / 2` | **已证** | `gradTau_zero` |
| L5b | `k` 阶矩差：偶阶为 0；奇阶当且仅当对称差为全集，值 `-2^{-k}` | **已证** | `l5_moment_gap` |
| L5b | 存在可见指标族 ⟺ `k` 奇且 `k r ≥ n` | **已证** | `l5_visible_iff` |
| L5b | `k_* = min{k 奇 : k r ≥ n}` 的 `k_*` 形式判据与最小性 | **已证** | `l5_first_visible_order`、`kStar_spec` |
| L5b | `k_*` 以下全不可见、`k_*` 处恰取 `-2^{-k_*}` | **已证** | `l5_invisible_below`、`l5_visible_at_kStar` |
| L5b | 三位一阶 `k_* = 3`（且 1、2 阶全零） | **已证** | `kStar_three_one`、`l5_first_visible_order_three` |
| L5b | 三阶矩差 `= -1/8`（三位、`r=1`、三坐标各取一次） | **已证** | `l5_third_gap` |
| L6 | `tanh(ln 3 / 2) = 1/2`（超越部分，唯一一处） | **已证**（非假设） | `tanh_ln3_half` |
| L6 | `tanh((ln 3·χ_i)/2) = χ_i/2`（把超越量换成正有理量） | **已证** | `probeTau_eq_tanh` |
| L6 | 任意 `τ`、任意 `J,K` 的二阶矩差与均值差公式 | **已证** | `secondGrad_gap`、`meanGrad_gap` |
| L6 | 探针下二阶矩差一般公式（条件 `J⊕K = [n]⊕{i}`） | **已证** | `l6_second_gap_probe` |
| L6 | 三位、`ln3` 探针、`{0},{1}` 的二阶**协方差**差 `= -1/4`（`b=1`） | **已证** | `l6_covariance_gap` |
| L6 | 有放回 `b` 批均值协方差差 `= -1/(4b)`（一般 `b ≥ 1`） | **已证** | `l6_covariance_gap_batch`（经 `batchSecond_gap`） |
| L5c | 有放回 `b` 批次：`k_*` 阶差为单样本的 `b^{1-k_*}` 倍 | **未做**（不在本轮交付清单内） | —— |
| L6a | `r=1, n≥3` 锋利上界候选（交错二项式） | **未做**（不在本轮交付清单内） | —— |

数值侧（§4）复跑的 `dl_oracle.py` / `dl_train.py` 与题书基线逐位一致。

---

## 2　原始量词（逐条，来自题书 §L5/§L6）

* **L5a（总体盲区）**：`X` 均匀于 `{±1}^n`；P：`Y = χ_[n](X)`，Q：`Y` 独立公平符号。取 `1 ≤ r < n`，
  `φ = (χ_J)_{|J| ≤ r}` 含常数，`a = θ·φ`，`ℓ = ln(1+e^{-Ya})`。**对任意允许的 `a`，两世界对每个参数值
  有相同总体损失**（本模块证：`∑_x χ_[n](x)·a(x) = 0`，并给出实数损失等式）。
* **L5b（随机梯度没有失明）**：`θ = 0` 处 `g_J = -Yχ_J/2`；`k` 阶矩（允许同一随机梯度向量内坐标重复）
  两世界之差**非零当且仅当 `k` 奇且所取子集的对称差为全集**；第一个可见阶数
  `k_* = min{k ≥ 1 : k 奇 ∧ k r ≥ n}`；每个命中矩的差为 `-2^{-k_*}`。
* **L5b 具体值**：`n = 3, r = 1`：`k_* = 3`，三阶差 `= -1/8`。
* **L6（主动探测）**：对同一参数取两坐标 `J,K`，`Δ = P − Q`。因均值相同，二阶矩差 = 协方差差。
  三位、`r=1`、`J={1},K={2}`（0 起编号 `{0},{1}`），把第三坐标权重设为 `ln3`，则协方差差 `= -1/(4b)`；
  `b=1` 时 `-1/4`。原点三阶差是 `-1/(8b²)`（本包只证 `b=1` 的单样本三阶，批量留 L5c）。
* **批次（L5c）**：`b` 个有放回独立样本取梯度均值；`k_*` 阶差为单样本的 `b^{1-k_*}` 倍（**未做**）。

---

## 3　公开定理全名 + 完整类型（`#check` 逐字，见 `checks_out2.txt`）

```lean
@l5_population_loss_orthogonal : ∀ {n r : ℕ},
  r < n → ∀ (θ : Finset (Fin n) → ℚ), ∑ x, ↑(chi univ x) * score r θ x = 0

@l5_population_loss_equal : ∀ {n r : ℕ}, r < n → ∀ (θ : Finset (Fin n) → ℚ),
  ∑ x, logLoss ↑(chi univ x) ↑(score r θ x) =
    ∑ x, (logLoss 1 ↑(score r θ x) + logLoss (-1) ↑(score r θ x)) / 2

@gradTau_zero : ∀ {n : ℕ} (J : Finset (Fin n)) (z : Side n × Bool),
  gradTau (fun _ => 0) J z = -(↑(V4.signBit z.2)) * ↑(chi J z.1) / 2

@l5_moment_gap : ∀ {n : ℕ} (k : ℕ) (J : Fin k → Finset (Fin n)),
  gradMoment (worldP n) k J - gradMoment (worldQ n) k J =
    if Odd k then (if xorSupp J = univ then -(1 / 2) ^ k else 0) else 0

@l5_visible_iff : ∀ {n r : ℕ}, 1 ≤ r → ∀ (k : ℕ),
  (∃ J, allowedTuple r J ∧ gradMoment (worldP n) k J - gradMoment (worldQ n) k J ≠ 0) ↔
    Odd k ∧ n ≤ k * r

@l5_first_visible_order : ∀ {n r : ℕ}, 1 ≤ r → ∀ (k : ℕ),
  (∃ J, allowedTuple r J ∧ gradMoment (worldP n) k J - gradMoment (worldQ n) k J ≠ 0) ↔
    Odd k ∧ kStar n r ≤ k

@l5_invisible_below : ∀ {n r : ℕ}, 1 ≤ r → ∀ {k : ℕ}, k < kStar n r →
  ∀ (J : Fin k → Finset (Fin n)), allowedTuple r J →
    gradMoment (worldP n) k J - gradMoment (worldQ n) k J = 0

@l5_visible_at_kStar : ∀ {n r : ℕ}, 1 ≤ r → ∃ J, allowedTuple r J ∧
  gradMoment (worldP n) (kStar n r) J - gradMoment (worldQ n) (kStar n r) J = -(1 / 2) ^ kStar n r

@kStar_spec : ∀ {n r : ℕ}, 1 ≤ r →
  Odd (kStar n r) ∧ n ≤ kStar n r * r ∧ ∀ j < kStar n r, ¬(Odd j ∧ n ≤ j * r)

kStar_three_one : kStar 3 1 = 3

l5_first_visible_order_three :
  (∀ k < 3, ∀ (J : Fin k → Finset (Fin 3)), allowedTuple 1 J →
      gradMoment (worldP 3) k J - gradMoment (worldQ 3) k J = 0) ∧
  ∃ J, allowedTuple 1 J ∧
    gradMoment (worldP 3) 3 J - gradMoment (worldQ 3) 3 J = -(1 / 8)

l5_third_gap :
  (gradMoment (worldP 3) 3 (fun i => {i}) - gradMoment (worldQ 3) 3 (fun i => {i})) = -(1 / 8)

tanh_ln3_half : Real.tanh (Real.log 3 / 2) = 1 / 2

@probeTau_eq_tanh : ∀ {n : ℕ} (i : Fin n) (x : Side n),
  ↑(probeTau i x) = Real.tanh (Real.log 3 * ↑(chi {i} x) / 2)

@secondGrad_gap : ∀ {n : ℕ} (τ : Side n → ℚ) (J K : Finset (Fin n)),
  secondGrad (worldP n) τ J K - secondGrad (worldQ n) τ J K =
    -(1 / 2 ^ (n + 1)) * ∑ x, ↑(chi univ x) * (τ x * ↑(chi (xorPair J K) x))

@meanGrad_gap : ∀ {n : ℕ} (τ : Side n → ℚ) (J : Finset (Fin n)),
  meanGrad (worldP n) τ J - meanGrad (worldQ n) τ J =
    -(1 / 2 ^ (n + 1)) * ∑ x, ↑(chi univ x) * ↑(chi J x)

@l6_second_gap_probe : ∀ {n : ℕ} (i : Fin n) (J K : Finset (Fin n)),
  secondGrad (worldP n) (probeTau i) J K - secondGrad (worldQ n) (probeTau i) J K =
    -(1 / 2 ^ (n + 2)) * (if xorPair univ {i} = xorPair J K then 2 ^ n else 0)

l6_covariance_gap :
  covGrad (worldP 3) (probeTau 2) {0} {1} - covGrad (worldQ 3) (probeTau 2) {0} {1} = -(1 / 4)

@batchSecond_gap : ∀ {n : ℕ} (τ : Side n → ℚ) (b : ℕ), 0 < b →
  ∀ (J K : Finset (Fin n)),
    meanGrad (worldP n) τ J * meanGrad (worldP n) τ K =
        meanGrad (worldQ n) τ J * meanGrad (worldQ n) τ K →
      batchSecond (worldP n) b τ J K - batchSecond (worldQ n) b τ J K =
        (1 / ↑b) * (secondGrad (worldP n) τ J K - secondGrad (worldQ n) τ J K)

l6_covariance_gap_batch : ∀ (b : ℕ), 0 < b →
  (batchSecond (worldP 3) b (probeTau 2) {0} {1} -
      meanGrad (worldP 3) (probeTau 2) {0} * meanGrad (worldP 3) (probeTau 2) {1}) -
    (batchSecond (worldQ 3) b (probeTau 2) {0} {1} -
      meanGrad (worldQ 3) (probeTau 2) {0} * meanGrad (worldQ 3) (probeTau 2) {1}) =
    -(1 / (4 * ↑b))

@exists_cover : ∀ {n r k : ℕ}, 0 < r → 0 < k → n ≤ k * r →
  ∃ J : Fin k → Finset (Fin n), (∀ i, #(J i) ≤ r) ∧ xorSupp J = univ

@batch_diag : ∀ {n b : ℕ} (w : Side n × Bool → ℚ), (∑ a, w a = 1) → ∀ (F G : Side n × Bool → ℚ)
  (p : Fin b), ∑ z, (∏ i, w (z i)) * (F (z p) * G (z p)) = ∑ a, w a * F a * G a

@batch_offdiag : ∀ {n b : ℕ} (w : Side n × Bool → ℚ), (∑ a, w a = 1) → ∀ (F G : Side n × Bool → ℚ)
  {p q : Fin b}, p ≠ q →
    ∑ z, (∏ i, w (z i)) * (F (z p) * G (z q)) = (∑ a, w a * F a) * (∑ a, w a * G a)

@batchSecond_unfold : ∀ {n b : ℕ} (w : Side n × Bool → ℚ), 0 < b → ∀ (τ : Side n → ℚ)
  (J K : Finset (Fin n)),
    batchSecond w b τ J K = (1 / ↑b) * (1 / ↑b) *
      ∑ p, ∑ q, ∑ z, (∏ i, w (z i)) * (gradTau τ J (z p) * gradTau τ K (z q))
```

辅助（内部接口）：`chi_eq_character`、`chi_eq_v4chi`、`suppZ_inj`、`sum_chi_mul_chi_Z/Q`、`sum_chi_Q`、
`sum_chi_univ_mul_Q`、`worldDiff_eq`、`expect_gap`、`sum_worldDiff_mul`、
`expect_worldP_of_x`、`expect_worldQ_of_x`、`expect_worldP_label_of_x`、`expect_worldQ_label_of_x`、
`expect_worldP_chi`、`expect_worldQ_chi`、`expect_worldP_label_chi`、`expect_worldQ_label_chi`、
`sum_worldP`、`sum_worldQ`、`sumBool_P`、`sumBool_P_label`、`sumBool_Q`、`sumBool_Q_label`、
`sumBool_P_one`、`sumBool_Q_one`、`prod_chi_eq_chi_xor_Q`、`gradMoment_even`、`gradMoment_odd`、
`half_pow_odd`、`gradTau_zero_sq`、`prod_chi_eq_chi_xor`、`chi_mul_chi_Q`、`sum_probe_Q`、
`probeTau_sum_mul`、`expect_const_mul`、`meanGrad_worldQ_probe_zero`、`meanGrad_worldP_probe_zero`、
`xorSupp_subset_biUnion`、`xorSupp_card_le_sum`、`l5_below_order_zero`、`exists_odd_ge`、
`batch_split_sum`、`sum_batch_prod`。
定义：`worldP`、`worldQ`、`worldDiff`、`expect`、`allowedFamily`、`score`、`logLoss`、`gradTau`、
`allowedTuple`、`xorSupp`、`gradMoment`、`kStar`、`probeTau`、`xorPair`、`secondGrad`、`meanGrad`、
`covGrad`、`batchMeanGrad`、`batchSecond`。

---

## 4　重放命令

```powershell
# 1) Lean 单文件检查（唯一权威编译）
Set-Location lean
..\lean-4.36.0-windows\bin\lake.exe env lean MathlibEnv/V6/GradMoments.lean   # 退出码 0

# 2) 定理签名 + 公理审计（重新生成 + 编译）
Set-Location <build-workspace>
python -B plan_v6\runs\gradient\draft\mkcheck.py
Set-Location lean
..\lean-4.36.0-windows\bin\lake.exe env lean ..\plan_v6\runs\gradient\draft\axioms_check.lean
#   输出已存 plan_v6\runs\gradient\checks_out2.txt

# 3) 数值复跑（在 <build-workspace> 下）
python -B plan_v6\dl_oracle.py     # 输出 plan_v6\runs\gradient\oracle_out.txt
python -B plan_v6\dl_train.py      # 输出 plan_v6\runs\gradient\train_out.txt
```

本机实测：Lean 编译 **exit 0**（约 12–15 s，无 `sorry` warning；只有 `if_pos/if_neg/push_neg`
等 deprecation 与少量 linter warning）；两个 Python 脚本 **exit 0**。

---

## 5　数值基线核对（`oracle_out.txt` / `train_out.txt`）

`dl_oracle.py`（精确分数，无第三方包）：

```
L5 | n=3 r=1: first=3, unordered witnesses=1
L5 | n=4 r=1: first=5, unordered witnesses=1
L5 | n=5 r=2: first=3, unordered witnesses=15
L5 | n=6 r=2: first=3, unordered witnesses=15
L5 | n=7 r=1: first=7, unordered witnesses=1
L5 | a=0, b=1: covariance gap=0, third gap=-1/8
L5 | a=0, b=2: covariance gap=0, third gap=-1/32
L6 | a=ln(3)*x3, b=1: covariance gap=-1/4
L6 | a=ln(3)*x3, b=2: covariance gap=-1/8
V6 GRADIENT MOMENTS PASSED
```

Lean ↔ 数值对照：
`first=3` ↔ `kStar_three_one` + `l5_first_visible_order_three`；
`third gap=-1/8` ↔ `l5_third_gap`；
`L6 b=1 gap=-1/4` ↔ `l6_covariance_gap`；
`L6 b=2 gap=-1/8` ↔ `l6_covariance_gap_batch 2 (by norm_num)` 代入 `-(1/(4·2))` ✓（Lean 定理对
**任意** `b ≥ 1` 给出 `-1/(4b)`，故 `b=1,2` 都与枚举一致）。
`n=4/5/6/7` 的 `first` 只到数值；一般 `(n,r)` 由 `l5_visible_iff`/`kStar_spec` 覆盖，未逐点实例化。

`dl_train.py`（seed=17，160 步，NumPy float64，`runs/gradient/train_out.txt`）：

| 算子 | 方法 | 旧漂移（终点二范数） | 三阶系数终点 | 题书基线 |
|---|---|---:|---:|---:|
| linear | gd | 1.180183e-15 | 0.0000000 | 全 ~0 ✓ |
| linear | project | 1.185394e-15 | 0.0000000 | 全 ~0 ✓ |
| linear | repair | 0 | -0.0000000 | 全 ~0 ✓ |
| tanh | gd | **1.15979** | 1.0000000 | 1.15979 ✓ |
| tanh | project | **0.005321007** | 0.9999988 | 0.005321 ✓ |
| tanh | repair | **5.551115e-17** (< 1e-12) | 0.9999988 | < 1e-12 ✓ |
| relu | gd | **1.574622** | 0.9999969 | 1.574622 ✓ |
| relu | project | **0.2084097** | 0.9999857 | 0.208410 ✓ |
| relu | repair | 1.570092e-16（峰值 4.669151e-07） | 0.9999786 | < 1e-12，峰值 ~4.7e-7 ✓ |

（`project` 行报告**终点**漂移 `end_old_drift`；峰值另列在原始 CSV：tanh/project 峰值 0.00568411，
relu/repair 峰值 4.669151e-07，与题书一致。`repair` 行 `peak_old_drift` 是 160 步内修复前的
瞬时最大漂移，题书给的 "<1e-12" 指终点/修复后量级。）

---

## 6　未完成项、外部条件与说明

### 6.1 未做（不在本轮交付清单）

* **L5c**（有放回 `b` 批次，`k_*` 阶矩差 = 单样本的 `b^{1-k_*}` 倍）：未形式化。
  `dl_oracle.py` 的 `b=2 third gap=-1/32`（`= -1/8 · 2^{1-3}`）与题书公式一致，但批次矩层未证。
  注意：L6 的批均值二阶矩（`b` 依赖）**已证**（`batchSecond_gap`、`l6_covariance_gap_batch`），
  L5c 缺的是"`k_*` 阶（`k_* ≥ 3`）批矩"的对应分解。
* **L6a**（`r=1, n≥3` 的锋利上界候选 `(1/2b)·C(n−3,⌊(n−3)/2⌋)/2^{n−3}`）：只读题书与纸面，
  未形式化、未数值搜索。
* **去偏置变体**（题书 L5b："去掉偏置时必须重算"）：本模块保留偏置（常数特征 `χ_∅ = 1` 在
  `allowedFamily` 中），未做去偏置重算。

### 6.2 外部条件 / 标注

* `tanh_ln3_half`（`tanh(ln 3 / 2) = 1/2`）是**已证引理**（用 `Real.tanh_eq` + `Exp(log 3) = 3`），
  不是显式假设；`probeTau_eq_tanh` 把它与 `Real.tanh_neg` 组合，说明
  `probeTau i x = tanh((ln 3 · χ_i(x))/2)` 在整个立方体上精确成立。因此 L6 的"把超越函数换成正
  有理量"只有这一处，且它是定理而非假设（比题书允许的"显式假设隔离"更强）。
* `l6_covariance_gap_batch` 的归约依赖前提 `hmeans`（两世界均值乘积相同）。本包已证该前提在
  目标坐标上成立（`meanGrad_worldP_probe_zero`、`meanGrad_worldQ_probe_zero`，均为 0），
  并在最终定理里就地满足；`batchSecond_gap` 把这个前提显式写在定理里，没有藏进结论。
* 其余全部是 `ℤ`/`ℚ` 的精确有限和，没有实数近似、没有浮点、没有 `native_decide`。
* 允许公理：35 条 public 定理只依赖 `propext`、`Classical.choice`、`Quot.sound`（`checks_out2.txt`）。

---

## 7　设计要点（可复核）

1. **世界权重的代数化**：`worldP n z = (1 + σ·χ_[n](x))/2/2^n`（`σ = signBit z.2`）。因为
   `σ = ±1` 时 `(1+σy)/2` 正是 `[σ = y]`，分类讨论被完全消掉，所有期望都退化成
   `∑_x χ_T(x)χ_S(x)` 型 Walsh 正交和。`worldQ n z = 1/2^{n+1}`。
2. **两世界差的单一因子**：`worldP − worldQ = signBit(z.2)·χ_[n](x)/(2·2^n) =: worldDiff`，
   于是任意观测量的期望差 `= ∑_z worldDiff(z)·F(z)`（`expect_gap`），再乘一个 `Bool` 求和
   （`sumBool_P` 等，`σ = ±1` 两点求和）就得到所有二阶/一阶公式。这是 L6 公式 `secondGrad_gap`
   与 `meanGrad_gap` 的统一来源（后者说明均值差与 `τ` 无关，`τ` 项被 `∑_σ σ = 0` 消掉）。
3. **矩的阶数机制**：`θ=0` 时 `∏_{i<k} g_{J_i} = (−1/2)^k Y^k ∏_i χ_{J_i}`，而
   `∏_i χ_{J_i} = χ_{⊕_i J_i}`（`prod_chi_eq_chi_xor`，走 V4 的 `prod_character_eq_chi_sum'`
   + `supportZ`）。偶阶 `Y^k = 1` 使两世界同分布；奇阶只剩 `E_P[Yχ_S] − E_Q[Yχ_S] = [S=[n]]`。
4. **`k_*` 的两个方向**：必要性用 `#(⊕J_i) ≤ ∑ #J_i ≤ k r < n`（`xorSupp_card_le_sum`）；
   充分性是显式覆盖构造 `J_i = {j : j / r = i}`（`exists_cover`，商余数给出不相交分块，
   每块 `# ≤ r`，对称差为全集），再用 `Nat.find` 取最小奇阶（`kStar`）。
5. **批次的二阶矩**：有放回独立批次的乘积律 `∏_i w(z_i)` 用 `sum_batch_prod`
   （`Finset.sum_prod_piFinset`）逐坐标因子化；对角项 `batch_diag`、非对角项 `batch_offdiag`
   分别给出 `E[F·G]` 与 `E F·E G`（用 `∑_a w a = 1` 把其余因子消成 1）。`batchSecond_unfold`
   把批均值乘积展开成坐标对二重和，`batchSecond_gap` 用"对角 + 非对角"拆分与
   `hmeans` 得到 `1/b` 倍。故 `b` 依赖恰好是 `1/b`：**批平均把信号按 `1/b` 稀释**。
6. **有限计算边界**：`kStar_three_one`、`l5_third_gap`、`l6_covariance_gap` 里的具体集合等式
   （如 `⊕_i {i} = univ`、`xorPair univ {2} = xorPair {0} {1}`）用 `decide`/`norm_num` 关闭，
   都是 ≤ 8 点的小真值表；所有 `n` 级结论走一般定理，不靠计数代替结论。
