# V6 `capacity` 包结果（题 A1–A6）

**包负责人**：capacity（子代理 `a2-cert`、`a6-enum` 在 `runs/capacity/sub_*/` 内工作，结论已由本人复核）
**日期**：2026-12-13
**交付 Lean 模块**：[`mathlib_env/MathlibEnv/V6/Capacity.lean`](../../../../lean/MathlibEnv/V6/Capacity.lean)
**单文件检查**：`lake env lean MathlibEnv/V6/Capacity.lean` → **退出码 0**（日志 `lean_check.log`，110 行，0 error；仅有 `if_pos/if_neg` 弃用与 `simp` 未用参数的 warning）。
**公理足迹**：每个 public 定理 `#print axioms` 均为 `[propext, Classical.choice, Quot.sound]`，无禁用词（`verify_lean_v6.py` 的 `BAD_WORDS` 全 0；59 个 `theorem` 全被其正则抽取，`kw_count == 59 == extracted`，已本地用同规则复算）。

---

## 0′. **红队修正（量词问题）—— 先读这一节**（2026-12-14，NEW）

**红队意见（已接受）**：上一版交付里的 `a4_literal_claim_refuted` 犯了**量词误用**——
它只证明了算术事实 `√(2^7) > 10`，却被当成对题书 A4 原句的反驳。**该定理已 WITHDRAWN**
（已从 Lean 文件中删除，不再作为任何结论）。

**正确的量词分析**：

1. 题书 A4 的原句是“**全部**奇偶严格可读时，`m+1 ≥ 2^{n/2}`”。在“全部 `2^n` 个任务
   （含空任务）都严格可读”的量词下 `m = 2^n`，于是 `m+1 > 2^{n/2}` 是**平凡真**的
   （甚至不需要秩论证；`2^n` 个 Walsh 行线性无关/正交）。所以**不能**拿 `n = 7, m = 9`
   去反驳这句话——那是把量词换成了“对一切 `HasK n m`”。
2. 真正可被反驳、也是红队要求证明的版本是：
   `a4_not_imply_sqrt`（**NEW，已证**）：
   `¬ ∀ n m, HasK n m → √(2^n) ≤ m+1`，见证 `n = 7, m = 9`
   （V4 `a1_block_lower 7 : HasK 7 9`，算术 `10 < √128`）。
   这否定的只是“把 A4 原句误读成对一切可读任务数的普遍下界”这一版本。
3. **A4 的量级结论不受影响**：`a4_forster_bound_encoding`（容量 `m ≤ (n+1)²`）与
   `a4_forster_bound_all_parities`（全部奇偶 ⇒ `2^n ≤ (n+1)²`）都不依赖旧定理，
   仍是已证结论（以 `ForsterRowOrthogonal` 为显式外部假设）。

**标记约定**：本节之后，每条结论标注 **NEW**（本轮新增）/ **已证**（上一轮已证且未变）/
**WITHDRAWN**（撤回）。旧的“草稿 `m+1 ≥ 2^{n/2}` 有反例”叙述全部改为上述量词分析。

---

## 0. 一句话结论（最值得写进人话报告的一条）

**A4 的量级结论（已证，未变）**：全部严格可读任务共享同一个编码时，容量是**二次（多项式）
上界** `m ≤ (n+1)²`（`a4_forster_bound_encoding`），**不是指数**。指数 `2^{n/2}` 出现在相反
的位置——它是 Walsh–Hadamard 符号矩阵的**符号秩**下界（Forster），即“±1 读数相对任意实值
读数的指数级损失”（`n = 8`：严格 `±1` 仿射头至多读 `81` 个任务，而实值 Walsh 特征可读全部
`255` 个，`a4_strict_readout_gap_eight` + `a4_real_features_read_all`），而**不是**可读任务数
的下界。**注意**：题书原句“全部奇偶严格可读时 `m+1 ≥ 2^{n/2}`”在其自身量词下平凡真，
不能反驳；可反驳的是被误读成“对一切 `HasK n m`”的版本，即 `a4_not_imply_sqrt`（NEW，
见 §0′）。旧定理 `a4_literal_claim_refuted` **WITHDRAWN**。

---

## 1. 环境与重放命令

```powershell
Set-Location <build-workspace>
$env:PATH = "<lean-bin>;$env:PATH"
$env:PYTHONUTF8 = "1"

# (1) Lean 单文件检查（不要跑 lake build；真实构建由主代理串行调度）
Set-Location lean
lake env lean MathlibEnv/V6/Capacity.lean            # 期望退出码 0

# (2) A2 可复核证书（重算 + 独立验证 + 篡改检测）
Set-Location <build-workspace>/plan_v6\runs\capacity\sub_a2
python -B build_a2_certificate.py                    # ~0.3 s，确定性重算
python -B verify_a2.py                               # ~0.5 s，54/54 PASS，退出码 0
python -B selftest_negative.py                       # 4 个被篡改的证书全部拒绝（退出码 1）

# (3) A6 穷举（Z3² 可加读数）
Set-Location <build-workspace>/plan_v6\runs\capacity\sub_a6
python -B a6_enum.py                                 # 302.7 s，见 §4.3
# (3b) 本人对 A6 穷举的独立复核（不 import 子代理代码）
Set-Location <build-workspace>/plan_v6\runs\capacity
python -B review_a6.py                               # 13.1 s，RESULT: PASS（40320 个 case 全过）

# (4) A1 外部证书的复放（94,572 个 5 元阈值函数 → min w1 = 43/64）
Set-Location <build-workspace>
python -B scripts\kiro_m6_certificate.py             # 8.5 s，输出 "KIRO M6 CERTIFICATE PASSED"
# 日志：plan_v6\runs\capacity\a1_m6_cert_replay.log
```

---

## 2. 逐题状态表

| 题 | 状态 | 一句话 |
|---|---|---|
| **A4** | **已证（Lean）；旧“反例”WITHDRAWN；NEW 红队修正版** | 分数矩阵秩 `≤ m+1` 且 `≤ n+1`；Forster 型外部假设下 `m ≤ (n+1)²`（恒等编码与任意双射编码两版）；全部奇偶时 `2^n ≤ (n+1)²`（`n=6` 矛盾）；**NEW** `a4_not_imply_sqrt`（否定“对一切 `HasK n m` 有 `√(2^n) ≤ m+1`”，见证 n=7,m=9）、`a4_walsh_independent`、`a4_strict_readout_gap_eight`；旧 `a4_literal_claim_refuted` **WITHDRAWN**（量词误用） |
| **A6** | **已证（Lean，恒等编码 + NEW 见证）+ 穷举（有限，Python，已独立复核）** | 恒等编码恰读出 2 个方向、另 2 个不可读（横截线论证，Lean）；**NEW** `a6_witness`：`Fin 9` 上显式编码 `grid 372` + 四张整数打分表，`decide` 核验四个方向全部严格可读（margin ≥ 1）；穷举 10080 个规范编码 × 4 方向表明 2712 个编码读出 ≥3 个方向、**432 个编码读出全部 4 个方向**，最大 = 4（恒等编码不是最优） |
| **A2** | **有限（可复核证书）** | 547 候选池无 10-团（精确分支定界）；9-团见证；128 行双射；9 个严格可读任务 min margin 1；118 个 Farkas 阴性；B1 的 511 个联合矩 `{0: 508, 128: 3}`。**不是 M(7) 的全局上界** |
| **A1** | **外部证书（已复放）+ Lean 包装** | `hcert` 是外部有限枚举：5 元阈值函数恰 94,572 个、平衡严格 LTF 的 `min w1 = 43/64`；`M(6)=8` 的 Lean 定理以 `hcert` 为显式假设。**不宣称 `n ≤ 6` 全部机检**；941→40→0 的重放证书未做（见 §8） |
| **A3** | **纸面（外部/可证论证）** | 超可加性 `HasK.add` 已机检；Fekete 极限 = `sup_n M(n)/n` 的论证写清（未 Lean 化）；上界用不了的提醒 |
| **A5** | **纸面（外部条件）** | Peres 噪声稳定性、低阶尾、Bessel 计数的外部条件与“何处首次超线性”的可否证表述（未 Lean 化，未外部核验） |

---

## 3. A4：分数矩阵、秩界、Forster 下界（详细）

### 3.1 模型（精确陈述，原始量词）

- 编码行：`Side n = Fin n → Bool`，共 `2^n` 个点，符号 `sgn z i = if z i then -1 else 1`（`MathlibEnv.V6.sgn`）。
- 任务：`m` 个两两不同的非空 Walsh 任务 `S : Fin m → Finset (Fin n)`（`Function.Injective S`）。
- 仿射头：`a : Fin m → Fin n → ℝ`、`b : Fin m → ℝ`，分数
  `a4Score a b i z = b i + ∑ j, a i j * a4sgnR z j`。
- **严格可读**：`∀ i z, 0 < ((chi (S i) z : ℤ) : ℝ) * a4Score (a i) (b i) z`
  （即 `sign(分数) = χ_{S_i}(z)` 处处成立，无零）。
- **分数矩阵** `a4FracMat a b : Matrix (Fin (m+1)) (Side n) ℝ`：行 0 = 平凡常数头（恒 `1`），
  行 `i+1` = 第 `i` 个任务的分数；列 = `2^n` 个编码行。
  `a4Feat n : Matrix (Fin (n+1)) (Side n) ℝ` 是“编码行补常数 1”的评估矩阵
  （第 0 行恒 1、第 `k+1` 行 `sgn_k(z)`）。

### 3.2 定理（全名 + 完整类型，逐字取自 `lean_check.log`）

```lean
-- 秩界（题书要求的字面形式）
MathlibEnv.V6.Capacity.a4_rank_le :
  ∀ {n m : ℕ} (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ),
    (a4FracMat a b).rank ≤ m + 1

-- 秩界（真正有用的形式：每列都是 (z,1) 的线性函数）
MathlibEnv.V6.Capacity.a4_rank_le_feature :
  ∀ {n m : ℕ} (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ),
    (a4FracMat a b).rank ≤ n + 1

MathlibEnv.V6.Capacity.a4_score_rank_le :
  ∀ {n : ℕ} {ι : Type} [Fintype ι] (a : ι → Fin n → ℝ) (b : ι → ℝ),
    (a4ScoreMat a b).rank ≤ n + 1

-- 符号矩阵是 Walsh–Hadamard 行：两两正交、范数平方 2^n
MathlibEnv.V6.Capacity.chi_sum_mul :
  ∀ {n : ℕ} (S T : Finset (Fin n)),
    (∑ z : Side n, ((chi S z : ℤ) : ℝ) * ((chi T z : ℤ) : ℝ))
      = if S = T then (2 : ℝ) ^ n else 0

-- Forster 型外部假设（外部定理，显式假设；见下）
MathlibEnv.V6.Capacity.ForsterRowOrthogonal : Prop

-- 任意立方体双射保持 Walsh 正交性（共享编码模型的关键引理）
MathlibEnv.V6.Capacity.chi_sum_mul_comp :
  ∀ {n : ℕ} (e : Equiv.Perm (Side n)) (S T : Finset (Fin n)),
    (∑ z : Side n, ((chi S (e.symm z) : ℤ) : ℝ) * ((chi T (e.symm z) : ℤ) : ℝ))
      = if S = T then (2 : ℝ) ^ n else 0

-- A4 的核心：一般正交 ±1 族的容量上界
MathlibEnv.V6.Capacity.a4_capacity_of_orthogonal_family :
  ForsterRowOrthogonal →
  ∀ {n m : ℕ} (g : Fin m → Side n → ℝ),
    (∀ i z, g i z = 1 ∨ g i z = -1) →
    (∀ i j, (∑ z, g i z * g j z) = if i = j then (Fintype.card (Side n) : ℝ) else 0) →
    ∀ (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ),
      (∀ (i : Fin m) (z : Side n), 0 < g i z * a4Score (a i) (b i) z) →
        m ≤ (n + 1) ^ 2

-- A4 主结论（恒等编码）：容量至多二次
MathlibEnv.V6.Capacity.a4_forster_bound :
  ForsterRowOrthogonal →
  ∀ {n m : ℕ} (S : Fin m → Finset (Fin n)) (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ),
    Function.Injective S →
      (∀ (i : Fin m) (z : Side n), 0 < ((chi (S i) z : ℤ) : ℝ) * a4Score (a i) (b i) z) →
        m ≤ (n + 1) ^ 2

-- A4 主结论（**任意双射编码**，即题书的共享编码模型）：容量至多二次
MathlibEnv.V6.Capacity.a4_forster_bound_encoding :
  ForsterRowOrthogonal →
  ∀ {n m : ℕ} (e : Equiv.Perm (Side n)) (S : Fin m → Finset (Fin n))
    (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ),
    Function.Injective S →
      (∀ (i : Fin m) (z : Side n),
          0 < ((chi (S i) (e.symm z) : ℤ) : ℝ) * a4Score (a i) (b i) z) →
        m ≤ (n + 1) ^ 2

-- 全部奇偶严格可读时：2^n ≤ (n+1)^2（指数 vs 二次 ⇒ 几乎所有 n 都不可能）
MathlibEnv.V6.Capacity.a4_forster_bound_all_parities :
  ForsterRowOrthogonal →
  ∀ {n : ℕ} (a : Finset (Fin n) → Fin n → ℝ) (b : Finset (Fin n) → ℝ),
    (∀ (T : Finset (Fin n)) (z : Side n), 0 < ((chi T z : ℤ) : ℝ) * a4Score (a T) (b T) z) →
      2 ^ n ≤ (n + 1) ^ 2

MathlibEnv.V6.Capacity.a4_not_all_parities_six :
  ForsterRowOrthogonal →
  ¬ ∃ (a : Finset (Fin 6) → Fin 6 → ℝ) (b : Finset (Fin 6) → ℝ),
      ∀ (T : Finset (Fin 6)) (z : Side 6),
        0 < ((chi T z : ℤ) : ℝ) * a4Score (a T) (b T) z

-- **WITHDRAWN**（旧版，已从 Lean 删除）：
--   MathlibEnv.V6.Capacity.a4_literal_claim_refuted : ¬ (Real.sqrt (2^7) ≤ 9 + 1)
--   （只证了算术事实，被错误当成对题书 A4 原句的反驳；见 §0′）

-- NEW（红队修正版）：否定被误读成“对一切 HasK n m”的版本
MathlibEnv.V6.Capacity.sqrt_two_pow_seven_gt_ten : (10 : ℝ) < Real.sqrt ((2 : ℝ) ^ 7)
MathlibEnv.V6.Capacity.a4_not_imply_sqrt :
  ¬ ∀ (n m : ℕ), MathlibEnv.V4.HasK n m → Real.sqrt ((2 : ℝ) ^ n) ≤ (m : ℝ) + 1

-- NEW：Walsh 特征族线性无关（“特征数 ≥ 任务数”的根源）
MathlibEnv.V6.Capacity.a4_walsh_independent :
  ∀ {n : ℕ} (c : Finset (Fin n) → ℝ),
    (∀ z : Side n, ∑ S, c S * ((chi S z : ℤ) : ℝ) = 0) → ∀ S, c S = 0

-- NEW：n = 8 时严格 ±1 仿射头的容量上界（对比实值 Walsh 特征的 255）
MathlibEnv.V6.Capacity.a4_strict_readout_gap_eight :
  ForsterRowOrthogonal →
  ∀ {m : ℕ} (e : Equiv.Perm (Side 8)) (S : Fin m → Finset (Fin 8))
    (a : Fin m → Fin 8 → ℝ) (b : Fin m → ℝ),
    Function.Injective S →
      (∀ (i : Fin m) (z : Side 8),
          0 < ((chi (S i) (e.symm z) : ℤ) : ℝ) * a4Score (a i) (b i) z) →
        m ≤ 81

-- 二值/±1 读数 vs 任意实值读数的损失
MathlibEnv.V6.Capacity.a4_real_features_read_all :
  ∀ {n : ℕ} (S : Finset (Fin n)),
    ∃ c : Finset (Fin n) → ℝ, ∀ z : Side n,
      ((chi S z : ℤ) : ℝ) = ∑ T : Finset (Fin n), c T * ((chi T z : ℤ) : ℝ)
```

辅助（同文件、同命名空间）：`a4sgnR_mul_self`、`a4ScoreMat_eq_mul`（分数矩阵 = 系数矩阵 ×
补 1 评估矩阵）、`a4FracMat_eq_mul`、`sgn_mul_self`、`chi_mul_self`、`chi_eq_one_or_neg_one`、
`chi_cast_eq_track3`、`card_side`。

### 3.3 逻辑链（为什么是二次而不是指数）

1. 分数矩阵因子化 `a4ScoreMat a b = a4HeadMat a b * a4Feat n`，故 `rank ≤ rank(a4Feat) ≤ n+1`
   （每列是 `(z,1) ∈ ℝ^{n+1}` 的线性函数）。这就是唯一的“实质秩界”。
   注：`a4_forster_bound_encoding` 对**任意立方体双射** `e` 成立（读数 `χ_S ∘ e⁻¹`），
   即题书 A4 的共享编码模型；`chi_sum_mul_comp` 是“双射保持 Walsh 正交性”的机检形式。
2. 任务符号矩阵 `M_{i,z} = χ_{S_i}(z)` 取 `±1`、行两两正交（不同 Walsh 特征正交）、
   每行范数平方 `2^n` ⇒ `‖M‖₂ = 2^{n/2}`。
3. **Forster 下界**（外部定理，写成显式假设 `ForsterRowOrthogonal`）：若 `M` 行两两正交、
   `±1`、且 `B` 逐点同号实现 `M`（`0 < B i z * M i z`），则 `行数 ≤ rank(B)²`。
   等价的经典形式：`signRank(M) ≥ √(|X||Y|)/‖M‖ = √(m·2^n)/2^{n/2} = √m`。
4. 结合 `signRank(M) ≤ rank(B) ≤ n+1` 得 **`√m ≤ n+1`，即 `m ≤ (n+1)²`**。
5. 若 *全部* `2^n` 个 Walsh 任务（含空任务）都被仿射头严格读出，则同样的链条给出
   `2^{n/2} ≤ rank(B) ≤ n+1`，即 `2^n ≤ (n+1)²`——`n = 6` 时是 `64 ≤ 49`，矛盾
   （`a4_not_all_parities_six`）。

### 3.4 量级修正（含红队量词修正，NEW）

- **题书原句的量词**：“**全部**奇偶严格可读时 `m+1 ≥ 2^{n/2}`”。在该量词下 `m = 2^n`，
  命题**平凡真**，不能反驳（见 §0′）。旧版把它误读成“对一切 `HasK n m`”的普遍下界，
  并用 `n=7, m=9` 去“反驳”，属**量词误用**：旧定理 `a4_literal_claim_refuted` **WITHDRAWN**。
- **NEW 修正版**：`a4_not_imply_sqrt`：`¬ ∀ n m, HasK n m → √(2^n) ≤ m+1`。
  见证 `n = 7, m = 9`：V4 `a1_block_lower 7 : HasK 7 9`（3+3+1 分块构造给出 9 个同时可读任务），
  而 `m+1 = 10 < √128 ≈ 11.31`。即“可读任务数 + 1 不总是 ≥ `2^{n/2}`”。
- **方向性要点（已证，未变）**：Forster 给的是符号秩的*下界*；可读任务数由
  “符号秩 ≤ 分数矩阵秩 ≤ n+1”给出*上界*，即 `a4_forster_bound_encoding : m ≤ (n+1)²`。
- **正确的量级结论**：`n + ⌊n/3⌋ ≤ M(n) ≤ (n+1)²`（下界 V4 `a1_block_lower`，上界本文件的
  `a4_forster_bound_encoding`）。`M(6) = 8`（Kiro，外部证书）；`(6+1)² = 49`，不紧但量级正确。
  在 Forster 假设下“全部 `2^n` 个任务都可读”被 `a4_not_all_parities_six` 在 `n = 6` 否定。

### 3.5 二值特征相对任意实特征额外损失多少（题书问题）

- **严格 ±1/仿射读数**（每个任务一个仿射头，输出符号）：`m ≤ (n+1)²`。
- **任意实值读数**（允许用全部 `2^n` 个 Walsh 特征作为特征）：每个 Walsh 任务都是它们的
  精确线性泛函（Walsh 展开；`a4_real_features_read_all`），因此全部 `2^n - 1` 个非空任务都可读。
- **NEW（可证方向的具体化）**：
  * `a4_walsh_independent`：Walsh 特征族线性无关 ⇒ 任何精确的实值线性读数若要读出 `m` 个
    不同任务，其**特征数至少是 `m`**（`m` 个任务向量线性无关，必须落在特征张成空间里）。
  * `a4_strict_readout_gap_eight`：`n = 8` 时严格 `±1` 仿射头至多读 `(8+1)^2 = 81` 个任务；
    而实值 Walsh 特征（`2^8 = 256` 个）可精确读出全部 `2^8 - 1 = 255` 个非空任务
    （`a4_real_features_read_all`）。`81 < 255`，差距从 `n = 8` 起指数增长。
- 差距 ≈ `2^n / n²`，即**指数级**。这正是 `2^{n/2}` 的正确含义：Hadamard 矩阵的符号秩
  （最小秩的实矩阵符号实现）是 `2^{n/2}`，而二元立方体只提供 `n+1` 维仿射结构，故
  “符号实现”不可能覆盖整个 Hadamard 矩阵（`a4_not_all_parities_six`）。
- **只写能证的方向**：上面两个 NEW 定理只给出“严格 ±1 上界 81 / 实值可读 255”这一方向的
  精确陈述；“任意实特征至少需要 m 个特征”的完整形式（特征族版本）尚未 Lean 化，
  仅以 `a4_walsh_independent` 作为其线性代数内核。

### 3.6 攻击范围（哪里可能推翻/推进）

1. **Forster 假设本身**：本地未安装 cslib（`CslibFrontier.Computability.Communication.Forster`），
   所以它是显式外部假设。若主代理能装该库，可把 `ForsterRowOrthogonal` 换成真定理
   （其 Hadamard 形式 `card_le_signRank_sq_of_isHadamard` 正是本假设的 `X×N` 情形）。
   不装也不影响 `a4_rank_le`/`a4_rank_le_feature`/`chi_sum_mul`（无外部假设）。
2. **`(n+1)²` 不紧**：上界来自“分数矩阵秩 ≤ n+1”+“符号秩 ≥ √m”两处放缩。
   若能把可读任务的符号矩阵限制到更小的有效秩，可改进到更接近 `n + n/3` 的线性上界；
   目前不知道 `M(n)` 是线性还是二次。
3. **读数模型**：以上只覆盖“每个任务一个仿射头、输出符号”的严格读数。
   若允许每个任务用不同数量的头/多层结构，或允许分数（fractional）读数，秩论证不适用。
4. **编码是任意双射**：本结论不依赖编码是仿射/坐标置换，只用到“双射保持 Walsh 正交性”。

---

## 4. A6：`Z3²` 上按比例等价的任务与可加读数

### 4.1 模型（与 Lean 逐字一致）

- 域 `G = ZMod 3 × ZMod 3`（9 点），方向 `d : Fin 2 → ZMod 3`，三分类标签
  `dirLab d x = d₁x₁ + d₂x₂`。按比例等价（`d ~ c·d`，`c ≠ 0`）恰有 4 个方向：
  `d0 = (1,0)`、`d1 = (0,1)`、`dSum = (1,1)`、`dDiff = (1,2)`（`dir_complete` 机检覆盖）。
- 读数 = **每坐标、每类自由打分**的可加分数 `sc u c z = u c 0 (z 0) + u c 1 (z 1)`；
  **严格可读** = `∀ z c, c ≠ dirLab d z → sc u c z < sc u (dirLab d z) z`（严格 argmax）。
  固定目标下所有严格不等式可整体放大，故“存在严格解”⟺“存在间隔 ≥ 1 的解”。

### 4.2 Lean 结果（恒等编码 + NEW 见证）

**NEW：`a6_witness`（`Fin 9` 上的显式有限模型，`decide` 逐点核验，无抽象 LP）**

```lean
-- 编码：域点 x 落在格 (encRow x, encCol x)，即 grid 372 = [0,1,3,2,4,7,5,6,8] 的逆
MathlibEnv.V6.Capacity.A6.encRow : Fin 9 → Fin 3   -- ![0,0,1,0,1,2,2,1,2]
MathlibEnv.V6.Capacity.A6.encCol : Fin 9 → Fin 3   -- ![0,1,0,2,1,0,1,2,2]
-- 四个方向的类标签（域坐标 (x/3, x%3)）
MathlibEnv.V6.Capacity.A6.labX : Fin 9 → Fin 3      -- d0 = x
MathlibEnv.V6.Capacity.A6.labY : Fin 9 → Fin 3      -- d1 = y
MathlibEnv.V6.Capacity.A6.labSum : Fin 9 → Fin 3    -- dSum = x + y
MathlibEnv.V6.Capacity.A6.labDiff : Fin 9 → Fin 3   -- dDiff = x - y
-- 每类每坐标自由打分（整数表；类 0 规范化为 0）
MathlibEnv.V6.Capacity.A6.wSc :
  (Fin 3 → Fin 2 → Fin 3 → ℤ) → Fin 3 → Fin 9 → ℤ     -- u c 0 (encRow x) + u c 1 (encCol x)
MathlibEnv.V6.Capacity.A6.wD0 / wD1 / wDSum / wDDiff : Fin 3 → Fin 2 → Fin 3 → ℤ
MathlibEnv.V6.Capacity.A6.wReadable :
  (Fin 9 → Fin 3) → (Fin 3 → Fin 2 → Fin 3 → ℤ) → Prop
    -- ∀ x l, l ≠ lab x → wSc u l x < wSc u (lab x) x   （整数 margin ≥ 1）

MathlibEnv.V6.Capacity.A6.a6_witness_d0 : wReadable labX wD0
MathlibEnv.V6.Capacity.A6.a6_witness_d1 : wReadable labY wD1
MathlibEnv.V6.Capacity.A6.a6_witness_dSum : wReadable labSum wDSum
MathlibEnv.V6.Capacity.A6.a6_witness_dDiff : wReadable labDiff wDDiff
MathlibEnv.V6.Capacity.A6.a6_witness :
  wReadable labX wD0 ∧ wReadable labY wD1 ∧
    wReadable labSum wDSum ∧ wReadable labDiff wDDiff
```

四个方向的打分表（`u[c][i][v]`，来自 `sub_a6/a6_results.json` 的
`example_all_four_directions`，全部为整数）：

| 方向 | 类 1 的 `a`（行） | 类 1 的 `b`（列） | 类 2 的 `a` | 类 2 的 `b` |
|---|---|---|---|---|
| `d0 = x` | `[1,3,5]` | `[-4,-2,0]` | `[0,4,8]` | `[-8,-4,0]` |
| `d1 = y` | `[-1,2,-3]` | `[-2,2,0]` | `[-1,1,1]` | `[0,-2,0]` |
| `dSum = x+y` | `[2,-1,1]` | `[-3,-1,0]` | `[-4,-1,-3]` | `[2,4,0]` |
| `dDiff = x−y` | `[1,3,-1]` | `[-2,-4,0]` | `[-3,-5,-1]` | `[2,4,0]` |

（类 0 全部为 0；`b[c][2] = 0`。每条都是 `score_c(r,c) = a_c[r] + b_c[c]`，逐点 margin ≥ 1，
由 `unfold wReadable; decide` 在内核中核验；`#print axioms` 只有 `[propext]`。）

**已证（上一轮，未变）：恒等编码恰读出 2 个方向**

```lean
MathlibEnv.V6.Capacity.A6.reads_d0 :
  Readable d0 uD0                      -- 恒等编码读出 (1,0)
MathlibEnv.V6.Capacity.A6.reads_d1 :
  Readable d1 uD1                      -- 恒等编码读出 (0,1)
MathlibEnv.V6.Capacity.A6.not_reads_dSum :
  ∀ (u : ZMod 3 → Fin 2 → ZMod 3 → ℝ), ¬ Readable dSum u    -- (1,1) 不可读
MathlibEnv.V6.Capacity.A6.not_reads_dDiff :
  ∀ (u : ZMod 3 → Fin 2 → ZMod 3 → ℝ), ¬ Readable dDiff u   -- (1,2) 不可读
MathlibEnv.V6.Capacity.A6.dir_complete :
  ∀ d : Fin 2 → ZMod 3, d ≠ 0 →
    ∃ c e, (e = d0 ∨ e = d1 ∨ e = dSum ∨ e = dDiff) ∧ d = fun i => c * e i
MathlibEnv.V6.Capacity.A6.identity_reads_exactly_two :
  Readable d0 uD0 ∧ Readable d1 uD1 ∧ (∀ u, ¬ Readable dSum u) ∧ (∀ u, ¬ Readable dDiff u)
```

**不可读证明的实质**（对 `(1,1)`；`(1,2)` 同）：类 0 的点 `{(0,0),(1,2),(2,1)}` 与类 1 的点
`{(0,1),(1,0),(2,2)}` 都是 3×3 网格的**横截线**（每行每列恰一点）。可加分数差
`D(a,b) = A(a) + B(b)` 在任一横截线上的和都是 `∑A + ∑B`，与横截线无关；若一条上 `D > 0`、
另一条上 `D < 0`，两和相同就矛盾。Lean 里把 6 个严格不等式与 2 个求和等式交给 `linarith`。

**三种“可读”要分清**（题书要求）：本包 Lean 只证第 (1) 种。
(1) **argmax 可读**：`Readable`（上面）；
(2) **期望损失下确界为 0**：若允许分数输出，损失可任意小但通常不取到 0（有限 logits 下是开条件），
   与 (1) 不等价；
(3) **有限 logits 恰好输出 0/1**：更强的条件（需要 logits 在正确类上恰好 +1、其余 −1），
   本包未涉及；(2)(3) 都不能由 (1) 直接推出。

### 4.3 穷举（子代理 `a6-enum`；本人用独立脚本 `review_a6.py` 全量复核，**PASS**）

**问题**：是否存在 `Z3²` 的某个编码（双射）使 3 个以上方向可读？2 个非坐标方向能否同时可读？
最大可读方向数是多少？——**答案：能；最大是 4。**

- **归一化与覆盖**：编码 = 3×3 网格（格 `(r,c)` 放域点 `x`），按行置换、列置换商去
  （这两种对称保持可加读数模型）。全部 `9! = 362880` 个编码 → `9!/36 = **10080**` 个规范网格，
  每个规范形恰 36 个原像。脚本逐轨道核对；本人再用**自己写的**规范化函数独立枚举全部 `9!`
  个编码复核：规范形恰 10080 个、每个恰 36 个原像、且集合与子代理表格的 grid 集合**逐元素相等**。
- **判定方式**：每个 (编码, 方向) 是 10 变量（规范化后）的严格线性不等式组，用
  **精确有理数 phase-I 单纯形**判定；阳性给精确有理分数表 `u`（最小间隔 ≥ 1），
  阴性给精确 **Farkas** 证书 `y ≥ 0, Σy = 1, Σᵢ yᵢ Aᵢ = 0`（在 18 个原始变量里）。
- **穷举结果（40320 = 10080 × 4 个精确 case，运行 302.7 s）**：

| 每个编码可读的方向数 | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| 编码个数 | 432 | 2280 | 4656 | 2280 | **432** |

  - 每方向可读的编码数都是 **5040 / 10080**（四个方向完全对称）；可读 (编码,方向) 对
    **20160 / 40320**。
  - **最大 = 4**：**432 个编码读出全部四个方向**；读出 ≥3 个方向的编码共 **2712** 个。
  - 两条非坐标方向 `(1,1)`、`(1,2)` 同时可读的编码有 **2348** 个。
  - **恒等编码恰读出 `(1,0)`、`(0,1)` 两个方向**（与 Lean `identity_reads_exactly_two` 一致），
    所以"先验可读两个"成立，但**恒等编码不是最优**：存在编码把 4 个方向全读出。
  - **全 4 方向的显式见证**：grid id **372**，规范网格 `[0,1,3,2,4,7,5,6,8]`
    （格 `(r,c)` 的域点；域点 `x` 对应 `(x//3, x%3)`），四个方向的精确有理 `u` 表
    （18 个分量，`u[c*6+i*3+v]`，类 0 规范化为 0）与最小间隔 1 见
    `sub_a6/a6_results.json` 的 `example_all_four_directions`。
    例：方向 `(1,1)` 的 `u = (0,0,0,0,0,0, 2,-1,1,-3,-1,0, -4,-1,-3,2,4,0)`。
  - 恒等编码 `(1,1)` 的两个独立 Farkas 证书：① 横截线证书：六个约束各权重 `1/6`
    （类 0 胜类 1 于 `(0,0),(1,2),(2,1)`，类 1 胜类 0 于 `(0,1),(1,0),(2,2)`）；
    ② phase-I 均匀证书：全部 18 个约束各 `1/18`。二者都在原始变量里逐项核过。

- **本人独立复核**（`review_a6.py`，13.1 s，退出码 0，**RESULT: PASS**）：
  不 import 子代理代码，重写语义：① 自己枚举 `9!` 与规范化（10080/36 ✓）；② 逐个正例用
  **我自己写的标签函数** `t_d(x)=d₁(x//3)+d₂(x%3)` 重算 18 个严格不等式（全部 margin ≥ 1）；
  ③ 逐个负例用**我自己构造的** 18 行约束矩阵核对 Farkas 证书（`y≥0, Σy=1, Aᵀy=0` ⇒ 不可行）；
  ④ 复算每方向计数、方向数直方图、最大 = 4、恒等编码恰 2 个方向。**40320 个 case 全部通过，
  0 失败**；汇总见 `review_a6_summary.json`、日志
  `review_a6.log`。

- **边界（子代理 README 同款声明）**：这是关于**恰好这 `9!` 个 `(Z/3)²` 双射、4 个射影方向、
  每类每坐标自由的“行+列”可加分数读数**的有限穷举结论；不覆盖任意实值头、非可加读数、
  其他群或更大字母表。不涉及 §4.2 的 (2)(3) 两种“可读”。

**结论（可写进人话）**：A6 的猜测方向反了——不是“3 个以上不可能”，而是**存在编码同时读出全部
四个方向**；恒等编码的 2 个方向只是“先验/最小”的构造，不是上界。真正的限制来自读数模型
（可加/每类每坐标自由），而不是方向数。7 个方向（更一般 `(Z/p)^k` 的射影方向）是否会再次
出现容量上界，是新的可攻击问题。

## 5. A2：n = 7 有限子族的可复核证书

**覆盖范围（必须原样引用）**：只覆盖 `n = 7`、`b = 0`、齐次三元权重 `w ∈ {-1,0,1}^7 \ {0}`、
取整数值真值表并模整体翻号的**有限子族**。**不是 `M(7)` 的全局上界**。

子代理 `a2-cert` 从零重算并写出的证书（本人已重跑复核：`build_a2_certificate.py` 退出码 0，
0.31 s；`verify_a2.py` 54/54 PASS、退出码 0；`selftest_negative.py` 4 个篡改全部被拒）：

| 项目 | 数值 | 检查方式 |
|---|---|---|
| 扫描的三元权重向量 | 2,186 | 穷举 `{-1,0,1}^7 \ {0}` 模整体翻号 |
| 两两不同的平衡严格真值表 | **547** | 每个候选 `max` 与 `min` 类各 64 行、无零行 |
| 正交图边数 | **28,903** | `popcount(T_i XOR T_j) = 64` |
| 目标 10-团 | **无**（精确分支定界，2,307 节点） | 独立实现（Tomita 风格，2,322 节点）复核同样无 |
| 图的最大团 | **9**（精确） | 两个独立实现一致 |
| 9-团见证 | 分支定界 22 节点命中；3+3+1 分块种子 | 边逐条核验 |
| 128 行双射 | **128/128 两两不同** | 逐行重算 |
| 严格可读任务 | **9**：`{0},{1},{2},{0,1,2},{3},{4},{5},{3,4,5},{6}` | 每任务整数权重、128 行全部 `g_S(z)·(w_S·z) > 0` |
| 最小间隔 | **1**（全 9 个任务） | 精确整数 |
| 非可读非空任务的 Farkas 阴性 | **118** = 127 − 9 | 均匀测度 1/128 给出零阶 + 7 个一阶矩全 0 |
| B1 联合矩（511 个非空子符号） | `{0: 508, 128: 3}`，+128 的掩码为 **15, 240, 255** | 逐项精确整数 |

**边界**：无 10-团只排除该 547 元素子族内 10 个两两正交的任务（这是 B1 `|J|=2` 的必要条件），
既不排除子族外的 10 个任务，也不排除 11 个以上；已知下界是 **9 而非 10**；
`169/256 < 0.7` 的单头上界见证在别处，本包未重证。

文件：`sub_a2/a2_certificate.json`（162,509 B）、
`a2_edges.csv`（`sub_a2/a2_edges.csv`，见私有原始归档）、`a2_table.csv`（`sub_a2/a2_table.csv`，见私有原始归档）、
`verify_a2.py`（`sub_a2/verify_a2.py`，见私有原始归档）、`build_a2_certificate.py`（`sub_a2/build_a2_certificate.py`，见私有原始归档）、
`selftest_negative.py`（`sub_a2/selftest_negative.py`，见私有原始归档）、`README.md`（`sub_a2/README.md`，见私有原始归档）。

---

## 6. A1：`M(6) = 8` 的外部证书

**Lean**：

```lean
MathlibEnv.V6.Capacity.a1_m6_eq_eight_of_external_cert :
  (∀ (g : MathlibEnv.V4.Cube 6 → ℤ), (∀ z, g z = 1 ∨ g z = -1) → ∑ z, g z = 0 →
      MathlibEnv.V4.StrictLTF g → (43 : ℝ) / 64 ≤ MathlibEnv.V4.w1 g) →
    MathlibEnv.V4.HasK 6 8 ∧ ∀ (k : ℕ), 9 ≤ k → ¬ MathlibEnv.V4.HasK 6 k
```

**`hcert` 的来历（外部，已当场复放）**：`scripts/kiro_m6_certificate.py` 枚举 6 元奇严格 LTF
（等价于 5 元阈值函数），核对的经典计数逐条相符：

```
n=1: 4, n=2: 14, n=3: 104, n=4: 1882, n=5: 94572   （全部 OK）
min w1 = 43/64 ≈ 0.671875，达到者 11520 个 5 元函数
9 个任务所需总权重 >= 9 × 43/64 = 387/64 = 6.0469 > 6  ⇒  M(6) ≤ 8
配合 V4 a1_block_lower：M(6) ≥ 8，故 M(6) = 8
KIRO M6 CERTIFICATE PASSED
```

复放日志：`a1_m6_cert_replay.log`（8.5 s，退出码 0）。

**边界**：枚举到 94,572 个**不等于**证明“清单完备”这件事被形式化；`hcert` 仍是外部假设。
本包**不宣称** `n ≤ 6` 的全部情形都被机检（不是 `n ≤ 6` 的全面机检证书）。

---

## 7. A3 / A5：纸面（外部条件，不当 Mathlib 定理）

### 7.1 A3：Fekete 极限

定义 `M(n) := sup { k | HasK n k }`（`HasK n k` = 存在一个立方体双射使 ≥ k 个非空 Walsh 任务严格可读；
V4 `Readability.HasK`，已有 `a1_block_lower n : HasK n (n + n/3)` 与 `HasK.add`）。

1. **超可加**：`HasK.add`：`HasK n k → HasK m l → HasK (n+m) (k+l)`（已机检），故
   `M(n+m) ≥ M(n) + M(m)`。
2. **非负**：`M(n) ≥ 0`（`HasK n 0` 平凡）。
3. **线性上界**（两条路线，都成立）：
   (a) 本包 A4：`M(n) ≤ (n+1)²`（需要 Forster 型外部假设）；
   (b) Kiro `capacity_of_level1_lower`：若每个平衡 ±1 严格 LTF 的 `w1 ≥ c`，则 `k·c ≤ n`，
       即 `M(n) ≤ n/c`（无外部假设，但 `c` 随 `n` 变化；`n = 6` 时 `c = 43/64`，给 `M(6) ≤ 8`）。
4. **Fekete（超可加版）**：设 `a(n) ≥ 0`、`a(m+n) ≥ a(m) + a(n)`、且 `a(n) ≤ C n`。
   令 `S := sup_n a(n)/n`（有限）。则对任意固定 `k`，写 `n = qk + r`：
   `a(n) ≥ q·a(k) + a(r) ≥ q·a(k)`（用 `a(r) ≥ 0`），故 `liminf a(n)/n ≥ a(k)/k`，
   对 `k` 取上确界得 `liminf ≥ S`；而 `limsup ≤ S` 由 `S` 的定义。
   故 `lim_{n→∞} a(n)/n` 存在且 `= sup_n a(n)/n`。
   对 `a = M` 得 `lim M(n)/n = sup_n M(n)/n`，即题目要的“极限等于 sup 的比值”。
   **状态：纸面**（未 Lean 化；Lean 化需要 `M` 的 `sSup` 与滤子极限，约 100+ 行）。
5. **必须写清的缺口**：“预算松弛 vs 真实容量”的差不能全归因共同实现：单头权重
   `w1(g) ≥ c` 的预算论证（Kiro）与正交打包（A2/A4 的 Walsh 正交）是两条不同的上界路线；
   前者给 `n/c`，后者给 `(n+1)²`，谁更紧取决于 `c(n)` 的衰减。

### 7.2 A5：Peres 噪声稳定性路线（外部条件逐条标注）

设定：`0 ≤ ε < 1/2`，`ρ = 1 − 2ε`；一个无冗余双射输送的各任务 `g_S` 仍正交归一；
近似 `g_S` 的 LTF `h` 满足 `⟨g_S, h⟩ ≥ ρ`。

- **外部定理 1（Peres 噪声稳定性）**：取翻转率 `1/(2d)`，高于 `d` 阶的 Fourier 平方尾
  `∑_{|T|>d} ĥ(T)² ≤ O(1/√d)`（引用 arXiv:math/0412377；本包**未**安装/形式化）。
  条件：`h` 是 `±1` 值函数、噪声为逐坐标独立翻转；对非均匀编码像集不适用。
- **推**：取 `d = O(ρ^{-4})` 使尾范数 ≤ `ρ/2`；则每个可读任务在低阶空间
  （`≤ d` 阶 Walsh 子空间）至少占 `ρ²/4`；由 **Bessel 不等式**（有限维，可机检但不是本包内容）
  得总数 `≤ 4ρ^{-2} ∑_{j ≤ min(d,n)} C(n,j)`，对固定 `ε` 是 `n` 的多项式（次数 `d`）。
- **反向（小误差）**：`W^{≤1}(h) ≥ 1/2` 给 `‖Π_{≤1} g_S‖ ≥ ρ − 1/√2`，故
  `ε < (1 − 1/√2)/2 ≈ 0.1464` 时仍为线性；恒等编码在 `ε = 1/4` 已可读所有三位任务。
- **可否证表述（“何处首次超线性”）**：固定 `ε`，定义
  `M_ε(n) := sup { k | 存在编码与 k 个任务、每个任务有 LTF h 使 ⟨g_S,h⟩ ≥ 1-2ε }`。
  则 A5 路线的断言是
  `M_ε(n) ≤ 4ρ^{-2} ∑_{j ≤ min(d(ρ),n)} C(n,j)`（`d(ρ) = O(ρ^{-4})`）。
  这条断言**可被单个显式见证推翻**：给出一个 `(n, ε, 编码, 任务族, LTF 头)`，使可读任务数
  超过上述多项式值（并给出严格间隔/⟨g,h⟩ 的下界证书）。反过来若要证明“首次超线性发生在
  `n ≤ N`”，需在该范围内逐点给出反例或证明。
  **攻击点**：①编码像集非均匀（Peres 的逐坐标噪声模型不适用）；②`ε` 随 `n → 1/2` 趋近
  （`d(ρ)` 爆炸，多项式次数趋于 `n`，界失去意义）；③任务不是 Walsh 特征（本路线要求正交归一）。
- **状态：纸面/外部**。本包**未**做 Peres 的数值核验，也**未**把 Peres 当 Mathlib 定理。
  注意 A4 只覆盖 `ε = 0` 的严格读数（`m ≤ (n+1)²`），不覆盖 `ε > 0` 的近似读数。

---

## 8. 未完成项 / PARTIAL 列表（如实报告）

1. **A1 第二项未做**：题书要求把“五维候选 941 → 两两正交七元组 40 → B1 通过 0”做成重放证书，
   并先验证“四点不可分筛选”的必要性。仓库里**没有**现成脚本能复现 941/40/0 这三个数
   （`scripts/kiro_m6_certificate.py` 只做 94,572 枚举与 `min w1`；`plan_v6/verify_v6.py` 也不含此链）。
   要补齐需要：独立枚举 5 元候选（941 个的口径需先确定）、构造 7 元两两正交集（40）、
   逐项核 B1 的 511 个联合矩并给覆盖证明。本轮**未做**。
2. **A3 的 Fekete 极限未 Lean 化**（纸面论证见 §7.1）；`HasK.add` 是机检的，`M(n)` 的
   `sSup` 形式与滤子极限未写。
3. **A5 全为纸面/外部**（Peres 未安装、未数值核验、未形式化）。
4. **A4 的 Forster 是显式外部假设**（本地无 cslib）。`a4_rank_le`、`a4_rank_le_feature`、
   `chi_sum_mul` 及全部 Walsh 结构**无外部假设**；`a4_forster_bound*`、`a4_not_all_parities_six`
   以 `ForsterRowOrthogonal` 为前提，未把外部定理当 Mathlib 定理。
5. **A6 的 Lean 部分**：恒等编码（`identity_reads_exactly_two`，已证）与 **NEW** 见证
   `a6_witness`（编码 `grid 372` 读出全部 4 个方向，`decide` 逐点核验）已 Lean 化。
   但“**最大 = 4 / 432 个编码读全 4 个 / 2712 个编码读 ≥3 个**”这些**全量统计结论**
   仅由有限穷举 + 本人的独立复核支持，**没有 Lean 证明**；穷举只覆盖 `Z3²` 与
   “每类每坐标自由可加分数”的读数模型。
6. **A4 的红队量词修正**：旧 `a4_literal_claim_refuted` 已 **WITHDRAWN** 并从 Lean 文件删除；
   NEW `a4_not_imply_sqrt` 只否定“对一切 `HasK n m` 有 `√(2^n) ≤ m+1`”的误读版本。
   “任意实值特征族至少需要 m 个特征”的完整形式未 Lean 化（只有 `a4_walsh_independent` 内核）。
7. **A4 的 `(n+1)²` 不紧**，`M(n)` 的线性/二次仍未决（见 §3.6）。
8. **A2 不是全局上界**（见 §5 边界）。

---

## 9. 文件清单（本包）

| 路径 | 说明 |
|---|---|
| `mathlib_env/MathlibEnv/V6/Capacity.lean` | **交付 Lean 模块**（59 个 theorem/lemma，0 退出码） |
| `plan_v6/runs/capacity/lean_check.log` | `lake env lean` 完整输出（含 59 条 `#check` 与 20 条 `#print axioms`） |
| `plan_v6/runs/capacity/RESULT.md` | 本文件 |
| `plan_v6/runs/capacity/a1_m6_cert_replay.log` | 94,572 枚举外部证书复放 |
| `plan_v6/runs/capacity/review_a6.py` / `review_a6.log` / `review_a6_summary.json` | 本人对 A6 穷举的独立复核（PASS） |
| `plan_v6/runs/capacity/sub_a2/` | A2 证书包（JSON/CSV/独立验证器/负数自测/README） |
| `plan_v6/runs/capacity/sub_a6/` | A6 穷举包（脚本/结果 JSON/CSV/README） |
| `plan_v6/runs/capacity/draft/` | 探针与修补脚本（不参与验收） |
