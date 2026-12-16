# 红队独立复核报告 — Track6_TransductionCongruence（Reviewer R6 / 零信任）

- **复核对象**：`lean/MathlibEnv\V3\Track6_TransductionCongruence.lean`（411 行，17 条 public theorem）
  SHA256 = `C6A2735CE1F8C09A54B5010AC7ABD4E2015A84244CB7512C25B0B90BB4BB3618`
- **题面**：`<build-workspace>/plan_v3\10_plan_v3_差异多维量化与跨学科结构探索.md` 第 57–68 行（试验场 6，V6.1①②③ / V6.2①② / V6.3①②）
- **合约**：`<build-workspace>/plan_v3\V3_AGENT_CONTRACT.md` v1（五条红线、口径铁律、§6 Track6 技术路线）
- **复核方式**：独立重编译 + **绕过 olean 缓存的 fresh elaboration**（把源码逐字节复制到 scratch 后 `lake env lean`）+ 私有公理审计脚本 + 逐条签名核对 + 自写攻击探针（`<build-workspace>/scratch\review6_probe.lean`，exit 0）
- **写入纪律**：**未修改任何 `.lean` 文件**。只写了 scratch 探针/审计副本与本报告；Track6 源码仅只读。

---

## 结论：**PASS-with-concerns**

理由：① 独立复跑 0 error、fresh elaboration 0 error 0 warning（排除缓存假通过）、禁用词 0；② 17/17 定理公理审计干净（仅 `propext, Classical.choice, Quot.sound`）；③ 逐条对题面，V6.1①–③ / V6.2①–② / V6.3①–② 的精确签名与题面语义一致，**无偷换、无弱化、无题面外额外假设**；④ 核心数学攻击（V6.1② 通用引理三矩阵复算、V6.1② 主定理满支撑的**必要性反例**、V6.1① 垃圾值分支与空类型、V6.1③ 严格正的来源、V6.3 位序/断崖/格雷相邻）**全部未能打破**，且我额外把 V6.1③ 的"严格正"精确算成 **2/3** 并形式验证；⑤ 只剩 5 条**建议级**问题（命名遮蔽、冗余假设、可加强陈述、题面一个 trivial 合取项未形式化、`decide` 可审计性），无致命/重要问题。

---

## 1. 复跑证据（独立执行，不引用作者报告）

### 1.1 `lake build`（题面指定命令）

```
cd /f/Leantest/mathlib_env && lake.exe build MathlibEnv.V3.Track6_TransductionCongruence
→ Build completed successfully (18255 jobs).  exit code 0
warning 仅环境级两类：(a) `imports Mathlib ... module system`（MathlibEnv 全体共有，非本文件缺陷）；
                   (b) Common.lean:202 既有 haveI 风格提示（红线 1 只读文件，非本模块代码）。
```

### 1.2 绕过缓存 fresh elaboration（关键：排除"缓存旧 olean 假通过"）

`lake build` 输出为 `Replayed`，即源码哈希未变时直接复用 olean。为做零信任复核，我把 Track6 源码**逐字节**复制到 scratch：

```
Get-FileHash 原文件 / scratch 副本 → SHA256 完全相同（IDENTICAL）
cd /f/Leantest/mathlib_env && lake.exe env lean <build-workspace>/scratch/review6_Track6_copy.lean
→ exit code 0，stdout/stderr 全空（0 error，0 warning）
```

即：整份源码（含全部 17 条证明）从零重新精化通过，不是缓存假通过。

### 1.3 官方验收脚本（私有副本，避免与其他 agent 抢临时文件）

```
python -c "...verify_v3.py → scratch/verify_v3_review6.py（替换 _tmp_verify_v3_axioms.lean → _tmp_verify_v3_review6.lean）..."
python <build-workspace>/scratch/verify_v3_review6.py MathlibEnv.V3.Track6_TransductionCongruence
→ [OK] Built MathlibEnv.V3.Track6_TransductionCongruence (411 lines, 17 public theorems, 0 forbidden words)
→ [PASS] All 17 theorems in MathlibEnv.V3.Track6_TransductionCongruence passed axiom audit cleanly (zero-axiom: 1)!
```

### 1.4 卫生自查

- 禁用词（整词）`sorry|admit|axiom|native_decide|unsafe|implemented_by|extern` → **0**（验收脚本全文扫描 + 人工 grep 双查）。
- `#check` / `#print` / 独立 `example` / `#eval` 残留 → **0**。
- `set_option` → **0**（没有 `maxHeartbeats` 放大、没有关 linter/autoImplicit 等掩盖机制）。
- 集成：`MathlibEnv/V3.lean:29` 已 `import ...Track6_TransductionCongruence`（只读确认）。

---

## 2. 逐条定理核对表（精确签名取源码实测）

### V6.1 —— 量化同余与"确定性动力学涌现随机性"

| 编号 | 定理 | 精确签名（要点） | 题面要求 | 判定 |
|---|---|---|---|---|
| V6.1① | `v6_1_i_quotient_dynamics_iff` | `(∃ fbar : B → B, ∀ x, q (f x) = fbar (q x)) ↔ ∀ x₁ x₂, q x₁ = q x₂ → q (f x₁) = q (f x₂)` | 商动力学存在 ⇔ f-同余 | **PASS**（方向与量词逐字一致） |
| V6.1②通用 | `v6_1_ii_condEntropy_eq_zero_iff` | `IsJointPMF P → (condEntropy P = 0 ↔ ∀ x y, P x y ≠ 0 → P x y = ∑ y', P x y')` | 自证通用刻画 | **PASS**（三矩阵独立复算一致，见 §3.1） |
| V6.1②主 | `v6_1_ii_joint_condEntropy_eq_zero_iff` | `hP : IsPMF P → hPpos : ∀ x, 0 < P x → (condEntropy (jointOf P f q) = 0 ↔ IsFCongruence f q)` | 满支撑 P 下 `condEntropy J = 0 ⇔ q 为 f-同余` | **PASS**（满支撑经反例验证为**数学必要**，见 §3.2；非削弱） |
| V6.1③ | `v6_1_iii_min_counterexample` | `∃ x₁ x₂ : Fin 3, q3 x₁ = q3 x₂ ∧ q3 (f3 x₁) ≠ q3 (f3 x₂)` | 最小非同余反例（Fin 3 移位 + 2 格量化） | **PASS**（`decide` 全枚举） |
| V6.1③ | `v6_1_iii_not_congruence` | `¬ IsFCongruence f3 q3` | 同上（否定形式） | **PASS** |
| V6.1③ | `v6_1_iii_pos_condEntropy` | `0 < condEntropy (jointOf unif3 f3 q3)` | 条件熵严格正（非空真） | **PASS**；且实际值 = **2/3**（我独立形式验证，见 §3.4） |

### V6.2 —— 差异缺损的不可逆单调累积

| 编号 | 定理 | 精确签名 | 题面要求 | 判定 |
|---|---|---|---|---|
| V6.2① | `v6_2_i_lostPairs_mono` | `{X Y Z} (f : X → Y) (g : Y → Z) : lostPairs f ⊆ lostPairs (fun x => g (f x))` | `lostPairs f ⊆ lostPairs (g∘f)` | **PASS**（任意类型，无附加假设） |
| V6.2② | `v6_2_ii_lostPairs_eq_empty_iff` | `{X Y} (f : X → Y) : lostPairs f = ∅ ↔ Function.Injective f` | 零缺损 ⇔ 单射 | **PASS**（两方向直接，无退化漏洞） |

### V6.3 —— 编码伪影账（标准二进制断崖 vs 格雷码保邻接）

| 编号 | 定理 | 精确签名 | 题面要求 | 判定 |
|---|---|---|---|---|
| V6.3① | `v6_3_i_bin4_hamming_cliff` | `hammingDist (bin4 7) (bin4 8) = 4` | `bin4 7` vs `bin4 8` 汉明距离高达 4 | **PASS**（实测 7=0111、8=1000，见 §3.5）；题面首合取项"自然序距离 1"未形式化（trivial，见 S4） |
| V6.3② | `v6_3_ii_gray4_injective` | `Function.Injective gray4` | 双射（单射形式） | **PASS**（`decide` 16×16 全表） |
| V6.3② | `v6_3_ii_gray4_bijective` | `Function.Bijective gray4` | 双射 | **PASS**（单射 + 基数 16 = 16，非纯 decide） |
| V6.3② | `v6_3_ii_gray4_adjacent` | `∀ k : Fin 15, hammingDist (gray4 k.castSucc) (gray4 (Fin.succ k)) = 1` | 所有相邻 k<15 汉明距离恒 1 | **PASS**（`decide` 15 case；探针复算 15/15 全为 1） |

**忠实度结论**：17 条 public theorem = **12 条编号目标定理 + 5 条辅助**（辅助：`v6_aux_two_terms_le_total`、`v6_1_ii_jointOf_isJointPMF`、`v6_1_iii_unif3_isPMF`、`v6_1_iii_unif3_pos`、`v6_3_ii_grayShift_injective`）。全部 7 个编号目标（V6.1①–③ / V6.2①–② / V6.3①–②）在**对象类型、量词范围、前提、结论方向**上与题面逐字对应；`IsFCongruence` 定义与题面 `∀x₁x₂, q x₁=q x₂ → q(f x₁)=q(f x₂)` 逐字一致；`jointOf` 与题面 `J(b₁,b₂)=Pr_P[q(X)=b₁ ∧ q(f(X))=b₂]` 语义一致（它就是把事件指示函数对 x 加权求和，f 确定性使 `q(f X)` 是 X 的函数）。

---

## 3. 核心数学攻击（逐点回应任务单）

### 3.1 V6.1② 通用引理的右端：是"太弱"还是"太强"？——**恰好正确**

手工推导（对 `IsJointPMF P`，各行质量 `m_x = ∑_y P x y ≥ 0`）：

- 逐项 `t(x,y) := -(P x y · logb 2 (P x y / m_x))`。若 `P x y = 0`：`0/m_x = 0`、`Real.logb 2 0 = Real.log 0 / log 2 = 0`，故 `t = 0`（**约定被正确处理**，且 `m_x=0` 时 `0/0=0` 也一样处理）。
- 若 `P x y > 0`：则 `0 < P x y ≤ m_x`（单点 ≤ 行和），故 `P x y / m_x ∈ (0,1]`，`logb 2 ≤ 0`，`t ≥ 0`。
- 因此 `condEntropy P = ∑ t = 0` ⇔ 每项 `t = 0`（非负项求和为零）。
- `t(x,y) = 0 且 P x y ≠ 0` ⇔ `logb 2 (P x y / m_x) = 0` ⇔ `P x y / m_x = 1` ⇔ `P x y = m_x`（用 `Real.eq_one_of_pos_of_logb_eq_zero`）。
- 故右端 `∀x y, P x y ≠ 0 → P x y = 行和` ⇔ "每行至多一个非零项"。若一行有两个非零项 `p, p'` 且都等于行和 `m`，则 `m ≥ p + p' = 2m > m` 矛盾。**所以右端既不太弱（行退化正是 `H(Y|X)=0` 的定义）也不太强（行和为零的空行被真空处理，零项不参与约束）**。

**小数据独立复算**（探针 §A，`review6_probe.lean` 中 `P1/P2/P3`，全部经 Lean 精化通过，未借用被审引理）：

| 矩阵 | `condEntropy` 独立算值 | 右端 | 与引理一致？ |
|---|---|---|---|
| `P1 = [[1/2,0],[0,1/2]]`（恒等） | **0**（`P1_entropy`） | 每个非零项 1/2 = 行和 1/2 ✓ | ✓ |
| `P2 = [[1,0],[0,0]]`（第二行全零，质量集中单点） | **0**（`P2_entropy`） | `(0,0)` 项 1 = 行和 1；第二行无真前提，真空 ✓ | ✓（专测"0 项 + 正行和 / 全零行"约定） |
| `P3 = [[1/4,1/4],[1/4,1/4]]`（独立均匀） | **1**（`P3_entropy`） | 每个 1/4 ≠ 行和 1/2，右端为**假**（`P3_rhs_false` 形式证明） | ✓ |

结论：**引理方向正确，无隐藏约定漏洞**。

### 3.2 V6.1② 主定理：满支撑是否真被用、是否必要？`jointOf` 是否就是题面概率？

- **`jointOf` 语义**：`jointOf P f q b₁ b₂ = ∑_x [q x=b₁ ∧ q(f x)=b₂] · P x`。因 `f` 是确定性函数，`q(f(x))` 是 `x` 的函数，该式逐值等于 `Pr_P[q(X)=b₁ ∧ q(f X)=b₂]`；`v6_1_ii_jointOf_isJointPMF` 证出总质量 = `∑ P x = 1`（**未用满支撑**，只用 `IsPMF`），语义无缺口。
- **满支撑被用到吗**：用到了，且**只在 ⇒ 方向**：`hPpos x₁`、`hPpos x₂` 用于把 `J(q x₁, q(f x₁))`、`J(q x₁, q(f x₂))` 从"非负"抬成"严格正"（`lt_of_lt_of_le (hPpos ·) (single_le_sum …)`），再用通用引理得两格都等于行和、与 `v6_aux_two_terms_le_total` 的"两格和 ≤ 行和"矛盾。⇐ 方向不需要满支撑（同余把整行质量压到单格）。
- **满支撑是否数学必要**：**必要，不可删**。探针给出具体反例（`review6_probe.lean` §B，全部 Lean 形式验证）：
  - `X = Fin 3`，`P = (1/2, 0, 1/2)`（`Pz_isPMF`，`x=1` 是零质量点）；
  - `q : Fin 3 → Fin 2`，`q 0 = q 1 = 0, q 2 = 1`；`f : 0↦0, 1↦2, 2↦2`；
  - `counter_not_congruence : ¬ IsFCongruence fz qz`（`q 0 = q 1` 但 `q(f 0)=0 ≠ 1=q(f 1)`）；
  - 但 `counter_joint_entropy_zero : condEntropy (jointOf Pz fz qz) = 0`（四个格子经 `J00/J01/J10/J11` 精确算成 `1/2,0,0,1/2`，每行恰好一个非零项）。
  - 即：**去掉 `hPpos` 后主定理为假**（零质量点可以偷偷切穿同余边界而不改变 J）。所以 `hPpos` 是实质前提、不是凑证明的额外假设；相对题面第 60 行"任意满支撑分布 `IsPMF P ∧ ∀x, 0<P x`"也完全一致。
  - 附：该命题的**最锐形式**是"P 的支撑上的同余"（`condEntropy J = 0 ↔ ∀x₁x₂, 0<P x₁ → 0<P x₂ → qx₁=qx₂ → qfx₁=qfx₂`）。题面明确要满支撑口径，作者按题面陈述，**没有暗中加强**；这只是一条"可陈述得更细"的建议，不是缺陷。

### 3.3 V6.1① 反向构造：垃圾值分支与 `[Nonempty B]`

- 构造 `fbar b := if h : ∃ x, q x = b then q (f (choose h)) else b`。"垃圾分支"`fbar b = b` 只在 `b ∈ B \ im(q)` 时命中；而待证等式 `q (f x) = fbar (q x)` 的求值点 `q x` **必在像里**，故 `dite` 必走左支，垃圾值**永不被消费**。证明里 `dite_eq_left hsome` 后由 `Classical.choose_spec hsome : q (choose _) = q x` + 同余 `hc _ _` 收尾，正确。
- **不需要 `[Nonempty B]`**：`B` 为空时，`q : X → B` 的存在迫使 `X` 为空（或前提直接不可满足），此时 `fbar := fun b => b : B → B`（空函数）存在、结论真空成立。探针实测两种退化：
  - `empty_X_quotient`：`X = Empty, B = Fin 1` → 商动力学存在（精化通过）；
  - `empty_B_quotient`：`X = Empty, B = Fin 0` → 两边真空成立（精化通过）。
- 与 Mathlib 比较（任务单提到"作者声称比 `factorsThrough_iff` 更强"）：Mathlib `Logic/Function/Basic.lean:846` 定义 `FactorsThrough (g : α → γ) (f : α → β) := ∀ a b, f a = f b → g a = g b`，`:895` 的 `factorsThrough_iff (g) [Nonempty γ] : g.FactorsThrough f ↔ ∃ e, g = e ∘ f`。令 `α=X, β=B, γ=B, g=q∘f, f_arg=q`，**数学内容与本定理完全相同**；本定理唯一的"更强"仅在于去掉了 `[Nonempty B]`（退化空 `B` 情形），且 `:841` 的 `Function.extend` 就是作者同款 `if h : ∃ a, f a = b then … else j b` 构造。所以"更强"之说**只能算边际成立**，本质是对 Mathlib 已有事实的重证（合约要求 public 自证定理，重证本身合规）。见 S2。

### 3.4 V6.1③ 的"严格正"：是算出来的还是推出来的？

**是推出来的，不是算出来的**：证明链为 `condEntropy (jointOf unif3 f3 q3) ≠ 0`（由主定理的 ⇒ 方向取逆否 + `v6_1_iii_not_congruence`）→ 再用 `MathlibEnv.Entropy.condEntropy_nonneg hJ`（前提 `hJ : IsJointPMF (jointOf unif3 f3 q3)`，由 `v6_1_ii_jointOf_isJointPMF` 提供）→ `lt_of_le_of_ne` 得 `0 <`。
- **前提检查**：`condEntropy_nonneg` 的 `IsJointPMF` 前提确实提供了；命名空间 `MathlibEnv.Entropy` 与 `EntropyAlgebra.lean:16` 的 `namespace MathlibEnv.Entropy` 一致；无循环依赖（主定理在其之前证完）。**该证明合法，但"非空真"的力度只到 `> 0`**。
- **我把它算成了具体值 2/3 并形式验证**（探针 §E）：
  - `JFF = JFT = 1/3, JTF = 1/3, JTT = 0`（`JFF/JFT/JTF/JTT` 四条经精化通过）；
  - 行和：`row(false)=2/3, row(true)=1/3`；`condEntropy = -( 1/3·logb(1/2) + 1/3·logb(1/2) + 1/3·logb 1 + 0 ) = 2/3`；
  - `unif3_condEntropy_value : condEntropy (jointOf unif3 f3 q3) = 2/3` **精化通过**（用 `Real.logb 2 (1/2) = -1` + `Real.logb_one`）。
  建议见 S3（可把定理加强为 `= 2/3`，不是缺陷）。

### 3.5 V6.3：位序、`7`/`8` 字面量、`decide` 真值表抽查

探针 `#eval` 实测（`review6_probe.lean`，exit 0）：

```
((7 : Fin 16).val, (8 : Fin 16).val)      = (7, 8)                  -- 字面量确实是 7/8
bin4 7  = [false, true, true, true]       -- 0111（第 0 位 = 最高位，与 docstring 一致）
bin4 8  = [true, false, false, false]     -- 1000
hammingDist (bin4 7) (bin4 8) = 4          -- V6.3① 断言核实
bin4 5 = 0101, bin4 6 = 0110, hammingDist = 2   -- 反向 sanity check（不是恒为 4）
gray4 7 = [false,true,false,false]  -- 0100
gray4 8 = [true,true,false,false]   -- 1100，hammingDist = 1
(Lisf.finRange 15).map (hammingDist (gray4 k.castSucc) (gray4 (Fin.succ k))) = [1×15]
(Lisf.finRange 16).map (gray4 k 的 4 位) = 16 个 4 位串全部互异（格雷码全表）
```

即：`bin4` 的 `Nat.testBit k.val (3 - i.val)` 确实使分量 0 = 最高位（7=0111、8=1000），断崖=4 与格雷相邻=1 均为真；`gray4` 16 个码字两两不同。`decide` 用法是**穷举真值表**（4 个 `decide`：`Fin 15` 15 case、`Fin 16` 16×16 对函数相等比较等），规模 ≤ 数千 case，符合合约 §5.5"`decide` 允许（小规模有限枚举）"；但不是"结构性解释"，见 S5。

---

## 4. 反例 / 边界情形（全部在 scratch 探针中形式验证，未写入 V3 目录）

| # | 边界 | 结果 |
|---|---|---|
| B1 | `X` 为空（`Empty`） | `IsPMF` 不可能（空和 = 0 ≠ 1），通用引理/主定理前提不可满足 → 真空；V6.1① 空 `X` 时商动力学存在（`empty_X_quotient` 通过） |
| B2 | `B` 为空（`Fin 0`） | 迫使 `X` 为空；同余真空成立、`∃ fbar : Fin 0 → Fin 0` 成立（`empty_B_quotient` 通过）→ **不需要 `[Nonempty B]`** |
| B3 | `B = Fin 1`（单格量化） | 必然同余；主定理 ⇐ 方向给 `condEntropy (jointOf unif2 id q1) = 0`（`fin1_main_theorem` 通过） |
| B4 | 非满支撑 `P = (1/2,0,1/2)` | **主定理去掉 `hPpos` 后为假**（§3.2；`counter_not_congruence` + `counter_joint_entropy_zero` 同时通过） |
| B5 | 全零行 / 零项 + 正行和 | `P2 = [[1,0],[0,0]]`：`condEntropy = 0`、行和/零项约定无漏洞（§3.1） |
| B6 | `Fin 0 / Fin 1` 退化 | 无 `Fin 0` 型病态；`Fin 1` 下 V6.1③ 类反例不可能（单格）但 V6.1①② 仍良构 |

---

## 5. 问题清单（按严重度）

### 致命：0 条

无假命题、无 `sorry`/公理偷渡、无禁用词、无缓存假通过（fresh elaboration 0 error）、17/17 公理干净、无命题弱化。

### 重要：0 条

无题面外额外假设、无"任意→特定/均匀"偷换、无把"所有"缩成"部分"、无结论方向偷换。唯一看起来像"额外假设"的 `hPpos`（满支撑）经**反例证明为数学必要**，且与题面第 60 行完全一致。

### 建议：5 条

| ID | 位置 | 现象 | 影响 | 怎么修 |
|---|---|---|---|---|
| S1 | `Track6…lean:381-382`（`def hammingDist`） | 与 Mathlib 已有 `_root_.hammingDist`（`Mathlib/InformationTheory/Hamming.lean:41`，`#{i | x i ≠ y i}`）**同名**，语义相同但本文件另起炉灶。探针里一旦 `open` 两个 namespace 就出现 `Ambiguous term hammingDist`（已实测复现）。 | 轻（本文件内无歧义，因为限定在 `MathlibEnv.V3.Track6`）。下游若同时 `open` 会撞名；也造成"重复造轮子"印象。 | 三选一：① 改用 `_root_.hammingDist`（`Fin 4 → Bool` 上逐值相同，`decide` 仍可用）；② 本地重命名为 `hammingDist4`；③ 保留本地定义但在 docstring 注明"与 Mathlib `_root_.hammingDist` 同名/等价、为自包含而独立定义"。**不必改任何定理陈述。** |
| S2 | `Track6…lean:57-60`（V6.1① 的四个类型类假设）＋文件头/任务单"比 `factorsThrough_iff` 更强"的口径 | `[Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]` 在证明里**全未使用**（只用 `classical` + `Classical.choose`；`if h : ∃ x, q x = b` 对任意 `B` 也可判定）。且与 Mathlib `factorsThrough_iff`（需 `[Nonempty γ]`）相比，本定理唯一"更强"处只是去掉了 `[Nonempty B]`（空 `B` 退化情形），数学内容相同；`Function.extend` 已给出同款构造。 | 很轻。冗余 assumption 可能误导引用者以为需要有限性；"更强"表述容易被记成"独立发现"。 | ① 删掉四个无用 instance（定理更强、更干净），或保留以对齐题面"有限"语境但在 docstring 说明"仅为语境、证明未用"；② 把"更强"改为"比 Mathlib 版本少 `[Nonempty B]` 前提（退化空 `B`）"。 |
| S3 | `Track6…lean:320-335`（`v6_1_iii_pos_condEntropy`） | "严格正"是**推出来**的（`≠0` + `condEntropy_nonneg` + `lt_of_le_of_ne`），不是算出来的；实际值精确为 **2/3**（我已形式验证 `unif3_condEntropy_value`）。 | 很轻。证明完全合法且前提（`IsJointPMF`）齐备；只是"非空真"的证据力度可以更强。 | 可选把定理加强为 `condEntropy (jointOf unif3 f3 q3) = 2/3`（能量守恒、算术干净），或保留 `> 0` 但把 2/3 写进 docstring 作为"实际值"。不改也不影响 PASS。 |
| S4 | `Track6…lean:384-387`（V6.3①） vs 题面第 67 行 | 题面 V6.3① 是合取："`bin4 7` 与 `bin4 8` 在自然序上距离为 1，**但**汉明距离高达 4"。形式化只陈述了汉明距离 = 4，未陈述"自然序距离为 1"。 | 很轻（"8 − 7 = 1" 是 trivial 事实，且 7/8 字面量已由公式固定；数学信息量全在汉明距离）。 | 可选加一条 `example : (8 : Fin 16).val = (7 : Fin 16).val + 1` 或 `(8:Fin 16) = (7:Fin 16)+1`；否则在文件头注明"题面首合取项为字面事实，本文件只形式化其非平凡部分"。 |
| S5 | `Track6…lean:386, 390, 394, 406`（4 处 `decide`） | `gray4_injective`（16×16 对函数相等全表）、`grayShift_injective`（16×16）、`gray4_adjacent`（15 case）、`bin4_hamming_cliff`（1 case）均以 `decide` 穷举，无结构解释。 | 很轻。合约 §5.5 明确允许 `decide` 小规模枚举；数值我已独立 `#eval` 复核全对。 | 可选：`gray4` 双射改走结构证明（如用 `grayShift` 的异或结构/显式逆 `k ↦ …`），或在 docstring 标注"本定理由 `decide` 穷举 16×16 真值表验证（非结构性证明）"，便于审计者知道证据类型。 |

> 另有 **2 条非缺陷的口径提醒**（不计入问题条数）：
> N1. `verify_v3.py` 把 5 条辅助定理也计入 "17 public theorems"；Lead 写总账时若按"目标定理"统计，Track6 应为 **12 条目标定理 / 7 个编号目标**（V6.1①×1、V6.1②×2、V6.1③×3、V6.2①×1、V6.2②×1、V6.3①×1、V6.3②×3），不要与 17 混用。
> N2. 满支撑的**最锐形式**是"支撑上的同余"（零质量点天然不可见）；题面明文要求满支撑，作者按题面陈述，不算削弱，也不必改；若 Lead 在总报告中引用，请勿简写成"任意分布"。

---

## 6. 实际攻击记录（攻过但**没能打破**的点）

探针：`<build-workspace>/scratch\review6_probe.lean`（exit 0，0 error；不含任何进入 V3 目录的代码）。

| # | 攻击 | 探针结果 | 结论 |
|---|---|---|---|
| A1 | V6.1② 通用引理：右端是否"太强"（行和 0 的空行） | `P2 = [[1,0],[0,0]]`：第二行全零，右端真空成立、`condEntropy = 0`；零项 + 正行和的项 `0*logb(0)=0` 被正确处理 | 未打破 |
| A2 | V6.1② 通用引理：右端是否"太弱"（漏掉某种正熵情形） | `P3 = 全 1/4`：右端形式为假（`P3_rhs_false`），`condEntropy` 独立算 = 1 | 未打破（方向正确） |
| A3 | V6.1② 通用引理：`Real.logb 2 0 = 0` / `Real.log 0 = 0` 约定会不会造成"假零" | 逐项 `t ≥ 0` 且 `t=0 ⇔ p=0 或 p=行和`；三矩阵复算无假零（P1/P2 零、P3 非零） | 未打破 |
| A4 | V6.1② 主定理：`jointOf` 是否真等于题面概率 | 逐值 = `∑_x [事件]·P x`；总质量 = 1（`jointOf_isJointPMF`，只用 `IsPMF`）；`J` 四格在反例中精确算出 `1/2,0,0,1/2` | 未打破 |
| A5 | V6.1② 主定理：去掉满支撑能否仍真（假设是否可删） | **反例成立**：`P=(1/2,0,1/2)`、非同余 `qz`、但 `condEntropy(jointOf)=0` → 去掉 `hPpos` 命题为假 | **攻击成功（但这是"确证假设必要"，不是文件缺陷）**；满支撑已被用到且不可删 |
| A6 | V6.1①：空/退化类型 + 垃圾值分支 | `X=Empty,B=Fin 0/Fin 1` 商动力学存在；垃圾分支只在 `b ∉ im q` 命中且永不被消费 | 未打破 |
| A7 | V6.1①："比 `factorsThrough_iff` 更强"是否夸大 | 数学内容与 Mathlib 版相同，仅去 `[Nonempty B]` | 口径偏强（记 S2），非数学错误 |
| A8 | V6.1③ 严格正：是否只是"非零 + 非负"包装、`condEntropy_nonneg` 前提是否齐 | 前提 `hJ : IsJointPMF` 齐备；实际值 `= 2/3` 已形式验证 | 未打破（且找到可加强点 S3） |
| A9 | V6.3：`bin4 7`/`bin4 8` 字面量与位序 | `#eval`：(7,8)、7=0111、8=1000、汉明=4；sanity：5=0101、6=0110、汉明=2 | 未打破 |
| A10 | V6.3：格雷码相邻性是否"全表"、双射是否只有单射 | 15/15 相邻汉明=1；16 个 gray 码字全互异；`Bijective` 走"单射 + 基数"（非纯 decide） | 未打破 |
| A11 | V6.3：`hammingDist` 定义是否偷换度量 | 与 Mathlib `_root_.hammingDist` 语义相同（逐位不等计数），只是同名/重定义 | 未打破（记 S1） |

---

## 7. 诚实度 / 结构质量

1. **编号 ↔ 定理名 ↔ 内容对照**：文件头 6–22 行的表格与源码逐条一致（V6.1① `v6_1_i_quotient_dynamics_iff`；V6.1② `v6_1_ii_condEntropy_eq_zero_iff` + `v6_1_ii_joint_condEntropy_eq_zero_iff`；V6.1③ `v6_1_iii_min_counterexample`/`not_congruence`/`pos_condEntropy`；V6.2① `v6_2_i_lostPairs_mono`；V6.2② `v6_2_ii_lostPairs_eq_empty_iff`；V6.3① `v6_3_i_bin4_hamming_cliff`；V6.3② `gray4_injective`/`bijective`/`adjacent`），无错配。
2. **docstring 一致性**：`IsFCongruence`/`jointOf`/`bin4`/`gray4`/`hammingDist` 的 docstring 与定义逐字相符（尤其 `bin4` "第 i 分量是第 3−i 位（高位在前）"已被 `#eval` 证实）；`v6_1_ii_condEntropy_eq_zero_iff` 的"每行至多一个非零项"分句正确；`grayShift` 的 `Fin 16` 封闭性证明合理（`Nat.xor_lt_two_pow` + `Nat.shiftRight_le`）。
3. **无 `#check`/`#print`/`example`/`#eval` 残留**；无 `private` 目标定理（全部 public `theorem`，名字带题号前缀）；无 `set_option` 掩盖；无 `maxHeartbeats` 放大。
4. **`decide` 使用**：4 处、规模 ≤ 数千 case，符合合约 §5.5；数值已由独立 `#eval` 复核（§3.5）。`gray4_bijective` 用"单射 + `Fintype.card` 算术"而非纯 decide，是加分项。
5. **辅助定理**：5 条辅助均带 `v6_` 前缀、命名清晰；`v6_aux_two_terms_le_total` 是独立小引理（非负权两格和 ≤ 总和），无隐藏假设。
6. **红线合规**：未触碰 `Common.lean`/`EntropyAlgebra.lean` 等封版文件（只 import）；namespace/文件尾符合合约 §3 骨架（`namespace MathlibEnv.V3.Track6` … `noncomputable section` … 411 行 `end`）。

---

## 8. 复核者声明

- 本报告由 R6 独立完成，**未与 Track6 作者交换证明细节**，未采信作者报告中的任何断言；所有关键断言均以 `lake build` / fresh `lake env lean` / 私有 `verify_v3.py` / 自写 scratch 探针复核。
- **未修改任何 `.lean` 文件**；scratch 产物（`review6_probe.lean`、`review6_Track6_copy.lean`、`verify_v3_review6.py`）不交付、可随时删除。
- 关键证据可复现：fresh elaboration 命令见 §1.2（exit 0，空输出）；探针命令 `cd /f/Leantest/mathlib_env && lake.exe env lean <build-workspace>/scratch/review6_probe.lean`（exit 0）。
