# 红队独立复核报告 — Track4_MarginalContextuality（Reviewer R4 / 零信任）

- **复核对象**：`lean/MathlibEnv\V3\Track4_MarginalContextuality.lean`（338 行，17 条 public theorem + 5 条 private lemma）
- **题面**：`<build-workspace>/plan_v3\10_plan_v3_差异多维量化与跨学科结构探索.md` 第 41–46 行（试验场 4，V4.1①–③ / V4.2）
- **合约**：`<build-workspace>/plan_v3\V3_AGENT_CONTRACT.md` v1（五条红线、口径铁律、§6 Track4 技术路线）
- **复核方式**：独立重编译（`lake build` + 绕过 olean 缓存的 fresh `lean` 再精化）+ 官方验收脚本私有副本（独立公理审计）+ 逐条 `#check @...` 精确签名核对 + 自写外部数学攻击（Python：20 000 随机非均匀 `p` 暴力验证、`Fraction` 精确有理数边缘核算、HiGHS 线性规划全局可行性判定、两腿显式耦合构造）
- **写入纪律**：本复核**未修改任何 `.lean` 文件**。只写了 `scratch\review4_*.{py,lean,txt}` 探针/审计/攻击产物与本报告；Track4 源码全程只读（复核结束时 SHA256 未变，见 §1.5）。

---

## 结论：**PASS**

- **0 条致命、0 条重要、5 条建议**。
- 独立复跑 0 error（fresh elaboration 也 0 error）；禁用词全文（含注释）0 命中；17/17 公理审计干净（仅 `propext, Classical.choice, Quot.sound`）。
- 逐条对题面：V4.1① 的量化域**显式就是 `Bool`**（不是"泛型语句 + `decide` 偷证"）；V4.1② 的三组单变边缘**经独立精确核算确实两两一致**（本题最大假证风险未成立），且用 LP 独立确认全局不可行、再用"任取两腿必有全局解"的显式构造证明非空真；V4.2①②③ 的全部数值（1D 12 个值、2D 24 个值、8 点支撑二分、8 点逐项 `1/4`）经独立精确复算全部吻合。
- V4.1③ 采用"文件头注释 + 不 import"的文档式对比，**合约 §6 第 182 行对此有明文豁免**（"可 import Track5b 只作对比文档，不必证桥"），故判定可接受；仅留建议级补强项。

---

## 1. 复跑证据（独立执行，非引用作者报告）

### 1.1 `lake build`（增量，0 error）

```
cd /f/Leantest/mathlib_env
/f/Leantest/lean-4.36.0-windows/bin/lake.exe build MathlibEnv.V3.Track4_MarginalContextuality
→ Build completed successfully (18253 jobs).   exit code 0
```
warning 仅两类：(a) 全环境级 `imports Mathlib ... module system` 提示（每个文件都有，非本文件问题）；(b) **本文件 301:59 / 301:63 死 tactic linter 警告**（`<;>` 与最后一个 `norm_num` 未被执行，见 S3）。

### 1.2 绕过 olean 缓存的 fresh elaboration（排除"缓存旧 olean 假通过"）

```
cd mathlib_env && lake.exe env lean MathlibEnv/V3/Track4_MarginalContextuality.lean
→ EXIT=0；输出 9 行，全部为 301:59/301:63 的 dead-tactic 警告，0 error
→ 日志：<build-workspace>/scratch\review4_freshcheck.txt
```

### 1.3 官方验收脚本（私有副本，避免与其它 agent 抢临时文件）

```
python <build-workspace>/scratch/verify_v3_review4.py MathlibEnv.V3.Track4_MarginalContextuality
→ [OK] Built MathlibEnv.V3.Track4_MarginalContextuality (338 lines, 17 public theorems, 0 forbidden words)
→ [PASS] All 17 theorems in MathlibEnv.V3.Track4_MarginalContextuality passed axiom audit cleanly (zero-axiom: 0)!
```

### 1.4 禁用词 / 垃圾 / 公理逐条

- 禁用词 `sorry|admit|axiom|native_decide|unsafe|implemented_by|extern`：**全文（含注释、docstring）0 命中**。
- `#check` / `#print` / `example` / `set_option` / `decide`：**文件内 0 出现**（探针里的 `#check` 在 `scratch`，不进交付物）。
- 独立 `#print axioms`（10 条关键定理，探针 `scratch/review4_axioms.lean`）：全部为 `[propext, Classical.choice, Quot.sound]`，无一越界；`zero-axiom: 0` 表示 17 条都至少依赖允许集合中的公理（正常，非缺陷）。

### 1.5 集成与文件指纹

- `MathlibEnv/V3.lean:27` 已 `import MathlibEnv.V3.Track4_MarginalContextuality`（Lead 侧串联已就位，只读确认）。
- 复核期间源码未变：`SHA256 = AAE7E9C84CCA5135913525CD1E3DDC5ACC21F563819F23722ECA74EA42BC0277`。

---

## 2. 逐条定理核对表（精确签名取 `#check @...` 实测输出）

辅助记号：`p P : Bool → Bool → Bool → ℝ`，`M a b = if a = b then 1/20 else 9/20`。

### V4.1 —— 三角形挫败不等式 + 局部全合法/全局无解

| 编号 | 定理 | 精确签名（实测） | 题面要求 | 判定 |
|---|---|---|---|---|
| V4.1① aux | `diffProb12_eq_marg` | `∀ (p : Bool→Bool→Bool→ℝ), diffProb12 p = ∑ a, ∑ b, marg12 p a b * (if a≠b then 1 else 0)` | 差异概率可由 12-边缘读出 | PASS（23/13 同） |
| V4.1① | `v4_1_triangle_frustration` | `∀ (p : Bool→Bool→Bool→ℝ), IsJointPMF3 p → diffProb12 p + diffProb23 p + diffProb13 p ≤ 2` | 任意三变量**布尔**联合分布满足不等式 | PASS（量化域显式 `Bool`，无泛型偷换） |
| V4.1② aux | `M_nonneg` / `M_sum_eq_one` / `M_isJointPMF` | `∀ a b, 0 ≤ M a b`；`∑ a, ∑ b, M a b = 1`；`MathlibEnv.IsJointPMF M` | `M` 是合法二元分布 | PASS |
| V4.1② aux | `M_row_sum` / `M_diffProb` | `∀ a, ∑ b, M a b = 1/2`；`∑ a, ∑ b, M a b * (if a≠b then 1 else 0) = 9/10` | 单变量边缘各 `1/2`；差异概率 `9/10` | PASS |
| V4.1② | `v4_1_no_global_extension` | `¬∃ P, IsJointPMF3 P ∧ (∀ a b, marg12 P a b = M a b) ∧ (∀ b c, marg23 P b c = M b c) ∧ (∀ a c, marg13 P a c = M a c)` | 三组两两一致边缘无任何全局 `IsJointPMF3` 扩展 | PASS（非空真，见 §3-B） |
| V4.1③ | （无定理，文件头注释 22–31 行） | 注释明示 `Track5b.loc_moore_extensive : W ⊆ LocReconSet W J`（集合层扩张、永不空）vs 本文件概率层空集坍缩 | 对比并明示质变 | **可接受**（合约 §6 第 182 行明文豁免机检桥；建议 S2 补强） |

### V4.2 —— 1-单形两两边对 3-超边失明

| 编号 | 定理 | 精确签名（实测） | 题面要求 | 判定 |
|---|---|---|---|---|
| V4.2① aux | `v4_2_evenParity_isJointPMF3` / `v4_2_oddParity_isJointPMF3` | `IsJointPMF3 evenParity`；`IsJointPMF3 oddParity` | 二者各四个 `1/4` 点 | PASS |
| V4.2① | `v4_2_one_dim_marginals` | `(∀ a, marg1 evenParity a = 1/2) ∧ (∀ a, marg1 oddParity a = 1/2) ∧ (∀ b, …marg2…) ∧ (∀ c, …marg3…)`（6 合取） | 全部 1D 边缘逐点 `1/2` | PASS（2 值×3 变量×2 分布 = 12 值全核） |
| V4.2① | `v4_2_two_dim_marginals` | `(∀ a b, marg12 evenParity a b = 1/4) ∧ …`（6 合取覆盖 12/23/13×偶/奇） | 全部 2D 边缘逐点 `1/4` | PASS（4 值×3 对×2 分布 = 24 值全核） |
| V4.2① | `v4_2_marginals_identical` | `marg1 evenParity = marg1 oddParity ∧ … ∧ marg13 evenParity = marg13 oddParity`（6 条函数等式） | 全部 1D 与 2D 边缘**作为函数完全相等** | PASS（`funext` 由逐点式汇总，无缺口） |
| V4.2② | `v4_2_support_disjoint` | `∀ x y z : Bool, ¬(evenParity x y z ≠ 0 ∧ oddParity x y z ≠ 0)` | 支撑集完全不交 | PASS（8 点穷尽） |
| V4.2③ | `v4_2_tv_distance` | `(∑ x, ∑ y, ∑ z, |evenParity x y z − oddParity x y z|) / 2 = 1` | TV `= 1` | PASS（8 点逐项 `1/4`，和 `2`，除 `2` 得 `1`） |

**忠实度结论**：17 条 public theorem = **7 条题面编号目标定理**（`triangle_frustration`、`no_global_extension`、`one_dim_marginals`、`two_dim_marginals`、`marginals_identical`、`support_disjoint`、`tv_distance`）+ **10 条辅助/桥接**（`diffProb12/23/13_eq_marg`、`M_nonneg`、`M_sum_eq_one`、`M_isJointPMF`、`M_row_sum`、`M_diffProb`、`v4_2_evenParity/oddParity_isJointPMF3`）。7 个编号目标在量词域、前提、结论方向与常数上与题面逐字对应；无"任意"改"特定"、无"所有"缩成"部分"、无题面外额外假设。

---

## 3. 数学攻击记录（重点：V4.1 两条）

### A. V4.1① 三角形挫败不等式 — 未能打破

1. **量化域**：`#check` 实测结论开头是 `∀ (p : Bool → Bool → Bool → ℝ)`，`IsJointPMF3` 的 `[Fintype ι]` 泛型结构在此处被实例化为 `Bool`；语句**不是**"泛型 `Fintype ι` + `decide`"，故不存在"对 Bool 才成立的假泛化"式假证。文件也从未声称一般有限类型成立（题面第 43 行本来就写"布尔"），对一般有限类型该上界应为 3（取 `ι = Fin 3`、`p` 集中在 `(0,1,2)` 即三对全不等），Bool 限制是**本质**的，见建议 S5。
2. **8 种 Bool 三元组穷尽性**：`tri_ind_le_two` 证明体为 `cases x <;> cases y <;> cases z <;> norm_num`，即 2×2×2 = **8 个分支全覆盖**，`(true,false,true)` 这类分支当然在内。外部独立复核：逐点枚举 8 点得"#不等对"取值集合恰为 `{0, 2}`（不可能为 1 或 3），故逐点指示之和 `≤ 2` 恒成立。
3. **是否偷用 `∑p = 1`**：**用了，且合法**——右端化归为 `∑ p·2 = 2·(∑p) = 2` 的最后一步是 `sum_triple_mul_two` + `hp.sum_eq_one`（源码 187–189 行），不是隐藏假设；`hp.nonneg` 用于逐点乘正常数放缩（159–163 行），同样合法。
4. **纸笔手算非均匀 `p`**（要求项）：
   - 取 `p` 在 `(true,true,false)` 与 `(false,false,true)` 各 `1/2`。点 `(T,T,F)`：`x≠y`=0、`y≠z`=1、`x≠z`=1 → 指示和 2；点 `(F,F,T)` 同样 0+1+1=2。故 LHS `= 2·(1/2+1/2) = 2`，**恰好取等**，不等式成立且这是 Bool 上的紧界（证明中的 `≤ 2·∑p` 放缩是 sharp 的，不能再收紧）。
   - 另取均匀 `p ≡ 1/8`：每对不等概率各 `1/2`，LHS `= 3/2 ≤ 2`。
   - 外部暴力：20 000 组随机 Dirichlet/Hat 非均匀 `p`，`max(diffProb12+diffProb23+diffProb13) = 1.996731906436 ≤ 2`，无一反例。
5. **玩具探针**：`scratch/review4_probe.lean` 在 Bool 上重算上述紧例（`simp`/`norm_num` 直接通过，无缺口）；`diffProb*` 的 `[DecidableEq ι]` 是定义参数，所有目标定理都在 `Bool` 的规范实例下实例化，**没有** `Classical.propDecidable` 与 `Bool.decEq` 的 defeq 陷阱残留（fresh elaboration 0 error + 公理审计干净进一步佐证；作者记录的该坑在最终产物中不可见）。

### B. V4.1② 局部全合法、全局无解 — 未能打破（并确认非空真）

1. **`M`  legality**：对角 `1/20` ×2 + 非对角 `9/20` ×2 → 总和 `20/20 = 1`，全部非负；行和 = `∑b M a b = 1/2`，由对称性 `M a b = M b a` 列和也 = `1/2`；`Pr[≠] = 2·(9/20) = 9/10`。全部由 Lean 定理 + 我用 `Fraction` 精确复算双重确认。
2. **★ 三组边缘两两一致性（本题最大假证风险）—— 结论：确实一致，风险不成立**。三腿为 `(X₁,X₂)=M`、`(X₂,X₃)=M`、`(X₁,X₃)=M`，共享变量处需满足：
   - `marg12` 的第 1 边缘 `(a ↦ ∑b M a b) = [1/2,1/2]` vs `marg13` 的第 1 边缘 `(a ↦ ∑c M a c) = [1/2,1/2]` → 相等；
   - `marg12` 的第 2 边缘 `(b ↦ ∑a M a b) = [1/2,1/2]` vs `marg23` 的第 1 边缘 `(b ↦ ∑c M b c) = [1/2,1/2]` → 相等；
   - `marg23` 的第 2 边缘 `(c ↦ ∑b M b c) = [1/2,1/2]` vs `marg13` 的第 2 边缘 `(c ↦ ∑a M a c) = [1/2,1/2]` → 相等。
   即三条共享边缘全部是"常量 `1/2`"，两两严格一致（外部 `Fraction` 精确核算，逐条 True）。**故命题不是因平凡理由空真。**
3. **全局可行性（另一条独立证伪路线）**：把 8 个未知量 `P(x,y,z) ≥ 0` 的 12 条边缘等式交给 HiGHS 线性规划：`linprog status: 2 (Infeasible)` → 外部独立确认"不存在全局联合分布"。
4. **非空真（更深一层）**：只保留**任取两腿**（如 12 + 23）时，显式构造 `P(a,b,c) = M(a,b)·M(b,c)/marg2(b)`（`marg2(b)=1/2>0`）是合法 `IsJointPMF3`，两腿都精确等于 `M`、总质量 1、全非负（我用 `Fraction` 精确验证）。此时第三腿 13 算得 `(41/100, 9/100; 9/100, 41/100) ≠ M`。**这说明假设组不是自身矛盾，唯一障碍正是三角形挫败**，V4.1② 是非空真、且"局部全合法（任两腿可同时实现）→ 全局无解"的相变语义成立。
5. **结论推导链**：`marg12/23/13 = M` ⇒ 三个 `diffProb = 9/10`（经 `diffProb*_eq_marg`）⇒ 和 `= 27/10 = 2.7 > 2` ⇒ 与 V4.1① `≤ 2` 矛盾（`linarith`）。源码 232–252 行逐句核对，推导链与 comment 中"`3·9/10 = 27/10 > 2`"一致，无跳步。

### C. V4.1③ 对比 Track5b — 判定"可接受（合约豁免）"

- 合约 §6 第 182 行原文："V4.1③：在文件头注释写清'集合层 `Track5b.loc_moore_extensive` 永不空 vs 概率层可坍缩为空集'；**可 import Track5b 只作对比文档，不必证桥**。" 文件恰好采用此口径（22–31 行），并**主动披露**"本文件不 import Track5b：上面的对比是文档性说明，不需要证明桥引理"，属诚实披露而非掩盖。
- 题面第 45 行"对比 … 明示 … 质变"在注释中得到明示（贴出 `W ⊆ LocReconSet W J` 的集合层含义与概率层空集坍缩的对照）。故按合约**可接受**；附建议 S2（若 Lead 采用"题面要求机检"的更严口径，可加一条对比定理，但会引入 Track5b 依赖，与"文件间零依赖优先"风格冲突，需 Lead 决定）。

### D. V4.2 parity 两两边 ⇄ 3-超边失明 — 未能打破

- **1D**：12 个值（2 值 × 3 变量 × 2 分布）全部精确 `1/2`（`Fraction` 复算 + Lean 全称/枚举）；偶/奇分布固定一个坐标后另两坐标中恰有 2 组合法、各 `1/4`。
- **2D**：24 个值（4 值 × 3 对 × 2 分布）全部精确 `1/4`（固定两坐标第三坐标唯一决定、质量 `1/4`）。
- **支撑**：偶 = `x⊕y⊕z=false` 的 4 点、奇 = 4 点，|supp| = 4 + 4 = 8 点穷尽且不相交（python 枚举 + Lean 8 分支）。
- **TV**：8 点逐项 `|even − odd| = 1/4`（偶数点 `|1/4−0|`，奇数点 `|0−1/4|`），和 `= 2`，`∑|p−q|/2 = 1` 精确成立。
- **"3-超边"侧**：支撑不交 + `TV = 1` 已逻辑蕴含两分布不同（右侧区分只能来自 3 权重合信息）；但文件**没有**一条显式"`evenParity ≠ oddParity` / 3 体可区分"的定理，见建议 S4（2 行可补，当前不影响任何结论真值）。

---

## 4. 问题清单（按严重度）

### 致命：0 条

无假命题、无 `sorry`/`axiom` 偷渡、无禁用词、无证明绕过；① 的量化域显式 `Bool`，不存在"泛型语句 + `decide` 假证"；fresh elaboration 0 error、17/17 公理干净。

### 重要：0 条

无题面外额外假设、无把"任意"改"特定"、无把"所有"缩成"部分"、无结论方向/常数偷换。V4.1② 问题的最大风险"三组边缘不一致导致空真"经独立精确核算**不成立**（边缘两两一致，且"任两腿必有解"证明障碍只来自三角挫败）。

### 建议：5 条

| ID | 位置 | 现象 | 影响 | 怎么修 |
|---|---|---|---|---|
| **S1** | `Track4_MarginalContextuality.lean:213-221`（`M_row_sum`）与文件头 13–15 行"两个单变量边缘各 `1/2`…三组边缘两两一致" | "三组边缘两两一致"目前只是**文档断言**：`M_row_sum` 只给出行和，缺列和与"三腿共享边缘相等"的机检定理。我用手算 + `Fraction` 精确核算 + 两腿耦合构造已确认其为真（§3-B2/B4），但这恰是本文最需要机器见证的非空真依据。 | 轻（叙述正确但未被 Lean 覆盖；若未来有人改 `M` 而忘改注释，会变成假叙述）。 | 补 2 条小定理：`theorem M_col_sum (b : Bool) : (∑ a, M a b) = 1/2`（`cases b <;> simp [M] <;> norm_num`）与 `theorem v4_1_two_leg_marginals_consistent : (∀ a, ∑ b, M a b = ∑ c, M a c) ∧ (∀ b, ∑ a, M a b = ∑ c, M b c) ∧ (∀ c, ∑ b, M b c = ∑ a, M a c)`（或更强的"任两腿存在公共 `IsJointPMF3` 扩展"定理，把 §3-B4 的构造机检化）。**不改现有定理陈述**，只加辅助定理。 |
| **S2** | `Track4_MarginalContextuality.lean:22-31`（V4.1③ 对比段） | 对比为纯注释、无机检桥。按合约 §6 明文豁免**可接受**；但注释中"集合层扩张性 ⇒ 重构集永不空"的非空性来自约束本身由全局 `W` 生成，而 V4.1② 的三腿边缘是**外部指定**的——两者约束来源不对称，"质变"的严格对照需要额外定义（集合层若也允许外部指定的两两边约束，同样可以不可满足，如三变量异或奇偶约束）。 | 很轻（文档叙述；不影响任何定理）。 | 建议在注释里加一句"约束来源不对称"的限定，避免后续报告把它升格为严格同构；若 Lead 要求机检桥，可 import Track5b 加一条 `example`/theorem 做对照，但注意合约"文件间零依赖优先"。 |
| **S3** | `Track4_MarginalContextuality.lean:301`（`v4_2_two_dim_marginals` 证明末 `simp [...] <;> norm_num`） | `simp` 已单独封闭全部 24 个目标，末尾 `<;> norm_num` **从未执行**（build/fresh elaboration 各报 2–3 条 dead-tactic 警告）。不是错误，但 warning 会干扰后续审计信号。 | 很轻（纯告警/代码整洁）。 | 删掉末段 `<;> norm_num`（或把它并入 `simp`），消除 3 条 linter 警告；不要在文件级 `set_option` 关 linter 掩盖。 |
| **S4** | `Track4_MarginalContextuality.lean:321-335`（V4.2② ③） | "两分布本体不同 / 3-超边可区分"这一侧没有显式定理（只有支撑不交与 `TV=1`，二者逻辑上已蕴含不同，但不是直读命题）。 | 很轻（题面要求"支撑不交 + TV=1"已逐字覆盖；仅"3-超边"措辞的直读性差半格）。 | 补 1–2 行：`theorem v4_2_distributions_differ : evenParity ≠ oddParity`（如 `fun h => by have := congrFun (congrFun (congrFun h false) false) false; norm_num [evenParity, oddParity] at this`）或 `∃ x y z, evenParity x y z ≠ oddParity x y z`。 |
| **S5** | `Track4_MarginalContextuality.lean:11-12, 148-151`（V4.1① 的 docstring） | docstring 已正确写"Boolean"，但未说明 Bool 限制是**本质性口径**（一般有限类型上界为 3，`Fin 3` 集中质量即反例：三对全不等、和 = 3 > 2）。若被后续文件当泛型引理会踩坑。 | 很轻（无过度声称，题面本来就是布尔）。 | 在 V4.1① docstring 加一句"（布尔域本质：一般有限类型上界为 3，非泛化陈述）"，或在文件头口径节注明。 |

> 计数提醒（非缺陷）：`verify_v3.py` 的 "17 public theorems" 含 10 条辅助/桥接定理；Lead 写总账若按"题面编号目标"统计，Track4 应为 **7 条**（V4.1①×1、②×1；V4.2①×3、②×1、③×1）。另有 5 条 `private lemma`（`sum3_add_distrib`、`sum_rotate3`、`sum_swap_inner`、`sum_triple_mul_two`、`tri_ind_le_two`），合约允许 `private`。

---

## 5. 攻击未破点汇总（全部攻击均未能打破）

| # | 攻击 | 结果 | 结论 |
|---|---|---|---|
| A1 | V4.1① 是否把 `Bool` 偷换/泛化 | `#check` 实测 `∀ p : Bool→Bool→Bool→ℝ`；文件无泛型声称 | 未破；Bool 限制为本质口径（S5 仅建议备注） |
| A2 | 8 种 Bool 三元组是否漏 case | `cases x<;>y<;>z<;>norm_num` = 8 分支全枚举；外部逐点枚举 #不等对 ∈ {0,2} | 未破 |
| A3 | 是否偷用 `∑p=1` / 放缩方向 | 最后一步显式用 `hp.sum_eq_one`（187–189 行），`hp.nonneg` 用于乘正常数 | 未破，用法合法 |
| A4 | 非均匀 `p` 手算反例 | 紧例 `(T,T,F)=(F,F,T)=1/2` 得 LHS=2 取等；均匀 1/8 得 3/2；20 000 随机 `p` max=1.99673 | 未破；不等式紧、证明 sharp |
| A5 | V4.1② 三组边缘是否真的两两一致（最大假证风险） | 三条共享边缘经 `Fraction` 精确核算**全部相等**（均常量 1/2） | 未破；命题**非空真** |
| A6 | V4.1② 全局是否真的不可行 | 8 变量 12 等式 HiGHS LP：`Infeasible` | 未破，外部独立确认 |
| A7 | V4.1② 假设组是否自身矛盾导致空真 | 只留 12+23 两腿时显式耦合 `M(a,b)M(b,c)/marg2(b)` 是合法全局解（总量 1、非负、两腿精确吻合） | 未破；障碍只来自三角挫败 |
| A8 | V4.1② 推导链是否跳步 | 27/10 > 2 由 ① 与 `linarith` 得出，逐句核对 | 未破 |
| A9 | V4.1③ 是否满足题面/合约 | 合约 §6 明文豁免机检桥；注释明示对比与质变，并主动披露不 import | 未破（判可接受） |
| A10 | V4.2 1D 边缘是否只算部分值 | 2 值×3 变量×2 分布 = 12 值全核，全 `1/2` | 未破 |
| A11 | V4.2 2D 边缘是否只算部分值 | 4 值×3 对×2 分布 = 24 值全核，全 `1/4` | 未破 |
| A12 | 支撑不交是否穷尽 8 点 | Lean `∀ x y z` 三 `cases` = 8 点；python \|supp\|=4+4 且不交 | 未破 |
| A13 | TV 是否真为 1 | 8 点逐项 `1/4`（偶点/奇点两种），和 2，/2 = 1，精确 | 未破 |
| A14 | `DecidableEq` vs `Classical.propDecidable` defeq 坑是否留下"Bool 假泛化" | `diffProb*` 只是带 `[DecidableEq ι]` 的**定义**（泛型无害）；全部目标定理 `Bool` 显式实例化，fresh elaboration 0 error、公理审计干净 | 未破；最终产物无该坑残留 |
| A15 | `example`/`#check` 垃圾、warning 掩盖、文件级 `set_option` | 全文 0 `#check`/`#print`/`example`/`set_option`/`decide`；warning 仅环境级 import 提示 + 301 死 tactic | 未破（记 S3） |

---

## 6. 诚实度 / 质量审查

1. **Bool 限制是否被过度声称？** 否。文件头 11–12 行与 148–151 行 docstring 都写"Boolean/布尔"，与题面第 43 行"任意三维布尔联合分布"逐字一致；没有把它包装成一般有限类型结论。作者在报告侧自承"一般有限类型上会得 3"属主动披露，方向正确（唯一可加强的是把这条写进源码注释，S5）。
2. **V4.1③ 是否掩盖"没有机检"？** 否，反而**主动披露**"不 import Track5b、对比是文档性说明、不需要证明桥引理"（30–31 行），且合约 §6 明文允许。这是坦诚，不是掩盖。
3. **V4.1② 的"三组边缘两两一致"是否真成立？** 成立（§3-B2，手算 + `Fraction` 精确核算 + 两腿构造三重证据）。这是本次复核最担心、也是唯一可能把 PASS 翻成 FAIL 的点，已用独立方法多路排除。
4. **编号 ↔ 定理名 ↔ docstring 是否对应？** 对应：文件头 10–20 行对照表逐条对上源码 `v4_1_*`/`v4_2_*` 命名与 docstring；V4.2 的 ①②③ 划分（marginals / support / TV）与文件头 16–20 行自述一致。
5. **warning 是否掩盖问题？** 不掩盖。301 的 3 条 dead-tactic 警告对应"多写了一个永不执行的 `norm_num`"，是冗余而非伪装；无 `maxHeartbeats` 放大、无 linter 全局关闭、无 `sorry` 类占位。

---

## 7. 复核者声明

- 本报告由 R4 独立完成，**未与 Track4 作者交换证明细节**，不信任作者报告中的任何断言：所有关键结论均由 `lake build` / 绕过 olean 的 fresh `lean` / 官方脚本私有副本 / 独立 `#print axioms` / 自写 Python 精确攻击（`origin` 级数学：有理数精确核算 + LP + 显式耦合）复核。
- **未修改任何 `.lean` 文件**。scratch 产物：`review4_probe.lean`、`review4_axioms.lean`、`review4_freshcheck.txt`、`review4_math_attack.py`、`review4_twoleg.py`、`verify_v3_review4.py`（均不交付、可随时删除）。
- 复核对象指纹：`Track4_MarginalContextuality.lean` SHA256 = `AAE7E9C84CCA5135913525CD1E3DDC5ACC21F563819F23722ECA74EA42BC0277`。
