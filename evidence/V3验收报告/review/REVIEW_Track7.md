# 红队独立复核报告 — Track7_FiniteMDL（Reviewer R7 / 零信任）

- **复核对象**：`lean/MathlibEnv\V3\Track7_FiniteMDL.lean`（270 行，18 条 public theorem）
- **题面**：`<build-workspace>/plan_v3\10_plan_v3_差异多维量化与跨学科结构探索.md` 第 70–75 行（试验场 7，V7.1–V7.3）
- **合约**：`<build-workspace>/plan_v3\V3_AGENT_CONTRACT.md` v1（五条红线、口径铁律）
- **复核方式**：独立重编译（含绕过 olean 缓存的 `lake env lean` 全量再精化）+ 独立公理审计 + 逐条签名核对 + scratch 攻击探针（`<build-workspace>/scratch\review7_probe.lean`）
- **写入纪律**：本复核**未修改任何 `.lean` 文件**。只写了 scratch 探针/审计文件与本源报告；Track7 源码仅读取。

---

## 结论：**PASS**

理由：① 独立复跑 0 error、0 warning（fresh elaboration），禁用词 0；② 18/18 定理公理审计干净（仅 `propext, Classical.choice, Quot.sound`，4 条 NAND 定理零公理）；③ 逐条对题面，V7.1①–③ / V7.2①–② / V7.3①–② 的精确签名与题面语义一致，无偷换、无空真/退化、无额外题面外假设；④ 实测攻击（c=0、c=N、N=0、U≡none、U 常值、tr=[]、兜底 0、n=0/M=0、NAND 全输入枚举、去掉 hc 证更强形式）**全部未能打破**；⑤ 唯一"陈述比实际弱"的 `hc` 假设已由文件头 30–33 行**主动披露**，且经我独立验证确实未被使用（见 §5-S1），按合约 §0.4 这属于"题面明文口径"，不是弱化作弊。仅有 4 条不影响定理成立的**建议级**问题。

---

## 1. 复跑证据（独立执行，非引用作者报告）

### 1.1 lake build（增量）

```
cd /f/Leantest/mathlib_env && lake.exe build MathlibEnv.V3.Track7_FiniteMDL
→ Build completed successfully (18253 jobs).  exit code 0
warning 仅两类：(a) Common.lean:202 既有 haveI 风格提示（非本文件）；
                 (b) "imports Mathlib ... module system" 环境级提示（非错误）。
```

### 1.2 绕过 olean 缓存的 fresh elaboration（关键：排除"缓存旧 olean 假通过"）

```
lake env lean MathlibEnv\V3\Track7_FiniteMDL.lean
→ exit=0，stdout/stderr 空（0 error 0 warning）
```

### 1.3 官方验收脚本（私有副本，避免抢临时文件）

```
python -c "...verify_v3.py → scratch/verify_v3_review7.py（改临时 lean 文件名）..."
python <build-workspace>/scratch/verify_v3_review7.py MathlibEnv.V3.Track7_FiniteMDL
→ [OK] Built MathlibEnv.V3.Track7_FiniteMDL (270 lines, 18 public theorems, 0 forbidden words)
→ [PASS] All 18 theorems in MathlibEnv.V3.Track7_FiniteMDL passed axiom audit cleanly (zero-axiom: 4)!
```

### 1.4 禁用词 / set_option 自查

- `grep -nE "sorry|admit|axiom|native_decide|unsafe|implemented_by|extern"` → **无输出**。
- `#check` / `#print` / `example` 垃圾 → **无**（仅 `simp` tactic 出现）。
- `set_option` 仅 1 处：`Track7_FiniteMDL.lean:47 set_option linter.unusedVariables false`；**没有** `maxHeartbeats` 放大、没有关闭 `autoImplicit`/`debug`/`pp` 之类的掩盖；没有任何 `set_option` 影响证明正确性。
- 公理逐条（`#print axioms`，18 条全查）：14 条 = `[propext, Classical.choice, Quot.sound]`；`v7_3a_not / v7_3a_and / v7_3a_or / v7_3a_xor` = "does not depend on any axioms"（零公理，共 4 条）。全部落在合约允许集合内。

### 1.5 集成状态

`MathlibEnv/V3.lean:30` 已 `import MathlibEnv.V3.Track7_FiniteMDL`（Lead 侧串联已就位，复核时只读确认）。

---

## 2. 逐条定理核对表（精确签名取 `#check @...` 实测输出）

辅助记号：`U : List Bool → Option (Fin N → Bool)`，`x : Fin N → Bool`，`p : List Bool`。

### V7.1 —— 通用不可压缩计数下界

| 编号 | 定理 | 精确签名（实测） | 题面要求 | 判定 |
|---|---|---|---|---|
| V7.1① | `sum_range_pow_two` | `∀ (L : ℕ), ∑ l ∈ Finset.range L, 2 ^ l = 2 ^ L - 1` | 几何和 | PASS |
| V7.1① | `card_sigma_prog` | `∀ (L : ℕ), Fintype.card (Σ l : Fin L, Fin l → Bool) = ∑ l ∈ Finset.range L, 2 ^ l` | 短程序总数 | PASS |
| V7.1① aux | `card_fun_fin_bool` | `∀ (n : ℕ), Fintype.card (Fin n → Bool) = 2 ^ n` | N 比特串总数 | PASS |
| V7.1① aux | `mem_progs` | `∀ {L : ℕ} {p : List Bool}, p ∈ progs L ↔ p.length < L` | Σ-枚举 ↔ 长度 < L 的桥 | PASS |
| V7.1② | `genBy_card_le` | `∀ {N} (U) (L : ℕ), (genBy U L).card ≤ 2 ^ L - 1` | 短程序最多生成 `2^{N-c}-1` 个串（令 L=N-c） | PASS（严格鸽笼：经 `progs` 像的基数链） |
| V7.1③ aux | `uncompressible_card` | `∀ {N} (U) (c : ℕ), (uncompressible U c).card = 2 ^ N - (genBy U (N - c)).card` | 互补计数 | PASS（`univ \ genBy`，`card_sdiff_of_subset`） |
| V7.1③ | `v7_1_uncompressible_count` | `∀ {N} (U) {c : ℕ}, c ≤ N → 2 ^ N - (2 ^ (N - c) - 1) ≤ (uncompressible U c).card` | 主下界（`2^N-(2^{N-c}-1)` 写法） | PASS |
| V7.1③ | `v7_1_uncompressible_alt` | `∀ {N} (U) {c : ℕ}, c ≤ N → 2 ^ N - 2 ^ (N - c) + 1 ≤ (uncompressible U c).card` | 题面 `2^N-2^{N-c}+1` 写法 | PASS（与上一条在 `c ≤ N` 下逐值相等，`omega` 已验证） |

### V7.2 —— 固定参考机不变性（翻译器常数界）

| 编号 | 定理 | 精确签名（实测） | 题面要求 | 判定 |
|---|---|---|---|---|
| V7.2① aux | `minDescLen_eq_find` | `∀ {N} (U) (x), (∃ n, descPred U x n) → minDescLen U x = Nat.find h` | `Nat.find` 对接 | PASS |
| V7.2① aux | `minDescLen_le` | `∀ {N} (U) {x} {p}, U p = some x → minDescLen U x ≤ p.length` | 单步极小性 | PASS |
| V7.2① | `minDescLen_spec` | `∀ {N} (U) {x}, (∃ p, U p = some x) → (∃ p, U p = some x ∧ p.length = minDescLen U x) ∧ ∀ p, U p = some x → minDescLen U x ≤ p.length` | 可生成对象最短描述存在且极小 | PASS（前提 `hx` 非空真所需，题面即"对可生成对象"） |
| V7.2② | `v7_2_translator` | `∀ {N} (U V) (tr : List Bool), (∀ p, U (tr ++ p) = V p) → ∀ {x}, (∃ p, V p = some x) → minDescLen U x ≤ minDescLen V x + tr.length` | 前缀翻译器常数界，常数 `tr.length` 与 x 无关 | PASS |

### V7.3 —— 最小二进制规则集：NAND 完备 + Shannon 计数

| 编号 | 定理 | 精确签名（实测） | 题面要求 | 判定 |
|---|---|---|---|---|
| V7.3① | `v7_3a_not` | `∀ (a : Bool), (!a) = nand a a` | not | PASS（零公理） |
| V7.3① | `v7_3a_and` | `∀ (a b : Bool), (a && b) = !(nand a b)` | and | PASS（零公理） |
| V7.3① | `v7_3a_or` | `∀ (a b : Bool), (a \|\| b) = nand (nand a a) (nand b b)` | or | PASS（零公理） |
| V7.3① | `v7_3a_xor` | `∀ (a b : Bool), (a ^^ b) = ((a \|\| b) && nand a b)`（源码写 `Bool.xor`） | xor | PASS（零公理） |
| V7.3② aux | `card_fun_bool_bool` | `∀ (n : ℕ), Fintype.card ((Fin n → Bool) → Bool) = 2 ^ (2 ^ n)` | 布尔函数总数 | PASS |
| V7.3② | `v7_3b_shannon` | `∀ (n M : ℕ) (H : Fin M → ((Fin n → Bool) → Bool)), M < 2 ^ (2 ^ n) → ∃ g, ∀ (i : Fin M), H i ≠ g` | 容量 `M < 2^{2^n}` 必留表达盲区 | PASS（满射 + `Fintype.card_le_of_surjective` + `omega`） |

**忠实度结论**：18 条 public theorem = **13 条题面/桥接定理 + 5 条辅助**（辅助：`card_fun_fin_bool`、`mem_progs`、`minDescLen_eq_find`、`minDescLen_le`、`card_fun_bool_bool`）。全部 8 个编号目标（V7.1①–③ / V7.2①–② / V7.3①–②）在**量词范围、对象类型、前提、结论不等式方向与常数形式**上与题面逐字对应；无"任意 U"改特定 U、无"所有 x"缩成部分 x、无题面外额外假设（`hc : c ≤ N` 是题面自带口径）。`genBy` 用 `univ.filter (∃ p, p.length < L ∧ U p = some x)` 定义，与"长度 < L 的程序生成的串"**语义完全一致**（`p.length < L` 直接在谓词里，`progs` 的 Σ-枚举只用于计数上界，两者由 `mem_progs` 双向桥接，数学上无缺口）。

---

## 3. 实际攻击记录（攻过但**没能打破**的点）

探针：`<build-workspace>/scratch\review7_probe.lean`（exit 0，0 error；全部为 `example`，不进入 V3 目录、不交付）。

| # | 攻击 | 探针结果 | 结论 |
|---|---|---|---|
| A1 | V7.1 `c=0`：结论退化为 `1 ≤ card` | 成立；`c=0` 时 RHS=1，仍非空真（card ≥ 1），但确实是最弱角落，真正的信息量在 `c=N`（见 A2） | 未打破，记录为"c=0 信息量最低" |
| A2 | V7.1 `c=N`：RHS=`2^N` 是否为松界 | 取 `U ≡ none` 时 `(uncompressible U N).card = 2^N`（探针证出），**取等**，下界是紧的 | 未打破；反而验证不是空界 |
| A3 | V7.1 `N=0`：`Fin 0 → Bool` 单元素退化 | `card = 2^0 = 1`，`c=0` 时 `1 ≤ 1`；无 `Fin 0` 型退化矛盾 | 未打破 |
| A4 | V7.1 `U` 恒 `none`（什么都生成不出） | `(uncompressible U c).card = 2^N` 对一切 c 成立 | 未打破 |
| A5 | V7.1 `U` 恒映到同一串 `x0` | `genBy U L` 的势 = 1（L≥1）/ 0（L=0），上界 `2^L-1`（L=0 时为 0）成立 | 未打破 |
| A6 | V7.1 计数公式本身：短程序数 `2^{L}-1` 是否漏掉长度 0 程序 | `∑_{l<L} 2^l = 2^L-1` 含空程序 `[]`（l=0 一项 2^0=1）；`progs` 的 Σ 枚举 `l : Fin L` 覆盖 0..L-1，`mem_progs` 双向正确 | 未打破 |
| A7 | V7.2 `tr` 很长：常数界是否失真 | 界为 `minDescLen U x ≤ minDescLen V x + tr.length`，最长 tr 也只是让界变宽，不破坏；`tr=[]` 时退化为自反不等式（探针证出） | 未打破 |
| A8 | V7.2 `x` 不可生成：兜底 0 是否污染 | 确认 `¬∃p, U p = some x → minDescLen U x = 0`（探针证出）；但 `minDescLen_spec`/`minDescLen_le`/`v7_2_translator` **全部带可生成性前提**（`hx`/`hp`），兜底值从不被单独消费 → 推不出任何假命题 | 未打破（仅记建议 S3） |
| A9 | V7.2 非空真：`htr` 是否可满足 | 对任意 V、tr 取 `U q := if tr <+: q then V (q.drop tr.length) else none` 即满足 `htr`；定理有非空实例 | 未打破 |
| A10 | V7.3 `n=0`、`M=0`：香农计数是否空真 | 探针给出 `n=0,M=1` 与 `n=1,M=3` 的显式盲区函数见证，均非空真 | 未打破 |
| A11 | V7.3 NAND "只对 Bool 枚举" 是否偷懒 | `Bool` 恰有 `true/false` 两居民，`cases a <;> cases b` 覆盖全部 2/4 种输入 = 真正的"逐点全称"；探针用 `decide` 全称复核四条恒等式，一致 | 未打破（不是枚举不完备） |
| A12 | 去 `hc` 证更强形式：`c > N` 时定理是否仍真 | 用 `uncompressible_card`+`genBy_card_le` 独立重证了**对一切 `c : ℕ`**（不限 `c ≤ N`）的两条不等式，均通过 → `hc` 确实完全未参与证明 | 未打破；确认 V7.1 是比题面更强的真命题 |
| A13 | V7.3② 反证链：`card_le_of_surjective` 的方向是否反了 | `H : Fin M → X` 满射 ⇒ `card X ≤ card (Fin M) = M`，与 `M < 2^{2^n}` 矛盾；方向正确 | 未打破 |

---

## 4. 问题清单（按严重度）

### 致命：0 条

无假命题、无 `sorry`/公理偷渡、无禁用词、无证明绕过（fresh elaboration 0 error、18/18 公理干净）。

### 重要：0 条

无题面外额外假设、无把"任意"改"特定"、无把"所有"缩成"部分"、无结论方向/常数形式偷换。`hc` 虽未使用，但它是**题面明文自带口径**且文件主动披露（详见 S1），按合约 §0.4 判定为"陈述弱于可证"，不是相对题面的弱化。

### 建议：4 条

| ID | 位置 | 现象 | 影响 | 怎么修 |
|---|---|---|---|---|
| S1 | `Track7_FiniteMDL.lean:155-158` 与 `163-169`（`hc`）；文件头 `30-33` 行自行披露 | `hc : c ≤ N` 在两条 V7.1③ 主定理中确实未使用（我用探针重证了 `∀ c` 形式，见 A12）。即：定理对一切 `c` 成立，却只陈述 `c ≤ N` → **陈述比实际弱**（不是假命题，也不是相对题面的弱化，因为题面就写 `c ≤ N`）。 | 轻。可能误导后续引用者以为 `c ≤ N` 是不可省的实质前提；也让"命题被弱化"的红旗误报。 | **不建议改定理陈述**（改了就偏离题面）。建议 Lead 在总报告口径里写"V7.1③ 已证强于题面（对一切 c）"；若想消除 linter 掩盖，可把假设写成 `(_hc : c ≤ N)` 或局部 `set_option`，而非全文件关闭（见 S2）。 |
| S2 | `Track7_FiniteMDL.lean:47` | `set_option linter.unusedVariables false` 在文件级关闭"未使用变量"linter。它正是掩盖 S1 中 `hc` 未使用的机制；虽不改变任何证明的正确性（不是 heartbeat 放大、不是关证明检查），但降低了"未使用假设"这一审计信号。 | 很轻。 | 改为只对该假设生效（`(_hc : c ≤ N)`），或删掉全局 `set_option`、接受一条无害 warning；不要用文件级 `set_option` 覆盖全文件。 |
| S3 | `Track7_FiniteMDL.lean:183-184`（`minDescLen` 的兜底 `else 0`）与 `182` 行 docstring | 对 `U` 不可生成的对象，`minDescLen U x = 0`——语义上应为"未定义/∞"，0 是人为总化。当前所有消费点都带可生成性前提（`minDescLen_spec` 的 `hx`、`minDescLen_le`/`v7_2_translator` 的 `hp`/`hx`），**未污染任何现有定理**（A8），但若未来有人写"`minDescLen U x ≤ n` 刻画"或跨机器单调性会踩坑。 | 很轻，且 docstring 已明说"对不可生成对象取 0"。 | 保持现状可接受；若要更严谨，可另给 `WithTop ℕ`/`Option ℕ` 版本，或在 docstring 加一句"该兜底值不携带语义，所有引理均以可生成性为前提"。 |
| S4 | 文件头 `27` 行"…（函数完备性）"；`228-231` 节标题 | 四条点态恒等式（not/and/or/xor 由 nand 表达）被概括为"函数完备性"。实际证的是"四个基本算子可由 nand 表达"（与题面 V7.3① 逐字一致）；"函数完备性"严格说还包含"任意 Bool 函数可组合表达"的元定理，文件未证。 | 很轻，纯措辞/文档一致性。 | 把括号改成"（基本算子完备性）"或"（NAND 可表达四个基本算子）"，避免读者把 docstring 当已证元定理。 |

> 另有 1 条**非缺陷的计数口径提醒**（不计入问题条数）：`verify_v3.py` 把 5 条辅助定理（`card_fun_fin_bool`、`mem_progs`、`minDescLen_eq_find`、`minDescLen_le`、`card_fun_bool_bool`）也计入 "18 public theorems"；Lead 写总账时若按"目标定理数"统计，Track7 应为 **13 条**（8 个题面编号下的题面/桥接定理：V7.1①×2、②×1、③×3；V7.2①×1、②×1；V7.3①×4、②×1），不要与"18"混用。

---

## 5. 诚实度审查专项

1. **`hc` 未使用是否算弱化？** 不算"命题被弱化到低于题面"：题面第 71 行明文"任意压缩裕度 `c ≤ N`"，文件陈述与题面完全一致；且文件头 32–33 行主动写明"证明甚至没有用到 `hc`"。我的独立探针（A12）复现了这一点，并证明**去掉 `hc` 的更强形式为真**。按任务提示的口径，这是"陈述比实际弱"，标 **建议级（S1）**，不是失败项。若作者报告把它包装成"证明需要 `hc`"，那才是诚实度问题——作者没有这样包装。
2. **`genBy` 的 filter 定义与"长度 < L 的程序生成的串"语义是否一致？** 一致。`genBy U L = univ.filter (fun x => ∃ p, p.length < L ∧ U p = some x)` 就是该语义的直译；计数上界另走 `progs L`（Σ-型枚举）的像基数，`mem_progs : p ∈ progs L ↔ p.length < L` 提供双向桥。没有"只用部分程序"或"部分 x"的偷换。
3. **V7.2 兜底 0 是否污染结论？** 否。三条使用 `minDescLen` 的定理全部以可生成性为前提（`hx : ∃p, U p = some x` 或 `hp : U p = some x`），兜底分支在这些前提下不可达；A8 已实测。
4. **V7.3① 是否"只对 Bool 枚举"？** Bool 只有两个居民，"对所有 `a b : Bool`"的 `cases` 即完整全称量化；不存在"枚举不全"的偷换。A11 用 `decide` 独立复核。
5. **V7.1 是否空真？** 不空真：`U ≡ none`、`c=N` 时 `card = 2^N` 恰好取等下界 `2^N`（A2），`U` 常值时 `genBy` 势=1（A5），均有非平凡实例。

---

## 6. 结构质量

- namespace/文件尾规范：`namespace MathlibEnv.V3.Track7` → `noncomputable section` → `end` → `end MathlibEnv.V3.Track7`（269–270 行），与合约 §3 骨架一致；`variable {N : ℕ}`、`open Finset`、`open scoped BigOperators` 规范。
- 无 `#check`/`#print`/`example`/`private` 残留；所有目标定理均 public `theorem` 且带题号前缀（`v7_1_/v7_2_/v7_3a_/v7_3b_`）；辅助定理命名（`sum_range_pow_two` 等）合理。
- docstring 与定理逐一对应；文件头 18–28 行的"编号 ↔ 名 ↔ 一句话"表与源码一致（只有 S4 一处"函数完备性"措辞偏强）。
- 无跨文件写冲突痕迹；`Common.lean` 未被改动（红线 1 未触碰）；`MathlibEnv/V3.lean` 已集成 Track7。

---

## 7. 复核者声明

- 本报告由 R7 独立完成，**未与 Track7 作者交换证明细节**，未相信作者报告中的任何断言（所有关键断言均以 `lake build` / fresh `lean` / `#print axioms` / 自写探针复核）。
- 未修改任何 `.lean` 文件；scratch 下产物（`review7_probe.lean`、`review7_axioms.lean`、`verify_v3_review7.py`、`review7_checks.lean`）不交付、可随时删除。
- 若 Lead 需要，可提供 fresh elaboration 日志（`<build-workspace>/scratch\review7_freshcheck.txt`，空输出 = 0 error）与探针输出（`<build-workspace>/scratch\review7_probe_out.txt`，exit 0）。
