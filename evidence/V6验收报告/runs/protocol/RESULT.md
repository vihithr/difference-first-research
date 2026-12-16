# protocol 包 RESULT（Ω1–Ω3）

工作根 `<build-workspace>`；Lean 文件（独占）：[Flatten.lean](../../../../lean/MathlibEnv/V6/Flatten.lean)；
运行目录 `plan_v6/runs/protocol/`。本轮**未跑 `lake build`**（按派工纪律，由主代理串行构建）。

## 0. 状态总览

| 题 | 状态 | 一句话 |
|---|---|---|
| Ω2 `normal_form`（V5 债） | **已证（一般定理）** | 独立源语言 `LocalDAG`（双方 XOR/AND 门 DAG，同方门链任意）→ `Flattenable` 类上一般展平 `flatten`，`flatten_eval` 对所有输入、所有门成立；计数/批次/复用逐项陈述；支撑界直接接 V5 `feedback_support_le` |
| Ω1 c=1 线性预算 | **纸面推导 + 数值复算完成；"任意批可行"未完成** | 必要条件 `(4+α−β)h₂(min{1/2, β/(4+α−β)}) ≥ log₂6` 已推出并复算；必要域允许 α≈0.660；一批构造常数 α=6（β=2）；任意批 vs 一批的分离**未定** |
| Ω3 否定定价 | **部分机检 + 纸面** | `1+x_i` 非单项式（任意 n 已证）；`OR₂` 的 ANF 支撑 =3=2²−1、非单项式（已证）；一般 `OR_n` 支撑 2ⁿ−1、每次 B 侧否定 ≈ +1 回传位为纸面 |

公理自检（`#print axioms`，见 `check_output.txt`）：
`flatten_eval`、`flatten_oneRound`、`flatten_support_le`、`orTwo_suppCard`
均只依赖 `[propext, Classical.choice, Quot.sound]`。文件内无占位证明、无非安全特性（已逐字扫描禁用词）。

---

## 1. Ω2：把双方局部门 DAG 展平成 V5 `Protocol`（已证）

### 1.1 源语言（不预设正规化）

```lean
inductive Party where | A | B            -- A 侧异或、B 侧与（消息模型允许的侧）
inductive GateOp where | opXor | opAnd   -- 源语言本身允许任一方两种门

structure LocalDAG (n : ℕ) where
  k : ℕ
  party : Fin k → Party                    -- 每条线的归属方
  op : Fin k → GateOp                      -- 门的类型（异或/与）
  layer : Fin k → ℕ                        -- 层号
  vars : Fin k → Finset (Fin n)            -- 直接引用的输入位
  deps : Fin k → Finset (Fin k)            -- 直接引用的更早门
  dep_lt : ∀ (g h : Fin k), h ∈ deps g → h < g        -- 拓扑序（编号）
  dep_layer : ∀ (g h : Fin k), h ∈ deps g → layer h < layer g
  out : Fin k                              -- 输出门
```

语义 `LocalDAG.value`（按门递归，异或门取和、与门取积；`value_xor`/`value_and` 是字面展开引理）。
源语言**允许同方门链、允许双方混用异或/与**；`Flattenable` 只加 V5 消息语义必需的**侧纪律**：

```lean
def Flattenable (D : LocalDAG n) : Prop :=
  (∀ g : Fin D.k, D.op g = sideOp (D.party g)) ∧ D.party D.out = Party.A
-- sideOp A = opXor, sideOp B = opAnd
```

### 1.2 展平（关键机制）

* **同方依赖内联**：`D.clos g` = 同方依赖传递闭包（含自身，wf 递归）。
  * `B` 侧与子图 → 单项式：`closVars g`（闭包输入位之并）、`closCross g`（闭包跨方消息之并），
    用 `ZMod 2` 幂等合并（`prod_biUnion_of_idem`、`prod_union_of_idem`）。
  * `A` 侧异或子图 → 仿射式：奇偶系数 `xcoef g : Fin n → ZMod 2`、`ycoef g : Fin D.k → ZMod 2`，
    掩码 `inXorMask g`、`crossMask g` 取系数为 1 的项（重复路径按 `ZMod 2` 奇偶消去）。
* **跨方依赖成为消息**：每条门 ↔ 一条消息；`Fwd := ↥bGates`、`b := #aGates`；
  时刻 `ftime j = 3·(j 的编号)`、`btime i = 3·(aGate i 的编号)+1`
  （编号即拓扑序，`dep_lt` 保证依赖指向更早时刻；`btime` 严格递增）。
* **字段真的填对**（逐条展开引理）：`fconst=true`、`fxs=closVars`、`fdeps={i | aGate i ∈ closCross}`、
  `bconst=false`、`bxs=inXorMask`、`bdeps={j | j.1 ∈ crossMask}`、`oconst=false`、`oxs=inXorMask out`、
  `odeps={j | j.1 ∈ crossMask out}`。
* 边界：**没有**使用 `oneRound_subset_any`（其结论为 `True`，见 V5/Protocol.lean）；批次保持是从时间函数直接证的
  （`flatten_oneRound`）。

### 1.3 定理（全名 + 完整类型，取自 `#check`）

```
@LocalDAG.value_expand :
  ∀ {n : ℕ} (D : LocalDAG n), D.Flattenable → ∀ (g : Fin D.k), D.ValueSpec g

@LocalDAG.value_expand_A :
  ∀ {n : ℕ} (D : LocalDAG n), D.Flattenable → ∀ {g : Fin D.k},
    D.party g = Party.A →
      ∀ (x : Vec n), D.value x g = ∑ a ∈ D.inXorMask g, x a + ∑ j ∈ D.crossMask g, D.value x j

@LocalDAG.value_expand_B :
  ∀ {n : ℕ} (D : LocalDAG n), D.Flattenable → ∀ {g : Fin D.k},
    D.party g = Party.B →
      ∀ (x : Vec n), D.value x g = (∏ a ∈ D.closVars g, x a) * ∏ j ∈ D.closCross g, D.value x j

@LocalDAG.flatten_val :
  ∀ {n : ℕ} (D : LocalDAG n), D.Flattenable → ∀ (x : Vec n),
    (∀ (g : Fin D.k) (hg : D.party g = Party.A),
        D.flatten.val x (Sum.inr (D.aMsg g hg)) = D.value x g) ∧
      ∀ (g : Fin D.k) (hg : D.party g = Party.B),
        D.flatten.val x (Sum.inl (D.fMsg g hg)) = D.value x g

@LocalDAG.flatten_eval :
  ∀ {n : ℕ} (D : LocalDAG n), D.Flattenable → ∀ (x : Vec n), D.flatten.eval x = D.value x D.out

@LocalDAG.flatten_forward : ∀ {n : ℕ} (D : LocalDAG n), D.flatten.forward = #D.bGates
@LocalDAG.flatten_back    : ∀ {n : ℕ} (D : LocalDAG n), D.flatten.back = #D.aGates
@LocalDAG.flatten_cost    : ∀ {n : ℕ} (D : LocalDAG n), D.flatten.cost = #D.bGates + #D.aGates

@LocalDAG.flatten_support_le :
  ∀ {n : ℕ} (D : LocalDAG n), D.Flattenable →
    suppCard D.flatten.eval ≤ ∑ j ∈ range (D.flatten.back + 2), (n + D.flatten.forward).choose j

@LocalDAG.flatten_support_le_gates :
  ∀ {n : ℕ} (D : LocalDAG n), D.Flattenable →
    suppCard D.flatten.eval ≤ ∑ j ∈ range (#D.aGates + 2), (n + #D.bGates).choose j

@LocalDAG.flatten_oneRound :
  ∀ {n : ℕ} (D : LocalDAG n) (B : D.ThreeBatch), D.flatten.OneRound

-- 具体实例（两层、含 XOR 与 AND、带同方门链）
@LocalDAG.exDAG_flatten_eval : ∀ (x : Vec 2), exDAG.flatten.eval x = x 0 + x 1 + x 0 * x 1
@LocalDAG.exDAG_counts : exDAG.flatten.forward = 1 ∧ exDAG.flatten.back = 2 ∧
  exDAG.flatten.cost = 3
```

* **逐输入**：`flatten_eval` 对**所有** `x : Vec n` 成立（不是逐门归纳后的近似）。
* **逐消息**：`flatten_val` 给出每条消息的值 = 对应源门的值（双向）。
* **计数/位数**：`flatten_forward/back/cost`；扇出免费、复用不重复计费（计数只依赖门数，#B/#A）。
* **复用**：`fxs/fdeps/bxs/bdeps` 都是 `Finset`，重复引用自动去重；`ZMod 2` 幂等使 `AND` 侧重复因子免费，
  `XOR` 侧重复贡献按奇偶消去（`xcoef/ycoef`）。
* **批次**：`ThreeBatch`（编号分 `B | A | B` 三段、各段同方、两端批非空）⇒ `D.flatten.OneRound`
  （恰一批回传；时间取 `3·编号(+1)` 使三批落在互不相交的时间窗）。
* **接 V5 债**：`flatten_support_le` 直接 `exact MathlibEnv.V5.feedback_support_le _`，
  `flatten_support_le_gates` 再化成门数形式 `∑_{j≤#A+1} C(n+#B, j)`。

### 1.4 具体实例（两层、含 XOR 与 AND、带同方门链）

`exDAG : LocalDAG 2`：`g0 = x0 ∧ x1`（`B` 侧与门）→ `g1 = x1 + g0`（`A` 侧异或，跨方引用 `g0`）
→ `g2 = x0 + g1`（`A` 侧异或，**同方门链**，即源未正规化），输出 `g2`。

* `exDAG_flattenable`：在 `Flattenable` 类中；
* `exDAG_flatten_eval : ∀ x : Vec 2, exDAG.flatten.eval x = x 0 + x 1 + x 0 * x 1`
  （经一般定理 `flatten_eval` 实例化；`g2` 的同方依赖 `g1` 在展平里被内联，`bxs g2 = {0,1}`
  而 `vars g2 = {0}`）；
* `exDAG_counts : forward = 1 ∧ back = 2 ∧ cost = 3`（`B` 门 1 条、`A` 门 2 条）。

### 1.5 一般性说明与 PARTIAL

* 源语言本身不预设正规化；一般定理对**任意 `Flattenable` DAG** 成立，
  包含同方异或链/与链的任意嵌套（`clos` 内联）与任意扇出复用。
  §1.4 的具体实例是一层/两层、含 XOR 与 AND 的显式验证；一般定理严格更强。
* PARTIAL / 边界：
  1. `Flattenable` 只允许 `B=AND, A=XOR` 的侧纪律；源语言中"A 侧 AND / B 侧 XOR"的门**没有**给出展平定理。
     这不是正规化假设，而是 V5 消息模型的机制限制；Ω3 给出反例方向（`1+x_i`、`OR_2` 都不是单项式）。
     把它们也展平需要额外的往返消息（见 Ω3 的代价讨论），本轮未做。
  2. `LocalDAG` 没有显式"常数位/取反"门；常数在展平里固定为 `fconst=true`、`bconst=false`
     （即常数 1 的 AND、常数 0 的 XOR），这与 V5 字段语义一致。
  3. 未证"任意 DAG 都能展平"：反例方向是 Ω3 的非单项式论证（未形式化为不可展平定理）。

---

## 2. Ω1：c = 1（`Q = ⌊αm⌋`）的线性预算下界（纸面 + 数值复算）

脚本：`omega1.py`（只用标准库），原始输出 `omega1_out.txt`。

### 2.1 推导（不把 V5 的 c>1 直接代 c=1）

V5 已机检（`MathlibEnv.V5.fm_suppCard`、`feedback_support_le`）：

* `suppCard (F_m) = 3^m (2^m − 1)`，`F_m` 在 `n = 4m` 位上；
* 任意协议 `P`：`suppCard (eval P) ≤ ∑_{j ≤ b+1} C(n+p, j)`，其中 `p = forward`、`b = back`。

c=1 预算 `Q = ⌊αm⌋` 是**总位数**：`p + b ≤ Q`，故 `p ≤ Q − b`。代入上界（上界对 `n+p` 单调）：

```
3^m (2^m − 1)  ≤  ∑_{j ≤ b+1} C(4m + Q − b, j).
```

令 `b = βm`（`0 ≤ β ≤ α`，因 `p ≥ 0`）、`N := 4m + Q − b = m(4+α−β) + O(1)`、`k := b+1`。用
`∑_{j≤k} C(N,j) ≤ (N+1)·2^{N·h₂(min{1/2, k/N})}`（`k/N < 1/2` 时用 `C(N,k) ≤ 2^{N h₂(k/N)}`；
`k/N ≥ 1/2` 时整段和 ≤ `2^N`），两边开 `m` 次方（`(3^m(2^m−1))^{1/m} → 6`）：

```
(4 + α − β) · h₂( min{1/2, β/(4+α−β)} )  ≥  log₂ 6.        (★)
```

这就是题书要求的必要条件。**c>1 的结论（比值→1）不能代入 c=1**：V5 的 `c>1` 上界用了超线性预算的
块构造，c=1 时块模板的每比特代价是常数（见 2.3），替换不成立。

### 2.2 复算结果

* 必要条件 (★) 的可行域（`0 ≤ β ≤ α`）：
  * 最小可行 `α ≈ 0.660`（取 `β = α`，此时 `N = 4m`、`p ≈ 0`，即只有 B→A 方向）；
  * `α = 6, β = 2` 时 `f = 6.490 ≥ 2.585`（余量很大）；
  * 逐 `α` 的最大 `f` 与取到它的 `β` 见 `omega1_out.txt`（α 从 0 到 8，步长 0.25）。
* **判断**：必要条件太弱——它允许 `α ≈ 0.66, β ≈ 0.66`（此时 `p ≤ Q−b ≈ 0`，只剩 B→A 消息，
  A 只能输出仿射函数）。所以 (★) **不能**用来论证 c=1 时任意批优于一批，也不能把它当成下界瓶颈。

### 2.3 一批可行（V5 `fm_one_upper` 常数，机检定理支撑）

V5 `bxProtocol`/`fm_one_upper`（三批 = 一批回传；`bxRealizes` 逐输入正确、`bxOneRound` 恰一批回传）：
对两族分块 `I`、`J`（各覆盖 m 个 x/y 与 m 个 u/v 位）：

```
forward = ∑_I 3^{|I|} + ∑_J (2^{|J|} − 1) + 2,     back = #I + #J.
```

* 全单例块（`s=1`）：`p = 4m+2`、`b = 2m` ⇒ `α = 6, β = 2` **一批可行**；
* 均匀块 `s`：总常数 `(3^s + 2^s + 1)/s`，`s=1` 最优（6），`s=2` 得 7，随 s 单调爆炸；
* **混合块**：`I`、`J` 逐族独立取最优（`min_s (3^s+1)/s = 4`，`min_s 2^s/s = 2`）仍是 6。
  即 **c=1 下混合块相对常宽块没有改进**（与 V5 的 c>1 比值→1 图像不同）。

### 2.4 三档状态（不混报）

| 档 | 内容 | 状态 |
|---|---|---|
| **不可行** | (★) 被违反的 `(α,β)`：任意批都不行 | 已给出必要条件；严格说"必要条件违反 ⇒ 不可行"（推导在纸面，未 Lean 形式化；V5 两个输入定理已机检） |
| **一批可行** | `α ≥ 6, β ≥ 2`：V5 块构造（单例块） | 机检定理 `fm_one_upper`/`bxRealizes`/`bxOneRound` 支撑；常数复算见脚本 |
| **任意批可行** | 包含上一档；是否存在"任意批可行而一批不可行"的 `(α,β)` | **未完成 / 开放**；本轮只给出必要条件，未找到分离；不得以"未找到"代替上界 |

未完成项：小 `m` 的最优协议穷举（协议正规形空间大，本轮未做）。

---

## 3. Ω3：B 侧否定的定价（部分机检 + 纸面）

### 3.1 三类否定必须分开

1. **A 侧取反 = 免费补位**：A 侧消息/输出是仿射式，异或 `1` 只是改变常数项。
   机检：`affine_free_not : IsAffineFn g → IsAffineFn (fun x => 1 + g x)`；
   展平里 `bconst`/`oconst` 就是自由常数。
2. **否定 B 侧原始字面量：已破坏单项式消息**。
   机检：`notLiteral_no_monomial : ∀ (n : ℕ) (i : Fin n) (c : Bool) (s : Finset (Fin n)),
       ¬ ∀ x : Vec n, bit c * ∏ a ∈ s, x a = 1 + x i`
   （任意 n、任意常数位、任意单项式都不能表示 `1+x_i`）。所以"每个否定模拟为回传"不是保守估计，
   而是必须：B 算不出补，只能把被否定量送去 A、在 A 加 1、再送回。
3. **否定任意中间量：支撑指数爆炸**。
   机检（n=2 最小例）：
   ```
   orTwo (x : Vec 2) := 1 + (1 + x 0) * (1 + x 1)          -- x₀ ∨ x₁
   orTwo_anfSupport : anfSupport orTwo = {{0}, {1}, {0,1}}
   orTwo_suppCard   : suppCard orTwo = 3 = 2^2 − 1
   orTwo_no_monomial: ∀ (c : Bool) (s : Finset (Fin 2)),
       ¬ ∀ x : Vec 2, (if c then 1 else 0) * ∏ a ∈ s, x a = orTwo x
   ```
   一般 `n`（纸面）：`OR_n = ¬(⋀_i ¬x_i) = 1 + ∏_i (1+x_i) = ∑_{∅≠S⊆[n]} ∏_{i∈S} x_i`，
   支撑 `= 2^n − 1`（全部非空单项式）。用 n 次 B 侧否定 + 1 个 AND 门在源语言里"一条消息"实现 `OR_n`，
   而 V5 模型一条正向消息的值只能支撑 `≤ n+1` 项；`2^n−1 > ∑_{j≤b+1} C(n+p,j)` 当 `b=0,p=1` 时
   为 `n+2`（`n≥4` 起指数级违反）——这正是"允许 B 用否定会让支撑爆到 2ⁿ"的机制。

### 3.2 把每个否定模拟为回传的代价（纸面）

* 门计数口径：**否定次数按 B 的独立否定门计，扇出免费**（同一否定值被多次引用不重复计费）。
* 一次 B 侧否定 `t = ¬q`（`q` 是 B 侧单项式值）的模拟：
  1. 若 `q` 尚未作为正向消息送出：+1 条正向消息（`p' = p + 1`）；
  2. A 侧 `1 + q` 免费（仿射常数）；
  3. 作为一条回传消息送回 B：`b' = b + 1`；此后可被 B 任意复用（免费）。
* 因此允许 `t` 个独立 B 侧否定后，展平协议只需 `b' = b + t`、`p' = p + t'`（`t' ≤ t` 为需要的中间量条数），
  支撑上界变为 `∑_{j≤b'+1} C(n+p', j)`。否定次数与回传位的"交换曲线"就是**每个否定换 1 位回传**
  （加上把被否定量首次送出的正向位）。
* 与"双方私有输入通信复杂度"不同：这里双方都直接看见全部 `n` 位输入；否定破坏的不是私有性，
  而是消息的**单项式/仿射代数形状**。这也是 Ω2 侧纪律（`B=AND, A=XOR`）不能去掉的原因。

### 3.3 未完成项

* 一般 `n` 的 `OR_n` 支撑 `= 2^n−1` 只做了纸面推导（未 Lean 形式化，需多项式展开引理）；
  机检只有 `n=2` 的精确值。
* "否定 t 次的最小代价"没有形式化下界（只给出上界模拟与代数障碍）。

---

## 4. 重放命令

```powershell
# 1) Lean 单文件检查（在 lean 下）
Set-Location lean
$env:PATH = "<lean-bin>;$env:PATH"
lake env lean MathlibEnv/V6/Flatten.lean      # 本轮退出码 0

# 2) 公理/签名复检（把本包 check 块临时贴到文件末尾再编；本轮输出见 check_output.txt）

# 3) Ω1 数值复算（在 <build-workspace> 下）
Set-Location <build-workspace>
$env:PYTHONUTF8 = "1"
python -B plan_v6\runs\protocol\omega1.py
```

本轮 `lake env lean MathlibEnv/V6/Flatten.lean` 退出码 **0**；`#print axioms` 四条主定理都是
`[propext, Classical.choice, Quot.sound]`。文件未跑 `lake build`，未做 Git 操作，未改他人文件。

## 5. 文件清单

| 路径 | 内容 |
|---|---|
| `mathlib_env/MathlibEnv/V6/Flatten.lean` | Ω2 全部 Lean 内容（含具体实例 `exDAG`）+ Ω3 四个机检结论（1047 行） |
| `plan_v6/runs/protocol/RESULT.md` | 本文件 |
| `plan_v6/runs/protocol/check_output.txt` | `#check` 全部 public 定理签名 + `#print axioms` |
| `plan_v6/runs/protocol/omega1.py`、`omega1_out.txt` | Ω1 数值复算脚本与原始输出 |
| `plan_v6/runs/protocol/draft/` | 过程探针（`Probe*.lean`，不参与验收；可删） |
