# repair 包 RESULT（题 D4–D5，V6）

工作根 `<build-workspace>`；Lean 工程 `lean`（Lean 4.36.0 + Mathlib v4.36.0）。
本包独占文件：`mathlib_env/MathlibEnv/V6/LatinRepair.lean`、`mathlib_env/MathlibEnv/V6/ShortWords.lean`，
运行目录 `plan_v6/runs/repair/`。未跑 `lake build`，未做 Git，未安装包。

---

## 0. 一句话结论

* **D4 主体已机检**（`LatinRepair.lean`，`lake env lean` 退出码 **0**）：
  构造出的“只在子群 `H` 的列交换行 `0` 与 `m` 的输出”的拉丁表满足
  `(N-2)^4 ≤ commCount`（故 `p ≥ (1-2/N)^4 ≥ 1-8/N`）、不是任何交换群同位表，
  且对任意 `c<1` 存在奇阶实例 `p>c`——**奇数阶不存在统一常数间隙**。
* **N=21 的精确实例**：`commCount = 141129`、`p = 5227/7203 ≈ 0.7256698`。
  该值由**有限穷举脚本精确复算**（`verify_d4_21.py`，见 §4）；
  Lean 内 `decide +kernel` 直接判定 21⁴=194481 个四元组在默认心跳下确定性超时
  （见 §5，属**未完成**项，不作为机检定理上报）。
* **D5 分两层**（第二轮补）：
  * 第 1 步的两个计数核心已机检（`relCount_le`、`bad_mass_le`）；
  * 第 3–5 步中**可脱离概率的部分已机检为条件定理**（`exists_rowEquiv` 行分配、
    `latinOfRowEquiv` 拉丁表、`d5_preserves_good_rows`、`d5_repair_bound`、
    `d5_non_group_needs_two_rows` 等，见 §6）；
  * 仍为显式假设/未机检：`ShortWordUnique`（第 2 步）、`hComm`（第 4 步“阿贝尔”）、
    以及“非任何群同位”的性格检查（`D5RepairStatement` 仍是登记命题）。

---

## 1. D4.1 拉丁表构造（已机检）

**构造（原始量词）**：设 `N, m : ℕ`，`[NeZero N]`，`m ∣ N`，`0 < m`，`m < N`。
取 `H = m·Z_N = {x : Fin N | m ∣ x.val}`。在循环表 `f(a,b) = a + b`（`Fin N` 的环加法）上，
若 `a ∈ {0, m}` 且 `b ∈ H`，把 `a` 换成 `m - a`。即
`f(a,b) = a + b`（`a ∉ {0,m}` 或 `b ∉ H`），`f(0,b) = m + b`、`f(m,b) = b`（`b ∈ H`）。

**证明要点**：`H` 对 `±m` 封闭且反射封闭（`memH_add` / `memH_sub`）；行 `0` 是
`σ : x ↦ (x ∈ H ? x+m : x)`、行 `m` 是 `τ : x ↦ (x ∈ H ? x : x+m)`，二者互逆；
普通行是平移 `a + ·`。列 `b ∉ H` 是纯平移，列 `b ∈ H` 是“平移 `b + ·` 复合交换 `0,m`”，
故 `Latin.col` 双射。

定理（`#check` 原文见 `check_LatinRepair.log`）：

```
MathlibEnv.V6.alterLatin :
  (N m : ℕ) → [NeZero N] → m ∣ N → 0 < m → m < N → MathlibEnv.V5.Latin N
MathlibEnv.V6.alterLatin_row_zero :
  ∀ {N m} [NeZero N] (hmN : m ∣ N) (hm : 0 < m) (hmNlt : m < N) (x : Fin N),
    ((alterLatin N m hmN hm hmNlt).row 0) x = if m ∣ ↑x then x + ↑m else x
MathlibEnv.V6.alterLatin_row_m :
  ... ((alterLatin ...).row ↑m) x = if m ∣ ↑x then x else x + ↑m
MathlibEnv.V6.alterLatin_row_normal :
  ... {a : Fin N}, a ≠ 0 → a ≠ ↑m → ∀ (x : Fin N), ((alterLatin ...).row a) x = a + x
MathlibEnv.V6.alterLatin_row_eq_addLeft :
  ... {a : Fin N}, a ≠ 0 → a ≠ ↑m → (alterLatin ...).row a = Equiv.addLeft a
MathlibEnv.V6.sigma / MathlibEnv.V6.tau :
  {N : ℕ} → [NeZero N] → (m : ℕ) → m ∣ N → m < N → Equiv.Perm (Fin N)
MathlibEnv.V6.memH_add / memH_sub :
  ... m ∣ N → m < N → ∀ x, memH m (x ± ↑m) ↔ memH m x
```

（辅助定理：`memH_zero`、`val_natCast_of_lt`、`one_val`、`natCast_ne_zero`、
`not_memH_neg_one`、`addLeft_apply`、`sigma_apply`、`tau_apply`、`sigma_symm_apply`、
`tau_symm_apply`、`rowFun_zero`、`rowFun_m`、`rowFun_normal`。）

---

## 2. D4.2 `p` 的下界（已机检）

未动行（`N-2` 个）任意四元组的相对置换都是平移 `T_{a-b}`，两两交换；故计数
`(N-2)^4 ≤ commCount`。这就是可机检的形式，不依赖 `N=21` 的精确值。

```
MathlibEnv.V6.card_erase_rows :
  ∀ {N m} [NeZero N], 0 < m → m < N → #((univ.erase 0).erase ↑m) = N - 2
MathlibEnv.V6.commute_addLeft :
  ∀ {N} [NeZero N] (x y : Fin N), Commute (Equiv.addLeft x) (Equiv.addLeft y)
MathlibEnv.V6.delta_normal :
  ... {a b}, a ≠ 0 → a ≠ ↑m → b ≠ 0 → b ≠ ↑m →
    (alterLatin N m hmN hm hmNlt).delta a b = Equiv.addLeft (a - b)
MathlibEnv.V6.commCount_ge_normal_four :
  ... (N - 2) ^ 4 ≤ MathlibEnv.V5.commCount (alterLatin N m hmN hm hmNlt)
```

概率形式（`p = commCount / N^4`，`p ≥ (1-2/N)^4` 且 `≥ 1-8/N`）：

```
MathlibEnv.V6.d4_p_lower :
  ∀ {N m} [NeZero N] (hmN : m ∣ N) (hm : 0 < m) (hmNlt : m < N),
    2 ≤ N →
      (1 - 2 / ↑N) ^ 4 ≤ ↑(commCount (alterLatin N m hmN hm hmNlt)) / ↑N ^ 4 ∧
      1 - 8 / ↑N ≤ ↑(commCount (alterLatin N m hmN hm hmNlt)) / ↑N ^ 4
```

其中 `(1-2/N)^4 ≥ 1-8/N` 是对 `x = 2/N ∈ [0,1]` 的 `(1-x)^4 - (1-4x) = x²((x-2)²+2) ≥ 0`，用 `nlinarith` 机检。
注意：**单个 `p>0.7` 不能否定“存在某个小于 1 的统一上界”**，统一间隙只能用 §3 的族来否定。

---

## 3. D4.3 非群同位 + 奇数族（已机检）

**非群同位（原始量词）**：`∀ {N m}`，`[NeZero N]`，`m ∣ N`，`0 < m`，`m < N`，`3 ≤ m` 时，
`¬ IsAbelianIsotope (alterLatin N m hmN hm hmNlt)`。

证明路线（按题书）：取 `Δ_{0,1}` 与 `Δ_{2,1}`，在点 `0` 求值：
`Δ_{0,1}(0) = -1`、`Δ_{2,1}(0) = 1`、`Δ_{0,1}(1) = m`、`Δ_{2,1}(-1) = 0`，于是
`(Δ_{0,1}Δ_{2,1})(0) = m ≠ 0 = (Δ_{2,1}Δ_{0,1})(0)`，二者不交换。假设是交换群同位表，则由
`MathlibEnv.V5.comm_iff_abelian_isotope` 得 `commCount = N^4`，再由
`MathlibEnv.V5.commCount_eq_total_iff` 得全部相对置换两两交换——矛盾。

```
MathlibEnv.V6.eval_delta01_zero / _one / eval_delta21_zero / eval_delta21_neg_one :
  ... 3 ≤ m → ((alterLatin ...).delta 0 1) 0 = -1
            / ((alterLatin ...).delta 0 1) 1 = ↑m
            / ((alterLatin ...).delta 2 1) 0 = 1
            / ((alterLatin ...).delta 2 1) (-1) = 0
MathlibEnv.V6.d4_not_group_isotope :
  ∀ {N m} [NeZero N] (hmN : m ∣ N) (hm : 0 < m) (hmNlt : m < N),
    3 ≤ m → ¬ MathlibEnv.V5.IsAbelianIsotope (alterLatin N m hmN hm hmNlt)
```

**奇数族（正确量词：任意 `c<1` 可被超过）**：

```
MathlibEnv.V6.d4_odd_no_uniform_gap :
  ∀ c < 1,
    ∃ N, ∃ (_ : NeZero N), ∃ L,
      Odd N ∧ 4 ≤ N ∧ ¬ MathlibEnv.V5.IsAbelianIsotope L ∧
        c < ↑(MathlibEnv.V5.commCount L) / ↑N ^ 4
```

证明：给定 `c<1`，令 `ε0 = 1-c > 0`，取 `n` 使 `8/ε0 < n`（阿基米德），令 `m = 2n+1`、
`N = 3m`（奇）。`n ≥ 1` 故 `m ≥ 3`；`d4_p_lower` 给 `p ≥ 1-8/N`，而
`8 < n·ε0` 推出 `8/(3m) < ε0`，故 `p > c`。`N` 为任意大的奇数 ⇒ 不存在统一 `<1` 的界。

---

## 4. N=21 的精确实例（有限穷举复算；**非 Lean 机检**）

题书 §D4 与 `check_v6_seeds.py` 均给出 `N=21, h=3` 的 `p = 5227/7203`。本包另写
`verify_d4_21.py` 做**独立逐对穷举**（整数置换、精确分数，无浮点）：

* 表定义与 §1 完全相同（`h=3, m=7, N=21`），重新验证每行每列是置换；
* 枚举全部 `21^4 = 194481` 个有序行四元组，精确判断
  `Commute(Δ_{a,b}, Δ_{c,d})`；
* 结果：`commCount = 141129`，`p = 141129/194481 = 5227/7203 ≈ 0.7256698`。

同脚本对 `h=3` 的奇数族（穷举范围 `N ≤ 33`，即 `m = 3,5,7,9,11`）给出：

| N | m | commCount | p |
|---|---|---|---|
| 9 | 3 | 4041 | 449/729 ≈ 0.61591 |
| 15 | 5 | 33777 | 417/625 = 0.6672 |
| 21 | 7 | 141129 | 5227/7203 ≈ 0.72567 |
| 27 | 9 | 409041 | 45449/59049 ≈ 0.76968 |
| 33 | 11 | 951561 | 35243/43923 ≈ 0.80238 |

并逐项检查 `(1-2/N)^4 ≤ p < 1` 与 `1-8/N ≤ p`。
**范围声明**：`N ≥ 39`（`m ≥ 13`）**未**在此脚本穷举——脚本只证明它跑过的范围；
一般下界与非同位性由 §2、§3 的 Lean 定理覆盖，不需要逐例穷举。

（另：`check_v6_seeds.py` 的 `cyclic()` 行也复算了该值：
`D4 | N=21 subgroup=3 p=5227/7203 distinct relative rows=95`，见 `seed_check.log`。
同日志的 D2 行为
`D2 | Z8, k=3 (cell-disjoint), equivalent to k=1; p=5/8, p2=851/2048`
——这是 `rank` 包 D2 的种子；本包只负责复跑并记录，不主张其结论。）

**公理检查**：`#print axioms` 显示
`commCount_ge_normal_four`、`d4_p_lower`、`d4_not_group_isotope`、`d4_odd_no_uniform_gap`、
`relCount_le`、`bad_mass_le` 都只依赖 `[propext, Classical.choice, Quot.sound]`
（日志 `axioms_LatinRepair.log`、`axioms_ShortWords.log`），无自定义公理。

---

## 5. 未完成项

1. **`commCount (alterLatin 21 7 …) = 141129` 的 Lean 内核机检未完成**。
   - 尝试 A：`draft/Probe21.lean` 用显式 21×21 置换表 + `Kiro.commCount_eq_card_filter` +
     `decide +kernel`；默认心跳（200000 heartbeats）在约 159 秒处报
     `(kernel) deterministic timeout`（日志 `draft/probe21.log`）。
   - 尝试 B：`maxHeartbeats` 提到 16,000,000 重跑；进程跑到约 10 分钟、**RSS 33 GB** 仍不
     收敛（CPU 555 s，仍无输出），为避免机器内存风险人工终止，**未产生日志**。
   - 结论：21⁴ 个四元组 × 置换相等判定的内核归约在本机不可行（与
     `MECHANICAL_PITFALLS.md` D9 的 `decide` 规模警告一致）。因此 §4 的精确值**只**作为
     有限穷举事实上报，不写成机检定理。
   - 未采用的替代路线：把 `commCount` 精确公式（`h=3` 时为
     `81m⁴ - 216m³ + 468m² - 324m + 72`，`m=7` 得 141129；已由脚本在 `m=3,5,7,9,11` 上核对）
     按类型计数在 Lean 里完整形式化——需要 9 类相对置换两两交换条件的完整分情形，
     本轮时间不够。
2. **原题“对任意合数 `N ≥ 6`”**：本文件的构造对任意满足 `m ∣ N`、`1 < m < N` 的 `(N,m)`
   都成立（不要求 `h ≥ 2` 单独出现），但**没有**在 Lean 里显式证“每个合数 `N ≥ 6` 都存在
   这样的 `m`”这一纯数论存在性命题；奇数族结论（§3）已足够否定“统一间隙”，
   但“更强：每个合数阶”这一句仍是纸面（`N=ab` 取 `m=b` 即可，`b≥3`，平凡）。
3. **D5 第 2/4 步未形式化、第 5 步性格检查未形式化**（见 §6）：第 3–5 步的可脱离概率部分
   已作为条件定理机检（`d5_repair_bound` 等），仍缺 `ShortWordUnique`（第 2 步）、
   `hComm`（第 4 步阿贝尔）与“非任何群同位”的最终检查。

---

## 6. D5（`ShortWords.lean`）：第 1 步已机检；第 3–5 步的条件版已机检；第 2/4 步仍为显式假设

### 已机检（第 1 步的计数核心）

```
MathlibEnv.V6.relCount :
  {N : ℕ} → MathlibEnv.V5.Latin N → Equiv.Perm (Fin N) → ℕ
MathlibEnv.V6.relCount_le :
  ∀ {N} (L : Latin N), 0 < N → ∀ (Q : Equiv.Perm (Fin N)), relCount L Q ≤ N
MathlibEnv.V6.bad_mass_le :
  ∀ {ι} [Fintype ι] [DecidableEq ι] (w f : ι → ℚ) (B : ι → Prop) [DecidablePred B],
    (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ f i) → (∀ i, B i → 1/16 < f i) →
      ∀ ε, (∑ i, w i * f i ≤ ε) → ∑ i with B i, w i ≤ 16 * ε
```

* `relCount_le` 就是题书第 1 步“`U` 在任一点均匀 ⇒ 单个置换质量 ≤ 1/N”的行对版本：
  固定列 `b`，`a ↦ Δ_{a,b} = P_a P_b^{-1}` 单射（`P_b` 是置换、列 `b` 是双射），
  故取到同一 `Q` 的行对至多 `N` 个。
* `bad_mass_le` 是“坏置换总质量 ≤ 16ε”的纯计数平均论证。

### 显式命题（**未机检**，登记用）

```
MathlibEnv.V6.RowsEditAtMost :
  {N : ℕ} → Latin N → Latin N → ℕ → Prop
MathlibEnv.V6.ShortWordUnique :
  {N : ℕ} → Finset (Equiv.Perm (Fin N)) → Prop     -- 第 2 步（外部假设，未证）
MathlibEnv.V6.D5RepairStatement : ℕ → Prop
```

`D5RepairStatement N` 的精确量词（写在文件里）：
`0 < N → ∀ L : Latin N, (1 - commCount L / N^4 ≤ 1/128) → ∃ L' : Latin N,
IsAbelianIsotope L' ∧ ∃ k, (k:ℚ) ≤ 16·(1-commCount L/N^4)·N ∧ RowsEditAtMost L L' k`。

**缺的步骤（明确）**：第 2 步“短词唯一性”（`U` 同时与长度 ≤6 词的所有字母交换的概率
`≥ 1-6/16 > 1/2` 的并集界 + 置换群轨道传播）；第 3 步 `G = {Q_iQ_j^{-1}}` 的两组点集必相交
与长度 4+2 的短词比较；第 4 步“中心化子超过半群 ⇒ 等于全群”；第 5 步把缺的群元配给坏行
并交付拉丁表与同位证书。**其中第 3–5 步中不依赖概率的推论链已在下面作为条件定理机检**；
`D5RepairStatement` 只是把这些缺失前提取为显式命题的登记，本身不是机检定理。

### 第 3–5 步的条件定理（**NEW，已机检**，第二轮补）

设定：`N ≥ 2`；`L : Latin N`；`G : Subgroup (Equiv.Perm (Fin N))` 满足
`htrans : ∀ y z, ∃ g : G, (g : Perm) y = z` 与 `hcard : Fintype.card G = N`
（即题书要求的“正则性：传递 + 基数 N”）；好行集 `A : Finset (Fin N)`，
`hA : ∀ i ∈ A, L.row i ∈ G`。

| 定理（全部 EXIT=0，公理只有 `propext/Classical.choice/Quot.sound`） | 内容 |
|---|---|
| `regular_eval_bijective` | 正则性 ⇒ `g ↦ g y` 是 `G ≃ Fin N`（单点求值双射） |
| `regular_free` | 正则性 ⇒ 非恒等元无不动点（推导，非额外假设） |
| `exists_rowEquiv` | 好行在 `G` 的像 + 坏行的补集双射 ⇒ 行号双射 `R : Fin N ≃ G`，且在 `A` 上与 `L.row` 相同（**行分配**） |
| `latinOfRowEquiv` + `_row` | 由 `R` 构造拉丁表：行是 `G` 的元素，列双射由 `regular_eval_bijective` 复合 `R` |
| `d5_preserves_good_rows` | 好行不变 ⇒ `RowsEditAtMost L L' (N - #A)` |
| `d5_repair_bound` | 若 `#(N - A) ≤ 16εN` 且 **`G` 阿贝尔**（显式 `hComm`），则存在 `L'`：`IsAbelianIsotope L'`、在全部好行上与 `L` 相同、且改整行数 `k ≤ 16εN`（`k := N - #A`） |
| `d5_non_group_needs_two_rows` | 若 `L'` 是阿贝尔群同位表且两者只在至多一行上不同，则 `L` 也是群同位表 ⇒ **非群同位表至少需改两行** |

证明要点：`d5_repair_bound` 里 `L'` 的全部行都是 `G` 的元素，故一切相对置换
`Δ_{a,b} ∈ G`，由 `hComm` 两两交换；于是 `commCount L' = N^4`，再由 V5 的
`comm_iff_abelian_isotope` 得 `IsAbelianIsotope L'`（不需要显式构造群表）。
`d5_non_group_needs_two_rows` 用列双射：其余行在每个列上取值相同 ⇒ 同一列里被删去的
那个值相同 ⇒ 最后一行相同；两张拉丁表行相同即相等（`latin_ext`，`col` 是 Prop 值）。

**仍依赖显式假设（未机检）的部件**：
* `ShortWordUnique`（第 2 步短词唯一性/轨道传播）——决定 `Q_i ∈ G` 与正则群 `G` 的存在；
* `htrans`/`hcard`（第 2–3 步）——正则性本身；
* `hComm`（第 4 步“中心化子超过半群 ⇒ 阿贝尔”）；
* `hbad`（第 1 步 `bad_mass_le` 的结论换算成 `#(N−A) ≤ 16εN`，第 1 步计数已在
  `relCount_le`/`bad_mass_le` 机检，但“坏行数 = N−|A| ≤ 16εN”这一步的衔接未形式化）；
* **“非任何群同位”仍未机检**：`D5RepairStatement` 里的最终性格检查（新表不是任何群
  同位表）没有形式化；本次只证了“改 ≤16εN 行可得到**某个**阿贝尔群同位表”。

---

## 7. 重放命令

```powershell
Set-Location <build-workspace>
$env:PATH = "<lean-bin>;$env:PATH"
$env:PYTHONUTF8 = "1"

# 1) Lean 单文件检查（退出码 0；未跑 lake build）
Set-Location lean
lake env lean MathlibEnv/V6/LatinRepair.lean   # EXIT=0
lake env lean MathlibEnv/V6/ShortWords.lean    # EXIT=0
Set-Location <build-workspace>

# 2) 首轮种子检查（D2/D4 行）
python -B plan_v6\check_v6_seeds.py
#   -> D2 | Z8, k=3 (cell-disjoint), equivalent to k=1; p=5/8, p2=851/2048
#   -> D4 | N=21 subgroup=3 p=5227/7203 distinct relative rows=95
#   -> V6 SEED CHECKS PASSED

# 3) N=21 精确复算（有限穷举；写死断言 commCount=141129, p=5227/7203）
python -B plan_v6\runs\repair\verify_d4_21.py   # EXIT=0

# 4) （可选，慢且已知不可行）N=21 的 Lean 内核判定探针：默认心跳约 159 s 报
#    `(kernel) deterministic timeout`；提高心跳会吃到 33 GB 内存不收敛。不建议重跑。
# lake env lean <build-workspace>/plan_v6\runs\repair\draft\Probe21.lean
```

实证日志：`seed_check.log`、`verify_d4_21.log`、`check_LatinRepair.log`、`check_ShortWords.log`、
`draft/probe21.log`（默认心跳超时原文）。

## 8. 文件清单

| 路径 | 状态 |
|---|---|
| `mathlib_env/MathlibEnv/V6/LatinRepair.lean` | 交付，`lake env lean` 退出码 0 |
| `mathlib_env/MathlibEnv/V6/ShortWords.lean` | 交付，`lake env lean` 退出码 0（PARTIAL 已标注） |
| `plan_v6/runs/repair/verify_d4_21.py` + `.log` | 有限穷举复算脚本 |
| `plan_v6/runs/repair/explore_d4*.py` | 推导用的探索脚本（h=3 计数公式） |
| `plan_v6/runs/repair/draft/Probe21.lean`、`gen_probe21.py` | 内核判定探针（未完成项） |
| `plan_v6/runs/repair/check_*.log` | 每条 public 定理的 `#check` 输出（含第二轮 `check_ShortWords2.log`） |
| `plan_v6/runs/repair/axioms_*.log` | `#print axioms` 输出（只允许的三个公理） |
| `plan_v6/runs/repair/seed_check.log` | `check_v6_seeds.py` 输出 |
