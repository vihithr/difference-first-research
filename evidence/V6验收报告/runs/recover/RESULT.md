# V6 包 `recover`（Q4–Q6）结果报告

**工作根** `<build-workspace>`；Lean 工程 `lean`（Lean 4.36.0 + Mathlib v4.36.0）。
**独占 Lean 文件**：`mathlib_env/MathlibEnv/V6/Recovery.lean`（只 import `MathlibEnv.V6.Core` + Mathlib）。
**本目录产物**：

| 文件 | 内容 |
|---|---|
| `RESULT.md` | 本报告 |
| `summary_oracle_raw.txt` | `python -B plan_v6\summary_oracle.py` 原始标准输出/错误输出的完整落盘 |
| `recover_checks.lean` | 交付模块全部 public 定理的 `#check` + `#print axioms` 源文件 |
| `check_output.txt` | 上述检查的 Lean 原始输出（含 `#check` 完整类型与公理依赖） |
| `draft/` | 探针/联编用草稿（**不是**交付 Lean 文件，不进 `MathlibEnv/V6/`） |

---

## 0. 重放命令（全部在 `<build-workspace>` 下）

```powershell
$env:PATH = "<lean-bin>;$env:PATH"
$env:PYTHONUTF8 = "1"

# 1) 交付模块单文件编译（不跑 lake build）
Set-Location lean
lake env lean MathlibEnv/V6/Recovery.lean          # 退出码 0（2026-12-13 复跑）

# 2) #check / #print axioms（把交付文件与检查清单拼成一个可编译文件再跑）
Set-Location <build-workspace>
# draft/recover_checks_all.lean = Recovery.lean + recover_checks.lean（去掉其中的 import 行）
lake env lean ../plan_v6/runs/recover/draft/recover_checks_all.lean
# 原始输出见 check_output.txt：exit code 0，公理全部 ∈ {propext, Classical.choice, Quot.sound}

# 3) 数值复核（Q4/Q5 行）
python -B plan_v6\summary_oracle.py               # "V6 SUMMARY CHECKS PASSED"，见 §6
```

**编译退出码：0**（`lake env lean MathlibEnv/V6/Recovery.lean`，无 error；仅有 `if_pos/if_neg/push_neg`
弃用与未用 section 变量的 warning，不影响验收）。退出码与命令记录在 `compile_exit.txt`，
编译原始输出在 `compile_log.txt`。

---

## 1. 总表：逐题状态

| 题 | 状态 | 载体定理 |
|---|---|---|
| Q4 精确恢复判据（核判据、判决表存在） | **已证**（一般类型 / 任意域上的线性映射） | `q4_factor_iff`、`q4_kernel_criterion` |
| Q4 三位标量 `x+y+z`：全奇偶可恢复 / 单位不可恢复（碰撞见证） | **已证** | `q4_sum_reads_parity` |
| Q4 三位非空掩码分类：可从 `x+y+z` 读出的奇偶任务恰为全集 | **已证** | `q4_mask_classification` |
| Q4 `x+2y+4z` 八状态单射 | **已证**（内核有限验证，8×8 表） | `q4_weighted_recovers_all` |
| Q4 "八个可区分等级"的精确形式：任何 `2^b` 等级读法须 `b ≥ 3`；`b = 3` 足够 | **已证** | `q4_eight_levels_necessary`、`q4_three_levels_suffice` |
| Q5a 最少侧信息位数 `⌈log₂ max_z m_z⌉`（有限，精确 iff） | **已证** | `q5_min_side_bits`、`q5_min_side_bits_ceil` |
| Q5b 路径图边 XOR：`c` 个分量恰 `2^c` 个解 | **已证**（每分量一条等长路径） | `q5_path_two_solutions`、`q5_path_xor_components` |
| Q5b 每分量一个锚点唯一恢复 | **已证** | `q5_anchor_unique`（并 `q5_multi_unique`、`q5_multi_sol_exists`） |
| Q5b 无锚点时线性读数可从边码恢复 ⇔ 分量内权重和为 0（0/1 权重即"支持为偶数"） | **已证** | `q5_parity_task_iff`（工具 `flipComp_psol`、`wsum_flipComp`） |
| Q5c 最小距离 = 非零最小割 `λ_min` | **已证**，但把割的两条代数性质写成**外部假设**（见 §5） | `q5_min_cut_distance` |
| Q5c 最坏可纠正 `⌊(λ_min−1)/2⌋` 条任意翻边（充分 + 必要） | **已证**（同上外部假设） | `q5_min_cut_correction`、`radius_identity` |
| Q6 第 1 档"仅训练时"（固定编码 ⇒ 同码不可区分） | **已证** | `q6_training_only_collision` |
| Q6 第 2 档"部署时可查询"（查询是旧码的确定函数 ⇒ 无新信息） | **已证**（确定性版） | `q6_query_no_gain_of_derived` |
| Q6 第 3 档"部署时重新采样"（视角只由码决定 ⇒ 该次缺失事实找不回） | **已证**（确定性版） | `q6_resample_same_code_same_view` |
| Q6 对数读出器最优改善 = `I(Y;M\|Z)`（有限、实值熵/互信息等式） | **纸面 / 未完成**（精确陈述见 §7，未形式化） | — |
| Q5a 发送者只见 `u` 时的混淆图染色数刻画 | **纸面**（未形式化，见 §4） | — |
| Q5c 随机错边 vs 对抗错边、树/随机图/扩展图对照、最大似然代价 | **未完成**（未形式化也未数值测） | — |

**没有**把结论塞进假设、没有把命题换成 `True`、没有弱化量词；外部条件一律显式写出并标"外部"。
`native_decide` 未用；`q4_weighted_recovers_all` 用的是**内核** `decide`（8×8 = 64 项真值表）。

---

## 2. Q4：线性观测的精确恢复

### 2.1 原始量词与定义

```lean
/-- 任务 t 可由观测 A 精确恢复：同一观测必给同一任务值。 -/
def Recoverable (A : X → Z) (t : X → Y) : Prop := ∀ x x', A x = A x' → t x = t x'
```

### 2.2 定理全名 + 完整类型（自 `check_output.txt` 逐字）

```lean
q4_factor_iff :
  ∀ {X : Type u_1} {Z : Type u_2} {Y : Type u_3} [Nonempty Y] (A : X → Z) (t : X → Y),
    Recoverable A t ↔ ∃ g, ∀ (x : X), g (A x) = t x

q4_kernel_criterion :
  ∀ {R : Type u_1} [inst : Field R] {n m : ℕ}
    (A : (Fin n → R) →ₗ[R] Fin m → R) {Y : Type u_2} (t : (Fin n → R) → Y),
    Recoverable (fun x => A x) t ↔
      ∀ (d : Fin n → R), A d = 0 → ∀ (x : Fin n → R), t (x + d) = t x

q4_sum_reads_parity :
  (∀ (x y : Tri), tsum x = tsum y → tsum x % 2 = tsum y % 2) ∧
    (∃ x y, tsum x = tsum y ∧ x ≠ y ∧ x 0 ≠ y 0) ∧
    ∃ x y, tsum x = tsum y ∧ x ≠ y

q4_mask_classification :
  ∀ (S : Finset (Fin 3)), S.Nonempty →
    ((∀ (x y : Tri), tsum x = tsum y → tpar S x = tpar S y) ↔ S = univ)

q4_weighted_recovers_all : ∀ (x y : Tri), twt x = twt y → x = y

q4_eight_levels_necessary :
  ∀ (b : ℕ) (φ : ℕ → Fin (2 ^ b)),
    Recoverable (fun x => φ (twt x)) (fun x => x) → 3 ≤ b

q4_three_levels_suffice : Recoverable (fun x => twtFin x) (fun x => x)
```

其中 `Tri := Fin 3 → Bool`，`tsum x = x₀+x₁+x₂`（整数读数），`tpar S x = (∑_{i∈S} x_i) % 2`，
`twt x = x₀ + 2x₁ + 4x₂`，`twtFin x = ⟨twt x, twt x ≤ 7⟩ : Fin 8`。

### 2.3 要点（人话）

* `q4_sum_reads_parity` 的碰撞见证是 `dirac 0` 与 `dirac 1`（读到同一个和 1，但第 0 位不同）：
  **一个标量永远分不清"哪一位亮"**，这不是"维数变小"的模糊说法，而是具名反例。
* `q4_mask_classification` 把"能读什么"完全分类：非空掩码 `S` 的奇偶任务可从 `x+y+z` 恢复
  当且仅当 `S = univ`。所以 `S={0,1}` 这类部分奇偶**读不出**（虽然它的值被隐含）。
* `q4_eight_levels_necessary` 是"无限实数精度不能赠送"的**精确有限形式**：
  `x+2y+4z` 在实数上单射，但任何把读数压进 `2^b` 个等级的读法仍要 `b ≥ 3`；
  `q4_three_levels_suffice` 说明界是紧的。
* `q4_kernel_criterion`：`ker A` 里出现任何"任务改变量"`d`（`A d = 0` 但 `t(x+d) ≠ t x`）就失败；
  反之核避开全部目标冲突就可精确恢复。这是 Q4 题面的"核判据"，两个方向都证了。

---

## 3. Q5a：最少侧信息位数

```lean
/-- 纤维 q=z 内出现的目标值集合（其基数为题面的 m_z）。 -/
def fibreTargets (q : X → Z) (t : X → Y) (z : Z) : Finset Y :=
  (Finset.univ.filter (fun x => q x = z)).image t

q5_min_side_bits :
  ∀ {X : Type u_1} {Z : Type u_2} {Y : Type u_3} [Fintype X]
    [DecidableEq Z] [DecidableEq Y] [Nonempty Y] (q : X → Z) (t : X → Y) (b : ℕ),
    (∃ msg dec, ∀ (x : X), dec (q x) (msg x) = t x) ↔
      ∀ (z : Z), #(fibreTargets q t z) ≤ 2 ^ b

q5_min_side_bits_ceil :
  ∀ {X : Type u_1} {Z : Type u_2} {Y : Type u_3} [Fintype X] [DecidableEq Z] [DecidableEq Y]
    [Nonempty Y] [Fintype Z] [Nonempty Z] (q : X → Z) (t : X → Y) (b : ℕ),
    (∀ (z : Z), #(fibreTargets q t z) ≤ 2 ^ b) ↔ Nat.clog 2 (maxFibreTargets q t) ≤ b
```

* 消息空间取 `Fin (2^b)`：**恰** `2^b` 个固定长度码字（题面"额外固定长度"的精确模型）。
* 必要性：同一纤维内 `m_z` 个不同目标值必须用不同码字 ⇒ `m_z ≤ 2^b`
  （在 `{y // y ∈ fibreTargets}` 上显式构造单射，走 `Fintype.card_le_of_injective`）。
* 充分性：`Finset.equivFin` + `Fin.castLE` 构造逐纤维单射码表，再 `Classical.choose` 造解码器。
* `q5_min_side_bits_ceil` 把 `2^b ≥ max_z m_z` 换成 `Nat.clog 2 (max_z m_z) ≤ b`，即题面的 `⌈log₂⌉`。

**与 V1/V2 证书/染色对照（未形式化，纸面）**：题面后半"若发送者只见 `u`，先查 `(u,z)` 是否唯一决定目标；
否则建混淆图，最少不同码字是图的染色数"——本包**只**形式化了发送者见完整 `x` 的主命题（即上面两条），
混淆图染色数部分列为**未完成**（时间用尽，见 §8）。对照所需接口 V1/V2 的证书与染色未在本文件展开。

---

## 4. Q5b：路径图边 XOR

模型：顶点空间 `Fin c × Fin (n+1)`（`c` 个连通分量，每分量一条 `n+1` 顶点的等长路径），
边数据 `b : Fin c → Fin n → ZMod 2`，方程 `f (z, castSucc i) + f (z, succ i) = b z i`。

```lean
def PSol (c n : ℕ) (b : Fin c → Fin n → ZMod 2) (f : Fin c × Fin (n + 1) → ZMod 2) : Prop :=
  ∀ (z : Fin c) (i : Fin n), f (z, Fin.castSucc i) + f (z, Fin.succ i) = b z i

q5_path_two_solutions :
  ∀ {n : ℕ} (b : Fin n → ZMod 2),
    Nat.card { f // ∀ (i : Fin n), f i.castSucc + f i.succ = b i } = 2

q5_path_xor_components :
  ∀ (c n : ℕ) (b : Fin c → Fin n → ZMod 2),
    Nat.card { f // PSol c n b f } = 2 ^ c

q5_anchor_unique :
  ∀ {c n : ℕ} (b : Fin c → Fin n → ZMod 2) {f f' : Fin c × Fin (n + 1) → ZMod 2},
    PSol c n b f → PSol c n b f' → (∀ (z : Fin c), f (z, 0) = f' (z, 0)) → f = f'

q5_parity_task_iff :
  ∀ {c n : ℕ} (b : Fin c → Fin n → ZMod 2) (w : Fin c × Fin (n + 1) → ZMod 2),
    (∀ (f f' : Fin c × Fin (n + 1) → ZMod 2),
        PSol c n b f → PSol c n b f' → wsum w f = wsum w f') ↔
      ∀ (z : Fin c), ∑ i, w (z, i) = 0
```

辅助定理（全部已证）：`pathSol_solve`（重构解满足全部边方程）、`pathSol_unique`
（解由第 0 顶点唯一决定，用 `Fin.induction` 归纳）、`pathSol_add`（两解之差为常数 —— 整体翻转自由度）、
`q5_multi_sol_exists`、`q5_multi_unique`、`flipComp_psol`（整分量翻转仍满足方程）、
`wsum_flipComp`（翻转一个分量使线性读数恰增加该分量的权重和）。

* "`c` 个分量恰 `2^c` 个解"= `q5_path_xor_components`，用 `Nat.card_congr` 与
  `{f // PSol} ≃ (Fin c → ZMod 2)`（锚点向量）证明，再 `Nat.card_fun` + `Nat.card_zmod`。
* "每分量一个锚点可唯一恢复"= `q5_anchor_unique`（并 `q5_multi_unique` 给出 f 由锚点向量**完全确定**的形式）。
* "无锚点时分量内任务支持必须为偶数"= `q5_parity_task_iff`：线性读数 `∑_p w p·f p` 可恢复
  ⇔ 每个分量内 `∑_i w (z,i) = 0`；取 `w` 为支撑 `S` 的 0/1 示性向量时即"分量内支持个数为偶数"。
  （该定理的陈述用权重 `w` 而非 `Finset S`，是为了不收窄一般性；两者等价，见 docstring。）
* 非交换情形的乘法顺序 / 整体规范自由度：本包在 `ZMod 2`（交换、指数 2）上做，**未**形式化非交换。

---

## 5. Q5c：无锚二元图的成败半径 = 非平凡最小割

### 5.1 外部假设（显式写下，标注"外部"，不代替图论展开）

把"割"抽象为 `δ : Finset V → Finset (Fin L)`（`V` 有限顶点集，`Fin L` 边集），并假设两条标准
割代数性质（**外部**，未在本文件从边集推出）：

1. `h ∅`：`δ ∅ = ∅`；
2. `hxor`：`∀ S T, δ S ∆ δ T = δ (S ∆ T)`（顶点侧对称差 ↦ 边码侧对称差）。

（对称差 `sd` 是本文件自带的定义，`#check` 见 `check_output.txt`。）

### 5.2 定理

```lean
q5_min_cut_distance :
  ∀ {L : ℕ} {V : Type u_1} [Fintype V] [inst : DecidableEq V] {δ : Finset V → Finset (Fin L)},
    δ ∅ = ∅ →
      (∀ (S T : Finset V), sd (δ S) (δ T) = δ (sd S T)) →
        (cutSizes δ).Nonempty →
          ∀ (S T : Finset V), δ S ≠ δ T → lambdaMin δ ≤ #(sd (δ S) (δ T))

q5_min_cut_correction :
  ∀ {L : ℕ} {V : Type u_1} [Fintype V] [inst : DecidableEq V] {δ : Finset V → Finset (Fin L)},
    δ ∅ = ∅ →
      (∀ (S T : Finset V), sd (δ S) (δ T) = δ (sd S T)) →
        (cutSizes δ).Nonempty →
          (∀ (t : ℕ) (R C1 C2 : Finset (Fin L)),
              2 * t + 1 ≤ lambdaMin δ →
                (∃ S, C1 = δ S) → (∃ S, C2 = δ S) →
                  #(sd R C1) ≤ t → #(sd R C2) ≤ t → C1 = C2) ∧
            ∃ R C1 C2, C1 ≠ C2 ∧ (∃ S, C1 = δ S) ∧ (∃ S, C2 = δ S) ∧
              #(sd R C1) ≤ (lambdaMin δ + 1) / 2 ∧ #(sd R C2) ≤ (lambdaMin δ + 1) / 2

radius_identity : ∀ {lam : ℕ}, 1 ≤ lam → (lam + 1) / 2 = (lam - 1) / 2 + 1
```

其中 `cutSizes δ = {n | ∃ U, (δ U).Nonempty ∧ #(δ U) = n}`，
`lambdaMin δ = sInf (cutSizes δ)`（即"非零最小割"，空集时为 0，由非空假设排除）。

* **距离 = 割**：任取两个不同合法边码 `δ S ≠ δ T`，`sd (δ S) (δ T) = δ (sd S T) ≠ ∅`，
  故其基数 ≥ `λ_min`。这同时给出"最小距离 = 非平凡最小割"（下界由 `Nat.sInf_le` 给出，
  上界由"取 `U` 达到 `λ_min`"在必要性证明里用）。
* **充分**：若 `2t + 1 ≤ λ_min`，两个合法码都在半径 `t` 内 ⇒ 距离 ≤ `2t < λ_min` ⇒ 距离 0 ⇒ 同码
  （三角不等式 `sd_tri_card` 是本文件自证，不依赖外部）。
* **必要**：取达到 `λ_min` 的非零割 `δ U`，`C1 = ∅`、`C2 = δ U`，再取 `R ⊆ δ U` 且 `#R = λ_min/2`；
  则 `#(R ∆ ∅) = λ_min/2`、`#(R ∆ δ U) = λ_min − λ_min/2`，两者都 ≤ `⌈λ_min/2⌉ = ⌊(λ_min−1)/2⌋ + 1`，
  故半径 `⌊(λ_min−1)/2⌋+1` 不再唯一可译。`radius_identity` 就是 `⌈λ/2⌉ = ⌊(λ−1)/2⌋+1`。
* 与题面"连通且至少两点"的关系：**本文件不假设连通性**。题面要求连通是为了让"非平凡割"与"非零割"
  一一对应；本文件直接把 `λ_min` 定义成**非零割**的最小基数（即"距离"意义上的最小割），
  连通情形下它与非平凡最小割一致。这个选择写在定义 `cutSizes` 里，不是把结论塞进假设。
* **未完成**（题面后半）：随机错边 vs 对抗错边、树/随机图/扩展图/主动加边对照、最大似然代价与
  存在性判据的区分——均未做（时间用尽，见 §8）。"区分最大似然代价和存在性"只做了存在性（唯一可译）。

---

## 6. Q5/V1/V2 与 Q6/L3 的对照（说明性）

* **Q5 ↔ V1/V2（证书/染色）**：本包 Q5a 用的是"纤维内目标值个数"的**计数**判据（零误差侧信息），
  Q5b 用的是**分量奇偶权重和**判据。二者都是 V1/V2 "证书/染色"语言的特例；本包没有引入 V1/V2
  的染色数定义，故**未做**真正的交叉形式化（纸面）。
* **Q6 ↔ L3（联合）**：Q6 第 1 档给的是"固定编码 + 语义损失无法写入"的反例判据（同码不可区分），
  正好是 L3 "该语义损失能否在不破坏旧对比的条件下写进参数"的**否定侧**精确条件；
  L3 的"实测更新后复核"属训练实验，本包未做。

---

## 7. Q6：三档对照（已证部分 + 纸面部分）

### 7.1 已证（确定性/精确）

```lean
q6_training_only_collision :
  ∀ {X : Type u_1} {Z : Type u_2} {Y : Type u_3} (E : X → Z) (t : X → Y) {x x' : X},
    E x = E x' → t x ≠ t x' →
      (∀ (g : Z → Y), g (E x) = g (E x')) ∧ ¬ Recoverable E t

q6_query_no_gain_of_derived :
  ∀ {X : Type u_1} {Z : Type u_2} {M : Type u_3} {Y : Type u_4}
    (q : X → Z) (h : Z → M) (t : X → Y),
    Recoverable (fun x => (q x, h (q x))) t ↔ Recoverable q t

q6_resample_same_code_same_view :
  ∀ {X : Type u_1} {Z : Type u_2} {V : Type u_3} (q : X → Z) (h : Z → V) {x x' : X},
    q x = q x' → x ≠ x' →
      (q x, h (q x)) = (q x', h (q x')) ∧
        ¬ Recoverable (fun y : X => (q y, h (q y))) (fun y => y)
```

* 第 1 档：编码固定时，同码不同任务的样本对部署端**任何**读出器 `g` 都不可区分，
  且原状态任务精确恢复不可能。这就是"训练可以改变谁与谁碰撞，但部署端看不见码外的差异"的精确版。
* 第 2 档（确定性版）：`M = h ∘ q`（查询只是旧码的确定函数）⇒ 读出 `(Z,M)` 与读出 `Z`
  能恢复的任务集合**完全相同**：不是新事实。
* 第 3 档（确定性版）：给定码后重新采样的视角只由码决定 ⇒ 同码两个不同实例得到同一视角
  ⇒ 该次缺失事实不可找回（精确反例，量词全显式）。这正是题面允许的
  "条件独立 ⇒ 无法恢复该次缺失事实"的精确（确定性）形式。

### 7.2 纸面 / 未完成（对数读出器 = 互信息）

题面第 2 档的强形式"**无限制对数读出器的最优改善恰为 `I(Y;M|Z)`（有限情形）**"未形式化。
精确陈述（已写清，未证）：

> 设 `Y, M, Z` 有限，`p : Y → M → Z → ℝ` 严格正且 `∑_{y,m,z} p y m z = 1`。记
> `s m z = ∑_y p y m z`、`r y z = ∑_m p y m z`、`sZ z = ∑_{y,m} p y m z`。
> 条件读出 `q*(y|m,z) = p y m z / s m z`。则
> **(i)** 对任何严格正、逐 `(m,z)` 归一的读出器 `q`：
> `∑ p·log q ≤ ∑ p·log q*`（即 `q*` 最优，Gibbs/KL 非负）；
> **(ii)** 最优改善 =（只用 `Z` 的最优交叉熵）−（用 `(Z,M)` 的最优交叉熵）
> = `∑_{y,m,z} p y m z · log( p y m z · sZ z / (s m z · r y z) ) =: I(Y;M|Z) ≥ 0`；
> **(iii)** 若 `p y m z = r y z · s m z / sZ z`（给定 `Z` 后 `Y ⊥ M`），则 `I = 0`，
> 即最优对数损失不变：条件独立时查询 `M` 对该次缺失事实**零信息**。

**阻塞点**：需要对 `Real.log` 在有限和上的 KL 分解做约 100–150 行实数代数（条件概率的分母非零处理、
把 `∑_{y,m,z}` 拆成 `∑_{m,z} (∑_y)` 再因子化 `s m z`、以及 (ii) 的对数恒等）。本轮时间用尽，
按"先交最小完整结果"的优先级，把它留在纸面而把三项确定性精确命题证完。**这不是维数论证**：
(iii) 给出的是"条件独立 ⇒ 增益恰为 0"的等式型反例路径，只是尚未形式化。

---

## 8. 数值复核（Q4/Q5 行）

`python -B plan_v6\summary_oracle.py` 复跑成功（退出码 0），原始输出落盘
`plan_v6/runs/recover/summary_oracle_raw.txt`。相关行逐字：

```
Q4 | side=0: recoverable parity masks=[7], max fibre=3
Q4 | side=1: recoverable parity masks=[3, 4, 7], max fibre=2
Q5 | connected path: 2 solutions without anchor, 1 with anchor
V6 SUMMARY CHECKS PASSED
```

与本包 Lean 结论的对应：

* `mask=[7]`（side=0）↔ `q4_mask_classification`：非空掩码里只有全集 `univ = 111` 可从 `x+y+z` 读出；
  脚本枚举的掩码范围是 `1..7`（非空掩码），与定理的 `S.Nonempty` 前提一致。
* `max fibre=3`（side=0）↔ `x+y+z` 的纤维最大 3 元（和 = 1 或 2 时各 3 个状态），
  这解释了为什么"哪一位亮"不可恢复（§2 碰撞见证）。
* `side=1`（额外给 `x⊕y`）时 `[3,4,7]`：这是题 Q5d 的数值旁证（本包**未**形式化 Q5d）。
* `Q5 | connected path: 2 solutions without anchor, 1 with anchor` ↔ `q5_path_two_solutions`
  （`= 2`）与 `q5_anchor_unique`（锚点后唯一）。

**本包其余 Lean 命题没有对应的 oracle 数值行**（oracle 只覆盖 Q4/Q5 各一行），
本包结论以 Lean 证明本身为准；`q4_weighted_recovers_all` 的 8×8 单射表在**内核**中复核（`decide`）。

---

## 9. 未完成项 / 阻塞（诚实清单）

1. **Q6 对数读出器 = `I(Y;M|Z)`**（有限、实值）：§7.2 的精确陈述未形式化；阻塞点是实数 KL 分解与
   条件概率分母处理的工程量，非数学障碍。第 2/3 档只交了确定性精确版。
2. **Q5a 发送者只见 `u`**：混淆图 + 染色数刻画未形式化（题面后半），与 V1/V2 的证书/染色对照未做。
3. **Q5b 群值边 / 相对置换 / 非交换乘法顺序**：只在 `ZMod 2`（交换、指数 2）上形式化；
   非交换情形与"整体规范自由度"的文字说明未形式化。随机漏边、对抗翻边未形式化。
4. **Q5c 图论展开**：割的两条代数性质是**外部假设**（未从边集 `E` 推出）；
   随机错边 vs 对抗错边、树/随机图/扩展图/主动加边对照、最大似然代价判据均未做。
   "连通且至少两点"在本文件里被替换为"存在非零割"（见 §5 最后一条），未证明图论版本的等价性。
5. **Q4a/Q4b**（随机探针、决赛、最小奇异值/受限最小增益/噪声稳定性界限）：题面 Q4 主条文只有
   核判据与三位例子被形式化；随机探针与数值稳定性部分**未做**（不在本包本次范围）。
6. **Q6 第 2 档的"按预算报键、值、查表次数、离线构建成本"**：属实验记账，未做。
7. **Q6+ 联合前沿**（内部硬码位数 / 外部侧信息位数 / 查询数 / 训练标签量的非支配前沿）：未做。

---

## 10. 纪律与合规

* **未写他人文件**：只写 `mathlib_env/MathlibEnv/V6/Recovery.lean` 与 `plan_v6/runs/recover/`；
  `draft/` 下是探针与联编文件，未放进 `MathlibEnv/V6/`。
* **未跑 `lake build`**、未做 Git、未装包、未外发；未改 Core/入口 `MathlibEnv/V6.lean`。
* **禁用词**：对 `Recovery.lean` 全文（含注释）检索
  `sorry|admit|axiom|native_decide|unsafe|implemented_by|extern` → **0 命中**。
* **公理**：`#print axioms` 全部 public 定理（见 `check_output.txt`）：15 条依赖
  `[propext, Classical.choice, Quot.sound]`（允许集内），3 条 Q6 定理**零公理**。
* `q4_weighted_recovers_all` 用内核 `decide`（64 项），**不是** `native_decide`；
  其余均为一般定理或显式构造，无 `decide` 依赖（除 `tsum_dirac` 等 3 个 3 项真值表）。
* 定理名均不以 `?` 结尾；模块 docstring 用 `/- ... -/` 置于 `import` 之后。
