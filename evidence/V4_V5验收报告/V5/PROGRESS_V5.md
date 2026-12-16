# PROGRESS_V5 — V5 验收记录（差异的复合、几何与共同生成成本 + Ω4.3 双边界）

> 生成时间：2026-12-13（Asia/Shanghai）。工作区 `<build-workspace>`，Lean 工程 `lean`。
> 题书：`plan_v5/14_plan_v5_差异的复合、几何与共同生成成本.md`（主线）、
> `plan_v5/15_plan_v5_Ω4.3_一轮回传与任意轮交互的极限.md`（Track Ω4.3）。
> 有限复算：`python plan_v5/verify_v5.py`（2026-12-13 实测 22s 全绿，输出与题书 §5 一致）。
> 验收脚本：`python plan_v5/verify_lean_v5.py --all`（扫描 `MathlibEnv/V5/**`，逐模块 `lake build`
> + 逐 public 定理 `#print axioms`，只允许 `propext/Classical.choice/Quot.sound`，0 禁用词）。

## 0. 一句话结果

V5 交付 **16 个 Lean 模块 / 7,692 行 / 391 条 public 定理与引理**，`verify_lean_v5.py --all`
**16/16 模块 PASS、退出码 0、0 禁用词、全部定理公理足迹仅 `propext/Classical.choice/Quot.sound`**；
`detect_collisions_v5.py`：16 模块 526 声明、**duplicates=0**；`lake build MathlibEnv.V5` 通过。

**两条主线的核心结论都已机检**：

* 主线：A1（拉丁表全部二元投影双射 + 二阶闭包=全空间 + log₂N bit）、B1（相对变化恒等式与重命名不变）、
  A2（`L₁*=log₂N`，整符号窗口下确界 0）、C1（`commCount = N²·#commuting = N³·#Conj`）、
  B3（非负实张量秩 `N²`）、C3（`N(N/k)^{1/8} ≤ Σd^{9/4} ≤ N^{9/8}`）、
  八元/六元/36 元对照（`S₃: 648`、`D₈: 2560`、`A₄×C₃` 与 `D₁₈×C₂` 同为 `559872`、`p=1/3`）、G1/G2（公理化价格与切割混合上限 2）。
* Ω4.3：**任意轮下界 `|supp ANF f| ≤ Σ_{j≤b+1} C(n+p,j)`**（`feedback_support_le`）、
  **`F_m` 任意轮整数下界**（`fm_any_lower`）、**一批回传精确上界**（`fm_one_upper`，三批构造、位数精确）、
  **实数分析 L1–L4**（下界反演、块宽计数、预算复核、比值夹逼）、
  **主定理 `b_c^(i)(m) = (log₂6/(c−1)+o(1))·m/log₂m` 的两边夹**（`sandwich`）与
  **比值极限 `b_c^(1)/b_c^(*) → 1`**（`bcRatio_tendsto_one`）。

---

## 1. 环境与复现命令

| 项 | 值 |
|---|---|
| Lean | 4.36.0（`lake`） |
| Mathlib | v4.36.0（`mathlib_env/.lake` 缓存已就绪） |
| 单文件编译 | `cd lean && lake env lean MathlibEnv/V5/X.lean` |
| 聚合构建 | `lake build MathlibEnv.V5`（入口 `MathlibEnv/V5.lean`，16 个 import） |
| 验收 | `python <build-workspace>/plan_v5\verify_lean_v5.py --all` |
| 有限复算 | `python <build-workspace>/plan_v5\verify_v5.py` |
| 撞名检查 | `python <build-workspace>/plan_v5\detect_collisions_v5.py` |
| 最终日志 | `plan_v5/reports/VERIFY_V5_ALL_FINAL.log` |

**注意**：并行代理阶段曾有 `Core.olean` 重建窗口；集成时先 `lake build MathlibEnv.V5` 再跑验收（已如此做）。

---

## 2. 模块清单（全部 PASS）

| 模块 | 行数 | public 定理/引理 | 内容 | 状态 |
|---|---:|---:|---|---|
| `V5/Core` | 190 | 6 | `Vec`、`suppCard`、`Fm` 与 `fm_suppCard = 3^m(2^m−1)`、`Latin/delta/commCount/HasRankAtMost/Wset/InSecondClosure`、`Blocks/numBlocks/blockSize/ForwardTerms/sum_blockSize` | ✅ |
| `V5/Protocol` | 192 | 11 | Ω4.3-N：`Protocol`（任意有限无环时序）、`val` 良基递归、`val_fwd/val_bck`、`eval/Realizes/forward/back/cost/lastBatch/OneRound`、`bck_dep_lt_chain`、`btime_lt_iff` | ✅ |
| `V5/Eliminate` | 416 | 27 | Ω4.3-L：`feedback_support_le`（任意轮）、`fm_any_lower`（整数形式）；逆序消元 `V i s` 不变量 | ✅ |
| `V5/Blocks` | 737 | 49 | Ω4.3-U：`fm_one_upper`（任意分块 `I J`，三批构造 + 逐点求值 + 精确位数 + `lastBatch=2`） | ✅ |
| `V5/IntervalBlocks` | 208 | 17 | 连续区间分块 `intervalBlocks`（`blockSize ≤ s`、`numBlocks = ⌈m/s⌉`、覆盖、`m ≤ numBlocks·s`） | ✅ |
| `V5/LogBounds` | 1252 | 4 | Ω4.3-S 实数分析：L1 `lower_from_binomial`、L2 `upper_block_count`、L3 `budget_ok`、L4 `ratio_tendsto_one` | ✅ |
| `V5/Sandwich` | 590 | 21 | Ω4.3-S：`bcStar/bcOne`（`sInf` 定义）、可行性与增长率、`bcStar_lower`、`bcOne_upper`、`sandwich`、`bcRatio_tendsto_one` | ✅ |
| `V5/Adversary` | 625 | 49 | Ω4.3-X：`b+1` 不可改 `b` 的见证（`zigzagP`）、复用不重复收费、常零/空积、`b=0` 一般界、`1+∏D` 反例 | ✅ |
| `V5/Latin` | 361 | 27 | A1：三个二元投影双射、`Wset_card = N²`、`latin_closure_full`（全体）、`Wset2_card = N³`、体积差 log₂N；B1：`delta_self/symm/trans`、`relabel`、`delta_relabel`、`commCount_relabel` | ✅ |
| `V5/Groups` | 291 | 18 | C1 群表桥：`Latin.ofGroup`、`delta_ofGroup_apply`、`commCount_ofGroup = N²·#commuting`、`commCount_ofGroup_conjClasses = N³·#Conj`、`perm3_commCount = 648` | ✅ |
| `V5/Examples` | 422 | 38 | A3/D1 有限对照：`z6=1296`、`s3=648`、`e8=4096`、`d8_commutingPairs=40`、`d8=2560`、坏点 `5/7`、非结合群同位表、`a4c3=d18c2=559872`、条件秩分离 | ✅ |
| `V5/Rank` | 673 | 41 | B2 组合核心：`comm_iff_abelian_isotope`、`commCount_eq_total_iff`、`no_rank_below_N`；B3：`nonnegRank_eq_sq`；C2a：`count_lower_bound` | ✅（B2 的秩方向见 §4） |
| `V5/MultiCommutator` | 434 | 27 | D2：`commProd`、`pg`、`pg_zero`、`pg_relabel`、阿贝尔情形 `pg=1`、`pgCount_one = commCount`、Mednykh **条件版**、D3 权重唯一接口 | ✅ |
| `V5/DegreeBounds` | 203 | 5 | C3：`degree_list_bounds`；D3：Vandermonde 可逆 + 权重存在唯一（`inv_sq` 节点） | ✅ |
| `V5/LocalLoss` | 623 | 22 | A2：`latin_loss_one_lower/upper`（`L₁*=log₂N`）、`latin_loss_two_windows`（P/Q 同损失）、`latin_loss_two_zero`（整符号窗口下确界 0）、`condEntropy` 零 | ✅ |
| `V5/Prices` | 475 | 29 | G1：`wire_pseudometric/wire_triangle/wire_log_rate`（对 `TensorPrice` 公理的推论）；G2：`equilateral_prices`（3、8/3、2、9/4）、`cut_mixture_cap`（≤2，不能三条 3/4） | ✅ |

---

## 3. 逐题报告（题书 14 号 + 15 号的 9.2 口径）

图例：**已证**=Lean 机检完整定理；**条件**=外部定理作为显式假设；**有限计算**=脚本复算；
**PARTIAL**=部分形式化，未证部分如实列出；**未做**=未形式化。

### 3.1 主线（14 号）

| 题号 | 要证什么 | Lean 声明（模块） | 结果 |
|---|---|---|---|
| A1 | 拉丁表全部二元投影双射、`|W_f|=N²`、二阶闭包=全空间、体积差 `log₂N` bit | `Latin.Wset_fst_snd_bijective`、`Wset_fst_thd_bijective`、`Wset_snd_thd_bijective`、`Wset_card`、`latin_closure_full`、`Wset2_card`、`volume_logb`（V5/Latin） | 已证 |
| A1（熵向量） | 七个非空子集熵 `3·log₂N / 3·2log₂N / 2log₂N`、任意两项定第三项 | 由 A1 的均匀二元表 + `Latin` 双射直接读出的计数值；**熵的实数形式未单列**（docstring 说明） | PARTIAL（熵向量未形式化） |
| A2 | 每个有限参数 `P`/`Q` 损失相等、`L₁*=log₂N`、整符号窗口下确界 0 | `latin_loss_one_lower/upper/latin_loss_one`、`latin_loss_two_windows`、`latin_loss_two_zero`、`latin_loss_two_inf_zero`、`latin_condEntropy_zero`（V5/LocalLoss） | 已证 |
| A3 | 六元/八元对照（4096/2560）、坏点 5/7、非结合但群同位、非负秩 N²、精确复秩 8/11 | `Examples.*`（V5/Examples，四表计数 + 坏点 + 同位检验）、`nonnegRank_eq_sq`（V5/Rank，一般拉丁表） | 已证（计数/坏点/同位/非负秩）；**精确复秩 8/11 = PARTIAL**（需 C2a 外部桥 + 构造） |
| B1 | `Δ` 三恒等式、`p(f)` 重命名不变、不能从二元表恢复 `p` | `delta_self/symm/trans`、`delta_relabel`、`commCount_relabel`（V5/Latin） | 已证 |
| B2 | `p=1 ⟺ 阿贝尔群同位 ⟺ R=N` | `comm_iff_abelian_isotope`、`commCount_eq_total_iff`、`no_rank_below_N`（V5/Rank） | 已证：`p=1 ⟺ 阿贝尔同位` 与 `R ≥ N`；**`R=N ⟹ p=1` 与 `p=1 ⟹ R=N` = PARTIAL**（见 §4） |
| B3 | `R_+(T_f)=N²` | `NonnegRank`、`nonnegRank_eq_sq`（V5/Rank） | 已证 |
| C1 | 群表 `p = #Conj(G)/N` | `commCount_ofGroup`（`N²·#commuting`）、`commutingPairs_card_conjClasses`、`commCount_ofGroup_conjClasses`（V5/Groups） | 已证（一般有限群） |
| C2a | `R(T_G) ≥ N(2−p)`，`C=kN³`，`N³R+C ≥ 2N⁴` 等价 | `count_lower_bound`（V5/Rank）、`c2a_rank_lower`（V5/Examples） | 条件：Alder–Strassen 下界作**显式假设** `h`，未机检外部定理 |
| C2b | `R̃(T_G)=Σd_i^ω`、ω=9/4 数值 | — | 未做（外部文献 + 9/4 输入，题书已标外部） |
| C3 | `N(N/k)^{1/8} ≤ Σd^{9/4} ≤ N^{9/8}` | `degree_list_bounds`（V5/DegreeBounds） | 已证（纯实数，量词未弱化） |
| D1 | 两 36 元系统 `p=1/3` 相同、精确秩 60 vs ≥61 | `a4c3_commCount`、`d18c2_commCount`、`d1_same_p`、`d1_p_third`、`d1_rank_separation`（V5/Examples） | 已证：同 `p=1/3`、同 `C=559872`；**60 vs ≥61 条件**（Pospelov 作显式假设 `hpospelov`） |
| D2 | `p_g` 定义、重命名不变、阿贝尔平凡、`p_1` 与交换率的关系、Mednykh 公式 | `commProd`、`pg`、`pg_zero`、`pg_relabel`、`pg_ofGroup_abelian`、`pgCount_one`/`pg_one_eq`、`pg_of_mednykh`（V5/MultiCommutator） | 已证（定义与不变性）；**Mednykh 公式本身 = 条件**（显式假设 `MednykhHolds`） |
| D3 | 由 `p_0…p_{D−1}` 恢复维数重数 | `vandermonde_det_ne_zero`、`exists_weights_reconstruction`、`exists_weights_reconstruction_inv_sq`（V5/DegreeBounds）、`pg_moment_weights_unique`（V5/MultiCommutator） | 已证（线代内核 + 权重唯一）；**"重数 = Nw(d)/d²" 与渐近秩 = PARTIAL**（需 C2 块接口） |
| E1/E2 | 非群拉丁表渐近秩的攻防 | — | 未做（研究级；题书要求"可重放候选/证书"，未产出结论） |
| G1 | 线伪度量/三角/对数价（对价格公理的推论） | `wire_pseudometric`、`wire_triangle`、`qPrice_mono`、`wire_log_rate`、`wire_log_rate_sandwich`（V5/Prices） | 已证（公理化模型；**不声称谱点存在/唯一/欧氏**） |
| G2 | 等边 3、三脚架 8/3、比值 2 与 9/4、切割混合 ≤2、不能三条 3/4 | `equilateral_prices`、`shared_price_ratio`、`tripod_shared_price`、`cut_mixture_cap`、`cut_mixture_no_three_three_quarters`（V5/Prices） | 已证（实数恒等式 + 切割计数）；矩阵乘法张量 `(Σd)log n ≤ D log r` 未形式化（PARTIAL，见 §4） |
| G3 | 研究问：还需哪种探针 | — | 未做（研究问题） |

### 3.2 Track Ω4.3（15 号）

| 题号 | 要证什么 | Lean 声明（模块） | 结果 |
|---|---|---|---|
| Ω4.3-N | 固定时序、局部归纳、同侧展平、复用不重复收费、`OneRound` | `Protocol`（任意有限无环时序）、`val_fwd/val_bck`（正规形）、`cost`（= 消息条数，扇出不额外收费）、`OneRound`、`oneRound_subset_any`（结论只是 `True`，占位记录） | 已证：固定时序、复用不重复收费、`OneRound`；**局部归纳/同侧展平 = PARTIAL**：`Protocol` 直接以正规形为定义，题书 §8.1 要求单列的 `normal_form` 未机检（2026-12-13 Kiro 勘误） |
| Ω4.3-L | 任意轮 `|supp ANF f| ≤ Σ_{j≤b+1} C(n+p,j)` | `feedback_support_le`（V5/Eliminate）：`suppCard (P.eval) ≤ ∑ j ∈ range (P.back+2), (n + P.forward).choose j` | 已证（**`∀ P : Protocol n`**，任意轮） |
| Ω4.3-L 实例 | `F_m` 整数下界 | `fm_any_lower`：`3^m(2^m−1) ≤ ∑_{j≤back P+1} C(4m+Q, j)` | 已证 |
| Ω4.3-U | 三批精确构造：`∃ P, OneRound ∧ Realizes ∧ back = k₁+k₂ ∧ forward = ForwardTerms+2 ∧ lastBatch=2` | `fm_one_upper`（V5/Blocks） | 已证（任意 `Blocks m`，**位数精确**，含单元素块/尾块） |
| Ω4.3-U 数值锚点 | `m=1000, Q=10⁶` 时 `187 ≤ b₂^(*) ≤ b₂^(1) ≤ 215` | Python `verify_v5.py`（`large_case`） | 有限计算（题书口径即脚本）；**Lean 未做**（大整数二项和，明确不声称） |
| Ω4.3-S L1 | 二项约束 ⇒ `k ≥ hm/(D+K)−1` | `lower_from_binomial`（V5/LogBounds） | 已证（实数，量词 `∃K C m0, ∀ m k N`） |
| Ω4.3-S L2 | 块宽计数 `k₁+k₂ ≤ hm/D + Cm/L²` | `upper_block_count`（V5/LogBounds） | 已证 |
| Ω4.3-S L3 | 预算 `(k₁+k₂)(W+1)+2 ≤ m^c` | `budget_ok`（V5/LogBounds） | 已证 |
| Ω4.3-S L4 | 两序列夹逼 ⇒ 比值 → 1 | `ratio_tendsto_one`（V5/LogBounds） | 已证（`Filter.Tendsto`） |
| Ω4.3-S 主定理 | `b_c^(*), b_c^(1)` 同被 `hm/D ± Cm/L²` 夹住 | `sandwich`（V5/Sandwich） | 已证（`sInf` 定义 + 可行性 + 上下界 + 吸收常数损失） |
| Ω4.3-S 比值 | `lim b_c^(1)/b_c^(*) = 1` | `bcRatio_tendsto_one`（V5/Sandwich） | 已证 |
| Ω4.3-X | 模型内反例/边界审计 | `zigzagP`（`p=2,b=2`、`eval = x₁x₂x₃`、`suppCard=1`）、`bad_bound_witness`、`reuseP`（复用只计一次）、`val_fwd_eq_zero/eq_one`、`one_add_prod_counterexample`、`b0_suppCard_le`（`b=0` 一般界）（V5/Adversary） | 已证（具体见证 + `b=0` 一般定理）；**完整有限枚举未做**（`suppCard` 含 `Classical.choose` 不可 `decide`，抽样范围写进 docstring） |

---

## 4. PARTIAL / 未证清单（**V6 不得假装已有**）

1. **B2 的精确秩两方向**（V5/Rank）：`rankN_implies_comm`（`HasRankAtMost N ⇒ commCount = N⁴`）与
   `comm_implies_rankN`（反向）未形式化 —— Mathlib v4.36 无"交换有限阶置换矩阵可同时对角化"接口，
   本工程也没有自建特征理论桥。已证的是**组合等价** `commCount = N⁴ ⟺ 阿贝尔群同位`（双向），
   以及 `R ≥ N`（`no_rank_below_N`）。**不能**声称 `p=1 ⟺ R=N` 全部机检。
   **2026-12-13 Kiro 增补**：`rankN_implies_comm`（`R ≤ N ⇒ p = 1`）已在 `MathlibEnv/Kiro/RankComm.lean` 机检
   （V5 之外的新模块，未改本模块）；仍缺 `comm_implies_rankN`。说明见 `docs/kiro_play/README.md`。
2. **外部桥**（全部作为显式假设，未本地证明）：Alder–Strassen 下界（C2a）、Pospelov 定理 7（D1 的 61）、
   Schönhage 渐近和不等式 + ω=9/4（C2b）、Mednykh 公式（D2）、谱点存在性/欧氏价格定理（G1/G2）。
3. **A3 的精确复张量秩 8（E）与 11（D₈）**：未形式化（依赖第 2 条的外部桥 + 构造）。
4. **C2a 的"上界 = 构造 7 乘法"**：未形式化（需真实双线性分解或已证同构，题书要求不得只算 `2+7`）。
5. **D3 的"重数 = Nw(d)/d²"与由 `p_g` 序列得渐近秩**：只形式化到"Vandermonde 可逆 + 权重唯一"与
   `pg_moment_weights_unique`（权重唯一），**未接复群代数块接口**。
6. **G2 的矩阵乘法张量不等式** `(d₁₂+d₂₃+d₃₁)log₂n ≤ D log₂r`：未形式化（缺张量秩/分解模型）。
7. **A2 的 `sInf` 形式**：按派工允许拆成"下界 + 达到"两条（`latin_loss_one` 的合取式），**不是** `sInf`。
   文档中"等价于 `L₁* = log₂N`"的说明在 docstring 里，未用 `sInf` 定义 `L₁*`。
8. **A1 的熵向量**（七个非空子集熵、联合分布不同）：未形式化（只有集合/双射/体积差）。
9. **E1/E2/G3**：未形式化，未产出可重放候选/证书；无任何"已推翻/已证明"的断言。
10. **15 号 §5 的 Lean 数值锚点**（187/215、`p=977137`、`b=215`）：仅 Python 复算，Lean 未做。

---

## 5. 口径纠正与实现说明（引用时按此）

1. **`Blocks.ForwardTerms` 的括号**：初版写成 `(∑ i, 3^{…}) + (∑ j, 2^{…} - 1)`，Lean 优先级把 `-1`
   放在求和**外**（= `A + (Σ_J 2^{|J|}) − 1`），与题书 §3 的 `Σ_I 3^{|I|} + Σ_J(2^{|J|}−1)` 不符。
   已修正为 `(∑ i, 3 ^ (I.blk i).card) + ∑ j, (2 ^ (J.blk j).card - 1)`，`Blocks.lean` 重新对齐题书
   （删除了旧版为凑数加的 `J.k−1` 条填充消息）；`bxForwardTerms_unfold` 以 `rfl` 固定该事实。
2. **E3 坏点的正确读法**（题书 B1 原意）：`Δ_{a,b}` 与 `Δ_{b,a}` 互为逆、永远交换，故不能用
   "`Δ_{a,b}` 与 `Δ_{b,a}` 把 0 送到不同点"表述；正确见证是 **`Δ_{1,0}` 与 `Δ_{4,0}` 的复合顺序**
   分别把 0 送到 5 与 7（`d8_bad_point`、`d8_delta_noncommute`）。这是派工指令的更正，题书文字本身无误。
3. **C3 的凸性方向**：`t ↦ t^{9/8}` 是**凸**函数（题书行文写"凹"是笔误），两端都用等权 Jensen/凸性，
   `degree_list_bounds` 按正确方向实现。
4. **`One ⊆ Any`**：`Protocol` 类本身就是"任意有限无环时序"语义，`OneRound` 是其上的形状谓词，
   所以包含关系是定义直接（`oneRound_subset_any`）；下界 `∀ P : Protocol` 的量词没有被削弱。
5. **空可行集陷阱**：`bcStar`/`bcOne` 用 `sInf`（空集 = 0），因此 `bcStar ≤ bcOne` 只在
   `feasibleOne` 非空时陈述（`bcStar_le_bcOne_of_nonempty`）；主定理只在充分大 `m` 处使用（由
   `fm_one_upper` + 单元素分块给出可行性）。没有把空集下确界当作零成本协议。
6. **`Multiplicative` 包装**：`ZMod 6`、`ZMod 2` 的加法群用 `Multiplicative`/`Fin 3 → ZMod 2` 的加法，
   `commCount` 不变；题书表格里的"裸 ZMod 6"在 Lean 类型上不可直接作群。
7. **`DihedralGroup 4` 的编码**：Mathlib 的乘法约定与题书 `(i,s)` 公式不同，`exD8Equiv` 把第二分量取反，
   才使坏点码恰为 5/7（`Examples` docstring 有说明）。
8. **`Protocol.val` 与 `suppCard` 不可 `decide`**：前者是良基递归 + noncomputable，后者含 `Classical.choose`；
   Adversary 的"8 输入全表"因此是先证逐点等式再 `decide` 具体真值表。
9. **计数口径（2026-12-13 Kiro 勘误）**：391 条里有几条**不含秩/张量内容**，引用时不要当成结论：
   `oneRound_subset_any`（结论是 `True`）；`count_lower_bound`、`c2a_rank_lower`、`c2a_rank_lower_count`、
   `d1_rank_separation`（纯自然数算术，`R`/`RG`/`RH` 是自由变量，与任何张量无关）；
   `wire_pseudometric` 等 G1 定理（`TensorPrice` 是假设结构，本工程没有构造实例）。

---

## 6. V4 资产复用（未重证）

* `MathlibEnv.V4.Omega.Composition`：`evalANF`、`anfSupport`、`o3_anf_unique`、`evalANF_symmDiff`；
* `MathlibEnv.V4.Omega.FlatteningCost`：`fcZ`、`fcANF`、`o4_anf_expansion`、`o4_anf_support_card`
  → V5 `Core.fm_anf_support_eq`/`fm_suppCard` 经坐标等价搬运（`evalANF_image_map_equiv`）；
* `MathlibEnv.V4.Omega.Feedback`：`prod_union_of_idem`、`card_monomials_le'`（二项和计数）；
* V4 `Core`：`zmod2_eq_zero_or_one` 等 ZMod 2 工具。
* V5 的 `hasRankAtMost`/`commCount`/`Latin` 等按题书接口**重新定义**（V4 无同名声明），不是替身。

---

## 7. 验收步骤（按此复现）

```powershell
# 1) 有限复算（题书数据一致性）
cd <build-workspace> && python plan_v5\verify_v5.py

# 2) 聚合构建（入口 = 16 个 import）
cd lean && lake build MathlibEnv.V5

# 3) 撞名检查
cd <build-workspace> && python plan_v5\detect_collisions_v5.py    # 期望 duplicates=0

# 4) 逐模块编译 + 逐定理公理审计
cd <build-workspace> && python plan_v5\verify_lean_v5.py --all    # 期望 16/16 PASS，退出码 0
```

**最近一次结果**（2026-12-13）：`verify_v5.py` 全绿（22s，输出与题书 §5 一致）；
`lake build MathlibEnv.V5` 成功（18,297 jobs）；`detect_collisions_v5.py`：16/526/duplicates=0；
`verify_lean_v5.py --all`：**16/16 模块 PASS、退出码 0、0 禁用词**，日志 `plan_v5/reports/VERIFY_V5_ALL_FINAL.log`。

> 用户偏好执行情况：差异优先（先锁对象/读数/规则/预算）；反例是交付物（Adversary 的 `zigzagP` 坏界见证、
> D₈ 坏点、`1+∏D` 反例）；未弱化量词（下界 `∀ P`、上界 `∃ P, OneRound`、C3/A2 的量词均保留）；
> 没有用通过数量代替结论（本文件逐题报告 PARTIAL 与未做项）。
