# 域C · 表示层｜替代、恢复与共同编码

[体系总图](README.md) · [Lean 证据索引](Lean证据索引.md) · [跨层推导](跨层推导_校验记忆与学习.md)

**问题域**：一份记录能替原对象回答什么？还差多少辅助材料？若限制读法或要求多人共用一份记录，原判据哪里失效？  

## 输入/前置

取 [域A · 确定读数](A_认识层_区分从何而来.md) 界定的比较范围 $X$ 和记录 $q$，另给需要保留的关系 $\mathcal T$。若 $X$ 中的元素是整套规则，先确定比较的是规则、允许名单还是带权分布。

## 域C.1 记录的等价类够不够细

令 $\Delta(f)=\{(x,x'): f(x)\ne f(x')\}$。若目标取值域非空，[`q4_factor_iff`](../evidence/V6验收报告/runs/recover/RESULT.md) 给出单个判断的精确判据。对一族判断逐个应用：

$$
\forall t\in\mathcal T\;\exists g_t,\ t=g_t\circ q
\quad\Longleftrightarrow\quad
\bigcup_{t\in\mathcal T}\Delta(t)\subseteq\Delta(q).
$$

这是把[总纲第三章](https://github.com/vihithr/difference-first-tutorial/blob/main/03_%E5%AF%BC%E8%AE%BA%E4%B8%8E%E6%80%BB%E7%BA%B2/08_%E5%B7%AE%E5%BC%82%E4%BC%98%E5%85%88%E7%90%86%E8%AE%BA%E6%80%BB%E7%BA%B2_%E4%BB%8E%E5%8C%BA%E5%88%86%E5%88%B0%E6%95%B4%E4%BD%93%E5%86%8D%E5%88%B0%E5%8C%BA%E5%88%86.md)写成可检查的关系。右边不成立，找同码异答的一对情形就能否定所有后处理；右边成立，在每个码的原像上任选一个代表就能定义回答。没有要求 $g_t$ 快、连续、线性或容易学。若 $q$ 线性，[`q4_kernel_criterion`](../evidence/V6验收报告/runs/recover/RESULT.md) 把右边变成沿 $\ker q$ 每个方向平移都不改变 $t$；$t$ 本身不必线性。

**给矩阵降维一个实际边界。** 三位输入压成 $x+y+z$，奇偶可从和读出，哪一位亮却不能。改成 $x+2y+4z$，仍只有一个标量，却能恢复八种输入。[`q4_mask_classification`](../evidence/V6验收报告/runs/recover/RESULT.md) 与 [`q4_weighted_recovers_all`](../evidence/V6验收报告/runs/recover/RESULT.md) 说明，输入若只是立方体的八个顶点，不能用整个实空间的核直接宣布它们必碰撞。代价移到了可分辨等级；有噪声时还要问间隔。

## 域C.2 如果不够，究竟要补什么

对非空有限情形集，记 $T(x)=(t(x))_{t\in\mathcal T}$，只计实际出现的答案向量。令 $m_z=\#\{T(x):q(x)=z\}$。若发送者看见 $x$，收方已知 $q(x)$，允许按码本地解码，固定长度的最少辅助位为

$$b_{\min}=\left\lceil\log_2\max_z m_z\right\rceil.$$

**机检与推导** · [`q5_min_side_bits`](../evidence/V6验收报告/runs/recover/RESULT.md) 和 [`q5_min_side_bits_ceil`](../evidence/V6验收报告/runs/recover/RESULT.md) 给单目标的充要条件；把有限答案向量看作一个目标即得上式。最拥挤的原像给下界，各原像内分别编号给上界。若发送者也只见 $q$，这些编号通常根本算不出；[`q6_query_no_gain_of_derived`](../evidence/V6验收报告/runs/recover/RESULT.md) 说明旧码的确定函数不能修补这种碰撞。

**例：沿路径只记相邻位异或。** 每个连通分量选定起点就能推完，整体翻转该分量不改任何边。[`q5_path_xor_components`](../evidence/V6验收报告/runs/recover/RESULT.md) 和 [`q5_anchor_unique`](../evidence/V6验收报告/runs/recover/RESULT.md) 在等长路径分量模型中给出 $c$ 个分量有 $2^c$ 组解、每分量一锚即可恢复。若只问掩码奇偶，[`q5_parity_task_iff`](../evidence/V6验收报告/runs/recover/RESULT.md) 将零补充条件缩成每个分量内选中的位数为偶数。若某个分量内选中奇数个位且只问这一条二值答案，最少补一位，不必补齐 $c$ 个锚。

## 域C.3 读得出与共同读得出

若只知道哪些对必须分开，[`exists_separating_iff_coloring`](../evidence/07_Lean形式化成果审阅与跨学科数学结构分析.md) 把 $b$ 个二元坐标的可行性化成差异图能否用 $2^b$ 色合法着色。若还要求指定距离，单靠色数就不够：[`no_unit_triangle_in_hypercube`](../evidence/07_Lean形式化成果审阅与跨学科数学结构分析.md) 排除了三对都相距一位。若要 $N>d\ge1$ 个单位向量在 $d$ 维空间里尽量互不相关，[`v2_2_exists_pair_lower_bound`](../evidence/V3验收报告/review/REVIEW_Track2.md) 保证至少一对的内积平方不小于 $(N-d)/(d(N-1))$。这是欧氏几何限制，不自动给出布尔读头容量。

限制读法为 $\mathcal F$ 后，目标还得落在 $\{g\circ q:g\in\mathcal F\}$ 里。若能设计编码，分清两个量词：

$$
\forall t\ \exists q_t,g_t\quad\text{和}\quad
\exists q\ \forall t\ \exists g_t .
$$

在正方形四个顶点上，$A,B,A\oplus B$ 对应三种把四点均分的切法。单独给每项重排顶点，都能用直线读出；共用同一双射，必有一项占据对角。这个小例子不需要谱理论。

**问题分成两支，不能把答案互换。**

| 先给什么 | 要判断什么 | 可用结果 |
|---|---|---|
| 给一组奇偶任务，编码须为立方体双射 | 最多让多少个非空奇偶任务成为严格阈值可读 | [`a1_affine_count`](../evidence/V4_V5验收报告/V4/FINAL_RESULTS_ADDENDUM.md)：可逆二元仿射改码恰为 $n$。[`a1_swap3_exact_four`](../evidence/V4_V5验收报告/V4/PLAIN_HUMAN_SUMMARY_V4.md)：三位交换全灭与全亮可读四项。[`a1_block_lower`](../evidence/V4_V5验收报告/V4/PLAIN_HUMAN_SUMMARY_V4.md) 给一般下界 $n+\lfloor n/3\rfloor$，不是最优值 |
| 给同一组样本上的多行正负读数 | 能否在一份共同双射下解释成允许翻号的 Walsh 读数 | [`b1_common_source_iff`](../evidence/V4_V5验收报告/V4/FINAL_RESULTS_ADDENDUM.md)：按报告的 SignedSource 模型，$m\ge2$ 时每个非空行子集的乘积和必须为零或绝对值达 $2^n$，且此条件充分。单行按 [`b1_iff_at_m_one`](../evidence/V4_V5验收报告/V4/PLAIN_HUMAN_SUMMARY_V4.md) 的非平凡读数约定另判 |

第二支的原因值得保留：所有乘积矩决定联合符号表的分布；全平衡时逐格人数一致，可逐格拼双射；出现满幅乘积时有一行由其他行及符号决定，可剥离。只查两两正交不够，[`b2_seven_orthogonal_not_joint`](../evidence/V4_V5验收报告/V4/PLAIN_HUMAN_SUMMARY_V4.md) 的五维七行见证在四行乘积上露出问题。它排除了**这组**行的共同来源，并未排除所有七任务方案。

第一支也有量词陷阱。[`a2_parseval_general`](../evidence/V4_V5验收报告/V4/PLAIN_HUMAN_SUMMARY_V4.md) 控制所有任务一阶谱权重之和，[`a2_per_task_weights_not_preserved`](../evidence/V4_V5验收报告/V4/FINAL_RESULTS_ADDENDUM.md) 否定逐任务不变。[`a4_not_imply_sqrt`](../evidence/V6验收报告/runs/capacity/RESULT.md) 的七维九任务见证反驳的是对任一可行任务数强加下界，不是“全部奇偶都可读”时的特征维数下界。

## 域C.4 同一个阶数究竟在限制谁

V4-C1 的四灯构造让四个问题首次成功的阶数分别为：

| 察觉某种相关 | 严格判对标签 | 由窗口名单重构正类 | 精确表示指定概率的对数几率 |
|---|---|---|---|
| 1 · [`c1_signal_one`](../evidence/V4_V5验收报告/V4/PLAIN_HUMAN_SUMMARY_V4.md) | 2 · [`c1_class_degree_two`](../evidence/V4_V5验收报告/V4/PLAIN_HUMAN_SUMMARY_V4.md) | 3 · [`c1_rec_three`](../evidence/V4_V5验收报告/V4/PLAIN_HUMAN_SUMMARY_V4.md) | 4 · [`c1_prob_four`](../evidence/V4_V5验收报告/V4/PLAIN_HUMAN_SUMMARY_V4.md) |

二阶分数能把许多小窗口的贡献加在一起；逐窗重构若要排除某个负例，必须找到至少一个足以排除它的窗口。判对只看符号，报准概率还看数值。四个数字来自特定构造，并非对任意问题的全序定理。

## 下游交接与横向对照

**与 [域B.3](B_构成层_从局部关系到整体.md) 和 [域D.2](D2_操作层_持续更新与记忆.md) 的联系**：在一个例子中，$T$ 可以是一组完整校验；在另一个例子中，$T$ 可以是未来所有回答。两次代入的共同点及后者为何还要验证可更新性，见[两条跨层推导](跨层推导_校验记忆与学习.md)。

下游分三路：[域D.1](D1_操作层_复合与实现成本.md) 给实现编码和通信计费；[域D.3](D3_操作层_传播学习与写入.md) 问训练能否从当前编码走到可用编码；[域E.2](E_量化层_证据读出与评价.md) 比较换编码前后的最优受限损失。
