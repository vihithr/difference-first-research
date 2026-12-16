# 域B · 构成层｜从局部关系到整体

[体系总图](README.md) · [Lean 证据索引](Lean证据索引.md) · [跨层推导](跨层推导_校验记忆与学习.md)

**问题域**：给每组位置一份允许名单或一张概率表，能否同时成立？有多少整体符合？若只能构造一个最大候选，它保留了什么？  

## 输入/前置

[域A · 观测条件](A_认识层_区分从何而来.md) 说明同一行、同一列、同一次观测意味着什么。本页先固定位置、窗口与可表达的约束。若交来的是概率表，还要先声明它们在哪些变量上定义，重叠部分如何对应。

## 域B.1 生成关系和排除实例是两种操作

先有三处可重认的位置，再学会问亮灯数是奇还是偶，最后得知装置只许偶数盏亮。第二步增加一条表达关系，第三步把八幅画面筛成四幅。若把第二步当成第三步，形式化一开始就会多排除一半实例。

固定能说出的约束语言 $\mathcal C$ 和满足关系 $x\models c$。对一组配置 $A$、一组约束 $C$，分别取它们的共同真命题和共同解：

$$
\operatorname{Th}(A)=\{c:\forall x\in A,\ x\models c\},\quad
\operatorname{Sol}(C)=\{x:\forall c\in C,\ x\models c\}.
$$

**机检** · [`galois_connection`](../evidence/07_Lean形式化成果审阅与跨学科数学结构分析.md) 给出 $A\subseteq\operatorname{Sol}(C)\iff C\subseteq\operatorname{Th}(A)$。[`sol_antitone`](../evidence/07_Lean形式化成果审阅与跨学科数学结构分析.md) 与 [`closure_idempotent`](../evidence/07_Lean形式化成果审阅与跨学科数学结构分析.md) 分别支撑加条件使解集不增、同一语义闭包重复施用不再变化。

**推导** · 把可说的约束限定为“窗口 $J$ 上的元组属于某份名单”。对真实配置集 $W$，在一个窗口上所有真名单的交恰是 $\pi_JW$。因此在此语言中，

$$
\operatorname{Sol}(\operatorname{Th}(W))=
\widehat W_{\mathcal J}
=\bigcap_{J\in\mathcal J}\pi_J^{-1}(\pi_JW).
$$

这给两批旧成果建立了具体联系：一般语义闭包在窗口语言中变成局部重构。[`LocMooreClosureProperties`](../evidence/09_跨学科Lean4形式化终审验收与补丁进度报告.md) 直接核验了逐窗算子的闭包性质。若窗口只是样本中见过的记录，不能把样本外元组当作禁例。

## 域B.2 已知全部局部，为什么有时太多解，有时一个解都没有

### 起点一：确有整体，只是不知道是哪一个

$\widehat W_{\mathcal J}$ 的定义是每个 $J$ 各有一个见证 $w_J$。可用的见证不必相同。把量词换成“存在一个 $w$ 同时见证所有窗口”，窗口覆盖坐标时就直接得到 $W$，等于替观察者补回了丢失的行号。引用 V2 的 **LocReconSet**，须以 [V2 补丁 2 与 V2-T5.4](../evidence/09_跨学科Lean4形式化终审验收与补丁进度报告.md) 的定义为准。

任一与 $W$ 有同样窗口名单的整体都包含在 $\widehat W_{\mathcal J}$ 中，而重构本身又有原名单。因此它是**按包含最大的相容整体**。不要由“$W$ 等于自己的重构”推断“观察签名唯一确定 $W$”：取全空间作 $W$，它当然重构不变，但偶校验子集仍能给出同样的全部真子集投影。若先验把候选限制在闭集中，同签名才会给出同一个闭集。

**机检** · [`parity_gap_all_proper_subsets`](../evidence/07_Lean形式化成果审阅与跨学科数学结构分析.md) 给出任意位数的奇偶投影盲区；[`v4_2_marginals_identical`](../evidence/V3验收报告/review/REVIEW_Track4.md) 与 [`v4_2_support_disjoint`](../evidence/V3验收报告/review/REVIEW_Track4.md) 把它加强成三位概率例：偶、奇两种均匀分布的两两边缘都一样，整体支撑却不交。

### 起点二：只有若干局部表，连整体存在都要问

给三个公平二值变量的每一对都指定相等两格各 $1/20$、不等两格各 $9/20$。重叠的一维边缘完全相容；可是三个二值最多有两对不同，三对不同的概率之和应当至多为 2，表中却是 $2.7$。[`v4_1_triangle_frustration`](../evidence/V3验收报告/review/REVIEW_Track4.md) 与 [`v4_1_no_global_extension`](../evidence/V3验收报告/review/REVIEW_Track4.md) 给出这类无全局延拓的障碍。这里不能从某个已知存在的 $W$ 开始。

再把“允许”换成“按何权重出现”。重叠块 $(U,V_1)$、$(U,V_2)$ 的集合闭包要求同一个 $U$ 下可以任意拼接；[`overlapBlock_eq_iff`](../evidence/07_Lean形式化成果审阅与跨学科数学结构分析.md) 给出闭合判据。[`supp_rect_of_condMI_zero`](../evidence/09_跨学科Lean4形式化终审验收与补丁进度报告.md) 只允许从条件独立推到支撑矩形，[`supp_rect_not_implies_condMI_zero`](../evidence/09_跨学科Lean4形式化终审验收与补丁进度报告.md) 否定逆向。四格都为正，权重仍能偏向对角。

**结论强度**：构造出最大候选、证明局部表可联合实现、证明实际规则唯一、确定每种实例的权重，是四个结论。

## 域B.3 什么时候能把缺失关系算出来

现在增加二元线性结构。$W\le\mathbb F_2^n$ 是配置空间，窗口包含全部大小至多 $r$ 的位置组。令

$$
H_r=\operatorname{span}\{a\in W^\perp:\operatorname{wt}(a)\le r\}.
$$

1. 窗口 $J$ 的名单是线性子空间，其所有校验方程补零后，正是 $W^\perp$ 中支撑在 $J$ 内的向量。对应 [`t23_local_extension`](../evidence/09_跨学科Lean4形式化终审验收与补丁进度报告.md)。
2. 全部窗口同时成立，等价于满足 $H_r$ 中所有校验，即 $\widehat W_r=H_r^\perp$。对应 [`t23_approx_local`](../evidence/09_跨学科Lean4形式化终审验收与补丁进度报告.md) 与 [`t23_approx_eq_self_iff`](../evidence/09_跨学科Lean4形式化终审验收与补丁进度报告.md)。恢复恰在 $H_r=W^\perp$ 时完成。
3. 设 $d=\dim W^\perp,d_r=\dim H_r$。[`d2_rank_gap`](../evidence/V4_V5验收报告/V4/FINAL_RESULTS_ADDENDUM.md) 把体积比化为 $\log_2(\#\widehat W_r/\#W)=d-d_r$。[`p2_natural_pairing`](../evidence/V6验收报告/runs/dual/RESULT.md) 进一步给出 $\widehat W_r/W$ 与 $(W^\perp/H_r)^*$ 的自然配对。一个看似合法的额外配置，可以用一条遗漏校验把它挑出来。

**检验** · [`t24_hamming_743`](../evidence/09_跨学科Lean4形式化终审验收与补丁进度报告.md)：二元 $[7,4,3]$ 汉明码在三元及以下窗口全盲，四元窗口已可重构。这里的 3 是原码的最小距离，决定重构阶数的是**对偶校验的生成**。两者碰巧都涉及重量，却不能混用。

## 域B.4 若局部资料是切割概率

先固定位置集、无方向的非平凡二分及“是否跨侧”的读法，再对这些二分赋权。$n\ge3$ 个位置被随机分为非空两侧；在正负号表示中，分布对整体翻号对称，两个常值向量的质量为零。读数 $C(S)$ 是集合 $S$ 同时落在两侧的概率。此处恢复目标是切割分布，不是单次切法。

**机检** · 在报告的有理权重模型中，[`even_moment_recurrence`](../evidence/V6验收报告/runs/cut/RESULT.md) 与 [`walsh_inversion`](../evidence/V6验收报告/runs/cut/RESULT.md) 连接了价格、偶阶矩和分布。对非空 $S$，下式中 $X_i$ 为第 $i$ 个位置的正负号：

$$
2^{\#S-1}(1-C(S))=\sum_{\substack{T\subseteq S\\\#T\ \mathrm{even}}}m_T,\qquad
m_T=\mathbb E\prod_{i\in T}X_i.
$$

由小到大扣掉已知项；奇阶矩因对称为零。偶数 $n$ 时，常值向量无质量的条件还能补回最高阶矩。[`probe_upper`](../evidence/V6验收报告/runs/cut/RESULT.md) 与 [`probe_lower_bound`](../evidence/V6验收报告/runs/cut/RESULT.md) 合起来给最小最高阶 $2\lfloor(n-1)/2\rfloor$。五点例 [`five_cut_all_prices`](../evidence/V6验收报告/runs/cut/RESULT.md) 直到四阶才分开；不能说所有分布的二阶价格都没有信息。

**与域B.3 的关系**：两者都问观察族何时唯一确定目标。域B.3 解线性方程的公共零点，域B.4 反演概率分布的矩。前者的秩差公式没有用于后者。

## 下游交接与横向对照

- **名单与权重**：交给 [域E · 量化层](E_量化层_证据读出与评价.md) 的若只有名单，均匀分布就必须另加。
- **校验**：[跨层推导一](跨层推导_校验记忆与学习.md)把域B.3 的秩差解释为补传校验所需的最少位数，并说明还要加什么条件，才能把同一个数解释为预测超额损失。
- **稳定性**：[域E.4](E_量化层_证据读出与评价.md) 用域B.4 的同一对切割分布检验误差是否被放大。
