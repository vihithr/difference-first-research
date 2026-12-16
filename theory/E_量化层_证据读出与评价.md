# 域E · 量化层｜证据、读出与评价

[体系总图](README.md) · [Lean 证据索引](Lean证据索引.md) · [跨层推导](跨层推导_校验记忆与学习.md)

**问题域**：选择一个数之后，原来的哪些区别还可见？这个数如何随组合、压缩或观察误差变化？  

## 输入/前置

- [域C.1](C_表示层_替代恢复与共同编码.md) 提供同码同答的替代判据，域E.2 把“答”换成条件概率表。
- [域B.3](B_构成层_从局部关系到整体.md) 提供低重量对偶与局部重构的秩差；[域B.4](B_构成层_从局部关系到整体.md) 提供切割反演的阶数门槛和不可分见证。

量化可以在任一问题域内进行。这里专门审查评价量的拆分、换算、最优化与稳定性。

## 域E.1 多保留了一条差异，什么会增加

同一对公平独立位 $A,B$，先看 $A$，再看 $B$。若按四个输入之间的无序对计数，第一项分开四对，第二项只新增两对。若目标是 $A\oplus B$，第一项带来 0 bit，第二项却新增 1 bit。被计数的东西变了。

| 评价问题 | 机检证据 | 不能推出什么 |
|---|---|---|
| 固定待分开的情形对和非负权重，增加记录还能覆盖多少新对 | [`v1_1_cover_submodular`](../evidence/V3验收报告/review/REVIEW_Track1.md)：新增覆盖的收益递减 | 改成固定锚点产生的轨道数就可能失效，见 [`g3_orbits_not_submodular`](../evidence/V4_V5验收报告/V4/PLAIN_HUMAN_SUMMARY_V4.md) |
| 给定允许集合，分布还有多少不确定性 | [`max_entropy_principle`](../evidence/09_跨学科Lean4形式化终审验收与补丁进度报告.md)、[`max_entropy_equality_iff`](../evidence/09_跨学科Lean4形式化终审验收与补丁进度报告.md)：熵至多为集合大小的对数，均匀时取等 | 名单并不自动指定均匀权重；[`logical_eq_shannon_ne`](../evidence/07_Lean形式化成果审阅与跨学科数学结构分析.md) 还给出了碰撞指标相同而香农熵不同的例子 |
| 一项观测是否值得据此改行动 | [`v5_2_positive_info_zero_value`](../evidence/V3验收报告/review/REVIEW_Track5.md)：观察有正互信息，但同一行动始终占优，决策收益为零 | 比特数不是行动收益 |
| 两分布被共同粗化后是否更容易区分 | [`v3_1_dpi`](../evidence/V3验收报告/review/REVIEW_Track3.md) 给指定凸函数散度的数据处理方向 | 要保留其定义和对参考权重的正性约束；[`v3_1_nonneg`](../evidence/V3验收报告/review/REVIEW_Track3.md) 的有限商式不能随意代入零分母 |

还要区别可选策略与已选策略。[`o2_ignore_monotone_min`](../evidence/V4_V5验收报告/V4/TRACK_OMEGA_REPORT.md)：新策略族若能忽略新增通道而完整模拟旧策略，最优风险不升。[`o2_more_evidence_less_accuracy`](../evidence/V4_V5验收报告/V4/TRACK_OMEGA_REPORT.md) 却给出固定选列规则被更多弱通道干扰而准确率下降的例子。比较对象从最优值换成一个实际规则后，结论就变了。

把“平均分开多少对”改成“有多大概率分开两次独立抽样”，还要说明抽样分布。比如一次抽到码 $z$ 的概率是 $p_z$，两次码不同的概率为 $1-\sum_z p_z^2$。这是具体重复实验的答案，不是对所有认识内容的编码。

## 域E.2 分开计算证据损失和读出代价

对有限分布和确定压缩 $Z=h(X)$，预测器只能看给定表示 $V$。指定非空预测器族，假设其中有有限损失者。记
$$
L^*(V)=\inf_f\mathbb E[-\log_2 f(Y\mid V)],\qquad E(V)=L^*(V)-H(Y\mid V).
$$

1. **基准** · [`crossEntropy_eq_entropy_add_kl`](../evidence/07_Lean形式化成果审阅与跨学科数学结构分析.md) 和 [`condCrossEntropy_eq_condEntropy_iff`](../evidence/07_Lean形式化成果审阅与跨学科数学结构分析.md) 把正确条件概率设为对数损失的参照。零概率标签可能需要分数趋于负无穷；[`softmaxLoss_eq_entropy_iff`](../evidence/09_跨学科Lean4形式化终审验收与补丁进度报告.md) 提醒我们区分下确界和某个有限参数已经达到它。
2. **保留** · [`v8_1_3_tax_zero_iff_sufficient`](../evidence/V3验收报告/review/REVIEW_Track8.md) 处理条件互信息项；[`p3_taxJ_eq_cmiJ`](../evidence/V4_V5验收报告/V4/PLAIN_HUMAN_SUMMARY_V4.md) 补上信息差额与该项的等价。[`p3_tax_zero_iff_posterior`](../evidence/V4_V5验收报告/V4/PLAIN_HUMAN_SUMMARY_V4.md) 要求同一压缩码下所有正质量输入的标签后验一致。把 $t(x)$ 换成整张后验表，恰是域C.1 在支撑上的判据。
3. **读出** · [`mutualInfo_invariant`](../evidence/09_跨学科Lean4形式化终审验收与补丁进度报告.md)、[`lossRaw_ge_one`](../evidence/09_跨学科Lean4形式化终审验收与补丁进度报告.md)、[`lossPhi_lt_of_pos`](../evidence/09_跨学科Lean4形式化终审验收与补丁进度报告.md) 的异或例把互信息不变和受限读出变容易放在同一个例子里。

**推导** · 加减两项条件熵即可得
$$
L^*(Z)-L^*(X)=I(Y;X\mid Z)+E(Z)-E(X).
$$
若允许原预测器免费预合成 $h$，原侧可模拟每个新预测器，压缩就不能严格改善最优损失。若不允许，读出代价的下降可能超过丢掉的证据。[总纲第六章](https://github.com/vihithr/difference-first-tutorial/blob/main/03_%E5%AF%BC%E8%AE%BA%E4%B8%8E%E6%80%BB%E7%BA%B2/08_%E5%B7%AE%E5%BC%82%E4%BC%98%E5%85%88%E7%90%86%E8%AE%BA%E6%80%BB%E7%BA%B2_%E4%BB%8E%E5%8C%BA%E5%88%86%E5%88%B0%E6%95%B4%E4%BD%93%E5%86%8D%E5%88%B0%E5%8C%BA%E5%88%86.md)的有偏标签例丢掉约 0.469 bit，最优受限损失反而下降约 0.531 bit。

### 局部读头的一个精确换算区间

沿用 V4-D2 的定义，输入 $S$，联合标签 $Y$。每个标签只有一个由小窗口项相加的分数，最后做一次联合归一化：
$$
a_y(s)=b_y+\sum_{\#J\le r}u_{J,y}(s_J),\qquad
L_r^*=\inf_a\mathbb E_P[-\log_2\operatorname{softmax}(a(S))_Y].
$$
若 $P$ 是二元线性子空间 $L\le\mathbb F_2^n\times\mathbb F_2^k$ 上的均匀分布，且 $L\to S$ 满射，令 $W=\{s:(s,0)\in L\}$，沿用域B.3 的 $d,d_r$。则
$$
L_r^*-H_P(Y\mid S)=d-d_r.
$$

[`d2_rank_gap`](../evidence/V4_V5验收报告/V4/FINAL_RESULTS_ADDENDUM.md) 只给结构一侧；[`p1_loss_invariance`](../evidence/V6验收报告/runs/predict/RESULT.md) 保证扩大空间以后每个允许打分的期望损失不变；[`p1_Lstar_gap`](../evidence/V6验收报告/runs/predict/RESULT.md) 才是上述预测等式。这里输入仍是同一个 $S$，左侧算的是读出代价 $E(S)$。

**两个反例标定范围。** 删输入满射，$n=k=1,r=0,L=\{(0,0)\}$：标签恒定，超额为 0，秩差却为 1。离开均匀线性条件，[`d1_counterexample_exact`](../evidence/V4_V5验收报告/V4/FINAL_RESULTS_ADDENDUM.md) 给出同样的候选名单基准 $B_1=1$，奇偶与多数的最优受限损失却分别为 1 和 0。不能直接把候选数的对数当成任意分布的预测代价。[V6-P3 的必要性方向](../evidence/V6验收报告/runs/predict/RESULT.md)在该报告中仍是纸面论证。

### 当被评价的对象是一台机器

假如用每道题的后验分布描述一台机器，即使题目遍历全部有限奇偶关系，这份记录也未必足以估计一个固定任务的互信息。存在各有 $40^k$ 个状态的两机，逐题边缘律相同，目标互信息却为 $k$ 与 0 bit。于是只读这份记录的估计器，至少一侧绝对误差 $\ge k/2$ bit。

这给域E.2 再添一道检查：先确认状态中是否有证据，再确认读头能否取出它，最后确认测评有没有记录能力之间的共同变化。用同一批历史保留两个读头的交叉项，在本例就能区分机器；一般互信息是否可恢复是另一个问题。

## 域E.3 给定一种语义，最优摘要会改变吗

“语义”在这一分支指**事先说明希望保留的函数或标签**。怎样发现这些函数，是另一个问题。给定语义时，可以把整表与投影的对数损失做非负加权；[`q1_kl_decomposition`](../evidence/V6验收报告/runs/summary/RESULT.md) 把超额风险拆成相应的加权 KL 项。它没有替人选权重，也没有保证任意共享网络能同时达到各项最优。

**机检算例** · $Y$ 的四个取值按 00、01、10、11 排列，概率为 $(3,1,3,1)/8$；$D$ 是第二位。只留一位 $Z$，目标为 $H(Y\mid Z)+\lambda H(D\mid Z)$。表中四个字符是编码器在四个输入上的输出。

| 权重区间 | 一张最优表 | 它保留了什么 |
|---|---|---|
| $0\le\lambda\le\lambda_1$ | 0011 · [`q2_low_optimal`](../evidence/V6验收报告/runs/summary/RESULT.md) | 第一位，整表压缩收益最大 |
| $\lambda_1\le\lambda\le\lambda_2$ | 0010 · [`q2_mid_optimal`](../evidence/V6验收报告/runs/summary/RESULT.md) | 单独挑出 10，牺牲一部分整表收益以透露第二位 |
| $\lambda_2\le\lambda$ | 0101 · [`q2_high_optimal`](../evidence/V6验收报告/runs/summary/RESULT.md) | 第二位本身 |

令 $h=h_2(1/4)$，$a=(5\log_2 5-3\log_2 3)/8$，$b=a-1/4$。三条直线分别是 $h+\lambda h,a+\lambda b,1$；故 $\lambda_1=(a-h)/(h-b),\lambda_2=(1-a)/b$。端点并列。直线交点解释切换，机检还覆盖了其余编码器，排除了更优的第四种方案。

**再反过来审查指标。** 只保留各标签的折叠概率 $\min(p_i,1-p_i)$，[`q3_unique_of_three_support`](../evidence/V6验收报告/runs/summary/RESULT.md) 在支撑至少三点时能恢复分布。两点时交换不等权重，[`q3_two_point_collision_full`](../evidence/V6验收报告/runs/summary/RESULT.md) 表明所有确定性投影的熵都相同。这解释了为什么需要明确保留的是带名字的概率、无方向的切分，还是一个摘要数值。

## 域E.4 误差能否改变可辨识性

域B.4 给了精确恢复门槛。现在假设每个价格都可能有绝对误差。记 $k_n=2\lfloor(n-1)/2\rfloor$。切割下界见证有不相交支撑，总变差距离为 1，而全部价格的最大差只有 $\delta=2^{2-k_n}$。[`c4_price_box_overlap`](../evidence/V6验收报告/runs/cut/RESULT.md) 用两份价格的中点构造共同观测；当容差至少为 $\delta/2$，[`c4_estimator_tv_error`](../evidence/V6验收报告/runs/cut/RESULT.md) 逼出至少一个世界的恢复误差不小于 $1/2$。

[`tvDist_le_price_sup_bound`](../evidence/V6验收报告/runs/cut/RESULT.md) 给出一般上界。**唯一恢复、稳定反演、最优稳定常数，是三个强度递增的问题。**

### V6-C4+ 的数值边界

令 $C_n$ 为总变差距离与最大价格差之比的上确界。[切割子报告的有限有理线性规划](../evidence/V6验收报告/runs/cut/RESULT.md)给出 $C_4=4>1$、$C_5=10>4$，右边分别是 $2^{k_n-2}$。这两个小规模结果足以否定该下界总是最佳常数，属于有限计算，和上面的 Lean 一般界分开。

**四点反例可以直接算。** 第一种分布均匀选一对三的切割，第二种均匀选二对二的切割；方向各半。支撑不交，故总变差为 1。两点集跨侧概率分别为 $1/2,2/3$，三点集为 $3/4,1$，其余大小的价格相同。最大差 $1/4$，比值为 4。这个见证本身只给下界，已足以排除最佳常数为 1。

**六点值暂不采纳。** [上游第三轮报告](../evidence/V6验收报告/第三轮硬骨头报告.md) §2.2 写 $C_6=69/2$，§3、§4 却写“未定”。待复核原始账本 `c4p_n6_ledger.jsonl` 及上下界证书。这里不据此判定 $C_6$ 的精确值或 $\binom n3$ 猜想。

## 下游交接与横向对照

- [第 128 题的反例与复算](第128题_同分机器的能力盲区.md) · [估计器下界与真实读头的证据](V6R23_终审与证据地图.md)。

- [跨层推导一](跨层推导_校验记忆与学习.md)逐步解释域E.2 中结构、损失不变性和预测等式的分工。
- 换表示的实现成本由 [域D.1](D1_操作层_复合与实现成本.md) 另计。受限读头的最优值不含免费构造新表示的保证。
- [域D.2 的全前缀误差门槛](D2_操作层_持续更新与记忆.md)也使用两个误差半径之和，但待恢复的对象换成了状态对应关系。
