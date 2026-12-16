# Lean 证据索引｜从分支回到验收记录

[返回体系总图](README.md) · [跨层推导](跨层推导_校验记忆与学习.md) · [理论总纲](https://github.com/vihithr/difference-first-tutorial/blob/main/03_%E5%AF%BC%E8%AE%BA%E4%B8%8E%E6%80%BB%E7%BA%B2/08_%E5%B7%AE%E5%BC%82%E4%BC%98%E5%85%88%E7%90%86%E8%AE%BA%E6%80%BB%E7%BA%B2_%E4%BB%8E%E5%8C%BA%E5%88%86%E5%88%B0%E6%95%B4%E4%BD%93%E5%86%8D%E5%88%B0%E5%8C%BA%E5%88%86.md)

## 两档机检复核状态

| 标记 | 复核状态 | 范围与依据 |
|---|---|---|
| **甲** | **独立终审已核（V1–V5 + Kiro）** | 按各代终审范围：[V1 实机审阅](../evidence/07_Lean形式化成果审阅与跨学科数学结构分析.md)、[V2 终审](../evidence/09_跨学科Lean4形式化终审验收与补丁进度报告.md)、[V3 终审](../evidence/V3验收报告/00_V3终审总览与阅读指南.md)、[V4、V5 与 Kiro 独立终审总账](../evidence/V4_V5验收报告/00_V4_V5_Kiro终审总账与后续研究建议_Gemini版.md)。独立抽审并不表示每条声明都经过逐行审读。 |
| **乙** | **远端自检已绿、待独立签名抽审（V6 / V6R20 / V6R21）** | [V6 自检](../evidence/V6验收报告/reports/VERIFY_V6_ROUND3.log)、[V6R20 自检](../evidence/V6验收报告/reports/VERIFY_R20_ROUND3.log)、[V6R21 自检](../evidence/V6验收报告/reports/VERIFY_R21_ROUND3.log)及各包报告。标识符在源码中存在不等于签名、前提和公理已独立核过。 |

**V6R22–R23 增补** · [终审与证据地图](V6R23_终审与证据地图.md) 按文件、行号与命名空间列出新声明、独立复审、源码包和保留前提。整批沿用乙级；实机核对具体出口不等于整代独立终审。

**使用方式**：正文点击定理名看验收材料。在本页搜索同一名字，可查末尾的源码文件、声明定位与复核级别。跨代结果分段标级，不能把上游的甲转给下游；含乙的机检链，在核对相同版本的构建、声明类型和公理依赖并留下独立记录后再升格。

**证据种类与复核级别分开**。「机检」指现有工程验收记录载明的 Lean 结论；「推导」是正文给出的数学连接；「枚举」和「实验」只覆盖各自的模型与范围。驻留本地的 [V1 题面](../lean/v1_standalone/difference_first_spec.lean) 含待填证明，供看签名，完成依据见 [首轮形式化审阅](../evidence/07_Lean形式化成果审阅与跨学科数学结构分析.md)。本索引按数学用途整理，并非 Lean 的 import 图，也不把重新表述的结论计作新定理。

## 哪些旧口径已经不能照用

| 问题 | 应采用的证据 | 截止在哪里 | 机检级别 |
|---|---|---|---|
| 逐窗重构 | [V2 补丁 2](../evidence/09_跨学科Lean4形式化终审验收与补丁进度报告.md)：LocReconSet 是逐窗见证 | 旧 Common.ReconSet 在窗口覆盖时把一致性当成了输入，不支持局部到整体的结论 | 甲 |
| 权重与可用信息 | [V3-Track8 技术复核](../evidence/V3验收报告/review/REVIEW_Track8.md) + [V4-P3](../evidence/V4_V5验收报告/V4/PLAIN_HUMAN_SUMMARY_V4.md) | 先得条件互信息为零的判据，后补损失差额与该项的桥。不是所有受限读头都可用真实后验 | 甲 |
| 共同来源与动作 | [V4 初稿](../evidence/V4_V5验收报告/V4/PLAIN_HUMAN_SUMMARY_V4.md) → [V4 末次增补](../evidence/V4_V5验收报告/V4/FINAL_RESULTS_ADDENDUM.md) | V4-B1 多读数允许翻号的充分性、V4-E2 的动作例已补。不准翻号的变体不能直接继承 | 甲 |
| V4-D2 → V6-P1 | [结构半边](../evidence/V4_V5验收报告/V4/FINAL_RESULTS_ADDENDUM.md) → [二轮有条件接口](../evidence/V6验收报告/第二轮补证报告.md) → [预测包第三轮签名](../evidence/V6验收报告/runs/predict/RESULT.md) | 一般窗口阶数已补，输入投影满仍是模型条件 | 甲 → 乙 |
| V5-B2 → V6-D1 最低复秩 | [V5 Rank](../evidence/V4_V5验收报告/V5/PROGRESS_V5.md) → [V6 AbelianRank](../evidence/V6验收报告/runs/rank/RESULT.md) | 最低秩等价已补。用外部代数复杂度定理得到的其他精确秩，不随之自动成为机检结论 | 甲 → 乙 |
| V5-Ω4.3 → V6-Ω2 | [V5 Protocol](../evidence/V4_V5验收报告/V5/PLAIN_HUMAN_SUMMARY_V5.md) → [V6 Flatten](../evidence/V6验收报告/runs/protocol/RESULT.md) | 任意轮下界与一批回传构造在协议内已接合。源门图展平限于指定算子分工和输出方 | 甲 → 乙 |
| V6-A4 | [容量包 §0′ 红队修正](../evidence/V6验收报告/runs/capacity/RESULT.md) | 已撤回 a4_literal_claim_refuted。七维九任务见证否定的是误读后的全称命题，不能偷换成“读出全部奇偶” | 乙 |
| 受保护写入 | [写入包 §2](../evidence/V6验收报告/runs/write/RESULT.md) → [三轮 V6-L3a](../evidence/V6验收报告/第三轮硬骨头报告.md) | 一般最小范数解已补；V6-L4 的两个例子排除把切空间可行当成有限步精确可行 | 乙 |
| 全阶预算与 V6R20-R7+ | [V6R21 进度](../evidence/V6验收报告/runs/R21/PROGRESS.md) → [二轮有限和](../evidence/V6验收报告/第二轮补证报告.md) → [三轮极限](../evidence/V6验收报告/第三轮硬骨头报告.md) | 全阶和加残差已补。[七态枚举](../evidence/V6验收报告/runs/R20/PROGRESS.md)仍成立；[分块构造](专题_分块记忆与R7plus反例.md)否定一阶插值的普遍上界 | 全阶预算乙；七态属枚举；反例、普通容量与窗口极限[机检乙](V6R23_终审与证据地图.md)；同步加强仍有前提 |

### V6-C4+ 与三轮报告的两项待核记录

- **可采用的范围**：[切割子报告的有限有理线性规划](../evidence/V6验收报告/runs/cut/RESULT.md)记 $C_4=4>1$、$C_5=10>4$，已经足以排除 $2^{k_n-2}$ 是普遍最佳常数。有限求值与乙级机检的一般界分列。[域E.4](E_量化层_证据读出与评价.md)还给出可直接检查的四点下界见证。
- **暂不采纳的结论**：[上游第三轮报告](../evidence/V6验收报告/第三轮硬骨头报告.md) §2.2 报 $C_6=69/2$，§3 和 §4 列为未定。待复核原始账本 `c4p_n6_ledger.jsonl`，逐一核对可行见证、轨道覆盖和上界证书；不引用它判定六点最优值或 $\binom n3$ 猜想。
- **版本口径待对齐**：同一报告 §5 记三套工程共 24,209 行，审稿实测为 27,185 行，差 2,976 行。先对齐快照、模块清单及空行和注释计数办法，再判断是否有未登记变更。两数均不作为本目录的封版规模。
## 反查原工程

每行给出原题的研究对象和在体系内的去向。一个题包的不同结果可以分流；去向是材料的用途，不表示整包完成。

| 原材料 | 取用的结论或限制 | 归属 |
|---|---|---|
| [V1 五组主题](../evidence/07_Lean形式化成果审阅与跨学科数学结构分析.md) | 可分辨、约束对偶、块闭包、编码、证书与熵各自给出起点 | [域A](A_认识层_区分从何而来.md)、[域B](B_构成层_从局部关系到整体.md)、[域C](C_表示层_替代恢复与共同编码.md)、[域D.1](D1_操作层_复合与实现成本.md)、[域E](E_量化层_证据读出与评价.md) |
| [V2 终审与补丁](../evidence/09_跨学科Lean4形式化终审验收与补丁进度报告.md) | V2-T2 低重量对偶，V2-T3 正交，V2-T4 表达，V2-T5 真逐窗闭包，V2-T1/V2-T6 概率工具 | [域B.3](B_构成层_从局部关系到整体.md)、[域D.3](D3_操作层_传播学习与写入.md)、[域E.2](E_量化层_证据读出与评价.md) |
| [V3 八轨总验收](../evidence/V3验收报告/PROGRESS_V3.md) | [1 覆盖](../evidence/V3验收报告/review/REVIEW_Track1.md)、[2 几何](../evidence/V3验收报告/review/REVIEW_Track2.md)、[3 散度](../evidence/V3验收报告/review/REVIEW_Track3.md)、[4 边缘](../evidence/V3验收报告/review/REVIEW_Track4.md) | [域E.1](E_量化层_证据读出与评价.md)、[域C.3](C_表示层_替代恢复与共同编码.md)、[域B.2](B_构成层_从局部关系到整体.md) |
| V3 其余四轨 | [5 读出与价值](../evidence/V3验收报告/review/REVIEW_Track5.md)、[6 商动力学](../evidence/V3验收报告/review/REVIEW_Track6.md)、[7 有限描述](../evidence/V3验收报告/review/REVIEW_Track7.md)、[8 变化链](../evidence/V3验收报告/review/REVIEW_Track8.md) | [域E.1–域E.2](E_量化层_证据读出与评价.md)、[域D.2](D2_操作层_持续更新与记忆.md)、[域D.1](D1_操作层_复合与实现成本.md) |
| [V4 主报告](../evidence/V4_V5验收报告/V4/PLAIN_HUMAN_SUMMARY_V4.md)、[V4-Ω 轨](../evidence/V4_V5验收报告/V4/TRACK_OMEGA_REPORT.md) | 无方向切分、锚点、分数与门槛、可见规律、改变操作次序 | [域A.2](A_认识层_区分从何而来.md)、[域C.3–域C.4](C_表示层_替代恢复与共同编码.md)、[域D.1](D1_操作层_复合与实现成本.md)、[域D.2](D2_操作层_持续更新与记忆.md) |
| [V5 总结](../evidence/V4_V5验收报告/V5/PLAIN_HUMAN_SUMMARY_V5.md)、[验收清单](../evidence/V4_V5验收报告/V5/PROGRESS_V5.md) | 拉丁表与复合、局部损失、回传协议；外部桥见报告未证部分 | [域D.1](D1_操作层_复合与实现成本.md)、[域E.2](E_量化层_证据读出与评价.md) |
| [V6-Q0](../evidence/V6验收报告/runs/probe/RESULT.md)、[V6-Q7](../evidence/V6验收报告/runs/sample/RESULT.md) | 共享门槛、共享样本；V6-Q7b 只把 [线性代数核心](../evidence/V6验收报告/第三轮硬骨头报告.md)计入机检 | [域A.3](A_认识层_区分从何而来.md) |
| [V6-Q1–V6-Q3](../evidence/V6验收报告/runs/summary/RESULT.md)、[V6-Q4–V6-Q6](../evidence/V6验收报告/runs/recover/RESULT.md) | 语义目标、熵碰撞、因子判据、辅助位、锚点 | [域C.1–域C.2](C_表示层_替代恢复与共同编码.md)、[域E.3](E_量化层_证据读出与评价.md) |
| [V6-C1–V6-C4+](../evidence/V6验收报告/runs/cut/RESULT.md)、[V6-C5 与 V6-P2](../evidence/V6验收报告/runs/dual/RESULT.md) | 切割反演、稳定性与自然配对；抽象秩公式不等于一般展平矩阵实现 | [域B.3–域B.4](B_构成层_从局部关系到整体.md)、[域E.4](E_量化层_证据读出与评价.md)、[推导一](跨层推导_校验记忆与学习.md) |
| [V6-D1–V6-D3、V6-D6](../evidence/V6验收报告/runs/rank/RESULT.md)、[V6-D4–V6-D5](../evidence/V6验收报告/runs/repair/RESULT.md) | 复秩最低值、交换块、近交换反例、条件修复 | [域D.1 复合](D1_操作层_复合与实现成本.md) |
| [V6-A](../evidence/V6验收报告/runs/capacity/RESULT.md)、[V6-B 与 V6-W3](../evidence/V6验收报告/runs/compare/RESULT.md)、[V6-Ω](../evidence/V6验收报告/runs/protocol/RESULT.md) | 容量量词、证书和影响量、门图展平。有限搜索和一般上界分列 | [域C.3](C_表示层_替代恢复与共同编码.md)、[域D.1](D1_操作层_复合与实现成本.md) |
| [V6-P1、V6-P3](../evidence/V6验收报告/runs/predict/RESULT.md) | 线性模型中的预测等式与一般联表问题 | [域E.2](E_量化层_证据读出与评价.md)、[推导一与三](跨层推导_校验记忆与学习.md) |
| [V6-L1–V6-L2](../evidence/V6验收报告/runs/chain/RESULT.md)、[V6-L5–V6-L6](../evidence/V6验收报告/runs/gradient/RESULT.md)、[V6-L3–V6-L4、V6-L8](../evidence/V6验收报告/runs/write/RESULT.md)、[V6-L7、V6-L9 实验](../evidence/V6验收报告/runs/learn/RESULT.md) | 各层传播、梯度统计、保护更新、真实拟合四种不同结论 | [域D.3](D3_操作层_传播学习与写入.md)、[推导三](跨层推导_校验记忆与学习.md) |
| [V6R20](../evidence/V6验收报告/runs/R20/PROGRESS.md)、[V6R21](../evidence/V6验收报告/runs/R21/PROGRESS.md) | 全前缀误差与状态对应、预算与极限。[枚举](../evidence/V6验收报告/runs/R20/给人看的结果.md)及[两态谱与残差说明](../evidence/V6验收报告/runs/R21/给人看的结果.md)另读 | [域D.2](D2_操作层_持续更新与记忆.md)、[推导二](跨层推导_校验记忆与学习.md) |

## 哪些连接仍是纸面推导

- [域B.1](B_构成层_从局部关系到整体.md) 把一般语义闭包代入窗口名单语言。两端已有机检，正文给出识别它们所用的约束语言。
- [推导一](跨层推导_校验记忆与学习.md) 将低重量校验的原像数代入最少辅助位定理，再与 V6-P1 比较。相等的是指定条件下的数值，两个模型的可见输入不同。
- [推导二](跨层推导_校验记忆与学习.md) 在强制保留旧接口的约束下计算更新所需的附加位。与最小总状态数的区别由四循环例说明。
- [推导三](跨层推导_校验记忆与学习.md) 在同一个奇偶例族上对照结构、损失和样本统计；不存在从梯度矩直接推到学会任务的定理。
- [总纲第五、七、八章](https://github.com/vihithr/difference-first-tutorial/blob/main/03_%E5%AF%BC%E8%AE%BA%E4%B8%8E%E6%80%BB%E7%BA%B2/08_%E5%B7%AE%E5%BC%82%E4%BC%98%E5%85%88%E7%90%86%E8%AE%BA%E6%80%BB%E7%BA%B2_%E4%BB%8E%E5%8C%BA%E5%88%86%E5%88%B0%E6%95%B4%E4%BD%93%E5%86%8D%E5%88%B0%E5%8C%BA%E5%88%86.md) 的有限期限公式、七态同总量对照、加权后缀奇偶判据仍按正文推导与有限核算引用。

## 从声明定位源码

下列旧表保留截至 V6R21 的 165 个不同声明名，按来源文件归并。V6R22 起的声明见[增补索引](V6R23_终审与证据地图.md)。**甲**为独立终审已核，**乙**为远端自检已绿、待独立签名抽审。表中级别标记的是该模块所在批次；条件定理仍须保留原假设。

- **路径**：V1 采用首轮审阅时相对 `<build-workspace>` 的原路径，归档后按文件名查找；V2 起均相对 `lean/MathlibEnv`。例如 `V6/Prediction.lean` 对应模块 `MathlibEnv.V6.Prediction`。
- **声明**：有全名或明确命名空间依据的条目列全名。只有短名时，在本行文件内按完整标识符定位，不把模块名冒充命名空间。例如 `V6/Dual.lean` 中的自然配对定理位于 `MathlibEnv.V6.P2.NaturalPairing`。独立抽审时还需用同版 `#check` 和 `#print axioms` 补核短名的全限定名、类型与公理。
- **Kiro**：[独立补充模块说明](../evidence/V4_V5验收报告/Kiro/README.md) 与总入口 `Kiro.lean`。甲级只适用于已核的 Lean 部分，不会把外部枚举证书变成无条件定理。

### V1 · 甲

| 复核 | 源码文件 | 声明定位 |
|---|---|---|
| 甲 | `difference_first_spec.lean` | `DifferenceFirst.indistinguishable_equiv`、`DifferenceFirst.refinement_preserves_distinguishability`、`DifferenceFirst.galois_connection`、`DifferenceFirst.sol_antitone`、`DifferenceFirst.closure_idempotent`、`DifferenceFirst.no_unit_triangle_in_hypercube` |
| 甲 | `difference_first_spec35.lean` | `parity_gap_all_proper_subsets`、`pairsORsFun_separation` |
| 甲 | `mathlib_env/MathlibSpec.lean` | `overlapBlock_eq_iff`、`exists_separating_iff_coloring`、`logical_eq_shannon_ne`、`crossEntropy_eq_entropy_add_kl`、`condCrossEntropy_eq_condEntropy_iff` |

### V2 · 甲

| 复核 | 源码文件 | 声明定位 |
|---|---|---|
| 甲 | `Track1a_CertChain.lean` | `cert_cost_depth_chain`、`pathLen_decomposition_genuine` |
| 甲 | `Track1b_InfoIneq.lean` | `supp_rect_of_condMI_zero`、`supp_rect_not_implies_condMI_zero`、`max_entropy_principle`、`max_entropy_equality_iff` |
| 甲 | `Track2_LinearF2.lean` | `t23_local_extension`、`t23_approx_local`、`t23_approx_eq_self_iff`、`t24_hamming_743` |
| 甲 | `Track3_Fourier.lean` | `lowDeg_orthogonal` |
| 甲 | `Track4a_Expressivity.lean` | `mutualInfo_invariant`、`lossRaw_ge_one`、`lossPhi_lt_of_pos` |
| 甲 | `Track4b_Softmax.lean` | `softmaxLoss_eq_entropy_iff` |
| 甲 | `Track5a_Coloring.lean` | `exists_nontransitive_adj` |
| 甲 | `Track5b_BellMoore.lean` | `LocMooreClosureProperties` |

### V3 · 甲

| 复核 | 源码文件 | 声明定位 |
|---|---|---|
| 甲 | `V3/Track1_DiffEdgeAlgebra.lean` | `MathlibEnv.V3.Track1.v1_1_cover_submodular` |
| 甲 | `V3/Track2_KernelWelch.lean` | `MathlibEnv.V3.Track2.v2_2_exists_pair_lower_bound` |
| 甲 | `V3/Track3_FDivergenceUnzip.lean` | `MathlibEnv.V3.Track3.v3_1_dpi`、`MathlibEnv.V3.Track3.v3_1_nonneg` |
| 甲 | `V3/Track4_MarginalContextuality.lean` | `MathlibEnv.V3.Track4.v4_2_marginals_identical`、`MathlibEnv.V3.Track4.v4_2_support_disjoint`、`MathlibEnv.V3.Track4.v4_1_triangle_frustration`、`MathlibEnv.V3.Track4.v4_1_no_global_extension` |
| 甲 | `V3/Track5_VInfoAndDualBoundary.lean` | `MathlibEnv.V3.Track5.v5_2_positive_info_zero_value` |
| 甲 | `V3/Track6_TransductionCongruence.lean` | `MathlibEnv.V3.Track6.v6_1_i_quotient_dynamics_iff`、`MathlibEnv.V3.Track6.v6_1_ii_joint_condEntropy_eq_zero_iff` |
| 甲 | `V3/Track7_FiniteMDL.lean` | `MathlibEnv.V3.Track7.v7_1_uncompressible_count`、`MathlibEnv.V3.Track7.v7_2_translator` |
| 甲 | `V3/Track8_TransformChain.lean` | `MathlibEnv.V3.Track8.v8_1_3_tax_zero_iff_sufficient` |

### V4 · 甲

| 复核 | 源码文件 | 声明定位 |
|---|---|---|
| 甲 | `V4/Repair.lean` | `p1_congruence_counterexample` |
| 甲 | `V4/RepairTax.lean` | `MathlibEnv.V4.p3_taxJ_eq_cmiJ`、`MathlibEnv.V4.p3_tax_zero_iff_posterior` |
| 甲 | `V4/Generation.lean` | `g3_orbits_not_submodular` |
| 甲 | `V4/Readability.lean` | `a1_swap3_exact_four`、`a1_block_lower`、`a2_parseval_general`、`a2_per_task_weights_not_preserved` |
| 甲 | `V4/AffineReadability.lean` | `a1_affine_count` |
| 甲 | `V4/Compatibility.lean` | `b1_iff_at_m_one` |
| 甲 | `V4/B1Suff2.lean` | `MathlibEnv.V4.b1_common_source_iff` |
| 甲 | `V4/SevenHeads.lean` | `b2_seven_orthogonal_not_joint` |
| 甲 | `V4/Thresholds.lean` | `c1_signal_one`、`c1_class_degree_two`、`c1_rec_three`、`c1_prob_four` |
| 甲 | `V4/LocalLossExact.lean` | `d1_counterexample_exact` |
| 甲 | `V4/LinearGap.lean` | `MathlibEnv.V4.d2_rank_gap` |
| 甲 | `V4/Dynamics.lean` | `MathlibEnv.V4.e1_coarsest_stable_refinement` |
| 甲 | `V4/Discovery.lean` | `f1_visible_determinism_iff`、`MathlibEnv.V4.f2_min_state_count_eq_K`、`K_exLogAAB` |
| 甲 | `V4/Omega/Polarity.lean` | `o1_cut_iff_global_flip`、`o1_stable_iff_affine` |
| 甲 | `V4/Omega/Selection.lean` | `o2_ignore_monotone_min`、`o2_more_evidence_less_accuracy` |
| 甲 | `V4/Omega/Composition.lean` | `o3_affine_then_meet`、`o3_meet_then_affine_complete`、`o3_min_wires_eq_high_support`、`o3_shared_wires` |

### V5 · 甲

| 复核 | 源码文件 | 声明定位 |
|---|---|---|
| 甲 | `V5/Core.lean` | `MathlibEnv.V5.fm_suppCard` |
| 甲 | `V5/Latin.lean` | `latin_pairs_unique`、`latin_closure_full`、`MathlibEnv.V5.commCount_relabel` |
| 甲 | `V5/LocalLoss.lean` | `latin_loss_one`、`latin_loss_two_zero` |
| 甲 | `V5/Rank.lean` | `no_rank_below_N`、`nonnegRank_eq_sq`、`MathlibEnv.V5.comm_iff_abelian_isotope` |
| 甲 | `V5/Groups.lean` | `commCount_ofGroup_conjClasses` |
| 甲 | `V5/Eliminate.lean` | `MathlibEnv.V5.feedback_support_le` |
| 甲 | `V5/Blocks.lean` | `fm_one_upper` |
| 甲 | `V5/Sandwich.lean` | `sandwich`、`bcRatio_tendsto_one` |

### V6 · 乙

| 复核 | 源码文件 | 声明定位 |
|---|---|---|
| 乙 | `V6/Probe.lean` | `MathlibEnv.V6.q0_shared_threshold_distance`、`MathlibEnv.V6.q0_per_side_independent`、`MathlibEnv.V6.q0_iid_miss`、`MathlibEnv.V6.q0_shifted_grid_floor_ceil` |
| 乙 | `V6/RelativeLaw.lean` | `MathlibEnv.V6.q7_single_edge_law_table`、`MathlibEnv.V6.q7_independent_pairs_same`、`MathlibEnv.V6.q7_shared_reference_separates` |
| 乙 | `V6/Summary.lean` | `q1_kl_decomposition`、`q2_low_optimal`、`q2_mid_optimal`、`q2_high_optimal`、`q3_unique_of_three_support`、`q3_two_point_collision_full` |
| 乙 | `V6/Recovery.lean` | `q4_factor_iff`、`q4_kernel_criterion`、`q4_mask_classification`、`q4_weighted_recovers_all`、`q5_min_side_bits`、`q5_min_side_bits_ceil`、`q6_query_no_gain_of_derived`、`q5_path_xor_components`、`q5_anchor_unique`、`q5_parity_task_iff` |
| 乙 | `V6/Cut.lean` | `five_cut_all_prices` |
| 乙 | `V6/CutInverse.lean` | `even_moment_recurrence`、`walsh_inversion`、`probe_upper`、`probe_lower_bound`、`c4_price_box_overlap`、`c4_estimator_tv_error`、`tvDist_le_price_sup_bound` |
| 乙 | `V6/Dual.lean` | `MathlibEnv.V6.P2.NaturalPairing.p2_natural_pairing` |
| 乙 | `V6/Prediction.lean` | `p1_loss_invariance`、`p1_Lstar_gap`、`p1_upper`、`p1_gibbs_lower` |
| 乙 | `V6/Capacity.lean` | `MathlibEnv.V6.Capacity.a4_not_imply_sqrt` |
| 乙 | `V6/AbelianRank.lean` | `abelian_add_rank_le`、`comm_iff_rankN`、`d1_exact_rank`、`d2_rank_eq_nine` |
| 乙 | `V6/ShortWords.lean` | `d5_repair_bound` |
| 乙 | `V6/Influence.lean` | `MathlibEnv.V6.b1_expected_cert_ge_influence` |
| 乙 | `V6/Flatten.lean` | `flatten_eval` |
| 乙 | `V6/Chain.lean` | `MathlibEnv.V6.Chain.l1a_path_product`、`MathlibEnv.V6.Chain.l1a_merged_stays_zero`、`l1_same_singular_values`、`MathlibEnv.V6.Chain.l1b_nearest_sample`、`MathlibEnv.V6.Chain.l1b_fano_bridge`、`MathlibEnv.V6.Chain.l1b_nearest_info_lower`、`MathlibEnv.V6.Chain.l2_adjoint_invariant`、`MathlibEnv.V6.Chain.l2_secant_neq_tangent` |
| 乙 | `V6/GradMoments.lean` | `l5_population_loss_equal`、`l5_moment_gap`、`l5_first_visible_order`、`l5_third_gap`、`l6_covariance_gap`、`l6_covariance_gap_batch`、`l5_visible_iff` |
| 乙 | `V6/SafeUpdate.lean` | `MathlibEnv.V6.l3a_feasible_iff_map`、`MathlibEnv.V6.l3a_min_norm_formula`、`MathlibEnv.V6.l3a_price_infeasible`、`MathlibEnv.V6.l4_tangential_drift`、`MathlibEnv.V6.l4_singular_rank_jump`、`MathlibEnv.V6.l3a_min_norm_exists_unique` |

### V6R20 · 乙

| 复核 | 源码文件 | 声明定位 |
|---|---|---|
| 乙 | `V6R20/GridRigid.lean` | `grid_equality_rigid` |

### V6R21 · 乙

| 复核 | 源码文件 | 声明定位 |
|---|---|---|
| 乙 | `V6R21/Finite.lean` | `walsh_word_product`、`no_skipped_order`、`rolling_parity_requires_window` |
| 乙 | `V6R21/Gram.lean` | `finite_parseval`、`budget_finite`、`pvec_martingale_avg`、`barMs_mono`、`allOrder_budget_succ` |
| 乙 | `V6R21/Frontier.lean` | `two_state_Ms`、`two_state_M2_le`、`counter_three_m2` |
