# V4 / Track Ω 报告增补（报告定稿后落地的结果）

> 本文件补充 `PLAIN_HUMAN_SUMMARY_V4.md` 与 `TRACK_OMEGA_REPORT.md` 定稿之后才合入的 Lean 结论与口径修正。
> 权威验收记录见 `../PROGRESS_V4.md`；定理名以实际 `.lean` 为准。

## 1. B1 充分方向已完整关闭（最大的增补）

报告定稿时 B1 只记"必要方向 + m=1 特例 + 充分方向 PARTIAL"。此后 `MathlibEnv/V4/B1Suff.lean`（Walsh 反演均匀性）与 `B1Suff2.lean`（剥离归纳与装配）合入：

- `b1_common_source_suffices {n m} (hm : 2 ≤ m) ... : SignedSource g`
- `b1_common_source_iff {n m} (hm : 2 ≤ m) ... : SignedSource g ↔ ∀ J, J.Nonempty → JointMoment g J = 0 ∨ |JointMoment g J| = 2^n`
- 关键中间件：`uniform_fibre_of_balanced_moments`（矩条件 ⇒ 每个输出纤维等势）、`exists_perm_of_fibre_card_eq`（逐纤维编号拼公共双射）、`signedSource_of_balanced_family`、`signedSource_lift_peel`、`b1_common_source_suffices_aux`（对 m 强归纳，全平衡分支 / 剥离分支）。
- 结论：题书 B1 的乘积判据在 m ≥ 2 下**双向成立**；不翻号变体仍未形式化（PARTIAL）。

## 2. 其余报告定稿后落地的结论

| 题号 | 新增 Lean 声明 | 含义 |
|---|---|---|
| A1 | `a1_affine_count`（`AffineReadability.lean`） | 任意可逆 F2 仿射改码仍恰有 n 个可读任务（A1 第 1 条后半句关闭） |
| C2 | `c2_signal_one`、`c2_threshold_degree`、`c2_recon_iff_cert`、`c2_recon_order`、`c2_full_degree_logit` | `(r_sig,r_cls,r_rec,r_prob)=(1,k,k+m,k+2m)` 全部机检（tie-loss 部分仍 PARTIAL） |
| E1/E2 | `e1_*` 五组、`e2_*` 四组 | 潜伏差异、最粗稳定细分、最小附加字母表；动作等价单调、旋转 `2→2^n`、传感器 vs 动作 |
| F2 | `f2_min_states_partition`、`f2_min_state_count_eq_K`、`K_exLogAAB=3`、`f2_hidden_gap_*` | 最小 Moore 状态数 = K(D) 完整定理与验收例 |
| D1 | `d1_counterexample_exact`（`LocalLossExact.lean`） | 同一 `B_1=1` 下：奇偶最优读出头损失恰 1 bit、多数恰 0 bit（下确界） |
| D2 | `d2_rank_gap`、`d2_three_way`、`d2_coset_closure`、验毒结构 | 结构半边 `log₂(|Ŵ_r|/|W|)=d-d_r` 与 3-bit 空间计数；预测半边 PARTIAL |
| Ω4.3 | `card_monomials_le`、`o4_feedback_anf_bound_core`、块计数 | 多轮回传 ANF 上界的组合核；协议级语义与数值锚点 PARTIAL |
| Ω5 | `o5_triples_reconstruct`、`o5_matching_cost`、`o5_matching_orbits` | 三阶共现已足够恢复带记录号的端点结构（完整定理）；匹配代价恰 n−1；歧义=稳定子 |

## 3. 口径修正增补

- **A2**：方框恒等式对任意双射为真（`a2_parseval_general`），但题书理由"双射只把 Walsh 基的行重新排列"错误；逐任务权重会变（`a2_per_task_weights_not_preserved`），总和由 Parseval 保证。
- **B1 m=1**：不存在"平衡但非共同来源"的反例（`b1_maj3_signedSource` 为正例；`b1_iff_at_m_one` 给出 m=1 的完整 iff）。
- **E1 稳定化**：题书 `t<k` 记法下紧界为 `N-b+1`（长链紧例达到），属编号约定差异。
- **D2 纤维**：`L→S` 的纤维是 `V={y:(0,y)∈L}` 的陪集而非 `W` 的；`W` 是类别纤维方向。

## 4. 仍未证/开放（与报告一致，未变化）

`A3`（仅有限搜索：n=6,7,8 最好 8/9/10，未达 9/10/11，无 Lean 上界）、`A4`、`D1` 取等条件、`D2` 预测半边与 3-bit 数值、`D3`、`C2` tie-loss、`C3`、`B3` 真子集零和、`Ω1.2` 锚点代价、`Ω2` 隐藏位置最优、`Ω3` A/B 单独计数、`Ω4` 扁平 DNF/CNF 下界、`Ω4.3` 协议级上界与 m=1000 锚点、`Ω5.4`，以及 `P4–P6`。

## 5. 工程与验收状态

- 聚合入口 `MathlibEnv/V4.lean` 与 `MathlibEnv/V4/Omega.lean` 生成并构建成功；28 个模块经 `python plan_v4/verify_v4.py --all` 逐模块构建 + 逐定理公理审计，日志 `VERIFY_V4_ALL_FINAL.log`。
- 合入前清理了 19 处跨模块同名声明（0 冲突）与 3 处 `?` 结尾定理名（验证器抽取误报），并修正了一处触发禁用词扫描的英文注释词。
