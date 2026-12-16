# Kiro 增补实验（V5 之后，2026-12-13）

> 范围：提出新命题、修正 V5 的过度表述、改描述。**没有修改 V1–V5 的任何 `.lean` 文件。**
> 新 Lean 代码在 `mathlib_env/MathlibEnv/Kiro/`（入口 `MathlibEnv/Kiro.lean`），脚本在 `scripts/kiro_*.py`。

## 0. 复现

```powershell
cd lean
lake build MathlibEnv.Kiro          # Build completed successfully
cd <build-workspace>
python plan_v5\verify_lean_v5.py MathlibEnv.Kiro.RankComm MathlibEnv.Kiro.GapSix MathlibEnv.Kiro.Capacity   # 14 + 7 + 6 PASS
python scripts\kiro_latin_gap.py     # K2 数值与穷举（约 1 分钟），尾部 ALL KIRO K2 CHECKS PASSED
python scripts\kiro_ltf_level1.py    # K3 一阶权重表
python scripts\kiro_m6_certificate.py  # K3 证书，尾部 KIRO M6 CERTIFICATE PASSED
```

2026-12-13 实测：两模块 21 条 public 定理全部只依赖 `propext / Classical.choice / Quot.sound`
（编译输出见本目录 `rankcomm_axioms.txt`、`gapsix_axioms.txt`）。

## 1. 新命题与状态

| 编号 | 命题 | 状态 |
|---|---|---|
| K1 | 拉丁表张量精确复秩 `≤ N` ⇒ 全部相对变化交换（`p = 1`） | **Lean 已证** `rankN_implies_comm` |
| K1′ | 任一不交换见证 ⇒ 精确复秩 `≥ N+1`；`D₈ ≥ 9`、`S₃ ≥ 7` | **Lean 已证**（无外部定理） |
| K2 | 5/8 间隙只属于群：存在 6 阶非群拉丁表 `p = 19/27 > 5/8` | **Lean 已证** `gap_fails_at_six` |
| K2′ | 6 是非群表越过 5/8 的最小阶；5 阶非群最大 `p = 53/125` | 穷举脚本（9,408 + 56 张约化表），未进 Lean |
| K2″ | 对调 F₂ᵏ 表一个 2×2 子方：闭式 `commCount`；`N=8` 时 `p = 5/8` 却非群；`p → 1` | 手推闭式 + 脚本核对 N=8..64，未进 Lean |
| K3 | `M(6) = 8`（V4 A3 猜想在 n=6 成立） | **证书脚本通过 + Lean 条件桥**：`scripts/kiro_m6_certificate.py`（5 元阈值函数恰 94,572 个 = 经典总数，最小 W≤1 = 43/64）；`MathlibEnv/Kiro/Capacity.lean` 的 `m6_eq_eight`（以证书结论为显式假设） |
| K4 | 稳定性问：`p ≥ 1−ε` 是否推出“离某个阿贝尔群同位表很近”？ | 研究问，未做；可能已有文献，未查 |

### K1：B2 秩方向之一（`MathlibEnv/Kiro/RankComm.lean`）

```lean
theorem rankN_implies_comm (L : Latin N) (h : HasRankAtMost L N) : commCount L = N ^ 4
theorem rank_gt_of_commCount_ne (L : Latin N) (hne : commCount L ≠ N ^ 4) :
    ∀ r, r ≤ N → ¬ HasRankAtMost L r
theorem rankN_implies_abelianIsotope (hN : 0 < N) (L : Latin N) (h : HasRankAtMost L N) :
    IsAbelianIsotope L
theorem d8_rank_gt_eight : ∀ r, r ≤ 8 → ¬ HasRankAtMost exD8Latin r
theorem s3_rank_gt_six : ∀ r, r ≤ 6 → ¬ HasRankAtMost (Latin.ofGroup 6 (Equiv.Perm (Fin 3)) exS3Equiv) r
```

证明照题书 14 号 §B2 第 2 步：行切片是置换矩阵；`N` 项分解给 `M_x = W·diag(u(x))·V`；
可逆性迫使 `W`、`V`、对角因子可逆；`M_a M_b⁻¹ = W·diag(u(a)/u(b))·W⁻¹` 被同一个 `W` 同时对角化。
**仍缺另一方向** `p = 1 ⇒ R = N`（需要交换置换矩阵同时对角化或阿贝尔群特征表）。
题书的精确秩 11（D₈）与 9（S₃）仍依赖外部定理；这里只给无条件的 9 与 7。

### K2：5/8 间隙（`MathlibEnv/Kiro/GapSix.lean` + `scripts/kiro_latin_gap.py`）

经典 Gustafson（1973，外部）：非阿贝尔群的交换概率 `≤ 5/8`，D₈/Q₈ 取等。V5 的 `p(f)` 在群表上就是交换概率。
问题：去掉“群”的承诺，`p` 还有这个间隙吗？**没有。**

见证表 `L6`（行 = 输出序列）：

```
0 1 2 3 4 5
1 0 3 2 5 4
2 3 4 5 0 1
3 2 5 4 1 0
4 5 0 1 3 2
5 4 1 0 2 3
```

* `L6_commCount : commCount L6 = 912`（内核逐个检查 1,296 个四元组），`p = 19/27 ≈ 0.704`；
* `commCount_of_isGroupIsotope`：群表的任何独立重命名都有 `N³ ∣ commCount`（V5 的 C1 + 重命名不变）；
* `not_isGroupIsotope_L6`：`216 ∤ 912`，所以 `L6` 不是任何群表的重命名；
* `L6_rank_gt_six`：由 K1，`L6` 的精确复秩 `≥ 7`。

对调 F₂ᵏ 加法表一个 2×2 子方（N = 2ᵏ）的手推闭式，脚本对 N = 8, 16, 32, 64 与随机子方位置全部核对一致：

```
commCount = (N² − 4N + 8)² + 16N(N − 2) + 32N − 64
```

| N | p | 是否群同位 |
|---:|---|---|
| 8 | 5/8 | 否（与 D₈、Q₈ 的 p 相同） |
| 16 | 43/64 ≈ 0.672 | 否（pN = 43/4 不是整数） |
| 32 | 407/512 ≈ 0.795 | 否 |
| 64 | 3631/4096 ≈ 0.886 | 否 |

推导要点：未改动的行之间，相对变化是平移；涉及改动两行的相对变化是“平移 ∘ 一个 ⟨δ⟩-陪集上的对换”。
平移 `L_t` 与它交换当且仅当 `t ∈ {0, δ}`；两个“平移∘对换”交换当且仅当平移部分在 `G/⟨δ⟩` 中相同。
读法：p 只看“相对变化有多少对能交换”，它分不开“几乎是群”与“就是非阿贝尔群”。

### K3：V4 A3 在 n = 6 的上界（`scripts/kiro_ltf_level1.py`）

V4 已证 `a2_parseval_general`：任意立方体双射下，全体任务的一阶权重之和恒为 `n`。
每个可读任务是平衡严格 LTF，所以 `可读任务数 × c*(n) ≤ n`，`c*(n)` = 平衡严格 LTF 的最小一阶权重。
（平衡严格 LTF 必为奇函数、可去截距：若 `sign(w·z−θ)` 平衡且严格，则 `w·z` 在 `[0,θ]` 内无取值，故等于 `sign(w·z)`。）

整数权重穷举（权重 ≤ B，按对称性只取非负不减向量）：

| n | B | 最小 w₁ | 取到者 | ⌊n/c*⌋ | ⌊4n/3⌋ |
|---:|---:|---|---|---:|---:|
| 3 | 6 | 3/4 | (1,1,1) | 4 | 4 |
| 4 | 8 | 3/4 | (0,1,1,1) | 5 | 5 |
| 5 | 12 | 11/16 | (1,1,1,2,2) | 7 | 6 |
| 6 | 12 | 43/64 | (1,2,2,3,3,4) | 8 | 8 |
| 7 | 9 | 169/256 | (3,3,4,5,5,6,7) | 10 | 9 |
| 8 | 7 | 21/32 | (3,3,4,5,5,6,6,7) | 12 | 10 |

* n = 6：9 个任务需要总权重 `≥ 9 × 43/64 ≈ 6.05 > 6`，预算直接禁止。配合 V4 的 `a1_block_lower`（`M(6) ≥ 8`），
  **`M(6) = 8`**。证书（`scripts/kiro_m6_certificate.py`，约 7 秒）：6 元奇严格 LTF 与 5 元 LTF 一一对应，且
  `w1(g) = W^{≤1}(f)`；枚举到的 5 元阈值函数恰为经典总数 94,572（n = 1..4 同法核对 4/14/104/1882），最小值 43/64。
  Lean 侧 `MathlibEnv/Kiro/Capacity.lean`：`capacity_of_level1_lower`（V4 缺的条件容量引理）与 `m6_eq_eight`
  （以证书结论为显式假设 `hcert`；`hcert` 本身未在 Lean 里证明）。
* n = 5：预算只给 `M(5) ≤ 7`；V4 题书说的“排除 7 个”需要额外约束（两两正交、B1 乘积），且尚未认证。
* n = 7：预算允许 10 个任务，是第一个预算挡不住的待定规模。

## 2. 对 V5 文档的修正（改描述）

| 文件 | 修正 |
|---|---|
| `plan_v5/reports/PLAIN_HUMAN_SUMMARY_V5.md` §一、§二.4 | “证明同一交换率不能决定精确秩”改为条件结论：两个秩都来自外部定理，Lean 只有 `60 < 61` |
| `plan_v5/reports/PLAIN_HUMAN_SUMMARY_V5.md` §三 N | 注明 `Protocol` 直接以正规形为定义，`normal_form` 未机检 |
| `plan_v5/PROGRESS_V5.md` §3.2 Ω4.3-N 行 | “同侧展平 已证”改为 PARTIAL（按定义）；`oneRound_subset_any` 结论是 `True` |
| `plan_v5/PROGRESS_V5.md` §5 第 9 条 | 列出不含秩/张量内容的计数条目（纯算术与公理结构投影） |
| `HANDOFF.md` 顶部 | 过期提示改为指向 `plan_v5/00_START_HERE_V5.md` 与各轮验收记录 |

## 3. 边界

* K2′、K2″、K3 的数值来自脚本，不是 Lean 结论。
* Gustafson 的 5/8 是外部定理；本工程没有机检“所有非阿贝尔群 p ≤ 5/8”。
* K3 的最小值表是限定权重范围内的穷举，不是全部 LTF 的证书。
