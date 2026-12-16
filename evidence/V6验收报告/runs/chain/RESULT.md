# V6 包 `chain` 结果（题 L1–L2、L10）

> 负责人：`chain` 子代理。工作根 `<build-workspace>`；独占交付 `mathlib_env/MathlibEnv/V6/Chain.lean` + `plan_v6/runs/chain/`。
> 日期：2026-12-13（L1–L2、L10）；**2026-12-14 追加 L1b（§3b，NEW）**。**未改入口 `MathlibEnv/V6.lean`、未改他人文件、未跑 `lake build`、未做 Git、未装包。**

## 0　一句话结论

**同两批、同步长，更新次序能把一阶梯度张成空间之外的方向写进参数**：`L_A=(x−1)²/2`、
`L_B=(y+xz−1)²/2` 从原点出发，先 A 后 B 得 `(η,η,η²)`，先 B 后 A 得 `(η,η,0)`——旧坐标
`x,y` 完全相同，第三坐标差恰为 `η²`，它来自 `∇²L_B` 沿 A 步的 Hessian–向量积
（`∂²L_B/∂z∂x(0)=−1`）。同网络上数值复算：tanh/relu 的 `‖AB−BA‖` 随 η 减半按 **4.0**
缩放，`(AB−BA)/η²` 与独立中心差分交换子的相对差 `9.1e-2 → 4.5e-2 → 2.2e-2`（≈ 一阶收敛），
**公式 `η²(DB·A−DA·B)` 得到数值确认**；而线性读出器上 parity 对比恒为 0（`‖∇L_B‖≈1e-16`），
两种次序**逐位相同**——差异消失在表示里，不是消失在次序里。

**L1b（NEW，§3b）**：几何 → bit 的桥。抽象 Fano 桥
`I(Y;Z) ≥ H(Y) - h₂(q) - q·log₂(|Y|-1)`（`Pe ≤ q ≤ 1-1/|Y|`）**完整形式化**（bit 单位，
截断单调性用"以 q 为比较分布"的 Gibbs 界实现，不需对 `H₂` 求导）；最近样本解码的
**Pr[错误] ≤ Pr[2‖ξ‖ ≥ m(X)]** 在有限模型上**完整形式化**（只用三角不等式，无测度论）；
组装 `l1b_info_lower`（`q = min(pn, 1-1/|Y|)` 的截断）与 `l1b_nearest_info_lower`（诱导联合
分布）已证。唯一外部步骤：真实观测 `Z ∈ ℝ^d` 上的 DPI `I(Y;Ŝ) ≤ I(Y;Z)`（纸面，见 §3b.4）。

---

## 1　Lean 交付与编译证据

| 项 | 值 |
|---|---|
| 文件 | `mathlib_env/MathlibEnv/V6/Chain.lean`（import `MathlibEnv.V6.Core` + `Mathlib.Data.Matrix.Mul` + `MathlibEnv.EntropyAlgebra` + `MathlibEnv.Track6a_ProductFano`；818 行） |
| 单文件检查 | `lake env lean MathlibEnv/V6/Chain.lean` → **退出码 0**（最终日志 `runs/chain/build_l1b5.log`） |
| public 定理数 | **39 条 `theorem`** + 15 `def`（含 1 个 `noncomputable`）+ 2 `abbrev` + 1 `structure` |
| 公理 | `#print axioms`：全部只依赖 `propext, Classical.choice, Quot.sound`（日志 `runs/chain/axioms.log` 与 `axioms_l1b.log`） |
| 禁用词 | 文件内无 `sorry/admit/axiom/native_decide/unsafe/implemented_by/extern`（含注释） |
| `#check` | 全量输出见 `runs/chain/checks_clean.log`（由 `draft/ChainChecks.lean` 编译得到，退出码 0） |

**表示约定**（影响怎么读定理）：2×2 矩阵按行主序存为 `Mat2 := (ℝ×ℝ)×(ℝ×ℝ)`，`act2` 是
矩阵乘列向量，`act2T` 是转置乘向量；`sq2 p = p₁²+p₂²`；`P3 := ℝ×ℝ×ℝ`。L1 的
`diag(a,1)` 就是矩阵 `[[a,0],[0,1]]` 的**作用**（`diagM2 a 1`），不是函数约定。

---

## 2　逐题状态（原始量词）

| 题 | 状态 | 定理（全名见 §3） | 原始量词 |
|---|---|---|---|
| **L1a 逐层下界 + 合成增益精确值** | **已证** | `l1_layer_bound_sharp` | `∀ a : ℝ, 0<a → a<1 →`（下列 7 项合取，全部 `∀ p : ℝ×ℝ`）：①`a²‖p‖² ≤ ‖diag(a,1)p‖²` ②`a²‖p‖² ≤ ‖diag(1,a)p‖²` ③`(a·a)²‖p‖² ≤ ‖diag(1,a)diag(a,1)p‖²` ④`‖diag(1,a)diag(a,1)p‖² = a²‖p‖²` ⑤`‖diag(a,1)diag(a,1)p‖² = a⁴p₁²+p₂²` ⑥`‖diag(a,1)²(1,0)‖² = (a·a)²` ⑦`(a·a)² < a²` |
| L1a 辅助：同单层奇异值 | 已证 | `l1_same_singular_values` | `∀ a p, ‖diag(a,1)p‖² = a²p₁²+p₂² ∧ ‖diag(1,a)p‖² = p₁²+a²p₂²` |
| **L1a 路径乘积 telescope** | **已证** | `l1a_path_product` | `∀ (d : ℕ→ℝ), (∀ ℓ, d ℓ ≠ 0) → ∀ L, d 0 · ∏_{ℓ<L} d(ℓ+1)/d(ℓ) = d L` |
| **L1a 已合并边恒零** | **已证** | `l1a_merged_stays_zero` | `∀ d c k, d k = 0 → (∀ ℓ, d(ℓ+1) = c ℓ · d ℓ) → ∀ ℓ, k ≤ ℓ → d ℓ = 0` |
| **L1b 抽象 Fano 桥** | **已证（NEW）** | `l1b_fano_bridge` | `∀ {α β} [Fintype α] [Fintype β] [DecidableEq β] (p) (f) {q}, IsJointPMF p → 2 ≤ |β| → 0 ≤ q → q ≤ 1-1/|β| → errProb p f ≤ q → H(Y) - h₂(q) - q·log₂(|β|-1) ≤ I(Y;观测)`（bit） |
| **L1b 最近样本解码** | **已证（NEW，有限模型）** | `l1b_nearest_sample`（=`_det` + `_prob`） | `∀ {Ω S β E} [Fintype Ω] [DecidableEq β] [NormedAddCommGroup E] … , (∀ ω, 2‖ξω‖ < m(Xω) → Yt(decω)=Yt(Xω)) ∧ Pr_pΩ[错误] ≤ Pr_pΩ[2‖ξ‖ ≥ m(X)]`（无测度论） |
| **L1b 组装（截断下界）** | **已证（NEW）**；DPI 为外部假设 | `l1b_info_lower`、`l1b_nearest_info_lower`、`decodedJoint(_isJointPMF/_margY/_errProb)` | `∀ p f pn, IsJointPMF p → 2 ≤ |β| → 0 ≤ pn → errProb p f ≤ pn → max{0, H(Y) - h₂(min(pn,1-1/|β|)) - min(pn,1-1/|β|)·log₂(|β|-1)} ≤ I(Y;观测)`；最近样本模型版见 §3b.3 |
| L1c 攻击（码本/先验） | **未做** | — | — |
| **L2a 伴随不变量（一般维数）** | **已证** | `l2_adjoint_invariant` | `∀ {n} (J : Matrix (Fin n) (Fin n) ℝ) (v g : Fin n→ℝ), (Jᵀ*ᵥg) ⬝ᵥ v = g ⬝ᵥ (J*ᵥv)` |
| **L2a 两层传递** | **已证** | `l2_adjoint_invariant_two_layer` | `∀ {n} J0 J1 v g, (J0ᵀ*ᵥ(J1ᵀ*ᵥg)) ⬝ᵥ v = g ⬝ᵥ (J1*ᵥ(J0*ᵥv))` |
| **L2a 2 层 2 维精确数值例** | **已证** | `l2_adjoint_two_layer_2d` / `_value` | `J0=[[1,2],[0,1]], J1=[[2,0],[1,3]], v=(3,2), g=(1,-1)`：两侧配对相等，且**两侧数值都 = 1**（非平凡） |
| **L2a 割线≠切向量（最小光滑反例）** | **已证** | `l2_secant_neq_tangent` | `(x²)(1)−(x²)(0) = 1 ≠ deriv(λx.x²)(0)·(1−0) = 0` |
| L2a 跨 ReLU 门最小反例 | **纸面**（手工：`relu(1)−relu(−1)=1` 而 `relu'(−1)·2=0`） | — | 约定：折点处不用单侧次梯度冒充导数 |
| L2a 积分雅可比割线传递 | **纸面**（未形式化） | — | 条件：单层在两端连线上绝对连续、沿线几乎处处可微 |
| **L2b 压力表（4 个小例）** | **已证** | `l2_x_sq_merges_endpoints_diff_deriv`、`l2_x_cube_same_endpoints_diff_deriv` | `x²` 在 ±1 同值但导数 ±2 非零；`x` vs `x³` 在 ±1 同值、导数 1 vs 3 |
| L2b 其余算子（tanh/GELU/softmax/LayerNorm/attention/量化） | **未做** | — | — |
| **L2c 前向同、梯度不同（图约定）** | **已证** | `l2_stopgrad_same_forward_diff_gradient` | `(∀x, idGraph.val x = stopGraph.val x) ∧ (stopGraph.bwd 1 = 0 ∧ deriv stopGraph.val 1 = 1) ∧ stopGraph.bwd 1 ≠ deriv stopGraph.val 1` |
| **L10 离散精确见证** | **已证** | `l10_order_witness` | `∀ η : ℝ, U_B(U_A(0,0,0)) = (η,η,η²) ∧ U_A(U_B(0,0,0)) = (η,η,0)`（对 η 的多项式恒等式） |
| **L10 旧坐标相同** | **已证** | `l10_same_old_coords` | `∀ η, x,y 两坐标两种次序终点相同` |
| **L10 η² 差与次序判别** | **已证** | `l10_third_coord_diff`、`l10_orders_differ_iff` | `∀ η, z_AB − z_BA = η²`；`∀ η, (AB终点 ≠ BA终点) ↔ η ≠ 0` |
| **L10 交换子 = Hessian 间隙** | **已证** | `l10_commutator_hessian_gap` + `l10_b_gradient_shift` + `l10_a_gradient_shift` | `∀ η, z_AB−z_BA = −η·(Δ∇L_B 沿 A 步) + η·(Δ∇L_A 沿 B 步)`；`(∇L_B(η,0,0)−∇L_B(0))_z = −η`（= Hessian–向量积，混合偏导 −1）；A 侧为 0 |
| **L10 挑战数值（同网络两监督）** | **有限数值**（NumPy CPU，见 §4） | 脚本 `l10_order_numerics.py` | 见 §4 原始表 |
| L10 "参数不交换但读出相同"反例 | **未做**（仍未找到；不在本轮优先） | — | — |

---

## 3　定理全名 + 完整类型（`#check` 原文，节选核心；全量见 `checks_clean.log`）

```
MathlibEnv.V6.Chain.l1_layer_bound_sharp (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
  (∀ (p : ℝ × ℝ),
      a ^ 2 * sq2 p ≤ sq2 (act2 (diagM2 a 1) p)) ∧
    (∀ (p : ℝ × ℝ),
        a ^ 2 * sq2 p ≤ sq2 (act2 (diagM2 1 a) p)) ∧
      (∀ (p : ℝ × ℝ),
          (a * a) ^ 2 * sq2 p ≤
            sq2 (act2 (diagM2 1 a) (act2 (diagM2 a 1) p))) ∧
        (∀ (p : ℝ × ℝ),
            sq2 (act2 (diagM2 1 a) (act2 (diagM2 a 1) p)) = a ^ 2 * sq2 p) ∧
          (∀ (p : ℝ × ℝ),
              sq2 (act2 (diagM2 a 1) (act2 (diagM2 a 1) p)) = a ^ 4 * p.1 ^ 2 + p.2 ^ 2) ∧
            sq2 (act2 (diagM2 a 1) (act2 (diagM2 a 1) (1, 0))) = (a * a) ^ 2 ∧
              (a * a) ^ 2 < a ^ 2

MathlibEnv.V6.Chain.l1a_path_product (d : ℕ → ℝ) (hd : ∀ (ℓ : ℕ), d ℓ ≠ 0) (L : ℕ) :
  d 0 * ∏ ℓ ∈ range L, d (ℓ + 1) / d ℓ = d L

MathlibEnv.V6.Chain.l1a_merged_stays_zero (d c : ℕ → ℝ) (k : ℕ) (hk : d k = 0)
  (hlin : ∀ (ℓ : ℕ), d (ℓ + 1) = c ℓ * d ℓ) (ℓ : ℕ) : k ≤ ℓ → d ℓ = 0

MathlibEnv.V6.Chain.l2_adjoint_invariant {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
  (v g : Fin n → ℝ) : Jᵀ *ᵥ g ⬝ᵥ v = g ⬝ᵥ J *ᵥ v

MathlibEnv.V6.Chain.l2_adjoint_invariant_two_layer {n : ℕ} (J0 J1 : Matrix (Fin n) (Fin n) ℝ)
  (v g : Fin n → ℝ) : J0ᵀ *ᵥ J1ᵀ *ᵥ g ⬝ᵥ v = g ⬝ᵥ J1 *ᵥ J0 *ᵥ v

MathlibEnv.V6.Chain.l2_adjoint_two_layer_2d_value :
  dot2 (act2T J0 (act2T J1 (1, -1))) (3, 2) = 1 ∧
    dot2 (1, -1) (act2 J1 (act2 J0 (3, 2))) = 1

MathlibEnv.V6.Chain.l2_secant_neq_tangent :
  (fun x => x ^ 2) 1 - (fun x => x ^ 2) 0 ≠ deriv (fun x => x ^ 2) 0 * (1 - 0)

MathlibEnv.V6.Chain.l2_x_cube_same_endpoints_diff_deriv :
  (1 ^ 3 = 1 ∧ (-1) ^ 3 = -1) ∧
    (deriv (fun x => x) 1 = 1 ∧ deriv (fun x => x ^ 3) 1 = 3) ∧
      deriv (fun x => x) (-1) = 1 ∧ deriv (fun x => x ^ 3) (-1) = 3

MathlibEnv.V6.Chain.l2_stopgrad_same_forward_diff_gradient :
  (∀ (x : ℝ), idGraph.val x = stopGraph.val x) ∧
    (stopGraph.bwd 1 = 0 ∧ deriv stopGraph.val 1 = 1) ∧
      stopGraph.bwd 1 ≠ deriv stopGraph.val 1

MathlibEnv.V6.Chain.l10_order_witness (η : ℝ) :
  UB η (UA η (0, 0, 0)) = (η, η, η ^ 2) ∧ UA η (UB η (0, 0, 0)) = (η, η, 0)

MathlibEnv.V6.Chain.l10_third_coord_diff (η : ℝ) :
  (UB η (UA η (0, 0, 0))).2.2 - (UA η (UB η (0, 0, 0))).2.2 = η ^ 2

MathlibEnv.V6.Chain.l10_commutator_hessian_gap (η : ℝ) :
  (UB η (UA η (0, 0, 0))).2.2 - (UA η (UB η (0, 0, 0))).2.2 =
    -(η * ((gradB (η, 0, 0)).2.2 - (gradB (0, 0, 0)).2.2)) +
      η * ((gradA (0, η, 0)).2.1 - (gradA (0, 0, 0)).2.1)

/- L1b（NEW）：完整签名见 §3b；以下为 #check 原文（缩写） -/
MathlibEnv.V6.Chain.l1b_fano_bridge {α β} [Fintype α] [Fintype β] [DecidableEq β]
  (p : α → β → ℝ) (hp : IsJointPMF p) (f : α → β) {q : ℝ} (hk : 2 ≤ Fintype.card β)
  (hq0 : 0 ≤ q) (hq1 : q ≤ 1 - 1 / ↑(Fintype.card β)) (hPe : errProb p f ≤ q) :
  entropy (margY p) - H2 q - q * Real.logb 2 ↑(Fintype.card β - 1) ≤ mutualInfo p

MathlibEnv.V6.Chain.l1b_nearest_sample_det … (hm : ∀ x x', Yt x' ≠ Yt x → m x ≤ dist (h x) (h x'))
  (hdec : ∀ ω x', dist (h (X ω) + ξ ω) (h (dec ω)) ≤ dist (h (X ω) + ξ ω) (h x')) (ω : Ω) :
  2 * ‖ξ ω‖ < m (X ω) → Yt (dec ω) = Yt (X ω)

MathlibEnv.V6.Chain.l1b_nearest_sample_prob … :
  (∑ ω, if Yt (dec ω) ≠ Yt (X ω) then pΩ ω else 0) ≤
    ∑ ω, if m (X ω) ≤ 2 * ‖ξ ω‖ then pΩ ω else 0

MathlibEnv.V6.Chain.l1b_nearest_sample … :
  (∀ ω, 2 * ‖ξ ω‖ < m (X ω) → Yt (dec ω) = Yt (X ω)) ∧
    (∑ ω, if Yt (dec ω) ≠ Yt (X ω) then pΩ ω else 0) ≤
      ∑ ω, if m (X ω) ≤ 2 * ‖ξ ω‖ then pΩ ω else 0

MathlibEnv.V6.Chain.l1b_info_lower {α β} [Fintype α] [Fintype β] [DecidableEq β]
  (p : α → β → ℝ) (hp : IsJointPMF p) (f : α → β) (pn : ℝ) (hk : 2 ≤ Fintype.card β)
  (hpn0 : 0 ≤ pn) (hpn : errProb p f ≤ pn) :
  max 0 (entropy (margY p) - H2 (min pn (1 - 1 / ↑(Fintype.card β))) -
    min pn (1 - 1 / ↑(Fintype.card β)) * Real.logb 2 ↑(Fintype.card β - 1)) ≤ mutualInfo p

MathlibEnv.V6.Chain.decodedJoint … : S → β → ℝ
MathlibEnv.V6.Chain.decodedJoint_isJointPMF … : IsJointPMF (decodedJoint pΩ X dec Yt)
MathlibEnv.V6.Chain.decodedJoint_margY … :
  margY (decodedJoint pΩ X dec Yt) y = ∑ ω, if Yt (X ω) = y then pΩ ω else 0
MathlibEnv.V6.Chain.decodedJoint_errProb … :
  errProb (decodedJoint pΩ X dec Yt) Yt = ∑ ω, if Yt (dec ω) ≠ Yt (X ω) then pΩ ω else 0

MathlibEnv.V6.Chain.l1b_nearest_info_lower … :
  max 0 (entropy (margY (decodedJoint pΩ X dec Yt)) -
      H2 (min (∑ ω, if m (X ω) ≤ 2 * ‖ξ ω‖ then pΩ ω else 0) (1 - 1 / ↑(Fintype.card β))) -
    min (∑ ω, if m (X ω) ≤ 2 * ‖ξ ω‖ then pΩ ω else 0) (1 - 1 / ↑(Fintype.card β)) *
      Real.logb 2 ↑(Fintype.card β - 1)) ≤ mutualInfo (decodedJoint pΩ X dec Yt)
```
（`sq2 / act2 / diagM2 / dot2 / act2T / UB / UA / gradA / gradB` 均为本文件公开定义，
签名见 `checks_clean.log` 前段。）

### L1a 的"人话"读法（最值得写进报告的一条之一）

`diag(a,1)` 与 `diag(1,a)` 的单层奇异值**都是** `{a,1}`，逐层增益下界相乘给 `a²`
（平方形式 `a⁴`）。但两层合成是 `diag(a,a)`：**实际增益恒为 `a`**（平方 `a²`），比下界
`a²` 大 `1/a` 倍；把第二层换成**同向对齐** `diag(a,1)` 再乘，合成 `diag(a²,1)`，在
`p=(1,0)` 恰好取到 `a²`——界 sharp，且**同样单层谱可以因对齐方式差出 `a` 倍**。
所以"每层谱"不足以预测链的保留/压缩能力，必须看方向对齐（这正是 L1/L2 的分叉点）。

---

## 3b　L1b（NEW，2026-12-14）：几何 → bit 的桥

状态：**(1) 完整已证；(2) 完整已证（有限模型）；(3) 组装已证，唯一外部步骤是数据加工不等式
`I(Y;Ŝ) ≤ I(Y;Z)`（纸面，见 3b.4）。** 单位：**bit**（`entropy`/`condEntropy`/`mutualInfo`
都用 `Real.logb 2`，`H2` 是 `MathlibEnv.Track6a.H2`）。复用底座（均为仓库既有模块）：
`MathlibEnv.EntropyAlgebra`（`mutualInfo_eq_entropy_sub_cond`、`mutualInfo_nonneg`、
`jointEntropy` 分解、`entropy_le_log_card`）与 `MathlibEnv.Track6a_ProductFano`
（`errProb`、`condP`/`margP`、`condEntropy_eq_sum_entropy`、逐点 Gibbs
`entropy_condP_le_gibbs`、`condEntropy_eq_zero_of_errProb_zero`）。

### 3b.1 `l1b_fano_bridge`（抽象 Fano 步，完整证明）

原始量词（`#check` 原文）：
```
∀ {α β} [Fintype α] [Fintype β] [DecidableEq β] (p : α → β → ℝ), IsJointPMF p →
  ∀ (f : α → β) {q : ℝ}, 2 ≤ Fintype.card β → 0 ≤ q →
    q ≤ 1 - 1/(Fintype.card β : ℝ) → errProb p f ≤ q →
      entropy (margY p) - H2 q - q * logb 2 (|β|-1 : ℕ → ℝ) ≤ mutualInfo p
```
证明：条件熵按条件分布展开；对每个观测 `x` 用比较分布
`r(y) = (y = f x ? 1-q : q/(|β|-1))` 作逐点 Gibbs 比较（它是概率分布，因
`(1-q)+(|β|-1)·q/(|β|-1)=1`）；求和只需 `∑_x p_X(x)·p(f x | x) = 1 - Pe`，最后是标量不等式
`(q - Pe)·log₂((1-q)(|β|-1)/q) ≥ 0`（`q ≤ 1-1/|β|` 给出对数自变量 ≥ 1）。
**"截断区间单调性"即此实现**：等价于 `H₂(t)+t·log₂(|β|-1)` 在 `[0,1-1/|β|]` 上单调递增，
但完全不需要对 `H₂` 求导。`q = 0` 时 `Pe = 0`、条件熵 = 0，单独处理。

### 3b.2 `l1b_nearest_sample`（最近样本解码，完整证明，有限模型）

模型：有限概率空间 `Ω`（`pΩ : IsPMF`），样本集 `S`，表征 `h : S → E`
（`E` 为**任意** `NormedAddCommGroup`，即任意范数，涵盖 `ℓ²`），噪声 `ξ : Ω → E`，
观测 `Z ω = h (X ω) + ξ ω`，标签 `Yt : S → β`，`m : S → ℝ` 满足
`hm : Yt x' ≠ Yt x → m x ≤ ‖h x - h x'‖`（"到最近异类表征距离"的下界），
`dec : Ω → S` 为最近样本解码（`hdec`：`Z ω` 到 `h (dec ω)` 的距离 ≤ 到任何 `h x'` 的距离）。
结论：
```
(∀ ω, 2‖ξ ω‖ < m (X ω) → Yt (dec ω) = Yt (X ω))
∧ (∑ ω, [Yt(decω) ≠ Yt(Xω)]·pΩ ω) ≤ ∑ ω, [m(Xω) ≤ 2‖ξω‖]·pΩ ω
```
即 **Pr[解码错误] ≤ Pr[2‖ξ‖ ≥ m(X)]**。证明只用三角不等式：若解到异类，则
`m(Xω) ≤ ‖h(Xω)-h(decω)‖ ≤ ‖ξω‖ + ‖ξω‖ = 2‖ξω‖`，矛盾；计数部分逐点比较
（错误事件 ⊆ 噪声事件，权重非负）。**不需要任何测度论/可测性/连续性假设**（一切有限）。

### 3b.3 组装（`l1b_info_lower` + `l1b_nearest_info_lower`，已证）

* `l1b_info_lower`：对任意联合分布 `p`、解码器 `f`、上界 `pn ≥ 0` 且 `errProb p f ≤ pn`，
  `max{0, H(Y) - h₂(q) - q·log₂(|β|-1)} ≤ I(Y;观测)`，`q = min(pn, 1-1/|β|)`。
  两段证明：若 `Pe ≤ 1-1/|β|` 则 `Pe ≤ q`，用 Fano 桥；否则必有 `pn > 1-1/|β|`（因 `Pe ≤ pn`），
  于是 `q = 1-1/|β|`，右端 `= H(Y) - log₂|β| ≤ 0`（`entropy_le_log_card`），故
  `max{0,·} = 0 ≤ I`。这就是题书的 `q = min(p, 1-1/|Y|)` 截断。
* `l1b_nearest_info_lower`：把 3b.2 的模型诱导成联合分布
  `decodedJoint pΩ X dec Yt : S → β → ℝ`（观测 = 解码出的样本索引 `dec ω`，标签 = `Yt (X ω)`），
  并证明 `errProb (decodedJoint …) Yt = ∑ ω [Yt(decω) ≠ Yt(Xω)]·pΩ ω`
  （`decodedJoint_errProb`）；于是 `errProb ≤ pn := ∑ ω [m(Xω) ≤ 2‖ξω‖]·pΩ ω`，代入
  `l1b_info_lower` 得到最终下界。`decodedJoint_margY` 表明 `H(Y)` 就是真实标签分布
  `Yt ∘ X` 的熵。

### 3b.4 外部假设 / PARTIAL（如实记账）

1. **数据加工不等式（纸面，未形式化）**：题书 `I(Y;Z)` 中 `Z = h(X)+ξ` 取值于 `ℝ^d`，
   本仓库只有**有限字母表**的 Shannon 熵（无微分熵/一般空间条件熵）。已形式化的是
   `I(Y;Ŝ)`，`Ŝ = dec(X,ξ)` 是 `Z` 的有限值函数（解码出的样本索引）。由 DPI
   `I(Y;Ŝ) ≤ I(Y;Z)`（`Ŝ` 是 `Z` 的函数）得题书结论——这一步是**外部假设**。
2. `m(x)` 以**给定函数**出现（`hm` 假设它是异类距离下界），未构造成
   `min_{Yt x' ≠ Yt x} ‖h x - h x'‖`（可用 `Finset.min'` 构造，本包未做）。
3. 最近样本解码器 `dec` 的**存在性**（有限集 argmin）未构造，只以 `hdec` 假设其最近性。
4. 噪声模型是有限概率空间（`Ω` 有限、`pΩ : IsPMF`）；连续噪声分布 `ξ` 的版本需要测度论，
   未做（这正是选择有限模型的原因：把可测性/连续性完全绕开）。

---

## 4　L10 数值复算（NumPy CPU、float64、无 torch、固定种子）

* 脚本：`plan_v6/runs/chain/l10_order_numerics.py`；原始表：`l10_order_raw.csv`、`l10_order_raw.json`；
  终端输出存档：`l10_order_out.txt`。
* 网络与 `dl_train.py` 完全同构（width=12、每单元 5 参数、`DESIGN=[X,1]`、`PROBES` 四个 Walsh 对比）。
  两种语义监督：`L_A=½‖y_{0:3}−GOAL‖²`（旧任务）、`L_B=½(y_3−1)²`（parity）；梯度用解析 Jacobian。
* 起点：`random = N(0,0.45²)`（两边梯度都非零）与 `pretrained`（dl_train.py 同款 120 步拟旧任务，
  `∇L_A≈0` 的退化情形）；种子 **17,18,19**；激活 **linear, tanh, relu**；η ∈ **{0.1, 0.05, 0.025}**。
* 参照流：组合流 `dθ/dt=−(∇A+∇B)` 的 RK4（4000 子步）。
* 方案（总步长都是 η，记梯度次数）：`AB`(2)、`BA`(2)、`SYNC`(2)、`SYM`=欧拉子流对称半步(3)、
  `SYM2`=RK2 中点子流对称半步(6)。

### 4.1 参数空间顺序差 `‖AB−BA‖` 的 η 比值（种子中位数；二次缩放 ≈ 4）

| 激活 | 起点 | η=0.1→0.05 | 0.05→0.025 |
|---|---|---|---|
| tanh | random | **3.960** | **3.982** |
| tanh | pretrained | 4.002 | 4.001 |
| relu | random | **3.996** | **3.998** |
| relu | pretrained | 4.018 | 4.009 |
| linear | random | 8.542（分母≈0） | nan（`‖AB−BA‖=0`） |
| linear | pretrained | 0 = 0 | 0 = 0 |

补充：`linear` 的 `‖∇L_B‖ = 1.05e-16`（parity 对比恒 0 ⇒ 新任务梯度恒零），AB/BA/SYNC
**逐位相同**（差 `1.1e-17 ~ 0`），`parity_delta ≈ ±7e-17`。**这是"差异先消失在表示里"的网络级见证。**

### 4.2 交换子验证：`(AB−BA)/η²` 对独立中心差分 `D∇L_B·∇L_A − D∇L_A·∇L_B`

| 激活 | 起点 | η=0.1 | 0.05 | 0.025 | 相对差 |
|---|---|---|---|---|---|
| tanh | random | obs 0.49244 | 0.49747 | 0.49974 | **9.08e-2 → 4.51e-2 → 2.24e-2** |
| tanh | pretrained | 0.13355 | 0.13371 | 0.13379 | 9.67e-3 → 4.83e-3 → 2.41e-3 |
| relu | pretrained | 0.25403 | 0.25292 | 0.25237 | 1.72e-2 → 8.60e-3 → 4.30e-3 |
| relu | random | 1.11256 | 0.35643 | 0.28419 | 2.92（η=0.1 有门切换）→ 4.9e-3 → 2.5e-3 |

相对差**随 η 一阶下降**（约减半），即 `(AB−BA)/η² → DB·A − DA·B`：L10 的
`η²(DB·A−DA·B)+O(η³)` 在真实网络上被数值确认。`relu` 在 η=0.1 时相对差 2.92，是
**门切换**（该步内 ReLU mask 变化）破坏局部光滑性，最小 η 恢复到 2.5e-3。

### 4.3 终点误差 vs 组合流（种子中位数；二次≈4，三次≈8）

| 激活/起点 | AB | BA | SYNC | SYM(欧拉子流,3 次) | SYM2(RK2 子流,6 次) |
|---|---|---|---|---|---|
| tanh/random | 3.816, 3.903 | 3.806, 3.898 | 3.810, 3.900 | 3.641, 3.813 | **7.175, 7.555** |
| tanh/pretrained | 3.911, 3.954 | 4.063, 4.033 | 3.911, 3.954 | 3.981, 3.991 | **7.404, 7.705** |
| relu/pretrained | 3.914, 3.956 | 4.070, 4.036 | 3.914, 3.956 | 3.949, 3.968 | **7.485, 7.747** |
| linear/random | 3.485, 3.700 | 3.485, 3.700 | 3.485, 3.700 | 2.977, 3.430 | 5.937, 6.747 |

诚实记账：**"对称半步"本身不自动换来阶数**——若子流仍用单步 Euler（SYM，3 次梯度），
误差还是 η²（比值 ≈4）；只有把每段子流积到二阶（SYM2，6 次梯度）才呈现 η³（比值 7.2→7.8
趋于 8）。"对称方法多一次计算必须记账"在这里是 3 次 vs 6 次梯度、以及阶数是否真的提升。

### 4.4 原始示例行（`tanh, seed 17, random, η=0.05`，行序：err_vs_flow / order_diff / parity_delta / old_drift）

| 方案 | err_vs_flow | ‖AB−BA‖ | parity Δ | 旧对比漂移 |
|---|---|---|---|---|
| AB | 5.660e-3 | 1.2437e-3 | 5.3389e-3 | 0.14436 |
| BA | 5.679e-3 | 1.2437e-3 | 5.3860e-3 | 0.14429 |
| SYNC | 5.741e-3 | 1.2437e-3 | 5.3488e-3 | 0.14445 |
| SYM | 2.709e-3 | 1.2437e-3 | 5.2894e-3 | 0.14037 |
| SYM2 | **5.888e-5** | 1.2437e-3 | 5.2050e-3 | 0.13666 |

（同一步长下，`AB` 与 `BA` 的终点差 1.24e-3；`SYM2` 把终点误差压到 5.9e-5，
代价是 6 次梯度而不是 2 次。）

---

## 5　重放命令（PowerShell，工作根 `<build-workspace>`）

```powershell
$env:PATH = "<lean-bin>;$env:PATH"
Set-Location lean
lake env lean MathlibEnv/V6/Chain.lean          # 期望退出码 0；最终日志 build_l1b5.log
# #check 全量（draft/ChainChecks.lean = Chain.lean + 全部 #check 行，含 L1b 的 10 条）：
lake env lean ..\plan_v6\runs\chain\draft\ChainChecks.lean
# 公理检查（draft/ChainAxioms.lean = Chain.lean + #print axioms 行，含 L1b 四条主定理）：
lake env lean ..\plan_v6\runs\chain\draft\ChainAxioms.lean

Set-Location <build-workspace>
$env:PYTHONUTF8 = "1"
$env:OPENBLAS_NUM_THREADS = "1"; $env:OMP_NUM_THREADS = "1"; $env:MKL_NUM_THREADS = "1"
python -B plan_v6\runs\chain\l10_order_numerics.py   # 重生成 l10_order_raw.csv/.json 与终端表
```

## 6　未完成 / 阻塞 / 风险（如实记账）

1. **L1b** 已于 2026-12-14 补齐（§3b）：(1) 抽象 Fano 桥、(2) 最近样本解码（有限模型）、
   (3) 组装**全部已证**；剩余的是 **DPI 外部假设**（真实 `Z ∈ ℝ^d` 上的互信息，仓库无一般空间熵）
   以及 `m(x)`/最近解码器存在性的构造（可做但未做，见 §3b.4）。**L1c（攻击）仍未做**。
2. **L2b 压力表只做了 4 个小例**（x, x², x³, stopgrad）；tanh/GELU/softmax/LayerNorm/
   attention/量化等未做。**ReLU 跨门最小反例、积分雅可比割线传递**仍是纸面推导（未形式化）。
3. **L10"参数不交换但读出完全相同"的反例未找到**：本轮只证明/量测了"次序能写出新方向"。
   未找到的遍历范围：解析侧只试了 `(x,y,z)` 上两三个多项式损失；数值侧只试了三种激活
   × 两个起点 × 三种 η × 三个种子，未做系统性搜索，故不能声称不存在。
4. 数值的"参照流"是 RK4 近似（4000 子步，步内误差 ~1e-12，远小于被测误差）；
   "对称半步"的阶数依赖子流精度（见 §4.3）；`relu` 在 η=0.1 的大步有门切换，比值表里
   已标注非光滑噪声。
5. `Chain.lean` 额外 `import Mathlib.Data.Matrix.Mul`（`Core` 未导出 `dotProduct`）；
   集成时若主代理要求"只 import Core"，可把 3 条 L2 一般维数定理改为 `Fin n → ℝ` 求和写法
   （等价，工作量约 15 分钟）。
6. 未改入口 `MathlibEnv/V6.lean`（按派工由主代理写）；`runs/chain/draft/` 只放可编译的
   `#check`/`#print axioms` 副本，未放失败的 `.lean`。

## 7　文件清单（本包独占写入）

```
mathlib_env/MathlibEnv/V6/Chain.lean             # 39 定理（含 L1b 9 条），退出码 0
plan_v6/runs/chain/RESULT.md                     # 本文件
plan_v6/runs/chain/l10_order_numerics.py         # 数值脚本（NumPy，固定种子）
plan_v6/runs/chain/l10_order_raw.csv             # 原始表 17 列 × 270 行（3 激活×3 种子×2 起点×3 η×5 方案）
plan_v6/runs/chain/l10_order_raw.json
plan_v6/runs/chain/l10_order_out.txt             # 终端输出存档（含比值表）
plan_v6/runs/chain/build_l1b5.log                # L1b 最终编译日志（退出码 0）
plan_v6/runs/chain/build_final.log               # L1–L2/L10 编译日志（退出码 0）
plan_v6/runs/chain/build_l1b1..4.log             # L1b 中间迭代日志
plan_v6/runs/chain/probe_l1b.log probe_l1b2.log  # 复用 API 的 #check 探针
plan_v6/runs/chain/axioms.log axioms_l1b.log     # #print axioms（仅 propext/choice/Quot.sound）
plan_v6/runs/chain/checks.log / checks_clean.log # #check 全量（186 行）
plan_v6/runs/chain/build1.log build2.log build3.log  # 早期中间迭代日志
plan_v6/runs/chain/draft/ChainChecks.lean        # Chain.lean + #check
plan_v6/runs/chain/draft/ChainAxioms.lean        # Chain.lean + #print axioms
plan_v6/runs/chain/draft/ProbeL1b.lean ProbeL1b2.lean  # API 探针（可编译）
```
