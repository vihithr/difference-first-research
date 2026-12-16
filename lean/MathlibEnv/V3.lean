/-
# `MathlibEnv.V3` — plan_v3 交付入口（8 大试验场 / 23 组定理）

本目录是 `plan_v3` 的独立隔离层，**零污染** `plan_v2` 的 17 个已封版模块。
复验方式（串行）：

```powershell
$env:PATH = "<lean-bin>;$env:PATH"
cd lean
lake build MathlibEnv.V3
python <build-workspace>/plan_v3\verify_v3.py --all
```

模块 ↔ 试验场对应：
* `Track1_DiffEdgeAlgebra`     — 差异边代数、次模性、超度量/容差、割度量 ℓ₁ 嵌入（V1.1–V1.4）
* `Track2_KernelWelch`         — Gram 核、Welch 界与紧例（V2.1–V2.3）
* `Track3_FDivergenceUnzip`    — 通用 f-散度、四标尺、可加性消融（V3.1–V3.3）
* `Track4_MarginalContextuality` — 局部-全局概率相变、超边盲区（V4.1–V4.2）
* `Track5_VInfoAndDualBoundary` — V-可用信息、VOI、dual-boundary（V5.1–V5.3）
* `Track6_TransductionCongruence` — 量化同余、缺损累积、编码伪影（V6.1–V6.3）
* `Track7_FiniteMDL`           — 有限 MDL 计数下界、翻译器不变性、NAND（V7.1–V7.3）
* `Track8_TransformChain`      — 变化链信息税、充分统计量、非交换性（V8.1–V8.2）
-/
import MathlibEnv.V3.Track1_DiffEdgeAlgebra
import MathlibEnv.V3.Track2_KernelWelch
import MathlibEnv.V3.Track3_FDivergenceUnzip
import MathlibEnv.V3.Track4_MarginalContextuality
import MathlibEnv.V3.Track5_VInfoAndDualBoundary
import MathlibEnv.V3.Track6_TransductionCongruence
import MathlibEnv.V3.Track7_FiniteMDL
import MathlibEnv.V3.Track8_TransformChain
