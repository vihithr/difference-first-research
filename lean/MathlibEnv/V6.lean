/-
# MathlibEnv.V6

V6 入口（由主代理独写）。显式 import 全部已交付的 V6 模块；未交付的不写。
单文件 `lake env lean` 退出码 0 + 包报告在 `plan_v6/runs/<包>/RESULT.md`。

* Core —— 冻结接口（iface_* 钉 + 切割模型）
* 17 号书：Cut/CutInverse（C1–C4）、LatinRepair/ShortWords（D4/D5）、Prediction/LocalTables（P1/P3）、
  Trade/AbelianRank（D1–D3/D6）、Capacity（A1/A4/A6）、Flatten（Ω2）、Dual/CutPrice（P2/C5）
* 18 号书：GradMoments（L5/L6）、SafeUpdate（L3/L4/L8）、Chain（L1/L2/L10）
* 19 号书：Probe（Q0）、RelativeLaw（Q7）、Summary（Q1–Q3）、Recovery（Q4–Q6）
-/
import MathlibEnv.V6.Core
import MathlibEnv.V6.Cut
import MathlibEnv.V6.CutInverse
import MathlibEnv.V6.LatinRepair
import MathlibEnv.V6.ShortWords
import MathlibEnv.V6.Prediction
import MathlibEnv.V6.LocalTables
import MathlibEnv.V6.Trade
import MathlibEnv.V6.AbelianRank
import MathlibEnv.V6.Capacity
import MathlibEnv.V6.Flatten
import MathlibEnv.V6.Dual
import MathlibEnv.V6.CutPrice
import MathlibEnv.V6.GradMoments
import MathlibEnv.V6.SafeUpdate
import MathlibEnv.V6.Chain
import MathlibEnv.V6.Probe
import MathlibEnv.V6.RelativeLaw
import MathlibEnv.V6.Summary
import MathlibEnv.V6.Recovery
import MathlibEnv.V6.Influence
