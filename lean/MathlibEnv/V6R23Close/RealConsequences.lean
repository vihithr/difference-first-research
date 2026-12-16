/-
# MathlibEnv.V6R23Close.RealConsequences

本轮交付模块（独占）：把冻结基线的**真实机器**结论整理成可直接使用的
有理数与实数形态后果。

## 内容

* `JdPhi_two_eq_J2Joint`：一般联合双射下，二阶读出 `JdPhi Φ 2` 与 R22 联合读出
  `J2Joint 187 255 (jointBit Φ)` 逐字相同（同一归一化、同一坐标顺序）。
* `JdPhi_two_lt` / `JdPhi_two_lt_real`：二阶读出严格低于 `202 - 1/40`
  （`ExtraReview.sharpA` 的 `ℚ` 版与其 `ℝ` 像）。
* `JdPhi_jointCodePhi_two` / `JdPhi_jointCodePhi_three`：三元生成码联合双射
  `JointCode.jointCodePhi` 的联合读出精确值 `889/8` 与 `12943/64`。
* `JdPhi_jointCodePhi_three_real`：三阶读出值的实数像。
* `JdPhi_jointCodePhi_two_lt_three`：必须三阶（二阶严格低于三阶）。
* `JdPhi_jointCodePhi_three_eq_real_total` 及其实数像：
  三阶读出等于真实机器前 269 项总得分 `Profile.sum_lam_eq`。

依赖：`MathlibEnv.V6R23`（含 `ReadoutBridge`、`JointCode`）、
`MathlibEnv.V6R23Close.ExtraReview`。不修改任何冻结源码。
-/

import MathlibEnv.V6R23
import MathlibEnv.V6R23Close.ExtraReview

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R23Close.RealConsequences

open MathlibEnv.V6R22
open MathlibEnv.V6R22.ReadoutJoint
open MathlibEnv.V6R23

/-! ## 1. 一般联合双射：二阶读出与 R22 联合读出一致 -/

/-- 二阶读出 `JdPhi Φ 2` 就是 R22 的 `J2Joint 187 255 (jointBit Φ)`：
两处定义除 `lowEnergyD f 2 = lowEnergy f`（`rfl`）外完全一致。 -/
theorem JdPhi_two_eq_J2Joint
    (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) :
    ReadoutBridge.JdPhi Φ 2 = ReadoutJoint.J2Joint 187 255 (ReadoutJoint.jointBit Φ) := by
  unfold ReadoutBridge.JdPhi ReadoutJoint.J2Joint
  simp_rw [JointCode.lowEnergyD_two_eq_lowEnergy]

/-! ## 2. 二阶读出的严格上界（`202 - 1/40`） -/

/-- 二阶读出严格低于 `202 - 1/40`（`ℚ` 版，直接引用 `ExtraReview.sharpA`）。 -/
theorem JdPhi_two_lt (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) :
    ReadoutBridge.JdPhi Φ 2 < 202 - 1/40 := by
  rw [JdPhi_two_eq_J2Joint]
  exact _root_.ExtraReview.sharpA Φ

/-- 同一上界的实数像：`((JdPhi Φ 2 : ℚ) : ℝ) < 202 - 1/40`。 -/
theorem JdPhi_two_lt_real (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) :
    ((ReadoutBridge.JdPhi Φ 2 : ℚ) : ℝ) < 202 - 1/40 := by
  have h := JdPhi_two_lt Φ
  have h' : ((ReadoutBridge.JdPhi Φ 2 : ℚ) : ℝ) < ((202 - 1/40 : ℚ) : ℝ) := by
    exact_mod_cast h
  rwa [show ((202 - 1/40 : ℚ) : ℝ) = 202 - 1/40 by norm_num] at h'

/-! ## 3. 三元生成码联合双射的精确读出值 -/

/-- 三阶读出：`JdPhi jointCodePhi 3 = JdJoint 3 = 12943/64`。 -/
theorem JdPhi_jointCodePhi_three :
    ReadoutBridge.JdPhi JointCode.jointCodePhi 3 = 12943 / 64 := by
  rw [ReadoutBridge.JdPhi_jointCodePhi, JointCode.jointCode_J3_full]

/-- 二阶读出：`JdPhi jointCodePhi 2 = JdJoint 2 = 889/8`。 -/
theorem JdPhi_jointCodePhi_two :
    ReadoutBridge.JdPhi JointCode.jointCodePhi 2 = 889 / 8 := by
  rw [ReadoutBridge.JdPhi_jointCodePhi, JointCode.jointCode_J2.2]

/-- 三阶读出值的实数像。 -/
theorem JdPhi_jointCodePhi_three_real :
    ((ReadoutBridge.JdPhi JointCode.jointCodePhi 3 : ℚ) : ℝ) = 12943 / 64 := by
  rw [JdPhi_jointCodePhi_three]
  norm_num

/-- 必须三阶：`JdPhi jointCodePhi 2 < JdPhi jointCodePhi 3`（`889/8 < 12943/64`）。 -/
theorem JdPhi_jointCodePhi_two_lt_three :
    ReadoutBridge.JdPhi JointCode.jointCodePhi 2
      < ReadoutBridge.JdPhi JointCode.jointCodePhi 3 := by
  rw [JdPhi_jointCodePhi_two, JdPhi_jointCodePhi_three]
  norm_num

/-! ## 4. 与真实机器总得分的对齐 -/

/-- 三阶读出等于真实机器前 269 项总得分（`Profile.sum_lam_eq = 12943/64`）。 -/
theorem JdPhi_jointCodePhi_three_eq_real_total :
    ReadoutBridge.JdPhi JointCode.jointCodePhi 3
      = ∑ i ∈ Finset.range 269, ∑ q : Q,
          MathlibEnv.V6R22.pi q * Profile.g (i + 1) q ^ 2 := by
  rw [ReadoutBridge.JdPhi_jointCodePhi]
  exact ReadoutBridge.bridge_sum_eq_real_total 3 (by norm_num)

/-- 上述对齐的实数像：两侧作为 `ℚ` 值相等，其 `ℝ` 像也相等。 -/
theorem JdPhi_jointCodePhi_three_eq_real_total_real :
    ((ReadoutBridge.JdPhi JointCode.jointCodePhi 3 : ℚ) : ℝ)
      = ((∑ i ∈ Finset.range 269, ∑ q : Q,
          MathlibEnv.V6R22.pi q * Profile.g (i + 1) q ^ 2 : ℚ) : ℝ) := by
  rw [JdPhi_jointCodePhi_three_eq_real_total]

end MathlibEnv.V6R23Close.RealConsequences
