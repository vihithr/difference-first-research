/-
# MathlibEnv.V6R23.Joint

P0-A 联合读出主定理（PLAN §A.1–A.2）。

对任意 `Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)`，令
`f_j(x) = sgn (jointBit Φ j x)`、`H = ∑_j highEnergy f_j`。本文件交付：

* `MathlibEnv.V6R23.joint_high_gt_five_sixteenths : (5 : ℚ)/16 < H`；
* `MathlibEnv.V6R23.joint_J2_strict_gap : J2Joint 187 255 (jointBit Φ) < 206843/1024`；
* `MathlibEnv.V6R23.joint_J2_lt_202 : J2Joint 187 255 (jointBit Φ) < 202`（推论）。

依赖：`MathlibEnv.V6R23.Moment`（主分析结论 `Moment.highEnergy_gt`）、
`MathlibEnv.V6R22.ReadoutJoint`（`highEnergy`、`sgn`、`jointBit`、`J2Joint`、`J2Joint_eq`）。
-/
import MathlibEnv.V6R23.Moment

set_option linter.unusedSectionVars false

open Finset
open scoped BigOperators

namespace MathlibEnv.V6R23

open MathlibEnv.V6R22
open MathlibEnv.V6R22.ReadoutJoint

/-- 任意 187 位联合双射的总高阶能量严格大于 `5/16`。 -/
theorem joint_high_gt_five_sixteenths
    (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) :
    (5 : ℚ) / 16 <
      ∑ j : Fin 255,
        ReadoutJoint.highEnergy (fun x => ReadoutJoint.sgn (ReadoutJoint.jointBit Φ j x)) := by
  change (5 : ℚ) / 16 < Moment.H Φ
  exact Moment.highEnergy_gt Φ

/-- 任意 187 位联合双射的 `J_2` 严格低于 `202 − 5/1024 = 206843/1024`。 -/
theorem joint_J2_strict_gap
    (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) :
    ReadoutJoint.J2Joint 187 255 (ReadoutJoint.jointBit Φ) < 206843 / 1024 := by
  have hH : (5 : ℚ) / 16 <
      ∑ j : Fin 255,
        ReadoutJoint.highEnergy (fun x => ReadoutJoint.sgn (ReadoutJoint.jointBit Φ j x)) :=
    joint_high_gt_five_sixteenths Φ
  rw [J2Joint_eq (f := ReadoutJoint.jointBit Φ)]
  have h2 : (7 : ℚ) + 49 / 64 * (255 - (5 / 16)) = 206843 / 1024 := by norm_num
  nlinarith [hH]

/-- 推论：任意 187 位联合双射的 `J_2` 严格低于 `202`（由 `206843 < 206848 = 202·1024`）。 -/
theorem joint_J2_lt_202
    (Φ : (Fin 187 → Bool) ≃ (Fin 17 → Fin 2048)) :
    ReadoutJoint.J2Joint 187 255 (ReadoutJoint.jointBit Φ) < 202 := by
  have h := joint_J2_strict_gap Φ
  have h2 : (206843 / 1024 : ℚ) < 202 := by norm_num
  linarith

end MathlibEnv.V6R23
