/-
# MathlibEnv.V6R23Close.SyncLimit

V6R23 终审收尾 E 分析组：把**静态高效率码本**（`SyncEfficiency.exists_efficient_block_strict`，
不含任何 `SyncBlockFamily` 假设）与机器端的 `SyncBlockFamily` / `SyncMachineLower` 接口拼成
**同步容量极限**。

## 出口

* `SyncEfficiency.good_blocks_of_all_family`：全称 `SyncBlockFamily` ⟹
  `MathlibEnv.V6R23.syncRateC_div_log_tendsto_of_good_blocks` 的 `hgood` 假设。
* `SyncLimit.syncRateC_div_log_tendsto_of_all_lower`：条件根——假设「每个满射码本都满足
  `SyncLower.SyncMachineLower`」，则 `syncRateC r / ln r → 2`。
  证明：`SyncLower.syncBlockFamily_all_of_lower` 把它化为全称 `SyncBlockFamily`，
  再由 `SyncEfficiency.good_blocks_of_all_family` 化为 `hgood`。
* `SyncLimit.syncRateC_div_log_tendsto`：**同一命题**，只依赖上述 `SyncMachineLower` 全称前提。
  这是主代理在机器组落盘无条件下界后唯一需要的形状：把那个定理填进 `hlow` 即可。
* 根命名空间同名条件别名（`MathlibEnv.V6R23Close.syncRateC_div_log_tendsto_of_all_lower`）
  便于审计直接引用；**根命名空间不占用** `syncRateC_div_log_tendsto` 这个名字，
  留待主代理接上无条件根（见文件末尾接线说明）。
* `SyncLimit.SyncCapacityTarget` + `syncRateC_div_log_tendsto_is_target`：把审计靶型写成
  定义，并机检「条件根产出的正是该靶型」，即 PLAN §4 的字面类型一致。
* `syncRateC_div_log_tendsto_type_check`：`example` 形状的复核。

**未闭合之处**（本文件不掩饰）：`SyncLower.SyncMachineLower` 本身仍未证——它是同机逐滞后下界
（见 `runs\R23\e\LOWER_STATUS.md` 与 `e\RESULT.md §5`）。因此本文件给出的是**条件根**，
不是无条件根。

依赖：`Mathlib`、`MathlibEnv.V6R23.SyncRate`（条件主定理）、`MathlibEnv.V6R23.SyncLower`
（`SyncMachineLower` → `SyncBlockFamily`）、`MathlibEnv.V6R23Close.SyncEfficiency`（静态存在性）。
无占位证明，无额外公理。
-/
import Mathlib
import MathlibEnv.V6R23.SyncRate
import MathlibEnv.V6R23.SyncLower
import MathlibEnv.V6R23Close.SyncEfficiency

open Finset Filter
open scoped BigOperators Topology

namespace MathlibEnv.V6R23Close

namespace SyncLimit

open MathlibEnv.V6R22 (blockW)
open MathlibEnv.V6R23 (syncRateC SyncBlockFamily)
open MathlibEnv.V6R23.SyncLower (SyncMachineLower)

/-- 审计靶型（PLAN §4 第 4 条）：同步码率按对数归一后收敛到 `2`。 -/
def SyncCapacityTarget : Prop :=
  Filter.Tendsto (fun r : ℕ => MathlibEnv.V6R23.syncRateC r / Real.log (r : ℝ))
    Filter.atTop (nhds (2 : ℝ))

/-- **条件根**：若每个满射码本都满足同机逐滞后下界 `SyncMachineLower`，
则 `syncRateC r / ln r → 2`。

证明链：`syncBlockFamily_all_of_lower`（全称 `SyncMachineLower` ⟹ 全称 `SyncBlockFamily`）
→ `SyncEfficiency.good_blocks_of_all_family`（⟹ `hgood`）
→ `MathlibEnv.V6R23.syncRateC_div_log_tendsto_of_good_blocks`（⟹ 极限）。 -/
theorem syncRateC_div_log_tendsto_of_all_lower
    (hlow : ∀ (n k : ℕ) (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) (_hk : 2 ≤ k),
      Function.Surjective f → SyncMachineLower hn f) :
    Filter.Tendsto (fun r : ℕ => MathlibEnv.V6R23.syncRateC r / Real.log (r : ℝ))
      Filter.atTop (nhds (2 : ℝ)) :=
  MathlibEnv.V6R23.syncRateC_div_log_tendsto_of_good_blocks
    (SyncEfficiency.good_blocks_of_all_family
      (MathlibEnv.V6R23.SyncLower.syncBlockFamily_all_of_lower hlow))

/-- **条件根（主代理接线用形状）**：与
`syncRateC_div_log_tendsto_of_all_lower` 同一命题、同一签名。
机器组的无条件下界落盘后，把它填进 `hlow` 即得无条件根。 -/
theorem syncRateC_div_log_tendsto
    (hlow : ∀ (n k : ℕ) (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) (_hk : 2 ≤ k),
      Function.Surjective f → SyncMachineLower hn f) :
    Filter.Tendsto (fun r : ℕ => MathlibEnv.V6R23.syncRateC r / Real.log (r : ℝ))
      Filter.atTop (nhds (2 : ℝ)) :=
  syncRateC_div_log_tendsto_of_all_lower hlow

/-- **直接从全称 `SyncBlockFamily` 出发的条件根**（若机器组直接交出全称块族接口而非
`SyncMachineLower`，用这条）：给 `hfam`，则 `syncRateC r / ln r → 2`。 -/
theorem syncRateC_div_log_tendsto_of_all_family
    (hfam : ∀ (n k : ℕ) (f : (Fin n → Bool) → Fin k),
      1 ≤ n → 2 ≤ k → Function.Surjective f → SyncBlockFamily n k f) :
    Filter.Tendsto (fun r : ℕ => MathlibEnv.V6R23.syncRateC r / Real.log (r : ℝ))
      Filter.atTop (nhds (2 : ℝ)) :=
  MathlibEnv.V6R23.syncRateC_div_log_tendsto_of_good_blocks
    (SyncEfficiency.good_blocks_of_all_family hfam)

/-- 条件根产出的正是审计靶型（字面类型一致）。 -/
theorem syncRateC_div_log_tendsto_is_target
    (hlow : ∀ (n k : ℕ) (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) (_hk : 2 ≤ k),
      Function.Surjective f → SyncMachineLower hn f) :
    SyncCapacityTarget :=
  syncRateC_div_log_tendsto hlow

/-- **审计复核（PLAN §4 第 4 条的形状）**：把 `hlow` 换成机器组的无条件下界，
下面的 `example` 就是审计要求的无假设版本。 -/
example
    (hlow : ∀ (n k : ℕ) (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) (_hk : 2 ≤ k),
      Function.Surjective f → SyncMachineLower hn f) :
    Filter.Tendsto
      (fun r : ℕ => MathlibEnv.V6R23.syncRateC r / Real.log (r : ℝ))
      Filter.atTop (nhds (2 : ℝ)) :=
  syncRateC_div_log_tendsto hlow

end SyncLimit

/-! ## 根命名空间的条件别名（审计可直接引用） -/

open MathlibEnv.V6R23.SyncLower (SyncMachineLower) in
/-- 条件根（根命名空间别名）：只需 `SyncMachineLower` 的全称前提。 -/
theorem syncRateC_div_log_tendsto_of_all_lower
    (hlow : ∀ (n k : ℕ) (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) (_hk : 2 ≤ k),
      Function.Surjective f → SyncMachineLower hn f) :
    Filter.Tendsto (fun r : ℕ => MathlibEnv.V6R23.syncRateC r / Real.log (r : ℝ))
      Filter.atTop (nhds (2 : ℝ)) :=
  SyncLimit.syncRateC_div_log_tendsto_of_all_lower hlow

/-! ## 接线说明：无条件根

机器组（`MathlibEnv\V6R23Close\SyncLoss.lean`）若交出

`SyncLoss.syncMachineLower_all : ∀ (n k : ℕ) (f : (Fin n → Bool) → Fin k) (hn : 1 ≤ n) (hk : 2 ≤ k),
  Function.Surjective f → SyncMachineLower hn f`，

则无条件根（PLAN §4 要求的、无任何输入假设的出口）只需一行：

```lean
theorem syncRateC_div_log_tendsto :
    Filter.Tendsto (fun r : ℕ => MathlibEnv.V6R23.syncRateC r / Real.log (r : ℝ))
      Filter.atTop (nhds (2 : ℝ)) :=
  syncRateC_div_log_tendsto_of_all_lower (fun n k f hn hk hf =>
    MathlibEnv.V6R23Close.SyncLoss.syncMachineLower_all n k f hn hk hf)
```

本文件不声明该定理：`MathlibEnv/V6R23Close/SyncLoss.lean` 尚未存在
（该目录现有 `EnergyBound.lean`、`ExtraReview.lean`、`PathWeights.lean`），
若先声明会引用不存在的常量。**这个名字（根命名空间 `syncRateC_div_log_tendsto`）本文件不占用**，
留给主代理在机器组落盘后声明。 -/

end MathlibEnv.V6R23Close
