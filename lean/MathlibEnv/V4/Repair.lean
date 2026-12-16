/-
# MathlibEnv.V4.Repair

V4 纠错模块（`plan_v4` §P「V3 纠错与续证」）。

## 被否定的 V3 候选

V3 研究草稿 `A_structural_bridges.md` §B3/C2（`recon/STRATEGY_BRIEFS.md` 记为 `[A:317-322]`）
提出过如下「同余塔 / 商之商」候选：
若粗读数 `q₂` 由细读数 `q₁` 决定（`Function.FactorsThrough q₂ q₁`），且 `q₁` 是同余，
则 `q₂` 也是同余。该候选为 **假**：其证明草图把因子化方向反用成了
「粗读数相同 ⇒ 细读数相同」，而 `FactorsThrough` 只给出「细读数相同 ⇒ 粗读数相同」。

`p1_congruence_counterexample` 在 `Fin 3` 上给出显式反例：
`f : 0 ↦ 1 ↦ 2 ↦ 0`，细读数取 `id`，粗读数取 `q = (A, A, B)`（即 `0, 1 ↦ false`，`2 ↦ true`）。
细读数 `id` 是同余，粗读数 `q` 由 `id` 决定（`id` 是单射，`FactorsThrough q id` 恒成立）；
但 `0` 与 `1` 在 `q` 下相同，下一时刻读到的却是 `A` 与 `B`，故 `q` 不是同余。

**这一反例否定的是上述后续候选本身，不否定 V3 的单步商动力学定理**（单步跟随时机读数的
商结构仍然成立）。

## 修正后的正命题

`p1_congruence_quotient_iff` 是正确版本（商之商）：设 `q : X → B` 满射、
`q ∘ f = fbar ∘ q`、`h : B → C`，则
`Cong f (h ∘ q) ↔ Cong fbar h`。
不满射时只能要求结论在 `range q` 上有意义，见 `p1_congruence_quotient_iff_range`。

`p2_factors_trans` 给出静态因子化的传递性（对应原 C3 的静态层）。
动态同余的复合必须走 P1 的商条件，不能直接套静态传递性。
-/
import MathlibEnv.V4.Core

namespace MathlibEnv.V4

/-! ## P1. 同余不沿任意粗化自动下传 -/

/-- 三循环 `0 ↦ 1 ↦ 2 ↦ 0`。 -/
private def cyc3 : Fin 3 → Fin 3 := fun i => ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩

/-- 粗读数 `q₂ = (A, A, B)`，用 `Bool` 表示：`0, 1 ↦ false`，`2 ↦ true`。 -/
private def coarse3 : Fin 3 → Bool := fun i => decide (i = 2)

private theorem cyc3_zero : cyc3 0 = 1 := by decide

private theorem cyc3_one : cyc3 1 = 2 := by decide

private theorem cyc3_two : cyc3 2 = 0 := by decide

/-- **反例**：细读数 `id` 是同余、粗读数由细读数决定，但粗读数不是同余。

这是对 `A_structural_bridges.md` §B3/C2「同余塔」候选的否定。
注意 `Function.FactorsThrough q id` 恒成立，因为 `id` 是单射。 -/
theorem p1_congruence_counterexample :
    ∃ (f : Fin 3 → Fin 3) (q : Fin 3 → Bool),
      Cong f id ∧ Function.FactorsThrough q id ∧ ¬ Cong f q := by
  refine ⟨cyc3, coarse3, ?_, ?_, ?_⟩
  · -- `Cong f id`：`id` 下的相等就是点的相等。
    intro x x' h
    simpa using congrArg cyc3 h
  · -- `q` 由 `id` 决定：`id` 是单射，逐点相等即处处相等。
    intro a b hab
    simpa using congrArg coarse3 hab
  · -- 但 `q` 不是同余：`q 0 = q 1` 而 `q (f 0) = false ≠ true = q (f 1)`。
    intro hc
    have hq : coarse3 0 = coarse3 1 := by decide
    have hne : coarse3 (cyc3 0) ≠ coarse3 (cyc3 1) := by
      rw [cyc3_zero, cyc3_one]
      decide
    exact hne (hc 0 1 hq)

/-- **修正后的商之商定理**：若 `q` 满射且与 `f` 在商上交换，则 `f` 保持
`h ∘ q` 的纤维，当且仅当商映射 `fbar` 保持 `h` 的纤维。

这是 P1 的正命题（plan_v4 §P1）；(⇒) 方向用满射性把 `B` 中元素提升为 `X` 中代表元。 -/
theorem p1_congruence_quotient_iff {X B C : Type*}
    (q : X → B) (f : X → X) (fbar : B → B) (h : B → C)
    (hs : Function.Surjective q) (hd : ∀ x, q (f x) = fbar (q x)) :
    Cong f (h ∘ q) ↔ Cong fbar h := by
  constructor
  · intro hc b b' hbb
    obtain ⟨x, rfl⟩ := hs b
    obtain ⟨x', rfl⟩ := hs b'
    have h1 : h (q (f x)) = h (q (f x')) := hc x x' hbb
    rwa [hd x, hd x'] at h1
  · intro hc x x' hq
    show h (q (f x)) = h (q (f x'))
    rw [hd x, hd x']
    exact hc (q x) (q x') hq

/-- 不满射的 range 版本：只在 `range q` 上比较 `h` 的值。
这里 `fbar` 在 `q` 的像之外可以任意取，但结论只约束像内的点对。 -/
theorem p1_congruence_quotient_iff_range {X B C : Type*}
    (q : X → B) (f : X → X) (fbar : B → B) (h : B → C)
    (hd : ∀ x, q (f x) = fbar (q x)) :
    Cong f (h ∘ q) ↔
      ∀ b b', (∃ x, q x = b) → (∃ x, q x = b') →
        h b = h b' → h (fbar b) = h (fbar b') := by
  constructor
  · intro hc b b' hb hb' hbb
    obtain ⟨x, rfl⟩ := hb
    obtain ⟨x', rfl⟩ := hb'
    have h1 : h (q (f x)) = h (q (f x')) := hc x x' hbb
    rwa [hd x, hd x'] at h1
  · intro hc x x' hq
    show h (q (f x)) = h (q (f x'))
    rw [hd x, hd x']
    exact hc (q x) (q x') ⟨x, rfl⟩ ⟨x', rfl⟩ hq

/-! ## P2. 静态因子化的传递性 -/

/-- **静态传递性**：若 `r` 由 `q` 决定、`s` 由 `r` 决定，则 `s` 由 `q` 决定。
覆盖原 C3 的静态层；动态同余的复合不能用它（那要走 P1 的商条件）。 -/
theorem p2_factors_trans {α β γ δ : Type*} {q : α → β} {r : α → γ} {s : α → δ}
    (h1 : Function.FactorsThrough r q) (h2 : Function.FactorsThrough s r) :
    Function.FactorsThrough s q := by
  intro a b hab
  exact h2 (h1 hab)

/-- 受限版本（`W` 上）的静态传递性，与 `FactorsOn` 的定义对齐。 -/
theorem p2_factorsOn_trans {X B C D : Type*} {W : Set X}
    {q : X → B} {r : X → C} {s : X → D}
    (h1 : FactorsOn W r q) (h2 : FactorsOn W s r) : FactorsOn W s q := by
  intro x x' hx hx' hq
  exact h2 hx hx' (h1 hx hx' hq)

end MathlibEnv.V4
