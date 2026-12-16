import MathlibEnv.Kiro.RankComm

/-
# MathlibEnv.Kiro.GapSix

Kiro 增补 K2（V5 之后，不修改 V1–V5）：**交换率的 5/8 间隙只属于群表。**

背景：V5 的 `p(f) = commCount / N^4`。群表上 `p = #Conj(G)/N`（V5 `commCount_ofGroup_conjClasses`）；
经典 Gustafson（1973，外部，未在此机检）：非阿贝尔群的交换概率 `≤ 5/8`。

本文件机检一个 6 阶拉丁表 `L6`（由 `scripts/kiro_latin_gap.py` 在全部 9,408 张 6 阶约化表中找到，
是非群表里 `p` 最大的一类）：

* `L6_commCount`：`commCount L6 = 912`，即 `p = 912/1296 = 19/27 ≈ 0.704`；
* `commCount_of_isGroupIsotope`：任何群表的独立重命名都满足 `N³ ∣ commCount`；
* `not_isGroupIsotope_L6`：`216 ∤ 912`，所以 `L6` 不是任何群表的重命名；
* `gap_fails_at_six`：`5/8 < p(L6) < 1` 且 `L6` 不是群同位表；
* `L6_rank_gt_six`：由 K1，`L6` 的张量精确复秩 `≥ 7`。

对照（V5 已有）：`S₃` 群表 `p = 1/2`，`D₈` 群表 `p = 5/8`。脚本另报告：5 阶非群表最大 `p = 53/125`，
所以 6 是非群表越过 5/8 的最小阶。这一句来自穷举脚本，不在本文件机检。
-/

open scoped BigOperators

namespace MathlibEnv.Kiro

open MathlibEnv.V5

/-- `commCount` 的可计算形式（把定义里的经典可判定性换成置换的真实相等判定）。 -/
theorem commCount_eq_card_filter {N : ℕ} (L : Latin N) :
    commCount L = (Finset.univ.filter (fun q : Fin N × Fin N × Fin N × Fin N =>
      L.delta q.1 q.2.1 * L.delta q.2.2.1 q.2.2.2 =
        L.delta q.2.2.1 q.2.2.2 * L.delta q.1 q.2.1)).card := by
  classical
  rw [commCount, Fintype.card_subtype]
  congr 1

/-- 六个行置换（`toFun` / `invFun` 均为显式表）。 -/
def l6r0 : Equiv.Perm (Fin 6) := ⟨![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 5], by decide, by decide⟩
def l6r1 : Equiv.Perm (Fin 6) := ⟨![1, 0, 3, 2, 5, 4], ![1, 0, 3, 2, 5, 4], by decide, by decide⟩
def l6r2 : Equiv.Perm (Fin 6) := ⟨![2, 3, 4, 5, 0, 1], ![4, 5, 0, 1, 2, 3], by decide, by decide⟩
def l6r3 : Equiv.Perm (Fin 6) := ⟨![3, 2, 5, 4, 1, 0], ![5, 4, 1, 0, 3, 2], by decide, by decide⟩
def l6r4 : Equiv.Perm (Fin 6) := ⟨![4, 5, 0, 1, 3, 2], ![2, 3, 5, 4, 0, 1], by decide, by decide⟩
def l6r5 : Equiv.Perm (Fin 6) := ⟨![5, 4, 1, 0, 2, 3], ![3, 2, 4, 5, 1, 0], by decide, by decide⟩

/-- 6 阶见证表：`f(x,y) = L6.row x y`，行即上面六个置换。 -/
def L6 : Latin 6 where
  row := ![l6r0, l6r1, l6r2, l6r3, l6r4, l6r5]
  col := by decide

/-- `L6` 的交换四元组数：`912`（`p = 19/27`）。由内核逐个检查 1,296 个四元组。 -/
theorem L6_commCount : commCount L6 = 912 := by
  rw [commCount_eq_card_filter]
  decide +kernel

/-- 群同位表：某个有限群表经行、列、输出的独立重命名。 -/
def IsGroupIsotope {N : ℕ} (L : Latin N) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : DecidableEq G) (e : G ≃ Fin N)
    (α β γ : Equiv.Perm (Fin N)), L = (Latin.ofGroup N G e).relabel α β γ

/-- 群同位表的交换计数是 `N³` 的倍数（V5 的 C1 公式 + 重命名不变性）。 -/
theorem commCount_of_isGroupIsotope {N : ℕ} (L : Latin N) (h : IsGroupIsotope L) :
    ∃ k, commCount L = N ^ 3 * k := by
  obtain ⟨G, _, _, _, e, α, β, γ, rfl⟩ := h
  exact ⟨_, (commCount_relabel _ α β γ).trans (Latin.commCount_ofGroup_conjClasses N G e)⟩

/-- `L6` 不是任何群表的重命名：`912` 不是 `6³ = 216` 的倍数。 -/
theorem not_isGroupIsotope_L6 : ¬ IsGroupIsotope L6 := by
  intro h
  obtain ⟨k, hk⟩ := commCount_of_isGroupIsotope L6 h
  rw [L6_commCount] at hk
  norm_num at hk
  omega

/-- **K2（6 阶）**：`5/8 < p(L6) < 1`，且 `L6` 不是群同位表。 -/
theorem gap_fails_at_six :
    (5 : ℚ) / 8 < (commCount L6 : ℚ) / 6 ^ 4 ∧ commCount L6 < 6 ^ 4 ∧ ¬ IsGroupIsotope L6 := by
  refine ⟨?_, ?_, not_isGroupIsotope_L6⟩
  · rw [L6_commCount]
    norm_num
  · rw [L6_commCount]
    norm_num

/-- `p(L6) = 19/27`。 -/
theorem L6_commProb : (commCount L6 : ℚ) / 6 ^ 4 = 19 / 27 := by
  rw [L6_commCount]
  norm_num

/-- 由 K1：`L6` 的张量精确复秩 `≥ 7`。 -/
theorem L6_rank_gt_six : ∀ r, r ≤ 6 → ¬ HasRankAtMost L6 r :=
  rank_gt_of_commCount_ne L6 (by rw [L6_commCount]; norm_num)

end MathlibEnv.Kiro

/-! 公理足迹自检。 -/
#print axioms MathlibEnv.Kiro.L6_commCount
#print axioms MathlibEnv.Kiro.not_isGroupIsotope_L6
#print axioms MathlibEnv.Kiro.gap_fails_at_six
#print axioms MathlibEnv.Kiro.L6_commProb
#print axioms MathlibEnv.Kiro.L6_rank_gt_six
