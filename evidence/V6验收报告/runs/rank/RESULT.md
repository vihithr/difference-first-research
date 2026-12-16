# rank 包结果（D1–D3、D6）

> **第三轮更新（NEW，写在 `AbelianRank.lean` §8–§9）**：D1 最后一条 `d1_rank_of_switched`
> 已证（`intercalateLatin` + 显式 `N+1` 项分解），D1 全部关闭；顺手补出 D2 精确秩 `= 9`
> （`Z₈` 群表秩 `≤ 8` + 翻转）。
>
> **第二轮更新（NEW）**：上一轮的外部假设 `hchar`（∀ 交换群表，秩 ≤ N）**已变成定理**
> —— `abelian_add_rank_le` → `abelianTable_rank_le` → `comm_implies_rankN`（无条件），
> 并补出等价形式 `comm_iff_rankN`（闭合 V5 的 B2 三角）。依赖的 Mathlib 接口只有
> `AddChar.sum_apply_eq_ite`、`AddChar.card_eq`（`Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality`），
> 均已 `#check` 核实并直接使用，本文件另证 `HasRankAtMostFn'.comp`（重命名不变）。

工作根 `<build-workspace>`；工程 `lean`（Lean 4.36.0 + Mathlib v4.36.0）。
本包独占文件（已交付）：

| 文件 | 内容 | `lake env lean` 退出码 |
|---|---|---|
| `mathlib_env/MathlibEnv/V6/Trade.lean` | D1 实例：`L6` 七项分解、秩 `= 7` | **0**（18 s；`lake build` 亦 0，16 s） |
| `mathlib_env/MathlibEnv/V6/AbelianRank.lean` | D1 全部（含 intercalate）+ `Z₆`/`Z₂×Z₂` 实例、D2、D3、D6 | **0**（约 106 s 单文件；`lake build` 118 s） |
| `plan_v6/runs/rank/` | 本报告、`_proto_l6.py`、`_proto_d23.py`、`draft/`（草稿与探针） | — |

* 两个文件都**没有** `sorry`/`admit` 一类占位；`#print axioms` 全部只出现
  `propext / Classical.choice / Quot.sound`（逐条见两文件末尾的 `#print axioms` 段）。
* 全部有限枚举都用内核 `decide +kernel`（**不是** `native_decide`）。
* 未改 V1–V5/Kiro/Core、未动 `MathlibEnv/V6.lean` 入口、未跑 Git、未装包。
* 每条 public 定理的 `#check` 完整签名：`plan_v6/runs/rank/check_output.txt`
  （重放：`lake env lean ../plan_v6/runs/rank/draft/check_output.lean`，退出码 0）。

## 第三轮（NEW）改动摘要：D1 关闭

```
negOneHot / switchFun / switchFun_indicator   逐格修正恒等式（4 格 × z 情形）
ind_ts / ind_st                               指示函数恒等式（消解符号与 if 嵌套）
rank_switch_le       表函数版：r 项分解 ⟹ 翻转后 r+1 项（Fin.snoc + Fin.sum_univ_castSucc）
intercalateLatin     拉丁表版：翻转 2×2 子方（列双射由行 a,a' 互换实现）
intercalateLatin_row 行函数 = switchFun
d1_rank_of_switched  HasRankAtMost L N ⟹ HasRankAtMost (intercalate …) (N+1)
d1_exact_rank        … 且 commCount ≠ N⁴ ⟹ 精确秩 = N+1（hne 不可删：N=4 退回群例）

-- 余力（D2）：
HasRankAtMostFn'.transport    表等价下的秩搬运
zmodFinEquiv / zmodFin_add_rank_le / z8b_rank_le_eight
z8one_rank_le_nine / d2_rank_le_nine / d2_rank_eq_nine   ⟹ D2 精确秩 = 9
```
## 本轮（NEW）改动摘要

外部假设 `hchar` 消解路径（全部机检、零 `sorry`）：

```
abelian_add_rank_le          一般有限交换群 G：[x+y=z] 的复秩 ≤ |G|
  └─ 用 Mathlib: AddChar.sum_apply_eq_ite  (∑_χ χ a = if a=0 then |G| else 0)
     + AddChar.card_eq                     (|Ĝ| = |G|)
abelian_add_rank_le_of_card  基数为 n 的显式版本（避免依赖型重写）
  ├─ zmod_rank_le            ZMod N 的加法表秩 ≤ N
  └─ klein_rank_le           Z₂×Z₂ 的加法表秩 ≤ 4
abelianTable_rank_le          V5 裸结构 AbelianGroupTable N 的表秩 ≤ N
  └─ 把表公理装成 letI : AddCommGroup (Fin N)（不动全局实例环境）
comm_implies_rankN            commCount L = N⁴ → HasRankAtMost L N   （无条件）
comm_iff_rankN               HasRankAtMost L N ↔ commCount L = N⁴   （闭合 B2 三角）
```

注：`HasRankAtMostFn'.comp`（行/列/输出重命名不变）是本轮新证的辅助引理，
用来把群表情形搬回任意同位表。
## 重放命令

```powershell
Set-Location <build-workspace>
$env:PATH = "<lean-bin>;$env:PATH"
Set-Location lean
lake env lean MathlibEnv/V6/Trade.lean        # EXIT=0
lake env lean MathlibEnv/V6/AbelianRank.lean  # EXIT=0（需要 Trade 的 olean；见下）
Set-Location <build-workspace>
python -B plan_v6\check_v6_seeds.py           # V6 SEED CHECKS PASSED
```

注意：`AbelianRank.lean` `import MathlibEnv.V6.Trade`，单文件检查前需先
`lake build MathlibEnv.V6.Trade`（本包已执行，oleans 在位；主代理集成构建会自动处理）。

---

## D1　一个子方与最低秩的反向

### D1.1（题书第 3 条，优先交付）`L6` 的精确秩 `= 7` —— **已证（机检）**

原始量词：`L6` 是 `C₃ × C₂`（按 `2u + v` 编号，即 `Z₆`）群表，在行 `4,5`、列 `4,5` 的
`2×2` 子方翻转；证明 **`T_{L6}` 的复精确张量秩恰为 `7 = 6 + 1`**（不是 `≤`，是恰等于）。

`Trade.lean` 全部定理（完整类型逐字）：

```lean
def l6uPart (a : Fin 6) : Fin 3 := ⟨a.val / 2, by omega⟩
def l6vPart (a : Fin 6) : Fin 2 := ⟨a.val % 2, by omega⟩
def pairIdx6 (u : Fin 3) (v : Fin 2) : Fin 6 := ⟨2 * u.val + v.val, by omega⟩
def l6c3add (x y : Fin 3) : Fin 3 := ⟨(x.val + y.val) % 3, Nat.mod_lt _ (by norm_num)⟩
def l6c2add (x y : Fin 2) : Fin 2 := ⟨(x.val + y.val) % 2, Nat.mod_lt _ (by norm_num)⟩
def l6Base (a b : Fin 6) : Fin 6 := pairIdx6 (l6c3add (l6uPart a) (l6uPart b)) (l6c2add (l6vPart a) (l6vPart b))
def l6swap23 (x : Fin 6) : Fin 6 := if x.val = 2 then 3 else if x.val = 3 then 2 else x
def l6Law (a b : Fin 6) : Fin 6 := if a.val ≥ 4 ∧ b.val ≥ 4 then l6swap23 (l6Base a b) else l6Base a b
theorem l6Law_row0 (b : Fin 6) : l6Law 0 b = b
theorem l6_eq_kiro_row (a b : Fin 6) : MathlibEnv.Kiro.L6.row a b = l6Law a b
-- ℚ(ζ₃) 有理数对模型（ζ = -1/2 + (√3/2)i，ζ²+ζ+1=0）：
structure ZetaPair where z : ℚ; r : ℚ   -- 值 = z·ζ + r
noncomputable def zeta3 : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
theorem zeta3_sq_add : zeta3 ^ 2 + zeta3 + 1 = 0
theorem zeta3_sq : zeta3 ^ 2 = -1 - zeta3
noncomputable def ZetaPair.toC (x : ZetaPair) : ℂ := (x.z : ℂ) * zeta3 + (x.r : ℂ)
theorem ZetaPair.toC_mul (x y : ZetaPair) : (x * y).toC = x.toC * y.toC
-- 216 个坐标的七项分解（在 ℚ(ζ₃) 中逐格核验）：
theorem l6_pair_decomp : ∀ a b c : Fin 6,
    (if l6Law a b = c then (1 : ZetaPair) else 0) =
      (l6Up 0 a * l6Vp 0 b) * l6Wp 0 c + (l6Up 1 a * l6Vp 1 b) * l6Wp 1 c +
        (l6Up 2 a * l6Vp 2 b) * l6Wp 2 c + (l6Up 3 a * l6Vp 3 b) * l6Wp 3 c +
        (l6Up 4 a * l6Vp 4 b) * l6Wp 4 c + (l6Up 5 a * l6Vp 5 b) * l6Wp 5 c +
        (l6Up 6 a * l6Vp 6 b) * l6Wp 6 c
theorem l6_decomp (a b c : Fin 6) :
    (if MathlibEnv.Kiro.L6.row a b = c then (1 : ℂ) else 0) =
      ∑ j : Fin 7, L6u j a * L6v j b * L6w j c
theorem l6_rank_le_seven : MathlibEnv.V5.HasRankAtMost MathlibEnv.Kiro.L6 7
theorem l6_rank_gt_six : ¬ MathlibEnv.V5.HasRankAtMost MathlibEnv.Kiro.L6 6
theorem l6_rank_eq_seven :
    (¬ MathlibEnv.V5.HasRankAtMost MathlibEnv.Kiro.L6 6) ∧
      MathlibEnv.V5.HasRankAtMost MathlibEnv.Kiro.L6 7
```

**七项分解的构造（人话）**：`Z₆ ≅ C₃ × C₂` 的特征标表给出六项
`T₀(a,b,c) = δ_{a+b=c} = (1/6)∑_{k<6} χ_k(a)χ_k(b)χ̄_k(c)`（`k = (s,r)` 取
`C₃` 的三特征 × `C₂` 的两符号，字符值 `ζ₃^{s·p}` 与 `(-1)^{r·q}`，`a = 2p+q`）；
翻转子方的差恰是秩一张量 `(e₄−e₅) ⊗ (e₄−e₅) ⊗ (e₃−e₂)`
（实测符号：`T_{L6} = T₀ + (该项)`）。所以七项。
**技术要点**：字符系数落在 `ℚ(ζ₃)`，本文件用有理数对 `(a,b) ↦ aζ+b` 表示，
把 216 个三线性恒等式降成**有理数**计算，由内核 `decide +kernel` 逐格消解
（`l6_pair_decomp`），再用环同态 `ZetaPair.toC` 搬到 `ℂ`。
`L6` 用 `MathlibEnv.Kiro.L6`（V5 `Latin`，六行显式置换），
本文件另证其表值等于 `C₃×C₂` 的 `2u+v` 公式（`l6_eq_kiro_row`，36 格 `decide`）。
下界 `l6_rank_gt_six` 用 `Kiro.rank_gt_of_commCount_ne` + `Kiro.L6_commCount = 912 = 19/27·6⁴ < 6⁴`。

### D1.2（题书第 1 条）一般情形 `comm_implies_rankN` —— **已证（机检，无条件）** NEW

原始量词：`∀ N > 0, ∀ L : Latin N, commCount L = N⁴ → HasRankAtMost L N`。

**本轮消解了上一轮的外部假设 `hchar`**（「每个 `N` 阶交换群表都有 `N` 项字符分解」），
现在是一条完整定理链（全部机检，`decide` 之外不用任何枚举，只用 Mathlib 的 `AddChar` 理论）：

```lean
-- §7（NEW）：
def HasRankAtMostFn' {X : Type*} [DecidableEq X] (f : X → X → X) (r : ℕ) : Prop :=
  ∃ u v w : Fin r → X → ℂ, ∀ x y z : X,
    (if f x y = z then (1 : ℂ) else 0) = ∑ i, u i x * v i y * w i z
theorem hasRankAtMostFn_iff' (f : Fin N → Fin N → Fin N) (r : ℕ) :
    HasRankAtMostFn' f r ↔ HasRankAtMostFn f r            -- := Iff.rfl
theorem HasRankAtMostFn'.comp {f g : X → X → X} {r : ℕ}
    (h : HasRankAtMostFn' f r) (α β γ : Equiv.Perm X)
    (hg : ∀ x y, g x y = γ (f (α x) (β y))) : HasRankAtMostFn' g r

-- 核心：一般有限交换群加法表秩 ≤ |G|（Mathlib 输入：AddChar.sum_apply_eq_ite, AddChar.card_eq）
theorem abelian_add_rank_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] :
    HasRankAtMostFn' (fun x y : G => x + y) (Fintype.card G)
theorem abelian_add_rank_le_of_card {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
    {n : ℕ} (hn : Fintype.card X = n) : HasRankAtMostFn' (fun x y : X => x + y) n
theorem zmod_rank_le (N : ℕ) [NeZero N] :
    HasRankAtMostFn' (fun x y : ZMod N => x + y) N            -- ZMod N 表秩 ≤ N
theorem klein_rank_le :
    HasRankAtMostFn' (fun x y : ZMod 2 × ZMod 2 => x + y) 4   -- Z₂×Z₂ 表秩 ≤ 4

-- 消解 hchar：V5 裸结构 AbelianGroupTable N → AddCommGroup (Fin N) → 上式
theorem abelianTable_rank_le {N : ℕ} (G : MathlibEnv.V5.AbelianGroupTable N) :
    HasRankAtMostFn G.add N
-- D1 主目标（无条件）+ 等价形式（闭合 B2 三角）
theorem comm_implies_rankN {N : ℕ} (hN : 0 < N) (L : MathlibEnv.V5.Latin N)
    (h : MathlibEnv.V5.commCount L = N ^ 4) : MathlibEnv.V5.HasRankAtMost L N
theorem comm_iff_rankN {N : ℕ} (hN : 0 < N) (L : MathlibEnv.V5.Latin N) :
    MathlibEnv.V5.HasRankAtMost L N ↔ MathlibEnv.V5.commCount L = N ^ 4
```

证明结构（人话）：
1. **字符分解**：`T(x,y,z) = [x+y=z] = |G|⁻¹ ∑_{χ : AddChar G ℂ} χ(x)χ(y)χ(-z)`，
   取 `u_χ(x) = |G|⁻¹χ(x)`、`v_χ(y) = χ(y)`、`w_χ(z) = χ(-z)`；
   关键是 `χ(x)χ(y)χ(-z) = χ(x+y-z)`（`AddChar.map_add_eq_mul` + `sub_eq_add_neg`）。
2. **正交性**：`∑_χ χ(a) = if a = 0 then |G| else 0`（Mathlib `AddChar.sum_apply_eq_ite`，
   其证明用双对偶 `doubleDualEmb` 与 `card_eq`）；再用 `|Ĝ| = |G|`（`AddChar.card_eq`）
   把字符集合用 `Fintype.equivFinOfCardEq` 编号成 `Fin |G|`。
3. **消解 `hchar`**：把 V5 的 `AbelianGroupTable N` 的裸公理装成 `AddCommGroup (Fin N)`
   （`add/zero/neg/sub/assoc/zero_add/add_zero/add_comm/neg_add_cancel` + `nsmulRec/zsmulRec`，
   在证明内用 `letI` 装实例，不动全局实例环境），再套第 1、2 步。
4. **组合归约**（上一轮已有）：`commCount = N⁴` ⇒（V5 `comm_iff_abelian_isotope`）
   同位表 ⇒ 行/列/输出重命名不变性（`comp`）⇒ 秩界回到群表情形。

**逐条核对**：`#check` 输出见 `plan_v6/runs/rank/check_output.txt`；
`#print axioms` 只含 `propext/Classical.choice/Quot.sound`（见 `AbelianRank.lean` 末尾）。
**未完成**：无（该条目标准确完成；上一轮 `comm_implies_rankN_of_charDecomp`
作为「带假设的归约层」保留，标注其假设已被消解）。
### D1.3（题书第 2 条）`d1_rank_of_switched` 一般外积恒等式 —— **已证（机检，NEW，D1 关闭）**

原始量词：若拉丁表 `L₀` 有 `HasRankAtMost L₀ N`（即 `N` 项分解 `u,v,w`），且它在行 `a,a'`、
列 `b,b'` 上的 `2×2` 子方是 `s,t;t,s` 模式（`L₀ a b = s`、`L₀ a b' = t`、`L₀ a' b = t`、
`L₀ a' b' = s`，`s ≠ t`），则翻转该子方后的表 `L' = intercalateLatin L₀ a a' b b' s t`
满足 `HasRankAtMost L' (N+1)`；若再有 `commCount L' ≠ N⁴`（`p < 1`），则精确秩恰为 `N+1`。

```lean
-- §8（NEW）：
/-- 指示差 `[x = p] - [x = q]`（即向量 e_p − e_q 的系数） -/
def negOneHot {X} [DecidableEq X] (p q : X) : X → ℂ
theorem switchFun_indicator {f : X → X → X} {a a' b b' s t : X}
    (ha : a ≠ a') (hb : b ≠ b') (hst : s ≠ t) (h1 : f a b = s) (h2 : f a b' = t)
    (h3 : f a' b = t) (h4 : f a' b' = s) (x y z : X) :
    (if switchFun f a a' b b' x y = z then (1 : ℂ) else 0) =
      (if f x y = z then (1 : ℂ) else 0) +
        negOneHot a a' x * negOneHot b b' y * negOneHot t s z
/-- 表函数版：r 项分解 ⟹ 翻转后 r+1 项分解（第 r+1 项 = (e_a−e_{a'})⊗(e_b−e_{b'})⊗(e_t−e_s)） -/
theorem rank_switch_le {f : X → X → X} {r : ℕ} (h : HasRankAtMostFn' f r)
    (a a' b b' s t : X) (ha : a ≠ a') (hb : b ≠ b') (hst : s ≠ t)
    (h1 : f a b = s) (h2 : f a b' = t) (h3 : f a' b = t) (h4 : f a' b' = s) :
    HasRankAtMostFn' (switchFun f a a' b b') (r + 1)
-- 拉丁表版（列双射用「行 a,a' 互换」实现）：
noncomputable def intercalateLatin {N : ℕ} (L : MathlibEnv.V5.Latin N) (a a' b b' s t : Fin N)
    (ha : a ≠ a') (hb : b ≠ b') (hst : s ≠ t) (h1 : L.row a b = s) (h2 : L.row a b' = t)
    (h3 : L.row a' b = t) (h4 : L.row a' b' = s) : MathlibEnv.V5.Latin N
theorem intercalateLatin_row ... (x y : Fin N) :
    (intercalateLatin ...).row x y = switchFun (fun p q => L.row p q) a a' b b' x y
theorem d1_rank_of_switched {N : ℕ} (L : MathlibEnv.V5.Latin N) (a a' b b' s t : Fin N)
    (ha : a ≠ a') (hb : b ≠ b') (hst : s ≠ t) (h1 : L.row a b = s) (h2 : L.row a b' = t)
    (h3 : L.row a' b = t) (h4 : L.row a' b' = s) (h : MathlibEnv.V5.HasRankAtMost L N) :
    MathlibEnv.V5.HasRankAtMost (intercalateLatin L a a' b b' s t ha hb hst h1 h2 h3 h4) (N + 1)
theorem d1_exact_rank {N : ℕ} (L : MathlibEnv.V5.Latin N) (a a' b b' s t : Fin N)
    (ha : a ≠ a') (hb : b ≠ b') (hst : s ≠ t) (h1 : L.row a b = s) (h2 : L.row a b' = t)
    (h3 : L.row a' b = t) (h4 : L.row a' b' = s) (h0 : MathlibEnv.V5.HasRankAtMost L N)
    (hne : MathlibEnv.V5.commCount (intercalateLatin L a a' b b' s t ha hb hst h1 h2 h3 h4) ≠ N ^ 4) :
    ¬ MathlibEnv.V5.HasRankAtMost (intercalateLatin ...) N ∧
      MathlibEnv.V5.HasRankAtMost (intercalateLatin ...) (N + 1)
```

要点：
* **逐格修正恒等式**（`switchFun_indicator`）：四格内新/旧输出恰是 `t/s` 互换、系数是
  `±1 = (e_a−e_{a'})·(e_b−e_{b'})`，四格之外两个因子为 `0`；闭式证明是 4 个格子 ×
  `z ∈ {t,s}` 的有限情形，全部由 `ind_ts`/`ind_st`（指示函数恒等式）消解。
* **`N+1` 项分解**用 `Fin.snoc` 把 `u,v,w : Fin N → …` 扩成 `Fin (N+1) → …`，
  再由 `Fin.sum_univ_castSucc` 拆成「前 `N` 项 + 第 `N+1` 项」。
* **拉丁性**（`intercalateLatin.col`）：列 `b`（及 `b'`）的新值恰是原列把行 `a,a'` 的值互换，
  即 `L.col b ∘ Equiv.swap a a'`，仍是双射；其余列不变。这是 `intercalate` 保持拉丁表的
  标准论证，已成机检。
* **`hne` 不可删**：`N = 4` 的退回群例（`p = 1`）翻转后秩仍可能为 `N`，此时
  `HasRankAtMost L' N` 已成立，故精确秩 `N+1` 的结论必须带 `commCount ≠ N⁴`。
  本文件的 `d1_exact_rank` 把 `hne` 作为显式假设；`d1_rank_of_switched` 的 `≤ N+1` 不需要它。

---

## D2　格子互不相交仍不够（`Z₈`）—— **已证（机检）**

原始量词：`Z₈` 加法表上，行 `0,4` 的三对列 `(0,4),(1,5),(2,6)` 各翻一个子方，
所得表与「只翻剩余 `(3,7)` 子方再全局交换行 `0,4`」的表**逐格相同**；
两表的交换四元组数都 `= 2560 = 5/8 · 8⁴`，故 `p = 5/8`、精确秩 `≥ 9`。

```lean
def z8b (a b : Fin 8) : Fin 8                       -- Z₈ 加法表
def z8oneF / z8threeF (a b : Fin 8) : Fin 8          -- k=1 / k=3 的两张翻转表
noncomputable def z8one / z8three : MathlibEnv.V5.Latin 8
theorem d2_three_rowswap (a b : Fin 8) :
    z8three.row a b = z8one.row (Equiv.swap 0 4 a) b
theorem d2_three_changed_count :
    (Finset.univ.filter (fun p : Fin 8 × Fin 8 => z8threeF p.1 p.2 ≠ z8b p.1 p.2)).card = 12
theorem d2_one_commCount : MathlibEnv.V5.commCount z8one = 2560
theorem d2_three_commCount : MathlibEnv.V5.commCount z8three = 2560
theorem d2_p_five_eighths : (MathlibEnv.V5.commCount z8three : ℚ) / 8 ^ 4 = 5 / 8
theorem d2_rank_gt_eight : ∀ r : ℕ, r ≤ 8 → ¬ MathlibEnv.V5.HasRankAtMost z8three r
```

`commCount = 2560` 由内核逐个检查 `8⁴ = 4096` 个有序行四元组得到（`commCount_eq_card_filter`
+ `decide +kernel`）。**纠正题书原猜想**：三块**格子互不相交**不足以保证 `p` 下降，
此构造 `p` 与单块翻转相同（`2560`），故精确秩 `9` 而非 `11`（题书结论一致）。
**未完成**：上界 `秩 ≤ 9`（即 `Z₈` 群表秩 `≤ 8`）与 D1.2 的 `hchar` 是同一个外部接口；本轮
只交了**无条件**下界 `≥ 9`（`d2_rank_gt_eight`）。`p₂` 见 D6。

---

## D3　一般交易的格数不能给出原线性界（`Z₈` 偶数子群）—— **已证（机检）**

原始量词：`Z₈` 上只在 `a,b` 均偶数的 `H × H`（`H = 2Z₈`）的格子里给输出加 `4`：
**恰好 16 格改变、仍是拉丁表**；该交易表与 `Z₈` 群表的**差张量有显式两项分解**，
故差秩 `≤ 2 < 4`。

```lean
def d3F (a b : Fin 8) : Fin 8     -- 偶数×偶数格输出加 4
noncomputable def d3Table : MathlibEnv.V5.Latin 8
theorem d3_changed_cells (a b : Fin 8) :
    d3F a b ≠ z8b a b ↔ (a.val % 2 = 0 ∧ b.val % 2 = 0)
theorem d3_changed_count :
    (Finset.univ.filter (fun p : Fin 8 × Fin 8 => d3F p.1 p.2 ≠ z8b p.1 p.2)).card = 16
theorem d3_pair_diff : ∀ a b c : Fin 8,
    (if d3F a b = c then (1 : GPair) else 0) - (if z8b a b = c then (1 : GPair) else 0) =
      d3U0 a * d3V0 b * d3W0 c + d3U1 a * d3V1 b * d3W1 c
theorem d3_diff_rank_two :
    ∃ U V W : Fin 2 → Fin 8 → ℂ, ∀ a b c : Fin 8,
      (if d3F a b = c then (1 : ℂ) else 0) - (if z8b a b = c then (1 : ℂ) else 0) =
        ∑ j : Fin 2, U j a * V j b * W j c
```

两项分解的系数在 `ℚ(i)`（`GPair`，`i² = −1`）中：限制到 `H ≅ C₄` 后平移使偶字符抵消，
只剩两个奇字符，差张量 `= −(i^{A+B−C} + i^{−(A+B−C)})·[a,b,c 均偶]`（`A = a/2` 等），
`512` 个坐标由 `decide +kernel` 逐格核验（`d3_pair_diff`），再经
`GPair.toG : ℚ(i) → ℂ` 搬到复数。**纠正题书原猜想**：16 格全改变**不**推出原线性界变差 4；
差秩 `≤ 2`（与题书一致）。

---

## D6　多次交换子返回率 —— **p₁ 已证；p₂ 为有限计算（PARTIAL）**

原始量词（题书 §D6）：八阶改表与 `D₈` 的 `p₁` 都为 `5/8`，但 `p₂` 分别为
`851/2048`、`17/32`；「全部 `p_g` 相同」需要有限转移矩阵/递推证书。

已机检（`AbelianRank.lean`）：

```lean
theorem d6_p1_d8 : MathlibEnv.V5.commCount MathlibEnv.V5.exD8Latin = 2560
theorem d6_p1_d8_eq :
    (MathlibEnv.V5.commCount MathlibEnv.V5.exD8Latin : ℚ) / 8 ^ 4 = 5 / 8
noncomputable def commSecondCount (L : MathlibEnv.V5.Latin N) : ℕ
-- = #{(p,q,p',q') : [Δp,Δq] = [Δp',Δq']⁻¹}，即 p₂ 的二次计数形式（p₂ = commSecondCount / N⁸）
```

**有限计算（不机检，见 `check_v6_seeds.py`）**：按完整置换统计
`UVU⁻¹V⁻¹` 的分布再作卷积（脚本 `stats(table, second=True)`），得

* `D₈` 群表：`p₁ = 5/8`，`p₂ = #两个独立交换子同分布互逆 / 8⁸ = 17/32 = 8912896/16777216`；
  等价地，`D₈` 的交换子只取 `{1, z}`，`comm[1] = 2560`、`comm[z] = 1536`，
  `p₂ = (2560² + 1536²)/8⁸ = 17/32`（此算术形式已人核，未机检“交换子只取 `{1,z}`”）；
* 八阶对调（异或）表：`p₁ = 5/8`，`p₂ = 851/2048 = 6971392/16777216`；
* `Z₈` 三块/一块翻转表（D2）的 `p₂` 也是 `851/2048`（与异或对调表同 `p₂`，不同表）。

**PARTIAL**：`p₂` 的精确值未在 Lean 中机检——`commSecondCount` 的定义是 `N⁸ = 8⁸ ≈ 1.7·10⁷`
规模的六元组计数，内核枚举不可行（`native_decide` 禁用）；「全序列相同」未做。
建议的机械路线（下一轮）：先在 `Lean` 外算 `comm` 分布（`Counter`），再用
「交换子落在显式小集合」的有限证明把 `p₂` 降为 `∑_σ comm[σ]²/N⁸` 的 `O(N²)` 项求和。

---

## 状态汇总与未完成项

| 题 | 状态 | 定理/交付 |
|---|---|---|
| D1.3（实例）`L6` 秩 `=7` | **已证（机检）** | `l6_pair_decomp`、`l6_decomp`、`l6_rank_le_seven`、`l6_rank_gt_six`、`l6_rank_eq_seven` |
| D1.1 一般 `comm_implies_rankN` | **已证（机检，无条件，NEW）**；`hchar` 外部假设已消解 | `abelian_add_rank_le`、`abelianTable_rank_le`、`comm_implies_rankN`、`comm_iff_rankN` |
| D1.1 具体群实例 | **已证（机检）** | `zmod_rank_le`（`ZMod N` 秩 ≤ N）、`klein_rank_le`（`Z₂×Z₂` 秩 ≤ 4）、`z6/k4_group_rank_le_*` |
| D1.3 `d1_rank_of_switched` | **已证（机检，NEW）** | `intercalateLatin`、`intercalateLatin_row`、`rank_switch_le`、`d1_rank_of_switched`、`d1_exact_rank` |
| D2 | **已证（机检，含精确秩 9，NEW）** | `d2_three_rowswap`、`d2_*_commCount`、`d2_p_five_eighths`、`d2_rank_eq_nine` |
| D3 | **已证（机检）** | `d3_changed_cells`、`d3_changed_count`、`d3_pair_diff`、`d3_diff_rank_two` |
| D6 | `p₁` **已证**；`p₂` **有限计算 + PARTIAL** | `d6_p1_d8`、`d6_p1_d8_eq`、`commSecondCount` |

**未完成项清单（本轮更新）**

1. ~~`hchar`（∀ `N` 阶交换群表秩 `≤ N`）~~ —— **本轮已消解**（`abelianTable_rank_le`）。
   结论：Mathlib 侧接口并不缺——`AddChar.sum_apply_eq_ite`（字符正交性）与
   `AddChar.card_eq`（`|Ĝ| = |G|`）就够，配合 `HasRankAtMostFn'.comp`（重命名不变）。
2. `d1_rank_of_switched` 的 Lean 构造（`Fin.snoc` 三项因子 + 拉丁性）——D1 唯一 PARTIAL；
   它同时是 D2 精确秩 `= 9`（上界 `≤ 9`）的最后一步（下界 `≥ 9` 已证）。
3. D6 的 `p₂` 精确值与「全序列相同」；以及 `D₈` 的“交换子只取 `{1,z}`”。
4. D1 的 `p<1` 条件不可删（`N=4` 退回群例）只作纸面记录，未形式化。

## 反例 / 纠正记录

* **D2 原猜想（格子不相交就够）**：否。三块**格互不相交**翻转与单块翻转 `p` 相同
  （`2560/4096 = 5/8`），且两者只差一个行交换（`d2_three_rowswap`）。
* **D3 原猜想（格数给原线性界）**：否。16 格改变但差秩 `≤ 2`（`d3_diff_rank_two`）。
* **D1**：`p < 1` 条件不能删——`N = 4` 的退回群例（退化情形）说明 `commCount = N⁴`
  是秩 `≤ N` 的另一侧；题书内已给，本包未形式化。
