# Difference-First Information Structure Research · 差异优先信息结构研究

> 🌐 **Online Portal & Interactive Lab / 在线研究门户与交互实验室**：https://vihithr.github.io/difference-first-research/ （Direct 40-state lab: https://vihithr.github.io/difference-first-research/lab/）
>
> **Two companion repositories / 配套仓库**  
> - **This repo (`difference-first-research`)**: Bilingual preprint, interactive HTML lab, 5-layer research map, verification reports, and Lean 4 formalizations (`V1–V6R23Close`).  
> - **Companion textbook ([`difference-first-tutorial`](https://github.com/vihithr/difference-first-tutorial))**: Lightweight self-study curriculum (`M0–M6` foundations, `L1–L8` classic main spine from difference to information theory & deep learning, `E1–E7` research extensions, and standalone guides `04–08`).

---

## Highlights / 核心入口

### 1. Flagship Preprint · 旗舰预印本（第 128 题）

**《逐题同分，记忆何以不同？》 / *What parity scorecards forget: separation and reconstruction of finite-state memory***

- 📄 [中文预印本 PDF](preprint/逐题同分_有限状态记忆的分离与重构.pdf) · [English Preprint PDF](preprint/parity-scorecards.pdf)
- 🔬 [Preprint README & Reproduction Guide](preprint/README.md) · [Standalone Verification Script (`verify.py`)](preprint/verify.py) · [Self-Contained Review Archive (`parity-scorecards-v1.zip`)](preprint/parity-scorecards-v1.zip)
- 🧪 [Interactive 40-State Machine Lab (`HTML`)](lab/第128题_40态机器实验室.html)

**Core finding**: We construct explicit clock-free strongly connected $40^k$-state finite-state machines whose marginal posterior laws match on **every** finite binary parity query (making any marginal parity scorecard blind to the difference), yet on a fixed window task their accuracies separate to $1$ vs. $2^{-k}$ (mutual information $k$ vs. $0$ bits). Sections 6–8 further prove exact criteria for diagonal weighted readout accuracy and reconstruct the full labeled transition graph from an exact quadratic score oracle.

Run the zero-dependency Python 3.10+ verification locally:

```bash
cd preprint
python -B verify.py
```

---

### 2. Five-Layer Research Map · 五层七域研究体系

Start from [theory/README.md](theory/README.md) for the full 5-layer, 7-domain architecture (zero-cycle prerequisite DAG):

| Layer / Entry | Focus |
|---|---|
| [域 A · 认识层](theory/A_认识层_区分从何而来.md) | Observation conditions, label-flip invariance (`Track Ω1`: directionless splits uniquely yield affine parity), shared reference |
| [域 B · 构成层](theory/B_构成层_从局部关系到整体.md) | Local-to-global reconstruction closure, co-realizability, cut-price inversion & stability bounds |
| [域 C · 表示层](theory/C_表示层_替代恢复与共同编码.md) | Factorization & side information, multi-task linear-readout capacity ($M(n)$), shared encoding |
| [域 D.1 · 复合与成本](theory/D1_操作层_复合与实现成本.md) | Multi-round AND/XOR feedback limits (`V5-Ω4.3`), Latin-table complex tensor rank |
| [域 D.2 · 持续更新与记忆](theory/D2_操作层_持续更新与记忆.md) | Online finite-state memory, block-code counterexample to `R7+`, $C(r)/\ln r \to 2$, scorecard separation |
| [域 D.3 · 传播学习与写入](theory/D3_操作层_传播学习与写入.md) | Higher-order gradient moments, statistical identifiability, kernel-protected updates |
| [域 E · 量化层](theory/E_量化层_证据读出与评价.md) | $\mathcal{V}$-usable information, readout-restricted excess loss, metric separation & inversion |
| [跨层推导](theory/跨层推导_校验记忆与学习.md) · [成果评议](theory/成果评议_哪些结论值得单独成文.md) · [Lean 证据索引](theory/Lean证据索引.md) · [V6R23 终审与证据地图](theory/V6R23_终审与证据地图.md) | Cross-layer derivations, paper-worthiness audit, declaration-level Lean index, and latest R22/R23 closeout |

---

### 3. Lean 4 Formalization & Verification Tiers · 形式化源码与证据分级

All Lean 4 sources live in [`lean/`](lean/) (`Lean 4.36.0` + `Mathlib v4.36.0`, **169** modules under `lean/MathlibEnv/` plus the standalone zero-Mathlib `lean/v1_standalone/difference_first_spec.lean`).

We explicitly separate evidence status instead of claiming uniform external review:

| Tier | Scope | Verification Status |
|---|---|---|
| **甲级 (Tier A)** | `V1–V5` + `Track Ω` + `Kiro` | Independently audited across axioms (`#print axioms`), theorem signatures, and anti-vacuity checks (see [evidence/09](evidence/09_跨学科Lean4形式化终审验收与补丁进度报告.md) & [V4/V5 audit](evidence/V4_V5验收报告/00_V4_V5_Kiro终审总账与后续研究建议_Gemini版.md)) |
| **乙级 (Tier B)** | `V6`, `V6R20`, `V6R21`, `V6R22`, `V6R23`, `V6R23Close` | Remote build & multi-round automated `Audit.lean` signature/axiom checks passed; pending independent third-party signature audit. See [V6R23 终审与证据地图](theory/V6R23_终审与证据地图.md) and [R22 Errata](evidence/V6验收报告/runs/R23/R22_ERRATA.md) for known conditional items (e.g., global synchronizing lower bound `SyncMachineLower`). |
| **Paper proofs** | Preprint Sections 6–8 (`Theorem 3`, `Theorem 4`, `Proposition 5`) | Human/AI line-checked mathematical proofs + exact Python verification (`verify.py`) on the 40-state witnesses; not yet formalized in Lean. |

To build a target module locally with `elan` / `lake` (Lean `v4.36.0`):

```bash
cd lean
lake update   # fetches official mathlib4 @ v4.36.0
lake build MathlibEnv.V6R23Close.ExtraReview
```

---

## Repository Layout · 目录结构

```text
.
├── preprint/     # Flagship bilingual preprint (PDF + Typst + verify.py + review zip)
├── lab/          # Interactive 40-state finite-state machine HTML lab
├── theory/       # 5-layer research corpus, cross-layer derivations, Lean evidence index
├── evidence/     # Sanitized audit reports, review logs, and errata cited by theory/
└── lean/         # Lean 4.36.0 + Mathlib v4.36.0 formalization (V1–V6R23Close)
```

---

## Authorship & AI Collaboration Disclosure · 署名与协作说明

- **Project direction, problem framing, epistemological architecture, and review gating**: `vihi`
- **Formalization, automated theorem proving, counterexample search, drafting, and red-team review**: Multi-AI collaboration (ChatGPT / DeepSeek / Gemini models across iterative audit rounds).
- **No peer-review or priority claim** is made. Known errors, retired conjectures, and conditional gaps are documented openly in [Lean证据索引.md](theory/Lean证据索引.md) and [R22_ERRATA.md](evidence/V6验收报告/runs/R23/R22_ERRATA.md).

## License · 开源协议

- Code (`lean/`, `*.py`, `*.html`, `*.typ`): [MIT License](LICENSE-CODE)
- Preprints & research documentation (`*.pdf`, `*.md`): [CC BY 4.0](LICENSE-DOCS)
