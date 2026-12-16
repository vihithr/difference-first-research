# 逐题同分，记忆何以不同？｜What parity scorecards forget

vihi · 预印本第一版 · 2026-12-16

[中文全文](逐题同分_有限状态记忆的分离与重构.pdf) · [English preprint](parity-scorecards.pdf) · [精确复算与图重构](verify.py)

**先看第 5 页的图 1。** 每一列是同一个地址，深色格是机器所存的位，圆点是题目要问的位。两张图的圆点位置完全一样，上图每次命中，下图每次落空。按每道奇偶题分别统计后验概率分布，却看不出两台机器的区别。

| 要检查什么 | 从哪里看 |
|---|---|
| 不是静态编码，确实可以一步步运行 | 第 3 页的掩码表与后继证书；程序 `machine` |
| 任意有限奇偶题逐题同律，固定任务的互信息相差 $k$ 比特 | 定理 1、2，及随包 Lean 源码 |
| 为什么同一套加权预测给出 $69/128$，实际却是 0 和 1 | 第 6 页；程序 `checks`。比较的是[文献 4 式 (14)](https://doi.org/10.1515/nanoph-2022-0415)的总体 Walsh 版本，原式是近似 |
| 只用对角线，什么时候对所有标准化窗口任务都精确 | 定理 3。关键是被完整保留的掩码对对称差和滞后移位均封闭 |
| 如何不看状态名，仅靠平方分数还原带输入标签的整张图 | 定理 4；程序 `recover` 与 `compare`。命题 5 另给不枚举词的证明 |

## 在本地复算 / Reproduction

Python 3.10+，只用标准库。进入此目录执行，勿使用 `-O`（会禁用断言）。

```console
python -B verify.py
```

```text
M accuracy, NMSE, cross, diagonal NMSE: 1 0 1/8 69/128
M isomorphic; rank, largest lag queried, calls: 40 8 2212
N accuracy, NMSE, cross, diagonal NMSE: 1/2 1 0 69/128
N isomorphic; rank, largest lag queried, calls: 40 8 2217
All 127 nonconstant posterior laws match.
```

程序对 128 段历史等权。重构只收到评分函数，不接收机器的掩码、状态数或窗口长度。第 8 位的查询用于检验扩展是否仍产生新维度。学习结束后，才对照真实机器逐一核对 80 条边。查询次数计精确总体分数，不等于输入样本量。程序实现的是定理 4 的同步词方法；有限复算不替代任意规模的证明。

**English.** Run `python -B verify.py` with Python 3.10+ (standard library only). The reconstruction routine sees only an exact score oracle. Validation compares the labeled graph after learning. The program checks both 40-state witnesses and implements Theorem 4, not the alternative in Proposition 5. The number of distinct queries is not a sample bound.

## 源码与证据范围 / Sources and scope

- 排版源文件：[中文 Typst](逐题同分_有限状态记忆的分离与重构.typ) · [English Typst](parity-scorecards.typ)。以 Typst 0.15.2 生成。使用 `typst compile parity-scorecards.typ`；中文版需 Noto Serif SC 与 Noto Sans SC。PDF 已嵌入字体。
- 复核压缩包中的 `lean/` 附原来的 15 个 Lean 模块及工具链文件。`V6R23Close/ExtraReview.lean` 引用了同一工程的另一条课题，故也保留其编译依赖。使用独立、已配置 Mathlib v4.36.0 与 `lean_lib MathlibEnv` 的 Lean 4.36.0 工程，按原目录层次放入 `MathlibEnv/`，执行 `lake build MathlibEnv.V6R23Close.ExtraReview`。声明定位见预印本第 9 页。这里引用原工程的构建与审计记录，本次制稿没有重跑 Lean。
- The review archive includes the original Lean sources and their local import closure, not a Mathlib installation. Use a fresh Lean 4.36.0 project with Mathlib v4.36.0 and library `MathlibEnv`; build the target above. The existing formalization covers the separation, mixed-moment example, and deterministic estimation lower bound. Sections 6–8 are paper proofs. No priority or peer-review claim is made.
