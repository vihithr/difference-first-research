#set document(title: "逐题同分，记忆何以不同？——有限状态记忆的分离与重构", author: "vihi",
  keywords: ("finite automata", "memory capacity", "Walsh functions", "system identification"))
#let ink = rgb("#17242c")
#let sea = rgb("#075963")
#let muted = rgb("#485d68")
#let rule = rgb("#9db4b7")
#let wash = rgb("#edf5f4")
#let sans = "Libertinus Serif"
#let hair = 0.5pt + rule
#let small(body) = text(font: (sans, "Noto Sans SC"), size: 9pt, fill: muted, body)
#let folio(body) = text(font: sans, size: 9.2pt, fill: sea, weight: "bold", body)
#set page(paper: "a4", margin: (x: 26mm, top: 23mm, bottom: 22mm),
  header: context if counter(page).get().first() > 1 [
    #small[逐题同分，记忆何以不同？] #h(1fr) #small[有限状态记忆的分离与重构]
    #v(-5pt)
    #line(length: 100%, stroke: hair)
  ],
  footer: context [
    #line(length: 100%, stroke: hair)
    #v(-5pt)
    #small[vihi   /   预印本   ·   2026 年 12 月] #h(1fr) #folio[#counter(page).display("1")]
  ])
#set text(font: ("Libertinus Serif", "Noto Serif SC"), size: 12pt, lang: "zh", fill: ink)
#set par(justify: true, leading: .91em, spacing: .82em)
#set math.equation(numbering: none)
#show math.equation: set text(font: "New Computer Modern Math", size: 1em)
#show math.equation.where(block: true): set block(above: .69em, below: .69em)
#show heading.where(level: 1): it => block(above: 1em, below: .82em)[
  #text(font: ("Libertinus Serif","Noto Sans SC"), size: 17.5pt, fill: sea, weight: "bold", it.body)
]
#show heading.where(level: 2): it => block(above: .92em, below: .48em)[
  #text(font: ("Libertinus Serif","Noto Sans SC"), size: 12.5pt, weight: "bold", it.body)
]
#show raw: set text(font: "DejaVu Sans Mono", size: .84em)
#show link: set text(fill: sea)
#let claim(label, body) = block(width: 100%, stroke: (left: 1.65pt + sea),
    inset: (left: 11pt, y: 2pt), above: .93em, below: .93em)[
    #text(weight: "bold", fill: sea, label) #h(3pt) #body]
#let qed = box(width: 6.1pt, height: 6.1pt, stroke: .72pt + sea)
#let E = $𝔼$
#let D = $𝒟$
#let L = $ℒ$
#let C = $𝒞$
#let R = $ℝ$
#let F = $𝔽$
#let diag = math.op("diag")
#let span = math.op("span")
#let rank = math.op("rank")
#let Var = math.op("Var")
#let NMSE = math.op("NMSE")
#let Tr = math.op("tr")
#let tab(..args) = table(stroke: none, inset: (x: 5pt, y: 4.5pt),
  fill: (_, y) => if y == 0 {wash}, ..args)
#let cap(body) = block(above: .55em, below: 1em, text(size: 10.2pt, fill: muted, body))
#let bib(n, destination, body) = block(above: .53em, below: .53em)[
  #grid(columns: (21pt, 1fr), [#text(fill: sea)[\[#n\]]], [#link(destination,body)])
]
#folio[研究预印本] #h(1fr) #small[2026 年 12 月 16 日   /   第一版]
#v(-4pt)
#line(length: 100%, stroke: .95pt + sea)
#v(13pt)
#text(font: "Noto Sans SC", size: 27pt, weight: "bold")[逐题同分，记忆何以不同？]
#v(2pt)
#text(size: 16pt, fill: sea)[有限状态记忆的分离与重构]
#v(1pt)
#text(size: 11.3pt, fill: muted)[What parity scorecards forget: Separation and reconstruction of finite-state memories]
#v(5pt)
#text(size: 13pt, weight: "bold")[vihi]
#v(8pt)

#block(inset: (x: 11pt), width: 100%)[
  #set text(size: 11.4pt)
  *摘要*　给一台确定性自动机连续输入独立公平比特。任取有限个历史位置，考察这些位的奇偶性。假设评价者拿到每道题在机器当前状态下的完整后验概率分布，能否据此预测机器在其他任务上的表现？我们构造两台强连通、可同步的 40 态机器。所有奇偶题的后验概率逐题同分布，但对于同一道平衡二元题，一台能完全作答，另一台的状态与答案独立。用无外部时钟的交错构造，互信息差扩大到 $k$ 比特，状态数为 $40^k$。只按各基任务分数加权，归一化均方误差的预测偏差可以任意接近 1。在强连通、可同步的机器中，该加权规则对所有标准化有限窗口任务精确成立，当且仅当机器等价于普通移位寄存器。反过来，若允许询问两个奇偶函数之和的平方分数，则至多 $2r^2+2r+1$ 次自适应精确查询就能恢复上述机器类中任意 $r$ 态机器的转移图，最远只需问到第 $r$ 位，也不必预先知道 $r$。
]

= 1. 第 128 题

让两台机器各自读入同一串公平硬币的结果，每次只能看新的一位和自己的当前状态。最近七位里，任选一个非空子集，问其中有奇数个还是偶数个 1。共 127 道题。把答案写成正负号，再加上常数函数，就得到七位上所有实值函数的一组正交归一基。

假设两台机器逐题同分。即使考官把每道题最优预测的整条分布都留下来，也看不出区别。第 128 题还有可能把它们分开吗？

#tab(columns: (1fr, 71pt, 71pt), align: (left, center, center),
  table.hline(stroke: hair),
  [*任务（允许最优读出）*], [*机器 M*], [*机器 N*],
  [复述倒数第 5 位], [81.25%], [81.25%],
  [回答倒数第 5、6 位的奇偶性], [59.375%], [59.375%],
  [*用最近四位选出一个旧位，复述它*], [*100%*], [*50%*],
  table.hline(stroke: hair))
#cap[*表 1*　精确正确率。两台机器都知道问的是哪一位。它们在不同的情形下记住了这一位。]

最后一题没有读取任何新输入。题库在函数空间里是完备的，逐题汇报却抹掉了预测之间的对应关系：哪些题恰好能在同一段历史上答对？我们先证明这一损失能有多大，再证明只改变提问方式，就能把整台机器从分数里还原出来。

#pagebreak()
= 2. 评价者到底看到了什么

输入 $X_t$ 是双向无限时间轴上的独立公平比特。机器有有限状态集 $Q$ 和两张确定转移表 $g_0,g_1:Q -> Q$，每步更新为 $Q_t=g_(X_t)(Q_(t-1))$。新输入与过去输入和先前状态独立。假设有向图强连通。我们使用它唯一且处处为正的平稳分布 $pi$。

若存在一个有限输入词，使所有初态在读完它后落入同一状态，就称机器*可同步*，称该词为同步词 \[1\]。在互不相交的等长区块上独立尝试，可知过去几乎必然出现过这个词。因此当前状态是历史的函数，但未必能从某个固定长度的窗口算出。

令 $B_i=X_(t-i+1)$，$S_i=2B_i-1$。对任意由正整数构成的有限滞后集 $U$，定义
$ chi_U=product_(i in U) S_i, quad Z_U=E[chi_U ∣ Q_t], quad C(Q): U |-> L(Z_U). $
空集对应常数 1。$L$ 表示概率分布。对非空 $U$，正号答案的后验概率是 $(1+Z_U)/2$。我们所说的“逐题成绩单” $C$ 为每道具名题目保留按 $pi$ 加权的完整分布，但没有跨题共用的状态标签，也不给出两个预测值的联合分布。

== 每道题单独看，保留了多少信息？

固定 $U$。对任何有限行动集和只依赖行动与奇偶答案的损失函数，在每个后验值上最小化条件期望损失，再按分布平均，就得到最优风险。因此成绩单给出的信息远多于正确率。

更强地，在 Blackwell 的统计实验比较意义下 \[2\]，对这个二元参数，观察状态与观察后验等价。从状态可直接算出后验。反过来，给定后验，按相应的条件分布随机抽取一个状态。因为给定后验后，二元答案与状态条件独立，抽得的状态与答案的联合分布和原来相同。关键在于：*每道题都可以使用不同的反向抽样规则。*

== 平方分数与记忆容量

允许读出状态的任意实函数，等价于对状态指示向量作线性读出。定义
$ R_Q(f)=E[E[f ∣ Q_t]^2], quad G_(U V)=E[Z_U Z_V]. $
正交投影给出最小均方误差 $E[f^2]-R_Q(f)$。对零均值、单位方差的任务，$R_Q$ 对应 Dambre 等人 \[3\] 在这种读出下定义的信息处理容量（取总体值）。Hülser 等人 \[4，式 (14)\] 用单项容量加权近似任务误差。第 6 节研究该近似在 Walsh 基下的总体版本。

不同奇偶函数的乘积均值为零，基函数数目又等于空间维数，故它们构成有限窗口上的正交归一基 \[5\]。当 $f=sum_U c_U chi_U$ 时，
$ R_Q(f)=c^top G c, quad 2G_(U V)=R_Q(chi_U+chi_V)-R_Q(chi_U)-R_Q(chi_V). $
原题彼此正交，投影后未必正交。逐项分数只给出对角线，两题之和则暴露交叉项。


#pagebreak()
= 3. 两台 40 态机器

#claim[定理 1][存在两台强连通、可同步的 40 态机器，逐题成绩单完全相同。对同一个平衡输入任务 $Y$，却有 $H(Y ∣ Q^M)=0$、$H(Y ∣ Q^N)=1$ 比特。每一个七位词都是两机的同步词。]

*构造。* 两台机器都存地址 $w=B_1+2B_2+4B_3+8B_4$，再查各自的掩码表 $m$ 决定保留 $B_5,B_6,B_7$ 中的哪些位。三位的掩码权重依次为 $1,2,4$，故 5 表示保留第 5、7 位。最后一行是同一道题 $Y=B_(h(w))$。题目在输入产生之前就已确定，不查机器状态。

#let m = (3,2,4,5,1,1,2,3,1,2,2,1,1,1,4,3)
#let n = (1,1,3,3,2,2,1,1,4,1,5,4,2,2,3,1)
#let target = (6,6,7,7,5,5,6,6,5,6,6,5,5,5,7,6)
#let row(a) = a.map(x => [#x])
#block[
  #set text(size: 11.6pt)
  #tab(columns: (51pt,) + (1fr,)*16, align: (x,y) => if x == 0 {left} else {center},
    table.hline(stroke: hair),
    [地址], ..row(range(16)),
    [$M$], ..row(m),
    [$N$], ..row(n),
    table.hline(stroke: hair),
    [$h$], ..row(target),
    table.hline(stroke: hair))
]
#cap[*表 2*　看地址 3。从旧到新写，1010011 与 0010011 只差被问到的第 7 位。机器 M 能区分这两段历史，机器 N 则把它们合并。]

== 在线更新为何可行？

写 $s=(B_5+2B_6+4B_7) " AND " m(w)$，其中 AND 是按位与。读入 $b$ 后，更新为
$ v=(2w+b) mod 16, quad
 (w,s) |-> (v,(2s+floor(w/8)) " AND " m(v)). $
刚移出地址的那一位可以直接从 $w$ 取得。其余新掩码要求的位必须已在旧状态中。对此有一个简短证书：对 $i=0,...,7$，把地址 $2i,2i+1$ 的掩码按位或，再右移一位，得到
$ M: (1,2,0,1,1,1,0,3), quad N: (0,1,1,0,2,2,1,1). $
每个结果都同时是 $m(i)$ 和 $m(i+8)$ 的子掩码，故检查覆盖全部转移。每个合法状态都来自一段七位历史，更新又与历史移位一致。因此七个新比特足以抹去初态，也可选词到达任一目标状态。12 个地址各另存一位，4 个地址各另存两位，合计 $12 dot 2+4 dot 4=40$ 态。平稳分布由 128 段等权历史诱导，不是 40 态等权。

== 为什么所有奇偶题都分不出来？

给定状态，没记录的位仍独立且公平。因此当所需位都在时 $Z_U$ 等于真实符号；缺任一位则为零。记全在的概率为 $p_U$。若涉及第 8 位或更旧的输入，$p_U=0$；否则该概率只取决于所问的旧位与掩码直方图。两行中掩码 1 到 5 的次数同为 $(6,4,3,2,1)$。非空奇偶题均值为零，故
$ Pr(Z_U=+1)=Pr(Z_U=-1)=p_U/2, quad Pr(Z_U=0)=1-p_U. $
这就证明了逐题同律。逐列对照可见，目标位始终在 M 的掩码内、N 的掩码外。地址与旧位独立，所以目标位本身公平，M 能确定它，而在 N 的每一个状态里它都仍然公平。#qed

#pagebreak()
= 4. 不借助外部时钟，把差距放大

#claim[定理 2][任给整数 $k>=1$，存在两台恰有 $40^k$ 态的强连通机器，任意 $7k$ 位词均可同步。它们的逐题成绩单相同。对于同一个均匀的 $k$ 位任务 $Y^((k))$，整串最优正确率和状态与任务间的互信息分别为
$ (p_"hit"^M,p_"hit"^N)=(1,2^(-k)), quad (I_M,I_N)=(k,0) " bit". $]

*证明。* 各取 $k$ 台相同基机。整机状态是有序元组。每读入一位 $b$，只更新最后一个分量，把它移到最前面：
$ (q_0,...,q_(k-1)) |-> (g_b(q_(k-1)),q_0,...,q_(k-2)). $
当 $k=1$ 时仅保留更新后的分量。观察时刻，第 $j$ 个分量读取的是全局历史中滞后位置为
$ j+1+k(i-1), quad i=1,2,..., quad 0<=j<k $
的子流。原因是旧元组的末位接收最新输入，成为首位，其余分量都恰好老了一步。

任意 $7k$ 个新输入都给每条子流提供七位，故整机也抹掉了初态。反过来，为各分量指定能到达它的七位词，交错起来，就能到达任何目标元组。因此状态数正好是 $40^k$，图强连通，也没有额外的相位状态或外部时钟。

子流独立，每条子流的历史和该分量的状态组成一对，这些对也相互独立。把全局题目 $U$ 分到各条子流，令 $U_j$ 收集该子流中对应的局部位置 $i$。条件均值分解为
$ E[chi_U ∣ q_0,...,q_(k-1)] = product_(j=0)^(k-1) Z_(U_j)(q_j). $
空因子取 1。两边各自的因子相互独立，且由定理 1 逐因子同分布，所以即便一道题横跨多条子流，乘积仍然同分布。最后把各条子流的查表答案拼起来。给定元组，M 一侧所有位均已知，N 一侧仍是独立公平比特。结论成立。#qed

== 成绩单给估计器留下多大误差？

即便把题目定义、$k$ 和完整逐题成绩单全给估计器，它也只能对两台机器报同一个数 $a$。因此最坏一侧的互信息绝对误差满足
$ max{abs(a-k),abs(a)} >= k/2. $
若估计器随机化，两个输出的分布仍相同，对三角不等式取期望即可得到相同下界。反过来，任何 $k$ 位任务的互信息都在 $[0,k]$ 内，恒报 $k/2$ 就达到该界。对这个固定任务，在所有 $40^k$ 态强连通可同步机器中，最小最坏绝对误差恰好是 $k/2$ 比特。

差距随状态预算增长：当 $r=40^k$ 时，差距为 $(log_2 r)/(log_2 40)$ 比特。这里的限制在评价接口上，两台机器的读出者都能任意使用各自的当前状态。


#pagebreak()
= 5. 一个交叉项定位一段记忆

令 $d_j(w)$ 表示地址 $w$ 下是否保留第 $j$ 位。单独问第 $j$ 位的平方分数，就是 $d_j$ 的均值。两台机器在每一行的均值都一样，但把图按地址展开，就能看出题目与记忆怎样错开。

#let tile(a, j, w) = {
  let saved = calc.rem(calc.quo(a.at(w), calc.pow(2,j - 5)),2) == 1
  let ask = target.at(w) == j
  let bg = if saved {sea} else {rgb("#eef1f2")}
  let color = if saved {white} else {rgb("#903b11")}
  block(fill: bg, width: 100%, height: 15pt)[
    #align(center+horizon, if ask {circle(radius: 2.7pt, fill: color)})
  ]
}
#let stripdata(a,name) = range(5,8).map(j => ([#name #h(3pt) #j],) + range(16).map(w => tile(a,j,w))).flatten()
#block(width: 100%, above: 12pt, below: 6pt)[
  #set text(size: 10.3pt)
  #grid(columns: (34pt,) + (1fr,)*16, gutter: 1.55pt, align: center+horizon,
    [$w$], ..row(range(16)), ..stripdata(m,[$M$]),
    grid.cell(colspan: 17, box(height: 3.5pt)), ..stripdata(n,[$N$]))
]
#cap[*图 1*　深色格表示保存，圆点表示题目要求。每一列对应一个地址。两幅图里的圆点走的是同一条路径：在 M 中全部落在已存位上，在 N 中全部落在缺失位上。]

== 只多记一个数，就能认出这对机器

取 $U={5}$、$V={1,5}$。同一段历史上的两个后验均值分别是 $S_5 d_5(w)$ 和 $S_1 S_5 d_5(w)$，相乘得 $S_1 d_5(w)$。两台机器都在十个地址记得第 5 位。其中 M 有六个奇地址、四个偶地址，N 则各五个。因此
$ G_(U V)^M=(6-4)/16=1/8, quad G_(U V)^N=(5-5)/16=0. $
两个对角项在两台机器上都是 $5/8$。所以两题之和 $chi_U+chi_V$ 在 M 上得 $3/2$，在 N 上得 $5/4$。这里是未归一化的平方分数，和的方差为 2。一个数区分的是这对特定机器，不是所有机器。

== 哪些交叉项足以恢复整张表？

推广到已知地址结构的机器：完整保存 $a$ 位地址，再从 $d$ 个旧位里保存地址选出的子集 $D(w)$。对任意旧位集 $J$，成绩单给出 $Pr(J subset.eq D(w))$。用容斥公式，对所有 $K supset.eq J$ 的分数按符号 $(-1)^(abs(K)-abs(J))$ 求和，就能得到 $Pr(D(w)=J)$。反方向由定理 1 的论证成立。由此，逐题成绩单所含的信息恰好是掩码直方图。

若要定位每一位保存在哪里，令 $A$ 遍历地址位的所有子集。把相应预测相乘，再对地址作 Walsh 反演，得到
$ G_({j}, {j} union A) = E[d_j(w) chi_A(w)], quad
 d_j(w) = sum_A G_({j}, {j} union A) chi_A(w). $
所以在对角线以外，$d(2^a-1)$ 个交叉项就够用，表 2 中只需 45 个。任给选位规则 $h$，其符号的平方分数与答案和状态的互信息（以比特计）都等于
$ 2^(-a) sum_w d_(h(w))(w). $
原因是保留时答案确定，否则仍然公平。第 7 节将去掉已知地址结构的假设。

#pagebreak()
= 6. 只用对角线，何时总能算对？

设 $f=sum_U c_U chi_U$ 零均值、单位方差。分别写出用对角线预测的归一化均方误差和真实误差：
$ hat(NMSE)(f)=1-sum_U c_U^2 G_(U U), quad NMSE(f)=1-c^top G c. $
左式是文献 \[4，式 (14)\] 在 Walsh 基下的总体版本。原文给出的是近似。我们检验它在输入分布完全匹配时的最坏误差，不对原文实验中的经验相关性作判断。

== 偏差可以任意接近 1

取 $f=2Y-1=sum_(j=5)^7 S_j bold(1)_({h(w)=j})$。每一项只含一个旧位。对地址上的指示函数用 Parseval 等式，所有涉及第 $j$ 个旧位的系数平方和就是 $Pr(h(w)=j)$。这些项的单题分数都是 $p_({j})$。三个旧位分别在 6、7、3 个地址被问到，在 10、7、3 个地址被保存。因此两台机器都有
$ sum_U c_U^2 G_(U U)=(6 dot 10+7 dot 7+3 dot 3)/16^2=59/128. $
预测误差均为 $69/128$，真实误差却分别是 0 和 1。现在让定理 2 中的 $k$ 个查表符号相乘，得到*一道*平衡二元题。不同子流的系数分解成乘积，单题分数也因独立性相乘。对两台机器，预测误差均为 $1-(59/128)^k$。但 M 的真实误差仍为零。于是预测偏差可以任意接近该尺度的最大值 1。

#claim[定理 3][对强连通、可同步的机器，对角加权在所有标准化的有限窗口任务上都精确，当且仅当存在 $m>=0$，使得机器在状态重命名后就是保存最近 $m$ 位的移位寄存器。]

*证明。* 先对两个不同非常数奇偶函数的归一化之和应用假设，得到相应交叉项为零。常数与其余各项的交叉项本来就是零。同步性保证状态可由历史确定，所以条件期望是历史 $L^2$ 空间中投向状态函数的正交投影 $P$。有限窗口函数在该空间中稠密，有限奇偶函数因而构成完整正交归一基。由 $G_(U V)=⟨chi_U,P chi_V⟩$ 和 $P^2=P$，矩阵为对角形意味着每个奇偶函数或被原样保留，或被投为零。

投影的秩为 $|Q|$，所以只保留有限多个奇偶函数。符号相乘对应掩码的对称差，保留下来的掩码构成 $F_2$ 上的向量空间。若能读出 $U$，把下一输入固定为零，在后继状态上读它，就能从当前状态读出 $L U={i-1:i in U,i>1}$，至多差一个已知符号。新输入独立且取零的概率为正，故这在几乎处处意义下成立。

若有非空掩码，取最远位置最大的一个，记该位置为 $m$。它和前 $m-1$ 次移位的最远位置依次递减，构成前 $m$ 位上的三角基。所以状态函数恰好是前 $m$ 位的全部函数，两个划分仅差重命名，更新只能是移位。只剩常数时 $m=0$。反之，寄存器恰好保留其已存位上的奇偶函数。#qed


#pagebreak()
= 7. 从分数反演未知机器

#claim[定理 4][未知的强连通可同步机器有 $r$ 个状态。每次可以选取掩码，询问精确的 $R_Q(chi_U)$ 或 $R_Q(chi_U+chi_V)$。至多 $2r^2+2r+1$ 次自适应查询即可确定 $r$ 及两张转移表，只差统一的状态重命名。无需事先知道 $r$，最远问到的滞后不超过 $r$。]

这是总体分数的查询次数上界，不是采样量或计算时间上界。两道奇偶题相加后是实值任务，不是另一个奇偶函数。通过极化公式，对和的评分给出 Gram 矩阵的一个元素。

我们采用加权自动机的前向空间基搜索思路 \[6，算法 1\]。区别在于，已知转移矩阵时可以直接生成向量，现在连向量本身都看不到，只能询问内积。即使由此找到了线性表示，还必须认出哪些向量才是机器的真实状态。

== 第一步：把奇偶掩码变成可达的行向量

*证明。* 以 $T_b$ 表示输入 $b$ 对应的行转移矩阵，记
$ P=(T_0+T_1)/2, quad D=(T_1-T_0)/2, quad Delta=diag(pi). $
对每个掩码定义行向量
$ a_U(q)=E[chi_U bold(1)_({Q_t=q})]=pi(q) Z_U(q), quad a_emptyset=pi. $
于是 $G_(U V)=a_U Delta^(-1) a_V^top$，即在一个正定内积下的 Gram 矩阵。写 $U^+={i+1:i in U}$。按最新输入位分情况可得
$ a_(U^+)=a_U P, quad a_(U^+ union {1})=a_U D. $
从空掩码反复用这两种扩展就能生成全部掩码。它们的行张成空间包含 $pi$，并且对右乘 $P,D$ 封闭，因而对 $T_0=P-D$、$T_1=P+D$ 也封闭。同步词把 $pi$ 送到一点分布，强连通性再使所有一点分布均可到达。因此张成空间的维数是 $r$。

事实上，$span{a_U}=span{pi T_w : w " 为输入词"}$，因为两对矩阵能互相线性表示。满维条件正是 Berlinkov 和 Szykuła \[7，判据 1\] 的平稳向量同步判据。这里仅使用了刚刚直接证明的一个方向。

== 第二步：在看不见的基底上学出两个线性变换

把 $a_emptyset$ 作为第一个基向量入队。依次处理每个已入选向量的两个扩展。对候选向量 $x$，询问平方范数，并用两题之和取得它与当前各基向量的内积行 $h$。若现有基的 Gram 矩阵为 $K$，则投影残差的平方为
$ norm(x)^2-h K^(-1) h^top. $
若为正，就把 $x$ 加入基并入队；若为零，记下坐标 $h K^(-1)$，以后在末尾补零。入选者的坐标是对应的单位行向量。队列清空时，空间对两种扩展封闭，所以恰有 $r$ 个向量入选。

#pagebreak()
= 8. 从坐标认出真实状态

一共至多测试 $2r$ 个候选，每个候选需要一个平方范数和至多 $r$ 个和的分数，另计初始范数一次。深度 $s$ 的入选者有 $s$ 个更早入选的祖先，所以基向量深度至多 $r-1$，测试的最远滞后至多 $r$。把真实基向量叠成矩阵 $A$。记录下的坐标逐行给出了 $A P A^(-1)$ 和 $A D A^(-1)$，因而无需知道 $A$ 本身就能得到 $C_b=A T_b A^(-1)$。

== 第三步：找出一点分布

记 $C_w,T_w$ 为按读入顺序连乘的矩阵，空词对应单位矩阵。枚举 $C_0,C_1$ 的不同乘积，直到发现秩一矩阵。每个乘积都通过同一基变换对应一个确定映射，故最多有 $r^r$ 个。可同步保证存在秩一乘积。对应的 $T_w$ 每行都恰有一个 1，其余为零；秩一意味着所有行都是同一个一点分布。

记 $e_1$ 为基坐标里的首个单位行。因为 $e_1 A=pi$，所以 $e_1 C_w$ 正是一点分布的坐标。从这里出发，反复右乘 $C_0,C_1$ 直到不再出现新向量。可达向量都对应一点分布，强连通保证 $r$ 个都出现，基可逆保证不同的点不会合并。以这些向量为状态命名，就得到了原机器的两张带标签转移表。#qed

恢复转移后，从其平稳分布出发，抽取任意长的有限输入窗口并运行机器，可以确定状态与窗口的联合分布。因此也能计算任意该窗口任务的互信息。这里用到了机器结构的恢复，并未把一般带噪信道的互信息等同于平方分数。

== 不枚举输入词的替代办法

#claim[命题 5][在定理 4 的条件下，由最终基的 Gram 矩阵和学出的两张矩阵，可构造一个矩阵空间。它的公共左特征方向归一化后，恰好是各个一点分布的坐标。]

*证明。* 最终的 $K=A Delta^(-1) A^top$。从 $K^(-1)$ 出发，对 $B |-> C_b^top B C_b$ 的两个变换反复扩基，直到维数不再增加，得到最小封闭线性空间 $𝒮$。确定转移不会把一行分到两个去处，所以任意行 $v$ 满足 $T_b^top diag(v) T_b=diag(v T_b)$。于是
$ 𝒮=span{C_w^top K^(-1) C_w : w " 为输入词"}
  ={A^(-top) diag(v) A^(-1):v in R^r}. $
第二个等号来自 $v=pi T_w$ 这批行张成全空间。因 $pi$ 处处为正，$K 𝒮$ 恰由所有 $A diag(v) A^(-1)$ 构成。对角矩阵能分开任意两坐标，故公共左特征方向恰为 $e_q A^(-1)$ 张成的直线。对该空间的一组基逐次细分特征子空间即可求得它们。又因非常数奇偶函数均值为零，有 $A bold(1)=e_1^top$，故各目标行首坐标为 1，尺度唯一确定。再右乘 $C_b$ 即得转移。#qed


#pagebreak()
= 9. 适用边界与复算

*为什么要求同步？* 取三个状态，令 $c$ 为三循环。比较两对转移 $(I,c)$ 和 $(c,c^(-1))$。两机都强连通，平稳分布都均匀。由于每一步只是置换，给定任何有限输入词，状态仍均匀。非常数奇偶题的后验均值都为零，连两题之和的分数都一样。两图却不同构，因为只有前者在输入 0 时原地不动。此时第二步找到的维数是 1，而不是隐藏的状态数 3。

*还不能由此推出什么？* 重构依赖精确判定 Gram 残差是否为零，本文没有给出有限样本下的稳定性保证，也未证明查询次数或 40 态见证最小。定理 3 分类的是对角加权公式，不能把它读成对所有非线性估计器的分类。

== 程序核验与形式化范围

用 Python 3.10 或更高版本运行 `verify.py`。程序枚举 128 段等权历史，逐个检查合并后的状态是否具有一致后继，用有理数复算逐题后验律、交叉项和误差预测。重构函数只拿到评分函数；完成后再由独立比对步骤核对每个状态的两个后继。下表只计重构时实际询问的不同分数。

#tab(columns: (1fr,.7fr,1fr,1fr,1.25fr), align: center,
  table.hline(stroke: hair),
  [*机器*], [*秩*], [*最远滞后*], [*查询次数*], [*转移核对*],
  [$M$], [40], [8], [2,212], [80 / 80],
  [$N$], [40], [8], [2,217], [80 / 80],
  table.hline(stroke: hair))

随附的 Lean 4.36.0 源码覆盖分离构造。`MathlibEnv.V6R22` 下的 `spec40_gram_summary` 给出交叉项算例。`MathlibEnv.V6R23` 下的 `rotWindowZ_eq_rotZ` 连接真实窗口与乘积，`rotating_scorecard_separation` 汇总任意 $k$ 的分离，`rotMI_eq_mutualInfo` 核对互信息定义。`ExtraReview.missedMI` 证明确定性估计器的误差下界。第 6–8 节的对角规则分类与重构以本文的数学证明为据，未列为 Lean 成果。

#text(size: 10.4pt)[*研究分工*　vihi 提出研究问题并主导项目。OpenAI 的 ChatGPT 参与数学推导、核查和写作。DeepSeek 执行组参与构造与 Lean 形式化。]

== 参考文献
#block[
  #set text(size: 10.2pt)
  #set par(leading: .35em, justify: false)
  #bib(1, "https://doi.org/10.4213/rm10005e")[M. V. Volkov. Synchronization of finite automata. _Russian Mathematical Surveys_ *77* (2022), 819–891.]
  #bib(2, "https://doi.org/10.1214/aoms/1177729032")[D. Blackwell. Equivalent comparisons of experiments. _Annals of Mathematical Statistics_ *24* (1953), 265–272.]
  #bib(3, "https://doi.org/10.1038/srep00514")[J. Dambre, D. Verstraeten, B. Schrauwen and S. Massar. Information processing capacity of dynamical systems. _Scientific Reports_ *2* (2012), 514.]
  #bib(4, "https://doi.org/10.1515/nanoph-2022-0415")[T. Hülser, F. Köster, K. Lüdge and L. Jaurigue. Deriving task specific performance from the information processing capacity of a reservoir computer. _Nanophotonics_ *12* (2023), 937–947.]
  #bib(5, "https://doi.org/10.1017/CBO9781139814782")[R. O’Donnell. _Analysis of Boolean Functions_. Cambridge University Press, 2014, Chapter 1.]
  #bib(6, "https://arxiv.org/abs/2009.01217")[S. Kiefer. Notes on equivalence and minimization of weighted automata. arXiv:2009.01217 (2020).]
  #bib(7, "https://arxiv.org/abs/1412.8363")[M. Berlinkov and M. Szykuła. Algebraic synchronization criterion and computing reset words. arXiv:1412.8363 (2014).]
]
