#set document(title: "What parity scorecards forget", author: "vihi",
  keywords: ("finite automata", "memory capacity", "Walsh functions", "system identification"))
#let ink = rgb("#17242c")
#let sea = rgb("#075963")
#let muted = rgb("#485d68")
#let rule = rgb("#9db4b7")
#let wash = rgb("#edf5f4")
#let sans = "Libertinus Serif"
#let hair = 0.5pt + rule
#let small(body) = text(font: sans, size: 9pt, fill: muted, body)
#let folio(body) = text(font: sans, size: 9.2pt, fill: sea, weight: "bold", body)
#set page(paper: "a4", margin: (x: 26mm, top: 23mm, bottom: 22mm),
  header: context if counter(page).get().first() > 1 [
    #small[WHAT PARITY SCORECARDS FORGET] #h(1fr) #small[FINITE-STATE MEMORY]
    #v(-5pt)
    #line(length: 100%, stroke: hair)
  ],
  footer: context [
    #line(length: 100%, stroke: hair)
    #v(-5pt)
    #small[vihi   /   Preprint   ·   December 2026] #h(1fr) #folio[#counter(page).display("1")]
  ])
#set text(font: "Libertinus Serif", size: 12pt, lang: "en", fill: ink)
#set par(justify: true, leading: .67em, spacing: .82em)
#set math.equation(numbering: none)
#show math.equation: set text(font: "New Computer Modern Math", size: 1em)
#show math.equation.where(block: true): set block(above: .69em, below: .69em)
#show heading.where(level: 1): it => block(above: 1em, below: .82em)[
  #text(size: 18pt, fill: sea, weight: "bold", it.body)
]
#show heading.where(level: 2): it => block(above: .92em, below: .48em)[
  #text(size: 13.1pt, weight: "bold", it.body)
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
#folio[PREPRINT] #h(1fr) #small[16 December 2026   /   Version 1]
#v(-4pt)
#line(length: 100%, stroke: .95pt + sea)
#v(12pt)
#text(size: 30pt, weight: "bold", tracking: -.015em)[What parity scorecards forget]
#v(1pt)
#text(size: 16pt, fill: sea)[Separation and reconstruction of finite-state memories]
#v(6pt)
#text(size: 12.5pt, weight: "bold")[vihi]
#v(9pt)

#block(inset: (x: 12pt), width: 100%)[
  #set text(size: 11.6pt)
  *Abstract.* Consider a deterministic automaton driven by independent fair bits. For every finite parity of its input history, an evaluator receives the entire distribution of the posterior probability given the present state. We construct two strongly connected, synchronizing automata with 40 states each for which these distributions agree task by task. Yet one state determines a fixed, balanced Boolean target and the other is independent of it. A clock-free product gives an exact $k$-bit information gap with $40^k$ states. A diagonal predictor of squared error can miss by arbitrarily close to one, even with matched inputs and exact population scores. For synchronizing machines it is exact on all tasks if and only if the state is an ordinary shift register up to relabeling. Conversely, squared scores for single parities and sums of two suffice to reconstruct any strongly connected synchronizing $r$-state machine up to relabeling. At most $2r^2+2r+1$ adaptive queries of lag at most $r$ are needed, with no prior knowledge of $r$.
]
#v(3pt)
= 1. The 128th question

Give two machines the last seven tosses of a fair coin, one at a time. Ask for the parity of every nonempty subset of these tosses. There are 127 questions. Together with the constant, their signed answers form an orthonormal basis for *every* real-valued task on this window. Suppose they tie on each question, even if the examiner keeps the full distribution of the optimal forecast. Can the next question still separate them?

#align(center)[
  #tab(columns: (1fr, 73pt, 73pt), align: (left, center, center),
    table.hline(stroke: hair),
    [*Task, with optimal state readout*], [*Machine M*], [*Machine N*],
    [Recall the fifth most recent bit], [81.25%], [81.25%],
    [Report the parity of bits five and six], [59.375%], [59.375%],
    [*Recall one bit selected by the newest four*], [*100%*], [*50%*],
    table.hline(stroke: hair))
]
#cap[*Table 1.* Exact success probabilities. Both machines know which bit is requested. Whether they still have its value depends on the address.]

The last question uses no extra input. What the examiner has lost is the alignment of the forecasts: on which histories is each question answerable? We first make this loss maximal in a pair of online machines. We then show how a small change to the experiment recovers even the labeled transitions, up to a common renaming of the states.

The distinction is between two kinds of completeness. The questions span the space of targets. Their separately reported scores do not specify the action of the prediction operator on that space.

#pagebreak()
= 2. What the evaluator sees

Let $X_t$ be independent fair bits indexed by integer time. A machine has a finite state set $Q$, two maps $g_0,g_1: Q -> Q$, and update $Q_t=g_(X_t)(Q_(t-1))$. Fresh inputs are independent of the previous state and past inputs. The directed graph is strongly connected. We use its unique stationary law $pi$, which has full support. A machine is _synchronizing_ if some finite input word sends all initial states to the same state \[1\]. Such a word occurs almost surely in the past: disjoint blocks give independent trials. Hence the current state is a function of the past, although no fixed window need suffice.

Write $B_i=X_(t-i+1)$ and $S_i=2B_i-1$. For a finite set $U$ of positive lags, put
$ chi_U=product_(i in U) S_i, quad Z_U=E[chi_U ∣ Q_t], quad C(Q): U |-> L(Z_U). $
Here $chi_emptyset=1$; $L$ denotes a probability law. For a nonempty $U$ the posterior probability of a positive answer is $(1+Z_U)/2$. The scorecard $C$ retains the law for each named $U$, with state weights $pi$. It includes neither a state identifier shared across questions nor the joint law of two forecasts.

== A statistical experiment for each parity

For a fixed $U$, the law of $Z_U$ determines every optimal expected loss for decisions about $chi_U$ with a finite action set: minimize the posterior expected loss at each value of $Z_U$, then average. More strongly, the state and its posterior are equivalent experiments for this binary parameter in the sense of Blackwell \[2\]. One direction computes $Z_U$ from the state. For the reverse, sample a state from its conditional law given $Z_U$. This reproduces the joint law with $chi_U$, since the binary answer is conditionally independent of the state given its posterior. That reverse randomization can depend on $U$.

== Squared scores and memory capacity

We allow all real functions of the state, equivalently linear readout of its indicator vector. Define
$ R_Q(f)=E[E[f ∣ Q_t]^2], quad
  G_(U V) = E[Z_U Z_V]. $
The minimum mean squared error is $E[f^2]-R_Q(f)$ by orthogonal projection. For a centered unit-variance task, $R_Q$ is the population squared capacity in the setting of Dambre et al. \[3\] with these indicators. Hülser et al. \[4, Eq. (14)\] use weighted individual capacities to approximate task error. Section 5 examines the corresponding population diagonal rule for Walsh inputs. We keep the test and scoring distributions identical throughout.

For any finite window the characters form an orthonormal basis \[5\]: distinct characters have product of mean zero, and their count equals the dimension. For $f=sum_U c_U chi_U$, linearity gives
$ R_Q(f)=c^top G c, quad G_(U U)=R_Q(chi_U). $
The scorecard knows every diagonal entry. It need not know the others. Orthogonality of two targets does not imply orthogonality of their projections. If the evaluator instead observes the scores of their sums, polarization gives
$ 2 G_(U V) = R_Q(chi_U+chi_V)-R_Q(chi_U)-R_Q(chi_V). $


#pagebreak()
= 3. A forty-state witness

#claim[Theorem 1.][Two strongly connected, synchronizing 40-state machines have identical parity scorecards. For the same balanced bit $Y$ of their input, $H(Y ∣ Q^M)=0$ and $H(Y ∣ Q^N)=1$ bit. Every word of length seven resets both machines.]

*Construction.* Both machines store the address $w=B_1+2B_2+4B_3+8B_4$. A table $m$ specifies which of $B_5,B_6,B_7$ to retain: their mask weights are $1,2,4$, respectively. In particular, mask 5 retains bits five and seven. The bottom row is one task, $Y=B_(h(w))$, fixed before the input is drawn; it consults neither state.

#let m = (3,2,4,5,1,1,2,3,1,2,2,1,1,1,4,3)
#let n = (1,1,3,3,2,2,1,1,4,1,5,4,2,2,3,1)
#let target = (6,6,7,7,5,5,6,6,5,6,6,5,5,5,7,6)
#let row(a) = a.map(x => [#x])
#block[
  #set text(size: 11.6pt)
  #tab(columns: (51pt,) + (1fr,)*16, align: (x,y) => if x == 0 {left} else {center},
    table.hline(stroke: hair),
    [Address], ..row(range(16)),
    [$M$], ..row(m),
    [$N$], ..row(n),
    table.hline(stroke: hair),
    [$h$], ..row(target),
    table.hline(stroke: hair))
]
#cap[*Table 2.* The mask histograms coincide. At address 3, for example, the words 1010011 and 0010011 (oldest bit first) differ only in the requested bit. $M$ separates them and $N$ merges them.]

*Proof: online realizability.* Write $s=(B_5+2B_6+4B_7) " AND " m(w)$, with bitwise operations. On input $b$ the update is
$ v=(2w+b) mod 16, quad
 (w,s) |-> (v,(2s+floor(w/8)) " AND " m(v)). $
For this to work, each requested bit other than the one just leaving the address must already be retained. Here is a short certificate. For $i=0,...,7$ take the bitwise union of the two masks at $2i,2i+1$ and shift right once. The results are
$ M: (1,2,0,1,1,1,0,3), quad N: (0,1,1,0,2,2,1,1). $
Each entry is a submask of both $m(i)$ and $m(i+8)$. This checks all transitions. Every admissible pair $(w,s)$ occurs for some seven-bit history. The update agrees with shifting that history, so seven new bits erase the initial state and can reach any desired state. Twelve addresses retain one extra bit and four retain two, giving $12 dot 2+4 dot 4=40$ states. The stationary law is the image of uniform histories, not the uniform law on states.

*Proof: forecasts.* Given a state, the unrecorded bits are independent and fair. Thus $Z_U$ is the true sign if all required bits are present and zero otherwise. For nonempty $U$ let $p_U$ be the probability of full retention. It vanishes for lags beyond seven. Otherwise it depends only on the old bits requested and the mask histogram: the counts for masks 1 through 5 are $(6,4,3,2,1)$ on both rows. Since $E[chi_U]=0$,
$ Pr(Z_U=+1)=Pr(Z_U=-1)=p_U/2, quad Pr(Z_U=0)=1-p_U. $
This proves equality of all marginal laws. In each column the requested bit belongs to $M$ and not to $N$. The address uses none of the old bits, so the requested bit is fair, determined by $Q^M$, and fair conditional on every $Q^N$. #qed

#pagebreak()
= 4. Amplification without a clock

#claim[Theorem 2.][For each integer $k>=1$, two strongly connected machines on $40^k$ states, each reset by every word of length $7k$, have the same parity scorecard. A common uniform $k$-bit target $Y^((k))$ has the following optimal exact-match probabilities and mutual informations:
$ (p_"hit"^M,p_"hit"^N)=(1,2^(-k)), quad (I_M,I_N)=(k,0) " bits". $]

*Proof.* Use $k$ copies of the same base machine. The entire state is an ordered tuple; on receiving $b$ perform
$ (q_0,...,q_(k-1)) |-> (g_b(q_(k-1)),q_0,...,q_(k-2)). $
For $k=1$ only the updated component remains. At the observation time, component $j$ has read the substream with lags
$ j+1+k(i-1), quad i=1,2,..., quad 0<=j<k. $
Indeed, the old last lane takes the new bit and becomes the first, while all other lanes age by one. Any $7k$ new bits supply seven fresh bits per lane, so the final tuple is independent of the initial tuple. Conversely, interleaving chosen seven-bit histories reaches every tuple. This proves the state count and strong connectivity. No phase variable is stored or supplied.

The substreams are independent. In stationarity, the pairs consisting of each lane's history and its state are therefore independent too. Write $U_j$ for the local indices $i$ whose corresponding global lag lies in $U$. Conditional on the tuple, the global forecast factors:
$ E[chi_U ∣ q_0,...,q_(k-1)] = product_(j=0)^(k-1) Z_(U_j)(q_j). $
An empty factor is one. The factors on each side are independent and match in law coordinate by coordinate by Theorem 1. The products consequently have identical laws, including for parities spanning many lanes. Finally, concatenate the $k$ selector answers. Conditional on the tuple they are either all known or independent fair bits. The displayed performance follows. #qed

== What no estimator can infer

Give an estimator the task definition, $k$, and the complete marginal scorecard. For these two machines its numerical answer $a$ must be the same, so
$ max{abs(a-k),abs(a)} >= k/2. $
For a randomized answer the same bound holds for worst-case expected absolute error by the triangle inequality. Since the constant $k/2$ attains this bound for every $k$-bit target, this is the exact minimax error over these machines and, equally, over the larger class of strongly connected synchronizing machines with $40^k$ states for this target.

For a state budget of $r=40^k$, the gap is $k=(log_2 r)/(log_2 40)$ bits. It is a statement about the information discarded by the report. Both decoders already have unrestricted access to their own current state.


#pagebreak()
= 5. A cross term locates a memory

Let $d_j(w)$ indicate whether the machine retains old bit $j$ at address $w$. The score for the singleton parity on $j$ is the mean of $d_j$. In Table 2 that mean agrees for every $j$, but the functions themselves differ. The figure shows what each histogram has averaged away.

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
#cap[*Figure 1.* Dark cells are stored; dots are requested. Each column represents one address. The dots follow exactly the same path in both panels. All sixteen are on stored cells in $M$ and all sixteen are on missing cells in $N$.]

== A single entry separates the machines

Take $U={5}$ and $V={1,5}$. The two posterior means are $S_5 d_5(w)$ and $S_1 S_5 d_5(w)$, evaluated on the same history. Their product is $S_1 d_5(w)$. Both machines store bit five at ten addresses. For $M$, six of those addresses are odd and four are even. For $N$, five are odd and five are even. Thus
$ G_(U V)^M=(6-4)/16=1/8, quad G_(U V)^N=(5-5)/16=0. $
Both diagonal entries are $5/8$ on either machine. The score of $chi_U+chi_V$ is therefore $3/2$ on $M$ versus $5/4$ on $N$. These are unnormalized scores; the sum has variance two. This single cross term distinguishes the pair, not every pair of automata.

== A small set of entries recovers the table

More generally, suppose the state consists of $a$ address bits and a subset $D(w)$ of $d$ old bits selected by that address. For each set $J$ of old bits the marginal score is $Pr(J subset.eq D(w))$. Inclusion–exclusion recovers the entire mask histogram: for a particular $J$, sum those scores over $K supset.eq J$ with signs $(-1)^(abs(K)-abs(J))$. Conversely the histogram determines the scorecard by the argument of Theorem 1.

To learn *where* each old bit is kept, take $A$ to be any subset of the address positions. Then
$ G_({j}, {j} union A) = E[d_j(w) chi_A(w)], quad
 d_j(w) = sum_A G_({j}, {j} union A) chi_A(w). $
The first equality multiplies the two forecasts; the second is Walsh inversion on the address. Thus $d(2^a-1)$ additional entries suffice beyond the diagonal, just 45 in Table 2. In particular, for any address-dependent choice $h$, the quantity
$ 2^(-a) sum_w d_(h(w))(w) $
is both the squared score of the selected sign and the mutual information in bits about the selected bit. Indeed, its conditional law is a point mass when retained and fair otherwise. Here the address positions are known. Section 7 dispenses with that assumption.

#pagebreak()
= 6. When are diagonal predictions exact?

For a centered target $f=sum_U c_U chi_U$ of unit variance, define its diagonal prediction and its true normalized mean squared error by
$ hat(NMSE)(f) = 1-sum_U c_U^2 G_(U U), quad NMSE(f) = 1-c^top G c. $
This is the population Walsh analogue of the approximation in \[4, Eq. (14)\]. We test worst-case accuracy with matched inputs, not the empirical correlations reported there.

== An error approaching one

Take $f=2Y-1=sum_(j=5)^7 S_j bold(1)_({h(w)=j})$. The squared Walsh coefficients involving old bit $j$ sum to $Pr(h(w)=j)$ by Parseval on the address bits. No term has two old bits. Each term involving $j$ scores $p_({j})$. The target frequencies are $(6,7,3) ÷ 16$ and retention frequencies are $(10,7,3) ÷ 16$, so both machines give
$ sum_U c_U^2 G_(U U) = (6 dot 10 + 7 dot 7 + 3 dot 3)/16^2 = 59/128. $
The predicted error is $69/128$; the true errors are zero and one. Now take the product of the $k$ lane signs from Theorem 2, a *single* balanced Boolean sign. Walsh coefficients factor over disjoint lanes, and individual squared scores multiply by independence. The predicted error is $1-(59/128)^k$ on both machines. Machine $M$ still has zero error. Thus absolute prediction error can approach one, the largest possible value on this scale.

#claim[Theorem 3.][For a strongly connected synchronizing machine, the rule is exact for all centered unit-variance finite-window targets iff the state is the last $m$ bits up to relabeling, for some $m>=0$.]

*Proof.* Exactness on normalized sums of two distinct nonconstant parities makes every corresponding cross term zero. The constant already has zero cross terms. Synchronization makes conditional expectation an orthogonal projection $P$ on the history space $L^2$, with range the functions of state. Finite parities form a complete basis there, since finite-window functions are dense in the history space. Because $G_(U V)=⟨chi_U,P chi_V⟩$, diagonality and $P^2=P$ force each character to be either retained exactly or killed.

Only finitely many are retained, since the range has dimension $|Q|$. Their masks form a vector space over $F_2$ by multiplication of signs. If a mask $U$ is retained, fix the next input to zero and evaluate its readout on the successor state. Up to a known sign this reads $L U={i-1:i in U, i>1}$ from the present state. Both inputs have positive probability, so this holds almost surely. Thus the mask space is closed under $L$.

Choose a retained mask with maximum lag $m$, if any is nonempty. It and its first $m-1$ shifts have distinct largest lags and form a triangular basis on the first $m$ bits. All and only functions of those bits are therefore state functions. The partitions coincide up to renaming; the update is necessarily the shift. Constants alone give $m=0$. Conversely a register projects onto exactly the characters on its stored bits. #qed


#pagebreak()
= 7. Reconstructing the machine from scores

#claim[Theorem 4.][Suppose an unknown strongly connected synchronizing machine has $r$ states. An oracle returns exact $R_Q(chi_U)$ or $R_Q(chi_U+chi_V)$ for chosen masks. At most $2r^2+2r+1$ adaptive calls with no lag beyond $r$ suffice to determine $r$ and both transition maps up to simultaneous state relabeling. The procedure need not know $r$.]

This is a bound on population queries, not on samples or computation time. A sum of two characters is a real target, not a new parity. Its squared score provides a Gram entry by polarization. We use a forward-space basis search as in weighted automata \[6, Algorithm 1\]. Unlike a learner given numerical transition matrices, we see only inner products. The key remaining issue is to recover actual states rather than an arbitrary linear realization.

== Step 1. Turn parity masks into reachable rows

*Proof.* Write $T_b$ for the deterministic row transition matrix on input $b$. Put $P=(T_0+T_1)/2$, $D=(T_1-T_0)/2$ and $Delta=diag(pi)$. For each mask define the row
$ a_U(q)=E[chi_U bold(1)_({Q_t=q})]=pi(q) Z_U(q), quad a_emptyset=pi. $
Thus $G_(U V)=a_U Delta^(-1) a_V^top$, the Gram matrix for a positive definite inner product on rows. Write $U^+={i+1:i in U}$. Conditioning on the newest bit gives
$ a_(U^+)=a_U P, quad a_(U^+ union {1})=a_U D. $
These two extensions generate all masks from the empty mask. The row span contains $pi$ and is stable under $P,D$, hence under $T_0=P-D$ and $T_1=P+D$. A reset word sends $pi$ to a point mass; appending suitable words reaches every other point mass by strong connectivity. Therefore the span has dimension $r$.

In fact $span{a_U}=span{pi T_w : w " a word"}$, since the two pairs of operators are invertible linear combinations of one another. Full dimension is precisely the stationary-vector synchronization criterion of Berlinkov and Szykuła \[7, Criterion 1\]. We need only the easy direction just proved.

== Step 2. Learn both linear maps in an implicit basis

Start a queue with $a_emptyset$ as the first basis row. For each accepted row test its two extensions. For a candidate $x$, query its squared norm and its inner products $h$ with all current basis rows. If $K$ is their Gram matrix and $h$ is a row, the squared residual is
$ norm(x)^2-h K^(-1) h^top. $
If positive, append $x$ to the basis and queue. If zero, record its coordinates $h K^(-1)$, padded later by zeros. An accepted row has its unit coordinate vector. On termination the span is stable under both extensions, so exactly $r$ rows were accepted.

At most $2r$ candidates each need one norm and at most $r$ sum scores, besides the initial norm. A basis row at depth $s$ has $s$ earlier ancestors. Thus accepted depths are at most $r-1$, and tested masks have lag at most $r$. If $A$ stacks the true basis rows, the recorded coordinates give $A P A^(-1)$ and $A D A^(-1)$, hence $C_b=A T_b A^(-1)$, without revealing $A$ itself.

#pagebreak()
= 8. From coordinates to labeled transitions

== Step 3. Identify point masses

For a word $w$, write $C_w$ and $T_w$ for products in reading order, including the identity for the empty word. Enumerate products of $C_0,C_1$ until one has rank one. There are at most $r^r$ distinct products because each is similar, by the same change of basis, to a deterministic map. A rank-one product exists by synchronization. Its counterpart $T_w$ has one nonzero entry per row, equal to one, so all rows must be the same point mass.

Let $e_1$ be the first unit row in basis coordinates. Since $e_1 A=pi$, the vector $e_1 C_w$ represents that point mass. Starting there, close under right multiplication by $C_0$ and $C_1$. Every reached row represents a point mass; all $r$ occur by strong connectivity. Distinct point masses have distinct coordinates. Naming these rows as states gives exactly the original labeled transition graph up to renaming. #qed

This result also identifies the stationary joint law of the state and every finite input window: start in the recovered stationary distribution, draw the window and run the transitions. The conclusion about mutual information uses the recovered machine. A quadratic score alone need not determine mutual information for general noisy channels.

== An alternative that does not enumerate words

A rank-one product is convenient for the proof but finding it by enumeration can be expensive. There is a direct way to obtain the same state coordinates.

#claim[Proposition 5.][Under Theorem 4’s hypotheses, the point masses are the normalized common left eigenvectors of a matrix space computable from the basis Gram matrix and the two learned maps.]

*Proof.* For the final basis, $K=A Delta^(-1) A^top$. Form the smallest linear space $𝒮$ of matrices containing $K^(-1)$ and closed under $B |-> C_b^top B C_b$ for both inputs. Compute it by extending a basis until the dimension stabilizes. For any row $v$, determinism gives $T_b^top diag(v) T_b=diag(v T_b)$, since no row splits between two destinations. Consequently
$ 𝒮 = span{ C_w^top K^(-1) C_w : w " a word" }
    = { A^(-top) diag(v) A^(-1) : v in R^r }. $
Indeed the middle expression produces the span with $v=pi T_w$, and these rows span the whole space by Step 1.

As $pi$ is positive, $K 𝒮$ consists of all $A diag(v) A^(-1)$. The common left eigenlines are precisely those spanned by $e_q A^(-1)$: diagonal matrices separate every pair of coordinates. They can be found by successive eigenspace refinement on a basis of this space. The row masses satisfy $A bold(1)=e_1^top$, since all nonconstant parities have zero mean. Hence each required row has first coordinate one, fixing its scale. Multiplication by $C_b$ now gives the two transitions. #qed


#pagebreak()
= 9. Scope and reproducibility

*Why synchronization matters.* On three states let $c$ be a three-cycle. Compare the transition pairs $(I,c)$ and $(c,c^(-1))$. Both machines are strongly connected, with uniform stationary law. Conditioning on any finite word leaves that law uniform because every update permutes the states. Every nonconstant forecast is zero; even all pair scores agree. The graphs cannot be isomorphic since only the first has identity on input zero. In this case Step 2 finds rank one, not the three hidden states.

*What remains open here.* The reconstruction uses exact zero tests for Gram residuals. Neither robustness to sampling error nor a tight query lower bound follows. Forty states give a witness, not a minimality theorem. Theorem 3 classifies the diagonal formula, not all imaginable nonlinear uses of a marginal scorecard.

== Finite checks and formal scope

Run `verify.py` with Python 3.10 or later. The script enumerates uniform seven-bit histories, checks that the update is well defined on every cell, and recomputes the laws, mixed moment and error prediction using rational arithmetic. Reconstruction receives only a score function. After learning, a separate check matches both labeled successors at every state. Counts below include distinct oracle calls made in reconstruction, not validation.

#align(center)[
  #tab(columns: (1fr, .7fr, .97fr, .85fr, 1.4fr), align: center,
    table.hline(stroke: hair),
    [*Machine*], [*Rank*], [*Max lag*], [*Queries*], [*Edges matched*],
    [$M$], [40], [8], [2,212], [80 / 80],
    [$N$], [40], [8], [2,217], [80 / 80],
    table.hline(stroke: hair))
]
The accompanying Lean 4.36.0 sources formalize the separation, not the entire paper. In `MathlibEnv.V6R22`, `spec40_gram_summary` gives the two-task calculation. In `MathlibEnv.V6R23`, `rotWindowZ_eq_rotZ` relates the product to finite windows, `rotating_scorecard_separation` packages the arbitrary-$k$ construction and `rotMI_eq_mutualInfo` identifies its information functional. `ExtraReview.missedMI` gives the deterministic estimator lower bound. The diagonal analysis and reconstruction in Sections 6–8 are mathematical proofs here, not Lean claims.

#text(size: 10.3pt)[*Contributions.* vihi initiated the research and directed the project. OpenAI’s ChatGPT assisted with mathematical development, checking and writing. DeepSeek agents contributed to the constructions and Lean formalization.]

== References
#block[
  #set text(size: 10.4pt)
  #set par(leading: .4em, justify: false)
  #bib(1, "https://doi.org/10.4213/rm10005e")[M. V. Volkov. Synchronization of finite automata. _Russian Mathematical Surveys_ *77* (2022), 819–891.]
  #bib(2, "https://doi.org/10.1214/aoms/1177729032")[D. Blackwell. Equivalent comparisons of experiments. _Annals of Mathematical Statistics_ *24* (1953), 265–272.]
  #bib(3, "https://doi.org/10.1038/srep00514")[J. Dambre, D. Verstraeten, B. Schrauwen and S. Massar. Information processing capacity of dynamical systems. _Scientific Reports_ *2* (2012), 514.]
  #bib(4, "https://doi.org/10.1515/nanoph-2022-0415")[T. Hülser, F. Köster, K. Lüdge and L. Jaurigue. Deriving task specific performance from the information processing capacity of a reservoir computer. _Nanophotonics_ *12* (2023), 937–947.]
  #bib(5, "https://doi.org/10.1017/CBO9781139814782")[R. O’Donnell. _Analysis of Boolean Functions_. Cambridge University Press, 2014, Chapter 1.]
  #bib(6, "https://arxiv.org/abs/2009.01217")[S. Kiefer. Notes on equivalence and minimization of weighted automata. arXiv:2009.01217 (2020).]
  #bib(7, "https://arxiv.org/abs/1412.8363")[M. Berlinkov and M. Szykuła. Algebraic synchronization criterion and computing reset words. arXiv:1412.8363 (2014).]
]
