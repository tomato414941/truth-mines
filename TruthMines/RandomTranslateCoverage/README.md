# The optimal fraction covered by translates of a random set

**Draft.** The proposed proof below is written out in full. Machine checking is partial.

* [Profile.lean](Profile.lean) proves the deterministic coverage bounds from the finite block estimates, including the numerical errors. It also proves the full conclusion conditional on `SimultaneousBlockProbability`. [Backward.lean](Backward.lean) gives the precise simultaneous events, with a universal quantifier over each later representative before optimizing.
* [Thinning.lean](Thinning.lean) and [Privacy.lean](Privacy.lean) prove the three-lines argument and (3) for the actual discrepancy polynomial. [Sample.lean](Sample.lean), [Variation.lean](Variation.lean) and [Labels.lean](Labels.lean) give the exact expectation, coordinate sensitivity and finite labeling model.
* [Concentration.lean](Concentration.lean) proves real and complex bounded differences for uniform words. [Mixing.lean](Mixing.lean) proves both Fourier bounds. [Representatives.lean](Representatives.lean) constructs the family in (4), including its asymptotic parameters.
* [PrivateCount.lean](PrivateCount.lean) proves the finite multiscale count under scalar inequalities. It uses [Candidates.lean](Candidates.lean), [Net.lean](Net.lean), [Encoding.lean](Encoding.lean) and [ListCount.lean](ListCount.lean). [RareRows.lean](RareRows.lean) proves the conditional count for (5) for any given family and Fourier approximation. [Slice.lean](Slice.lean) gives the transfer to a uniform set at a cost of at most two.
* The remaining gap is `simultaneous_block_probability` in [Main.lean](Main.lean). This includes regularity of the prefixes, specializing the numerical bounds for the scales and exceptional rows, partitioning and counting over the outside rows at each cut, and establishing (6) and (7) simultaneously with (5). The main theorem still depends on this unfinished proof.

## Statement and relation to Green's Problem 39

Write $G=\mathbb Z/N\mathbb Z$, $L=\log k$, $h=\log L$ and $D=N/k^2$.
For all sufficiently large $k$, suppose
$$
 D\ge 1,\qquad C\ge 1,\qquad D e^{2C} h^{20}\le L.
$$
Choose $A$ uniformly among the $k$-subsets of $G$. With probability at least
$1-1/h$, **simultaneously** for all integers $0\le b\le CN/k$,
$$
 (1-1/h)e^{-kb/N}
 \le \min_{|B|\le b}\frac{|G\setminus(A+B)|}{N}
 \le e^{-kb/N}. \tag{1}
$$
In particular, at $k=\lfloor\sqrt N\rfloor$ the optimal covered fraction
for $b=\lfloor c\sqrt N\rfloor$ is $1-e^{-c}+o(1)$ for each fixed $c>0$.
Even $(1/2-o(1))\sqrt N\log\log N$ translates leave holes with high probability
(take $2C=h-21\log h$). For fixed $0<\eta<1$, the conclusion for all fixed
budgets $b=O(N/k)$ also holds at
$k=\lfloor\sqrt{N/(\log N)^{1-\eta}}\rfloor$.

[Green's Problem 39](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=20)
asks about $100\sqrt p$ translates in a prime cyclic group and mentions
smaller source sizes. [Jordan](https://conjectures.io/results/4c981fff-af7e-4fc8-bb2e-9fe13fd7f632)
disproved the fixed-budget statement.
[Basdekis's parameterization](https://github.com/jbasdekis7/green-39-translate-covering-lean/blob/main/docs/DERIVATION.md)
gives a positive fraction $\gamma_d$ of holes for every fixed integer budget
$d\lfloor\sqrt p\rfloor$. With $u=d+1$ and $l=2u^2+1$, its equation (4)
gives $\gamma_d=(l-u^2)/(128(u+1)\binom{l+u}{u+1})$ in the linear-hole bound.
In (1) the fraction at this budget is $(1-o(1))e^{-d}$.
The [exponent report](https://github.com/jbasdekis7/green-39-translate-covering-lean/blob/main/docs/EXPONENT_REPORT.md)
also gives the $e^{-C}+o(1)$ expected fraction for **preselected** shifts.
That expectation alone does not bound the best adaptive choice.
Theorem 4.7 of [Bollobás, Janson and Riordan](https://arxiv.org/abs/0910.3815)
works with $N\le k^{1+\delta/7}$, $0<\delta<1$.
The advances sought here are the sharp relative
estimate for the optimal fraction, its uniformity up to growing budgets, and
its validity below square-root size. The logarithmic gap to the general greedy
bound $\tau(A)\le(N/k)H_k$ for the least number of translates needed to cover remains. So does the fixed-exponent question $k=\lfloor p^\theta\rfloor$
for $0<\theta<1/2$.

## Proof outline

A fixed choice of translates has the right expected coverage. The obstacle
is that their locations can depend on the sampled set. We charge a small
penalty for adding translates. At an optimum every translate must have an
unusually large private contribution, even after a short final block of
the source has been hidden. This limits the number of possible optima given
the earlier rows. A thinning argument detects private contributions from
partial lists of shifts. The quantitative ingredient is Hadamard's
three-lines theorem on two tangent circles.

We replace the shifts on the hidden block by a representative from a much
smaller, deterministic family. Fourier approximation controls the chance
of losing coverage in this operation. Repeating backwards, we obtain a
sequence of representatives whose coverage is controlled by ordinary
concentration. The exponential penalty keeps track of the budget as we
reoptimize at every step.

## Setup

Use $k$ independent uniform rows $a_i\in G$. We work on outcomes with
distinct rows. We bound the probability of a bad **and** distinct outcome in
the independent model. Conditioning on distinctness at the end costs a
factor of at most two since the probability of a repeated pair is at most
$\binom{k}{2}/N$.

Let $T=\lfloor CN/k\rfloor$. Throughout, $C\le h$, $1\le D\le L$,
$T\le hLk$ and $N\le k^2 L$. Write $\langle f\rangle=N^{-1}\sum_x f(x)$.
For a row set $P$ and shifts $B$ put
$$
 r_{P,B}(x)=\sum_{a\in P}1_B(x-a),\quad
 U_{P,B}=1_{\{r_{P,B}=0\}}.
$$
When rows can repeat the sum counts indices. In products of indicators
$U$ a repeated row has no additional effect.

With failure probability $o(1/h)$, on distinct outcomes the following hold
for all prefixes $P$ of the sample.
* For every nontrivial character $\chi$,
  $|\sum_{a\in P}\chi(a)|\le \sqrt{k}L$.
* For every $v\ne 0$, $|P\cap(P+v)|\le L^2$.

The first follows by Hoeffding on real and imaginary parts and a union
bound. For the second, the directed edges $a\to a+v$ on distinct rows
have in-degree and out-degree at most one. More than $L^2$ edges give
$s=\lfloor L^2/4\rfloor$ vertex-disjoint edges by greedy selection,
including when $v$ has order two. For fixed $v$ their probability is at
most $k^{2s}/(s!N^s)\le 1/s!$ by counting collections of disjoint ordered
pairs of indices. Sum over $v$. Call such a prefix regular.

## Counting the candidates for a regular prefix

Fix a regular prefix $P$ of size $u$ and an arbitrary weight
$W:G\to[0,1]$. Define the private contribution of $b\in B$ by
$$
 d_b(P,B)=\sum_{a\in P} W(a+b)U_{P,B\setminus\{b\}}(a+b).
$$
We claim that the number of $B$ of size at most $T$ such that
$$
 d_b(P,B) - u\langle WU_{P,B}\rangle\ \ge k/L
       \qquad(b\in B) \tag{2}
$$
is at most $\exp(O(T h^2))$, uniformly in $P,W$.

For each such $B$ and $b\in B$ form the polynomial
$$
 f_b(z)=k^{-1}\sum_{a\in P}W(a+b) z^{r_{P,B\setminus\{b\}}(a+b)}
      -(u/k)\langle W z^{r_{P,B}}\rangle.
$$
On the closed unit disc its modulus is at most 2, and $f_b(0)\ge 1/L$.
For $0<t\le 1/2$ let $M_t$ be the maximum modulus of $f_b(1-t+tz)$
over $|z|\le1$. Then
$$
 M_t\ge \lambda_t:=(2L)^{-1/t}. \tag{3}
$$
Indeed $w\mapsto(w-1)/(w+1)$ maps $\Re w\ge0$ into the unit disc,
$1$ to $0$, and $\Re w=(1-t)/t$ onto the boundary of the smaller
disc except for its tangency point. For $t<1/2$ three-lines bounds
$|f_b(0)|$ by $2^{1-t/(1-t)} M_t^{t/(1-t)}$. The endpoint $t=1/2$
follows directly.

Take $t_0=2^{-n}\in[h^2/L,2h^2/L)$ and $t_i=2^it_0$ up to
$t_{n-1}=1/2$. For each scale $t$ we will find a small subset $S_t$
which, together with a list computed from it, contains all of $B$.
For this scale write $D_t=1/t$ and give each element of $B$ an
independent uniform label in $\{1,2,\ldots,D_t\}$. Retain the elements
with label 1. Thus each element is retained with probability exactly $t$.
For any known $S$, define
$$
 Y_{S,z}(b)=k^{-1}\sum_{a\in P} W(a+b)z^{r_{P,S\setminus\{b\}}(a+b)}
        -(u/k)\langle W z^{r_{P,S}}\rangle.
$$
This score excludes $b$ from its own local count, even if it is sampled.
For each fixed $b,z,t$ the expectation for $S=S_t$ is exactly
$f_b(1-t+tz)$. At a point with $j$ contributing shifts the expected
power is $(1-t+tz)^j$ by independence. Changing the label of $b$
affects only the second term. Changing any other label affects at most
$L^2$ summands in the first term by regularity and at most $u$ in
the second. The change in $Y$ is at most $2 L^2/k+2k/N$.
For each $B,b,t$ fix a maximizing $z$ in (3) before sampling.
Since $\lambda_t\ge k^{-o(1)}$ uniformly in these scales, bounded
differences on the two components gives
$$
 \Pr\big[|Y_{S_t,z}(b)-f_b(1-t+tz)|>\lambda_t/4\big]
 \le 4\exp(-k^{1-o(1)}).
$$
At this scale the chance of any failure over $b$ is less than $1/2$.
Markov's inequality gives $|S_t|\le2tT$ with probability at least $1/2$.
Hence one sample satisfies both conditions. We do this separately for
each scale.

For any $S$ of size at most $T$, the function
$z\mapsto Y_{S,z}(b)$ on the unit disc is Lipschitz with constant
$T L^2/k + kT/N\le L^5$. This follows from
$|z^j-w^j|\le j|z-w|$ and the same intersection count.
Take a fixed $\lambda_t/(4L^5)$-net in that disc of size
$O(L^{10}/\lambda_t^2)$. For each of its points Parseval and the first
regularity bound imply
$$
 \sum_{b\notin S}|Y_{S,z}(b)|^2\le N L^2/k.
$$
Indeed, for $b\notin S$ the test is the centered sum of the common
function $x\mapsto W(x)z^{r_{P,S}(x)}$ over the translate, divided by
$k$. Its nonconstant Fourier multipliers have modulus at most $L/\sqrt k$
and removing $b\in S$ from the sum of squares can only decrease it.
Hence, given $S_t$, all of $B\setminus S_t$ lie in a known list of
size at most $O((N/k)L^{12}\lambda_t^{-4})$, taking the union over
net points of those $b\notin S_t$ with
$|Y_{S_t,z}(b)|\ge\lambda_t/2$.

Include $S_t$ itself in the list. The resulting list contains all
of $B$, including the next sample $S_{2t}$, whether or not the two samples
are nested. Set $S_1=B$. A list of size $M$ has at most
$\exp(w m + M e^{-w})$ subsets of size at most $m$, for any $w\ge0$.
Indeed each such subset has weight at least $e^{-wm}$, and the sum of
weights $e^{-w|S|}$ over all subsets is $(1+e^{-w})^M$.

First specify $S_{t_0}$ from $G$ at log cost at most
$2t_0 T\log N+1=O(T h^2)$ using $w=\log N$. For each dyadic
step, specify $S_{2t}$ from the enlarged list computed from $S_t$.
Its size cap is $4tT$, including the last step. The list bound is
$M\le 2tT+O(T L^{12}(2L)^{4/t})$ since $T\ge N/(2k)$.
Take $w=32h/t$ so $M e^{-w}\le T$ eventually and the cost per
step is $O(Th)$. There are $O(h)$ steps. This proves the claimed
count. Only the existence of one encoding for each $B$ was used.

In the notation of `private_family_count`, take $J=L^2$,
$A=\sqrt k L$, $c=4L^2/k$, $r=\lambda_t/4$ and $d=r/L^5$.
The concentration exponent $r^2/(16Tc^2)$ is $k^{1-o(1)}$.
The net size in `disc_net` is bounded by $(4/d+1)^2$, by choosing one
point of the closed disc per occupied square of side $d/2$.

## Replacing shifts on a hidden block

Set
$$
 m=\lceil e^C h^7\rceil,\quad \xi=e^{-2C}h^{-10},\quad
 \alpha=h^{-2},\quad \rho=e^{-C}h^{-2}.
$$
Partition the indices into $m$ consecutive blocks of sizes as equal as
possible. Each size $s$ is at most $2k e^{-C}h^{-7}$.

There is a deterministic family $\mathcal R$ of at most
$\exp(O(k^{1/3}L))$ shift sets, and a map $B\mapsto R(B)\in\mathcal R$
for all $|B|\le T$, with $|R(B)|=|B|$ and
$$
 \max_\chi\left|\sum_{b\in B}\chi(b)-\sum_{b\in R(B)}\chi(b)\right|
    \le 2 |B| k^{-1/8}. \tag{4}
$$
For each nonempty $B$ a word of length $\lceil k^{1/3}\rceil$
sampled uniformly with replacement from $B$ can approximate all the
character averages to $k^{-1/8}$ by Hoeffding and a union bound.
Choose one such word for each $B$. For each word and cardinality use
one actual set with that description as representative. The empty set
can be assigned an arbitrary word because its size distinguishes it.
Thus the family has at most $(T+1)N^{\lceil k^{1/3}\rceil}$ elements.
In `eventually_approximates`, the total failure bound for one input set
is $4N\exp(-\lceil k^{1/3}\rceil k^{-1/4}/64)<1$ for large $k$.

Consider a block $Q$, the prefix $P$ before it, and
$W=\prod_{i>j}U_{Q_i,R_i}$, where $j$ is the block index and
the later blocks $Q_i$ are assigned arbitrary $R_i\in\mathcal R$.
Condition on all rows outside $Q$. For regular $P$, for any fixed $B$
satisfying (2) put $F=WU_{P,B}$ and $R=R(B)$. For a fresh uniform row
$a$ let
$$
 Z(a)=\frac{k}{N}\left(\sum_{b\in B}F(a+b)-\sum_{b\in R}F(a+b)\right).
$$
We have $|Z|\le C$ and $\langle |Z|^2\rangle\le4 C^2 k^{-1/4}$
by (4) and Parseval applied to $F$. Thus
$\Pr[|Z|>\xi/2]\le k^{-1/5}$ eventually. To have
$\sum_{a\in Q}|Z(a)|>k\xi$ needs at least
$q=\lceil k\xi/(2C)\rceil$ exceptional rows. If $q\le s$ this
has probability at most
$$
 (ek/q)^q k^{-q/5}\le\exp(-q L/6)
$$
since $\log(k/q)=O(h)$. It is impossible if $q>s$.

The finite count in `replacement_failure_count` uses the unnormalized
row threshold $r=N\xi/(2k)$ and $e=\lfloor N k^{-1/5}\rfloor$. With
$I$ indexing the candidates and later assignments, the count of bad
injective words is at most $|I|\binom{s}{q}e^q N^{s-q}$ when $q\le s$,
and zero otherwise. Divide by $N^s$ before conditioning on distinctness.

This estimate survives the union over all candidates for that $P,W$,
all assignments of later representatives, and all blocks. Indeed,
$$
 qL\ \gg\ k e^{-2C} h^{-11} L \ \ge\ D k h^9,
 \qquad T h^2\le D k h^3,\qquad m k^{1/3}L=k^{1/3+o(1)}.
$$
Here $\gg$ allows an absolute constant factor. For clarity, at any fixed cut, conditional on any outside rows with regular
prefix, the bound for **any** violating pair of candidate and later assignment is
$$
 |\mathcal R|^{m-j}\exp(O(Th^2)-qL/6).
$$
We take this union before deciding which representatives to use.
Neither distinctness of the entire sample nor the adaptive choices are
part of the conditioning. With failure
probability $o(1/h)$ the following therefore holds simultaneously
whenever the prefix is regular and (2) holds.
$$
 \langle F r_{Q,B}\rangle \le \langle F r_{Q,R}\rangle + \xi. \tag{5}
$$

Two more estimates hold with failure probability $o(1/h)$.
For every block and representative,
$$
 \langle r_{Q,R}-1_{Q+R}\rangle\le (s C/k)^2 + \xi. \tag{6}
$$
For every tuple of representatives and $v=\sum_j |Q_j||R_j|/N$,
$$
 \left\langle\prod_j U_{Q_j,R_j}\right\rangle\ge e^{-v}-2\xi. \tag{7}
$$
For (6) count unordered pairs of hits at each point to bound the
expected excess by $\binom{s}{2}(|R|/N)^2$. For (7) the expectation is
$\prod_j(1-|R_j|/N)^{|Q_j|}\ge e^{-v}-O(C^2/k)$.
Changing one row changes either statistic by at most $2C/k$.
Bounded differences gives tails at deviation $\xi$ of size
$\exp(-\Omega(k\xi^2/C^2))=\exp(-k^{1-o(1)})$.
There are at most $\exp(k^{1/3+o(1)})$ choices to check.
For the uniform version in Lean, $sC/k\le 2e^{-C}h^{-6}$ implies
$(sC/k)^2+\xi\le 2\xi$ for large $k$.

## Deterministic backward argument

Now fix distinct rows satisfying all these estimates. At stage $j$ let
$V_j=Q_1\cup\cdots\cup Q_j$ and $n_j=|V_j|$. For any assignment of
later representatives, let $W$ be as above, and let
$v_j=\sum_{i>j}|Q_i||R_i|/N$. Consider the minimum
$$
 M_j=\min_{|B|\le T}
  e^{v_j+(n_j+\alpha k)|B|/N}\big(\langle WU_{V_j,B}\rangle+\rho\big).
$$
Start with $j=m$ and no later representatives. Given a minimizing $B$
at stage $j\ge 1$, put $P=V_{j-1}$, $Q=Q_j$, $s=|Q|$ and
$H=\langle WU_{V_j,B}\rangle$. Comparing to $B\setminus\{b\}$,
for each $b\in B$,
$$
 d_b(V_j,B)\ge N(e^{(n_j+\alpha k)/N}-1)(H+\rho)
       \ge(n_j+\alpha k)(H+\rho).
$$
The change in weighted holes upon deletion is exactly $d_b(V_j,B)/N$
since the rows are distinct. Removing $Q$ loses at most $s$ from this
private contribution, while $\langle WU_{P,B}\rangle\le H+sC/k$.
Consequently
$$
 d_b(P,B)-|P|\langle WU_{P,B}\rangle
 \ge \alpha k\rho-(1+C)s\ge k/L.
$$
The last inequality follows from $s\le 2ke^{-C}h^{-7}$,
$C\le h$ and $e^{2C}\le L$. Thus (2) holds even though $B$ was
chosen using the hidden rows.

Assign $R_j=R(B)$. For $F=WU_{P,B}$, (5) and (6) imply
$$
 \begin{aligned}
 H &=\langle F U_{Q,B}\rangle
 \ge \langle F\rangle-\langle F r_{Q,B}\rangle\\
 &\ge \langle F U_{Q,R_j}\rangle-(s C/k)^2-2\xi.
 \end{aligned}
$$
Using the same $B$ as a competitor in the next minimum preserves
the exponent exactly, because $|R_j|=|B|$. It is at most
$(1+\alpha)C\le C+1$. Hence
$$
 M_j\ge M_{j-1}-e^{C+1}\big((s C/k)^2+2\xi\big).
$$
For the final tuple, (7) gives $M_0\ge 1-2e^C\xi$.
As $\sum_j (|Q_j| C/k)^2\le 2e^{-C}h^{-7} C^2$,
we obtain $M_m\ge1-O(h^{-3})$.
For any $B$ with $|B|\le T$, writing $x=k|B|/N$, this yields
$$
 e^x \langle U_{V_m,B}\rangle\ge
 e^{-\alpha C}(1-O(h^{-3}))-e^C\rho\ge 1-1/h
$$
for large $k$, since $C\le h/2$.
This proves the lower bound simultaneously for all the budgets.
All failure probabilities together are $o(1/h)$ even after conditioning
on distinctness. For the upper bound, $b$ independent uniform shifts
leave expected fraction $(1-k/N)^b\le e^{-kb/N}$ for every source
of size $k$. Some realization attains at most this expectation.
Discarding repeated shifts gives the stated cardinality convention.
