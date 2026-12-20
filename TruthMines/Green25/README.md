# A stretched exponential upper bound for Green’s Problem 25

For a coloring of $[N]=\{1,\ldots,N\}$, let $V$ be the set of all $x+y$ with
$x\ne y$ and $x,y$ of the same color. [Green, Problem 25](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.25)
asks how many colors still guarantee $|V|\ge N/10$.

**Result.** For every $\varepsilon>0$ and positive integer $A$, for all
sufficiently large $N$ there is a coloring with

$$
k \le \exp((\log N)^{4/5+\varepsilon}), \qquad A|V|<N.
$$

This is [green25_stretched](Main.lean). Taking $A=10$ bounds the first
failure of Green’s inequality. Nonempty fibers give at most $k$ classes.
Splitting classes to any larger count up to $N$ can only remove sums.
The exact threshold remains open.

The [Formal Conjectures entry](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/25.lean)
records Kitamura’s $23/40$ power. The closer comparison is
[arclyu-art, adaptive energy layers, §§2–3](https://github.com/arclyu-art/green25-lean-partial/blob/425ad903cb95801ae220e50be38ef23ce103ba77/paper/0020-adaptive-energy-layers.md).
That note obtains $\exp((2\log 2+o(1))\log N/\log\log N)$ and identifies
a limitation of using a single lower energy layer to contain all midpoints.
For $0<\varepsilon<1/5$ our exponent in the exponential is of smaller order.
We use many different tests for the midpoint. The pair itself determines
which test it fails.

## The construction

Write integers in $[0,M)$ as $d$ digits in base $2^L$, so $M=2^{Ld}$.
Record the parity of every digit. At each bit level also record a label of
the binary word of length $d$ across the digits. By [greedy coloring](Code.lean),
$1+(d+1)^h$ labels suffice per level to ensure that different words with
the same label differ in more than $h$ places. We take $hL=8d$.

At level $j=0,\ldots,L-1$ let $m=2^j$. Split each block of $2m$ consecutive
digit values into halves. Use the normalized distance

$$
R_j(v)=\frac{|(v\bmod 2m)+1/2-m|}{m}.
$$

Call a coordinate near the cut when $R_j(v)<1/L$. Counting the cell
centers on either side gives a proportion at most $2/L$, including for
small blocks. Mark a vector exceptional if at **any** level the sum of
distances or the number of near coordinates differs from its mean by at
least $d/L^2$. The [finite exponential moment estimate](Concentration.lean)
and a union bound give an exceptional set $E$ of size at most
$4LM\exp(-d/(4L^4))$.

Consider distinct nonexceptional vectors with the same labels. Parity
ensures their coordinatewise midpoint is integral. At their highest
differing bit level every coordinate pair lies in a common block, and
more than $h$ pairs straddle the cut. Each endpoint has at most $3d/L$
near coordinates. Hence more than $2d/L$ pairs straddle the cut with both
distances at least $1/L$. On such a pair the distance of the midpoint
falls below the average by the smaller distance. On every other pair it
is at most the average by convexity within the block. The total drop
exceeds $2d/L^2$, so the midpoint belongs to $E$.
See [Geometry](Geometry.lean) and [Cube](Cube.lean).

## All interval lengths

Suppose $2N\le M$ and set $n=Ld$. Translate by $0\le t<M-N$ and color
the points whose translates avoid $E$. Each new sum lies in
$H_t=\{1\le s\le 2N:\lfloor s/2\rfloor+t\in E\}$, identifying vectors
with their encoded integers. For a set $U$ of still uncovered points,
let $B_t=\{x\in U:x+t\in E\}$. Each fixed point or sum contributes for
at most $|E|$ shifts. If $(2+2An)|E|<M-N$, averaging gives a shift with

$$
2N|B_t|+(|U|+1)An|H_t| < N(|U|+1).
$$

Thus at most half the points remain uncovered and $An|H_t|<N$.
After $n$ such steps all points are covered since $N<2^n$. Using separate
palettes at the steps gives $A|V|<N$. This [transfer](Transfer.lean)
works even when $M/N$ is arbitrarily large.

Finally let $L=t^r$, $d=t^{4r+1}$, and $h=8t^{3r+1}$. The exceptional
fraction is at most $4L\exp(-t/4)$, so the averaging condition holds
for large $t$. The [color bound](Parameters.lean) including the step
labels is $(d+1)^{12d}$. For the least $t$ with $2N\le 2^{t^{5r+1}}$,
the logarithm of this bound is
$O_r((\log N)^{(4r+1)/(5r+1)}\log\log N)$. Choosing $r$ sufficiently
large in terms of $\varepsilon$ proves the result.
