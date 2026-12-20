# Two different budgets for the two pairs in Erdős 160

**Draft.** The argument below proposes
$$
 h(N) \le \exp\big(O((\log N)^{32/43}(\log\log N)^2)\big).
$$
Here $h(N)$ is the least number of colors on $[1,N]$ giving at least three
colors on every proper four-term arithmetic progression. See
[Erdős 160](https://www.erdosproblems.com/160). The exponent is strictly
below $3/4$ since $128<129$. This would improve
[Pokulevskii's thin-shell bound](https://github.com/555tery/palomar-formalization/tree/3bba89d23510420d35233921c1bc1a0ac5fd8077/erdos160-upper)
with log palette $O((\log N)^{3/4}(\log\log N)^{1/4})$.
The asymptotic order remains open. The Lean target is in [Upper.lean](Upper.lean).
The proof is under development.

## Where the saving comes from

In the thin-shell construction the outer pair of a putative ABBA
progression selects a family. The inner pair has a list of blocks
meeting every dangerous family. On one block in the list the progression
step must be nonzero. Previously the inner record specified every
coordinate of every listed block to high accuracy.

Instead use **two** records on each block. The expensive record is used
only at the listed blocks of the inner pair. The cheap record is used on
all blocks of the outer pair. Each vertex carries both kinds of data
since its role is unknown. A second construction inside a block uses a
long list for the inner record and a very short list for the outer
record. The latter can even afford to try every shift used by the former.
This is what allows fewer blocks at the first level.

## 1. Unequal lists

We use a variant of the list orientation argument of
[Davis, §1](https://itsdavis.com/solved-conjectures/results/ruzsa-uniform-progressions/coloring/)
and the [score formulation of Zhu](https://github.com/vzhu08/math-results/blob/main/results/progression-coloring/SELECTION.md).
Write $p$ for the number of positions and $0<\delta<1/4$ for a gap.
Assume $1/\delta$ is polynomial in $p$. Suppose $a,b$ are polynomial in $p$,
$\min(a,b)\delta/\log p\to\infty$ and
$$
 ab\delta^2\ge C p\log p
$$
for a sufficiently large constant $C$ depending on the polynomial bounds.
There exist maps assigning lists $L(X),R(X)$ of lengths at most $a,b$ to each
$X\in[0,1]^p$. If the mean of $Y-X$ is at least $\delta$, some position
in $L(X)$ or $R(Y)$ has $|Y_i-X_i|>\delta/16$.

Round each score down to a multiple of $1/M$ for $M=\lceil64/\delta\rceil$.
The two costs of a rounded vector are its mean and one minus its mean.
On each side use keys $u$ on the same mesh up to $1-\delta/2$. For length
$d$ on that side and key $u$, sample independently
$$
 \left\lceil e^{\delta d/8}(1-u)^{-d}\right\rceil
$$
lists of $d$ independent uniform pairs in $[p]\times[M]$. An entry
$(i,j)$ passes when $j/M$ exceeds the rounded score on the left,
or is at most the rounded score on the right. All entries must pass.
At cost at most $u$, the expected number of passing lists is at least
$e^{\delta d/8}$. With probability tending to one every such request
has at least half that many choices, by the binomial lower tail and a
union bound over $\exp(O(p\log p))$ requests.

At any vector call a list bad if the corresponding cost is at least
$u+\delta/2$ and it passes after the threshold is relaxed by
$\delta/8$ in its favor. The expected number at this key is at most
$2e^{\delta d/8}(1-3\delta/8)^d\le 2e^{-\delta d/4}$.
Over all keys on the side it is at most $e^{-\delta d/5}$ eventually.
Independence gives probability at most $e^{-s\delta d/5}$ of $s$ or more
bad lists, by summing products over $s$-subsets. Thus we can also require
fewer than $\lceil\delta b/32\rceil$ bad left lists and fewer than
$\lceil\delta a/32\rceil$ bad right lists at every vector. This uses the
product bound on $a,b$.

Orient the complete bipartite graph of list indices by independent fair
coins. At every eligible request choose a passing list pointing to all
opposite bad lists there. Its chance of success per passing candidate is
at least $2^{-\delta d/32}$, independently over those candidates. The
failure bound $\exp(-e^{\delta d/8}2^{-\delta d/32}/2)$ permits the same
union bound. Use the smallest eligible key on each side, or an empty
list if there is none. For the stated gap both relevant keys exist.
If every selected score differed by at most $\delta/16$, the rounded
differences there would be below $\delta/8$. The left list at $X$ would
be bad at $Y$ and the right list at $Y$ bad at $X$, forcing their edge
both ways. This proves the assertion.

## 2. A block with a cheap outer record

Take a large square integer $t$, $k=t^{11}$, $n=10^8 k^2$, $r=t$ and
$p=n/r=10^8 t^{21}$. Consider integer vectors of length $n$ with entries
of absolute value at most $\exp(O(k))$. There are two labels $I,O$ with
log palette sizes
$$
 O(kn\log t/t),\qquad O(k^2(\log t)^2)
$$
respectively such that for any four such vectors
$x,y=x+h,z=x+2h,w=x+3h$,
$$
 I(y)=I(z),\quad O(x)=O(w)\quad\Longrightarrow\quad h=0.
$$
Split each vector into $p$ subblocks of length $r$. Include all squared
subblock norms in $I$, once, at cost $O(pk)$. For a collision the
univariate quadratic in each subblock gives
$$
 \|x_i\|^2-\|y_i\|^2=2\|h_i\|^2.
$$
No outer norm header is required. Use all dyadic scales $U$ needed to
ensure $n\le\|h/U\|^2<4n$ for some scale whenever $h\ne0$.
There are $O(k)$ scales including those below 1. At each scale write
$v$ for the vector divided by $U$, and $g=h/U$ for the putative step.
All subsequent estimates on $g$ refer to the active scale.

### A bound on each coordinate

Put $H=t\sqrt t$. At each vertex choose a displacement of the bin
boundaries among $0,\sqrt t,\ldots,(t-1)\sqrt t$ such that at most
$3n/t$ coordinates of $v$ are within $\sqrt t$ of a boundary of the
width-$H$ bins. This follows by averaging. Include the displacement in
$I$. Form the word of bin indices modulo $10n$. Give this word a color
distinguishing any two distinct words at Hamming distance at most
$\lceil 7n/t\rceil$. A greedy coloring uses log palette
$O((n/t)\log t)$ by the size of a Hamming ball. Include this color in $I$.

At the active scale at most $4n/t$ coordinates of $g$ exceed $\sqrt t$
in magnitude. Thus the inner words coincide. Since each coordinate step
is at most $2\sqrt n$, equal bin indices modulo $10n$ give equal integer
bin indices. Hence every coordinate of $g$ has magnitude at most $H$.

### Modular scores with a shift chosen only by the inner vertex

Use the continuous $t$-periodic function $f$ given by
$f(u)=u/t$ for $0\le u\le t-1$ and
$f(u)=(t-1)(t-u)/t$ for $t-1\le u\le t$. Its Lipschitz constant is
at most one. For each shift $s=0,\ldots,t-1$ the score vector at $v$ is
$$
 F_s(v)_i=f(\|v_i\|^2/B-s),\qquad B=4r t^3.
$$
Choose one shift at the inner vertex for which at most $3p/t$ arguments
modulo $t$ are in $[t-2,t)$. This again follows by averaging. Mark
those positions in $I$. Also mark $L(F_s(v))$ there for this shift.
In $O$ mark $R(F_s(v))$ for **every** shift. Use §1 with
$$
 \delta=1/(4t^4),\qquad a=p/t,\qquad b=\lceil C' t^9 \log t\rceil
$$
for a sufficiently large constant $C'$. Store each mark's position and
the floors of $t^4 v_j$ modulo $100nt^4$ for all its coordinates $j$.
Store the shift with the inner data. Use ordered, padded lists.

At a collision, for any of the marked positions on the relevant pair
we have $\|g_i\|^2\le r/t^8$. Indeed the coordinate differences before
scaling by $t^4$ are at most $6\sqrt n$ in either pair and the outer
step is $3g$. The modulus prevents aliasing. At the inner shift, passing
from $y$ to $x$ increases each argument by
$u_i=2\|g_i\|^2/B\in[0,1/2]$. Outside the exceptional positions the
score increases by $u_i/t$. At any exceptional position the error
relative to that increase is at most $2u_i\le t^{-11}$.
Consequently the mean increase is at least
$$
 2n/(pBt)-t^{-11}=1/(2t^4)-t^{-11}\ge\delta .
$$
Yet on either selected list the score changes by at most
$1/(2t^{11})<\delta/16$, a contradiction.

Each marked position costs $O(r\log t)$ bits. Per scale the inner
record costs $O((n/t)\log t)$, and the outer record costs
$O(tbr\log t)=O(k(\log t)^2)$. This proves both asserted bounds.

## 3. Replacing the complete block records

Use $m=t^{10}$, $D=mn$, $q=1+6\cdot4^k$ and $P=q^D$.
The [four-term digit transfer](https://github.com/555tery/palomar-formalization/blob/3bba89d23510420d35233921c1bc1a0ac5fd8077/erdos160-upper/E160Upper/Digits.lean)
reduces the task to excluding nested equal pairs in an affine progression
of digit vectors, at log cost $O(D)$. We detail which estimates from
the [thin-shell argument](https://github.com/555tery/palomar-formalization/blob/3bba89d23510420d35233921c1bc1a0ac5fd8077/erdos160-upper/notes/Thin-shell-log-quarter.md)
survive the change from $m\asymp k\log k$ to $m=t^{10}$.

Use the [sign matrices](https://github.com/555tery/palomar-formalization/blob/3bba89d23510420d35233921c1bc1a0ac5fd8077/erdos160-upper/E160Upper/Mixing.lean).
For any step of a proper digit progression, in one of 1024 systems
and one of $5k+1$ scales, the transformed, scaled step $d$ has
$10^4\le\|d_j\|^2\le512\cdot10^8$ on at least $m/32$ blocks.
Before the common scalar division each coordinate is an integer signed
sum of $D$ digits and has magnitude at most $Dq$.

At each system and scale take $4^m$ families of independent center sets,
one set per block. For each set sample $\lceil1000/p_0\rceil$ uniform
centers in a box containing all the balls tested, where $p_0$ is the
relative volume of a radius-$\sqrt n$ ball. Say a family is good at a
vertex if in every block the nearest squared distance is in
$(n-5000,n]$. Call it dangerous there if at least $m/32$ blocks have
nearest squared distance at most $n-10000$. Each block fails goodness
with probability at most $e^{-1000}+1001e^{-2500}<e^{-500}$ by volume
scaling. The chance a vertex has no good family is at most
$\exp(-\exp(m/2))$. For each family the chance of danger is at most
$2^m e^{-500m/32}<e^{-14m}$. The chance of at least $kD$ dangerous
families is at most $\exp(-10mkD)$. A radius
$\sqrt n+3\sqrt{512\cdot10^8}$ ball has expected occupancy
$\exp(O(k))$, so a sufficiently large $B'=\exp(Ck)$ bounds local
occupancies except with probability at most $\exp(-B'/2)$ per ball by
a binomial tail. The union bounds over $P$ vertices and polynomially
many systems, scales and blocks, including the $4^m$ choices for the
last test, still work since $\log P=O(kD)$ is polynomial in $t$.
In particular $m$ need not be at least $k$.

Record a good family at each scale and, per block, a label identifying
its nearest center among all nearby centers in that family. For this
use $O(\log P)$ random maps to $[2B']$. Some map isolates the nearest
one at each vertex by a union bound, so record the index and value.
This costs $O(k)$ per block and scale. Per vertex and system record
one list of $O(\log t)$ blocks hitting the deep blocks of every
dangerous family over all scales. Uniform sampling works since there
are only $(5k+1)kD$ tests of density at least $1/32$.

On every block store $O$ from §2 for the unscaled integer vector and
on the listed blocks also store $I$. If both pairs repeat, the outer
pair uses a common good family. In each moderate block the nearest
centers coincide by local isolation. Interpolating squared distances
to that center at the first inner vertex gives at most
$n-2\|d_j\|^2\le n-10000$. Thus the family is dangerous there. The
inner list hits a deep block, even if it is outside the moderate set.
On that block the two records from §2 force zero step. This contradicts
outer goodness at the very center certifying depth.

The log palette is therefore bounded by a constant times
$$
 D + k(m+mk) + m k^2(\log t)^2
   + (\log t)(\log m + kn\log t/t)
 = O(t^{32}(\log t)^2).
$$
Since $\log P=\Theta(t^{43})$ and consecutive square parameters have
bounded ratio, restriction from the next scale proves the proposed bound.
