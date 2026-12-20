# Exact evaluation of the active denominator

The input proposition is `Witness49Certificate`, including `Denom49ActiveTreeCert`, in
[UnconditionalPrimeGap240.lean](../../TruthMines/UnconditionalPrimeGaps/UnconditionalPrimeGap240.lean).
The six terms are the root values in
[Denom49TreeDecomp.lean](../../TruthMines/UnconditionalPrimeGaps/Denom49TreeDecomp.lean),
with the signs in `vActive49`. The checker evaluates these integrals and the numerator over the rationals.
This document gives the mathematical bridge from the Lean definitions to
[the executable](verify_active_tree.cpp). The bridge and the C++ arithmetic are
part of the external verification boundary.

## Variables, supports and common factors

Use units of $1/125$ for the two coordinates of each active site and the common
coordinate of each passive site. Thus $\gamma_F=132,\ \gamma_U=118$ and the
low and high cutoffs are $96,48$. The scalar $c$ is `cStarZ49` divided by $2^{54}$.
[Witness49BgCert.lean](../../TruthMines/UnconditionalPrimeGaps/Witness49BgCert.lean)
specifies all the integers. `bind.py` checks their exact values, array dimensions,
parameters and the source hash before passing a flat integer stream to `read_witness`.

For each side $A=F,U$ the weight in `symChebProfile` has the form

$$
 \prod_{l=1}^{49}g(x_l)
 \left(h_{A0}(S)+\frac1{49}\sum_{i=1}^4 h_{Ai}(S)\sum_{l=1}^{49}\phi_i(x_l)\right)
 {\bf 1}_{S\le\gamma_A},\qquad S=\sum_l x_l.
$$

All polynomials here use the rescaled argument. By `evalChebScaled` an array
$a_0,\ldots,a_d$ on $[0,C]$ means
$2^{-54}\sum_j a_j T_j(2x/C-1)$. `cheb` computes the numerator with
denominator $2^{54}C^d$ by the Chebyshev recurrence.
Both $g$ and the $\phi_i$ use $C=132$ on both sides, including $U$.

Fix the profile cutoffs while varying the two available budgets. Use
$h_{Ai}(\gamma_A-z)$ on slack $z\ge0$ and evaluate at budget $\gamma_A$ in the end.
This makes the integral a convolution in the two budgets. Indeed
[`siteInsertionApply`](../../TruthMines/UnconditionalPrimeGaps/ProbedEulerAsymptotics.lean)
integrates each `.one` or `.two` density over a nonnegative quadrant.
In [`stepTagIntegrand`](../../TruthMines/UnconditionalPrimeGaps/ActiveBackgroundTree.lean)
every active pair consumes its two coordinates, and a passive coordinate consumes
the same amount on both sides. The upper limit in `bgCorrW` is exactly the
smaller remaining budget, clamped at zero. Its integrand supplies the two slack
polynomials and the sum of the passive coordinates. Fubini applies on bounded
boxes and also after exponential damping, since the densities have polynomial
growth and all remaining factors are polynomials. Use the ordinary Laplace
transform with $e^{-sx-ty}$, initially for real $s>t>0$, and set $p=s+t$.

The following convention lets the checker use integers until the last contraction.
Write $d_g=2^{54}132^{28},\ d_f=2^{54}132^{12}$ and
$d_A=49d_f 2^{54}\gamma_A^8$. The arrays in the code represent

* $G_0=d_g g,\quad G_i=d_g d_f g\phi_i$ for $i>0$,
* $H_{A0}$, the transform of $d_A h_{A0}(\gamma_A-z)$,
* $H_{Ai}$, the transform of $d_A h_{Ai}(\gamma_A-z)/(49d_f)$ for $i>0$,
* $W_{ij}$, the transform of $G_iG_j$ at $p$.

Here `transform` sends $z^j$ to $j!/s^{j+1}$ or the corresponding power of
$t$ or $p$. The $d_f$ in a chosen tag cancels exactly once on that side.
For a root with $r$ active sites and $m=49-r$ passive ones, divide by
$d_g^{98}d_A d_B\,125^{49+r}$ and the kernel denominators below. The exponent
of 125 counts $m+2r$ integrations. The slack transform represents evaluation
of the convolution, so there is no further measure factor for the slack.

## The two site transforms

For probe cutoff $C$ and integer data $a_j$ indexed from zero, set

$$
 b(z)=\frac{P(z)}{d_b},\quad P(z)=\sum_{j=0}^8 a_j(C-z)^{8+j}C^{8-j},
 \qquad d_b=2^{54}C^{16}
$$

on $0\le z\le C$, with $b=0$ above $C$. This follows by cancelling $(j-1)!$
in `SmoothTruncProbe.band` against the coefficient of exponent $j=9,\ldots,17$.
For either band define

$$
 B_b(r,s)=\int_0^{(C-r)_+} b(r+z)e^{-sz}\,dz,\qquad
 L_b(r)=\frac{s B_b(r,t)-t B_b(r,s)}{s-t}.
$$

[`laplace2D_probe1Density` and `laplace2D_probe2Density`](../../TruthMines/UnconditionalPrimeGaps/ProbedOrdinarySieveKernels.lean)
give the transforms via vertical integrals of `bandLaplace`. The factor belonging
to the first Bromwich variable $u$ is

$$
 T_u=\frac{s+t+u}{(s+u)(t+u)}
     =\frac{s/(t+u)-t/(s+u)}{s-t}.
$$

Thus integrating $\widehat b(u)e^{-ru}T_u$ on that line gives $L_b(r)$.
To see this, write each reciprocal as an integral of a decaying exponential
on the positive ray and apply the band inversion formula at $r+z$.
For two bands $b,e$ the remaining factor is
$(1+st/((u+v)(u+v+p)))/p$. Use

$$
 \frac{1}{(u+v)(u+v+p)}
 =\frac{1}{p}\int_0^\infty e^{-r(u+v)}(1-e^{-pr})\,dr .
$$

These interchanges are absolute since the vertical-line transforms are
$O((1+|\Im u|)^{-9})$ and the real parts of the line variables are positive.
Taking the smaller cutoff $M$ gives the two formulas implemented by `one` and `two`,

$$
 K_1(b)=\frac{L_b(0)}p,\qquad
 K_2(b,e)=\frac{L_b(0)L_e(0)}p
       +\frac{st}{p^2}\int_0^M(1-e^{-pr})L_b(r)L_e(r)\,dr .
$$

For clarity about units, apply the Lean transforms at $125s,125t$ before
changing variables. Each original $B$ contributes a factor $1/125$.
Thus the first physical transform is $125^{-2}K_1$ and the second is
$125^{-3}K_2$. The two coordinate integrations already account for
$125^{-2}$ in both. `k2` puts the extra 125 in its denominator.
For the mixed probe it adds **both** ordered `two` tables and doubles the
denominator, implementing the explicit factor $1/2$ in `v2lh_49`.

For $0\le r\le C$, repeated integration by parts gives

$$
 B_b(r,s)=\sum_{j=0}^{16}
 \frac{b^{(j)}(r)-e^{-s(C-r)}b^{(j)}(C)}{s^{j+1}}.
$$

`modes` records the four types of terms of $(s-t)L_b$ with numerator $P$.
Their product, including the two signs of $1-e^{-pr}$, requires integrating
$f(r)e^{\lambda r}$ with $\deg f\le32$ and
$\lambda=(u-h)s+(v-h)t$. Here $u,v$ count translated $s,t$ endpoints
and $h=0,1$. If $\lambda=0$ integrate monomials directly. Otherwise use
the endpoint difference of
$e^{\lambda r}\sum_j(-1)^j f^{(j)}(r)/\lambda^{j+1}$.
The upper endpoint moves a translation $(a,b)$ to
$(a-(u-h)M,b-(v-h)M)$. The linear forms are signed $s,t,p,s-t$ or
$2s,2t$ up to sign. A factor of two only occurs for two translated
endpoints, where $f$ is constant. `mult` is $8\operatorname{lcm}(1,\ldots,33)$.
It clears integral denominators and allows the midpoint scaling below.
The code checks divisibility for these scalings. The total kernel
denominators are $d_b$ for `k1` and $125\,\mathrm{mult}\,d_b d_e$ for each
ordered `k2`. No quadrature or approximation of a band is used.

## Products and marks

Work at a translation $(a,b)$, keeping $e^{-as-bt}$ outside its rational
coefficient. The latter is a sum of terms $s^{-S}t^{-T}p^{-P}(s-t)^{-D}$.
Insertion of $G_i$ on the first coordinate acts on this coefficient by
$G_i(a-\partial_s)$ and on the second by $G_j(b-\partial_t)$, as follows by
differentiating under the exponentially damped integral. `coord` does this one
coordinate at a time. For a nonzero tag it sums over its four possible
indices with the corresponding slack transform $H_{Ai}(s)$ or $H_{Bj}(t)$.

The resulting `Tags` array has indices $3u+v$ for $u,v\in\{0,1,2\}$. Zero
means that the side is still unmarked. A 1 or 2 means that this site supplied
the tag and the slack transform for $F$ or $U$ on that side. `combine` and
`final_product` discard a product with two tags on the same side. This is
exactly the rule of `stepTagIntegrand`, which leaves a previously chosen
nonzero mark unchanged. A site may carry both tags.

`bg` supplies the remaining slack transforms. For an already marked side set
its passive index to zero and omit its $H$. Otherwise sum the index from 0
through 4 with weight $H$. From [`bgDensity`](../../TruthMines/UnconditionalPrimeGaps/BackgroundSimplexPeel.lean)
the corresponding passive polynomials are

| Indices | Transform |
| --- | --- |
| $0,0$ | $W_{00}^m$ |
| $i,0$ or $0,j$, nonzero tag | $m W_{i0}W_{00}^{m-1}$ or $m W_{0j}W_{00}^{m-1}$ |
| $i,j$ both nonzero | $m W_{ij}W_{00}^{m-1}+m(m-1)W_{i0}W_{0j}W_{00}^{m-2}$ |

The last two summands distinguish equal and distinct passive sites.
The code factors out $W_{00}^{m-2}$ and reduces products of remaining slack
powers by $s^{-i}t^{-j}=(s^{1-i}t^{-j}+s^{-i}t^{1-j})/p$ for $i,j>0$.
`contract` then needs at most nine inverse powers in one variable.

## Exact inversion at a vertex

For fixed $p$ set $t=p-s$. The rational coefficient at each translation
is proper in $s$ and its only possible poles are $s=0,t=0,s-t=0$.
Indeed each term of $L_b$ is $O(1/s)$ at fixed $p$ once its exponential
has been extracted. In $K_2$ the factor $st$ costs at most two powers, and
endpoint integration can only add denominators or constants in $s$.
Differentiation in either original variable preserves these bounds
(in coordinates $s,p$ these are $\partial_s+\partial_p$ and $\partial_p$).
Both slack transforms together supply at least two inverse powers. Hence the
three principal parts recover the entire rational coefficient. No polynomial
part or integration along a numerical contour is needed.

For $q=s$ or $q=s-t$, table entry $(n,i)$ multiplies $p^{i-n}q^{-i}$.
Use $z=q/p$. At the axis substitute $t=p(1-z)$ and $s-t=-p(1-2z)$.
At the midpoint substitute $s=p(1+z)/2,\ t=p(1-z)/2$. `expand` uses
the power series $f(z)=(1-rz)^{-k}(1-z)^{-\ell}$ in these substitutions.
Equating coefficients of the logarithmic derivative gives $f_0=1$ and

$$
 j f_j=((r+1)(j-1)+rk+\ell) f_{j-1}-r(j-2+k+\ell)f_{j-2},
 \quad f_{-1}=0.
$$

It is an integral series for all integer exponents used here. `diff` applies
the negative derivative to $(n,i)$ by adding $n-i$ times the coefficient to
$(n+1,i)$ and $i\,\partial q$ times it to $(n+1,i+1)$.
`inv` uses a shift for $1/s$ at the axis and otherwise the geometric series
for the reciprocal linear factor.

Let $X=\gamma_A-a,\ Y=\gamma_B-b$ and $E_k(u)=u^{k-1}/(k-1)!$ for $k\ge1$.
Every final pole has $i>0$ and $n-i>1$. The latter also follows directly
from the common $W_{00}^{m-2}$ with $m\ge45$ and the nonnegative remaining
$p$ orders (checked by `resq`). For each pole use this table.

| $q$ | Support | Value of the inverse |
| --- | --- | --- |
| $s$ | $X\ge Y>0$ | $E_i(X-Y) E_{n-i}(Y)$ |
| $t$ | $Y>X>0$ | $E_i(Y-X) E_{n-i}(X)$ |
| $s-t$ | $X\ge Y,\ X+Y>0$ | $\frac12 E_i((X-Y)/2) E_{n-i}((X+Y)/2)$ |

To verify the table take the bilateral transform on $s>t>0$.
The first cone has $(X,Y)=(D+Z,Z)$ for $D,Z\ge0$. The second exchanges
the coordinates. The third has $(X,Y)=(D+Z,Z-D)$ with Jacobian 2, which
explains both the half and the region allowing negative $Y$.
The exponential after substitution is $e^{-qD-pZ}$, giving precisely the
claimed monomial. Translation restores $e^{-as-bt}$. Uniqueness follows
by exponential damping and Fourier uniqueness, or ordinary bilateral
Laplace uniqueness on this open cone. In particular, all three transforms
converge absolutely there. Almost-everywhere equality suffices on open
cells where the formulas are continuous. On faces take the limit from
larger first budget, which is the boundary convention in the table.
The original integral is continuous by dominated convergence on compact
boxes, since a bound on either coordinate sum is an equality on a null
set of the integration variables. Terms at $Z=0$ vanish since $n-i>1$.
Thus this convention also gives the value at equal budgets.

`Eval::feed` computes the $t$ pole by exchanging coordinates and profile
labels in the $s$ pole. The kernel transforms are symmetric in $s,t$
and the full translation set is closed under that exchange. For equal
labels a strict axis term therefore counts twice and equality once.
For $FU$ the two axis orientations use $FU,UF$ with equality assigned
to the former. Only the $FU$ orientation is used for the midpoint.
`finish` divides by a common 2, compensating the doubled axis coefficients.
All translations are multiples of 48, the two cutoffs are even and differ
by 14. Hence both midpoint arguments are integers, and `relevant` may
discard $a>b+14$ or respectively $b\ge132$ at the axis and $a+b\ge264$
at the midpoint.

## Finite precision in the Laurent tables

The cutoffs are exact. A product needed down to order $L$ only uses terms
of the first factor of order at least $L-h_2$, where $h_2$ bounds the
second factor's highest pole order, and conversely. This also explains
the trimming immediately before `times`. The following bounds include
all endpoints of the integration.

| Raw kernel | Axis pole | Midpoint pole |
| --- | ---: | ---: |
| $K_1$ | 17 | 1 |
| $K_2$ | 34 | 3 |

For $K_2$ the product at zero has axis order at most $17+17$. In the
integral the $st$ saves one order. If $\lambda$ is proportional to $s$,
at least one factor is a translated constant. The other factor of order
$j$ in its inverse variable has polynomial degree at most $17-j$, so the
additional order from integration is at most $18-j$. This gives at most
$17+j-1+18-j=34$. For $\lambda$ proportional to $s-t$ both factors are
translated constants and integration adds just one midpoint order.

The base polynomials add at most 28 to the axis order and 56 to the midpoint
order per active site. Across **all** sites the two marks and slack
transforms can increase these bounds by at most 21 at the axis (12 for the
first tag and 9 for its slack transform) and 24 at the midpoint (12 for each
tag). In particular the individual bounds in `Kernel` are $(66,81)$ and
$(83,83)$ respectively. With only passive factors still to come one needs
orders down to $1-9=-8$ at the axis, or 1 when the first side is marked,
and 1 at the midpoint. `pairval` subtracts the full bound for the other
factor before each single-site expansion.

For three or four active sites, a high single has unmarked bounds $(45,57)$.
The one low or double-high factor in the triple has unmarked bounds at most
$(62,59)$, covered by two high singles. Hence `higher` uses
$1-3\cdot45-21$ and $1-2\cdot45-21$ for singles and pairs at the axis, and
the same formulas with $57,24$ at the midpoint. The latter pair cutoff also
suffices for the single outer factor in the triple. In `tagged` each coordinate
derivative can raise the order by at most 40 over its whole polynomial,
and the first slack reciprocal powers at the axis by at most 9. The code
reserves this many extra coefficients if they can contribute. Analytic
terms cannot become poles through differentiation alone, since the
order-raising coefficient at order zero vanishes.

`resq` evaluates $E_i$ with common denominator $320!$, checking the
index bound before use. `resp` multiplies back the passive power and
uses factorial Horner evaluation for $E_{n-i}$. The integer arithmetic
uses GMP. For fast exact convolution `times` flattens the two indices with
row spacing equal to the sum of widths minus one. Thus adding indices
cannot wrap a row. If the largest input coefficient magnitudes have bit
lengths $b_1,b_2$ and the smaller table has $N$ entries, a coefficient is
bounded by $N2^{b_1+b_2}$. The radix is a power of two rounded up to whole
64-bit limbs with at least $b_1+b_2+\operatorname{bits}(N)+2$ bits.
`pack` evaluates the signed digits with borrow, and `unpack` recovers
balanced digits with carry, checking the final carry and size. For
$W_{00}^k$ the analogous bound is $(N2^b)^k$. There is no modular
reconstruction or floating-point comparison.

## Matching the seven root values

Let $R(S)$ be the triple of integrals $(FF,FU,UU)$ for active kernels
listed in $S$ and $49-|S|$ passive sites. Write $L=K_1(b_L),\ H=K_1(b_H)$
and $D_{ab}=K_2(b_a,b_b)$ with the average of the two orders for $LH$.
For $w$ scalar write $C_w(R)=w(2R_0-2R_1+R_2)$. The following are the
coefficients of `W0_49` through `W4_49` applied in `main`.

| Root | Expression |
| --- | --- |
| `v0_49` | $(1-2c+2c^2,2c-2c^2,c^2)\cdot R(\varnothing)$ |
| `v1ll_49` | $C_{49}(R(D_{LL}))$ |
| `v2hh_49` | $C_{1176}(R(D_{HH},D_{HH}))$ |
| `vL_49` | $49(-2+4c,2-4c,2c)\cdot R(L)+C_{2352}(R(L,L))$ |
| `v2lh_49` | $C_{4704}(R(D_{LH},H))$ |
| `v3_49` | $C_{110544}(R(L,H,H)+R(D_{HH},H,H))$ |
| `v4_2h_49` | $2352(-1+2c,1-2c,c)\cdot R(H,H)+C_{1271256}(R(H,H,H,H))$ |

`outer3` uses linearity in the first kernel with a common denominator.
Repeated high sites have three translations $(0,0),(48,0),(0,48)$.
For $a$ copies of the second and $b$ of the third among $n$ sites their
multiplicity is $\binom na\binom{n-a}b$. `higher` forms one representative
pair for each pair translation and uses this multiplicity for $n=2,4$.
The pair and triple computations and the two pole orientations use
separate accumulators. Their final sums are rational.

The checker evaluates the strict inequalities on the six-term sum, then
checks $0<I$ and $4I<3957655/10^6$ using the independently recomputed
background. `printq` reports outward endpoints $[\lfloor10^{16}v\rfloor,
\lfloor10^{16}v\rfloor+1]/10^{16}$ for a rational $v$ only for display.
No interval rounding is accumulated in a subsequent step.

## Independent evaluation of the prime numerator

[`twoArrayMarginalEnergy`](../../TruthMines/UnconditionalPrimeGaps/TwoArrayPrimeSieve.lean)
integrates $2F_*U_*-U_*^2$ over the 48-dimensional simplex of size $\beta$.
Here the stars denote [`marginalFiberIntegral`](../../TruthMines/TwinPrimeActiveTubeBounds/Defs.lean).
For the product of two fibers, fix the common 48 coordinates with sum $S$.
Each free coordinate is integrated independently from zero to its own
remaining budget, $\gamma_A-S$ or $\gamma_B-S$ in rescaled units. For
both $FU$ and $UU$ the smaller of the two budgets is 118, so this product
has exactly the required simplex restriction. This is `single` with constant
site density one and transform $1/(st)$, no probe denominator, $m=48$,
and measure factor $125^{-50}$. Hence `marginal_value` computes
$J=49(2R_1-R_2)$ from that one call. The checker compares $J$ to
$3957655/10^6$ and reports both $J/I$ and the quotient using the lower bound.
