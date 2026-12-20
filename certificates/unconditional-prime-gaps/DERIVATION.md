# Exact evaluation of the 49-site sieve quotient

The input proposition is `Witness49Certificate`, including `Denom49ActiveTreeCert`, in
[UnconditionalPrimeGap240.lean](../../TruthMines/UnconditionalPrimeGaps/UnconditionalPrimeGap240.lean).
The six terms are the root values in
[Denom49TreeDecomp.lean](../../TruthMines/UnconditionalPrimeGaps/Denom49TreeDecomp.lean),
with the signs in `vActive49`. The two checkers evaluate the numerator and
all seven denominator terms over the rationals. The first part describes
[the Laurent calculation](verify_active_tree.cpp). The [second evaluation](#second-evaluation-from-the-four-real-density-lines)
starts again from the real-space definitions. The mathematical bridges and
integer implementations are part of the external verification boundary.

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
claimed monomial. Translation restores $e^{-as-bt}$.

Here is a uniqueness argument requiring only moments on a compact square.
All supports lie in $X\ge0,\ X+Y\ge0$ before the nonnegative translations.
Fix $s_0>t_0>0$. Multiply the difference of the original and reconstructed
densities by $e^{-s_0X-t_0Y}$ to obtain a finite signed measure. Its image
under $(X,Y)\mapsto(e^{-X},e^{-(X+Y)})$ has all polynomial moments zero
because the transform vanishes at $(s_0+i+j,t_0+j)$ for all nonnegative
integers $i,j$. Density of polynomials on the unit square gives the zero
measure. The map has a continuous inverse on its image, proving equality
almost everywhere. The same argument works if the initial dampings
must exceed any fixed positive lower bound. Equality on every open cell
now follows by continuity. On faces approach from larger first budget,
as in the table.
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
tag). Thus individual marked sites have bounds $(66,81)$ and
$(83,83)$ respectively. With only passive factors still to come one needs
orders down to $1-9=-8$ at the axis, or 1 when the first side is marked,
and 1 at the midpoint. `peak` scans **every nonzero term** of each raw
rational expansion. `order` adds the unmarked polynomial degrees to the
observed maximum. `tagged` checks the unexpanded bound, the derivative
depth and the computed heights. `check_table` also checks intermediate
products with the permitted increment for each tag component.
`pairval` subtracts the observed unmarked bound of the other factor
and the entire tag allowance before expanding either site.

For three or four sites let $s_1$ denote the unmarked bound for a high
single and $o$ the one for the outer factor. The checked limits are
$(45,57)$ and $(62,59)$, respectively. With $b=\max(2s_1,o)$ and
$e=21,24$ for the two charts, `higher` uses the floors $f_2=1-b-e$
for pairs and the outer factor, and $f_1=f_2-s_1$ for singles. A
discarded single order is at most $f_1-1$. Even adding an unmarked
partner, the other block and the entire tag/slack allowance gives
$f_1-1+s_1+b+e=0$. The analogous inequality for a discarded pair
is $f_2-1+b+e=0$. This argument budgets both sides' tags globally.
For the axis a still missing first slack can add at most nine, already
included in $e$. In `tagged` each coordinate derivative can raise the
order by at most 40 over its whole polynomial. At the axis allow 49
extra orders including slack. At the midpoint allow 80 extra orders
when a nonpositive order may be needed. For a positive midpoint floor
of one, derivatives alone cannot turn a nonpositive order into a pole,
since the order-raising coefficient vanishes at zero.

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
checks $0<I<98893905/10^8$ and
$(25000/6247)(98893905/10^8)<39576576/10^7$.
`printq` reports outward endpoints $[\lfloor10^{16}v\rfloor,
\lfloor10^{16}v\rfloor+1]/10^{16}$ for a rational $v$ only for display.
No interval rounding is accumulated in a subsequent step.

## The prime numerator in the first calculation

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
$39576576/10^7$ and reports both $J/I$ and the quotient using the lower bound.

## Second evaluation from the four real density lines

[verify_cones.cpp](verify_cones.cpp) evaluates all eight quantities
directly from the same integers and fixed dimensions. It then reads the
first program's results. The comparison includes all digits of the
rational numbers and the polynomial identities for the five site kernels.

### Background and marginal integrals by Dirichlet moments

For $n>0$, the coefficient of $x^j$ in $T_n(2x/C-1)$ is

$$
 (-1)^{n-j}\frac n{n+j}\binom{n+j}{2j}(4/C)^j.
$$

This follows by the Chebyshev recurrence, or expansion of its polynomial
solution. For $T_n(1-2x/C)$ the sign becomes $(-1)^j$. The constant
polynomial $T_0$ is handled separately. `cheb` uses this formula and
tests divisibility after scaling by $C^d$. These are finite identities
of polynomials even when the budget on one side is smaller than 132.

The identity for the simplex with $m$ common coordinates and slack $z$
is

$$
 \int_{\sum x_i\le a,\ x_i\ge0} z^j \prod_i x_i^{d_i}\,dx
  = j!\, \prod_i d_i!\ \frac{a^{m+j+\sum_i d_i}}{(m+j+\sum_i d_i)!},
  \qquad z=a-\sum_i x_i .
$$

Successive beta integrals prove the formula. `simplex` sets
$a=\min(\gamma_A,\gamma_B)$, shifts both slack polynomials by their
excess over $a$, and applies this identity to their product.
A passive factor is the coefficient list of $G_i G_j$ multiplied
entrywise by the degree factorial. Choosing the positions of the two
tags gives the same multiplicities as in the passive table above.
The program builds $W_{00}^{46}$ by ordinary schoolbook multiplication.
For $m=49$ there is one further unmarked factor besides the two positions
used to encode this table.

For $m=48$ first integrate the extra coordinate in each fiber by

$$
 \int_0^z x^i(z-x)^j\,dx=\frac{i!j!}{(i+j+1)!}z^{i+j+1}.
$$

Each side has $i\le40$, $j\le8$, so $49!$ clears these denominators.
When the free site bears the tag its contribution goes into the
constant component of the new slack polynomial. Otherwise use the
untagged $G_0$ on this site. This is `fiber` and the sum into `k[x][0]`
in `read_input`. Divide by $(49!)^2$ and use the measure factor
$125^{-50}$. This computes $v_0$ and $J$ without any site tables,
contour formulas, partial fractions or series truncations.

### Direct transforms of the real definitions

Here are the formulas in `linear_site` and `double_site`.
They can be read directly from `probe1Density` and
[`probe2Line1C` through `probe2Line4C`](../../TruthMines/UnconditionalPrimeGaps/ProbedOrdinarySieveKernels.lean).
Use the rescaled variables as above. For each fixed shift $r$, let

$$
 B_s=\int_0^\infty b(r+x)e^{-sx}\,dx,\qquad
 B'_s=\int_0^\infty b'(r+x)e^{-sx}\,dx ,
$$

and similarly for $t$ and for the other probe $E$. Here the prime
denotes the actual derivative of the rescaled band. `moments` uses the
coefficient $-j(C-x)^{j-1}$ for the derivative of $(C-x)^j$.
For any such letter $F$ write $S_F=(F_t-F_s)/(s-t)$.
Substituting $u=x+y$ proves this is the integral transform of the
sum-argument kernel. For $b(|x-y|)$ split into its two half-planes.
Consequently the one-probe transform is

$$
 K_1(b)=\tfrac12((B_s+B_t)/p+S_B)\big|_{r=0}.
$$

Line 1 gives $K_1(b)(E_s+E_t+S_{E'})|_{r=0}$ by convolution.
For the last three lines set $R_d(r)=(1-e^{-pr})/p^d$.
Integrate the following expressions from $r=0$ to the smaller cutoff.

* Line 2 gives

$$
 \tfrac14 R_2(-B'_s E'_s-B'_t E'_t+B'_s E'_t+E'_s B'_t).
$$

  The factor follows by integrating $\min(r,z)e^{-pz}$ for $z\ge0$.
* Line 3 gives

$$
 \tfrac14 R_1(2B'_s E_s+2B_t E'_t-2E_s B'_t-2E'_s B_t+
 B'_s S_{E'}-E'_s S_{B'}+E'_t S_{B'}-B'_t S_{E'}).
$$

  The common diagonal coordinate is restricted by $0\le z<r$,
  giving $R_1$.
* Line 4 gives

$$
 \tfrac14 R_0(4E_s B_t+2E_s S_{B'}+2B_t S_{E'}+S_{B'} S_{E'}).
$$

  The second evaluation is shifted by $(r,r)$, giving $R_0$.

All the integrals here are absolutely convergent for $s>t>0$.
Translations parallel to the diagonal have exponential weight $e^{-pz}$
and the shifted bands and derivatives have bounded support in $r$.
This route avoids the Bromwich reduction used by the first verifier.
Under conversion to rescaled coordinates a derivative contributes 125
and each integration contributes $1/125$. Thus in the two-probe kernel
there is one extra inverse factor of 125 in every line. In Line 2 the
factor $\min(r,z)$ also contributes $1/125$.

Expand each monomial in $C-r$. Its shifted integral against an
exponential is the finite sum of its endpoint terms. In `integrate`
the remaining monomials satisfy a first-order equation
$F'+\lambda F=r^n$. For $\lambda\ne0$ the solution polynomial is
$\sum_{j=0}^{n}(-1)^j n!r^{n-j}/((n-j)!\lambda^{j+1})$.
For zero slope use the ordinary monomial integral. The multiplier
$33!\,2^{33}$ clears all denominators since $n\le32$ and the possible
nonzero integer factors of a slope have magnitude one or two.
The calculation keeps the four lines separate until their addition.
`equal_kernels` then compares polynomial coefficients after clearing
the denominators at each translation, including a check of both
orders of the mixed kernel. This test is exact for all $s,t$.

### Full numerators followed by finite rings

Use $u=1/(s+t)$, $z=s/(s+t)$ and $w=2z-1$. For each translation
`numerator` represents the coefficient with a common denominator

$$
 \sum_n u^n P_n(z)/(z^a(1-z)^b w^c).
$$

The exponents $a,b,c$ are the nonnegative maxima over nonzero terms.
On a row $u^n f(z)$, negative differentiation in $s,t$ acts by
$u^{n+1}(n f-(1-z)f')$ and $u^{n+1}(n f+zf')$, respectively.
`derivative` implements these two polynomial identities by raising
$(a,c)$ or $(b,c)$ by one. `insert_coord` uses the translated coordinate
polynomial and brings all terms to a common denominator. The maximum
degrees are 28 and 40. A chosen tag also introduces a slack power of
order at most 9 on that side. The entire computation through this point
is on finite polynomials, with no order cutoff.

For the first axis the unused factors in the denominator are units
at $z=0$. For the midpoint first substitute $z=(1+w)/2$, multiply
$P_n$ by $2^{a+b+c}$ in that substitution, and use the units
$(1+w)^a(1-w)^b$. This represents the midpoint coefficient multiplied
by $2^c$. Division by $1-kx$ is the forward recurrence
$y_j=x_j+k y_{j-1}$ in the relevant quotient ring. The ring length is

$$
 N_s=\sum_{\rm sites}(a+28)+21,\qquad
 N_m=\sum_{\rm sites}(c+56)+24 ,
$$

where the exponents in the sums are those of the raw kernels. These
are common denominator exponents for the **whole product**. A term
divisible by $z^{N_s}$ or $w^{N_m}$ can never contribute to a pole
after multiplication by polynomials and units. No differentiation
takes place after the quotient operation. The two charts preserve
all needed terms even when a factor is analytic at the vertex.

The unused slack powers are reduced by finite partial fractions.
For instance the $s^{-k}$ part of $s^{-a}t^{-b}$ for $a,b>0$ has
coefficient $\binom{a+b-k-1}{a-k}p^{-(a+b-k)}$ for $1\le k\le a$.
This is the finite negative-power part of the binomial expansion at
$s=0$. Interchange the letters for $t$. The unassigned first slack can
increase the axis order by at most 9 and its active alternative by 21.
At the midpoint both slacks are units. `Project::take` uses the
cone moments from the table, with common scale $N!$ for $E_i$ and
$2^{N+1}$ at the midpoint including the Jacobian. `other_ray` applies
the remaining factorial moment to the passive polynomial with its
implicit $u^m$ restored. `large` explicitly lists all ordered
quadruples and groups their sorted translation multisets, giving a
second enumeration of their multiplicities.

In `convolution` a rectangle of integer coefficients is encoded as
its positive part minus its negative part by unsigned integer import.
Row spacing is the sum of column counts minus one. The digit radix
exceeds four times the bound $N2^{b_1+b_2}$ with $N$ the number
of entries of the first rectangle. `decode` adds half a radix in
every digit before unsigned export and subtracts it again after
extraction. Every biased digit is in range, so there is no inter-digit
carry. The inputs may discard columns whose sum with the first
possible nonzero partner is already outside the quotient.

### Small check by direct integration

For constant synthetic bands, `affine_example` takes $G_0=1$,
$G_i(x)=i+1+(-1)^{i+1}ix$ and slack polynomials supported at degrees
6 and 7. The sum of a tag over all 49 positions is then affine in total
mass. [check_slices.py](check_slices.py) uses this identity to eliminate
all tag placements. It forms products of the emitted raw rational terms
in a dictionary. The slack degrees ensure positive orders on both axes.
The four nonnegative coordinates for these powers satisfy
$x=s'+p'+q'$, $y=t'+p'-q'$. Integrate $p'$ from zero to
$\min(x-q',y+q')$ and split the remaining $q'$ interval at $(x-y)/2$.
The first integral uses the binomial expansion of the longer slack and
a beta integral. The last uses polynomial antiderivatives. Order zero
in the fourth coordinate means evaluation at $q'=0$ instead. This
checks the downstream multi-site machinery, including three and four
active factors, on eight arrangements for each of $FF,FU,UU$.
The full second verifier checks the actual smooth bands.
