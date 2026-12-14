# Two simultaneous neighbourhoods in diagonal Ramsey bounds

[The last theorem in Certificate.lean](Certificate.lean) proves that, for every
sufficiently large integer $k$,

$$R(k,k)\le \left\lfloor (316/100)^k\right\rfloor.$$

[Question.lean](Question.lean) states the threshold directly for simple
graphs on $n$ vertices. It uses $b^k<n+1$, equivalent to $\lfloor b^k\rfloor\le n$.
The two colours are adjacency in the graph and in its complement.
This improves the upper bound in [Erdős problem 77](https://www.erdosproblems.com/77).
The existence and value of the limit of $R(k,k)^{1/k}$ remain open.

## Background and main step

[Lu and Wang](https://arxiv.org/abs/2609.14525) use bounds conditional on the
density within one set while making blue choices and keeping a second set
fixed. [Zhao, Booth-Clibborn and Schwahn](https://github.com/w2ll2am/diagonal-ramsey)
develop a weighted two-set approach. [Chen, Fan and Wang, Theorem 1](https://arxiv.org/abs/2612.04894)
give $R(k,k)\le\lceil C e^{1.236948 k}\rceil$, hence the eventual base
$3.4451$. Their Claim 2.4 uses an initial run of blue choices before the
fixed-weight argument of Claim 2.2.

This proof builds two cliques at once. There is one set of active vertices
and a separate set of common neighbours for each colour. At a maximizer of
a joint functional, each pivot gives two clique moves and several
inequalities for the common-neighbour correlations. A positive semidefinite
argument combines these inequalities. Optimizing the two density thresholds
keeps the row factors nearly constant on a large set of pivots. This
allows the Gram argument to use seven monomials of a symmetric quartic. See
[Two simultaneous neighbourhoods](#two-simultaneous-neighbourhoods).

The terminal bounds for the two sets of common neighbours come from a
second idea. The new rule [Weighted.raise](Weights.lean) allows the density
inside the first set to help **throughout** the induction, even after red
choices have changed the second set. A bound for the same pair of sets with
a smaller row weight controls concentration at the new weight. This gives
a lower bound on the blue mass of an available pivot. We can repeat the
argument, using different internal density estimates at successive weights.

## Simultaneous estimates

Use natural logarithms. A finite list $\Gamma$ proposes bounds

$$\log |S|\le A k+B\ell+C,\qquad (A,B)\in\Gamma,$$

for nonempty induced sets avoiding a red $K_k$ and a blue $K_\ell$.
We impose all of them, in both colour orientations, with the same $C$.
The proof first works on any host satisfying those bounds. In particular,
include the diagonal pair $(U,U)$, $U=0.57528$, so the one-colour induction
can use that pair too. We prove that each bound improves on such hosts.
The proof of improvement for $(U,U)$ uses the two-colour argument below.

A density estimate $(p,u,v)$ gives $\log |S|\le uk+v\ell+C-L$ for sets
whose number of **ordered blue edges** is at most $(1-p)|S|^2$.
Here $L$ is any fixed saving, valid for all sufficiently large $C$, uniformly
over hosts and clique orders. The density convention in [Graph.lean](Graph.lean)
counts the missing diagonal in our favour. At least one of the two colours
meets its threshold for any complementary pair $p,1-p$.

## The one-colour weighted induction

Let $X,Y$ be two sets, possibly overlapping. Forbid a red $K_k$ in their
union, a blue $K_m$ in $X$ and a blue $K_\ell$ in $Y$. Write $A_{iy}$ for the
red adjacency indicator, zero also on the diagonal. Choose small $\rho>0$
and then small $\varepsilon>0$. Put

$$d=p-\rho/2,\quad j=1+\rho,\quad s=1-\varepsilon w,\quad h=1-\varepsilon j.$$

For nonnegative row and column weights of total mass one on each side set

$$P(X,Y)=\sum_{i\in X,\ y\in Y}\mu_i^s\nu_y^h(A_{iy}-d).$$

The estimate at row weight $w>0$ and costs $a,b,c$ is

$$P(X,Y)\le |Y|^{\varepsilon(j-1)}
 \exp\big(\varepsilon(ak+bm+c\ell+(1+w)C-L)\big).$$

For arbitrary weights multiply the right side by the two total masses
raised to $s$ and $h$. Require $b\ge0$ and a global bound $(a,c)$ on $Y$,
which can come from interpolating two members of the family.

[Game.lean](Game.lean) inducts on $k+m+|Y|$. If the estimate fails,
maximize $P$ on the two probability simplices. Write $W(U,V)=P(U,V)/P(X,Y)$
using the same maximizing weights. The entries may be signed. Varying
the weights on just one subset and differentiating at the maximum gives
the exact marginals $W(U,Y)=\mu(U)$ and $W(X,V)=\nu(V)$
in [Optimum.lean](Optimum.lean).

Applying the inductive estimate after deleting columns gives
$\nu(T)\le (|T|/|Y|)^{(j-1)/j}$. In particular very heavy columns carry
little total mass. A positive row sends at least a fraction $d$ of the
$\nu_y^h$ weight to its red neighbours by the marginal identity.
[Columns.lean](Columns.lean) converts this to at least $p-\rho$ of the
original $\nu$ mass, uniformly as $\varepsilon$ tends to zero.
Also, by the global bound on $Y$, the ratio $|Y|^{1-h}/P(X,Y)$ is
arbitrarily small for large $C$. This controls a single pivot row.

### Raising the weight

At the first weight we permit every positive row as a pivot.
Suppose the weighted estimate holds at $w_0<w$ with costs $a_0,b_0,c$
and we have a density estimate $(r,u,v)$. Take

$$a\ge a_0+(w-w_0)u,\qquad b\ge b_0+(w-w_0)v.$$

In a failure at $w$, use the old bound on $S\subseteq X$ with the
*same* column weights and row weights $\mu_i^{s/(1-\varepsilon w_0)}$.
The row marginal and the power mean inequality give, for nonempty $S$,

$$\mu(S)^w\le e^{L-L_0}
 \left(\frac{|S|}{\exp(uk+vm+C)}\right)^{w-w_0},$$

where $L_0$ is the fixed saving in the old bound. Thus every set meeting
the density threshold $r$ has arbitrarily small row mass, by choosing
$L_0$ large enough before taking $C$ large.

For any $Q<1-r$, choose $0<\eta<1$ with $Q\le(1-\eta)(1-r)$ and make
this mass at most $\eta$. Suppose every positive row has blue mass less
than $Q$. Take a largest subset $S$ of the positive rows meeting the
threshold $r$, allowing the empty set. At least $1-\eta$ of the mass is
outside $S$. Averaging blue degrees into $S$ over that mass gives a new
positive row with at most $(1-r)|S|$ blue neighbours in $S$. Adding it
preserves the density inequality, a contradiction. This step uses symmetry
of the graph. See [Concentration.lean](Concentration.lean) and
[Graph.lean](Graph.lean).

### The two choices

Take an available pivot. Write $R,B$ for its red and blue neighbours in
$X$, $V$ for its red neighbours in $Y$, $q=\mu(B)\ge Q$, and
$t=\nu(V)\ge p-\rho$. Passing to $(R,V)$ reduces $k$ by one. Passing
to $(B,Y)$ reduces $m$ by one. For the latter test multiply the column
weights on $V$ by $(1-z+z/t)^{1/h}$ and the others by $(1-z)^{1/h}$,
where $0<z<1$. Put

$$Z(t,z,h)=t(1-z+z/t)^{1/h}+(1-t)(1-z)^{1/h}.$$

[Moves.lean](Moves.lean) obtains

$$W(R,V)\le e^{-\varepsilon a}(1-q)^s t^h,$$

$$(1-z)q+(z/t)W(B,V)\le e^{-\varepsilon b}q^s Z(t,z,h)^h.$$

Multiply the first by $z$ and the second by $t$. The left sides sum to
$t(z+(1-z)q)$ up to the negligible pivot row, by the column marginal.
For a contradiction it suffices to bound the sum on the right strictly
below this value with a uniform gap.

[Tradeoff.lean](Tradeoff.lean) takes upper tangents to the row powers at
$1-y,y$ for $0<y<1$, bounds the column cost using $t\ge p-\rho$, and
divides by $t$. At $\varepsilon=0$ the two sides agree. As $\rho$ tends
to zero the derivative of the upper bound at zero tends to

$$
\begin{aligned}
 F(q)={}&z(1-q)(-a-\log p-w\log(1-y))\\
       &+q(-b+D(p,z)-w\log y)+w(1-z)(y-q),\\
 D(p,z)={}&(p+(1-p)z)\log(1-z+z/p)+(1-p)(1-z)\log(1-z).
\end{aligned}
$$

The majorant is affine in $q$ even before taking the derivative.
Thus $F(Q)<0$ and $F(1)<0$ suffice. Continuity and then differentiation
at the two endpoints give the required uniform gap. The first weight
uses $Q=0$. Every later weight can use the cutoff proved above.

## Closing the terminal estimates

[Projection.lean](Projection.lean) sets $X=Y=S$ and $m=\ell$. Unit weights
give the density estimate $(p,a/(1+w),(b+c)/(1+w))$. The fixed saving
absorbs the density slack, and the missing diagonal costs at most $|S|$
in the unweighted sum.

[Closure.lean](Closure.lean) improves each proposed off-diagonal bound by a fixed
positive amount in $C$. At high red density, interpolate the density estimate
with a global line, giving the density estimate a strictly positive share.
At low red density use a blue neighbourhood of size greater than
$(1-p)|S|$ when $e^{-B}<1-p$. The old global bound on that neighbourhood
uses blue order $\ell-1$.

Once the diagonal bound also improves, finiteness gives a common decrement and a common lower threshold for $C$.
For any host start at a trivially large constant and iterate down to a
uniform constant. This discharges the assumptions on the entire family.

## Two simultaneous neighbourhoods

The main induction uses terminal estimates on $Y$ and $Z$ from the
family above. The sets $X,Y,Z$ may overlap. The forbidden cliques are

| Vertex set | Colour | Order |
| --- | --- | --- |
| $X\cup Y$ | red | $k$ |
| $X\cup Z$ | blue | $m$ |
| $Y$ | blue | $\ell$ |
| $Z$ | red | $n$ |

At a pivot in $X$, a red step takes red neighbours in both $X,Y$, leaves
$Z$ alone and decreases $k$. A blue step takes blue neighbours in both
$X,Z$, leaves $Y$ alone and decreases $m$. See [Descent.lean](Descent.lean).
The proof allows different parameters on the two sides. Write $A,B$ for
the red and blue indicators on $X\times Y,X\times Z$ respectively.

We use two sets of parameters according to the range of $p$, with
$p+q=0.99999$. The columns $a,b$ of the table specify $u=\tau a$,
$z=\sigma b$ in the bound below.

| Range of $p$ | $\tau$ | $\sigma$ | $a$ | $b$ | $c$ | $c'$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $[0.499995,0.516]$ | $1.63$ | $1.54$ | $1.2555$ | $1.3015$ | $0.24206589763$ | $0.22885397009$ |
| $[0.516,0.563]$ | $1.84$ | $1.38$ | $1.1665$ | $1.3985$ | $0.27047543197$ | $0.20377065127$ |

Take $\eta=10^{-6}$, $J=\tau+\eta$, $K=\sigma+\eta$ and a sufficiently large integer $H$. Set
$h=1-J/H$, $h'=1-K/H$. For probability weights $\nu,\omega$ on $Y,Z$
and thresholds $d=p+\delta$, $e=q+\gamma$, $0<\delta,\gamma\le 1$, write

$$
\begin{aligned}
 a_i &= \sum_{y\in Y}\nu_y^h(A_{iy}-d), &
 b_i &= \sum_{z\in Z}\omega_z^{h'}(B_{iz}-e),\\
 S &= \sum_{i\in X}(a_i)_+^H(b_i)_+^H .
\end{aligned}
$$

We prove

$$
 (\delta\gamma)^H S\le |Y|^\eta |Z|^\eta
 \exp\big(uk+zm+\tau(c\ell+C)+\sigma(c'n+C)+z-\log(10^{-5})\big).
$$

For arbitrary nonnegative weights multiply this bound by the two total
masses raised to $hH$ and $h'H$, respectively. The terminal estimates
$(u/\tau,c)$ applied to $Y$ and $(z/\sigma,c')$ in reverse colours to
$Z$ show that $|Y|^J|Z|^K$ is at most $10^{-5}e^{-z}$ times the
displayed bound. This pays for a single row, even after tilting its columns.

Induct on $k+m+|Y|+|Z|$. In a failure, maximize $(\delta\gamma)^H S$
over the two probability simplices and the two increments in $[0,1]$.
Both increments must be positive. Give the rows probabilities
$\mu_i=(a_i)_+^H(b_i)_+^H/S$. All formulas with row denominators
are used only on the support of $\mu$.

### Column tests and centering

Replace $\nu$ by $\nu f^{1/h}$ and $\omega$ by $\omega g^{1/h}$ for
nonnegative functions $f,g$. Write
$D_i(f)=\sum_y \nu_y^h(A_{iy}-d)f_y/a_i$ and similarly $D'_i(g)$ for
the blue columns. Maximality yields

$$
 \mathbb E_\mu (D_i(f))_+^H (D'_i(g))_+^H
 \le (\mathbb E_\nu f^{1/h})^{hH}(\mathbb E_\omega g^{1/h})^{hH}.
$$

With $f$ supported on red neighbours of the pivot in $Y$, restricting
the expectation to red neighbours in $X$ gains a factor $e^{-u}$ on
the right, by induction. The expectation is taken without renormalizing.
The blue step is analogous. Restricting $f$ to a proper subset $T$ of
$Y$ also gives a deletion test with factor $(|T|/|Y|)^\eta$ and all
rows retained. See [Joint.lean](Joint.lean) and [Perturb.lean](Perturb.lean).

Applying the unrestricted test with $g=1$ and using the power mean
inequality, then differentiating at $f=1$, gives the marginal identity
$\mathbb E_\mu D_i(f)=\mathbb E_\nu f$. The deletion test with
$f=1_T$ then implies $\nu(T)\le (|T|/|Y|)^{\eta/J}$.

Put $M=\sum_y\nu_y^h$, $\lambda_y=\nu_y^h/M$, $m_i=\mathbb E_\lambda A_i>d$,
$t_i=\mathbb E_\nu A_i$, $r_i=m_i/(m_i-d)$.
For pivot $v$ and tilt $f=1+w(A_v/m_v-1)$,

$$
\begin{aligned}
 D_i(f)&=1+w T_{vi}/H, &
 T_{vi}&=R_{vi} r_i,\\
 R_{vi}&=\frac{H\,\mathrm{Cov}_\lambda(A_v,A_i)}{m_v m_i}, &
 \mathbb E_{\mu,i} T_{vi}&=\frac{H(t_v-m_v)}{m_v}=:\Delta_v .
\end{aligned}
$$

Analogously write $U_{vi}=P_{vi}s_i$ for the blue response. Both $R,P$
are Gram matrices. It is important to control the difference between
the two column measures at scale $1/H$.

Use the additional test $f_*=M\nu^{1-h}$. Then
$\mathbb E_\lambda f_*=1$, $\mathbb E_\nu f_*\ge1$ by Cauchy–Schwarz,
and $D_i(f_*)=1+r_i\Delta_i/H$. The deletion bound implies
$\mathbb E_\nu x^\alpha\le3$ and $\mathbb E_\nu x^{-\alpha}\le2$ for
$x=|Y|\nu$ and $\alpha=\eta/(2J)$. These moments give the uniform estimate

$$
 (\mathbb E_\nu f_*^{1/h})^{hH}\le
 \exp\big(15H(2(1-h)/\alpha)^2\big).
$$

The exponent tends to zero as $H$ grows. Indeed,
$\mathbb E_\nu f_*^2=(\mathbb E_\nu x^{h-1})^2\mathbb E_\nu x^{2(1-h)}$.
Bounding the logarithm with $\log t\le t-1$ cancels the first-order
terms in $1-h$. [Moments.lean](Moments.lean) proves this with explicit
inequalities. Write $E_H(t)=(1+t/H)_+^H$. We have
$\mathbb E_\mu r_i\Delta_i\ge0$, so $E_H(t)\ge 1+t$ for all $t$ and
$E_H(t)\ge(1+t/2)^2$ for $t\ge0$ force the mean absolute value of
$\Delta_i$ to be small. See [Correlation.lean](Correlation.lean)
and [Average.lean](Average.lean).

### Why the row factors are nearly constant

Changing $\delta$ to $(1+t)\delta$ is allowed for $|t|\le1/4$.
Indeed a positive row forces $p+\delta<1$ and we have $p\ge3/7$.
By [Threshold.lean](Threshold.lean), maximality gives

$$
 \mathbb E_\mu\big((1+t)(1-t y_i)\big)_+^H\le1,
 \qquad y_i=\frac{\delta}{m_i-d}.
$$

If $|y_i-1|>10^{-9}$, one of $t=\pm10^{-10}$ gives a base of at
least $1+10^{-20}$. For $H\ge10^{36}$ the resulting power is at
least $10^{16}$. Hence very little mass is exceptional. In particular
$r_i=1+(d/\delta)y_i$ is close to the common factor $r=1+d/\delta$.
Applying this on both sides, together with the preceding centering
estimate, gives a set $F$ of active rows of mass at least $1-10^{-10}$
with both centering errors at most $10^{-6}$ and

$$ |r_i-r|\le 10^{-9}r,\qquad |s_i-s|\le 10^{-9}s,\qquad s=1+e/\gamma. $$

### Combining the two clique moves

Fix $v\in F$. Use tilt $w=1$ in the colour of the clique move and
$w=0.38$ in the other colour. The full tilt is supported on neighbours
of the appropriate colour. [TiltCosts.lean](TiltCosts.lean) bounds the
logarithmic costs for these tests by

$$
 L(p,J)=-J\log p+10^{-6},\qquad D_*(p,J)=J D(p,0.38)+2\cdot10^{-6}.
$$

For $w=-0.75$ nonnegativity follows from $p\ge3/7$ and the cost is
at most $J\log(1.75)+10^{-6}$. The blue tests use $q,K$.
The endpoint checks in [FinalPrices.lean](FinalPrices.lean) ensure

$$
 e^{-u+L(p,J)+D_*(q,K)}+e^{-z+L(q,K)+D_*(p,J)}\le0.89055.
$$

Put $(t,u')=(T_{vi},U_{vi})$ on a red edge and reverse the arguments
otherwise, including on the diagonal. Set $B_H(a,b)=E_H(a) E_H(b)$.
The total of $\mu_i B_H(t,0.38u')$ for $i\in F$ is at most
$0.89055+10^{-5}$. Here $10^{-5}$ accounts for $i=v$ using the terminal
bound. Three unrestricted tests give the following bounds on weighted
sums, without swapping the arguments according to colour.

| Pair of arguments | Upper bound |
| --- | ---: |
| $(T,-0.75U)$ | $10$ |
| $(-0.75T,U)$ | $10$ |
| $(-0.75T,-0.75U)$ | $8$ |

### A positive semidefinite bound

Let $x,y$ denote $R_{vi} r,P_{vi}s$ in the same order as $t,u'$.
Thus $|t-x|\le10^{-9}|x|$ and $|u'-y|\le10^{-9}|y|$.
The pointwise inequality in [Response.lean](Response.lean) is

$$
\begin{aligned}
 &0.89065 + 0.570855(x+y) + 0.71058xy +0.14385(x^2y+y^2x) +0.0044(x^3y+y^3x)\\
 &\quad\le B_H(t,0.38u')+0.000002\big(B_H(t,-0.75u')+B_H(-0.75t,u')\big)
 +0.000002 B_H(-0.75t,-0.75u').
\end{aligned}
$$

On $[-128,128]^2$, replace each $B_H$ on the right by $0.99999$ times
the corresponding exponential using $x,y$ in place of $t,u'$.
[Enclosure.lean](Enclosure.lean) bounds this exponential sum from
below by an affine function on each rectangle of a recursive subdivision.
Write $x^3=(x_+)^3-((-x)_+)^3$ and similarly for $y$. Whenever a
square or a cubed positive part has a negative coefficient, replace it
by its tangent at the midpoint of its interval. This gives a separately
convex upper bound for the left side, so four corner comparisons suffice.
The comparisons use rational arithmetic. Outside the square one of the
tests dominates the quartic growth directly.

Sum the inequality on $F\times F$ with weights $\mu_v\mu_i$. The
polynomial is symmetric, so the colour of the edge does not affect it.
After removing the constant, all seven monomials have nonnegative mean by
the Schur product theorem. [Kernels.lean](Kernels.lean) gives the Gram
argument directly. Divide both sides by $\sum_{v\in F}\mu_v>0$. The left
side is at least $0.89065(1-10^{-10})$. The right side is at most
$0.89055+10^{-5}+0.000002(10+10+8)$, a contradiction.

### Returning to ordinary degrees

In [TwinProjection.lean](TwinProjection.lean) take $Y=Z$ equal to the
entire induced set of order $N$ and use uniform column probabilities.
Suppose at least $\varepsilon N$ rows have red and blue degrees at least
$vN,wN$ respectively, with $p<v$ and $q<w$. Choose positive increments
so $d<v$ and $e<w$. Use these rows as $X$.
Then $S\ge\varepsilon N^{1+J+K}((v-d)(w-e))^H$. The bound for $S$
gives $\log N\le U(k+m)+C-L$ for any fixed $L$ and all sufficiently large $C$, since

$$u+\sigma c'\le (1+\tau+\sigma)U,\qquad z+\tau c\le (1+\tau+\sigma)U,
\qquad U=0.57528.$$

[Symmetry.lean](Symmetry.lean) uses convexity of $D(p,0.38)$ and $-\log p$
to cover $p+q=0.99999$ between $p=0.499995$ and $p=0.563$ by checking
the endpoints in each row of the parameter table. Interchanging the colours gives the other half.
A finite subdivision covers all vertices of both degrees at least
$0.436991N$, with slack to absorb the missing diagonal. At each split
retain at least half the rows. Outside that range use a single
neighbourhood step and induction, since $e^{-U}<1-0.436991$.
See [Bands.lean](Bands.lean).
Thus the diagonal pair improves on every host satisfying the proposed
bounds. It can participate in the common decrease of $C$ alongside all
the off-diagonal pairs. This justifies using the diagonal pair inside
their proofs, with no numerical assumption about Ramsey numbers.
Finally $2U<\log(316/100)$ absorbs the constant and rounding.

## Checking the certificate

Run the following commands at the repository root.

```sh
lake build TruthMines.DiagonalRamsey.Certificate
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/DiagonalRamsey/*.lean
```

[Checker.lean](Checker.lean) proves the rules used by [Witnesses.lean](Witnesses.lean).
The 64 off-diagonal lines use 159 local claims and 275 tests of the tradeoff.
Global references have the colour orientation in the low bit.
Each local block lists its conclusion followed by its dependencies in
reverse order. The first term uses a global interpolation as its anchor.
Each jump cites a later row of the block, so local dependencies are acyclic.
Only the global lines use the simultaneous argument.

[Rates.lean](Rates.lean) checks the strict endpoint tests in integer
arithmetic. Each term contains $w,a,b,y,z$ and five one-sided logarithm
bounds in that order. The bounds are upper estimates for $-\log p$,
$-\log y$, $-\log(1-y)$, $\log(1-z+z/p)$ and a lower estimate for
$-\log(1-z)$. The scale is $10^{11}$. [Fixed.lean](Fixed.lean) checks
each exponential comparison by starting with the tangent at zero on an
argument divided by $16^{11}$, then raising to the sixteenth power eleven
times, rounding down. All witness checks use Lean kernel reduction.
No numerical optimizer or external data file is required.
