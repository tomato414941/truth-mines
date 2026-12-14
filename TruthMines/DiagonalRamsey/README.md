# Varying the row weight in a Ramsey bound

[The last theorem in Certificate.lean](Certificate.lean) proves that, for every
sufficiently large integer $k$,

$$R(k,k)\le \left\lfloor (137/40)^k\right\rfloor.$$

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

The key change here is [Weighted.raise](Weights.lean). It allows the density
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
The proof first works on any host satisfying those bounds.

A density estimate $(p,u,v)$ gives $\log |S|\le uk+v\ell+C-L$ for sets
whose number of **ordered blue edges** is at most $(1-p)|S|^2$.
Here $L$ is any fixed saving, valid for all sufficiently large $C$, uniformly
over hosts and clique orders. The density convention in [Graph.lean](Graph.lean)
counts the missing diagonal in our favour. At least one of the two colours
meets its threshold for any complementary pair $p,1-p$.

## The weighted induction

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

## From the induction to the diagonal

[Projection.lean](Projection.lean) sets $X=Y=S$ and $m=\ell$. Unit weights
give the density estimate $(p,a/(1+w),(b+c)/(1+w))$. The fixed saving
absorbs the density slack, and the missing diagonal costs at most $|S|$
in the unweighted sum.

[Closure.lean](Closure.lean) improves each proposed global bound by a fixed
positive amount in $C$. At high red density, interpolate the density estimate
with a global line, giving the density estimate a strictly positive share.
At low red density either use the analogous argument in blue at $1-p$, or
use a blue neighbourhood of size greater than $(1-p)|S|$ when
$e^{-B}<1-p$. In the latter case the old global bound on that neighbourhood
uses blue order $\ell-1$.

Finiteness gives a common decrement and a common lower threshold for $C$.
For any host start at a trivially large constant and iterate down to a
uniform constant. This discharges the assumptions on the entire family.
Apply one more estimate at $p=1/2$ in the denser colour. Its two costs
sum to strictly less than $\log(137/40)$, so the gap absorbs the common
constant and integer rounding for all sufficiently large $k$.

## Checking the certificate

Run the following commands at the repository root.

```sh
lake build TruthMines.DiagonalRamsey.Certificate
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/DiagonalRamsey/*.lean
```

[Checker.lean](Checker.lean) proves the rules used by [Witnesses.lean](Witnesses.lean).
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
