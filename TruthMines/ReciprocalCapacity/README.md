# Geometric criteria for reciprocal integrability

## The circle problem

Question 3 of [Tianle Liu, *Universal Beta Incidence Angles*,
Section 10](https://arxiv.org/abs/2609.00603) asks for a characterization
of singular circle measures satisfying the absolute secant condition (3.1).

For **any** finite Borel measure $\mu$ on the circle of circumference
$\pi$, the following are equivalent.

1. For Lebesgue almost every $\varphi$,
   $\int |\cos(\varphi-\alpha)|^{-1}\,d\mu(\alpha)<\infty$.
2. For every $\varepsilon>0$ there is a closed $F$ of complementary
   length less than $\varepsilon$ such that
   $\sum_{n\ge0}\mu(\{x:d(x,F)<2^{-n}\})<\infty$.
3. For every $\varepsilon>0$ there is a countable family of arcs
   $B(x_i,3\cdot 2^{-n_i})$, $n_i\ge0$, such that
   $\sum_i 2^{-n_i}<\varepsilon$ and
   $\sum_{j\ge0}\mu(\{x:x\text{ is missed by every arc with }n_i\le j\})<\infty$.

The last sum is the integral of the least covering depth. In particular
the arcs cover almost all the mass. Their total length can be made
arbitrarily small. The closed-set test counts the scales at which a
point lies near $F$, equivalently the positive part of the logarithm
of inverse distance up to rounding.

The geometric tests permit clustering at different scales and apply
equally to atomic, continuous and mixed measures, even with full
topological support. In contrast with a pointwise test by a series of
local masses, they use **one** choice of exceptional region or cover
for all evaluation points.

See [Secant.lean](Secant.lean) for both equivalences and `secant_coe`,
which checks the quotient-circle kernel against the formula on real
representatives. The kernel takes the value infinity at a pole.

## The estimates behind the criteria

In a separable metric space with reference volume $\sigma$, put
$r_n=2^{-n}$ and assume
$2c\le 2^{dn}\sigma(B(x,r_n))\le 2^{dn}\sigma(B(x,4r_n))\le C$
uniformly. Define

$$
K_\mu(x)=\sum_{n\ge0}2^{dn}\mu(B(x,r_n)),\qquad
L_\mu(F)=\sum_{n\ge0}\mu(\{x:d(x,F)<r_n\}).
$$

For any closed $F$, $\int_F K_\mu\,d\sigma\le C L_\mu(F)$.
Conversely, for every measurable $E$ there is a closed $F$ with

$$
c\,\sigma(F^c)\le C\,\sigma(E^c),\qquad
c\,L_\mu(F)\le\int_E K_\mu\,d\sigma
$$

**simultaneously for all finite source measures** $\mu$. Remove dyadic
balls with less than $c r_n^d$ of their volume in $E$. A disjoint
selection controls the total volume of the enlarged balls by the volume
already lost. Every ball meeting the remaining closed set sees enough
of $E$ to reverse the first integral estimate by Tonelli.

When the support of $K_\mu$ has finite volume, almost everywhere
finiteness is therefore equivalent to the closed-set test. A second
packing argument gives exactly the countable cover criterion above
with budget $\sum_i 2^{-dn_i}$. It preserves control of the scale at
which each point is first covered.

* [Collars.lean](Collars.lean) and [Packing.lean](Packing.lean) give
  the two integral inequalities.
* [Criterion.lean](Criterion.lean) passes between estimates and
  almost everywhere finiteness.
* [Covers.lean](Covers.lean) converts between closed sets and covers.
* [Dyadic.lean](Dyadic.lean) compares the inverse and the dyadic series.
