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
topological support. Liu's [Theorem 8.1 and Corollary 8.3](https://arxiv.org/pdf/2609.00603#page=26)
test a series of local masses at each evaluation point. Here **one**
choice of a closed set or countable cover works for all evaluation
points at a given budget. Both tests concern the distribution of
source mass and require no evaluation of the potential.

See [Secant.lean](Secant.lean) for both equivalences and `secant_coe`,
which checks the quotient-circle kernel against the formula on real
representatives. The kernel takes the value infinity at a pole.

## The capacity question in all dimensions

The first part of Liu's Question 1 asks for an intrinsic energy or
capacity condition equivalent to almost everywhere convergence of the
Wiener series (8.3). By Liu's Theorem 8.1 this is the almost everywhere
finiteness of the following integral for a finite Borel measure $\mu$
on the unit sphere of a real Euclidean space $E$ of dimension $d\ge 1$.

$$
I_\mu(u)=\int |\langle a,u\rangle|^{-1}\,d\mu(a).
$$

Write $V$ for ambient volume. Form the **single finite measure**

$$
\nu(A)=\int V\{z\in B(0,3):z-\langle a,z\rangle a\in A\}\,d\mu(a).
$$

This construction depends only on the unoriented directions with their
masses. A simultaneous rotation of all directions rotates the measure
and preserves the tests. The following are equivalent.

1. $I_\mu(u)<\infty$ for almost every $u$ on the unit sphere with
   respect to surface measure.
2. For every $\varepsilon>0$ there is a closed $F\subseteq E$ with
   $V(F^c)<\varepsilon$ and
   $\sum_{n\ge0}\nu(\{x:d(x,F)<2^{-n}\})<\infty$.
3. For every $\varepsilon>0$ there are countably many balls
   $B(x_i,3\cdot 2^{-n_i})$ in $E$, $n_i\ge0$, with
   $\sum_i 2^{-dn_i}<\varepsilon$ and finite $\nu$-integral of the
   least covering depth, with depth infinity at uncovered points.

Thus one asks how economically a *fixed superposition of projected
volumes* can be covered, allowing different scales on different parts.
This answers the capacity part of Question 1. The separate request
for a description in terms of pure unrectifiability and length is
outside the scope of this result.

### Why project a bounded ball?

For $0<r\le1$, let $T(a,x,r)$ be the set counted in the definition
of $\nu(B(x,r))$. It is empty when $|\langle a,x\rangle|\ge r$.
The two estimates used in the proof are

$$
r V(T(a,x,r))\le 4V(B(0,2r)),\qquad
V(B(0,r/4))\le r V(T(a,x,r))
\quad\text{if } \|x\|<1,\ 4|\langle a,x\rangle|<r,
$$

where the first bound holds for every $x$. To see both, introduce an
extra coordinate $t$ with $|t-\langle a,z\rangle|<r$. The resulting
set in $E\times\mathbb R$ lies inside $|t|<4$, $z\in B(x+ta,2r)$.
Under the conditions of the second bound it contains $|t|<1$,
$z\in B(x+ta,r/4)$. Tonelli gives the constants.

The bounds compare the critical potential $K_\nu$ defined below with
the dyadic reciprocal series, with a fixed factor four shift in scale
on the lower side. The two are finite together in the open unit ball.
The upper comparison holds everywhere, and $K_\nu$ vanishes for
$\|x\|\ge7$. This supplies the finite-volume hypothesis below.
Homogeneity of the reciprocal integral transfers the exceptional
sets between sphere and ambient space.

* [Euclidean.lean](Euclidean.lean) and [Tubes.lean](Tubes.lean)
  prove the ball and tube estimates.
* [Shadow.lean](Shadow.lean) constructs $\nu$ and proves the support bound.
* [Comparison.lean](Comparison.lean) proves both series comparisons.
* [Sphere.lean](Sphere.lean) gives `reciprocal_iff_capacity` and
  `reciprocal_iff_coverable` for all positive finite dimensions.

## The estimates behind the criteria

In a separable metric space with an s-finite Borel reference measure
$\sigma$ and a finite Borel source measure $\mu$, put $r_n=2^{-n}$.
Assume $d\in\mathbb N$, $0<c\le C<\infty$ and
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
