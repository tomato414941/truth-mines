# A power of log degree in the tridisc von Neumann inequality

For every positive integer $t$, we seek a scalar polynomial of degree at most
$4^{t^6+1}$ bounded by one on the closed tridisc, and a commuting triple of
nilpotent contractions on a finite-dimensional complex Hilbert space with
$\|p(T)\|\ge t/64$. This gives growth at least of order
$(\log n)^{1/6}$ at degree $n$ by monotonicity.

## Prior work and scope

[Paulsen's question (AIM 045)](https://github.com/MColbrook/AIM/blob/main/problems/045-is-there-a-uniform-polynomial-bound-for-three-commuting-contractions.md)
asks whether any finite uniform bound exists. [Hartz](https://arxiv.org/abs/2311.14548)
proves a constant for homogeneous polynomials and a logarithmic upper bound in
general. See also [Hartz and Wang](https://arxiv.org/abs/2602.14047) for the
cyclic Gram formulation.

[Kaiwen Jin's manuscript](https://github.com/MColbrook/AIM/pull/253) already
claims the negative qualitative answer. We learned the three orders and the
idea of switching on correlations at two large coordinates from that work.
Its scalar construction uses a cutoff of unspecified degree. Its bounds with
$N$ leaves yield a ratio of order $N^{1/21}/\sqrt{\log N}$ in the estimates,
with degree at least exponential in $N$. The new target is an explicit
degree lower bound, using a different scalar construction and a different
cost estimate for the operator.

## Proof plan

Set $m=t^2$. A leaf is a word of length three in an alphabet of size $m$.
Rank the leaves lexicographically in three orders, reversing digit $a$ in
order $a$. Set $h_{ja}=4^{r_a(j)}$ for zero-based ranks and take endpoint
$n_{ja}=2h_{ja}-1$. For any two orders, fixing the one digit they both
read forward makes their restrictions opposite.

* Start with the endpoint monomials. At each internal vertex combine the
  child polynomials $F_i$ on the torus by taking half the upper right entry
  in the ordered product of matrices with rows $(1,F_i/t)$ and
  $(-\overline{F_i}/t,1)$. The squared norm cost before halving is at most
  $(1+1/m)^m$. An odd alternating product starts and ends with a positive
  sign. The leading child in each order is always first or last, so every
  exponent is positive. Lacunarity separates the singleton terms, giving
  coefficient $(2t)^{-3}$ at every leaf.
* For a coefficient array $f$ on a finite box, add to its diagonal squared
  norm $\sum_v U(v)|f(v)|^2$ the squared norm
  $\sum_\rho |\sum_j f(n_j-\rho)|^2/U(\rho)$, retaining only terms where
  the argument is nonnegative and reaches at least two of the three
  thresholds $h_{ja}$. The positive decreasing potential $U$ charges
  each pair of axes and each value of the remaining digit once.
* A forward shift brings a term into the inner sum exactly when the second
  threshold is crossed. Both the input edge and the reversed output edge
  cross a second threshold, so both potentials drop by at least one.
  Weighted Cauchy–Schwarz absorbs the incoming term, with no factor for
  the number of terms already present. The crossing coordinate determines
  the leaf, preventing double charges. The shifts commute and are nilpotent
  on the box. Evaluation at the origin vector extracts the coefficient sum
  from the output at displacement zero. The norm cost is $U(0)\le 1+6m$.
