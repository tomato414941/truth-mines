# Mahler values and curve periods

Write $E=\overline{\mathbb Q}$ and let $P$ be the field generated over
$E$ by iterated integrals of regular differentials on smooth affine
curves over $E$, along piecewise smooth paths with algebraic endpoints.
The [definition](../Core/NumberTheory/Transcendence/Curves/PeriodDefs.lean)
uses nested interval integrals. In particular $P$ contains $\pi$ and all
logarithms of nonzero algebraic numbers.

## Linear disjointness

Let $M$ be the field generated over $E$ by **all Mahler values**.
Then $M$ and $P$ are linearly disjoint over $E$. In particular
$M\cap P=E$, and every family in $M$ algebraically independent
over $E$ stays so over $P$. The statements are in
[MahlerField.lean](MahlerField.lean).

A [Mahler function](Scalar.lean) for an integer $q\ge 2$ is analytic
at zero with Taylor coefficients in $E$, meromorphic on the open unit
disk, and satisfies a germ identity

$$
\sum_{j=0}^{m-1} p_j(z) f(z^{q^j}) = 0,\qquad p_j\in E[z],
$$

where at least one $p_j$ is nonzero. Its values are taken at algebraic
points in the open unit disk where $f$ is analytic. One may mix bases
and arguments freely. A coefficient can vanish at the point, and the
orbit can pass through poles of $f$.

The [linear disjointness theorem of Faverjon and Adamczewski, §1.1](https://arxiv.org/pdf/2611.12396#page=3)
separates algebras of Mahler values for inequivalent base and argument
pairs. Here one side can contain all pairs together. The other side
is the field of curve periods. The argument does not require the
classification of relations internal to the Mahler values.

## Logarithms over the Mahler field

[Logarithms.lean](Logarithms.lean) proves that a family of complex
logarithms of algebraic numbers, linearly independent over $\mathbb Q$,
is algebraically independent over $M$. The choice of branches is
arbitrary. In particular

$$
\pi,\quad \log 2,\quad \log 3,\quad \log 5,\quad \log 7,\quad\ldots
$$

are jointly algebraically independent over the field of **all** Mahler
values. Every nonzero logarithm of an algebraic number and $\pi$ are
therefore transcendental over $M$.

The [logarithm theorem](../Core/NumberTheory/Transcendence/Proofs/IndependentLogarithms.lean)
from the OpenAI Math library gives algebraic independence over $E$.
These logarithms belong to $P$ by the integral of $dx/x$. Symmetry of
linear disjointness transfers independence of all their monomials to
$M$. For the displayed family, the proof uses the rational independence
of $2\pi i$ and the prime logarithms, then rescales the first coordinate
by a nonzero algebraic number.

## Arbitrary subseries

Fix integers $q,b\ge 2$. For any pairwise disjoint family of infinite
subsets $A_i\subseteq\mathbb N$, the numbers

$$
x_i=\sum_{n\in A_i} b^{-q^n}
$$

are algebraically independent over $P$. There is no restriction on
how fast the successive elements of $A_i$ grow. In particular the
full series is a [Mahler value transcendental over $P$](Fredholm.lean).
Its analytic realization $F(z)=\sum_{n\ge0}z^{q^n}$ satisfies
$F(z)=z+F(z^q)$ in the open unit disk.

More generally, adjoining to $M$ all subseries $\sum_{n\in A}a^{q^n}$
at **all** algebraic $|a|<1$, for all $q\ge 2$ and all $A$, still gives
a field linearly disjoint from $P$ over $E$. See [Subseries.lean](Subseries.lean).
This last statement allows arbitrary dependencies among the generators.

The proof has two parts.

* For [approximation](SparseApproximation.lean), use the partial sum
  before index $s(n)$ and the small parameter $t=a^{q^{s(n)}}$ with
  $q^{s(n)}$ comparable to $n$. The partial sums have logarithmic
  height $O(n)$ in a fixed number field. For each fixed $J$ the
  ultrafilter fixes the next $J$ membership decisions, so the next
  block is a fixed polynomial in $t$. The tail is $O(|t|^{q^J})$.
  This puts all these values in the same approximation field as $M$.
* For [independence over $E$](SparseIndependence.lean), expand a
  nonzero integer polynomial in the truncated series. Pick a monomial
  of maximal degree $d$ and widely separated indices $n_j$ from its
  designated sets. The exponent $S=\sum_j q^{n_j}$ is
  [isolated](Isolated.lean) among all sums of at most $d$ powers.
  To see this, reduce modulo $q^{n_j+1}$ for every $j$. Every nearby
  sum must have a summand in each of $d$ disjoint windows. This uses
  all its summands and forces equality up to permutation. Disjointness
  of the sets identifies the monomial. Each exponent has a
  [bounded number of representations](CountPowers.lean) depending only
  on the degree. Consequently one can choose the gap $R$ so large
  that, after multiplication by $b^S$, earlier terms are multiples
  of $b^R$, the central contribution is nonzero of magnitude below
  $b^R$, and the remaining tail has magnitude below $1/2$. This works
  uniformly for all sufficiently long truncations. Passing to the
  limit and applying linear disjointness gives the result over $P$.

## Proof of linear disjointness

1. Sample rational sequences of at most exponential height along a
   free ultrafilter. Filter their $E$-algebra by total degree, allowing
   arbitrary powers of exponentially small linear combinations at
   zero degree cost. Work modulo errors of size $O(\exp(-wn))$ at
   precision $w$.
2. Let $h(D)$ be the dimension over $\mathbb Q$ of the rational germs
   in a box of partial degree $D$. At precision a sufficiently large
   fixed multiple of $D$, the image of the box has dimension at least
   $h(D)/2$ over $P$. Otherwise independent small linear forms, after
   clearing denominators, contradict the
   [curve-period subspace theorem](../Core/NumberTheory/Transcendence/Proofs/CurvePeriodSubspace.lean).
   The ultrafilter selects one rational exceptional subspace.
3. Suppose a finite $E$-independent family has a $P$-linear dependence
   and admits approximations of bounded filtered degree at every
   precision. Multiplication by the family sends one filtered space
   into a space a fixed number of steps higher. The associated
   [matrix pencil](Pencil.lean) is injective for every nonzero
   parameter over $E$. The Nullstellensatz preserves this property
   over $P$. The purported dependence therefore forces the dimension
   over $E$ to grow by at least $h(D)/2$ per step.
4. Even after linearly many steps, terms of sufficiently large small
   parameter degree vanish at this precision. The remaining monomials
   lie in a fixed dilation of the original box, whose dimension is
   $O(h(D))$ by division of exponents with remainder. This contradicts
   step 3. See [Transfer.lean](Transfer.lean) for the comparison.
5. For a Mahler orbit choose stages $s(n)$ with $q^{s(n)}$ comparable
   to $n$ and $|\alpha^{q^{s(n)}}|\le\exp(-n)$. The joint height of a
   row of the transition product increases additively. Its entries
   have logarithmic height $O(n)$ in a fixed number field. A trace-dual
   basis gives controlled rational coordinates. The Taylor expansions
   now have filtered degree cost at most one at every precision.
6. [Companion.lean](Companion.lean) passes from a scalar equation
   starting at any iterate to a finite system. If the first term occurs
   at index $j$, start the orbit at a $q^j$-th root of the argument.
   Meromorphic continuation promotes the germ identities to identities
   off isolated exceptions. On a sufficiently late tail the matrix
   entries are regular. [RegularDerivatives.lean](RegularDerivatives.lean)
   enlarges the system to include the derivatives, so all Taylor
   coefficients there belong to the approximation field.
7. For the finite trip back along the orbit, use
   [quotients of analytic germs](QuotientGerms.lean), with identities on
   punctured neighborhoods. At the evaluation point the chosen component
   is analytic. The first nonzero derivative of the denominator recovers
   its value by the product rule. This handles intermediate poles and
   cancellations without assigning arithmetic significance to the value
   of a quotient at a zero of its denominator.

[Adamczewski and Faverjon, Lemma 3.2](https://arxiv.org/pdf/2611.12396#page=10)
also give a regularization for scalar values. Steps 6 and 7 supply the
passage to arbitrary values within the proof here. The disjointness
with curve periods comes from the dimension estimates in steps 1–4.
