# Close pairs after selecting and deleting primes

Fix an admissible set $H$ of 49 distinct nonnegative shifts. In every
sufficiently large interval $(X,2X]$, assign **each shift its own set**
$P_h$ of retained primes and its own retention fraction $\delta_h$.
The sets may depend on $X$ and on one another. The result gives a
translate with two selected primes from an explicit test on the
distribution of these sets. For a common selection we bound the cost
of subsequently destroying every pair at distance at most 240.

The proof has a [Lean reduction](UnconditionalPrimeGap240.lean) and a
[finite rational certificate](../../certificates/unconditional-prime-gaps/README.md).
Every gap theorem has the argument `hCert : Witness49Certificate`.
The certificate verifies three numerical bounds outside the Lean kernel.

## The test and the conclusion

Write $A=2^{195}+315$ and set

$$
 D_\theta(X,P,\delta)=\sum_{1\le q\le X^\theta}\ \max_{(a,q)=1}
 \left|\sum_{\substack{X<p\le2X\\p\equiv a\bmod q}}
   ({\bf1}_P(p)-\delta)\log p\right|.
$$

The inner sum runs over primes. It compares a selection with the
**actual primes in the same class**. In particular it vanishes identically
when all primes are retained and $\delta=1$.

[`selectedPrimeTuples49_of_certificate`](UnconditionalPrimeGap240.lean)
uses the [following quantifiers](SelectedPrimeTuples.lean).
Fix $1/4\le\theta\le1/2$ and $1/2\le\gamma\le1$ with
$\theta\gamma\ge6247/12500$. For each $H$ there is an $X_0$ such that
for **every** integer $X\ge X_0$ and all choices satisfying

$$
 \gamma\le\delta_h\le1,\qquad
 D_\theta(X,P_h,\delta_h)\le X/(\log X)^A \quad(h\in H),
$$

there is one $X<n\le2X$ and at least two distinct $h\in H$ for which
$n+h\le2X$ is prime and belongs to $P_h$. Finite sets of integers suffice
in the formal statement since only a finite window contributes.

For example $\theta=12499/25000$ and $\gamma=2499/2500$ have product
$0.499760016$. This allows a fixed positive fraction of omissions with
a test strictly below the square-root level. A count of omissions alone
does not give the test. The exponent $A$ is large because the
sieve uses a divisor-weighted estimate. This is an asymptotic result.

## How many deletions can destroy all close pairs?

Let $P$ be a common initial selection, $\gamma\le\delta\le1$, and let $D$
be **any** further deletion. If no two primes in $(P\setminus D)\cap(X,2X]$
are within 240, [`primePairCover240_of_certificate`](PrimePairCover.lean)
gives

$$
 \frac X{(\log X)^A}
  <D_\theta(X,P,\delta)
      +\log(2X)\sqrt{3X |D|(1+\log X)^4}.
$$

There is no test on $D$. In particular if the first term on the right
is at most half the left side, any deletion meeting all the pairs has

$$
 |D|>\frac{X}{12(\log X)^{2A}\log^2(2X)(1+\log X)^4}.
$$

This last display is rearrangement of the formal inequality. Choosing one
endpoint per pair shows that a single surviving pair would not suffice.
To prove the square-root term, take a maximizing class for each $q$ after
deletion. Two chosen classes intersect in at most one class modulo
$[q,r]\le X$. Group the second moment of their incidence counts by
$m=[q,r]$ and use $\sum_{m\le X}\tau(m)^2/m\le(1+\log X)^4$.
Cauchy–Schwarz on the deleted elements gives the bound.

### The distribution test is attainable

For $\theta<1/2$, [`attainable_prime_selection`](PrimeSelectionSeparation.lean)
proves the following **without a certificate**. For any fixed integer
$A\ge1$ and all sufficiently large $X$, write $S$ for the primes in
$(X,2X]$. For every $\delta\in[0,1]$ there is $R\subseteq S$ with

$
 \big|\,|R|-\delta |S|\,\big|\le 3|S|/\log X,\qquad
 D_\theta(X,R,\delta)\le X/(2(\log X)^A)
$

when $0\le\theta<1/2$. To round the density, minimize the increase
in the sum of squared class errors one integer at a time. A weighted
average of the two possible increases is bounded by the sum of the
squares of that integer's contributions. Each integer contributes in
one class per modulus, so the total square sum is at most
$QX\log^2(2X)$ for $Q=\lfloor X^\theta\rfloor$. Cauchy–Schwarz gives
$D_\theta\le Q\sqrt X\log(2X)$. The modulus-one estimate for ordinary
primes converts the logarithmic weights into the cardinality bound.

Consequently [`primeSelectionSeparation240_of_certificate`](PrimeSelectionSeparation.lean)
chooses one such $R$ before **all** competing sets and deletions. At the
parameters of the theorem, every $P$ with no close pair has discrepancy
larger than that of $R$ by more than $X/(2(\log X)^A)$. If only
$P\setminus D$ has no close pair, add the displayed square-root cost to
the discrepancy of $P$. This gives a quantitative separation between
achievable and pair-free discrepancy at a prescribed retention fraction.

## How the sieve pays for omissions

[UnconditionalBombieriVinogradov.lean](UnconditionalBombieriVinogradov.lean)
proves the divisor-weighted maximum-residue estimate for the ordinary primes
up to $\sqrt X/(\log X)^B$ with multiples of one exceptional prime omitted.
The displayed test on $P_h$ includes all moduli in its range.
[SelectedPrimeTuples.lean](SelectedPrimeTuples.lean) supplies a normalized
mark $1/\delta_h$ on retained primes, zero elsewhere, adjusts the end of
the shifted interval, and inserts the divisor weights by Cauchy–Schwarz.

[TwoArrayPrimeSieve.lean](TwoArrayPrimeSieve.lean) and
[ProbedOrdinarySieve.lean](ProbedOrdinarySieve.lean) use the nonnegative weight

$$
 W=(F-V(F-U))^2+(VF)^2,\qquad
 W-(2FU-U^2)=((F-U)-VF)^2+V^2(F-U)^2 .
$$

The third array $V$ can therefore change the ordinary sum while the
prime lower bound uses only $F,U$. The [profiles](Witness49BgCert.lean)
have cutoffs $132/125,118/125$. The packet has a constant, low probes
of cutoff $96/125$ and pairs of high probes of cutoff $48/125$.
The prime budget is $2$ and the ordinary budget is $456/125\le15/4$.
The radius parameter is rescaled by $\rho=2\theta$.
The bound on a mark is $1/\gamma=\rho M$ for $M=1/(2\theta\gamma)$.
Hence the sieve needs a strict inequality $J/I>4M$.

Write $J=49$ times `twoArrayMarginalEnergy α49 β49 0 F49 U49` and
$I=$ `canonicalProbedThreeArrayEnergy 49 α49 β49 pkt49 F49 U49`.
[Denom49TreeDecomp.lean](Denom49TreeDecomp.lean) gives $I=v_0+V_a$
with six active terms in $V_a$. The certificate yields

$$
 104441498\le10^8v_0\le104441537,\qquad
 -104441498<10^8V_a<-5547632,\qquad J\ge39576576/10^7.
$$

Thus $0<I<98893905/10^8$ and
$J/I>25000/6247\ge4M$. The proof uses rational comparisons throughout.

## Relation to prior work

* [Maynard, Hypothesis 1 and Theorem 3.1](https://arxiv.org/pdf/1405.2593#page=2)
  treats prime subsets in a general family of linear forms for sufficiently
  large $k$, with a quantitative count of translates. It leaves the required
  $k$ dependent on an unspecified constant. Here the forms are shifts,
  the centering and error assumptions differ, and the test gives two hits
  at an explicit $k=49$ even with separate selections.
* [Polymath8b, Theorems 3.12 and 3.13](https://arxiv.org/pdf/1407.4897#page=15)
  obtains $M_{50,1/25}>4.0043$ and reaches 246 in the classical range.
  [Section 9, item 1](https://arxiv.org/pdf/1407.4897#page=72) discusses
  49. For the ordinary simplex,
  [Corollary 6.4](https://arxiv.org/pdf/1407.4897#page=44) gives
  $M_{49}\le(49/48)\log 49<4$. The three-array inequality above concerns
  a different functional. It gives no value or barrier for $M_{49,\epsilon}$.
* [Stadlmann](https://arxiv.org/abs/2608.31126) uses additional
  distribution for partly smooth moduli to obtain 240 for all primes.
  [Song and Yue, Theorems 5.96–5.97](https://hexagonmath.org/pdf/2612.02650v1#page=495)
  obtain DHL[35, 2] and 158 for all primes. Their conclusions do not
  specify which of the primes lie in independently selected sets. A proof
  using moduli beyond the tested range would need an additional estimate
  to transfer to those sets.

The [full-density corollaries](UnconditionalPrimeGap240.lean) give
`DHL 49 2` and `BoundedPrimeGapAtMost 1 240`. The latter uses one
[explicit admissible 49-tuple](PrimeGapDefsAndTuples.lean) of diameter 240
and an elementary passage to consecutive gaps. These specializations
recover known conclusions. The new claim concerns the simultaneous
selection and deletion inequalities above.
