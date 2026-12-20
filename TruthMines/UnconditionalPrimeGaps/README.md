# Isolated clusters of selected primes

Fix an admissible set $H$ of 49 distinct nonnegative shifts. In every
sufficiently large interval $(X,2X]$, assign **each shift its own set**
$P_h$ of retained primes and its own retention fraction $\delta_h$.
The sets may depend on $X$ and on one another. The result gives a
translate with two selected primes and a prescribed neighborhood containing
no primes outside the tuple. For one sequence of selected primes, we
obtain a recurrent gap in $\{2a,4a,\ldots,240a\}$ with unbounded preceding
gaps for each positive integer $a$. We allow further targeted deletions
at a quantified cost.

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
$\theta\gamma\ge6247/12500$. For each $H$ and each fixed integer $M\ge0$ there is an $X_0(H,M)$
such that for **every** integer $X\ge X_0$ and all choices satisfying

$$
 \gamma\le\delta_h\le1,\qquad
 D_\theta(X,P_h,\delta_h)\le X/(\log X)^A \quad(h\in H),
$$

there is one $X<n\le2X$ and at least two distinct $h\in H$ for which
$n+h\le2X$ is prime and belongs to $P_h$. Finite sets of integers suffice
in the formal statement since only a finite window contributes.
The **same** $n$ satisfies

$$
 [n-M,n+M]\cap\mathbb P\subseteq n+H .
$$

For instance, take the [admissible tuple](PrimeGapDefsAndTuples.lean) in $[0,240]$
and $M=240+L$. Then $[n,n+240]$ contains at least two selected primes and
the $L$ integers immediately to either side of that block contain no primes,
including primes outside the selection. The two selected primes need not
themselves be consecutive among the ordinary primes.

For example $\theta=12499/25000$ and $\gamma=2499/2500$ have product
$0.499760016$. This allows a fixed positive fraction of omissions with
a test strictly below the square-root level. A count of omissions alone
does not give the test. The exponent $A$ is large because the
sieve uses a divisor-weighted estimate. This is an asymptotic result.

## Recurrent gaps after large gaps in the selected sequence

Let $S$ be any set of primes. Suppose that for arbitrarily large integers
$X$ there exist a finite reference selection $P$, a finite deletion $E$
and a number $\gamma\le\delta\le1$ such that $S$ contains every prime
in $(P\setminus E)\cap(X,2X]$ and

$$
 D_\theta(X,P,\delta)+\log(2X)\sqrt{3X|E|(1+\log X)^4}
 \le X/(\log X)^A .
$$

The witnesses can change with $X$. There are no conditions on the other
primes in $S$. In particular one may take $P=S\cap(X,2X]$ and no deletion.
A nonzero deletion can be targeted after seeing all the primes and pairs.
If the first term is at most half the budget, the remaining half covers
$|E|\le X^b$ for any fixed $b<1$ and all sufficiently large $X$, since
$X^{(1+b)/2}(\log X)^3=o(X/(\log X)^A)$.

[The recurrent-gap theorem](RecurrentGaps.lean) proves that the increasing
enumeration $s_0,s_1,\ldots$ of the primes in $S$ is infinite and has this
property. For every integer $a\ge1$ there is **one** $1\le d\le120$ such
that for every $L$ there exists an index $i$ with

$$
 s_{i+1}-s_i>L,\qquad s_{i+2}-s_{i+1}=2ad .
$$

The index and the three primes can depend on $L$. The integer $d$ can
depend on $a$ and $S$. Consecutiveness is tested in $S$.

Multiply the 49 shifts by $a$. This preserves their cardinality and
cannot increase the number of occupied residues at any prime. Take
$M=L+240a$ and a sufficiently large window passing the test.
The deletion estimate below transfers the distribution condition to
$P\setminus E$. The first two primes of $S$ at or above $n$ necessarily
lie in the translated tuple, and their predecessor in $S$ is below
$n-L$. Even if these first two include extra primes of $S$, the
isolation statement applies to **all** primes. Every original shift is
even and at most 240. The first internal gap is therefore $2ad$ for
some $1\le d\le120$. Finiteness fixes a single $d$ along an unbounded
sequence of $L$, hence for every $L$.

The isolation uses the congruence construction of
[Ahmad, Lemma 6](https://hexagonmath.org/pdf/2612.03963v1#page=4)
inside the sieve. For each forbidden position $n-M+e$ reserve a fresh
prime $p>M+\max H+e$, and require $n\equiv M-e\bmod p$. No $n+h$
is divisible by this prime. The lemma `reserve_wheel_factors` in
[the local transfer proof](ProbedOrdinarySieve.lean) chooses the wheel
large enough to contain every reserved prime, preserves all the other
components by the Chinese remainder theorem, and retains the residue
condition when extracting a translate from the positive weighted sum.
No prime at a forbidden position can equal its reserved divisor for
sufficiently large $X$.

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

For $\theta<1/2$, [`attainable_prime_selection`](DyadicPrimeSelection.lean)
proves the following **without a certificate**. For any fixed integer
$A\ge1$ and all sufficiently large $X$, write $S$ for the primes in
$(X,2X]$. For every $\delta\in[0,1]$ there is $R\subseteq S$ with

$$
 \big|\,|R|-\delta |S|\,\big|\le 3|S|/\log X,\qquad
 D_\theta(X,R,\delta)\le X/(2(\log X)^A)
$$

when $0\le\theta<1/2$. To round the density, minimize the increase
in the sum of squared class errors one integer at a time. A weighted
average of the two possible increases is bounded by the sum of the
squares of that integer's contributions. Each integer contributes in
one class per modulus, so the total square sum is at most
$QX\log^2(2X)$ for $Q=\lfloor X^\theta\rfloor$. Cauchy–Schwarz gives
$D_\theta\le Q\sqrt X\log(2X)$. The modulus-one estimate for ordinary
primes converts the logarithmic weights into the cardinality bound.

### One set chosen before all subsequent deletions

[`dyadicSelectionRecurrentGaps_of_certificate`](DyadicPrimeSelection.lean)
uses this construction for a prescribed sequence of fractions
$\delta_k\in[\gamma,1]$ with $\theta<1/2$. It produces a single set $R$
of primes. For all sufficiently large $k$ and $X=2^k$, its restriction to
$(X,2X]$ satisfies both displayed estimates with $\delta=\delta_k$. Indeed,
the windows are disjoint and the construction takes the union of the
corresponding finite sets.

Choose any fixed $b<1$ **after** choosing $R$. For every set $S$ such
that $|(R\setminus S)\cap(X,2X]|\le X^b$ for infinitely many of these
windows, the recurrent-gap conclusion holds for $S$ for every $a\ge1$.
There is no distribution hypothesis on $S$. In particular, take
$\theta=12499/25000$ and $\delta_k=\gamma=2499/2500$. The fraction of
primes in $R$ on the dyadic windows then tends to $2499/2500$.
Even after seeing $R$, one can erase up to $\sqrt X$ elements on each
window, or any fixed power below one, and insert any other primes.

The proof uses the deletion bound to get infinitely many retained primes
before indexing the sequence. The same residue-class estimate transfers
the test to the retained set on each good window, where isolation then
forces a recurrent gap. The selection, cost and indexing steps all enter
the proof for the single set $R$.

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

* [Ahmad, Theorem 3](https://hexagonmath.org/pdf/2612.03963v1#page=2)
  gives the first intersection with $\{2a,4a,\ldots,246a\}$ for ordinary
  primes. The result here covers selected sequences and gives $240a$.
  No priority is claimed for the ordinary specialization. In fact the
  [average in Song and Yue, Definition 3.529](https://hexagonmath.org/pdf/2612.02650v1#page=106)
  appears to give an ordinary endpoint of $158a$ with the same congruence
  argument. Their [Definitions 4.225 and 4.230](https://hexagonmath.org/pdf/2612.02650v1#page=424)
  allow an auxiliary position outside the fixed isolation window and a
  growing wheel. Reserve one sufficiently large prime per forbidden
  offset in that wheel, avoiding all 36 shifts, before applying their
  [positive average, Theorem 5.92](https://hexagonmath.org/pdf/2612.02650v1#page=494).
  Their full-prime average does not test membership in $S$.
* [Maynard, Hypothesis 1 and Theorem 3.1](https://arxiv.org/pdf/1405.2593#page=2)
  treats prime subsets in a general family of linear forms for sufficiently
  large $k$, with a quantitative count of translates. It leaves the required
  $k$ dependent on an unspecified constant. Here the forms are shifts,
  the centering and error assumptions differ, and the test gives two hits
  at an explicit $k=49$ even with separate selections and prescribed
  isolation.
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
  specify which primes lie in independently selected sets. A proof using
  moduli beyond the tested range would need an additional estimate to
  transfer to those sets.

### The threshold at 49 and at 50 shifts

Consider allowing the same selection and isolation steps in the classical
50-shift approach. A prime sum at a single shift uses only the test at
that shift. The selected indicator divided by $\delta_h$ has the same
main term as the prime indicator. The CRT restriction changes the allowed
residue, and the main term is independent of that choice. With at most
one selected hit, the sum of normalized marks is at most $1/\gamma$.
In the normalization of [Polymath8b, Theorem 3.12](https://arxiv.org/pdf/1407.4897#page=15),
a quotient $R$ gives the main-term score $\theta R/2$, allowing an
arbitrarily small loss. Hence the comparison is

$
 R>\frac{2}{\theta\gamma},\qquad
 \frac{2}{\theta\gamma}\le \frac{25000}{6247}.
$

Their [symmetric calculation at degree 27](https://arxiv.org/pdf/1407.4897#page=60)
already supplies enough margin at 50. Appending an extra shift to a
49-tuple allows that shift to supply one of the two hits. Even if the
extension is admissible and all estimates transfer, ignoring that
shift's marginal with the same symmetric weight retains $49/50$ of the
score. The published lower bound then certifies only
$(49/50)\,4.0043=3.924214$. This falls short even at full density.
The 49-variable three-array proof changes the denominator and leaves
the range of moduli in the marked prime sum unchanged. These comparisons
concern the published lower bounds. They impose no upper bound on what a
different enlarged-simplex calculation might achieve.

The precise issue with transferring the 35-shift argument appears in
[Song and Yue, Lemma 5.90](https://hexagonmath.org/pdf/2612.02650v1#page=494).
It uses [Lemma 4.237](https://hexagonmath.org/pdf/2612.02650v1#page=425)
with $0.23977+0.28520=0.52497$. The exact mixed prime products there
use distribution on restricted moduli extending past $X^{1/2}$.
Inserting a mark produces an extra class sum of
$({\bf1}_{P_h}-\delta_h)\log p$ on those moduli. The present assumption
controls that error only up to $X^\theta$ with $\theta\le1/2$.

### Quantitative comparison

[Maynard, Theorem 3.1](https://arxiv.org/pdf/1405.2593#page=2) gives,
for fixed sufficiently large $k$, a lower bound of order
$|\mathcal A(X)|/(\log X)^k$ for translates under his hypotheses.
The distribution condition there compares unweighted counts with their
mean over reduced classes at moduli coprime to an auxiliary integer, and
uses a saving of $(\log X)^{100k^2}$. The present test is log-weighted,
uses the actual prime sums as the reference, and requires a much larger
logarithmic saving. Our main comparison is the explicit threshold of
49 with individual marks.

For ordinary primes, see [Polymath8b, Remark 4.3](https://arxiv.org/pdf/1407.4897#page=26)
on counting translates and [Treviño, p. 10](https://math.colgate.edu/~integers/v79/v79.pdf#page=10)
for the lower bound of order $X/(\log X)^{50}$ for primes up to $X$
with an earlier prime within 246. One deleted endpoint can meet only a
bounded number of such pairs. Our lower bound on deletions for a selected
set with half the test budget is of order $X/(\log X)^{2A+6}$ at 240 in
a single window. This has a weaker logarithmic exponent. Its use here
is to give a uniform allowance for targeted deletions in the selected
sequence theorem.

The [full-density corollaries](UnconditionalPrimeGap240.lean) give
`DHL 49 2` and `BoundedPrimeGapAtMost 1 240`. The latter uses one
[explicit admissible 49-tuple](PrimeGapDefsAndTuples.lean) of diameter 240
and an elementary passage to consecutive gaps. These specializations
recover known conclusions. The isolated cluster theorem also gives the
recurrent-gap and deletion inequalities above.
