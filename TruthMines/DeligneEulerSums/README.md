# Numerical independence of level-two Euler sums

For a string of positive integers $s=(k_1,\ldots,k_d)$ put

$$
E(s)=\lim_{N\to\infty}
\sum_{N\ge n_1>\cdots>n_d\ge1}
\frac{(-1)^{n_1}}{n_1^{k_1}\cdots n_d^{k_d}},
\qquad E(\varnothing)=1.
$$

The sign is on the largest summation variable. [Numerical.lean](Numerical.lean)
defines these ordered sums and proves convergence, including $k_1=1$.
All the statements below concern actual complex numbers.

## Theorems

Use the alphabet of odd positive integers with $\cdots\prec5\prec3\prec1$.
A Lyndon word is nonempty and strictly smaller in lexicographic order
than each of its nonempty proper suffixes. See [Indices.lean](Indices.lean)
for the order via the prefix code $k\mapsto X^{k-1}Y$ with $X<Y$.

In the namespace `TruthMines.DeligneEulerSums`,
[Results.lean](Results.lean) proves the following statements with no hypotheses.

* `algebraicIndependent_alternating` proves that $\pi$ and all $E(s)$ for
  odd Lyndon words $s$ are jointly algebraically independent over
  $\overline{\mathbb Q}$.
* `algebraicIndependent_classical` replaces the singleton values by $\log 2$
  and $\zeta(3),\zeta(5),\ldots$. The depth-two value $E(3,1)$, for
  example, occurs alongside these numbers and $\pi$ in the same family.
  The normalizations follow from $E(1)=-\log 2$ and
  $E(k)=(2^{1-k}-1)\zeta(k)$ for $k\ge 2$.
* `linearIndependent_euler` proves linear independence of $E(s)$ over
  $\overline{\mathbb Q}(2\pi i)$ for **all** odd strings $s$, including
  the empty string. `linearIndependent_products` proves linear independence
  over $\overline{\mathbb Q}$ of $\pi^a E(s)$ for the same strings and
  all integers $a\ge0$, with no fixed-weight restriction.

[Deligne, *Le groupe fondamental unipotent motivique de*
$\mathbb G_m-\mu_N$, §7, Theorem 7.2](https://numdam.org/item/10.1007/s10240-010-0027-6.pdf#page=31)
proves a spanning assertion for general level-two values. The numerical
independence of the monomials (7.2.2) is there conditional on Conjecture 5.6.
The algebraic theorem above gives the independence part directly, even
with arbitrary powers of $\pi$ and algebraic coefficients. The Lean proof
does not use Deligne's spanning result or assume a period conjecture.
It does not formalize the spanning assertion for arbitrary sign patterns.

## Comparison with Family 382

The upstream [Hoffman assembly](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/HoffmanBasis.lean)
treats ordinary multiple zeta values. The release also contains a
[separate Dirichlet assembly](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/CommonPeriodFields.lean#L403-L416)
for opposite-parity values, with [an explicit Catalan coordinate](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/Dirichlet/Index.lean).
We treat those as prior claims. The advance here concerns higher-depth
alternating sums. The Dirichlet assembly is outside the proof dependencies.

## Proof map

1. [PowerSeries](PowerSeries.lean), [Boundary](Boundary.lean) and
   [PathExpansion](PathExpansion.lean) compare the numerical sums with
   coefficients of a straight path. Summation by parts controls approach
   to the boundary. [TransportPath](TransportPath.lean) changes the tangent
   at zero without changing words ending in $Y$. The two paths to an
   ordinary point have the usual associator as their transition.
2. [Arithmetic](Arithmetic.lean) invokes the verified comparison
   `LoopD.DQual.assembled` on these paths together with logarithm entries.
   [Kummer](Kummer.lean) and [LogArrows](LogArrows.lean) prescribe simultaneous
   translations while fixing the Tate period. A relation with algebraic
   coefficients uses only finitely many of them. [Parameters](Parameters.lean)
   and [RelativeGraph](RelativeGraph.lean) retain their number field in the
   specialization.
3. [Distribution](Distribution.lean) and [Generators](Generators.lean)
   extract a new displacement in each odd weight. In odd weight $n\ge3$,
   the ordinary and alternating leading terms at $X^{n-1}Y$ have a common
   nonzero scale, with respective factors $2^{n-1}$ and $1-2^{n-1}$.
   This parity difference controls the extra terms from the associator
   action. Weight one comes from the translation of a logarithm of 2.
4. [Transport](Transport.lean) iterates commutators along a Lyndon
   factorization. [Rows](Rows.lean) proves the resulting matrices have
   full rank by reduction of normalized 2-adic integer entries modulo 2.
   [Density](Density.lean) eliminates successive groups of variables of
   a polynomial vanishing on the orbit.
5. For linear relations, [Differences](Differences.lean) builds ordered
   products of finite differences in the span of a restricted orbit.
   This keeps track of non-Lyndon strings as well. [Separation](Separation.lean)
   eliminates the maximal weight and depth of a putative relation.
   [Constants](Constants.lean) permits coefficients in the Tate field.

## Verification

The [Apache-2.0 comparison library](../Core/OAI/README.md) is separate
from the MIT proofs in this directory. From the repository root run

```sh
lake build TruthMines.DeligneEulerSums.Results
python3 -E -B tools/verify_lean.py --compiled --require-compiled --allow-no-theorems --jobs 2 --timeout 600 TruthMines/DeligneEulerSums/*.lean
```
