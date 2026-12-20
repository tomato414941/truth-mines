# Reaching DHL[49, 2] in the classical Bombieri–Vinogradov range

The result uses a Lean 4 reduction and an [external exact rational certificate](../../certificates/unconditional-prime-gaps/README.md).
In [UnconditionalPrimeGap240.lean](UnconditionalPrimeGap240.lean) the Lean declarations have the types

```lean
unconditional_dhl_49_2 (hCert : Denom49ActiveTreeCert) : DHL 49 2
unconditional_boundedPrimeGapAtMost_240 (hCert : Denom49ActiveTreeCert) :
  BoundedPrimeGapAtMost 1 240
```

The finite inequality `hCert` is checked outside Lean. The proof of the
prime-distribution estimate itself is in Lean. The first conclusion means
that for **every** admissible set of 49 offsets, infinitely many translates
contain at least two primes. [PrimeGapDefsAndTuples.lean](PrimeGapDefsAndTuples.lean)
checks an admissible example of diameter 240 and deduces that infinitely
many **consecutive** prime gaps are at most 240. Only this example is used.
No global minimality of the diameter is asserted.

## How the threshold is crossed

[UnconditionalBombieriVinogradov.lean](UnconditionalBombieriVinogradov.lean)
proves the divisor-weighted maximum-residue estimate used here for
$Q\le\sqrt X/(\log X)^B$, excluding multiples of one exceptional prime
chosen for the entire scale. The prime sums stay in that classical range.
[TwoArrayPrimeSieve.lean](TwoArrayPrimeSieve.lean) and
[ProbedOrdinarySieve.lean](ProbedOrdinarySieve.lean) separate the
prime-weighted lower bound from the ordinary sum. Put

$$
 D=(F-V(F-U))^2+(VF)^2 .
$$

This is nonnegative, and $D-(2FU-U^2)=((F-U)-VF)^2+V^2(F-U)^2$.
The third array $V$ thus changes the ordinary denominator while the
prime-weighted lower bound only uses $F,U$. The [witness](Witness49BgCert.lean)
uses $\alpha=132/125$, $\beta=118/125$ and a constant plus single low and
paired high probes with cutoffs $96/125,48/125$ respectively.
The prime-sum budget is $\alpha+\beta=2$. The separate ordinary-sum
budget is $2\alpha+2(96/125)=456/125\le15/4$.

Write $J=49$ times `twoArrayMarginalEnergy α49 β49 0 F49 U49` and
$I=$ `canonicalProbedThreeArrayEnergy 49 α49 β49 pkt49 F49 U49`.
[Witness49Numerator.lean](Witness49Numerator.lean) proves
$J\ge3957655/10^6$. [Denom49TreeDecomp.lean](Denom49TreeDecomp.lean)
proves $I=v_0+A$ with $104441498\le10^8v_0\le104441574$.
The [checker](../../certificates/unconditional-prime-gaps/verify_active_tree.cpp)
evaluates the sum $A$ of the six active terms and checks
$-104441498<10^8 A<-5500199$. Lean then uses the **strict** inequalities

$$
 0<I<\frac{104441574-5500199}{10^8}
 =\frac{3957655}{4000000},\qquad 4I<\frac{3957655}{10^6}\le J .
$$

The external computation also gives $I<0.988939035308462$ and
$J/I>4.00192009689$ using the same numerator floor. This is a lower bound.
The [branch table](../../certificates/unconditional-prime-gaps/README.md#reproduction-intervals)
uses outward rounding only for display. The [derivation](../../certificates/unconditional-prime-gaps/DERIVATION.md)
explains why the midpoint contribution has a Jacobian factor of $1/2$
and why the mixed low/high density has a separate factor of $1/2$.

## Comparison

* [Polymath8b, Theorems 3.2(i) and 1.4(i)](https://arxiv.org/pdf/1407.4897)
  reached DHL[50, 2] and 246 with classical Bombieri–Vinogradov.
  [PrimeGapsLib](https://primegaps.axiommath.ai/paper/) formalizes a
  deduction of 246 with Bombieri–Vinogradov as an input.
* [Stadlmann](https://arxiv.org/abs/2608.31126) reached 240 combining
  Bombieri–Vinogradov with distribution estimates for partly smooth moduli.
  Smaller absolute bounds have also been reported, including
  [Song and Yue, Section 5](https://hexagonmath.org/pdf/2612.02650v1#page=495)
  with 158 and DHL[35, 2]. Their distribution argument includes moduli
  above the classical cutoff (see e.g. [Section 3](https://hexagonmath.org/pdf/2612.02650v1#page=133)).
  The advance claimed here is the 49-site strict inequality and the resulting
  sieve theorem **using only the classical range**. We make no absolute-record
  or priority claim.
* [Roeling, NeuralCert](https://arxiv.org/pdf/2609.30296#page=3)
  reports a trial value of 3.98867 at 49 for an enlarged-simplex search.
  [Allouch, Remark 5.2 and computational checks](https://zenodo.org/records/24665102/files/H246.pdf)
  reports about 3.986 at 49. These are results for particular trial families.
  Neither is an upper bound for all two-array weights. Here the low and paired
  high probes alter the denominator, so the comparison concerns crossing
  4 in the classical range.
