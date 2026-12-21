# The sharp metric distortion threshold with at most three rankings

Work in progress. The two directions in [Sharp.lean](Sharp.lean) are the
targets of this formalization. The proposed result concerns the uniform
optimal distortion question of [Charikar and Ramakrishnan](https://arxiv.org/abs/2111.03694)
with arbitrary numbers of candidates and voters. At most three different
linear orders occur. A single order can occur any number of times, and
voters sharing an order can have different locations.

The target is the **same exact constant** as the unrestricted-count
[two-level benchmark](../TwoLevel/README.md), between 2.11263537 and
2.11263538. Two rankings give at most 2. Thus three rankings would
already suffice for the full conjectured lower bound, and any increase
over it would require at least four rankings. The problem for arbitrarily
many rankings would remain open. The closest unrestricted upper bound here
is [2.12437422673](../GroupScores/Main.lean). See also
[Cai et al., §§4–6](https://arxiv.org/pdf/2609.08259v2).

## Upper bound strategy

Use the biased metric criterion with half-excess L = (D−1)/2. Delete
unanimously dominated names. With three distinct leaders write Pᵥ(i)
for the prefix through i and qᵥ(S) for the lottery mass strictly following
all members of S. Use Q for the expectation of q and π for plurality.

For each pair of rankings v,w with leaders X,Y and shares α,β, let γ
be the remaining share. Write Q₂ = αqᵥ+βq𝓌. Put K = Pᵥ(Y) ∪ P𝓌(X) and
Uᵢ = Pᵥ(i) ∪ P𝓌(i). In addition to Q({i}) ≤ L(1−πᵢ), impose

    Q₂(K) ≤ Lγ
    Q({i}) + Q₂(Uᵢ) ≤ L(1+γ)        for nonleaders i in K.

Take v,w to have the two smaller bias drops, say a ≤ b, and write H
for the maximum bias. The last drop is H by lack of unanimous pairs.
Choose a zero i after a maximum there. Split bias thresholds at a,b
and a+b. Above b the sublevel contains Uᵢ and there is no contribution
from the third ranking. Above a+b it contains K. The interval from b to
min(H,a+b) can be paid for jointly with the same length below a.

On strict infeasibility take nonnegative multipliers separating every
column. Record the three leader columns and the weighted average of all
nonleader columns, grouping the latter by positions among the leaders.
There are 12 or 14 possible positions across the three rankings up to
symmetry of the leader pattern. This gives linear and quadratic tests at
each frequency vector.

A crucial extra test uses the mass before the anchored pair terms can
contribute. Sort nonleaders by w. For a prefix of weight h let S(h)
be the greatest cumulative mass through its members on v, and I(h) its
integral from zero. The contribution received in that prefix from the
second terms via v is at most α(h S(h)−I(h)), because each recipient
must follow the **entire** prefix through its source in w when read on v.
A recurrence over consecutive prefixes, with an error term for the other
leader positions, gives the inequality in `PrefixCheck`.

[Checks.lean](Checks.lean) spells out the finite-dimensional obligation.
The [independent verifier](../../../certificates/randomized-metric-distortion-three-types/Verification.md) subdivides the two-dimensional frequency
simplex, using positive definite matrices plus nonnegative multiples of
products of linear constraints. It checks every mixed coefficient of
the interpolation in integer arithmetic. Only a small neighborhood of
the sharp pure singleton parameters survives. Here the [leader inequalities](Leaders.lean)
and the [two-level moment comparison](Absorb.lean) absorb the extra pair terms
directly. [Near.lean](Near.lean) proves that no such system satisfies the
certificate hypotheses and the actual distortion inequalities at once.

## Lower bound strategy

Localize any triple that beats 2.11263537 in the two-level formula using
a homogeneous quintic with a quadratic penalty. Near that triple use
orders X T Z Y, Y T₀ Z T₁ X, Z T Y X with T the same tail on all three.
The three internal orders must be coordinated so that every tail name
has nearly the same mean preceding weight, despite the insertion of Z.

This is a constant-sum coupling of uniform ranks with a gap in the second
coordinate. Split at the gap. A mixture of two overlapping distributions
on the third coordinate leaves three uniform marginals in the first
group and two uniforms plus one decreasing step density in the second.
The coupling criterion is a special case of
[Wang and Wang, Joint Mixability, Theorem 3.2](https://www.math.uwaterloo.ca/~wang/papers/2015Wang-Wang-MOR.pdf).
The planned proof uses separation by continuous tests. Maximize a test
over translated mixtures of uniforms with a fixed sum of means and
bounded lengths. A vertex has at most four intervals across all three
axes. Removing a positive mass of exactly coupled triples leaves decreasing
step densities with the same length condition, contradicting maximality.
A finite mesh and the singleton witnesses give ordinary finite elections
in strict metrics.
