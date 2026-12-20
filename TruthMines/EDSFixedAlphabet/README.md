# Fixed-alphabet rank reduction in EDS (draft)

For a complete DFA with transition monoid in EDS, let n be the number
of states, k the number of letters, r the minimum attained rank, and
m = n - r. The proposed universal bound for an actual word attaining
r is
$$O\bigl(m\log(m+1)+m^{3/2}\sqrt{k\log(m+1)}\bigr).$$
In particular this is subquadratic for each fixed alphabet. There is
no strong connectivity, fixed-state, or cycle hypothesis.

[Questions.lean](Questions.lean) states both targets as propositions,
not as established Lean theorems. [TransposeSplice.lean](TransposeSplice.lean)
implements the literal-word splice used below. The finite grounding
average, without-replacement comparison, and optimized tilted moment
are verified in [LayerSums.lean](LayerSums.lean),
[Entropy.lean](Entropy.lean), and [CenteredMoments.lean](CenteredMoments.lean).
[Midpoint.lean](Midpoint.lean) checks the strict-majority argument,
complement matching, and the word assembled from the two layer means.
[Marginals.lean](Marginals.lean) proves the finite telescoping,
permutation transport and two neighboring-layer drift identities.
The global marginal estimate and EDS transfer remain hand arguments.

## Relation to the literature

The target is the fixed-alphabet arm of
[Volkov, item B3](https://arxiv.org/html/2508.15655v4).
[Almeida–Steinberg, Corollary 4.3](https://www.cmup.pt/cmup/jalmeida/preprints/Almeida-Steinberg-Matrix_mortality_and_Cerny-Pin_conjecture.pdf#page=9)
gives the all-alphabet bound m(m+1)/2, sharp if the alphabet grows
with n. The proposed improvement is for fixed k and is compatible with
that lower bound. Volkov's B1 and [Ananichev–Vorel](https://arxiv.org/abs/1701.07954)
concern the larger sink class. [Don–Zantema–de Bondt](https://arxiv.org/abs/1609.06853)
study fixed alphabets without the EDS hypothesis. The checked registry
hits did not identify the stated EDS upper bound.

## Hand argument: partial-injection mortality

Let X have m live points and let every literal be a partial injection.
Assume a word kills X. Let R(S) be the minimum number of letters killing
S, with R(empty) = 0, and R_j its uniform mean on j-subsets. A point
of least distance to a hole in a current s-set can be killed in at
most m-s+1 steps: the other live points on its shortest path have
strictly lower distance, so are outside the current set. Hence
$$0\le R(S)\le B:=m(m+1)/2.$$

Complete each a to a permutation P_a by matching its unused origins
and outputs. Put `Delta_a(S) = R(S) - R(S.P_a)`. The genuine
Bellman step and monotonicity of R imply Delta_a <= 1. On each
uniform layer Delta_a has mean zero. Thus `w_a=1-Delta_a` is a
probability density of relative entropy at most ell = ln(1+B).

For 1 <= t <= ceil(m/2) put
$$g_x(t)=\frac1m\sum_{j=0}^{t-1}
  \mathbb E_{|S|=j,\;x\notin S}[R(S+x)-R(S)].$$
A uniform ordered sample of t distinct points telescopes to
sum_x g_x(t) = R_t.

**Grounding.** Every completion orbit contains an unused output z
of some a, or that orbit would survive. For a uniform j-set Y
containing z, applying a to the completed predecessor Y.P_a^-1 gives
a subset of Y-z. Hence `R(Y.P_a^-1) <= 1+R(Y-z)`. The conditional
mean of `Delta_a(Y.P_a^-1)` on z in Y is at least -(m-j)/j:
its unconditioned mean is zero, and on the complementary event it
is bounded above by 1. Subtract this conditional mean from the
preceding inequality. The plus-marginal at z is at most m/j,
so `g_z(t) <= H_t`, the t-th harmonic number.

For U subset X, S uniform in each indicated layer, conditioning on
inclusion and exclusion gives
$$
\sum_{x\in U}(g_x(t)-g_{xP_a}(t))=
\sum_{j=1}^{t-1}\frac{m}{j(m-j)}\mathbb E_j[\Delta_a(S)|S\cap U|]
+\frac1t\mathbb E_t[\Delta_a(S)|S\cap U|].
$$
The final coefficient is 1/t because the subtracted lower marginal
does not occur at the endpoint layer.

Set p = |U|/m. Each moment on the right is the expectation of
Y = jp - |S cap U| under density w_a. By the normalized
elementary-symmetric mean inequality, its unweighted exponential
moment is bounded by sampling with replacement. For lambda >= 0,
$$
\log\mathbb E_j e^{\lambda Y}
 \le jp(\lambda+e^{-\lambda}-1)\le jp\lambda^2/2 .
$$
Jensen applied to exp(lambda Y)/w_a on its positive support gives
lambda E_(w_a) Y <= ell + log E_j exp(lambda Y). Optimization
bounds the moment by sqrt(2 ell j p); the zero-p case is immediate.

Choose a simple directed completion path from x to a grounded z in
its orbit (finite permutation inverses are positive powers). The
origin sets U_a along this one path are disjoint, so
sum_a sqrt(|U_a|/m) <= sqrt(k). Telescoping along the path and
using j < t <= ceil(m/2) proves
$$
g_x(t)\le H_t+\sqrt{2\ell k}\left(
   \sum_{1\le j<t}\frac{m}{\sqrt{j}(m-j)}+\frac1{\sqrt t}\right)
  \le H_t+5\sqrt{2\ell k t}.
$$
Therefore R_t is bounded by m times the last expression.

Transpose the partial injections; by reversing a true word the
transpose is mortal as well. Take its floor(m/2)-layer and the
original ceil(m/2)-layer. In each, strictly more than half of the
subsets have extinction length at most twice the displayed mean
bound (otherwise the mean exceeds that bound). Complementation
pairs a good transpose set S with a good forward complement.
Reversing a transpose word killing S gives a genuine prefix
whose live output avoids S. Append the word killing the complement.
This is `reverse_splice`. No completion or transpose-only letter
is executed. For m = 0,1 use the empty word or a killing literal.
The total is bounded by an absolute constant times the integer
budget in `Questions.lean`.

## Hand argument: representation transfer

1. In an irreducible rational representation of an EDS monoid with
   zero image, the apex regular J-class has rectangular block
   diagonal Rees sandwich support. Its L-sandwich block action is
   a mortal partial-injection action of the same named letters.
   Emptying it annihilates the simple representation. Its block
   count is at most the dimension since each rectangle contributes
   at least one invertible represented entry. See Almeida–Steinberg,
   (3.1), Proposition 3.1 and Theorems 4.1–4.2.
2. Concatenate one annihilator per simple quotient, in filtration
   order (Proposition 2.5). The integer budget for fixed k is
   superadditive in m: after removing the factor m its remaining
   factor is nonnegative and nondecreasing.
3. Apply Proposition 2.3. On each bottom strongly connected
   component use the differences of indicator vectors of its
   minimum-rank images. The dimension is at most the component
   size minus its minimum rank. The representation discarding
   paths entering the union of bottom components costs at most
   the remaining number of states. The total dimension budget
   is at most n-r.

## Remaining formalization

Assemble the checked grounding and moment inequalities into the
truncated marginal bounds, then use the proved midpoint assembly to
establish
`PartialInjectionBound`. The second step is to derive the row
action and dimension budget from the *actual* EDS predicate using
the semigroup apex and filtration. Ready requires both, not a
hypothetical row-action premise on `FixedAlphabetRankBound`.
