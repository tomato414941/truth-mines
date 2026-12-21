# Five candidates and unrestricted metric distortion

**Draft in progress.** The target is the five-candidate case of [Charikar and Ramakrishnan, Conjecture 1](https://arxiv.org/pdf/2111.03694#page=18). This is the last candidate count singled out numerically in their conjecture. The proposed exact answer is the supremum of their equation (3) family with two names in the symmetric tail. In the notation of [the two-level result](../TwoLevel/README.md), it is the threshold for `TwoLevel.Family (1/2)`. The numerical goal is

$$2.0632328304 < D_5 \le 2.0632328305.$$

As in the four-candidate case, the decimal in the conjecture is rounded. The aim is sharpness of the examples, including for weak comparisons, pseudometrics and unbounded numbers of voters.

## Proposed verification

Use $L=(D-1)/2$. For a nonnegative vector $x$ with at least one zero, write $l_v(j)$ for the minimum of $x$ at or after $j$ in ballot $v$, and $d_v$ for the largest drop between an earlier and a later position, including equality. A row requires the lottery average of $\sum_v(l_v(j)-L d_v)$ to be nonpositive. This suffices by the triangle inequality applied with $x$ equal to the candidate distances from a benchmark.

1. Thin the support of a strict separation to five voter rankings. With the row mixture fixed, the candidate columns are five strict linear inequalities in voter weights. After sparsifying, approximate the positive weights by rational numbers and clear denominators.
2. On this support it suffices to keep rows where no nontrivial perturbation in both directions preserves all suffix minima and drops affinely. Normalize by $\sum x_j=1$. At a lottery failing some test, maximize the gap, then the squared norm among maximizers.
3. Thin a separation again, now on the row side. Deletion and the four-candidate theorem force each name to be the unique zero of a selected row. Either all five are singleton rows, covered by [the two-level theorem](../TwoLevel/Sharp.lean), or some singleton is missing.
4. The intended external certificate for `MixedCheck` covers the latter cases at $L=0.5316$. Enumerate the relevant rays using ties among maximal drops on the given support. Cover the cone of voter frequencies by subdividing pairs of generators. On each leaf assign a nonnegative nonzero integer lottery vector to each generator, extend linearly and normalize. Sign checks on quadratic forms prove all row inequalities throughout the cone. The proposal algorithm can use floating point, while acceptance must be by independent integer checks.

The support side is essential for computation. The five-candidate problem has genuinely new bias patterns, including rows with five distinct levels. The proof in [Four](../Four/README.md) relies on a layer decomposition special to at most four candidates.
