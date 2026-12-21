# The unrestricted optimum as a limit of uniform list guarantees

The quantity of interest is the optimal randomized metric distortion with full ordinal ballots and arbitrarily many candidates. Write $U(D)$ for the existence, on **each** profile, of one lottery meeting factor $D$ in every consistent pseudometric. Write $U_K(D)$ for the same statement when the lottery has to choose uniformly among $K$ entries, with repetitions allowed. Both predicates compare expected cost to each candidate, so they also cover zero benchmark cost.

The targets in [Main.lean](Main.lean) are

* $U(D)$ holds exactly when, for every $ε>0$, $U_K(D+ε)$ holds for all sufficiently large $K$.
* For $N>K>0$ with $(N-K)^2≥4N$, $U(D)$ implies $U_K(D+(D+1)(N-K)/K)$. This gives error $O(K^{-1/2})$ independently of the profile size.
* The unrestricted upper bound $2.12437422673$ gives $U_5(2.997)$ by a sharper six-draw estimate.

The last result uses exactly the external grid certificate of the [unrestricted theorem](../../../certificates/randomized-metric-distortion/Verification.md). Determining the numerical value of the unrestricted optimum remains open.

[Cai, Gao, Ramakrishnan and Wang](https://arxiv.org/abs/2602.08871) introduced the bounded randomness question. [Jia and Peng](https://arxiv.org/abs/2608.26854) obtained a list of length 164 beating 3 and a guarantee approaching $5/2$. Their compression theorem assumes a uniform bound on the deterministic distortion of every name in the support. Here we can use **any** input lottery meeting the unrestricted guarantee. The central step converts different fractional deletions on each ballot into the deletion of a single common set of whole entries.

## Proof plan

For a fixed benchmark $a$ let $c_v$ be its distance from voter $v$, $x_i$ its distance to name $i$, and $f_v(i)$ the positive part of voter $v$'s excess distance at $i$ over $c_v$. Then $f_v$ increases down the ballot and

$$0≤f_v(i)≤x_i≤f_v(i)+2c_v.$$

An input lottery $p$ meeting $D$ satisfies
$\sum_v\sum_i p_i f_v(i)≤(D-1)\sum_v c_v$.
Indeed replace the distance from $v$ to $i$ by its maximum with $c_v$. This still comes from a consistent pseudometric. In the space of functions with the supremum distance, map voters to their distance functions and each name to the pointwise minimum of its distance function with that of $a$. The coordinates $i$ and $a$ witness the required maximum.

Draw $N$ names independently from $p$. For a parameter $s>0$ let $e_v$ be the maximum, over all final segments of voter $v$'s ballot, of the number of draws in the segment minus $s$ times its probability. Include the empty segment. Suppose some sample has mean $e_v$ at most $r=N-K$. On each ballot fractionally delete its last $e_v$ entries, counting copies separately. The remaining counts are bounded by $s p$ on all final segments, hence against every $f_v$. Charge the deleted fractions at $x_i$. Let $z$ be their average over the ballots, topped up to total $r$ with entries still at most one.

We can delete $r$ whole sampled entries $B$ such that

$$\sum_i z_i x_i ≤ \frac{1}{|V|}\sum_v\sum_{j∈B} (f_v(j)+2c_v).$$

To see this, give each voter one unit of time. Start with supplies $|V|z_i$. With $t$ voters remaining the supplies are in $[0,t]$ and sum to $rt$. Consume $r$ units on the next ballot, at most one per entry, leaving all remaining supplies at most $t-1$. Among such consumptions minimize the sum of ranks weighted by amounts consumed. Entries at the upper limit must remain at the upper limit, and exhausted entries stay exhausted. Choose $B$ at the last ballot to contain all entries still at the upper limit, no exhausted entry, and otherwise the latest remaining names. On every ballot, any consumption outside $B$ is at an entry ranked at least as early as every entry of $B$ receiving less than one unit. Otherwise a transfer would have improved the minimum, since the earlier entry survives and the later entry was left below its upper limit. Thus the consumption can be charged to $B$ as claimed.

Summing and cancelling the costs of those same entries gives factor

$$1+\frac{s(D-1)+2r}{K}.$$

## Finding the sample

For $s=N$, symmetrize with a second independent sample. Independently swapping each pair preserves the joint law. For each of the two lists the maximal signed sum over final segments is bounded in expectation by $\sqrt N$. Read the signs in order and apply the recursion $M↦\max(0,M±1)$, which increases the mean square by at most one. This proves the claimed transfer. Conversely lists are lotteries and the unrestricted feasible set is closed by compactness of the lottery simplex on each fixed profile.

For $N=6$, $K=5$ take $s=7.1$. The extremal one-ballot discrepancy is bounded by the maximum of zero and $j-sU_{(j)}$ for $j=1,\ldots,6$, with the $U_{(j)}$ uniform order statistics measured from the bottom. Its expectation is $125708862030/128100283921<1$. A finite grid upper estimate suffices. For a fixed threshold the event of exceeding it is a union of count events on nested final segments. Enlarge their masses to the prescribed threshold fractions. Classify by the last violated count to evaluate the resulting finite probability. This only uses a single ballot at a time, so averaging over voters supplies one common sample.
