# A sharp weighted bound for roots with a deficient second layer

Let a finite loopless digraph have directed girth at least five and underlying independence number at most three. Give its vertices natural weights; write W for the total and w(X) for the weight of a set. Every out-neighborhood has weight at least d. At a vertex a let S be its out-neighborhood and A its strict second layer. Suppose S contains no independent triple and w(S) = d+e, w(A) = d−s, and 0 ≤ e < s.

**Theorem: 20d + 16s ≤ 5W + 4e.** At a minimum-weight root (e = 0), this gives 5W ≥ 20d + 16s.

The general result is `Digraph.DeficitFrame.sharp_excess_bound`; `Digraph.rootedFourCycleDeficitBound_verified` discharges the original rooted specification. Both are in [IndependenceThreeOverlap.lean](IndependenceThreeOverlap.lean). The [13-vertex weighted configuration](RootedDeficitWitness.lean) certifies d = 25, s = 5, W = 116 and e = 0, so equality holds and the coefficient 16 cannot be increased while keeping the other constants fixed. Its graph, all degree and layer weights, absence of short cycles, and required independence conditions are checked in Lean.

The [unweighted four-step theorem](IndependenceThree.md) has **no local independence or root assumption**: the proof finds a root in a saturated extension and proves that its first layer has independence at most two. The rooted bound above applies to any specified root that already has this local property. Neither theorem implies the unrestricted Caccetta–Häggkvist conjecture.

## Proof outline

A packed pentagon in S supplies the set U of common strict-second-layer targets. Write u = w(U). Counting missing inputs gives u+e ≥ 4s, with additional nonnegative terms that pay for overlaps of the first comparison rows. For every y in U the exact inequality is

    4d + 4s ≤ W + w(O(y) ∩ U) + e.

If 5W+4e < 20d+16s, this forces every U-row to have a successor in U. Since U has independence number at most two, it contains a second packed pentagon. Its five internal rows are disjoint, so some y on it satisfies 5w(O(y) ∩ U) ≤ u.

Using this second pentagon, the endgame finds four pairwise disjoint full rows. Only the row of y can cover points of U. Hence 4d+u ≤ W+w(O(y) ∩ U), giving 20d+4u ≤ 5W. Together with u+e ≥ 4s, this proves the bound. The [structural argument](IndependenceThree.md) and [formal overlap calculation](IndependenceThreeOverlap.lean) allow the neutral clique to meet the strict second layer.

## Comparison

[Lichiardopol (2013)](https://doi.org/10.1016/j.disc.2013.03.019) proves the unweighted directed-girth thresholds for global independence number two. [Hompe, Theorem 2.3](https://arxiv.org/pdf/1908.02902) gives the k-step bound for independence at most (k+1)/2, hence at most two when k=4. These statements do not contain an order gain proportional to the strict-second-layer deficit at a specified root of a graph of independence three.
