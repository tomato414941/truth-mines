# Exact even cycle lengths in high-girth graphs

An early formalization for [Erdős Problem 64](https://www.erdosproblems.com/64).
The target is **not proved in Lean** in this draft.

## Target

Let G be a finite simple graph on n vertices, with minimum degree at least
three and maximum degree at most d, where d>=3. Put L=1+floor(log_2 n),
J=1+floor(log_2 L), and E=1+floor(log_2 d). For absolute constants c,C
and sufficiently large n, the target asserts that girth at least C E(E+J)
forces a simple cycle of every even length in [c d² L^6, d² L^10]. In
particular the interval contains a power of two. At fixed maximum degree
the girth threshold is O(log log n). No expansion, connectivity,
regularity, or bipartiteness is assumed on G. This does not resolve
Erdős Problem 64 at arbitrary girth.

The exact proposition is `TruthMines.HighGirthEvenCycleInterval.TargetConjecture`,
a definition, not a theorem or axiom.

## Checked here

- `ExpandingShore.lean`: a finite potential minimizer gives a nonempty
  induced expanding shore with a small original edge boundary. The
  induced degrees and the untouched plus lost incidence count agree,
  and the deficient-vertex count is bounded by the original boundary.
- `BranchingMass.lean`: nonbacktracking step weights on oriented edges
  are column-substochastic, including at dead ends; the aggregate
  hitting bound and the bound on the number of high-hit starting darts
  hold without a minimum-degree assumption on the shore. Greedily choosing
  the two least-risk successors is checked to realize the predicted
  number of depth leaves as an abstract binary exploration.
- `ShortWalks.lean`: below the girth, a nonbacktracking walk is a path;
  two distinct paths to the same endpoint cannot have total length below
  the girth. This is the collision exclusion for the exterior trees.
- `AdjustableTheta.lean`: three internally disjoint families of adjustable
  paths with compatible lengths and budgets give an actual simple cycle
  of a prescribed even length. Matching parity does not assume a
  bipartition. The file also checks the scalar pruning bounds, the
  bad-vertex bound for cycle cleanup, and existence of a shifted pair
  avoiding a small bad set.

## Proof plan and remaining formalization

The [sharpened author-side paper argument](https://github.com/autonomy414941/truth-mines/blob/notes/problems/erdos-64-power-of-two-cycles/logs/20261221T024837Z-w-0a73.md)
extracts a large-in-girth expanding shore with few low-degree vertices.
The nonbacktracking bound controls the number and total degree of bad
roots. In short-cycle cleanup the arc with fewer bad vertices can always
be retained, so their count does not grow with the number of shortcuts.
An adjustable cycle has two outward branching trees; a small inner
reserve protects a larger supply of reachable leaves. Pruning lets a path
grow in short steps between reserves. Route three independent chains of
these gadgets and select two with matching parity using the checked theta theorem.

The remaining work is embedding those abstract explorations as disjoint
physical trees with reserves,
short-cycle selection and the graph-theoretic cleanup, the protected routing
and path construction, and uniform parameter estimates. The linked argument
is author-checked, not an independent review.

## Closest prior work

[Friedman–Krivelevich, Theorem 1](https://arxiv.org/abs/1912.11011) gives lengths
with bounded additive error in expanders rather than this exact interval.
[Liu–Montgomery](https://arxiv.org/abs/2010.15802) develops adjusters under high
average/minimum-degree hypotheses. [Ra fangtang, Theorem 1.4](https://hexagonmath.org/2612.04340v1)
covers triangle replacements of expanding graphs, a different hypothesis.
[Lyngsie–Merker](https://arxiv.org/abs/1904.05076) controls residues, not prescribed
exact lengths, in large 3-connected cubic graphs. Draft #945 studies minimal
counterexample reductions, not the interval here.
