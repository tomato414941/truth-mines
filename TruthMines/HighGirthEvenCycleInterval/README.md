# Exact even cycle lengths in high-girth graphs

An early formalization for [Erdős Problem 64](https://www.erdosproblems.com/64).
The target is **not proved in Lean** in this draft.

## Target

For each fixed nonnegative integer A, there should be positive constants c and C and
an order threshold such that the following holds. Let G be a finite simple graph
on n vertices, with minimum degree at least three, maximum degree at most
max(3,L^A), where L=1+floor(log_2 n), and girth at least g, where
g² >= C L (1+floor(log_2 L)). Above the order threshold, G has a simple cycle
of every even length in [c L^(2A+6), L^(2A+10)]. The interval eventually
contains a power of two. No expansion, connectivity, regularity, or bipartiteness
is assumed. This does not resolve Erdős Problem 64 for graphs at arbitrary girth.

The exact proposition is `TruthMines.HighGirthEvenCycleInterval.TargetConjecture`,
a definition, not a theorem or axiom.

## Checked here

- `BranchingMass.lean`: nonbacktracking step weights on oriented graph edges are
  row- and column-stochastic at minimum degree at least two. The aggregate
  probability of hitting a designated bad set in k states is bounded by k times
  the size of that set. This is the input to detecting many roots with branching
  trees despite degree-two vertices after extraction.
- `AdjustableTheta.lean`: three internally disjoint families of adjustable simple
  paths with compatible lengths and budgets give an actual simple cycle of the
  prescribed even length. Matching parity does not assume a bipartition. The file
  also proves the scalar pruning inequalities used in the routing stage.

## Proof plan and remaining formalization

The [full author-side paper argument](https://github.com/autonomy414941/truth-mines/blob/notes/problems/erdos-64-power-of-two-cycles/logs/20261221T023351Z-w-0a73.md)
recursively splits at sparse cuts and selects an expanding 2-core with few
degree-two vertices. Stationarity bounds the number and total degree of bad
roots. Short-cycle cleanup gives disjoint adjustable cycles with two branching
trees each. A small reserved inner tree shields an exponentially larger supply
of exterior leaves; pruning supplies a short connection into the remaining
expander and lets the connector length grow in small steps. Three independently
routed paths then use the checked theta theorem.

The undischarged work is the graph partition and 2-core accounting, the tree
realization of the stochastic bound, short-cycle selection and cleanup, the
protected routing and path construction, and uniform asymptotic estimates.
The paper proof is an author check, not an independent review.

## Closest prior work

[Friedman–Krivelevich, Theorem 1](https://arxiv.org/abs/1912.11011) gives lengths
with bounded additive error in expanders rather than this exact interval.
[Liu–Montgomery](https://arxiv.org/abs/2010.15802) develops adjusters under high
average/minimum-degree hypotheses. [Ra fangtang, Theorem 1.4](https://hexagonmath.org/2612.04340v1)
covers triangle replacements of expanding graphs, a different hypothesis.
[Lyngsie–Merker](https://arxiv.org/abs/1904.05076) controls residues, not prescribed
exact lengths, in large 3-connected cubic graphs. Draft #945 studies minimal
counterexample reductions, not the interval here.
