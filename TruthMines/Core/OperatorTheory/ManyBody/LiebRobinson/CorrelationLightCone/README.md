# Finite-volume generation of connected correlations

**Foundation track:** quantum-many-body-info, k-local Hamiltonian spectral
and locality theorems.

Draft: the two `...Goal` declarations in
[CorrelationLightCone.lean](../CorrelationLightCone.lean) are **unproved
propositions**, not formalized theorems. They express the full physical
endpoint of the correlation-generation argument of
[Bravyi, Hastings and Verstraete](https://arxiv.org/pdf/quant-ph/0603121#page=3),
equation (2) and the connected-correlation bound that follows it.
No claim of mathematical novelty or an infinite-volume theorem is made.

The target uses the repository's actual time-continuous interaction with
positive site dimensions, the actual two-time Schrödinger propagator,
and its existing density matrix. The initial condition is an exponential
bound on connected correlations for disjoint supports. The finite-rate
form uses the integrated physical interaction rate. The graph form derives
a volume-independent velocity from the graph degree and the per-site
interaction budget. It applies to graph shortest-path metrics whenever
finite, and to any metric in which graph edges have length at most one.

## Proof route and checked components

1. Use the physical [finite-volume Lieb–Robinson theorem](../FiniteRate.lean).
   The fully proved [kernel module](Kernel.lean) constructs a positive
   symmetric graph kernel with uniform convolution and row bounds and
   bounds the actual interaction rate of a nearest-neighbor system.
2. On the two neighborhoods, use the actual normalized complementary
   partial trace of each evolved operator. [Localization.lean](Localization.lean)
   defines it using the existing spin splitting and partial trace and proves
   its exact support and fixed-point properties. The remaining norm argument
   is to identify this map with a uniform average of signed-permutation
   conjugations on the entire complementary tensor factor. Relabeling this
   average makes it invariant under signs and permutations. Signs remove
   off-diagonal complementary blocks; swaps equate the diagonal blocks;
   invariance of the complementary trace identifies their normalization.
   The real-time bound applies directly to these complementary unitaries.
3. The physical density expectation and covariance perturbation estimate
   are proved in the [main module](../CorrelationLightCone.lean). Apply them
   to the two localized approximants and use their initial clustering bound.
   [Balance.lean](Balance.lean) already proves the scalar radius optimization,
   including the trivial bound inside the cone. The neighborhood geometry
   and connection of these estimates to the target remain to be verified.

## Related implementations

[QICLean GraphPropagation.lean](https://github.com/LionSR/QICLean/blob/9589affe9143f826d118469c772c744adbbfd29e/QICLean/ManyBody/Dynamics/GraphPropagation.lean)
contains time-independent finite-graph propagation.
[QICLean Twirl.lean](https://github.com/LionSR/QICLean/blob/9589affe9143f826d118469c772c744adbbfd29e/QICLean/ManyBody/Sites/Twirl.lean)
proves a local-expectation estimate from on-site commutators.
Here the target is propagation of the connected correlation of an actual
density matrix under a time-dependent interaction, with a volume-independent
velocity. The repository's physical spin and partial-trace interfaces are
used directly.
