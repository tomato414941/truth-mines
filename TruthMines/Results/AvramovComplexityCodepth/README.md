# Avramov's complexity–codepth problem

## Statement and scope

Let R be a commutative Noetherian local ring, M a finite R-module, and
β_i = dim_k Tor_i^R(k,M) the ordinary Betti numbers. If β has finite
complexity (finite projective dimension, or β_i = O(i^{d-1}) for some
positive integer d), the desired bound is

    cx_R(M) ≤ edim(R) − depth(R).

The target is `Claim.complexity_le_codepth` in `Statement.lean`, with
the embedding dimension defined by the native cotangent space and
the depth defined by Mathlib's Ext-based local depth. In the
zero-codepth case the statement requires eventual vanishing of all
Betti numbers, not merely a bounded sequence. No hypothesis of
completeness, Cohen–Macaulayness, a complete intersection, a residue
characteristic, or a special finite free resolution is imposed.

## Proof organization

The argument uses only real minimal free resolutions, the actual
maximal-ideal Koszul complex, and the positive mean construction
already proved in LocalBettiGrowth.

* Choose a minimal tuple of maximal-ideal generators of cardinality
  e = edim R. Wedge homotopies and the short exact sequence for a
  regular scalar show that Koszul homology vanishes above
  c = e − depth R. This proves the needed grade bound using native
  depth, rather than treating codepth as an input homological amplitude.
* Filter an actual tensor-totalization homology class by the largest
  first-factor cochain degree in a representative. A map in the
  second factor with maximal-ideal image kills the top homology layer:
  the leading cycle, tensored with that map, lifts to a first-factor
  boundary using flatness; subtract the actual total boundary.
  Thus c+1 such maps kill the entire Koszul-tensor homology. There is
  no truncated DG-algebra or extra multiplicative assumption.
* Split a minimal resolution termwise at each of c+1 arbitrary
  cut positions n_j. The brutal tail is the genuine shifted syzygy
  resolution, including the cochain sign. The actual split connecting
  morphisms in their iterated tensor product have maximal-ideal image.
  Their composite therefore vanishes after taking Koszul-tensor
  homology. In total homological degree sum n_j, the all-tail source
  has length at least the product of the Betti ranks β_{n_j}.
  Exactness and length of kernels bound this product by the sum of
  the successive losses. Each loss is bounded by both the source
  length and the middle-complex length, so their minimum is used.
* Suppose β is polynomially bounded but not O(i^{c-1}), with c>0.
  The normalized positive mean of LocalBettiGrowth kills every
  controlled O(i^{c-1}) profile and takes β to 1. Apply that same
  mean in reverse order to the cut positions. The last variable's
  loss is controlled via the shifted syzygy source; its middle
  bound is a fixed finite tensor of preceding heads with the
  original resolution. At the s-th averaging stage its growth
  is at most O(i^{max(0,s-1)}): the initial resolution has bounded
  Koszul homology support, the first average is bounded, and each
  subsequent average raises the degree by at most one using the
  existing finite-free tensor bound. For s≤c this is O(i^{c-1}),
  hence the last loss vanishes. The other losses pass to the next
  mean theory by positivity and linearity. Removing all c+1
  variables gives 1≤0. The c=0 case instead uses one cut and the
  finite homological support directly.

## Prior work and distinction

* L. L. Avramov, *Infinite Free Resolutions*, in Six Lectures on
  Commutative Algebra, Progress in Mathematics 166 (1998),
  pp. 1–118, Problem 4.3.4 (printed p. 41). This is the stated
  finite-complexity codepth problem, not Problem 4.3.7 or 4.3.8.
* J. Lyle, arXiv:2612.28548v1, introduction and Theorem B:
  the introduction specifically announces a future resolution of
  4.3.4, 4.3.7 and 4.3.8. Theorem B as published there proves
  convergence of the nth roots of Betti numbers to curvature and
  a positive constant lower bound after dividing by the curvature
  power. Its stationary-average method is related, but its statement
  does not give the codepth upper bound. Checked v1 (only version
  listed as of 27 December 2026).
* LocalBettiGrowth (repository PR #1797) proves a uniform polynomial
  multiplicity bound using explicit Koszul and residue data. Its
  exponent is not identified with the codepth. The present argument
  reuses its native Betti numbers, exact finite resolutions, length
  theory, and mean. The additional ghost-length inequality is what
  gives the exact codepth bound.
* Altmann and Sather-Wagstaff, arXiv:2012.03361, give complexity bounds
  under strong Tor-independence conditions. Those conditions are not
  hypotheses here.

Relevant external announcements and the repository's existing
formalization must be distinguished from a first-publication claim.
The check concerns the exact unrestricted inequality above, not
merely a polynomial upper bound for one class of rings or modules.
