# Compact fixed vectors of smooth representations

[Exactness.lean](Exactness.lean) formalizes Casselman's compact
fixed-vector exactness theorem for smooth complex representations
([*Smooth representations*, Corollary 1.2](https://personal.math.ubc.ca/~cass/courses/seminar-06b/Smooth.pdf#page=2)).
The representation restricts to a compact subgroup and takes invariants
using Mathlib's existing functor. Its action on an equivariant short
exact sequence is still injective on the left, exact in the middle, and
surjective on the right.

The lifting proof averages over the finite orbit of the chosen preimage.
Finiteness follows from smoothness and compactness; it does not require
an admissible representation or a finite-dimensional representation
space. For the local general linear group, this result applies to the
usual compact integer subgroup and uses the shared smoothness predicate
in [Spherical.lean](../Spherical.lean).
