# Small-field Wilson normal form for general SU(N)

This draft develops a single interface for the small-field Wilson
action on the existing periodic four-torus. It does not introduce
another lattice, colour space, unitary group, Haar measure, or Wilson
action. The development is under [Track 5, item 3](../../../FOUNDATIONS.md).

## Main statement and current scope

[WilsonNormalForm.lean](WilsonNormalForm.lean) states the compound goal
`WilsonSmallFieldNormalForm`: for each actual oriented plaquette, the
principal logarithm of its holonomy in exponential link coordinates
has an explicit quadratic Baker–Campbell–Hausdorff expansion and a
dimension-free cubic error. The same statement bounds the difference
between the full Wilson action and the quadratic lattice curvature
action, in the normalization used by `Lattice4DWilson.wilsonAction`.
The compound statement is a proposition, not a claimed theorem in this
early draft.

[SUNExponential.lean](../SUNExponential.lean) shares the existing
determinant-one exponential with the original weak-coupling caller.
[UnitaryLog.lean](UnitaryLog.lean) uses Mathlib's canonical principal
functional calculus and scalar complex logarithm bound.
[OrderedExponentials.lean](OrderedExponentials.lean) controls the
ordered quadratic product. [FourFactorBCH.lean](FourFactorBCH.lean)
combines these ingredients on the half unit ball: if (s) is the sum
of the four generator norms, the BCH log remainder is at most (3s^3).

## Remaining proof

The actual `plaquetteHolonomy` is a left-ordered product of the four
native group exponentials, with negative time for the two inverse
links. Around the identity the first term is the oriented lattice
coboundary, and the second Lie term is the half sum of ordered
commutators. A sum of commutators has zero trace, so the quadratic real
trace of the exponential product is one half of the trace of the square
of the linear curvature. Operator-norm error bounds control the
normalized trace uniformly in the group rank.

A principal logarithm of an arbitrary special-unitary matrix in a
rank-independent operator-norm ball need not be traceless. For the
plaquette product, keep all four link fields on the straight
exponential path. The path never reaches the branch cut under the
smallness hypothesis. The trace of the logarithm is continuous and,
by the determinant relation, always an integer multiple of (2\pi i).
It is zero at the identity.

## Prior art and use

The classical weak-field use is in
[Bałaban, CMP 109 (1987)](https://doi.org/10.1007/BF01215223).
The first-order plaquette estimate, colour coordinates, Haar chart,
and Maxwell comparison in this repository are already present in
[#978](https://github.com/tomato414941/truth-mines/pull/978).
This draft preserves those definitions and callers. It adds a
quantitative second-order principal-log normal form, rather than
repeating the first-order estimate. The [local group geometry of the
external Lean Yang–Mills development](https://mgubi.org/yang-mills-informalization/outline/units/I-1.html)
already supplies a local analytic logarithm on its own gauge-group
model; the present interface uses the native Wilson model and
explicit operator-norm radius and error instead. No first
formalization or continuum/mass-gap claim is made.

For a later small-field integral, the quadratic form must be used on
a sector with its zero modes removed. The resulting determinant and
Gaussian normalization are not claimed by this draft.
