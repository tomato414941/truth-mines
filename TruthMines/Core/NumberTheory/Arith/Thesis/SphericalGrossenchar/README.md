# Normalized spherical Größencharakter theory

Existing Tate-theoretic infrastructure extracted from the adopted norm-form Campana–Manin
proof. The shared type is `TruthMines.Core.NumberTheory.Arith.SphericalGrossenchar F` on the
native `Idele F`, over an arbitrary number field. It is a continuous unitary character trivial
on principal ideles, spherical at all infinite places, with the degree-weighted archimedean
frequency sum zero. This is distinct from the finite-order `CFT.Hecke F` (whose values are algebraic).

| Module | API |
| --- | --- |
| [Basic](Basic.lean) | The character, local components, standard test tensor, centered meromorphic continuation and residue |
| [Local](Local.lean) | Local constancy, almost-everywhere unramifiedness, Euler factors, tests and unfolding |
| [Continuation](Continuation.lean) | Functional equation of the centered Tate integral, Euler product, nontrivial entireness, trivial-character identification and positive residue |
| [LeftBoundary](LeftBoundary.lean) | Polynomial gamma-ratio and finite-conductor bound at the left endpoint |
| [StripGrowth](StripGrowth.lean) | Qualitative strip growth |
| [Convexity](Convexity.lean) | Uniform vertical-strip convexity for nontrivial characters and pole-removed trivial-character convexity |

The four current result packages using the shared theory are NormFormCampanaManin,
AnisotropicToricMPoints, QuinticDelPezzoOneThreeManin, and VectorGroupMPoints.
The first package's weight-orbit transfer and pullback remain in its own result module.
This is a consolidation, not a claim of new analytic results or a new model for all Hecke characters.
