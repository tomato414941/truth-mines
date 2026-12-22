# Lorentzian geometry

[Basic.lean](Basic.lean) defines smooth nondegenerate metrics, including index-one Lorentzian metrics, on Mathlib's tangent bundle. It is also the starting point for the existing Bel–Robinson files.

## Intrinsic connections and chart components

* [LeviCivitaChart.lean](LeviCivitaChart.lean) defines compatibility via the derivative of the metric pairing. It proves the Koszul identity and uniqueness of a compatible torsion-free Mathlib connection on differentiable fields. The local pairing test also compares two candidate values without requiring globally defined connections.
* [ChartFrame.lean](ChartFrame.lean) pulls the coordinate fields back through any member of the maximal smooth atlas, proves they commute, and identifies the geometric derivative with the coordinate derivative on its source.
* [ChartIndex.lean](ChartIndex.lean) uses nondegeneracy, not positivity, to prove that the metric matrix in a finite tangent basis is invertible and raises covector components.
* The [black-hole chart interface](../../../BlackHoleUniqueness/ManifoldConnection.lean) pairs this intrinsic geometry with the application's existing `christoffel4`. It proves that the coefficients of any compatible torsion-free connection agree on every chart of the maximal smooth atlas, and the intrinsic metric has smooth coefficients there. The full named target is equivalent to the still-unproved existence of a smooth compatible torsion-free connection on every such manifold.
