# The single-link SU(2) Wilson heat bath and exact differential identities

This is the compact-group Creutz heat-bath construction (Gattringer and Lang,
*Quantum Chromodynamics on the Lattice*, Springer LNP 788 (2010),
[§4.3.1, heat bath algorithm](https://doi.org/10.1007/978-3-642-01850-3_4),
see also [Creutz, Phys. Rev. D 21, 2308 (1980)](https://doi.org/10.1103/PhysRevD.21.2308)).
All expectations here are over the existing normalized `sunHaar`,
`configHaar`, and `wilsonMeasure`, with the actual Wilson plaquette action.
The existing `WilsonBlockHeatBath` is used directly; its kernel, measure,
and finite-mixing results are unchanged.

* [Staples](Staples.lean): a finite sum of SU(2) staple matrices is a
  nonnegative real multiple of another SU(2) matrix, including the zero
  sum. The single-link substitution formula uses the canonical boundary
  occurrences, and the staple norm is at most six. The existing
  `SU2WilsonBessel.halfTrace`, `su2_entries_conj`, and
  `WilsonGradient.incidentSlots_card_le_six` are reused.
* [HaarIBP](HaarIBP.lean): radial Schwinger–Dyson identity
  `su2_haar_dysonSchwinger_master` on the actual group and for arbitrary
  C¹ profiles at every real concentration. With
  u = Re Tr(g V⁻¹)/2, its integrand is
  ((Φ′(u) + K Φ(u))(1 − u²) − 3u Φ(u)) exp(Ku).
  This is compact Haar integration by parts in the three SU(2) directions,
  not a replacement for the existing general Wilson word equations.
* [Lattice](Lattice.lean): `su2_singleton_blockHeatBath_eq_vmf` is the
  exact normalized Creutz conditional law for every continuous test
  observable on one link, on every periodic four-dimensional torus whose
  periods are at least two. It includes vanishing staples, negative
  couplings, and every real continuous test function.
  `su2_singleton_blockHeatBathMeasure_eq_vmf` identifies the actual link
  marginal of the probability kernel as a measure equality. The total normalized
  plaquette trace U and the square of the staple color-force D satisfy
  `su2_wilsonMeasure_dysonSchwinger_global`: 12 Eβ U = β Eβ D.
  The staple square is the exact four-fold sum of squared derivatives along
  the three Pauli directions (`linkForceSq_eq_action_deriv_sq`).
  The identity `su2_wilsonMeasure_dysonSchwinger_variance` gives
  12 Varβ(U) = Eβ D + β Covβ(U,D).
* [Differential](Differential.lean): differentiates the normalized compact
  Gibbs integral at arbitrary real coupling for every continuous real
  observable, and derives the force covariance identity
  `su2_wilsonMeasure_hasDerivAt_utot_div_beta` at β ≠ 0. No volume limit
  is taken.

The finite-volume identities are exact, with β in the convention
Sβ = β ∑ₚ(1 − Re Tr Uₚ/2). They assert neither uniform exponential
clustering nor a continuum mass gap. The independent two-phase scalar
models from the research snapshot are not embedded in this Core package.
