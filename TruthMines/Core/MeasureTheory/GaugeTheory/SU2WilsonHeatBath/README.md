# Wilson single-link conditional heat bath and exact differential identities

The headline construction is the classical Creutz heat-bath conditional law:
Gattringer–Lang, *Quantum Chromodynamics on the Lattice*, LNP 788 (2010),
[§4.3.1](https://doi.org/10.1007/978-3-642-01850-3_4);
[Bazavov–Berg, hep-lat/0503006, Eqs. (3)–(7)](https://arxiv.org/abs/hep-lat/0503006).
The exact density and its sampling coordinate are proved on the existing
probability Haar and original Wilson configuration measure. The adopted
`WilsonBlockHeatBath` kernel, measure and finite-mixing results are unchanged.

* [Staples](Staples.lean): quaternion closure of a finite sum of SU(2) staple
  matrices, including zero sums; single-link substitution for the actual
  plaquette holonomy in every rank on periodic tori whose periods are at
  least two. Uses the canonical `WilsonPolymer.sourceFaces`, its existing
  cardinality bound, `SU2WilsonBessel.halfTrace`, `su2_entries_conj`,
  and the canonical Pauli matrices. The concrete two-complex-coordinate
  quaternion helpers are private, not a new public SU(2) representation.
* [SingleLink](SingleLink.lean): `singleton_blockHeatBathMeasure_eq_staple`
  is the exact normalized matrix-staple probability law at every rank.
  `wilsonMeasure_condExp_singleton_staple` identifies the real conditional
  probability of every measurable link event under the genuine Gibbs law
  given the exterior. The matrix staple depends only on the exterior
  (`linkStapleMatrix_update_eq_self`). In SU(2),
  `su2_singleton_blockHeatBathMeasure_eq_vmf` supplies the actual polar
  relation A = κ V⁻¹, 0 ≤ κ ≤ 6, independently of β, with the equality for
  all couplings and the exact density exp(βκ ReTr(g V⁻¹)/2).
  `su2_staple_polar_det` identifies κ = √Re det A, as in Eq. (5).
* [RadialLaw](RadialLaw.lean): the true axial-coordinate probability law
  `su2_vmf_axial_measure` on [−1,1] has density proportional to
  √(1−u²) exp(Ku) with respect to Lebesgue measure, as in Eq. (7).
  `stapleNormalizer_su2_besselDifference` compares the actual normalizer
  with the established character expansion; it equals 2 I₁(K)/K at every
  nonzero K and 1 at zero. No new Bessel function is defined.
* [HaarIBP](HaarIBP.lean): the classical Haar integration-by-parts identity
  for an arbitrary C¹ axial test `su2_haar_dysonSchwinger_master`.
  With u = Re Tr(g V⁻¹)/2, its integrand is
  ((Φ′(u) + K Φ(u))(1 − u²) − 3u Φ(u)) exp(Ku).
  Rather than repeat the class-density proof, the three canonical Pauli
  directions give a direct group calculation of the exact derivative
  employed in the force formula below.
* [Lattice](Lattice.lean): the exact affine Schwinger–Dyson test of the
  conditional law, the first- and second-order identities for the actual
  finite-volume Wilson action, in the convention
  Sβ = β Σₚ (1 − Re Tr Uₚ/2). These are the SU(2) action-derivative
  specializations of the classical lattice master integration-by-parts
  equation (Vercauteren, *Schwinger–Dyson equations for manifestly gauge
  invariant correlators*, [§2.1, (2.4)–(2.6)](https://pos.sissa.it/136/049/pdf),
  and Shen–Smith–Zhu, [Theorem 1.1](https://doi.org/10.1214/24-EJP1090),
  already used for general Wilson word equations). The specialization is
  explicitly normalized: U is the sum of half-traces, D is four times
  the summed squared action derivatives along the three Pauli directions
  (`linkForceSq_eq_action_deriv_sq`). The two identities are
  12 Eβ U = β Eβ D and 12 Varβ(U) = Eβ D + β Covβ(U,D).
* [Differential](Differential.lean): ordinary finite-volume
  exponential-family differentiation for the actual normalized Gibbs
  expectation of any continuous real observable at every rank, and
  its use in the preceding Schwinger–Dyson law. At β ≠ 0,
  12 d/dβ(Eβ U/β) = Covβ(U,D) = d/dβ Eβ D. There is no assertion of
  the sign of this covariance or local monotonicity from a pointwise
  derivative test.

The finite-volume identities assert neither volume-uniform clustering nor
a continuum mass gap. The separate scalar crossing models and ancillary
conditional action bounds from the research snapshot are not promoted as
standalone Core results in this package.
