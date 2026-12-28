# Canonical positive classes and the exterior Hermitian pairing

Native complex-torus de Rham cohomology, using the existing smooth cup
product and complex Hodge covectors.

* [Definitions](Definitions.lean) gives real pure Hodge classes,
  decomposable strongly positive classes, the strong cone (nonnegative
  finite sums) and the semipositive cone (nonnegative Hermitian form
  on all finite linear combinations of decomposable exterior vectors).
  On powers of polarized tori it defines the factor and cross-polarization
  divisor classes and the canonical divisor-generated cycle spaces.
* [Pairing](Pairing.lean) gives the actual iterated holomorphic/
  antiholomorphic insertion pairing. The theorem
  `iterPairContraction_decomposableStrongClass` computes it on any
  decomposable strongly positive class as
  `conj(det(ℓᵢ(xⱼ))) * det(ℓᵢ(yⱼ))` for arbitrary tuples,
  in every nonnegative degree. The proof uses the shared exterior
  product and the genuine invariant representatives of smooth de Rham
  classes, not a proxy matrix.

See Debarre–Ein–Lazarsfeld–Voisin [arXiv:1003.3183](https://arxiv.org/abs/1003.3183)
§1.2, §4 and Rempel [arXiv:1109.2483v2](https://arxiv.org/abs/1109.2483)
§1–§3. The existing Rempel Result consumes these foundations directly;
the specific separation witnesses and Hermite-block extremal-ray
dichotomy remain in that Result. No identification with the
pseudoeffective geometric cycle cone is asserted by this subtree.
