# Archimedean Weil Groups, Representation Classification, and Local Factors

This directory provides a pure-Mathlib formalization of the archimedean Weil groups
`W_ℂ` and `W_ℝ`, the complete classification of their continuous finite-dimensional
complex representations (and semisimple archimedean Langlands parameters for `GL_d`),
the Tate–Langlands local `L`-, `ε`-, and `γ`-factors, and Tate's archimedean local
zeta integrals and functional equation.

## Conventions

- Normalized absolute values: `|x|_ℝ = |x|` on `ℝ` and `|z|_ℂ = |z|² = z z̄` on `ℂ`.
- Standard unitary additive characters: `ψ_ℝ(x) = e^{2πix}` and
  `ψ_ℂ(z) = ψ_ℝ(Tr_{ℂ/ℝ}(z)) = e^{4πi Re(z)}`, with scalings `ψ_{F, a}(x) = ψ_F(a x)`.
- Self-dual additive Haar measures:
  `dμ_{ψ_{ℝ, a}}(x) = |a|^{1/2} dx` and `dμ_{ψ_{ℂ, a}}(z) = 2 ‖a‖ dx dy`.
- Multiplicative Haar measures:
  `d×x = dx / |x|` on `ℝˣ` and `d×z = 2 dx dy / |z|²` on `ℂˣ`, so
  `Z(s, f_δ, η_{δ, t}) = Γ_ℝ(s + t + δ)` and
  `Z(s, f_n, χ_{n, t}) = π Γ_ℂ(s + t + |n|/2)` (so the constant `π` cancels in the local functional equation).
- Branch-cut-free quasicharacters:
  `χ_{n, t}(z) = (z / ‖z‖)^n exp(2 t log ‖z‖)` on `ℂˣ` and
  `η_{δ, t}(x) = (sgn x)^δ exp(t log |x|)` on `ℝˣ`.

## Modules

- [Characters.lean](Characters.lean): Classification of continuous homomorphisms
  `ℝ → ℂˣ`, quasicharacters `η_{δ, t}` of `ℝˣ` and `χ_{n, t}` of `ℂˣ` (including
  the Hodge-type parameter bijection), unitarity criteria, and classification of
  nontrivial continuous unitary additive characters `ψ_{F, a}`.
- [WeilGroup.lean](WeilGroup.lean): Realization of `W_ℂ = ℂˣ` and
  `W_ℝ = ℂˣ ⊔ j ℂˣ ⊂ ℍˣ` as a closed subgroup of `Quaternion ℝ` units, the
  non-splitting exact sequence `1 → W_ℂ → W_ℝ → {±1} → 1`, the continuous open
  surjective reciprocity map `rec_ℝ : W_ℝ →* ℝˣ`, the identity
  `ker rec_ℝ = [W_ℝ, W_ℝ] = S¹`, the topological abelianization isomorphism
  `W_ℝ^{ab} ≃ₜ* ℝˣ`, Weil norms, and universal character factorization.
- [Representations.lean](Representations.lean): Continuity, boundedness, and
  unitarizability for `Representation ℂ G V`; canonical representations `χ_{n, t}`,
  `η̃_{δ, t}`, and `I(n, t)` (with explicit `coind` and `ind` isomorphisms);
  classification of irreducible continuous finite-dimensional complex representations
  of `W_ℂ` and `W_ℝ`; restriction, induction, norm twists, contragredients, determinants,
  and tensor-product decompositions; diagonalizability criterion for semisimplicity;
  boundedness implies semisimplicity; multiset parameter bijection for `d`-dimensional
  semisimple representations; and a continuous non-semisimple 2-dimensional
  counterexample.
- [LocalFactors.lean](LocalFactors.lean): Langlands `λ`-constant
  `λ_{ℂ/ℝ}(ψ_{ℝ, a}) = (sgn a) i`; local `L`-, `ε`-, and `γ`-factors built directly
  on Mathlib's `Complex.Gammaℝ` and `Complex.Gammaℂ`; isomorphism invariance,
  multiplicativity, holomorphy/pole locations, norm-twist shift, additive-character
  scaling via `det`, duality/involution identities, induction and base-change
  compatibility, classical specializations (`1`, `sgn`, `I(k - 1, 0)`), and the
  uniqueness theorem from direct sums, degree-`0` inductivity, and 1-dimensional
  characters.
- [ZetaIntegrals.lean](ZetaIntegrals.lean): Self-dual Haar measures, scaled Fourier
  transforms, Gaussian-polynomial test functions `f_δ` and `f_n`, explicit Fourier
  transform and Mellin–Gamma evaluations, absolute convergence for Schwartz functions,
  additive Parseval identity, Tate's multiplication formula, and the general local
  functional equation (with meromorphic uniqueness of `γ`).

## References

- A. W. Knapp, *Local Langlands Correspondence: The Archimedean Case*,
  Proc. Sympos. Pure Math. 55, Part 2 (1994), 393–410.
- J. Tate, *Number Theoretic Background*,
  Proc. Sympos. Pure Math. 33, Part 2 (1979), 3–26.
- J. Tate, *Fourier analysis in number fields, and Hecke's zeta-functions* (1950),
  in *Algebraic Number Theory*, Academic Press, 1967, Ch. XV, §2.5.
- P. Deligne, *Valeurs de fonctions L et périodes d'intégrales*,
  Proc. Sympos. Pure Math. 33, Part 2 (1979), §5.3.

## Attribution

This is an independent MIT-licensed formalization following the cited
literature above. The topic selection and scope were inspired by the
archimedean Weil group and local factor development in
[`constantterm/gln`](https://github.com/constantterm/gln) (commit `9924a353`).
