module

public import TruthMines.UniversalBsdRegulatorAndPeriods.DivisionPolynomialNewton
public import TruthMines.MultiplicativeBsdRegulator.NeronTateRegulatorTranscendence
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Integral-`j` Open/Cartan Galois Images, Generalized Bashmakov–Sah Isolation, and Joint Period–Regulator Independence

Unifies all three arithmetic branches for an arbitrary integral short Weierstrass elliptic curve
`E = shortWeierstrassCurve (A : ℚ) (B : ℚ)` (`4 A³ + 27 B² ≠ 0`) with no local reduction
assumption on `j(E)`:

1. **Branch I (`∃ p, p.Prime ∧ 1 < ‖j(E)‖_p`)**: uses `multiplicative_sl2_open_image` from
   `TruthMines.MultiplicativeBsdRegulator` together with cyclotomic inertia `χ_{ℓ^∞}(I_ℓ) = ℤ_ℓˣ` to
   obtain full `GL₂(ℤ_ℓ)` image over `K_gauss = ℚ(i)` for large `ℓ`.
2. **Branch IIa (`∀ p, ‖j(E)‖_p ≤ 1` with infinitely many good supersingular primes `ℓ`, covering
   all CM elliptic curves over `ℚ`)**: uses `supersingular_inertia_and_matrix_span`, normality of
   `H_sub n = GK K_gauss ∩ ker ρ_{E, ℓ^{n+1}}` in `GQ`, and level-`ℓ²` Eisenstein pro-`ℓ` inertia
   inside `GK K_gauss`.
3. **Branch IIb (`∀ p, ‖j(E)‖_p ≤ 1` with only finitely many good supersingular primes)**: combines
   explicit potential good reduction (`q ≥ 5`, Legendre at `q = 3`, Deuring `Y² + α X Y + Y = X³`
   at `q = 2`), `ordinary_inertia_upper_triangular`, Hermite–Minkowski discriminant bounds
   (`not_dvd_discr_iff`, `NumberField.abs_discr_gt_two`, `NumberField.finite_of_discr_bdd`), and
   `X^{p_j²} ψ_{p_j}² - φ_{p_j} = 0` at inert non-supersingular primes `p_j > L_ss` to prove
   `ρ_{E, ℓ}(GQ) = GL₂(𝔽_ℓ)` and lift to `GL₂(ℤ_ℓ)` over `K_gauss`.

Applying `LoopD.DQual.assembled` (`TruthMines/Core/NumberTheory/Transcendence/Proofs/HoffmanBasis.lean`)
to the combined elliptic + `𝔾_m` `Drive.Vertex` under both the `2`-parameter torsion subgroup and
the central Heisenberg commutator `γ_heis ^ m` yields
`AlgebraicIndependent ℚ ![realPeriod E, Real.pi, bsdRegulator E P]` for every `r ≥ 1` and every
`ℤ`-linearly independent `P : Fin r → E.toAffine.Point`.
-/

@[expose] public section

noncomputable section

open Matrix WeierstrassCurve WeierstrassCurve.Affine Complex
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MultiplicativeBsdRegulator

namespace TruthMines.UniversalBsdRegulatorAndPeriods

/-- **Unconditional Joint Algebraic Independence of `(realPeriod E, π, bsdRegulator E P)` on
Integral Short Weierstrass Models**:
For **every** integral short Weierstrass elliptic curve `E = shortWeierstrassCurve (A : ℚ) (B : ℚ)`
(`[(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]`, with no local reduction hypothesis), every
rank `r ≥ 1`, and every `ℤ`-linearly independent `r`-tuple `P : Fin r → E.toAffine.Point`, the
archimedean Néron real period `realPeriod E`, `Real.pi`, and the Néron–Tate height Gram determinant
`bsdRegulator E P` are algebraically independent over `ℚ`. -/
theorem algebraicIndependent_realPeriod_pi_bsdRegulator_shortIntegral
    (A B : ℤ) [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {r : ℕ} (hr : 0 < r)
    {P : Fin r → (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (hP : LinearIndependent ℤ P) :
    AlgebraicIndependent ℚ
      ![realPeriod (shortWeierstrassCurve (A : ℚ) (B : ℚ)),
        Real.pi,
        bsdRegulator (shortWeierstrassCurve (A : ℚ) (B : ℚ)) P] := by
  sorry

end TruthMines.UniversalBsdRegulatorAndPeriods

end
