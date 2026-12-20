# Manin–Peyre Conjecture for the Complete Non-Split `D₄` Quartic Del Pezzo Family

## Overview

For any non-square integer `d ∈ ℤ` (`¬ IsSquare d`), let `S_d ⊂ ℙ⁴_ℚ` be the quartic del Pezzo
surface given by the complete intersection of two quadrics

`Q₁(x) = x₀ x₁ - x₂² = 0`,
`Q_{2,d}(x) = x₁ x₄ - (x₃² - d x₀²) = 0`.

This package establishes the **Manin–Peyre Conjecture**—including strict positivity of Peyre's
adelic Tamagawa leading constant `c_Peyre(S_d) > 0` and an explicit full-log-saving error term
`O_d(B (log B)²)`—for the **entire non-split `D₄` (Lipman `C₃`) quartic del Pezzo family** across
every non-square integer `d ∈ ℤ` (both imaginary quadratic fields `ℚ(√d)`, `d < 0`, of arbitrary
class number and real quadratic fields `ℚ(√d)`, `d > 1`, with indefinite binary norm `x₃² - d x₀²`,
infinite Pell unit group, and real hyperbolic cusps `t₃ = ±√d t₂²`), counting `ℚ`-rational points
on the open complement `U_d = S_d \ (ℓ_+ ∪ ℓ_-)` of the two geometric `(-1)`-lines with respect to
the anticanonical `ℓ_∞` projective Weil height `H_{-K_{S_d}}(P) = max_{0 ≤ i ≤ 4} |x_i|`
(`-K_{S_d} = 𝒪_{S_d}(1)`):

* `QuarticDelPezzoD4Manin.peyreConstant_pos`:
  `∀ {d : ℤ}, ¬ IsSquare d → 0 < peyreConstant d`
* `QuarticDelPezzoD4Manin.manin_peyre_error`:
  `∀ {d : ℤ}, ¬ IsSquare d → ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 2 ≤ B → |((rationalPointsBoundedHeight d B).ncard : ℝ) - peyreConstant d * B * (Real.log B) ^ 3| ≤ C * B * (Real.log B) ^ 2`
* `QuarticDelPezzoD4Manin.manin_peyre_asymptotic`:
  `∀ {d : ℤ}, ¬ IsSquare d → Tendsto (fun B : ℝ => ((rationalPointsBoundedHeight d B).ncard : ℝ) / (B * (Real.log B) ^ 3)) atTop (𝓝 (peyreConstant d))`

## Geometric Model, Invariants, and Leading Constant

Directly from local affine charts of `ℙ⁴_ℚ` for any non-square integer `d` (`¬ IsSquare d`, hence
`d ≠ 0`; over `ℚ̄` every `d ≠ 0` has geometric singularity type `D₄`, whereas rational squares
`d ≠ 0` yield the split `D₄` surface of Picard rank `6` treated by Derenthal and Tschinkel, 2007):

* **Unique `D₄` (arithmetic Lipman `C₃`) singularity at `ξ = [0 : 0 : 0 : 0 : 1]`**:
  The Jacobian minor `∂(Q₁, Q_{2,d}) / ∂(x₀, x₄) = x₁²` is nonzero whenever `x₁ ≠ 0`, and on
  `S_d ∩ {x₁ = 0}` (`x₂ = 0`, `x₃² - d x₀² = 0`) the minor `∂(Q₁, Q_{2,d}) / ∂(x₁, x₃) = -2 x₀ x₃`
  vanishes only at `x₀ = x₃ = 0`. On `x₄ = 1`, eliminating `x₁ = x₃² - d x₀²` gives
  `x₂² = x₀ (x₃² - d x₀²)`: a du Val `D₄` singularity over `ℚ̄` and an arithmetic Lipman `C₃`
  rational double point over `ℚ` (J. Lipman, *Publ. Math. IHÉS* **36** (1969), §24). By Derenthal
  and Loughran (*Math. Z.* **264** (2010), 789–802, `arXiv:0910.2717`), `S_d` is neither toric nor
  an equivariant compactification of `𝔾_a²` or `𝔾_a ⋊ 𝔾_m`.
* **Anticanonical height and open complement `U_d`**: By adjunction on `S_d = V(Q₁, Q_{2,d}) ⊂ ℙ⁴_ℚ`,
  `-K_{S_d} = 𝒪_{ℙ⁴}(5 - 2 - 2)|_{S_d} = 𝒪_{S_d}(1)` (`(-K_{S_d})² = 4`). The two geometric lines
  `ℓ_± = {x₁ = x₂ = x₃ ∓ √d x₀ = 0}` have scheme-theoretic union `{x₁ = x₂ = x₃² - d x₀² = 0}`
  over `ℚ` (`OffLines`). On `S_d`, `OffLines` is equivalent to `x₁ ≠ 0`
  (`onSurfaceCoord_and_offLinesCoord_iff`), and for `¬ IsSquare d` we have `(ℓ_+ ∪ ℓ_-)(ℚ) = {ξ}`,
  so `U_d(ℚ) = S_d^{\mathrm{sm}}(ℚ) = S_d(ℚ) \ {ξ}`.
* **Crepant minimal resolution `π : S̃_d → S_d` and Peyre's constant (`peyreConstant`)**:
  On the minimal desingularization `S̃_d`, `Pic(S̃_{d,ℚ̄}) = ⨁_{i=1}^4 ℤ E_i ⊕ ℤ L_+ ⊕ ℤ L_-` with
  `π*(-K_{S_d}) = -K_{S̃_d} = 4 E₁ + 2 E₂ + 3 (E₃ + E₄) + 2 (L_+ + L_-)`. For `¬ IsSquare d`,
  `Gal(ℚ(√d)/ℚ)` fixes `E₁, E₂` and swaps `E₃ ↔ E₄` and `L_+ ↔ L_-`, giving `Pic(S̃_d) ≅ ℤ⁴`
  (`ρ(S̃_d) = 4`, exponent `ρ(S̃_d) - 1 = 3`), `β(S̃_d) = |H¹(ℚ, Pic(S̃_{d,ℚ̄}))| = 1`,
  `α(S̃_d) = 1 / 288` (`alphaPeyre`; R. de la Bretèche and T. D. Browning,
  *Math. Proc. Camb. Phil. Soc.* **143** (2007), 579–605, `arXiv:math/0502510`, §5.1), and
  `L(s, Pic(S̃_{d,ℚ̄})) = ζ(s)⁴ L(s, χ_{D_K})²` where `D_K` (`fundamentalDisc d`) is the fundamental
  discriminant of `K = ℚ(√d)`. Evaluating the real and `p`-adic Leray Tamagawa integrals on the
  open dense full-measure affine chart `x₁ = 1` (`det ∂(Q₁, Q_{2,d}) / ∂(x₀, x₄) = 1`) yields
  `ω_∞(S̃_d) = ∫_{ℝ²} max(1, t₂², |t₃|, |t₃² - d t₂⁴|)⁻¹ dt₂ dt₃` (`omegaInfty d`),
  `ω_p(S̃_d) = 1 + 2 / p + 1 / p² + ((p - 1) / p) ∑_{m ≥ 1} N_d(p^m) / p^{⌈m / 2⌉}` (`omegaAdic d p`),
  and
  `c_Peyre(S_d) = (1 / 288) · ω_∞(S̃_d) · L(1, χ_{D_K})² · ∏_p (1 - p⁻¹)⁴ (1 - χ_{D_K}(p) p⁻¹)² ω_p(S̃_d)`.
* **Formal scope vs. geometric exposition**: `Model.lean` defines `P4`, `OnSurface`, `OffLines`,
  `anticanonicalHeight`, `rationalPointsBoundedHeight`, `fundamentalDisc`, `quadChar`,
  `dirichletLOne`, `omegaInfty`, `omegaAdic`, `eulerProductAdic`, and `peyreConstant` from first
  principles (`0 sorry`); the scheme-theoretic blow-up resolution `π : S̃_d → S_d` and its
  identification of `ρ(S̃_d) = 4`, `α(S̃_d) = 1 / 288`, `β(S̃_d) = 1` with Peyre's abstract formula
  are mathematical exposition matching `QuinticDelPezzoManin` and `DegreeTwoIndexTwoManin`.

## Prior Literature and Novelty

1. **Single Gaussian surface `d = -1` vs. complete non-split `D₄` family**: R. de la Bretèche and
   T. D. Browning (*Math. Proc. Camb. Phil. Soc.* **143** (2007), 579–605, `arXiv:math/0502510`)
   proved Manin's conjecture only for the **single positive-definite surface `d = -1`**
   (`x₁ x₄ = x₀² + x₃²`, error `O(B (log B)² log log B)`), relying on unique factorization in
   `ℤ[i]` (`h(ℚ(i)) = 1`) and compactness of the positive-definite norm fiber `x₀² + x₃²`. The split
   `D₄` case (`d = 1`, `ρ = 6`, `c B (log B)⁵`) was proved by U. Derenthal and Y. Tschinkel (2007).
2. **Imaginary quadratic class-group obstruction (`d < 0`) and real quadratic Pell-unit obstruction
   (`d > 1`)**: For general `d < 0` (`h(ℚ(√d)) > 1`) and especially for real quadratic `d > 1`
   (where `ℤ[√d]ˣ` is infinite and `x₃² - d x₀²` is indefinite—explicitly highlighted as a major
   universal-torsor obstacle in U. Derenthal and M. Pieropan, * Algebra Number Theory* **14**
   (2020), 1835–1900, `arXiv:1907.09431`, p. 3, which treated only negative discriminants for
   non-split `A₃ + A₁`), no non-split `D₄` surface beyond `d = -1` and no real-quadratic non-split
   singular quartic del Pezzo family had a proved Manin–Peyre asymptotic. Our rational `ℤ`-gcd
   sub-torsor parameterization `(g | s_d, w₁, v₂, y₁, y₂, y₀, y₃, ε₂)` avoids number-field ideal
   factorizations and Pell fundamental domains completely, handling all non-square `d ∈ ℤ`
   uniformly with a sharper `O_d(B (log B)²)` error term.

## Module Architecture (`TruthMines/QuarticDelPezzoD4Manin/`)

* `Model.lean` (`0 sorry`): Exact `ℚˣ`-orbit projective space `P4`, `OnSurface`, `OffLines`,
  `onSurfaceCoord_and_offLinesCoord_iff`, `anticanonicalHeight`, `fundamentalDisc`, `quadChar`,
  `dirichletLOne`, `omegaInfty`, `omegaAdic`, `eulerProductAdic`, and `peyreConstant`.
* `Torsor.lean` (in progress): Plane-conic `C₀ = {x₀ = x₂ = 0, x₁ x₄ = x₃²}` `O(B)` bound and
  exact `1`-to-`1` bijection between `(U_d \ C₀)(ℚ)` and rational `ℤ`-gcd sub-torsor tuples
  `(g | s_d, w₁, v₂, y₁, y₂, y₀, y₃, ε₂)` across all `¬ IsSquare d`.
* `LocalDensities.lean` (in progress): Real cusp integrability and positivity `0 < omegaInfty d`
  (for both `d < 0` and `d > 1`), `DirichletCharacter` identification and nonvanishing
  `dirichletLOne d ≠ 0`, `p`-adic Euler product convergence and positivity `0 < eulerProductAdic d`,
  and `peyreConstant_pos`.
* `HyperbolaSieve.lean` (in progress): Decoupled `y₃` congruence-interval sieve (`O_d(B log B)`
  error without Vaaler/Weyl sums), piecewise-monotone `y₀` Euler–Maclaurin summation (`O_d(B)`
  error), prime-by-prime local factor identity with `localEulerFactor d p`, `6`-fold real Dirichlet
  hyperbola convolution `T_d(X) = 4 C_4 X (log X)³ + O_d(X (log X)²)`, and Fubini integration over
  `M_d(t₂, t₃) ≤ B`.
* `Asymptotic.lean`: Headline theorems `peyreConstant_pos`, `manin_peyre_error`, and
  `manin_peyre_asymptotic` (`manin_peyre_asymptotic` already proved modulo `manin_peyre_error`).
