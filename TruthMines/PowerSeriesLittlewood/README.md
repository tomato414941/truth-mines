# Affirmative Resolution of Adamczewski–Bugeaud (2006) Power-Series Question 2 (`TruthMines.PowerSeriesLittlewood`)

Pure-kernel Lean 4 formalization unconditionally resolving **Question 2** of Boris Adamczewski and
Yann Bugeaud, *On the Littlewood conjecture in fields of power series*, Probab. Math. Statist. **26**
(2006), 265–276 (`arXiv:math/0511680`, p. 3), in the affirmative over every infinite base field `k`
of arbitrary characteristic (`0` or `p > 0`).

## External Problem and Prior Art

Let `k` be a field and `k((X⁻¹))` the field of formal Laurent series in `X⁻¹` equipped with the
degree valuation `|F| = 2^(deg F)` (in our normalization `laurentNorm F = 2^(-F.order)` on
`LaurentSeries k = HahnSeries ℤ k`, where `X ↦ X⁻¹` embeds `k[X]` via `polyToLaurent` with
`|P| = 2^(P.natDegree)`) and polynomial distance `‖F‖ = |fracPart F| = inf_{P ∈ k[X]} |F - P|`
(`distToPoly`). A series `Θ ∈ k((X⁻¹))` lies in the set `Bad` (`IsBadlyApproxSeries`) if
`inf_{q ∈ k[X] \ {0}} |q| · ‖q Θ‖ > 0` — equivalently, `Θ` is irrational over `k(X)` and its
polynomial continued-fraction partial quotients have bounded degree.

In Section 2 (p. 3) of *On the Littlewood conjecture in fields of power series* (`arXiv:math/0511680`),
Adamczewski and Bugeaud posed:

> **Question 2.** Given `Θ ∈ Bad` in `k((X⁻¹))`, does there exist `Φ ∈ Bad` such that `1, Θ, Φ` are
> linearly independent over `k[X]` and
> $$\liminf_{\deg q \to +\infty} |q|^2 \, \|q \Theta\| \, \|q \Phi\| < +\infty \, ?$$

When `k` is finite, de Mathan and Teulié (2004, *Monatsh. Math.* **143**, 229–245) showed that
*every* pair `(Θ, Φ) ∈ Bad²` satisfies `liminf |q|² ‖q Θ‖ ‖q Φ‖ < +∞` by pigeonhole collapse of
bounded-degree partial quotients. Over an **infinite** field `k`, however, de Mathan (*J. Number
Theory* **15** (1982), 145–158; *Acta Math. Hungar.* **96** (2002), 343–347) and Baker (*Bull.
London Math. Soc.* **1** (1969), 98–102, over `ℂ`) constructed counterexamples to the power-series
Littlewood conjecture itself (`inf_{q ≠ 0} |q| · ‖q Θ‖ · ‖q Φ‖ > 0`), and Adamczewski–Bugeaud
(2006, Theorem 3) proved that for every `Θ ∈ Bad` over an infinite field `k` there exist
uncountably many `Φ ∈ Bad` *violating* the power-series Littlewood conjecture with `Θ`, while
answering Question 2 affirmatively only when the partial-quotient sequence of `Θ` is **recurrent**
(Theorem 1, via prefix-reversal folding; in particular for quadratic `Θ` in characteristic `≠ 2`).
For arbitrary non-recurrent `Θ ∈ Bad(k((X⁻¹)))` over an infinite field `k` (and across
characteristic `2`), Question 2 remained open.

## Main Machine-Checked Theorem

Combining Blackburn–Friesen Padé determinant Zariski non-vanishing over infinite fields
(*J. Number Theory* **68** (1998), 99–111) with prefix-synchronized continuant extension, `X^h`-divisible
convergent alignment for `k[X]`-linear independence, and a characteristic-free four-conjugate
algebraic norm separation between `[0; X, X, …]` and `[0; X, X², X, X², …]`, we resolve Question 2
in the affirmative for **every** `Θ ∈ Bad(k((X⁻¹)))` over **every** infinite field `k`, producing
`2^(ℵ₀)` witnesses in pairwise distinct `PGL₂(k(X))` rational-homography orbits:

- **`TruthMines.PowerSeriesLittlewood.question2_powerSeries_continuum_nonhomographic`**
  (`Question2Resolution.lean`): For every `[Field k] [Infinite k]` and every `Θ : LaurentSeries k`
  with `IsBadlyApproxSeries Θ`, there exists `Φ : (ℕ → Bool) → LaurentSeries k` such that for all
  `η : ℕ → Bool`:
  1. `IsBadlyApproxSeries (Φ η)` (partial quotients bounded in degree by `2`, giving explicit
     Legendre constant `|q| · ‖q (Φ η)‖ ≥ 1 / 4` for all `q ≠ 0`);
  2. `ArePolyLinearlyIndependent Θ (Φ η)` (`1, Θ, Φ η` are linearly independent over `k[X]`);
  3. `QuadraticLittlewoodSeriesBounded Θ (Φ η)` (attained with explicit constant `1 / 4`), and
     consequently `SatisfiesLittlewoodSeries Θ (Φ η)` (`inf_{q ≠ 0} |q| · ‖q Θ‖ · ‖q (Φ η)‖ = 0`);
  4. `¬ ArePolyHomographic Θ (Φ η)` and `∀ η₁ ≠ η₂, ¬ ArePolyHomographic (Φ η₁) (Φ η₂)`, so the
     image in `Quotient (polyHomographySetoid k)` has cardinality `Cardinal.continuum`.
- **`TruthMines.PowerSeriesLittlewood.question2_powerSeries_affirmative`**
  (`Question2Resolution.lean`): Direct single-witness affirmative form of Adamczewski–Bugeaud (2006)
  Question 2 (`∃ Φ, IsBadlyApproxSeries Φ ∧ ArePolyLinearlyIndependent Θ Φ ∧ QuadraticLittlewoodSeriesBounded Θ Φ ∧ SatisfiesLittlewoodSeries Θ Φ ∧ ¬ ArePolyHomographic Θ Φ`).
- Non-vacuity of `IsBadlyApproxSeries` over every field `k` is certified on the proof spine by
  **`TruthMines.PowerSeriesLittlewood.xi0_isBadlyApprox`** (`HomographySeparation.lean`) for
  `xi0 k = [0; X, X, X, …]`.

## Module Architecture

- `Foundations.lean`: Embedding `polyToLaurent : Polynomial k →+* LaurentSeries k`, ultrametric norm
  `laurentNorm`, polynomial fractional part `distToPoly`, Diophantine predicates
  (`IsBadlyApproxSeries`, `ArePolyLinearlyIndependent`, `QuadraticLittlewoodSeriesBounded`,
  `SatisfiesLittlewoodSeries`, `ArePolyHomographic`, `polyHomographySetoid`), continuant matrices
  `polyWordMat`, formal continued-fraction evaluation `evalPolyCF` with uniform Legendre lower bound
  `isBadlyApproxSeries_evalPolyCF`, and Gauss polynomial continued-fraction convergents
  `badlyApprox_gauss_convergents`.
- `PrefixPolynomialZaremba.lean`: Hankel/Sylvester Padé regularity matrices `padeMat`, multivariate
  Zariski non-vanishing over `[Infinite k]` via explicit monomial specialization, and
  `prefix_constrained_linear_quotients` extending any positive-degree prefix word `U ≠ []` by
  purely degree-`1` partial quotients `V` so that `wordDen (U ++ V) = C c * f` whenever
  `4 * deg(wordDen U) + 2 ≤ deg f`.
- `HomographySeparation.lean`: Characteristic-independent `PGL₂(k(X))` non-homography
  `not_arePolyHomographic_xi0_xi1` between `xi0 = [0; X, X, …]` and `xi1 = [0; X, X², …]` (valid
  including `char k = 2` via strong induction on `deg(A D - B C)`), four-conjugate polynomial norm
  factorization `four_conjugate_norm_poly`, and `homography_separation_of_periodic_blocks`.
- `Question2Resolution.lean`: Stage-synchronized recursive Zaremba construction (`stageTower`,
  `rawWitness`) alternating Cantor-encoded periodic homography-separation blocks, even stages
  aligning `wordDen` with `C c₁ * gaussDen Θ m₁` (`|Q|² · ‖Q Θ‖ · ‖Q Φ‖ ≤ 1 / 4`), and odd stages
  aligning `wordDen` with `C c₂ * X^(s+1) * gaussDen Θ m₂` (`k[X]`-linear independence), culminating
  in `question2_powerSeries_continuum_nonhomographic` and `question2_powerSeries_affirmative`.
