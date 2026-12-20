# Universal BSD Regulator, Canonical Height, and Real Period Transcendence over `ℚ`

Unconditional joint algebraic independence and transcendence theorems for the Néron real period
`realPeriod W`, `π`, the Néron–Tate canonical height `neronTateHeight W P`, and the arbitrary-rank
BSD regulator `bsdRegulator W P` across **every** elliptic curve `W : WeierstrassCurve ℚ`
(`[W.IsElliptic]`), with no local reduction hypothesis on `j(W)` (covering multiplicative,
potential good / additive, CM, and integral-`j` non-CM curves alike):

- `algebraicIndependent_realPeriod_pi_bsdRegulator`: `AlgebraicIndependent ℚ ![realPeriod W, Real.pi, bsdRegulator W P]` for every `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), `0 < r`, and `LinearIndependent ℤ P`.
- `transcendental_bsdRegulator`: unconditional transcendence over `ℚ` of `bsdRegulator W P` (resolving over `ℚ` the elliptic-curve canonical-height and BSD-regulator transcendence problems raised on MathOverflow `#56331` by **SGP** and `#291723` by **user19475**, answered by **J. H. Silverman**).
- `transcendental_neronTateHeight`: unconditional transcendence over `ℚ` of `neronTateHeight W P` for every non-torsion `P ∈ W(ℚ)`.
- `transcendental_realPeriod_mul_bsdRegulator`: unconditional transcendence over `ℚ` of the archimedean BSD leading product `realPeriod W * bsdRegulator W P`.
- `algebraicIndependent_realPeriod_pi` & `transcendental_realPeriod`: Chudnovsky's period independence theorem over `ℚ` for every `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), including rank-`0` curves.
- `mordell17_bsdRegulator_and_archimedeanFactor_transcendental`: explicit rank-`2` CM subgroup witness on `E₁₇ : y² = x³ + 17` (`j = 0`, `∀ p, ‖j‖_p ≤ 1`, independent points `P₁ = (-2, 3)` and `P₂ = (-1, 4)` establishing `rank E₁₇(ℚ) ≥ 2` and transcendence of the rank-`2` subgroup Gram determinant and its product with `realPeriod`).

### Relation to Prior Art
- Distinct from `TruthMines/MultiplicativeBsdRegulator` (PR `#861`), which required a prime `p` of multiplicative reduction (`1 < ‖j(W)‖_p`) and proved single-variable regulator transcendence; the present package removes all local reduction assumptions on `j(W)` and establishes 3-variable joint algebraic independence of `(realPeriod W, π, bsdRegulator W P)`.
- Distinct from L. Geiger (Zenodo `10.5281/zenodo.25254737`, Dec 15, 2026) and D. Goel (Hexagon `2612.01656v1`, Dec 13, 2026), which study conditional/analytic BSD rank bounds without formalizing Néron–Tate regulator or period transcendence in Lean 4, and orthogonal to `openai/math` PR `#10` (`25d68c071b48`, Dec 20, 2026), which addresses `ℚ`-weak BSD and `Ш` finiteness while leaving `ℚ`-strong BSD and all transcendental regulator/period independence questions untouched.
