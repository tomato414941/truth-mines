# [WIP] Manin–Peyre Conjecture for Non-Split `(1, 3)` Smooth Quintic Del Pezzo Surfaces over `ℚ`

This package develops a machine-checked proof in Lean 4 of the full Manin–Peyre conjecture—including
Peyre's exact Tamagawa leading constant
`c(S_c) = (5 / 24) · τ_∞(S_c) · lim_{N → ∞} ∏_{p ≤ N} τ_p(S_c) > 0` and an explicit
`O_c(B (log B) log log B)` error term—for **every** fixed non-split `(1, 3)` smooth quintic del
Pezzo surface `S_c` over `ℚ`, parameterized by any irreducible monic binary cubic form
`f_c(u, v) = u³ + a₁ u² v + a₂ u v² + a₃ v³ ∈ ℤ[u, v]` (`NoRatRoot c`, covering **both** cyclic
cubic `Gal = C₃` and non-abelian `Gal = S₃` splitting fields), with respect to the `ℓ_∞`
biprojective anticanonical height `H(x, y) = max(|x₀|, |x₁|, |x₂|) · max(|y₀|, |y₁|)` on `S_c`.

## Current Verification Status (Draft PR)

* **Verified (`0 sorry`, `0 warnings`)**:
  * `Model.lean`: Bidegree-`(2, 1)` surface `S_c ⊂ ℙ²_ℚ × ℙ¹_ℚ`, automatic separability
    `discCubic_ne_zero` from `NoRatRoot c`, open complement `openPoints c B` of all ten geometric
    `(-1)`-curves, arithmetic simplification `offLines_iff_ne_zero` (`(x₀, x₁) ≠ (0, 0)`), and
    non-tautological geometric definitions of `alphaPeyre = 5 / 24`, `tauInfty c`, `tauAdic c p`
    (via jointly unimodular homogeneous `(ℤ / p^k ℤ)`-point counts `fS c (p^k)`), ordered
    prime-cutoff `eulerProductAdic c`, and `peyreConstant c`.
  * `Torsor.lean`: Exact `1`-to-`1` bijection `card_openPoints_eq_card_primPairs` between
    `openPoints c B` and off-diagonal pairs `(z, z')` of canonical primitive pairs (`det2 z z' ≠ 0`),
    single-gcd exactness `gcd_rawX_eq_w1`, Cremona involution symmetry `w1Nat_comm`, exact
    `2`-chamber partition `card_openPoints_eq_add_chambers`, and `√B` chamber bounds
    `height2_sq_le_on_chamberOne` / `height2_sq_le_on_chamberTwo`.
  * `Asymptotic.lean`: Deduction of `manin_peyre_nonsplit_one_three_quintic_del_pezzo` from
    `manin_peyre_error`.
* **Remaining WIP targets (`sorry` placeholders in `Asymptotic.lean`)**:
  * `peyreConstant_pos` (`RealDensity.lean` + `PadicDensity.lean`): real Tamagawa chart bridge to
    bidegree-`(2, 2)` angular integral, local Hensel identity `f_M(p^j) = 1 + ν_c(p^j)` for all
    primes `p` and `j ≥ 1`, and ordered Euler product convergence via Dedekind zeta `ζ_{K_c}(s)`
    (`TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis`).
  * `manin_peyre_error` (`CuspTruncation.lean` + `LatticeSieve.lean` + `PolygonSum.lean`):
    archimedean cusp and shaved `5 / 24`-polygon truncation, `2D` congruence-sublattice counting on
    `Λ_{z, d} ⊂ ℤ²` with `λ₁(Λ_{z, d}) ≥ min(Z, d / (2 Z))`, and `2D` Dirichlet convolution over
    the `(log_B Z, log_B w₁)` polygon of area `5 / 24 = α(S_c)`.

## Mathematical Model and Prior Literature

Every smooth quintic del Pezzo surface over `ℚ` of geometric blow-up type `(1, 3)` (Picard rank
`ρ(S) = 3`, blowing up `ℙ²_ℚ` at one `ℚ`-rational point `P₀` and one closed degree-`3` point
`M₃ = {P₁, P₂, P₃}` in general linear position) admits a `ℚ`-rational conic bundle structure
(Heath-Brown and Loughran, `arXiv:2506.02829`, Lemma 2.1) and is isomorphic over `ℚ` via
`PGL₃(ℚ) × PGL₂(ℚ)` to

$$S_c : y_0 (x_1 x_2 - x_0^2) + y_1 (x_0 x_2 + a_1 x_0^2 + a_2 x_0 x_1 + a_3 x_1^2) = 0 \subset \mathbb{P}^2_{\mathbb{Q}} \times \mathbb{P}^1_{\mathbb{Q}}$$

for an irreducible monic binary cubic `f_c(u, v) = u³ + a₁ u² v + a₂ u v² + a₃ v³ ∈ ℤ[u, v]`
(`NoRatRoot c`).

As surveyed in Heath-Brown and Loughran (`arXiv:2506.02829`, June 2025, §1.1), Manin's conjecture
for smooth quintic del Pezzo surfaces over `ℚ` was previously open for **every** surface of blow-up
type `(1, 3)`: Heath-Brown and Loughran established only the order-of-magnitude bounds
`B (log B)² ≪ N(U_c, B) ≪ B (log B)²` (Theorem 1.1) and the half-cone asymptotic `N₁(U_c, B)`
(`H(x) ≤ H(y)`, Theorem 1.3). (Transferring our asymptotic from the `ℓ_∞` biprojective height
`H(x) H(y)` on `S_c` to arbitrary adelic anticanonical metrics would require an equidistribution
theorem analogous to Heath-Brown and Loughran, `arXiv:2506.02829`, Theorem 1.5, not proved here.)
