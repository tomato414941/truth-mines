# Batyrev–Manin–Tschinkel Conjecture for Non-Split Degree-Two Index-Two Log Del Pezzo Surfaces

This package gives a machine-checked proof in Lean 4 (`0 sorry`, `0 native_decide`, standard axioms
only) of the Batyrev–Manin–Tschinkel asymptotic formula—including the exact strictly positive
Tamagawa leading constant
`c(S_d) = (1 / 3) · ω_∞(S_d) · lim_{N → ∞} ∏_{p ≤ N} (1 - p⁻¹) ω_p(S_d) > 0` and an explicit
`ε`-free power-saving error term `O_d(B^{3/2 - 1/800})`—for **every** fixed non-split degree-two
(`K_{S_d}² = 2`), Gorenstein Cartier-index-two log del Pezzo surface

$$S_d : \quad x_0 x_1 x_3 = (x_0^2 - d x_2^2)^2 \qquad \subset \mathbb{P}_{\mathbb{Q}}(1, 1, 1, 2)$$

parameterized by any non-square integer `d : ℤ` (`¬ IsSquare d`, singularity type
`K₂ + A₃ + 2 A₁`), counting rational points in the open complement `U_d = S_d \ ⋃_{i=1}^5 L_i` of
all five geometric `(-1)`-curves with respect to the anticanonical Weil height
`H_{-K_{S_d}}(P) = H_{ℙ⁶}(Ψ(P))^{1/2}`.

## Geometric Model, Invariants, and Leading Constant

By G. Kapustka and M. Kapustka (*Math. Z.* **261** (2009), 169–188, `arXiv:math/0512527`,
Theorem 3.1(b), Corollary 3.5(b), and Example 5.2), `S_d ⊂ ℙ_ℚ(1, 1, 1, 2)` is a normal Gorenstein
log-terminal del Pezzo surface of degree `K_{S_d}² = 2` and Cartier index `2` in the
Alexeev–Nikulin classification (`[AN88, AN06]`), with four isolated cyclic-quotient singularities
over `ℚ̄`:

* `[0 : 0 : 0 : 1]` of non-du-Val index-two type `(1/8)(1, 3) = K₂` (index-one cover of type `A₃`,
  resolved by two transverse `(-3)`-curves `C̃₀, C̃₁` of discrepancy `-1/2`);
* `[0 : 1 : 0 : 0]` of du Val type `A₃`; and
* `[±√d : 0 : 1 : 0]`, a `Gal(ℚ(√d)/ℚ)`-conjugate pair of du Val `A₁` singularities.

Its minimal desingularization `π : S̃_d → S_d` is an `8`-fold iterated blow-up `ρ : S̃_d → ℙ²_ℚ`
(`K_{S̃_d}² = 1`, `ρ(S̃_{d,ℚ̄}) = 9`, `ρ(S̃_d) = 7`, `12` negative curves: `7` contracted curves
`C̃₀, C̃₁` of self-intersection `-3` and `5` crepant `(-2)`-curves, plus `5` non-contracted
`(-1)`-curves). Its neutral automorphism component `Aut⁰(S_{d,ℂ}) ≅ 𝔾_m¹` has dimension `1 < 2`,
so neither `S_d` nor `S̃_d` is a toric variety or an equivariant compactification of a
two-dimensional algebraic group.

* **Weighted projective quotient and `-2K` height (`P1112`, `anticanonicalHeight`)**: `P1112` is
  defined from first principles as the quotient of `ℚ⁴ \ {0}` by
  `(x₀, x₁, x₂, x₃) ~ (c x₀, c x₁, c x₂, c² x₃)` (`c ∈ ℚˣ`). Whereas `-K_{S_d} = 𝒪_{S_d}(1)` is
  `ℚ`-Cartier of index `2`, `-2 K_{S_d} = 𝒪_{S_d}(2)` is Cartier and very ample, inducing
  `Ψ : ℙ_ℚ(1, 1, 1, 2) ↪ ℙ⁶_ℚ`,
  `[x₀ : x₁ : x₂ : x₃] ↦ [x₀² : x₁² : x₂² : x₀ x₁ : x₀ x₂ : x₁ x₂ : x₃]`, and
  `H_{-K_{S_d}}(P) = H_{ℙ⁶}(Ψ(P))^{1/2}`. For `c ∈ ℚˣ` with `c² d ∈ ℤ`,
  `[x₀ : x₁ : x₂ : x₃] ↦ [x₀ : x₁ : c x₂ : x₃]` gives `S_{c² d} ≅_ℚ S_d` (rescaling `H_{-K_{S_d}}`
  when `|c| ≠ 1`); squarefree integers `d ∉ {0, 1}` furnish one canonical representative per
  quadratic field `ℚ(√d)`.
* **Accumulating `(-1)`-curves (`OffExceptionalLines`)**: The five non-contracted `(-1)`-curves on
  `S̃_d` project to `L₁ = {x₀ = x₂ = 0}` (`ℚ`-rational, containing `≍ B³` rational points of height
  `≤ B`), `L₂ ∪ L₃ = {x₁ = 0, x₀² - d x₂² = 0}`, and `L₄ ∪ L₅ = {x₃ = 0, x₀² - d x₂² = 0}`, all of
  Fujita invariant `a(L_i, -K_{S_d}) ∈ {2, 3} > 3/2`. On `S_d(ℚ)` for `¬ IsSquare d`,
  `Torsor.lean` proves `P ∈ U_d(ℚ)` iff `x₀ ≠ 0`, yielding an exact bijection with `chartPoints d B`.
* **Rigid non-crepant Batyrev–Tschinkel invariants and Tamagawa constant (`batyrevTschinkelConstant`)**:
  Because `K_{S̃_d} = π* K_{S_d} - (1/2)(C̃₀ + C̃₁)` is non-crepant, Batyrev–Manin
  (*Math. Ann.* **286** (1990), Conjecture C') and Batyrev–Tschinkel (*J. Algebraic Geom.* **7**
  (1998), §3.3; Lehmann–Sengupta–Tanimoto, *Invent. Math.* **228** (2022)) predict growth
  `c(S_d) B^𝔞 (log B)^{𝔟 - 1}` with `𝔞(S_d, -K_{S_d}) = 3 / 2` and `𝔟(ℚ, S_d, -K_{S_d}) = 1`.
  Here `L = (3/2) π*(-K_{S_d}) + K_{S̃_d} = (1/4) ∑_{i=1}^8 ℰ_i` is **rigid** (`L² = -1/2 < 0`,
  Iitaka dimension `κ(L) = 0`) and lies in the interior of the `6`-dimensional exceptional face
  `H^⊥` of `Eff(S̃_d) ⊂ Pic(S̃_d)_ℝ ≅ ℝ⁷` (codimension `𝔟 = 1`). Contracting `supp(L)` to
  `(ℙ²_ℚ, 3H)` yields `α = 1 / 3` (`alphaBT`), local `Pic(ℙ²_ℚ)` convergence factors
  `λ_p = 1 - p⁻¹`, archimedean density `ω_∞(S_d)` (`omegaInfty d`), and non-archimedean densities
  `ω_p(S_d)` (`omegaAdic d p`, satisfying `(1 - p⁻¹) ω_p(S_d) = 1 + O(p^{-5/4})` and absolute
  Euler-product convergence).

## Prior Literature and Novelty

1. **Degree-two del Pezzo surfaces (`K_S² = 2`)**: Across all smooth, `ADE`, and log-terminal del
   Pezzo surfaces of degree `2` over `ℚ`, Manin's conjecture was previously proved only for a
   **single split `ADE` surface** of type `E₇` (S. Baier and T. D. Browning, *Int. Math. Res. Not.*
   **2013**, 4710–4745). To the best of our knowledge, no non-split degree-two del Pezzo surface
   (of any singularity type or Cartier index) and no degree-two Gorenstein index-two log del Pezzo
   surface had been resolved.
2. **Gorenstein Cartier-index-two log del Pezzo surfaces**: D. Colpo, U. Derenthal, and D. Hwang
   (`arXiv:2612.22699`, December 2026) initiated the study of rational points on Gorenstein
   index-two log del Pezzo surfaces in the Alexeev–Nikulin classification by resolving **one split
   degree-one surface** of type `K₅ + A₄` (`x₀² + x₀ x₁ x₃ + x₂⁵ x₃ = 0 ⊂ ℙ(3, 2, 1, 1)`). That
   surface lies in the **moving Iitaka-fibration regime** (`κ(L) = 1`, `φ : S̃ → ℙ¹_ℚ`), where
   rational points accumulate along `ℚ`-rational `ℙ¹`-fibers and the leading constant is an
   infinite sum `∑_{y ∈ V(ℚ)} c_y` of fiberwise `ℙ¹` constants. By contrast, `S_d` is an
   **infinite non-split family** across all quadratic fields `ℚ(√d)` (including all real quadratic
   fields `d > 1` with infinite Pell unit groups and all imaginary quadratic fields `d < 0` of
   arbitrary class number) in the **rigid Iitaka regime** (`κ(L) = 0`), governed by a single global
   adelic Tamagawa product `c(S_d)` and a non-split binary quadratic norm `(X₀² - d X₂²)²`.

## Main Theorems (`Asymptotic.lean`)

* `DegreeTwoIndexTwoManin.batyrevTschinkelConstant_pos`:
  `∀ {d : ℤ}, ¬ IsSquare d → 0 < batyrevTschinkelConstant d`
* `DegreeTwoIndexTwoManin.manin_batyrev_tschinkel_error`:
  `∀ {d : ℤ}, ¬ IsSquare d → ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B → |((rationalPointsBoundedHeight d B).ncard : ℝ) - batyrevTschinkelConstant d * B ^ ((3 : ℝ) / 2)| ≤ C * B ^ ((3 : ℝ) / 2 - 1 / 800)`
* `DegreeTwoIndexTwoManin.manin_batyrev_tschinkel_asymptotic`:
  `∀ {d : ℤ}, ¬ IsSquare d → Tendsto (fun B : ℝ => ((rationalPointsBoundedHeight d B).ncard : ℝ) / B ^ ((3 : ℝ) / 2)) atTop (𝓝 (batyrevTschinkelConstant d))`

## Proof Architecture

| Module | Role |
| :--- | :--- |
| `Model.lean` | First-principles weighted projective quotient `P1112`, surface `OnSurface`, open complement `OffExceptionalLines`, Cartier `-2K` Veronese height `anticanonicalHeight`, `rationalPointsBoundedHeight`, and Batyrev–Tschinkel constant `batyrevTschinkelConstant`. |
| `Torsor.lean` | Arithmetic characterization of `U_d(ℚ)` for `¬ IsSquare d`, exact `1`-to-`1` bijection between `rationalPointsBoundedHeight d B` and primitive chart triples `chartPoints d B`, finiteness `finite_rationalPointsBoundedHeight`, and `ncard_rationalPointsBoundedHeight_eq`. |
| `LocalDensities.lean` | Integrability and positivity `0 < omegaInfty d`, `3D`-cone volume identity `volume = (1/3) G^{3/4} B^{3/2} ω_∞(S_d)`, `p`-adic shell evaluation `(1 - p⁻¹) ω_p(S_d) = ∑_e p^{3e/4} ρ_p(e; d) ≥ 1 - p⁻³ > 0`, `1 + O(p^{-5/4})` Euler-product convergence, and `batyrevTschinkelConstant_pos`. |
| `TailTruncation.lean` | Stratification by `G = gcd(X₀ |X₁|, (X₀² - d X₂²)²)`, discrete `+1` residue bound `O_d(B^{4/3} (log B)³)`, and Rankin-shifted (`M^{1/8}`) tail bounds `O_d(B^{3/2 - 1/768})` for `G > B^{1/48}`, `h > B^{1/48}`, and `k > B^{1/48}`. |
| `LatticeSieve.lean` | `q`-periodic `3D` lattice-to-cone volume approximation for `G, h, k ≤ B^{1/48}` (`q = lcm(k, G h) ≤ B^{1/16}`), lower-cutoff removal `0 < X₀ < 1` / `0 < |X₁| < 1` (for both `d < 0` and real quadratic `d > 0`), `4`-term inclusion-exclusion equating the completed double Möbius density to `∏_{p ∣ G} ρ_p(v_p(G); d)`, and series completion to `c(S_d) B^{3/2}`. |
| `Asymptotic.lean` | Assembly of the local-global constant positivity, power-saving error bound `O_d(B^{3/2 - 1/800})`, and `Tendsto` asymptotic `manin_batyrev_tschinkel_asymptotic`. |
