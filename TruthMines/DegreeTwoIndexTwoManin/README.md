# Batyrev–Manin–Tschinkel Conjecture for Non-Split Degree-Two Index-Two Log Del Pezzo Surfaces

This package gives a machine-checked proof in Lean 4 (`0 sorry`, `0 native_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]` only) of the Batyrev–Manin–Tschinkel asymptotic
formula—including the exact strictly positive Tamagawa leading constant
`c(S_d) = (1 / 3) · ω_∞(S_d) · lim_{N → ∞} ∏_{p ≤ N} (1 - p⁻¹) ω_p(S_d) > 0` and an explicit
`ε`-free power-saving error term `O_d(B^{3/2 - 1/800})`—for **every** fixed non-split degree-two
(`K_{S_d}² = 2`), `ℚ`-Gorenstein Cartier-index-two log del Pezzo surface

$$S_d : \quad x_0 x_1 x_3 = (x_0^2 - d x_2^2)^2 \qquad \subset \mathbb{P}_{\mathbb{Q}}(1, 1, 1, 2)$$

parameterized by any non-square integer `d : ℤ` (`¬ IsSquare d`, singularity type
`K₂ + A₃ + 2 A₁`), counting rational points in the open complement `U_d = S_d \ ⋃_{i=1}^5 L_i` of
all five geometric `(-1)`-curves with respect to the anticanonical Weil height
`H_{-K_{S_d}}(P) = H_{ℙ⁶}(Ψ(P))^{1/2}`.

## Geometric Model, Invariants, and Leading Constant

By G. Kapustka and M. Kapustka (*Math. Z.* **261** (2009), 169–188, Theorem 4.1(b),
Corollary 4.1(b), and Example 6.2; preprint `arXiv:math/0512527`, Theorem 3.1(b),
Corollary 3.1(b), and Example 5.2), `S_d ⊂ ℙ_ℚ(1, 1, 1, 2)` is a normal `ℚ`-Gorenstein
log-terminal del Pezzo surface of degree `K_{S_d}² = 2` and Cartier index `2` (non-Gorenstein at
`[0 : 0 : 0 : 1]`, where `-K_{S_d} = 𝒪_{S_d}(1)` is `ℚ`-Cartier of index `2` and
`-2 K_{S_d} = 𝒪_{S_d}(2)` is Cartier) in the Alexeev–Nikulin classification (`[AN88, AN06]`), with
four isolated cyclic-quotient singularities over `ℚ̄`:

* `[0 : 0 : 0 : 1]` of non-du-Val index-two type `(1/8)(1, 3) = K₂` (index-one cover of type `A₃`,
  resolved by two transverse `(-3)`-curves `C̃₀, C̃₁` of discrepancy `-1/2`);
* `[0 : 1 : 0 : 0]` of du Val type `A₃`; and
* `[±√d : 0 : 1 : 0]`, a `Gal(ℚ(√d)/ℚ)`-conjugate pair of du Val `A₁` singularities.

Its minimal desingularization `π : S̃_d → S_d` is constructed explicitly via an `8`-fold blow-up
`ρ : S̃_d → ℙ²_ℚ` (`[y₀ : y₁ : y₂]`) of the singular quartic configuration
`{y₀ y₁ = 0} ∪ {y₀² - d y₂² = 0}` along the curvilinear length-`4` subscheme `⟨y₀, y₂⁴⟩` at
`P₀ = [0 : 1 : 0]` (total transform divisors `E₁, E₂, E₃, E₄`, yielding three `(-2)`-curves
`E₁ - E₂, E₂ - E₃, E₃ - E₄` above `A₃` and the `(-3)`-curve `C̃₁ = H - E₁ - E₂ - E₃`) and the
`Gal(ℚ(√d)/ℚ)`-conjugate curvilinear length-`2` subschemes `⟨y₁, (y₀ ∓ √d y₂)²⟩` at
`P_± = [±√d : 0 : 1]` (`ℚ`-rational orbit total transforms `F₁, F₂`, yielding the conjugate
`(-2)`-pair `F₁ - F₂` above `2 A₁` and the `(-3)`-curve `C̃₀ = H - F₁ - F₂`). Thus `K_{S̃_d}² = 1`,
`ρ(S̃_{d,ℚ̄}) = 9`, `ρ(S̃_d) = 7`, and `Aut⁰(S_{d,ℂ}) ≅ 𝔾_m¹` has dimension `1 < 2`, so neither `S_d`
nor `S̃_d` is toric or an equivariant compactification of a two-dimensional algebraic group.

* **Weighted orbit quotient and `-2K` height (`P1112`, `anticanonicalHeight`)**: `P1112` is defined
  from first principles as the `𝔾_m(ℚ)`-orbit quotient `(ℚ⁴ \ {0}) / ℚˣ` under
  `(x₀, x₁, x₂, x₃) ~ (c x₀, c x₁, c x₂, c² x₃)` (`c ∈ ℚˣ`). At the index-`2` vertex
  `[0 : 0 : 0 : 1] ∈ L₁`, non-square scalings `(0, 0, 0, a)` represent distinct `ℚˣ`-orbits over
  the same coarse geometric point, whereas on `{x₀ ≠ 0} ∪ {x₁ ≠ 0} ∪ {x₂ ≠ 0}`—and in particular
  on the counted open complement `U_d(ℚ) ⊂ {x₀ ≠ 0}` away from `L₁`—`P1112` coincides `1`-to-`1`
  with coarse scheme-theoretic `ℚ`-rational points of `ℙ_ℚ(1, 1, 1, 2)`. The very ample Cartier
  bundle `-2 K_{S_d} = 𝒪_{S_d}(2)` induces `Ψ : ℙ_ℚ(1, 1, 1, 2) ↪ ℙ⁶_ℚ`,
  `[x₀ : x₁ : x₂ : x₃] ↦ [x₀² : x₁² : x₂² : x₀ x₁ : x₀ x₂ : x₁ x₂ : x₃]`, and
  `H_{-K_{S_d}}(P) = H_{ℙ⁶}(Ψ(P))^{1/2}`. For `c ∈ ℚˣ` with `c² d ∈ ℤ`,
  `[x₀ : x₁ : x₂ : x₃] ↦ [x₀ : x₁ : c x₂ : x₃]` gives `S_{c² d} ≅_ℚ S_d` (rescaling `H_{-K_{S_d}}`
  when `|c| ≠ 1`); squarefree integers `d ∉ {0, 1}` furnish one canonical representative per
  quadratic field `ℚ(√d)`.
* **Accumulating `(-1)`-curves (`OffExceptionalLines`)**: Under `Ψ`, `L₁ = {x₀ = x₂ = 0}` passes
  through `[0 : 0 : 0 : 1]` and maps via `[0 : x₁ : 0 : x₃] ↦ [0 : x₁² : 0 : 0 : 0 : 0 : x₃]` onto
  a line in `ℙ⁶_ℚ` of `(-2 K_{S_d})`-degree `1`, so `deg(-K_{S_d}|_{L₁}) = 1 / 2`, its Fujita
  invariant is `𝔞(L₁, -K_{S_d}) = 4`, and `L₁(ℚ)` contains `≍ B⁴` rational points of height `≤ B`.
  Likewise `L₂, L₃ = {x₁ = 0, x₀ = ±√d x₂}` pass through `[0 : 0 : 0 : 1]` and have
  `(-2 K_{S_d})`-degree `1` (`deg(-K_{S_d}|_{L_{2,3}}) = 1 / 2`, Fujita invariant `4`), while
  `L₄, L₅ = {x₃ = 0, x₀ = ±√d x₂}` avoid `[0 : 0 : 0 : 1]` and map to conics of
  `(-2 K_{S_d})`-degree `2` (`deg(-K_{S_d}|_{L_{4,5}}) = 1`, Fujita invariant `2`), so every
  exceptional curve has `𝔞(L_i, -K_{S_d}) ∈ {2, 4} > 3 / 2`. For `¬ IsSquare d`, `Torsor.lean`
  proves `P ∈ U_d(ℚ)` iff `x₀ ≠ 0`, establishing an exact bijection with `chartPoints d B`.
* **Rigid non-crepant Batyrev–Tschinkel invariants and Tamagawa constant (`batyrevTschinkelConstant`)**:
  Because `K_{S̃_d} = π* K_{S_d} - (1/2)(C̃₀ + C̃₁)` is non-crepant, Batyrev–Manin
  (*Math. Ann.* **286** (1990), Conjecture C') and Batyrev–Tschinkel (*J. Algebraic Geom.* **7**
  (1998), §3.3; Lehmann–Sengupta–Tanimoto, *Invent. Math.* **228** (2022)) predict growth
  `c(S_d) B^𝔞 (log B)^{𝔟 - 1}` with `𝔞(S_d, -K_{S_d}) = 3 / 2` and `𝔟(ℚ, S_d, -K_{S_d}) = 1`.
  Here the rigid adjoint divisor
  `L = (3/2) π*(-K_{S_d}) + K_{S̃_d} = (1/4)(E₁ - E₂) + (2/4)(E₂ - E₃) + (3/4)(E₃ - E₄) + E₄ + (1/4)(F₁ - F₂) + (2/4) F₂`
  (`L² = -1/2 < 0`, Iitaka dimension `κ(L) = 0`) lies strictly inside the `6`-dimensional
  simplicial face `H^⊥ ∩ Eff(S̃_d) ⊂ Pic(S̃_d)_ℝ ≅ ℝ⁷` generated by
  `{E₁ - E₂, E₂ - E₃, E₃ - E₄, E₄, F₁ - F₂, F₂}` (codimension `𝔟 = 1`), contracting `supp(L)` to
  `(ℙ²_ℚ, 3H)` with `α = 1 / 3` (`alphaBT`) and local `Pic(ℙ²_ℚ)` convergence factors
  `λ_p = 1 - p⁻¹`. On the open dense full-measure chart domain
  `{(u₁, u₂) ∈ ℝ² | u₁ ≠ 0 ∧ 1 - d u₂² ≠ 0} → U_d(ℝ)`,
  `(u₁, u₂) ↦ [1 : u₁ : u₂ : (1 - d u₂²)² / u₁]`, radial cone integration in
  `(x₀, x₁, x₂) = (x₀, x₀ u₁, x₀ u₂)` with Jacobian `x₀² dx₀ du₁ du₂` produces
  `∫₀^R x₀² dx₀ = (1/3) R³`, matching `α · ω_∞(S_d)` (`omegaInfty d`) at `∞` and the primitive
  shell integral `(1 - p⁻¹) ω_p(S_d) = ∑_{e ≥ 0} p^{3e/4} ρ_p(e; d)` (`tendsto_eulerFactor_seq`,
  valid for all primes including `p = 2` and ramified `p ∣ d`) with `(1 - p⁻¹) ω_p(S_d) = 1 + O(p^{-5/4})`
  and absolute Euler-product convergence (`tendsto_eulerProductAdic_and_pos`).

## Prior Literature and Novelty

1. **Degree-two del Pezzo surfaces (`K_S² = 2`)**: Across all smooth, `ADE`, and log-terminal del
   Pezzo surfaces of degree `2` over `ℚ`, Manin's conjecture was previously proved only for a
   **single split `ADE` surface** of type `E₇` (S. Baier and T. D. Browning, *Int. Math. Res. Not.*
   **2013**, 4710–4745). To the best of our knowledge, no non-split degree-two del Pezzo surface
   (of any singularity type or Cartier index) and no degree-two `ℚ`-Gorenstein Cartier-index-two
   log del Pezzo surface had been resolved.
2. **Cartier-index-two `ℚ`-Gorenstein log del Pezzo surfaces**: D. Colpo, U. Derenthal, and
   D. Hwang (`arXiv:2612.22699`, December 2026) initiated the study of rational points on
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
| `Model.lean` | First-principles weighted `𝔾_m(ℚ)`-orbit quotient `P1112`, surface `OnSurface`, open complement `OffExceptionalLines`, Cartier `-2K` Veronese height `anticanonicalHeight`, `rationalPointsBoundedHeight`, and Batyrev–Tschinkel constant `batyrevTschinkelConstant`. |
| `Torsor.lean` | Arithmetic characterization of `U_d(ℚ)` for `¬ IsSquare d`, exact `1`-to-`1` bijection between `rationalPointsBoundedHeight d B` and primitive chart triples `chartPoints d B`, and `ncard_rationalPointsBoundedHeight_eq`. |
| `LocalDensities.lean` | Integrability and positivity `0 < omegaInfty d`, `3D`-cone volume identity `volume = (1/3) (G B²)^{3/4} ω_∞(S_d)`, explicit `k → ∞` convergence `tendsto_eulerFactor_seq` to `(1 - p⁻¹) ω_p(S_d) = ∑_e p^{3e/4} ρ_p(e; d) ≥ 1 - p⁻³ ≥ 7/8` for all primes `p`, `1 + O(p^{-5/4})` Euler-product convergence `tendsto_eulerProductAdic_and_pos`, and `batyrevTschinkelConstant_pos_of_not_isSquare`. |
| `TailTruncation.lean` | Stratification by `G = gcd(X₀ |X₁|, (X₀² - d X₂²)²)`, double Möbius inversion (`h`, `k`) to `truncSieveSum d B` (`cutoffTG B = ⌊B^{1/32}⌋₊`, `cutoffTh B = ⌊B^{1/224}⌋₊`, `cutoffTk B = ⌊B^{1/28}⌋₊`), explicit `O_ε(n^ε)` divisor bound, and geometric-mean cone tail bounds (`α = 839/1152`, `β = 313/576`) proving `O_d(B^{3/2 - 1/800})` on all three tails. |
| `LatticeSieve.lean` | Shaved compact cone `realConeCutoff`, `3`-axis Fubini `DecompOrdConnected` lattice-to-cone volume approximation, `O_d(Λ^{5/8})` cusp removal (both `d < 0` and real quadratic `d > 1`), CRT multiplicativity `localPairDensity_mul_of_coprime`, `σ̃_p(e; d) - σ̃_p(e + 1; d) = ρ_p(e; d)` telescoping to the full all-prime fixed-`G` product `∏_p ρ_p(v_p(G); d)` (preserving `ρ_p(0; d)` at all `p ∤ G`), `M^{29/32}` summability, and `(k, h, G)` completion to `c(S_d) B^{3/2}`. |
| `Asymptotic.lean` | Assembly of `batyrevTschinkelConstant_pos`, `manin_batyrev_tschinkel_error` across all `B ≥ 1`, and `manin_batyrev_tschinkel_asymptotic`. |
