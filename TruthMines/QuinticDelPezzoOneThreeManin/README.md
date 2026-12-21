# Manin–Peyre Conjecture for Non-Split `(1, 3)` Smooth Quintic Del Pezzo Surfaces over `ℚ`

This package gives a machine-checked proof in Lean 4 (`0 sorry`, `0 native_decide`, standard axioms
only) of the full Manin–Peyre conjecture—including Peyre's exact Tamagawa leading constant
`c(S_c) = (5 / 24) · τ_∞(S_c) · lim_{N → ∞} ∏_{p ≤ N} τ_p(S_c) > 0` and an explicit
`O_c(B (log B) log log B)` error term—for **every** fixed non-split `(1, 3)` smooth quintic del
Pezzo surface `S_c` over `ℚ`, parameterized by any monic binary cubic form
`f_c(u, v) = u³ + a₁ u² v + a₂ u v² + a₃ v³ ∈ ℤ[u, v]` with no rational root (`NoRatRoot c`,
covering **both** cyclic cubic `Gal = C₃` and non-abelian `Gal = S₃` splitting fields), with respect
to the specific `ℓ_∞` biprojective anticanonical height
`H(x, y) = max(|x₀|, |x₁|, |x₂|) · max(|y₀|, |y₁|)` on the normal form `S_c` (and, via the
machine-checked `GL₃(ℚ) × GL₂(ℚ)` normal-form reduction in `NormalForm.lean`, for every rational
bidegree-`(2, 1)` conic-bundle pencil of non-split `(1, 3)` blow-up type with respect to the
pulled-back normal-form `ℓ_∞` biprojective anticanonical height `pulledBackHeight A My`).

## Mathematical Model, `GL₃(ℚ) × GL₂(ℚ)` Normal Form, and Height Scope

Heath-Brown and Loughran (`arXiv:2506.02829`, §2.1, Lemmas 2.1–2.3) show that every smooth quintic
del Pezzo surface over `ℚ` of geometric blow-up type `(1, 3)` (Picard rank `ρ(S) = 3`, blowing up
`ℙ²_ℚ` at one `ℚ`-rational point `P₀ = [v₀]` and one irreducible closed degree-`3` point
`M₃ = Spec K → ℙ²_ℚ` in general linear position over a cubic field `K / ℚ`) embeds via its
`2`-dimensional pencil `H⁰(ℙ²_ℚ, ℐ_M(2))` of conics through `M = {P₀} ⊔ M₃` as a bidegree-`(2, 1)`
divisor `wy₀ Q_a(z) + wy₁ Q_b(z) = 0` in `ℙ²_ℚ × ℙ¹_ℚ`.

In `NormalForm.lean` (`exists_normalForm_of_one_three_pencil`), we machine-check that every rational
conic pencil `(Q_a, Q_b)` satisfying `IsOneThreePencil K v0 w Q_a Q_b` admits an integral monic
binary cubic `c : CubicCoeffs` with `NoRatRoot c` (`K ≅_ℚ CubicField c`, automatically separable by
`discCubic_ne_zero`) and an explicit invertible coordinate transformation
`(A, My) ∈ GL₃(ℚ) × GL₂(ℚ)` aligning `[v₀]` with `[0 : 0 : 1]` and `[w] ∈ ℙ²(K)` with `[θ : 1 : θ²]`
so that `wy₀ Q_a(z) + wy₁ Q_b(z)` transforms identically into the normal form

$$S_c : y_0 (x_1 x_2 - x_0^2) + y_1 (x_0 x_2 + a_1 x_0^2 + a_2 x_0 x_1 + a_3 x_1^2) = 0 \subset \mathbb{P}^2_{\mathbb{Q}} \times \mathbb{P}^1_{\mathbb{Q}}$$

(`x = A z`, `y = My wy`), and conversely every `c : CubicCoeffs` with `NoRatRoot c` defines a valid
non-split `(1, 3)` conic-bundle pencil over `CubicField c` (`canonical_isOneThreePencil`).

* **Open complement `U_c` (`OffExceptional` / `OffPencilExceptional`)**: By Heath-Brown and Loughran
  (`arXiv:2506.02829`, Lemma 2.3(2)), the open complement `U_c ⊂ S_c` of all ten geometric
  `(-1)`-curves (the four exceptional curves above `M = {Q₀ = Q₁ = 0}` together with the six line
  components of the three singular conic fibers `detCubic c y = 2 f_c(y₀, -y₁) = 0`) is defined by
  `(Q₀(x), Q₁(c; x)) ≠ (0, 0) ∧ detCubic c y ≠ 0`. Under `NoRatRoot c`, none of the nine non-rational
  geometric `(-1)`-curves carries a `ℚ`-rational point, and `offLines_iff_ne_zero` proves that on
  `S_c(ℚ)` this condition simplifies to `(x₀, x₁) ≠ (0, 0)`.
* **Anticanonical height (`biprojHeight` / `pulledBackHeight`)**: Since `-K_{S_c} = 𝒪(1, 1)|_{S_c}`,
  the specific `ℓ_∞` biprojective anticanonical Weil height on primitive representatives
  `([x], [y]) ∈ S_c(ℚ)` is `H(x, y) = max(|x₀|, |x₁|, |x₂|) · max(|y₀|, |y₁|)`, corresponding to
  the `ℓ_∞` Segre anticanonical metric on `S_c ↪ ℙ⁵_ℚ`. For an arbitrary `(1, 3)` conic-bundle
  pencil `S(Q_a, Q_b)`, `card_openPencilSet_eq_card_openPoints` and
  `manin_peyre_general_one_three_pencil` establish the Manin–Peyre asymptotic with respect to the
  pulled-back normal-form anticanonical height `pulledBackHeight A My` (which furnishes a canonical
  anticanonical height on every `ℚ`-isomorphism class of non-split `(1, 3)` smooth quintic del Pezzo
  surfaces; transferring the asymptotic from this normal-form height to arbitrary adelic
  anticanonical metrics on `S(Q_a, Q_b)` would require an equidistribution theorem analogous to
  Heath-Brown and Loughran, `arXiv:2506.02829`, Theorem 1.5, which is not proved here).
* **Peyre's Tamagawa constant (`peyreConstant c`)**:
  `c(S_c) = α(S_c) · τ_∞(S_c) · eulerProductAdic c` (`Br(S_c) / Br(ℚ) = 0` and
  `#H¹(ℚ, Pic S_{c,ℚ̄}) = 1` by `ℚ`-rationality of `S_c`), with:
  * `α(S_c) = 5 / 24` (`alphaPeyre`, Heath-Brown–Loughran Lemma 2.6, arising symmetrically as
    `5 / 48 + 5 / 48` across the two Cremona chambers `H(x) ≤ H(y)` and `H(y) < H(x)`);
  * `τ_∞(S_c)` (`tauInfty c`) defined by the real chart integral `(2.6)` of Heath-Brown–Loughran
    Lemma 2.9; and
  * `eulerProductAdic c = lim_{N → ∞} ∏_{p ≤ N, p prime} τ_p(S_c)` defined as the **ordered**
    prime-cutoff limit, where each local density
    `τ_p(S_c) = (1 - p⁻¹)³ lim_{k → ∞} f_S(p^k) p^{-2k}` (`tauAdic c p`) is defined directly from
    jointly unimodular homogeneous `(ℤ / p^k ℤ)`-point counts (`UnimodularMod3`, `UnimodularMod2`)
    on `𝒮_c ⊂ ℙ²_ℤ × ℙ¹_ℤ` for **all** primes `p` (including ramified/singular primes `p ∣ 2 Δ(f_c)`).
    Convergence and strict positivity `0 < eulerProductAdic c` are proved **unconditionally** in
    `EulerProduct.lean` (`tendsto_eulerProductAdic`) via the Hecke–Landau analytic continuation and
    non-vanishing at `s = 1` of the Dedekind zeta function `ζ_{K_c}(s) = ζ(s) L(s, ρ₂)` for the
    cubic field `K_c = ℚ[t] / (f_c(t, 1))` (with zero `GRH` or Galois-closure assumptions, covering
    both `Gal = C₃` and `Gal = S₃`).

## Prior Literature and Novelty

As surveyed in Heath-Brown and Loughran (`arXiv:2506.02829`, June 2025, §1.1), Manin's conjecture
for smooth quintic del Pezzo surfaces over `ℚ` of blow-up type `(1, 3)` (`ρ(S) = 3`) was previously
open for **every** surface and **every** anticanonical height: Heath-Brown and Loughran proved only
the order-of-magnitude bounds `B (log B)² ≪ N(U_c, B) ≪ B (log B)²` (`arXiv:2506.02829`,
Theorem 1.1) and the half-cone asymptotic for `N₁(U_c, B)` (`H(x) ≤ H(y)`, Theorem 1.3).

Our proof establishes the full two-chamber Manin–Peyre asymptotic on `U_c(ℚ)` with explicit
`O_c(B (log B) log log B)` error term, while `chamberOne_asymptotic_error` /
`tendsto_chamberOne_half_cone` independently recover Heath-Brown and Loughran's `H(x) ≤ H(y)`
half-cone constant `(5 / 48) · τ_∞(S_c) · ∏_p τ_p(S_c)` and `chamberTwo_asymptotic_error` /
`tendsto_chamberTwo_half_cone` establish the matching `(5 / 48) · τ_∞(S_c) · ∏_p τ_p(S_c)`
asymptotic on the second chamber `H(y) < H(x)`.

## Main Theorems (`Asymptotic.lean` & `NormalForm.lean`)

* `QuinticDelPezzoOneThreeManin.peyreConstant_pos`:
  `∀ {c : CubicCoeffs}, NoRatRoot c → 0 < peyreConstant c`
* `QuinticDelPezzoOneThreeManin.manin_peyre_error`:
  `∀ {c : CubicCoeffs}, NoRatRoot c → ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 16 ≤ B → |(#(openPoints c B) : ℝ) - peyreConstant c * B * (Real.log B) ^ 2| ≤ C * B * Real.log B * Real.log (Real.log B)`
* `QuinticDelPezzoOneThreeManin.manin_peyre_nonsplit_one_three_quintic_del_pezzo`:
  `∀ {c : CubicCoeffs}, NoRatRoot c → Tendsto (fun B : ℝ => (#(openPoints c B) : ℝ) / (B * (Real.log B) ^ 2)) atTop (𝓝 (peyreConstant c))`
* `QuinticDelPezzoOneThreeManin.tendsto_chamberOne_half_cone` & `tendsto_chamberTwo_half_cone`:
  Each Cremona chamber `chamberOne c B` (`H(x) ≤ H(y)`) and `chamberTwo c B` (`H(y) < H(x)`)
  satisfies `#(chamber_i c B) / (B (log B)²) → (5 / 48) * tauInfty c * eulerProductAdic c`.
* `QuinticDelPezzoOneThreeManin.manin_peyre_general_one_three_pencil`:
  Universal `(1, 3)` conic-bundle pencil Manin–Peyre theorem over any cubic field `K / ℚ` via
  `exists_normalForm_of_one_three_pencil` and `card_openPencilSet_eq_card_openPoints`.
* `QuinticDelPezzoOneThreeManin.exampleCyclicCubic_manin_peyre` &
  `exampleNonAbelianCubic_manin_peyre`:
  Concrete machine-checked `Gal = C₃` (`f(u, v) = u³ - 3 u v² + v³`, `Δ = 9²`) and `Gal = S₃`
  (`f(u, v) = u³ + u v² + v³`, `Δ = -31`) non-vacuity witnesses.

## Proof Architecture

| Module | Role |
| :--- | :--- |
| `Model.lean` | Bidegree-`(2, 1)` surface `S_c ⊂ ℙ²_ℚ × ℙ¹_ℚ`, automatic separability `discCubic_ne_zero`, open complement `openPoints c B`, `offLines_iff_ne_zero`, joint unimodularity `fS`, and Peyre constant definitions (`alphaPeyre = 5 / 24`, `tauInfty`, `tauAdic`, ordered prime-cutoff `eulerProductAdic`, `peyreConstant`). |
| `Torsor.lean` | Pure `ℤ`-model off-diagonal primitive-pair `(z, z')` Cremona parametrization (`card_openPoints_eq_card_primPairs`, avoiding any class-number or unit-group assumptions on `K_c`), single-gcd identity `gcd_rawX_eq_w1` (`gcd(X₀, X₁, X₂) = gcd(det(z, z'), f_c(z))`), Cremona involution symmetry `w1Nat_comm`, and exact `2`-chamber partition `card_openPoints_eq_add_chambers` (`H(x) ≤ H(y)` and `H(y) < H(x)`). |
| `RealDensity.lean` | Integrability and positivity `0 < τ_∞(S_c)` (`tauInfty_pos`) and explicit `2D` polar/Jacobian bridge `tauInfty_eq_two_mul_chamberCone` (`τ_∞(S_c) = 2 J_∞(c)`) connecting the real Tamagawa chart integral to the `4D` chamber lattice cone volume `4 J_∞(c)`. |
| `PadicDensity.lean` | Uniform mod-`p^k` Hensel / blow-up point-count formula `tendsto_padicDensitySeq` and `tauAdic_eq_closedForm` across **all** primes `p` (both good primes `p ∤ 2 Δ(f_c)` and bad/ramified primes `p ∣ 2 Δ(f_c)` via Hensel stabilization above `v_p(disc)`), matching `tauAdic c p = (1 - p⁻¹)³ (1 + (1 + r_c(p)) p⁻¹ + (1 + r_c(p) + s_c(p)) p⁻²)` at unramified primes. |
| `EulerProduct.lean` | Unconditional conditional convergence and positivity `0 < eulerProductAdic c` (`tendsto_eulerProductAdic`, `eulerProductAdic_pos`) via prime-ideal splitting in `𝒪_{K_c}`, Dedekind zeta Hecke–Landau analytic continuation (`TruthMines.Core.NumberTheory`), and Abel summation of `∑_{p ≤ N} (r_c(p) - 1) / p`. |
| `SieveWeight.lean` | Multiplicative local sieve density `g_p(p^a)` for `w₁ = gcd(det(z, z'), f_c(z))`, exact Euler factor identity `eulerFactor_g_eq_tauAdic_div` (`∑_{a ≥ 0} g_p(p^a) / p^a = τ_p(S_c) / (1 - p⁻¹)`), and `2D` polygon convolution constant `(5 / 48) · τ_∞(S_c) · eulerProductAdic c` per chamber. |
| `CuspTruncation.lean` | Dyadic `(Z, Z', w₁)` divisor-moment bounds across archimedean cubic cusps (`|f_c(z)| ≪ Z³`) and restriction of each chamber to the `T`-shaved `(log_B Z, log_B w₁)` effective-cone polygon of area `5 / 48` (`5 / 12` before primitive `±1` folding) with `O_c(B (log B) log log B)` error. |
| `OuterLattice.lean` | Outer `z`-sum lattice geometry-of-numbers approximation and congruence equidistribution on `[-Z, Z]²` modulo `q`. |
| `InnerSieve.lean` | Inner `2D` congruence-sublattice `Λ_{z, d} = {z' ∈ ℤ² : d ∣ det(z, z')}` basis construction, determinant `d`, and successive-minima bound `λ₁(Λ_{z, d}) ≥ min(Z, d / (2 Z))` controlling boundary error uniformly across the `w₁ ≤ Z²` polygon. |
| `LatticeSieve.lean` | Assembly of Möbius truncations, `2D` sublattice geometry of numbers, multiplicative sieve completion, and Abel–Euler summation over the `5 / 12` `(log_B Z, log_B w₁)` polygon to prove `chamberOne_asymptotic_error`, `chamberTwo_asymptotic_error`, and `manin_peyre_error_all`. |
| `NormalForm.lean` | Machine-checked `GL₃(ℚ) × GL₂(ℚ)` normal-form reduction `exists_normalForm_of_one_three_pencil`, converse satisfiability witness `canonical_isOneThreePencil`, and exact height-preserving point-count bijection `card_openPencilSet_eq_card_openPoints`. |
| `Asymptotic.lean` | Headline theorems `peyreConstant_pos`, `manin_peyre_error`, `manin_peyre_nonsplit_one_three_quintic_del_pezzo`, half-cone asymptotics `tendsto_chamberOne_half_cone` and `tendsto_chamberTwo_half_cone`, universal `(1, 3)` pencil theorem `manin_peyre_general_one_three_pencil`, and concrete `C₃` / `S₃` witnesses. |
