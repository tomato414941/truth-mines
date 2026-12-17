# Codimension-Three Lonely Runner Subtorus Spectra: Complete `n ≥ 4` Top-Band Stabilization and `𝕋^5` Sub-Quarter Classification

Lean 4 formalization of higher-dimensional Lonely Runner view-obstruction spectra
`S_k(𝕋^n)` (`lonelyRunnerSpectrum k n`), complete classification of proper no-free-coordinate
`2`-dimensional subtori of `𝕋^5` with maximum loneliness `< 1/4` (settling the subtorus
formulation of **Bonfioli's Conjecture 6** at `n = 5` with `4`-divisibility of the fifth form and
an exact closed-form loneliness formula), and **unconditional `n ≥ 4` codimension-three
dimension-stabilization across the entire discrete top band `(1/4, 1/2]`** for **Giri & Kravitz's
Subtorus Codimension Problem** (Giri & Kravitz, *Math. Proc. Cambridge Philos. Soc.* 180(2), 2026,
343–361, Theorems 1.3–1.4, Conjecture 1.5 & Problem 1.6; restated as Conjecture 1.1 in
Trakulthongchai, `arXiv:2611.38398v1`, Nov 2026).

## Mathematical Context and Prior Literature

For a closed subset `U ⊆ 𝕋^n = (ℝ/ℤ)^n`, let
`D(U) = inf_{x ∈ U} max_{1 ≤ j ≤ n} |{x_j} - 1/2|` (`subtorusCenterDist U`) denote its `L^∞`
distance to `(1/2, …, 1/2)`, and `ML(U) = sup_{x ∈ U} min_{1 ≤ j ≤ n} ‖x_j‖_{ℝ/ℤ}`
(`subtorusMaxLoneliness U`) denote its maximum simultaneous loneliness, related on compact subtori
by `D(U) = 1/2 - ML(U)` (`subtorusCenterDist_eq_half_sub_maxLoneliness`). A connected
`k`-dimensional subtorus `U ⊆ 𝕋^n` is *proper* (`IsProperSubtorus U`, also called
*coordinate-free* when `k ≥ 1`) if it is not contained in any single coordinate hyperplane
`x_j ≡ 0 (mod 1)`. The `k`-th order Lonely Runner spectrum is
`S_k(𝕋^n) = {D(U) : U ⊆ 𝕋^n is a proper k-dimensional connected subtorus}`.

In the classical case `k = 1`, `S_1(𝕋^n)` is the `n`-runner view-obstruction spectrum, and the
Wills–Goddyn Lonely Runner Conjecture asserts `S_1(𝕋^n) ⊆ [0, 1/2 - 1/(n + 1)]`. Giri & Kravitz
(2026, Theorems 1.3–1.4) proved `acc(S_k(𝕋^n)) ⊆ S_{k + 1}(𝕋^n)` and
`S_1(𝕋^{n - 1}) ⊆ acc(S_1(𝕋^n)) ⊆ S_2(𝕋^n)`, posing:

* **Giri & Kravitz Problem 1.6 / Trakulthongchai Conjecture 1.1**: Does `S_k(𝕋^n) = S_{k + 1}(𝕋^{n + 1})`
  hold for all `1 ≤ k ≤ n` (equivalently, does `S_{n - d}(𝕋^n)` depend only on the codimension
  `d = n - k`), which in particular implies Giri & Kravitz Conjecture 1.5
  (`acc(S_1(𝕋^n)) = S_1(𝕋^{n - 1})`)?

Prior literature and boundaries:

* **Codimension `d = 1` and `d = 2` (prior work, settled)**: `d = 1` was settled by Giri & Kravitz
  (2026, `S_{n - 1}(𝕋^n) = {0} ∪ {1 / (4s + 2) : s ≥ 1}`), and `d = 2` was settled across all
  `n ≥ 3` by Yi, Gill, Kim & Bu (`arXiv:2610.40694v3`, Dec 2026, Theorem 1.8 / Theorem 12.1 /
  Corollary 12.3: `S_{n - 2}(𝕋^n) = S_1(𝕋^3)`).
* **Codimension `d = 3` for `ML < 3/13` (`D > 7/26`, prior work by Yi–Gill–Kim–Bu)**:
  In `arXiv:2610.40694v3`, Theorem 1.7 / Theorem 11.7 classified `2`-dimensional coordinate-free
  subtori of `𝕋^5` with `ML < 2/9` (`D > 5/18`) via covolume enumeration (`g5enum2`,
  `65,989,492,206` vectors), and **Supplement B, Theorem B1.1(2) (pp. 138–141)** extended the
  classification across `n = d + 3 ≥ 4` in the range `ML(S) < 3/13` (`D(S) > 7/26`) to
  `T_u × 𝕋^{d - 1}` for seven quadruples `u` (`ML(u) ∈ {1/5, 2/9, 5/22}`) together with
  `P × 𝕋^{d - 2}` (`d ≥ 2`, `ML(P) = 2/9`, `D(P) = 5/18`,
  `P = {(y, 4y, x, x - y, x - 2y) : x, y ∈ 𝕋} ⊆ 𝕋^5`) via collision-sum enumeration
  (`higher_tori.py`, `560` rank-`3` sums of `P`). Thus
  `S_{n - 3}(𝕋^n) ∩ (7/26, 1/2] = S_1(𝕋^4) ∩ (7/26, 1/2]` was previously known.
* **`B_2` Root-Torus Extensions on `𝕋^5` (Bonfioli, Section 7, Conjecture 6)**:
  V. Bonfioli (*Critical two-dimensional subtori of the torus: root systems, repeat lines, and
  torsion points*, `doi:10.5281/zenodo.24357912`, Nov 2026, Section 7, Conjecture 6) conjectured
  from bounded-box searches that any list `ℱ` of `n` integer forms in `d ≥ 3` proportionality
  classes with `M(ℱ) < 1 / (n - 1)` reduces to one of the root tori `A_2, B_2, G_2` (`n = 3, 4, 6`)
  or one of these with a single further nonzero form adjoined (`n = 4, 5, 7`). (Literally over
  `GL_2(ℤ)` on non-saturated form lists, composing `ℱ_{B_2}` with `diag(2, 1)` gives
  `((2, 0), (0, 1), (2, 1), (2, 2), (8, -4))` with `d = 5`, `M = 5/21 < 1/4`, and only two primitive
  forms; passing to the generated connected subtorus `U ⊆ 𝕋^5` — equivalently `GL_2(ℚ)`
  reparametrization to a saturated `ℤ`-basis — gives the natural geometric formulation settled at
  `n = 5` below.)
* **Obstructions in `3/13 ≤ ML < 1/4` (`1/4 < D ≤ 7/26`)**:
  1. Infinitely many `1`-dimensional quadruples `T_{(1, 2, 3, 4k)}` (`ML = k / (4k + 1) → 1/4`)
     and `T_{V(x, y)}` (`ML = m / (4m + 2) → 1/4`) accumulate toward `1/4`, preventing finite
     covolume or collision-sum enumeration from reaching `1/4`.
  2. Unlike `n ≥ 6` (where every proper no-free-coordinate `(n - 3)`-subtorus has `ML ≥ 1/4`), at
     `n = 5` **infinitely many** genuinely `2`-dimensional proper no-free-coordinate subtori
     `U_{a, b}` accumulate to `1/4` from below, while Remark 13.7 of Yi–Gill–Kim–Bu shows that
     disconnected `2`-dimensional closed subgroups of `𝕋^5` can even take non-four-runner values
     such as `D = 2/7 ∈ (1/4, 7/26]` (`ML = 3/14`).

Because `S_{n - 2}(𝕋^n) ⊆ [0, 1/4]` (`codim_le_two_loneliness_ge_quarter`) and
`acc(S_{n - 3}(𝕋^n)) ⊆ S_{n - 2}(𝕋^n)`, `(1/4, 1/2]` is the full discrete top band of
`S_{n - 3}(𝕋^n)` above its first accumulation ceiling `1/4`. This package completely resolves
`(1/4, 1/2]` across **all dimensions `n ≥ 4`** with zero external computer enumeration.

## Main Verified Results

1. **Sharp Codimension-Three No-Free-Coordinate Threshold for `n ≥ 6` and Two-Sided Sharpness
   (`no_free_coord_codim_three_loneliness_ge_quarter`,
   `exists_no_free_coord_codim_three_eq_quarter`, `no_free_coord_five_subtorus_eq_two_ninths`,
   `codim_three_spectrum_stabilizes_above_quarter`)**:
   * For every `n ≥ 6` and every proper `(n - 3)`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^n`
     without a free coordinate, `ML(U) ≥ 1/4` (`D(U) ≤ 1/4`), attained for every `n ≥ 6` by
     `T_{(1, 2, 3)} × H_{(1, …, 1)}`.
   * At `n = 5`, `U₅ = {(X, Y, X + Y, X + 2Y, 4Y)} ⊆ (ℝ/ℤ)^5` (a signed coordinate permutation of
     `P`) is proper with no free coordinate and achieves `ML(U₅) = 2/9 < 1/4`, `D(U₅) = 5/18 > 1/4`
     (certified by an `8`-branch hyperplane cover over `ℝ` and rational witness
     `(X, Y) = (2/9, 5/9)`).
   * Consequently, `∀ n ≥ 5, S_{n - 3}(𝕋^n) ∩ (1/4, 1/2] = S_2(𝕋^5) ∩ (1/4, 1/2]`.
2. **Sharp One-Shifted Three-Runner Theorem at Threshold `1/4`
   (`one_shifted_three_runner_quarter`, `one_shifted_three_runner_rat` in
   `OneShiftedThreeRunners.lean`)**:
   For coprime positive integers `v_0, v_1, v_2 ≥ 1` (`Nat.gcd (Nat.gcd v_0 v_1) v_2 = 1`) and any
   real shift `θ ∈ ℝ`, there exists `t ∈ ℝ` satisfying
   `distInt (v_0 t) ≥ 1/4`, `distInt (v_1 t) ≥ 1/4`, and `distInt (v_2 t + θ) ≥ 1/4`
   **if and only if** `(v_0, v_1, v_2, θ)` does not belong to the exceptional locus
   `v_2 = 1`, `{v_0, v_1} = {1, 4m}` (`m ≥ 1`), and `distInt (θ - 1/2) < 1 / (16m)`.
3. **Exact Closed-Form Loneliness of the Infinite `B_2`-Extension Family `U_{a, b} ⊆ 𝕋^5`
   (`subtorusMaxLoneliness_b2ExtSubtorus`, `subtorusCenterDist_b2ExtSubtorus_mem_four` in
   `OneShiftedThreeRunners.lean` & `TopBandStabilization.lean`)**:
   For every `(a, b) ∈ ℤ^2 \ {(0, 0)}`, let
   `U_{a, b} = {(X, Y, X + Y, X + 2Y, 4(a X + b Y))} + ℤ^5` (`b2ExtSubtorus a b`) and
   `s(a, b) = max(|3a - 2b|, |3a - b|, |a + b|, |2b - a|) ≥ 2` (`b2ExtIndex a b`). Then:
   `ML(U_{a, b}) = s(a, b) / (4 s(a, b) + 1) = ML(T_{(1, 2, 3, 4 s(a, b))})`
   and `D(U_{a, b}) = (2 s(a, b) + 1) / (8 s(a, b) + 2) ∈ S_1(𝕋^4)`.
4. **Complete Classification of `2`-Dimensional Subtori of `𝕋^5` Below `1/4` — Settling the
   Subtorus Formulation of Bonfioli's Conjecture 6 at `n = 5` (`fiveFormDichotomy_all` in
   `FiveTorusStabilization.lean`; `fiveForm_loneliness_ge_quarter_or_b2Ext`,
   `five_no_free_coord_below_quarter_eq_b2Ext` in `TopBandStabilization.lean`)**:
   Every proper no-free-coordinate `2`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^5` with
   `ML(U) < 1/4` is a signed coordinate permutation (`IsSignedCoordPerm`) of `b2ExtSubtorus a b`
   for some `(a, b) ∈ ℤ^2 \ {(0, 0)}`. In particular, in a saturated generator basis of `U`, the
   fifth linear form adjoined to `ℱ_{B_2}` is unconditionally divisible by `4` across the entire
   `< 1/4` regime, and the set of sub-quarter maximum loneliness values achieved by genuinely
   `2`-dimensional no-free-coordinate subtori of `𝕋^5` is exactly `{k / (4k + 1) : k ≥ 2}`.
5. **Full `n ≥ 4` Top-Band Dimension-Stabilization of Codimension-Three Lonely Runner Spectra
   (`five_subtorus_spectrum_above_quarter_eq_four`,
   `codim_three_spectrum_stabilizes_above_quarter_from_four` in `TopBandStabilization.lean`;
   `FiveTorusSpectrumStabilizationAboveQuarter`, `FullCodimensionThreeTopBandStabilization` in
   `Questions.lean`)**:
   Because every `U_{a, b}` has `D(U_{a, b}) ∈ S_1(𝕋^4)` and every free-coordinate `2`-dimensional
   subtorus of `𝕋^5` projects to a proper `1`-dimensional subtorus of `𝕋^4`,
   `S_2(𝕋^5) ∩ (1/4, 1/2] = S_1(𝕋^4) ∩ (1/4, 1/2]`. Combining with `n ≥ 5` stabilization yields
   unconditionally:
   `∀ n ≥ 4, S_{n - 3}(𝕋^n) ∩ (1/4, 1/2] = S_1(𝕋^4) ∩ (1/4, 1/2]`.

## Proof Architecture

### Part I: `n ≥ 6` Collapse (`CodimensionThreeCollapse.lean`)

Representing a proper no-free-coordinate `(n - 3)`-dimensional subtorus `U ⊆ (ℝ/ℤ)^n` (`n ≥ 6`) as
`charSubtorus C = {x ∈ ℝ^n : C x ∈ ℤ^3}` for a surjective `C : Fin 3 → Fin n → ℤ` with no zero
column and no unit vector `e_j` in its `ℚ`-row span:

* **Basis-aligned projection dichotomy (`dichotomy_along_basis`)**: Along any `ℤ`-basis `bM` of
  `ℤ^3`, projecting `m` columns onto rows `1, 2` either produces a `≥ 1/4` point by
  `codim_le_two_loneliness_ge_quarter` or isolates a column via a functional `lam` vanishing on
  `bM 0`. This immediately eliminates imprimitive columns (`|g| ≥ 2`), `ℚ`-proportional columns,
  and (for `n ≥ 6`, where `m = n - 2 ≥ 4` leaves `≥ 2` columns in `ker lamp ∩ ker lamm`) any pair
  of columns congruent modulo `2`.
* **Distinct nonzero `(ℤ/2ℤ)^3` columns (`n = 6, 7`)**: At `n = 7`, `(1/2, …, 1/2)` lies in
  `charSubtorus C`. At `n = 6` (`exists_zmod4_kernel_of_six_distinct_mod2`), inverting a `3 × 3`
  mod-`2` basis `B` over `ℤ/4ℤ` (`B⁻¹ = (det B) • adj B`) and choosing `u : Fin 3 → ZMod 4` with one
  entry `2` and two entries in `{1, 3}` ensures all `3` coordinates of `R u` are nonzero modulo `4`
  (`1, 2, or 3` in `ZMod 4`), giving a `4`-torsion kernel point with all `6` coordinates in
  `{1/4, 1/2, 3/4}`.

### Part II: `n = 5` Sub-Quarter Classification and `n = 5 → n = 4` Stabilization

At `n = 5`, two new phenomena arise and are resolved completely:

1. **Five distinct nonzero `(ℤ/2ℤ)^3` columns (`exists_zmod4_kernel_of_five_distinct_mod2` in
   `TopBandStabilization.lean`)**:
   Omitting `2` nonzero vectors from `(ℤ/2ℤ)^3 \ {0}` leaves `5 > 3` vectors, which still contain a
   `3 × 3` basis `B` with `det B ≡ 1 (mod 2)` (`exists_det_one_of_omitted_pair`). After inverting
   `B` over `ℤ/4ℤ`, the `2` remaining columns have distinct mod-`2` reductions of Hamming weight
   `≥ 2`, so at least one has weight `2` (`exists_pivot_two_v4`). Assigning weight `2` or `{1, 3}`
   makes all `3` coordinates of `R u` nonzero modulo `4`, yielding `ML(charSubtorus C) ≥ 1/4`.
2. **Mod-`2` collision reduction to the `5`-form family (`exists_quarter_or_b2Ext_of_five_charMatrix`
   in `TopBandStabilization.lean`)**:
   When `j₁ ≠ j₂` satisfy `C · j₁ ≡ C · j₂ (mod 2)` (`m = 3` remaining columns) and neither
   diagonal lift immediately achieves `≥ 1/4`, the isolating functionals `lamp` and `lamm` isolate
   distinct remaining columns (`ip ≠ im`, else `lamp - lamm` would violate `hnot_unit`), leaving a
   unique fifth column `iq` and transforming `charSubtorus C` by a coordinate permutation into
   `fiveFormSubtorus α β cu cw = {((w - u)/2, (w + u)/2, α u, β w, c_u u + c_w w)} + ℤ^5` with
   `α, β ∈ ℚ \ {0}` and `(c_u, c_w) ∈ ℚ^2 \ {(0, 0)}`.
3. **One-shifted three-runner engine and master `5`-form dichotomy (`OneShiftedThreeRunners.lean`,
   `FiveTorusStabilization.lean`)**:
   On each diamond-box boundary segment `(w - u)/2 = ±1/4` or `(w + u)/2 = ±1/4` (`w = u ± 1/2` or
   `w = -u ± 1/2`), three of the five forms become `1`-variable runners `(α u, β u + θ_1,
   (c_u ± c_w) u + θ_2)` while the other diamond coordinate ranges over an interval of length `1/2`
   covering `[1/4, 3/4] (mod 1)`. Whenever one shift is `0` or `1/2 (mod 1)` (at half-integer hits
   of `(α, β)`), `one_shifted_three_runner_rat` forces a `≥ 1/4` point unless the triple falls into
   the `{1, 1, 4m}` obstruction window around `1/2 (mod 1)`.
   * **Case A (`2 ∤ den(α)` or `2 ∤ den(β)`)**: Parity placement of `u` or `w` at `1/2` makes both
     shifts half-integral unless `(|α|, |β|) = (1, 1)` (the `B_2` root torus on the first four
     coordinates); testing both `w = u + 1/2` and `w = -u + 1/2` against the `{1, 1, 4m}`
     obstruction forces `c_u ± c_w ∈ 2ℤ` with `c_u + c_w ≡ c_u - c_w (mod 4)`, i.e.
     `(c_u, c_w) = (2(a - b), 2(a + b))` (`F1`, `b2ExtSubtorus a b`).
   * **Case B (`v_2(den(α)) ≠ v_2(den(β))`)**: Scaling the higher `2`-adic denominator to an odd
     half-integer forces the `{1, 1, 4m}` ratio lock `(1/2, 1/4)` (`F2`), `(1/2, 2)` (`F3a`), or
     `(1/4, 2)` (`F3b`), each of which transforms into `b2ExtSubtorus a b` via explicit `GL_2(ℚ)`
     reparametrizations whenever both boundary segments are obstructed.
   * **Case C (`v_2(den(α)) = v_2(den(β)) ≥ 1`)**: Equal `2`-adic scaling puts `u, w ∈ [1/4, 3/4]`
     simultaneously at odd multiples of `1/2`, forcing `(1/2, 1/2)` (`F4`) or `(1/4, 3/4)` and
     preventing simultaneous obstruction across the `4` diamond segments (closed at `2`-adic level
     `e = 2` by the finite half-integer certificate `boxAllOk_true` + `a2b2Mod8Ok_true` via pure
     `Bool` evaluation and kernel `decide`).
4. **Exact closed-form `ML(U_{a, b}) = s(a, b) / (4 s(a, b) + 1)` (`OneShiftedThreeRunners.lean`)**:
   Evaluating `U_{a, b}` along the `1`-dimensional slice `(X, Y) = (t, -3t)` embeds
   `T_{(1, 2, 3, 4(3b - a))} ⊆ U_{a, b}` (and its `4` `B_2` Weyl-group symmetries realizing the `4`
   branches of `s(a, b)`), giving `ML(U_{a, b}) ≥ s(a, b) / (4 s(a, b) + 1)`. Conversely, on the
   fundamental `B_2` simplex `(x, y) ∈ [0, 1)^2` with first four forms `≥ s / (4s + 1)`, the four
   connected chambers (`C_1, C_2, C_3, C_4`) each have diameter small enough that `4(a x + b y)` is
   strictly trapped inside a single open integer interval `(k - 1 + s/(4s + 1), k - s/(4s + 1))`
   except at a boundary corner where one of the first four forms equals `s / (4s + 1)`, proving the
   matching upper bound `ML(U_{a, b}) ≤ s(a, b) / (4 s(a, b) + 1)`.

## Module Layout

| File | Contents |
| --- | --- |
| `ThreeRunners.lean` | Torus distance arithmetic, `lonely_runner_two_nat`, `lonely_runner_three_nat`, and `lonely_runner_le_three_distinct_abs` (`≤ 3` distinct nonzero `natAbs` speeds achieve loneliness `≥ 1 / 4`) |
| `SubtorusSpectra.lean` | Higher-dimensional subtorus spectra `lonelyRunnerSpectrum k n`, compactness attainment, `D(U) = 1 / 2 - ML(U)`, Smith normal form character duality, rational maximum-slope coalescing (`codim_le_two_coalescing`), and `codim_le_two_loneliness_ge_quarter` |
| `CodimensionThreeCollapse.lean` | Basis-aligned projection dichotomy (`dichotomy_along_basis`), `n = 6, 7` `(ℤ/2ℤ)^3` / `(ℤ/4ℤ)^3` kernel construction, `no_free_coord_codim_three_loneliness_ge_quarter`, two-sided sharpness certificates, free-coordinate splitting, and `n ≥ 5` stabilization |
| `OneShiftedThreeRunners.lean` | `b2ExtSubtorus a b` & `b2ExtIndex a b`, exact closed-form `subtorusMaxLoneliness_b2ExtSubtorus` (`ML(U_{a, b}) = s / (4s + 1)`), and sharp one-shifted three-runner theorem (`one_shifted_three_runner_quarter`, `one_shifted_three_runner_rat`) |
| `FiveTorusStabilization.lean` | Signed coordinate permutation invariance (`IsSignedCoordPerm`), `B_2`-extension equivalences (`F1, F2, F3a, F3b, F4`), diamond-box segment reductions, and master rational five-form dichotomy (`fiveFormDichotomy_all`) |
| `TopBandStabilization.lean` | `n = 5` `5`-column `(ℤ/4ℤ)^3` kernel (`exists_zmod4_kernel_of_five_distinct_mod2`), `n = 5` sub-quarter classification (`five_no_free_coord_below_quarter_eq_b2Ext`), `five_subtorus_spectrum_above_quarter_eq_four`, and `codim_three_spectrum_stabilizes_above_quarter_from_four` |
| `Questions.lean` | Top-level settled summary propositions (`Theorems 1–5`) and open frontier conjectures (`CodimensionThreeSubtorusSpectrumConjecture`, `GiriKravitzSubtorusCodimensionConjecture`) |

## References

* V. Giri and N. Kravitz (2026), *The structure of Lonely Runner spectra*, Mathematical Proceedings
  of the Cambridge Philosophical Society 180(2), 343–361
  (https://doi.org/10.1017/s0305004125101497; preprint `arXiv:2304.01462`), Theorems 1.3–1.4,
  Conjecture 1.5, and Problem 1.6.
* T. Trakulthongchai (2026), *Arithmetic structure of Lonely Runner spectra*, `arXiv:2611.38398v1`
  (https://arxiv.org/abs/2611.38398; https://doi.org/10.48550/arxiv.2611.38398), Conjecture 1.1.
* V. Jain and N. Kravitz (2026), *Relative Lonely Runner spectra*, Combinatorial Theory 6(1)
  (https://doi.org/10.5070/c66165688; preprint `arXiv:2411.12684`), Theorem 1.3.
* H. Yi, K. Gill, R. Kim, and B. Bu (2026), *Barely lonely runners: four to seven speeds and short
  odd relations*, `arXiv:2610.40694v3` (https://arxiv.org/abs/2610.40694;
  https://doi.org/10.48550/arxiv.2610.40694), Theorem 1.7 / 11.7, Theorem 1.8 / 12.1 / Corollary
  12.3, Remark 13.7, and Supplement B Theorem B1.1 (pp. 138–141).
* V. Bonfioli (2026), *Critical two-dimensional subtori of the torus: root systems, repeat lines,
  and torsion points*, Zenodo (https://doi.org/10.5281/zenodo.24357912;
  https://github.com/ElVec1o/lonely-runner-root-torus), Section 7, Conjecture 6.
* F. Cordella (2026), *Odd denominators in the Lonely Runner spectrum for six speeds*,
  `arXiv:2609.03444v2` (https://arxiv.org/abs/2609.03444), Theorem 3.8.
* S. Schubr (2026), *Lonely runners on a prescribed time interval: a uniform local gap, the exact
  three-runner law and the shifted three-runner spectrum*, Zenodo
  (https://doi.org/10.5281/zenodo.24690918).
* J. M. Wills (1967), *Zwei Sätze über inhomogene diophantische Approximation von
  Irrationalzahlen*, Monatshefte für Mathematik 71, 263–269; W. Bienia, L. Goddyn, P. Gvozdjak,
  A. Sebő, and M. Tarsi (1998), *Flows, view obstructions, and the lonely runner problem*,
  J. Combin. Theory Ser. B 72, 1–9.
