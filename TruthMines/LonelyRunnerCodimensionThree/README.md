# Sharp Codimension-Three No-Free-Coordinate Collapse and Dimension-Stabilization of Lonely Runner Spectra

Lean 4 formalization of higher-dimensional Lonely Runner view-obstruction spectra
`S_k(𝕋^n)` (`lonelyRunnerSpectrum k n`) and unconditional codimension-three dimension-stabilization
results for **Giri & Kravitz's Subtorus Codimension Problem** (Giri & Kravitz, *Math. Proc.
Cambridge Philos. Soc.* 180(2), 2026, 343–361, Problem 1.6 & Conjecture 1.5; restated as
Conjecture 1.1 in Trakulthongchai, `arXiv:2611.38398v1`, Nov 2026).

## Mathematical Context

For a closed subset `U ⊆ 𝕋^n = (ℝ/ℤ)^n`, let
`D(U) = inf_{x ∈ U} max_{1 ≤ j ≤ n} |{x_j} - 1/2|` (`subtorusCenterDist U`) denote its `L^∞`
distance to `(1/2, …, 1/2)`, and `ML(U) = sup_{x ∈ U} min_{1 ≤ j ≤ n} ‖x_j‖_{ℝ/ℤ}`
(`subtorusMaxLoneliness U`) denote its maximum simultaneous loneliness, related on compact subtori
by `D(U) = 1/2 - ML(U)` (`subtorusCenterDist_eq_half_sub_maxLoneliness`). A connected
`k`-dimensional subtorus `U ⊆ 𝕋^n` is *proper* (`IsProperSubtorus U`) if it is not contained in any
single coordinate hyperplane `x_j ≡ 0 (mod 1)`. The `k`-th order Lonely Runner spectrum is
`S_k(𝕋^n) = {D(U) : U ⊆ 𝕋^n is a proper k-dimensional connected subtorus}`.

In the classical case `k = 1`, `S_1(𝕋^n)` is the `n`-runner view-obstruction spectrum, and the
Wills–Goddyn Lonely Runner Conjecture asserts `S_1(𝕋^n) ⊆ [0, 1/2 - 1/(n + 1)]`. Giri & Kravitz
(2026, Theorem 1.1) proved `S_1(𝕋^{n - 1}) ⊆ acc(S_1(𝕋^n)) ⊆ S_2(𝕋^n)` and
`acc(S_k(𝕋^n)) ⊆ S_{k + 1}(𝕋^n)`, posing:

* **Giri & Kravitz Problem 1.6 / Trakulthongchai Conjecture 1.1**: Does `S_k(𝕋^n) = S_{k + 1}(𝕋^{n + 1})`
  hold for all `1 ≤ k ≤ n` (equivalently, does `S_{n - d}(𝕋^n)` depend only on the codimension
  `d = n - k`), which in particular implies Giri & Kravitz Conjecture 1.5
  (`acc(S_1(𝕋^n)) = S_1(𝕋^{n - 1})`)?

Prior to this package, codimension stabilization was known only for `d = 1` (Giri & Kravitz 2026,
`S_{n - 1}(𝕋^n) = {0} ∪ {1 / (4s + 2) : s ≥ 1}`) and `d = 2` (Yi, Gill, Kim & Bu,
`arXiv:2610.40694v3`, Dec 2026, Theorem 1.9 / Theorem 13.1: `S_{n - 2}(𝕋^n) = S_1(𝕋^3)`). In
codimension `d = 3`, Yi–Gill–Kim–Bu (Remark 13.8) showed that their codimension-`2` contact method
fails due to the cyclic-group obstruction `ML = 3/14`, `D = 2/7 ∈ S_2^*(𝕋^5) \ S_2(𝕋^5)`, and
handled only the single low dimension `n = 5` in the narrower range `ML < 2/9` (`D > 5/18`) via an
external computer enumeration (`g5enum2`) over `65,989,492,206` integer vectors (Theorem 12.2).

Notice that because every proper codimension-`≤ 2` subtorus satisfies `ML(U) ≥ 1/4`
(`codim_le_two_loneliness_ge_quarter`, whence `S_{n - 2}(𝕋^n) ⊆ [0, 1/4]`) and
`acc(S_{n - 3}(𝕋^n)) ⊆ S_{n - 2}(𝕋^n)`, the half-open interval `(1/4, 1/2]` is the entire discrete
top band of the codimension-`3` spectrum `S_{n - 3}(𝕋^n)` above its first accumulation ceiling
`1/4`.

## Main Verified Results

1. **Theorem 1 — Sharp Codimension-Three No-Free-Coordinate Threshold
   (`no_free_coord_codim_three_loneliness_ge_quarter`, `Questions.lean`)**:
   For every `n ≥ 6` and every proper `(n - 3)`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^n`
   without a free coordinate (`¬ HasFreeCoordinate U`),
   `1 / 4 ≤ subtorusMaxLoneliness U` and `subtorusCenterDist U ≤ 1 / 4`.
2. **Theorem 2 — Two-Sided Sharpness of Both `1 / 4` and `n ≥ 6`
   (`exists_no_free_coord_codim_three_eq_quarter`, `no_free_coord_five_subtorus_eq_two_ninths`,
   `Questions.lean`)**:
   * **Sharpness of `1 / 4` for all `n ≥ 6`**: For every `n ≥ 6`, the explicit proper
     `(n - 3)`-dimensional subtorus `U_n = T_{(1, 2, 3)} × H_{(1, …, 1)} ⊆ (ℝ/ℤ)^n` has no free
     coordinate and achieves `ML(U_n) = 1 / 4` and `D(U_n) = 1 / 4`.
   * **Sharpness of `n ≥ 6` at `n = 5`**: At `n = 5` (`n - 3 = 2`), the explicit proper
     `2`-dimensional subtorus `U₅ = {(X, Y, X + Y, X + 2Y, 4Y)} ⊆ (ℝ/ℤ)^5` has no free coordinate
     and satisfies `ML(U₅) = 2 / 9 < 1 / 4` and `D(U₅) = 5 / 18 > 1 / 4` (proved directly by an
     `8`-case hyperplane covering certificate over `ℝ` and rational witness `(X, Y) = (4/9, 2/9)`).
3. **Theorem 3 — Unconditional Dimension-Stabilization of `S_{n - 3}(𝕋^n)` Above `1 / 4`
   (`codim_three_hasFreeCoordinate_of_centerDist_gt_quarter`,
   `codim_three_spectrum_stabilizes_above_quarter`, `Questions.lean`)**:
   Every proper `(n - 3)`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^n` (`n ≥ 6`) with
   `D(U) > 1 / 4` (`ML(U) < 1 / 4`) necessarily has a free coordinate and splits off a `𝕋` factor
   preserving `ML` and `D` (`drop_free_coordinate_of_hasFreeCoordinate`). Combined with the upward
   embedding `S_k(𝕋^n) ⊆ S_{k + 1}(𝕋^{n + 1})` (`lonelyRunnerSpectrum_mono_succ`), induction on `n`
   yields unconditional stabilization across all dimensions `n ≥ 5` with zero finite covolume
   enumeration:
   `∀ n ≥ 5, S_{n - 3}(𝕋^n) ∩ (1 / 4, 1 / 2] = S_2(𝕋^5) ∩ (1 / 4, 1 / 2]`.

## Proof Architecture

Let `C ∈ ℤ^{3 × n}` (`n ≥ 6`) be a surjective integer character matrix (`ℤ^n / ker C ≅ ℤ^3`, built
via Smith normal form on saturated submodules in `SubtorusSpectra.lean`) whose kernel subtorus
`U = {x ∈ ℝ^n : C x ∈ ℤ^n}` is proper (no column of `C` is a `ℚ`-linearly isolated coordinate) and
has no free coordinate (every column of `C` is nonzero):

1. **`GL_3(ℤ)` Projection Dichotomy (`gl3_row0_collapse_or_codim_two`)**:
   Whenever a `GL_3(ℤ)` row basis `A` produces `≤ 3` distinct nonzero `|·|` values across row `0`
   of `A C`, the `k ≤ 3` classical Lonely Runner Theorem (`lonely_runner_le_three_distinct_abs` in
   `ThreeRunners.lean`) produces `t ∈ ℝ` with `distInt(t (A C)_{0, j}) ≥ 1/4` for every nonzero
   entry of row `0`, while the remaining zero-row-`0` columns form a proper subtorus of codimension
   `≤ 2`. Applying rational maximum-slope subtorus coalescing (`codim_le_two_coalescing` and
   `codim_le_two_loneliness_ge_quarter` in `SubtorusSpectra.lean`) on those remaining coordinates
   and lifting along `A ∈ GL_3(ℤ)` yields `x ∈ U` with `pointLoneliness x ≥ 1/4`.
2. **`𝔽_2^3` Parity Kernel & `ℤ/4ℤ` `2`-Adic Lift (`exists_zmod4_kernel_of_even_col` and
   `exists_zmod4_kernel_of_six_distinct_mod2`)**:
   Consider the column reductions `c_j mod 2 ∈ 𝔽_2^3`:
   * If two nonzero `𝔽_2^3` classes repeat (`≤ 5` distinct nonzero parity classes among `n ≥ 6`
     columns, or an all-even column appears), choosing a primitive vector `w ∈ ℤ^3` annihilating
     `2` distinct nonzero parity classes mod `2` (or an all-even column plus two parity-paired
     pairs) produces `≥ 3` even entries in `wᵀ C`; if those even entries take `≥ 2` distinct
     values mod `4`, `2 w` already hits both `0` and `2 (mod 4)` on `≥ 3` columns without `1` or
     `3 (mod 4)`, giving `(1/4) w ∈ U/2` with `ML ≥ 1/4` or reducing via `GL_3(ℤ)` completion of
     `w` (`exists_gl3_row0_eq_of_gcd_one`).
   * In the rigid case of `≥ 6` pairwise distinct nonzero `𝔽_2^3` column classes (every column odd),
     three columns form a matrix `B` with `det B` odd (invertible over `ℤ/4ℤ`). Expressing the
     remaining `≥ 3` columns over `ℤ/4ℤ` as `c_r ≡ B u_r (mod 4)` forces all three vectors
     `u_r mod 2` to have Hamming weight `≥ 2`, whence `{u_1, u_2, u_3}` spans `(ℤ/2ℤ)^3` or creates
     a weight-`2` sum mod `2`; solving `Bᵀ z ≡ (2, 2, 2)ᵀ (mod 4)` or lifting the `𝔽_2`-kernel row
     to `ℤ/4ℤ` yields a primitive row `w ∈ ℤ^3` whose pairings `w · c_j` leave at most `3` odd
     values while placing every even value at `2 (mod 4)` (or splitting mod `4`), forcing either an
     immediate `1/2`-torsion witness `ML(U) ≥ 1/4` or `≤ 3` distinct nonzero `|w · c_j|` values and
     triggering the `GL_3(ℤ)` dichotomy!

## Module Layout

| File | Lines | Contents |
| --- | --- | --- |
| `ThreeRunners.lean` | 726 | Torus distance arithmetic, `lonely_runner_two_nat`, `lonely_runner_three_nat`, and `lonely_runner_le_three_distinct_abs` (`≤ 3` distinct nonzero `natAbs` speeds achieve loneliness `≥ 1 / 4`) |
| `SubtorusSpectra.lean` | 1,468 | Higher-dimensional subtorus spectra `lonelyRunnerSpectrum k n`, compactness attainment, `D(U) = 1 / 2 - ML(U)`, Smith normal form character duality, rational maximum-slope coalescing (`codim_le_two_coalescing`), and `codim_le_two_loneliness_ge_quarter` |
| `CodimensionThreeCollapse.lean` | 2,526 | `GL_3(ℤ)` row-extension and projection dichotomy, `𝔽_2^3` / `ℤ/4ℤ` kernel-lifting lemmas, Theorem 1 (`no_free_coord_codim_three_loneliness_ge_quarter`), Theorem 2 (`exists_no_free_coord_codim_three_eq_quarter`, `no_free_coord_five_subtorus_eq_two_ninths`), free-coordinate splitting, and Theorem 3 (`codim_three_spectrum_stabilizes_above_quarter`) |
| `Questions.lean` | 118 | Top-level settled summary propositions and open frontier conjectures (`CodimensionThreeSubtorusSpectrumConjecture`, `GiriKravitzSubtorusCodimensionConjecture`) |

## References

* V. Giri and N. Kravitz (2026), *The structure of Lonely Runner spectra*, Mathematical Proceedings
  of the Cambridge Philosophical Society 180(2), 343–361
  (https://doi.org/10.1017/s0305004125101497; preprint `arXiv:2304.01462`).
* T. Trakulthongchai (2026), *Arithmetic structure of Lonely Runner spectra*, `arXiv:2611.38398v1`
  (https://arxiv.org/abs/2611.38398).
* V. Jain and N. Kravitz (2026), *Relative Lonely Runner spectra*, Combinatorial Theory 6(1)
  (https://doi.org/10.5070/c66165688; preprint `arXiv:2411.12684`).
* H. Yi, K. Gill, R. Kim, and B. Bu (2026), *Barely lonely runners: four to seven speeds and short
  odd relations*, `arXiv:2610.40694v3` (https://arxiv.org/abs/2610.40694), Theorem 1.8 / 12.2,
  Theorem 1.9 / 13.1, and Remark 13.8.
* J. M. Wills (1967), *Zwei Sätze über inhomogene diophantische Approximation von
  Irrationalzahlen*, Monatshefte für Mathematik 71, 263–269; W. Bienia, L. Goddyn, P. Gvozdjak,
  A. Sebő, and M. Tarsi (1998), *Flows, view obstructions, and the lonely runner problem*,
  J. Combin. Theory Ser. B 72, 1–9.
