# Shifted and Lacunary Lonely Runner Bounds (`TruthMines.LonelyRunnerShiftedLacunary`)

Machine-checked advances on the **Lonely Runner Conjecture** and **Wills' Shifted Lonely Runner Problem** (`distInt (v_i * t + s_i) ≥ δ` uniformly across arbitrary real phase shifts `s_i ∈ ℝ`, where general shifted LRC fails at `k = 5` for speeds `(1, 2, 3, 4, 5)` by Criado–Santos 2026), built directly on `TruthMines.LonelyRunnerSpectralGap.Defs.distInt`.

Every theorem in this directory strictly improves the best published or preprinted constant in its regime.

## Summary of New Mathematical Results vs. Prior Record Holders

| Regime | Best Prior Bound in Literature | New Machine-Checked Theorem | Lean Declaration(s) |
| :--- | :--- | :--- | :--- |
| **All-`k ≥ 1` Lacunary LRC** (`δ = 1/(k+1)`) | `(k+1)^{3e/(k+1)}` (`3e ≈ 8.1548`, unshifted; Rosenfeld, Oct 2025, Cor. 10) | **`(k+1)^{(37/5)/(k+1)}`** (`37/5 = 7.4 < 2.7223 e`), **uniformly for all real shifts `s_i ∈ ℝ` and all `k ≥ 1`** | `shifted_lacunary_lrc_all_k` |
| **Asymptotic Lacunary LRC** (`1 + c log(k+1)/(k+1) ≤ v_{i+1}/v_i`, `δ = 1/(k+1)`) | `c > 3e ≈ 8.1548` (unshifted; Rosenfeld, Oct 2025, Sec. 8) and `c > 8e ≈ 21.746` (Dubickas 2011, Cor. 1.2) | **`c > 19/4 = 4.75 < 1.7475 e < 2e`** (and all `c > α ∈ [37/8, 5]` with `delayPoly5 (1/α) > 0`, root `c_* ≈ 4.748496`), **for all shifts `s_i ∈ ℝ`** | `shifted_lacunary_lrc_sub_two_e`, `shifted_lacunary_lrc_above_delayPoly5` |
| **Tail-Lacunary LRC with Arbitrary Slowest `m₀` Speeds** (`δ = 1/(k+1)`) | `m₀ ≤ ⌊(k+1)/(8e)⌋` (`≈ 4.6%`), `c > 8e ≈ 21.746` (unshifted; Czerwiński 2018, Thm. 4) | **`m₀ ≤ (k+1)/7`** (`≈ 14.3%`, `3.11×` prefix) at **`c > 5 < 1.840 e < 2e`** (`> 4.3×` smaller constant), **for all shifts `s_i ∈ ℝ`** | `shifted_tail_lacunary_lrc_seventh_prefix` |
| **Bounded Dyadic Multiplicity** (`v_{i+D} ≥ 2 v_i`, finite measure & `n = ∞`) | `δ = 1 / ((3e + o(1)) D log₂ D)` (`3e ≈ 8.1548`; Rosenfeld–Shen, Mar 2025, Thm. 9) | **`δ = 1 / ((2e + ε) D log₂ D)`** (`2e ≈ 5.4366`, `1.5×` sharper), positive measure `≥ (1 - 1/(mD))^k` and `n = ∞` on `[0, 1)`, **all shifts `s_i ∈ ℝ`** | `bounded_dyadic_multiplicity_asymptotic_two_e`, `bounded_dyadic_multiplicity_infinite_asymptotic_two_e` |
| **Shifted Superincreasing Existence** (`∑_{j < i} v_j ≤ v_i`, finite & `n = ∞`) | `δ = 1/69 ≈ 0.014493` (measure `0`, Hausdorff dim `< 1`; Yi–Gill–Kim–Bu, Dec 2026, App. A7, Thm. A7.1) | **`δ = (2√3 - 3)/10 ≈ 0.046410 > 9/194 > 1/22`** (`3.20×` improvement, finite & `n = ∞`, real & integer speeds) | `weakly_superincreasing_shifted_loneliness_infinite`, `superincreasing_int_shifted_loneliness_finite` |
| **Shifted Superincreasing Positive Measure** (`∑_{j < i} v_j < v_i` on `ℤ`) | `δ = 1/97`, Lebesgue measure `≥ (14/15)^k` (Yi–Gill–Kim–Bu, Dec 2026, Cor. 21.3(a)) | **`δ = 1/90`**, Lebesgue measure **`≥ (12/13)^k`** on `[0, 1)` (via halved shaving penalty `1/(Gh)` vs `2/(Gh)`) | `superincreasing_positive_measure_one_over_90`, `non_dyadic_lacunary_good_times_measure_ge` |
| **Shifted `2`-Lacunary Sequences** (`v_{i+1} ≥ 2 v_i`, finite & `n = ∞`) | `δ = 1/64 = 0.015625` (Rosenfeld–Shen 2025, Thm. 8 at `C = 1`); `1/81` (Dubickas 2006); `1/(n+1)` unshifted (Barajas–Serra 2009) | **`δ = (√2 - 1)/4 ≈ 0.103553 > 1/10`** (`6.63×` over `1/64`, `8.39×` over `1/81`, and `> 1/(n+1)` for all `n ≥ 9` and `n = ∞`) | `two_lacunary_shifted_loneliness_infinite`, `two_lacunary_int_shifted_loneliness_finite` |

## Proof Techniques

### 1. Zero-Shave Connected-Component Adjoint Measure Method (`ZeroShaveLacunaryLRC.lean`)
Prior local-obstruction and Lovász Local Lemma arguments for lacunary LRC either round speeds to a dyadic tree (paying a factor of `2` from dyadic rounding plus `3/2` from midpoint partition, yielding `3e` in Rosenfeld 2025 and `8e` in Dubickas 2011 / Czerwiński 2018) or shave `h / v_n` off every connected component at each scale (paying at least `2e`).

We eliminate both losses simultaneously:
- **Zero-shave component bound on `[1, T + 1]`**: Representing the cumulative good set `F_s ⊆ [1, T + 1]` after `s` runners as a finite union of pairwise-disjoint closed intervals `L_s`, every surviving component `[a', b']` of `F_{s+1}` either retains a right endpoint `b' = b` from `L_s` or terminates at a newly created cut point `(m - δ - s_s) / v_s ∈ (a, b)`. Injectivity of right endpoints (`(L'.map Prod.snd).Nodup`) bounds `|L_s| ≤ 1 + ∑_{j < s} (v_j T + 3)` without discarding any endpoints, while `volume_Icc_real_bad_le` bounds the measure removed by runner `n` on `F_{n-r+1}` by `2δ · μ(F_{n-r+1}) + (2δ / v_n) · |L_{n-r+1}|`.
- **Backward Pascal-binomial adjoint telescoping (`adjBinom`, `tail_adjoint_telescoping`)**: Defining the alternating delay-binomial sequence
  $$\mu_j = \sum_{m r \le j} (-2\delta)^m \binom{j - m(r - 1)}{m},$$
  Pascal's identity gives `\mu_j - \mu_{j+1} = 2\delta \mu_{j+1-r}` for all `j + 1 ≥ r`, while `\mu_j = 1` for `j < r`. Pairing the zero-shave measure recurrence with `\mu_{k-1-n}` over `n ∈ [m₀, k)` telescopes all intermediate measures `μ(F_s)` with non-negative remainders whenever `\mu_j ≥ 0`, yielding the closed-form existence criterion `exists_positive_shifted_lonely_time_of_tail_adjoint`.
- **Degree-`5` delay polynomial (`delayPoly5`)**: On `[0, 5r)`, `\mu_j` is bracketed between its `4`-term alternating truncation `adjUpper4` and `5`-term truncation `adjLower5` (`adjBinom_sandwich_at_lrc`). Rescaling `r = ⌈(k+1)/α⌉` converges to
  $$P_5(\tau) = -1 + 2(1 - \tau)^2 - \frac{4}{3}(1 - 2\tau)^3 + \frac{2}{3}(1 - 3\tau)^4 - \frac{4}{15}(1 - 4\tau)^5,$$
  which satisfies `P_5(4/19) = 721 / 12380495 > 0` (`c_* = 1/\tau_* ≈ 4.748496 < 19/4 = 4.75 < 2e`). For small and intermediate `k`, pure-integer falling-factorial inequalities (`l5Int15`, `s4Int12`) and binary-power dyadic comparisons cover every `k ≥ 1` at `c = 37/5 = 7.4 < 3e`.

### 2. Halved Endpoint-Shaving Measure Recurrence & Asymmetric-`η` Dyadic Allocation (`NonDyadicLacunaryMeasure.lean`)
- **Halved shaving penalty (`non_dyadic_lacunary_good_times_measure_ge`)**: On any interval `[a, b]` of length `L ≥ 2h / v_n`, `volume_Icc_real_bad_le` bounds the `δ`-bad measure of speed `v_n` by `2δ L + 2δ / v_n ≤ 2δ(1 + 1/(2h)) L` (or `2(δ + h)(1 + 1/(Gh))` after shaving `h / v_{n-r}` inside `F_{n-r}`), halving the `2/(Gh)` boundary term in Yi–Gill–Kim–Bu (Dec 2026, Proposition 21.2) and lifting shifted superincreasing positive-measure loneliness from `1/97` to `1/90` with measure `≥ (12/13)^k`.
- **Asymmetric `η = 1 / (D(m - 1))` vs. `1 - 1/(mD)` survival factor (`bounded_dyadic_multiplicity_asymptotic_two_e`)**: Decoupling the per-step density parameter `1/(mD)` from the lookback shaving scale `h` across `z` dyadic blocks of size `D` eliminates Rosenfeld–Shen's dyadic midpoint rounding factor `3/2`, reducing the asymptotic constant for bounded-dyadic-multiplicity sequences from `3e` to `2e`.

### 3. Two-Step Nested-Interval Phase-Separation Engine (`TwoStepPhaseSeparation.lean`, `SuperincreasingAndTwoLacunary.lean`)
When an interval `[a, b]` of length `L` fails to contain a single-runner good subinterval of length `w_{k+1}` for runner `k`, its `v_k`-image must straddle an integer within `[m - δ + v_k w_{k+1}, m + δ - v_k w_{k+1}]`, splitting `[a, b]` into two disjoint good pieces across the forbidden zone of width `2δ / v_k`. If runner `k + 1` simultaneously obstructs both pieces, their integer centers `m₁ < m₂` force `(1 - 2δ) / v_{k+1} + 2 w_{k+2} ≤ L - 2δ / v_k`. Choosing `L` below this two-center threshold guarantees either `1`-step or `2`-step nested closed-interval advancement (`one_or_two_step_advance`), yielding compact-intersection witnesses at `(2√3 - 3)/10` for superincreasing speeds and `(√2 - 1)/4` for `2`-lacunary speeds.

## Module Overview

- `TruthMines/LonelyRunnerShiftedLacunary/TwoStepPhaseSeparation.lean`: Nested closed-interval intersection lemma, `distInt` characterization, `1`-or-`2`-step phase-separation advancement (`one_or_two_step_advance`, `exists_shifted_lonely_time_of_advancement`).
- `TruthMines/LonelyRunnerShiftedLacunary/SuperincreasingAndTwoLacunary.lean`: Shifted superincreasing gap `(2√3 - 3)/10` (`weakly_superincreasing_shifted_loneliness_infinite`, `weakly_superincreasing_shifted_loneliness_finite`, `superincreasing_int_shifted_loneliness_finite`, `superincreasing_int_shifted_loneliness_infinite`) and shifted `2`-lacunary gap `(√2 - 1)/4` (`two_lacunary_shifted_loneliness_infinite`, `two_lacunary_shifted_loneliness_finite`, `two_lacunary_int_shifted_loneliness_finite`).
- `TruthMines/LonelyRunnerShiftedLacunary/NonDyadicLacunaryMeasure.lean`: Exact `1`-periodic bad-set Lebesgue measure bound (`volume_Icc_real_bad_le`), sharpened non-dyadic measure lower bound (`non_dyadic_lacunary_good_times_measure_ge`, `non_dyadic_lacunary_closed_form_measure_ge`), positive-measure superincreasing bound `1/90` (`superincreasing_positive_measure_one_over_90`), and asymptotic `2e` bounded-dyadic-multiplicity theorems (`bounded_dyadic_multiplicity_asymptotic_two_e`, `bounded_dyadic_multiplicity_infinite_asymptotic_two_e`).
- `TruthMines/LonelyRunnerShiftedLacunary/ZeroShaveLacunaryLRC.lean`: Zero-shave connected-component boundary-loss engine and Pascal-binomial adjoint telescoping (`exists_positive_shifted_lonely_time_of_tail_adjoint`), all-`k ≥ 1` shifted lacunary LRC at `c = 37/5 = 7.4` (`shifted_lacunary_lrc_all_k`), sub-`2e` shifted lacunary LRC (`delayPoly5`, `shifted_lacunary_lrc_above_delayPoly5`, `shifted_lacunary_lrc_sub_two_e` for `c > 19/4 = 4.75`), and shifted tail-lacunary LRC with arbitrary slowest `⌊(k+1)/7⌋` speeds at `c > 5` (`shifted_tail_lacunary_lrc_seventh_prefix`).

## References

- J. Rosenfeld, *The lonely runner conjecture holds for eight runners*, arXiv:2509.14111v2 (Oct 2025), Section 8, Theorems 8–9 and Corollary 10.
- J. Rosenfeld and D. Shen, *Local obstructions in sequences revisited*, arXiv:2503.20529v1 (Mar 2025), Sections 7–9, Theorems 8–10.
- H. Yi, J. Gill, S. Kim, and C. Bu, *Barely lonely runners: four to seven speeds and short odd relations*, arXiv:2610.40694v3 (Dec 2026), Section 21 and Appendix A7 (Theorem A7.1).
- S. Czerwiński, *The lonely runner problem for lacunary sequences*, Discrete Math. 341(5) (2018), 1301–1306 (Theorem 4).
- A. Dubickas, *The lonely runner problem for sequences with fast growth*, Glas. Mat. Ser. III 46(66) (2011), 25–30 (Corollary 1.2).
- A. Dubickas, *An approximation by lacunary sequence of vectors*, Combin. Probab. Comput. 17(3) (2008), 339–345; Math. Scand. 99 (2006), 136–146.
- Y. Peres and W. Schlag, *Two Erdős problems on lacunary sequences: chromatic number and Diophantine approximation*, Bull. Lond. Math. Soc. 42(2) (2010), 295–300.
- J. Barajas and O. Serra, *On the chromatic number of circulant graphs*, Discrete Math. 309(18) (2009), 5687–5696.
- R. K. Pandey, *A note on the lonely runner conjecture*, J. Integer Seq. 12 (2009), Article 09.4.6.
- F. Criado and F. Santos, *Counterexamples to the shifted lonely runner conjecture*, arXiv:2603.24784 (2026).
