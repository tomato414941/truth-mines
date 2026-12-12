# Littlewood's Conjecture and the Uniform Littlewood Constant (`TruthMines.LittlewoodConjecture`)

Pure-kernel Lean 4 formalization advancing the upper-bound and Fibonacci-extremal theory of the
**uniform Littlewood constant** (Bandi–Fregoli–Kleinbock, `arXiv:2504.02258`; Schleischitz,
`arXiv:2603.12611`; Moshchevitin, `arXiv:2605.26188v1`; Mirzadeh, `arXiv:2611.17189v1`).

## Mathematical Context

For `(x, y) ∈ ℝ²` and real scale `Q ≥ 1`, let `‖t‖ = min_{k ∈ ℤ} |t - k| = |t - round t|` denote
the distance to the nearest integer, and define the finite-scale uniform Littlewood functional and
uniform Littlewood constant by

$$F_Q(x, y) := Q \min_{1 \le q \le \lfloor Q \rfloor} \|q x\| \cdot \|q y\|, \qquad L(x, y) := \limsup_{Q \to \infty} F_Q(x, y).$$

While Bandi, Fregoli, and Kleinbock (`arXiv:2504.02258`, 2025) proved `L(x, y) = 0` for
Lebesgue-almost every `(x, y)`, Schleischitz (`arXiv:2603.12611`, March 2026) disproved the
uniform Littlewood conjecture (`sup L > 0.005326`), and Moshchevitin (`arXiv:2605.26188v1`, May
2026, Theorem 1) used Fibonacci denominators to construct pairs with

$$L(x, y) \ge \frac{2}{3 + \sqrt{5}} = \frac{3 - \sqrt{5}}{2} \approx 0.38196601.$$

In the opposite direction, the only universal upper bounds recorded in the literature (Mirzadeh,
`arXiv:2611.17189v1`, November 2026, eq. (1.9) and Remark 5.3) were the one-dimensional Dirichlet
estimates

$$F_Q(x, y) \le \frac{Q}{2 (\lfloor Q \rfloor + 1)} < \frac{1}{2}, \qquad L(x, y) \le \frac{1}{2}, \qquad L_d(x_1, \dots, x_d) \le \frac{1}{2^{d - 1}}.$$

## Main Machine-Checked Results

1. **Exact `2 / 5` Global Finite-Scale Supremum (`Q ≥ 2`) and Universal Bound `L(x, y) ≤ 2 / 5`**
   (`SternBrocotAndExactTwoFifthsSupremum.lean`):
   * Constructs the scale-`N` Stern–Brocot Farey bracket `1 ≤ q₁ < q₂ ≤ N` (`N + 1 ≤ q₁ + q₂`,
     `q₂ α₁ + q₁ α₂ = 1`) and proves the determinantal harmonic and arithmetic-mean
     ray-elimination inequalities together with the torus triple sum inequality
     `‖u‖ + ‖v‖ + ‖u + v‖ ≤ 1` (`Definitions.lean`).
   * Combines two-pair (`2 q₁ ≤ N`) and three-pair (`2 q₁ ≥ N + 1`) lattice eliminations to prove
     that for **every** `Q ≥ 2` and **every** `(x, y) ∈ ℝ²`,
     $$F_Q(x, y) \le \frac{2}{5} \cdot \frac{Q}{\lfloor Q \rfloor + 1} < \frac{2}{5}$$
     (`uniformLittlewoodScale_le_two_fifths`, `uniformLittlewoodScale_lt_two_fifths`).
   * Proves global sharpness across `Q ≥ 2`: for `4 ≤ Q < 5`,
     `F_Q(1 / 5, 2 / 5) = (2 / 25) Q → 2 / 5` as `Q → 5⁻`
     (`uniformLittlewoodScale_at_one_fifth_two_fifths`,
     `exists_uniformLittlewoodScale_gt_two_fifths_sub`), while on `1 ≤ Q < 2`,
     `F_Q(x, y) ≤ Q / 4 < 1 / 2` with `F_Q(1 / 2, 1 / 2) = Q / 4`
     (`uniformLittlewoodScale_regime_one_le_lt_two`).
   * Deduces `L(x, y) ≤ 2 / 5` for all `(x, y) ∈ ℝ²` (`uniformLittlewoodConstant_le_two_fifths`),
     so `E_c = {(x, y) : L(x, y) ≥ c} = ∅` for all `c > 2 / 5`
     (`uniformLittlewood_superlevel_empty`), narrowing the global supremum of `L` to
     `[2 / (3 + √5), 2 / 5] ≈ [0.381966, 0.4]`.

2. **Improved Multi-Dimensional Uniform Littlewood Upper Bound (`d ≥ 2`)**
   (`SternBrocotAndExactTwoFifthsSupremum.lean`):
   * For every dimension `d ≥ 2` and every `x ∈ ℝ^d`,
     $$L_d(x_1, \dots, x_d) \le \frac{2}{5 \cdot 2^{d - 2}} < \frac{1}{2^{d - 1}}$$
     (`uniformLittlewoodConstantMulti_le`), improving Mirzadeh's (`arXiv:2611.17189v1`,
     Remark 5.3) bound `2^{-(d - 1)}` by `20%` in every dimension `d ≥ 2`.

3. **Exact Odd-Fibonacci Simultaneous Minimax Law (`∀ r ≥ 1`)**
   (`OddFibonacciMinimaxAndGoldenRatioBound.lean`):
   * Using odd-index Cassini and d'Ocagne identities to telescope interval coverings of
     `[0, 1 / 2]`, proves for every `r ≥ 1`:
     $$\sup_{u \in \mathbb{R}} \min_{1 \le j \le r} F_{2j - 1} \, \|F_{2j - 1} u\| = \frac{F_{2r - 1}}{F_{2r + 1}},$$
     attained at `u = F_{2r - 1} / F_{2r + 1}` (`oddFibMinimax_le`, `oddFibMinimax_attained`),
     with exact geometric convergence identity
     `F_{2r - 1} - (2 / (3 + √5)) F_{2r + 1} = (√5 - 2) (2 / (3 + √5))^{r - 1}`
     (`oddFib_sub_golden_mul_eq`, `oddFib_ratio_bounds`).

4. **Sharp `2 / (3 + √5)` Upper Bound Under Divergent Convergent Ratios**
   (`OddFibonacciMinimaxAndGoldenRatioBound.lean`):
   * Proves the finite-scale small-bracket bound `((⌊Q⌋ + 1) - q₁) min_{1 ≤ q ≤ ⌊Q⌋} ‖q x‖ ‖q y‖ ≤ F_{2r - 1} / F_{2r + 1}` whenever `F_{2r - 1} q₁ ≤ ⌊Q⌋`
     (`OrderedSternBrocotBracket.small_bracket_oddFib_bound`).
   * Proves Farey-bracket denominator localization `q₁ ≤ q_n` whenever `1 ≤ q_n ≤ N < q_{n+1}` and
     `|q_n x - p_n| < 1 / q_{n+1}` (`orderedSternBrocotBracket_q1_le_of_approx`), deducing that
     whenever either `x` or `y` satisfies `HasDivergentConvergentRatios` (in particular, whenever
     the continued-fraction partial quotients of `x` or `y` satisfy `a_n → ∞`),
     $$L(x, y) \le \frac{2}{3 + \sqrt{5}} = \frac{3 - \sqrt{5}}{2}$$
     (`uniformLittlewoodConstant_le_golden_of_divergent`), matching Moshchevitin's lower-bound
     constant.

## Module Layout

* `Definitions.lean` — nearest-integer metric `nearestIntDist`, torus triple sum inequality,
  classical `LittlewoodStatement`, and 2D / `d`-D uniform Littlewood functionals and constants.
* `SternBrocotAndExactTwoFifthsSupremum.lean` — scale-`N` Stern–Brocot bracket, determinantal
  harmonic and AM ray-elimination, sharp `2 / 5` finite-scale supremum (`Q ≥ 2`), universal
  `L(x, y) ≤ 2 / 5`, and `d`-dimensional `2 / (5 · 2^{d - 2})` bound.
* `OddFibonacciMinimaxAndGoldenRatioBound.lean` — exact odd-Fibonacci minimax theorem for all
  `r ≥ 1`, small-bracket Fibonacci bound, and sharp `L(x, y) ≤ 2 / (3 + √5)` theorem under
  divergent convergent ratios.
* `Questions.lean` — `@[open_question, search_keys ...]` registrations of the four settled
  theorems and three open conjectures.
