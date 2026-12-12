import TruthMines.Frontier
import TruthMines.LittlewoodConjecture.OddFibonacciMinimaxAndGoldenRatioBound

/-!
# Registered Frontier Questions and Settled Theorems: Littlewood's Conjecture and the Uniform Littlewood Constant

This module registers four externally new settled theorems advancing the upper-bound and
Fibonacci-extremal theory of the uniform Littlewood constant `L(x, y)` (Bandi–Fregoli–Kleinbock
2025; Schleischitz 2026; Moshchevitin 2026; Mirzadeh 2026), together with three open frontier
conjectures (`ClassicalLittlewoodConjecture`, `UniformLittlewoodGoldenRatioSupremumConjecture`, and
`UniformLittlewoodFibonacciStaircaseConjecture`), using `@[open_question, search_keys ...]`.
-/

set_option autoImplicit false

namespace TruthMines.LittlewoodConjecture

/-! ## Settled questions -/

/-- **Exact `2 / 5` Global Finite-Scale Supremum (`Q ≥ 2`) and Universal Bound `L(x, y) ≤ 2 / 5`**:
For every `Q ≥ 2` and `(x, y) ∈ ℝ²`, `F_Q(x, y) ≤ (2 / 5) · Q / (⌊Q⌋ + 1) < 2 / 5`, with exact
supremum `2 / 5` attained along `Q → 5⁻` at `(1 / 5, 2 / 5)` (whereas on `1 ≤ Q < 2`,
`F_Q(x, y) ≤ Q / 4 < 1 / 2` with `F_Q(1 / 2, 1 / 2) = Q / 4`), yielding `L(x, y) ≤ 2 / 5` for all
`(x, y) ∈ ℝ²` and `E_c = ∅` for all `c > 2 / 5` (sharpening Mirzadeh `arXiv:2611.17189v1`,
eq. (1.9)'s universal bound `1 / 2`). -/
@[open_question, search_keys "uniform Littlewood constant" "Mirzadeh 2611.17189" "Moshchevitin 2605.26188" "Schleischitz 2603.12611" "superlevel sets"]
def UniformLittlewoodExactTwoFifthsSupremum : Prop :=
  (∀ Q : ℝ, 2 ≤ Q → ∀ x y : ℝ,
    uniformLittlewoodScale Q x y ≤ (2 / 5) * (Q / ((⌊Q⌋₊ : ℝ) + 1)) ∧
      uniformLittlewoodScale Q x y < 2 / 5) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Q : ℝ, 2 ≤ Q ∧ ∃ x y : ℝ,
      2 / 5 - ε < uniformLittlewoodScale Q x y) ∧
    (∀ x y : ℝ, uniformLittlewoodConstant x y ≤ 2 / 5) ∧
    ∀ c : ℝ, 2 / 5 < c → {p : ℝ × ℝ | c ≤ uniformLittlewoodConstant p.1 p.2} = ∅

theorem uniformLittlewoodExactTwoFifthsSupremum_proved :
    UniformLittlewoodExactTwoFifthsSupremum :=
  ⟨fun _ hQ x y =>
      ⟨uniformLittlewoodScale_le_two_fifths hQ x y,
        uniformLittlewoodScale_lt_two_fifths hQ x y⟩,
    fun _ hε => exists_uniformLittlewoodScale_gt_two_fifths_sub hε,
    uniformLittlewoodConstant_le_two_fifths,
    fun _ hc => uniformLittlewood_superlevel_empty hc⟩

/-- **Improved `d`-Dimensional Uniform Littlewood Upper Bound (`d ≥ 2`)**:
For every dimension `d ≥ 2` and every `x ∈ ℝ^d`,
`L_d(x_1, …, x_d) ≤ 2 / (5 · 2^{d - 2}) < 1 / 2^{d - 1}`,
improving Mirzadeh's (`arXiv:2611.17189v1`, Remark 5.3) universal upper bound `1 / 2^{d - 1}` by
`20%` in every dimension `d ≥ 2`. -/
@[open_question, search_keys "higher-dimensional uniform Littlewood constant" "Mirzadeh Remark 5.3" "2611.17189" "multiplicative Diophantine approximation"]
def MultiDimensionalUniformLittlewoodUpperBound : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ x : Fin d → ℝ,
    uniformLittlewoodConstantMulti x ≤ 2 / (5 * (2 : ℝ) ^ (d - 2)) ∧
      2 / (5 * (2 : ℝ) ^ (d - 2)) < 1 / (2 : ℝ) ^ (d - 1)

theorem multiDimensionalUniformLittlewoodUpperBound_proved :
    MultiDimensionalUniformLittlewoodUpperBound :=
  fun _ hd x => uniformLittlewoodConstantMulti_le hd x

/-- **Exact Odd-Fibonacci Simultaneous Minimax Law (`∀ r ≥ 1`)**:
For every `r ≥ 1`, `sup_{u ∈ ℝ} min_{1 ≤ j ≤ r} F_{2j - 1} · ‖F_{2j - 1} u‖ = F_{2r - 1} / F_{2r + 1}`,
attained at `u = F_{2r - 1} / F_{2r + 1}`, with geometric convergence
`0 < F_{2r - 1} / F_{2r + 1} - 2 / (3 + √5) ≤ (2 / 5)^r`. -/
@[open_question, search_keys "Fibonacci numbers" "uniform Littlewood inequality" "Moshchevitin 2605.26188" "simultaneous fractional parts"]
def OddFibonacciSimultaneousMinimaxLaw : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    (∀ u : ℝ, oddFibMinimax r u ≤ (Nat.fib (2 * r - 1) : ℝ) / (Nat.fib (2 * r + 1) : ℝ)) ∧
      oddFibMinimax r ((Nat.fib (2 * r - 1) : ℝ) / (Nat.fib (2 * r + 1) : ℝ)) =
        (Nat.fib (2 * r - 1) : ℝ) / (Nat.fib (2 * r + 1) : ℝ) ∧
      goldenLittlewoodConstant < (Nat.fib (2 * r - 1) : ℝ) / (Nat.fib (2 * r + 1) : ℝ) ∧
      (Nat.fib (2 * r - 1) : ℝ) / (Nat.fib (2 * r + 1) : ℝ) - goldenLittlewoodConstant ≤
        (2 / 5 : ℝ) ^ r

theorem oddFibonacciSimultaneousMinimaxLaw_proved :
    OddFibonacciSimultaneousMinimaxLaw :=
  fun _ hr =>
    ⟨oddFibMinimax_le hr,
      oddFibMinimax_attained hr,
      (oddFib_ratio_bounds hr).1,
      (oddFib_ratio_bounds hr).2⟩

/-- **Sharp `2 / (3 + √5)` Uniform Littlewood Upper Bound Under Divergent Convergent Ratios**:
Whenever either `x` or `y` admits rational approximations `p_n / q_n` (`1 ≤ q_0`, `q_n < q_{n+1}`)
with `|q_n α - p_n| < 1 / q_{n+1}` and `q_{n+1} / q_n → ∞` (which includes every irrational whose
continued-fraction partial quotients diverge `a_n → ∞`),
`L(x, y) ≤ 2 / (3 + √5) = (3 - √5) / 2`, matching Moshchevitin's (`arXiv:2605.26188v1`, Theorem 1)
lower-bound constant `2 / (3 + √5)`. -/
@[open_question, search_keys "uniform Littlewood constant" "2/(3+sqrt(5))" "Moshchevitin 2605.26188" "divergent partial quotients"]
def UniformLittlewoodGoldenRatioBoundOnDivergentRatios : Prop :=
  ∀ x y : ℝ,
    HasDivergentConvergentRatios x ∨ HasDivergentConvergentRatios y →
      uniformLittlewoodConstant x y ≤ goldenLittlewoodConstant ∧
        goldenLittlewoodConstant = (3 - Real.sqrt 5) / 2

theorem uniformLittlewoodGoldenRatioBoundOnDivergentRatios_proved :
    UniformLittlewoodGoldenRatioBoundOnDivergentRatios :=
  fun _ _ h => ⟨uniformLittlewoodConstant_le_golden_of_divergent h, goldenLittlewoodConstant_eq⟩

/-! ## Open frontier questions -/

/-- **Littlewood's Conjecture (c. 1930)**:
For every pair of real numbers `(x, y) ∈ ℝ²`, `liminf_{q → ∞} q · ‖q x‖ · ‖q y‖ = 0`. -/
@[open_question, search_keys "Littlewood conjecture" "multiplicative Diophantine approximation" "Einsiedler Katok Lindenstrauss"]
def ClassicalLittlewoodConjecture : Prop :=
  LittlewoodStatement

/-- **Global Golden-Ratio Supremum Conjecture for the Uniform Littlewood Constant**:
`L(x, y) ≤ 2 / (3 + √5)` for every `(x, y) ∈ ℝ²` (matching Moshchevitin's `arXiv:2605.26188v1`
lower bound `sup_{(x, y) ∈ ℝ²} L(x, y) ≥ 2 / (3 + √5)`). -/
@[open_question, search_keys "uniform Littlewood constant supremum" "2/(3+sqrt(5))" "Moshchevitin 2605.26188" "Bandi Fregoli Kleinbock 2504.02258"]
def UniformLittlewoodGoldenRatioSupremumConjecture : Prop :=
  ∀ x y : ℝ, uniformLittlewoodConstant x y ≤ goldenLittlewoodConstant

/-- **Finite-Scale Odd-Fibonacci Staircase Conjecture for `F_Q(x, y)`**:
For every `r ≥ 1`, every real scale `Q ≥ F_{2r - 1}`, and all `(x, y) ∈ ℝ²`,
`F_Q(x, y) < F_{2r - 1} / F_{2r + 1}` (settled in this package for `r = 1` on `Q ≥ 1` with bound
`1 / 2` and for `r = 2` on `Q ≥ 2` with sharp bound `2 / 5`). -/
@[open_question, search_keys "uniform Littlewood scale" "Fibonacci staircase" "F_{2r-1}/F_{2r+1}" "Moshchevitin 2605.26188"]
def UniformLittlewoodFibonacciStaircaseConjecture : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ Q : ℝ, (Nat.fib (2 * r - 1) : ℝ) ≤ Q →
    ∀ x y : ℝ,
      uniformLittlewoodScale Q x y <
        (Nat.fib (2 * r - 1) : ℝ) / (Nat.fib (2 * r + 1) : ℝ)

end TruthMines.LittlewoodConjecture
