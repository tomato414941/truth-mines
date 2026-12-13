import TruthMines.Frontier
import TruthMines.SumFreeSequenceReciprocalSum.MainBounds

/-!
# Named Questions and Frontier for Erdős's Sum-Free Sequence (`A`-Sequence) Reciprocal Sum

A set of positive integers `A ⊆ ℕ⁺` (or strictly increasing sequence `1 ≤ a₁ < a₂ < ⋯`) is a
**sum-free sequence** (**`A`-sequence**, Erdős 1962) if no element of `A` is the sum of two or
more distinct elements of `A`. Erdős (*Mat. Lapok* 13, 1962, pp. 28–38; R. K. Guy *Unsolved
Problems in Number Theory* §E28; S. R. Finch *Mathematical Constants* §2.20; Erdős Problems)
asked for the supremum of reciprocal sums
`R = sup { ∑'_{a ∈ A} 1 / a : A ⊆ ℕ⁺ is sum-free }` (`sumFreeReciprocalConstant`), together with
its restricted variant `R_{a₁ ≥ 2}` (`sumFreeReciprocalConstantGe2`) over sum-free sets with
minimum element `a₁ ≥ 2`.

### Prior Record History

* **Lower bounds**: `{2^k | k ≥ 0}` gives `R ≥ 2`; Levine and O'Sullivan (*Acta Arith.* 34, 1977,
  pp. 9–24) constructed a sum-free sequence with `R > 2.035`; and H. L. Abbott (*Acta Arith.* 48,
  1987, pp. 93–98) improved this to `R > 2.0648` (all known `> 2` constructions satisfy `a₁ ≥ 2`).
* **Upper bounds**:
  * P. Erdős (*Mat. Lapok* 13, 1962): `R < 103`.
  * E. Levine and J. O'Sullivan (*Acta Arith.* 34, 1977): `R < 4`.
  * Y.-G. Chen (*Sci. China Math.* 56, 2013, pp. 951–966): `R < 3.007`.
  * J. D. Wu (*Int. J. Number Theory* 10, 2014): `R < 2.909`, and `R_{a₁ ≥ 2} < 2.526`.
  * Shi-Chun Yang (*Bull. Aust. Math. Soc.* 91(3), 2015, pp. 380–386): `R < 2.8570`
    (standing 11-year global record).

This module registers our unconditionally verified upper bounds
`sumFreeReciprocalConstant ≤ 67 / 25 = 2.68` (strict `< 67 / 25` on all finite sum-free sets,
lowering Yang's `2.8570` by `0.177`) and `sumFreeReciprocalConstantGe2 ≤ 43 / 20 = 2.15`
(strict `< 43 / 20` on all finite `a₁ ≥ 2` sum-free sets, lowering Wu's `2.526` by `0.376`),
infinite doubling completion and finite non-attainment, and open next questions toward the
`2.0648...` regime for `#frontier`.
-/

set_option autoImplicit false

namespace TruthMines.SumFreeSequenceReciprocalSum

/-! ## Settled questions -/

/-- **Upper Bound `R ≤ 67 / 25 = 2.68` on Erdős's Sum-Free Sequence Reciprocal Sum Constant**:
The supremum of `∑'_{a ∈ A} 1 / a` over all positive sum-free sets `A ⊆ ℕ⁺` satisfies
`sumFreeReciprocalConstant ≤ 67 / 25 = 2.68`, strictly improving Shi-Chun Yang
(*Bull. Aust. Math. Soc.* 91(3), 2015, `< 2.8570`) by `0.177`, J. D. Wu (2014, `< 2.909`),
Y.-G. Chen (2013, `< 3.007`), and Levine–O'Sullivan (1977, `< 4`). -/
@[open_question, search_keys "sum-free sequence reciprocal sum" "Erdos A-sequence reciprocal sum" "Shi-Chun Yang 2015 2.8570" "Guy Problem E28" "Finch 2.20"]
def SumFreeReciprocalConstantAtMost2_68 : Prop :=
  sumFreeReciprocalConstant ≤ (67 : ℝ) / 25

/-- Proof of `SumFreeReciprocalConstantAtMost2_68`. -/
theorem sumFreeReciprocalConstantAtMost2_68_proved :
    SumFreeReciprocalConstantAtMost2_68 :=
  sumFreeReciprocalConstant_le_67_div_25

/-- **Strict Finite Sum-Free Reciprocal Bound `< 67 / 25 = 2.68`**:
Every finite positive sum-free set `F ⊆ ℕ⁺` satisfies `∑_{x ∈ F} 1 / x < 67 / 25 = 2.68`. -/
@[open_question, search_keys "finite sum-free set reciprocal sum 2.68" "A-sequence finite reciprocal upper bound" "Levine O'Sullivan sum-free"]
def FiniteSumFreeReciprocalSumSub2_68 : Prop :=
  ∀ F : Finset ℕ, IsPositiveSumFreeFinset F → finsetReciprocalSum F < (67 : ℝ) / 25

/-- Proof of `FiniteSumFreeReciprocalSumSub2_68`. -/
theorem finiteSumFreeReciprocalSumSub2_68_proved :
    FiniteSumFreeReciprocalSumSub2_68 :=
  fun _ hF => finsetReciprocalSum_lt_67_div_25 hF

/-- **Upper Bound `R_{a₁ ≥ 2} ≤ 43 / 20 = 2.15` for Sum-Free Sequences with `a₁ ≥ 2`**:
The supremum of `∑'_{a ∈ A} 1 / a` over all positive sum-free sets `A ⊆ ℕ` with minimum element
at least `2` satisfies `sumFreeReciprocalConstantGe2 ≤ 43 / 20 = 2.15`, strictly improving
J. D. Wu (2014, `< 2.526`) by `0.376`. -/
@[open_question, search_keys "sum-free sequence reciprocal sum a1 >= 2" "Wu 2014 2.526 sum-free" "restricted A-sequence reciprocal sum 2.15"]
def RestrictedSumFreeReciprocalConstantAtMost2_15 : Prop :=
  sumFreeReciprocalConstantGe2 ≤ (43 : ℝ) / 20

/-- Proof of `RestrictedSumFreeReciprocalConstantAtMost2_15`. -/
theorem restrictedSumFreeReciprocalConstantAtMost2_15_proved :
    RestrictedSumFreeReciprocalConstantAtMost2_15 :=
  sumFreeReciprocalConstantGe2_le_43_div_20

/-! ## Open next questions in the vein -/

/-- **Sub-`2.5` Global Upper Bound on Erdős's Sum-Free Sequence Reciprocal Sum Constant**:
Does `sumFreeReciprocalConstant < 5 / 2 = 2.5` hold? Closing the `a₁ = 1` branch below `5 / 2`
requires sharper global density control when `1 ∈ A` (where `a + 1 ∉ A` forces gaps of length `≥ 2`
yet excludes dense odd-even pairs). -/
@[open_question, search_keys "sum-free sequence reciprocal sum 2.5" "Erdos A-sequence upper bound" "Guy E28 sum-free"]
def SumFreeReciprocalConstantSub2_5 : Prop :=
  sumFreeReciprocalConstant < (5 : ℝ) / 2

/-- **Does `1 ∉ A` Maximize the Sum-Free Sequence Reciprocal Sum (`R = R_{a₁ ≥ 2}`)?**:
Every known sum-free sequence with reciprocal sum `> 2` (Levine–O'Sullivan `> 2.035`,
Abbott `> 2.0648`) satisfies `a₁ ≥ 2`, whereas `{2^k}` with `a₁ = 1` achieves `2`. Is the
unrestricted supremum equal to the `a₁ ≥ 2` supremum (`sumFreeReciprocalConstant = sumFreeReciprocalConstantGe2`),
or equivalently does every sum-free set containing `1` have reciprocal sum at most `R_{a₁ ≥ 2}`? -/
@[open_question, search_keys "sum-free sequence containing 1 reciprocal sum" "Erdos A-sequence maximum reciprocal sum" "Abbott 1987 sum-free 2.0648"]
def SumFreeReciprocalConstantEqualsGe2 : Prop :=
  sumFreeReciprocalConstant = sumFreeReciprocalConstantGe2

/-- **Sub-`2.10` Restricted Upper Bound Toward Abbott's `2.0648...` Lower Bound**:
Does `sumFreeReciprocalConstantGe2 < 21 / 10 = 2.10` hold? With `R_{a₁ ≥ 2} ≤ 43 / 20 = 2.15`
now certified, `< 2.10` would narrow the `a₁ ≥ 2` interval `(2.0648, 2.15]` by more than half. -/
@[open_question, search_keys "restricted sum-free sequence reciprocal sum 2.10" "Abbott 1987 2.0648" "A-sequence reciprocal constant"]
def RestrictedSumFreeReciprocalConstantSub2_10 : Prop :=
  sumFreeReciprocalConstantGe2 < (21 : ℝ) / 10

end TruthMines.SumFreeSequenceReciprocalSum
