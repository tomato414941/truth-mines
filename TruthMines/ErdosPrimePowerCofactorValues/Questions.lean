import TruthMines.Frontier
import TruthMines.ErdosPrimePowerCofactorValues.UpperBound
import TruthMines.ErdosPrimePowerCofactorValues.ExplicitLowerBound

/-!
# Named Questions and Frontier for Erdős's Prime-Power Cofactor Sum $w_1(n)$

This module registers the settled explicit density bounds and second-iterate divergence of
`TruthMines.ErdosPrimePowerCofactorValues` alongside the open natural-density existence and
higher-iterate positive-density questions from Erdős (*Congress. Numer.*, 1980; Guy Problem B41,
p. 64; OEIS `A028236`, `A066504`) and John M. Campbell (`arXiv:2611.07617v1`, Nov 5, 2026).

## Settled Questions

* `ErdosPrimePowerCofactorExplicitDensitySandwich`:
  Unconditional explicit lower and nontrivial upper asymptotic density bounds
  `10^{-12} ≤ liminf_{x → ∞} V(x) / x` and `limsup_{x → ∞} V(x) / x ≤ 17 / 30 < 1`
  for `V(x) = |{w_1(n) : 1 ≤ n ≤ x}|`.
* `ErdosPrimePowerCofactorSecondIterateDivergence`:
  Unconditional divergence `lim_{x → ∞} V_2(x) = ∞` for the second iterate `w_2 = w_1 ∘ w_1`.

## Open Questions

* `ErdosPrimePowerCofactorNaturalDensityExists`:
  Erdős's 1980 / Campbell's 2026 question asking whether the natural density limit
  `lim_{x → ∞} V(x) / x` exists.
* `ErdosPrimePowerCofactorIteratesPositiveLowerDensity`:
  Asks whether for every iterate order `k ≥ 2`, the value count `V_k(x) = |{w_1^[k](n) : 1 ≤ n ≤ x}|`
  has strictly positive lower asymptotic density `liminf_{x → ∞} V_k(x) / x > 0`.
-/

set_option autoImplicit false

namespace TruthMines.ErdosPrimePowerCofactorValues

open Filter Topology

/-! ## Settled questions -/

/-- **Unconditional Explicit Positive Lower Density and Nontrivial Upper Density for $w_1(n)$**:
The value-counting function $V(x) = |\{w_1(n) : 1 \le n \le x\}|$ satisfies both
$\liminf_{x \to \infty} V(x) / x \ge 10^{-12}$ and $\limsup_{x \to \infty} V(x) / x \le 17 / 30$. -/
@[open_question, search_keys "Erdos B41" "prime power cofactor sum" "A028236" "A066504" "Campbell 2611.07617"]
def ErdosPrimePowerCofactorExplicitDensitySandwich : Prop :=
  (1 / 1000000000000 : ℝ) ≤ Filter.liminf (fun x : ℝ ↦ (valueCount x : ℝ) / x) atTop ∧
    Filter.limsup (fun x : ℝ ↦ (valueCount x : ℝ) / x) atTop ≤ (17 / 30 : ℝ)

theorem erdosPrimePowerCofactorExplicitDensitySandwich_proved :
    ErdosPrimePowerCofactorExplicitDensitySandwich :=
  ⟨liminf_valueCount_div_ge, limsup_valueCount_div_le⟩

/-- **Unconditional Divergence of the Second-Iterate Value Count $V_2(x)$**:
For $w_2(n) = w_1(w_1(n))$, $\lim_{x \to \infty} V_2(x) = \infty$. -/
@[open_question, search_keys "Erdos B41" "iterated arithmetic function" "prime power cofactor sum" "Campbell 2611.07617"]
def ErdosPrimePowerCofactorSecondIterateDivergence : Prop :=
  Tendsto (iteratedValueCount 2) atTop atTop

theorem erdosPrimePowerCofactorSecondIterateDivergence_proved :
    ErdosPrimePowerCofactorSecondIterateDivergence :=
  tendsto_iteratedValueCount_two_atTop

/-! ## Open questions -/

/-- **Existence of the Asymptotic Natural Density of Values of $w_1(n)$**
(Erdős 1980; Guy Problem B41; Campbell `arXiv:2611.07617v1` §6):
Does there exist $c \in (0, 1)$ such that $\lim_{x \to \infty} V(x) / x = c$? -/
@[open_question, search_keys "Erdos B41" "natural density" "prime power cofactor sum" "A028236" "A066504"]
def ErdosPrimePowerCofactorNaturalDensityExists : Prop :=
  ∃ c : ℝ, Tendsto (fun x : ℝ ↦ (valueCount x : ℝ) / x) atTop (𝓝 c)

/-- **Positive Lower Asymptotic Density for All Iterates $w_k(n) = w_1^{[k]}(n)$ ($k \ge 2$)**
(Erdős 1980; Campbell `arXiv:2611.07617v1` §1 & §6):
Does every $k$-th iterate ($k \ge 2$) attain a positive lower density of values? -/
@[open_question, search_keys "Erdos B41" "iterated cofactor sum" "positive lower density"]
def ErdosPrimePowerCofactorIteratesPositiveLowerDensity : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    0 < Filter.liminf (fun x : ℝ ↦ (iteratedValueCount k x : ℝ) / x) atTop

end TruthMines.ErdosPrimePowerCofactorValues
