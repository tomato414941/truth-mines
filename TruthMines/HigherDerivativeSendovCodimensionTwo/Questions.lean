import TruthMines.Frontier
import TruthMines.HigherDerivativeSendovCodimensionTwo.ChiralEvenDisproof

/-!
# Named Questions and Frontier for Higher-Derivative Sendov Codimension-Two Conjectures

In §3.2.4 (*"Deviation of `A(p)` from `A(p^{(n-2)})`"*, p. 299) of his 2002 survey
(Blagovest Sendov, *"Generalization of a Conjecture in the Geometry of Polynomials"*,
*Serdica Math. J.* **28** (2002), 283–304; see also Rumen Uluchev, *Constructive Theory of
Functions, Varna 2002* (2003), pp. 440–445), Sendov conjectured exact formulas for the
codimension-two higher-derivative Sendov extremal radius `ρ_{n, n-2}` (`sendovNormalizedRadius n (n - 2)`)
for all `n ≥ 5`, separating odd degrees `n = 2 m + 1` from even degrees `n = 2 m + 2`, alongside
Conjecture 4 (p. 287, collapsed-derivative extremals) and Conjecture 5 (p. 288, degree monotonicity
`ρ_{n+1, s} ≤ ρ_{n, s}`).

This module registers the resolved and disproved external conjectures together with the remaining
sharp even-degree open conjecture:

* **Settled (Affirmative)**:
  - `SendovOddCodimensionTwoConjecture`: `ρ_{2m+1, 2m-1} = 2 m / (m + 1)` for all `m ≥ 1`
    (resolving Sendov's `n ≥ 5` odd-degree conjecture for `m ≥ 2` and including the classical cubic
    value `ρ_{3, 1} = 1` at `m = 1`), with complete extremal polynomial classification
    (`odd_codimTwo_extremal_iff`) and collapsed-derivative specialization
    (`odd_codimTwo_conjecture_four`, confirming Sendov's Conjecture 4 for all odd codimension-two pairs).
* **Settled (Two-Sided Even-Degree Bounds & One-Step Codimension-2 vs. Codimension-1 Corollary)**:
  - `HigherDerivativeSendovCodimensionTwoStructure`: universal even-degree chiral disproof
    `1 + √(((n - 2)(n - 4))/(n(n + 2))) < 2 √(m / (m + 2)) ≤ ρ_{2m+2, 2m} < 2(2m + 1)/(2m + 3)`
    for all `m ≥ 2` via `chiralEvenPoly m ∈ P_{2m + 2}` attaining
    `minHigherDerivDist (2 * m) (chiralEvenPoly m) 1 = 2 √(m / (m + 2))` at its simple root `1`,
    together with the one-step corollary `ρ_{s+2, s} < ρ_{s+1, s}` for all `s ≥ 2`.
* **Disproved**:
  - `SendovEvenCodimensionTwoConjecture` (`sendovEvenCodimensionTwoConjecture_disproved`):
    Sendov's 2002 even-degree conjecture `ρ_{n, n-2} = 1 + √(((n - 2)(n - 4))/(n(n + 2)))` (`n ≥ 6`
    even) fails for **every** even degree `n = 2 m + 2 ≥ 6`.
* **Open**:
  - `ChiralEvenCodimensionTwoExactnessConjecture`: whether `ρ_{2m+2, 2m} = 2 √(m / (m + 2))` holds
    with equality for all `m ≥ 2` (extending Ismoilov–Li–Rakhimov–Tan Theorem B at `m = 1, n = 4`).
-/

set_option autoImplicit false

namespace TruthMines.HigherDerivativeSendovCodimensionTwo

open scoped Polynomial
open Polynomial
open TruthMines.HigherDerivativeSendovAsymptotics

/-! ## Settled questions -/

/-- **Sendov's Odd-Degree Codimension-2 Conjecture & Extremal Classification**
(*Serdica Math. J.* **28** (2002), p. 299 & Conjecture 4, p. 287):
for every `m ≥ 1` (`n = 2 m + 1 ≥ 3`), `sendovNormalizedRadius (2 * m + 1) (2 * m - 1) = 2 * m / (m + 1)`,
a degree-`(2 m + 1)` unit-disk polynomial `p` with root `a` attains `2 * m / (m + 1)` if and
only if `‖a‖ = 1` and `p = C p.leadingCoeff * sendovOddExtremalPoly m a`, and every extremal pair
`(p, a)` has collapsed `(2 m - 1)`-st derivative `C c * (X - C ζ₀) ^ ((2 * m + 1) - (2 * m - 1))`
(`c ≠ 0`). -/
@[open_question, search_keys "Sendov 2002" "Serdica 299" "codimension two Sendov" "odd degree" "Sendov Conjecture 4"]
def SendovOddCodimensionTwoConjecture : Prop :=
  (∀ m : ℕ, 1 ≤ m →
    sendovNormalizedRadius (2 * m + 1) (2 * m - 1) = (2 * (m : ℝ)) / ((m : ℝ) + 1)) ∧
  (∀ (m : ℕ) (p : ℂ[X]) (a : ℂ), 1 ≤ m → IsUnitDiskPoly (2 * m + 1) p → p.IsRoot a →
    (minHigherDerivDist (2 * m - 1) p a = (2 * (m : ℝ)) / ((m : ℝ) + 1) ↔
      ‖a‖ = 1 ∧ p = C p.leadingCoeff * sendovOddExtremalPoly m a)) ∧
  (∀ (m : ℕ) (p : ℂ[X]) (a : ℂ), 1 ≤ m → IsUnitDiskPoly (2 * m + 1) p → p.IsRoot a →
    minHigherDerivDist (2 * m - 1) p a = sendovNormalizedRadius (2 * m + 1) (2 * m - 1) →
    ∃ c ζ₀ : ℂ, c ≠ 0 ∧
      higherDeriv (2 * m - 1) p = C c * (X - C ζ₀) ^ ((2 * m + 1) - (2 * m - 1)))

/-- Proof of `SendovOddCodimensionTwoConjecture`. -/
theorem sendovOddCodimensionTwoConjecture_proved : SendovOddCodimensionTwoConjecture :=
  ⟨fun _ hm1 => sendovNormalizedRadius_odd_codimTwo_eq hm1,
   fun _ _ _ hm1 hp ha => odd_codimTwo_extremal_iff hm1 hp ha,
   fun _ _ _ hm1 hp ha hext => odd_codimTwo_conjecture_four hm1 hp ha hext⟩

/-- **Sendov's 2002 Even-Degree Codimension-2 Conjecture** (*Serdica Math. J.* **28** (2002), p. 299):
for every even degree `n = 2 m + 2 ≥ 6` (`m ≥ 2`), Sendov conjectured that
`sendovNormalizedRadius n (n - 2) = 1 + √(((n - 2)(n - 4)) / (n(n + 2)))`. -/
@[open_question, search_keys "Sendov 2002" "Serdica 299" "even degree codimension two" "Uluchev 2003" "chiral counterexample"]
def SendovEvenCodimensionTwoConjecture : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    let n : ℕ := 2 * m + 2
    sendovNormalizedRadius n (n - 2) =
      1 + Real.sqrt ((((n : ℝ) - 2) * ((n : ℝ) - 4)) / ((n : ℝ) * ((n : ℝ) + 2)))

/-- Disproof of `SendovEvenCodimensionTwoConjecture` (in fact, it fails for every `m ≥ 2`). -/
theorem sendovEvenCodimensionTwoConjecture_disproved : ¬ SendovEvenCodimensionTwoConjecture := by
  intro hconj
  have h2 := hconj 2 (by omega)
  have hfalse := (sendov_even_codimTwo_conjecture_false_for_all_ge_six (m := 2) (by omega)).2
  dsimp only at h2 hfalse
  linarith

/-- **Universal Even-Degree Chiral Disproof, Two-Sided Codimension-2 Sandwich & One-Step Monotonicity Corollary**:
for every `m ≥ 2` (`n = 2 m + 2 ≥ 6`), `chiralEvenPoly m ∈ P_{2m + 2}` satisfies
`IsSendovMinimalDiskPoly (2 * m + 2) (chiralEvenPoly m)` and attains
`minHigherDerivDist (2 * m) (chiralEvenPoly m) 1 = 2 * √(m / (m + 2))` at its simple root `1`,
giving
`1 + √(((n - 2)(n - 4))/(n(n + 2))) < 2 √(m / (m + 2)) ≤ ρ_{2m+2, 2m} < 2(2m + 1)/(2m + 3)`;
as a corollary of the universal codimension-two upper bound and the classical codimension-one value,
`ρ_{s + 2, s} < ρ_{s + 1, s}` holds for every `s ≥ 2`. -/
@[open_question, search_keys "Sendov Conjecture 5" "degree monotonicity" "chiral polynomial" "codimension two sandwich"]
def HigherDerivativeSendovCodimensionTwoStructure : Prop :=
  (∀ m : ℕ, 2 ≤ m →
    let n : ℕ := 2 * m + 2
    IsSendovMinimalDiskPoly (2 * m + 2) (chiralEvenPoly m) ∧
    1 + Real.sqrt ((((n : ℝ) - 2) * ((n : ℝ) - 4)) / ((n : ℝ) * ((n : ℝ) + 2))) <
      2 * Real.sqrt ((m : ℝ) / ((m : ℝ) + 2)) ∧
    ((chiralEvenPoly m).IsRoot 1 ∧
      minHigherDerivDist (2 * m) (chiralEvenPoly m) 1 =
        2 * Real.sqrt ((m : ℝ) / ((m : ℝ) + 2))) ∧
    2 * Real.sqrt ((m : ℝ) / ((m : ℝ) + 2)) ≤ sendovNormalizedRadius (2 * m + 2) (2 * m) ∧
    sendovNormalizedRadius (2 * m + 2) (2 * m) <
      (2 * (2 * (m : ℝ) + 1)) / (2 * (m : ℝ) + 3)) ∧
  (∀ s : ℕ, 2 ≤ s → sendovNormalizedRadius (s + 2) s < sendovNormalizedRadius (s + 1) s)

/-- Proof of `HigherDerivativeSendovCodimensionTwoStructure`. -/
theorem higherDerivativeSendovCodimensionTwoStructure_proved :
    HigherDerivativeSendovCodimensionTwoStructure :=
  ⟨fun _ hm2 =>
    ⟨isSendovMinimalDiskPoly_chiralEvenPoly (by omega),
     (sendov_even_codimTwo_conjecture_false_for_all_ge_six hm2).1,
     ⟨by simp [chiralEvenPoly, IsRoot.def],
      (chiralEvenPoly_collapsed_deriv_and_dist (by omega)).2⟩,
     (sendovNormalizedRadius_even_codimTwo_sandwich (by omega)).1,
     (sendovNormalizedRadius_even_codimTwo_sandwich (by omega)).2⟩,
   fun _ hs2 => sendovNormalizedRadius_codimTwo_lt_codimOne hs2⟩

/-! ## Open questions -/

/-- **Exact Chiral Even-Degree Codimension-2 Conjecture**:
for every `m ≥ 2` (`n = 2 m + 2 ≥ 6`), does the chiral three-point unit-circle bound
`2 * √(m / (m + 2)) = √(4 * (n - 2) / (n + 2))` equal `sendovNormalizedRadius (2 * m + 2) (2 * m)`
(generalizing Ismoilov–Li–Rakhimov–Tan Theorem B at `m = 1, n = 4` to all even degrees)? -/
@[open_question, search_keys "chiral even Sendov" "codimension two exactness" "2611.23039" "higher derivative Sendov"]
def ChiralEvenCodimensionTwoExactnessConjecture : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    sendovNormalizedRadius (2 * m + 2) (2 * m) = 2 * Real.sqrt ((m : ℝ) / ((m : ℝ) + 2))

end TruthMines.HigherDerivativeSendovCodimensionTwo
