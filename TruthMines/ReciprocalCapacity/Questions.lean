import TruthMines.ReciprocalCapacity.Secant
import TruthMines.Frontier

/-!
# Geometric criteria for reciprocal integrability

Liu, "Universal Beta Incidence Angles: Cauchy Rigidity and Infinite
Arrangements", arXiv:2609.00603, Section 10.
-/

open MeasureTheory Real
open scoped ENNReal

noncomputable section

namespace TruthMines.ReciprocalCapacity

local instance : Fact (0 < π) := ⟨pi_pos⟩

/-- Liu's Question 3. Characterize those finite circle measures with
almost everywhere finite absolute secant integral. -/
@[open_question, search_keys "Liu" "2609.00603" "secant Dini" "singular circle measures"]
def SecantIntegrability : Prop :=
  ∀ (μ : Measure (AddCircle π)) [IsFiniteMeasure μ],
    (∀ᵐ φ ∂volume, (∫⁻ α, secant φ α ∂μ) < ∞) ↔ Coverable 1 μ

theorem secantIntegrability_proved : SecantIntegrability :=
  fun μ _ => secant_iff_coverable μ

end TruthMines.ReciprocalCapacity
