import TruthMines.ReciprocalCapacity.Secant
import TruthMines.ReciprocalCapacity.Sphere
import TruthMines.Frontier

/-!
# Geometric criteria for reciprocal integrability

Liu, "Universal Beta Incidence Angles: Cauchy Rigidity and Infinite
Arrangements", arXiv:2609.00603, Section 10.
-/

open Metric MeasureTheory Real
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

/-- The intrinsic capacity part of Liu's Question 1, expressed using
countable covers with finite integrated covering depth. -/
@[open_question, search_keys "Liu" "2609.00603" "Wiener series" "reciprocal integrability"]
def ReciprocalIntegrability : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (μ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure μ],
    (∀ᵐ a : sphere (0 : E) 1 ∂(volume : Measure E).toSphere, reciprocal μ (a : E) < ∞) ↔
      Coverable (Module.finrank ℝ E) (shadow μ)

theorem reciprocalIntegrability_proved : ReciprocalIntegrability :=
  fun _ _ _ _ _ _ _ μ _ => reciprocal_iff_coverable μ

end TruthMines.ReciprocalCapacity
