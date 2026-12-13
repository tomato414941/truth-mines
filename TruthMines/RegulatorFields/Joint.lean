module

public import TruthMines.RegulatorFields.Composita

/-!
# Rationality and transcendence degrees for all choices in several fields

For any finite family of number fields, every integral basis of the
prime trace lattice and every rational basis of the scalar unit logs
give independent rational generators. Ratios alone retain exactly the
unit parameters. Neither result requires the fields to be normal, their
primes to split completely, or distinct fields to be disjoint.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.System

open Core.NumberTheory.Transcendence.PadicLogarithms IntermediateField Cardinal
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {A : Type} [Finite A] (d : A → System p)
  {E : IntermediateField ℚ ℂ_[p]} [NumberField E] [Normal ℚ E]
  (hE : ∀ a, normalClosure ℚ (d a).F ℂ_[p] ≤ E)

/-- Simultaneous pure transcendence with rational generators for all subfamilies. -/
theorem rational :
    ∃ C : Parameters (cpAlg p) (lattice d hE) (space d), Presents d hE C ∧
      ∀ {B ι κ : Type} (f : B → A)
        (e : Module.Basis ι ℤ (lattice (d ∘ f) (fun i => hE (f i))))
        (b : Module.Basis κ ℚ (space (d ∘ f))),
        AlgebraicIndependent (cpAlg p) (C.generators e b) ∧
          (⨆ i, (d (f i)).field) = adjoin (cpAlg p) (Set.range (C.generators e b)) := by
  obtain ⟨C,hC⟩ := presentation d hE
  refine ⟨C,hC,fun {_ _ _} f e b => ?_⟩
  have hl := lattice_mono (hE := hE) f
  exact ⟨C.generators_independent hl (space_mono f) e b, (hC.compositum f).trans
    (C.generated hl e b)⟩

/-- The full degree counts the integral rank of the trace vectors and
the rational rank of the scalar unit logs, with all dependencies included. -/
theorem trdeg :
    Algebra.trdeg (cpAlg p) (⨆ a, (d a).field : IntermediateField (cpAlg p) ℂ_[p]) =
      Module.rank ℤ (lattice d hE) + Module.rank ℚ (space d) := by
  obtain ⟨C,hC⟩ := presentation d hE
  rw [hC.all_fields]
  exact C.trdeg le_rfl le_rfl

/-- The projective field needs only the space of scalar unit logs. -/
theorem ratio_trdeg :
    Algebra.trdeg (cpAlg p) (⨆ a, (d a).ratios : IntermediateField (cpAlg p) ℂ_[p]) = Module.rank ℚ (space d) := by
  obtain ⟨E,hF,hN,hE⟩ := common_envelope d
  obtain ⟨C,hC⟩ := presentation d hE
  rw [hC.all_ratios, C.trdeg bot_le le_rfl, rank_bot, zero_add]

end TruthMines.RegulatorFields.System
