module

public import TruthMines.RegulatorFields.Subfamilies
public import TruthMines.RegulatorFields.Saturation

/-!
# Algebraic containment is rational trace containment

For two subfamilies, every element of the first compositum is algebraic
over the second if and only if the corresponding rational trace spaces
are nested. Neither the criterion nor the computation requires units.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.System

open Core.NumberTheory.Transcendence.PadicLogarithms IntermediateField
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {A B B' : Type} [Finite A] (d : A → System p)
  {E : IntermediateField ℚ ℂ_[p]} [NumberField E] [Normal ℚ E]
  (hE : ∀ a, normalClosure ℚ (d a).F ℂ_[p] ≤ E)

theorem compositum_algebraic (f : B → A) (g : B' → A) :
    (∀ x ∈ (⨆ i, (d (f i)).field : IntermediateField (cpAlg p) ℂ_[p]),
      IsAlgebraic (⨆ j, (d (g j)).field : IntermediateField (cpAlg p) ℂ_[p]) x) ↔
      traceSpace (d ∘ f) (fun i => hE (f i)) ≤ traceSpace (d ∘ g) (fun j => hE (g j)) := by
  obtain ⟨C,hC⟩ := presentation d hE
  rw [hC.compositum f, hC.compositum g]
  let L := lattice (d ∘ f) (fun i => hE (f i))
  let M := lattice (d ∘ g) (fun j => hE (g j))
  let U := space (d ∘ f)
  let T := space (d ∘ g)
  let R := (algebraicClosure (C.field M T) ℂ_[p]).restrictScalars (cpAlg p)
  have he (x : ℂ_[p]) : x ∈ R ↔ IsAlgebraic (C.field M T) x :=
    mem_algebraicClosure_iff
  have hm : M ≤ lattice d hE := lattice_mono g
  have hl : L ≤ lattice d hE := lattice_mono f
  have ht : T ≤ space d := space_mono g
  constructor
  · intro h
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    have hw : primeTrace (hE (f i)) ∈ L := Submodule.subset_span (Set.mem_range_self i)
    exact (C.eta_algebraic hm ht (hl hw)).mp (h _ (C.eta_mem hw))
  · intro h
    have hu : U ≤ T := space_le_of_trace h
    have hr : C.field L U ≤ R := by
      refine (C.field_le_iff L U R).mpr ⟨fun v hv => ?_,fun z hz => ?_⟩
      · exact (he _).mpr ((C.eta_algebraic hm ht (hl hv)).mpr (h
          (lattice_le_traceSpace _ _ hv)))
      · exact (he _).mpr (isAlgebraic_algebraMap (A := ℂ_[p]) (⟨_,C.chi_mem (hu hz)⟩ : C.field M T))
    exact fun x hx => (he x).mp (hr hx)

end TruthMines.RegulatorFields.System
