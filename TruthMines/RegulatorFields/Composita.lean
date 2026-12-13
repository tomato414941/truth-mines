module

public import TruthMines.RegulatorFields.Presentation

/-!
# All composita in the same coordinates

Reindexing the family selects any subfamily, with repetitions allowed.
The two spaces of a subfamily give the actual subfield in one common
system of parameters. This keeps track of more than just the ranks.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.System

open Core.NumberTheory.Transcendence.PadicLogarithms IntermediateField
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {A B : Type} {d : A → System p}
  {E : IntermediateField ℚ ℂ_[p]} {hE : ∀ a, normalClosure ℚ (d a).F ℂ_[p] ≤ E}
  {C : Parameters (cpAlg p) (lattice d hE) (space d)}

lemma lattice_mono (f : B → A) :
    lattice (d ∘ f) (fun i => hE (f i)) ≤ lattice d hE :=
  Submodule.span_mono fun _ ⟨i,hi⟩ => ⟨f i,hi⟩

lemma space_mono (f : B → A) : space (d ∘ f) ≤ space d :=
  iSup_le fun i => le_iSup (fun a => unitLogs (d a).F p) (f i)

variable [NumberField E] (hC : Presents d hE C)

include hC

lemma Presents.ratio_criterion (f : B → A) (L : IntermediateField (cpAlg p) ℂ_[p]) :
    (⨆ i, (d (f i)).ratios) ≤ L ↔ ∀ x ∈ space (d ∘ f), C.χ x ∈ L := by
  rw [iSup_le_iff]
  constructor
  · intro h x hx
    refine Submodule.iSup_induction (fun i => unitLogs (d (f i)).F p)
      (motive := fun x => C.χ x ∈ L) hx (fun i => (hC.ratios _ _).mp (h i)) ?_ ?_
    · rw [map_zero]; exact L.zero_mem
    · intro x y h₁ h₂
      rw [map_add]
      exact L.add_mem h₁ h₂
  · intro h i
    exact (hC.ratios _ _).mpr fun x hx => h _ (Submodule.mem_iSup_of_mem i hx)

lemma Presents.ratio_compositum (f : B → A) :
    (⨆ i, (d (f i)).ratios) = C.field ⊥ (space (d ∘ f)) := by
  refine eq_of_forall_ge_iff fun L => ?_
  rw [hC.ratio_criterion f, C.field_le_iff]
  refine ⟨fun h => ⟨fun v hv => ?_,h⟩, fun h => h.2⟩
  rw [show v = 0 from hv, C.zero]
  exact L.one_mem

lemma Presents.compositum (f : B → A) :
    (⨆ i, (d (f i)).field) =
      C.field (lattice (d ∘ f) (fun i => hE (f i))) (space (d ∘ f)) := by
  refine eq_of_forall_ge_iff fun L => ?_
  rw [C.field_le_iff, lattice, C.eta_span (lattice_mono (hE := hE) f), ← hC.ratio_criterion f, iSup_le_iff,
    iSup_le_iff]
  refine ⟨fun h => ⟨?_,fun i => ((hC.field _ _).mp (h i)).2⟩, fun ⟨h,h'⟩ i => ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ((hC.field _ _).mp (h i)).1
  · exact (hC.field _ _).mpr ⟨h _ ⟨i,rfl⟩,h' i⟩

lemma Presents.all_fields : (⨆ a, (d a).field) = C.field (lattice d hE) (space d) :=
  hC.compositum id

lemma Presents.all_ratios : (⨆ a, (d a).ratios) = C.field ⊥ (space d) :=
  hC.ratio_compositum id

end TruthMines.RegulatorFields.System
