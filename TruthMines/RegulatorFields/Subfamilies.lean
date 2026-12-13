module

public import TruthMines.RegulatorFields.Composita
public import TruthMines.RegulatorFields.Intersection
public import TruthMines.RegulatorFields.Recognition
public import TruthMines.RegulatorFields.UnitSupport

/-!
# Intersections, containments and disjointness for cofactor fields

For any two subfamilies, intersect the integral trace lattices and the
rational spaces of scalar unit logs separately. The resulting parameters
generate exactly the common field, over which the two composita are
linearly disjoint. The same description applies to the fields of ratios
with the lattice omitted. Containment of full fields can be read
off from the integral lattice alone.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.System

open Core.NumberTheory.Transcendence.PadicLogarithms IntermediateField
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {A B B' : Type} {d : A → System p}
  {E : IntermediateField ℚ ℂ_[p]} [NumberField E]
  {hE : ∀ a, normalClosure ℚ (d a).F ℂ_[p] ≤ E}
  {C : Parameters (cpAlg p) (lattice d hE) (space d)}

theorem Presents.intersection (hC : Presents d hE C) (f : B → A) (g : B' → A) :
    (⨆ i, (d (f i)).field) ⊓ (⨆ j, (d (g j)).field) =
      C.field (lattice (d ∘ f) (fun i => hE (f i)) ⊓ lattice (d ∘ g) (fun j => hE (g j)))
        (space (d ∘ f) ⊓ space (d ∘ g)) := by
  rw [hC.compositum f, hC.compositum g]
  exact C.intersection (lattice_mono f) (space_mono f) (lattice_mono g) (space_mono g)

theorem Presents.ratio_intersection (hC : Presents d hE C) (f : B → A) (g : B' → A) :
    (⨆ i, (d (f i)).ratios) ⊓ (⨆ j, (d (g j)).ratios) =
      C.field ⊥ (space (d ∘ f) ⊓ space (d ∘ g)) := by
  rw [hC.ratio_compositum f, hC.ratio_compositum g,
    C.intersection bot_le (space_mono f) bot_le (space_mono g), inf_idem]

variable [Finite A] (d) [Normal ℚ E] (hE)

theorem disjoint (f : B → A) (g : B' → A) :
    let P := ⨆ i, (d (f i)).field
    let Q := ⨆ j, (d (g j)).field
    DisjointOver (P ⊓ Q) P Q := by
  obtain ⟨E,hF,hN,hE⟩ := common_envelope d
  obtain ⟨C,hC⟩ := presentation d hE
  dsimp only
  rw [hC.intersection f g, hC.compositum f, hC.compositum g]
  exact C.disjoint (lattice_mono f) (space_mono f) (lattice_mono g) (space_mono g)

theorem compositum_le (f : B → A) (g : B' → A) :
    (⨆ i, (d (f i)).field) ≤ (⨆ j, (d (g j)).field) ↔
      lattice (d ∘ f) (fun i => hE (f i)) ≤ lattice (d ∘ g) (fun j => hE (g j)) := by
  obtain ⟨C,hC⟩ := presentation d hE
  rw [hC.compositum f, hC.compositum g]
  rw [C.recognizes (lattice_mono f) (space_mono f) (lattice_mono g) (space_mono g)]
  exact ⟨And.left,fun h => ⟨h,space_le_of_trace (trace_le_of_lattice h)⟩⟩

theorem ratio_compositum_le (f : B → A) (g : B' → A) :
    (⨆ i, (d (f i)).ratios) ≤ (⨆ j, (d (g j)).ratios) ↔
      space (d ∘ f) ≤ space (d ∘ g) := by
  obtain ⟨E,hF,hN,hE⟩ := common_envelope d
  obtain ⟨C,hC⟩ := presentation d hE
  rw [hC.ratio_compositum f, hC.ratio_compositum g,
    C.recognizes bot_le (space_mono f) bot_le (space_mono g), and_iff_right le_rfl]

theorem ratio_disjoint (f : B → A) (g : B' → A) :
    let P := ⨆ i, (d (f i)).ratios
    let Q := ⨆ j, (d (g j)).ratios
    DisjointOver (P ⊓ Q) P Q := by
  obtain ⟨E,hF,hN,hE⟩ := common_envelope d
  obtain ⟨C,hC⟩ := presentation d hE
  dsimp only
  rw [hC.ratio_intersection f g, hC.ratio_compositum f, hC.ratio_compositum g]
  simpa only [inf_idem] using C.disjoint (L := ⊥) bot_le (space_mono f)
    (M := ⊥) bot_le (space_mono g)

end TruthMines.RegulatorFields.System
