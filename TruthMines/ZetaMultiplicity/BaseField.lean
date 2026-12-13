module

public import TruthMines.ZetaMultiplicity.InvolutionDensity

/-!
# Comparing the two endpoints of a finite Galois extension

A threshold for a finite group of automorphisms gives a statement
directly in terms of orders in the base field and the extension field.
-/

@[expose] public noncomputable section

open scoped Classical

namespace TruthMines.ZetaMultiplicity

variable {G K M : Type} [Group G] [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M]

private theorem fixed_order (e : G ≃* Gal(M/K)) :
    zetaOrder (subfield ((AlgEquiv.restrictScalarsHom ℚ).comp e.toMonoidHom) ⊤) = zetaOrder K := by
  let ρ : G →* Gal(M/ℚ) := (AlgEquiv.restrictScalarsHom ℚ).comp e.toMonoidHom
  have hf (x : K) : algebraMap K M x ∈ subfield ρ ⊤ := by
    rw [subfield, IntermediateField.mem_fixedField_iff]
    rintro _ ⟨g, _, rfl⟩
    exact (e g).commutes x
  let f : K →+* subfield ρ ⊤ := (algebraMap K M).codRestrict (subfield ρ ⊤).toSubalgebra.toSubring hf
  have hs : Function.Surjective f := by
    intro x
    have h : x.val ∈ Set.range (algebraMap K M) := by
      refine (IsGalois.mem_range_algebraMap_iff_fixed _).mpr ?_
      intro u
      obtain ⟨g, rfl⟩ := e.surjective u
      exact (IntermediateField.mem_fixedField_iff _ _).mp x.property (ρ g) ⟨g, trivial, rfl⟩
    obtain ⟨a, ha⟩ := h
    exact ⟨a, Subtype.ext ha⟩
  exact (zetaOrder_congr (RingEquiv.ofBijective f ⟨f.injective, hs⟩)).symm

variable [Finite G] {C U : Subgroup G}

theorem Involutions.base_order (h : Involutions U) (hc : FrobeniusPair C U)
    (e : G ≃* Gal(M/K)) {s : ℂ} (hl : 0 < s.re) (hu : s.re < 1)
    (hm : zetaOrder M s < Nat.card C) : zetaOrder K s = zetaOrder M s := by
  let ρ : G →* Gal(M/ℚ) := (AlgEquiv.restrictScalarsHom ℚ).comp e.toMonoidHom
  have hρ : Function.Injective ρ := (AlgEquiv.restrictScalarsHom_injective ℚ).comp e.injective
  have he : multiplicity M s < Nat.card C := by simpa [multiplicity, hl, hu] using hm
  have he' := h.rigid ρ hρ hc he ⊤
  rw [← fixed_order e]
  simpa only [multiplicity, ite_eq_left (And.intro hl hu)] using he'

end TruthMines.ZetaMultiplicity
