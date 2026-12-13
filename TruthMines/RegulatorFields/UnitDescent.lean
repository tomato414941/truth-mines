module

public import TruthMines.RegulatorFields.RationalValuation

/-!
# Descending a correction to an ordinary unit

An equivariant collection of corrections in a normal field descends
to the given number field. To obtain an ordinary unit it suffices to
start with a p-unit and check its weights at all embeddings.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open Core.NumberTheory.Arith Core.NumberTheory.Transcendence.PadicLogarithms
open NumberField IntermediateField
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

lemma unit_of_weight {u : Fˣ} (hu : u ∈ PUnits F p)
    (hz : ∀ σ : F →+* ℂ_[p], weight (σ u) = 0) :
    ∃ b : (𝓞 F)ˣ, unitVal b = (u : F) := by
  have ha (v : FinPlace F) : v.abv u = 1 := by
    by_cases h : v.resPrime.val = p
    · let w : PPlace F p := ⟨v,h⟩
      have hpos : 0 < Nat.card (NormLog.Fiber w) :=
        (w.card_fiber ℂ_[p]).symm ▸ v.deg_pos
      obtain ⟨σ,e⟩ := Classical.choice (Nat.card_pos_iff.mp hpos).1
      have hlog := weight_eq σ u.ne_zero
      rw [hz, Rat.cast_zero, zero_mul, (PPlace.ofHom_eq_iff _ _).mp e] at hlog
      change 0 = Real.log (v.abv u) at hlog
      rw [← Real.exp_log (v.abv.pos u.ne_zero), ← hlog, Real.exp_zero]
    · exact mem_PUnits.mp hu v h
  have hi := (FinPlace.isIntegral_iff (u : F)).mpr fun v => (ha v).le
  have hj : IsIntegral ℤ (u : F)⁻¹ := (FinPlace.isIntegral_iff _).mpr fun v => by
    simp [ha]
  refine ⟨⟨⟨u,hi⟩, ⟨_,hj⟩, ?_, ?_⟩, rfl⟩
  · exact Subtype.ext (mul_inv_cancel₀ u.ne_zero)
  · exact Subtype.ext (inv_mul_cancel₀ u.ne_zero)

namespace Envelope

variable {E : IntermediateField ℚ ℂ_[p]} [NumberField E] [Normal ℚ E]
  (hE : normalClosure ℚ F ℂ_[p] ≤ E)

lemma conjugate (σ τ : F →+* ℂ_[p]) :
    ∃ g : E ≃ₐ[ℚ] E, ∀ x : F, g (up hE σ x) = up hE τ x := by
  let : Algebra F E := (up hE σ).toAlgebra
  let ψ := (up hE τ).toRatAlgHom.liftNormal E
  refine ⟨AlgEquiv.ofBijective ψ ψ.bijective, fun x => ?_⟩
  exact (up hE τ).toRatAlgHom.liftNormal_commutes E x

lemma descend (σ : F →+* ℂ_[p]) (y : Eˣ) (hy : y ∈ PUnits E p)
    (hinv : ∀ g : E ≃ₐ[ℚ] E, (∀ x : F, g (up hE σ x) = up hE σ x) → g y = y)
    (hzero : ∀ g : E ≃ₐ[ℚ] E, weight (g y : ℂ_[p]) = 0) :
    ∃ b : (𝓞 F)ˣ, up hE σ (unitVal b) = (y : E) := by
  let : Algebra F E := (up hE σ).toAlgebra
  have : IsGalois ℚ E := .mk
  have : IsGalois F E := IsGalois.tower_top_of_isGalois ℚ F E
  have : FiniteDimensional F E := Module.Finite.right ℚ F E
  obtain ⟨u,hu⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := F) (y : E)).mpr
    (fun g => hinv (g.restrictScalars ℚ) (fun x => g.commutes x))
  change up hE σ u = (y : E) at hu
  have hn : u ≠ 0 := (map_ne_zero (up hE σ)).mp (hu.symm ▸ y.ne_zero)
  let a := Units.mk0 _ hn
  have he : Units.map (up hE σ).toMonoidHom a = y := Units.ext hu
  have hm : a ∈ PUnits F p := (map_mem_SUnits (up hE σ) a).mp (he.symm ▸ hy)
  have hz (τ : F →+* ℂ_[p]) : weight (τ a) = 0 := by
    obtain ⟨g,hg⟩ := conjugate hE σ τ
    have H := hzero g
    rw [← hu, hg, up_apply] at H
    exact H
  obtain ⟨b,hb⟩ := unit_of_weight hm hz
  exact ⟨b, (congrArg (up hE σ) hb).trans hu⟩

end Envelope
end TruthMines.RegulatorFields
