module

public import TruthMines.RegulatorFields.PrimeGram
import TruthMines.RegulatorFields.UnitDescent

/-!
# Grouping automorphisms by the induced embeddings

Separate an orbit sum at a prime into sums over transporters between
embeddings. Left translation carries one such transporter to another,
so the cardinalities agree.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.Envelope

open Core.NumberTheory.Arith Core.NumberTheory.Transcendence.PadicLogarithms
open NumberField IntermediateField
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {E : IntermediateField ℚ ℂ_[p]} [NumberField E] (hE : normalClosure ℚ F ℂ_[p] ≤ E)
  (σ τ : F →+* ℂ_[p])

def transporters : Finset (E ≃ₐ[ℚ] E) := Finset.univ.filter fun g => move hE g σ = τ

lemma transporter_iff (g : E ≃ₐ[ℚ] E) :
    g ∈ transporters hE σ τ ↔ move hE g σ = τ := by simp [transporters]

lemma transporter_pos : 0 < (transporters hE σ σ).card :=
  Finset.card_pos.mpr ⟨1,(transporter_iff _ _ _ _).mpr rfl⟩

lemma translate_transporters (h g : E ≃ₐ[ℚ] E) :
    g ∈ transporters hE σ τ ↔ h*g ∈ transporters hE σ (move hE h τ) := by
  rw [transporter_iff, transporter_iff, move_mul]
  have hi := (moveEquiv hE h).injective
  exact ⟨fun e => congrArg (move hE h) e, fun e => @hi (move hE g σ) τ e⟩

lemma sum_transporters {R : Type} [AddCommMonoid R] (t : (E ≃ₐ[ℚ] E) → R) (v : PPlace F p) :
    fiberSum hE t σ v = ∑ τ : NormLog.Fiber v, ∑ g ∈ transporters hE σ τ.val, t g := by
  let f (τ : F →+* ℂ_[p]) := ∑ g ∈ transporters hE σ τ, t g
  have he : (∑ τ : NormLog.Fiber v, f τ.val) =
      ∑ τ : F →+* ℂ_[p] with PPlace.ofHom p τ = v, f τ := by
    simpa only [Finset.subtype_univ] using
      (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := fun τ => PPlace.ofHom p τ = v) f)
  refine Eq.trans ?_ he.symm
  unfold f transporters fiberSum
  rw [Finset.sum_filter, ← Finset.sum_fiberwise Finset.univ (fun g => move hE g σ)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  split
  next h =>
    exact Finset.sum_congr rfl fun g hg => ite_eq_left
      (by rw [(Finset.mem_filter.mp hg).2, h])
  next h =>
    exact Finset.sum_eq_zero fun g hg => ite_eq_right
      (by rw [(Finset.mem_filter.mp hg).2]; exact h)

variable [Normal ℚ E]

lemma move_onto : ∃ g, move hE g σ = τ := by
  obtain ⟨g,hg⟩ := conjugate hE σ τ
  exact ⟨g, RingHom.ext fun x => congrArg Subtype.val (hg x)⟩

lemma card_transporters :
    (transporters hE σ τ).card = (transporters hE σ σ).card := by
  obtain ⟨h,rfl⟩ := move_onto hE σ τ
  exact (Finset.card_equiv (Equiv.mulLeft h) (translate_transporters hE σ σ h)).symm

end TruthMines.RegulatorFields.Envelope
