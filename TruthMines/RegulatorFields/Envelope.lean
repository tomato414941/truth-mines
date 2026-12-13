module

public import TruthMines.RegulatorFields.LocalNorm
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.Galois.Basic
import TruthMines.Core.NumberTheory.Arith.Local.CpEmb

/-!
# A finite normal field containing the embeddings

Use a normal closure inside the completed algebraic closure. The
decomposition group is the norm stabilizer. Its orbits on embeddings
of any subfield are the fibers defining the local norm logarithms.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open Core.NumberTheory.Arith Core.NumberTheory.Transcendence.PadicLogarithms
open NumberField IntermediateField
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

lemma exists_envelope (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] :
    ∃ E : IntermediateField ℚ ℂ_[p], NumberField E ∧ Normal ℚ E ∧
      normalClosure ℚ F ℂ_[p] ≤ E := by
  let E := normalClosure ℚ F ℂ_[p]
  have h : IsNormalClosure ℚ F E :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun x => IsAlgClosed.splits _)
  exact ⟨E, NumberField.of_module_finite ℚ E, h.normal, le_rfl⟩

namespace Envelope

variable {E : IntermediateField ℚ ℂ_[p]} (hE : normalClosure ℚ F ℂ_[p] ≤ E)

/-- Lift an embedding to the chosen finite normal field. -/
def up (σ : F →+* ℂ_[p]) : F →+* E :=
  σ.codRestrict E fun x => hE (σ.toRatAlgHom.fieldRange_le_normalClosure ⟨x,rfl⟩)

@[simp] lemma up_apply (σ : F →+* ℂ_[p]) (x : F) : (up hE σ x : ℂ_[p]) = σ x := rfl

/-- Postcomposition, with values returned to the completed algebraic closure. -/
def move (g : E ≃ₐ[ℚ] E) (σ : F →+* ℂ_[p]) : F →+* ℂ_[p] :=
  E.val.toRingHom.comp (g.toRingEquiv.toRingHom.comp (up hE σ))

lemma move_apply (g : E ≃ₐ[ℚ] E) (σ : F →+* ℂ_[p]) (x : F) :
    move hE g σ x = (g (up hE σ x) : ℂ_[p]) := rfl

lemma move_mul (g k : E ≃ₐ[ℚ] E) (σ : F →+* ℂ_[p]) :
    move hE (g*k) σ = move hE g (move hE k σ) := by
  ext x
  exact congrArg (fun z : E => (g z : ℂ_[p])) (Subtype.ext (show
    (k (up hE σ x) : ℂ_[p]) = (up hE (move hE k σ) x : ℂ_[p]) from rfl))

/-- The decomposition group at the given embedding of E. -/
def decomp (E : IntermediateField ℚ ℂ_[p]) : Subgroup (E ≃ₐ[ℚ] E) where
  carrier := {g | ∀ x : E, ‖(g x : ℂ_[p])‖ = ‖(x : ℂ_[p])‖}
  one_mem' := fun _ => rfl
  mul_mem' := fun {g k} hg hk x => (hg (k x)).trans (hk x)
  inv_mem' := fun {g} hg x => by
    simpa using (hg (g⁻¹ x)).symm

lemma move_decomp (δ : decomp E) (σ : F →+* ℂ_[p]) :
    PPlace.ofHom p (move hE δ.val σ) = PPlace.ofHom p σ := by
  apply (PPlace.ofHom_eq_iff _ _).mpr
  intro x
  rw [PPlace.abv_ofHom]
  exact δ.property (up hE σ x)

variable [Normal ℚ E]

/-- Every embedding of E into the completed algebraic closure comes
from a unique automorphism of E. -/
def embeddings (E : IntermediateField ℚ ℂ_[p]) [Normal ℚ E] :
    (E ≃ₐ[ℚ] E) ≃ (E →+* ℂ_[p]) where
  toFun g := E.val.toRingHom.comp g.toRingEquiv.toRingHom
  invFun σ := σ.toRatAlgHom.restrictNormal' E
  left_inv g := by
    ext x
    exact (E.val.toRingHom.comp g.toRingEquiv.toRingHom).toRatAlgHom.restrictNormal_commutes E x
  right_inv σ := by
    ext x
    exact σ.toRatAlgHom.restrictNormal_commutes E x

open scoped Core.NumberTheory.Arith.Local in
lemma transitive {σ τ : F →+* ℂ_[p]} (h : PPlace.ofHom p σ = PPlace.ofHom p τ) :
    ∃ δ : decomp E, move hE δ.val σ = τ := by
  obtain ⟨g,hg⟩ := (Local.ofHom_cp_eq_iff σ τ).mp h
  let f := (MulSemiringAction.toRingHom (Local.GQp p) ℂ_[p] g).toRatAlgHom
  let δ := f.restrictNormal' E
  have he (x : E) : (δ x : ℂ_[p]) = g • (x : ℂ_[p]) :=
    f.restrictNormal_commutes E x
  have hd : δ ∈ decomp E := fun x => (congrArg (‖·‖) (he x)).trans (Local.norm_smul_cp g _)
  exact ⟨⟨δ,hd⟩, RingHom.ext fun x => (he (up hE σ x)).trans (hg x)⟩

end Envelope
end TruthMines.RegulatorFields
