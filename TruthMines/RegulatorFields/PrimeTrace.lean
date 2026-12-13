module

public import TruthMines.RegulatorFields.RowTransfer
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Trace vectors without a choice of deleted row

The full rational matrix has column sums one. Removing the trivial
quotient subtracts one from its trace, independently of the coordinates
used to display the augmented representation.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open Core.NumberTheory.Arith Core.NumberTheory.Transcendence.PadicLogarithms
open NumberField IntermediateField Matrix Envelope
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {E : IntermediateField ℚ ℂ_[p]} (hE : normalClosure ℚ F ℂ_[p] ≤ E)
  (g : E ≃ₐ[ℚ] E)

/-- The (v,w) entry is the proportion of the embeddings inducing w
whose preimages under g induce v. -/
def primeMatrix : Matrix (PPlace F p) (PPlace F p) ℚ :=
  Matrix.of fun v w => ∑ σ : NormLog.Fiber v,
    if PPlace.ofHom p (move hE g σ.val) = w then (w.val.deg : ℚ)⁻¹ else 0

def primeTrace : ℚ := (primeMatrix hE g).trace - 1

private def permutation : Equiv.Perm (F →+* ℂ_[p]) where
  toFun := move hE g
  invFun := move hE g⁻¹
  left_inv σ := by rw [← move_mul, inv_mul_cancel]; ext; rfl
  right_inv σ := by rw [← move_mul, mul_inv_cancel]; ext; rfl

lemma sum_primeMatrix (w : PPlace F p) : ∑ v, primeMatrix hE g v w = 1 := by
  let f (σ : F →+* ℂ_[p]) := if PPlace.ofHom p σ = w then (w.val.deg : ℚ)⁻¹ else 0
  calc
    _ = ∑ σ, f (move hE g σ) :=
      Fintype.sum_fiberwise (PPlace.ofHom p) (f ∘ move hE g)
    _ = ∑ σ, f σ := Equiv.sum_comp (permutation hE g) f
    _ = ∑ _ : NormLog.Fiber w, (w.val.deg : ℚ)⁻¹ := by
      unfold f
      rw [← Finset.sum_filter]
      simpa only [Finset.subtype_univ] using
        (Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
          (p := fun σ : F →+* ℂ_[p] => PPlace.ofHom p σ = w)
          (fun _ => (w.val.deg : ℚ)⁻¹)).symm
    _ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
        show Nat.card (NormLog.Fiber w) = w.val.deg from w.card_fiber ℂ_[p],
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr w.val.deg_pos.ne')]

namespace Data

variable {I : Type} [Fintype I] [DecidableEq I] (D : Data F p I)

omit [Fintype I] in
lemma transfer_apply (i j : I) :
    D.transfer hE g i j = primeMatrix hE g (D.row i).val (D.row j).val -
      primeMatrix hE g (D.row i).val D.omitRow := by
  simp only [transfer, primeMatrix, of_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  generalize PPlace.ofHom p (move hE g σ.val) = w
  by_cases hw : w = D.omitRow
  · subst w
    simp [extendRow, (D.row j).property.symm]
  · have he : j = D.row.symm ⟨w,hw⟩ ↔ w = (D.row j).val := by
      rw [← Equiv.apply_eq_iff_eq D.row, Equiv.apply_symm_apply, Subtype.ext_iff, eq_comm]
    rw [extendRow, dite_eq_left hw, ite_eq_right hw, sub_zero, if_congr he rfl rfl]
    split
    · next hj => rw [hj, mul_one]
    · rw [mul_zero]

lemma trace_transfer : (D.transfer hE g).trace = primeTrace hE g := by
  let P := primeMatrix hE g
  let z (v) := P v v - P v D.omitRow
  have he : (D.transfer hE g).trace = ∑ i, z (D.row i).val :=
    Finset.sum_congr rfl fun i _ => D.transfer_apply hE g i i
  rw [he, Equiv.sum_comp D.row (fun v => z v.val)]
  have hs := Fintype.sum_subtype_add_sum_subtype (· = D.omitRow) z
  let : Fintype {v // v = D.omitRow} := Subtype.fintype (fun v => v = D.omitRow)
  have hz : ∑ v : {v // v = D.omitRow}, z v.val = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    simp [z, v.property]
  rw [hz, zero_add] at hs
  rw [hs, show (∑ v, z v) = ∑ v, (P v v - P v D.omitRow) from rfl,
    Finset.sum_sub_distrib, show (∑ v, P v D.omitRow) = 1 from sum_primeMatrix hE g _]
  rfl

end Data
end TruthMines.RegulatorFields
