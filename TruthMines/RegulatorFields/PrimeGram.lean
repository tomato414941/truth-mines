module

public import TruthMines.RegulatorFields.PrimeTrace
public import TruthMines.RegulatorFields.Gram

/-!
# A sum of squares for the reduced prime trace

Partition the embeddings according to the induced prime over p.
The trace at h g⁻¹ plus one is a weighted count of embeddings for
which g and h give the same prime. This is the Gram matrix for
the incidence vectors of the prime fibers.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open Core.NumberTheory.Arith Core.NumberTheory.Transcendence.PadicLogarithms
open NumberField IntermediateField Envelope
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {E : IntermediateField ℚ ℂ_[p]} (hE : normalClosure ℚ F ℂ_[p] ≤ E)

lemma trace_embeddings (a : E ≃ₐ[ℚ] E) :
    primeTrace hE a + 1 = ∑ σ : F →+* ℂ_[p],
      if PPlace.ofHom p (move hE a σ) = PPlace.ofHom p σ then
        ((PPlace.ofHom p σ).val.deg : ℚ)⁻¹ else 0 := by
  rw [primeTrace, sub_add_cancel, Matrix.trace, ← Fintype.sum_fiberwise (PPlace.ofHom p)]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold primeMatrix
  rw [Matrix.diag_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [σ.property]

def primeIndicator (z : (F →+* ℂ_[p]) × PPlace F p) (g : E ≃ₐ[ℚ] E) : ℚ :=
  if PPlace.ofHom p (move hE g z.1) = z.2 then 1 else 0

lemma prime_gram (g h : E ≃ₐ[ℚ] E) :
    primeTrace hE (h*g⁻¹) + 1 = ∑ z : (F →+* ℂ_[p]) × PPlace F p,
      (z.2.val.deg : ℚ)⁻¹ * (primeIndicator hE z g * primeIndicator hE z h) := by
  rw [trace_embeddings, ← Equiv.sum_comp (moveEquiv hE g), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change (if PPlace.ofHom p (move hE (h*g⁻¹) (move hE g σ)) = PPlace.ofHom p (move hE g σ)
    then ((PPlace.ofHom p (move hE g σ)).val.deg : ℚ)⁻¹ else 0) = _
  rw [← move_mul, inv_mul_cancel_right,
    Fintype.sum_eq_single (PPlace.ofHom p (move hE g σ))]
  · simp [primeIndicator]
  · intro v hv
    simp [primeIndicator, Ne.symm hv]

variable [NumberField E]

def fiberSum {R : Type} [AddCommMonoid R] (t : (E ≃ₐ[ℚ] E) → R)
    (σ : F →+* ℂ_[p]) (v : PPlace F p) : R :=
  ∑ g, if PPlace.ofHom p (move hE g σ) = v then t g else 0

theorem trace_energy {t : (E ≃ₐ[ℚ] E) → ℚ} (ht : ∑ g, t g = 0) :
    energy t (primeTrace hE) = 0 ↔ ∀ σ v, fiberSum hE t σ v = 0 := by
  have hb (z : (F →+* ℂ_[p]) × PPlace F p) : 0 < (z.2.val.deg : ℚ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr z.2.val.deg_pos)
  rw [energy_iff ht hb (prime_gram hE)]
  simp only [Prod.forall, primeIndicator, fiberSum, mul_ite, mul_one, mul_zero]

end TruthMines.RegulatorFields
