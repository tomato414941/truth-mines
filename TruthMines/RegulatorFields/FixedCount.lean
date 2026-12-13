module

public import TruthMines.RegulatorFields.PrimeGram
import TruthMines.RegulatorFields.TraceAction

/-!
# From permutation characters to prime traces

The reduced trace is the average of the reduced permutation character
over a decomposition-group coset. In particular it sees the entire
character at a completely split prime.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open Core.NumberTheory.Arith Core.NumberTheory.Transcendence.PadicLogarithms
open NumberField IntermediateField Envelope
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {E : IntermediateField ℚ ℂ_[p]} (hE : normalClosure ℚ F ℂ_[p] ≤ E)

/-- The permutation character of G on the embeddings of F. -/
def fixedCount (g : E ≃ₐ[ℚ] E) : ℚ :=
  ∑ σ : F →+* ℂ_[p], if move hE g σ = σ then 1 else 0

private lemma point_sum (σ : F →+* ℂ_[p]) (v : PPlace F p) :
    (∑ τ : NormLog.Fiber v, if τ.val = σ then (1 : ℚ) else 0) =
      if v = PPlace.ofHom p σ then 1 else 0 := by
  by_cases h : v = PPlace.ofHom p σ
  · subst v
    rw [Fintype.sum_eq_single (⟨σ,rfl⟩ : NormLog.Fiber (PPlace.ofHom p σ))
      (fun τ hn => ite_eq_right (mt Subtype.ext hn)), ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun τ _ => ite_eq_right
      (fun he => h (τ.property.symm.trans (congrArg (PPlace.ofHom p) he)))

variable [NumberField E] [Normal ℚ E]

theorem trace_average (g : E ≃ₐ[ℚ] E) :
    primeTrace hE g + 1 = (Fintype.card (decomp E) : ℚ)⁻¹ *
      ∑ δ : decomp E, fixedCount hE (δ.val * g) := by
  rw [trace_embeddings]
  unfold fixedCount
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp_rw [move_mul]
  have he := fiber_average hE (fun τ => if τ = σ then (1 : ℚ) else 0) (move hE g σ)
  rw [he, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), point_sum]
  split
  next h => rw [h, one_div]
  · rw [zero_div]

lemma trace_split (hs : decomp E = ⊥) (g : E ≃ₐ[ℚ] E) :
    primeTrace hE g + 1 = fixedCount hE g := by
  have he (δ : decomp E) : δ.val = 1 := show δ.val ∈ (⊥ : Subgroup (E ≃ₐ[ℚ] E)) from
    hs ▸ δ.property
  rw [trace_average]
  simp only [he, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ (show (Fintype.card (decomp E) : ℚ) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]

end TruthMines.RegulatorFields
