module

public import TruthMines.RegulatorFields.SubfieldCharacters
public import TruthMines.RegulatorFields.Invariance
public import TruthMines.RegulatorFields.SignLattice

/-!
# Realizing singleton and triple weights by small split fields

Each individual nontrivial sign comes from a quadratic field. For the
three nontrivial signs in a plane, the sum is the trace for the field
fixed by the intersection of two kernels. This is a biquadratic field.
All these fields split completely at the specified prime.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open Core.NumberTheory.Arith Core.NumberTheory.Transcendence.PadicLogarithms
open NumberField IntermediateField
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

def System.small (s : System p) : Prop :=
  Normal ℚ s.F ∧ (Module.finrank ℚ s.F = 2 ∨ Module.finrank ℚ s.F = 4) ∧
    (∀ g : s.F ≃ₐ[ℚ] s.F, g^2 = 1) ∧
    Nat.card (PrimeAbove s.F p) = Module.finrank ℚ s.F

lemma primes_card (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] :
    Nat.card (PrimeAbove F p) = Fintype.card (PPlace F p) := by
  rw [← Nat.card_congr (primeAboveEquiv F p),Nat.card_eq_fintype_card]

namespace Envelope

private lemma exponent {K : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (H : Subgroup (K ≃ₐ[ℚ] K)) [H.Normal] (he : ∀ g : K ≃ₐ[ℚ] K, g^2 ∈ H) :
    ∀ g : fixedField H ≃ₐ[ℚ] fixedField H, g^2 = 1 := by
  intro g
  have : Normal ℚ (fixedField H) := (IsGalois.of_fixedField_normal_subgroup H).to_normal
  obtain ⟨σ,rfl⟩ := AlgEquiv.restrictNormalHom_surjective K g
  rw [← map_pow]
  ext x
  exact ((σ^2).restrictNormal_commutes (fixedField H) x).trans (x.property ⟨_,he σ⟩)

variable {E : IntermediateField ℚ ℂ_[p]} [NumberField E] [IsGalois ℚ E]

private lemma realize (H : Subgroup (E ≃ₐ[ℚ] E)) [H.Normal] (hD : decomp E ≤ H)
    (he : ∀ g : E ≃ₐ[ℚ] E, g^2 ∈ H) {m : ℕ} (hm : m = 2 ∨ m = 4)
    {w : (E ≃ₐ[ℚ] E) → ℚ} (hw : ∀ g, w g + 1 = if g ∈ H then (m : ℚ) else 0)
    (hs : ∑ g, w g = 0) :
    ∃ (s : System p) (h : normalClosure ℚ s.F ℂ_[p] ≤ E),
      s.small ∧ primeTrace h = w := by
  obtain ⟨hd,ht⟩ := identify H hD hw hs
  let F := fixedField H
  let : Fintype (PrimeAbove F p) := Fintype.ofEquiv _ (primeAboveEquiv F p)
  let v := primeAboveEquiv F p (Classical.arbitrary _)
  obtain ⟨d,n,_,_,hp,hg⟩ := Deletion.admissible v v
  refine ⟨d.system hp hg,contains F,⟨?_,?_,exponent H he,?_⟩,ht⟩
  · exact inferInstanceAs (Normal ℚ F)
  · change Module.finrank ℚ F = 2 ∨ Module.finrank ℚ F = 4
    rwa [hd]
  · have hi := hw 1
    rw [← ht,trace_identity, sub_add_cancel, ite_eq_left H.one_mem] at hi
    change Nat.card (PrimeAbove F p) = Module.finrank ℚ F
    rw [primes_card,hd]
    exact Nat.cast_injective (R := ℚ) hi

open Signs in
theorem realize_elementary {w : (E ≃ₐ[ℚ] E) → ℚ} (hw : w ∈ elementary (decomp E)) :
    ∃ (s : System p) (h : normalClosure ℚ s.F ℂ_[p] ≤ E),
      s.small ∧ primeTrace h = w := by
  rcases hw with ⟨a,ha,rfl⟩|⟨a,b,ha,hb,hc,rfl⟩
  · refine realize a.val.ker (fun _ hg => a.property _ hg) (fun g => ?_)
      (Or.inl rfl) (fun g => ?_) (Signs.sum ha)
    · rw [MonoidHom.mem_ker, map_pow, Int.units_sq]
    · rw [MonoidHom.mem_ker]
      rcases Int.units_eq_one_or (a.val g) with h|h <;> norm_num [Signs.weight,h]
  · refine realize (a.val.ker ⊓ b.val.ker)
      (fun _ hg => ⟨a.property _ hg,b.property _ hg⟩) (fun g => ?_)
      (Or.inr rfl) (fun g => ?_) ?_
    · simp [Subgroup.mem_inf, MonoidHom.mem_ker,map_pow,Int.units_sq]
    · rw [Pi.add_apply,Pi.add_apply,weight_mul,Subgroup.mem_inf,MonoidHom.mem_ker,
        MonoidHom.mem_ker]
      rcases Int.units_eq_one_or (a.val g) with h|h <;>
        rcases Int.units_eq_one_or (b.val g) with k|k <;> norm_num [Signs.weight,h,k]
    · simp only [Pi.add_apply, Finset.sum_add_distrib, Signs.sum ha, Signs.sum hb,
        Signs.sum hc,add_zero]

end Envelope
end TruthMines.RegulatorFields
