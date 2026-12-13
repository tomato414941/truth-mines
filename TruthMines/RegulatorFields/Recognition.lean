module

public import TruthMines.RegulatorFields.MixedMonomials

/-!
# Recovering the two parameter subgroups

Membership of a character tests the actual lattice, even in the
presence of all additive parameters. Membership of an additive
coordinate likewise tests the rational subspace.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.Parameters

open IntermediateField

variable {k K V : Type} [Field k] [Field K] [CharZero K] [Algebra k K]
  [AddCommGroup V] [Module ℚ V] {Λ : Submodule ℤ V} {W : Submodule ℚ K}
  (C : Parameters k Λ W) {L M : Submodule ℤ V} {U T : Submodule ℚ K}

theorem eta_mem_iff (hL : L ≤ Λ) (hU : U ≤ W) {v : V} (hv : v ∈ Λ) :
    C.η v ∈ C.field L U ↔ v ∈ L := by
  refine ⟨fun h => ?_, fun h => C.eta_mem h⟩
  by_contra hn
  let r : Fin 2 → V := ![v,0]
  have hr : ∀ i, r i ∈ Λ := Fin.forall_fin_two.mpr ⟨hv,Λ.zero_mem⟩
  have hs : ∀ i j, r i - r j ∈ L → i = j := by
    simp [Fin.forall_fin_two, r, hn]
  have hi := (linearIndependent_fin2.mp (C.cosets hL hU hr hs)).2 ⟨_,h⟩
  apply hi
  change C.η v * C.η 0 = C.η v
  rw [C.zero, mul_one]

theorem chi_mem_iff (hL : L ≤ Λ) (hU : U ≤ W) {z : K} (hz : z ∈ W) :
    C.χ z ∈ C.field L U ↔ z ∈ U := by
  refine ⟨fun h => ?_,fun h => C.chi_mem h⟩
  by_contra hn
  have hi : LinearIndependent ℚ (U.mkQ ∘ (fun _ : Unit => z)) := by
    exact linearIndependent_unique_iff.mpr (mt (Submodule.Quotient.mk_eq_zero U).mp hn)
  have ht := C.independent_modulo hL hU (fun _ => hz) hi
  exact ht.transcendental () (isAlgebraic_algebraMap (A := K) (⟨_,h⟩ : C.field L U))

theorem recognizes (hL : L ≤ Λ) (hU : U ≤ W) (hM : M ≤ Λ) (hT : T ≤ W) :
    C.field L U ≤ C.field M T ↔ L ≤ M ∧ U ≤ T := by
  rw [C.field_le_iff]
  refine ⟨fun ⟨he,hc⟩ => ⟨fun v hv => ?_, fun z hz => ?_⟩,
    fun ⟨hl,hu⟩ => ⟨fun _ h => C.eta_mem (hl h),fun _ h => C.chi_mem (hu h)⟩⟩
  · exact (C.eta_mem_iff hM hT (hL hv)).mp (he _ hv)
  · exact (C.chi_mem_iff hM hT (hU hz)).mp (hc _ hz)

end TruthMines.RegulatorFields.Parameters
