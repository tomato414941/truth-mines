module

public import TruthMines.RegulatorFields.Generated

/-!
# Representatives over the shared part

We keep every coset on the multiplicative side. On the additive
side it suffices to lift a basis of the image in the quotient.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open scoped Classical

variable {V K : Type} [AddCommGroup V] [Field K] [CharZero K]

lemma coset_representatives (L M : Submodule ℤ V) :
    ∃ (ι : Type) (r : ι → V), (∀ i, r i ∈ M) ∧ (∀ i j, r i - r j ∈ L → i = j) ∧
      ∀ v ∈ M, ∃ i, v - r i ∈ L ⊓ M := by
  let N := M.map L.mkQ
  choose r hr he using fun i : N => Submodule.mem_map.mp i.property
  refine ⟨N,r,hr,fun i j h => ?_,fun v hv => ?_⟩
  · apply Subtype.ext
    rw [← he i, ← he j, Submodule.mkQ_apply, Submodule.mkQ_apply]
    exact (Submodule.Quotient.eq L).mpr h
  · let i : N := ⟨_, Submodule.mem_map.mpr ⟨v,hv,rfl⟩⟩
    exact ⟨i, (Submodule.Quotient.eq L).mp (he i).symm, M.sub_mem hv (hr i)⟩

lemma quotient_basis (U T : Submodule ℚ K) :
    ∃ (ι : Type) (x : ι → K), (∀ i, x i ∈ T) ∧ LinearIndependent ℚ (U.mkQ ∘ x) ∧
      ∀ z ∈ T, ∃ y ∈ Submodule.span ℚ (Set.range x), z - y ∈ U ⊓ T := by
  let N := T.map U.mkQ
  let b := Module.Free.chooseBasis ℚ N
  choose x hx he using fun i => Submodule.mem_map.mp (b i).property
  have eq : U.mkQ ∘ x = N.subtype ∘ b := funext he
  refine ⟨_,x,hx,?_,fun z hz => ?_⟩
  · rw [eq]
    exact b.linearIndependent.map' N.subtype (Submodule.ker_subtype N)
  · have hm : Submodule.map U.mkQ (Submodule.span ℚ (Set.range x)) = N := by
      rw [Submodule.map_span, ← Set.range_comp, eq, Parameters.span_basis b]
    have hn : U.mkQ z ∈ N := Submodule.mem_map.mpr ⟨z,hz,rfl⟩
    rw [← hm] at hn
    obtain ⟨y,hy,hey⟩ := Submodule.mem_map.mp hn
    have ht : Submodule.span ℚ (Set.range x) ≤ T := Submodule.span_le.mpr (Set.range_subset_iff.mpr hx)
    exact ⟨y,hy,(Submodule.Quotient.eq U).mp hey.symm,T.sub_mem hz (ht hy)⟩

end TruthMines.RegulatorFields
