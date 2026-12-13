module

public import TruthMines.RegulatorFields.MixedSpan
public import TruthMines.RegulatorFields.FractionDisjoint
import TruthMines.RegulatorFields.Representatives

/-!
# Disjointness and intersections of parameter fields

Over the simultaneous intersection of the integral lattices and the
rational spaces, the two parameter fields are linearly disjoint. In
particular, that field is their full intersection.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

/-- Linear disjointness over a specified common intermediate field. -/
def DisjointOver (F A B : IntermediateField k K) : Prop :=
  ∃ (ha : F ≤ A) (hb : F ≤ B), (extendScalars ha).LinearDisjoint (extendScalars hb)

theorem DisjointOver.intersection {F A B : IntermediateField k K} (h : DisjointOver F A B) :
    A ⊓ B = F := by
  obtain ⟨ha,hb,hd⟩ := h
  have he := hd.inf_eq_bot
  rw [extendScalars_inf, ← F.extendScalars_self] at he
  simpa only [extendScalars_restrictScalars] using congrArg (restrictScalars k) he

namespace Parameters

variable {V : Type} [CharZero K] [AddCommGroup V] [Module ℚ V]
  {Λ : Submodule ℤ V} {W : Submodule ℚ K}
  (C : Parameters k Λ W) {L M : Submodule ℤ V} {U T : Submodule ℚ K}

theorem disjoint (hL : L ≤ Λ) (hU : U ≤ W) (hM : M ≤ Λ) (hT : T ≤ W) :
    DisjointOver (C.field (L ⊓ M) (U ⊓ T)) (C.field L U) (C.field M T) := by
  obtain ⟨ι,r,hr,hs,hc⟩ := coset_representatives L M
  obtain ⟨ι',x,hx,hi,hb⟩ := quotient_basis U T
  obtain ⟨hm,hg⟩ := C.mixed_span hM hr hc hb
  have ht := C.mixed_independent hL hU (fun i => hM (hr i)) hs (fun j => hT (hx j)) hi
  refine ⟨C.mono inf_le_left inf_le_left,C.mono inf_le_right inf_le_right,?_⟩
  apply hm.disjoint
  · exact ht
  · intro b
    exact hm.denominator hg b.property

theorem intersection (hL : L ≤ Λ) (hU : U ≤ W) (hM : M ≤ Λ) (hT : T ≤ W) :
    C.field L U ⊓ C.field M T = C.field (L ⊓ M) (U ⊓ T) :=
  (C.disjoint hL hU hM hT).intersection

end Parameters
end TruthMines.RegulatorFields
