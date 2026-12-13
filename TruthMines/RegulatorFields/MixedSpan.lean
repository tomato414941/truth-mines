module

public import TruthMines.RegulatorFields.MixedMonomials
public import TruthMines.RegulatorFields.FractionSpan

/-!
# The relative algebra of mixed monomials

Over the common parameters, products of a coset character and an
ordinary monomial span a ring. It contains the entire second set of
generators, even when some coset characters have powers in the base.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.Parameters

open IntermediateField
open scoped Classical

variable {k K V ι ι' : Type} [Field k] [Field K] [CharZero K] [Algebra k K]
  [AddCommGroup V] [Module ℚ V] {Λ : Submodule ℤ V} {W : Submodule ℚ K}
  (C : Parameters k Λ W) {L M : Submodule ℤ V} {U T : Submodule ℚ K}

private lemma chi_linear (S : Submodule (C.field L U) K) {x : ι' → K}
    (hx : ∀ i, C.χ (x i) ∈ S) {z : K} (hz : z ∈ Submodule.span ℚ (Set.range x)) :
    C.χ z ∈ S := by
  induction hz using Submodule.span_induction with
  | mem z hz => obtain ⟨j,rfl⟩ := hz; exact hx j
  | zero => rw [map_zero]; exact S.zero_mem
  | add z y _ _ ih jh => rw [map_add]; exact S.add_mem ih jh
  | smul a z _ ih =>
    rw [map_smul, Rat.smul_def]
    exact S.smul_mem (⟨↑a,SubfieldClass.ratCast_mem _ a⟩ : C.field L U) ih

theorem mixed_span (hM : M ≤ Λ)
    {r : ι → V} (hr : ∀ i, r i ∈ M) (hc : ∀ v ∈ M, ∃ i, v - r i ∈ L ⊓ M)
    {x : ι' → K} (hb : ∀ z ∈ T, ∃ y ∈ Submodule.span ℚ (Set.range x), z - y ∈ U ⊓ T) :
    let S := Submodule.span (C.field (L ⊓ M) (U ⊓ T)) (Set.range (C.mixed r x))
    MultiplicativeSpan S ∧ C.η '' (M : Set V) ∪ C.χ '' (T : Set K) ⊆ S := by
  let F := C.field (L ⊓ M) (U ⊓ T)
  let S := Submodule.span F (Set.range (C.mixed r x))
  have hs (v) (hv : v ∈ M) (m) : C.η v * C.powers x m ∈ S := by
    obtain ⟨i,hi⟩ := hc v hv
    let c : F := ⟨C.η (v - r i), C.eta_mem hi⟩
    have e : c • C.mixed r x (i,m) = C.η v * C.powers x m := by
      change C.η (v - r i) * (C.η (r i) * C.powers x m) = _
      rw [← mul_assoc, ← C.add _ (hM hi.2) _ (hM (hr i)), sub_add_cancel]
    rw [← e]
    exact S.smul_mem c (Submodule.subset_span (Set.mem_range_self _))
  have hp (m) : C.powers x m ∈ S := by
    simpa only [C.zero, one_mul] using hs _ M.zero_mem m
  have hm : MultiplicativeSpan S := by
    apply MultiplicativeSpan.of_generators
    · simpa only [C.powers_zero] using hp 0
    · rintro ⟨i,a⟩ ⟨j,b⟩
      change C.η (r i) * C.powers x a * (C.η (r j) * C.powers x b) ∈ S
      rw [mul_mul_mul_comm, ← C.add _ (hM (hr i)) _ (hM (hr j)), ← C.powers_add]
      exact hs _ (M.add_mem (hr i) (hr j)) _
  refine ⟨hm,?_⟩
  rintro _ (⟨v,hv,rfl⟩ | ⟨z,hz,rfl⟩)
  · change C.η v ∈ S
    simpa only [C.powers_zero, mul_one] using hs v hv 0
  · change C.χ z ∈ S
    obtain ⟨y,hy,he⟩ := hb z hz
    have hw : C.χ (z-y) ∈ S := hm.constant ⟨_,C.chi_mem he⟩
    have hg : C.χ y ∈ S := C.chi_linear S
      (fun j => by simpa only [C.powers_single] using hp (Finsupp.single j 1)) hy
    simpa only [← map_add, sub_add_cancel] using S.add_mem hw hg

end TruthMines.RegulatorFields.Parameters
