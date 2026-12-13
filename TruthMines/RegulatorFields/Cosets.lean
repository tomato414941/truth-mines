module

public import TruthMines.RegulatorFields.Euler
import TruthMines.RegulatorFields.FractionSpan

/-!
# Coset separation over a field of parameters

The span of weights from a subgroup is a ring over the additive field.
After clearing denominators in that ring, projections on cosets isolate
terms in different cosets. This works even for nonprimitive subgroups.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.Parameters

open IntermediateField
open scoped Classical

variable {k K V ι : Type} [Field k] [Field K] [CharZero K] [Algebra k K]
  [AddCommGroup V] [Module ℚ V] {Λ : Submodule ℤ V} {W : Submodule ℚ K}
  (C : Parameters k Λ W) {L L' : Submodule ℤ V} {U U' : Submodule ℚ K}

lemma eta_mem {v : V} (hv : v ∈ L) : C.η v ∈ C.field L U :=
  ((C.field_le_iff L U _).mp le_rfl).1 _ hv

lemma chi_mem {x : K} (hx : x ∈ U) : C.χ x ∈ C.field L U :=
  ((C.field_le_iff L U _).mp le_rfl).2 _ hx

lemma mono (hL : L ≤ L') (hU : U ≤ U') : C.field L U ≤ C.field L' U' :=
  (C.field_le_iff _ _ _).mpr ⟨fun _ h => C.eta_mem (hL h), fun _ h => C.chi_mem (hU h)⟩

private def groupRing (L : Submodule ℤ V) : Submodule C.additive K :=
  Submodule.span C.additive (Set.range fun v : L => C.η v)

private lemma groupRing_mul (hL : L ≤ Λ) : MultiplicativeSpan (C.groupRing L) := by
  apply MultiplicativeSpan.of_generators
  · exact Submodule.subset_span ⟨0,C.zero⟩
  · intro i j
    exact Submodule.subset_span ⟨i+j,C.add _ (hL i.property) _ (hL j.property)⟩

private lemma fraction (hL : L ≤ Λ) (hU : U ≤ W) (x : C.field L U) :
    ∃ d ∈ C.groupRing L, d ≠ 0 ∧ d * (x : K) ∈ C.groupRing L := by
  have hs := C.groupRing_mul hL
  refine hs.denominator (k := k) (s := C.η '' (L : Set V) ∪ C.χ '' (U : Set K)) ?_ x.property
  rintro _ (⟨v,hv,rfl⟩ | ⟨z,hz,rfl⟩)
  · exact Submodule.subset_span ⟨⟨v,hv⟩,rfl⟩
  · exact hs.constant ⟨C.χ z,subset_adjoin k _ ⟨z,hU hz,rfl⟩⟩

private lemma coset_projection (hL : L ≤ Λ) (a : V) :
    ∃ f : K →ₗ[C.additive] K, ∀ v ∈ Λ, ∀ x ∈ C.groupRing L,
      f (x * C.η v) = if v - a ∈ L then x * C.η v else 0 := by
  obtain ⟨f,hf⟩ := extend_assignment C.eta_independent fun l : Λ =>
    if (l : V) - a ∈ L then C.η l else 0
  refine ⟨f, fun v hv x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨l,hl⟩,rfl⟩ := hx
    have he : l + v - a ∈ L ↔ v - a ∈ L := by
      rw [add_sub_assoc]
      exact L.add_mem_iff_right hl
    have ht := hf ⟨l + v,Λ.add_mem (hL hl) hv⟩
    change f (C.η (l+v)) = if l + v - a ∈ L then C.η (l+v) else 0 at ht
    rw [C.add _ (hL hl) _ hv, if_congr he rfl rfl] at ht
    exact ht
  | zero => simp
  | add x y _ _ ih jh =>
    rw [add_mul, map_add, ih, jh]
    split <;> simp
  | smul t x _ ih =>
    rw [smul_mul_assoc, map_smul, ih]
    split <;> simp

theorem cosets (hL : L ≤ Λ) (hU : U ≤ W) {r : ι → V}
    (hr : ∀ i, r i ∈ Λ) (hs : ∀ i j, r i - r j ∈ L → i = j) :
    LinearIndependent (C.field L U) (C.η ∘ r) := by
  refine linearIndependent_iff'.mpr fun s c hc i hi => ?_
  obtain ⟨d,_,hd,hy⟩ := (C.groupRing_mul hL).clear s (fun j => (c j : K))
    (fun j => C.fraction hL hU (c j))
  obtain ⟨f,hf⟩ := C.coset_projection hL (r i)
  have he : ∑ j ∈ s, f (d * (c j : K) * C.η (r j)) = 0 := by
    simp only [← map_sum, mul_assoc, ← Finset.mul_sum]
    change f (d * (∑ j ∈ s, c j • (C.η ∘ r) j)) = 0
    rw [hc, mul_zero, map_zero]
  rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji =>
    (hf _ (hr j) _ (hy j hj)).trans (ite_eq_right (mt (hs j i) hji))),
    hf _ (hr i) _ (hy i hi), ite_eq_left (by rw [sub_self]; exact L.zero_mem)] at he
  have hz := (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (C.ne _ (hr i)))).resolve_left hd
  exact Subtype.ext hz

end TruthMines.RegulatorFields.Parameters
