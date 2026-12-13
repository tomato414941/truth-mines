module

public import TruthMines.RegulatorFields.CofactorChart
public import Mathlib.Algebra.Algebra.Rat

/-!
# Changing a system of lifts

Replacing the prime columns by rational linear combinations of those
columns, then adding rational combinations of unit columns, preserves
the field of normalized coordinates. The argument works with every
intermediate field and keeps track of the projective field separately.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open Matrix IntermediateField

variable {k K I U : Type*} [Field k] [Field K] [Algebra k K]
  [Fintype I] [DecidableEq I]
  {A B : Matrix I I K} {b : U → I → K} (L : IntermediateField k K)

omit [DecidableEq I] in
lemma mulVec_mem (hA : ∀ i j, A i j ∈ L) {x : I → K} (h : ∀ i, x i ∈ L) (i : I) :
    (A *ᵥ x) i ∈ L :=
  L.sum_mem fun j _ => L.mul_mem (hA i j) (h j)

lemma invMulVec_mem (hA : ∀ i j, A i j ∈ L) (ha : A.det ≠ 0)
    {x : I → K} (h : ∀ i, x i ∈ L) (i : I) :
    (A⁻¹ *ᵥ x) i ∈ L := by
  have hd := det_mem L A hA
  have hc : (A.updateCol i x).det ∈ L := by
    refine det_mem _ _ fun j l => ?_
    rw [updateCol_apply]
    split <;> first | exact h _ | exact hA _ _
  rw [← cramer_apply, ← det_smul_inv_mulVec_eq_cramer _ _ (isUnit_iff_ne_zero.mpr ha),
    Pi.smul_apply, smul_eq_mul] at hc
  simpa only [mul_div_cancel_left₀ _ ha] using L.div_mem hc hd

lemma coord_transport (b : U → I → K) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (h : ∀ i j, (A⁻¹ * B) i j ∈ L) :
    (∀ u i, coord A b u i ∈ L) ↔ ∀ u i, coord B b u i ∈ L := by
  have he (u) : (A⁻¹ * B) *ᵥ coord B b u = coord A b u := by
    rw [← mulVec_mulVec, coord_spec hb, coord]
  constructor
  · intro hm u i
    have hn : (A⁻¹ * B).det ≠ 0 := by
      rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
      exact mul_ne_zero (inv_ne_zero ha) hb
    have ht := invMulVec_mem L h hn (hm u) i
    rwa [← he, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn), one_mulVec] at ht
  · intro hm u i
    rw [← he]
    exact mulVec_mem L h (hm u) i

variable [CharZero K]

omit [DecidableEq I] in
lemma span_mulVec_mem {C : Matrix I I K} (hc : ∀ u i, (C *ᵥ b u) i ∈ L)
    {x : I → K} (hx : x ∈ Submodule.span ℚ (Set.range b)) (i : I) :
    (C *ᵥ x) i ∈ L := by
  induction hx using Submodule.span_induction with
  | mem x h => obtain ⟨u,rfl⟩ := h; exact hc u i
  | zero => simp
  | add x y _ _ hx hy => rw [mulVec_add, Pi.add_apply]; exact L.add_mem hx hy
  | smul a x _ hx =>
    rw [mulVec_smul, Pi.smul_apply, Rat.smul_def]
    exact L.mul_mem (SubfieldClass.ratCast_mem L a) hx

/-- Translating the chosen lifts by rational combinations of units does
not change which coefficient fields contain the coordinate matrix. -/
theorem coord_translate_iff (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (h : ∀ j, (A - B).col j ∈ Submodule.span ℚ (Set.range b)) :
    (∀ u i, coord A b u i ∈ L) ↔ ∀ u i, coord B b u i ∈ L := by
  have step {C D : Matrix I I K} (hc : C.det ≠ 0) (hd : D.det ≠ 0)
      (hs : ∀ j, (C - D).col j ∈ Submodule.span ℚ (Set.range b))
      (hm : ∀ u i, coord C b u i ∈ L) : ∀ u i, coord D b u i ∈ L := by
    refine (coord_transport L b hc hd ?_).mp hm
    intro i j
    have ht := span_mulVec_mem L (C := C⁻¹) hm (hs j) i
    change (C⁻¹ * (C - D)) i j ∈ L at ht
    rw [Matrix.mul_sub, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hc), Matrix.sub_apply] at ht
    have ho : (1 : Matrix I I K) i j ∈ L := by simp [one_apply]; split <;> simp
    simpa using L.sub_mem ho ht
  refine ⟨step ha hb h, step hb ha (fun j => ?_)⟩
  rw [← neg_sub]
  exact Submodule.neg_mem _ (h j)

/-- Passing from a rational row frame to the original prime columns. -/
theorem coord_change_iff (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    {N : Matrix I I ℚ} (hn : N.det ≠ 0)
    (h : ∀ j, (A - B * (algebraMap ℚ K).mapMatrix N).col j ∈
      Submodule.span ℚ (Set.range b)) :
    (∀ u i, coord A b u i ∈ L) ↔ ∀ u i, coord B b u i ∈ L := by
  let C := B * (algebraMap ℚ K).mapMatrix N
  have hc : C.det ≠ 0 := by
    rw [show C = _ from rfl, det_mul, ← RingHom.map_det]
    exact mul_ne_zero hb ((map_ne_zero _).mpr hn)
  refine (coord_translate_iff L ha hc h).trans (coord_transport L b hb hc ?_).symm
  intro i j
  unfold C
  rw [nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hb)]
  exact SubfieldClass.ratCast_mem L (N i j)

end TruthMines.RegulatorFields
