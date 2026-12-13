module

public import TruthMines.RegulatorFields.Saturation
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Minimal polynomials from the order of a weight

Over a field of parameters, the order of a new weight in the lattice
quotient is the first power of its character in the field. This remains
true after scaling the character by any nonzero element of the field.
The smaller powers are independent, giving the minimal polynomial.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.Parameters

open IntermediateField Polynomial

variable {k K V : Type} [Field k] [Field K] [CharZero K] [Algebra k K]
  [AddCommGroup V] [Module ℚ V] {Λ L : Submodule ℤ V} {W U : Submodule ℚ K}
  (C : Parameters k Λ W)

private lemma binomial {H : IntermediateField k K} {z : K} {n : ℕ} (hn : 0 < n)
    (hz : z ^ n ∈ H) (h : LinearIndependent H (fun i : Fin n => z ^ i.val)) :
    minpoly H z = X ^ n - Polynomial.C (⟨_,hz⟩ : H) := by
  have hm := monic_X_pow_sub_C (⟨_,hz⟩ : H) hn.ne'
  symm
  refine minpoly.unique _ _ hm ?_ fun q hq he => ?_
  · simp
  rw [degree_eq_natDegree hm.ne_zero, degree_eq_natDegree hq.ne_zero,
    natDegree_X_pow_sub_C, Nat.cast_le]
  by_contra! hlt
  rw [aeval_eq_sum_range] at he
  let f (i : ℕ) := q.coeff i • z ^ i
  have hf : ∑ i ∈ Finset.range n, f i = 0 := by
    refine Eq.trans (Finset.sum_subset (Finset.range_mono hlt) ?_).symm he
    intro i _ hi
    have hg : q.natDegree < i := by rw [Finset.mem_range] at hi; omega
    simp [f, coeff_eq_zero_of_natDegree_lt hg]
  rw [← Fin.sum_univ_eq_sum_range] at hf
  have hz' := Fintype.linearIndependent_iff.mp h (fun i => q.coeff i.val) hf
    ⟨q.natDegree,hlt⟩
  exact one_ne_zero (hq.coeff_natDegree.symm.trans hz')

theorem binomial_minpoly (hL : L ≤ Λ) (hU : U ≤ W)
    {v : V} (hv : v ∈ Λ) {z : K} (hz : z ≠ 0) (hy : z / C.η v ∈ C.field L U)
    {n : ℕ} (he : n = addOrderOf (L.mkQ v)) (hn : 0 < n) :
    ∃ c : C.field L U, (c : K) = z ^ n ∧ minpoly (C.field L U) z = X ^ n - Polynomial.C c := by
  let H := C.field L U
  let b : H := ⟨_,hy⟩
  have hb : b ≠ 0 := fun h => div_ne_zero hz (C.ne v hv) (congrArg Subtype.val h)
  have ep (i : ℕ) : (b : K) ^ i * C.η (i • v) = z ^ i := by
    have ha : C.η (i • v) = C.η v ^ i := by
      simpa only [natCast_zsmul,zpow_natCast] using C.zsmul hv i
    rw [ha, ← mul_pow]
    exact congrArg (· ^ i) (div_mul_cancel₀ z (C.ne v hv))
  have hl : n • v ∈ L := by
    apply (Submodule.Quotient.mk_eq_zero L).mp
    change L.mkQ (n • v) = 0
    rw [map_nsmul, he, addOrderOf_nsmul_eq_zero]
  have hm : z ^ n ∈ H := by
    rw [← ep n]
    exact H.mul_mem (pow_mem b.property n) (C.eta_mem hl)
  refine ⟨⟨_,hm⟩,rfl,binomial hn hm ?_⟩
  let r (i : Fin n) := i.val • v
  have hi := C.cosets hL hU (r := r) (fun i => nsmul_mem hv i.val) (by
    intro i j hij
    have hs : L.mkQ (i.val • v - j.val • v) = 0 := (Submodule.Quotient.mk_eq_zero L).mpr hij
    rw [map_sub,map_nsmul,map_nsmul,sub_eq_zero,nsmul_eq_nsmul_iff_modEq,← he] at hs
    exact Fin.ext (hs.eq_of_lt_of_lt i.isLt j.isLt))
  let u (i : Fin n) := Units.mk0 (b ^ i.val) (pow_ne_zero _ hb)
  have hu : u • (C.η ∘ r) = fun i : Fin n => z ^ i.val := by
    funext i
    change ((b ^ i.val : H) : K) * C.η (i.val • v) = _
    rw [IntermediateField.coe_pow]
    exact ep _
  rw [← hu]
  exact hi.units_smul u

end TruthMines.RegulatorFields.Parameters
