import TruthMines.PlaneValueSemigroup.Differences
import TruthMines.PlaneValueSemigroup.Substitution

/-!
# Realizing exponents and lifting to polynomial preimages
-/

noncomputable section

namespace TruthMines.PlaneValueSemigroup

open TruthMines.JacobianConjecture Polynomial
open scoped MonomialOrder

variable {K : Type*} [Field K] {o : MonomialOrder (Fin 2)} {P Q : Plane K}
  {B : Finset Exp} {u v M : Exp}

/-- The two directions must themselves be attained, even without marking generators. -/
theorem Frame.attained (f : Frame (values o P Q) u v B M) :
    u ∈ values o P Q ∧ v ∈ values o P Q := by
  have hz : (0 : Exp) ∈ values o P Q := ⟨1, by simp, by simp⟩
  obtain ⟨b, hb, i, j, he⟩ := (f.cover _).mp hz
  have h : b = 0 := (add_eq_zero.mp (add_eq_zero.mp he.symm).1).1
  subst b
  exact ⟨(f.cover _).mpr ⟨0, hb, 1, 0, by simp⟩, (f.cover _).mpr ⟨0, hb, 0, 1, by simp⟩⟩

theorem Frame.nonzero [CharZero K] (f : Frame (values o P Q) u v B M) :
    jacobianBracket P Q ≠ 0 := by
  obtain ⟨⟨F, _, he⟩, ⟨G, _, hg⟩⟩ := f.attained
  have ht := f.transverse
  rw [← he, ← hg] at ht
  intro h
  exact (logJ_top o ht).1 (logJ_dependent (logJ_eq_zero_iff.mpr h) F G)

/-- Full leading semigroup suffices to lift every polynomial by well-founded
induction on its leading exponent. -/
theorem surjective_iff_full (o : MonomialOrder (Fin 2)) (P Q : Plane K) :
    Function.Surjective (sub P Q) ↔ values o P Q = Set.univ := by
  classical
  constructor
  · intro h
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨F, he⟩ := h (MvPolynomial.monomial z 1)
    refine ⟨F, ?_, ?_⟩
    · rw [he]
      simp
    · rw [he, o.degree_monomial]
      simp
  intro h f
  have wf := InvImage.wf (fun q : Plane K => o.toSyn (o.degree q)) o.wellFoundedLT_syn
  induction f using wf.induction with
  | h f ih =>
    by_cases hf : f = 0
    · exact ⟨0, by rw [hf, map_zero]⟩
    have hz : o.degree f ∈ values o P Q := h.symm ▸ Set.mem_univ _
    obtain ⟨H, hn, he⟩ := hz
    obtain ⟨c, _, hl⟩ := cancel_lead o hf hn he
    let G : Expr K := C (C c) * H
    have hg : sub P Q G = MvPolynomial.C c * sub P Q H := by
      unfold G
      rw [map_mul, sub_C, eval_const]
    rw [← hg] at hl
    by_cases hr : f - sub P Q G = 0
    · exact ⟨G, (sub_eq_zero.mp hr).symm⟩
    obtain ⟨T, ht⟩ := ih _ (hl hr)
    exact ⟨T + G, by rw [map_add, ht, sub_add_cancel]⟩

end TruthMines.PlaneValueSemigroup
