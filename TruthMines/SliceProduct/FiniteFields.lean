import TruthMines.SliceProduct.Classification
import TruthMines.SharpSlice.Sharp

/-! No product loss smaller than d/2 is possible over any finite field,
even if the second tensor is a multiplication table. -/

namespace TruthMines.SliceProduct
open Module SharpSlice
noncomputable section

theorem finite_field (F : Type) [Field F] [Fintype F] {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {c : ℝ} (hc : 0 ≤ c) (h : 2*c < d) :
    ∃ (n : ℕ) (T : (Fin d → CyclicCover.Input (d*n)) → F)
      (U : (Fin d → Fin (d*n)) → F), FieldTable U ∧ sliceRank U = d*n ∧
        c * sliceRank (kron T U) < (sliceRank T : ℝ) * sliceRank U := by
  obtain ⟨n,hn,hh⟩ := choose_size hd hc h
  obtain ⟨T,hl,_,hr⟩ := examples F (rfl : d*n = d*n) hd hn
  let : NeZero (d*n) := ⟨by positivity⟩
  let : Fact (ringChar F).Prime := ⟨(FiniteField.card F (ringChar F)).choose_spec.1⟩
  let L := FiniteField.Extension F (ringChar F) (d*n)
  have he : finrank F L = d*n := FiniteField.finrank_extension F (ringChar F) (d*n)
  let b := finBasisOfFinrankEq F L he
  obtain ⟨D,h₁⟩ := Projective.exists_dual_eq_one F (one_ne_zero : (1 : L) ≠ 0)
  have hD : D ≠ 0 := by intro hz; simp [hz] at h₁
  let : Nontrivial (Fin d) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  refine ⟨n,T,mult _ D b,⟨L,inferInstance,inferInstance,inferInstance,D,b,hD,rfl⟩,
    (full _ D hD b).trans he,?_⟩
  have hv := hr L (dvd_of_eq he.symm)
  have hu : (sliceRank (change L T) : ℝ) ≤ d*(n:ℝ) * (2*n+1) := by exact_mod_cast hv
  have hb : ((d:ℝ)*n)^2 ≤ d*(d*(n:ℝ)) + sliceRank T := by exact_mod_cast hl
  have ht : c * (sliceRank (change L T) : ℝ) < sliceRank T := by
    linarith only [mul_le_mul_of_nonneg_left hu hc,hb,hh]
  rw [kronecker T D hD b,full _ D hD b,he,Nat.cast_mul,mul_comm (↑(d*n) : ℝ),← mul_assoc]
  exact mul_lt_mul_of_pos_right ht (by positivity)

end
end TruthMines.SliceProduct
