import TruthMines.SliceProduct.Classification

/-! Reduction from arbitrary pairs to the inequality over an algebraic
closure. The perfect-field product estimate is an explicit hypothesis. -/

namespace TruthMines.SliceProduct
open SharpSlice SliceBoundary
noncomputable section

def AllProducts (d : ℕ) [NeZero d] (K : Type) [Field K] : Prop :=
  ∃ C : ℕ, ∀ (I J : Type) [Fintype I] [Fintype J] (T : (Fin d → I) → K)
    (U : (Fin d → J) → K), sliceRank T * sliceRank U ≤ C * sliceRank (kron T U)

variable {K : Type} [Field K] {d p : ℕ} [NeZero d]

theorem transfer (E : Type) [Field E] [Algebra K E] (h : DescentBound d K)
    (hE : AllProducts d E) : AllProducts d K := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨C,hC⟩ := hE
  refine ⟨A*A*C,?_⟩
  intro I J _ _ T U
  have he : kron (change E T) (change E U) = change E (kron T U) :=
    funext fun _ => (map_mul (algebraMap K E) _ _).symm
  have h₁ := hC I J (change E T) (change E U)
  rw [he] at h₁
  refine (Nat.mul_le_mul (hA I E T) (hA J E U)).trans ?_
  rw [mul_mul_mul_comm,mul_assoc (A*A)]
  exact Nat.mul_le_mul_left _ (h₁.trans (Nat.mul_le_mul_left _ (monotone E _)))

variable [Fact p.Prime] [CharP K p]

theorem necessary (hd : 3 ≤ d) (h : AllProducts d K) : ∃ b : List K, Generates p b := by
  obtain ⟨C,hC⟩ := h
  exact finite_of_square hd ⟨C,fun N T _ _ => hC (Fin N) (Fin N) T T⟩

theorem all_iff_of_closed [Infinite K] (hd : 3 ≤ d) (h : AllProducts d (AlgebraicClosure K)) :
    AllProducts d K ↔ ∃ b : List K, Generates p b :=
  ⟨necessary hd,fun hb => transfer _ (descent_of_finite hb) h⟩

end
end TruthMines.SliceProduct
