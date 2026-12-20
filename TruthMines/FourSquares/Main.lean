module

public import TruthMines.FourSquares.Level
public import TruthMines.FourSquares.Partition

/-! A counterexample for Green's Problem 99(iii). -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.FourSquares

/-- Polynomial Fourier uniformity alone does not give the expected four-square count.
Both the level and the number of representations have order X². The partition into
two halves puts every representation in one half and none in the other. -/
theorem four_squares (d L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ X M : ℕ, L < X ∧ X ^ 2 ≤ 4 * M ∧ M ≤ X ^ 2 ∧
      X ^ 2 ≤ reps (interval X) M ∧ reps (interval X) M < 4 * X ^ 2 ∧
      ∃ A ⊆ interval X, 2 * #A = X ∧
        cubes X (d + 1) (colour A X) ≤ ε * (X : ℝ) ^ (d + 2) ∧
        SmallBias A X d ε ∧ SmallBias (interval X \ A) X d ε ∧
        reps A M = 0 ∧ reps (interval X \ A) M = reps (interval X) M := by
  obtain ⟨K,hK⟩ := partition d hε
  obtain ⟨P,Y,M,hP,hy,hc,h₁,h₂,h₃,h₄⟩ := level (max K L)
  have hk := (le_max_left K L).trans_lt hP
  obtain ⟨A,ha,hs,hu,hb,hb',hav⟩ := hK hk hy
  let X := 2 * (P * Y)
  have hx : L < X :=
    ((le_max_right K L).trans_lt hP).trans_le ((Nat.le_mul_of_pos_right _ hy).trans
      (Nat.le_mul_of_pos_left _ (by decide)))
  refine ⟨X,M,hx,h₁,h₂,h₃,h₄,A,ha,hs,hu,hb,hb',?_,?_⟩
  · rw [reps, card_eq_zero, eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨hm,he⟩ := mem_filter.mp hv
    exact hav v.1 (mem_box.mp hm).1 (hc v he).1
  · unfold reps
    apply congrArg Finset.card
    ext v
    rw [mem_filter, mem_filter]
    refine and_congr_left fun he ↦ ?_
    obtain ⟨a,b,c,t⟩ := hc v he
    have miss {i : ℕ} (h : 2 * P ∣ i) : i ∉ A := fun hi ↦ hav i hi h
    simp [mem_box, miss a, miss b, miss c, miss t]

end TruthMines.FourSquares
