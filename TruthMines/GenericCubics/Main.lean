module

public import TruthMines.GenericCubics.Replace
public import TruthMines.GenericCubics.Witness

/-! An upper bound for the variable count in Green’s Problem 99(ii). -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open SevenQuadratics (interval UniformAP)

/-- Progression discrepancy suffices for a generic cubic in 28 variables. -/
theorem twenty_eight_variables (Q : Form) (hQ : Q.Generic) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ X : ℕ, 0 < X → ∀ A ⊆ interval X,
      UniformAP A X δ → ∀ n : ℤ,
        |(reps Q A n : ℝ) - ((A.card : ℝ) / X)^28 * reps Q (interval X) n| ≤
          ε * (X:ℝ)^25 := by
  obtain ⟨δ,hδ,hh⟩ := one_cancellation hQ (show 0 < ε/28 by positivity)
  refine ⟨δ/2,by positivity,?_⟩
  intro X hx A hA hu n
  let : NeZero X := ⟨hx.ne'⟩
  have he := telescope_weights (Q := Q) (E := ε/28 * (X:ℝ)^25) (n := n) hA hu
    (fun hf hi ↦ hh hx hf hi n) univ
  have hv : varying A X univ = fun _ ↦ SevenQuadratics.ind A := by funext i; simp [varying]
  rw [hv,indicators Q hA,constants,dist_eq_norm,← Complex.ofReal_natCast,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,card_univ,show Fintype.card W = 28 by rfl] at he
  exact he.trans (le_of_eq (by push_cast; ring))

end TruthMines.GenericCubics
