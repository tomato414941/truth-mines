import TruthMines.NaiveCorners.Basic

/-! # Austin's Question 1 for finite groups -/
namespace TruthMines.NaiveCorners

/-- The good steps of Austin's Theorem B are uniformly left-syndetic.
For every `g`, one of the tested steps `h * g` is good, so the left translates
of the good set by the inverses of members of `H` cover the group. -/
theorem popular_naive_corners_syndetic (ε : ℝ) (hε : 0 < ε) :
    ∃ D K : ℕ, ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G],
      Quasirandom G D → ∀ A : Finset (G × G), ∃ H : Finset G, H.card ≤ K ∧
        ∀ g : G, ∃ h ∈ H, density A ^ 3 - ε ≤ corners A (h * g) := by
  sorry

end TruthMines.NaiveCorners
