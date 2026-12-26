module

public import TruthMines.Results.ProjectiveChordalCompression.Statement
import Mathlib.Tactic

/-! A diameter-pair obstruction gives the genuine maximum over all competing
maps once an attaining nonexpansive map is supplied. -/

@[expose] public section
namespace TruthMines.Results.ProjectiveChordalCompression

theorem sharpAt_of_attainment {k m : ℕ} {c : ℝ}
    (hatt : ∃ f : Lines k → Coord m, (∀ x y, dist (f x) (f y) ≤ dist x y) ∧
      ∀ x y, c*dist x y^2 ≤ dist (f x) (f y)^2)
    (hobs : ∀ f : Lines k → Coord m, (∀ x y, dist (f x) (f y) ≤ dist x y) →
      ∃ x y, dist x y^2=2 ∧ dist (f x) (f y)^2 ≤ 2*c) : SharpAt k m c := by
  refine ⟨⟨hatt,?_⟩,hobs⟩
  intro b hb
  obtain ⟨f,hf,hl⟩ := hb
  obtain ⟨x,y,hd,hu⟩ := hobs f hf
  specialize hl x y
  rw [hd] at hl
  linarith

end TruthMines.Results.ProjectiveChordalCompression
