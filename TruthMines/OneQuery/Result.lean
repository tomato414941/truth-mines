-- SPDX-License-Identifier: MIT
module

public import TruthMines.OneQuery.Classes

/-!
# One strict advice bit and the two-query hypothesis

The input shape and the direct oracle are arbitrary. A single derivation
of polynomial time operates at every scale. For the first assertion,
choose the deterministic branch on the tally coNP set, and the total
coRP branch at every other scale.
-/

@[expose] public section
namespace TruthMines.OneQuery
noncomputable section

theorem twoQueries {A : Oracle} (h : TwoToOne A) :
    (∀ {X : Shape} {L : Lang X}, CoNP A X L → Split A X L) ∧
    (∀ {X : Shape} {L : Lang X}, PH A X L → Certified A X L) ∧
    (Flat A ↔ ∀ {X : Shape} {L : Lang X}, BPP A X L → One A X L) ∧
    (Flat A ↔ ∀ {X : Shape} {L : Lang X}, CoRP A X L → LogAdvice A X L) := by
  sorry

end
end TruthMines.OneQuery
