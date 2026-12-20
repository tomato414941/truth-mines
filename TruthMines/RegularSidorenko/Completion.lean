import TruthMines.RegularSidorenko.Basic

open Finset Fintype
open scoped Classical
noncomputable section
namespace RegularSidorenko

/-- A violating pattern of maximum degree d forces a violating simple d-regular
pattern on the same host under strict hypercontractivity. -/
theorem regular_completion {X V E P : Type} [Fintype X] [Fintype V] [Fintype E] [Fintype P]
    {μ : X → ℝ} {W : X → X → ℝ} {d : ℕ} (hd : 2 ≤ d)
    (hμ : ∀ x, 0 < μ x) (hprob : ∑ x, μ x = 1)
    (hw : ∀ x y, 0 ≤ W x y) (hrow : ∀ x, ∑ y, μ y * W x y = 1)
    (hc : strictHC μ W d)
    {l r : E → V} (hs : simple l r) {p q : P → V} (hl : fills d l p) (hr : fills d r q)
    (hbad : density μ W l r < 1) :
    ∃ (U F : Type) (_ : Fintype U) (_ : Fintype F) (a b : F → U),
      simple a b ∧ regular d a ∧ regular d b ∧ density μ W a b < 1 := by
  sorry

end RegularSidorenko
