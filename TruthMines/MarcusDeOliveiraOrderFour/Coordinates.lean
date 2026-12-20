module

public import TruthMines.MarcusDeOliveiraOrderFour.Flattening
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # From permutation products to paired-axis coordinates

The first diagonal entry in each tetrahedral Fourier block is written as an
explicit signed sum of permutation products. Cyclic relabeling of the last
three marks on either side supplies all nine entries of each block.
-/

@[expose] public section
namespace TruthMines.MarcusDeOliveiraOrderFour

abbrev Quartet := Fin 4 → ℂ
abbrev Values := Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ

/-- Only the permutation entries of this four-index function are used below. -/
def differenceProducts (a b : Quartet) : Values := fun i j k l =>
  (a 0-b i)*(a 1-b j)*(a 2-b k)*(a 3-b l)

/-- Eight nonzero coefficients of the unaveraged first signed-tetrahedral entry. -/
def signedEntry (g : Values) : ℂ :=
  g 0 1 2 3 + g 0 1 3 2 + g 1 0 2 3 + g 1 0 3 2
   - g 2 3 0 1 - g 2 3 1 0 - g 3 2 0 1 - g 3 2 1 0

/-- Coefficients of the first entry of the unaveraged centered pairing block. -/
def pairingEntry (g : Values) : ℂ :=
  2 * g 0 1 2 3 - 2 * g 0 1 3 2 + g 0 2 1 3 - g 0 2 3 1
   - g 0 3 1 2 + g 0 3 2 1 - 2 * g 1 0 2 3 + 2 * g 1 0 3 2
   - g 1 2 0 3 + g 1 2 3 0 + g 1 3 0 2 - g 1 3 2 0
   - g 2 0 1 3 + g 2 0 3 1 + g 2 1 0 3 - g 2 1 3 0
   + 2 * g 2 3 0 1 - 2 * g 2 3 1 0 + g 3 0 1 2 - g 3 0 2 1
   - g 3 1 0 2 + g 3 1 2 0 - 2 * g 3 2 0 1 + 2 * g 3 2 1 0

/-- Fix the zeroth mark and cyclically select the first partner of a split. -/
def cyclicQuartet (a : Quartet) (i : Fin 3) : Quartet :=
  ![a, ![a 0,a 2,a 3,a 1], ![a 0,a 3,a 1,a 2]] i

theorem signedEntry_formula (a b : Quartet) :
    signedEntry (differenceProducts a b) =
      -2 * trace₂ (mul₂ (axes b 0) (axes a 0)) := by
  simp [signedEntry, differenceProducts, trace₂, mul₂, axes, pairAxis]
  ring

theorem pairingEntry_formula (a b : Quartet) :
    pairingEntry (differenceProducts a b) = 6 * splitWeight b 0 * splitWeight a 0 := by
  simp [pairingEntry, differenceProducts, splitWeight]
  ring

theorem axis_cyclic (a : Quartet) (i : Fin 3) : axes (cyclicQuartet a i) 0 = axes a i := by
  fin_cases i <;> rfl

theorem weight_cyclic (a : Quartet) (i : Fin 3) :
    splitWeight (cyclicQuartet a i) 0 = splitWeight a i := by
  fin_cases i <;> rfl

/-- This relates all entries, not just a witness computed at selected spectra. -/
theorem relabelled_coordinates (a b : Quartet) (i j : Fin 3) :
    let g := differenceProducts (cyclicQuartet a j) (cyclicQuartet b i)
    signedEntry g = -2 * trace₂ (mul₂ (axes b i) (axes a j)) ∧
      pairingEntry g = 6 * splitWeight b i * splitWeight a j := by
  dsimp only
  rw [signedEntry_formula, pairingEntry_formula, axis_cyclic, axis_cyclic,
    weight_cyclic, weight_cyclic]
  exact ⟨rfl,rfl⟩

end TruthMines.MarcusDeOliveiraOrderFour
