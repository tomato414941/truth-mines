module

public import TruthMines.MarcusDeOliveiraOrderFour.Pencil
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Linearity, constant shifts and real separation directions for the pencil -/

@[expose] public section
namespace TruthMines.MarcusDeOliveiraOrderFour
open Matrix

def affineValues (η c : ℂ) (g : Values) : Values :=
  fun i j k l => η * g i j k l + c

def realValues (g : Values) : Values := fun i j k l => ((g i j k l).re : ℂ)

theorem signedEntry_affine (η c : ℂ) (g : Values) :
    signedEntry (affineValues η c g) = η * signedEntry g := by
  unfold signedEntry affineValues
  ring

theorem pairingEntry_affine (η c : ℂ) (g : Values) :
    pairingEntry (affineValues η c g) = η * pairingEntry g := by
  unfold pairingEntry affineValues
  ring

theorem reindexValues_affine (η c : ℂ) (g : Values) (i j : Fin 3) :
    reindexValues (affineValues η c g) i j = affineValues η c (reindexValues g i j) := rfl

theorem vertexPencil_affine (η c : ℂ) (g : Values) (u v : Grid) :
    vertexPencil (affineValues η c g) u v = η * vertexPencil g u v := by
  simp only [vertexPencil, Matrix.of_apply, reindexValues_affine, pairingEntry_affine,
    signedEntry_affine]
  split_ifs <;> ring

theorem signedEntry_add (f g : Values) : signedEntry (f + g) = signedEntry f + signedEntry g := by
  simp only [signedEntry, Pi.add_apply]
  ring

theorem pairingEntry_add (f g : Values) : pairingEntry (f + g) = pairingEntry f + pairingEntry g := by
  simp only [pairingEntry, Pi.add_apply]
  ring

theorem reindexValues_add (f g : Values) (i j : Fin 3) :
    reindexValues (f+g) i j = reindexValues f i j + reindexValues g i j := rfl

theorem vertexPencil_add (f g : Values) (u v : Grid) :
    vertexPencil (f+g) u v = vertexPencil f u v + vertexPencil g u v := by
  simp only [vertexPencil, Matrix.of_apply, reindexValues_add, signedEntry_add, pairingEntry_add]
  split_ifs <;> ring

theorem signedEntry_real (g : Values) :
    signedEntry (realValues g) = ((signedEntry g).re : ℂ) := by
  simp [signedEntry, realValues]

theorem pairingEntry_real (g : Values) :
    pairingEntry (realValues g) = ((pairingEntry g).re : ℂ) := by
  simp [pairingEntry, realValues, Complex.mul_re]

theorem reindexValues_real (g : Values) (i j : Fin 3) :
    reindexValues (realValues g) i j = realValues (reindexValues g i j) := rfl

theorem orientation_im (i j : Fin 3) : (orientation i j).im = 0 := by
  fin_cases i <;> fin_cases j <;> simp [orientation]

theorem orientation_ofReal_re (i j : Fin 3) : ((orientation i j).re : ℂ) = orientation i j := by
  fin_cases i <;> fin_cases j <;> simp [orientation]

theorem vertexPencil_real (g : Values) (u v : Grid) :
    vertexPencil (realValues g) u v = ((vertexPencil g u v).re : ℂ) := by
  simp only [vertexPencil, Matrix.of_apply, reindexValues_real, pairingEntry_real, signedEntry_real]
  split_ifs <;> simp [Complex.mul_re, Complex.mul_im, orientation_im, orientation_ofReal_re]

/-- The original pencil on real separation gaps is exactly the rotated spectral
pencil; shifting all heights by an arbitrary real threshold has no effect. -/
theorem vertexPencil_real_affine (η : ℂ) (c : ℝ) (g : Values) (u v : Grid) :
    vertexPencil (realValues (affineValues η c g)) u v = (projectedPencil η g u v : ℂ) := by
  rw [vertexPencil_real, vertexPencil_affine]
  rfl

end TruthMines.MarcusDeOliveiraOrderFour
