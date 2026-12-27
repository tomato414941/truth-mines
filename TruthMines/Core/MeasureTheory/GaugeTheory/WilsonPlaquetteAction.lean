module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Lattice4DWilson

/-! The common normalized fundamental Wilson action defect, shared by the
polymer expansion and the block heat-bath construction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

variable {N : ℕ} {L : Fin 4 → ℕ}

/-- The genuine normalized fundamental Wilson defect at one positive face. -/
def plaquetteActionDefect (U : GaugeConfig N L) (p : Plaquette4D L) : ℝ :=
  1-(plaquetteHolonomy U p).1.trace.re/(N:ℝ)

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
