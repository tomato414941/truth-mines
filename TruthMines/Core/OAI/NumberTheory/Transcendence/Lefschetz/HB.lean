-- Modified for Truth Mines to use the TruthMines.Core.OAI import prefix.
module

public import TruthMines.Core.OAI.NumberTheory.Transcendence.Lefschetz.An
public import TruthMines.Core.OAI.NumberTheory.Transcendence.Geo.Betti.Scalar

/-! # Betti cohomology of a cell

Abbreviations for Betti cohomology of a cell of schemes at a complex point.
For module instances, also import the scalar-action API on Cell.
-/
@[expose] public section
noncomputable section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Cell

variable {S : Scheme.{0}}

/-- Betti cochains of a cell. -/
abbrev CB (X : Cell (SFT S)) (s : S.pt ℂ) (A : Type) [AddCommGroup A] : Cx.{0} :=
  X.CS (SFT.anFunctor s) A

/-- Betti cohomology of a cell. -/
abbrev HB (X : Cell (SFT S)) (s : S.pt ℂ) (A : Type) [AddCommGroup A] (i : ℤ) :
    AddCommGrpCat.{0} :=
  X.HS (SFT.anFunctor s) A i

end OAI.NumberTheory.Transcendence.Cell
