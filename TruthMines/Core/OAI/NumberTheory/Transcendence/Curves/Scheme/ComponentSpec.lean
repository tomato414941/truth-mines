-- Modified for Truth Mines to use the TruthMines.Core.OAI import prefix.
module

public import TruthMines.Core.OAI.NumberTheory.Transcendence.Curves.AlgebraDefs
public import TruthMines.Core.OAI.NumberTheory.Transcendence.AffineSol
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Complex.Basic

/-! # Cutting out path components by idempotents -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Curves

class CurveComponents : Prop where
  cut {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {A : Type} [CommRing A] [Algebra k A] [SmoothCurve k A]
    {ι : k →+* ℂ} (x : Sol ι A) :
    ∃ r : A, IsIdempotentElem r ∧ ∀ y : Sol ι A, y r ≠ 0 ↔ Joined x y

end OAI.NumberTheory.Transcendence.Curves
