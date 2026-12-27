module
public import TruthMines.Core.NumberTheory.EllipticArithmetic.BSD.Definitions

/-! # Weak BSD and finite Tate–Shafarevich predicates. -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.BSD

open WeierstrassCurve
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open scoped Classical

/-- **Weak Birch–Swinnerton-Dyer predicate for `W / F`**:
`W.LSeries` admits a meromorphic continuation `L : ℂ → ℂ` that is holomorphic (`AnalyticAt ℂ L 1`)
at `s = 1` with order of vanishing equal to the Mordell–Weil rank `Module.finrank ℤ W(F)`. -/
def WeakBSD (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic] : Prop :=
  ∃ L : ℂ → ℂ,
    HasMeromorphicHasseWeilL W L ∧
    meromorphicOrderAt L 1 = ((Module.finrank ℤ W.toAffine.Point : ℤ) : WithTop ℤ)

/-- Weak BSD together with finiteness of the actual all-place Tate–Shafarevich group. -/
def WeakBSDAndFiniteSha (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic] : Prop :=
  Finite (pointSha F W) ∧ WeakBSD F W

theorem strongBSD_weakBSD {F : IntermediateField ℚ ℂ} [NumberField F]
    {W : WeierstrassCurve F} [W.IsElliptic] (h : StrongBSD F W) :
    WeakBSD F W := by
  rcases h with ⟨_, L, hL, hord, _⟩
  exact ⟨L, hL, hord⟩

theorem strongBSD_weakBSDAndFiniteSha {F : IntermediateField ℚ ℂ} [NumberField F]
    {W : WeierstrassCurve F} [W.IsElliptic] (h : StrongBSD F W) :
    WeakBSDAndFiniteSha F W :=
  ⟨h.1, strongBSD_weakBSD h⟩


end TruthMines.Core.NumberTheory.EllipticArithmetic.BSD
