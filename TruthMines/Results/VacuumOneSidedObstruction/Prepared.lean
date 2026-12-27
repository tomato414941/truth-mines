module

public import TruthMines.Results.VacuumOneSidedObstruction.ClockShift
public import TruthMines.Results.VacuumOneSidedObstruction.RateChange

/-! # Normalizing time, lapse and its first variation for the probes -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace Wave

structure Prepared (g : MetricField) (E : BasisField) (p : Vec) (t : Vec → ℝ) : Prop where
  slice : Clock.Slice g p t E
  value : t p = 1
  speed : along E 0 t p = 1
  flat : ∀ i, dx i (along E 0 t) p = 0

def Ready (g : MetricField) (E : BasisField) (p : Vec) := ∃ t, Prepared g E p t

theorem Ready.admitted {g : MetricField} {E : BasisField} {p : Vec}
    (h : Ready g E p) : Admissible g E p := by
  obtain ⟨_,ht⟩ := h
  exact ht.slice.admitted

def positive {k : ℕ} (J : Data k → Vec) :=
  ∀ g E p, Ready g E p → causal (J (record k g E p)) ∧
    (record k g E p (Fin.last k) ≠ 0 → 0 < J (record k g E p) 0)

def boundedAbove {k : ℕ} (J : Data k → Vec) :=
  ∀ (g : MetricField) (p : Vec) (e : Frame), ∃ C : ℝ,
    ∀ E, Ready g E p → E p = e → nonpositive g E p → measured g E p J ≤ C

end Wave

end TruthMines.Results.VacuumOneSidedObstruction
