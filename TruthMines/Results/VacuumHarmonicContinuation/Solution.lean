module

public import TruthMines.Results.VacuumHarmonicContinuation.Statement
import TruthMines.Results.VacuumHarmonicContinuation.Closure
import TruthMines.Results.VacuumHarmonicContinuation.WindowPassage
import TruthMines.Results.VacuumCumulativeContinuation.Solution

/-! # A one-sided continuation theorem for harmonic time -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open Clock

/-- Integrable upper control of the critical block rules out a missing
tip of the smaller cone in the given maximal vacuum development. -/
public theorem harmonicContinuation.{u} : Claim.harmonicContinuation.{u} := by
  intro X _ _ _ _ P S₀ hmax R Λ hr hl Φ W hm hw h
  obtain ⟨U,b⟩ := window_patch hmax.1 hr hl W hm hw
  obtain ⟨f,hf⟩ := from_root b h
  obtain ⟨ε,he,hc⟩ := VacuumCumulativeContinuation.cumulativeContinuation.{u} Λ hl
  exact hc X P S₀ hmax R hr Φ W (cumulative_bound hmax.1 W hf hf.closes he)

end TruthMines.Results.VacuumHarmonicContinuation
