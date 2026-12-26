module

public import TruthMines.Results.ProjectiveChordalCompression.Statement
import TruthMines.Results.ProjectiveChordalCompression.NonlinearBounds
public import TruthMines.Results.ProjectiveChordalCompression.FirstBlockProjection
public import TruthMines.Results.ProjectiveChordalCompression.SecondBlockProjection
public import TruthMines.Results.ProjectiveChordalCompression.SharpnessCriterion

/-! The two sharp dimension transitions for the real projective projector
manifold: exact maxima over all maps and actual orthogonal witnesses. -/

@[expose] public section
namespace TruthMines.Results.ProjectiveChordalCompression

theorem sharpProjectiveCompression : Claim.sharpProjectiveCompression := by
  intro k hk
  exact ⟨sharpAt_of_attainment (first_attainment hk) (fun f => first_nonlinear_witness hk f),
    sharpAt_of_attainment (second_attainment hk) (fun f => second_nonlinear_witness hk f)⟩

end TruthMines.Results.ProjectiveChordalCompression
