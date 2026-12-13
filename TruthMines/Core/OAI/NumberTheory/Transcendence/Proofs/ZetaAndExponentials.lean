-- Modified for Truth Mines to use the TruthMines.Core.OAI import prefix.
module

public import TruthMines.Core.OAI.NumberTheory.Transcendence.Curves.Integrals.Frame
public import TruthMines.Core.OAI.NumberTheory.Transcendence.Drive.Operations
import TruthMines.Core.OAI.NumberTheory.Transcendence.Drive.Closure
import TruthMines.Core.OAI.NumberTheory.Transcendence.Drive.Path
import TruthMines.Core.OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations

/-! # Zeta And Exponentials -/

public section

theorem OAI.NumberTheory.Transcendence.Drive.Closure.assembled :
    OAI.NumberTheory.Transcendence.Drive.Closure :=
  @OAI.NumberTheory.Transcendence.Drive.assemblyStepClosure

theorem OAI.NumberTheory.Transcendence.Curves.CoverReadyQual.assembled :
    OAI.NumberTheory.Transcendence.Curves.CoverReadyQual :=
  @OAI.NumberTheory.Transcendence.Drive.Path.assemblyStepReadyQual
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim.assembled)
