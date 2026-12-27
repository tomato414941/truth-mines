module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Statement
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.GeometricKernel
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.ExactGeometricExterior

/-! # Explicit metric positivity, exact-background realization, and curvature rigidity -/
noncomputable section
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open Gauge FourCurrent

public theorem strictMetricMinors : Claim.strictMetricMinors := by
  intro l M a rm rp rc r u hl h0 hrp hr hc ha m p c hu
  obtain ⟨asq,mass,V⟩:=Radial.vieta_of_three_horizons hrp (hr.trans hc) m p c
  exact metric_minors hl h0 hrp.le (h0.trans_lt hrp) hr hc ha asq mass V hu

public theorem curvatureRigidity : Claim.curvatureRigidity := @curvature_tube

public theorem exactMetricRealization : Claim.exactMetricRealization := Background.exact_geometric_exterior

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
