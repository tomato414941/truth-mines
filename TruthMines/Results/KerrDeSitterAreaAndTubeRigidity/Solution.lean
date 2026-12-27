module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Statement
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.GeometricKernel
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.ExactExterior

/-! # Explicit metric positivity, exact-background realization, and curvature rigidity -/
noncomputable section
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open Gauge FourCurrent

public theorem strictMetricMinors : Claim.strictMetricMinors := by
  intro l M a rm rp rc r u hl h0 hrp hr hc ha m p c hu
  obtain ⟨asq,mass,V⟩:=Radial.vieta_of_three_horizons hrp (hr.trans hc) m p c
  exact metric_minors hl h0 hrp.le (h0.trans_lt hrp) hr hc ha asq mass V hu

public theorem curvatureRigidity : Claim.curvatureRigidity := @curvature_tube

public theorem exactMetricRealization : Claim.exactMetricRealization := by
  intro l M a rm rp rc hl h0 mr pc ha m p c
  obtain ⟨X,Y,N,xp,yp,np,R,U,rr,uu,flux,bounds⟩:=Background.exact_exterior hl h0 mr pc ha m p c
  refine ⟨X,Y,N,xp,yp,np,R,U,Background.referenceFields l M a R U,rr,uu,flux,?_⟩
  intro z ix iy
  obtain ⟨lo,hi,u0,w,j,ac,wgt,wn,t,u,p,q,atop,ctop⟩:=bounds z ix iy
  exact ⟨lo,hi,u0,w,j,ac,rfl,rfl,rfl,wgt,wn,t,u,p,q,atop,ctop⟩

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
