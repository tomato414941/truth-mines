module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Statement.PrincipalGauge
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Statement.Curvature
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # Quantitative all-spin rigidity for reduced positive-Λ curvature fields -/
@[expose] public section
noncomputable section
open Set Complex
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open Gauge FourCurrent

def Claim.strictMetricMinors : Prop :=
  ∀ {l M a rm rp rc r u : ℝ},
  0<l → 0≤rm → rm<rp → rp<r → r<rc → 0≤a →
  Radial.delta l M a rm=0 → Radial.delta l M a rp=0 → Radial.delta l M a rc=0 → |u|<1 →
  let L:=physicalL l M a r u; let B:=coulombConnection l M a r u
  let n:=physicalEnergy l M a r u; let AC:=chiralPair l M a r u
  0<k₁ n AC.1 AC.2 B ∧ normSq (cross L AC.1 AC.2 B)<4*k₁ n AC.1 AC.2 B*k₂ n AC.1 AC.2 B

def Claim.curvatureRigidity : Prop :=
  ∀ {l M a rm rp rc x₀ x₁ y₀ y₁ N : ℝ}
    (_hl : 0<l) (_hm : 0≤rm) (_mr : rm<rp) (_cr : rp<rc) (_ha : 0≤a)
    (_rm0 : Radial.delta l M a rm=0) (_rp0 : Radial.delta l M a rp=0) (_rc0 : Radial.delta l M a rc=0)
    (_xx : x₀<x₁) (_yy : y₀<y₁) (_hN : 0≤N) (b : OrbitFrame) (r u : ℝ×ℝ→ℝ)
    (_domain : ∀p∈Ioo x₀ x₁ ×ˢ Ioo y₀ y₁, rp<r p ∧ r p<rc ∧ |u p|<1)
    (_regular : ∀p∈Ioo x₀ x₁ ×ˢ Ioo y₀ y₁,
      let z:=equivRealProdCLM.symm p
      0<b.U z ∧ 0<b.V z ∧ b.Regular z ∧ b.Equations (3*l) z)
    (_nearby : ∀p∈Ioo x₀ x₁ ×ˢ Ioo y₀ y₁,
      let z:=equivRealProdCLM.symm p; let n:=Real.sqrt (physicalEnergy l M a (r p) (u p))
      let ac:=chiralPair l M a (r p) (u p)
      |b.energy (3*l) z-n^2|≤4*(1/16384:ℝ)*n^2 ∧
      ‖b.L z-physicalL l M a (r p) (u p)‖≤(1/16384:ℝ)*n ∧
      ‖b.A z-ac.1‖≤(1/16384:ℝ)*n ∧ ‖b.C z-ac.2‖≤(1/16384:ℝ)*n ∧
      ‖b.B z-coulombConnection l M a (r p) (u p)‖≤(1/16384:ℝ)*n)
    (_currentReg : ∀i, ContDiffOn ℝ 1 (flux (b.fields (3*l)).left (b.fields (3*l)).right i)
        (Ioo x₀ x₁ ×ˢ Ioo y₀ y₁))
    (_edge : ∀p∈Ioo x₀ x₁ ×ˢ Ioo y₀ y₁,
      let z:=equivRealProdCLM.symm p; let t:=min (min (p.1-x₀) (x₁-p.1)) (min (p.2-y₀) (y₁-p.2))
      |b.weight z|≤N ∧ ‖b.P z‖≤N ∧ ‖b.Q z‖≤N ∧ ‖b.T z‖≤N*t ∧ ‖b.Udefect z‖≤N*t ∧
      t*‖b.A z‖≤N ∧ t*‖b.C z‖≤N),
    ∀p∈Ioo x₀ x₁ ×ˢ Ioo y₀ y₁, let z:=equivRealProdCLM.symm p
      b.T z=0 ∧ b.Udefect z=0 ∧ b.Np z= -b.E z ∧ b.Nm z= -b.E z

def Claim.exactMetricRealization : Prop :=
  ∀ {l M a rm rp rc : ℝ} (_hl : 0<l) (_hm : 0≤rm) (_mr : rm<rp)
    (_pc : rp<rc) (_ha : 0≤a) (_m0 : Radial.delta l M a rm=0) (_p0 : Radial.delta l M a rp=0)
    (_c0 : Radial.delta l M a rc=0),
    ∃ X Y N : ℝ, 0<X ∧ 0<Y ∧ 0≤N ∧ ∃ (R U : ℝ→ℝ) (b : OrbitFrame),
    (∀r, rp<r → r<rc → ∃x∈Ioo 0 X, R x=r) ∧
    (∀u, |u|<1 → ∃y∈Ioo 0 Y, U y=u) ∧
    (∀i, ContDiffOn ℝ 1 (flux (b.fields (3*l)).left (b.fields (3*l)).right i) (Ioo 0 X ×ˢ Ioo 0 Y)) ∧
    ∀z : ℂ, z.re∈Ioo 0 X → z.im∈Ioo 0 Y →
      let r:=R z.re;let u:=U z.im
      let t:=min (min z.re (X-z.re)) (min z.im (Y-z.im))
      rp<r ∧ r<rc ∧ |u|<1 ∧ 0<b.U z ∧ 0<b.V z ∧ b.Regular z ∧ b.Equations (3*l) z ∧
      b.V z=Real.sqrt (axial l M a r u) ∧ b.U z*b.V z=rho l M a r u ∧
      b.a z=Real.log (sig a r u)/2 ∧ b.Y z=twist l M a r u ∧ b.boost z=boost l M a r u ∧
      b.E z=(M:ℂ)/((r:ℂ)+Complex.I*((a:ℂ)*u))^3 ∧
      (b.A z,b.C z)=chiralPair l M a r u ∧ b.B z=coulombConnection l M a r u ∧
      b.L z=physicalL l M a r u ∧ b.energy (3*l) z=physicalEnergy l M a r u ∧
      |b.weight z|≤N ∧ b.T z=0 ∧ b.Udefect z=0 ∧ b.P z=0 ∧ b.Q z=0 ∧
      t*‖b.A z‖≤N ∧ t*‖b.C z‖≤N


end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
