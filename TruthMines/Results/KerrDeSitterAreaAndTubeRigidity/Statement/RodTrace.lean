module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Statement.Curvature

/-! # Zero Lipschitz traces on the four physical rods

The extensions are witnesses: the globally totalized interior formula is
not evaluated on a rod. No bound on the chiral derivatives or on the
normal flux is part of this condition. -/
@[expose] public section
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open Set Complex
open scoped NNReal

def HasRodTrace (f : ℂ→ℂ) (a b c d : ℝ) : Prop :=
  ∃ (K:ℝ≥0) (F:ℂ→ℂ), LipschitzOnWith K F (equivRealProdCLM ⁻¹' (Icc a b ×ˢ Icc c d)) ∧
    (∀p∈Ioo a b ×ˢ Ioo c d, F (equivRealProdCLM.symm p)=f (equivRealProdCLM.symm p)) ∧
    ∀p∈Icc a b ×ˢ Icc c d, p.1=a ∨ p.1=b ∨ p.2=c ∨ p.2=d → F (equivRealProdCLM.symm p)=0

def CollarBounds (b:FourCurrent.OrbitFrame) (N a x c y:ℝ) : Prop :=
  ∀p∈Ioo a x ×ˢ Ioo c y,
    let z:=equivRealProdCLM.symm p;let t:=min (min (p.1-a) (x-p.1)) (min (p.2-c) (y-p.2))
    |b.weight z|≤N ∧ ‖b.P z‖≤N ∧ ‖b.Q z‖≤N ∧ ‖b.T z‖≤N*t ∧ ‖b.Udefect z‖≤N*t ∧
      t*‖b.A z‖≤N ∧ t*‖b.C z‖≤N

/-- Either the field bounds themselves, or zero Lipschitz traces of the
defects together with the usual bounded weight and simple frame poles. -/
def TubeBoundary (b:FourCurrent.OrbitFrame) (N a x c y:ℝ) : Prop :=
  CollarBounds b N a x c y ∨
    (HasRodTrace b.T a x c y ∧ HasRodTrace b.Udefect a x c y ∧
      ∀p∈Ioo a x ×ˢ Ioo c y,
        let z:=equivRealProdCLM.symm p;let t:=min (min (p.1-a) (x-p.1)) (min (p.2-c) (y-p.2))
        |b.weight z|≤N ∧ t*‖b.A z‖≤N ∧ t*‖b.C z‖≤N)

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
