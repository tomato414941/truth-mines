module

public import TruthMines.Results.VacuumOneSidedObstruction.Statement.Clock
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # First-order comparison at the same base value -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace Clock

/-- At a fixed point two observations have equal value and their
directional derivatives differ by exactly d. -/
structure ChangeAt {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p v : Vec) (F G : Vec → X) (d : X) : Prop where
  old : DifferentiableAt ℝ F p
  current : DifferentiableAt ℝ G p
  same : G p = F p
  rate : fderiv ℝ G p v = fderiv ℝ F p v + d

namespace ChangeAt

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {p v : Vec} {F G : Vec → X}
  {A B : Vec → Y} {d : X} {e : Y}

theorem eq (h : ChangeAt p v F G d) {d' : X} (he : d = d') : ChangeAt p v F G d' :=
  he ▸ h

theorem paired (h : ChangeAt p v F G d) (j : ChangeAt p v A B e) :
    ChangeAt p v (fun q => (F q,A q)) (fun q => (G q,B q)) (d,e) := by
  refine ⟨h.old.prodMk j.old,h.current.prodMk j.current,Prod.ext h.same j.same,?_⟩
  rw [(h.current.hasFDerivAt.prodMk j.current.hasFDerivAt).fderiv,
    (h.old.hasFDerivAt.prodMk j.old.hasFDerivAt).fderiv,
    ContinuousLinearMap.prod_apply,ContinuousLinearMap.prod_apply,h.rate,j.rate]
  rfl

theorem family {ι : Type} [Fintype ι] {T : ι → Type}
    [∀ i, NormedAddCommGroup (T i)] [∀ i, NormedSpace ℝ (T i)]
    {f g : Vec → ∀ i, T i} {w : ∀ i, T i}
    (h : ∀ i, ChangeAt p v (fun q => f q i) (fun q => g q i) (w i)) :
    ChangeAt p v f g w := by
  refine ⟨differentiableAt_pi.mpr fun i => (h i).old,
    differentiableAt_pi.mpr fun i => (h i).current,funext fun i => (h i).same,?_⟩
  rw [fderiv_pi (fun i => (h i).current),fderiv_pi (fun i => (h i).old)]
  exact funext fun i => (h i).rate

theorem chain (h : ChangeAt p v F G d) {J : X → Y} (hj : DifferentiableAt ℝ J (F p)) :
    ChangeAt p v (J ∘ F) (J ∘ G) (fderiv ℝ J (F p) d) := by
  have hk : DifferentiableAt ℝ J (G p) := h.same.symm ▸ hj
  refine ⟨hj.comp p h.old,hk.comp p h.current,congrArg J h.same,?_⟩
  rw [fderiv_comp p hk h.current,fderiv_comp p hj h.old,h.same]
  simp only [ContinuousLinearMap.comp_apply,h.rate,map_add]

theorem linear (h : ChangeAt p v F G d) (L : X →L[ℝ] Y) :
    ChangeAt p v (L ∘ F) (L ∘ G) (L d) :=
  (h.chain L.differentiableAt).eq (by rw [L.hasFDerivAt.fderiv])

theorem log {f g : Vec → ℝ} (h : ChangeAt p v f g 0) (hf : 0 < f p) :
    ChangeAt p v (Real.log ∘ f) (Real.log ∘ g) 0 :=
  (h.chain (Real.differentiableAt_log hf.ne')).eq (map_zero _)

end ChangeAt

end Clock

end TruthMines.Results.VacuumOneSidedObstruction
