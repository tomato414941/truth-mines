module

public import TruthMines.Results.VacuumOneSidedObstruction.FirstVariation
public import TruthMines.Results.VacuumOneSidedObstruction.Production

/-! # Measured current variation on a fixed vacuum metric -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

variable {k : ℕ} {g : MetricField} {E A : BasisField} {p : Vec} {D : I → Frame}
  {J : Data k → Vec}

def Admissible (g : MetricField) (E : BasisField) (p : Vec) :=
  ∃ U : Set Vec, ∃ t : Vec → ℝ, vacuum g U ∧ p ∈ U ∧ slicing g U t E

theorem Admissible.frame (h : Admissible g E p) : FrameDiff E p := by
  obtain ⟨U,t,hg,hp,ht⟩ := h
  exact fun i j => ((ht.2.1 i j).contDiffAt (hg.1.mem_nhds hp)).differentiableAt (by simp)

theorem Admissible.metric (h : Admissible g E p) :
    orthonormal (g p) (E p) := by
  obtain ⟨_,_,_,hp,ht⟩ := h
  exact (ht.2.2 _ hp).1

theorem Admissible.smooth (h : Admissible g E p) (j : ℕ) :
    DifferentiableAt ℝ (record j g E) p := by
  obtain ⟨U,t,hg,hp,ht⟩ := h
  exact ((smooth_record hg ht j).contDiffAt (hg.1.mem_nhds hp)).differentiableAt (by simp)

structure Tilt (E A : BasisField) (p : Vec) (D : I → Frame) : Prop where
  same : A p = E p
  rates : ∀ a, Change E A p (E p a) (D a)

theorem Tilt.record_eq (h : Tilt E A p D) (j : ℕ) : record j g A p = record j g E p := by
  funext i
  unfold record
  rw [h.same]

theorem Tilt.measure (h : Tilt E A p D) (he : Admissible g E p) (ha : Admissible g A p)
    (j : ℕ) (a : I) :
    fderiv ℝ (record j g A) p (E p a) =
      fderiv ℝ (record j g E) p (E p a) + Wave.move (D a) (record j g E p) := by
  obtain hf := he.frame
  obtain ⟨U,t,hg,hp,ht⟩ := he
  obtain ⟨U',t',hg',hp',ht'⟩ := ha
  have dg (G : BasisField) (U : Set Vec) (hg : vacuum g U) (hp : p ∈ U)
      (hf : ∀ i l, Smooth U (fun q => G q i l)) (s : Fin (j+1)) (l : Slots (4+s.val)) :
      DifferentiableAt ℝ (fun q => express (G q) (curvature g s.val q) l) p :=
    ((reg_express hf (reg_curvature hg s.val) l).contDiffAt
      (hg.1.mem_nhds hp)).differentiableAt (by simp)
  funext s l
  have dh (G : BasisField) (U : Set Vec) (hu : vacuum g U) (hp : p ∈ U)
      (hr : ∀ i l, Smooth U (fun q => G q i l)) :
      fderiv ℝ (record j g G) p (E p a) s l =
        fderiv ℝ (fun q => express (G q) (curvature g s.val q) l) p (E p a) := by
    unfold record
    rw [fderiv_pi (fun i => differentiableAt_pi.mpr (dg G U hu hp hr i))]
    simp only [ContinuousLinearMap.pi_apply]
    rw [fderiv_pi (dg G U hu hp hr s)]
    rfl
  rw [Pi.add_apply,Pi.add_apply,dh A U' hg' hp' ht'.2.1,dh E U hg hp ht.2.1]
  exact express_change (T := curvature g s.val)
    (fun l => ((reg_curvature hg _ l).contDiffAt (hg.1.mem_nhds hp)).differentiableAt
      (by simp)) hf (Admissible.frame ⟨U',t',hg',hp',ht'⟩) h.same (h.rates a) l

end TruthMines.Results.VacuumOneSidedObstruction
