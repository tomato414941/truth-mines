module

public import TruthMines.Results.VacuumOneSidedObstruction.Statement.Data

/-! # Smoothness of the measured curvature data -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

abbrev Smooth (U : Set Vec) (f : Vec → ℝ) := ContDiffOn ℝ ∞ f U
abbrev Reg {r : ℕ} (U : Set Vec) (A : TensorField r) :=
  ∀ s, Smooth U fun p => A p s

variable {r : ℕ} {g : MetricField} {E : BasisField} {U : Set Vec} {X : TensorField r}

theorem smooth_dx {f : Vec → ℝ} (hu : IsOpen U) (h : Smooth U f) (i : I) :
    Smooth U (dx i f) :=
  (h.fderiv_of_isOpen hu (by simp)).clm_apply contDiffOn_const

theorem smooth_christ (h : vacuum g U) (a b c : I) : Smooth U (fun p => christ g p a b c) :=
  Coordinate.smooth_christoffel axis h.1 h.2.1 (fun p hp => (h.2.2 p hp).2.1) a b c

theorem smooth_curv (h : vacuum g U) (a b c d : I) : Smooth U (fun p => curv g p a b c d) :=
  ((smooth_dx h.1 (smooth_christ h a d b) c).sub
    (smooth_dx h.1 (smooth_christ h a c b) d)).add
      (ContDiffOn.sum fun j _ => ((smooth_christ h a c j).mul (smooth_christ h j d b)).sub
        ((smooth_christ h a d j).mul (smooth_christ h j c b)))

theorem reg_next (h : vacuum g U) (hX : Reg U X) : Reg U (nextRow g X) :=
  fun s => (smooth_dx h.1 (hX (Fin.tail s)) _).sub (ContDiffOn.sum fun j _ =>
    ContDiffOn.sum fun i _ => (smooth_christ h i (s 0) (Fin.tail s j)).mul
      (hX (Function.update (Fin.tail s) j i)))

theorem reg_curvature (h : vacuum g U) (j : ℕ) : Reg U (curvature g j) := by
  induction j with
  | zero =>
    intro s
    simp only [curvature,base,lower]
    exact ContDiffOn.sum fun i _ =>
      (h.2.1 (s 0) i).mul (smooth_curv h i (s 1) (s 2) (s 3))
  | succ j ih => exact reg_next h ih

theorem reg_express (hE : ∀ a i, Smooth U fun p => E p a i) (hX : Reg U X) :
    Reg U (fun q => express (E q) (X q)) :=
  fun s => ContDiffOn.sum fun l _ => (contDiffOn_prod fun a _ =>
    hE (s a) (l a)).mul (hX l)

theorem smooth_record {t : Vec → ℝ} (h : vacuum g U) (ht : slicing g U t E) (k : ℕ) :
    ContDiffOn ℝ ∞ (record k g E) U :=
  contDiffOn_pi.mpr fun j => contDiffOn_pi.mpr fun s =>
    reg_express ht.2.1 (reg_curvature h j.val) s

end TruthMines.Results.VacuumOneSidedObstruction
