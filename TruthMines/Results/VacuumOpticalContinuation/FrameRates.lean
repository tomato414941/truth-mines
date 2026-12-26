module

public import TruthMines.Results.VacuumOpticalContinuation.ChartRates
public import TruthMines.Results.VacuumOpticalContinuation.Contraction
import Mathlib.Tactic.Linarith

/-! # Adapted frame of the lapse normal -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumOpticalContinuation
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)

open Atlas
namespace Clock

variable {g : LorentzianMetric I₄ M} {m : Tensor}
  (A : Clock g m) {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  (ht : D.torsion = 0) (hc : g.toPseudoRiemannianMetric.Compatible D)
  {p : M}

local notation "e" => coordinate A.e

open Matrix

def axis (E : Mat) (p : M) (i : Idx) : TangentSpace I₄ p :=
  ∑ a, E a i • e a p

def entries (D : Conn) (p : M) : Mat := Matrix.of fun i j =>
  g.form p (D A.N p (e i p)) (e j p)

theorem rate_entry (D : Conn) (p : M) (E : Mat) (i j : Idx) :
    g.form p (D A.N p (A.axis E p i)) (A.axis E p j) = inFrame E (A.entries D p) i j := by
  unfold axis
  rw [map_sum (D A.N p),map_sum (g.form p),_root_.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [map_smul,_root_.smul_apply,map_sum,smul_eq_mul,entries,of_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem pair_entry (hp : p ∈ A.e.source) (E : Mat) (i j : Idx) :
    g.form p (A.axis E p i) (A.axis E p j) = (Eᵀ * m (A.e p) * E) i j := by
  unfold axis
  rw [map_sum (g.form p),_root_.sum_apply,Matrix.mul_apply]
  simp only [map_smul,_root_.smul_apply,smul_eq_mul,map_sum,A.gram _ hp,Matrix.mul_apply,
    transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring

theorem normal_axis (hp : p ∈ A.e.source) {E : Mat} (hE : ∀ i, E i 0 = normal (m (A.e p)) i) :
    A.axis E p 0 = A.N p := by
  simp only [axis,hE,A.components p hp]

theorem axis_zero (hp : p ∈ A.e.source) (hn : 0 < lapse (m (A.e p))) {E : Mat} {i : Idx}
    (hi : g.form p (A.N p) (A.axis E p i) = 0) : E 0 i = 0 := by
  simp only [axis,map_sum,map_smul,smul_eq_mul,A.lower p hp,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hi
  exact (mul_eq_zero.mp hi).resolve_right (neg_ne_zero.mpr hn.ne')

include ht hc in
theorem axes_symmetry (hp : p ∈ A.e.source) (hn : 0 < lapse (m (A.e p))) {E : Mat} {i j : Idx}
    (hi : g.form p (A.N p) (A.axis E p i) = 0)
    (hj : g.form p (A.N p) (A.axis E p j) = 0) :
    g.form p (D A.N p (A.axis E p i)) (A.axis E p j) =
      g.form p (D A.N p (A.axis E p j)) (A.axis E p i) := by
  rw [A.rate_entry,A.rate_entry]
  simp only [inFrame,entries,of_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a = 0
  · simp [ha,A.axis_zero hp hn hi]
  by_cases hq : c = 0
  · simp [hq,A.axis_zero hp hn hj]
  rw [A.spatial_symmetry ht hc hp ha hq,mul_left_comm]

end Clock

end TruthMines.Results.VacuumOpticalContinuation
