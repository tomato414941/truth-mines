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

theorem inverse_frame {E G : Mat} {v : Col} (hE : ∀ i, E i 0 = v i)
    (hd : Eᵀ * G * E = diagonal (fun μ => if μ = 0 then -1 else 1)) :
    E * Eᵀ = Matrix.of (fun i j => G⁻¹ i j + 2 * v i * v j) := by
  let η : Mat := diagonal (fun μ => if μ = 0 then -1 else 1)
  have e0 : η * η = 1 := by
    unfold η
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hi : i = 0 <;> simp [diagonal_apply,one_apply,hi]
  have e1 : (η * Eᵀ * G) * E = 1 := by rw [mul_assoc, mul_assoc,← mul_assoc Eᵀ,hd]; exact e0
  have e2 : (E * η * Eᵀ) * G = 1 := by
    have h := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl Idx)).mp e1
    simpa only [Matrix.mul_assoc] using h
  have hi : G⁻¹ = E * η * Eᵀ := Matrix.inv_eq_left_inv e2
  ext i j
  rw [Matrix.of_apply,hi,← hE,← hE,mul_apply,mul_apply]
  simp only [η,mul_diagonal,transpose_apply,Fin.sum_univ_four]
  norm_num
  ring

end Clock

end TruthMines.Results.VacuumOpticalContinuation
