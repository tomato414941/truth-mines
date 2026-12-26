module

public import TruthMines.Results.VacuumOpticalContinuation.PolarRates
public import TruthMines.VacuumShrinkingEndContinuation.BianchiStress
import Mathlib.Tactic.Linarith

/-! # The pointwise observer norm in the development -/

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

open Matrix TruthMines.VacuumShrinkingEndContinuation

private theorem sum_bound {b τ : ℝ} {F : Idx → Idx → ℝ}
    (h : ∀ i j, |τ*F i j| ≤ 3*b) :
    τ^2 * (∑ i, ∑ j, F i j ^ 2) ≤ (12*b)^2 := by
  simp only [Finset.mul_sum]
  calc
    _ ≤ ∑ _ : Idx, ∑ _ : Idx, (3*b)^2 := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        rw [← mul_pow,← sq_abs (τ*F i j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
    _ = _ := by simp [Idx]; ring

include ht hc in
private theorem norm_identity (hp : p ∈ A.e.source)
    {O : Set V} (ho : IsOpen O) (hm : ∀ i j, ContDiffOn ℝ 1 (fun q => m q i j) O)
    (ho' : IsLorentzianMetric4 m O)
    (hv : ∀ i, DifferentiableOn ℝ (fun q => admObserverVec4 m q i) O) (he : A.e p ∈ O)
    (hu : dotProduct (admObserverVec4 m (A.e p))
      ((m (A.e p)).mulVec (admObserverVec4 m (A.e p))) = -1)
    {E : Mat} (hE : E * Eᵀ = unitObserverInv4 m (A.e p) (admObserverVec4 m (A.e p))) :
    observerDeformationNormSq4 m (A.e p) =
      ∑ i, ∑ j, (inFrame E (A.entries D p) i j)^2 := by
  have h := observerDeformationNormSq_eq_covecNormSq4 (V := admObserverVec4 m) ho hm ho' hv he hu
  have h' (i j : Idx) : A.entries D p i j =
      covDerivCovec4 m (loweredVecField4 m (admObserverVec4 m)) (A.e p) i j :=
    A.normal_rate ht hc hp (ho'.det_neg _ he).ne i j
  refine h.trans ?_
  rw [← two_sum,hE]
  simp_rw [h']

include ht hc in
theorem point_bound (hp : p ∈ A.e.source) {O : Set V} (ho : IsOpen O)
    (hm : ∀ i j, ContDiffOn ℝ 1 (fun q => m q i j) O)
    (ho' : IsLorentzianMetric4 m O)
    (hv : ∀ i, DifferentiableOn ℝ (fun q => admObserverVec4 m q i) O) (he : A.e p ∈ O)
    (hsp : (spatial (m (A.e p))).PosDef) (hn : 0 < lapse (m (A.e p)))
    {τ b : ℝ} (hτ : 0 < τ) (hb : 0 ≤ b)
    (acc : ∀ X : TangentSpace I₄ p, g.form p (A.N p) X = 0 → g.form p X X ≤ 1 →
      |τ*g.form p (D A.N p (A.N p)) X| ≤ b)
    (H : ∀ X : TangentSpace I₄ p, g.form p (A.N p) X = 0 → g.form p X X ≤ 1 →
      |τ*g.form p (D A.N p X) X| ≤ b) :
    τ * observerDeformationNorm4 m (A.e p) ≤ 12*b := by
  have hu := (admObserverCovec4_eq_and_unit m (A.e p) (ho'.symm _ he) hsp hn).2
  obtain ⟨E,_,h1,h2,_,h3,_⟩ := exists_adaptedLorentzianFrame4 ho' he hu
  have h := sum_bound (A.all_rates ht hc hp hn hb acc H (E := E) h1 h3)
  rw [← A.norm_identity ht hc hp ho hm ho' hv he hu h2] at h
  unfold observerDeformationNorm4
  rw [mul_comm,← le_div_iff₀ hτ, Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [div_pow,le_div_iff₀ (by positivity),mul_comm]
  exact h

end Clock

end TruthMines.Results.VacuumOpticalContinuation
