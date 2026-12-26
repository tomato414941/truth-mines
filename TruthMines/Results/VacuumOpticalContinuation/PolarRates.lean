module

public import TruthMines.Results.VacuumOpticalContinuation.FrameRates
import Mathlib.Tactic.Linarith

/-! # Recovering the full observer deformation by polarization -/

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

variable {b τ : ℝ}

include ht hc in
private theorem mixed (hp : p ∈ A.e.source) (hn : 0 < lapse (m (A.e p)))
    (H : ∀ X : TangentSpace I₄ p, g.form p (A.N p) X = 0 → g.form p X X ≤ 1 →
      |τ*g.form p (D A.N p X) X| ≤ b)
    {E : Mat} {i j : Idx}
    (hi : g.form p (A.N p) (A.axis E p i) = 0)
    (hj : g.form p (A.N p) (A.axis E p j) = 0)
    (hii : g.form p (A.axis E p i) (A.axis E p i) = 1)
    (hjj : g.form p (A.axis E p j) (A.axis E p j) = 1)
    (hij : g.form p (A.axis E p i) (A.axis E p j) = 0) :
    |τ*g.form p (D A.N p (A.axis E p i)) (A.axis E p j)| ≤ 3*b := by
  have hji := (g.symmetric _ (A.axis E p j) (A.axis E p i)).trans hij
  have h := H ((1/2:ℝ) • (A.axis E p i + A.axis E p j)) (by simp [hi,hj]) (by
    simp only [map_smul,map_add,_root_.smul_apply,_root_.add_apply,smul_eq_mul,hii,hjj,hij,hji]
    norm_num)
  simp only [map_smul,map_add,_root_.smul_apply,_root_.add_apply,smul_eq_mul] at h
  have h1 := H _ hi hii.le
  have h2 := H _ hj hjj.le
  rw [← A.axes_symmetry ht hc hp hn hi hj] at h
  rw [abs_le] at h h1 h2 ⊢
  constructor <;> linarith only [h.1,h.2,h1.1,h1.2,h2.1,h2.2]

include ht hc in
theorem all_rates (hp : p ∈ A.e.source) (hn : 0 < lapse (m (A.e p)))
    (hb : 0 ≤ b)
    (acc : ∀ X : TangentSpace I₄ p, g.form p (A.N p) X = 0 → g.form p X X ≤ 1 →
      |τ*g.form p (D A.N p (A.N p)) X| ≤ b)
    (H : ∀ X : TangentSpace I₄ p, g.form p (A.N p) X = 0 → g.form p X X ≤ 1 →
      |τ*g.form p (D A.N p X) X| ≤ b)
    {E : Mat} (hE : ∀ i, E i 0 = normal (m (A.e p)) i)
    (hd : Eᵀ * m (A.e p) * E = diagonal (fun μ => if μ = 0 then -1 else 1))
    (i j : Idx) : |τ*inFrame E (A.entries D p) i j| ≤ 3*b := by
  have hg (x y : Idx) : g.form p (A.axis E p x) (A.axis E p y) =
      if x = y then (if x = 0 then -1 else 1) else 0 := by
    rw [A.pair_entry hp,hd,diagonal_apply]
  have ht' (x : Idx) (hx : x ≠ 0) :
      g.form p (A.N p) (A.axis E p x) = 0 ∧
      g.form p (A.axis E p x) (A.axis E p x) = 1 := by
    rw [← A.normal_axis hp hE,hg,hg]
    simp [hx,Ne.symm hx]
  rw [← A.rate_entry]
  by_cases hj : j = 0
  · rw [hj,A.normal_axis hp hE,A.unit_perp hc hp,mul_zero,abs_zero]
    positivity
  obtain ⟨oj,uj⟩ := ht' j hj
  by_cases hi : i = 0
  · rw [hi,A.normal_axis hp hE]
    exact (acc _ oj uj.le).trans (by linarith only [hb])
  by_cases hij : i = j
  · rw [hij]
    exact (H _ oj uj.le).trans (by linarith only [hb])
  obtain ⟨oi,ui⟩ := ht' i hi
  exact A.mixed ht hc hp hn H oi oj ui uj (by simp [hg,hij])

end Clock

end TruthMines.Results.VacuumOpticalContinuation
