module

public import TruthMines.Results.VacuumOpticalContinuation.Price
public import TruthMines.Results.VacuumSimilarityRigidity.CompactDivergence
import Mathlib.Tactic.Linarith

/-! # The exact weighted divergence in an arbitrary adapted frame -/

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

open NullOptics
variable {g : LorentzianMetric I₄ M} {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
  (ht : D.torsion = 0) (hc : g.toPseudoRiemannianMetric.Compatible D)
  (hr : ∀ p, ricciTensor D hs ht p = 0)
  (r : Past g D) {p : M}
local notation "J" => current g D hs ht r.observer
local notation "T" => r.observer
local notation "W" => loweredRiemann g.toPseudoRiemannianMetric D hs ht

namespace Past

include hc in
private theorem tangential (hp : p ∈ r.domain) (X : TangentSpace I₄ p) :
    g.form p (D T p X) (T p) = 0 := by
  have dt := (r.smooth_T p).mdifferentiableAt (by simp)
  have h : mvfderiv I₄ (g.toPseudoRiemannianMetric.pairField T T) p X =
      g.form p (D T p X) (T p) + g.form p (D T p X) (T p) := hc p T T dt dt X
  have eq : g.toPseudoRiemannianMetric.pairField T T =ᶠ[𝓝 p] (fun _ => -1) :=
    (r.domain_open.eventually_mem hp).mono fun _ hx => r.unit _ hx
  rw [same_deriv eq,mvfderiv_const,zero_apply] at h
  linarith only [h]

variable {b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p)}
  (hb : Adapted g (r.observer p) b) {A B : STF}
  (h : Polar.entries (loweredRiemann g.toPseudoRiemannianMetric D hs ht p) b =
    Polar.expand (Polar.pair A B))

include hb h in
private theorem value :
    mvfderiv I₄ r.h p (J p) =
      -(mvfderiv I₄ r.h p (T p)) * STF.size A B +
        ∑ i : Fin 3, mvfderiv I₄ r.h p (b i.succ) * STF.flux A B i := by
  have e : g.form p (J p) (T p) = STF.size A B := by
    rw [current_pair,← hb.1,Polar.lookup hb h,Polar.energy]
  have f (i : Fin 3) : g.form p (J p) (b i.succ) = STF.flux A B i := by
    rw [current_pair,← hb.1,Polar.lookup hb h,Polar.momentum]
  rw [Polar.expand_vector hb (J p),map_add,map_sum]
  simp only [e,f,map_smul,smul_eq_mul,neg_mul,mul_neg,mul_comm]

include hc hr hb h in
private theorem observer_term (hp : p ∈ r.domain) :
    expansion D J p = -(∑ j : Fin 3, g.form p (D T p (T p)) (b j.succ) *
        (3 * STF.flux A B j)) +
      ∑ i : Fin 3, ∑ j : Fin 3,
        g.form p (D T p (b i.succ)) (b j.succ) * (3 * STF.stress A B i j) := by
  rw [divergence_formula g D hs ht hc hr T r.smooth_T p b hb.2,Fin.sum_univ_succ,hb.1]
  simp only [Polar.at_spatial («W» := W p) hb _ (r.tangential hc hp _),
    Polar.motion hb h,Polar.traction hb h,BelRobinson.weight]
  simp

include hc hr in
theorem signed (hp : p ∈ r.domain) :
    0 ≤ r.h p * expansion D J p + mvfderiv I₄ r.h p (J p) := by
  obtain ⟨b,hb,sign⟩ := r.sign p hp
  obtain ⟨A,B,h⟩ := Polar.fields (loweredRiemann_isWeylAt g D hs ht hc p (hr p)) hb
  rw [observer_term hs ht hc hr r hb h hp,value hs ht r hb h]
  refine le_trans (sign A B) (le_of_eq ?_)
  simp only [power,Fin.sum_univ_three]
  ring

end Past

end TruthMines.Results.VacuumOpticalContinuation
