module

public import TruthMines.Results.VacuumOpticalContinuation.WeylBlocks
public import TruthMines.Results.VacuumSimilarityRigidity.Current
public import TruthMines.Core.Geometry.Lorentzian.BelRobinsonPolarization

/-! # Recovering the electric and magnetic data from the geometric tensor -/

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

namespace Polar

variable {g : LorentzianMetric I₄ M} {p : M}
local notation "E" => TangentSpace I₄ p
variable {T : TangentSpace I₄ p} {b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p)}
    {W : CovariantFour (TangentSpace I₄ p)} (hw : IsWeylAt g W) (hb : Adapted g T b)

def entries (W : CovariantFour E) (b : Module.Basis (Fin 4) ℝ E) : Entries :=
  fun i j k l => W.eval (b i) (b j) (b k) (b l)

private def cutPair (W : CovariantFour E) (x y : E) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := by
  let U (a : E) := W.toLinearMap ![a,x,x,y] 2
  let V' (c : E) := W.toLinearMap ![x,x,c,y] 0
  have hv (a c : E) : U a c = V' c a := by
    simp only [U,V',CovariantFour.eval_slot0,CovariantFour.eval_slot2]
  exact {
    toFun := U
    map_add' := fun _ _ => LinearMap.ext fun z => by simp only [hv,map_add,LinearMap.add_apply]
    map_smul' := fun _ _ => LinearMap.ext fun z => by
      simp only [hv,map_smul,RingHom.id_apply,LinearMap.smul_apply] }

omit [IsManifold I₄ ∞ M] in
private theorem cut_eval (W : CovariantFour E) (x y a c : E) :
    cutPair W x y a c = W.eval a x c y := CovariantFour.eval_slot2 _ _ _ _ _ _

include p hw hb in
theorem tracefree (i j : Fin 4) : trace (entries W b) i j = 0 := by
  let R := (g.toPseudoRiemannianMetric.musical p).symm
  have ht : traceContraction R (fun x y => cutPair W (b i) (b j) x y) = 0 := by
    simp only [cut_eval]
    exact hw.trace_free (b i) (b j)
  have he : traceContraction R (fun x y => cutPair W (b i) (b j) x y) = ∑ k,
      cutPair W (b i) (b j) (b k) (R (b.coord k)) :=
    TraceContraction.trace_contraction_in_basis b R.toLinearMap _
  rw [he] at ht
  have hv (k : Fin 4) : R (b.coord k) = BelRobinson.weight k • b k :=
    BelRobinson.metric_raise_coord g b hb.2 k
  simp only [hv,map_smul,smul_eq_mul,cut_eval,Fin.sum_univ_four] at ht
  simpa [trace,entries,BelRobinson.weight] using ht

include p hw hb in
theorem fields : ∃ A B : STF, entries W b = expand (pair A B) :=
  decompose (fun _ _ _ _ => hw.alternating_first _ _ _ _)
    (fun _ _ _ _ => hw.exchange_pairs _ _ _ _) (tracefree hw hb)
    (hw.cyclic _ _ _ _)

end Polar

end TruthMines.Results.VacuumOpticalContinuation
