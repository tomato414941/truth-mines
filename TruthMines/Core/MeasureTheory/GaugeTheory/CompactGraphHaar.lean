module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Haar projection on a finite oriented graph

The configuration type is the product of the original link groups, and
vertex gauge transformations multiply oriented source and target ends.
The vertex Haar average on continuous functions is the true orthogonal
projection to the Gauss-fixed subspace of the original Haar-L² space.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal BigOperators InnerProductSpace

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph

noncomputable section

variable {E V G : Type*} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

section GaugeAverage

variable [Fintype E] [Fintype V] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

def edgeAction (s t : E → V) (g : V → G) (u : E → G) : E → G :=
  fun e => g (s e) * u e * (g (t e))⁻¹

omit [CompactSpace G] [T2Space G] [Fintype E] [Fintype V]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem continuous_edgeAction (s t : E → V) :
    Continuous (fun z : (V → G) × (E → G) => edgeAction s t z.1 z.2) := by
  refine continuous_pi fun e => ?_
  exact (((continuous_apply (s e)).comp continuous_fst).mul
    ((continuous_apply e).comp continuous_snd)).mul
    (((continuous_apply (t e)).comp continuous_fst).inv)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [Fintype E] [Fintype V] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem edgeAction_mul (s t : E → V) (g h : V → G) (u : E → G) :
    edgeAction s t (g*h) u = edgeAction s t g (edgeAction s t h u) := by
  funext e
  simp only [edgeAction, Pi.mul_apply, mul_inv_rev]
  group

def edgePullContinuous (s t : E → V) (g : V → G) :
    C(E → G, ℂ) → C(E → G, ℂ) :=
  fun f => f.comp ⟨edgeAction s t g, (continuous_edgeAction s t).comp
    (continuous_const.prodMk continuous_id)⟩

omit [CompactSpace G] [T2Space G] [Fintype E] [Fintype V] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem continuous_gaugeOrbit (s t : E → V) (F : C(E → G, ℂ)) :
    Continuous (fun g : V → G => edgePullContinuous s t g F) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact F.continuous.comp (continuous_edgeAction s t)

variable (μ : Measure G) [IsProbabilityMeasure μ]
local notation "GaugeHaar" => Measure.pi (fun _ : V => μ)

def vertexAverage (s t : E → V) (F : C(E → G, ℂ)) : C(E → G, ℂ) :=
  ∫ g : V → G, edgePullContinuous s t g F ∂GaugeHaar

omit [T2Space G] [Fintype E] in
theorem integrable_vertexOrbit (s t : E → V) (F : C(E → G, ℂ)) :
    Integrable (fun g : V → G => edgePullContinuous s t g F) GaugeHaar :=
  (continuous_gaugeOrbit s t F).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem vertexAverage_apply (s t : E → V) (F : C(E → G, ℂ)) (u : E → G) :
    vertexAverage μ s t F u = ∫ g : V → G, F (edgeAction s t g u) ∂GaugeHaar :=
  ((ContinuousMap.evalCLM ℂ u).integral_comp_comm (integrable_vertexOrbit μ s t F)).symm

theorem vertexAverage_invariant [Measure.IsMulRightInvariant μ]
    (s t : E → V) (F : C(E → G, ℂ)) (h : V → G) (u : E → G) :
    vertexAverage μ s t F (edgeAction s t h u) = vertexAverage μ s t F u := by
  rw [vertexAverage_apply, vertexAverage_apply]
  simp_rw [← edgeAction_mul]
  let e := MeasurableEquiv.mulRight h
  have hp : MeasurePreserving e GaugeHaar GaugeHaar := measurePreserving_mul_right _ h
  exact hp.integral_comp' (fun g : V → G => F (edgeAction s t g u))

omit [T2Space G] [Fintype E] in
theorem integrable_edgeEvaluation (s t : E → V) (F : C(E → G, ℂ)) (u : E → G) :
    Integrable (fun g : V → G => F (edgeAction s t g u)) GaugeHaar :=
  ((F.continuous.comp ((continuous_edgeAction s t).comp
    (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

/-- The genuine vertex-by-vertex Haar contraction in the uniform norm. -/
def vertexAverageCLM (s t : E → V) : C(E → G, ℂ) →L[ℂ] C(E → G, ℂ) :=
  ({ toFun := vertexAverage μ s t
     map_add' := fun f h => by
       apply ContinuousMap.ext
       intro u
       simp only [vertexAverage_apply, ContinuousMap.add_apply]
       exact integral_add (integrable_edgeEvaluation μ s t f u) (integrable_edgeEvaluation μ s t h u)
     map_smul' := fun a f => by
       apply ContinuousMap.ext
       intro u
       simp only [vertexAverage_apply, ContinuousMap.smul_apply, RingHom.id_apply]
       exact integral_smul a _ } : C(E → G, ℂ) →ₗ[ℂ] C(E → G, ℂ)).mkContinuous 1 (by
    intro f
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
    intro x
    change ‖vertexAverage μ s t f x‖ ≤ ‖f‖
    rw [vertexAverage_apply]
    simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := GaugeHaar)
        (Eventually.of_forall fun g => f.norm_coe_le_norm (edgeAction s t g x))))

theorem vertexAverageCLM_apply (s t : E → V) (F : C(E → G, ℂ)) :
    vertexAverageCLM μ s t F = vertexAverage μ s t F := rfl

omit [Fintype V] in
theorem measurePreserving_edgeAction [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    (s t : E → V) (g : V → G) :
    MeasurePreserving (edgeAction s t g) (Measure.pi (fun _ : E => μ)) (Measure.pi (fun _ : E => μ)) := by
  refine measurePreserving_pi (μ := fun _ : E => μ) (ν := fun _ : E => μ)
    (f := fun e a => g (s e) * a * (g (t e))⁻¹) fun e => ?_
  exact (measurePreserving_mul_right μ (g (t e))⁻¹).comp (measurePreserving_mul_left μ (g (s e)))

section PhysicalFixedSpace
variable [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
local notation "LinkHaar" => Measure.pi (fun _ : E => μ)

abbrev GraphLinkL2 := Lp ℂ 2 (Measure.pi fun _ : E => μ)

def edgePullL2 (s t : E → V) (g : V → G) :
    GraphLinkL2 (E := E) μ →ₗᵢ[ℂ] GraphLinkL2 (E := E) μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (edgeAction s t g) (measurePreserving_edgeAction μ s t g)

abbrev graphToL2 : C(E → G, ℂ) →L[ℂ] GraphLinkL2 (E := E) μ :=
  ContinuousMap.toLp 2 LinkHaar ℂ

omit [Fintype V] in
theorem edgePullL2_toL2 (s t : E → V) (g : V → G) (F : C(E → G, ℂ)) :
    edgePullL2 μ s t g (graphToL2 μ F) = graphToL2 μ (edgePullContinuous s t g F) := by
  apply Lp.ext
  have h := measurePreserving_edgeAction μ s t g
  have h₁ := Lp.coeFn_compMeasurePreserving (graphToL2 μ F) h
  have h₂ := h.quasiMeasurePreserving.ae_eq_comp
    (ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) LinkHaar (𝕜 := ℂ) F)
  have h₃ := ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) LinkHaar (𝕜 := ℂ)
    (edgePullContinuous s t g F)
  exact h₁.trans (h₂.trans h₃.symm)

def graphGaugeFixed (s t : E → V) : Submodule ℂ (GraphLinkL2 (E := E) μ) :=
  ⨅ g : V → G,
    ((edgePullL2 μ s t g).toContinuousLinearMap - ContinuousLinearMap.id ℂ _).ker

omit [Fintype V] in
theorem mem_graphGaugeFixed (s t : E → V) {f : GraphLinkL2 (E := E) μ} :
    f ∈ graphGaugeFixed μ s t ↔ ∀ g : V → G, edgePullL2 μ s t g f = f := by
  rw [graphGaugeFixed, Submodule.mem_iInf]
  exact forall_congr' fun g => by
    change edgePullL2 μ s t g f - f = 0 ↔ _
    exact sub_eq_zero

omit [Fintype V] in
theorem isClosed_graphGaugeFixed (s t : E → V) :
    IsClosed (graphGaugeFixed μ s t : Set (GraphLinkL2 (E := E) μ)) := by
  rw [graphGaugeFixed, Submodule.coe_iInf]
  exact isClosed_iInter fun g => ((edgePullL2 μ s t g).toContinuousLinearMap -
    ContinuousLinearMap.id ℂ _).isClosed_ker

instance (s t : E → V) : CompleteSpace (graphGaugeFixed μ s t) :=
  (isClosed_graphGaugeFixed μ s t).completeSpace_coe

theorem vertexAverage_eq_graphProjection (s t : E → V) (F : C(E → G, ℂ)) :
    (graphGaugeFixed μ s t).starProjection (graphToL2 μ F) =
      graphToL2 μ (vertexAverage μ s t F) := by
  apply (graphGaugeFixed μ s t).eq_starProjection_of_mem_of_inner_eq_zero
  · rw [mem_graphGaugeFixed]
    intro g
    rw [edgePullL2_toL2]
    congr 1
    exact ContinuousMap.ext fun u => vertexAverage_invariant μ s t F g u
  · intro w hw
    rw [inner_eq_zero_symm, inner_sub_right, sub_eq_zero]
    let L : C(E → G, ℂ) →L[ℂ] ℂ := (innerSL ℂ w).comp (graphToL2 μ)
    change ⟪w, graphToL2 μ F⟫_ℂ =
      L (∫ g : V → G, edgePullContinuous s t g F ∂GaugeHaar)
    rw [← L.integral_comp_comm (integrable_vertexOrbit μ s t F)]
    have he (g : V → G) : L (edgePullContinuous s t g F) = ⟪w, graphToL2 μ F⟫_ℂ := by
      change ⟪w, graphToL2 μ (edgePullContinuous s t g F)⟫_ℂ = _
      rw [← edgePullL2_toL2]
      have hwg := (mem_graphGaugeFixed μ s t).mp hw g
      calc
        _ = ⟪edgePullL2 μ s t g w, edgePullL2 μ s t g (graphToL2 μ F)⟫_ℂ := by rw [hwg]
        _ = _ := (edgePullL2 μ s t g).inner_map_map w (graphToL2 μ F)
    exact (integral_eq_const (Eventually.of_forall he)).symm

end PhysicalFixedSpace
end GaugeAverage

end
end TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph
