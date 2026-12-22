module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraphSpinNetworks
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPhysicalTransfer

/-!
# Spin networks in the original Wilson physical space

Specialize the finite-graph tensor-word result to the existing special
unitary group, spatial link configurations, product Haar, and Gauss
projection. No new Wilson space or Haar measure is introduced.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal BigOperators InnerProductSpace

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph

noncomputable section

section WilsonSlice

open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer

/-- Restriction of the actual unitary matrix representation to the
canonical special unitary gauge group. -/
def sunUnitaryInclusion (N : ℕ) : SUN N →* Matrix.unitaryGroup (Fin N) ℂ where
  toFun g := ⟨g.1, (Matrix.mem_specialUnitaryGroup_iff.1 g.2).1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_sunUnitaryInclusion (N : ℕ) : Continuous (sunUnitaryInclusion N) :=
  continuous_subtype_val.subtype_mk _

theorem injective_sunUnitaryInclusion (N : ℕ) : Function.Injective (sunUnitaryInclusion N) :=
  fun _ _ h => Subtype.ext (congrArg (fun g : Matrix.unitaryGroup (Fin N) ℂ => g.1) h)

variable {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ}

def sliceSource (e : SliceLink S) : Site4D (sliceLengths S) := e.1.1

def sliceTarget (e : SliceLink S) : Site4D (sliceLengths S) :=
  shiftSite e.1.1 e.1.2

theorem edgeAction_eq_sliceGauge (g : SliceGaugeGroup (S := S) (N := N)) :
    edgeAction (sliceSource (S := S)) sliceTarget g = sliceGauge g := by
  funext u e
  simp only [edgeAction, sliceSource, sliceTarget, sliceGauge, gaugeTransform, sliceLift,
    dite_eq_left e.2]

theorem edgePullL2_eq_WilsonGaugePull (g : SliceGaugeGroup (S := S) (N := N)) :
    edgePullL2 (sunHaar N) (sliceSource (S := S)) sliceTarget g = gaugePullLp g := by
  change Lp.compMeasurePreservingₗᵢ ℂ (edgeAction sliceSource sliceTarget g) _ =
    Lp.compMeasurePreservingₗᵢ ℂ (sliceGauge g) _
  congr 1
  exact edgeAction_eq_sliceGauge g

theorem graphGaugeFixed_eq_WilsonGaugeFixed :
    graphGaugeFixed (sunHaar N) (sliceSource (S := S)) sliceTarget =
      gaugeFixed (S := S) (N := N) := by
  ext f
  rw [mem_graphGaugeFixed, mem_gaugeFixed]
  simp_rw [edgePullL2_eq_WilsonGaugePull]

theorem vertexAverage_eq_WilsonGaussAverage (F : C(SliceSpace S N, ℂ)) :
    vertexAverage (sunHaar N) (sliceSource (S := S)) sliceTarget F = gaussContinuous F := by
  ext u
  rw [vertexAverage_apply, gaussContinuous_apply]
  simp_rw [edgeAction_eq_sliceGauge]

/-- The spin networks are dense in the repository's existing physical
Wilson space, with the same Haar measure and Gauss projection. -/
theorem dense_span_WilsonSpinNetworks :
    Dense (Submodule.span ℂ {f : gaugeFixed (S := S) (N := N) |
      ∃ (n : ℕ) (w : Fin n → CoefficientLetter (SliceLink S) (Fin N)),
        f.1 = gaussProjection (sliceToLp (linkCoefficientWord (sunUnitaryInclusion N)
          (continuous_sunUnitaryInclusion N) w))} :
      Set (gaugeFixed (S := S) (N := N))) := by
  let μ := sunHaar N
  let s := sliceSource (S := S)
  let t := sliceTarget (S := S)
  let P := graphGaugeFixed μ s t
  let R := sunUnitaryInclusion N
  have hR := continuous_sunUnitaryInclusion N
  have hP : P = gaugeFixed (S := S) (N := N) := graphGaugeFixed_eq_WilsonGaugeFixed
  have hProj (K L : Submodule ℂ (GraphLinkL2 (E := SliceLink S) μ))
      [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] (hKL : K = L) :
      K.starProjection = L.starProjection := by
    subst L
    rfl
  have hA : P.starProjection = gaussProjection (S := S) (N := N) :=
    (hProj P _ hP).trans gaussProjection_eq_starProjection.symm
  have hV {n : ℕ} (w : Fin n → CoefficientLetter (SliceLink S) (Fin N)) :
      (graphSpinNetworkVector μ R hR s t w : GraphLinkL2 μ) =
        gaussProjection (sliceToLp (linkCoefficientWord R hR w)) := by
    change P.starProjection (graphToL2 μ (linkCoefficientWord R hR w)) = _
    exact DFunLike.congr_fun hA (graphToL2 μ (linkCoefficientWord R hR w))
  have h := dense_span_graphSpinNetworks μ R hR (injective_sunUnitaryInclusion N) s t
  rw [← hP]
  convert h using 3
  ext f
  constructor
  · rintro ⟨n,w,hw⟩
    refine ⟨n,w, Subtype.ext ?_⟩
    exact hw.trans (hV w).symm
  · rintro ⟨n,w,rfl⟩
    exact ⟨n,w, hV w⟩

end WilsonSlice

end
end TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph
