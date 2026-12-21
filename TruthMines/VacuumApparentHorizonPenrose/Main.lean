module

public import TruthMines.VacuumApparentHorizonPenrose.HorizonArea

/-!
# A vacuum counterexample to the future-only apparent-horizon Penrose inequality

The two numerical premises below are discharged by the independent interval
verifier in `certificates/vacuum-apparent-horizon-penrose`. The reduction in
Lean includes the vacuum constraints, both asymptotic ends, the ADM limits,
smooth existence at both poles, global outermostness and the area comparison.
See the certificate documentation for the mathematical bridge to the verifier.

The external target is the pure vacuum case of Mars (2009), §3, equation (23),
with future outer expansion H + tr_S k. The other future expansion is positive
on this surface. No claim is made for minimizing enclosures, for a hypothesis
excluding past marginal surfaces, or for evolution and cosmic censorship.

The Schwarzschild equality check in `SchwarzschildCalibration` is independent
of the numerical premises.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Measure Set
open scoped ContDiff ENNReal Real Topology

namespace TruthMines.VacuumApparentHorizonPenrose

open TruthMines.VacuumTrappedSurfaces


/-- Both the global defining-function region and the more general local
    boundary formulation give the same outermost surface. -/
theorem exists_vacuum_counterexample_with_local_frontier
    (hc : AxisymmetricCoreBounds) (hg : AxisymmetricGraphBounds) :
    ∃ (g k : Sym2Field3) (m_ADM : ℝ) (S_H : BoundingSurfaceP3),
      0 < m_ADM ∧
      IsCompleteTwoEndedAFVacuumData3 g k m_ADM 0 m_ADM ∧
      ContDiffOn ℝ (⊤ : ℕ∞) S_H.definingFn puncturedSpace3 ∧
      IsOutermostFutureMOTSP3 g k S_H ∧
      localTrappedRegion g k = closedSide S_H ∧
      S_H.carrier = puncturedSpace3 ∩ frontier (localTrappedRegion g k) ∧
      (∀ x ∈ S_H.carrier, 0 < surfaceTrace3 g k S_H.definingFn x) ∧
      (∀ x ∈ S_H.carrier,
        meanCurvature3 g S_H.definingFn x - surfaceTrace3 g k S_H.definingFn x < 0) ∧
      16 * Real.pi * m_ADM ^ 2 < riemannianSurfaceAreaP3 g S_H := by
  obtain ⟨f,hf⟩ := exists_ax_graph hc hg
  obtain ⟨hmots,hregion,hfront⟩ := hf.outermost hc hg
  refine ⟨axMetric,axTensor,axADM,hf.surface hc,(axADM_pos_and_bound hc).1,
    ax_isCompleteTwoEndedAFVacuumData3 hc,hf.smooth_level hc,hmots,hregion,hfront,
    hf.trace_pos hc hg,?_,hf.area_gt hc⟩
  intro x hx
  have he := hmots.is_mots x hx
  unfold futureOuterExpansion3 at he
  have hp : 0 < surfaceTrace3 axMetric axTensor (hf.surface hc).definingFn x :=
    hf.trace_pos hc hg x hx
  linarith

/-- Reduction of the two-ended, zero-momentum, positive-trace counterexample
    to the compact ODE and graph interval bounds. -/
theorem exists_pure_vacuum_outermost_mots_violating_penrose_inequality
    (hc : AxisymmetricCoreBounds) (hg : AxisymmetricGraphBounds) :
    ∃ (g k : Sym2Field3) (m_ADM : ℝ) (S_H : BoundingSurfaceP3),
      0 < m_ADM ∧
      IsCompleteTwoEndedAFVacuumData3 g k m_ADM 0 m_ADM ∧
      ContDiffOn ℝ (⊤ : ℕ∞) S_H.definingFn puncturedSpace3 ∧
      IsOutermostFutureMOTSP3 g k S_H ∧
      (∀ x ∈ S_H.carrier, 0 < surfaceTrace3 g k S_H.definingFn x) ∧
      (∀ x ∈ S_H.carrier,
        meanCurvature3 g S_H.definingFn x - surfaceTrace3 g k S_H.definingFn x < 0) ∧
      16 * Real.pi * m_ADM ^ 2 < riemannianSurfaceAreaP3 g S_H := by
  obtain ⟨g,k,m,S,hm,hd,hs,ho,_,_,ht,hn,ha⟩ :=
    exists_vacuum_counterexample_with_local_frontier hc hg
  exact ⟨g,k,m,S,hm,hd,hs,ho,ht,hn,ha⟩

/-- Future-only apparent-horizon inequality with nonnegative surface trace
    in the complete two-ended vacuum class. -/
def PureVacuumOutermostMOTSPenroseInequality : Prop :=
  ∀ (g k : Sym2Field3) (E_ADM : ℝ) (P_ADM : Vec3) (m_ADM : ℝ) (S_H : BoundingSurfaceP3),
    IsCompleteTwoEndedAFVacuumData3 g k E_ADM P_ADM m_ADM →
    IsOutermostFutureMOTSP3 g k S_H →
    (∀ x ∈ S_H.carrier, 0 ≤ surfaceTrace3 g k S_H.definingFn x) →
    Real.sqrt (riemannianSurfaceAreaP3 g S_H / (16 * Real.pi)) ≤ m_ADM

/-- Under the same certified numerical obligations, the future-only inequality fails. -/
theorem pure_vacuum_apparent_horizon_penrose_conjecture_false
    (hc : AxisymmetricCoreBounds) (hg : AxisymmetricGraphBounds) :
    ¬ PureVacuumOutermostMOTSPenroseInequality := by
  intro hConj
  obtain ⟨g, k, m_ADM, S_H, hm_pos, hData, _, hMOTS, hTrPos, _, hAreaGt⟩ :=
    exists_pure_vacuum_outermost_mots_violating_penrose_inequality hc hg
  have hTrNonneg : ∀ x ∈ S_H.carrier, 0 ≤ surfaceTrace3 g k S_H.definingFn x :=
    fun x hx => le_of_lt (hTrPos x hx)
  have hLe : Real.sqrt (riemannianSurfaceAreaP3 g S_H / (16 * Real.pi)) ≤ m_ADM :=
    hConj g k m_ADM 0 m_ADM S_H hData hMOTS hTrNonneg
  have hPiPos : 0 < 16 * Real.pi := by positivity
  have hDivGt : m_ADM ^ 2 < riemannianSurfaceAreaP3 g S_H / (16 * Real.pi) :=
    (lt_div_iff₀ hPiPos).mpr (by linarith)
  have hSqLe : riemannianSurfaceAreaP3 g S_H / (16 * Real.pi) ≤ m_ADM ^ 2 := by
    have hNonneg : 0 ≤ riemannianSurfaceAreaP3 g S_H / (16 * Real.pi) :=
      le_trans (sq_nonneg m_ADM) (le_of_lt hDivGt)
    have hSqrtNn : 0 ≤ Real.sqrt (riemannianSurfaceAreaP3 g S_H / (16 * Real.pi)) :=
      Real.sqrt_nonneg _
    calc riemannianSurfaceAreaP3 g S_H / (16 * Real.pi)
        = (Real.sqrt (riemannianSurfaceAreaP3 g S_H / (16 * Real.pi))) ^ 2 :=
          (Real.sq_sqrt hNonneg).symm
      _ ≤ m_ADM ^ 2 := pow_le_pow_left₀ hSqrtNn hLe 2
  exact (not_le_of_gt hDivGt) hSqLe

end TruthMines.VacuumApparentHorizonPenrose
