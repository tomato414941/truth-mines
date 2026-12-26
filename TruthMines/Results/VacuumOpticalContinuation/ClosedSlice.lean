module

public import TruthMines.Results.VacuumOpticalContinuation.ClockTransfer
public import TruthMines.VacuumShrinkingEndContinuation.CommutedEnergy

/-! # From interior tests to the closed spatial supremum -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumOpticalContinuation

namespace Atlas

open TruthMines.VacuumShrinkingEndContinuation

variable {X : Type*} [TopologicalSpace X]
  {P : Presentation X} {S₀ : Set X} {R Λ : ℝ} {Φ : V → X}

theorem Window.adm (W : Window P S₀ R Λ Φ) (h : cauchy P S₀) :
    ∃ O : Set V, IsOpen O ∧ cone R ⊆ O ∧
      (∀ i j, ContDiffOn ℝ 1 (fun q => form P Φ q i j) O) ∧
      IsLorentzianMetric4 (form P Φ) O ∧
      (∀ i, DifferentiableOn ℝ (fun q => admObserverVec4 (form P Φ) q i) O) ∧
      ContinuousOn (observerDeformationNorm4 (form P Φ)) O := by
  let dev := asDevelopment P h
  let m := form P Φ
  have hU := W.chart.open_target
  have hc := (W.toCone h).compatible_chart
  have hm : ∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun q => m q i j) W.chart.target :=
    contDiffOn_pullbackMetric_of_compatible dev hc hU Subset.rfl W.agreement
  have hl : IsLorentzianMetric4 m W.chart.target :=
    (satisfiesEinsteinVacuum4_pullbackMetric_of_compatible dev hc hU Subset.rfl W.agreement).lorentzian
  obtain ⟨ho,_,_,_,_,hn,_,hc'⟩ := contDiffOn_adm_fields4 hU hm hl
  refine ⟨_,ho,?_,fun i j => ((hm i j).of_le (by simp)).mono inter_subset_left,
    ?_,fun i => (hn i).differentiableOn (by simp),hc'⟩
  · intro q hq
    exact ⟨W.domain hq,(W.positive _ hq).det_pos⟩
  exact ⟨fun q hq => hl.symm q hq.1,fun q hq => hl.det_neg q hq.1,
    fun q hq => hl.exists_timelike q hq.1,fun q hq => hl.spatial_posDef q hq.1⟩

theorem event_mem {τ : ℝ} (ht : 0 < τ) (hr : τ ≤ R)
    {x : Space} (hx : ‖x‖ ≤ τ) : event (-τ) x ∈ cone R := by
  change mkSpacetimePt4 (-τ) x ∈ shrinkingCone4 R
  simp only [shrinkingCone4,mem_ofPred_eq,mkSpacetimePt4_zero,spatialPart4_mkSpacetimePt4,neg_neg]
  exact ⟨neg_le_neg hr,neg_lt_zero.mpr ht,hx⟩

theorem closed_bound (h : cauchy P S₀) {τ b : ℝ} (ht : 0 < τ) (hr : τ ≤ R)
    {O : Set V} (ho : cone R ⊆ O) (hc : ContinuousOn (observerDeformationNorm4 (form P Φ)) O)
    (hpoint : ∀ x : Space, ‖x‖ < τ → τ*observerDeformationNorm4 (form P Φ) (event (-τ) x) ≤ b) :
    τ*windowDeformationMax4 (asDevelopment P h) Φ (-τ) ≤ b := by
  let F := fun x : Space => observerDeformationNorm4 (form P Φ) (event (-τ) x)
  have hcont : ContinuousOn F (Metric.closedBall 0 τ) := by
    refine hc.comp (f := event (-τ)) (continuous_mkSpacetimePt4_slice _).continuousOn ?_
    intro x hx
    exact ho (event_mem ht hr (by simpa [Metric.mem_closedBall] using hx))
  have hb : sSup (F '' Metric.closedBall 0 τ) ≤ b/τ := by
    apply csSup_le ((Metric.nonempty_closedBall.mpr ht.le).image _)
    rintro _ ⟨x,hx,rfl⟩
    have hcl : x ∈ closure (Metric.ball (0:Space) τ) := by
      rwa [closure_ball (0:Space) ht.ne']
    have hsub : Metric.ball (0:Space) τ ⊆ Metric.closedBall 0 τ := Metric.ball_subset_closedBall
    refine ContinuousWithinAt.closure_le hcl ((hcont x hx).mono hsub)
      (continuousWithinAt_const (b := b/τ)) ?_
    intro y hy
    rw [le_div_iff₀ ht,mul_comm]
    exact hpoint y (by simpa [Metric.mem_ball] using hy)
  rw [mul_comm,← le_div_iff₀ ht,windowDeformationMax4,neg_neg]
  exact hb

end Atlas

end TruthMines.Results.VacuumOpticalContinuation
