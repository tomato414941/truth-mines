import TruthMines.FiveBody.OuterMap

/-!
# Occupation after discarding a bounded center-of-mass window
-/

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange

set_option synthInstance.maxSize 4096

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {T : ℝ} {c : ENNReal}
    {s : Set (FullPhase ι)}

scoped instance configHaar : Measure.IsAddHaarMeasure (volume : Measure (Config ι)) := by
  change Measure.IsAddHaarMeasure (Measure.pi (fun _ : ι => (volume : Measure Space)))
  infer_instance

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [MeasureSpace A] [BorelSpace A]
    [FiniteDimensional ℝ A] [Measure.IsAddHaarMeasure (volume : Measure A)]

theorem reduced_occupation (hm : ∀ i, 0 < m i) (e : FullPhase ι ≃ₗ[ℝ] PairPhase × A)
    {Z : Set PairPhase} (hZ : MeasurableSet Z) {G : A → ENNReal} (hG : Measurable G)
    (hs : ∀ z ∈ s, ∃ (τ : ℝ) (x v : ℝ → Config ι), τ ∈ Icc 0 T ∧ (x 0,v 0) = z ∧
      Regular m x v (Icc 0 τ) ∧ (∀ t ∈ Icc 0 τ, (e (x t,v t)).1 ∈ Z) ∧
      c ≤ ∫⁻ t in Icc 0 τ, G (e (x t,v t)).2) :
    c * volume s ≤ jacobian e * volume Z * (∫⁻ y, G y) * ENNReal.ofReal T := by
  rw [← lift_integral e hZ hG]
  apply newton_occupation hm (measurable_lift e hZ hG)
  intro z hz
  obtain ⟨τ,x,v,ht,he,hr,hz',hc⟩ := hs z hz
  refine ⟨τ,x,v,ht,he,hr,hc.trans_eq (setLIntegral_congr_fun measurableSet_Icc ?_)⟩
  intro t h
  simp only [liftTest,indicator_of_mem (hz' t h)]

lemma phase_volume_factor (p : Fin 5 ≃ ι) (I : Bundle ≃ₗ[ℝ] Centers × Interior)
    (a b : PairMass) (e : Arrangement) :
    jacobian (coordinates p I a b e) ≠ ⊤ ∧ jacobian (directCoordinates p I a b e) ≠ ⊤ :=
  ⟨jacobian_finite _,jacobian_finite _⟩

end PhaseChange
end TruthMines.FiveBody
