module

public import TruthMines.MetricVoting.ThreeTypes.Checks
import TruthMines.MetricVoting.TwoLevel.Sharp

/-! # The sharp uniform threshold with at most three rankings -/

@[expose] public section

namespace TruthMines.MetricVoting.ThreeTypes

theorem necessary {D : ℝ} (h : Attainable D) : TwoLevel.Family 0 D := by
  sorry

theorem sufficient (hc : Certificate) {D : ℝ} (h : TwoLevel.Family 0 D) :
    WeaklyAttainable D := by
  sorry

theorem strict {D : ℝ} (h : WeaklyAttainable D) : Attainable D := by
  intro C V _ _ _ _ P hP hn
  obtain ⟨p,hp⟩ := h C V P hP hn
  exact ⟨p,fun d hd => hp d.toPseudoMetricSpace fun v i j hij => (hd v i j hij).le⟩

theorem sharp (hc : Certificate) (D : ℝ) : Attainable D ↔ TwoLevel.Family 0 D :=
  ⟨necessary,fun h => strict (sufficient hc h)⟩

theorem sharp_weak (hc : Certificate) (D : ℝ) : WeaklyAttainable D ↔ TwoLevel.Family 0 D :=
  ⟨fun h => necessary (strict h),sufficient hc⟩

theorem enclosure (hc : Certificate) :
    ¬ Attainable 2.11263537 ∧ WeaklyAttainable 2.11263538 := by
  rw [sharp hc,sharp_weak hc,← TwoLevel.uniform,← TwoLevel.uniform_weak]
  exact TwoLevel.enclosure

end TruthMines.MetricVoting.ThreeTypes
