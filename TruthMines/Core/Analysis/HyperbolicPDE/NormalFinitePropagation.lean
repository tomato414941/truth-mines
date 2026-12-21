module

public import TruthMines.Core.Analysis.HyperbolicPDE.NormalAction

/-!
# Domain of dependence in a normal Lorentzian slicing

The speed condition uses the actual induced metric and its inverse. The physical source is
unrestricted outside the domain swept out by the moving sublevel set.
-/

@[expose] public section
noncomputable section

open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Core.Analysis.HyperbolicPDE.NormalSpacelikeSlices

variable {E H M F K S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  [TopologicalSpace S] [ChartedSpace K S] [IsManifold J ∞ S] [FiniteDimensional ℝ F]
  {g : LorentzianMetric I M} (Q : NormalSpacelikeSlices I J (S := S) g)

/-- The squared lapse times the spatial dual-metric length of the front covector.
The relative determinant density does not appear in a characteristic speed. -/
def frontSpeedSq (ψ : S → ℝ) (r : ℝ) (x : S) : ℝ :=
  Q.lapse r x ^ 2 * spatialD J ψ x
    ((spacelikeFlatEquiv I J g (Q.slice r) x (Q.spacelike r x)).symm (spatialD J ψ x))

variable [MeasurableSpace S] [CompactSpace S] [BorelSpace S]

/-- A regular stationary scalar wave on a compact normal slicing with zero data on an
initial open sublevel has zero displacement and velocity on the shrinking sublevel. The
speed bound is independent of the reference time and density. No condition on the forcing
outside the intervening open sublevels, or on the level boundary, is imposed. -/
def StationaryWaveDomainOfDependence (ref : ℝ) (μ : Measure S) : Prop :=
  ∀ (T : Set ℝ), IsOpen T → ∀ (K₀ R c : ℝ), 0 ≤ c →
    GrowthControlledOn (Q.waveCoefficients ref) T K₀ →
    ∀ (ψ : S → ℝ), ContMDiff J 𝓘(ℝ, ℝ) 1 ψ →
    (∀ r ∈ T, ∀ x, Q.frontSpeedSq ψ r x ≤ c ^ 2) →
    ∀ (u v b F₀ : ℝ → S → ℝ),
    VariationalRegularityOn (Q.waveCoefficients ref) T u v b (Q.weightedSource ref F₀) →
    Q.IsStationaryWaveOn ref μ T u v F₀ →
    ∀ (s t : ℝ), s ≤ t → Icc s t ⊆ T →
    EqOn (u s) (fun _ => 0) {x | ψ x < R} →
    EqOn (v s) (fun _ => 0) {x | ψ x < R} →
    (∀ r ∈ Icc s t, EqOn (F₀ r) (fun _ => 0) {x | ψ x < R - c * (r-s)}) →
    EqOn (u t) (fun _ => 0) {x | ψ x < R - c * (t-s)} ∧
      EqOn (v t) (fun _ => 0) {x | ψ x < R - c * (t-s)}

end TruthMines.Core.Analysis.HyperbolicPDE.NormalSpacelikeSlices
