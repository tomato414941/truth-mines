module

public import TruthMines.Results.FourierTransport.Statement
public import TruthMines.Core.Analysis.TransportDual.Fourier.Means
public import TruthMines.Results.FourierTransport.Comparison

/-!
# Quadratic transport from the Fourier metric
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTransport

open TruthMines.Core.Analysis.FourierTransport

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold


variable {d : ℕ} {μ ν : Measure (Space d)} {p q D : ℝ}

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The squared cost has exponent 4/(4+d) at every moment order q above two. -/
theorem quadratic (d : ℕ) [NeZero d] (hq : 2 < q) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {M : ℝ},
    Integrable (fun x => ‖x‖^q) μ → Integrable (fun x => ‖x‖^q) ν →
    (∫ x, ‖x‖^q ∂μ) ≤ M → (∫ x, ‖x‖^q ∂ν) ≤ M →
    (∫ x, x ∂μ) = (∫ x, x ∂ν) →
    ∃ η : Measure (Space d × Space d), IsProbabilityMeasure η ∧ η.fst = μ ∧ η.snd = ν ∧
      Integrable (fun z => dist z.1 z.2 ^ (2:ℕ)) η ∧
      ∫ z, dist z.1 z.2 ^ (2:ℕ) ∂η ≤
        C * M^((2 - 2 * (4/(4+d:ℝ)))/q) * fourierDistance μ ν 2 ^ (4/(4+d:ℝ)) := by
  obtain ⟨C,hC,h⟩ := same_order d (by norm_num) hq
  refine ⟨C,hC,?_⟩
  intro μ ν _ _ M hμ hν hM hN he
  have hf := common_mean (second_of_moment hq hμ) (second_of_moment hq hν) he
  have hq' : 0 < q := by linarith
  simpa only [Real.rpow_two,show (2:ℝ)*2 = 4 by norm_num] using
    h (Tails.of_moment hq' hμ hM) (Tails.of_moment hq' hν hN) hf.optimal.angular

end TruthMines.FourierTransport
