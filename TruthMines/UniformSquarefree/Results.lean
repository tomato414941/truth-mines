import TruthMines.UniformSquarefree.Progressions
import TruthMines.UniformSquarefree.AffineDensity

/-! # Squarefree integers in short arithmetic progressions -/

open Real Finset SquarefreeBoxes Polynomial PolynomialPowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

/-- The error is a square root of the number of terms times an arbitrarily
small power of a common upper bound for the start, step and length. -/
theorem squarefree_progressions {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (a q N : ℕ) (H : ℝ), 0 < q → a.Coprime q → 0 < N →
      (a : ℝ) ≤ H → (q : ℝ) ≤ H → (N : ℝ) ≤ H →
      |(#((range N).filter (fun n => Squarefree (a + q*n))) : ℝ) -
        N * (∏' p : Nat.Primes, if p.val ∣ q then (1 : ℝ) else 1 - 1 / (p.val : ℝ)^2)| ≤
        B * (N : ℝ)^(1/2 : ℝ) * H^ε := by
  obtain ⟨B,hB,h⟩ := UniformSquarefree.power_free 1 (le_refl 2) he
  refine ⟨B,hB,?_⟩
  intro a q N H hq hc hN ha hq' hn
  simpa only [count, free_two, value_affine, affine_density hc (by decide : 0 < 2),
    Nat.cast_ofNat] using h (affine a q) N H (affine_degree a hq) (affine_simple a hq)
      (affine_bounded ha hq') hN hn

end UniformSquarefree
