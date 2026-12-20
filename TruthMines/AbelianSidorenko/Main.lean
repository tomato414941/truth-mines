import TruthMines.AbelianSidorenko.RankLayer.Basic

open OAI.SidorenkoCounterexample

namespace AbelianSidorenko

/-- Sidorenko's inequality fails even for symmetric convolution kernels on finite
abelian groups. The pattern is the 13-point, 22-face incidence graph of family 161. -/
theorem exists_abelian_counterexample :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (f : G → ℝ),
      (∀ x, 0 ≤ f x) ∧ (∀ x, f (-x) = f x) ∧
      (∑ x, f x) = (Fintype.card G : ℝ) ∧
      (∑ x : Fin 13 → G, ∑ y : Fin 22 → G,
        ∏ j : Fin 22, ∏ i ∈ faces j, f (x i - y j)) < (Fintype.card G : ℝ) ^ 35 := by
  sorry

end AbelianSidorenko
