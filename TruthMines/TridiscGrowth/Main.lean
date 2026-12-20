import TruthMines.TridiscGrowth.Polynomial
import TruthMines.TridiscGrowth.Tree

/-!
# Growth of the scalar von Neumann constant on the tridisc

For every positive integer `t` the worst ratio for degree at most `4^(t^6+1)` is
at least `t/32`. In particular, even on triples of commuting nilpotent contractions
in finite dimension there is no degree-independent bound.
-/

noncomputable section

namespace TruthMines.TridiscGrowth

/-- A power of log degree lower bound for Paulsen's scalar polynomial inequality
for three commuting contractions (AIM 045). -/
theorem tridisc_growth (t : ℕ) (ht : 0 < t) :
    ∃ (p : MvPolynomial (Fin 3) ℂ),
      p.totalDegree ≤ 4 ^ (t ^ 6 + 1) ∧
      (∀ z : Fin 3 → ℂ, (∀ i, ‖z i‖ ≤ 1) → ‖MvPolynomial.eval z p‖ ≤ 1) ∧
      ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
        (_ : FiniteDimensional ℂ E) (T : Fin 3 → E →L[ℂ] E),
        (∀ i j, Commute (T i) (T j)) ∧ (∀ i, ‖T i‖ ≤ 1) ∧
        (∀ i, IsNilpotent (T i)) ∧ (t : ℝ) / 32 ≤ ‖opEval T p‖ := by
  obtain ⟨F, hF, hm, hn⟩ := scalar_wave ht
  obtain ⟨hd, hs, hv⟩ := to_polynomial hF
  rw [← pow_mul] at hd
  refine ⟨polynomial F, hd, closed_bound _ (fun z hz => by rw [hv]; exact hn z hz),
    Model (t ^ 2), inferInstance, inferInstance, inferInstance, triple (t ^ 2),
    triple_commute _, triple_contract _, triple_nilpotent _, ?_⟩
  let R := ‖opEval (triple (t ^ 2)) (polynomial F)‖
  have hr : 0 ≤ R := norm_nonneg (opEval (triple (t ^ 2)) (polynomial F))
  have hw : weight (t ^ 2) 0 ≤ 4 * (t : ℝ) ^ 2 := by
    refine (weight_le _ _).trans ?_
    rw [Nat.cast_pow]
    have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht
    nlinarith
  have he : ‖selected (t ^ 2) (polynomial F)‖ = (t : ℝ) ^ 3 / 8 := by
    rw [hs, hm, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_ofNat]
  have hl : (t : ℝ) ^ 3 / 8 ≤ R * (4 * (t : ℝ) ^ 2) := by
    rw [← he]
    exact (selected_le _ _).trans (mul_le_mul_of_nonneg_left hw hr)
  change (t : ℝ) / 32 ≤ R
  apply le_of_mul_le_mul_right _ (show 0 < (t : ℝ) ^ 2 by positivity)
  linarith only [hl]

end TruthMines.TridiscGrowth
