import TruthMines.MetricVoting.UniformLists.Statement
import TruthMines.MetricVoting.GroupScores.Main

/-!
# The unrestricted guarantee as a limit of uniform list guarantees
-/

namespace TruthMines.MetricVoting.UniformLists

open GroupScores

/-- Transfer any unrestricted guarantee to a uniform list, independently of
the numbers of voters and candidates. -/
theorem transfer {K N : ℕ} (hK : 0 < K) (hN : K < N)
    (hgap : 4 * N ≤ (N-K)^2) {D : ℝ} (hd : Universal D) :
    Lists K (D + (D+1)*((N : ℝ)-K)/K) := by
  sorry

/-- Uniform lists of every sufficiently large length approach a factor D
precisely when that factor is attainable without a restriction on probabilities. -/
theorem limit_iff (D : ℝ) :
    Universal D ↔ ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ K ≥ k, Lists K (D+ε) := by
  sorry

/-- The six-draw estimate uses the same unrestricted bound as the existing
group-score theorem. -/
theorem five_of_universal (hd : Universal 2.12437422673) : Lists 5 2.997 := by
  sorry

/-- The numerical hypotheses are exactly the ones in the unrestricted theorem. -/
theorem five (f : Tables) {m M : Mesh} {X H : ℝ → ℝ}
    (hf : f.GridChecks m M X H) (bound : f.L ≤ 0.562187113365) :
    Lists 5 2.997 :=
  five_of_universal (distortion f hf bound)

end TruthMines.MetricVoting.UniformLists
