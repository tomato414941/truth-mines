import TruthMines.MetricVoting.Model

/-!
# A lower bound of 17/8 for randomized rules given both kinds of information

For fixed k and n a *single* information state defeats all lotteries. Thus the
adversary can choose the hidden rankings and the geometry after seeing the distribution,
without knowing the outcome of the rule's random bits.
-/

namespace TruthMines.MetricVoting

/-- With 5k+n candidates and ten voters, a complete pairwise matrix together with the
first k entries of every ballot does not suffice for distortion below 17/8 in the limit.
The profiles witnessing the bound may depend on the lottery, but all agree with P. -/
theorem prefix_pairwise_lower_bound (k n : ℕ) (hk : 0 < k) (hn : 0 < n) (D : ℝ)
    (hD : D < 2 + (n : ℝ) / (8 * n + 15)) :
    ∃ P : Profile (Candidate k n), Valid P ∧
      ∀ p : Lottery (Candidate k n), ∃ Q : Profile (Candidate k n),
        Valid Q ∧ Agree k P Q ∧ Beats Q p D := by
  sorry

end TruthMines.MetricVoting
