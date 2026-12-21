module

public import TruthMines.BinaryRamsey.Induction

/-!
# A uniform counting bound for Bradač’s ordered binary pairings
-/

@[expose] public section

namespace TruthMines.BinaryRamsey

open Finset

private theorem exists_initial (b : ℕ) : ∃ c : ℝ, 0 < c ∧ 2*c*2^b ≤ 1 := by
  refine ⟨1 / (2*2^b), by positivity, ?_⟩
  field_simp
  norm_num

private theorem toggle_cliques {ι : Type*} [LinearOrder ι] (M : Matrix ι ι (ZMod 2))
    (S : Finset ι) (r : ℕ) : cliques (toggle M) 0 S r = cliques M 1 S r := by
  ext T
  rw [mem_cliques, mem_cliques]
  have he (i j : ι) : toggle M i j = 0 ↔ M i j = 1 := by
    rw [toggle_apply]
    rcases bit_cases (M i j) with h | h <;> rw [h] <;> simp [one_add_one]
  simp only [ConstantAbove, he]

/-- A uniform lower bound on the number of blue cliques in every ordered binary
pairing construction. The gap `a` is arbitrary. On the diagonal the loss in the
leading coefficient is an absolute factor independent of `s`. -/
theorem ordered_pairing_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (s a n : ℕ), 0 < s →
      ∀ M : Matrix (Fin n) (Fin n) (ZMod 2), (∀ i, M i i = 1) → M.rank < s →
      c ^ (a + 1) * (max 0 ((n : ℝ) - (s + 1 : ℝ) * (a + 1 : ℝ) * 2 ^ s)) ^ (s + a) ≤
        (Nat.factorial (s + a) : ℝ) * 2 ^ (s.choose 2 + s * a) *
          ((cliques M 1 univ (s + a)).card : ℝ) := by
  obtain ⟨c,hc,hinit⟩ := exists_initial ((2^24)*(2^24))
  refine ⟨c,hc,?_⟩
  intro s a n _hs M hd hr
  have hr' : (toggle M).rank ≤ s := (toggle_rank _).trans hr
  have hz (i : Fin n) (_ : i ∈ (univ : Finset (Fin n))) : toggle M i i = 0 := by
    rw [toggle_apply,hd i,one_add_one]
  have hh := joint_bound hc hinit a s (toggle M) univ hr' hz
  unfold Bound at hh
  rw [toggle_cliques, card_univ, Fintype.card_fin] at hh
  rw [mul_comm (Nat.factorial (s+a) : ℝ), mul_assoc ((2:ℝ) ^ _)]
  refine le_trans ?_ hh
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hc.le (coeff_bounds hc.le s).1 _) (pow_nonneg (usable_nonneg _ _ _) _)

end TruthMines.BinaryRamsey
