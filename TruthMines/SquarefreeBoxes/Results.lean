import TruthMines.SquarefreeBoxes.Sieve

/-!
# Squarefree values in equal boxes, with a square-root saving

The squarefreeness hypothesis is over the rationals. The number of
variables is positive and arbitrary. The local count includes every
root modulo p², including singular ones. No hypothesis of good reduction
or absence of a local obstruction is imposed.
-/

open Filter MvPolynomial
open scoped Classical Topology
noncomputable section
namespace SquarefreeBoxes

variable {α : Type} [Fintype α] [Nonempty α] {F : MvPolynomial α ℤ}

/-- The error in the count is bounded by the sum of absolute discrepancies.
The latter compares the count at each squarefree modulus, excluding zeros,
with the prediction from complete residue classes. -/
theorem results (hF : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F))
    {ε : ℝ} (he : 0 < ε) :
    Summable (fun p : Nat.Primes => frequency F p.val) ∧
    HasProd (fun p : Nat.Primes => 1 - frequency F p.val) (density F) ∧
    (0 < density F ↔ ∀ p : Nat.Primes, ∃ x : α → ℕ, ¬(p.val : ℤ)^2 ∣ output F x) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → Summable (deviation F N) ∧
      |(count F N : ℝ) - (N : ℝ)^Fintype.card α * density F| ≤ ∑' m, deviation F N m ∧
      ∑' m, deviation F N m ≤ C * (N : ℝ)^((Fintype.card α : ℝ) - 1/2 + ε) := by
  have hp := prime_frequency hF
  have hl := product_limit hp
  obtain ⟨C,hC,h⟩ := distribution hF he
  refine ⟨hp,hl,density_pos_iff hp,C,hC,?_⟩
  intro N hN
  obtain ⟨hs,hd⟩ := h N hN
  refine ⟨hs,?_,hd⟩
  exact le_of_tendsto ((sifted_limit F N).sub (hl.const_mul ((N : ℝ)^Fintype.card α))).abs
    (Eventually.of_forall (fun s => finite_sieve F N s hs))

end SquarefreeBoxes
