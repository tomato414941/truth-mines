import TruthMines.PolynomialPowerFree.ChineseRemainder

/-!
# Counting the possible classes of a squarefree divisor

At every prime the root count is bounded by the maximum of the degree
and the size of one fixed nonzero coefficient. No discriminant factor
occurs in this estimate.
-/

open Finset Polynomial PolynomialPowerFree
noncomputable section
namespace SquarefreeBoxes

theorem rho_prime {F : ℤ[X]} {a p : ℕ} (hp : p.Prime) (ha : F.coeff a ≠ 0) :
    rho F p ≤ (max F.natDegree (F.coeff a).natAbs : ℕ) := by
  have : Fact p.Prime := ⟨hp⟩
  let f := F.map (Int.castRingHom (ZMod p))
  rw [rho_eq_card, Nat.cast_le]
  by_cases hn : f = 0
  · have hd : p ∣ (F.coeff a).natAbs := by
      have hh := congrArg (fun w : (ZMod p)[X] => w.coeff a) hn
      simp only [f, coeff_map, Int.coe_castRingHom, coeff_zero, ZMod.intCast_zmod_eq_zero_iff_dvd,
        Int.natCast_dvd] at hh
      exact hh
    exact (card_filter_le _ _).trans ((card_range p).le.trans
      ((Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hd).trans (le_max_right _ _)))
  refine le_trans (b := #f.roots.toFinset) ?_ ?_
  · apply card_le_card_of_injOn (fun i : ℕ => (i : ZMod p))
    · intro i hi
      change (i : ZMod p) ∈ f.roots.toFinset
      rw [Multiset.mem_toFinset, mem_roots hn]
      exact (certifies F p i).mp (mem_filter.mp hi).2
    · intro i hi j hj he
      have hi' := mem_range.mp (mem_filter.mp hi).1
      have hj' := mem_range.mp (mem_filter.mp hj).1
      change (i : ZMod p) = (j : ZMod p) at he
      rw [← ZMod.val_natCast_of_lt hi', ← ZMod.val_natCast_of_lt hj', he]
  exact (Multiset.toFinset_card_le _).trans (f.card_roots'.trans
    (natDegree_map_le.trans (le_max_left _ _)))

lemma rho_product {F : ℤ[X]} {a : ℕ} (ha : F.coeff a ≠ 0)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    rho F (∏ p ∈ s, p) ≤ ((max F.natDegree (F.coeff a).natAbs : ℕ) : ℝ) ^ #s := by
  induction s using Finset.induction_on with
  | empty => simp [rho_eq_card]
  | @insert p s hn ih =>
    have hp := hs p (mem_insert_self _ _)
    have ht (q) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ s, q) := by
      refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
      exact (Nat.coprime_primes hp (ht q hq)).mpr (by rintro rfl; contradiction)
    rw [prod_insert hn, rho_mul F hp.pos (prod_pos (fun q hq => (ht q hq).pos)) hc,
      card_insert_of_notMem hn, pow_succ']
    exact mul_le_mul (rho_prime hp ha) (ih ht) (rho_nonneg _ _) (by positivity)

theorem rho_bound {F : ℤ[X]} {a b : ℕ} (ha : F.coeff a ≠ 0) (hb : Squarefree b) :
    rho F b ≤ ((max F.natDegree (F.coeff a).natAbs : ℕ) : ℝ) ^ #b.primeFactors := by
  have h := rho_product ha b.primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1)
  rwa [Nat.prod_primeFactors_of_squarefree hb] at h

end SquarefreeBoxes
