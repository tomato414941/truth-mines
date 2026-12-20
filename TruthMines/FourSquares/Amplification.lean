module

public import TruthMines.FourSquares.Cone
public import Mathlib.NumberTheory.SumPrimeReciprocals

/-! Combining the local surplus at many primes. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.FourSquares

theorem cone_mul {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) :
    #(cone m) * #(cone n) ≤ #(cone (m * n)) := by
  let e := (ZMod.chineseRemainder h).symm
  let pack := fun w : Quad (ZMod m) × Quad (ZMod n) ↦
    (e (w.1.1, w.2.1), e (w.1.2.1, w.2.2.1),
      e (w.1.2.2.1, w.2.2.2.1), e (w.1.2.2.2, w.2.2.2.2))
  rw [← card_product]
  apply card_le_card_of_injOn pack
  · rintro ⟨x,y⟩ hw
    obtain ⟨hx,hy⟩ := mem_product.mp hw
    simp only [cone, Set.mem_toFinset, Set.mem_ofPred_eq] at hx hy
    change pack (x,y) ∈ cone (m*n)
    simp only [cone, Set.mem_toFinset, Set.mem_ofPred_eq]
    apply e.symm.injective
    simp [pack, squares, Prod.ext_iff] at hx hy ⊢
    exact ⟨hx,hy⟩
  · rintro ⟨x,y⟩ _ ⟨x',y'⟩ _ hw
    simp only [pack, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at hw
    simp only [Prod.ext_iff]
    tauto

open Nat (Primes)

def mass (s : Finset Primes) : ℝ := ∑ p ∈ s, 1 / (p.val : ℝ)

theorem cone_product (s : Finset Primes) (ho : ∀ p ∈ s, 2 < p.val)
    {q : ℕ} [NeZero q] (hq : q = ∏ p ∈ s, p.val) :
    (q : ℝ) ^ 3 * (1 + mass s / 2) ≤ (#(cone q) : ℝ) := by
  induction s using Finset.induction_on generalizing q with
  | empty =>
    simp only [prod_empty] at hq
    subst q
    have hne : (cone 1).Nonempty := ⟨0, by simp [cone, squares]⟩
    simpa [mass] using (show (1 : ℝ) ≤ #(cone 1) by exact_mod_cast hne.card_pos)
  | @insert p s hp ih =>
    let m := ∏ i ∈ s, i.val
    have hm : 0 < m := prod_pos fun i _ ↦ i.property.pos
    let _ : NeZero m := ⟨hm.ne'⟩
    let _ : NeZero p.val := ⟨p.property.ne_zero⟩
    have hc : p.val.Coprime m := by
      exact Nat.coprime_prod_right_iff.mpr fun i hi ↦
        (Nat.coprime_primes p.property i.property).mpr fun he ↦
          hp (Nat.Primes.coe_nat_injective he ▸ hi)
    have hi := ih (fun i hi ↦ ho i (mem_insert_of_mem hi)) (q := m) rfl
    have hl := cone_prime p.property (ho p (mem_insert_self _ _))
    rw [prod_insert hp] at hq
    subst q
    have hmass : mass (insert p s) = 1 / (p.val : ℝ) + mass s := sum_insert hp
    have hmn : 0 ≤ mass s := sum_nonneg fun i _ ↦ by positivity
    calc
      _ ≤ ((p.val : ℝ) ^ 3 * (1 + 1 / (2 * p.val : ℝ))) *
            ((m : ℝ) ^ 3 * (1 + mass s / 2)) := by
        change ((↑(p.val * m) : ℝ)) ^ 3 * _ ≤ _
        rw [hmass, Nat.cast_mul, mul_pow, mul_mul_mul_comm]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_mul_eq_div_div_swap]
        nlinarith [mul_nonneg hmn (show 0 ≤ (1 : ℝ) / p.val by positivity)]
      _ ≤ (#(cone p.val) : ℝ) * #(cone m) := mul_le_mul hl hi (by positivity) (by positivity)
      _ ≤ _ := by exact_mod_cast cone_mul hc

theorem large_modulus (B : ℕ) :
    ∃ (q : ℕ) (_ : NeZero q), B * q ^ 3 ≤ #(cone q) := by
  let two : Primes := ⟨2, Nat.prime_two⟩
  obtain ⟨s,hs⟩ : ∃ s : Finset Primes, 2 * B + 1 < mass s := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div
      (summable_of_sum_le (fun p ↦ by change (0 : ℝ) ≤ 1 / p.val; positivity) h)
  let t := s.erase two
  have ht : 2 * (B : ℝ) ≤ mass t := by
    by_cases h : two ∈ s
    · have he : mass t + 1 / (2 : ℝ) = mass s :=
        sum_erase_add s (fun p ↦ 1 / (p.val : ℝ)) h
      linarith
    · rw [show t = s from erase_eq_of_notMem h]
      linarith
  have ho : ∀ p ∈ t, 2 < p.val := by
    intro p hp
    exact lt_of_le_of_ne p.property.two_le fun he ↦
      (mem_erase.mp hp).1 (Subtype.ext he.symm)
  let q := ∏ p ∈ t, p.val
  have hq : 0 < q := prod_pos fun p _ ↦ p.property.pos
  let hn : NeZero q := ⟨hq.ne'⟩
  refine ⟨q, hn, ?_⟩
  have hb : (B : ℝ) * (q : ℝ) ^ 3 ≤ #(cone q) := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (by linarith : (B : ℝ) ≤ 1 + mass t / 2)
      (by positivity)).trans (cone_product t ho rfl)
  exact_mod_cast hb

end TruthMines.FourSquares
