module

public import TruthMines.ZetaMultiplicity.ToralBound
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The cost of losing multiplicity in a fixed field

Let t be the order of the torus and h that of the stabilizer.
The difference between the regular and translation counts is a multiple
of t. If it is positive but the fixed-field count is at most n, the
translation count has to pay for the gap t − hn. Retaining this gap
gives a density estimate even near the limiting threshold.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

private theorem loss {t h k n m a l : ℤ} (ha : 0 ≤ a) (hh : 0 ≤ h) (hn : 0 ≤ n)
    (hk : 1 ≤ k) (ht : h*n < t) (hd : t ∣ m - a) (hb : m ≤ h*l + k*a) (hl : l ≤ n) :
    (t-h*n)*m ≤ (k*t-h*n)*a := by
  have hp := mul_nonneg hh hn
  have ht' : 0 < t := hp.trans_lt ht
  rcases le_or_gt m a with hma | hma
  · exact (mul_le_mul_of_nonneg_left hma (sub_nonneg.mpr ht.le)).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub (le_mul_of_one_le_left ht'.le hk) le_rfl) ha)
  have he := Int.le_of_dvd (sub_pos.mpr hma) hd
  have hl' : m ≤ h*n + k*a := hb.trans (add_le_add_left (mul_le_mul_of_nonneg_left hl hh) _)
  linear_combination t * hl' + h*n * he

theorem pointwise_loss {t h k n : ℕ} {m a : ℤ} {l : ℂ → ℤ} {s : ℂ}
    (hk : 1 ≤ k) (ht : h * n < t) (ha : 0 ≤ a)
    (hd : (t : ℤ) ∣ m - a) (hb : m ≤ (h : ℤ)*l s + (k : ℤ)*a) :
    ((t - h*n : ℕ) : ℤ) * m - ((k*t - h*n : ℕ) : ℤ) * a ≤
      ((t - h*n : ℕ) : ℤ) * h * large (n+1) l s := by
  have ht' := ht.le.trans (le_mul_of_one_le_left (Nat.zero_le _) hk)
  rw [Int.natCast_sub ht.le, Int.natCast_sub ht', Int.natCast_mul, Int.natCast_mul]
  have hn := Int.natCast_nonneg n
  have hh := Int.natCast_nonneg (h)
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have ht'' : (h : ℤ) * n < t := by exact_mod_cast ht
  unfold large
  split
  · have h₁ := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht''.le)
    have h₂ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hk') (mul_nonneg hh hn)) ha
    linear_combination h₁ + h₂
  · rw [mul_zero, sub_nonpos]
    exact loss ha hh hn hk' ht'' hd hb (by omega)

variable {F : Type} [Field F] [Fintype F] {H : Subgroup PSL(2,F)} {k n : ℕ}

theorem ToralPieces.pointwise (h : ToralPieces H k) (hk : 1 ≤ k)
    (ht : Nat.card H * n < Nat.card (T F))
    {M : Type} [Field M] [NumberField M] (ρ : PSL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    (s : ℂ) :
    ((Nat.card (T F) - Nat.card H * n : ℕ) : ℤ) * multiplicity (subfield ρ ⊥) s -
      ((k * Nat.card (T F) - Nat.card H * n : ℕ) : ℤ) * multiplicity (subfield ρ (U F)) s ≤
      ((Nat.card (T F) - Nat.card H * n : ℕ) : ℤ) * Nat.card H *
        large (n+1) (multiplicity (subfield ρ H)) s := by
  obtain ⟨hd, hb⟩ := h.orders ρ hρ s
  exact pointwise_loss hk ht (multiplicity_nonneg _ _) hd hb

theorem ToralPieces.repeated [TopologicalSpace PSL(2,F)] [DiscreteTopology PSL(2,F)]
    (h : ToralPieces H k) (hk : 1 ≤ k) (ht : Nat.card H * n < Nat.card (T F))
    (hq : k * Nat.card (T F) - Nat.card H * n <
      (Nat.card (T F) - Nat.card H * n) * Fintype.card F) :
    ∃ i : Irr ℂ PSL(2,F), n + 1 ≤ (cosetRep H).mult i := by
  by_contra! hne
  have hb : ((cosetRep (⊥ : Subgroup PSL(2,F))).copies
      (Nat.card (T F) - Nat.card H * n)).mult ≤
      ((cosetRep (U F)).copies (k * Nat.card (T F) - Nat.card H * n)).mult := by
    intro i
    rw [mult_copies, mult_copies]
    obtain ⟨hd, he⟩ := h.constituent i
    have hl := loss (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg n)
      (by exact_mod_cast hk) (by exact_mod_cast ht) hd he
      (by exact_mod_cast Nat.le_of_lt_succ (hne i))
    have ht' := ht.le.trans (le_mul_of_one_le_left (Nat.zero_le _) hk)
    rw [← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_sub ht.le, ← Int.natCast_sub ht'] at hl
    exact_mod_cast hl
  have hh := dim_le_of_mult_le _ _ hb
  simp only [dim_copies, cosetRep, dim_perm, Subgroup.index_bot] at hh
  rw [← (U F).card_mul_index, card_translations_image, ← mul_assoc] at hh
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right hq
    (Nat.pos_of_ne_zero (U F).index_ne_zero_of_finite))) hh

end TruthMines.ZetaMultiplicity.Odd
