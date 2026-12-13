module

public import TruthMines.ZetaMultiplicity.ToralLoss
public import TruthMines.ZetaMultiplicity.Density
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# High multiplicities in fixed fields of split subgroups

For a stabilizer of order h formed from k toral pieces, the proportion
of zeros of order at most n is asymptotically at most
(kt − hn) / (q(t − hn)), where t is the full split torus order.
-/

@[expose] public noncomputable section

open Filter Real Topology
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

private theorem sum_bound {L A M : Type} [Field L] [Field A] [Field M]
    [NumberField L] [NumberField A] [NumberField M] {d b h n : ℕ}
    (he : ∀ s, (d : ℤ) * multiplicity M s - b * multiplicity A s ≤
      d * (h : ℤ) * large n (multiplicity L) s) (x : ℝ) :
    (d : ℝ) * heightCount (multiplicity M) x - b * heightCount (multiplicity A) x ≤
      d * (h : ℝ) * heightCount (large n (multiplicity L)) x := by
  let S := zerosUpTo M x ∪ zerosUpTo A x ∪ zerosUpTo L x
  have hm : ∀ z, |z.im| ≤ x → multiplicity M z ≠ 0 → z ∈ S := fun z hz hn =>
    Finset.mem_union_left _ (Finset.mem_union_left _ ((mem_zerosUpTo M x z).mpr ⟨hz, hn⟩))
  have ha : ∀ z, |z.im| ≤ x → multiplicity A z ≠ 0 → z ∈ S := fun z hz hn =>
    Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_zerosUpTo A x z).mpr ⟨hz, hn⟩))
  have hl : ∀ z, |z.im| ≤ x → large n (multiplicity L) z ≠ 0 → z ∈ S := fun z hz hn =>
    Finset.mem_union_right _ ((mem_zerosUpTo L x z).mpr ⟨hz, by
      intro heq
      simp [large, heq] at hn⟩)
  rw [height_sum _ _ hm, height_sum _ _ ha, height_sum _ _ hl,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro z _
  by_cases hz : |z.im| ≤ x
  · simp only [ite_eq_left hz]
    exact_mod_cast he z
  · simp [hz]

private lemma leading {q a d b h l m : ℝ} (hq : 0 < q) (hd : 0 < d) (hm : 0 < m)
    (ha : q * a = m) (hl : h * l = m) :
    (d * (m / π) - b * (a / π)) / (d * h * (l / π)) = 1 - b / (d*q) := by
  have ha' : a = m / q := (eq_div_iff hq.ne').mpr (by rwa [mul_comm])
  rw [ha', ← mul_div_assoc (d*h), mul_assoc d h l, hl]
  field_simp

variable {F M : Type} [Field F] [Fintype F] [Field M] [NumberField M]
  {H : Subgroup PSL(2,F)} {k n : ℕ}

/-- A density bound valid up to the largest n with hn strictly below t. -/
theorem ToralPieces.density (h : ToralPieces H k) (hk : 1 ≤ k)
    (ht : Nat.card H * n < Nat.card (T F))
    (ρ : PSL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ) :
    1 - ((k * Nat.card (T F) - Nat.card H * n : ℕ) : ℝ) /
      (((Nat.card (T F) - Nat.card H * n : ℕ) : ℝ) * Fintype.card F) ≤
      liminf (proportion (subfield ρ H) (n+1)) atTop := by
  let d := Nat.card (T F) - Nat.card H * n
  let b := k * Nat.card (T F) - Nat.card H * n
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.sub_pos_of_lt ht
  have ha := subfield_degree ρ hρ (U F)
  have hl := subfield_degree ρ hρ H
  have hm := subfield_degree ρ hρ ⊥
  rw [Subgroup.card_bot, one_mul] at hm
  rw [card_translations_image, ← hm] at ha
  rw [← hm] at hl
  have hp : (0 : ℝ) < Module.finrank ℚ (subfield ρ H) := by exact_mod_cast Module.finrank_pos
  have hm' : (0 : ℝ) < Module.finrank ℚ (subfield ρ ⊥) := by exact_mod_cast Module.finrank_pos
  have hh : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hc := (((riemannVonMangoldt (subfield ρ ⊥)).const_mul (d : ℝ)).sub
    ((riemannVonMangoldt (subfield ρ (U F))).const_mul (b : ℝ))).div
    ((riemannVonMangoldt (subfield ρ H)).const_mul ((d : ℝ) * Nat.card H)) (by positivity)
  rw [leading hq hd hm' (by exact_mod_cast ha) (by exact_mod_cast hl)] at hc
  apply lower_density _ _ hc
  filter_upwards [eventually_gt_atTop 1,
    (total_limit (subfield ρ H)).eventually (eventually_gt_atTop 0)] with x hx hs
  rw [Pi.div_apply, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← sub_div,
    div_div_div_cancel_right₀ (scale_pos hx).ne', proportion]
  rw [div_le_div_iff₀ (by positivity) hs]
  have hu := mul_le_mul_of_nonneg_right (sum_bound (h.pointwise hk ht ρ hρ) x) hs.le
  change ((d : ℝ) * _ - (b : ℝ) * _) * _ ≤ (d : ℝ) * Nat.card H * _ * _ at hu
  convert hu using 1
  ring

end TruthMines.ZetaMultiplicity.Odd
