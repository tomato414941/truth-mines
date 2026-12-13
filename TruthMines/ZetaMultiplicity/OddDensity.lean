module

public import TruthMines.ZetaMultiplicity.FourDivides
public import TruthMines.ZetaMultiplicity.Density
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Multiple zeros of the zeta function of a dihedral fixed field

Let a projective special linear group PSL₂(q) act faithfully on a number
field, where q is seven modulo eight. In the fixed field of the split
torus normalizer the weighted lower density of multiple nontrivial
zeros is at least (q−1)/(2q).
-/

@[expose] public noncomputable section

open Filter Real Topology
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

private theorem sum_bound {L A B : Type} [Field L] [Field A] [Field B]
    [NumberField L] [NumberField A] [NumberField B]
    (he : ∀ s, 2 * multiplicity L s - multiplicity A s - multiplicity B s ≤
      2 * large 2 (multiplicity L) s) (x : ℝ) :
    2 * heightCount (multiplicity L) x - heightCount (multiplicity A) x -
      heightCount (multiplicity B) x ≤ 2 * heightCount (large 2 (multiplicity L)) x := by
  let S := zerosUpTo A x ∪ zerosUpTo B x ∪ zerosUpTo L x
  have ha : ∀ z, |z.im| ≤ x → multiplicity A z ≠ 0 → z ∈ S := fun z hz hn =>
    Finset.mem_union_left _ (Finset.mem_union_left _ ((mem_zerosUpTo A x z).mpr ⟨hz, hn⟩))
  have hb : ∀ z, |z.im| ≤ x → multiplicity B z ≠ 0 → z ∈ S := fun z hz hn =>
    Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_zerosUpTo B x z).mpr ⟨hz, hn⟩))
  have hl : ∀ z, |z.im| ≤ x → multiplicity L z ≠ 0 → z ∈ S := fun z hz hn =>
    Finset.mem_union_right _ ((mem_zerosUpTo L x z).mpr ⟨hz, hn⟩)
  have hh : ∀ z, |z.im| ≤ x → large 2 (multiplicity L) z ≠ 0 → z ∈ S := fun z hz hn =>
    hl z hz (by intro h; simp [large, h] at hn)
  rw [height_sum _ _ hl, height_sum _ _ ha, height_sum _ _ hb, height_sum _ _ hh,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro z _
  by_cases hz : |z.im| ≤ x
  · simp only [ite_eq_left hz]
    exact_mod_cast he z
  · simp [hz]

private lemma leading {q a b d m : ℝ} (hq : 1 < q) (hm : 0 < m)
    (ha : q * a = m) (hb : (q - 1) * q * b = 2 * m) (hd : (q - 1) * d = m) :
    (2 * (d / π) - a / π - b / π) / (2 * (d / π)) = (q - 1) / (2 * q) := by
  have hp : 0 < q := by linarith
  have ht : 0 < q - 1 := by linarith
  have ha' : a = m / q := (eq_div_iff (by positivity)).mpr (by rwa [mul_comm])
  have hb' : b = 2 * m / ((q-1)*q) := (eq_div_iff (by positivity)).mpr (by rwa [mul_comm])
  have hd' : d = m / (q-1) := (eq_div_iff (by positivity)).mpr (by rwa [mul_comm])
  rw [ha', hb', hd']
  field_simp
  ring

variable {F M : Type} [Field F] [Fintype F] [Field M] [NumberField M]
  (ρ : PSL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ) (hq : Fintype.card F % 8 = 7)

include hρ hq

theorem density :
    ((Fintype.card F : ℝ) - 1) / (2 * Fintype.card F) ≤
      liminf (proportion (subfield ρ (D F)) 2) atTop := by
  have h : Fintype.card F % 4 = 3 := by omega
  have ha := subfield_degree ρ hρ (U F)
  have hb := congrArg (2 * ·) (subfield_degree ρ hρ (B F))
  have hd := subfield_degree ρ hρ (D F)
  rw [card_U h] at ha
  rw [← mul_assoc, card_B h] at hb
  rw [card_D h] at hd
  have heq : (Fintype.card F : ℝ) - 1 = Fintype.card Fˣ := by
    rw [Split.card_field]; push_cast; ring
  have hp : (0 : ℝ) < Module.finrank ℚ (subfield ρ (D F)) := by exact_mod_cast Module.finrank_pos
  have hm : (0 : ℝ) < Module.finrank ℚ M := by exact_mod_cast Module.finrank_pos
  have hq' : 1 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have ht := (riemannVonMangoldt (subfield ρ (D F))).const_mul 2
  have hc := ((ht.sub (riemannVonMangoldt (subfield ρ (U F)))).sub
    (riemannVonMangoldt (subfield ρ (B F)))).div ht (by positivity)
  rw [leading hq' hm (by exact_mod_cast ha) (by rw [heq]; exact_mod_cast hb)
    (by rw [heq]; exact_mod_cast hd)] at hc
  apply lower_density _ _ hc
  filter_upwards [eventually_gt_atTop 1,
    (total_limit (subfield ρ (D F))).eventually (eventually_gt_atTop 0)] with x hx hs
  rw [Pi.div_apply, ← mul_div_assoc, ← sub_div, ← sub_div,
    div_div_div_cancel_right₀ (scale_pos hx).ne', proportion]
  rw [div_le_div_iff₀ (by positivity) hs]
  have hl := mul_le_mul_of_nonneg_right (sum_bound (pointwise ρ hρ hq) x) hs.le
  convert hl using 1
  ring

theorem unbounded (X : ℝ) :
    ∃ z : ℂ, X < |z.im| ∧ 0 < z.re ∧ z.re < 1 ∧ 2 ≤ zetaOrder (subfield ρ (D F)) z := by
  have h : 1 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hp : 0 < ((Fintype.card F : ℝ) - 1) / (2 * Fintype.card F) :=
    div_pos (sub_pos.mpr h) (by positivity)
  simpa only [Nat.cast_ofNat] using high_unbounded (subfield ρ (D F)) 2 (by decide)
    (total_limit _) (hp.trans_le (density ρ hρ hq)) X

end TruthMines.ZetaMultiplicity.Odd
