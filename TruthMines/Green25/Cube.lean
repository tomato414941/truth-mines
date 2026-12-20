module

public import TruthMines.Green25.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common exceptional set for midpoints in the digit box

The palette records one parity per whole digit and one error-correcting
label per bit level. The exceptional set is shared across the palette.
-/

@[expose] public section

open Finset Real

namespace TruthMines.Green25
noncomputable section

variable {L d h : ℕ}

def tol (L : ℕ) : ℝ := (1 / (L:ℝ)) ^ 2

def dev (d : ℕ) {α : Type} [Fintype α] (η : ℝ) (f : α → ℝ) : Finset (Fin d → α) := by
  classical
  exact univ.filter fun x => d * η ≤ |∑ i, centered f (x i)|

private theorem dev_card {α : Type} [Fintype α] [Nonempty α]
    {η : ℝ} (hη : 0 < η) (h1 : η ≤ 1) {f : α → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    ((dev d η f).card : ℝ) ≤ 2 * ((Fintype.card α : ℝ)^d * exp (-(d:ℝ) * η^2 / 4)) := by
  classical
  obtain ⟨hb, hz⟩ := center_bounds hf
  let S := univ.filter fun x : Fin d → α => d * η ≤ ∑ i, centered f (x i)
  let T := univ.filter fun x : Fin d → α => d * η ≤ ∑ i, -centered f (x i)
  have he : dev d η f ⊆ S ∪ T := by
    intro x hx
    simp only [dev, mem_filter, mem_univ, true_and] at hx
    simp only [S, T, mem_union, mem_filter, mem_univ, true_and, sum_neg_distrib]
    rcases le_total 0 (∑ i, centered f (x i)) with hl | hl
    · exact Or.inl (by rwa [abs_of_nonneg hl] at hx)
    · exact Or.inr (by rwa [abs_of_nonpos hl] at hx)
  have hs := tail_bound d hb hz hη h1 S (fun _ hx => (mem_filter.mp hx).2)
  have ht := tail_bound d (f := fun a => -centered f a) (by simpa using hb)
    (by rw [sum_neg_distrib, hz, neg_zero]) hη h1 T (fun _ hx => (mem_filter.mp hx).2)
  have hh : ((dev d η f).card : ℝ) ≤ S.card + (T.card : ℝ) := by
    exact_mod_cast (card_le_card he).trans (card_union_le _ _)
  linarith

def exceptional (L d : ℕ) : Finset (Box L d) := by
  classical
  exact univ.biUnion fun j : Fin L =>
    dev d (tol L) (radius (2^j.val)) ∪ dev d (tol L) (guard L (2^j.val))

theorem exceptional_card (hL : 0 < L) :
    ((exceptional L d).card : ℝ) ≤
      4 * L * ((↑(2^L : ℕ) : ℝ)^d * exp (-(d:ℝ) * (tol L)^2 / 4)) := by
  classical
  have hp : 0 < tol L := by unfold tol; positivity
  have h1 : tol L ≤ 1 := pow_le_one₀ (by positivity)
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hL : (1:ℝ) ≤ L)
      |>.trans (by norm_num))
  let D := fun j : Fin L => dev d (tol L) (radius (B := 2^L) (2^j.val)) ∪
    dev d (tol L) (guard L (B := 2^L) (2^j.val))
  let b := (↑(2^L : ℕ) : ℝ)^d * exp (-(d:ℝ) * (tol L)^2 / 4)
  have hj (j : Fin L) : ((D j).card : ℝ) ≤ 4 * b := by
    apply le_trans (Nat.cast_le.mpr (card_union_le _ _))
    rw [Nat.cast_add]
    have hr := dev_card (d := d) hp h1 (radius_bounds (B := 2^L) (m := 2^j.val) (by positivity))
    have hg := dev_card (d := d) hp h1 (guard_bounds (B := 2^L) L (2^j.val))
    rw [Fintype.card_fin] at hr hg
    unfold b
    linarith
  have he : (exceptional L d).card ≤ ∑ j, (D j).card := card_biUnion_le
  apply le_trans (Nat.cast_le.mpr he)
  rw [Nat.cast_sum]
  apply le_trans (sum_le_sum (fun j _ => hj j))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold b
  exact le_of_eq (by ring)

private theorem ordinary {x : Box L d} (hx : x ∉ exceptional L d) (j : Fin L) :
    |(∑ i, radius (2^j.val) (x i)) - d * mean (radius (B := 2^L) (2^j.val))| < d * tol L ∧
    (∑ i, guard L (2^j.val) (x i)) ≤ 3 * d / (L:ℝ) := by
  classical
  have hL : 0 < L := Nat.zero_lt_of_lt j.isLt
  have hv := show ¬ _ from fun h => hx (mem_biUnion.mpr ⟨j, mem_univ _, h⟩)
  simp only [mem_union, dev, mem_filter, mem_univ, true_and, not_or, not_le, centered,
    sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hv
  refine ⟨hv.1, ?_⟩
  have hd : 2 * 2^j.val ∣ (2:ℕ)^L := by
    rw [← pow_succ']
    exact pow_dvd_pow _ j.isLt
  have hg := mean_guard (B := 2^L) (by positivity) hL hd
  have htol : tol L ≤ 1 / (L:ℝ) := by
    unfold tol
    rw [sq]
    refine mul_le_of_le_one_right (by positivity) ?_
    exact (div_le_iff₀ (by positivity)).mpr (by rw [one_mul]; exact_mod_cast hL)
  simp only [div_eq_mul_inv] at htol hg ⊢
  linarith [(abs_lt.mp hv.2).2, mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) d),
    mul_le_mul_of_nonneg_left htol (Nat.cast_nonneg (α := ℝ) d)]

private theorem exceptional_midpoint (hh : 8*d ≤ h*L) {x y z : Box L d}
    (hx : x ∉ exceptional L d) (hy : y ∉ exceptional L d)
    (hz : ∀ i, (x i).val + (y i).val = (z i).val + (z i).val)
    (j : Fin L) (hq : ∀ i, (x i).val / (2 * 2^j.val) = (y i).val / (2 * 2^j.val))
    (hs : h < (diff (bits j.val x) (bits j.val y)).card) : z ∈ exceptional L d := by
  by_contra hn
  have hL : 0 < L := Nat.zero_lt_of_lt j.isLt
  have hsum := sum_le_sum (s := univ) (fun i _ =>
    gain (by positivity) hL (x i) (y i) (z i) (hz i) (hq i))
  have hcount :
      (∑ i, if side (2^j.val) (x i).val ≠ side (2^j.val) (y i).val then 2 / (L:ℝ) else 0) =
      (diff (bits j.val x) (bits j.val y)).card * (2 / (L:ℝ)) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  simp only [sum_add_distrib, ← mul_sum, hcount] at hsum
  obtain ⟨rx, gx⟩ := ordinary hx j
  obtain ⟨ry, gy⟩ := ordinary hy j
  have rz := (ordinary hn j).1
  have he : 8 * (d:ℝ) < (diff (bits j.val x) (bits j.val y)).card * (L:ℝ) := by
    exact_mod_cast hh.trans_lt (Nat.mul_lt_mul_of_pos_right hs hL)
  have hc : 16 * d * tol L <
      (diff (bits j.val x) (bits j.val y)).card * (2 / (L:ℝ)) := by
    unfold tol
    field_simp
    linarith
  have hg := mul_le_mul_of_nonneg_left (add_le_add gx gy)
    (by positivity : 0 ≤ 2 / (L:ℝ))
  have hp : (2 / (L:ℝ)) * (3 * d / L + 3 * d / L) = 12 * d * tol L := by
    unfold tol
    ring
  rw [hp] at hg
  linarith only [hsum, (abs_lt.mp rx).2, (abs_lt.mp ry).2, (abs_lt.mp rz).1, hc, hg]

abbrev Palette (L d h : ℕ) := Word d × (Fin L → Fin ((d + 1)^h + 1))

theorem palette_size :
    Fintype.card (Palette L d h) = 2^d * ((d + 1)^h + 1)^L := by
  simp [Palette, Word]

private def halfDigit {B : ℕ} (x y : Fin B) : Fin B :=
  ⟨(x.val + y.val) / 2, by omega⟩

/-- All the same-color sums outside the exceptional set are doubles
of encoded exceptional points. -/
theorem box_coloring (hh : 8*d ≤ h*L) :
    ∃ c : Box L d → Palette L d h,
    ∀ x y, x ∉ exceptional L d → y ∉ exceptional L d → x ≠ y → c x = c y →
      ∃ z ∈ exceptional L d, (finFunctionFinEquiv x).val + (finFunctionFinEquiv y).val =
        2 * (finFunctionFinEquiv z).val := by
  obtain ⟨label, hl⟩ := hamming_labels d h
  let c := fun x : Box L d =>
    (bits 0 x, fun j : Fin L => label (bits j.val x))
  refine ⟨c, ?_⟩
  intro x y hx hy hne he
  let z := fun i => halfDigit (x i) (y i)
  have hz (i) : (x i).val + (y i).val = (z i).val + (z i).val := by
    have hp := congrFun (congrArg Prod.fst he) i
    simp only [c, bits, side, pow_zero, mul_one, decide_eq_decide] at hp
    dsimp [z, halfDigit]
    omega
  obtain ⟨j, hj, hq⟩ := first_split hne
  have hs := hl _ _ (congrFun (congrArg Prod.snd he) j) hj
  refine ⟨z, exceptional_midpoint hh hx hy hz j hq hs, ?_⟩
  rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply, finFunctionFinEquiv_apply,
    ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← add_mul, hz, ← two_mul, mul_assoc]

end
end TruthMines.Green25
