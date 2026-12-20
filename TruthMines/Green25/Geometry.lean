module

public import TruthMines.Green25.Concentration
public import TruthMines.Green25.Code
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dyadic cuts in a digit

Use the centers of the unit cells. In a block of length 2m the absolute
distance to its middle, divided by m, is affine on each half. The midpoint
gain across the two halves is the smaller of the two distances.
-/

@[expose] public section

open Finset

namespace TruthMines.Green25

noncomputable section

def side (m x : ℕ) : Bool := decide (x % (2*m) < m)

def offset (m x : ℕ) : ℝ :=
  (2 * (↑(x % (2*m)) : ℝ) + 1 - 2 * m) / (2 * m)

def radius (m : ℕ) {B : ℕ} (x : Fin B) : ℝ := |offset m x.val|

def guard (L m : ℕ) {B : ℕ} (x : Fin B) : ℝ :=
  if radius m x < 1 / L then 1 else 0

variable {B m L : ℕ}

theorem radius_bounds (hm : 0 < m) (x : Fin B) : radius m x ∈ Set.Icc (0 : ℝ) 1 := by
  have hx : (↑(x.val % (2*m)) : ℝ) + 1 ≤ 2 * m := by
    exact_mod_cast Nat.mod_lt x.val (by omega : 0 < 2*m)
  refine ⟨abs_nonneg _, abs_le.mpr ?_⟩
  unfold offset
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (x.val % (2*m))]

theorem guard_bounds (L m : ℕ) (x : Fin B) : guard L m x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold guard
  split <;> simp

private def steps (m x : ℕ) : ℕ :=
  if x % (2*m) < m then m - 1 - x % (2*m) else x % (2*m) - m

private theorem guard_step (hm : 0 < m) (hL : 0 < L) {x : Fin B}
    (hx : radius m x < 1 / L) : steps m x.val < 2*m / L := by
  unfold radius offset at hx
  rw [abs_div, abs_of_pos (by positivity : 0 < (2:ℝ) * m),
      div_lt_div_iff₀ (by positivity) (by positivity)] at hx
  have h : ((↑(steps m x.val) : ℝ) + 1) * L ≤ 2 * m := by
    have hu : (↑(steps m x.val) : ℝ) + 1 ≤
        |2 * (↑(x.val % (2*m)) : ℝ) + 1 - 2 * m| := by
      unfold steps
      split
      · apply le_trans _ (neg_le_abs _)
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
        have : (↑(x.val % (2*m)) : ℝ) + 1 ≤ m := by exact_mod_cast (by omega :
          x.val % (2*m) + 1 ≤ m)
        linarith
      · apply le_trans _ (le_abs_self _)
        rw [Nat.cast_sub (by omega)]
        have : (m : ℝ) ≤ ↑(x.val % (2*m)) := by exact_mod_cast (by omega :
          m ≤ x.val % (2*m))
        linarith
    exact (mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ) ≤ L)).trans
      (by linarith)
  apply (Nat.le_div_iff_mul_le hL).mpr
  exact_mod_cast h

/-- At most a 2/L fraction of the digit values lie in the guard region.
The estimate also holds for the finest levels with very few pixels. -/
theorem mean_guard [NeZero B] (hm : 0 < m) (hL : 0 < L) (hd : 2*m ∣ B) :
    mean (guard L m (B := B)) ≤ 2 / L := by
  let S := univ.filter (fun x : Fin B => radius m x < 1 / L)
  let T := (range (B/(2*m))) ×ˢ ((univ : Finset Bool) ×ˢ range (2*m/L))
  have hs : S.card ≤ T.card := by
    apply card_le_card_of_injOn (fun x : Fin B =>
      (x.val / (2*m), side m x.val, steps m x.val))
    · intro x hx
      simp only [T, mem_coe, mem_product, mem_univ, mem_range, true_and]
      refine ⟨(Nat.div_lt_iff_lt_mul (by omega)).2 ?_, guard_step hm hL (mem_filter.mp hx).2⟩
      rw [Nat.div_mul_cancel hd]
      exact x.isLt
    · intro x _ y _ he
      simp only [Prod.mk.injEq, side, decide_eq_decide, steps] at he
      have hh := Nat.mod_add_div x.val (2*m)
      rw [he.1] at hh
      have hy := Nat.mod_add_div y.val (2*m)
      apply Fin.ext
      split_ifs at he <;> omega
  simp only [T, card_product, card_range, card_univ, Fintype.card_bool] at hs
  have hsc : S.card * L ≤ 2 * B := by
    calc
      _ ≤ B/(2*m) * (2 * (2*m/L)) * L := Nat.mul_le_mul_right _ hs
      _ = 2 * (B/(2*m) * (2*m/L * L)) := by ring
      _ ≤ 2 * (B/(2*m) * (2*m)) := by
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
      _ = 2 * B := by rw [Nat.div_mul_cancel hd]
  have hB := NeZero.pos B
  rw [mean, Fintype.card_fin, div_le_div_iff₀ (by positivity) (by positivity)]
  have he : (∑ x : Fin B, guard L m x) = (S.card : ℝ) := by
    simp [S, guard]
  rw [he]
  exact_mod_cast hsc

private theorem offset_mid (x y z : ℕ) (hz : x + y = z + z)
    (hq : x / (2*m) = y / (2*m)) :
    2 * offset m z = offset m x + offset m y := by
  have he : z / (2*m) = y / (2*m) := by
    rcases le_total x y with h | h
    · exact le_antisymm (Nat.div_le_div_right (by omega))
        (hq ▸ Nat.div_le_div_right (show x ≤ z by omega) : y / (2*m) ≤ z / (2*m))
    · exact le_antisymm ((Nat.div_le_div_right (show z ≤ x by omega)).trans_eq hq)
        (Nat.div_le_div_right (by omega))
  have hx := Nat.mod_add_div x (2*m)
  have hy := Nat.mod_add_div y (2*m)
  have ht := Nat.mod_add_div z (2*m)
  rw [hq] at hx
  rw [he] at ht
  have hr : 2 * (↑(z % (2*m)) : ℝ) = ↑(x % (2*m)) + ↑(y % (2*m)) := by
    exact_mod_cast (by omega : 2 * (z % (2*m)) = x % (2*m) + y % (2*m))
  unfold offset
  rw [← mul_div_assoc, ← add_div]
  congr 1
  linarith

private theorem offset_neg (hm : 0 < m) (x : ℕ) :
    side m x = true ↔ offset m x < 0 := by
  simp only [side, decide_eq_true_eq, offset]
  rw [div_lt_iff₀ (by positivity), zero_mul]
  constructor
  · intro hx
    have hh : (↑(x % (2*m)) : ℝ) + 1 ≤ m := by exact_mod_cast hx
    linarith
  · intro hx
    by_contra! h
    have hh : (m : ℝ) ≤ ↑(x % (2*m)) := by exact_mod_cast h
    linarith

/-- Charge the guard penalty separately at the two endpoints. -/
theorem gain (hm : 0 < m) (hL : 0 < L) (x y z : Fin B)
    (hz : x.val + y.val = z.val + z.val)
    (hq : x.val / (2*m) = y.val / (2*m)) :
    2 * radius m z + (if side m x.val ≠ side m y.val then 2 / (L:ℝ) else 0) ≤
      radius m x + radius m y + 2 / L * (guard L m x + guard L m y) := by
  have hmid : 2 * radius m z = |offset m x.val + offset m y.val| := by
    rw [← offset_mid _ _ _ hz hq, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    rfl
  have hg := mul_nonneg (by positivity : 0 ≤ 2 / (L : ℝ))
    (add_nonneg (guard_bounds L m x).1 (guard_bounds L m y).1)
  have hb : 2 * radius m z ≤ radius m x + radius m y := hmid.le.trans (abs_add_le _ _)
  split
  next h =>
    by_cases hx : radius m x < 1 / (L:ℝ)
    · have he : guard L m x = 1 := ite_eq_left hx
      rw [he]
      exact add_le_add hb (le_mul_of_one_le_right (by positivity) (by linarith [(guard_bounds L m y).1]))
    by_cases hy : radius m y < 1 / (L:ℝ)
    · have he : guard L m y = 1 := ite_eq_left hy
      rw [he]
      exact add_le_add hb (le_mul_of_one_le_right (by positivity) (by linarith [(guard_bounds L m x).1]))
    apply le_trans _ (le_add_of_nonneg_right hg)
    rw [hmid]
    have hn : ¬ (offset m x.val < 0 ↔ offset m y.val < 0) := by
      rw [← offset_neg hm, ← offset_neg hm]
      exact fun he => h (Bool.eq_iff_iff.mpr he)
    unfold radius at hx hy ⊢
    have hc : 2 / (L : ℝ) = 2 * (1 / (L : ℝ)) := by ring
    rcases lt_or_ge (offset m x.val) 0 with h₁ | h₁
    · have h₂ : 0 ≤ offset m y.val := le_of_not_gt fun h₂ => hn (iff_of_true h₁ h₂)
      rw [abs_of_neg h₁] at hx ⊢
      rw [abs_of_nonneg h₂] at hy ⊢
      rw [← le_sub_iff_add_le, abs_le]
      constructor <;> linarith
    · have h₂ : offset m y.val < 0 := by
        by_contra h₂
        exact hn (iff_of_false h₁.not_gt h₂)
      rw [abs_of_neg h₂] at hy ⊢
      rw [abs_of_nonneg h₁] at hx ⊢
      rw [← le_sub_iff_add_le, abs_le]
      constructor <;> linarith
  next => rw [add_zero]; exact hb.trans (le_add_of_nonneg_right hg)

abbrev Box (L d : ℕ) := Fin d → Fin (2^L)

def bits {d : ℕ} (j : ℕ) (x : Box L d) : Word d := fun i => side (2^j) (x i).val

private theorem side_detects {x y : ℕ} (hm : 0 < m)
    (hq : x / (2*m) = y / (2*m)) (hs : side m x = side m y) :
    x / m = y / m := by
  have he (v : ℕ) : side m v = true ↔ v / m % 2 = 0 := by
    rw [← Nat.mod_mul_right_div_self, Nat.div_eq_zero_iff, mul_comm m 2]
    simp [side, hm.ne']
  rw [mul_comm 2 m, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hq
  have h : x / m % 2 = 0 ↔ y / m % 2 = 0 := by rw [← he, ← he, hs]
  omega

/-- Above the highest differing bit, all the dyadic blocks coincide. -/
theorem first_split {d : ℕ} {x y : Box L d} (hne : x ≠ y) :
    ∃ j : Fin L, bits j.val x ≠ bits j.val y ∧
      ∀ i, (x i).val / (2 * 2^j.val) = (y i).val / (2 * 2^j.val) := by
  let S := (range L).filter fun j => ∃ i, (x i).val / 2^j ≠ (y i).val / 2^j
  have hlt (j : ℕ) (hj : ∃ i, (x i).val / 2^j ≠ (y i).val / 2^j) : j < L := by
    by_contra! hjl
    obtain ⟨i, hi⟩ := hj
    have hp : (2:ℕ)^L ≤ 2^j := Nat.pow_le_pow_right (by decide) hjl
    exact hi (by rw [Nat.div_eq_of_lt ((x i).isLt.trans_le hp),
      Nat.div_eq_of_lt ((y i).isLt.trans_le hp)])
  have hs : S.Nonempty := by
    have he : ∃ i, (x i).val / 2^0 ≠ (y i).val / 2^0 := by
      by_contra! h
      exact hne (funext fun i => Fin.ext (by simpa using h i))
    exact ⟨0, mem_filter.mpr ⟨mem_range.mpr (hlt _ he), he⟩⟩
  let j := S.max' hs
  obtain ⟨hj, i, hi⟩ := mem_filter.mp (S.max'_mem hs)
  have hq (u) : (x u).val / (2 * 2^j) = (y u).val / (2 * 2^j) := by
    rw [← pow_succ']
    by_contra h
    have h' : ∃ i, (x i).val / 2^(j+1) ≠ (y i).val / 2^(j+1) := ⟨u, h⟩
    exact (Nat.not_succ_le_self j) (S.le_max' _ (mem_filter.mpr ⟨mem_range.mpr (hlt _ h'), h'⟩))
  exact ⟨⟨j, mem_range.mp hj⟩, fun h => hi (side_detects (by positivity) (hq i) (congrFun h i)), hq⟩

end
end TruthMines.Green25
