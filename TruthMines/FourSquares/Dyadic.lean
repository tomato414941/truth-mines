module

public import TruthMines.FourSquares.Tuples

/-! Descent at two preserves the representation count exactly. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.FourSquares

theorem parity (a : ℕ) : (2 ∣ a ∧ a ^ 2 % 8 = 0) ∨
    (2 ∣ a ∧ a ^ 2 % 8 = 4) ∨ a ^ 2 % 8 = 1 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt a (by decide : 0 < 8)
  generalize he : a % 8 = u at *
  have hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 := by omega
  rcases hu with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num <;> omega

theorem first_even (a b c d : ℕ) (h : 8 ∣ a^2 + b^2 + c^2 + d^2) : 2 ∣ a := by
  by_contra hn
  have ha := (parity a).resolve_left (fun h ↦ hn h.1)
  have he := ha.resolve_left (fun h ↦ hn h.1)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.add_mod (a^2 + b^2) (c^2),
    Nat.add_mod (a^2) (b^2), he] at h
  rcases parity b with ⟨_,hb⟩ | ⟨_,hb⟩ | hb <;>
    rcases parity c with ⟨_,hc⟩ | ⟨_,hc⟩ | hc <;>
    rcases parity d with ⟨_,hd⟩ | ⟨_,hd⟩ | hd <;>
    rw [hb,hc,hd] at h <;> exact absurd h (by decide)

theorem all_even (v : Quad ℕ) (h : 8 ∣ squares v) :
    ∃ w, onQuad (2 * ·) w = v := by
  rcases v with ⟨a,b,c,d⟩
  simp only [squares] at h
  obtain ⟨x, ex⟩ := first_even a b c d h
  obtain ⟨y, ey⟩ := first_even b a c d (by convert h using 1; ring)
  obtain ⟨z, ez⟩ := first_even c a b d (by convert h using 1; ring)
  obtain ⟨t, et⟩ := first_even d a b c (by convert h using 1; ring)
  exact ⟨(x,y,z,t), by simp [onQuad, ex, ey, ez, et]⟩

theorem descend {M : ℕ} (hm : 4 ∣ M) {v : Quad ℕ} (hv : squares v = 2 ^ 2 * M) :
    ∃ w, onQuad (2 * ·) w = v ∧ squares w = M := by
  obtain ⟨w,rfl⟩ := all_even v (hv ▸ show 8 ∣ 2 ^ 2 * M by omega)
  rw [scale_squares] at hv
  exact ⟨w, rfl, Nat.eq_of_mul_eq_mul_left (by decide) hv⟩

theorem double_count (X : ℕ) {M : ℕ} (hm : 4 ∣ M) :
    reps (interval (2 * X)) (2 ^ 2 * M) = reps (interval X) M := by
  refine le_antisymm ?_ (grow _ _ 2 (by decide))
  apply card_le_card_of_surjOn (onQuad (2 * ·))
  intro v hv
  obtain ⟨hx,he⟩ := mem_filter.mp hv
  obtain ⟨w,hw,hm'⟩ := descend hm he
  exact ⟨w, mem_filter.mpr ⟨(scale_mem (by decide : 0 < 2)).mp (hw.symm ▸ hx), hm'⟩, hw⟩

def confined (D M : ℕ) : Prop :=
  ∀ v : Quad ℕ, squares v = M → D ∣ v.1 ∧ D ∣ v.2.1 ∧ D ∣ v.2.2.1 ∧ D ∣ v.2.2.2

theorem dyadic (X : ℕ) {M : ℕ} (hm : 4 ∣ M) (k : ℕ) :
    reps (interval (2 ^ k * X)) ((2 ^ k) ^ 2 * M) = reps (interval X) M ∧
    confined (2 ^ k) ((2 ^ k) ^ 2 * M) := by
  induction k with
  | zero => simp [confined]
  | succ k ih =>
    have hd : 4 ∣ (2 ^ k) ^ 2 * M := dvd_mul_of_dvd_right hm _
    rw [pow_succ', mul_pow, mul_assoc, mul_assoc, double_count _ hd]
    refine ⟨ih.1, ?_⟩
    intro v hv
    obtain ⟨w,rfl,hw⟩ := descend hd hv
    simp only [onQuad, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
    exact ih.2 w hw

end TruthMines.FourSquares
