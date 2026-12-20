module

public import TruthMines.GenericCubics.Near
public import TruthMines.SevenQuadratics.Counting

/-! The ninth moment of the content of a ten-dimensional shift. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open SevenQuadratics (count_inj sum_count)

variable {H d : ℕ}

lemma shift_card (hH : 0 < H) : #(cube (α := I) H) ≤ 3^10 * H^10 := by
  rw [card_cube,← mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

lemma content_fiber (t : Finset (Vec I)) (ht : t ⊆ cube H)
    (hd : d ≤ H) (he : ∀ h ∈ t, content h = d) : #t * d^9 ≤ 3^10 * H^10 := by
  by_cases hz : d = 0
  · simp [hz]
  have hp := Nat.pos_of_ne_zero hz
  have hh (h) (hs : h ∈ t) : ∃ v : Vec I, h = (d:ℤ) • v := by
    have hc (i) : (d:ℤ) ∣ h i := Int.natCast_dvd.mpr ((he _ hs) ▸ content_dvd h i)
    choose v hv using hc
    exact ⟨v,funext hv⟩
  choose! f hf using hh
  have ha : #t ≤ #(cube (α := I) (H/d)) := by
    apply count_inj f
    · intro h hs
      have hh := mem_cube.mp (ht hs)
      rw [hf h hs,height_nat,mul_comm] at hh
      exact mem_cube.mpr ((Nat.le_div_iff_mul_le hp).mpr hh)
    exact fun x hx y hy hxy ↦ (hf x hx).trans (by rw [hxy,← hf y hy])
  calc
    _ ≤ 3^10 * (H/d)^10 * d^10 :=
      Nat.mul_le_mul (ha.trans (shift_card (Nat.div_pos hd hp))) (Nat.pow_le_pow_right hp (by decide))
    _ = 3^10 * (H/d*d)^10 := by rw [mul_pow,mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) _)

lemma content_moment (hH : 0 < H) :
    ∑ h ∈ cube (α := I) H, content h ^ 9 ≤ 2*3^10*H^11 := by
  calc
    _ ≤ ∑ _ ∈ range (H+1), 3^10 * H^10 := by
      apply sum_count content (fun h hh ↦ mem_range.mpr (Nat.lt_succ_iff.mpr
        ((content_le h).trans (mem_cube.mp hh))))
      intro d hd t ht he
      rw [sum_congr rfl (fun h hh ↦ congrArg (· ^ 9) (he h hh)),sum_const,smul_eq_mul]
      exact content_fiber t ht (Nat.le_of_lt_succ (mem_range.mp hd)) he
    _ = (H+1)*(3^10*H^10) := by rw [sum_const,card_range,smul_eq_mul]
    _ ≤ (2*H)*(3^10*H^10) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

lemma content_average {s q : ℕ} (hs : 0 < s) (hq : s^11 ≤ q) :
    ∑ h ∈ cube (α := I) (s^9), (1 / ((↑(s^10) : ℝ)^9) + (content h : ℝ)^9 / (q:ℝ)^9) ≤
      3^11 := by
  rw [sum_add_distrib,← sum_div,← sum_div,sum_const,nsmul_eq_mul,mul_one]
  have hs' := pow_pos hs 9
  have hq' := (pow_pos hs 11).trans_le hq
  have h1 : (#(cube (α := I) (s^9)):ℝ) / (↑(s^10) : ℝ)^9 ≤ 3^10 := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (shift_card hs').trans (le_of_eq (by ring))
  have h2 : (∑ h ∈ cube (α := I) (s^9), (content h:ℝ)^9) / (q:ℝ)^9 ≤ 2*3^10 := by
    rw [div_le_iff₀ (by positivity)]
    have hh := (content_moment hs').trans (show 2*3^10*(s^9)^11 ≤ 2*3^10*q^9 by
      rw [← pow_mul,mul_comm 9, pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _))
    exact_mod_cast hh
  linarith

end TruthMines.GenericCubics
