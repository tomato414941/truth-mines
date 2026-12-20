module

public import TruthMines.GenericCubics.Operator
public import TruthMines.GenericCubics.Certificates
public import TruthMines.SevenQuadratics.Counting

/-! Separate translates in the direction of the mixed matrix using integer rounding. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open Matrix
open SevenQuadratics (count_inj)

variable {Q : Form} {h : Vec I} {C U : ℕ}

def dilation (Q : Form) (C : ℕ) := (36 + 56*Q.op + 1) * C^2

def offset (Q : Form) (C : ℕ) (h : Vec I) (u : Vec J) : Vec W :=
  fun i ↦ ((dilation Q C : ℤ) * (Q.mixed h *ᵥ u) i) / (height h : ℤ)

lemma offset_height (hh : h ≠ 0) {u : Vec J} (hu : height u ≤ U) :
    height (offset Q C h u) ≤ dilation Q C * Q.op * U := by
  apply height_div (x := (dilation Q C : ℤ) • (Q.mixed h *ᵥ u))
    (Nat.pos_of_ne_zero (mt height_zero.mp hh))
  apply (height_smul _ _).trans
  rw [Int.natAbs_natCast]
  exact (Nat.mul_le_mul_left _ ((Q.upper _ _).trans (Nat.mul_le_mul_left _ hu))).trans
    (le_of_eq (by ring))

lemma offset_error (Q : Form) (C : ℕ) (hh : h ≠ 0) (u : Vec J) :
    height ((dilation Q C : ℤ) • (Q.mixed h *ᵥ u) -
      (height h : ℤ) • offset Q C h u) ≤ height h := by
  apply height_le
  intro i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,offset]
  let a := (dilation Q C : ℤ) * (Q.mixed h *ᵥ u) i
  have hp : (0:ℤ) < height h := by
    exact_mod_cast Nat.pos_of_ne_zero (mt height_zero.mp hh)
  have := Int.emod_nonneg a hp.ne'
  have := Int.emod_lt_of_pos a hp
  have := Int.mul_ediv_add_emod a (height h)
  change (a - (height h : ℤ) * (a / height h)).natAbs ≤ _
  omega

lemma packing_lower (hQ : Full Q C) (hh : h ≠ 0) {v : Vec J} (hv : v ≠ 0) :
    (36 + 56*Q.op) * height h^2 * height v <
      dilation Q C * ((Q.mixed h *ᵥ v) ⬝ᵥ (Q.mixed h *ᵥ v)).natAbs := by
  have hp := Nat.pos_of_ne_zero (mt height_zero.mp hh)
  have hr := Nat.pos_of_ne_zero (mt height_zero.mp hv)
  calc
    _ < (36+56*Q.op+1) * height h^2 * height v :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _)
        (pow_pos hp _)) hr
    _ ≤ (36+56*Q.op+1) * (height h * height v)^2 := by
      rw [mul_pow,mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _))
    _ ≤ (36+56*Q.op+1) * (C * height (Q.mixed h *ᵥ v))^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hQ.lower _ _) _)
    _ ≤ _ := by
      rw [mul_pow,← mul_assoc]
      exact Nat.mul_le_mul_left _ (dot_lower _)

lemma packing_upper (Q : Form) (C : ℕ) (h : Vec I) (v : Vec J) (w : Vec W)
    (hw : height ((Q.mixed h)ᵀ *ᵥ w) ≤ 2*height h)
    (he : height ((dilation Q C : ℤ) • (Q.mixed h *ᵥ v) - (height h : ℤ) • w) ≤ 2*height h) :
    dilation Q C * ((Q.mixed h *ᵥ v) ⬝ᵥ (Q.mixed h *ᵥ v)).natAbs ≤
      (36 + 56*Q.op) * height h^2 * height v := by
  let e := (dilation Q C : ℤ) • (Q.mixed h *ᵥ v) - (height h : ℤ) • w
  have hid : (dilation Q C : ℤ) * ((Q.mixed h *ᵥ v) ⬝ᵥ (Q.mixed h *ᵥ v)) =
      e ⬝ᵥ (Q.mixed h *ᵥ v) + (height h : ℤ) * (((Q.mixed h)ᵀ *ᵥ w) ⬝ᵥ v) := by
    unfold e
    rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,mulVec_transpose,
      ← dotProduct_mulVec w,smul_eq_mul,smul_eq_mul,sub_add_cancel]
  rw [← Int.natAbs_natCast (dilation Q C),← Int.natAbs_mul,hid]
  apply (Int.natAbs_add_le _ _).trans
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  calc
    _ ≤ 28 * (2 * height h * (Q.op * height h * height v)) +
        height h * (18 * (2*height h * height v)) := by
      exact Nat.add_le_add ((dot_bound _ _).trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul he (Q.upper _ _))))
        (Nat.mul_le_mul_left _ ((dot_bound _ _).trans
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hw))))
    _ = _ := by ring

lemma Full.offset_inj (hQ : Full Q C) (hh : h ≠ 0)
    {w z : Vec W} (hw : height ((Q.mixed h)ᵀ *ᵥ w) ≤ height h)
    (hz : height ((Q.mixed h)ᵀ *ᵥ z) ≤ height h) {u v : Vec J}
    (he : w + offset Q C h u = z + offset Q C h v) : w = z ∧ u = v := by
  have huv : u = v := by
    by_contra hn
    apply (packing_lower hQ hh (sub_ne_zero.mpr hn)).not_ge
    apply packing_upper Q C h (u-v) (z-w)
    · rw [mulVec_sub,two_mul]
      exact (height_sub _ _).trans (Nat.add_le_add hz hw)
    · have h' : z-w = offset Q C h u - offset Q C h v := by
        rw [sub_eq_sub_iff_add_eq_add, add_comm _ w,← he]
      rw [h',mulVec_sub,smul_sub,smul_sub,sub_sub_sub_comm,two_mul]
      exact (height_sub _ _).trans (Nat.add_le_add (offset_error Q C hh u) (offset_error Q C hh v))
  rw [huv] at he
  exact ⟨add_right_cancel he,huv⟩

lemma Full.small_direct (hQ : Full Q C) (hh : h ≠ 0)
    (t : Finset (Vec J)) (ht : ∀ u ∈ t, height (Q.mixed h *ᵥ u) ≤ height h) :
    #t ≤ (2*C+1)^18 := by
  have he : t ⊆ cube C := by
    intro u hu
    rw [mem_cube]
    apply le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero (mt height_zero.mp hh))
    rw [mul_comm _ C]
    exact (hQ.lower h u).trans (Nat.mul_le_mul_left _ (ht u hu))
  exact (card_le_card he).trans (le_of_eq (card_cube C))

def arch (Q : Form) (C : ℕ) := 2*(2+dilation Q C*Q.op)+1

lemma Full.small_transpose (hQ : Full Q C) (hh : h ≠ 0) (hU : 0 < U)
    (t : Finset (Vec W)) (hu : ∀ w ∈ t, height w ≤ 2*U)
    (ht : ∀ w ∈ t, height ((Q.mixed h)ᵀ *ᵥ w) ≤ height h) :
    #t ≤ arch Q C ^ 28 * U ^ 10 := by
  let R := (2+dilation Q C*Q.op)*U
  have he : #(t ×ˢ (cube (α := J) U)) ≤ #(cube (α := W) R) := by
    apply count_inj (fun p ↦ p.1 + offset Q C h p.2)
    · intro p hp
      obtain ⟨hw,hv⟩ := mem_product.mp hp
      rw [mem_cube]
      apply (height_add _ _).trans
      rw [show R = 2*U + dilation Q C * Q.op * U by unfold R; ring]
      exact Nat.add_le_add (hu _ hw) (offset_height hh (mem_cube.mp hv))
    intro p hp r hr hd
    have hc := hQ.offset_inj hh (ht _ (mem_product.mp hp).1) (ht _ (mem_product.mp hr).1) hd
    exact Prod.ext hc.1 hc.2
  rw [card_product,card_cube,card_cube] at he
  apply le_of_mul_le_mul_right _ (pow_pos hU 18)
  calc
    _ ≤ #t * (2*U+1)^18 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ ≤ (2*R+1)^28 := he
    _ ≤ (arch Q C * U)^28 := by
      apply Nat.pow_le_pow_left
      unfold arch R
      nlinarith
    _ = _ := by rw [mul_pow,mul_assoc,← pow_add]

end TruthMines.GenericCubics
