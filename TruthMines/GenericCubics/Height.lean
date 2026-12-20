module

public import TruthMines.GenericCubics.Problem
public import Mathlib.Algebra.GCDMonoid.Finset

/-! Integral boxes and the content of a shift. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

variable {α : Type} [Fintype α] {x : Vec α} {R : ℕ}

def height (x : Vec α) : ℕ := univ.sup fun i ↦ (x i).natAbs

lemma coord (x : Vec α) (i : α) : (x i).natAbs ≤ height x :=
  le_sup (f := fun i ↦ (x i).natAbs) (mem_univ i)

lemma height_le (h : ∀ i, (x i).natAbs ≤ R) : height x ≤ R :=
  Finset.sup_le fun i _ ↦ h i

lemma max_coord [Nonempty α] (x : Vec α) : ∃ i, height x = (x i).natAbs := by
  obtain ⟨i,_,h⟩ := exists_mem_eq_sup univ univ_nonempty fun i ↦ (x i).natAbs
  exact ⟨i,h⟩

lemma height_zero : height x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have := coord x i
    change x i = 0
    omega
  · rintro rfl
    exact Nat.eq_zero_of_le_zero (height_le fun i ↦ by simp)

lemma height_add (x y : Vec α) : height (x+y) ≤ height x + height y :=
  height_le fun i ↦ (Int.natAbs_add_le _ _).trans (Nat.add_le_add (coord x i) (coord y i))

lemma height_sub (x y : Vec α) : height (x-y) ≤ height x + height y :=
  height_le fun i ↦ by
    have := coord x i
    have := coord y i
    rw [Pi.sub_apply]
    omega

lemma sum_abs_le (f : α → ℤ) (h : ∀ i, (f i).natAbs ≤ R) :
    (∑ i, f i).natAbs ≤ Fintype.card α * R :=
  (Int.natAbs_sum_le _ _).trans ((sum_le_sum (g := fun _ ↦ R) fun i _ ↦ h i).trans
    (by simp))

def cube [DecidableEq α] (R : ℕ) : Finset (Vec α) := box (Icc (-(R:ℤ)) R)

@[simp] lemma mem_cube [DecidableEq α] : x ∈ cube R ↔ height x ≤ R := by
  simp only [cube,box,Fintype.mem_piFinset,mem_Icc]
  constructor
  · intro h
    exact height_le fun i ↦ by have := h i; omega
  · intro h i
    have := coord x i
    omega

lemma card_box [DecidableEq α] (A : Finset ℤ) :
    #(box (ι := α) A) = #A ^ Fintype.card α := by
  simp [box,Fintype.card_piFinset]

lemma card_cube [DecidableEq α] (R : ℕ) :
    #(cube (α := α) R) = (2*R+1)^Fintype.card α := by
  rw [cube,card_box,Int.card_Icc]
  congr 1
  omega

def content (x : Vec α) : ℕ := univ.gcd fun i ↦ (x i).natAbs

lemma content_dvd (x : Vec α) (i : α) : content x ∣ (x i).natAbs :=
  gcd_dvd (f := fun i ↦ (x i).natAbs) (mem_univ i)

lemma content_pos (hx : x ≠ 0) : 0 < content x := by
  by_contra! h
  have hh := gcd_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
  exact hx (funext fun i ↦ Int.natAbs_eq_zero.mp (hh i (mem_univ _)))

lemma content_le [Nonempty α] (x : Vec α) : content x ≤ height x := by
  by_cases hx : x = 0
  · have hc : content x = 0 := gcd_eq_zero_iff.mpr fun i _ ↦ by simp [hx]
    rw [hc]; exact Nat.zero_le _
  obtain ⟨i,hi⟩ := max_coord x
  have hp := mt height_zero.mp hx
  rw [hi] at *
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hp) (content_dvd _ _)

lemma primitive (hx : x ≠ 0) :
    ∃ y : Vec α, content y = 1 ∧ x = (content x : ℤ) • y := by
  let y := fun i ↦ x i / (content x : ℤ)
  have he (i) : x i = (content x : ℤ) * y i := by
    symm
    apply Int.mul_ediv_cancel'
    exact Int.natAbs_dvd_natAbs.mp (by simpa using content_dvd x i)
  refine ⟨y,?_,funext he⟩
  apply Nat.eq_of_mul_eq_mul_left (content_pos hx)
  conv_rhs => rw [mul_one]; unfold content; arg 2; ext i; rw [he i,Int.natAbs_mul]
  simp [Int.natAbs_natCast,Finset.gcd_mul_left,content]

end TruthMines.GenericCubics
