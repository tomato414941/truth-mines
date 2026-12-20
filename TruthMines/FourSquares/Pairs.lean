module

public import TruthMines.FourSquares.Differences

/-! A balanced colouring avoiding the multiples of a prescribed even number. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.FourSquares

abbrev Choices (n : ℕ) := Fin (n+1) → Bool

def slot (n i : ℕ) : Fin (n+1) := ⟨min i n, by omega⟩

def pairOf (x : ℕ) := (x+1) / 2

def label {n : ℕ} (P : ℕ) (σ : Choices n) (i : ℕ) :=
  if P ∣ i ∨ σ (slot n i) = true then 2*i - 1 else 2*i

def half {n : ℕ} (P : ℕ) (σ : Choices n) := (interval n).image (label P σ)

variable {n : ℕ} (P : ℕ) (σ : Choices n)

theorem label_pair (i : ℕ) : pairOf (label P σ i) = i := by
  unfold label pairOf
  split <;> omega

theorem half_size : #(half P σ) = n := by
  rw [half, card_image_of_injective _ (Function.LeftInverse.injective (label_pair P σ)),
    measure]

theorem half_subset : half P σ ⊆ interval (2*n) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  simp only [interval, mem_Icc] at hi ⊢
  unfold label
  split <;> omega

theorem half_avoids (x : ℕ) (hx : x ∈ half P σ) : ¬2 * P ∣ x := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have := (mem_Icc.mp hi).1
  unfold label
  split
  · rintro ⟨j,hj⟩
    rw [mul_assoc] at hj
    omega
  · rename_i h
    exact fun hd ↦ h (.inl ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd))

theorem mem_half {x : ℕ} (hx : x ∈ interval (2*n)) :
    x ∈ half P σ ↔ label P σ (pairOf x) = x := by
  constructor
  · intro hm
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    rw [label_pair]
  · intro hh
    refine mem_image.mpr ⟨pairOf x, ?_, hh⟩
    simp only [interval, mem_Icc, pairOf] at hx ⊢
    omega

def flip (n i : ℕ) : Equiv.Perm (Choices n) where
  toFun s j := if j = slot n i then !(s j) else s j
  invFun s j := if j = slot n i then !(s j) else s j
  left_inv s := by funext j; by_cases h : j = slot n i <;> simp [h]
  right_inv s := by funext j; by_cases h : j = slot n i <;> simp [h]

theorem flip_read (i : ℕ) (j : Fin (n+1)) :
    (flip n i σ) j = if j = slot n i then !(σ j) else σ j := rfl

def signs (P : ℕ) {n : ℕ} (σ : Choices n) := colour (half P σ) (2*n)

theorem signs_bound (x : ℕ) : |signs P σ x| ≤ 1 := by
  unfold signs colour
  split_ifs <;> norm_num

theorem signs_toggle {x : ℕ} (hx : x ∈ interval (2*n)) (hu : ¬P ∣ pairOf x) :
    signs P (flip n (pairOf x) σ) x = -signs P σ x := by
  simp only [signs, colour, hx, mem_half _ _ hx, label, flip_read,
    hu, false_or, ite_true]
  have hi := (mem_Icc.mp hx).1
  have hx' : x - 1 ≠ x := by omega
  have hn : 2 * pairOf x - 1 = x ↔ ¬ 2 * pairOf x = x := by unfold pairOf; omega
  cases h : σ (slot n (pairOf x)) <;> by_cases he : 2 * pairOf x = x <;> simp [hn,he,hx']

theorem signs_after {x : ℕ} (i : ℕ) (hi : x+2 ≤ i) :
    signs P (flip n (pairOf x) σ) i = signs P σ i := by
  by_cases hh : i ∈ interval (2*n)
  · have hn : slot n (pairOf i) ≠ slot n (pairOf x) := by
      intro he
      have hv := congrArg Fin.val he
      simp only [interval, mem_Icc, slot, pairOf] at hv hh
      omega
    simp only [signs, colour, hh, ite_true, mem_half _ _ hh, label, flip_read, hn,
      ite_false]
  · simp [signs, colour, hh]

theorem forced_count {Y : ℕ} (hp : 0 < P) :
    #{x ∈ interval (2 * (P * Y)) | P ∣ pairOf x} ≤ 2 * Y := by
  conv_rhs => rw [← measure Y, ← card_range 2, ← card_product]
  apply card_le_card_of_injOn (fun x ↦ (x%2, pairOf x / P))
  · intro x hx
    obtain ⟨h,hd⟩ := mem_filter.mp hx
    have hu := Nat.mul_div_cancel' hd
    have hb : 1 ≤ pairOf x ∧ pairOf x ≤ P * Y := by
      unfold pairOf
      simp only [interval, mem_Icc] at h
      omega
    refine mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)), mem_Icc.mpr ⟨?_,?_⟩⟩
    · apply (Nat.mul_le_mul_left_iff hp).mp
      rw [hu, Nat.mul_one]
      exact Nat.le_of_dvd hb.1 hd
    · apply (Nat.mul_le_mul_left_iff hp).mp
      rw [hu]
      exact hb.2
  · intro x hx y hy he
    have hd := Nat.mul_div_cancel' (mem_filter.mp hx).2
    have hd' := Nat.mul_div_cancel' (mem_filter.mp hy).2
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    have hh := hd.symm.trans ((congrArg (P * ·) h₂).trans hd')
    unfold pairOf at hh
    omega

end TruthMines.FourSquares
