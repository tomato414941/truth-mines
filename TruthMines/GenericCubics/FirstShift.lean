module

public import TruthMines.GenericCubics.Pairs

/-! Averaging a translated first block before Cauchy, with absolute values on the resulting shift pairs. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open SevenQuadratics (complex_cs)

variable {L X T H : ℕ} [NeZero L]

def row (Q : Form) (k : ZMod L) (X : ℕ) (f : Vec I → ℂ) (y : ModVec J L) :=
  ∑ x ∈ block I X, f x * phase Q k (reduce L x) y

lemma shift_row (Q : Form) (k : ZMod L) (X : ℕ) (f : Vec I → ℂ) (y : ModVec J L)
    {r : Vec I} (hr : r ∈ block I X) :
    ∑ z ∈ cube X, term Q k X f (z+r) y = row Q k X f y := by
  simp only [term,row,← sum_filter]
  refine sum_nbij' (· + r) (· - r) (fun _ hx ↦ (mem_filter.mp hx).2) ?_
    (by simp) (by simp) (fun _ _ ↦ rfl)
  intro x hx
  exact mem_filter.mpr ⟨mem_cube.mpr (block_sub hx hr),by rwa [sub_add_cancel]⟩

lemma shift_square (hH : H ≤ X) (Q : Form) (k : ZMod L)
    (f : Vec I → ℂ) (y : ModVec J L) :
    ((H:ℝ)^10)^2 * ‖row Q k X f y‖^2 ≤
    (#(cube (α := I) X):ℝ) * ∑ z ∈ cube (α := I) X,
      ‖∑ r ∈ block I H, term Q k X f (z+r) y‖^2 := by
  have he : ∑ z ∈ cube (α := I) X, ∑ r ∈ block I H, term Q k X f (z+r) y =
      (H:ℂ)^10 * row Q k X f y := by
    rw [sum_comm]
    have hh (r) (hr : r ∈ block I H) : r ∈ block I X := by
      apply mem_block.mpr
      intro i
      have := mem_Icc.mp (mem_block.mp hr i)
      exact mem_Icc.mpr (by omega)
    rw [sum_congr rfl (fun r hr ↦ shift_row Q k X f y (hh r hr)),sum_const,
      nsmul_eq_mul,card_block,Nat.cast_pow]
    rfl
  have hv := complex_cs (cube (α := I) X) (fun z ↦ ∑ r ∈ block I H, term Q k X f (z+r) y)
  rwa [he,norm_mul,mul_pow,norm_pow,Complex.norm_natCast] at hv

lemma first_difference (hH : H ≤ X) (Q : Form) (k : ZMod L) (T : ℕ)
    (f : Vec I → ℂ) :
    ((H:ℝ)^10)^2 * ∑ y, smooth X T y * ‖row Q k X f y‖^2 ≤
    (#(cube (α := I) X):ℝ) * ∑ r ∈ block I H, ∑ s ∈ block I H,
      ∑ z ∈ cube (α := I) X, pairWeight Q k X T f (z+r) (z+s) := by
  let R (z : Vec I) (y : ModVec J L) :=
    smooth X T y * ‖∑ r ∈ block I H, term Q k X f (z+r) y‖^2
  calc
    _ ≤ (#(cube (α := I) X):ℝ) * ∑ y, ∑ z ∈ cube X, R z y := by
      rw [mul_sum,mul_sum]
      apply sum_le_sum
      intro y _
      unfold R
      rw [← mul_sum,mul_left_comm,mul_left_comm (#(cube (α := I) X):ℝ)]
      exact mul_le_mul_of_nonneg_left (shift_square hH Q k f y) (smooth_nn X T y)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [sum_comm]
      conv_rhs => arg 2; ext; rw [sum_comm]
      conv_rhs => rw [sum_comm]
      apply sum_le_sum
      intro z _
      exact weighted_gram (block I H) univ (smooth X T)
        (fun r y ↦ term Q k X f (z+r) y) (smooth_nn X T)

end TruthMines.GenericCubics
