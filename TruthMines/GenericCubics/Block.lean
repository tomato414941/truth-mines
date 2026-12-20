module

public import TruthMines.GenericCubics.Near

/-! Positive boxes, their images in a period, and lower bounds for short character sums. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open ZMod
open SevenQuadratics (interval card_interval wave_change wave_apply)

variable {α : Type} [Fintype α] [DecidableEq α] {L X T R : ℕ}

def block (α : Type) [Fintype α] [DecidableEq α] (X : ℕ) : Finset (Vec α) :=
  box (interval X)

@[simp] lemma mem_block {x : Vec α} : x ∈ block α X ↔ ∀ i, x i ∈ interval X :=
  Fintype.mem_piFinset

@[simp] lemma card_block (α : Type) [Fintype α] [DecidableEq α] (X : ℕ) :
    #(block α X) = X^Fintype.card α := by rw [block,card_box,card_interval]

lemma block_height {x : Vec α} (hx : x ∈ block α X) : height x ≤ X := by
  apply height_le
  intro i
  have := mem_Icc.mp (mem_block.mp hx i)
  omega

lemma block_sub {x y : Vec α} (hx : x ∈ block α X) (hy : y ∈ block α X) :
    height (x-y) ≤ X := by
  apply height_le
  intro i
  have := mem_Icc.mp (mem_block.mp hx i)
  have := mem_Icc.mp (mem_block.mp hy i)
  rw [Pi.sub_apply]
  omega

lemma block_inj (h : 2*X < L) : Set.InjOn (reduce (α := α) L) ↑(block α X) :=
  fun _ hx _ hy ↦ reduce_inj h (block_height hx) (block_height hy)

variable [NeZero L]

def kernel (R : ℕ) (y : ModVec α L) :=
  ∑ t ∈ block α R, stdAddChar (y ⬝ᵥ reduce L t)

lemma kernel_lower (ha : Fintype.card α ≤ 28) (hr : 128 * 28 * T * R ≤ L)
    {y : ModVec α L} (hy : Short (4*T) y) :
    (R : ℝ)^Fintype.card α / 2 ≤ ‖kernel R y‖ := by
  obtain ⟨x,hx,rfl⟩ := hy
  have hs : ‖kernel R (reduce L x) - (↑(#(block α R)) : ℂ)‖ ≤ (#(block α R) : ℝ)/2 := by
    have hc : (#(block α R) : ℂ) = ∑ _t ∈ block α R, (1:ℂ) := by simp
    rw [kernel,hc,← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _t ∈ block α R, (1/2:ℝ) := by
        refine sum_le_sum fun t ht ↦ ?_
        rw [reduce_dot,← mul_one (↑(x ⬝ᵥ t) : ZMod L),← Int.cast_one,← wave_apply]
        apply (wave_change _ _).trans
        rw [Int.cast_one,abs_one,mul_one,div_le_div_iff₀
          (by exact_mod_cast NeZero.pos L) (by norm_num)]
        have hh := (dot_bound x t).trans (Nat.mul_le_mul ha (Nat.mul_le_mul hx (block_height ht)))
        have hd : 16 * (x ⬝ᵥ t).natAbs * 2 ≤ L := by nlinarith
        rw [one_mul,← Int.cast_abs,← Int.natCast_natAbs]
        exact_mod_cast hd
      _ = _ := by rw [sum_const,nsmul_eq_mul]; ring
  have hl := norm_sub_norm_le (#(block α R):ℂ) (kernel R (reduce L x))
  rw [Complex.norm_natCast,norm_sub_rev] at hl
  have : (#(block α R):ℝ)/2 ≤ ‖kernel R (reduce L x)‖ := by linarith
  rwa [card_block,Nat.cast_pow] at this

lemma kernel_mass (h : 2*R < L) :
    ∑ y : ModVec α L, ‖kernel R y‖^2 = (R:ℝ)^Fintype.card α * (L:ℝ)^Fintype.card α := by
  have hh := vector_parseval ((block α R).image (reduce L))
  simp_rw [sum_image (block_inj h),card_image_of_injOn (block_inj h),card_block,Nat.cast_pow] at hh
  exact hh

end TruthMines.GenericCubics
