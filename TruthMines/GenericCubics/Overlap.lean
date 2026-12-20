module

public import TruthMines.GenericCubics.Majorant

/-! Bound the mass in a translated set of approximate solutions by subtracting two box translates. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open Matrix
open SevenQuadratics (count_inj)

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] {L X T : ℕ}

def allowed (k : ZMod L) (A : Matrix α β ℤ) (T : ℕ) (u : ModVec β L) :=
  Short (2*T) (signal k A u)

lemma translate_count (k : ZMod L) (A : Matrix α β ℤ) (X T : ℕ) (v : ModVec β L) :
    #{z ∈ block β X | allowed k A T (v+reduce L z)} ≤ #(near k A X T) := by
  let s := (block β X).filter fun z ↦ allowed k A T (v+reduce L z)
  by_cases hn : s.Nonempty
  swap
  · change #s ≤ _
    simp [not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨z,hz⟩ := hn
  obtain ⟨hz',h⟩ := mem_filter.mp hz
  change #s ≤ _
  apply count_inj (fun x ↦ x-z)
  · intro x hx
    obtain ⟨hx',he⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_cube.mpr (block_sub hx' hz'),?_⟩
    have hh := Short.sub he h
    rw [← signal_sub,add_sub_add_left_eq_sub,← reduce_sub,show 2*T+2*T=4*T by ring] at hh
    exact hh
  exact fun _ _ _ _ he ↦ sub_left_inj.mp he

variable [NeZero L]

lemma translated_sum (k : ZMod L) (A : Matrix α β ℤ) (T : ℕ) (y : ModVec β L) (z : Vec β) :
    ∑ u with allowed k A T u, major T (y+u-reduce L z) =
    ∑ v, if allowed k A T (v+reduce L z) then major T (y+v) else 0 := by
  rw [sum_filter]
  symm
  apply Fintype.sum_equiv (Equiv.addRight (reduce L z))
  intro v
  change _ = if allowed k A T (v+reduce L z) then major T (y+(v+reduce L z)-reduce L z) else 0
  rw [← add_assoc,add_sub_cancel_right]

lemma smooth_sieve (p : Period X T L) (k : ZMod L) (A : Matrix α β ℤ) (y : ModVec β L) :
    ∑ u with allowed k A T u, smooth X T (y+u) ≤
      (#(near k A X T):ℝ) * mass β := by
  unfold smooth
  rw [← mul_sum,sum_comm]
  simp_rw [translated_sum]
  rw [sum_comm]
  calc
    _ ≤ ((X:ℝ)^Fintype.card β)⁻¹ *
        ∑ v, (#(near k A X T):ℝ) * major T (y+v) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro v _
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast translate_count k A X T v) (major_nn _ _)
    _ = _ := by
      rw [← mul_sum,Fintype.sum_equiv (Equiv.addLeft y) (fun v ↦ major T (y+v))
        (fun v ↦ major T v) (fun _ ↦ rfl),major_mass p]
      have := p.x
      field_simp

end TruthMines.GenericCubics
