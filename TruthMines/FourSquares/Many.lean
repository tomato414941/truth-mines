module

public import TruthMines.FourSquares.Tuples
public import TruthMines.FourSquares.Amplification
public import Mathlib.Combinatorics.Pigeonhole

/-! From zero residue classes to a level with many positive representations. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.FourSquares

section Lift

variable {q : ℕ} [NeZero q]

def lift (x : ZMod q) : ℕ := q + x.val

theorem lift_range (x : ZMod q) : q ≤ lift x ∧ lift x < 2 * q := by
  have := x.val_lt
  unfold lift
  omega

theorem lift_mem (v : Quad (ZMod q)) : onQuad lift v ∈ box (interval (4*q)) := by
  have hh (x : ZMod q) : lift x ∈ interval (4*q) := by
    have := lift_range x
    exact mem_Icc.mpr (by omega)
  simp only [mem_box, onQuad, hh, and_self]

theorem lift_divides {v : Quad (ZMod q)} (hv : v ∈ cone q) :
    q ∣ squares (onQuad lift v) := by
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [cone, Set.mem_toFinset, Set.mem_ofPred_eq] at hv
  simpa [squares, onQuad, lift] using hv

theorem lift_span (v : Quad (ZMod q)) :
    squares (onQuad lift v) / q ∈ Ico (4*q) (16*q) := by
  have hb (x : ZMod q) :
      q ^ 2 ≤ lift x ^ 2 ∧ lift x ^ 2 < (2*q) ^ 2 :=
    ⟨Nat.pow_le_pow_left (lift_range x).1 _, Nat.pow_lt_pow_left (lift_range x).2 (by decide)⟩
  have hq := NeZero.pos q
  rw [mem_Ico, Nat.le_div_iff_mul_le hq, Nat.div_lt_iff_lt_mul hq]
  simp only [squares, onQuad]
  obtain ⟨h₁,h₂⟩ := hb v.1
  obtain ⟨h₃,h₄⟩ := hb v.2.1
  obtain ⟨h₅,h₆⟩ := hb v.2.2.1
  obtain ⟨h₇,h₈⟩ := hb v.2.2.2
  constructor <;> linarith

end Lift

theorem many (B : ℕ) :
    ∃ Y N : ℕ, 0 < Y ∧ 4 ∣ N ∧ Y ^ 2 ≤ 4 * N ∧ N ≤ Y ^ 2 ∧
      B * Y ^ 2 ≤ reps (interval Y) N := by
  obtain ⟨q,hq,hn⟩ := large_modulus (768 * B)
  have hpos := NeZero.pos q
  let f (v : Quad (ZMod q)) := squares (onQuad lift v) / q
  have he : (Ico (4*q) (16*q)).Nonempty := ⟨4*q, mem_Ico.mpr (by omega)⟩
  have hc : #(Ico (4*q) (16*q)) * (B * (8*q)^2) ≤ #(cone q) := by
    rw [Nat.card_Ico, show 16*q - 4*q = 12*q by omega]
    convert hn using 1
    ring
  obtain ⟨j,hj,hf⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := f) (fun v _ ↦ lift_span v) he hc
  have hl : B * (8*q)^2 ≤ reps (interval (4*q)) (q * j) := by
    have hin : Function.Injective (lift (q := q)) := fun x y h ↦
      ZMod.val_injective q (Nat.add_left_cancel h)
    refine hf.trans (card_le_card_of_injOn _ ?_ (onQuad_injective hin).injOn)
    intro v hv
    obtain ⟨h,h'⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨lift_mem v, by rw [← h']; exact (Nat.mul_div_cancel' (lift_divides h)).symm⟩
  obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp hj
  refine ⟨8*q, 4*(q*j), by omega, dvd_mul_right _ _, ?_, ?_, ?_⟩
  · nlinarith [Nat.mul_le_mul_left q hj₁]
  · nlinarith [Nat.mul_le_mul_left q hj₂.le]
  · rw [show 8*q = 2*(4*q) by ring] at hl ⊢
    exact hl.trans (grow _ _ 2 (by decide))

end TruthMines.FourSquares
