module

public import TruthMines.FourSquares.Problem

/-! Coordinate maps on positive quadruples. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.FourSquares

def onQuad {R S : Type} (f : R → S) (v : Quad R) : Quad S :=
  (f v.1, f v.2.1, f v.2.2.1, f v.2.2.2)

theorem onQuad_injective {R S : Type} {f : R → S} (hf : Function.Injective f) :
    Function.Injective (onQuad f) := by
  rintro ⟨a,b,c,d⟩ ⟨w,x,y,z⟩ h
  simp only [onQuad, Prod.mk.injEq, hf.eq_iff] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2))

theorem mem_box {R : Type} {A : Finset R} {v : Quad R} :
    v ∈ box A ↔ v.1 ∈ A ∧ v.2.1 ∈ A ∧ v.2.2.1 ∈ A ∧ v.2.2.2 ∈ A := by
  simp [box]

theorem scale_squares (c : ℕ) (v : Quad ℕ) :
    squares (onQuad (c * ·) v) = c ^ 2 * squares v := by
  simp only [squares, onQuad]
  ring

theorem scale_inj {c : ℕ} (hc : 0 < c) : Function.Injective (onQuad (c * ·)) :=
  onQuad_injective fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hc h

theorem scale_mem {X c : ℕ} {v : Quad ℕ} (hc : 0 < c) :
    onQuad (c * ·) v ∈ box (interval (c * X)) ↔ v ∈ box (interval X) := by
  have hh (n : ℕ) : c * n ∈ interval (c * X) ↔ n ∈ interval X := by
    simp only [interval, mem_Icc, Nat.mul_le_mul_left_iff hc]
    exact and_congr_left' ⟨fun h ↦ Nat.pos_of_mul_pos_left h, Nat.mul_pos hc⟩
  simp only [mem_box, onQuad, hh]

theorem grow (X M c : ℕ) (hc : 0 < c) :
    reps (interval X) M ≤ reps (interval (c * X)) (c ^ 2 * M) := by
  apply card_le_card_of_injOn _ _ (scale_inj hc).injOn
  intro v hv
  obtain ⟨hx,he⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨(scale_mem hc).mpr hx, (scale_squares _ _).trans (congrArg _ he)⟩

end TruthMines.FourSquares
