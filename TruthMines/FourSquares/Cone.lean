module

public import TruthMines.FourSquares.Problem
public import Mathlib.FieldTheory.Finite.Basic

/-! A surplus of points on the four-square cone over an odd prime field. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.FourSquares

def cone (q : ℕ) [NeZero q] := {v : Quad (ZMod q) | squares v = 0}.toFinset

section Split

variable {F : Type} [Field F]

/-- First column nonzero and second column a multiple, or first column zero. -/
def singular : ((F × F) × F) ⊕ (F × F) → Quad F
  | .inl ((x, z), r) => (x, r * z, z, r * x)
  | .inr (y, t) => (0, y, 0, t)

theorem det_zero (w : ((F × F) × F) ⊕ (F × F)) :
    (singular w).1 * (singular w).2.1 = (singular w).2.2.1 * (singular w).2.2.2 := by
  rcases w with ⟨⟨x, z⟩, r⟩ | ⟨y, t⟩ <;> simp [singular]
  ring

def columns (F : Type) [Field F] [Fintype F] :
    Finset (((F × F) × F) ⊕ (F × F)) :=
  ((((univ : Finset (F × F)).erase 0) ×ˢ univ).disjSum univ)

theorem singular_inj [Fintype F] : Set.InjOn (singular (F := F)) ↑(columns F) := by
  rintro (⟨⟨x, z⟩, r⟩ | ⟨y, t⟩) hw (⟨⟨x', z'⟩, r'⟩ | ⟨y', t'⟩) hw' h <;>
    simp [columns, singular, Prod.ext_iff] at hw hw' h ⊢
  · obtain ⟨rfl, h₁, rfl, h₂⟩ := h
    refine ⟨⟨rfl,rfl⟩, ?_⟩
    by_cases hx : x = 0
    · exact mul_right_cancel₀ (hw hx) h₁
    · exact mul_right_cancel₀ hx h₂
  · exact hw h.1 h.2.2.1
  · exact hw' h.1.symm h.2.2.1.symm
  · exact h

def split (a b : F) (v : Quad F) : Quad F :=
  (v.1 + v.2.1, v.2.2.1 - v.2.2.2,
    a * (v.1 - v.2.1) + b * (v.2.2.1 + v.2.2.2),
    b * (v.1 - v.2.1) - a * (v.2.2.1 + v.2.2.2))

theorem split_squares {a b : F} (h : a ^ 2 + b ^ 2 = -1) (v : Quad F) :
    squares (split a b v) = 4 * (v.1 * v.2.1 - v.2.2.1 * v.2.2.2) := by
  simp only [squares, split]
  linear_combination ((v.1 - v.2.1) ^ 2 + (v.2.2.1 + v.2.2.2) ^ 2) * h

theorem split_inj {a b : F} (h : a ^ 2 + b ^ 2 = -1) (ht : (2 : F) ≠ 0) :
    Function.Injective (split a b) := by
  rintro ⟨x,y,z,t⟩ ⟨x',y',z',t'⟩ he
  simp only [split, Prod.mk.injEq] at he ⊢
  obtain ⟨h₁,h₂,h₃,h₄⟩ := he
  have hx : x - y = x' - y' := by
    linear_combination (x - y - (x' - y')) * h - a * h₃ - b * h₄
  have hz : z + t = z' + t' := by
    linear_combination (z + t - (z' + t')) * h - b * h₃ + a * h₄
  refine ⟨mul_left_cancel₀ ht ?_,mul_left_cancel₀ ht ?_,mul_left_cancel₀ ht ?_,
    mul_left_cancel₀ ht ?_⟩
  · linear_combination h₁ + hx
  · linear_combination h₁ - hx
  · linear_combination h₂ + hz
  · linear_combination hz - h₂

end Split

theorem cone_prime {p : ℕ} [NeZero p] (hp : p.Prime) (hp₂ : 2 < p) :
    (p : ℝ) ^ 3 * (1 + 1 / (2 * p : ℝ)) ≤ (#(cone p) : ℝ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ht : (2 : ZMod p) ≠ 0 := by
    simpa using (ZMod.natCast_eq_zero_iff 2 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp₂)
  obtain ⟨a,b,h⟩ := ZMod.sq_add_sq p (-1)
  have hc : #(columns (ZMod p)) ≤ #(cone p) := by
    refine card_le_card_of_injOn (split a b ∘ singular) ?_
      ((split_inj h ht).comp_injOn singular_inj)
    intro w _
    simp [cone, split_squares h, det_zero]
  have hc' : (p ^ 2 - 1) * p + p ^ 2 ≤ #(cone p) := by
    simpa [columns, card_erase_of_mem, ZMod.card, sq] using hc
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hr : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hl : ((p : ℝ) ^ 2 - 1) * p + p ^ 2 ≤ (#(cone p) : ℝ) := by
    have hh : 1 ≤ p ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
    exact_mod_cast hc'
  apply le_trans _ hl
  field_simp
  nlinarith [mul_nonneg (sq_nonneg (p : ℝ)) (sub_nonneg.mpr hr)]

end TruthMines.FourSquares
