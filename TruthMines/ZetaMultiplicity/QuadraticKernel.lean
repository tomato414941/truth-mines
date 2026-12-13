module

public import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.LinearCombination

/-!
# An invertible solution of a quadratic-extension trace equation

Let k ⊆ F be finite fields with degree at most two. If the coefficient
matrix has nonzero determinant, its trace pairing with the matrices
over k has a nonsingular zero. Otherwise a solution supported on
three entries gives a nonzero row or column in the kernel. Adding it
to a solution with the other row or column nonzero forces the rows
or columns of the original matrix to be dependent.
-/

@[expose] public noncomputable section

namespace TruthMines.ZetaMultiplicity

namespace QuadraticKernel

variable {F k : Type} [Field F] [Fintype F] [Field k] [Fintype k] [Algebra k F]

local notation "ι" => algebraMap k F

private theorem triple (h : Module.finrank k F ≤ 2) (a b c : F) :
    ∃ x y z : k, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a*ι x + b*ι y + c*ι z = 0 := by
  let f (p : k × k × k) := a*ι p.1 + b*ι p.2.1 + c*ι p.2.2
  have he : Fintype.card F < Fintype.card (k × k × k) := by
    rw [Module.card_eq_pow_finrank (K := k) (V := F), Fintype.card_prod, Fintype.card_prod,
      ← mul_assoc, ← sq, ← pow_succ]
    exact Nat.pow_lt_pow_right Fintype.one_lt_card (by omega)
  obtain ⟨⟨a₁,b₁,c₁⟩,⟨a₂,b₂,c₂⟩,hn,hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f he
  refine ⟨a₁-a₂,b₁-b₂,c₁-c₂,?_,?_⟩
  · by_contra! hh
    exact hn (by rw [sub_eq_zero.mp hh.1, sub_eq_zero.mp hh.2.1, sub_eq_zero.mp hh.2.2])
  · simp only [map_sub]
    dsimp [f] at hf
    linear_combination hf

omit [Fintype k] [Fintype F] [Algebra k F] in
private theorem propagate {x y z w a b : F} (h : x ≠ 0 ∨ y ≠ 0)
    (he : a*x+b*y=0) (hd : x*w=y*z) : a*z+b*w=0 := by
  rcases h with hx|hy
  · apply mul_left_cancel₀ hx
    linear_combination z*he + b*hd
  · apply mul_left_cancel₀ hy
    linear_combination w*he - a*hd

variable {a b c d : F}

private theorem other (h : Module.finrank k F ≤ 2) (hd : a*d ≠ b*c) :
    ∃ u v z w : k, (z ≠ 0 ∨ w ≠ 0) ∧ a*ι u + b*ι v + c*ι z + d*ι w = 0 := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by intro hb; exact hd (by simp [ha,hb])
    obtain ⟨v,z,w,hn,he⟩ := triple h b c d
    refine ⟨0,v,z,w,?_,by simpa using he⟩
    by_contra! hy
    simp [hy.1,hy.2,hb] at he
    simp [he,hy.1,hy.2] at hn
  obtain ⟨u,z,w,hn,he⟩ := triple h a c d
  refine ⟨u,0,z,w,?_,by simpa using he⟩
  by_contra! hy
  simp [hy.1,hy.2,ha] at he
  simp [he,hy.1,hy.2] at hn

private theorem no_row (h : Module.finrank k F ≤ 2) (hd : a*d ≠ b*c)
    (hs : ∀ u v z w : k, a*ι u + b*ι v + c*ι z + d*ι w = 0 → u*w = v*z)
    {x y : k} (hn : x ≠ 0 ∨ y ≠ 0) (he : a*ι x + b*ι y = 0) : False := by
  obtain ⟨u,v,z,w,hz,hu⟩ := other h hd
  have ht := hs u v z w hu
  have hg := hs (u+x) (v+y) z w (by
    simp only [map_add]
    linear_combination hu + he)
  have hc : x*w=y*z := by linear_combination hg - ht
  have h₁ : ι x ≠ 0 ∨ ι y ≠ 0 := by simpa using hn
  have h₂ : ι z ≠ 0 ∨ ι w ≠ 0 := by simpa using hz
  have hp := propagate h₁ he (z := ι z) (w := ι w) (by rw [← map_mul,hc,map_mul])
  have hq := propagate h₂ hp (z := ι u) (w := ι v)
    (by rw [← map_mul,mul_comm,← ht,map_mul,mul_comm])
  rw [hq, zero_add] at hu
  apply hd
  rcases h₂ with h₂|h₂
  · apply mul_left_cancel₀ h₂
    linear_combination d*hp - b*hu
  · apply mul_left_cancel₀ h₂
    linear_combination a*hu - c*hp

theorem nonsingular (h : Module.finrank k F ≤ 2) (hd : a*d ≠ b*c) :
    ∃ u v z w : k, a*ι u + b*ι v + c*ι z + d*ι w = 0 ∧ u*w ≠ v*z := by
  by_contra! hs
  obtain ⟨x,y,z,hn,he⟩ := triple h a b c
  have ht := hs x y z 0 (by simpa using he)
  rw [mul_zero,eq_comm,mul_eq_zero] at ht
  rcases ht with rfl|rfl
  · exact no_row (a := a) (b := c) (c := b) (d := d) h (by rwa [mul_comm c b])
      (fun u v z w hh => by
        rw [mul_comm v z]
        exact hs u z v w (by rw [add_right_comm _ (c*ι v)] at hh; exact hh))
      (x := x) (y := z) (by simpa using hn) (by simpa using he)
  · exact no_row h hd hs (x := x) (y := y) (by simpa using hn) (by simpa using he)

end QuadraticKernel

end TruthMines.ZetaMultiplicity
