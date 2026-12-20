module

public import TruthMines.GenericCubics.Polynomial
public import TruthMines.GenericCubics.Variation
public import TruthMines.SevenQuadratics.Residues
public import TruthMines.SevenQuadratics.Differences

/-! Cancellation in one coordinate at a rational frequency, and a one-dimensional summation by parts. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open SevenQuadratics (residue telescope interval card_interval wave wave_apply)

variable {X q : ℕ} {δ : ℝ} {f : ℤ → ℂ}

def Cancels (X : ℕ) (f : ℤ → ℂ) (δ : ℝ) :=
  ∀ (q : ℕ) [NeZero q] (t : ℤ) (v : ZMod q), ‖residue X f t v‖ ≤ δ * X

def line (Q : Form) (p : Vec W) (i : W) (x : ℤ) := Q.eval (Function.update p i x)

variable [NeZero q]

lemma rational_line (Q : Form) (p : Vec W) (i : W) (r : ZMod q) (x : ℤ) :
    wave r (line Q p i x) =
    ZMod.stdAddChar (r * Q.modEval (Function.update (reduce q p) i (x:ZMod q))) := by
  have he : reduce q (Function.update p i x) = Function.update (reduce q p) i (x:ZMod q) := by
    funext j
    by_cases hj : j = i <;> simp [reduce,hj]
  rw [← he,Form.eval_reduce,wave_apply,line]

lemma Cancels.rational (hf : Cancels X f δ) (Q : Form) (p : Vec W)
    (i : W) (r : ZMod q) (t : ℤ) :
    ‖∑ x ∈ interval X, if t ≤ x then f x * wave r (line Q p i x) else 0‖ ≤
      (q:ℝ) * (δ * X) := by
  let ψ := fun v : ZMod q ↦ ZMod.stdAddChar (r * Q.modEval (Function.update (reduce q p) i v))
  have he : ∑ x ∈ interval X, (if t ≤ x then f x * wave r (line Q p i x) else 0) =
      ∑ v : ZMod q, residue X f t v * ψ v := by
    unfold residue
    simp_rw [sum_mul]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [rational_line]
    simp only [ψ,ite_mul,zero_mul,ite_and]
    by_cases ht : t ≤ x <;> simp [ht]
  rw [he]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _v : ZMod q, δ * X := by
      exact sum_le_sum fun v _ ↦ by
        rw [norm_mul,show ‖ψ v‖ = 1 from AddChar.norm_apply _ _,mul_one]
        exact hf q t v
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ,ZMod.card]

lemma line_expansion (X : ℕ) (g F : ℤ → ℂ) :
    ∑ x ∈ interval X, g x * F x =
    (∑ x ∈ interval X, if (0:ℤ) ≤ x then g x else 0) * F 0 +
      ∑ a ∈ range X, (∑ x ∈ interval X, if (a:ℤ)+1 ≤ x then g x else 0) *
        (F (a+1) - F a) := by
  simp only [sum_mul]
  rw [sum_comm (s := range X),← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  have h0 : 0 ≤ x := by have := mem_Icc.mp hx; omega
  have he : F x = F 0 + ∑ a ∈ range X, if (a:ℤ)+1 ≤ x then F (a+1) - F a else 0 := by
    rw [telescope F hx]; ring
  conv_lhs => rhs; rw [he]
  simp only [h0,↓reduceIte,mul_add,mul_sum,ite_mul,mul_ite,mul_zero,zero_mul]

lemma line_bound {C D : ℝ} (hc : 0 ≤ C) (hX : 0 < X) (g F : ℤ → ℂ)
    (hg : ∀ t : ℤ, ‖∑ x ∈ interval X, if t ≤ x then g x else 0‖ ≤ C)
    (hf : ‖F 0‖ = 1) (hd : ∀ a ∈ range X, ‖F (a+1) - F a‖ ≤ D / X) :
    ‖∑ x ∈ interval X, g x * F x‖ ≤ C * (1+D) := by
  rw [line_expansion]
  apply (norm_add_le _ _).trans
  rw [norm_mul,hf,mul_one]
  calc
    _ ≤ C + ∑ _ ∈ range X, C * (D / X) := by
      apply add_le_add (hg _)
      apply (norm_sum_le _ _).trans
      exact sum_le_sum fun a ha ↦ by
        rw [norm_mul]
        exact mul_le_mul (hg _) (hd _ ha) (norm_nonneg _) hc
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_range,mul_add C 1,mul_one]
      congr 1
      field_simp

end TruthMines.GenericCubics
