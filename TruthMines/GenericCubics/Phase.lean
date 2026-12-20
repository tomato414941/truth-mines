module

public import TruthMines.GenericCubics.Polynomial

/-! The phase after two mixed differences is a character with the full rectangular frequency. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open Matrix ZMod
open SevenQuadratics (char_sub wave wave_apply)
open scoped ComplexConjugate

variable {L : ℕ}

def joinVec {R : Type} (x : I → R) (y : J → R) : W → R := Sum.elim x y

lemma joinVec_add {R : Type} [Add R] (x z : I → R) (y u : J → R) :
    joinVec (x+z) (y+u) = joinVec x y + joinVec z u := by
  funext i; cases i <;> rfl

lemma joinVec_reduce (L : ℕ) (x : Vec I) (y : Vec J) :
    joinVec (reduce L x) (reduce L y) = reduce L (joinVec x y) := by
  funext i; cases i <;> rfl

lemma Form.third_mixed (Q : Form) (h : Vec I) (u : ModVec J L) (z : ModVec W L) :
    third (joinVec (reduce L h) 0) (joinVec 0 u) z Q.modEval =
      z ⬝ᵥ modMat L (Q.mixed h) *ᵥ u := by
  rw [third_polar,Fintype.sum_sum_type]
  simp only [joinVec,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,mul_zero,zero_mul,sum_const_zero,add_zero]
  conv_lhs =>
    arg 2; ext
    rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,mul_zero,zero_mul,sum_const_zero,zero_add]
  conv_lhs =>
    arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  simp only [dotProduct,mulVec,modMat,Matrix.map_apply,Int.coe_castRingHom,
    mixed,of_apply,Int.cast_sum,Int.cast_mul,sum_mul,mul_sum,reduce]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

variable [NeZero L]

def phase (Q : Form) (k : ZMod L) (x : ModVec I L) (y : ModVec J L) :=
  stdAddChar (k * Q.modEval (joinVec x y))

lemma phase_reduce (Q : Form) (k : ZMod L) (x : Vec I) (y : Vec J) :
    phase Q k (reduce L x) (reduce L y) = wave k (Q.eval (joinVec x y)) := by
  rw [phase,joinVec_reduce,Form.eval_reduce,wave_apply]

def diffPhase (Q : Form) (k : ZMod L) (h : Vec I) (x : ModVec I L) (y : ModVec J L) :=
  phase Q k (x+reduce L h) y * conj (phase Q k x y)

lemma mixed_phase (Q : Form) (k : ZMod L) (h : Vec I) (u : ModVec J L) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (x : ModVec I L) (y : ModVec J L),
      diffPhase Q k h x (y+u) * conj (diffPhase Q k h x y) =
      c * stdAddChar (joinVec x y ⬝ᵥ signal k (Q.mixed h) u) := by
  let a := joinVec (reduce L h) 0
  let b := joinVec 0 u
  let F : ModVec W L → ZMod L := Q.modEval
  refine ⟨stdAddChar (k * (F (a+b) - F b - (F a - F 0))),AddChar.norm_apply _ _,?_⟩
  intro x y
  have hh := Q.third_mixed h u (joinVec x y)
  have he : joinVec x y + a = joinVec (x + reduce L h) y := by
    unfold a; rw [← joinVec_add,add_zero]
  have hf (w) : joinVec w y + b = joinVec w (y+u) := by
    unfold b; rw [← joinVec_add,add_zero]
  unfold third at hh
  unfold a at he
  unfold b at hf
  rw [he,hf,hf] at hh
  simp only [diffPhase,phase,← char_sub,← AddChar.map_add_eq_mul,signal,
    dotProduct_smul,smul_eq_mul,← hh]
  congr 1
  unfold F a b
  ring

end TruthMines.GenericCubics
