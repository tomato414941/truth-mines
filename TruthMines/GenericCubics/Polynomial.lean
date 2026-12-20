module

public import TruthMines.GenericCubics.Near

/-! Third differences of the cubic and the symmetric polar form, over an arbitrary period. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

variable {L : ℕ}

def Form.modEval (Q : Form) (p : ModVec W L) : ZMod L :=
  (∑ i, ∑ j, ∑ k, (Q.top i j k : ZMod L) * p i * p j * p k) +
    (∑ i, ∑ j, (Q.quad i j : ZMod L) * p i * p j) + (∑ i, (Q.lin i : ZMod L) * p i) + Q.c

lemma Form.eval_reduce (Q : Form) (p : Vec W) :
    Q.modEval (reduce L p) = (Q.eval p : ZMod L) := by
  simp only [modEval,eval,reduce,Int.cast_add,Int.cast_sum,Int.cast_mul]

section Difference

variable {R : Type} [CommRing R]

def third (a b z : W → R) (F : (W → R) → R) : R :=
  (F (z+a+b) - F (z+b) - (F (z+a) - F z)) - (F (a+b) - F b - (F a - F 0))

lemma third_add (a b z : W → R) (F G : (W → R) → R) :
    third a b z (fun x ↦ F x + G x) = third a b z F + third a b z G := by
  unfold third; ring

lemma third_sum (a b z : W → R) (F : W → (W → R) → R) :
    third a b z (fun x ↦ ∑ i, F i x) = ∑ i, third a b z (F i) := by
  simp only [third,sum_sub_distrib]

lemma third_const (a b z : W → R) (c : R) : third a b z (fun _ ↦ c) = 0 := by
  simp [third]

lemma third_linear (a b z : W → R) (c : R) (i : W) :
    third a b z (fun x ↦ c * x i) = 0 := by
  simp only [third,Pi.add_apply,Pi.zero_apply]
  ring

lemma third_quad (a b z : W → R) (c : R) (i j : W) :
    third a b z (fun x ↦ c * x i * x j) = 0 := by
  simp only [third,Pi.add_apply,Pi.zero_apply]
  ring

lemma third_top (a b z : W → R) (c : R) (i j k : W) :
    third a b z (fun x ↦ c * x i * x j * x k) =
    c * a i * b j * z k + c * a i * b k * z j +
    c * a j * b i * z k + c * a k * b i * z j +
    c * a j * b k * z i + c * a k * b j * z i := by
  simp only [third,Pi.add_apply,Pi.zero_apply]
  ring

end Difference

lemma Form.third_polar (Q : Form) (a b z : ModVec W L) :
    third a b z Q.modEval =
      ∑ i, ∑ j, ∑ k, (Q.polar i j k : ZMod L) * a i * b j * z k := by
  unfold modEval
  simp only [third_add,third_sum,third_const,third_linear,third_quad,third_top,
    sum_const_zero,add_zero,polar,Int.cast_add,add_mul,sum_add_distrib]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · congr 1
          exact sum_congr rfl fun _ _ ↦ sum_comm
        rw [sum_comm]
      conv_lhs => arg 2; ext; rw [sum_comm]
      rw [sum_comm]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_comm
  rw [sum_comm]
  conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm]

end TruthMines.GenericCubics
