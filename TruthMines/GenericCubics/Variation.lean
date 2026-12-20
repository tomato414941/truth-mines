module

public import TruthMines.GenericCubics.Block

/-! A polynomial Lipschitz bound controlling both aliasing and variation on a single coordinate. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

variable {X : ℕ} {p q : Vec W}

def Form.topSize (Q : Form) := height (fun a : W × W × W ↦ Q.top a.1 a.2.1 a.2.2)
def Form.quadSize (Q : Form) := height (fun a : W × W ↦ Q.quad a.1 a.2)

def Form.lip (Q : Form) :=
  28 * (28 * (28 * (3*Q.topSize))) + 28 * (28 * (2*Q.quadSize)) + 28 * height Q.lin

lemma quad_variation (hp : height p ≤ X) (hq : height q ≤ X) (i j : W) :
    (p i * p j - q i * q j).natAbs ≤ 2 * X * height (p-q) := by
  rw [show p i * p j - q i * q j = (p i - q i)*p j + q i*(p j - q j) by ring]
  apply (Int.natAbs_add_le _ _).trans
  rw [Int.natAbs_mul,Int.natAbs_mul]
  exact (Nat.add_le_add (Nat.mul_le_mul (coord (p-q) i) ((coord p j).trans hp))
    (Nat.mul_le_mul ((coord q i).trans hq) (coord (p-q) j))).trans (le_of_eq (by ring))

lemma top_variation (hp : height p ≤ X) (hq : height q ≤ X) (i j k : W) :
    (p i * p j * p k - q i * q j * q k).natAbs ≤ 3 * X^2 * height (p-q) := by
  rw [show p i * p j * p k - q i * q j * q k =
    (p i * p j - q i * q j) * p k + (q i * q j) * (p k - q k) by ring]
  apply (Int.natAbs_add_le _ _).trans
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul]
  exact (Nat.add_le_add (Nat.mul_le_mul (quad_variation hp hq i j) ((coord p k).trans hp))
    (Nat.mul_le_mul (Nat.mul_le_mul ((coord q i).trans hq) ((coord q j).trans hq))
      (coord (p-q) k))).trans (le_of_eq (by ring))

lemma Form.variation (Q : Form) (hX : 0 < X) (hp : height p ≤ X) (hq : height q ≤ X) :
    (Q.eval p - Q.eval q).natAbs ≤ Q.lip * X^2 * height (p-q) := by
  unfold eval lip
  rw [add_sub_add_right_eq_sub,add_sub_add_comm,add_sub_add_comm]
  simp only [← sum_sub_distrib,add_mul,mul_assoc]
  simp only [show 28 = Fintype.card W by rfl]
  apply (Int.natAbs_add_le _ _).trans
  apply Nat.add_le_add
  · apply (Int.natAbs_add_le _ _).trans
    apply Nat.add_le_add
    · apply sum_abs_le (α := W)
      intro i
      apply sum_abs_le (α := W)
      intro j
      apply sum_abs_le (α := W)
      intro k
      rw [← mul_sub,Int.natAbs_mul]
      rw [← mul_assoc (p i),← mul_assoc (q i)]
      apply (Nat.mul_le_mul (coord (fun a : W × W × W ↦ Q.top a.1 a.2.1 a.2.2) (i,j,k))
        (top_variation hp hq i j k)).trans
      unfold topSize
      exact le_of_eq (by ring)
    · apply sum_abs_le (α := W)
      intro i
      apply sum_abs_le (α := W)
      intro j
      rw [← mul_sub,Int.natAbs_mul]
      apply (Nat.mul_le_mul (coord (fun a : W × W ↦ Q.quad a.1 a.2) (i,j))
        (quad_variation hp hq i j)).trans
      apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) X))))
      exact le_of_eq (by unfold quadSize; ring)
  · apply sum_abs_le (α := W)
    intro i
    rw [← mul_sub,Int.natAbs_mul]
    exact Nat.mul_le_mul (coord _ i) ((coord (p-q) i).trans
      (Nat.le_mul_of_pos_left _ (pow_pos hX _)))

lemma Form.diameter (Q : Form) (hX : 0 < X) (hp : p ∈ block W X) (hq : q ∈ block W X) :
    (Q.eval p - Q.eval q).natAbs ≤ Q.lip * X^3 := by
  apply (Q.variation hX (block_height hp) (block_height hq)).trans
  rw [show Q.lip * X^3 = Q.lip * X^2 * X by ring]
  exact Nat.mul_le_mul_left _ (block_sub hp hq)

lemma update_height (hp : p ∈ block W X) (i : W) {a : ℕ} (ha : a ≤ X) :
    height (Function.update p i (a:ℤ)) ≤ X := by
  apply height_le
  intro j
  by_cases he : j = i
  · rw [he,Function.update_self,Int.natAbs_natCast]; exact ha
  rw [Function.update_of_ne he]
  exact (coord _ j).trans (block_height hp)

lemma Form.step (Q : Form) (hp : p ∈ block W X) (i : W) {a : ℕ} (ha : a ∈ range X) :
    (Q.eval (Function.update p i ((a:ℤ)+1)) -
      Q.eval (Function.update p i (a:ℤ))).natAbs ≤ Q.lip * X^2 := by
  have hh := mem_range.mp ha
  rw [← Nat.cast_succ]
  apply (Q.variation (Nat.zero_lt_of_lt hh) (update_height hp i hh)
    (update_height hp i hh.le)).trans
  apply mul_le_of_le_one_right (Nat.zero_le _)
  apply height_le
  intro j
  rw [Pi.sub_apply]
  by_cases he : j = i
  · simp [he]
  simp [Function.update_of_ne he]

end TruthMines.GenericCubics
