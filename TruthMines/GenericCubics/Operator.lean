module

public import TruthMines.GenericCubics.Height

/-! Bounds on the mixed matrix in each orientation and on integral dot products. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open Matrix

variable {α β : Type} [Fintype α] [Fintype β]

lemma dot_bound (x y : Vec α) :
    (x ⬝ᵥ y).natAbs ≤ Fintype.card α * (height x * height y) := by
  apply sum_abs_le
  intro i
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (coord x i) (coord y i)

lemma dot_lower [Nonempty α] (x : Vec α) : height x ^ 2 ≤ (x ⬝ᵥ x).natAbs := by
  obtain ⟨i,hi⟩ := max_coord x
  rw [hi]
  apply Int.ofNat_le.mp
  rw [Nat.cast_pow,Int.natAbs_sq,sq]
  exact (single_le_sum (f := fun i ↦ x i * x i) (fun _ _ ↦ mul_self_nonneg _)
    (mem_univ i)).trans Int.le_natAbs

def Form.polarMax (Q : Form) :=
  height (fun a : I × J × W ↦ Q.polar (.inl a.1) (.inr a.2.1) a.2.2)

def Form.op (Q : Form) := 28 * (10 * Q.polarMax)

lemma Form.mixed_entry (Q : Form) (h : Vec I) (k : W) (j : J) :
    (Q.mixed h k j).natAbs ≤ 10 * Q.polarMax * height h := by
  rw [mul_assoc]
  change (∑ i : I, Q.polar (.inl i) (.inr j) k * h i).natAbs ≤
    Fintype.card I * (Q.polarMax * height h)
  apply sum_abs_le
  intro i
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (coord (fun a : I × J × W ↦
    Q.polar (.inl a.1) (.inr a.2.1) a.2.2) (i,j,k)) (coord h i)

lemma Form.op_bound (Q : Form) (h : Vec I) (A : Matrix α β ℤ)
    (hn : Fintype.card β ≤ 28)
    (he : ∀ i j, (A i j).natAbs ≤ 10 * Q.polarMax * height h) (x : Vec β) :
    height (A *ᵥ x) ≤ Q.op * height h * height x := by
  apply height_le
  intro i
  calc
    _ ≤ Fintype.card β * (height (A i) * height x) := dot_bound _ _
    _ ≤ 28 * (10 * Q.polarMax * height h * height x) :=
      Nat.mul_le_mul hn (Nat.mul_le_mul_right _ (height_le (he i)))
    _ = _ := by unfold op; ring

lemma Form.upper (Q : Form) (h : Vec I) (u : Vec J) :
    height (Q.mixed h *ᵥ u) ≤ Q.op * height h * height u :=
  Q.op_bound h _ (by decide) (Q.mixed_entry h) u

lemma Form.upper_transpose (Q : Form) (h : Vec I) (w : Vec W) :
    height ((Q.mixed h)ᵀ *ᵥ w) ≤ Q.op * height h * height w :=
  Q.op_bound h _ (by decide) (fun i j ↦ Q.mixed_entry h j i) w

lemma height_div {x : Vec α} {H R : ℕ} (hH : 0 < H) (hx : height x ≤ R * H) :
    height (fun i ↦ x i / (H:ℤ)) ≤ R := by
  apply height_le
  intro i
  have hp : (0:ℤ) < H := by exact_mod_cast hH
  have hh : (x i).natAbs ≤ R*H := (coord x i).trans hx
  have he : x i ≤ (R:ℤ)*H := by rw [← Nat.cast_mul]; omega
  have hf : -(R:ℤ)*H ≤ x i := by rw [neg_mul,← Nat.cast_mul]; omega
  have := Int.ediv_le_of_le_mul hp he
  have := Int.le_ediv_of_mul_le hp hf
  omega

lemma height_smul (a : ℤ) (x : Vec α) : height (a • x) ≤ a.natAbs * height x := by
  apply height_le
  intro i
  rw [Pi.smul_apply,smul_eq_mul,Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ (coord _ _)

end TruthMines.GenericCubics
