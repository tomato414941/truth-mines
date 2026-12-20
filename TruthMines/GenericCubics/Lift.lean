module

public import TruthMines.GenericCubics.Near

/-! The two lifted approximation sets annihilate one another over the integers and modulo every auxiliary modulus. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open Matrix

variable {α β : Type} [Fintype α] [Fintype β] {X T L r : ℕ}

lemma exact_pair (p : Period X T L) (ha : Fintype.card α ≤ 28) (hb : Fintype.card β ≤ 28)
    {k : ZMod L} {A : Matrix α β ℤ} {x b : Vec β} {w z : Vec α}
    (hx : height x ≤ X) (hw : height w ≤ X)
    (hz : height (errorVec k A x z) ≤ 4*T)
    (hc : height (errorVec k Aᵀ w b) ≤ 4*T) :
    x ⬝ᵥ b = z ⬝ᵥ w := by
  have he : (L:ℤ) * (x ⬝ᵥ b - z ⬝ᵥ w) =
      w ⬝ᵥ (errorVec k A x z) - x ⬝ᵥ (errorVec k Aᵀ w b) := by
    simp only [errorVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,mulVec_transpose,
      dotProduct_mulVec]
    rw [dotProduct_comm x (w ᵥ* A),dotProduct_comm z w]
    ring
  have ht : L * (x ⬝ᵥ b - z ⬝ᵥ w).natAbs < L := by
    rw [← Int.natAbs_natCast L,← Int.natAbs_mul,he,Int.natAbs_natCast,sub_eq_add_neg]
    apply lt_of_le_of_lt (Int.natAbs_add_le _ _)
    rw [Int.natAbs_neg]
    apply lt_of_le_of_lt (Nat.add_le_add
      ((dot_bound _ _).trans (Nat.mul_le_mul ha (Nat.mul_le_mul hw hz)))
      ((dot_bound _ _).trans (Nat.mul_le_mul hb (Nat.mul_le_mul hx hc))))
    rw [p.eq]
    have := Nat.mul_pos p.t p.x
    nlinarith
  by_contra hn
  exact ht.not_ge (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr (sub_ne_zero.mpr hn)))

def joint (r : ℕ) (x : Vec β) (z : Vec α) : ModVec (β ⊕ α) r :=
  Sum.elim (reduce r x) (reduce r z)

def turn (f : ModVec (α ⊕ β) r) : ModVec (β ⊕ α) r :=
  Sum.elim (fun i ↦ f (.inr i)) (fun j ↦ -f (.inl j))

omit [Fintype α] [Fintype β] in
lemma turn_inj : Function.Injective (turn (α := α) (β := β) (r := r)) := by
  intro f g he
  funext i
  cases i with
  | inl a => exact neg_injective (congrFun he (.inr a))
  | inr b => exact congrFun he (.inl b)

lemma joint_pair {x b : Vec β} {w z : Vec α} (e : x ⬝ᵥ b = z ⬝ᵥ w) (r : ℕ) :
    joint r x z ⬝ᵥ turn (joint r w b) = 0 := by
  rw [dotProduct,Fintype.sum_sum_type]
  change reduce r x ⬝ᵥ reduce r b + reduce r z ⬝ᵥ (-reduce r w) = 0
  rw [dotProduct_neg,reduce_dot,reduce_dot,e,add_neg_cancel]

variable [DecidableEq α] [DecidableEq β]

lemma lift_sizes (p : Period X T L) (ha : Fintype.card α ≤ 28) (hb : Fintype.card β ≤ 28)
    (k : ZMod L) (A : Matrix α β ℤ) (r : ℕ) [NeZero r]
    (z : Vec β → Vec α) (b : Vec α → Vec β)
    (hz : ∀ x ∈ near k A X T, height (errorVec k A x (z x)) ≤ 4*T)
    (hc : ∀ w ∈ near k Aᵀ X T, height (errorVec k Aᵀ w (b w)) ≤ 4*T) :
    #((near k A X T).image (fun x ↦ joint r x (z x))) ≤ r^Fintype.card β ∨
    #((near k Aᵀ X T).image (fun w ↦ joint r w (b w))) ≤ r^Fintype.card α := by
  let s := (near k A X T).image (fun x ↦ joint r x (z x))
  let t := (near k Aᵀ X T).image (fun w ↦ joint r w (b w))
  have hh : #s * #(t.image turn) ≤ r^Fintype.card (β ⊕ α) := by
    apply orthogonal_card
    intro u hu v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv'
    apply joint_pair
    exact exact_pair p ha hb (mem_cube.mp (mem_filter.mp hx).1) (mem_cube.mp (mem_filter.mp hw).1)
      (hz _ hx) (hc _ hw)
  rw [card_image_of_injective _ turn_inj,Fintype.card_sum,pow_add] at hh
  by_contra! h
  exact hh.not_gt (Nat.mul_lt_mul_of_lt_of_lt h.1 h.2)

end TruthMines.GenericCubics
