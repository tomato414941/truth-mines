module

public import TruthMines.GenericCubics.Block

/-! Compact Fourier support on the full product group. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open ZMod

variable {α : Type} [Fintype α] {L R S : ℕ}

lemma Short.neg {v : ModVec α L} (hv : Short R v) : Short R (-v) := by
  obtain ⟨x,hx,rfl⟩ := hv
  refine ⟨-x,height_le fun i ↦ ?_,?_⟩
  · rw [Pi.neg_apply,Int.natAbs_neg]; exact (coord _ _).trans hx
  · ext; simp [reduce]

lemma Short.add {u v : ModVec α L} (hu : Short R u) (hv : Short S v) : Short (R+S) (u+v) := by
  obtain ⟨x,hx,rfl⟩ := hu
  obtain ⟨y,hy,rfl⟩ := hv
  exact ⟨x+y,(height_add x y).trans (Nat.add_le_add hx hy),reduce_add _ _ _⟩

variable [NeZero L]

inductive Limited (R : ℕ) : (ModVec α L → ℂ) → Prop
  | atom (v : ModVec α L) (hv : Short R v) : Limited R (fun y ↦ stdAddChar (y ⬝ᵥ v))
  | zero : Limited R (fun _ ↦ 0)
  | add {f g} (hf : Limited R f) (hg : Limited R g) : Limited R (fun y ↦ f y + g y)
  | scale {f} (a : ℂ) (hf : Limited R f) : Limited R (fun y ↦ a * f y)

variable {f g : ModVec α L → ℂ}

lemma Limited.sum {β : Type} (s : Finset β) (f : β → ModVec α L → ℂ)
    (hf : ∀ i ∈ s, Limited R (f i)) : Limited R (fun y ↦ ∑ i ∈ s, f i y) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .zero
  | insert i s hi ih =>
    simp_rw [sum_insert hi]
    exact (hf _ (mem_insert_self _ _)).add (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

lemma Limited.translate (hf : Limited R f) (z : ModVec α L) :
    Limited R (fun y ↦ f (y+z)) := by
  induction hf with
  | atom v hv =>
    simp_rw [add_dotProduct,AddChar.map_add_eq_mul,mul_comm _ (stdAddChar (z ⬝ᵥ v))]
    exact (Limited.atom v hv).scale _
  | zero => exact .zero
  | add _ _ h1 h2 => exact h1.add h2
  | scale a _ h => exact h.scale a

lemma Limited.modulate (hf : Limited R f) (v : ModVec α L) (hv : Short S v) :
    Limited (R+S) (fun y ↦ f y * stdAddChar (y ⬝ᵥ v)) := by
  induction hf with
  | atom w hw =>
    simp_rw [← AddChar.map_add_eq_mul,← dotProduct_add]
    exact .atom _ (hw.add hv)
  | zero => simp only [zero_mul]; exact .zero
  | add _ _ h1 h2 => simp_rw [add_mul]; exact h1.add h2
  | scale a _ h => simp_rw [mul_assoc]; exact h.scale a

lemma Limited.mul (hf : Limited R f) (hg : Limited S g) :
    Limited (R+S) (fun y ↦ f y * g y) := by
  induction hg with
  | atom v hv => exact hf.modulate _ hv
  | zero => simp only [mul_zero]; exact .zero
  | add _ _ h1 h2 => simp_rw [mul_add]; exact h1.add h2
  | scale a _ h => simp_rw [mul_left_comm _ a]; exact h.scale a

lemma Limited.vanish [DecidableEq α] (hf : Limited R f) {v : ModVec α L} (hv : ¬Short R v) :
    ∑ y, f y * stdAddChar (y ⬝ᵥ v) = 0 := by
  induction hf with
  | atom w hw =>
    have hh : w+v ≠ 0 := by
      intro he
      apply hv
      rw [eq_neg_of_add_eq_zero_right he]
      exact hw.neg
    simp only [← AddChar.map_add_eq_mul,← dotProduct_add,vector_ortho,ite_eq_right hh]
  | zero => simp
  | add _ _ h1 h2 => simp only [add_mul,sum_add_distrib,h1,h2,add_zero]
  | scale a _ h => simp only [mul_assoc,← mul_sum,h,mul_zero]

end TruthMines.GenericCubics
