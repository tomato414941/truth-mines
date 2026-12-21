module

public import TruthMines.ModularCorrelation.Identity

/-!
# Splitting the cube into full blocks and a remainder
-/

@[expose] public section

noncomputable section

namespace TruthMines.ModularCorrelation

open Finset

variable {k L r n m : ℕ}

abbrev Layout (k L r n : ℕ) := ((Fin k × Fin L) ⊕ Fin r) ≃ Fin n

open scoped Classical

def pack (e : Layout k L r n) (A : Blocks k L) (B : Word r) : Word n :=
  univ.filter fun i => Sum.elim (fun p => p.2 ∈ A p.1) (fun j => j ∈ B) (e.symm i)

@[simp] lemma pack_left (e : Layout k L r n) (A : Blocks k L) (B : Word r)
    (j : Fin k) (h : Fin L) :
    e (.inl (j,h)) ∈ pack e A B ↔ h ∈ A j := by simp [pack]

@[simp] lemma pack_right (e : Layout k L r n) (A : Blocks k L) (B : Word r) (i : Fin r) :
    e (.inr i) ∈ pack e A B ↔ i ∈ B := by simp [pack]

lemma pack_bij (e : Layout k L r n) (he : k * L + r = n) :
    Function.Bijective (fun z : Word r × Blocks k L => pack e z.2 z.1) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨B,A⟩ ⟨B',A'⟩ h
    change pack e A B = pack e A' B' at h
    apply Prod.ext
    · change B = B'
      ext i
      rw [←pack_right e A B i,h,pack_right]
    · change A = A'
      funext j
      ext i
      rw [←pack_left e A B j i,h,pack_left]
  · rw [Fintype.card_prod,Fintype.card_fun]
    simp only [Word,Fintype.card_finset,Fintype.card_fin,← pow_mul,← pow_add]
    congr 1
    rw [Nat.mul_comm,Nat.add_comm,he]

lemma pack_card (e : Layout k L r n) (A : Blocks k L) (B : Word r) :
    (pack e A B).card = (∑ i, (A i).card) + B.card := by
  let f (i : Fin n) : ℕ := if i ∈ pack e A B then 1 else 0
  have hf : (pack e A B).card = ∑ i, f i := by
    simp [f]
  rw [hf, ← Equiv.sum_comp e f, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [f]

lemma pack_weight (m : ℕ) (e : Layout k L r n) (A : Blocks k L) (B : Word r) :
    ((pack e A B).card : ZMod m) = weightMod m A + B.card := by
  rw [pack_card,Nat.cast_add,Nat.cast_sum]
  rfl


end TruthMines.ModularCorrelation
