module

public import TruthMines.MajorityLayer.Affine
public import TruthMines.MajorityLayer.Swaps
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# Five affine bits per controlled exchange

The first bit checks conservation of the binary sum. The other four
have weight three if the first output is correct and one otherwise.
-/

@[expose] public section

namespace TruthMines.MajorityLayer

open Fintype

def gadget (a x y u v : Bit) : Bits 5 :=
  ![1+x+y+u+v,1+x+u,1+x+v,1+x+u+a,x+v+a]

private lemma gadget_check : ∀ a x y u v : Bit,
    weight (gadget a x y u v) ≤ 4 ∧
    (weight (gadget a x y u v) = 4 ↔
      u = select a x y ∧ v = select a y x) := by
  decide

private lemma gadget_add (a x y u v a' x' y' u' v' : Bit) (i : Fin 5) :
    gadget (a+a') (x+x') (y+y') (u+u') (v+v') i =
      gadget a x y u v i + gadget a' x' y' u' v' i + gadget 0 0 0 0 0 i := by
  fin_cases i <;> simp [gadget] <;> grind

variable {r k n o z : ℕ}

private def block (c : Code r k) (v : GraphVars r k) (i : Fin k) : Bits 5 :=
  gadget (c i v.1.1) (v.1.2 i) (v.2.1 i) (v.2.2.1 i) (v.2.2.2 i)

/-- The last two summands are the indices of the padding ones and zeros. -/
abbrev Slots (k o z : ℕ) := (Fin k × Fin 5) ⊕ Fin o ⊕ Fin z

private def atSlot (c : Code r k) (v : GraphVars r k) : Slots k o z → Bit
  | .inl (i,j) => block c v i j
  | .inr (.inl _) => 1
  | .inr (.inr _) => 0

private def encode (c : Code r k) (e : Fin n ≃ Slots k o z) (v : GraphVars r k) : Bits n :=
  atSlot c v ∘ e

private theorem encode_affine (c : Code r k) (e : Fin n ≃ Slots k o z) :
    BinaryAffine (encode c e) := by
  intro x y
  funext i
  simp only [encode, Function.comp_apply, Pi.add_apply]
  rcases e i with ⟨j,l⟩ | (j | j)
  · simp only [atSlot, block, Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply,
      Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, map_zero]
    apply gadget_add
  · simp [atSlot, CharTwo.add_self_eq_zero]
  · simp [atSlot]

lemma weight_sum {n : ℕ} (x : Bits n) :
    weight x = ∑ i, if x i = 1 then 1 else 0 :=
  Finset.card_filter _ _

private lemma encode_sum (c : Code r k) (e : Fin n ≃ Slots k o z) (v : GraphVars r k) :
    weight (encode c e v) = (∑ i, weight (block c v i)) + o := by
  rw [weight_sum]
  have he := e.sum_comp (fun i => if atSlot c v i = 1 then (1 : ℕ) else 0)
  unfold encode
  simp only [Function.comp_apply]
  rw [he, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [atSlot]
  exact Finset.sum_congr rfl (fun i _ => (weight_sum _).symm)

private lemma block_eq (c : Code r k) (v : GraphVars r k) :
    (∀ i, weight (block c v i) = 4) ↔ valid c v := by
  simp only [block, (gadget_check _ _ _ _ _).2, valid, swaps, Prod.ext_iff, funext_iff,
    forall_and]

private lemma encode_le (c : Code r k) (e : Fin n ≃ Slots k o z) (v : GraphVars r k) :
    weight (encode c e v) ≤ 4 * k + o := by
  rw [encode_sum]
  have he (i : Fin k) : weight (block c v i) ≤ 4 := (gadget_check _ _ _ _ _).1
  exact Nat.add_le_add_right (by
    simpa [mul_comm] using (Finset.sum_le_card_nsmul Finset.univ _ 4 (fun i _ => he i))) _

private theorem encode_eq (c : Code r k) (e : Fin n ≃ Slots k o z) (v : GraphVars r k) :
    weight (encode c e v) = 4 * k + o ↔ valid c v := by
  rw [encode_sum, Nat.add_right_cancel_iff, ← block_eq]
  have h : (∑ _i : Fin k, (4 : ℕ)) = 4 * k := by simp [mul_comm]
  rw [← h]
  constructor
  · intro he i
    have hu (j : Fin k) : weight (block c v j) ≤ 4 := (gadget_check _ _ _ _ _).1
    by_contra hn
    exact (ne_of_lt (Finset.sum_lt_sum (fun j _ => hu j)
      ⟨i,Finset.mem_univ _,lt_of_le_of_ne (hu i) hn⟩)) he
  · intro he
    exact Finset.sum_congr rfl (fun i _ => he i)

theorem encoding_exists (c : Code r k) {w n : ℕ} (hw : 4 * k ≤ w) (hn : w + k ≤ n) :
    ∃ u : GraphVars r k → Bits n, BinaryAffine u ∧
      (∀ v, weight (u v) ≤ w) ∧ (∀ v, weight (u v) = w ↔ valid c v) := by
  have hcard : card (Fin n) = card (Slots k (w-4*k) (n-w-k)) := by
    simp only [Slots, card_sum, card_prod, card_fin]
    omega
  let e := Fintype.equivOfCardEq hcard
  have he : 4*k+(w-4*k) = w := by omega
  exact ⟨encode c e,encode_affine _ _,fun v => (encode_le c e v).trans_eq he,
    fun v => by simpa only [he] using encode_eq c e v⟩

end TruthMines.MajorityLayer
