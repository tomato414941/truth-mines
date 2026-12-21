module

public import TruthMines.MajorityLayer.Encoding
public import TruthMines.TorusPolynomialBounds.Defs

/-!
# Coordinate averaging on a Hamming layer

The graph encodings of individual points need only have the right marginal
law. There is no independence assumption.
-/

@[expose] public section

namespace TruthMines.MajorityLayer

open Fintype
open TruthMines.TorusPolynomialBounds (Cube hammingWeight onesFinset exists_perm_of_hammingWeight_eq)

variable {n w : ℕ}

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

lemma weight_perm (p : Perm n) (x : Bits n) : weight (x ∘ p) = weight x := by
  rw [weight_sum, weight_sum]
  exact Equiv.sum_comp p (fun i => if x i = 1 then (1 : ℕ) else 0)

private def asBool (x : Bits n) : Cube n := fun i => decide (x i = 1)

private lemma asBool_weight (x : Bits n) : hammingWeight (asBool x) = weight x := by
  simp only [hammingWeight, onesFinset, asBool, decide_eq_true_eq, weight]

lemma layer_transitive {x y : Bits n} (h : weight x = weight y) :
    ∃ p : Perm n, y ∘ p = x := by
  obtain ⟨p,hp⟩ := exists_perm_of_hammingWeight_eq
    ((asBool_weight x).trans (h.trans (asBool_weight y).symm))
  refine ⟨p,?_⟩
  funext i
  have he : decide (y (p i) = 1) = decide (x i = 1) := congrFun hp i
  rcases bit_cases (y (p i)) with hy | hy <;> rcases bit_cases (x i) with hx | hx <;>
    simp [hx,hy] at he ⊢

lemma layer_mem (x : Bits n) : x ∈ layer n w ↔ weight x = w := by
  simp [layer]

private lemma perm_sum (g : Bits n → ℕ) (p : Perm n) :
    (∑ y ∈ layer n w, g (y ∘ p)) = ∑ y ∈ layer n w, g y := by
  refine Finset.sum_bij' (fun y _ => y ∘ p) (fun y _ => y ∘ p.symm)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro y hy
    simpa only [layer_mem, weight_perm] using hy
  · intro y hy
    simpa only [layer_mem, weight_perm] using hy
  · intro y _
    funext i
    simp
  · intro y _
    funext i
    simp

private lemma same_orbit (g : Bits n → ℕ) {x y : Bits n} (h : weight x = weight y) :
    (∑ p : Perm n, g (x ∘ p)) = ∑ p : Perm n, g (y ∘ p) := by
  obtain ⟨q,rfl⟩ := layer_transitive h
  exact Equiv.sum_comp (Equiv.mulLeft q) (fun p : Perm n => g (y ∘ p))

private lemma orbit (g : Bits n → ℕ) {x : Bits n} (hx : weight x = w) :
    (layer n w).card * ∑ p : Perm n, g (x ∘ p) =
      card (Perm n) * ∑ y ∈ layer n w, g y := by
  calc
    _ = ∑ _y ∈ layer n w, ∑ p : Perm n, g (x ∘ p) := by
      rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ y ∈ layer n w, ∑ p : Perm n, g (y ∘ p) :=
      Finset.sum_congr rfl fun y hy => same_orbit g (hx.trans ((layer_mem y).mp hy).symm)
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [perm_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul]

theorem average_layer {D : Type} [Fintype D] [Nonempty D]
    (e : D → Bits n) (he : ∀ i, weight (e i) = w)
    (g : Bits n → ℕ) {b s : ℕ} (h : ∀ p : Perm n, (∑ i, g (e i ∘ p)) * b ≤ s * card D) :
    (∑ y ∈ layer n w, g y) * b ≤ s * (layer n w).card := by
  have ht : (layer n w).card * (∑ p : Perm n, ∑ i : D, g (e i ∘ p)) =
      card D * (card (Perm n) * ∑ y ∈ layer n w, g y) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul] using
      (show (∑ i : D, (layer n w).card * ∑ p : Perm n, g (e i ∘ p)) =
          ∑ _ : D, card (Perm n) * ∑ y ∈ layer n w, g y from
        Finset.sum_congr rfl (fun i _ => orbit g (he i)))
  have hu : (∑ p : Perm n, ∑ i : D, g (e i ∘ p)) * b ≤ card (Perm n) * (s * card D) := by
    rw [Finset.sum_mul]
    simpa only [Finset.card_univ, smul_eq_mul] using
      Finset.sum_le_card_nsmul Finset.univ _ _ (fun p _ => h p)
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos (card_pos (α := D)) (card_pos (α := Perm n)))
  calc
    _ = card D * (card (Perm n) * ∑ y ∈ layer n w, g y) * b := by ring
    _ = (layer n w).card * ((∑ p : Perm n, ∑ i : D, g (e i ∘ p)) * b) := by
      rw [← ht, mul_assoc]
    _ ≤ _ := (Nat.mul_le_mul_left (layer n w).card hu).trans_eq (by ring)

end TruthMines.MajorityLayer
