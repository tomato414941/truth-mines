module

public import TruthMines.GenericCubics.Problem
public import Mathlib.LinearAlgebra.Vandermonde

/-! Recover the individual row products in a sum of cubes by Vandermonde interpolation. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open Matrix

variable {Q : Form} {d : ℕ}

lemma Generated.sum {α : Type} (s : Finset α) (F : α → Vec I → Vec J → ℤ)
    (hf : ∀ i, Generated Q d (F i)) : Generated Q d (fun h u ↦ ∑ i ∈ s, F i h u) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using Generated.zero (Q := Q) d
  | insert i s hi ih =>
    simp_rw [sum_insert hi]
    exact (hf i).add ih

lemma Generated.recover {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (ha : A.det ≠ 0)
    (F : Vec I → Vec J → Vec (Fin n))
    (hf : ∀ i, Generated Q d (fun h u ↦ (A *ᵥ F h u) i)) (j : Fin n) :
    Generated Q d (fun h u ↦ F h u j) := by
  apply Generated.cancel ha
  have he (h u) : A.det * F h u j =
      ∑ i, A.adjugate j i * (A *ᵥ F h u) i := by
    change _ = (A.adjugate *ᵥ A *ᵥ F h u) j
    rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
    rfl
  simp_rw [he]
  exact Generated.sum univ (fun i h u ↦ A.adjugate j i * (A *ᵥ F h u) i)
    fun i ↦ (hf i).scale _

namespace Example

abbrev K := Fin 28
def node (i : K) := (i.val:ℤ)+1
def coeff (t : K) (i : W) : ℤ := node t ^ (finSumFinEquiv i).val
def left (t : K) (h : Vec I) : ℤ := ∑ i, node t ^ i.val * h i
def right (t : K) (u : Vec J) : ℤ := ∑ j, node t ^ j.val * u j

def cubic : Form where
  top i j k := ∑ t, coeff t i * coeff t j * coeff t k
  quad _ _ := 0
  lin _ := 0
  c := 0

lemma node_inj : Function.Injective node := by
  intro i j he
  unfold node at he
  exact Fin.ext (by omega)

lemma node_pos (i : K) : 0 < node i := by unfold node; omega

lemma coeff_left (t : K) (i : I) : coeff t (.inl i) = node t ^ i.val := by
  rfl

lemma coeff_right (t : K) (j : J) : coeff t (.inr j) = node t ^ 10 * node t ^ j.val := by
  exact pow_add _ 10 j.val

lemma polar (i j k : W) : cubic.polar i j k =
    ∑ t, 6 * coeff t i * coeff t j * coeff t k := by
  simp only [Form.polar,cubic,← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

def products (h : Vec I) (u : Vec J) : Vec K :=
  fun t ↦ 6 * node t ^ 10 * (left t h * right t u)

lemma evaluation (h : Vec I) (u : Vec J) (k : W) :
    (cubic.mixed h *ᵥ u) k = ((vandermonde node)ᵀ *ᵥ products h u) (finSumFinEquiv k) := by
  simp only [Form.mixed,mulVec,dotProduct,of_apply,polar,coeff_left,coeff_right,
    transpose_apply,vandermonde_apply,products,left,right,sum_mul,mul_sum]
  simp_rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset K))]
  rw [sum_comm (s := (univ : Finset J))]
  refine sum_congr rfl fun t _ ↦ ?_
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ by unfold coeff; ring

lemma product_gen (t : K) : Generated cubic 0 (fun h u ↦ left t h * right t u) := by
  have hd : (vandermonde node)ᵀ.det ≠ 0 := by
    rw [det_transpose]; exact det_vandermonde_ne_zero_iff.mpr node_inj
  have h (k : Fin (10+18)) :
      Generated cubic 0 (fun h u ↦ ((vandermonde node)ᵀ *ᵥ products h u) k) := by
    obtain ⟨k,rfl⟩ := finSumFinEquiv.surjective k
    simp_rw [← evaluation]
    exact Generated.base _
  have hn := node_pos t
  exact Generated.cancel (a := 6*node t^10) (by positivity)
    (Generated.recover _ hd products h t)

end Example

end TruthMines.GenericCubics
