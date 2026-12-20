module

public import TruthMines.GenericCubics.Vandermonde

/-! Nonemptiness of the generic locus by successive interpolation on unused rows. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open Matrix Example

variable {F : Vec I → Vec J → ℤ} {d : ℕ}

lemma Generated.left_mul (hF : Generated cubic d F) (t : K) :
    Generated cubic (d+1) (fun h u ↦ left t h * F h u) := by
  simp only [left,sum_mul,mul_assoc]
  exact Generated.sum univ (fun i h u ↦ node t ^ i.val * (h i * F h u))
    fun i ↦ (hF.step i).scale _

lemma Generated.rows_mul (hF : Generated cubic d F) (s : Finset K) :
    Generated cubic (d+#s) (fun h u ↦ (∏ t ∈ s, left t h) * F h u) := by
  induction s using Finset.induction_on with
  | empty => simpa
  | insert t s ht ih =>
    simp only [prod_insert ht,card_insert_of_notMem ht,mul_assoc,← Nat.add_assoc]
    exact ih.left_mul t

namespace Example

lemma finish (s : Finset K) (hs : #s = 18) (j : J) :
    Generated cubic 17 (fun h u ↦ (∏ t ∈ s, left t h) * u j) := by
  let e : J ≃ s := (equivFinOfCardEq hs).symm
  let v : J → ℤ := fun i ↦ node (e i)
  have he : Function.Injective v := node_inj.comp (Subtype.val_injective.comp e.injective)
  refine Generated.recover (vandermonde v) (det_vandermonde_ne_zero_iff.mpr he)
    (fun h u k ↦ (∏ t ∈ s, left t h) * u k) ?_ j
  intro i
  have ht := (e i).property
  have hh := (product_gen (e i)).rows_mul (s.erase (e i))
  rw [card_erase_of_mem ht,hs] at hh
  convert hh using 1
  funext h u
  rw [← mul_assoc,prod_erase_mul _ _ ht]
  simp only [mulVec,dotProduct,vandermonde_apply,right,mul_sum,v]
  exact sum_congr rfl fun _ _ ↦ by ring

lemma spread (l : List I) (s : Finset K) (he : #s + l.length = 18) (j : J) :
    Generated cubic 17 (fun h u ↦ (∏ t ∈ s, left t h) * (l.map h).prod * u j) := by
  induction l generalizing s with
  | nil =>
    simp only [List.map_nil,List.prod_nil,mul_one]
    exact finish s he j
  | cons i l ih =>
    simp only [List.length_cons] at he
    have hc : Fintype.card I ≤ Fintype.card ↥(sᶜ : Finset K) := by
      simp only [Fintype.card_coe,card_compl,I,K,Fintype.card_fin]; omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    let v : I → ℤ := fun k ↦ node (e k)
    have hv : Function.Injective v := node_inj.comp (Subtype.val_injective.comp e.injective)
    simp only [List.map_cons,List.prod_cons]
    refine Generated.recover (vandermonde v) (det_vandermonde_ne_zero_iff.mpr hv)
      (fun h u k ↦ (∏ t ∈ s, left t h) * (h k * (l.map h).prod) * u j) ?_ i
    intro k
    have ht := mem_compl.mp (e k).property
    have hh := ih (insert (e k).val s) (by rw [card_insert_of_notMem ht]; omega)
    convert hh using 1
    funext h u
    rw [prod_insert ht]
    simp only [mulVec,dotProduct,vandermonde_apply,left,sum_mul,v]
    exact sum_congr rfl fun _ _ ↦ by ring

end Example

theorem generic_nonempty : ∃ Q : Form, Q.Generic := by
  refine ⟨cubic,fun l hl j ↦ ?_⟩
  simpa only [prod_empty,one_mul] using spread l ∅ (by simpa) j

end TruthMines.GenericCubics
