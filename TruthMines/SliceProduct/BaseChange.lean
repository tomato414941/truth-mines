import TruthMines.SliceProduct.Projections
import TruthMines.SliceBoundary.Witness

/-! Extend a cover by spanning the images of its basis vectors.
In the reverse direction, finitely many basis entries define a cover. -/

namespace TruthMines.SliceProduct
open Finset Module SharpSlice SliceBoundary
noncomputable section

variable {K L E I J S : Type} [Field K] [Field L] [Field E] [Algebra K L] [Fintype I] [Fintype J]
  [Fintype S] [DecidableEq S]

omit [Fintype I] in
theorem embed_independent (L : Type) [Field L] [Algebra K L] (v : J → I → K)
    (h : LinearIndependent K v) : LinearIndependent L (fun j => embed L (v j)) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc j => ?_
  by_contra hn
  obtain ⟨D,hD⟩ := Projective.exists_dual_eq_one K hn
  have he : ∑ k, D (c k) • v k = 0 := by
    funext i
    have hh := congrArg D (congrFun hc i)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,map_sum,map_zero,
      embed] at hh ⊢
    rw [← hh]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_comm (c k),← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  exact one_ne_zero (hD.symm.trans (Fintype.linearIndependent_iff.mp h _ he j))

theorem map_form (T : (S → I) → K) (x : S → I → K) :
    form (change L T) (fun i => embed L (x i)) = algebraMap K L (form T x) := by
  simp [form,change,embed]

theorem span_zero (T : (S → I) → L)
    (V : S → Type) [∀ i, Fintype (V i)] (v : ∀ i, V i → I → L)
    (hv : ∀ f : ∀ i, V i, form T (fun i => v i (f i)) = 0) :
    Vanishes T (fun i => Submodule.span L (Set.range (v i))) := by
  intro x hx
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun L).mp (hx i)
  have he (i) (a : I) : x i a = ∑ j, c i j * v i j a := by
    simpa [Finset.sum_apply] using (congrFun (hc i) a).symm
  unfold form
  simp only [he,Fintype.prod_sum,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun f _ => ?_
  have hh := hv f
  refine Eq.trans ?_ (show (∏ i, c i (f i)) * form T
      (fun i => v i (f i)) = 0 by rw [hh,mul_zero])
  rw [form,mul_sum]
  exact sum_congr rfl fun j _ => by rw [prod_mul_distrib,mul_left_comm]

theorem extend_zero (T : (S → I) → K) {U : Box S I K} (hu : Vanishes T U)
    (V : S → Type) [∀ i, Fintype (V i)] (v : ∀ i, V i → I → K)
    (hv : ∀ i j, v i j ∈ U i) :
    Vanishes (change L T) (fun i => Submodule.span L (Set.range fun j => embed L (v i j))) := by
  apply span_zero (change L T) V (fun i j => embed L (v i j))
  intro f
  rw [map_form,hu _ (fun i => hv i _),map_zero]

theorem monotone [Nonempty S] (L : Type) [Field L] [Algebra K L] (T : (S → I) → K) :
    sliceRank (change L T) ≤ sliceRank T := by
  obtain ⟨U,hu,hc⟩ := optimal T
  let v (i) (a : Fin (finrank K (U i))) := (finBasis K (U i) a).val
  have hi (i) : LinearIndependent K (v i) :=
    (finBasis K (U i)).linearIndependent.map' (U i).subtype (U i).ker_subtype
  refine sliceRank_le ⟨_,extend_zero T hu _ v (fun i a => (finBasis K (U i) a).property),?_⟩
  apply le_trans _ hc
  refine sum_le_sum fun i _ => ?_
  rw [finrank_span_eq_card (embed_independent L _ (hi i)),Fintype.card_fin]

variable [Nonempty S] [Algebra K E]

theorem descend_table (T : (S → I) → K) (U : Box S I E) (hu : Vanishes (change E T) U)
    (g : L →ₐ[K] E) (hg : ∀ i, entries (U i) ⊆ Set.range g) :
    sliceRank (change L T) ≤ cost U := by
  let : Algebra L E := g.toRingHom.toAlgebra
  choose V hv he using fun i => descend (K := L) (U i) (hg i)
  refine sliceRank_le ⟨V,fun x hx => ?_,le_of_eq (sum_congr rfl fun i _ => hv i)⟩
  apply (algebraMap L E).injective
  have hh : change E (change L T) = change E T := funext fun j => g.commutes (T j)
  rw [← map_form,hh,map_zero]
  exact hu _ (fun i => he i _ (hx i))

end
end TruthMines.SliceProduct
