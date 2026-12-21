module

public import TruthMines.ModularCorrelation.Identity
public import TruthMines.ModularCorrelation.Fraction

/-!
# Spanning on an arbitrary agreement set and bounding its size
-/

@[expose] public section

noncomputable section

namespace TruthMines.ModularCorrelation

open Finset

open scoped Classical

variable {L M b m k D : ℕ} {K E Y : Type} [Field K] [NeZero m] [Fintype E]

lemma span_rows (v : E → Word L → K)
    (hs : ∀ f, f ∈ Submodule.span K (Set.range (vec (M:=M) (b:=b) (m:=m) v)))
    (x : Y → Blocks k L) (ha : ∀ r : ZMod m, agreements K x r ∈ polySpace K x D) :
    ∀ a : Rows k L M b m E, row v x a ∈ parts (row (M:=M) (b:=b) (m:=m) v x) (Keep D) := by
  let W := parts (row (M:=M) (b:=b) (m:=m) v x) (Keep D)
  let bad : Finset (Rows k L M b m E) := univ.filter fun a => row v x a ∉ W
  intro a
  by_contra hbad
  have hne : bad.Nonempty := ⟨a, mem_filter.mpr ⟨mem_univ _,hbad⟩⟩
  obtain ⟨c,hc,hmax⟩ := exists_max_image bad (total D) hne
  have hh := (mem_filter.mp hc).2
  have hnk : ¬ Keep D c := fun h => hh (part_mem h)
  unfold Keep at hnk
  push Not at hnk
  obtain ⟨j,hj,_⟩ := hnk
  have hw : ∀ a' : Rows k L M b m E, Keep D a' ∨ total D c < total D a' → row v x a' ∈ W := by
    intro a' h
    rcases h with h | h
    · exact part_mem h
    by_contra hn
    exact (not_lt.mpr (hmax a' (mem_filter.mpr ⟨mem_univ _,hn⟩))) h
  apply hh
  rw [rewrite_row v x c j]
  exact W.sum_mem fun t _ => W.smul_mem _
    (expand_poly v hs x hj (mask K t) W hw (ha _))

lemma span_points [Fintype Y] (v : E → Word L → K)
    (hs : ∀ f, f ∈ Submodule.span K (Set.range (vec (M:=M) (b:=b) (m:=m) v)))
    (x : Y → Blocks k L) (hx : Function.Injective x)
    (ha : ∀ r : ZMod m, agreements K x r ∈ polySpace K x D) :
    ∀ f, f ∈ parts (row (M:=M) (b:=b) (m:=m) v x) (Keep D) := by
  let W := parts (row (M:=M) (b:=b) (m:=m) v x) (Keep D)
  let δ (z y : Y) : K := if y = z then 1 else 0
  have hd (z : Y) : δ z ∈ W := by
    let f (i : Fin k) (w : Word L) : K := if w = x z i then 1 else 0
    have he : δ z = fun y => ∏ i, f i (x y i) := by
      funext y
      by_cases hy : y = z
      · subst y
        simp [δ,f]
      have hne : ∃ i, x y i ≠ x z i := by
        by_contra! hn
        exact hy (hx (funext hn))
      obtain ⟨i,hi⟩ := hne
      rw [prod_eq_zero (mem_univ i) (by simp [f,hi])]
      simp [δ,hy]
    rw [he]
    exact parts_product (p:=fun _ _ => True) x W
      (fun i => parts_all hs (fun _ => True.intro) (f i))
      (fun a _ => span_rows v hs x ha a)
  intro f
  have he : f = ∑ z, f z • δ z := by
    funext y
    simp [Finset.sum_apply,δ]
  rw [he]
  exact W.sum_mem fun z _ => W.smul_mem _ (hd z)

lemma agreement_bound [Fintype Y] [Fintype K] (hm : 2 ≤ m) (hunit : (m : K) ≠ 0)
    (hd : 1 ≤ D) (x : Y → Blocks k (width m D)) (hx : Function.Injective x)
    (ha : ∀ r : ZMod m, agreements K x r ∈ polySpace K x D) :
    (m : ℝ) * Fintype.card Y ≤
      2^(k*width m D) * (1 + (m-1 : ℝ) * (31/32)^k) := by
  obtain ⟨T,ht,v,B,hv⟩ := extend_block hm hunit (cap_bounds hm hd).1
  have hs : ∀ f, f ∈ Submodule.span K
      (Set.range (vec (M:=cap m D) (b:=6*D+1) (m:=m) v)) := by
    rw [← funext hv]
    exact B.mem_span
  have hr := span_points v hs x hx ha
  let I := {a : Rows k (width m D) (cap m D) (6*D+1) m T // Keep D a}
  have hc := card_of_parts (fun a : I => row v x a.val) hr
  exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (Nat.cast_nonneg m))
    (count_bound hm hd k B)


end TruthMines.ModularCorrelation
