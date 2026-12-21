module

public import TruthMines.BinaryRamsey.Basic

/-!
# Counting disjoint ordered continuations
-/

@[expose] public section

namespace TruthMines.BinaryRamsey

open Finset


variable {ι : Type*} [LinearOrder ι] {M : Matrix ι ι (ZMod 2)}
  {S A B C D : Finset ι} {k r : ℕ}

/-- A prefix of prescribed length is determined by the union. -/
theorem recover_parts (h : Before A B) (h' : Before C D)
    (hc : A.card = C.card) (e : A ∪ B = C ∪ D) : A = C ∧ B = D := by
  have hh : A ⊆ C := by
    by_contra hf
    obtain ⟨x,hx,hx'⟩ := not_subset.mp hf
    have hca : ¬ C ⊆ A := fun hca => hx' ((eq_of_subset_of_card_le hca hc.le).symm ▸ hx)
    obtain ⟨y,hy,hy'⟩ := not_subset.mp hca
    have xd := (mem_union.mp (e ▸ mem_union_left B hx : x ∈ C ∪ D)).resolve_left hx'
    have yb := (mem_union.mp (e.symm ▸ mem_union_left D hy : y ∈ A ∪ B)).resolve_left hy'
    exact lt_asymm (h x hx y yb) (h' y hy x xd)
  have he := eq_of_subset_of_card_le hh hc.ge
  subst C
  refine ⟨rfl, ?_⟩
  ext x
  constructor
  · intro hx
    exact (mem_union.mp (e ▸ mem_union_right A hx : x ∈ A ∪ D)).resolve_left
      (fun ha => disjoint_left.mp h.disjoint ha hx)
  · intro hx
    exact (mem_union.mp (e.symm ▸ mem_union_right A hx : x ∈ A ∪ B)).resolve_left
      (fun ha => disjoint_left.mp h'.disjoint ha hx)

/-- Counting several choices of suffix for each member of a family of prefixes. -/
theorem extend_count (F : Finset (Finset ι)) (G : Finset ι → Finset (Finset ι))
    (hp : ∀ T ∈ F, T.card = r)
    (he : ∀ T ∈ F, ∀ U ∈ G T, Before T U ∧ T ∪ U ∈ cliques M 0 S k) :
    ∑ T ∈ F, (G T).card ≤ (cliques M 0 S k).card := by
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun z : Σ _ : Finset ι, Finset ι => z.1 ∪ z.2) ?_ ?_
  · rintro ⟨T,U⟩ h
    obtain ⟨ht,hu⟩ := mem_sigma.mp h
    exact (he T ht U hu).2
  · rintro ⟨T,U⟩ h ⟨T',U'⟩ h' eq
    obtain ⟨ht,hu⟩ := mem_sigma.mp h
    obtain ⟨ht',hu'⟩ := mem_sigma.mp h'
    obtain ⟨rfl,rfl⟩ := recover_parts (he T ht U hu).1 (he T' ht' U' hu').1
      ((hp T ht).trans (hp T' ht').symm) eq
    rfl

/-- The allowed columns after a single pivot. -/
def follow (M : Matrix ι ι (ZMod 2)) (B : Finset ι) (x : ι) : Finset ι :=
  B.filter fun j => M x j = 0

omit [LinearOrder ι] in
theorem mem_follow {x y : ι} : y ∈ follow M B x ↔ y ∈ B ∧ M x y = 0 :=
  mem_filter

omit [LinearOrder ι] in
theorem follow_subset (M : Matrix ι ι (ZMod 2)) (B : Finset ι) (x : ι) :
    follow M B x ⊆ B := filter_subset _ _

/-- Count the cliques wholly in the suffix and those with just one pivot before it. -/
theorem peel_count (ha : A ⊆ S) (hb : B ⊆ S) (h : Before A B) (M : Matrix ι ι (ZMod 2))
    (k : ℕ) : (cliques M 0 B (k+1)).card +
      (∑ x ∈ A, (cliques M 0 (follow M B x) k).card) ≤ (cliques M 0 S (k+1)).card := by
  let G := fun x => cliques M 0 (follow M B x) k
  let f := fun z : Σ _ : ι, Finset ι => insert z.1 z.2
  have inc : (A.sigma G).image f ⊆ cliques M 0 S (k+1) \ cliques M 0 B (k+1) := by
    intro T ht
    obtain ⟨⟨x,U⟩, hu, rfl⟩ := mem_image.mp ht
    obtain ⟨hx,hU⟩ := mem_sigma.mp hu
    obtain ⟨hs,hc,hg⟩ := mem_cliques.mp hU
    have uB := hs.trans (follow_subset M B x)
    have xn : x ∉ B := fun hx' => disjoint_left.mp h.disjoint hx hx'
    change insert x U ∈ _
    refine mem_sdiff.mpr ⟨mem_cliques.mpr ⟨insert_subset (ha hx) (uB.trans hb),
      by rw [card_insert_of_notMem (fun hi => xn (uB hi)), hc], ?_⟩,
      fun h' => xn ((mem_cliques.mp h').1 (mem_insert_self _ _))⟩
    intro i hi j hj hij
    rcases mem_insert.mp hi with hix | hiU <;> rcases mem_insert.mp hj with hjx | hjU
    · exact (ne_of_lt hij (hix.trans hjx.symm)).elim
    · rw [hix]
      exact (mem_follow.mp (hs hjU)).2
    · rw [hjx] at hij
      exact (lt_asymm hij (h _ hx i (uB hiU))).elim
    · exact hg i hiU j hjU hij
  have inj : Set.InjOn f (↑(A.sigma G)) := by
    rintro ⟨x,U⟩ hu ⟨y,V⟩ hv he
    obtain ⟨hx,hU⟩ := mem_sigma.mp hu
    obtain ⟨hy,hV⟩ := mem_sigma.mp hv
    have uB := (mem_cliques.mp hU).1.trans (follow_subset M B x)
    have vB := (mem_cliques.mp hV).1.trans (follow_subset M B y)
    change insert x U = insert y V at he
    have xy : x = y := by
      have hx' : x ∈ insert y V := he ▸ mem_insert_self x U
      exact (mem_insert.mp hx').resolve_right fun h' => disjoint_left.mp h.disjoint hx (vB h')
    subst y
    have xn : x ∉ B := fun h' => disjoint_left.mp h.disjoint hx h'
    have uv := congrArg (fun T : Finset ι => T.erase x) he
    simp only [erase_insert (fun h' => xn (uB h')), erase_insert (fun h' => xn (vB h'))] at uv
    rw [uv]
  have hh := card_le_card inc
  rw [card_image_iff.mpr inj, card_sigma, card_sdiff_of_subset (cliques_mono hb)] at hh
  have hlo := card_le_card (cliques_mono (M := M) (b := 0) (k := k+1) hb)
  change _ + (∑ x ∈ A, (G x).card) ≤ _
  omega

end TruthMines.BinaryRamsey
