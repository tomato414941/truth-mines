import TruthMines.ErdosGyarfasPowerTwoCycles.ThinBipartiteInterface

/-! There cannot be two vertices each of whose deletion makes a
vertex-minimum counterexample bipartite. -/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open SimpleGraph

/-- The agreement of two proper two-colourings cannot change along an edge. -/
private theorem same_colouring_agreement {a b a' b' : Bool}
    (h1 : a ≠ b) (h2 : a' ≠ b') : (a = a') ↔ (b = b') := by
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp_all

/-- No two distinct vertices can each make an unrestricted vertex-minimum
counterexample bipartite on deletion. The argument retains one nonempty
agreement class of the two colourings and adds back both interface vertices,
omitting only the possible edge between those interface vertices. -/
theorem vertex_minimum_bipartizing_apex_unique {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : IsVertexMinimalErdosGyarfasCounterexample G)
    (u v : Fin n) (c d : Fin n → Bool)
    (hc : ∀ x y, x ≠ u → y ≠ u → G.Adj x y → c x ≠ c y)
    (hd : ∀ x y, x ≠ v → y ≠ v → G.Adj x y → d x ≠ d y) : u = v := by
  classical
  by_contra huv
  have hn : 3 < n := by
    have he := G.degree_lt_card_verts u
    have hl := hG.1.2.1 u
    rw [Fintype.card_fin] at he
    omega
  have has : (Finset.univ \ ({u, v} : Finset (Fin n))).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      show ({u, v} : Finset (Fin n)).card = 2 by simp [huv]]
    omega
  obtain ⟨a, ha⟩ := has
  have hau : a ≠ u := fun he => (Finset.mem_sdiff.mp ha).2 (by simp [he])
  have hav : a ≠ v := fun he => (Finset.mem_sdiff.mp ha).2 (by simp [he])
  let C := Finset.univ.filter (fun x => x ≠ u ∧ x ≠ v ∧ ((c x = d x) ↔ (c a = d a)))
  let W := insert u (insert v C)
  let U := (W : Set (Fin n))
  have hC (x : Fin n) :
      x ∈ C ↔ x ≠ u ∧ x ≠ v ∧ ((c x = d x) ↔ (c a = d a)) := by simp [C]
  have hW (x : Fin n) : x ∈ W ↔ x = u ∨ x = v ∨ x ∈ C := by simp [W]
  have haC : a ∈ C := (hC a).mpr ⟨hau, hav, Iff.rfl⟩
  let u' : U := ⟨u, (hW u).mpr (Or.inl rfl)⟩
  let v' : U := ⟨v, (hW v).mpr (Or.inr (Or.inl rfl))⟩
  let a' : U := ⟨a, (hW a).mpr (Or.inr (Or.inr haC))⟩
  let T : Finset U := {u', v'}
  have hu'v' : u' ≠ v' := fun he => huv (congrArg Subtype.val he)
  have hT : T.card = 2 := by simp [T, hu'v']
  have haT : a' ∉ T := by
    have h₁ : a' ≠ u' := fun he => hau (congrArg Subtype.val he)
    have h₂ : a' ≠ v' := fun he => hav (congrArg Subtype.val he)
    simp [T, h₁, h₂]
  let J : SimpleGraph U := {
    Adj := fun x y => G.Adj x.1 y.1 ∧ ¬ ((x = u' ∧ y = v') ∨ (x = v' ∧ y = u'))
    symm := ⟨fun _ _ h => ⟨h.1.symm, fun hm =>
      h.2 (hm.elim (Or.inr ∘ And.symm) (Or.inl ∘ And.symm))⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  let _ : DecidableRel J.Adj := fun x y => inferInstanceAs
    (Decidable (G.Adj x.1 y.1 ∧ ¬ ((x = u' ∧ y = v') ∨ (x = v' ∧ y = u'))))
  let c' (x : U) := if x = u' then (if c a = d a then d u else !(d u)) else c x.1
  have hNeighbours (x : U) (hx : x.1 ∈ C) (y : Fin n) (hxy : G.Adj x.1 y) : y ∈ U := by
    change y ∈ W
    by_cases hyu : y = u
    · exact (hW y).mpr (Or.inl hyu)
    · by_cases hyv : y = v
      · exact (hW y).mpr (Or.inr (Or.inl hyv))
      · obtain ⟨hxu, hxv, hxa⟩ := (hC x.1).mp hx
        have h₁ := hc x.1 y hxu hyu hxy
        have h₂ := hd x.1 y hxv hyv hxy
        exact (hW y).mpr (Or.inr (Or.inr ((hC y).mpr
          ⟨hyu, hyv, (same_colouring_agreement h₁ h₂).symm.trans hxa⟩)))
  have hInt (x : U) (hx : x ∉ T) : 3 ≤ J.degree x := by
    have hxu : x ≠ u' := fun he => hx (by simp [T, he])
    have hxv : x ≠ v' := fun he => hx (by simp [T, he])
    have hMem : x.1 ∈ C := by
      rcases (hW x.1).mp x.2 with h | h | h
      · exact (hxu (Subtype.ext h)).elim
      · exact (hxv (Subtype.ext h)).elim
      · exact h
    have he : J.neighborFinset x = (G.induce U).neighborFinset x := by
      ext y
      rw [J.mem_neighborFinset, (G.induce U).mem_neighborFinset]
      change (G.Adj x.1 y.1 ∧ ¬ ((x = u' ∧ y = v') ∨ (x = v' ∧ y = u'))) ↔ G.Adj x.1 y.1
      simp [hxu, hxv]
    rw [← J.card_neighborFinset_eq_degree, he, (G.induce U).card_neighborFinset_eq_degree,
      degree_induce_eq_full_neighbors G x (fun y hy => hNeighbours x hMem y hy)]
    exact hG.1.2.1 x.1
  have hBi (x y : U) (h : J.Adj x y) : c' x ≠ c' y := by
    change G.Adj x.1 y.1 ∧ ¬ ((x = u' ∧ y = v') ∨ (x = v' ∧ y = u')) at h
    have rootStep (z : U) (hz : z.1 ∈ C) (huZ : G.Adj u z.1) :
        (if c a = d a then d u else !(d u)) ≠ c z.1 := by
      obtain ⟨_, hZV, hEq⟩ := (hC z.1).mp hz
      have hDu := hd u z.1 huv hZV huZ
      by_cases hR : c a = d a
      · rw [ite_eq_left hR, hEq.mpr hR]
        exact hDu
      · rw [ite_eq_right hR]
        have hne : c z.1 ≠ d z.1 := fun he => hR (hEq.mp he)
        cases hzC : c z.1 <;> cases hzD : d z.1 <;> cases hvD : d u <;> simp_all
    by_cases hx : x = u'
    · subst x
      have hyu : y ≠ u' := h.1.ne ∘ congrArg Subtype.val ∘ Eq.symm
      have hyv : y ≠ v' := fun he => h.2 (Or.inl ⟨rfl, he⟩)
      have hMem : y.1 ∈ C := by
        rcases (hW y.1).mp y.2 with e | e | e
        · exact (hyu (Subtype.ext e)).elim
        · exact (hyv (Subtype.ext e)).elim
        · exact e
      simpa only [c', ite_true, hyu, ite_false] using rootStep y hMem h.1
    · by_cases hy : y = u'
      · subst y
        have hxv : x ≠ v' := fun he => h.2 (Or.inr ⟨he, rfl⟩)
        have hMem : x.1 ∈ C := by
          rcases (hW x.1).mp x.2 with e | e | e
          · exact (hx (Subtype.ext e)).elim
          · exact (hxv (Subtype.ext e)).elim
          · exact e
        simpa only [c', ite_true, hx, ite_false] using (rootStep x hMem h.1.symm).symm
      · have hcu : x.1 ≠ u := fun e => hx (Subtype.ext e)
        have hcv : y.1 ≠ u := fun e => hy (Subtype.ext e)
        simpa only [c', hx, hy, ite_false] using hc x.1 y.1 hcu hcv h.1
  have hNo : ¬ HasPowerOfTwoCycle J := by
    intro ⟨x, p, k, hp, hk, hl⟩
    let f : J →g G := ⟨Subtype.val, fun h => h.1⟩
    exact hG.1.2.2 ⟨f x, p.map f, k, hp.map Subtype.val_injective, hk, by simpa using hl⟩
  have hOrder : Fintype.card U ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective Subtype.val
      (Subtype.val_injective : Function.Injective (Subtype.val : U → Fin n))
  have hNonempty : (Finset.univ \ T : Finset U).Nonempty := ⟨a', by simp [haT]⟩
  exact vertex_minimum_excludes_bipartite_thin_interface hG hOrder hNo c' hBi T (by omega)
    hInt hNonempty (by have hh := Finset.card_pos.mpr hNonempty; omega)

end TruthMines.ErdosGyarfasPowerTwoCycles
