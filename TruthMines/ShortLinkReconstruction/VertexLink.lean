module

public import TruthMines.ShortLinkReconstruction.DualForest

/-!
# Specializing the triangle-dual arguments to a modeled vertex link
-/

@[expose] public section

namespace TruthMines.ShortLinkReconstruction

variable {X : Type*} [DecidableEq X]

def vertexLinkFacets (S : ClosedTriangulation X) (x : X) : Finset (Finset X) :=
  (incident S.facets {x}).image (fun t => t.erase x)

private theorem mem_vertexLinkFacets_iff (S : ClosedTriangulation X) (x : X)
    (u : Finset X) : u ∈ vertexLinkFacets S x ↔
      ∃ t ∈ S.facets, x ∈ t ∧ t.erase x = u := by
  simp [vertexLinkFacets, incident, Finset.singleton_subset_iff, and_assoc]

theorem vertexLink_facet_card (S : ClosedTriangulation X) (x : X) :
    ∀ u ∈ vertexLinkFacets S x, u.card = 3 := by
  intro u hu
  obtain ⟨t, ht, hx, rfl⟩ := (mem_vertexLinkFacets_iff S x u).mp hu
  rw [Finset.card_erase_of_mem hx, S.tetCard t ht]

private theorem erase_injective_of_mem {x : X} {t u : Finset X}
    (ht : x ∈ t) (hu : x ∈ u) (h : t.erase x = u.erase x) : t = u := by
  rw [← Finset.insert_erase ht, h, Finset.insert_erase hu]

private noncomputable def vertexLinkEquiv (S : ClosedTriangulation X) (x : X) :
    {t : ↑S.facets // {x} ⊆ t.val} ≃ ↑(vertexLinkFacets S x) :=
  Equiv.ofBijective
    (fun t => ⟨t.val.val.erase x, (mem_vertexLinkFacets_iff S x _).mpr
      ⟨t.val.val, t.val.property, Finset.singleton_subset_iff.mp t.property, rfl⟩⟩)
    (by
      constructor
      · intro a b h
        apply Subtype.ext
        apply Subtype.ext
        exact erase_injective_of_mem (Finset.singleton_subset_iff.mp a.property)
          (Finset.singleton_subset_iff.mp b.property) (congrArg Subtype.val h)
      · intro u
        obtain ⟨t, ht, hx, h⟩ := (mem_vertexLinkFacets_iff S x u.val).mp u.property
        refine ⟨⟨⟨t, ht⟩, Finset.singleton_subset_iff.mpr hx⟩, Subtype.ext h⟩)

private noncomputable def vertexLinkGraphIso (S : ClosedTriangulation X) (x : X) :
    (facetGraph S.facets).induce {t | {x} ⊆ t.val} ≃g triangleDual (vertexLinkFacets S x) where
  toEquiv := vertexLinkEquiv S x
  map_rel_iff' := by
    intro a b
    let e := vertexLinkEquiv S x
    change (e a ≠ e b ∧ (a.val.val.erase x ∩ b.val.val.erase x).card = 2) ↔
      (a.val ≠ b.val ∧ (a.val.val ∩ b.val.val).card = 3)
    have hne : e a ≠ e b ↔ a.val ≠ b.val :=
      ⟨fun hne h => hne (congrArg e (Subtype.ext h)),
        fun hne h => hne (congrArg Subtype.val (e.injective h))⟩
    have hx : x ∈ a.val.val ∩ b.val.val :=
      Finset.mem_inter.mpr ⟨Finset.singleton_subset_iff.mp a.property, Finset.singleton_subset_iff.mp b.property⟩
    have hEq : a.val.val.erase x ∩ b.val.val.erase x = (a.val.val ∩ b.val.val).erase x := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_erase]
      tauto
    rw [hne, hEq, Finset.card_erase_of_mem hx]
    have hp := Finset.card_pos.mpr ⟨x, hx⟩
    constructor <;> rintro ⟨h, hc⟩ <;> exact ⟨h, by omega⟩

theorem vertexLink_dual_connected (S : ClosedTriangulation X) (x : X) :
    (triangleDual (vertexLinkFacets S x)).Connected :=
  (vertexLinkGraphIso S x).connected_iff.mp (S.vertexLinkConnected x)

/-- Every edge in a modeled vertex link is in exactly two link triangles,
via the corresponding ridge of the tetrahedral complex. -/
theorem vertexLink_pair_incidence (S : ClosedTriangulation X) (x y z : X) (hyz : y ≠ z)
    (hne : (trianglesAtPair (vertexLinkFacets S x) y z).Nonempty) :
    (trianglesAtPair (vertexLinkFacets S x) y z).card = 2 := by
  classical
  obtain ⟨u, hu⟩ := hne
  have hU := Finset.mem_filter.mp hu
  obtain ⟨t, ht, hx, htu⟩ := (mem_vertexLinkFacets_iff S x u).mp hU.1
  have hy := Finset.mem_erase.mp (htu.symm ▸ hU.2.1 : y ∈ t.erase x)
  have hz := Finset.mem_erase.mp (htu.symm ▸ hU.2.2 : z ∈ t.erase x)
  let r : Finset X := {x, y, z}
  have hcard : r.card = 3 := by simp [r, Ne.symm hy.1, Ne.symm hz.1, hyz]
  have hrsub : r ⊆ t := by
    intro a ha
    simp only [r, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact hx
    · exact hy.2
    · exact hz.2
  have hr : r ∈ faces S.facets 3 :=
    Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_powersetCard.mpr ⟨hrsub, hcard⟩⟩
  have himage : (incident S.facets r).image (fun v => v.erase x) =
      trianglesAtPair (vertexLinkFacets S x) y z := by
    ext v
    constructor
    · intro hv
      obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp hv
      obtain ⟨hw, hrw⟩ := Finset.mem_filter.mp hw
      have hxr : x ∈ r := by simp [r]
      have hyr : y ∈ r := by simp [r]
      have hzr : z ∈ r := by simp [r]
      refine Finset.mem_filter.mpr ⟨(mem_vertexLinkFacets_iff S x v).mpr ⟨w, hw, hrw hxr, hwv⟩, ?_⟩
      rw [← hwv]
      exact ⟨Finset.mem_erase.mpr ⟨hy.1, hrw hyr⟩, Finset.mem_erase.mpr ⟨hz.1, hrw hzr⟩⟩
    · intro hv
      obtain ⟨hv, hvy, hvz⟩ := Finset.mem_filter.mp hv
      obtain ⟨w, hw, hxw, hwv⟩ := (mem_vertexLinkFacets_iff S x v).mp hv
      refine Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, ?_⟩, hwv⟩
      intro a ha
      simp only [r, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact hxw
      · exact (Finset.mem_erase.mp (hwv.symm ▸ hvy)).2
      · exact (Finset.mem_erase.mp (hwv.symm ▸ hvz)).2
  rw [← himage, Finset.card_image_of_injOn, S.closedRidges r hr]
  intro a ha b hb h
  have hxr : x ∈ r := by simp [r]
  exact erase_injective_of_mem ((Finset.mem_filter.mp ha).2 hxr) ((Finset.mem_filter.mp hb).2 hxr) h

/-- Thus the complement of a primal forest is connected in the dual of any
modeled vertex link. Euler characteristic will make the complement of a
spanning tree a tree in the spherical case. -/
theorem vertexLink_dualOutside_connected [Fintype X]
    (S : ClosedTriangulation X) (x : X) (P : SimpleGraph X) (hP : P.IsAcyclic) :
    (dualOutside (vertexLinkFacets S x) P).Connected :=
  dualOutside_connected _ (vertexLink_facet_card S x) (vertexLink_pair_incidence S x)
    P hP (vertexLink_dual_connected S x)

#print axioms vertexLink_dualOutside_connected

end TruthMines.ShortLinkReconstruction
