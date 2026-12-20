import TruthMines.FewDistances.ThreeDistance64.ProjectionOrientation
import TruthMines.FewDistances.ThreeDistance64.ConvexTraversal

/-! # One cyclic target order gives every admissible projected turn -/

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Fin 3 → E} {U D : E} {S : Set E} {T : Finset E}
variable {R α β : ℝ} {lam : Fin 3 → ℝ}

/-- Under the one traversal order of the central projection, every
forward triple has strict central orientation and weak orientation
at every admissible tilt. -/
theorem ExteriorPatch.exists_traversal_compatible_with_all_tilts
    (F : ExteriorPatch P U D S T R) (B : BipyramidBalance P U D lam α β)
    (C : AxialChart P U D) (hT : T.Nonempty) :
    ∃ K : E → ℝ,Set.InjOn K (T : Set E) ∧
      ∀ a∈T,∀ b∈T,∀ c∈T,K a<K b → K b<K c →
      0<projectedArea (C.projected (fun _ => 0) (b-a)) (C.projected (fun _ => 0) (c-a)) ∧
      ∀ γ : Fin 3 → ℝ,(∑ i,γ i=0) → (∀ i,0≤lam i-α*γ i) → (∀ i,0≤lam i+β*γ i) →
        0≤projectedArea (C.projected γ (b-a)) (C.projected γ (c-a)) := by
  classical
  let p := C.projected (fun _ => 0)
  let Q := T.image p
  have hQ (x : E) (hx : x∈T) : p x∈Q := Finset.mem_image_of_mem _ hx
  have hγ : ∑ _i : Fin 3,(0:ℝ)=0 := by simp
  have hU (i : Fin 3) : 0<lam i-α*0 := by simpa only [mul_zero,sub_zero] using B.base_pos i
  have hD (i : Fin 3) : 0<lam i+β*0 := by simpa only [mul_zero,add_zero] using B.base_pos i
  have hI : Set.InjOn p (T : Set E) := F.injectiveOn_projection B C (fun _ => 0) hγ hU hD
  have hQE (y : ℝ × ℝ) (hy : y∈Q) : y∉convexHull ℝ ((Q : Set (ℝ × ℝ)) \ {y}) := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    have he : ((Q : Set (ℝ × ℝ)) \ {p x})=p '' ((T.erase x : Finset E) : Set E) := by
      ext y
      constructor
      · rintro ⟨hym,hy'⟩
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hym
        exact ⟨z,Finset.mem_erase.mpr ⟨(fun h => hy' (Set.mem_singleton_iff.mpr (congrArg p h))),hz⟩,rfl⟩
      · rintro ⟨z,hz,rfl⟩
        obtain ⟨hz1,hz2⟩ := Finset.mem_erase.mp hz
        exact ⟨hQ z hz2,fun he => hz1 (hI hz2 hx (Set.mem_singleton_iff.mp he))⟩
    rw [he]
    exact F.projected_not_mem_other_hull B C (fun _ => 0) hγ hU hD hx
  obtain ⟨K,hK,hKF⟩ := exists_planar_traversal_key Q (hT.image p) hQE
  refine ⟨K ∘ p,fun a ha b hb he => hI ha hb (hK (hQ a ha) (hQ b hb) he),?_⟩
  intro a ha b hb c hc hab hbc
  have h0 := hKF _ (hQ a ha) _ (hQ b hb) _ (hQ c hc) hab hbc
  unfold planarTurn at h0
  rw [← map_sub,← map_sub] at h0
  refine ⟨h0,?_⟩
  intro γ hγ hUG hDG
  exact F.projected_area_nonneg_at_admissible B C γ hγ hUG hDG ha hb hc
    (fun h => hab.ne (congrArg (K ∘ p) h))
    (fun h => hbc.ne (congrArg (K ∘ p) h))
    (fun h => (hab.trans hbc).ne (congrArg (K ∘ p) h.symm)) h0

end TruthMines.FewDistances.ThreeDistance64
