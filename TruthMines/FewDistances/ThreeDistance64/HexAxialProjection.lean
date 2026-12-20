import TruthMines.FewDistances.ThreeDistance64.ProjectionCycle
import TruthMines.FewDistances.ThreeDistance64.HexCoordinates

/-! # Read the projected orientation directly in the hexagonal axes -/

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Fin 3 → E} {U D : E} {S : Set E} {T : Finset E}
variable {R α β : ℝ} {lam : Fin 3 → ℝ}

noncomputable def hexAxesMap : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  (LinearMap.fst ℝ ℝ ℝ+(2:ℝ) • LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.fst ℝ ℝ ℝ)

theorem hexAxesMap_apply (p : ℝ × ℝ) : hexAxesMap p=(p.1+2*p.2,p.1) := rfl

theorem hexAxesMap_injective : Function.Injective hexAxesMap := by
  intro x y h
  rw [hexAxesMap_apply,hexAxesMap_apply] at h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact Prod.ext h₂ (by change x.1+2*x.2=y.1+2*y.2 at h₁; linarith only [h₁,h₂])

theorem projectedArea_hexAxesMap (a b : ℝ × ℝ) :
    projectedArea (hexAxesMap a) (hexAxesMap b)= -2*projectedArea a b := by
  rw [hexAxesMap_apply,hexAxesMap_apply]
  unfold projectedArea
  dsimp
  ring

noncomputable def AxialChart.hexProjected (C : AxialChart P U D) (γ : Fin 3 → ℝ) :
    E →ₗ[ℝ] (ℝ × ℝ) := hexAxesMap.comp (C.projected γ)

theorem AxialChart.hexProjected_center (C : AxialChart P U D) (x : E) :
    C.hexProjected (fun _ => 0) x=(C.horizontal 1 x-C.horizontal 2 x,C.horizontal 0 x) := by
  have H := C.horizontal_sum x
  rw [Fin.sum_univ_three] at H
  apply Prod.ext
  · change (C.horizontal 0 x-0*C.height x)+2*(C.horizontal 1 x-0*C.height x)=
      C.horizontal 1 x-C.horizontal 2 x
    linarith only [H]
  · change C.horizontal 0 x-0*C.height x=C.horizontal 0 x
    ring

theorem AxialChart.hexProjected_as_tiltedVector (C : AxialChart P U D) (γ : Fin 3 → ℝ)
    (hγ : ∑ i,γ i=0) (x : E) :
    C.hexProjected γ x=tiltedVector (γ 1-γ 2,γ 0) (C.hexProjected (fun _ => 0) x) (C.height x) := by
  have H := C.horizontal_sum x
  rw [Fin.sum_univ_three] at H hγ
  rw [C.hexProjected_center]
  apply Prod.ext
  · change (C.horizontal 0 x-γ 0*C.height x)+2*(C.horizontal 1 x-γ 1*C.height x)=
      (C.horizontal 1 x-C.horizontal 2 x)-C.height x*(γ 1-γ 2)
    have hh := congrArg (fun a : ℝ => a*C.height x) hγ
    linarith only [H,hh]
  · change C.horizontal 0 x-γ 0*C.height x=C.horizontal 0 x-C.height x*γ 0
    ring

private theorem planarTurn_triple_rev (a b c : ℝ × ℝ) :
    projectedArea (b-c) (a-c)= -projectedArea (b-a) (c-a) := by
  change (b.1-c.1)*(a.2-c.2)-(b.2-c.2)*(a.1-c.1)=
      -((b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1))
  ring

theorem ExteriorPatch.hex_orientation_nonneg_of_center_pos
    (F : ExteriorPatch P U D S T R) (B : BipyramidBalance P U D lam α β)
    (C : AxialChart P U D) (γ : Fin 3 → ℝ) (hγ : ∑ i,γ i=0)
    (hGU : ∀ i,0≤lam i-α*γ i) (hGD : ∀ i,0≤lam i+β*γ i)
    {a b c : E} (ha : a∈T) (hb : b∈T) (hc : c∈T)
    (hab : a≠b) (hbc : b≠c) (hca : c≠a)
    (h0 : 0<projectedArea (C.hexProjected (fun _ => 0) (b-a)) (C.hexProjected (fun _ => 0) (c-a))) :
    0≤projectedArea (C.hexProjected γ (b-a)) (C.hexProjected γ (c-a)) := by
  let p₀ := C.projected (fun _ => 0)
  let p := C.projected γ
  change 0<projectedArea (hexAxesMap (p₀ (b-a))) (hexAxesMap (p₀ (c-a))) at h0
  change 0≤projectedArea (hexAxesMap (p (b-a))) (hexAxesMap (p (c-a)))
  rw [projectedArea_hexAxesMap,map_sub p₀ b a,map_sub p₀ c a] at h0
  have hzero : 0<projectedArea (p₀ (b-c)) (p₀ (a-c)) := by
    rw [map_sub,map_sub,planarTurn_triple_rev]
    linarith only [h0]
  have h := F.projected_area_nonneg_at_admissible B C γ hγ hGU hGD hc hb ha
    hbc.symm hab.symm hca.symm hzero
  change 0≤projectedArea (p (b-c)) (p (a-c)) at h
  rw [projectedArea_hexAxesMap,map_sub,map_sub]
  rw [map_sub,map_sub,planarTurn_triple_rev] at h
  linarith only [h]

/-- A single traversal of the exteriors provides all determinant
signs in the physical hex axes for both angular applications. -/
theorem ExteriorPatch.exists_hex_traversal
    (F : ExteriorPatch P U D S T R) (B : BipyramidBalance P U D lam α β)
    (C : AxialChart P U D) (hT : T.Nonempty) :
    ∃ K : E → ℝ,Set.InjOn K (T : Set E) ∧
      ∀ a∈T,∀ b∈T,∀ c∈T,K a<K b → K b<K c →
      0<projectedArea (C.hexProjected (fun _ => 0) (b-a)) (C.hexProjected (fun _ => 0) (c-a)) ∧
      ∀ γ : Fin 3 → ℝ,(∑ i,γ i=0) → (∀ i,0≤lam i-α*γ i) → (∀ i,0≤lam i+β*γ i) →
        0≤projectedArea (C.hexProjected γ (b-a)) (C.hexProjected γ (c-a)) := by
  obtain ⟨K,hK,h⟩ := F.exists_traversal_compatible_with_all_tilts B C hT
  refine ⟨fun x => -K x,fun a ha b hb he => hK ha hb (neg_injective he),?_⟩
  intro a ha b hb c hc hab hbc
  have hab' : K b<K a := by linarith only [hab]
  have hbc' : K c<K b := by linarith only [hbc]
  let p := C.projected (fun _ => 0)
  have h₀ : 0<projectedArea (p (b-c)) (p (a-c)) := (h c hc b hb a ha hbc' hab').1
  have hhex : 0<projectedArea (C.hexProjected (fun _ => 0) (b-a)) (C.hexProjected (fun _ => 0) (c-a)) := by
    change 0<projectedArea (hexAxesMap (p (b-a))) (hexAxesMap (p (c-a)))
    rw [projectedArea_hexAxesMap,map_sub,map_sub]
    rw [map_sub,map_sub,planarTurn_triple_rev] at h₀
    linarith only [h₀]
  have neq (x y : E) (hxy : K x<K y) : x≠y := fun he => hxy.ne (congrArg K he)
  exact ⟨hhex,fun γ hγ hGU hGD => F.hex_orientation_nonneg_of_center_pos B C γ hγ hGU hGD
    ha hb hc (neq b a hab').symm (neq c b hbc').symm (neq c a (hbc'.trans hab')) hhex⟩

end TruthMines.FewDistances.ThreeDistance64
