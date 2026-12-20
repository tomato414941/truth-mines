import TruthMines.MarcusDeOliveiraOrderFour.CyclicPhysical
import TruthMines.MarcusDeOliveiraOrderFour.Limits
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Five negative directions also exclude repeated quartets -/

namespace TruthMines.MarcusDeOliveiraOrderFour
open Filter
open scoped Topology

private theorem no_gram_negative_on_unit_sphere (M : Matrix (Fin 6) (Fin 6) ℝ)
    (E : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ))
    (hn : ∀ x ∈ Metric.sphere (0 : Fin 5 → ℝ) 1,
      (∑ i, ∑ j, E x i * E x j * M i j)<0)
    (η : ℂ) (z : Fin 6 → Spin) : M ≠ realGram η z := by
  intro he
  subst M
  let f := (firstRowMap z).comp E
  have hf : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hnorm : ‖x-y‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
    let v := (‖x-y‖⁻¹:ℝ) • (x-y)
    have hv : v ∈ Metric.sphere (0 : Fin 5 → ℝ) 1 := by
      simp [v,norm_smul,hnorm]
    have hk : firstRowMap z (E v)=0 := by
      change f ((‖x-y‖⁻¹:ℝ) • (x-y))=0
      rw [map_smul,map_sub,hxy,sub_self,smul_zero]
    have hg:=gramValue_eq_zero_of_firstRow η z (E v) hk
    exact (ne_of_lt (hn v hv)) hg
  have hh:=LinearMap.finrank_le_finrank_of_injective hf
  norm_num at hh

/-- A strict five-plane in the given six coordinates forbids a spectral
equality, for all quartets including those with repeated entries. -/
theorem five_negative_excludes_all_projected (M : Matrix (Fin 6) (Fin 6) ℝ)
    (E : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ))
    (hn : ∀ x : Fin 5 → ℝ, x≠0 → (∑ i, ∑ j, E x i * E x j * M i j)<0)
    (a b : Quartet) (η : ℂ) :
    ¬∀ i j : Fin 6, M i j =
      projectedPencil η (differenceProducts a b) (cyclicMatrixIndex i) (cyclicMatrixIndex j) := by
  intro he
  let T (t : ℂ) := projectedPencil η (differenceProducts (perturbQuartet a t) (perturbQuartet b t))
  let G (t : ℂ) (x : Fin 5 → ℝ) :=
    ∑ i, ∑ j, E x i * E x j * T t (cyclicMatrixIndex i) (cyclicMatrixIndex j)
  have hE : Continuous (fun v : ℂ × (Fin 5 → ℝ) => E v.2) :=
    E.continuous_of_finiteDimensional.comp continuous_snd
  have hT : Continuous (fun v : ℂ × (Fin 5 → ℝ) => T v.1) :=
    (continuous_projectedPencil_perturb a b η).comp continuous_fst
  have hG : Continuous (fun v : ℂ × (Fin 5 → ℝ) => G v.1 v.2) := by
    dsimp only [G]
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact (((continuous_apply i).comp hE).mul ((continuous_apply j).comp hE)).mul
      ((continuous_apply (cyclicMatrixIndex j)).comp ((continuous_apply (cyclicMatrixIndex i)).comp hT))
  have hzero (x : Fin 5 → ℝ) (hx : x ∈ Metric.sphere (0 : Fin 5 → ℝ) 1) :
      G 0 x < 0 := by
    have hx' : x≠0 := by
      intro hh
      subst x
      simp at hx
    simpa only [G,T,perturbQuartet_zero,←he] using hn x hx'
  have hnear : ∀ᶠ t : ℂ in 𝓝 0, ∀ x ∈ Metric.sphere (0 : Fin 5 → ℝ) 1, G t x<0 := by
    apply (isCompact_sphere (0 : Fin 5 → ℝ) 1).eventually_forall_of_forall_eventually
    intro x hx
    exact hG.continuousAt.tendsto.eventually_lt tendsto_const_nhds (hzero x hx)
  obtain ⟨t,ha,hb,hunit⟩ := ((eventually_quartetWeight_nonzero a).and
    ((eventually_quartetWeight_nonzero b).and (hnear.filter_mono nhdsWithin_le_nhds))).exists
  let N : Matrix (Fin 6) (Fin 6) ℝ := fun i j => T t (cyclicMatrixIndex i) (cyclicMatrixIndex j)
  let z : Fin 6 → Spin := fun i => spinColumn (perturbQuartet a t) (perturbQuartet b t) (cyclicMatrixIndex i)
  let φ:=η*6/(quartetWeight (perturbQuartet a t)*quartetWeight (perturbQuartet b t))
  apply no_gram_negative_on_unit_sphere N E hunit φ z
  ext i j
  change projectedPencil η (differenceProducts (perturbQuartet a t) (perturbQuartet b t))
    (cyclicMatrixIndex i) (cyclicMatrixIndex j) = _
  rw [projectedPencil_eq_realGram _ _ η (mul_ne_zero ha hb)]
  rfl

/-- Actual physical cost and the actual complex spectral pencil are incompatible
throughout the equal-singleton family, including repeated spectral entries. -/
theorem physical_equal_singleton_excludes_all (q r : RQuartet)
    (hq : quaternionNormSq q=1) (hr : quaternionNormSq r=1)
    (s A B C : ℝ) (p z : Fin 3 → ℝ) (hs : 0≤s)
    (hA : 0≤A) (hB : 0≤B) (hC : 0≤C) (hBA : B≤A) (hCA : C≤A)
    (hp : ∀ i,0≤p i) (hz : ∀ i,0≤z i) (a b : Quartet) (η : ℂ) :
    let L:=1+4*s
    let d : Fin 3 → ℝ := ![L*A,L*B,L*C]
    actualCyclicCost (realTransition q r) s d p z < physicalCenter (realTransition q r) →
    ¬∀ i j : Fin 6, (vertexPencil (pricedCyclicGap (equalSingletonPrices s d p z))
      (cyclicMatrixIndex i) (cyclicMatrixIndex j)).re =
      projectedPencil η (differenceProducts a b) (cyclicMatrixIndex i) (cyclicMatrixIndex j) := by
  dsimp only
  intro hbad
  let L:=1+4*s
  let prices:=equalSingletonPrices s ![L*A,L*B,L*C] p z
  let M : Matrix (Fin 6) (Fin 6) ℝ := fun i j =>
    (vertexPencil (pricedCyclicGap prices) (cyclicMatrixIndex i) (cyclicMatrixIndex j)).re
  have hbudget := physical_cyclic_scaled_budget q r hq hr s A B C p z
    hs hA hB hC hBA hCA hp hz hbad
  obtain ⟨l,hl⟩ := cyclic_five_negative L A B C p z (by dsimp [L];positivity)
    hA hB hC hp hz hbudget
  apply five_negative_excludes_all_projected M (cyclicPlaneMap l) _ a b η
  intro t ht
  dsimp only [M]
  rw [pricedCyclicGap_value,equalSingletonPrices_form]
  exact mul_neg_of_pos_of_neg (by norm_num) (hl t ht)

end TruthMines.MarcusDeOliveiraOrderFour
