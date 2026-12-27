module

public import TruthMines.Core.Geometry.Lorentzian.Horizon.KomarLocal

/-! # Vanishing of the exterior derivative along a smooth submanifold

The null normal one-form vanishes after pullback to the embedded horizon.
The native exterior derivative vanishes after pullback as well. The proof
uses Mathlib's exterior derivative pullback theorem in actual charts, with
the genuine manifold differential composed on both sides.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle Filter IsManifold
open scoped ContDiff Manifold Topology
namespace TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Hodge
variable {X E S M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace X] [CompleteSpace E]
  [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]
  [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ,X) ∞ S]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "Iₛ" => 𝓘(ℝ,X)
local notation "Iₘ" => 𝓘(ℝ,E)

/-- Actual pullback zero implies actual exterior derivative pullback zero,
in every finite degree, for arbitrary smooth maps of boundaryless manifolds.
The pullback hypothesis is pointwise and no smooth coordinate proxy is
assumed. -/
theorem exteriorDerivative_pullback_eq_zero {k : ℕ} (A : CoefficientSmoothForm E M ℝ k)
    (f : S → M) (hf : ContMDiff Iₛ Iₘ ∞ f)
    (hzero : ∀ s : S, (A.field (f s)).compContinuousLinearMap (mfderiv Iₛ Iₘ f s) = 0)
    (s : S) : (A.exteriorDerivative.field (f s)).compContinuousLinearMap (mfderiv Iₛ Iₘ f s) = 0 := by
  let c := chartAt X s
  let d := chartAt E (f s)
  let y := c s
  let F : X → E := d ∘ f ∘ c.symm
  have hc : c ∈ IsManifold.maximalAtlas Iₛ ∞ S := chart_mem_maximalAtlas _
  have hd : d ∈ IsManifold.maximalAtlas Iₘ ∞ M := chart_mem_maximalAtlas _
  have hs : s ∈ c.source := mem_chart_source X s
  have hfs : f s ∈ d.source := mem_chart_source E (f s)
  have hy : y ∈ c.target := c.map_source hs
  let V := c.target ∩ (f ∘ c.symm) ⁻¹' d.source
  have hyV : y ∈ V := ⟨hy, by change f (c.symm (c s)) ∈ d.source; rwa [c.left_inv hs]⟩
  have hV (w : X) (hw : w ∈ V) : V ∈ 𝓝 w := by
    have h₁ : ContinuousAt (c.symm : X → S) w := c.continuousAt_symm hw.1
    have h₂ : ContinuousAt (f ∘ c.symm) w := hf.continuous.continuousAt.comp h₁
    exact inter_mem (c.open_target.mem_nhds hw.1) (h₂ (d.open_source.mem_nhds hw.2))
  have hFc (w : X) (hw : w ∈ V) : ContMDiffAt Iₛ Iₘ ∞ (f ∘ c.symm) w :=
    hf.contMDiffAt.comp w (contMDiffAt_symm_of_mem_maximalAtlas hc hw.1)
  have hF (w : X) (hw : w ∈ V) : ContDiffAt ℝ ∞ F w :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas hd hw.2).comp w (hFc w hw))
  have hFDeriv (w : X) (hw : w ∈ V) :
      fderiv ℝ F w = (mfderiv Iₘ Iₘ (d : M → E) (f (c.symm w))).comp
        ((mfderiv Iₛ Iₘ f (c.symm w)).comp (mfderiv Iₛ Iₛ (c.symm : X → S) w)) := by
    have h₁ := mfderiv_comp w
      ((contMDiffAt_of_mem_maximalAtlas hd hw.2).mdifferentiableAt (by simp))
      ((hFc w hw).mdifferentiableAt (by simp))
    have h₂ := mfderiv_comp w (hf.contMDiffAt.mdifferentiableAt (by simp))
      ((contMDiffAt_symm_of_mem_maximalAtlas hc hw.1).mdifferentiableAt (by simp))
    change mfderiv Iₛ Iₘ F w = _ at h₁
    rw [mfderiv_eq_fderiv,h₂] at h₁
    exact h₁
  have hchartZero : (fun w => (chartForm A.field (f s) (F w)).compContinuousLinearMap
      (fderiv ℝ F w)) =ᶠ[𝓝 y] (fun _ => 0) := by
    filter_upwards [hV y hyV] with w hw
    apply ContinuousAlternatingMap.ext
    intro v
    have e := congrArg (fun B : (TangentSpace Iₛ (c.symm w)) [⋀^Fin k]→L[ℝ] ℝ =>
      B (fun i => mfderiv Iₛ Iₛ (c.symm : X → S) w (v i))) (hzero (c.symm w))
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      zero_apply] at e ⊢
    change chartForm A.field (f s) (d (f (c.symm w))) (fun i => fderiv ℝ F w (v i)) = 0
    have ev : (fun i => fderiv ℝ F w (v i)) =
        fun i => mfderiv Iₘ Iₘ (d : M → E) (f (c.symm w))
          (mfderiv Iₛ Iₘ f (c.symm w) (mfderiv Iₛ Iₛ (c.symm : X → S) w (v i))) := by
      funext i
      exact DFunLike.congr_fun (hFDeriv w hw) (v i)
    rw [ev]
    exact (chartForm_at A.field (f s) (f (c.symm w)) hw.2
      (fun i => mfderiv Iₛ Iₘ f (c.symm w) (mfderiv Iₛ Iₛ (c.symm : X → S) w (v i)))).trans e
  have hex := hchartZero.extDeriv_eq
  have htarget : F y ∈ d.target := d.map_source hyV.2
  have hω : DifferentiableAt ℝ (chartForm A.field (f s)) (F y) :=
    (A.contDiffAt_chartForm (f s) htarget).differentiableAt (by simp)
  rw [extDeriv_pullback (f := F) (ω := chartForm A.field (f s)) hω (hF y hyV) (by simp)] at hex
  have hz : extDeriv (fun _ : X => (0 : X [⋀^Fin k]→L[ℝ] ℝ)) y = 0 := by simp [extDeriv]
  rw [hz] at hex
  have hFy : F y = d (f s) := by change d (f (c.symm (c s))) = _; rw [c.left_inv hs]
  have hcompose' : (fderiv ℝ F y).comp (mfderiv Iₛ Iₛ (c : S → X) s) =
      (mfderiv Iₘ Iₘ (d : M → E) (f s)).comp (mfderiv Iₛ Iₘ f s) := by
    have he : F ∘ c =ᶠ[𝓝 s] d ∘ f := by
      filter_upwards [c.open_source.mem_nhds hs] with q hq
      exact congrArg (fun z => d (f z)) (c.left_inv hq)
    have h₁ := mfderiv_comp s ((contMDiffAt_iff_contDiffAt.mpr (hF y hyV)).mdifferentiableAt (by simp))
      ((contMDiffAt_of_mem_maximalAtlas hc hs).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, he.mfderiv_eq (I := Iₛ) (I' := Iₘ)] at h₁
    have h₂ := mfderiv_comp s ((contMDiffAt_of_mem_maximalAtlas hd hfs).mdifferentiableAt (by simp))
      (hf.contMDiffAt.mdifferentiableAt (by simp))
    exact h₁.symm.trans h₂
  apply ContinuousAlternatingMap.ext
  intro v
  have h := congrArg (fun B : X [⋀^Fin (k+1)]→L[ℝ] ℝ =>
    B (fun i => mfderiv Iₛ Iₛ (c : S → X) s (v i))) hex
  change (extDeriv (chartForm A.field (f s)) (d (f s)))
    (fun i => mfderiv Iₘ Iₘ (d : M → E) (f s) (mfderiv Iₛ Iₘ f s (v i))) = 0
  rw [hFy] at h
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,zero_apply] at h
  have e := congrArg (fun L : TangentSpace Iₛ s →L[ℝ] E => fun i => L (v i)) hcompose'
  simp only [ContinuousLinearMap.comp_apply] at e
  rwa [e] at h

end TruthMines.Core.Geometry.Lorentzian
