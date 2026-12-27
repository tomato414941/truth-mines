module

public import TruthMines.Results.VacuumOneSidedObstruction.Rate
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Directional calculus in a moving orthonormal basis -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

theorem Rate.sqrt {p : Vec} {i : I} {f : Vec → ℝ} {a : ℝ}
    (h : Rate p i f a) (hn : f p ≠ 0) :
    Rate p i (fun q => √(f q)) ((1/(2*√(f p)))*a) := by
  have hs := h.diff.hasFDerivAt.sqrt hn
  refine ⟨hs.differentiableAt,?_⟩
  change fderiv ℝ (fun q => √(f q)) p (axis i) = _
  rw [hs.fderiv,← h.value]
  rfl

theorem vector_split (v : Vec) : v = ∑ i, v i • axis i := by
  ext j
  simp [axis,Finset.sum_apply,Pi.single_apply]

theorem directional (f : Vec → ℝ) (p v : Vec) :
    fderiv ℝ f p v = ∑ i, v i * dx i f p := by
  conv_lhs => rw [vector_split v]
  simp only [map_sum,map_smul,dx,Coordinate.partialAlong,smul_eq_mul]

theorem at_leg (E : BasisField) (a : I) (t : Vec → ℝ) (p : Vec) :
    along E a t p = ∑ i, E p a i * dx i t p := directional _ _ _

theorem smooth_leg {U : Set Vec} {E : BasisField} {t : Vec → ℝ}
    (ho : IsOpen U) (he : ∀ a i, Smooth U fun q => E q a i) (ht : Smooth U t) (a : I) :
    Smooth U (along E a t) :=
  (ht.fderiv_of_isOpen ho (by simp)).clm_apply (contDiffOn_pi.mpr (he a))

theorem rate_local {U : Set Vec} {p : Vec} (ho : IsOpen U) (hp : p ∈ U)
    {f : Vec → ℝ} (hf : Smooth U f) (i : I) : Rate p i f (dx i f p) :=
  ⟨(hf.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp),rfl⟩

theorem rate_congr {p : Vec} {i : I} {f g : Vec → ℝ} {a : ℝ}
    (he : f =ᶠ[𝓝 p] g) (h : Rate p i f a) : Rate p i g a := by
  refine ⟨h.diff.congr_of_eventuallyEq he.symm,?_⟩
  simp only [← h.value,dx,Coordinate.partialAlong,he.fderiv_eq]

end RT

end TruthMines.Results.VacuumOneSidedObstruction
