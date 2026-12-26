module

public import TruthMines.Results.VacuumOpticalContinuation.Statement.Foliation

/-! # Volume preserving packing of the flat test slab -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumOpticalContinuation
local notation "I₄" => 𝓘(ℝ, V)
namespace Transit

def unpack : V ≃ₜ Param where
  toFun y := (y 0, (y 2,y 3),y 1)
  invFun z := WithLp.toLp 2 ![z.1,z.2.2,z.2.1.1,z.2.1.2]
  left_inv := by intro y;ext i;fin_cases i <;> rfl
  right_inv := by intro z; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi ?_)
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd.snd
    · exact continuous_snd.fst.fst
    · exact continuous_snd.fst.snd

theorem unpack_volume : MeasurePreserving unpack volume volume := by
  have h0 := MeasurePreserving.id (volume : Measure ℝ)
  have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).comp
    (PiLp.volume_preserving_ofLp (Fin 4))
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 : MeasurePreserving (@Prod.swap ℝ Angle) volume volume := Measure.measurePreserving_swap
  have h4 := h3.comp ((h0.prod (volume_preserving_finTwoArrow ℝ)).comp h2)
  exact (h0.prod h4).comp h1

theorem pack_volume : MeasurePreserving unpack.symm volume volume :=
  MeasurePreserving.symm unpack.toMeasurableEquiv unpack_volume

end Transit

end TruthMines.Results.VacuumOpticalContinuation
