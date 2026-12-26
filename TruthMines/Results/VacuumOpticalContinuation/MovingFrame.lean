module

public import TruthMines.Results.VacuumOpticalContinuation.Moving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Alignment with the direction of expansion -/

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
open ConeExample AtlasConnection
open scoped RealInnerProductSpace
local notation "∂₀" => AtlasConnection.chosenFlat (E := V) (M := V)
local notation "T" => axes 0

namespace Moving
local notation "Z" => axes 1

theorem rest (x : V) : ∃ b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x),
    Adapted flat (O x) b ∧ b 1 = space x := by
  let u : V := O x
  let r := u + space x
  have h1 : η u r = -1 := by unfold r u;rw [map_add,unit,normal,add_zero]
  have h2 : η r r = 0 := by
    change η (u + space x) r = _
    rw [map_add η,add_apply,h1]
    unfold r
    rw [map_add,symm (space x) u]
    change -1 + (η (O x) (space x) + η (space x) (space x)) = _
    rw [normal,length]
    norm_num
  obtain ⟨b,f,e⟩ := null_basis (g := flat) (p := x) (R := r) (unit x) h2 h1
  refine ⟨b,f,?_⟩
  rw [f.1] at e
  let v : V := b 1
  exact (add_left_cancel (show u + space x = u + v from e)).symm

theorem rest_time (x : V) : time (O x) = c x := by
  change time (c x • T + s x • Z) = _
  simp [Zt]

theorem rest_speed (x : V) : rapidity (O x) = s x := by
  change η Z (c x • T + s x • Z) = _
  simp [ZT,ZZ]

variable {x : V} {b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x)}
  (hb : Adapted flat (O x) b) (h1 : b 1 = space x)

include hb h1 in
theorem alignment (i : Fin 3) :
    η (space x) (b i.succ) = (if i = 0 then 1 else 0) ∧
    time (b i.succ) = (if i = 0 then s x else 0) ∧
    rapidity (b i.succ) = (if i = 0 then c x else 0) := by
  have h : η (O x) (b i.succ) = 0 := by
    have h0 := hb.2 0 i.succ
    rw [hb.1] at h0
    exact h0.trans (by simp [Ne.symm (Fin.succ_ne_zero _)])
  have u : η (space x) (b i.succ) = (if i = 0 then 1 else 0) := by
    have h' := hb.2 1 i.succ
    rw [h1] at h'
    exact h'.trans (by fin_cases i <;> rfl)
  refine ⟨u,?_⟩
  change η (c x • T + s x • Z) _ = _ at h
  unfold space at u
  rw [map_add η,add_apply,map_smul,map_smul,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    T_form,← show rapidity = η Z from rfl] at h u
  have e := congrArg (· * time (b i.succ)) (xi x)
  have e' := congrArg (· * rapidity (b i.succ)) (xi x)
  split_ifs at u ⊢ <;> constructor <;> linarith only [e,e',
    congrArg (c x * ·) h,congrArg (s x * ·) h,congrArg (c x * ·) u,congrArg (s x * ·) u]

end Moving
end Transit

end TruthMines.Results.VacuumOpticalContinuation
