module

public import TruthMines.Results.VacuumOneSidedObstruction.DerivativeRules
import Mathlib.Tactic.Module

/-! # Exact two-term expansion with a smooth remainder at arbitrary order -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

variable {m j : ℕ} {g : MetricField} {A B : TensorField (4+m)}

def up {l : ℕ} (g : MetricField) (T S : TensorField l) := prepend S + nextRow g T

structure Expansion (g : MetricField) (m j : ℕ) (A B : TensorField (4+m)) : Prop where
  leading : Reg domain A
  second : Reg domain B
  eqn : ∃ R : TensorField (4+m), Reg domain R ∧ EqOn (curvature g m)
    (withTime (mono j) A + withTime (mono (j+1)) B + withTime (mono (j+2)) R) domain

theorem expand_base {A₀ B₀ : TensorField 4} (ha : Reg domain A₀) (hb : Reg domain B₀)
    (he : ∀ p ∈ domain, base g p = mono j p • A₀ p + mono (j+1) p • B₀ p) :
    Expansion g 0 j A₀ B₀ := by
  refine ⟨ha,hb,0,fun _ => contDiffOn_const,?_⟩
  intro p hp
  simp [curvature,he p hp,withTime]

theorem Expansion.step (hg : vacuum g domain) (h : Expansion g m (j+1) A B) :
    Expansion g (m+1) j (prepend A) (up g A B) := by
  have ha := h.leading
  have hb := h.second
  obtain ⟨R,hr,he⟩ := h.eqn
  refine ⟨reg_prepend ha, reg_sum (reg_prepend hb) (reg_next hg ha),
    nextRow g B + prepend R + withTime (ratio (j+2)) (nextRow g R),
    reg_sum (reg_sum (reg_next hg hb) (reg_prepend hr))
      (reg_withTime (ratio_smooth _) (reg_next hg hr)),?_⟩
  intro p hp
  rw [curvature, next_congr g he hp,
    next_sum g (reg_sum (reg_withTime (mono_smooth _) ha)
      (reg_withTime (mono_smooth _) hb)) (reg_withTime (mono_smooth _) hr) hp,
    next_sum g (reg_withTime (mono_smooth _) ha) (reg_withTime (mono_smooth _) hb) hp,
    next_time g ha hp,next_time g hb hp,next_time g hr hp,mono_succ (j+2)]
  simp only [Pi.add_apply,up,withTime]
  module

theorem Expansion.before (h : Expansion g m (j+1) A B) : curvature g m center = 0 := by
  obtain ⟨R,_,he⟩ := h.eqn
  rw [he center_mem]
  simp [withTime]

theorem Expansion.final (h : Expansion g m 0 A B) :
    curvature g m center = A center ∧ curvature g (m+1) center = up g A B center := by
  have ha := h.leading
  have hb := h.second
  obtain ⟨R,hr,he⟩ := h.eqn
  constructor
  · rw [he center_mem]
    simp [withTime]
  · rw [curvature, next_congr g he center_mem,
      next_sum g (reg_sum (reg_withTime (mono_smooth _) ha)
        (reg_withTime (mono_smooth _) hb)) (reg_withTime (mono_smooth _) hr) center_mem,
      next_sum g (reg_withTime (mono_smooth _) ha) (reg_withTime (mono_smooth _) hb) center_mem,
      next_const, next_time g hb center_mem, next_time g hr center_mem]
    simp [up,add_comm]

end RT

end TruthMines.Results.VacuumOneSidedObstruction
