module

public import TruthMines.Results.VacuumOneSidedObstruction.Profiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # A common metric and connection at the observation point -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

def canonical : Jet := ⟨1,1,0,0,0,0,0,0⟩

structure Centered (w : Profile) : Prop where
  value : w.f center = 0
  data : jet w center = canonical

theorem Centered.time {w : Profile} (h : Centered w) : b w center = 0 :=
  congrArg Jet.b h.data
theorem Centered.gx {w : Profile} (h : Centered w) : x w center = 0 :=
  congrArg Jet.x h.data
theorem Centered.gy {w : Profile} (h : Centered w) : y w center = 0 :=
  congrArg Jet.y h.data
theorem Centered.scl {w : Profile} (h : Centered w) : scale w center = 1 := by
  rw [scale,h.value]
  norm_num [r,center]

theorem Centered.db_zero {w : Profile} (h : Centered w) (i : I) :
    db (jet w center) i = 0 := by
  rw [h.data]
  fin_cases i <;> rfl

@[simp] theorem angular_center (d : Mode) : angular d center = 0 := by norm_num [angular,center]
@[simp] theorem gx_center (d : Mode) : gx d center = 0 := by norm_num [gx,center]
@[simp] theorem gy_center (d : Mode) : gy d center = 0 := by norm_num [gy,center]

theorem sample_centered (m : ℕ) (d e : Mode) : Centered (sample m d e) := by
  have hf : (sample m d e).f = combine (m+1) d e angular := rfl
  have hz : (sample m d e).f center = 0 := by simp [hf,combine]
  have hc : c (sample m d e) center = 0 := by
    rw [c,sample_b]
    have h := ((rate_of_smooth (mono_smooth m) center 0).mul (angular_rate d center 0)).add
      ((mono_rate m center 0).mul (angular_rate e center 0))
    have he := h.value
    simp only [angular_center,gx_center,gy_center,mul_zero,zero_mul,add_zero] at he
    exact he
  have hs : size (sample m d e) center = 1 := by
    rw [size,scale,hz]
    norm_num [center,r]
  refine ⟨hz,?_⟩
  rw [jet,hs,hc,sample_u,sample_v,sample_b,x,y,hf,combine_x,combine_y]
  simp [combine]
  rfl

end RT

end TruthMines.Results.VacuumOneSidedObstruction
