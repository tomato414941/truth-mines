module

public import TruthMines.Results.VacuumOneSidedObstruction.Reference
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # The reference leg is stationary to first order on the wave axis -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

theorem vacuum_restrict {g : MetricField} {U V : Set Vec} (h : vacuum g U)
    (ho : IsOpen V) (hs : V ⊆ U) : vacuum g V :=
  ⟨ho,fun i j => (h.2.1 i j).mono hs,fun q hq => h.2.2 q (hs hq)⟩

variable {w : Profile}

theorem zeta_zero (h : Centered w) : zeta w center = 0 := by simp [zeta,h.time]

theorem speed_one (h : Centered w) : speed w center = 1 := by
  simp [speed,zeta_zero h]

theorem center_window (h : Centered w) : center ∈ window w :=
  ⟨center_mem,by simp [zeta_zero h]⟩

theorem ref_adm (h : Centered w) : Admissible (metric w) (reference w) center :=
  ⟨window w,clock,vacuum_restrict (is_vacuum w) (open_window w) (fun _ hp => hp.1),
    center_window h,reference_slicing w⟩

theorem ref_center (h : Centered w) : reference w center = basis := by
  rw [reference,zeta_zero h,h.scl,speed_one h]
  norm_num [legs,basis,ex,ey]

theorem clock_unit (h : Centered w) : along (reference w) 0 clock center = 1 := by
  simp [along_clock,zeta_zero h,speed_one h]

theorem ref_time_rate (h : Centered w) (j i : I) :
    dx j (fun q => reference w q 0 i) center = 0 := by
  have hz : Rate center j (zeta w) 0 := by
    refine (((const_rate center j 2).mul (r_rate center j)).mul (b_rate w center j)).eq ?_
    simp [h.time,h.db_zero]
  have hn : 1 + zeta w center ≠ 0 := (center_window h).2.ne'
  have hh : Rate center j (speed w) 0 := by
    refine (((const_rate center j 1).add hz).sqrt hn).eq ?_
    simp
  have hi : Rate center j (fun q => (speed w q)⁻¹) 0 :=
    (hh.inv (speed_pos w (center_window h)).ne').eq (by simp)
  have hb := (hz.add (const_rate center j (1/2))).mul hi
  have hb' := hb.eq (b := 0) (by simp)
  fin_cases i
  · exact hi.value
  · exact hb'.value
  · exact (const_rate center j 0).value
  · exact (const_rate center j 0).value

theorem normal_stationary (h : Centered w) (a i : I) :
    along (reference w) a (fun q => reference w q 0 i) center = 0 := by
  simp [at_leg,ref_time_rate h]

end RT

end TruthMines.Results.VacuumOneSidedObstruction
