module

public import TruthMines.Results.VacuumOneSidedObstruction.Prepared
public import TruthMines.Results.VacuumOneSidedObstruction.Comparison

/-! # Freezing the value and lapse at the observation point -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace Clock

open Wave RT

variable {k : ℕ} {g : MetricField} {p : Vec} {s : Vec → ℝ} {E : BasisField}

def fixed (T : Data k) : Reading k 0 := (T,1,0,0)
def velocity (k : ℕ) (a : I) : Reading k 0 := (0,if a = 0 then 1 else 0,0,0)

theorem fixed_smooth (k : ℕ) : ContDiff ℝ 1 (fixed (k := k)) :=
  contDiff_id.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_const))

theorem read_zero (k : ℕ) (g : MetricField) (s : Vec → ℝ) (E : BasisField) :
    readout k 0 g s E =
      fun q => (record k g E q,s q,Real.log (along E 0 s q),(0 : Higher 0)) := by
  funext q
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => Fin.elim0 i)))

theorem variation_clock (h : Prepared g E p s) (a : I) :
    ChangeAt p (E p a) (fun _ => (1:ℝ)) s (if a = 0 then 1 else 0) := by
  obtain ⟨_,hg,hp,he⟩ := h.slice
  refine ⟨differentiableAt_const _,(rate_local hg.1 hp he.1 0).diff,h.value,?_⟩
  have he' : along E a s p = if a = 0 then 1 else 0 := by
    by_cases ha : a = 0
    · simp [ha,h.speed]
    · simp [ha,(he.2.2 p hp).2.2 _ ha]
  simpa [along] using he'

theorem variation_lapse (h : Prepared g E p s) (a : I) :
    ChangeAt p (E p a) (fun _ => (0:ℝ)) (Real.log ∘ along E 0 s) 0 := by
  obtain ⟨_,hg,hp,he⟩ := h.slice
  have hn : ChangeAt p (E p a) (fun _ => (1:ℝ)) (along E 0 s) 0 := by
    refine ⟨differentiableAt_const _,
      (rate_local hg.1 hp (smooth_leg hg.1 he.2.1 he.1 0) 0).diff,h.speed,?_⟩
    rw [directional]
    simp [h.flat]
  simpa [Function.comp_def] using hn.log zero_lt_one

theorem variation (h : Prepared g E p s) (a : I) (k : ℕ) :
    ChangeAt p (E p a) (fixed ∘ record k g E) (readout k 0 g s E) (velocity k a) := by
  rw [read_zero]
  have hr := h.slice.admitted.smooth k
  have hr' : ChangeAt p (E p a) (record k g E) (record k g E) 0 :=
    ⟨hr,hr,rfl,by simp⟩
  have hz : ChangeAt p (E p a) (fun _ => (0 : Higher 0)) (fun _ => (0 : Higher 0)) 0 :=
    ⟨differentiableAt_const _,differentiableAt_const _,rfl,by simp⟩
  exact hr'.paired ((variation_clock h a).paired ((variation_lapse h a).paired hz))

end Clock

end TruthMines.Results.VacuumOneSidedObstruction
