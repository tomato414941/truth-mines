module

public import TruthMines.Results.VacuumOneSidedObstruction.JetPropagation
public import TruthMines.Results.VacuumOneSidedObstruction.Packing

/-! # Realization of the full finite curvature record in exact vacuum -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

open Wave

theorem jets_below (n : ℕ) (d e : Mode) (m : ℕ) (hm : m < n) :
    curvature (metric (sample n d e)) m center = 0 := by
  obtain ⟨_,_,h⟩ := matched n d e m (n-m-1+1) (by omega)
  exact h.expansion.before

theorem last_two (n : ℕ) (d e : Mode) :
    let g := metric (sample n d e)
    express basis (curvature g n center) = (-d.a) • V n ∧
    express basis (curvature g (n+1) center) = effect d e (n+1) := by
  obtain ⟨_,_,h⟩ := matched n d e n 0 (by simp)
  obtain ⟨h₁,h₂⟩ := h.expansion.final
  dsimp only
  rw [h₁,h₂]
  exact ⟨h.leading,step_effect h.change h.second⟩

/-- The expanding column contains both its top and its penultimate order.
All orders earlier than these vanish exactly. -/
theorem record_sample (n : ℕ) (d e : Mode) {E : BasisField} (he : E center = basis) :
    record (n+1) (metric (sample n d e)) E center =
      (-e.a) • high (V (n+1)) + d.a • spread (n+1)
        - d.h • high (U (n+1)) - d.l • high (Z (n+1)) := by
  funext j
  obtain ⟨h₁,h₂⟩ := last_two n d e
  by_cases hj : j.val = n+1
  · have heq : j = Fin.last (n+1) := Fin.ext hj
    subst j
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,record,he,Fin.val_last,h₂,high_last]
    simp [spread,effect]
  have hlt : j.val ≤ n := by omega
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,record,he,high_other _ _ hj,
    smul_zero,zero_add,sub_zero]
  by_cases hn : j.val = n
  · obtain ⟨j,hj'⟩ := j
    change j = n at hn
    subst j
    simp [spread,h₁]
  · rw [jets_below n d e j.val (by omega),express_zero]
    simp [spread,hj,hn]

end RT

end TruthMines.Results.VacuumOneSidedObstruction
