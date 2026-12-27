module

public import TruthMines.Results.VacuumOneSidedObstruction.ChangedJet

/-! # The unaltered curvature, time and inverse lapse -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace Clock

open RT

variable {g : MetricField} {p : Vec} {s f : Vec → ℝ}
  {E A : BasisField} {n : ℕ} {v : Vec} {c : ℝ}

theorem read_speed (g : MetricField) (s : Vec → ℝ) (E : BasisField) :
    along E 0 s = fun q => jet g s E 1 q ![0] := by
  ext p
  have he (i : I) :
      express (E p) (part (derivative g s 1 p) i) ![] = dx i s p := by
    simp [express,part,first]
  rw [at_leg,jet,show ![0] = Fin.cons (0:I) ![] from rfl,express_at]
  simp only [he]

theorem Shift.changed_speed (h : Shift g p s E v c n f A) (hn : 2 < n) (a : I) :
    ChangeAt p (E p a) (along E 0 s) (along A 0 (s+f)) 0 := by
  rw [read_speed g,read_speed g]
  have hd := h.below_rate hn (m := 1) hn a
  exact (hd.linear (ContinuousLinearMap.proj ![0] : ArrayR 1 →L[ℝ] ℝ)).eq (map_zero _)

theorem Shift.changed_log (h : Shift g p s E v c n f A) (hn : 2 < n) (a : I) :
    ChangeAt p (E p a) (Real.log ∘ along E 0 s) (Real.log ∘ along A 0 (s+f)) 0 := by
  obtain ⟨_,_,hp,he⟩ := h.old
  exact (h.changed_speed hn a).log (he.2.2 p hp).2.1

theorem Shift.changed_time (h : Shift g p s E v c n f A) (hn : 2 < n) (a : I) :
    ChangeAt p (E p a) s (s+f) 0 := by
  obtain ⟨_,hg,hp,he⟩ := h.old
  have hd := (rate_local hg.1 hp he.1 0).diff
  refine ⟨hd,hd.add (h.smooth.differentiable (by simp) _),h.time (by omega),?_⟩
  rw [add_zero]
  exact fixed_leg hg he hp h.smooth (first_zero (h.before 1 (by omega))) _

theorem Shift.changed_data (h : Shift g p s E v c n f A) (hn : 2 < n) (k : ℕ) (a : I) :
    ChangeAt p (E p a) (record k g E) (record k g A) 0 := by
  have ho := h.old.admitted
  have ha := h.current.admitted
  refine ⟨ho.smooth k,ha.smooth k,(h.fixed hn).record_eq k,?_⟩
  rw [(h.fixed hn).measure ho ha k a]
  congr 1
  funext j l
  simp [Wave.move,action]

end Clock

end TruthMines.Results.VacuumOneSidedObstruction
