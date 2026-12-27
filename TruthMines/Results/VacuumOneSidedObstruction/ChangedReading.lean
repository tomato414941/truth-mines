module

public import TruthMines.Results.VacuumOneSidedObstruction.ChangedLow
public import TruthMines.Results.VacuumOneSidedObstruction.Reading

/-! # The value and first derivative of the entire observation -/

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
variable {k r : ℕ}

theorem Shift.read_eq (h : Shift g p s E v c n f A) (k r : ℕ) (hn : r+1 < n) :
    readout k r g (s+f) A p = readout k r g s E p := by
  refine Prod.ext ?_ (Prod.ext (h.time (by omega))
    (Prod.ext (congrArg Real.log (h.speed (by omega))) ?_))
  · funext i
    simp only [readout,record,h.same]
  · funext i
    exact congrArg (sym (i.val+2)) (h.jet_eq (m := i.val+2) (by omega))

theorem Shift.read_top (h : Shift g p s E v c (r+2) f A) {T : ArrayR (r+2)}
    {x : Reading k r} (he : readout k (r+1) g s E p = append x T) :
    readout k (r+1) g (s+f) A p = append x (T + c • power (r+2) v) := by
  rw [readout_succ] at he ⊢
  have hx : readout k r g s E p = x := by
    have h1 := congrArg Prod.fst he
    have h2 := congrArg (fun z => z.2.1) he
    have h3 := congrArg (fun z => z.2.2.1) he
    refine Prod.ext h1 (Prod.ext h2 (Prod.ext h3 ?_))
    funext i
    have h' := congrArg (fun z => z.2.2.2 i.castSucc) he
    simpa only [append_cast] using h'
  have hl : sym (r+2) (jet g s E (r+2) p) = T := by
    have h' := congrArg (fun z => z.2.2.2 (Fin.last r)) he
    simpa only [append_last,jet] using h'
  rw [h.read_eq k r (by omega),hx]
  change append x (sym (r+2) (jet g (s+f) A (r+2) p)) = _
  rw [h.jet_top,map_add,map_smul,sym_power,hl]

theorem Shift.higher_rate (h : Shift g p s E v c (r+3) f A) (a : I) :
    ChangeAt p (E p a)
      (fun q => (readout k (r+1) g s E q).2.2.2)
      (fun q => (readout k (r+1) g (s+f) A q).2.2.2)
      (lastMap k r ((c*v a) • power (r+2) v)).2.2.2 := by
  apply ChangeAt.family
  intro i
  rw [lastMap_apply]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [append_last]
    exact ((h.last_rate (by omega) a).linear (sym (r+2))).eq (by rw [map_smul,sym_power])
  · rw [append_cast]
    exact ((h.below_rate (m := j.val+2) (by omega) (by omega) a).linear
      (sym (j.val+2))).eq (map_zero _)

theorem Shift.readout_rate (h : Shift g p s E v c (r+3) f A) (k : ℕ) (a : I) :
    ChangeAt p (E p a) (readout k (r+1) g s E) (readout k (r+1) g (s+f) A)
      (lastMap k r ((c*v a) • power (r+2) v)) :=
  (h.changed_data (by omega) k a).paired ((h.changed_time (by omega) a).paired
    ((h.changed_log (by omega) a).paired (h.higher_rate a)))

end Clock

end TruthMines.Results.VacuumOneSidedObstruction
