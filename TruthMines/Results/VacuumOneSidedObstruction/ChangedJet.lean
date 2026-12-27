module

public import TruthMines.Results.VacuumOneSidedObstruction.ClockDerivative

/-! # Effect of the prescribed clock change on each order -/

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

theorem Shift.jet_eq (h : Shift g p s E v c n f A) {m : ℕ} (hm : m < n) :
    jet g (s+f) A m p = jet g s E m p := by
  obtain ⟨_,hg,hp,he⟩ := h.old
  rw [add_jet hg he.1 h.smooth.contDiffOn m hp]
  simp [jet,h.same,h.before m hm]

theorem Shift.jet_top (h : Shift g p s E v c n f A) :
    jet g (s+f) A n p = jet g s E n p + c • power n v := by
  obtain ⟨_,hg,hp,he⟩ := h.old
  rw [add_jet hg he.1 h.smooth.contDiffOn n hp]
  simp only [jet,h.same,h.top]

theorem Shift.jet_rate (h : Shift g p s E v c n f A) (hn : 2 < n)
    {m : ℕ} (hm : m < n) (a : I) :
    ChangeAt p (E p a) (jet g s E m) (jet g (s+f) A m) (part (jet g f E (m+1) p) a) := by
  have ht := h.fixed hn
  have hf := h.current.admitted.frame
  obtain ⟨U,hg,hp,he⟩ := h.old
  obtain ⟨V,hv,hq,ha⟩ := h.current
  have h0 : FrameDiff E p := h.old.admitted.frame
  have hor := diff_jet hg hp he.1 he.2.1 m
  have hpr := diff_jet hv hq ha.1 ha.2.1 m
  have hdf := diff_jet hg hp h.smooth.contDiffOn he.2.1 m
  apply ChangeAt.family
  intro l
  refine ⟨hor l,hpr l,congrFun (h.jet_eq hm) l,?_⟩
  have hd (r : Slots m) : DifferentiableAt ℝ (fun q => derivative g (s+f) m q r) p :=
    (rate_local hv.1 hq (regular_derivative hv ha.1 m r) 0).diff
  have hc := express_change hd h0 hf h.same (ht.rates a) l
  have hzero : action (r := m) (0 : Frame) (jet g (s+f) E m p) = 0 := by ext; simp [action]
  change fderiv ℝ (fun q => jet g (s+f) A m q l) p (E p a) =
    fderiv ℝ (fun q => jet g (s+f) E m q l) p (E p a) +
      action (0 : Frame) (jet g (s+f) E m p) l at hc
  have HE : (fun q => jet g (s+f) E m q l) =ᶠ[𝓝 p]
      (fun q => jet g s E m q l + jet g f E m q l) :=
    Filter.mem_of_superset (hg.1.mem_nhds hp) fun _ hu =>
      congrFun (add_jet (E := E) hg he.1 h.smooth.contDiffOn m hu) _
  rw [hc,hzero,Pi.zero_apply,add_zero,HE.fderiv_eq,fderiv_fun_add (hor l) (hdf l),
    add_apply,jet_zero_rate hg hp h.smooth.contDiffOn h0 m (h.before m hm)]

theorem Shift.below_rate (h : Shift g p s E v c n f A) (hn : 2 < n)
    {m : ℕ} (hm : m+1 < n) (a : I) :
    ChangeAt p (E p a) (jet g s E m) (jet g (s+f) A m) 0 := by
  refine (h.jet_rate hn (m := m) (by omega) a).eq ?_
  ext l
  simp [part,jet,h.before _ hm]

theorem Shift.last_rate (h : Shift g p s E v c (n+1) f A) (hn : 2 < n+1) (a : I) :
    ChangeAt p (E p a) (jet g s E n) (jet g (s+f) A n) ((c*v a) • power n v) := by
  refine (h.jet_rate hn (Nat.lt_succ_self n) a).eq ?_
  ext l
  rw [part,jet,h.top,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,pure_shift]
  simp only [Fin.cons_zero,Fin.tail_cons,mul_assoc]

end Clock

end TruthMines.Results.VacuumOneSidedObstruction
