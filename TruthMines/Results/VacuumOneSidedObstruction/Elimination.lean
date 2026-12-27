module

public import TruthMines.Results.VacuumOneSidedObstruction.ClockProduction
public import TruthMines.Results.VacuumOneSidedObstruction.RankLines

/-! # Removal of a clock derivative on the realizable locus -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace Clock

variable {k r : ℕ} {J : Reading k (r+1) → Vec}

/-- Lower measurements are held fixed. There is no assumption on F at
clock and curvature combinations that cannot occur. -/
def fiber (x : Reading k r) : Set (ArrayR (r+2)) :=
  {T | ∃ g p s E, Slice g p s E ∧ readout k (r+1) g s E p = append x T}

theorem make_symbol (hj : ContDiff ℝ 1 J) (hd : detects J) (hb : bounded J)
    (x : Reading k r) : Symbol (fiber x) (J ∘ append x) := by
  constructor
  · intro T
    exact ((hj.differentiable one_ne_zero) _).comp T (append_rate x T).differentiableAt
  · rintro T ⟨g,p,s,E,hs,he⟩ v a
    obtain ⟨f,A,h⟩ := hs.prescribe v a (n := r+2) (by omega)
    exact ⟨g,p,s+f,A,h.current,h.read_top he⟩
  · rintro T ⟨g,p,s,E,⟨U,hg,hp,ha⟩,he⟩
    rw [Function.comp_apply,← he]
    exact (hd g U hg s E ha p hp).1
  · rintro T ⟨g,p,s,E,hs,he⟩ v
    rw [fderiv_comp _ (hj.differentiable one_ne_zero _) (append_rate x T).differentiableAt,
      (append_rate x T).fderiv,ContinuousLinearMap.comp_apply,← he]
    exact force_zero hs hj hb v

theorem remove_last (hj : ContDiff ℝ 1 J) (hd : detects J) (hb : bounded J)
    {g : MetricField} {p : Vec} {s : Vec → ℝ} {E : BasisField} (hs : Slice g p s E) :
    flux J g s E p = flux (J ∘ pad k r) g s E p := by
  let T := sym (r+2) (express (E p) (derivative g s (r+2) p))
  have ht : T ∈ fiber (readout k r g s E p) :=
    ⟨g,p,s,E,hs,readout_succ _ _ _ _ _ _⟩
  rw [flux,readout_succ,flux,Function.comp_apply,pad_apply]
  exact (make_symbol hj hd hb _).strip ht (sym_mem _)

theorem remove_divergence (hj : ContDiff ℝ 1 J) (hd : detects J) (hb : bounded J)
    {g : MetricField} {p : Vec} {s : Vec → ℝ} {E : BasisField} (hs : Slice g p s E) :
    production J g s E p = production (J ∘ pad k r) g s E p := by
  obtain ⟨U,hg,hp,he⟩ := hs
  have heq : flux J g s E =ᶠ[𝓝 p] flux (J ∘ pad k r) g s E :=
    Filter.mem_of_superset (hg.1.mem_nhds hp)
      fun q hq => remove_last hj hd hb ⟨U,hg,hq,he⟩
  have hh (a : I) : (fun q => flux J g s E q a) =ᶠ[𝓝 p]
      (fun q => flux (J ∘ pad k r) g s E q a) :=
    heq.mono fun _ h => congrFun h a
  unfold production divergence along
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(hh a).fderiv_eq,heq.eq_of_nhds]

structure Candidate {k r : ℕ} (J : Reading k r → Vec) : Prop where
  diff : ContDiff ℝ 1 J
  energy : detects J
  upper : bounded J

theorem Candidate.previous (h : Candidate J) : Candidate (J ∘ pad k r) := by
  refine ⟨h.diff.comp (pad k r).contDiff,?_,?_⟩
  · intro g U hg s E he p hp
    have heq := remove_last h.diff h.energy h.upper (g := g) (s := s)
      (E := E) (p := p) ⟨U,hg,hp,he⟩
    unfold flux at heq
    rw [← heq]
    exact h.energy _ _ hg _ _ he _ hp
  · intro g p e a l D j
    obtain ⟨C,hC⟩ := h.upper g p e a l D j
    refine ⟨C,?_⟩
    intro U hg hp s E he heq ha hl hv hD
    have hs : Slice g p s E := ⟨U,hg,hp,he⟩
    change production (J ∘ pad k r) g s E p ≤ C
    rw [← remove_divergence h.diff h.energy h.upper hs]
    exact hC U hg hp s E he heq ha hl ((remove_last h.diff h.energy h.upper hs).trans hv)
      (hD.imp id fun hh => ⟨Nat.succ_pos _,hh.2⟩)

theorem reduce (k r : ℕ) (J : Reading k r → Vec) (h : Candidate J) :
    ∃ H : Reading k 0 → Vec, Candidate H := by
  induction r with
  | zero => exact ⟨J,h⟩
  | succ _ ih => exact ih _ h.previous

end Clock

end TruthMines.Results.VacuumOneSidedObstruction
