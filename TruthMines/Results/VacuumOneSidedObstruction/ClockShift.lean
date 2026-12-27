module

public import TruthMines.Results.VacuumOneSidedObstruction.JetPrescription
public import TruthMines.Results.VacuumOneSidedObstruction.ClockChange
public import TruthMines.Results.VacuumOneSidedObstruction.RateChange

/-! # Prescribing the clock jet by an actual change of slicing -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace Clock

open RT

variable {g : MetricField} {U : Set Vec} {p : Vec} {s f : Vec → ℝ}
  {E A : BasisField} {n : ℕ} {v : Vec} {c : ℝ}

theorem first (g : MetricField) (f : Vec → ℝ) (p : Vec) (l : Slots 1) :
    derivative g f 1 p l = dx (l 0) f p := by
  simp [derivative,nextRow,action]

theorem first_zero (h : derivative g f 1 p = 0) (i : I) : dx i f p = 0 :=
  (first g f p ![i]).symm.trans (congrFun h _)

theorem second_zero (h : derivative g f 1 p = 0) (h' : derivative g f 2 p = 0)
    (i j : I) : dx i (dx j f) p = 0 := by
  have hd := congrFun h' (Fin.cons i ![j])
  rw [derivative,nextRow,h,action_zero] at hd
  simp [first] at hd
  exact hd

def Slice (g : MetricField) (p : Vec) (s : Vec → ℝ) (E : BasisField) :=
  ∃ U, vacuum g U ∧ p ∈ U ∧ slicing g U s E

theorem Slice.admitted (h : Slice g p s E) : Admissible g E p := by
  obtain ⟨U,hg,hp,he⟩ := h
  exact ⟨U,s,hg,hp,he⟩

structure Shift (g : MetricField) (p : Vec) (s : Vec → ℝ) (E : BasisField)
    (v : Vec) (c : ℝ) (n : ℕ) (f : Vec → ℝ) (A : BasisField) : Prop where
  old : Slice g p s E
  current : Slice g p (s+f) A
  smooth : ContDiff ℝ ∞ f
  same : A p = E p
  before : ∀ m, m < n → derivative g f m p = 0
  top : express (E p) (derivative g f n p) = c • power n v
  fixed : 2 < n → Tilt E A p 0

theorem Slice.prescribe (h : Slice g p s E) (v : Vec) (c : ℝ) (hn : 2 ≤ n) :
    ∃ f A, Shift g p s E v c n f A := by
  let f := kick g p (E p) v c n
  have hf : ContDiff ℝ ∞ f := kick_smooth _ _ _ _ _ _
  obtain ⟨U,hg,hp,he⟩ := h
  have hb (m : ℕ) (hm : m < n) : derivative g f m p = 0 :=
    kick_below hg hp _ _ _ hm
  have hz := first_zero (hb 1 (by omega))
  have ht := add_time hg he hp hf hz
  obtain ⟨V,hv,hp',hs,_⟩ := adapt_local hg he hp (he.1.add hf.contDiffOn) ht
  refine ⟨f,_,⟨U,hg,hp,he⟩,⟨V,hv,hp',hs⟩,hf,mix_at (adapt_id ht) _,hb,
    kick_top hg hp (he.2.2 p hp).1 v c n,?_⟩
  intro hl
  have h2 := second_zero (hb 1 (by omega)) (hb 2 hl)
  have h0 := adapt_added hg he hp hf hz 0 0 (by simp [h2]) (by simp [h2]) (by simp [h2])
  simp [act,show (fun _ : I => (0:Frame)) = 0 from rfl] at h0
  exact h0

theorem Shift.time (h : Shift g p s E v c n f A) (hn : 0 < n) :
    (s+f) p = s p := by
  have hf : f p = 0 := congrFun (h.before 0 hn) ![]
  simp [hf]

theorem Shift.speed (h : Shift g p s E v c n f A) (hn : 1 < n) :
    along A 0 (s+f) p = along E 0 s p := by
  obtain ⟨_,hg,hp,he⟩ := h.old
  have hv := fixed_leg hg he hp h.smooth (first_zero (h.before 1 hn)) 0
  rw [← hv,along,along,h.same]

end Clock

end TruthMines.Results.VacuumOneSidedObstruction
