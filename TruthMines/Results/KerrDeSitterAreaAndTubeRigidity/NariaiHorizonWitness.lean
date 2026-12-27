module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.PhysicalHorizonRigidity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! # A two-horizon metric with both degenerate axis rods

In unit curvature radius the static Nariai product has conformal orbit
rectangle (0,π)², lapse s sin x, axial norm sin y, constant conformal factor
and zero twist. Varying s realizes the genuine time-rescaling freedom;
the corner estimates are checked without a compact-subrectangle cutoff.
-/
@[expose] public section
noncomputable section
open Filter Set Real
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian.Nariai


private theorem fst_slice {f f' : ℝ→ℝ} (h : ∀t, HasDerivAt f (f' t) t) :
    dxConformal (fun p => f p.1) = (fun p => f' p.1) ∧
    dyConformal (fun p => f p.1) = (fun _ => 0) := by
  constructor <;> funext p
  · exact (slice_time ((h p.1).differentiableAt.comp p differentiableAt_fst)).unique (h p.1)
  · exact (slice_space ((h p.1).differentiableAt.comp p differentiableAt_fst)).unique (hasDerivAt_const p.2 (f p.1))

private theorem snd_slice {f f' : ℝ→ℝ} (h : ∀t, HasDerivAt f (f' t) t) :
    dxConformal (fun p => f p.2) = (fun _ => 0) ∧
    dyConformal (fun p => f p.2) = (fun p => f' p.2) := by
  constructor <;> funext p
  · exact (slice_time ((h p.2).differentiableAt.comp p differentiableAt_snd)).unique (hasDerivAt_const p.1 (f p.2))
  · exact (slice_space ((h p.2).differentiableAt.comp p differentiableAt_snd)).unique (h p.2)

private theorem dU (s : ℝ) :
    dxConformal (U s) = (fun p => s*cos p.1) ∧ dyConformal (U s) = fun _ => 0 :=
  fst_slice fun t => (hasDerivAt_sin t).const_mul s

private theorem dV : dxConformal V = (fun _ => 0) ∧ dyConformal V = (fun p => cos p.2) :=
  snd_slice hasDerivAt_sin

private theorem d0 :
    dxConformal (fun _ : OrbitPlane => (0:ℝ)) = (fun _ => 0) ∧
    dyConformal (fun _ : OrbitPlane => (0:ℝ)) = (fun _ => 0) :=
  ⟨funext fun _ => directional_const _, funext fun _ => directional_const _⟩

theorem solves {s : ℝ} (hs : 0<s) : (fields s).Solves 1 1 (Rect 0 π 0 π) := by
  have cs : dxConformal (fun p : OrbitPlane => s*cos p.1) = fun p => s*(-sin p.1) :=
    (fst_slice fun t => (hasDerivAt_cos t).const_mul s).1
  have cy : dyConformal (fun p : OrbitPlane => cos p.2) = fun p => -sin p.2 :=
    (snd_slice hasDerivAt_cos).2
  constructor
  · change ContDiffOn ℝ 2 (fun p : OrbitPlane => s*sin p.1) _; fun_prop
  · change ContDiffOn ℝ 2 (fun p : OrbitPlane => sin p.2) _; fun_prop
  · exact contDiffOn_const
  · exact contDiffOn_const
  · intro p hp; exact ⟨mul_pos hs (sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2),
       sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2⟩
  all_goals
    intro p ip
    simp only [fields,conformalEqA,conformalEqU,conformalEqV,conformalEqY,conformalDiv,
      conformalDot,conformalLaplacian,(dU s).1,(dU s).2,dV.1,dV.2,d0.1,d0.2,cs,cy,inv_one,
      one_pow,zero_mul,mul_zero,zero_add,add_zero,zero_div,sub_zero,one_mul,Real.exp_zero]
    all_goals ring

theorem ernstRegular (s : ℝ) : (fields s).ErnstRegular (Rect 0 π 0 π) := by
  constructor
  · change ContDiffOn ℝ 3 (fun p : OrbitPlane => sin p.2) _; fun_prop
  · exact contDiffOn_const

private theorem sin_distance {x : ℝ} (h : x∈Ioo 0 π) :
    |sin x| ≤ min (x-0) (π-x) := by
  apply le_min
  · simpa only [abs_of_pos h.1,sub_zero] using (abs_sin_le_abs (x:=x))
  · have H := abs_sin_le_abs (x:=π-x)
    rwa [sin_pi_sub,abs_of_pos (sub_pos.mpr h.2)] at H

private theorem edges {s C : ℝ} (hs : 0<s) (hsC : s≤C) (hC : 1≤C) :
    RegularEdges 0 π 0 π C (fields s) := by
  constructor
  · intro p hp j
    have u : |s*sin p.1|≤C := by
      rw [abs_mul,abs_of_pos hs]
      calc _ ≤ s*1 := mul_le_mul_of_nonneg_left (abs_sin_le_one _) hs.le
           _ ≤ C := by simpa using hsC
    have v : |sin p.2|≤C := (abs_sin_le_one _).trans hC
    have cs : |s*cos p.1|≤C := by
      rw [abs_mul,abs_of_pos hs]
      calc _ ≤ s*1 := mul_le_mul_of_nonneg_left (abs_cos_le_one _) hs.le
           _ ≤ C := by simpa using hsC
    refine ⟨u,v,?_⟩
    fin_cases j
    · change |dxConformal (U s) p|≤C ∧ |dxConformal V p|≤C
      rw [(dU s).1,dV.1]; simpa using And.intro cs (by linarith : (0:ℝ)≤C)
    · change |dyConformal (U s) p|≤C ∧ |dyConformal V p|≤C
      rw [(dU s).2,dV.2]; simpa using And.intro (by linarith : (0:ℝ)≤C) ((abs_cos_le_one _).trans hC)
  · intro p hp
    change |s*sin p.1|≤C*min (p.1-0) (π-p.1)
    rw [abs_mul,abs_of_pos hs]
    exact mul_le_mul hsC (sin_distance hp.1) (abs_nonneg _) (by linarith)
  · intro p hp
    change |sin p.2| ≤ C * min (p.2-0) (π-p.2)
    calc _ ≤ _ := sin_distance hp.2
         _ ≤ C * _ := le_mul_of_one_le_left (le_min (by linarith [hp.2.1]) (by linarith [hp.2.2])) hC

theorem two_clocks {s t : ℝ} (hs : 0<s) (ht : 0<t) :
    ∃ C : ℝ, 1 ≤ C ∧ PhysicalRodData 0 π 0 π C (fields s) (fields t) := by
  let C := max 1 (max s t)
  have hc : 1≤C := le_max_left _ _
  have c0 : 0≤C := by linarith
  have off : offset (fields s) (fields t) = fun _ => 0 := by funext p; exact sub_self _
  refine ⟨C,hc,⟨⟨edges hs ((le_max_left _ _).trans (le_max_right _ _)) hc,
    edges ht ((le_max_right _ _).trans (le_max_right _ _)) hc,?_,?_,?_,?_⟩,?_⟩⟩
  · intro p hp j
    rw [off]; simp [fields,directional_const,c0]
  · intro p ip
    have v := sin_pos_of_pos_of_lt_pi ip.2.1 ip.2.2
    change |(0:ℝ)-0|≤C*sin p.2^3
    simp only [sub_self,abs_zero]; positivity
  · intro p ip; rw [off]
    change |logAxial V p - logAxial V p - 0| ≤ C * axisDist 0 π p
    simp only [sub_self,abs_zero]
    exact mul_nonneg c0 (le_min (by linarith [ip.2.1]) (by linarith [ip.2.2]))
  · intro p ip
    change |directional (directions 1) (fun _ : OrbitPlane => (0:ℝ)) p| ≤ C*axisDist 0 π p
    rw [directional_const,abs_zero]
    exact mul_nonneg c0 (le_min (by linarith [ip.2.1]) (by linarith [ip.2.2]))
  · intro p ip; rw [off]; simp only [abs_zero]
    exact mul_nonneg c0 (le_min (by linarith [ip.1.1]) (by linarith [ip.1.2]))

/-- The two inward lapse slopes have opposite coordinate signs. The bound works at
the horizon-axis corners as well as on compact subsets of each rod. -/
theorem signed_traces {s t C : ℝ} (hs : 0<s) (hc : 1≤C) (hsc : s≤C) :
    ∃ L R : HorizonFace, HasHorizonTraces 0 π 0 π C (offset (fields s) (fields t)) V (U s) L R ∧
      horizonEntropy 1 0 π L R=0 := by
  let H := fun k : ℝ => (⟨fun _ => 0,sin,fun _ => k,continuous_const,
    continuous_sin,continuous_const⟩ : HorizonFace)
  refine ⟨H s,H (-s),?_,?_⟩
  · intro p ip
    have off : offset (fields s) (fields t) p=0 := sub_self _
    have h0 : (0:ℝ)≤C:=by linarith
    have t0 : 0≤horizonDist 0 π p :=
      le_min (sub_nonneg.mpr ip.1.1.le) (sub_nonneg.mpr ip.1.2.le)
    have mt:=mul_nonneg h0 t0
    have der : directional (directions 0) (U s) p=s*cos p.1 := congrFun (dU s).1 p
    dsimp only
    split
    · rename_i l
      have dist : horizonDist 0 π p=p.1 := by
        change min (p.1-0) (π-p.1)=_; rw [min_eq_left (by linarith),sub_zero]
      have lip:=abs_cos_sub_cos_le p.1 0
      rw [cos_zero,sub_zero,abs_of_pos ip.1.1] at lip
      refine ⟨by simpa [H] using h0,(abs_sin_le_one _).trans hc,by simpa [H,abs_of_pos hs] using hsc,
        by simpa [H,off] using mt,by simpa [H,V] using mt,?_⟩
      change |directional (directions 0) (U s) p - s| ≤ C * horizonDist 0 π p
      rw [der,dist,show s*cos p.1-s=s*(cos p.1-1) by ring,abs_mul,abs_of_pos hs]
      exact mul_le_mul hsc lip (abs_nonneg _) h0
    · rename_i r
      have dist : horizonDist 0 π p=π-p.1 := by
        change min (p.1-0) (π-p.1)=_; rw [min_eq_right (by linarith)]
      have lip:=abs_cos_sub_cos_le p.1 π
      rw [cos_pi,abs_of_neg (sub_neg.mpr ip.1.2),neg_sub] at lip
      refine ⟨by simpa [H] using h0,(abs_sin_le_one _).trans hc,by simpa [H,abs_of_pos hs] using hsc,
        by simpa [H,off] using mt,by simpa [H,V] using mt,?_⟩
      change |directional (directions 0) (U s) p - (-s)| ≤ C * horizonDist 0 π p
      rw [der,dist,show s*cos p.1-(-s)=s*(cos p.1-(-1)) by ring,abs_mul,abs_of_pos hs]
      exact mul_le_mul hsc lip (abs_nonneg _) h0
  · simp [horizonEntropy,H,HorizonFace.current]

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian.Nariai
