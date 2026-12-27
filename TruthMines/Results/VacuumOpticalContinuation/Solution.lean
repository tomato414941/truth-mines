module

public import TruthMines.Results.VacuumOpticalContinuation.Statement
import TruthMines.Results.VacuumOpticalContinuation.FlatTests
import TruthMines.Results.VacuumOpticalContinuation.FlatClock
import TruthMines.Results.VacuumOpticalContinuation.InteriorTransfer
import TruthMines.Results.VacuumOpticalContinuation.LateAverage
import TruthMines.VacuumShrinkingEndContinuation.Main

/-! # Optical continuation and a joint witness at the one-sided threshold -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumOpticalContinuation
local notation "I₄" => 𝓘(ℝ, V)
namespace Transit
open ConeExample AtlasConnection
open scoped RealInnerProductSpace
local notation "∂₀" => AtlasConnection.chosenFlat (E := V) (M := V)
local notation "T" => axes 0

open TruthMines.VacuumShrinkingEndContinuation

private theorem covered {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) :
    Covered Moving.past clock d 0 (fun t => ratio (t/d)) (fun _ => 32*d) := by
  refine ⟨hd,le_rfl,?_,?_⟩
  · have h : Continuous (fun t => ratio (t/d)) := by unfold ratio;fun_prop
    have hv : ratio ((0:ℝ)/d) = 0 := by simp [ratio]
    simpa only [ContinuousWithinAt,hv] using (h.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
  filter_upwards [Ioo_mem_nhdsGT (show 0 < 1/8192*d by positivity)] with t ht
  have h := div_pos ht.1 hd
  have he : t/d*d = t := div_mul_cancel₀ _ hd.ne'
  refine ⟨mul_nonneg (by norm_num) h.le,fun x hx => ⟨mem_univ _,?_⟩⟩
  have ht' := (div_lt_iff₀ hd).mpr ht.2
  have hv := tested (mark hd hd' h ht'.le (x := x) (he.symm ▸ hx))
  rw [he] at hv
  exact hv

private theorem average {δ d : ℝ} (hd : 0 < d) (h : 32*d < δ) :
    Average (fun _ => 32*d) 1 δ := by
  have h0 : 0 < 32*d := by positivity
  refine ⟨continuousOn_const,fun _ _ => h0.le,(32*d)^2,1,
    pow_lt_pow_left₀ h h0.le (by decide),one_pos,?_⟩
  intro a ha ha'
  simp_rw [div_eq_mul_inv ((32*d)^2)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral_inv_eq_log_div ha ha'.le]

/-- All twelve tests hold in the same maximal development at every late
interior event. The affine reach can be any sufficiently large fixed
multiple of the remaining time. -/
private theorem realized {δ : ℝ} (h : 0 < δ) :
    ∃ (P : Atlas.Presentation V) (S₀ : Set V) (_ : Atlas.maximal P S₀)
      (Φ : V → V) (_ : Atlas.Window P S₀ 1 2 Φ)
      (g : LorentzianMetric I₄ V)
      (D : CovariantDerivative I₄ V (TangentSpace I₄ : V → Type _))
      (_ : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
      (hs : ∀ U : Set V, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
      (_ : ∀ p, ricciTensor D hs ht p = 0)
      (r : Past g D) (A : Clock g (Atlas.form P Φ)) (d : ℝ),
      Covered r A d 0 (fun t => ratio (t/d)) (fun _ => 32*d) ∧ Average (fun _ => 32*d) 1 δ ∧
      ∀ x ∈ r.domain, ∃ b, Adapted g (r.observer x) b ∧ ∃ A B : STF,
        0 < STF.size A B ∧ power g D r.observer r.h x b A B = 0 := by
  let d := min (1:ℝ) (δ/64)
  have hd : 0 < d := by unfold d; positivity
  have h' : 32*d < δ := by
    have h1 : d ≤ δ/64 := min_le_right _ _
    linarith only [h,h1]
  exact ⟨model,minkowskiDevelopment4.cauchySlice,Atlas.present_maximal minkowskiDevelopment4_isMaximal,
    minkowskiWindowMap4,Atlas.fromCone minkowskiWindow4,flat,∂₀,compatible,
    chosenFlat_torsion,chosenFlat_model_contMDiffOn,chosenFlat_model_ricci_zero,
    Moving.past,clock,d,covered hd (min_le_left _ _),average hd h',fun x _ => Moving.critical x⟩

end Transit

open Atlas

public theorem opticalContinuation.{u,v} : Claim.opticalContinuation.{u,v} := by
  intro Λ hΛ
  obtain ⟨ε,hε,h⟩ := TruthMines.VacuumShrinkingEndContinuation.shrinking_vacuum_end_continuation.{u}
    Λ hΛ
  refine ⟨ε/64,by positivity,?_⟩
  intro X _ _ _ _ P S₀ hP R hR Φ W M _ _ _ _ _ _ g D hc ht hs hr r A d C ρ w cov hw
  exact h X (asDevelopment P hP.1) (maximal_dev hP) R hR Φ (W.toCone hP.1)
    (W.small_average hP.1 hR hε hw (eventual_bound hs ht hc hr hP.1 W hR hΛ hε hw cov))

end TruthMines.Results.VacuumOpticalContinuation
