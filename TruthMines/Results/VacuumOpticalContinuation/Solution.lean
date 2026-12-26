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

private theorem covered : Covered Moving.past clock 1 0 16 ratio (fun _ => 0) := by
  refine ⟨by norm_num,le_rfl,by norm_num,?_,?_⟩
  · have h : Continuous ratio := continuous_const.mul continuous_id
    simpa [ContinuousWithinAt,ratio] using (h.continuousAt (x := (0:ℝ))).continuousWithinAt (s := Ioi 0)
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/8192 by norm_num)] with τ hτ
  refine ⟨mul_nonneg (by norm_num) hτ.1.le,fun x hx => ⟨mem_univ _,?_⟩⟩
  exact tested (mark hτ.1 hτ.2.le hx)

private theorem average {δ : ℝ} (h : 0 < δ) : Average (fun _ => 0) 1 δ := by
  refine ⟨continuousOn_const,fun _ _ => le_rfl,0,1,sq_pos_of_pos h,one_pos,?_⟩
  intro a _ _
  simp

/-- All hypotheses are realized for every positive threshold, with both
signs of the null velocity and all spatial directions through every mark. -/
private theorem realized {δ : ℝ} (h : 0 < δ) :
    ∃ (P : Atlas.Presentation V) (S₀ : Set V) (_ : Atlas.maximal P S₀)
      (Φ : V → V) (_ : Atlas.Window P S₀ 1 2 Φ)
      (g : LorentzianMetric I₄ V)
      (D : CovariantDerivative I₄ V (TangentSpace I₄ : V → Type _))
      (_ : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
      (hs : ∀ U : Set V, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
      (_ : ∀ p, ricciTensor D hs ht p = 0)
      (r : Past g D) (A : Clock g (Atlas.form P Φ)),
      Covered r A 1 0 16 ratio (fun _ => 0) ∧ Average (fun _ => 0) 1 δ ∧
      ∀ x ∈ r.domain, ∃ b, Adapted g (r.observer x) b ∧ ∃ A B : STF,
        0 < STF.size A B ∧ power g D r.observer r.h x b A B = 0 :=
  ⟨model,minkowskiDevelopment4.cauchySlice,Atlas.present_maximal minkowskiDevelopment4_isMaximal,
    minkowskiWindowMap4,Atlas.fromCone minkowskiWindow4,flat,∂₀,compatible,
    chosenFlat_torsion,chosenFlat_model_contMDiffOn,chosenFlat_model_ricci_zero,
    Moving.past,clock,covered,average h,fun x _ => Moving.critical x⟩

end Transit

open Atlas

public theorem opticalContinuation.{u,v} : Claim.opticalContinuation.{u,v} := by
  intro Λ hΛ
  obtain ⟨ε,hε,h⟩ := TruthMines.VacuumShrinkingEndContinuation.shrinking_vacuum_end_continuation.{u}
    Λ hΛ
  refine ⟨ε/48,by positivity,?_⟩
  intro X _ _ _ _ P S₀ hP R hR Φ W M _ _ _ _ _ _ g D hc ht hs hr r A d C L ρ w cov hw
  exact h X (asDevelopment P hP.1) (maximal_dev hP) R hR Φ (W.toCone hP.1)
    (W.small_average hP.1 hR hε hw (eventual_bound hs ht hc hr hP.1 W hR hΛ hε hw cov))

end TruthMines.Results.VacuumOpticalContinuation
