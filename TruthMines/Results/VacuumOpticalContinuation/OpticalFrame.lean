module

public import TruthMines.Results.VacuumSimilarityRigidity.DirectionalEstimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Aligning an observer frame with a future null direction -/

@[expose] public noncomputable section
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
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)

variable {g : LorentzianMetric I₄ M} {p : M}
local notation "E" => TangentSpace I₄ p
variable {T R : TangentSpace I₄ p}

private theorem reflect {U N : E} (ht : g.form p T T = -1)
    (hu : g.form p U U = 1) (hn : g.form p N N = 1)
    (h0 : g.form p T U = 0) (h1 : g.form p T N = 0) :
    ∃ l : E ≃ₗ[ℝ] E, l T = T ∧ l U = N ∧ ∀ X Y, g.form p (l X) (l Y) = g.form p X Y := by
  by_cases eq : U = N
  · exact ⟨LinearEquiv.refl ℝ _,rfl,eq,fun _ _ => rfl⟩
  let w := U-N
  have hw : g.form p T w = 0 := by rw [show w = U-N from rfl, map_sub, h0,h1,sub_zero]
  have h := ObserverFrame.positive_perpendicular g (by linarith only [ht] : g.form p T T < 0)
    (sub_ne_zero.mpr eq) hw
  have hd : g.form p w w ≠ 0 := h.ne'
  let L : E →ₗ[ℝ] E := LinearMap.id -
    ((2 / g.form p w w) • (g.form p w).toLinearMap).smulRight w
  have he (X : E) : L X = X - (2/g.form p w w * g.form p w X) • w := by rfl
  have flip (X : E) : g.form p w (L X) = -g.form p w X := by
    rw [he,map_sub,map_smul,smul_eq_mul]
    field_simp
    ring
  have hl : Function.Involutive L := by
    intro X
    rw [he (L X),flip,he,mul_neg, neg_smul,sub_neg_eq_add,sub_add_cancel]
  refine ⟨LinearEquiv.ofInvolutive L hl, ?_, ?_, ?_⟩
  · change L T = T
    rw [he,g.symmetric p w T,hw,mul_zero,zero_smul,sub_zero]
  · have hw' : 2*g.form p w U = g.form p w w := by
      dsimp [w]
      simp only [map_sub,sub_apply,hu,hn, g.symmetric p N U]
      ring
    have h2 : 2/g.form p w w*g.form p w U = 1 := by
      rw [div_mul_eq_mul_div,hw',div_self hd]
    change L U = N
    rw [he,h2,one_smul]
    exact sub_sub_cancel U N
  intro X Y
  change g.form p (L X) (L Y) = _
  rw [he X,map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,flip,he Y,
    map_sub,map_smul,smul_eq_mul,g.symmetric p X w]
  ring

theorem null_basis (ht : g.form p T T = -1) (hr : g.form p R R = 0)
    (hu : g.form p T R = -1) :
    ∃ b : Module.Basis (Fin 4) ℝ E, Adapted g T b ∧ R = b 0+b 1 := by
  obtain ⟨b,hb,hf⟩ := ObserverFrame.observer_basis_signed g dimension_four ht
  have h0 : g.form p T (b 1) = 0 := by rw [← hb,hf];norm_num
  have h1 : g.form p T (R-T) = 0 := by rw [map_sub,hu,ht,sub_self]
  have hU : g.form p (b 1) (b 1) = 1 := by rw [hf];norm_num
  have hN : g.form p (R-T) (R-T) = 1 := by
    simp only [map_sub,sub_apply,g.symmetric p R T,hr,hu,ht]
    norm_num
  obtain ⟨l,lt,lu,hs⟩ := reflect ht hU hN h0 h1
  refine ⟨b.map l,⟨?_,fun i j => (hs (b i) (b j)).trans (hf i j)⟩,?_⟩
  · exact (congrArg l hb).trans lt
  change R = l (b 0) + l (b 1)
  rw [hb,lt,lu,add_sub_cancel]

end TruthMines.Results.VacuumOpticalContinuation
