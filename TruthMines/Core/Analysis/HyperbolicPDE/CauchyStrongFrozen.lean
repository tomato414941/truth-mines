module

public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyGradientForms
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith

/-!
# Density of the operator domain at each frozen time

Lax–Milgram is applied to the shifted principal form, not to a common strong domain.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A bounded dense parametrization of the single-time strong operator domain.
No common time-independent strong domain is assumed. -/
theorem frozenDomainCore (J : V →L[ℝ] H) (hJ : Function.Injective J) (a q : Form V)
    (γ : ℝ) (hq : IsCoercive q)
    (hs : ∀ v z, q v z = a v z + γ * inner ℝ (J v) (J z)) :
    ∃ R : H →L[ℝ] V, DenseRange R ∧ ∀ h z,
      a (R h) z = inner ℝ (h - γ • J (R h)) (J z) := by
  have hd : DenseRange J.adjoint := by
    change Dense (J.adjoint.range : Set V)
    rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff,
      J.adjoint.orthogonal_range,ContinuousLinearMap.adjoint_adjoint]
    exact LinearMap.ker_eq_bot.mpr hJ
  let L := hq.continuousLinearEquivOfBilin
  let R : H →L[ℝ] V := L.symm.toContinuousLinearMap.comp J.adjoint
  refine ⟨R, L.symm.surjective.denseRange.comp hd L.symm.continuous,?_⟩
  intro h z
  have hx := hq.continuousLinearEquivOfBilin_apply (R h) z
  change inner ℝ (L (L.symm (J.adjoint h))) z = q (R h) z at hx
  rw [L.apply_symm_apply,J.adjoint_inner_left,hs] at hx
  rw [inner_sub_left,real_inner_smul_left]
  linarith

/-- The current Cauchy assumptions themselves supply the required dense frozen domain at
every slab time; there is no auxiliary domain/shifting hypothesis. -/
theorem principalForms_frozenDomainCore (J : V →L[ℝ] H) (hJ : Function.Injective J)
    {s t : ℝ} (G : PrincipalForms J s t) (r : ℝ) (hr : r ∈ Icc s t) :
    ∃ R : H →L[ℝ] V, DenseRange R ∧ ∀ h z,
      G.stiffness r (R h) z = inner ℝ (h - J (R h)) (J z) := by
  let q : Form V := G.stiffness r + gradientPull J (scalarForm (fun _ => (1 : ℝ)) r)
  have hs (v z : V) : q v z = G.stiffness r v z + 1 * inner ℝ (J v) (J z) := by
    change _ + gradientPull J _ v z = _
    rw [gradientPull_pair,scalarForm_pair]
    rfl
  have hc : IsCoercive q := by
    obtain ⟨c,hc,h⟩ := G.elliptic
    refine ⟨c,hc,?_⟩
    intro v
    rw [hs,one_mul,real_inner_self_eq_norm_sq]
    simpa only [pow_two,mul_assoc] using h r hr v
  simpa only [one_smul] using frozenDomainCore J hJ (G.stiffness r) q 1 hc hs


end TruthMines.Core.Analysis.HyperbolicPDE.Variational
