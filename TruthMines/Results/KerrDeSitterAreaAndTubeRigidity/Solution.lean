module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Statement
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.GeometricKernel
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.ExactGeometricExterior

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.WeylNonvanishing
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.EquatorialAnchor
import Mathlib.Tactic

/-! # Explicit metric positivity, exact-background realization, and curvature rigidity -/
noncomputable section
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open Gauge FourCurrent Complex Set

public theorem curvatureRigidity : Claim.curvatureRigidity := by
  intro l M a rm rp rc hl h0 hrp hpc ha m p c
  have rig : RigidInTube l M a rp rc:=by
    intro x₀ x₁ y₀ y₁ N xx yy hn b r u domain regular nearby current edge
    have q:=curvature_tube hl h0 hrp hpc ha m p c xx yy hn b r u domain regular nearby current edge
    refine ⟨q,?_⟩
    let Ω := Ioo x₀ x₁ ×ˢ Ioo y₀ y₁
    let D:Set ℂ:=equivRealProdCLM ⁻¹' Ω
    have cv:Convex ℝ D:=((convex_Ioo x₀ x₁).prod (convex_Ioo y₀ y₁)).linear_preimage
      equivRealProdCLM.toLinearEquiv.toLinearMap
    have data (z:ℂ) (iz:z∈D) : b.Regular z ∧ b.Equations (3*l) z ∧
        b.Np z= -b.E z ∧ b.Nm z= -b.E z := by
      have a:=regular (equivRealProdCLM z) iz
      have b':=q (equivRealProdCLM z) iz
      simp only [ContinuousLinearEquiv.symm_apply_apply] at a b'
      exact ⟨a.2.2.1,a.2.2.2,b'.2.2⟩
    by_cases ex : ∃p∈Ω, b.E (equivRealProdCLM.symm p)=0
    · obtain ⟨p₀,i₀,e₀⟩:=ex
      have vanish (p₁) (i₁:p₁∈Ω) : b.E (equivRealProdCLM.symm p₁)=0 :=
        zero_along_chord cv data (by change equivRealProdCLM (equivRealProdCLM.symm p₀)∈Ω; simpa only [ContinuousLinearEquiv.apply_symm_apply] using i₀) e₀ _ (by change equivRealProdCLM (equivRealProdCLM.symm p₁)∈Ω;simpa only [ContinuousLinearEquiv.apply_symm_apply] using i₁)
      refine Or.inr ⟨vanish,?_⟩
      intro cover
      have rp0:=h0.trans_lt hrp
      obtain ⟨s,hs,crit⟩:=equatorial_radius rp0 hpc p c
      obtain ⟨v,iv,rv,uv⟩:=cover s hs
      obtain ⟨asq,mass,V⟩:=Radial.vieta_of_three_horizons hrp hpc m p c
      have hm : 0≤M:=by
        nlinarith only [mass,mul_nonneg hl.le (mul_nonneg (mul_nonneg
          (add_nonneg rp0.le (rp0.trans hpc).le) (add_nonneg h0 rp0.le))
          (add_nonneg h0 (rp0.trans hpc).le))]
      have hd : 0<Radial.delta l M a s:=by
        rw [Background.rootFactor hrp hpc m p c]
        exact mul_pos (mul_pos (mul_pos (mul_pos hl (sub_pos.mpr (hrp.trans hs.1))) (sub_pos.mpr hs.1))
          (sub_pos.mpr hs.2)) (by linarith [hs.1,hs.2])
      have ac:=equatorial_pair hl.le hm (rp0.trans hs.1) hd crit
      obtain ⟨npos,_,ab,_,_,_,pair⟩:=metric_reference hl h0 hrp.le rp0 hs.1 hs.2 ha asq mass V
        (by norm_num : |(0:ℝ)|<1)
      have ab' := congrArg Prod.fst (pair.symm.trans ac)
      dsimp only at ab';rw [ab'] at ab
      have close:=nearby v iv
      dsimp only at close
      rw [rv,uv,ac] at close
      have bad:=equatorial_gauss_obstruction npos ab close.1 close.2.2.1 close.2.2.2.1
      apply bad
      simpa only [vanish v iv,mul_zero,sub_zero] using (regular v iv).2.2.2.gauss
    · exact Or.inl fun p₁ i₁ e₁=>ex ⟨p₁,i₁,e₁⟩
  refine ⟨Background.exact_geometric_exterior hl h0 hrp hpc ha m p c,?_,rig⟩
  intro r u hr hc hu
  obtain ⟨asq,mass,V⟩:=Radial.vieta_of_three_horizons hrp hpc m p c
  obtain ⟨pos,_,_,_,_,margin,pair⟩:=metric_reference hl h0 hrp.le (h0.trans_lt hrp) hr hc ha asq mass V hu
  have npos : 0<physicalEnergy l M a r u:=Real.sqrt_pos.mp pos
  rw [Real.sq_sqrt npos.le] at margin
  have minors:=positive_minors (by norm_num : (0:ℝ)≤1/128) npos.le margin
  dsimp only
  rw [pair]
  exact ⟨minors.1,minors.2,margin.1,margin.2.1,margin.2.2⟩


end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
