module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Statement.RodTrace
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Statement.Chiral
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FrameReduction
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Boundary and first-derivative estimates from ordinary Lipschitz traces -/
@[expose] public section
noncomputable section
open Complex Set Filter
open scoped Topology NNReal
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity

private theorem horizontal_dist (p : ℝ×ℝ) (x : ℝ) :
    dist (equivRealProdCLM.symm p) (equivRealProdCLM.symm (x,p.2))=|p.1-x| := by
  rw [dist_eq_norm]
  have h : equivRealProdCLM.symm p-equivRealProdCLM.symm (x,p.2)=((p.1-x:ℝ):ℂ) := by
    apply Complex.ext <;> dsimp <;> ring
  rw [h,Complex.norm_real,Real.norm_eq_abs]

private theorem vertical_dist (p : ℝ×ℝ) (y : ℝ) :
    dist (equivRealProdCLM.symm p) (equivRealProdCLM.symm (p.1,y))=|p.2-y| := by
  rw [dist_eq_norm]
  have h : equivRealProdCLM.symm p-equivRealProdCLM.symm (p.1,y)=((p.2-y:ℝ):ℂ)*I := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> rfl
  rw [h,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

/-- On a finite closed rectangle any C¹ extension vanishing on the rods
gives the zero Lipschitz trace. Only the values on and near that rectangle
are used; no globally bounded derivative is required. -/
theorem hasRodTrace_of_smooth_extension {a b c d : ℝ} {f F:ℂ→ℂ}
    (smooth : ∀z∈equivRealProdCLM ⁻¹' (Icc a b ×ˢ Icc c d), ContDiffAt ℝ 1 F z)
    (agree : ∀p∈Ioo a b ×ˢ Ioo c d,F (equivRealProdCLM.symm p)=f (equivRealProdCLM.symm p))
    (edge : ∀p∈Icc a b ×ˢ Icc c d,p.1=a ∨ p.1=b ∨ p.2=c ∨ p.2=d → F (equivRealProdCLM.symm p)=0) :
    HasRodTrace f a b c d := by
  let S:=equivRealProdCLM ⁻¹' (Icc a b ×ˢ Icc c d)
  have cp:IsCompact S:=equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
  have cv:Convex ℝ S:=((convex_Icc a b).prod (convex_Icc c d)).linear_preimage equivRealProdCLM.toLinearEquiv.toLinearMap
  obtain ⟨K,hK⟩:=cp.exists_bound_of_continuousOn
    (show ContinuousOn (fderiv ℝ F) S from fun x hx=>((smooth x hx).continuousAt_fderiv (by decide)).continuousWithinAt)
  let C:ℝ≥0:=⟨max 0 K,le_max_left _ _⟩
  exact ⟨C,F,cv.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x hx=>(smooth x hx).differentiableAt (by decide))
    (fun x hx=>by exact_mod_cast (hK x hx).trans (le_max_right 0 K)),agree,edge⟩

/-- A comparison with the nearest side gives a *single* constant valid
even at a corner. The Lipschitz constant also bounds the first chiral
derivatives wherever the extension agrees with the interior solution. -/
theorem HasRodTrace.bounds {a b c d : ℝ} {f : ℂ→ℂ} (h:HasRodTrace f a b c d) :
    ∃K:ℝ,0≤K ∧ ∀p∈Ioo a b ×ˢ Ioo c d,
      let z:=equivRealProdCLM.symm p
      ‖f z‖≤K*min (min (p.1-a) (b-p.1)) (min (p.2-c) (d-p.2)) ∧
      ∀s:ℂ,‖s‖=1 → ‖FourCurrent.d s f z‖≤K := by
  obtain ⟨K,F,lip,agree,edge⟩:=h
  refine ⟨K,K.property,?_⟩
  intro p hp z
  have ab:=hp.1.1.trans hp.1.2;have cd:=hp.2.1.trans hp.2.2
  let S:=equivRealProdCLM ⁻¹' (Icc a b ×ˢ Icc c d)
  let Ω:=equivRealProdCLM ⁻¹' (Ioo a b ×ˢ Ioo c d)
  have op:IsOpen Ω:=(isOpen_Ioo.prod isOpen_Ioo).preimage equivRealProdCLM.continuous
  have sub:Ω⊆S:=preimage_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have iz:z∈Ω:=by
    change equivRealProdCLM (equivRealProdCLM.symm p)∈_
    rwa [ContinuousLinearEquiv.apply_symm_apply]
  have ft : f=ᶠ[𝓝 z] F := by
    filter_upwards [op.mem_nhds iz] with w hw
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using (agree (equivRealProdCLM w) hw).symm
  have value (q:ℝ×ℝ) (iq:q∈Icc a b ×ˢ Icc c d) (bd:q.1=a ∨ q.1=b ∨ q.2=c ∨ q.2=d) :
      ‖f z‖≤K*dist z (equivRealProdCLM.symm q) := by
    have jt:equivRealProdCLM.symm q∈S:=by
      change equivRealProdCLM (equivRealProdCLM.symm q)∈_; rwa [ContinuousLinearEquiv.apply_symm_apply]
    have v:=lip.dist_le_mul z (sub iz) _ jt
    rw [edge q iq bd,dist_zero_right,←ft.eq_of_nhds] at v
    exact v
  constructor
  · rw [mul_min_of_nonneg _ _ K.property,mul_min_of_nonneg _ _ K.property,mul_min_of_nonneg _ _ K.property]
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · simpa only [z,horizontal_dist,abs_of_nonneg (sub_nonneg.mpr hp.1.1.le)] using
        value (a,p.2) ⟨⟨le_rfl,ab.le⟩,hp.2.1.le,hp.2.2.le⟩ (Or.inl rfl)
    · simpa only [z,horizontal_dist,abs_of_nonpos (sub_nonpos.mpr hp.1.2.le),neg_sub] using
        value (b,p.2) ⟨⟨ab.le,le_rfl⟩,hp.2.1.le,hp.2.2.le⟩ (Or.inr (Or.inl rfl))
    · simpa only [z,vertical_dist,abs_of_nonneg (sub_nonneg.mpr hp.2.1.le)] using
        value (p.1,c) ⟨⟨hp.1.1.le,hp.1.2.le⟩,le_rfl,cd.le⟩ (Or.inr (Or.inr (Or.inl rfl)))
    · simpa only [z,vertical_dist,abs_of_nonpos (sub_nonpos.mpr hp.2.2.le),neg_sub] using
        value (p.1,d) ⟨⟨hp.1.1.le,hp.1.2.le⟩,cd.le,le_rfl⟩ (Or.inr (Or.inr (Or.inr rfl)))
  · intro s hs
    let L:=fderiv ℝ F z
    have lk:‖L‖≤K:=norm_fderiv_le_of_lipschitzOn ℝ (mem_of_superset (op.mem_nhds iz) sub) lip
    have r:‖L 1‖≤K:=by simpa using (L.le_opNorm (1:ℂ)).trans (mul_le_mul_of_nonneg_right lk (norm_nonneg _))
    have i:‖L I‖≤K:=by simpa using (L.le_opNorm I).trans (mul_le_mul_of_nonneg_right lk (norm_nonneg _))
    rw [FourCurrent.d,ft.fderiv_eq,norm_div]
    have hd:‖(2:ℂ)‖=2:=by norm_num
    rw [hd,div_le_iff₀ (by norm_num : 0<(2:ℝ))]
    have h0:=norm_add_le (L 1) (s*L I)
    rw [norm_mul,hs,one_mul] at h0
    linarith
open FourCurrent

theorem TubeBoundary.toBounds {b:OrbitFrame} {Λ N a x c y:ℝ} (hn:0≤N)
    (regular:∀p∈Ioo a x ×ˢ Ioo c y,
      let z:=equivRealProdCLM.symm p
      0<b.U z ∧ 0<b.V z ∧ b.Regular z ∧ b.Equations Λ z)
    (edge:TubeBoundary b N a x c y) : ∃M:ℝ, 0≤M ∧ CollarBounds b M a x c y := by
  rcases edge with rates | ⟨tr,ur,bd⟩
  · exact ⟨N,hn,rates⟩
  obtain ⟨K,_,kt⟩:=tr.bounds
  obtain ⟨J,_,ju⟩:=ur.bounds
  let M:=max N (max K J)
  have nm:N≤M:=le_max_left _ _
  have km:K≤M:=(le_max_left _ _).trans (le_max_right _ _)
  have jm:J≤M:=(le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M,hn.trans nm,?_⟩
  intro p ip z t
  have dt:0≤t:=le_min (le_min (sub_nonneg.mpr ip.1.1.le) (sub_nonneg.mpr ip.1.2.le))
    (le_min (sub_nonneg.mpr ip.2.1.le) (sub_nonneg.mpr ip.2.2.le))
  obtain ⟨ww,aa,cc⟩:=bd p ip
  obtain ⟨tt,pp⟩:=kt p ip
  obtain ⟨uu,qq⟩:=ju p ip
  obtain ⟨pu,pv,r,e⟩:=regular p ip
  have jet:=OrbitFrame.toJet r (mul_pos pu pv) e
  have pd:d (-I) b.T z=b.P z:=jet.tp
  have qd:d I b.Udefect z=b.Q z:=jet.uq
  refine ⟨ww.trans nm,?_,?_,tt.trans (mul_le_mul_of_nonneg_right km dt),
    uu.trans (mul_le_mul_of_nonneg_right jm dt),aa.trans nm,cc.trans nm⟩
  · rw [←pd]; exact (pp (-I) (by simp)).trans km
  · rw [←qd]; exact (qq I Complex.norm_I).trans jm

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
