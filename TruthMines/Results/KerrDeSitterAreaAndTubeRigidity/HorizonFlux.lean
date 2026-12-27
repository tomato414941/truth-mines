module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FourCurrentBoundary
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.RouthianVariational
import Mathlib.Tactic

/-! # Recovering the horizon flux limit from first order rod data

Only the normal current has to vanish. In particular no tangential current
is set to zero at a rotation axis. The difference `du-dk`, rather than either
field alone, carries the cancellation of the logarithmic axis terms.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian

private theorem expand_flux (U V Y dk du dY : (ℝ×ℝ)→ℝ) (i : Fin 2) (p : ℝ×ℝ)
    (hu : DifferentiableAt ℝ U p) (hv : DifferentiableAt ℝ V p) :
    let D:=directional (directions i)
    routhianVariationFlux U V Y dk du dY i p =
      2*(U p*V p*D dk p)-2*(dk p*V p*D U p)+2*(U p*(du p-dk p)*D V p)+
        U p*(dY p/V p^3)*D Y p := by
  dsimp only
  fin_cases i <;> simp only [routhianVariationFlux,dxConformal,dyConformal,
    directional_mul_real _ hu hv,div_eq_mul_inv] <;> norm_num [directions] <;> ring

private theorem bound_four {a b c d m t : ℝ} (a₀ : |a|≤m^3*t) (b₀ : |b|≤m^3*t)
    (c₀ : |c|≤m^3*t) (d₀ : |d|≤m^3*t) : |2*a-2*b+2*c+d|≤7*m^3*t := by
  have i:=abs_sub (2*a) (2*b)
  have j:=abs_add_le (2*a-2*b) (2*c)
  have k:=abs_add_le (2*a-2*b+2*c) d
  simp only [abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)] at i j
  linarith

private theorem small_first {u v w M t : ℝ}
    (hu : |u|≤M*t) (hv : |v|≤M) (hw : |w|≤M) :
    |u*v*w|≤M^3*t := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hv
  have hMt : 0 ≤ M*t := (abs_nonneg _).trans hu
  rw [abs_mul,abs_mul]
  calc
    _ ≤ (M*t)*M*M := by gcongr
    _ = _ := by ring

private theorem small_second {u v w M t : ℝ}
    (hu : |u|≤M) (hv : |v|≤M*t) (hw : |w|≤M) :
    |u*v*w|≤M^3*t := by rw [mul_comm u v]; exact small_first hv hu hw

private theorem small_third {u v w M t : ℝ}
    (hu : |u|≤M) (hv : |v|≤M) (hw : |w|≤M*t) :
    |u*v*w|≤M^3*t := by
  have e : u*v*w=w*u*v := by ring
  rw [e]; exact small_first hw hu hv

/-- The horizon data control U and the difference in logarithms of the
two horizon area densities. At the axes V, du-dk and the normal twist
derivative vanish linearly. The remaining bounds are on fields or their
ordinary derivatives, never on the current or its boundary integral. -/
theorem horizon_flux_zero_of_rod_bounds {a b c d μ M : ℝ} (hab : a<b) (hcd : c<d) (hm : 0≤M)
    (U V Y dk du dY : (ℝ×ℝ)→ℝ)
    (smooth : ∀ p∈Ioo a b ×ˢ Ioo c d, DifferentiableAt ℝ U p ∧ DifferentiableAt ℝ V p)
    (bulk : ∀ p∈Ioo a b ×ˢ Ioo c d, ∀i : Fin 2,
      let D:=directional (directions i)
      |U p|≤M ∧ |V p|≤M ∧ |dk p|≤M ∧ |du p-dk p|≤M ∧ |dY p/V p^3|≤M ∧
      |D dk p|≤M ∧ |D U p|≤M ∧ |D V p|≤M ∧ |D Y p|≤M)
    (horizon : ∀ p∈Ioo a b ×ˢ Ioo c d,
      let t:=min (p.1-a) (b-p.1); |U p|≤M*t ∧ |dk p|≤M*t)
    (axis : ∀ p∈Ioo a b ×ˢ Ioo c d,
      let t:=min (p.2-c) (d-p.2); |V p|≤M*t ∧ |du p-dk p|≤M*t ∧
       |directional (directions 1) Y p|≤M*t) :
    Tendsto (shrunkRectBoundaryFlux a b c d (conformalWeights μ)
      (routhianVariationFlux U V Y dk du dY)) (𝓝[>] 0) (𝓝 0) := by
  let J:=routhianVariationFlux U V Y dk du dY
  let W:=max (μ⁻¹^2) 1
  have wpos : 0≤W := (show (0:ℝ)≤1 by norm_num).trans (le_max_right _ _)
  have eq : shrunkRectBoundaryFlux a b c d (conformalWeights μ) J =
      shrunkRectBoundaryFlux a b c d (fun _ _ => 1) (fun i p => conformalWeights μ i p*J i p) := by
    funext δ; simp only [shrunkRectBoundaryFlux,one_mul]
  change Tendsto (shrunkRectBoundaryFlux a b c d (conformalWeights μ) J) _ _
  rw [eq]
  apply FourCurrent.normal_collar_flux_tendsto (K:=W*(7*M^3)) hab hcd (by positivity)
  · intro p ip
    obtain ⟨_,hV,_,hf,hy,hdk,hU',hV',hY'⟩:=bulk p ip 0
    obtain ⟨su,sk⟩:=horizon p ip
    have e:=bound_four (small_first su hV hdk) (small_first sk hV hU')
      (small_first su hf hV') (small_first su hy hY')
    rw [abs_mul]; change |μ⁻¹^2| * |routhianVariationFlux U V Y dk du dY 0 p|≤_
    rw [abs_of_nonneg (sq_nonneg _),expand_flux _ _ _ _ _ _ _ _ (smooth p ip).1 (smooth p ip).2]
    exact (mul_le_mul (le_max_left _ _) e (abs_nonneg _) wpos).trans_eq (by ring)
  · intro p ip
    obtain ⟨hU,hV,hk,hf,hy,hdk,hU',hV',hY'⟩:=bulk p ip 1
    obtain ⟨sv,sf,st⟩:=axis p ip
    have e:=bound_four (small_second hU sv hdk) (small_second hk sv hU')
      (small_second hU sf hV') (small_third hU hy st)
    rw [abs_mul]; change |(1:ℝ)| * |routhianVariationFlux U V Y dk du dY 1 p|≤_
    rw [abs_one,expand_flux _ _ _ _ _ _ _ _ (smooth p ip).1 (smooth p ip).2]
    exact (mul_le_mul (le_max_right _ _) e (abs_nonneg _) wpos).trans_eq (by ring)

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian
