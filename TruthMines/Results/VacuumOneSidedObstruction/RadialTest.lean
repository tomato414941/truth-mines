module

public import TruthMines.Results.VacuumOneSidedObstruction.Statement.Data
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! # A first-order obstruction on two amplitude parameters -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

private theorem near_axis {f : ℝ → ℝ → ℝ} {ε : ℝ} (he : 0 < ε)
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ a ∈ Icc (0:ℝ) 1, ∀ t ∈ Ico (0:ℝ) δ,
      |f a t - f a 0| < ε := by
  have hu := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))
  obtain ⟨r,hr,h⟩ := Metric.uniformContinuousOn_iff.mp
    (hu.uniformContinuousOn_of_continuous hf.continuousOn) ε he
  refine ⟨min 1 r,lt_min zero_lt_one hr,min_le_left _ _,fun a ha t ht => ?_⟩
  have h₁ : t < 1 := ht.2.trans_le (min_le_left _ _)
  have h₂ : t < r := ht.2.trans_le (min_le_right _ _)
  have hd : dist (a,t) (a,(0:ℝ)) < r := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact max_lt hr h₂
  simpa only [Real.dist_eq] using h (a,t) ⟨ha,ht.1,h₁.le⟩ (a,0) ⟨ha,le_rfl,zero_le_one⟩ hd

/-- Measure a response at the pure wave by two applications of the mean
value theorem. This avoids any second differentiability or homogeneity
assumption on the candidate current. -/
theorem transverse_sign {b c d e : ℝ → ℝ → ℝ}
    (hd : Continuous (fun p : ℝ × ℝ => d p.1 p.2))
    (hc : Continuous (fun p : ℝ × ℝ => c p.1 p.2))
    (h₀ : ∀ a, b a 0 = 0) (he : ∀ a, d a 0 = c a 0)
    (ht : ∀ a t, HasDerivAt (b a) (d a t) t)
    (ha : ∀ a t, HasDerivAt (fun z => b z t) (e a t) a)
    (hs : ∀ a t, 0 ≤ a → 0 < t → 2*a*e a t ≤ b a t - 3*t*c a t) :
    d 1 0 ≤ 0 := by
  by_contra! h
  have hp : 0 < d 1 0 / 8 := by linarith
  obtain ⟨r,hr,_,h₁⟩ := near_axis hp hd
  obtain ⟨s,hs',_,h₂⟩ := near_axis hp hc
  obtain ⟨t,hp,hts⟩ := exists_between (lt_min hr hs')
  have hbt (a : ℝ) : ∃ u ∈ Ioo (0:ℝ) t, d a u * t = b a t := by
    obtain ⟨u,hu,hq⟩ := exists_hasDerivAt_eq_slope (b a) (d a) hp
      (fun x _ => (ht a x).continuousAt.continuousWithinAt) (fun x _ => ht a x)
    rw [h₀,sub_zero,sub_zero,eq_div_iff hp.ne'] at hq
    exact ⟨u,hu,hq⟩
  have hv (a : ℝ) : HasDerivAt (fun z => z*b z t) (b a t + a*e a t) a := by
    simpa using (hasDerivAt_id' a).fun_mul (ha a t)
  obtain ⟨a,hA,hh⟩ := exists_hasDerivAt_eq_slope (fun z => z*b z t)
    (fun a => b a t + a*e a t) zero_lt_one
    (fun x _ => (hv x).continuousAt.continuousWithinAt) (fun x _ => hv x)
  simp only [one_mul,zero_mul,sub_zero,div_one] at hh
  obtain ⟨u,hu,hu'⟩ := hbt a
  obtain ⟨v,hv,hv'⟩ := hbt 1
  have htr := hts.trans_le (min_le_left _ _)
  have h₃ := (abs_lt.mp (h₁ 1 ⟨zero_le_one,le_rfl⟩ v ⟨hv.1.le,hv.2.trans htr⟩)).1
  have h₄ := (abs_lt.mp (h₁ a (Ioo_subset_Icc_self hA) u ⟨hu.1.le,hu.2.trans htr⟩)).2
  have h₅ := (abs_lt.mp (h₂ a (Ioo_subset_Icc_self hA) t
    ⟨hp.le,hts.trans_le (min_le_right _ _)⟩)).1
  have hi : 0 < 2*d 1 v - 3*d a u + 3*c a t := by linarith [he a]
  linarith only [mul_pos hi hp,hs a t hA.1.le hp,hh,hu',hv']

end TruthMines.Results.VacuumOneSidedObstruction
