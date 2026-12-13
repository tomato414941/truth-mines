module

public import TruthMines.ZetaMultiplicity.MassAlgebra

/-!
# Counting distinct zeros by an integral majorant

A nonnegative integer function detecting every zero of a zeta
function bounds its distinct zero count from above.
-/

@[expose] public noncomputable section

open Filter Real Topology Finset
open scoped Classical

namespace TruthMines.ZetaMultiplicity

variable (K : Type) [Field K] [NumberField K]

/-- Number of different nontrivial zeros up to height `x` divided by the
number counted with multiplicity, including both signs of the height. -/
def distinctProportion (x : ℝ) : ℝ :=
  (zerosUpTo K x).card / heightCount (multiplicity K) x

variable {m : ℂ → ℤ} {w : ℝ} (hm : HasMass m w)
    (hp : ∀ s, 0 ≤ m s) (hd : ∀ s, multiplicity K s ≠ 0 → 0 < m s)

include hm hp hd

theorem HasMass.distinct :
    limsup (distinctProportion K) atTop ≤ w / Module.finrank ℚ K := by
  have hn : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hc := hm.asymptotic.div (riemannVonMangoldt K) (by positivity)
  rw [div_div_div_cancel_right₀ pi_ne_zero] at hc
  have hl : IsBoundedUnder (· ≥ ·) atTop (distinctProportion K) := by
    refine ⟨0, eventually_map.mpr ?_⟩
    filter_upwards [(total_limit K).eventually (eventually_gt_atTop 0)] with x hx
    exact div_nonneg (by positivity) hx.le
  refine le_trans (limsup_le_limsup ?_ hl.isCoboundedUnder_le hc.isBoundedUnder_le)
    hc.limsup_eq.le
  filter_upwards [eventually_gt_atTop 1,
    (total_limit K).eventually (eventually_gt_atTop 0)] with x hx hK
  rw [Pi.div_apply, div_div_div_cancel_right₀ (scale_pos hx).ne', distinctProportion]
  apply div_le_div_of_nonneg_right _ hK.le
  obtain ⟨S,hS⟩ := hm.support x
  have he : zerosUpTo K x ⊆ S := by
    intro z hz
    obtain ⟨hl,hu⟩ := (mem_zerosUpTo K x z).mp hz
    exact hS z hl (hd z hu).ne'
  have hcount : (∑ z ∈ S, if z ∈ zerosUpTo K x then (1:ℝ) else 0) = (zerosUpTo K x).card := by
    rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr he]
  rw [height_sum _ _ hS, ← hcount]
  apply sum_le_sum
  intro z _
  have hnn : 0 ≤ (m z : ℝ) := by exact_mod_cast hp z
  by_cases hz : z ∈ zerosUpTo K x
  · obtain ⟨hu,hn⟩ := (mem_zerosUpTo K x z).mp hz
    rw [ite_eq_left hz, ite_eq_left hu]
    exact_mod_cast (show 1 ≤ m z from hd z hn)
  · rw [ite_eq_right hz]
    split <;> simp [hnn]

end TruthMines.ZetaMultiplicity
