module

public import TruthMines.Results.VacuumOneSidedObstruction.AdaptRates
import Mathlib.Tactic.Ring

/-! # Perturbing the clock by a stationary scalar -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

open Wave

variable {g : MetricField} {E : BasisField} {U : Set Vec} {s f : Vec → ℝ} {p : Vec}

theorem add_leg (he : slicing g U s E) (ho : IsOpen U) (hp : p ∈ U)
    (hf : ContDiff ℝ ∞ f) (a : I) :
    along E a (s+f) p = along E a s p + along E a f p := by
  unfold along
  have h := (he.1.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)
  rw [fderiv_add h (hf.differentiable (by simp) _)]
  rfl

theorem fixed_leg (hg : vacuum g U) (he : slicing g U s E) (hp : p ∈ U)
    (hf : ContDiff ℝ ∞ f) (hz : ∀ i, dx i f p = 0) (a : I) :
    along E a (s+f) p = along E a s p := by
  rw [add_leg he hg.1 hp hf,at_leg E a f]
  simp [hz]

theorem add_time (hg : vacuum g U) (he : slicing g U s E) (hp : p ∈ U)
    (hf : ContDiff ℝ ∞ f) (hz : ∀ i, dx i f p = 0) : timelikeAt E (s+f) p := by
  simp only [timelikeAt,fixed_leg hg he hp hf hz]
  exact (he.2.2 p hp).2

theorem rate_sum {i : I} {F : I → Vec → ℝ} {a : Vec} (h : ∀ j, Rate p i (F j) (a j)) :
    Rate p i (fun q => ∑ j, F j q) (∑ j, a j) := by
  simp only [Fin.sum_univ_four]
  exact (((h 0).add (h 1)).add (h 2)).add (h 3)

theorem spatial_rate (hg : vacuum g U) (he : slicing g U s E) (hp : p ∈ U)
    (hf : ContDiff ℝ ∞ f) (hz : ∀ i, dx i f p = 0) {a : I} (ha : a ≠ 0) (i : I) :
    Rate p i (along E a (s+f)) (∑ j, E p a j * dx i (dx j f) p) := by
  refine rate_congr (f := fun q => ∑ j, E q a j * dx j f q) ?_ (rate_sum ?_)
  · filter_upwards [hg.1.mem_nhds hp] with q hq
    rw [add_leg he hg.1 hq hf,(he.2.2 q hq).2.2 a ha,zero_add,at_leg]
  · intro j
    refine ((rate_local hg.1 hp (he.2.1 a j) i).mul
      (rate_of_smooth (partial_smooth hf j) p i)).eq ?_
    simp [hz]

theorem adapt_added (hg : vacuum g U) (he : slicing g U s E) (hp : p ∈ U)
    (hf : ContDiff ℝ ∞ f) (hz : ∀ i, dx i f p = 0)
    (x y : Vec)
    (h₁ : ∀ i, ∑ j, E p 1 j * dx i (dx j f) p = -x i * along E 0 s p)
    (h₂ : ∀ i, ∑ j, E p 2 j * dx i (dx j f) p = -y i * along E 0 s p)
    (h₃ : ∀ i, ∑ j, E p 3 j * dx i (dx j f) p = 0) :
    Tilt E (mix (adapt E (s+f)) E) p
      (fun a => (act (E p) x a) • Ax + (act (E p) y a) • Ay) := by
  have ht := he.1.add hf.contDiffOn
  have hn := add_time hg he hp hf hz
  obtain ⟨_,hv,hp',_,hm⟩ := adapt_local hg he hp ht hn
  refine mix_tilt (fun a b => (rate_local hv.1 hp' (hm a b) 0).diff)
    (fun a b => (rate_local hg.1 hp (he.2.1 a b) 0).diff) (adapt_id hn) ?_
  have h0 := (rate_local hg.1 hp (smooth_leg hg.1 he.2.1 ht 0) 0).diff
  have hx (i : I) := adapt_rate (i := i) (a := x i) (b := y i) hn h0
    ((spatial_rate hg he hp hf hz (by decide) _).eq (h₃ i))
    ((spatial_rate hg he hp hf hz (by decide) _).eq
      ((h₁ i).trans (by rw [fixed_leg hg he hp hf hz])))
    ((spatial_rate hg he hp hf hz (by decide) _).eq
      ((h₂ i).trans (by rw [fixed_leg hg he hp hf hz])))
  intro a b c
  rw [at_leg]
  simp only [hx,Pi.add_apply,Pi.smul_apply,smul_eq_mul,act,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end RT

end TruthMines.Results.VacuumOneSidedObstruction
