module

public import TruthMines.Results.VacuumOpticalContinuation.Trace
public import TruthMines.Results.VacuumOpticalContinuation.Drift

/-! # Angular interpolation and the Jacobi equation -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology Pointwise
namespace TruthMines.Results.VacuumOpticalContinuation

def corrected (f : ℝ → Angle → ℝ) (t : ℝ) (x : Angle) :=
  adjust (quad fun z => f z x) (fun z => f z x) t

def accel (f : ℝ → Angle → ℝ) (x : Angle) := quad fun z => f z x

variable {f F K : ℝ → Angle → ℝ} {d C p m : ℝ}

theorem corrected_bound {t : ℝ} {x : Angle} {a : ℝ}
    (ht : t ∈ seg) (h : ∀ u ∈ seg, |third f u x| ≤ a) :
    |third (corrected f) t x| ≤ 9*a := by
  have hm : (1/2:ℝ) ∈ seg := by norm_num [seg]
  have h0 := abs_le.mp (h 0 start)
  have h1 := abs_le.mp (h 1 finish)
  have h2 := abs_le.mp (h (1/2) hm)
  have hh : |quad (fun z => third f z x)| ≤ 16*a := by
    unfold quad
    rw [abs_le]
    constructor <;> linarith
  have k : |quad (fun z => third f z x) * t^2| ≤ 16*a := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg t)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht.1 ht.2)).trans hh
  rw [show third (corrected f) t x =
       third f t x - quad (fun z => third f z x) * t^2/2 by
       unfold corrected third adjust quad
       ring]
  have u := abs_le.mp (h t ht)
  rw [abs_le] at k ⊢
  constructor <;> linarith only [u.1,u.2,k.1,k.2]

/-- C¹ accuracy of the quadratic interpolant. The only derivative input
besides the Jacobi equation is an angular third-difference bound on length
squared. The energy cost is a two-dimensional integral over the tile. -/
theorem transverse_trace
    (hr : ∀ x ∈ tile d, ∃ H e h : ℝ → ℝ, Ray (fun t => F t x) H e h (fun t => K t x))
    (df : ∀ x ∈ tile d, ∀ t ∈ seg, HasDerivAt (fun z => f z x) (F t x) t)
    (ca : ContinuousOn (fun x => total (fun t => K t x)) (tile d))
    (ang : ∀ t ∈ seg, ∀ a : ℝ, 0 < a → 3*a ≤ d → ∀ x ∈ tile a, |third f t x| ≤ C*a^3)
    (hp : 0 < p) (hd : 3*p ≤ d) (hm : 0 ≤ m) (hc : 9*C*p^3 ≤ m)
    (hg : 90000000*(∫ x in tile d, total (fun t => K t x)) ≤ (p*m)^2)
    {t : ℝ} (ht : t ∈ seg) : |F t 0 - affine (fun z => f z 0) t| ≤ 4156*m := by
  let G (x : Angle) := 90000000*total (fun z => K z x)
  let g (u : ℝ) (x : Angle) := F u x - accel f x * u
  have b : Beam (corrected f) g G d (9*C) := by
    refine ⟨continuousOn_const.mul ca, ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨_,_,_,r⟩ := hr x hx
      exact mul_nonneg (by norm_num) r.energy_pos
    · intro x hx u hu
      exact adjust_deriv (df x hx u hu) _
    · intro x hx u hu v hv
      obtain ⟨_,_,_,r⟩ := hr x hx
      exact r.fitted (df x hx) hu hv
    · intro u hu a ha ad x hx
      have h := corrected_bound hu (fun w hw => ang w hw a ha ad x hx)
      rwa [← mul_assoc] at h
  have hb : (∫ x in tile d, G x) ≤ (p*m)^2 := by
    unfold G
    rw [integral_const_mul]
    exact hg
  have v := b.velocity ht hp hd hm hc hb
  rw [show F t 0 - affine (fun z => f z 0) t =
      g t 0 - (corrected f 1 0 - corrected f 0 0) by
      unfold g corrected adjust accel affine
      ring]
  exact v

end TruthMines.Results.VacuumOpticalContinuation
