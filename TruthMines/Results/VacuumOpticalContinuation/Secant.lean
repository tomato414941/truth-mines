module

public import TruthMines.Results.VacuumOpticalContinuation.Sampling

/-! # A trace estimate with no angular derivatives of the ray velocities -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology Pointwise
namespace TruthMines.Results.VacuumOpticalContinuation

/-- Normalized affine segment. After removal of quadratic drift the
half-Hölder modulus need only be square integrable
in angle. The angular regularity assumption is on f, not on its derivative. -/
structure Beam (f g : ℝ → Angle → ℝ) (G : Angle → ℝ) (d C : ℝ) : Prop where
  cont : ContinuousOn G (tile d)
  pos : ∀ x ∈ tile d, 0 ≤ G x
  diff : ∀ x ∈ tile d, ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (fun s => f s x) (g t x) t
  osc : ∀ x ∈ tile d, ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1,
    |g t x - g s x| ≤ (Real.sqrt (G x)) * Real.sqrt |t-s|
  angular : ∀ t ∈ Icc (0:ℝ) 1, ∀ p : ℝ, 0 < p → 3*p ≤ d → ∀ x ∈ tile p,
    |f t 0 - 3*f t x + 3*f t ((2:ℝ) • x) - f t ((3:ℝ) • x)| ≤ C*p^3

variable {f g : ℝ → Angle → ℝ} {G : Angle → ℝ} {d C m p t : ℝ}

def chord (f : ℝ → Angle → ℝ) (t h : ℝ) (x : Angle) : ℝ :=
  (f (t - t*h^10 + h^10) x - f (t - t*h^10) x) / h^10

theorem span_in_unit {h : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hh : 0 < h) (hl : h ≤ 1) :
    t - t*h^10 ∈ Icc (0:ℝ) 1 ∧ t - t*h^10 + h^10 ∈ Icc (0:ℝ) 1 := by
  have hm := pow_le_one₀ hh.le hl (n := 10)
  have hn := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hm)
  have hw := mul_nonneg ht.1 (sub_nonneg.mpr hm)
  have h0 := mul_nonneg ht.1 (pow_nonneg hh.le 10)
  constructor <;> constructor <;> linarith [ht.2,pow_nonneg hh.le 10]

theorem Beam.approx (b : Beam f g G d C) {x : Angle} (hx : x ∈ tile d)
    (ht : t ∈ Icc (0:ℝ) 1) {h : ℝ} (hh : 0 < h) (hl : h ≤ 1) :
    |chord f t h x - g t x| ≤ (Real.sqrt (G x)) * h^5 := by
  obtain ⟨hlow,hup⟩ := span_in_unit ht hh hl
  have sub := Icc_subset_Icc hlow.1 hup.2
  have hd : ∀ y ∈ Icc (t - t*h^10) (t - t*h^10 + h^10),
      HasDerivAt (fun s => f s x) (g y x) y := fun y hy => b.diff x hx y (sub hy)
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope (fun s => f s x) (fun s => g s x)
    (lt_add_of_pos_right (t - t*h^10) (by positivity : 0 < h^10))
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => hd y (Ioo_subset_Icc_self hy))
  rw [add_sub_cancel_left] at e
  have he : chord f t h x = g u x := e.symm
  rw [he]
  refine (b.osc x hx u (sub (Ioo_subset_Icc_self hu)) t ht).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_iff, ← pow_mul, show 5*2 = (10:ℕ) by decide, abs_le]
  refine ⟨by positivity, ?_⟩
  constructor <;> linarith only [hu.1,hu.2,
    mul_nonneg ht.1 (pow_nonneg hh.le 10),mul_le_of_le_one_left (pow_nonneg hh.le 10) ht.2]

theorem Beam.chord_angle (b : Beam f g G d C) (ht : t ∈ Icc (0:ℝ) 1)
    {h : ℝ} (hh : 0 < h) (hl : h ≤ 1) (hp : 0 < p) (hd : 3*p ≤ d)
    {x : Angle} (hx : x ∈ tile p) :
    |chord f t h 0 - 3*chord f t h x + 3*chord f t h ((2:ℝ) • x) -
      chord f t h ((3:ℝ) • x)| ≤ 2*C*p^3/h^10 := by
  let J (u : ℝ) := f u 0 - 3*f u x + 3*f u ((2:ℝ) • x) - f u ((3:ℝ) • x)
  have he (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : |J u| ≤ C*p^3 :=
    b.angular u hu p hp hd x hx
  obtain ⟨h1,h2⟩ := span_in_unit ht hh hl
  calc
    _ = |(J (t - t*h^10 + h^10) - J (t - t*h^10)) / h^10| := by
      unfold chord J
      congr 1
      ring
    _ ≤ _ := by
      rw [abs_div, abs_of_pos (pow_pos hh 10)]
      exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
        ((add_le_add (he _ h2) (he _ h1)).trans (le_of_eq (by ring)))) (by positivity)

end TruthMines.Results.VacuumOpticalContinuation
