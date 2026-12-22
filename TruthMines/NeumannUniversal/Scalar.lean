import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar inequalities at one frequency

`f` is the occupied mass of a plane wave, `T` its occupied energy, `t` the squared frequency and
`r` the pairing of the occupied gradient with the unoccupied part of the wave.
-/

namespace TruthMines.NeumannUniversal

/-- Below the level the pairing is controlled with an extra factor `t`. -/
theorem pairing_low {f T t r θ : ℝ} (hθ : 0 < θ) (hf : 0 < f) (hT : 0 ≤ T)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hK : 1 - t ≤ f - T)
    (hcap : (r - T) ^ 2 ≤ t * T * f)
    (hr : r ^ 2 * f ≤ (t * T * f - (r - T) ^ 2) * (1 - f)) :
    r ≤ t * T + t * (θ * f + T / θ) / 2 := by
  have h1 : (1 - f) * (1 - t) ≤ t * f := by nlinarith
  have h2 : r ^ 2 * (1 - t) ≤ t ^ 2 * T * f - t * (r - T) ^ 2 := by
    have h3 : r ^ 2 * f * (1 - t) ≤ (t * T * f - (r - T) ^ 2) * (t * f) := by
      calc r ^ 2 * f * (1 - t) ≤ (t * T * f - (r - T) ^ 2) * (1 - f) * (1 - t) :=
            mul_le_mul_of_nonneg_right hr (by linarith)
        _ = (t * T * f - (r - T) ^ 2) * ((1 - f) * (1 - t)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by linarith)
    have h4 : (r ^ 2 * (1 - t)) * f ≤ (t ^ 2 * T * f - t * (r - T) ^ 2) * f := by linarith
    exact le_of_mul_le_mul_right h4 hf
  have h5 : (r - t * T) ^ 2 ≤ t ^ 2 * (T * f) := by
    nlinarith [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht1)) (sq_nonneg T)]
  have hq : T / θ * θ = T := div_mul_cancel₀ T hθ.ne'
  have hq0 : 0 ≤ T / θ := div_nonneg hT hθ.le
  have h6 : (r - t * T) ^ 2 ≤ (t * (θ * f + T / θ) / 2) ^ 2 := by
    refine h5.trans ?_
    have : T * f ≤ ((θ * f + T / θ) / 2) ^ 2 := by
      have hh : T * f = (θ * f) * (T / θ) := by field_simp
      rw [hh]; nlinarith [sq_nonneg (θ * f - T / θ)]
    calc t ^ 2 * (T * f) ≤ t ^ 2 * ((θ * f + T / θ) / 2) ^ 2 :=
          mul_le_mul_of_nonneg_left this (sq_nonneg t)
      _ = _ := by ring
  have h7 := abs_le_of_sq_le_sq' h6 (by positivity)
  linarith [h7.2]

/-- The unconditional bound on the pairing. -/
theorem pairing_high {f T t r θ : ℝ} (hθ : 0 < θ) (hf : 0 ≤ f) (hT : 0 ≤ T) (ht : 0 ≤ t)
    (hcap : (r - T) ^ 2 ≤ t * T * f) :
    r ≤ T + (θ * t * f + T / θ) / 2 := by
  have hq0 : 0 ≤ T / θ := div_nonneg hT hθ.le
  have h6 : (r - T) ^ 2 ≤ ((θ * t * f + T / θ) / 2) ^ 2 := by
    refine hcap.trans ?_
    have hh : t * T * f = (θ * t * f) * (T / θ) := by field_simp
    rw [hh]; nlinarith [sq_nonneg (θ * t * f - T / θ)]
  have h7 := abs_le_of_sq_le_sq' h6 (by positivity)
  linarith [h7.2]

/-- The dual inequality at one frequency. Here `g` is the radial derivative term, `b` the
position budget, `δ` the divergence of the field and `l` the extra Kröger weight. -/
theorem dual_pointwise {f T t r θ c ν m l δ g b : ℝ} (hc : 0 ≤ c)
    (hT : 0 ≤ T) (hTf : T ≤ f) (hl : 0 ≤ l) (hK : 1 - t ≤ f - T)
    (hcs : -(2 * c * (t * f + r) + c * g) ≤ ν * b + c ^ 2 * t * (f - T - 1 + t) / ν)
    (hlow : t ≤ 1 → r ≤ t * T + t * (θ * f + T / θ) / 2)
    (hhigh : r ≤ T + (θ * t * f + T / θ) / 2)
    (h0 : l + c ^ 2 * t / ν - δ ≤ 1 - ν * m - (2 + θ) * t * c)
    (h1 : t ≤ 1 → c * t * (2 + 1 / θ) ≤ 1 - ν * m - (2 + θ) * t * c)
    (h2 : 1 ≤ t → c * (2 + 1 / θ) ≤ 1 - ν * m - (2 + θ) * t * c) :
    (l + c ^ 2 * t / ν) * (1 - t) ≤
      c * g + (f - T) * δ + (1 - ν * m) * f + ν * b := by
  set D := 1 - ν * m - (2 + θ) * t * c with hD
  have hE : c ^ 2 * t * (f - T - 1 + t) / ν = c ^ 2 * t / ν * (f - T) - c ^ 2 * t / ν * (1 - t) := by
    ring
  rw [hE] at hcs
  have hlK : l * (1 - t) ≤ l * (f - T) := mul_le_mul_of_nonneg_left hK hl
  have hDD : (l + c ^ 2 * t / ν - δ) * (f - T) ≤ D * (f - T) :=
    mul_le_mul_of_nonneg_right h0 (by linarith)
  have hmain : 2 * c * (t * f + r) + D * (f - T) ≤ (1 - ν * m) * f := by
    rcases le_total t 1 with ht | ht
    · have hr := mul_le_mul_of_nonneg_left (hlow ht) hc
      have hT' := mul_le_mul_of_nonneg_right (h1 ht) hT
      have e : c * t * (2 + 1 / θ) * T = 2 * (c * (t * T)) + c * (t * (T / θ)) := by ring
      rw [e] at hT'
      have e2 : c * (t * T + t * (θ * f + T / θ) / 2) =
        c * (t * T) + (c * t * θ * f + c * (t * (T / θ))) / 2 := by ring
      rw [e2] at hr
      have e3 : D * f = (1 - ν * m) * f - (2 + θ) * t * c * f := by rw [hD]; ring
      nlinarith
    · have hr := mul_le_mul_of_nonneg_left hhigh hc
      have hT' := mul_le_mul_of_nonneg_right (h2 ht) hT
      have e : c * (2 + 1 / θ) * T = 2 * (c * T) + c * (T / θ) := by ring
      rw [e] at hT'
      have e2 : c * (T + (θ * t * f + T / θ) / 2) =
        c * T + (c * t * θ * f + c * (T / θ)) / 2 := by ring
      rw [e2] at hr
      have e3 : D * f = (1 - ν * m) * f - (2 + θ) * t * c * f := by rw [hD]; ring
      nlinarith
  nlinarith

end TruthMines.NeumannUniversal
