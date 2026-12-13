import TruthMines.HadwigerNelson.SweepGeometry

/-!
# Layers of the angular sweep

Distance `u` is measured inwards from the cut separating the default
choices. A ramp is a triangular region in distance and angular offset.
The increment between nested ramps can be used on any collection
of disjoint height intervals. The intervals for successive increments
are independent.
-/

noncomputable section

open MeasureTheory Set Real Function
open scoped Classical

namespace TruthMines.HadwigerNelson

/-- Common integration depth, within the two-choice strip at every admissible cut. -/
def sweepDepth : ℝ := 1 / 64

theorem depth_pos : 0 < sweepDepth := by norm_num [sweepDepth]

structure Ramp where
  margin : ℝ
  rate : ℝ

namespace Ramp

def width (p : Ramp) (u : ℝ) : ℝ := max (p.margin - max u 0) 0 * p.rate

def area (p : Ramp) : ℝ := p.margin ^ 2 * p.rate / 2

def moment (p : Ramp) : ℝ := p.margin ^ 3 * p.rate / 6

structure Valid (p : Ramp) : Prop where
  start : 0 ≤ p.margin
  stop : p.margin ≤ sweepDepth
  rate : 0 ≤ p.rate

structure Nested (p q : Ramp) : Prop where
  margin : p.margin ≤ q.margin
  rate : p.rate ≤ q.rate

variable {p q : Ramp}

theorem Valid.width_nonneg (hp : p.Valid) (u : ℝ) : 0 ≤ p.width u :=
  mul_nonneg (le_max_right ..) hp.rate

theorem Valid.width_le (hp : p.Valid) (u : ℝ) : p.width u ≤ p.margin * p.rate :=
  mul_le_mul_of_nonneg_right
    (max_le (sub_le_self _ (le_max_right ..)) hp.start) hp.rate

theorem Nested.width_le (h : p.Nested q) (hp : p.Valid) (u : ℝ) : p.width u ≤ q.width u :=
  mul_le_mul (max_le_max (sub_le_sub h.margin le_rfl) le_rfl) h.rate hp.rate (le_max_right ..)

@[fun_prop] theorem continuous_width (p : Ramp) : Continuous p.width := by
  unfold width
  fun_prop

theorem width_zero {u : ℝ} (h : p.margin ≤ u) : p.width u = 0 := by
  rw [width, max_eq_right (sub_nonpos.mpr (h.trans (le_max_left ..))), zero_mul]

theorem width_inside {u : ℝ} (h : u ∈ Icc 0 p.margin) : p.width u = (p.margin - u) * p.rate := by
  rw [width, max_eq_left h.1, max_eq_left (sub_nonneg.mpr h.2)]

theorem Valid.integral (hp : p.Valid) (A B : ℝ) :
    (∫ u in (0 : ℝ)..sweepDepth, p.width u * (A - B * u)) = p.area * A - p.moment * B := by
  have hc : Continuous (fun u => p.width u * (A - B * u)) := by fun_prop
  have hh := hc.intervalIntegrable (μ := volume)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hh 0 p.margin) (hh _ _),
    integral_eq_zero_on hp.stop (f := fun u => p.width u * (A - B * u))
      (fun u hu => by rw [width_zero hu.1, zero_mul]), add_zero]
  have he : EqOn (fun u => p.width u * (A - B * u)) (fun u =>
      p.margin * p.rate * A - p.rate * (A + p.margin * B) * u + p.rate * B * u ^ 2)
      (uIcc 0 p.margin) := by
    rw [uIcc_of_le hp.start]
    intro u hu
    dsimp only
    rw [width_inside hu]
    ring
  rw [intervalIntegral.integral_congr he,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow, area, moment]
  norm_num
  ring

end Ramp

/-- Linear majorant on the length of the arc blocking the other choice. -/
structure Forecast where
  head : ℝ
  rise : ℝ

namespace Forecast

def upper (F : Forecast) (u : ℝ) : ℝ := F.head + F.rise * u

structure Valid (F : Forecast) : Prop where
  head : 0 ≤ F.head
  rise : 0 ≤ F.rise

theorem Valid.nonneg {F : Forecast} (h : F.Valid) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ F.upper u :=
  add_nonneg h.head (mul_nonneg h.rise hu)

@[fun_prop] theorem continuous_upper (F : Forecast) : Continuous F.upper := by
  unfold upper
  fun_prop

end Forecast

/-- The box of directions between two ramps at a fixed distance and height. -/
def ribbon (S : Finset ℝ) (rev : Bool) (p q : Ramp) (F : Forecast) (t u : ℝ) : ℝ :=
  ∫ v in p.width u..q.width u, misses S (F.upper u) (v - separation (sideCoord rev (3/4) t))

theorem measurable_moving_interval {X : Type*} [MeasurableSpace X] {f : X → ℝ → ℝ}
    {a b : X → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hf : Measurable fun p : X × ℝ => f p.1 p.2) :
    Measurable fun z => ∫ x in a z..b z, f z x := by
  simp_rw [integral_mix_mul _ _ (f _)]
  refine (hb.sub ha).mul (measurable_interval _ _ ?_)
  exact hf.comp (show Measurable fun p : X × ℝ =>
    (p.1, mix (a p.1) (b p.1) p.2) by unfold mix; fun_prop)

@[fun_prop] theorem measurable_ribbon {X : Type*} [MeasurableSpace X] (S : Finset ℝ)
    (rev : Bool) (p q : Ramp) (F : Forecast) {t u : X → ℝ}
    (ht : Measurable t) (hu : Measurable u) :
    Measurable fun x => ribbon S rev p q F (t x) (u x) := by
  unfold ribbon
  apply measurable_moving_interval (by fun_prop) (by fun_prop)
  fun_prop

theorem abs_ribbon (S : Finset ℝ) (rev : Bool) {p q : Ramp} (F : Forecast)
    (hp : p.Valid) (hq : q.Valid) (hn : p.Nested q) (t u : ℝ) :
    |ribbon S rev p q F t u| ≤ S.card * (q.margin * q.rate) := by
  refine (abs_interval (fun _ => abs_misses ..)).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr (hn.width_le hp u))]
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ (hp.width_nonneg u)).trans
    (hq.width_le u)) (Nat.cast_nonneg _)

theorem ribbon_height (S : Finset ℝ) (rev : Bool) {p q : Ramp} {F : Forecast}
    (hp : p.Valid) (hn : p.Nested q) {a b h u L : ℝ} (n : ℕ)
    (hB : 0 ≤ F.upper u) (hl : 0 ≤ L) (hfit : n = 0 ∨ F.upper u + (n+1:ℝ)*L ≤ h)
    (ha : 1/4 ≤ a) (hab : a ≤ b) (hb : b ≤ 3/8)
    (hh : 0 ≤ h) (ht : h ≤ turn)
    (hs : h ≤ 2157 / 1000 * (b-a)) :
    (q.width u - p.width u) * ((S.card * (h - F.upper u) - overlap S h +
      (n+1:ℝ)*overlap S (F.upper u) + (overlap S ((n+1:ℝ)*L) - (n+1:ℝ)*overlap S L -
        n*overlap S (2*F.upper u)) / 2) / (2188/1000))
      ≤ ∫ t in a..b, ribbon S rev p q F t u := by
  have hw := hn.width_le hp u
  unfold ribbon
  rw [swap_intervals hab hw (by fun_prop) (fun _ _ => abs_misses ..)]
  rw [← smul_eq_mul, ← intervalIntegral.integral_const]
  refine intervalIntegral.integral_mono_on hw intervalIntegrable_const ?_
    (fun v _ => average_misses S rev v n hB hl hfit ha hab hb hh ht hs)
  refine ii_of_bound ?_ (fun _ => abs_interval (fun _ => abs_misses ..)) _ _
  apply measurable_interval
  fun_prop


def layerGain (p q : Ramp) (F : Forecast) (h : ℝ) : ℝ :=
  ((q.area - p.area) * (h - F.head) - (q.moment - p.moment) * F.rise) / (2188/1000)

def layerWeight (p q : Ramp) : ℝ :=
  (q.area - p.area) / (2188/1000)

/-- A certified lower bound for the mean forecast over one ribbon. -/
def MeanBound (p q : Ramp) (F : Forecast) (c : ℝ) : Prop :=
  (q.area - p.area) * (c - F.head) ≤ (q.moment - p.moment) * F.rise

/-- The mean depth between nested ramps is at most half the larger
margin. This remains true when the slope increases between levels. -/
theorem Ramp.Nested.moment_le {p q : Ramp} (hn : p.Nested q) (hp : p.Valid) :
    2 * (q.moment - p.moment) ≤ (q.area - p.area) * q.margin := by
  have he := mul_nonneg (pow_nonneg (hp.start.trans hn.margin) 3)
    (sub_nonneg.mpr hn.rate)
  have he' := mul_nonneg (mul_nonneg (sq_nonneg (q.margin - p.margin))
    (add_nonneg (hp.start.trans hn.margin) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hp.start))) hp.rate
  unfold Ramp.area Ramp.moment
  linarith only [he, he']

/-- Use a secant to bound the overlap cost at twice the forecast. -/
theorem Forecast.secant (S : Finset ℝ) {F : Forecast} (hf : F.Valid)
    {s T : ℝ} (hs : 0 ≤ s) (hT : F.upper s ≤ T) :
    ∃ η : ℝ, 0 ≤ η ∧ η*s ≤ overlap S (2*T) - overlap S (2*F.head) ∧
      ∀ u ∈ Icc 0 s, overlap S (2*F.upper u) ≤ overlap S (2*F.head) + η*u := by
  have h₀ : F.head ≤ T := (le_add_of_nonneg_right (mul_nonneg hf.rise hs)).trans hT
  have h₁ := overlap_mono S (mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℝ) ≤ 2))
  rcases hs.eq_or_lt with rfl | hs
  · exact ⟨0, le_rfl, by simpa, by simp [upper]⟩
  let η := (overlap S (2*T) - overlap S (2*F.head)) / s
  have he : η * s = overlap S (2*T) - overlap S (2*F.head) := div_mul_cancel₀ _ hs.ne'
  refine ⟨η, div_nonneg (sub_nonneg.mpr h₁) hs.le, he.le, ?_⟩
  rintro u ⟨hu, hu'⟩
  obtain ⟨γ, hg, _, hslope⟩ := overlap_support S (2*F.upper u)
  have hl := mul_le_mul_of_nonneg_left (hslope (2*F.head) (by linarith [hf.head]))
    (sub_nonneg.mpr hu')
  have hr := mul_le_mul_of_nonneg_left (hslope (2*T) (by linarith [hf.head])) hu
  have hj := mul_le_mul_of_nonneg_left hT (mul_nonneg hu hg)
  apply le_of_mul_le_mul_left _ hs
  unfold upper at *
  linarith only [hl, hr, hj, congrArg (· * u) he]

/-- Lower bound obtained on one patch, with a window of length
`(n+1)*L` common to the two target positions. -/
def patchReward (S : Finset ℝ) (p q : Ramp) (F : Forecast) (h c L T : ℝ) (n : ℕ) :=
  S.card * layerGain p q F h +
    (layerWeight p q * (n+1:ℝ) * overlap S c +
      layerWeight p q / 2 * overlap S ((n+1:ℝ)*L)) -
    (layerWeight p q * overlap S h + layerWeight p q * (n+1:ℝ) / 2 * overlap S L +
      layerWeight p q * n / 4 * (overlap S (2*F.head) + overlap S (2*T)))

set_option maxHeartbeats 800000 in
theorem ribbon_bound (S : Finset ℝ) (rev : Bool) {p q : Ramp} {F : Forecast}
    (hp : p.Valid) (hq : q.Valid) (hn : p.Nested q) (hf : F.Valid)
    {a b h c L T : ℝ} (n : ℕ) (hl : 0 ≤ L) (hT : F.upper q.margin ≤ T)
    (hfit : n = 0 ∨ T + (n+1:ℝ)*L ≤ h) (hc : MeanBound p q F c)
    (ha : 1/4 ≤ a) (hab : a ≤ b) (hb : b ≤ 3/8)
    (hh : 0 ≤ h) (ht : h ≤ turn)
    (hs : h ≤ 2157 / 1000 * (b-a)) :
    patchReward S p q F h c L T n ≤
      ∫ t in a..b, ∫ u in (0:ℝ)..sweepDepth, ribbon S rev p q F t u := by
  obtain ⟨γ, hg, _, hslope⟩ := overlap_support S c
  obtain ⟨η, hη, hη', hline⟩ := Forecast.secant S hf hq.start hT
  let A := (S.card * (h - F.head) - overlap S h + (n+1:ℝ)*(overlap S c + γ * (F.head - c)) +
    (overlap S ((n+1:ℝ)*L) - (n+1:ℝ)*overlap S L - n*overlap S (2*F.head)) / 2) / (2188/1000)
  let B := ((S.card - (n+1:ℝ)*γ) * F.rise + n*η/2) / (2188/1000)
  have he (r : Ramp) : Continuous (fun u => r.width u * (A - B * u)) := by fun_prop
  rw [swap_intervals hab depth_pos.le (by fun_prop) (abs_ribbon S rev F hp hq hn)]
  calc
    _ ≤ ∫ u in (0:ℝ)..sweepDepth, (q.width u * (A - B*u) - p.width u * (A - B*u)) := by
      rw [intervalIntegral.integral_sub ((he q).intervalIntegrable _ _)
        ((he p).intervalIntegrable _ _), hq.integral, hp.integral, patchReward, layerGain, layerWeight]
      have hA : 0 ≤ q.area - p.area :=
        sub_nonneg.mpr (div_le_div_of_nonneg_right
          (mul_le_mul (pow_le_pow_left₀ hp.start hn.margin 2) hn.rate hp.rate (sq_nonneg _))
          (by norm_num))
      have h₁ := mul_le_mul_of_nonneg_left hc (mul_nonneg (by positivity : 0 ≤ (n+1:ℝ)) hg)
      have h₂ := mul_le_mul_of_nonneg_left (hn.moment_le hp)
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hη)
      have h₃ := mul_le_mul_of_nonneg_left hη' (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hA)
      unfold A B
      linarith only [h₁, h₂, h₃]
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on depth_pos.le (Continuous.intervalIntegrable
        (by fun_prop) _ _)
      · refine ii_of_bound ?_ (fun _ => abs_interval (fun _ => abs_ribbon S rev F hp hq hn _ _)) _ _
        apply measurable_interval
        fun_prop
      intro u hu
      rcases le_total u q.margin with hu' | hu'
      · have hb' : F.upper u ≤ T :=
          (add_le_add_right (mul_le_mul_of_nonneg_left hu' hf.rise) _).trans hT
        have hfit' : n = 0 ∨ F.upper u + (n+1:ℝ)*L ≤ h :=
          hfit.imp_right (fun h => le_trans (add_le_add_left hb' _) h)
        refine le_trans ?_ (ribbon_height S rev hp hn n (hf.nonneg hu.1) hl hfit' ha hab hb hh ht hs)
        rw [← sub_mul]
        apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hn.width_le hp u))
        have hi := mul_le_mul_of_nonneg_left (hslope (F.upper u) (hf.nonneg hu.1))
          (by positivity : 0 ≤ (n+1:ℝ))
        have hj := mul_le_mul_of_nonneg_left (hline u ⟨hu.1, hu'⟩) (Nat.cast_nonneg (α := ℝ) n)
        unfold A B Forecast.upper at *
        linarith only [hi, hj]
      · simp [ribbon, Ramp.width_zero hu', Ramp.width_zero (hn.margin.trans hu')]

end TruthMines.HadwigerNelson