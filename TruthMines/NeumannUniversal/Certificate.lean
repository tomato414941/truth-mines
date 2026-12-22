import TruthMines.NeumannUniversal.Integral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Radial certificates

The field is `ξ ↦ α (ρ² - |ξ|²)₊² ξ`. The analytic conditions reduce to three polynomial
inequalities on intervals, and the count bound reduces to two polynomial integrals.
-/

open MeasureTheory Set Metric
open scoped InnerProductSpace

noncomputable section
namespace TruthMines.NeumannUniversal

lemma hasDerivAt_max_sq (x : ℝ) : HasDerivAt (fun y : ℝ => max y 0 ^ 2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [max_eq_right h.le, mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    rw [max_eq_right (le_of_lt hy)]; norm_num
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h : Filter.Tendsto (fun t : ℝ => max t 0) (nhdsWithin 0 {0}ᶜ) (nhds (2 * max 0 0)) := by
      have hc : Continuous fun t : ℝ => max t 0 := by fun_prop
      simpa using hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    rcases le_total t 0 with h | h
    · simp [max_eq_right h]
    · simp [max_eq_left h, sq, ht0]
  · rw [max_eq_left h.le]
    refine ((hasDerivAt_pow 2 x).congr_deriv (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    rw [max_eq_left (le_of_lt hy)]

/-- Integral over a half line of a function given by two continuous pieces. -/
lemma integral_two_pieces {f p q : ℝ → ℝ} {ρ : ℝ} (hρ : 1 ≤ ρ) (hp : Continuous p)
    (hq : Continuous q) (h1 : EqOn f p (Ioc 0 1)) (h2 : EqOn f q (Ioc 1 ρ))
    (h3 : EqOn f (fun _ => 0) (Ioi ρ)) :
    IntegrableOn f (Ioi 0) ∧
      ∫ y in Ioi 0, f y = (∫ y in (0 : ℝ)..1, p y) + ∫ y in (1 : ℝ)..ρ, q y := by
  have i1 : IntegrableOn f (Ioc 0 1) :=
    (hp.integrableOn_Ioc).congr_fun h1.symm measurableSet_Ioc
  have i2 : IntegrableOn f (Ioc 1 ρ) :=
    (hq.integrableOn_Ioc).congr_fun h2.symm measurableSet_Ioc
  have i3 : IntegrableOn f (Ioi ρ) := integrableOn_zero.congr_fun h3.symm measurableSet_Ioi
  have hu : Ioi (0 : ℝ) = Ioc 0 1 ∪ (Ioc 1 ρ ∪ Ioi ρ) := by
    rw [Ioc_union_Ioi_eq_Ioi hρ, Ioc_union_Ioi_eq_Ioi zero_le_one]
  have d1 : Disjoint (Ioc (1 : ℝ) ρ) (Ioi ρ) := Ioc_disjoint_Ioi le_rfl
  have d2 : Disjoint (Ioc (0 : ℝ) 1) (Ioc 1 ρ ∪ Ioi ρ) := by
    rw [Ioc_union_Ioi_eq_Ioi hρ]; exact Ioc_disjoint_Ioi le_rfl
  rw [hu]
  refine ⟨i1.union (i2.union i3), ?_⟩
  rw [setIntegral_union d2 (measurableSet_Ioc.union measurableSet_Ioi) i1 (i2.union i3),
    setIntegral_union d1 measurableSet_Ioi i2 i3, setIntegral_congr_fun measurableSet_Ioc h1,
    setIntegral_congr_fun measurableSet_Ioc h2, setIntegral_congr_fun measurableSet_Ioi h3,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hρ]
  simp

/-- Polynomial integral. -/
lemma integral_poly (e : ℕ → ℝ) (m : ℕ) (a b : ℝ) :
    ∫ y in a..b, ∑ i ∈ Finset.range m, e i * y ^ i =
      ∑ i ∈ Finset.range m, e i * ((b ^ (i + 1) - a ^ (i + 1)) / (i + 1)) := by
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

variable {n : ℕ} {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] {M : WaveModel n V L} {N : ℕ} {κ : ℝ}

/-- The slack left by the pairing bound, for the field profile `α (ρ² - t)²`. -/
def slack (n : ℕ) (ν θ α ρ t : ℝ) : ℝ := 1 - ν * n - (2 + θ) * t * (α * (ρ ^ 2 - t) ^ 2)

/-- Divergence of the field. -/
def divg (n : ℕ) (α ρ t : ℝ) : ℝ := n * (α * (ρ ^ 2 - t) ^ 2) - 4 * α * t * (ρ ^ 2 - t)

/-- Polynomial conditions on a radial certificate. -/
structure Admissible (n : ℕ) (ν θ α ρ : ℝ) : Prop where
  nu : 0 < ν
  theta : 0 < θ
  alpha : 0 ≤ α
  rho : 1 ≤ ρ
  room : ν * n ≤ 1
  inner : ∀ t, 0 ≤ t → t ≤ ρ ^ 2 →
    (α * (ρ ^ 2 - t) ^ 2) ^ 2 * t / ν ≤ slack n ν θ α ρ t + divg n α ρ t
  low : ∀ t, 0 ≤ t → t ≤ 1 → α * (ρ ^ 2 - t) ^ 2 * t * (2 + 1 / θ) ≤ slack n ν θ α ρ t
  high : ∀ t, 1 ≤ t → t ≤ ρ ^ 2 → α * (ρ ^ 2 - t) ^ 2 * (2 + 1 / θ) ≤ slack n ν θ α ρ t

/-- The radial value of a certificate. -/
def value (n : ℕ) (ν θ α ρ : ℝ) : ℝ :=
  n * ((∫ y in (0 : ℝ)..1, y ^ (n - 1) *
      ((slack n ν θ α ρ (y ^ 2) + divg n α ρ (y ^ 2)) * (1 - y ^ 2))) +
    ∫ y in (1 : ℝ)..ρ, y ^ (n - 1) *
      ((α * (ρ ^ 2 - y ^ 2) ^ 2) ^ 2 * y ^ 2 / ν * (1 - y ^ 2)))

/-- An admissible certificate bounds the number of low modes. -/
theorem value_le (hn : n ≠ 0) (K : M.LowModes N) (C : WaveCalculus M κ) {ν θ α ρ : ℝ}
    (A : Admissible n ν θ α ρ) :
    value n ν θ α ρ * volume.real (ball (0 : Space n) 1) ≤ κ * N := by
  have hρ0 : 0 < ρ := zero_lt_one.trans_le A.rho
  set c : ℝ → ℝ := fun t => α * max (ρ ^ 2 - t) 0 ^ 2 with hcdef
  set c' : ℝ → ℝ := fun t => -(2 * α * max (ρ ^ 2 - t) 0) with hc'def
  set l : ℝ → ℝ := fun t => if t < 1 then
    slack n ν θ α ρ t + divg n α ρ t - (α * (ρ ^ 2 - t) ^ 2) ^ 2 * t / ν else 0 with hldef
  have hin : ∀ t, t ≤ ρ ^ 2 → c t = α * (ρ ^ 2 - t) ^ 2 ∧ c' t = -(2 * α * (ρ ^ 2 - t)) :=
    fun t ht => by simp only [hcdef, hc'def, max_eq_left (sub_nonneg.mpr ht), and_self]
  have hout : ∀ t, ρ ^ 2 ≤ t → c t = 0 ∧ c' t = 0 := fun t ht => by
    simp only [hcdef, hc'def, max_eq_right (sub_nonpos.mpr ht)]; norm_num
  have h1ρ : 1 ≤ ρ ^ 2 := one_le_pow₀ A.rho
  let w : ℝ → ℝ := fun t => (l t + c t ^ 2 * t / ν) * (1 - t)
  have hpieces := integral_two_pieces (f := fun y => y ^ (n - 1) * w (y ^ 2))
    (p := fun y => y ^ (n - 1) *
      ((slack n ν θ α ρ (y ^ 2) + divg n α ρ (y ^ 2)) * (1 - y ^ 2)))
    (q := fun y => y ^ (n - 1) * ((α * (ρ ^ 2 - y ^ 2) ^ 2) ^ 2 * y ^ 2 / ν * (1 - y ^ 2)))
    A.rho (by unfold slack divg; fun_prop) (by fun_prop)
    (fun y hy => by
      have hy2 : y ^ 2 ≤ 1 := pow_le_one₀ hy.1.le hy.2
      simp only [w, (hin _ (hy2.trans h1ρ)).1]
      rcases hy2.lt_or_eq with h | h
      · simp only [hldef, h, ite_true]; ring
      · rw [h]; ring)
    (fun y hy => by
      have hy2 : ¬ y ^ 2 < 1 := not_lt.mpr (one_le_pow₀ hy.1.le)
      have hy3 : y ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (zero_le_one.trans hy.1.le) hy.2 2
      simp only [w, (hin _ hy3).1, hldef, hy2, ite_false]; ring)
    (fun y hy => by
      have hy3 : ρ ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hρ0.le (le_of_lt hy) 2
      have hy2 : ¬ y ^ 2 < 1 := not_lt.mpr (h1ρ.trans hy3)
      simp only [w, (hout _ hy3).1, hldef, hy2, ite_false]; ring)
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have : Nontrivial (Space n) := inferInstance
  have hdim : Module.finrank ℝ (Space n) = n := by simp
  have hint : Integrable fun ξ : Space n => w (‖ξ‖ ^ 2) := by
    have h := (integrable_fun_norm_addHaar (volume : Measure (Space n))
      (f := fun r => w (r ^ 2))).mpr
    rw [hdim] at h
    exact h (by simpa only [smul_eq_mul] using hpieces.1)
  have hval : ∫ ξ : Space n, w (‖ξ‖ ^ 2) =
      value n ν θ α ρ * volume.real (ball (0 : Space n) 1) := by
    have h := integral_fun_norm_addHaar (volume : Measure (Space n)) (fun r => w (r ^ 2))
    rw [hdim] at h
    rw [h]
    simp only [smul_eq_mul, nsmul_eq_mul]
    rw [hpieces.2, value]; ring
  rw [← hval]
  have hdiv : ∀ t, t ≤ ρ ^ 2 → n * c t + 2 * t * c' t = divg n α ρ t := fun t ht => by
    rw [(hin t ht).1, (hin t ht).2, divg]; ring
  have hsl : ∀ t, t ≤ ρ ^ 2 → 1 - ν * n - (2 + θ) * t * c t = slack n ν θ α ρ t := fun t ht => by
    rw [(hin t ht).1, slack]
  refine K.count_bound C (c := c) (c' := c') (l := l) (R := ρ ^ 2) A.nu A.theta (fun t => ?_)
    (by simp only [hc'def]; fun_prop) (fun t ht => (hout t ht).1) (fun t ht => (hout t ht).2)
    (fun t => mul_nonneg A.alpha (sq_nonneg _)) (fun t ht => ?_) hint (fun t ht => ?_)
    (fun t ht ht1 => ?_) (fun t ht => ?_)
  · have h1 : HasDerivAt (fun s : ℝ => ρ ^ 2 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (ρ ^ 2)
    have h2 := ((hasDerivAt_max_sq (ρ ^ 2 - t)).comp t h1).const_mul α
    refine h2.congr_deriv ?_
    simp only [hc'def]; ring
  · simp only [hldef]
    split_ifs with h
    · linarith [A.inner t ht (h.le.trans h1ρ)]
    · exact le_rfl
  · rcases le_total t (ρ ^ 2) with h | h
    · rw [hdiv t h, hsl t h, (hin t h).1]
      simp only [hldef]
      split_ifs with h1
      · linarith
      · linarith [A.inner t ht h]
    · have h1 : ¬ t < 1 := not_lt.mpr (h1ρ.trans h)
      rw [(hout t h).1, (hout t h).2]
      simp only [hldef, h1, ite_false]
      have := A.room
      simp only [mul_zero, add_zero, sub_zero, zero_pow two_ne_zero, zero_mul, zero_div]
      linarith
  · rw [hsl t (ht1.trans h1ρ), (hin t (ht1.trans h1ρ)).1]
    exact A.low t ht ht1
  · rcases le_total t (ρ ^ 2) with h | h
    · rw [hsl t h, (hin t h).1]; exact A.high t ht h
    · rw [(hout t h).1]; linarith [A.room]

end TruthMines.NeumannUniversal
