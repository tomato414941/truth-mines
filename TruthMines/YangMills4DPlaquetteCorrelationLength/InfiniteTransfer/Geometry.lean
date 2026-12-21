module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.PeriodicInfiniteVolumeLimit

/-!
# Geometric time reflection and translations on the actual infinite Wilson lattice

The old finite-periodic symmetries commute exactly with periodic lifting. Temporal
links are based one unit earlier after site reflection and are inverted.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open MeasureTheory

variable {N : ℕ}

def timeSite (j : ℤ) (x : SiteZ4) : SiteZ4 := Function.update x 0 (x 0+j)

def reflectSite (x : SiteZ4) : SiteZ4 := Function.update x 0 (-(x 0))

theorem timeSite_zero (x : SiteZ4) : timeSite 0 x = x := by simp [timeSite]

theorem timeSite_add (j k : ℤ) (x : SiteZ4) : timeSite j (timeSite k x) = timeSite (j+k) x := by
  ext i
  by_cases h : i = 0
  · subst h; simp [timeSite, add_assoc, add_comm]
  · simp [timeSite, Function.update_of_ne h]

theorem reflectSite_reflectSite (x : SiteZ4) : reflectSite (reflectSite x) = x := by
  ext i
  by_cases h : i = 0
  · subst h; simp [reflectSite]
  · simp [reflectSite, Function.update_of_ne h]

theorem reflectSite_timeSite (j : ℤ) (x : SiteZ4) :
    reflectSite (timeSite j x) = timeSite (-j) (reflectSite x) := by
  ext i
  by_cases h : i = 0
  · subst h; simp [reflectSite, timeSite]; ring
  · simp [reflectSite, timeSite, Function.update_of_ne h]

theorem lift_timeSite (L : Fin 4 → ℕ) (j : ℤ) (x : SiteZ4) :
    periodicLiftSite L (timeSite j x) = timeShiftSite (j : ZMod (L 0)) (periodicLiftSite L x) := by
  ext i
  by_cases h : i = 0
  · subst h; simp [timeSite, periodicLiftSite, timeShiftSite]
  · simp [timeSite, periodicLiftSite, timeShiftSite, Function.update_of_ne h]

theorem lift_reflectSite (L : Fin 4 → ℕ) (x : SiteZ4) :
    periodicLiftSite L (reflectSite x) = siteReflect (periodicLiftSite L x) := by
  ext i
  by_cases h : i = 0
  · subst h; simp [reflectSite, periodicLiftSite, siteReflect]
  · simp [reflectSite, periodicLiftSite, siteReflect, Function.update_of_ne h]

/-- Actual translation of configurations; positive observation times move further forward. -/
def translate (j : ℤ) (ω : InfiniteGaugeConfig N) : InfiniteGaugeConfig N :=
  fun e => ω (timeSite j e.1, e.2)

theorem continuous_translate (j : ℤ) : Continuous (translate (N := N) j) :=
  continuous_pi fun e => continuous_apply (timeSite j e.1, e.2)

@[simp] theorem translate_zero (ω : InfiniteGaugeConfig N) : translate 0 ω = ω := by
  funext e; rcases e with ⟨x,i⟩; simp [translate, timeSite_zero]

theorem translate_add (j k : ℤ) (ω : InfiniteGaugeConfig N) :
    translate j (translate k ω) = translate (j+k) ω := by
  funext e; simp [translate, timeSite_add, add_comm]

def translation (j : ℤ) : InfiniteGaugeConfig N ≃ᵐ InfiniteGaugeConfig N where
  toFun := translate j
  invFun := translate (-j)
  left_inv ω := by rw [translate_add, neg_add_cancel, translate_zero]
  right_inv ω := by rw [translate_add, add_neg_cancel, translate_zero]
  measurable_toFun := (continuous_translate j).measurable
  measurable_invFun := (continuous_translate (-j)).measurable

/-- Site reflection, including orientation change and inversion of each temporal link. -/
def reflection (ω : InfiniteGaugeConfig N) : InfiniteGaugeConfig N := fun e =>
  if e.2 = 0 then (ω (timeSite (-1) (reflectSite e.1), e.2))⁻¹ else ω (reflectSite e.1, e.2)

theorem continuous_reflection : Continuous (reflection (N := N)) := by
  refine continuous_pi fun e => ?_
  by_cases h : e.2 = 0
  · simp only [reflection, h, ite_true]
    exact (continuous_apply (timeSite (-1) (reflectSite e.1), (0 : Fin 4)) :
      Continuous (fun ω : InfiniteGaugeConfig N =>
        ω (timeSite (-1) (reflectSite e.1), 0))).inv
  · simp only [reflection, h, ite_false]
    exact continuous_apply (reflectSite e.1, e.2)

theorem reflection_involutive : Function.Involutive (reflection (N := N)) := by
  intro ω; funext e; rcases e with ⟨x,i⟩
  by_cases h : i = 0
  · subst i; simp [reflection, reflectSite_timeSite, reflectSite_reflectSite, timeSite_add,
      timeSite_zero]
  · simp [reflection, h, reflectSite_reflectSite]

def reflectedEquiv : InfiniteGaugeConfig N ≃ᵐ InfiniteGaugeConfig N where
  toFun := reflection
  invFun := reflection
  left_inv := reflection_involutive
  right_inv := reflection_involutive
  measurable_toFun := continuous_reflection.measurable
  measurable_invFun := continuous_reflection.measurable

theorem translate_reflection (j : ℤ) (ω : InfiniteGaugeConfig N) :
    translate j (reflection ω) = reflection (translate (-j) ω) := by
  funext e
  by_cases h : e.2 = 0
  · simp [translate, reflection, h, reflectSite_timeSite, timeSite_add, add_comm]
  · simp [translate, reflection, h, reflectSite_timeSite]

theorem translate_lift {L : Fin 4 → ℕ} (j : ℤ) (U : GaugeConfig N L) :
    translate j (periodicLiftConfig U) = periodicLiftConfig (timeShiftConfig (j : ZMod (L 0)) U) := by
  funext e
  change U (periodicLiftSite L (timeSite j e.1),e.2) =
    timeShiftConfig (j : ZMod (L 0)) U (periodicLiftSite L e.1,e.2)
  rw [timeShiftConfig_apply, lift_timeSite]

theorem reflection_lift {L : Fin 4 → ℕ} (U : GaugeConfig N L) :
    reflection (periodicLiftConfig U) = periodicLiftConfig (siteReflectConfig U) := by
  funext e
  by_cases h : e.2 = 0
  · have hsite : periodicLiftSite L (timeSite (-1) (reflectSite e.1)) =
        siteReflectShift (periodicLiftSite L e.1) := by
      rw [lift_timeSite, lift_reflectSite]
      ext i
      by_cases hi : i = 0
      · subst hi; simp [timeShiftSite, siteReflect, siteReflectShift, sub_eq_add_neg]
      · simp [timeShiftSite, siteReflect, siteReflectShift, Function.update_of_ne hi]
    simp [reflection, periodicLiftConfig, siteReflectConfig, reflectPartnerLink, h, hsite]
  · simp [reflection, periodicLiftConfig, siteReflectConfig, reflectPartnerLink, h, lift_reflectSite]

/-- The infinite-lattice gauge operation restricted to periodic configurations is exactly the
existing finite-lattice Wilson gauge operation. -/
def gauge (g : SiteZ4 → SUN N) (ω : InfiniteGaugeConfig N) : InfiniteGaugeConfig N :=
  fun e => g e.1 * ω e * (g (shiftSiteZ4 e.1 e.2))⁻¹

theorem gauge_lift {L : Fin 4 → ℕ} (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    gauge (g ∘ periodicLiftSite L) (periodicLiftConfig U) = periodicLiftConfig (gaugeTransform g U) := by
  funext e
  simp [gauge, periodicLiftConfig, gaugeTransform, periodicLiftSite_shiftSiteZ4]

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
