import TruthMines.FiveBody.BinaryVolume
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Prod

/-!
# Discarding the bounded center-of-mass factor

The constant from changing coordinates depends only on the chosen
linear equivalence. In particular it is independent of every scale
and every phase test.
-/

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange

set_option synthInstance.maxSize 512

scoped instance productHaar {X Y : Type*} [AddGroup X] [AddGroup Y]
    [TopologicalSpace X] [TopologicalSpace Y] [MeasureSpace X] [MeasureSpace Y]
    [MeasurableAdd₂ X] [MeasurableAdd₂ Y] [SFinite (volume : Measure Y)]
    [Measure.IsAddHaarMeasure (volume : Measure X)] [Measure.IsAddHaarMeasure (volume : Measure Y)] :
    Measure.IsAddHaarMeasure (volume : Measure (X × Y)) := by
  rw [Measure.volume_eq_prod]
  infer_instance

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [MeasureSpace A] [BorelSpace A]
    [FiniteDimensional ℝ A] [Measure.IsAddHaarMeasure (volume : Measure A)]

def liftTest (e : E ≃ₗ[ℝ] PairPhase × A) (Z : Set PairPhase) (G : A → ENNReal) (x : E) :=
  Z.indicator (fun _ => G (e x).2) (e x).1

omit [Measure.IsAddHaarMeasure (volume : Measure E)] [Measure.IsAddHaarMeasure (volume : Measure A)] in
lemma measurable_lift (e : E ≃ₗ[ℝ] PairPhase × A) {Z : Set PairPhase} {G : A → ENNReal}
    (hZ : MeasurableSet Z) (hG : Measurable G) : Measurable (liftTest e Z G) := by
  have he : Measurable e := e.toContinuousLinearEquiv.continuous.measurable
  have h : liftTest e Z G = (e ⁻¹' (Prod.fst ⁻¹' Z)).indicator (fun x => G (e x).2) := by
    funext x
    by_cases hx : (e x).1 ∈ Z <;> simp [liftTest,hx]
  rw [h]
  exact (hG.comp he.snd).indicator ((hZ.preimage measurable_fst).preimage he)

def jacobian (e : E ≃ₗ[ℝ] PairPhase × A) : ENNReal :=
  (Measure.addHaarScalarFactor (volume.map e) volume : NNReal)

lemma jacobian_finite (e : E ≃ₗ[ℝ] PairPhase × A) : jacobian e ≠ ⊤ :=
  ENNReal.coe_ne_top

lemma lift_integral (e : E ≃ₗ[ℝ] PairPhase × A) {Z : Set PairPhase} {G : A → ENNReal}
    (hZ : MeasurableSet Z) (hG : Measurable G) :
    (∫⁻ x, liftTest e Z G x) = jacobian e * volume Z * ∫⁻ a, G a := by
  let f : PairPhase × A → ENNReal := (Prod.fst ⁻¹' Z).indicator (fun z => G z.2)
  have hf : Measurable f := (hG.comp measurable_snd).indicator (hZ.preimage measurable_fst)
  have he : Measurable e := e.toContinuousLinearEquiv.continuous.measurable
  have hl : liftTest e Z G = fun x => f (e x) := by
    funext x
    by_cases hx : (e x).1 ∈ Z <;> simp [liftTest,f,hx]
  have hp : (∫⁻ z, f z) = volume Z * ∫⁻ a, G a := by
    rw [Measure.volume_eq_prod,lintegral_prod _ hf.aemeasurable]
    have h : (fun x => ∫⁻ y, f (x,y)) = Z.indicator (fun _ => ∫⁻ a, G a) := by
      funext x
      by_cases hx : x ∈ Z <;> simp [f,hx]
    rw [h,lintegral_indicator hZ,setLIntegral_const,mul_comm]
  rw [hl,← lintegral_map hf he,Measure.isAddLeftInvariant_eq_smul (volume.map e) volume,
    lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,hp,← mul_assoc]
  rfl

end PhaseChange
end TruthMines.FiveBody
