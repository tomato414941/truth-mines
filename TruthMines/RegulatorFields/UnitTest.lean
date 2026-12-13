module

public import TruthMines.RegulatorFields.TransportUnit
public import TruthMines.RegulatorFields.PrimeCofactors

/-!
# Testing scalar unit logs against the prime trace

Embed a unit in the common normal field. Grouping its conjugates at
the original field repeats each embedding by the order of its stabilizer.
Grouping them at any other field produces a logarithm of a unit there.
A rational functional on logs therefore yields a linear test on trace
vectors, with no choice of a system of fundamental units.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.Envelope

open Core.NumberTheory.Arith Core.NumberTheory.Transcendence.PadicLogarithms
open NumberField IntermediateField PadicComplex
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {E : IntermediateField ℚ ℂ_[p]} [NumberField E] [Normal ℚ E]
  (hE : normalClosure ℚ F ℂ_[p] ≤ E)
  (σ : F →+* ℂ_[p]) (u : (𝓞 F)ˣ)

def liftUnit : Eˣ := Units.map (up hE σ).toMonoidHom (Units.mk0 _ (unitVal_ne u))

omit [Normal ℚ E] in
lemma liftUnit_mem : liftUnit hE σ u ∈ PUnits E p :=
  (map_mem_SUnits (up hE σ) _).mpr (mem_PUnits.mpr fun v _ => abv_unit u v)

omit [Normal ℚ E] [NumberField E] in
lemma norm_liftUnit (g : E ≃ₐ[ℚ] E) : ‖(g (liftUnit hE σ u) : ℂ_[p])‖ = 1 := by
  let τ := move hE g σ
  have he := abv_unit u (PPlace.ofHom p τ).val
  rw [PPlace.abv_ofHom] at he
  exact he

lemma fiber_liftUnit (v : PPlace F p) :
    fiberSum hE (orbitLog (liftUnit hE σ u)) σ v =
      (transporters hE σ σ).card • entry (unitVal u) v := by
  rw [sum_transporters, entry_fiber, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  calc
    _ = ∑ _g ∈ transporters hE σ τ.val, log (τ.val (unitVal u)) := by
      refine Finset.sum_congr rfl fun g hg => ?_
      change log (move hE g σ (unitVal u)) = _
      rw [(transporter_iff _ _ _ _).mp hg]
    _ = _ := by rw [Finset.sum_const, card_transporters]

variable (f : ℂ_[p] →ₗ[ℚ] ℚ)

omit [Normal ℚ E] in
lemma fiber_linear (t : (E ≃ₐ[ℚ] E) → ℂ_[p]) (v : PPlace F p) :
    fiberSum hE (f ∘ t) σ v = f (fiberSum hE t σ v) := by
  unfold fiberSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [apply_ite f, map_zero]
  rfl

theorem vanishes {x : Eˣ} (hx : x ∈ PUnits E p)
    (hu : ∀ g : E ≃ₐ[ℚ] E, ‖(g x : ℂ_[p])‖ = 1) (hf : unitLogs F p ≤ LinearMap.ker f) :
    energy (f ∘ orbitLog x) (primeTrace hE) = 0 := by
  have ht : ∑ g, (f ∘ orbitLog x) g = 0 := by
    simp only [Function.comp_apply, ← map_sum, orbitLog_sum x hx, map_zero]
  refine (trace_energy hE ht).mpr fun τ v => ?_
  obtain ⟨b,hb⟩ := transfer_log hE τ x hx hu
  rw [fiber_linear, hb]
  exact hf (Submodule.subset_span ⟨(b,primeAboveEquiv F p v),primeLog_eq _ _⟩)

theorem detects (he : energy (f ∘ orbitLog (liftUnit hE σ u)) (primeTrace hE) = 0)
    (v : PPlace F p) : f (entry (unitVal u) v) = 0 := by
  have ht : ∑ g, (f ∘ orbitLog (liftUnit hE σ u)) g = 0 := by
    simp only [Function.comp_apply, ← map_sum, orbitLog_sum _ (liftUnit_mem hE σ u), map_zero]
  have hv := (trace_energy hE ht).mp he σ v
  rw [fiber_linear, fiber_liftUnit, map_nsmul, nsmul_eq_mul] at hv
  exact (mul_eq_zero.mp hv).resolve_left (Nat.cast_ne_zero.mpr (transporter_pos hE σ).ne')

end TruthMines.RegulatorFields.Envelope
