module

public import TruthMines.RegulatorFields.Correction
import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Log.Basic

/-!
# Splitting the prime contribution from the ordinary units

Evaluate the same finite product first by its rational weight, then by
its p-adic logarithm. The indicator formula for the seed makes every
conjugate have weight zero. This supplies one ordinary unit of F which
accounts for the error at *all* embeddings of F.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.Envelope

open Core.NumberTheory.Arith NumberField IntermediateField PadicComplex
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {E : IntermediateField ℚ ℂ_[p]} [NumberField E] {z : Eˣ}

omit [NumberField E] in
private lemma nz (x : Eˣ) : E.val (x : E) ≠ 0 := (map_ne_zero E.val).mpr x.ne_zero

namespace Clearing

variable (c : Clearing z)

lemma weight_zero (h : E ≃ₐ[ℚ] E) : weight ((act h c.correction : E) : ℂ_[p]) = 0 := by
  let v (x : Eˣ) := weight ((x : E) : ℂ_[p])
  have hv (x y : Eˣ) : v (x*y) = v x + v y := by
    change readVal p (Real.log ‖E.val ((x : E) * y)‖) = _
    rw [map_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (nz x))
      (norm_ne_zero_iff.mpr (nz y)), map_add]
    rfl
  change v _ = 0
  rw [c.evaluate v hv, sub_eq_zero]
  let a := (c.q : ℚ) * (v (act h z) / mass E) * v (seed E)
  have he (g : E ≃ₐ[ℚ] E) :
      c.n (g*h) * v (act g⁻¹ (seed E)) = if g ∈ decomp E then a else 0 := by
    dsimp only [v]
    rw [c.spec, weight_seed, act_mul]
    split
    · rw [weight_act g ‹_›]
    · rw [mul_zero]
  simp_rw [he]
  rw [← Finset.sum_filter, Finset.sum_subtype _ (show ∀ g, g ∈ Finset.univ.filter (· ∈ decomp E) ↔ g ∈ decomp E from fun g => by
    simp),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change _ = (Fintype.card (decomp E) : ℚ) * a
  have hn := mass_ne E
  unfold a
  field_simp
  unfold mass
  ring

lemma log_eq (h : E ≃ₐ[ℚ] E) :
    log ((act h c.correction : E) : ℂ_[p]) = c.q * (log ((act h z : E) : ℂ_[p]) -
      ∑ g : E ≃ₐ[ℚ] E, coefficient g * (weight ((act g (act h z) : E) : ℂ_[p]) : ℂ_[p])) := by
  let l (x : Eˣ) := log ((x : E) : ℂ_[p])
  have hl (x y : Eˣ) : l (x*y) = l x + l y := by
    change log (E.val ((x : E) * y)) = _
    rw [map_mul, log_mul (nz x) (nz y)]
    rfl
  change l _ = _
  rw [c.evaluate l hl, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  have he := congrArg (fun r : ℚ => (r : ℂ_[p])) (c.spec (g*h))
  simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_div, act_mul] at he
  rw [he, coefficient]
  unfold l
  ring

end Clearing

/-- A rational multiple of one ordinary unit column accounts for the
difference between an arbitrary p-unit and the common splitting. -/
theorem split_unit [Normal ℚ E] (hE : normalClosure ℚ F ℂ_[p] ≤ E)
    {x : Fˣ} (hx : x ∈ PUnits F p) :
    ∃ (t : ℚ) (u : (𝓞 F)ˣ), ∀ σ : F →+* ℂ_[p],
      log (σ x) - ∑ g : E ≃ₐ[ℚ] E, coefficient g * (weight (move hE g σ x) : ℂ_[p]) =
        (t : ℂ_[p]) * log (σ (unitVal u)) := by
  let σ₀ := (IsAlgClosed.lift : F →ₐ[ℚ] ℂ_[p]).toRingHom
  let z := Units.map (up hE σ₀).toMonoidHom x
  have hz : z ∈ PUnits E p := (map_mem_SUnits (up hE σ₀) x).mpr hx
  obtain ⟨c⟩ := exists_clearing z
  have hf (g : E ≃ₐ[ℚ] E) (hg : ∀ a : F, g (up hE σ₀ a) = up hE σ₀ a) :
      g c.correction = c.correction :=
    congrArg Units.val (c.fixed g (Units.ext (hg x)))
  obtain ⟨u,hu⟩ := descend hE σ₀ _ (c.mem hz) hf c.weight_zero
  refine ⟨(c.q : ℚ)⁻¹, u, fun σ => ?_⟩
  obtain ⟨h,hh⟩ := conjugate hE σ₀ σ
  have he := c.log_eq h
  simp only [act_val, ← hu, hh, up_apply] at he
  change log (σ (unitVal u)) = c.q * (log (h (up hE σ₀ x) : ℂ_[p]) -
    ∑ g : E ≃ₐ[ℚ] E, coefficient g * (weight (g (h (up hE σ₀ x)) : ℂ_[p]) : ℂ_[p])) at he
  simp_rw [hh, up_apply, ← move_apply hE] at he
  rw [Rat.cast_inv, Rat.cast_intCast, he, inv_mul_cancel_left₀
    (show (c.q : ℂ_[p]) ≠ 0 from Int.cast_ne_zero.mpr c.ne)]

end TruthMines.RegulatorFields.Envelope
