module

public import TruthMines.RegulatorFields.Transport
public import TruthMines.RegulatorFields.PrimeOrbit
import TruthMines.RegulatorFields.UnitDescent
import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Log.Basic

/-!
# Norms of units along the embedding fibers

The product of conjugates over the stabilizer of an embedding is
an ordinary unit of the smaller field. Its other conjugates are the
corresponding products over translated stabilizers. This realizes
the sums in the Gram test as actual local norm logarithms.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.Envelope

open Core.NumberTheory.Arith Core.NumberTheory.Transcendence.PadicLogarithms
open NumberField IntermediateField PadicComplex
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {E : IntermediateField ℚ ℂ_[p]} [NumberField E] (hE : normalClosure ℚ F ℂ_[p] ≤ E)
  (σ τ : F →+* ℂ_[p]) (x : Eˣ)

def orbitLog (g : E ≃ₐ[ℚ] E) : ℂ_[p] := log ((act g x : E) : ℂ_[p])

private def orbitProd : Eˣ := ∏ g ∈ transporters hE σ τ, act g x

private lemma translate_prod (h : E ≃ₐ[ℚ] E) :
    act h (orbitProd hE σ τ x) = orbitProd hE σ (move hE h τ) x := by
  unfold orbitProd
  rw [map_prod]
  exact Finset.prod_equiv (Equiv.mulLeft h) (translate_transporters hE σ τ h) fun _ _ => rfl

variable [Normal ℚ E]

lemma orbitLog_sum (hx : x ∈ PUnits E p) : ∑ g, orbitLog x g = 0 := by
  have h := sum_entry hx
  simp_rw [entry_fiber] at h
  rw [Fintype.sum_fiberwise (PPlace.ofHom p) (fun σ : E →+* ℂ_[p] => log (σ x)),
    ← Equiv.sum_comp (embeddings E)] at h
  exact h

private lemma transfer_unit (hx : x ∈ PUnits E p) (hu : ∀ g : E ≃ₐ[ℚ] E, ‖(g x : ℂ_[p])‖ = 1) :
    ∃ b : (𝓞 F)ˣ, ∀ τ, up hE τ (unitVal b) = (orbitProd hE σ τ x : E) := by
  let y := orbitProd hE σ σ x
  have hy : y ∈ PUnits E p := (PUnits E p).prod_mem fun g _ => act_mem g hx
  have hf (h : E ≃ₐ[ℚ] E) (hh : ∀ a : F, h (up hE σ a) = up hE σ a) : h y = y := by
    have hm : move hE h σ = σ := RingHom.ext fun a => congrArg Subtype.val (hh a)
    have he := translate_prod hE σ σ x h
    rw [hm] at he
    exact congrArg Units.val he
  have hz (h : E ≃ₐ[ℚ] E) : weight (h y : ℂ_[p]) = 0 := by
    change weight (E.val (act h y : E)) = 0
    rw [weight, show act h y = _ from translate_prod hE σ σ x h,
      orbitProd, Units.coe_prod, map_prod, norm_prod]
    have hn (g : E ≃ₐ[ℚ] E) : ‖E.val (act g x : E)‖ = 1 := hu g
    simp only [hn, Finset.prod_const_one, Real.log_one, map_zero]
  obtain ⟨b,hb⟩ := descend hE σ y hy hf hz
  refine ⟨b, fun τ => ?_⟩
  obtain ⟨g,rfl⟩ := move_onto hE σ τ
  rw [← translate_prod, act_val, ← show up hE σ (unitVal b) = (orbitProd hE σ σ x : E) from hb]
  exact Subtype.ext (move_apply hE g σ (unitVal b))

lemma transfer_log (hx : x ∈ PUnits E p) (hu : ∀ g : E ≃ₐ[ℚ] E, ‖(g x : ℂ_[p])‖ = 1) :
    ∃ b : (𝓞 F)ˣ, ∀ v, fiberSum hE (orbitLog x) σ v = entry (unitVal b) v := by
  obtain ⟨b,hb⟩ := transfer_unit hE σ x hx hu
  refine ⟨b, fun v => ?_⟩
  rw [sum_transporters, entry_fiber]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have he : τ.val (unitVal b) = E.val (orbitProd hE σ τ.val x : E) := congrArg Subtype.val (hb _)
  rw [he, orbitProd, Units.coe_prod, map_prod, log_prod (fun g _ =>
    (map_ne_zero E.val).mpr (act g x).ne_zero)]
  rfl

end TruthMines.RegulatorFields.Envelope
