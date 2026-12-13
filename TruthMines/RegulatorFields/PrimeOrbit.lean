module

public import TruthMines.RegulatorFields.UnitDescent
import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Log.Basic

/-!
# The orbit of one principalized prime in a normal field

Its weight function is a multiple of the indicator of the decomposition
group. The p-adic logarithms of its conjugates have sum zero. Dividing by
the total weight gives coefficients for a common equivariant splitting.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.Envelope

open Core.NumberTheory.Arith Core.NumberTheory.Transcendence.PadicLogarithms
open NumberField IntermediateField PadicComplex
open scoped Classical

variable {p : ℕ} [Fact p.Prime] (E : IntermediateField ℚ ℂ_[p]) [NumberField E]

def seed : Eˣ :=
  let h := NormLog.exists_principal (PPlace.ofHom p E.val.toRingHom)
  Units.mk0 h.choose h.choose_spec.ne_zero

lemma principal_seed : NormLog.Principal (seed E : E) (PPlace.ofHom p E.val.toRingHom) :=
  (NormLog.exists_principal (PPlace.ofHom p E.val.toRingHom)).choose_spec

lemma seed_mem : seed E ∈ PUnits E p := (principal_seed E).unit

def mass : ℚ := weight ((seed E : E) : ℂ_[p]) * Fintype.card (decomp E)

lemma mass_ne : mass E ≠ 0 :=
  mul_ne_zero (weight_ne E.val.toRingHom (principal_seed E))
    (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

variable {E}

def act (g : E ≃ₐ[ℚ] E) : Eˣ →* Eˣ := Units.map g.toRingEquiv.toRingHom.toMonoidHom

omit [NumberField E] in
@[simp] lemma act_val (g : E ≃ₐ[ℚ] E) (x : Eˣ) : (act g x : E) = g (x : E) := rfl

omit [NumberField E] in
lemma act_mul (g h : E ≃ₐ[ℚ] E) (x : Eˣ) : act (g*h) x = act g (act h x) := rfl

lemma act_mem (g : E ≃ₐ[ℚ] E) {x : Eˣ} (hx : x ∈ PUnits E p) :
    act g x ∈ PUnits E p :=
  (map_mem_SUnits g.toRingEquiv.toRingHom x).mpr hx

omit [NumberField E] in
lemma weight_act (δ : E ≃ₐ[ℚ] E) (hd : δ ∈ decomp E) (x : Eˣ) :
    weight ((act δ x : E) : ℂ_[p]) = weight ((x : E) : ℂ_[p]) := by
  unfold weight
  rw [act_val, hd (x : E)]

lemma weight_seed (g : E ≃ₐ[ℚ] E) :
    weight ((act g⁻¹ (seed E) : E) : ℂ_[p]) =
      if g ∈ decomp E then weight ((seed E : E) : ℂ_[p]) else 0 := by
  split
  · exact weight_act _ ((decomp E).inv_mem ‹_›) _
  next hg =>
    let σ := E.val.toRingHom.comp (g⁻¹).toRingEquiv.toRingHom
    have hw : PPlace.ofHom p σ ≠ PPlace.ofHom p E.val.toRingHom := by
      intro he
      apply hg
      apply (decomp E).inv_mem_iff.mp
      intro x
      have hh := (PPlace.ofHom_eq_iff _ _).mp he x
      rw [PPlace.abv_ofHom] at hh
      exact hh
    have hh := (principal_seed E).abv_ne _ hw
    rw [PPlace.abv_ofHom] at hh
    exact (congrArg (readVal p) hh).trans (map_zero (readVal p))

/-- The coefficient of the induced row operator for g. -/
def coefficient (g : E ≃ₐ[ℚ] E) : ℂ_[p] :=
  log ((act g⁻¹ (seed E) : E) : ℂ_[p]) / (mass E : ℂ_[p])

lemma sum_coefficients (E : IntermediateField ℚ ℂ_[p]) [NumberField E] [Normal ℚ E] :
    ∑ g : E ≃ₐ[ℚ] E, coefficient g = 0 := by
  have h := sum_entry (seed_mem E)
  simp_rw [entry_fiber] at h
  rw [Fintype.sum_fiberwise (PPlace.ofHom p)
    (fun σ : E →+* ℂ_[p] => log (σ (seed E)))] at h
  rw [← Equiv.sum_comp (embeddings E), ← Equiv.sum_comp (Equiv.inv (E ≃ₐ[ℚ] E))] at h
  unfold coefficient
  rw [← Finset.sum_div]
  exact (congrArg (· / (mass E : ℂ_[p])) h).trans (zero_div _)

end TruthMines.RegulatorFields.Envelope
