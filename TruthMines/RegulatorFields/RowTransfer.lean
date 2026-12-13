module

public import TruthMines.RegulatorFields.TraceAction
public import TruthMines.RegulatorFields.Regulator
public import TruthMines.RegulatorFields.ScalarAction

/-!
# Compressing permutations of embeddings to the retained rows

A vector of local sums with total zero can be extended to all places.
Replace each local sum by its average over its fiber, permute the
embeddings, and take local sums again. This defines a rational row
matrix. On the unit columns it acts by the averaged scalar map.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open Core.NumberTheory.Arith Core.NumberTheory.Transcendence.PadicLogarithms
open NumberField IntermediateField Matrix Envelope
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I] {E : IntermediateField ℚ ℂ_[p]}

lemma sum_entry {x : Fˣ} (hx : x ∈ PUnits F p) :
    ∑ v : PPlace F p, entry (x : F) v = 0 := by
  unfold entry
  rw [← map_sum, NormLog.sum_eq_zero hx, map_zero]

lemma sum_units (u : (𝓞 F)ˣ) (p : ℕ) [Fact p.Prime] :
    ∑ v : PPlace F p, entry (unitVal u) v = 0 :=
  sum_entry (x := Units.mk0 _ (unitVal_ne u)) (mem_PUnits.mpr fun w _ => abv_unit u w)

namespace Data

variable (D : Data F p I)

def extendRow (v : PPlace F p) (j : I) : ℚ :=
  if h : v ≠ D.omitRow then if j = D.row.symm ⟨v,h⟩ then 1 else 0 else -1

omit [DecidableEq I] in
lemma sum_retained {K : Type*} [AddCommGroup K] (x : PPlace F p → K)
    (hx : ∑ v, x v = 0) : ∑ i, x (D.row i).val = -x D.omitRow := by
  have he := Fintype.sum_subtype_add_sum_subtype (· = D.omitRow) x
  let : Fintype {v // v = D.omitRow} := Subtype.fintype (fun v => v = D.omitRow)
  have hs : ∑ v : {v // v = D.omitRow}, x v.val = x D.omitRow := by
    rw [Fintype.sum_eq_single (⟨D.omitRow, rfl⟩ : {v // v = D.omitRow})]
    · exact fun v h => (h (Subtype.ext v.property)).elim
  rw [Equiv.sum_comp D.row (fun v => x v.val)]
  apply eq_neg_of_add_eq_zero_right
  rw [← hs]
  exact he.trans hx

private lemma extendRow_apply {K : Type*} [Field K] [CharZero K]
    (x : PPlace F p → K) (hx : ∑ v, x v = 0) (v : PPlace F p) :
    ∑ j, D.extendRow v j • x (D.row j).val = x v := by
  by_cases hv : v ≠ D.omitRow
  · simp [extendRow, hv, ite_smul]
  · have he := not_ne_iff.mp hv
    subst v
    simp [extendRow, D.sum_retained x hx]

variable (hE : normalClosure ℚ F ℂ_[p] ≤ E)

/-- Compress the action of g on embeddings. The omitted row is
reconstructed by the zero-sum relation. -/
def transfer (g : E ≃ₐ[ℚ] E) : Matrix I I ℚ :=
  Matrix.of fun i j => ∑ σ : NormLog.Fiber (D.row i).val,
    let w := PPlace.ofHom p (move hE g σ.val)
    (w.val.deg : ℚ)⁻¹ * D.extendRow w j

lemma transfer_sum {K : Type*} [Field K] [CharZero K]
    (g : E ≃ₐ[ℚ] E) (x : PPlace F p → K) (hx : ∑ v, x v = 0) (i : I) :
    ∑ j, D.transfer hE g i j • x (D.row j).val =
        ∑ σ : NormLog.Fiber (D.row i).val,
          let w := PPlace.ofHom p (move hE g σ.val)
          x w / (w.val.deg : K) := by
  simp only [transfer, of_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [mul_smul, ← Finset.smul_sum, D.extendRow_apply x hx]
  simp only [Rat.smul_def,
    Rat.cast_inv, Rat.cast_natCast, div_eq_inv_mul]

variable [NumberField E] [Normal ℚ E]

lemma transfer_units (g : E ≃ₐ[ℚ] E) :
    (algebraMap ℚ ℂ_[p]).mapMatrix (D.transfer hE g) ∈ scalarActions D.units := by
  obtain ⟨f,hf⟩ := averaged hE g
  refine ⟨f, fun u i => ?_⟩
  rw [rational_mulVec]
  unfold units
  rw [D.transfer_sum hE g (entry (unitVal u)) (sum_units u p), entry_fiber, map_sum]
  exact Finset.sum_congr rfl fun σ _ => (hf _ (unitVal_ne u) σ.val).symm

end Data
end TruthMines.RegulatorFields
