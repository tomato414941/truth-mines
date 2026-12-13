module

public import TruthMines.RegulatorFields.PrimeOrbit

/-!
# An equivariant product with prescribed exponents

Clear denominators at every conjugate of one input at once. The exponent
vector transforms by right translation. This gives invariance under the
stabilizer of the input before taking any logarithms.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.Envelope

open Core.NumberTheory.Arith NumberField IntermediateField
open scoped Classical nonZeroDivisors

private lemma multiples {ι : Type} [Finite ι] (f : ι → ℚ) :
    ∃ q : ℤ, q ≠ 0 ∧ ∃ n : ι → ℤ, ∀ i, (n i : ℚ) = q * f i := by
  obtain ⟨q,hq⟩ := IsLocalization.exist_integer_multiples_of_finite ℤ⁰ f
  have ht (i : ι) : ∃ a : ℤ, (a : ℚ) = (q.val : ℚ) * f i := by
    obtain ⟨a,ha⟩ := hq i
    exact ⟨a, by simpa [Algebra.smul_def] using ha⟩
  choose n hn using ht
  exact ⟨q.val, nonZeroDivisors.ne_zero q.property, n, hn⟩

variable {p : ℕ} [Fact p.Prime] {E : IntermediateField ℚ ℂ_[p]} [NumberField E]

/-- The selected common denominator and integer exponents. -/
structure Clearing (z : Eˣ) where
  q : ℤ
  ne : q ≠ 0
  n : (E ≃ₐ[ℚ] E) → ℤ
  spec : ∀ g, (n g : ℚ) = q * (weight ((act g z : E) : ℂ_[p]) / mass E)

lemma exists_clearing (z : Eˣ) : Nonempty (Clearing z) := by
  obtain ⟨q,hq,n,hn⟩ := multiples
    (fun g : E ≃ₐ[ℚ] E => weight ((act g z : E) : ℂ_[p]) / mass E)
  exact ⟨q,hq,n,hn⟩

namespace Clearing

variable {z : Eˣ} (c : Clearing z)

def correction : Eˣ :=
  z ^ c.q * ∏ g : E ≃ₐ[ℚ] E, (act g⁻¹ (seed E)) ^ (-c.n g)

lemma mem (hz : z ∈ PUnits E p) : c.correction ∈ PUnits E p :=
  (PUnits E p).mul_mem ((PUnits E p).zpow_mem hz _) ((PUnits E p).prod_mem
    fun _ _ => (PUnits E p).zpow_mem (act_mem _ (seed_mem E)) _)

lemma transform (h : E ≃ₐ[ℚ] E) :
    act h c.correction = (act h z) ^ c.q *
      ∏ g : E ≃ₐ[ℚ] E, (act g⁻¹ (seed E)) ^ (-c.n (g*h)) := by
  rw [correction, map_mul, map_zpow, map_prod]
  congr 1
  rw [← Equiv.prod_comp (Equiv.mulRight h)]
  refine Finset.prod_congr rfl fun g _ => ?_
  change act h ((act (g*h)⁻¹ (seed E)) ^ (-c.n (g*h))) = _
  rw [map_zpow, ← act_mul, mul_inv_rev, mul_inv_cancel_left]

lemma fixed (h : E ≃ₐ[ℚ] E) (hh : act h z = z) : act h c.correction = c.correction := by
  have he (g : E ≃ₐ[ℚ] E) : c.n (g*h) = c.n g := by
    apply Int.cast_injective (α := ℚ)
    rw [c.spec, c.spec, act_mul, hh]
  rw [c.transform, hh]
  simp_rw [he]
  rfl

lemma evaluate {K : Type*} [Field K] (f : Eˣ → K)
    (hf : ∀ x y, f (x*y) = f x + f y) (h : E ≃ₐ[ℚ] E) :
    f (act h c.correction) = c.q * f (act h z) -
      ∑ g : E ≃ₐ[ℚ] E, c.n (g*h) * f (act g⁻¹ (seed E)) := by
  let l : Additive Eˣ →+ K := AddMonoidHom.mk' (fun x => f x.toMul)
    (fun x y => hf x.toMul y.toMul)
  change l (Additive.ofMul (act h c.correction)) = _
  rw [c.transform, ofMul_mul, ofMul_zpow, ofMul_prod, map_add, map_zsmul, map_sum]
  simp only [ofMul_zpow, map_zsmul, neg_smul, map_neg, Finset.sum_neg_distrib, zsmul_eq_mul, sub_eq_add_neg]
  rfl

end Clearing
end TruthMines.RegulatorFields.Envelope
