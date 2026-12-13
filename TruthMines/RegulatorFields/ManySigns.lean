module

public import TruthMines.RegulatorFields.RootSign
import Mathlib.NumberTheory.PrimesCongruentOne

/-!
# Arbitrarily many local signs in one normal envelope

Start with any number field. Enlarge its normal closure by adjoining
square roots of a finite list of distinct primes congruent to 1 modulo
4p and taking the normal closure. The resulting sign count has no
upper bound, even for one fixed p.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.Envelope

open IntermediateField NumberField
open scoped Classical

variable (F : Type) [Field F] [NumberField F] (p : ℕ) [hp : Fact p.Prime]

private lemma normal_envelope {K : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K] :
    Normal ℚ (normalClosure ℚ K ℂ_[p]) := by
  have hc : IsNormalClosure ℚ K (normalClosure ℚ K ℂ_[p]) :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun x => IsAlgClosed.splits _)
  exact hc.normal

private lemma extend_roots {m : ℕ} (q : Fin m → ℕ) :
    ∃ E : IntermediateField ℚ ℂ_[p], NumberField E ∧ Normal ℚ E ∧
      normalClosure ℚ F ℂ_[p] ≤ E ∧ ∃ x : Fin m → E, ∀ i, x i ^ 2 = q i := by
  choose x hx using fun i => IsAlgClosed.exists_pow_nat_eq (q i : ℂ_[p]) (show 0 < 2 by decide)
  let K := adjoin ℚ (Set.range x)
  have : FiniteDimensional ℚ K := by
    refine finiteDimensional_adjoin ?_
    rintro _ ⟨i,rfl⟩
    exact IsIntegral.of_pow (n := 2) (by decide) (by rw [hx];exact isIntegral_natCast _)
  let E := normalClosure ℚ F ℂ_[p] ⊔ normalClosure ℚ K ℂ_[p]
  have hN := normal_envelope (K := F) p
  have hM := normal_envelope (K := K) p
  have hL : K ≤ E := (le_normalClosure K).trans le_sup_right
  let y (i) : E := ⟨x i, hL (subset_adjoin ℚ _ (Set.mem_range_self i))⟩
  refine ⟨E,NumberField.of_module_finite ℚ _,inferInstance,le_sup_left,y,fun i => ?_⟩
  apply E.val.injective
  rw [map_pow,map_natCast]
  exact hx i

theorem many (m : ℕ) :
    ∃ E : IntermediateField ℚ ℂ_[p], NumberField E ∧ Normal ℚ E ∧
      normalClosure ℚ F ℂ_[p] ≤ E ∧ m < Nat.card (signs (decomp E)) := by
  let b := Set.Infinite.natEmbedding _ (Nat.infinite_setOfPred_prime_modEq_one
    (mul_ne_zero (show 4 ≠ 0 by decide) hp.out.ne_zero))
  let q (i : Fin (m+1)) := (b i.val).val
  obtain ⟨E,hE,hn,hl,x,hx⟩ := extend_roots F p q
  choose a ha using fun i => root_sign (hx i) (b i.val).property.2
  have hi : Function.Injective a := by
    intro i j he
    have hu := eq_of_sign (b i.val).property.1 (b j.val).property.1 (hx i) (hx j) (a i)
      (ha i) (he.symm ▸ ha j)
    exact Fin.ext (b.injective (Subtype.ext hu))
  refine ⟨E,hE,hn,hl,Nat.lt_of_succ_le ?_⟩
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective a hi

end TruthMines.RegulatorFields.Envelope
