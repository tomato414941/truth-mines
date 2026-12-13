module

public import TruthMines.ZetaMultiplicity.ToralPieces
public import TruthMines.ZetaMultiplicity.Constituents
import all TruthMines.ZetaMultiplicity.FixedAction
import all TruthMines.ZetaMultiplicity.FixedFields
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
import TruthMines.Core.NumberTheory.Arith.Artin.AnalyticContinuation

/-!
# Congruences and bounds from toral pieces

Apply the same two identities both to zeta orders and to multiplicities
of complex irreducible constituents. The first gives a divisibility by
the full torus order. The second controls loss under passage to H.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin Arith CFT NumberField
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

variable {F : Type} [Field F] [Fintype F] {H : Subgroup PSL(2,F)} {k : ℕ}

private theorem transfer (h : ToralPieces H k)
    {K Γ : Type} [Field K] [CharZero K] [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [CompactSpace Γ] (π : Γ → PSL(2,F)) (R : Subgroup PSL(2,F) → Artin K Γ)
    (hR : ∀ I g, (R I).character g = (fixed (π g) I : K))
    (f : Artin K Γ → ℤ) (hf : IsAdditive f)
    (m : Subgroup PSL(2,F) → ℤ) (hm : ∀ I, f (R I) = m I) (hn : ∀ I, 0 ≤ m I) :
    (Nat.card (T F) : ℤ) ∣ m ⊥ - m (U F) ∧ m ⊥ ≤ Nat.card H * m H + k * m (U F) := by
  constructor
  · have hc : (((R (T F)).copies (Nat.card (T F))).prod (R (U F))).character =
        ((R ⊥).prod ((R (affine (T F))).copies (Nat.card (T F)))).character := by
      simp only [character_prod, character_copies]
      funext g
      simp only [Pi.add_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul, hR]
      exact_mod_cast (show Nat.card (T F) * fixed (π g) (T F) + fixed (π g) (U F) =
        fixed (π g) ⊥ + Nat.card (T F) * fixed (π g) (affine (T F)) from
        by simpa only [one_mul] using affine_relation (le_refl (T F)) (π g))
    have he := hf.congr hc
    simp only [hf.prod, hf.copies, hm, nsmul_eq_mul] at he
    exact ⟨m (T F) - m (affine (T F)), by rw [mul_sub]; omega⟩
  · obtain ⟨A, a, hA⟩ := h.positive
    have hc : (((R H).copies (Nat.card H)).prod ((R (U F)).copies k)).character =
        ((R ⊥).prod (sumOver Finset.univ (fun i => (R (A i)).copies (a i)))).character := by
      simp only [character_prod, character_sumOver, character_copies]
      funext g
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul, hR]
      exact_mod_cast hA (π g)
    have he := hf.congr hc
    simp only [hf.prod, hf.sumOver, hf.copies, hm, nsmul_eq_mul] at he
    rw [he]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
      mul_nonneg (Int.natCast_nonneg _) (hn _))

theorem ToralPieces.constituent [TopologicalSpace PSL(2,F)] [DiscreteTopology PSL(2,F)]
    (h : ToralPieces H k) (i : Irr ℂ PSL(2,F)) :
    (Nat.card (T F) : ℤ) ∣ ((cosetRep (⊥ : Subgroup PSL(2,F))).mult i : ℤ) -
      (cosetRep (U F)).mult i ∧
    ((cosetRep (⊥ : Subgroup PSL(2,F))).mult i : ℤ) ≤
      Nat.card H * ((cosetRep H).mult i : ℤ) + k * ((cosetRep (U F)).mult i : ℤ) := by
  have ha : IsAdditive (fun A : Artin ℂ PSL(2,F) => (A.mult i : ℤ)) := by
    refine ⟨?_, fun he => ?_, fun A B => ?_⟩
    · simp
    · exact congrArg Nat.cast ((isAdditive_mult i).congr he)
    · simp
  exact transfer h id cosetRep (fun I g => coset_character g I) _ ha _ (fun _ => rfl)
    (fun _ => Int.natCast_nonneg _)

theorem ToralPieces.orders (h : ToralPieces H k) {M : Type} [Field M] [NumberField M]
    (ρ : PSL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ) (s : ℂ) :
    (Nat.card (T F) : ℤ) ∣ multiplicity (subfield ρ ⊥) s - multiplicity (subfield ρ (U F)) s ∧
    multiplicity (subfield ρ ⊥) s ≤
      Nat.card H * multiplicity (subfield ρ H) s + k * multiplicity (subfield ρ (U F)) s := by
  by_cases hs : 0 < s.re ∧ s.re < 1
  · let := classFieldTheory
    let := Thesis.assemblyStepLTheory.{0}
    let := Artin.Euler.theory
    obtain ⟨K, iK, π, hπ, he⟩ := simultaneous ρ hρ
    choose E iE eE hE zE using he
    let R : Subgroup PSL(2,F) → Artin qbar (GK K) := fun I => permutation K (E I)
    refine transfer h π R (fun I g => perm_val π hπ (hE I) g) _ (isAdditive_ordL ∅ s)
      (fun I => multiplicity (subfield ρ I) s) ?_ (fun _ => multiplicity_nonneg _ s)
    intro I
    simp only [R, permutation, order_perm (eE I), zE I, multiplicity, ite_eq_left hs]
  · simp [multiplicity, hs]

end TruthMines.ZetaMultiplicity.Odd
