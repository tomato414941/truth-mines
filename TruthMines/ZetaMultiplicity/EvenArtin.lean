module

public import TruthMines.ZetaMultiplicity.ArtinLocal
public import TruthMines.ZetaMultiplicity.BaseField
public import TruthMines.ZetaMultiplicity.EvenOrders
public import TruthMines.ZetaMultiplicity.Continuation

/-!
# A zero-free criterion on the critical line for Artin factors of SL₂ extensions

In even characteristic all nontrivial factors are regular and nonzero
where the top zeta order is below q−1. For a representation containing
the trivial representation, its invariant dimension gives the exact
order instead. The assertion includes all finite Euler omissions.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

variable {F K M V : Type} [Field F] [CharP F 2] [Fintype F]
    [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (e : SL(2,F) ≃* Gal(M/K))
    {ρ : Representation ℂ Gal(M/K) V} {D S L}
    (hd : HasArtinEulerFactors ρ D) (hL : IsLFunction D S L)

include e hd hL

theorem artin_order {s : ℂ} (hl : 0 < s.re) (hu : s.re < 1)
    (hm : zetaOrder M s < (Fintype.card F : ℤ) - 1) :
    meromorphicOrderAt L s =
      ((Module.finrank ℂ ρ.invariants : ℤ) * zetaOrder M s : ℤ) := by
  apply artin_order_of_equal hd hL hl hu
  apply involutions.base_order frobenius e hl hu
  rw [card_torus]
  rw [card_field] at hm
  omega

theorem artin_analytic {s : ℂ} (hl : 0 < s.re) (hu : s.re < 1)
    (hm : zetaOrder M s < (Fintype.card F : ℤ) - 1) : AnalyticAt ℂ L s := by
  apply (hL.nf (Set.mem_univ s)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
  rw [artin_order e hd hL hl hu hm, WithTop.coe_nonneg]
  have ho := multiplicity_nonneg M s
  rw [multiplicity, ite_eq_left (And.intro hl hu)] at ho
  exact mul_nonneg (Int.natCast_nonneg _) ho

theorem artin_nonvanishing (hv : ρ.invariants = ⊥) {s : ℂ} (hl : 0 < s.re) (hu : s.re < 1)
    (hm : zetaOrder M s < (Fintype.card F : ℤ) - 1) : L s ≠ 0 := by
  apply (hL.nf (Set.mem_univ s)).meromorphicOrderAt_eq_zero_iff.mp
  rw [artin_order e hd hL hl hu hm, hv]
  simp

/-- At every zero or pole on the critical line of an Artin factor with
no invariants the Dedekind zeta function has order at least q−1. -/
theorem critical_divisor (hv : ρ.invariants = ⊥) {s : ℂ} (hs : s.re = 1/2)
    (hz : meromorphicOrderAt L s ≠ 0) {Z : ℂ → ℂ} (hm : MeromorphicOn Z Set.univ)
    (he : ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta M s) :
    (((Fintype.card F : ℤ) - 1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt Z s := by
  rw [order_unique M hm he, WithTop.coe_le_coe]
  by_contra! h
  exact hz ((hL.nf (Set.mem_univ s)).meromorphicOrderAt_eq_zero_iff.mpr
    (artin_nonvanishing e hd hL hv (by rw [hs]; norm_num) (by rw [hs]; norm_num) h))

end TruthMines.ZetaMultiplicity.Split
