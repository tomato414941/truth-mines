module

public import TruthMines.ZetaMultiplicity.RelativeOrders
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.Orders
import all TruthMines.Core.NumberTheory.Arith.Thesis.Continuation

/-!
# Omitting finite Euler factors

For an Artin L-function the order at a point of positive real part
is unchanged by omitting any finite set of Euler factors. This follows
by Brauer induction from the Hecke Euler denominators.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith Artin CFT NumberField
open scoped Classical

namespace TruthMines.ZetaMultiplicity

variable {K : IntermediateField ℚ ℂ} [NumberField K]

private theorem hecke_order (ψ : Hecke K) (S : Finset (FinPlace K)) {s : ℂ} (hs : 0 < s.re) :
    meromorphicOrderAt (ψ.L S) s = meromorphicOrderAt (ψ.L ∅) s := by
  have ha := ψ.cut_analytic S s
  rw [(ψ.isL_cut S).canonical, meromorphicOrderAt_mul
    ((ψ.isL_proof ∅).nf (Set.mem_univ s)).meromorphicAt ha.meromorphicAt,
    ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (ψ.cut_ne S hs.ne'), add_zero]

variable [ComplexTheory] [Reciprocity] [Thesis.LTheory.{0}]

theorem order_omit (A : Artin qbar (GK K)) (S : Finset (FinPlace K)) {s : ℂ} (hs : 0 < s.re) :
    A.ordL S s = A.ordL ∅ s := by
  have h : IsAdditive (fun B : Artin qbar (GK K) => B.ordL S s - B.ordL ∅ s) := by
    have hu := isAdditive_ordL (K := K) S s
    have ht := isAdditive_ordL (K := K) ∅ s
    constructor
    · rw [hu.base, ht.base, sub_zero]
    · exact fun he => congrArg₂ (· - ·) (hu.congr he) (ht.congr he)
    · intro B C
      rw [hu.prod, ht.prod]
      omega
  apply sub_eq_zero.mp
  apply h.twoOfThree.brauer
  intro F inst e χ
  rw [ordL_ind, ordL_ind, show overPlaces (inc e) ∅ = ∅ by ext; simp, sub_eq_zero,
    ← WithTop.coe_eq_coe, ← ordL_eq, ← ordL_eq, Euler.complex_char _ χ.match_hecke,
    Euler.complex_char _ χ.match_hecke, hecke_order _ _ hs]

end TruthMines.ZetaMultiplicity
