import TruthMines.ErdosGyarfasPowerTwoCycles.BinaryBoundaryLabels
import TruthMines.ErdosGyarfasPowerTwoCycles.SubdivisionReductions

/-!
# Target: small-deficit bipartite shores of minimum counterexamples

This file specifies a target, not a proof of the target or of Erdős Problem #64.
The checked binary-label and colour-deletion lemmas are in `BinaryBoundaryLabels`.
-/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open scoped BigOperators

/-- The total degree deficit below three in a finite simple graph. -/
def subcubicDeficit {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] : ℕ :=
  ∑ v, (3 - H.degree v)

/-- **Unproved target.** A proper subcubic bipartite subgraph of an unrestricted
vertex-minimum Erdős–Gyárfás counterexample cannot contain a cycle if the total
deficit is at most five, or if the total deficit is at most six and all deficient
vertices lie in one part. In a cubic graph the deficit of an induced shore is
its edge-boundary size. Repeated incidences at a boundary vertex are counted
with multiplicity. The target does not exclude tree shores. -/
def BipartiteShoreTargetConjecture : Prop :=
  ∀ (n m : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel H.Adj],
    IsMinimalErdosGyarfasCounterexample G → m < n →
    ∀ (f : Fin m ↪ Fin n) (_ : ∀ a b, H.Adj a b → G.Adj (f a) (f b))
      (c : Fin m → Bool) (_ : ∀ a b, H.Adj a b → c a ≠ c b),
      (∀ v, H.degree v ≤ 3) →
      (subcubicDeficit H ≤ 5 ∨
        (subcubicDeficit H ≤ 6 ∧ ∃ i : Bool, ∀ v, H.degree v < 3 → c v = i)) →
      ∀ (v : Fin m) (w : H.Walk v v), ¬ w.IsCycle

end TruthMines.ErdosGyarfasPowerTwoCycles
