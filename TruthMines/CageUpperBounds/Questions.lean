import TruthMines.Frontier
import TruthMines.CageUpperBounds.GirthBridge
import TruthMines.CageUpperBounds.Witness8_9

/-!
# Named Questions and Frontier for the `(8, 9)`-Cage Problem `n(8, 9)`

Exports a pure-kernel machine-checked upper bound improving the best-known record on the order
`n(8, 9)` of an `(8, 9)`-cage (minimum order of an `8`-regular simple graph of exact girth `9`),
together with the corresponding open optimality lower-bound question:

* `n(8, 9) ≤ 34,453` (`cageOrderBound8_9_proved`, via an explicit connected `8`-regular Cayley
  graph on the Frobenius group `C_263 ⋊ C_131` of order `263 * 131 = 34,453`, improving the
  classical generalized hexagon `H(7)` benchmark `n(8, 12) = 39,216` by `4,763` vertices).
-/

namespace TruthMines.CageUpperBounds

/-- Proposition asserting the improved upper bound `n(8, 9) ≤ 34,453`: there exists a finite
connected `8`-regular simple graph of exact girth `9` on at most `34,453` vertices. -/
def CageOrderBound8_9 : Prop :=
  CageOrderUpperBound 8 9 34453

/-- Pure-kernel machine-checked proof of `n(8, 9) ≤ 34,453`. -/
theorem cageOrderBound8_9_proved : CageOrderBound8_9 :=
  cageOrder_8_9_le_34453

/-- **Open Optimality Question for `n(8, 9)`**: Is `n(8, 9) ≥ 34,453`?
With `cageOrderBound8_9_proved` (`n(8, 9) ≤ 34,453`) and the Bannai–Ito non-existence of `(8, 9)`
Moore graphs above the Moore bound `M(8, 9) = 3,201` (`n(8, 9) ≥ 3,202`), determining the exact
cage order inside `3,202 ≤ n(8, 9) ≤ 34,453` remains open. -/
@[open_question, search_keys "cage problem n(8,9) regular graphs of girth 9 cages"]
def CageOrderOptimality8_9 : Prop :=
  CageOrderLowerBound 8 9 34453

#frontier

end TruthMines.CageUpperBounds
