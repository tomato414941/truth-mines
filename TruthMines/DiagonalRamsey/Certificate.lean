module

public import TruthMines.DiagonalRamsey.Witnesses

/-!
# An upper bound for diagonal Ramsey numbers

See the [mathematical guide](README.md) for the argument and its relation
to [Erdős problem 77](https://www.erdosproblems.com/77).
-/

@[expose] public section

namespace TruthMines.DiagonalRamsey

open Cert

/-- For every sufficiently large `k`, every graph on at least the floor of
this exponential has a clique or an independent set of order `k`. -/
theorem diagonal_ramsey : EventualUpper (137 / 40) := by
  simpa using finish (n := 137) (d := 40) (b := diagonalProof) covered (by decide +kernel)

end TruthMines.DiagonalRamsey
