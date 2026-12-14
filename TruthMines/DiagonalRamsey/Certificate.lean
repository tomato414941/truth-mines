module

public import TruthMines.DiagonalRamsey.Witnesses
public import TruthMines.DiagonalRamsey.FinalPrices

/-!
# An upper bound for diagonal Ramsey numbers

See the [mathematical guide](README.md) for the argument and its relation
to [Erdős problem 77](https://www.erdosproblems.com/77).
-/

@[expose] public section

namespace TruthMines.DiagonalRamsey

open Cert Twin Real

/-- For every sufficiently large `k`, every graph on at least the floor of
this exponential has a clique or an independent set of order `k`. -/
theorem diagonal_ramsey : EventualUpper (81 / 25) := by
  have ha : Supported (family candidates) (1.25 * 1.4482 / 1.25) (val 19651737002) := by
    have h := Anchor.sound (xs := candidates) (a := 144820000000)
      (s := ⟨55, 53, 73750000000, 19651737002⟩) (by decide +kernel)
    norm_num [val, scale] at h ⊢
    exact h
  have hb := wide (e := 0.000001) (U := 0.5875) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) prices ha (by norm_num)
    (by norm_num [val, scale])
  apply hb.finish covered.close (by norm_num) _ (by norm_num)
  · have h := diagonal_log (n := 81) (d := 25) (x := 117500000000)
      (by decide +kernel) (by decide) (by decide)
    norm_num [val, scale] at h ⊢
    exact h
  · have h := greedy_log (p := 44400100000) (b := 58750000000) (by decide +kernel) (by decide)
    norm_num [val, scale] at h ⊢
    exact h

end TruthMines.DiagonalRamsey
