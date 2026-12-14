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
theorem diagonal_ramsey : EventualUpper (319 / 100) := by
  have ha : Supported (family candidates) (1.5 * 1.28 / 1.5) (val 24352280934) := by
    have h := Anchor.sound (xs := candidates) (a := 128000000000)
      (s := ⟨77, 75, 87096774236, 24352280934⟩) (by decide +kernel)
    norm_num [val, scale] at h ⊢
    exact h
  have hb : Supported (family candidates) (1.2 * 1.4835 / 1.2) (val 18812910973) := by
    have h := Anchor.sound (xs := candidates) (a := 148350000000)
      (s := ⟨51, 49, 53125000000, 18812910973⟩) (by decide +kernel)
    norm_num [val, scale] at h ⊢
    exact h
  have h := wide (e := 0.000001) (U := 0.58) (V := 0.58)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    middle outer ha hb (by norm_num) (by norm_num) (by norm_num [val, scale])
    (by norm_num [val, scale])
  have hd := h.join h.swap (by norm_num) (by norm_num) (by norm_num)
  apply hd.finish covered.close (by norm_num) _ (by norm_num)
  · have hl := diagonal_log (n := 319) (d := 100) (x := 116000000000)
      (by decide +kernel) (by decide) (by decide)
    norm_num [val, scale] at hl ⊢
    exact hl
  · have hg := greedy_log (p := 43999100000) (b := 58000000000) (by decide +kernel) (by decide)
    norm_num [val, scale] at hg ⊢
    exact hg

end TruthMines.DiagonalRamsey
