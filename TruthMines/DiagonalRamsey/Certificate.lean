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
theorem diagonal_ramsey : EventualUpper (316 / 100) := by
  have ha0 : Supported (family candidates) (1.63 * 1.2555 / 1.63) (val 24206589763) := by
    have h := Anchor.sound (xs := candidates) (a := 125550000000)
      (s := ⟨103, 101, 34273411119, 24206589763⟩) (by decide +kernel)
    norm_num [val, scale] at h ⊢
    exact h
  have hb0 : Supported (family candidates) (1.54 * 1.3015 / 1.54) (val 22885397009) := by
    have h := Anchor.sound (xs := candidates) (a := 130150000000)
      (s := ⟨97, 95, 816602462, 22885397009⟩) (by decide +kernel)
    norm_num [val, scale] at h ⊢
    exact h
  have h₁ := wide (e := 0.000001) (U := 0.57528) (V := 0.57528)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    innerLeft innerRight ha0 hb0 (by norm_num) (by norm_num) (by norm_num [val, scale])
    (by norm_num [val, scale])
  have ha2 : Supported (family candidates) (1.84 * 1.1665 / 1.84) (val 27047543197) := by
    have h := Anchor.sound (xs := candidates) (a := 116650000000)
      (s := ⟨121, 119, 18596864824, 27047543197⟩) (by decide +kernel)
    norm_num [val, scale] at h ⊢
    exact h
  have hb2 : Supported (family candidates) (1.38 * 1.3985 / 1.38) (val 20377065127) := by
    have h := Anchor.sound (xs := candidates) (a := 139850000000)
      (s := ⟨83, 81, 99332123121, 20377065127⟩) (by decide +kernel)
    norm_num [val, scale] at h ⊢
    exact h
  have h₂ := wide (e := 0.000001) (U := 0.57528) (V := 0.57528)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    outerLeft outerRight ha2 hb2 (by norm_num) (by norm_num) (by norm_num [val, scale])
    (by norm_num [val, scale])
  have h := h₂.join h₁ (by norm_num) (by norm_num) (by norm_num)
  have hd := h.join h.swap (by norm_num) (by norm_num) (by norm_num)
  have hg := greedy_log (p := 43699100000) (b := 57528000000) (by decide +kernel) (by decide)
  have he := hd.improves (by norm_num) (by norm_num)
    (by norm_num [val, scale] at hg ⊢; exact hg) (by norm_num [val, scale] at hg ⊢; exact hg)
  apply Twin.finish (covered he).close diagonal_supported (by norm_num) (by norm_num)
  have hl := diagonal_log (n := 316) (d := 100) (x := 115056000000)
    (by decide +kernel) (by decide) (by decide)
  norm_num [val, scale] at hl ⊢
  exact hl

end TruthMines.DiagonalRamsey
