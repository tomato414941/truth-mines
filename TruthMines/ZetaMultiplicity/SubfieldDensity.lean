module

public import TruthMines.ZetaMultiplicity.SubfieldMaximal
public import TruthMines.ZetaMultiplicity.EvenConstituent
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FieldSimp

/-!
# High multiplicities in primitive subfield actions

Let the fields of constants have sizes a and q, with q a power of
a of odd prime exponent. The stabilizer has order h = a³−a. Orders
at least 1 + floor((q−1)/h) account for a positive fraction of the
zeros of the corresponding nonnormal fixed field. The permutation
character contains a constituent at least that many times.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin Filter
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

variable {F M : Type} [Field F] [Fintype F] [CharP F 2] [Field M] [NumberField M]
    {H : Subgroup SL(2,F)} {n : ℕ}

omit [CharP F 2] in
theorem fixed_gap (hn : 0 < n) (h : n * Nat.card H < Fintype.card F) :
    n * (Fintype.card Fˣ * (Fintype.card F+1)) + 1 < H.index := by
  let B := Fintype.card Fˣ * (Fintype.card F+1)
  have he : Nat.card SL(2,F) = Fintype.card F * B := by
    rw [card_SL₂, ← Fintype.card_units, mul_assoc]
  have hl : Nat.card H < B := by
    have hu : 0 < Fintype.card Fˣ := Fintype.card_pos
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hn)
      (h.trans_le (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ hu)))
  apply Nat.lt_of_mul_lt_mul_left (a := Nat.card H)
  rw [H.card_mul_index, he]
  calc
    _ = n * Nat.card H * B + Nat.card H := by unfold B; ring
    _ < n * Nat.card H * B + B := Nat.add_lt_add_left hl _
    _ = (n * Nat.card H + 1) * B := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h

omit [CharP F 2] in
theorem fixed_positive (hn : 0 < n) (h : n * Nat.card H < Fintype.card F) :
    0 < 1 - Nat.card H * ((n : ℝ) / Fintype.card F + 1 / Nat.card SL(2,F)) := by
  have he := Nat.mul_lt_mul_of_pos_left (fixed_gap hn h) (Nat.card_pos (α := H))
  rw [H.card_mul_index] at he
  have hg : (0 : ℝ) < Nat.card SL(2,F) := by exact_mod_cast Nat.card_pos
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hs : (Nat.card SL(2,F) : ℝ) =
      Fintype.card F * ((Fintype.card Fˣ : ℝ) * (Fintype.card F+1)) := by
    rw [card_SL₂, ← Fintype.card_units, mul_assoc]; push_cast; rfl
  have hd : (Nat.card SL(2,F) : ℝ) / Fintype.card F =
      (Fintype.card Fˣ : ℝ) * (Fintype.card F+1) := by
    rw [hs, mul_div_cancel_left₀ _ hq.ne']
  rw [sub_pos]
  apply (mul_lt_mul_iff_left₀ hg).mp
  rw [one_mul, mul_assoc, add_mul, div_mul_cancel₀ _ hg.ne', div_mul_eq_mul_div,
    mul_div_assoc, hd]
  exact_mod_cast he

theorem fixed_positive_certificate (ρ : SL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    (hn : 0 < n) (h : n * Nat.card H < Fintype.card F) :
    0 < certifiedDensity (subfield ρ H) (n+1) :=
  (fixed_positive hn h).trans_le (fixed_certificate ρ hρ H n)

variable (k F : Type) [Field k] [Fintype k] [Field F] [Fintype F]
    [CharP F 2] [Algebra k F]

omit [CharP F 2] in
theorem subfield_small (hd : 3 ≤ Module.finrank k F) :
    Nat.card (subfieldGroup k F) < Fintype.card F := by
  have he : Fintype.card F = Fintype.card k ^ Module.finrank k F := Module.card_eq_pow_finrank
  rw [card_subfieldGroup, he]
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right Fintype.card_pos hd)
  rw [card_field k, Nat.add_sub_cancel]
  have hp := Fintype.card_pos (α := kˣ)
  nlinarith

omit [CharP F 2] in
theorem threshold_range (hd : 3 ≤ Module.finrank k F) :
    let h := Nat.card (subfieldGroup k F)
    let n := (Fintype.card F-1)/h
    0 < n ∧ n*h < Fintype.card F := by
  have hs := subfield_small k F hd
  exact ⟨Nat.div_pos (by omega) Nat.card_pos, lt_of_le_of_lt (Nat.div_mul_le_self ..) (by omega)⟩

theorem subfield_density (hd : 3 ≤ Module.finrank k F)
    (ρ : SL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ) :
    0 < liminf (proportion (subfield ρ (subfieldGroup k F))
      ((Fintype.card F-1) / Nat.card (subfieldGroup k F) + 1)) atTop :=
  (fixed_positive_certificate ρ hρ (threshold_range k F hd).1
    (threshold_range k F hd).2).trans_le (certified_le _ _)

theorem subfield_repeated [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)]
    (hd : 3 ≤ Module.finrank k F) :
    ∃ i : Irr ℂ SL(2,F), (Fintype.card F-1) / Nat.card (subfieldGroup k F) + 1 ≤
      (cosetRep (subfieldGroup k F)).mult i :=
  repeated_fixed _ (fixed_gap (threshold_range k F hd).1 (threshold_range k F hd).2)

end TruthMines.ZetaMultiplicity.Split
