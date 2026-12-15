/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Data.Nat.Cast.Order.Basic

/-!
# Constructive Binary-Weighted Perturbation: Reducing `EFX₀` to Tie-Free Strictly Positive `EFX₊`

Zero-valued goods (`v_i(g) = 0`) and exact bundle-sum ties (`v_i(A) = v_i(B)` for `A ≠ B`) are the
two primary degeneracies distinguishing strong `EFX₀` from strictly positive `EFX₊`. Without using
topological compactness or limit-subsequence extraction, this module constructs two explicit
integer perturbations:

1. **Uniform Scaling Perturbation (`uniformPerturbVal`)**:
   `v'_i(g) = (|G| + 1) * v_i(g) + 1 ≥ 1`, proving that *every* `EFX₊` allocation for `v'` is
   automatically strong `EFX₀` for any nonnegative integer profile `v : ι → G → ℤ`.
2. **Binary-Weighted Tie-Free Perturbation (`binaryPerturbVal`)**:
   On `G = Fin m`, `v'_i(g) = 2^m * v_i(g) + 2^{g.val}` is strictly positive (`v'_i(g) ≥ 1`),
   **strictly injective across all `2^m` item subsets** (`IsBundleTieFree (binaryPerturbVal v)`),
   and reflects every `EFX₊` allocation back to a strong `EFX₀` allocation for `v`. Consequently,
   universal complete `EFX₀` existence over nonnegative integer profiles is logically equivalent
   (`iff`) to universal complete `EFX₊` existence over strictly positive, subset-injective integer
   profiles (`universal_efx0_int_iff_tieFree_pos_efx`).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section PerturbationReductions

variable {ι G : Type*}

/-- Uniform strictly positive integer perturbation `(|G| + 1) * v_i(g) + 1`. -/
def uniformPerturbVal [Fintype G] (v : ι → G → ℤ) (i : ι) (g : G) : ℤ :=
  ((Fintype.card G : ℤ) + 1) * v i g + 1

theorem isPosProfile_uniformPerturbVal [Fintype G] {v : ι → G → ℤ}
    (hv : IsNonnegProfile v) : IsPosProfile (uniformPerturbVal v) := by
  intro i g
  unfold uniformPerturbVal
  have h1 : (0 : ℤ) ≤ ((Fintype.card G : ℤ) + 1) * v i g :=
    mul_nonneg (by omega) (hv i g)
  omega

theorem bundleVal_uniformPerturbVal [Fintype G] (v : ι → G → ℤ) (i : ι) (S : Finset G) :
    bundleVal (uniformPerturbVal v i) S =
      ((Fintype.card G : ℤ) + 1) * bundleVal (v i) S + (S.card : ℤ) := by
  unfold bundleVal uniformPerturbVal
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

/-- Every `EFX₊` allocation for `uniformPerturbVal v` is automatically strong `EFX₀` for `v`. -/
theorem isEFX0_of_isEFXPos_uniformPerturbVal [Fintype G] [DecidableEq G]
    {v : ι → G → ℤ} (hv : IsNonnegProfile v)
    {X : ι → Finset G} (hefx : IsEFXPos (uniformPerturbVal v) X) :
    IsEFX0 v X := by
  have hpos := isPosProfile_uniformPerturbVal hv
  have hefx' : IsEFX0 (uniformPerturbVal v) X :=
    (isEFX0_iff_isEFXPos_of_isPosProfile hpos X).mpr hefx
  intro i j g hg
  have hle := hefx' i j g hg
  rw [bundleVal_uniformPerturbVal, bundleVal_uniformPerturbVal] at hle
  have hcard_i : (X i).card ≤ Fintype.card G := Finset.card_le_univ (X i)
  have hcard_er : (0 : ℤ) ≤ (((X j).erase g).card : ℤ) := Nat.cast_nonneg _
  by_contra hlt
  have hgt : bundleVal (v i) (X i) + 1 ≤ bundleVal (v i) ((X j).erase g) := by omega
  have hmul :
      ((Fintype.card G : ℤ) + 1) * (bundleVal (v i) (X i) + 1) ≤
        ((Fintype.card G : ℤ) + 1) * bundleVal (v i) ((X j).erase g) :=
    mul_le_mul_of_nonneg_left hgt (by omega)
  have hci : ((X i).card : ℤ) ≤ (Fintype.card G : ℤ) := Nat.cast_le.mpr hcard_i
  rw [mul_add, mul_one] at hmul
  omega

theorem sum_range_two_pow (m : ℕ) : (∑ k ∈ Finset.range m, (2 : ℕ) ^ k) + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem sum_fin_two_pow_lt {m : ℕ} (S : Finset (Fin m)) :
    ∑ g ∈ S, (2 : ℕ) ^ (g : ℕ) < 2 ^ m := by
  have himg : ∑ g ∈ S, (2 : ℕ) ^ (g : ℕ) = ∑ k ∈ S.image Fin.val, (2 : ℕ) ^ k := by
    symm
    exact Finset.sum_image (fun a _ b _ h => Fin.ext h)
  have hsub : S.image Fin.val ⊆ Finset.range m := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨g, _, rfl⟩
    exact Finset.mem_range.mpr g.isLt
  have hle : ∑ k ∈ S.image Fin.val, (2 : ℕ) ^ k ≤ ∑ k ∈ Finset.range m, (2 : ℕ) ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have htot := sum_range_two_pow m
  omega

private def projInit {m : ℕ} (S : Finset (Fin (m + 1))) : Finset (Fin m) :=
  Finset.univ.filter (fun x : Fin m => x.castSucc ∈ S)

private theorem sum_fin_succ_two_pow_split {m : ℕ} (S : Finset (Fin (m + 1))) :
    ∑ g ∈ S, (2 : ℕ) ^ (g : ℕ) =
      (if Fin.last m ∈ S then 2 ^ m else 0) + ∑ x ∈ projInit S, (2 : ℕ) ^ (x : ℕ) := by
  have hpart :
      S = (if Fin.last m ∈ S then ({Fin.last m} : Finset (Fin (m + 1))) else ∅) ∪
        (projInit S).image Fin.castSucc := by
    ext g
    cases g using Fin.lastCases with
    | last =>
      by_cases hl : Fin.last m ∈ S
      · simp [hl, projInit, Fin.castSucc_ne_last]
      · simp [hl, projInit, Fin.castSucc_ne_last]
    | cast x =>
      by_cases hl : Fin.last m ∈ S
      · simp [hl, projInit, (Fin.castSucc_ne_last x)]
      · simp [hl, projInit]
  have hdisj :
      Disjoint (if Fin.last m ∈ S then ({Fin.last m} : Finset (Fin (m + 1))) else ∅)
        ((projInit S).image Fin.castSucc) := by
    by_cases hl : Fin.last m ∈ S
    · simp [hl, Fin.castSucc_ne_last, Ne.symm]
    · simp [hl]
  conv_lhs => rw [hpart]
  rw [Finset.sum_union hdisj]
  congr 1
  · by_cases hl : Fin.last m ∈ S <;> simp [hl]
  · rw [Finset.sum_image (fun a _ b _ h => Fin.castSucc_inj.mp h)]
    rfl

/-- Distinct subsets of `Fin m` have distinct binary power-of-two sums. -/
theorem sum_fin_two_pow_injective {m : ℕ} {A B : Finset (Fin m)}
    (h : ∑ g ∈ A, (2 : ℕ) ^ (g : ℕ) = ∑ g ∈ B, (2 : ℕ) ^ (g : ℕ)) :
    A = B := by
  induction m with
  | zero =>
    ext g
    exact Fin.elim0 g
  | succ m ih =>
    have hA := sum_fin_succ_two_pow_split A
    have hB := sum_fin_succ_two_pow_split B
    have hltA := sum_fin_two_pow_lt (projInit A)
    have hltB := sum_fin_two_pow_lt (projInit B)
    have hlast : (Fin.last m ∈ A ↔ Fin.last m ∈ B) ∧
        ∑ x ∈ projInit A, (2 : ℕ) ^ (x : ℕ) = ∑ x ∈ projInit B, (2 : ℕ) ^ (x : ℕ) := by
      by_cases hAl : Fin.last m ∈ A <;> by_cases hBl : Fin.last m ∈ B
      · simp only [hAl, hBl, ↓reduceIte] at hA hB
        exact ⟨Iff.intro (fun _ => hBl) (fun _ => hAl), by omega⟩
      · simp only [hAl, hBl, ↓reduceIte] at hA hB
        omega
      · simp only [hAl, hBl, ↓reduceIte] at hA hB
        omega
      · simp only [hAl, hBl, ↓reduceIte] at hA hB
        exact ⟨Iff.intro (fun h' => False.elim (hAl h')) (fun h' => False.elim (hBl h')), by omega⟩
    have hinit_eq : projInit A = projInit B := ih hlast.2
    ext g
    cases g using Fin.lastCases with
    | last => exact hlast.1
    | cast x =>
      have hx : x ∈ projInit A ↔ x ∈ projInit B := by rw [hinit_eq]
      simpa [projInit] using hx

/-- Binary-weighted tie-free positive integer perturbation `2^m * v_i(g) + 2^{g.val}`. -/
def binaryPerturbVal {m : ℕ} (v : ι → Fin m → ℤ) (i : ι) (g : Fin m) : ℤ :=
  (2 : ℤ) ^ m * v i g + (2 : ℤ) ^ (g : ℕ)

theorem isPosProfile_binaryPerturbVal {m : ℕ} {v : ι → Fin m → ℤ}
    (hv : IsNonnegProfile v) : IsPosProfile (binaryPerturbVal v) := by
  intro i g
  unfold binaryPerturbVal
  have h2m : (0 : ℤ) ≤ (2 : ℤ) ^ m := pow_nonneg (by decide) m
  have h1 : (0 : ℤ) ≤ (2 : ℤ) ^ m * v i g := mul_nonneg h2m (hv i g)
  have h2 : (0 : ℤ) < (2 : ℤ) ^ (g : ℕ) := pow_pos (by decide) (g : ℕ)
  omega

theorem bundleVal_binaryPerturbVal {m : ℕ} (v : ι → Fin m → ℤ) (i : ι) (S : Finset (Fin m)) :
    bundleVal (binaryPerturbVal v i) S =
      (2 : ℤ) ^ m * bundleVal (v i) S + ((∑ g ∈ S, (2 : ℕ) ^ (g : ℕ) : ℕ) : ℤ) := by
  unfold bundleVal binaryPerturbVal
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  push_cast
  rfl

/-- `binaryPerturbVal v` is strictly injective across all `2^m` item subsets (`IsBundleTieFree`). -/
theorem isBundleTieFree_binaryPerturbVal {m : ℕ} (v : ι → Fin m → ℤ) :
    IsBundleTieFree (binaryPerturbVal v) := by
  intro i A B hEq
  rw [bundleVal_binaryPerturbVal, bundleVal_binaryPerturbVal] at hEq
  have h2m : (0 : ℤ) ≤ (2 : ℤ) ^ m := pow_nonneg (by decide) m
  have hltA : ((∑ g ∈ A, (2 : ℕ) ^ (g : ℕ) : ℕ) : ℤ) < (2 : ℤ) ^ m := by
    exact_mod_cast sum_fin_two_pow_lt A
  have hltB : ((∑ g ∈ B, (2 : ℕ) ^ (g : ℕ) : ℕ) : ℤ) < (2 : ℤ) ^ m := by
    exact_mod_cast sum_fin_two_pow_lt B
  have hnnA : (0 : ℤ) ≤ ((∑ g ∈ A, (2 : ℕ) ^ (g : ℕ) : ℕ) : ℤ) := Nat.cast_nonneg _
  have hnnB : (0 : ℤ) ≤ ((∑ g ∈ B, (2 : ℕ) ^ (g : ℕ) : ℕ) : ℤ) := Nat.cast_nonneg _
  have hrem_int :
      ((∑ g ∈ A, (2 : ℕ) ^ (g : ℕ) : ℕ) : ℤ) = ((∑ g ∈ B, (2 : ℕ) ^ (g : ℕ) : ℕ) : ℤ) := by
    by_cases hq : bundleVal (v i) A = bundleVal (v i) B
    · rw [hq] at hEq
      omega
    · rcases lt_or_gt_of_ne hq with hlt | hgt
      · have hle : bundleVal (v i) A + 1 ≤ bundleVal (v i) B := by omega
        have hm : (2 : ℤ) ^ m * (bundleVal (v i) A + 1) ≤ (2 : ℤ) ^ m * bundleVal (v i) B :=
          mul_le_mul_of_nonneg_left hle h2m
        have : False := by
          rw [mul_add, mul_one] at hm
          omega
        exact False.elim this
      · have hle : bundleVal (v i) B + 1 ≤ bundleVal (v i) A := by omega
        have hm : (2 : ℤ) ^ m * (bundleVal (v i) B + 1) ≤ (2 : ℤ) ^ m * bundleVal (v i) A :=
          mul_le_mul_of_nonneg_left hle h2m
        have : False := by
          rw [mul_add, mul_one] at hm
          omega
        exact False.elim this
  exact sum_fin_two_pow_injective (Nat.cast_injective hrem_int)

/-- Every `EFX₊` allocation for `binaryPerturbVal v` is automatically strong `EFX₀` for `v`. -/
theorem isEFX0_of_isEFXPos_binaryPerturbVal {m : ℕ} {v : ι → Fin m → ℤ}
    (hv : IsNonnegProfile v) {X : ι → Finset (Fin m)}
    (hefx : IsEFXPos (binaryPerturbVal v) X) :
    IsEFX0 v X := by
  have hpos := isPosProfile_binaryPerturbVal hv
  have hefx' : IsEFX0 (binaryPerturbVal v) X :=
    (isEFX0_iff_isEFXPos_of_isPosProfile hpos X).mpr hefx
  have h2m : (0 : ℤ) ≤ (2 : ℤ) ^ m := pow_nonneg (by decide) m
  intro i j g hg
  have hle := hefx' i j g hg
  rw [bundleVal_binaryPerturbVal, bundleVal_binaryPerturbVal] at hle
  have hlt_i : ((∑ x ∈ X i, (2 : ℕ) ^ (x : ℕ) : ℕ) : ℤ) < (2 : ℤ) ^ m := by
    exact_mod_cast sum_fin_two_pow_lt (X i)
  have hnn_er : (0 : ℤ) ≤ ((∑ x ∈ (X j).erase g, (2 : ℕ) ^ (x : ℕ) : ℕ) : ℤ) :=
    Nat.cast_nonneg _
  by_contra hnot
  have hgt : bundleVal (v i) (X i) + 1 ≤ bundleVal (v i) ((X j).erase g) := by omega
  have hm : (2 : ℤ) ^ m * (bundleVal (v i) (X i) + 1) ≤
      (2 : ℤ) ^ m * bundleVal (v i) ((X j).erase g) :=
    mul_le_mul_of_nonneg_left hgt h2m
  rw [mul_add, mul_one] at hm
  omega

/-- **Universal Equivalence Between Strong `EFX₀` and Tie-Free Positive `EFX₊` over `ℤ`**:
For any finite agent set `ι`, every `m`-good nonnegative integer additive profile admits a complete
`EFX₀` allocation if and only if every `m`-good strictly positive, subset-injective (tie-free)
integer additive profile admits a complete `EFX₊` allocation. -/
theorem universal_efx0_int_iff_tieFree_pos_efx [Fintype ι] (m : ℕ) :
    (∀ v : ι → Fin m → ℤ, IsNonnegProfile v →
      ∃ X : ι → Finset (Fin m), IsCompleteAllocation X ∧ IsEFX0 v X) ↔
    (∀ v : ι → Fin m → ℤ, IsPosProfile v → IsBundleTieFree v →
      ∃ X : ι → Finset (Fin m), IsCompleteAllocation X ∧ IsEFXPos v X) := by
  constructor
  · intro hall v hpos _
    rcases hall v hpos.isNonnegProfile with ⟨X, hXc, hX0⟩
    exact ⟨X, hXc, hX0.isEFXPos⟩
  · intro hpos_all v hv
    rcases hpos_all (binaryPerturbVal v) (isPosProfile_binaryPerturbVal hv)
        (isBundleTieFree_binaryPerturbVal v) with ⟨X, hXc, hXp⟩
    exact ⟨X, hXc, isEFX0_of_isEFXPos_binaryPerturbVal hv hXp⟩

end PerturbationReductions

end TruthMines.AdditiveEFX
