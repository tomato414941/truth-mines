module

public import TruthMines.FourSquares.Problem

/-! Squaring a polynomial-phase sum and indexing the pairs by their difference. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.FourSquares

open scoped ComplexConjugate

theorem cube_step (X r : ℕ) (f : ℕ → ℝ) :
    cubes X (r+1) f = ∑ h ∈ directions X, cubes X r (faces h f) := by
  simp only [cubes, atVertex]
  rw [sum_comm]

theorem card_dirs (X : ℕ) : #(directions X) = 2 * X + 1 := by
  rw [directions, Int.card_Icc]
  omega

theorem measure (X : ℕ) : #(interval X) = X := by
  simp [interval]

theorem corr (X : ℕ) (z : ℕ → ℂ) (hz : ∀ i, X < i → z i = 0) :
    ‖∑ x ∈ interval X, z x‖ ^ 2 =
      ∑ h ∈ directions X, ∑ x ∈ interval X, (z (x + h.natAbs) * conj (z x)).re := by
  let s := interval X
  let D := directions X
  let E := {p ∈ D ×ˢ s | p.2 + p.1.natAbs ∈ s}
  have hw : ‖∑ x ∈ s, z x‖ ^ 2 = ∑ p ∈ s ×ˢ s, (z p.1 * conj (z p.2)).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
      ← Complex.mul_conj, map_sum, sum_mul, Complex.re_sum, sum_product]
    simp only [mul_sum, Complex.re_sum]
  have hu : ∑ p ∈ E, (z (p.2 + p.1.natAbs) * conj (z p.2)).re =
      ∑ h ∈ D, ∑ x ∈ s, (z (x + h.natAbs) * conj (z x)).re := by
    unfold E
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun h _ ↦ sum_congr rfl fun x hx ↦ ?_
    have hpos := (mem_Icc.mp hx).1
    split
    · rfl
    · rename_i hnot
      simp only [s, interval, mem_Icc] at hnot
      rw [hz _ (by omega)]
      simp
  rw [hw, ← hu]
  refine sum_bij' (fun p _ ↦ ((p.1 : ℤ) - p.2, min p.1 p.2))
    (fun p _ ↦ if p.1 < 0 then (p.2,p.2+p.1.natAbs) else (p.2+p.1.natAbs,p.2))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x,y⟩ h
    simp only [s,D,E,mem_product,mem_filter,interval,directions,mem_Icc] at *
    omega
  · rintro ⟨h,x⟩ hx
    simp only [s,D,E,mem_product,mem_filter,interval,directions,mem_Icc] at *
    split <;> omega
  · rintro ⟨x,y⟩ _
    dsimp
    split <;> simp only [Prod.mk.injEq] <;> omega
  · rintro ⟨h,x⟩ _
    dsimp
    split <;> simp only [Prod.mk.injEq] <;> omega
  · rintro ⟨x,y⟩ _
    dsimp
    by_cases h : x < y
    · rw [show min x y + ((x : ℤ) - y).natAbs = y by omega, min_eq_left h.le]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    · rw [show min x y + ((x : ℤ) - y).natAbs = x by omega, min_eq_right (by omega)]

open Polynomial

def diff (P : Polynomial ℝ) (h : ℤ) := taylor (h.natAbs : ℝ) P - P

theorem degree_diff {P : Polynomial ℝ} {d : ℕ} (hp : P.natDegree ≤ d + 1) (h : ℤ) :
    (diff P h).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [diff, coeff_sub]
  by_cases he : i = P.natDegree
  · rw [he, coeff_taylor_natDegree, leadingCoeff, sub_self]
  · have hl : P.natDegree < i := by omega
    rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor]),
      coeff_eq_zero_of_natDegree_lt hl, sub_self]

def wave (P : Polynomial ℝ) (x : ℕ) :=
  Complex.exp (P.eval (x : ℝ) * Complex.I)

def weighted (X : ℕ) (f : ℕ → ℝ) (P : Polynomial ℝ) :=
  ∑ x ∈ interval X, (f x : ℂ) * wave P x

theorem wave_diff (P : Polynomial ℝ) (x : ℕ) (h : ℤ) :
    wave P (x + h.natAbs) * conj (wave P x) = wave (diff P h) x := by
  simp only [wave, diff, eval_sub, taylor_eval, Nat.cast_add, Complex.ofReal_sub,
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  ring_nf

theorem squaring (X : ℕ) {f : ℕ → ℝ} (hf : ∀ i, X < i → f i = 0)
    (P : Polynomial ℝ) :
    ‖weighted X f P‖ ^ 2 =
      ∑ h ∈ directions X, (weighted X (faces h f) (diff P h)).re := by
  unfold weighted
  rw [corr _ _ (by intro i hi; simp [hf i hi])]
  refine sum_congr rfl fun h _ ↦ ?_
  rw [Complex.re_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [faces, Complex.ofReal_mul, ← wave_diff, map_mul, Complex.conj_ofReal]
  congr 1
  ring

end TruthMines.FourSquares
