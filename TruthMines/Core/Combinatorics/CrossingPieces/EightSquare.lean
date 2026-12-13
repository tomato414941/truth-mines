/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
Adapted from anthropics/formal-math (commit 6bb031d7) for TruthMines.Core.
-/
module

public import TruthMines.Core.Combinatorics.CrossingPieces.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.ModEq
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Degen-Graves eight-square crossing-piece family (`ρ = 11 / 12`)

Pure-Mathlib verification of the octonion eight-square sign rule (`signs : Signs`), the block identity
`R + C = 2[x = v][y = u]`, the row/column communication bounds (`lemPieces : LemPieces`), and the
packaged piece-family satisfiability certificate (`eightFamily_is : (eightFamily lam).Is rho c`
for all `1 ≤ lam` and `8 ≤ c`).

Adapted to Lean 4.35.0 under `TruthMines.Core.Combinatorics.CrossingPieces` from
`eth/proof/networks/Eight/{SecCrossing_Identity,SecCrossing_Blocks,SecCrossing_PiecesAC,App_Pieces}.lean`
in `anthropics/formal-math`, with a direct pure-Mathlib `FactorsLe` factorization proof replacing
the step-machine list-program factorization wrapper.
-/

@[expose] public section

namespace TruthMines.Core.Combinatorics.CrossingPieces.Eight

open Finset Polynomial

/-! ## XOR algebra on 3-bit blocks -/

private theorem block_ext {p q : Block} (h1 : p.1 = q.1) (h2 : p.2.1 = q.2.1)
    (h3 : p.2.2 = q.2.2) : p = q :=
  Prod.ext h1 (Prod.ext h2 h3)

private theorem bxor_bit1 (p q : Block) : (bxor p q).1 = (p.1 ^^ q.1) := rfl
private theorem bxor_bit2 (p q : Block) : (bxor p q).2.1 = (p.2.1 ^^ q.2.1) := rfl
private theorem bxor_bit3 (p q : Block) : (bxor p q).2.2 = (p.2.2 ^^ q.2.2) := rfl

private theorem bxor_comm (p q : Block) : bxor p q = bxor q p :=
  block_ext (Bool.xor_comm _ _) (Bool.xor_comm _ _) (Bool.xor_comm _ _)

private theorem bxor_assoc (p q r : Block) : bxor (bxor p q) r = bxor p (bxor q r) :=
  block_ext (Bool.xor_assoc _ _ _) (Bool.xor_assoc _ _ _) (Bool.xor_assoc _ _ _)

private theorem bxor_self (p : Block) : bxor p p = (false, false, false) :=
  block_ext (Bool.xor_self _) (Bool.xor_self _) (Bool.xor_self _)

private theorem bxor_zero (p : Block) : bxor p (false, false, false) = p :=
  block_ext (Bool.xor_false _) (Bool.xor_false _) (Bool.xor_false _)

private theorem bxor_bxor_cancel (p d : Block) : bxor (bxor p d) d = p := by
  rw [bxor_assoc, bxor_self, bxor_zero]

private theorem bxor_cancel_left (p q : Block) : bxor p (bxor p q) = q := by
  rw [← bxor_assoc, bxor_self, bxor_comm, bxor_zero]

/-! ## The octonion rule of signs -/

private theorem d_ne_zero {q q' : Block} (h : q ≠ q') : bxor q q' ≠ (false, false, false) :=
  fun h0 => h (by rw [← bxor_cancel_left q q', h0, bxor_zero])

private theorem d_eq {p q p' q' : Block} (h : bxor p q = bxor p' q') : bxor q q' = bxor p p' :=
  calc
    bxor q q' = bxor (bxor p (bxor p q)) q' := by rw [bxor_cancel_left]
    _ = bxor p (bxor (bxor p' q') q') := by rw [h, bxor_assoc]
    _ = bxor p p' := by rw [bxor_bxor_cancel]

private theorem p'_eq {p q p' q' : Block} (h : bxor p q = bxor p' q') :
    p' = bxor p (bxor q q') := by
  rw [d_eq h, bxor_cancel_left]

private theorem q'_eq (q q' : Block) : q' = bxor q (bxor q q') :=
  (bxor_cancel_left q q').symm

private theorem toNat_xor (a b : Bool) : (a ^^ b).toNat ≡ a.toNat + b.toNat [MOD 2] := by
  revert a b; decide

private theorem modEq_of_eq {a b : ℕ} (h : a = b) : a ≡ b [MOD 2] := h ▸ Nat.ModEq.rfl

private def lin1 (p : Block) : ℕ := p.1.toNat + p.2.1.toNat * p.2.2.toNat
private def lin2 (p : Block) : ℕ := p.1.toNat + p.2.1.toNat + p.1.toNat * p.2.2.toNat
private def lin3 (p : Block) : ℕ :=
  p.1.toNat + p.2.1.toNat + p.2.2.toNat + p.1.toNat * p.2.1.toNat

private theorem phi_linear (p q : Block) :
    phi p q = lin1 p * q.1.toNat + lin2 p * q.2.1.toNat + lin3 p * q.2.2.toNat := by
  unfold phi lin1 lin2 lin3; ring

private theorem mul_add_mul_xor (c : ℕ) (a b : Bool) :
    c * a.toNat + c * (a ^^ b).toNat ≡ c * b.toNat [MOD 2] := by
  have h : c * a.toNat + c * (a ^^ b).toNat ≡ c * a.toNat + c * (a.toNat + b.toNat) [MOD 2] :=
    ((toNat_xor a b).mul_left c).add_left _
  have e : c * a.toNat + c * (a.toNat + b.toNat) = 2 * (c * a.toNat) + c * b.toNat := by ring
  rw [e] at h
  unfold Nat.ModEq at *
  omega

private theorem phi_add_phi_bxor (p q d : Block) :
    phi p q + phi p (bxor q d) ≡ phi p d [MOD 2] := by
  have h1 := mul_add_mul_xor (lin1 p) q.1 d.1
  have h2 := mul_add_mul_xor (lin2 p) q.2.1 d.2.1
  have h3 := mul_add_mul_xor (lin3 p) q.2.2 d.2.2
  rw [phi_linear p q, phi_linear p (bxor q d), phi_linear p d, bxor_bit1, bxor_bit2, bxor_bit3]
  unfold Nat.ModEq at *
  omega

private theorem four_phi (p q d : Block) :
    phi p q + phi (bxor p d) (bxor q d) + phi p (bxor q d) + phi (bxor p d) q ≡
      phi p d + phi (bxor p d) d [MOD 2] := by
  have h1 := phi_add_phi_bxor p q d
  have h2 := phi_add_phi_bxor (bxor p d) q d
  unfold Nat.ModEq at *
  omega

private def phiQ (p q : Block) : ℕ :=
  p.1.toNat * q.1.toNat + p.1.toNat * q.2.1.toNat + p.1.toNat * q.2.2.toNat +
    p.2.1.toNat * q.2.1.toNat + p.2.1.toNat * q.2.2.toNat + p.2.2.toNat * q.2.2.toNat

private def phi1 (p q : Block) : ℕ := q.1.toNat * p.2.1.toNat * p.2.2.toNat
private def phi2 (p q : Block) : ℕ := p.1.toNat * q.2.1.toNat * p.2.2.toNat
private def phi3 (p q : Block) : ℕ := p.1.toNat * p.2.1.toNat * q.2.2.toNat

private theorem phi_parts (p q : Block) :
    phi p q = phiQ p q + phi1 p q + phi2 p q + phi3 p q := rfl

private def chg1 (p d : Block) : ℕ :=
  d.1.toNat * (p.2.1.toNat * d.2.2.toNat + d.2.1.toNat * p.2.2.toNat + d.2.1.toNat * d.2.2.toNat)
private def chg2 (p d : Block) : ℕ :=
  d.2.1.toNat * (p.1.toNat * d.2.2.toNat + d.1.toNat * p.2.2.toNat + d.1.toNat * d.2.2.toNat)
private def chg3 (p d : Block) : ℕ :=
  d.2.2.toNat * (p.1.toNat * d.2.1.toNat + d.1.toNat * p.2.1.toNat + d.1.toNat * d.2.1.toNat)

private theorem change_Q (p d : Block) : phiQ (bxor p d) d ≡ phiQ p d + phiQ d d [MOD 2] := by
  have h1 := toNat_xor p.1 d.1
  have h2 := toNat_xor p.2.1 d.2.1
  have h3 := toNat_xor p.2.2 d.2.2
  have h :=
    (((((h1.mul_right d.1.toNat).add (h1.mul_right d.2.1.toNat)).add
      (h1.mul_right d.2.2.toNat)).add (h2.mul_right d.2.1.toNat)).add
      (h2.mul_right d.2.2.toNat)).add (h3.mul_right d.2.2.toNat)
  refine Nat.ModEq.trans h (modEq_of_eq ?_)
  unfold phiQ; ring

private theorem change_1 (p d : Block) : phi1 (bxor p d) d ≡ phi1 p d + chg1 p d [MOD 2] := by
  refine Nat.ModEq.trans
    (((toNat_xor p.2.1 d.2.1).mul_left d.1.toNat).mul (toNat_xor p.2.2 d.2.2)) (modEq_of_eq ?_)
  unfold phi1 chg1; ring

private theorem change_2 (p d : Block) : phi2 (bxor p d) d ≡ phi2 p d + chg2 p d [MOD 2] := by
  refine Nat.ModEq.trans
    (((toNat_xor p.1 d.1).mul_right d.2.1.toNat).mul (toNat_xor p.2.2 d.2.2)) (modEq_of_eq ?_)
  unfold phi2 chg2; ring

private theorem change_3 (p d : Block) : phi3 (bxor p d) d ≡ phi3 p d + chg3 p d [MOD 2] := by
  refine Nat.ModEq.trans
    (((toNat_xor p.1 d.1).mul (toNat_xor p.2.1 d.2.1)).mul_right d.2.2.toNat) (modEq_of_eq ?_)
  unfold phi3 chg3; ring

private theorem three_changes (p d : Block) :
    chg1 p d + chg2 p d + chg3 p d =
      2 * (p.1.toNat * d.2.1.toNat * d.2.2.toNat + p.2.1.toNat * d.1.toNat * d.2.2.toNat +
        p.2.2.toNat * d.1.toNat * d.2.1.toNat) +
      3 * (d.1.toNat * d.2.1.toNat * d.2.2.toNat) := by
  unfold chg1 chg2 chg3; ring

private theorem phi_add_phi_shift (p d : Block) :
    phi p d + phi (bxor p d) d ≡ phiQ d d + chg1 p d + chg2 p d + chg3 p d [MOD 2] := by
  have h0 := change_Q p d
  have h1 := change_1 p d
  have h2 := change_2 p d
  have h3 := change_3 p d
  rw [phi_parts, phi_parts]
  unfold Nat.ModEq at *
  omega

private theorem toNat_mul_self (b : Bool) : b.toNat * b.toNat = b.toNat := by cases b <;> rfl

private theorem phiQ_self (d : Block) :
    phiQ d d =
      d.1.toNat + d.2.1.toNat + d.2.2.toNat + d.1.toNat * d.2.1.toNat +
        d.1.toNat * d.2.2.toNat + d.2.1.toNat * d.2.2.toNat := by
  unfold phiQ
  rw [toNat_mul_self d.1, toNat_mul_self d.2.1, toNat_mul_self d.2.2]
  ring

private theorem four_changes (p d : Block) :
    phiQ d d + chg1 p d + chg2 p d + chg3 p d ≡
      d.1.toNat + d.2.1.toNat + d.2.2.toNat + d.1.toNat * d.2.1.toNat +
        d.1.toNat * d.2.2.toNat + d.2.1.toNat * d.2.2.toNat +
        d.1.toNat * d.2.1.toNat * d.2.2.toNat [MOD 2] := by
  have h := three_changes p d
  rw [phiQ_self]
  unfold Nat.ModEq
  omega

private theorem seven_terms (d : Block) :
    d.1.toNat + d.2.1.toNat + d.2.2.toNat + d.1.toNat * d.2.1.toNat +
      d.1.toNat * d.2.2.toNat + d.2.1.toNat * d.2.2.toNat +
      d.1.toNat * d.2.1.toNat * d.2.2.toNat ≡
      1 + (1 + d.1.toNat) * (1 + d.2.1.toNat) * (1 + d.2.2.toNat) [MOD 2] := by
  have h : 1 + (1 + d.1.toNat) * (1 + d.2.1.toNat) * (1 + d.2.2.toNat) =
      2 + (d.1.toNat + d.2.1.toNat + d.2.2.toNat + d.1.toNat * d.2.1.toNat +
        d.1.toNat * d.2.2.toNat + d.2.1.toNat * d.2.2.toNat +
        d.1.toNat * d.2.1.toNat * d.2.2.toNat) := by ring
  rw [h]
  unfold Nat.ModEq
  omega

private theorem exists_bit {d : Block} (h : d ≠ (false, false, false)) :
    d.1 = true ∨ d.2.1 = true ∨ d.2.2 = true := by
  by_contra hn
  simp only [not_or, Bool.not_eq_true] at hn
  exact h (block_ext hn.1 hn.2.1 hn.2.2)

private theorem one_add_prod {d : Block} (h : d ≠ (false, false, false)) :
    1 + (1 + d.1.toNat) * (1 + d.2.1.toNat) * (1 + d.2.2.toNat) ≡ 1 [MOD 2] := by
  have e : ∃ n, (1 + d.1.toNat) * (1 + d.2.1.toNat) * (1 + d.2.2.toNat) = 2 * n := by
    rcases exists_bit h with h1 | h1 | h1
    · exact ⟨(1 + d.2.1.toNat) * (1 + d.2.2.toNat), by rw [h1, Bool.toNat_true]; ring⟩
    · exact ⟨(1 + d.1.toNat) * (1 + d.2.2.toNat), by rw [h1, Bool.toNat_true]; ring⟩
    · exact ⟨(1 + d.1.toNat) * (1 + d.2.1.toNat), by rw [h1, Bool.toNat_true]; ring⟩
  obtain ⟨n, hn⟩ := e
  rw [hn]
  unfold Nat.ModEq
  omega

private theorem four_phi_odd (p q : Block) {d : Block} (h : d ≠ (false, false, false)) :
    Odd (phi p q + phi (bxor p d) (bxor q d) + phi p (bxor q d) + phi (bxor p d) q) :=
  Nat.odd_iff.2 ((four_phi p q d).trans ((phi_add_phi_shift p d).trans
    ((four_changes p d).trans ((seven_terms d).trans (one_add_prod h)))))

private theorem neg_one_pow_add_neg_one_pow {m n : ℕ} (h : Odd (m + n)) :
    (-1 : ℤ) ^ m + (-1) ^ n = 0 := by
  rcases Nat.even_or_odd m with hm | hm
  · have hn : Odd n := by
      rcases Nat.even_or_odd n with hn | hn
      · exact absurd h (Nat.not_odd_iff_even.2 (hm.add hn))
      · exact hn
    rw [hm.neg_one_pow, hn.neg_one_pow]; norm_num
  · have hn : Even n := by
      rcases Nat.even_or_odd n with hn | hn
      · exact hn
      · exact absurd h (Nat.not_odd_iff_even.2 (hm.add_odd hn))
    rw [hm.neg_one_pow, hn.neg_one_pow]; norm_num

/-- **Degen-Graves eight-square sign identity**: for all 3-bit blocks `p, q, p', q'` with
`p ⊕ q = p' ⊕ q'` and `q ≠ q'`, `σ(p, q)σ(p', q') + σ(p, q')σ(p', q) = 0`. -/
theorem signs : Signs := by
  intro p q p' q' h hq
  have hodd := four_phi_odd p q (d_ne_zero hq)
  rw [← p'_eq h, ← q'_eq q q'] at hodd
  unfold sigma
  rw [← pow_add, ← pow_add]
  exact neg_one_pow_add_neg_one_pow (by rwa [← add_assoc])

/-! ## Block kernels `R` and `C` and the identity `R + C = 2[x = v][y = u]` -/

private theorem sigma_eq_or (p q : Block) : sigma p q = 1 ∨ sigma p q = -1 :=
  neg_one_pow_eq_or ℤ _

private theorem sigma_mul_self (p q : Block) : sigma p q * sigma p q = 1 := by
  rcases sigma_eq_or p q with h | h <;> rw [h] <;> norm_num

private theorem sigma_mul_eq_or (p q p' q' : Block) :
    sigma p q * sigma p' q' = 1 ∨ sigma p q * sigma p' q' = -1 := by
  rcases sigma_eq_or p q with h | h <;> rcases sigma_eq_or p' q' with h' | h' <;>
    rw [h, h'] <;> norm_num

private theorem bxor_eq_iff_zero (x y u v : Block) :
    bxor x y = bxor v u ↔ bxor (bxor x y) (bxor u v) = (false, false, false) := by
  obtain ⟨x1, x2, x3⟩ := x; obtain ⟨y1, y2, y3⟩ := y
  obtain ⟨u1, u2, u3⟩ := u; obtain ⟨v1, v2, v3⟩ := v
  have h : ∀ a b c d : Bool, (a ^^ b) = (d ^^ c) ↔ ((a ^^ b) ^^ (c ^^ d)) = false := by decide
  simp only [bxor, Prod.mk.injEq, h]

private theorem bxor_eq_iff_zero' (x y u v : Block) :
    bxor x u = bxor v y ↔ bxor (bxor x y) (bxor u v) = (false, false, false) := by
  obtain ⟨x1, x2, x3⟩ := x; obtain ⟨y1, y2, y3⟩ := y
  obtain ⟨u1, u2, u3⟩ := u; obtain ⟨v1, v2, v3⟩ := v
  have h : ∀ a b c d : Bool, (a ^^ c) = (d ^^ b) ↔ ((a ^^ b) ^^ (c ^^ d)) = false := by decide
  simp only [bxor, Prod.mk.injEq, h]

private theorem bxor_eq_swap (x y u v : Block) : bxor x y = bxor v u ↔ bxor x u = bxor v y :=
  (bxor_eq_iff_zero x y u v).trans (bxor_eq_iff_zero' x y u v).symm

private theorem bxor_right_cancel {x v y : Block} (h : bxor x y = bxor v y) : x = v := by
  obtain ⟨x1, x2, x3⟩ := x; obtain ⟨y1, y2, y3⟩ := y; obtain ⟨v1, v2, v3⟩ := v
  have hb : ∀ a b c : Bool, (a ^^ b) = (c ^^ b) → a = c := by decide
  simp only [bxor, Prod.mk.injEq] at h ⊢
  exact ⟨hb _ _ _ h.1, hb _ _ _ h.2.1, hb _ _ _ h.2.2⟩

private theorem sum_psi_mul (p q p' q' : Block) :
    ∑ k, psi k p q * psi k p' q' = if bxor p q = bxor p' q' then sigma p q * sigma p' q' else 0 := by
  rw [Finset.sum_eq_single (bxor p q)]
  · by_cases h : bxor p q = bxor p' q'
    · simp [psi, h]
    · simp [psi, h, Ne.symm h]
  · intro k _ hk
    simp [psi, Ne.symm hk]
  · simp

private theorem Rb_eq (x y u v : Block) :
    Rb x y u v = if bxor x y = bxor v u then sigma x y * sigma v u else 0 :=
  sum_psi_mul x y v u

private theorem Cb_eq (x y u v : Block) :
    Cb x y u v = if bxor x u = bxor v y then sigma x u * sigma v y else 0 :=
  sum_psi_mul x u v y

private theorem Cb_eq_Rb (x y u v : Block) : Cb x y u v = Rb x u y v := rfl

private theorem Rb_of_ne {x y u v : Block} (h : bxor x y ≠ bxor v u) : Rb x y u v = 0 := by
  simp [Rb_eq, h]

private theorem Cb_of_ne {x y u v : Block} (h : bxor x y ≠ bxor v u) : Cb x y u v = 0 := by
  have h' : bxor x u ≠ bxor v y := fun h' => h ((bxor_eq_swap x y u v).2 h')
  simp [Cb_eq, h']

private theorem not_cross_of_ne {x y u v : Block} (h : bxor x y ≠ bxor v u) :
    ¬(x = v ∧ y = u) := fun ⟨h1, h2⟩ => h (by rw [h1, h2])

private theorem Rb_diag (x y : Block) : Rb x y y x = 1 := by
  simp [Rb_eq, sigma_mul_self]

private theorem Cb_diag (x y : Block) : Cb x y y x = 1 := Rb_diag x y

private theorem Rb_of_eq {x y u v : Block} (h : bxor x y = bxor v u) :
    Rb x y u v = 1 ∨ Rb x y u v = -1 := by
  simp only [Rb_eq, h, ↓reduceIte]; exact sigma_mul_eq_or _ _ _ _

private theorem Rb_add_Cb_of_ne (hS : Signs) {x y u v : Block}
    (h : bxor x y = bxor v u) (hyu : y ≠ u) : Rb x y u v + Cb x y u v = 0 := by
  have h' : bxor x u = bxor v y := (bxor_eq_swap x y u v).1 h
  simp only [Rb_eq, Cb_eq, h, h', ↓reduceIte]
  exact hS x y v u h hyu

private theorem Rb_add_Cb (hS : Signs) (x y u v : Block) :
    Rb x y u v + Cb x y u v = 2 * if x = v ∧ y = u then 1 else 0 := by
  by_cases h : bxor x y = bxor v u
  · by_cases hyu : y = u
    · subst hyu
      obtain rfl : x = v := bxor_right_cancel h
      rw [Rb_diag, Cb_diag]; simp
    · have hnc : ¬(x = v ∧ y = u) := fun h' => hyu h'.2
      simp [Rb_add_Cb_of_ne hS h hyu, hnc]
  · simp [Rb_of_ne h, Cb_of_ne h, not_cross_of_ne h]

private theorem Rb_val (x y u v : Block) :
    Rb x y u v = -1 ∨ Rb x y u v = 0 ∨ Rb x y u v = 1 := by
  by_cases h : bxor x y = bxor v u
  · rcases Rb_of_eq h with h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  · exact Or.inr (Or.inl (Rb_of_ne h))

private theorem abs_Rb_le (x y u v : Block) : |Rb x y u v| ≤ 1 := by
  rcases Rb_val x y u v with h | h | h <;> rw [h] <;> norm_num

private theorem abs_Cb_le (x y u v : Block) : |Cb x y u v| ≤ 1 := abs_Rb_le x u y v

private theorem abs_psi_le (k p q : Block) : |psi k p q| ≤ 1 := by
  unfold psi
  split_ifs
  · rcases sigma_eq_or p q with h | h <;> rw [h] <;> norm_num
  · norm_num

/-! ## Polynomial expansion of `A_0, ..., A_t` and Lemma 2(a), (c) -/

private theorem natDegree_prod_linear_le (S : Finset ℕ) (r c : ℕ → ℤ) :
    (∏ s ∈ S, (C (r s) + X * C (c s))).natDegree ≤ #S := by
  refine (natDegree_prod_le S _).trans ?_
  have h : ∀ s ∈ S, (C (r s) + X * C (c s)).natDegree ≤ 1 := fun _ _ => by compute_degree
  simpa using sum_le_card_nsmul S _ 1 h

private theorem prod_linear_eq_sum (S : Finset ℕ) (r c : ℕ → ℤ) :
    ∏ s ∈ S, (C (r s) + X * C (c s)) =
      ∑ Q ∈ S.powerset, C (∏ s ∈ S, if s ∈ Q then c s else r s) * X ^ #Q := by
  simp_rw [add_comm (C (r _))]
  rw [Finset.prod_add]
  refine sum_congr rfl fun Q hQ => ?_
  have hQ' := mem_powerset.1 hQ
  rw [prod_ite, filter_mem_eq_inter, filter_notMem_eq_sdiff, inter_eq_right.2 hQ',
    prod_mul_distrib, prod_const, C_mul, map_prod, map_prod]
  ring

private theorem coeff_prod_linear (S : Finset ℕ) (r c : ℕ → ℤ) (i : ℕ) :
    (∏ s ∈ S, (C (r s) + X * C (c s))).coeff i =
      ∑ Q ∈ S.powersetCard i, ∏ s ∈ S, if s ∈ Q then c s else r s := by
  rw [prod_linear_eq_sum, finsetSum_coeff, powersetCard_eq_filter, sum_filter]
  refine sum_congr rfl fun Q _ => ?_
  rw [coeff_C_mul_X_pow]
  simp only [eq_comm]

private theorem natDegree_prodRC_le {lam : ℕ} (x y u v : Bits lam) :
    (prodRC x y u v).natDegree ≤ tOf lam := by
  simpa [prodRC] using natDegree_prod_linear_le (range (tOf lam))
    (fun s => Rb (blockAt x s) (blockAt y s) (blockAt u s) (blockAt v s))
    (fun s => Cb (blockAt x s) (blockAt y s) (blockAt u s) (blockAt v s))

private theorem A_eq_sum_subsets (lam i : ℕ) (x y u v : Bits lam) :
    A lam i x y u v = ∑ Q ∈ (range (tOf lam)).powersetCard i, ∏ s ∈ range (tOf lam),
      if s ∈ Q then Cb (blockAt x s) (blockAt y s) (blockAt u s) (blockAt v s)
      else Rb (blockAt x s) (blockAt y s) (blockAt u s) (blockAt v s) :=
  coeff_prod_linear (range (tOf lam))
    (fun s => Rb (blockAt x s) (blockAt y s) (blockAt u s) (blockAt v s))
    (fun s => Cb (blockAt x s) (blockAt y s) (blockAt u s) (blockAt v s)) i

private theorem three_mul_tOf_le (lam : ℕ) : 3 * tOf lam ≤ lam + 2 := by unfold tOf; omega

private theorem bitAt_of_lt {lam : ℕ} (x : Bits lam) (j : Fin lam) : bitAt x j = x j := by
  simp [bitAt]

private theorem forall_blockAt_eq_iff {lam : ℕ} (x v : Bits lam) :
    (∀ s ∈ range (tOf lam), blockAt x s = blockAt v s) ↔ x = v := by
  constructor
  · intro h
    funext j
    have hs : j.val / 3 ∈ range (tOf lam) := by
      have := j.isLt
      rw [mem_range]; unfold tOf; omega
    have hb := h _ hs
    simp only [blockAt, Prod.mk.injEq] at hb
    rw [← bitAt_of_lt x j, ← bitAt_of_lt v j]
    have h3 : j.val = 3 * (j.val / 3) ∨ j.val = 3 * (j.val / 3) + 1 ∨
        j.val = 3 * (j.val / 3) + 2 := by omega
    rcases h3 with h3 | h3 | h3 <;> rw [h3]
    · exact hb.1
    · exact hb.2.1
    · exact hb.2.2
  · rintro rfl _ _
    rfl

private theorem prod_cross_blocks {lam : ℕ} (x y u v : Bits lam) :
    ∏ s ∈ range (tOf lam),
      (if blockAt x s = blockAt v s ∧ blockAt y s = blockAt u s then (1 : ℤ) else 0) =
      cross x y u v := by
  rw [prod_ite_zero, prod_const_one, cross]
  refine if_congr ?_ rfl rfl
  rw [← forall_blockAt_eq_iff x v, ← forall_blockAt_eq_iff y u]
  exact ⟨fun h => ⟨fun s hs => (h s hs).1, fun s hs => (h s hs).2⟩,
    fun h s hs => ⟨h.1 s hs, h.2 s hs⟩⟩

private theorem sum_A_eq_prod {lam : ℕ} (x y u v : Bits lam) :
    ∑ i ∈ range (tOf lam + 1), A lam i x y u v =
      ∏ s ∈ range (tOf lam),
        (Rb (blockAt x s) (blockAt y s) (blockAt u s) (blockAt v s) +
          Cb (blockAt x s) (blockAt y s) (blockAt u s) (blockAt v s)) := by
  have h := eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_prodRC_le x y u v)) (1 : ℤ)
  simp only [one_pow, mul_one] at h
  rw [show ∑ i ∈ range (tOf lam + 1), A lam i x y u v =
    ∑ i ∈ range (tOf lam + 1), (prodRC x y u v).coeff i from rfl, ← h, prodRC, eval_prod]
  simp

private theorem a_sum (hS : Signs) : ∀ lam : ℕ, 1 ≤ lam → ∀ x y u v : Bits lam,
    ∑ i ∈ range (tOf lam + 1), A lam i x y u v = 2 ^ tOf lam * cross x y u v := by
  intro lam _ x y u v
  rw [sum_A_eq_prod]
  simp_rw [Rb_add_Cb hS]
  rw [prod_mul_distrib, prod_const, card_range, prod_cross_blocks]

private theorem abs_prod_le_one : ∀ (n : ℕ) (g : ℕ → ℤ),
    (∀ s < n, |g s| ≤ 1) → |∏ s ∈ range n, g s| ≤ 1
  | 0, _, _ => by simp
  | n + 1, g, hg => by
      rw [Finset.prod_range_succ, abs_mul]
      have h1 := abs_prod_le_one n g (fun s hs => hg s (Nat.lt_succ_of_lt hs))
      have h2 := hg n (Nat.lt_succ_self n)
      nlinarith [abs_nonneg (∏ s ∈ range n, g s), abs_nonneg (g n)]

private theorem abs_A_le_choose (lam i : ℕ) (x y u v : Bits lam) :
    |A lam i x y u v| ≤ ((tOf lam).choose i : ℤ) := by
  rw [A_eq_sum_subsets]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ Q ∈ (range (tOf lam)).powersetCard i,
      |∏ s ∈ range (tOf lam),
        if s ∈ Q then Cb (blockAt x s) (blockAt y s) (blockAt u s) (blockAt v s)
        else Rb (blockAt x s) (blockAt y s) (blockAt u s) (blockAt v s)| ≤ 1 := by
    intro Q _
    refine abs_prod_le_one (tOf lam) _ fun s _ => ?_
    split_ifs
    · exact abs_Cb_le _ _ _ _
    · exact abs_Rb_le _ _ _ _
  simpa using sum_le_card_nsmul _ _ 1 h

private theorem a_abs : ∀ lam i : ℕ, 1 ≤ lam → i ≤ tOf lam → ∀ x y u v : Bits lam,
    |A lam i x y u v| ≤ 2 ^ tOf lam := by
  intro lam i _ _ x y u v
  refine (abs_A_le_choose lam i x y u v).trans ?_
  exact_mod_cast Nat.choose_le_two_pow (tOf lam) i

private theorem c_row : ∀ lam i : ℕ, 1 ≤ lam → i ≤ tOf lam → crow lam i ≤ 2 * lam :=
  fun _ _ _ _ => min_le_left _ _

private theorem c_col : ∀ lam i : ℕ, 1 ≤ lam → i ≤ tOf lam → ccol lam i ≤ 2 * lam :=
  fun _ _ _ _ => min_le_left _ _

private theorem crow_add_ccol_le {lam i : ℕ} (hi : i ≤ tOf lam) :
    crow lam i + ccol lam i ≤ 11 * tOf lam := by
  have h1 : crow lam i ≤ 4 * tOf lam + 3 * i := min_le_right _ _
  have h2 : ccol lam i ≤ 7 * tOf lam - 3 * i := min_le_right _ _
  omega

private theorem eleven_tOf_le (lam : ℕ) :
    (11 * tOf lam : ℝ) ≤ 11 * lam / 3 + 8 ∧
      (11 * lam / 3 + 8 : ℝ) = 4 * rho * lam + 8 := by
  have h : (3 * tOf lam : ℝ) ≤ lam + 2 := by exact_mod_cast three_mul_tOf_le lam
  constructor
  · linarith
  · unfold rho; ring

private theorem c_sum : ∀ lam i : ℕ, 1 ≤ lam → i ≤ tOf lam →
    ((crow lam i + ccol lam i : ℕ) : ℝ) ≤ 4 * rho * lam + 8 := by
  intro lam i _ hi
  have h1 : ((crow lam i + ccol lam i : ℕ) : ℝ) ≤ 11 * tOf lam :=
    by exact_mod_cast crow_add_ccol_le hi
  have h2 := eleven_tOf_le lam
  linarith [h2.1, h2.2]

/-! ## Pure-Mathlib `FactorsLe` closure for Lemma 2(b) -/

private def bitsAddEquiv (m n : ℕ) : Bits m × Bits n ≃ Bits (m + n) :=
  (Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) Bool).symm.trans
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool))

private def blockEquivBits3 : Block ≃ Bits 3 where
  toFun b i := match i with
    | ⟨0, _⟩ => b.1
    | ⟨1, _⟩ => b.2.1
    | ⟨2, _⟩ => b.2.2
  invFun f := (f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩)
  left_inv b := by rcases b with ⟨b1, b2, b3⟩; rfl
  right_inv f := by
    funext ⟨i, hi⟩
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl

private theorem factorsLe_of_equiv {X X' α : Type*} [Fintype α] {F : X → X' → ℤ} {c : ℕ} {b : ℤ}
    (e : α ≃ Bits c) (g : X → α → ℤ) (g' : X' → α → ℤ)
    (hsum : ∀ z z', F z z' = ∑ a : α, g z a * g' z' a)
    (hg : ∀ z a, |g z a| ≤ b) (hg' : ∀ z' a, |g' z' a| ≤ b) :
    FactorsLe F c b := by
  refine ⟨fun z θ => g z (e.symm θ), fun z' θ => g' z' (e.symm θ), ?_, ?_, ?_⟩
  · intro z z'
    rw [hsum z z']
    exact (Equiv.sum_comp e.symm (fun a => g z a * g' z' a)).symm
  · exact fun z θ => hg z (e.symm θ)
  · exact fun z' θ => hg' z' (e.symm θ)

private theorem factorsLe_mono {X X' : Type*} {F : X → X' → ℤ} {c₁ c₂ : ℕ} {b₁ b₂ : ℤ}
    (hF : FactorsLe F c₁ b₁) (hc : c₁ ≤ c₂) (hb : b₁ ≤ b₂) (hb0 : 0 ≤ b₂) :
    FactorsLe F c₂ b₂ := by
  rcases hF with ⟨f, f', hsum, hf, hf'⟩
  let e : Bits c₁ × Bits (c₂ - c₁) ≃ Bits c₂ :=
    (bitsAddEquiv c₁ (c₂ - c₁)).trans (by rw [Nat.add_sub_of_le hc])
  refine factorsLe_of_equiv e
    (fun z p => if p.2 = fun _ => false then f z p.1 else 0)
    (fun z' p => if p.2 = fun _ => false then f' z' p.1 else 0) ?_ ?_ ?_
  · intro z z'
    rw [Fintype.sum_prod_type]
    have hinner : ∀ θ : Bits c₁,
        (∑ η : Bits (c₂ - c₁),
          (if η = (fun _ => false) then f z θ else 0) *
            (if η = (fun _ => false) then f' z' θ else 0)) = f z θ * f' z' θ := by
      intro θ
      rw [Finset.sum_eq_single (fun _ => false)]
      · simp
      · intro η _ hη; simp [hη]
      · simp
    simp_rw [hinner]
    exact hsum z z'
  · intro z p; split_ifs
    · exact (hf z p.1).trans hb
    · simpa
  · intro z' p; split_ifs
    · exact (hf' z' p.1).trans hb
    · simpa

private theorem factorsLe_const_zero {X X' : Type*} (b : ℤ) (hb : 0 ≤ b) :
    FactorsLe (fun (_ : X) (_ : X') => (0 : ℤ)) 0 b :=
  ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => by simp, fun _ _ => by simpa, fun _ _ => by simpa⟩

private theorem factorsLe_const_one {X X' : Type*} :
    FactorsLe (fun (_ : X) (_ : X') => (1 : ℤ)) 0 1 := by
  refine ⟨fun _ _ => 1, fun _ _ => 1, ?_, fun _ _ => by norm_num, fun _ _ => by norm_num⟩
  intro _ _
  have hcard : Fintype.card (Bits 0) = 1 := by simp [Bits]
  rw [Finset.sum_const, Finset.card_univ, hcard]
  simp

private theorem factorsLe_mul {X X' : Type*} {F₁ F₂ : X → X' → ℤ} {c₁ c₂ : ℕ}
    (h₁ : FactorsLe F₁ c₁ 1) (h₂ : FactorsLe F₂ c₂ 1) :
    FactorsLe (fun z z' => F₁ z z' * F₂ z z') (c₁ + c₂) 1 := by
  rcases h₁ with ⟨f₁, f₁', hs₁, hf₁, hf₁'⟩
  rcases h₂ with ⟨f₂, f₂', hs₂, hf₂, hf₂'⟩
  refine factorsLe_of_equiv (bitsAddEquiv c₁ c₂)
    (fun z p => f₁ z p.1 * f₂ z p.2) (fun z' p => f₁' z' p.1 * f₂' z' p.2) ?_ ?_ ?_
  · intro z z'
    rw [hs₁ z z', hs₂ z z', Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  · intro z p; rw [abs_mul]
    nlinarith [abs_nonneg (f₁ z p.1), abs_nonneg (f₂ z p.2), hf₁ z p.1, hf₂ z p.2]
  · intro z' p; rw [abs_mul]
    nlinarith [abs_nonneg (f₁' z' p.1), abs_nonneg (f₂' z' p.2), hf₁' z' p.1, hf₂' z' p.2]

private theorem factorsLe_prod_range {X X' : Type*} :
    ∀ (n : ℕ) (G : ℕ → X → X' → ℤ) (cap : ℕ → ℕ),
      (∀ s < n, FactorsLe (G s) (cap s) 1) →
      FactorsLe (fun z z' => ∏ s ∈ range n, G s z z') (∑ s ∈ range n, cap s) 1
  | 0, _, _, _ => by simpa using (factorsLe_const_one (X := X) (X' := X'))
  | n + 1, G, cap, hG => by
      have ih := factorsLe_prod_range n G cap (fun s hs => hG s (Nat.lt_succ_of_lt hs))
      have hn := hG n (Nat.lt_succ_self n)
      simpa [Finset.prod_range_succ, Finset.sum_range_succ] using factorsLe_mul ih hn

private def setOfBits {t : ℕ} (β : Bits t) : Finset ℕ :=
  ((Finset.univ : Finset (Fin t)).filter (fun j => β j = true)).map ⟨Fin.val, Fin.val_injective⟩

private def bitsOfSet (t : ℕ) (Q : Finset ℕ) : Bits t :=
  fun j => decide (j.val ∈ Q)

private theorem setOfBits_bitsOfSet {t : ℕ} {Q : Finset ℕ} (hQ : Q ⊆ range t) :
    setOfBits (bitsOfSet t Q) = Q := by
  ext x
  simp only [setOfBits, bitsOfSet, mem_map, mem_filter, mem_univ, true_and,
    Function.Embedding.coeFn_mk, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact hj
  · intro hx
    have hxt : x < t := mem_range.1 (hQ hx)
    exact ⟨⟨x, hxt⟩, hx, rfl⟩

private theorem bitsOfSet_setOfBits {t : ℕ} (β : Bits t) :
    bitsOfSet t (setOfBits β) = β := by
  funext j
  simp only [bitsOfSet, setOfBits, mem_map, mem_filter, mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  cases hβ : β j
  · simp only [decide_eq_false_iff_not, not_exists, not_and]
    intro i hi hij
    have : i = j := Fin.ext hij
    subst this; simp [hβ] at hi
  · simp only [decide_eq_true_eq]
    exact ⟨j, hβ, rfl⟩

private theorem factorsLe_sum_subpowerset {X X' : Type*} (t c : ℕ) (S : Finset (Finset ℕ))
    (hS : S ⊆ (range t).powerset) (G : Finset ℕ → X → X' → ℤ)
    (hG : ∀ Q ∈ S, FactorsLe (G Q) c 1) :
    FactorsLe (fun z z' => ∑ Q ∈ S, G Q z z') (t + c) 1 := by
  classical
  have hchoice : ∀ Q : Finset ℕ, ∃ (f : X → Bits c → ℤ) (f' : X' → Bits c → ℤ),
      (Q ∈ S → (∀ z z', G Q z z' = ∑ η, f z η * f' z' η) ∧
        (∀ z η, |f z η| ≤ 1) ∧ ∀ z' η, |f' z' η| ≤ 1) := by
    intro Q
    by_cases hQ : Q ∈ S
    · rcases hG Q hQ with ⟨f, f', hs, hf, hf'⟩
      exact ⟨f, f', fun _ => ⟨hs, hf, hf'⟩⟩
    · exact ⟨fun _ _ => 0, fun _ _ => 0, fun h => absurd h hQ⟩
  choose fQ fQ' hfQ using hchoice
  refine factorsLe_of_equiv (bitsAddEquiv t c)
    (fun z p => if setOfBits p.1 ∈ S then fQ (setOfBits p.1) z p.2 else 0)
    (fun z' p => if setOfBits p.1 ∈ S then fQ' (setOfBits p.1) z' p.2 else 0) ?_ ?_ ?_
  · intro z z'
    rw [Fintype.sum_prod_type]
    have hinner : ∀ β : Bits t,
        (∑ η : Bits c,
          (if setOfBits β ∈ S then fQ (setOfBits β) z η else 0) *
            (if setOfBits β ∈ S then fQ' (setOfBits β) z' η else 0)) =
          if setOfBits β ∈ S then G (setOfBits β) z z' else 0 := by
      intro β
      by_cases hβ : setOfBits β ∈ S
      · simp only [hβ, ↓reduceIte]
        exact ((hfQ (setOfBits β) hβ).1 z z').symm
      · simp [hβ]
    simp_rw [hinner]
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_nbij setOfBits ?_ ?_ ?_ ?_
    · intro β hβ; exact (Finset.mem_filter.1 hβ).2
    · intro β₁ _ β₂ _ h
      have := congrArg (bitsOfSet t) h
      rwa [bitsOfSet_setOfBits, bitsOfSet_setOfBits] at this
    · intro Q hQ
      have hsub : Q ⊆ range t := Finset.mem_powerset.1 (hS hQ)
      refine ⟨bitsOfSet t Q, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, setOfBits_bitsOfSet hsub⟩
      rwa [setOfBits_bitsOfSet hsub]
    · intro _ _; rfl
  · intro z p; split_ifs with h
    · exact (hfQ _ h).2.1 z p.2
    · norm_num
  · intro z' p; split_ifs with h
    · exact (hfQ _ h).2.2 z' p.2
    · norm_num

private theorem factorsLe_Rb_direct {X X' : Type*} (ax bx : X → Block) (ax' bx' : X' → Block) :
    FactorsLe (fun z z' => Rb (ax z) (bx z) (ax' z') (bx' z')) 3 1 :=
  factorsLe_of_equiv blockEquivBits3
    (fun z k => psi k (ax z) (bx z))
    (fun z' k => psi k (bx' z') (ax' z'))
    (fun _ _ => rfl)
    (fun z k => abs_psi_le k (ax z) (bx z))
    (fun z' k => abs_psi_le k (bx' z') (ax' z'))

private theorem factorsLe_block_wide {X X' : Type*} (K : Block → Block → X' → ℤ)
    (hK : ∀ b₁ b₂ z', |K b₁ b₂ z'| ≤ 1) (ax bx : X → Block) :
    FactorsLe (fun z z' => K (ax z) (bx z) z') 6 1 := by
  let e : Block × Block ≃ Bits 6 :=
    (Equiv.prodCongr blockEquivBits3 blockEquivBits3).trans (bitsAddEquiv 3 3)
  refine factorsLe_of_equiv e
    (fun z p => if (ax z, bx z) = p then 1 else 0)
    (fun z' p => K p.1 p.2 z') ?_ ?_ ?_
  · intro z z'
    rw [Finset.sum_eq_single (ax z, bx z)]
    · simp
    · intro p _ hp; simp [Ne.symm hp]
    · simp
  · intro _ _; split_ifs <;> norm_num
  · intro z' p; exact hK p.1 p.2 z'

private theorem factorsLe_trivial_two_lam {lam : ℕ}
    (F : Bits lam × Bits lam → Bits lam × Bits lam → ℤ) {b : ℤ}
    (hb1 : 1 ≤ b) (hF : ∀ p q, |F p q| ≤ b) :
    FactorsLe F (2 * lam) b := by
  let e : Bits lam × Bits lam ≃ Bits (2 * lam) :=
    (bitsAddEquiv lam lam).trans (by rw [Nat.two_mul])
  refine factorsLe_of_equiv e
    (fun p q => if p = q then 1 else 0)
    (fun q p => F p q) ?_ ?_ ?_
  · intro p q
    rw [Finset.sum_eq_single p]
    · simp
    · intro p' _ hp'; simp [Ne.symm hp']
    · simp
  · intro _ _; split_ifs
    · simpa using hb1
    · rw [abs_zero]; linarith
  · intro q p; exact hF p q

private theorem sum_ite_powersetCard_row {t i : ℕ} {Q : Finset ℕ}
    (hQ : Q ∈ (range t).powersetCard i) :
    (∑ s ∈ range t, if s ∈ Q then 6 else 3) = 3 * t + 3 * i := by
  rcases Finset.mem_powersetCard.1 hQ with ⟨hsub, hcard⟩
  rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub,
    Finset.filter_notMem_eq_sdiff, Finset.sum_const, Finset.sum_const,
    Finset.card_sdiff_of_subset hsub, Finset.card_range, hcard]
  simp only [smul_eq_mul]
  have hi : i ≤ t := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_range, hcard] at this
  omega

private theorem sum_ite_powersetCard_col {t i : ℕ} (hi : i ≤ t) {Q : Finset ℕ}
    (hQ : Q ∈ (range t).powersetCard i) :
    (∑ s ∈ range t, if s ∈ Q then 3 else 6) = 6 * t - 3 * i := by
  rcases Finset.mem_powersetCard.1 hQ with ⟨hsub, hcard⟩
  rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub,
    Finset.filter_notMem_eq_sdiff, Finset.sum_const, Finset.sum_const,
    Finset.card_sdiff_of_subset hsub, Finset.card_range, hcard]
  simp only [smul_eq_mul]
  omega

private theorem factorsLe_ite_row {lam : ℕ} (Q : Finset ℕ) (s : ℕ) :
    FactorsLe (fun p q : Bits lam × Bits lam =>
      if s ∈ Q then Cb (blockAt p.1 s) (blockAt p.2 s) (blockAt q.1 s) (blockAt q.2 s)
      else Rb (blockAt p.1 s) (blockAt p.2 s) (blockAt q.1 s) (blockAt q.2 s))
      (if s ∈ Q then 6 else 3) 1 := by
  by_cases hs : s ∈ Q
  · convert factorsLe_block_wide (fun b₁ b₂ (q : Bits lam × Bits lam) =>
        Cb b₁ b₂ (blockAt q.1 s) (blockAt q.2 s))
      (fun b₁ b₂ q => abs_Cb_le b₁ b₂ _ _)
      (fun (p : Bits lam × Bits lam) => blockAt p.1 s)
      (fun (p : Bits lam × Bits lam) => blockAt p.2 s) using 1
    · funext p q; simp [hs]
    · simp [hs]
  · convert factorsLe_Rb_direct (fun (p : Bits lam × Bits lam) => blockAt p.1 s)
        (fun (p : Bits lam × Bits lam) => blockAt p.2 s)
        (fun (q : Bits lam × Bits lam) => blockAt q.1 s)
        (fun (q : Bits lam × Bits lam) => blockAt q.2 s) using 1
    · funext p q; simp [hs]
    · simp [hs]

private theorem factorsLe_ite_col {lam : ℕ} (Q : Finset ℕ) (s : ℕ) :
    FactorsLe (fun p q : Bits lam × Bits lam =>
      if s ∈ Q then Rb (blockAt p.1 s) (blockAt p.2 s) (blockAt q.1 s) (blockAt q.2 s)
      else Cb (blockAt p.1 s) (blockAt p.2 s) (blockAt q.1 s) (blockAt q.2 s))
      (if s ∈ Q then 3 else 6) 1 := by
  by_cases hs : s ∈ Q
  · convert factorsLe_Rb_direct (fun (p : Bits lam × Bits lam) => blockAt p.1 s)
        (fun (p : Bits lam × Bits lam) => blockAt p.2 s)
        (fun (q : Bits lam × Bits lam) => blockAt q.1 s)
        (fun (q : Bits lam × Bits lam) => blockAt q.2 s) using 1
    · funext p q; simp [hs]
    · simp [hs]
  · convert factorsLe_block_wide (fun b₁ b₂ (q : Bits lam × Bits lam) =>
        Cb b₁ b₂ (blockAt q.1 s) (blockAt q.2 s))
      (fun b₁ b₂ q => abs_Cb_le b₁ b₂ _ _)
      (fun (p : Bits lam × Bits lam) => blockAt p.1 s)
      (fun (p : Bits lam × Bits lam) => blockAt p.2 s) using 1
    · funext p q; simp [hs]
    · simp [hs]

private theorem b_row : ∀ lam i : ℕ, 1 ≤ lam → i ≤ tOf lam →
    FactorsLe (rowwise (A lam i)) (crow lam i) (2 ^ tOf lam) := by
  intro lam i hlam hi
  have hb1 : (1 : ℤ) ≤ 2 ^ tOf lam := one_le_pow₀ (by norm_num)
  by_cases hle : 2 * lam ≤ 4 * tOf lam + 3 * i
  · have hcrow : crow lam i = 2 * lam := Nat.min_eq_left hle
    rw [hcrow]
    exact factorsLe_trivial_two_lam _ hb1 (fun p q => a_abs lam i hlam hi p.1 p.2 q.1 q.2)
  · have hcrow : crow lam i = 4 * tOf lam + 3 * i := Nat.min_eq_right (Nat.le_of_not_le hle)
    rw [hcrow]
    have hsub : (range (tOf lam)).powersetCard i ⊆ (range (tOf lam)).powerset :=
      fun _ hQ => Finset.mem_powerset.2 (Finset.mem_powersetCard.1 hQ).1
    let rowTerm (Q : Finset ℕ) (p q : Bits lam × Bits lam) : ℤ :=
      ∏ s ∈ range (tOf lam),
        if s ∈ Q then Cb (blockAt p.1 s) (blockAt p.2 s) (blockAt q.1 s) (blockAt q.2 s)
        else Rb (blockAt p.1 s) (blockAt p.2 s) (blockAt q.1 s) (blockAt q.2 s)
    have hQ_fac : ∀ Q ∈ (range (tOf lam)).powersetCard i,
        FactorsLe (rowTerm Q) (3 * tOf lam + 3 * i) 1 := by
      intro Q hQ
      have hprod : FactorsLe (rowTerm Q) (∑ s ∈ range (tOf lam), if s ∈ Q then 6 else 3) 1 :=
        factorsLe_prod_range (tOf lam) _ (fun s => if s ∈ Q then 6 else 3)
          (fun s _ => factorsLe_ite_row Q s)
      rwa [sum_ite_powersetCard_row hQ] at hprod
    have hsumF : FactorsLe (rowwise (A lam i)) (tOf lam + (3 * tOf lam + 3 * i)) 1 := by
      have heq : rowwise (A lam i) = fun p q =>
          ∑ Q ∈ (range (tOf lam)).powersetCard i, rowTerm Q p q := by
        funext p q; exact A_eq_sum_subsets lam i p.1 p.2 q.1 q.2
      rw [heq]
      exact factorsLe_sum_subpowerset (tOf lam) (3 * tOf lam + 3 * i) _ hsub rowTerm hQ_fac
    exact factorsLe_mono hsumF (by omega) hb1 (by positivity)

private theorem b_col : ∀ lam i : ℕ, 1 ≤ lam → i ≤ tOf lam →
    FactorsLe (colwise (A lam i)) (ccol lam i) (2 ^ tOf lam) := by
  intro lam i hlam hi
  have hb1 : (1 : ℤ) ≤ 2 ^ tOf lam := one_le_pow₀ (by norm_num)
  by_cases hle : 2 * lam ≤ 7 * tOf lam - 3 * i
  · have hccol : ccol lam i = 2 * lam := Nat.min_eq_left hle
    rw [hccol]
    exact factorsLe_trivial_two_lam _ hb1 (fun p q => a_abs lam i hlam hi p.1 q.1 p.2 q.2)
  · have hccol : ccol lam i = 7 * tOf lam - 3 * i := Nat.min_eq_right (Nat.le_of_not_le hle)
    rw [hccol]
    have hsub : (range (tOf lam)).powersetCard i ⊆ (range (tOf lam)).powerset :=
      fun _ hQ => Finset.mem_powerset.2 (Finset.mem_powersetCard.1 hQ).1
    let colTerm (Q : Finset ℕ) (p q : Bits lam × Bits lam) : ℤ :=
      ∏ s ∈ range (tOf lam),
        if s ∈ Q then Rb (blockAt p.1 s) (blockAt p.2 s) (blockAt q.1 s) (blockAt q.2 s)
        else Cb (blockAt p.1 s) (blockAt p.2 s) (blockAt q.1 s) (blockAt q.2 s)
    have hQ_fac : ∀ Q ∈ (range (tOf lam)).powersetCard i,
        FactorsLe (colTerm Q) (6 * tOf lam - 3 * i) 1 := by
      intro Q hQ
      have hprod : FactorsLe (colTerm Q) (∑ s ∈ range (tOf lam), if s ∈ Q then 3 else 6) 1 :=
        factorsLe_prod_range (tOf lam) _ (fun s => if s ∈ Q then 3 else 6)
          (fun s _ => factorsLe_ite_col Q s)
      rwa [sum_ite_powersetCard_col hi hQ] at hprod
    have hsumF : FactorsLe (colwise (A lam i)) (tOf lam + (6 * tOf lam - 3 * i)) 1 := by
      have heq : colwise (A lam i) = fun p q =>
          ∑ Q ∈ (range (tOf lam)).powersetCard i, colTerm Q p q := by
        funext p q
        simpa [colwise, Cb_eq_Rb, colTerm] using A_eq_sum_subsets lam i p.1 q.1 p.2 q.2
      rw [heq]
      exact factorsLe_sum_subpowerset (tOf lam) (6 * tOf lam - 3 * i) _ hsub colTerm hQ_fac
    exact factorsLe_mono hsumF (by omega) hb1 (by positivity)

/-- **Lemma 2 (`ρ = 11 / 12`)**: full pure-Mathlib proof of the eight-square crossing-piece
decomposition. -/
theorem lemPieces : LemPieces :=
  ⟨a_sum signs, a_abs, b_row, b_col, c_row, c_col, fun _ _ _ hi => crow_add_ccol_le hi, c_sum⟩

/-! ## Arithmetic bounds and `Family.Is` certificate -/

private theorem tOf_le {lam : ℕ} (hl : 1 ≤ lam) : tOf lam ≤ lam := by
  unfold tOf; omega

private theorem two_mul_le_pow (lam : ℕ) {c : ℕ} (hc : 1 ≤ c) : 2 * lam ≤ (2 * lam) ^ c :=
  Nat.le_self_pow (by omega) _

private theorem two_pow_tOf_lt {lam c : ℕ} (hl : 1 ≤ lam) (hc : 1 ≤ c) :
    (2 : ℤ) ^ tOf lam < 2 ^ (2 * lam) ^ c := by
  have h1 := tOf_le hl
  have h2 := two_mul_le_pow lam hc
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

private theorem one_le_logb {lam : ℕ} (hl : 1 ≤ lam) : (1 : ℝ) ≤ Real.logb 2 (2 * lam) := by
  have h : (1 : ℝ) ≤ lam := by exact_mod_cast hl
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
  linarith

private theorem factorsThrough_of_factorsLe {X X' : Type*} {F : X → X' → ℤ} {c : ℕ} {b₁ b₂ : ℤ}
    (hF : FactorsLe F c b₁) (hb : b₁ < b₂) : FactorsThrough F c b₂ := by
  rcases hF with ⟨f, f', hs, hf, hf'⟩
  exact ⟨f, f', hs, fun z θ => (hf z θ).trans_lt hb, fun z' θ => (hf' z' θ).trans_lt hb⟩

/-- **Unconditional satisfiability of `CrossingPieces.Family.Is`**: for every string length
`1 ≤ lam` and every `8 ≤ c`, the octonion eight-square family `eightFamily lam` satisfies
`Family.Is rho c` (`rho = 11 / 12`). -/
theorem eightFamily_is {lam c : ℕ} (hlam : 1 ≤ lam) (hc : 8 ≤ c) :
    (eightFamily lam).Is rho c := by
  have hc1 : 1 ≤ c := by omega
  have hpow : (2 : ℤ) ^ tOf lam < 2 ^ (2 * lam) ^ c := two_pow_tOf_lt hlam hc1
  refine
    { d_pos := one_le_pow₀ (by norm_num)
      sum_eq := ?_
      row := ?_
      col := ?_
      caps := ?_
      card_I := ?_
      abs_d := hpow
      abs_I := ?_
      abs_A := ?_ }
  · intro x y u v
    simp only [eightFamily]
    rw [Finset.sum_image (fun _ _ _ _ h => Nat.cast_injective h)]
    have hcongr : ∑ i ∈ range (tOf lam + 1),
        (if (0 : ℤ) ≤ (i : ℤ) then A lam (i : ℤ).toNat else fun _ _ _ _ => 0) x y u v =
        ∑ i ∈ range (tOf lam + 1), A lam i x y u v := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    rw [hcongr]
    exact lemPieces.a_sum lam hlam x y u v
  · intro z hz
    rcases Finset.mem_image.1 hz with ⟨i, hi, rfl⟩
    have hi_le : i ≤ tOf lam := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    simpa [eightFamily] using factorsThrough_of_factorsLe (lemPieces.b_row lam i hlam hi_le) hpow
  · intro z hz
    rcases Finset.mem_image.1 hz with ⟨i, hi, rfl⟩
    have hi_le : i ≤ tOf lam := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    simpa [eightFamily] using factorsThrough_of_factorsLe (lemPieces.b_col lam i hlam hi_le) hpow
  · intro z hz
    rcases Finset.mem_image.1 hz with ⟨i, hi, rfl⟩
    have hi_le : i ≤ tOf lam := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    simp only [eightFamily, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
    have hcsum := lemPieces.c_sum lam i hlam hi_le
    have hlog := one_le_logb hlam
    have hcR : (8 : ℝ) ≤ c := by exact_mod_cast hc
    nlinarith
  · simp only [eightFamily]
    refine (Finset.card_image_le).trans ?_
    rw [Finset.card_range]
    have h1 := tOf_le hlam
    have h2 := two_mul_le_pow lam hc1
    omega
  · intro z hz
    rcases Finset.mem_image.1 hz with ⟨i, hi, rfl⟩
    have hi_le : i ≤ tOf lam := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 := tOf_le hlam
    have h2 : (i : ℤ) ≤ 2 ^ tOf lam := by
      have : i < 2 ^ tOf lam := (Nat.lt_of_le_of_lt hi_le (Nat.lt_two_pow_self))
      exact_mod_cast (le_of_lt this)
    rw [abs_of_nonneg (Nat.cast_nonneg i)]
    exact lt_of_le_of_lt h2 hpow
  · intro z hz x y u v
    rcases Finset.mem_image.1 hz with ⟨i, hi, rfl⟩
    have hi_le : i ≤ tOf lam := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    simp only [eightFamily, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
    exact lt_of_le_of_lt (lemPieces.a_abs lam i hlam hi_le x y u v) hpow

end TruthMines.Core.Combinatorics.CrossingPieces.Eight
