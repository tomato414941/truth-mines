module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Sums of High Powers and Depth-4 Powering Circuits in Positive Characteristic

Core definitions for positive-characteristic black-box Polynomial Identity Testing (PIT) of sums
of powers `Σ^r ∧^d C_Δ` and depth-4 sparse powering circuits `Σ^[r] ∧^[d] Σ^[s] Π^[Δ]`,
advancing the positive-characteristic PIT framework of Shpilka and Tal (`arXiv:2602.20832`,
Theorems 1.1 and 3.2) and Kaplan, Shpilka, and Tal (`arXiv:2611.07106`, Theorems 2.5, 3.1, and
4.1; ECCC `TR26-029`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.PositiveCharPowering

/-- The `p`-coprime (`p'`-)part of an exponent `d`: `d / p^{v_p(d)}` when `p` is prime and `d > 0`,
and `d` when `p = 0` or `p = 1`. -/
def charFreeExp (p d : ℕ) : ℕ :=
  d / p ^ d.factorization p

theorem pow_factorization_mul_charFreeExp (p d : ℕ) :
    p ^ d.factorization p * charFreeExp p d = d :=
  Nat.ordProj_mul_ordCompl_eq_self d p

theorem charFreeExp_zero_left (d : ℕ) : charFreeExp 0 d = d := by
  simp [charFreeExp]

theorem not_dvd_charFreeExp {p d : ℕ} (hp : Nat.Prime p) (hd : d ≠ 0) :
    ¬ p ∣ charFreeExp p d :=
  Nat.not_dvd_ordCompl hp hd

theorem charFreeExp_pos {p d : ℕ} (hd : 0 < d) : 0 < charFreeExp p d := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have hmul := pow_factorization_mul_charFreeExp p d
  rw [h0, mul_zero] at hmul
  exact Nat.ne_of_gt hd hmul.symm

/-- Sharp positive-characteristic exponent and degree admissibility condition for `r`-term `d`-th
power sums of polynomials of total degree at most `Δ` over a field of characteristic `p`:
- `r ≤ 2`: arbitrary `d ≥ 1` and arbitrary characteristic `p ≥ 0`;
- `r = 3`: `3 ≤ charFreeExp p d` in arbitrary characteristic `p ≥ 0` (independent of `Δ`);
- general `r`: `(r - 1)^2 ≤ charFreeExp p d + 1` and (`p = 0` or `charFreeExp p d * Δ < p`). -/
def PowerSumAdmissible (p r d Δ : ℕ) : Prop :=
  r ≤ 2 ∨
    (r = 3 ∧ 3 ≤ charFreeExp p d) ∨
    ((r - 1) ^ 2 ≤ charFreeExp p d + 1 ∧ (p = 0 ∨ charFreeExp p d * Δ < p))

/-- A finite set `H ⊆ (σ → E)` in an `F`-algebra `E` is an extension-field hitting set for a
polynomial class `C ⊆ F[X_σ]` if every nonzero `P ∈ C` evaluates to a nonzero value at some point
of `H`. -/
def IsExtHittingSetFor {σ F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    (C : Set (MvPolynomial σ F)) (H : Finset (σ → E)) : Prop :=
  ∀ P ∈ C, P ≠ 0 → ∃ x ∈ H, MvPolynomial.aeval x P ≠ 0

/-- A finite set `H ⊆ (σ → F)` over the base ring `F` is a hitting set for `C ⊆ F[X_σ]`. -/
def IsHittingSetFor {σ F : Type*} [CommSemiring F]
    (C : Set (MvPolynomial σ F)) (H : Finset (σ → F)) : Prop :=
  ∀ P ∈ C, P ≠ 0 → ∃ x ∈ H, MvPolynomial.eval x P ≠ 0

/-- The class `Σ^2 C` of `F`-linear combinations of two polynomials from `C`. -/
def Sigma2Class {σ F : Type*} [CommSemiring F]
    (C : Set (MvPolynomial σ F)) : Set (MvPolynomial σ F) :=
  {P | ∃ (a b : F) (f g : MvPolynomial σ F), f ∈ C ∧ g ∈ C ∧ P = a • f + b • g}

/-- The class `Σ^r ∧^d C` of `F`-linear combinations of at most `r` `d`-th powers of polynomials
from `C`. -/
def PowerSumClass {σ F : Type*} [CommSemiring F]
    (r d : ℕ) (C : Set (MvPolynomial σ F)) : Set (MvPolynomial σ F) :=
  {P | ∃ (m : ℕ) (_ : m ≤ r) (c : Fin m → F) (f : Fin m → MvPolynomial σ F),
    (∀ i, f i ∈ C) ∧ P = ∑ i, c i • (f i) ^ d}

/-- The class `Σ^[s] Π^[Δ]` of `n`-variate polynomials over `F` of total degree at most `Δ` and
at most `s` nonzero monomials. -/
def SparseDegClass (n s Δ : ℕ) (F : Type*) [CommSemiring F] :
    Set (MvPolynomial (Fin n) F) :=
  {f | f.totalDegree ≤ Δ ∧ f.support.card ≤ s}

/-- The class `Σ^[r] ∧^[d] Σ^[s] Π^[Δ]` of depth-4 sparse powering circuits in `n` variables. -/
def Depth4SparsePowering (n r d s Δ : ℕ) (F : Type*) [CommSemiring F] :
    Set (MvPolynomial (Fin n) F) :=
  PowerSumClass r d (SparseDegClass n s Δ F)

end TruthMines.PositiveCharPowering
