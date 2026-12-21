module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi

/-!
# Correlation against Hamming weight modulo a coprime integer

A subset is the set of coordinates where the input bit is one. All sums
and counts on this cube use the uniform measure before normalization.
-/

@[expose] public section

noncomputable section

namespace TruthMines.ModularCorrelation

open Finset

variable {n m : ℕ} {K : Type} [Field K]

/-- Block length for predicting a residue with indicators of degree at most D. -/
def width (m D : ℕ) : ℕ := 2 * (16 * m * D)^2

/-- The bound is stated with an explicit whole number of blocks. -/
def decay (n m D : ℕ) : ℝ :=
  ((m : ℝ) - 1) * (31 / 32 : ℝ) ^ (n / width m D)

/-- Evaluate on the Boolean point with support s. -/
def value (P : MvPolynomial (Fin n) K) (s : Finset (Fin n)) : K :=
  MvPolynomial.eval (fun i => if i ∈ s then 1 else 0) P

/-- Number of inputs where the output table correctly predicts the residue. -/
def hits [NeZero m] (P : MvPolynomial (Fin n) K) (g : K → ZMod m) : ℕ :=
  (univ.filter fun s : Finset (Fin n) => g (value P s) = (s.card : ZMod m)).card

/-- Unnormalized complex sum for arbitrary output and residue tests. -/
def phaseSum [NeZero m] (P : MvPolynomial (Fin n) K) (f : K → ℂ) (u : ZMod m → ℂ) : ℂ :=
  ∑ s : Finset (Fin n), f (value P s) * u s.card

end TruthMines.ModularCorrelation
