module

public import TruthMines.SevenQuadratics.Problem

/-! Generic cubic equations with independent input weights. The two
blocks of coordinates have sizes ten and eighteen. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open Matrix

abbrev I := Fin 10
abbrev J := Fin 18
abbrev W := I ⊕ J
abbrev Vec (ι : Type) := ι → ℤ

/-- All integral cubics, with lower-order terms. Coefficients need not be symmetric. -/
structure Form where
  top : W → W → W → ℤ
  quad : W → W → ℤ
  lin : W → ℤ
  c : ℤ

def Form.eval (Q : Form) (p : Vec W) : ℤ :=
  (∑ i, ∑ j, ∑ k, Q.top i j k * p i * p j * p k) +
    (∑ i, ∑ j, Q.quad i j * p i * p j) + (∑ i, Q.lin i * p i) + Q.c

/-- The polar form of the top-degree part on three coordinate vectors. -/
def Form.polar (Q : Form) (i j k : W) : ℤ :=
  Q.top i j k + Q.top i k j + Q.top j i k +
  Q.top j k i + Q.top k i j + Q.top k j i

def Form.mixed (Q : Form) (h : Vec I) : Matrix W J ℤ :=
  Matrix.of fun k j ↦ ∑ i, Q.polar (.inl i) (.inr j) k * h i

/-- Rational span of the mixed equations multiplied by monomials of degree
`d` in the first block, expressed by clearing integer denominators. -/
inductive Generated (Q : Form) : ℕ → (Vec I → Vec J → ℤ) → Prop
  | base (k : W) : Generated Q 0 (fun h u ↦ (Q.mixed h *ᵥ u) k)
  | zero (d : ℕ) : Generated Q d (fun _ _ ↦ 0)
  | add {d F G} (hF : Generated Q d F) (hG : Generated Q d G) :
      Generated Q d (fun h u ↦ F h u + G h u)
  | scale {d F} (a : ℤ) (hF : Generated Q d F) :
      Generated Q d (fun h u ↦ a * F h u)
  | cancel {d F} {a : ℤ} (ha : a ≠ 0) (hF : Generated Q d (fun h u ↦ a * F h u)) :
      Generated Q d F
  | step {d F} (i : I) (hF : Generated Q d F) :
      Generated Q (d+1) (fun h u ↦ h i * F h u)

/-- Full row span in bidegree (18,1). This is a maximal-rank condition on
a finite coefficient matrix, hence a Zariski open condition. -/
def Form.Generic (Q : Form) : Prop :=
  ∀ (l : List I), l.length = 18 → ∀ j : J,
    Generated Q 17 (fun h u ↦ (l.map h).prod * u j)

def box {ι : Type} [Fintype ι] [DecidableEq ι] (A : Finset ℤ) : Finset (Vec ι) :=
  Fintype.piFinset fun _ : ι ↦ A

def reps (Q : Form) (A : Finset ℤ) (n : ℤ) := #{p ∈ box A | Q.eval p = n}

end TruthMines.GenericCubics
