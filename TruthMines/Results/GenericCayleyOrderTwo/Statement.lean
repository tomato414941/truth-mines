module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.BigOperators

/-!
# Generic critical-group valuation-one ranks and nongeneric binary ranks

The count of elementary divisors of valuation exactly one in a generic
binary Cayley multigraph of rank d+1 has precisely the same possible
values as the binary Laplacian rank of nongeneric Cayley multigraphs
of rank d. The greatest possible value is the folded-cube rank.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.GenericCayleyOrderTwo

open scoped Classical BigOperators Matrix

abbrev Vertex (r : ℕ) := Fin r → ZMod 2

/-- The actual weighted Cayley multigraph Laplacian; loops cancel. -/
def laplacian (R : Type*) [CommRing R] {r : ℕ} (w : Vertex r → ℕ) :
    Matrix (Vertex r) (Vertex r) R :=
  fun x y => (if x=y then ∑ v, (w v : R) else 0) - (w (x+y) : R)

/-- Nonzero sum of generators, with multiplicity, over the binary group. -/
def generic {r : ℕ} (w : Vertex r → ℕ) : Prop :=
  (∑ v, (w v : ZMod 2) • v) ≠ 0

def connected {r : ℕ} (w : Vertex r → ℕ) : Prop :=
  Submodule.span (ZMod 2) {v : Vertex r | w v ≠ 0} = ⊤

def primitive {r : ℕ} (w : Vertex r → ℕ) : Prop :=
  ∀ d : ℕ, (∀ v, d ∣ w v) → d=1

def modularCokernelCard {r : ℕ} (n : ℕ) (w : Vertex r → ℕ) : ℕ :=
  Nat.card ((Vertex r → ZMod n) ⧸ (laplacian (ZMod n) w).mulVecLin.toAddMonoidHom.range)

/-- Multiplicity of the elementary divisor 2, rather than the number of
all even elementary divisors. For an integral matrix with Smith
valuation e, its contribution to this difference is
2 min(1,e) - min(2,e), equal to one exactly at e=1.
Any free factor contributes zero. -/
def orderTwoMultiplicity {r : ℕ} (w : Vertex r → ℕ) : ℕ :=
  2 * Nat.log 2 (modularCokernelCard 2 w) -
    Nat.log 2 (modularCokernelCard 4 w)

def genericCounts (d : ℕ) : Set ℕ :=
  {k | ∃ w : Vertex (d+1) → ℕ, generic w ∧ orderTwoMultiplicity w = k}

def primitiveConnectedGenericCounts (d : ℕ) : Set ℕ :=
  {k | ∃ w : Vertex (d+1) → ℕ, generic w ∧ connected w ∧ primitive w ∧
    w 0 = 0 ∧ orderTwoMultiplicity w = k}

def nongenericRanks (d : ℕ) : Set ℕ :=
  {k | ∃ w : Vertex d → ℕ, ¬ generic w ∧ connected w ∧ w 0 = 0 ∧
    (laplacian (ZMod 2) w).rank = k}

def extremalRank (d : ℕ) : ℕ :=
  2^(d-1) - 2^((d-1)/2)

/-- Exact correspondence for all ranks and all natural multiplicities,
including sharpness among connected primitive loopless generic graphs. -/
def Claim.generic_order_two_correspondence : Prop :=
  ∀ d : ℕ, 0 < d →
    genericCounts d = nongenericRanks d ∧
    primitiveConnectedGenericCounts d = nongenericRanks d ∧
    IsGreatest (genericCounts d) (extremalRank d)

end TruthMines.Results.GenericCayleyOrderTwo
