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
of rank d, with an explicit mod-four cokernel isomorphism and inverse
construction for every nongeneric parity pattern.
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
def generatorSum {r : ℕ} (w : Vertex r → ℕ) : Vertex r :=
  ∑ v, (w v : ZMod 2) • v

def generic {r : ℕ} (w : Vertex r → ℕ) : Prop := generatorSum w ≠ 0

def connected {r : ℕ} (w : Vertex r → ℕ) : Prop :=
  Submodule.span (ZMod 2) {v : Vertex r | w v ≠ 0} = ⊤

def primitive {r : ℕ} (w : Vertex r → ℕ) : Prop :=
  ∀ d : ℕ, (∀ v, d ∣ w v) → d=1

abbrev MatrixCokernel {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (L : Matrix ι ι R) := (ι → R) ⧸ L.mulVecLin.toAddMonoidHom.range

def modularCokernelCard {r : ℕ} (n : ℕ) (w : Vertex r → ℕ) : ℕ :=
  Nat.card (MatrixCokernel (laplacian (ZMod n) w))

/-- Weighted directions projected under a split of the generator sum. -/
def projectedWeights {d : ℕ} (e : Vertex (d+1) ≃ₗ[ZMod 2] ZMod 2 × Vertex d)
    (w : Vertex (d+1) → ℕ) (y : Vertex d) : ℕ :=
  w (e.symm (0,y)) + w (e.symm (1,y))

/-- Coefficients of the actual convolution operator of a Laplacian. -/
def laplacianCoeff (R : Type*) [CommRing R] {d : ℕ} (q : Vertex d → ℕ) (y : Vertex d) : R :=
  (if y=0 then ∑ z, (q z : R) else 0) - (q y : R)

def convolution {R : Type*} [CommRing R] {d : ℕ}
    (a b : Vertex d → R) (y : Vertex d) : R :=
  ∑ v, a v * b (y+v)

/-- The binary residual obtained by the actual mod-four Schur elimination.
The convolution square of the projected Laplacian coefficients is even
when e sends the generator sum to (1,0). Its half modulo two is then
well-defined. The cross-weight vector is its own inverse in the binary
group algebra, because its augmentation is one. -/
def residualParity {d : ℕ} (e : Vertex (d+1) ≃ₗ[ZMod 2] ZMod 2 × Vertex d)
    (w : Vertex (d+1) → ℕ) : Vertex d → ZMod 2 :=
  let U := laplacianCoeff (ZMod 4) (projectedWeights e w)
  let V : Vertex d → ZMod 2 := fun y => w (e.symm (1,y))
  let H : Vertex d → ZMod 2 := fun y => ((convolution U U y).val / 2 : ℕ)
  fun y => (U y).val + convolution V H y

/-- A connected representative of this binary residual. The added
even multiplicities leave the mod-two Laplacian unchanged. -/
def residualWeights {d : ℕ} (e : Vertex (d+1) ≃ₗ[ZMod 2] ZMod 2 × Vertex d)
    (w : Vertex (d+1) → ℕ) (y : Vertex d) : ℕ :=
  if y=0 then 0 else (residualParity e w y).val + 2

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

/-- The two-way, all-rank structural correspondence. The cokernel
reduction uses the explicit nongeneric residual of every mixed generic
generating multiset, and every nongeneric parity pattern is realized in
reverse by a loopless, connected, primitive generic graph. -/
def Claim.generic_order_two_correspondence : Prop :=
  ∀ d : ℕ, 0 < d →
    (∀ w : Vertex (d+1) → ℕ, generic w →
      (∃ e : Vertex (d+1) ≃ₗ[ZMod 2] ZMod 2 × Vertex d, e (generatorSum w) = (1,0)) ∧
      ∀ e : Vertex (d+1) ≃ₗ[ZMod 2] ZMod 2 × Vertex d, e (generatorSum w) = (1,0) →
        let q := residualWeights e w
        ¬ generic q ∧ connected q ∧ q 0=0 ∧
        Nonempty (MatrixCokernel (laplacian (ZMod 4) w) ≃+
          MatrixCokernel ((2 : ZMod 4) • laplacian (ZMod 4) q)) ∧
        modularCokernelCard 2 w = 2^(2^d) ∧
        modularCokernelCard 4 w = 2^(2^(d+1)-(laplacian (ZMod 2) q).rank) ∧
        orderTwoMultiplicity w = (laplacian (ZMod 2) q).rank) ∧
    (∀ q : Vertex d → ℕ, ¬generic q →
      ∃ w : Vertex (d+1) → ℕ, ∃ e : Vertex (d+1) ≃ₗ[ZMod 2] ZMod 2 × Vertex d,
        generic w ∧ connected w ∧ primitive w ∧ w 0=0 ∧
        e (generatorSum w) = (1,0) ∧
        (∀ y : Vertex d, y ≠ 0 → residualParity e w y = (q y : ZMod 2)) ∧
        Nonempty (MatrixCokernel (laplacian (ZMod 4) w) ≃+
          MatrixCokernel ((2 : ZMod 4) • laplacian (ZMod 4) q)) ∧
        orderTwoMultiplicity w = (laplacian (ZMod 2) q).rank) ∧
    genericCounts d = nongenericRanks d ∧
    primitiveConnectedGenericCounts d = nongenericRanks d

end TruthMines.Results.GenericCayleyOrderTwo
