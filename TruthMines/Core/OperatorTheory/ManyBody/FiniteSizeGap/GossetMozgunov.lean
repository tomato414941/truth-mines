module

public import TruthMines.Core.OperatorTheory.ManyBody.FiniteSizeGap.GossetMozgunov.Weights
public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.SpinSupport
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

namespace TruthMines.Core.OperatorTheory.ManyBody.FiniteSizeGap.GossetMozgunov

/-- The computational basis of the periodic spin chain. -/
abbrev RingWord (m d : ℕ) := SpinWord (fun _ : ZMod m => d)

/-- Cyclic translation of the actual tensor sites. -/
def rotateWord {m d : ℕ} (k : ZMod m) : Equiv.Perm (RingWord m d) where
  toFun x i := x (i - k)
  invFun x i := x (i + k)
  left_inv x := by
    funext i
    exact congrArg x (add_sub_cancel_right i k)
  right_inv x := by
    funext i
    exact congrArg x (sub_add_cancel i k)

/-- The permutation matrix implementing cyclic translation on spin words. -/
noncomputable def translation {m d : ℕ} [NeZero m] (k : ZMod m) :
    SpinOp (fun _ : ZMod m => d) :=
  (Matrix.permMatrixHom (n := RingWord m d) (R := ℂ)) (rotateWord k)

/-- A translation-invariant nearest-neighbor chain of physical orthogonal
projections on the periodic ring. -/
structure PeriodicProjectorChain (m d : ℕ) [NeZero m] where
  edge : ZMod m → SpinOp (fun _ : ZMod m => d)
  hermitian : ∀ i, (edge i).IsHermitian
  idempotent : ∀ i, edge i * edge i = edge i
  supported : ∀ i, SupportedOn ({i, i + 1} : Finset (ZMod m)) (edge i)
  translated : ∀ i k, translation k * edge i * star (translation k) = edge (i + k)

variable {m d : ℕ} [NeZero m]

/-- Hamiltonian of the full physical periodic chain. -/
def PeriodicProjectorChain.hamiltonian (P : PeriodicProjectorChain m d) :
    SpinOp (fun _ : ZMod m => d) := ∑ i, P.edge i

/-- The Hamiltonian of the open n-site window starting at k. -/
def PeriodicProjectorChain.openWindow (P : PeriodicProjectorChain m d) (k : ZMod m)
    (n : ℕ) : SpinOp (fun _ : ZMod m => d) :=
  ∑ j ∈ Finset.range (n - 1), P.edge (k + (j : ZMod m))

/-- The frustration-free condition for a family of orthogonal projectors. -/
def PeriodicProjectorChain.FrustrationFree (P : PeriodicProjectorChain m d) : Prop :=
  ∃ x : RingWord m d → ℂ, x ≠ 0 ∧ ∀ i, (P.edge i).mulVec x = 0

/-- For a positive-semidefinite Hamiltonian, this inequality excludes
positive eigenvalues below the specified gap. -/
def GapCertificate (H : SpinOp (fun _ : ZMod m => d)) (ε : ℝ) : Prop :=
  (H * H - ε • H).PosSemidef

/-- Unproved target proposition for the optimized Gosset–Mozgunov criterion,
Theorem 3, with the genuine periodic and open-window Hamiltonians. -/
noncomputable def OptimalGapGoal (P : PeriodicProjectorChain m d) (n : ℕ) (ε : ℝ) : Prop :=
  2 < n → 2 * n < m → 0 ≤ ε → P.FrustrationFree →
  GapCertificate (P.openWindow 0 n) ε →
  GapCertificate P.hamiltonian
    ((5 / 6 : ℝ) * (((n : ℝ) ^ 2 + n) / ((n : ℝ) ^ 2 - 4)) *
      (ε - 6 / ((n : ℝ) * (n + 1))))

end TruthMines.Core.OperatorTheory.ManyBody.FiniteSizeGap.GossetMozgunov
