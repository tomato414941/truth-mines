module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Tactic.Ring

/-! # Iteration of augmentation-matched cyclic transfers

The rank-step exponent formula and the last-coordinate additive equivalence
used by the existing elementary-abelian and cyclic-power transfer proofs.
-/

@[expose] public section

namespace TruthMines.Core.GroupTheory

/-- Exponent after m steps of the recurrence E ↦ p E + 2. -/
def augmentationTransferExponent (p e m : ℕ) : ℕ :=
  p ^ m * e + 2 * ((p ^ m - 1) / (p - 1))

theorem augmentationTransferExponent_zero (p e₂ : ℕ) :
    augmentationTransferExponent p e₂ 0 = e₂ := by
  simp [augmentationTransferExponent]

/-- One additional cyclic transfer step multiplies the previous exponent by p and adds two. -/
theorem augmentationTransferExponent_succ {p : ℕ} (hp : 2 ≤ p) (e m : ℕ) :
    augmentationTransferExponent p e (m + 1) =
      p * augmentationTransferExponent p e m + 2 := by
  unfold augmentationTransferExponent
  rw [← Nat.geomSum_eq hp (m + 1), ← Nat.geomSum_eq hp m, Finset.sum_range_succ']
  simp_rw [pow_succ', pow_zero, ← Finset.mul_sum]
  ring

/-- Split off the last coordinate of a finite tuple of additive elements. -/
def finLastAddEquiv {A : Type*} [Add A] (d : ℕ) :
    (Fin (d + 1) → A) ≃+ (Fin d → A) × A where
  toFun f := (Fin.init f, f (Fin.last d))
  invFun x := Fin.snoc x.1 x.2
  left_inv f := Fin.snoc_init_self f
  right_inv x := by ext <;> simp
  map_add' f g := by
    ext i
    · simp [Fin.init]
    · simp

end TruthMines.Core.GroupTheory
