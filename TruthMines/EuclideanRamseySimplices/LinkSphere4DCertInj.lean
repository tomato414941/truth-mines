module

public import TruthMines.EuclideanRamseySimplices.LinkSphere4DChecker

/-!
# Pure-Kernel Generator Order Certificate for the 4D 600-Cell Permutations
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.EuclideanRamseySimplices

def iterPermNat (perm : List Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => iterPermNat perm k (applyPermNat perm x)

def checkPermOrder (perm : List Nat) (ord : Nat) : Bool :=
  allList (fun x => Nat.blt (applyPermNat perm x) 120 && Nat.beq (iterPermNat perm ord x) x)
    (rangeFrom 0 120)

def checkAllPermOrders600 : Bool :=
  checkPermOrder permLeftA 6 &&
  checkPermOrder permLeftB 5 &&
  checkPermOrder permStabCyc 3 &&
  checkPermOrder permStabNeg1 2

theorem cell600_perm_orders_valid : checkAllPermOrders600 = true := by decide +kernel

end TruthMines.EuclideanRamseySimplices

end
