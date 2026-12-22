module

public import TruthMines.ModularSwitch.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.Abel

/-!
# Complemented inputs and inputs fixed to one
-/

@[expose] public section

noncomputable section

namespace TruthMines.ModularSwitch

open Finset

variable {n d s m : ℕ}

/-- The same gates read on the complemented input. -/
def Bank.flip (C : Bank n s m) : Bank n s m where
  weight i j := -C.weight i j
  shift i := C.shift i + ∑ j, C.weight i j
  table := C.table

theorem flip_total (C : Bank n s m) (x : Point n) : C.flip.total x = C.total xᶜ := by
  simp only [Bank.total, Bank.flip]
  apply sum_congr rfl
  intro i _
  refine congrArg (C.table i) ?_
  rw [sum_neg_distrib, ← sum_compl_add_sum x (fun j => C.weight i j)]
  abel

/-- The input with d further bits, all equal to one. -/
def withOnes (d : ℕ) (x : Point n) : Point (n+d) :=
  (x.disjSum (univ : Finset (Fin d))).map finSumFinEquiv.toEmbedding

theorem withOnes_card (x : Point n) : (withOnes d x).card = x.card + d := by
  simp [withOnes]

/-- The last d inputs are fixed to one. The gates keep their tables,
and the fixed inputs move the offsets. -/
def Bank.ones (C : Bank (n+d) s m) : Bank n s m where
  weight i j := C.weight i (finSumFinEquiv (Sum.inl j))
  shift i := C.shift i + ∑ j : Fin d, C.weight i (finSumFinEquiv (Sum.inr j))
  table := C.table

theorem ones_total (C : Bank (n+d) s m) (x : Point n) :
    C.ones.total x = C.total (withOnes d x) := by
  simp only [Bank.total, Bank.ones, withOnes, sum_map, sum_disjSum, Equiv.coe_toEmbedding]
  apply sum_congr rfl
  intro i _
  refine congrArg (C.table i) ?_
  abel


end TruthMines.ModularSwitch
