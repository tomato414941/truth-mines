module

public import TruthMines.KalaiSphereReconstruction.PortBlock
import Mathlib.Tactic.FinCases

/-!
# Fixed wedges resolving the intersecting endpoint ports

The original arm exchange includes pairs of exposed faces that cannot both
be matched disjointly. Attach one fixed tetrahedron at each of the two
endpoints before matching the remaining exchanged ports.
-/

@[expose] public section

namespace TruthMines.KalaiSphereReconstruction

def embedOld (i : Fin 15) : Fin 17 :=
  ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩

/-- Add wedges across edges {3,5} and {0,2}, respectively. -/
def repairedBlock (i : Fin 17) : Finset (Fin 14) :=
  if h : i.val < 15 then block ⟨i.val, h⟩
  else if i.val = 15 then {3, 5, 6, 9} else {0, 2, 8, 13}

def repairedSwap (i : Fin 17) : Fin 17 :=
  if h : i.val < 15 then embedOld (armSwap ⟨i.val, h⟩) else i

@[simp] theorem repairedBlock_on_old (i : Fin 15) :
    repairedBlock (embedOld i) = block i := by
  simp [repairedBlock, embedOld, i.isLt]

@[simp] theorem repairedSwap_on_old (i : Fin 15) :
    repairedSwap (embedOld i) = embedOld (armSwap i) := by
  simp [repairedSwap, embedOld, i.isLt]

theorem repairedSwap_involution : ∀ i : Fin 17, repairedSwap (repairedSwap i) = i := by
  decide

theorem repairedSwap_preserves_adj :
    ∀ i j : Fin 17, (repairedBlock i ∩ repairedBlock j).card = 3 ↔
      (repairedBlock (repairedSwap i) ∩ repairedBlock (repairedSwap j)).card = 3 := by
  decide

theorem repairedSwap_has_no_vertex_lift :
    ¬ ∃ e : Fin 14 ≃ Fin 14, ∀ i : Fin 17,
      (repairedBlock i).map e.toEmbedding = repairedBlock (repairedSwap i) := by
  rintro ⟨e, he⟩
  apply armSwap_has_no_vertex_lift
  refine ⟨e, ?_⟩
  intro i
  simpa only [repairedBlock_on_old, repairedSwap_on_old] using (he (embedOld i))

theorem wedge_diagonals_are_new :
    (∀ i : Fin 15, ¬ ({6, 9} : Finset (Fin 14)) ⊆ block i) ∧
    (∀ i : Fin 15, ¬ ({8, 13} : Finset (Fin 14)) ⊆ block i) := by decide

/-- A port consists of its tetrahedron and the omitted vertex. -/
abbrev OpenPort := Fin 17 × Fin 14

def portTriangle (p : OpenPort) : Finset (Fin 14) :=
  (repairedBlock p.1).erase p.2

def portIsExposed (p : OpenPort) : Prop :=
  p.2 ∈ repairedBlock p.1 ∧
  ∀ j : Fin 17, portTriangle p ⊆ repairedBlock j → j = p.1

instance (p : OpenPort) : Decidable (portIsExposed p) := by
  unfold portIsExposed
  infer_instance

/-- These are the ten pairs left after the two fixed wedges.
The second coordinate of each port is the omitted vertex, not part of the face. -/
def remainingPair (k : Fin 10) : OpenPort × OpenPort :=
  match k.val with
  | 0 => ((3, 5), (9, 3))
  | 1 => ((4, 5), (10, 2))
  | 2 => ((4, 6), (10, 3))
  | 3 => ((5, 6), (11, 3))
  | 4 => ((5, 7), (11, 2))
  | 5 => ((6, 7), (12, 2))
  | 6 => ((6, 8), (12, 3))
  | 7 => ((7, 8), (13, 3))
  | 8 => ((7, 0), (13, 2))
  | _ => ((8, 0), (14, 2))

theorem remaining_pairs_are_disjoint_exposed_ports :
    ∀ k : Fin 10, portIsExposed (remainingPair k).1 ∧
      portIsExposed (remainingPair k).2 ∧
      repairedSwap (remainingPair k).1.1 = (remainingPair k).2.1 ∧
      Disjoint (portTriangle (remainingPair k).1) (portTriangle (remainingPair k).2) := by
  decide

theorem every_moved_exposed_port_is_listed :
    ∀ p : OpenPort, repairedSwap p.1 ≠ p.1 → portIsExposed p →
      ∃ k : Fin 10, p = (remainingPair k).1 ∨ p = (remainingPair k).2 := by
  rintro ⟨i, v⟩
  revert v
  fin_cases i <;> decide

end TruthMines.KalaiSphereReconstruction
