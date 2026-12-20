module

public import TruthMines.KalaiSphereReconstruction.Target

/-!
# A nonlifting arm exchange in an open 15-tetrahedron block

These are finite combinatorial checks for the proposed solid-torus block.
They do not assert existence of a compatible closed completion.
-/

@[expose] public section

namespace TruthMines.KalaiSphereReconstruction

/-- Nine cyclic consecutive-four tetrahedra and a six-tetrahedron wedge. -/
def block (i : Fin 15) : Finset (Fin 14) :=
  match i.val with
  | 0 => {0, 1, 2, 3}
  | 1 => {1, 2, 3, 4}
  | 2 => {2, 3, 4, 5}
  | 3 => {3, 4, 5, 6}
  | 4 => {4, 5, 6, 7}
  | 5 => {5, 6, 7, 8}
  | 6 => {6, 7, 8, 0}
  | 7 => {7, 8, 0, 1}
  | 8 => {8, 0, 1, 2}
  | 9 => {2, 3, 5, 9}
  | 10 => {2, 3, 9, 10}
  | 11 => {2, 3, 10, 11}
  | 12 => {2, 3, 11, 12}
  | 13 => {2, 3, 12, 13}
  | _ => {2, 3, 13, 0}

theorem block_card_four : ∀ i : Fin 15, (block i).card = 4 := by decide

theorem block_distinct : Function.Injective block := by
  change ∀ i j : Fin 15, block i = block j → i = j
  decide

theorem block_vertices_used : ∀ v : Fin 14, ∃ i : Fin 15, v ∈ block i := by decide

/-- The open block, viewed only as a finite pure complex. -/
def portBlock : Triangulation 14 where
  tetrahedra := Finset.univ.image block
  nonempty := ⟨block 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  tetraSize := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact block_card_four i
  used := by
    intro v
    obtain ⟨i, hi⟩ := block_vertices_used v
    exact ⟨block i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hi⟩

def blockAdjacent (i j : Fin 15) : Prop :=
  (block i ∩ block j).card = 3

instance (i j : Fin 15) : Decidable (blockAdjacent i j) := by
  unfold blockAdjacent
  infer_instance

/-- The two nine-cycles share the path with nodes 0, 1 and 2. -/
def thetaAdjacent (i j : Fin 15) : Prop :=
  (i.val < 9 ∧ j.val < 9 ∧
    (j.val = (i.val + 1) % 9 ∨ i.val = (j.val + 1) % 9)) ∨
  (9 ≤ i.val ∧ 9 ≤ j.val ∧ (j.val = i.val + 1 ∨ i.val = j.val + 1)) ∨
  (i.val = 2 ∧ j.val = 9) ∨ (i.val = 9 ∧ j.val = 2) ∨
  (i.val = 0 ∧ j.val = 14) ∨ (i.val = 14 ∧ j.val = 0)

instance (i j : Fin 15) : Decidable (thetaAdjacent i j) := by
  unfold thetaAdjacent
  infer_instance

theorem block_has_theta_graph :
    ∀ i j : Fin 15, blockAdjacent i j ↔ thetaAdjacent i j := by decide

/-- The exchange fixes the common path and swaps the two remaining arms. -/
def armSwap (i : Fin 15) : Fin 15 :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 9
  | 4 => 10
  | 5 => 11
  | 6 => 12
  | 7 => 13
  | 8 => 14
  | 9 => 3
  | 10 => 4
  | 11 => 5
  | 12 => 6
  | 13 => 7
  | _ => 8

theorem armSwap_involution : ∀ i : Fin 15, armSwap (armSwap i) = i := by decide

theorem armSwap_preserves_adj :
    ∀ i j : Fin 15, blockAdjacent i j ↔ blockAdjacent (armSwap i) (armSwap j) := by
  decide

def ringIndex (i : Fin 9) : Fin 15 :=
  ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩

theorem star_arm_contains_two :
    ∀ i : Fin 9, (2 : Fin 14) ∈ block (armSwap (ringIndex i)) := by decide

theorem ring_has_no_common_vertex :
    ¬ ∃ v : Fin 14, ∀ i : Fin 9, v ∈ block (ringIndex i) := by decide

/-- The marked exchange sends the nine tetrahedra containing the wedge edge
to nine tetrahedra without any common vertex; hence it has no vertex lift. -/
theorem armSwap_has_no_vertex_lift :
    ¬ ∃ e : Fin 14 ≃ Fin 14, ∀ i : Fin 15,
      (block i).map e.toEmbedding = block (armSwap i) := by
  rintro ⟨e, he⟩
  apply ring_has_no_common_vertex
  refine ⟨e 2, ?_⟩
  intro i
  rw [← armSwap_involution (ringIndex i), ← he (armSwap (ringIndex i))]
  exact Finset.mem_map.mpr ⟨2, star_arm_contains_two i, rfl⟩

end TruthMines.KalaiSphereReconstruction
