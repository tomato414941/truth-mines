module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# A real separator for the compound bilinear interval

The weights in Kovačec's bilinear question are indexed by subsets.  A sparse
layer is a list of integer coefficients and genuine ordered enumerations of
subsets.  Reordering an enumeration can only change the sign of a minor, not
its square.  The same lists define the permutation vertices by image incidence.

Kovačec, *The Marcus-de Oliveira conjecture, bilinear forms, and cones*
(1999), equation (4), studies real and complex subset coefficients in order
four and explicitly makes no higher-order conjecture. Liu, *Directional
coupling and principal-minor convexity in order four*, Theorem 1.1
(DOI: 10.5281/zenodo.24529711), gives the positive order-four comparison.
Here the negative result in every order at least five even has both
coefficient vectors real. It does not refute the determinant conjecture:
these are arbitrary subset coefficients, not products of eigenvalues.
-/

@[expose] public section

namespace TruthMines.CompoundBilinearConvexity.Boundary

open Matrix

/-- One sparse coefficient of a subset-indexed vector on the first five labels. -/
structure Slot (k : ℕ) where
  weight : ℤ
  index : Fin k ↪ Fin 5

def row₁ : List (Slot 1) :=
  [⟨4, ⟨![0], by decide⟩⟩,
   ⟨4, ⟨![1], by decide⟩⟩,
   ⟨2, ⟨![2], by decide⟩⟩,
   ⟨2, ⟨![3], by decide⟩⟩,
   ⟨16, ⟨![4], by decide⟩⟩]

def col₁ : List (Slot 1) :=
  [⟨-2, ⟨![0], by decide⟩⟩,
   ⟨-2, ⟨![1], by decide⟩⟩,
   ⟨-4, ⟨![2], by decide⟩⟩,
   ⟨-4, ⟨![3], by decide⟩⟩,
   ⟨-16, ⟨![4], by decide⟩⟩]

def row₂ : List (Slot 2) :=
  [⟨1, ⟨![0, 1], by decide⟩⟩,
   ⟨1, ⟨![0, 4], by decide⟩⟩,
   ⟨-1, ⟨![1, 4], by decide⟩⟩,
   ⟨1, ⟨![2, 4], by decide⟩⟩,
   ⟨-1, ⟨![3, 4], by decide⟩⟩]

def col₂ : List (Slot 2) :=
  [⟨4, ⟨![0, 2], by decide⟩⟩,
   ⟨1, ⟨![0, 4], by decide⟩⟩,
   ⟨4, ⟨![1, 3], by decide⟩⟩,
   ⟨-1, ⟨![1, 4], by decide⟩⟩,
   ⟨1, ⟨![2, 4], by decide⟩⟩,
   ⟨-1, ⟨![3, 4], by decide⟩⟩]

def row₃ : List (Slot 3) :=
  [⟨1, ⟨![0, 1, 2], by decide⟩⟩,
   ⟨-1, ⟨![0, 1, 3], by decide⟩⟩,
   ⟨-1, ⟨![0, 2, 3], by decide⟩⟩,
   ⟨1, ⟨![0, 2, 4], by decide⟩⟩,
   ⟨1, ⟨![1, 2, 3], by decide⟩⟩]

def col₃ : List (Slot 3) :=
  [⟨1, ⟨![0, 1, 2], by decide⟩⟩,
   ⟨-1, ⟨![0, 1, 3], by decide⟩⟩,
   ⟨-4, ⟨![0, 1, 4], by decide⟩⟩,
   ⟨-1, ⟨![0, 2, 3], by decide⟩⟩,
   ⟨1, ⟨![1, 2, 3], by decide⟩⟩,
   ⟨-4, ⟨![2, 3, 4], by decide⟩⟩]

/-- Signed rational orthogonal transition on the five active labels. -/
def core (R : Type*) [DivisionRing R] : Matrix (Fin 5) (Fin 5) R :=
  !![1/7, -4/7, -4/7, -4/7, 0;
     4/7,  1/7, -4/7,  4/7, 0;
     4/7,  4/7,  1/7, -4/7, 0;
     4/7, -4/7,  4/7,  1/7, 0;
       0,    0,    0,    0, 1]

/-- The ordinary weighted sum of squared minors in one layer. -/
noncomputable def physical {R : Type*} [CommRing R] {k : ℕ}
    (A : Matrix (Fin 5) (Fin 5) R) (xs ys : List (Slot k)) : R :=
  (xs.map fun x => (ys.map fun y =>
    ((x.weight * y.weight : ℤ) : R) * (A.submatrix x.index y.index).det ^ 2).sum).sum

/-- Entries from all other degrees are zero. -/
noncomputable def physicalValue {R : Type*} [CommRing R]
    (A : Matrix (Fin 5) (Fin 5) R) : R :=
  physical A row₁ col₁ + physical A row₂ col₂ + physical A row₃ col₃

/-- Column coefficient of an image tuple, tested against the column index sets. -/
def score {α : Type*} [DecidableEq α] {k : ℕ} (e : Fin 5 → α) (v : Fin k → α)
    (ys : List (Slot k)) : ℤ :=
  (ys.map fun y => if ∀ i, ∃ j, v i = e (y.index j) then y.weight else 0).sum

/-- Sum the same coefficient products over incidences under a genuine ambient permutation. -/
def vertex {α : Type*} [DecidableEq α] {k : ℕ} (e : Fin 5 ↪ α) (p : Equiv.Perm α)
    (xs ys : List (Slot k)) : ℤ :=
  (xs.map fun x => x.weight * score e (fun i => p (e (x.index i))) ys).sum

def vertexValue {α : Type*} [DecidableEq α] (e : Fin 5 ↪ α) (p : Equiv.Perm α) : ℤ :=
  vertex e p row₁ col₁ + vertex e p row₂ col₂ + vertex e p row₃ col₃

variable (R : Type*) [Field R] [CharZero R]

theorem core_orthogonal : (core R)ᵀ * core R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.transpose_apply, core, Matrix.one_apply, Fin.sum_univ_succ]

private theorem physical₁ : physical (core R) row₁ col₁ = (-14368 : R)/49 := by
  norm_num [physical, row₁, col₁, Matrix.det_fin_one, Matrix.submatrix_apply, core]

private theorem physical₂ : physical (core R) row₂ col₂ = (-1788 : R)/2401 := by
  norm_num [physical, row₂, col₂, Matrix.det_fin_two, Matrix.submatrix_apply, core]

private theorem physical₃ : physical (core R) row₃ col₃ = (-6140 : R)/2401 := by
  norm_num [physical, row₃, col₃, Matrix.det_fin_three, Matrix.submatrix_apply, core]

theorem physical_core : physicalValue (core R) = (-711960 : R) / 2401 := by
  rw [physicalValue, physical₁, physical₂, physical₃]
  norm_num

/-- The active core may be embedded in any finite number of extra coordinates. -/
def inclusion {β : Type*} : Fin 5 ↪ Fin 5 ⊕ β :=
  ⟨Sum.inl, Sum.inl_injective⟩

private def collapse {β : Type*} : Fin 5 ⊕ β → Fin 6
  | .inl i => i.castSucc
  | .inr _ => 5

private theorem collapse_eq {β : Type*} (x : Fin 5 ⊕ β) (j : Fin 5) :
    collapse x = j.castSucc ↔ x = Sum.inl j := by
  cases x with
  | inl i => simp [collapse]
  | inr b =>
    have h : (5 : Fin 6) ≠ j.castSucc := by intro h; have := congrArg Fin.val h; simp at this; omega
    simp [collapse, h]

private def bit (i : Fin 6) : ℕ := ![1, 2, 4, 8, 16, 32] i

private def tab₁ : ℕ → ℤ
  | 1 | 2 => -2
  | 4 | 8 => -4
  | 16 => -16
  | _ => 0

private theorem tableCheck₁ : ∀ a : Fin 6,
    score Fin.castSucc (![a] : Fin 1 → Fin 6) col₁ = tab₁ (bit a) := by decide

private theorem score₁ (v : Fin 1 → Fin 6) :
    score Fin.castSucc v col₁ = tab₁ (bit (v 0)) := by
  have hv : v = ![v 0] := by funext i; fin_cases i; rfl
  calc
    _ = score Fin.castSucc ![v 0] col₁ := congrArg (fun t => score Fin.castSucc t col₁) hv
    _ = _ := tableCheck₁ (v 0)

private def tab₂ : ℕ → ℤ
  | 17 | 20 => 1
  | 2 | 8 => 3
  | 5 | 10 => 4
  | 1 | 4 => 5
  | 18 | 24 => -1
  | _ => 0

private theorem tableCheck₂ : ∀ a b : Fin 6,
    score Fin.castSucc (![a, b] : Fin 2 → Fin 6) col₂ = tab₂ (bit a ||| bit b) := by decide

private theorem score₂ (v : Fin 2 → Fin 6) :
    score Fin.castSucc v col₂ = tab₂ (bit (v 0) ||| bit (v 1)) := by
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  calc
    _ = score Fin.castSucc ![v 0, v 1] col₂ := congrArg (fun t => score Fin.castSucc t col₂) hv
    _ = _ := tableCheck₂ (v 0) (v 1)

private def tab₃ : ℕ → ℤ
  | 7 | 14 => 1
  | 6 => 2
  | 1 | 8 => -5
  | 2 | 4 => -3
  | 3 | 12 | 17 | 18 | 19 | 20 | 24 | 28 => -4
  | 9 => -2
  | 11 | 13 => -1
  | 16 => -8
  | _ => 0

private theorem tableCheck₃ : ∀ a b c : Fin 6,
    score Fin.castSucc (![a, b, c] : Fin 3 → Fin 6) col₃ = tab₃ (bit a ||| bit b ||| bit c) := by decide

private theorem score₃ (v : Fin 3 → Fin 6) :
    score Fin.castSucc v col₃ = tab₃ (bit (v 0) ||| bit (v 1) ||| bit (v 2)) := by
  have hv : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
  calc
    _ = score Fin.castSucc ![v 0, v 1, v 2] col₃ := congrArg (fun t => score Fin.castSucc t col₃) hv
    _ = _ := tableCheck₃ (v 0) (v 1) (v 2)

private def restricted (q : Fin 5 → Fin 6) : ℤ :=
  (row₁.map fun x => x.weight * score Fin.castSucc (fun i => q (x.index i)) col₁).sum +
  (row₂.map fun x => x.weight * score Fin.castSucc (fun i => q (x.index i)) col₂).sum +
  (row₃.map fun x => x.weight * score Fin.castSucc (fun i => q (x.index i)) col₃).sum

private theorem score_collapse {β : Type*} [DecidableEq β] {k : ℕ}
    (v : Fin k → Fin 5 ⊕ β) (ys : List (Slot k)) :
    score (Sum.inl : Fin 5 → Fin 5 ⊕ β) v ys = score Fin.castSucc (fun i => collapse (v i)) ys := by
  unfold score
  congr 1
  apply List.map_congr_left
  intro y _
  have hi : (∀ i, ∃ j, collapse (v i) = (y.index j).castSucc) ↔
      (∀ i, ∃ j, v i = Sum.inl (y.index j)) := by simp only [collapse_eq]
  by_cases h : ∀ i, ∃ j, v i = Sum.inl (y.index j)
  · simp only [ite_eq_left h, ite_eq_left (hi.mpr h)]
  · simp only [ite_eq_right h, ite_eq_right (fun hc => h (hi.mp hc))]

private theorem vertex_restricted {β : Type*} [DecidableEq β] (p : Equiv.Perm (Fin 5 ⊕ β)) :
    vertexValue inclusion p = restricted (fun i => collapse (p (.inl i))) := by
  simp [vertexValue, vertex, restricted, score_collapse, inclusion]

private def fast (a b c d e : Fin 6) : ℤ :=
  ((4) * tab₁ (bit a) + (4) * tab₁ (bit b) + (2) * tab₁ (bit c) + (2) * tab₁ (bit d) + (16) * tab₁ (bit e)) +
  ((1) * tab₂ (bit a ||| bit b) + (1) * tab₂ (bit a ||| bit e) + (-1) * tab₂ (bit b ||| bit e) + (1) * tab₂ (bit c ||| bit e) + (-1) * tab₂ (bit d ||| bit e)) +
  ((1) * tab₃ (bit a ||| bit b ||| bit c) + (-1) * tab₃ (bit a ||| bit b ||| bit d) + (-1) * tab₃ (bit a ||| bit c ||| bit d) + (1) * tab₃ (bit a ||| bit c ||| bit e) + (1) * tab₃ (bit b ||| bit c ||| bit d))

private theorem restricted_fast (q : Fin 5 → Fin 6) :
    restricted q = fast (q 0) (q 1) (q 2) (q 3) (q 4) := by
  simp [restricted, fast, row₁, row₂, row₃, score₁, score₂, score₃]
  ring

private abbrev Apart (a b : Fin 6) : Prop := a = 5 ∨ a ≠ b

private theorem outside_or_distinct {β : Type*} (p : Equiv.Perm (Fin 5 ⊕ β))
    (i j : Fin 5) (h : i ≠ j) :
    Apart (collapse (p (.inl i))) (collapse (p (.inl j))) := by
  by_cases he : collapse (p (.inl i)) = 5
  · exact Or.inl he
  · right
    intro hij
    cases hx : p (.inl i) with
    | inr b => exact he (by rw [hx]; rfl)
    | inl a =>
      have hj : p (.inl j) = Sum.inl a :=
        (collapse_eq _ _).mp (by rw [← hij, hx]; rfl)
      exact h (Sum.inl.inj (p.injective (hx.trans hj.symm)))

private abbrev Compatible (a b c d e : Fin 6) : Prop :=
  Apart a b ∧ Apart a c ∧ Apart a d ∧ Apart a e ∧ Apart b c ∧ Apart b d ∧ Apart b e ∧ Apart c d ∧ Apart c e ∧ Apart d e

private instance (a b c d e : Fin 6) : Decidable (Compatible a b c d e) := by
  unfold Compatible Apart
  infer_instance

set_option maxHeartbeats 800000 in
private theorem partial_lower :
    ∀ a b c d e : Fin 6, Compatible a b c d e → -296 ≤ fast a b c d e := by decide

/-- Even permutations escaping the first five coordinates cannot beat the five-label minimum. -/
theorem vertex_lower {β : Type*} [DecidableEq β] (p : Equiv.Perm (Fin 5 ⊕ β)) :
    -296 ≤ vertexValue inclusion p := by
  rw [vertex_restricted, restricted_fast]
  apply partial_lower
  exact ⟨outside_or_distinct p 0 1 (by decide),
    outside_or_distinct p 0 2 (by decide),
    outside_or_distinct p 0 3 (by decide),
    outside_or_distinct p 0 4 (by decide),
    outside_or_distinct p 1 2 (by decide),
    outside_or_distinct p 1 3 (by decide),
    outside_or_distinct p 1 4 (by decide),
    outside_or_distinct p 2 3 (by decide),
    outside_or_distinct p 2 4 (by decide),
    outside_or_distinct p 3 4 (by decide)⟩

/-- A real orthogonal matrix in every dimension at least five. -/
noncomputable def transition (m : ℕ) : Matrix (Fin 5 ⊕ Fin m) (Fin 5 ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (core ℝ) 0 0 (1 : Matrix (Fin m) (Fin m) ℝ)

theorem transition_orthogonal (m : ℕ) : (transition m)ᵀ * transition m = 1 := by
  simp [transition, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, core_orthogonal]

private theorem core_block (m : ℕ) :
    (transition m).submatrix inclusion inclusion = core ℝ := rfl

/-- Failure of real compound-bilinear containment, even for real orthogonal transitions.
The index type has cardinality `5 + m`. The left side sums genuine squared minors;
on the right are genuine ambient permutations, not just permutations of the active block. -/
theorem real_bilinear_exterior (m : ℕ) :
    ∃ A : Matrix (Fin 5 ⊕ Fin m) (Fin 5 ⊕ Fin m) ℝ, Aᵀ * A = 1 ∧ A * Aᵀ = 1 ∧
      physicalValue (A.submatrix inclusion inclusion) ∉ convexHull ℝ
        (Set.range (fun p : Equiv.Perm (Fin 5 ⊕ Fin m) => (vertexValue inclusion p : ℝ))) := by
  refine ⟨transition m, transition_orthogonal m, mul_eq_one_comm.mp (transition_orthogonal m), ?_⟩
  intro h
  have hset : (Set.range (fun p : Equiv.Perm (Fin 5 ⊕ Fin m) => (vertexValue inclusion p : ℝ))) ⊆
      Set.Ici (-296 : ℝ) := by
    rintro _ ⟨p, rfl⟩
    change (-296 : ℝ) ≤ (vertexValue inclusion p : ℝ)
    exact_mod_cast vertex_lower p
  have hc := (convexHull_min hset (convex_Ici (-296 : ℝ))) h
  rw [core_block, physical_core] at hc
  norm_num [Set.mem_Ici] at hc

end TruthMines.CompoundBilinearConvexity.Boundary
