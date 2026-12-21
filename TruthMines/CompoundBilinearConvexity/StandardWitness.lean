module

public import TruthMines.CompoundBilinearConvexity.Boundary
public import TruthMines.CompoundBilinearConvexity.CompoundIdentity
public import TruthMines.CompoundBilinearConvexity.PermutationFace

/-! # The explicit real separator in the unrestricted subset-vector model -/

@[expose] public section

namespace TruthMines.CompoundBilinearConvexity.Boundary

open Finset Matrix Stabilization

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Actual ambient subset enumerated by a sparse coordinate. -/
def slotSet {k : ℕ} (e : Fin 5 ↪ α) (x : Slot k) : Finset α :=
  Finset.univ.map (x.index.trans e)

@[simp] private theorem slotSet_card {k : ℕ} (e : Fin 5 ↪ α) (x : Slot k) :
    (slotSet e x).card = k := by simp [slotSet]

private theorem in_slot {k : ℕ} (e : Fin 5 ↪ α) (x : Slot k) (z : α) :
    z ∈ slotSet e x ↔ ∃ i, e (x.index i) = z := by simp [slotSet]

private noncomputable def slotEnum {k : ℕ} (e : Fin 5 ↪ α) (x : Slot k) :
    Fin k ≃ ↥(slotSet e x) :=
  Equiv.ofBijective (fun i => ⟨e (x.index i), (in_slot e x _).mpr ⟨i, rfl⟩⟩) (by
    constructor
    · intro i j h; exact x.index.injective (e.injective (congrArg Subtype.val h))
    · intro z; obtain ⟨i, hi⟩ := (in_slot e x _).mp z.property
      exact ⟨i, Subtype.ext hi⟩)

private theorem perm_slot_iff {k : ℕ} (p : Equiv.Perm α) (e : Fin 5 ↪ α) (x y : Slot k) :
    (slotSet e x).map p.toEmbedding = slotSet e y ↔
      ∀ i, ∃ j, p (e (x.index i)) = e (y.index j) := by
  constructor
  · intro h i
    have hi : p (e (x.index i)) ∈ (slotSet e x).map p.toEmbedding :=
      Finset.mem_map.mpr ⟨_, (in_slot e x _).mpr ⟨i, rfl⟩, rfl⟩
    rw [h] at hi
    obtain ⟨j, hj⟩ := (in_slot e y _).mp hi
    exact ⟨j, hj.symm⟩
  · intro h
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨i, rfl⟩ := (in_slot e x _).mp hu
      obtain ⟨j, hj⟩ := h i
      exact (in_slot e y _).mpr ⟨j, hj.symm⟩
    · simp

private theorem entry_sparse (A : Matrix α α ℝ) (e : Fin 5 ↪ α)
    {k : ℕ} (x y : Slot k) :
    compoundEntry (A.map Complex.ofRealHom) (slotSet e x) (slotSet e y) =
      ((A.submatrix e e).submatrix x.index y.index).det^2 := by
  rw [compoundEntry_of_enumerations _ _ _ (slotEnum e x) (slotEnum e y)]
  let N := (A.submatrix e e).submatrix x.index y.index
  change Complex.normSq ((N.map Complex.ofRealHom).det) = N.det ^ 2
  calc
    _ = Complex.normSq (Complex.ofRealHom N.det) := congrArg Complex.normSq (Complex.ofRealHom.map_det N).symm
    _ = _ := by simp [sq]

/-- Interpret a sparse layer as a real coefficient function on all ambient subsets. -/
noncomputable def denseLayer {k : ℕ} (e : Fin 5 ↪ α) (xs : List (Slot k)) :
    Finset α → ℝ :=
  (xs.map fun x => (x.weight : ℝ) • Pi.single (slotSet e x) 1).sum

private def weighted {k : ℕ} (xs : List (Slot k)) (f : Slot k → ℝ) : ℝ :=
  (xs.map fun x => (x.weight : ℝ)*f x).sum

private theorem dense_left (B : LinearMap.BilinForm ℝ (Finset α → ℝ)) (e : Fin 5 ↪ α)
    {k : ℕ} (xs : List (Slot k)) (y : Finset α → ℝ) :
    B (denseLayer e xs) y = weighted xs (fun x => B (Pi.single (slotSet e x) 1) y) := by
  induction xs with
  | nil => simp [denseLayer, weighted]
  | cons x xs ih =>
    change B ((x.weight : ℝ) • Pi.single (slotSet e x) 1 + denseLayer e xs) y =
      (x.weight : ℝ)*B (Pi.single (slotSet e x) 1) y + _
    simp [map_add, ih, smul_eq_mul, weighted, List.sum]

private theorem dense_right (B : LinearMap.BilinForm ℝ (Finset α → ℝ)) (e : Fin 5 ↪ α)
    {k : ℕ} (ys : List (Slot k)) (x : Finset α → ℝ) :
    B x (denseLayer e ys) = weighted ys (fun y => B x (Pi.single (slotSet e y) 1)) := by
  induction ys with
  | nil => simp [denseLayer, weighted]
  | cons y ys ih =>
    change B x ((y.weight : ℝ) • Pi.single (slotSet e y) 1 + denseLayer e ys) =
      (y.weight : ℝ)*B x (Pi.single (slotSet e y) 1) + _
    simp [map_add, ih, smul_eq_mul, weighted, List.sum]

private noncomputable def Cform (U : Matrix α α ℂ) :
    LinearMap.BilinForm ℝ (Finset α → ℝ) := Matrix.toBilin' (compoundEntry U)

private noncomputable def Pform (p : Equiv.Perm α) :
    LinearMap.BilinForm ℝ (Finset α → ℝ) := permForm p.finsetCongr

private theorem c_atom (U : Matrix α α ℂ) (I J : Finset α) :
    Cform U (Pi.single I 1) (Pi.single J 1) = compoundEntry U I J :=
  Matrix.toBilin'_single _ _ _

private theorem p_atom (p : Equiv.Perm α) (I J : Finset α) :
    Pform p (Pi.single I 1) (Pi.single J 1) = if I.map p.toEmbedding = J then 1 else 0 := by
  let M : Matrix (Finset α) (Finset α) ℝ := fun i j => if j = p.finsetCongr i then 1 else 0
  calc
    _ = M I J := Matrix.toBilin'_single M I J
    _ = _ := by
      change (if J = I.map p.toEmbedding then (1 : ℝ) else 0) =
        (if I.map p.toEmbedding = J then 1 else 0)
      by_cases h : J = I.map p.toEmbedding
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

private theorem c_same (A : Matrix α α ℝ) (e : Fin 5 ↪ α) {k : ℕ} (xs ys : List (Slot k)) :
    Cform (A.map Complex.ofRealHom) (denseLayer e xs) (denseLayer e ys) =
      physical (A.submatrix e e) xs ys := by
  rw [dense_left]; simp_rw [dense_right, c_atom, entry_sparse]
  simp [weighted, physical, mul_assoc, List.sum_map_mul_left]

private theorem c_mixed (A : Matrix α α ℝ) (e : Fin 5 ↪ α) {k l : ℕ}
    (xs : List (Slot k)) (ys : List (Slot l)) (h : k ≠ l) :
    Cform (A.map Complex.ofRealHom) (denseLayer e xs) (denseLayer e ys) = 0 := by
  rw [dense_left]; simp_rw [dense_right, c_atom]
  simp [weighted, compoundEntry, h]

private theorem p_same (p : Equiv.Perm α) (e : Fin 5 ↪ α) {k : ℕ} (xs ys : List (Slot k)) :
    Pform p (denseLayer e xs) (denseLayer e ys) = (vertex e p xs ys : ℝ) := by
  rw [dense_left]; simp_rw [dense_right, p_atom, perm_slot_iff]
  simp [weighted, vertex, score, List.map_map, Function.comp_def, mul_ite, apply_ite]

private theorem p_mixed (p : Equiv.Perm α) (e : Fin 5 ↪ α) {k l : ℕ}
    (xs : List (Slot k)) (ys : List (Slot l)) (h : k ≠ l) :
    Pform p (denseLayer e xs) (denseLayer e ys) = 0 := by
  have hn (x : Slot k) (y : Slot l) : (slotSet e x).map p.toEmbedding ≠ slotSet e y := by
    intro he; apply h; simpa using congrArg Finset.card he
  rw [dense_left]; simp_rw [dense_right, p_atom]
  simp [weighted, hn]

/-- The two honest functions on *every* subset of the ambient label set;
missing coefficients are zero. -/
noncomputable def rowVector (e : Fin 5 ↪ α) : Finset α → ℝ :=
  denseLayer e row₁ + denseLayer e row₂ + denseLayer e row₃

noncomputable def columnVector (e : Fin 5 ↪ α) : Finset α → ℝ :=
  denseLayer e col₁ + denseLayer e col₂ + denseLayer e col₃

theorem compoundPair_witness (A : Matrix α α ℝ) (e : Fin 5 ↪ α) :
    compoundPair (A.map Complex.ofRealHom) (rowVector e) (columnVector e) =
      physicalValue (A.submatrix e e) := by
  calc
    _ = Cform (A.map Complex.ofRealHom) (rowVector e) (columnVector e) :=
      (Matrix.toBilin'_apply (compoundEntry _) _ _).symm
    _ = _ := by
      simp only [rowVector, columnVector, map_add, LinearMap.add_apply, physicalValue]
      simp (disch := decide) only [c_same, c_mixed, zero_add, add_zero]

theorem permutationPair_witness (p : Equiv.Perm α) (e : Fin 5 ↪ α) :
    permutationPair p (rowVector e) (columnVector e) = (vertexValue e p : ℝ) := by
  calc
    _ = Pform p (rowVector e) (columnVector e) := (permForm_apply p.finsetCongr _ _).symm
    _ = _ := by
      simp only [rowVector, columnVector, map_add, LinearMap.add_apply, vertexValue, Int.cast_add]
      simp (disch := decide) only [p_same, p_mixed, zero_add, add_zero]

private theorem mapReal_conjTranspose (A : Matrix α α ℝ) :
    (A.map Complex.ofRealHom)ᴴ = Aᵀ.map Complex.ofRealHom := by ext i j; simp

private theorem mapReal_product (A B : Matrix α α ℝ) :
    A.map Complex.ofRealHom * B.map Complex.ofRealHom = (A*B).map Complex.ofRealHom := by
  ext i j
  simp [Matrix.mul_apply, Matrix.map_apply]

private theorem mapReal_one : (1 : Matrix α α ℝ).map Complex.ofRealHom = 1 := by
  ext i j
  by_cases h : i = j <;> simp [h, Matrix.one_apply]

/-- In the general all-subset model itself: one genuine complex unitary
obtained from the rational real block fails the all-real test in each order ≥5. -/
theorem not_real_bilinear_support (m : ℕ) :
    ¬ RealBilinearSupport ((transition m).map Complex.ofRealHom) := by
  intro hs
  obtain ⟨p, hp⟩ := hs (-(rowVector inclusion)) (columnVector inclusion)
  have hn (U : Matrix (Fin 5 ⊕ Fin m) (Fin 5 ⊕ Fin m) ℂ) (x y) :
      compoundPair U (-x) y = -(compoundPair U x y) := by simp [compoundPair]
  have hv (x y : Finset (Fin 5 ⊕ Fin m) → ℝ) :
      permutationPair p (-x) y = -(permutationPair p x y) := by simp [permutationPair]
  rw [hn, hv, neg_le_neg_iff, compoundPair_witness, permutationPair_witness] at hp
  have hc : (transition m).submatrix inclusion inclusion = core ℝ := rfl
  rw [hc, physical_core] at hp
  have hl : (-296 : ℝ) ≤ (vertexValue inclusion p : ℝ) := by exact_mod_cast vertex_lower p
  linarith

theorem exists_unitary_not_real_bilinear_support (m : ℕ) :
    ∃ U : Matrix (Fin 5 ⊕ Fin m) (Fin 5 ⊕ Fin m) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ¬ RealBilinearSupport U := by
  refine ⟨(transition m).map Complex.ofRealHom, ?_, ?_, not_real_bilinear_support m⟩
  · rw [mapReal_conjTranspose, mapReal_product, transition_orthogonal, mapReal_one]
  · rw [mapReal_conjTranspose, mapReal_product, mul_eq_one_comm.mp (transition_orthogonal m), mapReal_one]

end TruthMines.CompoundBilinearConvexity.Boundary
