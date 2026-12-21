-- SPDX-License-Identifier: MIT
import TruthMines.HigherDimAreaLaw.BoxIsoperimetry

/-!
# Geometric Two-Label Subbox Partition and Codimension-2 Hole Bound

Formalizes the exact `K × ⋯ × K` geometric subdivision of a `d`-cube `G = gridCube o (K * w)`
(`K ≥ 3`, `w ≥ 1`, `d ≥ 2`) driving the two-label codimension-2 cell conditioning recursion in
`Bootstrap.lean`:

1. **Rectangular subboxes (`gridRect`, `gridRect_isGridBox`)**:
   - `interiorBox o K w`: the central `((K - 2) * w)^d` grid box (`0` boundary faces touched), at
     `ℓ_∞`-distance at least `w` from every site outside `G`.
   - `faceSlab o K w a₀ side`: the `2 * d` single-face rectangular slabs (`1` boundary face
     touched), each of thickness `w` along axis `a₀` and side `(K - 2) * w` transversely, separated
     by `ℓ_∞`-distance at least `w` from every exterior site outside the single adjacent `(K * w)`-cube
     `neighborCube o (K * w) a₀ side`.
2. **`3^d` subbox-union budget (`one_add_two_mul_le_three_pow`, `twoLabelSet_isSubboxUnion`)**:
   assigning the interior box to label `false` (`0`) and partitioning the `2 * d` single-face slabs
   between labels `false` and `true` according to any exterior neighbor predicate produces two sets
   `D₀` and `D₁`, each a union of at most `1 + 2 * d ≤ 3 ^ d` rectangular grid boxes (`IsGridBox`).
3. **Codimension-2 hole count (`codimTwoIndices_card_le`)**:
   at most `2 * d * (d - 1) * K ^ (d - 2)` subcubes of side `w` touch two or more coordinate faces
   of `G`, and `G` decomposes into `D₀ ∪ codimTwoHoles ∪ D₁` pairwise disjointly.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.HigherDimAreaLaw

/-- Elementary counting bound `1 + 2 d ≤ 3^d` ensuring that `1` interior box plus at most `2 d`
single-face slabs always fits within the `3^d` subbox budget. -/
theorem one_add_two_mul_le_three_pow : ∀ d : ℕ, 1 + 2 * d ≤ 3 ^ d
  | 0 => by simp
  | d + 1 => by
      have ih := one_add_two_mul_le_three_pow d
      calc 1 + 2 * (d + 1)
          ≤ 3 * (1 + 2 * d) := by omega
        _ ≤ 3 * 3 ^ d := Nat.mul_le_mul_left 3 ih
        _ = 3 ^ (d + 1) := by ring

private def embedRect {d : ℕ} (lo : Site d) : (Fin d → ℕ) ↪ Site d where
  toFun f a := lo a + (f a : ℤ)
  inj' f g h := by
    funext a
    have ha := congrFun h a
    dsimp at ha
    omega

@[simp]
private theorem embedRect_apply {d : ℕ} (lo : Site d) (f : Fin d → ℕ) (a : Fin d) :
    embedRect lo f a = lo a + (f a : ℤ) := rfl

/-- Axis-parallel rectangular grid box `∏_{a=1}^d [lo_a, lo_a + len_a) ∩ ℤ^d`. -/
def gridRect {d : ℕ} (lo : Site d) (len : Fin d → ℕ) : Finset (Site d) :=
  (Fintype.piFinset fun a : Fin d => Finset.range (len a)).map (embedRect lo)

theorem mem_gridRect {d : ℕ} (lo : Site d) (len : Fin d → ℕ) (x : Site d) :
    x ∈ gridRect lo len ↔ ∀ a : Fin d, lo a ≤ x a ∧ x a < lo a + (len a : ℤ) := by
  simp only [gridRect, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · rintro ⟨f, hf, rfl⟩ a
    have hfa := hf a
    simp only [embedRect_apply]
    exact ⟨by omega, by omega⟩
  · intro hx
    refine ⟨fun a => (x a - lo a).toNat, fun a => ?_, ?_⟩
    · have := hx a; dsimp; omega
    · funext a
      have := hx a
      simp only [embedRect_apply]
      omega

theorem gridRect_eq_gridCube {d : ℕ} (o : Site d) (u : ℕ) :
    gridRect o (fun _ => u) = gridCube o u := by
  ext x
  rw [mem_gridRect, mem_gridCube]

theorem gridRect_isGridBox {d : ℕ} (lo : Site d) {len : Fin d → ℕ}
    (hlen : ∀ a : Fin d, 1 ≤ len a) :
    IsGridBox (gridRect lo len) := by
  refine ⟨lo, fun a => lo a + (len a : ℤ) - 1, fun a => ?_, fun x => ?_⟩
  · have := hlen a; dsimp; omega
  · rw [mem_gridRect]
    refine forall_congr' fun a => ?_
    dsimp
    omega

/-- Subcube of side `w` at sub-grid index `idx : Fin d → Fin K` inside `gridCube o (K * w)`. -/
def subCube {d K : ℕ} (o : Site d) (w : ℕ) (idx : Fin d → Fin K) : Finset (Site d) :=
  gridCube (fun a => o a + (w : ℤ) * ((idx a).1 : ℤ)) w

/-- Set of coordinate axes along which `idx : Fin d → Fin K` touches the boundary (`0` or `K - 1`). -/
def bdyAxes {d : ℕ} (K : ℕ) (idx : Fin d → Fin K) : Finset (Fin d) :=
  Finset.univ.filter fun a : Fin d => (idx a).1 = 0 ∨ (idx a).1 + 1 = K

/-- Central interior subbox `∏_{a=1}^d [o_a + w, o_a + (K - 1) w)`. -/
def interiorBox {d : ℕ} (o : Site d) (K w : ℕ) : Finset (Site d) :=
  gridRect (fun a => o a + (w : ℤ)) (fun _ => (K - 2) * w)

/-- Single-face rectangular slab touching only coordinate face `(a₀, side)` (`false` = lower face
`0`, `true` = upper face `K - 1`). -/
def faceSlab {d : ℕ} (o : Site d) (K w : ℕ) (a₀ : Fin d) (side : Bool) : Finset (Site d) :=
  gridRect
    (fun a =>
      if a = a₀ then
        if side then o a + (((K - 1) * w : ℕ) : ℤ) else o a
      else
        o a + (w : ℤ))
    (fun a => if a = a₀ then w else (K - 2) * w)

/-- Adjacent exterior `r`-cube (`r = K * w`) across face `(a₀, side)` of `gridCube o r`. -/
def neighborCube {d : ℕ} (o : Site d) (r : ℕ) (a₀ : Fin d) (side : Bool) : Finset (Site d) :=
  gridCube
    (fun a =>
      if a = a₀ then
        if side then o a + (r : ℤ) else o a - (r : ℤ)
      else
        o a)
    r

/-- `IsSubboxUnion m D` holds when `D ⊆ ℤ^d` is a union of at most `m` nonempty rectangular
lattice boxes (`IsGridBox`). -/
def IsSubboxUnion {d : ℕ} (m : ℕ) (D : Finset (Site d)) : Prop :=
  ∃ boxes : Finset (Finset (Site d)),
    boxes.card ≤ m ∧ (∀ Q ∈ boxes, IsGridBox Q) ∧ D = boxes.biUnion id

theorem interiorBox_isGridBox {d K w : ℕ} (hK : 3 ≤ K) (hw : 1 ≤ w) (o : Site d) :
    IsGridBox (interiorBox o K w) :=
  gridRect_isGridBox _ fun _ => Nat.mul_pos (by omega) (by omega)

theorem faceSlab_isGridBox {d K w : ℕ} (hK : 3 ≤ K) (hw : 1 ≤ w) (o : Site d)
    (a₀ : Fin d) (side : Bool) :
    IsGridBox (faceSlab o K w a₀ side) := by
  refine gridRect_isGridBox _ fun a => ?_
  by_cases ha : a = a₀
  · simp [ha, hw]
  · simp only [ha, ↓reduceIte]
    exact Nat.mul_pos (by omega) (by omega)

private theorem le_distInf_of_coord {d : ℕ} {x y : Site d} (a : Fin d) {w : ℕ}
    (h : w ≤ (x a - y a).natAbs) :
    w ≤ distInf x y :=
  h.trans (Finset.le_sup (f := fun b : Fin d => (x b - y b).natAbs) (Finset.mem_univ a))

/-- Every site in `interiorBox o K w` (`K ≥ 3`) is at `ℓ_∞`-distance at least `w` from every site
outside `gridCube o (K * w)`. -/
theorem interiorBox_distInf_ge {d K w : ℕ} (hK : 3 ≤ K) (o : Site d)
    {x y : Site d} (hx : x ∈ interiorBox o K w) (hy : y ∉ gridCube o (K * w)) :
    w ≤ distInf x y := by
  rw [interiorBox, mem_gridRect] at hx
  rw [mem_gridCube] at hy
  have hex : ∃ a : Fin d, ¬ (o a ≤ y a ∧ y a < o a + ((K * w : ℕ) : ℤ)) := by
    by_contra hall
    exact hy fun a => by by_contra ha; exact hall ⟨a, ha⟩
  rcases hex with ⟨a, ha⟩
  have hxa := hx a
  have hKw : ((K * w : ℕ) : ℤ) = (w : ℤ) + (((K - 2) * w : ℕ) : ℤ) + (w : ℤ) := by
    have hk2 : (K - 2) + 2 = K := by omega
    calc ((K * w : ℕ) : ℤ)
        = (((K - 2 + 2) * w : ℕ) : ℤ) := by rw [hk2]
      _ = (w : ℤ) + (((K - 2) * w : ℕ) : ℤ) + (w : ℤ) := by push_cast; ring
  refine le_distInf_of_coord a ?_
  omega

/-- Every site in `faceSlab o K w a₀ side` (`K ≥ 3`) is at `ℓ_∞`-distance at least `w` from every
exterior site `y ∉ gridCube o (K * w)` that is not in the single adjacent `(K * w)`-cube
`neighborCube o (K * w) a₀ side`. -/
theorem faceSlab_distInf_ge {d K w : ℕ} (hK : 3 ≤ K) (o : Site d)
    (a₀ : Fin d) (side : Bool)
    {x y : Site d} (hx : x ∈ faceSlab o K w a₀ side)
    (hyG : y ∉ gridCube o (K * w))
    (hyN : y ∉ neighborCube o (K * w) a₀ side) :
    w ≤ distInf x y := by
  rw [faceSlab, mem_gridRect] at hx
  rw [mem_gridCube] at hyG
  rw [neighborCube, mem_gridCube] at hyN
  have hKw_split : ((K * w : ℕ) : ℤ) = (((K - 1) * w : ℕ) : ℤ) + (w : ℤ) := by
    have hk1 : (K - 1) + 1 = K := by omega
    calc ((K * w : ℕ) : ℤ) = (((K - 1 + 1) * w : ℕ) : ℤ) := by rw [hk1]
      _ = (((K - 1) * w : ℕ) : ℤ) + (w : ℤ) := by push_cast; ring
  have hKw_split2 : ((K * w : ℕ) : ℤ) = (w : ℤ) + (((K - 2) * w : ℕ) : ℤ) + (w : ℤ) := by
    have hk2 : (K - 2) + 2 = K := by omega
    calc ((K * w : ℕ) : ℤ) = (((K - 2 + 2) * w : ℕ) : ℤ) := by rw [hk2]
      _ = (w : ℤ) + (((K - 2) * w : ℕ) : ℤ) + (w : ℤ) := by push_cast; ring
  have hKm1_ge : (w : ℤ) ≤ (((K - 1) * w : ℕ) : ℤ) := by
    have : 1 * w ≤ (K - 1) * w := Nat.mul_le_mul_right w (by omega)
    exact_mod_cast (by simpa using this)
  by_cases htrans : ∃ a : Fin d, a ≠ a₀ ∧ ¬ (o a ≤ y a ∧ y a < o a + ((K * w : ℕ) : ℤ))
  · rcases htrans with ⟨a, hne, hya⟩
    have hxa := hx a
    simp only [hne, ↓reduceIte] at hxa
    refine le_distInf_of_coord a ?_
    omega
  · have htrans_all : ∀ a : Fin d, a ≠ a₀ → o a ≤ y a ∧ y a < o a + ((K * w : ℕ) : ℤ) := by
      intro a hne
      by_contra hnot
      exact htrans ⟨a, hne, hnot⟩
    have hya0_notG : ¬ (o a₀ ≤ y a₀ ∧ y a₀ < o a₀ + ((K * w : ℕ) : ℤ)) := by
      intro hya0
      apply hyG
      intro a
      by_cases ha : a = a₀
      · subst ha; exact hya0
      · exact htrans_all a ha
    have hya0_notN : ¬ ((if side then o a₀ + ((K * w : ℕ) : ℤ) else o a₀ - ((K * w : ℕ) : ℤ)) ≤ y a₀ ∧
        y a₀ < (if side then o a₀ + ((K * w : ℕ) : ℤ) else o a₀ - ((K * w : ℕ) : ℤ)) +
          ((K * w : ℕ) : ℤ)) := by
      intro hya0
      apply hyN
      intro a
      by_cases ha : a = a₀
      · subst ha; simpa using hya0
      · simpa [ha] using htrans_all a ha
    have hxa0 := hx a₀
    simp only [↓reduceIte] at hxa0
    refine le_distInf_of_coord a₀ ?_
    cases side <;> simp at hxa0 hya0_notN <;> omega

/-- Label-`0` box union inside `gridCube o (K * w)`: the central `interiorBox` together with all
single-face slabs `(a₀, side)` for which `inU a₀ side = false` (i.e. the adjacent `r`-cube is
outside `U`, so the slab receives label `0` opposite to exterior label `1`). -/
def twoLabelZeroSet {d : ℕ} (o : Site d) (K w : ℕ) (inU : Fin d → Bool → Bool) :
    Finset (Site d) :=
  interiorBox o K w ∪
    (((Finset.univ : Finset (Fin d × Bool)).filter fun p => inU p.1 p.2 = false).biUnion
      fun p => faceSlab o K w p.1 p.2)

/-- Label-`1` box union inside `gridCube o (K * w)`: all single-face slabs `(a₀, side)` for which
`inU a₀ side = true` (adjacent `r`-cube lies in `U`, so the slab receives label `1`). -/
def twoLabelOneSet {d : ℕ} (o : Site d) (K w : ℕ) (inU : Fin d → Bool → Bool) :
    Finset (Site d) :=
  (((Finset.univ : Finset (Fin d × Bool)).filter fun p => inU p.1 p.2 = true).biUnion
    fun p => faceSlab o K w p.1 p.2)

theorem twoLabelZeroSet_isSubboxUnion {d K w : ℕ} (hK : 3 ≤ K) (hw : 1 ≤ w)
    (o : Site d) (inU : Fin d → Bool → Bool) :
    IsSubboxUnion (3 ^ d) (twoLabelZeroSet o K w inU) := by
  let slabBoxes : Finset (Finset (Site d)) :=
    ((Finset.univ : Finset (Fin d × Bool)).filter fun p => inU p.1 p.2 = false).image
      fun p => faceSlab o K w p.1 p.2
  refine ⟨insert (interiorBox o K w) slabBoxes, ?_, ?_, ?_⟩
  · have h1 : (insert (interiorBox o K w) slabBoxes).card ≤ slabBoxes.card + 1 :=
      Finset.card_insert_le _ _
    have h2 : slabBoxes.card ≤ 2 * d := by
      calc slabBoxes.card
          ≤ ((Finset.univ : Finset (Fin d × Bool)).filter fun p => inU p.1 p.2 = false).card :=
            Finset.card_image_le
        _ ≤ (Finset.univ : Finset (Fin d × Bool)).card := Finset.card_filter_le _ _
        _ = 2 * d := by simp [mul_comm]
    exact (h1.trans (Nat.add_le_add_right h2 1)).trans
      (by rw [Nat.add_comm]; exact one_add_two_mul_le_three_pow d)
  · intro Q hQ
    rcases Finset.mem_insert.mp hQ with rfl | hmem
    · exact interiorBox_isGridBox hK hw o
    · rcases Finset.mem_image.mp hmem with ⟨⟨a₀, side⟩, _, rfl⟩
      exact faceSlab_isGridBox hK hw o a₀ side
  · ext x
    simp only [twoLabelZeroSet, slabBoxes, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, id_eq]
    constructor
    · rintro (hx | ⟨p, hp, hxp⟩)
      · exact ⟨interiorBox o K w, Or.inl rfl, hx⟩
      · exact ⟨faceSlab o K w p.1 p.2, Or.inr ⟨p, hp, rfl⟩, hxp⟩
    · rintro ⟨Q, rfl | ⟨p, hp, rfl⟩, hxQ⟩
      · exact Or.inl hxQ
      · exact Or.inr ⟨p, hp, hxQ⟩

theorem twoLabelOneSet_isSubboxUnion {d K w : ℕ} (hK : 3 ≤ K) (hw : 1 ≤ w)
    (o : Site d) (inU : Fin d → Bool → Bool) :
    IsSubboxUnion (3 ^ d) (twoLabelOneSet o K w inU) := by
  let slabBoxes : Finset (Finset (Site d)) :=
    ((Finset.univ : Finset (Fin d × Bool)).filter fun p => inU p.1 p.2 = true).image
      fun p => faceSlab o K w p.1 p.2
  refine ⟨slabBoxes, ?_, ?_, ?_⟩
  · have h2 : slabBoxes.card ≤ 2 * d := by
      calc slabBoxes.card
          ≤ ((Finset.univ : Finset (Fin d × Bool)).filter fun p => inU p.1 p.2 = true).card :=
            Finset.card_image_le
        _ ≤ (Finset.univ : Finset (Fin d × Bool)).card := Finset.card_filter_le _ _
        _ = 2 * d := by simp [mul_comm]
    exact h2.trans ((Nat.le_add_left (2 * d) 1).trans (one_add_two_mul_le_three_pow d))
  · intro Q hQ
    rcases Finset.mem_image.mp hQ with ⟨⟨a₀, side⟩, _, rfl⟩
    exact faceSlab_isGridBox hK hw o a₀ side
  · ext x
    simp only [twoLabelOneSet, slabBoxes, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, id_eq]
    constructor
    · rintro ⟨p, hp, hxp⟩
      exact ⟨faceSlab o K w p.1 p.2, ⟨p, hp, rfl⟩, hxp⟩
    · rintro ⟨Q, ⟨p, hp, rfl⟩, hxQ⟩
      exact ⟨p, hp, hxQ⟩

/-- Sub-grid indices `idx : Fin d → Fin K` touching two or more coordinate faces of `G`. -/
def codimTwoIndices (d K : ℕ) : Finset (Fin d → Fin K) :=
  Finset.univ.filter fun idx => 2 ≤ (bdyAxes K idx).card

private def ltAxisPairs (d : ℕ) : Finset (Fin d × Fin d) :=
  (Finset.univ ×ˢ Finset.univ).filter fun p => p.1 < p.2

private def diagAxisEmb (d : ℕ) : Fin d ↪ Fin d × Fin d where
  toFun a := (a, a)
  inj' _ _ h := (Prod.mk.inj h).1

private theorem two_mul_ltAxisPairs_card (d : ℕ) :
    2 * (ltAxisPairs d).card = d * (d - 1) := by
  let U : Finset (Fin d × Fin d) := Finset.univ ×ˢ Finset.univ
  let diag : Finset (Fin d × Fin d) := U.filter fun p => p.1 = p.2
  let off : Finset (Fin d × Fin d) := U.filter fun p => ¬ (p.1 = p.2)
  have hU_card : U.card = d * d := by simp [U]
  have hsplit1 : U.card = diag.card + off.card :=
    (Finset.card_filter_add_card_filter_not (s := U) (fun p => p.1 = p.2)).symm
  have hdiag_card : diag.card = d := by
    have heq : diag = (Finset.univ : Finset (Fin d)).map (diagAxisEmb d) := by
      ext ⟨a₁, a₂⟩
      simp only [diag, U, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_map]
      constructor
      · intro h; subst h; exact ⟨a₁, rfl⟩
      · rintro ⟨a, ha⟩
        change (a, a) = (a₁, a₂) at ha
        rcases Prod.mk.inj ha with ⟨rfl, rfl⟩
        rfl
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  let gtPairs : Finset (Fin d × Fin d) := off.filter fun p => ¬ (p.1 < p.2)
  have hlt_eq : off.filter (fun p => p.1 < p.2) = ltAxisPairs d := by
    ext ⟨a₁, a₂⟩
    simp only [off, U, ltAxisPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨_, hlt⟩; exact hlt
    · intro hlt; exact ⟨ne_of_lt hlt, hlt⟩
  have hsplit2 : off.card = (ltAxisPairs d).card + gtPairs.card := by
    rw [← hlt_eq]
    exact (Finset.card_filter_add_card_filter_not (s := off) (fun p => p.1 < p.2)).symm
  have hswap : gtPairs.card = (ltAxisPairs d).card := by
    have heq : gtPairs = (ltAxisPairs d).map (Equiv.prodComm (Fin d) (Fin d)).toEmbedding := by
      ext ⟨a₁, a₂⟩
      simp only [gtPairs, off, U, ltAxisPairs, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.prodComm_apply]
      constructor
      · rintro ⟨hne, hnlt⟩
        refine ⟨(a₂, a₁), ?_, rfl⟩
        exact lt_of_le_of_ne (not_lt.mp hnlt) (Ne.symm hne)
      · rintro ⟨⟨b₁, b₂⟩, hlt, hpair⟩
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        exact ⟨ne_of_gt hlt, not_lt_of_gt hlt⟩
    rw [heq, Finset.card_map]
  rcases d with _ | d'
  · omega
  · simp only [Nat.add_sub_cancel] at *
    have hdd : (d' + 1) * (d' + 1) = (d' + 1) + (d' + 1) * d' := by ring
    omega

/-- At most `2 * d * (d - 1) * K ^ (d - 2)` subcubes in `Fin d → Fin K` touch two or more
coordinate faces (`K ≥ 1`). -/
theorem codimTwoIndices_card_le {d K : ℕ} (hK : 1 ≤ K) :
    (codimTwoIndices d K).card ≤ 2 * d * (d - 1) * K ^ (d - 2) := by
  let cornerSlice (q : (Fin d × Fin d) × (Bool × Bool)) : Finset (Fin d → Fin K) :=
    Finset.univ.filter fun idx =>
      (idx q.1.1).1 = (if q.2.1 then K - 1 else 0) ∧
      (idx q.1.2).1 = (if q.2.2 then K - 1 else 0)
  let indexPairs : Finset ((Fin d × Fin d) × (Bool × Bool)) :=
    ltAxisPairs d ×ˢ (Finset.univ : Finset (Bool × Bool))
  have hcover : codimTwoIndices d K ⊆ indexPairs.biUnion cornerSlice := by
    intro idx hidx
    simp only [codimTwoIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
    rcases Finset.one_lt_card.mp (by omega : 1 < (bdyAxes K idx).card) with
      ⟨a₁, ha₁, a₂, ha₂, hne⟩
    have hsub : ∀ a ∈ bdyAxes K idx,
        ∃ b : Bool, (idx a).1 = (if b then K - 1 else 0) := by
      intro a ha
      simp only [bdyAxes, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rcases ha with h0 | htop
      · exact ⟨false, by simp [h0]⟩
      · exact ⟨true, by simp; omega⟩
    rcases hsub a₁ ha₁ with ⟨b₁, hb₁⟩
    rcases hsub a₂ ha₂ with ⟨b₂, hb₂⟩
    rw [Finset.mem_biUnion]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨((a₁, a₂), (b₁, b₂)), ?_, ?_⟩
      · simp [indexPairs, ltAxisPairs, hlt]
      · simp [cornerSlice, hb₁, hb₂]
    · refine ⟨((a₂, a₁), (b₂, b₁)), ?_, ?_⟩
      · simp [indexPairs, ltAxisPairs, hgt]
      · simp [cornerSlice, hb₁, hb₂]
  have hslice_le : ∀ q ∈ indexPairs, (cornerSlice q).card ≤ K ^ (d - 2) := by
    rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hq
    have hlt : a₁ < a₂ := by
      simp only [indexPairs, Finset.mem_product, ltAxisPairs, Finset.mem_filter] at hq
      exact hq.1.2
    have hne : a₁ ≠ a₂ := ne_of_lt hlt
    let rem : Finset (Fin d) := (Finset.univ.erase a₁).erase a₂
    have hrem_card : rem.card = d - 2 := by
      have hm2 : a₂ ∈ (Finset.univ : Finset (Fin d)).erase a₁ :=
        Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ a₂⟩
      rw [Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem (Finset.mem_univ a₁),
        Finset.card_univ, Fintype.card_fin]
      omega
    let proj (idx : Fin d → Fin K) : rem → Fin K := fun a => idx a.1
    have hinj : Set.InjOn proj (cornerSlice ((a₁, a₂), (b₁, b₂)) : Set (Fin d → Fin K)) := by
      intro idx₁ h₁ idx₂ h₂ hproj
      simp only [Finset.mem_coe, cornerSlice, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      funext a
      by_cases ha1 : a = a₁
      · subst ha1; ext; omega
      · by_cases ha2 : a = a₂
        · subst ha2; ext; omega
        · have hmem : a ∈ rem :=
            Finset.mem_erase.mpr ⟨ha2, Finset.mem_erase.mpr ⟨ha1, Finset.mem_univ a⟩⟩
          exact congrFun hproj ⟨a, hmem⟩
    calc (cornerSlice ((a₁, a₂), (b₁, b₂))).card
        = ((cornerSlice ((a₁, a₂), (b₁, b₂))).image proj).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (rem → Fin K)).card := Finset.card_le_univ _
      _ = K ^ (d - 2) := by simp [hrem_card]
  have hpairs_card : indexPairs.card = 4 * (ltAxisPairs d).card := by
    simp [indexPairs, mul_comm]
  calc (codimTwoIndices d K).card
      ≤ (indexPairs.biUnion cornerSlice).card := Finset.card_le_card hcover
    _ ≤ ∑ q ∈ indexPairs, (cornerSlice q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ indexPairs, K ^ (d - 2) := Finset.sum_le_sum hslice_le
    _ = indexPairs.card * K ^ (d - 2) := by simp
    _ = 2 * (2 * (ltAxisPairs d).card) * K ^ (d - 2) := by rw [hpairs_card]; ring
    _ = 2 * d * (d - 1) * K ^ (d - 2) := by rw [two_mul_ltAxisPairs_card]; ring

/-- Union of all codimension-2 hole subcubes of side `w` inside `gridCube o (K * w)`. -/
def codimTwoHoleSet {d : ℕ} (o : Site d) (K w : ℕ) : Finset (Site d) :=
  (codimTwoIndices d K).biUnion fun idx => subCube o w idx

/-- Exact disjoint decomposition of `gridCube o (K * w)` (`K ≥ 3`, `w ≥ 1`) into `twoLabelZeroSet`,
`codimTwoHoleSet`, and `twoLabelOneSet`. -/
theorem gridCube_eq_twoLabel_union_holes {d K w : ℕ} (hK : 3 ≤ K) (hw : 1 ≤ w)
    (o : Site d) (inU : Fin d → Bool → Bool) :
    gridCube o (K * w) =
      twoLabelZeroSet o K w inU ∪ codimTwoHoleSet o K w ∪ twoLabelOneSet o K w inU ∧
    Disjoint (twoLabelZeroSet o K w inU) (twoLabelOneSet o K w inU) ∧
    Disjoint (codimTwoHoleSet o K w) (twoLabelOneSet o K w inU) ∧
    Disjoint (twoLabelZeroSet o K w inU) (codimTwoHoleSet o K w) := by
  have hKw_split1 : ((K * w : ℕ) : ℤ) = (((K - 1) * w : ℕ) : ℤ) + (w : ℤ) := by
    have hk1 : (K - 1) + 1 = K := by omega
    calc ((K * w : ℕ) : ℤ) = (((K - 1 + 1) * w : ℕ) : ℤ) := by rw [hk1]
      _ = (((K - 1) * w : ℕ) : ℤ) + (w : ℤ) := by push_cast; ring
  have hKw_split2 : ((K * w : ℕ) : ℤ) = (w : ℤ) + (((K - 2) * w : ℕ) : ℤ) + (w : ℤ) := by
    have hk2 : (K - 2) + 2 = K := by omega
    calc ((K * w : ℕ) : ℤ) = (((K - 2 + 2) * w : ℕ) : ℤ) := by rw [hk2]
      _ = (w : ℤ) + (((K - 2) * w : ℕ) : ℤ) + (w : ℤ) := by push_cast; ring
  have hKm1_ge : (w : ℤ) ≤ (((K - 1) * w : ℕ) : ℤ) := by
    have : 1 * w ≤ (K - 1) * w := Nat.mul_le_mul_right w (by omega)
    exact_mod_cast (by simpa using this)
  have hint_disj_slab : ∀ (a₀ : Fin d) (s : Bool) (x : Site d),
      x ∈ interiorBox o K w → x ∈ faceSlab o K w a₀ s → False := by
    intro a₀ s x hxi hxf
    rw [interiorBox, mem_gridRect] at hxi
    rw [faceSlab, mem_gridRect] at hxf
    have h1 := hxi a₀
    have h2 := hxf a₀
    simp only [↓reduceIte] at h2
    cases s <;> simp at h2 <;> omega
  have hslab_disj_slab : ∀ (a₀ a₁ : Fin d) (s₀ s₁ : Bool) (x : Site d),
      (a₀, s₀) ≠ (a₁, s₁) → x ∈ faceSlab o K w a₀ s₀ → x ∈ faceSlab o K w a₁ s₁ → False := by
    intro a₀ a₁ s₀ s₁ x hne h0 h1
    rw [faceSlab, mem_gridRect] at h0 h1
    by_cases ha : a₀ = a₁
    · subst ha
      have hs : s₀ ≠ s₁ := fun hs => hne (by rw [hs])
      have hx0 := h0 a₀; have hx1 := h1 a₀
      simp only [↓reduceIte] at hx0 hx1
      cases s₀ <;> cases s₁ <;> simp at hs hx0 hx1 <;> omega
    · have hx0 := h0 a₁; have hx1 := h1 a₁
      simp only [Ne.symm ha, ↓reduceIte] at hx0 hx1
      cases s₁ <;> simp at hx1 <;> omega
  have hsub_bdy_out : ∀ (idx : Fin d → Fin K) (a : Fin d) (x : Site d),
      x ∈ subCube o w idx → a ∈ bdyAxes K idx →
        ¬ (o a + (w : ℤ) ≤ x a ∧ x a < o a + (w : ℤ) + (((K - 2) * w : ℕ) : ℤ)) := by
    intro idx a x hx hbdy
    rw [subCube, mem_gridCube] at hx
    have hxa := hx a
    simp only [bdyAxes, Finset.mem_filter, Finset.mem_univ, true_and] at hbdy
    rcases hbdy with h0 | htop
    · simp only [h0, Nat.cast_zero, mul_zero, add_zero] at hxa
      omega
    · have hmul : (w : ℤ) * ((idx a).1 : ℤ) = (((K - 1) * w : ℕ) : ℤ) := by
        have hk : (idx a).1 = K - 1 := by omega
        rw [hk]; push_cast; ring
      rw [hmul] at hxa
      omega
  have hint_disj_hole : ∀ x : Site d, x ∈ interiorBox o K w → x ∈ codimTwoHoleSet o K w → False := by
    intro x hxi hxh
    rw [codimTwoHoleSet, Finset.mem_biUnion] at hxh
    rcases hxh with ⟨idx, hidx, hxsub⟩
    simp only [codimTwoIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
    rcases Finset.card_pos.mp (by omega : 0 < (bdyAxes K idx).card) with ⟨a, ha⟩
    rw [interiorBox, mem_gridRect] at hxi
    exact hsub_bdy_out idx a x hxsub ha (hxi a)
  have hslab_disj_hole : ∀ (a₀ : Fin d) (s : Bool) (x : Site d),
      x ∈ faceSlab o K w a₀ s → x ∈ codimTwoHoleSet o K w → False := by
    intro a₀ s x hxf hxh
    rw [codimTwoHoleSet, Finset.mem_biUnion] at hxh
    rcases hxh with ⟨idx, hidx, hxsub⟩
    simp only [codimTwoIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
    rcases Finset.one_lt_card.mp (by omega : 1 < (bdyAxes K idx).card) with
      ⟨a₁, ha₁, a₂, ha₂, hne⟩
    rw [faceSlab, mem_gridRect] at hxf
    by_cases h1 : a₁ = a₀
    · have h2 : a₂ ≠ a₀ := fun h => hne (h1.trans h.symm)
      have hx2 := hxf a₂
      simp only [h2, ↓reduceIte] at hx2
      exact hsub_bdy_out idx a₂ x hxsub ha₂ hx2
    · have hx1 := hxf a₁
      simp only [h1, ↓reduceIte] at hx1
      exact hsub_bdy_out idx a₁ x hxsub ha₁ hx1
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x
    constructor
    · intro hxG
      rw [mem_gridCube] at hxG
      have hdiv : ∀ a : Fin d,
          let q := ((x a - o a) / (w : ℤ)).toNat
          q < K ∧ o a + (w : ℤ) * (q : ℤ) ≤ x a ∧ x a < o a + (w : ℤ) * (q : ℤ) + (w : ℤ) := by
        intro a
        have hxa := hxG a
        have hw_pos : (0 : ℤ) < (w : ℤ) := by omega
        have hnn : 0 ≤ (x a - o a) / (w : ℤ) := Int.ediv_nonneg (by omega) hw_pos.le
        have hq_eq : (((x a - o a) / (w : ℤ)).toNat : ℤ) = (x a - o a) / (w : ℤ) :=
          Int.toNat_of_nonneg hnn
        have hmod_nn : 0 ≤ (x a - o a) % (w : ℤ) := Int.emod_nonneg _ hw_pos.ne'
        have hmod_lt : (x a - o a) % (w : ℤ) < (w : ℤ) := Int.emod_lt_of_pos _ hw_pos
        have hdecomp := Int.mul_ediv_add_emod (x a - o a) (w : ℤ)
        have hq_lt_Z : (x a - o a) / (w : ℤ) < (K : ℤ) := by
          by_contra hge
          have hge' : (K : ℤ) ≤ (x a - o a) / (w : ℤ) := by omega
          have hmul : (w : ℤ) * (K : ℤ) ≤ (w : ℤ) * ((x a - o a) / (w : ℤ)) :=
            Int.mul_le_mul_of_nonneg_left hge' hw_pos.le
          have hKwZ : (w : ℤ) * (K : ℤ) = ((K * w : ℕ) : ℤ) := by push_cast; ring
          omega
        have hmul_eq : (w : ℤ) * (((x a - o a) / (w : ℤ)).toNat : ℤ) =
            (w : ℤ) * ((x a - o a) / (w : ℤ)) := by rw [hq_eq]
        exact ⟨by omega, by omega, by omega⟩
      let idx : Fin d → Fin K := fun a => ⟨((x a - o a) / (w : ℤ)).toNat, (hdiv a).1⟩
      have hx_sub : x ∈ subCube o w idx := by
        rw [subCube, mem_gridCube]
        intro a
        exact ⟨(hdiv a).2.1, (hdiv a).2.2⟩
      have hmid_of_not_bdy : ∀ a : Fin d, a ∉ bdyAxes K idx →
          o a + (w : ℤ) ≤ x a ∧ x a < o a + (w : ℤ) + (((K - 2) * w : ℕ) : ℤ) := by
        intro a hnot
        simp only [bdyAxes, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
        have hq1 : 1 ≤ (idx a).1 := by omega
        have hq2 : (idx a).1 + 1 ≤ K - 1 := by have := (idx a).2; omega
        have hlo : (w : ℤ) * 1 ≤ (w : ℤ) * ((idx a).1 : ℤ) :=
          Int.mul_le_mul_of_nonneg_left (by exact_mod_cast hq1) (by omega)
        have hhi : (w : ℤ) * ((idx a).1 : ℤ) + (w : ℤ) ≤ (w : ℤ) + (((K - 2) * w : ℕ) : ℤ) := by
          have h1 : (idx a).1 + 1 ≤ (K - 2) + 1 := by omega
          have h2 : w * ((idx a).1 + 1) ≤ w * ((K - 2) + 1) := Nat.mul_le_mul_left w h1
          have h3 : ((w * ((idx a).1 + 1) : ℕ) : ℤ) ≤ ((w * ((K - 2) + 1) : ℕ) : ℤ) := by
            exact_mod_cast h2
          push_cast at h3 ⊢
          linarith
        have hxa := (hdiv a).2
        change o a + (w : ℤ) * ((idx a).1 : ℤ) ≤ x a ∧
          x a < o a + (w : ℤ) * ((idx a).1 : ℤ) + (w : ℤ) at hxa
        omega
      by_cases hc0 : (bdyAxes K idx).card = 0
      · have hemp : bdyAxes K idx = ∅ := Finset.card_eq_zero.mp hc0
        have hxi : x ∈ interiorBox o K w := by
          rw [interiorBox, mem_gridRect]
          intro a
          exact hmid_of_not_bdy a (by simp [hemp])
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
          (Or.inl (Finset.mem_union.mpr (Or.inl hxi)))))
      · by_cases hc1 : (bdyAxes K idx).card = 1
        · rcases Finset.card_eq_one.mp hc1 with ⟨a₀, ha₀_eq⟩
          have ha₀_mem : a₀ ∈ bdyAxes K idx := by simp [ha₀_eq]
          simp only [bdyAxes, Finset.mem_filter, Finset.mem_univ, true_and] at ha₀_mem
          let side : Bool := decide ((idx a₀).1 + 1 = K)
          have hxf : x ∈ faceSlab o K w a₀ side := by
            rw [faceSlab, mem_gridRect]
            intro a
            by_cases ha : a = a₀
            · subst ha
              simp only [↓reduceIte]
              have hxa := (hdiv a).2
              change o a + (w : ℤ) * ((idx a).1 : ℤ) ≤ x a ∧
                x a < o a + (w : ℤ) * ((idx a).1 : ℤ) + (w : ℤ) at hxa
              rcases ha₀_mem with h0 | htop
              · have hs : side = false := by simp [side, h0]; omega
                simp only [hs, Bool.false_eq_true, ↓reduceIte]
                simp only [h0, Nat.cast_zero, mul_zero, add_zero] at hxa
                exact hxa
              · have hs : side = true := by simp [side, htop]
                simp only [hs, ↓reduceIte]
                have hmul : (w : ℤ) * ((idx a).1 : ℤ) = (((K - 1) * w : ℕ) : ℤ) := by
                  have hk : (idx a).1 = K - 1 := by omega
                  rw [hk]; push_cast; ring
                rw [hmul] at hxa
                exact hxa
            · simp only [ha, ↓reduceIte]
              exact hmid_of_not_bdy a (by simp [ha₀_eq, ha])
          cases hU : inU a₀ side
          · refine Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl ?_)))
            refine Finset.mem_union.mpr (Or.inr ?_)
            rw [Finset.mem_biUnion]
            exact ⟨(a₀, side), by simp [hU], hxf⟩
          · refine Finset.mem_union.mpr (Or.inr ?_)
            rw [twoLabelOneSet, Finset.mem_biUnion]
            exact ⟨(a₀, side), by simp [hU], hxf⟩
        · have hc2 : 2 ≤ (bdyAxes K idx).card := by omega
          have hxh : x ∈ codimTwoHoleSet o K w := by
            rw [codimTwoHoleSet, Finset.mem_biUnion]
            exact ⟨idx, by simp [codimTwoIndices, hc2], hx_sub⟩
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hxh)))
    · intro hx
      rw [mem_gridCube]
      rcases Finset.mem_union.mp hx with h0H | h1
      · rcases Finset.mem_union.mp h0H with h0 | hH
        · rcases Finset.mem_union.mp h0 with hxi | hxf
          · rw [interiorBox, mem_gridRect] at hxi
            intro a; have := hxi a; omega
          · rw [Finset.mem_biUnion] at hxf
            rcases hxf with ⟨⟨a₀, s⟩, _, hxf⟩
            rw [faceSlab, mem_gridRect] at hxf
            intro a; have := hxf a
            by_cases ha : a = a₀
            · subst ha; cases s <;> simp at this <;> omega
            · simp [ha] at this; omega
        · rw [codimTwoHoleSet, Finset.mem_biUnion] at hH
          rcases hH with ⟨idx, _, hxsub⟩
          rw [subCube, mem_gridCube] at hxsub
          intro a
          have hxa := hxsub a
          have hw0 : 0 ≤ (w : ℤ) * ((idx a).1 : ℤ) :=
            Int.mul_nonneg (by omega) (Nat.cast_nonneg _)
          have hle : (w : ℤ) * ((idx a).1 : ℤ) + (w : ℤ) ≤ ((K * w : ℕ) : ℤ) := by
            have h1 : w * ((idx a).1 + 1) ≤ K * w := by
              rw [Nat.mul_comm K w]
              exact Nat.mul_le_mul_left w (idx a).2
            have h2 : ((w * ((idx a).1 + 1) : ℕ) : ℤ) ≤ ((K * w : ℕ) : ℤ) := by
              exact_mod_cast h1
            have h3 : ((w * ((idx a).1 + 1) : ℕ) : ℤ) = (w : ℤ) * ((idx a).1 : ℤ) + (w : ℤ) := by
              push_cast; ring
            linarith
          omega
      · rw [twoLabelOneSet, Finset.mem_biUnion] at h1
        rcases h1 with ⟨⟨a₀, s⟩, _, hxf⟩
        rw [faceSlab, mem_gridRect] at hxf
        intro a; have := hxf a
        by_cases ha : a = a₀
        · subst ha; cases s <;> simp at this <;> omega
        · simp [ha] at this; omega
  · rw [Finset.disjoint_left]
    intro x hx0 hx1
    rw [twoLabelOneSet, Finset.mem_biUnion] at hx1
    rcases hx1 with ⟨⟨a₁, s₁⟩, hp1, hx1⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1
    rcases Finset.mem_union.mp hx0 with hxi | hx0
    · exact hint_disj_slab a₁ s₁ x hxi hx1
    · rw [Finset.mem_biUnion] at hx0
      rcases hx0 with ⟨⟨a₀, s₀⟩, hp0, hx0⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp0
      have hne : (a₀, s₀) ≠ (a₁, s₁) := by
        intro heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rw [hp0] at hp1; cases hp1
      exact hslab_disj_slab a₀ a₁ s₀ s₁ x hne hx0 hx1
  · rw [Finset.disjoint_left]
    intro x hxh hx1
    rw [twoLabelOneSet, Finset.mem_biUnion] at hx1
    rcases hx1 with ⟨⟨a₁, s₁⟩, _, hx1⟩
    exact hslab_disj_hole a₁ s₁ x hx1 hxh
  · rw [Finset.disjoint_left]
    intro x hx0 hxh
    rcases Finset.mem_union.mp hx0 with hxi | hx0
    · exact hint_disj_hole x hxi hxh
    · rw [Finset.mem_biUnion] at hx0
      rcases hx0 with ⟨⟨a₀, s₀⟩, _, hx0⟩
      exact hslab_disj_hole a₀ s₀ x hx0 hxh

end TruthMines.HigherDimAreaLaw
