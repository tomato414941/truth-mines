import TruthMines.AndrewsCurtisConjecture.FoxHybridTowerParametricBounds

/-!
# Negative-Exponent Reflection Quadrants: Uniform Fox `L¹` Drops, Chiral Span Preservation, and the Four-Vertex `X2` Orbit

Extends our positive-quadrant Fox-Jacobian theory across the orientation-reversing reflection duals
of the Akbulut–Kirby tower (`AK(-(n + 2)) ~_{AC} AK(n + 1)`) and the unimodular Twisted
Baumslag–Solitar tower (`T(-(a + 4), b; 3, 1) ~_{AC} T(a + 1, b; 3, 1)`), uncovering a structural
dichotomy between `L¹` conjugation drops and chiral Newton-polygon preservation:

1. **Parametric Negative Akbulut–Kirby Tower `AK(-(n + 2))` (`∀ n : ℕ`, `AK(-4) ~_{AC} AK(3)` at `n = 2`)**:
   - `l1Norm_foxDetAb_akbulutKirby_neg_add_two`: `l1Norm (foxDetAb (akbulutKirby (-(n + 2)))) = 2 * n + 5`
     (`= 9` on `AK(-4)`, a uniform `+2` jump above `L¹(AK(n + 1)) = 2 * n + 3`).
   - `newtonSpan_foxDetAb_akbulutKirby_neg_add_two`: `(newtonSpan 0, newtonSpan 1) = (n + 3, n + 2)`
     (`= (5, 4)` on `AK(-4)`).
   - `akbulutKirby_reflection_fox_asymmetry`: For all `n : ℕ`, `AK(-(n + 2)) ~_{AC} AK(n + 1)` in
     rank 2 (`s = 0`), yet `AK(-(n + 2))` is strictly separated from both `AK(n + 1)` and
     `applyAut autSwap (AK(-(n + 2)))` under `TwoSidedNielsenEquiv` after **arbitrary** `s`-fold
     stabilization (`∀ s : ℕ`).

2. **Uniform `-4` Fox `L¹` Drop with Chiral Span `(a + 5, b + 2)` Preservation on `T(-(a + 4), b; 3, 1)`**:
   - `l1Norm_foxDetAb_twistedBSTower_neg_add_four` & `newtonSpan_foxDetAb_twistedBSTower_neg_add_four`:
     Across **all `a b : ℕ`** (handling interior multiplicity-`2` lattice overlaps at `(0, 1)` for
     `a ≥ 1, b ≥ 1` via `support_and_l1Norm_sub_of_nonneg_disjoint`),
     `l1Norm (foxDetAb (twistedBSTower (-(a + 4)) b 3 1)) = 2 * a + 2 * b + 5` while
     `(newtonSpan 0, newtonSpan 1) = (a + 5, b + 2)`.
   - `twistedBSTower_reflection_uniform_fox_drop`: Every `T(a + 1, b; 3, 1)` (`L¹ = 2a + 2b + 9`)
     is rank-2 `ACEquiv` to `T(-(a + 4), b; 3, 1)` (`L¹ = 2a + 2b + 5`), dropping `L¹` by `4`
     while preserving both chiral Newton-polygon spans `(a + 5, b + 2)` and separating the
     reflection pair under `s`-stabilized `TwoSidedNielsenEquiv` for all `s : ℕ`.

3. **Complete Four-Vertex Reflection Orbit of `X2 = T(1, 2; 3, 1)` (`four_vertex_reflection_orbit_length14CensusX2`)**:
   - Certifies that all four length-14 reflection vertices
     `{T(1, 2; 3, 1), T(-4, 2; 3, 1), T(1, -3; 3, 1), T(-4, -3; 3, 1)}` are mutually `ACEquiv` in
     rank 2 and share chiral Newton span `(5, 4)`, yet have `L¹` norms `(13, 9, 9, 9)` and pairwise
     monomial-orbit distances `(6, 10, 12, 4, 8, 6)`, separating **all 6 pairs** under
     `s`-stabilized `TwoSidedNielsenEquiv` (`∀ s : ℕ`) and forcing pairwise rank-2 `peak × AC3`
     lower bounds `(3, 5, 6, 2, 4, 3)`.
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

noncomputable section

/-! ### Section 1: Parametric Negative Akbulut–Kirby Tower `AK(-(n + 2))` (`∀ n : ℕ`) -/

def akNegPosPart (n : ℕ) : AbGroupRing 2 :=
  (∑ i ∈ Finset.range (n + 2), MonoidAlgebra.single (abPt (-(i : ℤ)) (-1)) 1) +
  MonoidAlgebra.single (abPt 1 0) 1

def akNegNegPart (n : ℕ) : AbGroupRing 2 :=
  (∑ j ∈ Finset.range (n + 1), MonoidAlgebra.single (abPt (-((n : ℤ) + 2)) j) 1) +
  MonoidAlgebra.single (abPt (-((n : ℤ) + 1)) ((n : ℤ) + 1)) 1

private lemma abHom_genX_nat_neg (k : ℕ) : abHom 2 (genX ^ k) = abPt k 0 := by
  induction k with
  | zero => simp [abPt_zero_zero]
  | succ m ih => rw [pow_succ, map_mul, ih, abHom_two_genX, abPt_mul]; push_cast; rfl

private lemma abHom_genX_inv_nat_neg (k : ℕ) : abHom 2 ((genX ^ k)⁻¹) = abPt (-(k : ℤ)) 0 := by
  rw [map_inv, abHom_genX_nat_neg]
  apply mul_left_cancel (a := abPt k 0)
  rw [mul_inv_cancel, abPt_mul, add_neg_cancel, add_zero, abPt_zero_zero]

private lemma abHom_genY_nat_neg (k : ℕ) : abHom 2 (genY ^ k) = abPt 0 k := by
  induction k with
  | zero => simp [abPt_zero_zero]
  | succ m ih => rw [pow_succ, map_mul, ih, abHom_two_genY, abPt_mul]; push_cast; rfl

private lemma abHom_genY_inv_nat_neg (k : ℕ) : abHom 2 ((genY ^ k)⁻¹) = abPt 0 (-(k : ℤ)) := by
  rw [map_inv, abHom_genY_nat_neg]
  apply mul_left_cancel (a := abPt 0 k)
  rw [mul_inv_cancel, abPt_mul, add_zero, add_neg_cancel, abPt_zero_zero]

private lemma foxDerivAb_genX_nat_neg (k : ℕ) :
    foxDerivAb 0 (genX ^ k) = ∑ i ∈ Finset.range k, MonoidAlgebra.single (abPt i 0) 1 ∧
    foxDerivAb 1 (genX ^ k) = 0 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, foxDerivAb_mul, foxDerivAb_mul, ih.1, ih.2]
    have h0 : foxDerivAb 0 (genX : FreeGroup (Fin 2)) = 1 := foxDerivAb_of 0 0
    have h1 : foxDerivAb 1 (genX : FreeGroup (Fin 2)) = 0 := foxDerivAb_of 1 0
    rw [h0, h1, mul_one, mul_zero, add_zero, abOf_eq_single, abHom_genX_nat_neg,
      Finset.sum_range_succ]
    exact ⟨rfl, rfl⟩

private lemma foxDerivAb_genX_inv_nat_neg (k : ℕ) :
    foxDerivAb 0 ((genX ^ k)⁻¹) =
      - ∑ i ∈ Finset.range k, MonoidAlgebra.single (abPt (-((i : ℤ) + 1)) 0) 1 ∧
    foxDerivAb 1 ((genX ^ k)⁻¹) = 0 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hInv : (genX ^ (m + 1))⁻¹ = (genX ^ m)⁻¹ * genX⁻¹ := by group
    rw [hInv, foxDerivAb_mul, foxDerivAb_mul, ih.1, ih.2, foxDerivAb_inv, foxDerivAb_inv]
    have h0 : foxDerivAb 0 (genX : FreeGroup (Fin 2)) = 1 := foxDerivAb_of 0 0
    have h1 : foxDerivAb 1 (genX : FreeGroup (Fin 2)) = 0 := foxDerivAb_of 1 0
    rw [h0, h1, mul_one, mul_zero, neg_zero, mul_zero, add_zero,
      abOf_eq_single, abOf_eq_single, abHom_genX_inv_nat_neg, abHom_two_genX_inv,
      Finset.sum_range_succ, neg_add, mul_neg, MonoidAlgebra.single_mul_single, abPt_mul]
    have ha : -(m : ℤ) + -1 = -((m : ℤ) + 1) := by omega
    rw [ha, add_zero]
    exact ⟨rfl, rfl⟩

private lemma foxDerivAb_genY_nat_neg (k : ℕ) :
    foxDerivAb 0 (genY ^ k) = 0 ∧
    foxDerivAb 1 (genY ^ k) = ∑ j ∈ Finset.range k, MonoidAlgebra.single (abPt 0 j) 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, foxDerivAb_mul, foxDerivAb_mul, ih.1, ih.2]
    have h0 : foxDerivAb 0 (genY : FreeGroup (Fin 2)) = 0 := foxDerivAb_of 0 1
    have h1 : foxDerivAb 1 (genY : FreeGroup (Fin 2)) = 1 := foxDerivAb_of 1 1
    rw [h0, h1, mul_zero, add_zero, mul_one, abOf_eq_single, abHom_genY_nat_neg,
      Finset.sum_range_succ]
    exact ⟨rfl, rfl⟩

private lemma foxDerivAb_genY_inv_nat_neg (k : ℕ) :
    foxDerivAb 0 ((genY ^ k)⁻¹) = 0 ∧
    foxDerivAb 1 ((genY ^ k)⁻¹) =
      - ∑ j ∈ Finset.range k, MonoidAlgebra.single (abPt 0 (-((j : ℤ) + 1))) 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hInv : (genY ^ (m + 1))⁻¹ = (genY ^ m)⁻¹ * genY⁻¹ := by group
    rw [hInv, foxDerivAb_mul, foxDerivAb_mul, ih.1, ih.2, foxDerivAb_inv, foxDerivAb_inv]
    have h0 : foxDerivAb 0 (genY : FreeGroup (Fin 2)) = 0 := foxDerivAb_of 0 1
    have h1 : foxDerivAb 1 (genY : FreeGroup (Fin 2)) = 1 := foxDerivAb_of 1 1
    rw [h0, h1, mul_zero, neg_zero, mul_zero, add_zero, mul_one,
      abOf_eq_single, abOf_eq_single, abHom_genY_inv_nat_neg, abHom_two_genY_inv,
      Finset.sum_range_succ, neg_add, mul_neg, MonoidAlgebra.single_mul_single, abPt_mul]
    have hb : -(m : ℤ) + -1 = -((m : ℤ) + 1) := by omega
    rw [zero_add, hb]
    exact ⟨rfl, rfl⟩

private def akRel1Word : WordTwo := [letX, letY, letX, letYi, letXi, letYi]

private lemma eval_akRel1Word (m : ℤ) : evalWord akRel1Word = (akbulutKirby m) 1 := by
  change (genX * (genY * (genX * (genY⁻¹ * (genX⁻¹ * (genY⁻¹ * 1)))))) = _
  dsimp only [akbulutKirby, Matrix.cons_val_one, Matrix.cons_val_zero]
  group

private lemma foxDerivAb_akRel1Word :
    foxDerivAb 0 (evalWord akRel1Word) =
      MonoidAlgebra.single (abPt 0 0) 1 - MonoidAlgebra.single (abPt 1 0) 1 +
        MonoidAlgebra.single (abPt 1 1) 1 ∧
    foxDerivAb 1 (evalWord akRel1Word) =
      -MonoidAlgebra.single (abPt 1 (-1)) 1 + MonoidAlgebra.single (abPt 1 0) 1 -
        MonoidAlgebra.single (abPt 2 0) 1 := by
  rcases evalWordFox2_sound akRel1Word with ⟨_, h0, h1⟩
  have hEv0 : (evalWordFox2 akRel1Word).2.1 = [((0, 0), 1), ((1, 0), -1), ((1, 1), 1)] := by decide
  have hEv1 : (evalWordFox2 akRel1Word).2.2 = [((1, -1), -1), ((1, 0), 1), ((2, 0), -1)] := by decide
  rw [h0, h1, hEv0, hEv1]
  dsimp only [toAb2]
  have hNeg : ∀ a b : ℤ,
      MonoidAlgebra.single (abPt a b) (-1 : ℤ) = -MonoidAlgebra.single (abPt a b) 1 :=
    fun a b => by apply MonoidAlgebra.ext; ext x; simp [MonoidAlgebra.coeff_single]
  rw [hNeg 1 0, hNeg 1 (-1), hNeg 2 0]
  exact ⟨by abel, by abel⟩

private lemma tele_ak_neg_x (M : ℕ) :
    (∑ i ∈ Finset.range (M + 1), MonoidAlgebra.single (abPt (-((i : ℤ) + 1)) 0) (1 : ℤ)) *
      (MonoidAlgebra.single (abPt 1 0) 1 - MonoidAlgebra.single (abPt 2 0) 1) =
    MonoidAlgebra.single (abPt (-((M : ℤ))) 0) 1 - MonoidAlgebra.single (abPt 1 0) 1 := by
  induction M with
  | zero =>
    have h0 : Finset.range (0 + 1) = {0} := rfl
    rw [h0, Finset.sum_singleton, Nat.cast_zero, zero_add, neg_zero, mul_sub,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, abPt_mul, abPt_mul, mul_one]
    have h1 : (-1 : ℤ) + 1 = 0 := rfl
    have h2 : (-1 : ℤ) + 2 = 1 := rfl
    have hz : (0 : ℤ) + 0 = 0 := rfl
    rw [h1, h2, hz]
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih, mul_sub,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, abPt_mul, abPt_mul, mul_one]
    have h1 : -(((k + 1 : ℕ) : ℤ) + 1) + 1 = -(k : ℤ) - 1 := by push_cast; omega
    have h2 : -(((k + 1 : ℕ) : ℤ) + 1) + 2 = -(k : ℤ) := by push_cast; omega
    have h3 : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 := by push_cast; omega
    have hz : (0 : ℤ) + 0 = 0 := rfl
    rw [h1, h2, h3, hz]; abel

private lemma tele_ak_neg_y (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), MonoidAlgebra.single (abPt 0 j) (1 : ℤ)) *
      (MonoidAlgebra.single (abPt 1 0) 1 - MonoidAlgebra.single (abPt 1 1) 1) =
    MonoidAlgebra.single (abPt 1 0) 1 - MonoidAlgebra.single (abPt 1 ((n : ℤ) + 1)) 1 := by
  induction n with
  | zero =>
    have h0 : Finset.range (0 + 1) = {0} := rfl
    rw [h0, Finset.sum_singleton, Nat.cast_zero, zero_add, mul_sub,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, abPt_mul, abPt_mul, mul_one]
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih, mul_sub,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, abPt_mul, abPt_mul, mul_one]
    have h1 : (0 : ℤ) + 1 = 1 := rfl
    have h2 : ((k + 1 : ℕ) : ℤ) + 0 = (k : ℤ) + 1 := by push_cast; omega
    have h3 : ((k + 1 : ℕ) : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) + 1 := rfl
    rw [h1, h2]; abel

theorem foxDetAb_akbulutKirby_neg_add_two_eq (n : ℕ) :
    foxDetAb (akbulutKirby (-((n : ℤ) + 2))) = akNegPosPart n - akNegNegPart n := by
  have hR0 : (akbulutKirby (-((n : ℤ) + 2))) 0 = (genX ^ (n + 2))⁻¹ * genY ^ (n + 1) := by
    dsimp only [akbulutKirby, Matrix.cons_val_zero]
    have h1 : -((n : ℤ) + 2) = -(((n + 2 : ℕ) : ℤ)) := by push_cast; omega
    have h2 : -((n : ℤ) + 2) + 1 = -(((n + 1 : ℕ) : ℤ)) := by push_cast; omega
    rw [h2, h1, zpow_neg, zpow_neg, inv_inv, zpow_natCast, zpow_natCast]
  have hR1 : (akbulutKirby (-((n : ℤ) + 2))) 1 = evalWord akRel1Word :=
    (eval_akRel1Word (-((n : ℤ) + 2))).symm
  rw [foxDetAb_two, hR0, hR1, foxDerivAb_mul, foxDerivAb_mul,
    (foxDerivAb_genX_inv_nat_neg (n + 2)).1, (foxDerivAb_genX_inv_nat_neg (n + 2)).2,
    (foxDerivAb_genY_nat_neg (n + 1)).1, (foxDerivAb_genY_nat_neg (n + 1)).2,
    foxDerivAb_akRel1Word.1, foxDerivAb_akRel1Word.2,
    abOf_eq_single, abHom_genX_inv_nat_neg (n + 2)]
  simp only [mul_zero, add_zero, zero_add]
  let Sx : AbGroupRing 2 :=
    ∑ i ∈ Finset.range (n + 2), MonoidAlgebra.single (abPt (-((i : ℤ) + 1)) 0) 1
  let Sy : AbGroupRing 2 := ∑ j ∈ Finset.range (n + 1), MonoidAlgebra.single (abPt 0 j) 1
  have hFirst :
      (-Sx) * (-MonoidAlgebra.single (abPt 1 (-1)) 1 + MonoidAlgebra.single (abPt 1 0) 1 -
          MonoidAlgebra.single (abPt 2 0) 1) =
      (∑ i ∈ Finset.range (n + 2), MonoidAlgebra.single (abPt (-(i : ℤ)) (-1)) 1) -
        (MonoidAlgebra.single (abPt (-((n : ℤ) + 1)) 0) 1 - MonoidAlgebra.single (abPt 1 0) 1) := by
    have hR : ∀ {R : Type} [CommRing R] (s a b c : R),
        (-s) * (-a + b - c) = s * a - s * (b - c) := by intros; ring
    rw [hR]
    have hT := tele_ak_neg_x (n + 1)
    have hn1 : -(((n + 1 : ℕ) : ℤ)) = -((n : ℤ) + 1) := by push_cast; omega
    rw [hn1] at hT
    dsimp only [Sx]
    rw [hT]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MonoidAlgebra.single_mul_single, abPt_mul, mul_one]
    have hx : -((i : ℤ) + 1) + 1 = -(i : ℤ) := by omega
    have hy : (0 : ℤ) + -1 = -1 := rfl
    rw [hx, hy]
  have hSecond :
      (MonoidAlgebra.single (abPt (-(((n + 2 : ℕ) : ℤ))) 0) 1 * Sy) *
        (MonoidAlgebra.single (abPt 0 0) 1 - MonoidAlgebra.single (abPt 1 0) 1 +
          MonoidAlgebra.single (abPt 1 1) 1) =
      (∑ j ∈ Finset.range (n + 1), MonoidAlgebra.single (abPt (-((n : ℤ) + 2)) j) 1) -
        MonoidAlgebra.single (abPt (-((n : ℤ) + 1)) 0) 1 +
        MonoidAlgebra.single (abPt (-((n : ℤ) + 1)) ((n : ℤ) + 1)) 1 := by
    have hR : ∀ {R : Type} [CommRing R] (u s e b c : R),
        (u * s) * (e - b + c) = u * (s * e) - u * (s * (b - c)) := by intros; ring
    rw [hR, abPt_zero_zero, ← MonoidAlgebra.one_def, mul_one]
    dsimp only [Sy]
    rw [tele_ak_neg_y n, mul_sub,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, abPt_mul, abPt_mul, mul_one]
    have hx1 : -(((n + 2 : ℕ) : ℤ)) + 1 = -((n : ℤ) + 1) := by push_cast; omega
    have hy1 : (0 : ℤ) + 0 = 0 := rfl
    have hy2 : (0 : ℤ) + ((n : ℤ) + 1) = (n : ℤ) + 1 := by omega
    rw [hx1, hy1, hy2]
    have hSum :
        MonoidAlgebra.single (abPt (-(((n + 2 : ℕ) : ℤ))) 0) (1 : ℤ) *
          (∑ j ∈ Finset.range (n + 1), MonoidAlgebra.single (abPt 0 j) 1) =
        ∑ j ∈ Finset.range (n + 1), MonoidAlgebra.single (abPt (-((n : ℤ) + 2)) j) 1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MonoidAlgebra.single_mul_single, abPt_mul, mul_one]
      have hx : -(((n + 2 : ℕ) : ℤ)) + 0 = -((n : ℤ) + 2) := by push_cast; omega
      have hy : (0 : ℤ) + (j : ℤ) = j := by omega
      rw [hx, hy]
    rw [hSum]; abel
  change (-Sx) * _ - _ = _
  rw [hFirst, hSecond]
  dsimp only [akNegPosPart, akNegNegPart]
  have hAb : ∀ {G : Type} [AddCommGroup G] (p1 c p2 n1 n2 : G),
      (p1 - (c - p2)) - (n1 - c + n2) = (p1 + p2) - (n1 + n2) := by intros; abel
  exact hAb _ _ _ _ _

private lemma akNegPos_bounds {n : ℕ} {g : AbGroup 2}
    (hg : (akNegPosPart n).coeff g ≠ 0) :
    (-((n : ℤ) + 1) ≤ abCoord 0 g ∧ abCoord 0 g ≤ 0 ∧ abCoord 1 g = -1) ∨
    (abCoord 0 g = 1 ∧ abCoord 1 g = 0) := by
  by_contra hNot
  apply hg
  unfold akNegPosPart
  rw [coeff_add_apply]
  have h1 : (∑ i ∈ Finset.range (n + 2),
      MonoidAlgebra.single (abPt (-(i : ℤ)) (-1)) (1 : ℤ)).coeff g = 0 :=
    coeff_sum_single_eq_zero_of_forall_ne _ _ g fun i hi hEq => by
      have hiLt := Finset.mem_range.mp hi
      subst hEq; apply hNot
      refine Or.inl ⟨by simp only [abCoord_zero_abPt]; omega,
        by simp only [abCoord_zero_abPt]; omega, rfl⟩
  have h2 : (MonoidAlgebra.single (abPt 1 0) (1 : ℤ)).coeff g = 0 :=
    coeff_single_eq_zero_of_ne 1 fun hEq => by
      subst hEq; apply hNot; exact Or.inr ⟨rfl, rfl⟩
  rw [h1, h2]; rfl

private lemma akNegNeg_bounds {n : ℕ} {g : AbGroup 2}
    (hg : (akNegNegPart n).coeff g ≠ 0) :
    (abCoord 0 g = -((n : ℤ) + 2) ∧ 0 ≤ abCoord 1 g ∧ abCoord 1 g ≤ n) ∨
    (abCoord 0 g = -((n : ℤ) + 1) ∧ abCoord 1 g = (n : ℤ) + 1) := by
  by_contra hNot
  apply hg
  unfold akNegNegPart
  rw [coeff_add_apply]
  have h1 : (∑ j ∈ Finset.range (n + 1),
      MonoidAlgebra.single (abPt (-((n : ℤ) + 2)) j) (1 : ℤ)).coeff g = 0 :=
    coeff_sum_single_eq_zero_of_forall_ne _ _ g fun j hj hEq => by
      have hjLt := Finset.mem_range.mp hj
      subst hEq; apply hNot
      refine Or.inl ⟨rfl, by simp, by simp only [abCoord_one_abPt]; omega⟩
  have h2 : (MonoidAlgebra.single (abPt (-((n : ℤ) + 1)) ((n : ℤ) + 1)) (1 : ℤ)).coeff g = 0 :=
    coeff_single_eq_zero_of_ne 1 fun hEq => by
      subst hEq; apply hNot; exact Or.inr ⟨rfl, rfl⟩
  rw [h1, h2]; rfl

private lemma akNegPosNeg_props (n : ℕ) :
    (∀ g, 0 ≤ (akNegPosPart n).coeff g) ∧
    (∀ g, 0 ≤ (akNegNegPart n).coeff g) ∧
    Disjoint (akNegPosPart n).coeff.support (akNegNegPart n).coeff.support := by
  classical
  have hP : ∀ g, 0 ≤ (akNegPosPart n).coeff g := fun g => by
    unfold akNegPosPart; rw [coeff_add_apply]
    have h1 := coeff_nonneg_sum_single (Finset.range (n + 2)) (fun i => abPt (-(i : ℤ)) (-1)) g
    have h2 := coeff_nonneg_single_pos (abPt 1 0) g (by omega : (0 : ℤ) ≤ 1)
    omega
  have hN : ∀ g, 0 ≤ (akNegNegPart n).coeff g := fun g => by
    unfold akNegNegPart; rw [coeff_add_apply]
    have h1 := coeff_nonneg_sum_single (Finset.range (n + 1)) (fun j => abPt (-((n : ℤ) + 2)) j) g
    have h2 := coeff_nonneg_single_pos (abPt (-((n : ℤ) + 1)) ((n : ℤ) + 1)) g (by omega : (0 : ℤ) ≤ 1)
    omega
  refine ⟨hP, hN, ?_⟩
  rw [Finset.disjoint_left]
  intro g hgP hgN
  rcases akNegPos_bounds (Finsupp.mem_support_iff.mp hgP) with ⟨_, _, hy1⟩ | ⟨hx1, _⟩ <;>
    rcases akNegNeg_bounds (Finsupp.mem_support_iff.mp hgN) with ⟨_, hy0, _⟩ | ⟨hx2, hy2⟩ <;>
    omega

/-- **Exact Fox Determinant `L¹` Norm `2n + 5` on Negative `akbulutKirby (-(n + 2))`** (`∀ n : ℕ`). -/
theorem l1Norm_foxDetAb_akbulutKirby_neg_add_two (n : ℕ) :
    l1Norm (foxDetAb (akbulutKirby (-((n : ℤ) + 2)))) = 2 * n + 5 := by
  classical
  rw [foxDetAb_akbulutKirby_neg_add_two_eq]
  rcases akNegPosNeg_props n with ⟨hP, hN, hDisj⟩
  rw [(support_and_l1Norm_sub_of_nonneg_disjoint _ _ hP hN hDisj).2]
  dsimp only [akNegPosPart, akNegNegPart]
  simp only [map_add, map_sum, augHomGroup_single, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]
  omega

/-- **Exact Chiral Newton-Polygon Spans `(n + 3, n + 2)` on Negative `akbulutKirby (-(n + 2))`**. -/
theorem newtonSpan_foxDetAb_akbulutKirby_neg_add_two (n : ℕ) :
    newtonSpan 0 (foxDetAb (akbulutKirby (-((n : ℤ) + 2)))) = n + 3 ∧
    newtonSpan 1 (foxDetAb (akbulutKirby (-((n : ℤ) + 2)))) = n + 2 := by
  classical
  rw [foxDetAb_akbulutKirby_neg_add_two_eq]
  rcases akNegPosNeg_props n with ⟨hP, hN, hDisj⟩
  have hSuppEq := (support_and_l1Norm_sub_of_nonneg_disjoint _ _ hP hN hDisj).1
  let S := (akNegPosPart n - akNegNegPart n).coeff.support
  have hMinX : abPt (-((n : ℤ) + 2)) 0 ∈ S := by
    change _ ∈ (akNegPosPart n - akNegNegPart n).coeff.support
    rw [hSuppEq]
    refine Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr ?_)
    unfold akNegNegPart; rw [coeff_add_apply]
    have h1 := coeff_sum_single_pos_of_mem (Finset.range (n + 1))
      (fun j => abPt (-((n : ℤ) + 2)) (j : ℤ)) (Finset.mem_range.mpr (Nat.zero_lt_succ n))
    have h2 := coeff_nonneg_single_pos (abPt (-((n : ℤ) + 1)) ((n : ℤ) + 1))
      (abPt (-((n : ℤ) + 2)) 0) (by omega : (0 : ℤ) ≤ 1)
    simp only [Nat.cast_zero] at h1; omega
  have hMaxX : abPt 1 0 ∈ S := by
    change _ ∈ (akNegPosPart n - akNegNegPart n).coeff.support
    rw [hSuppEq]
    refine Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr ?_)
    unfold akNegPosPart; rw [coeff_add_apply]
    have h1 := coeff_nonneg_sum_single (Finset.range (n + 2))
      (fun i => abPt (-(i : ℤ)) (-1)) (abPt 1 0)
    have h2 : (MonoidAlgebra.single (abPt 1 0) (1 : ℤ)).coeff (abPt 1 0) = 1 := by simp
    omega
  have hMinY : abPt 0 (-1) ∈ S := by
    change _ ∈ (akNegPosPart n - akNegNegPart n).coeff.support
    rw [hSuppEq]
    refine Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr ?_)
    unfold akNegPosPart; rw [coeff_add_apply]
    have h1 := coeff_sum_single_pos_of_mem (Finset.range (n + 2))
      (fun i => abPt (-(i : ℤ)) (-1)) (Finset.mem_range.mpr (Nat.zero_lt_succ (n + 1)))
    have h2 := coeff_nonneg_single_pos (abPt 1 0) (abPt 0 (-1)) (by omega : (0 : ℤ) ≤ 1)
    simp only [Nat.cast_zero, neg_zero] at h1; omega
  have hMaxY : abPt (-((n : ℤ) + 1)) ((n : ℤ) + 1) ∈ S := by
    change _ ∈ (akNegPosPart n - akNegNegPart n).coeff.support
    rw [hSuppEq]
    refine Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr ?_)
    unfold akNegNegPart; rw [coeff_add_apply]
    have h1 := coeff_nonneg_sum_single (Finset.range (n + 1))
      (fun j => abPt (-((n : ℤ) + 2)) j) (abPt (-((n : ℤ) + 1)) ((n : ℤ) + 1))
    have h2 : (MonoidAlgebra.single (abPt (-((n : ℤ) + 1)) ((n : ℤ) + 1)) (1 : ℤ)).coeff
        (abPt (-((n : ℤ) + 1)) ((n : ℤ) + 1)) = 1 := by simp
    omega
  have hBounds : ∀ g ∈ S,
      -((n : ℤ) + 2) ≤ abCoord 0 g ∧ abCoord 0 g ≤ 1 ∧
      (-1 : ℤ) ≤ abCoord 1 g ∧ abCoord 1 g ≤ (n : ℤ) + 1 := by
    intro g hg
    change g ∈ (akNegPosPart n - akNegNegPart n).coeff.support at hg
    rw [hSuppEq, Finset.mem_union] at hg
    rcases hg with hgP | hgN
    · rcases akNegPos_bounds (Finsupp.mem_support_iff.mp hgP) with ⟨hxL, hxU, hy⟩ | ⟨hx, hy⟩ <;> omega
    · rcases akNegNeg_bounds (Finsupp.mem_support_iff.mp hgN) with ⟨hx, hyL, hyU⟩ | ⟨hx, hy⟩ <;> omega
  constructor
  · let SX := S.image (abCoord 0)
    rw [newtonSpan_of_support_image 0 _ (rfl : S.image (abCoord 0) = SX)]
    have hNon : SX.Nonempty := ⟨1, Finset.mem_image.mpr ⟨abPt 1 0, hMaxX, rfl⟩⟩
    rw [dite_eq_left hNon]
    have hMax : SX.max' hNon = 1 := le_antisymm
      (Finset.max'_le _ _ _ fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨g, hg, rfl⟩; exact (hBounds g hg).2.1)
      (Finset.le_max' SX 1 (Finset.mem_image.mpr ⟨abPt 1 0, hMaxX, rfl⟩))
    have hMin : SX.min' hNon = -((n : ℤ) + 2) := le_antisymm
      (Finset.min'_le SX (-((n : ℤ) + 2))
        (Finset.mem_image.mpr ⟨abPt (-((n : ℤ) + 2)) 0, hMinX, rfl⟩))
      (Finset.le_min' _ _ _ fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨g, hg, rfl⟩; exact (hBounds g hg).1)
    rw [hMax, hMin]; omega
  · let SY := S.image (abCoord 1)
    rw [newtonSpan_of_support_image 1 _ (rfl : S.image (abCoord 1) = SY)]
    have hNon : SY.Nonempty := ⟨-1, Finset.mem_image.mpr ⟨abPt 0 (-1), hMinY, rfl⟩⟩
    rw [dite_eq_left hNon]
    have hMax : SY.max' hNon = (n : ℤ) + 1 := le_antisymm
      (Finset.max'_le _ _ _ fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨g, hg, rfl⟩; exact (hBounds g hg).2.2.2)
      (Finset.le_max' SY ((n : ℤ) + 1)
        (Finset.mem_image.mpr ⟨abPt (-((n : ℤ) + 1)) ((n : ℤ) + 1), hMaxY, rfl⟩))
    have hMin : SY.min' hNon = -1 := le_antisymm
      (Finset.min'_le SY (-1) (Finset.mem_image.mpr ⟨abPt 0 (-1), hMinY, rfl⟩))
      (Finset.le_min' _ _ _ fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨g, hg, rfl⟩; exact (hBounds g hg).2.2.1)
    rw [hMax, hMin]; omega

/-- **Akbulut–Kirby Reflection Duality vs. Arbitrary-`s` Stabilized Two-Sided Nielsen Asymmetry**:
For all `n : ℕ` (including `AK(-4) ~_{AC} AK(3)` at `n = 2`), `akbulutKirby (-(n + 2))` is rank-2
`ACEquiv` to `akbulutKirby (n + 1)` and invariant under all `φ ∈ Aut(F₂)`, yet strictly separated
from both `akbulutKirby (n + 1)` and `applyAut autSwap (akbulutKirby (-(n + 2)))` under
`TwoSidedNielsenEquiv` after arbitrary `s`-fold stabilization (`∀ s : ℕ`). -/
theorem akbulutKirby_reflection_fox_asymmetry (n : ℕ) :
    ACEquiv (akbulutKirby (-((n : ℤ) + 2))) (akbulutKirby ((n : ℤ) + 1)) ∧
    l1Norm (foxDetAb (akbulutKirby (-((n : ℤ) + 2)))) = 2 * n + 5 ∧
    l1Norm (foxDetAb (akbulutKirby ((n : ℤ) + 1))) = 2 * n + 3 ∧
    (∀ s : ℕ,
      ¬ TwoSidedNielsenEquiv
          (stabilizeIter s (akbulutKirby (-((n : ℤ) + 2))))
          (stabilizeIter s (akbulutKirby ((n : ℤ) + 1)))) ∧
    (∀ s : ℕ,
      ¬ TwoSidedNielsenEquiv
          (stabilizeIter s (akbulutKirby (-((n : ℤ) + 2))))
          (stabilizeIter s (applyAut autSwap (akbulutKirby (-((n : ℤ) + 2)))))) := by
  have hRefl : ACEquiv (akbulutKirby (-((n : ℤ) + 2))) (akbulutKirby ((n : ℤ) + 1)) := by
    have hEq : -((n : ℤ) + 1) - 1 = -((n : ℤ) + 2) := by omega
    rw [← hEq]
    exact acEquiv_akbulutKirby_reflect ((n : ℤ) + 1)
  have hL1N := l1Norm_foxDetAb_akbulutKirby_neg_add_two n
  have hL1P := l1Norm_foxDetAb_akbulutKirby_succ n
  rcases newtonSpan_foxDetAb_akbulutKirby_neg_add_two n with ⟨hS0, hS1⟩
  refine ⟨hRefl, hL1N, hL1P, fun s hNiel => ?_, fun s => ?_⟩
  · have hEq := l1Norm_foxDetAb_twoSidedNielsenEquiv hNiel
    rw [l1Norm_foxDetAb_stabilizeIter, l1Norm_foxDetAb_stabilizeIter, hL1N, hL1P] at hEq
    omega
  · refine not_twoSidedNielsenEquiv_stabilizeIter_autSwap_of_newtonSpan_ne ?_ s
    rw [hS0, hS1]; omega

/-! ### Section 2: Parametric Reflection Quadrant `T(-(a + 4), b; 3, 1)` & Four-Vertex `X2` Orbit -/

def tbsNegPosPart (a b : ℕ) : AbGroupRing 2 :=
  (∑ i ∈ Finset.range (a + 2), MonoidAlgebra.single (abPt (2 - (i : ℤ)) 1) 1) +
  (∑ j ∈ Finset.range b, MonoidAlgebra.single (abPt 0 ((j : ℤ) + 1)) 1)

def tbsNegNegPart (a b : ℕ) : AbGroupRing 2 :=
  (∑ i ∈ Finset.range (a + 1), MonoidAlgebra.single (abPt (-((i : ℤ) + 1)) 0) 1) +
  (∑ j ∈ Finset.range (b + 1), MonoidAlgebra.single (abPt 3 ((j : ℤ) + 2)) 1) +
  MonoidAlgebra.single (abPt 4 2) 1

private lemma tele_tbs_neg_x1 (a : ℕ) :
    (∑ i ∈ Finset.range (a + 1), MonoidAlgebra.single (abPt (-((i : ℤ) + 1)) 0) (1 : ℤ)) *
      (MonoidAlgebra.single (abPt 0 0) 1 - MonoidAlgebra.single (abPt 1 0) 1) =
    MonoidAlgebra.single (abPt (-((a : ℤ) + 1)) 0) 1 - MonoidAlgebra.single (abPt 0 0) 1 := by
  induction a with
  | zero =>
    have h0 : Finset.range (0 + 1) = {0} := rfl
    rw [h0, Finset.sum_singleton, Nat.cast_zero, zero_add, mul_sub,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, abPt_mul, abPt_mul, mul_one]
    have h1 : (-1 : ℤ) + 0 = -1 := rfl
    have h2 : (-1 : ℤ) + 1 = 0 := rfl
    have hz : (0 : ℤ) + 0 = 0 := rfl
    rw [h1, h2, hz]
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih, mul_sub,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, abPt_mul, abPt_mul, mul_one]
    have h1 : -(((k + 1 : ℕ) : ℤ) + 1) + 0 = -(((k + 1 : ℕ) : ℤ) + 1) := by omega
    have h2 : -(((k + 1 : ℕ) : ℤ) + 1) + 1 = -((k : ℤ) + 1) := by push_cast; omega
    have hz : (0 : ℤ) + 0 = 0 := rfl
    rw [h1, h2, hz]; abel

private lemma tele_tbs_neg_x2 (M : ℕ) :
    (∑ i ∈ Finset.range (M + 1), MonoidAlgebra.single (abPt (2 - (i : ℤ)) 1) (1 : ℤ)) *
      (MonoidAlgebra.single (abPt 0 0) 1 - MonoidAlgebra.single (abPt 1 0) 1) =
    MonoidAlgebra.single (abPt (2 - (M : ℤ)) 1) 1 - MonoidAlgebra.single (abPt 3 1) 1 := by
  induction M with
  | zero =>
    have h0 : Finset.range (0 + 1) = {0} := rfl
    rw [h0, Finset.sum_singleton, Nat.cast_zero, sub_zero, mul_sub,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, abPt_mul, abPt_mul, mul_one]
    have h1 : (2 : ℤ) + 0 = 2 := rfl
    have h2 : (2 : ℤ) + 1 = 3 := rfl
    have hy : (1 : ℤ) + 0 = 1 := rfl
    rw [h1, h2, hy]
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih, mul_sub,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, abPt_mul, abPt_mul, mul_one]
    have h1 : 2 - ((k + 1 : ℕ) : ℤ) + 0 = 2 - ((k + 1 : ℕ) : ℤ) := by omega
    have h2 : 2 - ((k + 1 : ℕ) : ℤ) + 1 = 2 - (k : ℤ) := by push_cast; omega
    have hy : (1 : ℤ) + 0 = 1 := rfl
    rw [h1, h2, hy]; abel

private lemma tele_tbs_neg_y (x₀ : ℤ) (b : ℕ) :
    (MonoidAlgebra.single (abPt x₀ 1) (1 : ℤ) - MonoidAlgebra.single (abPt x₀ 0) 1) *
      (∑ j ∈ Finset.range b, MonoidAlgebra.single (abPt 0 ((j : ℤ) + 1)) 1) =
    MonoidAlgebra.single (abPt x₀ ((b : ℤ) + 1)) 1 - MonoidAlgebra.single (abPt x₀ 1) 1 := by
  induction b with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, abPt_mul, abPt_mul, mul_one]
    have hx : x₀ + 0 = x₀ := by omega
    have h1 : 1 + (((k : ℤ) + 1)) = ((k + 1 : ℕ) : ℤ) + 1 := by push_cast; omega
    have h2 : (0 : ℤ) + ((k : ℤ) + 1) = (k : ℤ) + 1 := by omega
    rw [hx, h1, h2]; abel

theorem foxDetAb_twistedBSTower_neg_add_four_eq (a b : ℕ) :
    foxDetAb (twistedBSTower (-((a : ℤ) + 4)) (b : ℤ) 3 1) =
      tbsNegPosPart a b - tbsNegNegPart a b := by
  have hR0 :
      (twistedBSTower (-((a : ℤ) + 4)) (b : ℤ) 3 1) 0 =
        (genX ^ (a + 1))⁻¹ * genY * genX ^ (a + 4) * genY := by
    dsimp only [twistedBSTower, twistedBSRelator, Matrix.cons_val_zero]
    have h1 : -((a : ℤ) + 4) + 3 = -(((a + 1 : ℕ) : ℤ)) := by push_cast; omega
    have h2 : -((a : ℤ) + 4) = -(((a + 4 : ℕ) : ℤ)) := by push_cast; omega
    rw [h1, h2, zpow_neg, zpow_neg, inv_inv, zpow_natCast, zpow_natCast]
  have hR1 :
      (twistedBSTower (-((a : ℤ) + 4)) (b : ℤ) 3 1) 1 =
        genY ^ (b + 1) * genX * (genY ^ b)⁻¹ * genX := by
    dsimp only [twistedBSTower, twistedBSRelatorY, Matrix.cons_val_one, Matrix.cons_val_zero]
    have h1 : (b : ℤ) + 1 = ((b + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [h1, zpow_natCast, zpow_natCast]
  have hD00 :
      foxDerivAb 0 ((genX ^ (a + 1))⁻¹ * genY * genX ^ (a + 4) * genY) =
        -(∑ i ∈ Finset.range (a + 1), MonoidAlgebra.single (abPt (-((i : ℤ) + 1)) 0) 1) +
          (∑ i ∈ Finset.range (a + 4), MonoidAlgebra.single (abPt (2 - (i : ℤ)) 1) 1) := by
    rw [foxDerivAb_mul, foxDerivAb_mul, foxDerivAb_mul,
      (foxDerivAb_genX_inv_nat_neg (a + 1)).1, (foxDerivAb_genX_nat_neg (a + 4)).1]
    have hy0 : foxDerivAb 0 (genY : FreeGroup (Fin 2)) = 0 := foxDerivAb_of 0 1
    rw [hy0, mul_zero, add_zero, mul_zero, add_zero, abOf_mul, abOf_eq_single, abOf_eq_single,
      abHom_genX_inv_nat_neg, abHom_two_genY, MonoidAlgebra.single_mul_single, abPt_mul, mul_one]
    congr 1
    conv_rhs => rw [← Finset.sum_range_reflect]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiLt := Finset.mem_range.mp hi
    rw [MonoidAlgebra.single_mul_single, abPt_mul, mul_one]
    have hx : -(((a + 1 : ℕ) : ℤ)) + 0 + (i : ℤ) = 2 - (((a + 4 - 1 - i : ℕ) : ℤ)) := by
      push_cast; omega
    have hy : (0 : ℤ) + 1 + 0 = 1 := rfl
    rw [hx, hy]
  have hD01 :
      foxDerivAb 1 ((genX ^ (a + 1))⁻¹ * genY * genX ^ (a + 4) * genY) =
        MonoidAlgebra.single (abPt (-((a : ℤ) + 1)) 0) 1 + MonoidAlgebra.single (abPt 3 1) 1 := by
    rw [foxDerivAb_mul, foxDerivAb_mul, foxDerivAb_mul,
      (foxDerivAb_genX_inv_nat_neg (a + 1)).2, (foxDerivAb_genX_nat_neg (a + 4)).2]
    have hy1 : foxDerivAb 1 (genY : FreeGroup (Fin 2)) = 1 := foxDerivAb_of 1 1
    rw [hy1, zero_add, mul_one, mul_zero, add_zero, mul_one,
      abOf_mul, abOf_mul, abOf_eq_single, abOf_eq_single, abOf_eq_single,
      abHom_genX_inv_nat_neg, abHom_two_genY, abHom_genX_nat_neg,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, abPt_mul, abPt_mul, mul_one]
    have hx1 : -(((a + 1 : ℕ) : ℤ)) = -((a : ℤ) + 1) := by push_cast; omega
    have hx2 : -((a : ℤ) + 1) + 0 + ((a + 4 : ℕ) : ℤ) = 3 := by push_cast; omega
    have hy2 : (0 : ℤ) + 1 + 0 = 1 := rfl
    rw [hx1, hx2, hy2]; norm_num
  have hD10 :
      foxDerivAb 0 (genY ^ (b + 1) * genX * (genY ^ b)⁻¹ * genX) =
        MonoidAlgebra.single (abPt 0 ((b : ℤ) + 1)) 1 + MonoidAlgebra.single (abPt 1 1) 1 := by
    rw [foxDerivAb_mul, foxDerivAb_mul, foxDerivAb_mul,
      (foxDerivAb_genY_nat_neg (b + 1)).1, (foxDerivAb_genY_inv_nat_neg b).1]
    have hx0 : foxDerivAb 0 (genX : FreeGroup (Fin 2)) = 1 := foxDerivAb_of 0 0
    rw [hx0, zero_add, mul_one, mul_zero, add_zero, mul_one,
      abOf_mul, abOf_mul, abOf_eq_single, abOf_eq_single, abOf_eq_single,
      abHom_genY_nat_neg, abHom_two_genX, abHom_genY_inv_nat_neg,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, abPt_mul, abPt_mul, mul_one]
    have hb1 : ((b + 1 : ℕ) : ℤ) = (b : ℤ) + 1 := by push_cast; rfl
    have hy : (b : ℤ) + 1 + 0 + -(b : ℤ) = 1 := by omega
    have hx : (0 : ℤ) + 1 + 0 = 1 := rfl
    rw [hb1, hy, hx]; norm_num
  have hD11 :
      foxDerivAb 1 (genY ^ (b + 1) * genX * (genY ^ b)⁻¹ * genX) =
        MonoidAlgebra.single (abPt 0 0) 1 +
          (MonoidAlgebra.single (abPt 0 0) 1 - MonoidAlgebra.single (abPt 1 0) 1) *
            (∑ j ∈ Finset.range b, MonoidAlgebra.single (abPt 0 ((j : ℤ) + 1)) 1) := by
    rw [foxDerivAb_mul, foxDerivAb_mul, foxDerivAb_mul,
      (foxDerivAb_genY_nat_neg (b + 1)).2, (foxDerivAb_genY_inv_nat_neg b).2]
    have hx1 : foxDerivAb 1 (genX : FreeGroup (Fin 2)) = 0 := foxDerivAb_of 1 0
    rw [hx1, mul_zero, add_zero, mul_zero, add_zero, mul_neg,
      abOf_mul, abOf_eq_single, abOf_eq_single, abHom_genY_nat_neg, abHom_two_genX,
      MonoidAlgebra.single_mul_single, abPt_mul, mul_one]
    have hHead :
        (∑ j ∈ Finset.range (b + 1), MonoidAlgebra.single (abPt 0 j) (1 : ℤ)) =
        MonoidAlgebra.single (abPt 0 0) 1 +
          ∑ j ∈ Finset.range b, MonoidAlgebra.single (abPt 0 ((j : ℤ) + 1)) 1 := by
      rw [Finset.sum_range_succ', add_comm, Nat.cast_zero]; rfl
    have hRefl :
        MonoidAlgebra.single (abPt (0 + 1) (((b + 1 : ℕ) : ℤ) + 0)) (1 : ℤ) *
          (∑ j ∈ Finset.range b, MonoidAlgebra.single (abPt 0 (-((j : ℤ) + 1))) 1) =
        MonoidAlgebra.single (abPt 1 0) 1 *
          (∑ j ∈ Finset.range b, MonoidAlgebra.single (abPt 0 ((j : ℤ) + 1)) 1) := by
      conv_lhs => rw [← Finset.sum_range_reflect]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjLt := Finset.mem_range.mp hj
      rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, abPt_mul, abPt_mul]
      have hy : ((b + 1 : ℕ) : ℤ) + 0 + -(((b - 1 - j : ℕ) : ℤ) + 1) = 0 + ((j : ℤ) + 1) := by
        push_cast; omega
      rw [hy]; simp
    rw [hHead, hRefl, sub_mul, abPt_zero_zero, ← MonoidAlgebra.one_def, one_mul]; abel
  rw [foxDetAb_two, hR0, hR1, hD00, hD01, hD10, hD11]
  let Sx1 : AbGroupRing 2 :=
    ∑ i ∈ Finset.range (a + 1), MonoidAlgebra.single (abPt (-((i : ℤ) + 1)) 0) 1
  let Sx2 : AbGroupRing 2 :=
    ∑ i ∈ Finset.range (a + 4), MonoidAlgebra.single (abPt (2 - (i : ℤ)) 1) 1
  let Sy : AbGroupRing 2 :=
    ∑ j ∈ Finset.range b, MonoidAlgebra.single (abPt 0 ((j : ℤ) + 1)) 1
  have hExpand : ∀ {R : Type} [CommRing R] (s1 s2 e d y : R),
      (-s1 + s2) * (e + d * y) = (-s1 + s2) * e + (-(s1 * d) + s2 * d) * y := by intros; ring
  rw [hExpand, abPt_zero_zero, ← MonoidAlgebra.one_def, mul_one]
  change (-Sx1 + Sx2) + (-(Sx1 * _) + Sx2 * _) * Sy - _ = _
  have hTx1 : Sx1 * (1 - MonoidAlgebra.single (abPt 1 0) 1) =
      MonoidAlgebra.single (abPt (-((a : ℤ) + 1)) 0) 1 - 1 := by
    have h := tele_tbs_neg_x1 a
    rw [abPt_zero_zero, ← MonoidAlgebra.one_def] at h
    exact h
  have hTx2 : Sx2 * (1 - MonoidAlgebra.single (abPt 1 0) 1) =
      MonoidAlgebra.single (abPt (-((a : ℤ) + 1)) 1) 1 - MonoidAlgebra.single (abPt 3 1) 1 := by
    have h := tele_tbs_neg_x2 (a + 3)
    have ha3 : 2 - ((a + 3 : ℕ) : ℤ) = -((a : ℤ) + 1) := by push_cast; omega
    rw [ha3] at h
    rw [abPt_zero_zero, ← MonoidAlgebra.one_def] at h
    exact h
  rw [hTx1, hTx2]
  have hMid :
      (-(MonoidAlgebra.single (abPt (-((a : ℤ) + 1)) 0) (1 : ℤ) - 1) +
        (MonoidAlgebra.single (abPt (-((a : ℤ) + 1)) 1) 1 - MonoidAlgebra.single (abPt 3 1) 1)) * Sy =
      (MonoidAlgebra.single (abPt (-((a : ℤ) + 1)) ((b : ℤ) + 1)) 1 -
          MonoidAlgebra.single (abPt (-((a : ℤ) + 1)) 1) 1) + Sy -
        MonoidAlgebra.single (abPt 3 1) 1 * Sy := by
    have hR : ∀ {R : Type} [CommRing R] (a0 e a1 t y : R),
        (-(a0 - e) + (a1 - t)) * y = (a1 - a0) * y + e * y - t * y := by intros; ring
    rw [hR, one_mul, tele_tbs_neg_y (-((a : ℤ) + 1)) b]
  rw [hMid]
  have hSx2Split :
      Sx2 = (∑ i ∈ Finset.range (a + 2), MonoidAlgebra.single (abPt (2 - (i : ℤ)) 1) 1) +
        MonoidAlgebra.single (abPt (-(a : ℤ)) 1) 1 +
        MonoidAlgebra.single (abPt (-((a : ℤ) + 1)) 1) 1 := by
    dsimp only [Sx2]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : 2 - ((a + 2 : ℕ) : ℤ) = -(a : ℤ) := by push_cast; omega
    have h2 : 2 - ((a + 3 : ℕ) : ℤ) = -((a : ℤ) + 1) := by push_cast; omega
    rw [h1, h2]
  have hSy3Split :
      (∑ j ∈ Finset.range (b + 1), MonoidAlgebra.single (abPt 3 ((j : ℤ) + 2)) (1 : ℤ)) =
      MonoidAlgebra.single (abPt 3 1) 1 * Sy +
        MonoidAlgebra.single (abPt 3 ((b : ℤ) + 2)) 1 := by
    rw [Finset.sum_range_succ]
    congr 1
    dsimp only [Sy]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MonoidAlgebra.single_mul_single, abPt_mul, mul_one]
    have hx : (3 : ℤ) + 0 = 3 := rfl
    have hy : 1 + ((j : ℤ) + 1) = (j : ℤ) + 2 := by omega
    rw [hx, hy]
  have hCorner :
      (MonoidAlgebra.single (abPt (-((a : ℤ) + 1)) 0) (1 : ℤ) + MonoidAlgebra.single (abPt 3 1) 1) *
        (MonoidAlgebra.single (abPt 0 ((b : ℤ) + 1)) 1 + MonoidAlgebra.single (abPt 1 1) 1) =
      MonoidAlgebra.single (abPt (-((a : ℤ) + 1)) ((b : ℤ) + 1)) 1 +
        MonoidAlgebra.single (abPt (-(a : ℤ)) 1) 1 +
        MonoidAlgebra.single (abPt 3 ((b : ℤ) + 2)) 1 +
        MonoidAlgebra.single (abPt 4 2) 1 := by
    simp only [add_mul, mul_add, MonoidAlgebra.single_mul_single, abPt_mul, mul_one]
    have hx1 : -((a : ℤ) + 1) + 0 = -((a : ℤ) + 1) := by omega
    have hx2 : -((a : ℤ) + 1) + 1 = -(a : ℤ) := by omega
    have hx3 : (3 : ℤ) + 0 = 3 := rfl
    have hx4 : (3 : ℤ) + 1 = 4 := rfl
    have hy1 : (0 : ℤ) + ((b : ℤ) + 1) = (b : ℤ) + 1 := by omega
    have hy2 : (0 : ℤ) + 1 = 1 := rfl
    have hy3 : 1 + ((b : ℤ) + 1) = (b : ℤ) + 2 := by omega
    have hy4 : (1 : ℤ) + 1 = 2 := rfl
    rw [hx1, hx2, hx3, hx4, hy1, hy2, hy3, hy4]; abel
  rw [hSx2Split, hCorner]
  dsimp only [tbsNegPosPart, tbsNegNegPart]
  rw [hSy3Split]
  have hAb : ∀ {G : Type} [AddCommGroup G] (s1 p1 t1 t2 Sy' c1 s3 c3 p4 : G),
      (-s1 + (p1 + t1 + t2)) + ((c1 - t2) + Sy' - s3) - (c1 + t1 + c3 + p4) =
      (p1 + Sy') - (s1 + (s3 + c3) + p4) := by intros; abel
  exact hAb _ _ _ _ _ _ _ _ _

private lemma tbsNegPos_bounds {a b : ℕ} {g : AbGroup 2}
    (hg : (tbsNegPosPart a b).coeff g ≠ 0) :
    (1 - (a : ℤ) ≤ abCoord 0 g ∧ abCoord 0 g ≤ 2 ∧ abCoord 1 g = 1) ∨
    (abCoord 0 g = 0 ∧ 1 ≤ abCoord 1 g ∧ abCoord 1 g ≤ b) := by
  by_contra hNot
  apply hg
  unfold tbsNegPosPart; rw [coeff_add_apply]
  have h1 : (∑ i ∈ Finset.range (a + 2),
      MonoidAlgebra.single (abPt (2 - (i : ℤ)) 1) (1 : ℤ)).coeff g = 0 :=
    coeff_sum_single_eq_zero_of_forall_ne _ _ g fun i hi hEq => by
      have hiLt := Finset.mem_range.mp hi
      subst hEq; apply hNot
      refine Or.inl ⟨by simp only [abCoord_zero_abPt]; omega,
        by simp only [abCoord_zero_abPt]; omega, rfl⟩
  have h2 : (∑ j ∈ Finset.range b,
      MonoidAlgebra.single (abPt 0 ((j : ℤ) + 1)) (1 : ℤ)).coeff g = 0 :=
    coeff_sum_single_eq_zero_of_forall_ne _ _ g fun j hj hEq => by
      have hjLt := Finset.mem_range.mp hj
      subst hEq; apply hNot
      refine Or.inr ⟨rfl, by simp only [abCoord_one_abPt]; omega,
        by simp only [abCoord_one_abPt]; omega⟩
  rw [h1, h2]; rfl

private lemma tbsNegNeg_bounds {a b : ℕ} {g : AbGroup 2}
    (hg : (tbsNegNegPart a b).coeff g ≠ 0) :
    (-((a : ℤ) + 1) ≤ abCoord 0 g ∧ abCoord 0 g ≤ -1 ∧ abCoord 1 g = 0) ∨
    (abCoord 0 g = 3 ∧ 2 ≤ abCoord 1 g ∧ abCoord 1 g ≤ (b : ℤ) + 2) ∨
    (abCoord 0 g = 4 ∧ abCoord 1 g = 2) := by
  by_contra hNot
  apply hg
  unfold tbsNegNegPart; rw [coeff_add_apply, coeff_add_apply]
  have h1 : (∑ i ∈ Finset.range (a + 1),
      MonoidAlgebra.single (abPt (-((i : ℤ) + 1)) 0) (1 : ℤ)).coeff g = 0 :=
    coeff_sum_single_eq_zero_of_forall_ne _ _ g fun i hi hEq => by
      have hiLt := Finset.mem_range.mp hi
      subst hEq; apply hNot
      refine Or.inl ⟨by simp only [abCoord_zero_abPt]; omega,
        by simp only [abCoord_zero_abPt]; omega, rfl⟩
  have h2 : (∑ j ∈ Finset.range (b + 1),
      MonoidAlgebra.single (abPt 3 ((j : ℤ) + 2)) (1 : ℤ)).coeff g = 0 :=
    coeff_sum_single_eq_zero_of_forall_ne _ _ g fun j hj hEq => by
      have hjLt := Finset.mem_range.mp hj
      subst hEq; apply hNot
      refine Or.inr (Or.inl ⟨rfl, by simp only [abCoord_one_abPt]; omega,
        by simp only [abCoord_one_abPt]; omega⟩)
  have h3 : (MonoidAlgebra.single (abPt 4 2) (1 : ℤ)).coeff g = 0 :=
    coeff_single_eq_zero_of_ne 1 fun hEq => by
      subst hEq; apply hNot; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  rw [h1, h2, h3]; rfl

private lemma tbsNegPosNeg_props (a b : ℕ) :
    (∀ g, 0 ≤ (tbsNegPosPart a b).coeff g) ∧
    (∀ g, 0 ≤ (tbsNegNegPart a b).coeff g) ∧
    Disjoint (tbsNegPosPart a b).coeff.support (tbsNegNegPart a b).coeff.support := by
  classical
  have hP : ∀ g, 0 ≤ (tbsNegPosPart a b).coeff g := fun g => by
    unfold tbsNegPosPart; rw [coeff_add_apply]
    have h1 := coeff_nonneg_sum_single (Finset.range (a + 2)) (fun i => abPt (2 - (i : ℤ)) 1) g
    have h2 := coeff_nonneg_sum_single (Finset.range b) (fun j => abPt 0 ((j : ℤ) + 1)) g
    omega
  have hN : ∀ g, 0 ≤ (tbsNegNegPart a b).coeff g := fun g => by
    unfold tbsNegNegPart; rw [coeff_add_apply, coeff_add_apply]
    have h1 := coeff_nonneg_sum_single (Finset.range (a + 1)) (fun i => abPt (-((i : ℤ) + 1)) 0) g
    have h2 := coeff_nonneg_sum_single (Finset.range (b + 1)) (fun j => abPt 3 ((j : ℤ) + 2)) g
    have h3 := coeff_nonneg_single_pos (abPt 4 2) g (by omega : (0 : ℤ) ≤ 1)
    omega
  refine ⟨hP, hN, ?_⟩
  rw [Finset.disjoint_left]
  intro g hgP hgN
  rcases tbsNegPos_bounds (Finsupp.mem_support_iff.mp hgP) with ⟨_, hxU, hy1⟩ | ⟨hx0, hyL, _⟩ <;>
    rcases tbsNegNeg_bounds (Finsupp.mem_support_iff.mp hgN) with
      ⟨_, _, hy0⟩ | ⟨hx3, _, _⟩ | ⟨hx4, _⟩ <;>
    omega

/-- **Exact Two-Parameter Fox Determinant `L¹` Norm `2a + 2b + 5` on `T(-(a + 4), b; 3, 1)`**. -/
theorem l1Norm_foxDetAb_twistedBSTower_neg_add_four (a b : ℕ) :
    l1Norm (foxDetAb (twistedBSTower (-((a : ℤ) + 4)) (b : ℤ) 3 1)) = 2 * a + 2 * b + 5 := by
  classical
  rw [foxDetAb_twistedBSTower_neg_add_four_eq]
  rcases tbsNegPosNeg_props a b with ⟨hP, hN, hDisj⟩
  rw [(support_and_l1Norm_sub_of_nonneg_disjoint _ _ hP hN hDisj).2]
  dsimp only [tbsNegPosPart, tbsNegNegPart]
  simp only [map_add, map_sum, augHomGroup_single, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]
  omega

/-- **Exact Chiral Newton-Polygon Spans `(a + 5, b + 2)` on `T(-(a + 4), b; 3, 1)`**. -/
theorem newtonSpan_foxDetAb_twistedBSTower_neg_add_four (a b : ℕ) :
    newtonSpan 0 (foxDetAb (twistedBSTower (-((a : ℤ) + 4)) (b : ℤ) 3 1)) = a + 5 ∧
    newtonSpan 1 (foxDetAb (twistedBSTower (-((a : ℤ) + 4)) (b : ℤ) 3 1)) = b + 2 := by
  classical
  rw [foxDetAb_twistedBSTower_neg_add_four_eq]
  rcases tbsNegPosNeg_props a b with ⟨hP, hN, hDisj⟩
  have hSuppEq := (support_and_l1Norm_sub_of_nonneg_disjoint _ _ hP hN hDisj).1
  let S := (tbsNegPosPart a b - tbsNegNegPart a b).coeff.support
  have hMinX : abPt (-((a : ℤ) + 1)) 0 ∈ S := by
    change _ ∈ (tbsNegPosPart a b - tbsNegNegPart a b).coeff.support
    rw [hSuppEq]
    refine Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr ?_)
    unfold tbsNegNegPart; rw [coeff_add_apply, coeff_add_apply]
    have h1 := coeff_sum_single_pos_of_mem (Finset.range (a + 1))
      (fun i => abPt (-((i : ℤ) + 1)) 0) (Finset.mem_range.mpr (Nat.lt_succ_self a))
    have h2 := coeff_nonneg_sum_single (Finset.range (b + 1))
      (fun j => abPt 3 ((j : ℤ) + 2)) (abPt (-((a : ℤ) + 1)) 0)
    have h3 := coeff_nonneg_single_pos (abPt 4 2) (abPt (-((a : ℤ) + 1)) 0) (by omega : (0 : ℤ) ≤ 1)
    omega
  have hMaxX : abPt 4 2 ∈ S := by
    change _ ∈ (tbsNegPosPart a b - tbsNegNegPart a b).coeff.support
    rw [hSuppEq]
    refine Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr ?_)
    unfold tbsNegNegPart; rw [coeff_add_apply, coeff_add_apply]
    have h1 := coeff_nonneg_sum_single (Finset.range (a + 1))
      (fun i => abPt (-((i : ℤ) + 1)) 0) (abPt 4 2)
    have h2 := coeff_nonneg_sum_single (Finset.range (b + 1))
      (fun j => abPt 3 ((j : ℤ) + 2)) (abPt 4 2)
    have h3 : (MonoidAlgebra.single (abPt 4 2) (1 : ℤ)).coeff (abPt 4 2) = 1 := by simp
    omega
  have hMaxY : abPt 3 ((b : ℤ) + 2) ∈ S := by
    change _ ∈ (tbsNegPosPart a b - tbsNegNegPart a b).coeff.support
    rw [hSuppEq]
    refine Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr ?_)
    unfold tbsNegNegPart; rw [coeff_add_apply, coeff_add_apply]
    have h1 := coeff_nonneg_sum_single (Finset.range (a + 1))
      (fun i => abPt (-((i : ℤ) + 1)) 0) (abPt 3 ((b : ℤ) + 2))
    have h2 := coeff_sum_single_pos_of_mem (Finset.range (b + 1))
      (fun j => abPt 3 ((j : ℤ) + 2)) (Finset.mem_range.mpr (Nat.lt_succ_self b))
    have h3 := coeff_nonneg_single_pos (abPt 4 2) (abPt 3 ((b : ℤ) + 2)) (by omega : (0 : ℤ) ≤ 1)
    omega
  have hBounds : ∀ g ∈ S,
      -((a : ℤ) + 1) ≤ abCoord 0 g ∧ abCoord 0 g ≤ 4 ∧
      (0 : ℤ) ≤ abCoord 1 g ∧ abCoord 1 g ≤ (b : ℤ) + 2 := by
    intro g hg
    change g ∈ (tbsNegPosPart a b - tbsNegNegPart a b).coeff.support at hg
    rw [hSuppEq, Finset.mem_union] at hg
    rcases hg with hgP | hgN
    · rcases tbsNegPos_bounds (Finsupp.mem_support_iff.mp hgP) with
        ⟨hxL, hxU, hy⟩ | ⟨hx, hyL, hyU⟩ <;> omega
    · rcases tbsNegNeg_bounds (Finsupp.mem_support_iff.mp hgN) with
        ⟨hxL, hxU, hy⟩ | ⟨hx, hyL, hyU⟩ | ⟨hx, hy⟩ <;> omega
  constructor
  · let SX := S.image (abCoord 0)
    rw [newtonSpan_of_support_image 0 _ (rfl : S.image (abCoord 0) = SX)]
    have hNon : SX.Nonempty := ⟨4, Finset.mem_image.mpr ⟨abPt 4 2, hMaxX, rfl⟩⟩
    rw [dite_eq_left hNon]
    have hMax : SX.max' hNon = 4 := le_antisymm
      (Finset.max'_le _ _ _ fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨g, hg, rfl⟩; exact (hBounds g hg).2.1)
      (Finset.le_max' SX 4 (Finset.mem_image.mpr ⟨abPt 4 2, hMaxX, rfl⟩))
    have hMin : SX.min' hNon = -((a : ℤ) + 1) := le_antisymm
      (Finset.min'_le SX (-((a : ℤ) + 1))
        (Finset.mem_image.mpr ⟨abPt (-((a : ℤ) + 1)) 0, hMinX, rfl⟩))
      (Finset.le_min' _ _ _ fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨g, hg, rfl⟩; exact (hBounds g hg).1)
    rw [hMax, hMin]; omega
  · let SY := S.image (abCoord 1)
    rw [newtonSpan_of_support_image 1 _ (rfl : S.image (abCoord 1) = SY)]
    have hNon : SY.Nonempty := ⟨0, Finset.mem_image.mpr ⟨abPt (-((a : ℤ) + 1)) 0, hMinX, rfl⟩⟩
    rw [dite_eq_left hNon]
    have hMax : SY.max' hNon = (b : ℤ) + 2 := le_antisymm
      (Finset.max'_le _ _ _ fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨g, hg, rfl⟩; exact (hBounds g hg).2.2.2)
      (Finset.le_max' SY ((b : ℤ) + 2)
        (Finset.mem_image.mpr ⟨abPt 3 ((b : ℤ) + 2), hMaxY, rfl⟩))
    have hMin : SY.min' hNon = 0 := le_antisymm
      (Finset.min'_le SY 0 (Finset.mem_image.mpr ⟨abPt (-((a : ℤ) + 1)) 0, hMinX, rfl⟩))
      (Finset.le_min' _ _ _ fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨g, hg, rfl⟩; exact (hBounds g hg).2.2.1)
    rw [hMax, hMin]; omega

/-- **Parametric Uniform `-4` Fox `L¹` Drop with Chiral Newton-Span Preservation Across
`T(-(a + 4), b; 3, 1) ~_{AC} T(a + 1, b; 3, 1)`** (`∀ a b : ℕ`). -/
theorem twistedBSTower_reflection_uniform_fox_drop (a b : ℕ) :
    ACEquiv (twistedBSTower (-((a : ℤ) + 4)) (b : ℤ) 3 1)
      (twistedBSTower ((a : ℤ) + 1) (b : ℤ) 3 1) ∧
    l1Norm (foxDetAb (twistedBSTower ((a : ℤ) + 1) (b : ℤ) 3 1)) = 2 * a + 2 * b + 9 ∧
    l1Norm (foxDetAb (twistedBSTower (-((a : ℤ) + 4)) (b : ℤ) 3 1)) = 2 * a + 2 * b + 5 ∧
    newtonSpan 0 (foxDetAb (twistedBSTower (-((a : ℤ) + 4)) (b : ℤ) 3 1)) = a + 5 ∧
    newtonSpan 1 (foxDetAb (twistedBSTower (-((a : ℤ) + 4)) (b : ℤ) 3 1)) = b + 2 ∧
    (∀ s : ℕ,
      ¬ TwoSidedNielsenEquiv
          (stabilizeIter s (twistedBSTower (-((a : ℤ) + 4)) (b : ℤ) 3 1))
          (stabilizeIter s (twistedBSTower ((a : ℤ) + 1) (b : ℤ) 3 1))) := by
  have hRefl :
      ACEquiv (twistedBSTower (-((a : ℤ) + 4)) (b : ℤ) 3 1)
        (twistedBSTower ((a : ℤ) + 1) (b : ℤ) 3 1) := by
    have hEq : -((a : ℤ) + 1) - 3 = -((a : ℤ) + 4) := by omega
    rw [← hEq]
    exact acEquiv_twistedBSTower_reflect_left ((a : ℤ) + 1) (b : ℤ) 3 1
  have hL1P := l1Norm_foxDetAb_twistedBSTower_succ_nat a b
  have hL1N := l1Norm_foxDetAb_twistedBSTower_neg_add_four a b
  rcases newtonSpan_foxDetAb_twistedBSTower_neg_add_four a b with ⟨hS0, hS1⟩
  refine ⟨hRefl, hL1P, hL1N, hS0, hS1, fun s hNiel => ?_⟩
  have hEq := l1Norm_foxDetAb_twoSidedNielsenEquiv hNiel
  rw [l1Norm_foxDetAb_stabilizeIter, l1Norm_foxDetAb_stabilizeIter, hL1N, hL1P] at hEq
  omega

/-! ### Section 3: Complete Six-Pair Monomial-Orbit Separation on the Four-Vertex `X2` Reflection Orbit -/

private def wT12_0 : WordTwo := [letX, letX, letX, letX, letY, letXi, letY]
private def wT12_1 : WordTwo := [letY, letY, letY, letX, letYi, letYi, letX]
private def wTm42_0 : WordTwo := [letXi, letY, letX, letX, letX, letX, letY]
private def wT1m3_1 : WordTwo := [letYi, letYi, letX, letY, letY, letY, letX]

private lemma ew_T12_0 : evalWord wT12_0 = (twistedBSTower 1 2 3 1) 0 := by
  change (genX * (genX * (genX * (genX * (genY * (genX⁻¹ * (genY * 1))))))) = _
  dsimp only [twistedBSTower, twistedBSRelator, Matrix.cons_val_zero]
  have h13 : (1 : ℤ) + 3 = 4 := rfl
  rw [h13, zpow_one]; simp [pow_succ, mul_assoc]

private lemma ew_T12_1 : evalWord wT12_1 = (twistedBSTower 1 2 3 1) 1 := by
  change (genY * (genY * (genY * (genX * (genY⁻¹ * (genY⁻¹ * (genX * 1))))))) = _
  dsimp only [twistedBSTower, twistedBSRelatorY, Matrix.cons_val_one, Matrix.cons_val_zero]
  have h21 : (2 : ℤ) + 1 = 3 := rfl
  rw [h21]; simp [pow_succ, mul_assoc]

private lemma ew_Tm42_0 : evalWord wTm42_0 = (twistedBSTower (-4) 2 3 1) 0 := by
  change (genX⁻¹ * (genY * (genX * (genX * (genX * (genX * (genY * 1))))))) = _
  dsimp only [twistedBSTower, twistedBSRelator, Matrix.cons_val_zero]
  have h1 : (-4 : ℤ) + 3 = -1 := rfl
  rw [h1, zpow_neg_one, zpow_neg, inv_inv]
  have h4 : (genX : FreeGroup (Fin 2)) ^ (4 : ℤ) = genX ^ (4 : ℕ) := rfl
  rw [h4]; simp [pow_succ, mul_assoc]

private lemma ew_Tm42_1 : evalWord wT12_1 = (twistedBSTower (-4) 2 3 1) 1 := ew_T12_1
private lemma ew_T1m3_0 : evalWord wT12_0 = (twistedBSTower 1 (-3) 3 1) 0 := ew_T12_0

private lemma ew_T1m3_1 : evalWord wT1m3_1 = (twistedBSTower 1 (-3) 3 1) 1 := by
  change (genY⁻¹ * (genY⁻¹ * (genX * (genY * (genY * (genY * (genX * 1))))))) = _
  dsimp only [twistedBSTower, twistedBSRelatorY, Matrix.cons_val_one, Matrix.cons_val_zero]
  have h1 : (-3 : ℤ) + 1 = -2 := rfl
  have h2 : (genY : FreeGroup (Fin 2)) ^ (-2 : ℤ) = (genY ^ (2 : ℕ))⁻¹ := rfl
  have h3 : ((genY : FreeGroup (Fin 2)) ^ (-3 : ℤ))⁻¹ = genY ^ (3 : ℕ) := by group
  rw [h1, h2, h3]; simp [pow_succ, mul_assoc]

private lemma ew_Tm4m3_0 : evalWord wTm42_0 = (twistedBSTower (-4) (-3) 3 1) 0 := ew_Tm42_0
private lemma ew_Tm4m3_1 : evalWord wT1m3_1 = (twistedBSTower (-4) (-3) 3 1) 1 := ew_T1m3_1

/-- **Complete Four-Vertex Reflection Orbit Theorem on `X2 = T(1, 2; 3, 1)`**:
All four length-14 reflection vertices `{T(1, 2; 3, 1), T(-4, 2; 3, 1), T(1, -3; 3, 1),
T(-4, -3; 3, 1)}` are mutually `ACEquiv` in rank 2, yet **all 6 pairs** are strictly separated
under `TwoSidedNielsenEquiv` after arbitrary `s`-fold stabilization (`∀ s : ℕ`) with pairwise
rank-2 `maxPassiveRelLen * numAC3Steps` lower bounds `(3, 5, 6, 2, 4, 3)`. -/
theorem four_vertex_reflection_orbit_length14CensusX2 :
    ACEquiv (twistedBSTower (-4) 2 3 1) length14CensusX2 ∧
    ACEquiv (twistedBSTower 1 (-3) 3 1) length14CensusX2 ∧
    ACEquiv (twistedBSTower (-4) (-3) 3 1) length14CensusX2 ∧
    ((∀ s : ℕ, ¬ TwoSidedNielsenEquiv (stabilizeIter s length14CensusX2)
        (stabilizeIter s (twistedBSTower (-4) 2 3 1))) ∧
     (∀ path : ACPath length14CensusX2 (twistedBSTower (-4) 2 3 1),
        3 ≤ ac3FoxWork path ∧ 3 ≤ maxPassiveRelLen path * numAC3Steps path ∧
        1 ≤ numAC3Steps path)) ∧
    ((∀ s : ℕ, ¬ TwoSidedNielsenEquiv (stabilizeIter s length14CensusX2)
        (stabilizeIter s (twistedBSTower 1 (-3) 3 1))) ∧
     (∀ path : ACPath length14CensusX2 (twistedBSTower 1 (-3) 3 1),
        5 ≤ ac3FoxWork path ∧ 5 ≤ maxPassiveRelLen path * numAC3Steps path ∧
        1 ≤ numAC3Steps path)) ∧
    ((∀ s : ℕ, ¬ TwoSidedNielsenEquiv (stabilizeIter s length14CensusX2)
        (stabilizeIter s (twistedBSTower (-4) (-3) 3 1))) ∧
     (∀ path : ACPath length14CensusX2 (twistedBSTower (-4) (-3) 3 1),
        6 ≤ ac3FoxWork path ∧ 6 ≤ maxPassiveRelLen path * numAC3Steps path ∧
        1 ≤ numAC3Steps path)) ∧
    ((∀ s : ℕ, ¬ TwoSidedNielsenEquiv (stabilizeIter s (twistedBSTower (-4) 2 3 1))
        (stabilizeIter s (twistedBSTower 1 (-3) 3 1))) ∧
     (∀ path : ACPath (twistedBSTower (-4) 2 3 1) (twistedBSTower 1 (-3) 3 1),
        2 ≤ ac3FoxWork path ∧ 2 ≤ maxPassiveRelLen path * numAC3Steps path ∧
        1 ≤ numAC3Steps path)) ∧
    ((∀ s : ℕ, ¬ TwoSidedNielsenEquiv (stabilizeIter s (twistedBSTower (-4) 2 3 1))
        (stabilizeIter s (twistedBSTower (-4) (-3) 3 1))) ∧
     (∀ path : ACPath (twistedBSTower (-4) 2 3 1) (twistedBSTower (-4) (-3) 3 1),
        4 ≤ ac3FoxWork path ∧ 4 ≤ maxPassiveRelLen path * numAC3Steps path ∧
        1 ≤ numAC3Steps path)) ∧
    ((∀ s : ℕ, ¬ TwoSidedNielsenEquiv (stabilizeIter s (twistedBSTower 1 (-3) 3 1))
        (stabilizeIter s (twistedBSTower (-4) (-3) 3 1))) ∧
     (∀ path : ACPath (twistedBSTower 1 (-3) 3 1) (twistedBSTower (-4) (-3) 3 1),
        3 ≤ ac3FoxWork path ∧ 3 ≤ maxPassiveRelLen path * numAC3Steps path ∧
        1 ≤ numAC3Steps path)) := by
  have h1 : ACEquiv (twistedBSTower (-4) 2 3 1) length14CensusX2 :=
    acEquiv_twistedBSTower_reflect_left 1 2 3 1
  have h2 : ACEquiv (twistedBSTower 1 (-3) 3 1) length14CensusX2 :=
    acEquiv_twistedBSTower_reflect_right 1 2 3 1
  have h3 : ACEquiv (twistedBSTower (-4) (-3) 3 1) length14CensusX2 :=
    (acEquiv_twistedBSTower_reflect_left 1 (-3) 3 1).trans h2
  refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact pairwise_obstruction_of_checkMonomialDistGe (K := 3) (by decide)
      ew_T12_0 ew_T12_1 ew_Tm42_0 ew_Tm42_1 (by decide +kernel)
  · exact pairwise_obstruction_of_checkMonomialDistGe (K := 5) (by decide)
      ew_T12_0 ew_T12_1 ew_T1m3_0 ew_T1m3_1 (by decide +kernel)
  · exact pairwise_obstruction_of_checkMonomialDistGe (K := 6) (by decide)
      ew_T12_0 ew_T12_1 ew_Tm4m3_0 ew_Tm4m3_1 (by decide +kernel)
  · exact pairwise_obstruction_of_checkMonomialDistGe (K := 2) (by decide)
      ew_Tm42_0 ew_Tm42_1 ew_T1m3_0 ew_T1m3_1 (by decide +kernel)
  · exact pairwise_obstruction_of_checkMonomialDistGe (K := 4) (by decide)
      ew_Tm42_0 ew_Tm42_1 ew_Tm4m3_0 ew_Tm4m3_1 (by decide +kernel)
  · exact pairwise_obstruction_of_checkMonomialDistGe (K := 3) (by decide)
      ew_T1m3_0 ew_T1m3_1 ew_Tm4m3_0 ew_Tm4m3_1 (by decide +kernel)

end
end TruthMines.AndrewsCurtisConjecture
