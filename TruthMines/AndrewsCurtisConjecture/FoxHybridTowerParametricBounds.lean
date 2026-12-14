import TruthMines.AndrewsCurtisConjecture.FoxAugmentationAndCrowellFoxIdentity

/-!
# Parametric Fox-Jacobian Law and Full `Aut(F₂)` vs. Stabilized-Nielsen Separation on the Hybrid Tower `H(a, n)`

Establishes the exact two-parameter Fox-Jacobian `L¹` norm, coordinate Newton-polygon spans, and
`peak × AC3-count` product lower bounds across the positive **Hybrid Baumslag–Solitar / Twisted-BS
Tower** `hybridTower ((a : ℤ) + 1) ((n : ℤ) + 1)` (`∀ a n : ℕ`, unifying `AK(n + 1) ~_{AC} H(1, n + 1)`,
`P₂(n + 1) ~_{AC} H(2, n + 1)`, and Panteleev–Ushakov's length-16 benchmark `H(3, 2)`):

1. **`l1Norm_foxDetAb_hybridTower_pos` & `newtonSpan_foxDetAb_hybridTower_pos`**:
   - `l1Norm (foxDetAb (hybridTower (a + 1) (n + 1))) = 2 * a + 2 * n + 5` (`∀ a n : ℕ`).
   - `(newtonSpan 0, newtonSpan 1) = (a + 2, n + 3)` vs. `(n + 3, a + 2)` under `autSwap`.
2. **Two-Parameter Full Rank-2 `Aut(F₂)` Invariance vs. Arbitrary-`s` Stabilized Two-Sided Nielsen
   Separation (`rankTwo_autF2_vs_stabilized_nielsen_separation_hybridTower_pos`)**:
   Whenever `a ≠ n + 1`, `hybridTower (a + 1) (n + 1)` is unconditionally `ACEquiv`-invariant under
   **all `φ ∈ Aut(F₂)`** in rank 2 (`s = 0`), yet strictly separated from its `autSwap` image (and
   from every free-group basis) under `TwoSidedNielsenEquiv` after **arbitrary** `s`-fold
   stabilization (`∀ s : ℕ`).
3. **Unbounded `AC3` Work on the `ACTrivial` Slice `H(a + 1, 1)` and `AK(n + 1) ~_{AC} H(1, n + 1)`
   Stabilized-Nielsen Separation**:
   - `hybridTower_one_right_acTrivial_yet_unbounded_ac3_work`: Along `n = 0`, `H(a + 1, 1)` is
     rank-2 `ACTrivial` yet forces `maxPassiveRelLen path * numAC3Steps path ≥ a + 2`.
   - `akbulutKirby_vs_hybridTower_stabilized_nielsen_separation`: For all `n : ℕ`,
     `akbulutKirby (n + 1) ~_{AC} hybridTower 1 (n + 1)` in rank 2, yet `L¹ = 2n + 3` vs. `2n + 5`
     separates them under `TwoSidedNielsenEquiv` after arbitrary `s`-fold stabilization (`∀ s : ℕ`).
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

noncomputable section

/-! ### Section 1: Reusable Non-Negative Support & Augmentation `L¹` Decomposition -/

lemma coeff_add_apply {G : Type*} (A B : MonoidAlgebra ℤ G) (y : G) :
    (A + B).coeff y = A.coeff y + B.coeff y := rfl

lemma coeff_nonneg_single_pos {G : Type*} (x y : G) {c : ℤ} (hc : 0 ≤ c) :
    0 ≤ (MonoidAlgebra.single x c).coeff y := by
  classical
  by_cases h : x = y
  · subst h; simp [hc]
  · simp [MonoidAlgebra.coeff_single, h]

lemma coeff_nonneg_sum_single {G ι : Type*}
    (s : Finset ι) (f : ι → G) (y : G) :
    0 ≤ (∑ i ∈ s, MonoidAlgebra.single (f i) (1 : ℤ)).coeff y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, coeff_add_apply]
    have h1 := coeff_nonneg_single_pos (f a) y (by omega : (0 : ℤ) ≤ 1)
    omega

lemma coeff_single_eq_zero_of_ne {G : Type*} {x y : G} (c : ℤ) (h : x ≠ y) :
    (MonoidAlgebra.single x c).coeff y = 0 := by
  classical
  simp [MonoidAlgebra.coeff_single, h]

lemma coeff_sum_single_eq_zero_of_forall_ne {G ι : Type*}
    (s : Finset ι) (f : ι → G) (y : G) (h : ∀ i ∈ s, f i ≠ y) :
    (∑ i ∈ s, MonoidAlgebra.single (f i) (1 : ℤ)).coeff y = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, coeff_add_apply,
      coeff_single_eq_zero_of_ne 1 (h a (Finset.mem_insert_self a s')),
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi)), add_zero]

lemma coeff_sum_single_pos_of_mem {G ι : Type*}
    (s : Finset ι) (f : ι → G) {i₀ : ι} (hi₀ : i₀ ∈ s) :
    1 ≤ (∑ i ∈ s, MonoidAlgebra.single (f i) (1 : ℤ)).coeff (f i₀) := by
  classical
  rw [← Finset.insert_erase hi₀, Finset.sum_insert (Finset.notMem_erase i₀ s), coeff_add_apply]
  have h1 : (MonoidAlgebra.single (f i₀) (1 : ℤ)).coeff (f i₀) = 1 := by simp
  have h2 := coeff_nonneg_sum_single (s.erase i₀) f (f i₀)
  omega

lemma l1Norm_eq_toNat_augHomGroup_of_nonneg {G : Type*} [Monoid G]
    (P : MonoidAlgebra ℤ G) (hNonneg : ∀ g, 0 ≤ P.coeff g) :
    l1Norm P = (augHomGroup P).toNat := by
  classical
  have hAug : augHomGroup P = ∑ g ∈ P.coeff.support, P.coeff g := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single P]
    change augHomGroup (∑ g ∈ P.coeff.support, MonoidAlgebra.single g (P.coeff g)) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun g _ => augHomGroup_single g (P.coeff g)
  have hSumEq : (∑ g ∈ P.coeff.support, P.coeff g) = ↑(l1Norm P) := by
    unfold l1Norm
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun g _ => (Int.natAbs_of_nonneg (hNonneg g)).symm
  rw [hAug, hSumEq, Int.toNat_natCast]

/-- Master `L¹` and support theorem for `P - N` when `P, N ≥ 0` have disjoint supports. -/
theorem support_and_l1Norm_sub_of_nonneg_disjoint {G : Type*} [Monoid G] [DecidableEq G]
    (P N : MonoidAlgebra ℤ G)
    (hP : ∀ g, 0 ≤ P.coeff g) (hN : ∀ g, 0 ≤ N.coeff g)
    (hDisj : Disjoint P.coeff.support N.coeff.support) :
    (P - N).coeff.support = P.coeff.support ∪ N.coeff.support ∧
    l1Norm (P - N) = (augHomGroup P + augHomGroup N).toNat := by
  have hSupp : (P - N).coeff.support = P.coeff.support ∪ N.coeff.support := by
    ext x
    simp only [Finsupp.mem_support_iff, Finset.mem_union]
    change P.coeff x - N.coeff x ≠ 0 ↔ P.coeff x ≠ 0 ∨ N.coeff x ≠ 0
    by_cases hPx : P.coeff x = 0
    · simp [hPx]
    · have hNx : N.coeff x = 0 := by
        by_contra hNz
        exact Finset.disjoint_left.mp hDisj
          (Finsupp.mem_support_iff.mpr hPx) (Finsupp.mem_support_iff.mpr hNz)
      simp [hPx, hNx]
  refine ⟨hSupp, ?_⟩
  rw [l1Norm_sub_eq_add_of_disjoint_support P N hDisj,
    l1Norm_eq_toNat_augHomGroup_of_nonneg P hP,
    l1Norm_eq_toNat_augHomGroup_of_nonneg N hN]
  have hAugP : 0 ≤ augHomGroup P := by
    conv_rhs => rw [← MonoidAlgebra.sum_coeff_single P]
    change 0 ≤ augHomGroup (∑ g ∈ P.coeff.support, MonoidAlgebra.single g (P.coeff g))
    rw [map_sum]
    refine Finset.sum_nonneg fun g _ => ?_
    rw [augHomGroup_single]; exact hP g
  have hAugN : 0 ≤ augHomGroup N := by
    conv_rhs => rw [← MonoidAlgebra.sum_coeff_single N]
    change 0 ≤ augHomGroup (∑ g ∈ N.coeff.support, MonoidAlgebra.single g (N.coeff g))
    rw [map_sum]
    refine Finset.sum_nonneg fun g _ => ?_
    rw [augHomGroup_single]; exact hN g
  omega

/-! ### Section 2: Closed-Form Fox Partial Derivatives of `twistedBSRelator ((a : ℤ) + 1) 1` -/

private lemma abHom_genX_nat_hyb (k : ℕ) : abHom 2 (genX ^ k) = abPt k 0 := by
  induction k with
  | zero => simp [abPt_zero_zero]
  | succ m ih => rw [pow_succ, map_mul, ih, abHom_two_genX, abPt_mul]; push_cast; rfl

private lemma foxDerivAb_genX_nat_hyb (k : ℕ) :
    foxDerivAb 0 (genX ^ k) = ∑ i ∈ Finset.range k, MonoidAlgebra.single (abPt i 0) 1 ∧
    foxDerivAb 1 (genX ^ k) = 0 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, foxDerivAb_mul, foxDerivAb_mul, ih.1, ih.2]
    have h0 : foxDerivAb 0 (genX : FreeGroup (Fin 2)) = 1 := foxDerivAb_of 0 0
    have h1 : foxDerivAb 1 (genX : FreeGroup (Fin 2)) = 0 := foxDerivAb_of 1 0
    rw [h0, h1, mul_one, mul_zero, add_zero, abOf_eq_single, abHom_genX_nat_hyb,
      Finset.sum_range_succ]
    exact ⟨rfl, rfl⟩

private lemma foxDerivAb_genX_inv_nat_hyb (k : ℕ) :
    foxDerivAb 0 ((genX ^ k)⁻¹) =
      - ∑ i ∈ Finset.range k, MonoidAlgebra.single (abPt (-((i : ℤ) + 1)) 0) 1 ∧
    foxDerivAb 1 ((genX ^ k)⁻¹) = 0 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hInv : (genX ^ (m + 1))⁻¹ = (genX ^ m)⁻¹ * genX⁻¹ := by group
    have hAbInv : abHom 2 ((genX ^ m)⁻¹) = abPt (-(m : ℤ)) 0 := by
      rw [map_inv, abHom_genX_nat_hyb]
      apply mul_left_cancel (a := abPt m 0)
      rw [mul_inv_cancel, abPt_mul, add_neg_cancel, add_zero, abPt_zero_zero]
    rw [hInv, foxDerivAb_mul, foxDerivAb_mul, ih.1, ih.2, foxDerivAb_inv, foxDerivAb_inv]
    have h0 : foxDerivAb 0 (genX : FreeGroup (Fin 2)) = 1 := foxDerivAb_of 0 0
    have h1 : foxDerivAb 1 (genX : FreeGroup (Fin 2)) = 0 := foxDerivAb_of 1 0
    rw [h0, h1, mul_one, mul_zero, neg_zero, mul_zero, add_zero,
      abOf_eq_single, abOf_eq_single, hAbInv, abHom_two_genX_inv,
      Finset.sum_range_succ, neg_add, mul_neg, MonoidAlgebra.single_mul_single, abPt_mul]
    have ha : -(m : ℤ) + -1 = -((m : ℤ) + 1) := by omega
    rw [ha, add_zero]
    exact ⟨rfl, rfl⟩

lemma foxDerivAb_twistedBSRelator_succ_one (a : ℕ) :
    foxDerivAb 0 (twistedBSRelator ((a : ℤ) + 1) 1) =
      MonoidAlgebra.single (abPt 0 0) 1 +
        (MonoidAlgebra.single (abPt 0 0) 1 - MonoidAlgebra.single (abPt 0 1) 1) *
          (∑ i ∈ Finset.range (a + 1), MonoidAlgebra.single (abPt ((i : ℤ) + 1) 0) 1) ∧
    foxDerivAb 1 (twistedBSRelator ((a : ℤ) + 1) 1) =
      MonoidAlgebra.single (abPt ((a : ℤ) + 2) 0) 1 +
        MonoidAlgebra.single (abPt 1 1) 1 := by
  have hRel :
      twistedBSRelator ((a : ℤ) + 1) 1 = genX ^ (a + 2) * genY * (genX ^ (a + 1))⁻¹ * genY := by
    dsimp only [twistedBSRelator]
    have h1 : (a : ℤ) + 1 + 1 = ((a + 2 : ℕ) : ℤ) := by push_cast; omega
    have h2 : (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [h1, h2, zpow_natCast, zpow_natCast]
  rw [hRel]
  have hy0 : foxDerivAb 0 (genY : FreeGroup (Fin 2)) = 0 := foxDerivAb_of 0 1
  have hy1 : foxDerivAb 1 (genY : FreeGroup (Fin 2)) = 1 := foxDerivAb_of 1 1
  constructor
  · rw [foxDerivAb_mul, foxDerivAb_mul, foxDerivAb_mul,
      (foxDerivAb_genX_nat_hyb (a + 2)).1, hy0,
      (foxDerivAb_genX_inv_nat_hyb (a + 1)).1]
    simp only [mul_zero, add_zero, mul_neg, abOf_eq_single, map_mul, map_inv,
      abHom_genX_nat_hyb, abHom_two_genY, abPt_mul]
    have hSplitHead :
        (∑ i ∈ Finset.range (a + 2), MonoidAlgebra.single (abPt i 0) (1 : ℤ)) =
        MonoidAlgebra.single (abPt 0 0) 1 +
          ∑ i ∈ Finset.range (a + 1), MonoidAlgebra.single (abPt ((i : ℤ) + 1) 0) 1 := by
      rw [Finset.sum_range_succ', add_comm, Nat.cast_zero]
      rfl
    have hReflect :
        MonoidAlgebra.single (abPt ((a + 2 : ℕ) : ℤ) (0 + 1)) (1 : ℤ) *
          (∑ i ∈ Finset.range (a + 1), MonoidAlgebra.single (abPt (-((i : ℤ) + 1)) 0) 1) =
        MonoidAlgebra.single (abPt 0 1) 1 *
          (∑ i ∈ Finset.range (a + 1), MonoidAlgebra.single (abPt ((i : ℤ) + 1) 0) 1) := by
      conv_lhs => rw [← Finset.sum_range_reflect]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiLt : i < a + 1 := Finset.mem_range.mp hi
      rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, abPt_mul, abPt_mul]
      have hx : ((a + 2 : ℕ) : ℤ) + -(((a + 1 - 1 - i : ℕ) : ℤ) + 1) = 0 + ((i : ℤ) + 1) := by
        push_cast; omega
      rw [hx]; simp
    rw [hSplitHead, hReflect, sub_mul]
    have hOneL :
        MonoidAlgebra.single (abPt 0 0) (1 : ℤ) *
          (∑ i ∈ Finset.range (a + 1), MonoidAlgebra.single (abPt ((i : ℤ) + 1) 0) 1) =
        ∑ i ∈ Finset.range (a + 1), MonoidAlgebra.single (abPt ((i : ℤ) + 1) 0) 1 := by
      rw [abPt_zero_zero, ← MonoidAlgebra.one_def, one_mul]
    rw [hOneL]; abel
  · rw [foxDerivAb_mul, foxDerivAb_mul, foxDerivAb_mul,
      (foxDerivAb_genX_nat_hyb (a + 2)).2, hy1,
      (foxDerivAb_genX_inv_nat_hyb (a + 1)).2]
    have hAbInv : abHom 2 ((genX ^ (a + 1))⁻¹) = abPt (-((a : ℤ) + 1)) 0 := by
      rw [map_inv, abHom_genX_nat_hyb]
      apply mul_left_cancel (a := abPt ((a + 1 : ℕ) : ℤ) 0)
      rw [mul_inv_cancel, abPt_mul]
      have hx : ((a + 1 : ℕ) : ℤ) + -((a : ℤ) + 1) = 0 := by push_cast; omega
      rw [hx, add_zero, abPt_zero_zero]
    simp only [zero_add, mul_one, mul_zero, add_zero, abOf_eq_single, map_mul,
      abHom_genX_nat_hyb, abHom_two_genY, hAbInv, abPt_mul]
    have hx1 : ((a + 2 : ℕ) : ℤ) = (a : ℤ) + 2 := by push_cast; omega
    have hx2 : (a : ℤ) + 2 + -((a : ℤ) + 1) = 1 := by omega
    rw [hx1, hx2]

/-! ### Section 3: Closed-Form Fox Determinant, `L¹` Norm & Newton Spans of `H(a + 1, n + 1)` -/

def hybridPosPart (a n : ℕ) : AbGroupRing 2 :=
  MonoidAlgebra.single (abPt 0 (-1)) 1 +
  (∑ j ∈ Finset.range (n + 1), MonoidAlgebra.single (abPt 0 ((j : ℤ) + 2)) 1) +
  (∑ i ∈ Finset.range (a + 1), MonoidAlgebra.single (abPt ((i : ℤ) + 1) (-1)) 1)

def hybridNegPart (a n : ℕ) : AbGroupRing 2 :=
  (∑ j ∈ Finset.range (n + 1), MonoidAlgebra.single (abPt (-1) j) 1) +
  (∑ i ∈ Finset.range (a + 1), MonoidAlgebra.single (abPt ((i : ℤ) + 1) 0) 1)

private lemma tele_y_hyb (n : ℕ) :
    (MonoidAlgebra.single (abPt 0 0) (1 : ℤ) - MonoidAlgebra.single (abPt 0 1) 1) *
      (∑ j ∈ Finset.range (n + 1), MonoidAlgebra.single (abPt 0 j) 1) =
    MonoidAlgebra.single (abPt 0 0) 1 - MonoidAlgebra.single (abPt 0 ((n : ℤ) + 1)) 1 := by
  induction n with
  | zero =>
    have h0 : Finset.range (0 + 1) = {0} := rfl
    rw [h0, Finset.sum_singleton, Nat.cast_zero, zero_add,
      abPt_zero_zero, ← MonoidAlgebra.one_def, mul_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, abPt_mul, abPt_mul,
      mul_one]
    have h1 : (0 : ℤ) + ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; omega
    have h2 : (1 : ℤ) + ((k + 1 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) + 1 := by push_cast; omega
    have hz : (0 : ℤ) + 0 = 0 := rfl
    rw [hz, h1, h2]; abel

private lemma tele_x_hyb (a : ℕ) :
    (MonoidAlgebra.single (abPt (-1) 0) (1 : ℤ) - MonoidAlgebra.single (abPt 0 0) 1) *
      (∑ i ∈ Finset.range (a + 1), MonoidAlgebra.single (abPt ((i : ℤ) + 1) 0) 1) =
    MonoidAlgebra.single (abPt 0 0) 1 - MonoidAlgebra.single (abPt ((a : ℤ) + 1) 0) 1 := by
  induction a with
  | zero =>
    have h0 : Finset.range (0 + 1) = {0} := rfl
    rw [h0, Finset.sum_singleton, Nat.cast_zero, zero_add, sub_mul,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, abPt_mul, abPt_mul,
      mul_one]
    have h1 : (-1 : ℤ) + 1 = 0 := rfl
    have h2 : (0 : ℤ) + 1 = 1 := rfl
    have hz : (0 : ℤ) + 0 = 0 := rfl
    rw [h1, h2, hz]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, abPt_mul, abPt_mul,
      mul_one]
    have h1 : (-1 : ℤ) + (((k + 1 : ℕ) : ℤ) + 1) = (k : ℤ) + 1 := by push_cast; omega
    have h2 : (0 : ℤ) + (((k + 1 : ℕ) : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) + 1 := by push_cast; omega
    have hz : (0 : ℤ) + 0 = 0 := rfl
    rw [h1, h2, hz]; abel

private lemma hyb_ring_expand {R : Type} [CommRing R] (u b y e d x : R) :
    (-u + b * y) * (e + d * x) =
      -(u * e) - u * (d * x) + (b * y) * e + (b * x) * (d * y) := by
  ring

theorem foxDetAb_hybridTower_pos_eq (a n : ℕ) :
    foxDetAb (hybridTower ((a : ℤ) + 1) ((n : ℤ) + 1)) =
      hybridPosPart a n - hybridNegPart a n := by
  rw [foxDetAb_two]
  dsimp only [hybridTower, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [(foxDerivAb_baumslagSolitarRelator_succ n).1,
    (foxDerivAb_baumslagSolitarRelator_succ n).2,
    (foxDerivAb_twistedBSRelator_succ_one a).1,
    (foxDerivAb_twistedBSRelator_succ_one a).2]
  let Sy : AbGroupRing 2 := ∑ j ∈ Finset.range (n + 1), MonoidAlgebra.single (abPt 0 j) 1
  let Sx : AbGroupRing 2 :=
    ∑ i ∈ Finset.range (a + 1), MonoidAlgebra.single (abPt ((i : ℤ) + 1) 0) 1
  rw [hyb_ring_expand
    (MonoidAlgebra.single (abPt 0 (-1)) (1 : ℤ))
    (MonoidAlgebra.single (abPt (-1) 0) (1 : ℤ) - MonoidAlgebra.single (abPt 0 0) 1) Sy
    (MonoidAlgebra.single (abPt 0 0) (1 : ℤ))
    (MonoidAlgebra.single (abPt 0 0) (1 : ℤ) - MonoidAlgebra.single (abPt 0 1) 1) Sx,
    tele_x_hyb a, tele_y_hyb n]
  have hOneR : ∀ z : AbGroupRing 2, z * MonoidAlgebra.single (abPt 0 0) 1 = z := fun z => by
    rw [abPt_zero_zero, ← MonoidAlgebra.one_def, mul_one]
  rw [hOneR, hOneR]
  have hLinX :
      MonoidAlgebra.single (abPt 0 (-1)) (1 : ℤ) *
        ((MonoidAlgebra.single (abPt 0 0) 1 - MonoidAlgebra.single (abPt 0 1) 1) * Sx) =
      (∑ i ∈ Finset.range (a + 1), MonoidAlgebra.single (abPt ((i : ℤ) + 1) (-1)) 1) - Sx := by
    rw [← mul_assoc, mul_sub, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      abPt_mul, abPt_mul, mul_one, sub_mul]
    have h1 : (-1 : ℤ) + 0 = -1 := rfl
    have h2 : (-1 : ℤ) + 1 = 0 := rfl
    have hz : (0 : ℤ) + 0 = 0 := rfl
    rw [hz, h1, h2, abPt_zero_zero, ← MonoidAlgebra.one_def, one_mul]
    congr 1
    dsimp only [Sx]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MonoidAlgebra.single_mul_single, abPt_mul]; simp
  have hLinY :
      (MonoidAlgebra.single (abPt (-1) 0) (1 : ℤ) - MonoidAlgebra.single (abPt 0 0) 1) * Sy =
      (∑ j ∈ Finset.range (n + 1), MonoidAlgebra.single (abPt (-1) j) 1) - Sy := by
    rw [sub_mul, abPt_zero_zero, ← MonoidAlgebra.one_def, one_mul]
    congr 1
    dsimp only [Sy]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MonoidAlgebra.single_mul_single, abPt_mul]; simp
  rw [hLinX, hLinY]
  have hSyShift :
      MonoidAlgebra.single (abPt 0 ((n : ℤ) + 2)) (1 : ℤ) - MonoidAlgebra.single (abPt 0 1) 1 +
        Sy - (MonoidAlgebra.single (abPt 0 0) 1 - MonoidAlgebra.single (abPt 0 ((n : ℤ) + 1)) 1) =
      ∑ j ∈ Finset.range (n + 1), MonoidAlgebra.single (abPt 0 ((j : ℤ) + 2)) 1 := by
    dsimp only [Sy]
    cases n with
    | zero =>
      have h0 : Finset.range (0 + 1) = {0} := rfl
      rw [h0, Finset.sum_singleton, Finset.sum_singleton, Nat.cast_zero, zero_add]
      have hAb0 : ∀ {G : Type} [AddCommGroup G] (a2 a1 a0 : G),
          a2 - a1 + a0 - (a0 - a1) = a2 := by intros; abel
      exact hAb0 _ _ _
    | succ k =>
      have hL :
          (∑ j ∈ Finset.range (k + 1 + 1), MonoidAlgebra.single (abPt 0 j) (1 : ℤ)) =
          MonoidAlgebra.single (abPt 0 0) 1 + MonoidAlgebra.single (abPt 0 1) 1 +
            ∑ j ∈ Finset.range k, MonoidAlgebra.single (abPt 0 ((j : ℤ) + 2)) 1 := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_add, Nat.cast_one]
        have hS :
            (∑ j ∈ Finset.range k, MonoidAlgebra.single (abPt 0 ((j + 1 + 1 : ℕ) : ℤ)) (1 : ℤ)) =
            ∑ j ∈ Finset.range k, MonoidAlgebra.single (abPt 0 ((j : ℤ) + 2)) 1 :=
          Finset.sum_congr rfl fun j _ => by
            have hj : ((j + 1 + 1 : ℕ) : ℤ) = (j : ℤ) + 2 := by push_cast; omega
            rw [hj]
        rw [hS]
        have hAbL : ∀ {G : Type} [AddCommGroup G] (s b a : G), (s + b) + a = a + b + s := by
          intros; abel
        exact hAbL _ _ _
      have hR :
          (∑ j ∈ Finset.range (k + 1 + 1), MonoidAlgebra.single (abPt 0 ((j : ℤ) + 2)) (1 : ℤ)) =
          (∑ j ∈ Finset.range k, MonoidAlgebra.single (abPt 0 ((j : ℤ) + 2)) 1) +
            MonoidAlgebra.single (abPt 0 (((k + 1 : ℕ) : ℤ) + 1)) 1 +
            MonoidAlgebra.single (abPt 0 (((k + 1 : ℕ) : ℤ) + 2)) 1 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hk1 : (k : ℤ) + 2 = ((k + 1 : ℕ) : ℤ) + 1 := by push_cast; omega
        rw [hk1]
      rw [hL, hR]
      have hAbS : ∀ {G : Type} [AddCommGroup G] (c2 a1 a0 s c1 : G),
          c2 - a1 + (a0 + a1 + s) - (a0 - c1) = s + c1 + c2 := by intros; abel
      exact hAbS _ _ _ _ _
  have hCorner :
      (MonoidAlgebra.single (abPt (-1) ((n : ℤ) + 1)) (1 : ℤ) -
          MonoidAlgebra.single (abPt (-1) 0) 1) *
        (MonoidAlgebra.single (abPt ((a : ℤ) + 2) 0) 1 + MonoidAlgebra.single (abPt 1 1) 1) =
      MonoidAlgebra.single (abPt ((a : ℤ) + 1) ((n : ℤ) + 1)) 1 +
        MonoidAlgebra.single (abPt 0 ((n : ℤ) + 2)) 1 -
        MonoidAlgebra.single (abPt ((a : ℤ) + 1) 0) 1 -
        MonoidAlgebra.single (abPt 0 1) 1 := by
    simp only [sub_mul, mul_add, MonoidAlgebra.single_mul_single, abPt_mul, mul_one]
    have hx1 : (-1 : ℤ) + ((a : ℤ) + 2) = (a : ℤ) + 1 := by omega
    have hx2 : (-1 : ℤ) + 1 = 0 := rfl
    have hy1 : (n : ℤ) + 1 + 0 = (n : ℤ) + 1 := by omega
    have hy2 : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by omega
    have hy3 : (0 : ℤ) + 0 = 0 := rfl
    have hy4 : (0 : ℤ) + 1 = 1 := rfl
    rw [hx1, hx2, hy1, hy2, hy3, hy4]; abel
  have hCross :
      (MonoidAlgebra.single (abPt 0 0) (1 : ℤ) -
          MonoidAlgebra.single (abPt ((a : ℤ) + 1) 0) 1) *
        (MonoidAlgebra.single (abPt 0 0) 1 -
          MonoidAlgebra.single (abPt 0 ((n : ℤ) + 1)) 1) =
      (MonoidAlgebra.single (abPt 0 0) 1 -
          MonoidAlgebra.single (abPt 0 ((n : ℤ) + 1)) 1) -
        MonoidAlgebra.single (abPt ((a : ℤ) + 1) 0) 1 +
        MonoidAlgebra.single (abPt ((a : ℤ) + 1) ((n : ℤ) + 1)) 1 := by
    simp only [sub_mul, mul_sub, MonoidAlgebra.single_mul_single, abPt_mul, mul_one]
    have hz : (0 : ℤ) + 0 = 0 := rfl
    have hx : (a : ℤ) + 1 + 0 = (a : ℤ) + 1 := by omega
    have hy : (0 : ℤ) + ((n : ℤ) + 1) = (n : ℤ) + 1 := by omega
    rw [hz, hx, hy]; abel
  rw [hCorner, hCross]
  dsimp only [hybridPosPart, hybridNegPart]
  rw [← hSyShift]
  have hAb : ∀ {G : Type} [AddCommGroup G]
      (p11 p0n2 pa10 p01 u A3 Sx' B1 Sy' c0a1n : G),
      (p11 + p0n2 - pa10 - p01) -
        (-u - (A3 - Sx') + (B1 - Sy') + (c0a1n - pa10 + p11)) =
      (u + (p0n2 - p01 + Sy' - c0a1n) + A3) - (B1 + Sx') := by
    intros; abel
  exact hAb _ _ _ _ _ _ _ _ _ _

private lemma hybridPos_bounds {a n : ℕ} {g : AbGroup 2}
    (hg : (hybridPosPart a n).coeff g ≠ 0) :
    (0 ≤ abCoord 0 g ∧ abCoord 0 g ≤ (a : ℤ) + 1) ∧
    (abCoord 1 g = -1 ∨ (abCoord 0 g = 0 ∧ 2 ≤ abCoord 1 g ∧ abCoord 1 g ≤ (n : ℤ) + 2)) := by
  by_contra hNot
  apply hg
  unfold hybridPosPart
  rw [coeff_add_apply, coeff_add_apply]
  have h1 : (MonoidAlgebra.single (abPt 0 (-1)) (1 : ℤ)).coeff g = 0 :=
    coeff_single_eq_zero_of_ne 1 fun hEq => by
      subst hEq; apply hNot; simp; omega
  have h2 : (∑ j ∈ Finset.range (n + 1),
      MonoidAlgebra.single (abPt 0 ((j : ℤ) + 2)) (1 : ℤ)).coeff g = 0 :=
    coeff_sum_single_eq_zero_of_forall_ne _ _ g fun j hj hEq => by
      have hjLt := Finset.mem_range.mp hj
      subst hEq; apply hNot; simp; omega
  have h3 : (∑ i ∈ Finset.range (a + 1),
      MonoidAlgebra.single (abPt ((i : ℤ) + 1) (-1)) (1 : ℤ)).coeff g = 0 :=
    coeff_sum_single_eq_zero_of_forall_ne _ _ g fun i hi hEq => by
      have hiLt := Finset.mem_range.mp hi
      subst hEq; apply hNot; simp; omega
  rw [h1, h2, h3]; rfl

private lemma hybridNeg_bounds {a n : ℕ} {g : AbGroup 2}
    (hg : (hybridNegPart a n).coeff g ≠ 0) :
    (abCoord 0 g = -1 ∧ 0 ≤ abCoord 1 g ∧ abCoord 1 g ≤ n) ∨
    (1 ≤ abCoord 0 g ∧ abCoord 0 g ≤ (a : ℤ) + 1 ∧ abCoord 1 g = 0) := by
  by_contra hNot
  apply hg
  unfold hybridNegPart
  rw [coeff_add_apply]
  have h1 : (∑ j ∈ Finset.range (n + 1),
      MonoidAlgebra.single (abPt (-1) j) (1 : ℤ)).coeff g = 0 :=
    coeff_sum_single_eq_zero_of_forall_ne _ _ g fun j hj hEq => by
      have hjLt := Finset.mem_range.mp hj
      subst hEq; apply hNot
      refine Or.inl ⟨rfl, by simp, by simp only [abCoord_one_abPt]; omega⟩
  have h2 : (∑ i ∈ Finset.range (a + 1),
      MonoidAlgebra.single (abPt ((i : ℤ) + 1) 0) (1 : ℤ)).coeff g = 0 :=
    coeff_sum_single_eq_zero_of_forall_ne _ _ g fun i hi hEq => by
      have hiLt := Finset.mem_range.mp hi
      subst hEq; apply hNot
      refine Or.inr ⟨by simp only [abCoord_zero_abPt]; omega,
        by simp only [abCoord_zero_abPt]; omega, rfl⟩
  rw [h1, h2]; rfl

private lemma hybridPosNeg_props (a n : ℕ) :
    (∀ g, 0 ≤ (hybridPosPart a n).coeff g) ∧
    (∀ g, 0 ≤ (hybridNegPart a n).coeff g) ∧
    Disjoint (hybridPosPart a n).coeff.support (hybridNegPart a n).coeff.support := by
  classical
  have hP : ∀ g, 0 ≤ (hybridPosPart a n).coeff g := fun g => by
    unfold hybridPosPart
    rw [coeff_add_apply, coeff_add_apply]
    have h1 := coeff_nonneg_single_pos (abPt 0 (-1)) g (by omega : (0 : ℤ) ≤ 1)
    have h2 := coeff_nonneg_sum_single (Finset.range (n + 1)) (fun j => abPt 0 ((j : ℤ) + 2)) g
    have h3 := coeff_nonneg_sum_single (Finset.range (a + 1)) (fun i => abPt ((i : ℤ) + 1) (-1)) g
    omega
  have hN : ∀ g, 0 ≤ (hybridNegPart a n).coeff g := fun g => by
    unfold hybridNegPart
    rw [coeff_add_apply]
    have h1 := coeff_nonneg_sum_single (Finset.range (n + 1)) (fun j => abPt (-1) j) g
    have h2 := coeff_nonneg_sum_single (Finset.range (a + 1)) (fun i => abPt ((i : ℤ) + 1) 0) g
    omega
  refine ⟨hP, hN, ?_⟩
  rw [Finset.disjoint_left]
  intro g hgP hgN
  rcases (hybridPos_bounds (Finsupp.mem_support_iff.mp hgP)).2 with hy1 | ⟨hx0, hy2, _⟩ <;>
    rcases hybridNeg_bounds (Finsupp.mem_support_iff.mp hgN) with ⟨hxn, hyn, _⟩ | ⟨hxp, _, hyp⟩ <;>
    omega

/-- **Exact Two-Parameter Fox Determinant `L¹` Norm on `hybridTower (a + 1) (n + 1)`**:
For all `a n : ℕ`, `l1Norm (foxDetAb (hybridTower (a + 1) (n + 1))) = 2 * a + 2 * n + 5`. -/
theorem l1Norm_foxDetAb_hybridTower_pos (a n : ℕ) :
    l1Norm (foxDetAb (hybridTower ((a : ℤ) + 1) ((n : ℤ) + 1))) = 2 * a + 2 * n + 5 := by
  classical
  rw [foxDetAb_hybridTower_pos_eq]
  rcases hybridPosNeg_props a n with ⟨hP, hN, hDisj⟩
  rw [(support_and_l1Norm_sub_of_nonneg_disjoint _ _ hP hN hDisj).2]
  dsimp only [hybridPosPart, hybridNegPart]
  simp only [map_add, map_sum, augHomGroup_single, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]
  omega

/-- **Exact Coordinate Newton-Polygon Spans `(a + 2, n + 3)` on `hybridTower (a + 1) (n + 1)`**. -/
theorem newtonSpan_foxDetAb_hybridTower_pos (a n : ℕ) :
    newtonSpan 0 (foxDetAb (hybridTower ((a : ℤ) + 1) ((n : ℤ) + 1))) = a + 2 ∧
    newtonSpan 1 (foxDetAb (hybridTower ((a : ℤ) + 1) ((n : ℤ) + 1))) = n + 3 := by
  classical
  rw [foxDetAb_hybridTower_pos_eq]
  rcases hybridPosNeg_props a n with ⟨hP, hN, hDisj⟩
  have hSuppEq := (support_and_l1Norm_sub_of_nonneg_disjoint _ _ hP hN hDisj).1
  let S := (hybridPosPart a n - hybridNegPart a n).coeff.support
  have hMinX : abPt (-1) 0 ∈ S := by
    change _ ∈ (hybridPosPart a n - hybridNegPart a n).coeff.support
    rw [hSuppEq]
    refine Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr ?_)
    unfold hybridNegPart; rw [coeff_add_apply]
    have h1 := coeff_sum_single_pos_of_mem (Finset.range (n + 1))
      (fun j => abPt (-1) (j : ℤ)) (Finset.mem_range.mpr (Nat.zero_lt_succ n))
    have h2 := coeff_nonneg_sum_single (Finset.range (a + 1))
      (fun i => abPt ((i : ℤ) + 1) 0) (abPt (-1) 0)
    simp only [Nat.cast_zero] at h1; omega
  have hMaxX : abPt ((a : ℤ) + 1) 0 ∈ S := by
    change _ ∈ (hybridPosPart a n - hybridNegPart a n).coeff.support
    rw [hSuppEq]
    refine Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr ?_)
    unfold hybridNegPart; rw [coeff_add_apply]
    have h1 := coeff_nonneg_sum_single (Finset.range (n + 1))
      (fun j => abPt (-1) j) (abPt ((a : ℤ) + 1) 0)
    have h2 := coeff_sum_single_pos_of_mem (Finset.range (a + 1))
      (fun i => abPt ((i : ℤ) + 1) 0) (Finset.mem_range.mpr (Nat.lt_succ_self a))
    omega
  have hMinY : abPt 0 (-1) ∈ S := by
    change _ ∈ (hybridPosPart a n - hybridNegPart a n).coeff.support
    rw [hSuppEq]
    refine Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr ?_)
    unfold hybridPosPart; rw [coeff_add_apply, coeff_add_apply]
    have h1 : (MonoidAlgebra.single (abPt 0 (-1)) (1 : ℤ)).coeff (abPt 0 (-1)) = 1 := by simp
    have h2 := coeff_nonneg_sum_single (Finset.range (n + 1))
      (fun j => abPt 0 ((j : ℤ) + 2)) (abPt 0 (-1))
    have h3 := coeff_nonneg_sum_single (Finset.range (a + 1))
      (fun i => abPt ((i : ℤ) + 1) (-1)) (abPt 0 (-1))
    omega
  have hMaxY : abPt 0 ((n : ℤ) + 2) ∈ S := by
    change _ ∈ (hybridPosPart a n - hybridNegPart a n).coeff.support
    rw [hSuppEq]
    refine Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr ?_)
    unfold hybridPosPart; rw [coeff_add_apply, coeff_add_apply]
    have h1 := coeff_nonneg_single_pos (abPt 0 (-1)) (abPt 0 ((n : ℤ) + 2)) (by omega : (0 : ℤ) ≤ 1)
    have h2 := coeff_sum_single_pos_of_mem (Finset.range (n + 1))
      (fun j => abPt 0 ((j : ℤ) + 2)) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have h3 := coeff_nonneg_sum_single (Finset.range (a + 1))
      (fun i => abPt ((i : ℤ) + 1) (-1)) (abPt 0 ((n : ℤ) + 2))
    omega
  have hBounds : ∀ g ∈ S,
      (-1 : ℤ) ≤ abCoord 0 g ∧ abCoord 0 g ≤ (a : ℤ) + 1 ∧
      (-1 : ℤ) ≤ abCoord 1 g ∧ abCoord 1 g ≤ (n : ℤ) + 2 := by
    intro g hg
    change g ∈ (hybridPosPart a n - hybridNegPart a n).coeff.support at hg
    rw [hSuppEq, Finset.mem_union] at hg
    rcases hg with hgP | hgN
    · rcases hybridPos_bounds (Finsupp.mem_support_iff.mp hgP) with ⟨⟨hxL, hxU⟩, hy1 | ⟨_, hyL, hyU⟩⟩
      · omega
      · omega
    · rcases hybridNeg_bounds (Finsupp.mem_support_iff.mp hgN) with ⟨hx, hyL, hyU⟩ | ⟨hxL, hxU, hy⟩
      · omega
      · omega
  constructor
  · let SX := S.image (abCoord 0)
    rw [newtonSpan_of_support_image 0 _ (rfl : S.image (abCoord 0) = SX)]
    have hNon : SX.Nonempty := ⟨-1, Finset.mem_image.mpr ⟨abPt (-1) 0, hMinX, rfl⟩⟩
    rw [dite_eq_left hNon]
    have hMax : SX.max' hNon = (a : ℤ) + 1 := le_antisymm
      (Finset.max'_le _ _ _ fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨g, hg, rfl⟩; exact (hBounds g hg).2.1)
      (Finset.le_max' SX ((a : ℤ) + 1) (Finset.mem_image.mpr ⟨abPt ((a : ℤ) + 1) 0, hMaxX, rfl⟩))
    have hMin : SX.min' hNon = -1 := le_antisymm
      (Finset.min'_le SX (-1) (Finset.mem_image.mpr ⟨abPt (-1) 0, hMinX, rfl⟩))
      (Finset.le_min' _ _ _ fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨g, hg, rfl⟩; exact (hBounds g hg).1)
    rw [hMax, hMin]; omega
  · let SY := S.image (abCoord 1)
    rw [newtonSpan_of_support_image 1 _ (rfl : S.image (abCoord 1) = SY)]
    have hNon : SY.Nonempty := ⟨-1, Finset.mem_image.mpr ⟨abPt 0 (-1), hMinY, rfl⟩⟩
    rw [dite_eq_left hNon]
    have hMax : SY.max' hNon = (n : ℤ) + 2 := le_antisymm
      (Finset.max'_le _ _ _ fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨g, hg, rfl⟩; exact (hBounds g hg).2.2.2)
      (Finset.le_max' SY ((n : ℤ) + 2) (Finset.mem_image.mpr ⟨abPt 0 ((n : ℤ) + 2), hMaxY, rfl⟩))
    have hMin : SY.min' hNon = -1 := le_antisymm
      (Finset.min'_le SY (-1) (Finset.mem_image.mpr ⟨abPt 0 (-1), hMinY, rfl⟩))
      (Finset.le_min' _ _ _ fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨g, hg, rfl⟩; exact (hBounds g hg).2.2.1)
    rw [hMax, hMin]; omega

/-! ### Section 4: Rank-2 Full `Aut(F₂)` Invariance vs. Stabilized Nielsen Separation & `AC3` Bounds -/

/-- **Two-Parameter Full Rank-2 `Aut(F₂)` Invariance vs. Arbitrary-`s` Stabilized Two-Sided Nielsen
Separation on `hybridTower (a + 1) (n + 1)`** (`∀ a n : ℕ` with `a ≠ n + 1`). -/
theorem rankTwo_autF2_vs_stabilized_nielsen_separation_hybridTower_pos
    {a n : ℕ} (hNe : a ≠ n + 1) :
    (∀ φ : MulAut (FreeGroup (Fin 2)),
      ACEquiv (applyAut φ (hybridTower ((a : ℤ) + 1) ((n : ℤ) + 1)))
        (hybridTower ((a : ℤ) + 1) ((n : ℤ) + 1))) ∧
    (∀ s : ℕ,
      ¬ TwoSidedNielsenEquiv
          (stabilizeIter s (hybridTower ((a : ℤ) + 1) ((n : ℤ) + 1)))
          (stabilizeIter s (applyAut autSwap (hybridTower ((a : ℤ) + 1) ((n : ℤ) + 1))))) ∧
    (∀ (s : ℕ) (ψ : MulAut (FreeGroup (Fin (2 + s)))),
      ¬ TwoSidedNielsenEquiv
          (stabilizeIter s (hybridTower ((a : ℤ) + 1) ((n : ℤ) + 1)))
          (applyAut ψ (trivialPresentation (2 + s)))) := by
  rcases newtonSpan_foxDetAb_hybridTower_pos a n with ⟨hS0, hS1⟩
  have hL1 := l1Norm_foxDetAb_hybridTower_pos a n
  refine ⟨fun φ => acEquiv_autF2_hybridTower _ _ φ, fun s => ?_, fun s ψ => ?_⟩
  · refine not_twoSidedNielsenEquiv_stabilizeIter_autSwap_of_newtonSpan_ne ?_ s
    rw [hS0, hS1]; omega
  · refine not_twoSidedNielsenEquiv_stabilizeIter_applyAut_trivialPresentation ?_ s ψ
    rw [hL1]; omega

/-- **Two-Parameter `AC3` Work & `Peak × AC3-Count` Product Lower Bounds on `H(a + 1, n + 1)`**. -/
theorem peak_mul_ac3Steps_ge_hybridTower_pos (a n : ℕ)
    (φ : MulAut (FreeGroup (Fin 2)))
    (path : ACPath (hybridTower ((a : ℤ) + 1) ((n : ℤ) + 1))
      (applyAut φ (trivialPresentation 2))) :
    a + n + 2 ≤ ac3FoxWork path ∧
    a + n + 2 ≤ maxPassiveRelLen path * numAC3Steps path ∧
    1 ≤ numAC3Steps path := by
  have hL1 := l1Norm_foxDetAb_hybridTower_pos a n
  have hW := l1Norm_foxDetAb_le_one_add_two_mul_ac3FoxWork φ path
  have hP := l1Norm_foxDetAb_le_one_add_two_mul_maxPassiveRelLen_mul_numAC3Steps φ path
  rw [hL1] at hW hP
  refine ⟨by omega, by omega, ?_⟩
  by_contra hz
  have h0 : numAC3Steps path = 0 := by omega
  rw [h0, Nat.mul_zero] at hP; omega

/-- **Unbounded `Peak × AC3` Unwinding Along the Rank-2 `ACTrivial` Slice `H(a + 1, 1)`** (`∀ a : ℕ`). -/
theorem hybridTower_one_right_acTrivial_yet_unbounded_ac3_work (a : ℕ) :
    ACTrivial (hybridTower ((a : ℤ) + 1) 1) ∧
    l1Norm (foxDetAb (hybridTower ((a : ℤ) + 1) 1)) = 2 * a + 5 ∧
    (∀ (φ : MulAut (FreeGroup (Fin 2)))
       (path : ACPath (hybridTower ((a : ℤ) + 1) 1) (applyAut φ (trivialPresentation 2))),
      a + 2 ≤ maxPassiveRelLen path * numAC3Steps path) := by
  refine ⟨acTrivial_hybridTower_one_right ((a : ℤ) + 1), ?_, fun φ path => ?_⟩
  · exact l1Norm_foxDetAb_hybridTower_pos a 0
  · exact (peak_mul_ac3Steps_ge_hybridTower_pos a 0 φ path).2.1

/-- **Rank-2 `ACEquiv` Identification vs. Arbitrary-`s` Stabilized Two-Sided Nielsen Separation
Between `AK(n + 1)` and `H(1, n + 1)`** (`∀ n : ℕ`, including `AK(3) ~_{AC} H(1, 3)` at `n = 2`). -/
theorem akbulutKirby_vs_hybridTower_stabilized_nielsen_separation (n : ℕ) :
    ACEquiv (akbulutKirby ((n : ℤ) + 1)) (hybridTower 1 ((n : ℤ) + 1)) ∧
    l1Norm (foxDetAb (akbulutKirby ((n : ℤ) + 1))) = 2 * n + 3 ∧
    l1Norm (foxDetAb (hybridTower 1 ((n : ℤ) + 1))) = 2 * n + 5 ∧
    (∀ s : ℕ,
      ¬ TwoSidedNielsenEquiv
          (stabilizeIter s (akbulutKirby ((n : ℤ) + 1)))
          (stabilizeIter s (hybridTower 1 ((n : ℤ) + 1)))) := by
  have hL1AK := l1Norm_foxDetAb_akbulutKirby_succ n
  have hL1H : l1Norm (foxDetAb (hybridTower 1 ((n : ℤ) + 1))) = 2 * n + 5 := by
    simpa using l1Norm_foxDetAb_hybridTower_pos 0 n
  refine ⟨akbulutKirby_acEquiv_hybridTower_one ((n : ℤ) + 1), hL1AK, hL1H, fun s hNiel => ?_⟩
  have hEq := l1Norm_foxDetAb_twoSidedNielsenEquiv hNiel
  rw [l1Norm_foxDetAb_stabilizeIter, l1Norm_foxDetAb_stabilizeIter, hL1AK, hL1H] at hEq
  omega

end
end TruthMines.AndrewsCurtisConjecture
