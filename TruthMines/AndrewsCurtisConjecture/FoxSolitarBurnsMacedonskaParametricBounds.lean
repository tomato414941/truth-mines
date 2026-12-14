import TruthMines.AndrewsCurtisConjecture.FoxStabilizerWriteObstruction

/-!
# Parametric Fox-Jacobian Law and Chiral Stabilized-Nielsen vs. Rank-2 `ACEquiv` Separation on `SBM(m, n)`

Establishes the exact two-parameter Fox-Jacobian `L¹` norm, coordinate Newton-polygon spans, and
`peak × AC3-count` product lower bounds across the entire positive **Solitar–Burns–Macedonska
Tower** `solitarBurnsMacedonska ((m : ℤ) + 1) ((n : ℤ) + 1)` (`∀ m n : ℕ`, unifying `14_2 = SBM(2, 2)`
at `(1, 1)` and `Miller–Schupp P₁(n + 1)` along `m = 0`):

1. **`l1Norm_foxDetAb_solitarBurnsMacedonska_pos` & `newtonSpan_foxDetAb_solitarBurnsMacedonska_pos`**:
   - `l1Norm (foxDetAb (solitarBurnsMacedonska (m + 1) (n + 1))) = 2 * m + 2 * n + 5` (`= 9` on `14_2`).
   - `(newtonSpan 0, newtonSpan 1) = (m + 2, n + 2)` vs. `(n + 2, m + 2)` under `autSwap`.
2. **Rank-2 `ACEquiv` Collapse vs. `s`-Stabilized Two-Sided Nielsen Separation on `SBM(2, n + 3)`
   (`rankTwo_acEquiv_vs_stabilized_nielsen_separation_sbm_two`)**:
   For **every** `n : ℕ`, `SBM(2, n + 3)` is **already `ACEquiv` to `applyAut autSwap (SBM(2, n + 3))`
   in rank 2 without stabilization** (`acEquiv_autF2_solitarBurnsMacedonska_two`), yet remains
   strictly separated from `applyAut autSwap (SBM(2, n + 3))` under all two-sided Nielsen moves
   after **arbitrary** `s`-fold stabilization (`∀ s : ℕ`, Newton spans `(3, n + 4)` vs. `(n + 4, 3)`).
3. **`peak_mul_ac3Steps_ge_solitarBurnsMacedonska_pos`**:
   Forces `m + n + 2 ≤ ac3FoxWork path` and `m + n + 2 ≤ maxPassiveRelLen path * numAC3Steps path`
   along every rank-2 `ACPath` trivializing `SBM(m + 1, n + 1)`.
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

noncomputable section

/-! ### Section 1: Closed-Form Fox Partial Derivatives of `baumslagSolitarRelator (k + 1)` -/

private lemma abHom_genX_nat' (k : ℕ) : abHom 2 (genX ^ k) = abPt k 0 := by
  induction k with
  | zero => simp [abPt_zero_zero]
  | succ m ih => rw [pow_succ, map_mul, ih, abHom_two_genX, abPt_mul]; push_cast; rfl

private lemma abHom_genY_nat' (k : ℕ) : abHom 2 (genY ^ k) = abPt 0 k := by
  induction k with
  | zero => simp [abPt_zero_zero]
  | succ m ih => rw [pow_succ, map_mul, ih, abHom_two_genY, abPt_mul]; push_cast; rfl

private lemma foxDerivAb_genY_nat' (k : ℕ) :
    foxDerivAb 0 (genY ^ k) = 0 ∧
    foxDerivAb 1 (genY ^ k) = ∑ j ∈ Finset.range k, MonoidAlgebra.single (abPt 0 j) 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, foxDerivAb_mul, foxDerivAb_mul, ih.1, ih.2]
    have h0 : foxDerivAb 0 (genY : FreeGroup (Fin 2)) = 0 := foxDerivAb_of 0 1
    have h1 : foxDerivAb 1 (genY : FreeGroup (Fin 2)) = 1 := foxDerivAb_of 1 1
    rw [h0, h1, mul_zero, add_zero, mul_one, abOf_eq_single, abHom_genY_nat',
      Finset.sum_range_succ]
    exact ⟨rfl, rfl⟩

private lemma foxDerivAb_genY_inv_nat' (k : ℕ) :
    foxDerivAb 0 ((genY ^ k)⁻¹) = 0 ∧
    foxDerivAb 1 ((genY ^ k)⁻¹) =
      - ∑ j ∈ Finset.range k, MonoidAlgebra.single (abPt 0 (-((j : ℤ) + 1))) 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hInv : (genY ^ (m + 1))⁻¹ = (genY ^ m)⁻¹ * genY⁻¹ := by group
    have hAbInv : abHom 2 ((genY ^ m)⁻¹) = abPt 0 (-(m : ℤ)) := by
      rw [map_inv, abHom_genY_nat']
      apply mul_left_cancel (a := abPt 0 m)
      rw [mul_inv_cancel, abPt_mul, add_zero, add_neg_cancel, abPt_zero_zero]
    rw [hInv, foxDerivAb_mul, foxDerivAb_mul, ih.1, ih.2, foxDerivAb_inv, foxDerivAb_inv]
    have h0 : foxDerivAb 0 (genY : FreeGroup (Fin 2)) = 0 := foxDerivAb_of 0 1
    have h1 : foxDerivAb 1 (genY : FreeGroup (Fin 2)) = 1 := foxDerivAb_of 1 1
    rw [h0, h1, mul_zero, neg_zero, mul_zero, add_zero, mul_one,
      abOf_eq_single, abOf_eq_single, hAbInv, abHom_two_genY_inv,
      Finset.sum_range_succ, neg_add, mul_neg, MonoidAlgebra.single_mul_single, abPt_mul]
    have hb : -(m : ℤ) + -1 = -((m : ℤ) + 1) := by omega
    rw [zero_add, hb]
    exact ⟨rfl, rfl⟩

/-- Exact abelianized Fox partial derivatives of `baumslagSolitarRelator ((k : ℤ) + 1)` (`∀ k : ℕ`). -/
lemma foxDerivAb_baumslagSolitarRelator_succ (k : ℕ) :
    foxDerivAb 0 (baumslagSolitarRelator ((k : ℤ) + 1)) =
      MonoidAlgebra.single (abPt (-1) ((k : ℤ) + 1)) 1 -
        MonoidAlgebra.single (abPt (-1) 0) 1 ∧
    foxDerivAb 1 (baumslagSolitarRelator ((k : ℤ) + 1)) =
      -MonoidAlgebra.single (abPt 0 (-1)) 1 +
        (MonoidAlgebra.single (abPt (-1) 0) 1 - MonoidAlgebra.single (abPt 0 0) 1) *
          (∑ j ∈ Finset.range (k + 1), MonoidAlgebra.single (abPt 0 j) 1) := by
  have hRel :
      baumslagSolitarRelator ((k : ℤ) + 1) =
        genX⁻¹ * genY ^ (k + 1) * genX * (genY ^ (k + 2))⁻¹ := by
    dsimp only [baumslagSolitarRelator]
    have h1 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
    have h2 : ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) := by push_cast; omega
    rw [h1, h2, zpow_natCast, zpow_natCast]
  rw [hRel]
  have hx0 : foxDerivAb 0 (genX : FreeGroup (Fin 2)) = 1 := foxDerivAb_of 0 0
  have hx1 : foxDerivAb 1 (genX : FreeGroup (Fin 2)) = 0 := foxDerivAb_of 1 0
  have hxi0 : foxDerivAb 0 (genX⁻¹ : FreeGroup (Fin 2)) = -MonoidAlgebra.single (abPt (-1) 0) 1 := by
    rw [foxDerivAb_inv, hx0, mul_one, abOf_eq_single, abHom_two_genX_inv]
  have hxi1 : foxDerivAb 1 (genX⁻¹ : FreeGroup (Fin 2)) = 0 := by
    rw [foxDerivAb_inv, hx1, mul_zero, neg_zero]
  constructor
  · rw [foxDerivAb_mul, foxDerivAb_mul, foxDerivAb_mul,
      hxi0, (foxDerivAb_genY_nat' (k + 1)).1, hx0, (foxDerivAb_genY_inv_nat' (k + 2)).1]
    simp only [mul_zero, add_zero, mul_one, abOf_eq_single, map_mul,
      abHom_two_genX_inv, abHom_genY_nat', abPt_mul]
    have h2 : (0 : ℤ) + ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; omega
    rw [h2]; abel
  · rw [foxDerivAb_mul, foxDerivAb_mul, foxDerivAb_mul,
      hxi1, (foxDerivAb_genY_nat' (k + 1)).2, hx1, (foxDerivAb_genY_inv_nat' (k + 2)).2]
    simp only [zero_add, mul_zero, add_zero, mul_neg, abOf_eq_single, map_mul,
      abHom_two_genX_inv, abHom_genY_nat', abHom_two_genX, abPt_mul]
    have h1 : (-1 : ℤ) + 1 = 0 := rfl
    have h2 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; omega
    rw [h1, h2]
    have hTail :
        MonoidAlgebra.single (abPt 0 ((k : ℤ) + 1)) (1 : ℤ) *
          (∑ j ∈ Finset.range (k + 2), MonoidAlgebra.single (abPt 0 (-((j : ℤ) + 1))) 1) =
        MonoidAlgebra.single (abPt 0 (-1)) 1 +
          ∑ j ∈ Finset.range (k + 1), MonoidAlgebra.single (abPt 0 j) 1 := by
      rw [Finset.sum_range_succ, mul_add, MonoidAlgebra.single_mul_single, abPt_mul, mul_one]
      have hLast : (k : ℤ) + 1 + -(((k + 1 : ℕ) : ℤ) + 1) = -1 := by push_cast; omega
      have hz : (0 : ℤ) + 0 = 0 := rfl
      rw [hz, hLast, add_comm]
      congr 1
      rw [← Finset.sum_range_reflect, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjLt : j < k + 1 := Finset.mem_range.mp hj
      rw [MonoidAlgebra.single_mul_single, abPt_mul, mul_one]
      have hy : (k : ℤ) + 1 + -(((k + 1 - 1 - j : ℕ) : ℤ) + 1) = (j : ℤ) := by
        push_cast; omega
      rw [hz, hy]
    rw [hTail, sub_mul]
    have hOneL :
        MonoidAlgebra.single (abPt 0 0) (1 : ℤ) *
          (∑ j ∈ Finset.range (k + 1), MonoidAlgebra.single (abPt 0 j) 1) =
        ∑ j ∈ Finset.range (k + 1), MonoidAlgebra.single (abPt 0 j) 1 := by
      rw [abPt_zero_zero, ← MonoidAlgebra.one_def, one_mul]
    rw [hOneL]; abel

/-- Exact abelianized Fox partial derivatives of `baumslagSolitarRelatorY ((m : ℤ) + 1)` via `autSwap`. -/
lemma foxDerivAb_baumslagSolitarRelatorY_succ (m : ℕ) :
    foxDerivAb 0 (baumslagSolitarRelatorY ((m : ℤ) + 1)) =
      -MonoidAlgebra.single (abPt (-1) 0) 1 +
        (MonoidAlgebra.single (abPt 0 (-1)) 1 - MonoidAlgebra.single (abPt 0 0) 1) *
          (∑ i ∈ Finset.range (m + 1), MonoidAlgebra.single (abPt i 0) 1) ∧
    foxDerivAb 1 (baumslagSolitarRelatorY ((m : ℤ) + 1)) =
      MonoidAlgebra.single (abPt ((m : ℤ) + 1) (-1)) 1 -
        MonoidAlgebra.single (abPt 0 (-1)) 1 := by
  have hSw : baumslagSolitarRelatorY ((m : ℤ) + 1) =
      autSwap (baumslagSolitarRelator ((m : ℤ) + 1)) := by
    dsimp only [baumslagSolitarRelator, baumslagSolitarRelatorY]
    simp only [map_mul, map_inv, map_zpow, autSwap_genX, autSwap_genY]
  have hSwapSingle : ∀ x y : ℤ,
      swapAbRing2 (MonoidAlgebra.single (abPt x y) (1 : ℤ)) =
        MonoidAlgebra.single (abPt y x) 1 := fun x y => by
    simp [swapAbRing2, swapAbGroup2]; rfl
  rw [hSw, (foxDerivAb_autSwap _).1, (foxDerivAb_autSwap _).2,
    (foxDerivAb_baumslagSolitarRelator_succ m).1,
    (foxDerivAb_baumslagSolitarRelator_succ m).2]
  simp [hSwapSingle]

/-! ### Section 2: Four-Segment Closed Form of `foxDetAb (SBM(m + 1, n + 1))` -/

private lemma neg_y_sub_one_mul_sum_y (N : ℕ) :
    (MonoidAlgebra.single (abPt 0 (-1)) (1 : ℤ) - MonoidAlgebra.single (abPt 0 0) 1) *
      (∑ j ∈ Finset.range (N + 1), MonoidAlgebra.single (abPt 0 j) 1) =
    MonoidAlgebra.single (abPt 0 (-1)) 1 - MonoidAlgebra.single (abPt 0 N) 1 := by
  induction N with
  | zero =>
    have h0 : Finset.range (0 + 1) = {0} := rfl
    rw [h0, Finset.sum_singleton, Nat.cast_zero, abPt_zero_zero, ← MonoidAlgebra.one_def, mul_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, abPt_mul, abPt_mul]
    have h1 : (-1 : ℤ) + ((k + 1 : ℕ) : ℤ) = (k : ℤ) := by push_cast; omega
    have h2 : (0 : ℤ) + ((k + 1 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) := by omega
    have hz : (0 : ℤ) + 0 = 0 := rfl
    rw [hz, h1, h2]; norm_num

private lemma neg_x_sub_one_mul_sum_x (M : ℕ) :
    (MonoidAlgebra.single (abPt (-1) 0) (1 : ℤ) - MonoidAlgebra.single (abPt 0 0) 1) *
      (∑ i ∈ Finset.range (M + 1), MonoidAlgebra.single (abPt i 0) 1) =
    MonoidAlgebra.single (abPt (-1) 0) 1 - MonoidAlgebra.single (abPt M 0) 1 := by
  induction M with
  | zero =>
    have h0 : Finset.range (0 + 1) = {0} := rfl
    rw [h0, Finset.sum_singleton, Nat.cast_zero, abPt_zero_zero, ← MonoidAlgebra.one_def, mul_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, abPt_mul, abPt_mul]
    have h1 : (-1 : ℤ) + ((k + 1 : ℕ) : ℤ) = (k : ℤ) := by push_cast; omega
    have h2 : (0 : ℤ) + ((k + 1 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) := by omega
    have hz : (0 : ℤ) + 0 = 0 := rfl
    rw [hz, h1, h2]; norm_num

private lemma sbm_abel_2x2 {G : Type} [AddCommGroup G] (u v w z : G) :
    ((u - v) - (w - z)) - z - ((z - v) - (w - u)) = -z := by
  abel

private lemma sbm_abel_assemble {G : Type} [AddCommGroup G] (A B C D1 D2 E1 E2 F : G)
    (h : A - B - C = -F) :
    A - (B - (D1 - D2) - (E1 - E2) + C) = E1 + D1 - (F + E2) - D2 := by
  calc
    A - (B - (D1 - D2) - (E1 - E2) + C) = (A - B - C) + (D1 - D2) + (E1 - E2) := by abel
    _ = -F + (D1 - D2) + (E1 - E2) := by rw [h]
    _ = E1 + D1 - (F + E2) - D2 := by abel

private lemma sbm_ring_expand {R : Type} [CommRing R] (a b y c d x : R) :
    (-a + b * y) * (-c + d * x) =
      a * c - a * (d * x) - (b * y) * c + (b * x) * (d * y) := by
  ring

private lemma sbm_ring_comm3 {R : Type} [CommRing R] (b y c : R) :
    (b * y) * c = (c * b) * y := by
  ring

/-- Explicit 4-segment closed form of `foxDetAb (solitarBurnsMacedonska ((m : ℤ) + 1) ((n : ℤ) + 1))`. -/
def sbmDetExpr (m n : ℕ) : AbGroupRing 2 :=
  (∑ j ∈ Finset.range (n + 1), MonoidAlgebra.single (abPt (-2) j) 1) +
  (∑ i ∈ Finset.range (m + 1), MonoidAlgebra.single (abPt i (-2)) 1) -
  (∑ j ∈ Finset.range (n + 2), MonoidAlgebra.single (abPt (-1) ((j : ℤ) - 1)) 1) -
  (∑ i ∈ Finset.range (m + 1), MonoidAlgebra.single (abPt i (-1)) 1)

theorem foxDetAb_solitarBurnsMacedonska_pos_eq (m n : ℕ) :
    foxDetAb (solitarBurnsMacedonska ((m : ℤ) + 1) ((n : ℤ) + 1)) = sbmDetExpr m n := by
  rw [foxDetAb_two]
  dsimp only [solitarBurnsMacedonska, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [(foxDerivAb_baumslagSolitarRelator_succ n).1,
    (foxDerivAb_baumslagSolitarRelator_succ n).2,
    (foxDerivAb_baumslagSolitarRelatorY_succ m).1,
    (foxDerivAb_baumslagSolitarRelatorY_succ m).2]
  let Sy : AbGroupRing 2 := ∑ j ∈ Finset.range (n + 1), MonoidAlgebra.single (abPt 0 j) 1
  let Sx : AbGroupRing 2 := ∑ i ∈ Finset.range (m + 1), MonoidAlgebra.single (abPt i 0) 1
  rw [sbm_ring_expand
    (MonoidAlgebra.single (abPt 0 (-1)) (1 : ℤ))
    (MonoidAlgebra.single (abPt (-1) 0) (1 : ℤ) - MonoidAlgebra.single (abPt 0 0) 1) Sy
    (MonoidAlgebra.single (abPt (-1) 0) (1 : ℤ))
    (MonoidAlgebra.single (abPt 0 (-1)) (1 : ℤ) - MonoidAlgebra.single (abPt 0 0) 1) Sx,
    neg_x_sub_one_mul_sum_x m, neg_y_sub_one_mul_sum_y n]
  have hLinX :
      MonoidAlgebra.single (abPt 0 (-1)) (1 : ℤ) *
        ((MonoidAlgebra.single (abPt 0 (-1)) 1 - MonoidAlgebra.single (abPt 0 0) 1) * Sx) =
      (∑ i ∈ Finset.range (m + 1), MonoidAlgebra.single (abPt i (-2)) 1) -
        (∑ i ∈ Finset.range (m + 1), MonoidAlgebra.single (abPt i (-1)) 1) := by
    dsimp only [Sx]
    rw [← mul_assoc, mul_sub, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      abPt_mul, abPt_mul, sub_mul, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [MonoidAlgebra.single_mul_single, abPt_mul]; simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [MonoidAlgebra.single_mul_single, abPt_mul]; simp
  have hLinY :
      ((MonoidAlgebra.single (abPt (-1) 0) (1 : ℤ) - MonoidAlgebra.single (abPt 0 0) 1) * Sy) *
        MonoidAlgebra.single (abPt (-1) 0) 1 =
      (∑ j ∈ Finset.range (n + 1), MonoidAlgebra.single (abPt (-2) j) 1) -
        (∑ j ∈ Finset.range (n + 1), MonoidAlgebra.single (abPt (-1) j) 1) := by
    have hComm := sbm_ring_comm3
      (MonoidAlgebra.single (abPt (-1) 0) (1 : ℤ) - MonoidAlgebra.single (abPt 0 0) 1)
      Sy (MonoidAlgebra.single (abPt (-1) 0) (1 : ℤ))
    rw [hComm, mul_sub, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      abPt_mul, abPt_mul, sub_mul]
    dsimp only [Sy]
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [MonoidAlgebra.single_mul_single, abPt_mul]; simp
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [MonoidAlgebra.single_mul_single, abPt_mul]; simp
  rw [hLinX, hLinY]
  have hSeg3 :
      (∑ j ∈ Finset.range (n + 2), MonoidAlgebra.single (abPt (-1) ((j : ℤ) - 1)) (1 : ℤ)) =
      MonoidAlgebra.single (abPt (-1) (-1)) 1 +
        (∑ j ∈ Finset.range (n + 1), MonoidAlgebra.single (abPt (-1) j) 1) := by
    rw [Finset.sum_range_succ', add_comm]
    simp only [Nat.cast_zero, zero_sub]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) := by push_cast; omega
    rw [hj]
  have h2x2Diff :
      (MonoidAlgebra.single (abPt (-1) ((n : ℤ) + 1)) (1 : ℤ) -
          MonoidAlgebra.single (abPt (-1) 0) 1) *
        (MonoidAlgebra.single (abPt ((m : ℤ) + 1) (-1)) 1 -
          MonoidAlgebra.single (abPt 0 (-1)) 1) -
      MonoidAlgebra.single (abPt 0 (-1)) 1 * MonoidAlgebra.single (abPt (-1) 0) 1 -
      (MonoidAlgebra.single (abPt (-1) 0) 1 - MonoidAlgebra.single (abPt m 0) 1) *
        (MonoidAlgebra.single (abPt 0 (-1)) 1 - MonoidAlgebra.single (abPt 0 n) 1) =
      -MonoidAlgebra.single (abPt (-1) (-1)) 1 := by
    simp only [sub_mul, mul_sub, MonoidAlgebra.single_mul_single, abPt_mul, mul_one]
    have c1 : (-1 : ℤ) + ((m : ℤ) + 1) = m := by omega
    have c2 : (n : ℤ) + 1 + -1 = n := by omega
    have c3 : (-1 : ℤ) + 0 = -1 := rfl
    have c4 : (0 : ℤ) + -1 = -1 := rfl
    have c5 : (0 : ℤ) + n = n := by omega
    have c6 : (m : ℤ) + 0 = m := by omega
    have c7 : (0 : ℤ) + -1 = -1 := rfl
    have c8 : (-1 : ℤ) + -1 = -2 := rfl
    rw [c1, c2, c3, c4, c5, c6]
    exact sbm_abel_2x2 _ _ _ _
  dsimp only [sbmDetExpr]
  rw [hSeg3]
  exact sbm_abel_assemble _ _ _ _ _ _ _ _ h2x2Diff

/-! ### Section 3: Disjoint-Support `L¹ = 2m + 2n + 5`, Spans `(m + 2, n + 2)`, and Contrast -/

private lemma coeff_sum_single_ones' (S : Finset (AbGroup 2)) (x : AbGroup 2) :
    (∑ m ∈ S, MonoidAlgebra.single m (1 : ℤ)).coeff x = if x ∈ S then 1 else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert m s hm ih =>
    rw [Finset.sum_insert hm]
    change (MonoidAlgebra.single m (1 : ℤ)).coeff x +
      (∑ k ∈ s, MonoidAlgebra.single k (1 : ℤ)).coeff x = _
    rw [ih, MonoidAlgebra.coeff_single]
    by_cases hxm : x = m
    · subst hxm; simp [hm]
    · simp [hxm]

private lemma sbm_disjoint_pm {P_set N_set : Finset (AbGroup 2)} (hDisj : Disjoint P_set N_set) :
    let f : AbGroupRing 2 :=
      (∑ m ∈ P_set, MonoidAlgebra.single m (1 : ℤ)) -
        (∑ m ∈ N_set, MonoidAlgebra.single m (1 : ℤ))
    f.coeff.support = P_set ∪ N_set ∧ l1Norm f = P_set.card + N_set.card := by
  classical
  intro f
  have hCoeff : ∀ x : AbGroup 2,
      f.coeff x = if x ∈ P_set then 1 else if x ∈ N_set then -1 else 0 := by
    intro x
    change (∑ m ∈ P_set, MonoidAlgebra.single m (1 : ℤ)).coeff x -
      (∑ m ∈ N_set, MonoidAlgebra.single m (1 : ℤ)).coeff x = _
    rw [coeff_sum_single_ones', coeff_sum_single_ones']
    by_cases hxP : x ∈ P_set
    · have hxN : x ∉ N_set := Finset.disjoint_left.mp hDisj hxP
      simp [hxP, hxN]
    · by_cases hxN : x ∈ N_set <;> simp [hxP, hxN]
  have hSupp : f.coeff.support = P_set ∪ N_set := by
    ext x
    rw [Finsupp.mem_support_iff, hCoeff x, Finset.mem_union]
    by_cases hxP : x ∈ P_set
    · simp [hxP]
    · by_cases hxN : x ∈ N_set <;> simp [hxP, hxN]
  refine ⟨hSupp, ?_⟩
  unfold l1Norm
  rw [hSupp]
  have hAllOne : ∀ x ∈ P_set ∪ N_set, (f.coeff x).natAbs = 1 := by
    intro x hx
    rw [hCoeff x]
    rcases Finset.mem_union.mp hx with hxP | hxN
    · simp [hxP]
    · by_cases hxP : x ∈ P_set <;> simp [hxP, hxN]
  rw [Finset.sum_congr rfl hAllOne, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_union_of_disjoint hDisj]

private def sbmF1 : ℕ → AbGroup 2 := fun j => abPt (-2) j
private def sbmF2 : ℕ → AbGroup 2 := fun i => abPt i (-2)
private def sbmF3 : ℕ → AbGroup 2 := fun j => abPt (-1) ((j : ℤ) - 1)
private def sbmF4 : ℕ → AbGroup 2 := fun i => abPt i (-1)

private lemma sbmF1_inj : Function.Injective sbmF1 :=
  fun _ _ h => Int.ofNat.inj (abPt_inj h).2
private lemma sbmF2_inj : Function.Injective sbmF2 :=
  fun _ _ h => Int.ofNat.inj (abPt_inj h).1
private lemma sbmF3_inj : Function.Injective sbmF3 :=
  fun _ _ h => by have := (abPt_inj h).2; omega
private lemma sbmF4_inj : Function.Injective sbmF4 :=
  fun _ _ h => Int.ofNat.inj (abPt_inj h).1

private def sbmS1 (n : ℕ) : Finset (AbGroup 2) := (Finset.range (n + 1)).image sbmF1
private def sbmS2 (m : ℕ) : Finset (AbGroup 2) := (Finset.range (m + 1)).image sbmF2
private def sbmS3 (n : ℕ) : Finset (AbGroup 2) := (Finset.range (n + 2)).image sbmF3
private def sbmS4 (m : ℕ) : Finset (AbGroup 2) := (Finset.range (m + 1)).image sbmF4

private lemma sbmDetExpr_disjoint_decomp (m n : ℕ) :
    Disjoint (sbmS1 n ∪ sbmS2 m) (sbmS3 n ∪ sbmS4 m) ∧
    (sbmS1 n ∪ sbmS2 m).card = (n + 1) + (m + 1) ∧
    (sbmS3 n ∪ sbmS4 m).card = (n + 2) + (m + 1) ∧
    sbmDetExpr m n =
      (∑ x ∈ sbmS1 n ∪ sbmS2 m, MonoidAlgebra.single x (1 : ℤ)) -
        (∑ x ∈ sbmS3 n ∪ sbmS4 m, MonoidAlgebra.single x (1 : ℤ)) := by
  classical
  have hD12 : Disjoint (sbmS1 n) (sbmS2 m) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [sbmS1, sbmS2, sbmF1, sbmF2, Finset.mem_image] at h1 h2
    rcases h1 with ⟨j, _, rfl⟩; rcases h2 with ⟨i, _, hEq⟩
    have := (abPt_inj hEq).1; omega
  have hD34 : Disjoint (sbmS3 n) (sbmS4 m) := by
    rw [Finset.disjoint_left]
    intro x h3 h4
    simp only [sbmS3, sbmS4, sbmF3, sbmF4, Finset.mem_image] at h3 h4
    rcases h3 with ⟨j, _, rfl⟩; rcases h4 with ⟨i, _, hEq⟩
    have := (abPt_inj hEq).1; omega
  have hDPN : Disjoint (sbmS1 n ∪ sbmS2 m) (sbmS3 n ∪ sbmS4 m) := by
    rw [Finset.disjoint_left]
    intro x hP hN
    have hPc : abCoord 0 x = -2 ∨ abCoord 1 x = -2 := by
      simp only [sbmS1, sbmS2, sbmF1, sbmF2, Finset.mem_union, Finset.mem_image] at hP
      rcases hP with ⟨j, _, rfl⟩ | ⟨i, _, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hNc : -1 ≤ abCoord 0 x ∧ -1 ≤ abCoord 1 x := by
      simp only [sbmS3, sbmS4, sbmF3, sbmF4, Finset.mem_union, Finset.mem_image] at hN
      rcases hN with ⟨j, _, rfl⟩ | ⟨i, _, rfl⟩
      · simp
      · simp
    omega
  refine ⟨hDPN, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hD12]
    dsimp only [sbmS1, sbmS2]
    rw [Finset.card_image_of_injective _ sbmF1_inj,
      Finset.card_image_of_injective _ sbmF2_inj]
    simp
  · rw [Finset.card_union_of_disjoint hD34]
    dsimp only [sbmS3, sbmS4]
    rw [Finset.card_image_of_injective _ sbmF3_inj,
      Finset.card_image_of_injective _ sbmF4_inj]
    simp
  · rw [Finset.sum_union hD12, Finset.sum_union hD34]
    dsimp only [sbmS1, sbmS2, sbmS3, sbmS4]
    rw [Finset.sum_image fun _ _ _ _ h => sbmF1_inj h,
      Finset.sum_image fun _ _ _ _ h => sbmF2_inj h,
      Finset.sum_image fun _ _ _ _ h => sbmF3_inj h,
      Finset.sum_image fun _ _ _ _ h => sbmF4_inj h]
    dsimp only [sbmF1, sbmF2, sbmF3, sbmF4, sbmDetExpr]
    rw [sub_sub]

/-- **Exact Two-Parameter Fox Determinant `L¹` Norm on `SBM(m + 1, n + 1)`**:
For all `m n : ℕ`, `l1Norm (foxDetAb (solitarBurnsMacedonska (m + 1) (n + 1))) = 2 * m + 2 * n + 5`. -/
theorem l1Norm_foxDetAb_solitarBurnsMacedonska_pos (m n : ℕ) :
    l1Norm (foxDetAb (solitarBurnsMacedonska ((m : ℤ) + 1) ((n : ℤ) + 1))) =
      2 * m + 2 * n + 5 := by
  rw [foxDetAb_solitarBurnsMacedonska_pos_eq]
  rcases sbmDetExpr_disjoint_decomp m n with ⟨hDisj, hCP, hCN, hEq⟩
  rw [hEq, (sbm_disjoint_pm hDisj).2, hCP, hCN]; omega

/-- **Exact Coordinate Newton-Polygon Spans `(m + 2, n + 2)` on `SBM(m + 1, n + 1)`**. -/
theorem newtonSpan_foxDetAb_solitarBurnsMacedonska_pos (m n : ℕ) :
    newtonSpan 0 (foxDetAb (solitarBurnsMacedonska ((m : ℤ) + 1) ((n : ℤ) + 1))) = m + 2 ∧
    newtonSpan 1 (foxDetAb (solitarBurnsMacedonska ((m : ℤ) + 1) ((n : ℤ) + 1))) = n + 2 := by
  classical
  rw [foxDetAb_solitarBurnsMacedonska_pos_eq]
  rcases sbmDetExpr_disjoint_decomp m n with ⟨hDisj, _, _, hEq⟩
  let U : Finset (AbGroup 2) := (sbmS1 n ∪ sbmS2 m) ∪ (sbmS3 n ∪ sbmS4 m)
  have hSupp : (sbmDetExpr m n).coeff.support = U := by
    rw [hEq]; exact (sbm_disjoint_pm hDisj).1
  have hMinXPt : abPt (-2) 0 ∈ U := by
    refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
    simp only [sbmS1, sbmF1, Finset.mem_image, Finset.mem_range]
    exact ⟨0, Nat.zero_lt_succ n, rfl⟩
  have hMaxXPt : abPt m (-2) ∈ U := by
    refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    simp only [sbmS2, sbmF2, Finset.mem_image, Finset.mem_range]
    exact ⟨m, Nat.lt_succ_self m, rfl⟩
  have hMaxYPt : abPt (-2) n ∈ U := by
    refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
    simp only [sbmS1, sbmF1, Finset.mem_image, Finset.mem_range]
    exact ⟨n, Nat.lt_succ_self n, rfl⟩
  have hBounds : ∀ x ∈ U,
      (-2 : ℤ) ≤ abCoord 0 x ∧ abCoord 0 x ≤ m ∧
      (-2 : ℤ) ≤ abCoord 1 x ∧ abCoord 1 x ≤ n := by
    intro x hx
    simp only [U, sbmS1, sbmS2, sbmS3, sbmS4, sbmF1, sbmF2, sbmF3, sbmF4,
      Finset.mem_union, Finset.mem_image, Finset.mem_range] at hx
    rcases hx with (⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩) | (⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩)
    · simp; omega
    · simp; omega
    · simp; omega
    · simp; omega
  constructor
  · let SX : Finset ℤ := U.image (abCoord 0)
    have hImg : (sbmDetExpr m n).coeff.support.image (abCoord 0) = SX := by rw [hSupp]
    rw [newtonSpan_of_support_image 0 _ hImg]
    have hNon : SX.Nonempty := ⟨-2, Finset.mem_image.mpr ⟨abPt (-2) 0, hMinXPt, rfl⟩⟩
    rw [dite_eq_left hNon]
    have hMax : SX.max' hNon = m := le_antisymm
      (Finset.max'_le _ _ _ fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩; exact (hBounds x hx).2.1)
      (Finset.le_max' SX m (Finset.mem_image.mpr ⟨abPt m (-2), hMaxXPt, rfl⟩))
    have hMin : SX.min' hNon = -2 := le_antisymm
      (Finset.min'_le SX (-2) (Finset.mem_image.mpr ⟨abPt (-2) 0, hMinXPt, rfl⟩))
      (Finset.le_min' _ _ _ fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩; exact (hBounds x hx).1)
    rw [hMax, hMin]; omega
  · let SY : Finset ℤ := U.image (abCoord 1)
    have hImg : (sbmDetExpr m n).coeff.support.image (abCoord 1) = SY := by rw [hSupp]
    rw [newtonSpan_of_support_image 1 _ hImg]
    have hNon : SY.Nonempty := ⟨-2, Finset.mem_image.mpr ⟨abPt m (-2), hMaxXPt, rfl⟩⟩
    rw [dite_eq_left hNon]
    have hMax : SY.max' hNon = n := le_antisymm
      (Finset.max'_le _ _ _ fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩; exact (hBounds x hx).2.2.2)
      (Finset.le_max' SY n (Finset.mem_image.mpr ⟨abPt (-2) n, hMaxYPt, rfl⟩))
    have hMin : SY.min' hNon = -2 := le_antisymm
      (Finset.min'_le SY (-2) (Finset.mem_image.mpr ⟨abPt m (-2), hMaxXPt, rfl⟩))
      (Finset.le_min' _ _ _ fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩; exact (hBounds x hx).2.2.1)
    rw [hMax, hMin]; omega

/-- **Rank-2 `ACEquiv` Collapse vs. Arbitrary-`s` Stabilized Two-Sided Nielsen Separation on
`SBM(2, n + 3)`**:
For every `n : ℕ`, `applyAut autSwap (SBM(2, n + 3))` is **already `ACEquiv` to `SBM(2, n + 3)` in
rank 2 (`s = 0`)**, yet remains strictly separated from `SBM(2, n + 3)` under `TwoSidedNielsenEquiv`
after **arbitrary** `s`-fold stabilization (`∀ s : ℕ`). -/
theorem rankTwo_acEquiv_vs_stabilized_nielsen_separation_sbm_two (n : ℕ) :
    ACEquiv (applyAut autSwap (solitarBurnsMacedonska 2 ((n : ℤ) + 3)))
      (solitarBurnsMacedonska 2 ((n : ℤ) + 3)) ∧
    (∀ s : ℕ,
      ¬ TwoSidedNielsenEquiv
          (stabilizeIter s (solitarBurnsMacedonska 2 ((n : ℤ) + 3)))
          (stabilizeIter s (applyAut autSwap (solitarBurnsMacedonska 2 ((n : ℤ) + 3))))) := by
  refine ⟨acEquiv_autF2_solitarBurnsMacedonska_two ((n : ℤ) + 3) autSwap, fun s => ?_⟩
  have h2 : (2 : ℤ) = ((1 : ℕ) : ℤ) + 1 := rfl
  have hn3 : (n : ℤ) + 3 = ((n + 2 : ℕ) : ℤ) + 1 := by push_cast; omega
  rcases newtonSpan_foxDetAb_solitarBurnsMacedonska_pos 1 (n + 2) with ⟨hS0, hS1⟩
  rw [← h2, ← hn3] at hS0 hS1
  refine not_twoSidedNielsenEquiv_stabilizeIter_autSwap_of_newtonSpan_ne ?_ s
  rw [hS0, hS1]; omega

/-- **Two-Parameter `AC3` Work & `Peak × AC3-Count` Product Lower Bounds on `SBM(m + 1, n + 1)`**. -/
theorem peak_mul_ac3Steps_ge_solitarBurnsMacedonska_pos (m n : ℕ)
    (φ : MulAut (FreeGroup (Fin 2)))
    (path : ACPath (solitarBurnsMacedonska ((m : ℤ) + 1) ((n : ℤ) + 1))
      (applyAut φ (trivialPresentation 2))) :
    m + n + 2 ≤ ac3FoxWork path ∧
    m + n + 2 ≤ maxPassiveRelLen path * numAC3Steps path ∧
    1 ≤ numAC3Steps path := by
  have hL1 := l1Norm_foxDetAb_solitarBurnsMacedonska_pos m n
  have hW := l1Norm_foxDetAb_le_one_add_two_mul_ac3FoxWork φ path
  have hP := l1Norm_foxDetAb_le_one_add_two_mul_maxPassiveRelLen_mul_numAC3Steps φ path
  rw [hL1] at hW hP
  refine ⟨by omega, by omega, ?_⟩
  by_contra hz
  have h0 : numAC3Steps path = 0 := by omega
  rw [h0, Nat.mul_zero] at hP; omega

end
end TruthMines.AndrewsCurtisConjecture
