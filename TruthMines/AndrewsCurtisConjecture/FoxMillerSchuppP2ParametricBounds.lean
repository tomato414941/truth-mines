import TruthMines.AndrewsCurtisConjecture.FoxSolitarBurnsMacedonskaParametricBounds

/-!
# Parametric Fox-Jacobian Law, Chiral Stabilized-Nielsen Separation, and `AC3` Bounds on `P₂(n + 2)`

Completes the closed-form Fox-Jacobian classification across all four infinite rank-2 Andrews–Curtis
benchmark towers (`AK(n + 1)`, `T(a + 1, b; 3, 1)`, `SBM(m + 1, n + 1)`, and `Miller–Schupp P₂(n + 2)`)
by establishing the exact Laurent structure, `L¹` norm, chiral Newton-polygon spans, and `peak × AC3`
product lower bounds across the open **Miller–Schupp `P₂(n + 2)` Series** (`∀ n : ℕ`, anchored at
the length-14 frontier point `14_1 = millerSchuppP2 2` at `n = 0`):

1. **`l1Norm_foxDetAb_millerSchuppP2_add_two` & `newtonSpan_foxDetAb_millerSchuppP2_add_two`**:
   - `l1Norm (foxDetAb (millerSchuppP2 (n + 2))) = 2 * n + 7` (`= 7` on `14_1 = P₂(2)`, with a
     multiplicity-`2` lattice point at `(-2, -2)` for every `n : ℕ`).
   - `(newtonSpan 0, newtonSpan 1) = (2, n + 3)` vs. `(n + 3, 2)` under `autSwap`.
2. **Chiral `s`-Stabilized Two-Sided Nielsen Separation Across All `P₂(n + 2)` vs. Rank-2 `Aut(F₂)`
   Collapse on `14_1 = P₂(2)` (`not_twoSidedNielsenEquiv_stabilizeIter_autSwap_millerSchuppP2_add_two`,
   `rankTwo_autF2_vs_stabilized_nielsen_separation_millerSchuppP2_two`)**:
   Since `2 ≠ n + 3` for **every** `n : ℕ`, `millerSchuppP2 (n + 2)` and
   `applyAut autSwap (millerSchuppP2 (n + 2))` are inequivalent under all two-sided Nielsen moves
   after arbitrary `s`-fold stabilization (`∀ n s : ℕ`), even though at `n = 0` (`14_1 = P₂(2)`)
   every `φ ∈ Aut(F₂)` is already realized by rank-2 Andrews–Curtis moves without stabilization
   (`acEquiv_autF2_millerSchuppP2_two`).
3. **`peak_mul_ac3Steps_ge_millerSchuppP2_add_two`**:
   Forces `n + 3 ≤ ac3FoxWork path` and `n + 3 ≤ maxPassiveRelLen path * numAC3Steps path` along
   every rank-2 `ACPath` trivializing `millerSchuppP2 (n + 2)` (`≥ 3` on `14_1 = P₂(2)`).
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

noncomputable section

/-! ### Section 1: Closed-Form Fox Determinant of `millerSchuppP2 ((n : ℤ) + 2)` -/

private def p2ConstRel1W : WordTwo := [letXi, letXi, letXi, letYi, letX, letX, letYi]

private lemma eval_p2ConstRel1W (z : ℤ) : evalWord p2ConstRel1W = (millerSchuppP2 z) 1 := by
  change (genX⁻¹ * (genX⁻¹ * (genX⁻¹ * (genY⁻¹ * (genX * (genX * (genY⁻¹ * 1))))))) = _
  dsimp only [millerSchuppP2, millerSchupp, Matrix.cons_val_one, Matrix.cons_val_zero]
  simp [pow_succ, mul_assoc]

private lemma foxDerivAb_p2ConstRel1 :
    foxDerivAb 0 (evalWord p2ConstRel1W) =
      (MonoidAlgebra.single (abPt (-3) 0) 1 + MonoidAlgebra.single (abPt (-2) 0) 1) *
        (MonoidAlgebra.single (abPt 0 (-1)) 1 - MonoidAlgebra.single (abPt 0 0) 1) -
      MonoidAlgebra.single (abPt (-1) 0) 1 ∧
    foxDerivAb 1 (evalWord p2ConstRel1W) =
      -MonoidAlgebra.single (abPt (-3) (-1)) 1 - MonoidAlgebra.single (abPt (-1) (-2)) 1 := by
  rcases evalWordFox2_sound p2ConstRel1W with ⟨_, h0, h1⟩
  rw [h0, h1]
  dsimp [p2ConstRel1W, letX, letXi, letY, letYi, evalWordFox2, laurentScale, laurentInsert,
    lexLt2, toAb2]
  have hNeg : ∀ a b : ℤ,
      MonoidAlgebra.single (abPt a b) (-1 : ℤ) = -MonoidAlgebra.single (abPt a b) 1 :=
    fun a b => by apply MonoidAlgebra.ext; ext x; simp [MonoidAlgebra.coeff_single]
  rw [hNeg (-3) 0, hNeg (-2) 0, hNeg (-1) 0, hNeg (-3) (-1), hNeg (-1) (-2)]
  simp only [add_mul, mul_sub, MonoidAlgebra.single_mul_single, abPt_mul, mul_one,
    add_zero, zero_add]
  have hSubAdd : ∀ {G : Type} [AddCommGroup G] (a b c d e : G),
      a + (-b + (c + (-d + -e))) = (a + c) - (b + d) - e := by intros; abel
  have hTwoNeg : ∀ {G : Type} [AddCommGroup G] (a b : G), -a + -b = -a - b := by intros; abel
  exact ⟨hSubAdd _ _ _ _ _, hTwoNeg _ _⟩

private lemma p2_neg_y_sub_one_mul_sum_y (N : ℕ) :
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

private lemma p2_ring_expand {R : Type} [CommRing R] (a b y u d e : R) :
    (-a + b * y) * (u * d - e) =
      -(a * (u * d - e)) + (b * u) * (d * y) - (e * b) * y := by
  ring

private lemma p2_abel_assemble {G : Type} [AddCommGroup G]
    (x4n x2n x4m1 x2m2 x3m2 x3m1 x2m1 x1m1 x2np1 s2n s1np2 : G) :
    ((-x4n - x2n + x4m1 + x2m2) -
      ((-x3m2 + x3m1 - x2m2 + x2m1 + x1m1) +
        (x4m1 - x4n - x2m1 + x2np1) -
        (s2n + x2n + x2np1 - (x1m1 + s1np2 - x1m1)))) =
    (x3m2 + s2n) + (x2m2 + x2m2) - (x3m1 + (x1m1 + s1np2)) := by
  abel

/-- Explicit closed form of `foxDetAb (millerSchuppP2 ((n : ℤ) + 2))` (`∀ n : ℕ`). -/
def p2DetExpr (n : ℕ) : AbGroupRing 2 :=
  (MonoidAlgebra.single (abPt (-3) (-2)) 1 +
    ∑ j ∈ Finset.range n, MonoidAlgebra.single (abPt (-2) j) 1) +
  MonoidAlgebra.single (abPt (-2) (-2)) 2 -
  (MonoidAlgebra.single (abPt (-3) (-1)) 1 +
    ∑ j ∈ Finset.range (n + 3), MonoidAlgebra.single (abPt (-1) ((j : ℤ) - 1)) 1)

theorem foxDetAb_millerSchuppP2_add_two_eq (n : ℕ) :
    foxDetAb (millerSchuppP2 ((n : ℤ) + 2)) = p2DetExpr n := by
  have hR0 : (millerSchuppP2 ((n : ℤ) + 2)) 0 = baumslagSolitarRelator (((n + 1 : ℕ) : ℤ) + 1) := by
    dsimp only [millerSchuppP2, millerSchupp, Matrix.cons_val_zero]
    congr 1
  have hR1 : (millerSchuppP2 ((n : ℤ) + 2)) 1 = evalWord p2ConstRel1W :=
    (eval_p2ConstRel1W ((n : ℤ) + 2)).symm
  rw [foxDetAb_two, hR0, hR1,
    (foxDerivAb_baumslagSolitarRelator_succ (n + 1)).1,
    (foxDerivAb_baumslagSolitarRelator_succ (n + 1)).2,
    foxDerivAb_p2ConstRel1.1, foxDerivAb_p2ConstRel1.2]
  have hn2 : ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 := by push_cast; omega
  rw [hn2]
  let Sy : AbGroupRing 2 := ∑ j ∈ Finset.range (n + 2), MonoidAlgebra.single (abPt 0 j) 1
  have hTerm1 :
      (MonoidAlgebra.single (abPt (-1) ((n : ℤ) + 2)) (1 : ℤ) -
        MonoidAlgebra.single (abPt (-1) 0) 1) *
      (-MonoidAlgebra.single (abPt (-3) (-1)) 1 - MonoidAlgebra.single (abPt (-1) (-2)) 1) =
      -MonoidAlgebra.single (abPt (-4) ((n : ℤ) + 1)) 1 -
        MonoidAlgebra.single (abPt (-2) n) 1 +
        MonoidAlgebra.single (abPt (-4) (-1)) 1 +
        MonoidAlgebra.single (abPt (-2) (-2)) 1 := by
    have hDist : ∀ {R : Type} [CommRing R] (a b c d : R),
        (a - b) * (-c - d) = -(a * c) - (a * d) + (b * c) + (b * d) := by intros; ring
    rw [hDist]
    simp only [MonoidAlgebra.single_mul_single, abPt_mul, mul_one]
    have c1 : (-1 : ℤ) + -3 = -4 := rfl
    have c2 : (n : ℤ) + 2 + -1 = (n : ℤ) + 1 := by omega
    have c3 : (-1 : ℤ) + -1 = -2 := rfl
    have c4 : (n : ℤ) + 2 + -2 = n := by omega
    have c5 : (0 : ℤ) + -1 = -1 := rfl
    have c6 : (0 : ℤ) + -2 = -2 := rfl
    rw [c1, c2, c3, c4, c5, c6]
  rw [hTerm1, p2_ring_expand
    (MonoidAlgebra.single (abPt 0 (-1)) (1 : ℤ))
    (MonoidAlgebra.single (abPt (-1) 0) (1 : ℤ) - MonoidAlgebra.single (abPt 0 0) 1)
    Sy
    (MonoidAlgebra.single (abPt (-3) 0) (1 : ℤ) + MonoidAlgebra.single (abPt (-2) 0) 1)
    (MonoidAlgebra.single (abPt 0 (-1)) (1 : ℤ) - MonoidAlgebra.single (abPt 0 0) 1)
    (MonoidAlgebra.single (abPt (-1) 0) (1 : ℤ))]
  dsimp only [Sy]
  rw [p2_neg_y_sub_one_mul_sum_y (n + 1)]
  have hn1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; rfl
  rw [hn1]
  have hPartA :
      -(MonoidAlgebra.single (abPt 0 (-1)) (1 : ℤ) *
        ((MonoidAlgebra.single (abPt (-3) 0) 1 + MonoidAlgebra.single (abPt (-2) 0) 1) *
          (MonoidAlgebra.single (abPt 0 (-1)) 1 - MonoidAlgebra.single (abPt 0 0) 1) -
        MonoidAlgebra.single (abPt (-1) 0) 1)) =
      -MonoidAlgebra.single (abPt (-3) (-2)) 1 +
        MonoidAlgebra.single (abPt (-3) (-1)) 1 -
        MonoidAlgebra.single (abPt (-2) (-2)) 1 +
        MonoidAlgebra.single (abPt (-2) (-1)) 1 +
        MonoidAlgebra.single (abPt (-1) (-1)) 1 := by
    have hR : ∀ {R : Type} [CommRing R] (y a b c d e : R),
        -(y * ((a + b) * (c - d) - e)) =
          -(y * (a * c)) + y * (a * d) - y * (b * c) + y * (b * d) + y * e := by
      intros; ring
    rw [hR]
    simp only [MonoidAlgebra.single_mul_single, abPt_mul, mul_one, zero_add, add_zero]
    rfl
  have hPartB :
      ((MonoidAlgebra.single (abPt (-1) 0) (1 : ℤ) - MonoidAlgebra.single (abPt 0 0) 1) *
        (MonoidAlgebra.single (abPt (-3) 0) 1 + MonoidAlgebra.single (abPt (-2) 0) 1)) *
      (MonoidAlgebra.single (abPt 0 (-1)) 1 - MonoidAlgebra.single (abPt 0 ((n : ℤ) + 1)) 1) =
      MonoidAlgebra.single (abPt (-4) (-1)) 1 -
        MonoidAlgebra.single (abPt (-4) ((n : ℤ) + 1)) 1 -
        MonoidAlgebra.single (abPt (-2) (-1)) 1 +
        MonoidAlgebra.single (abPt (-2) ((n : ℤ) + 1)) 1 := by
    have hBU :
        (MonoidAlgebra.single (abPt (-1) 0) (1 : ℤ) - MonoidAlgebra.single (abPt 0 0) 1) *
          (MonoidAlgebra.single (abPt (-3) 0) 1 + MonoidAlgebra.single (abPt (-2) 0) 1) =
        MonoidAlgebra.single (abPt (-4) 0) 1 - MonoidAlgebra.single (abPt (-2) 0) 1 := by
      have hR : ∀ {R : Type} [CommRing R] (a b c d : R),
          (a - b) * (c + d) = a * c + (a * d - b * c) - b * d := by intros; ring
      rw [hR]
      simp only [MonoidAlgebra.single_mul_single, abPt_mul, mul_one, add_zero, zero_add]
      have h4 : (-1 : ℤ) + -3 = -4 := rfl
      have h3 : (-1 : ℤ) + -2 = -3 := rfl
      rw [h4, h3, sub_self, add_zero]
    rw [hBU]
    have hR2 : ∀ {R : Type} [CommRing R] (a b c d : R),
        (a - b) * (c - d) = a * c - a * d - b * c + b * d := by intros; ring
    rw [hR2]
    simp only [MonoidAlgebra.single_mul_single, abPt_mul, mul_one, add_zero, zero_add]
  have hPartC :
      (MonoidAlgebra.single (abPt (-1) 0) (1 : ℤ) *
        (MonoidAlgebra.single (abPt (-1) 0) 1 - MonoidAlgebra.single (abPt 0 0) 1)) *
      (∑ j ∈ Finset.range (n + 2), MonoidAlgebra.single (abPt 0 j) 1) =
      ((∑ j ∈ Finset.range n, MonoidAlgebra.single (abPt (-2) j) 1) +
        MonoidAlgebra.single (abPt (-2) n) 1 +
        MonoidAlgebra.single (abPt (-2) ((n : ℤ) + 1)) 1) -
      (MonoidAlgebra.single (abPt (-1) (-1)) 1 +
        (∑ j ∈ Finset.range (n + 2), MonoidAlgebra.single (abPt (-1) j) 1) -
        MonoidAlgebra.single (abPt (-1) (-1)) 1) := by
    rw [mul_sub, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      abPt_mul, abPt_mul, mul_one, sub_mul, Finset.mul_sum, Finset.mul_sum]
    have hLeft :
        (∑ x ∈ Finset.range (n + 2),
          MonoidAlgebra.single (abPt (-1 + -1) (0 + 0)) (1 : ℤ) *
            MonoidAlgebra.single (abPt 0 x) 1) =
        (∑ j ∈ Finset.range n, MonoidAlgebra.single (abPt (-2) j) 1) +
          MonoidAlgebra.single (abPt (-2) n) 1 +
          MonoidAlgebra.single (abPt (-2) ((n : ℤ) + 1)) 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [MonoidAlgebra.single_mul_single, abPt_mul, mul_one, zero_add, hn1]
      rfl
    have hRight :
        (∑ x ∈ Finset.range (n + 2),
          MonoidAlgebra.single (abPt (-1 + 0) (0 + 0)) (1 : ℤ) *
            MonoidAlgebra.single (abPt 0 x) 1) =
        MonoidAlgebra.single (abPt (-1) (-1)) 1 +
          (∑ j ∈ Finset.range (n + 2), MonoidAlgebra.single (abPt (-1) j) 1) -
          MonoidAlgebra.single (abPt (-1) (-1)) 1 := by
      simp only [MonoidAlgebra.single_mul_single, abPt_mul, mul_one, add_zero, zero_add,
        add_sub_cancel_left]
    rw [hLeft, hRight]
  have hSegN :
      MonoidAlgebra.single (abPt (-1) (-1)) (1 : ℤ) +
        (∑ j ∈ Finset.range (n + 2), MonoidAlgebra.single (abPt (-1) j) 1) =
      ∑ j ∈ Finset.range (n + 3), MonoidAlgebra.single (abPt (-1) ((j : ℤ) - 1)) 1 := by
    conv_rhs => rw [Finset.sum_range_succ', add_comm]
    simp only [Nat.cast_zero, zero_sub]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) := by push_cast; omega
    rw [hj]
  have hDouble :
      MonoidAlgebra.single (abPt (-2) (-2)) (1 : ℤ) +
        MonoidAlgebra.single (abPt (-2) (-2)) 1 =
      MonoidAlgebra.single (abPt (-2) (-2)) 2 := by
    rw [← MonoidAlgebra.single_add]; rfl
  rw [hPartA, hPartB, hPartC]
  dsimp only [p2DetExpr]
  rw [← hSegN, ← hDouble]
  exact p2_abel_assemble _ _ _ _ _ _ _ _ _ _ _

/-! ### Section 2: Support, `L¹ = 2n + 7`, Spans `(2, n + 3)`, and Chiral Separation -/

private lemma coeff_sum_ones_p2 (S : Finset (AbGroup 2)) (x : AbGroup 2) :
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

private def p2F1 : ℕ → AbGroup 2 := fun j => abPt (-2) j
private def p2F2 : ℕ → AbGroup 2 := fun j => abPt (-1) ((j : ℤ) - 1)

private lemma p2F1_inj : Function.Injective p2F1 :=
  fun _ _ h => Int.ofNat.inj (abPt_inj h).2
private lemma p2F2_inj : Function.Injective p2F2 :=
  fun _ _ h => by have := (abPt_inj h).2; omega

private def p2PosSet (n : ℕ) : Finset (AbGroup 2) :=
  insert (abPt (-3) (-2)) ((Finset.range n).image p2F1)

private def p2NegSet (n : ℕ) : Finset (AbGroup 2) :=
  insert (abPt (-3) (-1)) ((Finset.range (n + 3)).image p2F2)

private lemma p2DetExpr_support_and_l1 (n : ℕ) :
    (p2DetExpr n).coeff.support =
      insert (abPt (-2) (-2)) (p2PosSet n ∪ p2NegSet n) ∧
    l1Norm (p2DetExpr n) = 2 * n + 7 := by
  classical
  have hNot1 : abPt (-3) (-2) ∉ (Finset.range n).image p2F1 := by
    simp only [p2F1, Finset.mem_image]
    rintro ⟨j, _, hEq⟩; have := (abPt_inj hEq).1; omega
  have hNot2 : abPt (-3) (-1) ∉ (Finset.range (n + 3)).image p2F2 := by
    simp only [p2F2, Finset.mem_image]
    rintro ⟨j, _, hEq⟩; have := (abPt_inj hEq).1; omega
  have hDisjPN : Disjoint (p2PosSet n) (p2NegSet n) := by
    rw [Finset.disjoint_left]
    intro x hP hN
    simp only [p2PosSet, p2NegSet, p2F1, p2F2, Finset.mem_insert, Finset.mem_image] at hP hN
    rcases hP with rfl | ⟨i, _, rfl⟩ <;> rcases hN with hEq | ⟨j, _, hEq⟩
    · have := (abPt_inj hEq).2; omega
    · have := (abPt_inj hEq).1; omega
    · have := (abPt_inj hEq.symm).1; omega
    · have := (abPt_inj hEq).1; omega
  have hNot22P : abPt (-2) (-2) ∉ p2PosSet n := by
    simp only [p2PosSet, p2F1, Finset.mem_insert, Finset.mem_image]
    rintro (hEq | ⟨j, _, hEq⟩)
    · have := (abPt_inj hEq).1; omega
    · have := (abPt_inj hEq).2; omega
  have hNot22N : abPt (-2) (-2) ∉ p2NegSet n := by
    simp only [p2NegSet, p2F2, Finset.mem_insert, Finset.mem_image]
    rintro (hEq | ⟨j, _, hEq⟩)
    · have := (abPt_inj hEq).1; omega
    · have := (abPt_inj hEq).1; omega
  have hExprEq :
      p2DetExpr n =
        (∑ m ∈ p2PosSet n, MonoidAlgebra.single m (1 : ℤ)) +
          MonoidAlgebra.single (abPt (-2) (-2)) 2 -
          (∑ m ∈ p2NegSet n, MonoidAlgebra.single m (1 : ℤ)) := by
    dsimp only [p2PosSet, p2NegSet]
    rw [Finset.sum_insert hNot1, Finset.sum_insert hNot2,
      Finset.sum_image fun _ _ _ _ h => p2F1_inj h,
      Finset.sum_image fun _ _ _ _ h => p2F2_inj h]
    rfl
  have hCoeff : ∀ x : AbGroup 2,
      (p2DetExpr n).coeff x =
        if x = abPt (-2) (-2) then 2
        else if x ∈ p2PosSet n then 1
        else if x ∈ p2NegSet n then -1 else 0 := by
    intro x
    rw [hExprEq]
    change (∑ m ∈ p2PosSet n, MonoidAlgebra.single m (1 : ℤ)).coeff x +
      (MonoidAlgebra.single (abPt (-2) (-2)) (2 : ℤ)).coeff x -
      (∑ m ∈ p2NegSet n, MonoidAlgebra.single m (1 : ℤ)).coeff x = _
    rw [coeff_sum_ones_p2, coeff_sum_ones_p2, MonoidAlgebra.coeff_single]
    by_cases hx22 : x = abPt (-2) (-2)
    · subst hx22; simp [hNot22P, hNot22N]
    · by_cases hxP : x ∈ p2PosSet n
      · have hxN : x ∉ p2NegSet n := Finset.disjoint_left.mp hDisjPN hxP
        simp [hx22, hxP, hxN]
      · by_cases hxN : x ∈ p2NegSet n <;> simp [hx22, hxP, hxN]
  have hSupp :
      (p2DetExpr n).coeff.support =
        insert (abPt (-2) (-2)) (p2PosSet n ∪ p2NegSet n) := by
    ext x
    rw [Finsupp.mem_support_iff, hCoeff x, Finset.mem_insert, Finset.mem_union]
    by_cases hx22 : x = abPt (-2) (-2)
    · simp [hx22]
    · by_cases hxP : x ∈ p2PosSet n
      · simp [hx22, hxP]
      · by_cases hxN : x ∈ p2NegSet n <;> simp [hx22, hxP, hxN]
  refine ⟨hSupp, ?_⟩
  unfold l1Norm
  have hNot22U : abPt (-2) (-2) ∉ p2PosSet n ∪ p2NegSet n := by
    rw [Finset.mem_union]; exact not_or.mpr ⟨hNot22P, hNot22N⟩
  rw [hSupp, Finset.sum_insert hNot22U]
  have hHead : ((p2DetExpr n).coeff (abPt (-2) (-2))).natAbs = 2 := by
    rw [hCoeff]; simp
  have hRestOne : ∀ x ∈ p2PosSet n ∪ p2NegSet n, ((p2DetExpr n).coeff x).natAbs = 1 := by
    intro x hx
    have hne : x ≠ abPt (-2) (-2) := fun h => hNot22U (h ▸ hx)
    rw [hCoeff x]; simp only [hne, ↓reduceIte]
    rcases Finset.mem_union.mp hx with hxP | hxN
    · simp [hxP]
    · by_cases hxP : x ∈ p2PosSet n <;> simp [hxP, hxN]
  rw [hHead, Finset.sum_congr rfl hRestOne, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_union_of_disjoint hDisjPN]
  dsimp only [p2PosSet, p2NegSet]
  rw [Finset.card_insert_of_notMem hNot1, Finset.card_insert_of_notMem hNot2,
    Finset.card_image_of_injective _ p2F1_inj,
    Finset.card_image_of_injective _ p2F2_inj]
  simp; omega

/-- **Exact Fox Determinant `L¹` Norm `= 2n + 7` Across `millerSchuppP2 (n + 2)`** (`= 7` on `14_1`). -/
theorem l1Norm_foxDetAb_millerSchuppP2_add_two (n : ℕ) :
    l1Norm (foxDetAb (millerSchuppP2 ((n : ℤ) + 2))) = 2 * n + 7 := by
  rw [foxDetAb_millerSchuppP2_add_two_eq]
  exact (p2DetExpr_support_and_l1 n).2

/-- **Exact Coordinate Newton-Polygon Spans `(2, n + 3)` Across `millerSchuppP2 (n + 2)`**. -/
theorem newtonSpan_foxDetAb_millerSchuppP2_add_two (n : ℕ) :
    newtonSpan 0 (foxDetAb (millerSchuppP2 ((n : ℤ) + 2))) = 2 ∧
    newtonSpan 1 (foxDetAb (millerSchuppP2 ((n : ℤ) + 2))) = n + 3 := by
  classical
  rw [foxDetAb_millerSchuppP2_add_two_eq]
  let U : Finset (AbGroup 2) := insert (abPt (-2) (-2)) (p2PosSet n ∪ p2NegSet n)
  have hSupp : (p2DetExpr n).coeff.support = U := (p2DetExpr_support_and_l1 n).1
  have hMinPt : abPt (-3) (-2) ∈ U :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
  have hMaxXPt : abPt (-1) (-1) ∈ U := by
    refine Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_insert_of_mem ?_))
    simp only [p2F2, Finset.mem_image, Finset.mem_range]
    exact ⟨0, by omega, by simp⟩
  have hMaxYPt : abPt (-1) ((n : ℤ) + 1) ∈ U := by
    refine Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_insert_of_mem ?_))
    simp only [p2F2, Finset.mem_image, Finset.mem_range]
    refine ⟨n + 2, by omega, ?_⟩
    have h1 : ((n + 2 : ℕ) : ℤ) - 1 = (n : ℤ) + 1 := by push_cast; omega
    rw [h1]
  have hBounds : ∀ x ∈ U,
      (-3 : ℤ) ≤ abCoord 0 x ∧ abCoord 0 x ≤ -1 ∧
      (-2 : ℤ) ≤ abCoord 1 x ∧ abCoord 1 x ≤ (n : ℤ) + 1 := by
    intro x hx
    simp only [U, p2PosSet, p2NegSet, p2F1, p2F2, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, Finset.mem_range] at hx
    rcases hx with rfl | ((rfl | ⟨i, hi, rfl⟩) | (rfl | ⟨j, hj, rfl⟩))
    · simp; omega
    · simp; omega
    · simp; omega
    · simp; omega
    · simp; omega
  constructor
  · let SX : Finset ℤ := U.image (abCoord 0)
    have hImg : (p2DetExpr n).coeff.support.image (abCoord 0) = SX := by rw [hSupp]
    rw [newtonSpan_of_support_image 0 _ hImg]
    have hNon : SX.Nonempty := ⟨-3, Finset.mem_image.mpr ⟨abPt (-3) (-2), hMinPt, rfl⟩⟩
    rw [dite_eq_left hNon]
    have hMax : SX.max' hNon = -1 := le_antisymm
      (Finset.max'_le _ _ _ fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩; exact (hBounds x hx).2.1)
      (Finset.le_max' SX (-1) (Finset.mem_image.mpr ⟨abPt (-1) (-1), hMaxXPt, rfl⟩))
    have hMin : SX.min' hNon = -3 := le_antisymm
      (Finset.min'_le SX (-3) (Finset.mem_image.mpr ⟨abPt (-3) (-2), hMinPt, rfl⟩))
      (Finset.le_min' _ _ _ fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩; exact (hBounds x hx).1)
    rw [hMax, hMin]; rfl
  · let SY : Finset ℤ := U.image (abCoord 1)
    have hImg : (p2DetExpr n).coeff.support.image (abCoord 1) = SY := by rw [hSupp]
    rw [newtonSpan_of_support_image 1 _ hImg]
    have hNon : SY.Nonempty := ⟨-2, Finset.mem_image.mpr ⟨abPt (-3) (-2), hMinPt, rfl⟩⟩
    rw [dite_eq_left hNon]
    have hMax : SY.max' hNon = (n : ℤ) + 1 := le_antisymm
      (Finset.max'_le _ _ _ fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩; exact (hBounds x hx).2.2.2)
      (Finset.le_max' SY ((n : ℤ) + 1)
        (Finset.mem_image.mpr ⟨abPt (-1) ((n : ℤ) + 1), hMaxYPt, rfl⟩))
    have hMin : SY.min' hNon = -2 := le_antisymm
      (Finset.min'_le SY (-2) (Finset.mem_image.mpr ⟨abPt (-3) (-2), hMinPt, rfl⟩))
      (Finset.le_min' _ _ _ fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩; exact (hBounds x hx).2.2.1)
    rw [hMax, hMin]; omega

/-- **Arbitrary-`s` Stabilized Two-Sided Nielsen Non-Trivializability & Chiral `autSwap`
Separation Across the Entire `P₂(n + 2)` Series (`∀ n s : ℕ`)**. -/
theorem stabilized_nielsen_obstructions_millerSchuppP2_add_two (n s : ℕ) :
    (∀ φ : MulAut (FreeGroup (Fin (2 + s))),
      ¬ TwoSidedNielsenEquiv
          (stabilizeIter s (millerSchuppP2 ((n : ℤ) + 2)))
          (applyAut φ (trivialPresentation (2 + s)))) ∧
    ¬ TwoSidedNielsenEquiv
        (stabilizeIter s (millerSchuppP2 ((n : ℤ) + 2)))
        (stabilizeIter s (applyAut autSwap (millerSchuppP2 ((n : ℤ) + 2)))) := by
  refine ⟨fun φ => ?_, ?_⟩
  · refine not_twoSidedNielsenEquiv_stabilizeIter_applyAut_trivialPresentation ?_ s φ
    rw [l1Norm_foxDetAb_millerSchuppP2_add_two]; omega
  · rcases newtonSpan_foxDetAb_millerSchuppP2_add_two n with ⟨hS0, hS1⟩
    refine not_twoSidedNielsenEquiv_stabilizeIter_autSwap_of_newtonSpan_ne ?_ s
    rw [hS0, hS1]; omega

/-- **Rank-2 Full `Aut(F₂)` Invariance vs. `s`-Stabilized Chiral Two-Sided Nielsen Separation on
`14_1 = millerSchuppP2 2`**. -/
theorem rankTwo_autF2_vs_stabilized_nielsen_separation_millerSchuppP2_two :
    (∀ φ : MulAut (FreeGroup (Fin 2)),
      ACEquiv (applyAut φ (millerSchuppP2 2)) (millerSchuppP2 2)) ∧
    (∀ s : ℕ,
      ¬ TwoSidedNielsenEquiv
          (stabilizeIter s (millerSchuppP2 2))
          (stabilizeIter s (applyAut autSwap (millerSchuppP2 2)))) := by
  refine ⟨acEquiv_autF2_millerSchuppP2_two, fun s => ?_⟩
  have h02 : ((0 : ℕ) : ℤ) + 2 = 2 := rfl
  simpa only [h02] using (stabilized_nielsen_obstructions_millerSchuppP2_add_two 0 s).2

/-- **Parametric `AC3` Work & `Peak × AC3-Count` Product Lower Bounds Across `P₂(n + 2)`**. -/
theorem peak_mul_ac3Steps_ge_millerSchuppP2_add_two (n : ℕ)
    (φ : MulAut (FreeGroup (Fin 2)))
    (path : ACPath (millerSchuppP2 ((n : ℤ) + 2)) (applyAut φ (trivialPresentation 2))) :
    n + 3 ≤ ac3FoxWork path ∧
    n + 3 ≤ maxPassiveRelLen path * numAC3Steps path ∧
    1 ≤ numAC3Steps path := by
  have hL1 := l1Norm_foxDetAb_millerSchuppP2_add_two n
  have hW := l1Norm_foxDetAb_le_one_add_two_mul_ac3FoxWork φ path
  have hP := l1Norm_foxDetAb_le_one_add_two_mul_maxPassiveRelLen_mul_numAC3Steps φ path
  rw [hL1] at hW hP
  refine ⟨by omega, by omega, ?_⟩
  by_contra hz
  have h0 : numAC3Steps path = 0 := by omega
  rw [h0, Nat.mul_zero] at hP; omega

end
end TruthMines.AndrewsCurtisConjecture
