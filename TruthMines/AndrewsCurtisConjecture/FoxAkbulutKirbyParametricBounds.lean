import TruthMines.AndrewsCurtisConjecture.FoxChiralObstructionsX2

/-!
# Closed-Form Fox Determinants and Unbounded `AC3` Conjugation-Work Growth on the Akbulut–Kirby Tower `AK(n + 1)`

Establishes the exact closed-form Laurent expansion and `L¹` norm of the abelianized Fox Jacobian
determinant across the entire positive Akbulut–Kirby series `akbulutKirby ((n : ℤ) + 1)` (`∀ n : ℕ`,
including `AK(3)` at `n = 2`):

1. **`l1Norm_foxDetAb_akbulutKirby_succ (n : ℕ)`**:
   `l1Norm (foxDetAb (akbulutKirby ((n : ℤ) + 1))) = 2 * n + 3` (`= 7` on `AK(3)`).
2. **`not_twoSidedNielsenEquiv_stabilizeIter_akbulutKirby_succ`**:
   For every `n s : ℕ` and every `φ : MulAut (FreeGroup (Fin (2 + s)))`,
   `stabilizeIter s (akbulutKirby ((n : ℤ) + 1))` is **not** two-sided Nielsen-equivalent to
   `applyAut φ (trivialPresentation (2 + s))`.
3. **`ac3FoxWork_ge_akbulutKirby_succ`**:
   Every rank-2 `ACPath` from `akbulutKirby ((n : ℤ) + 1)` to `applyAut φ (trivialPresentation 2)`
   (`∀ φ : MulAut (FreeGroup (Fin 2))`) satisfies `n + 1 ≤ ac3FoxWork path` (`≥ 3` on `AK(3)`),
   proving unboundedly growing passive-relator `AC3` Fox conjugation work as `n → ∞`.
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

/-- Horizontal segment `[((start, -1), -1), ((start + 1, -1), -1), ...]` of length `len`. -/
def akHorizList : ℕ → ℤ → Laurent2
  | 0, _ => []
  | len + 1, a => ((a, -1), -1) :: akHorizList len (a + 1)

/-- Vertical segment `[((a, bStart), 1), ((a, bStart + 1), 1), ...]` of length `len`. -/
def akVertList (a : ℤ) : ℕ → ℤ → Laurent2
  | 0, _ => []
  | len + 1, b => ((a, b), 1) :: akVertList a len (b + 1)

/-- Exact canonical Laurent polynomial of `foxDetAb (akbulutKirby ((n : ℤ) + 1))`. -/
def akDetList : ℕ → Laurent2
  | 0 => [((1, -2), 1), ((1, 0), 1), ((2, -2), -1)]
  | m + 1 =>
    ((1, -1), -1) :: ((1, 0), 1) ::
      (akHorizList m 2 ++
       akVertList ((m : ℤ) + 2) (m + 2) (-((m : ℤ) + 3)) ++
       [(((m : ℤ) + 3, -((m : ℤ) + 3)), -1)])

private lemma laurentL1_append (p q : Laurent2) :
    laurentL1 (p ++ q) = laurentL1 p + laurentL1 q := by
  induction p with
  | nil => simp [laurentL1]
  | cons mc rest ih =>
    rcases mc with ⟨m, c⟩
    simp only [List.cons_append, laurentL1, ih, add_assoc]

private lemma laurentL1_akHorizList (len : ℕ) (a : ℤ) :
    laurentL1 (akHorizList len a) = len := by
  induction len generalizing a with
  | zero => rfl
  | succ k ih =>
    change 1 + laurentL1 (akHorizList k (a + 1)) = k + 1
    rw [ih]; omega

private lemma laurentL1_akVertList (a : ℤ) (len : ℕ) (b : ℤ) :
    laurentL1 (akVertList a len b) = len := by
  induction len generalizing b with
  | zero => rfl
  | succ k ih =>
    change 1 + laurentL1 (akVertList a k (b + 1)) = k + 1
    rw [ih]; omega

lemma laurentL1_akDetList (n : ℕ) : laurentL1 (akDetList n) = 2 * n + 3 := by
  cases n with
  | zero => decide
  | succ m =>
    dsimp only [akDetList, laurentL1]
    rw [laurentL1_append, laurentL1_append, laurentL1_akHorizList, laurentL1_akVertList]
    change 1 + (1 + (m + (m + 2) + 1)) = 2 * (m + 1) + 3
    omega

private lemma isCanonical_chain_cons {k₁ k₂ : ℤ × ℤ} {c₁ c₂ : ℤ} {rest : Laurent2}
    (hc₁ : c₁ ≠ 0) (hLt : lexLt2 k₁ k₂ = true)
    (hRest : isCanonicalLaurent ((k₂, c₂) :: rest) = true) :
    isCanonicalLaurent ((k₁, c₁) :: (k₂, c₂) :: rest) = true := by
  simp [isCanonicalLaurent, hc₁, hLt, hRest]

private lemma isCanonical_akVert_end (a0 bEnd : ℤ) :
    ∀ (L : ℕ) (b0 : ℤ),
      1 ≤ L →
      isCanonicalLaurent (akVertList a0 L b0 ++ [((a0 + 1, bEnd), -1)]) = true := by
  intro L
  induction L with
  | zero => intro _ h; omega
  | succ k ih =>
    intro b0 _
    cases k with
    | zero =>
      dsimp only [akVertList, List.cons_append, List.nil_append]
      refine isCanonical_chain_cons (c₁ := 1) (c₂ := -1) (by decide) ?_ (by simp [isCanonicalLaurent])
      simp [lexLt2]
    | succ k' =>
      dsimp only [akVertList, List.cons_append]
      refine isCanonical_chain_cons (c₁ := 1) (c₂ := 1) (by decide) ?_ (ih (b0 + 1) (by omega))
      simp [lexLt2]

private lemma isCanonical_akHoriz_vert (aEnd : ℤ) (vLen : ℕ) (bStart : ℤ)
    (hvNon : 1 ≤ vLen)
    (hvCan : isCanonicalLaurent (akVertList aEnd vLen bStart ++ [((aEnd + 1, bStart), -1)]) = true) :
    ∀ (len : ℕ) (a : ℤ),
      a + (len : ℤ) = aEnd →
      isCanonicalLaurent
        (akHorizList len a ++ akVertList aEnd vLen bStart ++ [((aEnd + 1, bStart), -1)]) = true := by
  intro len
  induction len with
  | zero =>
    intro a _; simpa [akHorizList] using hvCan
  | succ k ih =>
    intro a ha
    cases k with
    | zero =>
      cases vLen with
      | zero => omega
      | succ v' =>
        dsimp only [akHorizList, akVertList, List.cons_append, List.nil_append] at hvCan ⊢
        refine isCanonical_chain_cons (by decide) ?_ hvCan
        simp only [lexLt2, decide_eq_true_eq]
        push_cast at ha
        omega
    | succ k' =>
      have hSub := ih (a + 1) (by push_cast at ha ⊢; omega)
      dsimp only [akHorizList, List.cons_append, List.append_assoc] at hSub ⊢
      refine isCanonical_chain_cons (by decide) ?_ hSub
      simp [lexLt2]

lemma isCanonicalLaurent_akDetList (n : ℕ) : isCanonicalLaurent (akDetList n) = true := by
  cases n with
  | zero => decide
  | succ m =>
    dsimp only [akDetList]
    have hvCan :
        isCanonicalLaurent
          (akVertList ((m : ℤ) + 2) (m + 2) (-((m : ℤ) + 3)) ++
            [((((m : ℤ) + 2) + 1, -((m : ℤ) + 3)), -1)]) = true :=
      isCanonical_akVert_end ((m : ℤ) + 2) (-((m : ℤ) + 3)) (m + 2) (-((m : ℤ) + 3)) (by omega)
    have hTail := isCanonical_akHoriz_vert ((m : ℤ) + 2) (m + 2) (-((m : ℤ) + 3))
      (by omega) hvCan m 2 (by omega)
    have hAdd21 : ((m : ℤ) + 2) + 1 = (m : ℤ) + 3 := by omega
    rw [hAdd21] at hTail
    cases m with
    | zero =>
      dsimp only [akHorizList, akVertList, List.nil_append, List.cons_append] at hTail ⊢
      refine isCanonical_chain_cons (by decide) (by decide) ?_
      refine isCanonical_chain_cons (by decide) (by decide) hTail
    | succ m' =>
      dsimp only [akHorizList, List.cons_append, List.append_assoc] at hTail ⊢
      refine isCanonical_chain_cons (by decide) (by decide) ?_
      refine isCanonical_chain_cons (by decide) (by decide) hTail

noncomputable section

private lemma toAb2_append (p q : Laurent2) :
    toAb2 (p ++ q) = toAb2 p + toAb2 q := by
  induction p with
  | nil => simp [toAb2]
  | cons mc rest ih =>
    rcases mc with ⟨m, c⟩
    simp only [List.cons_append, toAb2, ih, add_assoc]

private lemma abHom_genX_pow (k : ℕ) : abHom 2 (genX ^ k) = abPt k 0 := by
  induction k with
  | zero => simp [abPt_zero_zero]
  | succ m ih =>
    rw [pow_succ, map_mul, ih, abHom_two_genX, abPt_mul]
    push_cast; rfl

private lemma abHom_genY_inv_pow (k : ℕ) : abHom 2 ((genY ^ k)⁻¹) = abPt 0 (-(k : ℤ)) := by
  induction k with
  | zero => simp [abPt_zero_zero]
  | succ m ih =>
    have hInv : (genY ^ (m + 1))⁻¹ = (genY ^ m)⁻¹ * genY⁻¹ := by group
    rw [hInv, map_mul, ih, abHom_two_genY_inv, abPt_mul]
    push_cast
    have hb : -(m : ℤ) + -1 = -((m : ℤ) + 1) := by omega
    rw [hb]

private lemma foxDerivAb_genX_pow (k : ℕ) :
    foxDerivAb 0 (genX ^ k) = ∑ i ∈ Finset.range k, MonoidAlgebra.single (abPt i 0) 1 ∧
    foxDerivAb 1 (genX ^ k) = 0 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, foxDerivAb_mul, foxDerivAb_mul, ih.1, ih.2]
    have h0 : foxDerivAb 0 (genX : FreeGroup (Fin 2)) = 1 := foxDerivAb_of 0 0
    have h1 : foxDerivAb 1 (genX : FreeGroup (Fin 2)) = 0 := foxDerivAb_of 1 0
    rw [h0, h1, mul_one, mul_zero, add_zero, abOf_eq_single, abHom_genX_pow,
      Finset.sum_range_succ]
    exact ⟨rfl, rfl⟩

private lemma foxDerivAb_genY_inv_pow (k : ℕ) :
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
      abOf_eq_single, abOf_eq_single, abHom_genY_inv_pow, abHom_two_genY_inv,
      Finset.sum_range_succ, neg_add, mul_neg, MonoidAlgebra.single_mul_single, abPt_mul]
    have hb : -(m : ℤ) + -1 = -((m : ℤ) + 1) := by omega
    rw [zero_add, hb]
    exact ⟨rfl, rfl⟩

private def akRel1W : WordTwo := [letX, letY, letX, letYi, letXi, letYi]

private lemma eval_akRel1W (z : ℤ) : evalWord akRel1W = (akbulutKirby z) 1 := by
  change (genX * (genY * (genX * (genY⁻¹ * (genX⁻¹ * (genY⁻¹ * 1)))))) = (akbulutKirby z) 1
  dsimp only [akbulutKirby, Matrix.cons_val_one, Matrix.cons_val_zero]
  simp [mul_assoc]

private lemma foxDerivAb_akRel1 :
    foxDerivAb 0 (evalWord akRel1W) =
      MonoidAlgebra.single (abPt 0 0) 1 - MonoidAlgebra.single (abPt 1 0) 1 +
        MonoidAlgebra.single (abPt 1 1) 1 ∧
    foxDerivAb 1 (evalWord akRel1W) =
      MonoidAlgebra.single (abPt 1 0) 1 - MonoidAlgebra.single (abPt 2 0) 1 -
        MonoidAlgebra.single (abPt 1 (-1)) 1 := by
  rcases evalWordFox2_sound akRel1W with ⟨_, h0, h1⟩
  rw [h0, h1]
  dsimp [akRel1W, letX, letXi, letY, letYi, evalWordFox2, laurentScale, laurentInsert, lexLt2,
    toAb2]
  have hNeg10 : MonoidAlgebra.single (abPt 1 0) (-1 : ℤ) = -MonoidAlgebra.single (abPt 1 0) 1 := by
    apply MonoidAlgebra.ext; ext x; simp [MonoidAlgebra.coeff_single]
  have hNeg20 : MonoidAlgebra.single (abPt 2 0) (-1 : ℤ) = -MonoidAlgebra.single (abPt 2 0) 1 := by
    apply MonoidAlgebra.ext; ext x; simp [MonoidAlgebra.coeff_single]
  have hNeg1m1 :
      MonoidAlgebra.single (abPt 1 (-1)) (-1 : ℤ) = -MonoidAlgebra.single (abPt 1 (-1)) 1 := by
    apply MonoidAlgebra.ext; ext x; simp [MonoidAlgebra.coeff_single]
  rw [hNeg10, hNeg20, hNeg1m1]
  constructor <;> abel

private lemma toAb2_akHorizList (len : ℕ) (a : ℤ) :
    toAb2 (akHorizList len a) =
      - ∑ i ∈ Finset.range len, MonoidAlgebra.single (abPt (a + i) (-1)) 1 := by
  induction len generalizing a with
  | zero => simp [akHorizList, toAb2]
  | succ k ih =>
    dsimp only [akHorizList, toAb2]
    rw [ih (a + 1), Finset.sum_range_succ']
    have hNeg : MonoidAlgebra.single (abPt a (-1)) (-1 : ℤ) =
        -MonoidAlgebra.single (abPt a (-1)) 1 := by
      apply MonoidAlgebra.ext; ext x; simp [MonoidAlgebra.coeff_single]
    have hShift :
        (∑ x ∈ Finset.range k, MonoidAlgebra.single (abPt (a + 1 + x) (-1)) (1 : ℤ)) =
          ∑ x ∈ Finset.range k, MonoidAlgebra.single (abPt (a + ((x + 1 : ℕ) : ℤ)) (-1)) 1 := by
      refine Finset.sum_congr rfl fun x _ => by
        have hx : a + 1 + (x : ℤ) = a + ((x + 1 : ℕ) : ℤ) := by push_cast; omega
        rw [hx]
    rw [hNeg, hShift]
    simp only [Nat.cast_zero, add_zero]
    abel

private lemma toAb2_akVertList (a : ℤ) (len : ℕ) (b : ℤ) :
    toAb2 (akVertList a len b) =
      ∑ i ∈ Finset.range len, MonoidAlgebra.single (abPt a (b + i)) 1 := by
  induction len generalizing b with
  | zero => simp [akVertList, toAb2]
  | succ k ih =>
    dsimp only [akVertList, toAb2]
    rw [ih (b + 1), Finset.sum_range_succ']
    have hShift :
        (∑ x ∈ Finset.range k, MonoidAlgebra.single (abPt a (b + 1 + x)) (1 : ℤ)) =
          ∑ x ∈ Finset.range k, MonoidAlgebra.single (abPt a (b + ((x + 1 : ℕ) : ℤ))) 1 := by
      refine Finset.sum_congr rfl fun x _ => by
        have hx : b + 1 + (x : ℤ) = b + ((x + 1 : ℕ) : ℤ) := by push_cast; omega
        rw [hx]
    rw [hShift]
    simp only [Nat.cast_zero, add_zero]
    abel

theorem foxDetAb_akbulutKirby_succ_eq_toAb2 (n : ℕ) :
    foxDetAb (akbulutKirby ((n : ℤ) + 1)) = toAb2 (akDetList n) := by
  have hRel0 : (akbulutKirby ((n : ℤ) + 1)) 0 = genX ^ (n + 1) * (genY ^ (n + 2))⁻¹ := by
    dsimp only [akbulutKirby, Matrix.cons_val_zero]
    have h1 : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
    have h2 : ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) := by push_cast; omega
    rw [h1, h2, zpow_natCast, zpow_natCast]
  have hRel1 : (akbulutKirby ((n : ℤ) + 1)) 1 = evalWord akRel1W :=
    (eval_akRel1W ((n : ℤ) + 1)).symm
  rw [foxDetAb_two, hRel0, hRel1,
    foxDerivAb_mul, foxDerivAb_mul,
    (foxDerivAb_genX_pow (n + 1)).1, (foxDerivAb_genX_pow (n + 1)).2,
    (foxDerivAb_genY_inv_pow (n + 2)).1, (foxDerivAb_genY_inv_pow (n + 2)).2,
    foxDerivAb_akRel1.1, foxDerivAb_akRel1.2,
    abOf_eq_single, abHom_genX_pow (n + 1)]
  simp only [mul_zero, add_zero, zero_add, mul_neg]
  cases n with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, Finset.sum_range_succ,
      zero_add, Nat.cast_zero, Nat.cast_one]
    dsimp only [akDetList, toAb2]
    simp only [sub_eq_add_neg, add_mul, mul_add, neg_mul, mul_neg, neg_add, neg_neg,
      MonoidAlgebra.single_mul_single, abPt_mul, mul_one, add_zero, zero_add]
    have hNeg22 : MonoidAlgebra.single (abPt 2 (-2)) (-1 : ℤ) =
        -MonoidAlgebra.single (abPt 2 (-2)) 1 := by
      apply MonoidAlgebra.ext; ext x; simp [MonoidAlgebra.coeff_single]
    rw [hNeg22]
    norm_num
    abel
  | succ m =>
    let Sx : ℕ → AbGroupRing 2 := fun K =>
      ∑ i ∈ Finset.range K, MonoidAlgebra.single (abPt i 0) 1
    let Sy : ℕ → AbGroupRing 2 := fun K =>
      ∑ j ∈ Finset.range K, MonoidAlgebra.single (abPt 0 (-((j : ℤ) + 1))) 1
    have hTelX : ∀ K : ℕ,
        Sx (K + 1) * (MonoidAlgebra.single (abPt 1 0) 1 - MonoidAlgebra.single (abPt 2 0) 1) =
          MonoidAlgebra.single (abPt 1 0) 1 - MonoidAlgebra.single (abPt ((K : ℤ) + 2) 0) 1 := by
      intro K
      induction K with
      | zero =>
        dsimp only [one_mul, Sx]
        simp only [one_mul, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add, mul_sub,
          MonoidAlgebra.single_mul_single, abPt_mul]
      | succ k ih =>
        have hStep : Sx (k + 2) = Sx (k + 1) + MonoidAlgebra.single (abPt ((k : ℤ) + 1) 0) 1 := by
          dsimp only [one_mul, Sx]; rw [Finset.sum_range_succ]; push_cast; rfl
        rw [hStep, add_mul, ih, mul_sub, MonoidAlgebra.single_mul_single,
          MonoidAlgebra.single_mul_single, abPt_mul, abPt_mul]
        have h1 : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by omega
        have h2 : (k : ℤ) + 1 + 2 = ((k + 1 : ℕ) : ℤ) + 2 := by push_cast; omega
        have h3 : (0 : ℤ) + 0 = 0 := rfl
        rw [h1, h2, h3]; norm_num
    have hHorizX :
        Sx (m + 2) * MonoidAlgebra.single (abPt 1 (-1)) 1 =
          MonoidAlgebra.single (abPt 1 (-1)) 1 - toAb2 (akHorizList m 2) +
            MonoidAlgebra.single (abPt ((m : ℤ) + 2) (-1)) 1 := by
      rw [toAb2_akHorizList, sub_neg_eq_add]
      dsimp only [Sx]
      rw [Finset.sum_range_succ, add_mul, Finset.sum_range_succ', add_mul, Finset.sum_mul]
      simp only [MonoidAlgebra.single_mul_single, abPt_mul, Nat.cast_zero, zero_add,
        one_mul]
      have hTop : ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 2 := by push_cast; omega
      have hSumEq :
          (∑ k ∈ Finset.range m, MonoidAlgebra.single (abPt (((k + 1 : ℕ) : ℤ) + 1) (-1)) (1 : ℤ)) =
            ∑ i ∈ Finset.range m, MonoidAlgebra.single (abPt (2 + (i : ℤ)) (-1)) 1 := by
        refine Finset.sum_congr rfl fun i _ => by
          have hi : ((i + 1 : ℕ) : ℤ) + 1 = 2 + (i : ℤ) := by push_cast; omega
          rw [hi]
      rw [hTop, hSumEq]; abel
    have hTelY : ∀ (A : ℤ) (K : ℕ),
        (MonoidAlgebra.single (abPt A 0) 1 * Sy (K + 1)) *
          (MonoidAlgebra.single (abPt 0 0) 1 - MonoidAlgebra.single (abPt 1 0) 1 +
            MonoidAlgebra.single (abPt 1 1) 1) =
          (∑ j ∈ Finset.range (K + 1), MonoidAlgebra.single (abPt A (-((j : ℤ) + 1))) 1) +
            MonoidAlgebra.single (abPt (A + 1) 0) 1 -
            MonoidAlgebra.single (abPt (A + 1) (-((K : ℤ) + 1))) 1 := by
      intro A K
      induction K with
      | zero =>
        dsimp only [Sy]
        simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add, mul_add,
          mul_sub, MonoidAlgebra.single_mul_single, abPt_mul, add_zero, one_mul]
        have h0 : (-1 : ℤ) + 1 = 0 := by omega
        rw [h0]; abel
      | succ k ih =>
        have hSyStep :
            MonoidAlgebra.single (abPt A 0) 1 * Sy (k + 2) =
              MonoidAlgebra.single (abPt A 0) 1 * Sy (k + 1) +
                MonoidAlgebra.single (abPt A (-(((k + 1 : ℕ) : ℤ) + 1))) 1 := by
          dsimp only [Sy]
          rw [Finset.sum_range_succ, mul_add, MonoidAlgebra.single_mul_single, abPt_mul,
            add_zero, zero_add, one_mul]
        rw [hSyStep, add_mul, ih]
        conv_rhs => rw [Finset.sum_range_succ]
        simp only [mul_add, mul_sub, MonoidAlgebra.single_mul_single, abPt_mul,
          add_zero, one_mul]
        have hb : -(((k + 1 : ℕ) : ℤ) + 1) + 1 = -((k : ℤ) + 1) := by push_cast; omega
        rw [hb]; abel
    have hVertY :
        (∑ j ∈ Finset.range (m + 3),
          MonoidAlgebra.single (abPt (((m + 1 : ℕ) : ℤ) + 1) (-((j : ℤ) + 1))) (1 : ℤ)) =
          MonoidAlgebra.single (abPt ((m : ℤ) + 2) (-1)) 1 +
            toAb2 (akVertList ((m : ℤ) + 2) (m + 2) (-((m : ℤ) + 3))) := by
      rw [toAb2_akVertList, Finset.sum_range_succ']
      have hA : ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 2 := by push_cast; omega
      rw [hA, add_comm]
      congr 1
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjLt : j < m + 2 := Finset.mem_range.mp hj
      have hSubCast : -((((m + 2 - 1 - j : ℕ) + 1 : ℕ) : ℤ) + 1) = -((m : ℤ) + 3) + (j : ℤ) := by
        push_cast; omega
      rw [hSubCast]
    change Sx (m + 2) *
        (MonoidAlgebra.single (abPt 1 0) 1 - MonoidAlgebra.single (abPt 2 0) 1 -
          MonoidAlgebra.single (abPt 1 (-1)) 1) -
      -(MonoidAlgebra.single (abPt (((m + 1 : ℕ) : ℤ) + 1) 0) 1 * Sy (m + 3)) *
        (MonoidAlgebra.single (abPt 0 0) 1 - MonoidAlgebra.single (abPt 1 0) 1 +
          MonoidAlgebra.single (abPt 1 1) 1) = _
    have hSubMul :
        Sx (m + 2) *
          (MonoidAlgebra.single (abPt 1 0) 1 - MonoidAlgebra.single (abPt 2 0) 1 -
            MonoidAlgebra.single (abPt 1 (-1)) 1) =
          Sx (m + 2) * (MonoidAlgebra.single (abPt 1 0) 1 - MonoidAlgebra.single (abPt 2 0) 1) -
            Sx (m + 2) * MonoidAlgebra.single (abPt 1 (-1)) 1 := mul_sub _ _ _
    rw [hSubMul, neg_mul, sub_neg_eq_add, hTelX (m + 1), hHorizX, hTelY _ (m + 2), hVertY]
    dsimp only [akDetList, toAb2]
    rw [toAb2_append, toAb2_append]
    dsimp only [toAb2]
    have hNeg1m1 : MonoidAlgebra.single (abPt 1 (-1)) (-1 : ℤ) =
        -MonoidAlgebra.single (abPt 1 (-1)) 1 := by
      apply MonoidAlgebra.ext; ext x; simp [MonoidAlgebra.coeff_single]
    have hNegEnd :
        MonoidAlgebra.single (abPt ((m : ℤ) + 3) (-((m : ℤ) + 3))) (-1 : ℤ) =
          -MonoidAlgebra.single (abPt ((m : ℤ) + 3) (-((m : ℤ) + 3))) 1 := by
      apply MonoidAlgebra.ext; ext x; simp [MonoidAlgebra.coeff_single]
    rw [hNeg1m1, hNegEnd, add_zero]
    have hA2 : ((m + 1 : ℕ) : ℤ) + 2 = (m : ℤ) + 3 := by push_cast; omega
    have hA1 : ((m + 1 : ℕ) : ℤ) + 1 + 1 = (m : ℤ) + 3 := by push_cast; omega
    have hB1 : -(((m + 2 : ℕ) : ℤ) + 1) = -((m : ℤ) + 3) := by push_cast; omega
    rw [hA2, hA1, hB1]
    abel

/-- **Exact Closed-Form Fox Determinant `L¹` Norm Across the Akbulut–Kirby Tower `AK(n + 1)`**:
For every natural number `n : ℕ`, `l1Norm (foxDetAb (akbulutKirby ((n : ℤ) + 1))) = 2 * n + 3`. -/
theorem l1Norm_foxDetAb_akbulutKirby_succ (n : ℕ) :
    l1Norm (foxDetAb (akbulutKirby ((n : ℤ) + 1))) = 2 * n + 3 := by
  rw [foxDetAb_akbulutKirby_succ_eq_toAb2,
    l1Norm_toAb2_of_isCanonical (isCanonicalLaurent_akDetList n),
    laurentL1_akDetList]

theorem l1Norm_foxDetAb_akbulutKirby_three :
    l1Norm (foxDetAb (akbulutKirby 3)) = 7 :=
  l1Norm_foxDetAb_akbulutKirby_succ 2

/-- **Stabilized Two-Sided Nielsen Non-Trivializability Across the Entire `AK(n + 1)` Tower**:
For every `n s : ℕ` and every `φ : MulAut (FreeGroup (Fin (2 + s)))`,
`stabilizeIter s (akbulutKirby ((n : ℤ) + 1))` is **not** two-sided Nielsen-equivalent to
`applyAut φ (trivialPresentation (2 + s))`. -/
theorem not_twoSidedNielsenEquiv_stabilizeIter_akbulutKirby_succ (n s : ℕ)
    (φ : MulAut (FreeGroup (Fin (2 + s)))) :
    ¬ TwoSidedNielsenEquiv (stabilizeIter s (akbulutKirby ((n : ℤ) + 1)))
        (applyAut φ (trivialPresentation (2 + s))) := by
  refine not_twoSidedNielsenEquiv_stabilizeIter_applyAut_trivialPresentation ?_ s φ
  rw [l1Norm_foxDetAb_akbulutKirby_succ]
  omega

/-- **Unbounded Rank-2 `AC3` Conjugation-Work Growth on the Akbulut–Kirby Tower `AK(n + 1)`**:
Every rank-2 `ACPath` from `akbulutKirby ((n : ℤ) + 1)` to `applyAut φ (trivialPresentation 2)`
(`∀ φ : MulAut (FreeGroup (Fin 2))`) must expend passive-relator `AC3` Fox-derivative work
`ac3FoxWork path ≥ n + 1` (`≥ 3` at `AK(3)`). -/
theorem ac3FoxWork_ge_akbulutKirby_succ (n : ℕ) (φ : MulAut (FreeGroup (Fin 2)))
    (path : ACPath (akbulutKirby ((n : ℤ) + 1)) (applyAut φ (trivialPresentation 2))) :
    n + 1 ≤ ac3FoxWork path := by
  have h := l1Norm_foxDetAb_le_one_add_two_mul_ac3FoxWork φ path
  rw [l1Norm_foxDetAb_akbulutKirby_succ] at h
  omega

theorem ac3FoxWork_ge_three_akbulutKirby_three (φ : MulAut (FreeGroup (Fin 2)))
    (path : ACPath (akbulutKirby 3) (applyAut φ (trivialPresentation 2))) :
    3 ≤ ac3FoxWork path :=
  ac3FoxWork_ge_akbulutKirby_succ 2 φ path

end
end TruthMines.AndrewsCurtisConjecture
