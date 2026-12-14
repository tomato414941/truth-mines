import TruthMines.AndrewsCurtisConjecture.FoxRankTwoConjugationBounds

/-!
# Verified Computable Rank-2 Fox-Laurent Evaluator (`Laurent2 → AbGroupRing 2`)

Constructs a computable sorted 2-variable Laurent polynomial evaluator `evalFoxDet2` on `WordTwo`
pairs together with semantic soundness bridges (`foxDetAb_eq_toAb2_evalFoxDet2`,
`l1Norm_toAb2_of_isCanonical`, `newtonSpan_zero_toAb2_of_isCanonical`,
`newtonSpan_one_toAb2_of_isCanonical`) into `AbGroupRing 2`.
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

/-- Explicit 2D lattice point `(a, b) ∈ Multiplicative (Fin 2 → ℤ)`. -/
def abPt (a b : ℤ) : AbGroup 2 :=
  Multiplicative.ofAdd ![a, b]

@[simp] lemma abCoord_zero_abPt (a b : ℤ) : abCoord 0 (abPt a b) = a := rfl
@[simp] lemma abCoord_one_abPt (a b : ℤ) : abCoord 1 (abPt a b) = b := rfl

lemma abPt_inj {a₁ b₁ a₂ b₂ : ℤ} (h : abPt a₁ b₁ = abPt a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨congrArg (abCoord 0) h, congrArg (abCoord 1) h⟩

lemma abPt_zero_zero : abPt 0 0 = 1 := by
  apply Multiplicative.toAdd.injective
  funext i; fin_cases i <;> rfl

lemma abPt_mul (a₁ b₁ a₂ b₂ : ℤ) :
    abPt a₁ b₁ * abPt a₂ b₂ = abPt (a₁ + a₂) (b₁ + b₂) := by
  apply Multiplicative.toAdd.injective
  funext i; fin_cases i <;> rfl

lemma abHom_two_genX : abHom 2 genX = abPt 1 0 := by
  apply Multiplicative.toAdd.injective
  funext i; fin_cases i <;> rfl

lemma abHom_two_genY : abHom 2 genY = abPt 0 1 := by
  apply Multiplicative.toAdd.injective
  funext i; fin_cases i <;> rfl

lemma abHom_two_genX_inv : abHom 2 genX⁻¹ = abPt (-1) 0 := by
  rw [map_inv]
  apply mul_left_cancel (a := abHom 2 genX)
  rw [mul_inv_cancel, abHom_two_genX, abPt_mul]
  simpa using abPt_zero_zero.symm

lemma abHom_two_genY_inv : abHom 2 genY⁻¹ = abPt 0 (-1) := by
  rw [map_inv]
  apply mul_left_cancel (a := abHom 2 genY)
  rw [mul_inv_cancel, abHom_two_genY, abPt_mul]
  simpa using abPt_zero_zero.symm

/-- Computable 2-variable Laurent polynomial represented as `List ((ℤ × ℤ) × ℤ)`. -/
abbrev Laurent2 := List ((ℤ × ℤ) × ℤ)

def lexLt2 (p q : ℤ × ℤ) : Bool :=
  decide (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2))

def laurentInsert (m : ℤ × ℤ) (c : ℤ) : Laurent2 → Laurent2
  | [] => if c = 0 then [] else [(m, c)]
  | (k, v) :: rest =>
    if lexLt2 m k then
      if c = 0 then (k, v) :: rest else (m, c) :: (k, v) :: rest
    else if m = k then
      if c + v = 0 then rest else (k, c + v) :: rest
    else
      (k, v) :: laurentInsert m c rest

def laurentAdd : Laurent2 → Laurent2 → Laurent2
  | [], q => q
  | (m, c) :: rest, q => laurentInsert m c (laurentAdd rest q)

def laurentScale (s : ℤ × ℤ) (c₀ : ℤ) (p : Laurent2) : Laurent2 :=
  p.foldr (fun (m, c) acc => laurentInsert (s.1 + m.1, s.2 + m.2) (c₀ * c) acc) []

def laurentSub (p q : Laurent2) : Laurent2 :=
  laurentAdd p (laurentScale (0, 0) (-1) q)

def laurentMul : Laurent2 → Laurent2 → Laurent2
  | [], _ => []
  | (m, c) :: rest, q => laurentAdd (laurentScale m c q) (laurentMul rest q)

/-- Computable `(ab(w), ∂_x w, ∂_y w)` on `WordTwo`. -/
def evalWordFox2 : WordTwo → (ℤ × ℤ) × Laurent2 × Laurent2
  | [] => ((0, 0), [], [])
  | l :: tl =>
    let (eTl, dxTl, dyTl) := evalWordFox2 tl
    match l with
    | (false, true) =>
      ((1 + eTl.1, eTl.2),
       laurentInsert (0, 0) 1 (laurentScale (1, 0) 1 dxTl),
       laurentScale (1, 0) 1 dyTl)
    | (false, false) =>
      ((-1 + eTl.1, eTl.2),
       laurentInsert (-1, 0) (-1) (laurentScale (-1, 0) 1 dxTl),
       laurentScale (-1, 0) 1 dyTl)
    | (true, true) =>
      ((eTl.1, 1 + eTl.2),
       laurentScale (0, 1) 1 dxTl,
       laurentInsert (0, 0) 1 (laurentScale (0, 1) 1 dyTl))
    | (true, false) =>
      ((eTl.1, -1 + eTl.2),
       laurentScale (0, -1) 1 dxTl,
       laurentInsert (0, -1) (-1) (laurentScale (0, -1) 1 dyTl))

def evalFoxDet2 (w0 w1 : WordTwo) : Laurent2 :=
  let (_, d0x, d0y) := evalWordFox2 w0
  let (_, d1x, d1y) := evalWordFox2 w1
  laurentSub (laurentMul d0x d1y) (laurentMul d0y d1x)

/-- Strict canonical check: strictly increasing `lexLt2` keys and all coefficients non-zero. -/
def isCanonicalLaurent : Laurent2 → Bool
  | [] => true
  | [(_, c)] => decide (c ≠ 0)
  | (k₁, c₁) :: (k₂, c₂) :: rest =>
    decide (c₁ ≠ 0) && lexLt2 k₁ k₂ && isCanonicalLaurent ((k₂, c₂) :: rest)

def laurentL1 : Laurent2 → ℕ
  | [] => 0
  | (_, c) :: rest => c.natAbs + laurentL1 rest

def laurentSpanCoord (proj : ℤ × ℤ → ℤ) : Laurent2 → ℕ
  | [] => 0
  | (k, _) :: rest =>
    let mn := rest.foldl (fun acc (m, _) => min acc (proj m)) (proj k)
    let mx := rest.foldl (fun acc (m, _) => max acc (proj m)) (proj k)
    Int.toNat (mx - mn)

noncomputable section

/-- Semantic interpretation `Laurent2 → AbGroupRing 2`. -/
def toAb2 : Laurent2 → AbGroupRing 2
  | [] => 0
  | (m, c) :: rest => MonoidAlgebra.single (abPt m.1 m.2) c + toAb2 rest

lemma toAb2_insert (m : ℤ × ℤ) (c : ℤ) (p : Laurent2) :
    toAb2 (laurentInsert m c p) = MonoidAlgebra.single (abPt m.1 m.2) c + toAb2 p := by
  induction p with
  | nil =>
    dsimp only [laurentInsert]
    by_cases hc : c = 0
    · subst hc; simp [toAb2]
    · simp [toAb2, hc]
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    dsimp only [laurentInsert]
    by_cases hLt : lexLt2 m k = true
    · rw [ite_eq_left hLt]
      by_cases hc : c = 0
      · subst hc; simp [toAb2]
      · simp [toAb2, hc]
    · rw [ite_eq_right hLt]
      by_cases hEq : m = k
      · subst hEq
        rw [ite_eq_left rfl]
        by_cases hcv : c + v = 0
        · rw [ite_eq_left hcv]
          dsimp only [toAb2]
          rw [← add_assoc, ← MonoidAlgebra.single_add, hcv, MonoidAlgebra.single_zero, zero_add]
        · rw [ite_eq_right hcv]
          dsimp only [toAb2]
          rw [← add_assoc, ← MonoidAlgebra.single_add]
      · rw [ite_eq_right hEq]
        dsimp only [toAb2]
        rw [ih]
        abel

lemma toAb2_add (p q : Laurent2) :
    toAb2 (laurentAdd p q) = toAb2 p + toAb2 q := by
  induction p with
  | nil => simp [laurentAdd, toAb2]
  | cons mc rest ih =>
    rcases mc with ⟨m, c⟩
    simp only [laurentAdd, toAb2, toAb2_insert, ih, add_assoc]

lemma toAb2_scale (s : ℤ × ℤ) (c₀ : ℤ) (p : Laurent2) :
    toAb2 (laurentScale s c₀ p) = MonoidAlgebra.single (abPt s.1 s.2) c₀ * toAb2 p := by
  induction p with
  | nil => simp [laurentScale, toAb2]
  | cons mc rest ih =>
    rcases mc with ⟨m, c⟩
    dsimp only [laurentScale, List.foldr, toAb2]
    rw [toAb2_insert]
    change MonoidAlgebra.single (abPt (s.1 + m.1) (s.2 + m.2)) (c₀ * c) +
      toAb2 (laurentScale s c₀ rest) = _
    rw [ih, mul_add, MonoidAlgebra.single_mul_single, abPt_mul]

lemma toAb2_sub (p q : Laurent2) :
    toAb2 (laurentSub p q) = toAb2 p - toAb2 q := by
  unfold laurentSub
  rw [toAb2_add, toAb2_scale, abPt_zero_zero]
  have hNeg : MonoidAlgebra.single (1 : AbGroup 2) (-1 : ℤ) = -1 := by
    apply MonoidAlgebra.ext; ext x
    simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single]
  rw [hNeg, neg_one_mul, sub_eq_add_neg]

lemma toAb2_mul (p q : Laurent2) :
    toAb2 (laurentMul p q) = toAb2 p * toAb2 q := by
  induction p with
  | nil => simp [laurentMul, toAb2]
  | cons mc rest ih =>
    rcases mc with ⟨m, c⟩
    simp only [laurentMul, toAb2, toAb2_add, toAb2_scale, ih, add_mul]

lemma evalWordFox2_sound (w : WordTwo) :
    abHom 2 (evalWord w) = abPt (evalWordFox2 w).1.1 (evalWordFox2 w).1.2 ∧
    foxDerivAb 0 (evalWord w) = toAb2 (evalWordFox2 w).2.1 ∧
    foxDerivAb 1 (evalWord w) = toAb2 (evalWordFox2 w).2.2 := by
  induction w with
  | nil =>
    simp [evalWord, evalWordFox2, toAb2, abPt_zero_zero]
  | cons l tl ih =>
    rcases ih with ⟨hAb, hDx, hDy⟩
    rcases l with ⟨bG, bS⟩
    cases bG <;> cases bS
    · rw [evalWord_cons_letXi]
      dsimp only [evalWordFox2]
      refine ⟨?_, ?_, ?_⟩
      · rw [map_mul, abHom_two_genX_inv, hAb, abPt_mul, zero_add]
      · rw [foxDerivAb_mul, foxDerivAb_inv, hDx, toAb2_insert, toAb2_scale]
        have hGen : foxDerivAb 0 (genX : FreeGroup (Fin 2)) = 1 := foxDerivAb_of 0 0
        rw [hGen, mul_one, abOf_eq_single, abHom_two_genX_inv]
        have hNeg : -(MonoidAlgebra.single (abPt (-1) 0) 1) =
            MonoidAlgebra.single (abPt (-1) 0) (-1) := by
          apply MonoidAlgebra.ext; ext x; simp [MonoidAlgebra.coeff_single]
        rw [hNeg]
      · rw [foxDerivAb_mul, foxDerivAb_inv, hDy, toAb2_scale]
        have hGen : foxDerivAb 1 (genX : FreeGroup (Fin 2)) = 0 := foxDerivAb_of 1 0
        rw [hGen, mul_zero, neg_zero, zero_add, abOf_eq_single, abHom_two_genX_inv]
    · rw [evalWord_cons_letX]
      dsimp only [evalWordFox2]
      refine ⟨?_, ?_, ?_⟩
      · rw [map_mul, abHom_two_genX, hAb, abPt_mul, zero_add]
      · rw [foxDerivAb_mul, hDx, toAb2_insert, toAb2_scale, abPt_zero_zero, ← MonoidAlgebra.one_def]
        have hGen : foxDerivAb 0 (genX : FreeGroup (Fin 2)) = 1 := foxDerivAb_of 0 0
        rw [hGen, abOf_eq_single, abHom_two_genX]
      · rw [foxDerivAb_mul, hDy, toAb2_scale]
        have hGen : foxDerivAb 1 (genX : FreeGroup (Fin 2)) = 0 := foxDerivAb_of 1 0
        rw [hGen, zero_add, abOf_eq_single, abHom_two_genX]
    · rw [evalWord_cons_letYi]
      dsimp only [evalWordFox2]
      refine ⟨?_, ?_, ?_⟩
      · rw [map_mul, abHom_two_genY_inv, hAb, abPt_mul, zero_add]
      · rw [foxDerivAb_mul, foxDerivAb_inv, hDx, toAb2_scale]
        have hGen : foxDerivAb 0 (genY : FreeGroup (Fin 2)) = 0 := foxDerivAb_of 0 1
        rw [hGen, mul_zero, neg_zero, zero_add, abOf_eq_single, abHom_two_genY_inv]
      · rw [foxDerivAb_mul, foxDerivAb_inv, hDy, toAb2_insert, toAb2_scale]
        have hGen : foxDerivAb 1 (genY : FreeGroup (Fin 2)) = 1 := foxDerivAb_of 1 1
        rw [hGen, mul_one, abOf_eq_single, abHom_two_genY_inv]
        have hNeg : -(MonoidAlgebra.single (abPt 0 (-1)) 1) =
            MonoidAlgebra.single (abPt 0 (-1)) (-1) := by
          apply MonoidAlgebra.ext; ext x; simp [MonoidAlgebra.coeff_single]
        rw [hNeg]
    · rw [evalWord_cons_letY]
      dsimp only [evalWordFox2]
      refine ⟨?_, ?_, ?_⟩
      · rw [map_mul, abHom_two_genY, hAb, abPt_mul, zero_add]
      · rw [foxDerivAb_mul, hDx, toAb2_scale]
        have hGen : foxDerivAb 0 (genY : FreeGroup (Fin 2)) = 0 := foxDerivAb_of 0 1
        rw [hGen, zero_add, abOf_eq_single, abHom_two_genY]
      · rw [foxDerivAb_mul, hDy, toAb2_insert, toAb2_scale, abPt_zero_zero, ← MonoidAlgebra.one_def]
        have hGen : foxDerivAb 1 (genY : FreeGroup (Fin 2)) = 1 := foxDerivAb_of 1 1
        rw [hGen, abOf_eq_single, abHom_two_genY]

theorem foxDetAb_eq_toAb2_evalFoxDet2 {P : BalancedPresentation 2} {w0 w1 : WordTwo}
    (hw0 : evalWord w0 = P 0) (hw1 : evalWord w1 = P 1) :
    foxDetAb P = toAb2 (evalFoxDet2 w0 w1) := by
  rw [foxDetAb_two, ← hw0, ← hw1]
  rcases evalWordFox2_sound w0 with ⟨_, h0x, h0y⟩
  rcases evalWordFox2_sound w1 with ⟨_, h1x, h1y⟩
  unfold evalFoxDet2
  rw [toAb2_sub, toAb2_mul, toAb2_mul, h0x, h0y, h1x, h1y]

private lemma lexLt2_trans {a b c : ℤ × ℤ}
    (h1 : lexLt2 a b = true) (h2 : lexLt2 b c = true) : lexLt2 a c = true := by
  simp only [lexLt2, decide_eq_true_eq] at h1 h2 ⊢; omega

private lemma lexLt2_ne {a b : ℤ × ℤ} (h : lexLt2 a b = true) : a ≠ b := by
  simp only [lexLt2, decide_eq_true_eq] at h
  intro hEq; rw [hEq] at h; omega

private lemma isCanonical_head_lt_all :
    ∀ {m : ℤ × ℤ} {c : ℤ} {rest : Laurent2},
      isCanonicalLaurent ((m, c) :: rest) = true →
      c ≠ 0 ∧ isCanonicalLaurent rest = true ∧ ∀ p ∈ rest, lexLt2 m p.1 = true
  | _, c, [], h => by
    simp only [isCanonicalLaurent, decide_eq_true_eq] at h
    exact ⟨h, rfl, fun _ hp => nomatch hp⟩
  | _, c, (k, v) :: _, h => by
    simp only [isCanonicalLaurent, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hc, hmk⟩, hRest⟩
    rcases isCanonical_head_lt_all hRest with ⟨_, _, hAllTl⟩
    refine ⟨hc, hRest, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hpTl
    · exact hmk
    · exact lexLt2_trans hmk (hAllTl p hpTl)

private lemma coeff_toAb2_eq_zero_of_forall_ne {x : AbGroup 2} :
    ∀ (l : Laurent2), (∀ p ∈ l, abPt p.1.1 p.1.2 ≠ x) → (toAb2 l).coeff x = 0
  | [], _ => rfl
  | (m, c) :: rest, h => by
    dsimp only [toAb2]
    have hmNe : abPt m.1 m.2 ≠ x := h (m, c) (List.mem_cons_self ..)
    have hRest := coeff_toAb2_eq_zero_of_forall_ne rest fun p hp =>
      h p (List.mem_cons_of_mem _ hp)
    simp [MonoidAlgebra.coeff_single, hmNe, hRest]

private lemma support_toAb2_of_isCanonical :
    ∀ {l : Laurent2}, isCanonicalLaurent l = true →
      (toAb2 l).coeff.support = (l.map fun (m, _) => abPt m.1 m.2).toFinset
  | [], _ => by simp [toAb2]
  | (m, c) :: rest, h => by
    classical
    rcases isCanonical_head_lt_all h with ⟨hc, hRest, hLt⟩
    have ih := support_toAb2_of_isCanonical hRest
    have hNotInRest : ∀ p ∈ rest, abPt p.1.1 p.1.2 ≠ abPt m.1 m.2 := by
      intro p hp hEq
      have h12 := abPt_inj hEq
      exact lexLt2_ne (hLt p hp) (Prod.ext h12.1 h12.2).symm
    have hZeroAtM : (toAb2 rest).coeff (abPt m.1 m.2) = 0 :=
      coeff_toAb2_eq_zero_of_forall_ne rest hNotInRest
    ext x
    simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, Finsupp.mem_support_iff]
    by_cases hx : x = abPt m.1 m.2
    · subst hx
      simp [toAb2, MonoidAlgebra.coeff_single, hZeroAtM, hc]
    · have hAdd : (toAb2 ((m, c) :: rest)).coeff x = (toAb2 rest).coeff x := by
        dsimp only [toAb2]
        simp [MonoidAlgebra.coeff_single, Ne.symm hx]
      rw [hAdd, ← Finsupp.mem_support_iff, ih]
      simp [hx]

theorem l1Norm_toAb2_of_isCanonical :
    ∀ {l : Laurent2}, isCanonicalLaurent l = true → l1Norm (toAb2 l) = laurentL1 l
  | [], _ => by simp [toAb2, laurentL1]
  | (m, c) :: rest, h => by
    classical
    rcases isCanonical_head_lt_all h with ⟨_, hRest, hLt⟩
    have hNotInRest : ∀ p ∈ rest, abPt p.1.1 p.1.2 ≠ abPt m.1 m.2 := by
      intro p hp hEq
      have h12 := abPt_inj hEq
      exact lexLt2_ne (hLt p hp) (Prod.ext h12.1 h12.2).symm
    have hNotMemFinset : abPt m.1 m.2 ∉ (rest.map fun (p, _) => abPt p.1 p.2).toFinset := by
      simp only [List.mem_toFinset, List.mem_map, not_exists, not_and]
      rintro ⟨k, v⟩ hkv hEq
      exact hNotInRest (k, v) hkv hEq
    unfold l1Norm
    rw [support_toAb2_of_isCanonical h]
    simp only [List.map_cons, List.toFinset_cons]
    rw [Finset.sum_insert hNotMemFinset]
    have hHeadCoeff : (toAb2 ((m, c) :: rest)).coeff (abPt m.1 m.2) = c := by
      dsimp only [toAb2]
      have hZ := coeff_toAb2_eq_zero_of_forall_ne rest hNotInRest
      simp [MonoidAlgebra.coeff_single, hZ]
    have hTailEq :
        (∑ x ∈ (rest.map fun (p, _) => abPt p.1 p.2).toFinset,
          ((toAb2 ((m, c) :: rest)).coeff x).natAbs) =
        l1Norm (toAb2 rest) := by
      unfold l1Norm
      rw [support_toAb2_of_isCanonical hRest]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxNe : x ≠ abPt m.1 m.2 := fun hEq => hNotMemFinset (hEq ▸ hx)
      dsimp only [toAb2]
      simp [MonoidAlgebra.coeff_single, Ne.symm hxNe]
    rw [hHeadCoeff, hTailEq, l1Norm_toAb2_of_isCanonical hRest]
    rfl

private lemma foldl_min_le_all (proj : ℤ × ℤ → ℤ) :
    ∀ (rest : Laurent2) (init : ℤ),
      (rest.foldl (fun acc (m, _) => min acc (proj m)) init ≤ init) ∧
      (∀ p ∈ rest, rest.foldl (fun acc (m, _) => min acc (proj m)) init ≤ proj p.1) ∧
      (rest.foldl (fun acc (m, _) => min acc (proj m)) init = init ∨
        ∃ p ∈ rest, rest.foldl (fun acc (m, _) => min acc (proj m)) init = proj p.1)
  | [], init => by simp
  | (k, v) :: tl, init => by
    dsimp only [List.foldl]
    rcases foldl_min_le_all proj tl (min init (proj k)) with ⟨h1, h2, h3⟩
    refine ⟨le_trans h1 (min_le_left _ _), ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hpTl
      · exact le_trans h1 (min_le_right _ _)
      · exact h2 p hpTl
    · rcases h3 with hEq | ⟨p, hp, hEq⟩
      · by_cases hle : init ≤ proj k
        · exact Or.inl (hEq.trans (min_eq_left hle))
        · exact Or.inr ⟨(k, v), List.mem_cons_self .., hEq.trans (min_eq_right (le_of_not_ge hle))⟩
      · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hEq⟩

private lemma foldl_max_ge_all (proj : ℤ × ℤ → ℤ) :
    ∀ (rest : Laurent2) (init : ℤ),
      (init ≤ rest.foldl (fun acc (m, _) => max acc (proj m)) init) ∧
      (∀ p ∈ rest, proj p.1 ≤ rest.foldl (fun acc (m, _) => max acc (proj m)) init) ∧
      (rest.foldl (fun acc (m, _) => max acc (proj m)) init = init ∨
        ∃ p ∈ rest, rest.foldl (fun acc (m, _) => max acc (proj m)) init = proj p.1)
  | [], init => by simp
  | (k, v) :: tl, init => by
    dsimp only [List.foldl]
    rcases foldl_max_ge_all proj tl (max init (proj k)) with ⟨h1, h2, h3⟩
    refine ⟨le_trans (le_max_left _ _) h1, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hpTl
      · exact le_trans (le_max_right _ _) h1
      · exact h2 p hpTl
    · rcases h3 with hEq | ⟨p, hp, hEq⟩
      · by_cases hle : proj k ≤ init
        · exact Or.inl (hEq.trans (max_eq_left hle))
        · exact Or.inr ⟨(k, v), List.mem_cons_self .., hEq.trans (max_eq_right (le_of_not_ge hle))⟩
      · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hEq⟩

theorem newtonSpan_zero_toAb2_of_isCanonical {l : Laurent2}
    (hCan : isCanonicalLaurent l = true) :
    newtonSpan 0 (toAb2 l) = laurentSpanCoord Prod.fst l := by
  classical
  cases l with
  | nil =>
    have hSupp : (toAb2 []).coeff.support.image (abCoord 0) = ∅ := by simp [toAb2]
    rw [newtonSpan_of_support_image 0 _ hSupp]; simp [laurentSpanCoord]
  | cons kv rest =>
    rcases kv with ⟨k, v⟩
    let S : Finset ℤ := (((k, v) :: rest).map fun (m, _) => m.1).toFinset
    have hImg : (toAb2 ((k, v) :: rest)).coeff.support.image (abCoord 0) = S := by
      rw [support_toAb2_of_isCanonical hCan]
      ext z
      simp only [S, Finset.mem_image, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨x, ⟨⟨m, c⟩, hm, rfl⟩, rfl⟩; exact ⟨(m, c), hm, rfl⟩
      · rintro ⟨⟨m, c⟩, hm, rfl⟩; exact ⟨abPt m.1 m.2, ⟨(m, c), hm, rfl⟩, rfl⟩
    rw [newtonSpan_of_support_image 0 _ hImg]
    have hNon : S.Nonempty := ⟨k.1, by simp [S]⟩
    rw [dite_eq_left hNon]
    dsimp only [laurentSpanCoord]
    rcases foldl_min_le_all Prod.fst rest k.1 with ⟨hMinK, hMinAll, hMinAtt⟩
    rcases foldl_max_ge_all Prod.fst rest k.1 with ⟨hMaxK, hMaxAll, hMaxAtt⟩
    have hMaxEq : S.max' hNon = rest.foldl (fun acc (m, _) => max acc m.1) k.1 := by
      apply le_antisymm
      · refine Finset.max'_le _ _ _ fun z hz => ?_
        simp only [S, List.mem_toFinset, List.mem_map] at hz
        rcases hz with ⟨p, hp, rfl⟩
        rcases List.mem_cons.mp hp with rfl | hpTl
        · exact hMaxK
        · exact hMaxAll p hpTl
      · rcases hMaxAtt with hEq | ⟨p, hp, hEq⟩
        · rw [hEq]; exact Finset.le_max' S k.1 (by simp [S])
        · rw [hEq]; exact Finset.le_max' S p.1.1 (by
            simp only [S, List.mem_toFinset, List.mem_map]; exact ⟨p, List.mem_cons_of_mem _ hp, rfl⟩)
    have hMinEq : S.min' hNon = rest.foldl (fun acc (m, _) => min acc m.1) k.1 := by
      apply le_antisymm
      · rcases hMinAtt with hEq | ⟨p, hp, hEq⟩
        · rw [hEq]; exact Finset.min'_le S k.1 (by simp [S])
        · rw [hEq]; exact Finset.min'_le S p.1.1 (by
            simp only [S, List.mem_toFinset, List.mem_map]; exact ⟨p, List.mem_cons_of_mem _ hp, rfl⟩)
      · refine Finset.le_min' _ _ _ fun z hz => ?_
        simp only [S, List.mem_toFinset, List.mem_map] at hz
        rcases hz with ⟨p, hp, rfl⟩
        rcases List.mem_cons.mp hp with rfl | hpTl
        · exact hMinK
        · exact hMinAll p hpTl
    rw [hMaxEq, hMinEq]

theorem newtonSpan_one_toAb2_of_isCanonical {l : Laurent2}
    (hCan : isCanonicalLaurent l = true) :
    newtonSpan 1 (toAb2 l) = laurentSpanCoord Prod.snd l := by
  classical
  cases l with
  | nil =>
    have hSupp : (toAb2 []).coeff.support.image (abCoord 1) = ∅ := by simp [toAb2]
    rw [newtonSpan_of_support_image 1 _ hSupp]; simp [laurentSpanCoord]
  | cons kv rest =>
    rcases kv with ⟨k, v⟩
    let S : Finset ℤ := (((k, v) :: rest).map fun (m, _) => m.2).toFinset
    have hImg : (toAb2 ((k, v) :: rest)).coeff.support.image (abCoord 1) = S := by
      rw [support_toAb2_of_isCanonical hCan]
      ext z
      simp only [S, Finset.mem_image, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨x, ⟨⟨m, c⟩, hm, rfl⟩, rfl⟩; exact ⟨(m, c), hm, rfl⟩
      · rintro ⟨⟨m, c⟩, hm, rfl⟩; exact ⟨abPt m.1 m.2, ⟨(m, c), hm, rfl⟩, rfl⟩
    rw [newtonSpan_of_support_image 1 _ hImg]
    have hNon : S.Nonempty := ⟨k.2, by simp [S]⟩
    rw [dite_eq_left hNon]
    dsimp only [laurentSpanCoord]
    rcases foldl_min_le_all Prod.snd rest k.2 with ⟨hMinK, hMinAll, hMinAtt⟩
    rcases foldl_max_ge_all Prod.snd rest k.2 with ⟨hMaxK, hMaxAll, hMaxAtt⟩
    have hMaxEq : S.max' hNon = rest.foldl (fun acc (m, _) => max acc m.2) k.2 := by
      apply le_antisymm
      · refine Finset.max'_le _ _ _ fun z hz => ?_
        simp only [S, List.mem_toFinset, List.mem_map] at hz
        rcases hz with ⟨p, hp, rfl⟩
        rcases List.mem_cons.mp hp with rfl | hpTl
        · exact hMaxK
        · exact hMaxAll p hpTl
      · rcases hMaxAtt with hEq | ⟨p, hp, hEq⟩
        · rw [hEq]; exact Finset.le_max' S k.2 (by simp [S])
        · rw [hEq]; exact Finset.le_max' S p.1.2 (by
            simp only [S, List.mem_toFinset, List.mem_map]; exact ⟨p, List.mem_cons_of_mem _ hp, rfl⟩)
    have hMinEq : S.min' hNon = rest.foldl (fun acc (m, _) => min acc m.2) k.2 := by
      apply le_antisymm
      · rcases hMinAtt with hEq | ⟨p, hp, hEq⟩
        · rw [hEq]; exact Finset.min'_le S k.2 (by simp [S])
        · rw [hEq]; exact Finset.min'_le S p.1.2 (by
            simp only [S, List.mem_toFinset, List.mem_map]; exact ⟨p, List.mem_cons_of_mem _ hp, rfl⟩)
      · refine Finset.le_min' _ _ _ fun z hz => ?_
        simp only [S, List.mem_toFinset, List.mem_map] at hz
        rcases hz with ⟨p, hp, rfl⟩
        rcases List.mem_cons.mp hp with rfl | hpTl
        · exact hMinK
        · exact hMinAll p hpTl
    rw [hMaxEq, hMinEq]

end
end TruthMines.AndrewsCurtisConjecture
