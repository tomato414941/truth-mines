import TruthMines.AndrewsCurtisConjecture.TwistedBaumslagSolitarAndLength14Census

/-!
# Rank-2 vs. Stabilized Andrews–Curtis Theory, Icosahedral Non-Trivializability Horizons, and Complete Infinite Trivial Slices of `T(a, b; 3, 1)` and `SBM(m, n)`

This module establishes four coupled structural advances on the rank-2 vs. stabilized
Andrews–Curtis frontier, focusing on the Akbulut–Kirby series `AK(n)` (`13_1 = AK(3)`), Gaur's
fourth undecided length-14 class `X2 = T(1, 2; 3, 1)`, the four-parameter Twisted
Baumslag–Solitar Tower `T(a, b; c, d)`, and the Solitar–Burns–Macedońska Tower `SBM(m, n)`:

1. **Rank-`r` Normal-Closure Invariance, Iterated Stabilization `stabilizeIter`, and the Infinite
   2D Icosahedral Non-Trivializability Sublattice `T(5k + 1, 3m + 1; 3, 1)`**:
   - `normalClosure_eq_of_acEquiv`, `normalClosure_eq_top_of_acTrivial_stabilizeIter`:
     Proves that `ACEquiv` preserves `Subgroup.normalClosure (Set.range P)` in every rank `r : ℕ`,
     and that `ACTrivial (stabilizeIter s P)` for any stabilization count `s : ℕ` forces
     `Subgroup.normalClosure (Set.range P) = ⊤`.
   - `not_acTrivial_stabilizeIter_twistedBSTower_mod5_mod3`,
     `not_acTrivial_twistedBSTower_mod5_mod3`:
     Although every presentation in the unimodular sub-tower `T(a, b; 3, 1)` has
     `det [[3, 2], [2, 1]] = -1` (trivial abelianization `H₁ = 0`), constructs an explicit
     non-trivial homomorphism into `Equiv.Perm (Fin 5)` sending `x ↦ (0 1 2 3 4)` and
     `y ↦ (1 2 4)` (`A₅`) to prove `¬ ACTrivial (stabilizeIter s (twistedBSTower (5*k + 1) (3*m + 1) 3 1))`
     for all `k m : ℤ` and every stabilization count `s : ℕ`.

2. **Universal 1-Stabilized `MulAut (FreeGroup (Fin 2))`-Invariance Without Generator Renaming,
   `AK(n)` Parametric Trivial-Group Theorem, and 1-Stabilized Collapse of Gaur's `X2` Orbit**:
   - `acEquiv_stabilizePresentation_applyAut_of_normalClosure_eq_top`:
     Proves via 3-generator temporary-register substitution (`x → z → x y` and `x → z, y → x, z → y`)
     and Nielsen's Rank-2 Generation Theorem (`nielsenAutF2_eq_top`) that for **every** balanced
     2-generator presentation `P : BalancedPresentation 2` of the trivial group
     (`Subgroup.normalClosure (Set.range P) = ⊤`) and **every** `φ : MulAut (FreeGroup (Fin 2))`,
     `ACEquiv (stabilizePresentation (applyAut φ P)) (stabilizePresentation P)` holds in pure
     unrenamed `ACEquiv` on `BalancedPresentation 3`.
   - `normalClosure_akbulutKirby_eq_top`, `acEquiv_stabilizePresentation_applyAut_akbulutKirby`:
     Proves algebraically for every integer `n : ℤ` that `akbulutKirby n` (`AK(3) = akbulutKirby 3`)
     presents the trivial group and satisfies 1-stabilized `MulAut (FreeGroup (Fin 2))`-invariance.
   - `normalClosure_length14CensusX2_eq_top`,
     `acEquiv_stabilizePresentation_applyAut_length14CensusX2`:
     Certifies in pure kernel `Bool` arithmetic (`checkNCDag`, zero `native_decide`) that
     `X2 = T(1, 2; 3, 1)` presents the trivial group, and deduces that all `Aut(F₂)` images of
     `X2` (including all 4 presentations of Gaur's undecided `X2` block) collapse into a single
     `AC₃` equivalence class after **1 stabilization** — proving that any invariant separating
     `X2` from `autInvertX X2` or `autSwap X2` in rank 2 must vanish upon 1-stabilization.

3. **Complete Infinite Unstabilized Rank-2 `ACTrivial` Crosses of `T(a, b; 3, 1)` and `SBM(m, n)`**:
   - `acEquiv_twistedBSTower_neg_one_left_step`, `acEquiv_twistedBSTower_neg_one_left_const`,
     `acEquiv_twistedBSTower_zero_left_step_two`:
     Proves universal `b`-independence `T(-1, b₁; 3, d) ~_{AC} T(-1, b₂; 3, d)` (`∀ b₁ b₂ d : ℤ`)
     and universal `b`-periodicity `T(0, b + 2; c, d) ~_{AC} T(0, b; c, d)` (`∀ b c d : ℤ`).
   - `acTrivial_twistedBSTower_zero_left`, `acTrivial_twistedBSTower_neg_three_left`,
     `acTrivial_twistedBSTower_neg_one_left`, `acTrivial_twistedBSTower_neg_two_left`:
     Proves unstabilized rank-2 `ACTrivial` along **all four vertical lines**
     `a ∈ {-3, -2, -1, 0}` (`∀ b : ℤ`) alongside `b ∈ {-1, 0}` (`∀ a : ℤ`), isolating
     `X1 ~_{AC} T(2, 1; 3, 1)` and `X2 = T(1, 2; 3, 1)` as the unique minimal-length trivial-group
     frontier points of `T(a, b; 3, 1)`.
   - `acTrivial_solitarBurnsMacedonska_one_left`, `acTrivial_solitarBurnsMacedonska_neg_two_left`,
     `acTrivial_solitarBurnsMacedonska_one_right`, `acTrivial_solitarBurnsMacedonska_neg_two_right`:
     Proves unstabilized rank-2 `ACTrivial` across the entire 8-line cross
     `m ∈ {-2, -1, 0, 1} ∪ n ∈ {-2, -1, 0, 1}` of `SBM(m, n)`, certifying Solitar's length-14
     candidate `SBM(2, 2)` (`14_2`) as the unique minimal open lattice point of the `SBM` tower.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace TruthMines.AndrewsCurtisConjecture

/-! ### Section 1: Normal-Closure Invariance, Iterated Stabilization, and the `A₅` Horizon -/

/-- Normal closure of the relators of a balanced rank-`r` presentation. -/
def presentationNormalClosure {r : ℕ} (P : BalancedPresentation r) : Subgroup (FreeGroup (Fin r)) :=
  Subgroup.normalClosure (Set.range P)

lemma rel_mem_presentationNormalClosure {r : ℕ} (P : BalancedPresentation r) (i : Fin r) :
    P i ∈ presentationNormalClosure P :=
  Subgroup.subset_normalClosure ⟨i, rfl⟩

lemma presentationNormalClosure_le_of_acStep {r : ℕ} {P Q : BalancedPresentation r}
    (h : ACStep P Q) :
    presentationNormalClosure Q ≤ presentationNormalClosure P := by
  have hN : (presentationNormalClosure P).Normal := Subgroup.normalClosure_normal
  haveI : (presentationNormalClosure P).Normal := hN
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨k, rfl⟩
  cases h with
  | invert i =>
    by_cases hk : k = i
    · subst hk
      rw [updateRelator_same]
      exact (presentationNormalClosure P).inv_mem (rel_mem_presentationNormalClosure P k)
    · rw [updateRelator_other _ _ hk]
      exact rel_mem_presentationNormalClosure P k
  | mulRight i j _ =>
    by_cases hk : k = i
    · subst hk
      rw [updateRelator_same]
      exact (presentationNormalClosure P).mul_mem
        (rel_mem_presentationNormalClosure P k)
        (rel_mem_presentationNormalClosure P j)
    · rw [updateRelator_other _ _ hk]
      exact rel_mem_presentationNormalClosure P k
  | conjGen i g sgn =>
    by_cases hk : k = i
    · subst hk
      rw [updateRelator_same]
      exact Subgroup.Normal.conj_mem hN _
        (rel_mem_presentationNormalClosure P k) (signedGen g sgn)
    · rw [updateRelator_other _ _ hk]
      exact rel_mem_presentationNormalClosure P k

lemma presentationNormalClosure_le_of_acEquiv {r : ℕ} {P Q : BalancedPresentation r}
    (h : ACEquiv P Q) :
    presentationNormalClosure Q ≤ presentationNormalClosure P := by
  induction h with
  | refl _ => exact le_rfl
  | step hStep _ ih =>
    exact le_trans ih (presentationNormalClosure_le_of_acStep hStep)

/-- **Normal-Closure Invariance of `ACEquiv`**: elementary Andrews–Curtis equivalence preserves
the normal closure of the relators in every rank `r : ℕ`. -/
theorem normalClosure_eq_of_acEquiv {r : ℕ} {P Q : BalancedPresentation r}
    (h : ACEquiv P Q) :
    presentationNormalClosure P = presentationNormalClosure Q :=
  le_antisymm
    (presentationNormalClosure_le_of_acEquiv h.symm)
    (presentationNormalClosure_le_of_acEquiv h)

lemma presentationNormalClosure_trivialPresentation (r : ℕ) :
    presentationNormalClosure (trivialPresentation r) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  let L := w.toWord
  have hw : w = FreeGroup.mk L := (FreeGroup.mk_toWord (x := w)).symm
  rw [hw]
  induction L with
  | nil =>
    rw [← FreeGroup.one_eq_mk]
    exact (presentationNormalClosure (trivialPresentation r)).one_mem
  | cons hd tl ih =>
    rcases hd with ⟨k, b⟩
    have hmk : FreeGroup.mk ((k, b) :: tl) = signedGen k b * FreeGroup.mk tl := by
      have hhd : signedGen k b = FreeGroup.mk [(k, b)] := by cases b <;> rfl
      rw [hhd, FreeGroup.mul_mk]; rfl
    rw [hmk]
    refine (presentationNormalClosure (trivialPresentation r)).mul_mem ?_ ih
    have hGen : FreeGroup.of k ∈ presentationNormalClosure (trivialPresentation r) :=
      rel_mem_presentationNormalClosure (trivialPresentation r) k
    cases b
    · exact (presentationNormalClosure (trivialPresentation r)).inv_mem hGen
    · exact hGen

/-- Canonical inclusion `FreeGroup (Fin r) →* FreeGroup (Fin (r + 1))`. -/
def embedStabilize (r : ℕ) : FreeGroup (Fin r) →* FreeGroup (Fin (r + 1)) :=
  FreeGroup.lift (fun i => FreeGroup.of i.castSucc)

/-- Canonical retraction `FreeGroup (Fin (r + 1)) →* FreeGroup (Fin r)` sending `Fin.last r` to `1`. -/
def retractStabilize (r : ℕ) : FreeGroup (Fin (r + 1)) →* FreeGroup (Fin r) :=
  FreeGroup.lift (Fin.lastCases 1 (fun i => FreeGroup.of i))

lemma retractStabilize_comp_embedStabilize (r : ℕ) :
    (retractStabilize r).comp (embedStabilize r) = MonoidHom.id (FreeGroup (Fin r)) := by
  apply FreeGroup.ext_hom
  intro i
  simp [retractStabilize, embedStabilize]

lemma retractStabilize_apply_embed (r : ℕ) (w : FreeGroup (Fin r)) :
    retractStabilize r (embedStabilize r w) = w := by
  have h := DFunLike.congr_fun (retractStabilize_comp_embedStabilize r) w
  simpa using h

@[simp]
lemma retractStabilize_last (r : ℕ) :
    retractStabilize r (FreeGroup.of (Fin.last r)) = 1 := by
  simp [retractStabilize]

/-- Single Andrews–Curtis stabilization `P ↦ ⟨x₁, …, xᵣ, xᵣ₊₁ | R₁, …, Rᵣ, xᵣ₊₁⟩`. -/
def stabilizePresentation {r : ℕ} (P : BalancedPresentation r) : BalancedPresentation (r + 1) :=
  Fin.snoc (fun i => embedStabilize r (P i)) (FreeGroup.of (Fin.last r))

/-- `s`-fold iterated Andrews–Curtis stabilization `BalancedPresentation r → BalancedPresentation (r + s)`. -/
def stabilizeIter {r : ℕ} : (s : ℕ) → BalancedPresentation r → BalancedPresentation (r + s)
  | 0, P => P
  | s + 1, P => stabilizePresentation (stabilizeIter s P)

set_option linter.style.haveILetI false in
lemma normalClosure_eq_top_of_stabilizePresentation_eq_top {r : ℕ} {P : BalancedPresentation r}
    (h : presentationNormalClosure (stabilizePresentation P) = ⊤) :
    presentationNormalClosure P = ⊤ := by
  have hN : (presentationNormalClosure P).Normal := Subgroup.normalClosure_normal
  let K : Subgroup (FreeGroup (Fin (r + 1))) :=
    (presentationNormalClosure P).comap (retractStabilize r)
  have hKN : K.Normal := by
    constructor
    intro x hx g
    change retractStabilize r (g * x * g⁻¹) ∈ presentationNormalClosure P
    simp only [map_mul, map_inv]
    exact hN.conj_mem _ hx (retractStabilize r g)
  haveI : K.Normal := hKN
  have hLe : presentationNormalClosure (stabilizePresentation P) ≤ K := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨k, rfl⟩
    refine Fin.lastCases ?_ (fun i => ?_) k
    · change retractStabilize r (stabilizePresentation P (Fin.last r)) ∈ presentationNormalClosure P
      simp [stabilizePresentation, Fin.snoc_last, (presentationNormalClosure P).one_mem]
    · change retractStabilize r (stabilizePresentation P i.castSucc) ∈ presentationNormalClosure P
      simp only [stabilizePresentation, Fin.snoc_castSucc, retractStabilize_apply_embed]
      exact rel_mem_presentationNormalClosure P i
  rw [h] at hLe
  rw [eq_top_iff]
  intro w _
  have hMem : embedStabilize r w ∈ K := hLe trivial
  change retractStabilize r (embedStabilize r w) ∈ presentationNormalClosure P at hMem
  rwa [retractStabilize_apply_embed] at hMem

lemma normalClosure_eq_top_of_stabilizeIter_eq_top :
    ∀ {r : ℕ} (s : ℕ) {P : BalancedPresentation r},
      presentationNormalClosure (stabilizeIter s P) = ⊤ →
      presentationNormalClosure P = ⊤
  | _, 0, _, h => h
  | _, s + 1, _, h =>
    normalClosure_eq_top_of_stabilizeIter_eq_top s
      (normalClosure_eq_top_of_stabilizePresentation_eq_top h)

/-- If `stabilizeIter s P` is `ACTrivial` for **any** stabilization count `s : ℕ`, then `P`
presents the trivial group (`presentationNormalClosure P = ⊤`). -/
theorem normalClosure_eq_top_of_acTrivial_stabilizeIter {r : ℕ} (s : ℕ)
    {P : BalancedPresentation r} (h : ACTrivial (stabilizeIter s P)) :
    presentationNormalClosure P = ⊤ := by
  have hTop : presentationNormalClosure (stabilizeIter s P) = ⊤ := by
    rw [normalClosure_eq_of_acEquiv h]
    exact presentationNormalClosure_trivialPresentation (r + s)
  exact normalClosure_eq_top_of_stabilizeIter_eq_top s hTop

/-- Explicit 5-cycle `σ_x = (0 1 2 3 4)` in `Equiv.Perm (Fin 5)`. -/
def icosaPermX : Equiv.Perm (Fin 5) where
  toFun := ![1, 2, 3, 4, 0]
  invFun := ![4, 0, 1, 2, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- Explicit 3-cycle `σ_y = (1 2 4)` in `Equiv.Perm (Fin 5)`. -/
def icosaPermY : Equiv.Perm (Fin 5) where
  toFun := ![0, 2, 4, 3, 1]
  invFun := ![0, 4, 1, 3, 2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma icosaPermX_pow_five : icosaPermX ^ (5 : ℕ) = 1 := by
  ext i; fin_cases i <;> rfl

lemma icosaPermY_pow_three : icosaPermY ^ (3 : ℕ) = 1 := by
  ext i; fin_cases i <;> rfl

lemma icosaPermX_zpow_five_mul (k : ℤ) : icosaPermX ^ (5 * k) = 1 := by
  rw [zpow_mul]
  change (icosaPermX ^ (5 : ℕ)) ^ k = 1
  rw [icosaPermX_pow_five, one_zpow]

lemma icosaPermY_zpow_three_mul (m : ℤ) : icosaPermY ^ (3 * m) = 1 := by
  rw [zpow_mul]
  change (icosaPermY ^ (3 : ℕ)) ^ m = 1
  rw [icosaPermY_pow_three, one_zpow]

lemma icosaPerm_rel1_base :
    icosaPermX ^ (4 : ℕ) * icosaPermY * icosaPermX⁻¹ * icosaPermY = 1 := by
  ext i; fin_cases i <;> rfl

lemma icosaPerm_rel2_base :
    icosaPermY ^ (2 : ℕ) * icosaPermX * icosaPermY⁻¹ * icosaPermX = 1 := by
  ext i; fin_cases i <;> rfl

lemma icosaPermX_ne_one : icosaPermX ≠ 1 := by
  intro h
  have h0 : icosaPermX 0 = (1 : Equiv.Perm (Fin 5)) 0 := congrArg (fun p => p 0) h
  exact absurd h0 (by decide)

/-- Homomorphism `FreeGroup (Fin 2) →* Equiv.Perm (Fin 5)` sending `x ↦ (0 1 2 3 4)`, `y ↦ (1 2 4)`. -/
def icosaHom : FreeGroup (Fin 2) →* Equiv.Perm (Fin 5) :=
  FreeGroup.lift ![icosaPermX, icosaPermY]

/-- **Theorem 7a (Infinite 2D Icosahedral Non-Trivializability Sublattice in `T(a, b; 3, 1)`)**:
For all integers `k m : ℤ` and every stabilization count `s : ℕ`, the unimodular presentation
`twistedBSTower (5 * k + 1) (3 * m + 1) 3 1` is **not** Andrews–Curtis trivial even after `s`
stabilizations. -/
theorem not_acTrivial_stabilizeIter_twistedBSTower_mod5_mod3 (k m : ℤ) (s : ℕ) :
    ¬ ACTrivial (stabilizeIter s (twistedBSTower (5 * k + 1) (3 * m + 1) 3 1)) := by
  intro hTriv
  have hTop := normalClosure_eq_top_of_acTrivial_stabilizeIter s hTriv
  have hLe : presentationNormalClosure (twistedBSTower (5 * k + 1) (3 * m + 1) 3 1) ≤
      icosaHom.ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change icosaHom (twistedBSRelator (5 * k + 1) 3) = 1
      dsimp only [twistedBSRelator]
      have h1 : (5 * k + 1) + 3 = 5 * k + 4 := by omega
      rw [h1]
      simp only [map_mul, map_inv, map_zpow]
      have hx : icosaHom genX = icosaPermX := by simp [icosaHom, genX]
      have hy : icosaHom genY = icosaPermY := by simp [icosaHom, genY]
      rw [hx, hy, zpow_add, zpow_add, icosaPermX_zpow_five_mul k, one_mul, zpow_one]
      exact icosaPerm_rel1_base
    · change icosaHom (twistedBSRelatorY (3 * m + 1) 1) = 1
      dsimp only [twistedBSRelatorY]
      have h2 : (3 * m + 1) + 1 = 3 * m + 2 := by omega
      rw [h2]
      simp only [map_mul, map_inv, map_zpow]
      have hx : icosaHom genX = icosaPermX := by simp [icosaHom, genX]
      have hy : icosaHom genY = icosaPermY := by simp [icosaHom, genY]
      rw [hx, hy, zpow_add, zpow_add, icosaPermY_zpow_three_mul m, one_mul, zpow_one]
      exact icosaPerm_rel2_base
  rw [hTop] at hLe
  have hxKer : genX ∈ icosaHom.ker := hLe trivial
  have hxEq : icosaHom genX = 1 := hxKer
  have hxVal : icosaHom genX = icosaPermX := by simp [icosaHom, genX]
  rw [hxVal] at hxEq
  exact icosaPermX_ne_one hxEq

/-- Unstabilized (`s = 0`) specialization: `¬ ACTrivial (twistedBSTower (5 * k + 1) (3 * m + 1) 3 1)`. -/
theorem not_acTrivial_twistedBSTower_mod5_mod3 (k m : ℤ) :
    ¬ ACTrivial (twistedBSTower (5 * k + 1) (3 * m + 1) 3 1) :=
  not_acTrivial_stabilizeIter_twistedBSTower_mod5_mod3 k m 0

/-! ### Section 2: Universal 1-Stabilized `Aut(F₂)`-Invariance and `AK(n)` / `X2` Applications -/

/-- Generators `x, y, z` of `FreeGroup (Fin 3)`. -/
def gX3 : FreeGroup (Fin 3) := FreeGroup.of 0
def gY3 : FreeGroup (Fin 3) := FreeGroup.of 1
def gZ3 : FreeGroup (Fin 3) := FreeGroup.of 2

/-- Homomorphism `FreeGroup (Fin 2) →* FreeGroup (Fin 3)` sending `genX ↦ u` and `genY ↦ v`. -/
def lift3 (u v : FreeGroup (Fin 3)) : FreeGroup (Fin 2) →* FreeGroup (Fin 3) :=
  FreeGroup.lift ![u, v]

@[simp]
lemma lift3_genX (u v : FreeGroup (Fin 3)) : lift3 u v genX = u := by
  simp [lift3, genX]

@[simp]
lemma lift3_genY (u v : FreeGroup (Fin 3)) : lift3 u v genY = v := by
  simp [lift3, genY]

lemma embedStabilize_two_eq_lift3 :
    embedStabilize 2 = lift3 gX3 gY3 := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;> rfl

lemma stabilizePresentation_two_eq (P : BalancedPresentation 2) :
    stabilizePresentation P = ![lift3 gX3 gY3 (P 0), lift3 gX3 gY3 (P 1), gZ3] := by
  funext k
  fin_cases k
  · change stabilizePresentation P (0 : Fin 2).castSucc = _
    rw [stabilizePresentation, Fin.snoc_castSucc, embedStabilize_two_eq_lift3]; rfl
  · change stabilizePresentation P (1 : Fin 2).castSucc = _
    rw [stabilizePresentation, Fin.snoc_castSucc, embedStabilize_two_eq_lift3]; rfl
  · change stabilizePresentation P (Fin.last 2) = _
    rw [stabilizePresentation, Fin.snoc_last]; rfl

set_option linter.style.haveILetI false

private lemma last_ne_castSucc_fin {r : ℕ} (i : Fin r) : Fin.last r ≠ i.castSucc := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_last, Fin.val_castSucc] at hv
  exact Nat.ne_of_gt i.isLt hv

lemma acEquiv_stabilizePresentation {r : ℕ} {P Q : BalancedPresentation r}
    (h : ACEquiv P Q) :
    ACEquiv (stabilizePresentation P) (stabilizePresentation Q) := by
  have hStepLift : ∀ {A B : BalancedPresentation r}, ACStep A B →
      ACEquiv (stabilizePresentation A) (stabilizePresentation B) := by
    intro A B hs
    cases hs with
    | invert i =>
      have h1 := ACEquiv.single (ACStep.invert (stabilizePresentation A) i.castSucc)
      have hEq : updateRelator (stabilizePresentation A) i.castSucc
          (stabilizePresentation A i.castSucc)⁻¹ =
          stabilizePresentation (updateRelator A i (A i)⁻¹) := by
        funext m
        refine Fin.lastCases ?_ (fun j => ?_) m
        · rw [updateRelator_other _ _ (last_ne_castSucc_fin i)]; simp [stabilizePresentation]
        · by_cases hji : j = i
          · subst hji
            rw [updateRelator_same]
            simp [stabilizePresentation, updateRelator_same, map_inv]
          · have hne : j.castSucc ≠ i.castSucc := fun h => hji (Fin.castSucc_inj.mp h)
            rw [updateRelator_other _ _ hne]
            simp [stabilizePresentation, updateRelator_other _ _ hji]
      rwa [hEq] at h1
    | mulRight i j hij =>
      have hne : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
      have h1 := ACEquiv.single (ACStep.mulRight (stabilizePresentation A) i.castSucc j.castSucc hne)
      have hEq : updateRelator (stabilizePresentation A) i.castSucc
          (stabilizePresentation A i.castSucc * stabilizePresentation A j.castSucc) =
          stabilizePresentation (updateRelator A i (A i * A j)) := by
        funext m
        refine Fin.lastCases ?_ (fun l => ?_) m
        · rw [updateRelator_other _ _ (last_ne_castSucc_fin i)]; simp [stabilizePresentation]
        · by_cases hli : l = i
          · subst hli
            rw [updateRelator_same]
            simp [stabilizePresentation, updateRelator_same, map_mul]
          · have hnel : l.castSucc ≠ i.castSucc := fun h => hli (Fin.castSucc_inj.mp h)
            rw [updateRelator_other _ _ hnel]
            simp [stabilizePresentation, updateRelator_other _ _ hli]
      rwa [hEq] at h1
    | conjGen i g sgn =>
      have h1 := ACEquiv.single (ACStep.conjGen (stabilizePresentation A) i.castSucc g.castSucc sgn)
      have hSG (b : Bool) : embedStabilize r (signedGen g b) = signedGen g.castSucc b := by
        cases b <;> simp [signedGen, embedStabilize]
      have hEq : updateRelator (stabilizePresentation A) i.castSucc
          (signedGen g.castSucc sgn * stabilizePresentation A i.castSucc *
            (signedGen g.castSucc sgn)⁻¹) =
          stabilizePresentation
            (updateRelator A i (signedGen g sgn * A i * (signedGen g sgn)⁻¹)) := by
        funext m
        refine Fin.lastCases ?_ (fun l => ?_) m
        · rw [updateRelator_other _ _ (last_ne_castSucc_fin i)]; simp [stabilizePresentation]
        · by_cases hli : l = i
          · subst hli
            rw [updateRelator_same]
            simp [stabilizePresentation, updateRelator_same, map_mul, hSG]
          · have hnel : l.castSucc ≠ i.castSucc := fun h => hli (Fin.castSucc_inj.mp h)
            rw [updateRelator_other _ _ hnel]
            simp [stabilizePresentation, updateRelator_other _ _ hli]
      rwa [hEq] at h1
  induction h with
  | refl _ => exact ACEquiv.refl _
  | step hs _ ih => exact (hStepLift hs).trans ih

lemma acEquiv_three_inv_slot2 (R₀ R₁ S S' : FreeGroup (Fin 3)) (h : S⁻¹ = S') :
    ACEquiv ![R₀, R₁, S] ![R₀, R₁, S'] := by
  have hs := ACEquiv.single (ACStep.invert (![R₀, R₁, S] : BalancedPresentation 3) 2)
  have hEq : updateRelator (![R₀, R₁, S] : BalancedPresentation 3) 2 ((![R₀, R₁, S] : BalancedPresentation 3) 2)⁻¹ =
      ![R₀, R₁, S'] := by
    funext i; fin_cases i
    · rfl
    · rfl
    · change S⁻¹ = S'; exact h
  rwa [hEq] at hs

lemma acEquiv_three_conj_slot2 (R₀ R₁ S c S' : FreeGroup (Fin 3)) (h : c * S * c⁻¹ = S') :
    ACEquiv ![R₀, R₁, S] ![R₀, R₁, S'] := by
  have hs := acEquiv_conjWord (![R₀, R₁, S] : BalancedPresentation 3) 2 c
  have hEq : updateRelator (![R₀, R₁, S] : BalancedPresentation 3) 2
      (c * (![R₀, R₁, S] : BalancedPresentation 3) 2 * c⁻¹) = ![R₀, R₁, S'] := by
    funext i; fin_cases i
    · rfl
    · rfl
    · change c * S * c⁻¹ = S'; exact h
  rwa [hEq] at hs

lemma acEquiv_three_conj_slot0 (R₀ R₁ S c R₀' : FreeGroup (Fin 3)) (h : c * R₀ * c⁻¹ = R₀') :
    ACEquiv ![R₀, R₁, S] ![R₀', R₁, S] := by
  have hs := acEquiv_conjWord (![R₀, R₁, S] : BalancedPresentation 3) 0 c
  have hEq : updateRelator (![R₀, R₁, S] : BalancedPresentation 3) 0
      (c * (![R₀, R₁, S] : BalancedPresentation 3) 0 * c⁻¹) = ![R₀', R₁, S] := by
    funext i; fin_cases i
    · change c * R₀ * c⁻¹ = R₀'; exact h
    · rfl
    · rfl
  rwa [hEq] at hs

lemma acEquiv_three_swap01 (R₀ R₁ S : FreeGroup (Fin 3)) :
    ACEquiv ![R₀, R₁, S] ![R₁, R₀, S] := by
  have hs := acEquiv_swap (![R₀, R₁, S] : BalancedPresentation 3) (by decide : (0 : Fin 3) ≠ 1)
  have hEq : updateRelator
      (updateRelator (![R₀, R₁, S] : BalancedPresentation 3) 0
        ((![R₀, R₁, S] : BalancedPresentation 3) 1)) 1
        ((![R₀, R₁, S] : BalancedPresentation 3) 0) = ![R₁, R₀, S] := by
    funext i; fin_cases i <;> rfl
  rwa [hEq] at hs

/-- **Lemma A (Normal-Closure Multiplication onto the Stabilizer Slot)**:
For any `u v : FreeGroup (Fin 3)` and any `W ∈ Subgroup.normalClosure {R₀, R₁}`, elementary
`AC₃` moves multiply `lift3 u v W` onto slot 2 while preserving `![lift3 u v R₀, lift3 u v R₁, _]`. -/
lemma acEquiv_slot2_mul_normalClosure (u v : FreeGroup (Fin 3)) (R₀ R₁ : FreeGroup (Fin 2))
    {W : FreeGroup (Fin 2)} (hW : W ∈ Subgroup.normalClosure ({R₀, R₁} : Set (FreeGroup (Fin 2))))
    (S : FreeGroup (Fin 3)) :
    ACEquiv
      ![lift3 u v R₀, lift3 u v R₁, S]
      ![lift3 u v R₀, lift3 u v R₁, S * lift3 u v W] := by
  let K : Subgroup (FreeGroup (Fin 2)) :=
    { carrier := { w | ∀ T : FreeGroup (Fin 3),
        ACEquiv ![lift3 u v R₀, lift3 u v R₁, T] ![lift3 u v R₀, lift3 u v R₁, T * lift3 u v w] }
      one_mem' := by
        intro T; rw [map_one, mul_one]; exact ACEquiv.refl _
      mul_mem' := by
        intro a b ha hb T
        rw [map_mul, ← mul_assoc]
        exact (ha T).trans (hb (T * lift3 u v a))
      inv_mem' := by
        intro a ha T
        have h1 := (ha (T * (lift3 u v a)⁻¹)).symm
        have hEq : T * (lift3 u v a)⁻¹ * lift3 u v a = T := by group
        rw [hEq] at h1
        rwa [map_inv] }
  have hNorm : K.Normal := by
    constructor
    intro w hw c T
    let c' := lift3 u v c
    have hc1 : ACEquiv ![lift3 u v R₀, lift3 u v R₁, T]
        ![lift3 u v R₀, lift3 u v R₁, c'⁻¹ * T * c'] :=
      acEquiv_three_conj_slot2 _ _ T c'⁻¹ _ (by group)
    have hc2 : ACEquiv ![lift3 u v R₀, lift3 u v R₁, c'⁻¹ * T * c']
        ![lift3 u v R₀, lift3 u v R₁, (c'⁻¹ * T * c') * lift3 u v w] := hw _
    have hc3 : ACEquiv ![lift3 u v R₀, lift3 u v R₁, (c'⁻¹ * T * c') * lift3 u v w]
        ![lift3 u v R₀, lift3 u v R₁, T * lift3 u v (c * w * c⁻¹)] :=
      acEquiv_three_conj_slot2 _ _ _ c' _ (by
        dsimp only [c']
        simp only [map_mul, map_inv]
        group)
    exact hc1.trans (hc2.trans hc3)
  haveI : K.Normal := hNorm
  have hLe : Subgroup.normalClosure ({R₀, R₁} : Set (FreeGroup (Fin 2))) ≤ K := by
    refine Subgroup.normalClosure_le_normal ?_
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · intro T
      let P3 : BalancedPresentation 3 := ![lift3 u v x, lift3 u v R₁, T]
      have hs := ACEquiv.single (ACStep.mulRight P3 2 0 (by decide))
      have hEq : updateRelator P3 2 (P3 2 * P3 0) = ![lift3 u v x, lift3 u v R₁, T * lift3 u v x] := by
        funext i; fin_cases i <;> rfl
      rwa [hEq] at hs
    · intro T
      let P3 : BalancedPresentation 3 := ![lift3 u v R₀, lift3 u v x, T]
      have hs := ACEquiv.single (ACStep.mulRight P3 2 1 (by decide))
      have hEq : updateRelator P3 2 (P3 2 * P3 1) = ![lift3 u v R₀, lift3 u v x, T * lift3 u v x] := by
        funext i; fin_cases i <;> rfl
      rwa [hEq] at hs
  exact hLe hW S

/-- Letter-by-letter substitution `a ↦ b` in slot 0 modulo `b * a⁻¹` in slot 2. -/
lemma acEquiv_subst_first_via_slot2 (a b c R : FreeGroup (Fin 3)) (W : FreeGroup (Fin 2)) :
    ACEquiv ![lift3 a c W, R, b * a⁻¹] ![lift3 b c W, R, b * a⁻¹] := by
  have hAux : ∀ (L : List (Fin 2 × Bool)) (pref : FreeGroup (Fin 3)),
      ACEquiv
        ![pref * lift3 a c (FreeGroup.mk L), R, b * a⁻¹]
        ![pref * lift3 b c (FreeGroup.mk L), R, b * a⁻¹] := by
    intro L
    induction L with
    | nil =>
      intro pref
      have hOne : FreeGroup.mk ([] : List (Fin 2 × Bool)) = 1 := FreeGroup.one_eq_mk.symm
      rw [hOne, map_one, map_one]
      exact ACEquiv.refl _
    | cons hd tl ih =>
      intro pref
      rcases hd with ⟨k, sgn⟩
      have hmk : FreeGroup.mk ((k, sgn) :: tl) = signedGen k sgn * FreeGroup.mk tl := by
        have hhd : signedGen k sgn = FreeGroup.mk [(k, sgn)] := by cases sgn <;> rfl
        rw [hhd, FreeGroup.mul_mk]; rfl
      let tailA := lift3 a c (FreeGroup.mk tl)
      have hSplitA : pref * lift3 a c (FreeGroup.mk ((k, sgn) :: tl)) =
          pref * lift3 a c (signedGen k sgn) * tailA := by
        rw [hmk, map_mul, mul_assoc]
      rw [hSplitA, hmk, map_mul]
      have hConj1 :
          ACEquiv
            ![pref * lift3 a c (signedGen k sgn) * tailA, R, b * a⁻¹]
            ![(tailA * pref) * lift3 a c (signedGen k sgn), R, b * a⁻¹] :=
        acEquiv_three_conj_slot0 _ R _ tailA _ (by group)
      have hLet :
          ACEquiv
            ![(tailA * pref) * lift3 a c (signedGen k sgn), R, b * a⁻¹]
            ![(tailA * pref) * lift3 b c (signedGen k sgn), R, b * a⁻¹] := by
        fin_cases k
        · cases sgn
          · have hsg : signedGen (0 : Fin 2) false = genX⁻¹ := rfl
            change ACEquiv
              ![(tailA * pref) * lift3 a c (signedGen (0 : Fin 2) false), R, b * a⁻¹]
              ![(tailA * pref) * lift3 b c (signedGen (0 : Fin 2) false), R, b * a⁻¹]
            rw [hsg, map_inv, map_inv, lift3_genX, lift3_genX]
            let P3 : BalancedPresentation 3 := ![(tailA * pref) * a⁻¹, R, b * a⁻¹]
            have hs := acEquiv_mulRightConjInv P3 (i := 0) (j := 2) (by decide) 1
            have hEq : updateRelator P3 0 (P3 0 * (1 * (P3 2)⁻¹ * 1⁻¹)) =
                ![(tailA * pref) * b⁻¹, R, b * a⁻¹] := by
              have hg : (tailA * pref) * a⁻¹ * (1 * (b * a⁻¹)⁻¹ * 1⁻¹) = (tailA * pref) * b⁻¹ := by
                group
              funext m; fin_cases m
              · exact hg
              · rfl
              · rfl
            rwa [hEq] at hs
          · have hsg : signedGen (0 : Fin 2) true = genX := rfl
            change ACEquiv
              ![(tailA * pref) * lift3 a c (signedGen (0 : Fin 2) true), R, b * a⁻¹]
              ![(tailA * pref) * lift3 b c (signedGen (0 : Fin 2) true), R, b * a⁻¹]
            rw [hsg, lift3_genX, lift3_genX]
            let P3 : BalancedPresentation 3 := ![(tailA * pref) * a, R, b * a⁻¹]
            have hs := acEquiv_mulRightConj P3 (i := 0) (j := 2) (by decide) a⁻¹
            have hEq : updateRelator P3 0 (P3 0 * (a⁻¹ * P3 2 * a⁻¹⁻¹)) =
                ![(tailA * pref) * b, R, b * a⁻¹] := by
              have hg : (tailA * pref) * a * (a⁻¹ * (b * a⁻¹) * a⁻¹⁻¹) = (tailA * pref) * b := by
                group
              funext m; fin_cases m
              · exact hg
              · rfl
              · rfl
            rwa [hEq] at hs
        · cases sgn
          · have hsg : signedGen (1 : Fin 2) false = genY⁻¹ := rfl
            change ACEquiv
              ![(tailA * pref) * lift3 a c (signedGen (1 : Fin 2) false), R, b * a⁻¹]
              ![(tailA * pref) * lift3 b c (signedGen (1 : Fin 2) false), R, b * a⁻¹]
            rw [hsg, map_inv, map_inv, lift3_genY, lift3_genY]
            exact ACEquiv.refl _
          · have hsg : signedGen (1 : Fin 2) true = genY := rfl
            change ACEquiv
              ![(tailA * pref) * lift3 a c (signedGen (1 : Fin 2) true), R, b * a⁻¹]
              ![(tailA * pref) * lift3 b c (signedGen (1 : Fin 2) true), R, b * a⁻¹]
            rw [hsg, lift3_genY, lift3_genY]
            exact ACEquiv.refl _
      have hConj2 :
          ACEquiv
            ![(tailA * pref) * lift3 b c (signedGen k sgn), R, b * a⁻¹]
            ![(pref * lift3 b c (signedGen k sgn)) * tailA, R, b * a⁻¹] :=
        acEquiv_three_conj_slot0 _ R _ tailA⁻¹ _ (by group)
      have hNext := ih (pref * lift3 b c (signedGen k sgn))
      have hEnd : (pref * lift3 b c (signedGen k sgn)) * lift3 b c (FreeGroup.mk tl) =
          pref * (lift3 b c (signedGen k sgn) * lift3 b c (FreeGroup.mk tl)) := by group
      rw [hEnd] at hNext
      exact hConj1.trans (hLet.trans (hConj2.trans hNext))
  let L := W.toWord
  have hW : W = FreeGroup.mk L := (FreeGroup.mk_toWord (x := W)).symm
  rw [hW]
  simpa only [one_mul] using hAux L 1

lemma acEquiv_subst_both_via_slot2 (a b c : FreeGroup (Fin 3)) (R₀ R₁ : FreeGroup (Fin 2)) :
    ACEquiv
      ![lift3 a c R₀, lift3 a c R₁, b * a⁻¹]
      ![lift3 b c R₀, lift3 b c R₁, b * a⁻¹] := by
  have h0 := acEquiv_subst_first_via_slot2 a b c (lift3 a c R₁) R₀
  have h1 := (acEquiv_three_swap01 (lift3 b c R₀) (lift3 a c R₁) (b * a⁻¹)).trans
    ((acEquiv_subst_first_via_slot2 a b c (lift3 b c R₀) R₁).trans
      (acEquiv_three_swap01 (lift3 b c R₁) (lift3 b c R₀) (b * a⁻¹)))
  exact h0.trans h1

lemma set_range_pair_eq (P : BalancedPresentation 2) :
    Set.range P = ({P 0, P 1} : Set (FreeGroup (Fin 2))) := by
  ext x; constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

lemma presentationNormalClosure_applyAut_eq_top (φ : MulAut (FreeGroup (Fin 2)))
    {P : BalancedPresentation 2} (hP : presentationNormalClosure P = ⊤) :
    presentationNormalClosure (applyAut φ P) = ⊤ := by
  have hN : (presentationNormalClosure (applyAut φ P)).Normal := Subgroup.normalClosure_normal
  let K : Subgroup (FreeGroup (Fin 2)) :=
    (presentationNormalClosure (applyAut φ P)).comap φ.toMonoidHom
  have hKN : K.Normal := by
    constructor
    intro x hx g
    change φ (g * x * g⁻¹) ∈ presentationNormalClosure (applyAut φ P)
    simp only [map_mul, map_inv]
    exact hN.conj_mem _ hx (φ g)
  haveI : K.Normal := hKN
  have hLe : presentationNormalClosure P ≤ K := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨i, rfl⟩
    change φ (P i) ∈ presentationNormalClosure (applyAut φ P)
    exact rel_mem_presentationNormalClosure (applyAut φ P) i
  rw [hP] at hLe
  rw [eq_top_iff]
  intro w _
  have hMem : φ.symm w ∈ K := hLe trivial
  change φ (φ.symm w) ∈ presentationNormalClosure (applyAut φ P) at hMem
  simpa using hMem

lemma acEquiv_stabilizePresentation_autTransvectionX {P : BalancedPresentation 2}
    (hP : presentationNormalClosure P = ⊤) :
    ACEquiv (stabilizePresentation (applyAut autTransvectionX P)) (stabilizePresentation P) := by
  have hPairNC : Subgroup.normalClosure ({P 0, P 1} : Set (FreeGroup (Fin 2))) = ⊤ := by
    rwa [presentationNormalClosure, set_range_pair_eq] at hP
  have hMem (w : FreeGroup (Fin 2)) :
      w ∈ Subgroup.normalClosure ({P 0, P 1} : Set (FreeGroup (Fin 2))) := by
    rw [hPairNC]; trivial
  have hTxTop := presentationNormalClosure_applyAut_eq_top autTransvectionX hP
  have hTxPair : Subgroup.normalClosure
      ({autTransvectionX (P 0), autTransvectionX (P 1)} : Set (FreeGroup (Fin 2))) = ⊤ := by
    rwa [presentationNormalClosure, set_range_pair_eq] at hTxTop
  rw [stabilizePresentation_two_eq, stabilizePresentation_two_eq]
  have h1 : ACEquiv ![lift3 gX3 gY3 (P 0), lift3 gX3 gY3 (P 1), gZ3]
      ![lift3 gX3 gY3 (P 0), lift3 gX3 gY3 (P 1), gZ3 * gX3⁻¹] := by
    simpa [map_inv] using acEquiv_slot2_mul_normalClosure gX3 gY3 (P 0) (P 1) (hMem genX⁻¹) gZ3
  have h2 := acEquiv_subst_both_via_slot2 gX3 gZ3 gY3 (P 0) (P 1)
  have h3a : ACEquiv ![lift3 gZ3 gY3 (P 0), lift3 gZ3 gY3 (P 1), gZ3 * gX3⁻¹]
      ![lift3 gZ3 gY3 (P 0), lift3 gZ3 gY3 (P 1), gX3⁻¹ * gZ3] :=
    acEquiv_three_conj_slot2 _ _ _ gX3⁻¹ _ (by group)
  have h3b : ACEquiv ![lift3 gZ3 gY3 (P 0), lift3 gZ3 gY3 (P 1), gX3⁻¹ * gZ3]
      ![lift3 gZ3 gY3 (P 0), lift3 gZ3 gY3 (P 1), (gX3⁻¹ * gZ3) * gY3⁻¹] := by
    simpa [map_inv] using
      acEquiv_slot2_mul_normalClosure gZ3 gY3 (P 0) (P 1) (hMem genY⁻¹) (gX3⁻¹ * gZ3)
  have h3c : ACEquiv ![lift3 gZ3 gY3 (P 0), lift3 gZ3 gY3 (P 1), (gX3⁻¹ * gZ3) * gY3⁻¹]
      ![lift3 gZ3 gY3 (P 0), lift3 gZ3 gY3 (P 1), (gX3 * gY3) * gZ3⁻¹] :=
    (acEquiv_three_inv_slot2 _ _ _ _ rfl).trans
      (acEquiv_three_conj_slot2 _ _ _ gX3 _ (by group))
  have h4 := acEquiv_subst_both_via_slot2 gZ3 (gX3 * gY3) gY3 (P 0) (P 1)
  have hLiftTx (w : FreeGroup (Fin 2)) :
      lift3 (gX3 * gY3) gY3 w = lift3 gX3 gY3 (autTransvectionX w) := by
    have hComp : lift3 (gX3 * gY3) gY3 = (lift3 gX3 gY3).comp autTransvectionX.toMonoidHom := by
      apply FreeGroup.ext_hom
      intro i; fin_cases i
      · change lift3 (gX3 * gY3) gY3 genX = lift3 gX3 gY3 (autTransvectionX genX)
        simp [map_mul]
      · change lift3 (gX3 * gY3) gY3 genY = lift3 gX3 gY3 (autTransvectionX genY)
        simp
    exact DFunLike.congr_fun hComp w
  rw [hLiftTx (P 0), hLiftTx (P 1)] at h4
  have h5a : ACEquiv
      ![lift3 gX3 gY3 (autTransvectionX (P 0)), lift3 gX3 gY3 (autTransvectionX (P 1)),
        (gX3 * gY3) * gZ3⁻¹]
      ![lift3 gX3 gY3 (autTransvectionX (P 0)), lift3 gX3 gY3 (autTransvectionX (P 1)),
        gZ3 * (gX3 * gY3)⁻¹] :=
    acEquiv_three_inv_slot2 _ _ _ _ (by group)
  have hMemTx : genX * genY ∈ Subgroup.normalClosure
      ({autTransvectionX (P 0), autTransvectionX (P 1)} : Set (FreeGroup (Fin 2))) := by
    rw [hTxPair]; trivial
  have h5b : ACEquiv
      ![lift3 gX3 gY3 (autTransvectionX (P 0)), lift3 gX3 gY3 (autTransvectionX (P 1)),
        gZ3 * (gX3 * gY3)⁻¹]
      ![lift3 gX3 gY3 (autTransvectionX (P 0)), lift3 gX3 gY3 (autTransvectionX (P 1)), gZ3] := by
    have hm := acEquiv_slot2_mul_normalClosure gX3 gY3
      (autTransvectionX (P 0)) (autTransvectionX (P 1)) hMemTx (gZ3 * (gX3 * gY3)⁻¹)
    have hg : gZ3 * (gX3 * gY3)⁻¹ * lift3 gX3 gY3 (genX * genY) = gZ3 := by
      simp only [map_mul, lift3_genX, lift3_genY]; group
    rwa [hg] at hm
  exact (h1.trans (h2.trans (h3a.trans (h3b.trans (h3c.trans (h4.trans (h5a.trans h5b))))))).symm

lemma lift3_autSwap (u v : FreeGroup (Fin 3)) (w : FreeGroup (Fin 2)) :
    lift3 u v (autSwap w) = lift3 v u w := by
  have hComp : (lift3 u v).comp autSwap.toMonoidHom = lift3 v u := by
    apply FreeGroup.ext_hom
    intro i; fin_cases i
    · change lift3 u v (autSwap genX) = lift3 v u genX; simp
    · change lift3 u v (autSwap genY) = lift3 v u genY; simp
  exact DFunLike.congr_fun hComp w

lemma acEquiv_stabilizePresentation_autSwap {P : BalancedPresentation 2}
    (hP : presentationNormalClosure P = ⊤) :
    ACEquiv (stabilizePresentation (applyAut autSwap P)) (stabilizePresentation P) := by
  have hPairNC : Subgroup.normalClosure ({P 0, P 1} : Set (FreeGroup (Fin 2))) = ⊤ := by
    rwa [presentationNormalClosure, set_range_pair_eq] at hP
  have hMem (w : FreeGroup (Fin 2)) :
      w ∈ Subgroup.normalClosure ({P 0, P 1} : Set (FreeGroup (Fin 2))) := by
    rw [hPairNC]; trivial
  have hSwTop := presentationNormalClosure_applyAut_eq_top autSwap hP
  have hSwPair : Subgroup.normalClosure
      ({autSwap (P 0), autSwap (P 1)} : Set (FreeGroup (Fin 2))) = ⊤ := by
    rwa [presentationNormalClosure, set_range_pair_eq] at hSwTop
  have hMemSw (w : FreeGroup (Fin 2)) :
      w ∈ Subgroup.normalClosure ({autSwap (P 0), autSwap (P 1)} : Set (FreeGroup (Fin 2))) := by
    rw [hSwPair]; trivial
  rw [stabilizePresentation_two_eq, stabilizePresentation_two_eq]
  have h1 : ACEquiv ![lift3 gX3 gY3 (P 0), lift3 gX3 gY3 (P 1), gZ3]
      ![lift3 gX3 gY3 (P 0), lift3 gX3 gY3 (P 1), gZ3 * gX3⁻¹] := by
    simpa [map_inv] using acEquiv_slot2_mul_normalClosure gX3 gY3 (P 0) (P 1) (hMem genX⁻¹) gZ3
  have h2 := acEquiv_subst_both_via_slot2 gX3 gZ3 gY3 (P 0) (P 1)
  have h3a : ACEquiv ![lift3 gZ3 gY3 (P 0), lift3 gZ3 gY3 (P 1), gZ3 * gX3⁻¹]
      ![lift3 gZ3 gY3 (P 0), lift3 gZ3 gY3 (P 1), gX3⁻¹ * gZ3] :=
    acEquiv_three_conj_slot2 _ _ _ gX3⁻¹ _ (by group)
  have h3b : ACEquiv ![lift3 gZ3 gY3 (P 0), lift3 gZ3 gY3 (P 1), gX3⁻¹ * gZ3]
      ![lift3 gZ3 gY3 (P 0), lift3 gZ3 gY3 (P 1), gX3⁻¹ * gY3] := by
    have hm := acEquiv_slot2_mul_normalClosure gZ3 gY3 (P 0) (P 1)
      (hMem (genX⁻¹ * genY)) (gX3⁻¹ * gZ3)
    have hg : (gX3⁻¹ * gZ3) * lift3 gZ3 gY3 (genX⁻¹ * genY) = gX3⁻¹ * gY3 := by
      simp only [map_mul, map_inv, lift3_genX, lift3_genY]; group
    rwa [hg] at hm
  have h3c : ACEquiv ![lift3 gZ3 gY3 (P 0), lift3 gZ3 gY3 (P 1), gX3⁻¹ * gY3]
      ![lift3 gY3 gZ3 (autSwap (P 0)), lift3 gY3 gZ3 (autSwap (P 1)), gX3 * gY3⁻¹] := by
    rw [lift3_autSwap gY3 gZ3 (P 0), lift3_autSwap gY3 gZ3 (P 1)]
    exact (acEquiv_three_inv_slot2 _ _ _ _ rfl).trans
      (acEquiv_three_conj_slot2 _ _ _ gX3 _ (by group))
  have h4 : ACEquiv
      ![lift3 gY3 gZ3 (autSwap (P 0)), lift3 gY3 gZ3 (autSwap (P 1)), gX3 * gY3⁻¹]
      ![lift3 gZ3 gX3 (P 0), lift3 gZ3 gX3 (P 1), gX3 * gY3⁻¹] := by
    have hs := acEquiv_subst_both_via_slot2 gY3 gX3 gZ3 (autSwap (P 0)) (autSwap (P 1))
    rwa [lift3_autSwap gX3 gZ3 (P 0), lift3_autSwap gX3 gZ3 (P 1)] at hs
  have h5a : ACEquiv ![lift3 gZ3 gX3 (P 0), lift3 gZ3 gX3 (P 1), gX3 * gY3⁻¹]
      ![lift3 gZ3 gX3 (P 0), lift3 gZ3 gX3 (P 1), gY3 * gX3⁻¹] :=
    acEquiv_three_inv_slot2 _ _ _ _ (by group)
  have h5b : ACEquiv ![lift3 gZ3 gX3 (P 0), lift3 gZ3 gX3 (P 1), gY3 * gX3⁻¹]
      ![lift3 gZ3 gX3 (P 0), lift3 gZ3 gX3 (P 1), gY3 * gZ3⁻¹] := by
    have hm := acEquiv_slot2_mul_normalClosure gZ3 gX3 (P 0) (P 1)
      (hMem (genY * genX⁻¹)) (gY3 * gX3⁻¹)
    have hg : (gY3 * gX3⁻¹) * lift3 gZ3 gX3 (genY * genX⁻¹) = gY3 * gZ3⁻¹ := by
      simp only [map_mul, map_inv, lift3_genX, lift3_genY]; group
    rwa [hg] at hm
  have h6 : ACEquiv ![lift3 gZ3 gX3 (P 0), lift3 gZ3 gX3 (P 1), gY3 * gZ3⁻¹]
      ![lift3 gX3 gY3 (autSwap (P 0)), lift3 gX3 gY3 (autSwap (P 1)), gY3 * gZ3⁻¹] := by
    have hs := acEquiv_subst_both_via_slot2 gZ3 gY3 gX3 (P 0) (P 1)
    rwa [← lift3_autSwap gX3 gY3 (P 0), ← lift3_autSwap gX3 gY3 (P 1)] at hs
  have h7a : ACEquiv
      ![lift3 gX3 gY3 (autSwap (P 0)), lift3 gX3 gY3 (autSwap (P 1)), gY3 * gZ3⁻¹]
      ![lift3 gX3 gY3 (autSwap (P 0)), lift3 gX3 gY3 (autSwap (P 1)), gZ3 * gY3⁻¹] :=
    acEquiv_three_inv_slot2 _ _ _ _ (by group)
  have h7b : ACEquiv
      ![lift3 gX3 gY3 (autSwap (P 0)), lift3 gX3 gY3 (autSwap (P 1)), gZ3 * gY3⁻¹]
      ![lift3 gX3 gY3 (autSwap (P 0)), lift3 gX3 gY3 (autSwap (P 1)), gZ3] := by
    have hm := acEquiv_slot2_mul_normalClosure gX3 gY3
      (autSwap (P 0)) (autSwap (P 1)) (hMemSw genY) (gZ3 * gY3⁻¹)
    have hg : (gZ3 * gY3⁻¹) * lift3 gX3 gY3 genY = gZ3 := by
      simp only [lift3_genY]; group
    rwa [hg] at hm
  exact (h1.trans (h2.trans (h3a.trans (h3b.trans (h3c.trans
    (h4.trans (h5a.trans (h5b.trans (h6.trans (h7a.trans h7b)))))))))).symm

/-- **Theorem 7b (Universal 1-Stabilized `MulAut (FreeGroup (Fin 2))`-Invariance Without Renaming)**:
For every balanced 2-generator presentation `P : BalancedPresentation 2` of the trivial group
(`presentationNormalClosure P = ⊤`) and every `φ : MulAut (FreeGroup (Fin 2))`, `stabilizePresentation`
makes `applyAut φ P` Andrews–Curtis equivalent to `P` in `BalancedPresentation 3`. -/
theorem acEquiv_stabilizePresentation_applyAut_of_normalClosure_eq_top
    {P : BalancedPresentation 2} (hP : presentationNormalClosure P = ⊤)
    (φ : MulAut (FreeGroup (Fin 2))) :
    ACEquiv (stabilizePresentation (applyAut φ P)) (stabilizePresentation P) := by
  let G : Subgroup (MulAut (FreeGroup (Fin 2))) :=
    { carrier := { ψ | ∀ Q : BalancedPresentation 2, presentationNormalClosure Q = ⊤ →
        ACEquiv (stabilizePresentation (applyAut ψ Q)) (stabilizePresentation Q) }
      one_mem' := by intro Q _; rw [applyAut_one]; exact ACEquiv.refl _
      mul_mem' := by
        intro α β hα hβ Q hQ
        rw [applyAut_mul]
        exact (hα (applyAut β Q) (presentationNormalClosure_applyAut_eq_top β hQ)).trans (hβ Q hQ)
      inv_mem' := by
        intro α hα Q hQ
        let R := applyAut α⁻¹ Q
        have hR : presentationNormalClosure R = ⊤ :=
          presentationNormalClosure_applyAut_eq_top α⁻¹ hQ
        have hEq : applyAut α R = Q := by
          dsimp only [R]; rw [← applyAut_mul, mul_inv_cancel, applyAut_one]
        have h1 := (hα R hR).symm
        rwa [hEq] at h1 }
  have hTx : autTransvectionX ∈ G := fun Q hQ => acEquiv_stabilizePresentation_autTransvectionX hQ
  have hSw : autSwap ∈ G := fun Q hQ => acEquiv_stabilizePresentation_autSwap hQ
  have hTy : autTransvectionY ∈ G := by
    rw [autTransvectionY_eq_conj_autSwap]
    exact G.mul_mem (G.mul_mem hSw hTx) hSw
  have hInn (c : FreeGroup (Fin 2)) : innerAut c ∈ G := fun Q _ =>
    acEquiv_stabilizePresentation (acEquiv_innerAut c Q)
  have hPlus : AutPlusF2 ≤ G := by
    refine (Subgroup.closure_le G).mpr ?_
    rintro ξ (hgen | ⟨c, rfl⟩)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgen
      rcases hgen with rfl | rfl
      · exact hTx
      · exact hTy
    · exact hInn c
  have hBS : autBraidS ∈ G := hPlus autBraidS_mem_autPlusF2
  have hIX : autInvertX ∈ G := by
    rw [autInvertX_eq_autSwap_mul_braidS]; exact G.mul_mem hSw hBS
  have hIY : autInvertY ∈ G := by
    rw [autInvertY_eq_braidS_mul_autSwap]; exact G.mul_mem hBS hSw
  have hNiel : NielsenAutF2 ≤ G := by
    refine (Subgroup.closure_le G).mpr ?_
    rintro ξ (hgen | ⟨c, rfl⟩)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgen
      rcases hgen with rfl | rfl | rfl | rfl | rfl
      · exact hSw
      · exact hIX
      · exact hIY
      · exact hTx
      · exact hTy
    · exact hInn c
  have hMem : φ ∈ G := hNiel (mem_nielsenAutF2 φ)
  exact hMem P hP

/-- Helper: `N = ⊤` in `FreeGroup (Fin 2)` whenever `genX ∈ N` and `genY ∈ N`. -/
lemma subgroup_eq_top_of_genX_genY_mem {N : Subgroup (FreeGroup (Fin 2))}
    (hx : genX ∈ N) (hy : genY ∈ N) : N = ⊤ := by
  rw [eq_top_iff]
  intro w _
  let L := w.toWord
  have hw : w = FreeGroup.mk L := (FreeGroup.mk_toWord (x := w)).symm
  rw [hw]
  induction L with
  | nil =>
    rw [← FreeGroup.one_eq_mk]; exact N.one_mem
  | cons hd tl ih =>
    rcases hd with ⟨k, b⟩
    have hmk : FreeGroup.mk ((k, b) :: tl) = signedGen k b * FreeGroup.mk tl := by
      have hhd : signedGen k b = FreeGroup.mk [(k, b)] := by cases b <;> rfl
      rw [hhd, FreeGroup.mul_mk]; rfl
    rw [hmk]
    refine N.mul_mem ?_ ih
    fin_cases k <;> cases b
    · exact N.inv_mem hx
    · exact hx
    · exact N.inv_mem hy
    · exact hy

/-- The Akbulut–Kirby presentation series
`AK(n) = ⟨x, y | x^n * (y^(n + 1))⁻¹, x * y * x * y⁻¹ * x⁻¹ * y⁻¹⟩` (`n : ℤ`).
At `n = 3`, `akbulutKirby 3` is `AK(3)` (length-13 benchmark class `13_1`). -/
def akbulutKirby (n : ℤ) : BalancedPresentation 2 :=
  ![genX ^ n * (genY ^ (n + 1))⁻¹, genX * genY * genX * genY⁻¹ * genX⁻¹ * genY⁻¹]

private lemma relN_mul {G : Type*} [Group G] {N : Subgroup G} (hN : N.Normal)
    {a₁ b₁ a₂ b₂ : G} (h₁ : a₁ * b₁⁻¹ ∈ N) (h₂ : a₂ * b₂⁻¹ ∈ N) :
    (a₁ * a₂) * (b₁ * b₂)⁻¹ ∈ N := by
  have hEq : (a₁ * a₂) * (b₁ * b₂)⁻¹ = (a₁ * (a₂ * b₂⁻¹) * a₁⁻¹) * (a₁ * b₁⁻¹) := by group
  rw [hEq]
  exact N.mul_mem (hN.conj_mem _ h₂ a₁) h₁

private lemma relN_inv {G : Type*} [Group G] {N : Subgroup G} (hN : N.Normal)
    {a b : G} (h : a * b⁻¹ ∈ N) :
    a⁻¹ * b⁻¹⁻¹ ∈ N := by
  have h1 : (a * b⁻¹)⁻¹ ∈ N := N.inv_mem h
  have h2 := hN.conj_mem _ h1 a⁻¹
  have hEq : a⁻¹ * (a * b⁻¹)⁻¹ * a⁻¹⁻¹ = a⁻¹ * b⁻¹⁻¹ := by group
  rwa [hEq] at h2

private lemma relN_zpow {G : Type*} [Group G] {N : Subgroup G} (hN : N.Normal)
    {a b : G} (h : a * b⁻¹ ∈ N) :
    ∀ k : ℤ, a ^ k * (b ^ k)⁻¹ ∈ N := by
  have hNat : ∀ m : ℕ, a ^ m * (b ^ m)⁻¹ ∈ N := by
    intro m
    induction m with
    | zero => simp [N.one_mem]
    | succ m ih =>
      rw [pow_succ, pow_succ]
      exact relN_mul hN ih h
  intro k
  cases k with
  | ofNat m => simpa using hNat m
  | negSucc m =>
    simp only [zpow_negSucc]
    exact relN_inv hN (hNat (m + 1))

private lemma conj_zpow_eq {G : Type*} [Group G] (c u : G) :
    ∀ k : ℤ, (c * u * c⁻¹) ^ k = c * u ^ k * c⁻¹ := by
  have hNat : ∀ m : ℕ, (c * u * c⁻¹) ^ m = c * u ^ m * c⁻¹ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_succ, ih]; group
  intro k
  cases k with
  | ofNat m => simp [hNat m]
  | negSucc m =>
    simp only [zpow_negSucc, hNat (m + 1)]
    group

private lemma inv_mul_zpow_mul {G : Type*} [Group G] (a : G) (k : ℤ) :
    a⁻¹ * a ^ k * a = a ^ k := by
  have h1 : a ^ k * a = a ^ (k + 1) := by rw [zpow_add, zpow_one]
  calc
    a⁻¹ * a ^ k * a = a ^ (-1 : ℤ) * (a ^ k * a) := by rw [zpow_neg_one]; group
    _ = a ^ (-1 : ℤ) * a ^ (k + 1) := by rw [h1]
    _ = a ^ ((-1 : ℤ) + (k + 1)) := (zpow_add a (-1) (k + 1)).symm
    _ = a ^ k := by
      have ho : (-1 : ℤ) + (k + 1) = k := by omega
      rw [ho]

/-- Every Akbulut–Kirby presentation `akbulutKirby n` (`n : ℤ`) presents the trivial group. -/
theorem normalClosure_akbulutKirby_eq_top (n : ℤ) :
    presentationNormalClosure (akbulutKirby n) = ⊤ := by
  let N := presentationNormalClosure (akbulutKirby n)
  have hN : N.Normal := Subgroup.normalClosure_normal
  have hR0 : genX ^ n * (genY ^ (n + 1))⁻¹ ∈ N := rel_mem_presentationNormalClosure (akbulutKirby n) 0
  have hR1 : genX * genY * genX * genY⁻¹ * genX⁻¹ * genY⁻¹ ∈ N :=
    rel_mem_presentationNormalClosure (akbulutKirby n) 1
  have hBraid : (genY⁻¹ * genX * genY⁻¹⁻¹) * (genX * genY * genX⁻¹)⁻¹ ∈ N := by
    have hc := hN.conj_mem _ hR1 genY⁻¹
    have hEq : genY⁻¹ * (genX * genY * genX * genY⁻¹ * genX⁻¹ * genY⁻¹) * genY⁻¹⁻¹ =
        (genY⁻¹ * genX * genY⁻¹⁻¹) * (genX * genY * genX⁻¹)⁻¹ := by group
    rwa [hEq] at hc
  have hPow := relN_zpow hN hBraid n
  rw [conj_zpow_eq genY⁻¹ genX n, conj_zpow_eq genX genY n, inv_inv] at hPow
  have hLHS : (genY⁻¹ * genX ^ n * genY) * (genY ^ (n + 1))⁻¹ ∈ N := by
    have hc := hN.conj_mem _ hR0 genY⁻¹
    have hEq : genY⁻¹ * (genX ^ n * (genY ^ (n + 1))⁻¹) * genY⁻¹⁻¹ =
        (genY⁻¹ * genX ^ n * genY) * (genY ^ (n + 1))⁻¹ := by
      have hcomm : genY⁻¹ * (genY ^ (n + 1))⁻¹ * genY = (genY ^ (n + 1))⁻¹ := by
        rw [← zpow_neg, inv_mul_zpow_mul]
      calc
        genY⁻¹ * (genX ^ n * (genY ^ (n + 1))⁻¹) * genY⁻¹⁻¹
            = (genY⁻¹ * genX ^ n * genY) * (genY⁻¹ * (genY ^ (n + 1))⁻¹ * genY) := by group
        _ = (genY⁻¹ * genX ^ n * genY) * (genY ^ (n + 1))⁻¹ := by rw [hcomm]
    rwa [hEq] at hc
  have hMid : genX ^ n * (genX * genY ^ n * genX⁻¹)⁻¹ ∈ N := by
    have h1 : genX ^ n * (genY⁻¹ * genX ^ n * genY)⁻¹ ∈ N := by
      have ha := N.mul_mem hR0 (N.inv_mem hLHS)
      have he : (genX ^ n * (genY ^ (n + 1))⁻¹) *
          ((genY⁻¹ * genX ^ n * genY) * (genY ^ (n + 1))⁻¹)⁻¹ =
          genX ^ n * (genY⁻¹ * genX ^ n * genY)⁻¹ := by group
      rwa [he] at ha
    have hb := N.mul_mem h1 hPow
    have he2 : (genX ^ n * (genY⁻¹ * genX ^ n * genY)⁻¹) *
        ((genY⁻¹ * genX ^ n * genY) * (genX * genY ^ n * genX⁻¹)⁻¹) =
        genX ^ n * (genX * genY ^ n * genX⁻¹)⁻¹ := by group
    rwa [he2] at hb
  have hXYn : genX ^ n * (genY ^ n)⁻¹ ∈ N := by
    have hc := hN.conj_mem _ hMid genX⁻¹
    have hEq : genX⁻¹ * (genX ^ n * (genX * genY ^ n * genX⁻¹)⁻¹) * genX⁻¹⁻¹ =
        genX ^ n * (genY ^ n)⁻¹ := by
      have hcomm : genX⁻¹ * genX ^ n * genX = genX ^ n := inv_mul_zpow_mul genX n
      calc
        genX⁻¹ * (genX ^ n * (genX * genY ^ n * genX⁻¹)⁻¹) * genX⁻¹⁻¹
            = (genX⁻¹ * genX ^ n * genX) * (genY ^ n)⁻¹ := by group
        _ = genX ^ n * (genY ^ n)⁻¹ := by rw [hcomm]
    rwa [hEq] at hc
  have hyMem : genY ∈ N := by
    have hm := N.mul_mem (N.inv_mem hR0) hXYn
    have hEq : (genX ^ n * (genY ^ (n + 1))⁻¹)⁻¹ * (genX ^ n * (genY ^ n)⁻¹) = genY := by
      have hsplit : genY ^ (n + 1) = genY * genY ^ n := by
        rw [add_comm, zpow_add, zpow_one]
      rw [hsplit]; group
    rwa [hEq] at hm
  have hxMem : genX ∈ N := by
    have hy1 : genY * 1⁻¹ ∈ N := by simpa using hyMem
    have hyi1 : genY⁻¹ * 1⁻¹ ∈ N := by simpa using N.inv_mem hyMem
    have hx1 : genX * 1⁻¹ ∈ N := by
      have s1 : (genX * genY) * (genX * 1)⁻¹ ∈ N :=
        relN_mul hN (by simp [N.one_mem]) hy1
      have s2 : (genX * genY * genX) * (genX * 1 * genX)⁻¹ ∈ N :=
        relN_mul hN s1 (by simp [N.one_mem])
      have s3 : (genX * genY * genX * genY⁻¹) * (genX * 1 * genX * 1)⁻¹ ∈ N :=
        relN_mul hN s2 hyi1
      have s4 : (genX * genY * genX * genY⁻¹ * genX⁻¹) * (genX * 1 * genX * 1 * genX⁻¹)⁻¹ ∈ N :=
        relN_mul hN s3 (by simp [N.one_mem])
      have s5 : (genX * genY * genX * genY⁻¹ * genX⁻¹ * genY⁻¹) *
          (genX * 1 * genX * 1 * genX⁻¹ * 1)⁻¹ ∈ N :=
        relN_mul hN s4 hyi1
      have hSimp : (genX * 1 * genX * 1 * genX⁻¹ * 1) = genX := by group
      rw [hSimp] at s5
      have hm := N.mul_mem (N.inv_mem s5) hR1
      have he : ((genX * genY * genX * genY⁻¹ * genX⁻¹ * genY⁻¹) * genX⁻¹)⁻¹ *
          (genX * genY * genX * genY⁻¹ * genX⁻¹ * genY⁻¹) = genX * 1⁻¹ := by group
      rwa [he] at hm
    simpa using hx1
  exact subgroup_eq_top_of_genX_genY_mem hxMem hyMem

/-- 1-stabilized `MulAut (FreeGroup (Fin 2))`-invariance of `akbulutKirby n` for all `n : ℤ`. -/
theorem acEquiv_stabilizePresentation_applyAut_akbulutKirby (n : ℤ)
    (φ : MulAut (FreeGroup (Fin 2))) :
    ACEquiv
      (stabilizePresentation (applyAut φ (akbulutKirby n)))
      (stabilizePresentation (akbulutKirby n)) :=
  acEquiv_stabilizePresentation_applyAut_of_normalClosure_eq_top
    (normalClosure_akbulutKirby_eq_top n) φ

/-! #### Pure-Kernel Normal-Closure DAG Checker and `X2 = T(1, 2; 3, 1)` Trivial-Group Theorem -/

/-- Atomic normal-closure derivation step over `WordTwo`. -/
inductive NCDagOp : Type
  | given0 : NCDagOp
  | given1 : NCDagOp
  | inv : Nat → NCDagOp
  | rot : Nat → NCDagOp
  | mul : Nat → Nat → NCDagOp

/-- Single-letter left rotation followed by free reduction on `WordTwo`. -/
def rotWord1 : WordTwo → WordTwo
  | [] => []
  | a :: tl => wordReduce (tl ++ [a])

lemma evalWord_rotWord1_mem {N : Subgroup (FreeGroup (Fin 2))} (hN : N.Normal)
    (w : WordTwo) (hw : evalWord w ∈ N) :
    evalWord (rotWord1 w) ∈ N := by
  cases w with
  | nil => simpa [rotWord1] using hw
  | cons a tl =>
    dsimp only [rotWord1]
    rw [evalWord_wordReduce, evalWord_append]
    rcases a with ⟨g, s⟩
    have hCons : evalWord ((g, s) :: tl) = signedGen (genIdx g) s * evalWord tl := rfl
    have hSingle : evalWord [(g, s)] = signedGen (genIdx g) s := by simp [evalWord]
    rw [hSingle]
    rw [hCons] at hw
    have hc := hN.conj_mem _ hw (signedGen (genIdx g) s)⁻¹
    have hEq : (signedGen (genIdx g) s)⁻¹ * (signedGen (genIdx g) s * evalWord tl) *
        (signedGen (genIdx g) s)⁻¹⁻¹ = evalWord tl * signedGen (genIdx g) s := by group
    rwa [hEq] at hc

/-- Safe 0-indexed list lookup on `List WordTwo`. -/
def nthWord : List WordTwo → Nat → Option WordTwo
  | [], _ => none
  | hd :: _, 0 => some hd
  | _ :: tl, k + 1 => nthWord tl k

lemma nthWord_mem_all {P : WordTwo → Prop} :
    ∀ (env : List WordTwo), (∀ w ∈ env, P w) →
      ∀ (k : Nat) (w : WordTwo), nthWord env k = some w → P w := by
  intro env
  induction env with
  | nil => intro _ k w h; cases h
  | cons hd tl ih =>
    intro hAll k w h
    cases k with
    | zero =>
      injection h with hEq; subst hEq
      exact hAll hd List.mem_cons_self
    | succ k =>
      exact ih (fun u hu => hAll u (List.mem_cons_of_mem _ hu)) k w h

/-- Evaluate one normal-closure DAG operation against `(r0, r1, env)`. -/
def evalNCDagOp (r0 r1 : WordTwo) (env : List WordTwo) : NCDagOp → Option WordTwo
  | .given0 => some r0
  | .given1 => some r1
  | .inv i =>
    match nthWord env i with
    | some w => some (invWord w)
    | none => none
  | .rot i =>
    match nthWord env i with
    | some w => some (rotWord1 w)
    | none => none
  | .mul i j =>
    match nthWord env i, nthWord env j with
    | some u, some v => some (wordReduce (u ++ v))
    | _, _ => none

/-- Pure-kernel validator for a normal-closure DAG starting from `(r0, r1)`. -/
def checkNCDagAux (r0 r1 : WordTwo) (env : List WordTwo) :
    List (NCDagOp × WordTwo) → Option (List WordTwo)
  | [] => some env
  | (op, expected) :: rest =>
    match evalNCDagOp r0 r1 env op with
    | some w =>
      match beqWord w expected with
      | true => checkNCDagAux r0 r1 (env ++ [expected]) rest
      | false => none
    | none => none

/-- Check that `dag` derives both `[letX]` at `idxX` and `[letY]` at `idxY`. -/
def checkNCDagBothGens (r0 r1 : WordTwo) (dag : List (NCDagOp × WordTwo))
    (idxX idxY : Nat) : Bool :=
  match checkNCDagAux r0 r1 [] dag with
  | some env =>
    match nthWord env idxX, nthWord env idxY with
    | some wx, some wy => beqWord wx [letX] && beqWord wy [letY]
    | _, _ => false
  | none => false

lemma evalNCDagOp_sound {N : Subgroup (FreeGroup (Fin 2))} (hN : N.Normal)
    {r0 r1 : WordTwo} (hr0 : evalWord r0 ∈ N) (hr1 : evalWord r1 ∈ N)
    {env : List WordTwo} (hEnv : ∀ w ∈ env, evalWord w ∈ N)
    (op : NCDagOp) (wc : WordTwo) (hOp : evalNCDagOp r0 r1 env op = some wc) :
    evalWord wc ∈ N := by
  cases op with
  | given0 => dsimp only [evalNCDagOp] at hOp; injection hOp with h1; subst h1; exact hr0
  | given1 => dsimp only [evalNCDagOp] at hOp; injection hOp with h1; subst h1; exact hr1
  | inv i =>
    dsimp only [evalNCDagOp] at hOp
    cases hni : nthWord env i with
    | none => rw [hni] at hOp; cases hOp
    | some u =>
      rw [hni] at hOp; injection hOp with h1; subst h1
      rw [evalWord_invWord]
      exact N.inv_mem (nthWord_mem_all env hEnv i u hni)
  | rot i =>
    dsimp only [evalNCDagOp] at hOp
    cases hni : nthWord env i with
    | none => rw [hni] at hOp; cases hOp
    | some u =>
      rw [hni] at hOp; injection hOp with h1; subst h1
      exact evalWord_rotWord1_mem hN u (nthWord_mem_all env hEnv i u hni)
  | mul i j =>
    dsimp only [evalNCDagOp] at hOp
    cases hni : nthWord env i with
    | none => rw [hni] at hOp; cases hOp
    | some u =>
      cases hnj : nthWord env j with
      | none => rw [hni, hnj] at hOp; cases hOp
      | some v =>
        rw [hni, hnj] at hOp; injection hOp with h1; subst h1
        rw [evalWord_wordReduce, evalWord_append]
        exact N.mul_mem (nthWord_mem_all env hEnv i u hni) (nthWord_mem_all env hEnv j v hnj)

lemma checkNCDagAux_sound {N : Subgroup (FreeGroup (Fin 2))} (hN : N.Normal)
    {r0 r1 : WordTwo} (hr0 : evalWord r0 ∈ N) (hr1 : evalWord r1 ∈ N) :
    ∀ (steps : List (NCDagOp × WordTwo)) (env out : List WordTwo),
      (∀ w ∈ env, evalWord w ∈ N) →
      checkNCDagAux r0 r1 env steps = some out →
      ∀ w ∈ out, evalWord w ∈ N := by
  intro steps
  induction steps with
  | nil =>
    intro env out hEnv hEq
    injection hEq with hOut; subst hOut; exact hEnv
  | cons hd tl ih =>
    rcases hd with ⟨op, expected⟩
    intro env out hEnv hCheck
    unfold checkNCDagAux at hCheck
    cases hComp : evalNCDagOp r0 r1 env op with
    | none => simp [hComp] at hCheck
    | some wc =>
      simp only [hComp] at hCheck
      cases hBeq : beqWord wc expected with
      | false => simp [hBeq] at hCheck
      | true =>
        simp only [hBeq] at hCheck
        have hEqW : wc = expected := beqWord_eq_true hBeq
        subst hEqW
        have hMemW : evalWord wc ∈ N := evalNCDagOp_sound hN hr0 hr1 hEnv op wc hComp
        refine ih (env ++ [wc]) out ?_ hCheck
        intro u hu
        rcases List.mem_append.mp hu with h1 | h2
        · exact hEnv u h1
        · simp only [List.mem_singleton] at h2; subst h2; exact hMemW

lemma normalClosure_eq_top_of_checkNCDagBothGens {P : BalancedPresentation 2}
    {r0 r1 : WordTwo} (hr0 : evalWord r0 = P 0) (hr1 : evalWord r1 = P 1)
    {dag : List (NCDagOp × WordTwo)} {idxX idxY : Nat}
    (hOk : checkNCDagBothGens r0 r1 dag idxX idxY = true) :
    presentationNormalClosure P = ⊤ := by
  let N := presentationNormalClosure P
  have hN : N.Normal := Subgroup.normalClosure_normal
  have hM0 : evalWord r0 ∈ N := by rw [hr0]; exact rel_mem_presentationNormalClosure P 0
  have hM1 : evalWord r1 ∈ N := by rw [hr1]; exact rel_mem_presentationNormalClosure P 1
  unfold checkNCDagBothGens at hOk
  cases hOut : checkNCDagAux r0 r1 [] dag with
  | none => simp [hOut] at hOk
  | some env =>
    simp only [hOut] at hOk
    have hAll : ∀ w ∈ env, evalWord w ∈ N :=
      checkNCDagAux_sound hN hM0 hM1 dag [] env (by intro _ h; cases h) hOut
    cases hnx : nthWord env idxX with
    | none => simp [hnx] at hOk
    | some wx =>
      cases hny : nthWord env idxY with
      | none => simp [hnx, hny] at hOk
      | some wy =>
        simp only [hnx, hny] at hOk
        rcases Bool.and_eq_true_iff.mp hOk with ⟨hbx, hby⟩
        have hwx := beqWord_eq_true hbx; subst hwx
        have hwy := beqWord_eq_true hby; subst hwy
        have hxMem : genX ∈ N := by
          have hm := nthWord_mem_all env hAll idxX [letX] hnx
          simpa [evalWord_cons_letX, evalWord_nil] using hm
        have hyMem : genY ∈ N := by
          have hm := nthWord_mem_all env hAll idxY [letY] hny
          simpa [evalWord_cons_letY, evalWord_nil] using hm
        exact subgroup_eq_top_of_genX_genY_mem hxMem hyMem

private def x2NormalClosureDAG : List (NCDagOp × WordTwo) := [
  (.given0, [letX, letX, letX, letX, letY, letXi, letY]),
  (.rot 0, [letX, letX, letX, letY, letXi, letY, letX]),
  (.rot 1, [letX, letX, letY, letXi, letY, letX, letX]),
  (.rot 2, [letX, letY, letXi, letY, letX, letX, letX]),
  (.inv 0, [letYi, letX, letYi, letXi, letXi, letXi, letXi]),
  (.rot 4, [letX, letYi, letXi, letXi, letXi, letXi, letYi]),
  (.given1, [letY, letY, letY, letX, letYi, letYi, letX]),
  (.rot 6, [letY, letY, letX, letYi, letYi, letX, letY]),
  (.rot 7, [letY, letX, letYi, letYi, letX, letY, letY]),
  (.mul 5 8, [letX, letYi, letXi, letXi, letXi, letYi, letYi, letX, letY, letY]),
  (.rot 9, [letYi, letXi, letXi, letXi, letYi, letYi, letX, letY, letY, letX]),
  (.rot 10, [letXi, letXi, letXi, letYi, letYi, letX, letY, letY, letX, letYi]),
  (.inv 6, [letXi, letY, letY, letXi, letYi, letYi, letYi]),
  (.rot 12, [letY, letY, letXi, letYi, letYi, letYi, letXi]),
  (.mul 13 3, [letY, letY, letXi, letYi, letYi, letXi, letY, letX, letX, letX]),
  (.rot 14, [letY, letXi, letYi, letYi, letXi, letY, letX, letX, letX, letY]),
  (.mul 11 15, [letXi, letXi, letXi, letYi, letX, letX, letX, letY]),
  (.mul 3 16, [letX, letY, letX, letX, letY]),
  (.rot 5, [letYi, letXi, letXi, letXi, letXi, letYi, letX]),
  (.rot 18, [letXi, letXi, letXi, letXi, letYi, letX, letYi]),
  (.rot 19, [letXi, letXi, letXi, letYi, letX, letYi, letXi]),
  (.rot 8, [letX, letYi, letYi, letX, letY, letY, letY]),
  (.rot 13, [letY, letXi, letYi, letYi, letYi, letXi, letY]),
  (.rot 22, [letXi, letYi, letYi, letYi, letXi, letY, letY]),
  (.rot 23, [letYi, letYi, letYi, letXi, letY, letY, letXi]),
  (.rot 24, [letYi, letYi, letXi, letY, letY, letXi, letYi]),
  (.mul 21 25, [letX, letYi, letYi, letX, letY, letXi, letY, letY, letXi, letYi]),
  (.rot 26, [letYi, letYi, letX, letY, letXi, letY, letY, letXi, letYi, letX]),
  (.rot 27, [letYi, letX, letY, letXi, letY, letY, letXi, letYi, letX, letYi]),
  (.rot 3, [letY, letXi, letY, letX, letX, letX, letX]),
  (.mul 29 20, [letY, letXi, letY, letX, letYi, letX, letYi, letXi]),
  (.mul 28 30, [letYi, letX, letY, letXi, letY, letX, letYi, letXi]),
  (.rot 31, [letX, letY, letXi, letY, letX, letYi, letXi, letYi]),
  (.mul 20 32, [letXi, letXi, letYi, letXi, letYi]),
  (.rot 21, [letYi, letYi, letX, letY, letY, letY, letX]),
  (.rot 34, [letYi, letX, letY, letY, letY, letX, letYi]),
  (.rot 35, [letX, letY, letY, letY, letX, letYi, letYi]),
  (.mul 36 6, [letX, letY, letY, letY, letX, letY, letX, letYi, letYi, letX]),
  (.rot 37, [letY, letY, letY, letX, letY, letX, letYi, letYi, letX, letX]),
  (.rot 38, [letY, letY, letX, letY, letX, letYi, letYi, letX, letX, letY]),
  (.rot 39, [letY, letX, letY, letX, letYi, letYi, letX, letX, letY, letY]),
  (.mul 33 40, [letXi, letYi, letYi, letX, letX, letY, letY]),
  (.rot 20, [letXi, letXi, letYi, letX, letYi, letXi, letXi]),
  (.rot 42, [letXi, letYi, letX, letYi, letXi, letXi, letXi]),
  (.rot 29, [letXi, letY, letX, letX, letX, letX, letY]),
  (.rot 25, [letYi, letXi, letY, letY, letXi, letYi, letYi]),
  (.mul 44 45, [letXi, letY, letX, letX, letX, letY, letY, letXi, letYi, letYi]),
  (.rot 46, [letY, letX, letX, letX, letY, letY, letXi, letYi, letYi, letXi]),
  (.rot 47, [letX, letX, letX, letY, letY, letXi, letYi, letYi, letXi, letY]),
  (.mul 34 43, [letYi, letYi, letX, letY, letY, letX, letYi, letXi, letXi, letXi]),
  (.rot 49, [letYi, letX, letY, letY, letX, letYi, letXi, letXi, letXi, letYi]),
  (.mul 48 50, [letX, letX, letX, letY, letXi, letXi, letXi, letYi]),
  (.mul 43 51, [letXi, letYi, letXi, letXi, letYi]),
  (.rot 30, [letXi, letY, letX, letYi, letX, letYi, letXi, letY]),
  (.mul 53 31, [letXi, letY, letX, letX, letYi, letXi]),
  (.rot 54, [letY, letX, letX, letYi, letXi, letXi]),
  (.mul 52 55, [letXi, letYi, letYi, letXi, letXi]),
  (.rot 56, [letYi, letYi, letXi, letXi, letXi]),
  (.mul 41 57, [letXi, letYi, letYi, letXi]),
  (.rot 58, [letYi, letYi, letXi, letXi]),
  (.rot 59, [letYi, letXi, letXi, letYi]),
  (.mul 17 60, [letX]),
  (.mul 23 25, [letXi, letYi, letYi, letYi, letXi, letXi, letY, letY, letXi, letYi]),
  (.rot 62, [letYi, letYi, letYi, letXi, letXi, letY, letY, letXi, letYi, letXi]),
  (.rot 63, [letYi, letYi, letXi, letXi, letY, letY, letXi, letYi, letXi, letYi]),
  (.rot 44, [letY, letX, letX, letX, letX, letY, letXi]),
  (.mul 65 21, [letY, letX, letX, letX, letX, letYi, letX, letY, letY, letY]),
  (.rot 66, [letX, letX, letX, letX, letYi, letX, letY, letY, letY, letY]),
  (.rot 67, [letX, letX, letX, letYi, letX, letY, letY, letY, letY, letX]),
  (.mul 22 4, [letY, letXi, letYi, letYi, letYi, letYi, letXi, letXi, letXi, letXi]),
  (.rot 69, [letXi, letYi, letYi, letYi, letYi, letXi, letXi, letXi, letXi, letY]),
  (.mul 68 70, [letX, letX, letX, letYi, letXi, letXi, letXi, letY]),
  (.rot 71, [letX, letX, letYi, letXi, letXi, letXi, letY, letX]),
  (.rot 72, [letX, letYi, letXi, letXi, letXi, letY, letX, letX]),
  (.mul 65 73, [letY, letX, letY, letX, letX]),
  (.mul 64 74, [letYi, letYi, letXi, letXi, letY, letY, letX]),
  (.rot 75, [letYi, letXi, letXi, letY, letY, letX, letYi]),
  (.rot 76, [letXi, letXi, letY, letY, letX, letYi, letYi]),
  (.rot 77, [letXi, letY, letY, letX, letYi, letYi, letXi]),
  (.rot 78, [letY, letY, letX, letYi, letYi, letXi, letXi]),
  (.mul 46 79, [letXi, letY, letX]),
  (.rot 80, [letY])
]


private def x2Word0 : WordTwo := [letX, letX, letX, letX, letY, letXi, letY]
private def x2Word1 : WordTwo := [letY, letY, letY, letX, letYi, letYi, letX]

/-- Pure-kernel normal-closure certificate (`0 native_decide`) that Gaur's fourth undecided
length-14 class `X2 = T(1, 2; 3, 1)` presents the trivial group. -/
theorem normalClosure_length14CensusX2_eq_top :
    presentationNormalClosure length14CensusX2 = ⊤ := by
  refine normalClosure_eq_top_of_checkNCDagBothGens
    (r0 := x2Word0) (r1 := x2Word1) (dag := x2NormalClosureDAG)
    (idxX := 61) (idxY := 81) ?_ ?_ rfl
  · change evalWord x2Word0 = twistedBSRelator 1 3
    dsimp only [x2Word0, twistedBSRelator]
    have h13 : (1 : ℤ) + 3 = 4 := rfl
    have hp4 : genX ^ (4 : ℕ) = genX * genX * genX * genX := by
      change genX ^ 2 * genX * genX = _; rw [pow_two]
    rw [h13, zpow_one]
    simp only [zpow_ofNat, hp4, evalWord_cons_letX, evalWord_cons_letXi, evalWord_cons_letY,
      evalWord_nil]
    try group
  · change evalWord x2Word1 = twistedBSRelatorY 2 1
    dsimp only [x2Word1, twistedBSRelatorY]
    have h21 : (2 : ℤ) + 1 = 3 := rfl
    have hp3 : genY ^ (3 : ℕ) = genY * genY * genY := by
      change genY ^ 2 * genY = _; rw [pow_two]
    have hp2 : genY ^ (2 : ℕ) = genY * genY := pow_two genY
    rw [h21]
    simp only [zpow_ofNat, hp3, hp2, evalWord_cons_letX, evalWord_cons_letY, evalWord_cons_letYi,
      evalWord_nil]
    try group

/-- **Theorem 7c (1-Stabilized Full `Aut(F₂)` Collapse of Gaur's Undecided Length-14 `X2` Orbit)**:
Every `Aut(F₂)` image of `length14CensusX2 = T(1, 2; 3, 1)` (in particular, all four length-14
presentations in Gaur's undecided `X2` block) becomes Andrews–Curtis equivalent to `X2` after a
single stabilization `stabilizePresentation`. -/
theorem acEquiv_stabilizePresentation_applyAut_length14CensusX2
    (φ : MulAut (FreeGroup (Fin 2))) :
    ACEquiv
      (stabilizePresentation (applyAut φ length14CensusX2))
      (stabilizePresentation length14CensusX2) :=
  acEquiv_stabilizePresentation_applyAut_of_normalClosure_eq_top
    normalClosure_length14CensusX2_eq_top φ

/-! ### Section 3: Complete Infinite Unstabilized Rank-2 `ACTrivial` Crosses of `T` and `SBM` -/

/-- Universal `b`-periodicity `T(0, b + 2; c, d) ~_{AC} T(0, b; c, d)` for all `b c d : ℤ`. -/
theorem acEquiv_twistedBSTower_zero_left_step_two (b c d : ℤ) :
    ACEquiv (twistedBSTower 0 (b + 2) c d) (twistedBSTower 0 b c d) := by
  have hR0 : twistedBSRelator 0 c = genX ^ c * genY ^ 2 := by
    dsimp only [twistedBSRelator]
    rw [zero_add, zpow_zero, inv_one, pow_two]
    group
  have hInit : twistedBSTower 0 (b + 2) c d =
      ![genX ^ c * genY ^ 2, twistedBSRelatorY (b + 2) d] := by
    funext i; fin_cases i
    · exact hR0
    · rfl
  have hFin : twistedBSTower 0 b c d =
      ![genX ^ c * genY ^ 2, twistedBSRelatorY b d] := by
    funext i; fin_cases i
    · exact hR0
    · rfl
  rw [hInit, hFin]
  have h1 :
      ACEquiv
        ![genX ^ c * genY ^ 2, twistedBSRelatorY (b + 2) d]
        ![genX ^ c * genY ^ 2,
          genY ^ (b + d) * (genX ^ c)⁻¹ * genX * (genY ^ 2)⁻¹ * (genY ^ b)⁻¹ * genX] :=
    acEquiv_mulInv_slot1 _ _ (genX⁻¹ * genY ^ b * genY ^ 2 * genX⁻¹) (by
      dsimp only [twistedBSRelatorY]
      have ha : (b + 2) + d = (b + d) + (2 : ℕ) := by omega
      have hb2 : b + 2 = b + (2 : ℕ) := by omega
      rw [ha, zpow_add genY (b + d) (2 : ℕ), hb2, zpow_add genY b (2 : ℕ)]
      simp only [zpow_natCast]
      group)
  have h2 :
      ACEquiv
        ![genX ^ c * genY ^ 2,
          genY ^ (b + d) * (genX ^ c)⁻¹ * genX * (genY ^ 2)⁻¹ * (genY ^ b)⁻¹ * genX]
        ![genX ^ c * genY ^ 2, twistedBSRelatorY b d] :=
    acEquiv_mul_slot1 _ _ (genX⁻¹ * genY ^ b * genY ^ 2) (by
      dsimp only [twistedBSRelatorY]
      have hcomm : (genX ^ c)⁻¹ * genX * genX ^ c = genX := by
        have hstep : genX * genX ^ c = genX ^ (1 + c) := by
          rw [zpow_add, zpow_one]
        calc
          (genX ^ c)⁻¹ * genX * genX ^ c = genX ^ (-c) * (genX * genX ^ c) := by
            rw [zpow_neg]; group
          _ = genX ^ (-c) * genX ^ (1 + c) := by rw [hstep]
          _ = genX ^ (-c + (1 + c)) := (zpow_add genX (-c) (1 + c)).symm
          _ = genX := by
            have ho : -c + (1 + c) = 1 := by omega
            rw [ho, zpow_one]
      calc
        genY ^ (b + d) * (genX ^ c)⁻¹ * genX * (genY ^ 2)⁻¹ * (genY ^ b)⁻¹ * genX *
            (genX⁻¹ * genY ^ b * genY ^ 2 * (genX ^ c * genY ^ 2) *
              (genX⁻¹ * genY ^ b * genY ^ 2)⁻¹)
            = genY ^ (b + d) * ((genX ^ c)⁻¹ * genX * genX ^ c) * (genY ^ b)⁻¹ * genX := by group
        _ = genY ^ (b + d) * genX * (genY ^ b)⁻¹ * genX := by rw [hcomm])
  exact h1.trans h2

/-- Along `a = 0` at `(c, d) = (3, 1)`, `twistedBSTower 0 b 3 1` is unstabilized rank-2 `ACTrivial`
for **every integer `b : ℤ`**. -/
theorem acTrivial_twistedBSTower_zero_left (b : ℤ) :
    ACTrivial (twistedBSTower 0 b 3 1) := by
  have hPos : ∀ n : ℕ, ACTrivial (twistedBSTower 0 (n : ℤ) 3 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | _ | m
      · exact acTrivial_twistedBSTower_zero_right 0
      · have h1 : ACEquiv (twistedBSTower 0 (-1 + 2) 3 1) (twistedBSTower 0 (-1) 3 1) :=
          acEquiv_twistedBSTower_zero_left_step_two (-1) 3 1
        have he : (-1 + 2 : ℤ) = ((1 : ℕ) : ℤ) := by omega
        rw [he] at h1
        exact h1.trans (acTrivial_twistedBSTower_neg_one_right 0)
      · have hs : ACEquiv (twistedBSTower 0 ((m : ℤ) + 2) 3 1) (twistedBSTower 0 (m : ℤ) 3 1) :=
          acEquiv_twistedBSTower_zero_left_step_two (m : ℤ) 3 1
        have he : ((m : ℤ) + 2) = (((m + 2 : ℕ) : ℤ)) := by omega
        rw [he] at hs
        exact hs.trans (ih m (by omega))
  by_cases hb : 0 ≤ b
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hb
    exact hPos n
  · have hRefl := (acEquiv_twistedBSTower_reflect_right 0 b 3 1).symm
    have hnn : 0 ≤ -b - 1 := by omega
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hnn
    rw [hn] at hRefl
    exact hRefl.trans (hPos n)

/-- Along `a = -3` at `(c, d) = (3, 1)`, `twistedBSTower (-3) b 3 1` is unstabilized rank-2
`ACTrivial` for **every integer `b : ℤ`**. -/
theorem acTrivial_twistedBSTower_neg_three_left (b : ℤ) :
    ACTrivial (twistedBSTower (-3) b 3 1) := by
  have hRefl := acEquiv_twistedBSTower_reflect_left 0 b 3 1
  have he : (-0 - 3 : ℤ) = -3 := by omega
  rw [he] at hRefl
  exact hRefl.trans (acTrivial_twistedBSTower_zero_left b)

/-- Universal `b`-step `T(-1, b + 1; 3, d) ~_{AC} T(-1, b; 3, d)` for all `b d : ℤ`. -/
theorem acEquiv_twistedBSTower_neg_one_left_step (b d : ℤ) :
    ACEquiv (twistedBSTower (-1) (b + 1) 3 d) (twistedBSTower (-1) b 3 d) := by
  have hR0 : twistedBSRelator (-1) 3 = genX ^ 2 * genY * genX * genY := by
    dsimp only [twistedBSRelator]
    have h13 : (-1 : ℤ) + 3 = 2 := rfl
    rw [h13, zpow_neg_one, inv_inv]
    simp only [zpow_ofNat]
  have hInit : twistedBSTower (-1) (b + 1) 3 d =
      ![genX ^ 2 * genY * genX * genY, twistedBSRelatorY (b + 1) d] := by
    funext i; fin_cases i
    · exact hR0
    · rfl
  have hFin : twistedBSTower (-1) b 3 d =
      ![genX ^ 2 * genY * genX * genY, twistedBSRelatorY b d] := by
    funext i; fin_cases i
    · exact hR0
    · rfl
  rw [hInit, hFin]
  have h1 :
      ACEquiv
        ![genX ^ 2 * genY * genX * genY, twistedBSRelatorY (b + 1) d]
        ![genX ^ 2 * genY * genX * genY,
          genY ^ (b + 1 + d) * genX * (genY ^ (b + 1))⁻¹ * genX⁻¹ * genY⁻¹ * genX⁻¹ * genY⁻¹] :=
    acEquiv_mulInv_slot1 _ _ (genX⁻¹ ^ 2) (by
      dsimp only [twistedBSRelatorY]
      group)
  have h2 :
      ACEquiv
        ![genX ^ 2 * genY * genX * genY,
          genY ^ (b + 1 + d) * genX * (genY ^ (b + 1))⁻¹ * genX⁻¹ * genY⁻¹ * genX⁻¹ * genY⁻¹]
        ![genX ^ 2 * genY * genX * genY,
          genY ^ (b + d) * genX * (genY ^ b)⁻¹ * genY⁻¹ * genX⁻¹ * genY⁻¹ * genX⁻¹] :=
    acEquiv_conj_slot1 _ _ genY⁻¹ (by
      have ha : b + 1 + d = 1 + (b + d) := by omega
      have hb : b + 1 = 1 + b := by omega
      rw [ha, zpow_add, hb, zpow_add, zpow_one]
      group)
  have h3 :
      ACEquiv
        ![genX ^ 2 * genY * genX * genY,
          genY ^ (b + d) * genX * (genY ^ b)⁻¹ * genY⁻¹ * genX⁻¹ * genY⁻¹ * genX⁻¹]
        ![genX ^ 2 * genY * genX * genY, twistedBSRelatorY b d] :=
    acEquiv_mul_slot1 _ _ genX⁻¹ (by
      dsimp only [twistedBSRelatorY]
      group)
  exact h1.trans (h2.trans h3)

/-- Universal `b`-independence `T(-1, b₁; 3, d) ~_{AC} T(-1, b₂; 3, d)` for all `b₁ b₂ d : ℤ`. -/
theorem acEquiv_twistedBSTower_neg_one_left_const (b₁ b₂ d : ℤ) :
    ACEquiv (twistedBSTower (-1) b₁ 3 d) (twistedBSTower (-1) b₂ 3 d) := by
  have hZero : ∀ b : ℤ, ACEquiv (twistedBSTower (-1) b 3 d) (twistedBSTower (-1) 0 3 d) := by
    intro b
    refine Int.induction_on b (ACEquiv.refl _) ?_ ?_
    · intro k ih
      exact (acEquiv_twistedBSTower_neg_one_left_step k d).trans ih
    · intro k ih
      exact (acEquiv_twistedBSTower_neg_one_left_step (-k - 1) d).symm.trans
        (by
          have he : (-k - 1 : ℤ) + 1 = -k := by omega
          rwa [he])
  exact (hZero b₁).trans (hZero b₂).symm

/-- Along `a = -1` at `(c, d) = (3, 1)`, `twistedBSTower (-1) b 3 1` is unstabilized rank-2
`ACTrivial` for **every integer `b : ℤ`**. -/
theorem acTrivial_twistedBSTower_neg_one_left (b : ℤ) :
    ACTrivial (twistedBSTower (-1) b 3 1) :=
  (acEquiv_twistedBSTower_neg_one_left_const b 0 1).trans
    (acTrivial_twistedBSTower_zero_right (-1))

/-- Along `a = -2` at `(c, d) = (3, 1)`, `twistedBSTower (-2) b 3 1` is unstabilized rank-2
`ACTrivial` for **every integer `b : ℤ`**. -/
theorem acTrivial_twistedBSTower_neg_two_left (b : ℤ) :
    ACTrivial (twistedBSTower (-2) b 3 1) := by
  have hRefl := acEquiv_twistedBSTower_reflect_left (-1) b 3 1
  have he : (-(-1) - 3 : ℤ) = -2 := by omega
  rw [he] at hRefl
  exact hRefl.trans (acTrivial_twistedBSTower_neg_one_left b)

/-! #### Complete 8-Line Unstabilized `ACTrivial` Cross of `SBM(m, n)` -/

private lemma acEquiv_sbm_one_pow_step :
    ∀ (d : ℕ) (A B : FreeGroup (Fin 2)),
      ACEquiv
        ![A * (genY⁻¹ * (genX⁻¹ ^ d) * genY) * B, baumslagSolitarRelatorY 1]
        ![A * (genX⁻¹ ^ (2 * d)) * B, baumslagSolitarRelatorY 1] := by
  intro d
  induction d with
  | zero =>
    intro A B
    simp only [Nat.mul_zero, pow_zero]
    have he : A * (genY⁻¹ * 1 * genY) * B = A * 1 * B := by group
    rw [he]; exact ACEquiv.refl _
  | succ d ih =>
    intro A B
    have hSplit :
        A * (genY⁻¹ * (genX⁻¹ ^ (d + 1)) * genY) * B =
          (A * (genY⁻¹ * (genX⁻¹ ^ d) * genY)) * (genY⁻¹ * genX⁻¹ * genY) * B := by
      rw [pow_succ]; group
    rw [hSplit]
    have h1 :
        ACEquiv
          ![(A * (genY⁻¹ * (genX⁻¹ ^ d) * genY)) * (genY⁻¹ * genX⁻¹ * genY) * B,
            baumslagSolitarRelatorY 1]
          ![A * (genY⁻¹ * (genX⁻¹ ^ d) * genY) * (genX⁻¹ ^ 2 * B),
            baumslagSolitarRelatorY 1] :=
      acEquiv_mul_slot0 _ _ B⁻¹ (by
        dsimp only [baumslagSolitarRelatorY]
        have h12 : (1 : ℤ) + 1 = 2 := rfl
        rw [h12, zpow_one]
        simp only [zpow_ofNat]
        group)
    have h2 := ih A (genX⁻¹ ^ 2 * B)
    have hEnd : A * (genX⁻¹ ^ (2 * d)) * (genX⁻¹ ^ 2 * B) =
        A * (genX⁻¹ ^ (2 * (d + 1))) * B := by
      have hm : 2 * (d + 1) = 2 * d + 2 := by omega
      rw [hm, pow_add]; group
    rw [hEnd] at h2
    exact h1.trans h2

private lemma acEquiv_sbm_one_iter :
    ∀ (k d : ℕ),
      ACEquiv
        ![(genY ^ k)⁻¹ * (genX⁻¹ ^ d) * (genY ^ k) * genX * genY⁻¹, baumslagSolitarRelatorY 1]
        ![genX⁻¹ ^ (2 ^ k * d) * genX * genY⁻¹, baumslagSolitarRelatorY 1] := by
  intro k
  induction k with
  | zero =>
    intro d
    simp only [pow_zero, one_mul, mul_one, inv_one]
    exact ACEquiv.refl _
  | succ k ih =>
    intro d
    have hSplit :
        (genY ^ (k + 1))⁻¹ * (genX⁻¹ ^ d) * (genY ^ (k + 1)) * genX * genY⁻¹ =
          (genY ^ k)⁻¹ * (genY⁻¹ * (genX⁻¹ ^ d) * genY) * (genY ^ k * genX * genY⁻¹) := by
      rw [pow_succ]; group
    rw [hSplit]
    have h1 := acEquiv_sbm_one_pow_step d ((genY ^ k)⁻¹) (genY ^ k * genX * genY⁻¹)
    have hAssoc :
        (genY ^ k)⁻¹ * (genX⁻¹ ^ (2 * d)) * (genY ^ k * genX * genY⁻¹) =
          (genY ^ k)⁻¹ * (genX⁻¹ ^ (2 * d)) * (genY ^ k) * genX * genY⁻¹ := by group
    rw [hAssoc] at h1
    have h2 := ih (2 * d)
    have hm : 2 ^ k * (2 * d) = 2 ^ (k + 1) * d := by
      rw [pow_succ]; ring
    rw [hm] at h2
    exact h1.trans h2

private lemma acEquiv_strip_genXInv_pow :
    ∀ (m : ℕ) (W : FreeGroup (Fin 2)),
      ACEquiv ![genX⁻¹ ^ m * W, genX] ![W, genX] := by
  intro m
  induction m with
  | zero => intro W; simp; exact ACEquiv.refl _
  | succ m ih =>
    intro W
    have h1 : ACEquiv ![genX⁻¹ ^ (m + 1) * W, genX] ![genX⁻¹ ^ m * W, genX] :=
      acEquiv_mul_slot0 _ _ W⁻¹ (by rw [pow_succ']; group)
    exact h1.trans (ih W)

private lemma conj_genXInv_pow_mul_genX :
    ∀ m : ℕ, (genX⁻¹ ^ m * genX)⁻¹ * genX * (genX⁻¹ ^ m * genX) = genX := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hs : genX⁻¹ ^ (m + 1) * genX = genX⁻¹ * (genX⁻¹ ^ m * genX) := by
      rw [pow_succ']; group
    calc
      (genX⁻¹ ^ (m + 1) * genX)⁻¹ * genX * (genX⁻¹ ^ (m + 1) * genX)
          = (genX⁻¹ ^ m * genX)⁻¹ * (genX * genX * genX⁻¹) * (genX⁻¹ ^ m * genX) := by
            rw [hs]; group
      _ = (genX⁻¹ ^ m * genX)⁻¹ * genX * (genX⁻¹ ^ m * genX) := by
            have hg : genX * genX * genX⁻¹ = genX := by group
            rw [hg]
      _ = genX := ih

private lemma acTrivial_solitarBurnsMacedonska_one_nat (k : ℕ) :
    ACTrivial (solitarBurnsMacedonska 1 (k : ℤ)) := by
  rw [ACTrivial]
  have hInit :
      ACEquiv (solitarBurnsMacedonska 1 (k : ℤ))
        ![(genY ^ k)⁻¹ * (genX⁻¹ ^ 1) * (genY ^ k) * genX * genY⁻¹,
          baumslagSolitarRelatorY 1] :=
    acEquiv_conj_slot0 _ _ ((genY ^ k)⁻¹) (by
      dsimp only [baumslagSolitarRelator]
      rw [zpow_add, zpow_one, zpow_natCast, pow_one]
      group)
  have hIter := acEquiv_sbm_one_iter k 1
  rw [Nat.mul_one] at hIter
  let PX : FreeGroup (Fin 2) := genX⁻¹ ^ (2 ^ k) * genX
  have hComm : PX⁻¹ * genX * PX = genX := conj_genXInv_pow_mul_genX (2 ^ k)
  have hElimY1 :
      ACEquiv ![PX * genY⁻¹, baumslagSolitarRelatorY 1]
        ![PX * genY⁻¹, genX * genY * (genX ^ 2)⁻¹ * PX⁻¹] := by
    have ha : ACEquiv ![PX * genY⁻¹, baumslagSolitarRelatorY 1]
        ![PX * genY⁻¹, genX * genY * (genX ^ 2)⁻¹ * genY⁻¹] :=
      acEquiv_conj_slot1 _ _ genY (by
        dsimp only [baumslagSolitarRelatorY]
        have h12 : (1 : ℤ) + 1 = 2 := rfl
        rw [h12, zpow_one, zpow_ofNat]
        try group)
    exact ha.trans (acEquiv_mulInv_slot1 _ _ 1 (by group))
  have hElimY2 :
      ACEquiv ![PX * genY⁻¹, genX * genY * (genX ^ 2)⁻¹ * PX⁻¹]
        ![PX * genY⁻¹, genX⁻¹] := by
    have ha : ACEquiv ![PX * genY⁻¹, genX * genY * (genX ^ 2)⁻¹ * PX⁻¹]
        ![PX * genY⁻¹, (genX ^ 2)⁻¹ * PX⁻¹ * genX * genY] :=
      acEquiv_conj_slot1 _ _ (genY⁻¹ * genX⁻¹) (by group)
    exact ha.trans (acEquiv_mul_slot1 _ _ PX⁻¹ (by
      calc
        (genX ^ 2)⁻¹ * PX⁻¹ * genX * genY * (PX⁻¹ * (PX * genY⁻¹) * (PX⁻¹)⁻¹)
            = (genX ^ 2)⁻¹ * (PX⁻¹ * genX * PX) := by group
        _ = (genX ^ 2)⁻¹ * genX := by rw [hComm]
        _ = genX⁻¹ := by rw [pow_two]; group))
  have hInv1 : ACEquiv ![PX * genY⁻¹, genX⁻¹] ![PX * genY⁻¹, genX] :=
    acEquiv_inv_slot1 _ _ (by group)
  have hStrip : ACEquiv ![PX * genY⁻¹, genX] ![genY⁻¹, genX] := by
    dsimp only [PX]
    have ha : (genX⁻¹ ^ (2 ^ k) * genX) * genY⁻¹ =
        genX⁻¹ ^ (2 ^ k) * (genX * genY⁻¹) := by group
    rw [ha]
    exact (acEquiv_strip_genXInv_pow (2 ^ k) (genX * genY⁻¹)).trans
      (acEquiv_mulInv_slot0 _ _ genY (by group))
  have hEnd : ACEquiv ![genY⁻¹, genX] (trivialPresentation 2) := by
    have ha : ACEquiv ![genY⁻¹, genX] ![genY, genX] := acEquiv_inv_slot0 _ _ (by group)
    have hb := ha.trans (acEquiv_swap_pair genY genX)
    have hT : (![genX, genY] : BalancedPresentation 2) = trivialPresentation 2 := by
      funext i; fin_cases i <;> rfl
    rwa [hT] at hb
  exact hInit.trans (hIter.trans (hElimY1.trans (hElimY2.trans (hInv1.trans (hStrip.trans hEnd)))))

/-- Along `m = 1`, `solitarBurnsMacedonska 1 n` is unstabilized rank-2 `ACTrivial` for
**every integer `n : ℤ`**. -/
theorem acTrivial_solitarBurnsMacedonska_one_left (n : ℤ) :
    ACTrivial (solitarBurnsMacedonska 1 n) := by
  by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact acTrivial_solitarBurnsMacedonska_one_nat k
  · have hnn : 0 ≤ -(n + 1) := by omega
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hnn
    have hIX : ACEquiv (applyAut autInvertX (solitarBurnsMacedonska 1 n))
        (solitarBurnsMacedonska 1 (k : ℤ)) := by
      rw [← hk]
      exact acEquiv_autInvertX_solitarBurnsMacedonska 1 n
    have hTrivImg : ACEquiv (applyAut autInvertX (solitarBurnsMacedonska 1 n))
        (trivialPresentation 2) :=
      hIX.trans (acTrivial_solitarBurnsMacedonska_one_nat k)
    have hBack := acEquiv_applyAut autInvertX hTrivImg
    have hInv2 : applyAut autInvertX (applyAut autInvertX (solitarBurnsMacedonska 1 n)) =
        solitarBurnsMacedonska 1 n := by
      rw [← applyAut_mul]
      have hId : autInvertX * autInvertX = 1 := by apply mulAut_f2_ext <;> simp
      rw [hId, applyAut_one]
    rw [hInv2] at hBack
    exact hBack.trans (acEquiv_nielsenAutF2_trivialPresentation autInvertX_mem_nielsenAutF2)

/-- Along `m = -2`, `solitarBurnsMacedonska (-2) n` is unstabilized rank-2 `ACTrivial` for
**every integer `n : ℤ`**. -/
theorem acTrivial_solitarBurnsMacedonska_neg_two_left (n : ℤ) :
    ACTrivial (solitarBurnsMacedonska (-2) n) := by
  have hIY : ACEquiv (applyAut autInvertY (solitarBurnsMacedonska 1 n))
      (solitarBurnsMacedonska (-2) n) := by
    simpa using acEquiv_autInvertY_solitarBurnsMacedonska 1 n
  exact hIY.symm.trans
    ((acEquiv_applyAut autInvertY (acTrivial_solitarBurnsMacedonska_one_left n)).trans
      (acEquiv_nielsenAutF2_trivialPresentation autInvertY_mem_nielsenAutF2))

/-- Along `n = 1`, `solitarBurnsMacedonska m 1` is unstabilized rank-2 `ACTrivial` for
**every integer `m : ℤ`**. -/
theorem acTrivial_solitarBurnsMacedonska_one_right (m : ℤ) :
    ACTrivial (solitarBurnsMacedonska m 1) :=
  (acEquiv_autSwap_solitarBurnsMacedonska 1 m).symm.trans
    ((acEquiv_applyAut autSwap (acTrivial_solitarBurnsMacedonska_one_left m)).trans
      (acEquiv_nielsenAutF2_trivialPresentation autSwap_mem_nielsenAutF2))

/-- Along `n = -2`, `solitarBurnsMacedonska m (-2)` is unstabilized rank-2 `ACTrivial` for
**every integer `m : ℤ`**. -/
theorem acTrivial_solitarBurnsMacedonska_neg_two_right (m : ℤ) :
    ACTrivial (solitarBurnsMacedonska m (-2)) :=
  (acEquiv_autSwap_solitarBurnsMacedonska (-2) m).symm.trans
    ((acEquiv_applyAut autSwap (acTrivial_solitarBurnsMacedonska_neg_two_left m)).trans
      (acEquiv_nielsenAutF2_trivialPresentation autSwap_mem_nielsenAutF2))

end TruthMines.AndrewsCurtisConjecture
