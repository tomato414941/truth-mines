import Mathlib.GroupTheory.SpecificGroups.Alternating
import TruthMines.AndrewsCurtisConjecture.HybridTowersAndUniversalMillerSchuppOne

/-!
# Rank-2 Whitehead Multigraph Obstructions, Non-Primitivity, and Cyclic-Peak Shell Dichotomy

This module establishes rank-2-specific Andrews–Curtis obstructions and the unrestricted
cyclic-peak shell-dichotomy / closed-valley verification engine on `FreeGroup (Fin 2)` that
**vanish upon a single stabilization** to `FreeGroup (Fin 3)`, focusing on the minimal open
counterexample candidates `X2 = T(1, 2; 3, 1)` and `AK(3)` (`13_1`) alongside the length-14
frontier points `14_1`, `14_2`, and `X1`:

1. **Exact Surjection of `icosaHom` onto `alternatingGroup (Fin 5)` (`A₅` of Order 60)**:
   - `icosaHom_range_eq_alternatingGroup`, `quotient_twistedBSTower_mod5_mod3_surjects_alternatingGroup`:
     Proves that `icosaHom : FreeGroup (Fin 2) →* Equiv.Perm (Fin 5)` (`x ↦ (0 1 2 3 4)`,
     `y ↦ (1 2 4)`) has exact range `alternatingGroup (Fin 5)`. Consequently, every unimodular
     presentation `T(5k + 1, 3m + 1; 3, 1)` (`k m : ℤ`) — despite having trivial abelianization
     (`det [[3, 2], [2, 1]] = -1`) — defines a perfect group surjecting onto the simple icosahedral
     group `A₅`, ruling out the length-12 point `T(1, 1; 3, 1)` (`7 + 5 = 12`) as a non-trivial
     group presentation and isolating `X2 = T(1, 2; 3, 1)` and `X1 ~_{AC} T(2, 1; 3, 1)` of
     length 14 as the shortest positive-parameter (`a, b ≥ 1`) trivial-group points of
     `T(a, b; 3, 1)`.

2. **Rank-2 Relator Non-Primitivity & Two-Slot `AC2` Lower Bound vs. 1-Stabilized Instant Primitivity**:
   - `not_isPrimitiveWord_two_of_noncomm_ker`, `not_isPrimitiveWord_length14CensusX2`,
     `not_isPrimitiveWord_akbulutKirby_three`, `not_acEquivFixedSlot_applyAut_trivialPresentation`,
     `isPrimitiveWord_embed_mul_gZ3`:
     Proves that neither relator of `X2`, `AK(3)`, `14_1`, `14_2`, or `X1` is primitive in
     `FreeGroup (Fin 2)` (even though every relator is primitive in `Ab(F₂) = ℤ²`), so no sequence
     of `AC1` inversions, `AC3` conjugations, slot permutations, and `AC2` moves on at most one slot
     can reach `applyAut φ (trivialPresentation 2)` for **any** `φ : MulAut (FreeGroup (Fin 2))`.
     By contrast, upon 1-stabilization to `FreeGroup (Fin 3)`, a single `AC2` right-multiplication
     by `z` (`embedStabilize 2 w * gZ3`) renders **every** rank-2 word `w` immediately primitive.

3. **Rank-`r` Whitehead Multigraph Invariance, Complete-`K₄` Cut-Vertex-Free Structure in Rank 2,
   and Universal Disconnection Under 1-Stabilization**:
   - Formalizes canonical cyclic reduction `cycCore` and the rank-`r` undirected Whitehead
     multigraph on `2r` signed-generator vertices, proves exact invariance under `AC1`, `AC3`, and
     slot permutations, and shows that `X2`, `AK(n + 2)` (`∀ n : ℕ`), `14_1`, `14_2`, and `X1` all
     have complete `K₄` Whitehead graphs in rank 2 (zero cut vertices, every off-diagonal edge
     strictly positive), whereas for **every** `P : BalancedPresentation 2`, 1-stabilization
     `stabilizePresentation P` disconnects the Whitehead graph (`0` edges between `{z, z⁻¹}` and
     `{x, x⁻¹, y, y⁻¹}`).

4. **Unrestricted Cyclic-AC Shell Dichotomy & Pure-Kernel Closed-Valley / Cyclic-Peak Engine**:
   - Proves the **Unrestricted Cyclic-AC Shell Dichotomy Theorem** (`shell_dichotomy_word`) in
     `FreeGroup (Fin 2)` (allowing arbitrary unbounded non-cyclically-reduced intermediate
     conjugations) and builds the pure-kernel GMP-keyed closed-valley and atomic cyclic-peak
     verification theorems (`not_acEquivBoundedCyclic_of_valleyCert`,
     `acEquivBoundedCyclic_of_checkAtomicCyclicReplay`), instantiated on concrete certificates in
     `ExactPeakLength14X1`, `ValleyMillerSchuppP2Two`, `ExactPeakSolitarBurnsMacedonskaTwo`,
     `ValleyAkbulutKirbyThree`, and `ChiralValleyTwistedBSX2`.
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

/-! ### Section 1: Exact Surjection of `icosaHom` onto `alternatingGroup (Fin 5)` (`A₅`) -/

lemma icosaPermX_mem_alternatingGroup :
    icosaPermX ∈ alternatingGroup (Fin 5) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  decide

lemma icosaPermY_mem_alternatingGroup :
    icosaPermY ∈ alternatingGroup (Fin 5) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  decide

/-- Every element in the range of `icosaHom` is an even permutation of `Fin 5`. -/
lemma icosaHom_range_le_alternatingGroup :
    icosaHom.range ≤ alternatingGroup (Fin 5) := by
  rintro _ ⟨w, rfl⟩
  induction w using FreeGroup.induction_on with
  | one =>
    rw [map_one]
    exact Subgroup.one_mem _
  | of i =>
    fin_cases i
    · change icosaHom genX ∈ alternatingGroup (Fin 5)
      have hx : icosaHom genX = icosaPermX := by simp [icosaHom, genX]
      rw [hx]
      exact icosaPermX_mem_alternatingGroup
    · change icosaHom genY ∈ alternatingGroup (Fin 5)
      have hy : icosaHom genY = icosaPermY := by simp [icosaHom, genY]
      rw [hy]
      exact icosaPermY_mem_alternatingGroup
  | inv_of i ih =>
    rw [map_inv]
    exact Subgroup.inv_mem _ ih
  | mul _ _ ih₁ ih₂ =>
    rw [map_mul]
    exact Subgroup.mul_mem _ ih₁ ih₂

/-- Klein 4-group words in `FreeGroup (Fin 2)` realizing `(1 2)(3 4)`, `(1 3)(2 4)`, `(1 4)(2 3)`
under `icosaHom` (fixing `0 : Fin 5`). -/
def icosaKleinWord : Fin 4 → FreeGroup (Fin 2)
  | 0 => 1
  | 1 => genX⁻¹ * genX⁻¹ * genY * genX
  | 2 => genX * genY * genX * genX * genY⁻¹
  | 3 => genY * genX * genY * genX * genX * genY

private lemma icosaHom_genX : icosaHom genX = icosaPermX := by
  simp [icosaHom, genX]

private lemma icosaHom_genY : icosaHom genY = icosaPermY := by
  simp [icosaHom, genY]

private lemma icosaPermX_pow_apply_zero (a : Fin 5) :
    (icosaPermX ^ (a : ℕ)) 0 = a := by
  fin_cases a <;> rfl

private lemma icosaKlein_fix_zero (b : Fin 4) :
    icosaHom (icosaKleinWord b) 0 = 0 := by
  fin_cases b <;>
    simp [icosaKleinWord, icosaHom_genX, icosaHom_genY] <;>
    rfl

private lemma icosaKlein_inv_self (b : Fin 4) :
    icosaHom (icosaKleinWord b) * icosaHom (icosaKleinWord b) = 1 := by
  fin_cases b <;>
    simp only [icosaKleinWord, map_one, map_mul, map_inv, icosaHom_genX, icosaHom_genY] <;>
    ext i <;> fin_cases i <;> rfl

private def kleinIdxForThree : Fin 5 → Fin 4
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | 3 => 0
  | 4 => 1

private lemma icosaKlein_send_to_three (x : Fin 5) (hx : x ≠ 0) :
    icosaHom (icosaKleinWord (kleinIdxForThree x)) x = 3 := by
  fin_cases x
  · exact absurd rfl hx
  · simp [kleinIdxForThree, icosaKleinWord, icosaHom_genX, icosaHom_genY]; rfl
  · simp [kleinIdxForThree, icosaKleinWord, icosaHom_genX, icosaHom_genY]; rfl
  · simp [kleinIdxForThree, icosaKleinWord]
  · simp [kleinIdxForThree, icosaKleinWord, icosaHom_genX, icosaHom_genY]; rfl

/-- Any even permutation of `Fin 5` fixing both `0` and `3` is a power `icosaPermY ^ c`
(`c ∈ {0, 1, 2}`). -/
private lemma even_perm_fixing_zero_three (ρ : Equiv.Perm (Fin 5))
    (hEven : ρ ∈ alternatingGroup (Fin 5)) (h0 : ρ 0 = 0) (h3 : ρ 3 = 3) :
    ∃ c : Fin 3, ρ = icosaPermY ^ (c : ℕ) := by
  have h1_ne0 : ρ 1 ≠ 0 := fun h => by
    have := ρ.injective (h.trans h0.symm); exact absurd this (by decide)
  have h1_ne3 : ρ 1 ≠ 3 := fun h => by
    have := ρ.injective (h.trans h3.symm); exact absurd this (by decide)
  have h2_ne0 : ρ 2 ≠ 0 := fun h => by
    have := ρ.injective (h.trans h0.symm); exact absurd this (by decide)
  have h2_ne3 : ρ 2 ≠ 3 := fun h => by
    have := ρ.injective (h.trans h3.symm); exact absurd this (by decide)
  have h4_ne0 : ρ 4 ≠ 0 := fun h => by
    have := ρ.injective (h.trans h0.symm); exact absurd this (by decide)
  have h4_ne3 : ρ 4 ≠ 3 := fun h => by
    have := ρ.injective (h.trans h3.symm); exact absurd this (by decide)
  have h12 : ρ 1 ≠ ρ 2 := fun h => absurd (ρ.injective h) (by decide)
  have h14 : ρ 1 ≠ ρ 4 := fun h => absurd (ρ.injective h) (by decide)
  have h24 : ρ 2 ≠ ρ 4 := fun h => absurd (ρ.injective h) (by decide)
  generalize hr1 : ρ 1 = r1 at h1_ne0 h1_ne3 h12 h14
  generalize hr2 : ρ 2 = r2 at h2_ne0 h2_ne3 h12 h24
  generalize hr4 : ρ 4 = r4 at h4_ne0 h4_ne3 h14 h24
  fin_cases r1 <;> first
    | exact absurd rfl h1_ne0
    | exact absurd rfl h1_ne3
    | (fin_cases r2 <;> first
        | exact absurd rfl h2_ne0
        | exact absurd rfl h2_ne3
        | exact absurd rfl h12
        | (fin_cases r4 <;>
            (try exact absurd rfl h4_ne0) <;>
            (try exact absurd rfl h4_ne3) <;>
            (try exact absurd rfl h14) <;>
            (try exact absurd rfl h24)))
  · refine ⟨0, ?_⟩
    ext i; fin_cases i <;> simp [h0, hr1, hr2, h3, hr4]
  · exfalso
    have hEq : ρ = Equiv.swap (2 : Fin 5) 4 := by
      ext i; fin_cases i <;> simp [h0, hr1, hr2, h3, hr4] <;> decide
    rw [hEq, Equiv.Perm.mem_alternatingGroup] at hEven
    exact absurd hEven (by decide)
  · exfalso
    have hEq : ρ = Equiv.swap (1 : Fin 5) 2 := by
      ext i; fin_cases i <;> simp [h0, hr1, hr2, h3, hr4] <;> decide
    rw [hEq, Equiv.Perm.mem_alternatingGroup] at hEven
    exact absurd hEven (by decide)
  · refine ⟨1, ?_⟩
    ext i; fin_cases i <;> simp [h0, hr1, hr2, h3, hr4] <;> rfl
  · refine ⟨2, ?_⟩
    ext i; fin_cases i <;> simp [h0, hr1, hr2, h3, hr4] <;> rfl
  · exfalso
    have hEq : ρ = Equiv.swap (1 : Fin 5) 4 := by
      ext i; fin_cases i <;> simp [h0, hr1, hr2, h3, hr4] <;> decide
    rw [hEq, Equiv.Perm.mem_alternatingGroup] at hEven
    exact absurd hEven (by decide)

/-- **Exact `A₅` Generation Theorem (`icosaHom.range = alternatingGroup (Fin 5)`)**:
The homomorphism `icosaHom : FreeGroup (Fin 2) →* Equiv.Perm (Fin 5)` sending
`x ↦ (0 1 2 3 4)` and `y ↦ (1 2 4)` surjects onto the full alternating group `A₅` of order 60. -/
theorem icosaHom_range_eq_alternatingGroup :
    icosaHom.range = alternatingGroup (Fin 5) := by
  refine le_antisymm icosaHom_range_le_alternatingGroup ?_
  intro σ hσ
  let a : Fin 5 := σ 0
  let τ : Equiv.Perm (Fin 5) := (icosaPermX ^ (a : ℕ))⁻¹ * σ
  have hτEven : τ ∈ alternatingGroup (Fin 5) :=
    Subgroup.mul_mem _
      (Subgroup.inv_mem _ (Subgroup.pow_mem _ icosaPermX_mem_alternatingGroup _)) hσ
  have hτ0 : τ 0 = 0 := by
    change (icosaPermX ^ (a : ℕ))⁻¹ (σ 0) = 0
    have ha : (icosaPermX ^ (a : ℕ)) 0 = σ 0 := icosaPermX_pow_apply_zero a
    rw [← ha]
    simp
  have hτ3_ne0 : τ 3 ≠ 0 := fun h => by
    have := τ.injective (h.trans hτ0.symm)
    exact absurd this (by decide)
  let b : Fin 4 := kleinIdxForThree (τ 3)
  let v : Equiv.Perm (Fin 5) := icosaHom (icosaKleinWord b)
  have hvEven : v ∈ alternatingGroup (Fin 5) :=
    icosaHom_range_le_alternatingGroup ⟨icosaKleinWord b, rfl⟩
  let ρ : Equiv.Perm (Fin 5) := v * τ
  have hρEven : ρ ∈ alternatingGroup (Fin 5) := Subgroup.mul_mem _ hvEven hτEven
  have hρ0 : ρ 0 = 0 := by
    change v (τ 0) = 0
    rw [hτ0]
    exact icosaKlein_fix_zero b
  have hρ3 : ρ 3 = 3 := by
    change v (τ 3) = 3
    exact icosaKlein_send_to_three (τ 3) hτ3_ne0
  rcases even_perm_fixing_zero_three ρ hρEven hρ0 hρ3 with ⟨c, hc⟩
  refine ⟨genX ^ (a : ℕ) * icosaKleinWord b * genY ^ (c : ℕ), ?_⟩
  simp only [map_mul, map_pow, icosaHom_genX, icosaHom_genY]
  have hvInv : v * v = 1 := icosaKlein_inv_self b
  have hτEq : τ = v * (icosaPermY ^ (c : ℕ)) := by
    calc
      τ = 1 * τ := (one_mul τ).symm
      _ = (v * v) * τ := by rw [hvInv]
      _ = v * ρ := mul_assoc v v τ
      _ = v * (icosaPermY ^ (c : ℕ)) := by rw [hc]
  calc
    icosaPermX ^ (a : ℕ) * v * icosaPermY ^ (c : ℕ)
        = icosaPermX ^ (a : ℕ) * (v * icosaPermY ^ (c : ℕ)) := mul_assoc _ _ _
    _ = icosaPermX ^ (a : ℕ) * τ := by rw [← hτEq]
    _ = σ := by simp [τ]

set_option linter.style.haveILetI false in
/-- For all `k m : ℤ`, the group presented by `T(5k + 1, 3m + 1; 3, 1)` admits a well-defined
quotient homomorphism onto `alternatingGroup (Fin 5)` (`A₅` of order 60). -/
theorem quotient_twistedBSTower_mod5_mod3_surjects_alternatingGroup (k m : ℤ) :
    letI : (presentationNormalClosure
        (twistedBSTower (5 * k + 1) (3 * m + 1) 3 1)).Normal :=
      Subgroup.normalClosure_normal
    ∃ Φ : (FreeGroup (Fin 2) ⧸
        presentationNormalClosure (twistedBSTower (5 * k + 1) (3 * m + 1) 3 1)) →*
        Equiv.Perm (Fin 5),
      Φ.range = alternatingGroup (Fin 5) := by
  letI : (presentationNormalClosure
      (twistedBSTower (5 * k + 1) (3 * m + 1) 3 1)).Normal :=
    Subgroup.normalClosure_normal
  have hLe : presentationNormalClosure (twistedBSTower (5 * k + 1) (3 * m + 1) 3 1) ≤
      icosaHom.ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change icosaHom (twistedBSRelator (5 * k + 1) 3) = 1
      dsimp only [twistedBSRelator]
      have h1 : (5 * k + 1) + 3 = 5 * k + 4 := by omega
      rw [h1]
      simp only [map_mul, map_inv, map_zpow, icosaHom_genX, icosaHom_genY]
      rw [zpow_add, zpow_add, icosaPermX_zpow_five_mul k, one_mul, zpow_one]
      exact icosaPerm_rel1_base
    · change icosaHom (twistedBSRelatorY (3 * m + 1) 1) = 1
      dsimp only [twistedBSRelatorY]
      have h2 : (3 * m + 1) + 1 = 3 * m + 2 := by omega
      rw [h2]
      simp only [map_mul, map_inv, map_zpow, icosaHom_genX, icosaHom_genY]
      rw [zpow_add, zpow_add, icosaPermY_zpow_three_mul m, one_mul, zpow_one]
      exact icosaPerm_rel2_base
  refine ⟨QuotientGroup.lift _ icosaHom hLe, ?_⟩
  ext σ
  constructor
  · rintro ⟨q, rfl⟩
    induction q using QuotientGroup.induction_on with
    | H w =>
      change icosaHom w ∈ alternatingGroup (Fin 5)
      exact icosaHom_range_le_alternatingGroup ⟨w, rfl⟩
  · intro hσ
    rw [← icosaHom_range_eq_alternatingGroup] at hσ
    rcases hσ with ⟨w, rfl⟩
    exact ⟨QuotientGroup.mk w, rfl⟩

/-! ### Section 2: Rank-2 Relator Non-Primitivity vs. 1-Stabilized Instant Primitivity -/

/-- A word `w : FreeGroup (Fin r)` is **primitive** if it is part of a free-group basis, i.e.,
`w = φ (FreeGroup.of i)` for some automorphism `φ : MulAut (FreeGroup (Fin r))` and `i : Fin r`. -/
def IsPrimitiveWord {r : ℕ} (w : FreeGroup (Fin r)) : Prop :=
  ∃ (φ : MulAut (FreeGroup (Fin r))) (i : Fin r), w = φ (FreeGroup.of i)

lemma isPrimitiveWord_of {r : ℕ} (i : Fin r) :
    IsPrimitiveWord (FreeGroup.of i) :=
  ⟨1, i, rfl⟩

lemma isPrimitiveWord_applyAut {r : ℕ} (ψ : MulAut (FreeGroup (Fin r)))
    {w : FreeGroup (Fin r)} (hw : IsPrimitiveWord w) :
    IsPrimitiveWord (ψ w) := by
  rcases hw with ⟨φ, i, rfl⟩
  exact ⟨ψ * φ, i, rfl⟩

lemma isPrimitiveWord_conj {r : ℕ} (g : FreeGroup (Fin r))
    {w : FreeGroup (Fin r)} (hw : IsPrimitiveWord w) :
    IsPrimitiveWord (g * w * g⁻¹) := by
  have h := isPrimitiveWord_applyAut (MulAut.conj g) hw
  simpa [MulAut.conj_apply] using h

private def autInvertSlot {r : ℕ} (k : Fin r) : MulAut (FreeGroup (Fin r)) where
  toFun := FreeGroup.lift (fun j : Fin r => if j = k then (FreeGroup.of j)⁻¹ else FreeGroup.of j)
  invFun := FreeGroup.lift (fun j : Fin r => if j = k then (FreeGroup.of j)⁻¹ else FreeGroup.of j)
  left_inv x := by
    let F : FreeGroup (Fin r) →* FreeGroup (Fin r) :=
      FreeGroup.lift (fun j : Fin r => if j = k then (FreeGroup.of j)⁻¹ else FreeGroup.of j)
    have hComp : F.comp F = MonoidHom.id _ := by
      apply FreeGroup.ext_hom
      intro j
      change F (F (FreeGroup.of j)) = FreeGroup.of j
      by_cases hj : j = k
      · subst hj; simp [F]
      · simp [F, hj]
    exact congrArg (fun f : FreeGroup (Fin r) →* FreeGroup (Fin r) => f x) hComp
  right_inv x := by
    let F : FreeGroup (Fin r) →* FreeGroup (Fin r) :=
      FreeGroup.lift (fun j : Fin r => if j = k then (FreeGroup.of j)⁻¹ else FreeGroup.of j)
    have hComp : F.comp F = MonoidHom.id _ := by
      apply FreeGroup.ext_hom
      intro j
      change F (F (FreeGroup.of j)) = FreeGroup.of j
      by_cases hj : j = k
      · subst hj; simp [F]
      · simp [F, hj]
    exact congrArg (fun f : FreeGroup (Fin r) →* FreeGroup (Fin r) => f x) hComp
  map_mul' x y := map_mul _ x y

lemma isPrimitiveWord_inv {r : ℕ} {w : FreeGroup (Fin r)} (hw : IsPrimitiveWord w) :
    IsPrimitiveWord w⁻¹ := by
  rcases hw with ⟨φ, i, rfl⟩
  refine ⟨φ * autInvertSlot i, i, ?_⟩
  change (φ (FreeGroup.of i))⁻¹ = φ (autInvertSlot i (FreeGroup.of i))
  have hi : autInvertSlot i (FreeGroup.of i) = (FreeGroup.of i)⁻¹ := by
    change FreeGroup.lift (fun j : Fin r => if j = i then (FreeGroup.of j)⁻¹ else FreeGroup.of j)
      (FreeGroup.of i) = (FreeGroup.of i)⁻¹
    simp
  rw [hi, map_inv]

lemma isPrimitiveWord_inv_iff {r : ℕ} (w : FreeGroup (Fin r)) :
    IsPrimitiveWord w⁻¹ ↔ IsPrimitiveWord w :=
  ⟨fun h => by simpa using isPrimitiveWord_inv h, isPrimitiveWord_inv⟩

lemma isPrimitiveWord_conj_iff {r : ℕ} (g w : FreeGroup (Fin r)) :
    IsPrimitiveWord (g * w * g⁻¹) ↔ IsPrimitiveWord w := by
  constructor
  · intro h
    have h' := isPrimitiveWord_conj g⁻¹ h
    have hEq : g⁻¹ * (g * w * g⁻¹) * (g⁻¹)⁻¹ = w := by group
    rwa [hEq] at h'
  · exact isPrimitiveWord_conj g

/-- **Magnus–Karrass–Solitar Non-Abelian Quotient Non-Primitivity Criterion in Rank 2**:
If a homomorphism `f : FreeGroup (Fin 2) →* G` kills `w` (`f w = 1`) while sending `genX` and
`genY` to non-commuting elements of `G`, then `w` is **not** primitive in `FreeGroup (Fin 2)`. -/
theorem not_isPrimitiveWord_two_of_noncomm_ker {G : Type*} [Group G]
    (f : FreeGroup (Fin 2) →* G) {w : FreeGroup (Fin 2)}
    (hw : f w = 1) (hnc : f genX * f genY ≠ f genY * f genX) :
    ¬ IsPrimitiveWord w := by
  rintro ⟨φ, i, rfl⟩
  let j : Fin 2 := if i = 0 then 1 else 0
  let b : G := f (φ (FreeGroup.of j))
  have hMemZpow : ∀ u : FreeGroup (Fin 2), f (φ u) ∈ Subgroup.zpowers b := by
    intro u
    induction u using FreeGroup.induction_on with
    | one =>
      rw [map_one, map_one]
      exact Subgroup.one_mem _
    | of k =>
      fin_cases i <;> fin_cases k
      · rw [hw]; exact Subgroup.one_mem _
      · exact Subgroup.mem_zpowers b
      · exact Subgroup.mem_zpowers b
      · rw [hw]; exact Subgroup.one_mem _
    | inv_of k ih =>
      rw [map_inv, map_inv]
      exact Subgroup.inv_mem _ ih
    | mul _ _ ih₁ ih₂ =>
      rw [map_mul, map_mul]
      exact Subgroup.mul_mem _ ih₁ ih₂
  have hx : f genX ∈ Subgroup.zpowers b := by
    have h := hMemZpow (φ.symm genX)
    simpa using h
  have hy : f genY ∈ Subgroup.zpowers b := by
    have h := hMemZpow (φ.symm genY)
    simpa using h
  rcases Subgroup.mem_zpowers_iff.mp hx with ⟨m, hm⟩
  rcases Subgroup.mem_zpowers_iff.mp hy with ⟨n, hn⟩
  apply hnc
  rw [← hm, ← hn, ← zpow_add, ← zpow_add, Int.add_comm]

private def mkPerm5 (t inv : Fin 5 → Fin 5)
    (hl : ∀ i : Fin 5, inv (t i) = i) (hr : ∀ i : Fin 5, t (inv i) = i) :
    Equiv.Perm (Fin 5) where
  toFun := t
  invFun := inv
  left_inv := hl
  right_inv := hr

private def mkPerm3 (t inv : Fin 3 → Fin 3)
    (hl : ∀ i : Fin 3, inv (t i) = i) (hr : ∀ i : Fin 3, t (inv i) = i) :
    Equiv.Perm (Fin 3) where
  toFun := t
  invFun := inv
  left_inv := hl
  right_inv := hr

/-- Both relators of `X2 = T(1, 2; 3, 1)` are non-primitive in `FreeGroup (Fin 2)` (even though
their abelianization matrix `[[3, 2], [2, 1]]` has determinant `-1`). -/
theorem not_isPrimitiveWord_length14CensusX2 :
    ¬ IsPrimitiveWord (length14CensusX2 0) ∧ ¬ IsPrimitiveWord (length14CensusX2 1) := by
  constructor
  · refine not_isPrimitiveWord_two_of_noncomm_ker icosaHom ?_ ?_
    · change icosaHom (twistedBSRelator 1 3) = 1
      dsimp only [twistedBSRelator]
      have h4 : (1 : ℤ) + 3 = 4 := rfl
      rw [h4]
      simp only [map_mul, map_inv, map_zpow, icosaHom_genX, icosaHom_genY, zpow_one]
      exact icosaPerm_rel1_base
    · simp only [icosaHom_genX, icosaHom_genY]
      intro hEq
      have h0 := congrArg (fun p : Equiv.Perm (Fin 5) => p 0) hEq
      exact absurd h0 (by decide)
  · -- px = (0, 1, 3, 4, 2), py = (1, 2, 4, 0, 3) kills y^3 * x * y^{-2} * x in S_5
    let px : Equiv.Perm (Fin 5) :=
      mkPerm5 ![0, 1, 3, 4, 2] ![0, 1, 4, 2, 3]
        (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
    let py : Equiv.Perm (Fin 5) :=
      mkPerm5 ![1, 2, 4, 0, 3] ![3, 0, 1, 4, 2]
        (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
    let f : FreeGroup (Fin 2) →* Equiv.Perm (Fin 5) := FreeGroup.lift ![px, py]
    refine not_isPrimitiveWord_two_of_noncomm_ker f ?_ ?_
    · change f (twistedBSRelatorY 2 1) = 1
      dsimp only [twistedBSRelatorY]
      have h3 : (2 : ℤ) + 1 = 3 := rfl
      rw [h3]
      have hx : f genX = px := by simp [f, genX]
      have hy : f genY = py := by simp [f, genY]
      simp only [map_mul, map_inv, map_zpow, hx, hy]
      ext i; fin_cases i <;> rfl
    · have hx : f genX = px := by simp [f, genX]
      have hy : f genY = py := by simp [f, genY]
      rw [hx, hy]
      intro hEq
      have h1 := congrArg (fun p : Equiv.Perm (Fin 5) => p 1) hEq
      exact absurd h1 (by decide)

/-- The universal Akbulut–Kirby braid relator `x y x y⁻¹ x⁻¹ y⁻¹` (`akbulutKirby n 1` for every
`n : ℤ`) is non-primitive in `FreeGroup (Fin 2)`. -/
theorem not_isPrimitiveWord_akbulutKirby_rel1 (n : ℤ) :
    ¬ IsPrimitiveWord (akbulutKirby n 1) := by
  let p01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let p12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let f : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) := FreeGroup.lift ![p01, p12]
  refine not_isPrimitiveWord_two_of_noncomm_ker f ?_ ?_
  · change f (genX * genY * genX * genY⁻¹ * genX⁻¹ * genY⁻¹) = 1
    have hx : f genX = p01 := by simp [f, genX]
    have hy : f genY = p12 := by simp [f, genY]
    simp only [map_mul, map_inv, hx, hy]
    ext i; fin_cases i <;> decide
  · have hx : f genX = p01 := by simp [f, genX]
    have hy : f genY = p12 := by simp [f, genY]
    rw [hx, hy]
    intro hEq
    have h0 := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) hEq
    exact absurd h0 (by decide)

/-- Both relators of `AK(3)` (`13_1`) — and more generally `akbulutKirby (6 * k + 3)` for every
`k : ℤ` — are non-primitive in `FreeGroup (Fin 2)`. -/
theorem not_isPrimitiveWord_akbulutKirby_six_mul_add_three (k : ℤ) :
    ¬ IsPrimitiveWord (akbulutKirby (6 * k + 3) 0) ∧
      ¬ IsPrimitiveWord (akbulutKirby (6 * k + 3) 1) := by
  refine ⟨?_, not_isPrimitiveWord_akbulutKirby_rel1 (6 * k + 3)⟩
  let c3 : Equiv.Perm (Fin 3) :=
    mkPerm3 ![1, 2, 0] ![2, 0, 1]
      (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
  let t01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let f : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) := FreeGroup.lift ![c3, t01]
  have hc3 : c3 ^ (3 : ℕ) = 1 := by ext i; fin_cases i <;> rfl
  have ht2 : t01 ^ (2 : ℕ) = 1 := by ext i; fin_cases i <;> decide
  refine not_isPrimitiveWord_two_of_noncomm_ker f ?_ ?_
  · change f (genX ^ (6 * k + 3) * (genY ^ ((6 * k + 3) + 1))⁻¹) = 1
    have hx : f genX = c3 := by simp [f, genX]
    have hy : f genY = t01 := by simp [f, genY]
    have h2 : (6 * k + 3) + 1 = 2 * (3 * k + 2) := by omega
    have h1 : 6 * k + 3 = 3 * (2 * k + 1) := by omega
    rw [h2, h1]
    simp only [map_mul, map_inv, map_zpow, hx, hy]
    have hx1 : c3 ^ (3 * (2 * k + 1)) = 1 := by
      rw [zpow_mul]; change (c3 ^ (3 : ℕ)) ^ (2 * k + 1) = 1; rw [hc3, one_zpow]
    have hy1 : t01 ^ (2 * (3 * k + 2)) = 1 := by
      rw [zpow_mul]; change (t01 ^ (2 : ℕ)) ^ (3 * k + 2) = 1; rw [ht2, one_zpow]
    rw [hx1, hy1, inv_one, mul_one]
  · have hx : f genX = c3 := by simp [f, genX]
    have hy : f genY = t01 := by simp [f, genY]
    rw [hx, hy]
    intro hEq
    have h0 := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) hEq
    exact absurd h0 (by decide)

/-- Both relators of `AK(3)` (`13_1`) are non-primitive in `FreeGroup (Fin 2)`. -/
theorem not_isPrimitiveWord_akbulutKirby_three :
    ¬ IsPrimitiveWord (akbulutKirby 3 0) ∧ ¬ IsPrimitiveWord (akbulutKirby 3 1) := by
  simpa using not_isPrimitiveWord_akbulutKirby_six_mul_add_three 0

/-- Both relators of `14_1 = millerSchuppP2 2`, `14_2 = solitarBurnsMacedonska 2 2`, and
`X1 = length14CensusX1` are non-primitive in `FreeGroup (Fin 2)`. -/
theorem not_isPrimitiveWord_length14_frontier :
    (¬ IsPrimitiveWord (millerSchuppP2 2 0) ∧ ¬ IsPrimitiveWord (millerSchuppP2 2 1)) ∧
    (¬ IsPrimitiveWord (solitarBurnsMacedonska 2 2 0) ∧
      ¬ IsPrimitiveWord (solitarBurnsMacedonska 2 2 1)) ∧
    (¬ IsPrimitiveWord (length14CensusX1 0) ∧ ¬ IsPrimitiveWord (length14CensusX1 1)) := by
  have hBS : ¬ IsPrimitiveWord (baumslagSolitarRelator 2) := by
    let px : Equiv.Perm (Fin 5) :=
      mkPerm5 ![0, 2, 1, 4, 3] ![0, 2, 1, 4, 3]
        (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
    let py : Equiv.Perm (Fin 5) :=
      mkPerm5 ![1, 3, 0, 4, 2] ![2, 0, 4, 1, 3]
        (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
    let f : FreeGroup (Fin 2) →* Equiv.Perm (Fin 5) := FreeGroup.lift ![px, py]
    refine not_isPrimitiveWord_two_of_noncomm_ker f ?_ ?_
    · dsimp only [baumslagSolitarRelator]
      have h3 : (2 : ℤ) + 1 = 3 := rfl
      rw [h3]
      have hx : f genX = px := by simp [f, genX]
      have hy : f genY = py := by simp [f, genY]
      simp only [map_mul, map_inv, map_zpow, hx, hy]
      ext i; fin_cases i <;> rfl
    · have hx : f genX = px := by simp [f, genX]
      have hy : f genY = py := by simp [f, genY]
      rw [hx, hy]
      intro hEq
      have h0 := congrArg (fun p : Equiv.Perm (Fin 5) => p 0) hEq
      exact absurd h0 (by decide)
  refine ⟨⟨hBS, ?_⟩, ⟨hBS, ?_⟩, ⟨?_, ?_⟩⟩
  · -- millerSchuppP2 2 1 = genX⁻¹ * (genX⁻¹ ^ 2 * genY⁻¹ * genX ^ 2 * genY⁻¹)
    let px : Equiv.Perm (Fin 5) :=
      mkPerm5 ![4, 0, 1, 2, 3] ![1, 2, 3, 4, 0]
        (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
    let py : Equiv.Perm (Fin 5) :=
      mkPerm5 ![0, 1, 3, 4, 2] ![0, 1, 4, 2, 3]
        (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
    let f : FreeGroup (Fin 2) →* Equiv.Perm (Fin 5) := FreeGroup.lift ![px, py]
    refine not_isPrimitiveWord_two_of_noncomm_ker f ?_ ?_
    · change f (genX⁻¹ * (genX⁻¹ ^ 2 * genY⁻¹ * genX ^ 2 * genY⁻¹)) = 1
      have hx : f genX = px := by simp [f, genX]
      have hy : f genY = py := by simp [f, genY]
      simp only [map_mul, map_inv, map_pow, hx, hy]
      ext i; fin_cases i <;> rfl
    · have hx : f genX = px := by simp [f, genX]
      have hy : f genY = py := by simp [f, genY]
      rw [hx, hy]
      intro hEq
      have h2 := congrArg (fun p : Equiv.Perm (Fin 5) => p 2) hEq
      exact absurd h2 (by decide)
  · -- solitarBurnsMacedonska 2 2 1 = baumslagSolitarRelatorY 2
    let px : Equiv.Perm (Fin 5) :=
      mkPerm5 ![1, 2, 3, 4, 0] ![4, 0, 1, 2, 3]
        (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
    let py : Equiv.Perm (Fin 5) :=
      mkPerm5 ![0, 4, 3, 2, 1] ![0, 4, 3, 2, 1]
        (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
    let f : FreeGroup (Fin 2) →* Equiv.Perm (Fin 5) := FreeGroup.lift ![px, py]
    refine not_isPrimitiveWord_two_of_noncomm_ker f ?_ ?_
    · change f (baumslagSolitarRelatorY 2) = 1
      dsimp only [baumslagSolitarRelatorY]
      have h3 : (2 : ℤ) + 1 = 3 := rfl
      rw [h3]
      have hx : f genX = px := by simp [f, genX]
      have hy : f genY = py := by simp [f, genY]
      simp only [map_mul, map_inv, map_zpow, hx, hy]
      ext i; fin_cases i <;> rfl
    · have hx : f genX = px := by simp [f, genX]
      have hy : f genY = py := by simp [f, genY]
      rw [hx, hy]
      intro hEq
      have h0 := congrArg (fun p : Equiv.Perm (Fin 5) => p 0) hEq
      exact absurd h0 (by decide)
  · -- length14CensusX1 0 = genX ^ 4 * genY ^ 3
    let px : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let py : Equiv.Perm (Fin 3) :=
      mkPerm3 ![1, 2, 0] ![2, 0, 1]
        (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
    let f : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) := FreeGroup.lift ![px, py]
    refine not_isPrimitiveWord_two_of_noncomm_ker f ?_ ?_
    · change f (genX ^ 4 * genY ^ 3) = 1
      have hx : f genX = px := by simp [f, genX]
      have hy : f genY = py := by simp [f, genY]
      simp only [map_mul, map_pow, hx, hy]
      ext i; fin_cases i <;> decide
    · have hx : f genX = px := by simp [f, genX]
      have hy : f genY = py := by simp [f, genY]
      rw [hx, hy]
      intro hEq
      have h0 := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) hEq
      exact absurd h0 (by decide)
  · -- length14CensusX1 1 = genX * genY * genX * genY ^ 2 * genX * genY⁻¹
    let px : Equiv.Perm (Fin 5) :=
      mkPerm5 ![0, 2, 1, 4, 3] ![0, 2, 1, 4, 3]
        (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
    let py : Equiv.Perm (Fin 5) :=
      mkPerm5 ![1, 2, 3, 0, 4] ![3, 0, 1, 2, 4]
        (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
    let f : FreeGroup (Fin 2) →* Equiv.Perm (Fin 5) := FreeGroup.lift ![px, py]
    refine not_isPrimitiveWord_two_of_noncomm_ker f ?_ ?_
    · change f (genX * genY * genX * genY ^ 2 * genX * genY⁻¹) = 1
      have hx : f genX = px := by simp [f, genX]
      have hy : f genY = py := by simp [f, genY]
      simp only [map_mul, map_inv, map_pow, hx, hy]
      ext i; fin_cases i <;> rfl
    · have hx : f genX = px := by simp [f, genX]
      have hy : f genY = py := by simp [f, genY]
      rw [hx, hy]
      intro hEq
      have h0 := congrArg (fun p : Equiv.Perm (Fin 5) => p 0) hEq
      exact absurd h0 (by decide)

/-- `ACStepFixedSlot fixed P Q`: an elementary Andrews–Curtis step that never applies `AC2`
(`mulRight`) to slot `fixed` (allowing arbitrary `AC1` inversions and `AC3` conjugations on both
slots, plus arbitrary `AC2` multiplications on slots `i ≠ fixed`). -/
inductive ACStepFixedSlot {r : ℕ} (fixed : Fin r) :
    BalancedPresentation r → BalancedPresentation r → Prop
  | invert (P : BalancedPresentation r) (i : Fin r) :
      ACStepFixedSlot fixed P (updateRelator P i (P i)⁻¹)
  | mulRight (P : BalancedPresentation r) (i j : Fin r) (hij : i ≠ j) (hif : i ≠ fixed) :
      ACStepFixedSlot fixed P (updateRelator P i (P i * P j))
  | conjGen (P : BalancedPresentation r) (i k : Fin r) (sgn : Bool) :
      ACStepFixedSlot fixed P (updateRelator P i (signedGen k sgn * P i * (signedGen k sgn)⁻¹))

/-- Reflexive-transitive closure of `ACStepFixedSlot fixed`. -/
inductive ACEquivFixedSlot {r : ℕ} (fixed : Fin r) :
    BalancedPresentation r → BalancedPresentation r → Prop
  | refl (P : BalancedPresentation r) : ACEquivFixedSlot fixed P P
  | step {P Q R : BalancedPresentation r} :
      ACStepFixedSlot fixed P Q → ACEquivFixedSlot fixed Q R → ACEquivFixedSlot fixed P R

lemma isPrimitiveWord_iff_of_acStepFixedSlot {r : ℕ} {fixed : Fin r}
    {P Q : BalancedPresentation r} (hs : ACStepFixedSlot fixed P Q) :
    IsPrimitiveWord (P fixed) ↔ IsPrimitiveWord (Q fixed) := by
  cases hs with
  | invert i =>
    by_cases hif : fixed = i
    · subst hif; rw [updateRelator_same, isPrimitiveWord_inv_iff]
    · rw [updateRelator_other _ _ hif]
  | mulRight i j _ hif =>
    rw [updateRelator_other _ _ (Ne.symm hif)]
  | conjGen i k sgn =>
    by_cases hif : fixed = i
    · subst hif; rw [updateRelator_same, isPrimitiveWord_conj_iff]
    · rw [updateRelator_other _ _ hif]

lemma isPrimitiveWord_iff_of_acEquivFixedSlot {r : ℕ} {fixed : Fin r}
    {P Q : BalancedPresentation r} (h : ACEquivFixedSlot fixed P Q) :
    IsPrimitiveWord (P fixed) ↔ IsPrimitiveWord (Q fixed) := by
  induction h with
  | refl _ => exact Iff.rfl
  | step hs _ ih => exact (isPrimitiveWord_iff_of_acStepFixedSlot hs).trans ih

/-- **Two-Slot `AC2` Complexity Lower Bound**:
If neither relator of `P : BalancedPresentation 2` is primitive in `FreeGroup (Fin 2)` (as holds
for `X2`, `AK(3)`, `14_1`, `14_2`, and `X1`), then for **every** `φ : MulAut (FreeGroup (Fin 2))`
and **every** slot permutation `σ : Equiv.Perm (Fin 2)`, no path leaving either slot `fixed` free
of `AC2` (`mulRight`) replacements can reach `(applyAut φ (trivialPresentation 2)) ∘ σ`.
Every rank-2 `ACEquiv` path from `P` to any free-group basis `![φ x, φ y]` must modify **both**
relator slots via `AC2`. -/
theorem not_acEquivFixedSlot_applyAut_trivialPresentation
    {P : BalancedPresentation 2}
    (h0 : ¬ IsPrimitiveWord (P 0)) (h1 : ¬ IsPrimitiveWord (P 1))
    (fixed : Fin 2) (φ : MulAut (FreeGroup (Fin 2))) (σ : Equiv.Perm (Fin 2)) :
    ¬ ACEquivFixedSlot fixed P (fun i => applyAut φ (trivialPresentation 2) (σ i)) := by
  intro hPath
  have hPrimTarget : IsPrimitiveWord (applyAut φ (trivialPresentation 2) (σ fixed)) :=
    ⟨φ, σ fixed, rfl⟩
  have hPrimInit : IsPrimitiveWord (P fixed) :=
    (isPrimitiveWord_iff_of_acEquivFixedSlot hPath).mpr hPrimTarget
  fin_cases fixed
  · exact h0 hPrimInit
  · exact h1 hPrimInit

/-- **1-Stabilized Instant Primitivity Collapse (`FreeGroup (Fin 3)`)**:
Upon 1-stabilization, for **every** rank-2 word `w : FreeGroup (Fin 2)` (including both
non-primitive relators of `X2`, `AK(3)`, `14_1`, `14_2`, and `X1`), a **single** `AC2`
right-multiplication by the stabilizing generator `gZ3` renders `embedStabilize 2 w * gZ3`
immediately primitive in `FreeGroup (Fin 3)`. -/
theorem isPrimitiveWord_embed_mul_gZ3 (w : FreeGroup (Fin 2)) :
    IsPrimitiveWord (embedStabilize 2 w * gZ3) := by
  let u : FreeGroup (Fin 3) := embedStabilize 2 w
  let F : FreeGroup (Fin 3) →* FreeGroup (Fin 3) :=
    FreeGroup.lift ![gX3, gY3, u * gZ3]
  let G : FreeGroup (Fin 3) →* FreeGroup (Fin 3) :=
    FreeGroup.lift ![gX3, gY3, u⁻¹ * gZ3]
  have hGEmbed : G.comp (embedStabilize 2) = embedStabilize 2 := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · change G (embedStabilize 2 genX) = embedStabilize 2 genX
      simp [embedStabilize, genX, G, gX3]
    · change G (embedStabilize 2 genY) = embedStabilize 2 genY
      simp [embedStabilize, genY, G, gY3]
  have hFEmbed : F.comp (embedStabilize 2) = embedStabilize 2 := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · change F (embedStabilize 2 genX) = embedStabilize 2 genX
      simp [embedStabilize, genX, F, gX3]
    · change F (embedStabilize 2 genY) = embedStabilize 2 genY
      simp [embedStabilize, genY, F, gY3]
  have hGu : G u = u :=
    congrArg (fun f : FreeGroup (Fin 2) →* FreeGroup (Fin 3) => f w) hGEmbed
  have hFu : F u = u :=
    congrArg (fun f : FreeGroup (Fin 2) →* FreeGroup (Fin 3) => f w) hFEmbed
  have hGF : ∀ x : FreeGroup (Fin 3), G (F x) = x := by
    have hComp : G.comp F = MonoidHom.id _ := by
      apply FreeGroup.ext_hom
      intro j
      fin_cases j
      · change G (F gX3) = gX3; simp [F, G, gX3]
      · change G (F gY3) = gY3; simp [F, G, gY3]
      · change G (F gZ3) = gZ3
        have hf : F gZ3 = u * gZ3 := by simp [F, gZ3]
        have hg : G gZ3 = u⁻¹ * gZ3 := by simp [G, gZ3]
        rw [hf, map_mul, hGu, hg]
        group
    intro x
    exact congrArg (fun f : FreeGroup (Fin 3) →* FreeGroup (Fin 3) => f x) hComp
  have hFG : ∀ x : FreeGroup (Fin 3), F (G x) = x := by
    have hComp : F.comp G = MonoidHom.id _ := by
      apply FreeGroup.ext_hom
      intro j
      fin_cases j
      · change F (G gX3) = gX3; simp [F, G, gX3]
      · change F (G gY3) = gY3; simp [F, G, gY3]
      · change F (G gZ3) = gZ3
        have hg : G gZ3 = u⁻¹ * gZ3 := by simp [G, gZ3]
        have hf : F gZ3 = u * gZ3 := by simp [F, gZ3]
        rw [hg, map_mul, map_inv, hFu, hf]
        group
    intro x
    exact congrArg (fun f : FreeGroup (Fin 3) →* FreeGroup (Fin 3) => f x) hComp
  let ψ : MulAut (FreeGroup (Fin 3)) :=
    { toFun := F
      invFun := G
      left_inv := hGF
      right_inv := hFG
      map_mul' := fun x y => map_mul F x y }
  refine ⟨ψ, 2, ?_⟩
  change u * gZ3 = F gZ3
  simp [F, gZ3]

/-! ### Section 3: Canonical Cyclic Reduction, Rank-`r` Whitehead Multigraph Invariance,
Complete-`K₄` Rank-2 Structure, and Universal Disconnection Under 1-Stabilization -/

/-- `IsCyclicRot u v`: `v` is a cyclic rotation of `u` (`u = l₁ ++ l₂` and `v = l₂ ++ l₁`). -/
def IsCyclicRot {β : Type*} (u v : List β) : Prop :=
  ∃ l₁ l₂ : List β, u = l₁ ++ l₂ ∧ v = l₂ ++ l₁

lemma isCyclicRot_refl {β : Type*} (u : List β) : IsCyclicRot u u :=
  ⟨[], u, by simp, by simp⟩

lemma isCyclicRot_symm {β : Type*} {u v : List β} (h : IsCyclicRot u v) : IsCyclicRot v u := by
  rcases h with ⟨l₁, l₂, h₁, h₂⟩
  exact ⟨l₂, l₁, h₂, h₁⟩

lemma isCyclicRot_trans {β : Type*} {u v w : List β}
    (huv : IsCyclicRot u v) (hvw : IsCyclicRot v w) : IsCyclicRot u w := by
  rcases huv with ⟨a, b, rfl, hv⟩
  rcases hvw with ⟨c, d, hvc, rfl⟩
  have hEq : b ++ a = c ++ d := hv.symm.trans hvc
  rcases List.append_eq_append_iff.mp hEq with ⟨m, hcm, ham⟩ | ⟨m, hbm, hdm⟩
  · refine ⟨m, d ++ b, ?_, ?_⟩
    · rw [ham, List.append_assoc]
    · rw [hcm, ← List.append_assoc]
  · refine ⟨a ++ c, m, ?_, ?_⟩
    · rw [hbm, ← List.append_assoc]
    · rw [hdm, List.append_assoc]

lemma isCyclicRot_length {β : Type*} {u v : List β} (h : IsCyclicRot u v) :
    u.length = v.length := by
  rcases h with ⟨l₁, l₂, rfl, rfl⟩
  simp [Nat.add_comm]

lemma isCyclicRot_nil_iff {β : Type*} {u : List β} :
    IsCyclicRot [] u ↔ u = [] := by
  constructor
  · intro h
    have hl := (isCyclicRot_length h).symm
    exact List.eq_nil_of_length_eq_zero hl
  · rintro rfl; exact isCyclicRot_refl []

lemma isCyclicRot_invRev {α : Type*} {u v : List (α × Bool)} (h : IsCyclicRot u v) :
    IsCyclicRot (FreeGroup.invRev u) (FreeGroup.invRev v) := by
  rcases h with ⟨l₁, l₂, rfl, rfl⟩
  exact ⟨FreeGroup.invRev l₂, FreeGroup.invRev l₁,
    FreeGroup.invRev_append, FreeGroup.invRev_append⟩

/-- A word `L : List (α × Bool)` is **cyclically reduced** if it is freely reduced and its first
and last letters are not formal inverses. -/
def IsCyclicallyReduced {α : Type*} (L : List (α × Bool)) : Prop :=
  FreeGroup.IsReduced L ∧ ∀ a ∈ L.head?, ∀ b ∈ L.getLast?, b ≠ invLet a

lemma isCyclicallyReduced_nil {α : Type*} :
    IsCyclicallyReduced ([] : List (α × Bool)) :=
  ⟨isReduced_nil, by intro a ha; simp at ha⟩

lemma isCyclicallyReduced_singleton {α : Type*} (a : α × Bool) :
    IsCyclicallyReduced [a] :=
  ⟨isReduced_singleton a, by
    intro x hx y hy
    simp only [List.head?_cons, List.getLast?_singleton, Option.mem_def,
      Option.some.injEq] at hx hy
    rw [← hx, ← hy]
    exact (invLet_ne_self a).symm⟩

lemma isReduced_invRev {α : Type*} :
    ∀ {L : List (α × Bool)}, FreeGroup.IsReduced L → FreeGroup.IsReduced (FreeGroup.invRev L)
  | [], _ => isReduced_nil
  | [a], _ => isReduced_singleton (invLet a)
  | a :: b :: tl, h => by
    rcases isReduced_cons_cons.mp h with ⟨hab, htl⟩
    rw [invRev_cons]
    refine isReduced_append_of_boundary (isReduced_invRev htl) (isReduced_singleton (invLet a)) ?_
    intro x hx y hy
    rw [getLast?_invRev] at hx
    simp only [List.head?_cons, Option.map_some, Option.mem_def, Option.some.injEq] at hx hy
    subst hx; subst hy
    rw [invLet_invLet]
    intro hEq
    exact hab hEq.symm

lemma head?_invRev {α : Type*} :
    ∀ (R : List (α × Bool)), (FreeGroup.invRev R).head? = R.getLast?.map invLet
  | [] => rfl
  | [a] => rfl
  | a :: b :: tl => by
    rw [invRev_cons, List.head?_append_of_ne_nil]
    · exact head?_invRev (b :: tl)
    · intro h
      have hl := congrArg List.length h
      rw [FreeGroup.invRev_length] at hl
      simp at hl

lemma isCyclicallyReduced_invRev {α : Type*} {L : List (α × Bool)}
    (h : IsCyclicallyReduced L) : IsCyclicallyReduced (FreeGroup.invRev L) := by
  refine ⟨isReduced_invRev h.1, ?_⟩
  intro x hx y hy
  rw [head?_invRev] at hx
  rw [getLast?_invRev] at hy
  rcases hL1 : L.getLast? with _ | b
  · simp [hL1] at hx
  · rcases hL0 : L.head? with _ | a
    · simp [hL0] at hy
    · simp only [hL1, hL0, Option.map_some, Option.mem_def, Option.some.injEq] at hx hy
      subst hx; subst hy
      rw [invLet_invLet]
      intro hEq
      apply h.2 a hL0 b hL1
      exact hEq.symm

lemma isCyclicallyReduced_of_isCyclicRot {α : Type*} {u v : List (α × Bool)}
    (h : IsCyclicallyReduced u) (hrot : IsCyclicRot u v) : IsCyclicallyReduced v := by
  rcases hrot with ⟨l₁, l₂, rfl, rfl⟩
  by_cases hl₁ : l₁ = []
  · subst hl₁; simpa using h
  · by_cases hl₂ : l₂ = []
    · subst hl₂; simpa using h
    · have hRed₁ : FreeGroup.IsReduced l₁ := by
        simpa [List.take_left] using isReduced_take h.1 l₁.length
      have hRed₂ : FreeGroup.IsReduced l₂ := by
        simpa [List.drop_left] using isReduced_drop h.1 l₁.length
      have hBnd21 : ∀ x ∈ l₂.getLast?, ∀ y ∈ l₁.head?, y ≠ invLet x := by
        intro x hx y hy
        have hx' : x ∈ (l₁ ++ l₂).getLast? := by
          rwa [List.getLast?_append_of_ne_nil _ hl₂]
        have hy' : y ∈ (l₁ ++ l₂).head? := by
          rwa [List.head?_append_of_ne_nil _ hl₁]
        exact fun hEq => h.2 y hy' x hx' (by rw [hEq, invLet_invLet])
      refine ⟨isReduced_append_of_boundary hRed₂ hRed₁ hBnd21, ?_⟩
      intro a ha b hb
      rw [List.head?_append_of_ne_nil _ hl₂] at ha
      rw [List.getLast?_append_of_ne_nil _ hl₁] at hb
      have hSub : FreeGroup.IsReduced ([b] ++ [a]) := by
        have hbLast : l₁ = l₁.dropLast ++ [b] := by
          have hget : l₁.getLast hl₁ = b := by
            have := List.getLast?_eq_some_getLast hl₁
            rw [this] at hb; exact Option.some.inj hb
          rw [← hget]; exact (List.dropLast_append_getLast hl₁).symm
        rcases List.exists_cons_of_ne_nil hl₂ with ⟨c, l₂', hc⟩
        rw [hc] at ha
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha
        subst ha
        have hEqU : l₁ ++ l₂ = l₁.dropLast ++ ([b, c] ++ l₂') := by
          rw [hc]
          conv_lhs => rw [hbLast]
          simp [List.append_assoc]
        have hRedU := h.1
        rw [hEqU] at hRedU
        have hDrop := isReduced_drop hRedU l₁.dropLast.length
        rw [List.drop_left] at hDrop
        simpa using isReduced_take hDrop 2
      intro hEq
      apply (isReduced_cons_cons.mp hSub).1
      rw [hEq, invLet_invLet]

/-- Single-step outer inverse-pair stripping on `List (α × Bool)`. -/
def stripOnce {α : Type*} [DecidableEq α] (L : List (α × Bool)) : List (α × Bool) :=
  match L with
  | [] => []
  | [_] => L
  | a :: rest =>
    match rest.getLast? with
    | some b => if b = invLet a then rest.dropLast else L
    | none => L

/-- Iterated outer stripping (`n` steps). -/
def cycReduce {α : Type*} [DecidableEq α] : ℕ → List (α × Bool) → List (α × Bool)
  | 0, L => L
  | n + 1, L => cycReduce n (stripOnce L)

/-- Canonical cyclically reduced core of a word `L : List (α × Bool)`. -/
def cycCore {α : Type*} [DecidableEq α] (L : List (α × Bool)) : List (α × Bool) :=
  cycReduce L.length L

lemma stripOnce_sublist {α : Type*} [DecidableEq α] (L : List (α × Bool)) :
    List.Sublist (stripOnce L) L := by
  cases L with
  | nil => exact List.Sublist.refl []
  | cons a rest =>
    cases rest with
    | nil => exact List.Sublist.refl [a]
    | cons c tl =>
      dsimp only [stripOnce]
      rcases hLast : (c :: tl).getLast? with _ | b
      · exact List.Sublist.refl _
      · dsimp only
        split_ifs
        · exact List.Sublist.cons _ (List.dropLast_sublist _)
        · exact List.Sublist.refl _

lemma cycReduce_sublist {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (L : List (α × Bool)), List.Sublist (cycReduce n L) L
  | 0, L => List.Sublist.refl L
  | n + 1, L => (cycReduce_sublist n (stripOnce L)).trans (stripOnce_sublist L)

lemma cycCore_sublist {α : Type*} [DecidableEq α] (L : List (α × Bool)) :
    List.Sublist (cycCore L) L :=
  cycReduce_sublist L.length L

lemma cycCore_length_le {α : Type*} [DecidableEq α] (L : List (α × Bool)) :
    (cycCore L).length ≤ L.length :=
  (cycCore_sublist L).length_le

lemma stripOnce_eq_self {α : Type*} [DecidableEq α] {L : List (α × Bool)}
    (h : ∀ a ∈ L.head?, ∀ b ∈ L.getLast?, b ≠ invLet a) :
    stripOnce L = L := by
  cases L with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons c tl =>
      dsimp only [stripOnce]
      have hne : c :: tl ≠ [] := List.cons_ne_nil c tl
      rw [List.getLast?_eq_some_getLast hne]
      dsimp only
      have hLast : (c :: tl).getLast hne ∈ (a :: c :: tl).getLast? := by
        rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast hne]
        rfl
      have hNeInv : (c :: tl).getLast hne ≠ invLet a := h a rfl _ hLast
      simp [hNeInv]

lemma cycReduce_eq_self {α : Type*} [DecidableEq α] {L : List (α × Bool)}
    (h : ∀ a ∈ L.head?, ∀ b ∈ L.getLast?, b ≠ invLet a) :
    ∀ n : ℕ, cycReduce n L = L
  | 0 => rfl
  | n + 1 => by rw [cycReduce, stripOnce_eq_self h, cycReduce_eq_self h n]

lemma cycReduce_conj_decomp {α : Type*} [DecidableEq α] :
    ∀ (t : List (α × Bool)) {u : List (α × Bool)} (_hne : u ≠ [])
      (_hCyc : ∀ a ∈ u.head?, ∀ b ∈ u.getLast?, b ≠ invLet a) (n : ℕ),
      t.length ≤ n →
      cycReduce n (t ++ u ++ FreeGroup.invRev t) = u
  | [], u, _, hCyc, n, _ => by
    simpa using cycReduce_eq_self hCyc n
  | a :: t', u, hne, hCyc, 0, hle => by simp at hle
  | a :: t', u, hne, hCyc, n + 1, hle => by
    let mid := t' ++ u ++ FreeGroup.invRev t'
    have hMidNe : mid ≠ [] := by
      intro hNil
      have huNil : u = [] := by
        have := List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp hNil).1
        exact this.2
      exact hne huNil
    have hDecomp : (a :: t') ++ u ++ FreeGroup.invRev (a :: t') =
        a :: (mid ++ [invLet a]) := by
      simp [mid, invRev_cons, List.append_assoc]
    rw [hDecomp, cycReduce]
    have hStrip : stripOnce (a :: (mid ++ [invLet a])) = mid := by
      rcases List.exists_cons_of_ne_nil hMidNe with ⟨c, cs, hcs⟩
      have hRest : mid ++ [invLet a] = c :: (cs ++ [invLet a]) := by simp [hcs]
      rw [hRest]
      dsimp only [stripOnce]
      have hLast : (c :: (cs ++ [invLet a])).getLast? = some (invLet a) := by
        rw [← hRest]
        exact List.getLast?_concat
      have hDrop : (c :: (cs ++ [invLet a])).dropLast = mid := by
        rw [← hRest]
        exact List.dropLast_concat
      rw [hLast]
      simp [hDrop]
    rw [hStrip]
    exact cycReduce_conj_decomp t' hne hCyc n (by simp at hle; omega)

/-- Any word of the form `t ++ u ++ FreeGroup.invRev t` with `u ≠ []` cyclically non-cancelling
has exact `cycCore` equal to `u`. -/
lemma cycCore_conj_decomp {α : Type*} [DecidableEq α]
    (t : List (α × Bool)) {u : List (α × Bool)} (hne : u ≠ [])
    (hCyc : ∀ a ∈ u.head?, ∀ b ∈ u.getLast?, b ≠ invLet a) :
    cycCore (t ++ u ++ FreeGroup.invRev t) = u := by
  unfold cycCore
  refine cycReduce_conj_decomp t hne hCyc _ ?_
  simp only [List.length_append, FreeGroup.invRev_length]
  omega

/-- **Canonical Conjugacy-Core Decomposition of Reduced Words**:
Every freely reduced word `L : List (α × Bool)` decomposes uniquely as
`L = t ++ cycCore L ++ FreeGroup.invRev t` with `IsCyclicallyReduced (cycCore L)`. -/
theorem exists_conj_decomp_of_isReduced {α : Type*} [DecidableEq α]
    {L : List (α × Bool)} (hRed : FreeGroup.IsReduced L) :
    ∃ t : List (α × Bool),
      L = t ++ cycCore L ++ FreeGroup.invRev t ∧
      IsCyclicallyReduced (cycCore L) ∧
      (cycCore L = [] ↔ L = []) := by
  have hStrong : ∀ (n : ℕ) (W : List (α × Bool)),
      W.length ≤ n → FreeGroup.IsReduced W →
      ∃ t : List (α × Bool),
        W = t ++ cycCore W ++ FreeGroup.invRev t ∧
        IsCyclicallyReduced (cycCore W) ∧
        (cycCore W = [] ↔ W = []) := by
    intro n
    induction n with
    | zero =>
      intro W hle _
      have hNil : W = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
      subst hNil
      exact ⟨[], rfl, isCyclicallyReduced_nil, ⟨fun _ => rfl, fun _ => rfl⟩⟩
    | succ m ih =>
      intro W hle hW
      cases W with
      | nil =>
        exact ⟨[], rfl, isCyclicallyReduced_nil, ⟨fun _ => rfl, fun _ => rfl⟩⟩
      | cons a rest =>
        cases rest with
        | nil =>
          refine ⟨[], ?_, ?_, ?_⟩
          · simp [cycCore, cycReduce, stripOnce]
          · simpa [cycCore, cycReduce, stripOnce] using isCyclicallyReduced_singleton a
          · simp [cycCore, cycReduce, stripOnce]
        | cons c tl =>
          have hRestNe : c :: tl ≠ [] := List.cons_ne_nil c tl
          let b := (c :: tl).getLast hRestNe
          let mid := (c :: tl).dropLast
          have hSplit : c :: tl = mid ++ [b] := (List.dropLast_append_getLast hRestNe).symm
          by_cases hb : b = invLet a
          · have hMidNe : mid ≠ [] := by
              intro hNil
              rw [hNil, hb] at hSplit
              simp only [List.nil_append, List.cons.injEq] at hSplit
              rcases hSplit with ⟨hc, htl⟩
              subst hc; subst htl
              exact (isReduced_cons_cons.mp hW).1 rfl
            have hMidRed : FreeGroup.IsReduced mid := by
              have hTail : FreeGroup.IsReduced (c :: tl) := isReduced_tail hW
              rw [hSplit] at hTail
              simpa [List.take_left] using isReduced_take hTail mid.length
            have hMidLen : mid.length ≤ m := by
              have hl := congrArg List.length hSplit
              simp only [List.length_cons, List.length_append] at hl hle
              omega
            rcases ih mid hMidLen hMidRed with ⟨t', hMidEq, hMidCyc, hMidNil⟩
            have hCoreNe : cycCore mid ≠ [] := fun h0 => hMidNe (hMidNil.mp h0)
            have hWEq : a :: c :: tl =
                (a :: t') ++ cycCore mid ++ FreeGroup.invRev (a :: t') := by
              rw [hSplit, hb]
              conv_lhs => rw [hMidEq]
              simp [invRev_cons, List.append_assoc]
            have hCoreEq : cycCore (a :: c :: tl) = cycCore mid := by
              rw [hWEq]
              exact cycCore_conj_decomp (a :: t') hCoreNe hMidCyc.2
            refine ⟨a :: t', ?_, ?_, ?_⟩
            · rwa [hCoreEq]
            · rwa [hCoreEq]
            · rw [hCoreEq]
              exact ⟨fun h0 => absurd h0 hCoreNe, fun h0 => by simp at h0⟩
          · have hCycW : IsCyclicallyReduced (a :: c :: tl) := by
              refine ⟨hW, ?_⟩
              intro x hx y hy
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
              rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast hRestNe] at hy
              simp only [Option.mem_def, Option.some.injEq] at hy
              subst hx; subst hy
              exact hb
            have hCoreSelf : cycCore (a :: c :: tl) = a :: c :: tl :=
              cycReduce_eq_self hCycW.2 _
            refine ⟨[], ?_, ?_, ?_⟩
            · simp [hCoreSelf]
            · rwa [hCoreSelf]
            · simp [hCoreSelf]
  exact hStrong L.length L le_rfl hRed

/-- `AC1` action on `cycCore`: inverting `w : FreeGroup α` inverts and reverses `cycCore w.toWord`. -/
theorem cycCore_toWord_inv {α : Type*} [DecidableEq α] (w : FreeGroup α) :
    cycCore w⁻¹.toWord = FreeGroup.invRev (cycCore w.toWord) := by
  rcases exists_conj_decomp_of_isReduced (FreeGroup.isReduced_toWord (x := w)) with
    ⟨t, hEq, hCyc, hNil⟩
  by_cases hw : w.toWord = []
  · rw [FreeGroup.toWord_inv, hw]
    rfl
  · have hCoreNe : cycCore w.toWord ≠ [] := fun h0 => hw (hNil.mp h0)
    have hInvNe : FreeGroup.invRev (cycCore w.toWord) ≠ [] := by
      intro h0
      have hl := congrArg List.length h0
      rw [FreeGroup.invRev_length] at hl
      exact hCoreNe (List.eq_nil_of_length_eq_zero hl)
    have hInvCyc := isCyclicallyReduced_invRev hCyc
    have hInvEq : w⁻¹.toWord =
        t ++ FreeGroup.invRev (cycCore w.toWord) ++ FreeGroup.invRev t := by
      rw [FreeGroup.toWord_inv]
      conv_lhs => rw [hEq]
      rw [FreeGroup.invRev_append, FreeGroup.invRev_append,
        FreeGroup.invRev_invRev, List.append_assoc]
    rw [hInvEq]
    exact cycCore_conj_decomp t hInvNe hInvCyc.2

/-- Single-letter conjugation dichotomy on a non-empty cyclically reduced word `u`:
either `b` cancels at one end of `u` (rotating `u` by 1 letter in `FreeGroup α`), or
`[b] ++ u ++ [invLet b]` has no cancellation at either junction. -/
lemma single_conj_cycReduced {α : Type*} [DecidableEq α]
    (b : α × Bool) {u : List (α × Bool)} (hu : IsCyclicallyReduced u) (hne : u ≠ []) :
    (∃ u' : List (α × Bool),
      IsCyclicRot u u' ∧ IsCyclicallyReduced u' ∧ u' ≠ [] ∧
      FreeGroup.mk [b] * FreeGroup.mk u * (FreeGroup.mk [b])⁻¹ = FreeGroup.mk u') ∨
    ((∀ c ∈ u.head?, c ≠ invLet b) ∧ (∀ d ∈ u.getLast?, invLet b ≠ invLet d)) := by
  rcases List.exists_cons_of_ne_nil hne with ⟨c, tl, hCons⟩
  by_cases hc : c = invLet b
  · left
    let u' := tl ++ [c]
    have hRot : IsCyclicRot u u' := ⟨[c], tl, by simp [hCons], rfl⟩
    refine ⟨u', hRot, isCyclicallyReduced_of_isCyclicRot hu hRot, by simp [u'], ?_⟩
    have hbEq : b = invLet c := by rw [hc, invLet_invLet]
    rw [hCons, hbEq]
    have hSplit : FreeGroup.mk (c :: tl) = FreeGroup.mk [c] * FreeGroup.mk tl := by
      rw [FreeGroup.mul_mk]; rfl
    have hSplit' : FreeGroup.mk u' = FreeGroup.mk tl * FreeGroup.mk [c] := by
      rw [FreeGroup.mul_mk]
    have hInvC : FreeGroup.mk [invLet c] = (FreeGroup.mk [c])⁻¹ := by
      change FreeGroup.mk (FreeGroup.invRev [c]) = (FreeGroup.mk [c])⁻¹
      exact FreeGroup.inv_mk.symm
    rw [hSplit, hSplit', hInvC]
    group
  · let d := u.getLast hne
    let init := u.dropLast
    have hLastEq : u = init ++ [d] := (List.dropLast_append_getLast hne).symm
    by_cases hd : invLet b = invLet d
    · left
      have hbd : b = d := by
        have := congrArg invLet hd
        simpa using this
      let u' := [d] ++ init
      have hRot : IsCyclicRot u u' := ⟨init, [d], hLastEq, rfl⟩
      refine ⟨u', hRot, isCyclicallyReduced_of_isCyclicRot hu hRot, by simp [u'], ?_⟩
      rw [hbd]
      have hSplit : FreeGroup.mk u = FreeGroup.mk init * FreeGroup.mk [d] := by
        conv_lhs => rw [hLastEq]
        rw [FreeGroup.mul_mk]
      have hSplit' : FreeGroup.mk u' = FreeGroup.mk [d] * FreeGroup.mk init := by
        rw [FreeGroup.mul_mk]
      rw [hSplit, hSplit']
      group
    · right
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [hCons] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
        subst hx; exact hc
      · intro y hy
        rw [List.getLast?_eq_some_getLast hne] at hy
        simp only [Option.mem_def, Option.some.injEq] at hy
        subst hy; exact hd

/-- Conjugating a non-empty cyclically reduced word `FreeGroup.mk u` by **any** free-group element
`z : FreeGroup α` yields a reduced word `s' ++ u' ++ FreeGroup.invRev s'` whose cyclically reduced
core `u'` is a cyclic rotation of `u`. -/
lemma exists_conj_decomp_z_mul {α : Type*} [DecidableEq α]
    (z : FreeGroup α) {u : List (α × Bool)} (hu : IsCyclicallyReduced u) (hne : u ≠ []) :
    ∃ (s' u' : List (α × Bool)),
      IsCyclicRot u u' ∧ IsCyclicallyReduced u' ∧ u' ≠ [] ∧
      (z * FreeGroup.mk u * z⁻¹).toWord = s' ++ u' ++ FreeGroup.invRev s' := by
  have hStrong : ∀ (n : ℕ) (g : FreeGroup α) (v : List (α × Bool)),
      g.toWord.length ≤ n → IsCyclicallyReduced v → v ≠ [] →
      ∃ (s' u' : List (α × Bool)),
        IsCyclicRot v u' ∧ IsCyclicallyReduced u' ∧ u' ≠ [] ∧
        (g * FreeGroup.mk v * g⁻¹).toWord = s' ++ u' ++ FreeGroup.invRev s' := by
    intro n
    induction n with
    | zero =>
      intro g v hle hv hvNe
      have hgNil : g.toWord = [] :=
        List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
      have hg1 : g = 1 := FreeGroup.toWord_eq_nil_iff.mp hgNil
      subst hg1
      refine ⟨[], v, isCyclicRot_refl v, hv, hvNe, ?_⟩
      simp [toWord_mk_of_isReduced hv.1]
    | succ m ih =>
      intro g v hle hv hvNe
      by_cases hgNil : g.toWord = []
      · have hg1 : g = 1 := FreeGroup.toWord_eq_nil_iff.mp hgNil
        subst hg1
        refine ⟨[], v, isCyclicRot_refl v, hv, hvNe, ?_⟩
        simp [toWord_mk_of_isReduced hv.1]
      · let b := g.toWord.getLast hgNil
        let sInit := g.toWord.dropLast
        have hSplitG : g.toWord = sInit ++ [b] :=
          (List.dropLast_append_getLast hgNil).symm
        have hsInitRed : FreeGroup.IsReduced sInit := by
          have hRedG := FreeGroup.isReduced_toWord (x := g)
          rw [hSplitG] at hRedG
          simpa [List.take_left] using isReduced_take hRedG sInit.length
        have hgFactor : g = FreeGroup.mk sInit * FreeGroup.mk [b] := by
          conv_lhs => rw [← FreeGroup.mk_toWord (x := g), hSplitG]
          rw [FreeGroup.mul_mk]
        rcases single_conj_cycReduced b hv hvNe with
          ⟨v₁, hRot₁, hv₁, hv₁Ne, hConj₁⟩ | ⟨hBndL, hBndR⟩
        · let gInit := FreeGroup.mk sInit
          have hgInitWord : gInit.toWord = sInit := toWord_mk_of_isReduced hsInitRed
          have hgInitLen : gInit.toWord.length ≤ m := by
            rw [hgInitWord]
            have hl := congrArg List.length hSplitG
            simp only [List.length_append, List.length_singleton] at hl
            omega
          rcases ih gInit v₁ hgInitLen hv₁ hv₁Ne with ⟨s', u', hRot₂, hu', hu'Ne, hWord⟩
          refine ⟨s', u', isCyclicRot_trans hRot₁ hRot₂, hu', hu'Ne, ?_⟩
          have hAssoc : g * FreeGroup.mk v * g⁻¹ = gInit * FreeGroup.mk v₁ * gInit⁻¹ := by
            calc
              g * FreeGroup.mk v * g⁻¹
                  = gInit * (FreeGroup.mk [b] * FreeGroup.mk v * (FreeGroup.mk [b])⁻¹) *
                      gInit⁻¹ := by dsimp only [gInit]; rw [hgFactor]; group
              _ = gInit * FreeGroup.mk v₁ * gInit⁻¹ := by rw [hConj₁]
          rwa [hAssoc]
        · refine ⟨g.toWord, v, isCyclicRot_refl v, hv, hvNe, ?_⟩
          have hRedAll : FreeGroup.IsReduced (g.toWord ++ v ++ FreeGroup.invRev g.toWord) := by
            have hRedGV : FreeGroup.IsReduced (g.toWord ++ v) := by
              refine isReduced_append_of_boundary (FreeGroup.isReduced_toWord (x := g)) hv.1 ?_
              intro x hx y hy
              rw [hSplitG, List.getLast?_concat, Option.mem_def, Option.some.injEq] at hx
              subst hx
              exact hBndL y hy
            refine isReduced_append_of_boundary hRedGV
              (isReduced_invRev (FreeGroup.isReduced_toWord (x := g))) ?_
            intro x hx y hy
            rw [List.getLast?_append_of_ne_nil _ hvNe] at hx
            rw [head?_invRev, hSplitG, List.getLast?_concat] at hy
            simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hy
            subst hy
            exact hBndR x hx
          have hMkAll : g * FreeGroup.mk v * g⁻¹ =
              FreeGroup.mk (g.toWord ++ v ++ FreeGroup.invRev g.toWord) := by
            rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, FreeGroup.mk_toWord]
          rw [hMkAll, toWord_mk_of_isReduced hRedAll]
  exact hStrong z.toWord.length z u le_rfl hu hne

/-- **Arbitrary-Conjugation Rotation Theorem for `cycCore`**:
For **every** `z w : FreeGroup α`, `cycCore (z * w * z⁻¹).toWord` is a cyclic rotation of
`cycCore w.toWord` (and in particular has identical length). -/
theorem isCyclicRot_cycCore_conj {α : Type*} [DecidableEq α] (z w : FreeGroup α) :
    IsCyclicRot (cycCore w.toWord) (cycCore (z * w * z⁻¹).toWord) := by
  by_cases hw1 : w = 1
  · subst hw1
    have hz : z * 1 * z⁻¹ = (1 : FreeGroup α) := by group
    rw [hz]
    exact isCyclicRot_refl _
  · rcases exists_conj_decomp_of_isReduced (FreeGroup.isReduced_toWord (x := w)) with
      ⟨t, hEq, hCyc, hNil⟩
    have hwNe : w.toWord ≠ [] := toWord_ne_nil_of_ne_one hw1
    have hCoreNe : cycCore w.toWord ≠ [] := fun h0 => hwNe (hNil.mp h0)
    have hwMk : w = FreeGroup.mk t * FreeGroup.mk (cycCore w.toWord) * (FreeGroup.mk t)⁻¹ := by
      conv_lhs => rw [← FreeGroup.mk_toWord (x := w), hEq]
      rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    have hConjEq : z * w * z⁻¹ =
        (z * FreeGroup.mk t) * FreeGroup.mk (cycCore w.toWord) * (z * FreeGroup.mk t)⁻¹ := by
      conv_lhs => rw [hwMk]
      group
    rcases exists_conj_decomp_z_mul (z * FreeGroup.mk t) hCyc hCoreNe with
      ⟨s', u', hRot, hu', hu'Ne, hWord⟩
    rw [hConjEq, hWord, cycCore_conj_decomp s' hu'Ne hu'.2]
    exact hRot

/-- Cyclic adjacent letter pairs of `L : List β`. -/
def cyclicAdjPairs {β : Type*} : List β → List (β × β)
  | [] => []
  | a :: tl => List.zip (a :: tl) (tl ++ [a])

private lemma zip_append_singleton {β : Type*} :
    ∀ (xs ys : List β) (u v : β),
      xs.length = ys.length →
      List.zip (xs ++ [u]) (ys ++ [v]) = List.zip xs ys ++ [(u, v)]
  | [], [], u, v, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: xs, y :: ys, u, v, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp [zip_append_singleton xs ys u v h]

/-- 1-step left rotation on a list. -/
def rotLeft1 {β : Type*} : List β → List β
  | [] => []
  | a :: tl => tl ++ [a]

private lemma cyclicAdjPairs_rotLeft1_perm {β : Type*} (L : List β) :
    List.Perm (cyclicAdjPairs L) (cyclicAdjPairs (rotLeft1 L)) := by
  cases L with
  | nil => exact List.Perm.refl []
  | cons a tl =>
    cases tl with
    | nil => exact List.Perm.refl [(a, a)]
    | cons b rest =>
      have hL : cyclicAdjPairs (a :: b :: rest) =
          (a, b) :: List.zip (b :: rest) (rest ++ [a]) := rfl
      have hR : cyclicAdjPairs ((b :: rest) ++ [a]) =
          List.zip (b :: rest) (rest ++ [a]) ++ [(a, b)] := by
        change List.zip ((b :: rest) ++ [a]) ((rest ++ [a]) ++ [b]) = _
        exact zip_append_singleton (b :: rest) (rest ++ [a]) a b (by simp)
      rw [rotLeft1, hL, hR]
      exact (List.perm_append_singleton (a, b) (List.zip (b :: rest) (rest ++ [a]))).symm

private def rotLeftN {β : Type*} : ℕ → List β → List β
  | 0, L => L
  | n + 1, L => rotLeftN n (rotLeft1 L)

private lemma rotLeftN_append {β : Type*} :
    ∀ (l₁ l₂ : List β), rotLeftN l₁.length (l₁ ++ l₂) = l₂ ++ l₁
  | [], l₂ => by simp [rotLeftN]
  | a :: tl, l₂ => by
    calc
      rotLeftN (tl.length + 1) ((a :: tl) ++ l₂)
          = rotLeftN tl.length (tl ++ (l₂ ++ [a])) := by
            simp [rotLeftN, rotLeft1, List.append_assoc]
      _ = (l₂ ++ [a]) ++ tl := rotLeftN_append tl (l₂ ++ [a])
      _ = l₂ ++ (a :: tl) := by simp [List.append_assoc]

private lemma cyclicAdjPairs_rotLeftN_perm {β : Type*} :
    ∀ (n : ℕ) (L : List β), List.Perm (cyclicAdjPairs L) (cyclicAdjPairs (rotLeftN n L))
  | 0, _ => List.Perm.refl _
  | n + 1, L =>
    (cyclicAdjPairs_rotLeft1_perm L).trans (cyclicAdjPairs_rotLeftN_perm n (rotLeft1 L))

lemma isCyclicRot_cyclicAdjPairs_perm {β : Type*} {u v : List β} (h : IsCyclicRot u v) :
    List.Perm (cyclicAdjPairs u) (cyclicAdjPairs v) := by
  rcases h with ⟨l₁, l₂, rfl, rfl⟩
  rw [← rotLeftN_append l₁ l₂]
  exact cyclicAdjPairs_rotLeftN_perm l₁.length (l₁ ++ l₂)

/-- Non-cyclic adjacent letter pairs of `L : List β`. -/
def linAdjPairs {β : Type*} : List β → List (β × β)
  | [] => []
  | [_] => []
  | a :: b :: tl => (a, b) :: linAdjPairs (b :: tl)

private lemma cyclicAdjPairs_ne_nil {β : Type*} (L : List β) (hne : L ≠ []) :
    cyclicAdjPairs L = linAdjPairs L ++ [(L.getLast hne, L.head hne)] := by
  cases L with
  | nil => exact absurd rfl hne
  | cons a tl =>
    cases tl with
    | nil => rfl
    | cons b rest =>
      change (a, b) :: List.zip (b :: rest) (rest ++ [a]) =
        (a, b) :: (linAdjPairs (b :: rest) ++ [((b :: rest).getLast (by simp), a)])
      clear hne
      congr 1
      induction rest generalizing b with
      | nil => rfl
      | cons c cs ih =>
        change (b, c) :: List.zip (c :: cs) (cs ++ [a]) =
          (b, c) :: (linAdjPairs (c :: cs) ++ [((c :: cs).getLast (by simp), a)])
        congr 1
        exact ih c

private lemma linAdjPairs_append_singleton {β : Type*} :
    ∀ (L : List β) (hne : L ≠ []) (z : β),
      linAdjPairs (L ++ [z]) = linAdjPairs L ++ [(L.getLast hne, z)]
  | [], hne, _ => absurd rfl hne
  | [a], _, z => rfl
  | a :: b :: tl, _, z => by
    change (a, b) :: linAdjPairs ((b :: tl) ++ [z]) =
      (a, b) :: (linAdjPairs (b :: tl) ++ [((b :: tl).getLast (by simp), z)])
    rw [linAdjPairs_append_singleton (b :: tl) (by simp) z]

private lemma linAdjPairs_invRev {α : Type*} :
    ∀ (L : List (α × Bool)),
      linAdjPairs (FreeGroup.invRev L) =
        (linAdjPairs L).reverse.map (fun p => (invLet p.2, invLet p.1))
  | [] => rfl
  | [_] => rfl
  | a :: b :: tl => by
    have hNe : FreeGroup.invRev (b :: tl) ≠ [] := by
      intro h0
      have hl := congrArg List.length h0
      rw [FreeGroup.invRev_length] at hl
      simp at hl
    have hLast : (FreeGroup.invRev (b :: tl)).getLast hNe = invLet b := by
      have hOpt := getLast?_invRev (b :: tl)
      rw [List.getLast?_eq_some_getLast hNe] at hOpt
      exact Option.some.inj hOpt
    rw [invRev_cons, linAdjPairs_append_singleton _ hNe (invLet a), hLast,
      linAdjPairs_invRev (b :: tl)]
    simp [linAdjPairs]

/-- Undirected Whitehead edge predicate for a cyclic transition `p = (a, b)` (which connects
signed vertices `invLet a` and `b`). -/
def isWhiteheadPair {r : ℕ} (u v : Fin r × Bool)
    (p : (Fin r × Bool) × (Fin r × Bool)) : Bool :=
  (decide (invLet p.1 = u) && decide (p.2 = v)) ||
  (decide (invLet p.1 = v) && decide (p.2 = u))

private lemma isWhiteheadPair_rev {r : ℕ} (u v : Fin r × Bool)
    (p : (Fin r × Bool) × (Fin r × Bool)) :
    isWhiteheadPair u v (invLet p.2, invLet p.1) = isWhiteheadPair u v p := by
  rcases p with ⟨a, b⟩
  unfold isWhiteheadPair
  dsimp only
  rw [invLet_invLet]
  cases decide (b = u) <;> cases decide (invLet a = v) <;>
    cases decide (b = v) <;> cases decide (invLet a = u) <;> rfl

/-- Multiplicity of undirected Whitehead edge `{u, v}` contributed by a cyclically reduced word
`L : List (Fin r × Bool)`. -/
def whiteheadWordEdges {r : ℕ} (L : List (Fin r × Bool)) (u v : Fin r × Bool) : ℕ :=
  (cyclicAdjPairs L).countP (isWhiteheadPair u v)

lemma whiteheadWordEdges_of_isCyclicRot {r : ℕ} {L₁ L₂ : List (Fin r × Bool)}
    (h : IsCyclicRot L₁ L₂) (u v : Fin r × Bool) :
    whiteheadWordEdges L₁ u v = whiteheadWordEdges L₂ u v :=
  (isCyclicRot_cyclicAdjPairs_perm h).countP_eq _

lemma whiteheadWordEdges_invRev {r : ℕ} (L : List (Fin r × Bool)) (u v : Fin r × Bool) :
    whiteheadWordEdges (FreeGroup.invRev L) u v = whiteheadWordEdges L u v := by
  cases L with
  | nil => rfl
  | cons a tl =>
    have hLNe : a :: tl ≠ [] := List.cons_ne_nil a tl
    have hInvNe : FreeGroup.invRev (a :: tl) ≠ [] := by
      intro h0
      have hl := congrArg List.length h0
      rw [FreeGroup.invRev_length] at hl
      simp at hl
    unfold whiteheadWordEdges
    rw [cyclicAdjPairs_ne_nil (FreeGroup.invRev (a :: tl)) hInvNe,
      cyclicAdjPairs_ne_nil (a :: tl) hLNe]
    have hFirst : (FreeGroup.invRev (a :: tl)).head hInvNe =
        invLet ((a :: tl).getLast hLNe) := by
      have hOpt := head?_invRev (a :: tl)
      rw [List.head?_eq_some_head hInvNe, List.getLast?_eq_some_getLast hLNe] at hOpt
      exact Option.some.inj hOpt
    have hLast : (FreeGroup.invRev (a :: tl)).getLast hInvNe = invLet a := by
      have hOpt := getLast?_invRev (a :: tl)
      rw [List.getLast?_eq_some_getLast hInvNe] at hOpt
      exact Option.some.inj hOpt
    rw [hLast, hFirst, linAdjPairs_invRev (a :: tl)]
    rw [List.countP_append, List.countP_append, List.countP_map, List.countP_reverse]
    have hComp : (isWhiteheadPair u v ∘ fun p => (invLet p.2, invLet p.1)) =
        isWhiteheadPair u v := by
      funext p; exact isWhiteheadPair_rev u v p
    rw [hComp]
    have hWrap : isWhiteheadPair u v (invLet a, invLet ((a :: tl).getLast hLNe)) =
        isWhiteheadPair u v ((a :: tl).getLast hLNe, (a :: tl).head hLNe) :=
      isWhiteheadPair_rev u v ((a :: tl).getLast hLNe, a)
    simp [List.countP_singleton, hWrap, Nat.add_comm]

/-- **Rank-`r` Whitehead Multigraph Edge Multiplicity** of a balanced presentation
`P : BalancedPresentation r` between signed-generator vertices `u v : Fin r × Bool`. -/
def whiteheadPresentationEdges {r : ℕ} (P : BalancedPresentation r)
    (u v : Fin r × Bool) : ℕ :=
  ∑ i : Fin r, whiteheadWordEdges (cycCore (P i).toWord) u v

/-- **Whitehead Multigraph Invariance Under `AC1` (`ACStep.invert`)**. -/
theorem whiteheadPresentationEdges_invert {r : ℕ} (P : BalancedPresentation r)
    (i : Fin r) (u v : Fin r × Bool) :
    whiteheadPresentationEdges (updateRelator P i (P i)⁻¹) u v =
      whiteheadPresentationEdges P u v := by
  unfold whiteheadPresentationEdges
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hji : j = i
  · subst hji
    rw [updateRelator_same, cycCore_toWord_inv, whiteheadWordEdges_invRev]
  · rw [updateRelator_other _ _ hji]

/-- **Whitehead Multigraph Invariance Under Arbitrary Slot Conjugation (including `AC3`)**. -/
theorem whiteheadPresentationEdges_conj {r : ℕ} (P : BalancedPresentation r)
    (i : Fin r) (z : FreeGroup (Fin r)) (u v : Fin r × Bool) :
    whiteheadPresentationEdges (updateRelator P i (z * P i * z⁻¹)) u v =
      whiteheadPresentationEdges P u v := by
  unfold whiteheadPresentationEdges
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hji : j = i
  · subst hji
    rw [updateRelator_same]
    exact (whiteheadWordEdges_of_isCyclicRot (isCyclicRot_cycCore_conj z (P j)) u v).symm
  · rw [updateRelator_other _ _ hji]

/-- **Whitehead Multigraph Invariance Under `AC3` (`ACStep.conjGen`)**. -/
theorem whiteheadPresentationEdges_conjGen {r : ℕ} (P : BalancedPresentation r)
    (i k : Fin r) (sgn : Bool) (u v : Fin r × Bool) :
    whiteheadPresentationEdges
        (updateRelator P i (signedGen k sgn * P i * (signedGen k sgn)⁻¹)) u v =
      whiteheadPresentationEdges P u v :=
  whiteheadPresentationEdges_conj P i (signedGen k sgn) u v

/-- **Whitehead Multigraph Invariance Under Relator-Slot Permutations**. -/
theorem whiteheadPresentationEdges_perm {r : ℕ} (P : BalancedPresentation r)
    (σ : Equiv.Perm (Fin r)) (u v : Fin r × Bool) :
    whiteheadPresentationEdges (fun i => P (σ i)) u v =
      whiteheadPresentationEdges P u v := by
  unfold whiteheadPresentationEdges
  exact Equiv.sum_comp σ (fun i => whiteheadWordEdges (cycCore (P i).toWord) u v)

/-- **Complete-`K₄` (Cut-Vertex-Free) Whitehead Graph of `X2 = T(1, 2; 3, 1)` in Rank 2**:
Every off-diagonal pair of signed generators `u ≠ v` in `Fin 2 × Bool` has Whitehead edge
multiplicity `≥ 2` in `X2`. In particular, `WG(X2)` is a complete `K₄` clique with zero cut
vertices. -/
theorem whitehead_completeK4_length14CensusX2 (u v : Fin 2 × Bool) (huv : u ≠ v) :
    2 ≤ whiteheadPresentationEdges length14CensusX2 u v := by
  revert u v
  decide

/-- **Complete-`K₄` (Cut-Vertex-Free) Whitehead Graph of `AK(3)` (`13_1`) in Rank 2**:
Every off-diagonal pair `u ≠ v` in `Fin 2 × Bool` has Whitehead edge multiplicity `≥ 2` in
`akbulutKirby 3`. -/
theorem whitehead_completeK4_akbulutKirby_three (u v : Fin 2 × Bool) (huv : u ≠ v) :
    2 ≤ whiteheadPresentationEdges (akbulutKirby 3) u v := by
  revert u v
  decide

/-- **Complete-`K₄` Whitehead Graphs Across the Length-14 Frontier (`14_1`, `14_2`, `X1`)**:
`14_1` and `14_2` have multiplicity `≥ 2` on all 6 edges of `K₄`, and `X1` has multiplicity `≥ 1`
on all 6 edges of `K₄`. -/
theorem whitehead_completeK4_length14_frontier (u v : Fin 2 × Bool) (huv : u ≠ v) :
    2 ≤ whiteheadPresentationEdges (millerSchuppP2 2) u v ∧
    2 ≤ whiteheadPresentationEdges (solitarBurnsMacedonska 2 2) u v ∧
    1 ≤ whiteheadPresentationEdges length14CensusX1 u v := by
  revert u v
  decide

/-- By contrast, `trivialPresentation 2 = ![x, y]` has disconnected Whitehead graph (`0` edges
between `{x, x⁻¹}` and `{y, y⁻¹}`). -/
theorem whitehead_trivialPresentation_two_disconnected (b₁ b₂ : Bool) :
    whiteheadPresentationEdges (trivialPresentation 2) (0, b₁) (1, b₂) = 0 := by
  revert b₁ b₂
  decide

private lemma toWord_embedStabilize_ne_last {r : ℕ} (w : FreeGroup (Fin r)) :
    ∀ p ∈ (embedStabilize r w).toWord, p.1 ≠ Fin.last r := by
  induction w using FreeGroup.induction_on with
  | one =>
    intro p hp; simp at hp
  | of i =>
    intro p hp
    have hEq : embedStabilize r (FreeGroup.of i) = FreeGroup.of i.castSucc := by
      simp [embedStabilize]
    rw [hEq, FreeGroup.toWord_of, List.mem_singleton] at hp
    subst hp
    exact Fin.castSucc_ne_last i
  | inv_of i ih =>
    intro p hp
    rw [map_inv, FreeGroup.toWord_inv] at hp
    have hMem : invLet p ∈ (embedStabilize r (FreeGroup.of i)).toWord := by
      have : p ∈ (embedStabilize r (FreeGroup.of i)).toWord.reverse.map invLet := by
        simpa [FreeGroup.invRev, invLet] using hp
      rcases List.mem_map.mp this with ⟨q, hq, hEq⟩
      rw [← hEq, invLet_invLet]
      exact List.mem_reverse.mp hq
    exact ih (invLet p) hMem
  | mul x y ihx ihy =>
    intro p hp
    rw [map_mul] at hp
    have hSub := (FreeGroup.toWord_mul_sublist (embedStabilize r x) (embedStabilize r y)).subset hp
    rcases List.mem_append.mp hSub with hx | hy
    · exact ihx p hx
    · exact ihy p hy

private lemma mem_zip_fst {β : Type*} :
    ∀ {xs ys : List β} {p : β × β}, p ∈ List.zip xs ys → p.1 ∈ xs
  | [], _, _, hp => by simp at hp
  | _ :: _, [], _, hp => by simp at hp
  | _ :: _, _ :: _, _, hp => by
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | htl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_zip_fst htl)

private lemma mem_zip_snd {β : Type*} :
    ∀ {xs ys : List β} {p : β × β}, p ∈ List.zip xs ys → p.2 ∈ ys
  | [], _, _, hp => by simp at hp
  | _ :: _, [], _, hp => by simp at hp
  | _ :: _, _ :: _, _, hp => by
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | htl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_zip_snd htl)

private lemma mem_cyclicAdjPairs_fst {β : Type*} {L : List β} {p : β × β}
    (hp : p ∈ cyclicAdjPairs L) : p.1 ∈ L := by
  cases L with
  | nil => simp [cyclicAdjPairs] at hp
  | cons a tl => exact mem_zip_fst hp

private lemma mem_cyclicAdjPairs_snd {β : Type*} {L : List β} {p : β × β}
    (hp : p ∈ cyclicAdjPairs L) : p.2 ∈ L := by
  cases L with
  | nil => simp [cyclicAdjPairs] at hp
  | cons a tl =>
    have h := mem_zip_snd hp
    rcases List.mem_append.mp h with h1 | h2
    · exact List.mem_cons_of_mem a h1
    · simp only [List.mem_singleton] at h2; rw [h2]; exact List.mem_cons_self

/-- **Universal Disconnection of the Whitehead Graph Upon 1-Stabilization (`∀ r, ∀ P`)**:
For **every** rank-`r` presentation `P : BalancedPresentation r` (including `X2`, `AK(n)`, `14_1`,
`14_2`, and `X1` at `r = 2`), a single stabilization `stabilizePresentation P` in
`BalancedPresentation (r + 1)` has **`0` Whitehead edges** between the stabilizing signed vertices
`{(Fin.last r, true), (Fin.last r, false)}` and all original signed vertices `{(i.castSucc, b)}`.
Thus 1-stabilization universally destroys Whitehead 2-vertex-connectivity and disconnects the
Whitehead graph. -/
theorem whiteheadPresentationEdges_stabilizePresentation_cross {r : ℕ}
    (P : BalancedPresentation r) (i : Fin r) (b₁ b₂ : Bool) :
    whiteheadPresentationEdges (stabilizePresentation P) (Fin.last r, b₁) (i.castSucc, b₂) = 0 := by
  unfold whiteheadPresentationEdges
  rw [Fin.sum_univ_castSucc]
  have hCast : ∀ j : Fin r,
      whiteheadWordEdges (cycCore (stabilizePresentation P j.castSucc).toWord)
        (Fin.last r, b₁) (i.castSucc, b₂) = 0 := by
    intro j
    have hSlot : stabilizePresentation P j.castSucc = embedStabilize r (P j) := by
      simp [stabilizePresentation]
    rw [hSlot]
    unfold whiteheadWordEdges
    rw [List.countP_eq_zero]
    intro p hp
    have hp1 : p.1 ∈ cycCore (embedStabilize r (P j)).toWord := mem_cyclicAdjPairs_fst hp
    have hp2 : p.2 ∈ cycCore (embedStabilize r (P j)).toWord := mem_cyclicAdjPairs_snd hp
    have hNe1 : p.1.1 ≠ Fin.last r :=
      toWord_embedStabilize_ne_last (P j) p.1 ((cycCore_sublist _).subset hp1)
    have hNe2 : p.2.1 ≠ Fin.last r :=
      toWord_embedStabilize_ne_last (P j) p.2 ((cycCore_sublist _).subset hp2)
    unfold isWhiteheadPair
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · simp only [decide_eq_true_eq] at h1
      exact hNe1 (congrArg Prod.fst h1)
    · simp only [decide_eq_true_eq] at h2
      exact hNe2 (congrArg Prod.fst h2)
  have hLast :
      whiteheadWordEdges (cycCore (stabilizePresentation P (Fin.last r)).toWord)
        (Fin.last r, b₁) (i.castSucc, b₂) = 0 := by
    have hSlot : stabilizePresentation P (Fin.last r) = FreeGroup.of (Fin.last r) := by
      simp [stabilizePresentation]
    rw [hSlot, FreeGroup.toWord_of]
    have hCore : cycCore [(Fin.last r, true)] = [(Fin.last r, true)] := by
      simp [cycCore, cycReduce, stripOnce]
    rw [hCore]
    unfold whiteheadWordEdges cyclicAdjPairs
    rw [List.countP_eq_zero]
    intro p hp
    have hpEq : p = ((Fin.last r, true), (Fin.last r, true)) := by
      simpa using hp
    subst hpEq
    unfold isWhiteheadPair
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · simp only [decide_eq_true_eq] at h2
      exact (Fin.castSucc_ne_last i) (congrArg Prod.fst h2).symm
    · simp only [decide_eq_true_eq] at h1
      exact (Fin.castSucc_ne_last i) (congrArg Prod.fst h1).symm
  rw [Finset.sum_eq_zero (fun j _ => hCast j), hLast]

/-! ### Section 4: Unrestricted Cyclic-AC Shell Dichotomy & Pure-Kernel Closed-Valley Peak Theorems -/

/-- **Unrestricted Free-Group Shell Dichotomy Lemma**:
For any non-empty cyclically reduced words `u v : List (α × Bool)` and **any** free-group
conjugator `z : FreeGroup α`, let `W = FreeGroup.mk u * (z * FreeGroup.mk v * z⁻¹)`.
Then **either**:
1. `cycCore W.toWord` is a cyclic rotation of `cycCore (FreeGroup.mk u' * FreeGroup.mk v').toWord`
   for some cyclic rotations `u'` of `u` and `v'` of `v` (an ordinary cyclic-AC neighbor), **or**
2. `(cycCore W.toWord).length ≥ u.length + v.length + 2` (an uncancelled outer shell). -/
theorem shell_dichotomy_word {α : Type*} [DecidableEq α]
    {u v : List (α × Bool)}
    (hu : IsCyclicallyReduced u) (huNe : u ≠ [])
    (hv : IsCyclicallyReduced v) (hvNe : v ≠ [])
    (z : FreeGroup α) :
    (∃ u' v' : List (α × Bool),
      IsCyclicRot u u' ∧ IsCyclicRot v v' ∧
      IsCyclicRot (cycCore (FreeGroup.mk u' * FreeGroup.mk v').toWord)
        (cycCore (FreeGroup.mk u * (z * FreeGroup.mk v * z⁻¹)).toWord)) ∨
    u.length + v.length + 2 ≤
      (cycCore (FreeGroup.mk u * (z * FreeGroup.mk v * z⁻¹)).toWord).length := by
  have hStrong : ∀ (n : ℕ) (U V : List (α × Bool)) (g : FreeGroup α),
      g.toWord.length ≤ n →
      IsCyclicallyReduced U → U ≠ [] →
      IsCyclicallyReduced V → V ≠ [] →
      (∃ u' v' : List (α × Bool),
        IsCyclicRot U u' ∧ IsCyclicRot V v' ∧
        IsCyclicRot (cycCore (FreeGroup.mk u' * FreeGroup.mk v').toWord)
          (cycCore (FreeGroup.mk U * (g * FreeGroup.mk V * g⁻¹)).toWord)) ∨
      U.length + V.length + 2 ≤
        (cycCore (FreeGroup.mk U * (g * FreeGroup.mk V * g⁻¹)).toWord).length := by
    intro n
    induction n with
    | zero =>
      intro U V g hle _ _ _ _
      have hg1 : g = 1 :=
        FreeGroup.toWord_eq_nil_iff.mp
          (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle))
      subst hg1
      left
      refine ⟨U, V, isCyclicRot_refl U, isCyclicRot_refl V, ?_⟩
      simp [isCyclicRot_refl]
    | succ m ih =>
      intro U V g hle hU hUNe hV hVNe
      by_cases hgNil : g.toWord = []
      · have hg1 : g = 1 := FreeGroup.toWord_eq_nil_iff.mp hgNil
        subst hg1
        left
        refine ⟨U, V, isCyclicRot_refl U, isCyclicRot_refl V, ?_⟩
        simp [isCyclicRot_refl]
      · -- Step 1: inspect last letter b of g.toWord against V
        let b := g.toWord.getLast hgNil
        let sInit := g.toWord.dropLast
        have hSplitEnd : g.toWord = sInit ++ [b] :=
          (List.dropLast_append_getLast hgNil).symm
        have hsInitRed : FreeGroup.IsReduced sInit := by
          have hRedG := FreeGroup.isReduced_toWord (x := g)
          rw [hSplitEnd] at hRedG
          simpa [List.take_left] using isReduced_take hRedG sInit.length
        have hgEnd : g = FreeGroup.mk sInit * FreeGroup.mk [b] := by
          conv_lhs => rw [← FreeGroup.mk_toWord (x := g), hSplitEnd]
          rw [FreeGroup.mul_mk]
        rcases single_conj_cycReduced b hV hVNe with
          ⟨V₁, hRotV₁, hV₁, hV₁Ne, hConjV₁⟩ | ⟨hVBndL, hVBndR⟩
        · let gInit := FreeGroup.mk sInit
          have hgInitLen : gInit.toWord.length ≤ m := by
            rw [toWord_mk_of_isReduced hsInitRed]
            have hl := congrArg List.length hSplitEnd
            simp only [List.length_append, List.length_singleton] at hl
            omega
          have hEqExpr : FreeGroup.mk U * (g * FreeGroup.mk V * g⁻¹) =
              FreeGroup.mk U * (gInit * FreeGroup.mk V₁ * gInit⁻¹) := by
            calc
              FreeGroup.mk U * (g * FreeGroup.mk V * g⁻¹)
                  = FreeGroup.mk U *
                      (gInit * (FreeGroup.mk [b] * FreeGroup.mk V * (FreeGroup.mk [b])⁻¹) *
                        gInit⁻¹) := by dsimp only [gInit]; rw [hgEnd]; group
              _ = FreeGroup.mk U * (gInit * FreeGroup.mk V₁ * gInit⁻¹) := by rw [hConjV₁]
          rw [hEqExpr]
          rcases ih U V₁ gInit hgInitLen hU hUNe hV₁ hV₁Ne with
            ⟨u', v', hRu, hRv, hRc⟩ | hGe
          · exact Or.inl ⟨u', v', hRu, isCyclicRot_trans hRotV₁ hRv, hRc⟩
          · rw [← isCyclicRot_length hRotV₁] at hGe
            exact Or.inr hGe
        · -- Now g.toWord ++ V ++ invRev g.toWord is freely reduced!
          -- Step 2: inspect first letter a of g.toWord against U
          rcases List.exists_cons_of_ne_nil hgNil with ⟨a, sTail, hSplitStart⟩
          have hsTailRed : FreeGroup.IsReduced sTail := by
            have hRedG := FreeGroup.isReduced_toWord (x := g)
            rw [hSplitStart] at hRedG
            exact isReduced_tail hRedG
          have hgStart : g = FreeGroup.mk [a] * FreeGroup.mk sTail := by
            conv_lhs => rw [← FreeGroup.mk_toWord (x := g), hSplitStart]
            change FreeGroup.mk ([a] ++ sTail) = FreeGroup.mk [a] * FreeGroup.mk sTail
            rw [← FreeGroup.mul_mk]
          rcases single_conj_cycReduced (invLet a) hU hUNe with
            ⟨U₁, hRotU₁, hU₁, hU₁Ne, hConjU₁⟩ | ⟨hUBndL, hUBndR⟩
          · let gTail := FreeGroup.mk sTail
            have hgTailLen : gTail.toWord.length ≤ m := by
              rw [toWord_mk_of_isReduced hsTailRed]
              have hl := congrArg List.length hSplitStart
              simp only [List.length_cons] at hl
              omega
            let cA := FreeGroup.mk [invLet a]
            have hcAInv : cA⁻¹ = FreeGroup.mk [a] := by
              dsimp only [cA]
              rw [FreeGroup.inv_mk]
              change FreeGroup.mk [invLet (invLet a)] = FreeGroup.mk [a]
              rw [invLet_invLet]
            have hConjExpr :
                cA * (FreeGroup.mk U * (g * FreeGroup.mk V * g⁻¹)) * cA⁻¹ =
                  FreeGroup.mk U₁ * (gTail * FreeGroup.mk V * gTail⁻¹) := by
              calc
                cA * (FreeGroup.mk U * (g * FreeGroup.mk V * g⁻¹)) * cA⁻¹
                    = (cA * FreeGroup.mk U * cA⁻¹) *
                        ((cA * FreeGroup.mk [a]) * gTail * FreeGroup.mk V * gTail⁻¹ *
                          (cA * FreeGroup.mk [a])⁻¹) := by
                      dsimp only [gTail]; rw [hgStart]; group
                _ = FreeGroup.mk U₁ * (gTail * FreeGroup.mk V * gTail⁻¹) := by
                      have hCancel : cA * FreeGroup.mk [a] = 1 := by
                        rw [← hcAInv, mul_inv_cancel]
                      rw [hConjU₁, hCancel]
                      group
            have hRotCore :
                IsCyclicRot
                  (cycCore (FreeGroup.mk U * (g * FreeGroup.mk V * g⁻¹)).toWord)
                  (cycCore (FreeGroup.mk U₁ * (gTail * FreeGroup.mk V * gTail⁻¹)).toWord) := by
              rw [← hConjExpr]
              exact isCyclicRot_cycCore_conj cA _
            rcases ih U₁ V gTail hgTailLen hU₁ hU₁Ne hV hVNe with
              ⟨u', v', hRu, hRv, hRc⟩ | hGe
            · exact Or.inl ⟨u', v', isCyclicRot_trans hRotU₁ hRu, hRv,
                isCyclicRot_trans hRc (isCyclicRot_symm hRotCore)⟩
            · right
              rw [← isCyclicRot_length hRotU₁] at hGe
              rw [isCyclicRot_length hRotCore]
              exact hGe
          · -- Uncancelled outer shell: L = U ++ g.toWord ++ V ++ invRev g.toWord is cyclically reduced!
            right
            let L := U ++ (g.toWord ++ V ++ FreeGroup.invRev g.toWord)
            have hRedShell :
                FreeGroup.IsReduced (g.toWord ++ V ++ FreeGroup.invRev g.toWord) := by
              have hRedGV : FreeGroup.IsReduced (g.toWord ++ V) := by
                refine isReduced_append_of_boundary
                  (FreeGroup.isReduced_toWord (x := g)) hV.1 ?_
                intro x hx y hy
                rw [hSplitEnd, List.getLast?_concat, Option.mem_def, Option.some.injEq] at hx
                subst hx
                exact hVBndL y hy
              refine isReduced_append_of_boundary hRedGV
                (isReduced_invRev (FreeGroup.isReduced_toWord (x := g))) ?_
              intro x hx y hy
              rw [List.getLast?_append_of_ne_nil _ hVNe] at hx
              rw [head?_invRev, hSplitEnd, List.getLast?_concat] at hy
              simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hy
              subst hy
              exact hVBndR x hx
            have hRedL : FreeGroup.IsReduced L := by
              refine isReduced_append_of_boundary hU.1 hRedShell ?_
              intro x hx y hy
              have hShellNe : g.toWord ++ V ≠ [] := fun h0 =>
                hgNil (List.append_eq_nil_iff.mp h0).1
              rw [List.head?_append_of_ne_nil _ hShellNe,
                List.head?_append_of_ne_nil _ hgNil, hSplitStart] at hy
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
              subst hy
              intro hEq
              apply hUBndR x hx
              rw [hEq, invLet_invLet]
            have hCycL : ∀ x ∈ L.head?, ∀ y ∈ L.getLast?, y ≠ invLet x := by
              intro x hx y hy
              dsimp only [L] at hx hy
              rw [List.head?_append_of_ne_nil _ hUNe] at hx
              have hInvNe : FreeGroup.invRev g.toWord ≠ [] := by
                intro h0
                have hl := congrArg List.length h0
                rw [FreeGroup.invRev_length] at hl
                exact hgNil (List.eq_nil_of_length_eq_zero hl)
              have hRNe : g.toWord ++ V ++ FreeGroup.invRev g.toWord ≠ [] := by
                intro h0
                exact hInvNe (List.append_eq_nil_iff.mp h0).2
              rw [List.getLast?_append_of_ne_nil _ hRNe,
                List.getLast?_append_of_ne_nil _ hInvNe, getLast?_invRev, hSplitStart] at hy
              simp only [List.head?_cons, Option.map_some, Option.mem_def,
                Option.some.injEq] at hy
              subst hy
              intro hEq
              apply hUBndL x hx
              have hInvEq := congrArg invLet hEq
              simpa using hInvEq.symm
            have hMkL : FreeGroup.mk U * (g * FreeGroup.mk V * g⁻¹) = FreeGroup.mk L := by
              dsimp only [L]
              rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk,
                ← FreeGroup.inv_mk, FreeGroup.mk_toWord]
            rw [hMkL, toWord_mk_of_isReduced hRedL]
            unfold cycCore
            rw [cycReduce_eq_self hCycL]
            have hgPos : 1 ≤ g.toWord.length := by
              rw [hSplitStart]; simp
            dsimp only [L]
            simp only [List.length_append, FreeGroup.invRev_length]
            omega
  exact hStrong z.toWord.length u v z le_rfl hu huNe hv hvNe

/-- Cyclic total length of `P : BalancedPresentation r`: sum of lengths of `cycCore (P i).toWord`. -/
def cycTotalLen {r : ℕ} (P : BalancedPresentation r) : ℕ :=
  ∑ i : Fin r, (cycCore (P i).toWord).length

/-- Raw freely reduced total length of `P : BalancedPresentation r`. -/
def rawTotalLen {r : ℕ} (P : BalancedPresentation r) : ℕ :=
  ∑ i : Fin r, (P i).toWord.length

lemma cycTotalLen_le_rawTotalLen {r : ℕ} (P : BalancedPresentation r) :
    cycTotalLen P ≤ rawTotalLen P :=
  Finset.sum_le_sum fun i _ => cycCore_length_le (P i).toWord

lemma cycTotalLen_two (P : BalancedPresentation 2) :
    cycTotalLen P = (cycCore (P 0).toWord).length + (cycCore (P 1).toWord).length := by
  simp [cycTotalLen, Fin.sum_univ_two]

/-- `ACEquivBoundedCyclic cap P Q`: `P` and `Q` are connected by an unrestricted sequence of
elementary `ACStep` moves in `FreeGroup (Fin r)` (allowing arbitrary unbounded raw conjugations)
such that every intermediate presentation `R` (including `P` and `Q`) satisfies
`cycTotalLen R ≤ cap`. -/
inductive ACEquivBoundedCyclic {r : ℕ} (cap : ℕ) :
    BalancedPresentation r → BalancedPresentation r → Prop
  | refl (P : BalancedPresentation r) (hP : cycTotalLen P ≤ cap) :
      ACEquivBoundedCyclic cap P P
  | step {P Q R : BalancedPresentation r}
      (hP : cycTotalLen P ≤ cap)
      (hs : ACStep P Q)
      (hQR : ACEquivBoundedCyclic cap Q R) :
      ACEquivBoundedCyclic cap P R

/-- `ACEquivBoundedRaw cap P Q`: `P` and `Q` are connected by elementary `ACStep` moves in
`FreeGroup (Fin r)` such that every intermediate presentation `R` satisfies `rawTotalLen R ≤ cap`. -/
inductive ACEquivBoundedRaw {r : ℕ} (cap : ℕ) :
    BalancedPresentation r → BalancedPresentation r → Prop
  | refl (P : BalancedPresentation r) (hP : rawTotalLen P ≤ cap) :
      ACEquivBoundedRaw cap P P
  | step {P Q R : BalancedPresentation r}
      (hP : rawTotalLen P ≤ cap)
      (hs : ACStep P Q)
      (hQR : ACEquivBoundedRaw cap Q R) :
      ACEquivBoundedRaw cap P R

lemma acEquiv_of_acEquivBoundedCyclic {r : ℕ} {cap : ℕ} {P Q : BalancedPresentation r}
    (h : ACEquivBoundedCyclic cap P Q) : ACEquiv P Q := by
  induction h with
  | refl P _ => exact ACEquiv.refl P
  | step _ hs _ ih => exact ACEquiv.step hs ih

lemma acEquivBoundedCyclic_of_acEquivBoundedRaw {r : ℕ} {cap : ℕ}
    {P Q : BalancedPresentation r} (h : ACEquivBoundedRaw cap P Q) :
    ACEquivBoundedCyclic cap P Q := by
  induction h with
  | refl P hP =>
    exact ACEquivBoundedCyclic.refl P ((cycTotalLen_le_rawTotalLen P).trans hP)
  | step hP hs _ ih =>
    exact ACEquivBoundedCyclic.step ((cycTotalLen_le_rawTotalLen _).trans hP) hs ih

lemma acEquivBoundedCyclic_target_le {r : ℕ} {cap : ℕ} {P Q : BalancedPresentation r}
    (h : ACEquivBoundedCyclic cap P Q) : cycTotalLen Q ≤ cap := by
  induction h with
  | refl _ hP => exact hP
  | step _ _ _ ih => exact ih

/-! #### Pure-`Bool` (`WordTwo`) Bijection and Fast Closed-Valley / Atomic-Peak Verifiers -/

/-- Convert a `Fin 2 × Bool` signed generator letter into pure `Bool × Bool` (`LetterTwo`). -/
def toLetTwo (x : Fin 2 × Bool) : LetterTwo :=
  (match x.1 with | ⟨0, _⟩ => false | _ => true, x.2)

/-- Convert a `LetterTwo` (`Bool × Bool`) back to `Fin 2 × Bool`. -/
def ofLetTwo (x : LetterTwo) : Fin 2 × Bool :=
  (genIdx x.1, x.2)

@[simp]
lemma toLetTwo_ofLetTwo (x : LetterTwo) : toLetTwo (ofLetTwo x) = x := by
  rcases x with ⟨b, s⟩
  cases b <;> rfl

@[simp]
lemma ofLetTwo_toLetTwo (y : Fin 2 × Bool) : ofLetTwo (toLetTwo y) = y := by
  rcases y with ⟨i, s⟩
  fin_cases i <;> rfl

/-- Letter inversion on `LetterTwo`. -/
def invLetTwo (a : LetterTwo) : LetterTwo :=
  (a.1, !a.2)

@[simp]
lemma toLetTwo_invLet (y : Fin 2 × Bool) : toLetTwo (invLet y) = invLetTwo (toLetTwo y) := by
  rcases y with ⟨i, s⟩
  fin_cases i <;> rfl

@[simp]
lemma ofLetTwo_invLetTwo (x : LetterTwo) : ofLetTwo (invLetTwo x) = invLet (ofLetTwo x) := by
  rcases x with ⟨b, s⟩
  cases b <;> rfl

lemma isInverseLetter_iff_invLetTwo (a b : LetterTwo) :
    isInverseLetter a b = true ↔ b = invLetTwo a := by
  rcases a with ⟨ga, sa⟩
  rcases b with ⟨gb, sb⟩
  cases ga <;> cases sa <;> cases gb <;> cases sb <;> decide

lemma map_toLetTwo_reduce :
    ∀ L : List (Fin 2 × Bool), (FreeGroup.reduce L).map toLetTwo = wordReduce (L.map toLetTwo)
  | [] => rfl
  | hd :: tl => by
    rw [reduce_cons_def, List.map_cons, wordReduce, ← map_toLetTwo_reduce tl]
    generalize FreeGroup.reduce tl = r
    cases r with
    | nil => rfl
    | cons hd2 tl2 =>
      rcases hd with ⟨i1, s1⟩
      rcases hd2 with ⟨i2, s2⟩
      fin_cases i1 <;> fin_cases i2 <;> cases s1 <;> cases s2 <;> rfl

private lemma invWordAux_eq_rev_map :
    ∀ (L acc : WordTwo), invWordAux L acc = (L.reverse.map invLetTwo) ++ acc
  | [], acc => rfl
  | (g, s) :: tl, acc => by
    rw [invWordAux, invWordAux_eq_rev_map tl ((g, !s) :: acc)]
    simp [invLetTwo, List.append_assoc]

lemma invWord_eq_rev_map (L : WordTwo) :
    invWord L = L.reverse.map invLetTwo := by
  rw [invWord, invWordAux_eq_rev_map, List.append_nil]

lemma map_toLetTwo_invRev (L : List (Fin 2 × Bool)) :
    (FreeGroup.invRev L).map toLetTwo = invWord (L.map toLetTwo) := by
  rw [invWord_eq_rev_map]
  induction L with
  | nil => rfl
  | cons a tl ih =>
    rw [invRev_cons, List.map_append, ih]
    simp [invLetTwo, toLetTwo_invLet]

lemma evalWord_eq_mk_map (L : WordTwo) :
    evalWord L = FreeGroup.mk (L.map ofLetTwo) := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    rcases a with ⟨g, s⟩
    rw [evalWord, ih]
    have hGen : signedGen (genIdx g) s = FreeGroup.mk [ofLetTwo (g, s)] := by
      cases g <;> cases s <;> rfl
    rw [hGen, FreeGroup.mul_mk]
    rfl

lemma toWord_evalWord_map (L : WordTwo) :
    (evalWord L).toWord.map toLetTwo = wordReduce L := by
  rw [evalWord_eq_mk_map, FreeGroup.toWord_mk, map_toLetTwo_reduce]
  have hId : (L.map ofLetTwo).map toLetTwo = L := by
    induction L with
    | nil => rfl
    | cons a tl ih => simp [ih]
  rw [hId]

/-- Early-exit outer cyclic reduction on `WordTwo`. -/
def cycReduceTwo : ℕ → WordTwo → WordTwo
  | 0, L => L
  | _ + 1, [] => []
  | _ + 1, [a] => [a]
  | n + 1, a :: b :: tl =>
    match (b :: tl).getLast? with
    | some c =>
      match isInverseLetter a c with
      | true => cycReduceTwo n (b :: tl).dropLast
      | false => a :: b :: tl
    | none => a :: b :: tl

/-- Canonical cyclically reduced core on `WordTwo`. -/
def cycCoreTwo (L : WordTwo) : WordTwo :=
  cycReduceTwo L.length L

private lemma dropLast_map_eq {α β : Type*} (f : α → β) :
    ∀ (xs : List α), (xs.map f).dropLast = xs.dropLast.map f
  | [] => rfl
  | [_] => rfl
  | a :: b :: tl => by
    change f a :: ((b :: tl).map f).dropLast = f a :: ((b :: tl).dropLast.map f)
    rw [dropLast_map_eq f (b :: tl)]

lemma map_toLetTwo_cycReduce :
    ∀ (n : ℕ) (L : List (Fin 2 × Bool)),
      (cycReduce n L).map toLetTwo = cycReduceTwo n (L.map toLetTwo)
  | 0, _ => rfl
  | n + 1, [] => by
    have hNil : ∀ k : ℕ, cycReduce k ([] : List (Fin 2 × Bool)) = [] := fun k => by
      induction k with
      | zero => rfl
      | succ _ ih => simp [cycReduce, stripOnce, ih]
    rw [hNil (n + 1)]
    rfl
  | n + 1, [a] => by
    have h : ∀ x ∈ ([a] : List (Fin 2 × Bool)).head?, ∀ y ∈ ([a] : List (Fin 2 × Bool)).getLast?,
        y ≠ invLet x := (isCyclicallyReduced_singleton a).2
    rw [cycReduce_eq_self h (n + 1)]
    rfl
  | n + 1, a :: b :: tl => by
    have hNe : b :: tl ≠ [] := List.cons_ne_nil b tl
    let c := (b :: tl).getLast hNe
    have hLast1 : (b :: tl).getLast? = some c := List.getLast?_eq_some_getLast hNe
    have hLast2 : (toLetTwo b :: tl.map toLetTwo).getLast? = some (toLetTwo c) := by
      change ((b :: tl).map toLetTwo).getLast? = some (toLetTwo c)
      rw [List.getLast?_map, hLast1]
      rfl
    by_cases hInv : c = invLet a
    · have hStrip : stripOnce (a :: b :: tl) = (b :: tl).dropLast := by
        dsimp only [stripOnce]
        rw [hLast1]
        simp [hInv]
      have hInvTwo : isInverseLetter (toLetTwo a) (toLetTwo c) = true := by
        rw [isInverseLetter_iff_invLetTwo, hInv, toLetTwo_invLet]
      have hDropMap : (toLetTwo b :: tl.map toLetTwo).dropLast =
          ((b :: tl).dropLast).map toLetTwo :=
        dropLast_map_eq toLetTwo (b :: tl)
      rw [cycReduce, hStrip, map_toLetTwo_cycReduce n]
      simp only [List.map_cons, cycReduceTwo, hLast2, hInvTwo, hDropMap]
    · have hNoCancel : ∀ x ∈ (a :: b :: tl).head?, ∀ y ∈ (a :: b :: tl).getLast?,
          y ≠ invLet x := by
        intro x hx y hy
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
        rw [List.getLast?_cons_cons, hLast1, Option.mem_def, Option.some.injEq] at hy
        subst hx; subst hy
        exact hInv
      have hInvTwoF : isInverseLetter (toLetTwo a) (toLetTwo c) = false := by
        cases hB : isInverseLetter (toLetTwo a) (toLetTwo c)
        · rfl
        · exfalso
          have hEq2 := (isInverseLetter_iff_invLetTwo _ _).mp hB
          have := congrArg ofLetTwo hEq2
          simp at this
          exact hInv this
      rw [cycReduce_eq_self hNoCancel (n + 1)]
      simp only [List.map_cons, cycReduceTwo, hLast2, hInvTwoF]

lemma map_toLetTwo_cycCore (L : List (Fin 2 × Bool)) :
    (cycCore L).map toLetTwo = cycCoreTwo (L.map toLetTwo) := by
  unfold cycCore cycCoreTwo
  rw [List.length_map]
  exact map_toLetTwo_cycReduce L.length L

/-! #### Soundness of Atomic Cyclic-Peak Replay (`replayAtomicCyclic`) -/

private lemma acStep_applyAtomicMove (p : WordPair) (m : AtomicMove) :
    ACStep (evalPair p) (evalPair (applyAtomicMove p m)) := by
  cases m with
  | invFirst =>
    have hs := ACStep.invert (evalPair p) 0
    have hEq : updateRelator (evalPair p) 0 (evalPair p 0)⁻¹ =
        evalPair (applyAtomicMove p .invFirst) := by
      funext i; fin_cases i
      · simp [evalPair, applyAtomicMove, evalWord_invWord]
      · rfl
    rwa [hEq] at hs
  | invSecond =>
    have hs := ACStep.invert (evalPair p) 1
    have hEq : updateRelator (evalPair p) 1 (evalPair p 1)⁻¹ =
        evalPair (applyAtomicMove p .invSecond) := by
      funext i; fin_cases i
      · rfl
      · simp [evalPair, applyAtomicMove, evalWord_invWord]
    rwa [hEq] at hs
  | conjFirstGen g =>
    rcases g with ⟨gb, sb⟩
    have hs := ACStep.conjGen (evalPair p) 0 (genIdx gb) sb
    have hEq :
        updateRelator (evalPair p) 0
          (signedGen (genIdx gb) sb * evalPair p 0 * (signedGen (genIdx gb) sb)⁻¹) =
        evalPair (applyAtomicMove p (.conjFirstGen (gb, sb))) := by
      funext i; fin_cases i
      · change signedGen (genIdx gb) sb * evalWord p.1 * (signedGen (genIdx gb) sb)⁻¹ =
          evalWord (wordReduce ((gb, sb) :: (p.1 ++ [(gb, !sb)])))
        rw [evalWord_wordReduce, evalWord, evalWord_append, evalWord, evalWord, mul_one,
          signedGen_inv, mul_assoc]
      · rfl
    rwa [hEq] at hs
  | conjSecondGen g =>
    rcases g with ⟨gb, sb⟩
    have hs := ACStep.conjGen (evalPair p) 1 (genIdx gb) sb
    have hEq :
        updateRelator (evalPair p) 1
          (signedGen (genIdx gb) sb * evalPair p 1 * (signedGen (genIdx gb) sb)⁻¹) =
        evalPair (applyAtomicMove p (.conjSecondGen (gb, sb))) := by
      funext i; fin_cases i
      · rfl
      · change signedGen (genIdx gb) sb * evalWord p.2 * (signedGen (genIdx gb) sb)⁻¹ =
          evalWord (wordReduce ((gb, sb) :: (p.2 ++ [(gb, !sb)])))
        rw [evalWord_wordReduce, evalWord, evalWord_append, evalWord, evalWord, mul_one,
          signedGen_inv, mul_assoc]
    rwa [hEq] at hs
  | mulFirstBySecond =>
    have hs := ACStep.mulRight (evalPair p) 0 1 (by decide)
    have hEq : updateRelator (evalPair p) 0 (evalPair p 0 * evalPair p 1) =
        evalPair (applyAtomicMove p .mulFirstBySecond) := by
      funext i; fin_cases i
      · change evalWord p.1 * evalWord p.2 = evalWord (wordReduce (p.1 ++ p.2))
        rw [evalWord_wordReduce, evalWord_append]
      · rfl
    rwa [hEq] at hs
  | mulSecondByFirst =>
    have hs := ACStep.mulRight (evalPair p) 1 0 (by decide)
    have hEq : updateRelator (evalPair p) 1 (evalPair p 1 * evalPair p 0) =
        evalPair (applyAtomicMove p .mulSecondByFirst) := by
      funext i; fin_cases i
      · rfl
      · change evalWord p.2 * evalWord p.1 = evalWord (wordReduce (p.2 ++ p.1))
        rw [evalWord_wordReduce, evalWord_append]
    rwa [hEq] at hs

/-- Check `cycTotalLen (evalPair p) ≤ maxCyc` in pure `Bool` arithmetic on `WordPair`. -/
def withinCyclicCap (maxCyc : ℕ) (p : WordPair) : Bool :=
  Nat.ble ((cycCoreTwo (wordReduce p.1)).length + (cycCoreTwo (wordReduce p.2)).length) maxCyc

lemma withinCyclicCap_sound {maxCyc : ℕ} {p : WordPair}
    (h : withinCyclicCap maxCyc p = true) :
    cycTotalLen (evalPair p) ≤ maxCyc := by
  unfold withinCyclicCap at h
  have hLe : (cycCoreTwo (wordReduce p.1)).length + (cycCoreTwo (wordReduce p.2)).length ≤ maxCyc :=
    Nat.le_of_ble_eq_true h
  rw [cycTotalLen_two]
  have h1 : (cycCore (evalPair p 0).toWord).length = (cycCoreTwo (wordReduce p.1)).length := by
    change (cycCore (evalWord p.1).toWord).length = _
    rw [← List.length_map (f := toLetTwo), map_toLetTwo_cycCore, toWord_evalWord_map]
  have h2 : (cycCore (evalPair p 1).toWord).length = (cycCoreTwo (wordReduce p.2)).length := by
    change (cycCore (evalWord p.2).toWord).length = _
    rw [← List.length_map (f := toLetTwo), map_toLetTwo_cycCore, toWord_evalWord_map]
  omega

/-- Replay atomic moves while checking `withinCyclicCap maxCyc` at every step. -/
def checkAtomicCyclicReplay (maxCyc : ℕ) : WordPair → List AtomicMove → WordPair → Bool
  | p, [], target => withinCyclicCap maxCyc p && beqPair p target
  | p, m :: ms, target =>
    match withinCyclicCap maxCyc p with
    | true => checkAtomicCyclicReplay maxCyc (applyAtomicMove p m) ms target
    | false => false

theorem acEquivBoundedCyclic_of_checkAtomicCyclicReplay (maxCyc : ℕ) :
    ∀ (p : WordPair) (ms : List AtomicMove) (target : WordPair),
      checkAtomicCyclicReplay maxCyc p ms target = true →
      ACEquivBoundedCyclic maxCyc (evalPair p) (evalPair target)
  | p, [], target, h => by
    unfold checkAtomicCyclicReplay at h
    rcases Bool.and_eq_true_iff.mp h with ⟨hCap, hEq⟩
    rw [beqPair_eq_true hEq] at hCap ⊢
    exact ACEquivBoundedCyclic.refl _ (withinCyclicCap_sound hCap)
  | p, m :: ms, target, h => by
    unfold checkAtomicCyclicReplay at h
    cases hCap : withinCyclicCap maxCyc p with
    | false => rw [hCap] at h; cases h
    | true =>
      rw [hCap] at h
      exact ACEquivBoundedCyclic.step (withinCyclicCap_sound hCap) (acStep_applyAtomicMove p m)
        (acEquivBoundedCyclic_of_checkAtomicCyclicReplay maxCyc (applyAtomicMove p m) ms target h)

/-! #### Fast Balanced-BST Pure-Kernel Closed-Valley Verifier (`checkClosedCyclicValley`) -/

/-- Pure `Bool` ordering `false < true`. -/
def cmpBool : Bool → Bool → Ordering
  | false, false => .eq
  | false, true => .lt
  | true, false => .gt
  | true, true => .eq

/-- Letter ordering matching `x < X < y < Y`. -/
def cmpLetter (a b : LetterTwo) : Ordering :=
  match cmpBool a.1 b.1 with
  | .eq => cmpBool b.2 a.2
  | ord => ord

/-- Lexicographic ordering on equal-length `WordTwo`s. -/
def cmpWordLex : WordTwo → WordTwo → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    match cmpLetter a b with
    | .eq => cmpWordLex as bs
    | ord => ord

/-- Single-pass structural length comparator on `WordTwo` (zero `List.length` / `Nat` overhead). -/
def cmpLen : WordTwo → WordTwo → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | _ :: as, _ :: bs => cmpLen as bs

/-- Length-first, then lexicographic ordering on `WordTwo`. -/
def cmpWord (u v : WordTwo) : Ordering :=
  match cmpLen u v with
  | .eq => cmpWordLex u v
  | ord => ord

/-- Componentwise ordering on `WordPair`. -/
def cmpPair (p q : WordPair) : Ordering :=
  match cmpWord p.1 q.1 with
  | .eq => cmpWord p.2 q.2
  | ord => ord

private lemma cmpLetter_eq_iff {a b : LetterTwo} (h : cmpLetter a b = .eq) : a = b := by
  rcases a with ⟨ga, sa⟩
  rcases b with ⟨gb, sb⟩
  cases ga <;> cases sa <;> cases gb <;> cases sb <;> first | rfl | cases h

private lemma cmpWordLex_eq_iff : ∀ {u v : WordTwo}, cmpWordLex u v = .eq → u = v
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: as, b :: bs, h => by
    unfold cmpWordLex at h
    cases hc : cmpLetter a b with
    | lt => rw [hc] at h; cases h
    | gt => rw [hc] at h; cases h
    | eq =>
      rw [hc] at h
      rw [cmpLetter_eq_iff hc, cmpWordLex_eq_iff h]

private lemma cmpWord_eq_iff {u v : WordTwo} (h : cmpWord u v = .eq) : u = v := by
  unfold cmpWord at h
  cases hc : cmpLen u v with
  | lt => rw [hc] at h; cases h
  | gt => rw [hc] at h; cases h
  | eq =>
    rw [hc] at h
    exact cmpWordLex_eq_iff h

private lemma cmpPair_eq_iff {p q : WordPair} (h : cmpPair p q = .eq) : p = q := by
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  unfold cmpPair at h
  dsimp only at h
  cases hc : cmpWord p1 q1 with
  | lt => rw [hc] at h; cases h
  | gt => rw [hc] at h; cases h
  | eq =>
    rw [hc] at h
    dsimp only at h
    rw [cmpWord_eq_iff hc, cmpWord_eq_iff h]

/-- Binary search tree over `WordPair` indexed by `ℕ` hint keys for `O(log N)` C++ GMP lookups. -/
inductive ValleyBST : Type
  | leaf : ValleyBST
  | node : ValleyBST → ℕ → WordPair → ValleyBST → ValleyBST

/-- Structural node membership in a `ValleyBST` (independent of keys or sortedness). -/
def TreeContains : ValleyBST → WordPair → Prop
  | .leaf, _ => False
  | .node l _ x r, p => p = x ∨ TreeContains l p ∨ TreeContains r p

/-- `O(log N)` BST lookup navigating by C++ GMP `Nat.beq`/`Nat.ble` and checking `beqPair` once. -/
def bstMem : ValleyBST → ℕ → WordPair → Bool
  | .leaf, _, _ => false
  | .node l k x r, qk, q =>
    match Nat.beq qk k with
    | true => beqPair q x
    | false =>
      match Nat.ble qk k with
      | true => bstMem l qk q
      | false => bstMem r qk q

lemma bstMem_implies_treeContains :
    ∀ {t : ValleyBST} {qk : ℕ} {q : WordPair}, bstMem t qk q = true → TreeContains t q
  | .leaf, _, _, h => by cases h
  | .node l k x r, qk, q, h => by
    unfold bstMem at h
    cases hEq : Nat.beq qk k with
    | true =>
      rw [hEq] at h
      exact Or.inl (beqPair_eq_true h)
    | false =>
      rw [hEq] at h
      cases hLe : Nat.ble qk k with
      | true =>
        rw [hLe] at h
        exact Or.inr (Or.inl (bstMem_implies_treeContains h))
      | false =>
        rw [hLe] at h
        exact Or.inr (Or.inr (bstMem_implies_treeContains h))

/-- Check a boolean predicate on every node of a `ValleyBST`. -/
def checkTreeAll (pred : WordPair → Bool) : ValleyBST → Bool
  | .leaf => true
  | .node l _ x r => pred x && checkTreeAll pred l && checkTreeAll pred r

lemma checkTreeAll_sound {pred : WordPair → Bool} :
    ∀ {t : ValleyBST}, checkTreeAll pred t = true → ∀ {p : WordPair}, TreeContains t p → pred p = true
  | .leaf, _, _, hp => False.elim hp
  | .node l _ x r, h, p, hp => by
    unfold checkTreeAll at h
    rcases Bool.and_eq_true_iff.mp h with ⟨h1, hr⟩
    rcases Bool.and_eq_true_iff.mp h1 with ⟨hx, hl⟩
    rcases hp with rfl | hpl | hpr
    · exact hx
    · exact checkTreeAll_sound hl hpl
    · exact checkTreeAll_sound hr hpr

/-- Cyclic equivalence up to rotation and inversion on `WordTwo`. -/
def IsCycEquivTwo (u v : WordTwo) : Prop :=
  IsCyclicRot u v ∨ IsCyclicRot (invWord u) v

lemma isCycEquivTwo_refl (u : WordTwo) : IsCycEquivTwo u u :=
  Or.inl (isCyclicRot_refl u)

private lemma map_toLetTwo_ofLetTwo (w : WordTwo) :
    (w.map ofLetTwo).map toLetTwo = w := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private lemma toLetTwo_injective : Function.Injective toLetTwo := by
  intro x y h
  have h' := congrArg ofLetTwo h
  simpa using h'

private lemma invWord_invWord (u : WordTwo) : invWord (invWord u) = u := by
  conv_lhs => rw [← map_toLetTwo_ofLetTwo u]
  rw [← map_toLetTwo_invRev, ← map_toLetTwo_invRev, FreeGroup.invRev_invRev,
    map_toLetTwo_ofLetTwo]

private lemma isCyclicRot_invWord {u v : WordTwo} (h : IsCyclicRot u v) :
    IsCyclicRot (invWord u) (invWord v) := by
  rcases h with ⟨l₁, l₂, rfl, rfl⟩
  refine ⟨invWord l₂, invWord l₁, ?_, ?_⟩
  · simp [invWord_eq_rev_map]
  · simp [invWord_eq_rev_map]

lemma isCycEquivTwo_invWord (u : WordTwo) : IsCycEquivTwo u (invWord u) :=
  Or.inr (isCyclicRot_refl (invWord u))

lemma isCycEquivTwo_symm {u v : WordTwo} (h : IsCycEquivTwo u v) : IsCycEquivTwo v u := by
  rcases h with hr | hr
  · exact Or.inl (isCyclicRot_symm hr)
  · have h' := isCyclicRot_invWord hr
    rw [invWord_invWord] at h'
    exact Or.inr (isCyclicRot_symm h')

lemma isCycEquivTwo_trans {u v w : WordTwo}
    (h₁ : IsCycEquivTwo u v) (h₂ : IsCycEquivTwo v w) : IsCycEquivTwo u w := by
  rcases h₁ with r1 | r1 <;> rcases h₂ with r2 | r2
  · exact Or.inl (isCyclicRot_trans r1 r2)
  · exact Or.inr (isCyclicRot_trans (isCyclicRot_invWord r1) r2)
  · exact Or.inr (isCyclicRot_trans r1 r2)
  · have r1' := isCyclicRot_invWord r1
    rw [invWord_invWord] at r1'
    exact Or.inl (isCyclicRot_trans r1' r2)

lemma isCycEquivTwo_length {u v : WordTwo} (h : IsCycEquivTwo u v) :
    u.length = v.length := by
  rcases h with hr | hr
  · exact isCyclicRot_length hr
  · have hl := isCyclicRot_length hr
    rw [invWord_eq_rev_map, List.length_map, List.length_reverse] at hl
    exact hl

/-- `MatchesPairTwo P p`: the unordered pair of cyclic cores of `P : BalancedPresentation 2`
matches `p : WordPair` up to cyclic rotations and inversions. -/
def MatchesPairTwo (P : BalancedPresentation 2) (p : WordPair) : Prop :=
  let c0 := (cycCore (P 0).toWord).map toLetTwo
  let c1 := (cycCore (P 1).toWord).map toLetTwo
  (IsCycEquivTwo p.1 c0 ∧ IsCycEquivTwo p.2 c1) ∨
  (IsCycEquivTwo p.1 c1 ∧ IsCycEquivTwo p.2 c0)

lemma cycTotalLen_eq_of_matchesPairTwo {P : BalancedPresentation 2} {p : WordPair}
    (h : MatchesPairTwo P p) : cycTotalLen P = p.1.length + p.2.length := by
  rw [cycTotalLen_two]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have l1 := isCycEquivTwo_length h1
    have l2 := isCycEquivTwo_length h2
    simp only [List.length_map] at l1 l2
    omega
  · have l1 := isCycEquivTwo_length h1
    have l2 := isCycEquivTwo_length h2
    simp only [List.length_map] at l1 l2
    omega

/-- Generate all `n` cyclic rotations of `cur` alongside each rotation's last letter in `O(1)`. -/
def rotsWithLastAux : ℕ → WordTwo → LetterTwo → List (WordTwo × LetterTwo)
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | n + 1, c :: tl, lastC =>
    (c :: tl, lastC) :: rotsWithLastAux n (tl ++ [c]) c

/-- All cyclic rotations `(rot, lastLet)` of a non-empty `WordTwo`. -/
def allRotsWithLast (w : WordTwo) : List (WordTwo × LetterTwo) :=
  match w.getLast? with
  | some lastW => rotsWithLastAux w.length w lastW
  | none => []

private lemma rotsWithLastAux_last_sound :
    ∀ (n : ℕ) (cur : WordTwo) (lastC : LetterTwo),
      cur.getLast? = some lastC →
      ∀ q ∈ rotsWithLastAux n cur lastC, q.1.getLast? = some q.2 ∧ IsCyclicRot cur q.1
  | 0, _, _, _, _, hq => by simp [rotsWithLastAux] at hq
  | _ + 1, [], _, hLast, _, _ => by simp at hLast
  | n + 1, c :: tl, lastC, hLast, q, hq => by
    simp only [rotsWithLastAux, List.mem_cons] at hq
    rcases hq with rfl | hRest
    · exact ⟨hLast, isCyclicRot_refl _⟩
    · have hNextLast : (tl ++ [c]).getLast? = some c := List.getLast?_concat
      rcases rotsWithLastAux_last_sound n (tl ++ [c]) c hNextLast q hRest with ⟨hL, hR⟩
      exact ⟨hL, isCyclicRot_trans ⟨[c], tl, rfl, rfl⟩ hR⟩

private lemma exists_mem_rotsWithLastAux :
    ∀ (n k : ℕ) (cur : WordTwo) (lastC : LetterTwo),
      k < n → cur ≠ [] → cur.getLast? = some lastC →
      ∃ l : LetterTwo, (rotLeftN k cur, l) ∈ rotsWithLastAux n cur lastC
  | 0, _, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | _ + 1, _, [], _, _, hNe, _ => absurd rfl hNe
  | n + 1, 0, c :: tl, lastC, _, _, _ =>
    ⟨lastC, List.mem_cons_self⟩
  | n + 1, k + 1, c :: tl, lastC, hk, _, _ => by
    have hk' : k < n := Nat.lt_of_succ_lt_succ hk
    rcases exists_mem_rotsWithLastAux n k (tl ++ [c]) c hk' (by simp) List.getLast?_concat with
      ⟨l, hl⟩
    exact ⟨l, List.mem_cons_of_mem _ hl⟩

private lemma exists_mem_allRotsWithLast {u ua : WordTwo}
    (huNe : u ≠ []) (hRot : IsCyclicRot u ua) :
    ∃ l : LetterTwo, (ua, l) ∈ allRotsWithLast u ∧ ua.getLast? = some l := by
  rcases hRot with ⟨l₁, l₂, rfl, rfl⟩
  have hLastEq : (l₁ ++ l₂).getLast? = some ((l₁ ++ l₂).getLast huNe) :=
    List.getLast?_eq_some_getLast huNe
  by_cases hl₂ : l₂ = []
  · subst hl₂
    simp only [List.append_nil, List.nil_append] at huNe hLastEq ⊢
    have hPos : 0 < l₁.length := List.length_pos_iff.mpr huNe
    rcases exists_mem_rotsWithLastAux l₁.length 0 l₁ (l₁.getLast huNe) hPos huNe hLastEq with
      ⟨l, hl⟩
    have hMem : (l₁, l) ∈ allRotsWithLast l₁ := by
      unfold allRotsWithLast; rw [hLastEq]; exact hl
    have hSound := (rotsWithLastAux_last_sound l₁.length l₁ (l₁.getLast huNe) hLastEq (l₁, l) hl).1
    exact ⟨l, hMem, hSound⟩
  · have hPos₂ : 0 < l₂.length := List.length_pos_iff.mpr hl₂
    have hk : l₁.length < (l₁ ++ l₂).length := by simp; omega
    rcases exists_mem_rotsWithLastAux (l₁ ++ l₂).length l₁.length (l₁ ++ l₂)
      ((l₁ ++ l₂).getLast huNe) hk huNe hLastEq with ⟨l, hl⟩
    rw [rotLeftN_append] at hl
    have hMem : (l₂ ++ l₁, l) ∈ allRotsWithLast (l₁ ++ l₂) := by
      unfold allRotsWithLast; rw [hLastEq]; exact hl
    have hSound := (rotsWithLastAux_last_sound (l₁ ++ l₂).length (l₁ ++ l₂)
      ((l₁ ++ l₂).getLast huNe) hLastEq (l₂ ++ l₁, l) hl).1
    exact ⟨l, hMem, hSound⟩

/-- Plain rotation list of `w : WordTwo`. -/
def rotsTwoAux : ℕ → WordTwo → List WordTwo
  | 0, _ => []
  | n + 1, cur => cur :: rotsTwoAux n (rotLeft1 cur)

/-- All cyclic rotations of `w : WordTwo`. -/
def allRotsTwo (w : WordTwo) : List WordTwo :=
  match w with
  | [] => [[]]
  | _ => rotsTwoAux w.length w

/-- Base-5 nonzero digit encoding (`1..4`) of `LetterTwo`. -/
def encLet : LetterTwo → ℕ
  | (false, true) => 1
  | (false, false) => 2
  | (true, true) => 3
  | (true, false) => 4

/-- LSB-first base-5 word encoding `∑ encLet(w_i) * 5^i`. -/
def encWordLSB : WordTwo → ℕ → ℕ
  | [], _ => 0
  | a :: as, mult => Nat.add (Nat.mul (encLet a) mult) (encWordLSB as (Nat.mul 5 mult))

/-- Single left-rotation step on an `L`-letter LSB-first base-5 code (`p5 = 5^(L - 1)`). -/
def stepRotCode (p5 code : ℕ) : ℕ :=
  Nat.add (Nat.div code 5) (Nat.mul p5 (Nat.mod code 5))

/-- Pure GMP loop scanning all cyclic-shift codes to select `(bestShift, minCode)`. -/
def scanRotMin (p5 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, bestIdx, bestK => (bestIdx, bestK)
  | rem + 1, idx, curK, bestIdx, bestK =>
    let nxtK := stepRotCode p5 curK
    match Nat.ble bestK curK with
    | true => scanRotMin p5 rem (Nat.succ idx) nxtK bestIdx bestK
    | false => scanRotMin p5 rem (Nat.succ idx) nxtK idx curK

/-- `O(|w|)` single-split cyclic rotation by `k` positions. -/
def rotFast (k : ℕ) (w : WordTwo) : WordTwo :=
  w.drop k ++ w.take k

private lemma isCyclicRot_rotFast (k : ℕ) (w : WordTwo) :
    IsCyclicRot w (rotFast k w) :=
  ⟨w.take k, w.drop k, (List.take_append_drop k w).symm, rfl⟩

/-- Compute `(canonicalWord, minBase5Code)` directly from a pre-computed `cycCoreTwo` using
pure GMP integer rotation plus one final `rotFast`. -/
def canonFromCoreKey : WordTwo → WordTwo × ℕ
  | [] => ([], 0)
  | a :: as =>
    let c := a :: as
    let invC := invWord c
    let rem := as.length
    let p5 := Nat.pow 5 rem
    let k0 := encWordLSB c 1
    let ki0 := encWordLSB invC 1
    let r1 := scanRotMin p5 rem 1 (stepRotCode p5 k0) 0 k0
    let r2 := scanRotMin p5 rem 1 (stepRotCode p5 ki0) 0 ki0
    match Nat.ble r1.2 r2.2 with
    | true => (rotFast r1.1 c, r1.2)
    | false => (rotFast r2.1 invC, r2.2)

/-- Canonical `(word, code)` pair of `w : WordTwo`. -/
def canonWordKey (w : WordTwo) : WordTwo × ℕ :=
  canonFromCoreKey (cycCoreTwo w)

/-- Canonical cyclic/inversion representative of `w : WordTwo`. -/
def canonWordTwo (w : WordTwo) : WordTwo :=
  (canonWordKey w).1

/-- Collision-free 120-bit pair key `k1 * 2^60 + k2` (for word lengths `≤ 25`). -/
def packPairKey (k1 k2 : ℕ) : ℕ :=
  Nat.add (Nat.mul k1 1152921504606846976) k2

/-- Order two `(word, code)` pairs by `Nat.ble` and pack their pair key. -/
def orderPairKey (uk bk : WordTwo × ℕ) : ℕ × WordPair :=
  match Nat.ble uk.2 bk.2 with
  | true => (packPairKey uk.2 bk.2, (uk.1, bk.1))
  | false => (packPairKey bk.2 uk.2, (bk.1, uk.1))

/-- Canonical `(pairKey, unorderedPair)` of `(u, v)`. -/
def canonPairKey (u v : WordTwo) : ℕ × WordPair :=
  orderPairKey (canonWordKey u) (canonWordKey v)

/-- Canonical unordered cyclic pair of `(u, v)`. -/
def canonPairTwo (u v : WordTwo) : WordPair :=
  (canonPairKey u v).2

lemma isCycEquivTwo_canonWordTwo_cycCore (c : WordTwo) (hc : cycCoreTwo c = c) :
    IsCycEquivTwo (canonWordTwo c) c := by
  apply isCycEquivTwo_symm
  unfold canonWordTwo canonWordKey
  rw [hc]
  cases c with
  | nil => exact isCycEquivTwo_refl []
  | cons a as =>
    dsimp only [canonFromCoreKey]
    cases Nat.ble
      (scanRotMin (Nat.pow 5 as.length) as.length 1
        (stepRotCode (Nat.pow 5 as.length) (encWordLSB (a :: as) 1)) 0
        (encWordLSB (a :: as) 1)).2
      (scanRotMin (Nat.pow 5 as.length) as.length 1
        (stepRotCode (Nat.pow 5 as.length) (encWordLSB (invWord (a :: as)) 1)) 0
        (encWordLSB (invWord (a :: as)) 1)).2
    · exact Or.inr (isCyclicRot_rotFast _ _)
    · exact Or.inl (isCyclicRot_rotFast _ _)

/-- Pure `Bool` check that `L : WordTwo` is non-empty and cyclically reduced. -/
def isCycReducedNonEmptyTwo : WordTwo → Bool
  | [] => false
  | [_] => true
  | a :: b :: tl =>
    let rec checkAdj : LetterTwo → WordTwo → Bool
      | _, [] => true
      | x, y :: rest => !isInverseLetter x y && checkAdj y rest
    checkAdj a (b :: tl) &&
      match (b :: tl).getLast? with
      | some z => !isInverseLetter a z
      | none => false

private lemma isReduced_of_checkAdj :
    ∀ (x : LetterTwo) (rest : WordTwo),
      isCycReducedNonEmptyTwo.checkAdj x rest = true →
      FreeGroup.IsReduced ((x :: rest).map ofLetTwo)
  | x, [], _ => isReduced_singleton (ofLetTwo x)
  | x, y :: rest, h => by
    unfold isCycReducedNonEmptyTwo.checkAdj at h
    rcases Bool.and_eq_true_iff.mp h with ⟨hxy, htl⟩
    refine isReduced_cons_cons.mpr ⟨?_, isReduced_of_checkAdj y rest htl⟩
    intro hEq
    have hEq2 := congrArg toLetTwo hEq
    simp only [toLetTwo_ofLetTwo, toLetTwo_invLet] at hEq2
    have hInvTrue := (isInverseLetter_iff_invLetTwo x y).mpr hEq2
    rw [hInvTrue] at hxy
    cases hxy

lemma isCyclicallyReduced_of_bool {w : WordTwo} (h : isCycReducedNonEmptyTwo w = true) :
    w ≠ [] ∧ IsCyclicallyReduced (w.map ofLetTwo) := by
  cases w with
  | nil => cases h
  | cons a rest =>
    refine ⟨List.cons_ne_nil a rest, ?_⟩
    cases rest with
    | nil => exact isCyclicallyReduced_singleton (ofLetTwo a)
    | cons b tl =>
      unfold isCycReducedNonEmptyTwo at h
      rcases Bool.and_eq_true_iff.mp h with ⟨hAdj, hOuter⟩
      refine ⟨isReduced_of_checkAdj a (b :: tl) hAdj, ?_⟩
      have hNe : b :: tl ≠ [] := List.cons_ne_nil b tl
      rw [List.getLast?_eq_some_getLast hNe] at hOuter
      dsimp only at hOuter
      intro x hx y hy
      simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      change y ∈ ((a :: b :: tl).map ofLetTwo).getLast? at hy
      rw [List.getLast?_map, List.getLast?_cons_cons, List.getLast?_eq_some_getLast hNe] at hy
      simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hy
      subst hx; subst hy
      intro hEq
      have hEq2 := congrArg toLetTwo hEq
      simp only [toLetTwo_ofLetTwo, toLetTwo_invLet] at hEq2
      have hInvTrue := (isInverseLetter_iff_invLetTwo a ((b :: tl).getLast hNe)).mpr hEq2
      rw [hInvTrue] at hOuter
      cases hOuter

/-- Number of matching inverse letter pairs at the heads of `xs` and `ys` (direct `List.rec`,
zero `List.brecOn` overhead on first-letter mismatch). -/
def countCancelTwo : WordTwo → WordTwo → ℕ
  | [], _ => 0
  | x :: xs, ys =>
    match ys with
    | [] => 0
    | y :: ys' =>
      match isInverseLetter x y with
      | true => Nat.succ (countCancelTwo xs ys')
      | false => 0

private lemma split_of_countCancelTwo :
    ∀ (xs ys : WordTwo),
      countCancelTwo xs ys < xs.length →
      countCancelTwo xs ys < ys.length →
      ∃ (p : WordTwo) (x0 : LetterTwo) (xs' : WordTwo) (y0 : LetterTwo) (ys' : WordTwo),
        p.length = countCancelTwo xs ys ∧
        xs = p ++ (x0 :: xs') ∧
        ys = p.map invLetTwo ++ (y0 :: ys') ∧
        isInverseLetter x0 y0 = false
  | [], _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _ :: _, [], _, h2 => absurd h2 (Nat.not_lt_zero _)
  | x :: xs, y :: ys, h1, h2 => by
    unfold countCancelTwo at h1 h2 ⊢
    dsimp only at h1 h2 ⊢
    cases hInv : isInverseLetter x y with
    | false =>
      dsimp only at h1 h2 ⊢
      exact ⟨[], x, xs, y, ys, rfl, rfl, rfl, hInv⟩
    | true =>
      rw [hInv] at h1 h2
      dsimp only at h1 h2 ⊢
      simp only [List.length_cons] at h1 h2
      have h1' : countCancelTwo xs ys < xs.length := by omega
      have h2' : countCancelTwo xs ys < ys.length := by omega
      rcases split_of_countCancelTwo xs ys h1' h2' with
        ⟨p, x0, xs', y0, ys', hpLen, hxs, hys, hNo⟩
      have hyEq : y = invLetTwo x := (isInverseLetter_iff_invLetTwo x y).mp hInv
      refine ⟨x :: p, x0, xs', y0, ys', ?_, ?_, ?_, hNo⟩
      · simp [hpLen]
      · simp [hxs]
      · simp [hyEq, hys]

private lemma countCancelTwo_append_of_lt :
    ∀ (A A₂ B B₂ : WordTwo),
      countCancelTwo (A ++ A₂) (B ++ B₂) < A.length →
      countCancelTwo (A ++ A₂) (B ++ B₂) < B.length →
      countCancelTwo A B = countCancelTwo (A ++ A₂) (B ++ B₂)
  | [], _, _, _, hA, _ => absurd hA (Nat.not_lt_zero _)
  | _ :: _, _, [], _, _, hB => absurd hB (Nat.not_lt_zero _)
  | a :: as, A₂, b :: bs, B₂, hA, hB => by
    simp only [List.cons_append, countCancelTwo, List.length_cons] at hA hB ⊢
    cases hInv : isInverseLetter a b with
    | false => rfl
    | true =>
      rw [hInv] at hA hB
      dsimp only at hA hB ⊢
      have hA' : countCancelTwo (as ++ A₂) (bs ++ B₂) < as.length := by omega
      have hB' : countCancelTwo (as ++ A₂) (bs ++ B₂) < bs.length := by omega
      rw [countCancelTwo_append_of_lt as A₂ bs B₂ hA' hB']

private lemma isReduced_subword {α : Type*} {A B C : List (α × Bool)}
    (h : FreeGroup.IsReduced (A ++ B ++ C)) : FreeGroup.IsReduced B := by
  have h1 := isReduced_take h (A ++ B).length
  rw [List.take_left] at h1
  have h2 := isReduced_drop h1 A.length
  rwa [List.drop_left] at h2

private lemma invRev_reverse_map_ofLetTwo (p : WordTwo) :
    FreeGroup.invRev (p.reverse.map ofLetTwo) = (p.map invLetTwo).map ofLetTwo := by
  apply (List.map_injective_iff.mpr toLetTwo_injective)
  rw [map_toLetTwo_invRev, map_toLetTwo_ofLetTwo, map_toLetTwo_ofLetTwo,
    invWord_eq_rev_map, List.reverse_reverse]

private lemma cycCoreTwo_wordReduce_length_of_countCancelTwo
    {ua vb : WordTwo}
    (hRedU : FreeGroup.IsReduced (ua.map ofLetTwo))
    (hRedV : FreeGroup.IsReduced (vb.map ofLetTwo))
    (hLtA : countCancelTwo ua.reverse vb + countCancelTwo vb.reverse ua < ua.length)
    (hLtB : countCancelTwo ua.reverse vb + countCancelTwo vb.reverse ua < vb.length) :
    (cycCoreTwo (wordReduce (ua ++ vb))).length =
      ua.length + vb.length -
        2 * (countCancelTwo ua.reverse vb + countCancelTwo vb.reverse ua) := by
  let c₁ := countCancelTwo ua.reverse vb
  let c₂ := countCancelTwo vb.reverse ua
  have hc₁A : c₁ < ua.reverse.length := by simp; omega
  have hc₁B : c₁ < vb.length := by omega
  rcases split_of_countCancelTwo ua.reverse vb hc₁A hc₁B with
    ⟨p₁, x₁, uRestRev, y₁, vMid, hp₁Len, huaRev, hvb, hNo1⟩
  have hua : ua = (uRestRev.reverse ++ [x₁]) ++ p₁.reverse := by
    have h := congrArg List.reverse huaRev
    simpa [List.reverse_append, List.append_assoc] using h
  let uPre := uRestRev.reverse ++ [x₁]
  let vSuf := y₁ :: vMid
  have huPreLen : uPre.length = ua.length - c₁ := by
    have hl := congrArg List.length hua
    dsimp only [uPre] at hl ⊢
    simp only [List.length_append, List.length_reverse, List.length_singleton, hp₁Len] at hl ⊢
    omega
  have hvSufLen : vSuf.length = vb.length - c₁ := by
    have hl := congrArg List.length hvb
    dsimp only [vSuf] at hl ⊢
    simp only [List.length_append, List.length_map, List.length_cons, hp₁Len] at hl ⊢
    omega
  have hvbRev : vb.reverse = vSuf.reverse ++ (p₁.map invLetTwo).reverse := by
    have h := congrArg List.reverse hvb
    simpa [vSuf, List.reverse_append] using h
  have hc₂V : countCancelTwo (vSuf.reverse ++ (p₁.map invLetTwo).reverse) (uPre ++ p₁.reverse) <
      vSuf.reverse.length := by
    rw [← hvbRev, ← hua]; simp [hvSufLen]; omega
  have hc₂U : countCancelTwo (vSuf.reverse ++ (p₁.map invLetTwo).reverse) (uPre ++ p₁.reverse) <
      uPre.length := by
    rw [← hvbRev, ← hua]; omega
  have hc₂Eq : countCancelTwo vSuf.reverse uPre = c₂ := by
    rw [countCancelTwo_append_of_lt _ _ _ _ hc₂V hc₂U, ← hvbRev, ← hua]
  have hc₂VLt : countCancelTwo vSuf.reverse uPre < vSuf.reverse.length := by
    rw [hc₂Eq]; simp [hvSufLen]; omega
  have hc₂ULt : countCancelTwo vSuf.reverse uPre < uPre.length := by
    rw [hc₂Eq]; omega
  rcases split_of_countCancelTwo vSuf.reverse uPre hc₂VLt hc₂ULt with
    ⟨p₂, y₂, vCoreRev, x₂, uCore, hp₂Len, hvSufRev, huPre, hNo2⟩
  rw [hc₂Eq] at hp₂Len
  have hvSuf : vSuf = (vCoreRev.reverse ++ [y₂]) ++ p₂.reverse := by
    have h := congrArg List.reverse hvSufRev
    simpa [List.reverse_append, List.append_assoc] using h
  let uMid := x₂ :: uCore
  let vMid' := vCoreRev.reverse ++ [y₂]
  let M := uMid ++ vMid'
  have huMidNe : uMid ≠ [] := List.cons_ne_nil x₂ uCore
  have hvMidNe : vMid' ≠ [] := by simp [vMid']
  have huMidLast : uMid.getLast? = some x₁ := by
    have h1 : (p₂.map invLetTwo ++ uMid).getLast? = uMid.getLast? :=
      List.getLast?_append_of_ne_nil _ huMidNe
    rw [← h1, ← huPre]
    exact List.getLast?_concat
  have hvMidHead : vMid'.head? = some y₁ := by
    have h1 : (vMid' ++ p₂.reverse).head? = vMid'.head? :=
      List.head?_append_of_ne_nil _ hvMidNe
    rw [← h1, ← hvSuf]
    rfl
  have huaFull : ua = p₂.map invLetTwo ++ uMid ++ p₁.reverse := by
    rw [hua]; change uPre ++ p₁.reverse = _; rw [huPre]
  have hvbFull : vb = p₁.map invLetTwo ++ vMid' ++ p₂.reverse := by
    rw [hvb]; change p₁.map invLetTwo ++ vSuf = _
    rw [hvSuf]
    dsimp only [vMid']
    simp only [List.append_assoc]
  have hRedUMid : FreeGroup.IsReduced (uMid.map ofLetTwo) := by
    have h := hRedU
    rw [huaFull, List.map_append, List.map_append] at h
    exact isReduced_subword h
  have hRedVMid : FreeGroup.IsReduced (vMid'.map ofLetTwo) := by
    have h := hRedV
    rw [hvbFull, List.map_append, List.map_append] at h
    exact isReduced_subword h
  have hRedM : FreeGroup.IsReduced (M.map ofLetTwo) := by
    dsimp only [M]
    rw [List.map_append]
    refine isReduced_append_of_boundary hRedUMid hRedVMid ?_
    intro x hx y hy
    rw [List.getLast?_map, huMidLast] at hx
    rw [List.head?_map, hvMidHead] at hy
    simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx hy
    subst hx; subst hy
    intro hEq
    have hEq2 := congrArg toLetTwo hEq
    simp only [toLetTwo_ofLetTwo, toLetTwo_invLet] at hEq2
    have hInvT := (isInverseLetter_iff_invLetTwo x₁ y₁).mpr hEq2
    rw [hInvT] at hNo1
    cases hNo1
  have hCycM : ∀ x ∈ (M.map ofLetTwo).head?, ∀ y ∈ (M.map ofLetTwo).getLast?, y ≠ invLet x := by
    intro x hx y hy
    rw [List.head?_map, List.head?_append_of_ne_nil _ huMidNe] at hx
    rw [List.getLast?_map, List.getLast?_append_of_ne_nil _ hvMidNe] at hy
    have hHeadU : uMid.head? = some x₂ := rfl
    have hLastV : vMid'.getLast? = some y₂ := List.getLast?_concat
    rw [hHeadU] at hx
    rw [hLastV] at hy
    simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx hy
    subst hx; subst hy
    intro hEq
    have hEq2 := congrArg toLetTwo (congrArg invLet hEq)
    simp only [invLet_invLet, toLetTwo_ofLetTwo, toLetTwo_invLet] at hEq2
    have hInvT := (isInverseLetter_iff_invLetTwo y₂ x₂).mpr hEq2.symm
    rw [hInvT] at hNo2
    cases hNo2
  let g₁ := FreeGroup.mk (p₁.reverse.map ofLetTwo)
  let g₂ := FreeGroup.mk (p₂.reverse.map ofLetTwo)
  have hg₁Inv : FreeGroup.mk ((p₁.map invLetTwo).map ofLetTwo) = g₁⁻¹ := by
    rw [← invRev_reverse_map_ofLetTwo, ← FreeGroup.inv_mk]
  have hg₂Inv : FreeGroup.mk ((p₂.map invLetTwo).map ofLetTwo) = g₂⁻¹ := by
    rw [← invRev_reverse_map_ofLetTwo, ← FreeGroup.inv_mk]
  have hConjUV :
      FreeGroup.mk ((ua ++ vb).map ofLetTwo) =
        g₂⁻¹ * FreeGroup.mk (M.map ofLetTwo) * (g₂⁻¹)⁻¹ := by
    rw [List.map_append, ← FreeGroup.mul_mk, huaFull, hvbFull]
    simp only [List.map_append, ← FreeGroup.mul_mk, hg₁Inv, hg₂Inv, M]
    dsimp only [g₁, g₂]
    group
  have hRotCore :
      IsCyclicRot (cycCore (FreeGroup.mk (M.map ofLetTwo)).toWord)
        (cycCore (FreeGroup.mk ((ua ++ vb).map ofLetTwo)).toWord) := by
    rw [hConjUV]
    exact isCyclicRot_cycCore_conj g₂⁻¹ (FreeGroup.mk (M.map ofLetTwo))
  have hMCore : cycCore (FreeGroup.mk (M.map ofLetTwo)).toWord = M.map ofLetTwo := by
    rw [FreeGroup.toWord_mk, reduce_eq_of_isReduced hRedM]
    exact cycReduce_eq_self hCycM _
  have hUVCoreLen :
      (cycCore (FreeGroup.mk ((ua ++ vb).map ofLetTwo)).toWord).length =
        (cycCoreTwo (wordReduce (ua ++ vb))).length := by
    rw [FreeGroup.toWord_mk, ← List.length_map (f := toLetTwo),
      map_toLetTwo_cycCore, map_toLetTwo_reduce, map_toLetTwo_ofLetTwo]
  have hRotLen := isCyclicRot_length hRotCore
  rw [hMCore, hUVCoreLen, List.length_map] at hRotLen
  have huMidLen : uMid.length = ua.length - c₁ - c₂ := by
    have hl := congrArg List.length huPre
    dsimp only [uMid] at hl ⊢
    simp only [List.length_append, List.length_map, List.length_cons, hp₂Len] at hl ⊢
    omega
  have hvMidLen : vMid'.length = vb.length - c₁ - c₂ := by
    have hl := congrArg List.length hvSuf
    dsimp only [vMid'] at hl ⊢
    simp only [List.length_append, List.length_reverse, List.length_singleton, hp₂Len] at hl ⊢
    omega
  have hMLen : M.length = ua.length + vb.length - 2 * (c₁ + c₂) := by
    dsimp only [M]
    rw [List.length_append]
    omega
  omega

/-- Force WHNF evaluation of a `ℕ` before passing into a multi-use body. -/
def forceNat {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (Nat.succ m)

/-- Force WHNF evaluation of a `WordTwo` before passing into a multi-use body. -/
def forceWord {α : Type} (w : WordTwo) (k : WordTwo → α) : α :=
  match w with
  | [] => k []
  | x :: xs => k (x :: xs)

private lemma forceNat_eq {α : Type} (n : ℕ) (k : ℕ → α) : forceNat n k = k n := by
  cases n <;> rfl

private lemma forceWord_eq {α : Type} (w : WordTwo) (k : WordTwo → α) : forceWord w k = k w := by
  cases w <;> rfl

/-- WHNF-forcing cancellation short-circuit with zero `HAdd`/`HMul`/`OfNat` typeclasses. -/
def skipByForcedCancel (lenA lenB cap1 a2b : ℕ) : ℕ → Bool
  | 0 =>
    Nat.ble 1 lenA && Nat.ble 1 lenB && Nat.ble cap1 a2b
  | k + 1 =>
    Nat.ble (Nat.succ (Nat.succ k)) lenA &&
    Nat.ble (Nat.succ (Nat.succ k)) lenB &&
    Nat.ble (Nat.add cap1 (Nat.add (Nat.succ k) (Nat.succ k))) a2b

private lemma skipByForcedCancel_eq (lenA lenB cap c : ℕ) :
    skipByForcedCancel lenA lenB (Nat.succ cap) (Nat.add lenA (Nat.add lenB lenB)) c =
      (Nat.ble (c + 1) lenA &&
       Nat.ble (c + 1) lenB &&
       Nat.ble (cap + 1 + 2 * c) (lenA + 2 * lenB)) := by
  have h2b : Nat.add lenA (Nat.add lenB lenB) = lenA + 2 * lenB := by
    show lenA + (lenB + lenB) = lenA + 2 * lenB; omega
  cases c with
  | zero =>
    dsimp only [skipByForcedCancel]
    rw [h2b]
  | succ k =>
    dsimp only [skipByForcedCancel]
    have hk : Nat.add (Nat.succ cap) (Nat.add (Nat.succ k) (Nat.succ k)) =
        cap + 1 + 2 * (k + 1) := by
      show (cap + 1) + ((k + 1) + (k + 1)) = cap + 1 + 2 * (k + 1); omega
    rw [h2b, hk]

/-- Force WHNF evaluation of a `(WordTwo × ℕ)` pair before multi-use body. -/
def forceWordKey {α : Type} (wk : WordTwo × ℕ) (k : WordTwo × ℕ → α) : α :=
  match wk with
  | ([], n) => forceNat n fun n' => k ([], n')
  | (x :: xs, n) => forceNat n fun n' => k (x :: xs, n')

private lemma forceWordKey_eq {α : Type} (wk : WordTwo × ℕ) (k : WordTwo × ℕ → α) :
    forceWordKey wk k = k wk := by
  rcases wk with ⟨w, n⟩
  cases w <;> simp [forceWordKey, forceNat_eq]

/-- WHNF-forcing neighbor-core cap & GMP-keyed BST membership check. -/
def checkForcedNW (cap1 lenB : ℕ) (tree : ValleyBST) (bk : WordTwo × ℕ) : WordTwo → Bool
  | [] =>
    match Nat.ble cap1 lenB with
    | true => true
    | false =>
      let pq := orderPairKey ([], 0) bk
      bstMem tree pq.1 pq.2
  | a :: as =>
    match Nat.ble cap1 (Nat.add (a :: as).length lenB) with
    | true => true
    | false =>
      let pq := orderPairKey (canonFromCoreKey (a :: as)) bk
      bstMem tree pq.1 pq.2

private lemma checkForcedNW_eq (cap1 lenB : ℕ) (tree : ValleyBST) (bk : WordTwo × ℕ)
    (nw : WordTwo) :
    checkForcedNW cap1 lenB tree bk nw =
      match Nat.ble cap1 (nw.length + lenB) with
      | true => true
      | false =>
        let pq := orderPairKey (canonFromCoreKey nw) bk
        bstMem tree pq.1 pq.2 := by
  cases nw with
  | nil => simp [checkForcedNW, canonFromCoreKey]
  | cons _ _ => rfl

/-- Inner loop of `checkDirectedNeighbors` with all outer parameters pre-forced to normal form. -/
def checkDirBody (cap1 lenA lenB a2b : ℕ) (tree : ValleyBST) (bk : WordTwo × ℕ)
    (ru rv : List (WordTwo × WordTwo)) : Bool :=
  ru.all fun (ua, uaRev) =>
    rv.all fun (vb, vbRev) =>
      match skipByForcedCancel lenA lenB cap1 a2b
          (Nat.add (countCancelTwo uaRev vb) (countCancelTwo vbRev ua)) with
      | true => true
      | false =>
        checkForcedNW cap1 lenB tree bk (cycCoreTwo (wordReduce (ua ++ vb)))

/-- Check one directed `(a, b)` neighbor family of a valley node against `cap` and `tree`. -/
def checkDirectedNeighbors (cap : ℕ) (tree : ValleyBST) (a b : WordTwo) : Bool :=
  forceNat a.length fun lenA =>
  forceNat b.length fun lenB =>
  forceNat (Nat.succ cap) fun cap1 =>
  forceNat (Nat.add lenA (Nat.add lenB lenB)) fun a2b =>
  forceWordKey (canonWordKey b) fun bk =>
    checkDirBody cap1 lenA lenB a2b tree bk
      ((allRotsTwo a).map fun ua => (ua, ua.reverse))
      ((allRotsTwo b ++ allRotsTwo (invWord b)).map fun vb => (vb, vb.reverse))

/-- Full single-node invariant & closure check for a `WordPair` in a `cap`-bounded cyclic valley. -/
def checkValleyNode (cap : ℕ) (tree : ValleyBST) (p : WordPair) : Bool :=
  isCycReducedNonEmptyTwo p.1 &&
  isCycReducedNonEmptyTwo p.2 &&
  forceNat p.1.length fun l1 =>
  forceNat p.2.length fun l2 =>
  forceNat (Nat.succ cap) fun cap1 =>
    Nat.ble (Nat.add l1 l2) cap &&
    Nat.ble cap1 (Nat.succ (Nat.succ (Nat.add l1 (Nat.add l2 l2)))) &&
    Nat.ble cap1 (Nat.succ (Nat.succ (Nat.add l2 (Nat.add l1 l1)))) &&
    checkDirectedNeighbors cap tree p.1 p.2 &&
    checkDirectedNeighbors cap tree p.2 p.1

/-- Complete pure-kernel verifier certifying that `tree` is a closed cyclic Andrews–Curtis valley
at cyclic total-length cap `cap` (unfolding the root of `tree` once for pointer sharing). -/
def checkClosedCyclicValley (cap : ℕ) : ValleyBST → Bool
  | .leaf => true
  | .node l k x r =>
    checkTreeAll (checkValleyNode cap (.node l k x r)) (.node l k x r)

/-- Computable cyclic-equivalence test on `WordTwo`. -/
def beqCycWord (u v : WordTwo) : Bool :=
  Nat.beq u.length v.length &&
    ((allRotsTwo u).any (fun r => beqWord r v) ||
     (allRotsTwo (invWord u)).any (fun r => beqWord r v))

private lemma exists_mem_allRotsTwo {u v : WordTwo} (h : IsCyclicRot u v) :
    v ∈ allRotsTwo u := by
  cases u with
  | nil =>
    have hv : v = [] := isCyclicRot_nil_iff.mp h
    subst hv; simp [allRotsTwo]
  | cons a tl =>
    rcases exists_mem_allRotsWithLast (List.cons_ne_nil a tl) h with ⟨l, hl, _⟩
    -- relate rotsWithLastAux .1 to rotsTwoAux
    have hMap : ∀ (n : ℕ) (cur : WordTwo) (lc : LetterTwo),
        cur ≠ [] → (rotsWithLastAux n cur lc).map Prod.fst = rotsTwoAux n cur := by
      intro n
      induction n with
      | zero => intros; rfl
      | succ m ih =>
        intro cur lc hNe
        rcases List.exists_cons_of_ne_nil hNe with ⟨c, cs, rfl⟩
        simp only [rotsWithLastAux, rotsTwoAux, rotLeft1, List.map_cons, List.cons.injEq, true_and]
        exact ih (cs ++ [c]) c (by simp)
    unfold allRotsWithLast at hl
    have hNe : a :: tl ≠ [] := List.cons_ne_nil a tl
    rw [List.getLast?_eq_some_getLast hNe] at hl
    have hFst : v ∈ (rotsWithLastAux (a :: tl).length (a :: tl) ((a :: tl).getLast hNe)).map Prod.fst :=
      List.mem_map.mpr ⟨(v, l), hl, rfl⟩
    rw [hMap _ _ _ hNe] at hFst
    exact hFst

private lemma beqWord_self (w : WordTwo) : beqWord w w = true := by
  induction w with
  | nil => rfl
  | cons a tl ih =>
    rcases a with ⟨g, s⟩
    dsimp only [beqWord, beqLetter]
    cases g <;> cases s <;> exact ih

lemma beqCycWord_eq_true_of_isCycEquivTwo {u v : WordTwo} (h : IsCycEquivTwo u v) :
    beqCycWord u v = true := by
  unfold beqCycWord
  rw [Bool.and_eq_true, Nat.beq_eq, Bool.or_eq_true]
  refine ⟨isCycEquivTwo_length h, ?_⟩
  rcases h with hr | hr
  · left
    rw [List.any_eq_true]
    exact ⟨v, exists_mem_allRotsTwo hr, beqWord_self v⟩
  · right
    rw [List.any_eq_true]
    exact ⟨v, exists_mem_allRotsTwo hr, beqWord_self v⟩

/-- Pre-expanded cyclic-orbit membership test (`O(|c|)` list checks, zero per-node rotation
generation). -/
def memCycOrbit (lenC : ℕ) (rotsC : List WordTwo) (w : WordTwo) : Bool :=
  Nat.beq w.length lenC && rotsC.any (fun r => beqWord r w)

private lemma memCycOrbit_eq_true_of_isCycEquivTwo {c w : WordTwo} (h : IsCycEquivTwo w c) :
    memCycOrbit c.length (allRotsTwo c ++ allRotsTwo (invWord c)) w = true := by
  have hSym := isCycEquivTwo_symm h
  unfold memCycOrbit
  rw [Bool.and_eq_true, Nat.beq_eq, List.any_eq_true]
  refine ⟨isCycEquivTwo_length h, w, ?_, beqWord_self w⟩
  rcases hSym with hr | hr
  · exact List.mem_append_left _ (exists_mem_allRotsTwo hr)
  · exact List.mem_append_right _ (exists_mem_allRotsTwo hr)

/-- Computable check that `p` does NOT match `(c0, c1)` up to cyclic rotations, inversions, and
slot swap, using pre-expanded target rotation lists. -/
def notMatchesTargetOrbits (l0 : ℕ) (r0 : List WordTwo) (l1 : ℕ) (r1 : List WordTwo)
    (p : WordPair) : Bool :=
  !((memCycOrbit l0 r0 p.1 && memCycOrbit l1 r1 p.2) ||
    (memCycOrbit l1 r1 p.1 && memCycOrbit l0 r0 p.2))

/-- Check that every node in `tree` is cyclically disjoint from presentation pair `(w0, w1)`. -/
def checkTreeDisjointPair (tree : ValleyBST) (w0 w1 : WordTwo) : Bool :=
  let c0 := cycCoreTwo (wordReduce w0)
  let c1 := cycCoreTwo (wordReduce w1)
  forceNat c0.length fun l0 =>
  forceNat c1.length fun l1 =>
  let r0 := allRotsTwo c0 ++ allRotsTwo (invWord c0)
  let r1 := allRotsTwo c1 ++ allRotsTwo (invWord c1)
  checkTreeAll (notMatchesTargetOrbits l0 r0 l1 r1) tree

lemma not_matchesPairTwo_of_checkTreeDisjointPair {tree : ValleyBST}
    {P : BalancedPresentation 2} {w0 w1 : WordTwo}
    (hw0 : evalWord w0 = P 0) (hw1 : evalWord w1 = P 1)
    (hDisj : checkTreeDisjointPair tree w0 w1 = true) :
    ∀ {p : WordPair}, TreeContains tree p → ¬ MatchesPairTwo P p := by
  intro p hp hMatch
  unfold checkTreeDisjointPair at hDisj
  simp only [forceNat_eq] at hDisj
  have hNode := checkTreeAll_sound hDisj hp
  unfold notMatchesTargetOrbits at hNode
  have hc0 : (cycCore (P 0).toWord).map toLetTwo = cycCoreTwo (wordReduce w0) := by
    rw [← hw0, map_toLetTwo_cycCore, toWord_evalWord_map]
  have hc1 : (cycCore (P 1).toWord).map toLetTwo = cycCoreTwo (wordReduce w1) := by
    rw [← hw1, map_toLetTwo_cycCore, toWord_evalWord_map]
  unfold MatchesPairTwo at hMatch
  dsimp only at hMatch
  rw [hc0, hc1] at hMatch
  rcases hMatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [memCycOrbit_eq_true_of_isCycEquivTwo h1, memCycOrbit_eq_true_of_isCycEquivTwo h2] at hNode
    simp at hNode
  · rw [memCycOrbit_eq_true_of_isCycEquivTwo h1, memCycOrbit_eq_true_of_isCycEquivTwo h2] at hNode
    simp at hNode

private lemma checkDirectedNeighbors_step_sound {cap : ℕ} {tree : ValleyBST}
    {a b : WordTwo}
    (ha : a ≠ [] ∧ IsCyclicallyReduced (a.map ofLetTwo))
    (hb : b ≠ [] ∧ IsCyclicallyReduced (b.map ofLetTwo))
    (hShell : cap < a.length + 2 * b.length + 2)
    (hDir : checkDirectedNeighbors cap tree a b = true)
    {wMod wKeep : FreeGroup (Fin 2)}
    (hMod : IsCycEquivTwo a ((cycCore wMod.toWord).map toLetTwo))
    (hKeep : IsCycEquivTwo b ((cycCore wKeep.toWord).map toLetTwo))
    (hNewCap : (cycCore (wMod * wKeep).toWord).length + (cycCore wKeep.toWord).length ≤ cap) :
    ∃ q : WordPair, TreeContains tree q ∧
      ((IsCycEquivTwo q.1 ((cycCore (wMod * wKeep).toWord).map toLetTwo) ∧
        IsCycEquivTwo q.2 ((cycCore wKeep.toWord).map toLetTwo)) ∨
       (IsCycEquivTwo q.1 ((cycCore wKeep.toWord).map toLetTwo) ∧
        IsCycEquivTwo q.2 ((cycCore (wMod * wKeep).toWord).map toLetTwo))) := by
  let U₀ := cycCore wMod.toWord
  let V₀ := cycCore wKeep.toWord
  have hLenU₀ : U₀.length = a.length := by
    have := isCycEquivTwo_length hMod
    simpa [U₀] using this.symm
  have hLenV₀ : V₀.length = b.length := by
    have := isCycEquivTwo_length hKeep
    simpa [V₀] using this.symm
  have hU₀Ne : U₀ ≠ [] := by
    intro h0; apply ha.1; apply List.eq_nil_of_length_eq_zero; rw [← hLenU₀, h0]; rfl
  have hV₀Ne : V₀ ≠ [] := by
    intro h0; apply hb.1; apply List.eq_nil_of_length_eq_zero; rw [← hLenV₀, h0]; rfl
  rcases exists_conj_decomp_of_isReduced (FreeGroup.isReduced_toWord (x := wMod)) with
    ⟨t₁, ht₁Eq, hU₀Cyc, _⟩
  rcases exists_conj_decomp_of_isReduced (FreeGroup.isReduced_toWord (x := wKeep)) with
    ⟨t₂, ht₂Eq, hV₀Cyc, _⟩
  let g₁ := FreeGroup.mk t₁
  let g₂ := FreeGroup.mk t₂
  have hwModEq : wMod = g₁ * FreeGroup.mk U₀ * g₁⁻¹ := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := wMod), ht₁Eq]
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
  have hwKeepEq : wKeep = g₂ * FreeGroup.mk V₀ * g₂⁻¹ := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := wKeep), ht₂Eq]
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
  let z := g₁⁻¹ * g₂
  have hConjProd : g₁⁻¹ * (wMod * wKeep) * g₁ =
      FreeGroup.mk U₀ * (z * FreeGroup.mk V₀ * z⁻¹) := by
    dsimp only [z]
    conv_lhs => rw [hwModEq, hwKeepEq]
    group
  have hRotProd :
      IsCyclicRot (cycCore (wMod * wKeep).toWord)
        (cycCore (FreeGroup.mk U₀ * (z * FreeGroup.mk V₀ * z⁻¹)).toWord) := by
    rw [← hConjProd]
    have hC := isCyclicRot_cycCore_conj g₁⁻¹ (wMod * wKeep)
    rwa [inv_inv] at hC
  rcases shell_dichotomy_word hU₀Cyc hU₀Ne hV₀Cyc hV₀Ne z with
    ⟨U', V', hRotU', hRotV', hRotCore⟩ | hGeShell
  · -- Ordinary cyclic-rotation neighbor!
    have hMapRotCore :
        IsCyclicRot
          ((cycCore (FreeGroup.mk U' * FreeGroup.mk V').toWord).map toLetTwo)
          ((cycCore (wMod * wKeep).toWord).map toLetTwo) := by
      have hTr := isCyclicRot_trans hRotCore (isCyclicRot_symm hRotProd)
      rcases hTr with ⟨l₁, l₂, h1, h2⟩
      exact ⟨l₁.map toLetTwo, l₂.map toLetTwo,
        by rw [h1, List.map_append], by rw [h2, List.map_append]⟩
    have hModU' : IsCycEquivTwo a (U'.map toLetTwo) := by
      refine isCycEquivTwo_trans hMod (Or.inl ?_)
      rcases hRotU' with ⟨l₁, l₂, h1, h2⟩
      exact ⟨l₁.map toLetTwo, l₂.map toLetTwo,
        by rw [h1, List.map_append], by rw [h2, List.map_append]⟩
    have hKeepV' : IsCycEquivTwo b (V'.map toLetTwo) := by
      refine isCycEquivTwo_trans hKeep (Or.inl ?_)
      rcases hRotV' with ⟨l₁, l₂, h1, h2⟩
      exact ⟨l₁.map toLetTwo, l₂.map toLetTwo,
        by rw [h1, List.map_append], by rw [h2, List.map_append]⟩
    -- Reduce both orientations of IsCycEquivTwo a (U'.map toLetTwo) to IsCyclicRot a ua!
    have hExPair :
        ∃ (ua vb : WordTwo),
          IsCyclicRot a ua ∧ IsCycEquivTwo b vb ∧
          IsCycEquivTwo (cycCoreTwo (wordReduce (ua ++ vb)))
            ((cycCore (wMod * wKeep).toWord).map toLetTwo) := by
      rcases hModU' with hPos | hNeg
      · refine ⟨U'.map toLetTwo, V'.map toLetTwo, hPos, hKeepV', ?_⟩
        have hEqNW :
            (cycCore (FreeGroup.mk U' * FreeGroup.mk V').toWord).map toLetTwo =
              cycCoreTwo (wordReduce (U'.map toLetTwo ++ V'.map toLetTwo)) := by
          rw [FreeGroup.mul_mk, FreeGroup.toWord_mk, map_toLetTwo_cycCore,
            map_toLetTwo_reduce, List.map_append]
        rw [← hEqNW]
        exact Or.inl hMapRotCore
      · -- Subcase: IsCyclicRot (invWord a) (U'.map toLetTwo); invert & conjugate!
        let ua := (FreeGroup.invRev U').map toLetTwo
        let vb := (FreeGroup.invRev V').map toLetTwo
        have hRotA : IsCyclicRot a ua := by
          have h1 := isCyclicRot_invWord hNeg
          rw [invWord_invWord, ← map_toLetTwo_invRev] at h1
          exact h1
        have hEquivB : IsCycEquivTwo b vb := by
          dsimp only [vb]
          rw [map_toLetTwo_invRev]
          exact isCycEquivTwo_trans hKeepV' (isCycEquivTwo_invWord _)
        refine ⟨ua, vb, hRotA, hEquivB, ?_⟩
        let W := FreeGroup.mk U' * FreeGroup.mk V'
        have hWInvConj :
            (FreeGroup.mk V') * W⁻¹ * (FreeGroup.mk V')⁻¹ =
              FreeGroup.mk (FreeGroup.invRev U') * FreeGroup.mk (FreeGroup.invRev V') := by
          dsimp only [W]
          rw [← FreeGroup.inv_mk, ← FreeGroup.inv_mk]
          group
        have hRotInv :
            IsCyclicRot (cycCore W⁻¹.toWord)
              (cycCore (FreeGroup.mk (FreeGroup.invRev U') *
                FreeGroup.mk (FreeGroup.invRev V')).toWord) := by
          rw [← hWInvConj]
          exact isCyclicRot_cycCore_conj (FreeGroup.mk V') W⁻¹
        have hEqNW :
            (cycCore (FreeGroup.mk (FreeGroup.invRev U') *
              FreeGroup.mk (FreeGroup.invRev V')).toWord).map toLetTwo =
              cycCoreTwo (wordReduce (ua ++ vb)) := by
          rw [FreeGroup.mul_mk, FreeGroup.toWord_mk, map_toLetTwo_cycCore,
            map_toLetTwo_reduce, List.map_append]
        rw [← hEqNW]
        have hMapRotInv :
            IsCyclicRot
              ((cycCore W⁻¹.toWord).map toLetTwo)
              ((cycCore (FreeGroup.mk (FreeGroup.invRev U') *
                FreeGroup.mk (FreeGroup.invRev V')).toWord).map toLetTwo) := by
          rcases hRotInv with ⟨l₁, l₂, h1, h2⟩
          exact ⟨l₁.map toLetTwo, l₂.map toLetTwo,
            by rw [h1, List.map_append], by rw [h2, List.map_append]⟩
        rw [cycCore_toWord_inv, map_toLetTwo_invRev] at hMapRotInv
        exact isCycEquivTwo_trans
          (isCycEquivTwo_symm (Or.inr hMapRotInv))
          (Or.inl hMapRotCore)
    rcases hExPair with ⟨ua, vb, hRotUA, hEqVB, hEquivNW⟩
    have hMemUA : (ua, ua.reverse) ∈ (allRotsTwo a).map (fun u => (u, u.reverse)) :=
      List.mem_map.mpr ⟨ua, exists_mem_allRotsTwo hRotUA, rfl⟩
    have hMemVB : (vb, vb.reverse) ∈
        (allRotsTwo b ++ allRotsTwo (invWord b)).map (fun v => (v, v.reverse)) := by
      refine List.mem_map.mpr ⟨vb, ?_, rfl⟩
      rcases hEqVB with hB1 | hB2
      · exact List.mem_append_left _ (exists_mem_allRotsTwo hB1)
      · exact List.mem_append_right _ (exists_mem_allRotsTwo hB2)
    unfold checkDirectedNeighbors at hDir
    simp only [forceNat_eq, forceWordKey_eq, checkDirBody] at hDir
    rw [List.all_eq_true] at hDir
    have hStepUA := hDir (ua, ua.reverse) hMemUA
    dsimp only at hStepUA
    rw [List.all_eq_true] at hStepUA
    have hStepVB := hStepUA (vb, vb.reverse) hMemVB
    dsimp only at hStepVB
    rw [skipByForcedCancel_eq] at hStepVB
    let c1 := countCancelTwo ua.reverse vb
    let c2 := countCancelTwo vb.reverse ua
    change (match Nat.ble (c1 + c2 + 1) a.length &&
          Nat.ble (c1 + c2 + 1) b.length &&
          Nat.ble (cap + 1 + 2 * (c1 + c2)) (a.length + 2 * b.length) with
      | true => true
      | false =>
        checkForcedNW (Nat.succ cap) b.length tree (canonWordKey b)
          (cycCoreTwo (wordReduce (ua ++ vb)))) = true at hStepVB
    cases hSC :
        (Nat.ble (c1 + c2 + 1) a.length &&
         Nat.ble (c1 + c2 + 1) b.length &&
         Nat.ble (cap + 1 + 2 * (c1 + c2)) (a.length + 2 * b.length)) with
    | true =>
      exfalso
      rcases Bool.and_eq_true_iff.mp hSC with ⟨hSC1, hCapB⟩
      rcases Bool.and_eq_true_iff.mp hSC1 with ⟨hLtAB, hLtBB⟩
      have hLtA0 : c1 + c2 + 1 ≤ a.length := Nat.le_of_ble_eq_true hLtAB
      have hLtB0 : c1 + c2 + 1 ≤ b.length := Nat.le_of_ble_eq_true hLtBB
      have hGtCap : cap + 1 + 2 * (c1 + c2) ≤ a.length + 2 * b.length :=
        Nat.le_of_ble_eq_true hCapB
      have hUALen : ua.length = a.length := (isCyclicRot_length hRotUA).symm
      have hVBLen : vb.length = b.length := (isCycEquivTwo_length hEqVB).symm
      have hCycUA : IsCyclicallyReduced (ua.map ofLetTwo) :=
        isCyclicallyReduced_of_isCyclicRot ha.2 (by
          rcases hRotUA with ⟨l₁, l₂, h1, h2⟩
          exact ⟨l₁.map ofLetTwo, l₂.map ofLetTwo,
            by rw [h1, List.map_append], by rw [h2, List.map_append]⟩)
      have hCycVB : IsCyclicallyReduced (vb.map ofLetTwo) := by
        rcases hEqVB with hB1 | hB2
        · exact isCyclicallyReduced_of_isCyclicRot hb.2 (by
            rcases hB1 with ⟨l₁, l₂, h1, h2⟩
            exact ⟨l₁.map ofLetTwo, l₂.map ofLetTwo,
              by rw [h1, List.map_append], by rw [h2, List.map_append]⟩)
        · have hInvCyc := isCyclicallyReduced_invRev hb.2
          have hInvEq : FreeGroup.invRev (b.map ofLetTwo) = (invWord b).map ofLetTwo := by
            apply (List.map_injective_iff.mpr toLetTwo_injective)
            rw [map_toLetTwo_invRev, map_toLetTwo_ofLetTwo, map_toLetTwo_ofLetTwo]
          rw [hInvEq] at hInvCyc
          exact isCyclicallyReduced_of_isCyclicRot hInvCyc (by
            rcases hB2 with ⟨l₁, l₂, h1, h2⟩
            exact ⟨l₁.map ofLetTwo, l₂.map ofLetTwo,
              by rw [h1, List.map_append], by rw [h2, List.map_append]⟩)
      have hExactLen := cycCoreTwo_wordReduce_length_of_countCancelTwo
        hCycUA.1 hCycVB.1
        (by change c1 + c2 < ua.length; omega)
        (by change c1 + c2 < vb.length; omega)
      have hNWLen :
          (cycCore (wMod * wKeep).toWord).length =
            a.length + b.length - 2 * (c1 + c2) := by
        have hl := (isCycEquivTwo_length hEquivNW).symm
        rw [List.length_map, hExactLen, hUALen, hVBLen] at hl
        exact hl
      dsimp only [U₀, V₀] at hLenU₀ hLenV₀
      omega
    | false =>
      rw [hSC] at hStepVB
      dsimp only at hStepVB
      let nw := cycCoreTwo (wordReduce (ua ++ vb))
      change checkForcedNW (cap + 1) b.length tree (canonWordKey b) nw = true at hStepVB
      rw [checkForcedNW_eq] at hStepVB
      have hNWLenEq : nw.length = (cycCore (wMod * wKeep).toWord).length := by
        have hl := isCycEquivTwo_length hEquivNW
        simpa [nw] using hl
      dsimp only [V₀] at hLenV₀
      cases hGtB : Nat.ble (cap + 1) (nw.length + b.length) with
      | true =>
        exfalso
        have hLt : cap + 1 ≤ nw.length + b.length := Nat.le_of_ble_eq_true hGtB
        omega
      | false =>
        rw [hGtB] at hStepVB
        dsimp only at hStepVB
        have hNWCycId : cycCoreTwo nw = nw := by
          have hRedW : FreeGroup.IsReduced ((wordReduce (ua ++ vb)).map ofLetTwo) := by
            have hEqR : (wordReduce (ua ++ vb)).map ofLetTwo =
                FreeGroup.reduce ((ua ++ vb).map ofLetTwo) := by
              apply (List.map_injective_iff.mpr toLetTwo_injective)
              rw [map_toLetTwo_reduce, map_toLetTwo_ofLetTwo, map_toLetTwo_ofLetTwo]
            rw [hEqR, ← FreeGroup.toWord_mk]
            exact FreeGroup.isReduced_toWord
          rcases exists_conj_decomp_of_isReduced hRedW with ⟨_, _, hCycCore, _⟩
          have hNWMap : nw = (cycCore ((wordReduce (ua ++ vb)).map ofLetTwo)).map toLetTwo := by
            dsimp only [nw]
            rw [map_toLetTwo_cycCore, map_toLetTwo_ofLetTwo]
          have hIdem :
              cycCore (cycCore ((wordReduce (ua ++ vb)).map ofLetTwo)) =
                cycCore ((wordReduce (ua ++ vb)).map ofLetTwo) :=
            cycReduce_eq_self hCycCore.2 _
          rw [hNWMap, ← map_toLetTwo_cycCore, hIdem]
        have hPairEq : orderPairKey (canonFromCoreKey nw) (canonWordKey b) = canonPairKey nw b := by
          unfold canonPairKey canonWordKey
          rw [hNWCycId]
        rw [hPairEq] at hStepVB
        have hTreeMem : TreeContains tree (canonPairTwo nw b) :=
          bstMem_implies_treeContains hStepVB
        refine ⟨canonPairTwo nw b, hTreeMem, ?_⟩
        have hCanonNW : IsCycEquivTwo (canonWordTwo nw) ((cycCore (wMod * wKeep).toWord).map toLetTwo) :=
          isCycEquivTwo_trans (isCycEquivTwo_canonWordTwo_cycCore nw hNWCycId) hEquivNW
        have hBCycId : cycCoreTwo b = b := by
          conv_lhs => rw [← map_toLetTwo_ofLetTwo b, ← map_toLetTwo_cycCore]
          have hIdemB : cycCore (b.map ofLetTwo) = b.map ofLetTwo :=
            cycReduce_eq_self hb.2.2 _
          rw [hIdemB, map_toLetTwo_ofLetTwo]
        have hCanonB : IsCycEquivTwo (canonWordTwo b) ((cycCore wKeep.toWord).map toLetTwo) :=
          isCycEquivTwo_trans (isCycEquivTwo_canonWordTwo_cycCore b hBCycId) hKeep
        unfold canonPairTwo canonPairKey orderPairKey
        cases Nat.ble (canonWordKey nw).2 (canonWordKey b).2
        · exact Or.inr ⟨hCanonB, hCanonNW⟩
        · exact Or.inl ⟨hCanonNW, hCanonB⟩
  · -- Shell case: length exceeds cap, contradiction!
    exfalso
    rw [← isCyclicRot_length hRotProd] at hGeShell
    dsimp only [U₀, V₀] at hLenU₀ hLenV₀ hGeShell
    omega

/-- **Single-Step Closed-Valley Invariance Theorem**:
If `checkClosedCyclicValley cap tree = true`, `P` matches a node in `tree`, `ACStep P Q`, and
`cycTotalLen Q ≤ cap`, then `Q` also matches a node in `tree`. -/
theorem valley_closed_step {cap : ℕ} {tree : ValleyBST}
    (hClosed : checkClosedCyclicValley cap tree = true)
    {P Q : BalancedPresentation 2} {p : WordPair}
    (hpMem : TreeContains tree p) (hMatch : MatchesPairTwo P p)
    (hs : ACStep P Q) (hQCap : cycTotalLen Q ≤ cap) :
    ∃ q : WordPair, TreeContains tree q ∧ MatchesPairTwo Q q := by
  have hTreeAll : checkTreeAll (checkValleyNode cap tree) tree = true := by
    cases tree with
    | leaf => exact False.elim hpMem
    | node _ _ _ _ => exact hClosed
  have hNode := checkTreeAll_sound hTreeAll hpMem
  unfold checkValleyNode at hNode
  simp only [forceNat_eq] at hNode
  rcases Bool.and_eq_true_iff.mp hNode with ⟨hCycs, hBody⟩
  rcases Bool.and_eq_true_iff.mp hCycs with ⟨hCyc1B, hCyc2B⟩
  rcases Bool.and_eq_true_iff.mp hBody with ⟨hN1, hDir21⟩
  rcases Bool.and_eq_true_iff.mp hN1 with ⟨hN2, hDir12⟩
  rcases Bool.and_eq_true_iff.mp hN2 with ⟨hN3, hShell2⟩
  rcases Bool.and_eq_true_iff.mp hN3 with ⟨_, hShell1⟩
  have hCyc1 := isCyclicallyReduced_of_bool hCyc1B
  have hCyc2 := isCyclicallyReduced_of_bool hCyc2B
  have hSh1 : cap < p.1.length + 2 * p.2.length + 2 := by
    have h := Nat.le_of_ble_eq_true hShell1
    change cap + 1 ≤ (p.1.length + (p.2.length + p.2.length)) + 2 at h
    omega
  have hSh2 : cap < p.2.length + 2 * p.1.length + 2 := by
    have h := Nat.le_of_ble_eq_true hShell2
    change cap + 1 ≤ (p.2.length + (p.1.length + p.1.length)) + 2 at h
    omega
  cases hs with
  | invert i =>
    refine ⟨p, hpMem, ?_⟩
    fin_cases i
    · change MatchesPairTwo (updateRelator P 0 (P 0)⁻¹) p
      have hInv0 : (cycCore (updateRelator P 0 (P 0)⁻¹ 0).toWord).map toLetTwo =
          invWord ((cycCore (P 0).toWord).map toLetTwo) := by
        rw [updateRelator_same, cycCore_toWord_inv, map_toLetTwo_invRev]
      have hSame1 : updateRelator P 0 (P 0)⁻¹ 1 = P 1 :=
        updateRelator_other P (P 0)⁻¹ (by decide)
      unfold MatchesPairTwo at hMatch ⊢
      dsimp only at hMatch ⊢
      rw [hInv0, hSame1]
      rcases hMatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨isCycEquivTwo_trans h1 (isCycEquivTwo_invWord _), h2⟩
      · exact Or.inr ⟨h1, isCycEquivTwo_trans h2 (isCycEquivTwo_invWord _)⟩
    · change MatchesPairTwo (updateRelator P 1 (P 1)⁻¹) p
      have hInv1 : (cycCore (updateRelator P 1 (P 1)⁻¹ 1).toWord).map toLetTwo =
          invWord ((cycCore (P 1).toWord).map toLetTwo) := by
        rw [updateRelator_same, cycCore_toWord_inv, map_toLetTwo_invRev]
      have hSame0 : updateRelator P 1 (P 1)⁻¹ 0 = P 0 :=
        updateRelator_other P (P 1)⁻¹ (by decide)
      unfold MatchesPairTwo at hMatch ⊢
      dsimp only at hMatch ⊢
      rw [hInv1, hSame0]
      rcases hMatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, isCycEquivTwo_trans h2 (isCycEquivTwo_invWord _)⟩
      · exact Or.inr ⟨isCycEquivTwo_trans h1 (isCycEquivTwo_invWord _), h2⟩
  | conjGen i k sgn =>
    refine ⟨p, hpMem, ?_⟩
    fin_cases i
    · change MatchesPairTwo
        (updateRelator P 0 (signedGen k sgn * P 0 * (signedGen k sgn)⁻¹)) p
      have hRot0 :
          IsCyclicRot ((cycCore (P 0).toWord).map toLetTwo)
            ((cycCore (updateRelator P 0 (signedGen k sgn * P 0 * (signedGen k sgn)⁻¹) 0).toWord).map
              toLetTwo) := by
        rw [updateRelator_same]
        rcases isCyclicRot_cycCore_conj (signedGen k sgn) (P 0) with ⟨l₁, l₂, h1, h2⟩
        exact ⟨l₁.map toLetTwo, l₂.map toLetTwo,
          by rw [h1, List.map_append], by rw [h2, List.map_append]⟩
      have hSame1 : updateRelator P 0 (signedGen k sgn * P 0 * (signedGen k sgn)⁻¹) 1 = P 1 :=
        updateRelator_other P _ (by decide)
      unfold MatchesPairTwo at hMatch ⊢
      dsimp only at hMatch ⊢
      rw [hSame1]
      rcases hMatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨isCycEquivTwo_trans h1 (Or.inl hRot0), h2⟩
      · exact Or.inr ⟨h1, isCycEquivTwo_trans h2 (Or.inl hRot0)⟩
    · change MatchesPairTwo
        (updateRelator P 1 (signedGen k sgn * P 1 * (signedGen k sgn)⁻¹)) p
      have hRot1 :
          IsCyclicRot ((cycCore (P 1).toWord).map toLetTwo)
            ((cycCore (updateRelator P 1 (signedGen k sgn * P 1 * (signedGen k sgn)⁻¹) 1).toWord).map
              toLetTwo) := by
        rw [updateRelator_same]
        rcases isCyclicRot_cycCore_conj (signedGen k sgn) (P 1) with ⟨l₁, l₂, h1, h2⟩
        exact ⟨l₁.map toLetTwo, l₂.map toLetTwo,
          by rw [h1, List.map_append], by rw [h2, List.map_append]⟩
      have hSame0 : updateRelator P 1 (signedGen k sgn * P 1 * (signedGen k sgn)⁻¹) 0 = P 0 :=
        updateRelator_other P _ (by decide)
      unfold MatchesPairTwo at hMatch ⊢
      dsimp only at hMatch ⊢
      rw [hSame0]
      rcases hMatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, isCycEquivTwo_trans h2 (Or.inl hRot1)⟩
      · exact Or.inr ⟨isCycEquivTwo_trans h1 (Or.inl hRot1), h2⟩
  | mulRight i j hij =>
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · -- i = 0, j = 1: slot 0 becomes P 0 * P 1, slot 1 stays P 1
      change cycTotalLen (updateRelator P 0 (P 0 * P 1)) ≤ cap at hQCap
      change ∃ q : WordPair, TreeContains tree q ∧
        MatchesPairTwo (updateRelator P 0 (P 0 * P 1)) q
      have hUpd0 : updateRelator P 0 (P 0 * P 1) 0 = P 0 * P 1 := updateRelator_same P 0 _
      have hUpd1 : updateRelator P 0 (P 0 * P 1) 1 = P 1 :=
        updateRelator_other P _ (by decide)
      rw [cycTotalLen_two, hUpd0, hUpd1] at hQCap
      rcases hMatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases checkDirectedNeighbors_step_sound hCyc1 hCyc2 hSh1 hDir12 h1 h2 hQCap with
          ⟨q, hqMem, hqMatch⟩
        refine ⟨q, hqMem, ?_⟩
        unfold MatchesPairTwo; dsimp only; rwa [hUpd0, hUpd1]
      · rcases checkDirectedNeighbors_step_sound hCyc2 hCyc1 hSh2 hDir21 h2 h1 hQCap with
          ⟨q, hqMem, hqMatch⟩
        refine ⟨q, hqMem, ?_⟩
        unfold MatchesPairTwo; dsimp only; rwa [hUpd0, hUpd1]
    · -- i = 1, j = 0: slot 1 becomes P 1 * P 0, slot 0 stays P 0
      change cycTotalLen (updateRelator P 1 (P 1 * P 0)) ≤ cap at hQCap
      change ∃ q : WordPair, TreeContains tree q ∧
        MatchesPairTwo (updateRelator P 1 (P 1 * P 0)) q
      have hUpd1 : updateRelator P 1 (P 1 * P 0) 1 = P 1 * P 0 := updateRelator_same P 1 _
      have hUpd0 : updateRelator P 1 (P 1 * P 0) 0 = P 0 :=
        updateRelator_other P _ (by decide)
      rw [cycTotalLen_two, hUpd0, hUpd1, Nat.add_comm] at hQCap
      rcases hMatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases checkDirectedNeighbors_step_sound hCyc2 hCyc1 hSh2 hDir21 h2 h1 hQCap with
          ⟨q, hqMem, hqMatch⟩
        refine ⟨q, hqMem, ?_⟩
        unfold MatchesPairTwo; dsimp only; rw [hUpd0, hUpd1]
        rcases hqMatch with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inr ⟨ha, hb⟩
        · exact Or.inl ⟨ha, hb⟩
      · rcases checkDirectedNeighbors_step_sound hCyc1 hCyc2 hSh1 hDir12 h1 h2 hQCap with
          ⟨q, hqMem, hqMatch⟩
        refine ⟨q, hqMem, ?_⟩
        unfold MatchesPairTwo; dsimp only; rw [hUpd0, hUpd1]
        rcases hqMatch with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inr ⟨ha, hb⟩
        · exact Or.inl ⟨ha, hb⟩
    · exact absurd rfl hij

/-- **Master Pure-Kernel Closed-Valley Peak Lower Bound Theorem**:
If `checkClosedCyclicValley cap tree = true`, `P` matches a node in `tree`, and `tree` is
disjoint from `Q`, then **`¬ ACEquivBoundedCyclic cap P Q`** (and hence
**`¬ ACEquivBoundedRaw cap P Q`**): **every** unrestricted rank-2 `ACEquiv` path in
`FreeGroup (Fin 2)` from `P` to `Q` must attain cyclic total length `≥ cap + 1` (and raw reduced
total length `≥ cap + 1`). -/
theorem not_acEquivBoundedCyclic_of_closedValley {cap : ℕ} {tree : ValleyBST}
    (hClosed : checkClosedCyclicValley cap tree = true)
    {P Q : BalancedPresentation 2}
    {pInit : WordPair} (hpInit : TreeContains tree pInit) (hMatchP : MatchesPairTwo P pInit)
    (hDisjQ : ∀ {p : WordPair}, TreeContains tree p → ¬ MatchesPairTwo Q p) :
    ¬ ACEquivBoundedCyclic cap P Q := by
  intro hPath
  have hProp : ∀ {A B : BalancedPresentation 2},
      ACEquivBoundedCyclic cap A B →
      (∃ p : WordPair, TreeContains tree p ∧ MatchesPairTwo A p) →
      (∃ q : WordPair, TreeContains tree q ∧ MatchesPairTwo B q) := by
    intro A B hAB
    induction hAB with
    | refl _ _ => exact id
    | @step X Y Z _ hs hYZ ih =>
      rintro ⟨pX, hpXMem, hMatchX⟩
      have hYCap : cycTotalLen Y ≤ cap := by
        cases hYZ with
        | refl _ hY => exact hY
        | step hY _ _ => exact hY
      exact ih (valley_closed_step hClosed hpXMem hMatchX hs hYCap)
  rcases hProp hPath ⟨pInit, hpInit, hMatchP⟩ with ⟨qQ, hqQMem, hMatchQ⟩
  exact hDisjQ hqQMem hMatchQ

/-- Compact base-4 decoder `(len1, code1, len2, code2) ↦ WordPair` for succinct valley certificates. -/
def decodeLetTwo : ℕ → LetterTwo
  | 0 => letX
  | 1 => letXi
  | 2 => letY
  | _ => letYi

def decodeWordTwo : ℕ → ℕ → WordTwo
  | 0, _ => []
  | n + 1, code => decodeLetTwo (code % 4) :: decodeWordTwo n (code / 4)

/-- Check that presentation `(w0, w1)` starts inside `tree` (its canonical cyclic pair is in `tree`). -/
def checkPairInTree (tree : ValleyBST) (w0 w1 : WordTwo) : Bool :=
  let c0 := cycCoreTwo (wordReduce w0)
  let c1 := cycCoreTwo (wordReduce w1)
  isCycReducedNonEmptyTwo c0 &&
  isCycReducedNonEmptyTwo c1 &&
  let pq := canonPairKey c0 c1
  bstMem tree pq.1 pq.2

lemma exists_matchesPairTwo_of_checkPairInTree {tree : ValleyBST}
    {P : BalancedPresentation 2} {w0 w1 : WordTwo}
    (hw0 : evalWord w0 = P 0) (hw1 : evalWord w1 = P 1)
    (hIn : checkPairInTree tree w0 w1 = true) :
    ∃ p : WordPair, TreeContains tree p ∧ MatchesPairTwo P p := by
  unfold checkPairInTree at hIn
  rcases Bool.and_eq_true_iff.mp hIn with ⟨h12, hMem⟩
  rcases Bool.and_eq_true_iff.mp h12 with ⟨hC0B, hC1B⟩
  let c0 := cycCoreTwo (wordReduce w0)
  let c1 := cycCoreTwo (wordReduce w1)
  have hC0 := isCyclicallyReduced_of_bool hC0B
  have hC1 := isCyclicallyReduced_of_bool hC1B
  have hc0Id : cycCoreTwo c0 = c0 := by
    have hId : (c0.map ofLetTwo).map toLetTwo = c0 := by
      induction c0 with | nil => rfl | cons _ _ ih => simp [ih]
    conv_lhs => rw [← hId, ← map_toLetTwo_cycCore]
    unfold cycCore
    rw [cycReduce_eq_self hC0.2.2, hId]
  have hc1Id : cycCoreTwo c1 = c1 := by
    have hId : (c1.map ofLetTwo).map toLetTwo = c1 := by
      induction c1 with | nil => rfl | cons _ _ ih => simp [ih]
    conv_lhs => rw [← hId, ← map_toLetTwo_cycCore]
    unfold cycCore
    rw [cycReduce_eq_self hC1.2.2, hId]
  have hEq0 : (cycCore (P 0).toWord).map toLetTwo = c0 := by
    rw [← hw0, map_toLetTwo_cycCore, toWord_evalWord_map]
  have hEq1 : (cycCore (P 1).toWord).map toLetTwo = c1 := by
    rw [← hw1, map_toLetTwo_cycCore, toWord_evalWord_map]
  refine ⟨canonPairTwo c0 c1, bstMem_implies_treeContains hMem, ?_⟩
  unfold MatchesPairTwo canonPairTwo canonPairKey orderPairKey
  dsimp only
  rw [hEq0, hEq1]
  have hCan0 := isCycEquivTwo_canonWordTwo_cycCore c0 hc0Id
  have hCan1 := isCycEquivTwo_canonWordTwo_cycCore c1 hc1Id
  cases Nat.ble (canonWordKey c0).2 (canonWordKey c1).2
  · exact Or.inr ⟨hCan1, hCan0⟩
  · exact Or.inl ⟨hCan0, hCan1⟩

lemma checkTreeAll_node {pred : WordPair → Bool} {l r : ValleyBST} {k : ℕ} {x : WordPair}
    (hx : pred x = true) (hl : checkTreeAll pred l = true) (hr : checkTreeAll pred r = true) :
    checkTreeAll pred (.node l k x r) = true := by
  simp [checkTreeAll, hx, hl, hr]

/-- High-level pure-kernel valley separation wrapper combining `checkClosedCyclicValley`,
`checkPairInTree`, and `checkTreeDisjointPair`. -/
theorem not_acEquivBoundedCyclic_of_valleyCert
    {cap : ℕ} {tree : ValleyBST}
    (hClosed : checkClosedCyclicValley cap tree = true)
    {P Q : BalancedPresentation 2}
    {p0 p1 q0 q1 : WordTwo}
    (hp0 : evalWord p0 = P 0) (hp1 : evalWord p1 = P 1)
    (hIn : checkPairInTree tree p0 p1 = true)
    (hq0 : evalWord q0 = Q 0) (hq1 : evalWord q1 = Q 1)
    (hDisj : checkTreeDisjointPair tree q0 q1 = true) :
    ¬ ACEquivBoundedCyclic cap P Q := by
  rcases exists_matchesPairTwo_of_checkPairInTree hp0 hp1 hIn with ⟨pInit, hpInit, hMatchP⟩
  exact not_acEquivBoundedCyclic_of_closedValley hClosed hpInit hMatchP
    (not_matchesPairTwo_of_checkTreeDisjointPair hq0 hq1 hDisj)

theorem not_acEquivBoundedRaw_of_not_boundedCyclic {r : ℕ} {cap : ℕ}
    {P Q : BalancedPresentation r}
    (h : ¬ ACEquivBoundedCyclic cap P Q) :
    ¬ ACEquivBoundedRaw cap P Q :=
  fun hRaw => h (acEquivBoundedCyclic_of_acEquivBoundedRaw hRaw)

end TruthMines.AndrewsCurtisConjecture
