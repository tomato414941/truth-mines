-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.QuarticPermutationRelation
public import TruthMines.Core.NumberTheory.Arith.Artin.ActualGaloisPermutation
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory
public import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
public import TruthMines.ZetaMultiplicity.RelativeOrders
public import TruthMines.ZetaMultiplicity.Continuation

/-!
# Nonnormal quartic Dedekind divisibility

The permutation-character identity is applied to the actual absolute
Galois action on four cosets. Its index-two differences are realized by
genuine quadratic extensions of intermediate number fields, hence by
holomorphic Hecke L-functions. This argument does not use Artin
holomorphy as an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Arith.CFT
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open TruthMines.ZetaMultiplicity Artin NumberField Set Filter
open scoped BigOperators Classical Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

variable {F E : IntermediateField ℚ ℂ} [NumberField F] [NumberField E]

private def quarticPermHom (U : Subgroup (GK F)) (e : (GK F ⧸ U) ≃ Fin 4) :
    GK F →* Equiv.Perm (Fin 4) where
  toFun g := e.permCongr (MulAction.toPermHom (GK F) (GK F ⧸ U) g)
  map_one' := by ext i; simp [Equiv.permCongr_def]
  map_mul' g h := by ext i; simp [Equiv.permCongr_def, mul_smul]

omit [NumberField F] in
private theorem quarticPermHom_apply (U : Subgroup (GK F))
    (e : (GK F ⧸ U) ≃ Fin 4) (g : GK F) (i : Fin 4) :
    quarticPermHom U e g i = e (g • e.symm i) := rfl

omit [NumberField F] in
private theorem quarticPermHom_ker (U : Subgroup (GK F))
    (e : (GK F ⧸ U) ≃ Fin 4) : (quarticPermHom U e).ker = U.normalCore := by
  rw [Subgroup.normalCore_eq_ker]
  ext g
  simp only [MonoidHom.mem_ker]
  constructor
  · intro h
    ext a
    have hh := congrArg (fun p : Equiv.Perm (Fin 4) => p (e a)) h
    change g • a = a
    apply e.injective
    simpa [quarticPermHom_apply] using hh
  · intro h
    ext i
    rw [quarticPermHom_apply]
    have hh := congrArg (fun p : Equiv.Perm (GK F ⧸ U) => p (e.symm i)) h
    change g • e.symm i = e.symm i at hh
    rw [hh, e.apply_symm_apply]
    rfl

omit [NumberField F] in
private theorem quarticPermHom_transitive (U : Subgroup (GK F))
    (e : (GK F ⧸ U) ≃ Fin 4) :
    ∀ i : Fin 4, ∃ g ∈ (quarticPermHom U e).range, g 0 = i := by
  intro i
  obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective (s := U) (e.symm i)
  obtain ⟨h,hh⟩ := QuotientGroup.mk_surjective (s := U) (e.symm 0)
  refine ⟨quarticPermHom U e (g*h⁻¹), ⟨_,rfl⟩, ?_⟩
  rw [quarticPermHom_apply]
  calc
    e ((g * h⁻¹) • e.symm 0) = e (e.symm i) := by
      apply congrArg e
      rw [← hh, ← hg]
      change QuotientGroup.mk (s := U) ((g * h⁻¹) * h) = QuotientGroup.mk (s := U) g
      simp
    _ = i := e.apply_symm_apply i

omit [NumberField F] in
private theorem finitePerm_fixed_eq (U : Subgroup (GK F))
    (e : (GK F ⧸ U) ≃ Fin 4) (g : GK F) :
    Nat.card {a : GK F ⧸ U // g • a = a} =
      (Finset.univ.filter (fun i : Fin 4 => quarticPermHom U e g i = i)).card := by
  classical
  let E' : {a : GK F ⧸ U // g • a = a} ≃
      {i : Fin 4 // quarticPermHom U e g i = i} := {
    toFun a := ⟨e a.1,by rw [quarticPermHom_apply,e.symm_apply_apply,a.2]⟩
    invFun i := ⟨e.symm i.1, e.injective (by simpa [quarticPermHom_apply] using i.2)⟩
    left_inv := by intro a; exact Subtype.ext (e.symm_apply_apply a.1)
    right_inv := by intro i; exact Subtype.ext (e.apply_symm_apply i.1) }
  rw [Nat.card_congr E',Nat.card_eq_fintype_card,Fintype.card_subtype]

omit [NumberField F] in
private theorem isOpen_comap_of_kernel {G : Type*} [Group G] (π : GK F →* G)
    (hker : IsOpen (π.ker : Set (GK F))) (H : Subgroup G) :
    IsOpen (H.comap π : Set (GK F)) := by
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  refine Filter.mem_of_superset (hker.mem_nhds (π.ker.one_mem)) ?_
  intro x hx
  change π x ∈ H
  rw [MonoidHom.mem_ker.mp hx]
  exact H.one_mem

omit [NumberField F] in
/-- Relative indices of two actual inverse-image subgroups transfer to the
Galois group of the corresponding genuine intermediate extension. -/
private theorem relativeGK_index_of_comap {G : Type*} [Group G]
    (π : GK F →* G) (hπ : Function.Surjective π)
    {H J : Subgroup G} (hJH : J ≤ H)
    {A B : IntermediateField ℚ ℂ} [NumberField A] [NumberField B]
    (hFA : F ≤ A) (hFB : F ≤ B)
    (hA : GKrel F A = H.comap π) (hB : GKrel F B = J.comap π) :
    A ≤ B ∧ (GKrel A B).index = J.relIndex H := by
  have hAB : A ≤ B := (GKrel_le_iff hFB).mp (by
    rw [hA,hB]
    exact Subgroup.comap_mono hJH)
  let p : GK A →* H := (π.comp (inclusion_GK hFA)).codRestrict H (fun a => by
    change inclusion_GK hFA a ∈ H.comap π
    rw [← hA]
    exact a.2)
  have hp : Function.Surjective p := by
    intro x
    obtain ⟨g,hg⟩ := hπ x.1
    have hg' : g ∈ GKrel F A := by
      rw [hA]
      change π g ∈ H
      rw [hg]
      exact x.2
    exact ⟨⟨g.1,hg'⟩,Subtype.ext hg⟩
  have hrel : GKrel A B = (J.subgroupOf H).comap p := by
    ext a
    change (a.val ∈ GK B) ↔ (π (inclusion_GK hFA a) ∈ J)
    change _ ↔ inclusion_GK hFA a ∈ J.comap π
    rw [← hB]
    rfl
  exact ⟨hAB,by rw [hrel, Subgroup.index_comap_of_surjective _ hp]; rfl⟩

/-- The quartic augmentation character implies the Dedekind-zeta order
inequality at every point other than the common simple pole. The base
field may be any number field, and no normality of the quartic field is
required. -/
theorem quartic_relative_zetaOrder_le (hFE : F ≤ E)
    (hrank : letI := incAlg hFE; Module.finrank F E = 4)
    {s : ℂ} (hs : s ≠ 1) :
    zetaOrder F s ≤ zetaOrder E s := by
  classical
  let := classFieldTheory
  let := Thesis.assemblyStepLTheory.{0}
  let := Artin.Euler.theory
  let U := GKrel F E
  have hU := isOpen_GKrel (K := F) (L := E)
  have hcard : U.index = 4 := (index_GKrel hFE).trans hrank
  let : U.FiniteIndex := ⟨by rw [hcard]; decide⟩
  let : Fintype (GK F ⧸ U) := Fintype.ofFinite _
  let e : (GK F ⧸ U) ≃ Fin 4 := Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index, hcard, Fintype.card_fin])
  let f := quarticPermHom U e
  let G := f.range
  let π : GK F →* G := f.rangeRestrict
  have hπ : Function.Surjective π := f.rangeRestrict_surjective
  have hker : IsOpen (π.ker : Set (GK F)) := by
    rw [show π.ker = f.ker from MonoidHom.ker_rangeRestrict f, quarticPermHom_ker]
    exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.normalCore_isClosed isClosed_GKrel)
  obtain ⟨I,fI,H,J,hrel,hchar⟩ :=
    quartic_permutation_relation G (quarticPermHom_transitive U e)
  let := fI
  have hcH (i : I) : IsOpen ((H i).comap π : Set (GK F)) := isOpen_comap_of_kernel π hker _
  have hcJ (i : I) : IsOpen ((J i).comap π : Set (GK F)) := isOpen_comap_of_kernel π hker _
  choose A hNA hFA hA using fun i => exists_GKrel_eq ((H i).comap π) (hcH i)
  choose B hNB hFB hB using fun i => exists_GKrel_eq ((J i).comap π) (hcJ i)
  let (i : I) : NumberField (A i) := hNA i
  let (i : I) : NumberField (B i) := hNB i
  have hquad (i : I) : zetaOrder (A i) s ≤ zetaOrder (B i) s := by
    obtain ⟨hAB,hidx⟩ := relativeGK_index_of_comap π hπ (hrel i).1
      (hFA i) (hFB i) (hA i) (hB i)
    rw [(hrel i).2] at hidx
    exact quadratic hAB hidx hs
  let P := Artin.perm qbar hU
  let T := Artin.triv qbar (GK F)
  let PH (i : I) := Artin.perm qbar (isOpen_GKrel (K := F) (L := A i))
  let PJ (i : I) := Artin.perm qbar (isOpen_GKrel (K := F) (L := B i))
  have hrep : (P.prod (Artin.directSum PH)).character =
      (T.prod (Artin.directSum PJ)).character := by
    funext g
    simp only [Artin.character_prod, Artin.character_directSum, Pi.add_apply, Finset.sum_apply]
    have hT : T.character g = 1 := by
      dsimp only [T]
      rw [Artin.character_triv]
      rfl
    rw [hT]
    have he : P.character g =
        ((Finset.univ.filter (fun i : Fin 4 => f g i = i)).card : qbar) := by
      dsimp only [P]
      rw [Artin.character_perm, finitePerm_fixed_eq U e g]
    have hH (i : I) : (PH i).character g = (CosetFixedPoints.fixed (π g) (H i) : qbar) :=
      permutationCharacter_of_comap π hπ (H i) (hA i) g
    have hJ (i : I) : (PJ i).character g = (CosetFixedPoints.fixed (π g) (J i) : qbar) :=
      permutationCharacter_of_comap π hπ (J i) (hB i) g
    rw [he]
    simp_rw [hH,hJ]
    have hc := hchar (π g)
    change ((Finset.univ.filter (fun i : Fin 4 => f g i = i)).card : ℤ) +
      ∑ i : I, (CosetFixedPoints.fixed (π g) (H i) : ℤ) =
      1 + ∑ i : I, (CosetFixedPoints.fixed (π g) (J i) : ℤ) at hc
    exact_mod_cast hc
  have ho := (Artin.isAdditive_ordL ∅ s).congr hrep
  rw [(Artin.isAdditive_ordL ∅ s).prod, (Artin.isAdditive_ordL ∅ s).prod,
    (Artin.isAdditive_ordL ∅ s).directSum, (Artin.isAdditive_ordL ∅ s).directSum] at ho
  have hP : P.ordL ∅ s = zetaOrder E s := order_perm hFE s
  have hT : T.ordL ∅ s = zetaOrder F s := by
    rw [← ord_one F s]
    apply (Artin.isAdditive_ordL ∅ s).congr
    dsimp only [T]
    rw [Artin.character_triv, Char.toArtin_character]
    rfl
  have hPH (i : I) : (PH i).ordL ∅ s = zetaOrder (A i) s := order_perm (hFA i) s
  have hPJ (i : I) : (PJ i).ordL ∅ s = zetaOrder (B i) s := order_perm (hFB i) s
  rw [hP,hT] at ho
  simp_rw [hPH,hPJ] at ho
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hquad i)
  omega

/-- Holomorphic continuation of the ratio of genuine Dedekind zeta
series for any quartic extension of number fields in the fixed closure. -/
theorem quartic_relative_zeta_entire (hFE : F ≤ E)
    (hrank : letI := incAlg hFE; Module.finrank F E = 4) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      ∀ s : ℂ, 1 < s.re → L s = dedekindZeta E s / dedekindZeta F s := by
  let := Thesis.assemblyStepLTheory.{0}
  let r : ℂ → ℂ := zeta E / zeta F
  have hr : MeromorphicOn r univ :=
    ((1 : Hecke E).L_meromorphicOn ∅).div ((1 : Hecke F).L_meromorphicOn ∅)
  let L := toMeromorphicNFOn r univ
  have hL : MeromorphicNFOn L univ := meromorphicNFOn_toMeromorphicNFOn ..
  have he (s : ℂ) : L =ᶠ[𝓝[≠] s] r := hr.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ s)
  have hnonneg (s : ℂ) : 0 ≤ meromorphicOrderAt L s := by
    rw [meromorphicOrderAt_congr (he s)]
    change 0 ≤ meromorphicOrderAt (zeta E / zeta F) s
    have hE : MeromorphicAt (zeta E) s := (1 : Hecke E).L_meromorphicAt ∅ s
    have hF : MeromorphicAt (zeta F) s := (1 : Hecke F).L_meromorphicAt ∅ s
    rw [meromorphicOrderAt_div hE hF, zeta_order E, zeta_order F]
    by_cases h : s = 1
    · subst s
      have hE : zetaOrder E 1 = -1 := by
        unfold zetaOrder
        rw [(1 : Hecke E).L_order_proof ∅]
        simp only [if_pos rfl]
        rfl
      have hF : zetaOrder F 1 = -1 := by
        unfold zetaOrder
        rw [(1 : Hecke F).L_order_proof ∅]
        simp only [if_pos rfl]
        rfl
      rw [hE,hF]
      norm_num
    · change (0 : WithTop ℤ) ≤ ((zetaOrder E s - zetaOrder F s : ℤ) : WithTop ℤ)
      exact_mod_cast (sub_nonneg.mpr (quartic_relative_zetaOrder_le hFE hrank h))
  refine ⟨L,fun s => ((hL (mem_univ s)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    (hnonneg s)).differentiableAt,?_⟩
  intro s hs
  have hne : s ≠ 1 := fun h => by simp [h] at hs
  have hFa := zeta_analytic F hne
  have hEa := zeta_analytic E hne
  have hz : zeta F s ≠ 0 := (1 : Hecke F).L_ne_zero ∅ hs
  have hra : AnalyticAt ℂ r s := hEa.div hFa hz
  have hv := Thesis.mero_eval (hL (mem_univ s)) hra.meromorphicNFAt (he s)
  rw [hv, show r s = zeta E s / zeta F s by rfl, zeta_eq E hs, zeta_eq F hs]

end TruthMines.Results.GL4BeyondEndoscopy
