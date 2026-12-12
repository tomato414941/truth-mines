/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import TruthMines.DivisorDiscWeilHyperelliptic.DivisorDiscMordellAndHyperelliptic

/-!
# Positive-Weight Quasi-Homogeneous Nullstellensatz Integrality and All-Genus Smooth Hyperelliptic Formal-Disc Height Lower Bounds

This module proves that for **every** genus `g ≥ 1`, **every** algebraic number field `F`, and
**every** squarefree odd-degree monic polynomial `hyperellipticPoly g a ∈ F[X]` of degree `2g + 1`,
Alpöge's formal-disc height set `{h : ℝ | FormalHeightLe g (hyperellipticSubalgebra g a) h}` is
bounded below uniformly across all finite extensions `E / F` and all place-by-place formal-disc
embeddings `ι_v : hyperellipticSubalgebra g a →ₐ[F] E⸨X⸩` (`SharpMordellConjecture.lean`,
lines 44–65).
-/

set_option autoImplicit false

namespace TruthMines.AllGenusHyperellipticWeilOfDiscs

open scoped BigOperators LaurentSeries Matrix NumberField Polynomial
open Height Module NumberField
open TruthMines.DivisorDiscWeilHyperelliptic

noncomputable section

/-! ## Section 1: Positive-Weight Quasi-Homogeneous Nullstellensatz Integrality Engine -/

lemma weightedHomogeneousComponent_mul_of_isWeightedHomogeneous
    {σ : Type*} {w : σ → ℕ} {f : MvPolynomial σ ℚ} {d : ℕ}
    (hf : f.IsWeightedHomogeneous w d) (H : MvPolynomial σ ℚ) (m : ℕ) :
    MvPolynomial.weightedHomogeneousComponent w m (H * f) =
      if d ≤ m then (MvPolynomial.weightedHomogeneousComponent w (m - d) H) * f else 0 := by
  classical
  induction H using MvPolynomial.induction_on' with
  | monomial e a =>
      have hmon : (MvPolynomial.monomial e a).IsWeightedHomogeneous w (Finsupp.weight w e) :=
        MvPolynomial.isWeightedHomogeneous_monomial w e a rfl
      have hmul : (MvPolynomial.monomial e a * f).IsWeightedHomogeneous w
          (Finsupp.weight w e + d) := hmon.mul hf
      split_ifs with hdm
      · by_cases heq : Finsupp.weight w e = m - d
        · have hsum : Finsupp.weight w e + d = m := by omega
          rw [hsum] at hmul
          have h1 : MvPolynomial.weightedHomogeneousComponent w m (MvPolynomial.monomial e a * f) =
              MvPolynomial.monomial e a * f := by
            ext d'
            rw [MvPolynomial.coeff_weightedHomogeneousComponent]
            split_ifs with hd'
            · rfl
            · exact (hmul.coeff_eq_zero d' hd').symm
          have h2 : MvPolynomial.weightedHomogeneousComponent w (m - d) (MvPolynomial.monomial e a) =
              MvPolynomial.monomial e a := by
            ext d'
            rw [MvPolynomial.coeff_weightedHomogeneousComponent]
            split_ifs with hd'
            · rfl
            · exact (hmon.coeff_eq_zero d' (by omega)).symm
          rw [h1, h2]
        · have hne : Finsupp.weight w e + d ≠ m := by omega
          have h1 : MvPolynomial.weightedHomogeneousComponent w m (MvPolynomial.monomial e a * f) = 0 :=
            MvPolynomial.weightedHomogeneousComponent_eq_zero' m (MvPolynomial.monomial e a * f)
              fun d' hd' hEq => hne ((hmul (MvPolynomial.mem_support_iff.mp hd')).symm.trans hEq)
          have h2 : MvPolynomial.weightedHomogeneousComponent w (m - d) (MvPolynomial.monomial e a) = 0 :=
            MvPolynomial.weightedHomogeneousComponent_eq_zero' (m - d) (MvPolynomial.monomial e a)
              fun d' hd' hEq => heq ((hmon (MvPolynomial.mem_support_iff.mp hd')).symm.trans hEq)
          rw [h1, h2, zero_mul]
      · have hne : Finsupp.weight w e + d ≠ m := by omega
        exact MvPolynomial.weightedHomogeneousComponent_eq_zero' m (MvPolynomial.monomial e a * f)
          fun d' hd' hEq => hne ((hmul (MvPolynomial.mem_support_iff.mp hd')).symm.trans hEq)
  | add p q ihp ihq =>
      rw [add_mul, map_add, ihp, ihq]
      split_ifs <;> simp [add_mul]

/-- **Positive-Weight Quasi-Homogeneous Nullstellensatz Integrality Theorem**:
If `f : ι → MvPolynomial σ ℚ` is a finite family of weighted-homogeneous polynomials of strictly
positive weights (`1 ≤ w s`, `1 ≤ d j`) whose common zero locus in `(AlgebraicClosure ℚ)^σ` is
`{0}`, then `MvPolynomial σ ℚ` is finitely generated as a module over
`Algebra.adjoin ℚ (Set.range f)`, and consequently every `G : MvPolynomial σ ℚ` is integral over
`Algebra.adjoin ℚ (Set.range f)`. -/
theorem mvPoly_isIntegral_of_posWeight_zeroLocus_origin
    {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    (w : σ → ℕ) (_hw : ∀ s : σ, 1 ≤ w s)
    (d : ι → ℕ) (hd : ∀ j : ι, 1 ≤ d j)
    (f : ι → MvPolynomial σ ℚ)
    (hf_hom : ∀ j : ι, (f j).IsWeightedHomogeneous w (d j))
    (hzero : ∀ x : σ → AlgebraicClosure ℚ,
      (∀ j : ι, MvPolynomial.aeval x (f j) = 0) → x = 0)
    (G : MvPolynomial σ ℚ) :
    IsIntegral (Algebra.adjoin ℚ (Set.range f)) G := by
  classical
  let S : Subalgebra ℚ (MvPolynomial σ ℚ) := Algebra.adjoin ℚ (Set.range f)
  let I : Ideal (MvPolynomial σ ℚ) := Ideal.span (Set.range f)
  have hX_rad : ∀ s : σ, ∃ N : ℕ, 1 ≤ N ∧ (MvPolynomial.X s : MvPolynomial σ ℚ) ^ N ∈ I := by
    intro s
    have hmem_van : (MvPolynomial.X s : MvPolynomial σ ℚ) ∈
        MvPolynomial.vanishingIdeal ℚ (MvPolynomial.zeroLocus (AlgebraicClosure ℚ) I) := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      have hx0 : x = 0 := by
        apply hzero x
        intro j
        rw [MvPolynomial.mem_zeroLocus_iff] at hx
        exact hx (f j) (Ideal.subset_span ⟨j, rfl⟩)
      subst hx0
      simp
    rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hmem_van
    rcases hmem_van with ⟨N, hN⟩
    by_cases hN0 : N = 0
    · subst hN0
      refine ⟨1, le_rfl, ?_⟩
      rw [pow_one]
      have h1 : (1 : MvPolynomial σ ℚ) ∈ I := by simpa using hN
      simpa using I.mul_mem_left (MvPolynomial.X s) h1
    · exact ⟨N, Nat.one_le_iff_ne_zero.mpr hN0, hN⟩
  choose N _hN_pos hXN_mem using hX_rad
  let boxFun : Finset (σ → ℕ) := Fintype.piFinset fun s => Finset.range (N s)
  let boxExp : Finset (σ →₀ ℕ) := boxFun.image Finsupp.equivFunOnFinite.symm
  let genSet : Finset (MvPolynomial σ ℚ) := boxExp.image fun e => MvPolynomial.monomial e (1 : ℚ)
  let M_span : Submodule S (MvPolynomial σ ℚ) := Submodule.span S (genSet : Set (MvPolynomial σ ℚ))
  have hmul_f_mem : ∀ {p : MvPolynomial σ ℚ} (j : ι), p ∈ M_span → p * f j ∈ M_span := by
    intro p j hp
    have hfj_S : f j ∈ S := Algebra.subset_adjoin ⟨j, rfl⟩
    have hsmul : (⟨f j, hfj_S⟩ : S) • p ∈ M_span := M_span.smul_mem ⟨f j, hfj_S⟩ hp
    simpa [Algebra.smul_def, mul_comm] using hsmul
  have hC_mul_mem : ∀ (q : ℚ) {p : MvPolynomial σ ℚ}, p ∈ M_span → MvPolynomial.C q * p ∈ M_span := by
    intro q p hp
    have hsmul : (algebraMap ℚ S q) • p ∈ M_span := M_span.smul_mem (algebraMap ℚ S q) hp
    have hcoe : ((algebraMap ℚ S q : S) : MvPolynomial σ ℚ) = MvPolynomial.C q := rfl
    simpa [Algebra.smul_def, hcoe] using hsmul
  have hhom_mem : ∀ m : ℕ, ∀ P : MvPolynomial σ ℚ, P.IsWeightedHomogeneous w m → P ∈ M_span := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro P hP
      have hP_sum : P = ∑ e ∈ P.support, MvPolynomial.C (P.coeff e) * MvPolynomial.monomial e 1 := by
        conv_lhs => rw [P.as_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [hP_sum]
      refine Submodule.sum_mem M_span fun e he => ?_
      have he_wt : Finsupp.weight w e = m := hP (MvPolynomial.mem_support_iff.mp he)
      refine hC_mul_mem (P.coeff e) ?_
      by_cases hall : ∀ s : σ, e s < N s
      · apply Submodule.subset_span
        rw [Finset.mem_coe]
        refine Finset.mem_image.mpr ⟨e, ?_, rfl⟩
        refine Finset.mem_image.mpr ⟨e, ?_, Finsupp.equivFunOnFinite.symm_apply_apply e⟩
        rw [Fintype.mem_piFinset]
        intro s
        exact Finset.mem_range.mpr (hall s)
      · push Not at hall
        rcases hall with ⟨s₀, hs₀⟩
        have hmon_I : (MvPolynomial.monomial e (1 : ℚ)) ∈ I := by
          let e' : σ →₀ ℕ := e - Finsupp.single s₀ (N s₀)
          have he_split : Finsupp.single s₀ (N s₀) + e' = e := by
            ext s
            rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            split_ifs with h
            · subst h; omega
            · omega
          have hXpow : (MvPolynomial.X s₀ : MvPolynomial σ ℚ) ^ (N s₀) =
              MvPolynomial.monomial (Finsupp.single s₀ (N s₀)) 1 := by
            rw [MvPolynomial.X_pow_eq_monomial]
          have hfac : MvPolynomial.monomial e (1 : ℚ) =
              MvPolynomial.monomial e' 1 * (MvPolynomial.X s₀) ^ (N s₀) := by
            rw [hXpow, MvPolynomial.monomial_mul_monomial, one_mul, add_comm, he_split]
          rw [hfac]
          exact I.mul_mem_left _ (hXN_mem s₀)
        rw [Ideal.mem_span_range_iff_exists_fun] at hmon_I
        rcases hmon_I with ⟨H, hH_eq⟩
        have hcomp_self :
            MvPolynomial.weightedHomogeneousComponent w m (MvPolynomial.monomial e (1 : ℚ)) =
              MvPolynomial.monomial e (1 : ℚ) := by
          have hm : (MvPolynomial.monomial e (1 : ℚ)).IsWeightedHomogeneous w m :=
            MvPolynomial.isWeightedHomogeneous_monomial w e 1 he_wt
          ext d'
          rw [MvPolynomial.coeff_weightedHomogeneousComponent]
          split_ifs with hd'
          · rfl
          · exact (hm.coeff_eq_zero d' hd').symm
        have hcomp_sum := congrArg (MvPolynomial.weightedHomogeneousComponent w m) hH_eq.symm
        rw [hcomp_self, map_sum] at hcomp_sum
        rw [hcomp_sum]
        refine Submodule.sum_mem M_span fun j _ => ?_
        rw [weightedHomogeneousComponent_mul_of_isWeightedHomogeneous (hf_hom j) (H j) m]
        split_ifs with hdj
        · have hlt : m - d j < m := by
            have := hd j
            omega
          have hH_hom : (MvPolynomial.weightedHomogeneousComponent w (m - d j) (H j)).IsWeightedHomogeneous
              w (m - d j) :=
            MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous (m - d j) (H j)
          exact hmul_f_mem j (ih (m - d j) hlt _ hH_hom)
        · exact M_span.zero_mem
  have htop : (⊤ : Submodule S (MvPolynomial σ ℚ)) ≤ M_span := by
    intro P _
    have hP_decomp :
        P = ∑ m ∈ P.support.image (Finsupp.weight w),
          MvPolynomial.weightedHomogeneousComponent w m P := by
      ext e
      rw [MvPolynomial.coeff_sum]
      by_cases he : e ∈ P.support
      · have hmem : Finsupp.weight w e ∈ P.support.image (Finsupp.weight w) :=
          Finset.mem_image_of_mem _ he
        rw [Finset.sum_eq_single (Finsupp.weight w e)]
        · rw [MvPolynomial.coeff_weightedHomogeneousComponent]
          simp
        · intro b _ hb
          rw [MvPolynomial.coeff_weightedHomogeneousComponent]
          have hne : ¬ (Finsupp.weight w e = b) := hb.symm
          simp [hne]
        · intro hnot
          exact (hnot hmem).elim
      · rw [MvPolynomial.notMem_support_iff.mp he]
        symm
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [MvPolynomial.coeff_weightedHomogeneousComponent]
        split_ifs
        · exact MvPolynomial.notMem_support_iff.mp he
        · rfl
    rw [hP_decomp]
    exact Submodule.sum_mem M_span fun m _ =>
      hhom_mem m _ (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous m P)
  have hfin : Module.Finite S (MvPolynomial σ ℚ) :=
    ⟨⟨genSet, le_antisymm le_top htop⟩⟩
  exact @IsIntegral.of_finite S (MvPolynomial σ ℚ) _ _ _ hfin G

/-- Product of all positive rational denominators of the coefficients of `p : MvPolynomial ι ℚ`. -/
private def mvPolyDenomProd {ι : Type*} (p : MvPolynomial ι ℚ) : ℕ :=
  ∏ e ∈ p.support, (p.coeff e).den

private lemma mvPolyDenomProd_pos {ι : Type*} (p : MvPolynomial ι ℚ) :
    0 < mvPolyDenomProd p :=
  Finset.prod_pos fun e _ => (p.coeff e).den_pos

private lemma exists_int_mvPoly_of_dvd_denomProd {ι : Type*}
    (p : MvPolynomial ι ℚ) {D : ℕ} (hD : mvPolyDenomProd p ∣ D) :
    ∃ p_int : MvPolynomial ι ℤ,
      p_int.map (Int.castRingHom ℚ) = MvPolynomial.C (D : ℚ) * p := by
  classical
  have hdvd_coeff : ∀ e ∈ p.support, ∃ m : ℤ, ((m : ℤ) : ℚ) = (D : ℚ) * p.coeff e := by
    intro e he
    have hden_dvd : (p.coeff e).den ∣ D :=
      dvd_trans (Finset.dvd_prod_of_mem (fun x => (p.coeff x).den) he) hD
    rcases hden_dvd with ⟨q, hq⟩
    refine ⟨(q : ℤ) * (p.coeff e).num, ?_⟩
    have hrat := Rat.mul_den_eq_num (p.coeff e)
    push_cast [hq]
    calc
      (q : ℚ) * ((p.coeff e).num : ℚ)
          = (q : ℚ) * (p.coeff e * ((p.coeff e).den : ℚ)) := by rw [← hrat]
      _ = ((p.coeff e).den : ℚ) * (q : ℚ) * p.coeff e := by ring
  let coeffInt : (ι →₀ ℕ) → ℤ := fun e =>
    if he : e ∈ p.support then Classical.choose (hdvd_coeff e he) else 0
  let p_int : MvPolynomial ι ℤ := ∑ e ∈ p.support, MvPolynomial.monomial e (coeffInt e)
  refine ⟨p_int, ?_⟩
  dsimp [p_int]
  rw [map_sum]
  conv_rhs => rw [p.as_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [MvPolynomial.map_monomial, MvPolynomial.C_mul_monomial]
  congr 1
  show ((if h : e ∈ p.support then Classical.choose (hdvd_coeff e h) else 0 : ℤ) : ℚ) = _
  simp only [he, ↓reduceDIte]
  exact Classical.choose_spec (hdvd_coeff e he)

/-- Clearing rational denominators in an integral relation over `Algebra.adjoin ℚ (Set.range f)`
produces a monic integer-coefficient polynomial relation for `(M : ℚ) * G` (`1 ≤ M`). -/
theorem exists_monic_int_relation_of_isIntegral_adjoin
    {σ ι : Type*}
    (f : ι → MvPolynomial σ ℚ) (G : MvPolynomial σ ℚ)
    (hInt : IsIntegral (Algebra.adjoin ℚ (Set.range f)) G) :
    ∃ (d_rel M : ℕ) (_hd : 1 ≤ d_rel) (_hM : 1 ≤ M) (Θ : Fin d_rel → MvPolynomial ι ℤ),
      (MvPolynomial.C (M : ℚ) * G) ^ d_rel +
        ∑ k : Fin d_rel,
          MvPolynomial.aeval f ((Θ k).map (Int.castRingHom ℚ)) *
            (MvPolynomial.C (M : ℚ) * G) ^ (k : ℕ) = 0 := by
  classical
  rcases hInt with ⟨Φ, hΦ_monic, hΦ_eval⟩
  let d_rel : ℕ := Φ.natDegree
  have hd_pos : 1 ≤ d_rel := by
    by_contra hlt
    have hd0 : d_rel = 0 := by omega
    have hΦ1 : Φ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hΦ_monic hd0
    rw [hΦ1, Polynomial.eval₂_one] at hΦ_eval
    exact one_ne_zero hΦ_eval
  have hΨ_ex : ∀ k : Fin d_rel, ∃ Ψ : MvPolynomial ι ℚ,
      MvPolynomial.aeval f Ψ = ((Φ.coeff (k : ℕ) : Algebra.adjoin ℚ (Set.range f)) : MvPolynomial σ ℚ) := by
    intro k
    have hrange : (Algebra.adjoin ℚ (Set.range f) : Set (MvPolynomial σ ℚ)) =
        ((MvPolynomial.aeval (R := ℚ) f).range : Set (MvPolynomial σ ℚ)) :=
      congrArg SetLike.coe (Algebra.adjoin_range_eq_range_aeval ℚ f)
    have hmem : ((Φ.coeff (k : ℕ) : Algebra.adjoin ℚ (Set.range f)) : MvPolynomial σ ℚ) ∈
        ((MvPolynomial.aeval (R := ℚ) f).range : Set (MvPolynomial σ ℚ)) := by
      rw [← hrange]
      exact (Φ.coeff (k : ℕ)).2
    exact hmem
  choose Ψ hΨ_eq using hΨ_ex
  let M : ℕ := ∏ k : Fin d_rel, mvPolyDenomProd (Ψ k)
  have hM_pos : 1 ≤ M :=
    Nat.succ_le_of_lt (Finset.prod_pos fun k _ => mvPolyDenomProd_pos (Ψ k))
  have hΨ_int_ex : ∀ k : Fin d_rel, ∃ Ψ_int : MvPolynomial ι ℤ,
      Ψ_int.map (Int.castRingHom ℚ) = MvPolynomial.C (M : ℚ) * Ψ k := fun k =>
    exists_int_mvPoly_of_dvd_denomProd (Ψ k)
      (Finset.dvd_prod_of_mem (fun j => mvPolyDenomProd (Ψ j)) (Finset.mem_univ k))
  choose Ψ_int hΨ_int using hΨ_int_ex
  let Θ : Fin d_rel → MvPolynomial ι ℤ := fun k =>
    MvPolynomial.C ((M ^ (d_rel - 1 - (k : ℕ)) : ℕ) : ℤ) * Ψ_int k
  refine ⟨d_rel, M, hd_pos, hM_pos, Θ, ?_⟩
  have hΦ_sum :
      Polynomial.eval₂ (algebraMap (Algebra.adjoin ℚ (Set.range f)) (MvPolynomial σ ℚ)) G Φ =
        G ^ d_rel + ∑ k : Fin d_rel,
          ((Φ.coeff (k : ℕ) : Algebra.adjoin ℚ (Set.range f)) : MvPolynomial σ ℚ) * G ^ (k : ℕ) := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_comm]
    have hlead :
        (algebraMap (Algebra.adjoin ℚ (Set.range f)) (MvPolynomial σ ℚ)) (Φ.coeff Φ.natDegree) = 1 := by
      have : Φ.coeff Φ.natDegree = 1 := hΦ_monic.coeff_natDegree
      rw [this, map_one]
    rw [hlead, one_mul]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    rfl
  rw [hΦ_eval] at hΦ_sum
  have hmul_M := congrArg (fun p => (MvPolynomial.C (M : ℚ)) ^ d_rel * p) hΦ_sum.symm
  rw [mul_zero, mul_add, ← mul_pow, Finset.mul_sum] at hmul_M
  convert hmul_M using 2
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk_lt : (k : ℕ) < d_rel := k.2
  have hexp : (d_rel - 1 - (k : ℕ)) + 1 + (k : ℕ) = d_rel := by omega
  have hΘ_map : (Θ k).map (Int.castRingHom ℚ) =
      MvPolynomial.C ((M : ℚ) ^ (d_rel - 1 - (k : ℕ))) * (MvPolynomial.C (M : ℚ) * Ψ k) := by
    dsimp [Θ]
    rw [map_mul, MvPolynomial.map_C, hΨ_int k]
    simp
  rw [hΘ_map, map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_C, hΨ_eq k]
  have hC1 : (algebraMap ℚ (MvPolynomial σ ℚ)) ((M : ℚ) ^ (d_rel - 1 - (k : ℕ))) =
      (MvPolynomial.C (M : ℚ)) ^ (d_rel - 1 - (k : ℕ)) := by
    rw [map_pow]; rfl
  have hC2 : (algebraMap ℚ (MvPolynomial σ ℚ)) (M : ℚ) = MvPolynomial.C (M : ℚ) := rfl
  rw [hC1, hC2, mul_pow]
  have hpow_split :
      ((MvPolynomial.C (M : ℚ) : MvPolynomial σ ℚ)) ^ (d_rel - 1 - (k : ℕ)) *
          (MvPolynomial.C (M : ℚ) : MvPolynomial σ ℚ) *
          ((MvPolynomial.C (M : ℚ) : MvPolynomial σ ℚ)) ^ (k : ℕ) =
        ((MvPolynomial.C (M : ℚ) : MvPolynomial σ ℚ)) ^ d_rel := by
    rw [← pow_succ, ← pow_add, hexp]
  calc
    (MvPolynomial.C (M : ℚ)) ^ (d_rel - 1 - (k : ℕ)) *
        (MvPolynomial.C (M : ℚ) * ↑(Φ.coeff (k : ℕ))) *
        ((MvPolynomial.C (M : ℚ)) ^ (k : ℕ) * G ^ (k : ℕ))
        = ((MvPolynomial.C (M : ℚ)) ^ (d_rel - 1 - (k : ℕ)) *
            MvPolynomial.C (M : ℚ) * (MvPolynomial.C (M : ℚ)) ^ (k : ℕ)) *
            (↑(Φ.coeff (k : ℕ)) * G ^ (k : ℕ)) := by ring
    _ = (MvPolynomial.C (M : ℚ)) ^ d_rel * (↑(Φ.coeff (k : ℕ)) * G ^ (k : ℕ)) := by
          rw [hpow_split]

/-- Evaluating the cleared monic integer relation in any `ℚ`-algebra `E` at any `v_pt : σ → E`. -/
lemma eval_monic_int_relation_in_qAlgebra
    {σ ι E : Type*} [CommRing E] [Algebra ℚ E]
    (f : ι → MvPolynomial σ ℚ) (G : MvPolynomial σ ℚ)
    {d_rel M : ℕ} {Θ : Fin d_rel → MvPolynomial ι ℤ}
    (hrel : (MvPolynomial.C (M : ℚ) * G) ^ d_rel +
      ∑ k : Fin d_rel,
        MvPolynomial.aeval f ((Θ k).map (Int.castRingHom ℚ)) *
          (MvPolynomial.C (M : ℚ) * G) ^ (k : ℕ) = 0)
    (v_pt : σ → E) :
    ((M : E) * MvPolynomial.aeval v_pt G) ^ d_rel +
      ∑ k : Fin d_rel,
        MvPolynomial.eval₂ (Int.castRingHom E) (fun j => MvPolynomial.aeval v_pt (f j)) (Θ k) *
          ((M : E) * MvPolynomial.aeval v_pt G) ^ (k : ℕ) = 0 := by
  have heval := congrArg (MvPolynomial.aeval v_pt) hrel
  rw [map_zero, map_add, map_pow, map_mul, MvPolynomial.aeval_C, map_natCast, map_sum] at heval
  convert heval using 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, map_mul, MvPolynomial.aeval_C, map_natCast]
  congr 1
  have hcomp :
      MvPolynomial.aeval v_pt (MvPolynomial.aeval f ((Θ k).map (Int.castRingHom ℚ))) =
        MvPolynomial.eval₂ (Int.castRingHom E) (fun j => MvPolynomial.aeval v_pt (f j)) (Θ k) := by
    induction (Θ k) using MvPolynomial.induction_on with
    | C n =>
        rw [MvPolynomial.map_C, MvPolynomial.aeval_C, AlgHom.commutes, MvPolynomial.eval₂_C]
        simp
    | add p q ihp ihq =>
        rw [map_add, map_add, map_add, MvPolynomial.eval₂_add, ihp, ihq]
    | mul_X p j ihp =>
        rw [map_mul, MvPolynomial.map_X, map_mul, MvPolynomial.aeval_X,
          map_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, ihp]
  exact hcomp.symm

/-- Nonarchimedean triangle bound for an integer-coefficient multivariate polynomial evaluated on
`v`-bounded inputs (`v (x j) ≤ 1`). -/
lemma nonarchimedean_eval₂_int_mvPoly_le_one
    {ι E : Type*} [Field E] (abv : AbsoluteValue E ℝ) (hna : IsNonarchimedean abv)
    (x : ι → E) (hx : ∀ j : ι, abv (x j) ≤ 1) (P : MvPolynomial ι ℤ) :
    abv (MvPolynomial.eval₂ (Int.castRingHom E) x P) ≤ 1 := by
  have hnat_le : ∀ m : ℕ, abv (m : E) ≤ 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
        push_cast
        exact (hna _ _).trans (max_le ihm (by rw [abv.map_one]))
  have hint_le : ∀ n : ℤ, abv (n : E) ≤ 1 := by
    intro n
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · exact_mod_cast hnat_le m
    · rw [Int.cast_neg, abv.map_neg]
      exact_mod_cast hnat_le m
  induction P using MvPolynomial.induction_on with
  | C n =>
      rw [MvPolynomial.eval₂_C]
      exact hint_le n
  | add p q ihp ihq =>
      rw [MvPolynomial.eval₂_add]
      exact (hna _ _).trans (max_le ihp ihq)
  | mul_X p j ihp =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, abv.map_mul]
      have h1 := hx j
      have hnn := abv.nonneg (x j)
      nlinarith

/-- Explicit archimedean upper bound on `eval₂ (Int.castRingHom E) x P` when `∀ j, abv (x j) ≤ B`
(`0 ≤ B`). -/
def intMvPolyArchBound {ι : Type*} (P : MvPolynomial ι ℤ) (B : ℝ) : ℝ :=
  ∑ e ∈ P.support, ((P.coeff e).natAbs : ℝ) * (max B 1) ^ (e.sum fun _ m => m)

lemma abv_eval₂_int_mvPoly_le_archBound
    {ι E : Type*} [Field E] (abv : AbsoluteValue E ℝ)
    (x : ι → E) {B : ℝ} (hB : ∀ j : ι, abv (x j) ≤ B) (P : MvPolynomial ι ℤ) :
    abv (MvPolynomial.eval₂ (Int.castRingHom E) x P) ≤ intMvPolyArchBound P B := by
  classical
  have hnat : ∀ m : ℕ, abv (m : E) ≤ (m : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
        push_cast
        exact (abv.add_le _ _).trans (by rw [abv.map_one]; linarith)
  have hint_le : ∀ n : ℤ, abv (n : E) ≤ (n.natAbs : ℝ) := by
    intro n
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · simpa using hnat m
    · rw [Int.cast_neg, abv.map_neg]
      simpa using hnat m
  conv_lhs => rw [P.as_sum]
  rw [MvPolynomial.eval₂_sum]
  dsimp [intMvPolyArchBound]
  refine (abv.sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [MvPolynomial.eval₂_monomial, abv.map_mul]
  have hc : abv ((Int.castRingHom E) (P.coeff e)) ≤ ((P.coeff e).natAbs : ℝ) :=
    hint_le (P.coeff e)
  have hprod :
      abv (e.prod fun j m => x j ^ m) ≤ (max B 1) ^ (e.sum fun _ m => m) := by
    rw [Finsupp.prod, Finsupp.sum]
    have hfin_prod : ∀ s : Finset ι,
        abv (∏ j ∈ s, x j ^ e j) ≤ (max B 1) ^ (∑ j ∈ s, e j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
          rw [Finset.prod_insert hj, Finset.sum_insert hj, abv.map_mul, map_pow, pow_add]
          have h1 : abv (x j) ^ e j ≤ (max B 1) ^ e j :=
            pow_le_pow_left₀ (abv.nonneg _) ((hB j).trans (le_max_left B 1)) _
          exact mul_le_mul h1 ih (abv.nonneg _) (pow_nonneg (zero_le_one.trans (le_max_right B 1)) _)
    exact hfin_prod e.support
  exact mul_le_mul hc hprod (abv.nonneg _) (Nat.cast_nonneg _)

/-- Nonarchimedean and archimedean Cauchy root bounds for any solution `z ∈ E` to a monic
polynomial relation `z^d + ∑_{k < d} a_k z^k = 0` (`1 ≤ d`). -/
lemma abv_root_of_monic_relation_le
    {E : Type*} [Field E] (abv : AbsoluteValue E ℝ)
    {d : ℕ} (hd : 1 ≤ d) {a : Fin d → E} {z : E}
    (hrel : z ^ d + ∑ k : Fin d, a k * z ^ (k : ℕ) = 0) :
    (IsNonarchimedean abv → (∀ k : Fin d, abv (a k) ≤ 1) → abv z ≤ 1) ∧
      abv z ≤ 1 + ∑ k : Fin d, abv (a k) := by
  have hzd_eq : z ^ d = -(∑ k : Fin d, a k * z ^ (k : ℕ)) :=
    eq_neg_of_add_eq_zero_left hrel
  have hzd_abv : abv z ^ d = abv (∑ k : Fin d, a k * z ^ (k : ℕ)) := by
    rw [← map_pow, hzd_eq, abv.map_neg]
  refine ⟨fun hna ha => ?_, ?_⟩
  · by_contra hgt
    push Not at hgt
    have hz_pos : 0 < abv z := zero_lt_one.trans hgt
    have hna_sum : ∀ (s : Finset (Fin d)),
        abv (∑ k ∈ s, a k * z ^ (k : ℕ)) ≤ abv z ^ (d - 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          rw [Finset.sum_empty, abv.map_zero]
          exact pow_nonneg hz_pos.le _
      | @insert k s hk ih =>
          rw [Finset.sum_insert hk]
          refine (hna _ _).trans (max_le ?_ ih)
          rw [abv.map_mul, map_pow]
          have hpow : abv z ^ (k : ℕ) ≤ abv z ^ (d - 1) :=
            pow_le_pow_right₀ hgt.le (by have := k.2; omega)
          calc
            abv (a k) * abv z ^ (k : ℕ)
                ≤ 1 * abv z ^ (d - 1) :=
                  mul_le_mul (ha k) hpow (pow_nonneg hz_pos.le _) zero_le_one
            _ = abv z ^ (d - 1) := one_mul _
    have hle := hna_sum Finset.univ
    rw [← hzd_abv] at hle
    have hlt_pow : abv z ^ (d - 1) < abv z ^ d :=
      pow_lt_pow_right₀ hgt (by omega)
    linarith
  · by_cases hz1 : abv z ≤ 1
    · have hsum_nn : 0 ≤ ∑ k : Fin d, abv (a k) :=
        Finset.sum_nonneg fun k _ => abv.nonneg _
      linarith
    · push Not at hz1
      have hz_pos : 0 < abv z := zero_lt_one.trans hz1
      have hsum_le :
          abv (∑ k : Fin d, a k * z ^ (k : ℕ)) ≤
            (∑ k : Fin d, abv (a k)) * abv z ^ (d - 1) := by
        calc
          abv (∑ k : Fin d, a k * z ^ (k : ℕ))
              ≤ ∑ k : Fin d, abv (a k * z ^ (k : ℕ)) := abv.sum_le _ _
          _ = ∑ k : Fin d, abv (a k) * abv z ^ (k : ℕ) := by
                refine Finset.sum_congr rfl fun k _ => by rw [abv.map_mul, map_pow]
          _ ≤ ∑ k : Fin d, abv (a k) * abv z ^ (d - 1) := by
                refine Finset.sum_le_sum fun k _ => ?_
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_right₀ hz1.le (by have := k.2; omega)) (abv.nonneg _)
          _ = (∑ k : Fin d, abv (a k)) * abv z ^ (d - 1) := by
                rw [Finset.sum_mul]
      rw [← hzd_abv] at hsum_le
      have hpow_pos : 0 < abv z ^ (d - 1) := pow_pos hz_pos _
      have hd_split : abv z ^ d = abv z * abv z ^ (d - 1) := by
        conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
      rw [hd_split] at hsum_le
      have hz_le : abv z ≤ ∑ k : Fin d, abv (a k) :=
        le_of_mul_le_mul_right hsum_le hpow_pos
      linarith

/-- Master quantitative nonarchimedean (`≤ 1`) and archimedean (`≤ C_arch`) evaluation theorem for
any polynomial `G : MvPolynomial σ ℚ` over positively weighted generators `f : ι → MvPolynomial σ ℚ`
whose common zero locus over `AlgebraicClosure ℚ` is `{0}`. -/
theorem exists_nat_mul_and_archCap_of_posWeight_zeroLocus_origin
    {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    (w : σ → ℕ) (hw : ∀ s : σ, 1 ≤ w s)
    (d : ι → ℕ) (hd : ∀ j : ι, 1 ≤ d j)
    (f : ι → MvPolynomial σ ℚ)
    (hf_hom : ∀ j : ι, (f j).IsWeightedHomogeneous w (d j))
    (hzero : ∀ x : σ → AlgebraicClosure ℚ,
      (∀ j : ι, MvPolynomial.aeval x (f j) = 0) → x = 0)
    (G : MvPolynomial σ ℚ) :
    ∃ (M : ℕ) (_hM : 1 ≤ M) (archCap : ℝ → ℝ),
      (∀ B : ℝ, 1 ≤ archCap B) ∧
      ∀ (E : Type*) [Field E] [Algebra ℚ E]
        (abv : AbsoluteValue E ℝ) (v_pt : σ → E),
        (IsNonarchimedean abv →
          (∀ j : ι, abv (MvPolynomial.aeval v_pt (f j)) ≤ 1) →
          abv ((M : E) * MvPolynomial.aeval v_pt G) ≤ 1) ∧
        (∀ B : ℝ, (∀ j : ι, abv (MvPolynomial.aeval v_pt (f j)) ≤ B) →
          abv ((M : E) * MvPolynomial.aeval v_pt G) ≤ archCap B) := by
  have hInt := mvPoly_isIntegral_of_posWeight_zeroLocus_origin w hw d hd f hf_hom hzero G
  obtain ⟨d_rel, M, hd_rel, hM_pos, Θ, hrel⟩ :=
    exists_monic_int_relation_of_isIntegral_adjoin f G hInt
  let archCap : ℝ → ℝ := fun B => 1 + ∑ k : Fin d_rel, intMvPolyArchBound (Θ k) B
  refine ⟨M, hM_pos, archCap, ?_, ?_⟩
  · intro B
    dsimp [archCap]
    have hnn : 0 ≤ ∑ k : Fin d_rel, intMvPolyArchBound (Θ k) B := by
      refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun e _ => ?_
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_trans zero_le_one (le_max_right B 1)) _)
    linarith
  · intro E _ _ abv v_pt
    have heval := eval_monic_int_relation_in_qAlgebra f G hrel v_pt
    have hroot := abv_root_of_monic_relation_le abv hd_rel heval
    refine ⟨fun hna hf1 => hroot.1 hna fun k =>
      nonarchimedean_eval₂_int_mvPoly_le_one abv hna _ hf1 (Θ k), fun B hfB => ?_⟩
    refine hroot.2.trans ?_
    dsimp [archCap]
    gcongr with k _
    exact abv_eval₂_int_mvPoly_le_archBound abv _ hfB (Θ k)


/-! ## Section 2: All-Genus `(2g, 2g + 1)` Cayley–Hamilton Matrix and Derivation Zero-Locus Theorem -/

/-- Parameter index set `Fin (2g) ⊕ Fin g ⊕ Fin (g + 1)` for translation-depressed hyperelliptic
curves `V^2 = U^(2g + 1) + ∑_{j < 2g} aT_j U^j` together with `Z = U^g + ∑_{k < g} rT_k U^k` and
`W = V + ∑_{k < g + 1} sT_k U^k`. -/
abbrev HypParam (g : ℕ) : Type :=
  Fin (2 * g) ⊕ Fin g ⊕ Fin (g + 1)

/-- Strictly positive quasi-homogeneous weights of `HypParam g`:
`wt(aT_j) = 2(2g + 1 - j) ≥ 4`, `wt(rT_k) = 2(g - k) ≥ 2`, `wt(sT_k) = 2g + 1 - 2k ≥ 1`. -/
def hypParamWeight (g : ℕ) : HypParam g → ℕ
  | Sum.inl j => 2 * (2 * g + 1 - (j : ℕ))
  | Sum.inr (Sum.inl k) => 2 * (g - (k : ℕ))
  | Sum.inr (Sum.inr k) => 2 * g + 1 - 2 * (k : ℕ)

lemma hypParamWeight_pos (g : ℕ) (s : HypParam g) : 1 ≤ hypParamWeight g s := by
  rcases s with j | (k | k)
  · dsimp [hypParamWeight]; have := j.2; omega
  · dsimp [hypParamWeight]; have := k.2; omega
  · dsimp [hypParamWeight]; have := k.2; omega

/-- Free `R[Z]`-module basis index `Fin g ⊕ Fin g` representing `{1, U, ..., U^(g-1)}` and
`{V, U V, ..., U^(g-1) V}` of cardinality `2g`. -/
abbrev HypBasis (g : ℕ) : Type :=
  Fin g ⊕ Fin g

/-- Pole-order weight of each basis element `U^m` (`2m`) and `U^m V` (`2m + 2g + 1`). -/
def hypBasisWeight (g : ℕ) : HypBasis g → ℕ
  | Sum.inl m => 2 * (m : ℕ)
  | Sum.inr m => 2 * (m : ℕ) + (2 * g + 1)

/-- Depressed monic odd-degree hyperelliptic polynomial `U^(2g + 1) + ∑_{j < 2g} aT_j U^j`. -/
def depressedPolyR {R : Type*} [CommRing R] (g : ℕ) (aT : Fin (2 * g) → R) : R[X] :=
  Polynomial.X ^ (2 * g + 1) + ∑ j : Fin (2 * g), Polynomial.C (aT j) * Polynomial.X ^ (j : ℕ)

/-- Monic degree-`g` polynomial `U^g + ∑_{k < g} rT_k U^k`. -/
def monicAPolyR {R : Type*} [CommRing R] (g : ℕ) (rT : Fin g → R) : R[X] :=
  Polynomial.X ^ g + ∑ k : Fin g, Polynomial.C (rT k) * Polynomial.X ^ (k : ℕ)

/-- Degree-`≤ g` polynomial `∑_{k < g + 1} sT_k U^k`. -/
def shiftQPolyR {R : Type*} [CommRing R] (g : ℕ) (sT : Fin (g + 1) → R) : R[X] :=
  ∑ k : Fin (g + 1), Polynomial.C (sT k) * Polynomial.X ^ (k : ℕ)

lemma monicAPolyR_monic_and_natDegree {R : Type*} [CommRing R] [Nontrivial R]
    {g : ℕ} (_hg : 1 ≤ g) (rT : Fin g → R) :
    (monicAPolyR g rT).Monic ∧ (monicAPolyR g rT).natDegree = g := by
  dsimp [monicAPolyR]
  have hsum_lt : (∑ k : Fin g, Polynomial.C (rT k) * Polynomial.X ^ (k : ℕ)).degree <
      (Polynomial.X ^ g : R[X]).degree := by
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe g)).mpr fun k _ => ?_
    refine (Polynomial.degree_C_mul_X_pow_le (k : ℕ) (rT k)).trans_lt ?_
    exact WithBot.coe_lt_coe.mpr k.2
  refine ⟨Polynomial.Monic.add_of_left (Polynomial.monic_X_pow g) hsum_lt, ?_⟩
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt hsum_lt, Polynomial.natDegree_X_pow]

/-- The monic modulus polynomial `A(U) - Z ∈ R[Z][U]` (`natDegree = g` for `1 ≤ g`). -/
def hypModPoly {R : Type*} [CommRing R] (g : ℕ) (rT : Fin g → R) : R[X][X] :=
  (monicAPolyR g rT).map Polynomial.C - Polynomial.C (Polynomial.X : R[X])

lemma hypModPoly_monic_and_natDegree {R : Type*} [CommRing R] [Nontrivial R]
    {g : ℕ} (hg : 1 ≤ g) (rT : Fin g → R) :
    (hypModPoly g rT).Monic ∧ (hypModPoly g rT).natDegree = g := by
  obtain ⟨hmon, hdeg⟩ := monicAPolyR_monic_and_natDegree hg rT
  have hmap_mon : ((monicAPolyR g rT).map (Polynomial.C : R →+* R[X])).Monic :=
    hmon.map Polynomial.C
  have hmap_deg : ((monicAPolyR g rT).map (Polynomial.C : R →+* R[X])).natDegree = g := by
    rw [hmon.natDegree_map, hdeg]
  have hlt : (Polynomial.C (Polynomial.X : R[X])).degree <
      ((monicAPolyR g rT).map (Polynomial.C : R →+* R[X])).degree := by
    rw [Polynomial.degree_eq_natDegree hmap_mon.ne_zero, hmap_deg]
    exact (Polynomial.degree_C_le).trans_lt (WithBot.coe_lt_coe.mpr hg)
  dsimp [hypModPoly]
  rw [sub_eq_add_neg]
  have hlt_neg : (-Polynomial.C (Polynomial.X : R[X])).degree <
      ((monicAPolyR g rT).map (Polynomial.C : R →+* R[X])).degree := by
    rwa [Polynomial.degree_neg]
  refine ⟨hmap_mon.add_of_left hlt_neg, ?_⟩
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt_neg, hmap_deg]

/-- The `2g × 2g` multiplication matrix `M_W` over `R[Z]` representing multiplication by
`W = V + Q(U)` on the basis `{1, U, ..., U^(g-1), V, U V, ..., U^(g-1) V}` modulo `A(U) - Z` and
`V^2 - P₀(U)`. -/
def hypMulMatrix {R : Type*} [CommRing R] (g : ℕ)
    (aT : Fin (2 * g) → R) (rT : Fin g → R) (sT : Fin (g + 1) → R) :
    Matrix (HypBasis g) (HypBasis g) R[X] :=
  let modP : R[X][X] := hypModPoly g rT
  let p0Z : R[X][X] := (depressedPolyR g aT).map Polynomial.C
  let qZ : R[X][X] := (shiftQPolyR g sT).map Polynomial.C
  Matrix.of fun row col =>
    match col, row with
    | Sum.inl m, Sum.inl k => ((qZ * Polynomial.X ^ (m : ℕ)) %ₘ modP).coeff (k : ℕ)
    | Sum.inl m, Sum.inr k => (((Polynomial.X : R[X][X]) ^ (m : ℕ)) %ₘ modP).coeff (k : ℕ)
    | Sum.inr m, Sum.inl k => ((p0Z * Polynomial.X ^ (m : ℕ)) %ₘ modP).coeff (k : ℕ)
    | Sum.inr m, Sum.inr k => ((qZ * Polynomial.X ^ (m : ℕ)) %ₘ modP).coeff (k : ℕ)

lemma hypModPoly_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (g : ℕ) (rT : Fin g → R) :
    (hypModPoly g rT).map (Polynomial.mapRingHom φ) = hypModPoly g (φ ∘ rT) := by
  dsimp [hypModPoly, monicAPolyR]
  simp [Polynomial.map_sum]

lemma hypMulMatrix_map {R S : Type*} [CommRing R] [Nontrivial R] [CommRing S] (φ : R →+* S)
    {g : ℕ} (hg : 1 ≤ g)
    (aT : Fin (2 * g) → R) (rT : Fin g → R) (sT : Fin (g + 1) → R) :
    (hypMulMatrix g aT rT sT).map (Polynomial.mapRingHom φ) =
      hypMulMatrix g (φ ∘ aT) (φ ∘ rT) (sT := φ ∘ sT) := by
  obtain ⟨hmon, _⟩ := hypModPoly_monic_and_natDegree hg rT
  have hP0_map :
      ((depressedPolyR g aT).map (Polynomial.C : R →+* R[X])).map (Polynomial.mapRingHom φ) =
        (depressedPolyR g (φ ∘ aT)).map Polynomial.C := by
    dsimp [depressedPolyR]
    simp [Polynomial.map_sum]
  have hQ_map :
      ((shiftQPolyR g sT).map (Polynomial.C : R →+* R[X])).map (Polynomial.mapRingHom φ) =
        (shiftQPolyR g (φ ∘ sT)).map Polynomial.C := by
    dsimp [shiftQPolyR]
    simp [Polynomial.map_sum]
  have hmod_map := hypModPoly_map φ g rT
  ext row col
  rcases col with m | m <;> rcases row with k | k <;>
    simp only [hypMulMatrix, Matrix.map_apply, Matrix.of_apply] <;>
    rw [← Polynomial.coeff_map, Polynomial.map_modByMonic _ hmon, hmod_map]
  · rw [Polynomial.map_mul, hQ_map, Polynomial.map_pow, Polynomial.map_X]
  · rw [Polynomial.map_pow, Polynomial.map_X]
  · rw [Polynomial.map_mul, hP0_map, Polynomial.map_pow, Polynomial.map_X]
  · rw [Polynomial.map_mul, hQ_map, Polynomial.map_pow, Polynomial.map_X]

/-- **Cayley–Hamilton Annihilation for `hypMulMatrix`**:
In any commutative `R`-algebra `B`, if `u, v : B` satisfy `v^2 = aeval u (depressedPolyR g aT)`,
then `z = aeval u (monicAPolyR g rT)` and `w = v + aeval u (shiftQPolyR g sT)` satisfy the
characteristic polynomial `χ = (hypMulMatrix g aT rT sT).charpoly ∈ R[Z][T]`, i.e.,
`w^(2g) + ∑_{j < 2g} aeval z (χ.coeff j) * w^j = 0`. -/
theorem hypCharpoly_annihilates {R B : Type*} [CommRing R] [Nontrivial R]
    [CommRing B] [Algebra R B]
    {g : ℕ} (hg : 1 ≤ g)
    (aT : Fin (2 * g) → R) (rT : Fin g → R) (sT : Fin (g + 1) → R)
    (u v : B) (hv_sq : v ^ 2 = Polynomial.aeval u (depressedPolyR g aT)) :
    let z : B := Polynomial.aeval u (monicAPolyR g rT)
    let w : B := v + Polynomial.aeval u (shiftQPolyR g sT)
    let χ : R[X][X] := (hypMulMatrix g aT rT sT).charpoly
    w ^ (2 * g) +
      ∑ j : Fin (2 * g), Polynomial.aeval z (χ.coeff (j : ℕ)) * w ^ (j : ℕ) = 0 := by
  classical
  dsimp only
  let z : B := Polynomial.aeval u (monicAPolyR g rT)
  let w : B := v + Polynomial.aeval u (shiftQPolyR g sT)
  let χ : R[X][X] := (hypMulMatrix g aT rT sT).charpoly
  let evZ : R[X] →+* B := (Polynomial.aeval z).toRingHom
  let evZU : R[X][X] →+* B := Polynomial.eval₂RingHom evZ u
  obtain ⟨hmod_mon, hmod_deg⟩ := hypModPoly_monic_and_natDegree hg rT
  have hevZ_C : ∀ c : R, evZ (Polynomial.C c) = algebraMap R B c := by
    intro c; dsimp [evZ]; simp
  have hevZU_mapC : ∀ p : R[X], evZU (p.map Polynomial.C) = Polynomial.aeval u p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | monomial n c =>
        dsimp [evZU]
        rw [Polynomial.map_monomial, Polynomial.eval₂_monomial, hevZ_C,
          Polynomial.aeval_monomial]
  have hevZU_mod : evZU (hypModPoly g rT) = 0 := by
    dsimp [hypModPoly]
    rw [map_sub, hevZU_mapC]
    have hCX : evZU (Polynomial.C (Polynomial.X : R[X])) = z := by
      dsimp [evZU, evZ]; simp
    rw [hCX]
    exact sub_self z
  have hrem_sum : ∀ F : R[X][X],
      ∑ k : Fin g, evZ ((F %ₘ hypModPoly g rT).coeff (k : ℕ)) * u ^ (k : ℕ) = evZU F := by
    intro F
    have hdiv := Polynomial.modByMonic_add_div F (hypModPoly g rT)
    have heval_eq : evZU (F %ₘ hypModPoly g rT) = evZU F := by
      have h := congrArg evZU hdiv
      rw [map_add, map_mul, hevZU_mod, zero_mul, add_zero] at h
      exact h
    rw [← heval_eq]
    by_cases hrem0 : F %ₘ hypModPoly g rT = 0
    · simp [hrem0]
    · have hdeg_lt : (F %ₘ hypModPoly g rT).natDegree < g := by
        have hne1 : hypModPoly g rT ≠ 1 := by
          intro h1
          have := congrArg Polynomial.natDegree h1
          rw [hmod_deg, Polynomial.natDegree_one] at this
          omega
        simpa [hmod_deg] using Polynomial.natDegree_modByMonic_lt F hmod_mon hne1
      dsimp [evZU]
      rw [Polynomial.eval₂_eq_sum_range' (f := evZ) hdeg_lt, ← Fin.sum_univ_eq_sum_range]
  -- Evaluate `M_Bᵀ *ᵥ vBasis = w • vBasis`.
  let M_B : Matrix (HypBasis g) (HypBasis g) B := (hypMulMatrix g aT rT sT).map evZ
  let vBasis : HypBasis g → B
    | Sum.inl m => u ^ (m : ℕ)
    | Sum.inr m => u ^ (m : ℕ) * v
  have hmulVec_one : M_Bᵀ *ᵥ vBasis = w • vBasis := by
    ext col
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      Fintype.sum_sum_type]
    rcases col with m | m
    · simp only [M_B, hypMulMatrix, Matrix.transpose_apply, Matrix.map_apply,
        Matrix.of_apply, vBasis, w]
      have h1 := hrem_sum ((shiftQPolyR g sT).map Polynomial.C * Polynomial.X ^ (m : ℕ))
      have h2 := hrem_sum ((Polynomial.X : R[X][X]) ^ (m : ℕ))
      have hsum1 :
          (∑ x : Fin g,
            evZ ((((shiftQPolyR g sT).map Polynomial.C * Polynomial.X ^ (m : ℕ)) %ₘ
              hypModPoly g rT).coeff (x : ℕ)) * u ^ (x : ℕ)) =
            Polynomial.aeval u (shiftQPolyR g sT) * u ^ (m : ℕ) := by
        rw [h1, map_mul, hevZU_mapC, map_pow]
        have hX : evZU Polynomial.X = u := by dsimp [evZU]; simp
        rw [hX]
      have hsum2 :
          (∑ x : Fin g,
            evZ ((((Polynomial.X : R[X][X]) ^ (m : ℕ)) %ₘ hypModPoly g rT).coeff (x : ℕ)) *
              (u ^ (x : ℕ) * v)) = u ^ (m : ℕ) * v := by
        have hfactor :
            (∑ x : Fin g,
              evZ ((((Polynomial.X : R[X][X]) ^ (m : ℕ)) %ₘ hypModPoly g rT).coeff (x : ℕ)) *
                (u ^ (x : ℕ) * v)) =
            (∑ x : Fin g,
              evZ ((((Polynomial.X : R[X][X]) ^ (m : ℕ)) %ₘ hypModPoly g rT).coeff (x : ℕ)) *
                u ^ (x : ℕ)) * v := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [hfactor, h2, map_pow]
        have hX : evZU Polynomial.X = u := by dsimp [evZU]; simp
        rw [hX]
      rw [hsum1, hsum2]
      ring
    · simp only [M_B, hypMulMatrix, Matrix.transpose_apply, Matrix.map_apply,
        Matrix.of_apply, vBasis, w]
      have h1 := hrem_sum ((depressedPolyR g aT).map Polynomial.C * Polynomial.X ^ (m : ℕ))
      have h2 := hrem_sum ((shiftQPolyR g sT).map Polynomial.C * Polynomial.X ^ (m : ℕ))
      have hsum1 :
          (∑ x : Fin g,
            evZ ((((depressedPolyR g aT).map Polynomial.C * Polynomial.X ^ (m : ℕ)) %ₘ
              hypModPoly g rT).coeff (x : ℕ)) * u ^ (x : ℕ)) =
            v ^ 2 * u ^ (m : ℕ) := by
        rw [h1, map_mul, hevZU_mapC, ← hv_sq, map_pow]
        have hX : evZU Polynomial.X = u := by dsimp [evZU]; simp
        rw [hX]
      have hsum2 :
          (∑ x : Fin g,
            evZ ((((shiftQPolyR g sT).map Polynomial.C * Polynomial.X ^ (m : ℕ)) %ₘ
              hypModPoly g rT).coeff (x : ℕ)) * (u ^ (x : ℕ) * v)) =
            Polynomial.aeval u (shiftQPolyR g sT) * u ^ (m : ℕ) * v := by
        have hfactor :
            (∑ x : Fin g,
              evZ ((((shiftQPolyR g sT).map Polynomial.C * Polynomial.X ^ (m : ℕ)) %ₘ
                hypModPoly g rT).coeff (x : ℕ)) * (u ^ (x : ℕ) * v)) =
            (∑ x : Fin g,
              evZ ((((shiftQPolyR g sT).map Polynomial.C * Polynomial.X ^ (m : ℕ)) %ₘ
                hypModPoly g rT).coeff (x : ℕ)) * u ^ (x : ℕ)) * v := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [hfactor, h2, map_mul, hevZU_mapC, map_pow]
        have hX : evZU Polynomial.X = u := by dsimp [evZU]; simp
        rw [hX]
      rw [hsum1, hsum2]
      ring
  have hmulVec_pow : ∀ r : ℕ, (M_Bᵀ ^ r) *ᵥ vBasis = (w ^ r) • vBasis := by
    intro r
    induction r with
    | zero =>
        ext col
        simp
    | succ r ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hmulVec_one,
          smul_smul, pow_succ', mul_comm]
  -- Apply Cayley–Hamilton to `M_Bᵀ`: `M_Bᵀ.charpoly = M_B.charpoly = χ.map evZ`.
  have hchar_eq : M_Bᵀ.charpoly = χ.map evZ := by
    rw [Matrix.charpoly_transpose]
    dsimp [M_B, χ]
    exact Matrix.charpoly_map (hypMulMatrix g aT rT sT) evZ
  have hCH : Polynomial.aeval M_Bᵀ (χ.map evZ) = 0 := by
    rw [← hchar_eq]
    exact Matrix.aeval_self_charpoly M_Bᵀ
  have hcard : Fintype.card (HypBasis g) = 2 * g := by
    simp [HypBasis, two_mul]
  have hχ_mon : χ.Monic := Matrix.charpoly_monic _
  have hχ_deg : χ.natDegree = 2 * g := by
    rw [Matrix.charpoly_natDegree_eq_dim, hcard]
  have hCH_vec := congrFun (congrArg (fun A => A *ᵥ vBasis) hCH) (Sum.inl ⟨0, hg⟩)
  rw [Matrix.zero_mulVec, Pi.zero_apply] at hCH_vec
  have hmap_deg : (χ.map evZ).natDegree ≤ 2 * g :=
    Polynomial.natDegree_map_le.trans (by rw [hχ_deg])
  have hexpand :
      ((Polynomial.aeval M_Bᵀ (χ.map evZ)) *ᵥ vBasis) (Sum.inl ⟨0, hg⟩) =
        w ^ (2 * g) +
          ∑ j : Fin (2 * g), evZ (χ.coeff (j : ℕ)) * w ^ (j : ℕ) := by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hmap_deg)]
    have hsum_apply :
        ((∑ i ∈ Finset.range (2 * g + 1), (χ.map evZ).coeff i • M_Bᵀ ^ i) *ᵥ vBasis)
            (Sum.inl ⟨0, hg⟩) =
          ∑ i ∈ Finset.range (2 * g + 1),
            (χ.map evZ).coeff i * ((M_Bᵀ ^ i *ᵥ vBasis) (Sum.inl ⟨0, hg⟩)) := by
      induction (Finset.range (2 * g + 1)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Matrix.add_mulVec, Pi.add_apply, ih,
            Finset.sum_insert ha, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    rw [hsum_apply, Finset.sum_range_succ, add_comm]
    have hv0 : vBasis (Sum.inl ⟨0, hg⟩) = 1 := by dsimp [vBasis]; simp
    have htop :
        (χ.map evZ).coeff (2 * g) * ((M_Bᵀ ^ (2 * g) *ᵥ vBasis) (Sum.inl ⟨0, hg⟩)) =
          w ^ (2 * g) := by
      rw [Polynomial.coeff_map, ← hχ_deg, hχ_mon.coeff_natDegree, map_one, one_mul,
        hχ_deg, hmulVec_pow (2 * g), Pi.smul_apply, hv0, smul_eq_mul, mul_one]
    rw [htop]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_map, hmulVec_pow (j : ℕ), Pi.smul_apply, hv0, smul_eq_mul, mul_one]
  rw [hexpand] at hCH_vec
  exact hCH_vec

/-! ### Integer-Indexed Weighted Homogeneity of `hypMulMatrix` and its Characteristic Polynomial -/

/-- Universal depressed hyperelliptic characteristic polynomial over `MvPolynomial (HypParam g) ℚ`. -/
def universalHypMulMatrix (g : ℕ) :
    Matrix (HypBasis g) (HypBasis g) (MvPolynomial (HypParam g) ℚ)[X] :=
  hypMulMatrix g
    (fun j => MvPolynomial.X (Sum.inl j))
    (fun k => MvPolynomial.X (Sum.inr (Sum.inl k)))
    (fun k => MvPolynomial.X (Sum.inr (Sum.inr k)))

def universalHypCharpoly (g : ℕ) : (MvPolynomial (HypParam g) ℚ)[X][X] :=
  (universalHypMulMatrix g).charpoly

/-- `ℤ`-indexed weighted homogeneity on `MvPolynomial (HypParam g) ℚ` (automatically `= 0` whenever
`N < 0`). -/
private def IsWTHom (g : ℕ) (N : ℤ) (p : MvPolynomial (HypParam g) ℚ) : Prop :=
  ∀ e ∈ p.support, (Finsupp.weight (hypParamWeight g) e : ℤ) = N

private lemma isWTHom_zero (g : ℕ) (N : ℤ) : IsWTHom g N 0 := by
  intro e he; simp at he

private lemma isWTHom_eq_zero_of_neg {g : ℕ} {N : ℤ} (hN : N < 0)
    {p : MvPolynomial (HypParam g) ℚ} (hp : IsWTHom g N p) : p = 0 := by
  by_contra hne
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hne
  have hwt := hp e he
  have hnn : (0 : ℤ) ≤ (Finsupp.weight (hypParamWeight g) e : ℤ) := Nat.cast_nonneg _
  omega

private lemma isWTHom_to_isWeightedHomogeneous {g : ℕ} {n : ℕ}
    {p : MvPolynomial (HypParam g) ℚ} (hp : IsWTHom g (n : ℤ) p) :
    p.IsWeightedHomogeneous (hypParamWeight g) n := by
  intro e he
  have h := hp e (MvPolynomial.mem_support_iff.mpr he)
  exact_mod_cast h

private lemma isWTHom_add {g : ℕ} {N : ℤ} {p q : MvPolynomial (HypParam g) ℚ}
    (hp : IsWTHom g N p) (hq : IsWTHom g N q) : IsWTHom g N (p + q) := by
  intro e he
  rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h1 | h2
  · exact hp e h1
  · exact hq e h2

private lemma isWTHom_neg {g : ℕ} {N : ℤ} {p : MvPolynomial (HypParam g) ℚ}
    (hp : IsWTHom g N p) : IsWTHom g N (-p) := by
  intro e he
  rw [MvPolynomial.support_neg] at he
  exact hp e he

private lemma isWTHom_sub {g : ℕ} {N : ℤ} {p q : MvPolynomial (HypParam g) ℚ}
    (hp : IsWTHom g N p) (hq : IsWTHom g N q) : IsWTHom g N (p - q) := by
  rw [sub_eq_add_neg]
  exact isWTHom_add hp (isWTHom_neg hq)

private lemma isWTHom_C (g : ℕ) (q : ℚ) : IsWTHom g 0 (MvPolynomial.C q) := by
  intro e he
  rw [MvPolynomial.C_apply, MvPolynomial.support_monomial] at he
  split_ifs at he with hq
  · simp at he
  · rw [Finset.mem_singleton] at he
    subst he
    simp

private lemma isWTHom_one (g : ℕ) : IsWTHom g 0 1 := by
  simpa using isWTHom_C g 1

private lemma isWTHom_mul {g : ℕ} {N₁ N₂ : ℤ} {p q : MvPolynomial (HypParam g) ℚ}
    (hp : IsWTHom g N₁ p) (hq : IsWTHom g N₂ q) : IsWTHom g (N₁ + N₂) (p * q) := by
  by_cases hN₁ : N₁ < 0
  · rw [isWTHom_eq_zero_of_neg hN₁ hp, zero_mul]; exact isWTHom_zero g _
  by_cases hN₂ : N₂ < 0
  · rw [isWTHom_eq_zero_of_neg hN₂ hq, mul_zero]; exact isWTHom_zero g _
  push Not at hN₁ hN₂
  lift N₁ to ℕ using hN₁
  lift N₂ to ℕ using hN₂
  have hp' := isWTHom_to_isWeightedHomogeneous hp
  have hq' := isWTHom_to_isWeightedHomogeneous hq
  have hmul := hp'.mul hq'
  intro e he
  have h := hmul (MvPolynomial.mem_support_iff.mp he)
  exact_mod_cast h

/-- `ℤ`-indexed `Z`-weighted homogeneity on `(MvPolynomial (HypParam g) ℚ)[Z]` where `wt(Z) = 2g`. -/
private def IsZWTHom (g : ℕ) (N : ℤ) (P : (MvPolynomial (HypParam g) ℚ)[X]) : Prop :=
  ∀ i : ℕ, IsWTHom g (N - 2 * (g : ℤ) * (i : ℤ)) (P.coeff i)

private lemma isZWTHom_zero (g : ℕ) (N : ℤ) : IsZWTHom g N 0 := by
  intro i; simp [isWTHom_zero]

private lemma isZWTHom_add {g : ℕ} {N : ℤ} {P Q : (MvPolynomial (HypParam g) ℚ)[X]}
    (hP : IsZWTHom g N P) (hQ : IsZWTHom g N Q) : IsZWTHom g N (P + Q) := by
  intro i; rw [Polynomial.coeff_add]; exact isWTHom_add (hP i) (hQ i)

private lemma isZWTHom_neg {g : ℕ} {N : ℤ} {P : (MvPolynomial (HypParam g) ℚ)[X]}
    (hP : IsZWTHom g N P) : IsZWTHom g N (-P) := by
  intro i; rw [Polynomial.coeff_neg]; exact isWTHom_neg (hP i)

private lemma isZWTHom_sub {g : ℕ} {N : ℤ} {P Q : (MvPolynomial (HypParam g) ℚ)[X]}
    (hP : IsZWTHom g N P) (hQ : IsZWTHom g N Q) : IsZWTHom g N (P - Q) := by
  rw [sub_eq_add_neg]; exact isZWTHom_add hP (isZWTHom_neg hQ)

private lemma isZWTHom_sum {ι : Type*} (s : Finset ι) {g : ℕ} {N : ℤ}
    (f : ι → (MvPolynomial (HypParam g) ℚ)[X])
    (hf : ∀ x ∈ s, IsZWTHom g N (f x)) : IsZWTHom g N (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isZWTHom_zero]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isZWTHom_add (hf a (Finset.mem_insert_self a s))
        (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

private lemma isZWTHom_mul {g : ℕ} {N₁ N₂ : ℤ} {P Q : (MvPolynomial (HypParam g) ℚ)[X]}
    (hP : IsZWTHom g N₁ P) (hQ : IsZWTHom g N₂ Q) : IsZWTHom g (N₁ + N₂) (P * Q) := by
  intro i
  rw [Polynomial.coeff_mul]
  have hsum : ∀ s : Finset (ℕ × ℕ),
      (∀ ab ∈ s, ab.1 + ab.2 = i) →
      IsWTHom g (N₁ + N₂ - 2 * (g : ℤ) * (i : ℤ))
        (∑ ab ∈ s, P.coeff ab.1 * Q.coeff ab.2) := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => simp [isWTHom_zero]
    | @insert ab s hab ih =>
        rw [Finset.sum_insert hab]
        refine isWTHom_add ?_ (ih fun x hx => hs x (Finset.mem_insert_of_mem hx))
        have hij : ab.1 + ab.2 = i := hs ab (Finset.mem_insert_self ab s)
        have hwt := isWTHom_mul (hP ab.1) (hQ ab.2)
        have heq : (N₁ - 2 * (g : ℤ) * (ab.1 : ℤ)) + (N₂ - 2 * (g : ℤ) * (ab.2 : ℤ)) =
            N₁ + N₂ - 2 * (g : ℤ) * (i : ℤ) := by
          subst hij; push_cast; ring
        rwa [heq] at hwt
  exact hsum _ fun ab hab => Finset.HasAntidiagonal.mem_antidiagonal.mp hab

/-- `ℤ`-indexed `(U, Z)`-weighted homogeneity on `(MvPolynomial (HypParam g) ℚ)[Z][U]` where
`wt(U) = 2` and `wt(Z) = 2g`. -/
private def IsUZWTHom (g : ℕ) (N : ℤ) (F : (MvPolynomial (HypParam g) ℚ)[X][X]) : Prop :=
  ∀ d : ℕ, IsZWTHom g (N - 2 * (d : ℤ)) (F.coeff d)

private lemma isUZWTHom_add {g : ℕ} {N : ℤ} {F G : (MvPolynomial (HypParam g) ℚ)[X][X]}
    (hF : IsUZWTHom g N F) (hG : IsUZWTHom g N G) : IsUZWTHom g N (F + G) := by
  intro d; rw [Polynomial.coeff_add]; exact isZWTHom_add (hF d) (hG d)

private lemma isUZWTHom_sub {g : ℕ} {N : ℤ} {F G : (MvPolynomial (HypParam g) ℚ)[X][X]}
    (hF : IsUZWTHom g N F) (hG : IsUZWTHom g N G) : IsUZWTHom g N (F - G) := by
  intro d; rw [Polynomial.coeff_sub]; exact isZWTHom_sub (hF d) (hG d)

private lemma isUZWTHom_mul {g : ℕ} {N₁ N₂ : ℤ} {F G : (MvPolynomial (HypParam g) ℚ)[X][X]}
    (hF : IsUZWTHom g N₁ F) (hG : IsUZWTHom g N₂ G) : IsUZWTHom g (N₁ + N₂) (F * G) := by
  intro d
  rw [Polynomial.coeff_mul]
  refine isZWTHom_sum _ _ fun ab hab => ?_
  have hd : ab.1 + ab.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  have hwt := isZWTHom_mul (hF ab.1) (hG ab.2)
  have heq : (N₁ - 2 * (ab.1 : ℤ)) + (N₂ - 2 * (ab.2 : ℤ)) = N₁ + N₂ - 2 * (d : ℤ) := by
    subst hd; push_cast; ring
  rwa [heq] at hwt

private lemma isUZWTHom_X_pow (g m : ℕ) :
    IsUZWTHom g (2 * (m : ℤ)) ((Polynomial.X : (MvPolynomial (HypParam g) ℚ)[X][X]) ^ m) := by
  intro d i
  rw [Polynomial.coeff_X_pow]
  split_ifs with hdm
  · subst hdm
    rw [sub_self, zero_sub]
    rw [Polynomial.coeff_one]
    split_ifs with hi0
    · subst hi0; simpa using isWTHom_one g
    · exact isWTHom_zero g _
  · rw [Polynomial.coeff_zero]; exact isWTHom_zero g _

private lemma isUZWTHom_modByMonic {g : ℕ} (_hg : 1 ≤ g)
    {M : (MvPolynomial (HypParam g) ℚ)[X][X]}
    (hM_mon : M.Monic) (hM_deg : M.natDegree = g)
    (hM_hom : IsUZWTHom g (2 * (g : ℤ)) M) :
    ∀ (N : ℤ) (F : (MvPolynomial (HypParam g) ℚ)[X][X]),
      IsUZWTHom g N F → IsUZWTHom g N (F %ₘ M) := by
  intro N F
  suffices h : ∀ D : ℕ, ∀ F : (MvPolynomial (HypParam g) ℚ)[X][X],
      F.natDegree ≤ D → IsUZWTHom g N F → IsUZWTHom g N (F %ₘ M) from h F.natDegree F le_rfl
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro F hFD hF_hom
    by_cases hF0 : F = 0
    · subst hF0; rwa [Polynomial.zero_modByMonic]
    by_cases hlt : F.natDegree < g
    · have hlt' : F.degree < M.degree := by
        rw [Polynomial.degree_eq_natDegree hF0, Polynomial.degree_eq_natDegree hM_mon.ne_zero,
          hM_deg]
        exact WithBot.coe_lt_coe.mpr hlt
      rwa [Polynomial.modByMonic_eq_self_iff hM_mon |>.mpr hlt']
    · push Not at hlt
      let d := F.natDegree
      let step : (MvPolynomial (HypParam g) ℚ)[X][X] :=
        Polynomial.C F.leadingCoeff * Polynomial.X ^ (d - g) * M
      let F' := F - step
      have hmod_eq : F %ₘ M = F' %ₘ M := by
        let Q_step := Polynomial.C F.leadingCoeff *
          (Polynomial.X : (MvPolynomial (HypParam g) ℚ)[X][X]) ^ (d - g)
        have hdiv' := Polynomial.modByMonic_add_div F' M
        have hF_split : (F' %ₘ M) + M * ((F' /ₘ M) + Q_step) = F := by
          calc
            (F' %ₘ M) + M * ((F' /ₘ M) + Q_step)
                = ((F' %ₘ M) + M * (F' /ₘ M)) + M * Q_step := by ring
            _ = F' + M * Q_step := by rw [hdiv']
            _ = F := by dsimp [F', step, Q_step]; ring
        have hdeg_rem : (F' %ₘ M).degree < M.degree :=
          Polynomial.degree_modByMonic_lt F' hM_mon
        exact (Polynomial.div_modByMonic_unique (F' /ₘ M + Q_step) (F' %ₘ M) hM_mon
          ⟨hF_split, hdeg_rem⟩).2
      have hstep_hom : IsUZWTHom g N step := by
        have hC_hom : IsUZWTHom g (N - 2 * (d : ℤ)) (Polynomial.C F.leadingCoeff) := by
          intro k
          rw [Polynomial.coeff_C]
          split_ifs with hk0
          · subst hk0; simpa [d] using hF_hom F.natDegree
          · exact isZWTHom_zero g _
        have h1 := isUZWTHom_mul hC_hom (isUZWTHom_X_pow g (d - g))
        have h2 := isUZWTHom_mul h1 hM_hom
        have heq : (N - 2 * (d : ℤ) + 2 * ((d - g : ℕ) : ℤ)) + 2 * (g : ℤ) = N := by
          have : g ≤ d := hlt
          omega
        rwa [heq] at h2
      have hF'_hom : IsUZWTHom g N F' := isUZWTHom_sub hF_hom hstep_hom
      by_cases hF'0 : F' = 0
      · rw [hmod_eq, hF'0, Polynomial.zero_modByMonic]
        exact fun _ => isZWTHom_zero g _
      · have hstep_deg : step.natDegree = d := by
          dsimp [step]
          have hCX_ne : (Polynomial.C F.leadingCoeff *
              (Polynomial.X : (MvPolynomial (HypParam g) ℚ)[X][X]) ^ (d - g)) ≠ 0 := by
            intro h0
            have hc := congrArg (fun p => p.coeff (d - g)) h0
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
              Polynomial.coeff_zero] at hc
            exact Polynomial.leadingCoeff_ne_zero.mpr hF0 hc
          rw [mul_comm _ M, hM_mon.natDegree_mul' hCX_ne, Polynomial.C_mul_X_pow_eq_monomial,
            Polynomial.natDegree_monomial_eq _ (Polynomial.leadingCoeff_ne_zero.mpr hF0), hM_deg]
          have : g ≤ d := hlt
          omega
        have hstep_lc : step.coeff d = F.coeff d := by
          have h1 : step.coeff step.natDegree = step.leadingCoeff := rfl
          rw [hstep_deg] at h1
          rw [h1]
          dsimp [step]
          rw [Polynomial.leadingCoeff_mul_monic hM_mon, Polynomial.C_mul_X_pow_eq_monomial,
            Polynomial.leadingCoeff_monomial]
          rfl
        have hF'_lt : F'.natDegree < d := by
          refine lt_of_le_of_ne ?_ ?_
          · exact (Polynomial.natDegree_sub_le F step).trans (max_le le_rfl hstep_deg.le)
          · intro heq_d
            have hc0 : F'.coeff d = 0 := by
              dsimp [F']; rw [Polynomial.coeff_sub, hstep_lc, sub_self]
            have hlc_ne : F'.coeff F'.natDegree ≠ 0 :=
              Polynomial.leadingCoeff_ne_zero.mpr hF'0
            rw [heq_d] at hlc_ne
            exact hlc_ne hc0
        rw [hmod_eq]
        exact ih F'.natDegree (lt_of_lt_of_le hF'_lt hFD) F' le_rfl hF'_hom

private lemma isWTHom_X_hypParam (g : ℕ) (s : HypParam g) :
    IsWTHom g (hypParamWeight g s : ℤ) (MvPolynomial.X s) := by
  intro e he
  rw [MvPolynomial.X, MvPolynomial.support_monomial] at he
  simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at he
  subst he
  simp [Finsupp.weight_apply]

private lemma universalHypMulMatrix_isZWTHom {g : ℕ} (hg : 1 ≤ g)
    (row col : HypBasis g) :
    IsZWTHom g ((2 * (g : ℤ) + 1) + (hypBasisWeight g col : ℤ) - (hypBasisWeight g row : ℤ))
      (universalHypMulMatrix g row col) := by
  let aU : Fin (2 * g) → MvPolynomial (HypParam g) ℚ := fun j => MvPolynomial.X (Sum.inl j)
  let rU : Fin g → MvPolynomial (HypParam g) ℚ := fun k => MvPolynomial.X (Sum.inr (Sum.inl k))
  let sU : Fin (g + 1) → MvPolynomial (HypParam g) ℚ := fun k => MvPolynomial.X (Sum.inr (Sum.inr k))
  obtain ⟨hmod_mon, hmod_deg⟩ := hypModPoly_monic_and_natDegree hg rU
  have hmod_hom : IsUZWTHom g (2 * (g : ℤ)) (hypModPoly g rU) := by
    dsimp [hypModPoly, monicAPolyR]
    rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
    refine isUZWTHom_sub (isUZWTHom_add (isUZWTHom_X_pow g g) ?_) ?_
    · intro d
      rw [Polynomial.finsetSum_coeff]
      refine isZWTHom_sum _ _ fun k _ => ?_
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with hdk
      · subst hdk
        rw [mul_one]
        intro i
        rw [Polynomial.coeff_C]
        split_ifs with hi0
        · subst hi0
          have hw : (hypParamWeight g (Sum.inr (Sum.inl k)) : ℤ) =
              2 * (g : ℤ) - 2 * ((k : ℕ) : ℤ) - 2 * (g : ℤ) * ((0 : ℕ) : ℤ) := by
            dsimp [hypParamWeight]; have := k.2; omega
          simpa [hw] using isWTHom_X_hypParam g (Sum.inr (Sum.inl k))
        · exact isWTHom_zero g _
      · rw [mul_zero]; exact isZWTHom_zero g _
    · intro d
      rw [Polynomial.coeff_C]
      split_ifs with hd0
      · subst hd0
        intro i
        rw [Polynomial.coeff_X]
        split_ifs with hi1
        · subst hi1
          have hw : (2 * (g : ℤ) - 2 * ((0 : ℕ) : ℤ) - 2 * (g : ℤ) * ((1 : ℕ) : ℤ)) = 0 := by ring
          rw [hw]; exact isWTHom_one g
        · exact isWTHom_zero g _
      · exact isZWTHom_zero g _
  have hQ_hom : IsUZWTHom g (2 * (g : ℤ) + 1) ((shiftQPolyR g sU).map Polynomial.C) := by
    dsimp [shiftQPolyR]
    rw [Polynomial.map_sum]
    intro d
    rw [Polynomial.finsetSum_coeff]
    refine isZWTHom_sum _ _ fun k _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with hdk
    · subst hdk; rw [mul_one]
      intro i; rw [Polynomial.coeff_C]
      split_ifs with hi0
      · subst hi0
        have hw : (hypParamWeight g (Sum.inr (Sum.inr k)) : ℤ) =
            2 * (g : ℤ) + 1 - 2 * ((k : ℕ) : ℤ) - 2 * (g : ℤ) * ((0 : ℕ) : ℤ) := by
          dsimp [hypParamWeight]; have := k.2; omega
        simpa [hw] using isWTHom_X_hypParam g (Sum.inr (Sum.inr k))
      · exact isWTHom_zero g _
    · rw [mul_zero]; exact isZWTHom_zero g _
  have hP0_hom : IsUZWTHom g (2 * (2 * (g : ℤ) + 1)) ((depressedPolyR g aU).map Polynomial.C) := by
    dsimp [depressedPolyR]
    rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
    refine isUZWTHom_add (by simpa [two_mul, mul_add] using isUZWTHom_X_pow g (2 * g + 1)) ?_
    intro d
    rw [Polynomial.finsetSum_coeff]
    refine isZWTHom_sum _ _ fun j _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with hdj
    · subst hdj; rw [mul_one]
      intro i; rw [Polynomial.coeff_C]
      split_ifs with hi0
      · subst hi0
        have hw : (hypParamWeight g (Sum.inl j) : ℤ) =
            2 * (2 * (g : ℤ) + 1) - 2 * ((j : ℕ) : ℤ) - 2 * (g : ℤ) * ((0 : ℕ) : ℤ) := by
          dsimp [hypParamWeight]; have := j.2; omega
        simpa [hw] using isWTHom_X_hypParam g (Sum.inl j)
      · exact isWTHom_zero g _
    · rw [mul_zero]; exact isZWTHom_zero g _
  rcases col with m | m <;> rcases row with k | k
  · have h := isUZWTHom_modByMonic hg hmod_mon hmod_deg hmod_hom
      ((2 * (g : ℤ) + 1) + 2 * (m : ℤ))
      ((shiftQPolyR g sU).map Polynomial.C * Polynomial.X ^ (m : ℕ))
      (isUZWTHom_mul hQ_hom (isUZWTHom_X_pow g m)) (k : ℕ)
    simp only [universalHypMulMatrix, hypMulMatrix, Matrix.of_apply, hypBasisWeight]
    exact h
  · have h := isUZWTHom_modByMonic hg hmod_mon hmod_deg hmod_hom
      (2 * (m : ℤ)) ((Polynomial.X : (MvPolynomial (HypParam g) ℚ)[X][X]) ^ (m : ℕ))
      (isUZWTHom_X_pow g m) (k : ℕ)
    simp only [universalHypMulMatrix, hypMulMatrix, Matrix.of_apply, hypBasisWeight]
    have heq : 2 * ((m : ℕ) : ℤ) - 2 * ((k : ℕ) : ℤ) =
        2 * (g : ℤ) + 1 + 2 * ((m : ℕ) : ℤ) - ↑(2 * (k : ℕ) + (2 * g + 1)) := by
      push_cast; ring
    rwa [heq] at h
  · have h := isUZWTHom_modByMonic hg hmod_mon hmod_deg hmod_hom
      (2 * (2 * (g : ℤ) + 1) + 2 * (m : ℤ))
      ((depressedPolyR g aU).map Polynomial.C * Polynomial.X ^ (m : ℕ))
      (isUZWTHom_mul hP0_hom (isUZWTHom_X_pow g m)) (k : ℕ)
    simp only [universalHypMulMatrix, hypMulMatrix, Matrix.of_apply, hypBasisWeight]
    have heq : 2 * (2 * (g : ℤ) + 1) + 2 * ((m : ℕ) : ℤ) - 2 * ((k : ℕ) : ℤ) =
        2 * (g : ℤ) + 1 + ↑(2 * (m : ℕ) + (2 * g + 1)) - 2 * ((k : ℕ) : ℤ) := by
      push_cast; ring
    rwa [heq] at h
  · have h := isUZWTHom_modByMonic hg hmod_mon hmod_deg hmod_hom
      ((2 * (g : ℤ) + 1) + 2 * (m : ℤ))
      ((shiftQPolyR g sU).map Polynomial.C * Polynomial.X ^ (m : ℕ))
      (isUZWTHom_mul hQ_hom (isUZWTHom_X_pow g m)) (k : ℕ)
    simp only [universalHypMulMatrix, hypMulMatrix, Matrix.of_apply, hypBasisWeight]
    have heq : 2 * (g : ℤ) + 1 + 2 * ((m : ℕ) : ℤ) - 2 * ((k : ℕ) : ℤ) =
        2 * (g : ℤ) + 1 + ↑(2 * (m : ℕ) + (2 * g + 1)) -
          ↑(2 * (k : ℕ) + (2 * g + 1)) := by
      push_cast; ring
    rwa [heq] at h

/-- **Telescoping Permutation-Weight Theorem for `universalHypCharpoly`**:
For every `j, i : ℕ`, the `(i, j)`-coefficient `((universalHypCharpoly g).coeff j).coeff i` has
exact integer weight `2g(2g + 1) - (2g * i + (2g + 1) * j)`. In particular, it vanishes whenever
`2g * i + (2g + 1) * j > 2g(2g + 1)`. -/
theorem universalHypCharpoly_coeff_isWTHom {g : ℕ} (hg : 1 ≤ g) (j i : ℕ) :
    IsWTHom g (2 * (g : ℤ) * (2 * (g : ℤ) + 1) - (2 * (g : ℤ) * (i : ℤ) + (2 * (g : ℤ) + 1) * (j : ℤ)))
      (((universalHypCharpoly g).coeff j).coeff i) := by
  classical
  let IsTZHom : ℤ → (MvPolynomial (HypParam g) ℚ)[X][X] → Prop := fun N P =>
    ∀ d : ℕ, IsZWTHom g (N - (2 * (g : ℤ) + 1) * (d : ℤ)) (P.coeff d)
  have hTZ_zero : ∀ N, IsTZHom N 0 := fun N d => by simp [isZWTHom_zero]
  have hTZ_add : ∀ {N P Q}, IsTZHom N P → IsTZHom N Q → IsTZHom N (P + Q) :=
    fun hP hQ d => by rw [Polynomial.coeff_add]; exact isZWTHom_add (hP d) (hQ d)
  have hTZ_neg : ∀ {N P}, IsTZHom N P → IsTZHom N (-P) :=
    fun hP d => by rw [Polynomial.coeff_neg]; exact isZWTHom_neg (hP d)
  have hTZ_mul : ∀ {N₁ N₂ P Q}, IsTZHom N₁ P → IsTZHom N₂ Q → IsTZHom (N₁ + N₂) (P * Q) := by
    intro N₁ N₂ P Q hP hQ d
    rw [Polynomial.coeff_mul]
    refine isZWTHom_sum _ _ fun ab hab => ?_
    have hd : ab.1 + ab.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have hwt := isZWTHom_mul (hP ab.1) (hQ ab.2)
    have heq : (N₁ - (2 * (g : ℤ) + 1) * (ab.1 : ℤ)) + (N₂ - (2 * (g : ℤ) + 1) * (ab.2 : ℤ)) =
        N₁ + N₂ - (2 * (g : ℤ) + 1) * (d : ℤ) := by
      subst hd; push_cast; ring
    rwa [heq] at hwt
  let CM : Matrix (HypBasis g) (HypBasis g) (MvPolynomial (HypParam g) ℚ)[X][X] :=
    Matrix.charmatrix (universalHypMulMatrix g)
  have hCM_entry : ∀ r c : HypBasis g,
      IsTZHom ((2 * (g : ℤ) + 1) + (hypBasisWeight g c : ℤ) - (hypBasisWeight g r : ℤ))
        (CM r c) := by
    intro r c d
    by_cases hrc : r = c
    · subst hrc
      dsimp [CM]
      rw [Matrix.charmatrix_apply_eq, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
      refine isZWTHom_sub ?_ ?_
      · split_ifs with hd1
        · subst hd1
          intro m
          rw [Polynomial.coeff_one]
          split_ifs with hm0
          · subst hm0
            have hw : (2 * (g : ℤ) + 1 + (hypBasisWeight g r : ℤ) - (hypBasisWeight g r : ℤ) -
                (2 * (g : ℤ) + 1) * ((1 : ℕ) : ℤ) - 2 * (g : ℤ) * ((0 : ℕ) : ℤ)) = 0 := by ring
            rw [hw]; exact isWTHom_one g
          · exact isWTHom_zero g _
        · exact isZWTHom_zero g _
      · split_ifs with hd0
        · subst hd0
          have hw : (2 * (g : ℤ) + 1 + (hypBasisWeight g r : ℤ) - (hypBasisWeight g r : ℤ) -
              (2 * (g : ℤ) + 1) * ((0 : ℕ) : ℤ)) =
              2 * (g : ℤ) + 1 + (hypBasisWeight g r : ℤ) - (hypBasisWeight g r : ℤ) := by ring
          simpa [hw] using universalHypMulMatrix_isZWTHom hg r r
        · exact isZWTHom_zero g _
    · dsimp [CM]
      rw [Matrix.charmatrix_apply_ne _ _ _ hrc, Polynomial.coeff_neg, Polynomial.coeff_C]
      split_ifs with hd0
      · subst hd0
        have hw : (2 * (g : ℤ) + 1 + (hypBasisWeight g c : ℤ) - (hypBasisWeight g r : ℤ) -
            (2 * (g : ℤ) + 1) * ((0 : ℕ) : ℤ)) =
            2 * (g : ℤ) + 1 + (hypBasisWeight g c : ℤ) - (hypBasisWeight g r : ℤ) := by ring
        simpa [hw] using isZWTHom_neg (universalHypMulMatrix_isZWTHom hg r c)
      · rw [neg_zero]; exact isZWTHom_zero g _
  have hTZ_prod : ∀ (σ : Equiv.Perm (HypBasis g)) (s : Finset (HypBasis g)),
      IsTZHom (∑ c ∈ s, ((2 * (g : ℤ) + 1) + (hypBasisWeight g c : ℤ) -
        (hypBasisWeight g (σ c) : ℤ)))
        (∏ c ∈ s, CM (σ c) c) := by
    intro σ s
    induction s using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty, Finset.prod_empty]
        intro d; rw [Polynomial.coeff_one]
        split_ifs with hd0
        · subst hd0
          intro m; rw [Polynomial.coeff_one]
          split_ifs with hm0
          · subst hm0; simpa using isWTHom_one g
          · exact isWTHom_zero g _
        · exact isZWTHom_zero g _
    | @insert c s hc ih =>
        rw [Finset.sum_insert hc, Finset.prod_insert hc]
        exact hTZ_mul (hCM_entry (σ c) c) ih
  have hcard : Fintype.card (HypBasis g) = 2 * g := by simp [HypBasis, two_mul]
  have hdet : IsTZHom (2 * (g : ℤ) * (2 * (g : ℤ) + 1)) CM.det := by
    rw [Matrix.det_apply]
    have hsum_perm : ∀ s : Finset (Equiv.Perm (HypBasis g)),
        IsTZHom (2 * (g : ℤ) * (2 * (g : ℤ) + 1))
          (∑ σ ∈ s, Equiv.Perm.sign σ • ∏ c : HypBasis g, CM (σ c) c) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [hTZ_zero]
      | @insert σ s hσ ih =>
          rw [Finset.sum_insert hσ]
          refine hTZ_add ?_ ih
          have htele :
              (∑ c : HypBasis g, ((2 * (g : ℤ) + 1) + (hypBasisWeight g c : ℤ) -
                (hypBasisWeight g (σ c) : ℤ))) = 2 * (g : ℤ) * (2 * (g : ℤ) + 1) := by
            simp only [add_sub_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
            have hcomp : (∑ c : HypBasis g, (hypBasisWeight g (σ c) : ℤ)) =
                ∑ c : HypBasis g, (hypBasisWeight g c : ℤ) :=
              Equiv.sum_comp σ fun x => (hypBasisWeight g x : ℤ)
            rw [hcomp, sub_self, add_zero]
            push_cast; ring
          have hp := hTZ_prod σ Finset.univ
          rw [htele] at hp
          generalize (∏ c : HypBasis g, CM (σ c) c) = Pprod at hp ⊢
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
          · rw [h1, one_smul]; exact hp
          · have hm1_eq : (-1 : ℤˣ) • Pprod = -Pprod := by
              ext d m e
              simp [Units.smul_def]
            rw [hm1, hm1_eq]
            exact hTZ_neg hp
    exact hsum_perm Finset.univ
  have h := hdet j i
  have heq : (2 * (g : ℤ) * (2 * (g : ℤ) + 1) - (2 * (g : ℤ) + 1) * (j : ℤ) -
      2 * (g : ℤ) * (i : ℤ)) =
      2 * (g : ℤ) * (2 * (g : ℤ) + 1) - (2 * (g : ℤ) * (i : ℤ) + (2 * (g : ℤ) + 1) * (j : ℤ)) := by
    ring
  rwa [heq] at h

/-! ### Nonleading Characteristic Coefficients, Master Expansion, and Derivation Zero-Locus Theorem -/

/-- Index type of all positive-weight nonleading coefficients `((universalHypCharpoly g).coeff j).coeff i`
with `j < 2g`, `i < 2g + 1`, and pole order `2g * i + (2g + 1) * j < 2g(2g + 1)`. -/
abbrev HypCoeffIdx (g : ℕ) : Type :=
  { p : Fin (2 * g) × Fin (2 * g + 1) //
    2 * g * (p.2 : ℕ) + (2 * g + 1) * (p.1 : ℕ) < 2 * g * (2 * g + 1) }

/-- Pole order `2g * i + (2g + 1) * j` associated to `idx : HypCoeffIdx g`. -/
def hypPoleOrder (g : ℕ) (idx : HypCoeffIdx g) : ℕ :=
  2 * g * (idx.1.2 : ℕ) + (2 * g + 1) * (idx.1.1 : ℕ)

/-- Quasi-homogeneous weight `2g(2g + 1) - (2g * i + (2g + 1) * j) ≥ 1` of `hypCharCoeff g idx`. -/
def hypCharCoeffWeight (g : ℕ) (idx : HypCoeffIdx g) : ℕ :=
  2 * g * (2 * g + 1) - hypPoleOrder g idx

lemma hypCharCoeffWeight_pos (g : ℕ) (idx : HypCoeffIdx g) :
    1 ≤ hypCharCoeffWeight g idx := by
  dsimp [hypCharCoeffWeight, hypPoleOrder]
  have h := idx.2
  omega

/-- The nonleading universal characteristic polynomial coefficient `c_{j, i}`. -/
def hypCharCoeff (g : ℕ) (idx : HypCoeffIdx g) : MvPolynomial (HypParam g) ℚ :=
  ((universalHypCharpoly g).coeff (idx.1.1 : ℕ)).coeff (idx.1.2 : ℕ)

theorem hypCharCoeff_isWeightedHomogeneous {g : ℕ} (hg : 1 ≤ g) (idx : HypCoeffIdx g) :
    (hypCharCoeff g idx).IsWeightedHomogeneous (hypParamWeight g) (hypCharCoeffWeight g idx) := by
  apply isWTHom_to_isWeightedHomogeneous
  have h := universalHypCharpoly_coeff_isWTHom hg (idx.1.1 : ℕ) (idx.1.2 : ℕ)
  have hlt : 2 * g * (idx.1.2 : ℕ) + (2 * g + 1) * (idx.1.1 : ℕ) ≤ 2 * g * (2 * g + 1) :=
    le_of_lt idx.2
  have heq : (hypCharCoeffWeight g idx : ℤ) =
      2 * (g : ℤ) * (2 * (g : ℤ) + 1) -
        (2 * (g : ℤ) * ((idx.1.2 : ℕ) : ℤ) + (2 * (g : ℤ) + 1) * ((idx.1.1 : ℕ) : ℤ)) := by
    dsimp [hypCharCoeffWeight, hypPoleOrder]
    rw [Nat.cast_sub hlt]
    push_cast
    ring
  rw [heq]
  exact h

/-- Packing `(aT, rT, sT)` into a parameter tuple `HypParam g → R`. -/
def hypParamPack {R : Type*} {g : ℕ}
    (aT : Fin (2 * g) → R) (rT : Fin g → R) (sT : Fin (g + 1) → R) : HypParam g → R :=
  Sum.elim aT (Sum.elim rT sT)

lemma coprime_two_mul_two_mul_add_one (g : ℕ) : Nat.Coprime (2 * g) (2 * g + 1) := by
  simp

/-- Distinctness of pole orders `2g * i + (2g + 1) * j` across `HypCoeffIdx g`. -/
theorem hypPoleOrder_injective {g : ℕ} (hg : 1 ≤ g) :
    Function.Injective (hypPoleOrder g) := by
  intro idx₁ idx₂ hEq
  dsimp [hypPoleOrder] at hEq
  have hcop := coprime_two_mul_two_mul_add_one g
  have hj_eq : (idx₁.1.1 : ℕ) = (idx₂.1.1 : ℕ) := by
    rcases le_total (idx₁.1.1 : ℕ) (idx₂.1.1 : ℕ) with hle | hle
    · have hi_le : (idx₂.1.2 : ℕ) ≤ (idx₁.1.2 : ℕ) := by nlinarith
      have hsub : (2 * g + 1) * ((idx₂.1.1 : ℕ) - (idx₁.1.1 : ℕ)) =
          2 * g * ((idx₁.1.2 : ℕ) - (idx₂.1.2 : ℕ)) := by
        zify [hle, hi_le]; linarith
      have hdvd_mul : 2 * g ∣ (2 * g + 1) * ((idx₂.1.1 : ℕ) - (idx₁.1.1 : ℕ)) :=
        ⟨(idx₁.1.2 : ℕ) - (idx₂.1.2 : ℕ), hsub⟩
      have hdvd : 2 * g ∣ ((idx₂.1.1 : ℕ) - (idx₁.1.1 : ℕ)) := hcop.dvd_of_dvd_mul_left hdvd_mul
      have hlt : (idx₂.1.1 : ℕ) - (idx₁.1.1 : ℕ) < 2 * g := by have := idx₂.1.1.2; omega
      have h0 : (idx₂.1.1 : ℕ) - (idx₁.1.1 : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      omega
    · have hi_le : (idx₁.1.2 : ℕ) ≤ (idx₂.1.2 : ℕ) := by nlinarith
      have hsub : (2 * g + 1) * ((idx₁.1.1 : ℕ) - (idx₂.1.1 : ℕ)) =
          2 * g * ((idx₂.1.2 : ℕ) - (idx₁.1.2 : ℕ)) := by
        zify [hle, hi_le]; linarith
      have hdvd_mul : 2 * g ∣ (2 * g + 1) * ((idx₁.1.1 : ℕ) - (idx₂.1.1 : ℕ)) :=
        ⟨(idx₂.1.2 : ℕ) - (idx₁.1.2 : ℕ), hsub⟩
      have hdvd : 2 * g ∣ ((idx₁.1.1 : ℕ) - (idx₂.1.1 : ℕ)) := hcop.dvd_of_dvd_mul_left hdvd_mul
      have hlt : (idx₁.1.1 : ℕ) - (idx₂.1.1 : ℕ) < 2 * g := by have := idx₁.1.1.2; omega
      have h0 : (idx₁.1.1 : ℕ) - (idx₂.1.1 : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      omega
  have hi_eq : (idx₁.1.2 : ℕ) = (idx₂.1.2 : ℕ) := by
    rw [hj_eq] at hEq
    have hmul : 2 * g * (idx₁.1.2 : ℕ) = 2 * g * (idx₂.1.2 : ℕ) := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  apply Subtype.ext
  exact Prod.ext (Fin.ext hj_eq) (Fin.ext hi_eq)

private lemma poleOrder_eq_top_iff {g : ℕ} (hg : 1 ≤ g) {j i : ℕ} (hj : j < 2 * g) :
    2 * g * i + (2 * g + 1) * j = 2 * g * (2 * g + 1) ↔ j = 0 ∧ i = 2 * g + 1 := by
  constructor
  · intro hEq
    have hcop := coprime_two_mul_two_mul_add_one g
    have hi_le : i ≤ 2 * g + 1 := by nlinarith
    have hdvd_mul : 2 * g ∣ (2 * g + 1) * j :=
      ⟨2 * g + 1 - i, by zify [hi_le]; linarith⟩
    have hdvd : 2 * g ∣ j := hcop.dvd_of_dvd_mul_left hdvd_mul
    have hj0 : j = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hj
    subst hj0
    refine ⟨rfl, ?_⟩
    have : 2 * g * i = 2 * g * (2 * g + 1) := by linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  · rintro ⟨rfl, rfl⟩
    ring

private lemma isWTHom_aeval_zero_eq_zero_of_pos {g : ℕ} {N : ℤ} (hN : 0 < N)
    {p : MvPolynomial (HypParam g) ℚ} (hp : IsWTHom g N p) :
    MvPolynomial.aeval (0 : HypParam g → ℚ) p = 0 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_eq_zero fun e he => ?_
  have hwt := hp e he
  have hne : e ≠ 0 := by
    rintro rfl
    simp at hwt
    omega
  obtain ⟨s, hs⟩ : ∃ s : HypParam g, e s ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Finsupp.ext hall)
  have hprod0 : (∏ i : HypParam g, (0 : ℚ) ^ e i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ s) (zero_pow hs)
  simp [hprod0]

private lemma isWTHom_zero_eq_C_aeval_zero {g : ℕ}
    {p : MvPolynomial (HypParam g) ℚ} (hp : IsWTHom g 0 p) :
    p = MvPolynomial.C (MvPolynomial.aeval (0 : HypParam g → ℚ) p) := by
  have hsupp : ∀ e ∈ p.support, e = 0 := by
    intro e he
    have hwt : Finsupp.weight (hypParamWeight g) e = 0 := by
      have h := hp e he
      exact_mod_cast h
    ext s
    by_contra hs
    have hpos : 1 ≤ e s * hypParamWeight g s :=
      Nat.mul_pos (Nat.pos_of_ne_zero hs) (hypParamWeight_pos g s)
    have hle : e s * hypParamWeight g s ≤ Finsupp.weight (hypParamWeight g) e := by
      dsimp [Finsupp.weight, Finsupp.linearCombination]
      rw [Finsupp.sum]
      have hmem : s ∈ e.support := Finsupp.mem_support_iff.mpr hs
      exact Finset.single_le_sum (f := fun a => e a * hypParamWeight g a)
        (fun _ _ => Nat.zero_le _) hmem
    omega
  have hpC : p = MvPolynomial.C (p.coeff 0) := by
    ext e
    rw [MvPolynomial.coeff_C]
    split_ifs with he0
    · subst he0; rfl
    · by_contra hne
      exact he0 (hsupp e (MvPolynomial.mem_support_iff.mpr hne)).symm
  rw [hpC]
  simp

/-- The top `Z^(2g + 1)` coefficient of `(universalHypCharpoly g).coeff 0` is identically `-1`. -/
theorem universalHypCharpoly_coeff_zero_top {g : ℕ} (hg : 1 ≤ g) :
    ((universalHypCharpoly g).coeff 0).coeff (2 * g + 1) = -1 := by
  have hwt0 : IsWTHom g 0 (((universalHypCharpoly g).coeff 0).coeff (2 * g + 1)) := by
    have h := universalHypCharpoly_coeff_isWTHom hg 0 (2 * g + 1)
    simpa using h
  rw [isWTHom_zero_eq_C_aeval_zero hwt0]
  let ev0 : MvPolynomial (HypParam g) ℚ →+* ℚ :=
    (MvPolynomial.aeval (0 : HypParam g → ℚ)).toRingHom
  let χ₀ : ℚ[X][X] :=
    (hypMulMatrix g (0 : Fin (2 * g) → ℚ) (0 : Fin g → ℚ) (0 : Fin (g + 1) → ℚ)).charpoly
  have hχ₀_eq : χ₀ = (universalHypCharpoly g).map (Polynomial.mapRingHom ev0) := by
    dsimp [χ₀, universalHypCharpoly, universalHypMulMatrix]
    have hM := hypMulMatrix_map ev0 hg
      (fun j => MvPolynomial.X (Sum.inl j))
      (fun k => MvPolynomial.X (Sum.inr (Sum.inl k)))
      (fun k => MvPolynomial.X (Sum.inr (Sum.inr k)))
    have h1 : ev0 ∘ (fun j : Fin (2 * g) => MvPolynomial.X (Sum.inl j)) = 0 := by
      ext j; dsimp [ev0]; simp
    have h2 : ev0 ∘ (fun k : Fin g => MvPolynomial.X (Sum.inr (Sum.inl k))) = 0 := by
      ext k; dsimp [ev0]; simp
    have h3 : ev0 ∘ (fun k : Fin (g + 1) => MvPolynomial.X (Sum.inr (Sum.inr k))) = 0 := by
      ext k; dsimp [ev0]; simp
    rw [h1, h2, h3] at hM
    rw [← hM, Matrix.charpoly_map]
  let c₀ : ℚ := MvPolynomial.aeval (0 : HypParam g → ℚ)
    (((universalHypCharpoly g).coeff 0).coeff (2 * g + 1))
  change MvPolynomial.C c₀ = -1
  have hχ₀_coeff : ∀ (j : ℕ), j < 2 * g → ∀ (i : ℕ),
      (χ₀.coeff j).coeff i = if j = 0 ∧ i = 2 * g + 1 then c₀ else 0 := by
    intro j hj i
    rw [hχ₀_eq, Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
    split_ifs with htop
    · rcases htop with ⟨rfl, rfl⟩; rfl
    · have hne : 2 * g * i + (2 * g + 1) * j ≠ 2 * g * (2 * g + 1) := by
        intro hEq
        exact htop ((poleOrder_eq_top_iff hg hj).mp hEq)
      have hwt := universalHypCharpoly_coeff_isWTHom hg j i
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hltZ :
            2 * (g : ℤ) * (i : ℤ) + (2 * (g : ℤ) + 1) * (j : ℤ) <
              2 * (g : ℤ) * (2 * (g : ℤ) + 1) := by
          exact_mod_cast hlt
        have hpos : (0 : ℤ) <
            2 * (g : ℤ) * (2 * (g : ℤ) + 1) - (2 * (g : ℤ) * (i : ℤ) + (2 * (g : ℤ) + 1) * (j : ℤ)) := by
          linarith
        exact isWTHom_aeval_zero_eq_zero_of_pos hpos hwt
      · have hgtZ :
            2 * (g : ℤ) * (2 * (g : ℤ) + 1) <
              2 * (g : ℤ) * (i : ℤ) + (2 * (g : ℤ) + 1) * (j : ℤ) := by
          exact_mod_cast hgt
        have hneg :
            2 * (g : ℤ) * (2 * (g : ℤ) + 1) - (2 * (g : ℤ) * (i : ℤ) + (2 * (g : ℤ) + 1) * (j : ℤ)) < 0 := by
          linarith
        rw [isWTHom_eq_zero_of_neg hneg hwt, map_zero]
  have hχ₀_j : ∀ (j : Fin (2 * g)),
      χ₀.coeff (j : ℕ) =
        if (j : ℕ) = 0 then Polynomial.C c₀ * Polynomial.X ^ (2 * g + 1) else 0 := by
    intro j
    ext i
    rw [hχ₀_coeff (j : ℕ) j.2 i]
    split_ifs with h1 h2 h2
    · simp [h1.2]
    · exfalso; exact h2 h1.1
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      intro hi
      exact False.elim (h1 ⟨h2, hi⟩)
    · simp
  -- Evaluate `hypCharpoly_annihilates` at `(0, 0, 0)` with `u = X^2, v = X^(2g + 1) ∈ ℚ[X]`.
  have hv_sq : ((Polynomial.X : ℚ[X]) ^ (2 * g + 1)) ^ 2 =
      Polynomial.aeval ((Polynomial.X : ℚ[X]) ^ 2) (depressedPolyR g (0 : Fin (2 * g) → ℚ)) := by
    dsimp [depressedPolyR]
    simp only [Polynomial.C_0, zero_mul, Finset.sum_const_zero, add_zero, map_pow,
      Polynomial.aeval_X, ← pow_mul]
    congr 1; ring
  have hann := hypCharpoly_annihilates hg
    (0 : Fin (2 * g) → ℚ) (0 : Fin g → ℚ) (0 : Fin (g + 1) → ℚ)
    ((Polynomial.X : ℚ[X]) ^ 2) ((Polynomial.X : ℚ[X]) ^ (2 * g + 1)) hv_sq
  dsimp only at hann
  have hz_eq : Polynomial.aeval ((Polynomial.X : ℚ[X]) ^ 2) (monicAPolyR g (0 : Fin g → ℚ)) =
      (Polynomial.X : ℚ[X]) ^ (2 * g) := by
    dsimp [monicAPolyR]
    simp [← pow_mul]
  have hw_eq : (Polynomial.X : ℚ[X]) ^ (2 * g + 1) +
      Polynomial.aeval ((Polynomial.X : ℚ[X]) ^ 2) (shiftQPolyR g (0 : Fin (g + 1) → ℚ)) =
      (Polynomial.X : ℚ[X]) ^ (2 * g + 1) := by
    dsimp [shiftQPolyR]
    simp
  change ((Polynomial.X : ℚ[X]) ^ (2 * g + 1) +
      Polynomial.aeval ((Polynomial.X : ℚ[X]) ^ 2) (shiftQPolyR g (0 : Fin (g + 1) → ℚ))) ^ (2 * g) +
    ∑ j : Fin (2 * g),
      Polynomial.aeval (Polynomial.aeval ((Polynomial.X : ℚ[X]) ^ 2) (monicAPolyR g (0 : Fin g → ℚ)))
        (χ₀.coeff (j : ℕ)) *
        ((Polynomial.X : ℚ[X]) ^ (2 * g + 1) +
          Polynomial.aeval ((Polynomial.X : ℚ[X]) ^ 2) (shiftQPolyR g (0 : Fin (g + 1) → ℚ))) ^ (j : ℕ) = 0
    at hann
  rw [hz_eq, hw_eq] at hann
  have hsum_eq :
      (∑ j : Fin (2 * g),
        Polynomial.aeval ((Polynomial.X : ℚ[X]) ^ (2 * g)) (χ₀.coeff (j : ℕ)) *
          ((Polynomial.X : ℚ[X]) ^ (2 * g + 1)) ^ (j : ℕ)) =
      Polynomial.C c₀ * (Polynomial.X : ℚ[X]) ^ (2 * g * (2 * g + 1)) := by
    let j0 : Fin (2 * g) := ⟨0, by omega⟩
    rw [Finset.sum_eq_single j0]
    · rw [hχ₀_j j0]
      dsimp [j0]
      simp [← pow_mul]
    · intro j _ hjne
      have hj0 : (j : ℕ) ≠ 0 := fun h => hjne (Fin.ext h)
      simp [hχ₀_j j, hj0]
    · intro hmem; exact absurd (Finset.mem_univ j0) hmem
  rw [hsum_eq, ← pow_mul, mul_comm (2 * g + 1) (2 * g)] at hann
  have hcoeff := congrArg (fun p : ℚ[X] => p.coeff (2 * g * (2 * g + 1))) hann
  simp only [Polynomial.coeff_add, Polynomial.coeff_zero, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, ↓reduceIte, mul_one] at hcoeff
  have hc₀ : c₀ = -1 := by linarith
  rw [hc₀, map_neg, map_one]

/-- **Master All-Genus `(2g, 2g + 1)` Cayley–Hamilton Polynomial Expansion**:
Whenever `v^2 = aeval u (depressedPolyR g aT)` in an `E`-algebra `B` (with `E` a `ℚ`-algebra),
`z = aeval u (monicAPolyR g rT)` and `w = v + aeval u (shiftQPolyR g sT)` satisfy
`w^(2g) - z^(2g + 1) + ∑_{idx : HypCoeffIdx g} c_{idx} z^i w^j = 0`, where every `c_{idx}` is the
evaluation of `hypCharCoeff g idx` of strictly positive quasi-homogeneous weight. -/
theorem hypCharpoly_master_identity {E B : Type*} [CommRing E] [Algebra ℚ E]
    [CommRing B] [Algebra E B] {g : ℕ} (hg : 1 ≤ g)
    (aT : Fin (2 * g) → E) (rT : Fin g → E) (sT : Fin (g + 1) → E)
    (u v : B) (hv_sq : v ^ 2 = Polynomial.aeval u (depressedPolyR g aT)) :
    let v_pt : HypParam g → E := hypParamPack aT rT sT
    let z : B := Polynomial.aeval u (monicAPolyR g rT)
    let w : B := v + Polynomial.aeval u (shiftQPolyR g sT)
    w ^ (2 * g) - z ^ (2 * g + 1) +
      ∑ idx : HypCoeffIdx g,
        algebraMap E B (MvPolynomial.aeval v_pt (hypCharCoeff g idx)) *
          (z ^ (idx.1.2 : ℕ) * w ^ (idx.1.1 : ℕ)) = 0 := by
  classical
  dsimp only
  by_cases hE : Nontrivial E
  · let v_pt : HypParam g → E := hypParamPack aT rT sT
    let z : B := Polynomial.aeval u (monicAPolyR g rT)
    let w : B := v + Polynomial.aeval u (shiftQPolyR g sT)
    let ev : MvPolynomial (HypParam g) ℚ →+* E := (MvPolynomial.aeval v_pt).toRingHom
    let χ : E[X][X] := (hypMulMatrix g aT rT sT).charpoly
    have hχ_map : χ = (universalHypCharpoly g).map (Polynomial.mapRingHom ev) := by
      dsimp [χ, universalHypCharpoly, universalHypMulMatrix]
      have hM := hypMulMatrix_map ev hg
        (fun j => MvPolynomial.X (Sum.inl j))
        (fun k => MvPolynomial.X (Sum.inr (Sum.inl k)))
        (fun k => MvPolynomial.X (Sum.inr (Sum.inr k)))
      have h1 : ev ∘ (fun j : Fin (2 * g) => MvPolynomial.X (Sum.inl j)) = aT := by
        ext j; dsimp [ev, v_pt, hypParamPack]; simp
      have h2 : ev ∘ (fun k : Fin g => MvPolynomial.X (Sum.inr (Sum.inl k))) = rT := by
        ext k; dsimp [ev, v_pt, hypParamPack]; simp
      have h3 : ev ∘ (fun k : Fin (g + 1) => MvPolynomial.X (Sum.inr (Sum.inr k))) = sT := by
        ext k; dsimp [ev, v_pt, hypParamPack]; simp
      rw [h1, h2, h3] at hM
      rw [← hM, Matrix.charpoly_map]
    have hann := hypCharpoly_annihilates hg aT rT sT u v hv_sq
    dsimp only at hann
    change w ^ (2 * g) + ∑ j : Fin (2 * g), Polynomial.aeval z (χ.coeff (j : ℕ)) * w ^ (j : ℕ) = 0
      at hann
    have hcoeff_decomp : ∀ j : Fin (2 * g),
        χ.coeff (j : ℕ) =
          (if (j : ℕ) = 0 then -Polynomial.X ^ (2 * g + 1) else 0) +
          ∑ i : Fin (2 * g + 1),
            if hlt : 2 * g * (i : ℕ) + (2 * g + 1) * (j : ℕ) < 2 * g * (2 * g + 1) then
              Polynomial.C (ev (hypCharCoeff g ⟨(j, i), hlt⟩)) * Polynomial.X ^ (i : ℕ)
            else 0 := by
      intro j
      ext m
      rw [hχ_map, Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
        Polynomial.coeff_add, Polynomial.finsetSum_coeff]
      by_cases hm_lt : m < 2 * g + 1
      · have hfirst :
            (if (j : ℕ) = 0 then -(Polynomial.X : E[X]) ^ (2 * g + 1) else 0).coeff m = 0 := by
          split_ifs
          · have hne_m : ¬ (m = 2 * g + 1) := by omega
            simp [Polynomial.coeff_X_pow, hne_m]
          · simp
        rw [hfirst, zero_add]
        let i0 : Fin (2 * g + 1) := ⟨m, hm_lt⟩
        rw [Finset.sum_eq_single i0]
        · split_ifs with hlt
          · simp [i0, hypCharCoeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          · rw [Polynomial.coeff_zero]
            push Not at hlt
            have hne : 2 * g * m + (2 * g + 1) * (j : ℕ) ≠ 2 * g * (2 * g + 1) := by
              intro hEq
              have := (poleOrder_eq_top_iff hg j.2).mp hEq
              omega
            have hgt : 2 * g * (2 * g + 1) < 2 * g * m + (2 * g + 1) * (j : ℕ) :=
              lt_of_le_of_ne hlt (Ne.symm hne)
            have hwt := universalHypCharpoly_coeff_isWTHom hg (j : ℕ) m
            have hgtZ :
                2 * (g : ℤ) * (2 * (g : ℤ) + 1) <
                  2 * (g : ℤ) * (m : ℤ) + (2 * (g : ℤ) + 1) * ((j : ℕ) : ℤ) := by
              exact_mod_cast hgt
            have hneg :
                2 * (g : ℤ) * (2 * (g : ℤ) + 1) -
                  (2 * (g : ℤ) * (m : ℤ) + (2 * (g : ℤ) + 1) * ((j : ℕ) : ℤ)) < 0 := by
              linarith
            rw [isWTHom_eq_zero_of_neg hneg hwt, map_zero]
        · intro i _ hine
          have him : m ≠ (i : ℕ) := fun h => hine (Fin.ext h.symm)
          split_ifs
          · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, him]
          · simp
        · intro hmem; exact absurd (Finset.mem_univ i0) hmem
      · push Not at hm_lt
        have hsum0 :
            (∑ i : Fin (2 * g + 1),
              (if hlt : 2 * g * (i : ℕ) + (2 * g + 1) * (j : ℕ) < 2 * g * (2 * g + 1) then
                Polynomial.C (ev (hypCharCoeff g ⟨(j, i), hlt⟩)) * Polynomial.X ^ (i : ℕ)
              else 0).coeff m) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have him : m ≠ (i : ℕ) := by have := i.2; omega
          split_ifs
          · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, him]
          · simp
        rw [hsum0, add_zero]
        by_cases hm_eq : m = 2 * g + 1
        · subst hm_eq
          by_cases hj0 : (j : ℕ) = 0
          · simp [hj0, universalHypCharpoly_coeff_zero_top hg]
          · simp only [hj0, ↓reduceIte, Polynomial.coeff_zero]
            have hwt := universalHypCharpoly_coeff_isWTHom hg (j : ℕ) (2 * g + 1)
            have hj_pos : 1 ≤ (j : ℕ) := Nat.pos_of_ne_zero hj0
            have hgt_nat :
                2 * g * (2 * g + 1) < 2 * g * (2 * g + 1) + (2 * g + 1) * (j : ℕ) := by
              nlinarith
            have hgtZ :
                2 * (g : ℤ) * (2 * (g : ℤ) + 1) <
                  2 * (g : ℤ) * ((2 * g + 1 : ℕ) : ℤ) + (2 * (g : ℤ) + 1) * ((j : ℕ) : ℤ) := by
              exact_mod_cast hgt_nat
            have hneg :
                2 * (g : ℤ) * (2 * (g : ℤ) + 1) -
                  (2 * (g : ℤ) * ((2 * g + 1 : ℕ) : ℤ) + (2 * (g : ℤ) + 1) * ((j : ℕ) : ℤ)) < 0 := by
              linarith
            rw [isWTHom_eq_zero_of_neg hneg hwt, map_zero]
        · have hm_gt : 2 * g + 1 < m := lt_of_le_of_ne hm_lt (Ne.symm hm_eq)
          have hfirst :
              (if (j : ℕ) = 0 then -(Polynomial.X : E[X]) ^ (2 * g + 1) else 0).coeff m = 0 := by
            split_ifs
            · have hne_m : ¬ (m = 2 * g + 1) := by omega
              simp [Polynomial.coeff_X_pow, hne_m]
            · simp
          rw [hfirst]
          have hwt := universalHypCharpoly_coeff_isWTHom hg (j : ℕ) m
          have hgt_nat : 2 * g * (2 * g + 1) < 2 * g * m + (2 * g + 1) * (j : ℕ) := by
            nlinarith
          have hgtZ :
              2 * (g : ℤ) * (2 * (g : ℤ) + 1) <
                2 * (g : ℤ) * (m : ℤ) + (2 * (g : ℤ) + 1) * ((j : ℕ) : ℤ) := by
            exact_mod_cast hgt_nat
          have hneg :
              2 * (g : ℤ) * (2 * (g : ℤ) + 1) -
                (2 * (g : ℤ) * (m : ℤ) + (2 * (g : ℤ) + 1) * ((j : ℕ) : ℤ)) < 0 := by
            linarith
          rw [isWTHom_eq_zero_of_neg hneg hwt, map_zero]
    have hsum_eval :
        (∑ j : Fin (2 * g), Polynomial.aeval z (χ.coeff (j : ℕ)) * w ^ (j : ℕ)) =
          -z ^ (2 * g + 1) +
            ∑ idx : HypCoeffIdx g,
              algebraMap E B (ev (hypCharCoeff g idx)) *
                (z ^ (idx.1.2 : ℕ) * w ^ (idx.1.1 : ℕ)) := by
      rw [Finset.sum_congr rfl fun j _ => by rw [hcoeff_decomp j, map_add, add_mul],
        Finset.sum_add_distrib]
      have hlead :
          (∑ j : Fin (2 * g),
            (Polynomial.aeval z (if (j : ℕ) = 0 then -(Polynomial.X : E[X]) ^ (2 * g + 1) else 0)) *
              w ^ (j : ℕ)) = -z ^ (2 * g + 1) := by
        let j0 : Fin (2 * g) := ⟨0, by omega⟩
        rw [Finset.sum_eq_single j0]
        · dsimp [j0]; simp
        · intro j _ hjne
          have hj0 : (j : ℕ) ≠ 0 := fun h => hjne (Fin.ext h)
          simp [hj0]
        · intro hmem; exact absurd (Finset.mem_univ j0) hmem
      rw [hlead]
      congr 1
      simp_rw [map_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
      have hpush :
          (∑ p : Fin (2 * g) × Fin (2 * g + 1),
            Polynomial.aeval z
              (if hlt : 2 * g * (p.2 : ℕ) + (2 * g + 1) * (p.1 : ℕ) < 2 * g * (2 * g + 1) then
                Polynomial.C (ev (hypCharCoeff g ⟨(p.1, p.2), hlt⟩)) * Polynomial.X ^ (p.2 : ℕ)
              else 0) * w ^ (p.1 : ℕ)) =
          ∑ p : Fin (2 * g) × Fin (2 * g + 1),
            if hlt : 2 * g * (p.2 : ℕ) + (2 * g + 1) * (p.1 : ℕ) < 2 * g * (2 * g + 1) then
              algebraMap E B (ev (hypCharCoeff g ⟨p, hlt⟩)) * (z ^ (p.2 : ℕ) * w ^ (p.1 : ℕ))
            else 0 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs with hlt
        · simp [map_mul, map_pow, mul_assoc]
        · simp
      rw [hpush, Finset.sum_dite]
      simp only [Finset.sum_const_zero, add_zero]
      let S_filt : Finset (Fin (2 * g) × Fin (2 * g + 1)) :=
        Finset.univ.filter fun p =>
          2 * g * (p.2 : ℕ) + (2 * g + 1) * (p.1 : ℕ) < 2 * g * (2 * g + 1)
      change (∑ x ∈ S_filt.attach,
          algebraMap E B (ev (hypCharCoeff g ⟨x.1, (Finset.mem_filter.mp x.2).2⟩)) *
            (z ^ (x.1.2 : ℕ) * w ^ (x.1.1 : ℕ))) = _
      refine Finset.sum_bij (fun x _ => (⟨x.1, (Finset.mem_filter.mp x.2).2⟩ : HypCoeffIdx g))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro x₁ _ x₂ _ hEq
        exact Subtype.ext (congrArg (fun idx : HypCoeffIdx g => idx.1) hEq)
      · intro idx _
        have hmem : idx.1 ∈ S_filt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, idx.2⟩
        exact ⟨⟨idx.1, hmem⟩, Finset.mem_attach _ _, rfl⟩
    rw [hsum_eval] at hann
    linear_combination hann
  · rw [not_nontrivial_iff_subsingleton] at hE
    have h10 : (1 : B) = 0 := by
      rw [← map_one (algebraMap E B), ← map_zero (algebraMap E B)]
      exact congrArg (algebraMap E B) (Subsingleton.elim 1 0)
    have : Subsingleton B := subsingleton_of_zero_eq_one h10.symm
    exact Subsingleton.elim _ _

/-! ### Quadratic Polynomial Algebra `B_2` and Derivation Zero-Locus Proof -/

private def quadSubalg {K : Type*} [Field K] (P₀ : K[X]) :
    Subalgebra K (Matrix (Fin 2) (Fin 2) K[X]) where
  carrier := { M | M 1 1 = M 0 0 ∧ M 0 1 = M 1 0 * P₀ }
  mul_mem' := by
    intro A B hA hB
    refine ⟨?_, ?_⟩
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2, hB.1, hB.2]
      ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2, hB.1, hB.2]
      ring
  one_mem' := by simp
  add_mem' := by
    intro A B hA hB
    refine ⟨?_, ?_⟩
    · simp [hA.1, hB.1]
    · simp [hA.2, hB.2, add_mul]
  zero_mem' := by simp
  algebraMap_mem' := by
    intro c
    change (algebraMap K (Matrix (Fin 2) (Fin 2) K[X]) c) 1 1 =
        (algebraMap K (Matrix (Fin 2) (Fin 2) K[X]) c) 0 0 ∧
      (algebraMap K (Matrix (Fin 2) (Fin 2) K[X]) c) 0 1 =
        (algebraMap K (Matrix (Fin 2) (Fin 2) K[X]) c) 1 0 * P₀
    simp [Algebra.algebraMap_eq_smul_one]

private def quadMk {K : Type*} [Field K] (P₀ : K[X]) (a b : K[X]) : quadSubalg P₀ :=
  ⟨!![a, b * P₀; b, a], ⟨rfl, rfl⟩⟩

private lemma quadMk_eq_iff {K : Type*} [Field K] {P₀ : K[X]} {a₁ b₁ a₂ b₂ : K[X]} :
    quadMk P₀ a₁ b₁ = quadMk P₀ a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    have h00 := congrArg (fun x : quadSubalg P₀ => x.1 0 0) h
    have h10 := congrArg (fun x : quadSubalg P₀ => x.1 1 0) h
    exact ⟨h00, h10⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma quad_eta {K : Type*} [Field K] {P₀ : K[X]} (x : quadSubalg P₀) :
    x = quadMk P₀ (x.1 0 0) (x.1 1 0) := by
  apply Subtype.ext
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j
  · rfl
  · exact x.2.2
  · rfl
  · exact x.2.1

private lemma quadMk_add {K : Type*} [Field K] (P₀ a₁ b₁ a₂ b₂ : K[X]) :
    quadMk P₀ a₁ b₁ + quadMk P₀ a₂ b₂ = quadMk P₀ (a₁ + a₂) (b₁ + b₂) := by
  apply Subtype.ext
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [quadMk, add_mul]

private lemma quadMk_mul {K : Type*} [Field K] (P₀ a₁ b₁ a₂ b₂ : K[X]) :
    quadMk P₀ a₁ b₁ * quadMk P₀ a₂ b₂ =
      quadMk P₀ (a₁ * a₂ + b₁ * b₂ * P₀) (a₁ * b₂ + b₁ * a₂) := by
  apply Subtype.ext
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [quadMk, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private instance {K : Type*} [Field K] (P₀ : K[X]) : CommRing (quadSubalg P₀) :=
  { (inferInstance : Ring (quadSubalg P₀)) with
    mul_comm := fun p q => by
      rw [quad_eta p, quad_eta q, quadMk_mul, quadMk_mul, quadMk_eq_iff]
      constructor <;> ring }

private def quadDeriv {K : Type*} [Field K] (P₀ : K[X]) (x : quadSubalg P₀) : quadSubalg P₀ :=
  quadMk P₀ (2 * P₀ * (x.1 0 0).derivative)
    (2 * P₀ * (x.1 1 0).derivative + P₀.derivative * (x.1 1 0))

private lemma quadDeriv_mul {K : Type*} [Field K] (P₀ : K[X]) (x y : quadSubalg P₀) :
    quadDeriv P₀ (x * y) = x * quadDeriv P₀ y + quadDeriv P₀ x * y := by
  rw [quad_eta x, quad_eta y]
  generalize x.1 0 0 = a₁
  generalize x.1 1 0 = b₁
  generalize y.1 0 0 = a₂
  generalize y.1 1 0 = b₂
  rw [quadMk_mul]
  have h1 : quadDeriv P₀ (quadMk P₀ (a₁ * a₂ + b₁ * b₂ * P₀) (a₁ * b₂ + b₁ * a₂)) =
      quadMk P₀ (2 * P₀ * (a₁ * a₂ + b₁ * b₂ * P₀).derivative)
        (2 * P₀ * (a₁ * b₂ + b₁ * a₂).derivative + P₀.derivative * (a₁ * b₂ + b₁ * a₂)) := rfl
  have h2 : quadDeriv P₀ (quadMk P₀ a₁ b₁) =
      quadMk P₀ (2 * P₀ * a₁.derivative) (2 * P₀ * b₁.derivative + P₀.derivative * b₁) := rfl
  have h3 : quadDeriv P₀ (quadMk P₀ a₂ b₂) =
      quadMk P₀ (2 * P₀ * a₂.derivative) (2 * P₀ * b₂.derivative + P₀.derivative * b₂) := rfl
  rw [h1, h2, h3, quadMk_mul, quadMk_mul, quadMk_add, quadMk_eq_iff]
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul]
  constructor <;> ring

private lemma coeff_X_sub_C_pow_pred {K : Type*} [Field K] (α : K) :
    ∀ n : ℕ, 1 ≤ n →
      ((Polynomial.X - Polynomial.C α) ^ n).coeff (n - 1) = -((n : ℕ) : K) * α := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
      rcases eq_or_lt_of_le hn with h1 | hgt
      · have hm0 : m = 0 := by omega
        subst hm0
        simp
      · have hm1 : 1 ≤ m := by omega
        have hmon : ((Polynomial.X - Polynomial.C α) ^ m).Monic :=
          (Polynomial.monic_X_sub_C α).pow m
        have hdeg : ((Polynomial.X - Polynomial.C α) ^ m).natDegree = m := by
          rw [(Polynomial.monic_X_sub_C α).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        have htop : ((Polynomial.X - Polynomial.C α) ^ m).coeff m = 1 := by
          simpa [hdeg] using hmon.coeff_natDegree
        have hsplit : (Polynomial.X - Polynomial.C α) ^ (m + 1) =
            ((Polynomial.X - Polynomial.C α) ^ m) * Polynomial.X -
              Polynomial.C α * ((Polynomial.X - Polynomial.C α) ^ m) := by
          rw [pow_succ]; ring
        have hc := congrArg (fun p : K[X] => p.coeff m) hsplit
        have hmulX : (((Polynomial.X - Polynomial.C α) ^ m) * Polynomial.X).coeff m =
            ((Polynomial.X - Polynomial.C α) ^ m).coeff (m - 1) := by
          have h := Polynomial.coeff_mul_X ((Polynomial.X - Polynomial.C α) ^ m) (m - 1)
          rwa [show m - 1 + 1 = m by omega] at h
        rw [Nat.add_sub_cancel, hc, Polynomial.coeff_sub, hmulX,
          Polynomial.coeff_C_mul, ih hm1, htop]
        push_cast
        ring

/-- **Derivation Zero-Locus Theorem for All-Genus Depressed Hyperelliptic Characteristic Coefficients**:
Over `AlgebraicClosure ℚ`, if every nonleading coefficient `hypCharCoeff g idx` vanishes at
`x : HypParam g → AlgebraicClosure ℚ`, then `x = 0`. -/
theorem hypCharCoeff_zeroLocus_eq_zero {g : ℕ} (hg : 1 ≤ g)
    (x : HypParam g → AlgebraicClosure ℚ)
    (hzero : ∀ idx : HypCoeffIdx g, MvPolynomial.aeval x (hypCharCoeff g idx) = 0) :
    x = 0 := by
  classical
  let K := AlgebraicClosure ℚ
  let aT : Fin (2 * g) → K := fun j => x (Sum.inl j)
  let rT : Fin g → K := fun k => x (Sum.inr (Sum.inl k))
  let sT : Fin (g + 1) → K := fun k => x (Sum.inr (Sum.inr k))
  have hx_pack : hypParamPack aT rT sT = x := by
    ext s
    rcases s with j | (k | k) <;> rfl
  let P₀ : K[X] := depressedPolyR g aT
  let A : K[X] := monicAPolyR g rT
  let Q : K[X] := shiftQPolyR g sT
  let u : quadSubalg P₀ := quadMk P₀ Polynomial.X 0
  let v : quadSubalg P₀ := quadMk P₀ 0 1
  have haeval_u : ∀ F : K[X], Polynomial.aeval u F = quadMk P₀ F 0 := by
    intro F
    induction F using Polynomial.induction_on' with
    | add p q ihp ihq => rw [map_add, ihp, ihq, quadMk_add, add_zero]
    | monomial n c =>
        have hC : algebraMap K (quadSubalg P₀) c = quadMk P₀ (Polynomial.C c) 0 := by
          apply Subtype.ext
          refine Matrix.ext fun i j => ?_
          fin_cases i <;> fin_cases j <;>
            change (algebraMap K (Matrix (Fin 2) (Fin 2) K[X]) c) _ _ = _ <;>
            simp [quadMk, Algebra.algebraMap_eq_smul_one, Algebra.smul_def]
        have hupow : ∀ m : ℕ, u ^ m = quadMk P₀ (Polynomial.X ^ m) 0 := by
          intro m
          induction m with
          | zero =>
              apply Subtype.ext
              refine Matrix.ext fun i j => ?_
              fin_cases i <;> fin_cases j <;> simp [quadMk]
          | succ m ih =>
              rw [pow_succ, ih]
              dsimp [u]
              rw [quadMk_mul]
              simp [pow_succ]
        rw [Polynomial.aeval_monomial, hC, hupow n, quadMk_mul]
        simp [Polynomial.C_mul_X_pow_eq_monomial]
  have hv_sq : v ^ 2 = Polynomial.aeval u P₀ := by
    rw [haeval_u, sq]
    dsimp [v]
    rw [quadMk_mul]
    simp
  have hmaster := hypCharpoly_master_identity (E := K) (B := quadSubalg P₀) hg aT rT sT u v hv_sq
  dsimp only at hmaster
  rw [hx_pack] at hmaster
  have hsum0 :
      (∑ idx : HypCoeffIdx g,
        algebraMap K (quadSubalg P₀) (MvPolynomial.aeval x (hypCharCoeff g idx)) *
          ((Polynomial.aeval u A) ^ (idx.1.2 : ℕ) *
            (v + Polynomial.aeval u Q) ^ (idx.1.1 : ℕ))) = 0 := by
    refine Finset.sum_eq_zero fun idx _ => ?_
    rw [hzero idx, map_zero, zero_mul]
  change (v + Polynomial.aeval u Q) ^ (2 * g) - (Polynomial.aeval u A) ^ (2 * g + 1) +
      (∑ idx : HypCoeffIdx g,
        algebraMap K (quadSubalg P₀) (MvPolynomial.aeval x (hypCharCoeff g idx)) *
          ((Polynomial.aeval u A) ^ (idx.1.2 : ℕ) *
            (v + Polynomial.aeval u Q) ^ (idx.1.1 : ℕ))) = 0 at hmaster
  rw [hsum0, add_zero, sub_eq_zero] at hmaster
  let z : quadSubalg P₀ := quadMk P₀ A 0
  let w : quadSubalg P₀ := quadMk P₀ Q 1
  have hz_eq : Polynomial.aeval u A = z := haeval_u A
  have hw_eq : v + Polynomial.aeval u Q = w := by
    rw [haeval_u Q]; dsimp [v, w]; rw [quadMk_add]; simp
  rw [hz_eq, hw_eq] at hmaster
  -- Apply `quadDeriv P₀` to `w ^ (2 * g) = z ^ (2 * g + 1)`.
  have hD_pow : ∀ (t : quadSubalg P₀) (n : ℕ),
      t * quadDeriv P₀ (t ^ n) = (n : quadSubalg P₀) * t ^ n * quadDeriv P₀ t := by
    intro t n
    induction n with
    | zero =>
        have h1 : (1 : quadSubalg P₀) = quadMk P₀ 1 0 := by
          apply Subtype.ext; refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [quadMk]
        have hD1 : quadDeriv P₀ 1 = 0 := by
          rw [h1]; dsimp [quadDeriv]
          apply Subtype.ext; refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [quadMk]
        simp [hD1]
    | succ m ih =>
        rw [pow_succ, quadDeriv_mul]
        calc
          t * (t ^ m * quadDeriv P₀ t + quadDeriv P₀ (t ^ m) * t)
              = t ^ (m + 1) * quadDeriv P₀ t + (t * quadDeriv P₀ (t ^ m)) * t := by
                  rw [pow_succ]; ring
          _ = t ^ (m + 1) * quadDeriv P₀ t + ((m : quadSubalg P₀) * t ^ m * quadDeriv P₀ t) * t := by
                  rw [ih]
          _ = ((m + 1 : ℕ) : quadSubalg P₀) * t ^ (m + 1) * quadDeriv P₀ t := by
                  push_cast; rw [pow_succ]; ring
  have hD_eq : z * (w * quadDeriv P₀ (w ^ (2 * g))) =
      w * (z * quadDeriv P₀ (z ^ (2 * g + 1))) := by
    rw [hmaster]; ring
  rw [hD_pow w (2 * g), hD_pow z (2 * g + 1), hmaster] at hD_eq
  have hD_rearr :
      z ^ (2 * g + 1) * (((2 * g : ℕ) : quadSubalg P₀) * (z * quadDeriv P₀ w)) =
        z ^ (2 * g + 1) * (((2 * g + 1 : ℕ) : quadSubalg P₀) * (w * quadDeriv P₀ z)) := by
    linear_combination hD_eq
  have hz_pow : ∀ n : ℕ, z ^ n = quadMk P₀ (A ^ n) 0 := by
    intro n
    induction n with
    | zero => apply Subtype.ext; refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [quadMk]
    | succ m ih =>
        rw [pow_succ, ih]; dsimp [z]; rw [quadMk_mul]; simp [pow_succ]
  have hnat_cast : ∀ n : ℕ, ((n : ℕ) : quadSubalg P₀) = quadMk P₀ (Polynomial.C (n : K)) 0 := by
    intro n
    induction n with
    | zero => apply Subtype.ext; refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [quadMk]
    | succ m ih =>
        push_cast [ih]
        have h1 : (1 : quadSubalg P₀) = quadMk P₀ 1 0 := by
          apply Subtype.ext; refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [quadMk]
        rw [h1, quadMk_add, add_zero, map_add, map_one]
  obtain ⟨hA_mon, hA_deg⟩ := monicAPolyR_monic_and_natDegree (R := K) hg rT
  change A.Monic at hA_mon
  change A.natDegree = g at hA_deg
  have hP₀_mon_deg : P₀.Monic ∧ P₀.natDegree = 2 * g + 1 := by
    dsimp [P₀, depressedPolyR]
    have hlt : (∑ j : Fin (2 * g), Polynomial.C (aT j) * Polynomial.X ^ (j : ℕ)).degree <
        (Polynomial.X ^ (2 * g + 1) : K[X]).degree := by
      rw [Polynomial.degree_X_pow]
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (2 * g + 1))).mpr fun j _ => ?_
      refine (Polynomial.degree_C_mul_X_pow_le (j : ℕ) (aT j)).trans_lt ?_
      exact WithBot.coe_lt_coe.mpr (lt_trans j.2 (Nat.lt_succ_self _))
    refine ⟨Polynomial.Monic.add_of_left (Polynomial.monic_X_pow _) hlt, ?_⟩
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]
  have hApow_ne : A ^ (2 * g + 1) ≠ 0 := pow_ne_zero _ hA_mon.ne_zero
  -- Extract the first component of `hD_rearr` and cancel `A^(2g+1)` and `2 * P₀`.
  have hDz : quadDeriv P₀ z = quadMk P₀ (2 * P₀ * A.derivative) 0 := by
    dsimp [quadDeriv, z]
    have h0 : (quadMk P₀ A 0).1 0 0 = A := rfl
    have h1 : (quadMk P₀ A 0).1 1 0 = 0 := rfl
    rw [h0, h1]; simp
  have hDw : quadDeriv P₀ w = quadMk P₀ (2 * P₀ * Q.derivative) P₀.derivative := by
    dsimp [quadDeriv, w]
    have h0 : (quadMk P₀ Q 1).1 0 0 = Q := rfl
    have h1 : (quadMk P₀ Q 1).1 1 0 = 1 := rfl
    rw [h0, h1]; simp
  rw [hz_pow (2 * g + 1), hnat_cast (2 * g), hnat_cast (2 * g + 1), hDz, hDw] at hD_rearr
  dsimp [z, w] at hD_rearr
  simp only [quadMk_mul, zero_mul, mul_zero, add_zero, zero_add] at hD_rearr
  obtain ⟨hcomp1, _⟩ := quadMk_eq_iff.mp hD_rearr
  have hAQ_eq :
      Polynomial.C ((2 * g : ℕ) : K) * (A * Q.derivative) =
        Polynomial.C ((2 * g + 1 : ℕ) : K) * (Q * A.derivative) := by
    have h2P₀_ne : (2 : K[X]) * P₀ ≠ 0 :=
      mul_ne_zero (by norm_num) hP₀_mon_deg.1.ne_zero
    apply mul_left_cancel₀ hApow_ne
    apply mul_left_cancel₀ h2P₀_ne
    linear_combination hcomp1
  -- Step 1: Prove `Q = 0` by comparing leading coefficients of `2g A Q' = (2g + 1) Q A'`.
  have hQ_zero : Q = 0 := by
    by_contra hQ_ne
    let d := Q.natDegree
    have hqd_ne : Q.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
    have htop := congrArg (fun p : K[X] => p.coeff (g + d - 1)) hAQ_eq
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul] at htop
    have hAQ'_coeff : (A * Q.derivative).coeff (g + d - 1) = (d : K) * Q.coeff d := by
      rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
      · obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hd0
        have hQc : Q = Polynomial.C c := hc.symm
        have hQ'0 : Q.derivative = 0 := by rw [hQc]; simp
        simp [hd0, hQ'0]
      · have hQ'_deg : Q.derivative.natDegree = d - 1 := by
          apply le_antisymm (Polynomial.natDegree_derivative_le Q)
          refine Polynomial.le_natDegree_of_ne_zero ?_
          rw [Polynomial.coeff_derivative, show d - 1 + 1 = d by omega]
          refine mul_ne_zero hqd_ne ?_
          dsimp [K]
          exact_mod_cast (by omega : (d - 1) + 1 ≠ 0)
        have hsum_deg : A.natDegree + Q.derivative.natDegree = g + d - 1 := by
          rw [hA_deg, hQ'_deg, Nat.add_sub_assoc hd_pos g]
        rw [← hsum_deg, Polynomial.coeff_mul_degree_add_degree, hA_mon.leadingCoeff, one_mul,
          Polynomial.leadingCoeff, hQ'_deg, Polynomial.coeff_derivative,
          show d - 1 + 1 = d by omega, Nat.cast_sub hd_pos]
        push_cast; ring
    have hQA'_coeff : (Q * A.derivative).coeff (g + d - 1) = (g : K) * Q.coeff d := by
      have hA'_deg : A.derivative.natDegree = g - 1 := by
        apply le_antisymm (hA_deg ▸ Polynomial.natDegree_derivative_le A)
        refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [Polynomial.coeff_derivative, show g - 1 + 1 = g by omega,
          ← hA_deg, hA_mon.coeff_natDegree, one_mul]
        dsimp [K]
        exact_mod_cast (by omega : (g - 1) + 1 ≠ 0)
      have hsum_deg : Q.natDegree + A.derivative.natDegree = g + d - 1 := by
        change d + A.derivative.natDegree = g + d - 1
        rw [hA'_deg, ← Nat.add_sub_assoc hg d, add_comm d g]
      rw [← hsum_deg, Polynomial.coeff_mul_degree_add_degree,
        Polynomial.leadingCoeff, Polynomial.leadingCoeff, hA'_deg,
        Polynomial.coeff_derivative, show g - 1 + 1 = g by omega]
      change Q.coeff d * (A.coeff g * (((g - 1 : ℕ) : K) + 1)) = (g : K) * Q.coeff d
      have hAg : A.coeff g = 1 := by
        simpa [hA_deg] using hA_mon.coeff_natDegree
      rw [hAg, Nat.cast_sub hg]
      push_cast; ring
    rw [hAQ'_coeff, hQA'_coeff] at htop
    have hscalar : ((2 * g * d : ℕ) : K) * Q.coeff d = (((2 * g + 1) * g : ℕ) : K) * Q.coeff d := by
      dsimp [K] at htop ⊢
      push_cast at htop ⊢
      linear_combination htop
    have hnat_eq : 2 * g * d = (2 * g + 1) * g := by
      exact_mod_cast mul_right_cancel₀ hqd_ne hscalar
    have h2d : 2 * d = 2 * g + 1 :=
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < g) (by linarith)
    omega
  -- Step 2: With `Q = 0`, `w^(2g) = z^(2g + 1)` simplifies to `P₀^g = A^(2g + 1)`.
  have hw_pow_even : ∀ m : ℕ, (quadMk P₀ 0 1) ^ (2 * m) = quadMk P₀ (P₀ ^ m) 0 := by
    intro m
    induction m with
    | zero => apply Subtype.ext; refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [quadMk]
    | succ m ih =>
        rw [Nat.mul_succ, pow_add, ih]
        have hsq : (quadMk P₀ 0 1) ^ 2 = quadMk P₀ P₀ 0 := by
          rw [sq, quadMk_mul]; simp
        rw [hsq, quadMk_mul]
        simp [pow_succ]
  have hw_simp : w = quadMk P₀ 0 1 := by dsimp [w]; rw [hQ_zero]
  rw [hw_simp, hw_pow_even g, hz_pow (2 * g + 1), quadMk_eq_iff] at hmaster
  have hPA_pow : P₀ ^ g = A ^ (2 * g + 1) := hmaster.1
  -- Step 3: Pick a root `α ∈ K` of `A` (`deg A = g ≥ 1`) and compare maximal `(X - C α)` powers.
  have hA_deg_ne : A.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hA_mon.ne_zero, hA_deg]
    exact Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root A hA_deg_ne
  have hmax_factor : ∀ (F : K[X]) (d : ℕ), F.Monic → F.natDegree = d →
      ∃ (m : ℕ) (F₁ : K[X]), m ≤ d ∧ F = (Polynomial.X - Polynomial.C α) ^ m * F₁ ∧
        F₁.eval α ≠ 0 ∧ (F.eval α = 0 → 1 ≤ m) := by
    intro F d hF_mon hF_deg
    let S : Finset ℕ :=
      (Finset.range (d + 1)).filter fun k => (Polynomial.X - Polynomial.C α) ^ k ∣ F
    have h0_mem : 0 ∈ S := by simp [S]
    let m : ℕ := S.max' ⟨0, h0_mem⟩
    have hm_mem : m ∈ S := Finset.max'_mem S ⟨0, h0_mem⟩
    simp only [S, Finset.mem_filter, Finset.mem_range] at hm_mem
    obtain ⟨F₁, hF_eq⟩ := hm_mem.2
    have hF₁_ne : F₁ ≠ 0 := fun h0 => hF_mon.ne_zero (by rw [hF_eq, h0, mul_zero])
    refine ⟨m, F₁, by omega, hF_eq, ?_, ?_⟩
    · intro hF₁_ev
      have hdvd1 : Polynomial.X - Polynomial.C α ∣ F₁ :=
        Polynomial.dvd_iff_isRoot.mpr hF₁_ev
      obtain ⟨F₂, rfl⟩ := hdvd1
      have hdvd_succ : (Polynomial.X - Polynomial.C α) ^ (m + 1) ∣ F :=
        ⟨F₂, by rw [hF_eq, pow_succ]; ring⟩
      have hm_succ_le : m + 1 ≤ d := by
        have hdeg_eq := congrArg Polynomial.natDegree hF_eq
        have hpow_mon : ((Polynomial.X - Polynomial.C α) ^ m).Monic :=
          (Polynomial.monic_X_sub_C α).pow m
        have hlin_mon : (Polynomial.X - Polynomial.C α).Monic :=
          Polynomial.monic_X_sub_C α
        have hF₂_ne : F₂ ≠ 0 := fun h0 => hF₁_ne (by rw [h0, mul_zero])
        rw [hF_deg, hpow_mon.natDegree_mul' hF₁_ne,
          hlin_mon.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one,
          hlin_mon.natDegree_mul' hF₂_ne, Polynomial.natDegree_X_sub_C] at hdeg_eq
        omega
      have hmem_succ : m + 1 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hdvd_succ⟩
      have hle_max : m + 1 ≤ m := Finset.le_max' S (m + 1) hmem_succ
      omega
    · intro hF_ev
      by_cases hm0 : m = 0
      · exfalso
        rw [hm0, pow_zero, one_mul] at hF_eq
        have hdvd1 : Polynomial.X - Polynomial.C α ∣ F :=
          Polynomial.dvd_iff_isRoot.mpr hF_ev
        have h1_mem : 1 ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_range]
          have hd_pos : 1 ≤ d := by
            by_contra hd0
            have hd_eq : d = 0 := by omega
            have hF1 : F = 1 := Polynomial.eq_one_of_monic_natDegree_zero hF_mon (hF_deg.trans hd_eq)
            rw [hF1, Polynomial.eval_one] at hF_ev
            exact one_ne_zero hF_ev
          exact ⟨by omega, by simpa using hdvd1⟩
        have h1_le : 1 ≤ m := Finset.le_max' S 1 h1_mem
        omega
      · omega
  obtain ⟨m, A₁, hm_le, hA_fac, hA₁_ev, hm_pos_fn⟩ := hmax_factor A g hA_mon hA_deg
  obtain ⟨r, P₁, hr_le, hP_fac, hP₁_ev, _⟩ := hmax_factor P₀ (2 * g + 1) hP₀_mon_deg.1 hP₀_mon_deg.2
  have hm_pos : 1 ≤ m := hm_pos_fn hα_root
  have hfac_eq :
      (Polynomial.X - Polynomial.C α) ^ (g * r) * P₁ ^ g =
        (Polynomial.X - Polynomial.C α) ^ ((2 * g + 1) * m) * A₁ ^ (2 * g + 1) := by
    calc
      (Polynomial.X - Polynomial.C α) ^ (g * r) * P₁ ^ g
          = ((Polynomial.X - Polynomial.C α) ^ r * P₁) ^ g := by
              rw [mul_pow, ← pow_mul, mul_comm r g]
      _ = P₀ ^ g := by rw [← hP_fac]
      _ = A ^ (2 * g + 1) := hPA_pow
      _ = ((Polynomial.X - Polynomial.C α) ^ m * A₁) ^ (2 * g + 1) := by rw [← hA_fac]
      _ = (Polynomial.X - Polynomial.C α) ^ ((2 * g + 1) * m) * A₁ ^ (2 * g + 1) := by
            rw [mul_pow, ← pow_mul, mul_comm m (2 * g + 1)]
  have hgr_eq : g * r = (2 * g + 1) * m := by
    have hlin_ne : Polynomial.X - Polynomial.C α ≠ 0 :=
      (Polynomial.monic_X_sub_C α).ne_zero
    rcases lt_trichotomy (g * r) ((2 * g + 1) * m) with hlt | heq | hgt
    · exfalso
      have hsplit : (2 * g + 1) * m = g * r + ((2 * g + 1) * m - g * r) := by omega
      rw [hsplit, pow_add, mul_assoc] at hfac_eq
      have hcancel := mul_left_cancel₀ (pow_ne_zero (g * r) hlin_ne) hfac_eq
      have hev := congrArg (Polynomial.eval α) hcancel
      simp only [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self,
        zero_pow (by omega : (2 * g + 1) * m - g * r ≠ 0), zero_mul] at hev
      exact pow_ne_zero g hP₁_ev hev
    · exact heq
    · exfalso
      have hsplit : g * r = (2 * g + 1) * m + (g * r - (2 * g + 1) * m) := by omega
      rw [hsplit, pow_add, mul_assoc] at hfac_eq
      have hcancel := mul_left_cancel₀ (pow_ne_zero ((2 * g + 1) * m) hlin_ne) hfac_eq
      have hev := congrArg (Polynomial.eval α) hcancel
      simp only [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self,
        zero_pow (by omega : g * r - (2 * g + 1) * m ≠ 0), zero_mul] at hev
      exact pow_ne_zero (2 * g + 1) hA₁_ev hev.symm
  have hcop_g : Nat.Coprime (2 * g + 1) g := by
    have : 2 * g + 1 = 1 + 2 * g := by ring
    rw [this]
    exact (Nat.coprime_add_mul_right_left 1 g 2).mpr (Nat.coprime_one_left g)
  have hdvd_r : 2 * g + 1 ∣ r := hcop_g.dvd_of_dvd_mul_left ⟨m, hgr_eq⟩
  have hr_pos : 0 < r := by
    by_contra hr0
    have : r = 0 := by omega
    rw [this, mul_zero] at hgr_eq
    nlinarith
  have hr_ge : 2 * g + 1 ≤ r := Nat.le_of_dvd hr_pos hdvd_r
  have hr_eq : r = 2 * g + 1 := le_antisymm hr_le hr_ge
  have hm_eq : m = g := by
    rw [hr_eq] at hgr_eq
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * g + 1) (by linarith)
  have hmon_eq_pow : ∀ (F F₁ : K[X]) (d : ℕ), F.Monic → F.natDegree = d →
      F = (Polynomial.X - Polynomial.C α) ^ d * F₁ → F = (Polynomial.X - Polynomial.C α) ^ d := by
    intro F F₁ d hFm hFd hFeq
    have hF₁_ne : F₁ ≠ 0 := fun h0 => hFm.ne_zero (by rw [hFeq, h0, mul_zero])
    have hpm : ((Polynomial.X - Polynomial.C α) ^ d).Monic :=
      (Polynomial.monic_X_sub_C α).pow d
    have hpd : ((Polynomial.X - Polynomial.C α) ^ d).natDegree = d := by
      rw [(Polynomial.monic_X_sub_C α).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    have hdeg_sum := congrArg Polynomial.natDegree hFeq
    rw [hFd, hpm.natDegree_mul' hF₁_ne, hpd] at hdeg_sum
    have hF₁_deg0 : F₁.natDegree = 0 := by omega
    have hF₁_mon : F₁.Monic := by
      rw [Polynomial.Monic, ← one_mul F₁.leadingCoeff, ← hpm.leadingCoeff,
        ← Polynomial.leadingCoeff_mul, ← hFeq]
      exact hFm.leadingCoeff.trans hpm.leadingCoeff.symm
    rw [Polynomial.eq_one_of_monic_natDegree_zero hF₁_mon hF₁_deg0, mul_one] at hFeq
    exact hFeq
  have hP₀_pow : P₀ = (Polynomial.X - Polynomial.C α) ^ (2 * g + 1) :=
    hmon_eq_pow P₀ P₁ (2 * g + 1) hP₀_mon_deg.1 hP₀_mon_deg.2 (hr_eq ▸ hP_fac)
  have hA_pow : A = (Polynomial.X - Polynomial.C α) ^ g :=
    hmon_eq_pow A A₁ g hA_mon hA_deg (hm_eq ▸ hA_fac)
  -- Step 4: Depressed condition `P₀.coeff (2g) = 0` forces `α = 0`, hence `aT = 0, rT = 0, sT = 0`.
  have hP₀_c2g : P₀.coeff (2 * g) = 0 := by
    dsimp [P₀, depressedPolyR]
    have hne_top : ¬ (2 * g = 2 * g + 1) := by omega
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, hne_top, ↓reduceIte, zero_add,
      Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne_j : ¬ (2 * g = (j : ℕ)) := by have := j.2; omega
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne_j]
  have hα_zero : α = 0 := by
    have hpred := coeff_X_sub_C_pow_pred α (2 * g + 1) (by omega)
    rw [Nat.add_sub_cancel, ← hP₀_pow, hP₀_c2g] at hpred
    have hne : -(((2 * g + 1 : ℕ) : K)) ≠ 0 :=
      neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
    exact (mul_eq_zero.mp hpred.symm).resolve_left hne
  subst hα_zero
  simp only [map_zero, sub_zero] at hP₀_pow hA_pow
  ext s
  rw [Pi.zero_apply]
  rcases s with j | (k | k)
  · have hc := congrArg (fun p : K[X] => p.coeff (j : ℕ)) hP₀_pow
    dsimp [P₀, depressedPolyR] at hc
    have hne_top : ¬ ((j : ℕ) = 2 * g + 1) := by have := j.2; omega
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, hne_top, ↓reduceIte, zero_add,
      Polynomial.finsetSum_coeff] at hc
    rw [Finset.sum_eq_single j] at hc
    · simpa [aT, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hc
    · intro j' _ hj'
      have hne : (j : ℕ) ≠ (j' : ℕ) := fun h => hj' (Fin.ext h.symm)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  · have hc := congrArg (fun p : K[X] => p.coeff (k : ℕ)) hA_pow
    dsimp [A, monicAPolyR] at hc
    have hne_top : ¬ ((k : ℕ) = g) := by have := k.2; omega
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, hne_top, ↓reduceIte, zero_add,
      Polynomial.finsetSum_coeff] at hc
    rw [Finset.sum_eq_single k] at hc
    · simpa [rT, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hc
    · intro k' _ hk'
      have hne : (k : ℕ) ≠ (k' : ℕ) := fun h => hk' (Fin.ext h.symm)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem
  · have hc := congrArg (fun p : K[X] => p.coeff (k : ℕ)) hQ_zero
    dsimp [Q, shiftQPolyR] at hc
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k] at hc
    · simpa [sT, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hc
    · intro k' _ hk'
      have hne : (k : ℕ) ≠ (k' : ℕ) := fun h => hk' (Fin.ext h.symm)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem


/-! ## Section 3: Upper-Triangular Laurent Extraction, Resultant Scaling, and All-Genus `FormalHeightLe g` Lower Bound -/

/-- Rational translation shift `a_{2g} / (2g + 1)` depressing the `X^(2g)` term of
`hyperellipticPoly g a`. -/
def hypTranslationShift {F : Type*} [Field F] (g : ℕ) (a : Fin (2 * g + 1) → F) : F :=
  a ⟨2 * g, Nat.lt_succ_self _⟩ / ((2 * g + 1 : ℕ) : F)

/-- Scaled and depressed polynomial `(((hyperellipticPoly g a).map (algebraMap F E)).scaleRoots (μ^2)).taylor (-(μ^2 * shift))`. -/
def hypScaledDepressedPoly {F E : Type*} [Field F] [Field E] [Algebra F E]
    (g : ℕ) (a : Fin (2 * g + 1) → F) (μ : E) : E[X] :=
  Polynomial.taylor (-(μ ^ 2 * algebraMap F E (hypTranslationShift g a)))
    (((hyperellipticPoly g a).map (algebraMap F E)).scaleRoots (μ ^ 2))

/-- The `2g` depressed coefficients `(aT_0, ..., aT_{2g-1})` of `hypScaledDepressedPoly g a μ`. -/
def hypScaledDepressedCoeffs {F E : Type*} [Field F] [Field E] [Algebra F E]
    (g : ℕ) (a : Fin (2 * g + 1) → F) (μ : E) : Fin (2 * g) → E :=
  fun j => (hypScaledDepressedPoly g a μ).coeff (j : ℕ)

/-- Translated local `x`-Laurent coordinate `Ũ = μ^2 ι(x_hyp) + μ^2 * (a_{2g} / (2g + 1))`. -/
def hypTranslatedLaurentU {F E : Type*} [Field F] [Field E] [Algebra F E]
    (g : ℕ) (a : Fin (2 * g + 1) → F)
    (ι : hyperellipticSubalgebra g a →ₐ[F] E⸨X⸩) (μ : E) : E⸨X⸩ :=
  algebraMap E E⸨X⸩ (μ ^ 2) * ι ⟨hyperellipticX g a, hyperellipticX_mem g a⟩ +
    algebraMap E E⸨X⸩ (μ ^ 2 * algebraMap F E (hypTranslationShift g a))

lemma hyperellipticPoly_monic_and_natDegree {F : Type*} [Field F]
    (g : ℕ) (a : Fin (2 * g + 1) → F) :
    (hyperellipticPoly g a).Monic ∧ (hyperellipticPoly g a).natDegree = 2 * g + 1 := by
  unfold hyperellipticPoly
  have hlt : (∑ j : Fin (2 * g + 1), Polynomial.C (a j) * Polynomial.X ^ (j : ℕ)).degree <
      (Polynomial.X ^ (2 * g + 1) : F[X]).degree := by
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (2 * g + 1))).mpr fun j _ => ?_
    refine (Polynomial.degree_C_mul_X_pow_le (j : ℕ) (a j)).trans_lt ?_
    exact WithBot.coe_lt_coe.mpr j.2
  refine ⟨Polynomial.Monic.add_of_left (Polynomial.monic_X_pow _) hlt, ?_⟩
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]

private lemma coeff_X_add_C_pow_pred {K : Type*} [Field K] (τ : K) (n : ℕ) (hn : 1 ≤ n) :
    ((Polynomial.X + Polynomial.C τ) ^ n).coeff (n - 1) = ((n : ℕ) : K) * τ := by
  have h := coeff_X_sub_C_pow_pred (-τ) n hn
  simp only [map_neg, sub_neg_eq_add, mul_neg] at h
  linear_combination h

theorem hypScaledDepressedPoly_eq_depressedPolyR {F E : Type*} [Field F] [CharZero F]
    [Field E] [CharZero E] [Algebra F E] (g : ℕ) (a : Fin (2 * g + 1) → F) (μ : E) :
    hypScaledDepressedPoly g a μ = depressedPolyR g (hypScaledDepressedCoeffs g a μ) := by
  obtain ⟨hP_mon, hP_deg⟩ := hyperellipticPoly_monic_and_natDegree g a
  let P_E : E[X] := (hyperellipticPoly g a).map (algebraMap F E)
  have hPE_mon : P_E.Monic := hP_mon.map (algebraMap F E)
  have hPE_deg : P_E.natDegree = 2 * g + 1 := by rw [hP_mon.natDegree_map, hP_deg]
  let P_μ : E[X] := P_E.scaleRoots (μ ^ 2)
  have hPμ_mon : P_μ.Monic := (Polynomial.monic_scaleRoots_iff (μ ^ 2)).mpr hPE_mon
  have hPμ_deg : P_μ.natDegree = 2 * g + 1 := by
    rw [Polynomial.natDegree_scaleRoots, hPE_deg]
  let τ : E := -(μ ^ 2 * algebraMap F E (hypTranslationShift g a))
  let P₀ : E[X] := Polynomial.taylor τ P_μ
  change P₀ = depressedPolyR g (hypScaledDepressedCoeffs g a μ)
  have hP₀_deg : P₀.natDegree = 2 * g + 1 := by
    rw [Polynomial.natDegree_taylor, hPμ_deg]
  have hP₀_lc : P₀.leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff_taylor]; exact hPμ_mon.leadingCoeff
  have hP₀_mon : P₀.Monic := hP₀_lc
  -- Check `P₀.coeff (2g) = 0`.
  have hPμ_decomp :
      P_μ = Polynomial.X ^ (2 * g + 1) +
        Polynomial.C (P_μ.coeff (2 * g)) * Polynomial.X ^ (2 * g) +
        ∑ i ∈ Finset.range (2 * g), Polynomial.C (P_μ.coeff i) * Polynomial.X ^ i := by
    have hsum := P_μ.as_sum_range_C_mul_X_pow' (by rw [hPμ_deg]; omega : P_μ.natDegree < 2 * g + 2)
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at hsum
    have htop : P_μ.coeff (2 * g + 1) = 1 := by
      rw [← hPμ_deg]; exact hPμ_mon.coeff_natDegree
    rw [htop, map_one, one_mul] at hsum
    linear_combination hsum
  have hP₀_c2g : P₀.coeff (2 * g) = 0 := by
    dsimp [P₀]
    rw [hPμ_decomp, map_add, map_add, Polynomial.coeff_add, Polynomial.coeff_add]
    have h1 : (Polynomial.taylor τ ((Polynomial.X : E[X]) ^ (2 * g + 1))).coeff (2 * g) =
        ((2 * g + 1 : ℕ) : E) * τ := by
      rw [Polynomial.taylor_X_pow]
      simpa using coeff_X_add_C_pow_pred τ (2 * g + 1) (by omega)
    have h2 :
        (Polynomial.taylor τ (Polynomial.C (P_μ.coeff (2 * g)) * Polynomial.X ^ (2 * g))).coeff (2 * g) =
          P_μ.coeff (2 * g) := by
      rw [Polynomial.taylor_apply, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.X_pow_comp, Polynomial.coeff_C_mul]
      have hmon2g : ((Polynomial.X + Polynomial.C τ : E[X]) ^ (2 * g)).Monic :=
        (Polynomial.monic_X_add_C τ).pow (2 * g)
      have hdeg2g : ((Polynomial.X + Polynomial.C τ : E[X]) ^ (2 * g)).natDegree = 2 * g := by
        rw [(Polynomial.monic_X_add_C τ).natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
      have hc2g : ((Polynomial.X + Polynomial.C τ : E[X]) ^ (2 * g)).coeff (2 * g) = 1 := by
        simpa [hdeg2g] using hmon2g.coeff_natDegree
      rw [hc2g, mul_one]
    have h3 :
        (Polynomial.taylor τ
          (∑ i ∈ Finset.range (2 * g), Polynomial.C (P_μ.coeff i) * Polynomial.X ^ i)).coeff (2 * g) = 0 := by
      rw [map_sum, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [Polynomial.natDegree_taylor]
      exact (Polynomial.natDegree_C_mul_X_pow_le (P_μ.coeff i) i).trans_lt hi
    rw [h1, h2, h3, add_zero]
    have hPμ_2g : P_μ.coeff (2 * g) = μ ^ 2 * algebraMap F E (a ⟨2 * g, Nat.lt_succ_self _⟩) := by
      dsimp [P_μ]
      rw [Polynomial.coeff_scaleRoots, hPE_deg, show 2 * g + 1 - 2 * g = 1 by omega, pow_one]
      dsimp [P_E, hyperellipticPoly]
      rw [Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_X_pow]
      have hne : ¬ (2 * g = 2 * g + 1) := by omega
      simp only [hne, ↓reduceIte, zero_add, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single (⟨2 * g, Nat.lt_succ_self _⟩ : Fin (2 * g + 1))]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp only [↓reduceIte, mul_one]; ring
      · intro j _ hj
        have hnej : 2 * g ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hnej]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hPμ_2g]
    dsimp [τ, hypTranslationShift]
    rw [map_div₀, map_natCast]
    have h2g1_ne : ((2 * g + 1 : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [h2g1_ne]
    ring
  -- Compare all coefficients of `P₀` and `depressedPolyR g (hypScaledDepressedCoeffs g a μ)`.
  ext m
  dsimp [depressedPolyR, hypScaledDepressedCoeffs]
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  rcases lt_trichotomy m (2 * g) with hlt | rfl | hgt
  · have hne : ¬ (m = 2 * g + 1) := by omega
    simp only [hne, ↓reduceIte, zero_add]
    let m0 : Fin (2 * g) := ⟨m, hlt⟩
    rw [Finset.sum_eq_single m0]
    · simp [m0, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; rfl
    · intro j _ hj
      have hnej : m ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hnej]
    · intro hmem; exact absurd (Finset.mem_univ m0) hmem
  · have hne : ¬ (2 * g = 2 * g + 1) := by omega
    simp only [hne, ↓reduceIte, zero_add, hP₀_c2g]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have hnej : ¬ (2 * g = (j : ℕ)) := by have := j.2; omega
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hnej]
  · have hsum0 :
        (∑ j : Fin (2 * g),
          (Polynomial.C ((hypScaledDepressedPoly g a μ).coeff (j : ℕ)) *
            Polynomial.X ^ (j : ℕ)).coeff m) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hnej : ¬ (m = (j : ℕ)) := by have := j.2; omega
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hnej]
    rw [hsum0, add_zero]
    by_cases hm_eq : m = 2 * g + 1
    · subst hm_eq
      simp only [↓reduceIte]
      simpa [hP₀_deg] using hP₀_mon.coeff_natDegree
    · simp only [hm_eq, ↓reduceIte]
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [hP₀_deg]; omega

/-- Universal resultant `Res(P₀, P₀') ∈ MvPolynomial (HypParam g) ℚ` of the depressed polynomial. -/
def universalDepressedResultant (g : ℕ) : MvPolynomial (HypParam g) ℚ :=
  let P_univ := depressedPolyR g (fun j => MvPolynomial.X (Sum.inl j))
  Polynomial.resultant P_univ P_univ.derivative (2 * g + 1) (2 * g)

lemma hyperellipticPoly_resultant_deriv_ne_zero {F : Type*} [Field F] [CharZero F]
    {g : ℕ} {a : Fin (2 * g + 1) → F} (hsq : Squarefree (hyperellipticPoly g a)) :
    (hyperellipticPoly g a).resultant (hyperellipticPoly g a).derivative ≠ 0 := by
  exact Polynomial.resultant_ne_zero _ _ (PerfectField.separable_iff_squarefree.mpr hsq)

/-- Evaluating `universalDepressedResultant g` on `(hypScaledDepressedCoeffs g a μ, rT, sT)` yields
`μ ^ (4g(2g + 1)) * algebraMap F E (Res(P, P'))`. -/
theorem aeval_universalDepressedResultant {F E : Type*} [Field F] [CharZero F]
    [Field E] [CharZero E] [Algebra F E] {g : ℕ} (_hg : 1 ≤ g)
    (a : Fin (2 * g + 1) → F) (μ : E) (rT : Fin g → E) (sT : Fin (g + 1) → E) :
    MvPolynomial.aeval (hypParamPack (hypScaledDepressedCoeffs g a μ) rT sT)
      (universalDepressedResultant g) =
      μ ^ (4 * g * (2 * g + 1)) *
        algebraMap F E ((hyperellipticPoly g a).resultant (hyperellipticPoly g a).derivative) := by
  let v_pt := hypParamPack (hypScaledDepressedCoeffs g a μ) rT sT
  let ev : MvPolynomial (HypParam g) ℚ →+* E := (MvPolynomial.aeval v_pt).toRingHom
  let P_univ : (MvPolynomial (HypParam g) ℚ)[X] :=
    depressedPolyR g (fun j : Fin (2 * g) => MvPolynomial.X (R := ℚ) (σ := HypParam g) (Sum.inl j))
  change ev (Polynomial.resultant P_univ P_univ.derivative (2 * g + 1) (2 * g)) = _
  rw [← Polynomial.resultant_map_map]
  have hmap_P : P_univ.map ev = hypScaledDepressedPoly g a μ := by
    rw [hypScaledDepressedPoly_eq_depressedPolyR g a μ]
    dsimp [P_univ, depressedPolyR]
    rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    congr 2
    change MvPolynomial.aeval v_pt (MvPolynomial.X (Sum.inl j)) = _
    simp [v_pt, hypParamPack]
  have hmap_P' : P_univ.derivative.map ev = (hypScaledDepressedPoly g a μ).derivative := by
    rw [← Polynomial.derivative_map, hmap_P]
  rw [hmap_P, hmap_P']
  obtain ⟨hP_mon, hP_deg⟩ := hyperellipticPoly_monic_and_natDegree g a
  have hP'_deg : (hyperellipticPoly g a).derivative.natDegree = 2 * g := by
    apply le_antisymm (by have := Polynomial.natDegree_derivative_le (hyperellipticPoly g a); omega)
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [Polynomial.coeff_derivative, ← hP_deg, hP_mon.coeff_natDegree, one_mul]
    exact_mod_cast (by omega : 2 * g + 1 ≠ 0)
  let P_E : E[X] := (hyperellipticPoly g a).map (algebraMap F E)
  have hPE_deg : P_E.natDegree = 2 * g + 1 := by rw [hP_mon.natDegree_map, hP_deg]
  have hPE'_eq : P_E.derivative = (hyperellipticPoly g a).derivative.map (algebraMap F E) := by
    rw [Polynomial.derivative_map]
  have hPE'_deg : P_E.derivative.natDegree = 2 * g := by
    rw [hPE'_eq, Polynomial.natDegree_map_eq_of_injective (algebraMap F E).injective, hP'_deg]
  let P_μ : E[X] := P_E.scaleRoots (μ ^ 2)
  have hPμ_deg : P_μ.natDegree = 2 * g + 1 := by
    rw [Polynomial.natDegree_scaleRoots, hPE_deg]
  have hPμ'_eq : P_μ.derivative = P_E.derivative.scaleRoots (μ ^ 2) := by
    ext k
    simp only [P_μ, Polynomial.coeff_derivative, Polynomial.coeff_scaleRoots,
      hPE_deg, hPE'_deg, show 2 * g + 1 - (k + 1) = 2 * g - k by omega]
    ring
  have hPμ'_deg : P_μ.derivative.natDegree = 2 * g := by
    rw [hPμ'_eq, Polynomial.natDegree_scaleRoots, hPE'_deg]
  let τ : E := -(μ ^ 2 * algebraMap F E (hypTranslationShift g a))
  have htay_deriv : (Polynomial.taylor τ P_μ).derivative = Polynomial.taylor τ P_μ.derivative := by
    rw [Polynomial.taylor_apply, Polynomial.taylor_apply, Polynomial.derivative_comp]
    simp
  change Polynomial.resultant (Polynomial.taylor τ P_μ) (Polynomial.taylor τ P_μ).derivative
      (2 * g + 1) (2 * g) = _
  rw [htay_deriv]
  have hd1 : 2 * g + 1 = (Polynomial.taylor τ P_μ).natDegree := by
    rw [Polynomial.natDegree_taylor, hPμ_deg]
  have hd2 : 2 * g = (Polynomial.taylor τ P_μ.derivative).natDegree := by
    rw [Polynomial.natDegree_taylor, hPμ'_deg]
  rw [hd1, hd2, Polynomial.resultant_taylor, ← hd1, hPμ'_eq, Polynomial.resultant_scaleRoots,
    hPE_deg, hPE'_deg, hPE'_eq]
  have hmap_res :
      Polynomial.resultant P_E ((hyperellipticPoly g a).derivative.map (algebraMap F E))
        (2 * g + 1) (2 * g) =
        algebraMap F E ((hyperellipticPoly g a).resultant (hyperellipticPoly g a).derivative) := by
    dsimp [P_E]
    rw [Polynomial.resultant_map_map, ← hP_deg, ← hP'_deg]
  rw [hmap_res, ← pow_mul]
  congr 1
  ring

/-! ### Explicit All-Genus Laurent Power Bounds and Upper-Triangular Extraction -/

private def laurentPowBoundStep (N₁ N₂ : ℕ) (C₁ C₂ : ℕ → ℝ) : ℕ → ℝ :=
  fun K => ((K + N₁ + N₂ + 1 : ℕ) : ℝ) * C₁ (K + N₂) * C₂ (K + N₁)

private def laurentPowCap (N : ℕ) : ℕ → (ℕ → ℝ)
  | 0 => fun _ => 1
  | r + 1 => laurentPowBoundStep (N * r) N (laurentPowCap N r) (fun _ => 1)

private def laurentMonomialCap (g i j : ℕ) : ℕ → ℝ :=
  laurentPowBoundStep (2 * g * i) ((2 * g + 1) * j)
    (laurentPowCap (2 * g) i) (laurentPowCap (2 * g + 1) j)

private def hypMonomialZeroCap (g : ℕ) : ℝ :=
  1 + laurentPowCap (2 * g) (2 * g + 1) 0 + laurentPowCap (2 * g + 1) (2 * g) 0 +
    ∑ idx : HypCoeffIdx g, laurentMonomialCap g (idx.1.2 : ℕ) (idx.1.1 : ℕ) 0

private def hypArchStep (g : ℕ) : ℕ → ℝ
  | 0 => 1
  | d + 1 =>
      2 * hypMonomialZeroCap g +
        (Fintype.card (HypCoeffIdx g) : ℝ) * hypMonomialZeroCap g * hypArchStep g d

/-- Universal genus-only archimedean bound on all nonleading characteristic coefficients
`hypCharCoeff g idx` extracted from any unit-coefficient formal-disc Laurent pair `(f_{2g}, f_{2g+1})`. -/
def hypCharArchBound (g : ℕ) : ℝ :=
  hypArchStep g (2 * g * (2 * g + 1))

private def HasLaurentCap {E : Type*} [Field E] (v : AbsoluteValue E ℝ)
    (N : ℕ) (C : ℕ → ℝ) (f : E⸨X⸩) : Prop :=
  (∀ n : ℤ, n < -(N : ℤ) → f.coeff n = 0) ∧
  (∀ K : ℕ, 0 ≤ C K ∧ ∀ m : ℤ, m ≤ (K : ℤ) → v (f.coeff m) ≤ C K)

private lemma hasLaurentCap_one {E : Type*} [Field E] (v : AbsoluteValue E ℝ) :
    HasLaurentCap v 0 (fun _ => 1) 1 := by
  refine ⟨fun n hn => ?_, fun K => ⟨zero_le_one, fun m _ => ?_⟩⟩
  · have hne : ¬ (n = 0) := by omega
    simp [HahnSeries.coeff_one, hne]
  · rw [HahnSeries.coeff_one]
    split_ifs <;> simp

private lemma hasLaurentCap_of_unit_le {E : Type*} [Field E] (v : AbsoluteValue E ℝ)
    {N : ℕ} {f : E⸨X⸩} (hord : -(N : ℤ) ≤ f.order) (hle : ∀ n : ℤ, v (f.coeff n) ≤ 1) :
    HasLaurentCap v N (fun _ => 1) f := by
  refine ⟨fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn hord),
    fun K => ⟨zero_le_one, fun m _ => hle m⟩⟩

private lemma hasLaurentCap_mul {E : Type*} [Field E] (v : AbsoluteValue E ℝ)
    {N₁ N₂ : ℕ} {C₁ C₂ : ℕ → ℝ} {f₁ f₂ : E⸨X⸩}
    (h₁ : HasLaurentCap v N₁ C₁ f₁) (h₂ : HasLaurentCap v N₂ C₂ f₂) :
    HasLaurentCap v (N₁ + N₂) (laurentPowBoundStep N₁ N₂ C₁ C₂) (f₁ * f₂) := by
  classical
  refine ⟨fun n hn => ?_, fun K => ?_⟩
  · rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij => ?_
    rw [Finset.mem_antidiagonal] at hij
    by_cases hlt1 : ij.1 < -(N₁ : ℤ)
    · rw [h₁.1 ij.1 hlt1, zero_mul]
    · have hlt2 : ij.2 < -(N₂ : ℤ) := by omega
      rw [h₂.1 ij.2 hlt2, mul_zero]
  · have hC₁_nn : 0 ≤ C₁ (K + N₂) := (h₁.2 (K + N₂)).1
    have hC₂_nn : 0 ≤ C₂ (K + N₁) := (h₂.2 (K + N₁)).1
    refine ⟨by dsimp [laurentPowBoundStep]; positivity, fun m hm => ?_⟩
    rw [HahnSeries.coeff_mul]
    let S := Finset.antidiagonal f₁.isPWO_support f₂.isPWO_support m
    let I : Finset ℤ := Finset.Icc (-(N₁ : ℤ)) ((K + N₂ : ℕ) : ℤ)
    have hcard : S.card ≤ I.card := by
      refine Finset.card_le_card_of_injOn Prod.fst (fun ij hij => ?_) (fun p hp q hq hfst => ?_)
      · rw [Finset.mem_coe] at hij ⊢
        rw [Finset.mem_Icc]
        rw [Finset.mem_antidiagonal] at hij
        have h1 : -(N₁ : ℤ) ≤ ij.1 := by
          by_contra hlt
          push Not at hlt
          exact hij.1 (h₁.1 ij.1 hlt)
        have h2 : -(N₂ : ℤ) ≤ ij.2 := by
          by_contra hlt
          push Not at hlt
          exact hij.2.1 (h₂.1 ij.2 hlt)
        have hsum : ij.1 + ij.2 = m := hij.2.2
        omega
      · rw [Finset.mem_coe, Finset.mem_antidiagonal] at hp hq
        ext
        · exact hfst
        · have := hp.2.2; have := hq.2.2; omega
    have hI_card : I.card = K + N₁ + N₂ + 1 := by
      dsimp [I]
      rw [Int.card_Icc]
      omega
    calc
      v (∑ ij ∈ S, f₁.coeff ij.1 * f₂.coeff ij.2)
          ≤ ∑ ij ∈ S, v (f₁.coeff ij.1 * f₂.coeff ij.2) := v.sum_le _ _
      _ ≤ ∑ _ij ∈ S, (C₁ (K + N₂) * C₂ (K + N₁)) := by
            refine Finset.sum_le_sum fun ij hij => ?_
            rw [Finset.mem_antidiagonal] at hij
            have h1 : -(N₁ : ℤ) ≤ ij.1 := by
              by_contra hlt; push Not at hlt; exact hij.1 (h₁.1 ij.1 hlt)
            have h2 : -(N₂ : ℤ) ≤ ij.2 := by
              by_contra hlt; push Not at hlt; exact hij.2.1 (h₂.1 ij.2 hlt)
            have hp_le : ij.1 ≤ ((K + N₂ : ℕ) : ℤ) := by have := hij.2.2; omega
            have hq_le : ij.2 ≤ ((K + N₁ : ℕ) : ℤ) := by have := hij.2.2; omega
            rw [v.map_mul]
            exact mul_le_mul ((h₁.2 (K + N₂)).2 ij.1 hp_le) ((h₂.2 (K + N₁)).2 ij.2 hq_le)
              (v.nonneg _) hC₁_nn
      _ = (S.card : ℝ) * (C₁ (K + N₂) * C₂ (K + N₁)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((K + N₁ + N₂ + 1 : ℕ) : ℝ) * (C₁ (K + N₂) * C₂ (K + N₁)) := by
            have hcard_le : (S.card : ℝ) ≤ ((K + N₁ + N₂ + 1 : ℕ) : ℝ) := by
              rw [← hI_card]; exact_mod_cast hcard
            exact mul_le_mul_of_nonneg_right hcard_le (mul_nonneg hC₁_nn hC₂_nn)
      _ = laurentPowBoundStep N₁ N₂ C₁ C₂ K := by
            dsimp [laurentPowBoundStep]; ring

private lemma hasLaurentCap_pow {E : Type*} [Field E] (v : AbsoluteValue E ℝ)
    {N : ℕ} {f : E⸨X⸩} (hord : -(N : ℤ) ≤ f.order) (hle : ∀ n : ℤ, v (f.coeff n) ≤ 1)
    (r : ℕ) :
    HasLaurentCap v (N * r) (laurentPowCap N r) (f ^ r) := by
  induction r with
  | zero =>
      rw [Nat.mul_zero, pow_zero]
      exact hasLaurentCap_one v
  | succ r ih =>
      rw [Nat.mul_succ, pow_succ]
      exact hasLaurentCap_mul v ih (hasLaurentCap_of_unit_le v hord hle)

private lemma laurentPowCap_nonneg (N r K : ℕ) : 0 ≤ laurentPowCap N r K := by
  induction r generalizing K with
  | zero => dsimp [laurentPowCap]; norm_num
  | succ r ih =>
      dsimp [laurentPowCap, laurentPowBoundStep]
      have h1 := ih (K + N)
      positivity

private lemma laurentMonomialCap_nonneg (g i j K : ℕ) : 0 ≤ laurentMonomialCap g i j K := by
  dsimp [laurentMonomialCap, laurentPowBoundStep]
  have h1 := laurentPowCap_nonneg (2 * g) i (K + (2 * g + 1) * j)
  have h2 := laurentPowCap_nonneg (2 * g + 1) j (K + 2 * g * i)
  positivity

private lemma one_le_hypMonomialZeroCap (g : ℕ) : 1 ≤ hypMonomialZeroCap g := by
  dsimp [hypMonomialZeroCap]
  have h1 := laurentPowCap_nonneg (2 * g) (2 * g + 1) 0
  have h2 := laurentPowCap_nonneg (2 * g + 1) (2 * g) 0
  have h3 : 0 ≤ ∑ idx : HypCoeffIdx g, laurentMonomialCap g (idx.1.2 : ℕ) (idx.1.1 : ℕ) 0 :=
    Finset.sum_nonneg fun idx _ => laurentMonomialCap_nonneg g _ _ 0
  linarith

private lemma one_le_hypArchStep (g d : ℕ) : 1 ≤ hypArchStep g d := by
  induction d with
  | zero => dsimp [hypArchStep]; norm_num
  | succ d ih =>
      dsimp [hypArchStep]
      have hm := one_le_hypMonomialZeroCap g
      have hprod : 0 ≤ (Fintype.card (HypCoeffIdx g) : ℝ) * hypMonomialZeroCap g * hypArchStep g d := by
        positivity
      linarith

private lemma hypArchStep_mono (g : ℕ) : Monotone (hypArchStep g) := by
  refine monotone_nat_of_le_succ fun d => ?_
  have hm := one_le_hypMonomialZeroCap g
  have hd := one_le_hypArchStep g d
  rcases Nat.eq_zero_or_pos (Fintype.card (HypCoeffIdx g)) with hc0 | hc_pos
  · cases d with
    | zero => dsimp [hypArchStep]; simp [hc0]; linarith
    | succ d' => dsimp [hypArchStep]; simp [hc0]
  · dsimp [hypArchStep]
    have hc1 : (1 : ℝ) ≤ (Fintype.card (HypCoeffIdx g) : ℝ) := by exact_mod_cast hc_pos
    have hmul : hypArchStep g d ≤
        (Fintype.card (HypCoeffIdx g) : ℝ) * hypMonomialZeroCap g * hypArchStep g d := by
      have h1 : (1 : ℝ) ≤ (Fintype.card (HypCoeffIdx g) : ℝ) * hypMonomialZeroCap g :=
        one_le_mul_of_one_le_of_one_le hc1 hm
      simpa using mul_le_mul_of_nonneg_right h1 (le_trans zero_le_one hd)
    linarith

lemma one_le_hypCharArchBound (g : ℕ) : 1 ≤ hypCharArchBound g :=
  one_le_hypArchStep g _

private lemma nonarchimedean_laurent_mul_le_one {E : Type*} [Field E]
    {v : AbsoluteValue E ℝ} (hna : IsNonarchimedean v) {a b : E⸨X⸩}
    (ha : ∀ n : ℤ, v (a.coeff n) ≤ 1) (hb : ∀ n : ℤ, v (b.coeff n) ≤ 1) :
    ∀ n : ℤ, v ((a * b).coeff n) ≤ 1 := by
  classical
  intro n
  rw [HahnSeries.coeff_mul]
  let S := Finset.antidiagonal a.isPWO_support b.isPWO_support n
  have hsum : ∀ T : Finset (ℤ × ℤ),
      v (∑ ij ∈ T, a.coeff ij.1 * b.coeff ij.2) ≤ 1 := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert ij T hij ih =>
        rw [Finset.sum_insert hij]
        refine (hna _ _).trans (max_le ?_ ih)
        rw [v.map_mul]
        exact (mul_le_mul (ha ij.1) (hb ij.2) (v.nonneg _) zero_le_one).trans (by norm_num)
  exact hsum S

private lemma nonarchimedean_laurent_pow_le_one {E : Type*} [Field E]
    {v : AbsoluteValue E ℝ} (hna : IsNonarchimedean v) {a : E⸨X⸩}
    (ha : ∀ n : ℤ, v (a.coeff n) ≤ 1) (r : ℕ) :
    ∀ n : ℤ, v ((a ^ r).coeff n) ≤ 1 := by
  induction r with
  | zero =>
      intro n; rw [pow_zero, HahnSeries.coeff_one]; split_ifs <;> simp
  | succ r ih =>
      intro n; rw [pow_succ]; exact nonarchimedean_laurent_mul_le_one hna ih ha n

private lemma monic_laurent_order_and_coeff {E : Type*} [Field E]
    {Z W : E⸨X⸩} {g : ℕ}
    (hZ_ord : Z.order = -((2 * g : ℕ) : ℤ)) (hZ_lc : Z.leadingCoeff = 1)
    (hW_ord : W.order = -((2 * g + 1 : ℕ) : ℤ)) (hW_lc : W.leadingCoeff = 1)
    (i j : ℕ) :
    (Z ^ i * W ^ j).order = -((2 * g * i + (2 * g + 1) * j : ℕ) : ℤ) ∧
    (Z ^ i * W ^ j).leadingCoeff = 1 ∧
    (Z ^ i * W ^ j).coeff (-((2 * g * i + (2 * g + 1) * j : ℕ) : ℤ)) = 1 := by
  have hpow : ∀ {F : E⸨X⸩} {k : ℕ}, F.order = -(k : ℤ) → F.leadingCoeff = 1 →
      ∀ r : ℕ, (F ^ r).order = -((k * r : ℕ) : ℤ) ∧ (F ^ r).leadingCoeff = 1 := by
    intro F k hFord hFlc r
    induction r with
    | zero => simp
    | succ r ih =>
        rw [pow_succ]
        have hlc : (F ^ r * F).leadingCoeff = 1 := by
          rw [HahnSeries.leadingCoeff_mul, ih.2, hFlc, one_mul]
        have hord : (F ^ r * F).order = -((k * (r + 1) : ℕ) : ℤ) := by
          rw [HahnSeries.order_mul_of_ne_zero (by rw [ih.2, hFlc]; norm_num), ih.1, hFord]
          push_cast; ring
        exact ⟨hord, hlc⟩
  have hZi := hpow hZ_ord hZ_lc i
  have hWj := hpow hW_ord hW_lc j
  have hlc : (Z ^ i * W ^ j).leadingCoeff = 1 := by
    rw [HahnSeries.leadingCoeff_mul, hZi.2, hWj.2, one_mul]
  have hord : (Z ^ i * W ^ j).order = -((2 * g * i + (2 * g + 1) * j : ℕ) : ℤ) := by
    rw [HahnSeries.order_mul_of_ne_zero (by rw [hZi.2, hWj.2]; norm_num), hZi.1, hWj.1]
    push_cast; ring
  refine ⟨hord, hlc, ?_⟩
  rw [← hord, ← HahnSeries.leadingCoeff_eq]
  exact hlc

/-- Every element in `Submodule.span E (Set.range ι)` admits a representation `aeval (ι x_hyp) P₁ + aeval (ι x_hyp) Q₁ * ι y_hyp`. -/
lemma mem_span_range_hyperelliptic_representation {F E : Type*} [Field F] [Field E] [Algebra F E]
    {g : ℕ} {a : Fin (2 * g + 1) → F}
    (ι : hyperellipticSubalgebra g a →ₐ[F] E⸨X⸩) {f : E⸨X⸩}
    (hf : f ∈ Submodule.span E (Set.range ι)) :
    ∃ P₁ Q₁ : E[X],
      f = Polynomial.aeval (ι ⟨hyperellipticX g a, hyperellipticX_mem g a⟩) P₁ +
        Polynomial.aeval (ι ⟨hyperellipticX g a, hyperellipticX_mem g a⟩) Q₁ *
          ι ⟨hyperellipticY g a, hyperellipticY_mem g a⟩ := by
  let xA : hyperellipticSubalgebra g a := ⟨hyperellipticX g a, hyperellipticX_mem g a⟩
  let yA : hyperellipticSubalgebra g a := ⟨hyperellipticY g a, hyperellipticY_mem g a⟩
  have halg_laurent : ∀ c : F, algebraMap F E⸨X⸩ c = algebraMap E E⸨X⸩ (algebraMap F E c) := by
    intro c; ext m; rw [algebraMap_laurent_coeff, algebraMap_laurent_self_coeff]
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨u, rfl⟩
    rcases u.2 with ⟨P₀, Q₀, hu_eq⟩
    have hu_sub : u = Polynomial.aeval xA P₀ + Polynomial.aeval xA Q₀ * yA := by
      apply Subtype.ext
      have haeval : ∀ R : F[X], (Polynomial.aeval xA R).1 = Polynomial.aeval (hyperellipticX g a) R := by
        intro R
        induction R using Polynomial.induction_on' with
        | add p q ihp ihq => simp [map_add, ihp, ihq]
        | monomial n c =>
            rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
            have hpow : (xA ^ n).1 = (hyperellipticX g a) ^ n := by
              induction n with
              | zero => rfl
              | succ m ih => change (xA ^ m).1 * xA.1 = _; rw [ih]; rfl
            change (algebraMap F F⸨X⸩ c) * (xA ^ n).1 = _
            rw [hpow]
      change u.1 = (Polynomial.aeval xA P₀).1 + (Polynomial.aeval xA Q₀).1 * yA.1
      rw [haeval P₀, haeval Q₀]; exact hu_eq
    refine ⟨P₀.map (algebraMap F E), Q₀.map (algebraMap F E), ?_⟩
    have hmap_aeval : ∀ R : F[X],
        ι (Polynomial.aeval xA R) = Polynomial.aeval (ι xA) (R.map (algebraMap F E)) := by
      intro R
      induction R using Polynomial.induction_on' with
      | add p q ihp ihq => simp [Polynomial.map_add, map_add, ihp, ihq]
      | monomial n c =>
          rw [Polynomial.aeval_monomial, Polynomial.map_monomial, Polynomial.aeval_monomial,
            map_mul, AlgHom.commutes, map_pow, halg_laurent]
    conv_lhs => rw [hu_sub]
    rw [map_add, map_mul, hmap_aeval P₀, hmap_aeval Q₀]
  · exact ⟨0, 0, by simp⟩
  · rintro f₁ f₂ _ _ ⟨P₁, Q₁, rfl⟩ ⟨P₂, Q₂, rfl⟩
    refine ⟨P₁ + P₂, Q₁ + Q₂, ?_⟩
    simp only [map_add]; ring
  · rintro c f₁ _ ⟨P₁, Q₁, rfl⟩
    refine ⟨Polynomial.C c * P₁, Polynomial.C c * Q₁, ?_⟩
    rw [laurent_smul_eq_algebraMap_mul]
    simp only [map_mul, Polynomial.aeval_C]; ring

/-- **Local All-Genus Upper-Triangular Extraction Theorem**:
Given any monic Laurent pair `(f₂g, f₂g1)` of orders `(-2g, -(2g + 1))` and `v`-unit coefficients
inside `Submodule.span E (Set.range ι)` on `hyperellipticSubalgebra g a`, there exist depressed
parameters `(rT, sT)` such that `f₂g = aeval Ũ (monicAPolyR g rT)` and every nonleading
characteristic coefficient `hypCharCoeff g idx` at `(hypScaledDepressedCoeffs g a μ, rT, sT)` has
valuation `≤ 1` (when `v` is nonarchimedean) and `≤ hypCharArchBound g` (for every `v`). -/
theorem formalIsDisc_hyperelliptic_local_extraction
    {F E : Type*} [Field F] [CharZero F] [Field E] [CharZero E] [Algebra F E]
    {g : ℕ} (hg : 1 ≤ g) (a : Fin (2 * g + 1) → F)
    (v : AbsoluteValue E ℝ) (ι : hyperellipticSubalgebra g a →ₐ[F] E⸨X⸩) {μ : E}
    (hμ : μ ≠ 0)
    (hord_lc : ∀ f : hyperellipticSubalgebra g a,
      (ι f).order = f.1.order ∧
        (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff)
    {f₂g f₂g1 : E⸨X⸩}
    (hf₂g_mem : f₂g ∈ Submodule.span E (Set.range ι))
    (hf₂g_ord : f₂g.order = -((2 * g : ℕ) : ℤ))
    (hf₂g_lc : f₂g.leadingCoeff = 1)
    (hf₂g_le : ∀ n : ℤ, v (f₂g.coeff n) ≤ 1)
    (hf₂g1_mem : f₂g1 ∈ Submodule.span E (Set.range ι))
    (hf₂g1_ord : f₂g1.order = -((2 * g + 1 : ℕ) : ℤ))
    (hf₂g1_lc : f₂g1.leadingCoeff = 1)
    (hf₂g1_le : ∀ n : ℤ, v (f₂g1.coeff n) ≤ 1) :
    ∃ (rT : Fin g → E) (sT : Fin (g + 1) → E),
      f₂g = Polynomial.aeval (hypTranslatedLaurentU g a ι μ) (monicAPolyR g rT) ∧
      (IsNonarchimedean v →
        ∀ idx : HypCoeffIdx g,
          v (MvPolynomial.aeval (hypParamPack (hypScaledDepressedCoeffs g a μ) rT sT)
            (hypCharCoeff g idx)) ≤ 1) ∧
      (∀ idx : HypCoeffIdx g,
        v (MvPolynomial.aeval (hypParamPack (hypScaledDepressedCoeffs g a μ) rT sT)
          (hypCharCoeff g idx)) ≤ hypCharArchBound g) := by
  classical
  let xA : hyperellipticSubalgebra g a := ⟨hyperellipticX g a, hyperellipticX_mem g a⟩
  let yA : hyperellipticSubalgebra g a := ⟨hyperellipticY g a, hyperellipticY_mem g a⟩
  obtain ⟨_, hx_ord, hx_lc⟩ := hyperellipticX_order_and_leadingCoeff g a
  obtain ⟨_, hy_ord, hy_lc⟩ := hyperellipticY_order_and_leadingCoeff g a
  have hιx := hord_lc xA
  have hιy := hord_lc yA
  change (ι xA).order = (hyperellipticX g a).order ∧
    (ι xA).leadingCoeff = μ ^ (hyperellipticX g a).order * algebraMap F E (hyperellipticX g a).leadingCoeff at hιx
  change (ι yA).order = (hyperellipticY g a).order ∧
    (ι yA).leadingCoeff = μ ^ (hyperellipticY g a).order * algebraMap F E (hyperellipticY g a).leadingCoeff at hιy
  rw [hx_ord, hx_lc, map_one, mul_one] at hιx
  rw [hy_ord, hy_lc, map_one, mul_one] at hιy
  let shiftE : E := μ ^ 2 * algebraMap F E (hypTranslationShift g a)
  let τ : E := -shiftE
  let U : E⸨X⸩ := algebraMap E E⸨X⸩ (μ ^ 2) * ι xA
  let U_tilde : E⸨X⸩ := hypTranslatedLaurentU g a ι μ
  let V : E⸨X⸩ := algebraMap E E⸨X⸩ (μ ^ (2 * g + 1)) * ι yA
  have hU_tilde_def : U_tilde = U + algebraMap E E⸨X⸩ shiftE := rfl
  -- Orders and leading coefficients of `U`, `U_tilde`, and `V`.
  have hC_ord_lc : ∀ {c : E} (hc : c ≠ 0),
      (algebraMap E E⸨X⸩ c).order = 0 ∧ (algebraMap E E⸨X⸩ c).leadingCoeff = c := by
    intro c hc
    have hsingle : algebraMap E E⸨X⸩ c = HahnSeries.single 0 c := by
      ext m; rw [algebraMap_laurent_self_coeff, HahnSeries.coeff_single]; split_ifs <;> rfl
    rw [hsingle]
    refine ⟨HahnSeries.order_single hc, ?_⟩
    rw [HahnSeries.leadingCoeff_eq, HahnSeries.order_single hc, HahnSeries.coeff_single_same]
  have hμ2_ne : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ
  have hμ2g1_ne : μ ^ (2 * g + 1) ≠ 0 := pow_ne_zero (2 * g + 1) hμ
  have hU_lc : U.leadingCoeff = 1 := by
    dsimp [U]
    rw [HahnSeries.leadingCoeff_mul, (hC_ord_lc hμ2_ne).2, hιx.2,
      show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, mul_inv_cancel₀ hμ2_ne]
  have hU_ord : U.order = -2 := by
    dsimp [U]
    rw [HahnSeries.order_mul_of_ne_zero (by rw [← HahnSeries.leadingCoeff_mul]; change U.leadingCoeff ≠ 0; rw [hU_lc]; exact one_ne_zero),
      (hC_ord_lc hμ2_ne).1, hιx.1, zero_add]
  have hU_ne : U ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mp (by rw [hU_lc]; exact one_ne_zero)
  have hUt_ord_lc : U_tilde.order = -2 ∧ U_tilde.leadingCoeff = 1 := by
    rw [hU_tilde_def]
    by_cases hs0 : shiftE = 0
    · simp [hs0, hU_ord, hU_lc]
    · have hlt : U.order < (algebraMap E E⸨X⸩ shiftE).order := by
        rw [hU_ord, (hC_ord_lc hs0).1]; omega
      obtain ⟨_, hord, hlc⟩ := order_add_of_order_lt hU_ne hlt
      exact ⟨hord.trans hU_ord, hlc.trans hU_lc⟩
  have hV_lc : V.leadingCoeff = 1 := by
    dsimp [V]
    rw [HahnSeries.leadingCoeff_mul, (hC_ord_lc hμ2g1_ne).2, hιy.2, zpow_neg, zpow_natCast,
      mul_inv_cancel₀ hμ2g1_ne]
  have hV_ord : V.order = -((2 * g + 1 : ℕ) : ℤ) := by
    dsimp [V]
    rw [HahnSeries.order_mul_of_ne_zero (by rw [← HahnSeries.leadingCoeff_mul]; change V.leadingCoeff ≠ 0; rw [hV_lc]; exact one_ne_zero),
      (hC_ord_lc hμ2g1_ne).1, hιy.1, zero_add]
    push_cast; ring
  have hV_ne : V ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mp (by rw [hV_lc]; exact one_ne_zero)
  -- Check `V^2 = aeval U_tilde (depressedPolyR g (hypScaledDepressedCoeffs g a μ))`.
  have hV_sq : V ^ 2 =
      Polynomial.aeval U_tilde (depressedPolyR g (hypScaledDepressedCoeffs g a μ)) := by
    rw [← hypScaledDepressedPoly_eq_depressedPolyR g a μ]
    dsimp [hypScaledDepressedPoly]
    rw [Polynomial.taylor_apply, Polynomial.aeval_comp]
    have harg : Polynomial.aeval U_tilde (Polynomial.X + Polynomial.C τ) = U := by
      rw [map_add, Polynomial.aeval_X, Polynomial.aeval_C, hU_tilde_def]
      dsimp [τ]; rw [map_neg]; ring
    rw [harg]
    have hscl :
        Polynomial.aeval U
            (((hyperellipticPoly g a).map (algebraMap F E)).scaleRoots (μ ^ 2)) =
          algebraMap E E⸨X⸩ ((μ ^ 2) ^ ((hyperellipticPoly g a).map (algebraMap F E)).natDegree) *
            Polynomial.aeval (ι xA) ((hyperellipticPoly g a).map (algebraMap F E)) := by
      dsimp [U]
      rw [Polynomial.aeval_def, Polynomial.aeval_def,
        Polynomial.scaleRoots_eval₂_mul (algebraMap E E⸨X⸩) (ι xA) (μ ^ 2), ← map_pow]
    rw [hscl]
    obtain ⟨hP_mon, hP_deg⟩ := hyperellipticPoly_monic_and_natDegree g a
    have hPE_deg : ((hyperellipticPoly g a).map (algebraMap F E)).natDegree = 2 * g + 1 := by
      rw [hP_mon.natDegree_map, hP_deg]
    rw [hPE_deg]
    have hy_sq_sub : yA ^ 2 = Polynomial.aeval xA (hyperellipticPoly g a) := by
      apply Subtype.ext
      have hy_sq := hyperellipticY_sq_eq g a
      change (yA.1) ^ 2 = (Polynomial.aeval xA (hyperellipticPoly g a)).1
      rw [hy_sq]
      -- Both sides are `aeval (hyperellipticX g a) (hyperellipticPoly g a)`:
      have haeval : ∀ R : F[X], (Polynomial.aeval xA R).1 = Polynomial.aeval (hyperellipticX g a) R := by
        intro R
        induction R using Polynomial.induction_on' with
        | add p q ihp ihq => simp [map_add, ihp, ihq]
        | monomial n c =>
            rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
            have hpow : (xA ^ n).1 = (hyperellipticX g a) ^ n := by
              induction n with
              | zero => rfl
              | succ m ih => change (xA ^ m).1 * xA.1 = _; rw [ih]; rfl
            change (algebraMap F F⸨X⸩ c) * (xA ^ n).1 = _
            rw [hpow]
      rw [haeval]
    have halg_FE : ∀ c : F, algebraMap F E⸨X⸩ c = algebraMap E E⸨X⸩ (algebraMap F E c) := by
      intro c; ext m
      rw [algebraMap_laurent_coeff, algebraMap_laurent_self_coeff]
    have hι_ysq : (ι yA) ^ 2 =
        Polynomial.aeval (ι xA) ((hyperellipticPoly g a).map (algebraMap F E)) := by
      rw [← map_pow, hy_sq_sub]
      induction (hyperellipticPoly g a) using Polynomial.induction_on' with
      | add p q ihp ihq => simp [Polynomial.map_add, map_add, ihp, ihq]
      | monomial n c =>
          rw [Polynomial.aeval_monomial, Polynomial.map_monomial, Polynomial.aeval_monomial,
            map_mul, AlgHom.commutes, map_pow, halg_FE c]
    rw [← hι_ysq]
    dsimp [V]
    rw [mul_pow, ← map_pow]
    congr 2
    ring
  -- Convert any `span E (range ι)` element into `(U_tilde, V)` representation.
  have hrep_UV : ∀ {f : E⸨X⸩}, f ∈ Submodule.span E (Set.range ι) →
      ∃ P₂ Q₂ : E[X], f = Polynomial.aeval U_tilde P₂ + Polynomial.aeval U_tilde Q₂ * V := by
    intro f hf
    obtain ⟨P₁, Q₁, rfl⟩ := mem_span_range_hyperelliptic_representation ι hf
    let L_x : E[X] := Polynomial.C ((μ ^ 2)⁻¹) * (Polynomial.X - Polynomial.C shiftE)
    have haeval_Lx : Polynomial.aeval U_tilde L_x = ι xA := by
      dsimp [L_x]
      rw [map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C,
        hU_tilde_def]
      dsimp [U]
      rw [add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hμ2_ne, map_one, one_mul]
    have hy_from_V : ι yA = algebraMap E E⸨X⸩ ((μ ^ (2 * g + 1))⁻¹) * V := by
      dsimp [V]
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hμ2g1_ne, map_one, one_mul]
    have hcompP : Polynomial.aeval U_tilde (P₁.comp L_x) = Polynomial.aeval (ι xA) P₁ := by
      rw [Polynomial.aeval_comp, haeval_Lx]
    have hcompQ : Polynomial.aeval U_tilde (Q₁.comp L_x) = Polynomial.aeval (ι xA) Q₁ := by
      rw [Polynomial.aeval_comp, haeval_Lx]
    refine ⟨P₁.comp L_x, Polynomial.C ((μ ^ (2 * g + 1))⁻¹) * (Q₁.comp L_x), ?_⟩
    rw [hcompP, map_mul, Polynomial.aeval_C, hcompQ, hy_from_V]
    ring
  -- Step 1: Identify `f₂g = aeval U_tilde (monicAPolyR g rT)`.
  obtain ⟨A, B₂g, hf₂g_AB⟩ := hrep_UV hf₂g_mem
  have hB₂g_zero : B₂g = 0 := by
    by_contra hB_ne
    obtain ⟨hBe_ne, hBe_ord, _⟩ := aeval_order_neg_two hUt_ord_lc.1 hB_ne
    have hBV_ne : Polynomial.aeval U_tilde B₂g * V ≠ 0 := mul_ne_zero hBe_ne hV_ne
    have hBV_ord : (Polynomial.aeval U_tilde B₂g * V).order =
        -(2 * (B₂g.natDegree : ℤ)) - ((2 * g + 1 : ℕ) : ℤ) := by
      rw [HahnSeries.order_mul_of_ne_zero
          (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hBe_ne)
            (HahnSeries.leadingCoeff_ne_zero.mpr hV_ne)),
        hBe_ord, hV_ord]
      ring
    by_cases hA0 : A = 0
    · rw [hf₂g_AB, hA0, map_zero, zero_add, hBV_ord] at hf₂g_ord
      omega
    · obtain ⟨hAe_ne, hAe_ord, _⟩ := aeval_order_neg_two hUt_ord_lc.1 hA0
      rcases lt_trichotomy (Polynomial.aeval U_tilde A).order
          (Polynomial.aeval U_tilde B₂g * V).order with hlt | heq | hgt
      · rw [hf₂g_AB, (order_add_of_order_lt hAe_ne hlt).2.1] at hf₂g_ord
        rw [hf₂g_ord, hBV_ord] at hlt
        omega
      · rw [hAe_ord, hBV_ord] at heq; omega
      · rw [hf₂g_AB, add_comm, (order_add_of_order_lt hBV_ne hgt).2.1, hBV_ord] at hf₂g_ord
        omega
  rw [hB₂g_zero, map_zero, zero_mul, add_zero] at hf₂g_AB
  have hA_ne : A ≠ 0 := by
    rintro rfl
    rw [hf₂g_AB, map_zero, HahnSeries.order_zero] at hf₂g_ord
    omega
  obtain ⟨_, hAe_ord, hAe_lc⟩ := aeval_order_neg_two hUt_ord_lc.1 hA_ne
  have hA_deg : A.natDegree = g := by
    rw [hf₂g_AB] at hf₂g_ord
    rw [hf₂g_ord] at hAe_ord
    omega
  have hA_mon : A.Monic := by
    rw [hf₂g_AB] at hf₂g_lc
    rw [hf₂g_lc, hUt_ord_lc.2, one_pow, mul_one] at hAe_lc
    exact hAe_lc.symm
  let rT : Fin g → E := fun k => A.coeff (k : ℕ)
  have hA_eq : A = monicAPolyR g rT := by
    have hsum := A.as_sum_range_C_mul_X_pow' (by rw [hA_deg]; omega : A.natDegree < g + 1)
    rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range] at hsum
    have htop : A.coeff g = 1 := by rw [← hA_deg]; exact hA_mon.coeff_natDegree
    rw [htop, map_one, one_mul, add_comm] at hsum
    exact hsum
  -- Step 2: Identify `f₂g1 = V + aeval U_tilde (shiftQPolyR g sT)`.
  obtain ⟨Q, B₂g1, hf₂g1_QB⟩ := hrep_UV hf₂g1_mem
  have hB₂g1_ne : B₂g1 ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul, add_zero] at hf₂g1_QB
    by_cases hQ0 : Q = 0
    · rw [hf₂g1_QB, hQ0, map_zero, HahnSeries.order_zero] at hf₂g1_ord; omega
    · obtain ⟨_, hQe_ord, _⟩ := aeval_order_neg_two hUt_ord_lc.1 hQ0
      rw [hf₂g1_QB, hQe_ord] at hf₂g1_ord; omega
  obtain ⟨hBe1_ne, hBe1_ord, hBe1_lc⟩ := aeval_order_neg_two hUt_ord_lc.1 hB₂g1_ne
  have hBV1_ne : Polynomial.aeval U_tilde B₂g1 * V ≠ 0 := mul_ne_zero hBe1_ne hV_ne
  have hBV1_ord : (Polynomial.aeval U_tilde B₂g1 * V).order =
      -(2 * (B₂g1.natDegree : ℤ)) - ((2 * g + 1 : ℕ) : ℤ) := by
    rw [HahnSeries.order_mul_of_ne_zero
        (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hBe1_ne)
          (HahnSeries.leadingCoeff_ne_zero.mpr hV_ne)),
      hBe1_ord, hV_ord]
    ring
  have hQB_degs : B₂g1.natDegree = 0 ∧ Q.natDegree ≤ g ∧ B₂g1 = 1 := by
    by_cases hQ0 : Q = 0
    · rw [hQ0, map_zero, zero_add] at hf₂g1_QB
      have hdeg0 : B₂g1.natDegree = 0 := by
        rw [hf₂g1_QB, hBV1_ord] at hf₂g1_ord; omega
      have hlc1 : B₂g1.leadingCoeff = 1 := by
        have hlc := hf₂g1_lc
        rw [hf₂g1_QB, HahnSeries.leadingCoeff_mul, hBe1_lc, hUt_ord_lc.2, one_pow, mul_one,
          hV_lc, mul_one] at hlc
        exact hlc
      have hB1 : B₂g1 = 1 := Polynomial.eq_one_of_monic_natDegree_zero hlc1 hdeg0
      simp [hQ0, hB1]
    · obtain ⟨hQe_ne, hQe_ord, _⟩ := aeval_order_neg_two hUt_ord_lc.1 hQ0
      rcases lt_trichotomy (Polynomial.aeval U_tilde Q).order
          (Polynomial.aeval U_tilde B₂g1 * V).order with hlt | heq | hgt
      · exfalso
        rw [hf₂g1_QB, (order_add_of_order_lt hQe_ne hlt).2.1, hQe_ord] at hf₂g1_ord
        omega
      · exfalso
        rw [hQe_ord, hBV1_ord] at heq; omega
      · have hord_eq : -(2 * (B₂g1.natDegree : ℤ)) - ((2 * g + 1 : ℕ) : ℤ) =
            -((2 * g + 1 : ℕ) : ℤ) := by
          rw [← hBV1_ord, ← (order_add_of_order_lt hBV1_ne hgt).2.1, add_comm, ← hf₂g1_QB,
            hf₂g1_ord]
        have hdeg0 : B₂g1.natDegree = 0 := by omega
        have hQdeg : Q.natDegree ≤ g := by
          rw [hBV1_ord, hQe_ord, hdeg0] at hgt; omega
        have hlc1 : B₂g1.leadingCoeff = 1 := by
          have hlc := (order_add_of_order_lt hBV1_ne hgt).2.2
          rw [add_comm, ← hf₂g1_QB, hf₂g1_lc, HahnSeries.leadingCoeff_mul, hBe1_lc,
            hUt_ord_lc.2, one_pow, mul_one, hV_lc, mul_one] at hlc
          exact hlc.symm
        exact ⟨hdeg0, hQdeg, Polynomial.eq_one_of_monic_natDegree_zero hlc1 hdeg0⟩
  let sT : Fin (g + 1) → E := fun k => Q.coeff (k : ℕ)
  have hQ_eq : Q = shiftQPolyR g sT := by
    have hsum := Q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hQB_degs.2.1)
    rwa [← Fin.sum_univ_eq_sum_range] at hsum
  have hf₂g_eq : f₂g = Polynomial.aeval U_tilde (monicAPolyR g rT) := by
    rwa [← hA_eq]
  have hf₂g1_eq : f₂g1 = V + Polynomial.aeval U_tilde (shiftQPolyR g sT) := by
    rw [hf₂g1_QB, hQB_degs.2.2, map_one, one_mul, ← hQ_eq, add_comm]
  refine ⟨rT, sT, hf₂g_eq, ?_⟩
  -- Step 3: Upper-triangular descending-pole-order Laurent extraction from `hypCharpoly_master_identity`.
  let v_pt := hypParamPack (hypScaledDepressedCoeffs g a μ) rT sT
  let c : HypCoeffIdx g → E := fun idx => MvPolynomial.aeval v_pt (hypCharCoeff g idx)
  let M : HypCoeffIdx g → E⸨X⸩ := fun idx => f₂g ^ (idx.1.2 : ℕ) * f₂g1 ^ (idx.1.1 : ℕ)
  have hmaster := hypCharpoly_master_identity (E := E) (B := E⸨X⸩) hg
    (hypScaledDepressedCoeffs g a μ) rT sT U_tilde V hV_sq
  dsimp only at hmaster
  change (V + Polynomial.aeval U_tilde (shiftQPolyR g sT)) ^ (2 * g) -
      (Polynomial.aeval U_tilde (monicAPolyR g rT)) ^ (2 * g + 1) +
      ∑ idx : HypCoeffIdx g,
        algebraMap E E⸨X⸩ (c idx) *
          ((Polynomial.aeval U_tilde (monicAPolyR g rT)) ^ (idx.1.2 : ℕ) *
            (V + Polynomial.aeval U_tilde (shiftQPolyR g sT)) ^ (idx.1.1 : ℕ)) = 0 at hmaster
  rw [← hf₂g_eq, ← hf₂g1_eq] at hmaster
  have hsum_laurent :
      ∑ idx : HypCoeffIdx g, algebraMap E E⸨X⸩ (c idx) * M idx =
        f₂g ^ (2 * g + 1) - f₂g1 ^ (2 * g) := by
    dsimp [M]
    linear_combination hmaster
  -- Exact isolation formula for `c idx₀` at degree `-hypPoleOrder g idx₀`.
  have hisolate : ∀ idx₀ : HypCoeffIdx g,
      c idx₀ =
        (f₂g ^ (2 * g + 1)).coeff (-(hypPoleOrder g idx₀ : ℤ)) -
          (f₂g1 ^ (2 * g)).coeff (-(hypPoleOrder g idx₀ : ℤ)) -
          ∑ idx : HypCoeffIdx g,
            if hypPoleOrder g idx₀ < hypPoleOrder g idx then
              c idx * (M idx).coeff (-(hypPoleOrder g idx₀ : ℤ))
            else 0 := by
    intro idx₀
    let m₀ : ℤ := -(hypPoleOrder g idx₀ : ℤ)
    have hcoeff := congrArg (fun f : E⸨X⸩ => f.coeff m₀) hsum_laurent
    rw [HahnSeries.coeff_sub] at hcoeff
    have hsum_coeff : ∀ S : Finset (HypCoeffIdx g),
        (∑ idx ∈ S, algebraMap E E⸨X⸩ (c idx) * M idx).coeff m₀ =
          ∑ idx ∈ S, c idx * (M idx).coeff m₀ := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert idx S hidx ih =>
          rw [Finset.sum_insert hidx, HahnSeries.coeff_add, ih, Finset.sum_insert hidx,
            ← laurent_smul_eq_algebraMap_mul, HahnSeries.coeff_smul, smul_eq_mul]
    rw [hsum_coeff Finset.univ] at hcoeff
    have hsplit_sum :
        (∑ idx : HypCoeffIdx g, c idx * (M idx).coeff m₀) =
          c idx₀ +
            ∑ idx : HypCoeffIdx g,
              if hypPoleOrder g idx₀ < hypPoleOrder g idx then
                c idx * (M idx).coeff m₀
              else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx₀)]
      have hdiag : (M idx₀).coeff m₀ = 1 :=
        (monic_laurent_order_and_coeff hf₂g_ord hf₂g_lc hf₂g1_ord hf₂g1_lc
          (idx₀.1.2 : ℕ) (idx₀.1.1 : ℕ)).2.2
      rw [hdiag, mul_one]
      congr 1
      rw [← Finset.add_sum_erase (s := Finset.univ)
        (f := fun idx =>
          if hypPoleOrder g idx₀ < hypPoleOrder g idx then c idx * (M idx).coeff m₀ else 0)
        (a := idx₀) (Finset.mem_univ idx₀)]
      simp only [lt_irrefl, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun idx hidx => ?_
      have hne : idx ≠ idx₀ := Finset.ne_of_mem_erase hidx
      have hpole_ne : hypPoleOrder g idx ≠ hypPoleOrder g idx₀ :=
        fun h => hne (hypPoleOrder_injective hg h)
      split_ifs with hgt
      · rfl
      · have hlt_pole : hypPoleOrder g idx < hypPoleOrder g idx₀ := by omega
        have hM_ord := (monic_laurent_order_and_coeff hf₂g_ord hf₂g_lc hf₂g1_ord hf₂g1_lc
          (idx.1.2 : ℕ) (idx.1.1 : ℕ)).1
        have hm_lt : m₀ < (M idx).order := by
          dsimp [M] at hM_ord ⊢
          rw [hM_ord]
          dsimp [m₀, hypPoleOrder]
          exact neg_lt_neg (by exact_mod_cast hlt_pole)
        rw [HahnSeries.coeff_eq_zero_of_lt_order hm_lt, mul_zero]
    rw [hsplit_sum] at hcoeff
    dsimp [m₀] at hcoeff
    linear_combination hcoeff
  -- Nonarchimedean induction on `D = hypCharCoeffWeight g idx`.
  refine ⟨fun hna => ?_, ?_⟩
  · have hZ_pow := nonarchimedean_laurent_pow_le_one hna hf₂g_le (2 * g + 1)
    have hW_pow := nonarchimedean_laurent_pow_le_one hna hf₂g1_le (2 * g)
    have hM_le : ∀ idx : HypCoeffIdx g, ∀ n : ℤ, v ((M idx).coeff n) ≤ 1 := fun idx =>
      nonarchimedean_laurent_mul_le_one hna
        (nonarchimedean_laurent_pow_le_one hna hf₂g_le _)
        (nonarchimedean_laurent_pow_le_one hna hf₂g1_le _)
    have hna_sub : ∀ x y : E, v (x - y) ≤ max (v x) (v y) := fun x y => by
      rw [sub_eq_add_neg, ← v.map_neg y]; exact hna x (-y)
    have hstep : ∀ D : ℕ, ∀ idx₀ : HypCoeffIdx g,
        hypCharCoeffWeight g idx₀ ≤ D → v (c idx₀) ≤ 1 := by
      intro D
      induction D with
      | zero =>
          intro idx₀ hle
          have := hypCharCoeffWeight_pos g idx₀
          omega
      | succ d ih =>
          intro idx₀ hle
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact ih idx₀ (Nat.le_of_lt_succ hlt)
          · rw [hisolate idx₀]
            refine (hna_sub _ _).trans (max_le ((hna_sub _ _).trans
              (max_le (hZ_pow _) (hW_pow _))) ?_)
            have hsum_le : ∀ S : Finset (HypCoeffIdx g),
                v (∑ idx ∈ S,
                  if hypPoleOrder g idx₀ < hypPoleOrder g idx then
                    c idx * (M idx).coeff (-(hypPoleOrder g idx₀ : ℤ))
                  else 0) ≤ 1 := by
              intro S
              induction S using Finset.induction_on with
              | empty => simp
              | @insert idx S hidx ihS =>
                  rw [Finset.sum_insert hidx]
                  refine (hna _ _).trans (max_le ?_ ihS)
                  split_ifs with hgt
                  · have hwt_le : hypCharCoeffWeight g idx ≤ d := by
                      dsimp [hypCharCoeffWeight] at heq ⊢
                      have := idx.2
                      omega
                    rw [v.map_mul]
                    exact (mul_le_mul (ih idx hwt_le) (hM_le idx _)
                      (v.nonneg _) zero_le_one).trans (by norm_num)
                  · simp
            exact hsum_le Finset.univ
    intro idx₀
    exact hstep (hypCharCoeffWeight g idx₀) idx₀ le_rfl
  · -- Archimedean / general absolute-value induction on `D = hypCharCoeffWeight g idx`.
    have hZ_ord_ge : -((2 * g : ℕ) : ℤ) ≤ f₂g.order := le_of_eq hf₂g_ord.symm
    have hW_ord_ge : -((2 * g + 1 : ℕ) : ℤ) ≤ f₂g1.order := le_of_eq hf₂g1_ord.symm
    have hZ_cap := hasLaurentCap_pow v hZ_ord_ge hf₂g_le (2 * g + 1)
    have hW_cap := hasLaurentCap_pow v hW_ord_ge hf₂g1_le (2 * g)
    have hM_cap : ∀ idx : HypCoeffIdx g,
        HasLaurentCap v (hypPoleOrder g idx) (laurentMonomialCap g (idx.1.2 : ℕ) (idx.1.1 : ℕ))
          (M idx) := fun idx =>
      hasLaurentCap_mul v
        (hasLaurentCap_pow v hZ_ord_ge hf₂g_le (idx.1.2 : ℕ))
        (hasLaurentCap_pow v hW_ord_ge hf₂g1_le (idx.1.1 : ℕ))
    have hZ0_le : ∀ m : ℤ, m ≤ 0 → v ((f₂g ^ (2 * g + 1)).coeff m) ≤ hypMonomialZeroCap g := by
      intro m hm
      refine ((hZ_cap.2 0).2 m (by simpa using hm)).trans ?_
      dsimp [hypMonomialZeroCap]
      have h2 := laurentPowCap_nonneg (2 * g + 1) (2 * g) 0
      have h3 : 0 ≤ ∑ idx : HypCoeffIdx g, laurentMonomialCap g (idx.1.2 : ℕ) (idx.1.1 : ℕ) 0 :=
        Finset.sum_nonneg fun idx _ => laurentMonomialCap_nonneg g _ _ 0
      linarith
    have hW0_le : ∀ m : ℤ, m ≤ 0 → v ((f₂g1 ^ (2 * g)).coeff m) ≤ hypMonomialZeroCap g := by
      intro m hm
      refine ((hW_cap.2 0).2 m (by simpa using hm)).trans ?_
      dsimp [hypMonomialZeroCap]
      have h1 := laurentPowCap_nonneg (2 * g) (2 * g + 1) 0
      have h3 : 0 ≤ ∑ idx : HypCoeffIdx g, laurentMonomialCap g (idx.1.2 : ℕ) (idx.1.1 : ℕ) 0 :=
        Finset.sum_nonneg fun idx _ => laurentMonomialCap_nonneg g _ _ 0
      linarith
    have hM0_le : ∀ (idx : HypCoeffIdx g) (m : ℤ), m ≤ 0 →
        v ((M idx).coeff m) ≤ hypMonomialZeroCap g := by
      intro idx m hm
      refine (((hM_cap idx).2 0).2 m (by simpa using hm)).trans ?_
      dsimp [hypMonomialZeroCap]
      have h1 := laurentPowCap_nonneg (2 * g) (2 * g + 1) 0
      have h2 := laurentPowCap_nonneg (2 * g + 1) (2 * g) 0
      have hsingle : laurentMonomialCap g (idx.1.2 : ℕ) (idx.1.1 : ℕ) 0 ≤
          ∑ idx' : HypCoeffIdx g, laurentMonomialCap g (idx'.1.2 : ℕ) (idx'.1.1 : ℕ) 0 :=
        Finset.single_le_sum
          (f := fun idx' : HypCoeffIdx g => laurentMonomialCap g (idx'.1.2 : ℕ) (idx'.1.1 : ℕ) 0)
          (fun idx' _ => laurentMonomialCap_nonneg g _ _ 0) (Finset.mem_univ idx)
      linarith
    have habv_sub : ∀ x y : E, v (x - y) ≤ v x + v y := fun x y => by
      rw [sub_eq_add_neg, ← v.map_neg y]; exact v.add_le x (-y)
    have hstep : ∀ D : ℕ, ∀ idx₀ : HypCoeffIdx g,
        hypCharCoeffWeight g idx₀ ≤ D → v (c idx₀) ≤ hypArchStep g D := by
      intro D
      induction D with
      | zero =>
          intro idx₀ hle
          have := hypCharCoeffWeight_pos g idx₀
          omega
      | succ d ih =>
          intro idx₀ hle
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact (ih idx₀ (Nat.le_of_lt_succ hlt)).trans
              (hypArchStep_mono g (Nat.le_succ d))
          · rw [hisolate idx₀]
            have hm₀_le : -(hypPoleOrder g idx₀ : ℤ) ≤ 0 := by omega
            have h12 :
                v ((f₂g ^ (2 * g + 1)).coeff (-(hypPoleOrder g idx₀ : ℤ)) -
                    (f₂g1 ^ (2 * g)).coeff (-(hypPoleOrder g idx₀ : ℤ))) ≤
                  2 * hypMonomialZeroCap g := by
              have hsub := habv_sub
                ((f₂g ^ (2 * g + 1)).coeff (-(hypPoleOrder g idx₀ : ℤ)))
                ((f₂g1 ^ (2 * g)).coeff (-(hypPoleOrder g idx₀ : ℤ)))
              linarith [hZ0_le _ hm₀_le, hW0_le _ hm₀_le]
            have hsum_le :
                v (∑ idx : HypCoeffIdx g,
                  if hypPoleOrder g idx₀ < hypPoleOrder g idx then
                    c idx * (M idx).coeff (-(hypPoleOrder g idx₀ : ℤ))
                  else 0) ≤
                  (Fintype.card (HypCoeffIdx g) : ℝ) * hypMonomialZeroCap g * hypArchStep g d := by
              calc
                v (∑ idx : HypCoeffIdx g, _)
                    ≤ ∑ idx : HypCoeffIdx g,
                        v (if hypPoleOrder g idx₀ < hypPoleOrder g idx then
                            c idx * (M idx).coeff (-(hypPoleOrder g idx₀ : ℤ))
                          else 0) := v.sum_le _ _
                _ ≤ ∑ _idx : HypCoeffIdx g, (hypMonomialZeroCap g * hypArchStep g d) := by
                      refine Finset.sum_le_sum fun idx _ => ?_
                      split_ifs with hgt
                      · have hwt_le : hypCharCoeffWeight g idx ≤ d := by
                          dsimp [hypCharCoeffWeight] at heq ⊢
                          have := idx.2
                          omega
                        rw [v.map_mul, mul_comm (hypMonomialZeroCap g)]
                        exact mul_le_mul (ih idx hwt_le) (hM0_le idx _ hm₀_le)
                          (v.nonneg _) (le_trans zero_le_one (one_le_hypArchStep g d))
                      · rw [v.map_zero]
                        exact mul_nonneg
                          (le_trans zero_le_one (one_le_hypMonomialZeroCap g))
                          (le_trans zero_le_one (one_le_hypArchStep g d))
                _ = (Fintype.card (HypCoeffIdx g) : ℝ) * hypMonomialZeroCap g * hypArchStep g d := by
                      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
            refine (habv_sub _ _).trans ?_
            dsimp [hypArchStep]
            linarith
    intro idx₀
    have hwt_le : hypCharCoeffWeight g idx₀ ≤ 2 * g * (2 * g + 1) := by
      dsimp [hypCharCoeffWeight]; omega
    exact (hstep (hypCharCoeffWeight g idx₀) idx₀ le_rfl).trans
      (hypArchStep_mono g hwt_le)

/-! ### All-Genus Smooth Hyperelliptic `FormalHeightLe g` Lower Bound -/

lemma log_product_formula_sum_eq_zero {K : Type*} [Field K] [NumberField K]
    {x : K} (hx : x ≠ 0) :
    (∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (v x)) +
      (∑ᶠ w : FinitePlace K, Real.log (w x)) = 0 := by
  have hprod :
      (∏ v : InfinitePlace K, (v x) ^ v.mult) * (∏ᶠ w : FinitePlace K, w x) = 1 :=
    NumberField.prod_abs_eq_one hx
  have hinf_pos : ∀ v : InfinitePlace K, 0 < (v x) ^ v.mult :=
    fun v => pow_pos (InfinitePlace.pos_iff.mpr hx) _
  have hinf_prod_pos : 0 < ∏ v : InfinitePlace K, (v x) ^ v.mult :=
    Finset.prod_pos fun v _ => hinf_pos v
  have hfin_supp : (Function.mulSupport fun w : FinitePlace K => w x).Finite :=
    FinitePlace.hasFiniteMulSupport hx
  have hfin_pos : 0 < ∏ᶠ w : FinitePlace K, w x := by
    rw [finprod_eq_prod _ hfin_supp]
    exact Finset.prod_pos fun w _ => w.1.pos hx
  have hlog := congrArg Real.log hprod
  rw [Real.log_one, Real.log_mul (ne_of_gt hinf_prod_pos) (ne_of_gt hfin_pos),
    Real.log_prod (fun v _ => ne_of_gt (hinf_pos v))] at hlog
  simp_rw [Real.log_pow] at hlog
  have hfin_log :
      Real.log (∏ᶠ w : FinitePlace K, w x) = ∑ᶠ w : FinitePlace K, Real.log (w x) := by
    rw [finprod_eq_prod _ hfin_supp,
      Real.log_prod (fun w _ => ne_of_gt (w.1.pos hx)),
      finsum_eq_sum_of_support_subset _ (s := hfin_supp.toFinset)]
    intro w hw
    rw [Function.mem_support] at hw
    have hwx_ne1 : w x ≠ 1 := fun h1 => hw (by rw [h1, Real.log_one])
    exact (hfin_supp.mem_toFinset).mpr (Function.mem_mulSupport.mpr hwx_ne1)
  rwa [hfin_log] at hlog

/-- **Genus-Uniform Smooth Hyperelliptic Resultant Valuation Theorem**:
For every genus `g ≥ 1`, there exist a positive integer `M_Δ ≥ 1` and a constant `C_Δ ≥ 1`
depending **only on `g`** such that for every number-field/char-0 extension `E / F`, every
`a : Fin (2g + 1) → F`, every place `v` of `E`, and every `FormalIsDisc g v ι μ` witness on
`hyperellipticSubalgebra g a`,
`v ((M_Δ : E) * algebraMap F E (Res(P, P'))) * (v μ)^(4g(2g + 1))` is bounded by `1` at every
nonarchimedean place and by `C_Δ` at every place. -/
theorem exists_genus_uniform_hyperelliptic_resultant_bounds {g : ℕ} (hg : 1 ≤ g) :
    ∃ (M_Δ : ℕ) (_hM : 1 ≤ M_Δ) (C_Δ : ℝ),
      1 ≤ C_Δ ∧
      ∀ {F E : Type*} [Field F] [CharZero F] [Field E] [CharZero E] [Algebra F E]
        (a : Fin (2 * g + 1) → F) (v : AbsoluteValue E ℝ)
        (ι : hyperellipticSubalgebra g a →ₐ[F] E⸨X⸩) (μ : E),
        FormalIsDisc g v ι μ →
        (IsNonarchimedean v →
          v ((M_Δ : E) * algebraMap F E
              ((hyperellipticPoly g a).resultant (hyperellipticPoly g a).derivative)) *
            v μ ^ (4 * g * (2 * g + 1)) ≤ 1) ∧
        v ((M_Δ : E) * algebraMap F E
            ((hyperellipticPoly g a).resultant (hyperellipticPoly g a).derivative)) *
          v μ ^ (4 * g * (2 * g + 1)) ≤ C_Δ := by
  obtain ⟨M_Δ, hM_pos, archCap, harch_ge1, hmaster⟩ :=
    exists_nat_mul_and_archCap_of_posWeight_zeroLocus_origin
      (hypParamWeight g) (hypParamWeight_pos g)
      (hypCharCoeffWeight g) (hypCharCoeffWeight_pos g)
      (hypCharCoeff g) (hypCharCoeff_isWeightedHomogeneous hg)
      (hypCharCoeff_zeroLocus_eq_zero hg)
      (universalDepressedResultant g)
  refine ⟨M_Δ, hM_pos, archCap (hypCharArchBound g), harch_ge1 _, ?_⟩
  intro F E _ _ _ _ _ a v ι μ hdisc
  have hk2g : 2 * g ∈ Set.Icc (2 * g) (4 * g) := ⟨le_rfl, by omega⟩
  have hk2g1 : 2 * g + 1 ∈ Set.Icc (2 * g) (4 * g) := ⟨by omega, by omega⟩
  obtain ⟨f₂g, hf₂g_mem, hf₂g_ord, hf₂g_lc, hf₂g_le⟩ := hdisc.2.2 (2 * g) hk2g
  obtain ⟨f₂g1, hf₂g1_mem, hf₂g1_ord, hf₂g1_lc, hf₂g1_le⟩ := hdisc.2.2 (2 * g + 1) hk2g1
  obtain ⟨rT, sT, _, hna_char, harch_char⟩ :=
    formalIsDisc_hyperelliptic_local_extraction hg a v ι hdisc.1 hdisc.2.1
      hf₂g_mem hf₂g_ord hf₂g_lc hf₂g_le hf₂g1_mem hf₂g1_ord hf₂g1_lc hf₂g1_le
  let v_pt := hypParamPack (hypScaledDepressedCoeffs g a μ) rT sT
  obtain ⟨hna_G, harch_G⟩ := hmaster (E := E) v v_pt
  have heval_G :
      MvPolynomial.aeval v_pt (universalDepressedResultant g) =
      μ ^ (4 * g * (2 * g + 1)) *
        algebraMap F E ((hyperellipticPoly g a).resultant (hyperellipticPoly g a).derivative) :=
    aeval_universalDepressedResultant hg a μ rT sT
  have hmul_eq :
      v ((M_Δ : E) * MvPolynomial.aeval v_pt (universalDepressedResultant g)) =
        v ((M_Δ : E) * algebraMap F E
            ((hyperellipticPoly g a).resultant (hyperellipticPoly g a).derivative)) *
          v μ ^ (4 * g * (2 * g + 1)) := by
    rw [heval_G]
    have hcomm :
        (M_Δ : E) * (μ ^ (4 * g * (2 * g + 1)) *
          algebraMap F E ((hyperellipticPoly g a).resultant (hyperellipticPoly g a).derivative)) =
        ((M_Δ : E) *
          algebraMap F E ((hyperellipticPoly g a).resultant (hyperellipticPoly g a).derivative)) *
          μ ^ (4 * g * (2 * g + 1)) := by ring
    rw [hcomm, v.map_mul, map_pow]
  rw [← hmul_eq]
  exact ⟨fun hna => hna_G hna (hna_char hna), harch_G (hypCharArchBound g) harch_char⟩

/-- **All-Genus Smooth Hyperelliptic Formal-Disc Height Lower Bound**:
For **every** genus `g ≥ 1`, there exists an explicit nonnegative constant `C_g ≥ 0` depending
**only on `g`** such that for **every** number field `F` and **every** squarefree odd-degree monic
hyperelliptic polynomial `hyperellipticPoly g a ∈ F[X]`, every real `h` satisfying
`FormalHeightLe g (hyperellipticSubalgebra g a) h` obeys `-(Module.finrank ℚ F : ℝ) * C_g ≤ h`. -/
theorem allGenus_smooth_hyperelliptic_formalHeightLe_lower_bound {g : ℕ} (hg : 1 ≤ g) :
    ∃ C_g : ℝ, 0 ≤ C_g ∧
      ∀ {F : Type} [Field F] [NumberField F]
        (a : Fin (2 * g + 1) → F),
        Squarefree (hyperellipticPoly g a) →
        ∀ h : ℝ, FormalHeightLe g (hyperellipticSubalgebra g a) h →
          -(Module.finrank ℚ F : ℝ) * C_g ≤ h := by
  obtain ⟨M_Δ, hM_pos, C_Δ, hC_ge1, hres⟩ :=
    exists_genus_uniform_hyperelliptic_resultant_bounds hg
  let N_exp : ℕ := 4 * g * (2 * g + 1)
  have hN_pos : (0 : ℝ) < (N_exp : ℝ) := by
    dsimp [N_exp]
    have : 0 < 4 * g * (2 * g + 1) := by positivity
    exact_mod_cast this
  let C_g : ℝ := Real.log C_Δ / (N_exp : ℝ)
  refine ⟨C_g, div_nonneg (Real.log_nonneg hC_ge1) hN_pos.le, ?_⟩
  intro F _ _ a hsq h hFormal
  rcases hFormal with ⟨E, hFE, hNFE, hAlg, μ, ν, harch, hnonarch, hfin_ν, hsum_le⟩
  let : Field E := hFE
  have : NumberField E := hNFE
  let : Algebra F E := hAlg
  have hΔ_ne : (hyperellipticPoly g a).resultant (hyperellipticPoly g a).derivative ≠ 0 :=
    hyperellipticPoly_resultant_deriv_ne_zero hsq
  let η : E :=
    (M_Δ : E) * algebraMap F E ((hyperellipticPoly g a).resultant (hyperellipticPoly g a).derivative)
  have hη_ne : η ≠ 0 := by
    refine mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) ?_
    exact fun h0 => hΔ_ne ((algebraMap F E).injective (by simpa using h0))
  have harch_pt : ∀ v : InfinitePlace E,
      Real.log (v η) + (N_exp : ℝ) * Real.log (v (μ v)) ≤ Real.log C_Δ := by
    intro v
    obtain ⟨ι, hdisc⟩ := harch v
    have hle := (hres a v.1 ι (μ v) hdisc).2
    change v η * v (μ v) ^ N_exp ≤ C_Δ at hle
    have hvη : 0 < v η := InfinitePlace.pos_iff.mpr hη_ne
    have hvμ : 0 < v (μ v) := InfinitePlace.pos_iff.mpr hdisc.1
    have hlog := Real.log_le_log (mul_pos hvη (pow_pos hvμ N_exp)) hle
    rwa [Real.log_mul (ne_of_gt hvη) (ne_of_gt (pow_pos hvμ N_exp)), Real.log_pow] at hlog
  have hnonarch_pt : ∀ w : FinitePlace E,
      Real.log (w η) + (N_exp : ℝ) * Real.log (w (ν w)) ≤ 0 := by
    intro w
    obtain ⟨ι, hdisc⟩ := hnonarch w
    have hle := (hres a w.1 ι (ν w) hdisc).1 (FinitePlace.add_le w)
    change w η * w (ν w) ^ N_exp ≤ 1 at hle
    have hwη : 0 < w η := w.1.pos hη_ne
    have hwν : 0 < w (ν w) := w.1.pos hdisc.1
    have hlog := Real.log_le_log (mul_pos hwη (pow_pos hwν N_exp)) hle
    rwa [Real.log_one, Real.log_mul (ne_of_gt hwη) (ne_of_gt (pow_pos hwν N_exp)),
      Real.log_pow] at hlog
  have harch_sum :
      (∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v η)) +
        (N_exp : ℝ) * (∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v (μ v))) ≤
      (Module.finrank ℚ E : ℝ) * Real.log C_Δ := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun (v : InfinitePlace E) _ =>
      mul_le_mul_of_nonneg_left (harch_pt v) (Nat.cast_nonneg v.mult)
    have hmult : (∑ v : InfinitePlace E, (v.mult : ℝ)) = (Module.finrank ℚ E : ℝ) := by
      exact_mod_cast NumberField.InfinitePlace.sum_mult_eq (K := E)
    simp only [mul_add, mul_left_comm _ (N_exp : ℝ), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, hmult] at hsum
    exact hsum
  classical
  have hsupp_η : (Function.support fun w : FinitePlace E => Real.log (w η)).Finite := by
    refine (FinitePlace.hasFiniteMulSupport hη_ne).subset fun w hw => ?_
    rw [Function.mem_support] at hw
    rw [Function.mem_mulSupport]
    exact fun h1 => hw (by rw [h1, Real.log_one])
  have hsupp_ν : (Function.support fun w : FinitePlace E => Real.log (w (ν w))).Finite := by
    refine hfin_ν.subset fun w hw => ?_
    rw [Function.mem_support] at hw
    simp only [Set.mem_ofPred_eq]
    exact fun h1 => hw (by rw [h1, Real.log_one])
  let U : Finset (FinitePlace E) := hsupp_η.toFinset ∪ hsupp_ν.toFinset
  have hfinsum_η : (∑ᶠ w : FinitePlace E, Real.log (w η)) = ∑ w ∈ U, Real.log (w η) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by
      simp only [U, Finset.coe_union, Set.mem_union]
      exact Or.inl ((hsupp_η.mem_toFinset).mpr hw)
  have hfinsum_ν : (∑ᶠ w : FinitePlace E, Real.log (w (ν w))) = ∑ w ∈ U, Real.log (w (ν w)) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by
      simp only [U, Finset.coe_union, Set.mem_union]
      exact Or.inr ((hsupp_ν.mem_toFinset).mpr hw)
  have hnonarch_sum :
      (∑ᶠ w : FinitePlace E, Real.log (w η)) +
        (N_exp : ℝ) * (∑ᶠ w : FinitePlace E, Real.log (w (ν w))) ≤ 0 := by
    rw [hfinsum_η, hfinsum_ν, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_nonpos fun w _ => hnonarch_pt w
  have hpf_η := log_product_formula_sum_eq_zero hη_ne
  have htot :
      -(Module.finrank ℚ E : ℝ) * Real.log C_Δ ≤
        (N_exp : ℝ) * ((Module.finrank F E : ℝ) * h) := by
    have hμν_upper :
        (N_exp : ℝ) * ((∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v (μ v))) +
          (∑ᶠ w : FinitePlace E, Real.log (w (ν w)))) ≤
        (Module.finrank ℚ E : ℝ) * Real.log C_Δ := by
      linarith
    have hμν_lower :
        (N_exp : ℝ) * (-((∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v (μ v))) +
          (∑ᶠ w : FinitePlace E, Real.log (w (ν w))))) ≤
        (N_exp : ℝ) * ((Module.finrank F E : ℝ) * h) :=
      mul_le_mul_of_nonneg_left hsum_le hN_pos.le
    linarith
  have htower : (Module.finrank ℚ F : ℝ) * (Module.finrank F E : ℝ) = (Module.finrank ℚ E : ℝ) := by
    exact_mod_cast Module.finrank_mul_finrank ℚ F E
  have hdegFE_pos : (0 : ℝ) < (Module.finrank F E : ℝ) := by
    have : 0 < Module.finrank F E := Module.finrank_pos
    exact_mod_cast this
  rw [← htower] at htot
  have hmul_le :
      ((Module.finrank F E : ℝ) * (N_exp : ℝ)) * (-(Module.finrank ℚ F : ℝ) * C_g) ≤
        ((Module.finrank F E : ℝ) * (N_exp : ℝ)) * h := by
    dsimp [C_g]
    have hcancel : (N_exp : ℝ) * (Real.log C_Δ / (N_exp : ℝ)) = Real.log C_Δ :=
      mul_div_cancel₀ _ (ne_of_gt hN_pos)
    calc
      ((Module.finrank F E : ℝ) * (N_exp : ℝ)) * (-(Module.finrank ℚ F : ℝ) * (Real.log C_Δ / (N_exp : ℝ)))
          = -(Module.finrank ℚ F : ℝ) * (Module.finrank F E : ℝ) *
              ((N_exp : ℝ) * (Real.log C_Δ / (N_exp : ℝ))) := by ring
      _ = -((Module.finrank ℚ F : ℝ) * (Module.finrank F E : ℝ)) * Real.log C_Δ := by
            rw [hcancel]; ring
      _ ≤ (N_exp : ℝ) * ((Module.finrank F E : ℝ) * h) := htot
      _ = ((Module.finrank F E : ℝ) * (N_exp : ℝ)) * h := by ring
  exact le_of_mul_le_mul_left hmul_le (mul_pos hdegFE_pos hN_pos)

/-- **All-Genus Smooth Hyperelliptic `BddBelow` Corollary (`g ≥ 1`)**:
For every genus `g ≥ 1`, every number field `F`, and every squarefree odd-degree monic polynomial
`hyperellipticPoly g a ∈ F[X]`, `{h : ℝ | FormalHeightLe g (hyperellipticSubalgebra g a) h}` is
bounded below (in sharp contrast to `hyperellipticSubalgebra g 0`, where `¬ BddBelow` holds for
every `g ≥ 1`). -/
theorem allGenus_smooth_hyperelliptic_bddBelow_formalHeightLe
    {F : Type} [Field F] [NumberField F] {g : ℕ} (hg : 1 ≤ g)
    (a : Fin (2 * g + 1) → F) (hsq : Squarefree (hyperellipticPoly g a)) :
    BddBelow {h : ℝ | FormalHeightLe g (hyperellipticSubalgebra g a) h} := by
  obtain ⟨C_g, _, hbound⟩ := allGenus_smooth_hyperelliptic_formalHeightLe_lower_bound hg
  exact ⟨-(Module.finrank ℚ F : ℝ) * C_g, fun h hh => hbound a hsq h hh⟩

end

end TruthMines.AllGenusHyperellipticWeilOfDiscs
