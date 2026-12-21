module

public import TruthMines.FunctorialityProbeInjectivity.Defs
public import TruthMines.Core.NumberTheory.Arith.Artin.EulerTwist
public import TruthMines.Core.NumberTheory.Arith.CFT.GalMatch
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory
import TruthMines.Core.NumberTheory.Transcendence.Shared.ModCyc
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Real-Test Derivative Parity, Small-Support Extraction from Ye `(7.21)`, and Global Hecke Probes

Supporting infrastructure for `Main.lean`:
1. Hermitian reflection and derivative parity `conj(ϕ^{(j)}(0)) = (-1)^j ϕ^{(j)}(0)` for real pair
   tests, showing symmetric real tests (`f̂ = ĝ`) depend exclusively on `{Re(C_{2k})}_{k ≥ 0}`.
2. Explicit construction of admissible smooth, small-support real-test Fourier pairs
   `f̂, ĝ ∈ C_c^∞((-δ, δ))` (`∀ δ > 0`, via `ContDiffBump`) extracting every individual
   `Re(C_{2k})` and `Im(C_{2k+1})` from Ye's `(7.21)` asymptotic functional `yeSecondaryFunctional`.
3. Unconditional existence of cyclic global finite-order Hecke character probe families
   `ψ : Fin ℓ → CFT.Hecke F` with prescribed root-of-unity Frobenius values at any finite place
   `v : FinPlace F` of an arbitrary number field `F ⊂ ℂ` (`CFT.exists_atPrime` +
   `ExtendedRiemannHypothesis.classFieldTheory`).
-/

@[expose] public section
noncomputable section

namespace TruthMines.FunctorialityProbeInjectivity

open Polynomial Complex BigOperators NumberField Filter Set
open scoped Topology Classical
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Arith

/-! ## 1. Hermitian reflection, derivative parity, and symmetric-test invariance -/

lemma iteratedDeriv_conj_of_hermitian :
    ∀ (j : ℕ) {ϕ : ℝ → ℂ}, ContDiff ℝ j ϕ →
      (∀ x : ℝ, starRingEnd ℂ (ϕ x) = ϕ (-x)) →
      ∀ u : ℝ, starRingEnd ℂ (iteratedDeriv j ϕ u) = (-1 : ℂ) ^ j * iteratedDeriv j ϕ (-u)
  | 0, ϕ, _, hsym, u => by
    simp [hsym u]
  | j + 1, ϕ, hcd, hsym, u => by
    have hcd_j : ContDiff ℝ j ϕ := hcd.of_le (by exact_mod_cast Nat.le_succ j)
    have hdiff : Differentiable ℝ (iteratedDeriv j ϕ) :=
      hcd.differentiable_iteratedDeriv j (by exact_mod_cast Nat.lt_succ_self j)
    have ih := fun x : ℝ => iteratedDeriv_conj_of_hermitian j hcd_j hsym x
    have hfun : (fun x : ℝ => (Complex.conjCLE : ℂ →L[ℝ] ℂ) (iteratedDeriv j ϕ x)) =
        (fun x : ℝ => (-1 : ℂ) ^ j * iteratedDeriv j ϕ (-x)) := by
      funext x
      exact ih x
    have hd_lhs : HasDerivAt (fun x : ℝ => (Complex.conjCLE : ℂ →L[ℝ] ℂ) (iteratedDeriv j ϕ x))
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ) (deriv (iteratedDeriv j ϕ) u)) u :=
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt u (hdiff u).hasDerivAt)
    have hd_rhs : HasDerivAt (fun x : ℝ => (-1 : ℂ) ^ j * iteratedDeriv j ϕ (-x))
        ((-1 : ℂ) ^ j * (-1 : ℝ) • deriv (iteratedDeriv j ϕ) (-u)) u :=
      (HasDerivAt.scomp u (hdiff (-u)).hasDerivAt (hasDerivAt_neg u)).const_mul ((-1 : ℂ) ^ j)
    rw [hfun] at hd_lhs
    have heq := hd_lhs.unique hd_rhs
    rw [iteratedDeriv_succ]
    calc
      starRingEnd ℂ (deriv (iteratedDeriv j ϕ) u)
          = (Complex.conjCLE : ℂ →L[ℝ] ℂ) (deriv (iteratedDeriv j ϕ) u) := rfl
      _ = (-1 : ℂ) ^ j * (-1 : ℝ) • deriv (iteratedDeriv j ϕ) (-u) := heq
      _ = (-1 : ℂ) ^ (j + 1) * deriv (iteratedDeriv j ϕ) (-u) := by simp [pow_succ]

lemma iteratedDeriv_of_even :
    ∀ (j : ℕ) {ψ : ℝ → ℂ}, ContDiff ℝ j ψ →
      (∀ x : ℝ, ψ x = ψ (-x)) →
      ∀ u : ℝ, iteratedDeriv j ψ u = (-1 : ℂ) ^ j * iteratedDeriv j ψ (-u)
  | 0, ψ, _, heven, u => by
    simp [heven u]
  | j + 1, ψ, hcd, heven, u => by
    have hcd_j : ContDiff ℝ j ψ := hcd.of_le (by exact_mod_cast Nat.le_succ j)
    have hdiff : Differentiable ℝ (iteratedDeriv j ψ) :=
      hcd.differentiable_iteratedDeriv j (by exact_mod_cast Nat.lt_succ_self j)
    have ih := fun x : ℝ => iteratedDeriv_of_even j hcd_j heven x
    have hfun : iteratedDeriv j ψ = (fun x : ℝ => (-1 : ℂ) ^ j * iteratedDeriv j ψ (-x)) :=
      funext ih
    have hd_lhs : HasDerivAt (iteratedDeriv j ψ) (deriv (iteratedDeriv j ψ) u) u :=
      (hdiff u).hasDerivAt
    have hd_rhs : HasDerivAt (fun x : ℝ => (-1 : ℂ) ^ j * iteratedDeriv j ψ (-x))
        ((-1 : ℂ) ^ j * (-1 : ℝ) • deriv (iteratedDeriv j ψ) (-u)) u :=
      (HasDerivAt.scomp u (hdiff (-u)).hasDerivAt (hasDerivAt_neg u)).const_mul ((-1 : ℂ) ^ j)
    have hd_lhs' : HasDerivAt (fun x : ℝ => (-1 : ℂ) ^ j * iteratedDeriv j ψ (-x))
        (deriv (iteratedDeriv j ψ) u) u := by
      rwa [← hfun]
    have heq := hd_lhs'.unique hd_rhs
    rw [iteratedDeriv_succ]
    calc
      deriv (iteratedDeriv j ψ) u
          = (-1 : ℂ) ^ j * (-1 : ℝ) • deriv (iteratedDeriv j ψ) (-u) := heq
      _ = (-1 : ℂ) ^ (j + 1) * deriv (iteratedDeriv j ψ) (-u) := by simp [pow_succ]

theorem real_pair_test_iteratedDeriv_parity_proof {fHat gHat : ℝ → ℂ}
    (hf : IsRealTestFourier fHat) (hg : IsRealTestFourier gHat) :
    (∀ j : ℕ, ContDiff ℝ j (pairTestWeight fHat gHat) →
      starRingEnd ℂ (iteratedDeriv j (pairTestWeight fHat gHat) 0) =
        (-1 : ℂ) ^ j * iteratedDeriv j (pairTestWeight fHat gHat) 0) ∧
    (∀ k : ℕ, ContDiff ℝ (2 * k + 1) (pairTestWeight fHat fHat) →
      iteratedDeriv (2 * k + 1) (pairTestWeight fHat fHat) 0 = 0) := by
  refine ⟨fun j hcd => ?_, fun k hcd => ?_⟩
  · have hsym : ∀ x : ℝ, starRingEnd ℂ (pairTestWeight fHat gHat x) =
        pairTestWeight fHat gHat (-x) := fun x => by
      unfold pairTestWeight
      rw [map_mul, hf x, hg (-x), neg_neg]
    simpa using iteratedDeriv_conj_of_hermitian j hcd hsym 0
  · have heven : ∀ x : ℝ, pairTestWeight fHat fHat x = pairTestWeight fHat fHat (-x) := fun x => by
      unfold pairTestWeight
      rw [neg_neg, mul_comm]
    have h0 := iteratedDeriv_of_even (2 * k + 1) hcd heven 0
    have hpow : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [neg_zero, hpow, neg_one_mul] at h0
    have h2 : (2 : ℂ) * iteratedDeriv (2 * k + 1) (pairTestWeight fHat fHat) 0 = 0 := by
      calc
        (2 : ℂ) * iteratedDeriv (2 * k + 1) (pairTestWeight fHat fHat) 0
            = iteratedDeriv (2 * k + 1) (pairTestWeight fHat fHat) 0 +
                iteratedDeriv (2 * k + 1) (pairTestWeight fHat fHat) 0 := two_mul _
        _ = iteratedDeriv (2 * k + 1) (pairTestWeight fHat fHat) 0 +
              (-iteratedDeriv (2 * k + 1) (pairTestWeight fHat fHat) 0) := by
              nth_rw 2 [h0]
        _ = 0 := add_neg_cancel _
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- For any symmetric admissible real test (`f̂ = ĝ`), Ye's `(7.21)` functional
`yeSecondaryFunctional c fHat fHat J` depends strictly on the even-order real parts
`{(c (2 * k)).re | 2 * k ≤ J}`. -/
theorem yeSecondaryFunctional_symmetric_eq_of_even_re_eq
    {c₁ c₂ : ℕ → ℂ} {δ : ℝ} {fHat : ℝ → ℂ} (hf : IsAdmissibleRealTest δ fHat)
    (heven : ∀ k : ℕ, (c₁ (2 * k)).re = (c₂ (2 * k)).re) (J : ℕ) :
    yeSecondaryFunctional c₁ fHat fHat J = yeSecondaryFunctional c₂ fHat fHat J := by
  unfold yeSecondaryFunctional
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcd_top : ContDiff ℝ (⊤ : ℕ∞) (pairTestWeight fHat fHat) := by
    unfold pairTestWeight
    exact hf.2.1.mul (hf.2.1.comp contDiff_neg)
  have hcd_j : ContDiff ℝ j (pairTestWeight fHat fHat) :=
    hcd_top.of_le (by exact_mod_cast le_top)
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have hpar := (real_pair_test_iteratedDeriv_parity_proof hf.1 hf.1).1 (2 * k) hcd_j
    have hpow : (-1 : ℂ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    rw [hpow, one_mul] at hpar
    have him : (iteratedDeriv (2 * k) (pairTestWeight fHat fHat) 0).im = 0 :=
      Complex.conj_eq_iff_im.mp hpar
    unfold yeSecondaryTerm
    simp [hpow, Complex.mul_re, him, heven k]
  · have hzero := (real_pair_test_iteratedDeriv_parity_proof hf.1 hf.1).2 k hcd_j
    unfold yeSecondaryTerm
    simp [hzero]

/-! ## 2. Small-support smooth real-test extraction of `Re(C_{2k})` and `Im(C_{2k+1})` -/

lemma iteratedDeriv_complex_mul_pow :
    ∀ (j m : ℕ) (a : ℂ) (u : ℝ),
      iteratedDeriv j (fun x : ℝ => (a * (x : ℂ)) ^ m) u =
        a ^ m * (Nat.descFactorial m j : ℂ) * (u : ℂ) ^ (m - j)
  | 0, m, a, u => by
    simp [mul_pow]
  | j + 1, m, a, u => by
    have hfun : iteratedDeriv j (fun x : ℝ => (a * (x : ℂ)) ^ m) =
        (fun x : ℝ => (a ^ m * (Nat.descFactorial m j : ℂ)) * (x : ℂ) ^ (m - j)) := by
      funext x
      exact iteratedDeriv_complex_mul_pow j m a x
    rw [iteratedDeriv_succ, hfun]
    rcases Nat.eq_zero_or_pos (m - j) with hzero | hpos
    · have hmj : m < j + 1 := by omega
      have hdesc : Nat.descFactorial m (j + 1) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr hmj
      have hsub : m - (j + 1) = 0 := by omega
      rw [hzero, hdesc, hsub]
      simp
    · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have hcast_fn : (fun x : ℝ => (x : ℂ) ^ (r + 1)) =
          (fun x : ℝ => (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) (x ^ (r + 1))) := by
        funext x
        exact (Complex.ofReal_pow x (r + 1)).symm
      have hd_pow : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (r + 1))
          ((Complex.ofRealCLM : ℝ →L[ℝ] ℂ) (((r + 1 : ℕ) : ℝ) * u ^ r)) u := by
        rw [hcast_fn]
        exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_pow (r + 1) u))
      have hd_mul := hd_pow.const_mul (a ^ m * (Nat.descFactorial m j : ℂ))
      rw [hr, hd_mul.deriv]
      have hdesc : (Nat.descFactorial m (j + 1) : ℂ) =
          ((r + 1 : ℕ) : ℂ) * (Nat.descFactorial m j : ℂ) := by
        rw [Nat.descFactorial_succ, hr]
        push_cast
        ring
      have hsub : m - (j + 1) = r := by omega
      rw [hdesc, hsub]
      change a ^ m * (Nat.descFactorial m j : ℂ) *
          ((((r + 1 : ℕ) : ℝ) * u ^ r : ℝ) : ℂ) = _
      push_cast
      ring

lemma iteratedDeriv_I_mul_pow_zero (j m : ℕ) :
    iteratedDeriv j (fun x : ℝ => (Complex.I * (x : ℂ)) ^ m) 0 =
      if j = m then Complex.I ^ m * (Nat.factorial m : ℂ) else 0 := by
  rw [iteratedDeriv_complex_mul_pow j m Complex.I 0]
  by_cases hjm : j = m
  · subst hjm
    simp [Nat.descFactorial_self]
  · rw [ite_eq_right hjm]
    rcases lt_or_gt_of_ne hjm with hlt | hgt
    · have hsub : m - j ≠ 0 := by omega
      simp [zero_pow hsub]
    · have hdesc : Nat.descFactorial m j = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr hgt
      simp [hdesc]

/-- Explicit small-support smooth real-test Fourier pair `(f̂_m, ĝ)` supported in `(-δ, δ)` whose
pair test weight `ϕ_m(u) = f̂_m(u) ĝ(-u)` agrees with `(i u)^m` near `0`. -/
theorem exists_admissible_real_test_jet_isolator {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∃ fHat gHat : ℝ → ℂ,
      IsAdmissibleRealTest δ fHat ∧
      IsAdmissibleRealTest δ gHat ∧
      ∀ j : ℕ, iteratedDeriv j (pairTestWeight fHat gHat) 0 =
        if j = m then Complex.I ^ m * (Nat.factorial m : ℂ) else 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨δ / 4, δ / 2, by linarith, by linarith⟩
  let gHat : ℝ → ℂ := fun u => (b u : ℂ)
  let fHat : ℝ → ℂ := fun u => (Complex.I * (u : ℂ)) ^ m * (b u : ℂ)
  have hb_cd : ContDiff ℝ (⊤ : ℕ∞) gHat :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  have hb_supp : ∀ {u : ℝ}, b u ≠ 0 → u ∈ Set.Ioo (-δ) δ := by
    intro u hbu
    have hmem : u ∈ Function.support b := hbu
    rw [b.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
    have habs := abs_lt.mp hmem
    change -(δ / 2) < u ∧ u < δ / 2 at habs
    exact ⟨by linarith, by linarith⟩
  have hg_adm : IsAdmissibleRealTest δ gHat := by
    refine ⟨fun u => ?_, hb_cd, fun u hu => ?_⟩
    · dsimp [gHat]
      rw [b.neg u, Complex.conj_ofReal]
    · apply hb_supp
      intro h0
      exact hu (by simp [gHat, h0])
  have hf_adm : IsAdmissibleRealTest δ fHat := by
    refine ⟨fun u => ?_, ?_, fun u hu => ?_⟩
    · dsimp [fHat]
      rw [map_mul, map_pow, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal,
        b.neg u]
      push_cast
      have hneg : -Complex.I * (u : ℂ) = Complex.I * (-(u : ℂ)) := by ring
      rw [hneg]
    · exact ((contDiff_const.mul Complex.ofRealCLM.contDiff).pow m).mul hb_cd
    · apply hb_supp
      intro h0
      exact hu (by simp [fHat, h0])
  refine ⟨fHat, gHat, hf_adm, hg_adm, fun j => ?_⟩
  have hev : pairTestWeight fHat gHat =ᶠ[𝓝 (0 : ℝ)]
      (fun u : ℝ => (Complex.I * (u : ℂ)) ^ m) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by linarith : 0 < δ / 4)] with u hu
    have hcb : u ∈ Metric.closedBall (0 : ℝ) (δ / 4) := Metric.ball_subset_closedBall hu
    have hb1 : b u = 1 := b.one_of_mem_closedBall hcb
    have hbn1 : b (-u) = 1 := by rw [b.neg u, hb1]
    simp [pairTestWeight, fHat, gHat, hb1, hbn1]
  rw [(hev.iteratedDeriv j).eq_of_nhds, iteratedDeriv_I_mul_pow_zero]

/-- Equality of Ye's `(7.21)` asymptotic secondary pair-correlation functional across admissible
smooth real tests supported in `(-δ, δ)` (for any fixed `δ > 0`) extracts equality of every
`Re(C_{2k})` and every `Im(C_{2k+1})`. -/
theorem extract_secondary_constants_from_yeFunctional
    {c₁ c₂ : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (heq : ∀ (fHat gHat : ℝ → ℂ) (J : ℕ),
      IsAdmissibleRealTest δ fHat → IsAdmissibleRealTest δ gHat →
        yeSecondaryFunctional c₁ fHat gHat J = yeSecondaryFunctional c₂ fHat gHat J) :
    (∀ k : ℕ, (c₁ (2 * k)).re = (c₂ (2 * k)).re) ∧
    (∀ k : ℕ, (c₁ (2 * k + 1)).im = (c₂ (2 * k + 1)).im) := by
  have eval_at : ∀ (c : ℕ → ℂ) (m : ℕ) (fHat gHat : ℝ → ℂ),
      (∀ j : ℕ, iteratedDeriv j (pairTestWeight fHat gHat) 0 =
        if j = m then Complex.I ^ m * (Nat.factorial m : ℂ) else 0) →
      yeSecondaryFunctional c fHat gHat m =
        2 * ((-1 : ℂ) ^ m * c m * (Complex.I ^ m * (Nat.factorial m : ℂ))).re := by
    intro c m fHat gHat hjet
    unfold yeSecondaryFunctional
    rw [Finset.sum_eq_single m]
    · unfold yeSecondaryTerm
      rw [hjet m, ite_eq_left rfl]
    · intro j _ hjm
      unfold yeSecondaryTerm
      rw [hjet j, ite_eq_right hjm]
      simp
    · intro hm
      exact False.elim (hm (Finset.mem_range.mpr (Nat.lt_succ_self m)))
  refine ⟨fun k => ?_, fun k => ?_⟩
  · obtain ⟨fHat, gHat, hf, hg, hjet⟩ := exists_admissible_real_test_jet_isolator hδ (2 * k)
    have hval := heq fHat gHat (2 * k) hf hg
    rw [eval_at c₁ (2 * k) fHat gHat hjet, eval_at c₂ (2 * k) fHat gHat hjet] at hval
    have hpow1 : (-1 : ℂ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    have hpowI : Complex.I ^ (2 * k) = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by
      rw [pow_mul, Complex.I_sq]
      push_cast
      rfl
    have hre : ∀ z : ℂ, ((-1 : ℂ) ^ (2 * k) * z *
        (Complex.I ^ (2 * k) * (Nat.factorial (2 * k) : ℂ))).re =
        ((-1 : ℝ) ^ k * (Nat.factorial (2 * k) : ℝ)) * z.re := by
      intro z
      rw [hpow1, one_mul, hpowI]
      have hreal : (((-1 : ℝ) ^ k : ℝ) : ℂ) * (Nat.factorial (2 * k) : ℂ) =
          (((-1 : ℝ) ^ k * (Nat.factorial (2 * k) : ℝ) : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hreal, mul_comm z _, Complex.re_ofReal_mul]
    rw [hre (c₁ (2 * k)), hre (c₂ (2 * k))] at hval
    have hfac_ne : (2 : ℝ) * ((-1 : ℝ) ^ k * (Nat.factorial (2 * k) : ℝ)) ≠ 0 := by
      refine mul_ne_zero two_ne_zero (mul_ne_zero (pow_ne_zero k (by norm_num)) ?_)
      exact_mod_cast Nat.factorial_ne_zero (2 * k)
    have hmul : ((2 : ℝ) * ((-1 : ℝ) ^ k * (Nat.factorial (2 * k) : ℝ))) * (c₁ (2 * k)).re =
        ((2 : ℝ) * ((-1 : ℝ) ^ k * (Nat.factorial (2 * k) : ℝ))) * (c₂ (2 * k)).re := by
      linarith
    exact mul_left_cancel₀ hfac_ne hmul
  · obtain ⟨fHat, gHat, hf, hg, hjet⟩ := exists_admissible_real_test_jet_isolator hδ (2 * k + 1)
    have hval := heq fHat gHat (2 * k + 1) hf hg
    rw [eval_at c₁ (2 * k + 1) fHat gHat hjet, eval_at c₂ (2 * k + 1) fHat gHat hjet] at hval
    have hpow1 : (-1 : ℂ) ^ (2 * k + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    have hpowI : Complex.I ^ (2 * k + 1) = (((-1 : ℝ) ^ k : ℝ) : ℂ) * Complex.I := by
      rw [pow_add, pow_mul, Complex.I_sq, pow_one]
      push_cast
      rfl
    have hre : ∀ z : ℂ, ((-1 : ℂ) ^ (2 * k + 1) * z *
        (Complex.I ^ (2 * k + 1) * (Nat.factorial (2 * k + 1) : ℂ))).re =
        ((-1 : ℝ) ^ k * (Nat.factorial (2 * k + 1) : ℝ)) * z.im := by
      intro z
      rw [hpow1, hpowI]
      have hreal : (-1 : ℂ) * z *
          (((((-1 : ℝ) ^ k : ℝ) : ℂ) * Complex.I) * (Nat.factorial (2 * k + 1) : ℂ)) =
          (((-1 : ℝ) ^ k * (Nat.factorial (2 * k + 1) : ℝ) : ℝ) : ℂ) * (-Complex.I * z) := by
        push_cast
        ring
      rw [hreal, Complex.re_ofReal_mul]
      have him : (-Complex.I * z).re = z.im := by
        simp [Complex.mul_re]
      rw [him]
    rw [hre (c₁ (2 * k + 1)), hre (c₂ (2 * k + 1))] at hval
    have hfac_ne : (2 : ℝ) * ((-1 : ℝ) ^ k * (Nat.factorial (2 * k + 1) : ℝ)) ≠ 0 := by
      refine mul_ne_zero two_ne_zero (mul_ne_zero (pow_ne_zero k (by norm_num)) ?_)
      exact_mod_cast Nat.factorial_ne_zero (2 * k + 1)
    have hmul : ((2 : ℝ) * ((-1 : ℝ) ^ k * (Nat.factorial (2 * k + 1) : ℝ))) *
          (c₁ (2 * k + 1)).im =
        ((2 : ℝ) * ((-1 : ℝ) ^ k * (Nat.factorial (2 * k + 1) : ℝ))) *
          (c₂ (2 * k + 1)).im := by
      linarith
    exact mul_left_cancel₀ hfac_ne hmul

/-! ## 3. Unconditional global Hecke character probe families via Class Field Theory -/

theorem exists_global_hecke_character_probe_family_proof
    (F : IntermediateField ℚ ℂ) [NumberField F] (v : FinPlace F) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ (ζ : ℂ) (ψ : Fin ℓ → CFT.Hecke F),
      IsPrimitiveRoot ζ ℓ ∧
      ∀ a : Fin ℓ, (ψ a).Unramified v ∧ ((ψ a).euler v : ℂ) = ζ ^ (a : ℕ) := by
  have : NeZero ℓ := ⟨by omega⟩
  have hz_prim : IsPrimitiveRoot (tateRoot ℓ) ℓ := isPrimitiveRoot_tateRoot ℓ
  have hz_fin : IsOfFinOrder (tateRoot ℓ) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨ℓ, by omega, tateRoot_pow ℓ⟩
  obtain ⟨χ, hχv, _⟩ := CFT.exists_atPrime v (tateRoot ℓ) hz_fin
  have hfull : CFT.Full := ExtendedRiemannHypothesis.classFieldTheory
  have : CFT.Reciprocity := hfull.toReciprocity
  obtain ⟨ψ₁, hmatch⟩ := (CFT.Reciprocity.atField F).exists_match χ
  have hχ_unram : χ.IsUnramified v := by
    by_contra hnot
    rw [CFT.Char.atPrime, ite_eq_right hnot] at hχv
    exact tateRoot_ne_zero ℓ hχv.symm
  have hψ₁_unram : ψ₁.Unramified v := (hmatch.isUnramified_iff v).mp hχ_unram
  have hψ₁_euler : ψ₁.euler v = tateRoot ℓ := (hmatch.euler_eq_atPrime v).trans hχv
  refine ⟨(tateRoot ℓ : ℂ), fun a => ψ₁ ^ (a : ℕ),
    by simpa using hz_prim.map_of_injective (f := qbar.val.toRingHom) Subtype.val_injective,
    fun a => ?_⟩
  have ha_unram : (ψ₁ ^ (a : ℕ)).Unramified v := by
    intro x hx
    rw [CFT.Hecke.component_pow, CFT.Char.pow_apply, hψ₁_unram x hx, one_pow]
  refine ⟨ha_unram, ?_⟩
  rw [ha_unram.euler_eq, CFT.Hecke.component_pow, CFT.Char.pow_apply,
    ← hψ₁_unram.euler_eq, hψ₁_euler]
  push_cast
  rfl

end TruthMines.FunctorialityProbeInjectivity
