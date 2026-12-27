module

public import TruthMines.Results.HeckeTwistDensity.ReflectionGrowth
public import TruthMines.Results.HybridDensity.Detector
public import TruthMines.Results.HybridDensity.Lengths
public import TruthMines.Results.HybridDensity.Smoothing
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Family-Uniform Fixed-Margin Halász Zero-Density Estimate Over Number Fields

This module proves the family-uniform fixed-margin (`σ₀ ≤ σ ≤ 1`, `σ₀ > 3 / 4`)
zero-density estimate for `SampleNF F S T σ` with a threshold `T₀_far` depending
only on `(K, d, A_cond, A_bad, δ_arch, A_prime, σ₀, ε)` (never on `F`):

1. **Ideal divisor subpower bound & convolution energy (`ideal_energy_bound`)**:
   Bounds `(Finset.antidiagonal I).card ≤ C_div(K, δ) * (idealNorm I)^(δ / 2)`
   by separating the finite set `placesUpTo K M_cut` from large-norm places, and
   deduces a family-uniform `L²(N(I)^{-(1 + δ)})` bound for both `aCoeff F` and
   `remainderIdeal F X`.
2. **Ideal mollifier (`mollNF`) and detector identity (`detector_identity_nf`)**:
   Truncates `bCoeff F` on `{I : IdealFactor K | N(I) ≤ X}` with family-uniform
   right-half-plane bound `‖mollNF b χ X s‖ ≤ C_moll * X ^ 2`.
3. **Number-field Gram & simultaneous band criterion (`gram_bound_nf`,
   `band_criterion_nf`)**: Applies `HybridDensity.gram_firstMoment` directly on
   `idealsUpTo K ⌈Y⌉₊` and discharges character pair correlations via
   `HeckeCorrelation.hecke_band_bound`.
4. **Vertically-scaled reflection absorption & family-uniform fixed-margin
   threshold (`fixed_margin_density_nf`)**: Sets `V := (1 + |v|) ^ [K : ℚ]` so
   `HybridDensity.Margins` exponent contractions apply verbatim.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.HeckeTwistDensity

open Complex Finset Filter NumberField
open scoped ComplexConjugate Classical Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Results.HybridDensity

/-! ## Section 1: Universal Riesz smoothing order and ideal divisor subpower bound -/

section IdealDivisorAndEnergy

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

/-- Riesz smoothing order sufficient for all vertical contour shifts over `K` at degree `d`. -/
noncomputable def kRiesz (K : Type*) [Field K] [NumberField K] (d : ℕ) : ℕ :=
  max (max 6 (3 * d * Module.finrank ℚ K + 5)) (heckeStripDeg K + 5)

lemma six_le_kRiesz (K : Type*) [Field K] [NumberField K] (d : ℕ) :
    6 ≤ kRiesz K d :=
  le_trans (le_max_left _ _) (le_max_left _ _)

lemma smooth_le_kRiesz (K : Type*) [Field K] [NumberField K] (d : ℕ) :
    3 * d * Module.finrank ℚ K + 5 ≤ kRiesz K d :=
  le_trans (le_max_right _ _) (le_max_left _ _)

lemma strip_le_kRiesz (K : Type*) [Field K] [NumberField K] (d : ℕ) :
    heckeStripDeg K + 5 ≤ kRiesz K d :=
  le_max_right _ _

/-- Exact divisor count `|(Finset.antidiagonal I)| = ∏_{v ∈ supp I} (I v + 1)`. -/
lemma card_antidiagonal_idealFactor (I : IdealFactor K) :
    ((Finset.antidiagonal I).card : ℝ) = I.prod (fun _ k => (k + 1 : ℝ)) := by
  classical
  induction I using Finsupp.induction with
  | zero =>
    have h0 : Finset.antidiagonal (0 : IdealFactor K) = {(0, 0)} := by
      ext ⟨p, q⟩
      simp only [Finset.mem_antidiagonal, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro h
        refine ⟨?_, ?_⟩ <;>
        · ext v
          have hv := congrArg (fun J : IdealFactor K => J v) h
          change p v + q v = 0 at hv
          change _ = 0
          omega
      · rintro ⟨rfl, rfl⟩; simp
    simp [h0]
  | single_add a k s ha hk ih =>
    rw [prod_single_add_of_notMem (fun _ => by simp) ha k, ← ih]
    let S_prod := (Finset.range (k + 1)) ×ˢ (Finset.antidiagonal s)
    let φ : ℕ × (IdealFactor K × IdealFactor K) → IdealFactor K × IdealFactor K :=
      fun x => (Finsupp.single a x.1 + x.2.1, Finsupp.single a (k - x.1) + x.2.2)
    have hsa : s a = 0 := Finsupp.notMem_support_iff.mp ha
    have hq_not {q₁ q₂ : IdealFactor K} (hq : (q₁, q₂) ∈ Finset.antidiagonal s) :
        a ∉ q₁.support ∧ a ∉ q₂.support := by
      have hsum : q₁ a + q₂ a = 0 := by
        have := congrArg (fun J : IdealFactor K => J a) (Finset.mem_antidiagonal.mp hq)
        simpa [hsa] using this
      exact ⟨Finsupp.notMem_support_iff.mpr (by omega),
        Finsupp.notMem_support_iff.mpr (by omega)⟩
    have hinj : Set.InjOn φ (↑S_prod : Set _) := by
      rintro ⟨j, q₁, q₂⟩ h₁ ⟨j', q₁', q₂'⟩ h₂ heq
      obtain ⟨_, hq⟩ := Finset.mem_product.mp h₁
      obtain ⟨_, hq'⟩ := Finset.mem_product.mp h₂
      have hqa1 : q₁ a = 0 := Finsupp.notMem_support_iff.mp (hq_not hq).1
      have hqa1' : q₁' a = 0 := Finsupp.notMem_support_iff.mp (hq_not hq').1
      have heq1 : Finsupp.single a j + q₁ = Finsupp.single a j' + q₁' := congrArg Prod.fst heq
      have heq2 : Finsupp.single a (k - j) + q₂ = Finsupp.single a (k - j') + q₂' :=
        congrArg Prod.snd heq
      have hj_eq : j = j' := by
        have hval := congrArg (fun J : IdealFactor K => J a) heq1
        simpa [hqa1, hqa1'] using hval
      subst hj_eq
      exact Prod.ext rfl (Prod.ext (add_left_cancel heq1) (add_left_cancel heq2))
    have himg : S_prod.image φ = Finset.antidiagonal (Finsupp.single a k + s) := by
      ext ⟨p₁, p₂⟩
      simp only [Finset.mem_image, Finset.mem_antidiagonal, S_prod, Finset.mem_product,
        Finset.mem_range, Prod.exists, φ, Prod.mk.injEq]
      constructor
      · rintro ⟨j, q₁, q₂, ⟨hjk, hqs⟩, rfl, rfl⟩
        have hjk_le : j ≤ k := Nat.lt_succ_iff.mp hjk
        calc
          (Finsupp.single a j + q₁) + (Finsupp.single a (k - j) + q₂)
            = (Finsupp.single a j + Finsupp.single a (k - j)) + (q₁ + q₂) := by abel
          _ = Finsupp.single a k + s := by
              rw [← Finsupp.single_add, Nat.add_sub_of_le hjk_le, hqs]
      · intro hp
        let j : ℕ := p₁ a
        let q₁ : IdealFactor K := p₁.erase a
        let q₂ : IdealFactor K := p₂.erase a
        have hpa : p₁ a + p₂ a = k := by
          have := congrArg (fun J : IdealFactor K => J a) hp
          simpa [hsa] using this
        have hj_lt : j < k + 1 := by dsimp [j]; omega
        have hp2a : p₂ a = k - j := by dsimp [j]; omega
        have hq_sum : q₁ + q₂ = s := by
          ext w
          simp only [q₁, q₂, Finsupp.add_apply]
          by_cases hwa : w = a
          · subst hwa; simp [hsa]
          · rw [Finsupp.erase_ne hwa, Finsupp.erase_ne hwa]
            have hw := congrArg (fun J : IdealFactor K => J w) hp
            simpa [Finsupp.single_apply, Ne.symm hwa] using hw
        refine ⟨j, q₁, q₂, ⟨hj_lt, hq_sum⟩, Finsupp.single_add_erase a p₁, ?_⟩
        rw [← hp2a]; exact Finsupp.single_add_erase a p₂
    rw [← himg, Finset.card_image_of_injOn hinj]
    dsimp [S_prod]
    rw [Finset.card_product, Finset.card_range]
    push_cast
    ring

/-- Subpower divisor bound `|(antidiagonal I)| ≤ C_div(K, δ) * N(I)^η` for `η > 0`. -/
theorem antidiagonal_card_le_rpow {η : ℝ} (hη : 0 < η) :
    ∃ C_div : ℝ, 1 ≤ C_div ∧
      ∀ I : IdealFactor K,
        ((Finset.antidiagonal I).card : ℝ) ≤ C_div * (idealNorm I : ℝ) ^ η := by
  let M_cut : ℕ := ⌈(2 : ℝ) ^ (1 / η)⌉₊
  let P_small : Finset (FinPlace K) := placesUpTo K M_cut
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c₀ : ℝ := η * Real.log 2
  have hc₀ : 0 < c₀ := mul_pos hη hlog2
  let C_fac : ℝ := (1 + c₀) / c₀
  have hC_fac1 : 1 ≤ C_fac := by
    dsimp [C_fac]
    rw [one_le_div hc₀]
    linarith
  let C_div : ℝ := C_fac ^ P_small.card
  refine ⟨C_div, one_le_pow₀ hC_fac1, fun I => ?_⟩
  rw [card_antidiagonal_idealFactor]
  unfold idealNorm Finsupp.prod
  rw [Nat.cast_prod]
  simp_rw [Nat.cast_pow]
  rw [← Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
  have hloc (v : FinPlace K) (hv : v ∈ I.support) :
      ((I v : ℝ) + 1) ≤
        (if v ∈ P_small then C_fac else 1) * (((v.asIdeal.absNorm : ℝ) ^ (I v)) ^ η) := by
    have hk1 : 1 ≤ I v := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
    have hv_ge2 : (2 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
    by_cases hvs : v ∈ P_small
    · rw [ite_eq_left hvs]
      have hexp : 1 + c₀ * (I v : ℝ) ≤ Real.exp (c₀ * (I v : ℝ)) := by
        linarith [Real.add_one_le_exp (c₀ * (I v : ℝ))]
      have hexp_eq : Real.exp (c₀ * (I v : ℝ)) = ((2 : ℝ) ^ (I v)) ^ η := by
        dsimp [c₀]
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
          Real.rpow_def_of_pos zero_lt_two]
        congr 1; ring
      have h2_le : ((2 : ℝ) ^ (I v)) ^ η ≤ (((v.asIdeal.absNorm : ℝ) ^ (I v)) ^ η) :=
        Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ zero_le_two hv_ge2 _) hη.le
      have hlin : c₀ * ((I v : ℝ) + 1) ≤ (1 + c₀) * (1 + c₀ * (I v : ℝ)) := by
        have hnn : 0 ≤ c₀ ^ 2 * (I v : ℝ) := by positivity
        linarith [show (1 + c₀) * (1 + c₀ * (I v : ℝ)) - c₀ * ((I v : ℝ) + 1) =
          1 + c₀ ^ 2 * (I v : ℝ) by ring]
      rw [show C_fac * (((v.asIdeal.absNorm : ℝ) ^ (I v)) ^ η) =
            ((1 + c₀) * (((v.asIdeal.absNorm : ℝ) ^ (I v)) ^ η)) / c₀ by
          dsimp [C_fac]; ring,
        le_div_iff₀ hc₀, mul_comm _ c₀]
      calc
        c₀ * ((I v : ℝ) + 1)
          ≤ (1 + c₀) * (1 + c₀ * (I v : ℝ)) := hlin
        _ ≤ (1 + c₀) * Real.exp (c₀ * (I v : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (1 + c₀) * (((2 : ℝ) ^ (I v)) ^ η) := by rw [hexp_eq]
        _ ≤ (1 + c₀) * (((v.asIdeal.absNorm : ℝ) ^ (I v)) ^ η) :=
            mul_le_mul_of_nonneg_left h2_le (by positivity)
    · rw [ite_eq_right hvs, one_mul]
      have hgt : M_cut < v.asIdeal.absNorm := by
        by_contra! hle
        exact hvs (mem_placesUpTo_of_absNorm_le hle)
      have hge_cut : (2 : ℝ) ^ (1 / η) ≤ (v.asIdeal.absNorm : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hgt.le)
      have h2_le_nv : (2 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) ^ η := by
        calc
          (2 : ℝ) = ((2 : ℝ) ^ (1 / η)) ^ η := by
            rw [← Real.rpow_mul zero_le_two, one_div_mul_cancel hη.ne', Real.rpow_one]
          _ ≤ (v.asIdeal.absNorm : ℝ) ^ η :=
            Real.rpow_le_rpow (by positivity) hge_cut hη.le
      have hk_le_2k : ((I v : ℝ) + 1) ≤ (2 : ℝ) ^ (I v) := by
        have hnat : I v + 1 ≤ 2 ^ (I v) := by
          clear * -
          induction (I v) with
          | zero => simp
          | succ n ihn => rw [pow_succ]; omega
        exact_mod_cast hnat
      calc
        ((I v : ℝ) + 1) ≤ (2 : ℝ) ^ (I v) := hk_le_2k
        _ ≤ ((v.asIdeal.absNorm : ℝ) ^ η) ^ (I v) :=
            pow_le_pow_left₀ zero_le_two h2_le_nv _
        _ = (((v.asIdeal.absNorm : ℝ) ^ (I v)) ^ η) := by
            rw [← Real.rpow_mul_natCast (by positivity), mul_comm η,
              Real.rpow_mul (by positivity), Real.rpow_natCast]
  calc
    (∏ v ∈ I.support, ((I v : ℝ) + 1))
      ≤ ∏ v ∈ I.support,
          ((if v ∈ P_small then C_fac else 1) * (((v.asIdeal.absNorm : ℝ) ^ (I v)) ^ η)) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) hloc
    _ = (∏ v ∈ I.support, if v ∈ P_small then C_fac else 1) *
          (∏ v ∈ I.support, (((v.asIdeal.absNorm : ℝ) ^ (I v)) ^ η)) :=
        Finset.prod_mul_distrib
    _ ≤ C_div * (∏ v ∈ I.support, (((v.asIdeal.absNorm : ℝ) ^ (I v)) ^ η)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => by positivity)
        have hsub : (∏ v ∈ I.support, if v ∈ P_small then C_fac else 1) ≤
            ∏ v ∈ P_small, C_fac := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one,
            Finset.prod_const, Finset.prod_const]
          exact pow_le_pow_right₀ hC_fac1
            (Finset.card_le_card fun v hv => (Finset.mem_filter.mp hv).2)
        simpa [C_div] using hsub

/-- Truncation of an ideal coefficient sequence to `{I : IdealFactor K | N(I) ≤ X}`. -/
noncomputable def truncIdeal (g : IdealFactor K → ℂ) (X : ℝ) (I : IdealFactor K) : ℂ :=
  if (idealNorm I : ℝ) ≤ X then g I else 0

/-- Remainder `(aCoeff F ★ truncIdeal (bCoeff F) X)` away from `I = 0`. -/
noncomputable def remainderIdeal (F : Family K d) (X : ℝ) (I : IdealFactor K) : ℂ :=
  if I = 0 then 0 else idealConv (aCoeff F) (truncIdeal (bCoeff F) X) I

lemma trunc_idealConv_small (F : Family K d) {X : ℝ} {I : IdealFactor K}
    (hI : (idealNorm I : ℝ) ≤ X) :
    idealConv (aCoeff F) (truncIdeal (bCoeff F) X) I = if I = 0 then 1 else 0 := by
  have hcomm : idealConv (aCoeff F) (bCoeff F) I = idealConv (bCoeff F) (aCoeff F) I := by
    unfold idealConv
    refine Finset.sum_equiv (Equiv.prodComm _ _) (fun p => ?_) (fun p _ => mul_comm _ _)
    simp [Finset.mem_antidiagonal, add_comm]
  rw [← idealConv_bCoeff_aCoeff F I, ← hcomm]
  unfold idealConv
  refine Finset.sum_congr rfl fun p hp => ?_
  have hle : (idealNorm p.2 : ℝ) ≤ X := by
    have hmul : idealNorm p.1 * idealNorm p.2 = idealNorm I := by
      rw [← idealNorm_add, Finset.mem_antidiagonal.mp hp]
    have hp2_le : idealNorm p.2 ≤ idealNorm I := by
      rw [← hmul]
      exact Nat.le_mul_of_pos_left _ (idealNorm_pos p.1)
    exact (show (idealNorm p.2 : ℝ) ≤ (idealNorm I : ℝ) by exact_mod_cast hp2_le).trans hI
  simp [truncIdeal, hle]

lemma remainderIdeal_small (F : Family K d) {X : ℝ} {I : IdealFactor K}
    (hI : (idealNorm I : ℝ) ≤ X) : remainderIdeal F X I = 0 := by
  unfold remainderIdeal
  by_cases h0 : I = 0
  · simp [h0]
  · simp [h0, trunc_idealConv_small F hI]

lemma remainderIdeal_eq_zero_of_not_disjoint (F : Family K d) (X : ℝ)
    {I : IdealFactor K} (h : ¬ Disjoint I.support F.badPlaces) :
    remainderIdeal F X I = 0 := by
  unfold remainderIdeal
  by_cases h0 : I = 0
  · simp [h0]
  rw [ite_eq_right h0]
  obtain ⟨v, hvI, hvB⟩ := Finset.not_disjoint_iff.mp h
  have hk0 : I v ≠ 0 := Finsupp.mem_support_iff.mp hvI
  unfold idealConv
  refine Finset.sum_eq_zero fun p hp => ?_
  have hsum : p.1 v + p.2 v = I v := by
    have := congrArg (fun J : IdealFactor K => J v) (Finset.mem_antidiagonal.mp hp)
    simpa using this
  by_cases hp1 : p.1 v = 0
  · have hp2 : p.2 v ≠ 0 := by omega
    have hnd2 : ¬ Disjoint p.2.support F.badPlaces :=
      Finset.not_disjoint_iff.mpr ⟨v, Finsupp.mem_support_iff.mpr hp2, hvB⟩
    simp [truncIdeal, bCoeff_eq_zero_of_not_disjoint F hnd2]
  · have hnd1 : ¬ Disjoint p.1.support F.badPlaces :=
      Finset.not_disjoint_iff.mpr ⟨v, Finsupp.mem_support_iff.mpr hp1, hvB⟩
    simp [aCoeff_eq_zero_of_not_disjoint F hnd1]

/-- **Family-uniform `L²(N(I)^{-(1 + δ)})` energy bound** for both `aCoeff F`
and `remainderIdeal F X`. -/
theorem ideal_energy_bound {A_prime δ : ℝ} (hAp : 1 ≤ A_prime) (hδ : 0 < δ) :
    ∃ E_id : ℝ, 1 ≤ E_id ∧
      ∀ (F : Family K d), F.PrimePowerBound A_prime →
        (∀ N : ℕ,
          (∑ I ∈ idealsUpTo K N, ‖aCoeff F I‖ ^ 2 / (idealNorm I : ℝ) ^ (1 + δ)) ≤ E_id) ∧
        (∀ (X : ℝ) (N : ℕ),
          (∑ I ∈ idealsUpTo K N,
            ‖remainderIdeal F X I‖ ^ 2 / (idealNorm I : ℝ) ^ (1 + δ)) ≤ E_id) := by
  obtain ⟨C_sum1, hCs1, hfam1⟩ := summable_family_coeffs (K := K) (d := d) hAp hδ
  obtain ⟨C_sum2, hCs2, hfam2⟩ := summable_family_coeffs (K := K) (d := d) hAp (half_pos hδ)
  obtain ⟨C_div, hCdiv1, hdiv⟩ := antidiagonal_card_le_rpow (K := K) (half_pos hδ)
  let E_id : ℝ := max C_sum1 (C_div * C_sum2 ^ 2)
  have hE1 : 1 ≤ E_id := hCs1.trans (le_max_left _ _)
  refine ⟨E_id, hE1, fun F hFP => ⟨?_, ?_⟩⟩
  · intro N
    have h1 := (hfam1 F hFP).1
    exact (h1.1.sum_le_tsum (idealsUpTo K N) fun _ _ => by positivity).trans
      (h1.2.trans (le_max_left _ _))
  · intro X N
    have ha2 := (hfam2 F hFP).1
    have hb2 := (hfam2 F hFP).2.1
    -- Pointwise Cauchy–Schwarz + divisor bound at each `I ∈ idealsUpTo K N`
    have hpt (I : IdealFactor K) :
        ‖remainderIdeal F X I‖ ^ 2 / (idealNorm I : ℝ) ^ (1 + δ) ≤
          C_div * ∑ p ∈ Finset.antidiagonal I,
            (‖aCoeff F p.1‖ ^ 2 / (idealNorm p.1 : ℝ) ^ (1 + δ / 2)) *
              (‖bCoeff F p.2‖ ^ 2 / (idealNorm p.2 : ℝ) ^ (1 + δ / 2)) := by
      unfold remainderIdeal
      by_cases hI0 : I = 0
      · simp only [ite_eq_left hI0, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div]
        exact mul_nonneg (by linarith)
          (Finset.sum_nonneg fun _ _ => by positivity)
      rw [ite_eq_right hI0]
      unfold idealConv
      let S_a := Finset.antidiagonal I
      let term_n (p : IdealFactor K × IdealFactor K) : ℝ :=
        ‖aCoeff F p.1‖ * ‖bCoeff F p.2‖
      have hnorm_le : ‖∑ p ∈ S_a, aCoeff F p.1 * truncIdeal (bCoeff F) X p.2‖ ≤
          ∑ p ∈ S_a, term_n p := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        unfold truncIdeal
        split_ifs <;> simp
      have hcs : (∑ p ∈ S_a, term_n p) ^ 2 ≤
          (S_a.card : ℝ) * ∑ p ∈ S_a, (term_n p) ^ 2 := by
        have hdiff : 0 ≤ ∑ p₁ ∈ S_a, ∑ p₂ ∈ S_a, (term_n p₁ - term_n p₂) ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hexp : (∑ p₁ ∈ S_a, ∑ p₂ ∈ S_a, (term_n p₁ - term_n p₂) ^ 2) =
            2 * (S_a.card : ℝ) * (∑ p ∈ S_a, (term_n p) ^ 2) -
              2 * (∑ p ∈ S_a, term_n p) ^ 2 := by
          simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          have ha : (∑ p₁ ∈ S_a, ∑ _p₂ ∈ S_a, term_n p₁ ^ 2) =
              (S_a.card : ℝ) * ∑ p ∈ S_a, term_n p ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
          have hb : (∑ _p₁ ∈ S_a, ∑ p₂ ∈ S_a, term_n p₂ ^ 2) =
              (S_a.card : ℝ) * ∑ p ∈ S_a, term_n p ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
          have hc : (∑ p₁ ∈ S_a, ∑ p₂ ∈ S_a, 2 * term_n p₁ * term_n p₂) =
              2 * (∑ p ∈ S_a, term_n p) ^ 2 := by
            have h1 : ∀ p₁, (∑ p₂ ∈ S_a, 2 * term_n p₁ * term_n p₂) =
                (2 * term_n p₁) * (∑ p₂ ∈ S_a, term_n p₂) :=
              fun _ => (Finset.mul_sum _ _ _).symm
            simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
            ring
          rw [ha, hb, hc]; ring
        linarith
      have hsq_le := (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans
        (hcs.trans (mul_le_mul_of_nonneg_right (hdiv I)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
      have hNI_pos : (0 : ℝ) < (idealNorm I : ℝ) := by exact_mod_cast idealNorm_pos I
      refine (div_le_div_of_nonneg_right hsq_le (by positivity)).trans (le_of_eq ?_)
      have hsplit_pow : (idealNorm I : ℝ) ^ (1 + δ) =
          (idealNorm I : ℝ) ^ (δ / 2) * (idealNorm I : ℝ) ^ (1 + δ / 2) := by
        rw [← Real.rpow_add hNI_pos]
        congr 1; ring
      rw [hsplit_pow]
      have hpos1 : 0 < (idealNorm I : ℝ) ^ (δ / 2) := Real.rpow_pos_of_pos hNI_pos _
      have hcancel :
          C_div * (idealNorm I : ℝ) ^ (δ / 2) * (∑ p ∈ S_a, term_n p ^ 2) /
            ((idealNorm I : ℝ) ^ (δ / 2) * (idealNorm I : ℝ) ^ (1 + δ / 2)) =
          C_div * ((∑ p ∈ S_a, term_n p ^ 2) / (idealNorm I : ℝ) ^ (1 + δ / 2)) := by
        field_simp [hpos1.ne']
      rw [hcancel, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun p hp => ?_
      have hmul_norm : (idealNorm I : ℝ) = (idealNorm p.1 : ℝ) * (idealNorm p.2 : ℝ) := by
        rw [← Nat.cast_mul, ← idealNorm_add, Finset.mem_antidiagonal.mp hp]
      rw [hmul_norm, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      dsimp [term_n]
      ring
    -- Embed `⋃_{I ∈ idealsUpTo K N} antidiagonal I ⊆ idealsUpTo K N ×ˢ idealsUpTo K N`
    let B_prod := (idealsUpTo K N) ×ˢ (idealsUpTo K N)
    have hmaps : ∀ p ∈ B_prod, p.1 + p.2 ∈ idealsUpTo K (N * N) := by
      intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      rw [mem_idealsUpTo, idealNorm_add]
      exact Nat.mul_le_mul (mem_idealsUpTo.mp h1) (mem_idealsUpTo.mp h2)
    have hsum_box :
        (∑ I ∈ idealsUpTo K N, ∑ p ∈ Finset.antidiagonal I,
          (‖aCoeff F p.1‖ ^ 2 / (idealNorm p.1 : ℝ) ^ (1 + δ / 2)) *
            (‖bCoeff F p.2‖ ^ 2 / (idealNorm p.2 : ℝ) ^ (1 + δ / 2))) ≤
        ∑ p ∈ B_prod,
          (‖aCoeff F p.1‖ ^ 2 / (idealNorm p.1 : ℝ) ^ (1 + δ / 2)) *
            (‖bCoeff F p.2‖ ^ 2 / (idealNorm p.2 : ℝ) ^ (1 + δ / 2)) := by
      let f_pair (p : IdealFactor K × IdealFactor K) : ℝ :=
        (‖aCoeff F p.1‖ ^ 2 / (idealNorm p.1 : ℝ) ^ (1 + δ / 2)) *
          (‖bCoeff F p.2‖ ^ 2 / (idealNorm p.2 : ℝ) ^ (1 + δ / 2))
      let U_ant := (idealsUpTo K N).biUnion Finset.antidiagonal
      have hdisj : (↑(idealsUpTo K N) : Set (IdealFactor K)).PairwiseDisjoint
          Finset.antidiagonal := by
        intro I _ J _ hne
        refine Finset.disjoint_left.mpr fun p hpI hpJ => hne ?_
        rw [← Finset.mem_antidiagonal.mp hpI, Finset.mem_antidiagonal.mp hpJ]
      have hsub_box : U_ant ⊆ B_prod := by
        intro p hp
        obtain ⟨I, hIN, hpI⟩ := Finset.mem_biUnion.mp hp
        have hIN' := mem_idealsUpTo.mp hIN
        have hmul : idealNorm p.1 * idealNorm p.2 = idealNorm I := by
          rw [← idealNorm_add, Finset.mem_antidiagonal.mp hpI]
        refine Finset.mem_product.mpr ⟨mem_idealsUpTo.mpr ?_, mem_idealsUpTo.mpr ?_⟩
        · exact (Nat.le_mul_of_pos_right _ (idealNorm_pos p.2)).trans (hmul.le.trans hIN')
        · exact (Nat.le_mul_of_pos_left _ (idealNorm_pos p.1)).trans (hmul.le.trans hIN')
      change (∑ I ∈ idealsUpTo K N, ∑ p ∈ Finset.antidiagonal I, f_pair p) ≤
        ∑ p ∈ B_prod, f_pair p
      rw [← Finset.sum_biUnion hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_box fun p _ _ => by
        dsimp [f_pair]; positivity
    calc
      (∑ I ∈ idealsUpTo K N, ‖remainderIdeal F X I‖ ^ 2 / (idealNorm I : ℝ) ^ (1 + δ))
        ≤ C_div * ∑ I ∈ idealsUpTo K N, ∑ p ∈ Finset.antidiagonal I,
            (‖aCoeff F p.1‖ ^ 2 / (idealNorm p.1 : ℝ) ^ (1 + δ / 2)) *
              (‖bCoeff F p.2‖ ^ 2 / (idealNorm p.2 : ℝ) ^ (1 + δ / 2)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun I _ => hpt I
      _ ≤ C_div * ∑ p ∈ B_prod,
            (‖aCoeff F p.1‖ ^ 2 / (idealNorm p.1 : ℝ) ^ (1 + δ / 2)) *
              (‖bCoeff F p.2‖ ^ 2 / (idealNorm p.2 : ℝ) ^ (1 + δ / 2)) :=
          mul_le_mul_of_nonneg_left hsum_box (by linarith)
      _ = C_div *
            ((∑ J₁ ∈ idealsUpTo K N, ‖aCoeff F J₁‖ ^ 2 / (idealNorm J₁ : ℝ) ^ (1 + δ / 2)) *
              (∑ J₂ ∈ idealsUpTo K N, ‖bCoeff F J₂‖ ^ 2 / (idealNorm J₂ : ℝ) ^ (1 + δ / 2))) := by
          dsimp [B_prod]
          rw [Finset.sum_product]
          dsimp only
          rw [← Finset.sum_mul_sum]
      _ ≤ C_div * (C_sum2 * C_sum2) := by
          have h1 := (ha2.1.sum_le_tsum (idealsUpTo K N) fun _ _ => by positivity).trans ha2.2
          have h2 := (hb2.1.sum_le_tsum (idealsUpTo K N) fun _ _ => by positivity).trans hb2.2
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => by positivity) (by linarith))
            (by linarith)
      _ ≤ E_id := by
          rw [← sq]
          exact le_max_right _ _

end IdealDivisorAndEnergy

/-! ## Section 2: Ideal mollifier `mollNF` and detector identity -/

section IdealMollifier

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

/-- Finite Dirichlet-series mollifier over `idealsUpTo K ⌊X⌋₊`. -/
noncomputable def mollNF (g : IdealFactor K → ℂ) (χ : CFT.Hecke K)
    (X : ℝ) (s : ℂ) : ℂ :=
  ∑ I ∈ idealsUpTo K ⌊X⌋₊, g I * heckeIdeal χ I * (idealNorm I : ℂ) ^ (-s)

lemma differentiable_mollNF (g : IdealFactor K → ℂ) (χ : CFT.Hecke K) (X : ℝ) :
    Differentiable ℂ (mollNF g χ X) := by
  unfold mollNF
  refine Differentiable.fun_sum fun I _ => ?_
  have hne : (idealNorm I : ℂ) ≠ 0 := by exact_mod_cast (idealNorm_pos I).ne'
  exact (differentiable_id.neg.const_cpow (.inl hne)).const_mul _

lemma series_mollNF (g : IdealFactor K → ℂ) (χ : CFT.Hecke K)
    {X : ℝ} (hX : 0 ≤ X) (s : ℂ) :
    LSeriesHasSum (dirichletGroup (fun I => truncIdeal g X I * heckeIdeal χ I))
      s (mollNF g χ X s) := by
  unfold LSeriesHasSum
  have heq : mollNF g χ X s =
      ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        LSeries.term (dirichletGroup (fun I => truncIdeal g X I * heckeIdeal χ I)) s n := by
    unfold mollNF
    rw [sum_idealsUpTo_eq_sum_norm ⌊X⌋₊]
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn
    have hn0 : n ≠ 0 := by omega
    have hle : (n : ℝ) ≤ X := (Nat.le_floor_iff hX).mp hnX
    rw [LSeries.term_of_ne_zero hn0]
    simp only [dirichletGroup, ite_eq_right hn0, Finset.sum_div]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hIn : idealNorm I = n := mem_idealsOfNorm.mp hI
    simp only [truncIdeal, hIn, hle, ↓reduceIte, Complex.cpow_neg, div_eq_mul_inv]
  rw [heq]
  refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hnot : ¬ (n : ℝ) ≤ X := fun hle =>
    hn (Finset.mem_Icc.mpr ⟨by omega, (Nat.le_floor_iff hX).mpr hle⟩)
  rw [LSeries.term_of_ne_zero hn0]
  simp only [dirichletGroup, ite_eq_right hn0]
  have hz : (∑ I ∈ idealsOfNorm K n, truncIdeal g X I * heckeIdeal χ I) = 0 := by
    refine Finset.sum_eq_zero fun I hI => ?_
    have hIn : (idealNorm I : ℝ) = (n : ℝ) := by exact_mod_cast mem_idealsOfNorm.mp hI
    simp [truncIdeal, hIn, hnot]
  simp [hz]

lemma series_product_L_bad {F : Family K d}
    {A_cond A_bad δ_arch A_prime : ℝ}
    (hf : F.UniformAdmissible A_cond A_bad δ_arch A_prime)
    {χ : CFT.Hecke K} (hχ : χ ∈ F.twists) {X : ℝ} (hX : 0 ≤ X)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum
      (dirichletGroup (fun I =>
        idealConv (aCoeff F) (truncIdeal (bCoeff F) X) I * heckeIdeal χ I))
      s (F.L_bad χ s * mollNF (bCoeff F) χ X s) := by
  have ha := lSeriesHasSum_L_bad hf hχ hs
  have hm := series_mollNF (bCoeff F) χ hX s
  have hconv := ha.convolution hm
  have hid :
      LSeries.convolution
        (dirichletGroup (fun I => aCoeff F I * heckeIdeal χ I))
        (dirichletGroup (fun I => truncIdeal (bCoeff F) X I * heckeIdeal χ I)) =
      dirichletGroup (fun I =>
        idealConv (aCoeff F) (truncIdeal (bCoeff F) X) I * heckeIdeal χ I) := by
    rw [dirichletGroup_idealConv]
    congr 1; funext I
    exact idealConv_mul_hom (heckeIdeal χ) (heckeIdeal_add χ) _ _ I
  rwa [hid] at hconv

lemma norm_mollNF_le {g : IdealFactor K → ℂ} {C_moll : ℝ}
    (hg_sum : Summable (fun I : IdealFactor K => ‖g I‖ / (idealNorm I : ℝ) ^ (1 + (1 : ℝ))))
    (hg_le : (∑' I : IdealFactor K, ‖g I‖ / (idealNorm I : ℝ) ^ (1 + (1 : ℝ))) ≤ C_moll)
    (χ : CFT.Hecke K) {X : ℝ} (hX : 0 ≤ X) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖mollNF g χ X s‖ ≤ C_moll * X ^ 2 := by
  have hfin := (hg_sum.sum_le_tsum (idealsUpTo K ⌊X⌋₊) fun _ _ => by positivity).trans hg_le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hfin (sq_nonneg X))
  unfold mollNF
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ fun I hI => ?_
  have hIX : (idealNorm I : ℝ) ≤ X :=
    (show (idealNorm I : ℝ) ≤ (⌊X⌋₊ : ℝ) by exact_mod_cast mem_idealsUpTo.mp hI).trans
      (Nat.floor_le hX)
  have hI1 : (1 : ℝ) ≤ (idealNorm I : ℝ) := by exact_mod_cast one_le_idealNorm I
  have hI0 : (0 : ℝ) < (idealNorm I : ℝ) := by linarith
  rw [norm_mul, norm_mul, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hI0, Complex.neg_re]
  have hpow1 : (idealNorm I : ℝ) ^ (-s.re) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hI1 (neg_nonpos.mpr hs)
  have h1 : ‖g I‖ * ‖heckeIdeal χ I‖ * (idealNorm I : ℝ) ^ (-s.re) ≤ ‖g I‖ :=
    (mul_le_of_le_one_right (by positivity) hpow1).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_heckeIdeal_le_one χ I))
  refine h1.trans ?_
  rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  calc
    ‖g I‖ = (‖g I‖ / (idealNorm I : ℝ) ^ 2) * (idealNorm I : ℝ) ^ 2 :=
      (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ (‖g I‖ / (idealNorm I : ℝ) ^ 2) * X ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hI0.le hIX 2) (by positivity)

lemma stripPolynomial_mollNF {f : ℂ → ℂ} {m : ℕ} (hf : stripPolynomial f m)
    {g : IdealFactor K → ℂ} {C_moll : ℝ} (hCm : 0 ≤ C_moll)
    (hg_sum : Summable (fun I : IdealFactor K => ‖g I‖ / (idealNorm I : ℝ) ^ (1 + (1 : ℝ))))
    (hg_le : (∑' I : IdealFactor K, ‖g I‖ / (idealNorm I : ℝ) ^ (1 + (1 : ℝ))) ≤ C_moll)
    {X : ℝ} (hX : 0 ≤ X) (χ : CFT.Hecke K) :
    stripPolynomial (fun s => f s * mollNF g χ X s) m := by
  obtain ⟨C, hC, h⟩ := hf
  refine ⟨C * (C_moll * X ^ 2), by positivity, fun w hl hu => ?_⟩
  rw [norm_mul, mul_right_comm C]
  exact mul_le_mul (h w hl hu)
    (norm_mollNF_le hg_sum hg_le χ hX (by linarith : 0 ≤ w.re))
    (norm_nonneg _) (by positivity)

/-- Detector identity isolating `(cutoff k Y 1 : ℂ)` on `IdealFactor K`. -/
lemma detector_identity_nf (F : Family K d) (χ : CFT.Hecke K)
    {k N : ℕ} (hk : 1 ≤ k) {X Y : ℝ} (hX : 1 ≤ X) (hN : 1 ≤ N) (s : ℂ) :
    HybridDensity.poly
      (dirichletGroup (fun I =>
        idealConv (aCoeff F) (truncIdeal (bCoeff F) X) I * heckeIdeal χ I))
      N (cutoff k Y) s =
    (cutoff k Y 1 : ℂ) +
      HybridDensity.poly
        (dirichletGroup (fun I => remainderIdeal F X I * heckeIdeal χ I))
        N (band k X Y) s := by
  rw [poly_dirichletGroup, poly_dirichletGroup]
  have h0_mem : (0 : IdealFactor K) ∈ idealsUpTo K N := by
    rw [mem_idealsUpTo, idealNorm_zero]; exact hN
  have hc1 : (cutoff k Y 1 : ℂ) =
      ∑ I ∈ idealsUpTo K N, if I = 0 then (cutoff k Y 1 : ℂ) else 0 := by
    simp [h0_mem]
  rw [hc1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hI0 : I = 0
  · subst hI0
    have h1X : (idealNorm (0 : IdealFactor K) : ℝ) ≤ X := by
      rw [idealNorm_zero]; exact_mod_cast hX
    simp [trunc_idealConv_small F h1X, remainderIdeal, idealNorm_zero, heckeIdeal]
  · rw [ite_eq_right hI0, zero_add]
    by_cases hle : (idealNorm I : ℝ) ≤ X
    · simp [trunc_idealConv_small F hle, remainderIdeal_small F hle, hI0]
    · have hgt : X < (idealNorm I : ℝ) := not_le.mp hle
      simp [remainderIdeal, hI0, band, cutoff_vanish hk (by linarith : 0 < X) hgt.le]

end IdealMollifier

/-! ## Section 3: Number-field Gram inequality, simultaneous band criterion, and fixed-margin density -/

section FixedMarginHalasz

variable {K : Type} [Field K] [NumberField K] {d : ℕ}

noncomputable def bandSumNF (S : Finset (MarkNF K)) (b : MarkNF K → ℝ) (v : ℝ)
    (c : IdealFactor K → ℂ) (k : ℕ) (X Y : ℝ) : ℝ :=
  ∑ p ∈ S,
    ‖HybridDensity.poly (dirichletGroup (fun I => c I * heckeIdeal p.1 I))
      ⌈Y⌉₊ (band k X Y) (line (b p) (ordinateNF p + v))‖

/-- Number-field Gram first-moment estimate over `idealsUpTo K N`. -/
theorem gram_bound_nf {δ ε A_bad : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hAb : 1 ≤ A_bad)
    {k : ℕ} (hk : heckeStripDeg K + 3 ≤ k) :
    ∃ D_gram : ℝ, 0 < D_gram ∧
      ∀ {ι : Type*} (B_bad : Finset (FinPlace K)),
        (∏ v ∈ B_bad, (v.asIdeal.absNorm : ℝ)) ≤ A_bad →
        ∀ (J : Finset ι) (x : ι → CFT.Hecke K) (t b : ι → ℝ) (T M σ : ℝ),
          2 ≤ T → 3 / 4 + 2 * δ ≤ σ →
          (∀ j ∈ J, conductorNorm (fun u => (x j u : ℂ)) ≤ T) →
          (∀ j ∈ J, |t j| ≤ T) →
          (∀ j ∈ J, σ ≤ b j ∧ b j ≤ 1) →
          (∀ j ∈ J, crowdNF J x t j ≤ M) →
          ∀ (v : ℝ) (c : IdealFactor K → ℂ),
            (∀ I : IdealFactor K, ¬ Disjoint I.support B_bad → c I = 0) →
            ∀ (N : ℕ) (X Y : ℝ), 1 ≤ X → X ≤ Y → Y ≤ N →
              (∑ j ∈ J,
                ‖HybridDensity.poly (dirichletGroup (fun I => c I * heckeIdeal (x j) I))
                  N (band k X Y) (line (b j) (t j + v))‖) ^ 2 ≤
              (∑ I ∈ idealsUpTo K N, ‖c I‖ ^ 2 / (idealNorm I : ℝ) ^ (1 + δ)) *
                (J.card * (D_gram * (J.card * (X ^ (-δ) * T ^ ε) +
                  Y ^ (2 + δ - 2 * σ) * M))) := by
  obtain ⟨D_band, hD_pos, hband⟩ := hecke_band_bound (K := K) hδ hδ' hε hε' hAb hk
  refine ⟨D_band, hD_pos, fun B_bad hB_bad J x t b T M σ hT hσ hcond ht hb hm
    v c hc_bad N X Y hX hXY hYN => ?_⟩
  have hY1 : 1 ≤ Y := hX.trans hXY
  let r : ℝ := (1 + δ) / 2
  let s_pt (j : _) : ℂ := line (b j) (t j + v)
  let col_fn (I : IdealFactor K) : ℂ := c I * (idealNorm I : ℂ) ^ (-(r : ℂ))
  let row_fn (j : _) (I : IdealFactor K) : ℂ :=
    heckeRestr B_bad (x j) I * (idealNorm I : ℂ) ^ ((r : ℂ) - s_pt j)
  let w_fn (I : IdealFactor K) : ℝ := band k X Y (idealNorm I)
  have hw_nn : ∀ I ∈ idealsUpTo K N, 0 ≤ w_fn I :=
    fun I _ => band_nonneg k (by linarith) hXY (idealNorm I)
  have hw_le1 : ∀ I : IdealFactor K, w_fn I ≤ 1 :=
    fun I => band_le_one k X (by linarith) (idealNorm I)
  have hpoly_eq (j : _) :
      HybridDensity.poly (dirichletGroup (fun I => c I * heckeIdeal (x j) I))
        N (band k X Y) (line (b j) (t j + v)) =
      ∑ I ∈ idealsUpTo K N, col_fn I * row_fn j I * (w_fn I : ℂ) := by
    rw [poly_dirichletGroup]
    refine Finset.sum_congr rfl fun I _ => ?_
    have hc_restr : c I * heckeIdeal (x j) I = c I * heckeRestr B_bad (x j) I := by
      unfold heckeRestr
      by_cases hd_I : Disjoint I.support B_bad
      · simp [hd_I]
      · simp [hd_I, hc_bad I hd_I]
    have hI_ne : (idealNorm I : ℂ) ≠ 0 := by exact_mod_cast (idealNorm_pos I).ne'
    dsimp only [col_fn, row_fn, w_fn]
    rw [hc_restr, mul_mul_mul_comm (c I), ← Complex.cpow_add _ _ hI_ne,
      sub_eq_add_neg, neg_add_cancel_left]
  simp_rw [hpoly_eq]
  have hgf := gram_firstMoment (idealsUpTo K N) J col_fn row_fn hw_nn
  refine hgf.trans ?_
  -- 1. Column energy bound
  have hcol_le :
      (∑ I ∈ idealsUpTo K N, ‖col_fn I‖ ^ 2 * w_fn I) ≤
        ∑ I ∈ idealsUpTo K N, ‖c I‖ ^ 2 / (idealNorm I : ℝ) ^ (1 + δ) := by
    refine Finset.sum_le_sum fun I _ => ?_
    have hI_pos : (0 : ℝ) < (idealNorm I : ℝ) := by exact_mod_cast idealNorm_pos I
    refine (mul_le_of_le_one_right (sq_nonneg _) (hw_le1 I)).trans (le_of_eq ?_)
    dsimp [col_fn, r]
    rw [norm_mul, mul_pow, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hI_pos, Complex.neg_re, Complex.ofReal_re,
      ← Real.rpow_mul_natCast hI_pos.le,
      show -((1 + δ) / 2) * ((2 : ℕ) : ℝ) = -(1 + δ) by push_cast; ring,
      Real.rpow_neg hI_pos.le, div_eq_mul_inv]
  -- 2. Gram matrix double sum bound via `hecke_band_bound`
  let u_pt (j l : _) : ℂ := s_pt j + conj (s_pt l) - 2 * (r : ℂ)
  have hpair_eq (j l : _) :
      (∑ I ∈ idealsUpTo K N, row_fn j I * conj (row_fn l I) * (w_fn I : ℂ)) =
        HybridDensity.poly
          (heckeGroup (x j * (x l)⁻¹) (pairRamSet B_bad (x j) (x l)))
          N (band k X Y) (u_pt j l) := by
    rw [← pair_poly_eq_heckeGroup]
    refine Finset.sum_congr rfl fun I _ => ?_
    have hI_ne : (idealNorm I : ℂ) ≠ 0 := by exact_mod_cast (idealNorm_pos I).ne'
    have hconj_pow (z : ℂ) : conj ((idealNorm I : ℂ) ^ z) = (idealNorm I : ℂ) ^ conj z := by
      rw [Complex.cpow_conj _ _ (by simp [Real.pi_ne_zero.symm]), map_natCast]
    dsimp only [row_fn, w_fn, u_pt]
    rw [map_mul, hconj_pow, map_sub, Complex.conj_ofReal, mul_mul_mul_comm,
      ← Complex.cpow_add _ _ hI_ne,
      show (r : ℂ) - s_pt j + ((r : ℂ) - conj (s_pt l)) =
        -(s_pt j + conj (s_pt l) - 2 * (r : ℂ)) by ring]
  simp_rw [hpair_eq]
  have hgram_le :
      (∑ j ∈ J, ∑ l ∈ J,
        ‖HybridDensity.poly
          (heckeGroup (x j * (x l)⁻¹) (pairRamSet B_bad (x j) (x l)))
          N (band k X Y) (u_pt j l)‖) ≤
      (J.card : ℝ) * (D_band * ((J.card : ℝ) * (X ^ (-δ) * T ^ ε) +
        Y ^ (2 + δ - 2 * σ) * M)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun j hj => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hm j hj) (by positivity))) hD_pos.le)
    rw [crowdNF, ← nsmul_eq_mul, ← Finset.sum_const, Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl => ?_
    have hcond_jl : conductorNorm (fun u => ((x j * (x l)⁻¹) u : ℂ)) ≤ T ^ 2 := by
      refine (conductorNorm_mul_inv_le (x j) (x l)).trans ?_
      rw [sq]
      exact mul_le_mul (hcond j hj) (hcond l hl)
        (conductorNorm_pos_hecke _).le (by linarith)
    have hS_jl : (∏ w ∈ pairRamSet B_bad (x j) (x l), (w.asIdeal.absNorm : ℝ)) ≤
        A_bad * T ^ 2 := by
      refine (prod_pairRamSet_le B_bad (x j) (x l)).trans ?_
      have h12 : conductorNorm (fun u => (x j u : ℂ)) *
          conductorNorm (fun u => (x l u : ℂ)) ≤ T ^ 2 := by
        rw [sq]
        exact mul_le_mul (hcond j hj) (hcond l hl)
          (conductorNorm_pos_hecke _).le (by linarith)
      calc
        (∏ w ∈ B_bad, (w.asIdeal.absNorm : ℝ)) *
            conductorNorm (fun u => (x j u : ℂ)) *
            conductorNorm (fun u => (x l u : ℂ))
          = (∏ w ∈ B_bad, (w.asIdeal.absNorm : ℝ)) *
              (conductorNorm (fun u => (x j u : ℂ)) *
                conductorNorm (fun u => (x l u : ℂ))) := by ring
        _ ≤ A_bad * T ^ 2 :=
            mul_le_mul hB_bad h12
              (mul_nonneg (conductorNorm_pos_hecke _).le (conductorNorm_pos_hecke _).le)
              (by linarith)
    have hre_jl : (u_pt j l).re = b j + b l - (1 + δ) := by
      simp [u_pt, s_pt, r]; ring
    have him_jl : (u_pt j l).im = t j - t l := by
      simp [u_pt, s_pt, r]; ring
    have hrl : 1 / 2 + 2 * δ ≤ (u_pt j l).re := by
      rw [hre_jl]; linarith [(hb j hj).1, (hb l hl).1]
    have hru : (u_pt j l).re ≤ 1 - δ := by
      rw [hre_jl]; linarith [(hb j hj).2, (hb l hl).2]
    have hti : |(u_pt j l).im| ≤ 2 * T := by
      rw [him_jl]
      linarith [abs_sub (t j) (t l), ht j hj, ht l hl]
    refine (hband (x j * (x l)⁻¹) (pairRamSet B_bad (x j) (x l)) N T X Y
      hT hcond_jl hS_jl hX hXY hYN (u_pt j l) hrl hru hti).trans ?_
    apply mul_le_mul_of_nonneg_left _ hD_pos.le
    apply add_le_add le_rfl
    have heq_iff : (x j * (x l)⁻¹ = 1) ↔ (x j = x l) := mul_inv_eq_one
    rw [him_jl]
    by_cases hjl : x j = x l
    · have h1 : x j * (x l)⁻¹ = 1 := heq_iff.mpr hjl
      rw [ite_eq_left h1, ite_eq_left hjl, ← mul_div_assoc, mul_one]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      refine Real.rpow_le_rpow_of_exponent_le hY1 ?_
      rw [hre_jl]; linarith [(hb j hj).1, (hb l hl).1]
    · have h1 : x j * (x l)⁻¹ ≠ 1 := fun h => hjl (heq_iff.mp h)
      rw [ite_eq_right h1, ite_eq_right hjl, mul_zero]
  exact mul_le_mul hcol_le hgram_le
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (Finset.sum_nonneg fun _ _ => by positivity)

private lemma take_square_nf {P E e J D M X Y W : ℝ}
    (hE : 1 ≤ E) (_he : 0 ≤ e) (he' : e ≤ E)
    (hJ : 0 ≤ J) (hD : 0 < D) (hM : 0 ≤ M) (hW : 0 ≤ W)
    (hP : P ^ 2 ≤ e * (J * (D * (J * X + Y))))
    (hx : X ≤ W ^ 2) (hy : Y ≤ J * W ^ 2 * M) :
    P ≤ (1 + E * D * (1 + M)) * J * W := by
  let L := E * D * (1 + M)
  have h0 : 0 ≤ (1 + L) * J * W := by dsimp [L]; positivity
  have hle : P ^ 2 ≤ ((1 + L) * J * W) ^ 2 := by
    calc
      P ^ 2 ≤ e * (J * (D * (J * X + Y))) := hP
      _ ≤ e * (J * (D * (J * W ^ 2 + J * W ^ 2 * M))) := by gcongr
      _ ≤ E * (J * (D * (J * W ^ 2 + J * W ^ 2 * M))) := by gcongr
      _ = L * (J * W) ^ 2 := by dsimp [L]; ring
      _ ≤ (1 + L) ^ 2 * (J * W) ^ 2 := by gcongr; dsimp [L]; nlinarith [mul_pos (by linarith : 0 < E) hD]
      _ = ((1 + L) * J * W) ^ 2 := by ring
  exact le_of_sq_le_sq hle h0

/-- Family-uniform simultaneous band criterion for `aCoeff F` and `remainderIdeal F X`. -/
def bandCriterionNF (F : Family K d) (k : ℕ) (η C : ℝ) : Prop :=
  ∀ (S : Finset (MarkNF K)) (T σ : ℝ), SampleNF F S T σ → auxiliary η ≤ σ →
    ∀ (b : MarkNF K → ℝ) (β v X Y W : ℝ) (c : IdealFactor K → ℂ),
      auxiliary η ≤ β → (∀ p ∈ S, β ≤ b p ∧ b p ≤ 1) →
      1 ≤ X → X ≤ Y → 0 ≤ W →
      (c = aCoeff F ∨ c = remainderIdeal F X) →
      X ^ (-η) * T ^ (2 * saving η) ≤ W ^ 2 →
      Y ^ residueExp β η * T ^ η ≤ (S.card : ℝ) * W ^ 2 →
      bandSumNF S b v c k X Y ≤ C * (S.card : ℝ) * W

theorem band_criterion_nf {A_cond A_bad δ_arch A_prime η σ₀ ε : ℝ}
    (hd : 1 ≤ d) (hAc : 1 ≤ A_cond) (hAb : 1 ≤ A_bad)
    (hδ : 0 < δ_arch) (hδ' : δ_arch ≤ 1 / 2) (hAp : 1 ≤ A_prime)
    (hp : Margins d η σ₀ ε) {k : ℕ} (hk : heckeStripDeg K + 3 ≤ k) :
    ∃ C_crit : ℝ, 1 ≤ C_crit ∧
      ∀ (F : Family K d), F.UniformAdmissible A_cond A_bad δ_arch A_prime →
        bandCriterionNF F k η C_crit := by
  have hη := hp.pos
  obtain ⟨D_gram, hD_pos, hgram⟩ := gram_bound_nf (K := K) hη (by linarith [hp.small])
    (mul_pos (by norm_num) (saving_pos hp.pos)) hp.loss_le_one hAb hk
  obtain ⟨E_id, hE1, henergy⟩ := ideal_energy_bound (K := K) (d := d) hAp hη
  obtain ⟨B_strip, hB1, hstrip⟩ := strip_bound_L_bad (K := K) hd hAc hAb hδ hδ' hAp
  let n_K : ℕ := Module.finrank ℚ K
  let M_cr : ℝ := rowConstant *
    ((Real.log (B_strip * 4 ^ (2 * d * n_K) * B_strip) + ((2 * d : ℕ) : ℝ) / η) /
      Real.log (30 / 29))
  have hM_nn : 0 ≤ M_cr := by
    have hx : 1 ≤ B_strip * 4 ^ (2 * d * n_K) * B_strip :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ (by norm_num))) hB1
    exact mul_nonneg rowConstant_nonneg (div_nonneg
      (add_nonneg (Real.log_nonneg hx) (by positivity)) (Real.log_nonneg (by norm_num)))
  refine ⟨1 + E_id * D_gram * (1 + M_cr), le_add_of_nonneg_right (by positivity),
    fun F hf S T σ hs hσ b β v X Y W c hβ hb hX hXY hW hc_choice hw1 hw2 => ?_⟩
  have hcr (j : MarkNF K) (_ : j ∈ S) :
      crowdNF S Prod.fst ordinateNF j ≤ M_cr * T ^ η :=
    crowdNF_bound hs hf.baseLevel_ge_one (by linarith [hp.alpha_lower]) hB1 hη
      (fun χ hχ => differentiable_L_bad hf hχ)
      (fun χ hχ => (hstrip F hf χ hχ).2)
      (fun χ hχ => (hstrip F hf χ hχ).1) j
  have hc_bad : ∀ I : IdealFactor K, ¬ Disjoint I.support F.badPlaces → c I = 0 := by
    rcases hc_choice with rfl | rfl
    · exact fun _ hnd => aCoeff_eq_zero_of_not_disjoint F hnd
    · exact fun _ hnd => remainderIdeal_eq_zero_of_not_disjoint F X hnd
  have hu := hgram F.badPlaces hf.badNorm_le S Prod.fst ordinateNF b T
    (M_cr * T ^ η) β hs.height hβ
    (fun p hp' => hs.conductorNorm_le hf.baseLevel_ge_one hp')
    (fun p hp' => hs.abs_ordinate_le hp')
    hb hcr v c hc_bad ⌈Y⌉₊ X Y hX hXY (Nat.le_ceil Y)
  have he_le : (∑ I ∈ idealsUpTo K ⌈Y⌉₊, ‖c I‖ ^ 2 / (idealNorm I : ℝ) ^ (1 + η)) ≤ E_id := by
    rcases hc_choice with rfl | rfl
    · exact (henergy F hf.primePower).1 ⌈Y⌉₊
    · exact (henergy F hf.primePower).2 X ⌈Y⌉₊
  have he_nn : 0 ≤ ∑ I ∈ idealsUpTo K ⌈Y⌉₊, ‖c I‖ ^ 2 / (idealNorm I : ℝ) ^ (1 + η) :=
    Finset.sum_nonneg fun _ _ => by positivity
  refine take_square_nf hE1 he_nn he_le (Nat.cast_nonneg _) hD_pos hM_nn hW hu hw1 ?_
  rw [mul_comm M_cr, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hw2 hM_nn

/-! ### Vertically-scaled first moment `momentNF` and reflection absorption -/

noncomputable def momentNF (F : Family K d) (S : Finset (MarkNF K)) (α v : ℝ) : ℝ :=
  ∑ p ∈ S, ‖F.L_bad p.1 (line α (ordinateNF p + v))‖

def momentBoundNF (F : Family K d) (S : Finset (MarkNF K)) (α B : ℝ) : Prop :=
  ∀ v : ℝ, momentNF F S α v ≤ B * ((1 + |v|) ^ (Module.finrank ℚ K)) ^ (2 * d)

private lemma momentBoundNF_halve {F : Family K d} {S : Finset (MarkNF K)} {α L : ℝ}
    (hL : 0 ≤ L) (h0 : ∃ B : ℝ, 0 ≤ B ∧ momentBoundNF F S α B)
    (hstep_all : ∀ B : ℝ, 0 ≤ B → momentBoundNF F S α B → momentBoundNF F S α (L + B / 2)) :
    momentBoundNF F S α (2 * L) := by
  let U := {B : ℝ | 0 ≤ B ∧ momentBoundNF F S α B}
  have hne : U.Nonempty := h0
  have hb : BddBelow U := ⟨0, fun _ h' => h'.1⟩
  have hl : 0 ≤ sInf U := le_csInf hne fun _ h' => h'.1
  have hm : momentBoundNF F S α (sInf U) := by
    intro v
    have hp : 0 < ((1 + |v|) ^ (Module.finrank ℚ K)) ^ (2 * d) := by positivity
    rw [← div_le_iff₀ hp]
    exact le_csInf hne fun B hB => (div_le_iff₀ hp).mpr (hB.2 v)
  have hstep : L + sInf U / 2 ∈ U := ⟨by positivity, hstep_all _ hl hm⟩
  intro v
  exact (hm v).trans (mul_le_mul_of_nonneg_right (by linarith [csInf_le hb hstep]) (by positivity))

private lemma reflected_moment_nf {F : Family K d} {S : Finset (MarkNF K)} {T σ α R_bad B : ℝ}
    (hs : SampleNF F S T σ) (hF1 : 1 ≤ F.baseLevel) (hR : 1 ≤ R_bad)
    {a : ℝ} (ha : 1 / 2 < a) (hα : a ≤ α) (hα' : α ≤ 7 / 8)
    (hrefl : ∀ χ ∈ F.twists, ∀ (ρ s : ℂ), -1 ≤ s.re → s.re ≤ 1 - a →
      ‖F.L_bad χ s‖ ≤
        R_bad * (F.analyticScale χ ρ) ^ ((d : ℝ) * (1 / 2 - s.re)) *
          (1 + |s.im - ρ.im|) ^ (((d * Module.finrank ℚ K : ℕ) : ℝ) * (1 / 2 - s.re)) *
          ‖F.L_bad χ (1 - conj s)‖)
    (hm : momentBoundNF F S α B) (v t : ℝ) :
    (∑ p ∈ S, ‖F.L_bad p.1 (line (1 - α) (ordinateNF p + v + t))‖) ≤
      (R_bad * (T * (1 + |v|) ^ (Module.finrank ℚ K)) ^ reflectPower d α *
        (B * ((1 + |v|) ^ (Module.finrank ℚ K)) ^ (2 * d))) *
        (1 + |t|) ^ (3 * d * Module.finrank ℚ K) := by
  let n_K : ℕ := Module.finrank ℚ K
  let V : ℝ := (1 + |v|) ^ n_K
  have hV1 : 1 ≤ V := one_le_pow₀ (by simp)
  have he : 0 ≤ reflectPower d α := mul_nonneg (Nat.cast_nonneg d) (by linarith)
  have hed : reflectPower d α ≤ (d : ℝ) :=
    mul_le_of_le_one_right (Nat.cast_nonneg d) (by linarith)
  let C_loc : ℝ := R_bad * (T * V) ^ reflectPower d α * (1 + |t|) ^ (d * n_K)
  have hC_nn : 0 ≤ C_loc := by
    have hT0 : 0 ≤ T := by linarith [hs.height]
    dsimp [C_loc]; positivity
  have hpt (p : MarkNF K) (hp : p ∈ S) :
      ‖F.L_bad p.1 (line (1 - α) (ordinateNF p + v + t))‖ ≤
        C_loc * ‖F.L_bad p.1 (line α (ordinateNF p + (v + t)))‖ := by
    let s := line (1 - α) (ordinateNF p + v + t)
    have hs_conj : 1 - conj s = line α (ordinateNF p + (v + t)) := by
      apply Complex.ext <;> simp [s]; ring
    have hpw : (d : ℝ) * (1 / 2 - s.re) = reflectPower d α := by
      rw [reflectPower, show s.re = 1 - α from line_re _ _]; ring
    have hpw_nK : ((d * n_K : ℕ) : ℝ) * (1 / 2 - s.re) = (n_K : ℝ) * reflectPower d α := by
      rw [reflectPower, show s.re = 1 - α from line_re _ _]; push_cast; ring
    have him_eq : s.im - p.2.1.im = v + t := by
      simp only [s, line_im, ordinateNF]; ring
    have href := hrefl p.1 (hs.member p hp) p.2.1 s
      (by simp [s]; linarith) (by simp [s]; linarith)
    rw [hs_conj, hpw, hpw_nK, him_eq] at href
    refine href.trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hsc_nn : 0 ≤ F.analyticScale p.1 p.2.1 :=
      (analyticScale_ge_one F hF1 p.1 p.2.1).trans' zero_le_one
    have hsc_pow : (F.analyticScale p.1 p.2.1) ^ reflectPower d α ≤ T ^ reflectPower d α :=
      Real.rpow_le_rpow hsc_nn (hs.scale_le p hp) he
    have him_pow : (1 + |v + t|) ^ ((n_K : ℝ) * reflectPower d α) ≤
        V ^ reflectPower d α * (1 + |t|) ^ (d * n_K) := by
      have h1 : (1 + |v + t|) ^ ((n_K : ℝ) * reflectPower d α) ≤
          ((1 + |v|) * (1 + |t|)) ^ ((n_K : ℝ) * reflectPower d α) :=
        Real.rpow_le_rpow (by positivity) (height_add v t) (by positivity)
      rw [Real.mul_rpow (by positivity) (by positivity)] at h1
      have hV_eq : (1 + |v|) ^ ((n_K : ℝ) * reflectPower d α) = V ^ reflectPower d α := by
        dsimp [V]
        rw [← Real.rpow_natCast (1 + |v|), ← Real.rpow_mul (by positivity)]
      have ht_le : (1 + |t|) ^ ((n_K : ℝ) * reflectPower d α) ≤ (1 + |t|) ^ (d * n_K) := by
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le (by simp) ?_
        push_cast
        have := mul_le_mul_of_nonneg_left hed (Nat.cast_nonneg (α := ℝ) n_K)
        linarith
      exact h1.trans (by rw [hV_eq]; exact mul_le_mul_of_nonneg_left ht_le (by positivity))
    have hT0 : 0 ≤ T := by linarith [hs.height]
    calc
      R_bad * (F.analyticScale p.1 p.2.1) ^ reflectPower d α *
          (1 + |v + t|) ^ ((n_K : ℝ) * reflectPower d α)
        ≤ R_bad * T ^ reflectPower d α * (V ^ reflectPower d α * (1 + |t|) ^ (d * n_K)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsc_pow (by linarith))
            him_pow (by positivity) (by positivity)
      _ = C_loc := by
          dsimp [C_loc]
          rw [Real.mul_rpow hT0 (by positivity)]
          ring
  have hB_nn : 0 ≤ B := by
    have h0 := hm 0
    simp only [abs_zero, add_zero, one_pow, mul_one] at h0
    exact (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans h0
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hm (v + t)) hC_nn).trans ?_
  have hvt_pow : ((1 + |v + t|) ^ n_K) ^ (2 * d) ≤
      V ^ (2 * d) * (1 + |t|) ^ (2 * d * n_K) := by
    rw [← pow_mul, ← pow_mul]
    calc
      (1 + |v + t|) ^ (n_K * (2 * d))
        ≤ ((1 + |v|) * (1 + |t|)) ^ (n_K * (2 * d)) :=
          pow_le_pow_left₀ (by positivity) (height_add v t) _
      _ = (1 + |v|) ^ (n_K * (2 * d)) * (1 + |t|) ^ (2 * d * n_K) := by
          rw [mul_pow, show n_K * (2 * d) = 2 * d * n_K by ring]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hvt_pow hB_nn) hC_nn).trans (le_of_eq ?_)
  dsimp [C_loc, V]
  rw [show 3 * d * n_K = d * n_K + 2 * d * n_K by ring, pow_add]
  ring

private lemma stripPolynomial_L_bad {F : Family K d}
    {A_cond A_bad δ_arch A_prime : ℝ}
    (_hf : F.UniformAdmissible A_cond A_bad δ_arch A_prime)
    {B_strip : ℝ} (hB1 : 1 ≤ B_strip) {χ : CFT.Hecke K} (ρ : ℂ)
    (hsc : 0 ≤ F.analyticScale χ ρ)
    (hhi : ∀ w : ℂ, -1 ≤ w.re → w.re ≤ 4 →
      ‖F.L_bad χ w‖ ≤
        B_strip * (F.analyticScale χ ρ) ^ (2 * d) *
          (1 + |w.im - ρ.im|) ^ (2 * d * Module.finrank ℚ K)) :
    stripPolynomial (F.L_bad χ) (2 * d * Module.finrank ℚ K) := by
  let m_deg := 2 * d * Module.finrank ℚ K
  refine ⟨B_strip * (F.analyticScale χ ρ) ^ (2 * d) * (1 + |ρ.im|) ^ m_deg,
    by positivity, fun w hw1 hw3 => ?_⟩
  refine (hhi w (by linarith) (by linarith)).trans ?_
  have him : 1 + |w.im - ρ.im| ≤ (1 + |ρ.im|) * (1 + |w.im|) := by
    have := height_add w.im (-ρ.im)
    simpa [sub_eq_add_neg, mul_comm] using this
  calc
    B_strip * (F.analyticScale χ ρ) ^ (2 * d) * (1 + |w.im - ρ.im|) ^ m_deg
      ≤ B_strip * (F.analyticScale χ ρ) ^ (2 * d) *
          ((1 + |ρ.im|) ^ m_deg * (1 + |w.im|) ^ m_deg) :=
        mul_le_mul_of_nonneg_left
          (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) him m_deg)
          (by positivity)
    _ = B_strip * (F.analyticScale χ ρ) ^ (2 * d) * (1 + |ρ.im|) ^ m_deg *
          (1 + |w.im|) ^ m_deg := by ring

/-- **Family-uniform fixed-margin zero-density theorem with family-independent threshold `T₀_far`**. -/
theorem fixed_margin_density_nf (hd : 1 ≤ d)
    {A_cond A_bad δ_arch A_prime σ₀ ε : ℝ}
    (hAc : 1 ≤ A_cond) (hAb : 1 ≤ A_bad)
    (hδ : 0 < δ_arch) (hδ' : δ_arch ≤ 1 / 2) (hAp : 1 ≤ A_prime)
    (h₀ : 3 / 4 < σ₀) (hε : 0 < ε) :
    ∃ T₀_far : ℝ, 2 ≤ T₀_far ∧
      ∀ (F : Family K d), F.UniformAdmissible A_cond A_bad δ_arch A_prime →
        ∀ T σ : ℝ, T₀_far ≤ T → σ₀ ≤ σ → σ ≤ 1 →
          ∀ S : Finset (MarkNF K), SampleNF F S T σ →
            (S.card : ℝ) ≤ T ^ densityExp d σ ε := by
  obtain ⟨η, hp⟩ := choose_margins hd h₀ hε
  let n_K : ℕ := Module.finrank ℚ K
  let k : ℕ := kRiesz K d
  have hk_sm : 3 * d * n_K + 5 ≤ k := smooth_le_kRiesz K d
  have hk_r : 3 * d * n_K + 2 ≤ k := by omega
  have hk_m : 2 * d * n_K + 2 ≤ k := by nlinarith [hk_sm]
  have hk_st : heckeStripDeg K + 3 ≤ k := by
    have := strip_le_kRiesz K d; omega
  obtain ⟨B_strip, hB1, hstrip⟩ := strip_bound_L_bad (K := K) hd hAc hAb hδ hδ' hAp
  obtain ⟨R_bad, hR1, hrefl⟩ := reflection_L_bad (K := K) hd hAc hAb hδ hδ'
    (a := 3 / 4) (by norm_num) le_rfl
  obtain ⟨C_crit, hC1, hcrit⟩ := band_criterion_nf (K := K) hd hAc hAb hδ hδ' hAp hp hk_st
  obtain ⟨C_moll, hCm1, hfam_moll⟩ := summable_family_coeffs (K := K) (d := d) hAp
    (δ := 1) zero_lt_one
  -- Choose a single family-independent threshold `T₀_far`
  have hpow := tendsto_rpow_atTop (by linarith [hp.length_lower] : 0 < lengthExp d η)
  have hdec := tendsto_rpow_neg_atTop (saving_pos hp.pos)
  have hsmall (a_c : ℝ) : ∀ᶠ t : ℝ in atTop, a_c * t ^ (-saving η) < 1 / 2 := by
    have h : Tendsto (fun t : ℝ => a_c * t ^ (-saving η)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hdec.const_mul a_c
    exact h.eventually (gt_mem_nhds (by norm_num))
  have hev : ∀ᶠ T : ℝ in atTop,
      2 * (k : ℝ) ≤ T ^ lengthExp d η ∧
      smoothingConstant k (3 / 4) * R_bad * T ^ (-saving η) < 1 / 2 ∧
      (C_crit + smoothingConstant k (3 / 4) * R_bad * (2 * C_crit) * C_moll) *
        T ^ (-saving η) < 1 / 2 :=
    (hpow.eventually (eventually_ge_atTop (2 * (k : ℝ)))).and
      ((hsmall (smoothingConstant k (3 / 4) * R_bad)).and
        (hsmall (C_crit + smoothingConstant k (3 / 4) * R_bad * (2 * C_crit) * C_moll)))
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hev
  let T₀_far : ℝ := max 2 T₁
  refine ⟨T₀_far, le_max_left _ _, fun F hf T σ hT_ge hσ _hσ1 S hs => ?_⟩
  obtain ⟨hy_k, hT_abs, hT_det⟩ := hT₁ T ((le_max_right _ _).trans hT_ge)
  by_contra! hJ
  have hT1 : 1 ≤ T := by linarith [hs.height]
  have hj_pos : 0 < (S.card : ℝ) := lt_trans (by positivity) hJ
  have hcF := hcrit F hf
  -- Step 1: Initial moment bound on `auxiliary η`
  have hinit : ∃ A₀ : ℝ, 0 ≤ A₀ ∧ momentBoundNF F S (auxiliary η) A₀ := by
    refine ⟨(S.card : ℝ) * (B_strip * T ^ (2 * d)), by positivity, fun v => ?_⟩
    rw [mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp' => ?_
    have h1 := (hstrip F hf p.1 (hs.member p hp')).1 p.2.1
      (line (auxiliary η) (ordinateNF p + v))
      (by rw [line_re]; linarith [hp.alpha_lower])
      (by rw [line_re]; linarith [hp.alpha_upper])
    have him : (line (auxiliary η) (ordinateNF p + v)).im - p.2.1.im = v := by
      simp only [line_im, ordinateNF]; ring
    have hpow_v : (1 + |v|) ^ (2 * d * Module.finrank ℚ K) =
        ((1 + |v|) ^ Module.finrank ℚ K) ^ (2 * d) := by
      rw [mul_comm, pow_mul]
    rw [him, hpow_v] at h1
    refine h1.trans ?_
    have hsc_nn : 0 ≤ F.analyticScale p.1 p.2.1 :=
      (analyticScale_ge_one F hf.baseLevel_ge_one p.1 p.2.1).trans' zero_le_one
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsc_nn (hs.scale_le p hp') _) (by linarith))
      (by positivity)
  -- Step 2: Absorbed moment bound `momentBoundNF F S (auxiliary η) (2 * (C_crit * S.card * T ^ momentExp d σ η))`
  have habsorbed :
      momentBoundNF F S (auxiliary η) (2 * (C_crit * (S.card : ℝ) * T ^ momentExp d σ η)) := by
    refine momentBoundNF_halve (by positivity) hinit fun B hB hm v => ?_
    let V : ℝ := (1 + |v|) ^ n_K
    have hV1 : 1 ≤ V := one_le_pow₀ (by simp)
    let Y : ℝ := (T * V) ^ lengthExp d η
    have hY1 : 1 ≤ Y := Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hT1 hV1)
      (by linarith [hp.length_lower])
    -- Ordinary Riesz smoothing error on `S`
    have hs_err := sum_smooth_error S (fun p => F.L_bad p.1)
      (fun p => dirichletGroup (fun I => aCoeff F I * heckeIdeal p.1 I))
      (fun p => line (auxiliary η) (ordinateNF p + v))
      (m := 2 * d * n_K) (r := 3 * d * n_K) (k := k)
      (σ := auxiliary η) (u := 1 - auxiliary η)
      hk_m hk_r hY1 (Nat.le_ceil Y)
      (by linarith [hp.alpha_upper]) (by linarith [hp.alpha_lower])
      (by norm_num : (1 : ℝ) / 2 < 3 / 4) hp.alpha_lower
      (fun p _ => by simp; linarith [hp.alpha_upper])
      (fun p hp' => differentiable_L_bad hf (hs.member p hp'))
      (fun p hp' => stripPolynomial_L_bad hf hB1 p.2.1
        ((analyticScale_ge_one F hf.baseLevel_ge_one p.1 p.2.1).trans' zero_le_one)
        ((hstrip F hf p.1 (hs.member p hp')).1 p.2.1))
      (fun _ _ => rfl)
      (fun p hp' _ hw => lSeriesHasSum_L_bad hf (hs.member p hp') hw)
      (B := R_bad * (T * V) ^ reflectPower d (auxiliary η) * (B * V ^ (2 * d)))
      (fun t => by
        simp only [line_im]
        exact reflected_moment_nf hs hf.baseLevel_ge_one hR1
          (by norm_num : (1 : ℝ) / 2 < 3 / 4) hp.alpha_lower hp.alpha_upper
          (hrefl F hf) hm v t)
    rw [show 1 - auxiliary η - auxiliary η = 1 - 2 * auxiliary η by ring] at hs_err
    have hord_step :
        momentNF F S (auxiliary η) v ≤
          bandSumNF S (fun _ => auxiliary η) v (aCoeff F) k 1 Y +
            smoothingConstant k (3 / 4) * Y ^ (1 - 2 * auxiliary η) *
              (R_bad * (T * V) ^ reflectPower d (auxiliary η) * (B * V ^ (2 * d))) := by
      refine le_trans ?_ (add_le_add le_rfl hs_err)
      unfold bandSumNF momentNF
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [band_one (by omega : 1 ≤ k)]
      simpa only [sub_sub_cancel] using
        norm_sub_le
          (HybridDensity.poly (dirichletGroup (fun I => aCoeff F I * heckeIdeal p.1 I))
            ⌈Y⌉₊ (cutoff k Y) (line (auxiliary η) (ordinateNF p + v)))
          (HybridDensity.poly (dirichletGroup (fun I => aCoeff F I * heckeIdeal p.1 I))
            ⌈Y⌉₊ (cutoff k Y) (line (auxiliary η) (ordinateNF p + v)) -
            F.L_bad p.1 (line (auxiliary η) (ordinateNF p + v)))
    have hband_ord :
        bandSumNF S (fun _ => auxiliary η) v (aCoeff F) k 1 Y ≤
          C_crit * (S.card : ℝ) * (T ^ momentExp d σ η * V ^ (2 * d)) :=
      hcF S T σ hs (hp.gap.trans hσ) _ (auxiliary η) v 1 Y
        (T ^ momentExp d σ η * V ^ (2 * d)) (aCoeff F) le_rfl
        (fun _ _ => ⟨le_rfl, by linarith [hp.alpha_upper]⟩)
        le_rfl hY1 (by positivity) (.inl rfl)
        (hp.ordinary_band_line hT1 hσ hV1)
        (hp.ordinary_band_residue hT1 hσ hV1 hJ.le)
    have hdec_v :
        smoothingConstant k (3 / 4) * R_bad *
          (Y ^ (1 - 2 * auxiliary η) * (T * V) ^ reflectPower d (auxiliary η)) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (hp.shift_contraction hT1 hV1)
        (mul_nonneg (smoothingConstant_nonneg k (by norm_num)) (by linarith))).trans hT_abs.le
    refine hord_step.trans ?_
    change _ ≤ (C_crit * (S.card : ℝ) * T ^ momentExp d σ η + B / 2) * V ^ (2 * d)
    rw [add_mul, mul_assoc (C_crit * (S.card : ℝ))]
    refine add_le_add hband_ord ?_
    calc
      smoothingConstant k (3 / 4) * Y ^ (1 - 2 * auxiliary η) *
          (R_bad * (T * V) ^ reflectPower d (auxiliary η) * (B * V ^ (2 * d)))
        = (smoothingConstant k (3 / 4) * R_bad *
            (Y ^ (1 - 2 * auxiliary η) * (T * V) ^ reflectPower d (auxiliary η))) *
            (B * V ^ (2 * d)) := by ring
      _ ≤ (1 / 2) * (B * V ^ (2 * d)) :=
          mul_le_mul_of_nonneg_right hdec_v (by positivity)
      _ = B / 2 * V ^ (2 * d) := by ring
  -- Step 3: Detector smoothing & contradiction against `hT_det`
  let X_det : ℝ := T ^ (η / 16)
  let Y_det : ℝ := T ^ lengthExp d η
  obtain ⟨hX_det1, hXY_det⟩ := hp.cutoff_lengths hT1
  have hY_det1 : 1 ≤ Y_det := hX_det1.trans hXY_det
  let B_abs : ℝ := 2 * (C_crit * (S.card : ℝ) * T ^ momentExp d σ η)
  let G_det (p : MarkNF K) (s : ℂ) : ℂ :=
    F.L_bad p.1 s * mollNF (bCoeff F) p.1 X_det s
  let a_det (p : MarkNF K) : ℕ → ℂ :=
    dirichletGroup (fun I =>
      idealConv (aCoeff F) (truncIdeal (bCoeff F) X_det) I * heckeIdeal p.1 I)
  have hleft_prod (t : ℝ) :
      (∑ p ∈ S, ‖G_det p (line (1 - auxiliary η) (ordinateNF p + t))‖) ≤
        (R_bad * T ^ reflectPower d (auxiliary η) * B_abs * (C_moll * X_det ^ 2)) *
          (1 + |t|) ^ (3 * d * n_K) := by
    have href0 := reflected_moment_nf hs hf.baseLevel_ge_one hR1
      (by norm_num : (1 : ℝ) / 2 < 3 / 4) hp.alpha_lower hp.alpha_upper
      (hrefl F hf) habsorbed 0 t
    simp only [abs_zero, add_zero, one_pow, mul_one] at href0
    rw [mul_right_comm _ (C_moll * X_det ^ 2)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right href0 (by positivity))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => ?_
    dsimp [G_det]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_mollNF_le (hfam_moll F hf.primePower).2.2.2.1
        (hfam_moll F hf.primePower).2.2.2.2 p.1 (by linarith)
        (by rw [line_re]; linarith [hp.alpha_upper]))
      (norm_nonneg _)
  have hs_det := sum_smooth_error S G_det a_det (fun p => p.2.1)
    (m := 2 * d * n_K) (r := 3 * d * n_K) (k := k)
    (σ := σ) (u := 1 - auxiliary η)
    hk_m hk_r hY_det1 (Nat.le_ceil Y_det)
    (by linarith [hp.alpha_upper]) (by linarith [hp.alpha_lower])
    (by norm_num : (1 : ℝ) / 2 < 3 / 4)
    (hp.alpha_lower.trans (hp.gap.trans hσ)) hs.strip
    (fun p hp' => (differentiable_L_bad hf (hs.member p hp')).mul
      (differentiable_mollNF _ _ _))
    (fun p hp' => stripPolynomial_mollNF
      (stripPolynomial_L_bad hf hB1 p.2.1
        ((analyticScale_ge_one F hf.baseLevel_ge_one p.1 p.2.1).trans' zero_le_one)
        ((hstrip F hf p.1 (hs.member p hp')).1 p.2.1))
      (by linarith) (hfam_moll F hf.primePower).2.2.2.1
      (hfam_moll F hf.primePower).2.2.2.2 (by linarith) p.1)
    (fun _ _ => rfl)
    (fun p hp' _ hw => series_product_L_bad hf (hs.member p hp') (by linarith) hw)
    (B := R_bad * T ^ reflectPower d (auxiliary η) * B_abs * (C_moll * X_det ^ 2))
    hleft_prod
  have hcard_half :
      (S.card : ℝ) / 2 ≤
        bandSumNF S abscissaNF 0 (remainderIdeal F X_det) k X_det Y_det +
          smoothingConstant k (3 / 4) * Y_det ^ (1 - auxiliary η - σ) *
            (R_bad * T ^ reflectPower d (auxiliary η) * B_abs * (C_moll * X_det ^ 2)) := by
    refine le_trans ?_ (add_le_add le_rfl hs_det)
    unfold bandSumNF
    rw [← Finset.sum_add_distrib, div_eq_mul_one_div, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp' => ?_
    have hz : G_det p p.2.1 = 0 := by
      dsimp [G_det]
      rw [zero_mark_nf (hs.index p hp'), zero_mul]
    have hn_ceil : 1 ≤ ⌈Y_det⌉₊ := by exact_mod_cast hY_det1.trans (Nat.le_ceil Y_det)
    have hline : line (abscissaNF p) (ordinateNF p + 0) = p.2.1 := by
      rw [add_zero]; exact line_parts _
    rw [hz, sub_zero, hline]
    dsimp [a_det]
    rw [detector_identity_nf F p.1 (by omega : 1 ≤ k) hX_det1 hn_ceil]
    have hn' := norm_sub_le
      ((cutoff k Y_det 1 : ℂ) +
        HybridDensity.poly (dirichletGroup (fun I => remainderIdeal F X_det I * heckeIdeal p.1 I))
          ⌈Y_det⌉₊ (band k X_det Y_det) p.2.1)
      (HybridDensity.poly (dirichletGroup (fun I => remainderIdeal F X_det I * heckeIdeal p.1 I))
        ⌈Y_det⌉₊ (band k X_det Y_det) p.2.1)
    rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (cutoff_nonneg _ _ _), add_comm ‖_‖] at hn'
    exact (cutoff_first hY_det1 hy_k).trans hn'
  have hband_det :
      bandSumNF S abscissaNF 0 (remainderIdeal F X_det) k X_det Y_det ≤
        C_crit * (S.card : ℝ) * T ^ (-saving η) :=
    hcF S T σ hs (hp.gap.trans hσ) abscissaNF σ 0 X_det Y_det (T ^ (-saving η))
      (remainderIdeal F X_det) (hp.gap.trans hσ) hs.strip
      hX_det1 hXY_det (by positivity) (.inr rfl)
      (Margins.small_band_line hT1) (hp.small_band_residue hT1 hσ hJ.le)
  let D_err : ℝ := smoothingConstant k (3 / 4) * R_bad * (2 * C_crit) * C_moll
  have hD_nn : 0 ≤ D_err := by
    have := smoothingConstant_nonneg k (by norm_num : (1 : ℝ) / 2 < 3 / 4)
    dsimp [D_err]; positivity
  have h2_contr := mul_le_mul_of_nonneg_left (hp.detector_contraction hT1 σ)
    (show 0 ≤ D_err * (S.card : ℝ) by positivity)
  have h3 : (S.card : ℝ) / 2 ≤ (C_crit + D_err) * T ^ (-saving η) * (S.card : ℝ) := by
    refine (hcard_half.trans (add_le_add hband_det le_rfl)).trans ?_
    rw [add_mul, add_mul, mul_right_comm C_crit]
    refine add_le_add le_rfl ?_
    rw [mul_right_comm D_err]
    refine le_trans (le_of_eq ?_) h2_contr
    dsimp [D_err, B_abs, X_det, Y_det]
    ring
  have h4 := mul_lt_mul_of_pos_right hT_det hj_pos
  change (C_crit + D_err) * T ^ (-saving η) * (S.card : ℝ) < (1 / 2) * (S.card : ℝ) at h4
  linarith

end FixedMarginHalasz

end TruthMines.Results.HeckeTwistDensity
