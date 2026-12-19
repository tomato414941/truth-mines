module

public import TruthMines.LukMoschidisProblem22.Defs
public import TruthMines.VacuumTrappedSurfaces.TraceCompression
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Sobolev, Besov, Schwartz-completion, and Riesz embeddings on `ℝ³`

Pure Lean 4 (`0 sorry`) functional-analytic embeddings for `TruthMines.LukMoschidisProblem22`:

1. **Littlewood–Paley dyadic partition of unity** (`lpMultiplier3_abs_le_one`,
   `sum_lpMultiplier3`, `one_le_two_tsum_sq_lpMultiplier3`) and `L²`-Plancherel stability of
   `lpShellL2Norm3`.
2. **Continuous embeddings between `H^s(ℝ³)` and `B^s_{2,1}(ℝ³)`**:
   * `memHs_3_of_memBesovB21_3` (`B^s_{2,1}(ℝ³) ↪ H^s(ℝ³)` for all `s ≥ 0`);
   * `memBesovB21_3_of_memHs_3` (`H^s(ℝ³) ↪ B^{s₀}_{2,1}(ℝ³)` whenever `0 ≤ s₀ < s`, so in
     particular `H^s × H^{s-1} ↪ B^{3/2}_{2,1} × B^{1/2}_{2,1}` for every `s > 3/2`).
3. **Equivalence with literal Schwartz-completion definitions (`arXiv:2204.09855v3`, Def. 3.8)**:
   * `memBesovB21_3_of_memSchwartzCompletionB21_3` &
     `memSym2BesovB21_3_of_memSym2SchwartzCompletionB21_3`;
   * `memHs_3_of_memSchwartzCompletionB22_3` &
     `memSym2Hs_3_of_memSym2SchwartzCompletionB22_3`.
-/

@[expose] public section

noncomputable section

open Finset Filter FourierTransform MeasureTheory Matrix Set
open scoped ContDiff ENNReal Real SchwartzMap Topology LineDeriv

namespace TruthMines.LukMoschidisProblem22

open TruthMines.VacuumTrappedSurfaces

/-! ### 1. Littlewood–Paley dyadic partition of unity on `ℝ³` -/

lemma lpMultiplier3_abs_le_one {η : Vec3 → ℝ} (hη : IsLittlewoodPaleyCutoff3 η)
    (k : ℕ) (ξ : Vec3) :
    |lpMultiplier3 η k ξ| ≤ 1 := by
  cases k with
  | zero =>
    have h0 := hη.mem_Icc ξ
    rw [lpMultiplier3, abs_of_nonneg h0.1]
    exact h0.2
  | succ m =>
    have h1 := hη.mem_Icc (((2 : ℝ) ^ (-(m + 1 : ℝ))) • ξ)
    have h2 := hη.mem_Icc (((2 : ℝ) ^ (-(m : ℝ))) • ξ)
    rw [lpMultiplier3, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma lpMultiplier3_sq_le_one {η : Vec3 → ℝ} (hη : IsLittlewoodPaleyCutoff3 η)
    (k : ℕ) (ξ : Vec3) :
    (lpMultiplier3 η k ξ) ^ 2 ≤ 1 := by
  have h := lpMultiplier3_abs_le_one hη k ξ
  nlinarith [abs_nonneg (lpMultiplier3 η k ξ), sq_abs (lpMultiplier3 η k ξ)]

lemma lpMultiplier3_eq_zero_of_two_pow_le {η : Vec3 → ℝ} (hη : IsLittlewoodPaleyCutoff3 η)
    (k : ℕ) {ξ : Vec3} (hξ : (2 : ℝ) ^ (k + 1) ≤ ‖ξ‖) :
    lpMultiplier3 η k ξ = 0 := by
  cases k with
  | zero =>
    norm_num at hξ
    exact hη.eq_zero_of_two_le ξ hξ
  | succ m =>
    dsimp [lpMultiplier3]
    have hnorm1 : 2 ≤ ‖((2 : ℝ) ^ (-(m + 1 : ℝ))) • ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)]
      have hpow : (2 : ℝ) ^ (-(m + 1 : ℝ)) * (2 : ℝ) ^ (m + 2) = 2 := by
        rw [← Real.rpow_natCast (2 : ℝ) (m + 2), ← Real.rpow_add zero_lt_two]
        have hexp : -(m + 1 : ℝ) + ((m + 2 : ℕ) : ℝ) = 1 := by push_cast; ring
        rw [hexp, Real.rpow_one]
      calc (2 : ℝ) = (2 : ℝ) ^ (-(m + 1 : ℝ)) * (2 : ℝ) ^ (m + 2) := hpow.symm
        _ ≤ (2 : ℝ) ^ (-(m + 1 : ℝ)) * ‖ξ‖ :=
            mul_le_mul_of_nonneg_left hξ (Real.rpow_nonneg zero_le_two _)
    have hnorm2 : 2 ≤ ‖((2 : ℝ) ^ (-(m : ℝ))) • ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)]
      have hle_exp : (2 : ℝ) ^ (-(m + 1 : ℝ)) ≤ (2 : ℝ) ^ (-(m : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)] at hnorm1
      exact le_trans hnorm1 (mul_le_mul_of_nonneg_right hle_exp (norm_nonneg ξ))
    rw [hη.eq_zero_of_two_le _ hnorm1, hη.eq_zero_of_two_le _ hnorm2, sub_self]

lemma lpMultiplier3_succ_eq_zero_of_le {η : Vec3 → ℝ} (hη : IsLittlewoodPaleyCutoff3 η)
    (m : ℕ) {ξ : Vec3} (hξ : ‖ξ‖ ≤ (2 : ℝ) ^ m) :
    lpMultiplier3 η (m + 1) ξ = 0 := by
  dsimp [lpMultiplier3]
  have hnorm2 : ‖((2 : ℝ) ^ (-(m : ℝ))) • ξ‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)]
    calc (2 : ℝ) ^ (-(m : ℝ)) * ‖ξ‖
        ≤ (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left hξ (Real.rpow_nonneg zero_le_two _)
      _ = 1 := by
          rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_add zero_lt_two, neg_add_cancel,
            Real.rpow_zero]
  have hnorm1 : ‖((2 : ℝ) ^ (-(m + 1 : ℝ))) • ξ‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)]
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)] at hnorm2
    have hle_exp : (2 : ℝ) ^ (-(m + 1 : ℝ)) ≤ (2 : ℝ) ^ (-(m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    exact le_trans (mul_le_mul_of_nonneg_right hle_exp (norm_nonneg ξ)) hnorm2
  rw [hη.eq_one_of_le_one _ hnorm1, hη.eq_one_of_le_one _ hnorm2, sub_self]

lemma sum_lpMultiplier3 (η : Vec3 → ℝ) (N : ℕ) (ξ : Vec3) :
    ∑ k ∈ Finset.range (N + 1), lpMultiplier3 η k ξ =
      η (((2 : ℝ) ^ (-(N : ℝ))) • ξ) := by
  induction N with
  | zero =>
    simp [lpMultiplier3]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    dsimp [lpMultiplier3]
    push_cast
    ring_nf

lemma summable_mul_lpMultiplier3_sq {η : Vec3 → ℝ} (hη : IsLittlewoodPaleyCutoff3 η)
    (ξ : Vec3) (w : ℕ → ℝ) :
    Summable (fun k : ℕ => w k * (lpMultiplier3 η k ξ) ^ 2) := by
  obtain ⟨M, hM⟩ := exists_nat_gt ‖ξ‖
  refine summable_of_ne_finset_zero (s := Finset.range (M + 1)) fun k hk => ?_
  simp only [Finset.mem_range, not_lt] at hk
  cases k with
  | zero => omega
  | succ m =>
    have hm : M ≤ m := by omega
    have hle : ‖ξ‖ ≤ (2 : ℝ) ^ m := by
      have h1 : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast (Nat.lt_two_pow_self : M < 2 ^ M)
      have h2 : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ one_le_two hm
      linarith
    rw [lpMultiplier3_succ_eq_zero_of_le hη m hle]
    ring

/-- At most two adjacent dyadic multipliers `m_k(ξ)` can be nonzero at any frequency `ξ ∈ ℝ³`, so
`1 = (∑_k m_k(ξ))² ≤ 2 ∑_k m_k(ξ)²` everywhere on `ℝ³`. -/
lemma one_le_two_tsum_sq_lpMultiplier3 {η : Vec3 → ℝ} (hη : IsLittlewoodPaleyCutoff3 η)
    (ξ : Vec3) :
    (1 : ℝ) ≤ 2 * ∑' k : ℕ, (lpMultiplier3 η k ξ) ^ 2 := by
  have hsumm : Summable (fun k : ℕ => (lpMultiplier3 η k ξ) ^ 2) := by
    simpa only [one_mul] using summable_mul_lpMultiplier3_sq hη ξ (fun _ => 1)
  rcases lt_or_ge ‖ξ‖ 1 with hlt1 | hge1
  · have hm0 : lpMultiplier3 η 0 ξ = 1 := hη.eq_one_of_le_one ξ (le_of_lt hlt1)
    have hle : (lpMultiplier3 η 0 ξ) ^ 2 ≤ ∑' k : ℕ, (lpMultiplier3 η k ξ) ^ 2 :=
      hsumm.le_tsum 0 fun k _ => sq_nonneg _
    rw [hm0] at hle
    linarith
  · obtain ⟨m, hlo, hhi⟩ : ∃ m : ℕ, (2 : ℝ) ^ m ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (m + 1) := by
      obtain ⟨K, hK⟩ := exists_nat_gt ‖ξ‖
      have hltK : ‖ξ‖ < (2 : ℝ) ^ K := by
        have h2K : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast (Nat.lt_two_pow_self : K < 2 ^ K)
        linarith
      have hrec : ∀ N : ℕ, (1 : ℝ) ≤ ‖ξ‖ → ‖ξ‖ < (2 : ℝ) ^ N →
          ∃ j : ℕ, (2 : ℝ) ^ j ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (j + 1) := by
        intro N
        induction N with
        | zero => intro a b; simp at b; linarith
        | succ M ih =>
          intro a b
          by_cases hmid : ‖ξ‖ < (2 : ℝ) ^ M
          · exact ih a hmid
          · exact ⟨M, le_of_not_gt hmid, b⟩
      exact hrec K hge1 hltK
    have hsum_two : lpMultiplier3 η m ξ + lpMultiplier3 η (m + 1) ξ = 1 := by
      have htot := sum_lpMultiplier3 η (m + 1) ξ
      have hrhs : η (((2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ))) • ξ) = 1 := by
        apply hη.eq_one_of_le_one
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)]
        calc (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ)) * ‖ξ‖
            ≤ (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (m + 1) :=
              mul_le_mul_of_nonneg_left (le_of_lt hhi) (Real.rpow_nonneg zero_le_two _)
          _ = 1 := by
              rw [← Real.rpow_natCast (2 : ℝ) (m + 1), ← Real.rpow_add zero_lt_two,
                neg_add_cancel, Real.rpow_zero]
      rw [hrhs] at htot
      rw [Finset.sum_range_succ, Finset.sum_range_succ] at htot
      have hlow_zero : ∑ k ∈ Finset.range m, lpMultiplier3 η k ξ = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [Finset.mem_range] at hk
        apply lpMultiplier3_eq_zero_of_two_pow_le hη k
        exact le_trans (pow_le_pow_right₀ one_le_two hk) hlo
      rw [hlow_zero, zero_add] at htot
      exact htot
    have hpair_le : (lpMultiplier3 η m ξ) ^ 2 + (lpMultiplier3 η (m + 1) ξ) ^ 2 ≤
        ∑' k : ℕ, (lpMultiplier3 η k ξ) ^ 2 := by
      have hpair_eq : (lpMultiplier3 η m ξ) ^ 2 + (lpMultiplier3 η (m + 1) ξ) ^ 2 =
          ∑ k ∈ ({m, m + 1} : Finset ℕ), (lpMultiplier3 η k ξ) ^ 2 := by
        rw [Finset.sum_pair (Nat.ne_of_lt (Nat.lt_succ_self m))]
      rw [hpair_eq]
      exact hsumm.sum_le_tsum ({m, m + 1} : Finset ℕ) fun k _ => sq_nonneg _
    have hcs : (1 : ℝ) ≤ 2 * ((lpMultiplier3 η m ξ) ^ 2 + (lpMultiplier3 η (m + 1) ξ) ^ 2) := by
      nlinarith [sq_nonneg (lpMultiplier3 η m ξ - lpMultiplier3 η (m + 1) ξ), hsum_two]
    linarith

/-! ### 2. `L²`-Plancherel stability of `lpShellL2Norm3` and `H^s ↔ B^s_{2,1}` embeddings -/

lemma continuous_lpMultiplier3 {η : Vec3 → ℝ} (hη : IsLittlewoodPaleyCutoff3 η) (k : ℕ) :
    Continuous (fun ξ : Vec3 => lpMultiplier3 η k ξ) := by
  cases k with
  | zero => exact hη.contDiff.continuous
  | succ m =>
    have hc1 : Continuous (fun ξ : Vec3 => ((2 : ℝ) ^ (-(m + 1 : ℝ))) • ξ) :=
      (continuous_const : Continuous fun _ : Vec3 => (2 : ℝ) ^ (-(m + 1 : ℝ))).smul continuous_id
    have hc2 : Continuous (fun ξ : Vec3 => ((2 : ℝ) ^ (-(m : ℝ))) • ξ) :=
      (continuous_const : Continuous fun _ : Vec3 => (2 : ℝ) ^ (-(m : ℝ))).smul continuous_id
    exact (hη.contDiff.continuous.comp hc1).sub (hη.contDiff.continuous.comp hc2)

lemma l2Fourier3_sub_ae {f g : Vec3 → ℝ}
    (hf : MemLp f 2 (volume : Measure Vec3))
    (hg : MemLp g 2 (volume : Measure Vec3)) :
    ∀ᵐ ξ : Vec3 ∂volume,
      l2Fourier3 (fun x => f x - g x) ξ = l2Fourier3 f ξ - l2Fourier3 g ξ := by
  have hfg : MemLp (fun x => f x - g x) 2 (volume : Measure Vec3) := hf.sub hg
  rw [l2Fourier3_eq_of_memLp hfg, l2Fourier3_eq_of_memLp hf, l2Fourier3_eq_of_memLp hg]
  let hfC : MemLp (fun x : Vec3 => (f x : ℂ)) 2 volume := Complex.ofRealCLM.comp_memLp' hf
  let hgC : MemLp (fun x : Vec3 => (g x : ℂ)) 2 volume := Complex.ofRealCLM.comp_memLp' hg
  let hfgC : MemLp (fun x : Vec3 => ((f x - g x : ℝ) : ℂ)) 2 volume :=
    Complex.ofRealCLM.comp_memLp' hfg
  have htoLp : hfgC.toLp (fun x : Vec3 => ((f x - g x : ℝ) : ℂ)) =
      hfC.toLp (fun x : Vec3 => (f x : ℂ)) - hgC.toLp (fun x : Vec3 => (g x : ℂ)) := by
    rw [Lp.ext_iff]
    filter_upwards [hfgC.coeFn_toLp, Lp.coeFn_sub (hfC.toLp _) (hgC.toLp _),
      hfC.coeFn_toLp, hgC.coeFn_toLp] with x hx1 hx2 hx3 hx4
    rw [hx1, hx2, Pi.sub_apply, hx3, hx4]
    push_cast
    rfl
  have hfour : (𝓕 (hfgC.toLp _) : L2Vec3C) =
      (𝓕 (hfC.toLp _) : L2Vec3C) - (𝓕 (hgC.toLp _) : L2Vec3C) := by
    rw [htoLp]
    exact (Lp.fourierTransformₗᵢ Vec3 ℂ).map_sub _ _
  filter_upwards [hfour ▸ Lp.coeFn_sub (𝓕 (hfC.toLp _) : L2Vec3C) (𝓕 (hgC.toLp _) : L2Vec3C)]
    with ξ hξ
  exact hξ

lemma lpShellL2Norm3_nonneg (η : Vec3 → ℝ) (k : ℕ) (f : Vec3 → ℝ) :
    0 ≤ lpShellL2Norm3 η k f :=
  Real.sqrt_nonneg _

lemma integrable_lpMultiplier3_sq_mul_fourier {η : Vec3 → ℝ} (hη : IsLittlewoodPaleyCutoff3 η)
    (k : ℕ) (f : Vec3 → ℝ) :
    Integrable (fun ξ : Vec3 => (lpMultiplier3 η k ξ) ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2) volume := by
  have hmeas : AEStronglyMeasurable (fun ξ : Vec3 => (lpMultiplier3 η k ξ) ^ 2) volume :=
    ((continuous_lpMultiplier3 hη k).pow 2).aestronglyMeasurable
  exact (integrable_norm_sq_l2Fourier3 f).bdd_mul (c := 1) hmeas
    (Eventually.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact lpMultiplier3_sq_le_one hη k ξ)

lemma lpShellL2Norm3_sq_eq {η : Vec3 → ℝ} (_hη : IsLittlewoodPaleyCutoff3 η)
    (k : ℕ) (f : Vec3 → ℝ) :
    (lpShellL2Norm3 η k f) ^ 2 =
      ∫ ξ : Vec3, (lpMultiplier3 η k ξ) ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2 := by
  unfold lpShellL2Norm3
  exact Real.sq_sqrt (integral_nonneg fun ξ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

lemma lpShellL2Norm3_le_l2Norm {η : Vec3 → ℝ} (hη : IsLittlewoodPaleyCutoff3 η)
    (k : ℕ) {f : Vec3 → ℝ} (hf : MemLp f 2 (volume : Measure Vec3)) :
    lpShellL2Norm3 η k f ≤ Real.sqrt (∫ x : Vec3, (f x) ^ 2) := by
  rw [← integral_norm_sq_l2Fourier3 hf]
  apply Real.sqrt_le_sqrt
  apply integral_mono (integrable_lpMultiplier3_sq_mul_fourier hη k f)
    (integrable_norm_sq_l2Fourier3 f)
  intro ξ
  calc (lpMultiplier3 η k ξ) ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2
      ≤ 1 * ‖l2Fourier3 f ξ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (lpMultiplier3_sq_le_one hη k ξ) (sq_nonneg _)
    _ = ‖l2Fourier3 f ξ‖ ^ 2 := one_mul _

lemma lpShellL2Norm3_sub_le {η : Vec3 → ℝ} (hη : IsLittlewoodPaleyCutoff3 η)
    (k : ℕ) {f g : Vec3 → ℝ}
    (hf : MemLp f 2 (volume : Measure Vec3))
    (hg : MemLp g 2 (volume : Measure Vec3)) :
    |lpShellL2Norm3 η k f - lpShellL2Norm3 η k g| ≤
      lpShellL2Norm3 η k (fun x => f x - g x) := by
  have hm_meas : AEStronglyMeasurable (fun ξ : Vec3 => (lpMultiplier3 η k ξ : ℂ)) volume :=
    (Complex.continuous_ofReal.comp (continuous_lpMultiplier3 hη k)).aestronglyMeasurable
  have hmem : ∀ h : Vec3 → ℝ,
      MemLp (fun ξ : Vec3 => (lpMultiplier3 η k ξ : ℂ) * l2Fourier3 h ξ) 2 volume := by
    intro h
    apply (memLp_two_iff_integrable_sq_norm
      (hm_meas.mul (memLp_l2Fourier3 h).aestronglyMeasurable)).mpr
    refine (integrable_lpMultiplier3_sq_mul_fourier hη k h).congr (Eventually.of_forall fun ξ => ?_)
    dsimp only [Pi.mul_apply]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  let mf := hmem f
  let mg := hmem g
  let mfg := hmem (fun x => f x - g x)
  have hnorm_eq : ∀ (h : Vec3 → ℝ)
      (mh : MemLp (fun ξ : Vec3 => (lpMultiplier3 η k ξ : ℂ) * l2Fourier3 h ξ) 2 volume),
      lpShellL2Norm3 η k h = ‖mh.toLp _‖ := by
    intro h mh
    have hsq := norm_sq_L2Vec3C (mh.toLp _)
    have hint_eq : (∫ ξ : Vec3, ‖(mh.toLp _) ξ‖ ^ 2) =
        ∫ ξ : Vec3, (lpMultiplier3 η k ξ) ^ 2 * ‖l2Fourier3 h ξ‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [mh.coeFn_toLp] with ξ hξ
      rw [hξ, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hint_eq] at hsq
    unfold lpShellL2Norm3
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hsub_lp : mfg.toLp _ = mf.toLp _ - mg.toLp _ := by
    rw [Lp.ext_iff]
    filter_upwards [mfg.coeFn_toLp, Lp.coeFn_sub (mf.toLp _) (mg.toLp _),
      mf.coeFn_toLp, mg.coeFn_toLp, l2Fourier3_sub_ae hf hg] with ξ h1 h2 h3 h4 h5
    rw [h1, h2, Pi.sub_apply, h3, h4, h5, mul_sub]
  rw [hnorm_eq f mf, hnorm_eq g mg, hnorm_eq (fun x => f x - g x) mfg, hsub_lp]
  exact abs_norm_sub_norm_le (mf.toLp _) (mg.toLp _)

private lemma summable_sq_of_nonneg_summable {a : ℕ → ℝ}
    (ha_nn : ∀ k : ℕ, 0 ≤ a k) (ha_summ : Summable a) :
    Summable (fun k : ℕ => (a k) ^ 2) := by
  have hev : ∀ᶠ k in atTop, a k ≤ 1 :=
    ha_summ.tendsto_atTop_zero.eventually (ge_mem_nhds zero_lt_one)
  rw [eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  rw [← summable_nat_add_iff K]
  refine Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => ?_)
    ((summable_nat_add_iff K).mpr ha_summ)
  have hle1 := hK (j + K) (Nat.le_add_left K j)
  nlinarith [ha_nn (j + K)]

private lemma integrable_hsWeight_of_summable_B22 {η : Vec3 → ℝ} (hη : IsLittlewoodPaleyCutoff3 η)
    {s : ℝ} (hs : 0 ≤ s) {f : Vec3 → ℝ}
    (hf_B22 : Summable (fun k : ℕ => (2 : ℝ) ^ (2 * s * (k : ℝ)) * (lpShellL2Norm3 η k f) ^ 2)) :
    Integrable (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 2) ^ s * ‖l2Fourier3 f ξ‖ ^ 2) volume := by
  have hmeas_g :
      AEStronglyMeasurable (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 2) ^ s * ‖l2Fourier3 f ξ‖ ^ 2) volume := by
    have h1_pos : ∀ ξ : Vec3, 0 < ((1 : ℝ) + ‖ξ‖ ^ 2) := fun ξ => by linarith [sq_nonneg ‖ξ‖]
    have hcont : Continuous (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 2) ^ s) :=
      (continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ =>
        Or.inl (ne_of_gt (by dsimp only [Pi.add_apply, Pi.pow_apply]; exact h1_pos ξ))
    exact hcont.aestronglyMeasurable.mul ((memLp_l2Fourier3 f).aestronglyMeasurable.norm.pow 2)
  refine ⟨hmeas_g, ?_⟩
  change (∫⁻ ξ : Vec3, ‖(1 + ‖ξ‖ ^ 2) ^ s * ‖l2Fourier3 f ξ‖ ^ 2‖ₑ ∂volume) < ⊤
  have hshell_bound : ∀ (k : ℕ) (ξ : Vec3),
      (1 + ‖ξ‖ ^ 2) ^ s * (lpMultiplier3 η k ξ) ^ 2 ≤
        (5 : ℝ) ^ s * ((2 : ℝ) ^ (2 * s * (k : ℝ)) * (lpMultiplier3 η k ξ) ^ 2) := by
    intro k ξ
    by_cases hlt : ‖ξ‖ < (2 : ℝ) ^ (k + 1)
    · have h1 : 1 + ‖ξ‖ ^ 2 ≤ 5 * ((2 : ℝ) ^ k) ^ 2 := by
        have hsq : ‖ξ‖ ^ 2 ≤ ((2 : ℝ) ^ (k + 1)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg ξ) (le_of_lt hlt) 2
        have hpow1 : (1 : ℝ) ≤ ((2 : ℝ) ^ k) ^ 2 :=
          one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
        have hpow2 : ((2 : ℝ) ^ (k + 1)) ^ 2 = 4 * ((2 : ℝ) ^ k) ^ 2 := by
          rw [pow_succ]; ring
        linarith
      have hrpow : (1 + ‖ξ‖ ^ 2) ^ s ≤ (5 : ℝ) ^ s * (2 : ℝ) ^ (2 * s * (k : ℝ)) := by
        calc (1 + ‖ξ‖ ^ 2) ^ s
            ≤ (5 * ((2 : ℝ) ^ k) ^ 2) ^ s := Real.rpow_le_rpow (by positivity) h1 hs
          _ = (5 : ℝ) ^ s * (((2 : ℝ) ^ k) ^ 2) ^ s :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ = (5 : ℝ) ^ s * (2 : ℝ) ^ (2 * s * (k : ℝ)) := by
              congr 1
              rw [← pow_mul, ← Real.rpow_natCast (2 : ℝ) (k * 2), ← Real.rpow_mul zero_le_two]
              congr 1; push_cast; ring
      calc (1 + ‖ξ‖ ^ 2) ^ s * (lpMultiplier3 η k ξ) ^ 2
          ≤ ((5 : ℝ) ^ s * (2 : ℝ) ^ (2 * s * (k : ℝ))) * (lpMultiplier3 η k ξ) ^ 2 :=
            mul_le_mul_of_nonneg_right hrpow (sq_nonneg _)
        _ = (5 : ℝ) ^ s * ((2 : ℝ) ^ (2 * s * (k : ℝ)) * (lpMultiplier3 η k ξ) ^ 2) :=
            mul_assoc _ _ _
    · rw [lpMultiplier3_eq_zero_of_two_pow_le hη k (le_of_not_gt hlt)]
      simp
  have hpw_enn : ∀ ξ : Vec3,
      ‖(1 + ‖ξ‖ ^ 2) ^ s * ‖l2Fourier3 f ξ‖ ^ 2‖ₑ ≤
        ENNReal.ofReal (2 * (5 : ℝ) ^ s) *
          ∑' k : ℕ,
            ENNReal.ofReal
              ((2 : ℝ) ^ (2 * s * (k : ℝ)) *
                ((lpMultiplier3 η k ξ) ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2)) := by
    intro ξ
    have hnn : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ s * ‖l2Fourier3 f ξ‖ ^ 2 :=
      mul_nonneg (Real.rpow_nonneg (by positivity) s) (sq_nonneg _)
    rw [← ofReal_norm, Real.norm_of_nonneg hnn]
    have h1 := one_le_two_tsum_sq_lpMultiplier3 hη ξ
    have hfin_supp : Summable (fun k : ℕ => (lpMultiplier3 η k ξ) ^ 2) := by
      simpa only [one_mul] using summable_mul_lpMultiplier3_sq hη ξ (fun _ => 1)
    have hfin_supp2 :
        Summable (fun k : ℕ =>
          (2 : ℝ) ^ (2 * s * (k : ℝ)) *
            ((lpMultiplier3 η k ξ) ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2)) := by
      refine (summable_mul_lpMultiplier3_sq hη ξ
        (fun k => (2 : ℝ) ^ (2 * s * (k : ℝ)) * ‖l2Fourier3 f ξ‖ ^ 2)).congr fun k => ?_
      ring
    have hreal_le :
        (1 + ‖ξ‖ ^ 2) ^ s * ‖l2Fourier3 f ξ‖ ^ 2 ≤
          (2 * (5 : ℝ) ^ s) *
            ∑' k : ℕ,
              (2 : ℝ) ^ (2 * s * (k : ℝ)) *
                ((lpMultiplier3 η k ξ) ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2) := by
      calc (1 + ‖ξ‖ ^ 2) ^ s * ‖l2Fourier3 f ξ‖ ^ 2
          ≤ ((1 + ‖ξ‖ ^ 2) ^ s * ‖l2Fourier3 f ξ‖ ^ 2) *
              (2 * ∑' k : ℕ, (lpMultiplier3 η k ξ) ^ 2) :=
            le_mul_of_one_le_right hnn h1
        _ = 2 * ∑' k : ℕ,
              ((1 + ‖ξ‖ ^ 2) ^ s * (lpMultiplier3 η k ξ) ^ 2) * ‖l2Fourier3 f ξ‖ ^ 2 := by
            rw [← mul_assoc, mul_comm ((1 + ‖ξ‖ ^ 2) ^ s * ‖l2Fourier3 f ξ‖ ^ 2) 2, mul_assoc]
            congr 1
            rw [← tsum_mul_left]
            exact tsum_congr fun k => by ring
        _ ≤ 2 * ∑' k : ℕ,
              ((5 : ℝ) ^ s * ((2 : ℝ) ^ (2 * s * (k : ℝ)) * (lpMultiplier3 η k ξ) ^ 2)) *
                ‖l2Fourier3 f ξ‖ ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ zero_le_two
            refine Summable.tsum_le_tsum (fun k =>
              mul_le_mul_of_nonneg_right (hshell_bound k ξ) (sq_nonneg _)) ?_ ?_
            · exact (hfin_supp.mul_left ((1 + ‖ξ‖ ^ 2) ^ s)).mul_right (‖l2Fourier3 f ξ‖ ^ 2)
            · refine (hfin_supp2.mul_left ((5 : ℝ) ^ s)).congr fun k => ?_
              ring
        _ = (2 * (5 : ℝ) ^ s) *
              ∑' k : ℕ,
                (2 : ℝ) ^ (2 * s * (k : ℝ)) *
                  ((lpMultiplier3 η k ξ) ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2) := by
            rw [mul_assoc]
            congr 1
            rw [← tsum_mul_left]
            exact tsum_congr fun k => by ring
    calc ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s * ‖l2Fourier3 f ξ‖ ^ 2)
        ≤ ENNReal.ofReal ((2 * (5 : ℝ) ^ s) *
            ∑' k : ℕ,
              (2 : ℝ) ^ (2 * s * (k : ℝ)) *
                ((lpMultiplier3 η k ξ) ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2)) :=
          ENNReal.ofReal_le_ofReal hreal_le
      _ = ENNReal.ofReal (2 * (5 : ℝ) ^ s) *
            ENNReal.ofReal (∑' k : ℕ,
              (2 : ℝ) ^ (2 * s * (k : ℝ)) *
                ((lpMultiplier3 η k ξ) ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2)) :=
          ENNReal.ofReal_mul (by positivity)
      _ = ENNReal.ofReal (2 * (5 : ℝ) ^ s) *
            ∑' k : ℕ,
              ENNReal.ofReal ((2 : ℝ) ^ (2 * s * (k : ℝ)) *
                ((lpMultiplier3 η k ξ) ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2)) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hfin_supp2]
  have haemeas_term : ∀ k : ℕ,
      AEMeasurable (fun ξ : Vec3 =>
        ENNReal.ofReal ((2 : ℝ) ^ (2 * s * (k : ℝ)) *
          ((lpMultiplier3 η k ξ) ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2))) volume := fun k =>
    (((integrable_lpMultiplier3_sq_mul_fourier hη k f).const_mul
      ((2 : ℝ) ^ (2 * s * (k : ℝ)))).aestronglyMeasurable.aemeasurable).ennreal_ofReal
  calc (∫⁻ ξ : Vec3, ‖(1 + ‖ξ‖ ^ 2) ^ s * ‖l2Fourier3 f ξ‖ ^ 2‖ₑ ∂volume)
      ≤ ∫⁻ ξ : Vec3,
          ENNReal.ofReal (2 * (5 : ℝ) ^ s) *
            ∑' k : ℕ,
              ENNReal.ofReal ((2 : ℝ) ^ (2 * s * (k : ℝ)) *
                ((lpMultiplier3 η k ξ) ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2)) ∂volume :=
        lintegral_mono hpw_enn
    _ = ENNReal.ofReal (2 * (5 : ℝ) ^ s) *
          ∑' k : ℕ,
            ∫⁻ ξ : Vec3,
              ENNReal.ofReal ((2 : ℝ) ^ (2 * s * (k : ℝ)) *
                ((lpMultiplier3 η k ξ) ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2)) ∂volume := by
        rw [lintegral_const_mul'' _ (AEMeasurable.tsum haemeas_term),
          lintegral_tsum haemeas_term]
    _ = ENNReal.ofReal (2 * (5 : ℝ) ^ s) *
          ENNReal.ofReal
            (∑' k : ℕ, (2 : ℝ) ^ (2 * s * (k : ℝ)) * (lpShellL2Norm3 η k f) ^ 2) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hf_B22]
        congr 1
        refine tsum_congr fun k => ?_
        have hint_k := (integrable_lpMultiplier3_sq_mul_fourier hη k f).const_mul
          ((2 : ℝ) ^ (2 * s * (k : ℝ)))
        rw [← ofReal_integral_eq_lintegral_ofReal hint_k
          (Eventually.of_forall fun ξ => by positivity)]
        rw [integral_const_mul, ← lpShellL2Norm3_sq_eq hη k f]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Continuous embedding `B^s_{2,1}(ℝ³) ↪ H^s(ℝ³)` for all `s ≥ 0`. -/
theorem memHs_3_of_memBesovB21_3 {η : Vec3 → ℝ} (hη : IsLittlewoodPaleyCutoff3 η)
    {s : ℝ} (hs : 0 ≤ s) {f : Vec3 → ℝ} (hf : MemBesovB21_3 η s f) :
    MemHs_3 s f := by
  refine ⟨hf.1, integrable_hsWeight_of_summable_B22 hη hs ?_⟩
  have hsq := summable_sq_of_nonneg_summable
    (fun k => mul_nonneg (Real.rpow_nonneg zero_le_two _) (lpShellL2Norm3_nonneg η k f)) hf.2
  refine hsq.congr fun k => ?_
  rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (s * (k : ℝ))) 2, ← Real.rpow_mul zero_le_two]
  congr 2; push_cast; ring

/-- Continuous embedding `H^s(ℝ³) ↪ B^{s₀}_{2,1}(ℝ³)` whenever `0 ≤ s₀ < s`. -/
theorem memBesovB21_3_of_memHs_3 {η : Vec3 → ℝ} (hη : IsLittlewoodPaleyCutoff3 η)
    {s₀ s : ℝ} (_hs₀ : 0 ≤ s₀) (hss : s₀ < s) {f : Vec3 → ℝ} (hf : MemHs_3 s f) :
    MemBesovB21_3 η s₀ f := by
  have hs_nonneg : 0 ≤ s := le_of_lt (lt_of_le_of_lt _hs₀ hss)
  refine ⟨hf.1, ?_⟩
  have hshell_le : ∀ k : ℕ,
      (2 : ℝ) ^ (s * (k : ℝ)) * lpShellL2Norm3 η k f ≤ (2 : ℝ) ^ s * hsNorm3 s f := by
    intro k
    have hsq_le :
        ((2 : ℝ) ^ (s * (k : ℝ))) ^ 2 * (lpShellL2Norm3 η k f) ^ 2 ≤
          ((2 : ℝ) ^ s) ^ 2 * hsNormSq3 s f := by
      rw [lpShellL2Norm3_sq_eq hη k f, ← integral_const_mul]
      unfold hsNormSq3
      rw [← integral_const_mul]
      apply integral_mono
        ((integrable_lpMultiplier3_sq_mul_fourier hη k f).const_mul _)
        (hf.2.const_mul _)
      intro ξ
      dsimp only
      cases k with
      | zero =>
        simp only [CharP.cast_eq_zero, mul_zero, Real.rpow_zero, one_pow, one_mul]
        have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ s) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ s := by
          have ha : (1 : ℝ) ≤ ((2 : ℝ) ^ s) ^ 2 :=
            one_le_pow₀ (Real.one_le_rpow one_le_two hs_nonneg)
          have hb : (1 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ s :=
            Real.one_le_rpow (by linarith [sq_nonneg ‖ξ‖]) hs_nonneg
          nlinarith
        calc (lpMultiplier3 η 0 ξ) ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2
            ≤ 1 * ‖l2Fourier3 f ξ‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (lpMultiplier3_sq_le_one hη 0 ξ) (sq_nonneg _)
          _ ≤ (((2 : ℝ) ^ s) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ s) * ‖l2Fourier3 f ξ‖ ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          _ = ((2 : ℝ) ^ s) ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ s * ‖l2Fourier3 f ξ‖ ^ 2) :=
              mul_assoc _ _ _
      | succ m =>
        by_cases hle : ‖ξ‖ ≤ (2 : ℝ) ^ m
        · rw [lpMultiplier3_succ_eq_zero_of_le hη m hle]
          have hnn : 0 ≤ ((2 : ℝ) ^ s) ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ s * ‖l2Fourier3 f ξ‖ ^ 2) := by
            positivity
          simpa using hnn
        · have hgt : (2 : ℝ) ^ m < ‖ξ‖ := lt_of_not_ge hle
          have hfreq : ((2 : ℝ) ^ (s * ((m + 1 : ℕ) : ℝ))) ^ 2 ≤
              ((2 : ℝ) ^ s) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ s := by
            have h1 : ((2 : ℝ) ^ m) ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := by
              have hsq : ((2 : ℝ) ^ m) ^ 2 ≤ ‖ξ‖ ^ 2 :=
                pow_le_pow_left₀ (by positivity) (le_of_lt hgt) 2
              linarith
            have hrp : (((2 : ℝ) ^ m) ^ 2) ^ s ≤ (1 + ‖ξ‖ ^ 2) ^ s :=
              Real.rpow_le_rpow (by positivity) h1 hs_nonneg
            have hpow_id :
                ((2 : ℝ) ^ (s * ((m + 1 : ℕ) : ℝ))) ^ 2 =
                  ((2 : ℝ) ^ s) ^ 2 * (((2 : ℝ) ^ m) ^ 2) ^ s := by
              rw [← pow_mul, ← Real.rpow_natCast (2 : ℝ) (m * 2),
                ← Real.rpow_mul zero_le_two,
                ← Real.rpow_natCast ((2 : ℝ) ^ (s * ((m + 1 : ℕ) : ℝ))) 2,
                ← Real.rpow_mul zero_le_two,
                ← Real.rpow_natCast ((2 : ℝ) ^ s) 2,
                ← Real.rpow_mul zero_le_two,
                ← Real.rpow_add zero_lt_two]
              congr 1; push_cast; ring
            rw [hpow_id]
            exact mul_le_mul_of_nonneg_left hrp (sq_nonneg _)
          calc ((2 : ℝ) ^ (s * ((m + 1 : ℕ) : ℝ))) ^ 2 *
                ((lpMultiplier3 η (m + 1) ξ) ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2)
              ≤ ((2 : ℝ) ^ (s * ((m + 1 : ℕ) : ℝ))) ^ 2 * (1 * ‖l2Fourier3 f ξ‖ ^ 2) := by
                apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
                exact mul_le_mul_of_nonneg_right
                  (lpMultiplier3_sq_le_one hη (m + 1) ξ) (sq_nonneg _)
            _ ≤ (((2 : ℝ) ^ s) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ s) * ‖l2Fourier3 f ξ‖ ^ 2 := by
                rw [one_mul]
                exact mul_le_mul_of_nonneg_right hfreq (sq_nonneg _)
            _ = ((2 : ℝ) ^ s) ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ s * ‖l2Fourier3 f ξ‖ ^ 2) :=
                mul_assoc _ _ _
    have hnn_lhs : 0 ≤ (2 : ℝ) ^ (s * (k : ℝ)) * lpShellL2Norm3 η k f :=
      mul_nonneg (Real.rpow_nonneg zero_le_two _) (lpShellL2Norm3_nonneg η k f)
    rw [← Real.sqrt_sq hnn_lhs, mul_pow]
    calc Real.sqrt (((2 : ℝ) ^ (s * (k : ℝ))) ^ 2 * (lpShellL2Norm3 η k f) ^ 2)
        ≤ Real.sqrt (((2 : ℝ) ^ s) ^ 2 * hsNormSq3 s f) := Real.sqrt_le_sqrt hsq_le
      _ = (2 : ℝ) ^ s * hsNorm3 s f := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.rpow_nonneg zero_le_two s)]
          rfl
  let r : ℝ := (2 : ℝ) ^ (-(s - s₀))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
  have hr_lt1 : r < 1 := by
    calc (2 : ℝ) ^ (-(s - s₀)) < (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
      _ = 1 := Real.rpow_zero 2
  have hgeom : Summable (fun k : ℕ => ((2 : ℝ) ^ s * hsNorm3 s f) * r ^ k) :=
    (summable_geometric_of_lt_one (le_of_lt hr_pos) hr_lt1).mul_left _
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (Real.rpow_nonneg zero_le_two _) (lpShellL2Norm3_nonneg η k f))
    (fun k => ?_) hgeom
  have hrk : r ^ k = (2 : ℝ) ^ (-(s - s₀) * (k : ℝ)) := by
    dsimp [r]
    rw [← Real.rpow_natCast _ k, ← Real.rpow_mul zero_le_two]
  have hsplit : (2 : ℝ) ^ (s₀ * (k : ℝ)) =
      (2 : ℝ) ^ (s * (k : ℝ)) * r ^ k := by
    rw [hrk, ← Real.rpow_add zero_lt_two]
    congr 1; ring
  rw [hsplit, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hshell_le k) (pow_nonneg (le_of_lt hr_pos) k)

theorem memSym2BesovB21_3_of_memSym2Hs_3 {η : Vec3 → ℝ} (hη : IsLittlewoodPaleyCutoff3 η)
    {s₀ s : ℝ} (hs₀ : 0 ≤ s₀) (hss : s₀ < s) {T : Sym2Field3} (hT : MemSym2Hs_3 s T) :
    MemSym2BesovB21_3 η s₀ T :=
  fun i j => memBesovB21_3_of_memHs_3 hη hs₀ hss (hT i j)

/-! ### 3. Equivalence with literal Schwartz-completion spaces (Luk–Moschidis Def. 3.8) -/

/-- Every real Schwartz function `φ ∈ 𝓢(ℝ³, ℝ)` belongs to `H^M(ℝ³)` for every `M : ℕ`. -/
lemma memHs_3_schwartz (φ : 𝓢(Vec3, ℝ)) (M : ℕ) :
    MemHs_3 (M : ℝ) φ := by
  have hφ_L2 : MemLp (φ : Vec3 → ℝ) 2 volume := φ.memLp 2 volume
  refine ⟨hφ_L2, ?_⟩
  let φC : 𝓢(Vec3, ℂ) := φ.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
  let Φ : 𝓢(Vec3, ℂ) := 𝓕 φC
  have hfour_ae : ∀ᵐ ξ : Vec3 ∂volume, l2Fourier3 (φ : Vec3 → ℝ) ξ = Φ ξ := by
    rw [l2Fourier3_eq_of_memLp hφ_L2]
    let hφC2 : MemLp (fun x : Vec3 => ((φ x : ℝ) : ℂ)) 2 volume :=
      Complex.ofRealCLM.comp_memLp' hφ_L2
    have htoLp_eq : hφC2.toLp (fun x : Vec3 => ((φ x : ℝ) : ℂ)) = φC.toLp 2 := by
      rw [Lp.ext_iff]
      filter_upwards [hφC2.coeFn_toLp, φC.coeFn_toLp 2 volume] with x hx1 hx2
      rw [hx1, hx2]
      rfl
    rw [htoLp_eq, SchwartzMap.toLp_fourier_eq]
    exact Φ.coeFn_toLp 2 volume
  have hΦ_int :
      Integrable (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 2) ^ (M : ℝ) * ‖Φ ξ‖ ^ 2) volume := by
    let C0 : ℝ := (SchwartzMap.seminorm ℝ 0 0) Φ
    have hC0_nn : 0 ≤ C0 := apply_nonneg _ _
    let dom : Vec3 → ℝ := fun ξ =>
      (2 : ℝ) ^ M * C0 * ‖Φ ξ‖ + (2 : ℝ) ^ M * C0 * (‖ξ‖ ^ (2 * M) * ‖Φ ξ‖)
    have hdom_int : Integrable dom volume :=
      ((Φ.integrable.norm).const_mul _).add
        ((Φ.integrable_pow_mul volume (2 * M)).const_mul _)
    have hmeas :
        AEStronglyMeasurable (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 2) ^ (M : ℝ) * ‖Φ ξ‖ ^ 2) volume := by
      have h1_pos : ∀ ξ : Vec3, 0 < ((1 : ℝ) + ‖ξ‖ ^ 2) := fun ξ => by linarith [sq_nonneg ‖ξ‖]
      have hc : Continuous (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 2) ^ (M : ℝ) * ‖Φ ξ‖ ^ 2) :=
        ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ =>
          Or.inl (ne_of_gt (by dsimp only [Pi.add_apply, Pi.pow_apply]; exact h1_pos ξ))).mul
          (Φ.continuous.norm.pow 2)
      exact hc.aestronglyMeasurable
    refine hdom_int.mono' hmeas (Eventually.of_forall fun ξ => ?_)
    have hnn : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (M : ℝ) * ‖Φ ξ‖ ^ 2 := by positivity
    rw [Real.norm_of_nonneg hnn, Real.rpow_natCast]
    have hpow_le : (1 + ‖ξ‖ ^ 2) ^ M ≤ (2 : ℝ) ^ M * (1 + ‖ξ‖ ^ (2 * M)) := by
      rcases le_or_gt ‖ξ‖ 1 with hle1 | hgt1
      · have h1 : 1 + ‖ξ‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg ξ]
        calc (1 + ‖ξ‖ ^ 2) ^ M ≤ (2 : ℝ) ^ M := pow_le_pow_left₀ (by positivity) h1 M
          _ ≤ (2 : ℝ) ^ M * (1 + ‖ξ‖ ^ (2 * M)) :=
              le_mul_of_one_le_right (by positivity)
                (by linarith [pow_nonneg (norm_nonneg ξ) (2 * M)])
      · have h1 : 1 + ‖ξ‖ ^ 2 ≤ 2 * ‖ξ‖ ^ 2 := by nlinarith
        calc (1 + ‖ξ‖ ^ 2) ^ M ≤ (2 * ‖ξ‖ ^ 2) ^ M := pow_le_pow_left₀ (by positivity) h1 M
          _ = (2 : ℝ) ^ M * ‖ξ‖ ^ (2 * M) := by rw [mul_pow, ← pow_mul, mul_comm 2 M]
          _ ≤ (2 : ℝ) ^ M * (1 + ‖ξ‖ ^ (2 * M)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              linarith
    have hnorm_Φ : ‖Φ ξ‖ ≤ C0 := SchwartzMap.norm_le_seminorm ℝ Φ ξ
    have hsq_Φ : ‖Φ ξ‖ ^ 2 ≤ C0 * ‖Φ ξ‖ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hnorm_Φ (norm_nonneg _)
    calc (1 + ‖ξ‖ ^ 2) ^ M * ‖Φ ξ‖ ^ 2
        ≤ ((2 : ℝ) ^ M * (1 + ‖ξ‖ ^ (2 * M))) * (C0 * ‖Φ ξ‖) :=
          mul_le_mul hpow_le hsq_Φ (sq_nonneg _) (by positivity)
      _ = dom ξ := by dsimp [dom]; ring
  refine hΦ_int.congr ?_
  filter_upwards [hfour_ae] with ξ hξ
  rw [hξ]

private lemma tendsto_lpShellL2Norm3_of_L2_tendsto
    {η : Vec3 → ℝ} (hη : IsLittlewoodPaleyCutoff3 η) (k : ℕ)
    {φ : ℕ → 𝓢(Vec3, ℝ)} {f : Vec3 → ℝ} (hf_L2 : MemLp f 2 volume)
    (hL2_lim : Tendsto (fun n : ℕ => ∫ x : Vec3, (φ n x - f x) ^ 2) atTop (nhds 0)) :
    Tendsto (fun n : ℕ => lpShellL2Norm3 η k (φ n)) atTop (nhds (lpShellL2Norm3 η k f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_zero :
      Tendsto (fun n : ℕ => Real.sqrt (∫ x : Vec3, (φ n x - f x) ^ 2)) atTop (nhds 0) := by
    have hc := Real.continuous_sqrt.continuousAt.tendsto.comp hL2_lim
    simpa only [Function.comp_def, Real.sqrt_zero] using hc
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hsq_zero
  rw [Real.norm_eq_abs]
  exact le_trans
    (lpShellL2Norm3_sub_le hη k ((φ n).memLp 2 volume) hf_L2)
    (lpShellL2Norm3_le_l2Norm hη k (((φ n).memLp 2 volume).sub hf_L2))

/-- Every member of the literal Schwartz-completion space `MemSchwartzCompletionB21_3 η s`
(`arXiv:2204.09855v3`, Definition 3.8(1), `0 ≤ s`) belongs to `MemBesovB21_3 η s`. -/
theorem memBesovB21_3_of_memSchwartzCompletionB21_3
    {η : Vec3 → ℝ} (hη : IsLittlewoodPaleyCutoff3 η)
    {s : ℝ} (hs : 0 ≤ s) {f : Vec3 → ℝ}
    (hf : MemSchwartzCompletionB21_3 η s f) :
    MemBesovB21_3 η s f := by
  rcases hf with ⟨hf_L2, φ, hL2_lim, hcauchy⟩
  refine ⟨hf_L2, ?_⟩
  obtain ⟨N, hN⟩ := hcauchy 1 zero_lt_one
  let M : ℕ := Nat.ceil s + 1
  have hs_lt_M : s < (M : ℝ) := by
    have h1 : s ≤ (Nat.ceil s : ℝ) := Nat.le_ceil s
    dsimp [M]; push_cast; linarith
  have hφ_B21 : ∀ n : ℕ, MemBesovB21_3 η s (φ n) := fun n =>
    memBesovB21_3_of_memHs_3 hη hs hs_lt_M (memHs_3_schwartz (φ n) M)
  have hdiff_B21 : ∀ m n : ℕ,
      MemBesovB21_3 η s (fun x => φ m x - φ n x) := fun m n =>
    memBesovB21_3_of_memHs_3 hη hs hs_lt_M (memHs_3_schwartz (φ m - φ n) M)
  let B : ℝ := besovB21Norm3 η s (φ N) + 1
  have hfin_le : ∀ F : Finset ℕ,
      ∑ k ∈ F, (2 : ℝ) ^ (s * (k : ℝ)) * lpShellL2Norm3 η k f ≤ B := by
    intro F
    have hlim_sum :
        Tendsto (fun n : ℕ => ∑ k ∈ F, (2 : ℝ) ^ (s * (k : ℝ)) * lpShellL2Norm3 η k (φ n))
          atTop (nhds (∑ k ∈ F, (2 : ℝ) ^ (s * (k : ℝ)) * lpShellL2Norm3 η k f)) :=
      tendsto_finsetSum F fun k _ =>
        (tendsto_lpShellL2Norm3_of_L2_tendsto hη k hf_L2 hL2_lim).const_mul _
    refine le_of_tendsto hlim_sum (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
    have htri : ∀ k ∈ F,
        lpShellL2Norm3 η k (φ n) ≤
          lpShellL2Norm3 η k (φ N) + lpShellL2Norm3 η k (fun x => φ n x - φ N x) := by
      intro k _
      have h := lpShellL2Norm3_sub_le hη k ((φ n).memLp 2 volume) ((φ N).memLp 2 volume)
      linarith [(abs_le.mp h).2]
    calc ∑ k ∈ F, (2 : ℝ) ^ (s * (k : ℝ)) * lpShellL2Norm3 η k (φ n)
        ≤ ∑ k ∈ F, (2 : ℝ) ^ (s * (k : ℝ)) *
            (lpShellL2Norm3 η k (φ N) + lpShellL2Norm3 η k (fun x => φ n x - φ N x)) :=
          Finset.sum_le_sum fun k hk =>
            mul_le_mul_of_nonneg_left (htri k hk) (Real.rpow_nonneg zero_le_two _)
      _ = (∑ k ∈ F, (2 : ℝ) ^ (s * (k : ℝ)) * lpShellL2Norm3 η k (φ N)) +
            (∑ k ∈ F, (2 : ℝ) ^ (s * (k : ℝ)) * lpShellL2Norm3 η k (fun x => φ n x - φ N x)) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
      _ ≤ besovB21Norm3 η s (φ N) + besovB21Norm3 η s (fun x => φ n x - φ N x) := by
          apply add_le_add
          · exact (hφ_B21 N).2.sum_le_tsum F fun k _ =>
              mul_nonneg (Real.rpow_nonneg zero_le_two _) (lpShellL2Norm3_nonneg η k _)
          · exact (hdiff_B21 n N).2.sum_le_tsum F fun k _ =>
              mul_nonneg (Real.rpow_nonneg zero_le_two _) (lpShellL2Norm3_nonneg η k _)
      _ ≤ besovB21Norm3 η s (φ N) + 1 := by
          linarith [hN n N hn (le_refl N)]
  exact summable_of_sum_le
    (fun k => mul_nonneg (Real.rpow_nonneg zero_le_two _) (lpShellL2Norm3_nonneg η k f))
    hfin_le

theorem memSym2BesovB21_3_of_memSym2SchwartzCompletionB21_3
    {η : Vec3 → ℝ} (hη : IsLittlewoodPaleyCutoff3 η)
    {s : ℝ} (hs : 0 ≤ s) {T : Sym2Field3}
    (hT : MemSym2SchwartzCompletionB21_3 η s T) :
    MemSym2BesovB21_3 η s T :=
  fun i j => memBesovB21_3_of_memSchwartzCompletionB21_3 hη hs (hT i j)

/-- Every member of the literal Schwartz-completion space `MemSchwartzCompletionB22_3 η s`
(`H^s(ℝ³) := B^s_{2,2}(ℝ³)`, `arXiv:2204.09855v3`, Definition 3.8(1), `0 ≤ s`) belongs to
`MemHs_3 s`. -/
theorem memHs_3_of_memSchwartzCompletionB22_3
    {η : Vec3 → ℝ} (hη : IsLittlewoodPaleyCutoff3 η)
    {s : ℝ} (hs : 0 ≤ s) {f : Vec3 → ℝ}
    (hf : MemSchwartzCompletionB22_3 η s f) :
    MemHs_3 s f := by
  rcases hf with ⟨hf_L2, φ, hL2_lim, hcauchy⟩
  refine ⟨hf_L2, ?_⟩
  obtain ⟨N, hN⟩ := hcauchy 1 zero_lt_one
  let M : ℕ := Nat.ceil s + 1
  have hs_lt_M : s < (M : ℝ) := by
    have h1 : s ≤ (Nat.ceil s : ℝ) := Nat.le_ceil s
    dsimp [M]; push_cast; linarith
  have hB22_summ_of_B21 : ∀ g : Vec3 → ℝ, MemBesovB21_3 η s g →
      Summable (fun k : ℕ => (2 : ℝ) ^ (2 * s * (k : ℝ)) * (lpShellL2Norm3 η k g) ^ 2) := by
    intro g hg
    have hsq := summable_sq_of_nonneg_summable
      (fun k => mul_nonneg (Real.rpow_nonneg zero_le_two _) (lpShellL2Norm3_nonneg η k g)) hg.2
    refine hsq.congr fun k => ?_
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (s * (k : ℝ))) 2, ← Real.rpow_mul zero_le_two]
    congr 2; push_cast; ring
  have hφN_summ :
      Summable (fun k : ℕ => (2 : ℝ) ^ (2 * s * (k : ℝ)) * (lpShellL2Norm3 η k (φ N)) ^ 2) :=
    hB22_summ_of_B21 (φ N) (memBesovB21_3_of_memHs_3 hη hs hs_lt_M (memHs_3_schwartz (φ N) M))
  have hdiff_summ : ∀ n : ℕ,
      Summable (fun k : ℕ =>
        (2 : ℝ) ^ (2 * s * (k : ℝ)) * (lpShellL2Norm3 η k (fun x => φ n x - φ N x)) ^ 2) :=
    fun n => hB22_summ_of_B21 _
      (memBesovB21_3_of_memHs_3 hη hs hs_lt_M (memHs_3_schwartz (φ n - φ N) M))
  let B : ℝ := 2 * besovB22NormSq3 η s (φ N) + 2
  have hf_B22_summ :
      Summable (fun k : ℕ => (2 : ℝ) ^ (2 * s * (k : ℝ)) * (lpShellL2Norm3 η k f) ^ 2) := by
    refine summable_of_sum_le (c := B) (fun k => by positivity) fun F => ?_
    have hlim_sum :
        Tendsto (fun n : ℕ =>
          ∑ k ∈ F, (2 : ℝ) ^ (2 * s * (k : ℝ)) * (lpShellL2Norm3 η k (φ n)) ^ 2)
          atTop
          (nhds (∑ k ∈ F, (2 : ℝ) ^ (2 * s * (k : ℝ)) * (lpShellL2Norm3 η k f) ^ 2)) :=
      tendsto_finsetSum F fun k _ =>
        ((tendsto_lpShellL2Norm3_of_L2_tendsto hη k hf_L2 hL2_lim).pow 2).const_mul _
    refine le_of_tendsto hlim_sum (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
    have hsq_tri : ∀ k ∈ F,
        (lpShellL2Norm3 η k (φ n)) ^ 2 ≤
          2 * (lpShellL2Norm3 η k (φ N)) ^ 2 +
            2 * (lpShellL2Norm3 η k (fun x => φ n x - φ N x)) ^ 2 := by
      intro k _
      have h := lpShellL2Norm3_sub_le hη k ((φ n).memLp 2 volume) ((φ N).memLp 2 volume)
      have hle : lpShellL2Norm3 η k (φ n) ≤
          lpShellL2Norm3 η k (φ N) + lpShellL2Norm3 η k (fun x => φ n x - φ N x) := by
        linarith [(abs_le.mp h).2]
      nlinarith [lpShellL2Norm3_nonneg η k (φ n),
        sq_nonneg (lpShellL2Norm3 η k (φ N) - lpShellL2Norm3 η k (fun x => φ n x - φ N x))]
    calc ∑ k ∈ F, (2 : ℝ) ^ (2 * s * (k : ℝ)) * (lpShellL2Norm3 η k (φ n)) ^ 2
        ≤ ∑ k ∈ F, (2 : ℝ) ^ (2 * s * (k : ℝ)) *
            (2 * (lpShellL2Norm3 η k (φ N)) ^ 2 +
              2 * (lpShellL2Norm3 η k (fun x => φ n x - φ N x)) ^ 2) :=
          Finset.sum_le_sum fun k hk =>
            mul_le_mul_of_nonneg_left (hsq_tri k hk) (Real.rpow_nonneg zero_le_two _)
      _ = 2 * (∑ k ∈ F, (2 : ℝ) ^ (2 * s * (k : ℝ)) * (lpShellL2Norm3 η k (φ N)) ^ 2) +
            2 * (∑ k ∈ F, (2 : ℝ) ^ (2 * s * (k : ℝ)) *
              (lpShellL2Norm3 η k (fun x => φ n x - φ N x)) ^ 2) := by
          have hlin : ∀ k : ℕ,
              (2 : ℝ) ^ (2 * s * (k : ℝ)) *
                (2 * (lpShellL2Norm3 η k (φ N)) ^ 2 +
                  2 * (lpShellL2Norm3 η k (fun x => φ n x - φ N x)) ^ 2) =
              2 * ((2 : ℝ) ^ (2 * s * (k : ℝ)) * (lpShellL2Norm3 η k (φ N)) ^ 2) +
                2 * ((2 : ℝ) ^ (2 * s * (k : ℝ)) *
                  (lpShellL2Norm3 η k (fun x => φ n x - φ N x)) ^ 2) := fun _ => by ring
          simp_rw [hlin, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 2 * besovB22NormSq3 η s (φ N) +
            2 * besovB22NormSq3 η s (fun x => φ n x - φ N x) := by
          apply add_le_add
          · apply mul_le_mul_of_nonneg_left _ zero_le_two
            exact hφN_summ.sum_le_tsum F fun k _ => by positivity
          · apply mul_le_mul_of_nonneg_left _ zero_le_two
            exact (hdiff_summ n).sum_le_tsum F fun k _ => by positivity
      _ ≤ B := by
          have hlt1 := hN n N hn (le_refl N)
          dsimp [B]; linarith
  exact integrable_hsWeight_of_summable_B22 hη hs hf_B22_summ

theorem memSym2Hs_3_of_memSym2SchwartzCompletionB22_3
    {η : Vec3 → ℝ} (hη : IsLittlewoodPaleyCutoff3 η)
    {s : ℝ} (hs : 0 ≤ s) {T : Sym2Field3}
    (hT : MemSym2SchwartzCompletionB22_3 η s T) :
    MemSym2Hs_3 s T :=
  fun i j => memHs_3_of_memSchwartzCompletionB22_3 hη hs (hT i j)

/-! ### 4. Fourier derivative multipliers and `B^{3/2}_{2,1}(ℝ³) ∩ C¹ ↪ C⁰₀(ℝ³)` -/

/-- If `h ∈ C¹(ℝ³) ∩ L²(ℝ³)` satisfies `ξ_a 𝓕 h(ξ) ∈ L²(ℝ³)`, then `∂_a h ∈ L²(ℝ³)` automatically
and `𝓕(∂_a h)(ξ) = (2π i ξ_a) 𝓕 h(ξ)` almost everywhere. -/
lemma memLp_and_l2Fourier3_pderiv3_of_xi_mul_memLp (a : Fin 3) {h : Vec3 → ℝ}
    (hh : ContDiff ℝ 1 h)
    (hh_L2 : MemLp h 2 (volume : Measure Vec3))
    (hxi : MemLp (fun ξ : Vec3 => (ξ a : ℂ) * l2Fourier3 h ξ) 2 (volume : Measure Vec3)) :
    MemLp (pderiv3 a h) 2 (volume : Measure Vec3) ∧
      ∀ᵐ ξ : Vec3 ∂volume,
        l2Fourier3 (pderiv3 a h) ξ =
          (2 * Real.pi * Complex.I * (ξ a : ℂ)) * l2Fourier3 h ξ := by
  let rhs : Vec3 → ℂ := fun ξ => (2 * Real.pi * Complex.I) * ((ξ a : ℂ) * l2Fourier3 h ξ)
  have hrhs_L2 : MemLp rhs 2 volume := hxi.const_mul (2 * Real.pi * Complex.I)
  let w : L2Vec3C := 𝓕⁻ (hrhs_L2.toLp rhs)
  have hfw : (𝓕 w : L2Vec3C) = hrhs_L2.toLp rhs := fourier_fourierInv_eq (hrhs_L2.toLp rhs)
  let hhC : MemLp (fun x : Vec3 => (h x : ℂ)) 2 volume := Complex.ofRealCLM.comp_memLp' hh_L2
  let uh : L2Vec3C := hhC.toLp (fun x : Vec3 => (h x : ℂ))
  have hdh_cont : Continuous (pderiv3 a h) := by
    have hfcd : ContDiff ℝ 0 (fderiv ℝ h) := hh.fderiv_right (m := 0) (by decide)
    exact (ContinuousLinearMap.apply ℝ ℝ (basisVec3 a)).continuous.comp hfcd.continuous
  have hloc_w : LocallyIntegrable (w : Vec3 → ℂ) volume :=
    (Lp.memLp w).locallyIntegrable (by norm_num)
  have hloc_dh : LocallyIntegrable (fun x : Vec3 => (pderiv3 a h x : ℂ)) volume :=
    (Complex.continuous_ofReal.comp hdh_cont).locallyIntegrable
  have hae_eq : ∀ᵐ x : Vec3 ∂volume,
      ((w : Vec3 → ℂ) - fun y : Vec3 => (pderiv3 a h y : ℂ)) x = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (hloc_w.sub hloc_dh)
    intro g hg_smooth hg_cpt
    have hg_cd1 : ContDiff ℝ 1 g := (contDiff_infty.mp hg_smooth) 1
    have hg_L2 : MemLp g 2 volume := (hg_cpt.toSchwartzMap hg_smooth).memLp 2 volume
    have hdg_smooth : ContDiff ℝ (⊤ : ℕ∞) (pderiv3 a g) := by
      rw [contDiff_infty]
      intro m
      have hgm : ContDiff ℝ ((m : ℕ∞ω) + 1) g := by
        exact_mod_cast (contDiff_infty.mp hg_smooth) (m + 1)
      have hfcd : ContDiff ℝ m (fderiv ℝ g) := hgm.fderiv_right le_rfl
      exact (((ContinuousLinearMap.apply ℝ ℝ (basisVec3 a)).contDiff :
        ContDiff ℝ (⊤ : ℕ∞) _).of_le (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))).comp hfcd
    have hdg_cont : Continuous (pderiv3 a g) := hdg_smooth.continuous
    have hdg_cpt : HasCompactSupport (pderiv3 a g) := by
      refine HasCompactSupport.intro hg_cpt.isCompact fun x hx => ?_
      have hzero_nhds : g =ᶠ[nhds x] 0 := by
        rw [Filter.EventuallyEq, eventually_nhds_iff]
        exact ⟨(tsupport g)ᶜ, fun y hy => image_eq_zero_of_notMem_tsupport hy,
          isOpen_compl_iff.mpr hg_cpt.isCompact.isClosed, hx⟩
      simp [pderiv3, hzero_nhds.fderiv_eq]
    have hdg_L2 : MemLp (pderiv3 a g) 2 volume := (hdg_cpt.toSchwartzMap hdg_smooth).memLp 2 volume
    let hgC : MemLp (fun x : Vec3 => (g x : ℂ)) 2 volume := Complex.ofRealCLM.comp_memLp' hg_L2
    let hdgC : MemLp (fun x : Vec3 => (pderiv3 a g x : ℂ)) 2 volume :=
      Complex.ofRealCLM.comp_memLp' hdg_L2
    let ug : L2Vec3C := hgC.toLp (fun x : Vec3 => (g x : ℂ))
    let udg : L2Vec3C := hdgC.toLp (fun x : Vec3 => (pderiv3 a g x : ℂ))
    have h1 : (∫ x : Vec3, g x • (w : Vec3 → ℂ) x) = inner ℂ ug w := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hgC.coeFn_toLp] with x hx
      change g x • (w : Vec3 → ℂ) x = inner ℂ (((hgC.toLp _) : Vec3 → ℂ) x) ((w : Vec3 → ℂ) x)
      rw [hx, RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul, mul_comm]
    have h2 : inner ℂ ug w = -inner ℂ udg uh := by
      rw [← Lp.inner_fourier_eq ug w, ← Lp.inner_fourier_eq udg uh, hfw]
      rw [L2.inner_def, L2.inner_def, ← integral_neg]
      have hfg_ae := l2Fourier3_pderiv3_ae a hg_cd1 hg_L2 hdg_L2
      refine integral_congr_ae ?_
      filter_upwards [hrhs_L2.coeFn_toLp, hfg_ae] with ξ hrhs hfdg
      have hfug : ((𝓕 ug : L2Vec3C) : Vec3 → ℂ) ξ = l2Fourier3 g ξ := by
        rw [l2Fourier3_eq_of_memLp hg_L2]
      have hfudg : ((𝓕 udg : L2Vec3C) : Vec3 → ℂ) ξ = l2Fourier3 (pderiv3 a g) ξ := by
        rw [l2Fourier3_eq_of_memLp hdg_L2]
      have hfuh : ((𝓕 uh : L2Vec3C) : Vec3 → ℂ) ξ = l2Fourier3 h ξ := by
        rw [l2Fourier3_eq_of_memLp hh_L2]
      change inner ℂ (((𝓕 ug : L2Vec3C) : Vec3 → ℂ) ξ) (((hrhs_L2.toLp rhs) : Vec3 → ℂ) ξ) =
        -inner ℂ (((𝓕 udg : L2Vec3C) : Vec3 → ℂ) ξ) (((𝓕 uh : L2Vec3C) : Vec3 → ℂ) ξ)
      rw [hfug, hrhs, hfudg, hfuh, hfdg]
      dsimp only [rhs]
      simp only [RCLike.inner_apply, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
      ring
    have h3 : -inner ℂ udg uh = ∫ x : Vec3, g x • (pderiv3 a h x : ℂ) := by
      rw [L2.inner_def, ← integral_neg]
      have hfderiv_gC : ∀ x : Vec3,
          fderiv ℝ (fun y : Vec3 => (g y : ℂ)) x (basisVec3 a) = (pderiv3 a g x : ℂ) := by
        intro x
        change fderiv ℝ (Complex.ofRealCLM ∘ g) x (basisVec3 a) = _
        rw [(Complex.ofRealCLM.hasFDerivAt.comp x
          (hg_cd1.differentiable one_ne_zero x).hasFDerivAt).fderiv]
        rfl
      have hint_lhs : (∫ x : Vec3, -inner ℂ (udg x) (uh x)) =
          -∫ x : Vec3, (fderiv ℝ (fun y : Vec3 => (g y : ℂ)) x (basisVec3 a)) * (h x : ℂ) := by
        rw [integral_neg]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [hdgC.coeFn_toLp, hhC.coeFn_toLp] with x h1x h2x
        change inner ℂ (((hdgC.toLp _) : Vec3 → ℂ) x) (((hhC.toLp _) : Vec3 → ℂ) x) = _
        rw [h1x, h2x, hfderiv_gC x, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
      have hfderiv_hC : ∀ x : Vec3,
          fderiv ℝ (fun y : Vec3 => (h y : ℂ)) x (basisVec3 a) = (pderiv3 a h x : ℂ) := by
        intro x
        change fderiv ℝ (Complex.ofRealCLM ∘ h) x (basisVec3 a) = _
        rw [(Complex.ofRealCLM.hasFDerivAt.comp x
          (hh.differentiable one_ne_zero x).hasFDerivAt).fderiv]
        rfl
      have hint_fg : Integrable (fun x : Vec3 => (g x : ℂ) * (h x : ℂ)) volume :=
        hgC.integrable_mul hhC
      have hint_f'g : Integrable
          (fun x : Vec3 => fderiv ℝ (fun y : Vec3 => (g y : ℂ)) x (basisVec3 a) * (h x : ℂ))
          volume := by
        simp_rw [hfderiv_gC]
        exact hdgC.integrable_mul hhC
      have hint_fg' : Integrable
          (fun x : Vec3 => (g x : ℂ) * fderiv ℝ (fun y : Vec3 => (h y : ℂ)) x (basisVec3 a))
          volume := by
        refine (hloc_dh.integrable_smul_left_of_hasCompactSupport hg_smooth.continuous
          hg_cpt).congr (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [hfderiv_hC x, Complex.real_smul]
      have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        hint_f'g hint_fg' hint_fg
        (fun x _ => Complex.ofRealCLM.differentiableAt.comp x
          (hg_cd1.differentiable one_ne_zero x))
        (fun x _ => Complex.ofRealCLM.differentiableAt.comp x
          (hh.differentiable one_ne_zero x))
      rw [hint_lhs, hibp.symm]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [hfderiv_hC x, Complex.real_smul]
    have hsub :
        (fun x : Vec3 => g x • ((w : Vec3 → ℂ) - fun y : Vec3 => (pderiv3 a h y : ℂ)) x) =
          fun x : Vec3 => g x • (w : Vec3 → ℂ) x - g x • (pderiv3 a h x : ℂ) := by
      ext x; simp [Pi.sub_apply, smul_sub]
    have hint1 : Integrable (fun x : Vec3 => g x • (w : Vec3 → ℂ) x) volume :=
      hloc_w.integrable_smul_left_of_hasCompactSupport hg_smooth.continuous hg_cpt
    have hint2 : Integrable (fun x : Vec3 => g x • (pderiv3 a h x : ℂ)) volume :=
      hloc_dh.integrable_smul_left_of_hasCompactSupport hg_smooth.continuous hg_cpt
    rw [hsub, integral_sub hint1 hint2, h1, h2, h3, sub_self]
  have hdh_L2 : MemLp (pderiv3 a h) 2 volume := by
    have hw_re : MemLp (fun x : Vec3 => ((w : Vec3 → ℂ) x).re) 2 volume :=
      Complex.reCLM.comp_memLp' (Lp.memLp w)
    refine hw_re.ae_eq ?_
    filter_upwards [hae_eq] with x hx
    have hwx : (w : Vec3 → ℂ) x = (pderiv3 a h x : ℂ) := sub_eq_zero.mp hx
    simp [hwx]
  exact ⟨hdh_L2, l2Fourier3_pderiv3_ae a hh hh_L2 hdh_L2⟩

/-- Differentiation lowers inhomogeneous Sobolev regularity by `1`: if `1 ≤ s`, `h ∈ C¹(ℝ³)`, and
`h ∈ H^s(ℝ³)`, then `∂_a h ∈ H^{s-1}(ℝ³)` for every `a : Fin 3`. -/
theorem memHs_3_pderiv3 {s : ℝ} (hs : 1 ≤ s) {h : Vec3 → ℝ}
    (hh : ContDiff ℝ 1 h) (hh_Hs : MemHs_3 s h) (a : Fin 3) :
    MemHs_3 (s - 1) (pderiv3 a h) := by
  have hcoord_le : ∀ ξ : Vec3, (ξ a) ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := by
    intro ξ
    have h1 : |ξ a| ≤ ‖ξ‖ := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (p := 2) ξ a)
    have h2 : (ξ a) ^ 2 ≤ ‖ξ‖ ^ 2 := by
      rw [← sq_abs (ξ a)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    linarith
  have hxi_L2 : MemLp (fun ξ : Vec3 => (ξ a : ℂ) * l2Fourier3 h ξ) 2 volume := by
    have hmeas : AEStronglyMeasurable (fun ξ : Vec3 => (ξ a : ℂ) * l2Fourier3 h ξ) volume :=
      (Complex.continuous_ofReal.comp
        (EuclideanSpace.proj a : Vec3 →L[ℝ] ℝ).continuous).aestronglyMeasurable.mul
        (memLp_l2Fourier3 h).aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq_norm hmeas).mpr
    refine hh_Hs.2.mono'
      ((hmeas.norm).pow 2) (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    have h1p : (1 : ℝ) + ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖ ^ 2) ^ s := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ξ‖]) hs
    exact mul_le_mul_of_nonneg_right (le_trans (hcoord_le ξ) h1p) (sq_nonneg _)
  obtain ⟨hdh_L2, hfour_ae⟩ := memLp_and_l2Fourier3_pderiv3_of_xi_mul_memLp a hh hh_Hs.1 hxi_L2
  refine ⟨hdh_L2, ?_⟩
  have hmeas_target :
      AEStronglyMeasurable
        (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 2) ^ (s - 1) * ‖l2Fourier3 (pderiv3 a h) ξ‖ ^ 2) volume := by
    have h1_pos : ∀ ξ : Vec3, 0 < ((1 : ℝ) + ‖ξ‖ ^ 2) := fun ξ => by linarith [sq_nonneg ‖ξ‖]
    have hc : Continuous (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 2) ^ (s - 1)) :=
      (continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ =>
        Or.inl (ne_of_gt (by dsimp only [Pi.add_apply, Pi.pow_apply]; exact h1_pos ξ))
    exact hc.aestronglyMeasurable.mul
      ((memLp_l2Fourier3 (pderiv3 a h)).aestronglyMeasurable.norm.pow 2)
  refine (hh_Hs.2.const_mul ((2 * Real.pi) ^ 2)).mono' hmeas_target ?_
  filter_upwards [hfour_ae] with ξ hξ
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)), hξ]
  have hnorm_c : ‖(2 * Real.pi * Complex.I * (ξ a : ℂ)) * l2Fourier3 h ξ‖ ^ 2 =
      (2 * Real.pi) ^ 2 * (ξ a) ^ 2 * ‖l2Fourier3 h ξ‖ ^ 2 := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_nonneg, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, sq_abs]
  rw [hnorm_c]
  have hrpow_split : (1 + ‖ξ‖ ^ 2) ^ (s - 1) * (1 + ‖ξ‖ ^ 2) = (1 + ‖ξ‖ ^ 2) ^ s := by
    have hpos : 0 < 1 + ‖ξ‖ ^ 2 := by linarith [sq_nonneg ‖ξ‖]
    calc (1 + ‖ξ‖ ^ 2) ^ (s - 1) * (1 + ‖ξ‖ ^ 2)
        = (1 + ‖ξ‖ ^ 2) ^ (s - 1) * (1 + ‖ξ‖ ^ 2) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (1 + ‖ξ‖ ^ 2) ^ ((s - 1) + 1) := (Real.rpow_add hpos _ _).symm
      _ = (1 + ‖ξ‖ ^ 2) ^ s := by ring_nf
  calc (1 + ‖ξ‖ ^ 2) ^ (s - 1) * ((2 * Real.pi) ^ 2 * (ξ a) ^ 2 * ‖l2Fourier3 h ξ‖ ^ 2)
      = (2 * Real.pi) ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ (s - 1) * (ξ a) ^ 2) * ‖l2Fourier3 h ξ‖ ^ 2 := by
        ring
    _ ≤ (2 * Real.pi) ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ (s - 1) * (1 + ‖ξ‖ ^ 2)) * ‖l2Fourier3 h ξ‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left (hcoord_le ξ) (Real.rpow_nonneg (by positivity) _)
    _ = (2 * Real.pi) ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ s * ‖l2Fourier3 h ξ‖ ^ 2) := by
        rw [hrpow_split]; ring

/-- Special case `s = 3/2`: `h ∈ C¹(ℝ³) ∩ H^{3/2}(ℝ³) ⟹ ∂_a h ∈ H^{1/2}(ℝ³)`. -/
theorem memH12_3_pderiv3_of_memH32_3 {h : Vec3 → ℝ}
    (hh : ContDiff ℝ 1 h) (hh_H32 : MemH32_3 h) (a : Fin 3) :
    MemH12_3 (pderiv3 a h) := by
  have h1 : MemHs_3 (3 / 2 : ℝ) h := hh_H32
  have h2 := memHs_3_pderiv3 (by norm_num : (1 : ℝ) ≤ 3 / 2) hh h1 a
  have hexp : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
  rw [hexp] at h2
  exact h2

/-- Differentiation lowers Besov regularity by `1` at `s = 3/2`:
`h ∈ C¹(ℝ³) ∩ B^{3/2}_{2,1}(ℝ³) ⟹ ∂_a h ∈ B^{1/2}_{2,1}(ℝ³)`. -/
theorem memBesovB21_3_pderiv3_s32 {η : Vec3 → ℝ} (hη : IsLittlewoodPaleyCutoff3 η)
    {h : Vec3 → ℝ} (hh : ContDiff ℝ 1 h) (hh_B : MemBesovB21_3 η (3 / 2) h) (a : Fin 3) :
    MemBesovB21_3 η (1 / 2) (pderiv3 a h) := by
  have hh_H32 : MemHs_3 (3 / 2) h := memHs_3_of_memBesovB21_3 hη (by norm_num) hh_B
  have hdh_H12 : MemHs_3 (3 / 2 - 1) (pderiv3 a h) :=
    memHs_3_pderiv3 (by norm_num) hh hh_H32 a
  have hfour_ae := l2Fourier3_pderiv3_ae a hh hh_B.1 hdh_H12.1
  refine ⟨hdh_H12.1, ?_⟩
  have hshell_le : ∀ k : ℕ,
      (2 : ℝ) ^ ((1 / 2 : ℝ) * (k : ℝ)) * lpShellL2Norm3 η k (pderiv3 a h) ≤
        (4 * Real.pi) * ((2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) * lpShellL2Norm3 η k h) := by
    intro k
    have hsq :
        (lpShellL2Norm3 η k (pderiv3 a h)) ^ 2 ≤
          ((4 * Real.pi * (2 : ℝ) ^ k) ^ 2) * (lpShellL2Norm3 η k h) ^ 2 := by
      rw [lpShellL2Norm3_sq_eq hη k (pderiv3 a h), lpShellL2Norm3_sq_eq hη k h,
        ← integral_const_mul]
      have hnorm_xi : ∀ ξ : Vec3,
          ‖(2 * Real.pi * Complex.I * (ξ a : ℂ)) * l2Fourier3 h ξ‖ ^ 2 =
            (2 * Real.pi) ^ 2 * (ξ a) ^ 2 * ‖l2Fourier3 h ξ‖ ^ 2 := by
        intro ξ
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_nonneg, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, sq_abs]
      have hint_eq :
          (∫ ξ : Vec3, (lpMultiplier3 η k ξ) ^ 2 * ‖l2Fourier3 (pderiv3 a h) ξ‖ ^ 2) =
            ∫ ξ : Vec3, (lpMultiplier3 η k ξ) ^ 2 *
              ((2 * Real.pi) ^ 2 * (ξ a) ^ 2 * ‖l2Fourier3 h ξ‖ ^ 2) := by
        refine integral_congr_ae ?_
        filter_upwards [hfour_ae] with ξ hξ
        rw [hξ, hnorm_xi ξ]
      rw [hint_eq]
      have hint_lhs : Integrable
          (fun ξ : Vec3 => (lpMultiplier3 η k ξ) ^ 2 *
            ((2 * Real.pi) ^ 2 * (ξ a) ^ 2 * ‖l2Fourier3 h ξ‖ ^ 2)) volume := by
        refine (integrable_lpMultiplier3_sq_mul_fourier hη k (pderiv3 a h)).congr ?_
        filter_upwards [hfour_ae] with ξ hξ
        rw [hξ, hnorm_xi ξ]
      apply integral_mono hint_lhs ((integrable_lpMultiplier3_sq_mul_fourier hη k h).const_mul _)
      intro ξ
      dsimp only
      by_cases hlt : ‖ξ‖ < (2 : ℝ) ^ (k + 1)
      · have hxa : |ξ a| ≤ (2 : ℝ) ^ (k + 1) := by
          have h1 : |ξ a| ≤ ‖ξ‖ := by
            simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (p := 2) ξ a)
          exact le_trans h1 (le_of_lt hlt)
        have hxa_sq : (ξ a) ^ 2 ≤ (2 * (2 : ℝ) ^ k) ^ 2 := by
          rw [← sq_abs (ξ a)]
          have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
          rw [← hpow]
          exact pow_le_pow_left₀ (abs_nonneg _) hxa 2
        calc (lpMultiplier3 η k ξ) ^ 2 * ((2 * Real.pi) ^ 2 * (ξ a) ^ 2 * ‖l2Fourier3 h ξ‖ ^ 2)
            ≤ (lpMultiplier3 η k ξ) ^ 2 *
                ((2 * Real.pi) ^ 2 * (2 * (2 : ℝ) ^ k) ^ 2 * ‖l2Fourier3 h ξ‖ ^ 2) := by
              apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
              apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
              exact mul_le_mul_of_nonneg_left hxa_sq (sq_nonneg _)
          _ = (4 * Real.pi * (2 : ℝ) ^ k) ^ 2 *
                ((lpMultiplier3 η k ξ) ^ 2 * ‖l2Fourier3 h ξ‖ ^ 2) := by ring
      · rw [lpMultiplier3_eq_zero_of_two_pow_le hη k (le_of_not_gt hlt)]
        simp
    have hle_root : lpShellL2Norm3 η k (pderiv3 a h) ≤
        (4 * Real.pi * (2 : ℝ) ^ k) * lpShellL2Norm3 η k h := by
      rw [← Real.sqrt_sq (lpShellL2Norm3_nonneg η k (pderiv3 a h))]
      calc Real.sqrt ((lpShellL2Norm3 η k (pderiv3 a h)) ^ 2)
          ≤ Real.sqrt (((4 * Real.pi * (2 : ℝ) ^ k) ^ 2) * (lpShellL2Norm3 η k h) ^ 2) :=
            Real.sqrt_le_sqrt hsq
        _ = (4 * Real.pi * (2 : ℝ) ^ k) * lpShellL2Norm3 η k h := by
            rw [Real.sqrt_mul (sq_nonneg _),
              Real.sqrt_sq (by positivity),
              Real.sqrt_sq (lpShellL2Norm3_nonneg η k h)]
    calc (2 : ℝ) ^ ((1 / 2 : ℝ) * (k : ℝ)) * lpShellL2Norm3 η k (pderiv3 a h)
        ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * (k : ℝ)) *
            ((4 * Real.pi * (2 : ℝ) ^ k) * lpShellL2Norm3 η k h) :=
          mul_le_mul_of_nonneg_left hle_root (Real.rpow_nonneg zero_le_two _)
      _ = (4 * Real.pi) *
            (((2 : ℝ) ^ ((1 / 2 : ℝ) * (k : ℝ)) * (2 : ℝ) ^ k) * lpShellL2Norm3 η k h) := by
          ring
      _ = (4 * Real.pi) * ((2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) * lpShellL2Norm3 η k h) := by
          congr 2
          rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_add zero_lt_two]
          congr 1; ring
  exact Summable.of_nonneg_of_le
    (fun k => mul_nonneg (Real.rpow_nonneg zero_le_two _) (lpShellL2Norm3_nonneg η k _))
    hshell_le (hh_B.2.mul_left (4 * Real.pi))

/-- Bernstein `L¹`-Fourier bound on a single dyadic Littlewood–Paley shell `k`:
`∫ |m_k(ξ)| ‖𝓕 g(ξ)‖ dξ ≤ (4 · vol(B₁) + 1/2) · 2^{3k/2} · ‖P_k g‖_{L²(ℝ³)}`. -/
lemma integrable_and_norm_lpMultiplier3_mul_fourier {η : Vec3 → ℝ} (hη : IsLittlewoodPaleyCutoff3 η)
    (k : ℕ) (g : Vec3 → ℝ) :
    Integrable (fun ξ : Vec3 => |lpMultiplier3 η k ξ| * ‖l2Fourier3 g ξ‖) volume ∧
      (∫ ξ : Vec3, |lpMultiplier3 η k ξ| * ‖l2Fourier3 g ξ‖) ≤
        (4 * (volume (Metric.ball (0 : Vec3) 1)).toReal + 1 / 2) *
          ((2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) * lpShellL2Norm3 η k g) := by
  let V1 : ℝ := (volume (Metric.ball (0 : Vec3) 1)).toReal
  have hV1_nn : 0 ≤ V1 := ENNReal.toReal_nonneg
  have hball_vol : (volume (Metric.ball (0 : Vec3) ((2 : ℝ) ^ (k + 1)))).toReal =
      8 * (2 : ℝ) ^ (3 * (k : ℝ)) * V1 := by
    have hfin3 : Module.finrank ℝ Vec3 = 3 := by simp [Vec3]
    rw [Measure.addHaar_ball (volume : Measure Vec3) (0 : Vec3) (by positivity), hfin3,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hrad : ((2 : ℝ) ^ (k + 1)) ^ 3 = 8 * (2 : ℝ) ^ (3 * (k : ℝ)) := by
      have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
      rw [← pow_mul, ← Real.rpow_natCast (2 : ℝ) ((k + 1) * 3), h8, ← Real.rpow_add zero_lt_two]
      congr 1; push_cast; ring
    rw [hrad]
  have hmeas_F :
      AEStronglyMeasurable (fun ξ : Vec3 => |lpMultiplier3 η k ξ| * ‖l2Fourier3 g ξ‖) volume :=
    ((continuous_lpMultiplier3 hη k).abs).aestronglyMeasurable.mul
      (memLp_l2Fourier3 g).aestronglyMeasurable.norm
  let indB : Vec3 → ℝ := (Metric.ball (0 : Vec3) ((2 : ℝ) ^ (k + 1))).indicator (fun _ => (1 : ℝ))
  have hindB_int : Integrable indB volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
  have hint_indB_val : (∫ ξ : Vec3, indB ξ) = 8 * (2 : ℝ) ^ (3 * (k : ℝ)) * V1 := by
    dsimp [indB]
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one]
    exact hball_vol
  let σ : ℝ := lpShellL2Norm3 η k g
  by_cases hσ0 : σ = 0
  · have hsq_int0 : (∫ ξ : Vec3, (lpMultiplier3 η k ξ) ^ 2 * ‖l2Fourier3 g ξ‖ ^ 2) = 0 := by
      rw [← lpShellL2Norm3_sq_eq hη k g]
      change σ ^ 2 = 0
      rw [hσ0]; ring
    have hae_sq0 :
        (fun ξ : Vec3 => (lpMultiplier3 η k ξ) ^ 2 * ‖l2Fourier3 g ξ‖ ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (integrable_lpMultiplier3_sq_mul_fourier hη k g)).mp hsq_int0
    have hae0 : (fun ξ : Vec3 => |lpMultiplier3 η k ξ| * ‖l2Fourier3 g ξ‖) =ᵐ[volume] 0 := by
      filter_upwards [hae_sq0] with ξ hξ
      dsimp only [Pi.zero_apply] at hξ ⊢
      have hsq0 : (|lpMultiplier3 η k ξ| * ‖l2Fourier3 g ξ‖) ^ 2 = 0 := by
        rw [mul_pow, sq_abs]; exact hξ
      exact sq_eq_zero_iff.mp hsq0
    have hint : Integrable (fun ξ : Vec3 => |lpMultiplier3 η k ξ| * ‖l2Fourier3 g ξ‖) volume :=
      (integrable_zero Vec3 ℝ volume).congr hae0.symm
    refine ⟨hint, ?_⟩
    rw [integral_eq_zero_of_ae hae0]
    change (0 : ℝ) ≤ (4 * V1 + 1 / 2) * ((2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) * σ)
    rw [hσ0, mul_zero, mul_zero]
  · have hσ_pos : 0 < σ := lt_of_le_of_ne (lpShellL2Norm3_nonneg η k g) (Ne.symm hσ0)
    let α : ℝ := (2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) / σ
    have hα_pos : 0 < α := div_pos (Real.rpow_pos_of_pos zero_lt_two _) hσ_pos
    let dom : Vec3 → ℝ := fun ξ =>
      ((1 / (2 * α)) * indB ξ) +
        ((α / 2) * ((lpMultiplier3 η k ξ) ^ 2 * ‖l2Fourier3 g ξ‖ ^ 2))
    have hdom_int : Integrable dom volume :=
      (hindB_int.const_mul _).add
        ((integrable_lpMultiplier3_sq_mul_fourier hη k g).const_mul _)
    have hpw : ∀ ξ : Vec3, |lpMultiplier3 η k ξ| * ‖l2Fourier3 g ξ‖ ≤ dom ξ := by
      intro ξ
      by_cases hlt : ‖ξ‖ < (2 : ℝ) ^ (k + 1)
      · have hmem : ξ ∈ Metric.ball (0 : Vec3) ((2 : ℝ) ^ (k + 1)) := by
          simpa [Metric.mem_ball, dist_zero_right] using hlt
        have hind : indB ξ = 1 := Set.indicator_of_mem hmem _
        dsimp [dom]
        rw [hind, mul_one]
        let u : ℝ := |lpMultiplier3 η k ξ| * ‖l2Fourier3 g ξ‖
        have hsq_u : u ^ 2 = (lpMultiplier3 η k ξ) ^ 2 * ‖l2Fourier3 g ξ‖ ^ 2 := by
          dsimp [u]; rw [mul_pow, sq_abs]
        rw [← hsq_u]
        have hamgm : 0 ≤ (Real.sqrt α * u - 1 / Real.sqrt α) ^ 2 := sq_nonneg _
        have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
        have hsqrt_ne : Real.sqrt α ≠ 0 := ne_of_gt hsqrt_pos
        have hsq_α : (Real.sqrt α) ^ 2 = α := Real.sq_sqrt (le_of_lt hα_pos)
        have hexpand : (Real.sqrt α * u - 1 / Real.sqrt α) ^ 2 =
            α * u ^ 2 - 2 * u + 1 / α := by
          calc (Real.sqrt α * u - 1 / Real.sqrt α) ^ 2
              = (Real.sqrt α) ^ 2 * u ^ 2 - 2 * (Real.sqrt α * (1 / Real.sqrt α)) * u +
                  1 / (Real.sqrt α) ^ 2 := by ring
            _ = α * u ^ 2 - 2 * u + 1 / α := by
                rw [hsq_α, mul_one_div_cancel hsqrt_ne, mul_one]
        rw [hexpand] at hamgm
        have hdiv : 1 / (2 * α) = (1 / α) / 2 := by ring
        linarith
      · rw [lpMultiplier3_eq_zero_of_two_pow_le hη k (le_of_not_gt hlt), abs_zero, zero_mul]
        dsimp [dom]
        have hind_nn : 0 ≤ indB ξ :=
          Set.indicator_nonneg (fun _ _ => zero_le_one) ξ
        positivity
    have hint : Integrable (fun ξ : Vec3 => |lpMultiplier3 η k ξ| * ‖l2Fourier3 g ξ‖) volume :=
      hdom_int.mono' hmeas_F (Eventually.of_forall fun ξ => by
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
        exact hpw ξ)
    refine ⟨hint, ?_⟩
    calc (∫ ξ : Vec3, |lpMultiplier3 η k ξ| * ‖l2Fourier3 g ξ‖)
        ≤ ∫ ξ : Vec3, dom ξ := integral_mono hint hdom_int hpw
      _ = (1 / (2 * α)) * (∫ ξ : Vec3, indB ξ) +
            (α / 2) * (∫ ξ : Vec3, (lpMultiplier3 η k ξ) ^ 2 * ‖l2Fourier3 g ξ‖ ^ 2) := by
          dsimp [dom]
          rw [integral_add (hindB_int.const_mul _)
            ((integrable_lpMultiplier3_sq_mul_fourier hη k g).const_mul _),
            integral_const_mul, integral_const_mul]
      _ = (1 / (2 * α)) * (8 * (2 : ℝ) ^ (3 * (k : ℝ)) * V1) + (α / 2) * σ ^ 2 := by
          rw [hint_indB_val, ← lpShellL2Norm3_sq_eq hη k g]
      _ = (4 * V1 + 1 / 2) * ((2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) * σ) := by
          dsimp [α]
          have hpow_ne : (2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) ≠ 0 :=
            ne_of_gt (Real.rpow_pos_of_pos zero_lt_two _)
          have hpow_sq : (2 : ℝ) ^ (3 * (k : ℝ)) =
              ((2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ))) ^ 2 := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]
            congr 1; push_cast; ring
          rw [hpow_sq]
          field_simp [hσ0, hpow_ne]
          ring

/-- Continuous embedding `B^{3/2}_{2,1}(ℝ³) ↪ 𝓕(L¹(ℝ³))`: every `h ∈ B^{3/2}_{2,1}(ℝ³)` has
`l2Fourier3 h ∈ L¹(ℝ³)`. -/
lemma integrable_l2Fourier3_of_memBesovB21_3_s32 {η : Vec3 → ℝ} (hη : IsLittlewoodPaleyCutoff3 η)
    {h : Vec3 → ℝ} (hh_B : MemBesovB21_3 η (3 / 2) h) :
    Integrable (l2Fourier3 h) volume := by
  refine ⟨(memLp_l2Fourier3 h).aestronglyMeasurable, ?_⟩
  change (∫⁻ ξ : Vec3, ‖l2Fourier3 h ξ‖ₑ ∂volume) < ⊤
  have hpart_abs : ∀ ξ : Vec3, (1 : ℝ) ≤ ∑' k : ℕ, |lpMultiplier3 η k ξ| := by
    intro ξ
    obtain ⟨M, hM⟩ := exists_nat_gt ‖ξ‖
    have hle_M : ‖ξ‖ ≤ (2 : ℝ) ^ M := by
      have h1 : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast (Nat.lt_two_pow_self : M < 2 ^ M)
      linarith
    have hsumm_abs : Summable (fun k : ℕ => |lpMultiplier3 η k ξ|) := by
      refine summable_of_ne_finset_zero (s := Finset.range (M + 1)) fun k hk => ?_
      simp only [Finset.mem_range, not_lt] at hk
      cases k with
      | zero => omega
      | succ m =>
        have hle_m : ‖ξ‖ ≤ (2 : ℝ) ^ m :=
          le_trans hle_M (pow_le_pow_right₀ one_le_two (by omega))
        rw [lpMultiplier3_succ_eq_zero_of_le hη m hle_m, abs_zero]
    have hsum1 : ∑ k ∈ Finset.range (M + 1), lpMultiplier3 η k ξ = 1 := by
      rw [sum_lpMultiplier3 η M ξ]
      apply hη.eq_one_of_le_one
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)]
      calc (2 : ℝ) ^ (-(M : ℝ)) * ‖ξ‖
          ≤ (2 : ℝ) ^ (-(M : ℝ)) * (2 : ℝ) ^ M :=
            mul_le_mul_of_nonneg_left hle_M (Real.rpow_nonneg zero_le_two _)
        _ = 1 := by
            rw [← Real.rpow_natCast (2 : ℝ) M, ← Real.rpow_add zero_lt_two,
              neg_add_cancel, Real.rpow_zero]
    calc (1 : ℝ) = ∑ k ∈ Finset.range (M + 1), lpMultiplier3 η k ξ := hsum1.symm
      _ ≤ ∑ k ∈ Finset.range (M + 1), |lpMultiplier3 η k ξ| :=
          Finset.sum_le_sum fun k _ => le_abs_self _
      _ ≤ ∑' k : ℕ, |lpMultiplier3 η k ξ| :=
          hsumm_abs.sum_le_tsum _ fun k _ => abs_nonneg _
  have hpw : ∀ ξ : Vec3,
      ‖l2Fourier3 h ξ‖ₑ ≤
        ∑' k : ℕ, ENNReal.ofReal (|lpMultiplier3 η k ξ| * ‖l2Fourier3 h ξ‖) := by
    intro ξ
    rw [← ofReal_norm]
    obtain ⟨M, hM⟩ := exists_nat_gt ‖ξ‖
    have hsumm_ξ : Summable (fun k : ℕ => |lpMultiplier3 η k ξ| * ‖l2Fourier3 h ξ‖) := by
      refine summable_of_ne_finset_zero (s := Finset.range (M + 1)) fun k hk => ?_
      simp only [Finset.mem_range, not_lt] at hk
      cases k with
      | zero => omega
      | succ m =>
        have h1 : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast (Nat.lt_two_pow_self : M < 2 ^ M)
        have hle_m : ‖ξ‖ ≤ (2 : ℝ) ^ m :=
          le_trans (by linarith) (pow_le_pow_right₀ one_le_two (by omega))
        rw [lpMultiplier3_succ_eq_zero_of_le hη m hle_m, abs_zero, zero_mul]
    have hsumm_abs : Summable (fun k : ℕ => |lpMultiplier3 η k ξ|) := by
      refine summable_of_ne_finset_zero (s := Finset.range (M + 1)) fun k hk => ?_
      simp only [Finset.mem_range, not_lt] at hk
      cases k with
      | zero => omega
      | succ m =>
        have h1 : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast (Nat.lt_two_pow_self : M < 2 ^ M)
        have hle_m : ‖ξ‖ ≤ (2 : ℝ) ^ m :=
          le_trans (by linarith) (pow_le_pow_right₀ one_le_two (by omega))
        rw [lpMultiplier3_succ_eq_zero_of_le hη m hle_m, abs_zero]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (abs_nonneg _) (norm_nonneg _)) hsumm_ξ]
    apply ENNReal.ofReal_le_ofReal
    calc ‖l2Fourier3 h ξ‖
        ≤ (∑' k : ℕ, |lpMultiplier3 η k ξ|) * ‖l2Fourier3 h ξ‖ :=
          le_mul_of_one_le_left (norm_nonneg _) (hpart_abs ξ)
      _ = ∑' k : ℕ, |lpMultiplier3 η k ξ| * ‖l2Fourier3 h ξ‖ :=
          (tsum_mul_right).symm
  have haemeas : ∀ k : ℕ,
      AEMeasurable (fun ξ : Vec3 => ENNReal.ofReal (|lpMultiplier3 η k ξ| * ‖l2Fourier3 h ξ‖))
        volume := fun k =>
    (integrable_and_norm_lpMultiplier3_mul_fourier hη k h).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  let C_B : ℝ := 4 * (volume (Metric.ball (0 : Vec3) 1)).toReal + 1 / 2
  have hCB_nn : 0 ≤ C_B := by dsimp [C_B]; positivity
  calc (∫⁻ ξ : Vec3, ‖l2Fourier3 h ξ‖ₑ ∂volume)
      ≤ ∫⁻ ξ : Vec3,
          ∑' k : ℕ, ENNReal.ofReal (|lpMultiplier3 η k ξ| * ‖l2Fourier3 h ξ‖) ∂volume :=
        lintegral_mono hpw
    _ = ∑' k : ℕ,
          ∫⁻ ξ : Vec3, ENNReal.ofReal (|lpMultiplier3 η k ξ| * ‖l2Fourier3 h ξ‖) ∂volume :=
        lintegral_tsum haemeas
    _ ≤ ∑' k : ℕ,
          ENNReal.ofReal (C_B * ((2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) * lpShellL2Norm3 η k h)) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        have hk := integrable_and_norm_lpMultiplier3_mul_fourier hη k h
        rw [← ofReal_integral_eq_lintegral_ofReal hk.1
          (Eventually.of_forall fun _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))]
        exact ENNReal.ofReal_le_ofReal hk.2
    _ = ENNReal.ofReal
          (∑' k : ℕ, C_B * ((2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) * lpShellL2Norm3 η k h)) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun k => mul_nonneg hCB_nn
            (mul_nonneg (Real.rpow_nonneg zero_le_two _) (lpShellL2Norm3_nonneg η k h)))
          (hh_B.2.mul_left C_B)]
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Fourier inversion identity for continuous `L²(ℝ³)` functions with `𝓕 h ∈ L¹(ℝ³)`:
`(h x : ℂ) = ∫ ξ : ℝ³, 𝐞(⟪ξ, x⟫) • 𝓕 h(ξ)` everywhere on `ℝ³`. -/
lemma fourierInv_eq_of_continuous_memLp_integrable_fourier {h : Vec3 → ℝ}
    (hh_cont : Continuous h)
    (hh_L2 : MemLp h 2 (volume : Measure Vec3))
    (hh_F1 : Integrable (l2Fourier3 h) (volume : Measure Vec3)) :
    ∀ x : Vec3, (h x : ℂ) = ∫ ξ : Vec3, Real.fourierChar (inner ℝ ξ x) • l2Fourier3 h ξ := by
  let h_inv : Vec3 → ℂ := fun x =>
    VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ Vec3) (l2Fourier3 h) x
  have hh_inv_eq : ∀ x : Vec3,
      h_inv x = ∫ ξ : Vec3, Real.fourierChar (inner ℝ ξ x) • l2Fourier3 h ξ := by
    intro x
    simp [h_inv, VectorFourier.fourierIntegral]
  have hh_inv_cont : Continuous h_inv :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner.neg hh_F1
  let hhC : MemLp (fun x : Vec3 => (h x : ℂ)) 2 volume := Complex.ofRealCLM.comp_memLp' hh_L2
  let uh : L2Vec3C := hhC.toLp (fun x : Vec3 => (h x : ℂ))
  have hloc1 : LocallyIntegrable (fun x : Vec3 => (h x : ℂ)) volume :=
    (Complex.continuous_ofReal.comp hh_cont).locallyIntegrable
  have hloc2 : LocallyIntegrable h_inv volume := hh_inv_cont.locallyIntegrable
  have hae : (fun x : Vec3 => (h x : ℂ)) =ᵐ[volume] h_inv := by
    have hzero : ∀ᵐ x : Vec3 ∂volume,
        ((fun y : Vec3 => (h y : ℂ)) - h_inv) x = 0 := by
      apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (hloc1.sub hloc2)
      intro g hg_smooth hg_cpt
      have hg_L2 : MemLp g 2 volume := (hg_cpt.toSchwartzMap hg_smooth).memLp 2 volume
      have hg_L1 : Integrable g volume :=
        hg_smooth.continuous.integrable_of_hasCompactSupport hg_cpt
      let hgC : MemLp (fun x : Vec3 => (g x : ℂ)) 2 volume := Complex.ofRealCLM.comp_memLp' hg_L2
      let ug : L2Vec3C := hgC.toLp (fun x : Vec3 => (g x : ℂ))
      have h1 : (∫ x : Vec3, g x • (h x : ℂ)) =
          ∫ ξ : Vec3,
            (∫ x : Vec3, Real.fourierChar (inner ℝ ξ x) • (g x : ℂ)) * l2Fourier3 h ξ := by
        have hinner : (∫ x : Vec3, g x • (h x : ℂ)) = inner ℂ ug uh := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hgC.coeFn_toLp, hhC.coeFn_toLp] with x hx1 hx2
          change g x • (h x : ℂ) = inner ℂ (((hgC.toLp _) : Vec3 → ℂ) x) (((hhC.toLp _) : Vec3 → ℂ) x)
          rw [hx1, hx2, RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul, mul_comm]
        rw [hinner, ← Lp.inner_fourier_eq ug uh, L2.inner_def]
        have hfug_ae := ae_l2Fourier3_eq_fourier hg_L1 hg_L2
        refine integral_congr_ae ?_
        filter_upwards [hfug_ae] with ξ hξ
        have hfug : ((𝓕 ug : L2Vec3C) : Vec3 → ℂ) ξ = l2Fourier3 g ξ := by
          rw [l2Fourier3_eq_of_memLp hg_L2]
        have hfuh : ((𝓕 uh : L2Vec3C) : Vec3 → ℂ) ξ = l2Fourier3 h ξ := by
          rw [l2Fourier3_eq_of_memLp hh_L2]
        change inner ℂ (((𝓕 ug : L2Vec3C) : Vec3 → ℂ) ξ) (((𝓕 uh : L2Vec3C) : Vec3 → ℂ) ξ) = _
        rw [hfug, hfuh, hξ, RCLike.inner_apply, mul_comm (l2Fourier3 h ξ)]
        congr 1
        have hfour_def : 𝓕 (fun x : Vec3 => (g x : ℂ)) ξ =
            ∫ x : Vec3, Real.fourierChar (-inner ℝ x ξ) • (g x : ℂ) := by
          simp [Real.fourier_eq]
        rw [hfour_def, ← integral_conj]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [Circle.smul_def, smul_eq_mul, map_mul, Complex.conj_ofReal]
        have hchar_conj :
            (starRingEnd ℂ) (Real.fourierChar (-inner ℝ x ξ) : ℂ) =
              (Real.fourierChar (inner ℝ ξ x) : ℂ) := by
          rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
          congr 1
          simp [real_inner_comm]
          exact Or.inl (map_ofNat (starRingEnd ℂ) 2)
        rw [hchar_conj, Circle.smul_def, smul_eq_mul]
      have h2 : (∫ x : Vec3, g x • h_inv x) =
          ∫ ξ : Vec3,
            (∫ x : Vec3, Real.fourierChar (inner ℝ ξ x) • (g x : ℂ)) * l2Fourier3 h ξ := by
        have hgC_L1 : Integrable (fun x : Vec3 => (g x : ℂ)) volume :=
          Complex.ofRealCLM.integrable_comp hg_L1
        have hL_cont : Continuous fun p : Vec3 × Vec3 => ((-innerₗ Vec3) p.1) p.2 :=
          continuous_inner.neg
        have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
          (e := Real.fourierChar) (μ := (volume : Measure Vec3)) (ν := (volume : Measure Vec3))
          (L := -innerₗ Vec3) Real.continuous_fourierChar hL_cont hh_F1 hgC_L1
        have h2a : (∫ x : Vec3, g x • h_inv x) =
            ∫ x : Vec3,
              VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ Vec3)
                (l2Fourier3 h) x • (g x : ℂ) := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp only [h_inv]
          rw [Complex.real_smul, smul_eq_mul, mul_comm]
        rw [h2a, hflip]
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        dsimp only [VectorFourier.fourierIntegral]
        simp only [LinearMap.flip_apply, LinearMap.neg_apply, neg_neg, smul_eq_mul,
          mul_comm (l2Fourier3 h ξ)]
        rfl
      have hsub :
          (fun x : Vec3 => g x • ((fun y : Vec3 => (h y : ℂ)) - h_inv) x) =
            fun x : Vec3 => g x • (h x : ℂ) - g x • h_inv x := by
        ext x; simp [Pi.sub_apply, smul_sub]
      have hint1 : Integrable (fun x : Vec3 => g x • (h x : ℂ)) volume :=
        hloc1.integrable_smul_left_of_hasCompactSupport hg_smooth.continuous hg_cpt
      have hint2 : Integrable (fun x : Vec3 => g x • h_inv x) volume :=
        hloc2.integrable_smul_left_of_hasCompactSupport hg_smooth.continuous hg_cpt
      rw [hsub, integral_sub hint1 hint2, h1, h2, sub_self]
    filter_upwards [hzero] with x hx
    exact sub_eq_zero.mp hx
  have hfun_eq : (fun x : Vec3 => (h x : ℂ)) = h_inv :=
    ((Complex.continuous_ofReal.comp hh_cont).ae_eq_iff_eq volume hh_inv_cont).mp hae
  intro x
  rw [congrFun hfun_eq x, hh_inv_eq x]

/-- Critical Besov decay at infinity `B^{3/2}_{2,1}(ℝ³) ∩ C⁰(ℝ³) ↪ C⁰₀(ℝ³)`: every continuous
function `h ∈ B^{3/2}_{2,1}(ℝ³)` vanishes at spatial infinity (`Tendsto h (cocompact ℝ³) (𝓝 0)`). -/
theorem tendsto_cocompact_zero_of_memBesovB21_3_s32
    {η : Vec3 → ℝ} (hη : IsLittlewoodPaleyCutoff3 η)
    {h : Vec3 → ℝ} (hh_cont : Continuous h) (hh_B : MemBesovB21_3 η (3 / 2) h) :
    Tendsto h (cocompact Vec3) (nhds 0) := by
  have hh_F1 := integrable_l2Fourier3_of_memBesovB21_3_s32 hη hh_B
  have hinv := fourierInv_eq_of_continuous_memLp_integrable_fourier hh_cont hh_B.1 hh_F1
  have hrl_neg :
      Tendsto (fun w : Vec3 => ∫ ξ : Vec3, Real.fourierChar (-inner ℝ ξ w) • l2Fourier3 h ξ)
        (cocompact Vec3) (nhds (0 : ℂ)) :=
    tendsto_integral_exp_inner_smul_cocompact (l2Fourier3 h)
  have hrl :
      Tendsto (fun x : Vec3 => ∫ ξ : Vec3, Real.fourierChar (inner ℝ ξ x) • l2Fourier3 h ξ)
        (cocompact Vec3) (nhds (0 : ℂ)) := by
    have hcomp := hrl_neg.comp (Homeomorph.neg Vec3).toCocompactMap.cocompact_tendsto'
    refine hcomp.congr fun x => ?_
    change (∫ ξ : Vec3, Real.fourierChar (-inner ℝ ξ (-x)) • l2Fourier3 h ξ) =
      ∫ ξ : Vec3, Real.fourierChar (inner ℝ ξ x) • l2Fourier3 h ξ
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [inner_neg_right, neg_neg]
  have hC_lim : Tendsto (fun x : Vec3 => (h x : ℂ)) (cocompact Vec3) (nhds (0 : ℂ)) :=
    hrl.congr fun x => (hinv x).symm
  have hre_lim := Complex.continuous_re.continuousAt.tendsto.comp hC_lim
  simpa only [Function.comp_def, Complex.ofReal_re, Complex.zero_re] using hre_lim

/-! ### 5. 3D Sobolev `H^{1/2} ↪ L³`, Gagliardo–Nirenberg–Sobolev `L⁶`, and `B^{1/2}_{2,1}` Riesz bounds -/

private lemma volume_ball_vec3 {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball (0 : Vec3) r) =
      ENNReal.ofReal (r ^ 3) * volume (Metric.ball (0 : Vec3) 1) := by
  have hfin3 : Module.finrank ℝ Vec3 = 3 := by simp [Vec3]
  rw [Measure.addHaar_ball (volume : Measure Vec3) (0 : Vec3) hr, hfin3, ENNReal.ofReal_pow hr 3]

/-- Dyadic-annulus `L¹` bound for `‖z‖⁻¹` on `B(0, R) ⊆ ℝ³`:
`∫_{‖z‖ < R} ‖z‖⁻¹ dz ≤ 4 · vol(B₁) · R²`. -/
lemma integrableOn_ball_inv_norm3 {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun z : Vec3 => ‖z‖⁻¹) (Metric.ball (0 : Vec3) R) volume ∧
      (∫ z in Metric.ball (0 : Vec3) R, ‖z‖⁻¹) ≤
        4 * (volume (Metric.ball (0 : Vec3) 1)).toReal * R ^ 2 := by
  let V1 : ℝ := (volume (Metric.ball (0 : Vec3) 1)).toReal
  have hV1_nn : 0 ≤ V1 := ENNReal.toReal_nonneg
  have hV1_eq : volume (Metric.ball (0 : Vec3) 1) = ENNReal.ofReal V1 :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  let g : ℕ → Vec3 → ℝ≥0∞ := fun j z =>
    (Metric.ball (0 : Vec3) ((1 / 2 : ℝ) ^ j * R)).indicator
      (fun _ => ENNReal.ofReal (2 * (2 : ℝ) ^ j / R)) z
  have hg_meas : ∀ j : ℕ, Measurable (g j) := fun j =>
    measurable_const.indicator measurableSet_ball
  have hpw : ∀ z ∈ Metric.ball (0 : Vec3) R,
      ENNReal.ofReal (‖z‖⁻¹) ≤ ∑' j : ℕ, g j z := by
    intro z hz
    by_cases hz0 : z = 0
    · simp [hz0]
    · have hz_ball : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hex : ∃ n : ℕ, (1 / 2 : ℝ) ^ n * R ≤ ‖z‖ := by
        obtain ⟨n, hn⟩ := exists_nat_gt (R / ‖z‖)
        refine ⟨n, ?_⟩
        have h1 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self : n < 2 ^ n)
        have h2 : R / ‖z‖ < (2 : ℝ) ^ n := lt_trans hn h1
        have h3 : R < (2 : ℝ) ^ n * ‖z‖ := (div_lt_iff₀ hz_pos).mp h2
        have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have h4 : (1 / 2 : ℝ) ^ n * R < (1 / 2 : ℝ) ^ n * ((2 : ℝ) ^ n * ‖z‖) :=
          mul_lt_mul_of_pos_left h3 (by positivity)
        have h5 : (1 / 2 : ℝ) ^ n * ((2 : ℝ) ^ n * ‖z‖) = ‖z‖ := by
          rw [← mul_assoc, ← mul_pow]; norm_num
        linarith
      classical
      let n := Nat.find hex
      have hn_spec : (1 / 2 : ℝ) ^ n * R ≤ ‖z‖ := Nat.find_spec hex
      have hn_ne : n ≠ 0 := by
        intro h0; rw [h0, pow_zero, one_mul] at hn_spec; linarith
      let j := n - 1
      have hnj : n = j + 1 := (Nat.succ_pred_eq_of_ne_zero hn_ne).symm
      have hj_low : (1 / 2 : ℝ) ^ (j + 1) * R ≤ ‖z‖ := by rwa [← hnj]
      have hj_high : ‖z‖ < (1 / 2 : ℝ) ^ j * R :=
        lt_of_not_ge (Nat.find_min hex (by omega))
      have hmem_j : z ∈ Metric.ball (0 : Vec3) ((1 / 2 : ℝ) ^ j * R) := by
        simpa [Metric.mem_ball, dist_zero_right] using hj_high
      have hinv_le : ‖z‖⁻¹ ≤ 2 * (2 : ℝ) ^ j / R := by
        have hpos_low : 0 < (1 / 2 : ℝ) ^ (j + 1) * R := by positivity
        have h1 : ‖z‖⁻¹ ≤ ((1 / 2 : ℝ) ^ (j + 1) * R)⁻¹ := inv_anti₀ hpos_low hj_low
        have h2 : ((1 / 2 : ℝ) ^ (j + 1) * R)⁻¹ = 2 * (2 : ℝ) ^ j / R := by
          have hp : ((1 / 2 : ℝ) ^ (j + 1))⁻¹ = 2 * (2 : ℝ) ^ j := by
            induction j with
            | zero => norm_num
            | succ m ih =>
              have hstep : (1 / 2 : ℝ) ^ (m + 2) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) := by ring
              rw [hstep, mul_inv, ih]; norm_num; ring
          rw [mul_inv, hp, div_eq_mul_inv]
        rwa [h2] at h1
      calc ENNReal.ofReal (‖z‖⁻¹)
          ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ j / R) := ENNReal.ofReal_le_ofReal hinv_le
        _ = g j z := by dsimp [g]; rw [Set.indicator_of_mem hmem_j]
        _ ≤ ∑' k : ℕ, g k z := ENNReal.le_tsum (f := fun k => g k z) j
  have hlint_le :
      (∫⁻ z in Metric.ball (0 : Vec3) R, ENNReal.ofReal (‖z‖⁻¹) ∂volume) ≤
        ENNReal.ofReal (4 * V1 * R ^ 2) := by
    calc (∫⁻ z in Metric.ball (0 : Vec3) R, ENNReal.ofReal (‖z‖⁻¹) ∂volume)
        ≤ ∫⁻ z in Metric.ball (0 : Vec3) R, (∑' j : ℕ, g j z) ∂volume :=
          setLIntegral_mono (Measurable.tsum hg_meas) hpw
      _ ≤ ∫⁻ z : Vec3, (∑' j : ℕ, g j z) ∂volume :=
          lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ∑' j : ℕ, ∫⁻ z : Vec3, g j z ∂volume :=
          lintegral_tsum fun j => (hg_meas j).aemeasurable
      _ = ∑' j : ℕ, ENNReal.ofReal ((2 * V1 * R ^ 2) * (1 / 4 : ℝ) ^ j) := by
          congr 1; ext j
          dsimp [g]
          rw [lintegral_indicator measurableSet_ball, setLIntegral_const,
            volume_ball_vec3 (by positivity), hV1_eq, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow : (2 : ℝ) ^ j * ((1 / 2 : ℝ) ^ j) ^ 3 = (1 / 4 : ℝ) ^ j := by
            induction j with
            | zero => norm_num
            | succ m ih =>
              calc (2 : ℝ) ^ (m + 1) * ((1 / 2 : ℝ) ^ (m + 1)) ^ 3
                  = (1 / 4 : ℝ) * ((2 : ℝ) ^ m * ((1 / 2 : ℝ) ^ m) ^ 3) := by ring
                _ = (1 / 4 : ℝ) ^ (m + 1) := by rw [ih]; ring
          calc (2 * (2 : ℝ) ^ j / R) * ((((1 / 2 : ℝ) ^ j * R) ^ 3) * V1)
              = (2 * V1 * (R ^ 3 / R)) * ((2 : ℝ) ^ j * ((1 / 2 : ℝ) ^ j) ^ 3) := by ring
            _ = (2 * V1 * R ^ 2) * (1 / 4 : ℝ) ^ j := by
                rw [hpow]; field_simp [ne_of_gt hR]
      _ = ENNReal.ofReal (∑' j : ℕ, (2 * V1 * R ^ 2) * (1 / 4 : ℝ) ^ j) := by
          have hsumm : Summable (fun j : ℕ => (2 * V1 * R ^ 2) * (1 / 4 : ℝ) ^ j) :=
            (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
          rw [ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsumm]
      _ ≤ ENNReal.ofReal (4 * V1 * R ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          nlinarith [mul_nonneg hV1_nn (sq_nonneg R)]
  have hint : IntegrableOn (fun z : Vec3 => ‖z‖⁻¹) (Metric.ball (0 : Vec3) R) volume := by
    refine ⟨continuous_norm.measurable.inv.aestronglyMeasurable, ?_⟩
    change (∫⁻ z in Metric.ball (0 : Vec3) R, ‖‖z‖⁻¹‖ₑ ∂volume) < ⊤
    have heq : ∀ z : Vec3, ‖‖z‖⁻¹‖ₑ = ENNReal.ofReal (‖z‖⁻¹) := fun z => by
      rw [← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z))]
    simp_rw [heq]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun z => inv_nonneg.mpr (norm_nonneg z))
  have hle : ENNReal.ofReal (∫ z in Metric.ball (0 : Vec3) R, ‖z‖⁻¹) ≤
      ENNReal.ofReal (4 * V1 * R ^ 2) := by
    rwa [hofReal]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle

/-- Dyadic-annulus `L¹` bound for `(‖z‖²)⁻¹` on `B(0, R) ⊆ ℝ³`:
`∫_{‖z‖ < R} (‖z‖²)⁻¹ dz ≤ 8 · vol(B₁) · R`. -/
lemma integrableOn_ball_inv_norm_sq3 {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun z : Vec3 => (‖z‖ ^ 2)⁻¹) (Metric.ball (0 : Vec3) R) volume ∧
      (∫ z in Metric.ball (0 : Vec3) R, (‖z‖ ^ 2)⁻¹) ≤
        8 * (volume (Metric.ball (0 : Vec3) 1)).toReal * R := by
  let V1 : ℝ := (volume (Metric.ball (0 : Vec3) 1)).toReal
  have hV1_nn : 0 ≤ V1 := ENNReal.toReal_nonneg
  have hV1_eq : volume (Metric.ball (0 : Vec3) 1) = ENNReal.ofReal V1 :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  let g : ℕ → Vec3 → ℝ≥0∞ := fun j z =>
    (Metric.ball (0 : Vec3) ((1 / 2 : ℝ) ^ j * R)).indicator
      (fun _ => ENNReal.ofReal (4 * (4 : ℝ) ^ j / R ^ 2)) z
  have hg_meas : ∀ j : ℕ, Measurable (g j) := fun j =>
    measurable_const.indicator measurableSet_ball
  have hpw : ∀ z ∈ Metric.ball (0 : Vec3) R,
      ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ≤ ∑' j : ℕ, g j z := by
    intro z hz
    by_cases hz0 : z = 0
    · simp [hz0]
    · have hz_ball : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hex : ∃ n : ℕ, (1 / 2 : ℝ) ^ n * R ≤ ‖z‖ := by
        obtain ⟨n, hn⟩ := exists_nat_gt (R / ‖z‖)
        refine ⟨n, ?_⟩
        have h1 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self : n < 2 ^ n)
        have h3 : R < (2 : ℝ) ^ n * ‖z‖ := (div_lt_iff₀ hz_pos).mp (lt_trans hn h1)
        have h4 : (1 / 2 : ℝ) ^ n * R < (1 / 2 : ℝ) ^ n * ((2 : ℝ) ^ n * ‖z‖) :=
          mul_lt_mul_of_pos_left h3 (by positivity)
        have h5 : (1 / 2 : ℝ) ^ n * ((2 : ℝ) ^ n * ‖z‖) = ‖z‖ := by
          rw [← mul_assoc, ← mul_pow]; norm_num
        linarith
      classical
      let n := Nat.find hex
      have hn_spec : (1 / 2 : ℝ) ^ n * R ≤ ‖z‖ := Nat.find_spec hex
      have hn_ne : n ≠ 0 := by
        intro h0; rw [h0, pow_zero, one_mul] at hn_spec; linarith
      let j := n - 1
      have hnj : n = j + 1 := (Nat.succ_pred_eq_of_ne_zero hn_ne).symm
      have hj_low : (1 / 2 : ℝ) ^ (j + 1) * R ≤ ‖z‖ := by rwa [← hnj]
      have hj_high : ‖z‖ < (1 / 2 : ℝ) ^ j * R :=
        lt_of_not_ge (Nat.find_min hex (by omega))
      have hmem_j : z ∈ Metric.ball (0 : Vec3) ((1 / 2 : ℝ) ^ j * R) := by
        simpa [Metric.mem_ball, dist_zero_right] using hj_high
      have hinv_le : (‖z‖ ^ 2)⁻¹ ≤ 4 * (4 : ℝ) ^ j / R ^ 2 := by
        have hpos_low : 0 < ((1 / 2 : ℝ) ^ (j + 1) * R) ^ 2 := by positivity
        have hsq_low : ((1 / 2 : ℝ) ^ (j + 1) * R) ^ 2 ≤ ‖z‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hj_low 2
        have h1 : (‖z‖ ^ 2)⁻¹ ≤ (((1 / 2 : ℝ) ^ (j + 1) * R) ^ 2)⁻¹ :=
          inv_anti₀ hpos_low hsq_low
        have h2 : (((1 / 2 : ℝ) ^ (j + 1) * R) ^ 2)⁻¹ = 4 * (4 : ℝ) ^ j / R ^ 2 := by
          have hp : (((1 / 2 : ℝ) ^ (j + 1)) ^ 2)⁻¹ = 4 * (4 : ℝ) ^ j := by
            induction j with
            | zero => norm_num
            | succ m ih =>
              have hstep : (((1 / 2 : ℝ) ^ (m + 2)) ^ 2) = (1 / 4 : ℝ) * (((1 / 2 : ℝ) ^ (m + 1)) ^ 2) := by
                ring
              rw [hstep, mul_inv, ih]; norm_num; ring
          rw [mul_pow, mul_inv, hp, div_eq_mul_inv]
        rwa [h2] at h1
      calc ENNReal.ofReal ((‖z‖ ^ 2)⁻¹)
          ≤ ENNReal.ofReal (4 * (4 : ℝ) ^ j / R ^ 2) := ENNReal.ofReal_le_ofReal hinv_le
        _ = g j z := by dsimp [g]; rw [Set.indicator_of_mem hmem_j]
        _ ≤ ∑' k : ℕ, g k z := ENNReal.le_tsum (f := fun k => g k z) j
  have hlint_le :
      (∫⁻ z in Metric.ball (0 : Vec3) R, ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume) ≤
        ENNReal.ofReal (8 * V1 * R) := by
    calc (∫⁻ z in Metric.ball (0 : Vec3) R, ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume)
        ≤ ∫⁻ z in Metric.ball (0 : Vec3) R, (∑' j : ℕ, g j z) ∂volume :=
          setLIntegral_mono (Measurable.tsum hg_meas) hpw
      _ ≤ ∫⁻ z : Vec3, (∑' j : ℕ, g j z) ∂volume :=
          lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ∑' j : ℕ, ∫⁻ z : Vec3, g j z ∂volume :=
          lintegral_tsum fun j => (hg_meas j).aemeasurable
      _ = ∑' j : ℕ, ENNReal.ofReal ((4 * V1 * R) * (1 / 2 : ℝ) ^ j) := by
          congr 1; ext j
          dsimp [g]
          rw [lintegral_indicator measurableSet_ball, setLIntegral_const,
            volume_ball_vec3 (by positivity), hV1_eq, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow : (4 : ℝ) ^ j * ((1 / 2 : ℝ) ^ j) ^ 3 = (1 / 2 : ℝ) ^ j := by
            induction j with
            | zero => norm_num
            | succ m ih =>
              calc (4 : ℝ) ^ (m + 1) * ((1 / 2 : ℝ) ^ (m + 1)) ^ 3
                  = (1 / 2 : ℝ) * ((4 : ℝ) ^ m * ((1 / 2 : ℝ) ^ m) ^ 3) := by ring
                _ = (1 / 2 : ℝ) ^ (m + 1) := by rw [ih]; ring
          calc (4 * (4 : ℝ) ^ j / R ^ 2) * ((((1 / 2 : ℝ) ^ j * R) ^ 3) * V1)
              = (4 * V1 * (R ^ 3 / R ^ 2)) * ((4 : ℝ) ^ j * ((1 / 2 : ℝ) ^ j) ^ 3) := by ring
            _ = (4 * V1 * R) * (1 / 2 : ℝ) ^ j := by
                rw [hpow]; field_simp [ne_of_gt hR]
      _ = ENNReal.ofReal (∑' j : ℕ, (4 * V1 * R) * (1 / 2 : ℝ) ^ j) := by
          have hsumm : Summable (fun j : ℕ => (4 * V1 * R) * (1 / 2 : ℝ) ^ j) :=
            (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
          rw [ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsumm]
      _ = ENNReal.ofReal (8 * V1 * R) := by
          congr 1
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          ring
  have hint : IntegrableOn (fun z : Vec3 => (‖z‖ ^ 2)⁻¹) (Metric.ball (0 : Vec3) R) volume := by
    refine ⟨(continuous_norm.pow 2).measurable.inv.aestronglyMeasurable, ?_⟩
    change (∫⁻ z in Metric.ball (0 : Vec3) R, ‖(‖z‖ ^ 2)⁻¹‖ₑ ∂volume) < ⊤
    have heq : ∀ z : Vec3, ‖(‖z‖ ^ 2)⁻¹‖ₑ = ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) := fun z => by
      rw [← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖z‖))]
    simp_rw [heq]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun z => inv_nonneg.mpr (sq_nonneg ‖z‖))
  have hle : ENNReal.ofReal (∫ z in Metric.ball (0 : Vec3) R, (‖z‖ ^ 2)⁻¹) ≤
      ENNReal.ofReal (8 * V1 * R) := by
    rwa [hofReal]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle

/-- Dyadic-annulus `L¹` bound for `(‖z‖⁴)⁻¹` outside `B(0, R) ⊆ ℝ³`:
`∫_{‖z‖ ≥ R} (‖z‖⁴)⁻¹ dz ≤ 16 · vol(B₁) / R`. -/
lemma integrableOn_compl_ball_inv_norm_pow4_3 {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun z : Vec3 => (‖z‖ ^ 4)⁻¹) (Metric.ball (0 : Vec3) R)ᶜ volume ∧
      (∫ z in (Metric.ball (0 : Vec3) R)ᶜ, (‖z‖ ^ 4)⁻¹) ≤
        16 * (volume (Metric.ball (0 : Vec3) 1)).toReal / R := by
  let V1 : ℝ := (volume (Metric.ball (0 : Vec3) 1)).toReal
  have hV1_nn : 0 ≤ V1 := ENNReal.toReal_nonneg
  have hV1_eq : volume (Metric.ball (0 : Vec3) 1) = ENNReal.ofReal V1 :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  let g : ℕ → Vec3 → ℝ≥0∞ := fun j z =>
    (Metric.ball (0 : Vec3) ((2 : ℝ) ^ (j + 1) * R)).indicator
      (fun _ => ENNReal.ofReal ((1 / 16 : ℝ) ^ j / R ^ 4)) z
  have hg_meas : ∀ j : ℕ, Measurable (g j) := fun j =>
    measurable_const.indicator measurableSet_ball
  have hpw : ∀ z ∈ (Metric.ball (0 : Vec3) R)ᶜ,
      ENNReal.ofReal ((‖z‖ ^ 4)⁻¹) ≤ ∑' j : ℕ, g j z := by
    intro z hz
    have hz_ge : R ≤ ‖z‖ := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hex : ∃ n : ℕ, ‖z‖ < (2 : ℝ) ^ n * R := by
      obtain ⟨n, hn⟩ := exists_nat_gt (‖z‖ / R)
      refine ⟨n, ?_⟩
      have h1 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self : n < 2 ^ n)
      have h2 : ‖z‖ / R < (2 : ℝ) ^ n := lt_trans hn h1
      rwa [div_lt_iff₀ hR] at h2
    classical
    let n := Nat.find hex
    have hn_spec : ‖z‖ < (2 : ℝ) ^ n * R := Nat.find_spec hex
    have hn_ne : n ≠ 0 := by
      intro h0; rw [h0, pow_zero, one_mul] at hn_spec; linarith
    let j := n - 1
    have hnj : n = j + 1 := (Nat.succ_pred_eq_of_ne_zero hn_ne).symm
    have hj_high : ‖z‖ < (2 : ℝ) ^ (j + 1) * R := by rwa [← hnj]
    have hj_low : (2 : ℝ) ^ j * R ≤ ‖z‖ :=
      le_of_not_gt (Nat.find_min hex (by omega))
    have hmem_j : z ∈ Metric.ball (0 : Vec3) ((2 : ℝ) ^ (j + 1) * R) := by
      simpa [Metric.mem_ball, dist_zero_right] using hj_high
    have hinv_le : (‖z‖ ^ 4)⁻¹ ≤ (1 / 16 : ℝ) ^ j / R ^ 4 := by
      have hpos_low : 0 < ((2 : ℝ) ^ j * R) ^ 4 := by positivity
      have hpow_low : ((2 : ℝ) ^ j * R) ^ 4 ≤ ‖z‖ ^ 4 :=
        pow_le_pow_left₀ (by positivity) hj_low 4
      have h1 : (‖z‖ ^ 4)⁻¹ ≤ (((2 : ℝ) ^ j * R) ^ 4)⁻¹ :=
        inv_anti₀ hpos_low hpow_low
      have h2 : (((2 : ℝ) ^ j * R) ^ 4)⁻¹ = (1 / 16 : ℝ) ^ j / R ^ 4 := by
        have hp : (((2 : ℝ) ^ j) ^ 4)⁻¹ = (1 / 16 : ℝ) ^ j := by
          induction j with
          | zero => norm_num
          | succ m ih =>
            have hstep : (((2 : ℝ) ^ (m + 1)) ^ 4) = 16 * (((2 : ℝ) ^ m) ^ 4) := by ring
            rw [hstep, mul_inv, ih]; ring
        rw [mul_pow, mul_inv, hp, ← div_eq_mul_inv]
      rwa [h2] at h1
    calc ENNReal.ofReal ((‖z‖ ^ 4)⁻¹)
        ≤ ENNReal.ofReal ((1 / 16 : ℝ) ^ j / R ^ 4) := ENNReal.ofReal_le_ofReal hinv_le
      _ = g j z := by dsimp [g]; rw [Set.indicator_of_mem hmem_j]
      _ ≤ ∑' k : ℕ, g k z := ENNReal.le_tsum (f := fun k => g k z) j
  have hlint_le :
      (∫⁻ z in (Metric.ball (0 : Vec3) R)ᶜ, ENNReal.ofReal ((‖z‖ ^ 4)⁻¹) ∂volume) ≤
        ENNReal.ofReal (16 * V1 / R) := by
    calc (∫⁻ z in (Metric.ball (0 : Vec3) R)ᶜ, ENNReal.ofReal ((‖z‖ ^ 4)⁻¹) ∂volume)
        ≤ ∫⁻ z in (Metric.ball (0 : Vec3) R)ᶜ, (∑' j : ℕ, g j z) ∂volume :=
          setLIntegral_mono (Measurable.tsum hg_meas) hpw
      _ ≤ ∫⁻ z : Vec3, (∑' j : ℕ, g j z) ∂volume :=
          lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ∑' j : ℕ, ∫⁻ z : Vec3, g j z ∂volume :=
          lintegral_tsum fun j => (hg_meas j).aemeasurable
      _ = ∑' j : ℕ, ENNReal.ofReal ((8 * V1 / R) * (1 / 2 : ℝ) ^ j) := by
          congr 1; ext j
          dsimp [g]
          rw [lintegral_indicator measurableSet_ball, setLIntegral_const,
            volume_ball_vec3 (by positivity), hV1_eq, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow : (1 / 16 : ℝ) ^ j * ((2 : ℝ) ^ (j + 1)) ^ 3 = 8 * (1 / 2 : ℝ) ^ j := by
            induction j with
            | zero => norm_num
            | succ m ih =>
              calc (1 / 16 : ℝ) ^ (m + 1) * ((2 : ℝ) ^ (m + 2)) ^ 3
                  = (1 / 2 : ℝ) * ((1 / 16 : ℝ) ^ m * ((2 : ℝ) ^ (m + 1)) ^ 3) := by ring
                _ = 8 * (1 / 2 : ℝ) ^ (m + 1) := by rw [ih]; ring
          calc ((1 / 16 : ℝ) ^ j / R ^ 4) * ((((2 : ℝ) ^ (j + 1) * R) ^ 3) * V1)
              = (V1 * (R ^ 3 / R ^ 4)) * ((1 / 16 : ℝ) ^ j * ((2 : ℝ) ^ (j + 1)) ^ 3) := by ring
            _ = (8 * V1 / R) * (1 / 2 : ℝ) ^ j := by
                rw [hpow]; field_simp [ne_of_gt hR]
      _ = ENNReal.ofReal (∑' j : ℕ, (8 * V1 / R) * (1 / 2 : ℝ) ^ j) := by
          have hsumm : Summable (fun j : ℕ => (8 * V1 / R) * (1 / 2 : ℝ) ^ j) :=
            (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
          rw [ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsumm]
      _ = ENNReal.ofReal (16 * V1 / R) := by
          congr 1
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          ring
  have hint : IntegrableOn (fun z : Vec3 => (‖z‖ ^ 4)⁻¹) (Metric.ball (0 : Vec3) R)ᶜ volume := by
    refine ⟨(continuous_norm.pow 4).measurable.inv.aestronglyMeasurable, ?_⟩
    change (∫⁻ z in (Metric.ball (0 : Vec3) R)ᶜ, ‖(‖z‖ ^ 4)⁻¹‖ₑ ∂volume) < ⊤
    have heq : ∀ z : Vec3, ‖(‖z‖ ^ 4)⁻¹‖ₑ = ENNReal.ofReal ((‖z‖ ^ 4)⁻¹) := fun z => by
      rw [← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    simp_rw [heq]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun z => inv_nonneg.mpr (by positivity))
  have hle : ENNReal.ofReal (∫ z in (Metric.ball (0 : Vec3) R)ᶜ, (‖z‖ ^ 4)⁻¹) ≤
      ENNReal.ofReal (16 * V1 / R) := by
    rwa [hofReal]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle

/-- Almost-everywhere Fourier inversion for `F ∈ L²(ℝ³, ℂ) ∩ L¹(ℝ³, ℂ)`:
`(𝓕⁻ F)(x) = ∫ ξ : ℝ³, 𝐞(⟪ξ, x⟫) • F(ξ)` for a.e. `x ∈ ℝ³`. -/
lemma fourierInv_ae_eq_of_memLp_integrable {F : Vec3 → ℂ}
    (hF2 : MemLp F 2 (volume : Measure Vec3))
    (hF1 : Integrable F (volume : Measure Vec3)) :
    (((𝓕⁻ (hF2.toLp F) : L2Vec3C) : Vec3 → ℂ)) =ᵐ[volume]
      fun x : Vec3 => ∫ ξ : Vec3, Real.fourierChar (inner ℝ ξ x) • F ξ := by
  let uF : L2Vec3C := hF2.toLp F
  let w : L2Vec3C := 𝓕⁻ uF
  have hfw : (𝓕 w : L2Vec3C) = uF :=
    (Lp.fourierTransformₗᵢ Vec3 ℂ).apply_symm_apply uF
  let w_inv : Vec3 → ℂ := fun x =>
    VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ Vec3) F x
  have hw_inv_eq : ∀ x : Vec3,
      w_inv x = ∫ ξ : Vec3, Real.fourierChar (inner ℝ ξ x) • F ξ := by
    intro x
    dsimp [w_inv, VectorFourier.fourierIntegral]
    simp only [neg_neg]
  have hw_inv_cont : Continuous w_inv :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner.neg hF1
  have hloc1 : LocallyIntegrable (w : Vec3 → ℂ) volume :=
    (Lp.memLp w).locallyIntegrable one_le_two
  have hloc2 : LocallyIntegrable w_inv volume := hw_inv_cont.locallyIntegrable
  have hzero : ((w : Vec3 → ℂ) - w_inv) =ᵐ[volume] 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (hloc1.sub hloc2)
    intro g hg_smooth hg_cpt
    have hg_L2 : MemLp g 2 volume :=
      hg_smooth.continuous.memLp_of_hasCompactSupport hg_cpt
    have hg_L1 : Integrable g volume :=
      hg_smooth.continuous.integrable_of_hasCompactSupport hg_cpt
    let hgC : MemLp (fun x : Vec3 => (g x : ℂ)) 2 volume :=
      Complex.ofRealCLM.comp_memLp' hg_L2
    let ug : L2Vec3C := hgC.toLp (fun x : Vec3 => (g x : ℂ))
    have h1 : (∫ x : Vec3, g x • (w : Vec3 → ℂ) x) =
        ∫ ξ : Vec3,
          (∫ x : Vec3, Real.fourierChar (inner ℝ ξ x) • (g x : ℂ)) * F ξ := by
      have hinner : (∫ x : Vec3, g x • (w : Vec3 → ℂ) x) = inner ℂ ug w := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hgC.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul, mul_comm]
      have hfug_ae := ae_l2Fourier3_eq_fourier hg_L1 hg_L2
      rw [hinner, ← (Lp.fourierTransformₗᵢ Vec3 ℂ).inner_map_map ug w]
      change inner ℂ (𝓕 ug : L2Vec3C) (𝓕 w : L2Vec3C) = _
      rw [hfw, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hfug_ae, hF2.coeFn_toLp] with ξ hξ hFξ
      have hfug : ((𝓕 ug : L2Vec3C) : Vec3 → ℂ) ξ = l2Fourier3 g ξ := by
        rw [l2Fourier3_eq_of_memLp hg_L2]
      change inner ℂ (((𝓕 ug : L2Vec3C) : Vec3 → ℂ) ξ) ((uF : Vec3 → ℂ) ξ) = _
      rw [hfug, hFξ, hξ, RCLike.inner_apply, mul_comm (F ξ)]
      congr 1
      have hfour_def : 𝓕 (fun x : Vec3 => (g x : ℂ)) ξ =
          ∫ x : Vec3, Real.fourierChar (-inner ℝ x ξ) • (g x : ℂ) := by
        simp [Real.fourier_eq]
      rw [hfour_def, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Circle.smul_def, smul_eq_mul, map_mul, Complex.conj_ofReal]
      have hchar_conj :
          (starRingEnd ℂ) (Real.fourierChar (-inner ℝ x ξ) : ℂ) =
            (Real.fourierChar (inner ℝ ξ x) : ℂ) := by
        rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
        congr 1
        simp [real_inner_comm]
        exact Or.inl (map_ofNat (starRingEnd ℂ) 2)
      rw [hchar_conj, Circle.smul_def, smul_eq_mul]
    have h2 : (∫ x : Vec3, g x • w_inv x) =
        ∫ ξ : Vec3,
          (∫ x : Vec3, Real.fourierChar (inner ℝ ξ x) • (g x : ℂ)) * F ξ := by
      have hgC_L1 : Integrable (fun x : Vec3 => (g x : ℂ)) volume :=
        Complex.ofRealCLM.integrable_comp hg_L1
      have hL_cont : Continuous fun p : Vec3 × Vec3 => ((-innerₗ Vec3) p.1) p.2 :=
        continuous_inner.neg
      have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
        (e := Real.fourierChar) (μ := (volume : Measure Vec3)) (ν := (volume : Measure Vec3))
        (L := -innerₗ Vec3) Real.continuous_fourierChar hL_cont hF1 hgC_L1
      have h2a : (∫ x : Vec3, g x • w_inv x) =
          ∫ x : Vec3,
            VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ Vec3) F x •
              (g x : ℂ) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only [w_inv]
        rw [Complex.real_smul, smul_eq_mul, mul_comm]
      rw [h2a, hflip]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only [VectorFourier.fourierIntegral]
      simp only [LinearMap.flip_apply, LinearMap.neg_apply, neg_neg, smul_eq_mul,
        mul_comm (F ξ)]
      rfl
    have hsub :
        (fun x : Vec3 => g x • ((w : Vec3 → ℂ) - w_inv) x) =
          fun x : Vec3 => g x • (w : Vec3 → ℂ) x - g x • w_inv x := by
      ext x; simp [Pi.sub_apply, smul_sub]
    have hint1 : Integrable (fun x : Vec3 => g x • (w : Vec3 → ℂ) x) volume :=
      hloc1.integrable_smul_left_of_hasCompactSupport hg_smooth.continuous hg_cpt
    have hint2 : Integrable (fun x : Vec3 => g x • w_inv x) volume :=
      hloc2.integrable_smul_left_of_hasCompactSupport hg_smooth.continuous hg_cpt
    rw [hsub, integral_sub hint1 hint2, h1, h2, sub_self]
  filter_upwards [hzero] with x hx
  rw [sub_eq_zero.mp hx, hw_inv_eq x]

private lemma sum_range_two_pow_le (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 : ℝ) ^ k ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hp : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
    have hsucc : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
    linarith

private lemma sum_filter_two_pow_le (B : ℝ) (hB : 0 ≤ B) (m : ℕ) :
    ∑ k ∈ (Finset.range m).filter (fun k : ℕ => (2 : ℝ) ^ k ≤ B), (2 : ℝ) ^ k ≤ 2 * B := by
  induction m with
  | zero => simp; positivity
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with hn
    · rw [Finset.sum_insert (by simp)]
      have hsub : ∑ k ∈ (Finset.range n).filter (fun k : ℕ => (2 : ℝ) ^ k ≤ B), (2 : ℝ) ^ k ≤
          ∑ k ∈ Finset.range n, (2 : ℝ) ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => by positivity
      linarith [sum_range_two_pow_le n]
    · exact ih

/-- Critical 3D Sobolev embedding `H^{1/2}(ℝ³) ↪ L³(ℝ³)` via Chemin's dyadic frequency-splitting
and Plancherel–Chebyshev level-set summation. -/
theorem memLp_three_of_memH12_3 {h : Vec3 → ℝ} (hh : MemH12_3 h) :
    MemLp h 3 (volume : Measure Vec3) := by
  rcases hh with ⟨hh_L2, hh_H12⟩
  rw [memLp_iff,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hh_L2.aestronglyMeasurable,
    ENNReal.toReal_ofNat, one_div]
  apply (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < (3 : ℝ)⁻¹)).mpr
  have henorm_cubed : ∀ x : Vec3,
      ‖h x‖ₑ ^ (3 : ℝ) = ENNReal.ofReal (|h x| ^ 3) := by
    intro x
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← ofReal_norm,
      Real.norm_eq_abs, ENNReal.ofReal_pow (abs_nonneg _)]
  simp_rw [henorm_cubed]
  let F : Vec3 → ℂ := l2Fourier3 h
  have hF2 : MemLp F 2 volume := memLp_l2Fourier3 h
  let hhC : MemLp (fun x : Vec3 => (h x : ℂ)) 2 volume :=
    Complex.ofRealCLM.comp_memLp' hh_L2
  let uh : L2Vec3C := hhC.toLp (fun x : Vec3 => (h x : ℂ))
  have hfuh : (𝓕 uh : L2Vec3C) = hF2.toLp F := by
    rw [Lp.ext_iff]
    filter_upwards [hF2.coeFn_toLp] with ξ hξ
    dsimp [F] at hξ ⊢
    rw [hξ, l2Fourier3_eq_of_memLp hh_L2]
  have huh_inv : uh = (𝓕⁻ (hF2.toLp F) : L2Vec3C) := by
    rw [← hfuh]
    exact ((Lp.fourierTransformₗᵢ Vec3 ℂ).symm_apply_apply uh).symm
  let V1 : ℝ := (volume (Metric.ball (0 : Vec3) 1)).toReal
  have hV1_nn : 0 ≤ V1 := ENNReal.toReal_nonneg
  let M : ℝ := ∫ ξ : Vec3, (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖F ξ‖ ^ 2
  have hM_nn : 0 ≤ M := integral_nonneg fun ξ => by positivity
  let K0 : ℝ := 4 * V1 + 1
  let M0 : ℝ := M + 1
  have hK0_pos : 0 < K0 := by dsimp [K0]; positivity
  have hM0_pos : 0 < M0 := by dsimp [M0]; positivity
  let S : ℝ := K0 * M0
  have hS_pos : 0 < S := mul_pos hK0_pos hM0_pos
  have hsqrtS_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS_pos
  have hsq_S : (Real.sqrt S) ^ 2 = K0 * M0 := Real.sq_sqrt (le_of_lt hS_pos)
  let R : ℕ → ℝ := fun k => (2 : ℝ) ^ k / (2 * Real.sqrt S)
  have hR_pos : ∀ k : ℕ, 0 < R k := fun k => div_pos (by positivity) (by positivity)
  -- Level-set bound at threshold `2^k` via low/high frequency split at `R k`
  have hlevel : ∀ k : ℕ, ∃ g_k : Vec3 → ℝ,
      AEStronglyMeasurable g_k volume ∧
      (∀ x : Vec3, 0 ≤ g_k x) ∧
      (∀ᵐ x : Vec3 ∂volume,
        (8 : ℝ≥0∞) ^ k *
            {y : Vec3 | (2 : ℝ) ^ k < |h y|}.indicator (fun _ => (1 : ℝ≥0∞)) x ≤
          ENNReal.ofReal (g_k x)) ∧
      (∫⁻ x : Vec3, ENNReal.ofReal (g_k x) ∂volume) =
        ∫⁻ ξ : Vec3,
          ENNReal.ofReal
            (4 * (2 : ℝ) ^ k *
              (Metric.ball (0 : Vec3) (R k))ᶜ.indicator (fun z => ‖F z‖ ^ 2) ξ) ∂volume := by
    intro k
    let Bk : Set Vec3 := Metric.ball (0 : Vec3) (R k)
    let Flow : Vec3 → ℂ := Bk.indicator F
    let Fhigh : Vec3 → ℂ := Bkᶜ.indicator F
    have hFlow2 : MemLp Flow 2 volume := hF2.indicator measurableSet_ball.nullMeasurableSet
    have hFhigh2 : MemLp Fhigh 2 volume :=
      hF2.indicator measurableSet_ball.compl.nullMeasurableSet
    let α : ℝ := K0 * R k / Real.sqrt S
    have hα_pos : 0 < α := div_pos (mul_pos hK0_pos (hR_pos k)) hsqrtS_pos
    have hFlow1_and_le : Integrable Flow volume ∧ (∫ ξ : Vec3, ‖Flow ξ‖) ≤ (2 : ℝ) ^ k / 2 := by
      have hinv_int := integrableOn_ball_inv_norm3 (hR_pos k)
      let dom : Vec3 → ℝ := fun ξ =>
        (1 / (2 * α)) * Bk.indicator (fun z => ‖z‖⁻¹) ξ +
          (α / 2) * ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖F ξ‖ ^ 2)
      have hdom_int : Integrable dom volume :=
        ((hinv_int.1.integrable_indicator measurableSet_ball).const_mul _).add
          (hh_H12.const_mul _)
      have hpw_ae : ∀ᵐ ξ : Vec3 ∂volume, ‖Flow ξ‖ ≤ dom ξ := by
        have hne0 : ∀ᵐ ξ : Vec3 ∂volume, ξ ≠ 0 := by
          rw [ae_iff]
          simp
        filter_upwards [hne0] with ξ hξ0
        dsimp [Flow, dom]
        by_cases hmem : ξ ∈ Bk
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
          have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
          have hαn_pos : 0 < α * ‖ξ‖ := mul_pos hα_pos hnorm_pos
          have hsq_αn : (Real.sqrt (α * ‖ξ‖)) ^ 2 = α * ‖ξ‖ :=
            Real.sq_sqrt (le_of_lt hαn_pos)
          have hsqrt_ne : Real.sqrt (α * ‖ξ‖) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hαn_pos)
          have hamgm : 0 ≤ (Real.sqrt (α * ‖ξ‖) * ‖F ξ‖ - 1 / Real.sqrt (α * ‖ξ‖)) ^ 2 :=
            sq_nonneg _
          have hexp : (Real.sqrt (α * ‖ξ‖) * ‖F ξ‖ - 1 / Real.sqrt (α * ‖ξ‖)) ^ 2 =
              α * ‖ξ‖ * ‖F ξ‖ ^ 2 - 2 * ‖F ξ‖ + 1 / (α * ‖ξ‖) := by
            calc (Real.sqrt (α * ‖ξ‖) * ‖F ξ‖ - 1 / Real.sqrt (α * ‖ξ‖)) ^ 2
                = (Real.sqrt (α * ‖ξ‖)) ^ 2 * ‖F ξ‖ ^ 2 -
                    2 * (Real.sqrt (α * ‖ξ‖) * (1 / Real.sqrt (α * ‖ξ‖))) * ‖F ξ‖ +
                    1 / (Real.sqrt (α * ‖ξ‖)) ^ 2 := by ring
              _ = α * ‖ξ‖ * ‖F ξ‖ ^ 2 - 2 * ‖F ξ‖ + 1 / (α * ‖ξ‖) := by
                  rw [hsq_αn, mul_one_div_cancel hsqrt_ne, mul_one]
          rw [hexp] at hamgm
          have h1 : 1 / (α * ‖ξ‖) = (1 / α) * ‖ξ‖⁻¹ := by
            rw [one_div, mul_inv, one_div]
          have hnorm_le_w : ‖ξ‖ ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow]
            calc ‖ξ‖ = Real.sqrt (‖ξ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg ξ)).symm
              _ ≤ Real.sqrt (1 + ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
          have hmul_w : α * ‖ξ‖ * ‖F ξ‖ ^ 2 ≤
              α * ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖F ξ‖ ^ 2) := by
            have hle : ‖ξ‖ * ‖F ξ‖ ^ 2 ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖F ξ‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hnorm_le_w (sq_nonneg _)
            calc α * ‖ξ‖ * ‖F ξ‖ ^ 2 = α * (‖ξ‖ * ‖F ξ‖ ^ 2) := by ring
              _ ≤ α * ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖F ξ‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hle (le_of_lt hα_pos)
          have hdiv2 : (1 / (2 * α)) * ‖ξ‖⁻¹ = (1 / (α * ‖ξ‖)) / 2 := by
            rw [h1, one_div, one_div]; ring_nf
          linarith
        · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, norm_zero]
          positivity
      have hint_Flow : Integrable Flow volume :=
        hdom_int.mono' hFlow2.aestronglyMeasurable hpw_ae
      refine ⟨hint_Flow, ?_⟩
      calc (∫ ξ : Vec3, ‖Flow ξ‖)
          ≤ ∫ ξ : Vec3, dom ξ := integral_mono_ae hint_Flow.norm hdom_int hpw_ae
        _ = (1 / (2 * α)) * (∫ ξ in Bk, ‖ξ‖⁻¹) + (α / 2) * M := by
            dsimp [dom, M]
            rw [integral_add ((hinv_int.1.integrable_indicator measurableSet_ball).const_mul _)
              (hh_H12.const_mul _),
              integral_const_mul, integral_const_mul, integral_indicator measurableSet_ball]
        _ ≤ (1 / (2 * α)) * (K0 * (R k) ^ 2) + (α / 2) * M0 := by
            have h1 : (∫ ξ in Bk, ‖ξ‖⁻¹) ≤ K0 * (R k) ^ 2 := by
              have hb := hinv_int.2
              dsimp [K0]
              nlinarith [sq_nonneg (R k)]
            have h2 : M ≤ M0 := by dsimp [M0]; linarith
            exact add_le_add
              (mul_le_mul_of_nonneg_left h1 (by positivity))
              (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = (2 : ℝ) ^ k / 2 := by
            dsimp [α, R]
            have hsqrt_ne : Real.sqrt S ≠ 0 := ne_of_gt hsqrtS_pos
            have hK0_ne : K0 ≠ 0 := ne_of_gt hK0_pos
            have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
            field_simp [hsqrt_ne, hK0_ne, h2k_ne]
            rw [hsq_S]
            ring
    let ulow : L2Vec3C := 𝓕⁻ (hFlow2.toLp Flow)
    let uhigh : L2Vec3C := 𝓕⁻ (hFhigh2.toLp Fhigh)
    have htoLp_add : hF2.toLp F = hFlow2.toLp Flow + hFhigh2.toLp Fhigh := by
      rw [Lp.ext_iff]
      filter_upwards [hF2.coeFn_toLp,
        Lp.coeFn_add (hFlow2.toLp Flow) (hFhigh2.toLp Fhigh),
        hFlow2.coeFn_toLp, hFhigh2.coeFn_toLp] with ξ h1 h2 h3 h4
      rw [h1, h2, Pi.add_apply, h3, h4]
      exact (congrFun (Set.indicator_self_add_compl Bk F) ξ).symm
    have huh_split : uh = ulow + uhigh := by
      rw [huh_inv, htoLp_add]
      exact (Lp.fourierTransformₗᵢ Vec3 ℂ).symm.map_add _ _
    have hulow_ae := fourierInv_ae_eq_of_memLp_integrable hFlow2 hFlow1_and_le.1
    have hulow_bound : ∀ᵐ x : Vec3 ∂volume, ‖(ulow : Vec3 → ℂ) x‖ ≤ (2 : ℝ) ^ k / 2 := by
      filter_upwards [hulow_ae] with x hx
      rw [hx]
      calc ‖∫ ξ : Vec3, Real.fourierChar (inner ℝ ξ x) • Flow ξ‖
          ≤ ∫ ξ : Vec3, ‖Real.fourierChar (inner ℝ ξ x) • Flow ξ‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ ξ : Vec3, ‖Flow ξ‖ := by
            refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
            dsimp only
            rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
        _ ≤ (2 : ℝ) ^ k / 2 := hFlow1_and_le.2
    refine ⟨fun x => 4 * (2 : ℝ) ^ k * ‖(uhigh : Vec3 → ℂ) x‖ ^ 2,
      ((Lp.memLp uhigh).aestronglyMeasurable.norm.pow 2).const_mul _,
      fun x => by positivity, ?_, ?_⟩
    · filter_upwards [hhC.coeFn_toLp, huh_split ▸ Lp.coeFn_add ulow uhigh, hulow_bound]
        with x hxh hsplit hlow
      by_cases hgt : (2 : ℝ) ^ k < |h x|
      · have hmem : x ∈ {y : Vec3 | (2 : ℝ) ^ k < |h y|} := hgt
        rw [Set.indicator_of_mem hmem, mul_one]
        have hnorm_uh : |h x| ≤ ‖(ulow : Vec3 → ℂ) x‖ + ‖(uhigh : Vec3 → ℂ) x‖ := by
          have h1 : ‖(h x : ℂ)‖ = |h x| := by rw [Complex.norm_real, Real.norm_eq_abs]
          rw [← h1, ← hxh, hsplit, Pi.add_apply]
          exact norm_add_le _ _
        have hhigh_ge : (2 : ℝ) ^ k / 2 ≤ ‖(uhigh : Vec3 → ℂ) x‖ := by linarith
        have hsq_ge : ((2 : ℝ) ^ k / 2) ^ 2 ≤ ‖(uhigh : Vec3 → ℂ) x‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hhigh_ge 2
        have h8k_le : (8 : ℝ) ^ k ≤ 4 * (2 : ℝ) ^ k * ‖(uhigh : Vec3 → ℂ) x‖ ^ 2 := by
          have hp : ∀ n : ℕ, (4 * (2 : ℝ) ^ n) * ((2 : ℝ) ^ n / 2) ^ 2 = (8 : ℝ) ^ n := by
            intro n
            induction n with
            | zero => norm_num
            | succ m ih =>
              calc (4 * (2 : ℝ) ^ (m + 1)) * ((2 : ℝ) ^ (m + 1) / 2) ^ 2
                  = 8 * ((4 * (2 : ℝ) ^ m) * ((2 : ℝ) ^ m / 2) ^ 2) := by ring
                _ = (8 : ℝ) ^ (m + 1) := by rw [ih]; ring
          calc (8 : ℝ) ^ k = (4 * (2 : ℝ) ^ k) * ((2 : ℝ) ^ k / 2) ^ 2 := (hp k).symm
            _ ≤ 4 * (2 : ℝ) ^ k * ‖(uhigh : Vec3 → ℂ) x‖ ^ 2 :=
                mul_le_mul_of_nonneg_left hsq_ge (by positivity)
        have hof8 : (8 : ℝ≥0∞) ^ k = ENNReal.ofReal ((8 : ℝ) ^ k) := by
          rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 8)]; norm_num
        rw [hof8]
        exact ENNReal.ofReal_le_ofReal h8k_le
      · have hnot : x ∉ {y : Vec3 | (2 : ℝ) ^ k < |h y|} := hgt
        rw [Set.indicator_of_notMem hnot, mul_zero]
        exact zero_le
    · have huhigh_planch :
          (∫ x : Vec3, ‖(uhigh : Vec3 → ℂ) x‖ ^ 2) =
            ∫ ξ : Vec3, Bkᶜ.indicator (fun z => ‖F z‖ ^ 2) ξ := by
        rw [← norm_sq_L2Vec3C uhigh]
        have hiso : ‖uhigh‖ = ‖hFhigh2.toLp Fhigh‖ :=
          (Lp.fourierTransformₗᵢ Vec3 ℂ).symm.norm_map _
        rw [hiso, norm_sq_L2Vec3C (hFhigh2.toLp Fhigh)]
        refine integral_congr_ae ?_
        filter_upwards [hFhigh2.coeFn_toLp] with ξ hξ
        rw [hξ]
        dsimp [Fhigh]
        by_cases hm : ξ ∈ Bkᶜ
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
        · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, norm_zero,
            zero_pow two_ne_zero]
      have hint_uhigh_sq : Integrable (fun x : Vec3 => ‖(uhigh : Vec3 → ℂ) x‖ ^ 2) volume :=
        (Lp.memLp uhigh).norm.integrable_sq
      have hint_Fhigh_sq :
          Integrable (fun ξ : Vec3 => Bkᶜ.indicator (fun z => ‖F z‖ ^ 2) ξ) volume :=
        (integrable_norm_sq_l2Fourier3 h).indicator measurableSet_ball.compl
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_uhigh_sq.const_mul _)
        (Eventually.of_forall fun _ => by positivity),
        ← ofReal_integral_eq_lintegral_ofReal (hint_Fhigh_sq.const_mul _)
        (Eventually.of_forall fun ξ =>
          mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => sq_nonneg _) ξ)),
        integral_const_mul, integral_const_mul, huhigh_planch]
  choose g_k hg_meas hg_nn hg_ae hg_lint using hlevel
  have hae_all : ∀ᵐ x : Vec3 ∂volume,
      ENNReal.ofReal (|h x| ^ 3) ≤
        ENNReal.ofReal ((h x) ^ 2) + 8 * ∑' k : ℕ, ENNReal.ofReal (g_k k x) := by
    filter_upwards [ae_all_iff.mpr hg_ae] with x hx
    by_cases hle1 : |h x| ≤ 1
    · have hcubed : |h x| ^ 3 ≤ (h x) ^ 2 := by
        have hsq : |h x| ^ 2 = (h x) ^ 2 := sq_abs (h x)
        calc |h x| ^ 3 = |h x| * |h x| ^ 2 := by ring
          _ ≤ 1 * |h x| ^ 2 := mul_le_mul_of_nonneg_right hle1 (sq_nonneg _)
          _ = (h x) ^ 2 := by rw [one_mul, hsq]
      exact le_trans (ENNReal.ofReal_le_ofReal hcubed) le_self_add
    · have hgt1 : 1 < |h x| := lt_of_not_ge hle1
      have hex : ∃ n : ℕ, |h x| ≤ (2 : ℝ) ^ n := by
        obtain ⟨n, hn⟩ := exists_nat_gt |h x|
        have h1 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self : n < 2 ^ n)
        exact ⟨n, le_of_lt (lt_trans hn h1)⟩
      classical
      let n := Nat.find hex
      have hn_spec : |h x| ≤ (2 : ℝ) ^ n := Nat.find_spec hex
      have hn_ne : n ≠ 0 := by
        intro h0; rw [h0, pow_zero] at hn_spec; linarith
      let k := n - 1
      have hnk : n = k + 1 := (Nat.succ_pred_eq_of_ne_zero hn_ne).symm
      have hk_hi : |h x| ≤ (2 : ℝ) ^ (k + 1) := by rwa [← hnk]
      have hk_lo : (2 : ℝ) ^ k < |h x| := lt_of_not_ge (Nat.find_min hex (by omega))
      have hcubed : |h x| ^ 3 ≤ 8 * (8 : ℝ) ^ k := by
        have hpow : ((2 : ℝ) ^ (k + 1)) ^ 3 = 8 * (8 : ℝ) ^ k := by
          induction k with
          | zero => norm_num
          | succ m ih =>
            calc ((2 : ℝ) ^ (m + 2)) ^ 3 = 8 * (((2 : ℝ) ^ (m + 1)) ^ 3) := by ring
              _ = 8 * (8 : ℝ) ^ (m + 1) := by rw [ih]; ring
        calc |h x| ^ 3 ≤ ((2 : ℝ) ^ (k + 1)) ^ 3 :=
              pow_le_pow_left₀ (abs_nonneg _) hk_hi 3
          _ = 8 * (8 : ℝ) ^ k := hpow
      have hmem : x ∈ {y : Vec3 | (2 : ℝ) ^ k < |h y|} := hk_lo
      have hof : ENNReal.ofReal (8 * (8 : ℝ) ^ k) = 8 * (8 : ℝ≥0∞) ^ k := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
          ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 8)]
        norm_num
      have hterm : (8 : ℝ≥0∞) ^ k ≤ ENNReal.ofReal (g_k k x) := by
        have hxk := hx k
        rwa [Set.indicator_of_mem hmem, mul_one] at hxk
      calc ENNReal.ofReal (|h x| ^ 3)
          ≤ ENNReal.ofReal (8 * (8 : ℝ) ^ k) := ENNReal.ofReal_le_ofReal hcubed
        _ = 8 * (8 : ℝ≥0∞) ^ k := hof
        _ ≤ 8 * ENNReal.ofReal (g_k k x) := mul_le_mul_of_nonneg_left hterm zero_le
        _ ≤ 8 * ∑' j : ℕ, ENNReal.ofReal (g_k j x) :=
            mul_le_mul_of_nonneg_left
              (ENNReal.le_tsum (f := fun j => ENNReal.ofReal (g_k j x)) k) zero_le
        _ ≤ ENNReal.ofReal ((h x) ^ 2) + 8 * ∑' j : ℕ, ENNReal.ofReal (g_k j x) :=
            le_add_self
  have hfreq_tsum :
      (∑' k : ℕ, ∫⁻ x : Vec3, ENNReal.ofReal (g_k k x) ∂volume) < ⊤ := by
    simp_rw [hg_lint]
    rw [← lintegral_tsum fun k =>
      (((integrable_norm_sq_l2Fourier3 h).indicator measurableSet_ball.compl).const_mul _).aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    have hpw_freq : ∀ ξ : Vec3,
        (∑' k : ℕ,
          ENNReal.ofReal
            (4 * (2 : ℝ) ^ k *
              (Metric.ball (0 : Vec3) (R k))ᶜ.indicator (fun z => ‖F z‖ ^ 2) ξ)) ≤
          ENNReal.ofReal
            ((16 * Real.sqrt S) * ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖F ξ‖ ^ 2)) := by
      intro ξ
      let Bξ : ℝ := 2 * Real.sqrt S * ‖ξ‖
      have hBξ_nn : 0 ≤ Bξ := by dsimp [Bξ]; positivity
      obtain ⟨N, hN⟩ := exists_nat_gt Bξ
      have hvanish : ∀ k : ℕ, N ≤ k →
          4 * (2 : ℝ) ^ k *
            (Metric.ball (0 : Vec3) (R k))ᶜ.indicator (fun z => ‖F z‖ ^ 2) ξ = 0 := by
        intro k hk
        have hlt_ball : ξ ∈ Metric.ball (0 : Vec3) (R k) := by
          simp only [Metric.mem_ball, dist_zero_right]
          dsimp [R]
          rw [lt_div_iff₀ (by positivity : 0 < 2 * Real.sqrt S)]
          have h1 : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast (Nat.lt_two_pow_self : N < 2 ^ N)
          have h2 : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ one_le_two hk
          have heq_B : ‖ξ‖ * (2 * Real.sqrt S) = Bξ := by dsimp [Bξ]; ring
          linarith
        have hnot : ξ ∉ (Metric.ball (0 : Vec3) (R k))ᶜ := fun hc => hc hlt_ball
        rw [Set.indicator_of_notMem hnot, mul_zero]
      have hsumm_ξ : Summable (fun k : ℕ =>
          4 * (2 : ℝ) ^ k *
            (Metric.ball (0 : Vec3) (R k))ᶜ.indicator (fun z => ‖F z‖ ^ 2) ξ) :=
        summable_of_ne_finset_zero (s := Finset.range N) fun k hk => by
          rw [Finset.mem_range, not_lt] at hk
          exact hvanish k hk
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun k => mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => sq_nonneg _) ξ))
        hsumm_ξ]
      apply ENNReal.ofReal_le_ofReal
      rw [tsum_eq_sum (s := Finset.range N) fun k hk => by
        rw [Finset.mem_range, not_lt] at hk
        exact hvanish k hk]
      have hsum_eq :
          (∑ k ∈ Finset.range N,
            4 * (2 : ℝ) ^ k *
              (Metric.ball (0 : Vec3) (R k))ᶜ.indicator (fun z => ‖F z‖ ^ 2) ξ) =
            4 * (∑ k ∈ (Finset.range N).filter (fun k : ℕ => (2 : ℝ) ^ k ≤ Bξ), (2 : ℝ) ^ k) *
              ‖F ξ‖ ^ 2 := by
        rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hmem_iff : ξ ∈ (Metric.ball (0 : Vec3) (R k))ᶜ ↔ (2 : ℝ) ^ k ≤ Bξ := by
          simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
          dsimp [R, Bξ]
          rw [div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt S)]
          constructor <;> intro h <;> linarith
        by_cases hcond : (2 : ℝ) ^ k ≤ Bξ
        · simp [hcond, Set.indicator_of_mem (hmem_iff.mpr hcond), mul_assoc]
        · have hnot : ξ ∉ (Metric.ball (0 : Vec3) (R k))ᶜ := fun hm => hcond (hmem_iff.mp hm)
          simp [hcond, Set.indicator_of_notMem hnot]
      rw [hsum_eq]
      have hfilt := sum_filter_two_pow_le Bξ hBξ_nn N
      have hnorm_le_w : ‖ξ‖ ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        calc ‖ξ‖ = Real.sqrt (‖ξ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg ξ)).symm
          _ ≤ Real.sqrt (1 + ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
      calc 4 * (∑ k ∈ (Finset.range N).filter (fun k : ℕ => (2 : ℝ) ^ k ≤ Bξ), (2 : ℝ) ^ k) *
              ‖F ξ‖ ^ 2
          ≤ 4 * (2 * Bξ) * ‖F ξ‖ ^ 2 := by
            have h1 : 4 * (∑ k ∈ (Finset.range N).filter (fun k : ℕ => (2 : ℝ) ^ k ≤ Bξ), (2 : ℝ) ^ k) ≤
                4 * (2 * Bξ) := by linarith
            exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = (16 * Real.sqrt S) * (‖ξ‖ * ‖F ξ‖ ^ 2) := by dsimp [Bξ]; ring
        _ ≤ (16 * Real.sqrt S) * ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖F ξ‖ ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_right hnorm_le_w (sq_nonneg _)
    calc (∫⁻ ξ : Vec3,
            ∑' k : ℕ,
              ENNReal.ofReal
                (4 * (2 : ℝ) ^ k *
                  (Metric.ball (0 : Vec3) (R k))ᶜ.indicator (fun z => ‖F z‖ ^ 2) ξ) ∂volume)
        ≤ ∫⁻ ξ : Vec3,
            ENNReal.ofReal
              ((16 * Real.sqrt S) * ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖F ξ‖ ^ 2)) ∂volume :=
          lintegral_mono hpw_freq
      _ < ⊤ := by
          have hint_rhs : Integrable
              (fun ξ : Vec3 => (16 * Real.sqrt S) * ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖F ξ‖ ^ 2))
              volume := hh_H12.const_mul _
          rw [← ofReal_integral_eq_lintegral_ofReal hint_rhs
            (Eventually.of_forall fun _ => by positivity)]
          exact ENNReal.ofReal_lt_top
  have hh_sq_int : Integrable (fun x : Vec3 => (h x) ^ 2) volume := hh_L2.integrable_sq
  have hl2_lt : (∫⁻ x : Vec3, ENNReal.ofReal ((h x) ^ 2) ∂volume) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hh_sq_int
      (Eventually.of_forall fun x => sq_nonneg (h x))]
    exact ENNReal.ofReal_lt_top
  have hgk_aemeas : ∀ k : ℕ, AEMeasurable (fun x : Vec3 => ENNReal.ofReal (g_k k x)) volume :=
    fun k => (hg_meas k).aemeasurable.ennreal_ofReal
  calc (∫⁻ x : Vec3, ENNReal.ofReal (|h x| ^ 3) ∂volume)
      ≤ ∫⁻ x : Vec3,
          (ENNReal.ofReal ((h x) ^ 2) + 8 * ∑' k : ℕ, ENNReal.ofReal (g_k k x)) ∂volume :=
        lintegral_mono_ae hae_all
    _ = (∫⁻ x : Vec3, ENNReal.ofReal ((h x) ^ 2) ∂volume) +
          8 * (∑' k : ℕ, ∫⁻ x : Vec3, ENNReal.ofReal (g_k k x) ∂volume) := by
        rw [lintegral_add_left' hh_sq_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal,
          lintegral_const_mul'' 8 (AEMeasurable.tsum hgk_aemeas),
          lintegral_tsum hgk_aemeas]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hl2_lt, ENNReal.mul_lt_top ENNReal.coe_lt_top hfreq_tsum⟩

/-- Uniform `3D` Riesz potential (`|z|^{-2}` Newtonian gradient kernel) bound on the scale-critical
Besov space `B^{1/2}_{2,1}(ℝ³)`: there exists a universal constant `C ≥ 0` (depending only on `ℝ³`)
such that for every `g ∈ B^{1/2}_{2,1}(ℝ³)` and *every* center `x ∈ ℝ³`,
`z ↦ |g(x + z)| / ‖z‖²` is integrable on `ℝ³` and
`∫ z : ℝ³, |g(x + z)| / ‖z‖² ≤ C · besovB21Norm3 η (1/2) g`. -/
theorem riesz_potential_bound_of_memBesovB21_3_s12
    {η : Vec3 → ℝ} (hη : IsLittlewoodPaleyCutoff3 η)
    {g : Vec3 → ℝ} (hg_B : MemBesovB21_3 η (1 / 2) g) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : Vec3,
        Integrable (fun z : Vec3 => |g (x + z)| / ‖z‖ ^ 2) volume ∧
        (∫ z : Vec3, |g (x + z)| / ‖z‖ ^ 2) ≤ C * besovB21Norm3 η (1 / 2) g := by
  rcases hg_B with ⟨hg_L2, hg_summ⟩
  let V1 : ℝ := (volume (Metric.ball (0 : Vec3) 1)).toReal
  have hV1_nn : 0 ≤ V1 := ENNReal.toReal_nonneg
  let C_B : ℝ := 4 * V1 + 1 / 2
  have hCB_pos : 0 < C_B := by dsimp [C_B]; positivity
  let C : ℝ := 8 * V1 * C_B + 5 * Real.sqrt (V1 + 1)
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC_nn, fun x => ?_⟩
  -- Dyadic Littlewood–Paley pieces `u_k = 𝓕⁻(m_k · 𝓕 g)` in `L²(ℝ³)`
  let Fk : ℕ → Vec3 → ℂ := fun k ξ => (lpMultiplier3 η k ξ : ℂ) * l2Fourier3 g ξ
  have hFk2 : ∀ k : ℕ, MemLp (Fk k) 2 volume := by
    intro k
    have hm_meas : AEStronglyMeasurable (fun ξ : Vec3 => (lpMultiplier3 η k ξ : ℂ)) volume :=
      (Complex.continuous_ofReal.comp (continuous_lpMultiplier3 hη k)).aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq_norm
      (hm_meas.mul (memLp_l2Fourier3 g).aestronglyMeasurable)).mpr
    refine (integrable_lpMultiplier3_sq_mul_fourier hη k g).congr (Eventually.of_forall fun ξ => ?_)
    dsimp only [Pi.mul_apply]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hFk1 : ∀ k : ℕ,
      Integrable (Fk k) volume ∧
        (∫ ξ : Vec3, ‖Fk k ξ‖) ≤
          C_B * ((2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) * lpShellL2Norm3 η k g) := by
    intro k
    have hk := integrable_and_norm_lpMultiplier3_mul_fourier hη k g
    have hnorm_eq : ∀ ξ : Vec3, ‖Fk k ξ‖ = |lpMultiplier3 η k ξ| * ‖l2Fourier3 g ξ‖ := fun ξ => by
      dsimp [Fk]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine ⟨hk.1.mono'
      (((Complex.continuous_ofReal.comp (continuous_lpMultiplier3 hη k)).aestronglyMeasurable).mul
        (memLp_l2Fourier3 g).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => le_of_eq (hnorm_eq ξ)), ?_⟩
    simpa only [hnorm_eq] using hk.2
  let uk : ℕ → L2Vec3C := fun k => 𝓕⁻ ((hFk2 k).toLp (Fk k))
  have htrans : MeasurePreserving (fun z : Vec3 => x + z) volume volume :=
    measurePreserving_add_left volume x
  have hemb_trans : MeasurableEmbedding (fun z : Vec3 => x + z) :=
    (Homeomorph.addLeft x).measurableEmbedding
  -- Single-shell Riesz bound: `∫ ‖u_k(x + z)‖ / ‖z‖² dz ≤ C · 2^{k/2} · ‖P_k g‖_{L²}`
  have hshell_riesz : ∀ k : ℕ,
      Integrable (fun z : Vec3 => ‖(uk k : Vec3 → ℂ) (x + z)‖ / ‖z‖ ^ 2) volume ∧
        (∫ z : Vec3, ‖(uk k : Vec3 → ℂ) (x + z)‖ / ‖z‖ ^ 2) ≤
          C * ((2 : ℝ) ^ ((1 / 2 : ℝ) * (k : ℝ)) * lpShellL2Norm3 η k g) := by
    intro k
    let σ : ℝ := lpShellL2Norm3 η k g
    have hσ_nn : 0 ≤ σ := lpShellL2Norm3_nonneg η k g
    have huk_L2_sq :
        Integrable (fun z : Vec3 => ‖(uk k : Vec3 → ℂ) (x + z)‖ ^ 2) volume ∧
          (∫ z : Vec3, ‖(uk k : Vec3 → ℂ) (x + z)‖ ^ 2) = σ ^ 2 := by
      have hint0 : Integrable (fun y : Vec3 => ‖(uk k : Vec3 → ℂ) y‖ ^ 2) volume :=
        (Lp.memLp (uk k)).norm.integrable_sq
      have hint_x : Integrable (fun z : Vec3 => ‖(uk k : Vec3 → ℂ) (x + z)‖ ^ 2) volume :=
        (htrans.integrable_comp_emb hemb_trans).mpr hint0
      refine ⟨hint_x, ?_⟩
      rw [htrans.integral_comp hemb_trans (fun y : Vec3 => ‖(uk k : Vec3 → ℂ) y‖ ^ 2),
        ← norm_sq_L2Vec3C (uk k)]
      have hiso : ‖uk k‖ = ‖(hFk2 k).toLp (Fk k)‖ :=
        (Lp.fourierTransformₗᵢ Vec3 ℂ).symm.norm_map _
      rw [hiso, norm_sq_L2Vec3C ((hFk2 k).toLp (Fk k))]
      dsimp [σ]
      rw [lpShellL2Norm3_sq_eq hη k g]
      refine integral_congr_ae ?_
      filter_upwards [(hFk2 k).coeFn_toLp] with ξ hξ
      rw [hξ]
      dsimp [Fk]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have huk_Linf_ae : ∀ᵐ z : Vec3 ∂volume,
        ‖(uk k : Vec3 → ℂ) (x + z)‖ ≤
          C_B * ((2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) * σ) := by
      have hae_y : ∀ᵐ y : Vec3 ∂volume,
          ‖(uk k : Vec3 → ℂ) y‖ ≤
            C_B * ((2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) * σ) := by
        filter_upwards [fourierInv_ae_eq_of_memLp_integrable (hFk2 k) (hFk1 k).1] with y hy
        rw [hy]
        calc ‖∫ ξ : Vec3, Real.fourierChar (inner ℝ ξ y) • Fk k ξ‖
            ≤ ∫ ξ : Vec3, ‖Real.fourierChar (inner ℝ ξ y) • Fk k ξ‖ :=
              norm_integral_le_integral_norm _
          _ = ∫ ξ : Vec3, ‖Fk k ξ‖ := by
              refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
              dsimp only
              rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
          _ ≤ C_B * ((2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) * σ) := (hFk1 k).2
      exact htrans.quasiMeasurePreserving.ae hae_y
    by_cases hσ0 : σ = 0
    · have hae0 : (fun z : Vec3 => ‖(uk k : Vec3 → ℂ) (x + z)‖ / ‖z‖ ^ 2) =ᵐ[volume] 0 := by
        filter_upwards [huk_Linf_ae] with z hz
        rw [hσ0, mul_zero, mul_zero] at hz
        have hu0 : ‖(uk k : Vec3 → ℂ) (x + z)‖ = 0 :=
          le_antisymm hz (norm_nonneg _)
        dsimp only [Pi.zero_apply]
        rw [hu0, zero_div]
      refine ⟨(integrable_zero Vec3 ℝ volume).congr hae0.symm, ?_⟩
      rw [integral_eq_zero_of_ae hae0]
      change (0 : ℝ) ≤ C * ((2 : ℝ) ^ ((1 / 2 : ℝ) * (k : ℝ)) * σ)
      rw [hσ0, mul_zero, mul_zero]
    · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ_nn (Ne.symm hσ0)
      let rk : ℝ := (1 / 2 : ℝ) ^ k
      have hrk_pos : 0 < rk := by dsimp [rk]; positivity
      let Bk : Set Vec3 := Metric.ball (0 : Vec3) rk
      have hball_inv2 := integrableOn_ball_inv_norm_sq3 hrk_pos
      have hcompl_inv4 := integrableOn_compl_ball_inv_norm_pow4_3 hrk_pos
      let β : ℝ := 2 * Real.sqrt (V1 + 1) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (k : ℝ)) / σ
      have hβ_pos : 0 < β := div_pos (by positivity) hσ_pos
      let dom1 : Vec3 → ℝ := fun z =>
        (C_B * ((2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) * σ)) *
          Bk.indicator (fun w => (‖w‖ ^ 2)⁻¹) z
      let dom2 : Vec3 → ℝ := fun z => (β / 2) * ‖(uk k : Vec3 → ℂ) (x + z)‖ ^ 2
      let dom3 : Vec3 → ℝ := fun z => (1 / (2 * β)) * Bkᶜ.indicator (fun w => (‖w‖ ^ 4)⁻¹) z
      let dom : Vec3 → ℝ := fun z => dom1 z + (dom2 z + dom3 z)
      have hdom1_int : Integrable dom1 volume :=
        (hball_inv2.1.integrable_indicator measurableSet_ball).const_mul _
      have hdom2_int : Integrable dom2 volume := huk_L2_sq.1.const_mul _
      have hdom3_int : Integrable dom3 volume :=
        (hcompl_inv4.1.integrable_indicator measurableSet_ball.compl).const_mul _
      have hdom_int : Integrable dom volume := hdom1_int.add (hdom2_int.add hdom3_int)
      have hpw_ae : ∀ᵐ z : Vec3 ∂volume,
          ‖(uk k : Vec3 → ℂ) (x + z)‖ / ‖z‖ ^ 2 ≤ dom z := by
        filter_upwards [huk_Linf_ae] with z hz_inf
        dsimp [dom, dom1, dom2, dom3]
        by_cases hmem : z ∈ Bk
        · have hnotc : z ∉ Bkᶜ := by simpa using hmem
          rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnotc, mul_zero,
            add_zero, div_eq_mul_inv]
          have h1 : ‖(uk k : Vec3 → ℂ) (x + z)‖ * (‖z‖ ^ 2)⁻¹ ≤
              (C_B * ((2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) * σ)) * (‖z‖ ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right hz_inf (inv_nonneg.mpr (sq_nonneg _))
          have h2 : 0 ≤ (β / 2) * ‖(uk k : Vec3 → ℂ) (x + z)‖ ^ 2 := by positivity
          linarith
        · rw [Set.indicator_of_notMem hmem, mul_zero, zero_add,
            Set.indicator_of_mem (hmem : z ∈ Bkᶜ)]
          let a : ℝ := ‖(uk k : Vec3 → ℂ) (x + z)‖
          let b : ℝ := (‖z‖ ^ 2)⁻¹
          have hb_sq : b ^ 2 = (‖z‖ ^ 4)⁻¹ := by
            dsimp [b]; ring
          have hsqrtβ_ne : Real.sqrt β ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hβ_pos)
          have hsqβ : (Real.sqrt β) ^ 2 = β := Real.sq_sqrt (le_of_lt hβ_pos)
          have hamgm : 0 ≤ (Real.sqrt β * a - b / Real.sqrt β) ^ 2 := sq_nonneg _
          have hexp : (Real.sqrt β * a - b / Real.sqrt β) ^ 2 =
              β * a ^ 2 - 2 * (a * b) + b ^ 2 / β := by
            calc (Real.sqrt β * a - b / Real.sqrt β) ^ 2
                = (Real.sqrt β) ^ 2 * a ^ 2 - 2 * (Real.sqrt β * (1 / Real.sqrt β)) * (a * b) +
                    b ^ 2 / (Real.sqrt β) ^ 2 := by ring
              _ = β * a ^ 2 - 2 * (a * b) + b ^ 2 / β := by
                  rw [hsqβ, mul_one_div_cancel hsqrtβ_ne, mul_one]
          rw [hexp, hb_sq] at hamgm
          have h1 : a * b = ‖(uk k : Vec3 → ℂ) (x + z)‖ / ‖z‖ ^ 2 := by
            dsimp [a, b]; rw [div_eq_mul_inv]
          have h2 : (1 / (2 * β)) * (‖z‖ ^ 4)⁻¹ = ((‖z‖ ^ 4)⁻¹ / β) / 2 := by ring
          linarith
      have hmeas_uk :
          AEStronglyMeasurable (fun z : Vec3 => ‖(uk k : Vec3 → ℂ) (x + z)‖ / ‖z‖ ^ 2) volume := by
        have hm1 : AEStronglyMeasurable (fun z : Vec3 => ‖(uk k : Vec3 → ℂ) (x + z)‖) volume :=
          ((Lp.memLp (uk k)).aestronglyMeasurable.norm).comp_quasiMeasurePreserving
            htrans.quasiMeasurePreserving
        have hm2 : AEStronglyMeasurable (fun z : Vec3 => (‖z‖ ^ 2)⁻¹) volume :=
          (continuous_norm.pow 2).measurable.inv.aestronglyMeasurable
        exact (hm1.mul hm2).congr (Eventually.of_forall fun z => (div_eq_mul_inv _ _).symm)
      have hint_uk : Integrable (fun z : Vec3 => ‖(uk k : Vec3 → ℂ) (x + z)‖ / ‖z‖ ^ 2) volume :=
        hdom_int.mono' hmeas_uk
          (hpw_ae.mono fun z hz => by
            rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (sq_nonneg _))]
            exact hz)
      refine ⟨hint_uk, ?_⟩
      have hrk_eq : rk = (2 : ℝ) ^ (-(k : ℝ)) := by
        dsimp [rk]
        rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_neg zero_le_two]
      have hinv_rk : 1 / rk = (2 : ℝ) ^ (k : ℝ) := by
        rw [hrk_eq, one_div, ← Real.rpow_neg zero_le_two, neg_neg]
      have hint_dom_eq :
          (∫ z : Vec3, dom z) =
            (C_B * ((2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) * σ)) * (∫ z in Bk, (‖z‖ ^ 2)⁻¹) +
              ((β / 2) * σ ^ 2 + (1 / (2 * β)) * (∫ z in Bkᶜ, (‖z‖ ^ 4)⁻¹)) := by
        have hsplit1 : (∫ z : Vec3, dom z) =
            (∫ z : Vec3, dom1 z) + (∫ z : Vec3, dom2 z + dom3 z) :=
          integral_add hdom1_int (hdom2_int.add hdom3_int)
        have hsplit2 : (∫ z : Vec3, dom2 z + dom3 z) =
            (∫ z : Vec3, dom2 z) + (∫ z : Vec3, dom3 z) :=
          integral_add hdom2_int hdom3_int
        rw [hsplit1, hsplit2]
        dsimp [dom1, dom2, dom3]
        rw [integral_const_mul, integral_const_mul, integral_const_mul,
          integral_indicator measurableSet_ball, integral_indicator measurableSet_ball.compl,
          huk_L2_sq.2]
      calc (∫ z : Vec3, ‖(uk k : Vec3 → ℂ) (x + z)‖ / ‖z‖ ^ 2)
          ≤ ∫ z : Vec3, dom z := integral_mono_ae hint_uk hdom_int hpw_ae
        _ = (C_B * ((2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) * σ)) * (∫ z in Bk, (‖z‖ ^ 2)⁻¹) +
              ((β / 2) * σ ^ 2 + (1 / (2 * β)) * (∫ z in Bkᶜ, (‖z‖ ^ 4)⁻¹)) := hint_dom_eq
        _ ≤ (C_B * ((2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) * σ)) * (8 * V1 * rk) +
              ((β / 2) * σ ^ 2 + (1 / (2 * β)) * (16 * (V1 + 1) / rk)) := by
            have h1 : (∫ z in Bk, (‖z‖ ^ 2)⁻¹) ≤ 8 * V1 * rk := hball_inv2.2
            have h2 : (∫ z in Bkᶜ, (‖z‖ ^ 4)⁻¹) ≤ 16 * (V1 + 1) / rk := by
              have hb := hcompl_inv4.2
              have hle_num : 16 * V1 ≤ 16 * (V1 + 1) := by linarith
              exact le_trans hb (div_le_div_of_nonneg_right hle_num (le_of_lt hrk_pos))
            exact add_le_add
              (mul_le_mul_of_nonneg_left h1 (by positivity))
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 (by positivity)))
        _ = C * ((2 : ℝ) ^ ((1 / 2 : ℝ) * (k : ℝ)) * σ) := by
            have hterm1 :
                (C_B * ((2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) * σ)) * (8 * V1 * rk) =
                  (8 * V1 * C_B) * ((2 : ℝ) ^ ((1 / 2 : ℝ) * (k : ℝ)) * σ) := by
              rw [hrk_eq]
              have hexp1 : (2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) * (2 : ℝ) ^ (-(k : ℝ)) =
                  (2 : ℝ) ^ ((1 / 2 : ℝ) * (k : ℝ)) := by
                rw [← Real.rpow_add zero_lt_two]; congr 1; ring
              calc (C_B * ((2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) * σ)) * (8 * V1 * (2 : ℝ) ^ (-(k : ℝ)))
                  = (8 * V1 * C_B) *
                      (((2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) * (2 : ℝ) ^ (-(k : ℝ))) * σ) := by ring
                _ = (8 * V1 * C_B) * ((2 : ℝ) ^ ((1 / 2 : ℝ) * (k : ℝ)) * σ) := by rw [hexp1]
            have hterm2 :
                (β / 2) * σ ^ 2 + (1 / (2 * β)) * (16 * (V1 + 1) / rk) =
                  (5 * Real.sqrt (V1 + 1)) * ((2 : ℝ) ^ ((1 / 2 : ℝ) * (k : ℝ)) * σ) := by
              have hdiv_rk : 16 * (V1 + 1) / rk = 16 * (V1 + 1) * (2 : ℝ) ^ (k : ℝ) := by
                rw [div_eq_mul_one_div, hinv_rk]
              rw [hdiv_rk]
              dsimp [β]
              have hsqrt_pos : 0 < Real.sqrt (V1 + 1) := Real.sqrt_pos.mpr (by positivity)
              have hsqrt_ne : Real.sqrt (V1 + 1) ≠ 0 := ne_of_gt hsqrt_pos
              have hsq_V : (Real.sqrt (V1 + 1)) ^ 2 = V1 + 1 := Real.sq_sqrt (by positivity)
              have hpow_ne : (2 : ℝ) ^ ((1 / 2 : ℝ) * (k : ℝ)) ≠ 0 :=
                ne_of_gt (Real.rpow_pos_of_pos zero_lt_two _)
              have hpow_sq : (2 : ℝ) ^ (k : ℝ) = ((2 : ℝ) ^ ((1 / 2 : ℝ) * (k : ℝ))) ^ 2 := by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]
                congr 1; push_cast; ring
              rw [hpow_sq]
              field_simp [hσ0, hsqrt_ne, hpow_ne]
              rw [hsq_V]
              ring
            rw [hterm1, hterm2]
            dsimp [C]; ring
  -- `L²` convergence of Littlewood–Paley partial sums `∑_{k ≤ N} u_k → g`
  let hgC : MemLp (fun y : Vec3 => (g y : ℂ)) 2 volume :=
    Complex.ofRealCLM.comp_memLp' hg_L2
  let ug : L2Vec3C := hgC.toLp (fun y : Vec3 => (g y : ℂ))
  have hl2_tendsto :
      Tendsto
        (fun N : ℕ =>
          ∫ z : Vec3,
            ‖(ug : Vec3 → ℂ) (x + z) -
              ((∑ k ∈ Finset.range (N + 1), uk k : L2Vec3C) : Vec3 → ℂ) (x + z)‖ ^ 2)
        atTop (nhds 0) := by
    have heq_planch : ∀ N : ℕ,
        (∫ z : Vec3,
          ‖(ug : Vec3 → ℂ) (x + z) -
            ((∑ k ∈ Finset.range (N + 1), uk k : L2Vec3C) : Vec3 → ℂ) (x + z)‖ ^ 2) =
          ∫ ξ : Vec3,
            (1 - η (((2 : ℝ) ^ (-(N : ℝ))) • ξ)) ^ 2 * ‖l2Fourier3 g ξ‖ ^ 2 := by
      intro N
      let SN : L2Vec3C := ∑ k ∈ Finset.range (N + 1), uk k
      have hdiff_ae : ∀ᵐ y : Vec3 ∂volume,
          ‖(ug : Vec3 → ℂ) y - (SN : Vec3 → ℂ) y‖ ^ 2 = ‖((ug - SN : L2Vec3C) : Vec3 → ℂ) y‖ ^ 2 := by
        filter_upwards [Lp.coeFn_sub ug SN] with y hy
        rw [hy, Pi.sub_apply]
      have hdiff_z : ∀ᵐ z : Vec3 ∂volume,
          ‖(ug : Vec3 → ℂ) (x + z) - (SN : Vec3 → ℂ) (x + z)‖ ^ 2 =
            ‖((ug - SN : L2Vec3C) : Vec3 → ℂ) (x + z)‖ ^ 2 :=
        htrans.quasiMeasurePreserving.ae hdiff_ae
      rw [integral_congr_ae hdiff_z,
        htrans.integral_comp hemb_trans (fun y : Vec3 => ‖((ug - SN : L2Vec3C) : Vec3 → ℂ) y‖ ^ 2),
        ← norm_sq_L2Vec3C (ug - SN), ← Lp.norm_fourier_eq (ug - SN),
        norm_sq_L2Vec3C (𝓕 (ug - SN) : L2Vec3C)]
      have hfour_SN : (𝓕 SN : L2Vec3C) = ∑ k ∈ Finset.range (N + 1), (hFk2 k).toLp (Fk k) := by
        change (Lp.fourierTransformₗᵢ Vec3 ℂ) (∑ k ∈ Finset.range (N + 1), uk k) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        exact (Lp.fourierTransformₗᵢ Vec3 ℂ).apply_symm_apply _
      have hcoe_sum : ∀ N' : ℕ,
          (((∑ k ∈ Finset.range N', (hFk2 k).toLp (Fk k) : L2Vec3C) : Vec3 → ℂ)) =ᵐ[volume]
            fun ξ : Vec3 => ∑ k ∈ Finset.range N', Fk k ξ := by
        intro N'
        induction N' with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty]
          exact Lp.coeFn_zero ℂ 2 volume
        | succ m ih =>
          simp only [Finset.sum_range_succ]
          filter_upwards [Lp.coeFn_add (∑ k ∈ Finset.range m, (hFk2 k).toLp (Fk k))
            ((hFk2 m).toLp (Fk m)), ih, (hFk2 m).coeFn_toLp] with ξ h1 h2 h3
          rw [h1, Pi.add_apply, h2, h3]
      have hfour_sub : (𝓕 (ug - SN) : L2Vec3C) = (𝓕 ug : L2Vec3C) - (𝓕 SN : L2Vec3C) :=
        (Lp.fourierTransformₗᵢ Vec3 ℂ).map_sub ug SN
      refine integral_congr_ae ?_
      filter_upwards [hfour_sub ▸ Lp.coeFn_sub (𝓕 ug : L2Vec3C) (𝓕 SN : L2Vec3C),
        hfour_SN ▸ hcoe_sum (N + 1)] with ξ hsub hsum
      rw [hsub, Pi.sub_apply, hsum]
      have hfug : ((𝓕 ug : L2Vec3C) : Vec3 → ℂ) ξ = l2Fourier3 g ξ := by
        rw [l2Fourier3_eq_of_memLp hg_L2]
      rw [hfug]
      have hfactor :
          l2Fourier3 g ξ - (∑ k ∈ Finset.range (N + 1), Fk k ξ) =
            ((1 - η (((2 : ℝ) ^ (-(N : ℝ))) • ξ) : ℝ) : ℂ) * l2Fourier3 g ξ := by
        dsimp [Fk]
        rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_lpMultiplier3 η N ξ]
        push_cast; ring
      rw [hfactor, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    simp_rw [heq_planch]
    have hdom_F : Integrable (fun ξ : Vec3 => ‖l2Fourier3 g ξ‖ ^ 2) volume :=
      integrable_norm_sq_l2Fourier3 g
    have hlim_zero :
        Tendsto
          (fun N : ℕ =>
            ∫ ξ : Vec3, (1 - η (((2 : ℝ) ^ (-(N : ℝ))) • ξ)) ^ 2 * ‖l2Fourier3 g ξ‖ ^ 2)
          atTop (nhds (∫ ξ : Vec3, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun ξ => ‖l2Fourier3 g ξ‖ ^ 2)
        (fun N => ?_) hdom_F (fun N => Eventually.of_forall fun ξ => ?_)
        (Eventually.of_forall fun ξ => ?_)
      · have hc : Continuous (fun ξ : Vec3 => (1 - η (((2 : ℝ) ^ (-(N : ℝ))) • ξ)) ^ 2) :=
          (continuous_const.sub
            (hη.contDiff.continuous.comp
              ((continuous_const : Continuous fun _ : Vec3 => (2 : ℝ) ^ (-(N : ℝ))).smul
                continuous_id))).pow 2
        exact hc.aestronglyMeasurable.mul
          ((memLp_l2Fourier3 g).aestronglyMeasurable.norm.pow 2)
      · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        have hmem := hη.mem_Icc (((2 : ℝ) ^ (-(N : ℝ))) • ξ)
        have hsq_le1 : (1 - η (((2 : ℝ) ^ (-(N : ℝ))) • ξ)) ^ 2 ≤ 1 := by
          nlinarith [hmem.1, hmem.2]
        calc (1 - η (((2 : ℝ) ^ (-(N : ℝ))) • ξ)) ^ 2 * ‖l2Fourier3 g ξ‖ ^ 2
            ≤ 1 * ‖l2Fourier3 g ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hsq_le1 (sq_nonneg _)
          _ = ‖l2Fourier3 g ξ‖ ^ 2 := one_mul _
      · obtain ⟨M, hM⟩ := exists_nat_gt ‖ξ‖
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop M] with N hMN
        have hle1 : ‖((2 : ℝ) ^ (-(N : ℝ))) • ξ‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)]
          have h1 : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast (Nat.lt_two_pow_self : M < 2 ^ M)
          have h2 : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ one_le_two hMN
          calc (2 : ℝ) ^ (-(N : ℝ)) * ‖ξ‖
              ≤ (2 : ℝ) ^ (-(N : ℝ)) * (2 : ℝ) ^ N :=
                mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg zero_le_two _)
            _ = 1 := by
                rw [← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_add zero_lt_two,
                  neg_add_cancel, Real.rpow_zero]
        rw [hη.eq_one_of_le_one _ hle1]; ring
    simpa only [integral_zero] using hlim_zero
  -- Bounded-annulus exhaustion `A_n = {z | 1/(n+2) ≤ ‖z‖ ≤ n+2}` + monotone convergence
  let An : ℕ → Set Vec3 := fun n =>
    {z : Vec3 | 1 / ((n : ℝ) + 2) ≤ ‖z‖ ∧ ‖z‖ ≤ (n : ℝ) + 2}
  have hAn_meas : ∀ n : ℕ, MeasurableSet (An n) := fun n =>
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hAn_sub_ball : ∀ n : ℕ, An n ⊆ Metric.ball (0 : Vec3) ((n : ℝ) + 3) := by
    intro n z hz
    simp only [Metric.mem_ball, dist_zero_right]
    linarith [hz.2]
  let wn : ℕ → Vec3 → ℝ := fun n z => (An n).indicator (fun w => (‖w‖ ^ 2)⁻¹) z
  have hwn_le : ∀ (n : ℕ) (z : Vec3), 0 ≤ wn n z ∧ wn n z ≤ ((n : ℝ) + 2) ^ 2 := by
    intro n z
    dsimp [wn]
    by_cases hm : z ∈ An n
    · rw [Set.indicator_of_mem hm]
      refine ⟨inv_nonneg.mpr (sq_nonneg _), ?_⟩
      have hpos : 0 < (1 / ((n : ℝ) + 2)) ^ 2 := by positivity
      have hsq : (1 / ((n : ℝ) + 2)) ^ 2 ≤ ‖z‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hm.1 2
      have h1 : (‖z‖ ^ 2)⁻¹ ≤ ((1 / ((n : ℝ) + 2)) ^ 2)⁻¹ := inv_anti₀ hpos hsq
      have h2 : ((1 / ((n : ℝ) + 2)) ^ 2)⁻¹ = ((n : ℝ) + 2) ^ 2 := by
        field_simp
      rwa [h2] at h1
    · rw [Set.indicator_of_notMem hm]
      exact ⟨le_rfl, by positivity⟩
  have hwn_L2_int : ∀ n : ℕ, Integrable (fun z : Vec3 => (wn n z) ^ 2) volume := by
    intro n
    have hball_int :
        Integrable
          ((Metric.ball (0 : Vec3) ((n : ℝ) + 3)).indicator
            (fun _ => (((n : ℝ) + 2) ^ 2) ^ 2)) volume :=
      (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
    have hmeas_wn : AEStronglyMeasurable (fun z : Vec3 => (wn n z) ^ 2) volume :=
      (((continuous_norm.pow 2).measurable.inv.indicator (hAn_meas n)).aestronglyMeasurable).pow 2
    refine hball_int.mono' hmeas_wn (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hm : z ∈ An n
    · rw [Set.indicator_of_mem (hAn_sub_ball n hm)]
      exact pow_le_pow_left₀ (hwn_le n z).1 (hwn_le n z).2 2
    · have h0 : wn n z = 0 := Set.indicator_of_notMem hm _
      rw [h0, zero_pow two_ne_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) z
  have hannulus_bound : ∀ n : ℕ,
      (∫⁻ z : Vec3, ENNReal.ofReal (|g (x + z)| * wn n z) ∂volume) ≤
        ENNReal.ofReal (C * besovB21Norm3 η (1 / 2) g) := by
    intro n
    have hg_x_L2 : MemLp (fun z : Vec3 => g (x + z)) 2 volume :=
      hg_L2.comp_measurePreserving htrans
    have hwn_memLp2 : MemLp (wn n) 2 volume := by
      refine (memLp_two_iff_integrable_sq_norm
        ((continuous_norm.pow 2).measurable.inv.indicator (hAn_meas n)).aestronglyMeasurable).mpr ?_
      refine (hwn_L2_int n).congr (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [Real.norm_eq_abs, sq_abs]
      rfl
    have hgwn_int : Integrable (fun z : Vec3 => |g (x + z)| * wn n z) volume :=
      hg_x_L2.abs.integrable_mul hwn_memLp2
    rw [← ofReal_integral_eq_lintegral_ofReal hgwn_int
      (Eventually.of_forall fun z => mul_nonneg (abs_nonneg _) (hwn_le n z).1)]
    apply ENNReal.ofReal_le_ofReal
    -- Show `∫ |g(x+z)| w_n(z) ≤ C * besovB21Norm3 η (1/2) g + δ` for every `δ > 0`
    apply le_of_forall_pos_lt_add
    intro δ hδ
    let W2 : ℝ := (∫ z : Vec3, (wn n z) ^ 2) + 1
    have hW2_pos : 0 < W2 := by
      dsimp [W2]
      have hnn : 0 ≤ ∫ z : Vec3, (wn n z) ^ 2 := integral_nonneg fun z => sq_nonneg _
      linarith
    let ε : ℝ := δ / W2
    have hε_pos : 0 < ε := div_pos hδ hW2_pos
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hl2_tendsto) (ε * δ) (mul_pos hε_pos hδ)
    have hN_err :
        (∫ z : Vec3,
          ‖(ug : Vec3 → ℂ) (x + z) -
            ((∑ k ∈ Finset.range (N + 1), uk k : L2Vec3C) : Vec3 → ℂ) (x + z)‖ ^ 2) <
          ε * δ := by
      have hd := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hd
      exact hd
    let SN : L2Vec3C := ∑ k ∈ Finset.range (N + 1), uk k
    have hcoe_SN :
        ((SN : Vec3 → ℂ)) =ᵐ[volume]
          fun y : Vec3 => ∑ k ∈ Finset.range (N + 1), (uk k : Vec3 → ℂ) y := by
      dsimp [SN]
      have hrec : ∀ M : ℕ,
          (((∑ k ∈ Finset.range M, uk k : L2Vec3C) : Vec3 → ℂ)) =ᵐ[volume]
            fun y : Vec3 => ∑ k ∈ Finset.range M, (uk k : Vec3 → ℂ) y := by
        intro M
        induction M with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty]
          exact Lp.coeFn_zero ℂ 2 volume
        | succ m ih =>
          simp only [Finset.sum_range_succ]
          filter_upwards [Lp.coeFn_add (∑ k ∈ Finset.range m, uk k) (uk m), ih] with y h1 h2
          rw [h1, Pi.add_apply, h2]
      exact hrec (N + 1)
    have hpw_tri : ∀ᵐ z : Vec3 ∂volume,
        |g (x + z)| * wn n z ≤
          ((1 / (2 * ε)) * ‖(ug : Vec3 → ℂ) (x + z) - (SN : Vec3 → ℂ) (x + z)‖ ^ 2 +
            (ε / 2) * (wn n z) ^ 2) +
            ∑ k ∈ Finset.range (N + 1), ‖(uk k : Vec3 → ℂ) (x + z)‖ / ‖z‖ ^ 2 := by
      filter_upwards [htrans.quasiMeasurePreserving.ae hgC.coeFn_toLp,
        htrans.quasiMeasurePreserving.ae hcoe_SN] with z hxg hxSN
      have hg_tri :
          |g (x + z)| ≤
            ‖(ug : Vec3 → ℂ) (x + z) - (SN : Vec3 → ℂ) (x + z)‖ +
              ∑ k ∈ Finset.range (N + 1), ‖(uk k : Vec3 → ℂ) (x + z)‖ := by
        have h1 : |g (x + z)| = ‖(ug : Vec3 → ℂ) (x + z)‖ := by
          dsimp [ug]
          rw [hxg, Complex.norm_real, Real.norm_eq_abs]
        rw [h1]
        have h2 : ‖(ug : Vec3 → ℂ) (x + z)‖ ≤
            ‖(ug : Vec3 → ℂ) (x + z) - (SN : Vec3 → ℂ) (x + z)‖ + ‖(SN : Vec3 → ℂ) (x + z)‖ := by
          simpa using norm_add_le
            ((ug : Vec3 → ℂ) (x + z) - (SN : Vec3 → ℂ) (x + z)) ((SN : Vec3 → ℂ) (x + z))
        have h3 : ‖(SN : Vec3 → ℂ) (x + z)‖ ≤
            ∑ k ∈ Finset.range (N + 1), ‖(uk k : Vec3 → ℂ) (x + z)‖ := by
          rw [hxSN]
          exact norm_sum_le _ _
        linarith
      have hmul_tri := mul_le_mul_of_nonneg_right hg_tri (hwn_le n z).1
      rw [add_mul, Finset.sum_mul] at hmul_tri
      have herr_amgm :
          ‖(ug : Vec3 → ℂ) (x + z) - (SN : Vec3 → ℂ) (x + z)‖ * wn n z ≤
            (1 / (2 * ε)) * ‖(ug : Vec3 → ℂ) (x + z) - (SN : Vec3 → ℂ) (x + z)‖ ^ 2 +
              (ε / 2) * (wn n z) ^ 2 := by
        let a := ‖(ug : Vec3 → ℂ) (x + z) - (SN : Vec3 → ℂ) (x + z)‖
        let b := wn n z
        have hsqrtε_ne : Real.sqrt ε ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hε_pos)
        have hsqε : (Real.sqrt ε) ^ 2 = ε := Real.sq_sqrt (le_of_lt hε_pos)
        have hamgm : 0 ≤ (a / Real.sqrt ε - Real.sqrt ε * b) ^ 2 := sq_nonneg _
        have hexp : (a / Real.sqrt ε - Real.sqrt ε * b) ^ 2 =
            a ^ 2 / ε - 2 * (a * b) + ε * b ^ 2 := by
          calc (a / Real.sqrt ε - Real.sqrt ε * b) ^ 2
              = a ^ 2 / (Real.sqrt ε) ^ 2 - 2 * ((1 / Real.sqrt ε) * Real.sqrt ε) * (a * b) +
                  (Real.sqrt ε) ^ 2 * b ^ 2 := by ring
            _ = a ^ 2 / ε - 2 * (a * b) + ε * b ^ 2 := by
                rw [hsqε, one_div_mul_cancel hsqrtε_ne]; ring
        rw [hexp] at hamgm
        have hdiv : (1 / (2 * ε)) * a ^ 2 = (a ^ 2 / ε) / 2 := by ring
        dsimp [a, b] at hdiv hamgm ⊢
        linarith
      have hsum_wn :
          ∑ k ∈ Finset.range (N + 1), ‖(uk k : Vec3 → ℂ) (x + z)‖ * wn n z ≤
            ∑ k ∈ Finset.range (N + 1), ‖(uk k : Vec3 → ℂ) (x + z)‖ / ‖z‖ ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        dsimp [wn]
        by_cases hm : z ∈ An n
        · rw [Set.indicator_of_mem hm, ← div_eq_mul_inv]
        · rw [Set.indicator_of_notMem hm, mul_zero]
          exact div_nonneg (norm_nonneg _) (sq_nonneg _)
      linarith
    have herr_sq_int :
        Integrable (fun z : Vec3 => ‖(ug : Vec3 → ℂ) (x + z) - (SN : Vec3 → ℂ) (x + z)‖ ^ 2)
          volume := by
      have h0 : Integrable (fun y : Vec3 => ‖((ug - SN : L2Vec3C) : Vec3 → ℂ) y‖ ^ 2) volume :=
        (Lp.memLp (ug - SN)).norm.integrable_sq
      have hx0 :
          Integrable (fun z : Vec3 => ‖((ug - SN : L2Vec3C) : Vec3 → ℂ) (x + z)‖ ^ 2) volume :=
        (htrans.integrable_comp_emb hemb_trans).mpr h0
      refine hx0.congr ?_
      filter_upwards [htrans.quasiMeasurePreserving.ae (Lp.coeFn_sub ug SN)] with z hz
      rw [hz, Pi.sub_apply]
    let r1 : Vec3 → ℝ := fun z =>
      (1 / (2 * ε)) * ‖(ug : Vec3 → ℂ) (x + z) - (SN : Vec3 → ℂ) (x + z)‖ ^ 2
    let r2 : Vec3 → ℝ := fun z => (ε / 2) * (wn n z) ^ 2
    let r3 : Vec3 → ℝ := fun z =>
      ∑ k ∈ Finset.range (N + 1), ‖(uk k : Vec3 → ℂ) (x + z)‖ / ‖z‖ ^ 2
    have hr1_int : Integrable r1 volume := herr_sq_int.const_mul _
    have hr2_int : Integrable r2 volume := (hwn_L2_int n).const_mul _
    have hr3_int : Integrable r3 volume :=
      integrable_finsetSum _ fun k _ => (hshell_riesz k).1
    have hr12_int : Integrable (fun z : Vec3 => r1 z + r2 z) volume := hr1_int.add hr2_int
    have hrhs_int : Integrable (fun z : Vec3 => (r1 z + r2 z) + r3 z) volume :=
      hr12_int.add hr3_int
    have hint_le : (∫ z : Vec3, |g (x + z)| * wn n z) ≤
        ∫ z : Vec3, (r1 z + r2 z) + r3 z :=
      integral_mono_ae hgwn_int hrhs_int hpw_tri
    have hrhs_eq :
        (∫ z : Vec3, (r1 z + r2 z) + r3 z) =
          ((∫ z : Vec3, r1 z) + (∫ z : Vec3, r2 z)) + (∫ z : Vec3, r3 z) := by
      rw [integral_add hr12_int hr3_int, integral_add hr1_int hr2_int]
    rw [hrhs_eq] at hint_le
    dsimp [r1, r2, r3] at hint_le
    rw [integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun k _ => (hshell_riesz k).1] at hint_le
    have hsum_shells :
        (∑ k ∈ Finset.range (N + 1), ∫ z : Vec3, ‖(uk k : Vec3 → ℂ) (x + z)‖ / ‖z‖ ^ 2) ≤
          C * besovB21Norm3 η (1 / 2) g := by
      calc (∑ k ∈ Finset.range (N + 1), ∫ z : Vec3, ‖(uk k : Vec3 → ℂ) (x + z)‖ / ‖z‖ ^ 2)
          ≤ ∑ k ∈ Finset.range (N + 1),
              C * ((2 : ℝ) ^ ((1 / 2 : ℝ) * (k : ℝ)) * lpShellL2Norm3 η k g) :=
            Finset.sum_le_sum fun k _ => (hshell_riesz k).2
        _ = C * ∑ k ∈ Finset.range (N + 1),
              (2 : ℝ) ^ ((1 / 2 : ℝ) * (k : ℝ)) * lpShellL2Norm3 η k g :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ C * besovB21Norm3 η (1 / 2) g := by
            apply mul_le_mul_of_nonneg_left _ hC_nn
            exact hg_summ.sum_le_tsum _ fun k _ =>
              mul_nonneg (Real.rpow_nonneg zero_le_two _) (lpShellL2Norm3_nonneg η k g)
    have herr_tot :
        (1 / (2 * ε)) *
            (∫ z : Vec3, ‖(ug : Vec3 → ℂ) (x + z) - (SN : Vec3 → ℂ) (x + z)‖ ^ 2) +
          (ε / 2) * (∫ z : Vec3, (wn n z) ^ 2) < δ := by
      have h1 : (1 / (2 * ε)) *
          (∫ z : Vec3, ‖(ug : Vec3 → ℂ) (x + z) - (SN : Vec3 → ℂ) (x + z)‖ ^ 2) < δ / 2 := by
        have hmul := mul_lt_mul_of_pos_left hN_err (by positivity : 0 < 1 / (2 * ε))
        have hcancel : (1 / (2 * ε)) * (ε * δ) = δ / 2 := by
          field_simp [ne_of_gt hε_pos]
        rwa [hcancel] at hmul
      have h2 : (ε / 2) * (∫ z : Vec3, (wn n z) ^ 2) ≤ δ / 2 := by
        have hle_W : (∫ z : Vec3, (wn n z) ^ 2) ≤ W2 := by dsimp [W2]; linarith
        calc (ε / 2) * (∫ z : Vec3, (wn n z) ^ 2)
            ≤ (ε / 2) * W2 := mul_le_mul_of_nonneg_left hle_W (by positivity)
          _ = δ / 2 := by dsimp [ε]; field_simp [ne_of_gt hW2_pos]
      linarith
    linarith
  -- Monotone convergence as `n → ∞` over `ℝ³ \ {0}`
  have hmono_wn : Monotone fun n : ℕ => fun z : Vec3 =>
      ENNReal.ofReal (|g (x + z)| * wn n z) := by
    intro m n hmn z
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    dsimp [wn]
    by_cases hm : z ∈ An m
    · have hn : z ∈ An n := by
        have hmnR : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
        refine ⟨le_trans (one_div_le_one_div_of_le (by positivity) (by linarith)) hm.1,
          le_trans hm.2 (by linarith)⟩
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hn]
    · rw [Set.indicator_of_notMem hm]
      exact (hwn_le n z).1
  have hsup_ae : ∀ᵐ z : Vec3 ∂volume,
      ENNReal.ofReal (|g (x + z)| / ‖z‖ ^ 2) =
        ⨆ n : ℕ, ENNReal.ofReal (|g (x + z)| * wn n z) := by
    have hne0 : ∀ᵐ z : Vec3 ∂volume, z ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne0] with z hz0
    apply le_antisymm
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      obtain ⟨N1, hN1⟩ := exists_nat_gt (1 / ‖z‖)
      obtain ⟨N2, hN2⟩ := exists_nat_gt ‖z‖
      let N := max N1 N2
      have hmemN : z ∈ An N := by
        have h1 : 1 / ‖z‖ < (N : ℝ) + 2 :=
          lt_trans hN1 (by have : (N1 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_left _ _); linarith)
        have h2 : ‖z‖ ≤ (N : ℝ) + 2 :=
          le_of_lt (lt_trans hN2 (by have : (N2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right _ _); linarith))
        refine ⟨?_, h2⟩
        rw [one_div_le (by positivity) hz_pos]
        exact le_of_lt h1
      have heqN : ENNReal.ofReal (|g (x + z)| / ‖z‖ ^ 2) =
          ENNReal.ofReal (|g (x + z)| * wn N z) := by
        dsimp [wn]
        rw [Set.indicator_of_mem hmemN, div_eq_mul_inv]
      rw [heqN]
      exact le_iSup (fun n : ℕ => ENNReal.ofReal (|g (x + z)| * wn n z)) N
    · refine iSup_le fun n => ENNReal.ofReal_le_ofReal ?_
      dsimp [wn]
      by_cases hm : z ∈ An n
      · rw [Set.indicator_of_mem hm, ← div_eq_mul_inv]
      · rw [Set.indicator_of_notMem hm, mul_zero]
        exact div_nonneg (abs_nonneg _) (sq_nonneg _)
  have haemeas_n : ∀ n : ℕ,
      AEMeasurable (fun z : Vec3 => ENNReal.ofReal (|g (x + z)| * wn n z)) volume := by
    intro n
    have hg_x_meas : AEStronglyMeasurable (fun z : Vec3 => |g (x + z)|) volume :=
      (hg_L2.comp_measurePreserving htrans).abs.aestronglyMeasurable
    have hwn_meas : AEStronglyMeasurable (wn n) volume :=
      ((continuous_norm.pow 2).measurable.inv.indicator (hAn_meas n)).aestronglyMeasurable
    exact (hg_x_meas.mul hwn_meas).aemeasurable.ennreal_ofReal
  have hlint_tot :
      (∫⁻ z : Vec3, ENNReal.ofReal (|g (x + z)| / ‖z‖ ^ 2) ∂volume) ≤
        ENNReal.ofReal (C * besovB21Norm3 η (1 / 2) g) := by
    rw [lintegral_congr_ae hsup_ae, lintegral_iSup' haemeas_n (Eventually.of_forall fun z m n hmn => hmono_wn hmn z)]
    exact iSup_le hannulus_bound
  have hbesov_nn : 0 ≤ besovB21Norm3 η (1 / 2) g :=
    tsum_nonneg fun k => mul_nonneg (Real.rpow_nonneg zero_le_two _) (lpShellL2Norm3_nonneg η k g)
  have hint_tot : Integrable (fun z : Vec3 => |g (x + z)| / ‖z‖ ^ 2) volume := by
    have hg_x_meas : AEStronglyMeasurable (fun z : Vec3 => |g (x + z)|) volume :=
      (hg_L2.comp_measurePreserving htrans).abs.aestronglyMeasurable
    have hinv_meas : AEStronglyMeasurable (fun z : Vec3 => (‖z‖ ^ 2)⁻¹) volume :=
      (continuous_norm.pow 2).measurable.inv.aestronglyMeasurable
    have hdiv_meas : AEStronglyMeasurable (fun z : Vec3 => |g (x + z)| / ‖z‖ ^ 2) volume :=
      (hg_x_meas.mul hinv_meas).congr (Eventually.of_forall fun _ => (div_eq_mul_inv _ _).symm)
    refine ⟨hdiv_meas, ?_⟩
    change (∫⁻ z : Vec3, ‖|g (x + z)| / ‖z‖ ^ 2‖ₑ ∂volume) < ⊤
    have henorm : ∀ z : Vec3,
        ‖|g (x + z)| / ‖z‖ ^ 2‖ₑ = ENNReal.ofReal (|g (x + z)| / ‖z‖ ^ 2) := fun z => by
      rw [← ofReal_norm, Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (sq_nonneg _))]
    simp_rw [henorm]
    exact lt_of_le_of_lt hlint_tot ENNReal.ofReal_lt_top
  refine ⟨hint_tot, ?_⟩
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint_tot
    (Eventually.of_forall fun z => div_nonneg (abs_nonneg _) (sq_nonneg _))
  have hle : ENNReal.ofReal (∫ z : Vec3, |g (x + z)| / ‖z‖ ^ 2) ≤
      ENNReal.ofReal (C * besovB21Norm3 η (1 / 2) g) := by
    rwa [hofReal]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_nn hbesov_nn)).mp hle

/-! ### 5.4. 3D Gagliardo–Nirenberg–Sobolev `L⁶(ℝ³)` inequality on `C¹_c(ℝ³)` -/

private lemma sq_integral_mul_le_of_integrable_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F G : α → ℝ}
    (hF2 : Integrable (fun x => (F x) ^ 2) μ)
    (hG2 : Integrable (fun x => (G x) ^ 2) μ)
    (hFG : Integrable (fun x => F x * G x) μ) :
    (∫ x, F x * G x ∂μ) ^ 2 ≤ (∫ x, (F x) ^ 2 ∂μ) * (∫ x, (G x) ^ 2 ∂μ) := by
  let A : ℝ := ∫ x, (F x) ^ 2 ∂μ
  let B : ℝ := ∫ x, F x * G x ∂μ
  let C : ℝ := ∫ x, (G x) ^ 2 ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hC_nn : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have h1 : Integrable (fun x => (t ^ 2) * (F x) ^ 2) μ := hF2.const_mul _
    have h2 : Integrable (fun x => (-2 * t) * (F x * G x)) μ := hFG.const_mul _
    have h12 : Integrable (fun x => (t ^ 2) * (F x) ^ 2 + (-2 * t) * (F x * G x)) μ := h1.add h2
    have heq : (fun x => (t * F x - G x) ^ 2) =
        fun x => ((t ^ 2) * (F x) ^ 2 + (-2 * t) * (F x * G x)) + (G x) ^ 2 := by
      ext x; ring
    have hnn : 0 ≤ ∫ x, (t * F x - G x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    rw [heq, integral_add h12 hG2, integral_add h1 h2,
      integral_const_mul, integral_const_mul] at hnn
    dsimp [A, B, C]
    linarith
  by_cases hA0 : A = 0
  · by_cases hB0 : B = 0
    · change B ^ 2 ≤ A * C
      rw [hA0, hB0]; norm_num
    · exfalso
      have hq := hquad ((C + 1) / (2 * B))
      rw [hA0, mul_zero, zero_sub] at hq
      have hcancel : -2 * ((C + 1) / (2 * B)) * B + C = -1 := by
        field_simp [hB0]; ring
      linarith
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hq := hquad (B / A)
    have hmul : 0 ≤ A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) :=
      mul_nonneg (le_of_lt hA_pos) hq
    have hsimp : A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) = A * C - B ^ 2 := by
      field_simp [hA0]; ring
    linarith

private lemma integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F G : α → ℝ}
    (hF_nn : ∀ x, 0 ≤ F x) (hG_nn : ∀ x, 0 ≤ G x)
    (hF2 : Integrable (fun x => (F x) ^ 2) μ)
    (hG2 : Integrable (fun x => (G x) ^ 2) μ)
    (hFG : Integrable (fun x => F x * G x) μ) :
    (∫ x, F x * G x ∂μ) ≤
      Real.sqrt (∫ x, (F x) ^ 2 ∂μ) * Real.sqrt (∫ x, (G x) ^ 2 ∂μ) := by
  have hB_nn : 0 ≤ ∫ x, F x * G x ∂μ := integral_nonneg fun x => mul_nonneg (hF_nn x) (hG_nn x)
  have hA_nn : 0 ≤ ∫ x, (F x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [← Real.sqrt_mul hA_nn, ← Real.sqrt_sq hB_nn]
  exact Real.sqrt_le_sqrt (sq_integral_mul_le_of_integrable_sq hF2 hG2 hFG)

private def mkVec3 (x0 x1 x2 : ℝ) : Vec3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x0, x1, x2]

private lemma mkVec3_cont : Continuous fun p : ℝ × (ℝ × ℝ) => mkVec3 p.1 p.2.1 p.2.2 := by
  have hpi : Continuous fun p : ℝ × (ℝ × ℝ) => (![p.1, p.2.1, p.2.2] : Fin 3 → ℝ) := by
    rw [continuous_pi_iff]
    intro i; fin_cases i
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp hpi

private def vec3EquivR3 : (ℝ × (ℝ × ℝ)) ≃ᵐ Vec3 :=
  (((MeasurableEquiv.refl ℝ).prodCongr (@MeasurableEquiv.finTwoArrow ℝ _).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm).trans
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))

private lemma vec3EquivR3_apply (p : ℝ × (ℝ × ℝ)) :
    vec3EquivR3 p = mkVec3 p.1 p.2.1 p.2.2 := by
  rcases p with ⟨x0, x1, x2⟩
  ext i
  fin_cases i <;>
    simp [vec3EquivR3, mkVec3, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodCongr,
      MeasurableEquiv.finTwoArrow]

private lemma measurePreserving_vec3EquivR3 :
    MeasurePreserving vec3EquivR3 volume volume := by
  change MeasurePreserving
    (((WithLp.toLp 2 ∘ ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm) ∘
      Prod.map id ⇑(@MeasurableEquiv.finTwoArrow ℝ _).symm))
    (volume.prod volume) volume
  exact ((PiLp.volume_preserving_toLp (Fin 3)).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm).comp
    ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ).symm)

private lemma integral_vec3_eq_iterated {H : Vec3 → ℝ} (hH : Integrable H volume) :
    (∫ x : Vec3, H x) = ∫ x0 : ℝ, ∫ x1 : ℝ, ∫ x2 : ℝ, H (mkVec3 x0 x1 x2) := by
  have hcomp_int : Integrable (fun p : ℝ × (ℝ × ℝ) => H (vec3EquivR3 p)) volume :=
    (measurePreserving_vec3EquivR3.integrable_comp_emb vec3EquivR3.measurableEmbedding).mpr hH
  rw [← measurePreserving_vec3EquivR3.integral_comp vec3EquivR3.measurableEmbedding H]
  simp_rw [vec3EquivR3_apply] at hcomp_int ⊢
  trans (∫ x0 : ℝ, ∫ q : ℝ × ℝ, H (mkVec3 x0 q.1 q.2))
  · exact MeasureTheory.integral_prod (fun p : ℝ × (ℝ × ℝ) => H (mkVec3 p.1 p.2.1 p.2.2)) hcomp_int
  · refine integral_congr_ae ?_
    filter_upwards [Integrable.prod_right_ae hcomp_int] with x0 hx0
    exact MeasureTheory.integral_prod (fun q : ℝ × ℝ => H (mkVec3 x0 q.1 q.2)) hx0

private lemma continuous_and_hasCompactSupport_integral_fst
    {Y : Type*} [NormedAddCommGroup Y] [ProperSpace Y]
    {R : ℝ} (_hR : 0 < R) {Ψ : ℝ × Y → ℝ}
    (hΨ_cont : Continuous Ψ)
    (hΨ_supp : ∀ t : ℝ, ∀ y : Y, R ≤ |t| ∨ R ≤ ‖y‖ → Ψ (t, y) = 0) :
    Continuous (fun y : Y => ∫ t : ℝ, Ψ (t, y)) ∧
      HasCompactSupport (fun y : Y => ∫ t : ℝ, Ψ (t, y)) ∧
      ∀ y : Y, Integrable (fun t : ℝ => Ψ (t, y)) volume := by
  let K : Set (ℝ × Y) := Metric.closedBall (0 : ℝ) R ×ˢ Metric.closedBall (0 : Y) R
  have hK : IsCompact K := (isCompact_closedBall (0 : ℝ) R).prod (isCompact_closedBall (0 : Y) R)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hΨ_cont.continuousOn
  let bound : ℝ → ℝ := (Metric.closedBall (0 : ℝ) R).indicator (fun _ => max M 0)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hdom : ∀ (y : Y) (t : ℝ), ‖Ψ (t, y)‖ ≤ bound t := by
    intro y t
    dsimp [bound]
    by_cases ht : t ∈ Metric.closedBall (0 : ℝ) R
    · rw [Set.indicator_of_mem ht]
      by_cases hy : y ∈ Metric.closedBall (0 : Y) R
      · exact le_trans (hM (t, y) ⟨ht, hy⟩) (le_max_left M 0)
      · have hyR : R ≤ ‖y‖ := by
          simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hy
          exact le_of_lt hy
        rw [hΨ_supp t y (Or.inr hyR)]
        simp
    · rw [Set.indicator_of_notMem ht]
      have htR : R ≤ |t| := by
        simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at ht
        exact le_of_lt ht
      rw [hΨ_supp t y (Or.inl htR)]
      simp
  have hint_y : ∀ y : Y, Integrable (fun t : ℝ => Ψ (t, y)) volume := fun y =>
    hbound_int.mono' (hΨ_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (Eventually.of_forall (hdom y))
  have hcont : Continuous (fun y : Y => ∫ t : ℝ, Ψ (t, y)) :=
    continuous_of_dominated
      (fun y => (hΨ_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (fun y => Eventually.of_forall (hdom y))
      hbound_int
      (Eventually.of_forall fun t => hΨ_cont.comp (continuous_const.prodMk continuous_id))
  have hcpt : HasCompactSupport (fun y : Y => ∫ t : ℝ, Ψ (t, y)) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Y) R) fun y hy => ?_
    have hyR : R ≤ ‖y‖ := by
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hy
      exact le_of_lt hy
    have hzero : (fun t : ℝ => Ψ (t, y)) = 0 := by
      ext t; exact hΨ_supp t y (Or.inr hyR)
    simp [hzero]
  exact ⟨hcont, hcpt, hint_y⟩

private lemma coord_le_norm_mkVec3 (x0 x1 x2 : ℝ) :
    |x0| ≤ ‖mkVec3 x0 x1 x2‖ ∧ |x1| ≤ ‖mkVec3 x0 x1 x2‖ ∧ |x2| ≤ ‖mkVec3 x0 x1 x2‖ := by
  have h0 := norm_le_pi_norm (mkVec3 x0 x1 x2) 0
  have h1 := norm_le_pi_norm (mkVec3 x0 x1 x2) 1
  have h2 := norm_le_pi_norm (mkVec3 x0 x1 x2) 2
  have hpi_le : ∀ i : Fin 3, |(mkVec3 x0 x1 x2) i| ≤ ‖mkVec3 x0 x1 x2‖ := fun i => by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (mkVec3 x0 x1 x2) i
  refine ⟨?_, ?_, ?_⟩
  · simpa [mkVec3] using hpi_le 0
  · simpa [mkVec3] using hpi_le 1
  · simpa [mkVec3] using hpi_le 2

/-- 3D Gagliardo–Nirenberg–Sobolev `L⁶(ℝ³)` inequality on `C¹_c(ℝ³)`:
for every compactly supported `C¹` function `u : ℝ³ → ℝ`, `u ∈ L⁶(ℝ³)` and
`∫ x : ℝ³, (u x)⁶ ≤ 4096 · (∑_{a=0}^2 ∫ x : ℝ³, (∂_a u x)²)³`. -/
theorem memLp_six_and_norm_le_of_compactSupport_grad_L2_3
    {u : Vec3 → ℝ} (hu : ContDiff ℝ 1 u) (hcpt : HasCompactSupport u) :
    MemLp u 6 (volume : Measure Vec3) ∧
      (∫ x : Vec3, (u x) ^ 6) ≤
        4096 * (∑ a : Fin 3, ∫ x : Vec3, (pderiv3 a u x) ^ 2) ^ 3 := by
  have hu_cont : Continuous u := hu.continuous
  have hu_L6 : MemLp u 6 volume := hu_cont.memLp_of_hasCompactSupport hcpt
  refine ⟨hu_L6, ?_⟩
  have hdu_cont : ∀ a : Fin 3, Continuous (pderiv3 a u) := fun a => by
    unfold pderiv3
    exact ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hdu_cpt : ∀ a : Fin 3, HasCompactSupport (pderiv3 a u) := fun a => by
    refine HasCompactSupport.intro hcpt.isCompact fun x hx => ?_
    have hzero_nhds : u =ᶠ[nhds x] 0 := by
      have hopen : IsOpen (tsupport u)ᶜ := isClosed_tsupport u |>.isOpen_compl
      exact Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy =>
        image_eq_zero_of_notMem_tsupport hy
    unfold pderiv3
    rw [hzero_nhds.fderiv_eq]
    simp
  obtain ⟨R0, hR0_sub⟩ := hcpt.isCompact.isBounded.subset_ball (0 : Vec3)
  let R : ℝ := max R0 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R0 1)
  have hu_vanish : ∀ x : Vec3, R ≤ ‖x‖ → u x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hlt : ‖x‖ < R0 := by
      simpa [Metric.mem_ball, dist_zero_right] using hR0_sub hmem
    have hle : R0 ≤ R := le_max_left R0 1
    linarith
  -- Density `g_a(x) := 4 |u(x)|³ |∂_a u(x)|`
  let ga : Fin 3 → Vec3 → ℝ := fun a x => 4 * |u x| ^ 3 * |pderiv3 a u x|
  have hga_cont : ∀ a : Fin 3, Continuous (ga a) := fun a =>
    (continuous_const.mul (hu_cont.abs.pow 3)).mul (hdu_cont a).abs
  have hga_vanish : ∀ (a : Fin 3) (x : Vec3), R ≤ ‖x‖ → ga a x = 0 := by
    intro a x hx
    dsimp [ga]
    rw [hu_vanish x hx, abs_zero]; ring
  have hga_int : ∀ a : Fin 3, Integrable (ga a) volume := fun a =>
    (hga_cont a).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) R) fun x hx => by
        simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
        exact hga_vanish a x (le_of_lt hx))
  -- 1D FTC upper bounds `(u (mkVec3 x0 x1 x2))⁴ ≤ B_a` along each coordinate `a = 0, 1, 2`
  let B0 : ℝ × ℝ → ℝ := fun q => ∫ t : ℝ, ga 0 (mkVec3 t q.1 q.2)
  let B1 : ℝ × ℝ → ℝ := fun q => ∫ t : ℝ, ga 1 (mkVec3 q.1 t q.2)
  let B2 : ℝ × ℝ → ℝ := fun q => ∫ t : ℝ, ga 2 (mkVec3 q.1 q.2 t)
  have hB0_props : Continuous B0 ∧ HasCompactSupport B0 ∧
      ∀ q : ℝ × ℝ, Integrable (fun t : ℝ => ga 0 (mkVec3 t q.1 q.2)) volume := by
    apply continuous_and_hasCompactSupport_integral_fst hR_pos
      (Ψ := fun p : ℝ × (ℝ × ℝ) => ga 0 (mkVec3 p.1 p.2.1 p.2.2))
    · exact (hga_cont 0).comp (mkVec3_cont.comp
        (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
          (continuous_snd.comp continuous_snd))))
    · rintro t ⟨x1, x2⟩ (ht | hq)
      · exact hga_vanish 0 _ (le_trans ht (coord_le_norm_mkVec3 t x1 x2).1)
      · rw [Prod.norm_def] at hq
        rcases max_choice |x1| |x2| with hmax | hmax
        · rw [Real.norm_eq_abs, Real.norm_eq_abs, hmax] at hq
          exact hga_vanish 0 _ (le_trans hq (coord_le_norm_mkVec3 t x1 x2).2.1)
        · rw [Real.norm_eq_abs, Real.norm_eq_abs, hmax] at hq
          exact hga_vanish 0 _ (le_trans hq (coord_le_norm_mkVec3 t x1 x2).2.2)
  have hB1_props : Continuous B1 ∧ HasCompactSupport B1 ∧
      ∀ q : ℝ × ℝ, Integrable (fun t : ℝ => ga 1 (mkVec3 q.1 t q.2)) volume := by
    apply continuous_and_hasCompactSupport_integral_fst hR_pos
      (Ψ := fun p : ℝ × (ℝ × ℝ) => ga 1 (mkVec3 p.2.1 p.1 p.2.2))
    · exact (hga_cont 1).comp (mkVec3_cont.comp
        ((continuous_fst.comp continuous_snd).prodMk (continuous_fst.prodMk
          (continuous_snd.comp continuous_snd))))
    · rintro t ⟨x0, x2⟩ (ht | hq)
      · exact hga_vanish 1 _ (le_trans ht (coord_le_norm_mkVec3 x0 t x2).2.1)
      · rw [Prod.norm_def] at hq
        rcases max_choice |x0| |x2| with hmax | hmax
        · rw [Real.norm_eq_abs, Real.norm_eq_abs, hmax] at hq
          exact hga_vanish 1 _ (le_trans hq (coord_le_norm_mkVec3 x0 t x2).1)
        · rw [Real.norm_eq_abs, Real.norm_eq_abs, hmax] at hq
          exact hga_vanish 1 _ (le_trans hq (coord_le_norm_mkVec3 x0 t x2).2.2)
  have hB2_props : Continuous B2 ∧ HasCompactSupport B2 ∧
      ∀ q : ℝ × ℝ, Integrable (fun t : ℝ => ga 2 (mkVec3 q.1 q.2 t)) volume := by
    apply continuous_and_hasCompactSupport_integral_fst hR_pos
      (Ψ := fun p : ℝ × (ℝ × ℝ) => ga 2 (mkVec3 p.2.1 p.2.2 p.1))
    · exact (hga_cont 2).comp (mkVec3_cont.comp
        ((continuous_fst.comp continuous_snd).prodMk
          ((continuous_snd.comp continuous_snd).prodMk continuous_fst)))
    · rintro t ⟨x0, x1⟩ (ht | hq)
      · exact hga_vanish 2 _ (le_trans ht (coord_le_norm_mkVec3 x0 x1 t).2.2)
      · rw [Prod.norm_def] at hq
        rcases max_choice |x0| |x1| with hmax | hmax
        · rw [Real.norm_eq_abs, Real.norm_eq_abs, hmax] at hq
          exact hga_vanish 2 _ (le_trans hq (coord_le_norm_mkVec3 x0 x1 t).1)
        · rw [Real.norm_eq_abs, Real.norm_eq_abs, hmax] at hq
          exact hga_vanish 2 _ (le_trans hq (coord_le_norm_mkVec3 x0 x1 t).2.1)
  have hB0_nn : ∀ q, 0 ≤ B0 q := fun q => integral_nonneg fun _ => by dsimp [ga]; positivity
  have hB1_nn : ∀ q, 0 ≤ B1 q := fun q => integral_nonneg fun _ => by dsimp [ga]; positivity
  have hB2_nn : ∀ q, 0 ≤ B2 q := fun q => integral_nonneg fun _ => by dsimp [ga]; positivity
  -- Unified 1D line FTC helper along direction `basisVec3 a`
  have hline_ftc : ∀ (a : Fin 3) (base : Vec3) (s : ℝ),
      base a = 0 →
      Integrable (fun t : ℝ => ga a (base + t • basisVec3 a)) volume →
      (u (base + s • basisVec3 a)) ^ 4 ≤ ∫ t : ℝ, ga a (base + t • basisVec3 a) := by
    intro a base s hba hint_line
    have hnorm_ge : ∀ t : ℝ, |t| ≤ ‖base + t • basisVec3 a‖ := fun t => by
      have hcoord : |(base + t • basisVec3 a) a| = |t| := by
        simp [basisVec3, EuclideanSpace.single, hba]
      have hle_norm : |(base + t • basisVec3 a) a| ≤ ‖base + t • basisVec3 a‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (base + t • basisVec3 a) a
      linarith
    by_cases hlt : s ≤ -R
    · have hge_s : R ≤ |s| := by rw [abs_of_neg (by linarith)]; linarith
      rw [hu_vanish _ (le_trans hge_s (hnorm_ge s)), zero_pow (by norm_num)]
      exact integral_nonneg fun _ => by dsimp [ga]; positivity
    · have hgt : -R < s := lt_of_not_ge hlt
      let φ : ℝ → ℝ := fun t => (u (base + t • basisVec3 a)) ^ 4
      let φ' : ℝ → ℝ := fun t =>
        4 * (u (base + t • basisVec3 a)) ^ 3 * pderiv3 a u (base + t • basisVec3 a)
      have hderiv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
        intro t
        have hline_d : HasDerivAt (fun r : ℝ => base + r • basisVec3 a) (basisVec3 a) t := by
          simpa using ((hasDerivAt_id t).smul_const (basisVec3 a)).const_add base
        have hu_d : HasDerivAt (fun r : ℝ => u (base + r • basisVec3 a))
            (pderiv3 a u (base + t • basisVec3 a)) t :=
          (hu.differentiable one_ne_zero (base + t • basisVec3 a)).hasFDerivAt.comp_hasDerivAt
            t hline_d
        have hpow_d := hu_d.pow 4
        have hval : ((4 : ℕ) : ℝ) * (u (base + t • basisVec3 a)) ^ (4 - 1) *
            pderiv3 a u (base + t • basisVec3 a) = φ' t := by
          dsimp [φ']
        rw [hval] at hpow_d
        exact hpow_d
      have hφ'_cont : Continuous φ' := by
        have hline_c : Continuous (fun r : ℝ => base + r • basisVec3 a) :=
          continuous_const.add (continuous_id.smul continuous_const)
        exact (continuous_const.mul ((hu_cont.comp hline_c).pow 3)).mul
          ((hdu_cont a).comp hline_c)
      have hφ_left : φ (-R) = 0 := by
        dsimp [φ]
        have hge : R ≤ |-R| := by rw [abs_neg, abs_of_pos hR_pos]
        rw [hu_vanish _ (le_trans hge (hnorm_ge (-R))), zero_pow (by norm_num)]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := -R) (b := s) (fun t _ => hderiv t) (hφ'_cont.intervalIntegrable (-R) s)
      rw [hφ_left, sub_zero] at hftc
      change φ s ≤ _
      rw [← hftc, intervalIntegral.integral_of_le (le_of_lt hgt)]
      have hpw_le : ∀ t : ℝ, φ' t ≤ ga a (base + t • basisVec3 a) := fun t => by
        dsimp [φ', ga]
        have h1 : (u (base + t • basisVec3 a)) ^ 3 * pderiv3 a u (base + t • basisVec3 a) ≤
            |(u (base + t • basisVec3 a)) ^ 3 * pderiv3 a u (base + t • basisVec3 a)| :=
          le_abs_self _
        rw [abs_mul, abs_pow] at h1
        linarith
      calc (∫ t in Set.Ioc (-R) s, φ' t)
          ≤ ∫ t in Set.Ioc (-R) s, ga a (base + t • basisVec3 a) :=
            integral_mono (hφ'_cont.integrableOn_Ioc) hint_line.integrableOn hpw_le
        _ ≤ ∫ t : ℝ, ga a (base + t • basisVec3 a) :=
            setIntegral_le_integral hint_line (Eventually.of_forall fun _ => by dsimp [ga]; positivity)
  have hpt_u6 : ∀ x0 x1 x2 : ℝ,
      (u (mkVec3 x0 x1 x2)) ^ 6 ≤
        Real.sqrt (B2 (x0, x1)) * (Real.sqrt (B0 (x1, x2)) * Real.sqrt (B1 (x0, x2))) := by
    intro x0 x1 x2
    have heq0 : ∀ t : ℝ, mkVec3 0 x1 x2 + t • basisVec3 0 = mkVec3 t x1 x2 := fun t => by
      ext i; fin_cases i <;> simp [mkVec3, basisVec3, EuclideanSpace.single]
    have heq1 : ∀ t : ℝ, mkVec3 x0 0 x2 + t • basisVec3 1 = mkVec3 x0 t x2 := fun t => by
      ext i; fin_cases i <;> simp [mkVec3, basisVec3, EuclideanSpace.single]
    have heq2 : ∀ t : ℝ, mkVec3 x0 x1 0 + t • basisVec3 2 = mkVec3 x0 x1 t := fun t => by
      ext i; fin_cases i <;> simp [mkVec3, basisVec3, EuclideanSpace.single]
    have hb0 : (u (mkVec3 x0 x1 x2)) ^ 4 ≤ B0 (x1, x2) := by
      have h := hline_ftc 0 (mkVec3 0 x1 x2) x0 (by simp [mkVec3])
        (by simpa only [heq0] using hB0_props.2.2 (x1, x2))
      simpa only [heq0] using h
    have hb1 : (u (mkVec3 x0 x1 x2)) ^ 4 ≤ B1 (x0, x2) := by
      have h := hline_ftc 1 (mkVec3 x0 0 x2) x1 (by simp [mkVec3])
        (by simpa only [heq1] using hB1_props.2.2 (x0, x2))
      simpa only [heq1] using h
    have hb2 : (u (mkVec3 x0 x1 x2)) ^ 4 ≤ B2 (x0, x1) := by
      have h := hline_ftc 2 (mkVec3 x0 x1 0) x2 (by simp [mkVec3])
        (by simpa only [heq2] using hB2_props.2.2 (x0, x1))
      simpa only [heq2] using h
    have hpow12 : ((u (mkVec3 x0 x1 x2)) ^ 6) ^ 2 ≤
        B2 (x0, x1) * (B0 (x1, x2) * B1 (x0, x2)) := by
      have h01 : (u (mkVec3 x0 x1 x2)) ^ 4 * (u (mkVec3 x0 x1 x2)) ^ 4 ≤
          B0 (x1, x2) * B1 (x0, x2) :=
        mul_le_mul hb0 hb1 (by positivity) (hB0_nn (x1, x2))
      have h012 : (u (mkVec3 x0 x1 x2)) ^ 4 *
            ((u (mkVec3 x0 x1 x2)) ^ 4 * (u (mkVec3 x0 x1 x2)) ^ 4) ≤
          B2 (x0, x1) * (B0 (x1, x2) * B1 (x0, x2)) :=
        mul_le_mul hb2 h01 (by positivity) (hB2_nn (x0, x1))
      calc ((u (mkVec3 x0 x1 x2)) ^ 6) ^ 2
          = (u (mkVec3 x0 x1 x2)) ^ 4 *
              ((u (mkVec3 x0 x1 x2)) ^ 4 * (u (mkVec3 x0 x1 x2)) ^ 4) := by ring
        _ ≤ B2 (x0, x1) * (B0 (x1, x2) * B1 (x0, x2)) := h012
    have h6_nn : 0 ≤ (u (mkVec3 x0 x1 x2)) ^ 6 := by positivity
    rw [← Real.sqrt_mul (hB0_nn (x1, x2)),
      ← Real.sqrt_mul (hB2_nn (x0, x1)), ← Real.sqrt_sq h6_nn]
    exact Real.sqrt_le_sqrt hpow12
  -- Auxiliary compactly supported 1D partial integrals of `B0, B1, B2`
  obtain ⟨R2, hR2_sub⟩ :=
    (hB0_props.2.1.isCompact.union (hB1_props.2.1.isCompact.union hB2_props.2.1.isCompact)).isBounded.subset_ball
      (0 : ℝ × ℝ)
  let Rb : ℝ := max R2 1
  have hRb_pos : 0 < Rb := lt_of_lt_of_le zero_lt_one (le_max_right R2 1)
  have hB_vanish : ∀ a b : ℝ, Rb ≤ |a| ∨ Rb ≤ |b| →
      B0 (a, b) = 0 ∧ B1 (a, b) = 0 ∧ B2 (a, b) = 0 := by
    intro a b hab
    have hnorm_ge : Rb ≤ ‖(a, b)‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      rcases hab with ha | hb
      · exact le_trans ha (le_max_left _ _)
      · exact le_trans hb (le_max_right _ _)
    have hnot_ball : (a, b) ∉ Metric.ball (0 : ℝ × ℝ) R2 := by
      simp only [Metric.mem_ball, dist_zero_right, not_lt]
      exact le_trans (le_max_left R2 1) hnorm_ge
    refine ⟨?_, ?_, ?_⟩
    · exact image_eq_zero_of_notMem_tsupport fun hm =>
        hnot_ball (hR2_sub (Or.inl hm))
    · exact image_eq_zero_of_notMem_tsupport fun hm =>
        hnot_ball (hR2_sub (Or.inr (Or.inl hm)))
    · exact image_eq_zero_of_notMem_tsupport fun hm =>
        hnot_ball (hR2_sub (Or.inr (Or.inr hm)))
  let I0 : ℝ → ℝ := fun x1 => ∫ x2 : ℝ, B0 (x1, x2)
  let I1 : ℝ → ℝ := fun x0 => ∫ x2 : ℝ, B1 (x0, x2)
  let I2 : ℝ → ℝ := fun x0 => ∫ x1 : ℝ, B2 (x0, x1)
  have hI0_props : Continuous I0 ∧ HasCompactSupport I0 ∧
      ∀ x1 : ℝ, Integrable (fun x2 : ℝ => B0 (x1, x2)) volume := by
    apply continuous_and_hasCompactSupport_integral_fst hRb_pos
      (hB0_props.1.comp (continuous_snd.prodMk continuous_fst))
    intro x2 x1 h
    rw [Real.norm_eq_abs] at h
    exact (hB_vanish x1 x2 h.symm).1
  have hI1_props : Continuous I1 ∧ HasCompactSupport I1 ∧
      ∀ x0 : ℝ, Integrable (fun x2 : ℝ => B1 (x0, x2)) volume := by
    apply continuous_and_hasCompactSupport_integral_fst hRb_pos
      (hB1_props.1.comp (continuous_snd.prodMk continuous_fst))
    intro x2 x0 h
    rw [Real.norm_eq_abs] at h
    exact (hB_vanish x0 x2 h.symm).2.1
  have hI2_props : Continuous I2 ∧ HasCompactSupport I2 ∧
      ∀ x0 : ℝ, Integrable (fun x1 : ℝ => B2 (x0, x1)) volume := by
    apply continuous_and_hasCompactSupport_integral_fst hRb_pos
      (hB2_props.1.comp (continuous_snd.prodMk continuous_fst))
    intro x1 x0 h
    rw [Real.norm_eq_abs] at h
    exact (hB_vanish x0 x1 h.symm).2.2
  have hI0_nn : ∀ x1, 0 ≤ I0 x1 := fun x1 => integral_nonneg fun x2 => hB0_nn (x1, x2)
  have hI1_nn : ∀ x0, 0 ≤ I1 x0 := fun x0 => integral_nonneg fun x2 => hB1_nn (x0, x2)
  have hI2_nn : ∀ x0, 0 ≤ I2 x0 := fun x0 => integral_nonneg fun x1 => hB2_nn (x0, x1)
  -- Step 1 (inner `x2` integral):
  have hstep_x2 : ∀ x0 x1 : ℝ,
      (∫ x2 : ℝ, (u (mkVec3 x0 x1 x2)) ^ 6) ≤
        Real.sqrt (I1 x0) * (Real.sqrt (B2 (x0, x1)) * Real.sqrt (I0 x1)) := by
    intro x0 x1
    have hu6_x2_int : Integrable (fun x2 : ℝ => (u (mkVec3 x0 x1 x2)) ^ 6) volume := by
      have hc : Continuous (fun x2 : ℝ => (u (mkVec3 x0 x1 x2)) ^ 6) :=
        (hu_cont.comp (mkVec3_cont.comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).pow 6
      refine hc.integrable_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R) fun x2 hx2 => ?_)
      simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hx2
      rw [hu_vanish _ (le_trans (le_of_lt hx2) (coord_le_norm_mkVec3 x0 x1 x2).2.2),
        zero_pow (by norm_num)]
    have hprod_x2_int :
        Integrable (fun x2 : ℝ => Real.sqrt (B0 (x1, x2)) * Real.sqrt (B1 (x0, x2))) volume := by
      have hc : Continuous (fun x2 : ℝ => Real.sqrt (B0 (x1, x2)) * Real.sqrt (B1 (x0, x2))) :=
        (Real.continuous_sqrt.comp (hB0_props.1.comp (continuous_const.prodMk continuous_id))).mul
          (Real.continuous_sqrt.comp (hB1_props.1.comp (continuous_const.prodMk continuous_id)))
      refine hc.integrable_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) Rb) fun x2 hx2 => ?_)
      simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hx2
      rw [(hB_vanish x1 x2 (Or.inr (le_of_lt hx2))).1, Real.sqrt_zero, zero_mul]
    have hcs_x2 :
        (∫ x2 : ℝ, Real.sqrt (B0 (x1, x2)) * Real.sqrt (B1 (x0, x2))) ≤
          Real.sqrt (I0 x1) * Real.sqrt (I1 x0) := by
      have hsq0 : (fun x2 : ℝ => (Real.sqrt (B0 (x1, x2))) ^ 2) = fun x2 : ℝ => B0 (x1, x2) := by
        ext x2; exact Real.sq_sqrt (hB0_nn (x1, x2))
      have hsq1 : (fun x2 : ℝ => (Real.sqrt (B1 (x0, x2))) ^ 2) = fun x2 : ℝ => B1 (x0, x2) := by
        ext x2; exact Real.sq_sqrt (hB1_nn (x0, x2))
      have h := integral_mul_le_sqrt_mul_sqrt
        (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
        (by rw [hsq0]; exact hI0_props.2.2 x1)
        (by rw [hsq1]; exact hI1_props.2.2 x0)
        hprod_x2_int
      simpa only [hsq0, hsq1, I0, I1] using h
    calc (∫ x2 : ℝ, (u (mkVec3 x0 x1 x2)) ^ 6)
        ≤ ∫ x2 : ℝ,
            Real.sqrt (B2 (x0, x1)) * (Real.sqrt (B0 (x1, x2)) * Real.sqrt (B1 (x0, x2))) :=
          integral_mono hu6_x2_int (hprod_x2_int.const_mul _) (hpt_u6 x0 x1)
      _ = Real.sqrt (B2 (x0, x1)) *
            (∫ x2 : ℝ, Real.sqrt (B0 (x1, x2)) * Real.sqrt (B1 (x0, x2))) :=
          integral_const_mul _ _
      _ ≤ Real.sqrt (B2 (x0, x1)) * (Real.sqrt (I0 x1) * Real.sqrt (I1 x0)) :=
          mul_le_mul_of_nonneg_left hcs_x2 (Real.sqrt_nonneg _)
      _ = Real.sqrt (I1 x0) * (Real.sqrt (B2 (x0, x1)) * Real.sqrt (I0 x1)) := by ring
  -- Step 2 (middle `x1` integral):
  have hu6_int : Integrable (fun x : Vec3 => (u x) ^ 6) volume :=
    (hu_cont.pow 6).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) R) fun x hx => by
        simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
        change (u x) ^ 6 = 0
        rw [hu_vanish x (le_of_lt hx), zero_pow (by norm_num)])
  have hstep_x1 : ∀ x0 : ℝ,
      Integrable (fun x1 : ℝ => ∫ x2 : ℝ, (u (mkVec3 x0 x1 x2)) ^ 6) volume →
      (∫ x1 : ℝ, ∫ x2 : ℝ, (u (mkVec3 x0 x1 x2)) ^ 6) ≤
        Real.sqrt (∫ x1 : ℝ, I0 x1) * (Real.sqrt (I1 x0) * Real.sqrt (I2 x0)) := by
    intro x0 hint_lhs
    have hprod_x1_int :
        Integrable (fun x1 : ℝ => Real.sqrt (B2 (x0, x1)) * Real.sqrt (I0 x1)) volume := by
      have hc : Continuous (fun x1 : ℝ => Real.sqrt (B2 (x0, x1)) * Real.sqrt (I0 x1)) :=
        (Real.continuous_sqrt.comp (hB2_props.1.comp (continuous_const.prodMk continuous_id))).mul
          (Real.continuous_sqrt.comp hI0_props.1)
      refine hc.integrable_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) Rb) fun x1 hx1 => ?_)
      simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hx1
      rw [(hB_vanish x0 x1 (Or.inr (le_of_lt hx1))).2.2, Real.sqrt_zero, zero_mul]
    have hI0_int : Integrable I0 volume :=
      hI0_props.1.integrable_of_hasCompactSupport hI0_props.2.1
    have hcs_x1 :
        (∫ x1 : ℝ, Real.sqrt (B2 (x0, x1)) * Real.sqrt (I0 x1)) ≤
          Real.sqrt (I2 x0) * Real.sqrt (∫ x1 : ℝ, I0 x1) := by
      have hsq2 : (fun x1 : ℝ => (Real.sqrt (B2 (x0, x1))) ^ 2) = fun x1 : ℝ => B2 (x0, x1) := by
        ext x1; exact Real.sq_sqrt (hB2_nn (x0, x1))
      have hsq0 : (fun x1 : ℝ => (Real.sqrt (I0 x1)) ^ 2) = I0 := by
        ext x1; exact Real.sq_sqrt (hI0_nn x1)
      have h := integral_mul_le_sqrt_mul_sqrt
        (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
        (by rw [hsq2]; exact hI2_props.2.2 x0)
        (by rw [hsq0]; exact hI0_int)
        hprod_x1_int
      simpa only [hsq2, hsq0, I2] using h
    calc (∫ x1 : ℝ, ∫ x2 : ℝ, (u (mkVec3 x0 x1 x2)) ^ 6)
        ≤ ∫ x1 : ℝ, Real.sqrt (I1 x0) * (Real.sqrt (B2 (x0, x1)) * Real.sqrt (I0 x1)) :=
          integral_mono hint_lhs (hprod_x1_int.const_mul _) (hstep_x2 x0)
      _ = Real.sqrt (I1 x0) * (∫ x1 : ℝ, Real.sqrt (B2 (x0, x1)) * Real.sqrt (I0 x1)) :=
          integral_const_mul _ _
      _ ≤ Real.sqrt (I1 x0) * (Real.sqrt (I2 x0) * Real.sqrt (∫ x1 : ℝ, I0 x1)) :=
          mul_le_mul_of_nonneg_left hcs_x1 (Real.sqrt_nonneg _)
      _ = Real.sqrt (∫ x1 : ℝ, I0 x1) * (Real.sqrt (I1 x0) * Real.sqrt (I2 x0)) := by ring
  -- Step 3 (outer `x0` integral):
  have hI0_int : Integrable I0 volume :=
    hI0_props.1.integrable_of_hasCompactSupport hI0_props.2.1
  have hI1_int : Integrable I1 volume :=
    hI1_props.1.integrable_of_hasCompactSupport hI1_props.2.1
  have hI2_int : Integrable I2 volume :=
    hI2_props.1.integrable_of_hasCompactSupport hI2_props.2.1
  have hprod_x0_int :
      Integrable (fun x0 : ℝ => Real.sqrt (I1 x0) * Real.sqrt (I2 x0)) volume :=
    ((Real.continuous_sqrt.comp hI1_props.1).mul
      (Real.continuous_sqrt.comp hI2_props.1)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hI1_props.2.1.isCompact fun x0 hx0 => by
        change Real.sqrt (I1 x0) * Real.sqrt (I2 x0) = 0
        rw [image_eq_zero_of_notMem_tsupport hx0, Real.sqrt_zero, zero_mul])
  have hcs_x0 :
      (∫ x0 : ℝ, Real.sqrt (I1 x0) * Real.sqrt (I2 x0)) ≤
        Real.sqrt (∫ x0 : ℝ, I1 x0) * Real.sqrt (∫ x0 : ℝ, I2 x0) := by
    have hsq1 : (fun x0 : ℝ => (Real.sqrt (I1 x0)) ^ 2) = I1 := by
      ext x0; exact Real.sq_sqrt (hI1_nn x0)
    have hsq2 : (fun x0 : ℝ => (Real.sqrt (I2 x0)) ^ 2) = I2 := by
      ext x0; exact Real.sq_sqrt (hI2_nn x0)
    have h := integral_mul_le_sqrt_mul_sqrt
      (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
      (by rw [hsq1]; exact hI1_int)
      (by rw [hsq2]; exact hI2_int)
      hprod_x0_int
    simpa only [hsq1, hsq2] using h
  have hu6_comp_int :
      Integrable (fun p : ℝ × (ℝ × ℝ) => (u (mkVec3 p.1 p.2.1 p.2.2)) ^ 6) volume := by
    have h := (measurePreserving_vec3EquivR3.integrable_comp_emb
      vec3EquivR3.measurableEmbedding).mpr hu6_int
    simpa only [Function.comp_def, vec3EquivR3_apply] using h
  have hu6_outer_int :
      Integrable (fun x0 : ℝ => ∫ x1 : ℝ, ∫ x2 : ℝ, (u (mkVec3 x0 x1 x2)) ^ 6) volume := by
    refine hu6_comp_int.integral_prod_left.congr ?_
    filter_upwards [Integrable.prod_right_ae hu6_comp_int] with x0 hx0
    exact MeasureTheory.integral_prod (fun q : ℝ × ℝ => (u (mkVec3 x0 q.1 q.2)) ^ 6) hx0
  have hu6_le_three_sq :
      (∫ x : Vec3, (u x) ^ 6) ≤
        Real.sqrt (∫ x1 : ℝ, I0 x1) *
          (Real.sqrt (∫ x0 : ℝ, I1 x0) * Real.sqrt (∫ x0 : ℝ, I2 x0)) := by
    rw [integral_vec3_eq_iterated hu6_int]
    have hae_x0 : ∀ᵐ x0 : ℝ ∂volume,
        (∫ x1 : ℝ, ∫ x2 : ℝ, (u (mkVec3 x0 x1 x2)) ^ 6) ≤
          Real.sqrt (∫ x1 : ℝ, I0 x1) * (Real.sqrt (I1 x0) * Real.sqrt (I2 x0)) := by
      filter_upwards [Integrable.prod_right_ae hu6_comp_int] with x0 hx0
      exact hstep_x1 x0 hx0.integral_prod_left
    calc (∫ x0 : ℝ, ∫ x1 : ℝ, ∫ x2 : ℝ, (u (mkVec3 x0 x1 x2)) ^ 6)
        ≤ ∫ x0 : ℝ, Real.sqrt (∫ x1 : ℝ, I0 x1) * (Real.sqrt (I1 x0) * Real.sqrt (I2 x0)) :=
          integral_mono_ae hu6_outer_int (hprod_x0_int.const_mul _) hae_x0
      _ = Real.sqrt (∫ x1 : ℝ, I0 x1) *
            (∫ x0 : ℝ, Real.sqrt (I1 x0) * Real.sqrt (I2 x0)) :=
          integral_const_mul _ _
      _ ≤ Real.sqrt (∫ x1 : ℝ, I0 x1) *
            (Real.sqrt (∫ x0 : ℝ, I1 x0) * Real.sqrt (∫ x0 : ℝ, I2 x0)) :=
          mul_le_mul_of_nonneg_left hcs_x0 (Real.sqrt_nonneg _)
  -- Identify `∫ I0 = ∫ ga 0`, `∫ I1 = ∫ ga 1`, `∫ I2 = ∫ ga 2` via Fubini
  have heq_I0 : (∫ x1 : ℝ, I0 x1) = ∫ x : Vec3, ga 0 x := by
    have hB0_int : Integrable B0 volume :=
      hB0_props.1.integrable_of_hasCompactSupport hB0_props.2.1
    have hga0_comp :
        Integrable (fun p : ℝ × (ℝ × ℝ) => ga 0 (mkVec3 p.1 p.2.1 p.2.2)) volume := by
      have h := (measurePreserving_vec3EquivR3.integrable_comp_emb
        vec3EquivR3.measurableEmbedding).mpr (hga_int 0)
      simpa only [Function.comp_def, vec3EquivR3_apply] using h
    calc (∫ x1 : ℝ, I0 x1)
        = ∫ q : ℝ × ℝ, B0 q := (MeasureTheory.integral_prod B0 hB0_int).symm
      _ = ∫ t : ℝ, ∫ q : ℝ × ℝ, ga 0 (mkVec3 t q.1 q.2) :=
          (MeasureTheory.integral_integral_swap hga0_comp).symm
      _ = ∫ p : ℝ × (ℝ × ℝ), ga 0 (mkVec3 p.1 p.2.1 p.2.2) :=
          (MeasureTheory.integral_prod
            (fun p : ℝ × (ℝ × ℝ) => ga 0 (mkVec3 p.1 p.2.1 p.2.2)) hga0_comp).symm
      _ = ∫ x : Vec3, ga 0 x := by
          rw [← measurePreserving_vec3EquivR3.integral_comp vec3EquivR3.measurableEmbedding (ga 0)]
          simp_rw [vec3EquivR3_apply]
  have heq_I1 : (∫ x0 : ℝ, I1 x0) = ∫ x : Vec3, ga 1 x := by
    have hga1_comp :
        Integrable (fun p : ℝ × (ℝ × ℝ) => ga 1 (mkVec3 p.1 p.2.1 p.2.2)) volume := by
      have h := (measurePreserving_vec3EquivR3.integrable_comp_emb
        vec3EquivR3.measurableEmbedding).mpr (hga_int 1)
      simpa only [Function.comp_def, vec3EquivR3_apply] using h
    rw [integral_vec3_eq_iterated (hga_int 1)]
    refine integral_congr_ae ?_
    filter_upwards [Integrable.prod_right_ae hga1_comp] with x0 hx0
    dsimp [I1, B1]
    exact (MeasureTheory.integral_integral_swap hx0).symm
  have heq_I2 : (∫ x0 : ℝ, I2 x0) = ∫ x : Vec3, ga 2 x := by
    rw [integral_vec3_eq_iterated (hga_int 2)]
  rw [heq_I0, heq_I1, heq_I2] at hu6_le_three_sq
  -- Bound each `∫ ga a ≤ 4 √(∫ u⁶) √(∑_b ∫ (∂_b u)²)` by Cauchy–Schwarz on `ℝ³`
  let I6 : ℝ := ∫ x : Vec3, (u x) ^ 6
  let Sgrad : ℝ := ∑ a : Fin 3, ∫ x : Vec3, (pderiv3 a u x) ^ 2
  have hI6_nn : 0 ≤ I6 := integral_nonneg fun _ => by positivity
  have hSgrad_nn : 0 ≤ Sgrad :=
    Finset.sum_nonneg fun a _ => integral_nonneg fun _ => sq_nonneg _
  have hga_le : ∀ a : Fin 3,
      (∫ x : Vec3, ga a x) ≤ 4 * Real.sqrt I6 * Real.sqrt Sgrad := by
    intro a
    have hdu2_int : Integrable (fun x : Vec3 => (pderiv3 a u x) ^ 2) volume :=
      ((hdu_cont a).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (hdu_cpt a).isCompact fun x hx => by
          change (pderiv3 a u x) ^ 2 = 0
          rw [image_eq_zero_of_notMem_tsupport hx, zero_pow two_ne_zero])
    have hF_sq : (fun x : Vec3 => (4 * |u x| ^ 3) ^ 2) = fun x : Vec3 => 16 * (u x) ^ 6 := by
      ext x
      have habs2 : |u x| ^ 2 = (u x) ^ 2 := sq_abs (u x)
      calc (4 * |u x| ^ 3) ^ 2 = 16 * (|u x| ^ 2) ^ 3 := by ring
        _ = 16 * (u x) ^ 6 := by rw [habs2]; ring
    have hG_sq : (fun x : Vec3 => |pderiv3 a u x| ^ 2) = fun x : Vec3 => (pderiv3 a u x) ^ 2 := by
      ext x; exact sq_abs _
    have hcs := integral_mul_le_sqrt_mul_sqrt
      (F := fun x : Vec3 => 4 * |u x| ^ 3)
      (G := fun x : Vec3 => |pderiv3 a u x|)
      (fun _ => by positivity) (fun _ => abs_nonneg _)
      (by rw [hF_sq]; exact hu6_int.const_mul 16)
      (by rw [hG_sq]; exact hdu2_int)
      (hga_int a)
    rw [hF_sq, hG_sq, integral_const_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)] at hcs
    have hsqrt16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt16] at hcs
    have hda_le : (∫ x : Vec3, (pderiv3 a u x) ^ 2) ≤ Sgrad :=
      Finset.single_le_sum
        (f := fun b : Fin 3 => ∫ x : Vec3, (pderiv3 b u x) ^ 2)
        (fun b _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ a)
    calc (∫ x : Vec3, ga a x)
        ≤ (4 * Real.sqrt I6) * Real.sqrt (∫ x : Vec3, (pderiv3 a u x) ^ 2) := hcs
      _ ≤ (4 * Real.sqrt I6) * Real.sqrt Sgrad :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hda_le) (by positivity)
      _ = 4 * Real.sqrt I6 * Real.sqrt Sgrad := by ring
  let W : ℝ := 4 * Real.sqrt I6 * Real.sqrt Sgrad
  have hW_nn : 0 ≤ W := by dsimp [W]; positivity
  have hsq_le : I6 ≤ Real.sqrt W * (Real.sqrt W * Real.sqrt W) := by
    have h0 := Real.sqrt_le_sqrt (hga_le 0)
    have h1 := Real.sqrt_le_sqrt (hga_le 1)
    have h2 := Real.sqrt_le_sqrt (hga_le 2)
    have h12 : Real.sqrt (∫ x : Vec3, ga 1 x) * Real.sqrt (∫ x : Vec3, ga 2 x) ≤
        Real.sqrt W * Real.sqrt W :=
      mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    exact le_trans hu6_le_three_sq
      (mul_le_mul h0 h12 (by positivity) (Real.sqrt_nonneg _))
  have hpow2 : I6 ^ 2 ≤ W ^ 3 := by
    have hp := pow_le_pow_left₀ hI6_nn hsq_le 2
    have hrhs : (Real.sqrt W * (Real.sqrt W * Real.sqrt W)) ^ 2 = W ^ 3 := by
      calc (Real.sqrt W * (Real.sqrt W * Real.sqrt W)) ^ 2
          = ((Real.sqrt W) ^ 2) ^ 3 := by ring
        _ = W ^ 3 := by rw [Real.sq_sqrt hW_nn]
    rwa [hrhs] at hp
  have hpow4 : I6 ^ 4 ≤ 4096 * I6 ^ 3 * Sgrad ^ 3 := by
    have hp := pow_le_pow_left₀ (sq_nonneg I6) hpow2 2
    have hlhs : (I6 ^ 2) ^ 2 = I6 ^ 4 := by ring
    have hrhs : (W ^ 3) ^ 2 = 4096 * I6 ^ 3 * Sgrad ^ 3 := by
      dsimp [W]
      calc ((4 * Real.sqrt I6 * Real.sqrt Sgrad) ^ 3) ^ 2
          = 4096 * ((Real.sqrt I6) ^ 2) ^ 3 * ((Real.sqrt Sgrad) ^ 2) ^ 3 := by ring
        _ = 4096 * I6 ^ 3 * Sgrad ^ 3 := by
            rw [Real.sq_sqrt hI6_nn, Real.sq_sqrt hSgrad_nn]
    rwa [hlhs, hrhs] at hp
  by_cases hI6_0 : I6 = 0
  · change I6 ≤ 4096 * Sgrad ^ 3
    rw [hI6_0]; positivity
  · have hI6_pos : 0 < I6 := lt_of_le_of_ne hI6_nn (Ne.symm hI6_0)
    have hI6_3_pos : 0 < I6 ^ 3 := pow_pos hI6_pos 3
    have hmul_le : I6 * I6 ^ 3 ≤ (4096 * Sgrad ^ 3) * I6 ^ 3 := by
      calc I6 * I6 ^ 3 = I6 ^ 4 := by ring
        _ ≤ 4096 * I6 ^ 3 * Sgrad ^ 3 := hpow4
        _ = (4096 * Sgrad ^ 3) * I6 ^ 3 := by ring
    exact le_of_mul_le_mul_right hmul_le hI6_3_pos

end TruthMines.LukMoschidisProblem22
end
