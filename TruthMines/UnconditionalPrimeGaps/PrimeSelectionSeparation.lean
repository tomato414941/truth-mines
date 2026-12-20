import TruthMines.UnconditionalPrimeGaps.PrimePairCover
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Feasibility of the selection condition at nonunit densities

For each prescribed density and every window there is a selected subset
whose total error up to Q is at most Q sqrt X log(2X). The proof uses
conditional expectations on a finite set without a measure space.
-/

set_option autoImplicit false
open Classical Filter

namespace TruthMines.UnconditionalPrimeGaps

private lemma round_subset {ι : Type*} (U : Finset ι)
    (v : ℕ → ι → ℝ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (S : Finset ℕ) :
    ∃ P ⊆ S, (∑ i ∈ U, (∑ n ∈ S, ((if n ∈ P then (1 : ℝ) else 0) - δ) * v n i) ^ 2) ≤
      ∑ n ∈ S, ∑ i ∈ U, v n i ^ 2 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, Finset.empty_subset _, by simp⟩
  | @insert n S hn ih =>
    obtain ⟨P, hP, hsum⟩ := ih
    let t := fun i => ∑ m ∈ S, ((if m ∈ P then (1 : ℝ) else 0) - δ) * v m i
    let lo := ∑ i ∈ U, ((0 - δ) * v n i + t i) ^ 2
    let hi := ∑ i ∈ U, ((1 - δ) * v n i + t i) ^ 2
    let c := ∑ n ∈ insert n S, ∑ i ∈ U, v n i ^ 2
    have avg : (1-δ)*lo + δ*hi ≤ c := by
      dsimp only [lo, hi, c]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_insert hn]
      refine le_trans (b := (∑ i ∈ U, v n i ^ 2) + ∑ i ∈ U, t i ^ 2) ?_
        (add_le_add (le_refl _) hsum)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hd : 0 ≤ 1 - δ * (1 - δ) := by nlinarith [sq_nonneg (δ - 1/2)]
      linarith only [mul_nonneg hd (sq_nonneg (v n i))]
    by_cases hl : lo ≤ c
    · refine ⟨P, hP.trans (Finset.subset_insert _ _), ?_⟩
      have hnP : n ∉ P := fun h => hn (hP h)
      simp only [Finset.sum_insert hn, hnP, ↓reduceIte]
      dsimp only [lo, c, t] at hl
      rw [Finset.sum_insert hn] at hl
      exact hl
    · have hh : hi ≤ c := by
        by_contra! ht
        have hl' := lt_of_not_ge hl
        have h := min_le_left lo hi
        have g := min_le_right lo hi
        have m := lt_min hl' ht
        nlinarith only [avg, m, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h1),
          mul_le_mul_of_nonneg_left g h0]
      refine ⟨insert n P, Finset.insert_subset_insert n hP, ?_⟩
      refine le_trans (le_of_eq ?_) hh
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_insert hn, ite_eq_left (Finset.mem_insert_self _ _)]
      have he : (∑ m ∈ S, ((if m ∈ insert n P then (1 : ℝ) else 0) - δ) * v m i) = t i := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmn : m ≠ n := by rintro rfl; exact hn hm
        simp [hmn]
      rw [he]

private lemma round_primes (X Q : ℕ) (hX : 1 ≤ X) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ∃ P ⊆ (Finset.Ioc X (2 * X)).filter Nat.Prime,
      (∑ q ∈ Finset.Icc 1 Q, primeSelectionDiscrepancy X q P δ) ≤
        (Q : ℝ) * Real.sqrt X * Real.log ((2 * X : ℕ) : ℝ) := by
  let I := Finset.Ioc X (2 * X)
  let S := Finset.Icc 1 Q
  let U := S.sigma (fun q => Finset.range q)
  let v := fun n : ℕ => fun i : Σ _ : ℕ, ℕ => if i.2 = n % i.1 then primeLog n else 0
  let L := Real.log ((2 * X : ℕ) : ℝ)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * X))
  obtain ⟨T, hT, hvar⟩ := round_subset U v h0 h1 I
  let P := T.filter Nat.Prime
  refine ⟨P, Finset.filter_subset_filter _ hT, ?_⟩
  have hv : (∑ n ∈ I, ∑ i ∈ U, v n i ^ 2) ≤ X * ((Q : ℝ) * L ^ 2) := by
    have hcard : I.card = X := by simp [I]; omega
    have hs : S.card = Q := by simp [S]
    calc
      _ ≤ ∑ _ ∈ I, ∑ _ ∈ S, L ^ 2 := by
        refine Finset.sum_le_sum fun n hn => ?_
        dsimp only [U]
        rw [Finset.sum_sigma]
        refine Finset.sum_le_sum fun q hq => ?_
        have hp : 0 < q := (Finset.mem_Icc.mp hq).1
        rw [Finset.sum_eq_single_of_mem (n % q) (Finset.mem_range.mpr (Nat.mod_lt n hp)) ?_]
        · simpa [v] using pow_le_pow_left₀ (primeLog_nonneg n)
            (show primeLog n ≤ L from primeLog_le_log (Finset.mem_Ioc.mp hn).2 (by omega)) 2
        · intro b _ hb
          simp [v, hb]
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, hs, hcard]
  let f := fun q b => ∑ n ∈ I,
    ((if n ∈ T then (1 : ℝ) else 0) - δ) * v n (Sigma.mk q b)
  have hm : (∑ q ∈ S, primeSelectionDiscrepancy X q P δ ^ 2) ≤
      ∑ q ∈ S, ∑ b ∈ Finset.range q, (f q b)^2 := by
    refine Finset.sum_le_sum fun q hq => ?_
    have hq1 := (Finset.mem_Icc.mp hq).1
    unfold primeSelectionDiscrepancy
    rw [dite_eq_left hq1]
    obtain ⟨a, _, he⟩ := Finset.exists_mem_eq_sup' (coprimeResidues_nonempty hq1)
      (fun a => primeSelectionError X q a P δ)
    have ha : primeSelectionError X q a P δ = |f q (a % q)| := by
      unfold primeSelectionError
      rw [Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hp : Nat.Prime n
      · simp [P, v, hp, Nat.ModEq, eq_comm, mul_ite]
      · simp [P, v, primeLog, hp]
    rw [he, ha, sq_abs]
    exact Finset.single_le_sum (f := fun b => (f q b)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_range.mpr (Nat.mod_lt a hq1))
  dsimp only [U] at hvar
  rw [Finset.sum_sigma] at hvar
  have hsum := hm.trans (hvar.trans hv)
  have hs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ))
    (fun q => primeSelectionDiscrepancy X q P δ)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
    show S.card = Q by simp [S]] at hs
  have hsq := hs.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg Q))
  have he : (Q : ℝ) * (X * ((Q : ℝ) * L ^ 2)) = ((Q : ℝ) * Real.sqrt X * L)^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  rw [he] at hsq
  have ht := Real.le_sqrt_of_sq_le hsq
  rw [Real.sqrt_sq (by positivity)] at ht
  exact ht

private lemma threshold_achievable {θ : ℝ} (hθ : θ < 1 / 2) (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      ∃ P ⊆ (Finset.Ioc X (2 * X)).filter Nat.Prime,
        (∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ θ⌋₊, primeSelectionDiscrepancy X q P δ) ≤
          ((X : ℝ) / (Real.log X) ^ A) / 2 := by
  have hbound := (isLittleO_log_rpow_rpow_atTop ((A + 1 : ℕ) : ℝ)
    (sub_pos.mpr hθ)).bound (by norm_num : (0 : ℝ) < 1 / 4)
  have ht : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, ht.eventually hbound] with X hX hb
  intro δ h0 h1
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : 0 < (X : ℝ) := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog : Real.log ((2 * X : ℕ) : ℝ) ≤ 2 * Real.log X := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hX0.ne']
    linarith only [Real.log_le_log (by norm_num) hX2]
  let Q := ⌊(X : ℝ) ^ θ⌋₊
  obtain ⟨P, hp, herr⟩ := round_primes X Q (by omega) h0 h1
  refine ⟨P, hp, herr.trans ?_⟩
  change ‖Real.log (X : ℝ) ^ ((A + 1 : ℕ) : ℝ)‖ ≤
    (1 / 4 : ℝ) * ‖(X : ℝ) ^ ((1 : ℝ) / 2 - θ)‖ at hb
  rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)] at hb
  have hQ : (Q : ℝ) ≤ (X : ℝ) ^ θ := Nat.floor_le (by positivity)
  have hfact : (X : ℝ) ^ θ * Real.sqrt X * (X : ℝ) ^ ((1 : ℝ) / 2 - θ) = X := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX0, ← Real.rpow_add hX0,
      show θ + 1/2 + (1/2-θ) = 1 by ring, Real.rpow_one]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  apply (le_div_iff₀ (pow_pos hL A)).mpr
  calc
    _ ≤ (Q : ℝ) * Real.sqrt X * (2 * Real.log X) * 2 * Real.log X ^ A := by gcongr
    _ = 4 * (Q : ℝ) * Real.sqrt X * (Real.log X) ^ (A + 1) := by ring
    _ ≤ 4 * (X : ℝ) ^ θ * Real.sqrt X * ((1/4) * (X : ℝ) ^ ((1 : ℝ) / 2 - θ)) := by
      gcongr
    _ = (X : ℝ) ^ θ * Real.sqrt X * (X : ℝ) ^ ((1 : ℝ) / 2 - θ) := by ring
    _ = X := hfact

private lemma window_mass :
    ∀ᶠ X : ℕ in atTop, (X : ℝ) / 2 ≤ ∑ n ∈ Finset.Ioc X (2 * X), primeLog n := by
  obtain ⟨B, N, hN, hbv⟩ := unconditional_divisor_weighted_thetaAP_bv 0 1 0
  have ht : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsmall := (isLittleO_log_rpow_rpow_atTop (B : ℝ) (by norm_num : (0 : ℝ) < 1/2)).bound
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop N, ht.eventually hsmall,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 4] with X hX hb hL
  change (4 : ℝ) ≤ Real.log X at hL
  have hL0 : 0 < Real.log X := by linarith
  change ‖Real.log (X : ℝ) ^ (B : ℝ)‖ ≤ (1 : ℝ) * ‖(X : ℝ) ^ ((1 : ℝ)/2)‖ at hb
  rw [Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), one_mul] at hb
  have hq : ((1 : ℕ) : ℝ) ≤ Real.sqrt X / (Real.log X)^B := by
    rw [Nat.cast_one]
    exact (one_le_div (by positivity)).mpr hb
  obtain ⟨p, hp, _, hw⟩ := hbv hX
  have haux : ∀ Y, X ≤ Y → Y ≤ 3 * X → maxThetaAPDiscrepancy Y 1 ≤ (X : ℝ)/4 := by
    intro Y h h'
    have hbd := hw h h' le_rfl hq
    have hp1 : ¬ p ∣ 1 := by simpa using hp.ne_one
    simp only [Finset.Icc_self, Finset.filter_singleton, hp1, not_false_eq_true,
      ↓reduceIte, Finset.sum_singleton, pow_zero, one_mul, pow_one] at hbd
    exact hbd.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg X) (by norm_num) hL)
  have hs := abs_sum_Ioc_primeLog_shift_sub_main_le (X := X) (by omega) (q := 1) le_rfl
    0 1 (by simp)
  have he : (Finset.Ioc X (2 * X)).filter (fun n => n ≡ 1 [MOD 1]) =
      Finset.Ioc X (2 * X) := Finset.filter_true_of_mem (fun _ _ => Nat.modEq_one)
  rw [he] at hs
  simp only [Nat.add_zero, Nat.totient_one, Nat.cast_one, div_one] at hs
  linarith only [(abs_le.mp hs).1, haux X le_rfl (by omega), haux (2*X) (by omega) (by omega)]

private lemma cardinal_log_window {X : ℕ} (hX : 1 ≤ X) (P : Finset ℕ)
    (hp : P ⊆ (Finset.Ioc X (2 * X)).filter Nat.Prime) :
    P.card * Real.log X ≤ ∑ p ∈ P, primeLog p ∧
      (∑ p ∈ P, primeLog p) ≤ P.card * (Real.log X + 1) := by
  have h : ∀ p ∈ P, Real.log X ≤ primeLog p ∧ primeLog p ≤ Real.log X + 1 := by
    intro p hmem
    obtain ⟨hi, hpr⟩ := Finset.mem_filter.mp (hp hmem)
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hi
    have hX' : (0 : ℝ) < X := by exact_mod_cast hX
    rw [primeLog, ite_eq_left hpr]
    refine ⟨Real.log_le_log hX' (by exact_mod_cast h1.le), ?_⟩
    have hu := Real.log_le_log (by exact_mod_cast hpr.pos : (0 : ℝ) < p)
      (by exact_mod_cast h2 : (p : ℝ) ≤ ((2 * X : ℕ) : ℝ))
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hX'.ne'] at hu
    linarith only [hu, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  constructor
  · simpa using Finset.sum_le_sum (s := P) (fun p hp => (h p hp).1)
  · simpa only [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum (s := P) (fun p hp => (h p hp).2)

private lemma mass_error {X Q : ℕ} (hQ : 1 ≤ Q) {δ : ℝ} {P : Finset ℕ}
    (hP : P ⊆ (Finset.Ioc X (2 * X)).filter Nat.Prime) :
    |(∑ p ∈ P, primeLog p) - δ * (∑ p ∈ Finset.Ioc X (2 * X), primeLog p)| ≤
      ∑ q ∈ Finset.Icc 1 Q, primeSelectionDiscrepancy X q P δ := by
  have hne : ∀ q ∈ Finset.Icc 1 Q, 0 ≤ primeSelectionDiscrepancy X q P δ := by
    intro q hq
    unfold primeSelectionDiscrepancy
    rw [dite_eq_left (Finset.mem_Icc.mp hq).1]
    obtain ⟨a, _, he⟩ := Finset.exists_mem_eq_sup' (coprimeResidues_nonempty (Finset.mem_Icc.mp hq).1)
      (fun a => primeSelectionError X q a P δ)
    rw [he]
    exact abs_nonneg _
  refine le_trans ?_ (Finset.single_le_sum hne (Finset.mem_Icc.mpr ⟨le_rfl, hQ⟩))
  unfold primeSelectionDiscrepancy
  rw [dite_eq_left (le_refl 1)]
  have h1 : 1 ∈ coprimeResidues 1 := by simp [coprimeResidues]
  refine le_trans ?_ (Finset.le_sup' (f := fun a => primeSelectionError X 1 a P δ) h1)
  have he : (Finset.Ioc X (2 * X)).filter (fun n => n ≡ 1 [MOD 1]) =
      Finset.Ioc X (2 * X) := Finset.filter_true_of_mem (fun _ _ => Nat.modEq_one)
  have hsub : P ⊆ Finset.Ioc X (2 * X) := hP.trans (Finset.filter_subset _ _)
  have ht : (Finset.Ioc X (2 * X)).filter (fun n => n ∈ P) = P := by
    ext n; simp only [Finset.mem_filter]; exact and_iff_right_of_imp (fun h => hsub h)
  unfold primeSelectionError
  rw [he]
  simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_filter, ht, le_refl]

/-- Every prescribed fraction can be attained up to an error in ordinary
relative cardinality tending to zero, with half the discrepancy budget. -/
theorem attainable_prime_selection {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2)
    {A : ℕ} (hA : 1 ≤ A) :
    ∀ᶠ X : ℕ in atTop, ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      let S := (Finset.Ioc X (2 * X)).filter Nat.Prime
      ∃ P ⊆ S, S.Nonempty ∧
        |(P.card : ℝ) - δ * S.card| ≤ 3 * S.card / Real.log X ∧
        (∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ θ⌋₊, primeSelectionDiscrepancy X q P δ) ≤
          ((X : ℝ) / (Real.log X) ^ A) / 2 := by
  have ht : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    threshold_achievable hθ A, window_mass] with X hX hL hwork hmass
  intro δ h0 h1
  let S := (Finset.Ioc X (2 * X)).filter Nat.Prime
  let L := Real.log (X : ℝ)
  change 1 ≤ L at hL
  have hL0 : 0 < L := by linarith
  obtain ⟨P, hp, he⟩ := hwork δ h0 h1
  have hX1 : 1 ≤ X := by omega
  have hX0 : 0 < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hall : (∑ p ∈ S, primeLog p) = ∑ n ∈ Finset.Ioc X (2 * X), primeLog n := by
    exact Finset.sum_subset (Finset.filter_subset _ _) (fun p h hn => by
      have hp' : ¬ Nat.Prime p := fun z => hn (Finset.mem_filter.mpr ⟨h, z⟩)
      simp [primeLog, hp'])
  rw [← hall] at hmass
  have hs : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hmass
    linarith only [hmass, hX0]
  refine ⟨P, hp, hs, ?_, he⟩
  have hQ : 1 ≤ ⌊(X : ℝ) ^ θ⌋₊ :=
    Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow (by exact_mod_cast hX1) hθ0)
  have hm := (mass_error (δ := δ) hQ hp).trans he
  rw [← hall] at hm
  obtain ⟨hSlo, hShi⟩ := cardinal_log_window hX1 S (Finset.Subset.refl _)
  obtain ⟨hPlo, hPhi⟩ := cardinal_log_window hX1 P hp
  have hc : (P.card : ℝ) ≤ S.card := Nat.cast_le.mpr (Finset.card_le_card hp)
  have hcost : ((X : ℝ) / L ^ A) / 2 ≤ 2 * S.card := by
    have hl : L ≤ L ^ A := by
      have := pow_le_pow_right₀ hL hA
      simpa only [pow_one] using this
    calc
      _ ≤ ((X : ℝ) / L) / 2 := by gcongr
      _ = ((X : ℝ) / 2) / L := by ring
      _ ≤ 2 * S.card := by
        rw [div_le_iff₀ hL0]
        refine hmass.trans (hShi.trans ?_)
        change (S.card : ℝ) * (L + 1) ≤ _
        nlinarith only [mul_nonneg (Nat.cast_nonneg S.card) (sub_nonneg.mpr hL)]
  have hdev := abs_le.mp (hm.trans hcost)
  change |(P.card : ℝ) - δ * S.card| ≤ 3 * S.card / L
  rw [le_div_iff₀ hL0, ← abs_of_pos hL0, ← abs_mul, abs_le]
  dsimp [L] at *
  constructor
  · linarith only [hdev.1, hPhi, hc, mul_le_mul_of_nonneg_left hSlo h0]
  · linarith only [hdev.2, hPlo, mul_le_mul_of_nonneg_left hShi h0,
      mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg S.card)]


/-- The discrepancy of any selection meeting the spacing restriction exceeds
that of a genuine target-density selection by a quantified margin. A further
arbitrary deletion can be charged to the right side instead. The reference
selection is chosen before the competing sets and deletions. -/
theorem primeSelectionSeparation240_of_certificate (hCert : Witness49Certificate)
    {θ γ : ℝ} (hθ0 : 1 / 4 ≤ θ) (hθ : θ < 1 / 2)
    (hγ0 : 1 / 2 ≤ γ) (hγ : γ ≤ 1) (hm : 6247 / 12500 ≤ θ * γ) :
    ∀ᶠ X : ℕ in atTop, ∀ δ : ℝ, γ ≤ δ → δ ≤ 1 →
      let S := (Finset.Ioc X (2 * X)).filter Nat.Prime
      let bias := fun P : Finset ℕ =>
        ∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ θ⌋₊, primeSelectionDiscrepancy X q P δ
      let margin := ((X : ℝ) / (Real.log X) ^ selectionLoss 49) / 2
      ∃ R ⊆ S, S.Nonempty ∧ |(R.card : ℝ) - δ * S.card| ≤ 3 * S.card / Real.log X ∧
        bias R ≤ margin ∧
        ∀ P D : Finset ℕ,
          (∀ p ∈ P \ D, ∀ p' ∈ P \ D, X < p → p < p' → p' ≤ 2 * X →
            Nat.Prime p → Nat.Prime p' → 240 < p' - p) →
          bias R + margin < bias P + Real.log ((2 * X : ℕ) : ℝ) *
            Real.sqrt (D.card * (3 * (X : ℝ) * (1 + Real.log X) ^ 4)) := by
  obtain ⟨N, hw⟩ := primePairCover240_of_certificate hCert hθ0 hθ.le hγ0 hγ hm
  have hA : 1 ≤ selectionLoss 49 := Nat.succ_pos _
  have ht := attainable_prime_selection (by linarith only [hθ0] : 0 ≤ θ) hθ hA
  filter_upwards [eventually_ge_atTop N, ht] with X hX hx
  intro δ hd hd'
  obtain ⟨R, hR, hs, hc, he⟩ := hx δ (by linarith only [hγ0, hd]) hd'
  refine ⟨R, hR, hs, hc, he, ?_⟩
  intro P D hn
  exact lt_of_le_of_lt ((add_le_add_left he _).trans_eq (add_halves _))
    (hw X hX P D δ hd hd' hn)

end TruthMines.UnconditionalPrimeGaps
