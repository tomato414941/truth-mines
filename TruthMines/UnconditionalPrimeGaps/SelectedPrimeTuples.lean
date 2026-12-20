import TruthMines.UnconditionalPrimeGaps.ProbedOrdinarySieve

/-!
# Selected primes in admissible tuples

Each site may retain a different set of primes. Its distribution is tested
against the actual primes in the same interval. The loss from the two ends
of the interval is included before applying the divisor moment estimate.
-/

set_option autoImplicit false

open scoped BigOperators
open Classical Filter

namespace TruthMines.UnconditionalPrimeGaps

/-- Difference in a residue class between the log-weight of selected
primes and the specified fraction of the log-weight of all primes. -/
noncomputable def primeSelectionError (X q a : ℕ) (P : Finset ℕ) (δ : ℝ) : ℝ :=
  |∑ p ∈ (Finset.Ioc X (2 * X)).filter (fun p => p ≡ a [MOD q]),
    ((if p ∈ P then (1 : ℝ) else 0) - δ) * primeLog p|

/-- Maximum over the reduced residue classes. -/
noncomputable def primeSelectionDiscrepancy (X q : ℕ) (P : Finset ℕ) (δ : ℝ) : ℝ :=
  if hq : 1 ≤ q then
    (coprimeResidues q).sup' (coprimeResidues_nonempty hq)
      (fun a => primeSelectionError X q a P δ)
  else 0

private lemma selection_error_le {X q : ℕ} {P : Finset ℕ} {δ : ℝ}
    (hq : 1 ≤ q) {a : ℕ} (ha : Nat.Coprime a q) :
    primeSelectionError X q a P δ ≤ primeSelectionDiscrepancy X q P δ := by
  obtain ⟨r, hr, he⟩ := exists_coprime_representative hq ha
  have hs : (Finset.Ioc X (2 * X)).filter (fun p => p ≡ a [MOD q]) =
      (Finset.Ioc X (2 * X)).filter (fun p => p ≡ r [MOD q]) := by
    exact Finset.filter_congr fun _ _ => ⟨fun hp => hp.trans he, fun hp => hp.trans he.symm⟩
  unfold primeSelectionError primeSelectionDiscrepancy
  rw [hs, dite_eq_left hq]
  exact Finset.le_sup' (f := fun b => primeSelectionError X q b P δ) hr

private lemma selection_nonneg (X q : ℕ) (P : Finset ℕ) (δ : ℝ) :
    0 ≤ primeSelectionDiscrepancy X q P δ := by
  by_cases hq : 1 ≤ q
  · exact le_trans (abs_nonneg _) (selection_error_le hq (Nat.coprime_one_left q))
  · simp [primeSelectionDiscrepancy, hq]

private lemma mul_selection_le {X q : ℕ} (hq : 1 ≤ q) (hqX : q ≤ X)
    (P : Finset ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    (q : ℝ) * primeSelectionDiscrepancy X q P δ ≤
      (2 * Real.log ((2 * X : ℕ) : ℝ) + 1) * ((2 * X : ℕ) : ℝ) * (q.divisors.card : ℝ) := by
  unfold primeSelectionDiscrepancy
  rw [dite_eq_left hq]
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' (coprimeResidues_nonempty hq)
    (fun b => primeSelectionError X q b P δ)
  rw [ha]
  have hu : primeSelectionError X q a P δ ≤ thetaAP (2 * X) q a := by
    unfold primeSelectionError thetaAP
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b := ∑ p ∈ (Finset.Ioc X (2 * X)).filter (fun p => p ≡ a [MOD q]),
      primeLog p) (Finset.sum_le_sum ?_) ?_
    · intro p _
      rw [abs_mul, abs_of_nonneg (primeLog_nonneg _)]
      apply mul_le_of_le_one_left (primeLog_nonneg _)
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    · apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => primeLog_nonneg p)
      intro p hp
      obtain ⟨hi, he⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2⟩, he⟩
  exact (mul_le_mul_of_nonneg_left (hu.trans (le_add_of_nonneg_right (by positivity)))
    (Nat.cast_nonneg q)).trans (mul_thetaAP_add_main_le hq (by omega : q ≤ 2 * X) a)

private noncomputable def maskWeight (X : ℕ) (P : Finset ℕ) (δ : ℝ) (t : ℕ) : ℝ :=
  if t ≤ 2 * X ∧ t ∈ P then 1 / δ else 0

private lemma maskWeight_shift {X h q : ℕ} (a : ℕ)
    (P : Finset ℕ) (δ : ℝ) :
    (∑ n ∈ (Finset.Ioc X (2 * X)).filter (fun n => n ≡ a [MOD q]),
      maskWeight X P δ (n + h) * primeLog (n + h)) =
    ∑ t ∈ (Finset.Ioc (X + h) (2 * X)).filter (fun t => t ≡ a + h [MOD q]),
      ((if t ∈ P then (1 : ℝ) else 0) * primeLog t) / δ := by
  let S := (Finset.Ioc X (2 * X)).filter (fun n => n ≡ a [MOD q])
  have hs : (∑ n ∈ S, maskWeight X P δ (n + h) * primeLog (n + h)) =
      ∑ n ∈ S.filter (fun n => n + h ≤ 2 * X), maskWeight X P δ (n + h) * primeLog (n + h) := by
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    by_cases ht : n + h ≤ 2 * X
    · simp [ht]
    · simp [maskWeight, ht]
  rw [hs]
  refine Finset.sum_bij (fun n _ => n + h) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn, ht⟩ := Finset.mem_filter.mp hn
    obtain ⟨hi, ha⟩ := Finset.mem_filter.mp hn
    have := (Finset.mem_Ioc.mp hi).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, ht⟩, ha.add_right h⟩
  · intro n _ m _ he
    exact Nat.add_right_cancel he
  · intro t ht
    obtain ⟨hi, ha⟩ := Finset.mem_filter.mp ht
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hi
    refine ⟨t - h, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩, by omega⟩
    have he : (t - h) + h ≡ a + h [MOD q] := by rwa [Nat.sub_add_cancel (by omega)]
    exact he.add_right_cancel' h
  · intro n hn
    have ht := (Finset.mem_filter.mp hn).2
    unfold maskWeight
    by_cases hp : n + h ∈ P <;> simp [hp, ht]
    ring

private lemma maskWeight_AP {X h q : ℕ} (hX : 1 ≤ X) (hh : h ≤ X)
    (hhL : (h : ℝ) ≤ Real.log (X : ℝ)) (hL : 1 ≤ Real.log (X : ℝ))
    (hq : 1 ≤ q) (a : ℕ) (ha : Nat.Coprime (a + h) q)
    (P : Finset ℕ) {δ : ℝ} (hδ : 1 / 2 ≤ δ) :
    |(∑ n ∈ (Finset.Ioc X (2 * X)).filter (fun n => n ≡ a [MOD q]),
        maskWeight X P δ (n + h) * primeLog (n + h)) - (X : ℝ) / (q.totient : ℝ)| ≤
      2 * (primeSelectionDiscrepancy X q P δ + 2 * Real.log (X : ℝ) ^ 2) +
        maxThetaAPDiscrepancy (2 * X) q + maxThetaAPDiscrepancy X q := by
  let L := Real.log (X : ℝ)
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hd0 : 0 < δ := by linarith only [hδ]
  let S := (Finset.Ioc X (2 * X)).filter (fun n => n ≡ a + h [MOD q])
  let T := (Finset.Ioc X (X + h)).filter (fun n => n ≡ a + h [MOD q])
  let f := fun t => (if t ∈ P then (1 : ℝ) else 0) * primeLog t
  have hsub : T ⊆ S := by
    intro t ht
    obtain ⟨hi, he⟩ := Finset.mem_filter.mp ht
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1, by omega⟩, he⟩
  have heq : (Finset.Ioc (X + h) (2 * X)).filter (fun n => n ≡ a + h [MOD q]) = S \ T := by
    ext t
    simp only [S, T, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc]
    by_cases ht : t ≡ a + h [MOD q] <;> simp [ht]
    omega
  have hb : |∑ t ∈ T, f t| ≤ 2 * L ^ 2 := by
    have hf0 : ∀ t, 0 ≤ f t := by
      intro t
      dsimp [f]
      split_ifs <;> simp [primeLog_nonneg]
    rw [abs_of_nonneg (Finset.sum_nonneg (fun t _ => hf0 t))]
    have hlog : Real.log ((2 * X : ℕ) : ℝ) ≤ 2 * L := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity)]
      have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      dsimp [L]
      linarith only [hL, h2]
    have hc : T.card ≤ h := by
      have h1 := Finset.card_le_card (show T ⊆ Finset.Ioc X (X + h) from Finset.filter_subset _ _)
      simpa using h1
    calc (∑ t ∈ T, f t)
        ≤ ∑ _t ∈ T, 2 * L := by
            apply Finset.sum_le_sum
            intro t ht
            have ht' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hsub ht)).1).2
            dsimp [f]
            split_ifs
            · rw [one_mul]
              exact (primeLog_le_log ht' (by omega)).trans hlog
            · rw [zero_mul]; positivity
      _ = (T.card : ℝ) * (2 * L) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ L * (2 * L) := mul_le_mul_of_nonneg_right
            (le_trans (by exact_mod_cast hc : (T.card : ℝ) ≤ h) hhL) (by positivity)
      _ = 2 * L ^ 2 := by ring
  have hD : |(∑ t ∈ S, f t) - δ * (∑ t ∈ S, primeLog t)| ≤
      primeSelectionDiscrepancy X q P δ := by
    have he := selection_error_le (X := X) (P := P) (δ := δ) hq ha
    unfold primeSelectionError at he
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at he
    exact he
  have hfull : |(∑ t ∈ S, primeLog t) - (X : ℝ) / (q.totient : ℝ)| ≤
      maxThetaAPDiscrepancy (2 * X) q + maxThetaAPDiscrepancy X q := by
    simpa [S] using abs_sum_Ioc_primeLog_shift_sub_main_le hX hq 0 (a + h) (by simpa using ha)
  rw [maskWeight_shift, heq, ← Finset.sum_div, Finset.sum_sdiff_eq_sub hsub, add_assoc]
  refine (abs_sub_le _ (∑ t ∈ S, primeLog t) _).trans (add_le_add ?_ hfull)
  have he : ((∑ t ∈ S, f t) - (∑ t ∈ T, f t)) / δ - (∑ t ∈ S, primeLog t) =
      (((∑ t ∈ S, f t) - δ * (∑ t ∈ S, primeLog t)) - (∑ t ∈ T, f t)) / δ := by
    field_simp
    ring
  change |((∑ t ∈ S, f t) - (∑ t ∈ T, f t)) / δ - (∑ t ∈ S, primeLog t)| ≤ _
  rw [he, abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
  refine (abs_sub _ _).trans ((add_le_add hD hb).trans ?_)
  have hnn := add_nonneg (selection_nonneg X q P δ) (by positivity : 0 ≤ 2 * L ^ 2)
  change _ ≤ 2 * (primeSelectionDiscrepancy X q P δ + 2 * L ^ 2) * δ
  nlinarith only [mul_nonneg hnn (sub_nonneg.mpr hδ)]

private lemma weighted_selection {X Q p : ℕ} {θ δ : ℝ} (A r : ℕ) (P : Finset ℕ)
    (hX : 1 ≤ X) (hL : 20 ≤ Real.log (X : ℝ)) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hQ : 1 ≤ Q) (hQs : (Q : ℝ) ≤ Real.sqrt (X : ℝ))
    (hQθ : (Q : ℝ) ≤ (X : ℝ) ^ θ)
    (hQB : (Q : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ (divisorLoss A r + 3))
    (hsmall : (∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ θ⌋₊, primeSelectionDiscrepancy X q P δ) ≤
      (X : ℝ) / (Real.log (X : ℝ)) ^ (divisorLoss A r + 1)) :
    (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => ¬ (p ∣ q)),
      (q.divisors.card : ℝ) ^ r *
        (primeSelectionDiscrepancy X q P δ + 2 * Real.log (X : ℝ) ^ 2)) ≤
      (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  let L := Real.log (X : ℝ)
  let s := divisorLoss A r
  have hL1 : 1 ≤ L := by change 20 ≤ L at hL; linarith
  have hL0 : 0 < L := by linarith
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hQX : Q ≤ X := by
    exact_mod_cast (hQB.trans (div_le_self hX0.le (one_le_pow₀ hL1)))
  have hcost : (Q : ℝ) * (2 * L ^ 2) ≤ 2 * ((X : ℝ) / L ^ (s + 1)) := by
    refine (mul_le_mul_of_nonneg_right hQB (by positivity : 0 ≤ 2 * L ^ 2)).trans ?_
    change (X : ℝ) / L ^ (s + 3) * (2 * L ^ 2) ≤ _
    rw [show L ^ (s + 3) = L ^ (s + 1) * L ^ 2 by rw [← pow_add]]
    apply le_of_eq
    field_simp
  have hscale : 3 * ((X : ℝ) / L ^ (s + 1)) ≤ (X : ℝ) / L ^ s := by
    calc 3 * ((X : ℝ) / L ^ (s + 1))
        ≤ L * ((X : ℝ) / L ^ (s + 1)) :=
          mul_le_mul_of_nonneg_right (by change 20 ≤ L at hL; linarith) (by positivity)
      _ = (X : ℝ) / L ^ s := by rw [pow_succ]; field_simp
  refine weighted_discrepancy_of_sum_le (Y := 3 * X) A r hX0 hL (by omega) le_rfl hQ hQs
    (fun q => primeSelectionDiscrepancy X q P δ + 2 * L ^ 2)
    (fun q => add_nonneg (selection_nonneg _ _ _ _) (by positivity)) ?_ ?_
  · intro q hq hqQ
    have ht : (1 : ℝ) ≤ (q.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega : q ≠ 0)⟩
    have hcost' : (q : ℝ) * (2 * L ^ 2) ≤ (X : ℝ) :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hqQ) (by positivity : 0 ≤ 2 * L ^ 2)).trans
        (hcost.trans ((show 2 * ((X : ℝ) / L ^ (s + 1)) ≤ 3 * ((X : ℝ) / L ^ (s + 1))
          from mul_le_mul_of_nonneg_right (by norm_num) (by positivity)).trans
          (hscale.trans (div_le_self hX0.le (one_le_pow₀ hL1)))))
    have hlg : Real.log ((2 * X : ℕ) : ℝ) ≤ Real.log ((3 * X : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 2 * X ≤ 3 * X))
    have hlg0 : 0 ≤ Real.log ((3 * X : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 3 * X))
    rw [mul_add]
    refine (add_le_add (mul_selection_le hq (hqQ.trans hQX) P hδ hδ') hcost').trans ?_
    let b := 2 * Real.log ((3 * X : ℕ) : ℝ) + 1
    have hb : 1 ≤ b := by dsimp [b]; linarith
    have hbd : 1 ≤ b * (q.divisors.card : ℝ) := one_le_mul_of_one_le_of_one_le hb ht
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show 2 * Real.log ((2 * X : ℕ) : ℝ) + 1 ≤ b
        by dsimp [b]; linarith) (Nat.cast_nonneg (2 * X))) (Nat.cast_nonneg q.divisors.card)
    refine (add_le_add hmul (le_mul_of_one_le_right hX0.le hbd)).trans ?_
    change b * _ * _ + _ ≤ b * _ * _
    push_cast
    exact le_of_eq (by ring)
  · let S := (Finset.Icc 1 Q).filter (fun q => ¬ (p ∣ q))
    have hs : S ⊆ Finset.Icc 1 ⌊(X : ℝ) ^ θ⌋₊ :=
      (Finset.filter_subset _ _).trans (Finset.Icc_subset_Icc le_rfl (Nat.le_floor hQθ))
    have hc : S.card ≤ Q := by
      simpa using Finset.card_le_card (show S ⊆ Finset.Icc 1 Q from Finset.filter_subset _ _)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have ht := (Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun q _ _ => selection_nonneg X q P δ)).trans hsmall
    have hu := (mul_le_mul_of_nonneg_right (by exact_mod_cast hc : (S.card : ℝ) ≤ Q)
      (by positivity : 0 ≤ 2 * L ^ 2)).trans hcost
    refine (add_le_add ht hu).trans ?_
    change (X : ℝ) / L ^ (s + 1) + 2 * ((X : ℝ) / L ^ (s + 1)) ≤ (X : ℝ) / L ^ s
    linarith only [hscale]

/-- The exponent is fixed independently of the tuple, interval and selections. -/
def selectionLoss (K : ℕ) : ℕ :=
  divisorLoss (3 * (K - 1) + 11) (2 * (K - 1)) + 1

/-- Simultaneous selection theorem in dyadic intervals. The sets and
densities can vary with the interval, independently at each shift. All
other positions within a prescribed radius M must be nonprime. -/
def SelectedPrimeTuples (K : ℕ) (θ γ : ℝ) : Prop :=
  ∀ H : Finset ℕ, H.card = K → IsAdmissibleTuple H → ∀ M : ℕ,
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ (P : ℕ → Finset ℕ) (δ : ℕ → ℝ),
      (∀ h ∈ H, γ ≤ δ h ∧ δ h ≤ 1) →
      (∀ h ∈ H,
        (∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ θ⌋₊, primeSelectionDiscrepancy X q (P h) (δ h)) ≤
          (X : ℝ) / (Real.log (X : ℝ)) ^ selectionLoss K) →
      ∃ n ∈ Finset.Ioc X (2 * X),
        (∀ t : ℕ, n ≤ t + M → t ≤ n + M → Nat.Prime t → ∃ h ∈ H, t = n + h) ∧
        2 ≤ (H.filter (fun h => n + h ≤ 2 * X ∧ n + h ∈ P h ∧ Nat.Prime (n + h))).card

private lemma selection_range {θ : ℝ} {X Q b d B : ℕ} (hθ : θ ≤ 1 / 2)
    (hX : 1 ≤ X) (hu : 1 ≤ Real.log (X : ℝ)) (hb : b ≤ B) (hd : d ≤ B)
    (hQ : (Q : ℝ) ≤ Real.exp (2 * θ * Real.log (X : ℝ) / 2) / (Real.log (X : ℝ)) ^ B) :
    (Q : ℝ) ≤ (X : ℝ) ^ θ ∧ (Q : ℝ) ≤ Real.sqrt (X : ℝ) ∧
    (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ b ∧
    (Q : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ d := by
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hu0 : 0 < Real.log (X : ℝ) := by linarith
  have h1 : Real.exp (2 * θ * Real.log (X : ℝ) / 2) = (X : ℝ) ^ θ := by
    rw [Real.rpow_def_of_pos hX0]
    congr 1
    ring
  have h2 : (X : ℝ) ^ θ ≤ Real.sqrt (X : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hX1 hθ
  have h3 : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    simpa using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 : ℝ) / 2 ≤ 1)
  rw [h1] at hQ
  have h4 := hQ.trans (div_le_self (by positivity) (one_le_pow₀ hu))
  exact ⟨h4, h4.trans h2,
    hQ.trans (div_le_div₀ (by positivity) h2 (by positivity) (pow_le_pow_right₀ hu hb)),
    hQ.trans (div_le_div₀ (by positivity) (h2.trans h3) (by positivity) (pow_le_pow_right₀ hu hd))⟩

/-- Remove the divisor weights by Cauchy–Schwarz and center the input at
the actual primes using the unconditional wheel-excised theorem. -/
theorem selectedPrimeTuples_of_window {K : ℕ} {θ γ : ℝ}
    (hθ : θ ≤ 1 / 2) (hγ : 1 / 2 ≤ γ)
    (hw : PrimeWindowPrinciple K (2 * θ) (1 / γ)) :
    SelectedPrimeTuples K θ γ := by
  intro H hc ha M
  let r := 2 * (K - 1)
  let A := 3 * (K - 1) + 10
  obtain ⟨w, hw'⟩ := hw H hc ha M
  obtain ⟨b, X₁, hX₁, hb⟩ := unconditional_divisor_weighted_thetaAP_bv w (A + 1) r
  let B := max b (divisorLoss (A + 1) r + 3)
  obtain ⟨X₂, hX₂⟩ := hw' B
  let m : ℕ := ∑ h ∈ H, h
  let X₃ := ⌈Real.exp (20 + (m : ℝ))⌉₊
  refine ⟨max X₁ (max X₂ X₃), ?_⟩
  intro X hX P δ hd hs
  have hX1 : 1 ≤ X := by omega
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX1
  let L := Real.log (X : ℝ)
  have hL : 20 + (m : ℝ) ≤ L := by
    have he : Real.exp (20 + (m : ℝ)) ≤ (X : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega : X₃ ≤ X))
    exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) he)
  have hL20 : 20 ≤ L := (le_add_of_nonneg_right (Nat.cast_nonneg m)).trans hL
  have hL1 : 1 ≤ L := by linarith only [hL20]
  have hL0 : 0 < L := by linarith only [hL20]
  have hγ0 : 0 < γ := by linarith only [hγ]
  obtain ⟨p, hp, hwp, hbv⟩ := hb (X := X) (by omega)
  let z := fun h t => if h ∈ H then maskWeight X (P h) (δ h) t else 0
  let D := fun h q => primeSelectionDiscrepancy X q (P h) (δ h) + 2 * L ^ 2
  let E := fun h q => 2 * D h q + maxThetaAPDiscrepancy (2 * X) q + maxThetaAPDiscrepancy X q
  have hz : ∀ h t, 0 ≤ z h t ∧ z h t ≤ 1 / γ := by
    intro h t
    dsimp [z, maskWeight]
    split_ifs with hh ht
    · have hpos := hγ0.trans_le (hd h hh).1
      exact ⟨by positivity, one_div_le_one_div_of_le hγ0 (hd h hh).1⟩
    all_goals exact ⟨le_rfl, by positivity⟩
  have hE : ∀ h q, 0 ≤ E h q := fun h q =>
    add_nonneg (add_nonneg (mul_nonneg (by norm_num)
      (add_nonneg (selection_nonneg _ _ _ _) (by positivity)))
      (maxThetaAPDiscrepancy_nonneg _ _)) (maxThetaAPDiscrepancy_nonneg _ _)
  have hmain := hX₂ X (by omega) p hp hwp z E hz hE
  have hmarked : ∃ n ∈ Finset.Ioc X (2 * X),
      (∀ t : ℕ, n ≤ t + M → t ≤ n + M → Nat.Prime t → ∃ h ∈ H, t = n + h) ∧
      2 ≤ (H.filter (fun h => Nat.Prime (n + h) ∧ 0 < z h (n + h))).card := by
    apply hmain
    · intro h hh q hq a hcop
      have hm : h ≤ m := Finset.single_le_sum (fun i _ => Nat.zero_le i) hh
      have hhL : (h : ℝ) ≤ L :=
        (by exact_mod_cast hm : (h : ℝ) ≤ m).trans (by linarith only [hL])
      have hhX : h ≤ X := by
        have : (h : ℝ) ≤ X := hhL.trans (Real.log_le_self hX0.le)
        exact_mod_cast this
      simp only [markedPrimeLog, z, hh, ↓reduceIte]
      exact maskWeight_AP hX1 hhX hhL hL1 hq a hcop (P h) (hγ.trans (hd h hh).1)
    · intro h hh Q hQ hbound
      obtain ⟨hQθ, hQs, hQb, hQd⟩ := selection_range hθ hX1 hL1
        (le_max_left b (divisorLoss (A + 1) r + 3)) (le_max_right _ _) hbound
      have hD := weighted_selection (p := p) (A + 1) r (P h) hX1 hL20
        (hγ0.le.trans (hd h hh).1) (hd h hh).2 hQ hQs hQθ hQd (hs h hh)
      have h1 := hbv (Y := X) le_rfl (by omega) hQ hQb
      have h2 := hbv (Y := 2 * X) (by omega) (by omega) hQ hQb
      let U := (Finset.Icc 1 Q).filter (fun q => ¬ (p ∣ q))
      let τ := fun q : ℕ => (q.divisors.card : ℝ) ^ r
      change (∑ q ∈ U, τ q * E h q) ≤ 2 * ((X : ℝ) / L ^ A)
      have heq : (∑ q ∈ U, τ q * E h q) =
          2 * (∑ q ∈ U, τ q * D h q) +
          (∑ q ∈ U, τ q * maxThetaAPDiscrepancy (2 * X) q) +
          (∑ q ∈ U, τ q * maxThetaAPDiscrepancy X q) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun q _ => by dsimp [E]; ring
      rw [heq]
      refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hD (by norm_num : (0 : ℝ) ≤ 2))
        h2) h1).trans ?_
      change 2 * ((X : ℝ) / L ^ (A + 1)) + (X : ℝ) / L ^ (A + 1) +
        (X : ℝ) / L ^ (A + 1) ≤ 2 * ((X : ℝ) / L ^ A)
      have he : L * ((X : ℝ) / L ^ (A + 1)) = (X : ℝ) / L ^ A := by
        rw [pow_succ]; field_simp
      have hle := mul_le_mul_of_nonneg_right hL20 (by positivity : 0 ≤ (X : ℝ) / L ^ (A + 1))
      linarith only [he, hle, (by positivity : 0 ≤ (X : ℝ) / L ^ (A + 1))]
  obtain ⟨n, hn, hi, hn'⟩ := hmarked
  refine ⟨n, hn, hi, hn'.trans (Finset.card_le_card ?_)⟩
  intro h hh
  obtain ⟨hm, hpr, hpos⟩ := Finset.mem_filter.mp hh
  simp only [z, hm, ↓reduceIte, maskWeight] at hpos
  split_ifs at hpos with ht
  · exact Finset.mem_filter.mpr ⟨hm, ht.1, ht.2, hpr⟩
  · exact (lt_irrefl _ hpos).elim

/-- The unthinned interval is an exact instance. -/
theorem isolated_of_selectedPrimeTuples {K : ℕ} {θ γ : ℝ} (hγ : γ ≤ 1)
    (hs : SelectedPrimeTuples K θ γ) :
    ∀ H : Finset ℕ, H.card = K → IsAdmissibleTuple H → ∀ M : ℕ,
      ∃ᶠ n in atTop, (∀ t : ℕ, n ≤ t + M → t ≤ n + M → Nat.Prime t → ∃ h ∈ H, t = n + h) ∧
        2 ≤ (H.filter (fun h => Nat.Prime (n + h))).card := by
  intro H hc ha M
  obtain ⟨X₀, hw⟩ := hs H hc ha M
  rw [Filter.frequently_atTop]
  intro N
  let X := max 1 (max N X₀)
  have hX : 1 ≤ X := by omega
  let P := Finset.Ioc X (2 * X)
  have heq : ∀ q, primeSelectionDiscrepancy X q P 1 = 0 := by
    intro q
    have he : ∀ a, primeSelectionError X q a P 1 = 0 := by
      intro a
      unfold primeSelectionError
      rw [Finset.sum_eq_zero (fun t ht => by
        have hm : t ∈ P := (Finset.mem_filter.mp ht).1
        simp [hm]), abs_zero]
    unfold primeSelectionDiscrepancy
    split_ifs with hq
    · obtain ⟨a, _, h⟩ := Finset.exists_mem_eq_sup' (coprimeResidues_nonempty hq)
        (fun a => primeSelectionError X q a P 1)
      exact h.trans (he a)
    · rfl
  have hL := Real.log_nonneg (by exact_mod_cast hX : 1 ≤ (X : ℝ))
  obtain ⟨n, hn, hi, hcard⟩ := hw X (by omega) (fun _ => P) (fun _ => 1)
    (fun _ _ => ⟨hγ, le_rfl⟩) (fun _ _ => by simp only [heq, Finset.sum_const_zero]; positivity)
  have hlt := (Finset.mem_Ioc.mp hn).1
  refine ⟨n, by omega, hi, hcard.trans (Finset.card_le_card ?_)⟩
  intro h hh
  obtain ⟨hm, _, _, hp⟩ := Finset.mem_filter.mp hh
  exact Finset.mem_filter.mpr ⟨hm, hp⟩

/-- Forget the exclusion neighborhood to recover ordinary DHL. -/
theorem dhl_of_selectedPrimeTuples {K : ℕ} {θ γ : ℝ} (hγ : γ ≤ 1)
    (hs : SelectedPrimeTuples K θ γ) : DHL K 2 := by
  intro H hc ha
  exact (isolated_of_selectedPrimeTuples hγ hs H hc ha 0).mono (fun _ h => h.2)

/-- The same subset at every site, using the concrete admissible tuple. -/
theorem selected_pair_of_tuple {θ γ : ℝ} (hs : SelectedPrimeTuples 49 θ γ) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ (P : Finset ℕ) (δ : ℝ), γ ≤ δ → δ ≤ 1 →
      (∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ θ⌋₊, primeSelectionDiscrepancy X q P δ) ≤
        (X : ℝ) / (Real.log (X : ℝ)) ^ selectionLoss 49 →
      ∃ p ∈ P, ∃ p' ∈ P, X < p ∧ p < p' ∧ p' ≤ 2 * X ∧
        Nat.Prime p ∧ Nat.Prime p' ∧ p' - p ≤ 240 := by
  obtain ⟨X₀, hw⟩ := hs narrowTuple49 card_narrowTuple49 isAdmissibleTuple_narrowTuple49 0
  refine ⟨X₀, ?_⟩
  intro X hX P δ hδ hδ' hD
  obtain ⟨n, hn, _, hcard⟩ := hw X hX (fun _ => P) (fun _ => δ)
    (fun _ _ => ⟨hδ, hδ'⟩) (fun _ _ => hD)
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  obtain ⟨hA, hXa, haP, hpa⟩ := Finset.mem_filter.mp ha
  obtain ⟨hB, hXb, hbP, hpb⟩ := Finset.mem_filter.mp hb
  have h1 := (bounds_narrowTuple49 a hA).2
  have h2 := (bounds_narrowTuple49 b hB).2
  have h3 := (Finset.mem_Ioc.mp hn).1
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨n + a, haP, n + b, hbP, by omega, by omega, hXb, hpa, hpb, by omega⟩
  · exact ⟨n + b, hbP, n + a, haP, by omega, by omega, hXa, hpb, hpa, by omega⟩

end TruthMines.UnconditionalPrimeGaps
