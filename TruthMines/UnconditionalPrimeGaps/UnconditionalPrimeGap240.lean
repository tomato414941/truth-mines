import TruthMines.UnconditionalPrimeGaps.Denom49TreeDecomp
import TruthMines.UnconditionalPrimeGaps.SelectedPrimeTuples

/-!
# Bounded gaps for independently selected subsets of primes

The Lean theorems retain an explicit `Witness49Certificate` argument.
The independent exact rational verifier in `certificates/unconditional-prime-gaps/`
checks its three finite bounds for the specified profiles and probe packet.

The distribution hypothesis only concerns the deviation of each selection
from its stated share of the actual primes in reduced progressions.
The ordinary prime estimate is proved unconditionally.
-/

set_option autoImplicit false

namespace TruthMines.UnconditionalPrimeGaps

/-- Sum of the 6 active-probe branches (`v1ll_49 + v2hh_49 + vL_49 + v2lh_49 + v3_49 + v4_2h_49`)
in the exact K2-outermost decomposition `canonicalProbedThreeArrayEnergy_49_eq_tree` of the `K = 49`
three-array zero-mask sieve denominator. Every integrand is an explicit piecewise rational
polynomial defined over `[0, α49]²`. -/
noncomputable def vActive49 : ℝ :=
  v1ll_49 + v2hh_49 + vL_49 + v2lh_49 + v3_49 + v4_2h_49

/-- The external certificate checks both strict endpoints on the six active branches. -/
def Denom49ActiveTreeCert : Prop :=
  -(104441498 : ℝ) / 100000000 < vActive49 ∧
    vActive49 < -(5547632 : ℝ) / 100000000

/-- The three comparisons performed by the exact rational checker. -/
structure Witness49Certificate : Prop where
  active : Denom49ActiveTreeCert
  background :
    (104441498 : ℝ) / 100000000 ≤ v0_49 ∧ v0_49 ≤ (104441537 : ℝ) / 100000000
  numerator :
    (39576576 : ℝ) / 10000000 ≤ (49 : ℝ) * twoArrayMarginalEnergy α49 β49 0 F49 U49

/-- The strict active bounds and the background enclosure imply the strict denominator bounds. -/
theorem canonicalProbedThreeArrayEnergy_49_bounds (hCert : Witness49Certificate) :
    0 < canonicalProbedThreeArrayEnergy 49 α49 β49 pkt49 F49 U49 ∧
      canonicalProbedThreeArrayEnergy 49 α49 β49 pkt49 F49 U49 < (98893905 : ℝ) / 100000000 := by
  have hv0 := hCert.background
  have htree := canonicalProbedThreeArrayEnergy_49_eq_tree
  have hact : v1ll_49 + v2hh_49 + vL_49 + v2lh_49 + v3_49 + v4_2h_49 = vActive49 := rfl
  have hsum : canonicalProbedThreeArrayEnergy 49 α49 β49 pkt49 F49 U49 = v0_49 + vActive49 := by
    linarith [htree, hact]
  rw [hsum]
  constructor
  · linarith [hv0.1, hCert.active.1]
  · calc
      _ < (104441537 : ℝ) / 100000000 + -(5547632 : ℝ) / 100000000 :=
        add_lt_add_of_le_of_lt hv0.2 hCert.active.2
      _ = (98893905 : ℝ) / 100000000 := by norm_num

/-- The strict surplus available for thinning and decreasing the exponent. -/
theorem rayleigh49_lower_bound (hCert : Witness49Certificate) :
    4 * (6250 / 6247 : ℝ) <
      (((49 : ℕ) : ℝ) * twoArrayMarginalEnergy α49 β49 0 F49 U49) /
        canonicalProbedThreeArrayEnergy 49 α49 β49 pkt49 F49 U49 := by
  have hnum := hCert.numerator
  have hden := canonicalProbedThreeArrayEnergy_49_bounds hCert
  rw [lt_div_iff₀ hden.1]
  have hmul :
      4 * (6250 / 6247 : ℝ) * canonicalProbedThreeArrayEnergy 49 α49 β49 pkt49 F49 U49 <
        (39576576 : ℝ) / 10000000 := by
    linarith [hden.2]
  have hcast : (((49 : ℕ) : ℝ) * twoArrayMarginalEnergy α49 β49 0 F49 U49) =
      (49 : ℝ) * twoArrayMarginalEnergy α49 β49 0 F49 U49 := by
    norm_num
  linarith [hmul, hnum, hcast]

private lemma pkt49_probeL_cutoff_le :
    ∀ a : Fin pkt49.numL, (pkt49.probeL a).cutoff ≤ CV49 := by
  intro _
  change cL49 ≤ CV49
  unfold cL49 CV49
  norm_num

private lemma pkt49_probeH_cutoff_le :
    ∀ b₁ b₂ : Fin pkt49.numH, (pkt49.probeH b₁).cutoff + (pkt49.probeH b₂).cutoff ≤ CV49 := by
  intro _ _
  change cH49 + cH49 ≤ CV49
  unfold cH49 CV49
  norm_num

/-- A tradeoff between the classical distribution exponent and the
fraction retained at each site. Both the selections and their fractions
may be chosen again in each interval. -/
theorem selectedPrimeTuples49_of_certificate (hCert : Witness49Certificate)
    {θ γ : ℝ} (hθ0 : 1 / 4 ≤ θ) (hθ : θ ≤ 1 / 2)
    (hγ0 : 1 / 2 ≤ γ) (hγ : γ ≤ 1) (hm : 6247 / 12500 ≤ θ * γ) :
    SelectedPrimeTuples 49 θ γ := by
  have hθp : 0 < θ := by linarith only [hθ0]
  have hγp : 0 < γ := by linarith only [hγ0]
  let M := 1 / (2 * θ * γ)
  have hM : 1 ≤ M := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * θ * γ)).mpr
    have ht : θ * γ ≤ θ := mul_le_of_le_one_right hθp.le hγ
    linarith only [ht, hθ]
  have hb : M ≤ 6250 / 6247 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * θ * γ)).mpr
    linarith only [hm]
  have hden := canonicalProbedThreeArrayEnergy_49_bounds hCert
  have hR := rayleigh49_lower_bound hCert
  have hR' : 4 * M <
      (((49 : ℕ) : ℝ) * twoArrayMarginalEnergy α49 β49 0 F49 U49) /
        canonicalProbedThreeArrayEnergy 49 α49 β49 pkt49 F49 U49 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (by norm_num)) hR
  apply selectedPrimeTuples_of_window hθ hγ0
  have he : 1 / γ = 2 * θ * M := by dsimp [M]; field_simp
  rw [he]
  exact primeWindow_of_canonical_probed_coordPoly_rayleigh
    (k := 48) (m_target := M) (ρ := 2 * θ)
    (by decide : 3 ≤ 48) hM (by linarith only [hθ0]) (by linarith only [hθ])
    β49_pos β49_le_α49 α49_add_β49 CV49_nonneg budget49_le
    pkt49 pkt49_probeL_cutoff_le pkt49_probeH_cutoff_le
    isCoordPolynomial_F49 isCoordPolynomial_U49
    isPermSymmetric_F49 isPermSymmetric_U49 hden.1 hR'

/-- Any choice of primes in a sufficiently large dyadic interval with no
two within 240 has large discrepancy from every permitted density. -/
theorem discrepancy_of_no_pair_240_of_certificate (hCert : Witness49Certificate)
    {θ γ : ℝ} (hθ0 : 1 / 4 ≤ θ) (hθ : θ ≤ 1 / 2)
    (hγ0 : 1 / 2 ≤ γ) (hγ : γ ≤ 1) (hm : 6247 / 12500 ≤ θ * γ) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ (P : Finset ℕ) (δ : ℝ), γ ≤ δ → δ ≤ 1 →
      (∀ p ∈ P, ∀ p' ∈ P, X < p → p < p' → p' ≤ 2 * X →
        Nat.Prime p → Nat.Prime p' → 240 < p' - p) →
      (X : ℝ) / (Real.log (X : ℝ)) ^ selectionLoss 49 <
        ∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ θ⌋₊, primeSelectionDiscrepancy X q P δ := by
  obtain ⟨X₀, hw⟩ := selected_pair_of_tuple
    (selectedPrimeTuples49_of_certificate hCert hθ0 hθ hγ0 hγ hm)
  refine ⟨X₀, ?_⟩
  intro X hX P δ hd hd' hn
  by_contra! he
  obtain ⟨p, hp, p', hp', h1, h2, h3, h4, h5, h6⟩ := hw X hX P δ hd hd' he
  exact (not_lt_of_ge h6) (hn p hp p' hp' h1 h2 h3 h4 h5)

/-- Nonvacuity at full density. At every shift the exact discrepancy
of retaining all primes is zero. -/
theorem dhl_49_2_of_certificate (hCert : Witness49Certificate) : DHL 49 2 :=
  dhl_of_selectedPrimeTuples (θ := 6247 / 12500) (γ := 1) le_rfl
    (selectedPrimeTuples49_of_certificate hCert
      (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num))

/-- The full-density specialization in the usual indexing of consecutive primes. -/
theorem boundedPrimeGapAtMost_240_of_certificate (hCert : Witness49Certificate) :
    BoundedPrimeGapAtMost 1 240 :=
  boundedPrimeGapAtMost_240_of_dhl49 (dhl_49_2_of_certificate hCert)

end TruthMines.UnconditionalPrimeGaps
