import TruthMines.UnconditionalPrimeGaps.Denom49TreeDecomp
import TruthMines.UnconditionalPrimeGaps.ProbedOrdinarySieve

/-!
# `DHL[49, 2]` and Bounded Prime Gaps `H_1 ≤ 240` from Classical Bombieri–Vinogradov

The Lean theorems retain an explicit `Witness49Certificate` argument.
The independent exact rational verifier in `certificates/unconditional-prime-gaps/`
checks its three finite bounds for the specified profiles and probe packet.

The prime sums use the classical Bombieri–Vinogradov range, with `α49 + β49 = 2`.
The enlarged denominator uses `2 * α49 + 2 * CV49 = 456/125 ≤ 15/4`.
The gap deduction only requires the exhibited admissible tuple in `[0, 240]`.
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
    vActive49 < -(5500199 : ℝ) / 100000000

/-- The three comparisons performed by the exact rational checker. -/
structure Witness49Certificate : Prop where
  active : Denom49ActiveTreeCert
  background :
    (104441498 : ℝ) / 100000000 ≤ v0_49 ∧ v0_49 ≤ (104441574 : ℝ) / 100000000
  numerator :
    (3957655 : ℝ) / 1000000 ≤ (49 : ℝ) * twoArrayMarginalEnergy α49 β49 0 F49 U49

/-- The strict active bounds and the background enclosure imply the strict denominator bounds. -/
theorem canonicalProbedThreeArrayEnergy_49_bounds (hCert : Witness49Certificate) :
    0 < canonicalProbedThreeArrayEnergy 49 α49 β49 pkt49 F49 U49 ∧
      canonicalProbedThreeArrayEnergy 49 α49 β49 pkt49 F49 U49 < (3957655 : ℝ) / 4000000 := by
  have hv0 := hCert.background
  have htree := canonicalProbedThreeArrayEnergy_49_eq_tree
  have hact : v1ll_49 + v2hh_49 + vL_49 + v2lh_49 + v3_49 + v4_2h_49 = vActive49 := rfl
  have hsum : canonicalProbedThreeArrayEnergy 49 α49 β49 pkt49 F49 U49 = v0_49 + vActive49 := by
    linarith [htree, hact]
  rw [hsum]
  constructor
  · linarith [hv0.1, hCert.active.1]
  · calc
      _ < (104441574 : ℝ) / 100000000 + -(5500199 : ℝ) / 100000000 :=
        add_lt_add_of_le_of_lt hv0.2 hCert.active.2
      _ = (3957655 : ℝ) / 4000000 := by norm_num

/-- Strict Rayleigh inequality `4 < J_49 / I_49` for the `K = 49` three-array zero-mask witness
`(F49, U49, pkt49)`, using the certified numerator floor and strict denominator bound. -/
theorem rayleigh49_gt_four (hCert : Witness49Certificate) :
    4 * (1 : ℝ) <
      (((49 : ℕ) : ℝ) * twoArrayMarginalEnergy α49 β49 0 F49 U49) /
        canonicalProbedThreeArrayEnergy 49 α49 β49 pkt49 F49 U49 := by
  have hnum := hCert.numerator
  have hden := canonicalProbedThreeArrayEnergy_49_bounds hCert
  rw [lt_div_iff₀ hden.1]
  have hmul :
      4 * (1 : ℝ) * canonicalProbedThreeArrayEnergy 49 α49 β49 pkt49 F49 U49 <
        (3957655 : ℝ) / 1000000 := by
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

/-- The finite certificate yields two primes in infinitely many translates
of every admissible 49-tuple using classical Bombieri–Vinogradov. -/
theorem unconditional_dhl_49_2 (hCert : Witness49Certificate) :
    DHL 49 2 := by
  have hden := canonicalProbedThreeArrayEnergy_49_bounds hCert
  exact unconditional_dhl_of_canonical_probed_coordPoly_rayleigh
    (k := 48) (m_target := 1)
    (by decide : 3 ≤ 48) le_rfl
    β49_pos β49_le_α49 α49_add_β49 CV49_nonneg budget49_le
    pkt49 pkt49_probeL_cutoff_le pkt49_probeH_cutoff_le
    isCoordPolynomial_F49 isCoordPolynomial_U49
    isPermSymmetric_F49 isPermSymmetric_U49
    hden.1 (by simpa using rayleigh49_gt_four hCert)

/-- Specialize to the explicit 49-tuple of diameter 240. -/
theorem unconditional_boundedPrimeGapAtMost_240 (hCert : Witness49Certificate) :
    BoundedPrimeGapAtMost 1 240 :=
  boundedPrimeGapAtMost_240_of_dhl49 (unconditional_dhl_49_2 hCert)

end TruthMines.UnconditionalPrimeGaps
