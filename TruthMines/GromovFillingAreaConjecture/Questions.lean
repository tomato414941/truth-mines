import TruthMines.Frontier
import TruthMines.GromovFillingAreaConjecture.ReflectionAndPluckerGramGap
import TruthMines.GromovFillingAreaConjecture.PositionIndependentFourierBarrier
import TruthMines.GromovFillingAreaConjecture.MultiBinRiemannianSeparationAndSymplecticDual
import TruthMines.GromovFillingAreaConjecture.MultiBinAllQObstruction

/-!
# Named Questions and Frontier for Gromov's Filling Area Conjecture

Registers the five pure-kernel structural advances, barriers, and multi-bin certificates established
in `TruthMines.GromovFillingAreaConjecture` (`0 sorry`, `0 native_decide`, standard axioms only),
together with two open frontier questions on supremum approximation of the hemisphere ratio `2 / π`
by finite multi-bin diagonal-SDP action-to-budget ratios (contrasted with convergence along growing
parameters) and Plücker-augmented four-pair rank-two calibrations.
-/

set_option autoImplicit false

namespace TruthMines.GromovFillingAreaConjecture

open scoped BigOperators

/-! ## Settled structural theorems, barriers, and pure-kernel certificates -/

/-- **Four-Pair Skew-Conference Plücker vs. Diagonal-SDP Strict Gap (`3 < 2 √3`)**:
on `fourPairConferenceMatrix`, the planar unit-disk comass is sharply `3` (attained on the unit
circle), strictly below the minimal diagonal-SDP half-trace `2 √3`, and an embedded strict gap
persists for every antipodal pair count `n ≥ 4`. -/
def FourPairConferencePluckerSdpGap : Prop :=
  (∃ v : Fin 4 → ℝ × ℝ,
    IsUnitCircleTuple v ∧ skewDetForm fourPairConferenceMatrix v = 3) ∧
  3 < 2 * Real.sqrt 3 ∧
  ∀ n : ℕ, 4 ≤ n →
    ∃ W : Fin n → Fin n → ℝ,
      IsSkewSymmetricMatrix W ∧
      (∀ v : Fin n → ℝ × ℝ, IsUnitDiskTuple v → |skewDetForm W v| ≤ 3) ∧
      (∀ D : Fin n → ℝ, IsHermitianDiagDominant D W →
        2 * Real.sqrt 3 ≤ (∑ i : Fin n, D i) / 2)

theorem fourPairConferencePluckerSdpGap_proved : FourPairConferencePluckerSdpGap :=
  ⟨fourPairConferenceDiscExactAttainment,
   fourPairConferenceStrictSdpGap.2.1,
   fun _ hn => embeddedFourPairStrictSdpGap hn⟩

/-- **Exact Odd-Fourier Position-Independent SDP Barrier (Lean Ceiling `< 5429 / 10000`)**:
for every `n ≥ 2`, every skew-symmetric position-independent calibration `W : Fin n → Fin n → ℝ`
paired with `IsHermitianDiagDominant D W` satisfies
`|posIndepBoundaryAction W| ≤ posIndepSdpBarrierSeq n * ((∑ i, D i) / 2)`, equality is attained by
`antipodalSignSpectrumMatrix n` with `D = 1`, and Lean proves the universal rational ceiling
`posIndepSdpBarrierSeq n < 5429 / 10000` (distinct from the external continuum limit
`14 ζ(3) / π³`, or `14 ζ(3) / π` for the unnormalized `π²` filling-area constant). -/
def PositionIndependentOddFourierZetaBarrier : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (∀ (W : Fin n → Fin n → ℝ) (D : Fin n → ℝ),
      IsSkewSymmetricMatrix W → IsHermitianDiagDominant D W →
        |posIndepBoundaryAction W| ≤ posIndepSdpBarrierSeq n * ((∑ i : Fin n, D i) / 2)) ∧
    IsSkewSymmetricMatrix (antipodalSignSpectrumMatrix n) ∧
    IsHermitianDiagDominant (fun _ => 1) (antipodalSignSpectrumMatrix n) ∧
    posIndepBoundaryAction (antipodalSignSpectrumMatrix n) =
      posIndepSdpBarrierSeq n * ((∑ _i : Fin n, (1 : ℝ)) / 2) ∧
    posIndepSdpBarrierSeq n < 5429 / 10000

theorem positionIndependentOddFourierZetaBarrier_proved :
    PositionIndependentOddFourierZetaBarrier := by
  intro n hn
  exact ⟨fun _ _ hW hDW => posIndepAction_le_barrier_mul_trace_half hn hW hDW,
    antipodalSignSpectrumIsSkewSymmetric n,
    antipodalSignSpectrumDiagDominant hn,
    antipodalSignSpectrumAttainsBarrier hn,
    posIndepSdpBarrier_lt_universalCeiling hn⟩

/-- **Pure-Kernel Four-Pair Multi-Bin Action-to-Budget Ratios Exceeding `ℓ_∞³` / `ℓ_∞⁴` Constants**:
Lean proves the finite algebraic action-to-budget ratios (while the geometric filling-area lower
bound `Area(M) ≥ C π²` comes from the external coarea step):
1. Three-pair unit circulant achieves ratio `8 √3 / 27 > 1 / 2` (above Züst's `ℓ_∞³` constant `1 / 2`).
2. Four-pair coarse (`4`-bin) table achieves `1189 / 2180 > posIndepSdpBarrierSeq N` for all `N ≥ 2`.
3. Four-pair refined (`8`-bin) table achieves `2497 / 4504 > 11 / 20` and
   `(2497 / 4504) π² > 270077 / 50000` (above Züst's exact `ℓ_∞⁴` filling constant `11 / 20` and
   Chen–Li–Zhong's orientable cubic bound). -/
def FourPairMultiBinEscapeAndKuratowskiSeparation : Prop :=
  ((posIndepBoundaryAction threePairUnitCirculant) /
      ((∑ _i : Fin 3, Real.sqrt 3) / 2) = 8 * Real.sqrt 3 / 27 ∧
    (1 / 2 : ℝ) < 8 * Real.sqrt 3 / 27) ∧
  (fourPairMultiBinBoundaryAction 4 1 (fun d a bp => (fourPairCoarseNatTable d a bp : ℝ)) =
      1189 / 4 ∧
    (∀ r : Fin 4 → ℕ, (∀ i : Fin 4, r i < 4) → IsLegalFourPairWord 4 1 r →
      HasFourPairSdpBudget (fun d a bp => (fourPairCoarseNatTable d a bp : ℝ)) (1090 / 2) r) ∧
    (∀ N : ℕ, 2 ≤ N → posIndepSdpBarrierSeq N < 1189 / 2180)) ∧
  (fourPairMultiBinBoundaryAction 8 2 (fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)) =
      2497 / 8 ∧
    (∀ r : Fin 4 → ℕ, (∀ i : Fin 4, r i < 8) → IsLegalFourPairWord 8 2 r →
      HasFourPairSdpBudget (fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)) (1126 / 2) r) ∧
    (11 / 20 : ℝ) < 2497 / 4504 ∧
    (270077 / 50000 : ℝ) < (2497 / 4504 : ℝ) * Real.pi ^ 2)

theorem fourPairMultiBinEscapeAndKuratowskiSeparation_proved :
    FourPairMultiBinEscapeAndKuratowskiSeparation :=
  ⟨⟨threePairRiemannianExceedsZuestLInftyThree.2.1,
    threePairRiemannianExceedsZuestLInftyThree.2.2⟩,
   ⟨fourPairCoarseMultiBinCertificate.1,
    fourPairCoarseMultiBinCertificate.2.1,
    fun _ hN => fourPairCoarseMultiBinExceedsAllPosIndepSdp hN⟩,
   ⟨fourPairRefinedMultiBinCertificate.1,
    fourPairRefinedMultiBinCertificate.2.1,
    fourPairRefinedMultiBinExceedsZuestLInftyFour.1,
    fourPairRefinedMultiBinExceedsZuestLInftyFour.2⟩⟩

/-- **Multi-Sheeted `ℂᵈ`-Symplectic Diagonal-SDP Indistinguishability**:
every diagonal-SDP certificate `IsHermitianDiagDominant D W` bounds both the orientable summed
determinant form and Elliott's signed-row coarea sum by the identical half-trace `(∑ i, D i) / 2`
across all `d`-sheeted symplectic unit-disk tuples, and at `n = 4, d = 2` an explicit unit-sphere
witness attains `2 √3 > 3` (violating the sharp rank-two planar ceiling `3`). -/
def MultiSheetSymplecticDiagonalSdpIndistinguishability : Prop :=
  (∀ (n d : ℕ) (D : Fin n → ℝ) (W : Fin n → Fin n → ℝ) (v : Fin n → Fin d → ℝ × ℝ),
    IsSkewSymmetricMatrix W → IsHermitianDiagDominant D W → IsMultiSheetUnitDiskTuple v →
      |∑ s : Fin d, skewDetForm W (fun i => v i s)| ≤ (∑ i : Fin n, D i) / 2 ∧
      (∑ i : Fin n, |∑ s : Fin d, rowDetSum W (fun k => v k s) i|) / 2 ≤
        (∑ i : Fin n, D i) / 2) ∧
  IsMultiSheetUnitSphereTuple twoSheetConferenceWitness ∧
  (∑ s : Fin 2, skewDetForm fourPairConferenceMatrix (fun i => twoSheetConferenceWitness i s)) =
    2 * Real.sqrt 3 ∧
  3 < ∑ s : Fin 2, skewDetForm fourPairConferenceMatrix (fun i => twoSheetConferenceWitness i s)

theorem multiSheetSymplecticDiagonalSdpIndistinguishability_proved :
    MultiSheetSymplecticDiagonalSdpIndistinguishability :=
  ⟨fun _ _ _ _ _ hW hDW hv =>
    ⟨multiSheetSymplecticSkewDetBound hW hDW hv,
     multiSheetSymplecticSignedRowBound hW hDW hv⟩,
   twoSheetSymplecticSaturatesSdpAndBeatsPlanarCeiling⟩

/-- **All-`q` Two-Pair Multi-Bin Subdivision Invariance (`≤ 1 / 2`)**:
for every bin subdivision `q ≥ 1` (`b = 2 * q`), every two-pair multi-bin diagonal-SDP
certificate `(tbl, B)` satisfies `multiPairMultiBinBoundaryAction 2 (2 * q) q tbl / B ≤ 1 / 2`,
and equality `1 / 2` is attained at every `q ≥ 1`. Thus arbitrary bin refinement `q → ∞` at fixed
`n = 2` yields zero gain over Ivanov–Katz's `1 / 2`, so approaching `2 / π` requires `n → ∞`
simultaneously with `q → ∞`. -/
def TwoPairAllQBinInvariance : Prop :=
  ∀ q : ℕ, 1 ≤ q →
    (∀ (tbl : ℕ → ℕ → ℕ → ℝ) (B : ℝ), 0 < B →
      (∀ r : Fin 2 → ℕ, IsLegalMultiPairWord 2 (2 * q) q r → HasMultiPairSdpBudget tbl B r) →
      multiPairMultiBinBoundaryAction 2 (2 * q) q tbl / B ≤ 1 / 2) ∧
    (∃ (tbl : ℕ → ℕ → ℕ → ℝ) (B : ℝ), 0 < B ∧
      (∀ r : Fin 2 → ℕ, IsLegalMultiPairWord 2 (2 * q) q r → HasMultiPairSdpBudget tbl B r) ∧
      multiPairMultiBinBoundaryAction 2 (2 * q) q tbl / B = 1 / 2)

theorem twoPairAllQBinInvariance_proved : TwoPairAllQBinInvariance := by
  intro q hq
  refine ⟨fun tbl B hB hlegal => twoPairMultiBin_le_half_all_q (tbl := tbl) (B := B) hq hB hlegal,
    ⟨fun _ _ _ => 1, 1, one_pos, fun r _ => (twoPairMultiBin_half_attained_all_q hq).1 r,
      (twoPairMultiBin_half_attained_all_q hq).2⟩⟩

/-! ## Open frontier questions -/

/-- **Open Frontier Question (Supremum Approximation of the Hemisphere Ratio `2 / π` by Multi-Bin
Diagonal-SDP Certificates)**:
Can finite multi-bin diagonal-SDP signed-coarea certificates achieve action-to-budget ratios
arbitrarily close from below to the hemisphere ratio `2 / π` (corresponding via the external coarea
argument to filling area `(2 / π) π² = 2 π`, where `2 / π` is an upper bound on every valid
certificate ratio by evaluating on the round hemisphere; as distinct from proving asymptotic
convergence of a specific certificate family along growing parameters `(n, q) → ∞`, cf. Elliott
Dec 2026, §5, p. 7) despite multi-sheet `ℂᵈ`-symplectic indistinguishability? -/
@[open_question, search_keys "Gromov filling area conjecture" "Elliott signed coarea" "diagonal SDP supremum" "two over pi" "hemisphere filling area"]
def MultiBinDiagonalSdpHemisphereSupremumApproximation : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (n q : ℕ) (tbl : ℕ → ℕ → ℕ → ℝ) (B : ℝ),
      2 ≤ n ∧ 1 ≤ q ∧ 0 < B ∧
      (∀ r : Fin n → ℕ, IsLegalMultiPairWord n (n * q) q r →
        HasMultiPairSdpBudget tbl B r) ∧
      2 / Real.pi - ε < multiPairMultiBinBoundaryAction n (n * q) q tbl / B

/-- True rank-two planar signed-row budget `≤ B` on a four-pair multi-bin word `r`
(replacing diagonal-SDP `IsHermitianDiagDominant` with the exact planar disk constraint). -/
def HasFourPairPlanarSignedRowBudget (tbl : ℕ → ℕ → ℕ → ℝ) (B : ℝ) (r : Fin 4 → ℕ) : Prop :=
  ∀ v : Fin 4 → ℝ × ℝ, IsUnitDiskTuple v →
    (∑ i : Fin 4, |rowDetSum (fourPairMultiBinMatrix tbl r) v i|) / 2 ≤ B

/-- **Open Frontier Question (Plücker-Augmented Four-Pair `8`-Bin Rank-Two Calibration)**:
At `n = 4, q = 2, b = 8` (where diagonal-SDP achieves `2497 / 4504 ≈ 0.554396` and over-pays by up
to `2 √3 / 3` on four-pair conference blocks), does replacing `HasFourPairSdpBudget` by the exact
planar rank-two budget `HasFourPairPlanarSignedRowBudget` lift the four-pair signed-coarea ratio
strictly above `9 / 16 = 0.5625`? -/
@[open_question, search_keys "Gromov filling area conjecture" "Plucker augmented calibration" "four pair signed coarea" "planar disk comass"]
def PluckerAugmentedFourPairMultiBinImprovement : Prop :=
  ∃ (tbl : ℕ → ℕ → ℕ → ℝ) (B : ℝ),
    0 < B ∧
    (∀ r : Fin 4 → ℕ, (∀ i : Fin 4, r i < 8) → IsLegalFourPairWord 8 2 r →
      HasFourPairPlanarSignedRowBudget tbl B r) ∧
    (9 / 16 : ℝ) < fourPairMultiBinBoundaryAction 8 2 tbl / B

end TruthMines.GromovFillingAreaConjecture