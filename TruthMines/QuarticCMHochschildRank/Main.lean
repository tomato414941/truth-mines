module

public import TruthMines.QuarticCMHochschildRank.Basic
public import TruthMines.QuarticCMHochschildRank.GrassmannBridge
public import TruthMines.QuarticCMHochschildRank.MatrixModel
public import TruthMines.QuarticCMHochschildRank.Obstructions

/-!
# Codimension-Two Chern-Hankel Boundary Forces Maximal Hochschild Contraction Rank `112`

This file states the main theorems of the `QuarticCMHochschildRank` package directly on Mathlib's
`DolbeaultCohomology K 8 = ExteriorAlgebra K (CotangentSpace K 8)` and its canonical HKR contraction
rank `hochschildContractionRank2`:

1. `hochschildContractionRank2_eq_contractionNumber`: Weight-space decomposition theorem proving that
   for all `u ≠ 0`, `v ≠ 0`, and `e : Matrix (Fin 5) (Fin 5) K`, the genuine exterior-algebra
   degree-2 Hochschild contraction rank `hochschildContractionRank2 (quarticCMCharacter u v e)`
   equals `contractionNumber u v e`.
2. `quartic_cm_lci_forces_hochschild_rank_112`: Headline classification theorem — for every
   characteristic-zero field `K` with involution `σ : K ≃+* K` having fixed field `ℚ`, every
   `u : K` with `∀ x : K, x ^ 2 + u ≠ 0`, and every `σ`-Hermitian `5 × 5` polynomial derivative
   matrix `e`, if the Chern classes `c : ℕ → DolbeaultCohomology K 8` defined by Newton's recursion
   `IsChernSeriesThrough 6 (quarticCMCharDeg u (σ u) e) c` satisfy the codimension-two
   regular-immersion Hankel identities `HasChernMinor c 3 3`, `HasChernMinor c 3 4`, and
   `e 1 0 = 0 → HasChernMinor c 4 4`, then
   `hochschildContractionRank2 (quarticCMCharacter u (σ u) e) = 112` (eliminating all sub-maximal
   rational strata `80, 88, 94, 96, 104, 110` as well as `95, 111`).
3. `exists_quartic_cm_lci_rank_112_witness`: Sharpness and non-vacuity witness over `ℚ(√6)`
   satisfying all hypotheses of `quartic_cm_lci_forces_hochschild_rank_112` together with all four
   codimension-two Hankel identities `(3, 3)`, `(3, 4)`, `(3, 5)`, `(4, 4)` and achieving
   `hochschildContractionRank2 = 112`.
4. `quartic_cm_no_ambient_determinant_lift`: Unconditional exterior-algebra determinant-lift
   obstruction even at rank `112` — for any `u ≠ 0`, `v ≠ 0`, and `e`, Newton's recursion through
   degree `4` gives `w₁ * w₂ * c₃ = 0` and `w₁ * w₂ * c₄ = (w₁ * w₁) * (w₂ * w₂) ≠ 0`, so
   `c₄ ≠ D * c₃` for **every** class `D ∈ DolbeaultCohomology K 8` (ruling out any codimension-two
   regular immersion whose twisted normal determinant lifts from the ambient abelian eightfold).
-/

@[expose] public section
noncomputable section

namespace TruthMines.QuarticCMHochschildRank

/-- **Weight-Space Bridge Theorem**: On the `16`-generator exterior algebra
`DolbeaultCohomology K 8 = ExteriorAlgebra K (CotangentSpace K 8)`, the genuine degree-2 Hochschild
contraction rank `hochschildContractionRank2 (quarticCMCharacter u v e)` of any two-place
quartic-CM character with `u ≠ 0` and `v ≠ 0` equals the finite block-rank invariant
`contractionNumber u v e`. -/
theorem hochschildContractionRank2_eq_contractionNumber
    {K : Type*} [Field K] [CharZero K]
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (e : Entry K) :
    hochschildContractionRank2 (quarticCMCharacter u v e) = contractionNumber u v e := by
  sorry

/-- **Headline Theorem**: In the Dolbeault exterior algebra `DolbeaultCohomology K 8` over any
characteristic-zero field `K` with involution `σ : K ≃+* K` having fixed field `ℚ` and
`∀ x : K, x ^ 2 + u ≠ 0`, the codimension-two regular-immersion Chern-Hankel identities force the
genuine exterior-algebra Hochschild contraction rank of every `σ`-Hermitian two-place quartic-CM
character `quarticCMCharacter u (σ u) e` to equal the sharp maximum `112`. -/
theorem quartic_cm_lci_forces_hochschild_rank_112
    {K : Type*} [Field K] [CharZero K]
    (σ : K ≃+* K) (u : K) (e : Entry K)
    (c : ℕ → DolbeaultCohomology K 8)
    (hσ_inv : ∀ x : K, σ (σ x) = x)
    (hσ_fix : ∀ x : K, σ x = x → ∃ t : ℚ, (t : K) = x)
    (hu_nonsq : ∀ x : K, x ^ 2 + u ≠ 0)
    (he_herm : ∀ i j : Fin 5, σ (e i j) = e j i)
    (hc_newton : IsChernSeriesThrough K 6 (quarticCMCharDeg u (σ u) e) c)
    (h33 : HasChernMinor c 3 3)
    (h34 : HasChernMinor c 3 4)
    (h44 : e 1 0 = 0 → HasChernMinor c 4 4) :
    hochschildContractionRank2 (quarticCMCharacter u (σ u) e) = 112 := by
  sorry

/-- **Sharpness & Non-Vacuity Witness**: There exist a characteristic-zero quadratic field `K`
(`ℚ(√6)`), a `ℚ`-fixing involution `σ : K ≃+* K`, a parameter `u : K` (`u = 1 / 12`) with
`∀ x : K, x ^ 2 + u ≠ 0`, a `σ`-Hermitian matrix `e : Entry K` with `e 0 0 = 1`, and a Chern
series `c : ℕ → DolbeaultCohomology K 8` satisfying Newton's recursion through degree `6` and
**all four** codimension-two regular-immersion Hankel identities `(3, 3)`, `(3, 4)`, `(3, 5)`, and
`(4, 4)` in `DolbeaultCohomology K 8`, such that
`hochschildContractionRank2 (quarticCMCharacter u (σ u) e) = 112`. -/
theorem exists_quartic_cm_lci_rank_112_witness :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K)
      (σ : K ≃+* K) (u : K) (e : Entry K)
      (c : ℕ → DolbeaultCohomology K 8),
      (∀ x : K, σ (σ x) = x) ∧
      (∀ x : K, σ x = x → ∃ t : ℚ, (t : K) = x) ∧
      (∀ x : K, x ^ 2 + u ≠ 0) ∧
      (∀ i j : Fin 5, σ (e i j) = e j i) ∧
      e 0 0 = 1 ∧
      IsChernSeriesThrough K 6 (quarticCMCharDeg u (σ u) e) c ∧
      HasChernMinor c 3 3 ∧
      HasChernMinor c 3 4 ∧
      HasChernMinor c 3 5 ∧
      HasChernMinor c 4 4 ∧
      hochschildContractionRank2 (quarticCMCharacter u (σ u) e) = 112 := by
  sorry

/-- **Ambient Normal-Determinant Lift Obstruction Even at Rank `112`**: For any `u ≠ 0`, `v ≠ 0`,
and `e : Entry K`, every Chern series `c` satisfying Newton's recursion through degree `4` in
`DolbeaultCohomology K 8` satisfies `w₁ * w₂ * c₃ = 0` and
`w₁ * w₂ * c₄ = (w₁ * w₁) * (w₂ * w₂) ≠ 0`; hence `c₄ ≠ D * c₃` for **every** element
`D ∈ DolbeaultCohomology K 8`, without any assumption on the ambient Picard number. -/
theorem quartic_cm_no_ambient_determinant_lift
    {K : Type*} [Field K] [CharZero K]
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (e : Entry K)
    (c : ℕ → DolbeaultCohomology K 8)
    (hc_newton : IsChernSeriesThrough K 4 (quarticCMCharDeg u v e) c) :
    placeWeil₁ u * placeWeil₂ v * c 3 = 0 ∧
    placeWeil₁ u * placeWeil₂ v * c 4 =
      (placeWeil₁ u * placeWeil₁ u) * (placeWeil₂ v * placeWeil₂ v) ∧
    placeWeil₁ u * placeWeil₂ v * c 4 ≠ 0 ∧
    ∀ D : DolbeaultCohomology K 8, c 4 ≠ D * c 3 :=
  quartic_cm_no_ambient_determinant_lift_proof hu hv e c hc_newton

/-- **Uniform Higher-`(m, n)` Codimension-Two Regular-Immersion Exclusion**: Over any
characteristic-zero field `K`, for any CM real-place count `m ≥ 2` and half-multiplicity `n ≥ 2`
(abelian `2mn`-fold of CM degree `2m` and Weil multiplicity `2n`), if an RM-polynomial + nonzero
multi-place Weil character `multiPlaceCMCharDeg m n s polyCoeff` (`∀ r, s r ≠ 0`) admits a Chern
series `c` satisfying Newton's recursion through degree `max 4 (n + 1)` and the diagonal
codimension-two regular-immersion Hankel identities `c_i * c_i = c_{i-1} * c_{i+1}` for all
`3 ≤ i ≤ max 3 n` in `DolbeaultCohomology K (2 * m * n)`, then necessarily `(m, n) = (2, 2)`
(the quartic-CM eightfold boundary classified in `quartic_cm_lci_forces_hochschild_rank_112`). -/
theorem uniform_multiplace_codim_two_lci_forces_quartic_eightfold
    {K : Type*} [Field K] [CharZero K]
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (s : Fin m → K) (hs : ∀ r : Fin m, s r ≠ 0)
    (polyCoeff : (Fin m → Fin (2 * n + 1)) → K)
    (c : ℕ → DolbeaultCohomology K (2 * m * n))
    (hc_newton : IsChernSeriesThrough K (max 4 (n + 1)) (multiPlaceCMCharDeg m n s polyCoeff) c)
    (hminors : ∀ i : ℕ, 3 ≤ i → i ≤ max 3 n → HasChernMinor c i i) :
    m = 2 ∧ n = 2 := by
  sorry

end TruthMines.QuarticCMHochschildRank
