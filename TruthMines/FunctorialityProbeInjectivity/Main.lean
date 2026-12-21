module

public import TruthMines.FunctorialityProbeInjectivity.Defs
public import TruthMines.FunctorialityProbeInjectivity.PolynomialLog
public import TruthMines.FunctorialityProbeInjectivity.CrossFieldRealization
public import TruthMines.FunctorialityProbeInjectivity.SchwarzReflection
public import TruthMines.FunctorialityProbeInjectivity.CubicDirichletWitness

/-!
# Main Theorems: Functoriality Probe Injectivity and Finite Hecke-Probe Satake Recovery

Resolves the open minimal-probe Satake injectivity and finite character-probe Satake recovery
problems posed in Yangbo Ye, *Functoriality probes over number fields by mixed zero correlations*
(`arXiv:2611.02071v1`, Nov 1, 2026, `§§1.2, 5.1, Remark 5.3, Corollary 7.3 (7.21), 8.1, 8.3,
8.4(2)`) and *Probing automorphic induction through zero correlations and secondary arithmetic
terms* (`arXiv:2611.02058v1`, Nov 1, 2026, `§12.2, p. 37`):

1. **Supporting Parity, `(7.21)` Small-Support Extraction, & Contragredient Obstruction**:
   - `real_pair_test_hermitian_symmetry` & `real_pair_test_iteratedDeriv_parity`
   - `extract_secondary_constants_from_ye_functional`
   - `symmetric_test_contragredient_obstruction`
2. **Headline Theorem 1 (`single_probe_oriented_satake_injectivity`) + Unconditional Mod-7 Cubic
   Dirichlet Separation Witness & `|𝒫| = 1` Minimality**:
   - `single_probe_oriented_satake_injectivity` (allowing arbitrary finite sets of shifted
     norm-twist boundary poles on `Re(s) = 1 \ {1}` and extracting directly from Ye's `(7.21)`
     secondary functional over small-support smooth real-test pairs on `(-δ, δ)` for any `δ > 0`)
   - `exists_nonreal_finite_order_contragredient_witness` (unconditional unit-circle cubic
     Dirichlet character `χ₇` mod `7`, `badPrimes = {7}`, indistinguishable under all symmetric
     tests and separated by an oriented small-support `(-δ, δ)` single-probe pair)
   - `empty_probe_family_non_injectivity` (in `CubicDirichletWitness`: vacuity at `|𝒫| = 0`,
     confirming `|𝒫| = 1` minimality)
3. **Headline Theorems 2a & 2b (Unconditional Global Hecke Character Probe Families & Derived
   `J = 0` Symmetric-Test Satake Recovery, Rational-Prime and `F`-Place-Resolved)**:
   - `exists_global_hecke_character_probe_family`
   - `rational_prime_finite_hecke_probe_satake_recovery`
   - `place_resolved_finite_hecke_probe_satake_recovery`
-/

@[expose] public section
noncomputable section

namespace TruthMines.FunctorialityProbeInjectivity

open Polynomial BigOperators NumberField Filter Set
open scoped Topology Classical
open TruthMines.Core.NumberTheory.Arith

/-! ## 1. Supporting Real-Test Parity, `(7.21)` Extraction, and Contragredient Obstruction -/

/-- Hermitian reflection symmetry `conj(ϕ(u)) = ϕ(-u)` of `ϕ(u) = f̂(u) ĝ(-u)` for real-test
Fourier transforms (`[Ye26b, §7.4 & §8.1]`). -/
theorem real_pair_test_hermitian_symmetry {fHat gHat : ℝ → ℂ}
    (hf : IsRealTestFourier fHat) (hg : IsRealTestFourier gHat) (u : ℝ) :
    starRingEnd ℂ (pairTestWeight fHat gHat u) = pairTestWeight fHat gHat (-u) := by
  unfold pairTestWeight
  rw [map_mul, hf u, hg (-u), neg_neg]

/-- Derivative-parity characterization of real-test pair weights (`[Ye26b, §7.4 & §8.1]`):
`conj(ϕ^{(j)}(0)) = (-1)^j ϕ^{(j)}(0)`, and symmetric real pair tests (`f̂ = ĝ`) satisfy
`ϕ^{(2k+1)}(0) = 0` for all `k ≥ 0`. -/
theorem real_pair_test_iteratedDeriv_parity {fHat gHat : ℝ → ℂ}
    (hf : IsRealTestFourier fHat) (hg : IsRealTestFourier gHat) :
    (∀ j : ℕ, ContDiff ℝ j (pairTestWeight fHat gHat) →
      starRingEnd ℂ (iteratedDeriv j (pairTestWeight fHat gHat) 0) =
        (-1 : ℂ) ^ j * iteratedDeriv j (pairTestWeight fHat gHat) 0) ∧
    (∀ k : ℕ, ContDiff ℝ (2 * k + 1) (pairTestWeight fHat fHat) →
      iteratedDeriv (2 * k + 1) (pairTestWeight fHat fHat) 0 = 0) :=
  real_pair_test_iteratedDeriv_parity_proof hf hg

/-- Small-support extraction from Ye's `(7.21)` secondary pair-correlation functional
(`[Ye26b, Corollary 7.3, (7.21)]`): for any fixed `δ > 0`, equality of `yeSecondaryFunctional`
across all admissible smooth real-test pairs `(f̂, ĝ)` supported in `(-δ, δ)` forces equality of
every `Re(C_{2k})` and every `Im(C_{2k+1})`. -/
theorem extract_secondary_constants_from_ye_functional
    {c₁ c₂ : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (heq : ∀ (fHat gHat : ℝ → ℂ) (J : ℕ),
      IsAdmissibleRealTest δ fHat → IsAdmissibleRealTest δ gHat →
        yeSecondaryFunctional c₁ fHat gHat J = yeSecondaryFunctional c₂ fHat gHat J) :
    (∀ k : ℕ, (c₁ (2 * k)).re = (c₂ (2 * k)).re) ∧
    (∀ k : ℕ, (c₁ (2 * k + 1)).im = (c₂ (2 * k + 1)).im) :=
  extract_secondary_constants_from_yeFunctional hδ heq

/-- **Symmetric-Test Contragredient Obstruction (`[Ye26b, §8.1]` & `[Ye26a, §12.2]`)**:
Against any real-valued probe (`conj(χ(p)) = χ(p)`), contragredient conjugation
`b_₂(p^k) = conj(b_₁(p^k))` forces `C_{2, j} = conj(C_{1, j})` for all `j ≥ 0`, equal even-order
real parts `Re(C_{1, 2k}) = Re(C_{2, 2k})`, and identical `(7.21)` symmetric real-test secondary
pair-correlation functionals `yeSecondaryFunctional ... fHat fHat J` for all `δ, fHat, J`. -/
theorem symmetric_test_contragredient_obstruction
    (A₁ A₂ : PairCorrelationKernel)
    (h_omitted : A₁.omitted = A₂.omitted)
    (h_probe_real : ∀ p : ℕ, starRingEnd ℂ (A₁.probeChar p) = A₁.probeChar p)
    (h_probe_eq : A₁.probeChar = A₂.probeChar)
    (h_contragredient : ∀ p k : ℕ, A₂.groupedCoeff p k = starRingEnd ℂ (A₁.groupedCoeff p k))
    (h_res : A₂.overlapResidue = starRingEnd ℂ A₁.overlapResidue) :
    (∀ j : ℕ, A₂.secondaryConst j = starRingEnd ℂ (A₁.secondaryConst j)) ∧
    (∀ k : ℕ, (A₁.secondaryConst (2 * k)).re = (A₂.secondaryConst (2 * k)).re) ∧
    (∀ (δ : ℝ) (fHat : ℝ → ℂ) (J : ℕ), IsAdmissibleRealTest δ fHat →
      yeSecondaryFunctional (fun j => A₁.secondaryConst j) fHat fHat J =
        yeSecondaryFunctional (fun j => A₂.secondaryConst j) fHat fHat J) :=
  symmetric_test_contragredient_obstruction_proof A₁ A₂ h_omitted h_probe_real h_probe_eq
    h_contragredient h_res

/-! ## 2. Headline Theorem 1: Single-Probe Oriented Satake Injectivity & Cubic Mod-7 Witness -/

/-- **Headline Theorem 1 (`single_probe_oriented_satake_injectivity`, resolving
`[Ye26b, §8.3, p. 29]` & `[Ye26a, §12.2, p. 37]`)**:
For arbitrary number fields `E₁, E₂`, arbitrary ranks `m₁, m₂`, any unramified Satake families
`π₁ : GlobalSatakeFamily E₁ m₁` and `π₂ : GlobalSatakeFamily E₂ m₂`, any fixed omitted rational
prime set `S` (`badPrimes ⊆ S`), any single nonvanishing probe character (`A₁.probeChar p ≠ 0`
for `p ∉ S`, including the single trivial probe `1`), and any `δ > 0`, equality of the leading
overlap residue and of Ye's `(7.21)` secondary pair-correlation functional across admissible
smooth real-test pairs `(f̂, ĝ)` supported in `(-δ, δ)` — even allowing arbitrary finite sets of
shifted boundary poles on `Re(s) = 1 \ {1}` (`[Ye26b, Remark 5.3]`) — uniquely determines every
grouped prime-power trace `b_π(p^k)` (`k ≥ 1`) and every formally induced Satake polynomial
`P_{π, p}(X)` for all primes `p ∉ S`. -/
theorem single_probe_oriented_satake_injectivity
    {E₁ E₂ : Type*} [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂]
    {m₁ m₂ : ℕ} (π₁ : GlobalSatakeFamily E₁ m₁) (π₂ : GlobalSatakeFamily E₂ m₂)
    (A₁ A₂ : PairCorrelationKernel)
    {δ : ℝ} (hδ : 0 < δ)
    (h_omitted : A₁.omitted = A₂.omitted)
    (h_bad₁ : π₁.badPrimes ⊆ A₁.omitted)
    (h_bad₂ : π₂.badPrimes ⊆ A₂.omitted)
    (h_coeff₁ : ∀ p k : ℕ, Nat.Prime p → p ∉ A₁.omitted → 1 ≤ k →
      A₁.groupedCoeff p k = groupedSatakeTrace π₁ p k)
    (h_coeff₂ : ∀ p k : ℕ, Nat.Prime p → p ∉ A₂.omitted → 1 ≤ k →
      A₂.groupedCoeff p k = groupedSatakeTrace π₂ p k)
    (h_probe_eq : A₁.probeChar = A₂.probeChar)
    (h_probe_ne : ∀ p : ℕ, Nat.Prime p → p ∉ A₁.omitted → A₁.probeChar p ≠ 0)
    (h_res : A₁.overlapResidue = A₂.overlapResidue)
    (h_ye : ∀ (fHat gHat : ℝ → ℂ) (J : ℕ),
      IsAdmissibleRealTest δ fHat → IsAdmissibleRealTest δ gHat →
        yeSecondaryFunctional (fun j => A₁.secondaryConst j) fHat gHat J =
          yeSecondaryFunctional (fun j => A₂.secondaryConst j) fHat gHat J) :
    ∀ p : ℕ, Nat.Prime p → p ∉ A₁.omitted →
      (∀ k : ℕ, 1 ≤ k → groupedSatakeTrace π₁ p k = groupedSatakeTrace π₂ p k) ∧
      inducedSatakePoly π₁ p = inducedSatakePoly π₂ p := by
  obtain ⟨heven, hodd⟩ := extract_secondary_constants_from_yeFunctional hδ h_ye
  have hcoeff := groupedCoeff_eq_of_secondaryConst_re_im_eq A₁ A₂ h_omitted h_probe_eq
    h_probe_ne h_res heven hodd
  intro p hp hnot₁
  have hnot₂ : p ∉ A₂.omitted := h_omitted ▸ hnot₁
  have hp_bad₁ : p ∉ π₁.badPrimes := fun hm => hnot₁ (h_bad₁ hm)
  have hp_bad₂ : p ∉ π₂.badPrimes := fun hm => hnot₂ (h_bad₂ hm)
  have htrace : ∀ k : ℕ, 1 ≤ k → groupedSatakeTrace π₁ p k = groupedSatakeTrace π₂ p k := by
    intro k hk
    rw [← h_coeff₁ p k hp hnot₁ hk, ← h_coeff₂ p k hp hnot₂ hk]
    exact hcoeff p k hp hnot₁ hk
  exact ⟨htrace, inducedSatakePoly_eq_of_groupedSatakeTrace_eq π₁ π₂ hp hp_bad₁ hp_bad₂ htrace⟩

/-- **Unconditional Non-Real Finite-Order Character Separation Witness**:
Over `ℚ`, the genuine non-real cubic Dirichlet character `cubicChar7 : DirichletCharacter ℂ 7`
gives a finite-order unit-circle rank-1 Satake family `π` and its contragredient `π.contragredient`
with common ramified prime set `{7}` (`‖π.satake v 0‖ = 1` and `(π.satake v 0)^3 = 1` at all primes
`p ∉ {7}`) and unconditional shift-normalized `PairCorrelationKernel` instances `A₁, A₂` against
the single trivial probe `1` (`omitted = {7}`) such that:
1. `inducedSatakePoly π 2 ≠ inducedSatakePoly π.contragredient 2`,
2. all `(7.21)` symmetric real-test secondary functionals agree identically, and
3. for every `δ > 0`, an admissible smooth real-test pair `(f̂, ĝ)` supported in `(-δ, δ)` separates
   `π` from `π.contragredient` via Ye's `(7.21)` functional. -/
theorem exists_nonreal_finite_order_contragredient_witness :
    ∃ (π : GlobalSatakeFamily ℚ 1) (A₁ A₂ : PairCorrelationKernel),
      π.badPrimes = {7} ∧
      π.contragredient.badPrimes = {7} ∧
      (∀ p : ℕ, Nat.Prime p → p ∉ π.badPrimes →
        ∀ v ∈ pPlaces ℚ p, ‖π.satake v 0‖ = 1 ∧ (π.satake v 0) ^ 3 = 1) ∧
      A₁.omitted = {7} ∧
      A₂.omitted = {7} ∧
      A₁.probeChar = (fun _ => 1) ∧
      A₂.probeChar = (fun _ => 1) ∧
      A₁.overlapResidue = 0 ∧
      A₂.overlapResidue = 0 ∧
      (∀ p k : ℕ, Nat.Prime p → p ∉ A₁.omitted → 1 ≤ k →
        A₁.groupedCoeff p k = groupedSatakeTrace π p k ∧
        A₂.groupedCoeff p k = groupedSatakeTrace π.contragredient p k) ∧
      inducedSatakePoly π 2 ≠ inducedSatakePoly π.contragredient 2 ∧
      (∀ (δ : ℝ) (fHat : ℝ → ℂ) (J : ℕ), IsAdmissibleRealTest δ fHat →
        yeSecondaryFunctional (fun j => A₁.secondaryConst j) fHat fHat J =
          yeSecondaryFunctional (fun j => A₂.secondaryConst j) fHat fHat J) ∧
      (∀ δ : ℝ, 0 < δ →
        ∃ (fHat gHat : ℝ → ℂ) (J : ℕ),
          IsAdmissibleRealTest δ fHat ∧ IsAdmissibleRealTest δ gHat ∧
          yeSecondaryFunctional (fun j => A₁.secondaryConst j) fHat gHat J ≠
            yeSecondaryFunctional (fun j => A₂.secondaryConst j) fHat gHat J) :=
  exists_nonreal_finite_order_contragredient_witness_proof

/-! ## 3. Headline Theorems 2a & 2b: Global Hecke Probe Families & Finite `J = 0` Satake Recovery -/

/-- **Unconditional Global Hecke Character Probe Existence via Class Field Theory**:
For every number field `F : IntermediateField ℚ ℂ`, every finite place `v : FinPlace F`, and every
`1 ≤ ℓ`, there exist a primitive `ℓ`-th root of unity `ζ ∈ ℂ` and `ℓ` global finite-order Hecke
characters `ψ : Fin ℓ → CFT.Hecke F` unramified at `v` realizing `((ψ a).euler v : ℂ) = ζ^a`. -/
theorem exists_global_hecke_character_probe_family
    (F : IntermediateField ℚ ℂ) [NumberField F] (v : FinPlace F) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ (ζ : ℂ) (ψ : Fin ℓ → CFT.Hecke F),
      IsPrimitiveRoot ζ ℓ ∧
      ∀ a : Fin ℓ, (ψ a).Unramified v ∧ ((ψ a).euler v : ℂ) = ζ ^ (a : ℕ) :=
  exists_global_hecke_character_probe_family_proof F v hℓ

/-- Rational-prime Euler evaluation of a global Hecke character over `ℚ`
(`(⊥ : IntermediateField ℚ ℂ)`), canonical via `FinPlace.botEquiv` with no place labels. -/
def ratHeckeProbeChar (ψ : CFT.Hecke (⊥ : IntermediateField ℚ ℂ)) (q : ℕ) : ℂ :=
  if hq : Nat.Prime q then (ψ.euler (FinPlace.botEquiv.symm ⟨q, hq⟩) : ℂ) else 0

private lemma extract_j0_re_from_symmetric_yeFunctional
    {c₁ c₂ : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (heq : ∀ fHat : ℝ → ℂ, IsAdmissibleRealTest δ fHat →
      yeSecondaryFunctional c₁ fHat fHat 0 = yeSecondaryFunctional c₂ fHat fHat 0) :
    (c₁ 0).re = (c₂ 0).re := by
  obtain ⟨fHat, gHat, _hf, hg, hjet⟩ := exists_admissible_real_test_jet_isolator hδ 0
  have h1 : fHat 0 * gHat 0 = 1 := by
    have h0 := hjet 0
    simpa [pairTestWeight] using h0
  have hg0_ne : gHat 0 ≠ 0 := right_ne_zero_of_mul_eq_one h1
  have hpw : iteratedDeriv 0 (pairTestWeight gHat gHat) 0 =
      ((Complex.normSq (gHat 0) : ℝ) : ℂ) := by
    have hg0_conj : gHat 0 = starRingEnd ℂ (gHat 0) := by simpa using (hg.1 0).symm
    change gHat 0 * gHat (-0) = ((Complex.normSq (gHat 0) : ℝ) : ℂ)
    rw [neg_zero]
    nth_rw 2 [hg0_conj]
    exact Complex.mul_conj (gHat 0)
  have heval : ∀ c : ℕ → ℂ,
      yeSecondaryFunctional c gHat gHat 0 = (2 * Complex.normSq (gHat 0)) * (c 0).re := by
    intro c
    unfold yeSecondaryFunctional yeSecondaryTerm
    rw [Finset.sum_range_one, pow_zero, one_mul, hpw, mul_comm (c 0) _, Complex.re_ofReal_mul]
    ring
  have hval := heq gHat hg
  rw [heval c₁, heval c₂] at hval
  have hfac_ne : 2 * Complex.normSq (gHat 0) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.normSq_pos.mpr hg0_ne).ne'
  exact mul_left_cancel₀ hfac_ne hval

/-- **Headline Theorem 2a (`rational_prime_finite_hecke_probe_satake_recovery`, resolving the
rational-prime case of `[Ye26b, §8.1 & §8.4(2), pp. 29–30]`)**:
For arbitrary number fields `E₁, E₂`, arbitrary ranks `m₁, m₂`, any good rational prime `p`
(`p ∉ badPrimes`), any degree bound `D` (`deg P_{πᵢ, p} ≤ D`), any `ℓ ≥ 4 * D + 1`, and any `δ > 0`:
there exists an unconditional cyclic family of `ℓ` global finite-order Hecke characters
`ψ : Fin ℓ → CFT.Hecke (⊥ : IntermediateField ℚ ℂ)` unramified at `p` (evaluated purely on
rational primes via `ratHeckeProbeChar` with no place labels) such that for any linked
`PairCorrelationKernel` pairs `(A₁ a, A₁_omit a)` and `(A₂ a, A₂_omit a)` realizing `ψ a` with
`p ∉ omitted` vs `insert p omitted`, equality of **only** the `J = 0` symmetric real-test `(7.21)`
functionals on `(-δ, δ)` (using zero `J ≥ 1` derivatives) derives `(Aᵢ a).overlapResidue =
(Aᵢ_omit a).overlapResidue` and uniquely recovers `inducedSatakePoly π₁ p = inducedSatakePoly π₂ p`. -/
theorem rational_prime_finite_hecke_probe_satake_recovery
    {E₁ E₂ : Type*} [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂]
    {m₁ m₂ : ℕ} (π₁ : GlobalSatakeFamily E₁ m₁) (π₂ : GlobalSatakeFamily E₂ m₂)
    {p : ℕ} (hp : Nat.Prime p)
    (hp₁ : p ∉ π₁.badPrimes) (hp₂ : p ∉ π₂.badPrimes)
    {D ℓ : ℕ}
    (hdeg₁ : (inducedSatakePoly π₁ p).natDegree ≤ D)
    (hdeg₂ : (inducedSatakePoly π₂ p).natDegree ≤ D)
    (hℓ : 4 * D + 1 ≤ ℓ)
    {δ : ℝ} (hδ : 0 < δ) :
    let vp : FinPlace (⊥ : IntermediateField ℚ ℂ) := FinPlace.botEquiv.symm ⟨p, hp⟩
    ∃ (ζ : ℂ) (ψ : Fin ℓ → CFT.Hecke (⊥ : IntermediateField ℚ ℂ)),
      IsPrimitiveRoot ζ ℓ ∧
      (∀ a : Fin ℓ, (ψ a).Unramified vp ∧ ratHeckeProbeChar (ψ a) p = ζ ^ (a : ℕ)) ∧
      ∀ (A₁ A₁_omit A₂ A₂_omit : Fin ℓ → PairCorrelationKernel),
        (∀ a : Fin ℓ,
          p ∉ (A₁ a).omitted ∧ (A₁_omit a).omitted = insert p (A₁ a).omitted ∧
          (∀ q k : ℕ, (A₁ a).groupedCoeff q k = (A₁_omit a).groupedCoeff q k) ∧
          (∀ k : ℕ, 1 ≤ k → (A₁ a).groupedCoeff p k = groupedSatakeTrace π₁ p k) ∧
          (A₁ a).probeChar = ratHeckeProbeChar (ψ a) ∧
          (A₁_omit a).probeChar = ratHeckeProbeChar (ψ a)) →
        (∀ a : Fin ℓ,
          p ∉ (A₂ a).omitted ∧ (A₂_omit a).omitted = insert p (A₂ a).omitted ∧
          (∀ q k : ℕ, (A₂ a).groupedCoeff q k = (A₂_omit a).groupedCoeff q k) ∧
          (∀ k : ℕ, 1 ≤ k → (A₂ a).groupedCoeff p k = groupedSatakeTrace π₂ p k) ∧
          (A₂ a).probeChar = ratHeckeProbeChar (ψ a) ∧
          (A₂_omit a).probeChar = ratHeckeProbeChar (ψ a)) →
        (∀ (a : Fin ℓ) (fHat : ℝ → ℂ), IsAdmissibleRealTest δ fHat →
          yeSecondaryFunctional (fun j => (A₁ a).secondaryConst j) fHat fHat 0 =
            yeSecondaryFunctional (fun j => (A₂ a).secondaryConst j) fHat fHat 0 ∧
          yeSecondaryFunctional (fun j => (A₁_omit a).secondaryConst j) fHat fHat 0 =
            yeSecondaryFunctional (fun j => (A₂_omit a).secondaryConst j) fHat fHat 0) →
        (∀ a : Fin ℓ, (A₁ a).overlapResidue = (A₁_omit a).overlapResidue ∧
          (A₂ a).overlapResidue = (A₂_omit a).overlapResidue) ∧
        inducedSatakePoly π₁ p = inducedSatakePoly π₂ p := by
  let vp : FinPlace (⊥ : IntermediateField ℚ ℂ) := FinPlace.botEquiv.symm ⟨p, hp⟩
  obtain ⟨ζ, ψ, hζ, hψ⟩ := exists_global_hecke_character_probe_family_proof
    (⊥ : IntermediateField ℚ ℂ) vp (by omega : 1 ≤ ℓ)
  have hprobe_p : ∀ a : Fin ℓ, ratHeckeProbeChar (ψ a) p = ζ ^ (a : ℕ) := by
    intro a
    simp only [ratHeckeProbeChar, hp, ↓reduceDIte]
    exact (hψ a).2
  refine ⟨ζ, ψ, hζ, fun a => ⟨(hψ a).1, hprobe_p a⟩,
    fun A₁ A₁_omit A₂ A₂_omit hlink₁ hlink₂ hye0 => ?_⟩
  have homit₁ : ∀ a : Fin ℓ,
      (A₁ a).overlapResidue = (A₁_omit a).overlapResidue ∧
      (A₁ a).secondaryConst 0 - (A₁_omit a).secondaryConst 0 =
        ((Real.log p : ℂ) ^ 2) *
          ∑' k : ℕ, if 1 ≤ k then
            groupedSatakeTrace π₁ p k * (starRingEnd ℂ (ζ ^ (a : ℕ)) / (p : ℂ)) ^ k
          else 0 := by
    intro a
    obtain ⟨hnot, hset, hceq, hcp, hp1, hp2⟩ := hlink₁ a
    have hd := pairCorrelationKernel_prime_omission_diff π₁ (A₁ a) (A₁_omit a) hp hp₁
      hnot hset hceq hcp (hp1.trans hp2.symm)
    rw [hp1, hprobe_p a] at hd
    exact hd
  have homit₂ : ∀ a : Fin ℓ,
      (A₂ a).overlapResidue = (A₂_omit a).overlapResidue ∧
      (A₂ a).secondaryConst 0 - (A₂_omit a).secondaryConst 0 =
        ((Real.log p : ℂ) ^ 2) *
          ∑' k : ℕ, if 1 ≤ k then
            groupedSatakeTrace π₂ p k * (starRingEnd ℂ (ζ ^ (a : ℕ)) / (p : ℂ)) ^ k
          else 0 := by
    intro a
    obtain ⟨hnot, hset, hceq, hcp, hp1, hp2⟩ := hlink₂ a
    have hd := pairCorrelationKernel_prime_omission_diff π₂ (A₂ a) (A₂_omit a) hp hp₂
      hnot hset hceq hcp (hp1.trans hp2.symm)
    rw [hp1, hprobe_p a] at hd
    exact hd
  refine ⟨fun a => ⟨(homit₁ a).1, (homit₂ a).1⟩, ?_⟩
  rw [inducedSatakePoly_eq_eulerFactorPoly, inducedSatakePoly_eq_eulerFactorPoly]
  rw [inducedSatakePoly_eq_eulerFactorPoly] at hdeg₁
  rw [inducedSatakePoly_eq_eulerFactorPoly] at hdeg₂
  refine eulerFactorPoly_eq_of_circle_re_eq
    (pPlaces E₁ p ×ˢ (Finset.univ : Finset (Fin m₁))) (fun u => u.1.f) (fun u => π₁.satake u.1 u.2)
    (pPlaces E₂ p ×ˢ (Finset.univ : Finset (Fin m₂))) (fun u => u.1.f) (fun u => π₂.satake u.1 u.2)
    hp.one_lt
    (fun u _ => u.1.f_pos) ?_ (fun u _ => u.1.f_pos) ?_
    hdeg₁ hdeg₂ hℓ hζ (fun a => ?_)
  · intro u hu
    have hvp : u.1.resPrime.val = p := mem_pPlaces.mp (Finset.mem_product.mp hu).1
    have hlt := π₁.norm_lt_sqrt u.1 u.2 (hvp ▸ hp₁)
    have hnorm : (Ideal.absNorm u.1.asIdeal : ℝ) = (p : ℝ) ^ u.1.f := by
      rw [u.1.absNorm_eq, hvp]; push_cast; rfl
    rwa [hnorm, sqrt_pow_of_nonneg (Nat.cast_nonneg p) u.1.f] at hlt
  · intro u hu
    have hvp : u.1.resPrime.val = p := mem_pPlaces.mp (Finset.mem_product.mp hu).1
    have hlt := π₂.norm_lt_sqrt u.1 u.2 (hvp ▸ hp₂)
    have hnorm : (Ideal.absNorm u.1.asIdeal : ℝ) = (p : ℝ) ^ u.1.f := by
      rw [u.1.absNorm_eq, hvp]; push_cast; rfl
    rwa [hnorm, sqrt_pow_of_nonneg (Nat.cast_nonneg p) u.1.f] at hlt
  · have hre_base : ((A₁ a).secondaryConst 0).re = ((A₂ a).secondaryConst 0).re :=
      extract_j0_re_from_symmetric_yeFunctional hδ (fun fHat hf => (hye0 a fHat hf).1)
    have hre_omit : ((A₁_omit a).secondaryConst 0).re = ((A₂_omit a).secondaryConst 0).re :=
      extract_j0_re_from_symmetric_yeFunctional hδ (fun fHat hf => (hye0 a fHat hf).2)
    have hdiff_re : ((A₁ a).secondaryConst 0 - (A₁_omit a).secondaryConst 0).re =
        ((A₂ a).secondaryConst 0 - (A₂_omit a).secondaryConst 0).re := by
      simp only [Complex.sub_re, hre_base, hre_omit]
    rw [(homit₁ a).2, (homit₂ a).2] at hdiff_re
    have hlog_cast : ((Real.log p : ℂ) ^ 2) = (((Real.log p) ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hlog_cast, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hdiff_re
    have hlog_ne : (Real.log p) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
    have htsum_re := mul_left_cancel₀ hlog_ne hdiff_re
    have heq1 : (∑' k : ℕ, if 1 ≤ k then
        eulerGroupedTrace (pPlaces E₁ p ×ˢ (Finset.univ : Finset (Fin m₁)))
          (fun u => u.1.f) (fun u => π₁.satake u.1 u.2) k *
          (starRingEnd ℂ (ζ ^ (a : ℕ)) / (p : ℂ)) ^ k else 0) =
        (∑' k : ℕ, if 1 ≤ k then
          groupedSatakeTrace π₁ p k * (starRingEnd ℂ (ζ ^ (a : ℕ)) / (p : ℂ)) ^ k else 0) := by
      refine tsum_congr fun k => ?_
      by_cases hk : 1 ≤ k <;> simp [hk, groupedSatakeTrace_eq_eulerGroupedTrace]
    have heq2 : (∑' k : ℕ, if 1 ≤ k then
        eulerGroupedTrace (pPlaces E₂ p ×ˢ (Finset.univ : Finset (Fin m₂)))
          (fun u => u.1.f) (fun u => π₂.satake u.1 u.2) k *
          (starRingEnd ℂ (ζ ^ (a : ℕ)) / (p : ℂ)) ^ k else 0) =
        (∑' k : ℕ, if 1 ≤ k then
          groupedSatakeTrace π₂ p k * (starRingEnd ℂ (ζ ^ (a : ℕ)) / (p : ℂ)) ^ k else 0) := by
      refine tsum_congr fun k => ?_
      by_cases hk : 1 ≤ k <;> simp [hk, groupedSatakeTrace_eq_eulerGroupedTrace]
    rw [heq1, heq2]
    exact htsum_re

/-- **Headline Theorem 2b (`place_resolved_finite_hecke_probe_satake_recovery`, resolving the
number-field place-resolved case of `[Ye26b, §8.1 & §8.4(2), pp. 29–30]`)**:
For any base number field `F : IntermediateField ℚ ℂ` (`[NumberField F]`), arbitrary extensions
`ι₁ : F →+* E₁` and `ι₂ : F →+* E₂`, arbitrary ranks `m₁, m₂`, any good finite place
`v : FinPlace F` (`v.resPrime.val ∉ badPrimes`), any degree bound `D`
(`deg P_{πᵢ / F, v} ≤ D`), any `ℓ ≥ 4 * D + 1`, and any `δ > 0`:
there exists an unconditional cyclic family of `ℓ` global finite-order Hecke characters
`ψ : Fin ℓ → CFT.Hecke F` unramified at `v` such that for any linked `F`-place-resolved
`RelPairCorrelationKernel F` pairs `(A₁ a, A₁_omit a)` and `(A₂ a, A₂_omit a)` realizing
`probeChar w = ((ψ a).euler w : ℂ)` with explicit place-level omission `v ∉ omitted` vs
`insert v omitted` (isolating `v` even above split rational primes), equality of **only** the
`J = 0` symmetric real-test `(7.21)` functionals on `(-δ, δ)` derives `(Aᵢ a).overlapResidue =
(Aᵢ_omit a).overlapResidue` and uniquely recovers
`relInducedSatakePoly ι₁ π₁ v = relInducedSatakePoly ι₂ π₂ v`. -/
theorem place_resolved_finite_hecke_probe_satake_recovery
    (F : IntermediateField ℚ ℂ) [NumberField F]
    {E₁ E₂ : Type*} [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂]
    (ι₁ : F →+* E₁) (ι₂ : F →+* E₂)
    {m₁ m₂ : ℕ} (π₁ : GlobalSatakeFamily E₁ m₁) (π₂ : GlobalSatakeFamily E₂ m₂)
    (v : FinPlace F)
    (hv₁ : v.resPrime.val ∉ π₁.badPrimes) (hv₂ : v.resPrime.val ∉ π₂.badPrimes)
    {D ℓ : ℕ}
    (hdeg₁ : (relInducedSatakePoly ι₁ π₁ v).natDegree ≤ D)
    (hdeg₂ : (relInducedSatakePoly ι₂ π₂ v).natDegree ≤ D)
    (hℓ : 4 * D + 1 ≤ ℓ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ζ : ℂ) (ψ : Fin ℓ → CFT.Hecke F),
      IsPrimitiveRoot ζ ℓ ∧
      (∀ a : Fin ℓ, (ψ a).Unramified v ∧ ((ψ a).euler v : ℂ) = ζ ^ (a : ℕ)) ∧
      ∀ (A₁ A₁_omit A₂ A₂_omit : Fin ℓ → RelPairCorrelationKernel F),
        (∀ a : Fin ℓ,
          v ∉ (A₁ a).omitted ∧ (A₁_omit a).omitted = insert v (A₁ a).omitted ∧
          (∀ (w : FinPlace F) (k : ℕ),
            (A₁ a).relGroupedCoeff w k = (A₁_omit a).relGroupedCoeff w k) ∧
          (∀ k : ℕ, 1 ≤ k → (A₁ a).relGroupedCoeff v k = relGroupedSatakeTrace ι₁ π₁ v k) ∧
          (A₁ a).probeChar = (fun w => ((ψ a).euler w : ℂ)) ∧
          (A₁_omit a).probeChar = (fun w => ((ψ a).euler w : ℂ))) →
        (∀ a : Fin ℓ,
          v ∉ (A₂ a).omitted ∧ (A₂_omit a).omitted = insert v (A₂ a).omitted ∧
          (∀ (w : FinPlace F) (k : ℕ),
            (A₂ a).relGroupedCoeff w k = (A₂_omit a).relGroupedCoeff w k) ∧
          (∀ k : ℕ, 1 ≤ k → (A₂ a).relGroupedCoeff v k = relGroupedSatakeTrace ι₂ π₂ v k) ∧
          (A₂ a).probeChar = (fun w => ((ψ a).euler w : ℂ)) ∧
          (A₂_omit a).probeChar = (fun w => ((ψ a).euler w : ℂ))) →
        (∀ (a : Fin ℓ) (fHat : ℝ → ℂ), IsAdmissibleRealTest δ fHat →
          yeSecondaryFunctional (fun j => (A₁ a).secondaryConst j) fHat fHat 0 =
            yeSecondaryFunctional (fun j => (A₂ a).secondaryConst j) fHat fHat 0 ∧
          yeSecondaryFunctional (fun j => (A₁_omit a).secondaryConst j) fHat fHat 0 =
            yeSecondaryFunctional (fun j => (A₂_omit a).secondaryConst j) fHat fHat 0) →
        (∀ a : Fin ℓ, (A₁ a).overlapResidue = (A₁_omit a).overlapResidue ∧
          (A₂ a).overlapResidue = (A₂_omit a).overlapResidue) ∧
        relInducedSatakePoly ι₁ π₁ v = relInducedSatakePoly ι₂ π₂ v := by
  obtain ⟨ζ, ψ, hζ, hψ⟩ := exists_global_hecke_character_probe_family_proof
    F v (by omega : 1 ≤ ℓ)
  refine ⟨ζ, ψ, hζ, hψ, fun A₁ A₁_omit A₂ A₂_omit hlink₁ hlink₂ hye0 => ?_⟩
  set qNat : ℕ := Ideal.absNorm v.asIdeal
  have hqNat_gt : 1 < qNat := HeightOneSpectrum.one_lt_absNorm v
  have homit₁ : ∀ a : Fin ℓ,
      (A₁ a).overlapResidue = (A₁_omit a).overlapResidue ∧
      (A₁ a).secondaryConst 0 - (A₁_omit a).secondaryConst 0 =
        ((Real.log qNat : ℂ) ^ 2) *
          ∑' k : ℕ, if 1 ≤ k then
            relGroupedSatakeTrace ι₁ π₁ v k * (starRingEnd ℂ (ζ ^ (a : ℕ)) / (qNat : ℂ)) ^ k
          else 0 := by
    intro a
    obtain ⟨hnot, hset, hceq, hcv, hp1, hp2⟩ := hlink₁ a
    have hd := relPairCorrelationKernel_place_omission_diff ι₁ π₁ (A₁ a) (A₁_omit a) v hv₁
      hnot hset hceq hcv (hp1.trans hp2.symm)
    have hpv : (A₁ a).probeChar v = ζ ^ (a : ℕ) := by
      rw [hp1]
      exact (hψ a).2
    rw [hpv] at hd
    exact hd
  have homit₂ : ∀ a : Fin ℓ,
      (A₂ a).overlapResidue = (A₂_omit a).overlapResidue ∧
      (A₂ a).secondaryConst 0 - (A₂_omit a).secondaryConst 0 =
        ((Real.log qNat : ℂ) ^ 2) *
          ∑' k : ℕ, if 1 ≤ k then
            relGroupedSatakeTrace ι₂ π₂ v k * (starRingEnd ℂ (ζ ^ (a : ℕ)) / (qNat : ℂ)) ^ k
          else 0 := by
    intro a
    obtain ⟨hnot, hset, hceq, hcv, hp1, hp2⟩ := hlink₂ a
    have hd := relPairCorrelationKernel_place_omission_diff ι₂ π₂ (A₂ a) (A₂_omit a) v hv₂
      hnot hset hceq hcv (hp1.trans hp2.symm)
    have hpv : (A₂ a).probeChar v = ζ ^ (a : ℕ) := by
      rw [hp1]
      exact (hψ a).2
    rw [hpv] at hd
    exact hd
  refine ⟨fun a => ⟨(homit₁ a).1, (homit₂ a).1⟩, ?_⟩
  obtain ⟨hf₁, hα₁⟩ := relInducedSatakePoly_bounds ι₁ π₁ v hv₁
  obtain ⟨hf₂, hα₂⟩ := relInducedSatakePoly_bounds ι₂ π₂ v hv₂
  rw [relInducedSatakePoly_eq_eulerFactorPoly, relInducedSatakePoly_eq_eulerFactorPoly]
  rw [relInducedSatakePoly_eq_eulerFactorPoly] at hdeg₁
  rw [relInducedSatakePoly_eq_eulerFactorPoly] at hdeg₂
  refine eulerFactorPoly_eq_of_circle_re_eq
    (overPlaces ι₁ ({v} : Finset (FinPlace F)) ×ˢ (Finset.univ : Finset (Fin m₁)))
    (fun u => u.1.relF ι₁) (fun u => π₁.satake u.1 u.2)
    (overPlaces ι₂ ({v} : Finset (FinPlace F)) ×ˢ (Finset.univ : Finset (Fin m₂)))
    (fun u => u.1.relF ι₂) (fun u => π₂.satake u.1 u.2)
    hqNat_gt hf₁ hα₁ hf₂ hα₂ hdeg₁ hdeg₂ hℓ hζ (fun a => ?_)
  have hre_base : ((A₁ a).secondaryConst 0).re = ((A₂ a).secondaryConst 0).re :=
    extract_j0_re_from_symmetric_yeFunctional hδ (fun fHat hf => (hye0 a fHat hf).1)
  have hre_omit : ((A₁_omit a).secondaryConst 0).re = ((A₂_omit a).secondaryConst 0).re :=
    extract_j0_re_from_symmetric_yeFunctional hδ (fun fHat hf => (hye0 a fHat hf).2)
  have hdiff_re : ((A₁ a).secondaryConst 0 - (A₁_omit a).secondaryConst 0).re =
      ((A₂ a).secondaryConst 0 - (A₂_omit a).secondaryConst 0).re := by
    simp only [Complex.sub_re, hre_base, hre_omit]
  rw [(homit₁ a).2, (homit₂ a).2] at hdiff_re
  have hlog_cast : ((Real.log qNat : ℂ) ^ 2) = (((Real.log qNat) ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hlog_cast, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hdiff_re
  have hlog_ne : (Real.log qNat) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Real.log_pos (by exact_mod_cast hqNat_gt)).ne'
  have htsum_re := mul_left_cancel₀ hlog_ne hdiff_re
  have heq1 : (∑' k : ℕ, if 1 ≤ k then
      eulerGroupedTrace
        (overPlaces ι₁ ({v} : Finset (FinPlace F)) ×ˢ (Finset.univ : Finset (Fin m₁)))
        (fun u => u.1.relF ι₁) (fun u => π₁.satake u.1 u.2) k *
        (starRingEnd ℂ (ζ ^ (a : ℕ)) / (qNat : ℂ)) ^ k else 0) =
      (∑' k : ℕ, if 1 ≤ k then
        relGroupedSatakeTrace ι₁ π₁ v k * (starRingEnd ℂ (ζ ^ (a : ℕ)) / (qNat : ℂ)) ^ k
      else 0) := by
    refine tsum_congr fun k => ?_
    by_cases hk : 1 ≤ k <;> simp [hk, relGroupedSatakeTrace_eq_eulerGroupedTrace]
  have heq2 : (∑' k : ℕ, if 1 ≤ k then
      eulerGroupedTrace
        (overPlaces ι₂ ({v} : Finset (FinPlace F)) ×ˢ (Finset.univ : Finset (Fin m₂)))
        (fun u => u.1.relF ι₂) (fun u => π₂.satake u.1 u.2) k *
        (starRingEnd ℂ (ζ ^ (a : ℕ)) / (qNat : ℂ)) ^ k else 0) =
      (∑' k : ℕ, if 1 ≤ k then
        relGroupedSatakeTrace ι₂ π₂ v k * (starRingEnd ℂ (ζ ^ (a : ℕ)) / (qNat : ℂ)) ^ k
      else 0) := by
    refine tsum_congr fun k => ?_
    by_cases hk : 1 ≤ k <;> simp [hk, relGroupedSatakeTrace_eq_eulerGroupedTrace]
  rw [heq1, heq2]
  exact htsum_re

end TruthMines.FunctorialityProbeInjectivity
