import TruthMines.Frontier
import TruthMines.YauMinimalHypersurfaceEigenvalue.AsymmetricSpectralPinchingAndCliffordRigidity

/-!
# Named Questions and Frontier for Yau's First Eigenvalue Conjecture on Minimal Hypersurfaces

Registers the general open **Yau First Eigenvalue Conjecture** (S.-T. Yau 1982, Problem 100:
`λ₁(Σ^m) = m` for every closed connected embedded minimal hypersurface `Σ^m ⊂ S^{m+1}`) as the sole
`@[open_question]` declaration, together with seven pure-kernel settled propositions spanning
unconditional asymmetric 3-vector Rayleigh-Bochner-Weingarten pinching on
`EmbeddedMinimalSphereHypersurface m`, concrete Clifford hypersurface `Σ_{1, m-1}` realizations of
all focal-tube/third-order models across every dimension `m ≥ 2`, telescoping focal-tube radial
traces, harmonic two-jet/three-jet Kato algebra, and conditional two-domain Bochner-Reilly bounds,
in relation to H. I. Choi and A. N. Wang (*J. Diff. Geom.* 18, 1983), J. Duncan, Y. Sire, and
J. Spruck (*IMRN* 2024), A. Jiménez, C. Tapia Chinchay, and H. Zhou (*Rev. Mat. Iberoam.* 42, 2026),
Y. Zhao (`arXiv:2603.20890v2`, March 2026), J. Yu (`arXiv:2606.10962v2`, June 2026), Ruihan Chen
(`arXiv:2611.26893v2`, December 2026), and Lingzhong Zeng (`arXiv:2508.06123v1`, August 2025):

* **Open frontier conjecture (`@[open_question]`)**:
  - `YauMinimalHypersurfaceFirstEigenvalueConjecture`: Yau's 1982 First Eigenvalue Conjecture
    `λ₁(Σ^m) = m` across **general** (variable-`|A|`) closed connected embedded `C²` minimal
    hypersurfaces `Σ^m ⊂ S^{m+1}`.
    *Literature status notes*:
    1. Under constant scalar curvature `R = m (m - 1) - |A|²` (equivalently constant `|A|²` by the
       Gauss equation), Ruihan Chen (`arXiv:2611.26893v2`, Dec 4, 2026) proves `λ₁(Σ^m) = m` via
       spherical single-layer potentials and heat-kernel bounds, and in Section 7 (Proposition 7.1)
       establishes variable-`|A|` pinching under the symmetric operator-norm bound
       `2 max_Σ ‖A‖_op² ≤ m`.
    2. Lingzhong Zeng (`arXiv:2508.06123v1`, Aug 8, 2025) is **not** accepted as a resolution of
       Yau's conjecture: in §8.2 (proof of Theorem 1.1), Zeng computes the Rayleigh-quotient limit
       `lim_{β → ∞} R[u_β] = R[x_i] = n` of a specific test family and invalidly equates the
       Rayleigh quotient `R[u*] = n` of a single function with the global variational infimum
       `λ₁ = inf R` (which yields only Takahashi's upper bound `λ₁ ≤ n`); moreover, in §9.1 (Remark
       after Theorem 9.1), Zeng asserts that `λ₁(Σ^n) = n` forces `|A| ≡ 0` (total geodesicity),
       which is directly refuted for every `m ≥ 2` by the Clifford minimal hypersurface
       `Σ_{1, m-1} ⊂ S^{m+1}` (`zeng_rigidity_claim_refuted_by_clifford`, where `λ₁ = m` while
       `|A|² ≡ m ≥ 2 > 0`).
* **Settled unconditional advances, concrete Clifford realizations, conditional PDE-model bounds,
  and methodological barriers**:
  1. `AsymmetricRayleighWeingartenPinchingAndCliffordInclusion` (**unconditional advance over
     Ruihan Chen `arXiv:2611.26893v2`, Section 7 Proposition 7.1, directly on
     `EmbeddedMinimalSphereHypersurface m` & `SmoothMinimalHypersurfaceSpectralGeometry m`**):
     replaces Chen's 2-vector trial field `∇_Σ f - a f X` with a centered 3-vector trial field
     `U = ∇_Σ f - a (f X) - b (f ν - c_ν)` (`c_ν = (1 / Vol(Σ)) ∫_Σ f ν`), proves all Gauss-Weingarten,
     Clairaut-Codazzi, and Bochner tangential-divergence identities from first-principles `HasDerivAt`
     calculus (assuming only `∫_Σ div_Σ W = 0` and scalar Rayleigh-Ritz `λ₁ ∫_Σ u² ≤ ∫_Σ |∇_Σ u|²`),
     reduces the symmetric penalty `2 max(km², kp²)` to `asymmetricRWBound m λ km kp` (an eightfold
     gain `(1 / 4) kp²` at `km = 0`), places **every** Clifford principal-curvature profile
     `Σ_{p, m-p}` (`1 ≤ p ≤ m - 1`, `m ≥ 3`) strictly inside the variable-curvature Yau pinching
     domain (whereas Chen's `2 max(km², kp²) ≤ m` fails on `p = 1`), and improves higher-eigenvalue
     lower bounds on `Σ_{1, m-1}`-pinched hypersurfaces from Chen's constant `4` to linear growth
     `λ ≥ (3 / 2) m + 1` (and `≥ (7 m² - 4 m - 4) / (4 (m - 1))` on `V_X^⊥ ∩ V_ν^⊥`).
  2. `CliffordMinimalHypersurfaceModelsAndZengCounterexample` (**unconditional concrete `C²`/`C³`
     geometry & non-vacuity across all `m ≥ 2`**): constructs `cliffordMinimalHypersurface m hm`
     (`Σ_{1, m-1} ⊂ S^{m+1}`), proves `|A|² ≡ m > 0` (refuting Zeng `arXiv:2508.06123v1` §9.1 Remark),
     proves non-vacuity of `SecondOrderReillyTubeModel m`,
     `FocalTubeTwoDomainThreeJetSliceProfile m`, and `TwoDomainThirdOrderMinimalModel m`, and
     verifies `sharpenedGeneralMinimalEigenvalueBound` on the Clifford instance.
  3. `TelescopingFocalTubeTraceImprovementOverZhao` (**unconditional**): degree-four telescoping
     focal-tube radial trace theorem `< (45 / 53) * zhaoTubeTraceConst m Λ` over Y. Zhao
     (`arXiv:2603.20890v2`, Proposition 2.2).
  4. `SharpenedSecondOrderReillyKatoImprovementOverYu` (**conditional on `SecondOrderReillyTubeModel`
     + unconditional algebraic improvement**): strictly improves J. Yu (`arXiv:2606.10962v2`,
     Theorem 1.2) by at least `9 (m + 1) / (8 m) > 1` on `λ₁ - m / 2`.
  5. `SecondOrderReillyKatoQuadraticCurvatureBarrier` (**unconditional 1D ODE barriers**): sharp
     `O(m² / Λ²)` exponential and polynomial focal-horizon witnesses for both constant-coefficient
     and variable-coefficient Riccati hypotheses in `SecondOrderReillyTubeModel`.
  6. `SimultaneousThirdOrderEigenvalueImprovementOverZhaoAndYu` (**conditional on
     `TwoDomainThirdOrderMinimalModel` + unconditional closed-form domination**): simultaneously
     improves Zhao's Theorem 1.1, Zhao's Eq. (68) (`zhaoEq68EigenvalueBound`), and Yu's Theorem 1.2.
  7. `SharpenedConstantCurvatureChernGapAndSteklovBound` (**conditional local Bochner-Reilly &
     Steklov bounds + unconditional constant comparisons**): sharpens Zhao's local third-order
     Bochner-Reilly constant to `c_m^⋆ > 71 / 1000` (`c_4^⋆ > 3 / 40`) and Steklov energy constant
     `0 < sharpenedConstantCurvEnergyConst m < zhaoConstantCurvEnergyConst m` (`arXiv:2603.20890v2`,
     Theorem 1.2, Lemma 5.1 & Theorem 1.4).
-/

set_option autoImplicit false

namespace TruthMines.YauMinimalHypersurfaceEigenvalue

open scoped BigOperators

/-! ## Section 1: Open Frontier Conjecture -/

/-- **Yau's First Eigenvalue Conjecture (S.-T. Yau 1982, Problem 100)**:
For every dimension `m ≥ 2` and every general (variable-`|A|`) closed connected embedded minimal
hypersurface `Σ^m ⊂ S^{m+1}` (`S : EmbeddedMinimalSphereHypersurface m`), every nonconstant `C²`
eigenfunction `f` on `Σ^m` (`Δ_Σ f + λ f = 0` on `Σ^m` with `λ > 0`) satisfies `(m : ℝ) ≤ λ`
(so that together with `takahashi_coordinate_eigenvalue_identity`, `λ₁(Σ^m) = m`).
Note: under constant scalar curvature `R = m (m - 1) - |A|²` (equivalently constant `|A|²`),
Ruihan Chen (`arXiv:2611.26893v2`) proves `λ₁(Σ^m) = m`; the general variable-`|A|` conjecture
remains open. -/
@[open_question, search_keys "Yau first eigenvalue conjecture" "embedded minimal hypersurface unit sphere" "2603.20890" "2606.10962" "2611.26893" "Choi Wang minimal hypersurface"]
def YauMinimalHypersurfaceFirstEigenvalueConjecture : Prop :=
  ∀ (m : ℕ) (S : EmbeddedMinimalSphereHypersurface m)
    (f : TwiceDiffAmbientFunction (m + 2)) (lam : ℝ),
    0 < lam →
    (∃ x y : Fin (m + 2) → ℝ,
      vecNormSq x = 1 ∧ S.Phi.val x = 0 ∧
      vecNormSq y = 1 ∧ S.Phi.val y = 0 ∧ f.val x ≠ f.val y) →
    (∀ x : Fin (m + 2) → ℝ,
      vecNormSq x = 1 → S.Phi.val x = 0 →
      minimalSurfaceLaplaceBeltrami S.Phi f x + lam * f.val x = 0) →
    (m : ℝ) ≤ lam

/-! ## Section 2: Settled Pure-Kernel Advances, Concrete Models, and Methodological Barriers -/

/-- **Unconditional Asymmetric 3-Vector Rayleigh-Bochner-Weingarten Pinching, Strict Domination Over
Ruihan Chen (`arXiv:2611.26893v2`, Section 7 Proposition 7.1), Full Clifford Profile Inclusion, and
Linear Higher-Eigenvalue Growth**:
1. Strict domination over Chen's symmetric penalty `2 max(km², kp²)` whenever `km ≠ kp`, with
   eightfold one-sided reduction `asymmetricRWBound m λ 0 kp = (1 / 4) kp²`.
2. Unconditional pointwise tangential-divergence differential inequality directly on
   `S : EmbeddedMinimalSphereHypersurface m` (zero integral axioms).
3. First-principles variable-curvature Yau first-eigenvalue pinching (`G.lamOne = m`) and
   multiplicity rigidity (`ker(-Δ_Σ - m) = V_X`) on `SmoothMinimalHypersurfaceSpectralGeometry m`
   whenever `asymmetricRWBound m (m / 2) km kp ≤ m`.
4. Every Clifford principal-curvature profile `Σ_{p, m-p}` (`1 ≤ p ≤ m - 1`, `m ≥ 3`) lies strictly
   inside the asymmetric pinching domain with margin `≥ (m² - 4) / (4 (m - 1)) > 0`, whereas Chen's
   `2 max(km², kp²) ≤ m` fails on `p = 1`.
5. Linear higher-eigenvalue growth `λ ≥ (3 / 2) m + 1` (strict for `m ≥ 3`) under Clifford
   `Σ_{1, m-1}` curvature bounds, improving Chen's dimension-independent constant `4`. -/
def AsymmetricRayleighWeingartenPinchingAndCliffordInclusion : Prop :=
  (∀ m : ℕ,
    (∀ (lam k : ℝ), 0 ≤ k → asymmetricRWBound m lam k k = 2 * k ^ 2) ∧
    (∀ (lam km kp : ℝ), 0 < lam → 0 ≤ km → 0 ≤ kp → km ≠ kp →
      asymmetricRWBound m lam km kp < 2 * max (km ^ 2) (kp ^ 2)) ∧
    (∀ (lam kp : ℝ), 0 ≤ kp → asymmetricRWBound m lam 0 kp = (1 / 4 : ℝ) * kp ^ 2)) ∧
  (∀ (m : ℕ) (G : SmoothMinimalHypersurfaceSpectralGeometry m) (km kp : ℝ),
    0 ≤ km → 0 ≤ kp → (m : ℝ) / 2 < G.lamOne →
    asymmetricRWBound m ((m : ℝ) / 2) km kp ≤ (m : ℝ) →
    (∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → G.S.Phi.val x = 0 →
      ∀ u : Fin (m + 2) → ℝ,
        -km * vecNormSq (fun i => ∑ j : Fin (m + 2),
          tangentialProjectorEntry G.S.Phi x i j * u j) ≤
        ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          u i * shapeOperatorEntry G.S.Phi x i j * u j) →
    (∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → G.S.Phi.val x = 0 →
      ∀ u : Fin (m + 2) → ℝ,
        (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          u i * shapeOperatorEntry G.S.Phi x i j * u j) ≤
        kp * vecNormSq (fun i => ∑ j : Fin (m + 2),
          tangentialProjectorEntry G.S.Phi x i j * u j)) →
    ((∃ f1 : ThriceDiffAmbientFunction (m + 2),
        (∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → G.S.Phi.val x = 0 →
          minimalSurfaceLaplaceBeltrami G.S.Phi f1.toTwiceDiffAmbientFunction x +
            G.lamOne * f1.toTwiceDiffAmbientFunction.val x = 0) ∧
        0 < G.surf.eval
          (fun p : G.S.carrier => (f1.toTwiceDiffAmbientFunction.val p.1) ^ 2)
          (cont_sq (cont_carrier_val G.S f1.toTwiceDiffAmbientFunction))) →
      G.lamOne = (m : ℝ))) ∧
  (∀ (m : ℕ), 3 ≤ m →
    (∀ p : ℕ, 1 ≤ p → p ≤ m - 1 →
      let km := Real.sqrt (((m : ℝ) - (p : ℝ)) / (p : ℝ))
      let kp := Real.sqrt ((p : ℝ) / ((m : ℝ) - (p : ℝ)))
      asymmetricRWBound m ((m : ℝ) / 2) km kp ≤
        (m : ℝ) - ((m : ℝ) ^ 2 - 4) / (4 * ((m : ℝ) - 1)) ∧
      (m : ℝ) - ((m : ℝ) ^ 2 - 4) / (4 * ((m : ℝ) - 1)) < (m : ℝ)) ∧
    ((m : ℝ) <
      2 * max ((Real.sqrt ((m : ℝ) - 1)) ^ 2) ((1 / Real.sqrt ((m : ℝ) - 1)) ^ 2))) ∧
  (∀ (m : ℕ) (G : SmoothMinimalHypersurfaceSpectralGeometry m),
    G.lamOne = (m : ℝ) →
    ∀ (f3 : ThriceDiffAmbientFunction (m + 2)) (lam : ℝ),
      (m : ℝ) ≤ lam →
      (∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → G.S.Phi.val x = 0 →
        minimalSurfaceLaplaceBeltrami G.S.Phi f3.toTwiceDiffAmbientFunction x +
          lam * f3.toTwiceDiffAmbientFunction.val x = 0) →
      0 < G.surf.eval
        (fun p : G.S.carrier => (f3.toTwiceDiffAmbientFunction.val p.1) ^ 2)
        (cont_sq (cont_carrier_val G.S f3.toTwiceDiffAmbientFunction)) →
      (∀ i : Fin (m + 2),
        G.surf.eval (fun p : G.S.carrier => f3.toTwiceDiffAmbientFunction.val p.1 * p.1 i)
          (cont_mul (cont_carrier_val G.S f3.toTwiceDiffAmbientFunction)
            (cont_carrier_coord G.S i)) = 0) →
      (∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → G.S.Phi.val x = 0 →
        ∀ u : Fin (m + 2) → ℝ,
          -(Real.sqrt ((m : ℝ) - 1)) * vecNormSq (fun i => ∑ j : Fin (m + 2),
            tangentialProjectorEntry G.S.Phi x i j * u j) ≤
          ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
            u i * shapeOperatorEntry G.S.Phi x i j * u j) →
      (∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → G.S.Phi.val x = 0 →
        ∀ u : Fin (m + 2) → ℝ,
          (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
            u i * shapeOperatorEntry G.S.Phi x i j * u j) ≤
          (1 / Real.sqrt ((m : ℝ) - 1)) * vecNormSq (fun i => ∑ j : Fin (m + 2),
            tangentialProjectorEntry G.S.Phi x i j * u j)) →
      (3 / 2 : ℝ) * (m : ℝ) + 1 ≤ lam ∧ (3 ≤ m → (3 / 2 : ℝ) * (m : ℝ) + 1 < lam))

theorem asymmetricRayleighWeingartenPinchingAndCliffordInclusion_proved :
    AsymmetricRayleighWeingartenPinchingAndCliffordInclusion :=
  ⟨fun m =>
    let ⟨h1, h2, h3⟩ := asymmetricRWBound_strict_domination_over_chen m
    ⟨fun _ _ hk => h1 hk, fun _ _ _ hlam hkm hkp hne => h2 hlam hkm hkp hne, fun _ _ hkp => h3 hkp⟩,
   fun _ G _ _ hkm hkp hcw hp hlo hhi =>
    (asymmetric_variableCurvature_yau_pinching G hkm hkp hcw hp hlo hhi).1,
   fun _ hm => clifford_profiles_strictly_inside_asymmetric_pinching hm,
   fun _ G h1 f3 _ hge heig hpos horth hlo hhi =>
    (asymmetric_higher_eigenvalue_linear_growth G h1 f3 hge heig hpos horth hlo hhi).1⟩

/-- **Concrete Clifford Minimal Hypersurface `Σ_{1, m-1}`, Non-Vacuity of All Second-Order &
Third-Order Focal-Tube Models (`m ≥ 2`), and Counterexample to Lingzhong Zeng (`arXiv:2508.06123v1`,
§9.1 Remark)**:
Across every dimension `m ≥ 2`:
1. `cliffordMinimalHypersurface m hm : EmbeddedMinimalSphereHypersurface m` satisfies
   `Δ_Σ x_a + m x_a = 0` and `|A|² ≡ m ≥ 2 > 0`, refuting Zeng's §9.1 Remark that `λ₁(Σ^m) = m`
   forces `|A| ≡ 0`.
2. `SecondOrderReillyTubeModel m`, `FocalTubeTwoDomainThreeJetSliceProfile m`, and
   `TwoDomainThirdOrderMinimalModel m` are all concretely inhabited over
   `(cliffordMinimalHypersurface m hm).carrier`, and the Clifford model satisfies
   `sharpenedGeneralMinimalEigenvalueBound m √m √m ≤ m`. -/
def CliffordMinimalHypersurfaceModelsAndZengCounterexample : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m),
    (∃ S : EmbeddedMinimalSphereHypersurface m,
      (∀ (a : Fin (m + 2)) (x : Fin (m + 2) → ℝ),
        minimalSurfaceLaplaceBeltrami S.Phi (ambientCoordFunction a) x +
          (m : ℝ) * (ambientCoordFunction a).val x = 0) ∧
      (∃ x : Fin (m + 2) → ℝ, vecNormSq x = 1 ∧ S.Phi.val x = 0) ∧
      (∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → S.Phi.val x = 0 →
        shapeOperatorFrobSq S.Phi x = (m : ℝ) ∧ 0 < shapeOperatorFrobSq S.Phi x)) ∧
    Nonempty (SecondOrderReillyTubeModel m) ∧
    Nonempty
      (FocalTubeTwoDomainThreeJetSliceProfile m (cliffordMinimalHypersurface m hm).carrier
        (Real.sqrt (m : ℝ))
        (cliffordModelBoundaryTrace m)
        (cliffordModelHessEnergy m)
        (cliffordModelThirdJetEnergy m)
        (cliffordModelDirichletEnergy m)) ∧
    Nonempty (TwoDomainThirdOrderMinimalModel m (cliffordMinimalHypersurface m hm).carrier) ∧
    sharpenedGeneralMinimalEigenvalueBound m (Real.sqrt (m : ℝ)) (Real.sqrt (m : ℝ)) ≤
      (cliffordTwoDomainThirdOrderModel m hm).lamOne

theorem cliffordMinimalHypersurfaceModelsAndZengCounterexample_proved :
    CliffordMinimalHypersurfaceModelsAndZengCounterexample :=
  fun m hm =>
    ⟨zeng_rigidity_claim_refuted_by_clifford hm,
     secondOrderReillyTubeModel_nonempty hm,
     ⟨cliffordFocalTubeSliceProfile m hm⟩,
     twoDomainThirdOrderMinimalModel_nonempty hm,
     clifford_model_satisfies_sharpened_thirdOrder_bound hm⟩

/-- **Degree-Four Telescoping Focal-Tube Radial Trace Theorem and Strict `45 / 53` Factor
Improvement Over Y. Zhao (`arXiv:2603.20890v2`, Proposition 2.2)**:
Across every dimension `m ≥ 2` and curvature bound `Λ ≥ √m` (`0 ≤ Λ`, `m ≤ Λ²`), the degree-four
telescoping cutoff proves the universal focal-tube radial trace inequality
`Φ(0) ≤ C_{tele}(m, Λ) * I_Φ(d₀) + I_G(d₀)` and satisfies the exact dimension-only envelope
`C_{tele}(m, Λ) ≤ sharpTelescopingSlope m * Λ` and strict universal improvement
`0 < C_{tele}(m, Λ) < (45 / 53) * zhaoTubeTraceConst m Λ < zhaoTubeTraceConst m Λ`. -/
def TelescopingFocalTubeTraceImprovementOverZhao : Prop :=
  (∀ (m : ℕ), 2 ≤ m →
    ∀ (Lam dzero : ℝ), 0 ≤ Lam → 0 ≤ dzero →
      parallelTubeFactor m Lam dzero = 0 →
      (∀ r ∈ Set.Ioo (0 : ℝ) dzero, 0 ≤ Real.sin r) →
      (∀ r ∈ Set.Ioo (0 : ℝ) dzero, 0 < parallelTubeFactor m Lam r) →
      ∀ (Phi Phi' IPhi IG G : ℝ → ℝ),
        (∀ r ∈ Set.Ioo (0 : ℝ) dzero, 0 ≤ Phi r) →
        (∀ r ∈ Set.Ioo (0 : ℝ) dzero, 0 ≤ G r) →
        (∀ r ∈ Set.Icc (0 : ℝ) dzero, HasDerivAt Phi (Phi' r) r) →
        (∀ r ∈ Set.Icc (0 : ℝ) dzero, HasDerivAt IPhi (Phi r) r) →
        (∀ r ∈ Set.Icc (0 : ℝ) dzero, HasDerivAt IG (G r) r) →
        IPhi 0 = 0 → IG 0 = 0 →
        (∀ r ∈ Set.Ioo (0 : ℝ) dzero,
          -Phi' r ≤ G r +
            ((((m : ℝ) + Lam ^ 2) * Real.sin r) / parallelTubeFactor m Lam r) * Phi r) →
        Phi 0 ≤ telescopingTubeTraceConst m Lam * IPhi dzero + IG dzero) ∧
  (∀ (m : ℕ), 2 ≤ m →
    ∀ (Lam : ℝ), 0 ≤ Lam → (m : ℝ) ≤ Lam ^ 2 →
      0 < telescopingTubeTraceConst m Lam ∧
      telescopingTubeTraceConst m Lam ≤ sharpTelescopingSlope m * Lam ∧
      telescopingTubeTraceConst m Lam < (45 / 53 : ℝ) * zhaoTubeTraceConst m Lam ∧
      telescopingTubeTraceConst m Lam < zhaoTubeTraceConst m Lam)

theorem telescopingFocalTubeTraceImprovementOverZhao_proved :
    TelescopingFocalTubeTraceImprovementOverZhao :=
  ⟨fun _ hm _ _ hLam hd0 hpsi0 hsin hpsi Phi Phi' IPhi IG G hP hG hdP hdIP hdIG hIP0 hIG0 hode =>
    sharpened_focal_tube_trace_theorem hm hLam hd0 hpsi0 hsin hpsi
      Phi Phi' IPhi IG G hP hG hdP hdIP hdIG hIP0 hIG0 hode,
   fun _ hm _ hLam hsim =>
    let ⟨hp, h45, hlt⟩ := telescopingTubeTraceConst_lt_zhaoTubeTraceConst hm hLam hsim
    ⟨hp, telescopingTubeTraceConst_le_sharpTelescopingSlope hm hLam hsim, h45, hlt⟩⟩

/-- **Sharpened Second-Order Reilly-Bochner-Kato Eigenvalue Bounds Strictly Improving
J. Yu (`arXiv:2606.10962v2`, June 2026, Theorem 1.2)**:
Combines ambient `(m + 1)`-dimensional harmonic two-jet Kato (`traceFreeSymm_matVec_normSq_bound`)
with variationally sharp slicewise Cauchy-Schwarz (`1 / 3 > 8 / 27`) and polynomial ODE integration
by parts to prove `λ₁ ≥ m / 2 + m (m + 1) / (24 (√(Λ² + 2 λ₁) + Λ)²)` (strictly exceeding Yu's
Theorem 1.2 by at least the factor `9 (m + 1) / (8 m) > 1` on `λ₁ - m / 2` for all `m ≥ 2`,
`Λ ≥ 0`, `0 < λ₁ ≤ m`) as well as the full-focal-tube telescoping-Riccati bound
`λ₁ ≥ m / 2 + m (m + 1) / (6 (C_{tele}(m, Λ) + 4 λ₁ d₀)²)`. -/
def SharpenedSecondOrderReillyKatoImprovementOverYu : Prop :=
  (∀ (m : ℕ) (mdl : SecondOrderReillyTubeModel m) (Lam : ℝ) (etaSecond : ℝ → ℝ),
    0 ≤ Lam → 0 < mdl.lamOne →
    (∀ t ∈ Set.Icc (0 : ℝ) mdl.tau, HasDerivAt mdl.etaDeriv (etaSecond t) t) →
    (∀ t ∈ Set.Ioo (0 : ℝ) mdl.tau, 0 ≤ etaSecond t) →
    (∀ t ∈ Set.Ioo (0 : ℝ) mdl.tau,
      etaSecond t + 2 * Lam * mdl.etaDeriv t ≤ 4 * mdl.lamOne * mdl.eta 0) →
    1 / (Real.sqrt (Lam ^ 2 + 2 * mdl.lamOne) + Lam) ≤ mdl.tau →
    sharpenedSecondOrderConstantTubeBound m Lam mdl.lamOne ≤ mdl.lamOne) ∧
  (∀ (m : ℕ) (Lam lamOne : ℝ),
    2 ≤ m → 0 ≤ Lam → 0 < lamOne → lamOne ≤ (m : ℝ) →
    yuSecondOrderLowerBound m Lam < sharpenedSecondOrderConstantTubeBound m Lam lamOne ∧
    (9 * ((m : ℝ) + 1)) / (8 * (m : ℝ)) * (yuSecondOrderLowerBound m Lam - (m : ℝ) / 2) ≤
      sharpenedSecondOrderConstantTubeBound m Lam lamOne - (m : ℝ) / 2) ∧
  (∀ (m : ℕ) (mdl : SecondOrderReillyTubeModel m) (Lam : ℝ) (etaSecond : ℝ → ℝ),
    0 ≤ Lam → 0 ≤ mdl.lamOne →
    parallelTubeFactor m Lam mdl.tau = 0 →
    (∀ r ∈ Set.Ioo (0 : ℝ) mdl.tau, 0 ≤ Real.sin r) →
    (∀ r ∈ Set.Ioo (0 : ℝ) mdl.tau, 0 < parallelTubeFactor m Lam r) →
    (∀ t ∈ Set.Icc (0 : ℝ) mdl.tau, HasDerivAt mdl.etaDeriv (etaSecond t) t) →
    (∀ t ∈ Set.Ioo (0 : ℝ) mdl.tau, 0 ≤ etaSecond t) →
    (∀ t ∈ Set.Ioo (0 : ℝ) mdl.tau,
      etaSecond t ≤ 4 * mdl.lamOne * mdl.eta 0 +
        ((((m : ℝ) + Lam ^ 2) * Real.sin t) / parallelTubeFactor m Lam t) * (-mdl.etaDeriv t)) →
    sharpenedSecondOrderTelescopingBound m Lam mdl.lamOne mdl.tau ≤ mdl.lamOne)

theorem sharpenedSecondOrderReillyKatoImprovementOverYu_proved :
    SharpenedSecondOrderReillyKatoImprovementOverYu :=
  ⟨fun _ mdl _ etaSecond hLam hlam hd hc hode htau =>
    (secondOrder_constantTube_kato_eigenvalue_bound mdl hLam hlam etaSecond hd hc hode htau).2,
   fun _ _ _ hm hLam hlam hTak =>
    secondOrder_strictly_improves_yu hm hLam hlam hTak,
   fun _ mdl _ etaSecond hLam hlam hpsi0 hsin hpsi hd hc hode =>
    (secondOrder_telescopingRiccati_kato_eigenvalue_bound
      mdl hLam hlam hpsi0 hsin hpsi etaSecond hd hc hode).2⟩

/-- **Methodological `O(m² / Λ²)` 1D Focal-Tube ODE Barriers (Both Constant-Coefficient and
Variable-Coefficient Riccati Hypotheses in `SecondOrderReillyTubeModel`)**:
1. Constant-coefficient tube ODE barrier: for every `m ≥ 2`, `Λ > 0`, `τ > 0`, explicit exponential
   boundary-layer profiles satisfy `SecondOrderReillyTubeModel m`, `η''(t) + 2 Λ η'(t) = 0`
   (`η''(t) > 0`), and exact slicewise Kato equality with `λ₁ = m / 2 + m (m + 1) / (8 Λ²)`.
2. Variable-coefficient Riccati focal-horizon barrier: on every Howard focal radius `dzero > 0`
   (`parallelTubeFactor m Lam dzero = 0`, `sin r ≥ 0` and `parallelTubeFactor m Lam r > 0` on
   `(0, dzero)`), explicit polynomial profiles `η(t) = 1 - t / dzero` satisfy
   `SecondOrderReillyTubeModel m`, convexity `0 ≤ η''(t)`, exact slicewise Kato equality, **and the
   full variable-coefficient Riccati differential inequality `hRiccatiOde`** on `(0, dzero)` with
   `λ₁ = m / 2 + m (m + 1) dzero² / 6 ≤ m / 2 + m² (m + 1) / (6 (m - 1) Λ²)`. -/
def SecondOrderReillyKatoQuadraticCurvatureBarrier : Prop :=
  (∀ (m : ℕ) (Lam tau : ℝ), 2 ≤ m → 0 < Lam → 0 < tau →
    ∃ (mdl : SecondOrderReillyTubeModel m) (etaSecond : ℝ → ℝ),
      mdl.tau = tau ∧
      mdl.lamOne = (m : ℝ) / 2 + ((m : ℝ) * ((m : ℝ) + 1)) / (8 * Lam ^ 2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) tau, HasDerivAt mdl.etaDeriv (etaSecond t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) tau, 0 < etaSecond t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) tau, etaSecond t + 2 * Lam * mdl.etaDeriv t = 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) tau,
        (m : ℝ) * ((m : ℝ) + 1) * (mdl.eta t) ^ 2 = mdl.hessShellDeriv t * (-mdl.etaDeriv t))) ∧
  (∀ (m : ℕ) (Lam dzero : ℝ), 2 ≤ m → 0 < Lam → 0 < dzero →
    parallelTubeFactor m Lam dzero = 0 →
    (∀ r ∈ Set.Ioo (0 : ℝ) dzero, 0 ≤ Real.sin r) →
    (∀ r ∈ Set.Ioo (0 : ℝ) dzero, 0 < parallelTubeFactor m Lam r) →
    ∃ (mdl : SecondOrderReillyTubeModel m) (etaSecond : ℝ → ℝ),
      mdl.tau = dzero ∧
      mdl.lamOne = (m : ℝ) / 2 + ((m : ℝ) * ((m : ℝ) + 1) * dzero ^ 2) / 6 ∧
      mdl.lamOne ≤
        (m : ℝ) / 2 + ((m : ℝ) ^ 2 * ((m : ℝ) + 1)) / (6 * ((m : ℝ) - 1) * Lam ^ 2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) dzero, HasDerivAt mdl.etaDeriv (etaSecond t) t) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) dzero, 0 ≤ etaSecond t) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) dzero,
        etaSecond t ≤
          4 * mdl.lamOne * mdl.eta 0 +
            ((((m : ℝ) + Lam ^ 2) * Real.sin t) / parallelTubeFactor m Lam t) *
              (-mdl.etaDeriv t)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) dzero,
        (m : ℝ) * ((m : ℝ) + 1) * (mdl.eta t) ^ 2 = mdl.hessShellDeriv t * (-mdl.etaDeriv t)))

theorem secondOrderReillyKatoQuadraticCurvatureBarrier_proved :
    SecondOrderReillyKatoQuadraticCurvatureBarrier :=
  ⟨fun _ _ _ hm hLam htau => secondOrder_exponential_boundaryLayer_barrier hm hLam htau,
   fun _ _ _ hm hLam hdzero hpsi0 hsin hpsi =>
    secondOrder_riccati_focalHorizon_barrier hm hLam hdzero hpsi0 hsin hpsi⟩

/-- **Conditional General Two-Domain Third-Order Eigenvalue Bound and Unconditional Simultaneous
Strict Improvement Over Both Y. Zhao (`arXiv:2603.20890v2`, Theorem 1.1 & Eq. 68) and J. Yu
(`arXiv:2606.10962v2`, June 2026, Theorem 1.2)**:
Conditionally on `TwoDomainThirdOrderMinimalModel m Sigma` (with continuous-function
`SurfaceIntegralFunctional` on compact `Sigma` and derived focal-tube + three-jet trace bridge),
`sharpenedGeneralMinimalEigenvalueBound m |A|_{min} Λ ≤ λ₁`; and unconditionally across all
`m ≥ 2`, `0 ≤ A_{min} ≤ Λ`, `m ≤ Λ²`, `sharpenedGeneralMinimalEigenvalueBound m A_{min} Λ`
strictly exceeds Zhao's Theorem 1.1, Zhao's Eq. (68) (`zhaoEq68EigenvalueBound`), and Yu's
Theorem 1.2 simultaneously. -/
def SimultaneousThirdOrderEigenvalueImprovementOverZhaoAndYu : Prop :=
  (∀ (m : ℕ) (Sigma : Type) [TopologicalSpace Sigma] [CompactSpace Sigma]
    (mdl : TwoDomainThirdOrderMinimalModel m Sigma),
    sharpenedGeneralMinimalEigenvalueBound m mdl.curvMin mdl.curvMax ≤ mdl.lamOne) ∧
  (∀ (m : ℕ) (Amin Lam : ℝ),
    2 ≤ m → 0 ≤ Amin → Amin ≤ Lam → (m : ℝ) ≤ Lam ^ 2 →
    zhaoMainTheoremEigenvalueBound m Amin Lam ≤ zhaoEq68EigenvalueBound m Amin Lam ∧
    zhaoEq68EigenvalueBound m Amin Lam < sharpenedGeneralMinimalEigenvalueBound m Amin Lam ∧
    yuSecondOrderLowerBound m Lam < sharpenedGeneralMinimalEigenvalueBound m Amin Lam)

theorem simultaneousThirdOrderEigenvalueImprovementOverZhaoAndYu_proved :
    SimultaneousThirdOrderEigenvalueImprovementOverZhaoAndYu :=
  ⟨fun _ _ _ _ mdl => thirdOrder_general_minimal_eigenvalue_theorem mdl,
   fun _ _ _ hm hAmin hle hsim =>
    sharpenedGeneralBound_strictly_improves_zhao_and_yu hm hAmin hle hsim⟩

/-- **Conditional Constant-`|A|` Third-Order Bochner-Reilly Method Coefficient (`c_m^⋆ > 71 / 1000`,
`c_4^⋆ > 3 / 40`) and Sharpened Dirichlet-to-Neumann / Steklov Energy Constant Over Y. Zhao
(`arXiv:2603.20890v2`, Theorem 1.2, Lemma 5.1 & Theorem 1.4)**:
1. Conditionally on `TwoDomainThirdOrderMinimalModel m Sigma` with constant `|A|`
   (`curvMin = curvMax`), `((1 / 2) + sharpenedChernConstantCurvCoeff m) * m ≤ λ₁`, where
   unconditionally `zhaoConstantCurvChernCoeff m < 211 / 5000 < 71 / 1000 < sharpenedChernConstantCurvCoeff m`
   and `3 / 40 < sharpenedChernConstantCurvCoeff 4` (quantifying the local third-order
   Bochner-Reilly method improvement over Zhao Theorem 1.2; in the geometric constant scalar
   curvature / constant-`|A|²` setting, Ruihan Chen `arXiv:2611.26893v2` proves `λ₁ = m` via
   non-local spherical single-layer potentials).
2. Conditionally on `TwoDomainThirdOrderMinimalModel m Sigma` with pointwise constant `|A|` and
   `0 < ∫_Σ f²`, `E_{dir} / ∫_Σ f² ≤ sharpenedConstantCurvEnergyConst m / curvMax`, where
   unconditionally `0 < sharpenedConstantCurvEnergyConst m < zhaoConstantCurvEnergyConst m` for
   every `m ≥ 2` (improving Zhao Lemma 5.1 & Theorem 1.4). -/
def SharpenedConstantCurvatureChernGapAndSteklovBound : Prop :=
  (∀ (m : ℕ) (Sigma : Type) [TopologicalSpace Sigma] [CompactSpace Sigma]
    (mdl : TwoDomainThirdOrderMinimalModel m Sigma),
    mdl.curvMin = mdl.curvMax →
    ((1 / 2 : ℝ) + sharpenedChernConstantCurvCoeff m) * (m : ℝ) ≤ mdl.lamOne) ∧
  (∀ m : ℕ, 2 ≤ m →
    zhaoConstantCurvChernCoeff m < 211 / 5000 ∧
    (71 / 1000 : ℝ) < sharpenedChernConstantCurvCoeff m ∧
    (5 / 3 : ℝ) * zhaoConstantCurvChernCoeff m < sharpenedChernConstantCurvCoeff m ∧
    (3 / 40 : ℝ) < sharpenedChernConstantCurvCoeff 4) ∧
  (∀ (m : ℕ) (Sigma : Type) [TopologicalSpace Sigma] [CompactSpace Sigma]
    (mdl : TwoDomainThirdOrderMinimalModel m Sigma),
    (∀ p : Sigma, vecNormSq (mdl.mu p) = mdl.curvMax ^ 2) →
    0 < mdl.surf.eval (fun p => (mdl.eigenfun p) ^ 2) (cont_sq mdl.hEigenfunCont) →
    mdl.dirichletEnergy /
        mdl.surf.eval (fun p => (mdl.eigenfun p) ^ 2) (cont_sq mdl.hEigenfunCont) ≤
      sharpenedConstantCurvEnergyConst m / mdl.curvMax) ∧
  (∀ m : ℕ, 2 ≤ m →
    0 < sharpenedConstantCurvEnergyConst m ∧
    sharpenedConstantCurvEnergyConst m < zhaoConstantCurvEnergyConst m)

theorem sharpenedConstantCurvatureChernGapAndSteklovBound_proved :
    SharpenedConstantCurvatureChernGapAndSteklovBound :=
  ⟨fun _ _ _ _ mdl hconst => thirdOrder_constantCurvature_chern_gap_theorem mdl hconst,
   fun _ hm => sharpenedChernConstantCurvCoeff_exceeds_threshold_and_zhao hm,
   fun _ _ _ _ mdl hpt hf =>
    (thirdOrder_constantCurvature_steklov_energy_and_volume_bound mdl hpt hf).1,
   fun _ hm => sharpenedConstantCurvEnergyConst_lt_zhaoConstantCurvEnergyConst hm⟩

end TruthMines.YauMinimalHypersurfaceEigenvalue
