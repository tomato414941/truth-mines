import TruthMines.Frontier
import TruthMines.YauMinimalHypersurfaceEigenvalue.AsymmetricSpectralPinchingAndCliffordRigidity
import TruthMines.YauMinimalHypersurfaceEigenvalue.QuarticFKMMinimalHypersurface14

/-!
# Named Questions and Frontier for Yau's First Eigenvalue Conjecture on Minimal Hypersurfaces

Registers the general open **Yau First Eigenvalue Conjecture** (S.-T. Yau 1982, Problem 100:
`λ₁(Σ^m) = m` for every closed connected embedded minimal hypersurface `Σ^m ⊂ S^{m+1}`) as the sole
`@[open_question]` declaration, together with the settled pure-kernel theorem
`ConditionalAsymmetricBochnerWeingartenYauPinching` in relation to J. Simons (*Ann. of Math.* 88,
1968), S.-S. Chern, M. do Carmo, and S. Kobayashi (1970), H. B. Lawson (*Ann. of Math.* 89, 1969),
D. Ferus, H. Karcher, and H.-F. Münzner (*Math. Ann.* 257, 1981), B. Solomon (*Math. Ann.* 293,
1992), H. I. Choi and A. N. Wang (*J. Diff. Geom.* 18, 1983), Z. Tang and W. Yan (*J. Diff. Geom.*
94, 2013), and Ruihan Chen (`arXiv:2611.26893v2`, December 2026):

* **Open frontier conjecture (`@[open_question]`)**:
  - `YauMinimalHypersurfaceFirstEigenvalueConjecture`: Yau's 1982 First Eigenvalue Conjecture
    `λ₁(Σ^m) = m` across **general** (variable-`|A|`) closed connected embedded `C²` minimal
    hypersurfaces `Σ^m ⊂ S^{m+1}`.
    (*Literature note*: Ruihan Chen `arXiv:2611.26893v2` proves `λ₁(Σ^m) = m` under constant scalar
    curvature / constant `|A|²` in Theorem 1.1 and under symmetric operator-norm pinching
    `2 max_Σ ‖A‖_op² ≤ m` in Section 7 Proposition 7.1.)
* **Settled pure-kernel advance (`ConditionalAsymmetricBochnerWeingartenYauPinching`)**:
  1. **Unconditional `C²` coarea Riemannian surface measure & variational first eigenvalue**:
     constructs `minimalSurfaceRiemannianIntegral S : SurfaceIntegralFunctional S.carrier` via the
     `δ → 0⁺` tubular coarea limit over `sphereRiemannianIntegral m` on **every** `C²`
     `S : EmbeddedMinimalSphereHypersurface m` (`0 < ∫_S 1 dσ_S`, faithfulness
     `g ≥ 0 ∧ ∫_S g dσ_S = 0 ⟹ g ≡ 0`, tangential Stokes `∫_S div_S W dσ_S = 0`, and
     `0 ≤ trueFirstEigenvalue S ≤ m` for `trueFirstEigenvalue S = sInf (rayleighQuotientSet S)`).
  2. **Strict asymmetric gain over Chen Prop. 7.1 & attainment-free higher-eigenvalue pinching**:
     `asymmetricRWBound m lam km kp < 2 * max(km², kp²)` whenever `km ≠ kp` (`0 < lam`, `0 ≤ km`,
     `0 ≤ kp`), and under `trueFirstEigenvalue S = m` on a `C³`-defined `S` (requiring **zero**
     first-eigenfunction attainment hypothesis, matching the `"If λ₁ = n"` premise of Chen Prop. 7.1
     Part 1), every non-zero `C³` eigenfunction `f3 ⊥ V_X` with `0 < lam` satisfies
     `2 * m + 2 - asymmetricRWBound m lam km kp ≤ lam`.
  3. **Conditional Choi-Wang-free first-eigenvalue pinching & pointwise multiplicity rigidity**:
     on any `S : EmbeddedMinimalSphereHypersurface m` admitting a `C³` ambient defining extension
     `Phi3` (`Phi3.toTwiceDiffAmbientFunction = S.Phi`), under signed principal-curvature bounds
     `[-km, kp]` satisfying `intrinsicSpectralExcludes m km kp` (with **zero** external Choi-Wang
     hypothesis), explicit positivity `0 < trueFirstEigenvalue S` and `C³` first-eigenfunction
     attainment imply `trueFirstEigenvalue S = m`, and `trueFirstEigenvalue S = m` implies
     **pointwise** vanishing `∀ p : S.carrier, f(p) = 0` for every `C³` eigenfunction `f` at
     eigenvalue `m` orthogonal to `V_X` under `minimalSurfaceRiemannianIntegral S`.
  4. **Non-Clifford / non-Simons / non-Chen quartic FKM witness `fkmMinimalHypersurface14` (`M¹⁴ ⊂ S¹⁵`)
     & supercritical regime expansion (`m ≥ 3`)**:
     - for every `m ≥ 3`, the asymmetric minimal-cone family `km = √((2 m - 1) / 3)`,
       `kp = √(2 / m)` (`0 < kp < km < (m - 1) kp`) satisfies `2 * max(km², kp²) > m`,
       `m km kp > m`, and `intrinsicSpectralExcludes m km kp`;
     - `fkmMinimalHypersurface14 : EmbeddedMinimalSphereHypersurface 14` is an explicit closed
       connected embedded quartic Ferus-Karcher-Münzner minimal hypersurface in `S¹⁵` that strictly
       violates both Simons' Frobenius threshold (`14 < |A|_F²(x₀)`) and Ruihan Chen Prop. 7.1's
       symmetric threshold (`14 < 2 ⟨u₀, A_{x₀} u₀⟩²`), satisfies global asymmetric bounds
       `[-27 / 10, 23 / 10]` inside `intrinsicSpectralExcludes 14 (27 / 10) (23 / 10)`, and under
       `trueFirstEigenvalue fkmMinimalHypersurface14 = 14` (zero attainment hypothesis) satisfies
       `(173 / 10 : ℝ) ≤ lam` for every non-zero `C³` eigenfunction `f3 ⊥ V_X`, strictly exceeding
       Chen Prop. 7.1 Eq. `(7.1)`'s `2 * (14 + 1 - ⟨u₀, A_{x₀} u₀⟩²) < 173 / 10`.
-/

set_option autoImplicit false

namespace TruthMines.YauMinimalHypersurfaceEigenvalue

open scoped BigOperators

/-! ## Section 1: Open Frontier Conjecture -/

/-- **Yau's First Eigenvalue Conjecture (S.-T. Yau 1982, Problem 100)**:
For every dimension `m ≥ 2` and every general (variable-`|A|`) closed connected embedded minimal
hypersurface `Σ^m ⊂ S^{m+1}` (`S : EmbeddedMinimalSphereHypersurface m`), every nonconstant `C²`
eigenfunction `f` on `Σ^m` (`Δ_Σ f + λ f = 0` on `Σ^m` with `λ > 0`) satisfies `(m : ℝ) ≤ λ`
(so that together with `takahashi_coordinate_eigenvalue_identity`, `λ₁(Σ^m) = m`). -/
@[open_question, search_keys "Yau first eigenvalue conjecture" "embedded minimal hypersurface unit sphere" "2611.26893" "Choi Wang minimal hypersurface" "asymmetric curvature pinching"]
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

/-! ## Section 2: Settled Pure-Kernel Advance -/

/-- **Coarea Riemannian Surface Measure, Conditional Choi-Wang-Free Asymmetric Bochner-Weingarten
Yau Pinching, Attainment-Free Higher-Eigenvalue Bounds, and Quartic FKM Minimal Hypersurface
Witness (`fkmMinimalHypersurface14`)**:
1. Unconditional `C²` coarea Riemannian surface measure `minimalSurfaceRiemannianIntegral S` on
   every `S : EmbeddedMinimalSphereHypersurface m` (`0 < Vol(S)`, faithfulness, and
   `0 ≤ trueFirstEigenvalue S ≤ m`).
2. Strict asymmetric domination `asymmetricRWBound m lam km kp < 2 * max(km², kp²)` (`km ≠ kp`) and
   attainment-free higher-eigenvalue lower bound `2 * m + 2 - asymmetricRWBound m lam km kp ≤ lam`
   under `trueFirstEigenvalue S = m` on any `C³`-defined `S`.
3. Conditional Choi-Wang-free first-eigenvalue pinching (`trueFirstEigenvalue S = m` under explicit
   `0 < trueFirstEigenvalue S` and `C³` first-eigenfunction attainment on a `C³`-defined `S`) and
   pointwise first-eigenspace multiplicity rigidity (`∀ p : S.carrier, f(p) = 0` on `V_X^⊥`) under
   `intrinsicSpectralExcludes m km kp`.
4. Supercritical asymmetric regime `intrinsicSpectralExcludes m km kp` for all `m ≥ 3` beyond both
   Chen Prop. 7.1 and Simons, together with the explicit non-Clifford / non-Simons / non-Chen
   `14`-dimensional quartic FKM closed minimal hypersurface `fkmMinimalHypersurface14` satisfying
   `[-27 / 10, 23 / 10] ⊂ intrinsicSpectralExcludes 14` and the attainment-free higher-eigenvalue
   bound `173 / 10 ≤ lam` strictly exceeding Chen Prop. 7.1 Eq. `(7.1)`. -/
def ConditionalAsymmetricBochnerWeingartenYauPinching : Prop :=
  (∀ (m : ℕ) (S : EmbeddedMinimalSphereHypersurface m),
    0 < (minimalSurfaceRiemannianIntegral S).eval (fun _ => 1) (pcont_const 1) ∧
    (∀ (g : S.carrier → ℝ) (hg : Continuous g),
      (∀ p : S.carrier, 0 ≤ g p) →
      (minimalSurfaceRiemannianIntegral S).eval g hg = 0 →
      ∀ p : S.carrier, g p = 0) ∧
    0 ≤ trueFirstEigenvalue S ∧
    trueFirstEigenvalue S ≤ (m : ℝ)) ∧
  (∀ m : ℕ,
    (∀ (lam k : ℝ), 0 ≤ k → asymmetricRWBound m lam k k = 2 * k ^ 2) ∧
    (∀ (lam km kp : ℝ), 0 < lam → 0 ≤ km → 0 ≤ kp → km ≠ kp →
      asymmetricRWBound m lam km kp < 2 * max (km ^ 2) (kp ^ 2))) ∧
  (∀ (m : ℕ) (S : EmbeddedMinimalSphereHypersurface m)
     (Phi3 : ThriceDiffAmbientFunction (m + 2))
     (_hPhi3 : Phi3.toTwiceDiffAmbientFunction = S.Phi) (km kp : ℝ),
    0 ≤ km → 0 ≤ kp →
    intrinsicSpectralExcludes m km kp →
    (∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → S.Phi.val x = 0 →
      ∀ u : Fin (m + 2) → ℝ,
        -km * vecNormSq (fun i => ∑ j : Fin (m + 2),
          tangentialProjectorEntry S.Phi x i j * u j) ≤
        ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          u i * shapeOperatorEntry S.Phi x i j * u j) →
    (∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → S.Phi.val x = 0 →
      ∀ u : Fin (m + 2) → ℝ,
        (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          u i * shapeOperatorEntry S.Phi x i j * u j) ≤
        kp * vecNormSq (fun i => ∑ j : Fin (m + 2),
          tangentialProjectorEntry S.Phi x i j * u j)) →
    ((0 < trueFirstEigenvalue S ∧
      ∃ f1 : ThriceDiffAmbientFunction (m + 2),
        (∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → S.Phi.val x = 0 →
          minimalSurfaceLaplaceBeltrami S.Phi f1.toTwiceDiffAmbientFunction x +
            trueFirstEigenvalue S * f1.toTwiceDiffAmbientFunction.val x = 0) ∧
        (∃ p : S.carrier, f1.toTwiceDiffAmbientFunction.val p.1 ≠ 0)) →
      trueFirstEigenvalue S = (m : ℝ)) ∧
    (trueFirstEigenvalue S = (m : ℝ) →
      ∀ f : ThriceDiffAmbientFunction (m + 2),
        (∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → S.Phi.val x = 0 →
          minimalSurfaceLaplaceBeltrami S.Phi f.toTwiceDiffAmbientFunction x +
            (m : ℝ) * f.toTwiceDiffAmbientFunction.val x = 0) →
        (∀ i : Fin (m + 2),
          (minimalSurfaceRiemannianIntegral S).eval
            (fun p : S.carrier => f.toTwiceDiffAmbientFunction.val p.1 * p.1 i)
            (cont_mul (cont_carrier_val S f.toTwiceDiffAmbientFunction)
              (cont_carrier_coord S i)) = 0) →
        ∀ p : S.carrier, f.toTwiceDiffAmbientFunction.val p.1 = 0)) ∧
  ((∀ m : ℕ, 3 ≤ m →
    let km : ℝ := Real.sqrt ((2 * (m : ℝ) - 1) / 3)
    let kp : ℝ := Real.sqrt (2 / (m : ℝ))
    0 < kp ∧
    kp < km ∧
    km < ((m : ℝ) - 1) * kp ∧
    (m : ℝ) < 2 * max (km ^ 2) (kp ^ 2) ∧
    (m : ℝ) < (m : ℝ) * km * kp ∧
    intrinsicSpectralExcludes m km kp) ∧
   (vecNormSq fkmBasepoint14 = 1 ∧
    fkmMinimalHypersurface14.Phi.val fkmBasepoint14 = 0 ∧
    (14 : ℝ) < shapeOperatorFrobSq fkmMinimalHypersurface14.Phi fkmBasepoint14 ∧
    (14 : ℝ) < 2 * (-(2 + Real.sqrt 7) / Real.sqrt 3) ^ 2 ∧
    intrinsicSpectralExcludes 14 (27 / 10 : ℝ) (23 / 10 : ℝ) ∧
    (∀ x : Fin 16 → ℝ, vecNormSq x = 1 → fkmMinimalHypersurface14.Phi.val x = 0 →
      ∀ u : Fin 16 → ℝ,
        -(27 / 10 : ℝ) * vecNormSq (fun i => ∑ j : Fin 16,
            tangentialProjectorEntry fkmMinimalHypersurface14.Phi x i j * u j) ≤
          (∑ i : Fin 16, ∑ j : Fin 16,
            u i * shapeOperatorEntry fkmMinimalHypersurface14.Phi x i j * u j) ∧
        (∑ i : Fin 16, ∑ j : Fin 16,
          u i * shapeOperatorEntry fkmMinimalHypersurface14.Phi x i j * u j) ≤
          (23 / 10 : ℝ) * vecNormSq (fun i => ∑ j : Fin 16,
            tangentialProjectorEntry fkmMinimalHypersurface14.Phi x i j * u j)) ∧
    (∀ (_hYau : trueFirstEigenvalue fkmMinimalHypersurface14 = (14 : ℝ))
       (f3 : ThriceDiffAmbientFunction 16) (lam : ℝ),
      0 < lam →
      (∀ x : Fin 16 → ℝ, vecNormSq x = 1 → fkmMinimalHypersurface14.Phi.val x = 0 →
        minimalSurfaceLaplaceBeltrami fkmMinimalHypersurface14.Phi f3.toTwiceDiffAmbientFunction x +
          lam * f3.toTwiceDiffAmbientFunction.val x = 0) →
      (∃ p : fkmMinimalHypersurface14.carrier, f3.toTwiceDiffAmbientFunction.val p.1 ≠ 0) →
      (∀ i : Fin 16,
        (minimalSurfaceRiemannianIntegral fkmMinimalHypersurface14).eval
          (fun p : fkmMinimalHypersurface14.carrier => f3.toTwiceDiffAmbientFunction.val p.1 * p.1 i)
          (cont_mul (cont_carrier_val fkmMinimalHypersurface14 f3.toTwiceDiffAmbientFunction)
            (cont_carrier_coord fkmMinimalHypersurface14 i)) = 0) →
      (173 / 10 : ℝ) ≤ lam ∧
      2 * ((14 : ℝ) + 1 - (-(2 + Real.sqrt 7) / Real.sqrt 3) ^ 2) < (173 / 10 : ℝ))))

theorem conditionalAsymmetricBochnerWeingartenYauPinching_proved :
    ConditionalAsymmetricBochnerWeingartenYauPinching :=
  ⟨fun _ S =>
    ⟨minimalSurfaceRiemannianIntegral_vol_pos S,
     minimalSurfaceRiemannianIntegral_faithful S,
     trueFirstEigenvalue_nonneg S,
     trueFirstEigenvalue_le_dim S⟩,
   fun m =>
    let ⟨h1, h2⟩ := asymmetricRWBound_strict_domination_over_chen m
    ⟨fun _ _ hk => h1 hk, fun _ _ _ hlam hkm hkp hne => h2 hlam hkm hkp hne⟩,
   fun _ S Phi3 hPhi3 _ _ hkm hkp hExcl hlo hhi =>
    conditional_intrinsic_asymmetric_yau_pinching S Phi3 hPhi3 hkm hkp hExcl hlo hhi,
   ⟨fun _ hm => super_chen_regime_inside_intrinsic_pinching hm,
    let ⟨hx1, hx0, _, hAq1, hgt7, hfrob⟩ := fkm14_violates_simons_and_chen_pinching
    ⟨hx1, hx0, hfrob,
     by rwa [hAq1] at hgt7,
     fkm14_regime_intrinsicSpectralExcludes.2.2,
     fun _ hx1' hx0' u => fkm14_asymmetric_principal_curvature_bounds hx1' hx0' u,
     fun hYau f3 _ hlam hEigen hNe hOrthX =>
       fkm14_higher_eigenvalue_improves_chen hYau f3 hlam hEigen hNe hOrthX⟩⟩⟩

end TruthMines.YauMinimalHypersurfaceEigenvalue
