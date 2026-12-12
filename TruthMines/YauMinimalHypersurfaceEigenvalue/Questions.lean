import TruthMines.Frontier
import TruthMines.YauMinimalHypersurfaceEigenvalue.AsymmetricSpectralPinchingAndCliffordRigidity

/-!
# Named Questions and Frontier for Yau's First Eigenvalue Conjecture on Minimal Hypersurfaces

Registers the general open **Yau First Eigenvalue Conjecture** (S.-T. Yau 1982, Problem 100:
`λ₁(Σ^m) = m` for every closed connected embedded minimal hypersurface `Σ^m ⊂ S^{m+1}`) as the sole
`@[open_question]` declaration, together with the settled pure-kernel theorem
`IntrinsicAsymmetricBochnerWeingartenYauPinching` in relation to J. Simons (*Ann. of Math.* 88,
1968), S.-S. Chern, M. do Carmo, and S. Kobayashi (1970), H. B. Lawson (*Ann. of Math.* 89, 1969),
H. I. Choi and A. N. Wang (*J. Diff. Geom.* 18, 1983), C.-K. Peng and C.-L. Terng (*Invent. Math.*
74, 1983), Z. Tang and W. Yan (*J. Diff. Geom.* 94, 2013), Q. Ding and Y. L. Xin (*Adv. Math.* 237,
2013), and Ruihan Chen (`arXiv:2611.26893v2`, December 2026):

* **Open frontier conjecture (`@[open_question]`)**:
  - `YauMinimalHypersurfaceFirstEigenvalueConjecture`: Yau's 1982 First Eigenvalue Conjecture
    `λ₁(Σ^m) = m` across **general** (variable-`|A|`) closed connected embedded `C²` minimal
    hypersurfaces `Σ^m ⊂ S^{m+1}`.
    (*Literature note*: Ruihan Chen `arXiv:2611.26893v2` proves `λ₁(Σ^m) = m` under constant scalar
    curvature / constant `|A|²` in Theorem 1.1 and symmetric operator-norm pinching
    `2 max_Σ ‖A‖_op² ≤ m` in Section 7 Proposition 7.1.)
* **Settled pure-kernel advance**:
  - `IntrinsicAsymmetricBochnerWeingartenYauPinching`:
    1. **Constructive coarea Riemannian surface measure & variational first eigenvalue**:
       constructs `minimalSurfaceRiemannianIntegral S : SurfaceIntegralFunctional S.carrier` via the
       `δ → 0⁺` tubular coarea limit over `sphereRiemannianIntegral m` on **every** `C²`
       `S : EmbeddedMinimalSphereHypersurface m` (`0 < ∫_S 1 dσ_S`, faithfulness
       `g ≥ 0 ∧ ∫_S g dσ_S = 0 ⟹ g ≡ 0`, tangential Stokes `∫_S div_S W dσ_S = 0`, and
       `0 ≤ trueFirstEigenvalue S ≤ m` for `trueFirstEigenvalue S = sInf (rayleighQuotientSet S)`).
    2. **Strict asymmetric gain over Chen Prop. 7.1 & minimal-cone tightening**:
       `asymmetricRWBound m lam km kp < 2 * max(km², kp²)` for all `km ≠ kp` (`0 < lam`, `0 ≤ km`,
       `0 ≤ kp`), and any valid signed principal-curvature bounds `[-km, kp]` on `S` tighten
       unconditionally to `[-min km ((m - 1) * kp), min kp ((m - 1) * km)]`.
    3. **Choi-Wang-free intrinsic spectral pinching & pointwise multiplicity rigidity**:
       on any `S : EmbeddedMinimalSphereHypersurface m` admitting a `C³` ambient defining extension
       `Phi3` (`Phi3.toTwiceDiffAmbientFunction = S.Phi`), under signed principal-curvature bounds
       `[-km, kp]` satisfying `intrinsicSpectralExcludes m km kp` (with **zero** external Choi-Wang
       hypothesis), explicit `0 < trueFirstEigenvalue S` and `C³` first-eigenfunction attainment
       imply `trueFirstEigenvalue S = m`, and `trueFirstEigenvalue S = m` implies **pointwise**
       vanishing `∀ p : S.carrier, f(p) = 0` for every `C³` eigenfunction `f` at eigenvalue `m`
       orthogonal to coordinate functions `V_X` under `minimalSurfaceRiemannianIntegral S`.
    4. **Unconditional expansion of the sufficient principal-curvature pinching regime**:
       for every `m ≥ 3`, `intrinsicSpectralExcludes m km kp` holds unconditionally across both
       Simons' symmetric regime (`0 ≤ km ≤ 1`, `0 ≤ kp ≤ 1`) and the asymmetric minimal-cone family
       `km = √((2 m - 1) / 3)`, `kp = √(2 / m)` (`0 < kp < km < (m - 1) kp`), where
       `2 * max(km², kp²) = (4 m - 2) / 3 > m` (strictly exceeding Ruihan Chen Prop. 7.1) and
       `m km kp > m`.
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

/-- **Intrinsic Choi-Wang-Free Asymmetric Bochner-Weingarten Yau Pinching on General Embedded
Minimal Hypersurfaces (`minimalSurfaceRiemannianIntegral S`, `trueFirstEigenvalue S`)**:
1. Constructive coarea Riemannian surface measure `minimalSurfaceRiemannianIntegral S` on every
   `S : EmbeddedMinimalSphereHypersurface m` (`0 < Vol(S)`, faithfulness, tangential Stokes, and
   `0 ≤ trueFirstEigenvalue S ≤ m`).
2. Strict asymmetric domination `asymmetricRWBound m lam km kp < 2 * max(km², kp²)` (`km ≠ kp`) and
   effective minimal-cone tightening `[-min km ((m - 1) * kp), min kp ((m - 1) * km)]` on `S`.
3. Intrinsic Choi-Wang-free Yau spectral pinching (`trueFirstEigenvalue S = m` under explicit
   `0 < trueFirstEigenvalue S` and `C³` first-eigenfunction attainment on a `C³`-defined `S`) and
   pointwise first-eigenspace multiplicity rigidity (`∀ p : S.carrier, f(p) = 0` on `V_X^⊥`) under
   `intrinsicSpectralExcludes m km kp`.
4. Unconditional inclusion inside `intrinsicSpectralExcludes m km kp` for all `m ≥ 3` of both
   Simons' symmetric regime (`0 ≤ km ≤ 1`, `0 ≤ kp ≤ 1`) and the asymmetric minimal-cone family
   `km = √((2 m - 1) / 3)`, `kp = √(2 / m)` (`0 < kp < km < (m - 1) kp`), where
   `2 * max(km², kp²) > m` and `m km kp > m`. -/
def IntrinsicAsymmetricBochnerWeingartenYauPinching : Prop :=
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
  (∀ m : ℕ, 3 ≤ m →
    (∀ km kp : ℝ, 0 ≤ km → 0 ≤ kp → km ≤ 1 → kp ≤ 1 →
      intrinsicSpectralExcludes m km kp) ∧
    (let km : ℝ := Real.sqrt ((2 * (m : ℝ) - 1) / 3)
     let kp : ℝ := Real.sqrt (2 / (m : ℝ))
     0 < kp ∧
     kp < km ∧
     km < ((m : ℝ) - 1) * kp ∧
     (m : ℝ) < 2 * max (km ^ 2) (kp ^ 2) ∧
     (m : ℝ) < (m : ℝ) * km * kp ∧
     intrinsicSpectralExcludes m km kp))

theorem intrinsicAsymmetricBochnerWeingartenYauPinching_proved :
    IntrinsicAsymmetricBochnerWeingartenYauPinching :=
  ⟨fun _ S =>
    ⟨minimalSurfaceRiemannianIntegral_vol_pos S,
     minimalSurfaceRiemannianIntegral_faithful S,
     trueFirstEigenvalue_nonneg S,
     trueFirstEigenvalue_le_dim S⟩,
   fun m =>
    let ⟨h1, h2⟩ := asymmetricRWBound_strict_domination_over_chen m
    ⟨fun _ _ hk => h1 hk, fun _ _ _ hlam hkm hkp hne => h2 hlam hkm hkp hne⟩,
   fun _ S Phi3 hPhi3 _ _ hkm hkp hExcl hlo hhi =>
    intrinsic_asymmetric_yau_pinching_and_rigidity S Phi3 hPhi3 hkm hkp hExcl hlo hhi,
   fun _ hm =>
    ⟨fun _ _ hkm hkp hkm1 hkp1 =>
      simons_regime_inside_intrinsic_pinching hm hkm hkp hkm1 hkp1,
     super_chen_regime_inside_intrinsic_pinching hm⟩⟩

end TruthMines.YauMinimalHypersurfaceEigenvalue
