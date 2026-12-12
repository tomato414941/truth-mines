import TruthMines.Frontier
import TruthMines.YauMinimalHypersurfaceEigenvalue.CliffordRiemannianMeasureAndSpectrum

/-!
# Named Questions and Frontier for Yau's First Eigenvalue Conjecture on Minimal Hypersurfaces

Registers the general open **Yau First Eigenvalue Conjecture** (S.-T. Yau 1982, Problem 100:
`λ₁(Σ^m) = m` for every closed connected embedded minimal hypersurface `Σ^m ⊂ S^{m+1}`) as the sole
`@[open_question]` declaration, together with two pure-kernel settled theorems in relation to
J. Simons (*Ann. of Math.* 88, 1968), S.-S. Chern, M. do Carmo, and S. Kobayashi (1970),
H. B. Lawson (*Ann. of Math.* 89, 1969), H. I. Choi and A. N. Wang (*J. Diff. Geom.* 18, 1983),
C.-K. Peng and C.-L. Terng (*Invent. Math.* 74, 1983), Z. Tang and W. Yan (*J. Diff. Geom.* 94,
2013), Q. Ding and Y. L. Xin (*Adv. Math.* 237, 2013), and Ruihan Chen (`arXiv:2611.26893v2`,
December 2026):

* **Open frontier conjecture (`@[open_question]`)**:
  - `YauMinimalHypersurfaceFirstEigenvalueConjecture`: Yau's 1982 First Eigenvalue Conjecture
    `λ₁(Σ^m) = m` across **general** (variable-`|A|`) closed connected embedded `C²` minimal
    hypersurfaces `Σ^m ⊂ S^{m+1}`.
    (*Literature note*: Ruihan Chen `arXiv:2611.26893v2` proves `λ₁(Σ^m) = m` under constant scalar
    curvature / constant `|A|²` in Theorem 1.1 and symmetric operator-norm pinching
    `2 max_Σ ‖A‖_op² ≤ m` in Proposition 7.1. Lingzhong Zeng `arXiv:2508.06123v1` is not accepted
    due to equating a single test-family Rayleigh-quotient limit with the global infimum in §8.2 and
    claiming `λ₁ = n ⟹ |A| ≡ 0` in §9.1.)
* **Settled pure-kernel advances**:
  1. `AsymmetricRayleighWeingartenPinchingAndSupercriticalCoverage`:
     - **Unconditional minimal-cone admissibility & strict algebraic domination over Chen Prop. 7.1**:
       `tr A = 0` restricts non-totally-geodesic asymmetric principal-curvature bounds `-km ≤ A ≤ kp`
       to the minimal cone `1 / (m - 1) ≤ km / kp ≤ m - 1` (`km = 0` or `kp = 0` forces `|A|² = 0`),
       and across all `km ≠ kp` (`0 < λ`, `0 ≤ km`, `0 ≤ kp`),
       `asymmetricRWBound m λ km kp < 2 max(km², kp²)`.
     - **Conditional variable-curvature Yau spectral pinching & pointwise multiplicity rigidity**:
       on `G : SmoothMinimalHypersurfaceSpectralGeometry m` assuming Choi-Wang `m / 2 < G.lamOne`
       and `asymmetricRWBound m (m / 2) km kp ≤ m`, explicit `C³` first-eigenfunction attainment
       implies `G.lamOne = m`, and `G.lamOne = m` implies **pointwise** vanishing `∀ p, f(p) = 0`
       for every `C³` eigenfunction `f` at eigenvalue `m` orthogonal to `V_X`.
     - **Unconditional full Clifford profile inclusion & supercritical variable-`|A|²` coverage**:
       every Clifford profile `Σ_{p, m-p}` (`1 ≤ p ≤ m - 1`, `m ≥ 3`) satisfies
       `asymmetricRWBound m (m / 2) km kp ≤ m - (m² - 4) / (4 (m - 1)) < m`, and for every `m ≥ 3`
       the minimal-cone boundary pair `km = √(((m - 1) * 7) / 6)`, `kp = √(7 / (6 * (m - 1)))`
       (`km = (m - 1) kp`) achieves supercritical Frobenius budget `m km kp = (7 / 6) m > m` while
       satisfying `asymmetricRWBound m (m / 2) km kp < m` (exceeding Simons' `|A|² ≤ m` with linear
       headroom `(1 / 6) m` and violating Chen's `2 max(km², kp²) ≤ m`).
  2. `CliffordMinimalHypersurfaceExactSpectrumAndRigidity`:
     - **Unconditional true Riemannian surface-measure realization & exact spectrum of `Σ_{1, m-1}`**:
       equips `cliffordMinimalHypersurface m hm` (`∀ m ≥ 2`) with its genuine Riemannian product
       measure `cliffordRiemannianIntegral m hm` (`cliffordSpectralGeometry m hm :
       SmoothMinimalHypersurfaceSpectralGeometry m`), proves **unconditionally** that no non-zero
       `C²` eigenfunction exists at any `0 < λ < m` while all `(m + 2)` coordinate functions `x_a`
       attain `λ = m` with `0 < ∫_Σ x_a²` (`λ₁(Σ_{1, m-1}) = m`), proves **unconditional pointwise**
       first-eigenspace multiplicity rigidity `ker(-Δ_Σ - m) = V_X` for all `m ≥ 3`, and proves
       **unconditional** linear higher-eigenvalue growth `(3 / 2) m + 1 ≤ λ` (`< λ` for `m ≥ 3`)
       witnessed by the explicit `C³` quadratic eigenfunction `q(x) = x_0 x_2` at `λ = 2 m`.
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
@[open_question, search_keys "Yau first eigenvalue conjecture" "embedded minimal hypersurface unit sphere" "2611.26893" "Choi Wang minimal hypersurface" "Clifford minimal hypersurface eigenvalue"]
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

/-! ## Section 2: Settled Pure-Kernel Advances -/

/-- **Asymmetric 3-Vector Rayleigh-Bochner-Weingarten Pinching Over Ruihan Chen
(`arXiv:2611.26893v2`, Prop. 7.1), Conditional Pointwise Multiplicity Rigidity, Full Clifford
Profile Inclusion, and Supercritical Variable-Curvature Minimal-Cone Coverage**:
1. Strict domination `asymmetricRWBound m lam km kp < 2 max(km², kp²)` for all `km ≠ kp`
   (`0 < lam`, `0 ≤ km`, `0 ≤ kp`), with symmetric recovery `asymmetricRWBound m lam k k = 2 k²`.
2. Conditional variable-curvature Yau pinching (`G.lamOne = m` under explicit `C³` first-eigenfunction
   attainment) and **pointwise** first-eigenspace multiplicity rigidity (`∀ p, f(p) = 0` on `V_X^⊥`)
   on `SmoothMinimalHypersurfaceSpectralGeometry m` assuming Choi-Wang `m / 2 < G.lamOne` and
   `asymmetricRWBound m (m / 2) km kp ≤ m`.
3. Every Clifford principal-curvature profile `Σ_{p, m-p}` (`1 ≤ p ≤ m - 1`, `m ≥ 3`) lies strictly
   inside the asymmetric pinching domain, and for every `m ≥ 3` the admissible minimal-cone pair
   `km = √(((m - 1) * 7) / 6)`, `kp = √(7 / (6 * (m - 1)))` (`km = (m - 1) kp`) achieves
   supercritical curvature budget `m km kp = (7 / 6) m > m` strictly inside the asymmetric pinching
   domain while violating Chen's `2 max(km², kp²) ≤ m`. -/
def AsymmetricRayleighWeingartenPinchingAndSupercriticalCoverage : Prop :=
  (∀ m : ℕ,
    (∀ (lam k : ℝ), 0 ≤ k → asymmetricRWBound m lam k k = 2 * k ^ 2) ∧
    (∀ (lam km kp : ℝ), 0 < lam → 0 ≤ km → 0 ≤ kp → km ≠ kp →
      asymmetricRWBound m lam km kp < 2 * max (km ^ 2) (kp ^ 2))) ∧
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
        (∃ p : G.S.carrier, f1.toTwiceDiffAmbientFunction.val p.1 ≠ 0)) →
      G.lamOne = (m : ℝ)) ∧
    (G.lamOne = (m : ℝ) →
      ∀ f : ThriceDiffAmbientFunction (m + 2),
        (∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → G.S.Phi.val x = 0 →
          minimalSurfaceLaplaceBeltrami G.S.Phi f.toTwiceDiffAmbientFunction x +
            (m : ℝ) * f.toTwiceDiffAmbientFunction.val x = 0) →
        (∀ i : Fin (m + 2),
          G.surf.eval (fun p : G.S.carrier => f.toTwiceDiffAmbientFunction.val p.1 * p.1 i)
            (cont_mul (cont_carrier_val G.S f.toTwiceDiffAmbientFunction)
              (cont_carrier_coord G.S i)) = 0) →
        ∀ p : G.S.carrier, f.toTwiceDiffAmbientFunction.val p.1 = 0)) ∧
  (∀ m : ℕ, 3 ≤ m →
    ((∀ p : ℕ, 1 ≤ p → p ≤ m - 1 →
        let km := Real.sqrt (((m : ℝ) - (p : ℝ)) / (p : ℝ))
        let kp := Real.sqrt ((p : ℝ) / ((m : ℝ) - (p : ℝ)))
        asymmetricRWBound m ((m : ℝ) / 2) km kp ≤
          (m : ℝ) - ((m : ℝ) ^ 2 - 4) / (4 * ((m : ℝ) - 1)) ∧
        (m : ℝ) - ((m : ℝ) ^ 2 - 4) / (4 * ((m : ℝ) - 1)) < (m : ℝ)) ∧
      ((m : ℝ) <
        2 * max ((Real.sqrt ((m : ℝ) - 1)) ^ 2) ((1 / Real.sqrt ((m : ℝ) - 1)) ^ 2))) ∧
    (let km : ℝ := Real.sqrt ((((m : ℝ) - 1) * 7) / 6)
     let kp : ℝ := Real.sqrt (7 / (6 * ((m : ℝ) - 1)))
     0 < kp ∧
     km = ((m : ℝ) - 1) * kp ∧
     (m : ℝ) * km * kp = (7 / 6 : ℝ) * (m : ℝ) ∧
     (m : ℝ) < (m : ℝ) * km * kp ∧
     asymmetricRWBound m ((m : ℝ) / 2) km kp < (m : ℝ) ∧
     (m : ℝ) < 2 * max (km ^ 2) (kp ^ 2)))

theorem asymmetricRayleighWeingartenPinchingAndSupercriticalCoverage_proved :
    AsymmetricRayleighWeingartenPinchingAndSupercriticalCoverage :=
  ⟨fun m =>
    let ⟨h1, h2⟩ := asymmetricRWBound_strict_domination_over_chen m
    ⟨fun _ _ hk => h1 hk, fun _ _ _ hlam hkm hkp hne => h2 hlam hkm hkp hne⟩,
   fun _ G _ _ hkm hkp hcw hp hlo hhi =>
    asymmetric_variableCurvature_yau_pinching G hkm hkp hcw hp hlo hhi,
   fun _ hm =>
    ⟨clifford_profiles_strictly_inside_asymmetric_pinching hm,
     supercritical_variableCurvature_inside_asymmetric_pinching hm⟩⟩

/-- **Unconditional Genuine Riemannian Surface-Measure Realization, Exact First Eigenvalue
`λ₁(Σ_{1, m-1}) = m`, Pointwise First-Eigenspace Multiplicity Rigidity, and Linear Higher-Eigenvalue
Bounds on Every Clifford Minimal Hypersurface `Σ_{1, m-1} ⊂ S^{m+1}`**:
1. Genuine Riemannian product-measure realization `cliffordSpectralGeometry m hm :
   SmoothMinimalHypersurfaceSpectralGeometry m` for every `m ≥ 2` (`lamOne = m`).
2. Unconditional exact first eigenvalue `λ₁(Σ_{1, m-1}) = m` (`∀ m ≥ 2`): every `C²` eigenfunction at
   any `0 < λ < m` vanishes identically on `Σ_{1, m-1}`, while every coordinate function `x_a`
   satisfies `Δ_Σ x_a + m x_a = 0` with `0 < ∫_{Σ_{1, m-1}} x_a²`.
3. Unconditional pointwise first-eigenspace multiplicity rigidity (`∀ m ≥ 3`): every `C³`
   eigenfunction `f` at `λ = m` orthogonal to `x_0, ..., x_{m+1}` under `cliffordRiemannianIntegral`
   vanishes at every point of `Σ_{1, m-1}`.
4. Unconditional linear higher-eigenvalue lower bound `(3 / 2) m + 1 ≤ λ` (`< λ` for `m ≥ 3`) on
   `V_X^⊥` and `(7 m² - 4 m - 4) / (4 (m - 1)) ≤ λ` on `(V_X ⊕ V_ν)^⊥`, paired with the explicit
   `C³` quadratic eigenfunction `q(x) = x_0 x_2` at `λ = 2 m` (`0 < ∫_Σ q²`, `q ⊥ V_X`). -/
def CliffordMinimalHypersurfaceExactSpectrumAndRigidity : Prop :=
  (∀ (m : ℕ) (hm : 2 ≤ m),
    ∃ G : SmoothMinimalHypersurfaceSpectralGeometry m,
      G.S = cliffordMinimalHypersurface m hm ∧
      HEq G.surf (cliffordRiemannianIntegral m hm) ∧
      G.lamOne = (m : ℝ)) ∧
  (∀ (m : ℕ) (hm : 2 ≤ m),
    (∀ (f : TwiceDiffAmbientFunction (m + 2)) {lam : ℝ},
      0 < lam → lam < (m : ℝ) →
      (∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → (cliffordDefiningFunction m).val x = 0 →
        minimalSurfaceLaplaceBeltrami (cliffordDefiningFunction m) f x + lam * f.val x = 0) →
      ∀ p : (cliffordMinimalHypersurface m hm).carrier, f.val p.1 = 0) ∧
    (∀ a : Fin (m + 2),
      (∀ x : Fin (m + 2) → ℝ,
        minimalSurfaceLaplaceBeltrami (cliffordDefiningFunction m) (ambientCoordFunction a) x +
          (m : ℝ) * (ambientCoordFunction a).val x = 0) ∧
      0 < (cliffordRiemannianIntegral m hm).eval
        (fun p => ((ambientCoordFunction a).val p.1) ^ 2)
        (cont_sq (cont_carrier_val (cliffordMinimalHypersurface m hm) (ambientCoordFunction a))))) ∧
  (∀ (m : ℕ) (hm : 3 ≤ m) (f : ThriceDiffAmbientFunction (m + 2)),
    (∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → (cliffordDefiningFunction m).val x = 0 →
      minimalSurfaceLaplaceBeltrami (cliffordDefiningFunction m) f.toTwiceDiffAmbientFunction x +
        (m : ℝ) * f.toTwiceDiffAmbientFunction.val x = 0) →
    (∀ i : Fin (m + 2),
      (cliffordRiemannianIntegral m (by omega)).eval
        (fun p => f.toTwiceDiffAmbientFunction.val p.1 * p.1 i)
        (cont_mul
          (cont_carrier_val (cliffordMinimalHypersurface m (by omega)) f.toTwiceDiffAmbientFunction)
          (cont_carrier_coord (cliffordMinimalHypersurface m (by omega)) i)) = 0) →
    ∀ p : (cliffordMinimalHypersurface m (by omega)).carrier,
      f.toTwiceDiffAmbientFunction.val p.1 = 0) ∧
  (∀ (m : ℕ) (hm : 2 ≤ m),
    (∀ (f : ThriceDiffAmbientFunction (m + 2)) {lam : ℝ},
      (m : ℝ) ≤ lam →
      (∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → (cliffordDefiningFunction m).val x = 0 →
        minimalSurfaceLaplaceBeltrami (cliffordDefiningFunction m) f.toTwiceDiffAmbientFunction x +
          lam * f.toTwiceDiffAmbientFunction.val x = 0) →
      (∃ p : (cliffordMinimalHypersurface m hm).carrier, f.toTwiceDiffAmbientFunction.val p.1 ≠ 0) →
      (∀ i : Fin (m + 2),
        (cliffordRiemannianIntegral m hm).eval
          (fun p => f.toTwiceDiffAmbientFunction.val p.1 * p.1 i)
          (cont_mul
            (cont_carrier_val (cliffordMinimalHypersurface m hm) f.toTwiceDiffAmbientFunction)
            (cont_carrier_coord (cliffordMinimalHypersurface m hm) i)) = 0) →
      ((3 / 2 : ℝ) * (m : ℝ) + 1 ≤ lam ∧ (3 ≤ m → (3 / 2 : ℝ) * (m : ℝ) + 1 < lam)) ∧
      ((∀ i : Fin (m + 2),
          (cliffordRiemannianIntegral m hm).eval
            (fun p =>
              f.toTwiceDiffAmbientFunction.val p.1 *
                sphereUnitNormalVec (cliffordDefiningFunction m) p.1 i)
            (cont_mul
              (cont_carrier_val (cliffordMinimalHypersurface m hm) f.toTwiceDiffAmbientFunction)
              (continuous_on_carrier_of_regularOpenSet (cliffordMinimalHypersurface m hm)
                ((ambient_basic_hasContPartialsOn (cliffordDefiningFunction m)).2.2.1 i).1)) = 0) →
        (7 * (m : ℝ) ^ 2 - 4 * (m : ℝ) - 4) / (4 * ((m : ℝ) - 1)) ≤ lam)) ∧
    ((∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → (cliffordDefiningFunction m).val x = 0 →
        minimalSurfaceLaplaceBeltrami (cliffordDefiningFunction m)
          (cliffordQuadFunction3 m hm).toTwiceDiffAmbientFunction x +
          (2 * (m : ℝ)) * (cliffordQuadFunction3 m hm).toTwiceDiffAmbientFunction.val x = 0) ∧
      0 < (cliffordRiemannianIntegral m hm).eval
        (fun p => ((cliffordQuadFunction3 m hm).toTwiceDiffAmbientFunction.val p.1) ^ 2)
        (cont_sq (cont_carrier_val (cliffordMinimalHypersurface m hm)
          (cliffordQuadFunction3 m hm).toTwiceDiffAmbientFunction)) ∧
      (∀ i : Fin (m + 2),
        (cliffordRiemannianIntegral m hm).eval
          (fun p => (cliffordQuadFunction3 m hm).toTwiceDiffAmbientFunction.val p.1 * p.1 i)
          (cont_mul
            (cont_carrier_val (cliffordMinimalHypersurface m hm)
              (cliffordQuadFunction3 m hm).toTwiceDiffAmbientFunction)
            (cont_carrier_coord (cliffordMinimalHypersurface m hm) i)) = 0)))

theorem cliffordMinimalHypersurfaceExactSpectrumAndRigidity_proved :
    CliffordMinimalHypersurfaceExactSpectrumAndRigidity :=
  ⟨fun m hm => ⟨cliffordSpectralGeometry m hm, rfl, HEq.rfl, rfl⟩,
   fun _ hm => clifford_true_first_eigenvalue_eq_m hm,
   fun _ hm f hEig hOrth => clifford_unconditional_first_eigenspace_rigidity hm f hEig hOrth,
   fun _ hm => clifford_unconditional_higher_eigenvalue_bound_and_witness hm⟩

end TruthMines.YauMinimalHypersurfaceEigenvalue
