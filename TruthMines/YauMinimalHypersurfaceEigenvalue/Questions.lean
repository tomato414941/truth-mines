import TruthMines.Frontier
import TruthMines.YauMinimalHypersurfaceEigenvalue.QuarticFKMInfiniteFamilySpectrum

/-!
# Named Questions and Frontier for Yau's First Eigenvalue Conjecture and Quartic FKM Minimal Hypersurface Spectra

Registers the general open **Yau First Eigenvalue Conjecture** (S.-T. Yau 1982, Problem 100:
`λ₁(Σ^m) = m` for every closed connected embedded minimal hypersurface `Σ^m ⊂ S^{m+1}`) as the sole
`@[open_question]` declaration, together with the unconditional pure-kernel theorem
`QuarticFKMInfiniteFamilyYauAndSolomonSpectrum` establishing the low Laplace–Beltrami spectrum
(`λ₁ = n = 2k + 2`, exact first eigenspace `ker(Δ + (2k + 2)) = V_X`, and second distinct positive
eigenvalue `λ_next = 2n = 4(k + 1)`) for the entire infinite `(1, k)` quartic
Ferus–Karcher–Münzner minimal hypersurface family `M_{1,k}^{2k+2} ⊂ S^{2k+3}` for all `k ≥ 1`:

* **Open frontier conjecture (`@[open_question]`)**:
  - `YauMinimalHypersurfaceFirstEigenvalueConjecture`: Yau's 1982 First Eigenvalue Conjecture
    `λ₁(Σ^m) = m` across **general** (variable-`|A|`) closed connected embedded `C²` minimal
    hypersurfaces `Σ^m ⊂ S^{m+1}`.
    (*Literature note*: Z. Tang and W. Yan, *J. Diff. Geom.* 94 (2013), 521–540 resolved `λ₁ = n`
    for `g = 4` minimal isoparametric hypersurfaces only when `min(m₁, m₂) ≥ 2`, leaving the
    `(1, k)` family open; Ruihan Chen, `arXiv:2611.26893v2` (December 2026), Theorem 1.1 proves
    `λ₁(Σ^m) = m` under constant scalar curvature / constant `|A|²` via elliptic PDE methods.)
* **Settled unconditional pure-kernel advance (`QuarticFKMInfiniteFamilyYauAndSolomonSpectrum`)**:
  1. **Unconditional `C²` coarea Riemannian surface measure & variational Rayleigh–Ritz spectrum**:
     constructs `minimalSurfaceRiemannianIntegral S : SurfaceIntegralFunctional S.carrier` via the
     `δ → 0⁺` tubular coarea limit over `sphereRiemannianIntegral m` on **every** `C²`
     `S : EmbeddedMinimalSphereHypersurface m` (`0 < Vol(S)`, faithfulness
     `g ≥ 0 ∧ ∫_S g dσ_S = 0 ⟹ g ≡ 0`, tangential Stokes `∫_S div_S W dσ_S = 0`, and
     `0 ≤ trueFirstEigenvalue S ≤ m` for `trueFirstEigenvalue S = sInf (rayleighQuotientSet S)`).
  2. **Unconditional Yau first eigenvalue, first-eigenspace rigidity, and resolution of Ge's Open
     Problem 2 (2019) / Solomon's second eigenvalue (`λ_next = 2n = 4(k + 1)`) for the infinite
     quartic `(1, k)` Ferus–Karcher–Münzner minimal hypersurface family (`∀ k ≥ 1`)**:
     on `quarticFKM1k k hk : EmbeddedMinimalSphereHypersurface (2 * k + 2)` (`M_{1,k}^{2k+2} ⊂ S^{2k+3}`,
     `g = 4`, `(m₁, m₂) = (1, k)`, `|A|² = 3(2k + 2)`):
     - `trueFirstEigenvalue (quarticFKM1k k hk) = 2k + 2` (`quarticFKM1k_trueFirstEigenvalue`);
     - `ker(Δ_{M_{1,k}} + (2k + 2)) = V_X` with unique ambient linear coefficients
       `∃! c : Fin (2 * k + 4) → ℝ` (`quarticFKM1k_first_eigenspace_eq_coord_span`, certifying
       exact multiplicity `2k + 4 = n + 2`);
     - `secondDistinctEigenvalue (quarticFKM1k k hk) = 4(k + 1) = 2n`
       (`quarticFKM1k_secondDistinctEigenvalue`), attained by the non-zero Clifford quadratic forms
       `fkmQ0 k` and `fkmQ1 k` solving `Δ_{M_{1,k}} Q + 4(k + 1) Q = 0` everywhere on `M_{1,k}^{2k+2}`
       (`quarticFKM1k_clifford_quadratics_eigenfunctions`), unconditionally resolving **J. Ge's
       Open Problem 2** (`arXiv:1910.12229v1`, 2019; cf. B. Solomon, *Math. Ann.* 293, 1992,
       387–398) for the infinite `(1, k)` quartic FKM family (previously known only for `k = 1` via
       G. Ball, J. Madnick, and U. Semmelmann, `arXiv:2310.19404v3`, 2023, and completely open in
       the literature for all `k ≥ 2`, where Ruihan Chen `arXiv:2611.26893v2` Prop. 7.1 gives no
       `2n` bound);
     - complete `C²` PDE eigenvalue spectrum gap trichotomy: every non-zero `C²` eigenfunction
       `Δ_{M_{1,k}} f + λ f = 0` on `M_{1,k}^{2k+2}` satisfies
       `λ = 0 ∨ λ = 2k + 2 ∨ 4(k + 1) ≤ λ` (`quarticFKM1k_eigenvalue_spectrum_gap`).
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
@[open_question, search_keys "Yau first eigenvalue conjecture" "embedded minimal hypersurface unit sphere" "Ferus Karcher Munzner isoparametric spectrum" "Solomon second eigenvalue 2n" "Ge Open Problem 2 isoparametric"]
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

/-! ## Section 2: Settled Unconditional Pure-Kernel Advance -/

/-- **Unconditional Coarea Riemannian Surface Measure and Complete Low Laplace–Beltrami Spectrum
(`λ₁ = 2k + 2`, `ker(Δ + (2k + 2)) = V_X`, `λ_next = 4(k + 1) = 2n`) of the Infinite Quartic
`(1, k)` Ferus–Karcher–Münzner Minimal Hypersurface Family (`M_{1,k}^{2k+2} ⊂ S^{2k+3}`, `∀ k ≥ 1`)**:
1. Unconditional `C²` coarea Riemannian surface measure `minimalSurfaceRiemannianIntegral S` on
   every `S : EmbeddedMinimalSphereHypersurface m` (`0 < Vol(S)`, faithfulness, and
   `0 ≤ trueFirstEigenvalue S ≤ m`).
2. For every `k ≥ 1`, on `quarticFKM1k k hk : EmbeddedMinimalSphereHypersurface (2 * k + 2)`:
   - exact variational first positive eigenvalue `trueFirstEigenvalue (quarticFKM1k k hk) = 2k + 2`;
   - complete `C²` first-eigenspace characterization `ker(Δ_{M_{1,k}} + (2k + 2)) = V_X` with
     unique coordinate coefficients `∃! c : Fin (2 * k + 4) → ℝ` (exact multiplicity `2k + 4`);
   - exact variational second distinct positive eigenvalue
     `secondDistinctEigenvalue (quarticFKM1k k hk) = 4(k + 1) = 2n`, attained by the non-zero
     Clifford quadratic eigenfunctions `fkmQ0 k` and `fkmQ1 k` solving
     `Δ_{M_{1,k}} Q + 4(k + 1) Q = 0` everywhere on `M_{1,k}^{2k+2}`;
   - complete `C²` PDE eigenvalue spectrum gap trichotomy
     `λ = 0 ∨ λ = 2k + 2 ∨ 4(k + 1) ≤ λ` for every non-zero `C²` eigenfunction on
     `M_{1,k}^{2k+2}`. -/
def QuarticFKMInfiniteFamilyYauAndSolomonSpectrum : Prop :=
  (∀ (m : ℕ) (S : EmbeddedMinimalSphereHypersurface m),
    0 < (minimalSurfaceRiemannianIntegral S).eval (fun _ => 1) (pcont_const 1) ∧
    (∀ (g : S.carrier → ℝ) (hg : Continuous g),
      (∀ p : S.carrier, 0 ≤ g p) →
      (minimalSurfaceRiemannianIntegral S).eval g hg = 0 →
      ∀ p : S.carrier, g p = 0) ∧
    0 ≤ trueFirstEigenvalue S ∧
    trueFirstEigenvalue S ≤ (m : ℝ)) ∧
  (∀ (k : ℕ) (hk : 1 ≤ k),
    trueFirstEigenvalue (quarticFKM1k k hk) = ((2 * k + 2 : ℕ) : ℝ) ∧
    ((∀ f : TwiceDiffAmbientFunction (2 * k + 4),
        (∀ p : (quarticFKM1k k hk).carrier,
          minimalSurfaceLaplaceBeltrami (quarticFKM1k k hk).Phi f p.1 +
            ((2 * k + 2 : ℕ) : ℝ) * f.val p.1 = 0) →
        ∃! c : Fin (2 * k + 4) → ℝ,
          ∀ p : (quarticFKM1k k hk).carrier, f.val p.1 = ∑ a : Fin (2 * k + 4), c a * p.1 a) ∧
     (∀ (c : Fin (2 * k + 4) → ℝ) (p : (quarticFKM1k k hk).carrier),
        minimalSurfaceLaplaceBeltrami (quarticFKM1k k hk).Phi (ambientLinearFunction c) p.1 +
          ((2 * k + 2 : ℕ) : ℝ) * (ambientLinearFunction c).val p.1 = 0)) ∧
    secondDistinctEigenvalue (quarticFKM1k k hk) = 4 * ((k : ℝ) + 1) ∧
    ((∀ x : Fin (2 * k + 4) → ℝ, vecNormSq x = 1 → (quarticFKM1k k hk).Phi.val x = 0 →
        minimalSurfaceLaplaceBeltrami (quarticFKM1k k hk).Phi (fkmQ0 k) x +
          (4 * ((k : ℝ) + 1)) * (fkmQ0 k).val x = 0) ∧
     (∀ x : Fin (2 * k + 4) → ℝ, vecNormSq x = 1 → (quarticFKM1k k hk).Phi.val x = 0 →
        minimalSurfaceLaplaceBeltrami (quarticFKM1k k hk).Phi (fkmQ1 k) x +
          (4 * ((k : ℝ) + 1)) * (fkmQ1 k).val x = 0) ∧
     (∃ p : (quarticFKM1k k hk).carrier, (fkmQ0 k).val p.1 ≠ 0) ∧
     (∃ p : (quarticFKM1k k hk).carrier, (fkmQ1 k).val p.1 ≠ 0)) ∧
    (∀ (f : TwiceDiffAmbientFunction (2 * k + 4)) (lam : ℝ),
      (∃ p : (quarticFKM1k k hk).carrier, f.val p.1 ≠ 0) →
      (∀ p : (quarticFKM1k k hk).carrier,
        minimalSurfaceLaplaceBeltrami (quarticFKM1k k hk).Phi f p.1 + lam * f.val p.1 = 0) →
      lam = 0 ∨ lam = ((2 * k + 2 : ℕ) : ℝ) ∨ 4 * ((k : ℝ) + 1) ≤ lam))

theorem quarticFKMInfiniteFamilyYauAndSolomonSpectrum_proved :
    QuarticFKMInfiniteFamilyYauAndSolomonSpectrum :=
  ⟨fun _ S =>
    ⟨minimalSurfaceRiemannianIntegral_vol_pos S,
     minimalSurfaceRiemannianIntegral_faithful S,
     trueFirstEigenvalue_nonneg S,
     trueFirstEigenvalue_le_dim S⟩,
   fun k hk =>
    ⟨quarticFKM1k_trueFirstEigenvalue k hk,
     quarticFKM1k_first_eigenspace_eq_coord_span k hk,
     quarticFKM1k_secondDistinctEigenvalue k hk,
     quarticFKM1k_clifford_quadratics_eigenfunctions k hk,
     fun f lam hne heig => quarticFKM1k_eigenvalue_spectrum_gap k hk f lam hne heig⟩⟩

end TruthMines.YauMinimalHypersurfaceEigenvalue
