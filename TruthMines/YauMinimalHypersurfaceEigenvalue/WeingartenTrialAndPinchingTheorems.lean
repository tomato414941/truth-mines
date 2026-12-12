import TruthMines.YauMinimalHypersurfaceEigenvalue.AsymmetricRayleighWeingartenPinching

/-!
# Pointwise Gauss-Weingarten, Green, Codazzi, Bochner, and Shifted Hessian Identities

Establishes pointwise differential and tangential-divergence identities on
`EmbeddedMinimalSphereHypersurface m` (`m ≥ 2`):

1. **Tangential Gradient Vanishing of Minimal-Hypersurface Mean Curvature**:
   - Proves directly from `S.hMinimal` (`scaledMeanCurvatureExpr S.Phi = 0` on `S.carrier`),
     `exists_coord_mvt_box`, and `intermediate_value_Icc` that for any `C³` defining function
     `Phi3` of `S`, the tangential gradient of `scaledMeanCurvatureExpr S.Phi` vanishes at every
     point of `S.carrier`.
2. **Pointwise Gauss-Weingarten, Green, Codazzi, and Bochner Tangential-Divergence Identities**:
   - Proves directly via `HasContPartialsOn` and Clairaut symmetry on `regularOpenSet S.Phi` all
     ambient tangential-Jacobian and divergence identities for `f X`, `ν`, `f ν - c_ν`,
     `g = P_x ∇f`, `f ∇_Σ h`, `f A g`, and `Z = P_x ((D g) g) - (div_Σ g) g` at every point of
     `S.carrier`, together with the shifted trace-free Hessian Cauchy-Schwarz inequality
     `(Δ_Σ f)² ≤ m (|∇²_Σ f|² + 2 β f ⟨∇²_Σ f, A⟩ + β² f² |A|²)`.
-/

set_option autoImplicit false

namespace TruthMines.YauMinimalHypersurfaceEigenvalue

open scoped BigOperators

/-! ## Section 1: Vanishing Tangential Gradient of `scaledMeanCurvatureExpr` on `S.carrier` -/

/-- On any `S : EmbeddedMinimalSphereHypersurface m` whose defining function admits a `C³`
extension (`HasContPartialsOn (regularOpenSet S.Phi) (scaledMeanCurvatureExpr S.Phi) gH`), the
directional derivative `∑ k, gH x k * v k` vanishes along every tangent vector `v`
(`∀ a, ∑ b, tangentialProjectorEntry S.Phi x a b * v b = v a`) at every point `x ∈ S.carrier`. -/
theorem minimalHypersurface_tangentialDeriv_scaledMeanCurvature_zero {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    {gH : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ}
    (hgH : HasContPartialsOn (regularOpenSet S.Phi) (scaledMeanCurvatureExpr S.Phi) gH)
    {x : Fin (m + 2) → ℝ} (hx1 : vecNormSq x = 1) (hx0 : S.Phi.val x = 0)
    {v : Fin (m + 2) → ℝ}
    (hv_tan : ∀ a : Fin (m + 2),
      (∑ b : Fin (m + 2), tangentialProjectorEntry S.Phi x a b * v b) = v a) :
    (∑ k : Fin (m + 2), gH x k * v k) = 0 := by
  have hreg : 0 < vecNormSq (sphereGradientVec S.Phi x) := S.hRegular x hx1 hx0
  have hP := tangentialProjector_basic_props S.Phi hx1 hreg
  let nu := sphereUnitNormalVec S.Phi x
  let wn := Real.sqrt (vecNormSq (sphereGradientVec S.Phi x))
  have hwn_pos : 0 < wn := Real.sqrt_pos.mpr hreg
  -- Orthogonality of x, nu, v:
  have hnu_norm : vecNormSq nu = 1 := by
    dsimp [nu]; unfold sphereUnitNormalVec vecNormSq
    simp_rw [div_pow, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
    change vecNormSq (sphereGradientVec S.Phi x) / wn ^ 2 = 1
    rw [Real.sq_sqrt (le_of_lt hreg), div_self (ne_of_gt hreg)]
  have hx_nu : (∑ k : Fin (m + 2), x k * nu k) = 0 := by
    dsimp [nu]; unfold sphereUnitNormalVec sphereGradientVec
    simp_rw [mul_div_assoc', div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
    have hnum :
        (∑ k : Fin (m + 2),
          x k * (S.Phi.grad x k - (∑ r : Fin (m + 2), S.Phi.grad x r * x r) * x k)) = 0 := by
      have hpt :
          ∀ k : Fin (m + 2),
            x k * (S.Phi.grad x k - (∑ r : Fin (m + 2), S.Phi.grad x r * x r) * x k) =
              S.Phi.grad x k * x k -
                (∑ r : Fin (m + 2), S.Phi.grad x r * x r) * (x k) ^ 2 := fun _ => by ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change (∑ k, S.Phi.grad x k * x k) - (∑ r, S.Phi.grad x r * x r) * vecNormSq x = 0
      rw [hx1]; ring
    rw [hnum, zero_div]
  have hx_v : (∑ k : Fin (m + 2), x k * v k) = 0 := by
    have hpt : ∀ k : Fin (m + 2), x k * v k =
        ∑ b : Fin (m + 2), (tangentialProjectorEntry S.Phi x b k * x k) * v b := by
      intro k
      rw [← hv_tan k, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => by rw [hP.1 k b]; ring)
    rw [Finset.sum_congr rfl (fun k _ => hpt k), Finset.sum_comm]
    refine Finset.sum_eq_zero (fun b _ => ?_)
    rw [← Finset.sum_mul, hP.2.1 b, zero_mul]
  have hnu_v : (∑ k : Fin (m + 2), nu k * v k) = 0 := by
    have hpt : ∀ k : Fin (m + 2), nu k * v k =
        ∑ b : Fin (m + 2), (tangentialProjectorEntry S.Phi x b k * nu k) * v b := by
      intro k
      rw [← hv_tan k, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => by rw [hP.1 k b]; ring)
    rw [Finset.sum_congr rfl (fun k _ => hpt k), Finset.sum_comm]
    refine Finset.sum_eq_zero (fun b _ => ?_)
    rw [← Finset.sum_mul, hP.2.2.1 b, zero_mul]
  have hgrad_v : (∑ k : Fin (m + 2), S.Phi.grad x k * v k) = 0 := by
    have hpt : ∀ k : Fin (m + 2),
        S.Phi.grad x k * v k =
          wn * (nu k * v k) + (∑ r : Fin (m + 2), S.Phi.grad x r * x r) * (x k * v k) := by
      intro k
      have hw_ne : Real.sqrt (vecNormSq (sphereGradientVec S.Phi x)) ≠ 0 := ne_of_gt hwn_pos
      change S.Phi.grad x k * v k =
        Real.sqrt (vecNormSq (sphereGradientVec S.Phi x)) *
          ((sphereGradientVec S.Phi x k / Real.sqrt (vecNormSq (sphereGradientVec S.Phi x))) * v k) +
          (∑ r : Fin (m + 2), S.Phi.grad x r * x r) * (x k * v k)
      have hsG : sphereGradientVec S.Phi x k =
          S.Phi.grad x k - (∑ r : Fin (m + 2), S.Phi.grad x r * x r) * x k := rfl
      field_simp [hw_ne]
      rw [hsG]; ring
    rw [Finset.sum_congr rfl (fun k _ => hpt k), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hnu_v, hx_v]
    ring
  have hgrad_nu : (∑ k : Fin (m + 2), S.Phi.grad x k * nu k) = wn := by
    have hpt : ∀ k : Fin (m + 2),
        S.Phi.grad x k * nu k =
          wn * (nu k) ^ 2 + (∑ r : Fin (m + 2), S.Phi.grad x r * x r) * (x k * nu k) := by
      intro k
      have hw_ne : Real.sqrt (vecNormSq (sphereGradientVec S.Phi x)) ≠ 0 := ne_of_gt hwn_pos
      change S.Phi.grad x k *
          (sphereGradientVec S.Phi x k / Real.sqrt (vecNormSq (sphereGradientVec S.Phi x))) =
        Real.sqrt (vecNormSq (sphereGradientVec S.Phi x)) *
          (sphereGradientVec S.Phi x k / Real.sqrt (vecNormSq (sphereGradientVec S.Phi x))) ^ 2 +
          (∑ r : Fin (m + 2), S.Phi.grad x r * x r) *
            (x k * (sphereGradientVec S.Phi x k / Real.sqrt (vecNormSq (sphereGradientVec S.Phi x))))
      have hsG : sphereGradientVec S.Phi x k =
          S.Phi.grad x k - (∑ r : Fin (m + 2), S.Phi.grad x r * x r) * x k := rfl
      field_simp [hw_ne]
      rw [hsG]; ring
    rw [Finset.sum_congr rfl (fun k _ => hpt k), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    change wn * vecNormSq nu + (∑ r, S.Phi.grad x r * x r) * (∑ k, x k * nu k) = wn
    rw [hnu_norm, hx_nu]; ring
  -- Spherical family γ(t, s) = (x + t v + s nu) / √(1 + t² ‖v‖² + s²):
  let ρ : ℝ → ℝ → ℝ := fun t s => Real.sqrt (1 + t ^ 2 * vecNormSq v + s ^ 2)
  let γ : ℝ → ℝ → Fin (m + 2) → ℝ := fun t s k => (x k + t * v k + s * nu k) / ρ t s
  have hρ_ge_one : ∀ t s : ℝ, 1 ≤ ρ t s := by
    intro t s
    dsimp [ρ]
    have h1 : (1 : ℝ) ≤ 1 + t ^ 2 * vecNormSq v + s ^ 2 := by
      linarith [mul_nonneg (sq_nonneg t) (vecNormSq_nonneg v), sq_nonneg s]
    simpa using Real.sqrt_le_sqrt h1
  have hγ_sphere : ∀ t s : ℝ, vecNormSq (γ t s) = 1 := by
    intro t s
    have hpos : 0 < 1 + t ^ 2 * vecNormSq v + s ^ 2 := by
      have := vecNormSq_nonneg v; positivity
    have hnum :
        vecNormSq (fun k => x k + t * v k + s * nu k) = 1 + t ^ 2 * vecNormSq v + s ^ 2 := by
      unfold vecNormSq
      have hpt : ∀ k : Fin (m + 2),
          (x k + t * v k + s * nu k) ^ 2 =
            (x k) ^ 2 + t ^ 2 * (v k) ^ 2 + s ^ 2 * (nu k) ^ 2 +
              2 * t * (x k * v k) + 2 * s * (x k * nu k) + 2 * t * s * (nu k * v k) :=
        fun _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      change vecNormSq x + t ^ 2 * vecNormSq v + s ^ 2 * vecNormSq nu +
          2 * t * (∑ k, x k * v k) + 2 * s * (∑ k, x k * nu k) +
          2 * t * s * (∑ k, nu k * v k) = _
      rw [hx1, hnu_norm, hx_v, hx_nu, hnu_v]; unfold vecNormSq; ring
    dsimp [γ, ρ]
    unfold vecNormSq
    simp_rw [div_pow, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
    change vecNormSq (fun k => x k + t * v k + s * nu k) /
        (Real.sqrt (1 + t ^ 2 * vecNormSq v + s ^ 2)) ^ 2 = 1
    rw [hnum, Real.sq_sqrt (le_of_lt hpos), div_self (ne_of_gt hpos)]
  have hγ_coord_le_one : ∀ (t s : ℝ) (k : Fin (m + 2)), |γ t s k| ≤ 1 := by
    intro t s k
    have hsq : (γ t s k) ^ 2 ≤ 1 := by
      rw [← hγ_sphere t s]
      unfold vecNormSq
      exact Finset.single_le_sum (fun j _ => sq_nonneg (γ t s j)) (Finset.mem_univ k)
    have habs : |γ t s k| = Real.sqrt ((γ t s k) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    rw [habs]; simpa using Real.sqrt_le_sqrt hsq
  have hnu_coord_le_one : ∀ k : Fin (m + 2), |nu k| ≤ 1 := by
    intro k
    have hsq : (nu k) ^ 2 ≤ 1 := by
      rw [← hnu_norm]; unfold vecNormSq
      exact Finset.single_le_sum (fun j _ => sq_nonneg (nu j)) (Finset.mem_univ k)
    rw [← Real.sqrt_sq_eq_abs]; simpa using Real.sqrt_le_sqrt hsq
  -- Key algebraic error bound: |(γ(t, s)_k - x_k) - (t v_k + s nu_k)| ≤ t² (‖v‖² + δ²) when |s| ≤ δ t:
  have hγ_approx :
      ∀ {t s δ : ℝ}, 0 < t → 0 ≤ δ → |s| ≤ δ * t →
        ∀ k : Fin (m + 2),
          |(γ t s k - x k) - (t * v k + s * nu k)| ≤ t ^ 2 * (vecNormSq v + δ ^ 2) := by
    intro t s δ ht hδ hs k
    have hρ1 : 1 ≤ ρ t s := hρ_ge_one t s
    have hρ_pos : 0 < ρ t s := lt_of_lt_of_le one_pos hρ1
    have hid : (γ t s k - x k) - (t * v k + s * nu k) = -(ρ t s - 1) * γ t s k := by
      have hm : ρ t s * γ t s k = x k + t * v k + s * nu k :=
        mul_div_cancel₀ _ (ne_of_gt hρ_pos)
      linarith
    rw [hid, abs_mul, abs_neg, abs_of_nonneg (by linarith)]
    have hs2 : s ^ 2 ≤ (δ * t) ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg (mul_nonneg hδ (le_of_lt ht))])
    have hρ_sq : (ρ t s) ^ 2 = 1 + t ^ 2 * vecNormSq v + s ^ 2 := by
      dsimp [ρ]; exact Real.sq_sqrt (by have := vecNormSq_nonneg v; positivity)
    have hρ_sub : ρ t s - 1 ≤ t ^ 2 * (vecNormSq v + δ ^ 2) := by
      have hprod : (ρ t s - 1) * (ρ t s + 1) = t ^ 2 * vecNormSq v + s ^ 2 := by linarith
      have h2 : (ρ t s - 1) * 2 ≤ (ρ t s - 1) * (ρ t s + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    calc
      (ρ t s - 1) * |γ t s k| ≤ (ρ t s - 1) * 1 :=
        mul_le_mul_of_nonneg_left (hγ_coord_le_one t s k) (by linarith)
      _ ≤ t ^ 2 * (vecNormSq v + δ ^ 2) := by linarith
  -- Proof by contradiction if L := |∑ k, gH x k * v k| > 0:
  by_contra hne
  set L := |∑ k : Fin (m + 2), gH x k * v k|
  have hL_pos : 0 < L := abs_pos.mpr hne
  let Gnorm : ℝ := 1 + ∑ k : Fin (m + 2), |gH x k|
  have hGnorm_pos : 0 < Gnorm := by
    dsimp [Gnorm]
    have : 0 ≤ ∑ k : Fin (m + 2), |gH x k| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  let Vnorm : ℝ := 1 + ∑ k : Fin (m + 2), |v k|
  have hVnorm_pos : 0 < Vnorm := by
    dsimp [Vnorm]
    have : 0 ≤ ∑ k : Fin (m + 2), |v k| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  let Pnorm : ℝ := 1 + ∑ k : Fin (m + 2), |S.Phi.grad x k|
  have hPnorm_pos : 0 < Pnorm := by
    dsimp [Pnorm]
    have : 0 ≤ ∑ k : Fin (m + 2), |S.Phi.grad x k| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  let Ncard : ℝ := ((m + 2 : ℕ) : ℝ)
  have hNcard_pos : 0 < Ncard := by dsimp [Ncard]; positivity
  set δ := L / (4 * Gnorm)
  have hδ_pos : 0 < δ := div_pos hL_pos (by positivity)
  obtain ⟨rU, hrU_pos, hboxU⟩ := exists_box_in_regularOpenSet S.Phi hreg
  have hxU : x ∈ regularOpenSet S.Phi := hreg
  -- Use continuity of S.Phi.grad and gH at x to choose radius r₀ ∈ (0, rU]:
  set ε₁ := (δ * wn) / (4 * (Vnorm + Ncard * (δ + 1)))
  have hε₁_pos : 0 < ε₁ := by
    dsimp [ε₁]
    have : 0 ≤ Ncard * (δ + 1) := by positivity
    positivity
  set ε₂ := L / (4 * (Vnorm + Ncard * (δ + 1)))
  have hε₂_pos : 0 < ε₂ := by
    dsimp [ε₂]
    have : 0 ≤ Ncard * (δ + 1) := by positivity
    positivity
  have hex_d1 :
      ∀ k : Fin (m + 2), ∃ d > (0 : ℝ), ∀ z : Fin (m + 2) → ℝ,
        dist z x < d → |S.Phi.grad z k - S.Phi.grad x k| < ε₁ := by
    intro k
    have hc : ContinuousAt (fun z => S.Phi.grad z k) x :=
      ((continuous_apply k).comp S.Phi.grad_continuous).continuousAt
    rw [Metric.continuousAt_iff] at hc
    obtain ⟨d, hd, hcd⟩ := hc ε₁ hε₁_pos
    exact ⟨d, hd, fun z hz => by simpa [Real.dist_eq] using hcd hz⟩
  have hex_d2 :
      ∀ k : Fin (m + 2), ∃ d > (0 : ℝ), ∀ z ∈ regularOpenSet S.Phi,
        dist z x < d → |gH z k - gH x k| < ε₂ := by
    intro k
    have hc := hgH.grad_contOn k x hxU
    rw [Metric.continuousWithinAt_iff] at hc
    obtain ⟨d, hd, hcd⟩ := hc ε₂ hε₂_pos
    exact ⟨d, hd, fun z hzU hz => by simpa [Real.dist_eq] using hcd hzU hz⟩
  choose d1 hd1_pos hd1 using hex_d1
  choose d2 hd2_pos hd2 using hex_d2
  have hmin1 : 0 < Finset.inf' Finset.univ Finset.univ_nonempty d1 :=
    (Finset.lt_inf'_iff _).mpr (fun k _ => hd1_pos k)
  have hmin2 : 0 < Finset.inf' Finset.univ Finset.univ_nonempty d2 :=
    (Finset.lt_inf'_iff _).mpr (fun k _ => hd2_pos k)
  set r₀ := min rU (min (Finset.inf' Finset.univ Finset.univ_nonempty d1 / 2)
                        (Finset.inf' Finset.univ Finset.univ_nonempty d2 / 2))
  have hr₀_pos : 0 < r₀ := lt_min hrU_pos (lt_min (by positivity) (by positivity))
  have hr₀_le_rU : r₀ ≤ rU := min_le_left _ _
  have hgrad_close :
      ∀ z : Fin (m + 2) → ℝ, (∀ j : Fin (m + 2), |z j - x j| ≤ r₀) →
        ∀ k : Fin (m + 2), |S.Phi.grad z k - S.Phi.grad x k| ≤ ε₁ := by
    intro z hz k
    have hlt_d1 : r₀ < d1 k := by
      have h1 : r₀ ≤ Finset.inf' Finset.univ Finset.univ_nonempty d1 / 2 :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      have h2 : Finset.inf' Finset.univ Finset.univ_nonempty d1 ≤ d1 k :=
        Finset.inf'_le d1 (Finset.mem_univ k)
      linarith [hd1_pos k]
    have hdist : dist z x < d1 k := by
      rw [dist_pi_lt_iff (hd1_pos k)]
      intro j; rw [Real.dist_eq]; exact lt_of_le_of_lt (hz j) hlt_d1
    exact le_of_lt (hd1 k z hdist)
  have hgH_close :
      ∀ z : Fin (m + 2) → ℝ, (∀ j : Fin (m + 2), |z j - x j| ≤ r₀) →
        ∀ k : Fin (m + 2), |gH z k - gH x k| ≤ ε₂ := by
    intro z hz k
    have hzU : z ∈ regularOpenSet S.Phi :=
      hboxU z (fun j => le_trans (hz j) hr₀_le_rU)
    have hlt_d2 : r₀ < d2 k := by
      have h1 : r₀ ≤ Finset.inf' Finset.univ Finset.univ_nonempty d2 / 2 :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have h2 : Finset.inf' Finset.univ Finset.univ_nonempty d2 ≤ d2 k :=
        Finset.inf'_le d2 (Finset.mem_univ k)
      linarith [hd2_pos k]
    have hdist : dist z x < d2 k := by
      rw [dist_pi_lt_iff (hd2_pos k)]
      intro j; rw [Real.dist_eq]; exact lt_of_le_of_lt (hz j) hlt_d2
    exact le_of_lt (hd2 k z hzU hdist)
  -- Choose a single small step t > 0:
  let C₂ : ℝ := vecNormSq v + δ ^ 2 + 1
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; have := vecNormSq_nonneg v; positivity
  let C₁ : ℝ := Vnorm + δ + C₂
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  set t := min 1 (min (r₀ / C₁) (min (1 / C₂)
    (min ((δ * wn) / (4 * C₂ * Pnorm)) (L / (4 * C₂ * Gnorm)))))
  have ht_pos : 0 < t :=
    lt_min one_pos (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have ht_le_r0 : t ≤ r₀ / C₁ := le_trans (min_le_right _ _) (min_le_left _ _)
  have ht_le_invC2 : t ≤ 1 / C₂ :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have ht_le_phi : t ≤ (δ * wn) / (4 * C₂ * Pnorm) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
  have ht_le_gH : t ≤ L / (4 * C₂ * Gnorm) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _)))
  have htC₂_le_one : t * C₂ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right ht_le_invC2 (le_of_lt hC₂_pos)
    rwa [one_div_mul_cancel (ne_of_gt hC₂_pos)] at this
  -- Uniform box and slope bounds for γ(t, s) when |s| ≤ δ * t:
  have hγ_in_r0 :
      ∀ s : ℝ, |s| ≤ δ * t → ∀ k : Fin (m + 2), |γ t s k - x k| ≤ r₀ := by
    intro s hs k
    have hap := hγ_approx ht_pos (le_of_lt hδ_pos) hs k
    have hvk_le : |v k| ≤ Vnorm := by
      dsimp [Vnorm]
      have : |v k| ≤ ∑ j : Fin (m + 2), |v j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ k)
      linarith
    have htri :
        |γ t s k - x k| ≤ |t * v k + s * nu k| + |(γ t s k - x k) - (t * v k + s * nu k)| := by
      calc
        |γ t s k - x k|
            = |(t * v k + s * nu k) + ((γ t s k - x k) - (t * v k + s * nu k))| :=
              congrArg abs (by ring)
        _ ≤ |t * v k + s * nu k| + |(γ t s k - x k) - (t * v k + s * nu k)| :=
              abs_add_le _ _
    have hlin : |t * v k + s * nu k| ≤ t * (Vnorm + δ) := by
      have h1 := abs_add_le (t * v k) (s * nu k)
      rw [abs_mul, abs_mul, abs_of_pos ht_pos] at h1
      have h2 : |s| * |nu k| ≤ (δ * t) * 1 :=
        mul_le_mul hs (hnu_coord_le_one k) (abs_nonneg _) (by positivity)
      have h3 : t * |v k| ≤ t * Vnorm := mul_le_mul_of_nonneg_left hvk_le (le_of_lt ht_pos)
      linarith
    have hquad : t ^ 2 * (vecNormSq v + δ ^ 2) ≤ t * C₂ := by
      have h1 : vecNormSq v + δ ^ 2 ≤ C₂ := by dsimp [C₂]; linarith
      have ht2 : t ^ 2 ≤ t := by
        calc
          t ^ 2 = t * t := sq t
          _ ≤ t * 1 := mul_le_mul_of_nonneg_left ht_le_one (le_of_lt ht_pos)
          _ = t := mul_one t
      calc
        t ^ 2 * (vecNormSq v + δ ^ 2) ≤ t ^ 2 * C₂ :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
        _ ≤ t * C₂ := mul_le_mul_of_nonneg_right ht2 (le_of_lt hC₂_pos)
    have htot : |γ t s k - x k| ≤ t * C₁ := by dsimp [C₁]; linarith
    have htC1 : t * C₁ ≤ r₀ := by
      have := mul_le_mul_of_nonneg_right ht_le_r0 (le_of_lt hC₁_pos)
      rwa [div_mul_cancel₀ _ (ne_of_gt hC₁_pos)] at this
    exact le_trans htot htC1
  -- Helper linear-approximation lemma from coordinate MVT:
  have hPhi_sign :
      0 ≤ S.Phi.val (γ t (δ * t)) ∧ S.Phi.val (γ t (-(δ * t))) ≤ 0 := by
    have hPhi_p := twiceDiff_val_hasContPartialsOn S.Phi (regularOpenSet S.Phi)
    have hbox_sub : ∀ z : Fin (m + 2) → ℝ, (∀ k, |z k - x k| ≤ r₀) → z ∈ regularOpenSet S.Phi :=
      fun z hz => hboxU z (fun k => le_trans (hz k) hr₀_le_rU)
    have heval :
        ∀ σ : ℝ, |σ| = 1 →
          |(S.Phi.val (γ t (σ * δ * t)) / t) - σ * δ * wn| ≤ (δ * wn) / 2 := by
      intro σ hσ
      have hs_abs : |σ * δ * t| ≤ δ * t := by
        rw [mul_assoc, abs_mul, hσ, one_mul, abs_of_pos (mul_pos hδ_pos ht_pos)]
      obtain ⟨ξ, hξ_box, _, hmvt⟩ :=
        exists_coord_mvt_box hPhi_p hbox_sub (hγ_in_r0 (σ * δ * t) hs_abs)
      rw [hx0, sub_zero] at hmvt
      let dq : Fin (m + 2) → ℝ := fun k => (γ t (σ * δ * t) k - x k) / t
      let wσ : Fin (m + 2) → ℝ := fun k => v k + σ * δ * nu k
      have hdiv :
          S.Phi.val (γ t (σ * δ * t)) / t = ∑ k : Fin (m + 2), S.Phi.grad (ξ k) k * dq k := by
        rw [hmvt, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k _ => by dsimp [dq]; ring)
      have hexact : (∑ k : Fin (m + 2), S.Phi.grad x k * wσ k) = σ * δ * wn := by
        dsimp [wσ]
        simp_rw [mul_add, Finset.sum_add_distrib]
        have h2 : (∑ k : Fin (m + 2), S.Phi.grad x k * (σ * δ * nu k)) =
            σ * δ * (∑ k : Fin (m + 2), S.Phi.grad x k * nu k) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
        rw [hgrad_v, h2, hgrad_nu]; ring
      rw [hdiv, ← hexact]
      -- Split difference into ∑ (grad(ξ_k) - grad(x)) dq_k + ∑ grad(x) (dq_k - wσ_k):
      have hsplit :
          (∑ k : Fin (m + 2), S.Phi.grad (ξ k) k * dq k) -
            (∑ k : Fin (m + 2), S.Phi.grad x k * wσ k) =
          (∑ k : Fin (m + 2), (S.Phi.grad (ξ k) k - S.Phi.grad x k) * dq k) +
            (∑ k : Fin (m + 2), S.Phi.grad x k * (dq k - wσ k)) := by
        simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hsplit]
      have hdq_err : ∀ k : Fin (m + 2), |dq k - wσ k| ≤ t * C₂ := by
        intro k
        have hap := hγ_approx ht_pos (le_of_lt hδ_pos) hs_abs k
        have hrew : dq k - wσ k = ((γ t (σ * δ * t) k - x k) -
            (t * v k + (σ * δ * t) * nu k)) / t := by
          dsimp [dq, wσ]; field_simp [ne_of_gt ht_pos]
        rw [hrew, abs_div, abs_of_pos ht_pos, div_le_iff₀ ht_pos]
        have hle_c2 : vecNormSq v + δ ^ 2 ≤ C₂ := by dsimp [C₂]; linarith
        calc
          |(γ t (σ * δ * t) k - x k) - (t * v k + (σ * δ * t) * nu k)|
              ≤ t ^ 2 * (vecNormSq v + δ ^ 2) := hap
          _ ≤ t ^ 2 * C₂ := mul_le_mul_of_nonneg_left hle_c2 (sq_nonneg t)
          _ = t * C₂ * t := by ring
      have hdq_abs : ∀ k : Fin (m + 2), |dq k| ≤ |v k| + δ + 1 := by
        intro k
        have h1 : |dq k| ≤ |wσ k| + |dq k - wσ k| := by
          calc
            |dq k| = |wσ k + (dq k - wσ k)| := congrArg abs (by ring)
            _ ≤ |wσ k| + |dq k - wσ k| := abs_add_le _ _
        have h2 : |wσ k| ≤ |v k| + δ := by
          dsimp [wσ]
          have ha := abs_add_le (v k) (σ * δ * nu k)
          rw [abs_mul, abs_mul, hσ, one_mul, abs_of_pos hδ_pos] at ha
          have hb : δ * |nu k| ≤ δ * 1 :=
            mul_le_mul_of_nonneg_left (hnu_coord_le_one k) (le_of_lt hδ_pos)
          linarith
        have h3 := le_trans (hdq_err k) htC₂_le_one
        linarith
      have hsum1 :
          |∑ k : Fin (m + 2), (S.Phi.grad (ξ k) k - S.Phi.grad x k) * dq k| ≤ (δ * wn) / 4 := by
        have hle1 :
            |∑ k : Fin (m + 2), (S.Phi.grad (ξ k) k - S.Phi.grad x k) * dq k| ≤
              ∑ k : Fin (m + 2), ε₁ * (|v k| + δ + 1) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun k _ => ?_))
          rw [abs_mul]
          have hg := hgrad_close (ξ k)
            (fun j => le_trans (hξ_box k j) (hγ_in_r0 (σ * δ * t) hs_abs j)) k
          exact mul_le_mul hg (hdq_abs k) (abs_nonneg _) (le_of_lt hε₁_pos)
        have hsum_dq :
            (∑ k : Fin (m + 2), (|v k| + δ + 1)) ≤ Vnorm + Ncard * (δ + 1) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          dsimp [Vnorm, Ncard]; linarith
        rw [← Finset.mul_sum] at hle1
        have hle2 : ε₁ * (∑ k : Fin (m + 2), (|v k| + δ + 1)) ≤
            ε₁ * (Vnorm + Ncard * (δ + 1)) :=
          mul_le_mul_of_nonneg_left hsum_dq (le_of_lt hε₁_pos)
        have heq1 : ε₁ * (Vnorm + Ncard * (δ + 1)) = (δ * wn) / 4 := by
          dsimp [ε₁]
          have hden_pos : 0 < Vnorm + Ncard * (δ + 1) := by
            have : 0 ≤ Ncard * (δ + 1) := by positivity
            positivity
          field_simp [ne_of_gt hden_pos]
        linarith
      have hsum2 :
          |∑ k : Fin (m + 2), S.Phi.grad x k * (dq k - wσ k)| ≤ (δ * wn) / 4 := by
        have hle1 :
            |∑ k : Fin (m + 2), S.Phi.grad x k * (dq k - wσ k)| ≤
              ∑ k : Fin (m + 2), |S.Phi.grad x k| * (t * C₂) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun k _ => ?_))
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hdq_err k) (abs_nonneg _)
        rw [← Finset.sum_mul] at hle1
        have hle2 : (∑ k : Fin (m + 2), |S.Phi.grad x k|) * (t * C₂) ≤ Pnorm * (t * C₂) :=
          mul_le_mul_of_nonneg_right (by dsimp [Pnorm]; linarith) (by positivity)
        have hle3 : Pnorm * (t * C₂) ≤ (δ * wn) / 4 := by
          have hm := mul_le_mul_of_nonneg_right ht_le_phi (show 0 ≤ C₂ * Pnorm by positivity)
          have hrew : ((δ * wn) / (4 * C₂ * Pnorm)) * (C₂ * Pnorm) = (δ * wn) / 4 := by
            field_simp [ne_of_gt hC₂_pos, ne_of_gt hPnorm_pos]
          linarith
        linarith
      exact le_trans (abs_add_le _ _) (by linarith)
    constructor
    · have hp := heval 1 (by norm_num)
      simp only [one_mul] at hp
      have hpos_q : 0 < S.Phi.val (γ t (δ * t)) / t := by
        have := (abs_le.mp hp).1
        have : 0 < δ * wn := mul_pos hδ_pos hwn_pos
        linarith
      exact le_of_lt ((div_pos_iff_of_pos_right ht_pos).mp hpos_q)
    · have hm := heval (-1) (by norm_num)
      have hrw : (-1 : ℝ) * δ * t = -(δ * t) := by ring
      rw [hrw] at hm
      have hneg_q : S.Phi.val (γ t (-(δ * t))) / t < 0 := by
        have := (abs_le.mp hm).2
        have : 0 < δ * wn := mul_pos hδ_pos hwn_pos
        linarith
      have hmul := mul_lt_mul_of_pos_right hneg_q ht_pos
      rw [div_mul_cancel₀ _ (ne_of_gt ht_pos), zero_mul] at hmul
      exact le_of_lt hmul
  -- Continuity of s ↦ S.Phi.val (γ t s) and 1D IVT on [-(δ * t), δ * t]:
  have hcont_s : Continuous (fun s : ℝ => S.Phi.val (γ t s)) := by
    refine S.Phi.continuous_val.comp (continuous_pi (fun k => ?_))
    dsimp [γ, ρ]
    have hden_cont : Continuous (fun s : ℝ => Real.sqrt (1 + t ^ 2 * vecNormSq v + s ^ 2)) :=
      ((continuous_const.add (continuous_id.pow 2)).sqrt)
    exact (continuous_const.add (continuous_id.mul continuous_const)).div hden_cont
      (fun s => ne_of_gt (lt_of_lt_of_le one_pos (hρ_ge_one t s)))
  have hab_s : -(δ * t) ≤ δ * t := by
    have : 0 < δ * t := mul_pos hδ_pos ht_pos
    linarith
  have hmem0 : (0 : ℝ) ∈ Set.Icc (S.Phi.val (γ t (-(δ * t)))) (S.Phi.val (γ t (δ * t))) :=
    ⟨hPhi_sign.2, hPhi_sign.1⟩
  obtain ⟨s₀, hs₀_mem, hs₀_zero⟩ :=
    intermediate_value_Icc hab_s hcont_s.continuousOn hmem0
  have hs₀_abs : |s₀| ≤ δ * t := abs_le.mpr hs₀_mem
  -- By S.hMinimal, scaledMeanCurvatureExpr S.Phi vanishes at both x and γ(t, s₀):
  have hH_x : scaledMeanCurvatureExpr S.Phi x = 0 := S.hMinimal x hx1 hx0
  have hH_γ : scaledMeanCurvatureExpr S.Phi (γ t s₀) = 0 :=
    S.hMinimal (γ t s₀) (hγ_sphere t s₀) hs₀_zero
  -- Apply coordinate MVT to scaledMeanCurvatureExpr S.Phi between x and γ(t, s₀):
  have hbox_sub : ∀ z : Fin (m + 2) → ℝ, (∀ k, |z k - x k| ≤ r₀) → z ∈ regularOpenSet S.Phi :=
    fun z hz => hboxU z (fun k => le_trans (hz k) hr₀_le_rU)
  obtain ⟨η, hη_box, _, hmvtH⟩ :=
    exists_coord_mvt_box hgH hbox_sub (hγ_in_r0 s₀ hs₀_abs)
  rw [hH_γ, hH_x, sub_self] at hmvtH
  let dq₀ : Fin (m + 2) → ℝ := fun k => (γ t s₀ k - x k) / t
  have hzero_sum : (∑ k : Fin (m + 2), gH (η k) k * dq₀ k) = 0 := by
    have hdiv : (0 : ℝ) / t = (∑ k : Fin (m + 2), gH (η k) k * (γ t s₀ k - x k)) / t :=
      congrArg (· / t) hmvtH
    rw [zero_div, div_eq_mul_inv, Finset.sum_mul] at hdiv
    exact (Finset.sum_congr rfl (fun k _ => by dsimp [dq₀]; ring)).trans hdiv.symm
  -- Bound |∑ gH x k * v k| = |∑ (gH x k - gH (η k) k) dq₀ k + ∑ gH x k (v k - dq₀ k)| ≤ 3 L / 4:
  have hdecomp :
      (∑ k : Fin (m + 2), gH x k * v k) =
        (∑ k : Fin (m + 2), (gH x k - gH (η k) k) * dq₀ k) +
          (∑ k : Fin (m + 2), gH x k * (v k - dq₀ k)) := by
    have h0 := hzero_sum
    have hid :
        (∑ k : Fin (m + 2), gH x k * v k) - (∑ k : Fin (m + 2), gH (η k) k * dq₀ k) =
          (∑ k : Fin (m + 2), (gH x k - gH (η k) k) * dq₀ k) +
            (∑ k : Fin (m + 2), gH x k * (v k - dq₀ k)) := by
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun _ _ => by ring)
    linarith
  have hdq₀_diff : ∀ k : Fin (m + 2), |v k - dq₀ k| ≤ δ + t * C₂ := by
    intro k
    have hap := hγ_approx ht_pos (le_of_lt hδ_pos) hs₀_abs k
    have hrew :
        v k - dq₀ k =
          -((s₀ / t) * nu k) - (((γ t s₀ k - x k) - (t * v k + s₀ * nu k)) / t) := by
      dsimp [dq₀]; field_simp [ne_of_gt ht_pos]; ring
    rw [hrew]
    have h1 := abs_sub (-(s₀ / t * nu k)) (((γ t s₀ k - x k) - (t * v k + s₀ * nu k)) / t)
    rw [abs_neg, abs_mul, abs_div, abs_div, abs_of_pos ht_pos] at h1
    have hs_div : |s₀| / t ≤ δ := (div_le_iff₀ ht_pos).mpr hs₀_abs
    have hnu1 : (|s₀| / t) * |nu k| ≤ δ * 1 :=
      mul_le_mul hs_div (hnu_coord_le_one k) (abs_nonneg _) (le_of_lt hδ_pos)
    have hq1 : |((γ t s₀ k - x k) - (t * v k + s₀ * nu k))| / t ≤ t * C₂ := by
      rw [div_le_iff₀ ht_pos]
      have hle_c2 : vecNormSq v + δ ^ 2 ≤ C₂ := by dsimp [C₂]; linarith
      calc
        |(γ t s₀ k - x k) - (t * v k + s₀ * nu k)|
            ≤ t ^ 2 * (vecNormSq v + δ ^ 2) := hap
        _ ≤ t ^ 2 * C₂ := mul_le_mul_of_nonneg_left hle_c2 (sq_nonneg t)
        _ = t * C₂ * t := by ring
    linarith
  have hdq₀_abs : ∀ k : Fin (m + 2), |dq₀ k| ≤ |v k| + δ + 1 := by
    intro k
    have h1 : |dq₀ k| ≤ |v k| + |v k - dq₀ k| := by
      calc
        |dq₀ k| = |v k - (v k - dq₀ k)| := congrArg abs (by ring)
        _ ≤ |v k| + |v k - dq₀ k| := abs_sub _ _
    have h2 := hdq₀_diff k
    linarith [htC₂_le_one]
  have hb1 :
      |∑ k : Fin (m + 2), (gH x k - gH (η k) k) * dq₀ k| ≤ L / 4 := by
    have hle1 :
        |∑ k : Fin (m + 2), (gH x k - gH (η k) k) * dq₀ k| ≤
          ∑ k : Fin (m + 2), ε₂ * (|v k| + δ + 1) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun k _ => ?_))
      rw [abs_mul, abs_sub_comm]
      have hg := hgH_close (η k)
        (fun j => le_trans (hη_box k j) (hγ_in_r0 s₀ hs₀_abs j)) k
      exact mul_le_mul hg (hdq₀_abs k) (abs_nonneg _) (le_of_lt hε₂_pos)
    rw [← Finset.mul_sum] at hle1
    have hsum_dq : (∑ k : Fin (m + 2), (|v k| + δ + 1)) ≤ Vnorm + Ncard * (δ + 1) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      dsimp [Vnorm, Ncard]; linarith
    have hle2 := mul_le_mul_of_nonneg_left hsum_dq (le_of_lt hε₂_pos)
    have heq2 : ε₂ * (Vnorm + Ncard * (δ + 1)) = L / 4 := by
      dsimp [ε₂]
      have hden_pos : 0 < Vnorm + Ncard * (δ + 1) := by
        have : 0 ≤ Ncard * (δ + 1) := by positivity
        positivity
      field_simp [ne_of_gt hden_pos]
    linarith
  have hb2 :
      |∑ k : Fin (m + 2), gH x k * (v k - dq₀ k)| ≤ L / 2 := by
    have hle1 :
        |∑ k : Fin (m + 2), gH x k * (v k - dq₀ k)| ≤
          ∑ k : Fin (m + 2), |gH x k| * (δ + t * C₂) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun k _ => ?_))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hdq₀_diff k) (abs_nonneg _)
    rw [← Finset.sum_mul] at hle1
    have hle2 : (∑ k : Fin (m + 2), |gH x k|) * (δ + t * C₂) ≤ Gnorm * (δ + t * C₂) :=
      mul_le_mul_of_nonneg_right (by dsimp [Gnorm]; linarith) (by positivity)
    have hδG : Gnorm * δ = L / 4 := by
      dsimp [δ]; field_simp [ne_of_gt hGnorm_pos]
    have htG : Gnorm * (t * C₂) ≤ L / 4 := by
      have hm := mul_le_mul_of_nonneg_right ht_le_gH (show 0 ≤ C₂ * Gnorm by positivity)
      have hrw : (L / (4 * C₂ * Gnorm)) * (C₂ * Gnorm) = L / 4 := by
        field_simp [ne_of_gt hC₂_pos, ne_of_gt hGnorm_pos]
      linarith
    linarith
  have hL_le : L ≤ L / 4 + L / 2 := by
    have hLeq :
        L = |(∑ k : Fin (m + 2), (gH x k - gH (η k) k) * dq₀ k) +
              (∑ k : Fin (m + 2), gH x k * (v k - dq₀ k))| := by
      dsimp [L]; rw [hdecomp]
    calc
      L = |(∑ k : Fin (m + 2), (gH x k - gH (η k) k) * dq₀ k) +
            (∑ k : Fin (m + 2), gH x k * (v k - dq₀ k))| := hLeq
      _ ≤ |∑ k : Fin (m + 2), (gH x k - gH (η k) k) * dq₀ k| +
            |∑ k : Fin (m + 2), gH x k * (v k - dq₀ k)| := abs_add_le _ _
      _ ≤ L / 4 + L / 2 := add_le_add hb1 hb2
  linarith

/-! ## Section 2: Pointwise Gauss-Weingarten, Green, Codazzi, and Bochner Divergence Identities -/

/-- Universal trace-Jacobian identity `div_Σ V(x) = ∑ a, (D^Σ V(x))_{a a}` whenever `P_x` is
symmetric (`P_x a b = P_x b a`). -/
lemma tangentialDivExpr_eq_trace_jacobian {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2))
    (DV : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ)
    {x : Fin (m + 2) → ℝ} (hx1 : vecNormSq x = 1)
    (hreg : 0 < vecNormSq (sphereGradientVec Phi x)) :
    tangentialDivExpr Phi DV x = ∑ a : Fin (m + 2), tangentialJacobianEntry Phi DV x a a := by
  have hPsym := (tangentialProjector_basic_props Phi hx1 hreg).1
  unfold tangentialDivExpr tangentialJacobianEntry
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [hPsym a b]; ring

/-- **Pointwise Weingarten Normal-Jacobian Identity `(D^Σ ν)_{a b} = -A_{a b}`**:
At every point `x` of `S : EmbeddedMinimalSphereHypersurface m` (`vecNormSq x = 1`,
`S.Phi.val x = 0`), the tangential Jacobian of `sphereUnitNormalVec S.Phi` equals minus the shape
operator `-shapeOperatorEntry S.Phi x`. -/
theorem weingarten_normal_jacobian_of_unit {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2))
    {x : Fin (m + 2) → ℝ} (hx1 : vecNormSq x = 1)
    (hreg : 0 < vecNormSq (sphereGradientVec Phi x))
    (a b : Fin (m + 2)) :
    tangentialJacobianEntry Phi (ambientUnitNormalDeriv Phi) x a b =
      -shapeOperatorEntry Phi x a b := by
  let P := tangentialProjectorEntry Phi x
  let nu := sphereUnitNormalVec Phi x
  let wn := Real.sqrt (vecNormSq (sphereGradientVec Phi x))
  have hwn_pos : 0 < wn := Real.sqrt_pos.mpr hreg
  have hwn_ne : wn ≠ 0 := ne_of_gt hwn_pos
  obtain ⟨hPsym, hPx, hPnu, _, _⟩ :
      (∀ i j : Fin (m + 2), P i j = P j i) ∧
      (∀ i : Fin (m + 2), ∑ j : Fin (m + 2), P i j * x j = 0) ∧
      (∀ i : Fin (m + 2), ∑ j : Fin (m + 2), P i j * nu j = 0) ∧
      (∀ i j : Fin (m + 2), ∑ k : Fin (m + 2), P i k * P k j = P i j) ∧
      (∑ i : Fin (m + 2), P i i) = (m : ℝ) :=
    tangentialProjector_basic_props Phi hx1 hreg
  have hw_eq : ∀ r : Fin (m + 2), sphereGradientVec Phi x r = wn * nu r := by
    intro r; dsimp [nu, wn]; unfold sphereUnitNormalVec
    rw [mul_div_cancel₀ _ hwn_ne]
  have hPx_col : (∑ c : Fin (m + 2), x c * P c b) = 0 := by
    have hp : ∀ c : Fin (m + 2), x c * P c b = P b c * x c := fun c => by rw [hPsym b c]; ring
    rw [Finset.sum_congr rfl (fun c _ => hp c), hPx b]
  have hPnu_col : (∑ c : Fin (m + 2), nu c * P c b) = 0 := by
    have hp : ∀ c : Fin (m + 2), nu c * P c b = P b c * nu c := fun c => by rw [hPsym b c]; ring
    rw [Finset.sum_congr rfl (fun c _ => hp c), hPnu b]
  have hgrad_P : (∑ c : Fin (m + 2), Phi.grad x c * P c b) = 0 := by
    have hp : ∀ c : Fin (m + 2),
        Phi.grad x c * P c b =
          wn * (nu c * P c b) + (∑ r : Fin (m + 2), Phi.grad x r * x r) * (x c * P c b) := by
      intro c
      have hsG : Phi.grad x c =
          sphereGradientVec Phi x c + (∑ r : Fin (m + 2), Phi.grad x r * x r) * x c := by
        unfold sphereGradientVec; ring
      rw [hsG, hw_eq c]; ring
    rw [Finset.sum_congr rfl (fun c _ => hp c), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hPnu_col, hPx_col]; ring
  have hdw_P :
      ∀ r : Fin (m + 2),
        (∑ c : Fin (m + 2), ambientSphereGradDeriv Phi x r c * P c b) =
          (∑ c : Fin (m + 2), Phi.hess x r c * P c b) -
            x r * (∑ k : Fin (m + 2), ∑ c : Fin (m + 2), x k * Phi.hess x k c * P c b) -
            (∑ k : Fin (m + 2), Phi.grad x k * x k) * P r b := by
    intro r
    unfold ambientSphereGradDeriv
    have hddot :
        ∀ c : Fin (m + 2),
          (∑ k : Fin (m + 2), (Phi.hess x k c * x k + Phi.grad x k * (if c = k then 1 else 0))) =
            (∑ k : Fin (m + 2), x k * Phi.hess x k c) + Phi.grad x c := by
      intro c
      rw [Finset.sum_add_distrib]
      have h1 : (∑ k : Fin (m + 2), Phi.hess x k c * x k) =
          ∑ k : Fin (m + 2), x k * Phi.hess x k c :=
        Finset.sum_congr rfl (fun _ _ => by ring)
      have h2 : (∑ k : Fin (m + 2), Phi.grad x k * (if c = k then (1 : ℝ) else 0)) =
          Phi.grad x c := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]
        have hoff : ∑ k ∈ Finset.univ.erase c,
            Phi.grad x k * (if c = k then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero (fun k hk => by simp [Ne.symm (Finset.ne_of_mem_erase hk)])
        rw [hoff, add_zero]; simp
      rw [h1, h2]
    have hpt :
        ∀ c : Fin (m + 2),
          (Phi.hess x r c -
            (((∑ k : Fin (m + 2), (Phi.hess x k c * x k + Phi.grad x k * (if c = k then 1 else 0))) * x r) +
              (∑ k : Fin (m + 2), Phi.grad x k * x k) * (if c = r then 1 else 0))) * P c b =
          Phi.hess x r c * P c b -
            x r * ((∑ k : Fin (m + 2), x k * Phi.hess x k c * P c b) + Phi.grad x c * P c b) -
            (∑ k : Fin (m + 2), Phi.grad x k * x k) * (if c = r then P r b else 0) := by
      intro c
      rw [hddot c]
      by_cases hcr : c = r
      · subst hcr; simp
        have hs1 : (∑ k : Fin (m + 2), x k * Phi.hess x k c) * x c * P c b =
            x c * ∑ k : Fin (m + 2), x k * Phi.hess x k c * P c b := by
          rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun _ _ => by ring)
        linarith
      · simp [hcr]
        have hs1 : (∑ k : Fin (m + 2), x k * Phi.hess x k c) * x r * P c b =
            x r * ∑ k : Fin (m + 2), x k * Phi.hess x k c * P c b := by
          rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun _ _ => by ring)
        linarith
    rw [Finset.sum_congr rfl (fun c _ => hpt c), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_add_distrib, hgrad_P, add_zero, Finset.sum_comm]
    have hdelta : (∑ c : Fin (m + 2), if c = r then P r b else 0) = P r b := by simp
    rw [← Finset.mul_sum, hdelta]
  have hx_nu : (∑ r : Fin (m + 2), nu r * x r) = 0 := by
    dsimp [nu]; unfold sphereUnitNormalVec sphereGradientVec
    simp_rw [div_mul_eq_mul_div, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
    have hnum :
        (∑ r : Fin (m + 2),
          (Phi.grad x r - (∑ k : Fin (m + 2), Phi.grad x k * x k) * x r) * x r) = 0 := by
      have hp : ∀ r : Fin (m + 2),
          (Phi.grad x r - (∑ k : Fin (m + 2), Phi.grad x k * x k) * x r) * x r =
            Phi.grad x r * x r - (∑ k : Fin (m + 2), Phi.grad x k * x k) * (x r) ^ 2 :=
        fun _ => by ring
      simp_rw [hp, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change (∑ r, Phi.grad x r * x r) - (∑ k, Phi.grad x k * x k) * vecNormSq x = 0
      rw [hx1]; ring
    rw [hnum, zero_div]
  have hdwn_P :
      (∑ c : Fin (m + 2),
        ((∑ r : Fin (m + 2), 2 * sphereGradientVec Phi x r * ambientSphereGradDeriv Phi x r c) /
          (2 * wn)) * P c b) =
      ∑ r : Fin (m + 2), ∑ c : Fin (m + 2), nu r * Phi.hess x r c * P c b := by
    have h1 :
        ∀ c : Fin (m + 2),
          ((∑ r : Fin (m + 2), 2 * sphereGradientVec Phi x r * ambientSphereGradDeriv Phi x r c) /
            (2 * wn)) * P c b =
          ∑ r : Fin (m + 2), nu r * (ambientSphereGradDeriv Phi x r c * P c b) := by
      intro c
      simp_rw [hw_eq]
      have hnum :
          (∑ r : Fin (m + 2), 2 * (wn * nu r) * ambientSphereGradDeriv Phi x r c) =
            (2 * wn) * ∑ r : Fin (m + 2), nu r * ambientSphereGradDeriv Phi x r c := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hnum, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hwn_ne), Finset.sum_mul]
      refine Finset.sum_congr rfl (fun _ _ => by ring)
    rw [Finset.sum_congr rfl (fun c _ => h1 c), Finset.sum_comm]
    have h2 :
        ∀ r : Fin (m + 2),
          (∑ c : Fin (m + 2), nu r * (ambientSphereGradDeriv Phi x r c * P c b)) =
            (∑ c : Fin (m + 2), nu r * Phi.hess x r c * P c b) -
              (nu r * x r) * (∑ k : Fin (m + 2), ∑ c : Fin (m + 2), x k * Phi.hess x k c * P c b) -
              (∑ k : Fin (m + 2), Phi.grad x k * x k) * (nu r * P r b) := by
      intro r
      rw [← Finset.mul_sum, hdw_P r]
      have hm : nu r * (∑ c : Fin (m + 2), Phi.hess x r c * P c b) =
          ∑ c : Fin (m + 2), nu r * Phi.hess x r c * P c b := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      linarith
    rw [Finset.sum_congr rfl (fun r _ => h2 r), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hx_nu, zero_mul, sub_zero, ← Finset.mul_sum, hPnu_col, mul_zero, sub_zero]
  unfold tangentialJacobianEntry ambientUnitNormalDeriv
  change (∑ c : Fin (m + 2),
    ((ambientSphereGradDeriv Phi x a c * wn -
      sphereGradientVec Phi x a *
        ((∑ r : Fin (m + 2), 2 * sphereGradientVec Phi x r * ambientSphereGradDeriv Phi x r c) /
          (2 * wn))) / wn ^ 2) * P c b) = -shapeOperatorEntry Phi x a b
  have hpull :
      (∑ c : Fin (m + 2),
        ((ambientSphereGradDeriv Phi x a c * wn -
          sphereGradientVec Phi x a *
            ((∑ r : Fin (m + 2), 2 * sphereGradientVec Phi x r * ambientSphereGradDeriv Phi x r c) /
              (2 * wn))) / wn ^ 2) * P c b) =
      (wn * (∑ c : Fin (m + 2), ambientSphereGradDeriv Phi x a c * P c b) -
        (wn * nu a) *
          (∑ c : Fin (m + 2),
            ((∑ r : Fin (m + 2), 2 * sphereGradientVec Phi x r * ambientSphereGradDeriv Phi x r c) /
              (2 * wn)) * P c b)) / wn ^ 2 := by
    rw [hw_eq a]
    have hp : ∀ c : Fin (m + 2),
        ((ambientSphereGradDeriv Phi x a c * wn -
          (wn * nu a) *
            ((∑ r : Fin (m + 2), 2 * sphereGradientVec Phi x r * ambientSphereGradDeriv Phi x r c) /
              (2 * wn))) / wn ^ 2) * P c b =
        (wn * (ambientSphereGradDeriv Phi x a c * P c b) -
          (wn * nu a) *
            (((∑ r : Fin (m + 2), 2 * sphereGradientVec Phi x r * ambientSphereGradDeriv Phi x r c) /
              (2 * wn)) * P c b)) * (wn ^ 2)⁻¹ :=
      fun _ => by rw [div_eq_mul_inv]; ring
    rw [Finset.sum_congr rfl (fun c _ => hp c), ← Finset.sum_mul, ← div_eq_mul_inv,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hpull, hdw_P a, hdwn_P]
  unfold shapeOperatorEntry
  change (wn * ((∑ c, Phi.hess x a c * P c b) -
        x a * (∑ r, ∑ c, x r * Phi.hess x r c * P c b) -
        (∑ k, Phi.grad x k * x k) * P a b) -
      (wn * nu a) * (∑ r, ∑ c, nu r * Phi.hess x r c * P c b)) / wn ^ 2 =
    -((-(∑ r, ∑ c, P a r * Phi.hess x r c * P c b) +
      (∑ k, Phi.grad x k * x k) * P a b) / wn)
  have hP_expand :
      (∑ r : Fin (m + 2), ∑ c : Fin (m + 2), P a r * Phi.hess x r c * P c b) =
        (∑ c : Fin (m + 2), Phi.hess x a c * P c b) -
          x a * (∑ r : Fin (m + 2), ∑ c : Fin (m + 2), x r * Phi.hess x r c * P c b) -
          nu a * (∑ r : Fin (m + 2), ∑ c : Fin (m + 2), nu r * Phi.hess x r c * P c b) := by
    have hrow :
        ∀ r : Fin (m + 2),
          (∑ c : Fin (m + 2), P a r * Phi.hess x r c * P c b) =
            (if a = r then ∑ c : Fin (m + 2), Phi.hess x r c * P c b else 0) -
              x a * (∑ c : Fin (m + 2), x r * Phi.hess x r c * P c b) -
              nu a * (∑ c : Fin (m + 2), nu r * Phi.hess x r c * P c b) := by
      intro r
      have hPr : P a r = (if a = r then 1 else 0) - x a * x r - nu a * nu r := rfl
      rw [hPr]
      by_cases har : a = r
      · subst har; simp [Finset.mul_sum]; rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun _ _ => by ring)
      · simp [har, Finset.mul_sum]; rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun _ _ => by ring)
    rw [Finset.sum_congr rfl (fun r _ => hrow r), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    have hdelta :
        (∑ r : Fin (m + 2), if a = r then ∑ c : Fin (m + 2), Phi.hess x r c * P c b else 0) =
          ∑ c : Fin (m + 2), Phi.hess x a c * P c b := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      have hoff : ∑ r ∈ Finset.univ.erase a,
          (if a = r then ∑ c : Fin (m + 2), Phi.hess x r c * P c b else 0) = 0 :=
        Finset.sum_eq_zero (fun r hr => by simp [Ne.symm (Finset.ne_of_mem_erase hr)])
      rw [hoff, add_zero]; simp
    rw [hdelta]
  rw [hP_expand]
  field_simp [hwn_ne]; ring


theorem pointwise_weingarten_normal_jacobian {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    {x : Fin (m + 2) → ℝ} (hx1 : vecNormSq x = 1) (hx0 : S.Phi.val x = 0)
    (a b : Fin (m + 2)) :
    tangentialJacobianEntry S.Phi (ambientUnitNormalDeriv S.Phi) x a b =
      -shapeOperatorEntry S.Phi x a b :=
  weingarten_normal_jacobian_of_unit S.Phi hx1 (S.hRegular x hx1 hx0) a b
/-- Closed-form ambient partial derivatives of `(f X)_a(y) = f(y) * y_a` and
`(f ν - c_ν)_a(y) = f(y) * ν_a(y) - c_{ν, a}`. -/
def ambientFXDeriv {m : ℕ} (f : TwiceDiffAmbientFunction (m + 2))
    (y : Fin (m + 2) → ℝ) (a b : Fin (m + 2)) : ℝ :=
  f.grad y b * y a + f.val y * (if b = a then 1 else 0)

noncomputable def ambientFNuDeriv {m : ℕ} (Phi f : TwiceDiffAmbientFunction (m + 2))
    (y : Fin (m + 2) → ℝ) (a b : Fin (m + 2)) : ℝ :=
  f.grad y b * sphereUnitNormalVec Phi y a + f.val y * ambientUnitNormalDeriv Phi y a b

lemma ambientFX_FNu_hasContPartialsOn {m : ℕ}
    (Phi f : TwiceDiffAmbientFunction (m + 2)) (cNu : Fin (m + 2) → ℝ) (a : Fin (m + 2)) :
    HasContPartialsOn (regularOpenSet Phi)
      (fun y => f.val y * y a) (fun y b => ambientFXDeriv f y a b) ∧
    HasContPartialsOn (regularOpenSet Phi)
      (fun y => f.val y * sphereUnitNormalVec Phi y a - cNu a)
      (fun y b => ambientFNuDeriv Phi f y a b) := by
  let U := regularOpenSet Phi
  have hB := ambient_basic_hasContPartialsOn Phi
  have hf_c : ContinuousOn f.val U := f.continuous_val.continuousOn
  have hf_p := twiceDiff_val_hasContPartialsOn f U
  refine ⟨?_, ?_⟩
  · unfold ambientFXDeriv
    exact hf_p.mul hf_c (continuous_apply a).continuousOn (HasContPartialsOn.coord U a)
  · have h1 := (hf_p.mul hf_c (hB.2.2.1 a).1 (hB.2.2.1 a).2).sub
      (HasContPartialsOn.const U (cNu a))
    have hgf :
        (fun y b => (f.grad y b * sphereUnitNormalVec Phi y a +
          f.val y * ambientUnitNormalDeriv Phi y a b) - 0) =
        (fun y b => ambientFNuDeriv Phi f y a b) := by
      funext y b; unfold ambientFNuDeriv; ring
    rwa [hgf] at h1

/-- **Pointwise Trial-Field Gauss-Weingarten Jacobian & Frobenius Identities**:
At every point `x` of `S : EmbeddedMinimalSphereHypersurface m` (`vecNormSq x = 1`,
`S.Phi.val x = 0`), for any `f : TwiceDiffAmbientFunction (m + 2)`:
1. `(D^Σ(f X))_{a b} = x_a * g_b + f(x) * P_{a b}` and
   `matFrobSq (D^Σ(f X)) = vecNormSq g + (m : ℝ) * f(x)²`,
2. `(D^Σ(f ν - c_ν))_{a b} = ν_a * g_b - f(x) * A_{a b}` and
   `matFrobSq (D^Σ(f ν - c_ν)) = vecNormSq g + shapeOperatorFrobSq S.Phi x * f(x)²`,
3. `matDot (D^Σ(f X)) (D^Σ(f ν - c_ν)) = 0`,
4. `(D^Σ g)_{a b} = H_Σ(f)_{a b} + ν_a * (A g)_b - x_a * g_b`,
   `matTrace (H_Σ(f)) = minimalSurfaceLaplaceBeltrami S.Phi f x`,
   `tangentialDivExpr S.Phi (ambientGradJacobian S.Phi f) x = minimalSurfaceLaplaceBeltrami S.Phi f x`,
   `matFrobSq (D^Σ g) = matFrobSq (H_Σ(f)) + vecNormSq (A g) + vecNormSq g`,
5. `matDot (D^Σ g) (D^Σ(f X)) = f(x) * minimalSurfaceLaplaceBeltrami S.Phi f x - vecNormSq g`,
6. `matDot (D^Σ g) (D^Σ(f ν - c_ν)) = ⟨A g, g⟩ - f(x) * matDot (H_Σ(f)) A`. -/
theorem pointwise_trial_field_jacobian_identities {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m) (f : TwiceDiffAmbientFunction (m + 2))
    {x : Fin (m + 2) → ℝ} (hx1 : vecNormSq x = 1) (hx0 : S.Phi.val x = 0) :
    let P := tangentialProjectorEntry S.Phi x
    let A := shapeOperatorEntry S.Phi x
    let nu := sphereUnitNormalVec S.Phi x
    let g := tangentialGradVec S.Phi f x
    let H := minimalSurfaceHessianEntry S.Phi f x
    let DfX := tangentialJacobianEntry S.Phi (ambientFXDeriv f) x
    let Dfnu := tangentialJacobianEntry S.Phi (ambientFNuDeriv S.Phi f) x
    let Dg := tangentialJacobianEntry S.Phi (ambientGradJacobian S.Phi f) x
    (∀ a b : Fin (m + 2), DfX a b = x a * g b + f.val x * P a b) ∧
    matFrobSq DfX = vecNormSq g + (m : ℝ) * (f.val x) ^ 2 ∧
    (∀ a b : Fin (m + 2), Dfnu a b = nu a * g b - f.val x * A a b) ∧
    matFrobSq Dfnu = vecNormSq g + shapeOperatorFrobSq S.Phi x * (f.val x) ^ 2 ∧
    matDot DfX Dfnu = 0 ∧
    (∀ a b : Fin (m + 2), Dg a b = H a b + nu a * (∑ c : Fin (m + 2), A b c * g c) - x a * g b) ∧
    matTrace H = minimalSurfaceLaplaceBeltrami S.Phi f x ∧
    tangentialDivExpr S.Phi (ambientGradJacobian S.Phi f) x =
      minimalSurfaceLaplaceBeltrami S.Phi f x ∧
    matFrobSq Dg =
      matFrobSq H + vecNormSq (fun a => ∑ c : Fin (m + 2), A a c * g c) + vecNormSq g ∧
    matDot Dg DfX = f.val x * minimalSurfaceLaplaceBeltrami S.Phi f x - vecNormSq g ∧
    matDot Dg Dfnu =
      (∑ a : Fin (m + 2), ∑ c : Fin (m + 2), g a * A a c * g c) - f.val x * matDot H A := by
  have hreg : 0 < vecNormSq (sphereGradientVec S.Phi x) := S.hRegular x hx1 hx0
  let P := tangentialProjectorEntry S.Phi x
  let A := shapeOperatorEntry S.Phi x
  let nu := sphereUnitNormalVec S.Phi x
  let g := tangentialGradVec S.Phi f x
  let H := minimalSurfaceHessianEntry S.Phi f x
  let DfX := tangentialJacobianEntry S.Phi (ambientFXDeriv f) x
  let Dfnu := tangentialJacobianEntry S.Phi (ambientFNuDeriv S.Phi f) x
  let Dg := tangentialJacobianEntry S.Phi (ambientGradJacobian S.Phi f) x
  obtain ⟨hPsym, hPx, hPnu, hPidem, hPtr⟩ :
      (∀ i j : Fin (m + 2), P i j = P j i) ∧
      (∀ i : Fin (m + 2), ∑ j : Fin (m + 2), P i j * x j = 0) ∧
      (∀ i : Fin (m + 2), ∑ j : Fin (m + 2), P i j * nu j = 0) ∧
      (∀ i j : Fin (m + 2), ∑ k : Fin (m + 2), P i k * P k j = P i j) ∧
      (∑ i : Fin (m + 2), P i i) = (m : ℝ) :=
    tangentialProjector_basic_props S.Phi hx1 hreg
  obtain ⟨hAsym, hPA, hAP, hAtr⟩ :
      (∀ i j : Fin (m + 2), A i j = A j i) ∧
      (∀ i j : Fin (m + 2), ∑ k : Fin (m + 2), P i k * A k j = A i j) ∧
      (∀ i j : Fin (m + 2), ∑ k : Fin (m + 2), A i k * P k j = A i j) ∧
      (∑ i : Fin (m + 2), A i i) = 0 :=
    shapeOperator_basic_props S hx1 hx0
  have hnu_norm : vecNormSq nu = 1 := by
    dsimp [nu]; rw [vecNormSq]; unfold sphereUnitNormalVec
    simp_rw [div_pow, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
    change vecNormSq (sphereGradientVec S.Phi x) /
        (Real.sqrt (vecNormSq (sphereGradientVec S.Phi x))) ^ 2 = 1
    rw [Real.sq_sqrt (le_of_lt hreg), div_self (ne_of_gt hreg)]
  have hx_nu : (∑ a : Fin (m + 2), x a * nu a) = 0 := by
    dsimp [nu]; unfold sphereUnitNormalVec sphereGradientVec
    simp_rw [mul_div_assoc', div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
    have hnum :
        (∑ a : Fin (m + 2),
          x a * (S.Phi.grad x a - (∑ k : Fin (m + 2), S.Phi.grad x k * x k) * x a)) = 0 := by
      have hp : ∀ a : Fin (m + 2),
          x a * (S.Phi.grad x a - (∑ k : Fin (m + 2), S.Phi.grad x k * x k) * x a) =
            S.Phi.grad x a * x a - (∑ k : Fin (m + 2), S.Phi.grad x k * x k) * (x a) ^ 2 :=
        fun _ => by ring
      simp_rw [hp, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change (∑ a, S.Phi.grad x a * x a) - (∑ k, S.Phi.grad x k * x k) * vecNormSq x = 0
      rw [hx1]; ring
    rw [hnum, zero_div]
  have hPg : ∀ a : Fin (m + 2), (∑ b : Fin (m + 2), P a b * g b) = g a := by
    intro a
    dsimp [g]; unfold tangentialGradVec
    have h1 :
        (∑ b : Fin (m + 2), P a b * ∑ c : Fin (m + 2), P b c * f.grad x c) =
          ∑ c : Fin (m + 2), (∑ b : Fin (m + 2), P a b * P b c) * f.grad x c := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun b _ => by ring)
    rw [h1]
    refine Finset.sum_congr rfl (fun c _ => by rw [hPidem a c])
  have hgx : (∑ a : Fin (m + 2), x a * g a) = 0 := by
    have hp : ∀ a : Fin (m + 2), x a * g a = ∑ b : Fin (m + 2), (P b a * x a) * g b := by
      intro a; rw [← hPg a, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => by rw [hPsym a b]; ring)
    rw [Finset.sum_congr rfl (fun a _ => hp a), Finset.sum_comm]
    refine Finset.sum_eq_zero (fun b _ => by rw [← Finset.sum_mul, hPx b, zero_mul])
  have hAx : ∀ b : Fin (m + 2), (∑ a : Fin (m + 2), A a b * x a) = 0 := by
    intro b
    have hp : ∀ a : Fin (m + 2), A a b * x a = ∑ k : Fin (m + 2), (P k a * x a) * A k b := by
      intro a
      rw [← hPA a b, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => by rw [hPsym a k]; ring)
    rw [Finset.sum_congr rfl (fun a _ => hp a), Finset.sum_comm]
    refine Finset.sum_eq_zero (fun k _ => by rw [← Finset.sum_mul, hPx k, zero_mul])
  have hAnu : ∀ b : Fin (m + 2), (∑ a : Fin (m + 2), A a b * nu a) = 0 := by
    intro b
    have hp : ∀ a : Fin (m + 2), A a b * nu a = ∑ k : Fin (m + 2), (P k a * nu a) * A k b := by
      intro a
      rw [← hPA a b, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => by rw [hPsym a k]; ring)
    rw [Finset.sum_congr rfl (fun a _ => hp a), Finset.sum_comm]
    refine Finset.sum_eq_zero (fun k _ => by rw [← Finset.sum_mul, hPnu k, zero_mul])
  have hDfX : ∀ a b : Fin (m + 2), DfX a b = x a * g b + f.val x * P a b := by
    intro a b
    dsimp [DfX, g, P]; unfold tangentialJacobianEntry ambientFXDeriv tangentialGradVec
    simp_rw [add_mul, Finset.sum_add_distrib]
    have h1 : (∑ c : Fin (m + 2), f.grad x c * x a * tangentialProjectorEntry S.Phi x c b) =
        x a * ∑ c : Fin (m + 2), tangentialProjectorEntry S.Phi x b c * f.grad x c := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      have hPs : tangentialProjectorEntry S.Phi x c b = tangentialProjectorEntry S.Phi x b c :=
        hPsym c b
      rw [hPs]; ring
    have h2 : (∑ c : Fin (m + 2),
        f.val x * (if c = a then (1 : ℝ) else 0) * tangentialProjectorEntry S.Phi x c b) =
        f.val x * tangentialProjectorEntry S.Phi x a b := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      have hoff : ∑ c ∈ Finset.univ.erase a,
          f.val x * (if c = a then (1 : ℝ) else 0) * tangentialProjectorEntry S.Phi x c b = 0 :=
        Finset.sum_eq_zero (fun c hc => by simp [Finset.ne_of_mem_erase hc])
      rw [hoff, add_zero]; simp
    rw [h1, h2]
  have hDfnu : ∀ a b : Fin (m + 2), Dfnu a b = nu a * g b - f.val x * A a b := by
    intro a b
    dsimp [Dfnu, g, nu, A]; unfold tangentialJacobianEntry ambientFNuDeriv tangentialGradVec
    simp_rw [add_mul, Finset.sum_add_distrib]
    have h1 : (∑ c : Fin (m + 2),
        f.grad x c * sphereUnitNormalVec S.Phi x a * tangentialProjectorEntry S.Phi x c b) =
        sphereUnitNormalVec S.Phi x a *
          ∑ c : Fin (m + 2), tangentialProjectorEntry S.Phi x b c * f.grad x c := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      have hPs : tangentialProjectorEntry S.Phi x c b = tangentialProjectorEntry S.Phi x b c :=
        hPsym c b
      rw [hPs]; ring
    have h2 : (∑ c : Fin (m + 2),
        f.val x * ambientUnitNormalDeriv S.Phi x a c * tangentialProjectorEntry S.Phi x c b) =
        -f.val x * shapeOperatorEntry S.Phi x a b := by
      have hp : ∀ c : Fin (m + 2),
          f.val x * ambientUnitNormalDeriv S.Phi x a c * tangentialProjectorEntry S.Phi x c b =
            f.val x * (ambientUnitNormalDeriv S.Phi x a c * tangentialProjectorEntry S.Phi x c b) :=
        fun _ => by ring
      rw [Finset.sum_congr rfl (fun c _ => hp c), ← Finset.mul_sum]
      change f.val x * tangentialJacobianEntry S.Phi (ambientUnitNormalDeriv S.Phi) x a b = _
      rw [pointwise_weingarten_normal_jacobian S hx1 hx0 a b]; ring
    rw [h1, h2]; ring
  have hP_frob : matFrobSq P = (m : ℝ) := by
    unfold matFrobSq
    have hrow : ∀ a : Fin (m + 2), (∑ b : Fin (m + 2), (P a b) ^ 2) = P a a := by
      intro a
      have hp : ∀ b : Fin (m + 2), (P a b) ^ 2 = P a b * P b a :=
        fun b => by rw [hPsym b a]; ring
      rw [Finset.sum_congr rfl (fun b _ => hp b), hPidem a a]
    rw [Finset.sum_congr rfl (fun a _ => hrow a), hPtr]
  have hDfX_frob : matFrobSq DfX = vecNormSq g + (m : ℝ) * (f.val x) ^ 2 := by
    unfold matFrobSq
    simp_rw [hDfX]
    have hcol :
        ∀ b : Fin (m + 2),
          (∑ a : Fin (m + 2), (x a * g b + f.val x * P a b) ^ 2) =
            (g b) ^ 2 + (f.val x) ^ 2 * ∑ a : Fin (m + 2), (P a b) ^ 2 := by
      intro b
      have hp : ∀ a : Fin (m + 2),
          (x a * g b + f.val x * P a b) ^ 2 =
            (g b) ^ 2 * (x a) ^ 2 + 2 * f.val x * g b * (P b a * x a) +
              (f.val x) ^ 2 * (P a b) ^ 2 :=
        fun a => by rw [hPsym a b]; ring
      rw [Finset.sum_congr rfl (fun a _ => hp a), Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      change (g b) ^ 2 * vecNormSq x + 2 * f.val x * g b * (∑ a, P b a * x a) +
          (f.val x) ^ 2 * (∑ a, (P a b) ^ 2) = _
      rw [hx1, hPx b]; ring
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun b _ => hcol b),
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    change vecNormSq g + (f.val x) ^ 2 * matFrobSq P = _
    rw [hP_frob]; ring
  have hDfnu_frob :
      matFrobSq Dfnu = vecNormSq g + shapeOperatorFrobSq S.Phi x * (f.val x) ^ 2 := by
    unfold matFrobSq
    simp_rw [hDfnu]
    have hcol :
        ∀ b : Fin (m + 2),
          (∑ a : Fin (m + 2), (nu a * g b - f.val x * A a b) ^ 2) =
            (g b) ^ 2 + (f.val x) ^ 2 * ∑ a : Fin (m + 2), (A a b) ^ 2 := by
      intro b
      have hp : ∀ a : Fin (m + 2),
          (nu a * g b - f.val x * A a b) ^ 2 =
            (g b) ^ 2 * (nu a) ^ 2 - 2 * f.val x * g b * (A a b * nu a) +
              (f.val x) ^ 2 * (A a b) ^ 2 := fun _ => by ring
      rw [Finset.sum_congr rfl (fun a _ => hp a), Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      change (g b) ^ 2 * vecNormSq nu - 2 * f.val x * g b * (∑ a, A a b * nu a) +
          (f.val x) ^ 2 * (∑ a, (A a b) ^ 2) = _
      rw [hnu_norm, hAnu b]; ring
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun b _ => hcol b),
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    change vecNormSq g + (f.val x) ^ 2 * shapeOperatorFrobSq S.Phi x = _
    ring
  have hDfX_Dfnu_orth : matDot DfX Dfnu = 0 := by
    unfold matDot
    simp_rw [hDfX, hDfnu]
    rw [Finset.sum_comm]
    have hcol :
        ∀ b : Fin (m + 2),
          (∑ a : Fin (m + 2), (x a * g b + f.val x * P a b) * (nu a * g b - f.val x * A a b)) =
            -(f.val x) ^ 2 * A b b := by
      intro b
      have hp : ∀ a : Fin (m + 2),
          (x a * g b + f.val x * P a b) * (nu a * g b - f.val x * A a b) =
            (g b) ^ 2 * (x a * nu a) - f.val x * g b * (A a b * x a) +
              f.val x * g b * (P b a * nu a) - (f.val x) ^ 2 * (P b a * A a b) :=
        fun a => by rw [hPsym a b]; ring
      rw [Finset.sum_congr rfl (fun a _ => hp a), Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, hx_nu, hAx b, hPnu b, hPA b b]
      ring
    rw [Finset.sum_congr rfl (fun b _ => hcol b), ← Finset.mul_sum, hAtr, mul_zero]
  have hPH : ∀ a b : Fin (m + 2), (∑ k : Fin (m + 2), P a k * H k b) = H a b := by
    intro a b
    have hp : ∀ k : Fin (m + 2),
        P a k * H k b =
          (∑ r : Fin (m + 2), ∑ l : Fin (m + 2), (P a k * P k r) * (f.hess x r l * P l b)) +
            (∑ r : Fin (m + 2), nu r * f.grad x r) * (P a k * A k b) -
            (∑ r : Fin (m + 2), x r * f.grad x r) * (P a k * P k b) := by
      intro k
      dsimp [H]; unfold minimalSurfaceHessianEntry
      change P a k * ((∑ r, ∑ l, P k r * f.hess x r l * P l b) +
          (∑ r, nu r * f.grad x r) * A k b - (∑ r, x r * f.grad x r) * P k b) = _
      have h1 : P a k * (∑ r : Fin (m + 2), ∑ l : Fin (m + 2), P k r * f.hess x r l * P l b) =
          ∑ r : Fin (m + 2), ∑ l : Fin (m + 2), (P a k * P k r) * (f.hess x r l * P l b) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      rw [mul_sub, mul_add, h1]; ring
    rw [Finset.sum_congr rfl (fun k _ => hp k), Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hPA a b, hPidem a b]
    have hdouble :
        (∑ k : Fin (m + 2), ∑ r : Fin (m + 2), ∑ l : Fin (m + 2),
          (P a k * P k r) * (f.hess x r l * P l b)) =
        ∑ r : Fin (m + 2), ∑ l : Fin (m + 2), P a r * f.hess x r l * P l b := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [← Finset.sum_mul, hPidem a r]; ring
    rw [hdouble]; rfl
  have hHx : ∀ b : Fin (m + 2), (∑ a : Fin (m + 2), H a b * x a) = 0 := by
    intro b
    have hp : ∀ a : Fin (m + 2), H a b * x a = ∑ k : Fin (m + 2), (P k a * x a) * H k b := by
      intro a; rw [← hPH a b, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => by rw [hPsym a k]; ring)
    rw [Finset.sum_congr rfl (fun a _ => hp a), Finset.sum_comm]
    refine Finset.sum_eq_zero (fun k _ => by rw [← Finset.sum_mul, hPx k, zero_mul])
  have hHnu : ∀ b : Fin (m + 2), (∑ a : Fin (m + 2), H a b * nu a) = 0 := by
    intro b
    have hp : ∀ a : Fin (m + 2), H a b * nu a = ∑ k : Fin (m + 2), (P k a * nu a) * H k b := by
      intro a; rw [← hPH a b, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => by rw [hPsym a k]; ring)
    rw [Finset.sum_congr rfl (fun a _ => hp a), Finset.sum_comm]
    refine Finset.sum_eq_zero (fun k _ => by rw [← Finset.sum_mul, hPnu k, zero_mul])
  have hDg :
      ∀ a b : Fin (m + 2),
        Dg a b = H a b + nu a * (∑ c : Fin (m + 2), A b c * g c) - x a * g b := by
    intro a b
    have hdP_P :
        ∀ c : Fin (m + 2),
          (∑ d : Fin (m + 2), ambientProjectorDeriv S.Phi x a c d * P d b) =
            -(P a b * x c + x a * P c b) + (A a b * nu c + nu a * A c b) := by
      intro c
      unfold ambientProjectorDeriv
      have hp :
          ∀ d : Fin (m + 2),
            (0 - ((if d = a then 1 else 0) * x c + x a * (if d = c then 1 else 0)) -
              (ambientUnitNormalDeriv S.Phi x a d * nu c +
                nu a * ambientUnitNormalDeriv S.Phi x c d)) * P d b =
            -(if d = a then x c * P a b else 0) -
              (if d = c then x a * P c b else 0) -
              nu c * (ambientUnitNormalDeriv S.Phi x a d * P d b) -
              nu a * (ambientUnitNormalDeriv S.Phi x c d * P d b) := by
        intro d
        by_cases hda : d = a <;> by_cases hdc : d = c
        · subst hda; subst hdc; simp; ring
        · subst hda; simp [hdc]; ring
        · subst hdc; simp [hda]; ring
        · simp [hda, hdc]; ring
      change (∑ d, (0 - ((if d = a then 1 else 0) * x c + x a * (if d = c then 1 else 0)) -
          (ambientUnitNormalDeriv S.Phi x a d * nu c +
            nu a * ambientUnitNormalDeriv S.Phi x c d)) * P d b) = _
      rw [Finset.sum_congr rfl (fun d _ => hp d), Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hd1 : (∑ d : Fin (m + 2), if d = a then x c * P a b else 0) = x c * P a b := by simp
      have hd2 : (∑ d : Fin (m + 2), if d = c then x a * P c b else 0) = x a * P c b := by simp
      have hw1 : (∑ d : Fin (m + 2), ambientUnitNormalDeriv S.Phi x a d * P d b) = -A a b :=
        pointwise_weingarten_normal_jacobian S hx1 hx0 a b
      have hw2 : (∑ d : Fin (m + 2), ambientUnitNormalDeriv S.Phi x c d * P d b) = -A c b :=
        pointwise_weingarten_normal_jacobian S hx1 hx0 c b
      rw [Finset.sum_neg_distrib, hd1, hd2, hw1, hw2]; ring
    have hA_gf :
        (∑ c : Fin (m + 2), A c b * f.grad x c) = ∑ k : Fin (m + 2), A b k * g k := by
      dsimp [g]; unfold tangentialGradVec
      have hrhs :
          (∑ k : Fin (m + 2), A b k * ∑ c : Fin (m + 2), P k c * f.grad x c) =
            ∑ c : Fin (m + 2), (∑ k : Fin (m + 2), A b k * P k c) * f.grad x c := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hrhs]
      refine Finset.sum_congr rfl (fun c _ => by rw [hAP b c, hAsym b c])
    have hP_gf : (∑ c : Fin (m + 2), P c b * f.grad x c) = g b := by
      dsimp [g]; unfold tangentialGradVec
      refine Finset.sum_congr rfl (fun c _ => by rw [hPsym c b])
    dsimp [Dg]; unfold tangentialJacobianEntry ambientGradJacobian
    change (∑ d, (∑ c, (ambientProjectorDeriv S.Phi x a c d * f.grad x c +
        P a c * f.hess x c d)) * P d b) = _
    have hswap :
        (∑ d : Fin (m + 2),
          (∑ c : Fin (m + 2), (ambientProjectorDeriv S.Phi x a c d * f.grad x c +
            P a c * f.hess x c d)) * P d b) =
        (∑ c : Fin (m + 2),
          (∑ d : Fin (m + 2), ambientProjectorDeriv S.Phi x a c d * P d b) * f.grad x c) +
          (∑ c : Fin (m + 2), ∑ d : Fin (m + 2), P a c * f.hess x c d * P d b) := by
      simp_rw [Finset.sum_mul, add_mul, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun _ _ => by ring))
      · rw [Finset.sum_comm]
    rw [hswap]
    have hfirst :
        (∑ c : Fin (m + 2),
          (∑ d : Fin (m + 2), ambientProjectorDeriv S.Phi x a c d * P d b) * f.grad x c) =
        -(∑ c : Fin (m + 2), x c * f.grad x c) * P a b - x a * g b +
          (∑ c : Fin (m + 2), nu c * f.grad x c) * A a b +
          nu a * (∑ k : Fin (m + 2), A b k * g k) := by
      simp_rw [hdP_P]
      have hp : ∀ c : Fin (m + 2),
          (-(P a b * x c + x a * P c b) + (A a b * nu c + nu a * A c b)) * f.grad x c =
            -P a b * (x c * f.grad x c) - x a * (P c b * f.grad x c) +
              A a b * (nu c * f.grad x c) + nu a * (A c b * f.grad x c) :=
        fun _ => by ring
      rw [Finset.sum_congr rfl (fun c _ => hp c), Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum, hP_gf, hA_gf]
      ring
    rw [hfirst]
    dsimp [H]; unfold minimalSurfaceHessianEntry
    change (-(∑ c, x c * f.grad x c) * P a b - x a * g b +
        (∑ c, nu c * f.grad x c) * A a b + nu a * (∑ k, A b k * g k)) +
      (∑ c, ∑ d, P a c * f.hess x c d * P d b) =
      ((∑ r, ∑ l, P a r * f.hess x r l * P l b) +
        (∑ r, nu r * f.grad x r) * A a b - (∑ r, x r * f.grad x r) * P a b) +
      nu a * (∑ c, A b c * g c) - x a * g b
    ring
  have htrH : matTrace H = minimalSurfaceLaplaceBeltrami S.Phi f x := by
    unfold matTrace
    have htrP_hess :
        (∑ a : Fin (m + 2), ∑ r : Fin (m + 2), ∑ l : Fin (m + 2),
          P a r * f.hess x r l * P l a) =
        (∑ r : Fin (m + 2), f.hess x r r) -
          (∑ r : Fin (m + 2), ∑ l : Fin (m + 2), x r * f.hess x r l * x l) -
          (∑ r : Fin (m + 2), ∑ l : Fin (m + 2), nu r * f.hess x r l * nu l) := by
      have h1 :
          (∑ a : Fin (m + 2), ∑ r : Fin (m + 2), ∑ l : Fin (m + 2),
            P a r * f.hess x r l * P l a) =
          ∑ r : Fin (m + 2), ∑ l : Fin (m + 2), P l r * f.hess x r l := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        have hp : ∀ a : Fin (m + 2), P a r * f.hess x r l * P l a = (P l a * P a r) * f.hess x r l :=
          fun _ => by ring
        rw [Finset.sum_congr rfl (fun a _ => hp a), ← Finset.sum_mul, hPidem l r]
      rw [h1]
      have h2 :
          ∀ r l : Fin (m + 2),
            P l r * f.hess x r l =
              (if l = r then f.hess x r l else 0) -
                x r * f.hess x r l * x l - nu r * f.hess x r l * nu l := by
        intro r l
        have hPlr : P l r = (if l = r then 1 else 0) - x l * x r - nu l * nu r := rfl
        rw [hPlr]
        by_cases hlr : l = r
        · subst hlr; simp; ring
        · simp [hlr]; ring
      simp_rw [h2, Finset.sum_sub_distrib]
      have hdiag :
          (∑ r : Fin (m + 2), ∑ l : Fin (m + 2), if l = r then f.hess x r l else 0) =
            ∑ r : Fin (m + 2), f.hess x r r :=
        Finset.sum_congr rfl (fun r _ => by simp)
      rw [hdiag]
    dsimp [H]; unfold minimalSurfaceHessianEntry
    change (∑ a, ((∑ r, ∑ l, P a r * f.hess x r l * P l a) +
        (∑ r, nu r * f.grad x r) * A a a - (∑ r, x r * f.grad x r) * P a a)) = _
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [htrP_hess, hAtr, hPtr]
    unfold minimalSurfaceLaplaceBeltrami
    dsimp [nu]
    have hgx_f : (∑ r : Fin (m + 2), x r * f.grad x r) = ∑ r : Fin (m + 2), f.grad x r * x r :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hgx_f]; ring
  have hdiv_g :
      tangentialDivExpr S.Phi (ambientGradJacobian S.Phi f) x =
        minimalSurfaceLaplaceBeltrami S.Phi f x := by
    rw [tangentialDivExpr_eq_trace_jacobian S.Phi _ hx1 hreg]
    change (∑ a : Fin (m + 2), Dg a a) = _
    simp_rw [hDg]
    have hAnu_g : (∑ a : Fin (m + 2), nu a * (∑ c : Fin (m + 2), A a c * g c)) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hp : ∀ c : Fin (m + 2), (∑ a : Fin (m + 2), nu a * (A a c * g c)) =
          (∑ a : Fin (m + 2), A a c * nu a) * g c := by
        intro c; rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      rw [Finset.sum_congr rfl (fun c _ => hp c)]
      refine Finset.sum_eq_zero (fun c _ => by rw [hAnu c, zero_mul])
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hAnu_g, hgx]
    change matTrace H + 0 - 0 = _
    rw [htrH]; ring
  have hDg_frob :
      matFrobSq Dg =
        matFrobSq H + vecNormSq (fun a => ∑ c : Fin (m + 2), A a c * g c) + vecNormSq g := by
    unfold matFrobSq
    simp_rw [hDg]
    have hcol :
        ∀ b : Fin (m + 2),
          (∑ a : Fin (m + 2), (H a b + nu a * (∑ c : Fin (m + 2), A b c * g c) - x a * g b) ^ 2) =
            (∑ a : Fin (m + 2), (H a b) ^ 2) +
              (∑ c : Fin (m + 2), A b c * g c) ^ 2 + (g b) ^ 2 := by
      intro b
      set ag := ∑ c : Fin (m + 2), A b c * g c
      have hp : ∀ a : Fin (m + 2),
          (H a b + nu a * ag - x a * g b) ^ 2 =
            (H a b) ^ 2 + ag ^ 2 * (nu a) ^ 2 + (g b) ^ 2 * (x a) ^ 2 +
              2 * ag * (H a b * nu a) - 2 * g b * (H a b * x a) -
              2 * ag * g b * (x a * nu a) := fun _ => by ring
      rw [Finset.sum_congr rfl (fun a _ => hp a), Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum]
      change (∑ a, (H a b) ^ 2) + ag ^ 2 * vecNormSq nu + (g b) ^ 2 * vecNormSq x +
          2 * ag * (∑ a, H a b * nu a) - 2 * g b * (∑ a, H a b * x a) -
          2 * ag * g b * (∑ a, x a * nu a) = _
      rw [hnu_norm, hx1, hHnu b, hHx b, hx_nu]; ring
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun b _ => hcol b),
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
    rfl
  have hDg_DfX :
      matDot Dg DfX = f.val x * minimalSurfaceLaplaceBeltrami S.Phi f x - vecNormSq g := by
    unfold matDot
    simp_rw [hDg, hDfX]
    rw [Finset.sum_comm]
    have hcol :
        ∀ b : Fin (m + 2),
          (∑ a : Fin (m + 2),
            (H a b + nu a * (∑ c : Fin (m + 2), A b c * g c) - x a * g b) *
              (x a * g b + f.val x * P a b)) =
          f.val x * H b b - (g b) ^ 2 := by
      intro b
      set ag := ∑ c : Fin (m + 2), A b c * g c
      have hp : ∀ a : Fin (m + 2),
          (H a b + nu a * ag - x a * g b) * (x a * g b + f.val x * P a b) =
            g b * (H a b * x a) + f.val x * (P b a * H a b) +
              ag * g b * (x a * nu a) + f.val x * ag * (P b a * nu a) -
              (g b) ^ 2 * (x a) ^ 2 - f.val x * g b * (P b a * x a) :=
        fun a => by rw [hPsym a b]; ring
      rw [Finset.sum_congr rfl (fun a _ => hp a), Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      change g b * (∑ a, H a b * x a) + f.val x * (∑ a, P b a * H a b) +
          ag * g b * (∑ a, x a * nu a) + f.val x * ag * (∑ a, P b a * nu a) -
          (g b) ^ 2 * vecNormSq x - f.val x * g b * (∑ a, P b a * x a) = _
      rw [hHx b, hPH b b, hx_nu, hPnu b, hx1, hPx b]; ring
    rw [Finset.sum_congr rfl (fun b _ => hcol b), Finset.sum_sub_distrib, ← Finset.mul_sum]
    change f.val x * matTrace H - vecNormSq g = _
    rw [htrH]
  have hDg_Dfnu :
      matDot Dg Dfnu =
        (∑ a : Fin (m + 2), ∑ c : Fin (m + 2), g a * A a c * g c) - f.val x * matDot H A := by
    unfold matDot
    simp_rw [hDg, hDfnu]
    have hrow_sum :
        ∀ b : Fin (m + 2),
          (∑ a : Fin (m + 2),
            (H a b + nu a * (∑ c : Fin (m + 2), A b c * g c) - x a * g b) *
              (nu a * g b - f.val x * A a b)) =
          g b * (∑ c : Fin (m + 2), A b c * g c) -
            f.val x * (∑ a : Fin (m + 2), H a b * A a b) := by
      intro b
      set ag := ∑ c : Fin (m + 2), A b c * g c
      have hp : ∀ a : Fin (m + 2),
          (H a b + nu a * ag - x a * g b) * (nu a * g b - f.val x * A a b) =
            g b * (H a b * nu a) - f.val x * (H a b * A a b) +
              ag * g b * (nu a) ^ 2 - f.val x * ag * (A a b * nu a) -
              (g b) ^ 2 * (x a * nu a) + f.val x * g b * (A a b * x a) :=
        fun _ => by ring
      rw [Finset.sum_congr rfl (fun a _ => hp a), Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      change g b * (∑ a, H a b * nu a) - f.val x * (∑ a, H a b * A a b) +
          ag * g b * vecNormSq nu - f.val x * ag * (∑ a, A a b * nu a) -
          (g b) ^ 2 * (∑ a, x a * nu a) + f.val x * g b * (∑ a, A a b * x a) = _
      rw [hHnu b, hnu_norm, hAnu b, hx_nu, hAx b]; ring
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun b _ => hrow_sum b),
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
    · rw [Finset.sum_comm]
  exact ⟨hDfX, hDfX_frob, hDfnu, hDfnu_frob, hDfX_Dfnu_orth,
    hDg, htrH, hdiv_g, hDg_frob, hDg_DfX, hDg_Dfnu⟩

/-- **Pointwise Green First-Order Tangential Divergence Identity**:
For `W_{f, h}(y) = f(y) ∇_Σ h(y)`, `W_{f, h}` is tangent to `S.carrier`, has continuous partials on
`regularOpenSet S.Phi`, and satisfies
`div_Σ(f ∇_Σ h)(x) = ⟨∇_Σ f(x), ∇_Σ h(x)⟩ + f(x) Δ_Σ h(x)` at every `x ∈ S.carrier`. -/
theorem pointwise_green_divergence_identity {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    (f h : TwiceDiffAmbientFunction (m + 2)) :
    ∃ DW : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ,
      (∀ a : Fin (m + 2),
        HasContPartialsOn (regularOpenSet S.Phi)
          (fun y => f.val y * tangentialGradVec S.Phi h y a)
          (fun y b => DW y a b)) ∧
      (∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → S.Phi.val x = 0 →
        (∀ a : Fin (m + 2),
          (∑ b : Fin (m + 2),
            tangentialProjectorEntry S.Phi x a b *
              (f.val x * tangentialGradVec S.Phi h x b)) =
          f.val x * tangentialGradVec S.Phi h x a) ∧
        tangentialDivExpr S.Phi DW x =
          (∑ a : Fin (m + 2),
            tangentialGradVec S.Phi f x a * tangentialGradVec S.Phi h x a) +
          f.val x * minimalSurfaceLaplaceBeltrami S.Phi h x) := by
  let U := regularOpenSet S.Phi
  let DW : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ :=
    fun y a b => f.grad y b * tangentialGradVec S.Phi h y a +
      f.val y * ambientGradJacobian S.Phi h y a b
  refine ⟨DW, ?_, ?_⟩
  · intro a
    exact (twiceDiff_val_hasContPartialsOn f U).mul
      f.continuous_val.continuousOn
      (tangentialGradVec_hasContPartialsOn S.Phi h a).1
      (tangentialGradVec_hasContPartialsOn S.Phi h a).2
  · intro x hx1 hx0
    have hreg : 0 < vecNormSq (sphereGradientVec S.Phi x) := S.hRegular x hx1 hx0
    obtain ⟨hPsym, _, _, hPidem, _⟩ := tangentialProjector_basic_props S.Phi hx1 hreg
    have hdiv_h := (pointwise_trial_field_jacobian_identities S h hx1 hx0).2.2.2.2.2.2.2.1
    refine ⟨?_, ?_⟩
    · intro a
      unfold tangentialGradVec
      have h1 :
          (∑ b : Fin (m + 2),
            tangentialProjectorEntry S.Phi x a b *
              (f.val x * ∑ c : Fin (m + 2), tangentialProjectorEntry S.Phi x b c * h.grad x c)) =
          f.val x * ∑ c : Fin (m + 2),
            (∑ b : Fin (m + 2),
              tangentialProjectorEntry S.Phi x a b * tangentialProjectorEntry S.Phi x b c) *
              h.grad x c := by
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun _ _ => by ring)
      rw [h1]
      congr 1
      refine Finset.sum_congr rfl (fun c _ => by rw [hPidem a c])
    · unfold tangentialDivExpr
      dsimp [DW]
      have hp :
          ∀ a b : Fin (m + 2),
            tangentialProjectorEntry S.Phi x a b *
              (f.grad x b * tangentialGradVec S.Phi h x a +
                f.val x * ambientGradJacobian S.Phi h x a b) =
            (tangentialProjectorEntry S.Phi x a b * f.grad x b) * tangentialGradVec S.Phi h x a +
              f.val x * (tangentialProjectorEntry S.Phi x a b * ambientGradJacobian S.Phi h x a b) :=
        fun _ _ => by ring
      simp_rw [hp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      change (∑ a, tangentialGradVec S.Phi f x a * tangentialGradVec S.Phi h x a) +
          f.val x * tangentialDivExpr S.Phi (ambientGradJacobian S.Phi h) x = _
      rw [hdiv_h]


/-! ## Section 2b: Pointwise Codazzi and Bochner-Reilly Tangential Divergence Identities -/

/-- If two `C¹` functions `F₁, F₂` on an open set `U ⊆ ℝ^n` agree at all unit-sphere points
`{y ∈ U | vecNormSq y = 1}`, then their directional derivatives at any `x ∈ U` with `vecNormSq x = 1`
agree along every sphere-tangent vector `v` (`∑ k, x k * v k = 0`). -/
lemma sphere_tangentialDeriv_eq_of_eqOn_sphere {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) {F₁ F₂ : (Fin n → ℝ) → ℝ}
    {g₁ g₂ : (Fin n → ℝ) → Fin n → ℝ}
    (hF₁ : HasContPartialsOn U F₁ g₁) (hF₂ : HasContPartialsOn U F₂ g₂)
    (heq_sph : ∀ y ∈ U, vecNormSq y = 1 → F₁ y = F₂ y)
    {x v : Fin n → ℝ} (hxU : x ∈ U) (hx1 : vecNormSq x = 1)
    (hxv : (∑ k : Fin n, x k * v k) = 0) :
    (∑ k : Fin n, g₁ x k * v k) = ∑ k : Fin n, g₂ x k * v k := by
  let D : (Fin n → ℝ) → ℝ := fun y => F₁ y - F₂ y
  let gD : (Fin n → ℝ) → Fin n → ℝ := fun y k => g₁ y k - g₂ y k
  have hD : HasContPartialsOn U D gD := hF₁.sub hF₂
  suffices hzero : (∑ k : Fin n, gD x k * v k) = 0 by
    have hsub : (∑ k : Fin n, g₁ x k * v k) - (∑ k : Fin n, g₂ x k * v k) =
        ∑ k : Fin n, gD x k * v k := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => by dsimp [gD]; ring)
    linarith
  by_contra hne
  set gap := |∑ k : Fin n, gD x k * v k|
  have hgap_pos : 0 < gap := abs_pos.mpr hne
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hU x hxU
  set r := r₀ / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hball : ∀ z : Fin n → ℝ, (∀ k : Fin n, |z k - x k| ≤ r) → z ∈ U := by
    intro z hz
    apply hr₀_sub
    rw [Metric.mem_ball, dist_pi_lt_iff hr₀_pos]
    intro k; rw [Real.dist_eq]
    have hzk := hz k
    dsimp [r] at hzk; linarith
  let Mv : ℝ := 1 + ∑ k : Fin n, |v k|
  let Mg : ℝ := 1 + ∑ k : Fin n, |gD x k|
  have hMv_pos : 0 < Mv := by
    dsimp [Mv]
    have : (0 : ℝ) ≤ ∑ k : Fin n, |v k| := Finset.sum_nonneg (fun k _ => abs_nonneg _)
    linarith
  have hMg_pos : 0 < Mg := by
    dsimp [Mg]
    have : (0 : ℝ) ≤ ∑ k : Fin n, |gD x k| := Finset.sum_nonneg (fun k _ => abs_nonneg _)
    linarith
  let eps₁ : ℝ := gap / (4 * Mv)
  have heps₁_pos : 0 < eps₁ := div_pos hgap_pos (by positivity)
  have hcont : ∀ k : Fin n, ∃ δ > 0, ∀ y ∈ U, dist y x < δ → |gD y k - gD x k| < eps₁ := by
    intro k
    have hc : ContinuousWithinAt (fun y => gD y k) U x := hD.grad_contOn k x hxU
    rw [Metric.continuousWithinAt_iff] at hc
    obtain ⟨δ, hδ_pos, hδ⟩ := hc eps₁ heps₁_pos
    exact ⟨δ, hδ_pos, fun y hy hdist => by simpa [Real.dist_eq] using hδ hy hdist⟩
  choose δf hδf_pos hδf using hcont
  have hδ_fin : ∃ δ₀ > 0, ∀ k : Fin n, δ₀ ≤ δf k := by
    by_cases hn0 : n = 0
    · subst hn0; exact ⟨1, zero_lt_one, fun k => Fin.elim0 k⟩
    · have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
      refine ⟨Finset.univ.inf' hne_univ δf,
        (Finset.lt_inf'_iff hne_univ).mpr (fun k _ => hδf_pos k),
        fun k => Finset.inf'_le δf (Finset.mem_univ k)⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le⟩ := hδ_fin
  let Vsq : ℝ := vecNormSq v
  have hVsq_nn : 0 ≤ Vsq := Finset.sum_nonneg (fun k _ => sq_nonneg (v k))
  let Bstep : ℝ := 1 + Mv + Vsq
  have hBstep_pos : 0 < Bstep := by dsimp [Bstep]; positivity
  set t := min 1 (min (r / (2 * Bstep)) (min (δ₀ / (2 * Bstep))
    (gap / (4 * ((n : ℝ) + 1) * (Vsq + 1) * (Mg + ((n : ℝ) + 1) * eps₁)))))
  have ht_pos : 0 < t := by
    refine lt_min zero_lt_one (lt_min (div_pos hr_pos (by positivity))
      (lt_min (div_pos hδ₀_pos (by positivity)) ?_))
    positivity
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have ht_le_r : t ≤ r / (2 * Bstep) := le_trans (min_le_right _ _) (min_le_left _ _)
  have ht_le_d0 : t ≤ δ₀ / (2 * Bstep) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have ht_le_rem :
      t ≤ gap / (4 * ((n : ℝ) + 1) * (Vsq + 1) * (Mg + ((n : ℝ) + 1) * eps₁)) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  let s : ℝ := Real.sqrt (1 + t ^ 2 * Vsq)
  have hs_rad_ge : 1 ≤ 1 + t ^ 2 * Vsq := by
    have : 0 ≤ t ^ 2 * Vsq := mul_nonneg (sq_nonneg t) hVsq_nn
    linarith
  have hs_ge_one : 1 ≤ s := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ s := Real.sqrt_le_sqrt hs_rad_ge
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge_one
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hs_sq : s ^ 2 = 1 + t ^ 2 * Vsq := Real.sq_sqrt (by linarith)
  let y : Fin n → ℝ := fun k => (x k + t * v k) / s
  have hy_unit : vecNormSq y = 1 := by
    unfold vecNormSq
    dsimp [y]
    simp_rw [div_pow, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
    have hnum : (∑ k : Fin n, (x k + t * v k) ^ 2) = 1 + t ^ 2 * Vsq := by
      have hp : ∀ k : Fin n, (x k + t * v k) ^ 2 =
          (x k) ^ 2 + 2 * t * (x k * v k) + t ^ 2 * (v k) ^ 2 := fun _ => by ring
      simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum]
      change vecNormSq x + 2 * t * (∑ k, x k * v k) + t ^ 2 * Vsq = 1 + t ^ 2 * Vsq
      rw [hx1, hxv]; ring
    rw [hnum, hs_sq, div_self (by linarith)]
  have hy_coord_le : ∀ k : Fin n, |y k| ≤ 1 := by
    intro k
    have hle : (y k) ^ 2 ≤ 1 := by
      rw [← hy_unit]; unfold vecNormSq
      exact Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ k)
    have h1 : |y k| ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa [sq_abs] using hle
    have h2 : (|y k| - 1) * (|y k| + 1) ≤ 0 := by linarith
    have h3 : 0 < |y k| + 1 := by linarith [abs_nonneg (y k)]
    by_contra hgt
    have : 0 < (|y k| - 1) * (|y k| + 1) := mul_pos (by linarith) h3
    linarith
  have hs_sub_le : s - 1 ≤ t ^ 2 * Vsq := by
    have hprod : (s - 1) * (s + 1) = t ^ 2 * Vsq := by linarith [hs_sq]
    have hs_sub_nn : 0 ≤ s - 1 := by linarith
    calc s - 1 ≤ (s - 1) * (s + 1) := le_mul_of_one_le_right hs_sub_nn (by linarith)
      _ = t ^ 2 * Vsq := hprod
  have hquot_err : ∀ k : Fin n, |(y k - x k) / t - v k| ≤ t * Vsq := by
    intro k
    have hid : (y k - x k) / t - v k = -(((s - 1) / t) * y k) := by
      dsimp [y]; field_simp [hs_ne, ne_of_gt ht_pos]; ring
    rw [hid, abs_neg, abs_mul]
    have hst_nn : 0 ≤ (s - 1) / t := div_nonneg (by linarith) (le_of_lt ht_pos)
    rw [abs_of_nonneg hst_nn]
    have hst_le : (s - 1) / t ≤ t * Vsq := by
      rw [div_le_iff₀ ht_pos]
      calc s - 1 ≤ t ^ 2 * Vsq := hs_sub_le
        _ = (t * Vsq) * t := by ring
    calc ((s - 1) / t) * |y k| ≤ (t * Vsq) * 1 :=
          mul_le_mul hst_le (hy_coord_le k) (abs_nonneg _) (by positivity)
      _ = t * Vsq := mul_one _
  have hy_step_le : ∀ k : Fin n, |y k - x k| ≤ t * Bstep := by
    intro k
    have hv_le : |v k| ≤ Mv := by
      dsimp [Mv]
      have : |v k| ≤ ∑ j : Fin n, |v j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ k)
      linarith
    have h1 := hquot_err k
    have h2 : |y k - x k| = t * |(y k - x k) / t| := by
      rw [abs_div, abs_of_pos ht_pos, mul_div_cancel₀ _ (ne_of_gt ht_pos)]
    have h3 : |(y k - x k) / t| ≤ |v k| + t * Vsq := by
      have htri : |(y k - x k) / t| ≤ |((y k - x k) / t - v k)| + |v k| := by
        calc |(y k - x k) / t| = |((y k - x k) / t - v k) + v k| := by ring_nf
          _ ≤ |((y k - x k) / t - v k)| + |v k| := abs_add_le _ _
      linarith
    have hB : |v k| + t * Vsq ≤ Bstep := by
      dsimp [Bstep]
      have htV : t * Vsq ≤ 1 * Vsq := mul_le_mul_of_nonneg_right ht_le_one hVsq_nn
      linarith
    rw [h2]
    exact mul_le_mul_of_nonneg_left (le_trans h3 hB) (le_of_lt ht_pos)
  have hy_in_box : ∀ k : Fin n, |y k - x k| ≤ r := by
    intro k
    have h1 := hy_step_le k
    have h2 : t * Bstep ≤ r / 2 := by
      have := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hBstep_pos)).mp ht_le_r
      linarith
    linarith
  have hyU : y ∈ U := hball y hy_in_box
  obtain ⟨ξ, hξ_box, hξU, hmvt⟩ := exists_coord_mvt_box hD hball hy_in_box
  have hDy : D y = 0 := by dsimp [D]; rw [heq_sph y hyU hy_unit, sub_self]
  have hDx : D x = 0 := by dsimp [D]; rw [heq_sph x hxU hx1, sub_self]
  rw [hDy, hDx, sub_zero] at hmvt
  have hsum_zero : (∑ k : Fin n, gD (ξ k) k * ((y k - x k) / t)) = 0 := by
    have hp : ∀ k : Fin n, gD (ξ k) k * ((y k - x k) / t) =
        (gD (ξ k) k * (y k - x k)) / t := fun _ => by ring
    simp_rw [hp, div_eq_mul_inv, ← Finset.sum_mul, ← hmvt, zero_mul]
  have hξ_close : ∀ k : Fin n, |gD (ξ k) k - gD x k| ≤ eps₁ := by
    intro k
    apply le_of_lt (hδf k (ξ k) (hξU k) ?_)
    rw [dist_pi_lt_iff (hδf_pos k)]
    intro j; rw [Real.dist_eq]
    have h1 := le_trans (hξ_box k j) (hy_step_le j)
    have h2 : t * Bstep ≤ δ₀ / 2 := by
      have := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hBstep_pos)).mp ht_le_d0
      linarith
    have h3 := hδ₀_le k
    linarith
  have hdecomp :
      (∑ k : Fin n, gD x k * v k) =
        (∑ k : Fin n, (gD x k - gD (ξ k) k) * v k) +
        (∑ k : Fin n, gD (ξ k) k * (v k - (y k - x k) / t)) := by
    have hp : ∀ k : Fin n,
        gD x k * v k =
          (gD x k - gD (ξ k) k) * v k +
          gD (ξ k) k * (v k - (y k - x k) / t) +
          gD (ξ k) k * ((y k - x k) / t) := fun _ => by ring
    rw [Finset.sum_congr rfl (fun k _ => hp k), Finset.sum_add_distrib,
      Finset.sum_add_distrib, hsum_zero, add_zero]
  have hpart1 :
      |∑ k : Fin n, (gD x k - gD (ξ k) k) * v k| ≤ gap / 4 := by
    calc |∑ k : Fin n, (gD x k - gD (ξ k) k) * v k|
      _ ≤ ∑ k : Fin n, |(gD x k - gD (ξ k) k) * v k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin n, eps₁ * |v k| := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          have habs_g : |gD x k - gD (ξ k) k| = |gD (ξ k) k - gD x k| := abs_sub_comm _ _
          rw [abs_mul, habs_g]
          exact mul_le_mul_of_nonneg_right (hξ_close k) (abs_nonneg _)
      _ = eps₁ * ∑ k : Fin n, |v k| := (Finset.mul_sum _ _ _).symm
      _ ≤ eps₁ * Mv := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt heps₁_pos)
          dsimp [Mv]; linarith
      _ = gap / 4 := by dsimp [eps₁]; field_simp [ne_of_gt hMv_pos]
  have hpart2 :
      |∑ k : Fin n, gD (ξ k) k * (v k - (y k - x k) / t)| ≤ gap / 4 := by
    have hgξ_le : ∀ k : Fin n, |gD (ξ k) k| ≤ Mg + ((n : ℝ) + 1) * eps₁ := by
      intro k
      have htri : |gD (ξ k) k| ≤ |gD (ξ k) k - gD x k| + |gD x k| := by
        calc |gD (ξ k) k| = |(gD (ξ k) k - gD x k) + gD x k| := by ring_nf
          _ ≤ |gD (ξ k) k - gD x k| + |gD x k| := abs_add_le _ _
      have hgx : |gD x k| ≤ Mg := by
        dsimp [Mg]
        have : |gD x k| ≤ ∑ j : Fin n, |gD x j| :=
          Finset.single_le_sum (fun j _ => abs_nonneg (gD x j)) (Finset.mem_univ k)
        linarith
      have h1 := hξ_close k
      have hn_ge : (0 : ℝ) ≤ (n : ℝ) * eps₁ := by positivity
      linarith
    calc |∑ k : Fin n, gD (ξ k) k * (v k - (y k - x k) / t)|
      _ ≤ ∑ k : Fin n, |gD (ξ k) k * (v k - (y k - x k) / t)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin n, (Mg + ((n : ℝ) + 1) * eps₁) * (t * (Vsq + 1)) := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          have habs_v : |v k - (y k - x k) / t| = |(y k - x k) / t - v k| := abs_sub_comm _ _
          rw [abs_mul, habs_v]
          refine mul_le_mul (hgξ_le k) ?_ (abs_nonneg _) (by positivity)
          have hq := hquot_err k
          have ht_nn : 0 ≤ t := le_of_lt ht_pos
          have hexp : t * (Vsq + 1) = t * Vsq + t := by ring
          rw [hexp]; linarith
      _ = (n : ℝ) * ((Mg + ((n : ℝ) + 1) * eps₁) * (t * (Vsq + 1))) := by simp
      _ ≤ ((n : ℝ) + 1) * ((Mg + ((n : ℝ) + 1) * eps₁) * (t * (Vsq + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = t * (((n : ℝ) + 1) * (Vsq + 1) * (Mg + ((n : ℝ) + 1) * eps₁)) := by ring
      _ ≤ gap / 4 := by
          have hden_pos :
              0 < ((n : ℝ) + 1) * (Vsq + 1) * (Mg + ((n : ℝ) + 1) * eps₁) := by positivity
          have := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hden_pos)).mp
            (by simpa [mul_assoc] using ht_le_rem)
          linarith
  have habs_tot :
      gap ≤ |∑ k : Fin n, (gD x k - gD (ξ k) k) * v k| +
        |∑ k : Fin n, gD (ξ k) k * (v k - (y k - x k) / t)| := by
    calc gap = |∑ k : Fin n, gD x k * v k| := rfl
      _ = |(∑ k : Fin n, (gD x k - gD (ξ k) k) * v k) +
            (∑ k : Fin n, gD (ξ k) k * (v k - (y k - x k) / t))| := by rw [hdecomp]
      _ ≤ _ := abs_add_le _ _
  linarith [habs_tot, hpart1, hpart2]

/-- On every unit-sphere point `y` (`vecNormSq y = 1`) in `regularOpenSet Phi`, the trace of
`shapeOperatorEntry Phi y` equals `scaledMeanCurvatureExpr Phi y / √(vecNormSq (sphereGradientVec Phi y))`. -/
lemma shapeOperator_trace_of_unit {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2))
    {y : Fin (m + 2) → ℝ} (hy1 : vecNormSq y = 1)
    (hreg : 0 < vecNormSq (sphereGradientVec Phi y)) :
    (∑ i : Fin (m + 2), shapeOperatorEntry Phi y i i) =
      scaledMeanCurvatureExpr Phi y / Real.sqrt (vecNormSq (sphereGradientVec Phi y)) := by
  let P := tangentialProjectorEntry Phi y
  let nu := sphereUnitNormalVec Phi y
  obtain ⟨_, _, _, hPidem, hPtr⟩ :
      (∀ i j : Fin (m + 2), P i j = P j i) ∧
      (∀ i : Fin (m + 2), ∑ j : Fin (m + 2), P i j * y j = 0) ∧
      (∀ i : Fin (m + 2), ∑ j : Fin (m + 2), P i j * nu j = 0) ∧
      (∀ i j : Fin (m + 2), ∑ k : Fin (m + 2), P i k * P k j = P i j) ∧
      (∑ i : Fin (m + 2), P i i) = (m : ℝ) :=
    tangentialProjector_basic_props Phi hy1 hreg
  have htrP_hess :
      (∑ i : Fin (m + 2), ∑ k : Fin (m + 2), ∑ l : Fin (m + 2),
        P i k * Phi.hess y k l * P l i) =
        (∑ k : Fin (m + 2), Phi.hess y k k) -
          (∑ k : Fin (m + 2), ∑ l : Fin (m + 2), y k * Phi.hess y k l * y l) -
          (∑ k : Fin (m + 2), ∑ l : Fin (m + 2), nu k * Phi.hess y k l * nu l) := by
    have hswap :
        (∑ i : Fin (m + 2), ∑ k : Fin (m + 2), ∑ l : Fin (m + 2),
          P i k * Phi.hess y k l * P l i) =
        ∑ k : Fin (m + 2), ∑ l : Fin (m + 2), P l k * Phi.hess y k l := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      have hp : ∀ i : Fin (m + 2),
          P i k * Phi.hess y k l * P l i = (P l i * P i k) * Phi.hess y k l := fun _ => by ring
      rw [Finset.sum_congr rfl (fun i _ => hp i), ← Finset.sum_mul, hPidem l k]
    rw [hswap]
    have hexp :
        ∀ k l : Fin (m + 2),
          P l k * Phi.hess y k l =
            (if l = k then Phi.hess y k l else 0) -
              y k * Phi.hess y k l * y l - nu k * Phi.hess y k l * nu l := by
      intro k l
      have hPlk : P l k = (if l = k then 1 else 0) - y l * y k - nu l * nu k := rfl
      rw [hPlk]
      by_cases hlk : l = k
      · subst hlk; simp; ring
      · simp [hlk]; ring
    simp_rw [hexp, Finset.sum_sub_distrib]
    have hdiag :
        (∑ k : Fin (m + 2), ∑ l : Fin (m + 2), if l = k then Phi.hess y k l else 0) =
          ∑ k : Fin (m + 2), Phi.hess y k k := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp
    rw [hdiag]
  unfold shapeOperatorEntry
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  change (-(∑ i, ∑ k, ∑ l, P i k * Phi.hess y k l * P l i) +
      (∑ k, Phi.grad y k * y k) * (∑ i, P i i)) /
      Real.sqrt (vecNormSq (sphereGradientVec Phi y)) = _
  rw [htrP_hess, hPtr]
  congr 1
  unfold scaledMeanCurvatureExpr; dsimp [nu]; ring

/-- Symmetry of `minimalSurfaceHessianEntry Phi f x` at every point `x ∈ S.carrier`. -/
lemma minimalSurfaceHessian_symm {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    (f : TwiceDiffAmbientFunction (m + 2))
    {x : Fin (m + 2) → ℝ} (hx1 : vecNormSq x = 1) (hx0 : S.Phi.val x = 0)
    (a b : Fin (m + 2)) :
    minimalSurfaceHessianEntry S.Phi f x a b = minimalSurfaceHessianEntry S.Phi f x b a := by
  have hreg : 0 < vecNormSq (sphereGradientVec S.Phi x) := S.hRegular x hx1 hx0
  have hPsym := (tangentialProjector_basic_props S.Phi hx1 hreg).1
  have hAsym := (shapeOperator_basic_props S hx1 hx0).1
  unfold minimalSurfaceHessianEntry
  have hquad :
      (∑ r : Fin (m + 2), ∑ l : Fin (m + 2),
        tangentialProjectorEntry S.Phi x a r * f.hess x r l *
          tangentialProjectorEntry S.Phi x l b) =
      ∑ r : Fin (m + 2), ∑ l : Fin (m + 2),
        tangentialProjectorEntry S.Phi x b r * f.hess x r l *
          tangentialProjectorEntry S.Phi x l a := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun r _ => ?_))
    rw [hPsym a r, hPsym l b, f.hess_symm x r l]; ring
  rw [hquad, hAsym a b, hPsym a b]

/-- Tangential derivative of `ambientProjectorDeriv` at any unit-sphere point `x` in `regularOpenSet Phi`. -/
lemma projectorDeriv_tangential_contraction {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2))
    {x : Fin (m + 2) → ℝ} (hx1 : vecNormSq x = 1)
    (hreg : 0 < vecNormSq (sphereGradientVec Phi x))
    (a c b : Fin (m + 2)) :
    (∑ d : Fin (m + 2), ambientProjectorDeriv Phi x a c d * tangentialProjectorEntry Phi x d b) =
      -(tangentialProjectorEntry Phi x a b * x c + x a * tangentialProjectorEntry Phi x c b) +
        (shapeOperatorEntry Phi x a b * sphereUnitNormalVec Phi x c +
          sphereUnitNormalVec Phi x a * shapeOperatorEntry Phi x c b) := by
  let P := tangentialProjectorEntry Phi x
  let A := shapeOperatorEntry Phi x
  let nu := sphereUnitNormalVec Phi x
  unfold ambientProjectorDeriv
  have hp :
      ∀ d : Fin (m + 2),
        (0 - ((if d = a then 1 else 0) * x c + x a * (if d = c then 1 else 0)) -
          (ambientUnitNormalDeriv Phi x a d * nu c +
            nu a * ambientUnitNormalDeriv Phi x c d)) * P d b =
        -(if d = a then x c * P a b else 0) -
          (if d = c then x a * P c b else 0) -
          nu c * (ambientUnitNormalDeriv Phi x a d * P d b) -
          nu a * (ambientUnitNormalDeriv Phi x c d * P d b) := by
    intro d
    by_cases hda : d = a <;> by_cases hdc : d = c
    · subst hda; subst hdc; simp; ring
    · subst hda; simp [hdc]; ring
    · subst hdc; simp [hda]; ring
    · simp [hda, hdc]; ring
  change (∑ d, (0 - ((if d = a then 1 else 0) * x c + x a * (if d = c then 1 else 0)) -
      (ambientUnitNormalDeriv Phi x a d * nu c +
        nu a * ambientUnitNormalDeriv Phi x c d)) * P d b) = _
  rw [Finset.sum_congr rfl (fun d _ => hp d), Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hd1 : (∑ d : Fin (m + 2), if d = a then x c * P a b else 0) = x c * P a b := by simp
  have hd2 : (∑ d : Fin (m + 2), if d = c then x a * P c b else 0) = x a * P c b := by simp
  have hw1 : (∑ d : Fin (m + 2), ambientUnitNormalDeriv Phi x a d * P d b) = -A a b :=
    weingarten_normal_jacobian_of_unit Phi hx1 hreg a b
  have hw2 : (∑ d : Fin (m + 2), ambientUnitNormalDeriv Phi x c d * P d b) = -A c b :=
    weingarten_normal_jacobian_of_unit Phi hx1 hreg c b
  rw [Finset.sum_neg_distrib, hd1, hd2, hw1, hw2]; ring

/-- **Pointwise Codazzi-Weingarten Tangential Divergence Identity**:
On any `S : EmbeddedMinimalSphereHypersurface m` whose defining function admits a `C³` extension
`Phi3` (`Phi3.toTwiceDiffAmbientFunction = S.Phi`), for every `C²` ambient function `f`, the
tangential vector field `V₁(y)_a = f(y) * ∑_c A_{a c}(y) * g_c(y)` (`g = ∇_Σ f`) admits continuous
ambient partials `DV₁` on `regularOpenSet S.Phi`, is tangent to `S.carrier`, and satisfies at
every `x ∈ S.carrier`:
1. `div_Σ(f A g)(x) = ⟨g, A g⟩ + f(x) ⟨H_Σ(f), A⟩_F`,
2. `⟨D^Σ g, D^Σ(f ν)⟩_F + div_Σ(f A g)(x) = 2 ⟨g, A g⟩`. -/
theorem pointwise_codazzi_divergence_identity {m : ℕ}
    (Phi3 : ThriceDiffAmbientFunction (m + 2))
    (S : EmbeddedMinimalSphereHypersurface m)
    (hPhi3 : Phi3.toTwiceDiffAmbientFunction = S.Phi)
    (f : TwiceDiffAmbientFunction (m + 2)) :
    ∃ DV₁ : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ,
      (∀ a : Fin (m + 2),
        HasContPartialsOn (regularOpenSet S.Phi)
          (fun y => f.val y *
            ∑ c : Fin (m + 2), shapeOperatorEntry S.Phi y a c * tangentialGradVec S.Phi f y c)
          (fun y b => DV₁ y a b)) ∧
      (∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → S.Phi.val x = 0 →
        (∀ a : Fin (m + 2),
          (∑ b : Fin (m + 2),
            tangentialProjectorEntry S.Phi x a b *
              (f.val x * ∑ c : Fin (m + 2),
                shapeOperatorEntry S.Phi x b c * tangentialGradVec S.Phi f x c)) =
          f.val x * ∑ c : Fin (m + 2),
            shapeOperatorEntry S.Phi x a c * tangentialGradVec S.Phi f x c) ∧
        tangentialDivExpr S.Phi DV₁ x =
          (∑ a : Fin (m + 2), ∑ c : Fin (m + 2),
            tangentialGradVec S.Phi f x a * shapeOperatorEntry S.Phi x a c *
              tangentialGradVec S.Phi f x c) +
          f.val x * matDot (minimalSurfaceHessianEntry S.Phi f x) (shapeOperatorEntry S.Phi x) ∧
        matDot (tangentialJacobianEntry S.Phi (ambientGradJacobian S.Phi f) x)
            (tangentialJacobianEntry S.Phi (ambientFNuDeriv S.Phi f) x) +
          tangentialDivExpr S.Phi DV₁ x =
          2 * (∑ a : Fin (m + 2), ∑ c : Fin (m + 2),
            tangentialGradVec S.Phi f x a * shapeOperatorEntry S.Phi x a c *
              tangentialGradVec S.Phi f x c)) := by
  obtain ⟨⟨ddnu, hddnu0⟩, ⟨dA, hdA0⟩, ⟨gH, hgH0⟩⟩ :=
    thriceDiff_normal_shape_meanCurv_hasContPartialsOn Phi3
  rw [hPhi3] at hddnu0 hdA0 hgH0
  let U := regularOpenSet S.Phi
  have hU_open : IsOpen U := isOpen_regularOpenSet S.Phi
  have hB := ambient_basic_hasContPartialsOn S.Phi
  let DV₁ : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ :=
    fun y a b =>
      f.grad y b * (∑ c : Fin (m + 2), shapeOperatorEntry S.Phi y a c * tangentialGradVec S.Phi f y c) +
        f.val y * (∑ c : Fin (m + 2),
          (dA y a c b * tangentialGradVec S.Phi f y c +
            shapeOperatorEntry S.Phi y a c * ambientGradJacobian S.Phi f y c b))
  refine ⟨DV₁, ?_, ?_⟩
  · intro a
    have hAg_c : ContinuousOn
        (fun y => ∑ c : Fin (m + 2), shapeOperatorEntry S.Phi y a c * tangentialGradVec S.Phi f y c) U :=
      continuousOn_finsetSum Finset.univ (fun c _ =>
        (hdA0 a c).1.mul (tangentialGradVec_hasContPartialsOn S.Phi f c).1)
    have hAg_p : HasContPartialsOn U
        (fun y => ∑ c : Fin (m + 2), shapeOperatorEntry S.Phi y a c * tangentialGradVec S.Phi f y c)
        (fun y b => ∑ c : Fin (m + 2),
          (dA y a c b * tangentialGradVec S.Phi f y c +
            shapeOperatorEntry S.Phi y a c * ambientGradJacobian S.Phi f y c b)) :=
      HasContPartialsOn.finsetSum Finset.univ (fun c _ =>
        (hdA0 a c).2.mul (hdA0 a c).1
          (tangentialGradVec_hasContPartialsOn S.Phi f c).1
          (tangentialGradVec_hasContPartialsOn S.Phi f c).2)
    exact (twiceDiff_val_hasContPartialsOn f U).mul
      f.continuous_val.continuousOn hAg_c hAg_p
  · intro x hx1 hx0
    have hreg : 0 < vecNormSq (sphereGradientVec S.Phi x) := S.hRegular x hx1 hx0
    have hxU : x ∈ U := hreg
    obtain ⟨r_box, hr_box, hball_box⟩ := exists_box_in_regularOpenSet S.Phi hreg
    let P := tangentialProjectorEntry S.Phi x
    let A := shapeOperatorEntry S.Phi x
    let nu := sphereUnitNormalVec S.Phi x
    let g := tangentialGradVec S.Phi f x
    let H := minimalSurfaceHessianEntry S.Phi f x
    obtain ⟨hPsym, hPx, hPnu, hPidem, _⟩ :
        (∀ i j : Fin (m + 2), P i j = P j i) ∧
        (∀ i : Fin (m + 2), ∑ j : Fin (m + 2), P i j * x j = 0) ∧
        (∀ i : Fin (m + 2), ∑ j : Fin (m + 2), P i j * nu j = 0) ∧
        (∀ i j : Fin (m + 2), ∑ k : Fin (m + 2), P i k * P k j = P i j) ∧
        (∑ i : Fin (m + 2), P i i) = (m : ℝ) :=
      tangentialProjector_basic_props S.Phi hx1 hreg
    obtain ⟨hAsym, hPA, hAP, _⟩ :
        (∀ i j : Fin (m + 2), A i j = A j i) ∧
        (∀ i j : Fin (m + 2), ∑ k : Fin (m + 2), P i k * A k j = A i j) ∧
        (∀ i j : Fin (m + 2), ∑ k : Fin (m + 2), A i k * P k j = A i j) ∧
        (∑ i : Fin (m + 2), A i i) = 0 :=
      shapeOperator_basic_props S hx1 hx0
    have hHs : ∀ a b : Fin (m + 2), H a b = H b a :=
      fun a b => minimalSurfaceHessian_symm S f hx1 hx0 a b
    have hpd_contr :
        ∀ a c b : Fin (m + 2),
          (∑ d : Fin (m + 2), ambientProjectorDeriv S.Phi x a c d * P d b) =
            -(P a b * x c + x a * P c b) + (A a b * nu c + nu a * A c b) :=
      fun a c b => projectorDeriv_tangential_contraction S.Phi hx1 hreg a c b
    have htrial := pointwise_trial_field_jacobian_identities S f hx1 hx0
    have hDg : ∀ a b : Fin (m + 2),
        tangentialJacobianEntry S.Phi (ambientGradJacobian S.Phi f) x a b =
          H a b + nu a * (∑ c : Fin (m + 2), A b c * g c) - x a * g b :=
      htrial.2.2.2.2.2.1
    have hDg_Dfnu := htrial.2.2.2.2.2.2.2.2.2.2
    have hPg : ∀ a : Fin (m + 2), (∑ b : Fin (m + 2), P a b * g b) = g a := by
      intro a
      dsimp [g]; unfold tangentialGradVec
      have h1 :
          (∑ b : Fin (m + 2), P a b * ∑ c : Fin (m + 2), P b c * f.grad x c) =
            ∑ c : Fin (m + 2), (∑ b : Fin (m + 2), P a b * P b c) * f.grad x c := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      rw [h1]; refine Finset.sum_congr rfl (fun c _ => by rw [hPidem a c])
    have hAx : ∀ a : Fin (m + 2), (∑ c : Fin (m + 2), A c a * x c) = 0 := by
      intro a
      have hp : ∀ c : Fin (m + 2), A c a * x c = ∑ k : Fin (m + 2), (P k c * x c) * A k a := by
        intro c; rw [← hPA c a, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k _ => by rw [hPsym c k]; ring)
      rw [Finset.sum_congr rfl (fun c _ => hp c), Finset.sum_comm]
      refine Finset.sum_eq_zero (fun k _ => by rw [← Finset.sum_mul, hPx k, zero_mul])
    have hAnu : ∀ a : Fin (m + 2), (∑ c : Fin (m + 2), A c a * nu c) = 0 := by
      intro a
      have hp : ∀ c : Fin (m + 2), A c a * nu c = ∑ k : Fin (m + 2), (P k c * nu c) * A k a := by
        intro c; rw [← hPA c a, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k _ => by rw [hPsym c k]; ring)
      rw [Finset.sum_congr rfl (fun c _ => hp c), Finset.sum_comm]
      refine Finset.sum_eq_zero (fun k _ => by rw [← Finset.sum_mul, hPnu k, zero_mul])
    have htan :
        ∀ a : Fin (m + 2),
          (∑ b : Fin (m + 2), P a b * (f.val x * ∑ c : Fin (m + 2), A b c * g c)) =
            f.val x * ∑ c : Fin (m + 2), A a c * g c := by
      intro a
      have h1 :
          (∑ b : Fin (m + 2), P a b * (f.val x * ∑ c : Fin (m + 2), A b c * g c)) =
            f.val x * ∑ c : Fin (m + 2), (∑ b : Fin (m + 2), P a b * A b c) * g c := by
        rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun _ _ => by ring)
      rw [h1]; congr 1
      refine Finset.sum_congr rfl (fun c _ => by rw [hPA a c])
    have hCodazzi_P :
        ∀ r : Fin (m + 2),
          (∑ a : Fin (m + 2), ∑ c : Fin (m + 2),
            P r c * (∑ b : Fin (m + 2), dA x a c b * P a b)) = 0 := by
      intro r
      let Mfn : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ :=
        fun y a c => -(∑ l : Fin (m + 2),
          ambientUnitNormalDeriv S.Phi y a l * tangentialProjectorEntry S.Phi y l c)
      let dM : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → Fin (m + 2) → ℝ :=
        fun y a c b => -(∑ l : Fin (m + 2),
          (ddnu y a l b * tangentialProjectorEntry S.Phi y l c +
            ambientUnitNormalDeriv S.Phi y a l * ambientProjectorDeriv S.Phi y l c b))
      have hdnu_c : ∀ a l : Fin (m + 2),
          ContinuousOn (fun y => ambientUnitNormalDeriv S.Phi y a l) U :=
        fun a l => (hB.2.2.1 a).2.grad_contOn l
      have hdM_p : ∀ a c : Fin (m + 2),
          HasContPartialsOn U (fun y => Mfn y a c) (fun y b => dM y a c b) := by
        intro a c
        exact (HasContPartialsOn.finsetSum Finset.univ (fun l _ =>
          (hddnu0 a l).mul (hdnu_c a l) (hB.2.2.2 l c).1 (hB.2.2.2 l c).2)).neg
      have hA_eq_M_sph : ∀ a c : Fin (m + 2), ∀ y ∈ U, vecNormSq y = 1 →
          shapeOperatorEntry S.Phi y a c = Mfn y a c := by
        intro a c y hyU hy1
        have hw := weingarten_normal_jacobian_of_unit S.Phi hy1 hyU a c
        unfold tangentialJacobianEntry at hw
        dsimp [Mfn]; linarith
      have hstep1 :
          ∀ a c : Fin (m + 2),
            (∑ b : Fin (m + 2), dA x a c b * P a b) =
              ∑ b : Fin (m + 2), dM x a c b * P a b := by
        intro a c
        have hxv : (∑ b : Fin (m + 2), x b * P a b) = 0 := by
          have hp : ∀ b : Fin (m + 2), x b * P a b = P a b * x b := fun _ => by ring
          rw [Finset.sum_congr rfl (fun b _ => hp b), hPx a]
        exact sphere_tangentialDeriv_eq_of_eqOn_sphere hU_open
          (hdA0 a c).2 (hdM_p a c) (hA_eq_M_sph a c) hxU hx1 hxv
      have htrM_zero :
          (∑ l : Fin (m + 2),
            (∑ a : Fin (m + 2), dM x a a l) * P r l) = 0 := by
        have htrM_p : HasContPartialsOn U
            (fun y => ∑ a : Fin (m + 2), Mfn y a a)
            (fun y l => ∑ a : Fin (m + 2), dM y a a l) :=
          HasContPartialsOn.finsetSum Finset.univ (fun a _ => hdM_p a a)
        have hH_c : ContinuousOn (scaledMeanCurvatureExpr S.Phi) U := by
          have hgrad_c : ∀ k : Fin (m + 2), ContinuousOn (fun y => S.Phi.grad y k) U :=
            fun k => ((continuous_apply k).comp S.Phi.grad_continuous).continuousOn
          have hhess_c : ∀ k l : Fin (m + 2), ContinuousOn (fun y => S.Phi.hess y k l) U :=
            fun k l => ((continuous_apply l).comp
              ((continuous_apply k).comp S.Phi.hess_continuous)).continuousOn
          have hcoord_c : ∀ k : Fin (m + 2), ContinuousOn (fun y => y k) U :=
            fun k => (continuous_apply k).continuousOn
          unfold scaledMeanCurvatureExpr
          exact ((continuousOn_finsetSum Finset.univ (fun k _ => hhess_c k k)).sub
            (continuousOn_finsetSum Finset.univ (fun k _ =>
              continuousOn_finsetSum Finset.univ (fun l _ =>
                ((hcoord_c k).mul (hhess_c k l)).mul (hcoord_c l)))) |>.sub
            (continuousOn_finsetSum Finset.univ (fun k _ =>
              continuousOn_finsetSum Finset.univ (fun l _ =>
                (((hB.2.2.1 k).1).mul (hhess_c k l)).mul (hB.2.2.1 l).1)))).neg.add
            (continuousOn_const.mul
              (continuousOn_finsetSum Finset.univ (fun k _ => (hgrad_c k).mul (hcoord_c k))))
        have hwn_c := hB.2.1.1
        have hwn_ne : ∀ y ∈ U, Real.sqrt (vecNormSq (sphereGradientVec S.Phi y)) ≠ 0 :=
          fun y hy => ne_of_gt (Real.sqrt_pos.mpr hy)
        have hwn_p := hB.2.1.2
        have hHdiv_p := hgH0.div hH_c hwn_c hwn_ne hwn_p
        have htrM_eq_Hdiv : ∀ y ∈ U, vecNormSq y = 1 →
            (∑ a : Fin (m + 2), Mfn y a a) =
              scaledMeanCurvatureExpr S.Phi y /
                Real.sqrt (vecNormSq (sphereGradientVec S.Phi y)) := by
          intro y hyU hy1
          have ha : ∀ a : Fin (m + 2), Mfn y a a = shapeOperatorEntry S.Phi y a a :=
            fun a => (hA_eq_M_sph a a y hyU hy1).symm
          rw [Finset.sum_congr rfl (fun a _ => ha a)]
          exact shapeOperator_trace_of_unit S.Phi hy1 hyU
        have hxv : (∑ l : Fin (m + 2), x l * P r l) = 0 := by
          have hp : ∀ l : Fin (m + 2), x l * P r l = P r l * x l := fun _ => by ring
          rw [Finset.sum_congr rfl (fun l _ => hp l), hPx r]
        have heq_deriv := sphere_tangentialDeriv_eq_of_eqOn_sphere hU_open
          htrM_p hHdiv_p htrM_eq_Hdiv hxU hx1 hxv
        rw [heq_deriv]
        have hHx0 : scaledMeanCurvatureExpr S.Phi x = 0 := S.hMinimal x hx1 hx0
        have hv_tan : ∀ a : Fin (m + 2), (∑ b : Fin (m + 2), P a b * P r b) = P r a := by
          intro a
          have hp : ∀ b : Fin (m + 2), P a b * P r b = P r b * P b a :=
            fun b => by rw [hPsym a b]; ring
          rw [Finset.sum_congr rfl (fun b _ => hp b), hPidem r a]
        have hgH_Pr : (∑ l : Fin (m + 2), gH x l * P r l) = 0 :=
          minimalHypersurface_tangentialDeriv_scaledMeanCurvature_zero S hgH0 hx1 hx0
            (v := fun b => P r b) (fun a => by rw [hv_tan a, hPsym r a])
        have hquot_pt :
            ∀ l : Fin (m + 2),
              ((gH x l * Real.sqrt (vecNormSq (sphereGradientVec S.Phi x)) -
                scaledMeanCurvatureExpr S.Phi x *
                  ((∑ j : Fin (m + 2), 2 * sphereGradientVec S.Phi x j *
                    ambientSphereGradDeriv S.Phi x j l) /
                    (2 * Real.sqrt (vecNormSq (sphereGradientVec S.Phi x))))) /
                (Real.sqrt (vecNormSq (sphereGradientVec S.Phi x))) ^ 2) * P r l =
              (1 / Real.sqrt (vecNormSq (sphereGradientVec S.Phi x))) * (gH x l * P r l) := by
          intro l
          rw [hHx0, zero_mul, sub_zero]
          have hwne := hwn_ne x hxU
          field_simp [hwne]
        rw [Finset.sum_congr rfl (fun l _ => hquot_pt l), ← Finset.mul_sum, hgH_Pr, mul_zero]
      simp_rw [hstep1]
      have hlhs_exp :
          (∑ a : Fin (m + 2), ∑ c : Fin (m + 2),
            P r c * (∑ b : Fin (m + 2), dM x a c b * P a b)) =
          -(∑ a : Fin (m + 2), ∑ b : Fin (m + 2), ∑ l : Fin (m + 2),
              P a b * P r l * ddnu x a l b) -
            (∑ a : Fin (m + 2), ∑ l : Fin (m + 2),
              ambientUnitNormalDeriv S.Phi x a l * (-x l * P r a + nu l * A r a)) := by
        have h_al :
            ∀ a : Fin (m + 2),
              (∑ c : Fin (m + 2), P r c * (∑ b : Fin (m + 2), dM x a c b * P a b)) =
                -(∑ b : Fin (m + 2), ∑ l : Fin (m + 2), P a b * P r l * ddnu x a l b) -
                  (∑ l : Fin (m + 2),
                    ambientUnitNormalDeriv S.Phi x a l * (-x l * P r a + nu l * A r a)) := by
          intro a
          have hc_pt :
              ∀ c : Fin (m + 2),
                P r c * (∑ b : Fin (m + 2), dM x a c b * P a b) =
                  -(∑ b : Fin (m + 2), ∑ l : Fin (m + 2),
                      (P a b * ddnu x a l b) * (P r c * P c l)) -
                    (∑ l : Fin (m + 2),
                      ambientUnitNormalDeriv S.Phi x a l *
                        (P r c * ∑ b : Fin (m + 2), ambientProjectorDeriv S.Phi x l c b * P b a)) := by
            intro c
            dsimp [dM]
            rw [Finset.mul_sum]
            have hbc :
                ∀ b : Fin (m + 2),
                  P r c * (-(∑ l : Fin (m + 2),
                    (ddnu x a l b * P l c +
                      ambientUnitNormalDeriv S.Phi x a l * ambientProjectorDeriv S.Phi x l c b)) * P a b) =
                  -(∑ l : Fin (m + 2), (P a b * ddnu x a l b) * (P r c * P c l)) -
                    (∑ l : Fin (m + 2),
                      ambientUnitNormalDeriv S.Phi x a l *
                        (P r c * (ambientProjectorDeriv S.Phi x l c b * P b a))) := by
              intro b
              have hm :
                  P r c * ((∑ l : Fin (m + 2),
                    (ddnu x a l b * P l c +
                      ambientUnitNormalDeriv S.Phi x a l * ambientProjectorDeriv S.Phi x l c b)) * P a b) =
                  (∑ l : Fin (m + 2), (P a b * ddnu x a l b) * (P r c * P c l)) +
                    (∑ l : Fin (m + 2),
                      ambientUnitNormalDeriv S.Phi x a l *
                        (P r c * (ambientProjectorDeriv S.Phi x l c b * P b a))) := by
                rw [← Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl (fun l _ => by rw [hPsym l c, hPsym a b]; ring)
              linarith
            change (∑ b, P r c * (-(∑ l,
                (ddnu x a l b * P l c +
                  ambientUnitNormalDeriv S.Phi x a l * ambientProjectorDeriv S.Phi x l c b)) * P a b)) = _
            rw [Finset.sum_congr rfl (fun b _ => hbc b), Finset.sum_sub_distrib,
              Finset.sum_neg_distrib]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun l _ => by
              rw [← Finset.mul_sum, ← Finset.mul_sum])
          rw [Finset.sum_congr rfl (fun c _ => hc_pt c), Finset.sum_sub_distrib,
            Finset.sum_neg_distrib]
          refine congrArg₂ Sub.sub (congrArg Neg.neg ?_) ?_
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun b _ => ?_)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun l _ => ?_)
            rw [← Finset.mul_sum, hPidem r l]; ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun l _ => ?_)
            rw [← Finset.mul_sum]
            congr 1
            have hp :
                ∀ c : Fin (m + 2),
                  P r c * (∑ b : Fin (m + 2), ambientProjectorDeriv S.Phi x l c b * P b a) =
                    -P l a * (P r c * x c) - x l * (P r c * P c a) +
                      A l a * (P r c * nu c) + nu l * (P r c * A c a) := by
              intro c
              rw [hpd_contr l c a]; ring
            rw [Finset.sum_congr rfl (fun c _ => hp c), Finset.sum_add_distrib,
              Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
              hPx r, hPidem r a, hPnu r, hPA r a]
            ring
        rw [Finset.sum_congr rfl (fun a _ => h_al a), Finset.sum_sub_distrib,
          Finset.sum_neg_distrib]
      have hrhs_exp :
          (∑ l : Fin (m + 2), (∑ a : Fin (m + 2), dM x a a l) * P r l) =
            -(∑ a : Fin (m + 2), ∑ b : Fin (m + 2), ∑ l : Fin (m + 2),
                P a b * P r l * ddnu x a l b) -
              (∑ a : Fin (m + 2), ∑ l : Fin (m + 2),
                ambientUnitNormalDeriv S.Phi x a l * (-x l * P r a + nu l * A r a)) := by
        have hl_pt :
            ∀ a : Fin (m + 2),
              (∑ l : Fin (m + 2), dM x a a l * P r l) =
                -(∑ b : Fin (m + 2), ∑ l : Fin (m + 2), P a b * P r l * ddnu x a b l) -
                  (∑ b : Fin (m + 2),
                    ambientUnitNormalDeriv S.Phi x a b *
                      (∑ l : Fin (m + 2), ambientProjectorDeriv S.Phi x b a l * P l r)) := by
          intro a
          have hl1 :
              ∀ l : Fin (m + 2),
                dM x a a l * P r l =
                  -(∑ b : Fin (m + 2), P a b * P r l * ddnu x a b l) -
                    (∑ b : Fin (m + 2),
                      ambientUnitNormalDeriv S.Phi x a b *
                        (ambientProjectorDeriv S.Phi x b a l * P l r)) := by
            intro l
            dsimp [dM]
            have hm :
                (∑ b : Fin (m + 2),
                  (ddnu x a b l * P b a +
                    ambientUnitNormalDeriv S.Phi x a b * ambientProjectorDeriv S.Phi x b a l)) * P r l =
                (∑ b : Fin (m + 2), P a b * P r l * ddnu x a b l) +
                  (∑ b : Fin (m + 2),
                    ambientUnitNormalDeriv S.Phi x a b *
                      (ambientProjectorDeriv S.Phi x b a l * P l r)) := by
              rw [← Finset.sum_add_distrib, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun b _ => by rw [hPsym b a, hPsym r l]; ring)
            change -(∑ b, (ddnu x a b l * P b a +
                ambientUnitNormalDeriv S.Phi x a b * ambientProjectorDeriv S.Phi x b a l)) * P r l = _
            linarith
          rw [Finset.sum_congr rfl (fun l _ => hl1 l), Finset.sum_sub_distrib,
            Finset.sum_neg_distrib]
          refine congrArg₂ Sub.sub (congrArg Neg.neg ?_) ?_
          · rw [Finset.sum_comm]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun b _ => by rw [← Finset.mul_sum])
        have hswap_al :
            (∑ l : Fin (m + 2), (∑ a : Fin (m + 2), dM x a a l) * P r l) =
              ∑ a : Fin (m + 2), ∑ l : Fin (m + 2), dM x a a l * P r l := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        rw [hswap_al, Finset.sum_congr rfl (fun a _ => hl_pt a), Finset.sum_sub_distrib,
          Finset.sum_neg_distrib]
        refine congrArg₂ Sub.sub (congrArg Neg.neg ?_) ?_
        · refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
            Finset.sum_congr rfl (fun l _ => ?_)))
          have hcl := clairaut_second_partial_symm (hB.2.2.1 a).2 (hddnu0 a) hr_box hball_box b l
          rw [hcl]
        · have hrem2_a :
              ∀ a : Fin (m + 2),
                (∑ b : Fin (m + 2),
                  ambientUnitNormalDeriv S.Phi x a b *
                    (∑ l : Fin (m + 2), ambientProjectorDeriv S.Phi x b a l * P l r)) =
                x a * A a r -
                  nu a * (∑ k : Fin (m + 2), A a k * A k r) +
                  (∑ l : Fin (m + 2),
                    ambientUnitNormalDeriv S.Phi x a l * (-x l * P r a + nu l * A r a)) := by
            intro a
            simp_rw [hpd_contr _ a r]
            have hp :
                ∀ b : Fin (m + 2),
                  ambientUnitNormalDeriv S.Phi x a b *
                    (-(P b r * x a + x b * P a r) + (A b r * nu a + nu b * A a r)) =
                  -x a * (ambientUnitNormalDeriv S.Phi x a b * P b r) +
                    nu a * (ambientUnitNormalDeriv S.Phi x a b * A b r) +
                    ambientUnitNormalDeriv S.Phi x a b * (-x b * P r a + nu b * A r a) :=
              fun b => by rw [hPsym a r, hAsym a r]; ring
            rw [Finset.sum_congr rfl (fun b _ => hp b), Finset.sum_add_distrib,
              Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            have hw_ar : (∑ b : Fin (m + 2), ambientUnitNormalDeriv S.Phi x a b * P b r) = -A a r :=
              weingarten_normal_jacobian_of_unit S.Phi hx1 hreg a r
            have hw_A :
                (∑ b : Fin (m + 2), ambientUnitNormalDeriv S.Phi x a b * A b r) =
                  -(∑ k : Fin (m + 2), A a k * A k r) := by
              have hb : ∀ b : Fin (m + 2),
                  ambientUnitNormalDeriv S.Phi x a b * A b r =
                    ∑ k : Fin (m + 2), (ambientUnitNormalDeriv S.Phi x a b * P b k) * A k r := by
                intro b; rw [← hPA b r, Finset.mul_sum]
                refine Finset.sum_congr rfl (fun _ _ => by ring)
              rw [Finset.sum_congr rfl (fun b _ => hb b), Finset.sum_comm]
              have hk : ∀ k : Fin (m + 2),
                  (∑ b : Fin (m + 2), (ambientUnitNormalDeriv S.Phi x a b * P b k) * A k r) =
                    -(A a k * A k r) := by
                intro k
                rw [← Finset.sum_mul]
                have hwk : (∑ b : Fin (m + 2), ambientUnitNormalDeriv S.Phi x a b * P b k) = -A a k :=
                  weingarten_normal_jacobian_of_unit S.Phi hx1 hreg a k
                rw [hwk]; ring
              rw [Finset.sum_congr rfl (fun k _ => hk k), Finset.sum_neg_distrib]
            rw [hw_ar, hw_A]; ring
          rw [Finset.sum_congr rfl (fun a _ => hrem2_a a), Finset.sum_add_distrib,
            Finset.sum_sub_distrib]
          have hz1 : (∑ a : Fin (m + 2), x a * A a r) = 0 := by
            have hp : ∀ a : Fin (m + 2), x a * A a r = A a r * x a := fun _ => by ring
            rw [Finset.sum_congr rfl (fun a _ => hp a), hAx r]
          have hz2 : (∑ a : Fin (m + 2), nu a * (∑ k : Fin (m + 2), A a k * A k r)) = 0 := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_eq_zero (fun k _ => ?_)
            have hp : ∀ a : Fin (m + 2), nu a * (A a k * A k r) = (A a k * nu a) * A k r :=
              fun _ => by ring
            rw [Finset.sum_congr rfl (fun a _ => hp a), ← Finset.sum_mul, hAnu k, zero_mul]
          rw [hz1, hz2]; ring
      rw [hlhs_exp, ← hrhs_exp, htrM_zero]
    have hdiv_V1 :
        tangentialDivExpr S.Phi DV₁ x =
          (∑ a : Fin (m + 2), ∑ c : Fin (m + 2), g a * A a c * g c) +
            f.val x * matDot H A := by
      unfold tangentialDivExpr
      dsimp [DV₁]
      have hp :
          ∀ a b : Fin (m + 2),
            P a b *
              (f.grad x b * (∑ c : Fin (m + 2), A a c * g c) +
                f.val x * (∑ c : Fin (m + 2),
                  (dA x a c b * g c + A a c * ambientGradJacobian S.Phi f x c b))) =
            (P a b * f.grad x b) * (∑ c : Fin (m + 2), A a c * g c) +
              f.val x * (∑ c : Fin (m + 2), (dA x a c b * P a b) * g c) +
              f.val x * (∑ c : Fin (m + 2), A a c * (ambientGradJacobian S.Phi f x c b * P b a)) := by
        intro a b
        have hs :
            P a b * (f.val x * ∑ c : Fin (m + 2),
              (dA x a c b * g c + A a c * ambientGradJacobian S.Phi f x c b)) =
            f.val x * (∑ c : Fin (m + 2), (dA x a c b * P a b) * g c) +
              f.val x * (∑ c : Fin (m + 2), A a c * (ambientGradJacobian S.Phi f x c b * P b a)) := by
          rw [hPsym b a, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun _ _ => by ring)
        rw [mul_add, hs]; ring
      change (∑ a, ∑ b, P a b *
          (f.grad x b * (∑ c, A a c * g c) +
            f.val x * (∑ c, (dA x a c b * g c + A a c * ambientGradJacobian S.Phi f x c b)))) = _
      simp_rw [hp, Finset.sum_add_distrib]
      have ht1 :
          (∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
            (P a b * f.grad x b) * (∑ c : Fin (m + 2), A a c * g c)) =
          ∑ a : Fin (m + 2), ∑ c : Fin (m + 2), g a * A a c * g c := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [← Finset.sum_mul]
        change g a * (∑ c, A a c * g c) = _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun _ _ => by ring)
      have ht2 :
          (∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
            f.val x * (∑ c : Fin (m + 2), (dA x a c b * P a b) * g c)) = 0 := by
        simp_rw [← Finset.mul_sum]
        suffices hz :
            (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), ∑ c : Fin (m + 2),
              (dA x a c b * P a b) * g c) = 0 by
          rw [hz, mul_zero]
        have hswap :
            (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), ∑ c : Fin (m + 2),
              (dA x a c b * P a b) * g c) =
            ∑ c : Fin (m + 2),
              (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), dA x a c b * P a b) * g c := by
          rw [Finset.sum_comm]
          have h1 :
              ∀ b : Fin (m + 2),
                (∑ a : Fin (m + 2), ∑ c : Fin (m + 2), (dA x a c b * P a b) * g c) =
                  ∑ c : Fin (m + 2), (∑ a : Fin (m + 2), dA x a c b * P a b) * g c := by
            intro b; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun c _ => by rw [← Finset.sum_mul])
          simp_rw [h1]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [← Finset.sum_mul, Finset.sum_comm]
        rw [hswap]
        have hg_exp :
            ∀ c : Fin (m + 2),
              (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), dA x a c b * P a b) * g c =
                ∑ r : Fin (m + 2),
                  (P r c * (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), dA x a c b * P a b)) * g r := by
          intro c
          rw [← hPg c, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun r _ => by rw [hPsym c r]; ring)
        rw [Finset.sum_congr rfl (fun c _ => hg_exp c), Finset.sum_comm]
        refine Finset.sum_eq_zero (fun r _ => ?_)
        rw [← Finset.sum_mul]
        have hr_eq :
            (∑ c : Fin (m + 2),
              P r c * (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), dA x a c b * P a b)) =
            ∑ a : Fin (m + 2), ∑ c : Fin (m + 2),
              P r c * (∑ b : Fin (m + 2), dA x a c b * P a b) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        rw [hr_eq, hCodazzi_P r, zero_mul]
      have ht3 :
          (∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
            f.val x * (∑ c : Fin (m + 2), A a c * (ambientGradJacobian S.Phi f x c b * P b a))) =
          f.val x * matDot H A := by
        simp_rw [← Finset.mul_sum]
        congr 1
        have h_a :
            ∀ a : Fin (m + 2),
              (∑ b : Fin (m + 2), ∑ c : Fin (m + 2),
                A a c * (ambientGradJacobian S.Phi f x c b * P b a)) =
              ∑ c : Fin (m + 2), H a c * A a c := by
          intro a
          rw [Finset.sum_comm]
          have hc_eq :
              ∀ c : Fin (m + 2),
                (∑ b : Fin (m + 2), A a c * (ambientGradJacobian S.Phi f x c b * P b a)) =
                  A c a * (H c a + nu c * (∑ k : Fin (m + 2), A a k * g k) - x c * g a) := by
            intro c
            rw [← Finset.mul_sum, hAsym a c]
            change A c a * tangentialJacobianEntry S.Phi (ambientGradJacobian S.Phi f) x c a = _
            rw [hDg c a]
          rw [Finset.sum_congr rfl (fun c _ => hc_eq c)]
          have hp2 :
              ∀ c : Fin (m + 2),
                A c a * (H c a + nu c * (∑ k : Fin (m + 2), A a k * g k) - x c * g a) =
                  H a c * A a c +
                    (A c a * nu c) * (∑ k : Fin (m + 2), A a k * g k) -
                    (A c a * x c) * g a := by
            intro c
            rw [hHs c a, hAsym c a]; ring
          rw [Finset.sum_congr rfl (fun c _ => hp2 c), Finset.sum_sub_distrib,
            Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
            hAnu a, hAx a]; ring
        rw [Finset.sum_congr rfl (fun a _ => h_a a)]; rfl
      rw [ht1, ht2, ht3]; ring
    exact ⟨htan, hdiv_V1, by linarith [hDg_Dfnu, hdiv_V1]⟩

/-- Ambient Bochner-Reilly tangential vector field
`Z(y)_a = (P_y (D g(y)) g(y))_a - (div_Σ g(y)) g_a(y)` (`g = ∇_Σ f`, `J = D g`). -/
noncomputable def ambientBochnerField {m : ℕ}
    (Phi f : TwiceDiffAmbientFunction (m + 2))
    (y : Fin (m + 2) → ℝ) (a : Fin (m + 2)) : ℝ :=
  (∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
    tangentialProjectorEntry Phi y a c *
      ambientGradJacobian Phi f y c d * tangentialGradVec Phi f y d) -
  tangentialDivExpr Phi (ambientGradJacobian Phi f) y * tangentialGradVec Phi f y a

/-- **Pointwise Bochner-Reilly Tangential Divergence Identity**:
On any `S : EmbeddedMinimalSphereHypersurface m` whose defining function admits a `C³` extension
`Phi3` (`Phi3.toTwiceDiffAmbientFunction = S.Phi`), for every `C³` ambient function `f3`
(`f = f3.toTwiceDiffAmbientFunction`), `ambientBochnerField S.Phi f` admits continuous ambient
partials `DZ` on `regularOpenSet S.Phi`, is tangent to `S.carrier`, and satisfies at every
`x ∈ S.carrier`:
`div_Σ Z(x) = ‖D^Σ g‖_F² + (m - 2) ‖g‖² - 2 ‖A g‖² - (Δ_Σ f(x))²`. -/
theorem pointwise_bochner_divergence_identity {m : ℕ}
    (Phi3 f3 : ThriceDiffAmbientFunction (m + 2))
    (S : EmbeddedMinimalSphereHypersurface m)
    (hPhi3 : Phi3.toTwiceDiffAmbientFunction = S.Phi) :
    let f := f3.toTwiceDiffAmbientFunction
    ∃ DZ : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ,
      (∀ a : Fin (m + 2),
        HasContPartialsOn (regularOpenSet S.Phi)
          (fun y => ambientBochnerField S.Phi f y a)
          (fun y b => DZ y a b)) ∧
      (∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → S.Phi.val x = 0 →
        (∀ a : Fin (m + 2),
          (∑ b : Fin (m + 2),
            tangentialProjectorEntry S.Phi x a b * ambientBochnerField S.Phi f x b) =
          ambientBochnerField S.Phi f x a) ∧
        tangentialDivExpr S.Phi DZ x =
          matFrobSq (tangentialJacobianEntry S.Phi (ambientGradJacobian S.Phi f) x) +
            ((m : ℝ) - 2) * vecNormSq (tangentialGradVec S.Phi f x) -
            2 * vecNormSq (fun a =>
              ∑ c : Fin (m + 2), shapeOperatorEntry S.Phi x a c * tangentialGradVec S.Phi f x c) -
            (minimalSurfaceLaplaceBeltrami S.Phi f x) ^ 2) := by
  intro f
  obtain ⟨ddg, hddg0⟩ := thriceDiff_gradJacobian_hasContPartialsOn Phi3 f3
  rw [hPhi3] at hddg0
  let U := regularOpenSet S.Phi
  have hB := ambient_basic_hasContPartialsOn S.Phi
  have hP := hB.2.2.2
  have hg := tangentialGradVec_hasContPartialsOn S.Phi f
  let DZ : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ :=
    fun y a b =>
      (∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
        ((ambientProjectorDeriv S.Phi y a c b * ambientGradJacobian S.Phi f y c d +
          tangentialProjectorEntry S.Phi y a c * ddg y c d b) * tangentialGradVec S.Phi f y d +
          (tangentialProjectorEntry S.Phi y a c * ambientGradJacobian S.Phi f y c d) *
            ambientGradJacobian S.Phi f y d b)) -
      ((∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
          (ambientProjectorDeriv S.Phi y c d b * ambientGradJacobian S.Phi f y c d +
            tangentialProjectorEntry S.Phi y c d * ddg y c d b)) *
          tangentialGradVec S.Phi f y a +
        tangentialDivExpr S.Phi (ambientGradJacobian S.Phi f) y *
          ambientGradJacobian S.Phi f y a b)
  refine ⟨DZ, ?_, ?_⟩
  · intro a
    have hdiv_c : ContinuousOn
        (fun y => tangentialDivExpr S.Phi (ambientGradJacobian S.Phi f) y) U :=
      continuousOn_finsetSum Finset.univ (fun c _ =>
        continuousOn_finsetSum Finset.univ (fun d _ => (hP c d).1.mul (hddg0 c d).1))
    have hdiv_p : HasContPartialsOn U
        (fun y => tangentialDivExpr S.Phi (ambientGradJacobian S.Phi f) y)
        (fun y b => ∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
          (ambientProjectorDeriv S.Phi y c d b * ambientGradJacobian S.Phi f y c d +
            tangentialProjectorEntry S.Phi y c d * ddg y c d b)) :=
      HasContPartialsOn.finsetSum Finset.univ (fun c _ =>
        HasContPartialsOn.finsetSum Finset.univ (fun d _ =>
          (hP c d).2.mul (hP c d).1 (hddg0 c d).1 (hddg0 c d).2))
    have h1_p := HasContPartialsOn.finsetSum Finset.univ (fun c _ =>
      HasContPartialsOn.finsetSum Finset.univ (fun d _ =>
        (((hP a c).2.mul (hP a c).1 (hddg0 c d).1 (hddg0 c d).2).mul
          ((hP a c).1.mul (hddg0 c d).1) (hg d).1 (hg d).2)))
    unfold ambientBochnerField
    exact h1_p.sub (hdiv_p.mul hdiv_c (hg a).1 (hg a).2)
  · intro x hx1 hx0
    have hreg : 0 < vecNormSq (sphereGradientVec S.Phi x) := S.hRegular x hx1 hx0
    obtain ⟨r_box, hr_box, hball_box⟩ := exists_box_in_regularOpenSet S.Phi hreg
    let P := tangentialProjectorEntry S.Phi x
    let A := shapeOperatorEntry S.Phi x
    let nu := sphereUnitNormalVec S.Phi x
    let g := tangentialGradVec S.Phi f x
    let J := ambientGradJacobian S.Phi f x
    let Dg := tangentialJacobianEntry S.Phi (ambientGradJacobian S.Phi f) x
    let H := minimalSurfaceHessianEntry S.Phi f x
    obtain ⟨hPsym, hPx, hPnu, hPidem, hPtr⟩ :
        (∀ i j : Fin (m + 2), P i j = P j i) ∧
        (∀ i : Fin (m + 2), ∑ j : Fin (m + 2), P i j * x j = 0) ∧
        (∀ i : Fin (m + 2), ∑ j : Fin (m + 2), P i j * nu j = 0) ∧
        (∀ i j : Fin (m + 2), ∑ k : Fin (m + 2), P i k * P k j = P i j) ∧
        (∑ i : Fin (m + 2), P i i) = (m : ℝ) :=
      tangentialProjector_basic_props S.Phi hx1 hreg
    obtain ⟨hAsym, hPA, hAP, hAtr⟩ :
        (∀ i j : Fin (m + 2), A i j = A j i) ∧
        (∀ i j : Fin (m + 2), ∑ k : Fin (m + 2), P i k * A k j = A i j) ∧
        (∀ i j : Fin (m + 2), ∑ k : Fin (m + 2), A i k * P k j = A i j) ∧
        (∑ i : Fin (m + 2), A i i) = 0 :=
      shapeOperator_basic_props S hx1 hx0
    have hHs : ∀ a b : Fin (m + 2), H a b = H b a :=
      fun a b => minimalSurfaceHessian_symm S f hx1 hx0 a b
    have hpd_contr :
        ∀ a c b : Fin (m + 2),
          (∑ d : Fin (m + 2), ambientProjectorDeriv S.Phi x a c d * P d b) =
            -(P a b * x c + x a * P c b) + (A a b * nu c + nu a * A c b) :=
      fun a c b => projectorDeriv_tangential_contraction S.Phi hx1 hreg a c b
    have htrial := pointwise_trial_field_jacobian_identities S f hx1 hx0
    have hDg : ∀ a b : Fin (m + 2), Dg a b = H a b + nu a * (∑ c : Fin (m + 2), A b c * g c) - x a * g b :=
      htrial.2.2.2.2.2.1
    have hdiv_g : tangentialDivExpr S.Phi (ambientGradJacobian S.Phi f) x =
        minimalSurfaceLaplaceBeltrami S.Phi f x :=
      htrial.2.2.2.2.2.2.2.1
    have hDg_frob :
        matFrobSq Dg =
          matFrobSq H + vecNormSq (fun a => ∑ c : Fin (m + 2), A a c * g c) + vecNormSq g :=
      htrial.2.2.2.2.2.2.2.2.1
    have hnu_norm : vecNormSq nu = 1 := (sphereUnitNormal_normSq_and_orth S.Phi hx1 hreg).1
    have hx_nu : (∑ a : Fin (m + 2), x a * nu a) = 0 := by
      have hnu_x := (sphereUnitNormal_normSq_and_orth S.Phi hx1 hreg).2
      unfold vecDot at hnu_x
      have hp : ∀ a : Fin (m + 2), x a * nu a = sphereUnitNormalVec S.Phi x a * x a :=
        fun a => by dsimp [nu]; ring
      rw [Finset.sum_congr rfl (fun a _ => hp a), hnu_x]
    have hPg : ∀ a : Fin (m + 2), (∑ b : Fin (m + 2), P a b * g b) = g a := by
      intro a
      dsimp [g]; unfold tangentialGradVec
      have h1 :
          (∑ b : Fin (m + 2), P a b * ∑ c : Fin (m + 2), P b c * f.grad x c) =
            ∑ c : Fin (m + 2), (∑ b : Fin (m + 2), P a b * P b c) * f.grad x c := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      rw [h1]; refine Finset.sum_congr rfl (fun c _ => by rw [hPidem a c])
    have hAx : ∀ a : Fin (m + 2), (∑ c : Fin (m + 2), A c a * x c) = 0 := by
      intro a
      have hp : ∀ c : Fin (m + 2), A c a * x c = ∑ k : Fin (m + 2), (P k c * x c) * A k a := by
        intro c; rw [← hPA c a, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k _ => by rw [hPsym c k]; ring)
      rw [Finset.sum_congr rfl (fun c _ => hp c), Finset.sum_comm]
      refine Finset.sum_eq_zero (fun k _ => by rw [← Finset.sum_mul, hPx k, zero_mul])
    have hAnu : ∀ a : Fin (m + 2), (∑ c : Fin (m + 2), A c a * nu c) = 0 := by
      intro a
      have hp : ∀ c : Fin (m + 2), A c a * nu c = ∑ k : Fin (m + 2), (P k c * nu c) * A k a := by
        intro c; rw [← hPA c a, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k _ => by rw [hPsym c k]; ring)
      rw [Finset.sum_congr rfl (fun c _ => hp c), Finset.sum_comm]
      refine Finset.sum_eq_zero (fun k _ => by rw [← Finset.sum_mul, hPnu k, zero_mul])
    have hPH : ∀ a b : Fin (m + 2), (∑ k : Fin (m + 2), P a k * H k b) = H a b := by
      intro a b
      dsimp [H]; unfold minimalSurfaceHessianEntry
      simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 :
          (∑ k : Fin (m + 2),
            P a k * ∑ r : Fin (m + 2), ∑ l : Fin (m + 2), P k r * f.hess x r l * P l b) =
          ∑ r : Fin (m + 2), ∑ l : Fin (m + 2), P a r * f.hess x r l * P l b := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        have hp : ∀ k : Fin (m + 2),
            P a k * (P k r * f.hess x r l * P l b) = (P a k * P k r) * (f.hess x r l * P l b) :=
          fun _ => by ring
        rw [Finset.sum_congr rfl (fun k _ => hp k), ← Finset.sum_mul, hPidem a r]; ring
      have h2 :
          (∑ k : Fin (m + 2), P a k * ((∑ r : Fin (m + 2), nu r * f.grad x r) * A k b)) =
            (∑ r : Fin (m + 2), nu r * f.grad x r) * A a b := by
        have hp : ∀ k : Fin (m + 2),
            P a k * ((∑ r : Fin (m + 2), nu r * f.grad x r) * A k b) =
              (∑ r : Fin (m + 2), nu r * f.grad x r) * (P a k * A k b) := fun _ => by ring
        rw [Finset.sum_congr rfl (fun k _ => hp k), ← Finset.mul_sum, hPA a b]
      have h3 :
          (∑ k : Fin (m + 2), P a k * ((∑ r : Fin (m + 2), x r * f.grad x r) * P k b)) =
            (∑ r : Fin (m + 2), x r * f.grad x r) * P a b := by
        have hp : ∀ k : Fin (m + 2),
            P a k * ((∑ r : Fin (m + 2), x r * f.grad x r) * P k b) =
              (∑ r : Fin (m + 2), x r * f.grad x r) * (P a k * P k b) := fun _ => by ring
        rw [Finset.sum_congr rfl (fun k _ => hp k), ← Finset.mul_sum, hPidem a b]
      rw [h1, h2, h3]
    have hHx : ∀ b : Fin (m + 2), (∑ a : Fin (m + 2), H a b * x a) = 0 := by
      intro b
      have hp : ∀ a : Fin (m + 2), H a b * x a = ∑ k : Fin (m + 2), (P k a * x a) * H k b := by
        intro a; rw [← hPH a b, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k _ => by rw [hPsym a k]; ring)
      rw [Finset.sum_congr rfl (fun a _ => hp a), Finset.sum_comm]
      refine Finset.sum_eq_zero (fun k _ => by rw [← Finset.sum_mul, hPx k, zero_mul])
    have hHnu : ∀ b : Fin (m + 2), (∑ a : Fin (m + 2), H a b * nu a) = 0 := by
      intro b
      have hp : ∀ a : Fin (m + 2), H a b * nu a = ∑ k : Fin (m + 2), (P k a * nu a) * H k b := by
        intro a; rw [← hPH a b, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k _ => by rw [hPsym a k]; ring)
      rw [Finset.sum_congr rfl (fun a _ => hp a), Finset.sum_comm]
      refine Finset.sum_eq_zero (fun k _ => by rw [← Finset.sum_mul, hPnu k, zero_mul])
    have hJ_tan :
        ∀ (u : Fin (m + 2) → ℝ),
          (∀ k : Fin (m + 2), (∑ b : Fin (m + 2), P k b * u b) = u k) →
          ∀ c : Fin (m + 2),
            (∑ d : Fin (m + 2), J c d * u d) =
              (∑ k : Fin (m + 2), H c k * u k) +
                nu c * (∑ k : Fin (m + 2), (∑ r : Fin (m + 2), A k r * g r) * u k) -
                x c * (∑ k : Fin (m + 2), g k * u k) := by
      intro u hu c
      have h1 : (∑ d : Fin (m + 2), J c d * u d) = ∑ k : Fin (m + 2), Dg c k * u k := by
        have hd : ∀ d : Fin (m + 2), J c d * u d =
            ∑ k : Fin (m + 2), (J c d * P d k) * u k := by
          intro d; rw [← hu d, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => by rw [hPsym d k]; ring)
        rw [Finset.sum_congr rfl (fun d _ => hd d), Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => by rw [← Finset.sum_mul]; rfl)
      rw [h1]
      simp_rw [hDg]
      have hp : ∀ k : Fin (m + 2),
          (H c k + nu c * (∑ r : Fin (m + 2), A k r * g r) - x c * g k) * u k =
            H c k * u k + nu c * ((∑ r : Fin (m + 2), A k r * g r) * u k) -
              x c * (g k * u k) := fun _ => by ring
      rw [Finset.sum_congr rfl (fun k _ => hp k), Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have htan_Z :
        ∀ a : Fin (m + 2),
          (∑ b : Fin (m + 2), P a b * ambientBochnerField S.Phi f x b) =
            ambientBochnerField S.Phi f x a := by
      intro a
      unfold ambientBochnerField
      change (∑ b, P a b * ((∑ c, ∑ d, P b c * J c d * g d) -
          tangentialDivExpr S.Phi (ambientGradJacobian S.Phi f) x * g b)) = _
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      · have h1 :
            (∑ b : Fin (m + 2), P a b * ∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
              P b c * J c d * g d) =
            ∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
              (∑ b : Fin (m + 2), P a b * P b c) * J c d * g d := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun d _ => ?_)
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun _ _ => by ring)
        rw [h1]
        refine Finset.sum_congr rfl (fun c _ =>
          Finset.sum_congr rfl (fun d _ => by rw [hPidem a c]))
      · have hp : ∀ b : Fin (m + 2),
            P a b * (tangentialDivExpr S.Phi (ambientGradJacobian S.Phi f) x * g b) =
              tangentialDivExpr S.Phi (ambientGradJacobian S.Phi f) x * (P a b * g b) :=
          fun _ => by ring
        rw [Finset.sum_congr rfl (fun b _ => hp b), ← Finset.mul_sum, hPg a]
    let Ag : Fin (m + 2) → ℝ := fun a => ∑ c : Fin (m + 2), A a c * g c
    have hPAg : ∀ a : Fin (m + 2), (∑ b : Fin (m + 2), P a b * Ag b) = Ag a := by
      intro a; dsimp [Ag]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      have hp : ∀ b : Fin (m + 2), P a b * (A b c * g c) = (P a b * A b c) * g c :=
        fun _ => by ring
      rw [Finset.sum_congr rfl (fun b _ => hp b), ← Finset.sum_mul, hPA a c]
    have ht1 :
        (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), ∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
          P a b * (ambientProjectorDeriv S.Phi x a c b * J c d * g d)) =
        (m : ℝ) * vecNormSq g := by
      have htrace_dP :
          ∀ c : Fin (m + 2),
            (∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
              ambientProjectorDeriv S.Phi x a c b * P b a) = -(m : ℝ) * x c := by
        intro c
        simp_rw [hpd_contr _ c _]
        have hp : ∀ a : Fin (m + 2),
            -(P a a * x c + x a * P c a) + (A a a * nu c + nu a * A c a) =
              -x c * P a a - (P c a * x a) + nu c * A a a + (A c a * nu a) :=
          fun _ => by ring
        rw [Finset.sum_congr rfl (fun a _ => hp a), Finset.sum_add_distrib,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hPtr, hPx c, hAtr]
        have hAnu_c : (∑ a : Fin (m + 2), A c a * nu a) = 0 := by
          have hp2 : ∀ a : Fin (m + 2), A c a * nu a = A a c * nu a :=
            fun a => by rw [hAsym c a]
          rw [Finset.sum_congr rfl (fun a _ => hp2 a), hAnu c]
        rw [hAnu_c]; ring
      have hswap1 :
          (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), ∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
            P a b * (ambientProjectorDeriv S.Phi x a c b * J c d * g d)) =
          ∑ c : Fin (m + 2),
            (∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
              ambientProjectorDeriv S.Phi x a c b * P b a) *
            (∑ d : Fin (m + 2), J c d * g d) := by
        have hab :
            ∀ a b : Fin (m + 2),
              (∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
                P a b * (ambientProjectorDeriv S.Phi x a c b * J c d * g d)) =
              ∑ c : Fin (m + 2),
                (ambientProjectorDeriv S.Phi x a c b * P b a) *
                  (∑ d : Fin (m + 2), J c d * g d) := by
          intro a b
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun d _ => by rw [hPsym a b]; ring)
        simp_rw [hab]
        rw [Finset.sum_comm]
        have hb2 :
            ∀ b : Fin (m + 2),
              (∑ a : Fin (m + 2), ∑ c : Fin (m + 2),
                (ambientProjectorDeriv S.Phi x a c b * P b a) *
                  (∑ d : Fin (m + 2), J c d * g d)) =
              ∑ c : Fin (m + 2),
                (∑ a : Fin (m + 2), ambientProjectorDeriv S.Phi x a c b * P b a) *
                  (∑ d : Fin (m + 2), J c d * g d) := by
          intro b; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun c _ => by rw [← Finset.sum_mul])
        simp_rw [hb2]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [← Finset.sum_mul, Finset.sum_comm]
      rw [hswap1]
      simp_rw [htrace_dP, hJ_tan g hPg]
      have hp :
          ∀ c : Fin (m + 2),
            (-(m : ℝ) * x c) *
              ((∑ k : Fin (m + 2), H c k * g k) +
                nu c * (∑ k : Fin (m + 2), (∑ r : Fin (m + 2), A k r * g r) * g k) -
                x c * (∑ k : Fin (m + 2), g k * g k)) =
            -(m : ℝ) * (∑ k : Fin (m + 2), (H c k * x c) * g k) -
              (m : ℝ) * (x c * nu c) * (∑ k : Fin (m + 2), Ag k * g k) +
              ((m : ℝ) * (x c) ^ 2) * vecNormSq g := by
        intro c
        have hg2 : (∑ k : Fin (m + 2), g k * g k) = vecNormSq g :=
          Finset.sum_congr rfl (fun _ _ => by ring)
        change (-(m : ℝ) * x c) *
            ((∑ k, H c k * g k) + nu c * (∑ k, Ag k * g k) - x c * (∑ k, g k * g k)) = _
        rw [hg2]
        have hH_mul : x c * (∑ k : Fin (m + 2), H c k * g k) =
            ∑ k : Fin (m + 2), (H c k * x c) * g k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
        calc (-(m : ℝ) * x c) *
              ((∑ k : Fin (m + 2), H c k * g k) +
                nu c * (∑ k : Fin (m + 2), Ag k * g k) -
                x c * vecNormSq g)
          _ = -(m : ℝ) * (x c * ∑ k : Fin (m + 2), H c k * g k) -
                (m : ℝ) * (x c * nu c) * (∑ k : Fin (m + 2), Ag k * g k) +
                ((m : ℝ) * (x c) ^ 2) * vecNormSq g := by ring
          _ = _ := by rw [hH_mul]
      rw [Finset.sum_congr rfl (fun c _ => hp c), Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
        ← Finset.sum_mul, ← Finset.mul_sum]
      have hHx_g : (∑ c : Fin (m + 2), ∑ k : Fin (m + 2), (H c k * x c) * g k) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero (fun k _ => by rw [← Finset.sum_mul, hHx k, zero_mul])
      change -(m : ℝ) * (∑ c, ∑ k, (H c k * x c) * g k) -
          ((m : ℝ) * (∑ c, x c * nu c)) * (∑ k, Ag k * g k) +
          ((m : ℝ) * vecNormSq x) * vecNormSq g = _
      rw [hHx_g, hx_nu, hx1]; ring
    have ht2_eq_t5 :
        (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), ∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
          P a b * (P a c * ddg x c d b * g d)) =
        (∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
          P a b * ((∑ c : Fin (m + 2), ∑ d : Fin (m + 2), P c d * ddg x c d b) * g a)) := by
      have hlhs :
          (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), ∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
            P a b * (P a c * ddg x c d b * g d)) =
          ∑ d : Fin (m + 2), ∑ c : Fin (m + 2), ∑ b : Fin (m + 2),
            P b c * ddg x c d b * g d := by
        have hstepA :
            (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), ∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
              P a b * (P a c * ddg x c d b * g d)) =
            ∑ b : Fin (m + 2), ∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
              P b c * ddg x c d b * g d := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun d _ => ?_)
          have hp : ∀ a : Fin (m + 2),
              P a b * (P a c * ddg x c d b * g d) = (P b a * P a c) * (ddg x c d b * g d) :=
            fun a => by rw [hPsym a b]; ring
          rw [Finset.sum_congr rfl (fun a _ => hp a), ← Finset.sum_mul, hPidem b c]; ring
        rw [hstepA, Finset.sum_comm]
        have hc : ∀ c : Fin (m + 2),
            (∑ b : Fin (m + 2), ∑ d : Fin (m + 2), P b c * ddg x c d b * g d) =
              ∑ d : Fin (m + 2), ∑ b : Fin (m + 2), P b c * ddg x c d b * g d :=
          fun _ => Finset.sum_comm
        simp_rw [hc]; exact Finset.sum_comm
      have hrhs :
          (∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
            P a b * ((∑ c : Fin (m + 2), ∑ d : Fin (m + 2), P c d * ddg x c d b) * g a)) =
          ∑ b : Fin (m + 2), ∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
            P c d * ddg x c d b * g b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        have hp : ∀ a : Fin (m + 2),
            P a b * ((∑ c : Fin (m + 2), ∑ d : Fin (m + 2), P c d * ddg x c d b) * g a) =
              (∑ c : Fin (m + 2), ∑ d : Fin (m + 2), P c d * ddg x c d b) * (P b a * g a) :=
          fun a => by rw [hPsym a b]; ring
        rw [Finset.sum_congr rfl (fun a _ => hp a), ← Finset.mul_sum, hPg b]
        simp_rw [Finset.sum_mul]
      rw [hlhs, hrhs]
      refine Finset.sum_congr rfl (fun x₁ _ =>
        Finset.sum_congr rfl (fun x₂ _ =>
          Finset.sum_congr rfl (fun x₃ _ => ?_)))
      have hcl := clairaut_second_partial_symm (hg x₂).2 (fun d => (hddg0 x₂ d).2)
        hr_box hball_box x₁ x₃
      rw [hPsym x₃ x₂, hcl]
    have ht3_sub_t4 :
        (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), ∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
          P a b * ((P a c * J c d) * J d b)) -
        (∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
          P a b * ((∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
            ambientProjectorDeriv S.Phi x c d b * J c d) * g a)) =
        matFrobSq H - vecNormSq g - vecNormSq Ag := by
      have ht3_eq :
          (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), ∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
            P a b * ((P a c * J c d) * J d b)) =
          matFrobSq H +
            (∑ c : Fin (m + 2), ∑ d : Fin (m + 2), J c d * (nu d * Ag c - x d * g c)) := by
        have h1 :
            (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), ∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
              P a b * ((P a c * J c d) * J d b)) =
            ∑ c : Fin (m + 2), ∑ d : Fin (m + 2), J c d * Dg d c := by
          rw [Finset.sum_comm]
          have hb : ∀ b : Fin (m + 2),
              (∑ a : Fin (m + 2), ∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
                P a b * ((P a c * J c d) * J d b)) =
              ∑ c : Fin (m + 2), ∑ d : Fin (m + 2), (J c d * J d b) * P b c := by
            intro b; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun c _ => ?_)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun d _ => ?_)
            have hp : ∀ a : Fin (m + 2),
                P a b * ((P a c * J c d) * J d b) = (J c d * J d b) * (P b a * P a c) :=
              fun a => by rw [hPsym a b]; ring
            rw [Finset.sum_congr rfl (fun a _ => hp a), ← Finset.mul_sum, hPidem b c]
          simp_rw [hb]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun d _ => ?_)
          have hp2 : ∀ b : Fin (m + 2), (J c d * J d b) * P b c = J c d * (J d b * P b c) :=
            fun _ => by ring
          rw [Finset.sum_congr rfl (fun b _ => hp2 b), ← Finset.mul_sum]; rfl
        rw [h1]
        have hDg_Ag : ∀ d c : Fin (m + 2),
            Dg d c = H d c + nu d * Ag c - x d * g c := hDg
        simp_rw [hDg_Ag]
        have hp : ∀ c d : Fin (m + 2),
            J c d * (H d c + nu d * Ag c - x d * g c) =
              J c d * H d c + J c d * (nu d * Ag c - x d * g c) := fun _ _ => by ring
        simp_rw [hp, Finset.sum_add_distrib]
        congr 1
        have hc_eq :
            ∀ c : Fin (m + 2),
              (∑ d : Fin (m + 2), J c d * H d c) =
                (∑ k : Fin (m + 2), (H c k) ^ 2) +
                  (∑ k : Fin (m + 2), Ag k * (H k c * nu c)) -
                  (∑ k : Fin (m + 2), g k * (H k c * x c)) := by
          intro c
          have hH_col : ∀ k : Fin (m + 2), (∑ b : Fin (m + 2), P k b * H b c) = H k c :=
            fun k => hPH k c
          rw [hJ_tan (fun d => H d c) hH_col c]
          have hsym_H : ∀ k : Fin (m + 2), H c k * H k c = (H c k) ^ 2 :=
            fun k => by rw [hHs k c]; ring
          rw [Finset.sum_congr rfl (fun k _ => hsym_H k)]
          have hm1 : nu c * (∑ k : Fin (m + 2), Ag k * H k c) =
              ∑ k : Fin (m + 2), Ag k * (H k c * nu c) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
          have hm2 : x c * (∑ k : Fin (m + 2), g k * H k c) =
              ∑ k : Fin (m + 2), g k * (H k c * x c) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
          dsimp [Ag] at hm1 ⊢
          linarith
        rw [Finset.sum_congr rfl (fun c _ => hc_eq c), Finset.sum_sub_distrib,
          Finset.sum_add_distrib]
        have hz_nu : (∑ c : Fin (m + 2), ∑ k : Fin (m + 2), Ag k * (H k c * nu c)) = 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero (fun k _ => ?_)
          rw [← Finset.mul_sum]
          have hp2 : ∀ c : Fin (m + 2), H k c * nu c = H c k * nu c :=
            fun c => by rw [hHs k c]
          rw [Finset.sum_congr rfl (fun c _ => hp2 c), hHnu k, mul_zero]
        have hz_x : (∑ c : Fin (m + 2), ∑ k : Fin (m + 2), g k * (H k c * x c)) = 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero (fun k _ => ?_)
          rw [← Finset.mul_sum]
          have hp2 : ∀ c : Fin (m + 2), H k c * x c = H c k * x c :=
            fun c => by rw [hHs k c]
          rw [Finset.sum_congr rfl (fun c _ => hp2 c), hHx k, mul_zero]
        rw [hz_nu, hz_x]; unfold matFrobSq; ring
      have ht4_eq :
          (∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
            P a b * ((∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
              ambientProjectorDeriv S.Phi x c d b * J c d) * g a)) =
          (∑ c : Fin (m + 2), ∑ d : Fin (m + 2), J c d * (nu d * Ag c - x d * g c)) +
            vecNormSq g + vecNormSq Ag := by
        have h1 :
            (∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
              P a b * ((∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
                ambientProjectorDeriv S.Phi x c d b * J c d) * g a)) =
            ∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
              J c d *
                (∑ a : Fin (m + 2),
                  (∑ b : Fin (m + 2), ambientProjectorDeriv S.Phi x c d b * P b a) * g a) := by
          have hab : ∀ a : Fin (m + 2),
              (∑ b : Fin (m + 2),
                P a b * ((∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
                  ambientProjectorDeriv S.Phi x c d b * J c d) * g a)) =
              ∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
                J c d * ((∑ b : Fin (m + 2), ambientProjectorDeriv S.Phi x c d b * P b a) * g a) := by
            intro a
            have hb_pt : ∀ b : Fin (m + 2),
                P a b * ((∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
                  ambientProjectorDeriv S.Phi x c d b * J c d) * g a) =
                ∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
                  J c d * ((ambientProjectorDeriv S.Phi x c d b * P b a) * g a) := by
              intro b
              rw [hPsym a b, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun c _ => ?_)
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun d _ => by ring)
            simp_rw [hb_pt]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun c _ => ?_)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun d _ => by
              rw [← Finset.mul_sum, ← Finset.sum_mul])
          simp_rw [hab]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun d _ => by rw [← Finset.mul_sum])
        rw [h1]
        have hdP_g :
            ∀ c d : Fin (m + 2),
              (∑ a : Fin (m + 2),
                (∑ b : Fin (m + 2), ambientProjectorDeriv S.Phi x c d b * P b a) * g a) =
              (nu d * Ag c - x d * g c) + (nu c * Ag d - x c * g d) := by
          intro c d
          simp_rw [hpd_contr c d _]
          have hp : ∀ a : Fin (m + 2),
              (-(P c a * x d + x c * P d a) + (A c a * nu d + nu c * A d a)) * g a =
                -x d * (P c a * g a) - x c * (P d a * g a) +
                  nu d * (A c a * g a) + nu c * (A d a * g a) := fun _ => by ring
          rw [Finset.sum_congr rfl (fun a _ => hp a), Finset.sum_add_distrib,
            Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
            hPg c, hPg d]
          dsimp [Ag]; ring
        simp_rw [hdP_g, mul_add, Finset.sum_add_distrib]
        suffices hrem :
            (∑ c : Fin (m + 2), ∑ d : Fin (m + 2), J c d * (nu c * Ag d - x c * g d)) =
              vecNormSq g + vecNormSq Ag by
          linarith
        have h_c :
            ∀ c : Fin (m + 2),
              (∑ d : Fin (m + 2), J c d * (nu c * Ag d - x c * g d)) =
                nu c * (∑ d : Fin (m + 2), J c d * Ag d) -
                  x c * (∑ d : Fin (m + 2), J c d * g d) := by
          intro c
          have hp : ∀ d : Fin (m + 2),
              J c d * (nu c * Ag d - x c * g d) =
                nu c * (J c d * Ag d) - x c * (J c d * g d) := fun _ => by ring
          rw [Finset.sum_congr rfl (fun d _ => hp d), Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum]
        simp_rw [h_c, hJ_tan Ag hPAg, hJ_tan g hPg, Finset.sum_sub_distrib]
        have hAg2 : (∑ k : Fin (m + 2), Ag k * Ag k) = vecNormSq Ag :=
          Finset.sum_congr rfl (fun _ _ => by ring)
        have hg2 : (∑ k : Fin (m + 2), g k * g k) = vecNormSq g :=
          Finset.sum_congr rfl (fun _ _ => by ring)
        have hnu_part :
            (∑ c : Fin (m + 2),
              nu c * ((∑ k : Fin (m + 2), H c k * Ag k) +
                nu c * (∑ k : Fin (m + 2), (∑ r : Fin (m + 2), A k r * g r) * Ag k) -
                x c * (∑ k : Fin (m + 2), g k * Ag k))) =
            vecNormSq Ag := by
          have hp : ∀ c : Fin (m + 2),
              nu c * ((∑ k : Fin (m + 2), H c k * Ag k) +
                nu c * (∑ k : Fin (m + 2), (∑ r : Fin (m + 2), A k r * g r) * Ag k) -
                x c * (∑ k : Fin (m + 2), g k * Ag k)) =
              (∑ k : Fin (m + 2), (H c k * nu c) * Ag k) +
                (nu c) ^ 2 * vecNormSq Ag -
                (x c * nu c) * (∑ k : Fin (m + 2), g k * Ag k) := by
            intro c
            change nu c * ((∑ k, H c k * Ag k) + nu c * (∑ k, Ag k * Ag k) -
                x c * (∑ k, g k * Ag k)) = _
            rw [hAg2]
            have hm : nu c * (∑ k : Fin (m + 2), H c k * Ag k) =
                ∑ k : Fin (m + 2), (H c k * nu c) * Ag k := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
            calc nu c * ((∑ k : Fin (m + 2), H c k * Ag k) +
                  nu c * vecNormSq Ag - x c * (∑ k : Fin (m + 2), g k * Ag k))
              _ = nu c * (∑ k : Fin (m + 2), H c k * Ag k) +
                    (nu c) ^ 2 * vecNormSq Ag -
                    (x c * nu c) * (∑ k : Fin (m + 2), g k * Ag k) := by ring
              _ = _ := by rw [hm]
          rw [Finset.sum_congr rfl (fun c _ => hp c), Finset.sum_sub_distrib,
            Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
          have hzH : (∑ c : Fin (m + 2), ∑ k : Fin (m + 2), (H c k * nu c) * Ag k) = 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero (fun k _ => by rw [← Finset.sum_mul, hHnu k, zero_mul])
          change (∑ c, ∑ k, (H c k * nu c) * Ag k) +
              vecNormSq nu * vecNormSq Ag -
              (∑ c, x c * nu c) * (∑ k, g k * Ag k) = _
          rw [hzH, hnu_norm, hx_nu]; ring
        have hx_part :
            (∑ c : Fin (m + 2),
              x c * ((∑ k : Fin (m + 2), H c k * g k) +
                nu c * (∑ k : Fin (m + 2), (∑ r : Fin (m + 2), A k r * g r) * g k) -
                x c * (∑ k : Fin (m + 2), g k * g k))) =
            -vecNormSq g := by
          have hp : ∀ c : Fin (m + 2),
              x c * ((∑ k : Fin (m + 2), H c k * g k) +
                nu c * (∑ k : Fin (m + 2), (∑ r : Fin (m + 2), A k r * g r) * g k) -
                x c * (∑ k : Fin (m + 2), g k * g k)) =
              (∑ k : Fin (m + 2), (H c k * x c) * g k) +
                (x c * nu c) * (∑ k : Fin (m + 2), Ag k * g k) -
                (x c) ^ 2 * vecNormSq g := by
            intro c
            change x c * ((∑ k, H c k * g k) + nu c * (∑ k, Ag k * g k) -
                x c * (∑ k, g k * g k)) = _
            rw [hg2]
            have hm : x c * (∑ k : Fin (m + 2), H c k * g k) =
                ∑ k : Fin (m + 2), (H c k * x c) * g k := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
            calc x c * ((∑ k : Fin (m + 2), H c k * g k) +
                  nu c * (∑ k : Fin (m + 2), Ag k * g k) - x c * vecNormSq g)
              _ = x c * (∑ k : Fin (m + 2), H c k * g k) +
                    (x c * nu c) * (∑ k : Fin (m + 2), Ag k * g k) -
                    (x c) ^ 2 * vecNormSq g := by ring
              _ = _ := by rw [hm]
          rw [Finset.sum_congr rfl (fun c _ => hp c), Finset.sum_sub_distrib,
            Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
          have hzH : (∑ c : Fin (m + 2), ∑ k : Fin (m + 2), (H c k * x c) * g k) = 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero (fun k _ => by rw [← Finset.sum_mul, hHx k, zero_mul])
          change (∑ c, ∑ k, (H c k * x c) * g k) +
              (∑ c, x c * nu c) * (∑ k, Ag k * g k) -
              vecNormSq x * vecNormSq g = _
          rw [hzH, hx_nu, hx1]; ring
        rw [hnu_part, hx_part]; ring
      rw [ht3_eq, ht4_eq]; ring
    have ht6 :
        (∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
          P a b * (tangentialDivExpr S.Phi (ambientGradJacobian S.Phi f) x * J a b)) =
        (minimalSurfaceLaplaceBeltrami S.Phi f x) ^ 2 := by
      have hp : ∀ a b : Fin (m + 2),
          P a b * (tangentialDivExpr S.Phi (ambientGradJacobian S.Phi f) x * J a b) =
            tangentialDivExpr S.Phi (ambientGradJacobian S.Phi f) x * (P a b * J a b) :=
        fun _ _ => by ring
      simp_rw [hp, ← Finset.mul_sum]
      change tangentialDivExpr S.Phi (ambientGradJacobian S.Phi f) x *
          tangentialDivExpr S.Phi (ambientGradJacobian S.Phi f) x = _
      rw [hdiv_g]; ring
    have hdiv_Z :
        tangentialDivExpr S.Phi DZ x =
          matFrobSq Dg + ((m : ℝ) - 2) * vecNormSq g -
            2 * vecNormSq Ag - (minimalSurfaceLaplaceBeltrami S.Phi f x) ^ 2 := by
      unfold tangentialDivExpr
      dsimp [DZ]
      have hsplit :
          ∀ a b : Fin (m + 2),
            P a b *
              ((∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
                ((ambientProjectorDeriv S.Phi x a c b * J c d + P a c * ddg x c d b) * g d +
                  (P a c * J c d) * J d b)) -
              ((∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
                (ambientProjectorDeriv S.Phi x c d b * J c d + P c d * ddg x c d b)) * g a +
                tangentialDivExpr S.Phi (ambientGradJacobian S.Phi f) x * J a b)) =
            (∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
              P a b * (ambientProjectorDeriv S.Phi x a c b * J c d * g d)) +
            (∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
              P a b * (P a c * ddg x c d b * g d)) +
            (∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
              P a b * ((P a c * J c d) * J d b)) -
            P a b * ((∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
              ambientProjectorDeriv S.Phi x c d b * J c d) * g a) -
            P a b * ((∑ c : Fin (m + 2), ∑ d : Fin (m + 2), P c d * ddg x c d b) * g a) -
            P a b * (tangentialDivExpr S.Phi (ambientGradJacobian S.Phi f) x * J a b) := by
        intro a b
        have hL :
            P a b * (∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
              ((ambientProjectorDeriv S.Phi x a c b * J c d + P a c * ddg x c d b) * g d +
                (P a c * J c d) * J d b)) =
            (∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
              P a b * (ambientProjectorDeriv S.Phi x a c b * J c d * g d)) +
            (∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
              P a b * (P a c * ddg x c d b * g d)) +
            (∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
              P a b * ((P a c * J c d) * J d b)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun _ _ => by ring)
        have hR :
            (∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
              (ambientProjectorDeriv S.Phi x c d b * J c d + P c d * ddg x c d b)) =
            (∑ c : Fin (m + 2), ∑ d : Fin (m + 2),
              ambientProjectorDeriv S.Phi x c d b * J c d) +
            (∑ c : Fin (m + 2), ∑ d : Fin (m + 2), P c d * ddg x c d b) := by
          simp_rw [Finset.sum_add_distrib]
        change P a b * ((∑ c, ∑ d,
            ((ambientProjectorDeriv S.Phi x a c b * J c d + P a c * ddg x c d b) * g d +
              (P a c * J c d) * J d b)) -
          ((∑ c, ∑ d, (ambientProjectorDeriv S.Phi x c d b * J c d + P c d * ddg x c d b)) * g a +
            tangentialDivExpr S.Phi (ambientGradJacobian S.Phi f) x * J a b)) = _
        rw [mul_sub, hL, hR]; ring
      change (∑ a, ∑ b, P a b *
          ((∑ c, ∑ d,
            ((ambientProjectorDeriv S.Phi x a c b * J c d + P a c * ddg x c d b) * g d +
              (P a c * J c d) * J d b)) -
          ((∑ c, ∑ d, (ambientProjectorDeriv S.Phi x c d b * J c d + P c d * ddg x c d b)) * g a +
            tangentialDivExpr S.Phi (ambientGradJacobian S.Phi f) x * J a b))) = _
      simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      linarith [ht1, ht2_eq_t5, ht3_sub_t4, ht6, hDg_frob]
    exact ⟨htan_Z, hdiv_Z⟩

/-- **Pointwise Shifted Trace-Free Hessian Cauchy-Schwarz Inequality**:
At every point `x ∈ S.carrier` of `S : EmbeddedMinimalSphereHypersurface m`, for every `C²`
ambient function `f` and every real shift parameter `β ∈ ℝ`, applying Cauchy-Schwarz on the
rank-`m` tangential subspace (`P_x (H_x + β f(x) A_x) = H_x + β f(x) A_x`, `tr P_x = m`,
`tr H_x = Δ_Σ f(x)`, `tr A_x = 0`) yields:
`(Δ_Σ f(x))² ≤ m * (|∇²_Σ f(x)|_F² + 2 β f(x) ⟨∇²_Σ f(x), A_x⟩_F + β² f(x)² |A_x|_F²)`. -/
theorem pointwise_shifted_hessian_trace_cauchy_schwarz {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    (f : TwiceDiffAmbientFunction (m + 2))
    {x : Fin (m + 2) → ℝ} (hx1 : vecNormSq x = 1) (hx0 : S.Phi.val x = 0)
    (β : ℝ) :
    (minimalSurfaceLaplaceBeltrami S.Phi f x) ^ 2 ≤
      (m : ℝ) * (matFrobSq (minimalSurfaceHessianEntry S.Phi f x) +
        2 * β * f.val x * matDot (minimalSurfaceHessianEntry S.Phi f x) (shapeOperatorEntry S.Phi x) +
        β ^ 2 * (f.val x) ^ 2 * shapeOperatorFrobSq S.Phi x) := by
  have hreg : 0 < vecNormSq (sphereGradientVec S.Phi x) := S.hRegular x hx1 hx0
  obtain ⟨hPsym, _, _, hPidem, hPtr⟩ := tangentialProjector_basic_props S.Phi hx1 hreg
  obtain ⟨hAsym, hPA, _, hAtr⟩ := shapeOperator_basic_props S hx1 hx0
  have hHsym := minimalSurfaceHessian_symm S f hx1 hx0
  have hHtr : matTrace (minimalSurfaceHessianEntry S.Phi f x) =
      minimalSurfaceLaplaceBeltrami S.Phi f x :=
    (pointwise_trial_field_jacobian_identities S f hx1 hx0).2.2.2.2.2.2.1
  set P := tangentialProjectorEntry S.Phi x
  set H := minimalSurfaceHessianEntry S.Phi f x
  set A := shapeOperatorEntry S.Phi x
  let M : Fin (m + 2) → Fin (m + 2) → ℝ := fun a b => H a b + β * f.val x * A a b
  have hPH : ∀ a b : Fin (m + 2), (∑ k : Fin (m + 2), P a k * H k b) = H a b := by
    intro a b
    dsimp [H]; unfold minimalSurfaceHessianEntry
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 :
        (∑ k : Fin (m + 2), P a k * ∑ r : Fin (m + 2), ∑ l : Fin (m + 2),
          P k r * f.hess x r l * P l b) =
        (∑ r : Fin (m + 2), ∑ l : Fin (m + 2), P a r * f.hess x r l * P l b) := by
      trans (∑ r : Fin (m + 2), ∑ l : Fin (m + 2),
          (∑ k : Fin (m + 2), P a k * P k r) * f.hess x r l * P l b)
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        simp_rw [Finset.sum_mul, mul_assoc]
      · refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun l _ => ?_))
        rw [hPidem a r]
    have h2 :
        (∑ k : Fin (m + 2), P a k *
          ((∑ r : Fin (m + 2), sphereUnitNormalVec S.Phi x r * f.grad x r) * A k b)) =
        (∑ r : Fin (m + 2), sphereUnitNormalVec S.Phi x r * f.grad x r) * A a b := by
      have hp : ∀ k : Fin (m + 2),
          P a k * ((∑ r : Fin (m + 2), sphereUnitNormalVec S.Phi x r * f.grad x r) * A k b) =
          (∑ r : Fin (m + 2), sphereUnitNormalVec S.Phi x r * f.grad x r) * (P a k * A k b) :=
        fun _ => by ring
      simp_rw [hp, ← Finset.mul_sum, hPA a b]
    have h3 :
        (∑ k : Fin (m + 2), P a k *
          ((∑ r : Fin (m + 2), x r * f.grad x r) * P k b)) =
        (∑ r : Fin (m + 2), x r * f.grad x r) * P a b := by
      have hp : ∀ k : Fin (m + 2),
          P a k * ((∑ r : Fin (m + 2), x r * f.grad x r) * P k b) =
          (∑ r : Fin (m + 2), x r * f.grad x r) * (P a k * P k b) :=
        fun _ => by ring
      simp_rw [hp, ← Finset.mul_sum, hPidem a b]
    rw [h1, h2, h3]
  have hPM_trace :
      (∑ q : Fin (m + 2) × Fin (m + 2), P q.1 q.2 * M q.1 q.2) =
        minimalSurfaceLaplaceBeltrami S.Phi f x := by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ a : Fin (m + 2), (∑ b : Fin (m + 2), P a b * M a b) = M a a := by
      intro a
      have hp : ∀ b : Fin (m + 2), P a b * M a b = P a b * H b a + β * f.val x * (P a b * A b a) := by
        intro b
        dsimp [M]
        rw [hHsym a b, hAsym a b]; ring
      simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum, hPH a a, hPA a a]
      rfl
    simp_rw [hrow]
    dsimp [M]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hAtr, mul_zero, add_zero]
    exact hHtr
  have hP_frob : (∑ q : Fin (m + 2) × Fin (m + 2), (P q.1 q.2) ^ 2) = (m : ℝ) := by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ a : Fin (m + 2), (∑ b : Fin (m + 2), (P a b) ^ 2) = P a a := by
      intro a
      have hp : ∀ b : Fin (m + 2), (P a b) ^ 2 = P a b * P b a := fun b => by
        rw [sq, hPsym a b]
      simp_rw [hp, hPidem a a]
    simp_rw [hrow]
    exact hPtr
  have hM_frob :
      (∑ q : Fin (m + 2) × Fin (m + 2), (M q.1 q.2) ^ 2) =
        matFrobSq H + 2 * β * f.val x * matDot H A +
          β ^ 2 * (f.val x) ^ 2 * shapeOperatorFrobSq S.Phi x := by
    rw [Fintype.sum_prod_type]
    have hp : ∀ a b : Fin (m + 2),
        (M a b) ^ 2 = (H a b) ^ 2 + 2 * β * f.val x * (H a b * A a b) +
          β ^ 2 * (f.val x) ^ 2 * (A a b) ^ 2 := fun _ _ => by dsimp [M]; ring
    simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  have hcs := finset_cauchy_schwarz_sq (Finset.univ : Finset (Fin (m + 2) × Fin (m + 2)))
    (fun q => P q.1 q.2) (fun q => M q.1 q.2)
  rw [hPM_trace, hP_frob, hM_frob] at hcs
  exact hcs

end TruthMines.YauMinimalHypersurfaceEigenvalue
