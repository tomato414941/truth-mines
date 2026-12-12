import Mathlib.Analysis.SpecialFunctions.Sqrt
import TruthMines.YauMinimalHypersurfaceEigenvalue.CliffordGeometryAndAsymmetricPinching

/-!
# Coordinate-Free Asymmetric Shape-Operator Polarization and `C³` Ambient Submanifold Calculus

Develops coordinate-free asymmetric shape-operator polarization inequalities and the `C¹` / `C³`
ambient directional-derivative calculus (`HasContPartialsOn`, `ThriceDiffAmbientFunction`) on
`EmbeddedMinimalSphereHypersurface m` (`m ≥ 2`):

1. **Part A — Coordinate-Free Polarization Curvature Bounds on `EmbeddedMinimalSphereHypersurface m`**:
   - Proves without matrix diagonalization that at every point `x` of
     `S : EmbeddedMinimalSphereHypersurface m` (`vecNormSq x = 1`, `S.Phi.val x = 0`), if
     `0 ≤ km`, `0 ≤ kp`, and `-km * ‖P_x u‖² ≤ ⟨u, A_x u⟩ ≤ kp * ‖P_x u‖²` for all `u`, then:
     - `‖A_x u‖² ≤ (kp - km) * ⟨u, A_x u⟩ + km * kp * ‖P_x u‖²`,
     - `shapeOperatorFrobSq S.Phi x ≤ (m : ℝ) * km * kp`,
     - `‖A_x u‖² - 2 * b * ⟨u, A_x u⟩ ≤ max (km² + 2 * b * km) (kp² - 2 * b * kp) * ‖P_x u‖²`
       for every `b ∈ ℝ`.

2. **Part B — Ambient `HasContPartialsOn` and `ThriceDiffAmbientFunction` Calculus**:
   - Establishes `HasContPartialsOn` closure under algebraic operations, open-cover gluing, and
     composition with globally `C¹` real functions, the coordinate-step multivariate Mean Value
     Theorem `exists_coord_mvt_box`, Clairaut's mixed-partial symmetry `clairaut_second_partial_symm`,
     and `C¹` regularity of the sphere gradient, unit normal, tangential projector, shape operator,
     scaled mean curvature, and ambient gradient Jacobian on `regularOpenSet S.Phi`.
-/

set_option autoImplicit false

namespace TruthMines.YauMinimalHypersurfaceEigenvalue

open scoped BigOperators

/-! ## Part A: Coordinate-Free Polarization Bounds on `EmbeddedMinimalSphereHypersurface m` -/

/-- Frobenius inner product `⟨M, N⟩_F = ∑ a, ∑ b, M a b * N a b` of two `n × n` real matrices. -/
def matDot {n : ℕ} (M N : Fin n → Fin n → ℝ) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, M a b * N a b

/-- Standard basis vector `e_i` in `ℝ^n`. -/
def stdBasisVec {n : ℕ} (i : Fin n) (a : Fin n) : ℝ :=
  if a = i then 1 else 0

lemma sum_stdBasisVec_mul {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    (∑ a : Fin n, f a * stdBasisVec i a) = f i := by
  unfold stdBasisVec
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hoff : ∑ a ∈ Finset.univ.erase i, f a * (if a = i then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero (fun a ha => by simp [Finset.ne_of_mem_erase ha])
  rw [hoff, add_zero]; simp

/-- **Coordinate-Free Shifted Weingarten Polarization Inequality**:
On any `S : EmbeddedMinimalSphereHypersurface m` at `x ∈ S.carrier` (`vecNormSq x = 1`,
`S.Phi.val x = 0`), if `0 ≤ km`, `0 ≤ kp`, and
`-km * ‖P_x w‖² ≤ ⟨w, A_x w⟩ ≤ kp * ‖P_x w‖²` for every `w : Fin (m + 2) → ℝ`, then for every
`u : Fin (m + 2) → ℝ`:
`‖A_x u‖² ≤ (kp - km) * ⟨u, A_x u⟩ + km * kp * ‖P_x u‖²`. -/
theorem asymmetric_shapeOperator_normSq_polarization {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    {x : Fin (m + 2) → ℝ} (hx1 : vecNormSq x = 1) (hx0 : S.Phi.val x = 0)
    {km kp : ℝ} (hkm : 0 ≤ km) (hkp : 0 ≤ kp)
    (hLow : ∀ w : Fin (m + 2) → ℝ,
      -km * vecNormSq (fun a => ∑ b : Fin (m + 2), tangentialProjectorEntry S.Phi x a b * w b) ≤
        ∑ a : Fin (m + 2), ∑ b : Fin (m + 2), w a * shapeOperatorEntry S.Phi x a b * w b)
    (hHigh : ∀ w : Fin (m + 2) → ℝ,
      (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), w a * shapeOperatorEntry S.Phi x a b * w b) ≤
        kp * vecNormSq (fun a => ∑ b : Fin (m + 2), tangentialProjectorEntry S.Phi x a b * w b))
    (u : Fin (m + 2) → ℝ) :
    vecNormSq (fun a => ∑ b : Fin (m + 2), shapeOperatorEntry S.Phi x a b * u b) ≤
      (kp - km) *
        (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), u a * shapeOperatorEntry S.Phi x a b * u b) +
      km * kp *
        vecNormSq (fun a => ∑ b : Fin (m + 2), tangentialProjectorEntry S.Phi x a b * u b) := by
  have hreg : 0 < vecNormSq (sphereGradientVec S.Phi x) := S.hRegular x hx1 hx0
  let P := tangentialProjectorEntry S.Phi x
  let A := shapeOperatorEntry S.Phi x
  obtain ⟨hPsym, _, _, hPidem, _⟩ :
      (∀ i j : Fin (m + 2), P i j = P j i) ∧
      (∀ i : Fin (m + 2), ∑ j : Fin (m + 2), P i j * x j = 0) ∧
      (∀ i : Fin (m + 2), ∑ j : Fin (m + 2), P i j * sphereUnitNormalVec S.Phi x j = 0) ∧
      (∀ i j : Fin (m + 2), ∑ k : Fin (m + 2), P i k * P k j = P i j) ∧
      (∑ i : Fin (m + 2), P i i) = (m : ℝ) :=
    tangentialProjector_basic_props S.Phi hx1 hreg
  obtain ⟨hAsym, hPA, _, _⟩ :
      (∀ i j : Fin (m + 2), A i j = A j i) ∧
      (∀ i j : Fin (m + 2), ∑ k : Fin (m + 2), P i k * A k j = A i j) ∧
      (∀ i j : Fin (m + 2), ∑ k : Fin (m + 2), A i k * P k j = A i j) ∧
      (∑ i : Fin (m + 2), A i i) = 0 :=
    shapeOperator_basic_props S hx1 hx0
  let c : ℝ := (kp - km) / 2
  let R : ℝ := (kp + km) / 2
  have hR_nn : 0 ≤ R := by dsimp [R]; linarith
  let M : Fin (m + 2) → Fin (m + 2) → ℝ := fun a b => A a b - c * P a b
  have hMsym : ∀ a b : Fin (m + 2), M a b = M b a := by
    intro a b; dsimp [M]; rw [hAsym a b, hPsym a b]
  have hPM : ∀ a b : Fin (m + 2), (∑ k : Fin (m + 2), P a k * M k b) = M a b := by
    intro a b
    dsimp [M]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ k : Fin (m + 2), P a k * A k b) = A a b := hPA a b
    have h2 : (∑ k : Fin (m + 2), P a k * (c * P k b)) = c * P a b := by
      have hp : ∀ k : Fin (m + 2), P a k * (c * P k b) = c * (P a k * P k b) := fun _ => by ring
      rw [Finset.sum_congr rfl (fun k _ => hp k), ← Finset.mul_sum, hPidem a b]
    rw [h1, h2]
  -- Helper identity: ‖P w‖² = ∑ a, ∑ b, w a * P a b * w b (by Pᵀ = P and P² = P).
  have hPu_quad :
      ∀ w : Fin (m + 2) → ℝ,
        vecNormSq (fun a => ∑ b : Fin (m + 2), P a b * w b) =
          ∑ a : Fin (m + 2), ∑ b : Fin (m + 2), w a * P a b * w b := by
    intro w
    unfold vecNormSq
    have hsq :
        ∀ a : Fin (m + 2),
          (∑ b : Fin (m + 2), P a b * w b) ^ 2 =
            ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), (P i a * P a j) * (w i * w j) := by
      intro a
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hPsym a i]; ring
    simp_rw [hsq]
    have hswap :
        (∑ a : Fin (m + 2), ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          (P i a * P a j) * (w i * w j)) =
        ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          (∑ a : Fin (m + 2), P i a * P a j) * (w i * w j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => by rw [← Finset.sum_mul])
    rw [hswap]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hPidem i j]; ring
  -- Two-sided bound -R * ‖P w‖² ≤ ⟨w, M w⟩ ≤ R * ‖P w‖²:
  have hM_bounds :
      ∀ w : Fin (m + 2) → ℝ,
        -R * vecNormSq (fun a => ∑ b : Fin (m + 2), P a b * w b) ≤
          (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), w a * M a b * w b) ∧
        (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), w a * M a b * w b) ≤
          R * vecNormSq (fun a => ∑ b : Fin (m + 2), P a b * w b) := by
    intro w
    have hsplit :
        (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), w a * M a b * w b) =
          (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), w a * A a b * w b) -
            c * vecNormSq (fun a => ∑ b : Fin (m + 2), P a b * w b) := by
      rw [hPu_quad w, Finset.mul_sum]
      have hrow :
          ∀ a : Fin (m + 2),
            (∑ b : Fin (m + 2), w a * M a b * w b) =
              (∑ b : Fin (m + 2), w a * A a b * w b) -
                c * (∑ b : Fin (m + 2), w a * P a b * w b) := by
        intro a
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun b _ => by dsimp [M]; ring)
      simp_rw [hrow, Finset.sum_sub_distrib]
    rw [hsplit]
    have hl := hLow w
    have hh := hHigh w
    change -km * vecNormSq (fun a => ∑ b, P a b * w b) ≤ ∑ a, ∑ b, w a * A a b * w b at hl
    change (∑ a, ∑ b, w a * A a b * w b) ≤ kp * vecNormSq (fun a => ∑ b, P a b * w b) at hh
    dsimp [c, R]
    constructor <;> linarith
  -- Bilinear polarization: 2 * ⟨u, M v⟩ ≤ R * (‖P u‖² + ‖P v‖²) for all v.
  have hPolar :
      ∀ v : Fin (m + 2) → ℝ,
        2 * (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), u a * M a b * v b) ≤
          R * (vecNormSq (fun a => ∑ b : Fin (m + 2), P a b * u b) +
               vecNormSq (fun a => ∑ b : Fin (m + 2), P a b * v b)) := by
    intro v
    have hplus := (hM_bounds (fun a => u a + v a)).2
    have hminus := (hM_bounds (fun a => u a - v a)).1
    have hdiff_M :
        (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), (u a + v a) * M a b * (u b + v b)) -
          (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), (u a - v a) * M a b * (u b - v b)) =
        4 * (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), u a * M a b * v b) := by
      have hsym_uv :
          (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), v a * M a b * u b) =
            ∑ a : Fin (m + 2), ∑ b : Fin (m + 2), u a * M a b * v b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
        rw [hMsym a b]; ring
      have hpt :
          ∀ a b : Fin (m + 2),
            (u a + v a) * M a b * (u b + v b) - (u a - v a) * M a b * (u b - v b) =
              2 * (u a * M a b * v b) + 2 * (v a * M a b * u b) := fun _ _ => by ring
      simp_rw [← Finset.sum_sub_distrib, hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsym_uv]; ring
    have hsum_P :
        vecNormSq (fun a => ∑ b : Fin (m + 2), P a b * (u b + v b)) +
          vecNormSq (fun a => ∑ b : Fin (m + 2), P a b * (u b - v b)) =
        2 * (vecNormSq (fun a => ∑ b : Fin (m + 2), P a b * u b) +
             vecNormSq (fun a => ∑ b : Fin (m + 2), P a b * v b)) := by
      unfold vecNormSq
      simp_rw [← Finset.sum_add_distrib]
      have hrow :
          ∀ a : Fin (m + 2),
            (∑ b : Fin (m + 2), P a b * (u b + v b)) ^ 2 +
              (∑ b : Fin (m + 2), P a b * (u b - v b)) ^ 2 =
            2 * ((∑ b : Fin (m + 2), P a b * u b) ^ 2 +
                 (∑ b : Fin (m + 2), P a b * v b) ^ 2) := by
        intro a
        have h1 : (∑ b : Fin (m + 2), P a b * (u b + v b)) =
            (∑ b : Fin (m + 2), P a b * u b) + (∑ b : Fin (m + 2), P a b * v b) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
        have h2 : (∑ b : Fin (m + 2), P a b * (u b - v b)) =
            (∑ b : Fin (m + 2), P a b * u b) - (∑ b : Fin (m + 2), P a b * v b) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [h1, h2]; ring
      simp_rw [hrow, ← Finset.mul_sum]
    nlinarith
  -- Deduce ‖M u‖² ≤ R² * ‖P u‖²:
  let Mu : Fin (m + 2) → ℝ := fun a => ∑ b : Fin (m + 2), M a b * u b
  have hP_Mu : ∀ a : Fin (m + 2), (∑ k : Fin (m + 2), P a k * Mu k) = Mu a := by
    intro a
    dsimp [Mu]
    have h1 :
        (∑ k : Fin (m + 2), P a k * ∑ b : Fin (m + 2), M k b * u b) =
          ∑ b : Fin (m + 2), (∑ k : Fin (m + 2), P a k * M k b) * u b := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [h1]
    refine Finset.sum_congr rfl (fun b _ => by rw [hPM a b])
  have hMu_bilinear :
      ∀ s : ℝ,
        (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), u a * M a b * (s * Mu b)) =
          s * vecNormSq Mu := by
    intro s
    unfold vecNormSq
    have hrow :
        ∀ b : Fin (m + 2),
          (∑ a : Fin (m + 2), u a * M a b * (s * Mu b)) = s * (Mu b) ^ 2 := by
      intro b
      have hpt : ∀ a : Fin (m + 2), u a * M a b * (s * Mu b) = (M b a * u a) * (s * Mu b) :=
        fun a => by rw [hMsym a b]; ring
      simp_rw [hpt, ← Finset.sum_mul]
      change Mu b * (s * Mu b) = s * (Mu b) ^ 2
      ring
    rw [Finset.sum_comm]
    simp_rw [hrow, ← Finset.mul_sum]
  have hMu_le :
      vecNormSq Mu ≤ R ^ 2 * vecNormSq (fun a => ∑ b : Fin (m + 2), P a b * u b) := by
    rcases eq_or_lt_of_le hR_nn with hR0 | hR_pos
    · have hp := hPolar Mu
      rw [← hR0, zero_mul] at hp
      have h1 := hMu_bilinear 1
      simp only [one_mul] at h1
      rw [h1] at hp
      have hnn : 0 ≤ vecNormSq Mu := vecNormSq_nonneg Mu
      rw [← hR0]; nlinarith
    · have hp := hPolar (fun b => (1 / R) * Mu b)
      rw [hMu_bilinear (1 / R)] at hp
      have hP_scaled :
          vecNormSq (fun a => ∑ b : Fin (m + 2), P a b * ((1 / R) * Mu b)) =
            (1 / R) ^ 2 * vecNormSq Mu := by
        have hrow : ∀ a : Fin (m + 2),
            (∑ b : Fin (m + 2), P a b * ((1 / R) * Mu b)) = (1 / R) * Mu a := by
          intro a
          have hpt : ∀ b : Fin (m + 2), P a b * ((1 / R) * Mu b) = (1 / R) * (P a b * Mu b) :=
            fun _ => by ring
          simp_rw [hpt, ← Finset.mul_sum, hP_Mu a]
        unfold vecNormSq
        simp_rw [hrow, mul_pow, ← Finset.mul_sum]
      rw [hP_scaled] at hp
      have hR_ne : R ≠ 0 := ne_of_gt hR_pos
      have hmul := mul_le_mul_of_nonneg_left hp (le_of_lt hR_pos)
      have hlhs : R * (2 * ((1 / R) * vecNormSq Mu)) = 2 * vecNormSq Mu := by
        field_simp [hR_ne]
      have hrhs :
          R * (R * (vecNormSq (fun a => ∑ b : Fin (m + 2), P a b * u b) +
            (1 / R) ^ 2 * vecNormSq Mu)) =
          R ^ 2 * vecNormSq (fun a => ∑ b : Fin (m + 2), P a b * u b) + vecNormSq Mu := by
        field_simp [hR_ne]
      linarith
  -- Expand ‖M u‖² = ‖A u‖² - 2 c ⟨u, A u⟩ + c² ‖P u‖²:
  have hAu_dot_Pu :
      (∑ a : Fin (m + 2),
        (∑ b : Fin (m + 2), A a b * u b) * (∑ k : Fin (m + 2), P a k * u k)) =
      ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), u i * A i j * u j := by
    have hpt :
        ∀ a : Fin (m + 2),
          (∑ b : Fin (m + 2), A a b * u b) * (∑ k : Fin (m + 2), P a k * u k) =
            ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), (P i a * A a j) * (u i * u j) := by
      intro a
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => by rw [hPsym a i]; ring)
    simp_rw [hpt]
    rw [Finset.sum_comm]
    have hswap :
        (∑ i : Fin (m + 2), ∑ a : Fin (m + 2), ∑ j : Fin (m + 2),
          (P i a * A a j) * (u i * u j)) =
        ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          (∑ a : Fin (m + 2), P i a * A a j) * (u i * u j) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => by rw [← Finset.sum_mul])
    rw [hswap]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hPA i j]; ring
  have hMu_expand :
      vecNormSq Mu =
        vecNormSq (fun a => ∑ b : Fin (m + 2), A a b * u b) -
          2 * c * (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), u i * A i j * u j) +
          c ^ 2 * vecNormSq (fun a => ∑ b : Fin (m + 2), P a b * u b) := by
    unfold vecNormSq
    have hpt :
        ∀ a : Fin (m + 2),
          (Mu a) ^ 2 =
            (∑ b : Fin (m + 2), A a b * u b) ^ 2 -
              2 * c * ((∑ b : Fin (m + 2), A a b * u b) * (∑ b : Fin (m + 2), P a b * u b)) +
              c ^ 2 * (∑ b : Fin (m + 2), P a b * u b) ^ 2 := by
      intro a
      have hm : Mu a = (∑ b : Fin (m + 2), A a b * u b) - c * (∑ b : Fin (m + 2), P a b * u b) := by
        dsimp [Mu, M]
        simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      rw [hm]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hAu_dot_Pu]
  rw [hMu_expand] at hMu_le
  have h2c : 2 * c * (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), u i * A i j * u j) =
      (kp - km) * (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), u i * A i j * u j) := by
    dsimp [c]; ring
  have hRc : (R ^ 2 - c ^ 2) * vecNormSq (fun a => ∑ b : Fin (m + 2), P a b * u b) =
      km * kp * vecNormSq (fun a => ∑ b : Fin (m + 2), P a b * u b) := by
    dsimp [R, c]; ring
  have hgoal :
      vecNormSq (fun a => ∑ b : Fin (m + 2), A a b * u b) ≤
        (kp - km) * (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), u i * A i j * u j) +
          km * kp * vecNormSq (fun a => ∑ b : Fin (m + 2), P a b * u b) := by
    linarith
  exact hgoal

/-- **Sharp Asymmetric Frobenius & Shifted Weingarten Bounds on `EmbeddedMinimalSphereHypersurface m`**:
Under `-km * ‖P_x w‖² ≤ ⟨w, A_x w⟩ ≤ kp * ‖P_x w‖²` (`km ≥ 0, kp ≥ 0`) at `x ∈ S.carrier`:
1. `shapeOperatorFrobSq S.Phi x ≤ (m : ℝ) * km * kp`,
2. for every `b ∈ ℝ` and `u : Fin (m + 2) → ℝ`,
   `‖A_x u‖² - 2 * b * ⟨u, A_x u⟩ ≤ max (km² + 2 * b * km) (kp² - 2 * b * kp) * ‖P_x u‖²`. -/
theorem asymmetric_shapeOperator_frob_and_quadratic_bounds {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    {x : Fin (m + 2) → ℝ} (hx1 : vecNormSq x = 1) (hx0 : S.Phi.val x = 0)
    {km kp : ℝ} (hkm : 0 ≤ km) (hkp : 0 ≤ kp)
    (hLow : ∀ w : Fin (m + 2) → ℝ,
      -km * vecNormSq (fun a => ∑ b : Fin (m + 2), tangentialProjectorEntry S.Phi x a b * w b) ≤
        ∑ a : Fin (m + 2), ∑ b : Fin (m + 2), w a * shapeOperatorEntry S.Phi x a b * w b)
    (hHigh : ∀ w : Fin (m + 2) → ℝ,
      (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), w a * shapeOperatorEntry S.Phi x a b * w b) ≤
        kp * vecNormSq (fun a => ∑ b : Fin (m + 2), tangentialProjectorEntry S.Phi x a b * w b)) :
    shapeOperatorFrobSq S.Phi x ≤ (m : ℝ) * km * kp ∧
    ∀ (b : ℝ) (u : Fin (m + 2) → ℝ),
      vecNormSq (fun a => ∑ c : Fin (m + 2), shapeOperatorEntry S.Phi x a c * u c) -
        2 * b * (∑ a : Fin (m + 2), ∑ c : Fin (m + 2), u a * shapeOperatorEntry S.Phi x a c * u c) ≤
      max (km ^ 2 + 2 * b * km) (kp ^ 2 - 2 * b * kp) *
        vecNormSq (fun a => ∑ c : Fin (m + 2), tangentialProjectorEntry S.Phi x a c * u c) := by
  have hreg : 0 < vecNormSq (sphereGradientVec S.Phi x) := S.hRegular x hx1 hx0
  have hP := tangentialProjector_basic_props S.Phi hx1 hreg
  have hA := shapeOperator_basic_props S hx1 hx0
  refine ⟨?_, ?_⟩
  · -- Sum polarization inequality over standard basis vectors u = stdBasisVec i:
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (m + 2)))) (fun i _ =>
      asymmetric_shapeOperator_normSq_polarization S hx1 hx0 hkm hkp hLow hHigh (stdBasisVec i))
    have hlhs :
        (∑ i : Fin (m + 2),
          vecNormSq (fun a => ∑ b : Fin (m + 2), shapeOperatorEntry S.Phi x a b * stdBasisVec i b)) =
        shapeOperatorFrobSq S.Phi x := by
      unfold vecNormSq shapeOperatorFrobSq
      simp_rw [sum_stdBasisVec_mul]
      rw [Finset.sum_comm]
    have htrA :
        (∑ i : Fin (m + 2), ∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
          stdBasisVec i a * shapeOperatorEntry S.Phi x a b * stdBasisVec i b) = 0 := by
      have hpt :
          ∀ i : Fin (m + 2),
            (∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
              stdBasisVec i a * shapeOperatorEntry S.Phi x a b * stdBasisVec i b) =
            shapeOperatorEntry S.Phi x i i := by
        intro i
        have h1 : ∀ a : Fin (m + 2),
            (∑ b : Fin (m + 2),
              stdBasisVec i a * shapeOperatorEntry S.Phi x a b * stdBasisVec i b) =
            (shapeOperatorEntry S.Phi x a i) * stdBasisVec i a := by
          intro a
          rw [sum_stdBasisVec_mul]; ring
        simp_rw [h1, sum_stdBasisVec_mul]
      rw [Finset.sum_congr rfl (fun i _ => hpt i)]
      exact hA.2.2.2
    have htrP :
        (∑ i : Fin (m + 2),
          vecNormSq (fun a =>
            ∑ b : Fin (m + 2), tangentialProjectorEntry S.Phi x a b * stdBasisVec i b)) =
        (m : ℝ) := by
      unfold vecNormSq
      simp_rw [sum_stdBasisVec_mul]
      rw [Finset.sum_comm]
      have hdiag :
          ∀ a : Fin (m + 2),
            (∑ i : Fin (m + 2), (tangentialProjectorEntry S.Phi x a i) ^ 2) =
              tangentialProjectorEntry S.Phi x a a := by
        intro a
        have hp : ∀ i : Fin (m + 2),
            (tangentialProjectorEntry S.Phi x a i) ^ 2 =
              tangentialProjectorEntry S.Phi x a i * tangentialProjectorEntry S.Phi x i a :=
          fun i => by rw [hP.1 i a]; ring
        rw [Finset.sum_congr rfl (fun i _ => hp i)]
        exact hP.2.2.2.1 a a
      rw [Finset.sum_congr rfl (fun a _ => hdiag a)]
      exact hP.2.2.2.2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hlhs, htrA, htrP] at hsum
    linarith
  · intro b u
    have hpol := asymmetric_shapeOperator_normSq_polarization S hx1 hx0 hkm hkp hLow hHigh u
    set Q := ∑ a : Fin (m + 2), ∑ c : Fin (m + 2), u a * shapeOperatorEntry S.Phi x a c * u c
    set N := vecNormSq (fun a => ∑ c : Fin (m + 2), tangentialProjectorEntry S.Phi x a c * u c)
    have hLow_u : -km * N ≤ Q := hLow u
    have hHigh_u : Q ≤ kp * N := hHigh u
    have haff :
        vecNormSq (fun a => ∑ c : Fin (m + 2), shapeOperatorEntry S.Phi x a c * u c) - 2 * b * Q ≤
          (kp - km - 2 * b) * Q + km * kp * N := by linarith
    by_cases hsign : 0 ≤ kp - km - 2 * b
    · have h1 : (kp - km - 2 * b) * Q ≤ (kp - km - 2 * b) * (kp * N) :=
        mul_le_mul_of_nonneg_left hHigh_u hsign
      have h2 : (kp - km - 2 * b) * (kp * N) + km * kp * N = (kp ^ 2 - 2 * b * kp) * N := by ring
      have hmax : kp ^ 2 - 2 * b * kp ≤ max (km ^ 2 + 2 * b * km) (kp ^ 2 - 2 * b * kp) :=
        le_max_right _ _
      have hN : 0 ≤ N := vecNormSq_nonneg _
      have h3 : (kp ^ 2 - 2 * b * kp) * N ≤
          max (km ^ 2 + 2 * b * km) (kp ^ 2 - 2 * b * kp) * N :=
        mul_le_mul_of_nonneg_right hmax hN
      linarith
    · have hsign' : kp - km - 2 * b < 0 := lt_of_not_ge hsign
      have h1 : (kp - km - 2 * b) * Q ≤ (kp - km - 2 * b) * (-km * N) :=
        mul_le_mul_of_nonpos_left hLow_u (le_of_lt hsign')
      have h2 : (kp - km - 2 * b) * (-km * N) + km * kp * N = (km ^ 2 + 2 * b * km) * N := by ring
      have hmax : km ^ 2 + 2 * b * km ≤ max (km ^ 2 + 2 * b * km) (kp ^ 2 - 2 * b * kp) :=
        le_max_left _ _
      have hN : 0 ≤ N := vecNormSq_nonneg _
      have h3 : (km ^ 2 + 2 * b * km) * N ≤
          max (km ^ 2 + 2 * b * km) (kp ^ 2 - 2 * b * kp) * N :=
        mul_le_mul_of_nonneg_right hmax hN
      linarith

/-! ## Part B: `C³` Ambient Calculus, Clairaut Symmetry, and Pointwise Gauss-Weingarten-Codazzi-Bochner Identities -/

/-- Ambient `C³` real-valued function on `ℝ^n`, extending `TwiceDiffAmbientFunction n` with
continuous totally-symmetric third partial derivatives `third x i j k = ∂_k (hess x i j)`. -/
structure ThriceDiffAmbientFunction (n : ℕ) extends TwiceDiffAmbientFunction n where
  third : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ
  third_continuous : Continuous third
  third_symm_last : ∀ (x : Fin n → ℝ) (i j k : Fin n), third x i j k = third x i k j
  hasDerivAt_hess : ∀ (x v : Fin n → ℝ) (i j : Fin n),
    HasDerivAt (fun t : ℝ => hess (fun k => x k + t * v k) i j)
      (∑ k : Fin n, third x i j k * v k) 0

/-- Predicate asserting that `F : (Fin n → ℝ) → ℝ` has continuous directional derivatives `gF`
on an open set `U ⊆ ℝ^n`. -/
structure HasContPartialsOn {n : ℕ} (U : Set (Fin n → ℝ))
    (F : (Fin n → ℝ) → ℝ) (gF : (Fin n → ℝ) → Fin n → ℝ) : Prop where
  grad_contOn : ∀ i : Fin n, ContinuousOn (fun y => gF y i) U
  hasDerivAt_line : ∀ y ∈ U, ∀ u : Fin n → ℝ,
    HasDerivAt (fun t : ℝ => F (fun k => y k + t * u k)) (∑ k : Fin n, gF y k * u k) 0

namespace HasContPartialsOn

lemma const {n : ℕ} (U : Set (Fin n → ℝ)) (c : ℝ) :
    HasContPartialsOn U (fun _ => c) (fun _ _ => 0) where
  grad_contOn := fun _ => continuousOn_const
  hasDerivAt_line := fun _ _ _ => by
    simpa using hasDerivAt_const (0 : ℝ) c

lemma coord {n : ℕ} (U : Set (Fin n → ℝ)) (i : Fin n) :
    HasContPartialsOn U (fun y => y i) (fun _ k => if k = i then 1 else 0) where
  grad_contOn := fun _ => continuousOn_const
  hasDerivAt_line := fun y _ u => by
    have hsum : (∑ k : Fin n, (if k = i then (1 : ℝ) else 0) * u k) = u i := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hoff : ∑ k ∈ Finset.univ.erase i, (if k = i then (1 : ℝ) else 0) * u k = 0 :=
        Finset.sum_eq_zero (fun k hk => by simp [Finset.ne_of_mem_erase hk])
      rw [hoff, add_zero]; simp
    rw [hsum]
    exact ((hasDerivAt_const (0 : ℝ) (y i)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (u i))).congr_deriv (by ring)

lemma add {n : ℕ} {U : Set (Fin n → ℝ)} {F G : (Fin n → ℝ) → ℝ}
    {gF gG : (Fin n → ℝ) → Fin n → ℝ}
    (hF : HasContPartialsOn U F gF) (hG : HasContPartialsOn U G gG) :
    HasContPartialsOn U (fun y => F y + G y) (fun y k => gF y k + gG y k) where
  grad_contOn := fun i => (hF.grad_contOn i).add (hG.grad_contOn i)
  hasDerivAt_line := fun y hy u => by
    refine ((hF.hasDerivAt_line y hy u).add (hG.hasDerivAt_line y hy u)).congr_deriv ?_
    simp_rw [add_mul, Finset.sum_add_distrib]

lemma sub {n : ℕ} {U : Set (Fin n → ℝ)} {F G : (Fin n → ℝ) → ℝ}
    {gF gG : (Fin n → ℝ) → Fin n → ℝ}
    (hF : HasContPartialsOn U F gF) (hG : HasContPartialsOn U G gG) :
    HasContPartialsOn U (fun y => F y - G y) (fun y k => gF y k - gG y k) where
  grad_contOn := fun i => (hF.grad_contOn i).sub (hG.grad_contOn i)
  hasDerivAt_line := fun y hy u => by
    refine ((hF.hasDerivAt_line y hy u).sub (hG.hasDerivAt_line y hy u)).congr_deriv ?_
    simp_rw [sub_mul, Finset.sum_sub_distrib]

lemma neg {n : ℕ} {U : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {gF : (Fin n → ℝ) → Fin n → ℝ} (hF : HasContPartialsOn U F gF) :
    HasContPartialsOn U (fun y => -F y) (fun y k => -gF y k) where
  grad_contOn := fun i => (hF.grad_contOn i).neg
  hasDerivAt_line := fun y hy u => by
    refine (hF.hasDerivAt_line y hy u).neg.congr_deriv ?_
    simp_rw [neg_mul, Finset.sum_neg_distrib]

lemma mul {n : ℕ} {U : Set (Fin n → ℝ)} {F G : (Fin n → ℝ) → ℝ}
    {gF gG : (Fin n → ℝ) → Fin n → ℝ}
    (hFc : ContinuousOn F U) (hGc : ContinuousOn G U)
    (hF : HasContPartialsOn U F gF) (hG : HasContPartialsOn U G gG) :
    HasContPartialsOn U (fun y => F y * G y)
      (fun y k => gF y k * G y + F y * gG y k) where
  grad_contOn := fun i => ((hF.grad_contOn i).mul hGc).add (hFc.mul (hG.grad_contOn i))
  hasDerivAt_line := fun y hy u => by
    have h0F : F (fun k => y k + (0 : ℝ) * u k) = F y := by congr 1; funext k; simp
    have h0G : G (fun k => y k + (0 : ℝ) * u k) = G y := by congr 1; funext k; simp
    refine ((hF.hasDerivAt_line y hy u).mul (hG.hasDerivAt_line y hy u)).congr_deriv ?_
    rw [h0F, h0G]
    simp_rw [add_mul, Finset.sum_add_distrib]
    have h1 : (∑ k : Fin n, gF y k * u k) * G y = ∑ k : Fin n, gF y k * G y * u k := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => by ring)
    have h2 : F y * (∑ k : Fin n, gG y k * u k) = ∑ k : Fin n, F y * gG y k * u k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
    rw [h1, h2]

lemma finsetSum {n : ℕ} {ι : Type*} {U : Set (Fin n → ℝ)} (s : Finset ι)
    {F : ι → (Fin n → ℝ) → ℝ} {gF : ι → (Fin n → ℝ) → Fin n → ℝ}
    (hF : ∀ a ∈ s, HasContPartialsOn U (F a) (gF a)) :
    HasContPartialsOn U (fun y => ∑ a ∈ s, F a y) (fun y k => ∑ a ∈ s, gF a y k) where
  grad_contOn := fun k => continuousOn_finsetSum s (fun a ha => (hF a ha).grad_contOn k)
  hasDerivAt_line := fun y hy u => by
    have hd := HasDerivAt.sum (u := s) (fun a ha => (hF a ha).hasDerivAt_line y hy u)
    have hfn : (∑ a ∈ s, fun t : ℝ => F a (fun k => y k + t * u k)) =
        (fun t : ℝ => ∑ a ∈ s, F a (fun k => y k + t * u k)) := by
      funext t; simp
    rw [hfn] at hd
    refine hd.congr_deriv ?_
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm

lemma sqrt {n : ℕ} {U : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {gF : (Fin n → ℝ) → Fin n → ℝ}
    (hFc : ContinuousOn F U) (hpos : ∀ y ∈ U, 0 < F y)
    (hF : HasContPartialsOn U F gF) :
    HasContPartialsOn U (fun y => Real.sqrt (F y))
      (fun y k => gF y k / (2 * Real.sqrt (F y))) where
  grad_contOn := fun i =>
    (hF.grad_contOn i).div (continuousOn_const.mul hFc.sqrt)
      (fun y hy => ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr (hpos y hy))))
  hasDerivAt_line := fun y hy u => by
    have h0F : F (fun k => y k + (0 : ℝ) * u k) = F y := by congr 1; funext k; simp
    have hne : F (fun k => y k + (0 : ℝ) * u k) ≠ 0 := by
      rw [h0F]; exact ne_of_gt (hpos y hy)
    refine ((hF.hasDerivAt_line y hy u).sqrt hne).congr_deriv ?_
    rw [h0F]
    simp_rw [div_eq_mul_inv]
    have hpt : ∀ k : Fin n, gF y k * (2 * Real.sqrt (F y))⁻¹ * u k =
        (gF y k * u k) * (2 * Real.sqrt (F y))⁻¹ := fun _ => by ring
    simp_rw [hpt, ← Finset.sum_mul]

lemma div {n : ℕ} {U : Set (Fin n → ℝ)} {F G : (Fin n → ℝ) → ℝ}
    {gF gG : (Fin n → ℝ) → Fin n → ℝ}
    (hFc : ContinuousOn F U) (hGc : ContinuousOn G U) (hne : ∀ y ∈ U, G y ≠ 0)
    (hF : HasContPartialsOn U F gF) (hG : HasContPartialsOn U G gG) :
    HasContPartialsOn U (fun y => F y / G y)
      (fun y k => (gF y k * G y - F y * gG y k) / (G y) ^ 2) where
  grad_contOn := fun i =>
    (((hF.grad_contOn i).mul hGc).sub (hFc.mul (hG.grad_contOn i))).div
      (hGc.pow 2) (fun y hy => pow_ne_zero 2 (hne y hy))
  hasDerivAt_line := fun y hy u => by
    have h0F : F (fun k => y k + (0 : ℝ) * u k) = F y := by congr 1; funext k; simp
    have h0G : G (fun k => y k + (0 : ℝ) * u k) = G y := by congr 1; funext k; simp
    have hne0 : G (fun k => y k + (0 : ℝ) * u k) ≠ 0 := by rw [h0G]; exact hne y hy
    refine ((hF.hasDerivAt_line y hy u).div (hG.hasDerivAt_line y hy u) hne0).congr_deriv ?_
    rw [h0F, h0G]
    simp_rw [div_eq_mul_inv, sub_mul, Finset.sum_sub_distrib]
    have h1 : (∑ k : Fin n, gF y k * u k) * G y * ((G y) ^ 2)⁻¹ =
        ∑ k : Fin n, gF y k * G y * ((G y) ^ 2)⁻¹ * u k := by
      rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => by ring)
    have h2 : F y * (∑ k : Fin n, gG y k * u k) * ((G y) ^ 2)⁻¹ =
        ∑ k : Fin n, F y * gG y k * ((G y) ^ 2)⁻¹ * u k := by
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => by ring)
    rw [h1, h2]

/-- Specializing `hasDerivAt_line` to a shifted parameter `t₀` along a single coordinate `i`. -/
lemma hasDerivAt_coord_shift {n : ℕ} {U : Set (Fin n → ℝ)}
    {F : (Fin n → ℝ) → ℝ} {gF : (Fin n → ℝ) → Fin n → ℝ}
    (hF : HasContPartialsOn U F gF) {y : Fin n → ℝ} (i : Fin n) (s : ℝ)
    (hy : (fun k => y k + s * stdBasisVec i k) ∈ U) :
    HasDerivAt (fun t : ℝ => F (fun k => y k + t * stdBasisVec i k))
      (gF (fun k => y k + s * stdBasisVec i k) i) s := by
  let y' : Fin n → ℝ := fun k => y k + s * stdBasisVec i k
  have h0 := hF.hasDerivAt_line y' hy (stdBasisVec i)
  rw [sum_stdBasisVec_mul] at h0
  have hshift : HasDerivAt (fun t : ℝ => t - s) 1 s :=
    ((hasDerivAt_id' s).sub_const s).congr_deriv (by ring)
  have h0' :
      HasDerivAt (fun t : ℝ => F (fun k => y' k + t * stdBasisVec i k)) (gF y' i) (s - s) := by
    simpa [sub_self] using h0
  have hcomp :=
    (HasDerivAt.comp (h := fun t : ℝ => t - s) s h0' hshift).congr_deriv (mul_one (gF y' i))
  have hfn :
      ((fun t : ℝ => F (fun k => y' k + t * stdBasisVec i k)) ∘ fun t : ℝ => t - s) =
        (fun t : ℝ => F (fun k => y k + t * stdBasisVec i k)) := by
    funext t
    dsimp [y']
    congr 1
    funext k
    ring
  rwa [hfn] at hcomp

end HasContPartialsOn

lemma twiceDiff_val_hasContPartialsOn {n : ℕ} (Phi : TwiceDiffAmbientFunction n)
    (U : Set (Fin n → ℝ)) :
    HasContPartialsOn U Phi.val Phi.grad where
  grad_contOn := fun i => ((continuous_apply i).comp Phi.grad_continuous).continuousOn
  hasDerivAt_line := fun y _ u => Phi.hasDerivAt_val y u

lemma twiceDiff_grad_hasContPartialsOn {n : ℕ} (Phi : TwiceDiffAmbientFunction n)
    (U : Set (Fin n → ℝ)) (a : Fin n) :
    HasContPartialsOn U (fun y => Phi.grad y a) (fun y b => Phi.hess y a b) where
  grad_contOn := fun b =>
    ((continuous_apply b).comp ((continuous_apply a).comp Phi.hess_continuous)).continuousOn
  hasDerivAt_line := fun y _ u => Phi.hasDerivAt_grad y u a

lemma thriceDiff_hess_hasContPartialsOn {n : ℕ} (Phi3 : ThriceDiffAmbientFunction n)
    (U : Set (Fin n → ℝ)) (a b : Fin n) :
    HasContPartialsOn U (fun y => Phi3.hess y a b) (fun y c => Phi3.third y a b c) where
  grad_contOn := fun c =>
    ((continuous_apply c).comp
      ((continuous_apply b).comp ((continuous_apply a).comp Phi3.third_continuous))).continuousOn
  hasDerivAt_line := fun y _ u => Phi3.hasDerivAt_hess y u a b

/-- **Clairaut's Mixed-Partial Symmetry Theorem on an Open Box**:
If `F` has first partials `J` on `U` and each `J · d` has continuous partials `K · d ·` on `U`,
where `U` contains the closed `ℓ^∞`-ball `{y | ∀ k, |y k - x k| ≤ r}` (`r > 0`), then
`K x d b = K x b d` for all `d, b : Fin n`. -/
theorem clairaut_second_partial_symm {n : ℕ} {U : Set (Fin n → ℝ)}
    {F : (Fin n → ℝ) → ℝ}
    {J : (Fin n → ℝ) → Fin n → ℝ}
    {K : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    (hF : HasContPartialsOn U F J)
    (hJ : ∀ d : Fin n, HasContPartialsOn U (fun y => J y d) (fun y b => K y d b))
    {x : Fin n → ℝ} {r : ℝ} (hr : 0 < r)
    (hball : ∀ y : Fin n → ℝ, (∀ k : Fin n, |y k - x k| ≤ r) → y ∈ U)
    (d b : Fin n) :
    K x d b = K x b d := by
  by_cases hdb : d = b
  · subst hdb; rfl
  have hmem_two :
      ∀ {s t : ℝ}, |s| ≤ r / 2 → |t| ≤ r / 2 →
        (fun k => x k + s * stdBasisVec d k + t * stdBasisVec b k) ∈ U := by
    intro s t hs ht
    refine hball _ (fun k => ?_)
    have hdiff :
        (x k + s * stdBasisVec d k + t * stdBasisVec b k) - x k =
          s * stdBasisVec d k + t * stdBasisVec b k := by ring
    rw [hdiff]
    unfold stdBasisVec
    by_cases hkd : k = d
    · subst hkd; simp [hdb]; linarith
    · by_cases hkb : k = b
      · subst hkb; simp [hkd]; linarith
      · simp [hkd, hkb]; linarith
  -- Symmetric second difference Δ₂(h) = h² K(ξ₁(h)) d b = h² K(ξ₂(h)) b d for 0 < h ≤ r / 2:
  have hex_mvt :
      ∀ {h : ℝ}, 0 < h → h ≤ r / 2 →
        ∀ (p q : Fin n), p ≠ q →
          (∀ {s t : ℝ}, |s| ≤ r / 2 → |t| ≤ r / 2 →
            (fun k => x k + s * stdBasisVec p k + t * stdBasisVec q k) ∈ U) →
          ∃ s₁ t₁ : ℝ, s₁ ∈ Set.Ioo 0 h ∧ t₁ ∈ Set.Ioo 0 h ∧
            (F (fun k => x k + h * stdBasisVec p k + h * stdBasisVec q k) -
             F (fun k => x k + h * stdBasisVec p k) -
             F (fun k => x k + h * stdBasisVec q k) + F x) =
            h ^ 2 * K (fun k => x k + s₁ * stdBasisVec p k + t₁ * stdBasisVec q k) p q := by
    intro h hh_pos hh_le p q _ hmem_pq
    let Δ : ℝ → ℝ := fun s =>
      F (fun k => (x k + h * stdBasisVec q k) + s * stdBasisVec p k) -
        F (fun k => x k + s * stdBasisVec p k)
    let Δ' : ℝ → ℝ := fun s =>
      J (fun k => (x k + h * stdBasisVec q k) + s * stdBasisVec p k) p -
        J (fun k => x k + s * stdBasisVec p k) p
    have hΔ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) h, HasDerivAt Δ (Δ' s) s := by
      intro s hs
      have hs_abs : |s| ≤ r / 2 := by
        rw [abs_of_nonneg hs.1]; exact le_trans hs.2 hh_le
      have hh_abs : |h| ≤ r / 2 := by
        rw [abs_of_pos hh_pos]; exact hh_le
      have hm1 : (fun k => (x k + h * stdBasisVec q k) + s * stdBasisVec p k) ∈ U := by
        have heq : (fun k => (x k + h * stdBasisVec q k) + s * stdBasisVec p k) =
            (fun k => x k + s * stdBasisVec p k + h * stdBasisVec q k) := by
          funext k; ring
        rw [heq]; exact hmem_pq hs_abs hh_abs
      have hm2 : (fun k => x k + s * stdBasisVec p k) ∈ U := by
        have heq : (fun k => x k + s * stdBasisVec p k) =
            (fun k => x k + s * stdBasisVec p k + 0 * stdBasisVec q k) := by
          funext k; ring
        rw [heq]; exact hmem_pq hs_abs (by simp; positivity)
      exact (hF.hasDerivAt_coord_shift p s hm1).sub (hF.hasDerivAt_coord_shift p s hm2)
    have hΔ_cont : ContinuousOn Δ (Set.Icc (0 : ℝ) h) :=
      fun s hs => (hΔ_deriv s hs).continuousAt.continuousWithinAt
    obtain ⟨s₁, hs₁, hslope₁⟩ := exists_hasDerivAt_eq_slope Δ Δ' hh_pos hΔ_cont
      (fun s hs => hΔ_deriv s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)
    -- Second 1D MVT on t ↦ J(x + s₁ e_p + t e_q) p over [0, h]:
    let ψ : ℝ → ℝ := fun t =>
      J (fun k => (x k + s₁ * stdBasisVec p k) + t * stdBasisVec q k) p
    let ψ' : ℝ → ℝ := fun t =>
      K (fun k => (x k + s₁ * stdBasisVec p k) + t * stdBasisVec q k) p q
    have hψ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) h, HasDerivAt ψ (ψ' t) t := by
      intro t ht
      have hs₁_abs : |s₁| ≤ r / 2 := by
        rw [abs_of_pos hs₁.1]; exact le_trans (le_of_lt hs₁.2) hh_le
      have ht_abs : |t| ≤ r / 2 := by
        rw [abs_of_nonneg ht.1]; exact le_trans ht.2 hh_le
      exact (hJ p).hasDerivAt_coord_shift q t (hmem_pq hs₁_abs ht_abs)
    have hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) h) :=
      fun t ht => (hψ_deriv t ht).continuousAt.continuousWithinAt
    obtain ⟨t₁, ht₁, hslope₂⟩ := exists_hasDerivAt_eq_slope ψ ψ' hh_pos hψ_cont
      (fun t ht => hψ_deriv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
    refine ⟨s₁, t₁, hs₁, ht₁, ?_⟩
    have hne : h ≠ 0 := ne_of_gt hh_pos
    have hm1 : Δ h - Δ 0 = h * Δ' s₁ := by
      have := (div_eq_iff (sub_ne_zero.mpr (ne_of_gt hh_pos))).mp hslope₁.symm
      linarith
    have hm2 : ψ h - ψ 0 = h * ψ' t₁ := by
      have := (div_eq_iff (sub_ne_zero.mpr (ne_of_gt hh_pos))).mp hslope₂.symm
      linarith
    have hΔ'_eq : Δ' s₁ = ψ h - ψ 0 := by
      dsimp [Δ', ψ]
      congr 2
      · funext k; ring
      · funext k; simp
    have hΔ_diff :
        Δ h - Δ 0 =
          F (fun k => x k + h * stdBasisVec p k + h * stdBasisVec q k) -
          F (fun k => x k + h * stdBasisVec p k) -
          F (fun k => x k + h * stdBasisVec q k) + F x := by
      dsimp [Δ]
      have e1 : (fun k => (x k + h * stdBasisVec q k) + h * stdBasisVec p k) =
          (fun k => x k + h * stdBasisVec p k + h * stdBasisVec q k) := by funext k; ring
      have e2 : (fun k => (x k + h * stdBasisVec q k) + (0 : ℝ) * stdBasisVec p k) =
          (fun k => x k + h * stdBasisVec q k) := by funext k; simp
      have e3 : (fun k => x k + (0 : ℝ) * stdBasisVec p k) = x := by funext k; simp
      rw [e1, e2, e3]; ring
    rw [← hΔ_diff, hm1, hΔ'_eq, hm2]
    dsimp [ψ']; ring
  -- Pass to the limit as h → 0⁺ via ε-δ continuity of K · d b and K · b d at x ∈ U:
  by_contra hne_K
  set gap := |K x d b - K x b d|
  have hgap_pos : 0 < gap := abs_pos.mpr (sub_ne_zero.mpr hne_K)
  have hxU : x ∈ U := hball x (fun k => by simp [le_of_lt hr])
  have hcont1 : ContinuousWithinAt (fun y => K y d b) U x := (hJ d).grad_contOn b x hxU
  have hcont2 : ContinuousWithinAt (fun y => K y b d) U x := (hJ b).grad_contOn d x hxU
  rw [Metric.continuousWithinAt_iff] at hcont1 hcont2
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hcont1 (gap / 3) (by linarith)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hcont2 (gap / 3) (by linarith)
  set h := min (r / 2) (min (δ₁ / 3) (δ₂ / 3))
  have hh_pos : 0 < h := by
    refine lt_min (by positivity) (lt_min ?_ ?_) <;> positivity
  have hh_le_r : h ≤ r / 2 := min_le_left _ _
  have hh_lt_d1 : 2 * h < δ₁ := by
    have : h ≤ δ₁ / 3 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hh_lt_d2 : 2 * h < δ₂ := by
    have : h ≤ δ₂ / 3 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  obtain ⟨s₁, t₁, hs₁, ht₁, heq₁⟩ := hex_mvt hh_pos hh_le_r d b hdb hmem_two
  have hmem_two_swap :
      ∀ {s t : ℝ}, |s| ≤ r / 2 → |t| ≤ r / 2 →
        (fun k => x k + s * stdBasisVec b k + t * stdBasisVec d k) ∈ U := by
    intro s t hs ht
    have heq : (fun k => x k + s * stdBasisVec b k + t * stdBasisVec d k) =
        (fun k => x k + t * stdBasisVec d k + s * stdBasisVec b k) := by funext k; ring
    rw [heq]; exact hmem_two ht hs
  obtain ⟨s₂, t₂, hs₂, ht₂, heq₂⟩ := hex_mvt hh_pos hh_le_r b d (Ne.symm hdb) hmem_two_swap
  have hsym_Δ :
      (F (fun k => x k + h * stdBasisVec d k + h * stdBasisVec b k) -
       F (fun k => x k + h * stdBasisVec d k) -
       F (fun k => x k + h * stdBasisVec b k) + F x) =
      (F (fun k => x k + h * stdBasisVec b k + h * stdBasisVec d k) -
       F (fun k => x k + h * stdBasisVec b k) -
       F (fun k => x k + h * stdBasisVec d k) + F x) := by
    have heq : (fun k => x k + h * stdBasisVec d k + h * stdBasisVec b k) =
        (fun k => x k + h * stdBasisVec b k + h * stdBasisVec d k) := by funext k; ring
    rw [heq]; ring
  rw [heq₁, heq₂] at hsym_Δ
  let y₁ : Fin n → ℝ := fun k => x k + s₁ * stdBasisVec d k + t₁ * stdBasisVec b k
  let y₂ : Fin n → ℝ := fun k => x k + s₂ * stdBasisVec b k + t₂ * stdBasisVec d k
  have hK_eq : K y₁ d b = K y₂ b d :=
    mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hh_pos)) hsym_Δ
  have hy₁U : y₁ ∈ U :=
    hmem_two
      (by rw [abs_of_pos hs₁.1]; exact le_trans (le_of_lt hs₁.2) hh_le_r)
      (by rw [abs_of_pos ht₁.1]; exact le_trans (le_of_lt ht₁.2) hh_le_r)
  have hy₂U : y₂ ∈ U :=
    hmem_two_swap
      (by rw [abs_of_pos hs₂.1]; exact le_trans (le_of_lt hs₂.2) hh_le_r)
      (by rw [abs_of_pos ht₂.1]; exact le_trans (le_of_lt ht₂.2) hh_le_r)
  have hdist₁ : dist y₁ x < δ₁ := by
    rw [dist_pi_lt_iff hδ₁_pos]
    intro k
    rw [Real.dist_eq]
    have hdiff : y₁ k - x k = s₁ * stdBasisVec d k + t₁ * stdBasisVec b k := by dsimp [y₁]; ring
    rw [hdiff]
    unfold stdBasisVec
    by_cases hkd : k = d
    · subst hkd
      simp only [↓reduceIte, hdb, mul_one, mul_zero, add_zero]
      rw [abs_of_pos hs₁.1]; linarith [hs₁.2]
    · by_cases hkb : k = b
      · subst hkb
        simp only [hkd, ↓reduceIte, mul_zero, mul_one, zero_add]
        rw [abs_of_pos ht₁.1]; linarith [ht₁.2]
      · simp [hkd, hkb, hδ₁_pos]
  have hdist₂ : dist y₂ x < δ₂ := by
    rw [dist_pi_lt_iff hδ₂_pos]
    intro k
    rw [Real.dist_eq]
    have hdiff : y₂ k - x k = s₂ * stdBasisVec b k + t₂ * stdBasisVec d k := by dsimp [y₂]; ring
    rw [hdiff]
    unfold stdBasisVec
    by_cases hkb : k = b
    · subst hkb
      simp only [↓reduceIte, Ne.symm hdb, mul_one, mul_zero, add_zero]
      rw [abs_of_pos hs₂.1]; linarith [hs₂.2]
    · by_cases hkd : k = d
      · subst hkd
        simp only [hkb, ↓reduceIte, mul_zero, mul_one, zero_add]
        rw [abs_of_pos ht₂.1]; linarith [ht₂.2]
      · simp [hkb, hkd, hδ₂_pos]
  have hc1 := hδ₁ hy₁U hdist₁
  have hc2 := hδ₂ hy₂U hdist₂
  rw [Real.dist_eq] at hc1 hc2
  have htri : |K x d b - K x b d| ≤ |K y₁ d b - K x d b| + |K y₂ b d - K x b d| := by
    have : K x d b - K x b d = -(K y₁ d b - K x d b) + (K y₂ b d - K x b d) := by linarith
    rw [this]
    exact le_trans (abs_add_le _ _) (by rw [abs_neg])
  dsimp [gap] at hc1 hc2
  linarith

/-- **Coordinate-Step Multivariate Mean Value Theorem on an `ℓ^∞`-Box**:
If `HasContPartialsOn U F gF` and the closed `ℓ^∞`-box `{z | ∀ k, |z k - x k| ≤ r}` (`r ≥ 0`)
lies in `U`, then for any `y` in that box there exist intermediate points `ξ : Fin n → Fin n → ℝ`
in the smaller box `{z | ∀ j, |z j - x j| ≤ |y j - x j|}` (hence in `U`) such that
`F y - F x = ∑ k : Fin n, gF (ξ k) k * (y k - x k)`. -/
theorem exists_coord_mvt_box {n : ℕ} {U : Set (Fin n → ℝ)}
    {F : (Fin n → ℝ) → ℝ} {gF : (Fin n → ℝ) → Fin n → ℝ}
    (hF : HasContPartialsOn U F gF)
    {x y : Fin n → ℝ} {r : ℝ}
    (hball : ∀ z : Fin n → ℝ, (∀ k : Fin n, |z k - x k| ≤ r) → z ∈ U)
    (hy : ∀ k : Fin n, |y k - x k| ≤ r) :
    ∃ ξ : Fin n → Fin n → ℝ,
      (∀ k j : Fin n, |ξ k j - x j| ≤ |y j - x j|) ∧
      (∀ k : Fin n, ξ k ∈ U) ∧
      F y - F x = ∑ k : Fin n, gF (ξ k) k * (y k - x k) := by
  let z : ℕ → Fin n → ℝ := fun m j => if j.1 < m then y j else x j
  have hz0 : z 0 = x := by funext j; simp [z]
  have hzn : z n = y := by funext j; simp [z, j.2]
  have hz_step :
      ∀ k : Fin n,
        z (k.1 + 1) = fun j => z k.1 j + (y k - x k) * stdBasisVec k j := by
    intro k
    funext j
    dsimp [z]
    unfold stdBasisVec
    by_cases hjk : j = k
    · subst hjk
      have h1 : j.1 < j.1 + 1 := Nat.lt_succ_self j.1
      simp [h1]
    · have hval_ne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
      by_cases hlt : j.1 < k.1
      · have hlt2 : j.1 < k.1 + 1 := by omega
        simp [hlt, hlt2, hjk]
      · have hnot2 : ¬ j.1 < k.1 + 1 := by omega
        simp [hlt, hnot2, hjk]
  -- 1D MVT along each coordinate k:
  have hcoord :
      ∀ k : Fin n,
        ∃ ξk : Fin n → ℝ,
          (∀ j : Fin n, |ξk j - x j| ≤ |y j - x j|) ∧
          ξk ∈ U ∧
          F (z (k.1 + 1)) - F (z k.1) = gF ξk k * (y k - x k) := by
    intro k
    set d := y k - x k
    have hseg_box :
        ∀ s : ℝ, |s| ≤ |d| →
          ∀ j : Fin n, |(z k.1 j + s * stdBasisVec k j) - x j| ≤ |y j - x j| := by
      intro s hs j
      dsimp [z]
      unfold stdBasisVec
      by_cases hjk : j = k
      · subst hjk
        simp; simpa [d] using hs
      · by_cases hlt : j.1 < k.1
        · simp [hlt, hjk]
        · simp [hlt, hjk]
    rcases lt_trichotomy d 0 with hd_neg | hd0 | hd_pos
    · -- Case d < 0: MVT on [d, 0]
      let φ : ℝ → ℝ := fun s => F (fun j => z k.1 j + s * stdBasisVec k j)
      let φ' : ℝ → ℝ := fun s => gF (fun j => z k.1 j + s * stdBasisVec k j) k
      have hφ_d : ∀ s ∈ Set.Icc d 0, HasDerivAt φ (φ' s) s := by
        intro s hs
        have hs_abs : |s| ≤ |d| := by
          rw [abs_of_nonpos hs.2, abs_of_neg hd_neg]; linarith [hs.1]
        have hmU : (fun j => z k.1 j + s * stdBasisVec k j) ∈ U :=
          hball _ (fun j => le_trans (hseg_box s hs_abs j) (hy j))
        exact hF.hasDerivAt_coord_shift k s hmU
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hd_neg
        (fun s hs => (hφ_d s hs).continuousAt.continuousWithinAt)
        (fun s hs => hφ_d s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)
      let ξk : Fin n → ℝ := fun j => z k.1 j + c * stdBasisVec k j
      have hc_abs : |c| ≤ |d| := by
        rw [abs_of_neg hc.2, abs_of_neg hd_neg]; linarith [hc.1]
      refine ⟨ξk, hseg_box c hc_abs,
        hball _ (fun j => le_trans (hseg_box c hc_abs j) (hy j)), ?_⟩
      have h0eq : φ 0 = F (z k.1) := by dsimp [φ]; congr 1; funext j; simp
      have hdeq : φ d = F (z (k.1 + 1)) := by rw [hz_step k]
      have hmul := (div_eq_iff (sub_ne_zero.mpr (ne_of_gt hd_neg))).mp hslope.symm
      rw [h0eq, hdeq] at hmul
      dsimp [φ', ξk] at hmul ⊢
      linarith
    · -- Case d = 0: take ξk = z k.1
      let ξk : Fin n → ℝ := fun j => z k.1 j + 0 * stdBasisVec k j
      refine ⟨ξk, hseg_box 0 (by simp),
        hball _ (fun j => le_trans (hseg_box 0 (by simp) j) (hy j)), ?_⟩
      rw [hz_step k]
      have heq : (fun j => z k.1 j + (y k - x k) * stdBasisVec k j) = z k.1 := by
        funext j; change z k.1 j + d * stdBasisVec k j = z k.1 j; rw [hd0]; simp
      rw [heq]
      change F (z k.1) - F (z k.1) = gF ξk k * d
      rw [hd0]; ring
    · -- Case d > 0: MVT on [0, d]
      let φ : ℝ → ℝ := fun s => F (fun j => z k.1 j + s * stdBasisVec k j)
      let φ' : ℝ → ℝ := fun s => gF (fun j => z k.1 j + s * stdBasisVec k j) k
      have hφ_d : ∀ s ∈ Set.Icc 0 d, HasDerivAt φ (φ' s) s := by
        intro s hs
        have hs_abs : |s| ≤ |d| := by
          rw [abs_of_nonneg hs.1, abs_of_pos hd_pos]; exact hs.2
        have hmU : (fun j => z k.1 j + s * stdBasisVec k j) ∈ U :=
          hball _ (fun j => le_trans (hseg_box s hs_abs j) (hy j))
        exact hF.hasDerivAt_coord_shift k s hmU
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hd_pos
        (fun s hs => (hφ_d s hs).continuousAt.continuousWithinAt)
        (fun s hs => hφ_d s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)
      let ξk : Fin n → ℝ := fun j => z k.1 j + c * stdBasisVec k j
      have hc_abs : |c| ≤ |d| := by
        rw [abs_of_pos hc.1, abs_of_pos hd_pos]; exact le_of_lt hc.2
      refine ⟨ξk, hseg_box c hc_abs,
        hball _ (fun j => le_trans (hseg_box c hc_abs j) (hy j)), ?_⟩
      have h0eq : φ 0 = F (z k.1) := by dsimp [φ]; congr 1; funext j; simp
      have hdeq : φ d = F (z (k.1 + 1)) := by rw [hz_step k]
      have hmul := (div_eq_iff (sub_ne_zero.mpr (ne_of_gt hd_pos))).mp hslope.symm
      rw [h0eq, hdeq] at hmul
      dsimp [φ', ξk] at hmul ⊢
      linarith
  choose ξ hξ_box hξ_U hξ_eq using hcoord
  refine ⟨ξ, hξ_box, hξ_U, ?_⟩
  have htel :
      ∀ m : ℕ, (hmn : m ≤ n) →
        (∑ k : Fin m, (F (z (k.1 + 1)) - F (z k.1))) = F (z m) - F (z 0) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ p ih =>
        intro hp
        rw [Fin.sum_univ_castSucc]
        have hp' := ih (by omega)
        have hcongr :
            (∑ i : Fin p, (F (z ((Fin.castSucc i).1 + 1)) - F (z (Fin.castSucc i).1))) =
              ∑ i : Fin p, (F (z (i.1 + 1)) - F (z i.1)) := rfl
        rw [hcongr, hp']
        dsimp
        ring
  have htotal := htel n le_rfl
  rw [hz0, hzn] at htotal
  rw [← htotal]
  exact Finset.sum_congr rfl (fun k _ => hξ_eq k)

/-! ### Explicit Ambient Differential Operators and Smoothness Certificates on `regularOpenSet` -/

/-- Open set `{y | 0 < ‖∇^S Φ(y)‖²}` on which the unit spherical normal `ν(y)` and tangential
projector `P_y` of `Φ` are smooth. -/
def regularOpenSet {m : ℕ} (Phi : TwiceDiffAmbientFunction (m + 2)) :
    Set (Fin (m + 2) → ℝ) :=
  {y | 0 < vecNormSq (sphereGradientVec Phi y)}

lemma isOpen_regularOpenSet {m : ℕ} (Phi : TwiceDiffAmbientFunction (m + 2)) :
    IsOpen (regularOpenSet Phi) := by
  have hsG_cont : Continuous (fun y => sphereGradientVec Phi y) := by
    refine continuous_pi (fun a => ?_)
    unfold sphereGradientVec
    exact ((continuous_apply a).comp Phi.grad_continuous).sub
      ((continuous_finsetSum Finset.univ (fun k _ =>
        ((continuous_apply k).comp Phi.grad_continuous).mul (continuous_apply k))).mul
        (continuous_apply a))
  have hnorm_cont : Continuous (fun y => vecNormSq (sphereGradientVec Phi y)) := by
    unfold vecNormSq
    exact continuous_finsetSum Finset.univ (fun a _ => ((continuous_apply a).comp hsG_cont).pow 2)
  exact isOpen_lt continuous_const hnorm_cont

/-- Exists a positive `ℓ^∞`-radius around every `x ∈ regularOpenSet Phi` contained in
`regularOpenSet Phi`. -/
lemma exists_box_in_regularOpenSet {m : ℕ} (Phi : TwiceDiffAmbientFunction (m + 2))
    {x : Fin (m + 2) → ℝ} (hx : x ∈ regularOpenSet Phi) :
    ∃ r > (0 : ℝ), ∀ y : Fin (m + 2) → ℝ,
      (∀ k : Fin (m + 2), |y k - x k| ≤ r) → y ∈ regularOpenSet Phi := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_regularOpenSet Phi) x hx
  refine ⟨ε / 2, by positivity, fun y hy => hball ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro k
  rw [Real.dist_eq]
  linarith [hy k]

/-- Ambient tangential gradient `g(x) = P_x ∇f(x)` in `ℝ^{m+2}`. -/
noncomputable def tangentialGradVec {m : ℕ}
    (Phi f : TwiceDiffAmbientFunction (m + 2))
    (x : Fin (m + 2) → ℝ) (a : Fin (m + 2)) : ℝ :=
  ∑ b : Fin (m + 2), tangentialProjectorEntry Phi x a b * f.grad x b

/-- Ambient matrix representation of the covariant Riemannian Hessian `Hess_Σ(f)(x)` on
`Σ^m ⊂ S^{m+1}`:
`H_Σ(f) = P_x (D²f(x)) P_x + ⟨ν(x), ∇f(x)⟩ A_x - ⟨x, ∇f(x)⟩ P_x`. -/
noncomputable def minimalSurfaceHessianEntry {m : ℕ}
    (Phi f : TwiceDiffAmbientFunction (m + 2))
    (x : Fin (m + 2) → ℝ) (a b : Fin (m + 2)) : ℝ :=
  (∑ r : Fin (m + 2), ∑ l : Fin (m + 2),
    tangentialProjectorEntry Phi x a r * f.hess x r l * tangentialProjectorEntry Phi x l b) +
  (∑ r : Fin (m + 2), sphereUnitNormalVec Phi x r * f.grad x r) * shapeOperatorEntry Phi x a b -
  (∑ r : Fin (m + 2), x r * f.grad x r) * tangentialProjectorEntry Phi x a b

/-- Ambient tangential Jacobian `(D^Σ V(x))_{a b} = ∑ c, (∂_c V_a(x)) * (P_x)_{c b}`. -/
noncomputable def tangentialJacobianEntry {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2))
    (DV : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ)
    (x : Fin (m + 2) → ℝ) (a b : Fin (m + 2)) : ℝ :=
  ∑ c : Fin (m + 2), DV x a c * tangentialProjectorEntry Phi x c b

/-- Ambient tangential divergence `div_Σ V(x) = ∑ a, ∑ b, (P_x)_{a b} * ∂_b V_a(x)`. -/
noncomputable def tangentialDivExpr {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2))
    (DV : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ)
    (x : Fin (m + 2) → ℝ) : ℝ :=
  ∑ a : Fin (m + 2), ∑ b : Fin (m + 2), tangentialProjectorEntry Phi x a b * DV x a b

/-- Closed-form ambient partial derivative `∂_b (sphereGradientVec Phi y a)`. -/
def ambientSphereGradDeriv {m : ℕ} (Phi : TwiceDiffAmbientFunction (m + 2))
    (y : Fin (m + 2) → ℝ) (a b : Fin (m + 2)) : ℝ :=
  Phi.hess y a b -
    ((∑ r : Fin (m + 2), (Phi.hess y r b * y r + Phi.grad y r * (if b = r then 1 else 0))) * y a +
      (∑ r : Fin (m + 2), Phi.grad y r * y r) * (if b = a then 1 else 0))

/-- Closed-form ambient partial derivative `∂_b (sphereUnitNormalVec Phi y a)` on
`regularOpenSet Phi`. -/
noncomputable def ambientUnitNormalDeriv {m : ℕ} (Phi : TwiceDiffAmbientFunction (m + 2))
    (y : Fin (m + 2) → ℝ) (a b : Fin (m + 2)) : ℝ :=
  let wn := Real.sqrt (vecNormSq (sphereGradientVec Phi y))
  let dwn := (∑ r : Fin (m + 2), 2 * sphereGradientVec Phi y r * ambientSphereGradDeriv Phi y r b) /
    (2 * wn)
  (ambientSphereGradDeriv Phi y a b * wn - sphereGradientVec Phi y a * dwn) / wn ^ 2

/-- Closed-form ambient partial derivative `∂_b (tangentialProjectorEntry Phi y a c)`. -/
noncomputable def ambientProjectorDeriv {m : ℕ} (Phi : TwiceDiffAmbientFunction (m + 2))
    (y : Fin (m + 2) → ℝ) (a c b : Fin (m + 2)) : ℝ :=
  0 - ((if b = a then 1 else 0) * y c + y a * (if b = c then 1 else 0)) -
    (ambientUnitNormalDeriv Phi y a b * sphereUnitNormalVec Phi y c +
      sphereUnitNormalVec Phi y a * ambientUnitNormalDeriv Phi y c b)

/-- Closed-form ambient partial derivative `J_{a b}(y) = ∂_b (tangentialGradVec Phi f y a)`. -/
noncomputable def ambientGradJacobian {m : ℕ}
    (Phi f : TwiceDiffAmbientFunction (m + 2))
    (y : Fin (m + 2) → ℝ) (a b : Fin (m + 2)) : ℝ :=
  ∑ c : Fin (m + 2),
    (ambientProjectorDeriv Phi y a c b * f.grad y c +
      tangentialProjectorEntry Phi y a c * f.hess y c b)

lemma ambient_basic_hasContPartialsOn {m : ℕ} (Phi : TwiceDiffAmbientFunction (m + 2)) :
    (∀ a : Fin (m + 2),
      ContinuousOn (fun y => sphereGradientVec Phi y a) (regularOpenSet Phi) ∧
      HasContPartialsOn (regularOpenSet Phi)
        (fun y => sphereGradientVec Phi y a) (fun y b => ambientSphereGradDeriv Phi y a b)) ∧
    (ContinuousOn (fun y => Real.sqrt (vecNormSq (sphereGradientVec Phi y))) (regularOpenSet Phi) ∧
      HasContPartialsOn (regularOpenSet Phi)
        (fun y => Real.sqrt (vecNormSq (sphereGradientVec Phi y)))
        (fun y b =>
          (∑ r : Fin (m + 2), 2 * sphereGradientVec Phi y r * ambientSphereGradDeriv Phi y r b) /
            (2 * Real.sqrt (vecNormSq (sphereGradientVec Phi y))))) ∧
    (∀ a : Fin (m + 2),
      ContinuousOn (fun y => sphereUnitNormalVec Phi y a) (regularOpenSet Phi) ∧
      HasContPartialsOn (regularOpenSet Phi)
        (fun y => sphereUnitNormalVec Phi y a) (fun y b => ambientUnitNormalDeriv Phi y a b)) ∧
    (∀ a c : Fin (m + 2),
      ContinuousOn (fun y => tangentialProjectorEntry Phi y a c) (regularOpenSet Phi) ∧
      HasContPartialsOn (regularOpenSet Phi)
        (fun y => tangentialProjectorEntry Phi y a c)
        (fun y b => ambientProjectorDeriv Phi y a c b)) := by
  let U := regularOpenSet Phi
  have hgrad_c : ∀ r : Fin (m + 2), ContinuousOn (fun y => Phi.grad y r) U :=
    fun r => ((continuous_apply r).comp Phi.grad_continuous).continuousOn
  have hcoord_c : ∀ r : Fin (m + 2), ContinuousOn (fun y => y r) U :=
    fun r => (continuous_apply r).continuousOn
  have hdot_c : ContinuousOn (fun y => ∑ r : Fin (m + 2), Phi.grad y r * y r) U :=
    continuousOn_finsetSum Finset.univ (fun r _ => (hgrad_c r).mul (hcoord_c r))
  have hdot_p :
      HasContPartialsOn U (fun y => ∑ r : Fin (m + 2), Phi.grad y r * y r)
        (fun y b => ∑ r : Fin (m + 2),
          (Phi.hess y r b * y r + Phi.grad y r * (if b = r then 1 else 0))) :=
    HasContPartialsOn.finsetSum Finset.univ (fun r _ =>
      (twiceDiff_grad_hasContPartialsOn Phi U r).mul (hgrad_c r) (hcoord_c r)
        (HasContPartialsOn.coord U r))
  have hsG :
      ∀ a : Fin (m + 2),
        ContinuousOn (fun y => sphereGradientVec Phi y a) U ∧
        HasContPartialsOn U (fun y => sphereGradientVec Phi y a)
          (fun y b => ambientSphereGradDeriv Phi y a b) := by
    intro a
    refine ⟨?_, ?_⟩
    · unfold sphereGradientVec
      exact (hgrad_c a).sub (hdot_c.mul (hcoord_c a))
    · unfold sphereGradientVec ambientSphereGradDeriv
      exact (twiceDiff_grad_hasContPartialsOn Phi U a).sub
        (hdot_p.mul hdot_c (hcoord_c a) (HasContPartialsOn.coord U a))
  have hnorm_c : ContinuousOn (fun y => vecNormSq (sphereGradientVec Phi y)) U := by
    unfold vecNormSq
    exact continuousOn_finsetSum Finset.univ (fun r _ => (hsG r).1.pow 2)
  have hnorm_p :
      HasContPartialsOn U (fun y => vecNormSq (sphereGradientVec Phi y))
        (fun y b => ∑ r : Fin (m + 2),
          2 * sphereGradientVec Phi y r * ambientSphereGradDeriv Phi y r b) := by
    have h1 :
        HasContPartialsOn U (fun y => ∑ r : Fin (m + 2),
            sphereGradientVec Phi y r * sphereGradientVec Phi y r)
          (fun y b => ∑ r : Fin (m + 2),
            (ambientSphereGradDeriv Phi y r b * sphereGradientVec Phi y r +
              sphereGradientVec Phi y r * ambientSphereGradDeriv Phi y r b)) :=
      HasContPartialsOn.finsetSum Finset.univ (fun r _ =>
        ((hsG r).2).mul (hsG r).1 (hsG r).1 (hsG r).2)
    have hfn :
        (fun y => ∑ r : Fin (m + 2), sphereGradientVec Phi y r * sphereGradientVec Phi y r) =
          (fun y => vecNormSq (sphereGradientVec Phi y)) := by
      funext y; unfold vecNormSq; refine Finset.sum_congr rfl (fun r _ => (sq _).symm)
    have hgf :
        (fun y b => ∑ r : Fin (m + 2),
          (ambientSphereGradDeriv Phi y r b * sphereGradientVec Phi y r +
            sphereGradientVec Phi y r * ambientSphereGradDeriv Phi y r b)) =
        (fun y b => ∑ r : Fin (m + 2),
          2 * sphereGradientVec Phi y r * ambientSphereGradDeriv Phi y r b) := by
      funext y b; refine Finset.sum_congr rfl (fun r _ => by ring)
    rwa [hfn, hgf] at h1
  have hwn_c : ContinuousOn (fun y => Real.sqrt (vecNormSq (sphereGradientVec Phi y))) U :=
    hnorm_c.sqrt
  have hwn_p := HasContPartialsOn.sqrt hnorm_c (fun y hy => hy) hnorm_p
  have hwn_ne : ∀ y ∈ U, Real.sqrt (vecNormSq (sphereGradientVec Phi y)) ≠ 0 :=
    fun y hy => ne_of_gt (Real.sqrt_pos.mpr hy)
  have hnu :
      ∀ a : Fin (m + 2),
        ContinuousOn (fun y => sphereUnitNormalVec Phi y a) U ∧
        HasContPartialsOn U (fun y => sphereUnitNormalVec Phi y a)
          (fun y b => ambientUnitNormalDeriv Phi y a b) := by
    intro a
    refine ⟨?_, ?_⟩
    · unfold sphereUnitNormalVec
      exact (hsG a).1.div hwn_c hwn_ne
    · unfold sphereUnitNormalVec ambientUnitNormalDeriv
      exact ((hsG a).2).div (hsG a).1 hwn_c hwn_ne hwn_p
  have hP :
      ∀ a c : Fin (m + 2),
        ContinuousOn (fun y => tangentialProjectorEntry Phi y a c) U ∧
        HasContPartialsOn U (fun y => tangentialProjectorEntry Phi y a c)
          (fun y b => ambientProjectorDeriv Phi y a c b) := by
    intro a c
    refine ⟨?_, ?_⟩
    · unfold tangentialProjectorEntry
      exact (continuousOn_const.sub ((hcoord_c a).mul (hcoord_c c))).sub
        ((hnu a).1.mul (hnu c).1)
    · unfold tangentialProjectorEntry ambientProjectorDeriv
      exact ((HasContPartialsOn.const U (if a = c then 1 else 0)).sub
        ((HasContPartialsOn.coord U a).mul (hcoord_c a) (hcoord_c c)
          (HasContPartialsOn.coord U c))).sub
        (((hnu a).2).mul (hnu a).1 (hnu c).1 (hnu c).2)
  exact ⟨hsG, ⟨hwn_c, hwn_p⟩, hnu, hP⟩

lemma tangentialGradVec_hasContPartialsOn {m : ℕ}
    (Phi f : TwiceDiffAmbientFunction (m + 2)) (a : Fin (m + 2)) :
    ContinuousOn (fun y => tangentialGradVec Phi f y a) (regularOpenSet Phi) ∧
    HasContPartialsOn (regularOpenSet Phi)
      (fun y => tangentialGradVec Phi f y a)
      (fun y b => ambientGradJacobian Phi f y a b) := by
  let U := regularOpenSet Phi
  have hB := ambient_basic_hasContPartialsOn Phi
  have hfg : ∀ c : Fin (m + 2), ContinuousOn (fun y => f.grad y c) U :=
    fun c => ((continuous_apply c).comp f.grad_continuous).continuousOn
  refine ⟨?_, ?_⟩
  · unfold tangentialGradVec
    exact continuousOn_finsetSum Finset.univ (fun c _ => ((hB.2.2.2 a c).1).mul (hfg c))
  · unfold tangentialGradVec ambientGradJacobian
    exact HasContPartialsOn.finsetSum Finset.univ (fun c _ =>
      ((hB.2.2.2 a c).2).mul (hB.2.2.2 a c).1 (hfg c)
        (twiceDiff_grad_hasContPartialsOn f U c))

/-- When `Phi3` is `C³`, `ambientUnitNormalDeriv`, `shapeOperatorEntry`, and
`scaledMeanCurvatureExpr` all admit continuous ambient partial derivatives on
`regularOpenSet Phi3.toTwiceDiffAmbientFunction`. -/
lemma thriceDiff_normal_shape_meanCurv_hasContPartialsOn {m : ℕ}
    (Phi3 : ThriceDiffAmbientFunction (m + 2)) :
    (∃ ddnu : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → Fin (m + 2) → ℝ,
      ∀ a b : Fin (m + 2),
        HasContPartialsOn (regularOpenSet Phi3.toTwiceDiffAmbientFunction)
          (fun y => ambientUnitNormalDeriv Phi3.toTwiceDiffAmbientFunction y a b)
          (fun y c => ddnu y a b c)) ∧
    (∃ dA : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → Fin (m + 2) → ℝ,
      ∀ a c : Fin (m + 2),
        ContinuousOn (fun y => shapeOperatorEntry Phi3.toTwiceDiffAmbientFunction y a c)
          (regularOpenSet Phi3.toTwiceDiffAmbientFunction) ∧
        HasContPartialsOn (regularOpenSet Phi3.toTwiceDiffAmbientFunction)
          (fun y => shapeOperatorEntry Phi3.toTwiceDiffAmbientFunction y a c)
          (fun y b => dA y a c b)) ∧
    (∃ gH : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ,
      HasContPartialsOn (regularOpenSet Phi3.toTwiceDiffAmbientFunction)
        (scaledMeanCurvatureExpr Phi3.toTwiceDiffAmbientFunction) gH) := by
  let Phi := Phi3.toTwiceDiffAmbientFunction
  let U := regularOpenSet Phi
  have hB := ambient_basic_hasContPartialsOn Phi
  have hcoord_c : ∀ r : Fin (m + 2), ContinuousOn (fun y => y r) U :=
    fun r => (continuous_apply r).continuousOn
  have hgrad_c : ∀ r : Fin (m + 2), ContinuousOn (fun y => Phi.grad y r) U :=
    fun r => ((continuous_apply r).comp Phi.grad_continuous).continuousOn
  have hhess_c : ∀ r l : Fin (m + 2), ContinuousOn (fun y => Phi.hess y r l) U :=
    fun r l => ((continuous_apply l).comp ((continuous_apply r).comp Phi.hess_continuous)).continuousOn
  have hhess_p : ∀ r l : Fin (m + 2),
      HasContPartialsOn U (fun y => Phi.hess y r l) (fun y c => Phi3.third y r l c) :=
    fun r l => thriceDiff_hess_hasContPartialsOn Phi3 U r l
  -- 1) Partials of ambientSphereGradDeriv:
  have hdsG :
      ∀ a b : Fin (m + 2),
        ContinuousOn (fun y => ambientSphereGradDeriv Phi y a b) U ∧
        ∃ g : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ,
          HasContPartialsOn U (fun y => ambientSphereGradDeriv Phi y a b) g := by
    intro a b
    have hc1 : ContinuousOn
        (fun y => ∑ r : Fin (m + 2), (Phi.hess y r b * y r + Phi.grad y r * (if b = r then 1 else 0))) U :=
      continuousOn_finsetSum Finset.univ (fun r _ =>
        ((hhess_c r b).mul (hcoord_c r)).add ((hgrad_c r).mul continuousOn_const))
    have hc2 : ContinuousOn (fun y => ∑ r : Fin (m + 2), Phi.grad y r * y r) U :=
      continuousOn_finsetSum Finset.univ (fun r _ => (hgrad_c r).mul (hcoord_c r))
    refine ⟨?_, ?_⟩
    · unfold ambientSphereGradDeriv
      exact (hhess_c a b).sub ((hc1.mul (hcoord_c a)).add (hc2.mul continuousOn_const))
    · unfold ambientSphereGradDeriv
      exact ⟨_, (hhess_p a b).sub
        (((HasContPartialsOn.finsetSum Finset.univ (fun r _ =>
            ((hhess_p r b).mul (hhess_c r b) (hcoord_c r) (HasContPartialsOn.coord U r)).add
              ((twiceDiff_grad_hasContPartialsOn Phi U r).mul (hgrad_c r) continuousOn_const
                (HasContPartialsOn.const U _)))).mul hc1 (hcoord_c a)
          (HasContPartialsOn.coord U a)).add
          ((HasContPartialsOn.finsetSum Finset.univ (fun r _ =>
              (twiceDiff_grad_hasContPartialsOn Phi U r).mul (hgrad_c r) (hcoord_c r)
                (HasContPartialsOn.coord U r))).mul hc2 continuousOn_const
            (HasContPartialsOn.const U _)))⟩
  have hwn_c := hB.2.1.1
  have hwn_p := hB.2.1.2
  have hwn_ne : ∀ y ∈ U, Real.sqrt (vecNormSq (sphereGradientVec Phi y)) ≠ 0 :=
    fun y hy => ne_of_gt (Real.sqrt_pos.mpr hy)
  have hwn2_c : ContinuousOn (fun y => (Real.sqrt (vecNormSq (sphereGradientVec Phi y))) ^ 2) U :=
    hwn_c.pow 2
  have hwn2_p :
      ∃ g : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ,
        HasContPartialsOn U (fun y => (Real.sqrt (vecNormSq (sphereGradientVec Phi y))) ^ 2) g := by
    have hp := hwn_p.mul hwn_c hwn_c hwn_p
    have hfn :
        (fun y => Real.sqrt (vecNormSq (sphereGradientVec Phi y)) *
          Real.sqrt (vecNormSq (sphereGradientVec Phi y))) =
        (fun y => (Real.sqrt (vecNormSq (sphereGradientVec Phi y))) ^ 2) := by
      funext y; exact (sq _).symm
    rw [hfn] at hp
    exact ⟨_, hp⟩
  obtain ⟨gwn2, hgwn2⟩ := hwn2_p
  -- Partials of ambientUnitNormalDeriv:
  have hdnu_ex :
      ∀ a b : Fin (m + 2),
        ∃ g : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ,
          HasContPartialsOn U (fun y => ambientUnitNormalDeriv Phi y a b) g := by
    intro a b
    obtain ⟨gdsG_ab, hgdsG_ab⟩ := (hdsG a b).2
    have hnum_dwn_c : ContinuousOn
        (fun y => ∑ r : Fin (m + 2), 2 * sphereGradientVec Phi y r * ambientSphereGradDeriv Phi y r b) U :=
      continuousOn_finsetSum Finset.univ (fun r _ =>
        (continuousOn_const.mul (hB.1 r).1).mul (hdsG r b).1)
    have hnum_dwn_p :
        ∃ g, HasContPartialsOn U
          (fun y => ∑ r : Fin (m + 2), 2 * sphereGradientVec Phi y r * ambientSphereGradDeriv Phi y r b) g := by
      choose gr hgr using fun r => (hdsG r b).2
      refine ⟨_, HasContPartialsOn.finsetSum Finset.univ (fun r _ =>
        (((HasContPartialsOn.const U 2).mul continuousOn_const (hB.1 r).1 (hB.1 r).2).mul
          (continuousOn_const.mul (hB.1 r).1) (hdsG r b).1 (hgr r)))⟩
    obtain ⟨gdwn_num, hgdwn_num⟩ := hnum_dwn_p
    have h2wn_c : ContinuousOn (fun y => 2 * Real.sqrt (vecNormSq (sphereGradientVec Phi y))) U :=
      continuousOn_const.mul hwn_c
    have h2wn_p := (HasContPartialsOn.const U 2).mul continuousOn_const hwn_c hwn_p
    have h2wn_ne : ∀ y ∈ U, 2 * Real.sqrt (vecNormSq (sphereGradientVec Phi y)) ≠ 0 :=
      fun y hy => mul_ne_zero two_ne_zero (hwn_ne y hy)
    have hdwn_c : ContinuousOn
        (fun y => (∑ r : Fin (m + 2), 2 * sphereGradientVec Phi y r * ambientSphereGradDeriv Phi y r b) /
          (2 * Real.sqrt (vecNormSq (sphereGradientVec Phi y)))) U :=
      hnum_dwn_c.div h2wn_c h2wn_ne
    have hdwn_p := hgdwn_num.div hnum_dwn_c h2wn_c h2wn_ne h2wn_p
    have htop_c : ContinuousOn
        (fun y => ambientSphereGradDeriv Phi y a b * Real.sqrt (vecNormSq (sphereGradientVec Phi y)) -
          sphereGradientVec Phi y a *
            ((∑ r : Fin (m + 2), 2 * sphereGradientVec Phi y r * ambientSphereGradDeriv Phi y r b) /
              (2 * Real.sqrt (vecNormSq (sphereGradientVec Phi y))))) U :=
      ((hdsG a b).1.mul hwn_c).sub ((hB.1 a).1.mul hdwn_c)
    have htop_p :=
      (hgdsG_ab.mul (hdsG a b).1 hwn_c hwn_p).sub
        (((hB.1 a).2).mul (hB.1 a).1 hdwn_c hdwn_p)
    unfold ambientUnitNormalDeriv
    exact ⟨_, htop_p.div htop_c hwn2_c (fun y hy => pow_ne_zero 2 (hwn_ne y hy)) hgwn2⟩
  choose ddnu_fn hddnu_fn using fun (p : Fin (m + 2) × Fin (m + 2)) => hdnu_ex p.1 p.2
  -- 2) Partials of shapeOperatorEntry:
  have hdA_ex :
      ∀ a c : Fin (m + 2),
        ContinuousOn (fun y => shapeOperatorEntry Phi y a c) U ∧
        ∃ g : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ,
          HasContPartialsOn U (fun y => shapeOperatorEntry Phi y a c) g := by
    intro a c
    have hP := hB.2.2.2
    have hdot_c : ContinuousOn (fun y => ∑ r : Fin (m + 2), Phi.grad y r * y r) U :=
      continuousOn_finsetSum Finset.univ (fun r _ => (hgrad_c r).mul (hcoord_c r))
    have hdot_p := HasContPartialsOn.finsetSum Finset.univ (fun r _ =>
      (twiceDiff_grad_hasContPartialsOn Phi U r).mul (hgrad_c r) (hcoord_c r)
        (HasContPartialsOn.coord U r))
    have hquad_c : ContinuousOn
        (fun y => ∑ r : Fin (m + 2), ∑ l : Fin (m + 2),
          tangentialProjectorEntry Phi y a r * Phi.hess y r l *
            tangentialProjectorEntry Phi y l c) U :=
      continuousOn_finsetSum Finset.univ (fun r _ =>
        continuousOn_finsetSum Finset.univ (fun l _ =>
          (((hP a r).1).mul (hhess_c r l)).mul (hP l c).1))
    have hquad_p := HasContPartialsOn.finsetSum Finset.univ (fun r _ =>
      HasContPartialsOn.finsetSum Finset.univ (fun l _ =>
        ((((hP a r).2).mul (hP a r).1 (hhess_c r l) (hhess_p r l)).mul
          (((hP a r).1).mul (hhess_c r l)) (hP l c).1 (hP l c).2)))
    have hnum_c : ContinuousOn
        (fun y => -(∑ r : Fin (m + 2), ∑ l : Fin (m + 2),
            tangentialProjectorEntry Phi y a r * Phi.hess y r l *
              tangentialProjectorEntry Phi y l c) +
          (∑ r : Fin (m + 2), Phi.grad y r * y r) * tangentialProjectorEntry Phi y a c) U :=
      hquad_c.neg.add (hdot_c.mul (hP a c).1)
    have hnum_p := hquad_p.neg.add (hdot_p.mul hdot_c (hP a c).1 (hP a c).2)
    refine ⟨by unfold shapeOperatorEntry; exact hnum_c.div hwn_c hwn_ne, ?_⟩
    unfold shapeOperatorEntry
    exact ⟨_, hnum_p.div hnum_c hwn_c hwn_ne hwn_p⟩
  choose dA_fn hdA_fn using fun (p : Fin (m + 2) × Fin (m + 2)) => (hdA_ex p.1 p.2).2
  -- 3) Partials of scaledMeanCurvatureExpr:
  have hH_ex : ∃ gH, HasContPartialsOn U (scaledMeanCurvatureExpr Phi) gH := by
    have hnu := hB.2.2.1
    have h1 := HasContPartialsOn.finsetSum Finset.univ (fun k _ => hhess_p k k)
    have h2 := HasContPartialsOn.finsetSum Finset.univ (fun k _ =>
      HasContPartialsOn.finsetSum Finset.univ (fun l _ =>
        (((HasContPartialsOn.coord U k).mul (hcoord_c k) (hhess_c k l) (hhess_p k l)).mul
          ((hcoord_c k).mul (hhess_c k l)) (hcoord_c l) (HasContPartialsOn.coord U l))))
    have h3 := HasContPartialsOn.finsetSum Finset.univ (fun k _ =>
      HasContPartialsOn.finsetSum Finset.univ (fun l _ =>
        ((((hnu k).2).mul (hnu k).1 (hhess_c k l) (hhess_p k l)).mul
          (((hnu k).1).mul (hhess_c k l)) (hnu l).1 (hnu l).2)))
    have hdot_c : ContinuousOn (fun y => ∑ k : Fin (m + 2), Phi.grad y k * y k) U :=
      continuousOn_finsetSum Finset.univ (fun k _ => (hgrad_c k).mul (hcoord_c k))
    have hdot_p := HasContPartialsOn.finsetSum Finset.univ (fun k _ =>
      (twiceDiff_grad_hasContPartialsOn Phi U k).mul (hgrad_c k) (hcoord_c k)
        (HasContPartialsOn.coord U k))
    have h4 := (HasContPartialsOn.const U (m : ℝ)).mul continuousOn_const hdot_c hdot_p
    unfold scaledMeanCurvatureExpr
    exact ⟨_, ((h1.sub h2).sub h3).neg.add h4⟩
  obtain ⟨gH, hgH⟩ := hH_ex
  exact ⟨⟨fun y a b c => ddnu_fn (a, b) y c, fun a b => hddnu_fn (a, b)⟩,
         ⟨fun y a c b => dA_fn (a, c) y b, fun a c => ⟨(hdA_ex a c).1, hdA_fn (a, c)⟩⟩,
         ⟨gH, hgH⟩⟩

/-- When both `Phi3` and `f3` are `C³`, `ambientGradJacobian` also admits continuous ambient
partial derivatives on `regularOpenSet Phi3.toTwiceDiffAmbientFunction` (enabling Clairaut
symmetry `∂_b J_{c d} = ∂_d J_{c b}`). -/
lemma thriceDiff_gradJacobian_hasContPartialsOn {m : ℕ}
    (Phi3 f3 : ThriceDiffAmbientFunction (m + 2)) :
    ∃ ddg : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → Fin (m + 2) → ℝ,
      ∀ a b : Fin (m + 2),
        ContinuousOn
          (fun y => ambientGradJacobian
            Phi3.toTwiceDiffAmbientFunction f3.toTwiceDiffAmbientFunction y a b)
          (regularOpenSet Phi3.toTwiceDiffAmbientFunction) ∧
        HasContPartialsOn (regularOpenSet Phi3.toTwiceDiffAmbientFunction)
          (fun y => ambientGradJacobian
            Phi3.toTwiceDiffAmbientFunction f3.toTwiceDiffAmbientFunction y a b)
          (fun y d => ddg y a b d) := by
  let Phi := Phi3.toTwiceDiffAmbientFunction
  let f := f3.toTwiceDiffAmbientFunction
  let U := regularOpenSet Phi
  have hB := ambient_basic_hasContPartialsOn Phi
  obtain ⟨⟨ddnu, hddnu⟩, _, _⟩ := thriceDiff_normal_shape_meanCurv_hasContPartialsOn Phi3
  have hcoord_c : ∀ r : Fin (m + 2), ContinuousOn (fun y => y r) U :=
    fun r => (continuous_apply r).continuousOn
  have hnu := hB.2.2.1
  have hP := hB.2.2.2
  have hdnu_c : ∀ a b : Fin (m + 2), ContinuousOn (fun y => ambientUnitNormalDeriv Phi y a b) U :=
    fun a b => (hnu a).2.grad_contOn b
  have hdP :
      ∀ a c b : Fin (m + 2),
        ContinuousOn (fun y => ambientProjectorDeriv Phi y a c b) U ∧
        ∃ g, HasContPartialsOn U (fun y => ambientProjectorDeriv Phi y a c b) g := by
    intro a c b
    refine ⟨?_, ?_⟩
    · unfold ambientProjectorDeriv
      exact (continuousOn_const.sub
        ((continuousOn_const.mul (hcoord_c c)).add ((hcoord_c a).mul continuousOn_const))).sub
        (((hdnu_c a b).mul (hnu c).1).add ((hnu a).1.mul (hdnu_c c b)))
    · unfold ambientProjectorDeriv
      exact ⟨_, ((HasContPartialsOn.const U 0).sub
        (((HasContPartialsOn.const U _).mul continuousOn_const (hcoord_c c)
          (HasContPartialsOn.coord U c)).add
          ((HasContPartialsOn.coord U a).mul (hcoord_c a) continuousOn_const
            (HasContPartialsOn.const U _)))).sub
        ((((hddnu a b).mul (hdnu_c a b) (hnu c).1 (hnu c).2)).add
          (((hnu a).2).mul (hnu a).1 (hdnu_c c b) (hddnu c b)))⟩
  have hfg_c : ∀ c : Fin (m + 2), ContinuousOn (fun y => f.grad y c) U :=
    fun c => ((continuous_apply c).comp f.grad_continuous).continuousOn
  have hfh_c : ∀ c b : Fin (m + 2), ContinuousOn (fun y => f.hess y c b) U :=
    fun c b => ((continuous_apply b).comp ((continuous_apply c).comp f.hess_continuous)).continuousOn
  have hJ_ex :
      ∀ a b : Fin (m + 2),
        ContinuousOn (fun y => ambientGradJacobian Phi f y a b) U ∧
        ∃ g, HasContPartialsOn U (fun y => ambientGradJacobian Phi f y a b) g := by
    intro a b
    choose gdP hgdP using fun c => (hdP a c b).2
    refine ⟨?_, ?_⟩
    · unfold ambientGradJacobian
      exact continuousOn_finsetSum Finset.univ (fun c _ =>
        (((hdP a c b).1).mul (hfg_c c)).add (((hP a c).1).mul (hfh_c c b)))
    · unfold ambientGradJacobian
      exact ⟨_, HasContPartialsOn.finsetSum Finset.univ (fun c _ =>
        (((hgdP c).mul (hdP a c b).1 (hfg_c c)
          (twiceDiff_grad_hasContPartialsOn f U c))).add
          ((((hP a c).2).mul (hP a c).1 (hfh_c c b)
            (thriceDiff_hess_hasContPartialsOn f3 U c b))))⟩
  choose ddg_fn hddg_fn using fun (p : Fin (m + 2) × Fin (m + 2)) => (hJ_ex p.1 p.2).2
  exact ⟨fun y a b d => ddg_fn (a, b) y d, fun a b => ⟨(hJ_ex a b).1, hddg_fn (a, b)⟩⟩

/-- Restriction of `HasContPartialsOn` to a subset `V ⊆ U`. -/
lemma HasContPartialsOn.mono {n : ℕ} {U V : Set (Fin n → ℝ)}
    {F : (Fin n → ℝ) → ℝ} {gF : (Fin n → ℝ) → Fin n → ℝ}
    (hF : HasContPartialsOn U F gF) (hsub : V ⊆ U) :
    HasContPartialsOn V F gF where
  grad_contOn := fun i => (hF.grad_contOn i).mono hsub
  hasDerivAt_line := fun y hy u => hF.hasDerivAt_line y (hsub hy) u

/-- Local congruence of `HasContPartialsOn` on an open set `U`. -/
lemma HasContPartialsOn.congr_open {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {F F' : (Fin n → ℝ) → ℝ} {gF gF' : (Fin n → ℝ) → Fin n → ℝ}
    (hF : HasContPartialsOn U F gF)
    (heqF : ∀ y ∈ U, F' y = F y)
    (heqG : ∀ y ∈ U, ∀ k : Fin n, gF' y k = gF y k) :
    HasContPartialsOn U F' gF' where
  grad_contOn := fun k => (hF.grad_contOn k).congr (fun y hy => heqG y hy k)
  hasDerivAt_line := fun y hy u => by
    have hline_cont : Continuous (fun t : ℝ => fun k : Fin n => y k + t * u k) :=
      continuous_pi (fun k => continuous_const.add (continuous_id.mul continuous_const))
    have hmem : ∀ᶠ t : ℝ in nhds (0 : ℝ), (fun k : Fin n => y k + t * u k) ∈ U := by
      have h0 : (fun k : Fin n => y k + (0 : ℝ) * u k) ∈ U := by
        convert hy using 1; funext k; simp
      exact hline_cont.continuousAt.preimage_mem_nhds (hU.mem_nhds h0)
    have hev : (fun t : ℝ => F' (fun k => y k + t * u k)) =ᶠ[nhds (0 : ℝ)]
        (fun t : ℝ => F (fun k => y k + t * u k)) :=
      hmem.mono (fun t ht => heqF _ ht)
    refine ((hF.hasDerivAt_line y hy u).congr_of_eventuallyEq hev).congr_deriv ?_
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [heqG y hy k]

/-- Open-cover gluing of `HasContPartialsOn`: if `U ⊆ U₁ ∪ U₂` with `U₁, U₂` open and `F` has
continuous partial derivatives `gF` on both `U₁` and `U₂`, then `HasContPartialsOn U F gF`. -/
lemma HasContPartialsOn.of_open_cover {n : ℕ} {U U₁ U₂ : Set (Fin n → ℝ)}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hcov : U ⊆ U₁ ∪ U₂)
    {F : (Fin n → ℝ) → ℝ} {gF : (Fin n → ℝ) → Fin n → ℝ}
    (hF₁ : HasContPartialsOn U₁ F gF) (hF₂ : HasContPartialsOn U₂ F gF) :
    HasContPartialsOn U F gF where
  grad_contOn := fun k y hy => by
    rcases hcov hy with hy₁ | hy₂
    · exact ((hF₁.grad_contOn k).continuousAt (hU₁.mem_nhds hy₁)).continuousWithinAt
    · exact ((hF₂.grad_contOn k).continuousAt (hU₂.mem_nhds hy₂)).continuousWithinAt
  hasDerivAt_line := fun y hy u => by
    rcases hcov hy with hy₁ | hy₂
    · exact hF₁.hasDerivAt_line y hy₁ u
    · exact hF₂.hasDerivAt_line y hy₂ u

/-- Chain rule for composing a globally `C¹` function `h : ℝ → ℝ` with `HasContPartialsOn U F gF`. -/
lemma HasContPartialsOn.comp_real {n : ℕ} {U : Set (Fin n → ℝ)}
    {F : (Fin n → ℝ) → ℝ} {gF : (Fin n → ℝ) → Fin n → ℝ}
    (hFc : ContinuousOn F U) (hF : HasContPartialsOn U F gF)
    {h h' : ℝ → ℝ} (hh' : Continuous h') (hh : ∀ s : ℝ, HasDerivAt h (h' s) s) :
    HasContPartialsOn U (fun y => h (F y)) (fun y k => h' (F y) * gF y k) where
  grad_contOn := fun k => (hh'.comp_continuousOn hFc).mul (hF.grad_contOn k)
  hasDerivAt_line := fun y hy u => by
    have h0 : F (fun k => y k + (0 : ℝ) * u k) = F y := by congr 1; funext k; simp
    have hd := HasDerivAt.comp (0 : ℝ) (h0.symm ▸ hh (F y)) (hF.hasDerivAt_line y hy u)
    refine hd.congr_deriv ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun _ _ => by ring)

end TruthMines.YauMinimalHypersurfaceEigenvalue
