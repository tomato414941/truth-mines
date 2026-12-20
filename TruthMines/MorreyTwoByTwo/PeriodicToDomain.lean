import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Group.Integral
import TruthMines.MorreyTwoByTwo.Basic
import TruthMines.MorreyTwoByTwo.ConformalDisk
import TruthMines.MorreyTwoByTwo.Covariance
import TruthMines.MorreyTwoByTwo.Main

/-!
# Continuity of Rank-One Convex Integrands and Periodic-to-Domain Transfer

This module establishes two key structural bridges for Morrey's $2 \times 2$ problem:

1. **Automatic Continuity of Rank-One Convex Functions (`IsRankOneConvex.continuous`)**:
   Every finite-valued rank-one convex function `f : ℝ^{2×2} → ℝ` is separately convex along each
   of the four matrix coordinates `E_{ij} = e_i ⊗ e_j`, hence locally Lipschitz on compact boxes
   and globally continuous on `Mat2`. In particular, `diskMinorant` and `diskBoundaryConvex` are
   continuous without separate piecewise-gluing casework.
2. **Universal Periodic-to-Domain Quasiconvexity Transfer
   (`isMorreyQuasiconvex_of_isPeriodicQuasiconvex`)**:
   Every continuous periodic-quasiconvex function `f : ℝ^{2×2} → ℝ` on `[0, 1]²` is
   Morrey-quasiconvex on arbitrary open sets `Ω ⊆ ℝ²` of finite positive measure, via affine
   rescaling of compactly supported $C^1$ perturbations into `(1/4, 3/4)²` and smooth `ℤ²`-periodic
   extension. Consequently, `MorreyTwoByTwoPeriodicConjecture → MorreyTwoByTwoConjecture`.
-/

namespace TruthMines.MorreyTwoByTwo

open MeasureTheory Set Filter Matrix
open scoped Topology ENNReal

/-- Elementary basis matrix `E_{ij} = e_i ⊗ e_j` in `Mat2`. -/
def basisMat2 (i j : Fin 2) : Mat2 :=
  rankOne (Pi.single i 1) (Pi.single j 1)

theorem isRankOne_basisMat2 (i j : Fin 2) : IsRankOne (basisMat2 i j) :=
  ⟨Pi.single i 1, Pi.single j 1, rfl⟩

/-- 1D convexity predicate along `ℝ`. -/
def IsConvex1D (g : ℝ → ℝ) : Prop :=
  ∀ (x y t : ℝ), 0 ≤ t → t ≤ 1 → g (t * x + (1 - t) * y) ≤ t * g x + (1 - t) * g y

theorem isConvex1D_coordSlice {f : Mat2 → ℝ} (hf : IsRankOneConvex f)
    (B : Mat2) (i j : Fin 2) :
    IsConvex1D (fun s : ℝ => f (B + s • basisMat2 i j)) := by
  intro x y t ht0 ht1
  have hrank : IsRankOne ((B + x • basisMat2 i j) - (B + y • basisMat2 i j)) := by
    have hdiff : (B + x • basisMat2 i j) - (B + y • basisMat2 i j) =
        (x - y) • basisMat2 i j := by
      ext a b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hdiff]
    exact isRankOne_smul (x - y) (isRankOne_basisMat2 i j)
  have hseg : B + (t * x + (1 - t) * y) • basisMat2 i j =
      t • (B + x • basisMat2 i j) + (1 - t) • (B + y • basisMat2 i j) := by
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  dsimp only
  rw [hseg]
  exact hf hrank ht0 ht1

theorem IsConvex1D.le_max_endpoints {g : ℝ → ℝ} (hg : IsConvex1D g) {x : ℝ}
    (hx : |x| ≤ 1) :
    g x ≤ max (g (-1)) (g 1) := by
  rw [abs_le] at hx
  set t : ℝ := (x + 1) / 2
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have hx_eq : t * 1 + (1 - t) * (-1) = x := by dsimp [t]; ring
  calc g x = g (t * 1 + (1 - t) * (-1)) := by rw [hx_eq]
    _ ≤ t * g 1 + (1 - t) * g (-1) := hg 1 (-1) t ht0 ht1
    _ ≤ t * max (g (-1)) (g 1) + (1 - t) * max (g (-1)) (g 1) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
    _ = max (g (-1)) (g 1) := by ring

theorem IsConvex1D.two_mul_zero_sub_le {g : ℝ → ℝ} (hg : IsConvex1D g) (x : ℝ) :
    2 * g 0 - g (-x) ≤ g x := by
  have h := hg x (-x) (1 / 2) (by norm_num) (by norm_num)
  have h0 : (1 / 2 : ℝ) * x + (1 - 1 / 2) * (-x) = 0 := by ring
  rw [h0] at h
  linarith

theorem IsConvex1D.abs_sub_le_zero_of_bounds {g : ℝ → ℝ} (hg : IsConvex1D g)
    {M_lo M_hi : ℝ} (hb : ∀ z : ℝ, |z| ≤ 1 → M_lo ≤ g z ∧ g z ≤ M_hi)
    {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |g u - g 0| ≤ 2 * (M_hi - M_lo) * |u| := by
  have hM_nn : 0 ≤ M_hi - M_lo := by
    have h0 := hb 0 (by norm_num)
    linarith
  have hpos : ∀ {a : ℝ}, 0 ≤ a → a ≤ 1 / 2 →
      (∀ h : ℝ → ℝ, IsConvex1D h → (∀ z : ℝ, |z| ≤ 1 → M_lo ≤ h z ∧ h z ≤ M_hi) →
        |h a - h 0| ≤ 2 * (M_hi - M_lo) * a) := by
    intro a ha0 ha_half h hh hbh
    have ha1 : |a| ≤ 1 := by rw [abs_of_nonneg ha0]; linarith
    -- Upper bound `h a - h 0 ≤ a * (h 1 - h 0) ≤ 2 * (M_hi - M_lo) * a`
    have hc1 := hh 1 0 a ha0 (by linarith)
    have heq1 : a * 1 + (1 - a) * 0 = a := by ring
    rw [heq1] at hc1
    have h1_hi : h 1 ≤ M_hi := (hbh 1 (by norm_num)).2
    have h0_lo : M_lo ≤ h 0 := (hbh 0 (by norm_num)).1
    have h_up : h a - h 0 ≤ 2 * (M_hi - M_lo) * a := by
      calc h a - h 0 ≤ a * (h 1 - h 0) := by linarith
        _ ≤ a * (M_hi - M_lo) := mul_le_mul_of_nonneg_left (by linarith) ha0
        _ ≤ 2 * (M_hi - M_lo) * a := by nlinarith
    -- Lower bound `h 0 - h a ≤ (a / (a + 1)) * (h (-1) - h a) ≤ 2 * (M_hi - M_lo) * a`
    have hden : 0 < a + 1 := by linarith
    set t : ℝ := a / (a + 1)
    have ht0 : 0 ≤ t := div_nonneg ha0 (le_of_lt hden)
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    have ht_le : t ≤ 2 * a := by
      dsimp [t]; rw [div_le_iff₀ hden]; nlinarith
    have heq2 : t * (-1) + (1 - t) * a = 0 := by
      dsimp [t]; field_simp [ne_of_gt hden]; ring
    have hc2 := hh (-1) a t ht0 ht1
    rw [heq2] at hc2
    have hm1_hi : h (-1) ≤ M_hi := (hbh (-1) (by norm_num)).2
    have ha_lo : M_lo ≤ h a := (hbh a ha1).1
    have h_dn : h 0 - h a ≤ 2 * (M_hi - M_lo) * a := by
      calc h 0 - h a ≤ t * (h (-1) - h a) := by linarith
        _ ≤ t * (M_hi - M_lo) := mul_le_mul_of_nonneg_left (by linarith) ht0
        _ ≤ (2 * a) * (M_hi - M_lo) := mul_le_mul_of_nonneg_right ht_le hM_nn
        _ = 2 * (M_hi - M_lo) * a := by ring
    exact abs_sub_le_iff.mpr ⟨h_up, h_dn⟩
  rcases le_total 0 u with hu0 | hu_neg
  · rw [abs_of_nonneg hu0]
    exact hpos hu0 ((abs_of_nonneg hu0) ▸ hu) g hg hb
  · have hnu0 : 0 ≤ -u := by linarith
    have hnu_half : -u ≤ 1 / 2 := by
      have habs : |-u| = -u := abs_of_nonneg hnu0
      rw [abs_neg] at habs
      linarith
    have hg_neg : IsConvex1D (fun s => g (-s)) := by
      intro x y t ht0 ht1
      dsimp only
      have heq : -(t * x + (1 - t) * y) = t * (-x) + (1 - t) * (-y) := by ring
      rw [heq]
      exact hg (-x) (-y) t ht0 ht1
    have hb_neg : ∀ z : ℝ, |z| ≤ 1 → M_lo ≤ g (-z) ∧ g (-z) ≤ M_hi :=
      fun z hz => hb (-z) (by rwa [abs_neg])
    have hres := hpos hnu0 hnu_half (fun s => g (-s)) hg_neg hb_neg
    have habs : |u| = -u := abs_of_nonpos hu_neg
    simpa [habs] using hres

/-- Direct 4-coordinate offset matrix `A₀ + (a, b; c, d)`. -/
def matOffset4 (A₀ : Mat2) (a b c d : ℝ) : Mat2 :=
  A₀ + a • basisMat2 0 0 + b • basisMat2 0 1 + c • basisMat2 1 0 + d • basisMat2 1 1

theorem matOffset4_eq_self (A₀ X : Mat2) :
    matOffset4 A₀ (X 0 0 - A₀ 0 0) (X 0 1 - A₀ 0 1) (X 1 0 - A₀ 1 0) (X 1 1 - A₀ 1 1) = X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matOffset4, basisMat2, rankOne, Matrix.add_apply]

/-- Every finite-valued rank-one convex function `f : ℝ^{2×2} → ℝ` is continuous on `Mat2`. -/
theorem IsRankOneConvex.continuous {f : Mat2 → ℝ} (hf : IsRankOneConvex f) :
    Continuous f := by
  -- Prove continuity on the standard Pi-metric space `Fin 2 → Fin 2 → ℝ` and pull back to `Mat2`
  suffices h_arr : Continuous (fun M : Fin 2 → Fin 2 → ℝ => f (Matrix.of M)) by
    have h_un : Continuous (fun A : Mat2 => (fun i j => A i j : Fin 2 → Fin 2 → ℝ)) :=
      continuous_pi fun i => continuous_pi fun j => by
        change Continuous ((fun row : Fin 2 → ℝ => row j) ∘ (fun M : Mat2 => M i))
        exact (continuous_apply j).comp (continuous_apply i)
    exact h_arr.comp h_un
  rw [continuous_iff_continuousAt]
  intro M₀
  let A₀ : Mat2 := Matrix.of M₀
  -- Nested `max` of the 16 unit-hypercube corners around `A₀`
  let c3 (s0 s1 s2 : ℝ) : ℝ :=
    max (f (matOffset4 A₀ s0 s1 s2 (-1))) (f (matOffset4 A₀ s0 s1 s2 1))
  let c2 (s0 s1 : ℝ) : ℝ := max (c3 s0 s1 (-1)) (c3 s0 s1 1)
  let c1 (s0 : ℝ) : ℝ := max (c2 s0 (-1)) (c2 s0 1)
  let M_hi : ℝ := max (c1 (-1)) (c1 1)
  have h_c3 : ∀ (s0 s1 s2 d : ℝ), |d| ≤ 1 → f (matOffset4 A₀ s0 s1 s2 d) ≤ c3 s0 s1 s2 := by
    intro s0 s1 s2 d hd
    exact (isConvex1D_coordSlice hf (A₀ + s0 • basisMat2 0 0 + s1 • basisMat2 0 1 + s2 • basisMat2 1 0) 1 1).le_max_endpoints hd
  have h_c2 : ∀ (s0 s1 c d : ℝ), |c| ≤ 1 → |d| ≤ 1 → f (matOffset4 A₀ s0 s1 c d) ≤ c2 s0 s1 := by
    intro s0 s1 c d hc hd
    let B := A₀ + s0 • basisMat2 0 0 + s1 • basisMat2 0 1 + d • basisMat2 1 1
    have hsw : ∀ s : ℝ, matOffset4 A₀ s0 s1 s d = B + s • basisMat2 1 0 := by
      intro s; dsimp [matOffset4, B]; abel
    rw [hsw c]
    refine ((isConvex1D_coordSlice hf B 1 0).le_max_endpoints hc).trans (max_le ?_ ?_)
    · rw [← hsw (-1)]; exact (h_c3 s0 s1 (-1) d hd).trans (le_max_left _ _)
    · rw [← hsw 1]; exact (h_c3 s0 s1 1 d hd).trans (le_max_right _ _)
  have h_c1 : ∀ (s0 b c d : ℝ), |b| ≤ 1 → |c| ≤ 1 → |d| ≤ 1 →
      f (matOffset4 A₀ s0 b c d) ≤ c1 s0 := by
    intro s0 b c d hb hc hd
    let B := A₀ + s0 • basisMat2 0 0 + c • basisMat2 1 0 + d • basisMat2 1 1
    have hsw : ∀ s : ℝ, matOffset4 A₀ s0 s c d = B + s • basisMat2 0 1 := by
      intro s; dsimp [matOffset4, B]; abel
    rw [hsw b]
    refine ((isConvex1D_coordSlice hf B 0 1).le_max_endpoints hb).trans (max_le ?_ ?_)
    · rw [← hsw (-1)]; exact (h_c2 s0 (-1) c d hc hd).trans (le_max_left _ _)
    · rw [← hsw 1]; exact (h_c2 s0 1 c d hc hd).trans (le_max_right _ _)
  have hup : ∀ {a b c d : ℝ}, |a| ≤ 1 → |b| ≤ 1 → |c| ≤ 1 → |d| ≤ 1 →
      f (matOffset4 A₀ a b c d) ≤ M_hi := by
    intro a b c d ha hb hc hd
    let B := A₀ + b • basisMat2 0 1 + c • basisMat2 1 0 + d • basisMat2 1 1
    have hsw : ∀ s : ℝ, matOffset4 A₀ s b c d = B + s • basisMat2 0 0 := by
      intro s; dsimp [matOffset4, B]; abel
    rw [hsw a]
    refine ((isConvex1D_coordSlice hf B 0 0).le_max_endpoints ha).trans (max_le ?_ ?_)
    · rw [← hsw (-1)]; exact (h_c1 (-1) b c d hb hc hd).trans (le_max_left _ _)
    · rw [← hsw 1]; exact (h_c1 1 b c d hb hc hd).trans (le_max_right _ _)
  let M_lo : ℝ := 16 * f A₀ - 15 * M_hi
  have hzero4 : matOffset4 A₀ 0 0 0 0 = A₀ := by
    dsimp [matOffset4]; simp only [zero_smul, add_zero]
  have hlo : ∀ {a b c d : ℝ}, |a| ≤ 1 → |b| ≤ 1 → |c| ≤ 1 → |d| ≤ 1 →
      M_lo ≤ f (matOffset4 A₀ a b c d) := by
    intro a b c d ha hb hc hd
    have z : |(0 : ℝ)| ≤ 1 := by norm_num
    have h1 := (isConvex1D_coordSlice hf A₀ 0 0).two_mul_zero_sub_le a
    have e1 : ∀ s, A₀ + s • basisMat2 0 0 = matOffset4 A₀ s 0 0 0 := by
      intro s; dsimp [matOffset4]; simp only [zero_smul, add_zero]
    rw [e1 0, e1 (-a), e1 a, hzero4] at h1
    have u1 : f (matOffset4 A₀ (-a) 0 0 0) ≤ M_hi := hup (by rwa [abs_neg]) z z z
    have h2 := (isConvex1D_coordSlice hf (A₀ + a • basisMat2 0 0) 0 1).two_mul_zero_sub_le b
    have e2 : ∀ s, A₀ + a • basisMat2 0 0 + s • basisMat2 0 1 = matOffset4 A₀ a s 0 0 := by
      intro s; dsimp [matOffset4]; simp only [zero_smul, add_zero]
    rw [e2 0, e2 (-b), e2 b] at h2
    have u2 : f (matOffset4 A₀ a (-b) 0 0) ≤ M_hi := hup ha (by rwa [abs_neg]) z z
    have h3 := (isConvex1D_coordSlice hf
      (A₀ + a • basisMat2 0 0 + b • basisMat2 0 1) 1 0).two_mul_zero_sub_le c
    have e3 : ∀ s, A₀ + a • basisMat2 0 0 + b • basisMat2 0 1 + s • basisMat2 1 0 =
        matOffset4 A₀ a b s 0 := by
      intro s; dsimp [matOffset4]; simp only [zero_smul, add_zero]
    rw [e3 0, e3 (-c), e3 c] at h3
    have u3 : f (matOffset4 A₀ a b (-c) 0) ≤ M_hi := hup ha hb (by rwa [abs_neg]) z
    have h4 := (isConvex1D_coordSlice hf
      (A₀ + a • basisMat2 0 0 + b • basisMat2 0 1 + c • basisMat2 1 0) 1 1).two_mul_zero_sub_le d
    have e4 : ∀ s, A₀ + a • basisMat2 0 0 + b • basisMat2 0 1 + c • basisMat2 1 0 +
        s • basisMat2 1 1 = matOffset4 A₀ a b c s := fun _ => rfl
    rw [e4 0, e4 (-d), e4 d] at h4
    have u4 : f (matOffset4 A₀ a b c (-d)) ≤ M_hi := hup ha hb hc (by rwa [abs_neg])
    dsimp [M_lo]
    linarith
  rw [Metric.continuousAt_iff]
  intro ε hε
  set L : ℝ := 2 * (M_hi - M_lo) + 1
  have hz1 : |(0 : ℝ)| ≤ 1 := by norm_num
  have hL_pos : 0 < L := by
    have h0_up := hup hz1 hz1 hz1 hz1
    have h0_lo := hlo hz1 hz1 hz1 hz1
    dsimp [L]; linarith
  refine ⟨min (1 / 2) (ε / (5 * L)), lt_min (by norm_num) (div_pos hε (by positivity)), ?_⟩
  intro M hM
  rw [dist_eq_norm] at hM
  have hX_half : ‖M - M₀‖ < 1 / 2 := lt_of_lt_of_le hM (min_le_left _ _)
  have hX_eps : ‖M - M₀‖ < ε / (5 * L) := lt_of_lt_of_le hM (min_le_right _ _)
  let X : Mat2 := Matrix.of M
  set a : ℝ := X 0 0 - A₀ 0 0
  set b : ℝ := X 0 1 - A₀ 0 1
  set c : ℝ := X 1 0 - A₀ 1 0
  set d : ℝ := X 1 1 - A₀ 1 1
  have hentry : ∀ i j : Fin 2, |X i j - A₀ i j| ≤ 1 / 2 ∧ |X i j - A₀ i j| < ε / (5 * L) := by
    intro i j
    have hle : |M i j - M₀ i j| ≤ ‖M - M₀‖ := by
      have h1 : ‖(M - M₀) i j‖ ≤ ‖(M - M₀) i‖ := norm_le_pi_norm ((M - M₀) i) j
      have h2 : ‖(M - M₀) i‖ ≤ ‖M - M₀‖ := norm_le_pi_norm (M - M₀) i
      simpa [Real.norm_eq_abs] using h1.trans h2
    exact ⟨hle.trans (le_of_lt hX_half), lt_of_le_of_lt hle hX_eps⟩
  have ha_half : |a| ≤ 1 / 2 := (hentry 0 0).1
  have hb_half : |b| ≤ 1 / 2 := (hentry 0 1).1
  have hc_half : |c| ≤ 1 / 2 := (hentry 1 0).1
  have hd_half : |d| ≤ 1 / 2 := (hentry 1 1).1
  have ha1 : |a| ≤ 1 := ha_half.trans (by norm_num)
  have hb1 : |b| ≤ 1 := hb_half.trans (by norm_num)
  have hc1 : |c| ≤ 1 := hc_half.trans (by norm_num)
  have hs1 : |f (matOffset4 A₀ a 0 0 0) - f (matOffset4 A₀ 0 0 0 0)| ≤
      2 * (M_hi - M_lo) * |a| := by
    have e1 : ∀ s, A₀ + s • basisMat2 0 0 = matOffset4 A₀ s 0 0 0 := by
      intro s; dsimp [matOffset4]; simp only [zero_smul, add_zero]
    have h := (isConvex1D_coordSlice hf A₀ 0 0).abs_sub_le_zero_of_bounds
      (M_lo := M_lo) (M_hi := M_hi)
      (fun z hz => by rw [e1 z]; exact ⟨hlo hz hz1 hz1 hz1, hup hz hz1 hz1 hz1⟩) ha_half
    rwa [e1 a, e1 0] at h
  have hs2 : |f (matOffset4 A₀ a b 0 0) - f (matOffset4 A₀ a 0 0 0)| ≤
      2 * (M_hi - M_lo) * |b| := by
    have e2 : ∀ s, A₀ + a • basisMat2 0 0 + s • basisMat2 0 1 = matOffset4 A₀ a s 0 0 := by
      intro s; dsimp [matOffset4]; simp only [zero_smul, add_zero]
    have h := (isConvex1D_coordSlice hf (A₀ + a • basisMat2 0 0) 0 1).abs_sub_le_zero_of_bounds
      (M_lo := M_lo) (M_hi := M_hi)
      (fun z hz => by rw [e2 z]; exact ⟨hlo ha1 hz hz1 hz1, hup ha1 hz hz1 hz1⟩) hb_half
    rwa [e2 b, e2 0] at h
  have hs3 : |f (matOffset4 A₀ a b c 0) - f (matOffset4 A₀ a b 0 0)| ≤
      2 * (M_hi - M_lo) * |c| := by
    have e3 : ∀ s, A₀ + a • basisMat2 0 0 + b • basisMat2 0 1 + s • basisMat2 1 0 =
        matOffset4 A₀ a b s 0 := by
      intro s; dsimp [matOffset4]; simp only [zero_smul, add_zero]
    have h := (isConvex1D_coordSlice hf
      (A₀ + a • basisMat2 0 0 + b • basisMat2 0 1) 1 0).abs_sub_le_zero_of_bounds
      (M_lo := M_lo) (M_hi := M_hi)
      (fun z hz => by rw [e3 z]; exact ⟨hlo ha1 hb1 hz hz1, hup ha1 hb1 hz hz1⟩) hc_half
    rwa [e3 c, e3 0] at h
  have hs4 : |f (matOffset4 A₀ a b c d) - f (matOffset4 A₀ a b c 0)| ≤
      2 * (M_hi - M_lo) * |d| := by
    have e4 : ∀ s, A₀ + a • basisMat2 0 0 + b • basisMat2 0 1 + c • basisMat2 1 0 +
        s • basisMat2 1 1 = matOffset4 A₀ a b c s := fun _ => rfl
    have h := (isConvex1D_coordSlice hf
      (A₀ + a • basisMat2 0 0 + b • basisMat2 0 1 + c • basisMat2 1 0) 1 1).abs_sub_le_zero_of_bounds
      (M_lo := M_lo) (M_hi := M_hi)
      (fun z hz => by rw [e4 z]; exact ⟨hlo ha1 hb1 hc1 hz, hup ha1 hb1 hc1 hz⟩) hd_half
    rwa [e4 d, e4 0] at h
  rw [Real.dist_eq]
  have hrew : f (Matrix.of M) - f (Matrix.of M₀) =
      f (matOffset4 A₀ a b c d) - f (matOffset4 A₀ 0 0 0 0) := by
    change f X - f A₀ = _
    rw [← matOffset4_eq_self A₀ X, hzero4]
  rw [hrew]
  have t1 := abs_sub_le (f (matOffset4 A₀ a b c d)) (f (matOffset4 A₀ a b c 0)) (f (matOffset4 A₀ 0 0 0 0))
  have t2 := abs_sub_le (f (matOffset4 A₀ a b c 0)) (f (matOffset4 A₀ a b 0 0)) (f (matOffset4 A₀ 0 0 0 0))
  have t3 := abs_sub_le (f (matOffset4 A₀ a b 0 0)) (f (matOffset4 A₀ a 0 0 0)) (f (matOffset4 A₀ 0 0 0 0))
  have hsum_L : 2 * (M_hi - M_lo) * (|a| + |b| + |c| + |d|) ≤
      L * (|a| + |b| + |c| + |d|) :=
    mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (by positivity)
  have hlt_sum : L * (|a| + |b| + |c| + |d|) < L * (4 * (ε / (5 * L))) :=
    mul_lt_mul_of_pos_left
      (by linarith [(hentry 0 0).2, (hentry 0 1).2, (hentry 1 0).2, (hentry 1 1).2]) hL_pos
  have h45 : L * (4 * (ε / (5 * L))) < ε := by
    have hne : L ≠ 0 := ne_of_gt hL_pos
    have heq : L * (4 * (ε / (5 * L))) = (4 / 5) * ε := by field_simp [hne]
    rw [heq]; linarith
  linarith

theorem continuous_diskMinorant : Continuous diskMinorant :=
  isRankOneConvex_diskMinorant.continuous

theorem continuous_diskBoundaryConvex : Continuous diskBoundaryConvex :=
  isRankOneConvex_diskBoundaryConvex.continuous

/-! ### Universal Periodic-to-Domain Quasiconvexity Transfer -/

/-- Every continuous periodic-quasiconvex function `f : ℝ^{2×2} → ℝ` on `[0, 1]²` is
Morrey-quasiconvex on arbitrary open sets `Ω ⊆ ℝ²` of finite positive Lebesgue measure. -/
theorem isMorreyQuasiconvex_of_isPeriodicQuasiconvex {f : Mat2 → ℝ}
    (hf_cont : Continuous f) (hf_per : IsPeriodicQuasiconvex f) :
    IsMorreyQuasiconvex f := by
  intro Ω A φ hopen hne0 hlt_top hφ hcs htsub
  -- Helper: `jacMat2 φ` vanishes outside `tsupport φ`
  have hjac_out : ∀ x ∉ tsupport φ, jacMat2 φ x = 0 := by
    intro x hx
    have hev : φ =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
      by_contra hne
      exact hy (subset_tsupport φ hne)
    ext i j
    have hevi : (fun y : Vec2 => φ y i) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
      hev.mono fun y hy => by simp [hy]
    simp [jacMat2, hevi.fderiv_eq]
  -- Enclose `tsupport φ` strictly inside `(-S/4, S/4)²` with `S ≥ 4`
  rcases hcs.isCompact.isBounded.subset_closedBall (0 : Vec2) with ⟨R, hsub_ball⟩
  set S : ℝ := 4 * (max R 0 + 1)
  have hS_pos : 0 < S := by dsimp [S]; linarith [le_max_right R 0]
  have hS_ne0 : S ≠ 0 := ne_of_gt hS_pos
  have hsub_quarter : ∀ x ∈ tsupport φ, ∀ k : Fin 2, |x k| < S / 4 := by
    intro x hx k
    have hnorm : ‖x‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hsub_ball hx
    have hxk : |x k| ≤ R := (norm_le_pi_norm x k).trans hnorm
    dsimp [S]
    linarith [le_max_left R 0]
  -- Affine rescaling `T y = S • (y - (1/2, 1/2))` mapping `(1/4, 3/4)²` onto `(-S/4, S/4)²`
  let halfVec : Vec2 := fun _ => (1 / 2 : ℝ)
  let T : Vec2 → Vec2 := fun y => S • (y - halfVec)
  have hT_c1 : ContDiff ℝ 1 T := by
    change ContDiff ℝ 1 ((fun _ : Vec2 => S) • (fun y : Vec2 => y - halfVec))
    exact contDiff_const.smul (contDiff_id.sub contDiff_const)
  let ψ₀ : Vec2 → Vec2 := fun y => S⁻¹ • φ (T y)
  have hψ₀_c1 : ContDiff ℝ 1 ψ₀ := by
    change ContDiff ℝ 1 ((fun _ : Vec2 => S⁻¹) • (φ ∘ T))
    exact contDiff_const.smul (hφ.comp hT_c1)
  have hψ₀_zero_outside : ∀ y : Vec2, (∃ k : Fin 2, ¬(1 / 4 < y k ∧ y k < 3 / 4)) → ψ₀ y = 0 := by
    rintro y ⟨k, hk⟩
    have habs : 1 / 4 ≤ |y k - 1 / 2| := by
      by_contra hlt
      rw [not_le, abs_lt] at hlt
      exact hk ⟨by linarith, by linarith⟩
    have hT_out : T y ∉ tsupport φ := by
      intro hmem
      have hlt := hsub_quarter (T y) hmem k
      have hTy : |T y k| = S * |y k - 1 / 2| := by
        dsimp [T, halfVec]
        rw [abs_mul, abs_of_pos hS_pos]
      rw [hTy] at hlt
      nlinarith
    have hφ0 : φ (T y) = 0 := by
      by_contra hne
      exact hT_out (subset_tsupport φ hne)
    simp [ψ₀, hφ0]
  -- `ℤ²`-periodic extension `ψ_per y = ψ₀ (Int.fract ∘ y)`
  let fractVec : Vec2 → Vec2 := fun y k => Int.fract (y k)
  let ψ_per : Vec2 → Vec2 := fun y => ψ₀ (fractVec y)
  have hψ_per_periodic : IsUnitPeriodic ψ_per := by
    intro y j
    dsimp [ψ_per]
    congr 1
    ext k
    dsimp [fractVec]
    by_cases hkj : k = j
    · subst hkj
      change Int.fract (y k + (Pi.single k (1 : ℝ) : Vec2) k) = Int.fract (y k)
      rw [Pi.single_eq_same, Int.fract_add_one]
    · change Int.fract (y k + (Pi.single j (1 : ℝ) : Vec2) k) = Int.fract (y k)
      rw [Pi.single_eq_of_ne hkj, add_zero]
  have hψ_per_c1 : ContDiff ℝ 1 ψ_per := by
    rw [contDiff_iff_contDiffAt]
    intro y₀
    by_cases hmid : ∀ k : Fin 2, (1 / 8 : ℝ) < fractVec y₀ k ∧ fractVec y₀ k < 7 / 8
    · -- `y₀` lies strictly inside the unit cell `∏_k (⌊y₀ k⌋, ⌊y₀ k⌋ + 1)`, where `⌊y k⌋` is constant
      let m : Fin 2 → ℤ := fun k => ⌊y₀ k⌋
      let U : Set Vec2 :=
        {y : Vec2 | ((m 0 : ℝ) < y 0 ∧ y 0 < (m 0 : ℝ) + 1) ∧
                    ((m 1 : ℝ) < y 1 ∧ y 1 < (m 1 : ℝ) + 1)}
      have hU_open : IsOpen U :=
        ((isOpen_lt continuous_const (continuous_apply 0)).inter
          (isOpen_lt (continuous_apply 0) continuous_const)).inter
        ((isOpen_lt continuous_const (continuous_apply 1)).inter
          (isOpen_lt (continuous_apply 1) continuous_const))
      have hy₀_U : y₀ ∈ U := by
        have h0 := hmid 0
        have h1 := hmid 1
        dsimp [fractVec] at h0 h1
        rw [Int.fract] at h0 h1
        dsimp [U, m]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      let mVec : Vec2 := fun k => (m k : ℝ)
      have hev : ψ_per =ᶠ[𝓝 y₀] (fun y => ψ₀ (y - mVec)) := by
        filter_upwards [hU_open.mem_nhds hy₀_U] with y hy
        dsimp [ψ_per]
        congr 1
        ext k
        have hk_bounds : (m k : ℝ) < y k ∧ y k < (m k : ℝ) + 1 := by
          fin_cases k
          · exact hy.1
          · exact hy.2
        have hfl : ⌊y k⌋ = m k :=
          Int.floor_eq_iff.mpr ⟨le_of_lt hk_bounds.1, hk_bounds.2⟩
        dsimp [fractVec, mVec]
        rw [Int.fract, hfl]
      have hc_shift : ContDiffAt ℝ 1 (fun y : Vec2 => ψ₀ (y - mVec)) y₀ :=
        (hψ₀_c1.comp (contDiff_id.sub contDiff_const)).contDiffAt
      exact hc_shift.congr_of_eventuallyEq hev
    · -- At least one coordinate of `y₀` is within `1/8` of `ℤ`, so `ψ_per` vanishes near `y₀`
      push Not at hmid
      rcases hmid with ⟨k, hk_edge⟩
      have hf0 : 0 ≤ Int.fract (y₀ k) := Int.fract_nonneg (y₀ k)
      have hf1 : Int.fract (y₀ k) < 1 := Int.fract_lt_one (y₀ k)
      let n : ℤ := if Int.fract (y₀ k) ≤ 1 / 8 then ⌊y₀ k⌋ else ⌊y₀ k⌋ + 1
      have hy₀_dist : |y₀ k - (n : ℝ)| < 1 / 5 := by
        by_cases hle : Int.fract (y₀ k) ≤ 1 / 8
        · simp only [n, hle, ↓reduceIte]
          rw [abs_lt]
          rw [Int.fract] at hf0 hle
          exact ⟨by linarith, by linarith⟩
        · simp only [n, hle, ↓reduceIte, Int.cast_add, Int.cast_one]
          have hge : 7 / 8 ≤ Int.fract (y₀ k) := hk_edge (lt_of_not_ge hle)
          rw [abs_lt]
          rw [Int.fract] at hge hf1
          exact ⟨by linarith, by linarith⟩
      let V : Set Vec2 := {y : Vec2 | |y k - (n : ℝ)| < 1 / 5}
      have hV_open : IsOpen V :=
        isOpen_lt (continuous_abs.comp ((continuous_apply k).sub continuous_const)) continuous_const
      have hev0 : ψ_per =ᶠ[𝓝 y₀] 0 := by
        filter_upwards [hV_open.mem_nhds hy₀_dist] with y hy
        apply hψ₀_zero_outside
        refine ⟨k, ?_⟩
        dsimp [V] at hy
        rw [abs_lt] at hy
        rcases le_or_gt (n : ℝ) (y k) with hny | hyn
        · have hfl : ⌊y k⌋ = n := Int.floor_eq_iff.mpr ⟨hny, by linarith⟩
          dsimp [fractVec]; rw [Int.fract, hfl]; intro h; linarith [h.1]
        · have hfl : ⌊y k⌋ = n - 1 := by
            rw [Int.floor_eq_iff, Int.cast_sub, Int.cast_one]
            exact ⟨by linarith, by linarith⟩
          dsimp [fractVec]; rw [Int.fract, hfl, Int.cast_sub, Int.cast_one]; intro h; linarith [h.2]
      exact (contDiff_const (c := (0 : Vec2))).contDiffAt.congr_of_eventuallyEq hev0
  -- Compute `jacMat2 ψ_per y = jacMat2 φ (T y)` on `openUnitSquare`
  have hjac_open : ∀ y ∈ openUnitSquare, jacMat2 ψ_per y = jacMat2 φ (T y) := by
    intro y hy
    have hev : ψ_per =ᶠ[𝓝 y] ψ₀ := by
      filter_upwards [isOpen_openUnitSquare.mem_nhds hy] with z hz
      dsimp [ψ_per]
      congr 1
      ext k
      have hzk : z k ∈ Set.Ioo (0 : ℝ) 1 := hz k (Set.mem_univ k)
      have hfl : ⌊z k⌋ = 0 :=
        Int.floor_eq_iff.mpr ⟨by simpa using le_of_lt hzk.1, by simpa using hzk.2⟩
      dsimp [fractVec]
      rw [Int.fract, hfl, Int.cast_zero, sub_zero]
    ext i j
    have hevi : (fun z : Vec2 => ψ_per z i) =ᶠ[𝓝 y] (fun z : Vec2 => ψ₀ z i) :=
      hev.mono fun z hz => congrFun hz i
    dsimp only [jacMat2, Matrix.of_apply]
    rw [hevi.fderiv_eq]
    have hT_fderiv : HasFDerivAt T (S • ContinuousLinearMap.id ℝ Vec2) y := by
      have hsub := ((hasFDerivAt_id (𝕜 := ℝ) y).sub (hasFDerivAt_const (𝕜 := ℝ) halfVec y)).const_smul S
      rw [sub_zero] at hsub
      exact hsub
    have hφi_diff : DifferentiableAt ℝ (fun w : Vec2 => φ w i) (T y) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).differentiableAt).comp
        (T y) ((hφ.differentiable one_ne_zero) (T y))
    have hcomp : HasFDerivAt (fun z : Vec2 => S⁻¹ * φ (T z) i)
        (S⁻¹ • ((fderiv ℝ (fun w : Vec2 => φ w i) (T y)).comp
          (S • ContinuousLinearMap.id ℝ Vec2))) y :=
      (hφi_diff.hasFDerivAt.comp y hT_fderiv).const_smul S⁻¹
    change fderiv ℝ (fun z : Vec2 => S⁻¹ * φ (T z) i) y (Pi.single j 1) = _
    rw [hcomp.fderiv]
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    field_simp [hS_ne0]
  -- Relate the periodic integral over `unitSquare` to the domain integral over `Ω`
  let G : Vec2 → ℝ := fun x => f (A + jacMat2 φ x) - f A
  have hG_cont : Continuous G :=
    (hf_cont.comp (continuous_const.add (continuous_jacMat2 hφ))).sub continuous_const
  have hG_out : ∀ x ∉ tsupport φ, G x = 0 := by
    intro x hx
    dsimp [G]
    rw [hjac_out x hx, add_zero, sub_self]
  have hG_cs : HasCompactSupport G := by
    apply HasCompactSupport.of_support_subset_isCompact hcs
    intro x hx
    by_contra hnot
    exact hx (hG_out x hnot)
  have hG_int : Integrable G := hG_cont.integrable_of_hasCompactSupport hG_cs
  have hunit_cpt : IsCompact unitSquare := by
    have heq : unitSquare = Set.Icc (0 : Vec2) (fun _ => (1 : ℝ)) := by
      ext x; exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩
    rw [heq]; exact isCompact_Icc
  have hper_ineq := hf_per A ψ_per hψ_per_c1 hψ_per_periodic
  have hper_diff_nn : 0 ≤ ∫ y in unitSquare, (f (A + jacMat2 ψ_per y) - f A) := by
    have hf_int : IntegrableOn (fun y => f (A + jacMat2 ψ_per y)) unitSquare :=
      (hf_cont.comp (continuous_const.add (continuous_jacMat2 hψ_per_c1))).continuousOn.integrableOn_compact
        hunit_cpt
    have hc_int : IntegrableOn (fun _ : Vec2 => f A) unitSquare :=
      integrableOn_const (hs := by rw [volume_unitSquare]; exact ENNReal.one_ne_top)
    rw [integral_sub hf_int hc_int, setIntegral_const, Measure.real_def, volume_unitSquare,
      ENNReal.toReal_one, one_smul]
    linarith
  -- Restrict from `unitSquare` to `openUnitSquare` (same measure `1`)
  have hsub_open : openUnitSquare ⊆ unitSquare := by
    intro y hy k
    have hyk : y k ∈ Set.Ioo (0 : ℝ) 1 := hy k (Set.mem_univ k)
    exact ⟨le_of_lt hyk.1, le_of_lt hyk.2⟩
  have hae_eq : openUnitSquare =ᵐ[volume] unitSquare :=
    MeasureTheory.ae_eq_of_subset_of_measure_ge hsub_open
      (by rw [volume_openUnitSquare, volume_unitSquare])
      isOpen_openUnitSquare.measurableSet.nullMeasurableSet
      (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)
  have heq_open : (∫ y in unitSquare, (f (A + jacMat2 ψ_per y) - f A)) =
      ∫ y in openUnitSquare, G (T y) := by
    rw [← MeasureTheory.setIntegral_congr_set hae_eq]
    refine setIntegral_congr_fun isOpen_openUnitSquare.measurableSet fun y hy => ?_
    dsimp [G]
    rw [hjac_open y hy]
  -- Extend from `openUnitSquare` to `ℝ²` (since `G (T y) = 0` outside `openUnitSquare`)
  have heq_univ : (∫ y in openUnitSquare, G (T y)) = ∫ y : Vec2, G (T y) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    apply hG_out (T y)
    intro hmem
    apply hy
    intro k _
    have hlt := hsub_quarter (T y) hmem k
    have hTy : |T y k| = S * |y k - 1 / 2| := by
      dsimp [T, halfVec]; rw [abs_mul, abs_of_pos hS_pos]
    rw [hTy] at hlt
    have hk_abs : |y k - 1 / 2| < 1 / 4 := by nlinarith
    rw [abs_lt] at hk_abs
    change (0 : ℝ) < y k ∧ y k < 1
    exact ⟨by linarith, by linarith⟩
  -- Compute `∫ y : Vec2, G (T y) = S⁻² * ∫ x : Vec2, G x`
  have hchg_univ : (∫ y : Vec2, G (T y)) = (S ^ 2)⁻¹ * ∫ x : Vec2, G x := by
    have htr : (∫ y : Vec2, G (T y)) = ∫ z : Vec2, G (S • z) := by
      change (∫ y : Vec2, G (S • (y + (-halfVec)))) = _
      exact integral_add_right_eq_self (fun z : Vec2 => G (S • z)) (-halfVec)
    rw [htr, Measure.integral_comp_smul_of_nonneg volume G S (hR := le_of_lt hS_pos)]
    have hfin : Module.finrank ℝ Vec2 = 2 := by simp [Vec2]
    rw [hfin, smul_eq_mul]
  -- Connect `∫ x : Vec2, G x` to `∫ x in Ω, G x`
  have heq_Ω : (∫ x in Ω, G x) = ∫ x : Vec2, G x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    exact hG_out x (fun hmem => hx (htsub hmem))
  rw [heq_open, heq_univ, hchg_univ, ← heq_Ω] at hper_diff_nn
  have hΩ_nn : 0 ≤ ∫ x in Ω, G x := by
    have hmul := mul_nonneg (sq_nonneg S) hper_diff_nn
    rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hS_ne0), one_mul] at hmul
  have hf_Ω_int : IntegrableOn (fun x => f (A + jacMat2 φ x)) Ω := by
    have hc : IntegrableOn (fun _ : Vec2 => f A) Ω := integrableOn_const (hs := hlt_top)
    convert hG_int.integrableOn.add hc using 1
    ext x; dsimp [G]; ring
  have hc_Ω_int : IntegrableOn (fun _ : Vec2 => f A) Ω := integrableOn_const (hs := hlt_top)
  have hsub_Ω : (∫ x in Ω, G x) = (∫ x in Ω, f (A + jacMat2 φ x)) - (volume Ω).toReal * f A := by
    dsimp [G]
    rw [integral_sub hf_Ω_int hc_Ω_int, setIntegral_const, Measure.real_def, smul_eq_mul]
  linarith

/-- Equivalence reduction: proving `MorreyTwoByTwoPeriodicConjecture` on `[0, 1]²` immediately
establishes Morrey's zero-boundary `MorreyTwoByTwoConjecture` on arbitrary open domains. -/
theorem morreyTwoByTwoConjecture_of_periodic
    (hper : MorreyTwoByTwoPeriodicConjecture) :
    MorreyTwoByTwoConjecture := by
  intro f hf
  exact isMorreyQuasiconvex_of_isPeriodicQuasiconvex hf.continuous (hper hf)

end TruthMines.MorreyTwoByTwo
