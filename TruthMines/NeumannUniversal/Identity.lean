import TruthMines.NeumannUniversal.Scalar
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A commutator identity for occupied plane waves

An abstract Neumann form domain `V` maps to `L²` by `J`, with weak derivatives `D a` and
coordinate multiplications `X a`. Every rule in `WaveModel` holds for restrictions of smooth
functions to a bounded set, with no boundary condition. For plane waves split by the low
eigenfunctions, the imaginary part of the shifted form between a coordinate multiple of the low
part and the high part is given exactly in terms of low modes. Cauchy-Schwarz for the form on the
high space then gives an inequality at each frequency.
-/

open scoped InnerProductSpace ComplexConjugate

noncomputable section
namespace TruthMines.NeumannUniversal

/-- Frequency and physical space. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- The algebra of weak derivatives, bounded coordinates and normalized plane waves. -/
structure WaveModel (n : ℕ) (V L : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] where
  J : V →ₗ[ℂ] L
  D : Fin n → V →ₗ[ℂ] L
  X : Fin n → V →ₗ[ℂ] V
  x : Fin n → L →ₗ[ℂ] L
  x_symm : ∀ a g h, ⟪x a g, h⟫_ℂ = ⟪g, x a h⟫_ℂ
  J_X : ∀ a v, J (X a v) = x a (J v)
  D_X : ∀ a b v, D b (X a v) = x a (D b v) + if b = a then J v else 0
  W : Space n → V
  D_W : ∀ a ξ, D a (W ξ) = (Complex.I * (ξ a : ℂ)) • J (W ξ)
  norm_W : ∀ ξ, ‖J (W ξ)‖ = 1

namespace WaveModel

variable (M : WaveModel n V L)

/-- The energy form shifted by the level one. -/
def B (v w : V) : ℂ := (∑ a, ⟪M.D a v, M.D a w⟫_ℂ) - ⟪M.J v, M.J w⟫_ℂ

lemma B_sub_left (u v w : V) : M.B (u - v) w = M.B u w - M.B v w := by
  simp only [B, map_sub, inner_sub_left, Finset.sum_sub_distrib]; ring

lemma B_sub_right (u v w : V) : M.B u (v - w) = M.B u v - M.B u w := by
  simp only [B, map_sub, inner_sub_right, Finset.sum_sub_distrib]; ring

lemma B_add_left (u v w : V) : M.B (u + v) w = M.B u w + M.B v w := by
  simp only [B, map_add, inner_add_left, Finset.sum_add_distrib]; ring

lemma B_add_right (u v w : V) : M.B u (v + w) = M.B u v + M.B u w := by
  simp only [B, map_add, inner_add_right, Finset.sum_add_distrib]; ring

lemma B_smul_left (c : ℂ) (v w : V) : M.B (c • v) w = conj c * M.B v w := by
  simp only [B, map_smul, inner_smul_left, ← Finset.mul_sum]; ring

lemma B_smul_right (c : ℂ) (v w : V) : M.B v (c • w) = c * M.B v w := by
  simp only [B, map_smul, inner_smul_right, ← Finset.mul_sum]; ring

lemma B_conj (v w : V) : conj (M.B v w) = M.B w v := by
  simp only [B, map_sub, map_sum, inner_conj_symm]

lemma B_sum_left {ι : Type*} (s : Finset ι) (f : ι → V) (w : V) :
    M.B (∑ i ∈ s, f i) w = ∑ i ∈ s, M.B (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [B]
  | insert i s hi ih => rw [Finset.sum_insert hi, B_add_left, ih, Finset.sum_insert hi]

/-- Finitely many low eigenfunctions, with the form nonnegative off their span. -/
structure LowModes (N : ℕ) where
  φ : Fin N → V
  μ : Fin N → ℝ
  orth : ∀ i j, ⟪M.J (φ i), M.J (φ j)⟫_ℂ = if i = j then 1 else 0
  eig : ∀ j v, ∑ a, ⟪M.D a (φ j), M.D a v⟫_ℂ = (μ j : ℂ) * ⟪M.J (φ j), M.J v⟫_ℂ
  lt : ∀ j, μ j < 1
  high : ∀ w, (∀ j, ⟪M.J (φ j), M.J w⟫_ℂ = 0) → 0 ≤ (M.B w w).re

namespace LowModes

variable {M} {N : ℕ} (K : M.LowModes N)

lemma mu_nonneg (j : Fin N) : 0 ≤ K.μ j := by
  have h := K.eig j (K.φ j)
  rw [K.orth, ite_eq_left rfl, mul_one] at h
  have h2 := congrArg Complex.re h
  simp only [Complex.re_sum, Complex.ofReal_re] at h2
  rw [← h2]
  exact Finset.sum_nonneg fun a _ => inner_self_nonneg (𝕜 := ℂ)

/-- Coefficient in the low space. -/
def coef (j : Fin N) (v : V) : ℂ := ⟪M.J (K.φ j), M.J v⟫_ℂ

/-- Projection to the low space. -/
def proj (v : V) : V := ∑ j, K.coef j v • K.φ j

lemma J_proj (v : V) : M.J (K.proj v) = ∑ j, K.coef j v • M.J (K.φ j) := by
  simp [proj, map_sum, map_smul]

lemma inner_J_proj (v : V) (g : L) :
    ⟪M.J (K.proj v), g⟫_ℂ = ∑ j, conj (K.coef j v) * ⟪M.J (K.φ j), g⟫_ℂ := by
  rw [J_proj, sum_inner]; simp [inner_smul_left]

lemma coef_proj (j : Fin N) (v : V) : K.coef j (K.proj v) = K.coef j v := by
  rw [coef, J_proj, inner_sum]
  simp [inner_smul_right, K.orth]

lemma coef_high (j : Fin N) (v : V) : K.coef j (v - K.proj v) = 0 := by
  have h : K.coef j (v - K.proj v) = K.coef j v - K.coef j (K.proj v) := by
    simp [coef, inner_sub_right]
  rw [h, coef_proj, sub_self]

lemma energy_proj (v y : V) : ∑ a, ⟪M.D a (K.proj v), M.D a y⟫_ℂ =
    ∑ j, conj (K.coef j v) * ((K.μ j : ℂ) * ⟪M.J (K.φ j), M.J y⟫_ℂ) := by
  have h : ∀ a, ⟪M.D a (K.proj v), M.D a y⟫_ℂ =
      ∑ j, conj (K.coef j v) * ⟪M.D a (K.φ j), M.D a y⟫_ℂ := fun a => by
    simp [proj, map_sum, map_smul, sum_inner, inner_smul_left]
  simp_rw [h]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, K.eig]

lemma B_proj_left (v w : V) :
    M.B (K.proj v) w = -∑ j, conj (K.coef j v) * (((1 - K.μ j : ℝ) : ℂ) * K.coef j w) := by
  rw [B, energy_proj, inner_J_proj, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [coef]; push_cast; ring

lemma B_proj_high (v w : V) (hw : ∀ j, K.coef j w = 0) : M.B (K.proj v) w = 0 := by
  rw [B_proj_left]; simp [hw]

lemma norm_J_proj (v : V) : ‖M.J (K.proj v)‖ ^ 2 = ∑ j, ‖K.coef j v‖ ^ 2 := by
  have h : ((‖M.J (K.proj v)‖ ^ 2 : ℝ) : ℂ) = ((∑ j, ‖K.coef j v‖ ^ 2 : ℝ) : ℂ) := by
    have h1 := K.inner_J_proj v (M.J (K.proj v))
    rw [inner_self_eq_norm_sq_to_K] at h1
    push_cast
    rw [show ((‖M.J (K.proj v)‖ : ℝ) : ℂ) ^ 2 = _ from h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    change conj (K.coef j v) * K.coef j (K.proj v) = _
    rw [coef_proj, Complex.conj_mul']
  exact_mod_cast h

/-- Splitting the form between low and high parts. -/
lemma B_split (v : V) :
    (M.B v v).re = -(∑ j, (1 - K.μ j) * ‖K.coef j v‖ ^ 2) +
      (M.B (v - K.proj v) (v - K.proj v)).re := by
  have h1 : M.B v v = M.B (K.proj v) v + M.B (v - K.proj v) v := by
    rw [← B_add_left]; simp
  have h2 : M.B (v - K.proj v) v = M.B (v - K.proj v) (v - K.proj v) := by
    rw [B_sub_right, ← M.B_conj (K.proj v), K.B_proj_high v _ fun j => K.coef_high j v]
    simp
  rw [h1, h2, Complex.add_re]
  congr 1
  rw [B_proj_left, Complex.neg_re, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show conj (K.coef j v) * (((1 - K.μ j : ℝ) : ℂ) * K.coef j v) =
    ((1 - K.μ j : ℝ) : ℂ) * (conj (K.coef j v) * K.coef j v) by ring, Complex.conj_mul']
  norm_cast

variable (ξ : Space n)

/-- Low part of the plane wave. -/
def low : V := K.proj (M.W ξ)
/-- High part of the plane wave. -/
def hi : V := M.W ξ - K.proj (M.W ξ)
/-- High part of a coordinate multiple of the low part. -/
def pos (a : Fin n) : V := M.X a (K.low ξ) - K.proj (M.X a (K.low ξ))

/-- Occupied mass. -/
def mass : ℝ := ∑ j, ‖K.coef j (M.W ξ)‖ ^ 2
/-- Occupied energy. -/
def energy : ℝ := ∑ j, K.μ j * ‖K.coef j (M.W ξ)‖ ^ 2
/-- The `a`-derivative of `mass - energy`, written with the coordinate matrix. -/
def slope (a : Fin n) : ℝ :=
  -2 * (∑ j, conj (K.coef j (M.W ξ)) *
    (((1 - K.μ j : ℝ) : ℂ) * ⟪M.J (K.φ j), M.x a (M.J (M.W ξ))⟫_ℂ)).im

lemma form_coordinate_wave (a : Fin n) (v : V) :
    M.B (M.X a v) (M.W ξ) = Complex.I * (ξ a : ℂ) * ⟪M.J v, M.J (M.W ξ)⟫_ℂ +
      ((∑ b, ⟪M.D b v, M.D b (M.X a (M.W ξ))⟫_ℂ) - ⟪M.D a v, M.J (M.W ξ)⟫_ℂ) -
      ⟪M.J v, M.x a (M.J (M.W ξ))⟫_ℂ := by
  have h1 : ∑ b, ⟪M.D b (M.X a v), M.D b (M.W ξ)⟫_ℂ =
      (∑ b, ⟪M.D b v, M.x a (M.D b (M.W ξ))⟫_ℂ) + ⟪M.J v, M.D a (M.W ξ)⟫_ℂ := by
    simp_rw [M.D_X, inner_add_left, M.x_symm, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have h2 : ∑ b, ⟪M.D b v, M.D b (M.X a (M.W ξ))⟫_ℂ =
      (∑ b, ⟪M.D b v, M.x a (M.D b (M.W ξ))⟫_ℂ) + ⟪M.D a v, M.J (M.W ξ)⟫_ℂ := by
    simp_rw [M.D_X, inner_add_right, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [B, h1, h2, M.J_X, M.x_symm, M.D_W, inner_smul_right]
  ring

lemma form_coordinate_self (a : Fin n) (v : V) :
    (M.B (M.X a v) v).im = (⟪M.J v, M.D a v⟫_ℂ).im := by
  have hreal : ∀ g : L, (⟪M.x a g, g⟫_ℂ).im = 0 := fun g => by
    have h := inner_conj_symm (𝕜 := ℂ) (M.x a g) g
    rw [← M.x_symm] at h
    exact Complex.conj_eq_iff_im.mp h
  have h1 : ∑ b, ⟪M.D b (M.X a v), M.D b v⟫_ℂ =
      (∑ b, ⟪M.x a (M.D b v), M.D b v⟫_ℂ) + ⟪M.J v, M.D a v⟫_ℂ := by
    simp_rw [M.D_X, inner_add_left, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [B, h1, M.J_X, Complex.sub_im, Complex.add_im, Complex.im_sum, hreal]
  simp [hreal]

lemma inner_low_wave : ⟪M.J (K.low ξ), M.J (M.W ξ)⟫_ℂ = (K.mass ξ : ℂ) := by
  rw [low, inner_J_proj, mass]
  push_cast
  exact Finset.sum_congr rfl fun j _ => Complex.conj_mul' _

/-- The commutator identity. -/
theorem coordinate_identity (a : Fin n) :
    (M.B (K.pos ξ a) (K.hi ξ)).im = ξ a * K.mass ξ + K.slope ξ a / 2 -
      (⟪M.D a (K.low ξ), M.J (M.W ξ)⟫_ℂ).im - (⟪M.J (K.low ξ), M.D a (K.low ξ)⟫_ℂ).im := by
  have h0 : M.B (K.pos ξ a) (K.hi ξ) =
      M.B (M.X a (K.low ξ)) (M.W ξ) - M.B (M.X a (K.low ξ)) (K.low ξ) := by
    rw [pos, B_sub_left, K.B_proj_high _ (K.hi ξ) fun j => K.coef_high j _, sub_zero, hi,
      B_sub_right]
    rfl
  have h1 : (∑ b, ⟪M.D b (K.low ξ), M.D b (M.X a (M.W ξ))⟫_ℂ) -
      ⟪M.J (K.low ξ), M.x a (M.J (M.W ξ))⟫_ℂ =
      -∑ j, conj (K.coef j (M.W ξ)) *
        (((1 - K.μ j : ℝ) : ℂ) * ⟪M.J (K.φ j), M.x a (M.J (M.W ξ))⟫_ℂ) := by
    rw [low, energy_proj, inner_J_proj, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [M.J_X]; push_cast; ring
  have h2 : M.B (M.X a (K.low ξ)) (M.W ξ) = Complex.I * (ξ a : ℂ) * (K.mass ξ : ℂ) -
      ⟪M.D a (K.low ξ), M.J (M.W ξ)⟫_ℂ -
      ∑ j, conj (K.coef j (M.W ξ)) *
        (((1 - K.μ j : ℝ) : ℂ) * ⟪M.J (K.φ j), M.x a (M.J (M.W ξ))⟫_ℂ) := by
    rw [form_coordinate_wave, inner_low_wave]
    linear_combination h1
  have h3 : (Complex.I * (ξ a : ℂ) * (K.mass ξ : ℂ)).im = ξ a * K.mass ξ := by
    simp [Complex.mul_im, Complex.mul_re]
  rw [h0, h2, Complex.sub_im, Complex.sub_im, Complex.sub_im, h3, form_coordinate_self, slope]
  ring

end LowModes
end WaveModel
end TruthMines.NeumannUniversal
