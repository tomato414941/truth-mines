import TruthMines.NeumannUniversal.Identity

/-!
# Pointwise estimate and coordinate budget

The commutator identity and positivity of the form on the high space give a scalar inequality at
every frequency. The only quadratic term is the total form of the high coordinate vectors, whose
trace over the low eigenfunctions is at most their number in each direction.
-/

open scoped InnerProductSpace ComplexConjugate

noncomputable section
namespace TruthMines.NeumannUniversal

variable {n : ℕ} {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- Two orthogonal pairings with one vector. -/
lemma orthogonal_pairing (p q h : L) (hpq : ⟪p, q⟫_ℂ = 0) :
    (⟪h, q⟫_ℂ).im ^ 2 * ‖p‖ ^ 2 ≤ (‖h‖ ^ 2 * ‖p‖ ^ 2 - (⟪h, p⟫_ℂ).im ^ 2) * ‖q‖ ^ 2 := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have hf : 0 < ‖p‖ ^ 2 := by positivity
  set f := ‖p‖ ^ 2 with hfdef
  set g : L := (f : ℂ) • h - ⟪p, h⟫_ℂ • p with hg
  have h1 : ⟪g, q⟫_ℂ = (f : ℂ) * ⟪h, q⟫_ℂ := by
    rw [hg, inner_sub_left, inner_smul_left, inner_smul_left, hpq]; simp
  have h2 : ‖g‖ ^ 2 = f * (f * ‖h‖ ^ 2 - ‖⟪h, p⟫_ℂ‖ ^ 2) := by
    rw [hg, @norm_sub_sq ℂ, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
      norm_inner_symm p h, ← inner_conj_symm p h]
    have h3 : conj (f : ℂ) * (conj ⟪h, p⟫_ℂ * ⟪h, p⟫_ℂ) = ((f * ‖⟪h, p⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', Complex.conj_ofReal]; push_cast; ring
    rw [h3, Complex.norm_real, Real.norm_of_nonneg hf.le]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    rw [mul_pow, mul_pow, ← hfdef]; ring
  have h4 : f * |(⟪h, q⟫_ℂ).im| ≤ ‖g‖ * ‖q‖ := by
    calc f * |(⟪h, q⟫_ℂ).im| ≤ f * ‖⟪h, q⟫_ℂ‖ := by gcongr; exact Complex.abs_im_le_norm _
      _ = ‖⟪g, q⟫_ℂ‖ := by rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hf.le]
      _ ≤ _ := norm_inner_le_norm _ _
  have h5 : f ^ 2 * (⟪h, q⟫_ℂ).im ^ 2 ≤ f * (f * ‖h‖ ^ 2 - ‖⟪h, p⟫_ℂ‖ ^ 2) * ‖q‖ ^ 2 := by
    rw [← h2, ← sq_abs (⟪h, q⟫_ℂ).im, ← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h4 2
  have h6 : (⟪h, p⟫_ℂ).im ^ 2 ≤ ‖⟪h, p⟫_ℂ‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
  have h7 : f * ((⟪h, q⟫_ℂ).im ^ 2 * f) ≤
      f * ((‖h‖ ^ 2 * f - (⟪h, p⟫_ℂ).im ^ 2) * ‖q‖ ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_right h6 (by positivity : 0 ≤ f * ‖q‖ ^ 2)]
  exact le_of_mul_le_mul_left h7 hf

namespace WaveModel.LowModes

variable {M : WaveModel n V L} {N : ℕ} (K : M.LowModes N) (ξ : Space n)

lemma energy_nonneg : 0 ≤ K.energy ξ :=
  Finset.sum_nonneg fun j _ => mul_nonneg (K.mu_nonneg j) (sq_nonneg _)

lemma energy_le_mass : K.energy ξ ≤ K.mass ξ :=
  Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (sq_nonneg _) (K.lt j).le

lemma norm_low : ‖M.J (K.low ξ)‖ ^ 2 = K.mass ξ := K.norm_J_proj _

lemma energy_wave : ∑ a, ⟪M.D a (K.low ξ), M.D a (M.W ξ)⟫_ℂ = (K.energy ξ : ℂ) := by
  rw [low, energy_proj, energy]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  change conj (K.coef j (M.W ξ)) * ((K.μ j : ℂ) * K.coef j (M.W ξ)) = _
  rw [mul_left_comm, Complex.conj_mul']

lemma energy_low : ∑ a, ‖M.D a (K.low ξ)‖ ^ 2 = K.energy ξ := by
  have h : ∑ a, ⟪M.D a (K.low ξ), M.D a (K.low ξ)⟫_ℂ = (K.energy ξ : ℂ) := by
    rw [low, energy_proj, energy]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    change conj (K.coef j (M.W ξ)) * ((K.μ j : ℂ) * K.coef j (K.proj (M.W ξ))) = _
    rw [coef_proj, mul_left_comm, Complex.conj_mul']
  have h2 := congrArg Complex.re h
  rw [Complex.re_sum, Complex.ofReal_re] at h2
  rw [← h2]
  exact Finset.sum_congr rfl fun a _ => (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

lemma low_orth_hi : ⟪M.J (K.low ξ), M.J (K.hi ξ)⟫_ℂ = 0 := by
  rw [low, inner_J_proj]
  refine Finset.sum_eq_zero fun j _ => ?_
  change _ * K.coef j (M.W ξ - K.proj (M.W ξ)) = 0
  rw [coef_high, mul_zero]

lemma norm_hi : ‖M.J (K.hi ξ)‖ ^ 2 = 1 - K.mass ξ := by
  have h : M.J (M.W ξ) = M.J (K.low ξ) + M.J (K.hi ξ) := by simp [low, hi]
  have h2 := congrArg (fun g => ‖g‖ ^ 2) h
  rw [M.norm_W, @norm_add_sq ℂ, low_orth_hi, norm_low] at h2
  simp only [map_zero, mul_zero, add_zero, one_pow] at h2
  linarith

lemma form_wave : (M.B (M.W ξ) (M.W ξ)).re = ‖ξ‖ ^ 2 - 1 := by
  have h : ∀ a, ⟪M.D a (M.W ξ), M.D a (M.W ξ)⟫_ℂ = ((ξ a ^ 2 : ℝ) : ℂ) := fun a => by
    rw [inner_self_eq_norm_sq_to_K, M.D_W, norm_smul, M.norm_W]
    simp [← Complex.ofReal_pow]
  rw [B, Finset.sum_congr rfl fun a _ => h a, inner_self_eq_norm_sq_to_K, M.norm_W,
    EuclideanSpace.real_norm_sq_eq]
  simp only [Complex.sub_re, Complex.re_sum, Complex.ofReal_re]
  norm_num

lemma mass_sub_energy : K.mass ξ - K.energy ξ = ∑ j, (1 - K.μ j) * ‖K.coef j (M.W ξ)‖ ^ 2 := by
  rw [mass, energy, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma form_hi : (M.B (K.hi ξ) (K.hi ξ)).re = K.mass ξ - K.energy ξ - 1 + ‖ξ‖ ^ 2 := by
  have h := K.B_split (M.W ξ)
  rw [form_wave, ← mass_sub_energy] at h
  change (M.B (M.W ξ - K.proj (M.W ξ)) (M.W ξ - K.proj (M.W ξ))).re = _
  linarith

lemma form_hi_nonneg : 0 ≤ K.mass ξ - K.energy ξ - 1 + ‖ξ‖ ^ 2 := by
  rw [← form_hi]; exact K.high _ fun j => K.coef_high j _

/-- Radial derivative of the low part. -/
def radial : L := ∑ a, (ξ a : ℂ) • M.D a (K.low ξ)

/-- Momentum pairing between the low and high parts. -/
def transport : ℝ := -(⟪K.radial ξ, M.J (K.hi ξ)⟫_ℂ).im

lemma radial_inner (g : L) :
    (⟪K.radial ξ, g⟫_ℂ).im = ∑ a, ξ a * (⟪M.D a (K.low ξ), g⟫_ℂ).im := by
  rw [radial, sum_inner, Complex.im_sum]
  exact Finset.sum_congr rfl fun a _ => by
    rw [inner_smul_left, Complex.conj_ofReal, Complex.im_ofReal_mul]

lemma radial_wave : (⟪K.radial ξ, M.J (M.W ξ)⟫_ℂ).im = -K.energy ξ := by
  have h := congrArg Complex.re (K.energy_wave ξ)
  simp only [M.D_W, inner_smul_right, Complex.re_sum, Complex.ofReal_re] at h
  rw [radial_inner, ← h, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => by simp [Complex.mul_re, Complex.mul_im]

lemma transport_sub : K.transport ξ - K.energy ξ = (⟪K.radial ξ, M.J (K.low ξ)⟫_ℂ).im := by
  have h : M.J (K.hi ξ) = M.J (M.W ξ) - M.J (K.low ξ) := by simp [low, hi]
  rw [transport, h, inner_sub_right, Complex.sub_im, radial_wave]; ring

lemma norm_radial : ‖K.radial ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 * K.energy ξ := by
  have h : ‖K.radial ξ‖ ≤ ∑ a, |ξ a| * ‖M.D a (K.low ξ)‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun a _ => by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  calc ‖K.radial ξ‖ ^ 2 ≤ (∑ a, |ξ a| * ‖M.D a (K.low ξ)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ ≤ (∑ a, |ξ a| ^ 2) * ∑ a, ‖M.D a (K.low ξ)‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [energy_low, EuclideanSpace.real_norm_sq_eq]; simp

lemma transport_cap :
    (K.transport ξ - K.energy ξ) ^ 2 ≤ ‖ξ‖ ^ 2 * K.energy ξ * K.mass ξ := by
  rw [transport_sub, ← sq_abs]
  calc |(⟪K.radial ξ, M.J (K.low ξ)⟫_ℂ).im| ^ 2
      ≤ (‖K.radial ξ‖ * ‖M.J (K.low ξ)‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _)
        ((Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)) 2
    _ = ‖K.radial ξ‖ ^ 2 * K.mass ξ := by rw [mul_pow, norm_low]
    _ ≤ _ := mul_le_mul_of_nonneg_right (K.norm_radial ξ) (by rw [← norm_low]; positivity)

lemma transport_pair : K.transport ξ ^ 2 * K.mass ξ ≤
    (‖ξ‖ ^ 2 * K.energy ξ * K.mass ξ - (K.transport ξ - K.energy ξ) ^ 2) * (1 - K.mass ξ) := by
  have h := orthogonal_pairing (M.J (K.low ξ)) (M.J (K.hi ξ)) (K.radial ξ) (K.low_orth_hi ξ)
  rw [← transport_sub, norm_low, norm_hi] at h
  have h1 : 0 ≤ 1 - K.mass ξ := by rw [← norm_hi]; positivity
  have h0 : 0 ≤ K.mass ξ := by rw [← norm_low]; positivity
  calc K.transport ξ ^ 2 * K.mass ξ = (⟪K.radial ξ, M.J (K.hi ξ)⟫_ℂ).im ^ 2 * K.mass ξ := by
        rw [transport, neg_sq]
    _ ≤ _ := h
    _ ≤ _ := by gcongr; exact K.norm_radial ξ

lemma transport_identity : ∑ a, ξ a * (M.B (K.pos ξ a) (K.hi ξ)).im =
    ‖ξ‖ ^ 2 * K.mass ξ + K.transport ξ + (∑ a, ξ a * K.slope ξ a) / 2 := by
  have h1 : K.transport ξ = -(∑ a, ξ a * (⟪M.D a (K.low ξ), M.J (M.W ξ)⟫_ℂ).im) -
      ∑ a, ξ a * (⟪M.J (K.low ξ), M.D a (K.low ξ)⟫_ℂ).im := by
    have h2 := K.transport_sub ξ
    have h3 := K.radial_wave ξ
    rw [radial_inner] at h2 h3
    have h4 : ∀ a, (⟪M.J (K.low ξ), M.D a (K.low ξ)⟫_ℂ).im =
        -(⟪M.D a (K.low ξ), M.J (K.low ξ)⟫_ℂ).im := fun a => by
      rw [← inner_conj_symm, Complex.conj_im]
    simp_rw [h4, mul_neg, Finset.sum_neg_distrib]
    linarith
  have h2 : ∀ a, ξ a * (M.B (K.pos ξ a) (K.hi ξ)).im =
      ξ a ^ 2 * K.mass ξ + ξ a * K.slope ξ a / 2 -
        ξ a * (⟪M.D a (K.low ξ), M.J (M.W ξ)⟫_ℂ).im -
        ξ a * (⟪M.J (K.low ξ), M.D a (K.low ξ)⟫_ℂ).im := fun a => by
    rw [coordinate_identity]; ring
  rw [Finset.sum_congr rfl fun a _ => h2 a, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq,
    h1]
  ring

/-- Total form of the high coordinate vectors. -/
def spread : ℝ := ∑ a, (M.B (K.pos ξ a) (K.pos ξ a)).re

lemma spread_bound {c ν : ℝ} (hν : 0 < ν) :
    -(2 * c * (‖ξ‖ ^ 2 * K.mass ξ + K.transport ξ) + c * ∑ a, ξ a * K.slope ξ a) ≤
      ν * K.spread ξ + c ^ 2 * ‖ξ‖ ^ 2 * (K.mass ξ - K.energy ξ - 1 + ‖ξ‖ ^ 2) / ν := by
  have h : ∀ a, -(2 * c * (ξ a * (M.B (K.pos ξ a) (K.hi ξ)).im)) ≤
      ν * (M.B (K.pos ξ a) (K.pos ξ a)).re +
        c ^ 2 * ξ a ^ 2 * (M.B (K.hi ξ) (K.hi ξ)).re / ν := fun a => by
    set y := K.pos ξ a
    set e := K.hi ξ
    have h0 : 0 ≤ (M.B ((ν : ℂ) • y - (Complex.I * ((c * ξ a : ℝ) : ℂ)) • e)
        ((ν : ℂ) • y - (Complex.I * ((c * ξ a : ℝ) : ℂ)) • e)).re := by
      refine K.high _ fun j => ?_
      have hy : ⟪M.J (K.φ j), M.J y⟫_ℂ = 0 := K.coef_high j _
      have he : ⟪M.J (K.φ j), M.J e⟫_ℂ = 0 := K.coef_high j _
      rw [map_sub, map_smul, map_smul, inner_sub_right, inner_smul_right, inner_smul_right,
        hy, he]
      simp
    rw [B_sub_left, B_sub_right, B_sub_right, B_smul_left, B_smul_left, B_smul_left, B_smul_left,
      B_smul_right, B_smul_right, B_smul_right, B_smul_right, ← M.B_conj y e] at h0
    have h1 : 0 ≤ ν ^ 2 * (M.B y y).re + 2 * ν * (c * ξ a) * (M.B y e).im +
        (c * ξ a) ^ 2 * (M.B e e).re := by
      refine h0.trans (le_of_eq ?_)
      simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, map_mul]
      ring
    have h2 : ν * (M.B y y).re + c ^ 2 * ξ a ^ 2 * (M.B e e).re / ν +
        2 * c * (ξ a * (M.B y e).im) =
        (ν ^ 2 * (M.B y y).re + 2 * ν * (c * ξ a) * (M.B y e).im +
          (c * ξ a) ^ 2 * (M.B e e).re) / ν := by
      field_simp
      ring
    have h3 := div_nonneg h1 hν.le
    rw [← h2] at h3
    linarith
  have hs := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h a
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, transport_identity, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum, form_hi,
    ← EuclideanSpace.real_norm_sq_eq] at hs
  refine le_trans (le_of_eq ?_) hs
  ring

/-- The inequality used at each frequency. -/
theorem pointwise {c ν θ l δ : ℝ} (hν : 0 < ν) (hθ : 0 < θ) (hc : 0 ≤ c) (hl : 0 ≤ l)
    (h0 : l + c ^ 2 * ‖ξ‖ ^ 2 / ν - δ ≤ 1 - ν * n - (2 + θ) * ‖ξ‖ ^ 2 * c)
    (h1 : ‖ξ‖ ^ 2 ≤ 1 → c * ‖ξ‖ ^ 2 * (2 + 1 / θ) ≤ 1 - ν * n - (2 + θ) * ‖ξ‖ ^ 2 * c)
    (h2 : 1 ≤ ‖ξ‖ ^ 2 → c * (2 + 1 / θ) ≤ 1 - ν * n - (2 + θ) * ‖ξ‖ ^ 2 * c) :
    (l + c ^ 2 * ‖ξ‖ ^ 2 / ν) * (1 - ‖ξ‖ ^ 2) ≤ c * ∑ a, ξ a * K.slope ξ a +
      (K.mass ξ - K.energy ξ) * δ + (1 - ν * n) * K.mass ξ + ν * K.spread ξ := by
  have hT := K.energy_nonneg ξ
  have hTf := K.energy_le_mass ξ
  have hK : 1 - ‖ξ‖ ^ 2 ≤ K.mass ξ - K.energy ξ := by linarith [K.form_hi_nonneg ξ]
  have hcap := K.transport_cap ξ
  have ht : 0 ≤ ‖ξ‖ ^ 2 := sq_nonneg _
  rcases (hT.trans hTf).eq_or_lt with hf | hf
  · have hT0 : K.energy ξ = 0 := le_antisymm (hf ▸ hTf) hT
    have hr0 : K.transport ξ = 0 := by
      rw [hT0] at hcap
      have : K.transport ξ ^ 2 ≤ 0 := by simpa using hcap
      exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm this (sq_nonneg _))
    refine dual_pointwise hc hT hTf hl hK (K.spread_bound ξ hν) ?_ ?_ h0 h1 h2 <;>
      simp [hT0, hr0, ← hf]
  · exact dual_pointwise hc hT hTf hl hK (K.spread_bound ξ hν)
      (fun h => pairing_low hθ hf hT ht h hK hcap (K.transport_pair ξ))
      (pairing_high hθ hf.le hT ht hcap) h0 h1 h2

/-- A coordinate multiple of a normalized eigenfunction. -/
lemma form_coordinate_mode (a : Fin n) (j : Fin N) :
    (M.B (M.X a (K.φ j)) (M.X a (K.φ j))).re =
      1 - (1 - K.μ j) * ‖M.x a (M.J (K.φ j))‖ ^ 2 := by
  set v := K.φ j
  have hv : ⟪M.J v, M.J v⟫_ℂ = 1 := by rw [K.orth, ite_eq_left rfl]
  have h1 : ∑ b, ⟪M.D b (M.X a v), M.D b (M.X a v)⟫_ℂ =
      (∑ b, ⟪M.D b v, M.D b (M.X a (M.X a v))⟫_ℂ) - ⟪M.D a v, M.x a (M.J v)⟫_ℂ +
        ⟪M.x a (M.J v), M.D a v⟫_ℂ + 1 := by
    have hb : ∀ b, ⟪M.D b (M.X a v), M.D b (M.X a v)⟫_ℂ =
        ⟪M.D b v, M.D b (M.X a (M.X a v))⟫_ℂ + if b = a then
          (-⟪M.D a v, M.x a (M.J v)⟫_ℂ + ⟪M.x a (M.J v), M.D a v⟫_ℂ + 1) else 0 := fun b => by
      rw [M.D_X a b (M.X a v), M.D_X a b v, M.J_X]
      split_ifs with h
      · subst h
        simp only [inner_add_left, inner_add_right, map_add, hv, M.x_symm]
        ring
      · simp only [add_zero]
        rw [M.x_symm]
    rw [Finset.sum_congr rfl fun b _ => hb b, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    ring
  have h2 : ⟪M.J v, M.J (M.X a (M.X a v))⟫_ℂ = ⟪M.x a (M.J v), M.x a (M.J v)⟫_ℂ := by
    rw [M.J_X, M.J_X, M.x_symm]
  rw [B, h1, K.eig, h2, M.J_X]
  have h3 : (⟪M.x a (M.J v), M.D a v⟫_ℂ).re = (⟪M.D a v, M.x a (M.J v)⟫_ℂ).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  have h4 : (⟪M.x a (M.J v), M.x a (M.J v)⟫_ℂ).re = ‖M.x a (M.J v)‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  simp only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, h3, h4, Complex.one_re]
  ring

/-- High part of a coordinate multiple of a mode. -/
def modePos (a : Fin n) (j : Fin N) : V := M.X a (K.φ j) - K.proj (M.X a (K.φ j))

/-- The high coordinate forms have trace at most the number of modes. -/
theorem budget (a : Fin n) : ∑ j, (M.B (K.modePos a j) (K.modePos a j)).re ≤ N := by
  have h : ∀ j, (M.B (K.modePos a j) (K.modePos a j)).re =
      1 - (1 - K.μ j) * ‖M.x a (M.J (K.φ j))‖ ^ 2 +
        ∑ i, (1 - K.μ i) * ‖⟪M.J (K.φ j), M.x a (M.J (K.φ i))⟫_ℂ‖ ^ 2 := fun j => by
    have h1 := K.B_split (M.X a (K.φ j))
    rw [form_coordinate_mode] at h1
    have h2 : ∀ i, ‖K.coef i (M.X a (K.φ j))‖ = ‖⟪M.J (K.φ j), M.x a (M.J (K.φ i))⟫_ℂ‖ :=
      fun i => by rw [coef, M.J_X, ← M.x_symm, norm_inner_symm]
    simp only [h2] at h1
    rw [modePos]
    linarith
  have hon : Orthonormal ℂ fun j => M.J (K.φ j) :=
    orthonormal_iff_ite.mpr K.orth
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, Finset.sum_comm,
    Finset.sum_sub_distrib]
  have h3 : ∑ i, ∑ j, (1 - K.μ i) * ‖⟪M.J (K.φ j), M.x a (M.J (K.φ i))⟫_ℂ‖ ^ 2 ≤
      ∑ i, (1 - K.μ i) * ‖M.x a (M.J (K.φ i))‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hon.sum_inner_products_le _) (by linarith [K.lt i])
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  linarith

lemma pos_expand (a : Fin n) : K.pos ξ a = ∑ j, K.coef j (M.W ξ) • K.modePos a j := by
  have hl : ∀ (f : Fin N → V), K.proj (∑ j, f j) = ∑ j, K.proj (f j) := fun f => by
    simp only [proj, coef, map_sum, inner_sum, Finset.sum_smul]
    exact Finset.sum_comm
  have hs : ∀ (c : ℂ) (v : V), K.proj (c • v) = c • K.proj v := fun c v => by
    simp [proj, coef, inner_smul_right, Finset.smul_sum, mul_smul]
  rw [pos, low]
  conv_lhs => rw [show K.proj (M.W ξ) = ∑ j, K.coef j (M.W ξ) • K.φ j from rfl]
  rw [map_sum, hl, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hs, modePos, smul_sub]

/-- The spread as a quadratic form in the coefficients of the wave. -/
lemma spread_expand : K.spread ξ = ∑ a, ∑ i, ∑ j,
    (conj (K.coef i (M.W ξ)) * K.coef j (M.W ξ) * M.B (K.modePos a i) (K.modePos a j)).re := by
  rw [spread]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hr : ∀ (v : V) (f : Fin N → V), M.B v (∑ j, f j) = ∑ j, M.B v (f j) := fun v f => by
    rw [← M.B_conj, B_sum_left, map_sum]
    exact Finset.sum_congr rfl fun j _ => M.B_conj _ _
  rw [pos_expand, B_sum_left, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hr, Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [B_smul_left, B_smul_right, mul_assoc]

end WaveModel.LowModes
end TruthMines.NeumannUniversal
