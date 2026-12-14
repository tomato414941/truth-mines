import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TruthMines.PadicQuarticArtinBounds.DyadicSingleQuadratic

/-!
# Dyadic Cubic-Form Elimination (Dumke Lemma 6) and Quartic Multilinear Bridge

This module provides two core components connecting standard `MvPolynomial (Fin n) ℚ_[2]`
homogeneous quartics to our dyadic quadratic-linear system engine:

1. **Trilinear cubic forms & Dumke's Lemma 6 over `ℚ_[2]`** (`cubicQuadLinBound_step_padic_two`,
   `cubicQuadLinBound_padic_two`): proving `V₃(r₃ + 1, r₂, r₁; 2) ≤ V₃(r₃, 3(r₃ + 1) + r₂,
   3(r₃ + 1) + 3r₂ + r₁; 2)` by pairwise cubic diagonalization across 4 vectors and Hensel lifting
   on two equal-level mod-3 vectors (`exists_dyadic_binary_cubic_zero`).
2. **Quadrilinear representation of homogeneous degree-4 `MvPolynomial`s**
   (`exists_quadrilinear_of_isHomogeneous_four`): converting any `F : MvPolynomial σ K` with
   `F.IsHomogeneous 4` into a 4-linear form `M` (`F(x) = M x x x x`), together with exact degree-1
   (`LinearMap`), degree-2 (`PolarizedQuadForm`), and degree-3 (`TrilinearForm`) shift extractors.
-/

namespace TruthMines.PadicQuarticArtinBounds

open Module

section TrilinearCubicForms

/-- A `K`-trilinear form `V →ₗ[K] V →ₗ[K] V →ₗ[K] K`, representing the homogeneous cubic form
`x ↦ T x x x`. -/
abbrev TrilinearForm (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V] :=
  V →ₗ[K] V →ₗ[K] V →ₗ[K] K

variable {K V W : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- The zero polarized quadratic form on `V`. -/
def PolarizedQuadForm.zero (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V] :
    PolarizedQuadForm K V where
  toFun _ := 0
  polar := 0
  map_smul_sq _ _ := by simp
  map_add_polar _ _ := by simp

@[simp]
lemma PolarizedQuadForm.zero_apply (x : V) : (PolarizedQuadForm.zero K V) x = 0 := rfl

/-- Homogeneous cubic evaluation `C(x) = T x x x`. -/
def cubicEval (T : TrilinearForm K V) (x : V) : K := T x x x

@[simp]
lemma cubicEval_zero (T : TrilinearForm K V) : cubicEval T 0 = 0 := by
  simp [cubicEval]

lemma cubicEval_smul (T : TrilinearForm K V) (a : K) (x : V) :
    cubicEval T (a • x) = a ^ 3 * cubicEval T x := by
  simp only [cubicEval, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Degree-1-in-`v` shift functional `v ↦ T x y v + T x v y + T v x y`. -/
def cubicLin (T : TrilinearForm K V) (x y : V) : V →ₗ[K] K where
  toFun v := T x y v + T x v y + T v x y
  map_add' v₁ v₂ := by
    simp only [map_add, LinearMap.add_apply]
    ring
  map_smul' c v := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp]
lemma cubicLin_apply (T : TrilinearForm K V) (x y v : V) :
    cubicLin T x y v = T x y v + T x v y + T v x y := rfl

/-- Degree-2-in-`v` shift quadratic form `v ↦ T x v v + T v x v + T v v x`. -/
def cubicQuad (T : TrilinearForm K V) (x : V) : PolarizedQuadForm K V where
  toFun v := T x v v + T v x v + T v v x
  polar :=
    { toFun := fun v =>
        { toFun := fun w =>
            (T x v w + T x w v) + (T v x w + T w x v) + (T v w x + T w v x)
          map_add' := fun w₁ w₂ => by simp only [map_add, LinearMap.add_apply]; ring
          map_smul' := fun c w => by
            simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun v₁ v₂ => by
        ext w; simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; ring
      map_smul' := fun c v => by
        ext w
        simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
          smul_eq_mul, RingHom.id_apply]
        ring }
  map_smul_sq a v := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  map_add_polar v w := by
    simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    ring

@[simp]
lemma cubicQuad_apply (T : TrilinearForm K V) (x v : V) :
    cubicQuad T x v = T x v v + T v x v + T v v x := rfl

lemma cubicEval_add (T : TrilinearForm K V) (x y : V) :
    cubicEval T (x + y) =
      cubicEval T x + cubicLin T x x y + cubicQuad T x y + cubicEval T y := by
  simp only [cubicEval, cubicLin_apply, cubicQuad_apply, map_add, LinearMap.add_apply]
  ring

lemma cubicEval_comb_of_orth (T : TrilinearForm K V) {x y : V}
    (hlin : cubicLin T x x y = 0) (hquad : cubicQuad T x y = 0) (a b : K) :
    cubicEval T (a • x + b • y) = a ^ 3 * cubicEval T x + b ^ 3 * cubicEval T y := by
  rw [cubicEval_add, cubicEval_smul, cubicEval_smul]
  have h1 : cubicLin T (a • x) (a • x) (b • y) = a ^ 2 * b * cubicLin T x x y := by
    simp only [cubicLin_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have h2 : cubicQuad T (a • x) (b • y) = a * b ^ 2 * cubicQuad T x y := by
    simp only [cubicQuad_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [h1, h2, hlin, hquad]
  ring

/-- Dumke's Lemma 3 for a pair of vectors: if `(3 : K) ≠ 0`, `C(x) ≠ 0`, `y ≠ 0`, and the degree-1
shift `cubicLin T x x y = 0`, then `x` and `y` are linearly independent. -/
lemma linearIndependent_pair_of_cubicLin_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : TrilinearForm K V) (h3 : (3 : K) ≠ 0) {x y : V}
    (hx : cubicEval T x ≠ 0) (hy : y ≠ 0) (horth : cubicLin T x x y = 0)
    {a b : K} (hcomb : a • x + b • y = 0) :
    a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    simp only [zero_smul, add_zero] at hcomb
    have hx_ne : x ≠ 0 := fun h0 => hx (by simp [h0])
    exact ⟨(smul_eq_zero.mp hcomb).resolve_right hx_ne, rfl⟩
  · exfalso
    have hy_eq : y = (-b⁻¹ * a) • x := by
      have h1 : b • y = -(a • x) := eq_neg_of_add_eq_zero_right hcomb
      calc y = b⁻¹ • (b • y) := by rw [inv_smul_smul₀ hb]
        _ = b⁻¹ • (-(a • x)) := by rw [h1]
        _ = (-b⁻¹ * a) • x := by rw [smul_neg, smul_smul, ← neg_smul, neg_mul]
    have happ : cubicLin T x x y = (-b⁻¹ * a) * (3 * cubicEval T x) := by
      rw [hy_eq, map_smul, smul_eq_mul]
      dsimp [cubicLin, cubicEval]
      ring
    rw [horth] at happ
    have hfac : 3 * cubicEval T x ≠ 0 := mul_ne_zero h3 hx
    have hcoef : -b⁻¹ * a = 0 := (mul_eq_zero.mp happ.symm).resolve_right hfac
    have ha : a = 0 := (mul_eq_zero.mp hcoef).resolve_left (neg_ne_zero.mpr (inv_ne_zero hb))
    rw [ha, zero_smul, zero_add] at hcomb
    exact hb ((smul_eq_zero.mp hcomb).resolve_right hy)

end TrilinearCubicForms

section DyadicBinaryCubic

lemma dyadic_unit_add_unit_norm_le_half (u₁ u₂ : ℤ_[2]) (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) :
    ‖u₁ + u₂‖ ≤ (1 / 2 : ℝ) := by
  have hodd : ∀ u : ℤ_[2], ‖u‖ = 1 → (2 : ℤ_[2]) ∣ (u - 1) := by
    intro u hu
    have hlt : u.appr 1 < 2 := by simpa using PadicInt.appr_lt u 1
    have hdvd : (2 : ℤ_[2]) ∣ (u - (u.appr 1 : ℤ_[2])) := by
      simpa using Ideal.mem_span_singleton.mp (PadicInt.appr_spec 1 u)
    have hne0 : u.appr 1 ≠ 0 := by
      intro h0
      rw [h0] at hdvd
      rcases (by simpa using hdvd : (2 : ℤ_[2]) ∣ u) with ⟨d, rfl⟩
      have h2 : ‖(2 : ℤ_[2])‖ = (1 / 2 : ℝ) := by simpa using (PadicInt.norm_p (p := 2))
      have hd : ‖d‖ ≤ 1 := PadicInt.norm_le_one d
      rw [norm_mul, h2] at hu
      linarith
    have happr1 : u.appr 1 = 1 := by omega
    simpa [happr1] using hdvd
  rcases hodd u₁ hu₁ with ⟨d₁, hd₁⟩
  rcases hodd u₂ hu₂ with ⟨d₂, hd₂⟩
  have hsum : u₁ + u₂ = (2 : ℤ_[2]) * (d₁ + d₂ + 1) := by
    linear_combination hd₁ + hd₂
  have h2 : ‖(2 : ℤ_[2])‖ = (1 / 2 : ℝ) := by simpa using (PadicInt.norm_p (p := 2))
  have hd : ‖d₁ + d₂ + 1‖ ≤ 1 := PadicInt.norm_le_one _
  rw [hsum, norm_mul, h2]
  linarith

/-- Any two nonzero dyadic numbers `c₁, c₂ : ℚ_[2]` in the same mod-3 valuation class satisfy
`c₁ * a ^ 3 + c₂ * b ^ 3 = 0` for some `(a, b) ≠ (0, 0)` in `ℚ_[2]²`. -/
theorem exists_dyadic_binary_cubic_zero {c₁ c₂ : ℚ_[2]} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hmod : c₁.valuation % 3 = c₂.valuation % 3) :
    ∃ a b : ℚ_[2], (a ≠ 0 ∨ b ≠ 0) ∧ c₁ * a ^ 3 + c₂ * b ^ 3 = 0 := by
  have h2_ne : (2 : ℚ_[2]) ≠ 0 := by norm_num
  have h2_norm : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 2))
  let v₁ : ℤ := c₁.valuation
  let v₂ : ℤ := c₂.valuation
  let u₁_q : ℚ_[2] := (2 : ℚ_[2]) ^ (-v₁) * c₁
  let u₂_q : ℚ_[2] := (2 : ℚ_[2]) ^ (-v₂) * c₂
  have hu₁_norm : ‖u₁_q‖ = 1 := by
    have hc_norm : ‖c₁‖ = (2 : ℝ) ^ (-v₁) := by
      simpa using (Padic.norm_eq_zpow_neg_valuation (p := 2) hc₁)
    rw [norm_mul, norm_zpow, h2_norm, hc_norm, inv_zpow,
      inv_mul_cancel₀ (zpow_ne_zero _ (by norm_num))]
  have hu₂_norm : ‖u₂_q‖ = 1 := by
    have hc_norm : ‖c₂‖ = (2 : ℝ) ^ (-v₂) := by
      simpa using (Padic.norm_eq_zpow_neg_valuation (p := 2) hc₂)
    rw [norm_mul, norm_zpow, h2_norm, hc_norm, inv_zpow,
      inv_mul_cancel₀ (zpow_ne_zero _ (by norm_num))]
  let u₁ : ℤ_[2] := ⟨u₁_q, le_of_eq hu₁_norm⟩
  let u₂ : ℤ_[2] := ⟨u₂_q, le_of_eq hu₂_norm⟩
  have hu₁_z : ‖u₁‖ = 1 := by rw [← PadicInt.norm_coe]; exact hu₁_norm
  have hu₂_z : ‖u₂‖ = 1 := by rw [← PadicInt.norm_coe]; exact hu₂_norm
  have hc₁_eq : c₁ = (2 : ℚ_[2]) ^ v₁ * (u₁ : ℚ_[2]) := by
    change c₁ = (2 : ℚ_[2]) ^ v₁ * ((2 : ℚ_[2]) ^ (-v₁) * c₁)
    rw [← mul_assoc, ← zpow_add₀ h2_ne, add_neg_cancel, zpow_zero, one_mul]
  have hc₂_eq : c₂ = (2 : ℚ_[2]) ^ v₂ * (u₂ : ℚ_[2]) := by
    change c₂ = (2 : ℚ_[2]) ^ v₂ * ((2 : ℚ_[2]) ^ (-v₂) * c₂)
    rw [← mul_assoc, ← zpow_add₀ h2_ne, add_neg_cancel, zpow_zero, one_mul]
  let P : Polynomial ℤ_[2] := Polynomial.C u₁ * Polynomial.X ^ 3 + Polynomial.C u₂
  have hP_eval : ‖P.eval 1‖ ≤ (1 / 2 : ℝ) := by
    have : P.eval 1 = u₁ + u₂ := by simp [P]
    rw [this]
    exact dyadic_unit_add_unit_norm_le_half u₁ u₂ hu₁_z hu₂_z
  have hP_deriv : ‖P.derivative.eval 1‖ = 1 := by
    have hd : P.derivative.eval 1 = (3 : ℤ_[2]) * u₁ := by
      simp [P]
      ring
    have h3 : ‖(3 : ℤ_[2])‖ = 1 :=
      (PadicInt.norm_natCast_eq_one_iff (p := 2) (n := 3)).mpr (by decide)
    rw [hd, norm_mul, h3, hu₁_z, mul_one]
  have hlt : ‖P.eval 1‖ < ‖P.derivative.eval 1‖ ^ 2 := by
    rw [hP_deriv]; linarith
  obtain ⟨z, hz, _⟩ := dumke_hensel_lemma P 1 (Or.inl hlt)
  have hz_eq : u₁ * z ^ 3 + u₂ = 0 := by simpa [P] using hz
  let k₁ : ℤ := v₁ / 3
  let k₂ : ℤ := v₂ / 3
  let r : ℤ := v₁ % 3
  have hv₁_split : v₁ + (-k₁ + (-k₁ + -k₁)) = r := by dsimp [k₁, r]; omega
  have hv₂_split : v₂ + (-k₂ + (-k₂ + -k₂)) = r := by dsimp [k₂, r]; omega
  let a : ℚ_[2] := (2 : ℚ_[2]) ^ (-k₁) * (z : ℚ_[2])
  let b : ℚ_[2] := (2 : ℚ_[2]) ^ (-k₂)
  refine ⟨a, b, Or.inr (zpow_ne_zero (-k₂) h2_ne), ?_⟩
  have hp₁ : (2 : ℚ_[2]) ^ v₁ * ((2 : ℚ_[2]) ^ (-k₁)) ^ 3 = (2 : ℚ_[2]) ^ r := by
    have hc3 : ((2 : ℚ_[2]) ^ (-k₁)) ^ 3 =
        (2 : ℚ_[2]) ^ (-k₁) * ((2 : ℚ_[2]) ^ (-k₁) * (2 : ℚ_[2]) ^ (-k₁)) := by ring
    rw [hc3, ← zpow_add₀ h2_ne, ← zpow_add₀ h2_ne, ← zpow_add₀ h2_ne, hv₁_split]
  have hp₂ : (2 : ℚ_[2]) ^ v₂ * ((2 : ℚ_[2]) ^ (-k₂)) ^ 3 = (2 : ℚ_[2]) ^ r := by
    have hc3 : ((2 : ℚ_[2]) ^ (-k₂)) ^ 3 =
        (2 : ℚ_[2]) ^ (-k₂) * ((2 : ℚ_[2]) ^ (-k₂) * (2 : ℚ_[2]) ^ (-k₂)) := by ring
    rw [hc3, ← zpow_add₀ h2_ne, ← zpow_add₀ h2_ne, ← zpow_add₀ h2_ne, hv₂_split]
  have hcalc :
      c₁ * a ^ 3 + c₂ * b ^ 3 =
      (2 : ℚ_[2]) ^ r * (((u₁ * z ^ 3 + u₂ : ℤ_[2]) : ℚ_[2])) := by
    dsimp [a, b]
    calc c₁ * ((2 : ℚ_[2]) ^ (-k₁) * (z : ℚ_[2])) ^ 3 + c₂ * ((2 : ℚ_[2]) ^ (-k₂)) ^ 3
        = ((2 : ℚ_[2]) ^ v₁ * ((2 : ℚ_[2]) ^ (-k₁)) ^ 3) * ((u₁ : ℚ_[2]) * (z : ℚ_[2]) ^ 3) +
          ((2 : ℚ_[2]) ^ v₂ * ((2 : ℚ_[2]) ^ (-k₂)) ^ 3) * (u₂ : ℚ_[2]) := by
            rw [hc₁_eq, hc₂_eq]; ring
      _ = (2 : ℚ_[2]) ^ r * ((u₁ : ℚ_[2]) * (z : ℚ_[2]) ^ 3 + (u₂ : ℚ_[2])) := by
            rw [hp₁, hp₂]; ring
  rw [hcalc, hz_eq, PadicInt.coe_zero, mul_zero]

end DyadicBinaryCubic

section DumkeCubicElimination

/-- `CubicQuadLinBound K r₃ r₂ r₁ B` asserts that every system of `r₃` trilinear cubic forms,
`r₂` polarized quadratic forms, and at most `r₁` linear functionals on `Fin n → K` (`n > B`)
admits a common nontrivial zero. -/
def CubicQuadLinBound (K : Type*) [Field K] (r₃ r₂ r₁ B : ℕ) : Prop :=
  ∀ ⦃n : ℕ⦄, B < n →
    ∀ (C : Fin r₃ → TrilinearForm K (Fin n → K))
      (Q : Fin r₂ → PolarizedQuadForm K (Fin n → K))
      (L : List ((Fin n → K) →ₗ[K] K)),
      L.length ≤ r₁ →
      ∃ x : Fin n → K, x ≠ 0 ∧
        (∀ j : Fin r₃, cubicEval (C j) x = 0) ∧
        (∀ q : Fin r₂, Q q x = 0) ∧
        (∀ φ ∈ L, φ x = 0)

lemma cubicQuadLinBound_mono {K : Type*} [Field K] {r₃ r₂ r₁ B₁ B₂ : ℕ}
    (h : CubicQuadLinBound K r₃ r₂ r₁ B₁) (hle : B₁ ≤ B₂) :
    CubicQuadLinBound K r₃ r₂ r₁ B₂ :=
  fun _ hn C Q L hL => h (lt_of_le_of_lt hle hn) C Q L hL

theorem cubicQuadLinBound_zero_padic_two (r₂ r₁ : ℕ) :
    CubicQuadLinBound ℚ_[2] 0 r₂ r₁ (2 * r₂ * (r₂ + 1) + r₁) := by
  intro n hn C Q L hL
  have hdim : 2 * r₂ * (r₂ + 1) + L.length < finrank ℚ_[2] (Fin n → ℚ_[2]) := by
    rw [Module.finrank_fin_fun]
    omega
  obtain ⟨v, hv0, hvQ, hvL⟩ :=
    quadratic_linear_system_exists_zero (quadraticSystemBound_padic_two r₂) Q L hdim
  exact ⟨v, hv0, fun j => Fin.elim0 j, hvQ, hvL⟩

/-- **Dumke's Lemma 6 over `ℚ_[2]`**:
`V₃(r₃ + 1, r₂, r₁; 2) ≤ V₃(r₃, 3(r₃ + 1) + r₂, 3(r₃ + 1) + 3r₂ + r₁; 2)`. -/
theorem cubicQuadLinBound_step_padic_two {r₃ r₂ r₁ B : ℕ}
    (hB : CubicQuadLinBound ℚ_[2] r₃ (3 * (r₃ + 1) + r₂) (3 * (r₃ + 1) + 3 * r₂ + r₁) B) :
    CubicQuadLinBound ℚ_[2] (r₃ + 1) r₂ r₁ B := by
  intro n hn C Q L hL
  let V := Fin n → ℚ_[2]
  let C_init : Fin r₃ → TrilinearForm ℚ_[2] V := fun j => C (Fin.castSucc j)
  let C_last : TrilinearForm ℚ_[2] V := C (Fin.last r₃)
  have hbuild :
      ∀ (s : ℕ), s ≤ 4 →
        (∃ x : V, x ≠ 0 ∧ (∀ j, cubicEval (C j) x = 0) ∧ (∀ q, Q q x = 0) ∧ (∀ φ ∈ L, φ x = 0)) ∨
        ∃ e : Fin s → V,
          (∀ a : Fin s, cubicEval C_last (e a) ≠ 0) ∧
          (∀ a : Fin s, ∀ j : Fin r₃, cubicEval (C_init j) (e a) = 0) ∧
          (∀ a : Fin s, ∀ q : Fin r₂, Q q (e a) = 0) ∧
          (∀ a : Fin s, ∀ φ ∈ L, φ (e a) = 0) ∧
          (∀ (a b : Fin s), a.1 < b.1 →
            (∀ j : Fin (r₃ + 1),
              cubicLin (C j) (e a) (e a) (e b) = 0 ∧ cubicQuad (C j) (e a) (e b) = 0) ∧
            (∀ q : Fin r₂, (Q q).polar (e a) (e b) = 0)) := by
    intro s
    induction s with
    | zero =>
      intro _
      exact Or.inr ⟨Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a,
        fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
    | succ s ih =>
      intro hs
      rcases ih (by omega) with hsol | ⟨e, hClast, hCinit, hQe, hLe, hpair⟩
      · exact Or.inl hsol
      · have hs3 : s ≤ 3 := by omega
        let Q_extra : Fin (3 * (r₃ + 1)) → PolarizedQuadForm ℚ_[2] V := fun idx =>
          let p := finProdFinEquiv.symm idx
          if h : p.1.1 < s then cubicQuad (C p.2) (e ⟨p.1.1, h⟩)
          else PolarizedQuadForm.zero ℚ_[2] V
        let Q_all : Fin (3 * (r₃ + 1) + r₂) → PolarizedQuadForm ℚ_[2] V :=
          Fin.addCases Q_extra Q
        let L_cub : List (V →ₗ[ℚ_[2]] ℚ_[2]) :=
          (List.finRange s).flatMap fun a =>
            (List.finRange (r₃ + 1)).map fun j => cubicLin (C j) (e a) (e a)
        let L_quad : List (V →ₗ[ℚ_[2]] ℚ_[2]) :=
          (List.finRange s).flatMap fun a =>
            (List.finRange r₂).map fun q => (Q q).polar (e a)
        let L_all : List (V →ₗ[ℚ_[2]] ℚ_[2]) := L ++ L_cub ++ L_quad
        have hL_all_len : L_all.length ≤ 3 * (r₃ + 1) + 3 * r₂ + r₁ := by
          have hc : L_cub.length = s * (r₃ + 1) := by simp [L_cub, List.length_flatMap]
          have hq : L_quad.length = s * r₂ := by simp [L_quad, List.length_flatMap]
          simp only [L_all, List.length_append, hc, hq]
          nlinarith
        obtain ⟨v, hv0, hvC, hvQ, hvL⟩ := hB hn C_init Q_all L_all hL_all_len
        have hvQ_orig : ∀ q : Fin r₂, Q q v = 0 := fun q => by
          simpa [Q_all] using hvQ (Fin.natAdd (3 * (r₃ + 1)) q)
        have hvQ_cub : ∀ (a : Fin s) (j : Fin (r₃ + 1)), cubicQuad (C j) (e a) v = 0 := by
          intro a j
          let p : Fin 3 × Fin (r₃ + 1) := (⟨a.1, lt_of_lt_of_le a.2 hs3⟩, j)
          have h := hvQ (Fin.castAdd r₂ (finProdFinEquiv p))
          simp only [Q_all, Fin.addCases_left, Q_extra, Equiv.symm_apply_apply] at h
          have ha_lt : p.1.1 < s := a.2
          simpa [p, ha_lt] using h
        have hvL_orig : ∀ φ ∈ L, φ v = 0 := fun φ hφ =>
          hvL φ (by simp [L_all, hφ])
        have hvL_cub : ∀ (a : Fin s) (j : Fin (r₃ + 1)), cubicLin (C j) (e a) (e a) v = 0 := by
          intro a j
          apply hvL (cubicLin (C j) (e a) (e a))
          have hmem : cubicLin (C j) (e a) (e a) ∈ L_cub := by
            simp only [L_cub, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
            exact ⟨a, j, rfl⟩
          simp [L_all, hmem]
        have hvL_quad : ∀ (a : Fin s) (q : Fin r₂), (Q q).polar (e a) v = 0 := by
          intro a q
          apply hvL ((Q q).polar (e a))
          have hmem : (Q q).polar (e a) ∈ L_quad := by
            simp only [L_quad, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
            exact ⟨a, q, rfl⟩
          simp [L_all, hmem]
        by_cases hlast : cubicEval C_last v = 0
        · refine Or.inl ⟨v, hv0, ?_, hvQ_orig, hvL_orig⟩
          intro j
          refine Fin.lastCases hlast (fun j' => hvC j') j
        · refine Or.inr ⟨Fin.snoc e v, ?_, ?_, ?_, ?_, ?_⟩
          · intro a
            refine Fin.lastCases ?_ (fun a' => ?_) a
            · simpa [Fin.snoc_last] using hlast
            · simpa [Fin.snoc_castSucc] using hClast a'
          · intro a j
            refine Fin.lastCases ?_ (fun a' => ?_) a
            · simpa [Fin.snoc_last] using hvC j
            · simpa [Fin.snoc_castSucc] using hCinit a' j
          · intro a q
            refine Fin.lastCases ?_ (fun a' => ?_) a
            · simpa [Fin.snoc_last] using hvQ_orig q
            · simpa [Fin.snoc_castSucc] using hQe a' q
          · intro a φ hφ
            refine Fin.lastCases ?_ (fun a' => ?_) a
            · simpa [Fin.snoc_last] using hvL_orig φ hφ
            · simpa [Fin.snoc_castSucc] using hLe a' φ hφ
          · intro a b
            refine Fin.lastCases ?_ (fun a' => ?_) a
            · intro hab
              exfalso
              have : b.1 < s + 1 := b.2
              simp [Fin.last] at hab
              omega
            · refine Fin.lastCases ?_ (fun b' => ?_) b
              · intro _
                simp only [Fin.snoc_castSucc, Fin.snoc_last]
                exact ⟨fun j => ⟨hvL_cub a' j, hvQ_cub a' j⟩, fun q => hvL_quad a' q⟩
              · intro hab
                simp only [Fin.snoc_castSucc]
                have hab' : a'.1 < b'.1 := by simpa using hab
                exact hpair a' b' hab'
  rcases hbuild 4 (le_refl 4) with hsol | ⟨e, hClast, hCinit, hQe, hLe, hpair⟩
  · exact hsol
  · let lvl : Fin 4 → Fin 3 := fun a =>
      let r := (cubicEval C_last (e a)).valuation % 3
      have hr0 : 0 ≤ r := Int.emod_nonneg _ (by norm_num)
      have hr3 : r < 3 := Int.emod_lt_of_pos _ (by norm_num)
      ⟨r.toNat, by omega⟩
    obtain ⟨a₁, a₂, hne, hlvl⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt lvl (by decide : Fintype.card (Fin 3) < Fintype.card (Fin 4))
    have hmod_eq : ∀ x y : Fin 4, lvl x = lvl y →
        (cubicEval C_last (e x)).valuation % 3 = (cubicEval C_last (e y)).valuation % 3 := by
      intro x y hxy
      have hval : (lvl x).1 = (lvl y).1 := congr_arg Fin.val hxy
      dsimp [lvl] at hval
      have hx0 : 0 ≤ (cubicEval C_last (e x)).valuation % 3 := Int.emod_nonneg _ (by norm_num)
      have hy0 : 0 ≤ (cubicEval C_last (e y)).valuation % 3 := Int.emod_nonneg _ (by norm_num)
      omega
    have hordered : ∃ i₁ i₂ : Fin 4, i₁.1 < i₂.1 ∧
        (cubicEval C_last (e i₁)).valuation % 3 = (cubicEval C_last (e i₂)).valuation % 3 := by
      rcases lt_trichotomy a₁.1 a₂.1 with hlt | heq | hgt
      · exact ⟨a₁, a₂, hlt, hmod_eq a₁ a₂ hlvl⟩
      · exact (hne (Fin.ext heq)).elim
      · exact ⟨a₂, a₁, hgt, hmod_eq a₂ a₁ hlvl.symm⟩
    obtain ⟨i₁, i₂, hi_lt, hmod⟩ := hordered
    obtain ⟨t₁, t₂, ht_nz, ht_cub⟩ :=
      exists_dyadic_binary_cubic_zero (hClast i₁) (hClast i₂) hmod
    let x : V := t₁ • e i₁ + t₂ • e i₂
    have hei₂_ne : e i₂ ≠ 0 := fun h0 => hClast i₂ (by simp [h0])
    have h3_ne : (3 : ℚ_[2]) ≠ 0 := by norm_num
    refine ⟨x, ?_, ?_, ?_, ?_⟩
    · intro hx0
      have h0 := linearIndependent_pair_of_cubicLin_zero C_last h3_ne (hClast i₁) hei₂_ne
        ((hpair i₁ i₂ hi_lt).1 (Fin.last r₃)).1 hx0
      rcases ht_nz with ht₁ | ht₂
      · exact ht₁ h0.1
      · exact ht₂ h0.2
    · intro j
      have hpj := (hpair i₁ i₂ hi_lt).1 j
      dsimp [x]
      rw [cubicEval_comb_of_orth (C j) hpj.1 hpj.2 t₁ t₂]
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · change t₁ ^ 3 * cubicEval C_last (e i₁) + t₂ ^ 3 * cubicEval C_last (e i₂) = 0
        linear_combination ht_cub
      · change t₁ ^ 3 * cubicEval (C_init j') (e i₁) + t₂ ^ 3 * cubicEval (C_init j') (e i₂) = 0
        rw [hCinit i₁ j', hCinit i₂ j']
        ring
    · intro q
      dsimp [x]
      simp [(Q q).map_add_polar, (Q q).map_smul_sq, hQe i₁ q, hQe i₂ q, (hpair i₁ i₂ hi_lt).2 q]
    · intro φ hφ
      dsimp [x]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hLe i₁ φ hφ, hLe i₂ φ hφ]
      ring

/-- Recursive variable threshold `dyadicCQLThreshold r₃ r₂ r₁` obtained by applying Dumke's Lemma 6
`r₃` times down to `2 r₂ (r₂ + 1) + r₁`. -/
def dyadicCQLThreshold : ℕ → ℕ → ℕ → ℕ
  | 0, r₂, r₁ => 2 * r₂ * (r₂ + 1) + r₁
  | r₃ + 1, r₂, r₁ =>
      dyadicCQLThreshold r₃ (3 * (r₃ + 1) + r₂) (3 * (r₃ + 1) + 3 * r₂ + r₁)

theorem cubicQuadLinBound_padic_two :
    ∀ (r₃ r₂ r₁ : ℕ), CubicQuadLinBound ℚ_[2] r₃ r₂ r₁ (dyadicCQLThreshold r₃ r₂ r₁)
  | 0, r₂, r₁ => cubicQuadLinBound_zero_padic_two r₂ r₁
  | r₃ + 1, r₂, r₁ =>
      cubicQuadLinBound_step_padic_two
        (cubicQuadLinBound_padic_two r₃ (3 * (r₃ + 1) + r₂) (3 * (r₃ + 1) + 3 * r₂ + r₁))

end DumkeCubicElimination

section QuadrilinearForms

/-- A `K`-quadrilinear form `V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K`, representing the homogeneous
quartic form `x ↦ M x x x x`. -/
abbrev QuadrilinearForm (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V] :=
  V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- Homogeneous quartic evaluation `F(x) = M x x x x`. -/
def quarticEval (M : QuadrilinearForm K V) (x : V) : K := M x x x x

@[simp]
lemma quarticEval_zero (M : QuadrilinearForm K V) : quarticEval M 0 = 0 := by
  simp [quarticEval]

lemma quarticEval_smul (M : QuadrilinearForm K V) (a : K) (x : V) :
    quarticEval M (a • x) = a ^ 4 * quarticEval M x := by
  simp only [quarticEval, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Degree-1-in-`v` shift linear functional from a quadrilinear form. -/
def quarticLin (M : QuadrilinearForm K V) (x₁ x₂ x₃ : V) : V →ₗ[K] K where
  toFun v := M x₁ x₂ x₃ v + M x₁ x₂ v x₃ + M x₁ v x₂ x₃ + M v x₁ x₂ x₃
  map_add' v₁ v₂ := by simp only [map_add, LinearMap.add_apply]; ring
  map_smul' c v := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp]
lemma quarticLin_apply (M : QuadrilinearForm K V) (x₁ x₂ x₃ v : V) :
    quarticLin M x₁ x₂ x₃ v = M x₁ x₂ x₃ v + M x₁ x₂ v x₃ + M x₁ v x₂ x₃ + M v x₁ x₂ x₃ := rfl

/-- Degree-2-in-`v` shift polarized quadratic form from a quadrilinear form. -/
def quarticQuad (M : QuadrilinearForm K V) (x₁ x₂ : V) : PolarizedQuadForm K V where
  toFun v :=
    M x₁ x₂ v v + M x₁ v x₂ v + M x₁ v v x₂ + M v x₁ x₂ v + M v x₁ v x₂ + M v v x₁ x₂
  polar :=
    { toFun := fun v =>
        { toFun := fun w =>
            (M x₁ x₂ v w + M x₁ x₂ w v) + (M x₁ v x₂ w + M x₁ w x₂ v) +
            (M x₁ v w x₂ + M x₁ w v x₂) + (M v x₁ x₂ w + M w x₁ x₂ v) +
            (M v x₁ w x₂ + M w x₁ v x₂) + (M v w x₁ x₂ + M w v x₁ x₂)
          map_add' := fun w₁ w₂ => by simp only [map_add, LinearMap.add_apply]; ring
          map_smul' := fun c w => by
            simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun v₁ v₂ => by
        ext w; simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; ring
      map_smul' := fun c v => by
        ext w
        simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
          smul_eq_mul, RingHom.id_apply]
        ring }
  map_smul_sq a v := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  map_add_polar v w := by
    simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; ring

@[simp]
lemma quarticQuad_apply (M : QuadrilinearForm K V) (x₁ x₂ v : V) :
    quarticQuad M x₁ x₂ v =
      M x₁ x₂ v v + M x₁ v x₂ v + M x₁ v v x₂ + M v x₁ x₂ v + M v x₁ v x₂ + M v v x₁ x₂ := rfl

/-- Degree-3-in-`v` shift trilinear cubic form from a quadrilinear form. -/
def quarticCubic (M : QuadrilinearForm K V) (x₁ : V) : TrilinearForm K V where
  toFun v₁ :=
    { toFun := fun v₂ =>
        { toFun := fun v₃ => M x₁ v₁ v₂ v₃ + M v₁ x₁ v₂ v₃ + M v₁ v₂ x₁ v₃ + M v₁ v₂ v₃ x₁
          map_add' := fun a b => by simp only [map_add, LinearMap.add_apply]; ring
          map_smul' := fun c a => by
            simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun a b => by
        ext v₃; simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; ring
      map_smul' := fun c a => by
        ext v₃
        simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
          smul_eq_mul, RingHom.id_apply]; ring }
  map_add' a b := by
    ext v₂ v₃
    simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; ring
  map_smul' c a := by
    ext v₂ v₃
    simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
      smul_eq_mul, RingHom.id_apply]; ring

@[simp]
lemma quarticCubic_eval (M : QuadrilinearForm K V) (x₁ v : V) :
    cubicEval (quarticCubic M x₁) v = M x₁ v v v + M v x₁ v v + M v v x₁ v + M v v v x₁ := rfl

lemma quarticEval_add (M : QuadrilinearForm K V) (y v : V) :
    quarticEval M (y + v) =
      quarticEval M y + quarticLin M y y y v + quarticQuad M y y v +
        cubicEval (quarticCubic M y) v + quarticEval M v := by
  simp only [quarticEval, quarticLin_apply, quarticQuad_apply, quarticCubic_eval,
    map_add, LinearMap.add_apply]
  ring

/-- Four-variable coordinate-product quadrilinear form `x ↦ r * x i₀ * x i₁ * x i₂ * x i₃`. -/
def monoQuadrilinear {σ : Type*} (r : K) (i₀ i₁ i₂ i₃ : σ) :
    QuadrilinearForm K (σ → K) :=
  let π := fun i : σ => LinearMap.proj (R := K) (φ := fun _ : σ => K) i
  (π i₀).smulRight ((π i₁).smulRight ((π i₂).smulRight (r • π i₃)))

lemma quarticEval_monoQuadrilinear {σ : Type*} (r : K) (i₀ i₁ i₂ i₃ : σ) (x : σ → K) :
    quarticEval (monoQuadrilinear r i₀ i₁ i₂ i₃) x = r * (x i₀ * x i₁ * x i₂ * x i₃) := by
  simp only [quarticEval, monoQuadrilinear, LinearMap.smulRight_apply, LinearMap.proj_apply,
    LinearMap.smul_apply, smul_eq_mul]
  ring

private lemma finsupp_prod_pow_eq_list {σ : Type*} [DecidableEq σ] (d : σ →₀ ℕ) :
    ∃ L : List σ, L.length = d.degree ∧
      ∀ x : σ → K, (d.prod fun i k => (x i) ^ k) = (L.map x).prod := by
  induction d using Finsupp.induction with
  | zero =>
    refine ⟨[], ?_, fun _ => by simp⟩
    simp [Finsupp.degree]
  | single_add a b f ha hb ih =>
    obtain ⟨Lf, hlen, hprod⟩ := ih
    refine ⟨List.replicate b a ++ Lf, ?_, ?_⟩
    · rw [List.length_append, List.length_replicate, map_add, Finsupp.degree_single, hlen]
    · intro x
      have hs : ((Finsupp.single a b).prod fun i k => (x i) ^ k) = (x a) ^ b :=
        Finsupp.prod_single_index (pow_zero _)
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        hs, hprod x, List.map_append, List.prod_append,
        List.map_replicate, List.prod_replicate]

/-- **MvPolynomial-to-Quadrilinear Bridge**:
every homogeneous degree-4 multivariate polynomial `F : MvPolynomial σ K` (`F.IsHomogeneous 4`)
admits a quadrilinear form `M` on `σ → K` such that `MvPolynomial.eval x F = quarticEval M x` for
all `x : σ → K`. -/
theorem exists_quadrilinear_of_isHomogeneous_four {σ : Type*} [DecidableEq σ]
    (F : MvPolynomial σ K) (hF : F.IsHomogeneous 4) :
    ∃ M : QuadrilinearForm K (σ → K), ∀ x : σ → K, MvPolynomial.eval x F = quarticEval M x := by
  induction hF using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero =>
    exact ⟨0, fun x => by simp [quarticEval]⟩
  | add p q _ _ ihp ihq =>
    obtain ⟨Mp, hMp⟩ := ihp
    obtain ⟨Mq, hMq⟩ := ihq
    refine ⟨Mp + Mq, fun x => ?_⟩
    simp [quarticEval, hMp x, hMq x]
  | monomial d r hd =>
    have hdeg : d.degree = 4 := by
      rwa [Finsupp.degree_eq_weight_one]
    obtain ⟨L, hL_len, hL_prod⟩ := finsupp_prod_pow_eq_list (K := K) d
    rw [hdeg] at hL_len
    rcases L with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | ⟨i₃, _ | _⟩⟩⟩⟩
    · simp at hL_len
    · simp at hL_len
    · simp at hL_len
    · simp at hL_len
    · refine ⟨monoQuadrilinear r i₀ i₁ i₂ i₃, fun x => ?_⟩
      rw [MvPolynomial.eval_monomial, hL_prod x, quarticEval_monoQuadrilinear]
      simp [mul_assoc]
    · simp at hL_len

end QuadrilinearForms

end TruthMines.PadicQuarticArtinBounds
