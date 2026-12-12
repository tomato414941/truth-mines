import TruthMines.YauMinimalHypersurfaceEigenvalue.SphericalRiemannianMeasureAndPoincare

/-!
# True Spherical & Clifford Riemannian Surface Measures, `SmoothMinimalHypersurfaceSpectralGeometry` Realization, and Unconditional Spectrum of `Σ_{1, m-1}`

Constructs the genuine Riemannian surface-integral functional `sphereRiemannianIntegral n` on every
unit sphere `S^{n+1} ⊂ ℝ^{n+2}` (`n ≥ 0`), proves faithfulness, the spherical tangential Stokes
theorem `∫_{S^{n+1}} div_{S^{n+1}} W = 0`, and the sharp spherical Lichnerowicz-Poincaré inequality
`λ₁(S^{n+1}) = n + 1` by induction on dimension, then takes the Riemannian product measure
`I_1 ⊗ I_{m-1}` on the embedded Clifford minimal hypersurface
`Σ_{1, m-1} = S^1(1 / √m) × S^{m-1}(√((m - 1) / m)) ⊂ S^{m+1}` to construct a concrete geometric
instance `cliffordSpectralGeometry m hm : SmoothMinimalHypersurfaceSpectralGeometry m` for every
`m ≥ 2` and establish unconditional exact first-eigenvalue, pointwise multiplicity-rigidity, and
second-eigenvalue theorems on `Σ_{1, m-1}`.
-/

set_option autoImplicit false

namespace TruthMines.YauMinimalHypersurfaceEigenvalue

open scoped BigOperators

/-! ## Section 1: Unit Spheres `UnitSphere d`, Warped Suspensions, and Inductive Riemannian Measure -/

/-- Compact carrier type `S^d = {y : Fin (d + 1) → ℝ // vecNormSq y = 1}`. -/
abbrev UnitSphere (d : ℕ) : Type :=
  {y : Fin (d + 1) → ℝ // vecNormSq y = 1}

lemma isCompact_unitSphereSet (d : ℕ) :
    IsCompact {y : Fin (d + 1) → ℝ | vecNormSq y = 1} := by
  let cube : Set (Fin (d + 1) → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1)
  have hcube : IsCompact cube := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hnorm_cont : Continuous (fun y : Fin (d + 1) → ℝ => vecNormSq y) :=
    continuous_finsetSum Finset.univ (fun i _ => (continuous_apply i).pow 2)
  have hclosed : IsClosed {y : Fin (d + 1) → ℝ | vecNormSq y = 1} :=
    isClosed_eq hnorm_cont continuous_const
  refine hcube.of_isClosed_subset hclosed (fun y hy i _ => ?_)
  have hyEq : vecNormSq y = 1 := hy
  have hyi_sq : (y i) ^ 2 ≤ 1 := by
    have hle : (y i) ^ 2 ≤ vecNormSq y :=
      Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
    linarith [hyEq]
  have habs : |y i| ≤ 1 := by
    have h1 : |y i| ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa [sq_abs] using hyi_sq
    nlinarith [abs_nonneg (y i)]
  exact abs_le.mp habs

instance UnitSphere.instCompactSpace (d : ℕ) : CompactSpace (UnitSphere d) :=
  isCompact_iff_compactSpace.mp (isCompact_unitSphereSet d)

/-- Pointwise continuity helpers on any topological space `X` into `ℝ` avoiding Pi-algebra drift. -/
lemma pcont_const {X : Type*} [TopologicalSpace X] (c : ℝ) :
    Continuous (fun _ : X => c) := continuous_const

lemma pcont_add {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x + g x) := hf.add hg

lemma pcont_sub {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x - g x) := hf.sub hg

lemma pcont_mul {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x * g x) := hf.mul hg

lemma pcont_const_mul {X : Type*} [TopologicalSpace X] (c : ℝ) {f : X → ℝ}
    (hf : Continuous f) :
    Continuous (fun x => c * f x) := continuous_const.mul hf

lemma pcont_sq {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) :
    Continuous (fun x => (f x) ^ 2) := hf.pow 2

/-- Evaluating any `SurfaceIntegralFunctional` on a constant function `c`. -/
lemma SurfaceIntegralFunctional.eval_const {Sigma : Type*} [TopologicalSpace Sigma]
    [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) (c : ℝ)
    (hc : Continuous (fun _ : Sigma => c)) :
    I.eval (fun _ => c) hc = c * I.eval (fun _ => (1 : ℝ)) (pcont_const 1) := by
  rw [I.eval_congr hc (pcont_const_mul c (pcont_const 1)) (fun _ => (mul_one c).symm)]
  exact I.map_const_mul c (fun _ => 1) (pcont_const 1) (hcf := pcont_const_mul c (pcont_const 1))

lemma continuous_unitSphere_val (d : ℕ) :
    Continuous (fun p : UnitSphere d => p.1) :=
  continuous_subtype_val

lemma continuous_unitSphere_coord (d : ℕ) (i : Fin (d + 1)) :
    Continuous (fun p : UnitSphere d => p.1 i) :=
  (continuous_apply i).comp (continuous_unitSphere_val d)

/-- North pole `(1, 0, ..., 0)` on `UnitSphere d`. -/
def unitSphereNorthPole (d : ℕ) : UnitSphere d :=
  ⟨Fin.cons 1 (fun _ : Fin d => (0 : ℝ)), by
    unfold vecNormSq
    simp [Fin.sum_univ_succ]⟩

/-- Circle parametrization `θ ↦ (cos θ, sin θ)` of `UnitSphere 1` (`S^1 ⊂ ℝ^2`). -/
noncomputable def circleParam (θ : ℝ) : UnitSphere 1 :=
  ⟨Fin.cons (Real.cos θ) (fun _ : Fin 1 => Real.sin θ), by
    unfold vecNormSq
    rw [Fin.sum_univ_two]
    simp only [Fin.cons_zero, Fin.cons_one]
    exact Real.cos_sq_add_sin_sq θ⟩

lemma continuous_circleParam : Continuous circleParam := by
  refine Continuous.subtype_mk (continuous_pi (fun i => ?_)) _
  refine Fin.cases ?_ (fun _ => ?_) i
  · simpa using Real.continuous_cos
  · simpa using Real.continuous_sin

/-- Warped spherical suspension `(φ, ω) ↦ (cos φ, sin φ • ω)` from `ℝ × UnitSphere (n + 1)` into
`UnitSphere (n + 2)` (`S^{n+2} ⊂ ℝ^{n+3}`). -/
noncomputable def sphereSusp (n : ℕ) (φ : ℝ) (ω : UnitSphere (n + 1)) : UnitSphere (n + 2) :=
  ⟨Fin.cons (Real.cos φ) (fun j : Fin (n + 2) => Real.sin φ * ω.1 j), by
    unfold vecNormSq
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hpull :
        (∑ j : Fin (n + 2), (Real.sin φ * ω.1 j) ^ 2) =
          (Real.sin φ) ^ 2 * vecNormSq ω.1 := by
      unfold vecNormSq
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [hpull, ω.2, mul_one]
    exact Real.cos_sq_add_sin_sq φ⟩

lemma continuous_sphereSusp (n : ℕ) :
    Continuous (fun q : ℝ × UnitSphere (n + 1) => sphereSusp n q.1 q.2) := by
  refine Continuous.subtype_mk (continuous_pi (fun i => ?_)) _
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    exact Real.continuous_cos.comp continuous_fst
  · simp only [Fin.cons_succ]
    exact (Real.continuous_sin.comp continuous_fst).mul
      ((continuous_unitSphere_coord (n + 1) j).comp continuous_snd)

lemma continuous_sphereSusp_slice (n : ℕ) {g : UnitSphere (n + 2) → ℝ} (hg : Continuous g)
    (φ : ℝ) : Continuous (fun ω : UnitSphere (n + 1) => g (sphereSusp n φ ω)) :=
  (hg.comp (continuous_sphereSusp n)).comp (continuous_const.prodMk continuous_id)

lemma continuous_sphereSusp_integral (n : ℕ)
    (I : SurfaceIntegralFunctional (UnitSphere (n + 1)))
    {g : UnitSphere (n + 2) → ℝ} (hg : Continuous g) :
    Continuous (fun φ : ℝ =>
      I.eval (fun ω => g (sphereSusp n φ ω)) (continuous_sphereSusp_slice n hg φ)) :=
  I.continuous_param (F := fun q : ℝ × UnitSphere (n + 1) => g (sphereSusp n q.1 q.2))
    (hg.comp (continuous_sphereSusp n))

/-- Base `S^1` Riemannian arc-length functional `∫_0^{2 π} f(cos θ, sin θ) dθ`. -/
noncomputable def sphereCircleIntegral : SurfaceIntegralFunctional (UnitSphere 1) where
  int := fun f => cInt 0 (2 * Real.pi) (fun θ => f.1 (circleParam θ))
  map_add_sub := fun f g => by
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    exact cInt_add h2pi
      (f.2.comp continuous_circleParam).continuousOn
      (g.2.comp continuous_circleParam).continuousOn
  map_const_mul_sub := fun c f => by
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    exact cInt_const_mul h2pi c (f.2.comp continuous_circleParam).continuousOn
  nonneg_of_pointwise_sub := fun f hf => by
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    exact cInt_nonneg h2pi (f.2.comp continuous_circleParam).continuousOn
      (fun θ _ => hf (circleParam θ))

@[simp] lemma sphereCircleIntegral_eval (g : UnitSphere 1 → ℝ) (hg : Continuous g) :
    sphereCircleIntegral.eval g hg = cInt 0 (2 * Real.pi) (fun θ => g (circleParam θ)) := rfl

/-- Non-recursive warped-suspension step combinator turning any surface-integral functional `I` on
`S^{n+1}` into `(sin φ)^{n+1} dφ ⊗ I` on `S^{n+2}`. -/
noncomputable def sphereSuspIntegralStep (n : ℕ)
    (I : SurfaceIntegralFunctional (UnitSphere (n + 1))) :
    SurfaceIntegralFunctional (UnitSphere (n + 2)) where
  int := fun f =>
    cInt 0 Real.pi (fun φ =>
      (Real.sin φ) ^ (n + 1) *
        I.eval (fun ω => f.1 (sphereSusp n φ ω)) (continuous_sphereSusp_slice n f.2 φ))
  map_add_sub := fun f g => by
    have hpi : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
    have hfI := continuous_sphereSusp_integral n I f.2
    have hgI := continuous_sphereSusp_integral n I g.2
    have hsc : ContinuousOn (fun φ : ℝ => (Real.sin φ) ^ (n + 1)) (Set.Icc 0 Real.pi) :=
      contOn_pt_pow Real.continuous_sin.continuousOn (n + 1)
    have hcongr :
        cInt 0 Real.pi (fun φ =>
          (Real.sin φ) ^ (n + 1) *
            I.eval (fun ω => f.1 (sphereSusp n φ ω) + g.1 (sphereSusp n φ ω))
              (continuous_sphereSusp_slice n (f.2.add g.2) φ)) =
        cInt 0 Real.pi (fun φ =>
          (Real.sin φ) ^ (n + 1) *
            I.eval (fun ω => f.1 (sphereSusp n φ ω)) (continuous_sphereSusp_slice n f.2 φ) +
          (Real.sin φ) ^ (n + 1) *
            I.eval (fun ω => g.1 (sphereSusp n φ ω)) (continuous_sphereSusp_slice n g.2 φ)) := by
      refine cInt_congr hpi (fun φ _ => ?_)
      have hcf := continuous_sphereSusp_slice n f.2 φ
      have hcg := continuous_sphereSusp_slice n g.2 φ
      rw [I.eval_congr _ (pcont_add hcf hcg) (fun _ => rfl),
        I.map_add _ _ hcf hcg (hab := pcont_add hcf hcg), mul_add]
    rw [hcongr]
    exact cInt_add hpi (contOn_pt_mul hsc hfI.continuousOn) (contOn_pt_mul hsc hgI.continuousOn)
  map_const_mul_sub := fun c f => by
    have hpi : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
    have hfI := continuous_sphereSusp_integral n I f.2
    have hsc : ContinuousOn (fun φ : ℝ => (Real.sin φ) ^ (n + 1)) (Set.Icc 0 Real.pi) :=
      contOn_pt_pow Real.continuous_sin.continuousOn (n + 1)
    have hcongr :
        cInt 0 Real.pi (fun φ =>
          (Real.sin φ) ^ (n + 1) *
            I.eval (fun ω => c * f.1 (sphereSusp n φ ω))
              (continuous_sphereSusp_slice n (continuous_const.mul f.2) φ)) =
        cInt 0 Real.pi (fun φ =>
          c * ((Real.sin φ) ^ (n + 1) *
            I.eval (fun ω => f.1 (sphereSusp n φ ω))
              (continuous_sphereSusp_slice n f.2 φ))) := by
      refine cInt_congr hpi (fun φ _ => ?_)
      have hcf := continuous_sphereSusp_slice n f.2 φ
      rw [I.eval_congr _ (pcont_const_mul c hcf) (fun _ => rfl),
        I.map_const_mul c _ hcf (hcf := pcont_const_mul c hcf)]; ring
    rw [hcongr]
    exact cInt_const_mul hpi c (contOn_pt_mul hsc hfI.continuousOn)
  nonneg_of_pointwise_sub := fun f hf => by
    have hpi : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
    have hfI := continuous_sphereSusp_integral n I f.2
    have hsc : ContinuousOn (fun φ : ℝ => (Real.sin φ) ^ (n + 1)) (Set.Icc 0 Real.pi) :=
      contOn_pt_pow Real.continuous_sin.continuousOn (n + 1)
    refine cInt_nonneg hpi (contOn_pt_mul hsc hfI.continuousOn) (fun φ hφ => ?_)
    refine mul_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2) _) ?_
    exact I.nonneg_of_pointwise _ _ (fun ω => hf (sphereSusp n φ ω))

@[simp] lemma sphereSuspIntegralStep_eval (n : ℕ)
    (I : SurfaceIntegralFunctional (UnitSphere (n + 1)))
    (g : UnitSphere (n + 2) → ℝ) (hg : Continuous g) :
    (sphereSuspIntegralStep n I).eval g hg =
      cInt 0 Real.pi (fun φ =>
        (Real.sin φ) ^ (n + 1) *
          I.eval (fun ω => g (sphereSusp n φ ω)) (continuous_sphereSusp_slice n hg φ)) := rfl

/-- Inductive construction of the true Riemannian surface-integral functional on `S^{n+1}` (`n : ℕ`):
- `n = 0` (`S^1`): `∫_0^{2 π} f(cos θ, sin θ) dθ`,
- `n + 1` (`S^{n+2}`): `∫_0^π (sin φ)^{n + 1} (∫_{S^{n+1}} f(cos φ, sin φ • ω) dω) dφ`. -/
noncomputable def sphereRiemannianIntegral :
    ∀ n : ℕ, SurfaceIntegralFunctional (UnitSphere (n + 1))
  | 0 => sphereCircleIntegral
  | n + 1 => sphereSuspIntegralStep n (sphereRiemannianIntegral n)

/-- Surjectivity of `circleParam : [0, 2 π] → UnitSphere 1`. -/
lemma exists_circleParam_eq (p₀ : UnitSphere 1) :
    ∃ θ₀ ∈ Set.Icc 0 (2 * Real.pi), circleParam θ₀ = p₀ := by
  have hnorm : (p₀.1 0) ^ 2 + (p₀.1 1) ^ 2 = 1 := by
    have := p₀.2; unfold vecNormSq at this
    rwa [Fin.sum_univ_two] at this
  have hx0_le : -1 ≤ p₀.1 0 ∧ p₀.1 0 ≤ 1 := by
    have hsq : (p₀.1 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p₀.1 1)]
    have habs : |p₀.1 0| ≤ 1 := by
      have : |p₀.1 0| ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa [sq_abs] using hsq
      nlinarith [abs_nonneg (p₀.1 0)]
    exact abs_le.mp habs
  let α : ℝ := Real.arccos (p₀.1 0)
  have hα_mem : α ∈ Set.Icc 0 Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcos_α : Real.cos α = p₀.1 0 := Real.cos_arccos hx0_le.1 hx0_le.2
  have hsin_α : Real.sin α = |p₀.1 1| := by
    rw [Real.sin_arccos]
    have : 1 - (p₀.1 0) ^ 2 = (p₀.1 1) ^ 2 := by linarith
    rw [this, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 (p₀.1 1) with hy_nn | hy_neg
  · refine ⟨α, ⟨hα_mem.1, by linarith [hα_mem.2, Real.pi_pos]⟩, ?_⟩
    apply Subtype.ext; funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [circleParam, hcos_α]
    · rw [Subsingleton.elim j 0]
      change Real.sin α = p₀.1 1
      rw [hsin_α, abs_of_nonneg hy_nn]
  · refine ⟨2 * Real.pi - α, ⟨by linarith [hα_mem.2, Real.pi_pos], by linarith [hα_mem.1]⟩, ?_⟩
    apply Subtype.ext; funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [circleParam, Fin.cons_zero]
      have hc : Real.cos (2 * Real.pi - α) = Real.cos α := by
        have : 2 * Real.pi - α = -α + 2 * Real.pi := by ring
        rw [this, Real.cos_add_two_pi, Real.cos_neg]
      rw [hc, hcos_α]
    · rw [Subsingleton.elim j 0]
      change Real.sin (2 * Real.pi - α) = p₀.1 1
      have hs : Real.sin (2 * Real.pi - α) = -Real.sin α := by
        have : 2 * Real.pi - α = -α + 2 * Real.pi := by ring
        rw [this, Real.sin_add_two_pi, Real.sin_neg]
      rw [hs, hsin_α, abs_of_neg hy_neg]; ring

private lemma sphereSuspIntegralStep_pos_of_pos_at (n : ℕ)
    (I : SurfaceIntegralFunctional (UnitSphere (n + 1)))
    (hIH : ∀ {h : UnitSphere (n + 1) → ℝ} (hh : Continuous h),
      (∀ ω : UnitSphere (n + 1), 0 ≤ h ω) →
      (∃ ω₀ : UnitSphere (n + 1), 0 < h ω₀) →
      0 < I.eval h hh)
    {g : UnitSphere (n + 2) → ℝ} (hg : Continuous g)
    (hnn : ∀ p : UnitSphere (n + 2), 0 ≤ g p)
    (hex : ∃ p₀ : UnitSphere (n + 2), 0 < g p₀) :
    0 < (sphereSuspIntegralStep n I).eval g hg := by
  obtain ⟨p₀, hp₀⟩ := hex
  obtain ⟨p₁, hp₁_pos, hp₁_lt1⟩ :
      ∃ p₁ : UnitSphere (n + 2), 0 < g p₁ ∧ |p₁.1 0| < 1 := by
    have h0_sq_le : (p₀.1 0) ^ 2 ≤ 1 := by
      have hle : (p₀.1 0) ^ 2 ≤ vecNormSq p₀.1 :=
        Finset.single_le_sum (fun i _ => sq_nonneg (p₀.1 i)) (Finset.mem_univ 0)
      linarith [p₀.2]
    have h0_abs_le : |p₀.1 0| ≤ 1 := by
      have : |p₀.1 0| ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa [sq_abs] using h0_sq_le
      nlinarith [abs_nonneg (p₀.1 0)]
    rcases lt_or_eq_of_le h0_abs_le with hlt | heq_pole
    · exact ⟨p₀, hp₀, hlt⟩
    · have hsq1 : (p₀.1 0) ^ 2 = 1 := by
        have : |p₀.1 0| ^ 2 = 1 := by rw [heq_pole]; norm_num
        rwa [sq_abs] at this
      have hrest_zero : ∀ j : Fin (n + 2), p₀.1 j.succ = 0 := by
        intro j
        have hsum : (p₀.1 0) ^ 2 + ∑ k : Fin (n + 2), (p₀.1 k.succ) ^ 2 = 1 := by
          have := p₀.2; unfold vecNormSq at this
          rwa [Fin.sum_univ_succ] at this
        have hrest0 : (∑ k : Fin (n + 2), (p₀.1 k.succ) ^ 2) = 0 := by linarith
        have hj_le : (p₀.1 j.succ) ^ 2 ≤ ∑ k : Fin (n + 2), (p₀.1 k.succ) ^ 2 :=
          Finset.single_le_sum (f := fun k : Fin (n + 2) => (p₀.1 k.succ) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        nlinarith [sq_nonneg (p₀.1 j.succ)]
      let ω_eq : UnitSphere (n + 1) := unitSphereNorthPole (n + 1)
      let rotCurve : ℝ → UnitSphere (n + 2) := fun δ =>
        ⟨Fin.cons (Real.cos δ * p₀.1 0) (fun j => Real.sin δ * ω_eq.1 j), by
          unfold vecNormSq
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          have hpull :
              (∑ j : Fin (n + 2), (Real.sin δ * ω_eq.1 j) ^ 2) =
                (Real.sin δ) ^ 2 * vecNormSq ω_eq.1 := by
            unfold vecNormSq; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun _ _ => by ring)
          rw [hpull, ω_eq.2, mul_one]
          have : (Real.cos δ * p₀.1 0) ^ 2 = (Real.cos δ) ^ 2 * (p₀.1 0) ^ 2 := by ring
          rw [this, hsq1, mul_one]
          exact Real.cos_sq_add_sin_sq δ⟩
      have hrot0 : rotCurve 0 = p₀ := by
        apply Subtype.ext; funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [rotCurve]
        · simp [rotCurve, hrest_zero j]
      have hrot_cont : Continuous (fun δ : ℝ => g (rotCurve δ)) := by
        refine hg.comp (Continuous.subtype_mk (continuous_pi (fun i => ?_)) _)
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.cons_zero]
          exact Real.continuous_cos.mul continuous_const
        · simp only [Fin.cons_succ]
          exact Real.continuous_sin.mul continuous_const
      have hc0 := hrot_cont.continuousAt (x := (0 : ℝ))
      rw [Metric.continuousAt_iff] at hc0
      obtain ⟨η, hη_pos, hη⟩ := hc0 (g p₀ / 2) (half_pos hp₀)
      set δ₀ : ℝ := min (η / 2) (Real.pi / 4)
      have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hη_pos) (by positivity [Real.pi_pos])
      have hδ₀_lt_η : dist δ₀ 0 < η := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hδ₀_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη_pos)
      have hgp : 0 < g (rotCurve δ₀) := by
        have hd := hη hδ₀_lt_η
        rw [hrot0, Real.dist_eq] at hd
        linarith [(abs_lt.mp hd).1]
      refine ⟨rotCurve δ₀, hgp, ?_⟩
      change |Real.cos δ₀ * p₀.1 0| < 1
      rw [abs_mul, heq_pole, mul_one]
      have hδ₀_le : δ₀ ≤ Real.pi / 4 := min_le_right _ _
      have hsin_pos : 0 < Real.sin δ₀ :=
        Real.sin_pos_of_pos_of_lt_pi hδ₀_pos (by linarith [Real.pi_pos])
      have hcos_sq_lt : (Real.cos δ₀) ^ 2 < 1 := by
        have := Real.sin_sq_add_cos_sq δ₀
        nlinarith [sq_pos_of_pos hsin_pos]
      have hcos_pos : 0 < Real.cos δ₀ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      rw [abs_of_pos hcos_pos]
      nlinarith
  have hp₁_bounds : -1 < p₁.1 0 ∧ p₁.1 0 < 1 := abs_lt.mp hp₁_lt1
  let φ₀ : ℝ := Real.arccos (p₁.1 0)
  have hcos_φ₀ : Real.cos φ₀ = p₁.1 0 :=
    Real.cos_arccos (le_of_lt hp₁_bounds.1) (le_of_lt hp₁_bounds.2)
  have hsin_φ₀_pos : 0 < Real.sin φ₀ := by
    rw [Real.sin_arccos]
    exact Real.sqrt_pos.mpr (by nlinarith [hp₁_bounds.1, hp₁_bounds.2])
  have hsin_φ₀_sq : (Real.sin φ₀) ^ 2 = 1 - (p₁.1 0) ^ 2 := by
    rw [Real.sin_arccos]
    exact Real.sq_sqrt (by nlinarith [hp₁_bounds.1, hp₁_bounds.2])
  let ω₀ : UnitSphere (n + 1) :=
    ⟨fun j => p₁.1 j.succ / Real.sin φ₀, by
      unfold vecNormSq
      have hsum_p₁ : (p₁.1 0) ^ 2 + ∑ j : Fin (n + 2), (p₁.1 j.succ) ^ 2 = 1 := by
        have := p₁.2; unfold vecNormSq at this
        rwa [Fin.sum_univ_succ] at this
      simp_rw [div_pow, div_eq_mul_inv, ← Finset.sum_mul, hsin_φ₀_sq]
      have h1 : (∑ j : Fin (n + 2), (p₁.1 j.succ) ^ 2) = 1 - (p₁.1 0) ^ 2 := by linarith
      rw [h1, mul_inv_cancel₀ (by nlinarith [sq_pos_of_pos hsin_φ₀_pos])]⟩
  have hsusp_eq : sphereSusp n φ₀ ω₀ = p₁ := by
    apply Subtype.ext; funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [sphereSusp, hcos_φ₀]
    · simp only [sphereSusp, Fin.cons_succ, ω₀]
      exact mul_div_cancel₀ _ (ne_of_gt hsin_φ₀_pos)
  have hφ₀_mem : φ₀ ∈ Set.Icc 0 Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hfI := continuous_sphereSusp_integral n I hg
  have hslice_pos :
      0 < I.eval (fun ω => g (sphereSusp n φ₀ ω)) (continuous_sphereSusp_slice n hg φ₀) :=
    hIH _ (fun ω => hnn (sphereSusp n φ₀ ω)) ⟨ω₀, by rwa [hsusp_eq]⟩
  rw [sphereSuspIntegralStep_eval]
  refine cInt_pos_of_pos_at Real.pi_pos
    (contOn_pt_mul (contOn_pt_pow Real.continuous_sin.continuousOn (n + 1)) hfI.continuousOn)
    (fun φ hφ => mul_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2) _)
      (I.nonneg_of_pointwise _ _ (fun ω => hnn (sphereSusp n φ ω))))
    hφ₀_mem
    (mul_pos (pow_pos hsin_φ₀_pos _) hslice_pos)

/-- **Faithfulness of `sphereRiemannianIntegral n` on `UnitSphere (n + 1)` (`∀ n : ℕ`)**:
Every nonnegative continuous function `g : UnitSphere (n + 1) → ℝ` that is strictly positive at
some point `p₀ : UnitSphere (n + 1)` has strictly positive spherical integral. -/
theorem sphereRiemannianIntegral_pos_of_pos_at :
    ∀ (n : ℕ) {g : UnitSphere (n + 1) → ℝ} (hg : Continuous g),
      (∀ p : UnitSphere (n + 1), 0 ≤ g p) →
      (∃ p₀ : UnitSphere (n + 1), 0 < g p₀) →
      0 < (sphereRiemannianIntegral n).eval g hg
  | 0, g, hg, hnn, ⟨p₀, hp₀⟩ => by
      obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ := exists_circleParam_eq p₀
      change 0 < cInt 0 (2 * Real.pi) (fun θ => g (circleParam θ))
      refine cInt_pos_of_pos_at (by positivity [Real.pi_pos])
        (hg.comp continuous_circleParam).continuousOn
        (fun θ _ => hnn (circleParam θ)) hθ₀_mem ?_
      rwa [hθ₀_eq]
  | n + 1, g, hg, hnn, hex =>
      sphereSuspIntegralStep_pos_of_pos_at n (sphereRiemannianIntegral n)
        (fun hh h1 h2 => sphereRiemannianIntegral_pos_of_pos_at n hh h1 h2)
        hg hnn hex

lemma sphereRiemannianIntegral_vol_pos (n : ℕ) :
    0 < (sphereRiemannianIntegral n).eval (fun _ => (1 : ℝ)) (pcont_const 1) :=
  sphereRiemannianIntegral_pos_of_pos_at n (pcont_const 1)
    (fun _ => zero_le_one) ⟨unitSphereNorthPole (n + 1), zero_lt_one⟩

lemma sphereRiemannianIntegral_faithful (n : ℕ)
    {g : UnitSphere (n + 1) → ℝ} (hg : Continuous g)
    (hnn : ∀ p : UnitSphere (n + 1), 0 ≤ g p)
    (hzero : (sphereRiemannianIntegral n).eval g hg = 0) :
    ∀ p : UnitSphere (n + 1), g p = 0 := by
  intro p
  rcases eq_or_lt_of_le (hnn p) with heq | hpos
  · exact heq.symm
  · exfalso
    have := sphereRiemannianIntegral_pos_of_pos_at n hg hnn ⟨p, hpos⟩
    linarith

/-! ## Section 2: Inductive Spherical Tangential Stokes & Sharp Spherical Poincaré `λ₁(S^{n+1}) = n + 1` -/

/-- Tangential projector `(I - y yᵀ)_{i j}` onto `T_y S^d` for `y ∈ ℝ^{d + 1}`. -/
def sphereProj {k : ℕ} (y : Fin k → ℝ) (i j : Fin k) : ℝ :=
  (if i = j then 1 else 0) - y i * y j

/-- Spherical tangential divergence `∑_{i, j} ∂_j W_i(y) (I - y yᵀ)_{j i}`. -/
def sphereDiv {k : ℕ} (DW : (Fin k → ℝ) → Fin k → Fin k → ℝ) (y : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k, DW y i j * sphereProj y j i

lemma continuous_sphereProj_entry (d : ℕ) (a b : Fin (d + 1)) :
    Continuous (fun ω : UnitSphere d => sphereProj ω.1 a b) := by
  unfold sphereProj
  exact pcont_sub (pcont_const (if a = b then (1 : ℝ) else 0))
    (pcont_mul (continuous_unitSphere_coord d a) (continuous_unitSphere_coord d b))

lemma continuous_sphereDiv {n : ℕ}
    {U : Set (Fin (n + 2) → ℝ)}
    (hsub : ∀ p : UnitSphere (n + 1), p.1 ∈ U)
    {W : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ}
    {DW : (Fin (n + 2) → ℝ) → Fin (n + 2) → Fin (n + 2) → ℝ}
    (hDW : ∀ i : Fin (n + 2), HasContPartialsOn U (fun y => W y i) (fun y j => DW y i j)) :
    Continuous (fun p : UnitSphere (n + 1) => sphereDiv DW p.1) := by
  unfold sphereDiv
  refine continuous_finsetSum Finset.univ (fun i _ =>
    continuous_finsetSum Finset.univ (fun j _ => ?_))
  have h1 : Continuous (fun p : UnitSphere (n + 1) => DW p.1 i j) :=
    ((hDW i).grad_contOn j).comp_continuous (continuous_unitSphere_val (n + 1)) hsub
  exact pcont_mul h1 (continuous_sphereProj_entry (n + 1) j i)

lemma continuous_sphereGradNormSq {n : ℕ}
    {U : Set (Fin (n + 2) → ℝ)}
    (hsub : ∀ p : UnitSphere (n + 1), p.1 ∈ U)
    {u : (Fin (n + 2) → ℝ) → ℝ} {du : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ}
    (hdu : HasContPartialsOn U u du) :
    Continuous (fun p : UnitSphere (n + 1) =>
      vecNormSq (fun i => ∑ j : Fin (n + 2), sphereProj p.1 i j * du p.1 j)) := by
  refine continuous_vecNormSq_of_coord (fun i =>
    continuous_finsetSum Finset.univ (fun j _ => ?_))
  have h1 : Continuous (fun p : UnitSphere (n + 1) => du p.1 j) :=
    (hdu.grad_contOn j).comp_continuous (continuous_unitSphere_val (n + 1)) hsub
  exact pcont_mul (continuous_sphereProj_entry (n + 1) i j) h1

/-- Base `S^1` tangential Stokes theorem. -/
private lemma sphereCircleIntegral_stokes
    {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    (hsub : ∀ p : UnitSphere 1, p.1 ∈ U)
    {W : (Fin 2 → ℝ) → Fin 2 → ℝ}
    {DW : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ}
    (hDW : ∀ i : Fin 2, HasContPartialsOn U (fun y => W y i) (fun y j => DW y i j))
    (hTan : ∀ p : UnitSphere 1, (∑ i : Fin 2, W p.1 i * p.1 i) = 0) :
    sphereCircleIntegral.eval (fun p => sphereDiv DW p.1)
      (continuous_sphereDiv (n := 0) hsub hDW) = 0 := by
  let F : ℝ → ℝ := fun θ =>
    W (circleParam θ).1 0 * (-Real.sin θ) + W (circleParam θ).1 1 * Real.cos θ
  let f : ℝ → ℝ := fun θ => sphereDiv DW (circleParam θ).1
  have hγ_d : ∀ θ : ℝ, ∀ k : Fin 2,
      HasDerivAt (fun s => (circleParam s).1 k)
        ((Fin.cons (-Real.sin θ) (fun _ : Fin 1 => Real.cos θ) : Fin 2 → ℝ) k) θ := by
    intro θ k
    refine Fin.cases ?_ (fun j => ?_) k
    · simpa [circleParam] using Real.hasDerivAt_cos θ
    · rw [Subsingleton.elim j 0]
      simpa [circleParam] using Real.hasDerivAt_sin θ
  have hF_deriv : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), HasDerivAt F (f θ) θ := by
    intro θ _
    have hd0 := (hDW 0).hasDerivAt_curve hU (hsub (circleParam θ)) (hγ_d θ)
    have hd1 := (hDW 1).hasDerivAt_curve hU (hsub (circleParam θ)) (hγ_d θ)
    have h1 := hasDerivAt_pt_mul hd0 (Real.hasDerivAt_sin θ).neg
    have h2 := hasDerivAt_pt_mul hd1 (Real.hasDerivAt_cos θ)
    refine (h1.add h2).congr_deriv ?_
    have htan_θ := hTan (circleParam θ)
    set y : Fin 2 → ℝ := (circleParam θ).1
    have hy0 : y 0 = Real.cos θ := rfl
    have hy1 : y 1 = Real.sin θ := rfl
    have hcs := Real.cos_sq_add_sin_sq θ
    change ((∑ j : Fin 2, DW y 0 j *
        (Fin.cons (-Real.sin θ) (fun _ : Fin 1 => Real.cos θ) : Fin 2 → ℝ) j) * (-Real.sin θ) +
      W y 0 * (-Real.cos θ)) +
      ((∑ j : Fin 2, DW y 1 j *
        (Fin.cons (-Real.sin θ) (fun _ : Fin 1 => Real.cos θ) : Fin 2 → ℝ) j) * Real.cos θ +
      W y 1 * (-Real.sin θ)) = sphereDiv DW y
    change (∑ i : Fin 2, W y i * y i) = 0 at htan_θ
    unfold sphereDiv sphereProj
    simp only [Fin.sum_univ_two, Fin.cons_zero, Fin.cons_one, hy0, hy1, Fin.isValue,
      ↓reduceIte, zero_ne_one, one_ne_zero] at htan_θ ⊢
    linear_combination -htan_θ + (DW y 0 0 + DW y 1 1) * hcs
  have hf_cont : ContinuousOn f (Set.Icc 0 (2 * Real.pi)) :=
    ((continuous_sphereDiv (n := 0) hsub hDW).comp continuous_circleParam).continuousOn
  have hper_γ : circleParam (2 * Real.pi) = circleParam 0 := by
    apply Subtype.ext; funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> simp [circleParam]
  have hF_per : F (2 * Real.pi) = F 0 := by
    dsimp [F]; rw [hper_γ]; simp
  rw [sphereCircleIntegral_eval]
  change cInt 0 (2 * Real.pi) f = 0
  rw [cInt_deriv_eq_sub (by positivity [Real.pi_pos]) hf_cont hF_deriv, hF_per, sub_self]

/-- Opaque-`I` suspension step for spherical tangential Stokes (avoids unfolding recursion). -/
private lemma sphereStokes_susp_step (n : ℕ)
    (I : SurfaceIntegralFunctional (UnitSphere (n + 1)))
    (hIH :
      ∀ {Uφ : Set (Fin (n + 2) → ℝ)} (_ : IsOpen Uφ)
        (hsubφ : ∀ ω : UnitSphere (n + 1), ω.1 ∈ Uφ)
        {V : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ}
        {DV : (Fin (n + 2) → ℝ) → Fin (n + 2) → Fin (n + 2) → ℝ}
        (_ : ∀ a : Fin (n + 2), ContinuousOn (fun z => V z a) Uφ)
        (hDV : ∀ a : Fin (n + 2), HasContPartialsOn Uφ (fun z => V z a) (fun z j => DV z a j))
        (_ : ∀ ω : UnitSphere (n + 1), (∑ a : Fin (n + 2), V ω.1 a * ω.1 a) = 0),
        I.eval (fun ω => sphereDiv DV ω.1) (continuous_sphereDiv hsubφ hDV) = 0)
    {U : Set (Fin (n + 3) → ℝ)} (hU : IsOpen U)
    (hsub : ∀ p : UnitSphere (n + 2), p.1 ∈ U)
    {W : (Fin (n + 3) → ℝ) → Fin (n + 3) → ℝ}
    {DW : (Fin (n + 3) → ℝ) → Fin (n + 3) → Fin (n + 3) → ℝ}
    (hW_cont : ∀ i : Fin (n + 3), ContinuousOn (fun y => W y i) U)
    (hDW : ∀ i : Fin (n + 3), HasContPartialsOn U (fun y => W y i) (fun y j => DW y i j))
    (hTan : ∀ p : UnitSphere (n + 2), (∑ i : Fin (n + 3), W p.1 i * p.1 i) = 0) :
    (sphereSuspIntegralStep n I).eval (fun p => sphereDiv DW p.1)
      (continuous_sphereDiv (n := n + 1) hsub hDW) = 0 := by
  have hpi : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
  let Frad : ℝ × UnitSphere (n + 1) → ℝ := fun q =>
    -Real.sin q.1 * W (sphereSusp n q.1 q.2).1 0 +
      Real.cos q.1 * ∑ a : Fin (n + 2), W (sphereSusp n q.1 q.2).1 a.succ * q.2.1 a
  have hW_susp_cont : ∀ i : Fin (n + 3),
      Continuous (fun q : ℝ × UnitSphere (n + 1) => W (sphereSusp n q.1 q.2).1 i) :=
    fun i => (hW_cont i).comp_continuous
      ((continuous_unitSphere_val (n + 2)).comp (continuous_sphereSusp n))
      (fun q => hsub (sphereSusp n q.1 q.2))
  have hDW_susp_cont : ∀ i j : Fin (n + 3),
      Continuous (fun q : ℝ × UnitSphere (n + 1) => DW (sphereSusp n q.1 q.2).1 i j) :=
    fun i j => ((hDW i).grad_contOn j).comp_continuous
      ((continuous_unitSphere_val (n + 2)).comp (continuous_sphereSusp n))
      (fun q => hsub (sphereSusp n q.1 q.2))
  have hFrad_cont : Continuous Frad := by
    dsimp [Frad]
    exact pcont_add
      (pcont_mul (Real.continuous_sin.comp continuous_fst).neg (hW_susp_cont 0))
      (pcont_mul (Real.continuous_cos.comp continuous_fst)
        (continuous_finsetSum Finset.univ (fun a _ =>
          pcont_mul (hW_susp_cont a.succ)
            ((continuous_unitSphere_coord (n + 1) a).comp continuous_snd))))
  let Fslice : ℝ × UnitSphere (n + 1) → ℝ := fun q =>
    (Real.sin q.1) ^ (n + 1) * Frad q
  have hFslice_cont : Continuous Fslice :=
    pcont_mul ((Real.continuous_sin.pow (n + 1)).comp continuous_fst) hFrad_cont
  let dPsi : ℝ → UnitSphere (n + 1) → Fin (n + 3) → ℝ := fun φ ω =>
    Fin.cons (-Real.sin φ) (fun a => Real.cos φ * ω.1 a)
  let Fslice' : ℝ × UnitSphere (n + 1) → ℝ := fun q =>
    ((n + 1 : ℕ) : ℝ) * (Real.sin q.1) ^ n * Real.cos q.1 * Frad q +
      (Real.sin q.1) ^ (n + 1) *
        ∑ i : Fin (n + 3), ∑ j : Fin (n + 3),
          DW (sphereSusp n q.1 q.2).1 i j * dPsi q.1 q.2 j * dPsi q.1 q.2 i
  have hdPsi_cont : ∀ i : Fin (n + 3),
      Continuous (fun q : ℝ × UnitSphere (n + 1) => dPsi q.1 q.2 i) := by
    intro i
    refine Fin.cases ?_ (fun a => ?_) i
    · simp only [dPsi, Fin.cons_zero]
      exact (Real.continuous_sin.comp continuous_fst).neg
    · simp only [dPsi, Fin.cons_succ]
      exact (Real.continuous_cos.comp continuous_fst).mul
        ((continuous_unitSphere_coord (n + 1) a).comp continuous_snd)
  have hFslice'_cont : Continuous Fslice' := by
    dsimp [Fslice']
    refine pcont_add
      (pcont_mul
        (pcont_mul
          (pcont_const_mul ((n + 1 : ℕ) : ℝ) ((Real.continuous_sin.pow n).comp continuous_fst))
          (Real.continuous_cos.comp continuous_fst))
        hFrad_cont)
      (pcont_mul ((Real.continuous_sin.pow (n + 1)).comp continuous_fst)
        (continuous_finsetSum Finset.univ (fun i _ =>
          continuous_finsetSum Finset.univ (fun j _ =>
            pcont_mul (pcont_mul (hDW_susp_cont i j) (hdPsi_cont j)) (hdPsi_cont i)))))
  have hsusp_d : ∀ (φ : ℝ) (ω : UnitSphere (n + 1)) (k : Fin (n + 3)),
      HasDerivAt (fun s => (sphereSusp n s ω).1 k) (dPsi φ ω k) φ := by
    intro φ ω k
    refine Fin.cases ?_ (fun a => ?_) k
    · simpa [sphereSusp, dPsi] using Real.hasDerivAt_cos φ
    · simp only [sphereSusp, dPsi, Fin.cons_succ]
      exact (Real.hasDerivAt_sin φ).mul_const (ω.1 a)
  have hFslice_deriv :
      ∀ (φ : ℝ) (ω : UnitSphere (n + 1)),
        HasDerivAt (fun s => Fslice (s, ω)) (Fslice' (φ, ω)) φ := by
    intro φ ω
    have hW_d : ∀ i : Fin (n + 3),
        HasDerivAt (fun s => W (sphereSusp n s ω).1 i)
          (∑ j : Fin (n + 3), DW (sphereSusp n φ ω).1 i j * dPsi φ ω j) φ :=
      fun i => (hDW i).hasDerivAt_curve hU (hsub (sphereSusp n φ ω)) (hsusp_d φ ω)
    have hsum_d :
        HasDerivAt (fun s => ∑ a : Fin (n + 2), W (sphereSusp n s ω).1 a.succ * ω.1 a)
          (∑ a : Fin (n + 2),
            (∑ j : Fin (n + 3), DW (sphereSusp n φ ω).1 a.succ j * dPsi φ ω j) * ω.1 a) φ := by
      have hd := HasDerivAt.sum (u := (Finset.univ : Finset (Fin (n + 2))))
        (fun a _ => (hW_d a.succ).mul_const (ω.1 a))
      have hfn : (∑ a : Fin (n + 2), fun s : ℝ => W (sphereSusp n s ω).1 a.succ * ω.1 a) =
          (fun s : ℝ => ∑ a : Fin (n + 2), W (sphereSusp n s ω).1 a.succ * ω.1 a) := by
        funext s; simp
      rwa [hfn] at hd
    have hFrad_d :
        HasDerivAt (fun s => Frad (s, ω))
          (∑ i : Fin (n + 3), ∑ j : Fin (n + 3),
            DW (sphereSusp n φ ω).1 i j * dPsi φ ω j * dPsi φ ω i) φ := by
      have h1 := hasDerivAt_pt_mul (Real.hasDerivAt_sin φ).neg (hW_d 0)
      have h2 := hasDerivAt_pt_mul (Real.hasDerivAt_cos φ) hsum_d
      refine (h1.add h2).congr_deriv ?_
      have htan_y := hTan (sphereSusp n φ ω)
      set y : Fin (n + 3) → ℝ := (sphereSusp n φ ω).1
      have hy0 : y 0 = Real.cos φ := rfl
      have hysucc : ∀ a : Fin (n + 2), y a.succ = Real.sin φ * ω.1 a := fun _ => rfl
      change (∑ i : Fin (n + 3), W y i * y i) = 0 at htan_y
      rw [Fin.sum_univ_succ, hy0] at htan_y
      have hmul_sin :
          (∑ a : Fin (n + 2), W y a.succ * y a.succ) =
            Real.sin φ * (∑ a : Fin (n + 2), W y a.succ * ω.1 a) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun a _ => by rw [hysucc a]; ring)
      rw [hmul_sin] at htan_y
      change ((-Real.cos φ) * W y 0 +
          (-Real.sin φ) * (∑ j : Fin (n + 3), DW y 0 j * dPsi φ ω j)) +
        ((-Real.sin φ) * (∑ a : Fin (n + 2), W y a.succ * ω.1 a) +
          Real.cos φ * (∑ a : Fin (n + 2),
            (∑ j : Fin (n + 3), DW y a.succ j * dPsi φ ω j) * ω.1 a)) =
        ∑ i : Fin (n + 3), ∑ j : Fin (n + 3), DW y i j * dPsi φ ω j * dPsi φ ω i
      conv_rhs => rw [Fin.sum_univ_succ]
      have hd0 : dPsi φ ω 0 = -Real.sin φ := rfl
      have hdsucc : ∀ a : Fin (n + 2), dPsi φ ω a.succ = Real.cos φ * ω.1 a := fun _ => rfl
      have h0_rew :
          (-Real.sin φ) * (∑ j : Fin (n + 3), DW y 0 j * dPsi φ ω j) =
            ∑ j : Fin (n + 3), DW y 0 j * dPsi φ ω j * dPsi φ ω 0 := by
        rw [hd0, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      have hsum_rew :
          Real.cos φ * (∑ a : Fin (n + 2),
            (∑ j : Fin (n + 3), DW y a.succ j * dPsi φ ω j) * ω.1 a) =
          ∑ a : Fin (n + 2), ∑ j : Fin (n + 3),
            DW y a.succ j * dPsi φ ω j * dPsi φ ω a.succ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [hdsucc a, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [h0_rew, hsum_rew]
      linarith [htan_y]
    have hsin_pow := hasDerivAt_pt_pow (Real.hasDerivAt_sin φ) n
    exact (hasDerivAt_pt_mul hsin_pow hFrad_d).congr_deriv (by dsimp [Fslice'])
  have hslice_stokes :
      ∀ φ ∈ Set.Icc 0 Real.pi,
        I.eval
          (fun ω : UnitSphere (n + 1) => Fslice' (φ, ω))
          (hFslice'_cont.comp (continuous_const.prodMk continuous_id)) =
        (Real.sin φ) ^ (n + 1) *
          I.eval
            (fun ω : UnitSphere (n + 1) => sphereDiv DW (sphereSusp n φ ω).1)
            (continuous_sphereSusp_slice n (continuous_sphereDiv (n := n + 1) hsub hDW) φ) := by
    intro φ _
    let c_aff : Fin (n + 3) → ℝ := Fin.cons (Real.cos φ) (fun _ => 0)
    let M_aff : Fin (n + 3) → Fin (n + 2) → ℝ :=
      Fin.cons (fun _ => 0) (fun a b => if a = b then Real.sin φ else 0)
    let A_aff : (Fin (n + 2) → ℝ) → Fin (n + 3) → ℝ := fun z k =>
      c_aff k + ∑ b : Fin (n + 2), M_aff k b * z b
    have hA_cont : Continuous A_aff :=
      continuous_pi (fun k => continuous_const.add
        (continuous_finsetSum Finset.univ (fun b _ => continuous_const.mul (continuous_apply b))))
    have hA_on_sphere : ∀ ω : UnitSphere (n + 1), A_aff ω.1 = (sphereSusp n φ ω).1 := by
      intro ω; funext k
      refine Fin.cases ?_ (fun a => ?_) k
      · simp [A_aff, c_aff, M_aff, sphereSusp]
      · simp only [A_aff, c_aff, M_aff, sphereSusp, Fin.cons_succ, zero_add]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
        have hoff : ∑ b ∈ Finset.univ.erase a,
            (if a = b then Real.sin φ else 0) * ω.1 b = 0 :=
          Finset.sum_eq_zero (fun b hb => by simp [Ne.symm (Finset.ne_of_mem_erase hb)])
        rw [hoff, add_zero]; simp
    let Uφ : Set (Fin (n + 2) → ℝ) := A_aff ⁻¹' U
    have hUφ_open : IsOpen Uφ := hU.preimage hA_cont
    have hUφ_sub : ∀ ω : UnitSphere (n + 1), ω.1 ∈ Uφ := by
      intro ω; show A_aff ω.1 ∈ U; rw [hA_on_sphere ω]; exact hsub (sphereSusp n φ ω)
    let Wa : Fin (n + 2) → (Fin (n + 2) → ℝ) → ℝ := fun a z => W (A_aff z) a.succ
    let dWa : Fin (n + 2) → (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ := fun a z j =>
      ∑ k : Fin (n + 3), DW (A_aff z) a.succ k * M_aff k j
    have hdWa : ∀ a : Fin (n + 2), HasContPartialsOn Uφ (Wa a) (dWa a) :=
      fun a => (hDW a.succ).comp_affine c_aff M_aff (fun _ hz => hz)
    have hWa_c : ∀ a : Fin (n + 2), ContinuousOn (Wa a) Uφ :=
      fun a => (hW_cont a.succ).comp hA_cont.continuousOn (fun _ hz => hz)
    let dotW : (Fin (n + 2) → ℝ) → ℝ := fun z => ∑ b : Fin (n + 2), Wa b z * z b
    let dDotW : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ := fun z j =>
      ∑ b : Fin (n + 2), (dWa b z j * z b + Wa b z * (if j = b then 1 else 0))
    have hdDotW : HasContPartialsOn Uφ dotW dDotW :=
      HasContPartialsOn.finsetSum Finset.univ (fun b _ =>
        (hdWa b).mul (hWa_c b) (continuous_apply b).continuousOn (HasContPartialsOn.coord Uφ b))
    have hdotW_c : ContinuousOn dotW Uφ :=
      continuousOn_finsetSum Finset.univ (fun b _ => (hWa_c b).mul (continuous_apply b).continuousOn)
    let Vφ : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ := fun z a => Wa a z - dotW z * z a
    let DVφ : (Fin (n + 2) → ℝ) → Fin (n + 2) → Fin (n + 2) → ℝ := fun z a j =>
      dWa a z j - (dDotW z j * z a + dotW z * (if j = a then 1 else 0))
    have hDVφ : ∀ a : Fin (n + 2), HasContPartialsOn Uφ (fun z => Vφ z a) (fun z j => DVφ z a j) :=
      fun a => (hdWa a).sub (hdDotW.mul hdotW_c (continuous_apply a).continuousOn
        (HasContPartialsOn.coord Uφ a))
    have hVφ_c : ∀ a : Fin (n + 2), ContinuousOn (fun z => Vφ z a) Uφ :=
      fun a => (hWa_c a).sub (hdotW_c.mul (continuous_apply a).continuousOn)
    have hVφ_tan : ∀ ω : UnitSphere (n + 1), (∑ a : Fin (n + 2), Vφ ω.1 a * ω.1 a) = 0 := by
      intro ω
      dsimp [Vφ, dotW]
      have hpt : ∀ a : Fin (n + 2),
          (Wa a ω.1 - (∑ b : Fin (n + 2), Wa b ω.1 * ω.1 b) * ω.1 a) * ω.1 a =
            Wa a ω.1 * ω.1 a - (∑ b : Fin (n + 2), Wa b ω.1 * ω.1 b) * (ω.1 a) ^ 2 :=
        fun _ => by ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change (∑ a, Wa a ω.1 * ω.1 a) - (∑ b, Wa b ω.1 * ω.1 b) * vecNormSq ω.1 = 0
      rw [ω.2, mul_one, sub_self]
    have hstokes_sub := hIH hUφ_open hUφ_sub hVφ_c hDVφ hVφ_tan
    have hpt_div :
        ∀ ω : UnitSphere (n + 1),
          Fslice' (φ, ω) + (Real.sin φ) ^ n * sphereDiv DVφ ω.1 =
            (Real.sin φ) ^ (n + 1) * sphereDiv DW (sphereSusp n φ ω).1 := by
      intro ω
      set y : Fin (n + 3) → ℝ := (sphereSusp n φ ω).1
      have hy0 : y 0 = Real.cos φ := rfl
      have hysucc : ∀ a : Fin (n + 2), y a.succ = Real.sin φ * ω.1 a := fun _ => rfl
      have hd0 : dPsi φ ω 0 = -Real.sin φ := rfl
      have hdsucc : ∀ a : Fin (n + 2), dPsi φ ω a.succ = Real.cos φ * ω.1 a := fun _ => rfl
      have hM_simp : ∀ (a j : Fin (n + 2)),
          dWa a ω.1 j = Real.sin φ * DW y a.succ j.succ := by
        intro a j
        dsimp [dWa]
        rw [hA_on_sphere ω, Fin.sum_univ_succ]
        simp only [M_aff, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        have hoff : ∑ b ∈ Finset.univ.erase j,
            DW y a.succ b.succ * (if b = j then Real.sin φ else 0) = 0 :=
          Finset.sum_eq_zero (fun b hb => by simp [Finset.ne_of_mem_erase hb])
        rw [hoff, add_zero]; simp; ring
      have hP_orth : ∀ j : Fin (n + 2),
          (∑ a : Fin (n + 2), ω.1 a * sphereProj ω.1 j a) = 0 := by
        intro j
        unfold sphereProj
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have h1 : (∑ a : Fin (n + 2), ω.1 a * (if j = a then (1 : ℝ) else 0)) = ω.1 j := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
          have hoff : ∑ a ∈ Finset.univ.erase j, ω.1 a * (if j = a then 1 else 0) = 0 :=
            Finset.sum_eq_zero (fun a ha => by simp [Ne.symm (Finset.ne_of_mem_erase ha)])
          rw [hoff, add_zero]; simp
        have h2 : (∑ a : Fin (n + 2), ω.1 a * (ω.1 j * ω.1 a)) = ω.1 j := by
          have : ∀ a : Fin (n + 2), ω.1 a * (ω.1 j * ω.1 a) = ω.1 j * (ω.1 a) ^ 2 :=
            fun _ => by ring
          simp_rw [this, ← Finset.mul_sum]
          change ω.1 j * vecNormSq ω.1 = ω.1 j
          rw [ω.2, mul_one]
        rw [h1, h2, sub_self]
      have hP_tr : (∑ a : Fin (n + 2), sphereProj ω.1 a a) = ((n + 1 : ℕ) : ℝ) := by
        unfold sphereProj
        simp only [↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        simp_rw [← sq]
        change ((n + 2 : ℕ) : ℝ) - vecNormSq ω.1 = ((n + 1 : ℕ) : ℝ)
        rw [ω.2]; push_cast; ring
      have hdiv_Vφ :
          sphereDiv DVφ ω.1 =
            Real.sin φ * (∑ a : Fin (n + 2), ∑ j : Fin (n + 2),
              DW y a.succ j.succ * sphereProj ω.1 j a) -
            ((n + 1 : ℕ) : ℝ) * dotW ω.1 := by
        unfold sphereDiv
        simp_rw [DVφ, hM_simp, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hmid :
            (∑ a : Fin (n + 2), ∑ j : Fin (n + 2),
              dDotW ω.1 j * ω.1 a * sphereProj ω.1 j a) = 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero (fun j _ => ?_)
          have : ∀ a : Fin (n + 2), dDotW ω.1 j * ω.1 a * sphereProj ω.1 j a =
              dDotW ω.1 j * (ω.1 a * sphereProj ω.1 j a) := fun _ => by ring
          simp_rw [this, ← Finset.mul_sum, hP_orth j, mul_zero]
        have hlast :
            (∑ a : Fin (n + 2), ∑ j : Fin (n + 2),
              dotW ω.1 * (if j = a then (1 : ℝ) else 0) * sphereProj ω.1 j a) =
            ((n + 1 : ℕ) : ℝ) * dotW ω.1 := by
          have ha : ∀ a : Fin (n + 2),
              (∑ j : Fin (n + 2),
                dotW ω.1 * (if j = a then (1 : ℝ) else 0) * sphereProj ω.1 j a) =
              dotW ω.1 * sphereProj ω.1 a a := by
            intro a
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
            have hoff : ∑ j ∈ Finset.univ.erase a,
                dotW ω.1 * (if j = a then (1 : ℝ) else 0) * sphereProj ω.1 j a = 0 :=
              Finset.sum_eq_zero (fun j hj => by simp [Finset.ne_of_mem_erase hj])
            rw [hoff, add_zero]; simp
          simp_rw [ha, ← Finset.mul_sum, hP_tr, mul_comm]
        have hlead :
            (∑ a : Fin (n + 2), ∑ j : Fin (n + 2),
              Real.sin φ * DW y a.succ j.succ * sphereProj ω.1 j a) =
            Real.sin φ * (∑ a : Fin (n + 2), ∑ j : Fin (n + 2),
              DW y a.succ j.succ * sphereProj ω.1 j a) := by
          simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [hmid, hlast, hlead]; ring
      have hdot_eq : dotW ω.1 = Real.cos φ * Frad (φ, ω) := by
        have htan_y := hTan (sphereSusp n φ ω)
        change (∑ i : Fin (n + 3), W y i * y i) = 0 at htan_y
        rw [Fin.sum_univ_succ, hy0] at htan_y
        have h1 : dotW ω.1 = ∑ a : Fin (n + 2), W y a.succ * ω.1 a := by
          dsimp [dotW, Wa]; rw [hA_on_sphere ω]
        have htan_simp : W y 0 * Real.cos φ + Real.sin φ * dotW ω.1 = 0 := by
          rw [h1]
          have hmul : Real.sin φ * (∑ a : Fin (n + 2), W y a.succ * ω.1 a) =
              ∑ x : Fin (n + 2), W y x.succ * y x.succ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun a _ => by rw [hysucc a]; ring)
          rw [hmul]; exact htan_y
        have hFrad_eq : Frad (φ, ω) = -Real.sin φ * W y 0 + Real.cos φ * dotW ω.1 := by
          dsimp [Frad]; rw [h1]
        have hcs := Real.cos_sq_add_sin_sq φ
        rw [hFrad_eq]
        linear_combination Real.sin φ * htan_simp - dotW ω.1 * hcs
      have hproj_decomp :
          sphereDiv DW y =
            (∑ i : Fin (n + 3), ∑ j : Fin (n + 3), DW y i j * dPsi φ ω j * dPsi φ ω i) +
            (∑ a : Fin (n + 2), ∑ b : Fin (n + 2), DW y a.succ b.succ * sphereProj ω.1 b a) := by
        unfold sphereDiv
        have hcs := Real.cos_sq_add_sin_sq φ
        have h0 :
            (∑ j : Fin (n + 3), DW y 0 j * sphereProj y j 0) =
              ∑ j : Fin (n + 3), DW y 0 j * dPsi φ ω j * dPsi φ ω 0 := by
          conv_lhs => rw [Fin.sum_univ_succ]
          conv_rhs => rw [Fin.sum_univ_succ]
          congr 1
          · unfold sphereProj
            simp only [↓reduceIte, hy0, hd0]
            linear_combination -DW y 0 0 * hcs
          · refine Finset.sum_congr rfl (fun b _ => ?_)
            unfold sphereProj
            simp only [Fin.succ_ne_zero, ↓reduceIte, hy0, hysucc b, hd0, hdsucc b]
            ring
        have hsucc :
            ∀ a : Fin (n + 2),
              (∑ j : Fin (n + 3), DW y a.succ j * sphereProj y j a.succ) =
                (∑ j : Fin (n + 3), DW y a.succ j * dPsi φ ω j * dPsi φ ω a.succ) +
                (∑ b : Fin (n + 2), DW y a.succ b.succ * sphereProj ω.1 b a) := by
          intro a
          conv_lhs => rw [Fin.sum_univ_succ]
          conv_rhs => rw [Fin.sum_univ_succ]
          have h0a :
              DW y a.succ 0 * sphereProj y 0 a.succ =
                DW y a.succ 0 * dPsi φ ω 0 * dPsi φ ω a.succ := by
            have hne0 : (0 : Fin (n + 3)) ≠ a.succ := (Fin.succ_ne_zero a).symm
            unfold sphereProj
            simp only [hne0, ↓reduceIte, hy0, hysucc a, hd0, hdsucc a]
            ring
          have hba :
              (∑ b : Fin (n + 2), DW y a.succ b.succ * sphereProj y b.succ a.succ) =
                (∑ b : Fin (n + 2), DW y a.succ b.succ * dPsi φ ω b.succ * dPsi φ ω a.succ) +
                (∑ b : Fin (n + 2), DW y a.succ b.succ * sphereProj ω.1 b a) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun b _ => ?_)
            unfold sphereProj
            simp only [Fin.succ_inj, hysucc a, hysucc b, hdsucc a, hdsucc b]
            by_cases hba_eq : b = a
            · subst hba_eq
              simp only [↓reduceIte]
              linear_combination -DW y b.succ b.succ * (ω.1 b) ^ 2 * hcs
            · simp only [hba_eq, ↓reduceIte]
              linear_combination -DW y a.succ b.succ * ω.1 b * ω.1 a * hcs
          rw [h0a, hba]; ring
        rw [Fin.sum_univ_succ, h0]
        conv_rhs => rw [Fin.sum_univ_succ]
        simp_rw [hsucc, Finset.sum_add_distrib]
        ring
      change (((n + 1 : ℕ) : ℝ) * (Real.sin φ) ^ n * Real.cos φ * Frad (φ, ω) +
          (Real.sin φ) ^ (n + 1) *
            ∑ i : Fin (n + 3), ∑ j : Fin (n + 3), DW y i j * dPsi φ ω j * dPsi φ ω i) +
        (Real.sin φ) ^ n * sphereDiv DVφ ω.1 =
        (Real.sin φ) ^ (n + 1) * sphereDiv DW y
      rw [hproj_decomp, hdiv_Vφ, hdot_eq]
      have hp1 : (Real.sin φ) ^ (n + 1) = (Real.sin φ) ^ n * Real.sin φ := pow_succ _ _
      rw [hp1]; ring
    have hcA : Continuous (fun ω : UnitSphere (n + 1) => Fslice' (φ, ω)) :=
      hFslice'_cont.comp (continuous_const.prodMk continuous_id)
    have hcB : Continuous (fun ω : UnitSphere (n + 1) => sphereDiv DVφ ω.1) :=
      continuous_sphereDiv hUφ_sub hDVφ
    have hcC : Continuous (fun ω : UnitSphere (n + 1) => sphereDiv DW (sphereSusp n φ ω).1) :=
      continuous_sphereSusp_slice n (continuous_sphereDiv (n := n + 1) hsub hDW) φ
    have hint_eq :=
      I.eval_congr (pcont_add hcA (pcont_const_mul ((Real.sin φ) ^ n) hcB))
        (pcont_const_mul ((Real.sin φ) ^ (n + 1)) hcC) hpt_div
    rw [I.map_add _ _ hcA (pcont_const_mul ((Real.sin φ) ^ n) hcB)
          (hab := pcont_add hcA (pcont_const_mul ((Real.sin φ) ^ n) hcB)),
      I.map_const_mul ((Real.sin φ) ^ n) _ hcB (hcf := pcont_const_mul _ hcB),
      I.map_const_mul ((Real.sin φ) ^ (n + 1)) _ hcC (hcf := pcont_const_mul _ hcC),
      hstokes_sub, mul_zero, add_zero] at hint_eq
    exact hint_eq
  let G : ℝ → ℝ := fun φ =>
    I.eval (fun ω => Fslice (φ, ω))
      (hFslice_cont.comp (continuous_const.prodMk continuous_id))
  let G' : ℝ → ℝ := fun φ =>
    I.eval (fun ω => Fslice' (φ, ω))
      (hFslice'_cont.comp (continuous_const.prodMk continuous_id))
  have hG_deriv : ∀ φ ∈ Set.Icc 0 Real.pi, HasDerivAt G (G' φ) φ :=
    fun φ _ => I.hasDerivAt_param hFslice_cont hFslice'_cont hFslice_deriv φ
  have hG'_cont : ContinuousOn G' (Set.Icc 0 Real.pi) :=
    (I.continuous_param hFslice'_cont).continuousOn
  have hG0 : G 0 = 0 := by
    dsimp [G, Fslice]
    rw [I.eval_congr _ (pcont_const 0) (fun ω => by simp), I.map_zero]
  have hGpi : G Real.pi = 0 := by
    dsimp [G, Fslice]
    rw [I.eval_congr _ (pcont_const 0) (fun ω => by simp), I.map_zero]
  rw [sphereSuspIntegralStep_eval]
  rw [← cInt_congr hpi hslice_stokes,
    cInt_deriv_eq_sub hpi hG'_cont hG_deriv, hGpi, hG0, sub_self]

/-- **Inductive Spherical Tangential Stokes Theorem (`∫_{S^{n+1}} div_{S^{n+1}} W = 0`, `∀ n : ℕ`)**. -/
theorem sphereRiemannianIntegral_stokes (n : ℕ) :
    ∀ {U : Set (Fin (n + 2) → ℝ)} (_ : IsOpen U)
      (hsub : ∀ p : UnitSphere (n + 1), p.1 ∈ U)
      {W : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ}
      {DW : (Fin (n + 2) → ℝ) → Fin (n + 2) → Fin (n + 2) → ℝ}
      (_ : ∀ i : Fin (n + 2), ContinuousOn (fun y => W y i) U)
      (hDW : ∀ i : Fin (n + 2), HasContPartialsOn U (fun y => W y i) (fun y j => DW y i j))
      (_ : ∀ p : UnitSphere (n + 1), (∑ i : Fin (n + 2), W p.1 i * p.1 i) = 0),
      (sphereRiemannianIntegral n).eval (fun p => sphereDiv DW p.1)
        (continuous_sphereDiv hsub hDW) = 0 := by
  induction n with
  | zero =>
      intro U hU hsub W DW _ hDW hTan
      exact sphereCircleIntegral_stokes hU hsub hDW hTan
  | succ n ih =>
      intro U hU hsub W DW hW_cont hDW hTan
      exact sphereStokes_susp_step n (sphereRiemannianIntegral n) ih hU hsub hW_cont hDW hTan

/-- Base `S^1` Poincaré inequality via `periodic_wirtinger_two_pi`. -/
private lemma sphereCircleIntegral_poincare
    {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    (hsub : ∀ p : UnitSphere 1, p.1 ∈ U)
    {u : (Fin 2 → ℝ) → ℝ} {du : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hu_cont : ContinuousOn u U)
    (hdu : HasContPartialsOn U u du)
    (hmean :
      sphereCircleIntegral.eval (fun p => u p.1)
        (hu_cont.comp_continuous (continuous_unitSphere_val 1) hsub) = 0) :
    ((0 + 1 : ℕ) : ℝ) *
      sphereCircleIntegral.eval (fun p => (u p.1) ^ 2)
        (pcont_sq (hu_cont.comp_continuous (continuous_unitSphere_val 1) hsub)) ≤
    sphereCircleIntegral.eval
      (fun p => vecNormSq (fun i => ∑ j : Fin 2, sphereProj p.1 i j * du p.1 j))
      (continuous_sphereGradNormSq (n := 0) hsub hdu) := by
  let h : ℝ → ℝ := fun θ => u (circleParam θ).1
  let h' : ℝ → ℝ := fun θ =>
    -Real.sin θ * du (circleParam θ).1 0 + Real.cos θ * du (circleParam θ).1 1
  have hγ_d : ∀ θ : ℝ, ∀ k : Fin 2,
      HasDerivAt (fun s => (circleParam s).1 k)
        ((Fin.cons (-Real.sin θ) (fun _ : Fin 1 => Real.cos θ) : Fin 2 → ℝ) k) θ := by
    intro θ k
    refine Fin.cases ?_ (fun j => ?_) k
    · simpa [circleParam] using Real.hasDerivAt_cos θ
    · rw [Subsingleton.elim j 0]
      simpa [circleParam] using Real.hasDerivAt_sin θ
  have hh_d : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), HasDerivAt h (h' θ) θ := by
    intro θ _
    refine (hdu.hasDerivAt_curve hU (hsub (circleParam θ)) (hγ_d θ)).congr_deriv ?_
    rw [Fin.sum_univ_two]
    dsimp [h']; simp [Fin.cons_zero, Fin.cons_one]; ring
  have hh'_c : ContinuousOn h' (Set.Icc 0 (2 * Real.pi)) := by
    have hc0 : Continuous (fun θ : ℝ => du (circleParam θ).1 0) :=
      (hdu.grad_contOn 0).comp_continuous
        ((continuous_unitSphere_val 1).comp continuous_circleParam)
        (fun θ => hsub (circleParam θ))
    have hc1 : Continuous (fun θ : ℝ => du (circleParam θ).1 1) :=
      (hdu.grad_contOn 1).comp_continuous
        ((continuous_unitSphere_val 1).comp continuous_circleParam)
        (fun θ => hsub (circleParam θ))
    exact (pcont_add (pcont_mul Real.continuous_sin.neg hc0)
      (pcont_mul Real.continuous_cos hc1)).continuousOn
  have hper : h 0 = h (2 * Real.pi) := by
    dsimp [h]
    have : circleParam 0 = circleParam (2 * Real.pi) := by
      apply Subtype.ext; funext i
      refine Fin.cases ?_ (fun _ => ?_) i <;> simp [circleParam]
    rw [this]
  have hwirt := periodic_wirtinger_two_pi hh'_c hh_d hper hmean
  have hgrad_eq :
      cInt 0 (2 * Real.pi) (fun θ => (h' θ) ^ 2) =
        cInt 0 (2 * Real.pi) (fun θ =>
          vecNormSq (fun i => ∑ j : Fin 2,
            sphereProj (circleParam θ).1 i j * du (circleParam θ).1 j)) := by
    refine cInt_congr (by positivity [Real.pi_pos]) (fun θ _ => ?_)
    set y : Fin 2 → ℝ := (circleParam θ).1
    have hy0 : y 0 = Real.cos θ := rfl
    have hy1 : y 1 = Real.sin θ := rfl
    have hcs := Real.cos_sq_add_sin_sq θ
    change (-Real.sin θ * du y 0 + Real.cos θ * du y 1) ^ 2 =
      vecNormSq (fun i => ∑ j : Fin 2, sphereProj y i j * du y j)
    have h1c : 1 - Real.cos θ * Real.cos θ = (Real.sin θ) ^ 2 := by linear_combination -hcs
    have h1s : 1 - Real.sin θ * Real.sin θ = (Real.cos θ) ^ 2 := by linear_combination -hcs
    unfold vecNormSq sphereProj
    simp only [Fin.sum_univ_two, hy0, hy1, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
      h1c, h1s]
    linear_combination -(-Real.sin θ * du y 0 + Real.cos θ * du y 1) ^ 2 * hcs
  rw [hgrad_eq] at hwirt
  simp only [sphereCircleIntegral_eval, Nat.zero_add, Nat.cast_one, one_mul]
  exact hwirt

/-- Standalone Euclidean projector norm decomposition along the warped suspension `sphereSusp`:
for `y = (cos φ, sin φ • ω)` and `dPsi = (-sin φ, cos φ • ω)`,
`‖P_y v‖² = ⟨v, dPsi⟩² + ‖P_ω v_+‖²`. -/
private lemma sphereSusp_proj_normSq_decomp (n : ℕ) (φ : ℝ) (ω : UnitSphere (n + 1))
    (v : Fin (n + 3) → ℝ) :
    let dPsi : Fin (n + 3) → ℝ := Fin.cons (-Real.sin φ) (fun a => Real.cos φ * ω.1 a)
    vecNormSq (fun i => ∑ j : Fin (n + 3), sphereProj (sphereSusp n φ ω).1 i j * v j) =
      (∑ k : Fin (n + 3), v k * dPsi k) ^ 2 +
        vecNormSq (fun a => ∑ b : Fin (n + 2), sphereProj ω.1 a b * v b.succ) := by
  intro dPsi
  set y : Fin (n + 3) → ℝ := (sphereSusp n φ ω).1
  have hy0 : y 0 = Real.cos φ := rfl
  have hysucc : ∀ a : Fin (n + 2), y a.succ = Real.sin φ * ω.1 a := fun _ => rfl
  have hd0 : dPsi 0 = -Real.sin φ := rfl
  have hdsucc : ∀ a : Fin (n + 2), dPsi a.succ = Real.cos φ * ω.1 a := fun _ => rfl
  have hcs := Real.cos_sq_add_sin_sq φ
  have hnorm_y : vecNormSq y = 1 := (sphereSusp n φ ω).2
  have hnorm_ω : vecNormSq ω.1 = 1 := ω.2
  have hPy_id :
      vecNormSq (fun i => ∑ j : Fin (n + 3), sphereProj y i j * v j) =
        ∑ i : Fin (n + 3), ∑ j : Fin (n + 3), v i * sphereProj y i j * v j := by
    unfold vecNormSq sphereProj
    have hpt : ∀ i : Fin (n + 3),
        (∑ j : Fin (n + 3), ((if i = j then (1 : ℝ) else 0) - y i * y j) * v j) =
          v i - y i * (∑ j : Fin (n + 3), y j * v j) := by
      intro i
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      congr 1
      · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hoff : ∑ j ∈ Finset.univ.erase i, (if i = j then (1 : ℝ) else 0) * v j = 0 :=
          Finset.sum_eq_zero (fun j hj => by simp [Ne.symm (Finset.ne_of_mem_erase hj)])
        rw [hoff, add_zero]; simp
      · simp_rw [mul_assoc, ← Finset.mul_sum]
    simp_rw [hpt]
    set S := ∑ j : Fin (n + 3), y j * v j
    have hL :
        (∑ i : Fin (n + 3), (v i - y i * S) ^ 2) =
          (∑ i : Fin (n + 3), (v i) ^ 2) - S ^ 2 := by
      have h1 : ∀ i : Fin (n + 3),
          (v i - y i * S) ^ 2 = (v i) ^ 2 - 2 * S * (y i * v i) + S ^ 2 * (y i) ^ 2 :=
        fun _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hy1 : (∑ i : Fin (n + 3), (y i) ^ 2) = 1 := hnorm_y
      have hSdef : (∑ i : Fin (n + 3), y i * v i) = S := rfl
      rw [hy1, hSdef]; ring
    have hR :
        (∑ i : Fin (n + 3), ∑ j : Fin (n + 3),
          v i * ((if i = j then (1 : ℝ) else 0) - y i * y j) * v j) =
          (∑ i : Fin (n + 3), (v i) ^ 2) - S ^ 2 := by
      have hi : ∀ i : Fin (n + 3),
          (∑ j : Fin (n + 3), v i * ((if i = j then (1 : ℝ) else 0) - y i * y j) * v j) =
            (v i) ^ 2 - (y i * v i) * S := by
        intro i
        have hj : ∀ j : Fin (n + 3),
            v i * ((if i = j then (1 : ℝ) else 0) - y i * y j) * v j =
              v i * ((if i = j then (1 : ℝ) else 0) * v j) - (y i * v i) * (y j * v j) :=
          fun _ => by ring
        simp_rw [hj, Finset.sum_sub_distrib, ← Finset.mul_sum]
        congr 1
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hoff : ∑ j ∈ Finset.univ.erase i, (if i = j then (1 : ℝ) else 0) * v j = 0 :=
          Finset.sum_eq_zero (fun j hj => by simp [Ne.symm (Finset.ne_of_mem_erase hj)])
        rw [hoff, add_zero]; simp; ring
      simp_rw [hi, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hSdef : (∑ i : Fin (n + 3), y i * v i) = S := rfl
      rw [hSdef, sq]
    rw [hL, hR]
  have hPω_id :
      vecNormSq (fun a => ∑ b : Fin (n + 2), sphereProj ω.1 a b * v b.succ) =
        ∑ a : Fin (n + 2), ∑ b : Fin (n + 2), v a.succ * sphereProj ω.1 a b * v b.succ := by
    unfold vecNormSq sphereProj
    have hpt : ∀ a : Fin (n + 2),
        (∑ b : Fin (n + 2), ((if a = b then (1 : ℝ) else 0) - ω.1 a * ω.1 b) * v b.succ) =
          v a.succ - ω.1 a * (∑ b : Fin (n + 2), ω.1 b * v b.succ) := by
      intro a
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      congr 1
      · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
        have hoff : ∑ b ∈ Finset.univ.erase a, (if a = b then (1 : ℝ) else 0) * v b.succ = 0 :=
          Finset.sum_eq_zero (fun b hb => by simp [Ne.symm (Finset.ne_of_mem_erase hb)])
        rw [hoff, add_zero]; simp
      · simp_rw [mul_assoc, ← Finset.mul_sum]
    simp_rw [hpt]
    set S := ∑ b : Fin (n + 2), ω.1 b * v b.succ
    have hL :
        (∑ a : Fin (n + 2), (v a.succ - ω.1 a * S) ^ 2) =
          (∑ a : Fin (n + 2), (v a.succ) ^ 2) - S ^ 2 := by
      have h1 : ∀ a : Fin (n + 2),
          (v a.succ - ω.1 a * S) ^ 2 =
            (v a.succ) ^ 2 - 2 * S * (ω.1 a * v a.succ) + S ^ 2 * (ω.1 a) ^ 2 :=
        fun _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hω1 : (∑ a : Fin (n + 2), (ω.1 a) ^ 2) = 1 := hnorm_ω
      have hSdef : (∑ a : Fin (n + 2), ω.1 a * v a.succ) = S := rfl
      rw [hω1, hSdef]; ring
    have hR :
        (∑ a : Fin (n + 2), ∑ b : Fin (n + 2),
          v a.succ * ((if a = b then (1 : ℝ) else 0) - ω.1 a * ω.1 b) * v b.succ) =
          (∑ a : Fin (n + 2), (v a.succ) ^ 2) - S ^ 2 := by
      have ha : ∀ a : Fin (n + 2),
          (∑ b : Fin (n + 2),
            v a.succ * ((if a = b then (1 : ℝ) else 0) - ω.1 a * ω.1 b) * v b.succ) =
            (v a.succ) ^ 2 - (ω.1 a * v a.succ) * S := by
        intro a
        have hb : ∀ b : Fin (n + 2),
            v a.succ * ((if a = b then (1 : ℝ) else 0) - ω.1 a * ω.1 b) * v b.succ =
              v a.succ * ((if a = b then (1 : ℝ) else 0) * v b.succ) -
                (ω.1 a * v a.succ) * (ω.1 b * v b.succ) :=
          fun _ => by ring
        simp_rw [hb, Finset.sum_sub_distrib, ← Finset.mul_sum]
        congr 1
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
        have hoff : ∑ b ∈ Finset.univ.erase a, (if a = b then (1 : ℝ) else 0) * v b.succ = 0 :=
          Finset.sum_eq_zero (fun b hb => by simp [Ne.symm (Finset.ne_of_mem_erase hb)])
        rw [hoff, add_zero]; simp; ring
      simp_rw [ha, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hSdef : (∑ a : Fin (n + 2), ω.1 a * v a.succ) = S := rfl
      rw [hSdef, sq]
    rw [hL, hR]
  rw [hPy_id, hPω_id]
  have hdg_sq :
      (∑ k : Fin (n + 3), v k * dPsi k) ^ 2 =
        ∑ i : Fin (n + 3), ∑ j : Fin (n + 3), v i * (dPsi i * dPsi j) * v j := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hdg_sq]
  have h0 :
      (∑ j : Fin (n + 3), v 0 * sphereProj y 0 j * v j) =
        ∑ j : Fin (n + 3), v 0 * (dPsi 0 * dPsi j) * v j := by
    conv_lhs => rw [Fin.sum_univ_succ]
    conv_rhs => rw [Fin.sum_univ_succ]
    congr 1
    · unfold sphereProj
      simp only [↓reduceIte, hy0, hd0]
      linear_combination -(v 0) ^ 2 * hcs
    · refine Finset.sum_congr rfl (fun b _ => ?_)
      have hne0 : (0 : Fin (n + 3)) ≠ b.succ := (Fin.succ_ne_zero b).symm
      unfold sphereProj
      simp only [hne0, ↓reduceIte, hy0, hysucc b, hd0, hdsucc b]
      ring
  have hsucc :
      ∀ a : Fin (n + 2),
        (∑ j : Fin (n + 3), v a.succ * sphereProj y a.succ j * v j) =
          (∑ j : Fin (n + 3), v a.succ * (dPsi a.succ * dPsi j) * v j) +
          (∑ b : Fin (n + 2), v a.succ * sphereProj ω.1 a b * v b.succ) := by
    intro a
    conv_lhs => rw [Fin.sum_univ_succ]
    conv_rhs => rw [Fin.sum_univ_succ]
    have h0a :
        v a.succ * sphereProj y a.succ 0 * v 0 =
          v a.succ * (dPsi a.succ * dPsi 0) * v 0 := by
      unfold sphereProj
      simp only [Fin.succ_ne_zero, ↓reduceIte, hy0, hysucc a, hd0, hdsucc a]
      ring
    have hba :
        (∑ b : Fin (n + 2), v a.succ * sphereProj y a.succ b.succ * v b.succ) =
          (∑ b : Fin (n + 2), v a.succ * (dPsi a.succ * dPsi b.succ) * v b.succ) +
          (∑ b : Fin (n + 2), v a.succ * sphereProj ω.1 a b * v b.succ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      unfold sphereProj
      simp only [Fin.succ_inj, hysucc a, hysucc b, hdsucc a, hdsucc b]
      by_cases hba_eq : a = b
      · subst hba_eq
        simp only [↓reduceIte]
        linear_combination -(v a.succ) ^ 2 * (ω.1 a) ^ 2 * hcs
      · simp only [hba_eq, ↓reduceIte]
        linear_combination -v a.succ * v b.succ * ω.1 a * ω.1 b * hcs
    rw [h0a, hba]; ring
  rw [Fin.sum_univ_succ, h0]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp_rw [hsucc, Finset.sum_add_distrib]
  ring

/-- Opaque-`I` suspension step for the sharp spherical Poincaré inequality. -/
private lemma spherePoincare_susp_step (n : ℕ)
    (I : SurfaceIntegralFunctional (UnitSphere (n + 1)))
    (hVol : 0 < I.eval (fun _ => (1 : ℝ)) (pcont_const 1))
    (hIH :
      ∀ {Uφ : Set (Fin (n + 2) → ℝ)} (_ : IsOpen Uφ)
        (hsubφ : ∀ ω : UnitSphere (n + 1), ω.1 ∈ Uφ)
        {uφ : (Fin (n + 2) → ℝ) → ℝ} {duφ : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ}
        (huφ_c : ContinuousOn uφ Uφ)
        (hduφ : HasContPartialsOn Uφ uφ duφ)
        (_ : I.eval (fun ω => uφ ω.1)
          (huφ_c.comp_continuous (continuous_unitSphere_val (n + 1)) hsubφ) = 0),
        ((n + 1 : ℕ) : ℝ) *
          I.eval (fun ω => (uφ ω.1) ^ 2)
            (pcont_sq (huφ_c.comp_continuous (continuous_unitSphere_val (n + 1)) hsubφ)) ≤
        I.eval
          (fun ω => vecNormSq (fun a => ∑ b : Fin (n + 2), sphereProj ω.1 a b * duφ ω.1 b))
          (continuous_sphereGradNormSq hsubφ hduφ))
    {U : Set (Fin (n + 3) → ℝ)} (hU : IsOpen U)
    (hsub : ∀ p : UnitSphere (n + 2), p.1 ∈ U)
    {u : (Fin (n + 3) → ℝ) → ℝ} {du : (Fin (n + 3) → ℝ) → Fin (n + 3) → ℝ}
    (hu_cont : ContinuousOn u U)
    (hdu : HasContPartialsOn U u du)
    (hmean :
      (sphereSuspIntegralStep n I).eval (fun p => u p.1)
        (hu_cont.comp_continuous (continuous_unitSphere_val (n + 2)) hsub) = 0) :
    ((n + 2 : ℕ) : ℝ) *
      (sphereSuspIntegralStep n I).eval (fun p => (u p.1) ^ 2)
        (pcont_sq (hu_cont.comp_continuous (continuous_unitSphere_val (n + 2)) hsub)) ≤
    (sphereSuspIntegralStep n I).eval
      (fun p => vecNormSq (fun i => ∑ j : Fin (n + 3), sphereProj p.1 i j * du p.1 j))
      (continuous_sphereGradNormSq (n := n + 1) hsub hdu) := by
  have hpi : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
  set Vn : ℝ := I.eval (fun _ => (1 : ℝ)) (pcont_const 1)
  have hVn_pos : 0 < Vn := hVol
  have hVn_ne : Vn ≠ 0 := ne_of_gt hVn_pos
  let dPsi : ℝ → UnitSphere (n + 1) → Fin (n + 3) → ℝ := fun φ ω =>
    Fin.cons (-Real.sin φ) (fun a => Real.cos φ * ω.1 a)
  let g : ℝ × UnitSphere (n + 1) → ℝ := fun q => u (sphereSusp n q.1 q.2).1
  let dg_φ : ℝ × UnitSphere (n + 1) → ℝ := fun q =>
    ∑ k : Fin (n + 3), du (sphereSusp n q.1 q.2).1 k * dPsi q.1 q.2 k
  have hg_cont : Continuous g :=
    hu_cont.comp_continuous ((continuous_unitSphere_val (n + 2)).comp (continuous_sphereSusp n))
      (fun q => hsub (sphereSusp n q.1 q.2))
  have hdPsi_cont : ∀ k : Fin (n + 3),
      Continuous (fun q : ℝ × UnitSphere (n + 1) => dPsi q.1 q.2 k) := by
    intro k
    refine Fin.cases ?_ (fun a => ?_) k
    · simp only [dPsi, Fin.cons_zero]; exact (Real.continuous_sin.comp continuous_fst).neg
    · simp only [dPsi, Fin.cons_succ]
      exact (Real.continuous_cos.comp continuous_fst).mul
        ((continuous_unitSphere_coord (n + 1) a).comp continuous_snd)
  have hdu_susp_cont : ∀ k : Fin (n + 3),
      Continuous (fun q : ℝ × UnitSphere (n + 1) => du (sphereSusp n q.1 q.2).1 k) :=
    fun k => (hdu.grad_contOn k).comp_continuous
      ((continuous_unitSphere_val (n + 2)).comp (continuous_sphereSusp n))
      (fun q => hsub (sphereSusp n q.1 q.2))
  have hdu_slice_cont : ∀ (φ : ℝ) (k : Fin (n + 3)),
      Continuous (fun ω : UnitSphere (n + 1) => du (sphereSusp n φ ω).1 k) :=
    fun φ k => (hdu_susp_cont k).comp (continuous_const.prodMk continuous_id)
  have hdg_φ_cont : Continuous dg_φ :=
    continuous_finsetSum Finset.univ (fun k _ => pcont_mul (hdu_susp_cont k) (hdPsi_cont k))
  have hsusp_d : ∀ (φ : ℝ) (ω : UnitSphere (n + 1)) (k : Fin (n + 3)),
      HasDerivAt (fun s => (sphereSusp n s ω).1 k) (dPsi φ ω k) φ := by
    intro φ ω k
    refine Fin.cases ?_ (fun a => ?_) k
    · simpa [sphereSusp, dPsi] using Real.hasDerivAt_cos φ
    · simp only [sphereSusp, dPsi, Fin.cons_succ]
      exact (Real.hasDerivAt_sin φ).mul_const (ω.1 a)
  have hg_deriv : ∀ (φ : ℝ) (ω : UnitSphere (n + 1)),
      HasDerivAt (fun s => g (s, ω)) (dg_φ (φ, ω)) φ :=
    fun φ ω => hdu.hasDerivAt_curve hU (hsub (sphereSusp n φ ω)) (hsusp_d φ ω)
  let ubar : ℝ → ℝ := fun φ =>
    (1 / Vn) * I.eval (fun ω => g (φ, ω)) ((show Continuous (fun ω : UnitSphere (n + 1) => g (φ, ω)) from hg_cont.comp (continuous_const.prodMk continuous_id)))
  let ubar' : ℝ → ℝ := fun φ =>
    (1 / Vn) * I.eval (fun ω => dg_φ (φ, ω))
      ((show Continuous (fun ω : UnitSphere (n + 1) => dg_φ (φ, ω)) from hdg_φ_cont.comp (continuous_const.prodMk continuous_id)))
  have hubar_cont : Continuous ubar := pcont_const_mul (1 / Vn) (I.continuous_param hg_cont)
  have hubar'_cont : Continuous ubar' := pcont_const_mul (1 / Vn) (I.continuous_param hdg_φ_cont)
  have hubar_d : ∀ φ : ℝ, HasDerivAt ubar (ubar' φ) φ :=
    fun φ => (I.hasDerivAt_param hg_cont hdg_φ_cont hg_deriv φ).const_mul (1 / Vn)
  have hubar_mean :
      cInt 0 Real.pi (fun φ => (Real.sin φ) ^ (n + 1) * ubar φ) = 0 := by
    have hc :
        cInt 0 Real.pi (fun φ => (Real.sin φ) ^ (n + 1) * ubar φ) =
          cInt 0 Real.pi (fun φ =>
            (1 / Vn) * ((Real.sin φ) ^ (n + 1) *
              I.eval (fun ω => g (φ, ω)) ((show Continuous (fun ω : UnitSphere (n + 1) => g (φ, ω)) from hg_cont.comp (continuous_const.prodMk continuous_id))))) :=
      cInt_congr hpi (fun φ _ => by dsimp [ubar]; ring)
    rw [hc, cInt_const_mul hpi (1 / Vn)
      (contOn_pt_mul (contOn_pt_pow Real.continuous_sin.continuousOn (n + 1))
        (I.continuous_param hg_cont).continuousOn)]
    rw [sphereSuspIntegralStep_eval] at hmean
    rw [hmean, mul_zero]
  have hzonal :=
    zonal_spherical_poincare_pi (d := n + 2) (by omega)
      hubar'_cont.continuousOn (fun φ _ => hubar_d φ) hubar_mean
  let gtilde : ℝ × UnitSphere (n + 1) → ℝ := fun q => g q - ubar q.1
  let dgtilde : ℝ × UnitSphere (n + 1) → ℝ := fun q => dg_φ q - ubar' q.1
  have hgtilde_cont : Continuous gtilde :=
    pcont_sub hg_cont (hubar_cont.comp continuous_fst)
  have hdgtilde_cont : Continuous dgtilde :=
    pcont_sub hdg_φ_cont (hubar'_cont.comp continuous_fst)
  let H : ℝ → ℝ := fun φ =>
    I.eval (fun ω => (gtilde (φ, ω)) ^ 2)
      (pcont_sq ((show Continuous (fun ω : UnitSphere (n + 1) => gtilde (φ, ω)) from hgtilde_cont.comp (continuous_const.prodMk continuous_id))))
  let H' : ℝ → ℝ := fun φ =>
    I.eval (fun ω => 2 * gtilde (φ, ω) * dgtilde (φ, ω))
      ((pcont_mul (pcont_const_mul 2 hgtilde_cont) hdgtilde_cont).comp
        (continuous_const.prodMk continuous_id))
  let Erad : ℝ → ℝ := fun φ =>
    I.eval (fun ω => (dgtilde (φ, ω)) ^ 2)
      (pcont_sq ((show Continuous (fun ω : UnitSphere (n + 1) => dgtilde (φ, ω)) from hdgtilde_cont.comp (continuous_const.prodMk continuous_id))))
  let Eang : ℝ → ℝ := fun φ =>
    I.eval
      (fun ω : UnitSphere (n + 1) =>
        vecNormSq (fun a => ∑ b : Fin (n + 2),
          sphereProj ω.1 a b * du (sphereSusp n φ ω).1 b.succ))
      (continuous_vecNormSq_of_coord (fun a =>
        continuous_finsetSum Finset.univ (fun b _ =>
          pcont_mul
            (continuous_sphereProj_entry (n + 1) a b)
            (hdu_slice_cont φ b.succ))))
  have hH_cont : Continuous H := I.continuous_param (pcont_sq hgtilde_cont)
  have hH'_cont : Continuous H' :=
    I.continuous_param (pcont_mul (pcont_const_mul 2 hgtilde_cont) hdgtilde_cont)
  have hErad_cont : Continuous Erad := I.continuous_param (pcont_sq hdgtilde_cont)
  have hEang_cont : Continuous Eang :=
    I.continuous_param (continuous_vecNormSq_of_coord (fun a =>
      continuous_finsetSum Finset.univ (fun b _ =>
        pcont_mul
          (show Continuous (fun q : ℝ × UnitSphere (n + 1) => sphereProj q.2.1 a b) from (continuous_sphereProj_entry (n + 1) a b).comp continuous_snd)
          (hdu_susp_cont b.succ))))
  have hH_d : ∀ φ : ℝ, HasDerivAt H (H' φ) φ := by
    intro φ
    refine I.hasDerivAt_param (pcont_sq hgtilde_cont)
      (pcont_mul (pcont_const_mul 2 hgtilde_cont) hdgtilde_cont) (fun s ω => ?_) φ
    have hd_gt : HasDerivAt (fun r => gtilde (r, ω)) (dgtilde (s, ω)) s :=
      (hg_deriv s ω).sub (hubar_d s)
    have hsq := hasDerivAt_pt_pow hd_gt 1
    simpa [pow_one, mul_assoc] using hsq
  have hH0 : H 0 = 0 := by
    have hconst_0 : ∀ ω : UnitSphere (n + 1), g (0, ω) = u (unitSphereNorthPole (n + 2)).1 := by
      intro ω; dsimp [g]
      congr 1; funext i
      refine Fin.cases ?_ (fun a => ?_) i <;> simp [sphereSusp, unitSphereNorthPole]
    have hubar0 : ubar 0 = u (unitSphereNorthPole (n + 2)).1 := by
      dsimp [ubar]
      rw [I.eval_congr _ (pcont_const _) hconst_0, I.eval_const _ _]
      change (1 / Vn) * (u (unitSphereNorthPole (n + 2)).1 * Vn) = _
      field_simp [hVn_ne]
    dsimp [H]
    rw [I.eval_congr _ (pcont_const 0) (fun ω => by
      dsimp [gtilde]; rw [hconst_0 ω, hubar0]; ring), I.map_zero]
  have hHpi : H Real.pi = 0 := by
    let south : Fin (n + 3) → ℝ := Fin.cons (-1) (fun _ : Fin (n + 2) => 0)
    have hconst_pi : ∀ ω : UnitSphere (n + 1), g (Real.pi, ω) = u south := by
      intro ω; dsimp [g]
      congr 1; funext i
      refine Fin.cases ?_ (fun a => ?_) i <;> simp [sphereSusp, south]
    have hubar_pi : ubar Real.pi = u south := by
      dsimp [ubar]
      rw [I.eval_congr _ (pcont_const _) hconst_pi, I.eval_const _ _]
      change (1 / Vn) * (u south * Vn) = _
      field_simp [hVn_ne]
    dsimp [H]
    rw [I.eval_congr _ (pcont_const 0) (fun ω => by
      dsimp [gtilde]; rw [hconst_pi ω, hubar_pi]; ring), I.map_zero]
  have hRad_ineq :
      ∀ φ ∈ Set.Icc 0 Real.pi,
        Real.sin φ * Real.cos φ * H' φ ≤
          (Real.sin φ) ^ 2 * Erad φ + (Real.cos φ) ^ 2 * H φ := by
    intro φ _
    have hcL : Continuous (fun ω : UnitSphere (n + 1) =>
        (Real.sin φ * Real.cos φ) * (2 * gtilde (φ, ω) * dgtilde (φ, ω))) :=
      pcont_const_mul _ ((pcont_mul (pcont_const_mul 2 hgtilde_cont) hdgtilde_cont).comp
        (continuous_const.prodMk continuous_id))
    have hcR1 : Continuous (fun ω : UnitSphere (n + 1) => (dgtilde (φ, ω)) ^ 2) :=
      pcont_sq ((show Continuous (fun ω : UnitSphere (n + 1) => dgtilde (φ, ω)) from hdgtilde_cont.comp (continuous_const.prodMk continuous_id)))
    have hcR2 : Continuous (fun ω : UnitSphere (n + 1) => (gtilde (φ, ω)) ^ 2) :=
      pcont_sq ((show Continuous (fun ω : UnitSphere (n + 1) => gtilde (φ, ω)) from hgtilde_cont.comp (continuous_const.prodMk continuous_id)))
    have hcR : Continuous (fun ω : UnitSphere (n + 1) =>
        (Real.sin φ) ^ 2 * (dgtilde (φ, ω)) ^ 2 + (Real.cos φ) ^ 2 * (gtilde (φ, ω)) ^ 2) :=
      pcont_add (pcont_const_mul _ hcR1) (pcont_const_mul _ hcR2)
    have hmono := I.mono hcL hcR (fun ω => by
      have := sq_nonneg (Real.sin φ * dgtilde (φ, ω) - Real.cos φ * gtilde (φ, ω))
      linarith)
    rw [I.map_const_mul _ _ _ (hcf := hcL),
      I.map_add _ _ (pcont_const_mul _ hcR1) (pcont_const_mul _ hcR2) (hab := hcR),
      I.map_const_mul _ _ hcR1 (hcf := pcont_const_mul _ hcR1),
      I.map_const_mul _ _ hcR2 (hcf := pcont_const_mul _ hcR2)] at hmono
    exact hmono
  have hAng_ineq :
      ∀ φ ∈ Set.Icc 0 Real.pi,
        (((n + 2 : ℕ) : ℝ) - 1) * H φ ≤ (Real.sin φ) ^ 2 * Eang φ := by
    intro φ _
    let c_aff : Fin (n + 3) → ℝ := Fin.cons (Real.cos φ) (fun _ => 0)
    let M_aff : Fin (n + 3) → Fin (n + 2) → ℝ :=
      Fin.cons (fun _ => 0) (fun a b => if a = b then Real.sin φ else 0)
    let A_aff : (Fin (n + 2) → ℝ) → Fin (n + 3) → ℝ := fun z k =>
      c_aff k + ∑ b : Fin (n + 2), M_aff k b * z b
    have hA_cont : Continuous A_aff :=
      continuous_pi (fun k => continuous_const.add
        (continuous_finsetSum Finset.univ (fun b _ => continuous_const.mul (continuous_apply b))))
    have hA_on_sphere : ∀ ω : UnitSphere (n + 1), A_aff ω.1 = (sphereSusp n φ ω).1 := by
      intro ω; funext k
      refine Fin.cases ?_ (fun a => ?_) k
      · simp [A_aff, c_aff, M_aff, sphereSusp]
      · simp only [A_aff, c_aff, M_aff, sphereSusp, Fin.cons_succ, zero_add]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
        have hoff : ∑ b ∈ Finset.univ.erase a,
            (if a = b then Real.sin φ else 0) * ω.1 b = 0 :=
          Finset.sum_eq_zero (fun b hb => by simp [Ne.symm (Finset.ne_of_mem_erase hb)])
        rw [hoff, add_zero]; simp
    let Uφ : Set (Fin (n + 2) → ℝ) := A_aff ⁻¹' U
    have hUφ_open : IsOpen Uφ := hU.preimage hA_cont
    have hUφ_sub : ∀ ω : UnitSphere (n + 1), ω.1 ∈ Uφ := by
      intro ω; show A_aff ω.1 ∈ U; rw [hA_on_sphere ω]; exact hsub (sphereSusp n φ ω)
    let uφ : (Fin (n + 2) → ℝ) → ℝ := fun z => u (A_aff z) - ubar φ
    let duφ : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ := fun z j =>
      (∑ k : Fin (n + 3), du (A_aff z) k * M_aff k j) - 0
    have huφ_c : ContinuousOn uφ Uφ :=
      (hu_cont.comp hA_cont.continuousOn (fun _ hz => hz)).sub continuousOn_const
    have hduφ : HasContPartialsOn Uφ uφ duφ :=
      (hdu.comp_affine c_aff M_aff (fun _ hz => hz)).sub (HasContPartialsOn.const Uφ (ubar φ))
    have huφ_mean :
        I.eval (fun ω => uφ ω.1)
          (huφ_c.comp_continuous (continuous_unitSphere_val (n + 1)) hUφ_sub) = 0 := by
      have hc_g : Continuous (fun ω : UnitSphere (n + 1) => g (φ, ω)) :=
        (show Continuous (fun ω : UnitSphere (n + 1) => g (φ, ω)) from hg_cont.comp (continuous_const.prodMk continuous_id))
      have hc_sub : Continuous (fun ω : UnitSphere (n + 1) => g (φ, ω) - ubar φ) :=
        pcont_sub hc_g (pcont_const (ubar φ))
      rw [I.eval_congr _ hc_sub (fun ω => by dsimp [uφ, g]; rw [hA_on_sphere ω]),
        I.map_sub _ _ hc_g (pcont_const (ubar φ)) (hs := hc_sub),
        I.eval_const _ _]
      dsimp [ubar]
      change I.eval (fun ω => g (φ, ω)) hc_g - ((1 / Vn) * I.eval (fun ω => g (φ, ω)) hc_g) * Vn = 0
      field_simp [hVn_ne]; ring
    have hpoinc_sub := hIH hUφ_open hUφ_sub huφ_c hduφ huφ_mean
    have hL_eq :
        I.eval (fun ω => (uφ ω.1) ^ 2)
          (pcont_sq (huφ_c.comp_continuous (continuous_unitSphere_val (n + 1)) hUφ_sub)) = H φ :=
      I.eval_congr _ _ (fun ω => by dsimp [uφ, gtilde, g]; rw [hA_on_sphere ω])
    have hR_eq :
        I.eval
          (fun ω => vecNormSq (fun a => ∑ b : Fin (n + 2), sphereProj ω.1 a b * duφ ω.1 b))
          (continuous_sphereGradNormSq hUφ_sub hduφ) =
        (Real.sin φ) ^ 2 * Eang φ := by
      have hduφ_eq : ∀ (ω : UnitSphere (n + 1)) (b : Fin (n + 2)),
          duφ ω.1 b = Real.sin φ * du (sphereSusp n φ ω).1 b.succ := by
        intro ω b
        dsimp [duφ]
        rw [sub_zero, hA_on_sphere ω, Fin.sum_univ_succ]
        simp only [M_aff, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
        have hoff : ∑ j ∈ Finset.univ.erase b,
            du (sphereSusp n φ ω).1 j.succ * (if j = b then Real.sin φ else 0) = 0 :=
          Finset.sum_eq_zero (fun j hj => by simp [Finset.ne_of_mem_erase hj])
        rw [hoff, add_zero]; simp; ring
      have hcE : Continuous (fun ω : UnitSphere (n + 1) =>
          vecNormSq (fun a => ∑ b : Fin (n + 2),
            sphereProj ω.1 a b * du (sphereSusp n φ ω).1 b.succ)) :=
        continuous_vecNormSq_of_coord (fun a =>
          continuous_finsetSum Finset.univ (fun b _ =>
            pcont_mul
              (continuous_sphereProj_entry (n + 1) a b)
              (hdu_slice_cont φ b.succ)))
      rw [I.eval_congr _ (pcont_const_mul ((Real.sin φ) ^ 2) hcE) (fun ω => by
        unfold vecNormSq
        simp_rw [hduφ_eq ω]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        have : (∑ b : Fin (n + 2), sphereProj ω.1 a b * (Real.sin φ * du (sphereSusp n φ ω).1 b.succ)) =
            Real.sin φ * (∑ b : Fin (n + 2), sphereProj ω.1 a b * du (sphereSusp n φ ω).1 b.succ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
        rw [this]; ring)]
      exact I.map_const_mul ((Real.sin φ) ^ 2) _ hcE (hcf := pcont_const_mul _ hcE)
    have hcast : (((n + 2 : ℕ) : ℝ) - 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, ← hL_eq, ← hR_eq]
    exact hpoinc_sub
  have hnonzonal :=
    nonzonal_spherical_ode_pi (d := n + 2) (by omega)
      hH'_cont.continuousOn hErad_cont.continuousOn hEang_cont.continuousOn
      (fun φ _ => hH_d φ) hH0 hHpi hRad_ineq hAng_ineq
  have hslice_L2 :
      ∀ φ : ℝ,
        I.eval (fun ω => (u (sphereSusp n φ ω).1) ^ 2)
          (continuous_sphereSusp_slice n
            (pcont_sq (hu_cont.comp_continuous (continuous_unitSphere_val (n + 2)) hsub)) φ) =
        Vn * (ubar φ) ^ 2 + H φ := by
    intro φ
    have hc_gt : Continuous (fun ω : UnitSphere (n + 1) => gtilde (φ, ω)) :=
      (show Continuous (fun ω : UnitSphere (n + 1) => gtilde (φ, ω)) from hgtilde_cont.comp (continuous_const.prodMk continuous_id))
    have hc_g : Continuous (fun ω : UnitSphere (n + 1) => g (φ, ω)) :=
      (show Continuous (fun ω : UnitSphere (n + 1) => g (φ, ω)) from hg_cont.comp (continuous_const.prodMk continuous_id))
    have hgt_mean : I.eval (fun ω => gtilde (φ, ω)) hc_gt = 0 := by
      have hsub_c : Continuous (fun ω : UnitSphere (n + 1) => g (φ, ω) - ubar φ) :=
        pcont_sub hc_g (pcont_const (ubar φ))
      rw [I.eval_congr hc_gt hsub_c (fun _ => rfl),
        I.map_sub _ _ hc_g (pcont_const (ubar φ)) (hs := hsub_c),
        I.eval_const _ _]
      dsimp [ubar]
      change I.eval (fun ω => g (φ, ω)) hc_g - ((1 / Vn) * I.eval (fun ω => g (φ, ω)) hc_g) * Vn = 0
      field_simp [hVn_ne]; ring
    have hc_exp : Continuous (fun ω : UnitSphere (n + 1) =>
        ((ubar φ) ^ 2 * (1 : ℝ) + (2 * ubar φ) * gtilde (φ, ω)) + (gtilde (φ, ω)) ^ 2) :=
      pcont_add
        (pcont_add (pcont_const_mul ((ubar φ) ^ 2) (pcont_const 1))
          (pcont_const_mul (2 * ubar φ) hc_gt))
        (pcont_sq hc_gt)
    rw [I.eval_congr _ hc_exp (fun ω => by
        change (g (φ, ω)) ^ 2 = _
        have : g (φ, ω) = ubar φ + gtilde (φ, ω) := by dsimp [gtilde]; ring
        rw [this]; ring),
      I.map_add _ _
        (pcont_add (pcont_const_mul ((ubar φ) ^ 2) (pcont_const 1)) (pcont_const_mul (2 * ubar φ) hc_gt))
        (pcont_sq hc_gt) (hab := hc_exp),
      I.map_add _ _ (pcont_const_mul ((ubar φ) ^ 2) (pcont_const 1))
        (pcont_const_mul (2 * ubar φ) hc_gt)
        (hab := pcont_add (pcont_const_mul _ (pcont_const 1)) (pcont_const_mul _ hc_gt)),
      I.map_const_mul ((ubar φ) ^ 2) _ (pcont_const 1)
        (hcf := pcont_const_mul _ (pcont_const 1)),
      I.map_const_mul (2 * ubar φ) _ hc_gt (hcf := pcont_const_mul _ hc_gt),
      hgt_mean, mul_zero, add_zero]
    dsimp [H]; ring
  have hslice_grad :
      ∀ φ : ℝ,
        I.eval
          (fun ω => vecNormSq (fun i => ∑ j : Fin (n + 3),
            sphereProj (sphereSusp n φ ω).1 i j * du (sphereSusp n φ ω).1 j))
          (continuous_sphereSusp_slice n (continuous_sphereGradNormSq (n := n + 1) hsub hdu) φ) =
        Vn * (ubar' φ) ^ 2 + (Erad φ + Eang φ) := by
    intro φ
    have hpt_grad :
        ∀ ω : UnitSphere (n + 1),
          vecNormSq (fun i => ∑ j : Fin (n + 3),
            sphereProj (sphereSusp n φ ω).1 i j * du (sphereSusp n φ ω).1 j) =
          (dg_φ (φ, ω)) ^ 2 +
            vecNormSq (fun a => ∑ b : Fin (n + 2),
              sphereProj ω.1 a b * du (sphereSusp n φ ω).1 b.succ) :=
      fun ω => sphereSusp_proj_normSq_decomp n φ ω (du (sphereSusp n φ ω).1)
    have hc_dgt : Continuous (fun ω : UnitSphere (n + 1) => dgtilde (φ, ω)) :=
      (show Continuous (fun ω : UnitSphere (n + 1) => dgtilde (φ, ω)) from hdgtilde_cont.comp (continuous_const.prodMk continuous_id))
    have hc_dg : Continuous (fun ω : UnitSphere (n + 1) => dg_φ (φ, ω)) :=
      (show Continuous (fun ω : UnitSphere (n + 1) => dg_φ (φ, ω)) from hdg_φ_cont.comp (continuous_const.prodMk continuous_id))
    have hdgt_mean : I.eval (fun ω => dgtilde (φ, ω)) hc_dgt = 0 := by
      have hsub_c : Continuous (fun ω : UnitSphere (n + 1) => dg_φ (φ, ω) - ubar' φ) :=
        pcont_sub hc_dg (pcont_const (ubar' φ))
      rw [I.eval_congr hc_dgt hsub_c (fun _ => rfl),
        I.map_sub _ _ hc_dg (pcont_const (ubar' φ)) (hs := hsub_c),
        I.eval_const _ _]
      dsimp [ubar']
      change I.eval (fun ω => dg_φ (φ, ω)) hc_dg - ((1 / Vn) * I.eval (fun ω => dg_φ (φ, ω)) hc_dg) * Vn = 0
      field_simp [hVn_ne]; ring
    have hc_ang : Continuous (fun ω : UnitSphere (n + 1) =>
        vecNormSq (fun a => ∑ b : Fin (n + 2),
          sphereProj ω.1 a b * du (sphereSusp n φ ω).1 b.succ)) :=
      continuous_vecNormSq_of_coord (fun a =>
        continuous_finsetSum Finset.univ (fun b _ =>
          pcont_mul
            (continuous_sphereProj_entry (n + 1) a b)
            (hdu_slice_cont φ b.succ)))
    rw [I.eval_congr _ (pcont_add (pcont_sq hc_dg) hc_ang) hpt_grad,
      I.map_add _ _ (pcont_sq hc_dg) hc_ang (hab := pcont_add (pcont_sq hc_dg) hc_ang)]
    have hc_exp : Continuous (fun ω : UnitSphere (n + 1) =>
        ((ubar' φ) ^ 2 * (1 : ℝ) + (2 * ubar' φ) * dgtilde (φ, ω)) + (dgtilde (φ, ω)) ^ 2) :=
      pcont_add
        (pcont_add (pcont_const_mul ((ubar' φ) ^ 2) (pcont_const 1))
          (pcont_const_mul (2 * ubar' φ) hc_dgt))
        (pcont_sq hc_dgt)
    have hdg_decomp :
        I.eval (fun ω => (dg_φ (φ, ω)) ^ 2) (pcont_sq hc_dg) = Vn * (ubar' φ) ^ 2 + Erad φ := by
      rw [I.eval_congr _ hc_exp (fun ω => by
          have : dg_φ (φ, ω) = ubar' φ + dgtilde (φ, ω) := by dsimp [dgtilde]; ring
          rw [this]; ring),
        I.map_add _ _
          (pcont_add (pcont_const_mul ((ubar' φ) ^ 2) (pcont_const 1)) (pcont_const_mul (2 * ubar' φ) hc_dgt))
          (pcont_sq hc_dgt) (hab := hc_exp),
        I.map_add _ _ (pcont_const_mul ((ubar' φ) ^ 2) (pcont_const 1))
          (pcont_const_mul (2 * ubar' φ) hc_dgt)
          (hab := pcont_add (pcont_const_mul _ (pcont_const 1)) (pcont_const_mul _ hc_dgt)),
        I.map_const_mul ((ubar' φ) ^ 2) _ (pcont_const 1)
          (hcf := pcont_const_mul _ (pcont_const 1)),
        I.map_const_mul (2 * ubar' φ) _ hc_dgt (hcf := pcont_const_mul _ hc_dgt),
        hdgt_mean, mul_zero, add_zero]
      dsimp [Erad]; ring
    rw [hdg_decomp]; dsimp [Eang]; ring
  have hsc : ContinuousOn (fun φ : ℝ => (Real.sin φ) ^ (n + 1)) (Set.Icc 0 Real.pi) :=
    contOn_pt_pow Real.continuous_sin.continuousOn (n + 1)
  have hL_tot :
      (sphereSuspIntegralStep n I).eval (fun p => (u p.1) ^ 2)
        (pcont_sq (hu_cont.comp_continuous (continuous_unitSphere_val (n + 2)) hsub)) =
      Vn * cInt 0 Real.pi (fun φ => (Real.sin φ) ^ (n + 1) * (ubar φ) ^ 2) +
        cInt 0 Real.pi (fun φ => (Real.sin φ) ^ (n + 1) * H φ) := by
    rw [sphereSuspIntegralStep_eval]
    have hc :
        cInt 0 Real.pi (fun φ =>
          (Real.sin φ) ^ (n + 1) *
            I.eval (fun ω => (u (sphereSusp n φ ω).1) ^ 2)
              (continuous_sphereSusp_slice n
                (pcont_sq (hu_cont.comp_continuous (continuous_unitSphere_val (n + 2)) hsub)) φ)) =
        cInt 0 Real.pi (fun φ =>
          Vn * ((Real.sin φ) ^ (n + 1) * (ubar φ) ^ 2) +
            (Real.sin φ) ^ (n + 1) * H φ) :=
      cInt_congr hpi (fun φ _ => by rw [hslice_L2 φ]; ring)
    rw [hc,
      cInt_add hpi
        (contOn_pt_const_mul Vn (contOn_pt_mul hsc (contOn_pt_pow hubar_cont.continuousOn 2)))
        (contOn_pt_mul hsc hH_cont.continuousOn),
      cInt_const_mul hpi Vn (contOn_pt_mul hsc (contOn_pt_pow hubar_cont.continuousOn 2))]
  have hR_tot :
      (sphereSuspIntegralStep n I).eval
        (fun p => vecNormSq (fun i => ∑ j : Fin (n + 3), sphereProj p.1 i j * du p.1 j))
        (continuous_sphereGradNormSq (n := n + 1) hsub hdu) =
      Vn * cInt 0 Real.pi (fun φ => (Real.sin φ) ^ (n + 1) * (ubar' φ) ^ 2) +
        cInt 0 Real.pi (fun φ => (Real.sin φ) ^ (n + 1) * (Erad φ + Eang φ)) := by
    rw [sphereSuspIntegralStep_eval]
    have hc :
        cInt 0 Real.pi (fun φ =>
          (Real.sin φ) ^ (n + 1) *
            I.eval (fun ω => vecNormSq (fun i => ∑ j : Fin (n + 3),
              sphereProj (sphereSusp n φ ω).1 i j * du (sphereSusp n φ ω).1 j))
              (continuous_sphereSusp_slice n
                (continuous_sphereGradNormSq (n := n + 1) hsub hdu) φ)) =
        cInt 0 Real.pi (fun φ =>
          Vn * ((Real.sin φ) ^ (n + 1) * (ubar' φ) ^ 2) +
            (Real.sin φ) ^ (n + 1) * (Erad φ + Eang φ)) :=
      cInt_congr hpi (fun φ _ => by rw [hslice_grad φ]; ring)
    rw [hc,
      cInt_add hpi
        (contOn_pt_const_mul Vn (contOn_pt_mul hsc (contOn_pt_pow hubar'_cont.continuousOn 2)))
        (contOn_pt_mul hsc (contOn_pt_add hErad_cont.continuousOn hEang_cont.continuousOn)),
      cInt_const_mul hpi Vn (contOn_pt_mul hsc (contOn_pt_pow hubar'_cont.continuousOn 2))]
  rw [hL_tot, hR_tot]
  have hzonal_Vn := mul_le_mul_of_nonneg_left hzonal (le_of_lt hVn_pos)
  dsimp at hzonal hnonzonal hzonal_Vn
  linarith

/-- **Sharp Spherical Lichnerowicz-Poincaré Inequality (`λ₁(S^{n+1}) = n + 1`, `∀ n : ℕ`)**:
For every mean-zero `C¹` function `u` on an open neighborhood `U` of `S^{n+1} ⊂ ℝ^{n+2}`,
`(n + 1) * ∫_{S^{n+1}} u² ≤ ∫_{S^{n+1}} |∇_{S^{n+1}} u|²`. -/
theorem sphereRiemannianIntegral_poincare (n : ℕ) :
    ∀ {U : Set (Fin (n + 2) → ℝ)} (_ : IsOpen U)
      (hsub : ∀ p : UnitSphere (n + 1), p.1 ∈ U)
      {u : (Fin (n + 2) → ℝ) → ℝ} {du : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ}
      (hu_cont : ContinuousOn u U)
      (hdu : HasContPartialsOn U u du)
      (_ :
        (sphereRiemannianIntegral n).eval (fun p => u p.1)
          (hu_cont.comp_continuous (continuous_unitSphere_val (n + 1)) hsub) = 0),
      ((n + 1 : ℕ) : ℝ) *
        (sphereRiemannianIntegral n).eval (fun p => (u p.1) ^ 2)
          (pcont_sq (hu_cont.comp_continuous (continuous_unitSphere_val (n + 1)) hsub)) ≤
      (sphereRiemannianIntegral n).eval
        (fun p => vecNormSq (fun i => ∑ j : Fin (n + 2), sphereProj p.1 i j * du p.1 j))
        (continuous_sphereGradNormSq hsub hdu) := by
  induction n with
  | zero =>
      intro U hU hsub u du hu_cont hdu hmean
      exact sphereCircleIntegral_poincare hU hsub hu_cont hdu hmean
  | succ n ih =>
      intro U hU hsub u du hu_cont hdu hmean
      exact spherePoincare_susp_step n (sphereRiemannianIntegral n)
        (sphereRiemannianIntegral_vol_pos n) ih hU hsub hu_cont hdu hmean

/-! ## Section 3: Clifford Product Riemannian Measure `I_1 ⊗ I_{m-1}`, Concrete `SmoothMinimalHypersurfaceSpectralGeometry` Realization, and Unconditional Spectrum of `Σ_{1, m-1}` -/

/-- Continuity of `F` on an open set `U ⊆ ℝ^n` from `HasContPartialsOn U F gF` via the
coordinate-step Mean Value Theorem `exists_coord_mvt_box`. -/
lemma HasContPartialsOn.continuousOn {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {F : (Fin n → ℝ) → ℝ} {gF : (Fin n → ℝ) → Fin n → ℝ}
    (hF : HasContPartialsOn U F gF) :
    ContinuousOn F U := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  obtain ⟨r₀, hr₀_pos, hball_U⟩ := Metric.isOpen_iff.mp hU x hx
  let Gnorm : (Fin n → ℝ) → ℝ := fun z => ∑ k : Fin n, |gF z k|
  have hG_contOn : ContinuousOn Gnorm U :=
    continuousOn_finsetSum Finset.univ (fun k _ => (hF.grad_contOn k).abs)
  have hG_at := Metric.continuousOn_iff.mp hG_contOn x hx 1 zero_lt_one
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hG_at
  set M : ℝ := Gnorm x + 1
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ Gnorm x := Finset.sum_nonneg (fun k _ => abs_nonneg _)
    linarith
  set r₁ : ℝ := min (r₀ / 2) (δ₁ / 2)
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hr₀_pos) (half_pos hδ₁_pos)
  set δ : ℝ := min r₁ (ε / (((n : ℝ) + 1) * M))
  have hδ_pos : 0 < δ := lt_min hr₁_pos (div_pos hε (by positivity))
  refine ⟨δ, hδ_pos, fun y _ hy_dist => ?_⟩
  have hbox_U : ∀ z : Fin n → ℝ, (∀ k : Fin n, |z k - x k| ≤ δ) → z ∈ U := by
    intro z hz
    refine hball_U ?_
    rw [Metric.mem_ball, dist_pi_lt_iff hr₀_pos]
    intro k
    rw [Real.dist_eq]
    have hle : δ ≤ r₀ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith [hz k, hr₀_pos]
  have hy_box : ∀ k : Fin n, |y k - x k| ≤ δ := by
    intro k
    rw [← Real.dist_eq]
    exact le_of_lt (lt_of_le_of_lt (dist_le_pi_dist y x k) hy_dist)
  obtain ⟨ξ, hξ_box, hξ_U, hmvt⟩ := exists_coord_mvt_box hF hbox_U hy_box
  rw [Real.dist_eq, hmvt]
  have hterm_le : ∀ k : Fin n, |gF (ξ k) k * (y k - x k)| ≤ M * δ := by
    intro k
    rw [abs_mul]
    have hξ_dist : dist (ξ k) x < δ₁ := by
      rw [dist_pi_lt_iff hδ₁_pos]
      intro j
      rw [Real.dist_eq]
      have h1 : |ξ k j - x j| ≤ δ := le_trans (hξ_box k j) (hy_box j)
      have h2 : δ ≤ δ₁ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
      linarith [hδ₁_pos]
    have hG_lt := hδ₁ (ξ k) (hξ_U k) hξ_dist
    rw [Real.dist_eq] at hG_lt
    have hG_le : Gnorm (ξ k) < M := by
      have := (abs_lt.mp hG_lt).2
      dsimp [M]; linarith
    have hk_le : |gF (ξ k) k| ≤ Gnorm (ξ k) :=
      Finset.single_le_sum (f := fun j : Fin n => |gF (ξ k) j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    exact mul_le_mul (le_of_lt (lt_of_le_of_lt hk_le hG_le)) (hy_box k)
      (abs_nonneg _) (le_of_lt hM_pos)
  calc
    |∑ k : Fin n, gF (ξ k) k * (y k - x k)|
      ≤ ∑ k : Fin n, |gF (ξ k) k * (y k - x k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin n, (M * δ) := Finset.sum_le_sum (fun k _ => hterm_le k)
    _ = (n : ℝ) * (M * δ) := by simp
    _ < ((n : ℝ) + 1) * (M * δ) := by nlinarith [mul_pos hM_pos hδ_pos]
    _ = (((n : ℝ) + 1) * M) * δ := by ring
    _ ≤ (((n : ℝ) + 1) * M) * (ε / (((n : ℝ) + 1) * M)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    _ = ε := mul_div_cancel₀ ε (ne_of_gt (by positivity))

/-- Variance / Cauchy-Schwarz inequality on any positive `SurfaceIntegralFunctional`:
`(∫_Σ f)² ≤ Vol(Σ) * ∫_Σ f²`. -/
lemma SurfaceIntegralFunctional.sq_eval_le_vol_mul_eval_sq
    {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma)
    (hVol : 0 < I.eval (fun _ => (1 : ℝ)) (pcont_const 1))
    {f : Sigma → ℝ} (hf : Continuous f) :
    (I.eval f hf) ^ 2 ≤
      I.eval (fun _ => (1 : ℝ)) (pcont_const 1) *
        I.eval (fun p => (f p) ^ 2) (pcont_sq hf) := by
  set V : ℝ := I.eval (fun _ => (1 : ℝ)) (pcont_const 1)
  set S : ℝ := I.eval f hf
  have hV_ne : V ≠ 0 := ne_of_gt hVol
  let μ : ℝ := S / V
  have hsub_c : Continuous (fun p : Sigma => f p - μ) := pcont_sub hf (pcont_const μ)
  have hnn : 0 ≤ I.eval (fun p => (f p - μ) ^ 2) (pcont_sq hsub_c) :=
    I.nonneg_of_pointwise _ (pcont_sq hsub_c) (fun _ => sq_nonneg _)
  have hexp_c : Continuous (fun p : Sigma => ((f p) ^ 2 - (2 * μ) * f p) + μ ^ 2) :=
    pcont_add (pcont_sub (pcont_sq hf) (pcont_const_mul (2 * μ) hf)) (pcont_const (μ ^ 2))
  rw [I.eval_congr _ hexp_c (fun p => by ring),
    I.map_add _ _ (pcont_sub (pcont_sq hf) (pcont_const_mul (2 * μ) hf))
      (pcont_const (μ ^ 2)) (hab := hexp_c),
    I.map_sub _ _ (pcont_sq hf) (pcont_const_mul (2 * μ) hf)
      (hs := pcont_sub (pcont_sq hf) (pcont_const_mul (2 * μ) hf)),
    I.map_const_mul (2 * μ) f hf (hcf := pcont_const_mul (2 * μ) hf),
    I.eval_const (μ ^ 2) (pcont_const (μ ^ 2))] at hnn
  have hmulV : 0 ≤ V * (I.eval (fun p => (f p) ^ 2) (pcont_sq hf) - (2 * μ) * S + μ ^ 2 * V) :=
    mul_nonneg (le_of_lt hVol) hnn
  have hid :
      V * (I.eval (fun p => (f p) ^ 2) (pcont_sq hf) - (2 * μ) * S + μ ^ 2 * V) =
        V * I.eval (fun p => (f p) ^ 2) (pcont_sq hf) - S ^ 2 := by
    dsimp [μ]; field_simp [hV_ne]; ring
  linarith

/-- Opaque-`Ik` suspension step for Fubini between `sphereCircleIntegral` and `sphereSuspIntegralStep`. -/
private lemma sphereCircle_fubini_step (k : ℕ)
    (Ik : SurfaceIntegralFunctional (UnitSphere (k + 1)))
    (ih :
      ∀ {H : UnitSphere 1 × UnitSphere (k + 1) → ℝ} (hH : Continuous H),
        sphereCircleIntegral.eval
          (fun ξ : UnitSphere 1 =>
            Ik.eval (fun ω => H (ξ, ω))
              (show Continuous (fun ω => H (ξ, ω)) from
                hH.comp (continuous_const.prodMk continuous_id)))
          (Ik.continuous_param hH) =
        Ik.eval
          (fun ω : UnitSphere (k + 1) =>
            sphereCircleIntegral.eval (fun ξ => H (ξ, ω))
              (show Continuous (fun ξ => H (ξ, ω)) from
                hH.comp (continuous_id.prodMk continuous_const)))
          (sphereCircleIntegral.continuous_param
            (show Continuous (fun p : UnitSphere (k + 1) × UnitSphere 1 => H (p.2, p.1)) from
              hH.comp (continuous_snd.prodMk continuous_fst))))
    {F : UnitSphere 1 × UnitSphere (k + 2) → ℝ} (hF : Continuous F) :
    sphereCircleIntegral.eval
      (fun ξ : UnitSphere 1 =>
        (sphereSuspIntegralStep k Ik).eval (fun η => F (ξ, η))
          (show Continuous (fun η => F (ξ, η)) from
            hF.comp (continuous_const.prodMk continuous_id)))
      ((sphereSuspIntegralStep k Ik).continuous_param hF) =
    (sphereSuspIntegralStep k Ik).eval
      (fun η : UnitSphere (k + 2) =>
        sphereCircleIntegral.eval (fun ξ => F (ξ, η))
          (show Continuous (fun ξ => F (ξ, η)) from
            hF.comp (continuous_id.prodMk continuous_const)))
      (sphereCircleIntegral.continuous_param
        (show Continuous (fun p : UnitSphere (k + 2) × UnitSphere 1 => F (p.2, p.1)) from
          hF.comp (continuous_snd.prodMk continuous_fst))) := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hpi : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
  rw [sphereCircleIntegral_eval, sphereSuspIntegralStep_eval]
  have hG_inner : Continuous (fun p : (ℝ × ℝ) × UnitSphere (k + 1) =>
      F (circleParam p.1.1, sphereSusp k p.1.2 p.2)) :=
    hF.comp ((continuous_circleParam.comp (continuous_fst.comp continuous_fst)).prodMk
      ((continuous_sphereSusp k).comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  let G : ℝ × ℝ → ℝ := fun q =>
    (Real.sin q.2) ^ (k + 1) *
      Ik.eval (fun ω => F (circleParam q.1, sphereSusp k q.2 ω))
        (show Continuous (fun ω => F (circleParam q.1, sphereSusp k q.2 ω)) from
          hG_inner.comp (continuous_const.prodMk continuous_id))
  have hG_cont : Continuous G :=
    pcont_mul ((Real.continuous_sin.pow (k + 1)).comp continuous_snd)
      (Ik.continuous_param hG_inner)
  have hL :
      cInt 0 (2 * Real.pi) (fun θ =>
        (sphereSuspIntegralStep k Ik).eval (fun η => F (circleParam θ, η))
          (show Continuous (fun η => F (circleParam θ, η)) from
            hF.comp (continuous_const.prodMk continuous_id))) =
      cInt 0 (2 * Real.pi) (fun θ => cInt 0 Real.pi (fun φ => G (θ, φ))) := by
    refine cInt_congr h2pi (fun θ _ => ?_)
    rw [sphereSuspIntegralStep_eval]
  rw [hL, cInt_comm h2pi hpi hG_cont.continuousOn]
  refine cInt_congr hpi (fun φ _ => ?_)
  let Fφ : UnitSphere 1 × UnitSphere (k + 1) → ℝ := fun p => F (p.1, sphereSusp k φ p.2)
  have hFφ : Continuous Fφ :=
    hF.comp (continuous_fst.prodMk
      ((continuous_sphereSusp k).comp (continuous_const.prodMk continuous_snd)))
  have hIk_θ : Continuous (fun θ : ℝ =>
      Ik.eval (fun ω => Fφ (circleParam θ, ω))
        (show Continuous (fun ω => Fφ (circleParam θ, ω)) from
          hFφ.comp (continuous_const.prodMk continuous_id))) :=
    (Ik.continuous_param hFφ).comp continuous_circleParam
  have hpull :
      cInt 0 (2 * Real.pi) (fun θ => G (θ, φ)) =
        (Real.sin φ) ^ (k + 1) *
          cInt 0 (2 * Real.pi) (fun θ =>
            Ik.eval (fun ω => Fφ (circleParam θ, ω))
              (show Continuous (fun ω => Fφ (circleParam θ, ω)) from
                hFφ.comp (continuous_const.prodMk continuous_id))) := by
    have hc :
        cInt 0 (2 * Real.pi) (fun θ => G (θ, φ)) =
          cInt 0 (2 * Real.pi) (fun θ =>
            (Real.sin φ) ^ (k + 1) *
              Ik.eval (fun ω => Fφ (circleParam θ, ω))
                (show Continuous (fun ω => Fφ (circleParam θ, ω)) from
                  hFφ.comp (continuous_const.prodMk continuous_id))) :=
      cInt_congr h2pi (fun θ _ => by dsimp [G, Fφ])
    rw [hc]
    exact cInt_const_mul h2pi ((Real.sin φ) ^ (k + 1)) hIk_θ.continuousOn
  rw [hpull]
  congr 1
  have hsub := ih hFφ
  rw [sphereCircleIntegral_eval] at hsub
  rw [hsub]

/-- Fubini theorem between `sphereCircleIntegral` on `S^1` and `sphereRiemannianIntegral k` on
`S^{k+1}` (`∀ k : ℕ`). -/
theorem sphereCircle_fubini (k : ℕ) :
    ∀ {F : UnitSphere 1 × UnitSphere (k + 1) → ℝ} (hF : Continuous F),
      sphereCircleIntegral.eval
        (fun ξ : UnitSphere 1 =>
          (sphereRiemannianIntegral k).eval (fun η => F (ξ, η))
            (show Continuous (fun η => F (ξ, η)) from
              hF.comp (continuous_const.prodMk continuous_id)))
        ((sphereRiemannianIntegral k).continuous_param hF) =
      (sphereRiemannianIntegral k).eval
        (fun η : UnitSphere (k + 1) =>
          sphereCircleIntegral.eval (fun ξ => F (ξ, η))
            (show Continuous (fun ξ => F (ξ, η)) from
              hF.comp (continuous_id.prodMk continuous_const)))
        (sphereCircleIntegral.continuous_param
          (show Continuous (fun p : UnitSphere (k + 1) × UnitSphere 1 => F (p.2, p.1)) from
            hF.comp (continuous_snd.prodMk continuous_fst))) := by
  induction k with
  | zero =>
      intro F hF
      have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      have hz : sphereRiemannianIntegral 0 = sphereCircleIntegral := rfl
      simp only [hz, sphereCircleIntegral_eval]
      let G0 : ℝ × ℝ → ℝ := fun q => F (circleParam q.1, circleParam q.2)
      have hG0 : Continuous G0 :=
        hF.comp ((continuous_circleParam.comp continuous_fst).prodMk
          (continuous_circleParam.comp continuous_snd))
      exact cInt_comm (F := G0) h2pi h2pi hG0.continuousOn
  | succ k ih =>
      intro F hF
      exact sphereCircle_fubini_step k (sphereRiemannianIntegral k) ih hF

/-- Generic scaled product `SurfaceIntegralFunctional` pushed forward along a continuous map
`emb : X → Y → Z` (with opaque `IX`, `IY` avoiding recursive unfolding). -/
noncomputable def scaledProductSurfaceIntegral
    {X Y Z : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace Z] [CompactSpace Z]
    (scale : ℝ) (hscale : 0 ≤ scale)
    (IX : SurfaceIntegralFunctional X) (IY : SurfaceIntegralFunctional Y)
    (emb : X → Y → Z) (hemb : Continuous (fun q : X × Y => emb q.1 q.2)) :
    SurfaceIntegralFunctional Z where
  int := fun f =>
    let Fprod : X × Y → ℝ := fun q => f.1 (emb q.1 q.2)
    have hFprod : Continuous Fprod := f.2.comp hemb
    scale *
      IX.eval
        (fun x : X =>
          IY.eval (fun y => Fprod (x, y))
            (hFprod.comp (continuous_const.prodMk continuous_id)))
        (IY.continuous_param hFprod)
  map_add_sub := fun f g => by
    have hFc : Continuous (fun q : X × Y => f.1 (emb q.1 q.2)) := f.2.comp hemb
    have hGc : Continuous (fun q : X × Y => g.1 (emb q.1 q.2)) := g.2.comp hemb
    have hFGc : Continuous (fun q : X × Y => f.1 (emb q.1 q.2) + g.1 (emb q.1 q.2)) :=
      pcont_add hFc hGc
    have hF₁ : Continuous (fun x : X =>
        IY.eval (fun y => f.1 (emb x y))
          (show Continuous (fun y => f.1 (emb x y)) from
            hFc.comp (continuous_const.prodMk continuous_id))) :=
      IY.continuous_param hFc
    have hG₁ : Continuous (fun x : X =>
        IY.eval (fun y => g.1 (emb x y))
          (show Continuous (fun y => g.1 (emb x y)) from
            hGc.comp (continuous_const.prodMk continuous_id))) :=
      IY.continuous_param hGc
    have hcongr :
        IX.eval
          (fun x : X =>
            IY.eval (fun y => f.1 (emb x y) + g.1 (emb x y))
              (show Continuous (fun y => f.1 (emb x y) + g.1 (emb x y)) from
                hFGc.comp (continuous_const.prodMk continuous_id)))
          (IY.continuous_param hFGc) =
        IX.eval _ (pcont_add hF₁ hG₁) := by
      refine IX.eval_congr _ (pcont_add hF₁ hG₁) (fun x => ?_)
      have hfx : Continuous (fun y => f.1 (emb x y)) := hFc.comp (continuous_const.prodMk continuous_id)
      have hgx : Continuous (fun y => g.1 (emb x y)) := hGc.comp (continuous_const.prodMk continuous_id)
      rw [IY.eval_congr _ (pcont_add hfx hgx) (fun _ => rfl)]
      exact IY.map_add _ _ hfx hgx (hab := pcont_add hfx hgx)
    change scale * IX.eval
        (fun x : X =>
          IY.eval (fun y => f.1 (emb x y) + g.1 (emb x y))
            (show Continuous (fun y => f.1 (emb x y) + g.1 (emb x y)) from
              hFGc.comp (continuous_const.prodMk continuous_id)))
        (IY.continuous_param hFGc) = _
    rw [hcongr, IX.map_add _ _ hF₁ hG₁ (hab := pcont_add hF₁ hG₁), mul_add]
  map_const_mul_sub := fun c f => by
    have hFc : Continuous (fun q : X × Y => f.1 (emb q.1 q.2)) := f.2.comp hemb
    have hcFc : Continuous (fun q : X × Y => c * f.1 (emb q.1 q.2)) := pcont_const_mul c hFc
    have hF₁ : Continuous (fun x : X =>
        IY.eval (fun y => f.1 (emb x y))
          (show Continuous (fun y => f.1 (emb x y)) from
            hFc.comp (continuous_const.prodMk continuous_id))) :=
      IY.continuous_param hFc
    have hcongr :
        IX.eval
          (fun x : X =>
            IY.eval (fun y => c * f.1 (emb x y))
              (show Continuous (fun y => c * f.1 (emb x y)) from
                hcFc.comp (continuous_const.prodMk continuous_id)))
          (IY.continuous_param hcFc) =
        IX.eval _ (pcont_const_mul c hF₁) := by
      refine IX.eval_congr _ (pcont_const_mul c hF₁) (fun x => ?_)
      have hfx : Continuous (fun y => f.1 (emb x y)) := hFc.comp (continuous_const.prodMk continuous_id)
      rw [IY.eval_congr _ (pcont_const_mul c hfx) (fun _ => rfl)]
      exact IY.map_const_mul c _ hfx (hcf := pcont_const_mul c hfx)
    change scale * IX.eval
        (fun x : X =>
          IY.eval (fun y => c * f.1 (emb x y))
            (show Continuous (fun y => c * f.1 (emb x y)) from
              hcFc.comp (continuous_const.prodMk continuous_id)))
        (IY.continuous_param hcFc) = _
    rw [hcongr, IX.map_const_mul c _ hF₁ (hcf := pcont_const_mul c hF₁)]; ring
  nonneg_of_pointwise_sub := fun f hf =>
    mul_nonneg hscale
      (IX.nonneg_of_pointwise _ _ (fun x =>
        IY.nonneg_of_pointwise _ _ (fun y => hf (emb x y))))

@[simp] lemma scaledProductSurfaceIntegral_eval
    {X Y Z : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace Z] [CompactSpace Z]
    (scale : ℝ) (hscale : 0 ≤ scale)
    (IX : SurfaceIntegralFunctional X) (IY : SurfaceIntegralFunctional Y)
    (emb : X → Y → Z) (hemb : Continuous (fun q : X × Y => emb q.1 q.2))
    (g : Z → ℝ) (hg : Continuous g) :
    (scaledProductSurfaceIntegral scale hscale IX IY emb hemb).eval g hg =
      scale *
        IX.eval
          (fun x : X =>
            IY.eval (fun y => g (emb x y))
              ((show Continuous (fun q : X × Y => g (emb q.1 q.2)) from hg.comp hemb).comp
                (continuous_const.prodMk continuous_id)))
          (IY.continuous_param (show Continuous (fun q : X × Y => g (emb q.1 q.2)) from hg.comp hemb)) := rfl

lemma fin_lt2_lt_add2 {m i : ℕ} (hi : i < 2) : i < m + 2 := by omega

lemma fin_sub2_lt {m : ℕ} (i : Fin (m + 2)) (hi : ¬ i.1 < 2) : i.1 - 2 < m - 2 + 2 := by omega

lemma fin_add2_lt {m : ℕ} (hm : 2 ≤ m) (a : Fin (m - 2 + 2)) : a.1 + 2 < m + 2 := by omega

lemma fin_const0_lt (m : ℕ) : 0 < m + 2 := by omega

lemma fin_const1_lt (m : ℕ) : 1 < m + 2 := by omega

/-- Bilinear ambient embedding `(ξ, η) ↦ ((1 / √m) • ξ, √((m - 1) / m) • η)` from
`ℝ^2 × ℝ^{(m - 2) + 2}` into `ℝ^{m + 2}`. -/
noncomputable def cliffordProdVec (m : ℕ) (_hm : 2 ≤ m)
    (ξ : Fin 2 → ℝ) (η : Fin (m - 2 + 2) → ℝ) (i : Fin (m + 2)) : ℝ :=
  if hi : i.1 < 2 then
    (1 / Real.sqrt (m : ℝ)) * ξ ⟨i.1, hi⟩
  else
    Real.sqrt (((m : ℝ) - 1) / (m : ℝ)) * η ⟨i.1 - 2, fin_sub2_lt i hi⟩

lemma cliffordProdVec_fst (m : ℕ) (hm : 2 ≤ m)
    (ξ : Fin 2 → ℝ) (η : Fin (m - 2 + 2) → ℝ) (p : Fin 2) :
    cliffordProdVec m hm ξ η ⟨p.1, fin_lt2_lt_add2 p.2⟩ = (1 / Real.sqrt (m : ℝ)) * ξ p := by
  unfold cliffordProdVec
  have hp : (⟨p.1, fin_lt2_lt_add2 p.2⟩ : Fin (m + 2)).1 < 2 := p.2
  simp [hp]

lemma cliffordProdVec_snd (m : ℕ) (hm : 2 ≤ m)
    (ξ : Fin 2 → ℝ) (η : Fin (m - 2 + 2) → ℝ) (a : Fin (m - 2 + 2)) :
    cliffordProdVec m hm ξ η ⟨a.1 + 2, fin_add2_lt hm a⟩ =
      Real.sqrt (((m : ℝ) - 1) / (m : ℝ)) * η a := by
  unfold cliffordProdVec
  have ha : ¬ ((⟨a.1 + 2, fin_add2_lt hm a⟩ : Fin (m + 2)).1 < 2) := by dsimp; omega
  simp [ha]

lemma sum_fin_clifford_split {m : ℕ} (hm : 2 ≤ m) (f : Fin (m + 2) → ℝ) :
    (∑ i : Fin (m + 2), f i) =
      (∑ p : Fin 2, f ⟨p.1, fin_lt2_lt_add2 p.2⟩) +
        (∑ a : Fin (m - 2 + 2), f ⟨a.1 + 2, fin_add2_lt hm a⟩) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, (Nat.sub_add_cancel hm).symm⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_two]
  have h0 : f 0 = f ⟨(0 : Fin 2).1, fin_lt2_lt_add2 (0 : Fin 2).2⟩ := rfl
  have h1 : f (Fin.succ 0) = f ⟨(1 : Fin 2).1, fin_lt2_lt_add2 (1 : Fin 2).2⟩ := by congr 1
  have htail :
      (∑ j : Fin (k + 2), f j.succ.succ) =
        ∑ a : Fin ((k + 2) - 2 + 2), f ⟨a.1 + 2, fin_add2_lt hm a⟩ :=
    Finset.sum_congr rfl (fun j _ => by congr 1)
  rw [h0, h1, htail, ← add_assoc]

theorem cliffordProdVec_mem_carrierSet {m : ℕ} (hm : 2 ≤ m)
    (ξ : UnitSphere 1) (η : UnitSphere (m - 2 + 1)) :
    cliffordProdVec m hm ξ.1 η.1 ∈ (cliffordMinimalHypersurface m hm).carrierSet := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_nn : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  have hr1_sq : (1 / Real.sqrt (m : ℝ)) ^ 2 = 1 / (m : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hm_pos)]
  have hr2_sq : (Real.sqrt (((m : ℝ) - 1) / (m : ℝ))) ^ 2 = ((m : ℝ) - 1) / (m : ℝ) :=
    Real.sq_sqrt (div_nonneg hm1_nn (le_of_lt hm_pos))
  have hs1 :
      (∑ p : Fin 2, (cliffordProdVec m hm ξ.1 η.1 ⟨p.1, fin_lt2_lt_add2 p.2⟩) ^ 2) = 1 / (m : ℝ) := by
    simp_rw [cliffordProdVec_fst, mul_pow, ← Finset.mul_sum]
    change (1 / Real.sqrt (m : ℝ)) ^ 2 * vecNormSq ξ.1 = 1 / (m : ℝ)
    rw [ξ.2, mul_one, hr1_sq]
  have hs2 :
      (∑ a : Fin (m - 2 + 2), (cliffordProdVec m hm ξ.1 η.1 ⟨a.1 + 2, fin_add2_lt hm a⟩) ^ 2) =
        ((m : ℝ) - 1) / (m : ℝ) := by
    simp_rw [cliffordProdVec_snd, mul_pow, ← Finset.mul_sum]
    change (Real.sqrt (((m : ℝ) - 1) / (m : ℝ))) ^ 2 * vecNormSq η.1 = ((m : ℝ) - 1) / (m : ℝ)
    rw [η.2, mul_one, hr2_sq]
  constructor
  · unfold vecNormSq
    rw [sum_fin_clifford_split hm, hs1, hs2]
    field_simp [ne_of_gt hm_pos]; ring
  · show (cliffordDefiningFunction m).val (cliffordProdVec m hm ξ.1 η.1) = 0
    dsimp [cliffordDefiningFunction]
    rw [sum_fin_clifford_split hm]
    have hw1 :
        (∑ p : Fin 2, cliffordWeight m ⟨p.1, fin_lt2_lt_add2 p.2⟩ *
          (cliffordProdVec m hm ξ.1 η.1 ⟨p.1, fin_lt2_lt_add2 p.2⟩) ^ 2) =
        ((m : ℝ) - 1) * (1 / (m : ℝ)) := by
      have hpt : ∀ p : Fin 2, cliffordWeight m ⟨p.1, fin_lt2_lt_add2 p.2⟩ = (m : ℝ) - 1 := by
        intro p; unfold cliffordWeight; simp [p.2]
      simp_rw [hpt, ← Finset.mul_sum, hs1]
    have hw2 :
        (∑ a : Fin (m - 2 + 2), cliffordWeight m ⟨a.1 + 2, fin_add2_lt hm a⟩ *
          (cliffordProdVec m hm ξ.1 η.1 ⟨a.1 + 2, fin_add2_lt hm a⟩) ^ 2) =
        -(((m : ℝ) - 1) / (m : ℝ)) := by
      have hpt : ∀ a : Fin (m - 2 + 2),
          cliffordWeight m ⟨a.1 + 2, fin_add2_lt hm a⟩ = -1 := by
        intro a; unfold cliffordWeight
        have hna : ¬ ((⟨a.1 + 2, fin_add2_lt hm a⟩ : Fin (m + 2)).1 < 2) := by dsimp; omega
        simp [hna]
      simp_rw [hpt, neg_one_mul, Finset.sum_neg_distrib, hs2]
    rw [hw1, hw2]; ring

/-- Product diffeomorphism `UnitSphere 1 × UnitSphere (m - 2 + 1) → Σ_{1, m-1}`. -/
noncomputable def cliffordProdEmbed (m : ℕ) (hm : 2 ≤ m)
    (ξ : UnitSphere 1) (η : UnitSphere (m - 2 + 1)) :
    (cliffordMinimalHypersurface m hm).carrier :=
  ⟨cliffordProdVec m hm ξ.1 η.1, cliffordProdVec_mem_carrierSet hm ξ η⟩

lemma continuous_cliffordProdEmbed (m : ℕ) (hm : 2 ≤ m) :
    Continuous (fun q : UnitSphere 1 × UnitSphere (m - 2 + 1) =>
      cliffordProdEmbed m hm q.1 q.2) := by
  refine Continuous.subtype_mk (continuous_pi (fun i => ?_)) _
  unfold cliffordProdVec
  by_cases hi : i.1 < 2
  · simp only [hi, ↓reduceDIte]
    exact continuous_const.mul
      ((continuous_unitSphere_coord 1 ⟨i.1, hi⟩).comp continuous_fst)
  · simp only [hi, ↓reduceDIte]
    exact continuous_const.mul
      ((continuous_unitSphere_coord (m - 2 + 1) ⟨i.1 - 2, fin_sub2_lt i hi⟩).comp continuous_snd)

/-- Surjectivity of `cliffordProdEmbed m hm` onto `(cliffordMinimalHypersurface m hm).carrier`. -/
lemma exists_cliffordProdEmbed_eq {m : ℕ} (hm : 2 ≤ m)
    (x : (cliffordMinimalHypersurface m hm).carrier) :
    ∃ (ξ : UnitSphere 1) (η : UnitSphere (m - 2 + 1)),
      cliffordProdEmbed m hm ξ η = x := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  rcases x with ⟨xv, hx1, hx0⟩
  obtain ⟨hf1, hf2⟩ := clifford_factor_normSq hm hx1 hx0
  set r₁ : ℝ := 1 / Real.sqrt (m : ℝ)
  set r₂ : ℝ := Real.sqrt (((m : ℝ) - 1) / (m : ℝ))
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₂_pos : 0 < r₂ := Real.sqrt_pos.mpr (by positivity)
  have hr₁_sq : r₁ ^ 2 = 1 / (m : ℝ) := by
    dsimp [r₁]; rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hm_pos)]
  have hr₂_sq : r₂ ^ 2 = ((m : ℝ) - 1) / (m : ℝ) :=
    Real.sq_sqrt (by positivity)
  let ξ : UnitSphere 1 :=
    ⟨fun p : Fin 2 => xv ⟨p.1, fin_lt2_lt_add2 p.2⟩ / r₁, by
      unfold vecNormSq
      rw [Fin.sum_univ_two]
      have h0 : (xv ⟨(0 : Fin 2).1, fin_lt2_lt_add2 (0 : Fin 2).2⟩ / r₁) ^ 2 = (xv ⟨0, fin_const0_lt m⟩) ^ 2 / r₁ ^ 2 :=
        div_pow _ _ 2
      have h1 : (xv ⟨(1 : Fin 2).1, fin_lt2_lt_add2 (1 : Fin 2).2⟩ / r₁) ^ 2 = (xv ⟨1, fin_const1_lt m⟩) ^ 2 / r₁ ^ 2 :=
        div_pow _ _ 2
      change (xv ⟨(0 : Fin 2).1, fin_lt2_lt_add2 (0 : Fin 2).2⟩ / r₁) ^ 2 + (xv ⟨(1 : Fin 2).1, fin_lt2_lt_add2 (1 : Fin 2).2⟩ / r₁) ^ 2 = 1
      rw [h0, h1, ← add_div, hr₁_sq, hf1, div_self (ne_of_gt (by positivity))]⟩
  let η : UnitSphere (m - 2 + 1) :=
    ⟨fun a : Fin (m - 2 + 2) => xv ⟨a.1 + 2, fin_add2_lt hm a⟩ / r₂, by
      unfold vecNormSq
      simp_rw [div_pow, div_eq_mul_inv, ← Finset.sum_mul, hr₂_sq]
      have hsum_eq :
          (∑ a : Fin (m - 2 + 2), (xv ⟨a.1 + 2, fin_add2_lt hm a⟩) ^ 2) =
            ∑ j : Fin m, (xv ⟨j.1 + 2, by omega⟩) ^ 2 := by
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, (Nat.sub_add_cancel hm).symm⟩
        rfl
      rw [hsum_eq, hf2, mul_inv_cancel₀ (ne_of_gt (by positivity))]⟩
  refine ⟨ξ, η, ?_⟩
  apply Subtype.ext; funext i
  unfold cliffordProdEmbed cliffordProdVec
  dsimp only [ξ, η]
  by_cases hi : i.1 < 2
  · simp only [hi, ↓reduceDIte]
    exact mul_div_cancel₀ _ (ne_of_gt hr₁_pos)
  · simp only [hi, ↓reduceDIte]
    have hidx : (⟨i.1 - 2 + 2, by omega⟩ : Fin (m + 2)) = i := by
      apply Fin.ext; dsimp; omega
    rw [hidx]
    exact mul_div_cancel₀ _ (ne_of_gt hr₂_pos)

lemma cliffordProdVec_eq_dite (m : ℕ) (hm : 2 ≤ m)
    (ξ : Fin 2 → ℝ) (η : Fin (m - 2 + 2) → ℝ) (i : Fin (m + 2)) :
    cliffordProdVec m hm ξ η i =
      if hi : i.1 < 2 then
        (1 / Real.sqrt (m : ℝ)) * ξ ⟨i.1, hi⟩
      else
        Real.sqrt (((m : ℝ) - 1) / (m : ℝ)) * η ⟨i.1 - 2, fin_sub2_lt i hi⟩ := rfl

attribute [irreducible] cliffordProdVec

/-- Positive Riemannian metric Jacobian scale `(1 / √m) * (√((m - 1) / m))^{m - 1}` of
`Σ_{1, m-1} = S^1(1 / √m) × S^{m-1}(√((m - 1) / m))`. -/
noncomputable def cliffordJacobianScale (m : ℕ) : ℝ :=
  (1 / Real.sqrt (m : ℝ)) * (Real.sqrt (((m : ℝ) - 1) / (m : ℝ))) ^ (m - 1)

lemma cliffordJacobianScale_pos {m : ℕ} (hm : 2 ≤ m) :
    0 < cliffordJacobianScale m := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  unfold cliffordJacobianScale
  exact mul_pos (div_pos zero_lt_one (Real.sqrt_pos.mpr hm_pos))
    (pow_pos (Real.sqrt_pos.mpr (div_pos hm1_pos hm_pos)) _)

/-- True Riemannian surface-integral functional `dVol_{Σ_{1, m-1}} = J_m (I_1 ⊗ I_{m-1})` on
`(cliffordMinimalHypersurface m hm).carrier` (`∀ m ≥ 2`). -/
noncomputable def cliffordRiemannianIntegral (m : ℕ) (hm : 2 ≤ m) :
    SurfaceIntegralFunctional (cliffordMinimalHypersurface m hm).carrier :=
  scaledProductSurfaceIntegral
    (cliffordJacobianScale m) (le_of_lt (cliffordJacobianScale_pos hm))
    sphereCircleIntegral (sphereRiemannianIntegral (m - 2))
    (cliffordProdEmbed m hm) (continuous_cliffordProdEmbed m hm)

lemma cliffordRiemannianIntegral_eval {m : ℕ} (hm : 2 ≤ m)
    (g : (cliffordMinimalHypersurface m hm).carrier → ℝ) (hg : Continuous g) :
    (cliffordRiemannianIntegral m hm).eval g hg =
      cliffordJacobianScale m *
        sphereCircleIntegral.eval
          (fun ξ : UnitSphere 1 =>
            (sphereRiemannianIntegral (m - 2)).eval
              (fun η => g (cliffordProdEmbed m hm ξ η))
              ((show Continuous (fun q : UnitSphere 1 × UnitSphere (m - 2 + 1) =>
                  g (cliffordProdEmbed m hm q.1 q.2)) from
                hg.comp (continuous_cliffordProdEmbed m hm)).comp
                (continuous_const.prodMk continuous_id)))
          ((sphereRiemannianIntegral (m - 2)).continuous_param
            (show Continuous (fun q : UnitSphere 1 × UnitSphere (m - 2 + 1) =>
                g (cliffordProdEmbed m hm q.1 q.2)) from
              hg.comp (continuous_cliffordProdEmbed m hm))) := rfl

lemma cliffordRiemannianIntegral_eq_of_prod {m : ℕ} (hm : 2 ≤ m)
    {g : (cliffordMinimalHypersurface m hm).carrier → ℝ} (hg : Continuous g)
    {F : UnitSphere 1 × UnitSphere (m - 2 + 1) → ℝ} (hF : Continuous F)
    (hEq : ∀ (ξ : UnitSphere 1) (η : UnitSphere (m - 2 + 1)),
      g (cliffordProdEmbed m hm ξ η) = F (ξ, η)) :
    (cliffordRiemannianIntegral m hm).eval g hg =
      cliffordJacobianScale m *
        sphereCircleIntegral.eval
          (fun ξ : UnitSphere 1 =>
            (sphereRiemannianIntegral (m - 2)).eval (fun η => F (ξ, η))
              (show Continuous (fun η => F (ξ, η)) from
                hF.comp (continuous_const.prodMk continuous_id)))
          ((sphereRiemannianIntegral (m - 2)).continuous_param hF) := by
  have hev := cliffordRiemannianIntegral_eval hm g hg
  refine Eq.trans hev ?_
  congr 1
  refine sphereCircleIntegral.eval_congr _ _ (fun ξ => ?_)
  exact (sphereRiemannianIntegral (m - 2)).eval_congr _ _ (fun η => hEq ξ η)

lemma cliffordRiemannianIntegral_pos_of_pos_at {m : ℕ} (hm : 2 ≤ m)
    {g : (cliffordMinimalHypersurface m hm).carrier → ℝ} (hg : Continuous g)
    (hnn : ∀ p : (cliffordMinimalHypersurface m hm).carrier, 0 ≤ g p)
    (hex : ∃ p₀ : (cliffordMinimalHypersurface m hm).carrier, 0 < g p₀) :
    0 < (cliffordRiemannianIntegral m hm).eval g hg := by
  obtain ⟨p₀, hp₀⟩ := hex
  obtain ⟨ξ₀, η₀, hEq⟩ := exists_cliffordProdEmbed_eq hm p₀
  have hFc : Continuous (fun q : UnitSphere 1 × UnitSphere (m - 2 + 1) =>
      g (cliffordProdEmbed m hm q.1 q.2)) :=
    hg.comp (continuous_cliffordProdEmbed m hm)
  rw [cliffordRiemannianIntegral_eval]
  refine mul_pos (cliffordJacobianScale_pos hm) ?_
  refine sphereRiemannianIntegral_pos_of_pos_at 0
    ((sphereRiemannianIntegral (m - 2)).continuous_param hFc)
    (fun ξ => (sphereRiemannianIntegral (m - 2)).nonneg_of_pointwise _ _
      (fun η => hnn (cliffordProdEmbed m hm ξ η)))
    ⟨ξ₀, ?_⟩
  refine sphereRiemannianIntegral_pos_of_pos_at (m - 2) _
    (fun η => hnn (cliffordProdEmbed m hm ξ₀ η))
    ⟨η₀, by rwa [hEq]⟩

lemma cliffordRiemannianIntegral_vol_pos {m : ℕ} (hm : 2 ≤ m) :
    0 < (cliffordRiemannianIntegral m hm).eval (fun _ => (1 : ℝ)) (cont_const 1) :=
  cliffordRiemannianIntegral_pos_of_pos_at hm (cont_const 1)
    (fun _ => zero_le_one)
    ⟨⟨cliffordBasepoint m, cliffordBasepoint_mem hm⟩, zero_lt_one⟩

lemma cliffordRiemannianIntegral_faithful {m : ℕ} (hm : 2 ≤ m)
    (g : (cliffordMinimalHypersurface m hm).carrier → ℝ) (hg : Continuous g)
    (hnn : ∀ p : (cliffordMinimalHypersurface m hm).carrier, 0 ≤ g p)
    (hzero : (cliffordRiemannianIntegral m hm).eval g hg = 0) :
    ∀ p : (cliffordMinimalHypersurface m hm).carrier, g p = 0 := by
  intro p
  rcases eq_or_lt_of_le (hnn p) with heq | hpos
  · exact heq.symm
  · exfalso
    have := cliffordRiemannianIntegral_pos_of_pos_at hm hg hnn ⟨p, hpos⟩
    linarith

lemma clifford_carrier_mem_regularOpenSet {m : ℕ} (hm : 2 ≤ m)
    (p : (cliffordMinimalHypersurface m hm).carrier) :
    p.1 ∈ regularOpenSet (cliffordDefiningFunction m) := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  unfold regularOpenSet
  change 0 < vecNormSq (sphereGradientVec (cliffordDefiningFunction m) p.1)
  rw [clifford_sphereGradient_normSq m p.2.1 p.2.2]
  linarith

/-- Unit spherical normal `ν(x)` on `Σ_{1, m-1}` at `x = cliffordProdEmbed m hm ξ η`:
`ν = (√((m - 1) / m) • ξ, -(1 / √m) • η)`. -/
lemma clifford_sphereUnitNormal_on_prod {m : ℕ} (hm : 2 ≤ m)
    (ξ : UnitSphere 1) (η : UnitSphere (m - 2 + 1)) :
    (∀ p : Fin 2,
      sphereUnitNormalVec (cliffordDefiningFunction m) (cliffordProdEmbed m hm ξ η).1
        ⟨p.1, fin_lt2_lt_add2 p.2⟩ =
      Real.sqrt (((m : ℝ) - 1) / (m : ℝ)) * ξ.1 p) ∧
    (∀ a : Fin (m - 2 + 2),
      sphereUnitNormalVec (cliffordDefiningFunction m) (cliffordProdEmbed m hm ξ η).1
        ⟨a.1 + 2, fin_add2_lt hm a⟩ =
      -(1 / Real.sqrt (m : ℝ)) * η.1 a) := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hx_mem := (cliffordProdEmbed m hm ξ η).2
  have hw_sq := clifford_sphereGradient_normSq m hx_mem.1 hx_mem.2
  have hwn :
      Real.sqrt (vecNormSq (sphereGradientVec (cliffordDefiningFunction m) (cliffordProdEmbed m hm ξ η).1)) =
        2 * Real.sqrt ((m : ℝ) - 1) := by
    rw [hw_sq]
    have h4 : (4 * ((m : ℝ) - 1)) = (2 : ℝ) ^ 2 * ((m : ℝ) - 1) := by ring
    rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hs1_ne : Real.sqrt ((m : ℝ) - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hm1_pos)
  have hsm_ne : Real.sqrt (m : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hm_pos)
  have hs1_sq : (Real.sqrt ((m : ℝ) - 1)) ^ 2 = (m : ℝ) - 1 := Real.sq_sqrt (le_of_lt hm1_pos)
  have hsqrt_div :
      Real.sqrt (((m : ℝ) - 1) / (m : ℝ)) = Real.sqrt ((m : ℝ) - 1) / Real.sqrt (m : ℝ) :=
    Real.sqrt_div (le_of_lt hm1_pos) (m : ℝ)
  constructor
  · intro p
    unfold sphereUnitNormalVec
    rw [clifford_sphereGradientVec_eq m hx_mem.2, hwn]
    have hxp : (cliffordProdEmbed m hm ξ η).1 ⟨p.1, fin_lt2_lt_add2 p.2⟩ =
        (1 / Real.sqrt (m : ℝ)) * ξ.1 p :=
      cliffordProdVec_fst m hm ξ.1 η.1 p
    have hwp : cliffordWeight m ⟨p.1, fin_lt2_lt_add2 p.2⟩ = (m : ℝ) - 1 := by
      unfold cliffordWeight; simp [p.2]
    rw [hxp, hwp, hsqrt_div]
    field_simp [hs1_ne, hsm_ne]
    rw [hs1_sq]; ring
  · intro a
    unfold sphereUnitNormalVec
    rw [clifford_sphereGradientVec_eq m hx_mem.2, hwn]
    have hxa : (cliffordProdEmbed m hm ξ η).1 ⟨a.1 + 2, fin_add2_lt hm a⟩ =
        Real.sqrt (((m : ℝ) - 1) / (m : ℝ)) * η.1 a :=
      cliffordProdVec_snd m hm ξ.1 η.1 a
    have hwa : cliffordWeight m ⟨a.1 + 2, fin_add2_lt hm a⟩ = -1 := by
      unfold cliffordWeight
      have hna : ¬ ((⟨a.1 + 2, fin_add2_lt hm a⟩ : Fin (m + 2)).1 < 2) := by dsimp; omega
      simp [hna]
    rw [hxa, hwa, hsqrt_div]
    field_simp [hs1_ne, hsm_ne]

/-- **Exact Block-Diagonal Tangential Projector Identity on `Σ_{1, m-1}`**:
`P_{Σ_{1, m-1}}(cliffordProdEmbed m hm ξ η) = sphereProj ξ.1 ⊕ sphereProj η.1`. -/
theorem clifford_tangentialProjector_block_diag {m : ℕ} (hm : 2 ≤ m)
    (ξ : UnitSphere 1) (η : UnitSphere (m - 2 + 1)) :
    let x := (cliffordProdEmbed m hm ξ η).1
    (∀ p q : Fin 2,
      tangentialProjectorEntry (cliffordDefiningFunction m) x ⟨p.1, fin_lt2_lt_add2 p.2⟩ ⟨q.1, fin_lt2_lt_add2 q.2⟩ =
        sphereProj ξ.1 p q) ∧
    (∀ a b : Fin (m - 2 + 2),
      tangentialProjectorEntry (cliffordDefiningFunction m) x ⟨a.1 + 2, fin_add2_lt hm a⟩ ⟨b.1 + 2, fin_add2_lt hm b⟩ =
        sphereProj η.1 a b) ∧
    (∀ (p : Fin 2) (b : Fin (m - 2 + 2)),
      tangentialProjectorEntry (cliffordDefiningFunction m) x ⟨p.1, fin_lt2_lt_add2 p.2⟩ ⟨b.1 + 2, fin_add2_lt hm b⟩ = 0) ∧
    (∀ (a : Fin (m - 2 + 2)) (q : Fin 2),
      tangentialProjectorEntry (cliffordDefiningFunction m) x ⟨a.1 + 2, fin_add2_lt hm a⟩ ⟨q.1, fin_lt2_lt_add2 q.2⟩ = 0) := by
  intro x
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_nn : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  have hr1_sq : (1 / Real.sqrt (m : ℝ)) ^ 2 = 1 / (m : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hm_pos)]
  have hr2_sq : (Real.sqrt (((m : ℝ) - 1) / (m : ℝ))) ^ 2 = ((m : ℝ) - 1) / (m : ℝ) :=
    Real.sq_sqrt (div_nonneg hm1_nn (le_of_lt hm_pos))
  have hr_sum :
      (1 / Real.sqrt (m : ℝ)) ^ 2 + (Real.sqrt (((m : ℝ) - 1) / (m : ℝ))) ^ 2 = 1 := by
    rw [hr1_sq, hr2_sq]; field_simp [ne_of_gt hm_pos]; ring
  obtain ⟨hν1, hν2⟩ := clifford_sphereUnitNormal_on_prod hm ξ η
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q
    unfold tangentialProjectorEntry sphereProj
    have hpeq : ((⟨p.1, fin_lt2_lt_add2 p.2⟩ : Fin (m + 2)) = ⟨q.1, fin_lt2_lt_add2 q.2⟩) ↔ (p = q) := by
      constructor
      · intro h; exact Fin.ext (congrArg (fun z : Fin (m + 2) => z.1) h)
      · intro h; subst h; rfl
    have hxp : x ⟨p.1, fin_lt2_lt_add2 p.2⟩ = (1 / Real.sqrt (m : ℝ)) * ξ.1 p :=
      cliffordProdVec_fst m hm ξ.1 η.1 p
    have hxq : x ⟨q.1, fin_lt2_lt_add2 q.2⟩ = (1 / Real.sqrt (m : ℝ)) * ξ.1 q :=
      cliffordProdVec_fst m hm ξ.1 η.1 q
    simp only [hpeq]
    rw [hxp, hxq, hν1 p, hν1 q]
    linear_combination -(ξ.1 p * ξ.1 q) * hr_sum
  · intro a b
    unfold tangentialProjectorEntry sphereProj
    have haeq : ((⟨a.1 + 2, fin_add2_lt hm a⟩ : Fin (m + 2)) = ⟨b.1 + 2, fin_add2_lt hm b⟩) ↔ (a = b) := by
      constructor
      · intro h
        have hv : a.1 + 2 = b.1 + 2 := congrArg (fun z : Fin (m + 2) => z.1) h
        exact Fin.ext (by omega)
      · intro h; subst h; rfl
    have hxa : x ⟨a.1 + 2, fin_add2_lt hm a⟩ = Real.sqrt (((m : ℝ) - 1) / (m : ℝ)) * η.1 a :=
      cliffordProdVec_snd m hm ξ.1 η.1 a
    have hxb : x ⟨b.1 + 2, fin_add2_lt hm b⟩ = Real.sqrt (((m : ℝ) - 1) / (m : ℝ)) * η.1 b :=
      cliffordProdVec_snd m hm ξ.1 η.1 b
    simp only [haeq]
    rw [hxa, hxb, hν2 a, hν2 b]
    linear_combination -(η.1 a * η.1 b) * hr_sum
  · intro p b
    unfold tangentialProjectorEntry
    have hne : (⟨p.1, fin_lt2_lt_add2 p.2⟩ : Fin (m + 2)) ≠ ⟨b.1 + 2, fin_add2_lt hm b⟩ := by
      intro h
      have hv : p.1 = b.1 + 2 := congrArg (fun z : Fin (m + 2) => z.1) h
      have := p.2; omega
    have hxp : x ⟨p.1, fin_lt2_lt_add2 p.2⟩ = (1 / Real.sqrt (m : ℝ)) * ξ.1 p :=
      cliffordProdVec_fst m hm ξ.1 η.1 p
    have hxb : x ⟨b.1 + 2, fin_add2_lt hm b⟩ = Real.sqrt (((m : ℝ) - 1) / (m : ℝ)) * η.1 b :=
      cliffordProdVec_snd m hm ξ.1 η.1 b
    simp only [hne, ↓reduceIte]
    rw [hxp, hxb, hν1 p, hν2 b]; ring
  · intro a q
    unfold tangentialProjectorEntry
    have hne : (⟨a.1 + 2, fin_add2_lt hm a⟩ : Fin (m + 2)) ≠ ⟨q.1, fin_lt2_lt_add2 q.2⟩ := by
      intro h
      have hv : a.1 + 2 = q.1 := congrArg (fun z : Fin (m + 2) => z.1) h
      have := q.2; omega
    have hxa : x ⟨a.1 + 2, fin_add2_lt hm a⟩ = Real.sqrt (((m : ℝ) - 1) / (m : ℝ)) * η.1 a :=
      cliffordProdVec_snd m hm ξ.1 η.1 a
    have hxq : x ⟨q.1, fin_lt2_lt_add2 q.2⟩ = (1 / Real.sqrt (m : ℝ)) * ξ.1 q :=
      cliffordProdVec_fst m hm ξ.1 η.1 q
    simp only [hne, ↓reduceIte]
    rw [hxa, hxq, hν2 a, hν1 q]; ring

lemma sphereProj_symm {k : ℕ} (y : Fin k → ℝ) (i j : Fin k) :
    sphereProj y i j = sphereProj y j i := by
  unfold sphereProj
  by_cases h : i = j
  · subst h; ring
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']; ring

lemma clifford_tangentialDivExpr_decomp {m : ℕ} (hm : 2 ≤ m)
    (DW : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ)
    (ξ : UnitSphere 1) (η : UnitSphere (m - 2 + 1)) :
    let x := (cliffordProdEmbed m hm ξ η).1
    tangentialDivExpr (cliffordDefiningFunction m) DW x =
      (∑ p : Fin 2, ∑ q : Fin 2, DW x ⟨p.1, fin_lt2_lt_add2 p.2⟩ ⟨q.1, fin_lt2_lt_add2 q.2⟩ * sphereProj ξ.1 q p) +
        (∑ a : Fin (m - 2 + 2), ∑ b : Fin (m - 2 + 2),
          DW x ⟨a.1 + 2, fin_add2_lt hm a⟩ ⟨b.1 + 2, fin_add2_lt hm b⟩ * sphereProj η.1 b a) := by
  intro x
  obtain ⟨hP11, hP22, hP12, hP21⟩ := clifford_tangentialProjector_block_diag hm ξ η
  unfold tangentialDivExpr
  rw [sum_fin_clifford_split hm]
  congr 1
  · refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [sum_fin_clifford_split hm]
    have hzero :
        (∑ b : Fin (m - 2 + 2),
          tangentialProjectorEntry (cliffordDefiningFunction m) x ⟨p.1, fin_lt2_lt_add2 p.2⟩ ⟨b.1 + 2, fin_add2_lt hm b⟩ *
            DW x ⟨p.1, fin_lt2_lt_add2 p.2⟩ ⟨b.1 + 2, fin_add2_lt hm b⟩) = 0 :=
      Finset.sum_eq_zero (fun b _ => by rw [hP12 p b, zero_mul])
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [hP11 p q, sphereProj_symm ξ.1 p q]; ring
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [sum_fin_clifford_split hm]
    have hzero :
        (∑ q : Fin 2,
          tangentialProjectorEntry (cliffordDefiningFunction m) x ⟨a.1 + 2, fin_add2_lt hm a⟩ ⟨q.1, fin_lt2_lt_add2 q.2⟩ *
            DW x ⟨a.1 + 2, fin_add2_lt hm a⟩ ⟨q.1, fin_lt2_lt_add2 q.2⟩) = 0 :=
      Finset.sum_eq_zero (fun q _ => by rw [hP21 a q, zero_mul])
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [hP22 a b, sphereProj_symm η.1 a b]; ring

lemma clifford_tangentialGradNormSq_decomp {m : ℕ} (hm : 2 ≤ m)
    (v : Fin (m + 2) → ℝ)
    (ξ : UnitSphere 1) (η : UnitSphere (m - 2 + 1)) :
    let x := (cliffordProdEmbed m hm ξ η).1
    vecNormSq (fun i => ∑ j : Fin (m + 2),
      tangentialProjectorEntry (cliffordDefiningFunction m) x i j * v j) =
      vecNormSq (fun p : Fin 2 => ∑ q : Fin 2, sphereProj ξ.1 p q * v ⟨q.1, fin_lt2_lt_add2 q.2⟩) +
        vecNormSq (fun a : Fin (m - 2 + 2) =>
          ∑ b : Fin (m - 2 + 2), sphereProj η.1 a b * v ⟨b.1 + 2, fin_add2_lt hm b⟩) := by
  intro x
  obtain ⟨hP11, hP22, hP12, hP21⟩ := clifford_tangentialProjector_block_diag hm ξ η
  unfold vecNormSq
  rw [sum_fin_clifford_split hm]
  congr 1
  · refine Finset.sum_congr rfl (fun p _ => ?_)
    dsimp only
    congr 1
    rw [sum_fin_clifford_split hm]
    have hzero :
        (∑ b : Fin (m - 2 + 2),
          tangentialProjectorEntry (cliffordDefiningFunction m) x ⟨p.1, fin_lt2_lt_add2 p.2⟩ ⟨b.1 + 2, fin_add2_lt hm b⟩ *
            v ⟨b.1 + 2, fin_add2_lt hm b⟩) = 0 :=
      Finset.sum_eq_zero (fun b _ => by rw [hP12 p b, zero_mul])
    rw [hzero, add_zero]
    exact Finset.sum_congr rfl (fun q _ => by rw [hP11 p q])
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    dsimp only
    congr 1
    rw [sum_fin_clifford_split hm]
    have hzero :
        (∑ q : Fin 2,
          tangentialProjectorEntry (cliffordDefiningFunction m) x ⟨a.1 + 2, fin_add2_lt hm a⟩ ⟨q.1, fin_lt2_lt_add2 q.2⟩ *
            v ⟨q.1, fin_lt2_lt_add2 q.2⟩) = 0 :=
      Finset.sum_eq_zero (fun q _ => by rw [hP21 a q, zero_mul])
    rw [hzero, zero_add]
    exact Finset.sum_congr rfl (fun b _ => by rw [hP22 a b])

lemma clifford_tangent_field_factors {m : ℕ} (hm : 2 ≤ m)
    {W : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ}
    (ξ : UnitSphere 1) (η : UnitSphere (m - 2 + 1))
    (hTan : ∀ i : Fin (m + 2),
      (∑ j : Fin (m + 2),
        tangentialProjectorEntry (cliffordDefiningFunction m)
          (cliffordProdEmbed m hm ξ η).1 i j *
          W (cliffordProdEmbed m hm ξ η).1 j) =
      W (cliffordProdEmbed m hm ξ η).1 i) :
    let x := (cliffordProdEmbed m hm ξ η).1
    (∑ p : Fin 2, W x ⟨p.1, fin_lt2_lt_add2 p.2⟩ * ξ.1 p) = 0 ∧
    (∑ a : Fin (m - 2 + 2), W x ⟨a.1 + 2, fin_add2_lt hm a⟩ * η.1 a) = 0 := by
  intro x
  obtain ⟨hP11, hP22, hP12, hP21⟩ := clifford_tangentialProjector_block_diag hm ξ η
  constructor
  · have hp_eq : ∀ p : Fin 2,
        (∑ q : Fin 2, sphereProj ξ.1 p q * W x ⟨q.1, fin_lt2_lt_add2 q.2⟩) = W x ⟨p.1, fin_lt2_lt_add2 p.2⟩ := by
      intro p
      have h := hTan ⟨p.1, fin_lt2_lt_add2 p.2⟩
      rw [sum_fin_clifford_split hm] at h
      have hz : (∑ b : Fin (m - 2 + 2),
          tangentialProjectorEntry (cliffordDefiningFunction m) x ⟨p.1, fin_lt2_lt_add2 p.2⟩ ⟨b.1 + 2, fin_add2_lt hm b⟩ *
            W x ⟨b.1 + 2, fin_add2_lt hm b⟩) = 0 :=
        Finset.sum_eq_zero (fun b _ => by rw [hP12 p b, zero_mul])
      rw [hz, add_zero] at h
      rw [← h]
      exact Finset.sum_congr rfl (fun q _ => by rw [hP11 p q])
    calc
      (∑ p : Fin 2, W x ⟨p.1, fin_lt2_lt_add2 p.2⟩ * ξ.1 p)
        = ∑ p : Fin 2, (∑ q : Fin 2, sphereProj ξ.1 p q * W x ⟨q.1, fin_lt2_lt_add2 q.2⟩) * ξ.1 p :=
            Finset.sum_congr rfl (fun p _ => by rw [hp_eq p])
      _ = ∑ q : Fin 2, W x ⟨q.1, fin_lt2_lt_add2 q.2⟩ * (∑ p : Fin 2, sphereProj ξ.1 p q * ξ.1 p) := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun q _ => ?_)
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun p _ => by ring)
      _ = 0 := by
            refine Finset.sum_eq_zero (fun q _ => ?_)
            have horth : (∑ p : Fin 2, sphereProj ξ.1 p q * ξ.1 p) = 0 := by
              unfold sphereProj
              simp_rw [sub_mul, Finset.sum_sub_distrib]
              have h1 : (∑ p : Fin 2, (if p = q then (1 : ℝ) else 0) * ξ.1 p) = ξ.1 q := by
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q)]
                have hoff : ∑ p ∈ Finset.univ.erase q, (if p = q then (1 : ℝ) else 0) * ξ.1 p = 0 :=
                  Finset.sum_eq_zero (fun p hp => by simp [Finset.ne_of_mem_erase hp])
                rw [hoff, add_zero]; simp
              have h2 : (∑ p : Fin 2, (ξ.1 p * ξ.1 q) * ξ.1 p) = ξ.1 q := by
                have : ∀ p : Fin 2, (ξ.1 p * ξ.1 q) * ξ.1 p = ξ.1 q * (ξ.1 p) ^ 2 := fun _ => by ring
                simp_rw [this, ← Finset.mul_sum]
                change ξ.1 q * vecNormSq ξ.1 = ξ.1 q
                rw [ξ.2, mul_one]
              rw [h1, h2, sub_self]
            rw [horth, mul_zero]
  · have ha_eq : ∀ a : Fin (m - 2 + 2),
        (∑ b : Fin (m - 2 + 2), sphereProj η.1 a b * W x ⟨b.1 + 2, fin_add2_lt hm b⟩) =
          W x ⟨a.1 + 2, fin_add2_lt hm a⟩ := by
      intro a
      have h := hTan ⟨a.1 + 2, fin_add2_lt hm a⟩
      rw [sum_fin_clifford_split hm] at h
      have hz : (∑ q : Fin 2,
          tangentialProjectorEntry (cliffordDefiningFunction m) x ⟨a.1 + 2, fin_add2_lt hm a⟩ ⟨q.1, fin_lt2_lt_add2 q.2⟩ *
            W x ⟨q.1, fin_lt2_lt_add2 q.2⟩) = 0 :=
        Finset.sum_eq_zero (fun q _ => by rw [hP21 a q, zero_mul])
      rw [hz, zero_add] at h
      rw [← h]
      exact Finset.sum_congr rfl (fun b _ => by rw [hP22 a b])
    calc
      (∑ a : Fin (m - 2 + 2), W x ⟨a.1 + 2, fin_add2_lt hm a⟩ * η.1 a)
        = ∑ a : Fin (m - 2 + 2),
            (∑ b : Fin (m - 2 + 2), sphereProj η.1 a b * W x ⟨b.1 + 2, fin_add2_lt hm b⟩) * η.1 a :=
            Finset.sum_congr rfl (fun a _ => by rw [ha_eq a])
      _ = ∑ b : Fin (m - 2 + 2),
            W x ⟨b.1 + 2, fin_add2_lt hm b⟩ * (∑ a : Fin (m - 2 + 2), sphereProj η.1 a b * η.1 a) := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun b _ => ?_)
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun a _ => by ring)
      _ = 0 := by
            refine Finset.sum_eq_zero (fun b _ => ?_)
            have horth : (∑ a : Fin (m - 2 + 2), sphereProj η.1 a b * η.1 a) = 0 := by
              unfold sphereProj
              simp_rw [sub_mul, Finset.sum_sub_distrib]
              have h1 : (∑ a : Fin (m - 2 + 2), (if a = b then (1 : ℝ) else 0) * η.1 a) = η.1 b := by
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
                have hoff : ∑ a ∈ Finset.univ.erase b, (if a = b then (1 : ℝ) else 0) * η.1 a = 0 :=
                  Finset.sum_eq_zero (fun a ha => by simp [Finset.ne_of_mem_erase ha])
                rw [hoff, add_zero]; simp
              have h2 : (∑ a : Fin (m - 2 + 2), (η.1 a * η.1 b) * η.1 a) = η.1 b := by
                have : ∀ a : Fin (m - 2 + 2), (η.1 a * η.1 b) * η.1 a = η.1 b * (η.1 a) ^ 2 :=
                  fun _ => by ring
                simp_rw [this, ← Finset.mul_sum]
                change η.1 b * vecNormSq η.1 = η.1 b
                rw [η.2, mul_one]
              rw [h1, h2, sub_self]
            rw [horth, mul_zero]

/-- First-factor (`S^1`) divergence block on `Σ_{1, m-1}`. -/
private noncomputable def cliffordDivBlock1 (m : ℕ) (hm : 2 ≤ m)
    (DW : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ)
    (q : UnitSphere 1 × UnitSphere (m - 2 + 1)) : ℝ :=
  ∑ p : Fin 2, ∑ s : Fin 2,
    DW (cliffordProdEmbed m hm q.1 q.2).1 ⟨p.1, fin_lt2_lt_add2 p.2⟩ ⟨s.1, fin_lt2_lt_add2 s.2⟩ *
      sphereProj q.1.1 s p

/-- Second-factor (`S^{m-1}`) divergence block on `Σ_{1, m-1}`. -/
private noncomputable def cliffordDivBlock2 (m : ℕ) (hm : 2 ≤ m)
    (DW : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ)
    (q : UnitSphere 1 × UnitSphere (m - 2 + 1)) : ℝ :=
  ∑ a : Fin (m - 2 + 2), ∑ b : Fin (m - 2 + 2),
    DW (cliffordProdEmbed m hm q.1 q.2).1 ⟨a.1 + 2, fin_add2_lt hm a⟩ ⟨b.1 + 2, fin_add2_lt hm b⟩ *
      sphereProj q.2.1 b a

private lemma continuous_cliffordDivBlock1 {m : ℕ} (hm : 2 ≤ m)
    {W : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ}
    {DW : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ}
    (hDW : ∀ i : Fin (m + 2),
      HasContPartialsOn (regularOpenSet (cliffordDefiningFunction m))
        (fun y => W y i) (fun y j => DW y i j)) :
    Continuous (cliffordDivBlock1 m hm DW) := by
  have hDW_prod : ∀ i j : Fin (m + 2),
      Continuous (fun q : UnitSphere 1 × UnitSphere (m - 2 + 1) =>
        DW (cliffordProdEmbed m hm q.1 q.2).1 i j) :=
    fun i j => ((hDW i).grad_contOn j).comp_continuous
      (continuous_subtype_val.comp (continuous_cliffordProdEmbed m hm))
      (fun q => clifford_carrier_mem_regularOpenSet hm (cliffordProdEmbed m hm q.1 q.2))
  unfold cliffordDivBlock1
  exact continuous_finsetSum Finset.univ (fun p _ =>
    continuous_finsetSum Finset.univ (fun s _ =>
      pcont_mul (hDW_prod ⟨p.1, fin_lt2_lt_add2 p.2⟩ ⟨s.1, fin_lt2_lt_add2 s.2⟩)
        (show Continuous (fun q : UnitSphere 1 × UnitSphere (m - 2 + 1) => sphereProj q.1.1 s p) from
          (continuous_sphereProj_entry 1 s p).comp continuous_fst)))

private lemma continuous_cliffordDivBlock2 {m : ℕ} (hm : 2 ≤ m)
    {W : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ}
    {DW : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ}
    (hDW : ∀ i : Fin (m + 2),
      HasContPartialsOn (regularOpenSet (cliffordDefiningFunction m))
        (fun y => W y i) (fun y j => DW y i j)) :
    Continuous (cliffordDivBlock2 m hm DW) := by
  have hDW_prod : ∀ i j : Fin (m + 2),
      Continuous (fun q : UnitSphere 1 × UnitSphere (m - 2 + 1) =>
        DW (cliffordProdEmbed m hm q.1 q.2).1 i j) :=
    fun i j => ((hDW i).grad_contOn j).comp_continuous
      (continuous_subtype_val.comp (continuous_cliffordProdEmbed m hm))
      (fun q => clifford_carrier_mem_regularOpenSet hm (cliffordProdEmbed m hm q.1 q.2))
  unfold cliffordDivBlock2
  exact continuous_finsetSum Finset.univ (fun a _ =>
    continuous_finsetSum Finset.univ (fun b _ =>
      pcont_mul (hDW_prod ⟨a.1 + 2, fin_add2_lt hm a⟩ ⟨b.1 + 2, fin_add2_lt hm b⟩)
        (show Continuous (fun q : UnitSphere 1 × UnitSphere (m - 2 + 1) => sphereProj q.2.1 b a) from
          (continuous_sphereProj_entry (m - 2 + 1) b a).comp continuous_snd)))

/-- Slice `S^1` Stokes vanishing `∫_{S^1} D₁(·, η) = 0` for every fixed `η ∈ S^{m-1}`. -/
private lemma clifford_stokes_block1_zero {m : ℕ} (hm : 2 ≤ m)
    (W : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ)
    (DW : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ)
    (hDW : ∀ i : Fin (m + 2),
      HasContPartialsOn (regularOpenSet (cliffordDefiningFunction m))
        (fun y => W y i) (fun y j => DW y i j))
    (hTan : ∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → (cliffordDefiningFunction m).val x = 0 →
      ∀ i : Fin (m + 2),
        (∑ j : Fin (m + 2),
          tangentialProjectorEntry (cliffordDefiningFunction m) x i j * W x j) = W x i)
    (η : UnitSphere (m - 2 + 1)) :
    sphereCircleIntegral.eval (fun ξ => cliffordDivBlock1 m hm DW (ξ, η))
      ((continuous_cliffordDivBlock1 hm hDW).comp (continuous_id.prodMk continuous_const)) = 0 := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  let U := regularOpenSet (cliffordDefiningFunction m)
  have hU : IsOpen U := isOpen_regularOpenSet (cliffordDefiningFunction m)
  have hW_cont : ∀ i : Fin (m + 2), ContinuousOn (fun y => W y i) U :=
    fun i => (hDW i).continuousOn hU
  let r₁ : ℝ := 1 / Real.sqrt (m : ℝ)
  let r₂ : ℝ := Real.sqrt (((m : ℝ) - 1) / (m : ℝ))
  have hr₁_ne : r₁ ≠ 0 := ne_of_gt (by dsimp [r₁]; positivity)
  let c₁ : Fin (m + 2) → ℝ := fun k =>
    if hk : k.1 < 2 then 0 else r₂ * η.1 ⟨k.1 - 2, fin_sub2_lt k hk⟩
  let M₁ : Fin (m + 2) → Fin 2 → ℝ := fun k q =>
    if _ : k.1 < 2 then (if k.1 = q.1 then r₁ else 0) else 0
  let A₁ : (Fin 2 → ℝ) → Fin (m + 2) → ℝ := fun z k =>
    c₁ k + ∑ q : Fin 2, M₁ k q * z q
  have hA₁_cont : Continuous A₁ :=
    continuous_pi (fun _ => continuous_const.add
      (continuous_finsetSum Finset.univ (fun q _ => continuous_const.mul (continuous_apply q))))
  have hA₁_eq : ∀ z : Fin 2 → ℝ, A₁ z = cliffordProdVec m hm z η.1 := by
    intro z; funext k
    dsimp [A₁, c₁, M₁]
    rw [cliffordProdVec_eq_dite]
    by_cases hk : k.1 < 2
    · simp only [hk, ↓reduceDIte, ↓reduceIte, zero_add]
      let qk : Fin 2 := ⟨k.1, hk⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ qk)]
      have hoff : ∑ q ∈ Finset.univ.erase qk, (if k.1 = q.1 then r₁ else 0) * z q = 0 :=
        Finset.sum_eq_zero (fun q hq => by
          have hne : k.1 ≠ q.1 := fun h => (Finset.ne_of_mem_erase hq) (Fin.ext h.symm)
          simp [hne])
      rw [hoff, add_zero]; dsimp [qk, r₁]; simp
    · simp only [hk, ↓reduceDIte, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]; rfl
  let U₁ : Set (Fin 2 → ℝ) := A₁ ⁻¹' U
  have hU₁_open : IsOpen U₁ := hU.preimage hA₁_cont
  have hU₁_sub : ∀ ξ : UnitSphere 1, ξ.1 ∈ U₁ := by
    intro ξ; show A₁ ξ.1 ∈ U; rw [hA₁_eq ξ.1]
    exact clifford_carrier_mem_regularOpenSet hm (cliffordProdEmbed m hm ξ η)
  let V₁ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun z p => W (A₁ z) ⟨p.1, fin_lt2_lt_add2 p.2⟩
  let DV₁ : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ := fun z p q =>
    ∑ k : Fin (m + 2), DW (A₁ z) ⟨p.1, fin_lt2_lt_add2 p.2⟩ k * M₁ k q
  have hDV₁ : ∀ p : Fin 2, HasContPartialsOn U₁ (fun z => V₁ z p) (fun z q => DV₁ z p q) :=
    fun p => (hDW ⟨p.1, fin_lt2_lt_add2 p.2⟩).comp_affine c₁ M₁ (fun _ hz => hz)
  have hV₁_c : ∀ p : Fin 2, ContinuousOn (fun z => V₁ z p) U₁ :=
    fun p => (hW_cont ⟨p.1, fin_lt2_lt_add2 p.2⟩).comp hA₁_cont.continuousOn (fun _ hz => hz)
  have hV₁_tan : ∀ ξ : UnitSphere 1, (∑ p : Fin 2, V₁ ξ.1 p * ξ.1 p) = 0 := by
    intro ξ
    have ht := (clifford_tangent_field_factors hm ξ η
      (hTan _ (cliffordProdEmbed m hm ξ η).2.1 (cliffordProdEmbed m hm ξ η).2.2)).1
    dsimp [V₁]; simp_rw [hA₁_eq ξ.1]; exact ht
  have hst := sphereRiemannianIntegral_stokes 0 hU₁_open hU₁_sub hV₁_c hDV₁ hV₁_tan
  have hdiv_eq : ∀ ξ : UnitSphere 1, sphereDiv DV₁ ξ.1 = r₁ * cliffordDivBlock1 m hm DW (ξ, η) := by
    intro ξ
    unfold sphereDiv cliffordDivBlock1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    have hDV_pt :
        DV₁ ξ.1 p q =
          r₁ * DW (cliffordProdEmbed m hm ξ η).1
            ⟨p.1, fin_lt2_lt_add2 p.2⟩ ⟨q.1, fin_lt2_lt_add2 q.2⟩ := by
      dsimp [DV₁]
      rw [hA₁_eq ξ.1, sum_fin_clifford_split hm]
      have hz : (∑ a : Fin (m - 2 + 2),
          DW (cliffordProdVec m hm ξ.1 η.1) ⟨p.1, fin_lt2_lt_add2 p.2⟩ ⟨a.1 + 2, fin_add2_lt hm a⟩ *
            M₁ ⟨a.1 + 2, fin_add2_lt hm a⟩ q) = 0 :=
        Finset.sum_eq_zero (fun a _ => by
          have hna : ¬ ((⟨a.1 + 2, fin_add2_lt hm a⟩ : Fin (m + 2)).1 < 2) := by dsimp; omega
          dsimp [M₁]; simp)
      rw [hz, add_zero, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q)]
      have hoff : ∑ s ∈ Finset.univ.erase q,
          DW (cliffordProdVec m hm ξ.1 η.1) ⟨p.1, fin_lt2_lt_add2 p.2⟩ ⟨s.1, fin_lt2_lt_add2 s.2⟩ *
            M₁ ⟨s.1, fin_lt2_lt_add2 s.2⟩ q = 0 :=
        Finset.sum_eq_zero (fun s hs => by
          have hs2 : (⟨s.1, fin_lt2_lt_add2 s.2⟩ : Fin (m + 2)).1 < 2 := s.2
          have hne : s.1 ≠ q.1 := fun h => (Finset.ne_of_mem_erase hs) (Fin.ext h)
          dsimp [M₁]; simp [hs2, hne])
      rw [hoff, add_zero]
      have hq2 : (⟨q.1, fin_lt2_lt_add2 q.2⟩ : Fin (m + 2)).1 < 2 := q.2
      dsimp [M₁, cliffordProdEmbed]; simp [hq2]; ring
    rw [hDV_pt]; ring
  have hcD : Continuous (fun ξ : UnitSphere 1 => cliffordDivBlock1 m hm DW (ξ, η)) :=
    (continuous_cliffordDivBlock1 hm hDW).comp (continuous_id.prodMk continuous_const)
  change sphereCircleIntegral.eval _ _ = 0 at hst
  rw [sphereCircleIntegral.eval_congr _ (pcont_const_mul r₁ hcD) hdiv_eq,
    sphereCircleIntegral.map_const_mul r₁ _ hcD (hcf := pcont_const_mul r₁ hcD)] at hst
  exact (mul_eq_zero.mp hst).resolve_left hr₁_ne

/-- Slice `S^{m-1}` Stokes vanishing `∫_{S^{m-1}} D₂(ξ, ·) = 0` for every fixed `ξ ∈ S^1`. -/
private lemma clifford_stokes_block2_zero {m : ℕ} (hm : 2 ≤ m)
    (W : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ)
    (DW : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ)
    (hDW : ∀ i : Fin (m + 2),
      HasContPartialsOn (regularOpenSet (cliffordDefiningFunction m))
        (fun y => W y i) (fun y j => DW y i j))
    (hTan : ∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → (cliffordDefiningFunction m).val x = 0 →
      ∀ i : Fin (m + 2),
        (∑ j : Fin (m + 2),
          tangentialProjectorEntry (cliffordDefiningFunction m) x i j * W x j) = W x i)
    (ξ : UnitSphere 1) :
    (sphereRiemannianIntegral (m - 2)).eval (fun η => cliffordDivBlock2 m hm DW (ξ, η))
      ((continuous_cliffordDivBlock2 hm hDW).comp (continuous_const.prodMk continuous_id)) = 0 := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  let U := regularOpenSet (cliffordDefiningFunction m)
  have hU : IsOpen U := isOpen_regularOpenSet (cliffordDefiningFunction m)
  have hW_cont : ∀ i : Fin (m + 2), ContinuousOn (fun y => W y i) U :=
    fun i => (hDW i).continuousOn hU
  let r₁ : ℝ := 1 / Real.sqrt (m : ℝ)
  let r₂ : ℝ := Real.sqrt (((m : ℝ) - 1) / (m : ℝ))
  have hr₂_ne : r₂ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  let I₂ := sphereRiemannianIntegral (m - 2)
  let c₂ : Fin (m + 2) → ℝ := fun k =>
    if hk : k.1 < 2 then r₁ * ξ.1 ⟨k.1, hk⟩ else 0
  let M₂ : Fin (m + 2) → Fin (m - 2 + 2) → ℝ := fun k b =>
    if _ : k.1 < 2 then 0 else (if k.1 - 2 = b.1 then r₂ else 0)
  let A₂ : (Fin (m - 2 + 2) → ℝ) → Fin (m + 2) → ℝ := fun w k =>
    c₂ k + ∑ b : Fin (m - 2 + 2), M₂ k b * w b
  have hA₂_cont : Continuous A₂ :=
    continuous_pi (fun _ => continuous_const.add
      (continuous_finsetSum Finset.univ (fun b _ => continuous_const.mul (continuous_apply b))))
  have hA₂_eq : ∀ w : Fin (m - 2 + 2) → ℝ, A₂ w = cliffordProdVec m hm ξ.1 w := by
    intro w; funext k
    dsimp [A₂, c₂, M₂]
    rw [cliffordProdVec_eq_dite]
    by_cases hk : k.1 < 2
    · simp only [hk, ↓reduceDIte, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]; rfl
    · simp only [hk, ↓reduceDIte, ↓reduceIte, zero_add]
      let bk : Fin (m - 2 + 2) := ⟨k.1 - 2, fin_sub2_lt k hk⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ bk)]
      have hoff : ∑ b ∈ Finset.univ.erase bk, (if k.1 - 2 = b.1 then r₂ else 0) * w b = 0 :=
        Finset.sum_eq_zero (fun b hb => by
          have hne : k.1 - 2 ≠ b.1 := fun h => (Finset.ne_of_mem_erase hb) (Fin.ext h.symm)
          simp [hne])
      rw [hoff, add_zero]; dsimp [bk, r₂]; simp
  let U₂ : Set (Fin (m - 2 + 2) → ℝ) := A₂ ⁻¹' U
  have hU₂_open : IsOpen U₂ := hU.preimage hA₂_cont
  have hU₂_sub : ∀ η : UnitSphere (m - 2 + 1), η.1 ∈ U₂ := by
    intro η; show A₂ η.1 ∈ U; rw [hA₂_eq η.1]
    exact clifford_carrier_mem_regularOpenSet hm (cliffordProdEmbed m hm ξ η)
  let V₂ : (Fin (m - 2 + 2) → ℝ) → Fin (m - 2 + 2) → ℝ := fun w a =>
    W (A₂ w) ⟨a.1 + 2, fin_add2_lt hm a⟩
  let DV₂ : (Fin (m - 2 + 2) → ℝ) → Fin (m - 2 + 2) → Fin (m - 2 + 2) → ℝ := fun w a b =>
    ∑ k : Fin (m + 2), DW (A₂ w) ⟨a.1 + 2, fin_add2_lt hm a⟩ k * M₂ k b
  have hDV₂ : ∀ a : Fin (m - 2 + 2),
      HasContPartialsOn U₂ (fun w => V₂ w a) (fun w b => DV₂ w a b) :=
    fun a => (hDW ⟨a.1 + 2, fin_add2_lt hm a⟩).comp_affine c₂ M₂ (fun _ hz => hz)
  have hV₂_c : ∀ a : Fin (m - 2 + 2), ContinuousOn (fun w => V₂ w a) U₂ :=
    fun a => (hW_cont ⟨a.1 + 2, fin_add2_lt hm a⟩).comp hA₂_cont.continuousOn (fun _ hz => hz)
  have hV₂_tan : ∀ η : UnitSphere (m - 2 + 1), (∑ a : Fin (m - 2 + 2), V₂ η.1 a * η.1 a) = 0 := by
    intro η
    have ht := (clifford_tangent_field_factors hm ξ η
      (hTan _ (cliffordProdEmbed m hm ξ η).2.1 (cliffordProdEmbed m hm ξ η).2.2)).2
    dsimp [V₂]; simp_rw [hA₂_eq η.1]; exact ht
  have hst := sphereRiemannianIntegral_stokes (m - 2) hU₂_open hU₂_sub hV₂_c hDV₂ hV₂_tan
  have hdiv_eq : ∀ η : UnitSphere (m - 2 + 1), sphereDiv DV₂ η.1 = r₂ * cliffordDivBlock2 m hm DW (ξ, η) := by
    intro η
    unfold sphereDiv cliffordDivBlock2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    have hDV_pt :
        DV₂ η.1 a b =
          r₂ * DW (cliffordProdEmbed m hm ξ η).1
            ⟨a.1 + 2, fin_add2_lt hm a⟩ ⟨b.1 + 2, fin_add2_lt hm b⟩ := by
      dsimp [DV₂]
      rw [hA₂_eq η.1, sum_fin_clifford_split hm]
      have hz : (∑ p : Fin 2,
          DW (cliffordProdVec m hm ξ.1 η.1) ⟨a.1 + 2, fin_add2_lt hm a⟩ ⟨p.1, fin_lt2_lt_add2 p.2⟩ *
            M₂ ⟨p.1, fin_lt2_lt_add2 p.2⟩ b) = 0 :=
        Finset.sum_eq_zero (fun p _ => by
          have hp2 : (⟨p.1, fin_lt2_lt_add2 p.2⟩ : Fin (m + 2)).1 < 2 := p.2
          dsimp [M₂]; simp [hp2])
      rw [hz, zero_add, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
      have hoff : ∑ c ∈ Finset.univ.erase b,
          DW (cliffordProdVec m hm ξ.1 η.1) ⟨a.1 + 2, fin_add2_lt hm a⟩ ⟨c.1 + 2, fin_add2_lt hm c⟩ *
            M₂ ⟨c.1 + 2, fin_add2_lt hm c⟩ b = 0 :=
        Finset.sum_eq_zero (fun c hc => by
          have hne : c.1 ≠ b.1 := fun h => (Finset.ne_of_mem_erase hc) (Fin.ext h)
          dsimp [M₂]; simp [hne])
      rw [hoff, add_zero]
      dsimp [M₂, cliffordProdEmbed]; simp; ring
    rw [hDV_pt]; ring
  have hcD : Continuous (fun η : UnitSphere (m - 2 + 1) => cliffordDivBlock2 m hm DW (ξ, η)) :=
    (continuous_cliffordDivBlock2 hm hDW).comp (continuous_const.prodMk continuous_id)
  change I₂.eval _ _ = 0 at hst
  rw [I₂.eval_congr _ (pcont_const_mul r₂ hcD) hdiv_eq,
    I₂.map_const_mul r₂ _ hcD (hcf := pcont_const_mul r₂ hcD)] at hst
  exact (mul_eq_zero.mp hst).resolve_left hr₂_ne

/-- Tangential Stokes theorem `∫_{Σ_{1, m-1}} div_Σ W = 0` for the true Riemannian product measure
`cliffordRiemannianIntegral m hm` (`∀ m ≥ 2`). -/
theorem cliffordRiemannianIntegral_stokes {m : ℕ} (hm : 2 ≤ m)
    (W : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ)
    (DW : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ)
    (hDW : ∀ i : Fin (m + 2),
      HasContPartialsOn (regularOpenSet (cliffordDefiningFunction m))
        (fun y => W y i) (fun y j => DW y i j))
    (hTan : ∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → (cliffordDefiningFunction m).val x = 0 →
      ∀ i : Fin (m + 2),
        (∑ j : Fin (m + 2),
          tangentialProjectorEntry (cliffordDefiningFunction m) x i j * W x j) = W x i) :
    (cliffordRiemannianIntegral m hm).eval
      (fun p => tangentialDivExpr (cliffordDefiningFunction m) DW p.1)
      (continuous_tangentialDivExpr_on_carrier (cliffordMinimalHypersurface m hm) hDW) = 0 := by
  let I₂ := sphereRiemannianIntegral (m - 2)
  have hD₁_cont := continuous_cliffordDivBlock1 hm hDW
  have hD₂_cont := continuous_cliffordDivBlock2 hm hDW
  have hD_sum : Continuous (fun q : UnitSphere 1 × UnitSphere (m - 2 + 1) =>
      cliffordDivBlock1 m hm DW q + cliffordDivBlock2 m hm DW q) :=
    pcont_add hD₁_cont hD₂_cont
  refine Eq.trans
    (cliffordRiemannianIntegral_eq_of_prod hm
      (continuous_tangentialDivExpr_on_carrier (cliffordMinimalHypersurface m hm) hDW)
      hD_sum
      (fun ξ η => clifford_tangentialDivExpr_decomp hm DW ξ η)) ?_
  have hF₁_c : Continuous (fun ξ : UnitSphere 1 =>
      I₂.eval (fun η => cliffordDivBlock1 m hm DW (ξ, η))
        (show Continuous (fun η => cliffordDivBlock1 m hm DW (ξ, η)) from
          hD₁_cont.comp (continuous_const.prodMk continuous_id))) :=
    I₂.continuous_param hD₁_cont
  have hF₂_c : Continuous (fun ξ : UnitSphere 1 =>
      I₂.eval (fun η => cliffordDivBlock2 m hm DW (ξ, η))
        (show Continuous (fun η => cliffordDivBlock2 m hm DW (ξ, η)) from
          hD₂_cont.comp (continuous_const.prodMk continuous_id))) :=
    I₂.continuous_param hD₂_cont
  have hsplit :
      sphereCircleIntegral.eval
        (fun ξ : UnitSphere 1 =>
          I₂.eval (fun η => cliffordDivBlock1 m hm DW (ξ, η) + cliffordDivBlock2 m hm DW (ξ, η))
            (show Continuous (fun η =>
                cliffordDivBlock1 m hm DW (ξ, η) + cliffordDivBlock2 m hm DW (ξ, η)) from
              hD_sum.comp (continuous_const.prodMk continuous_id)))
        (I₂.continuous_param hD_sum) =
      sphereCircleIntegral.eval _ hF₁_c + sphereCircleIntegral.eval _ hF₂_c := by
    rw [← sphereCircleIntegral.map_add _ _ hF₁_c hF₂_c (hab := pcont_add hF₁_c hF₂_c)]
    refine sphereCircleIntegral.eval_congr _ (pcont_add hF₁_c hF₂_c) (fun ξ => ?_)
    have hc1 : Continuous (fun η => cliffordDivBlock1 m hm DW (ξ, η)) :=
      hD₁_cont.comp (continuous_const.prodMk continuous_id)
    have hc2 : Continuous (fun η => cliffordDivBlock2 m hm DW (ξ, η)) :=
      hD₂_cont.comp (continuous_const.prodMk continuous_id)
    rw [I₂.eval_congr _ (pcont_add hc1 hc2) (fun _ => rfl)]
    exact I₂.map_add _ _ hc1 hc2 (hab := pcont_add hc1 hc2)
  rw [hsplit]
  have hterm1 : sphereCircleIntegral.eval _ hF₁_c = 0 := by
    rw [sphereCircle_fubini (m - 2) hD₁_cont]
    rw [I₂.eval_congr _ (pcont_const 0) (clifford_stokes_block1_zero hm W DW hDW hTan), I₂.map_zero]
  have hterm2 : sphereCircleIntegral.eval _ hF₂_c = 0 := by
    rw [sphereCircleIntegral.eval_congr _ (pcont_const 0)
      (clifford_stokes_block2_zero hm W DW hDW hTan), sphereCircleIntegral.map_zero]
  rw [hterm1, hterm2, add_zero, mul_zero]

/-- Curve derivative of `s ↦ u (cliffordProdVec m hm (circleParam s).1 η.1)` along the `S^1` factor. -/
private lemma clifford_circle_curve_hasDerivAt {m : ℕ} (hm : 2 ≤ m)
    {u : (Fin (m + 2) → ℝ) → ℝ} {du : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ}
    (hdu : HasContPartialsOn (regularOpenSet (cliffordDefiningFunction m)) u du)
    (θ : ℝ) (η : UnitSphere (m - 2 + 1)) :
    let r₁ : ℝ := 1 / Real.sqrt (m : ℝ)
    let x := cliffordProdVec m hm (circleParam θ).1 η.1
    HasDerivAt (fun s => u (cliffordProdVec m hm (circleParam s).1 η.1))
      (r₁ * (-Real.sin θ * du x ⟨0, fin_const0_lt m⟩ +
        Real.cos θ * du x ⟨1, fin_const1_lt m⟩)) θ := by
  intro r₁ x
  let U := regularOpenSet (cliffordDefiningFunction m)
  have hU : IsOpen U := isOpen_regularOpenSet (cliffordDefiningFunction m)
  let γ' : Fin (m + 2) → ℝ := fun k =>
    if hk : k.1 < 2 then
      r₁ * ((Fin.cons (-Real.sin θ) (fun _ : Fin 1 => Real.cos θ) : Fin 2 → ℝ) ⟨k.1, hk⟩)
    else 0
  have hγ_d : ∀ k : Fin (m + 2),
      HasDerivAt (fun s => cliffordProdVec m hm (circleParam s).1 η.1 k) (γ' k) θ := by
    intro k
    simp_rw [cliffordProdVec_eq_dite]
    by_cases hk : k.1 < 2
    · simp only [hk, ↓reduceDIte, γ']
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | hk1
      · have h0 : k.1 = 0 := by omega
        have hfk : (⟨k.1, hk⟩ : Fin 2) = 0 := Fin.ext h0
        rw [hfk]
        simpa [circleParam, r₁] using (Real.hasDerivAt_cos θ).const_mul r₁
      · have hfk : (⟨k.1, hk⟩ : Fin 2) = 1 := Fin.ext hk1
        rw [hfk]
        simpa [circleParam, r₁] using (Real.hasDerivAt_sin θ).const_mul r₁
    · simp only [hk, ↓reduceDIte, γ']
      exact hasDerivAt_const θ _
  have hxU : x ∈ U := clifford_carrier_mem_regularOpenSet hm (cliffordProdEmbed m hm (circleParam θ) η)
  refine (hdu.hasDerivAt_curve (γ := fun s => cliffordProdVec m hm (circleParam s).1 η.1)
    hU hxU hγ_d).congr_deriv ?_
  rw [sum_fin_clifford_split hm]
  have hz : (∑ a : Fin (m - 2 + 2), du x ⟨a.1 + 2, fin_add2_lt hm a⟩ * γ' ⟨a.1 + 2, fin_add2_lt hm a⟩) = 0 :=
    Finset.sum_eq_zero (fun a _ => by dsimp [γ']; simp)
  rw [hz, add_zero, Fin.sum_univ_two]
  have hγ0 : γ' ⟨(0 : Fin 2).1, fin_lt2_lt_add2 (0 : Fin 2).2⟩ = r₁ * (-Real.sin θ) := by
    change (if hk : (0 : ℕ) < 2 then
        r₁ * ((Fin.cons (-Real.sin θ) (fun _ : Fin 1 => Real.cos θ) : Fin 2 → ℝ) ⟨0, hk⟩)
      else 0) = r₁ * (-Real.sin θ)
    have h02 : (0 : ℕ) < 2 := by omega
    simp only [h02, ↓reduceDIte]; rfl
  have hγ1 : γ' ⟨(1 : Fin 2).1, fin_lt2_lt_add2 (1 : Fin 2).2⟩ = r₁ * Real.cos θ := by
    change (if hk : (1 : ℕ) < 2 then
        r₁ * ((Fin.cons (-Real.sin θ) (fun _ : Fin 1 => Real.cos θ) : Fin 2 → ℝ) ⟨1, hk⟩)
      else 0) = r₁ * Real.cos θ
    have h12 : (1 : ℕ) < 2 := by omega
    simp only [h12, ↓reduceDIte]; rfl
  rw [hγ0, hγ1]
  have hi0 : du x ⟨(0 : Fin 2).1, fin_lt2_lt_add2 (0 : Fin 2).2⟩ = du x ⟨0, fin_const0_lt m⟩ := rfl
  have hi1 : du x ⟨(1 : Fin 2).1, fin_lt2_lt_add2 (1 : Fin 2).2⟩ = du x ⟨1, fin_const1_lt m⟩ := rfl
  rw [hi0, hi1]; ring

/-- Fiber `S^{m-1}` Poincaré inequality on `u(cliffordProdVec (circleParam θ) ·) - c` for fixed `θ` and
its mean `c = (1 / V₂) ∫_{S^{m-1}} u(θ, ·)`. -/
private lemma clifford_poincare_fiber_bound {m : ℕ} (hm : 2 ≤ m)
    {u : (Fin (m + 2) → ℝ) → ℝ} {du : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ}
    (huCont : ContinuousOn u (regularOpenSet (cliffordDefiningFunction m)))
    (hdu : HasContPartialsOn (regularOpenSet (cliffordDefiningFunction m)) u du)
    (θ : ℝ) :
    let I₂ := sphereRiemannianIntegral (m - 2)
    let V₂ := I₂.eval (fun _ => (1 : ℝ)) (pcont_const 1)
    let gθ : UnitSphere (m - 2 + 1) → ℝ :=
      fun η => u (cliffordProdVec m hm (circleParam θ).1 η.1)
    have hgθ_c : Continuous gθ :=
      huCont.comp_continuous
        (continuous_subtype_val.comp
          ((continuous_cliffordProdEmbed m hm).comp (continuous_const.prodMk continuous_id)))
        (fun η => clifford_carrier_mem_regularOpenSet hm (cliffordProdEmbed m hm (circleParam θ) η))
    let c := (1 / V₂) * I₂.eval gθ hgθ_c
    have hdu_slice : ∀ k : Fin (m + 2),
        Continuous (fun η : UnitSphere (m - 2 + 1) =>
          du (cliffordProdVec m hm (circleParam θ).1 η.1) k) :=
      fun k => (hdu.grad_contOn k).comp_continuous
        (continuous_subtype_val.comp
          ((continuous_cliffordProdEmbed m hm).comp (continuous_const.prodMk continuous_id)))
        (fun η => clifford_carrier_mem_regularOpenSet hm (cliffordProdEmbed m hm (circleParam θ) η))
    (m : ℝ) *
      I₂.eval (fun η => (gθ η - c) ^ 2) (pcont_sq (pcont_sub hgθ_c (pcont_const c))) ≤
    I₂.eval
      (fun η : UnitSphere (m - 2 + 1) =>
        vecNormSq (fun a : Fin (m - 2 + 2) =>
          ∑ b : Fin (m - 2 + 2),
            sphereProj η.1 a b *
              du (cliffordProdVec m hm (circleParam θ).1 η.1) ⟨b.1 + 2, fin_add2_lt hm b⟩))
      (continuous_vecNormSq_of_coord (fun a =>
        continuous_finsetSum Finset.univ (fun b _ =>
          pcont_mul (continuous_sphereProj_entry (m - 2 + 1) a b)
            (hdu_slice ⟨b.1 + 2, fin_add2_lt hm b⟩)))) := by
  intro I₂ V₂ gθ hgθ_c c hdu_slice
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hV₂_ne : V₂ ≠ 0 := ne_of_gt (sphereRiemannianIntegral_vol_pos (m - 2))
  let U := regularOpenSet (cliffordDefiningFunction m)
  have hU : IsOpen U := isOpen_regularOpenSet (cliffordDefiningFunction m)
  let r₁ : ℝ := 1 / Real.sqrt (m : ℝ)
  let r₂ : ℝ := Real.sqrt (((m : ℝ) - 1) / (m : ℝ))
  have hr₂_sq : r₂ ^ 2 = ((m : ℝ) - 1) / (m : ℝ) := Real.sq_sqrt (by positivity)
  let ξ := circleParam θ
  let c₂ : Fin (m + 2) → ℝ := fun k =>
    if hk : k.1 < 2 then r₁ * ξ.1 ⟨k.1, hk⟩ else 0
  let M₂ : Fin (m + 2) → Fin (m - 2 + 2) → ℝ := fun k b =>
    if _ : k.1 < 2 then 0 else (if k.1 - 2 = b.1 then r₂ else 0)
  let A₂ : (Fin (m - 2 + 2) → ℝ) → Fin (m + 2) → ℝ := fun w k =>
    c₂ k + ∑ b : Fin (m - 2 + 2), M₂ k b * w b
  have hA₂_cont : Continuous A₂ :=
    continuous_pi (fun _ => continuous_const.add
      (continuous_finsetSum Finset.univ (fun b _ => continuous_const.mul (continuous_apply b))))
  have hA₂_eq : ∀ w : Fin (m - 2 + 2) → ℝ, A₂ w = cliffordProdVec m hm ξ.1 w := by
    intro w; funext k
    dsimp [A₂, c₂, M₂]
    rw [cliffordProdVec_eq_dite]
    by_cases hk : k.1 < 2
    · simp only [hk, ↓reduceDIte, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]; rfl
    · simp only [hk, ↓reduceDIte, ↓reduceIte, zero_add]
      let bk : Fin (m - 2 + 2) := ⟨k.1 - 2, fin_sub2_lt k hk⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ bk)]
      have hoff : ∑ b ∈ Finset.univ.erase bk, (if k.1 - 2 = b.1 then r₂ else 0) * w b = 0 :=
        Finset.sum_eq_zero (fun b hb => by
          have hne : k.1 - 2 ≠ b.1 := fun heq => (Finset.ne_of_mem_erase hb) (Fin.ext heq.symm)
          simp [hne])
      rw [hoff, add_zero]; dsimp [bk, r₂]; simp
  let U₂ : Set (Fin (m - 2 + 2) → ℝ) := A₂ ⁻¹' U
  have hU₂_open : IsOpen U₂ := hU.preimage hA₂_cont
  have hU₂_sub : ∀ η : UnitSphere (m - 2 + 1), η.1 ∈ U₂ := by
    intro η; show A₂ η.1 ∈ U; rw [hA₂_eq η.1]
    exact clifford_carrier_mem_regularOpenSet hm (cliffordProdEmbed m hm ξ η)
  let uθ : (Fin (m - 2 + 2) → ℝ) → ℝ := fun w => u (A₂ w) - c
  let duθ : (Fin (m - 2 + 2) → ℝ) → Fin (m - 2 + 2) → ℝ := fun w b =>
    (∑ k : Fin (m + 2), du (A₂ w) k * M₂ k b) - 0
  have huθ_c : ContinuousOn uθ U₂ :=
    (huCont.comp hA₂_cont.continuousOn (fun _ hz => hz)).sub continuousOn_const
  have hduθ : HasContPartialsOn U₂ uθ duθ :=
    (hdu.comp_affine c₂ M₂ (fun _ hz => hz)).sub (HasContPartialsOn.const U₂ c)
  have huθ_mean :
      I₂.eval (fun η => uθ η.1)
        (huθ_c.comp_continuous (continuous_unitSphere_val (m - 2 + 1)) hU₂_sub) = 0 := by
    have hcsub : Continuous (fun η : UnitSphere (m - 2 + 1) => gθ η - c) :=
      pcont_sub hgθ_c (pcont_const c)
    rw [I₂.eval_congr _ hcsub (fun η => by dsimp [uθ, gθ]; rw [hA₂_eq η.1]),
      I₂.map_sub _ _ hgθ_c (pcont_const c) (hs := hcsub),
      I₂.eval_const c (pcont_const c)]
    dsimp [c]
    change I₂.eval gθ hgθ_c - ((1 / V₂) * I₂.eval gθ hgθ_c) * V₂ = 0
    field_simp [hV₂_ne]; ring
  have hpoinc := sphereRiemannianIntegral_poincare (m - 2) hU₂_open hU₂_sub huθ_c hduθ huθ_mean
  have hL_eq :
      I₂.eval (fun η => (uθ η.1) ^ 2)
        (pcont_sq (huθ_c.comp_continuous (continuous_unitSphere_val (m - 2 + 1)) hU₂_sub)) =
      I₂.eval (fun η => (gθ η - c) ^ 2) (pcont_sq (pcont_sub hgθ_c (pcont_const c))) :=
    I₂.eval_congr _ _ (fun η => by dsimp [uθ, gθ]; rw [hA₂_eq η.1])
  have hduθ_pt : ∀ (η : UnitSphere (m - 2 + 1)) (b : Fin (m - 2 + 2)),
      duθ η.1 b = r₂ * du (cliffordProdVec m hm ξ.1 η.1) ⟨b.1 + 2, fin_add2_lt hm b⟩ := by
    intro η b
    dsimp [duθ]
    rw [sub_zero, hA₂_eq η.1, sum_fin_clifford_split hm]
    have hz : (∑ p : Fin 2,
        du (cliffordProdVec m hm ξ.1 η.1) ⟨p.1, fin_lt2_lt_add2 p.2⟩ *
          M₂ ⟨p.1, fin_lt2_lt_add2 p.2⟩ b) = 0 :=
      Finset.sum_eq_zero (fun p _ => by
        have hp2 : (⟨p.1, fin_lt2_lt_add2 p.2⟩ : Fin (m + 2)).1 < 2 := p.2
        dsimp [M₂]; simp [hp2])
    rw [hz, zero_add, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
    have hoff : ∑ s ∈ Finset.univ.erase b,
        du (cliffordProdVec m hm ξ.1 η.1) ⟨s.1 + 2, fin_add2_lt hm s⟩ *
          M₂ ⟨s.1 + 2, fin_add2_lt hm s⟩ b = 0 :=
      Finset.sum_eq_zero (fun s hs => by
        have hne : s.1 ≠ b.1 := fun heq => (Finset.ne_of_mem_erase hs) (Fin.ext heq)
        dsimp [M₂]; simp [hne])
    rw [hoff, add_zero]
    dsimp [M₂]; simp; ring
  have hc_E₂ : Continuous (fun η : UnitSphere (m - 2 + 1) =>
      vecNormSq (fun a : Fin (m - 2 + 2) =>
        ∑ b : Fin (m - 2 + 2),
          sphereProj η.1 a b *
            du (cliffordProdVec m hm (circleParam θ).1 η.1) ⟨b.1 + 2, fin_add2_lt hm b⟩)) :=
    continuous_vecNormSq_of_coord (fun a =>
      continuous_finsetSum Finset.univ (fun b _ =>
        pcont_mul (continuous_sphereProj_entry (m - 2 + 1) a b)
          (hdu_slice ⟨b.1 + 2, fin_add2_lt hm b⟩)))
  have hR_eq :
      I₂.eval
        (fun η => vecNormSq (fun a => ∑ b : Fin (m - 2 + 2), sphereProj η.1 a b * duθ η.1 b))
        (continuous_sphereGradNormSq hU₂_sub hduθ) =
      r₂ ^ 2 * I₂.eval _ hc_E₂ := by
    rw [I₂.eval_congr _ (pcont_const_mul (r₂ ^ 2) hc_E₂) (fun η => by
      unfold vecNormSq
      simp_rw [hduθ_pt η]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have : (∑ b : Fin (m - 2 + 2),
          sphereProj η.1 a b * (r₂ * du (cliffordProdVec m hm ξ.1 η.1) ⟨b.1 + 2, fin_add2_lt hm b⟩)) =
          r₂ * (∑ b : Fin (m - 2 + 2),
            sphereProj η.1 a b * du (cliffordProdVec m hm ξ.1 η.1) ⟨b.1 + 2, fin_add2_lt hm b⟩) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [this]; ring)]
    exact I₂.map_const_mul (r₂ ^ 2) _ hc_E₂ (hcf := pcont_const_mul (r₂ ^ 2) hc_E₂)
  have hcast : ((m - 2 + 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    have : m - 2 + 1 = m - 1 := by omega
    rw [this, Nat.cast_sub (by omega), Nat.cast_one]
  change ((m - 2 + 1 : ℕ) : ℝ) * I₂.eval _ _ ≤ I₂.eval _ _ at hpoinc
  rw [hcast, hL_eq, hR_eq, hr₂_sq] at hpoinc
  have hmul := mul_le_mul_of_nonneg_left hpoinc
    (div_nonneg (le_of_lt hm_pos) (le_of_lt hm1_pos))
  have hL_s :
      ((m : ℝ) / ((m : ℝ) - 1)) *
        (((m : ℝ) - 1) * I₂.eval (fun η => (gθ η - c) ^ 2) (pcont_sq (pcont_sub hgθ_c (pcont_const c)))) =
      (m : ℝ) * I₂.eval (fun η => (gθ η - c) ^ 2) (pcont_sq (pcont_sub hgθ_c (pcont_const c))) := by
    field_simp [ne_of_gt hm1_pos]
  have hR_s : ((m : ℝ) / ((m : ℝ) - 1)) * ((((m : ℝ) - 1) / (m : ℝ)) * I₂.eval _ hc_E₂) = I₂.eval _ hc_E₂ := by
    field_simp [ne_of_gt hm1_pos, ne_of_gt hm_pos]
  linarith

/-- Sharp Rayleigh-Ritz inequality `m ∫_{Σ_{1, m-1}} u² ≤ ∫_{Σ_{1, m-1}} |∇_Σ u|²` on mean-zero
`C¹` functions for the true Riemannian product measure `cliffordRiemannianIntegral m hm` (`∀ m ≥ 2`). -/
theorem cliffordRiemannianIntegral_poincare {m : ℕ} (hm : 2 ≤ m)
    (u : (Fin (m + 2) → ℝ) → ℝ) (du : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ)
    (huCont : ContinuousOn u (regularOpenSet (cliffordDefiningFunction m)))
    (hdu : HasContPartialsOn (regularOpenSet (cliffordDefiningFunction m)) u du)
    (hmean :
      (cliffordRiemannianIntegral m hm).eval (fun p => u p.1)
        (continuous_on_carrier_of_regularOpenSet (cliffordMinimalHypersurface m hm) huCont) = 0) :
    (m : ℝ) *
      (cliffordRiemannianIntegral m hm).eval (fun p => (u p.1) ^ 2)
        (cont_sq (continuous_on_carrier_of_regularOpenSet (cliffordMinimalHypersurface m hm) huCont)) ≤
    (cliffordRiemannianIntegral m hm).eval
      (fun p =>
        vecNormSq (fun i => ∑ j : Fin (m + 2),
          tangentialProjectorEntry (cliffordDefiningFunction m) p.1 i j * du p.1 j))
      (continuous_tangentialGradNormSq_on_carrier (cliffordMinimalHypersurface m hm) hdu) := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  let U := regularOpenSet (cliffordDefiningFunction m)
  let r₁ : ℝ := 1 / Real.sqrt (m : ℝ)
  have hr₁_sq : r₁ ^ 2 = 1 / (m : ℝ) := by
    dsimp [r₁]; rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hm_pos)]
  let I₂ := sphereRiemannianIntegral (m - 2)
  set V₂ : ℝ := I₂.eval (fun _ => (1 : ℝ)) (pcont_const 1)
  have hV₂_pos : 0 < V₂ := sphereRiemannianIntegral_vol_pos (m - 2)
  have hV₂_ne : V₂ ≠ 0 := ne_of_gt hV₂_pos
  have hJ_pos : 0 < cliffordJacobianScale m := cliffordJacobianScale_pos hm
  let embθ : ℝ × UnitSphere (m - 2 + 1) → (cliffordMinimalHypersurface m hm).carrier :=
    fun q => cliffordProdEmbed m hm (circleParam q.1) q.2
  let embθVec : ℝ × UnitSphere (m - 2 + 1) → Fin (m + 2) → ℝ :=
    fun q => cliffordProdVec m hm (circleParam q.1).1 q.2.1
  have hembθ_cont : Continuous embθ :=
    (continuous_cliffordProdEmbed m hm).comp
      ((continuous_circleParam.comp continuous_fst).prodMk continuous_snd)
  have hembθVec_cont : Continuous embθVec := continuous_subtype_val.comp hembθ_cont
  have hembθVec_U : ∀ q : ℝ × UnitSphere (m - 2 + 1), embθVec q ∈ U :=
    fun q => clifford_carrier_mem_regularOpenSet hm (embθ q)
  let g : ℝ × UnitSphere (m - 2 + 1) → ℝ := fun q => u (embθVec q)
  let dg_θ : ℝ × UnitSphere (m - 2 + 1) → ℝ := fun q =>
    r₁ * (-Real.sin q.1 * du (embθVec q) ⟨0, fin_const0_lt m⟩ +
      Real.cos q.1 * du (embθVec q) ⟨1, fin_const1_lt m⟩)
  have hg_cont : Continuous g := huCont.comp_continuous hembθVec_cont hembθVec_U
  have hdu_emb_cont : ∀ k : Fin (m + 2),
      Continuous (fun q : ℝ × UnitSphere (m - 2 + 1) => du (embθVec q) k) :=
    fun k => (hdu.grad_contOn k).comp_continuous hembθVec_cont hembθVec_U
  have hdu_slice : ∀ (θ : ℝ) (k : Fin (m + 2)),
      Continuous (fun η : UnitSphere (m - 2 + 1) => du (embθVec (θ, η)) k) :=
    fun θ k => (hdu_emb_cont k).comp (continuous_const.prodMk continuous_id)
  have hdg_θ_cont : Continuous dg_θ :=
    pcont_const_mul r₁
      (pcont_add
        (pcont_mul
          (show Continuous (fun q : ℝ × UnitSphere (m - 2 + 1) => -Real.sin q.1) from
            (Real.continuous_sin.comp continuous_fst).neg)
          (hdu_emb_cont ⟨0, fin_const0_lt m⟩))
        (pcont_mul
          (show Continuous (fun q : ℝ × UnitSphere (m - 2 + 1) => Real.cos q.1) from
            Real.continuous_cos.comp continuous_fst)
          (hdu_emb_cont ⟨1, fin_const1_lt m⟩)))
  have hg_deriv : ∀ (θ : ℝ) (η : UnitSphere (m - 2 + 1)),
      HasDerivAt (fun s => g (s, η)) (dg_θ (θ, η)) θ :=
    fun θ η => clifford_circle_curve_hasDerivAt hm hdu θ η
  let h : ℝ → ℝ := fun θ =>
    (1 / V₂) * I₂.eval (fun η => g (θ, η))
      (show Continuous (fun η => g (θ, η)) from hg_cont.comp (continuous_const.prodMk continuous_id))
  let h' : ℝ → ℝ := fun θ =>
    (1 / V₂) * I₂.eval (fun η => dg_θ (θ, η))
      (show Continuous (fun η => dg_θ (θ, η)) from hdg_θ_cont.comp (continuous_const.prodMk continuous_id))
  have hh_cont : Continuous h := pcont_const_mul (1 / V₂) (I₂.continuous_param hg_cont)
  have hh'_cont : Continuous h' := pcont_const_mul (1 / V₂) (I₂.continuous_param hdg_θ_cont)
  have hh_d : ∀ θ : ℝ, HasDerivAt h (h' θ) θ :=
    fun θ => (I₂.hasDerivAt_param hg_cont hdg_θ_cont hg_deriv θ).const_mul (1 / V₂)
  have hh_per : h 0 = h (2 * Real.pi) := by
    have hcp : circleParam 0 = circleParam (2 * Real.pi) := by
      apply Subtype.ext; funext i
      refine Fin.cases ?_ (fun _ => ?_) i <;> simp [circleParam]
    dsimp [h]
    congr 1
    exact I₂.eval_congr _ _ (fun η => by dsimp [g, embθVec]; rw [hcp])
  have hh_mean : cInt 0 (2 * Real.pi) h = 0 := by
    have hm_ev := cliffordRiemannianIntegral_eval hm (fun p => u p.1)
      (continuous_on_carrier_of_regularOpenSet (cliffordMinimalHypersurface m hm) huCont)
    rw [hm_ev, sphereCircleIntegral_eval] at hmean
    have h0 := (mul_eq_zero.mp hmean).resolve_left (ne_of_gt hJ_pos)
    have h0' : cInt 0 (2 * Real.pi) (fun θ =>
        I₂.eval (fun η => g (θ, η))
          (show Continuous (fun η => g (θ, η)) from hg_cont.comp (continuous_const.prodMk continuous_id))) = 0 :=
      Eq.trans (cInt_congr h2pi (fun _ _ => rfl)) h0
    dsimp [h]
    rw [cInt_const_mul h2pi (1 / V₂) (I₂.continuous_param hg_cont).continuousOn, h0', mul_zero]
  have hwirt := periodic_wirtinger_two_pi hh'_cont.continuousOn (fun θ _ => hh_d θ) hh_per hh_mean
  let E₁ : ℝ → ℝ := fun θ =>
    I₂.eval
      (fun η : UnitSphere (m - 2 + 1) =>
        vecNormSq (fun p : Fin 2 =>
          ∑ q : Fin 2,
            sphereProj (circleParam θ).1 p q * du (embθVec (θ, η)) ⟨q.1, fin_lt2_lt_add2 q.2⟩))
      (continuous_vecNormSq_of_coord (fun p =>
        continuous_finsetSum Finset.univ (fun q _ =>
          pcont_const_mul (sphereProj (circleParam θ).1 p q)
            (hdu_slice θ ⟨q.1, fin_lt2_lt_add2 q.2⟩))))
  have hE₁_cont : Continuous E₁ := by
    have hF₁ : Continuous (fun q : ℝ × UnitSphere (m - 2 + 1) =>
        vecNormSq (fun p : Fin 2 =>
          ∑ s : Fin 2,
            sphereProj (circleParam q.1).1 p s * du (embθVec q) ⟨s.1, fin_lt2_lt_add2 s.2⟩)) :=
      continuous_vecNormSq_of_coord (fun p =>
        continuous_finsetSum Finset.univ (fun s _ =>
          pcont_mul
            (show Continuous (fun q : ℝ × UnitSphere (m - 2 + 1) =>
                sphereProj (circleParam q.1).1 p s) from
              (continuous_sphereProj_entry 1 p s).comp (continuous_circleParam.comp continuous_fst))
            (hdu_emb_cont ⟨s.1, fin_lt2_lt_add2 s.2⟩)))
    exact (I₂.continuous_param hF₁).congr (fun θ => I₂.eval_congr _ _ (fun _ => rfl))
  have hE₁_bound : ∀ θ : ℝ, (m : ℝ) * (V₂ * (h' θ) ^ 2) ≤ E₁ θ := by
    intro θ
    have hdg_slice : Continuous (fun η : UnitSphere (m - 2 + 1) => dg_θ (θ, η)) :=
      hdg_θ_cont.comp (continuous_const.prodMk continuous_id)
    have hcs_I₂ := I₂.sq_eval_le_vol_mul_eval_sq hV₂_pos hdg_slice
    have hsq_pt : ∀ η : UnitSphere (m - 2 + 1),
        (dg_θ (θ, η)) ^ 2 =
          r₁ ^ 2 * vecNormSq (fun p : Fin 2 =>
            ∑ q : Fin 2,
              sphereProj (circleParam θ).1 p q * du (embθVec (θ, η)) ⟨q.1, fin_lt2_lt_add2 q.2⟩) := by
      intro η
      set v0 := du (embθVec (θ, η)) ⟨0, fin_const0_lt m⟩
      set v1 := du (embθVec (θ, η)) ⟨1, fin_const1_lt m⟩
      have hcs_θ := Real.cos_sq_add_sin_sq θ
      have h1c : 1 - Real.cos θ * Real.cos θ = (Real.sin θ) ^ 2 := by linear_combination -hcs_θ
      have h1s : 1 - Real.sin θ * Real.sin θ = (Real.cos θ) ^ 2 := by linear_combination -hcs_θ
      dsimp [dg_θ]
      unfold vecNormSq sphereProj
      rw [Fin.sum_univ_two]
      simp only [Fin.sum_univ_two, circleParam, Fin.cons_zero, Fin.cons_one, Fin.isValue,
        ↓reduceIte, zero_ne_one, one_ne_zero, h1c, h1s]
      change (r₁ * (-Real.sin θ * v0 + Real.cos θ * v1)) ^ 2 =
        r₁ ^ 2 * (((Real.sin θ) ^ 2 * du (embθVec (θ, η)) ⟨(0 : Fin 2).1, fin_lt2_lt_add2 (0 : Fin 2).2⟩ +
            (0 - Real.cos θ * Real.sin θ) * du (embθVec (θ, η)) ⟨(1 : Fin 2).1, fin_lt2_lt_add2 (1 : Fin 2).2⟩) ^ 2 +
          ((0 - Real.sin θ * Real.cos θ) * du (embθVec (θ, η)) ⟨(0 : Fin 2).1, fin_lt2_lt_add2 (0 : Fin 2).2⟩ +
            (Real.cos θ) ^ 2 * du (embθVec (θ, η)) ⟨(1 : Fin 2).1, fin_lt2_lt_add2 (1 : Fin 2).2⟩) ^ 2)
      have hv0 : du (embθVec (θ, η)) ⟨(0 : Fin 2).1, fin_lt2_lt_add2 (0 : Fin 2).2⟩ = v0 := rfl
      have hv1 : du (embθVec (θ, η)) ⟨(1 : Fin 2).1, fin_lt2_lt_add2 (1 : Fin 2).2⟩ = v1 := rfl
      rw [hv0, hv1]
      linear_combination -r₁ ^ 2 * (-Real.sin θ * v0 + Real.cos θ * v1) ^ 2 * hcs_θ
    have hc_vec : Continuous (fun η : UnitSphere (m - 2 + 1) =>
        vecNormSq (fun p : Fin 2 =>
          ∑ q : Fin 2,
            sphereProj (circleParam θ).1 p q * du (embθVec (θ, η)) ⟨q.1, fin_lt2_lt_add2 q.2⟩)) :=
      continuous_vecNormSq_of_coord (fun p =>
        continuous_finsetSum Finset.univ (fun q _ =>
          pcont_const_mul (sphereProj (circleParam θ).1 p q)
            (hdu_slice θ ⟨q.1, fin_lt2_lt_add2 q.2⟩)))
    have hint_sq :
        I₂.eval (fun η => (dg_θ (θ, η)) ^ 2) (pcont_sq hdg_slice) = r₁ ^ 2 * E₁ θ := by
      rw [I₂.eval_congr _ (pcont_const_mul (r₁ ^ 2) hc_vec) hsq_pt]
      exact I₂.map_const_mul (r₁ ^ 2) _ hc_vec (hcf := pcont_const_mul (r₁ ^ 2) hc_vec)
    rw [hint_sq, hr₁_sq] at hcs_I₂
    have hId : (m : ℝ) * (V₂ * (h' θ) ^ 2) =
        ((m : ℝ) / V₂) * (I₂.eval (fun η => dg_θ (θ, η)) hdg_slice) ^ 2 := by
      dsimp [h']; field_simp [hV₂_ne]
    have hR : ((m : ℝ) / V₂) * (V₂ * (1 / (m : ℝ) * E₁ θ)) = E₁ θ := by
      field_simp [hV₂_ne, ne_of_gt hm_pos]
    rw [hId, ← hR]
    exact mul_le_mul_of_nonneg_left hcs_I₂ (div_nonneg (le_of_lt hm_pos) (le_of_lt hV₂_pos))
  let E₂ : ℝ → ℝ := fun θ =>
    I₂.eval
      (fun η : UnitSphere (m - 2 + 1) =>
        vecNormSq (fun a : Fin (m - 2 + 2) =>
          ∑ b : Fin (m - 2 + 2),
            sphereProj η.1 a b * du (embθVec (θ, η)) ⟨b.1 + 2, fin_add2_lt hm b⟩))
      (continuous_vecNormSq_of_coord (fun a =>
        continuous_finsetSum Finset.univ (fun b _ =>
          pcont_mul (continuous_sphereProj_entry (m - 2 + 1) a b)
            (hdu_slice θ ⟨b.1 + 2, fin_add2_lt hm b⟩))))
  have hE₂_cont : Continuous E₂ := by
    have hF₂ : Continuous (fun q : ℝ × UnitSphere (m - 2 + 1) =>
        vecNormSq (fun a : Fin (m - 2 + 2) =>
          ∑ b : Fin (m - 2 + 2),
            sphereProj q.2.1 a b * du (embθVec q) ⟨b.1 + 2, fin_add2_lt hm b⟩)) :=
      continuous_vecNormSq_of_coord (fun a =>
        continuous_finsetSum Finset.univ (fun b _ =>
          pcont_mul
            (show Continuous (fun q : ℝ × UnitSphere (m - 2 + 1) => sphereProj q.2.1 a b) from
              (continuous_sphereProj_entry (m - 2 + 1) a b).comp continuous_snd)
            (hdu_emb_cont ⟨b.1 + 2, fin_add2_lt hm b⟩)))
    exact (I₂.continuous_param hF₂).congr (fun θ => I₂.eval_congr _ _ (fun _ => rfl))
  let H₂ : ℝ → ℝ := fun θ =>
    I₂.eval (fun η => (g (θ, η) - h θ) ^ 2)
      (pcont_sq (pcont_sub
        (show Continuous (fun η => g (θ, η)) from hg_cont.comp (continuous_const.prodMk continuous_id))
        (pcont_const (h θ))))
  have hH₂_cont : Continuous H₂ := by
    have hgt : Continuous (fun q : ℝ × UnitSphere (m - 2 + 1) => (g q - h q.1) ^ 2) :=
      pcont_sq (pcont_sub hg_cont
        (show Continuous (fun q : ℝ × UnitSphere (m - 2 + 1) => h q.1) from
          hh_cont.comp continuous_fst))
    exact (I₂.continuous_param hgt).congr (fun θ => I₂.eval_congr _ _ (fun _ => rfl))
  have hE₂_bound : ∀ θ : ℝ, (m : ℝ) * H₂ θ ≤ E₂ θ :=
    fun θ => clifford_poincare_fiber_bound hm huCont hdu θ
  -- Product functions on UnitSphere 1 × UnitSphere (m - 2 + 1) avoiding tangentialProjectorEntry inside .comp:
  let F_uSq : UnitSphere 1 × UnitSphere (m - 2 + 1) → ℝ :=
    fun q => (u (cliffordProdVec m hm q.1.1 q.2.1)) ^ 2
  have hFu_cont : Continuous (fun q : UnitSphere 1 × UnitSphere (m - 2 + 1) =>
      u (cliffordProdVec m hm q.1.1 q.2.1)) :=
    huCont.comp_continuous (continuous_subtype_val.comp (continuous_cliffordProdEmbed m hm))
      (fun q => clifford_carrier_mem_regularOpenSet hm (cliffordProdEmbed m hm q.1 q.2))
  have hF_uSq_cont : Continuous F_uSq := pcont_sq hFu_cont
  have hdu_prod : ∀ k : Fin (m + 2),
      Continuous (fun q : UnitSphere 1 × UnitSphere (m - 2 + 1) =>
        du (cliffordProdVec m hm q.1.1 q.2.1) k) :=
    fun k => (hdu.grad_contOn k).comp_continuous
      (continuous_subtype_val.comp (continuous_cliffordProdEmbed m hm))
      (fun q => clifford_carrier_mem_regularOpenSet hm (cliffordProdEmbed m hm q.1 q.2))
  let F_grad : UnitSphere 1 × UnitSphere (m - 2 + 1) → ℝ :=
    fun q =>
      vecNormSq (fun p : Fin 2 =>
        ∑ s : Fin 2,
          sphereProj q.1.1 p s * du (cliffordProdVec m hm q.1.1 q.2.1) ⟨s.1, fin_lt2_lt_add2 s.2⟩) +
      vecNormSq (fun a : Fin (m - 2 + 2) =>
        ∑ b : Fin (m - 2 + 2),
          sphereProj q.2.1 a b * du (cliffordProdVec m hm q.1.1 q.2.1) ⟨b.1 + 2, fin_add2_lt hm b⟩)
  have hF_grad_cont : Continuous F_grad :=
    pcont_add
      (continuous_vecNormSq_of_coord (fun p =>
        continuous_finsetSum Finset.univ (fun s _ =>
          pcont_mul
            (show Continuous (fun q : UnitSphere 1 × UnitSphere (m - 2 + 1) => sphereProj q.1.1 p s) from
              (continuous_sphereProj_entry 1 p s).comp continuous_fst)
            (hdu_prod ⟨s.1, fin_lt2_lt_add2 s.2⟩))))
      (continuous_vecNormSq_of_coord (fun a =>
        continuous_finsetSum Finset.univ (fun b _ =>
          pcont_mul
            (show Continuous (fun q : UnitSphere 1 × UnitSphere (m - 2 + 1) => sphereProj q.2.1 a b) from
              (continuous_sphereProj_entry (m - 2 + 1) a b).comp continuous_snd)
            (hdu_prod ⟨b.1 + 2, fin_add2_lt hm b⟩))))
  have hevL := cliffordRiemannianIntegral_eq_of_prod hm
    (cont_sq (continuous_on_carrier_of_regularOpenSet (cliffordMinimalHypersurface m hm) huCont))
    hF_uSq_cont (fun _ _ => rfl)
  have hevR := cliffordRiemannianIntegral_eq_of_prod hm
    (continuous_tangentialGradNormSq_on_carrier (cliffordMinimalHypersurface m hm) hdu)
    hF_grad_cont
    (fun ξ η => clifford_tangentialGradNormSq_decomp hm (du (cliffordProdVec m hm ξ.1 η.1)) ξ η)
  refine le_trans (le_of_eq (congrArg ((m : ℝ) * ·) hevL))
    (le_trans ?_ (le_of_eq hevR.symm))
  rw [sphereCircleIntegral_eval, sphereCircleIntegral_eval]
  have hslice_L2 : ∀ θ : ℝ,
      I₂.eval (fun η => F_uSq (circleParam θ, η))
        (show Continuous (fun η => F_uSq (circleParam θ, η)) from
          hF_uSq_cont.comp (continuous_const.prodMk continuous_id)) =
      V₂ * (h θ) ^ 2 + H₂ θ := by
    intro θ
    have hcg : Continuous (fun η : UnitSphere (m - 2 + 1) => g (θ, η)) :=
      hg_cont.comp (continuous_const.prodMk continuous_id)
    have hcgt : Continuous (fun η : UnitSphere (m - 2 + 1) => g (θ, η) - h θ) :=
      pcont_sub hcg (pcont_const (h θ))
    have hgt_mean : I₂.eval (fun η => g (θ, η) - h θ) hcgt = 0 := by
      rw [I₂.map_sub _ _ hcg (pcont_const (h θ)) (hs := hcgt),
        I₂.eval_const (h θ) (pcont_const (h θ))]
      dsimp [h]
      change I₂.eval (fun η => g (θ, η)) hcg - ((1 / V₂) * I₂.eval (fun η => g (θ, η)) hcg) * V₂ = 0
      field_simp [hV₂_ne]; ring
    have hcexp : Continuous (fun η : UnitSphere (m - 2 + 1) =>
        ((h θ) ^ 2 * (1 : ℝ) + (2 * h θ) * (g (θ, η) - h θ)) + (g (θ, η) - h θ) ^ 2) :=
      pcont_add
        (pcont_add (pcont_const_mul ((h θ) ^ 2) (pcont_const 1))
          (pcont_const_mul (2 * h θ) hcgt))
        (pcont_sq hcgt)
    rw [I₂.eval_congr _ hcexp (fun η => by change (g (θ, η)) ^ 2 = _; ring),
      I₂.map_add _ _
        (pcont_add (pcont_const_mul ((h θ) ^ 2) (pcont_const 1)) (pcont_const_mul (2 * h θ) hcgt))
        (pcont_sq hcgt) (hab := hcexp),
      I₂.map_add _ _ (pcont_const_mul ((h θ) ^ 2) (pcont_const 1))
        (pcont_const_mul (2 * h θ) hcgt)
        (hab := pcont_add (pcont_const_mul _ (pcont_const 1)) (pcont_const_mul _ hcgt)),
      I₂.map_const_mul ((h θ) ^ 2) _ (pcont_const 1) (hcf := pcont_const_mul _ (pcont_const 1)),
      I₂.map_const_mul (2 * h θ) _ hcgt (hcf := pcont_const_mul _ hcgt),
      hgt_mean, mul_zero, add_zero]
    dsimp [H₂]; ring
  have hslice_grad : ∀ θ : ℝ,
      I₂.eval (fun η => F_grad (circleParam θ, η))
        (show Continuous (fun η => F_grad (circleParam θ, η)) from
          hF_grad_cont.comp (continuous_const.prodMk continuous_id)) =
      E₁ θ + E₂ θ := by
    intro θ
    have hc1 : Continuous (fun η : UnitSphere (m - 2 + 1) =>
        vecNormSq (fun p : Fin 2 =>
          ∑ q : Fin 2,
            sphereProj (circleParam θ).1 p q * du (embθVec (θ, η)) ⟨q.1, fin_lt2_lt_add2 q.2⟩)) :=
      continuous_vecNormSq_of_coord (fun p =>
        continuous_finsetSum Finset.univ (fun q _ =>
          pcont_const_mul (sphereProj (circleParam θ).1 p q)
            (hdu_slice θ ⟨q.1, fin_lt2_lt_add2 q.2⟩)))
    have hc2 : Continuous (fun η : UnitSphere (m - 2 + 1) =>
        vecNormSq (fun a : Fin (m - 2 + 2) =>
          ∑ b : Fin (m - 2 + 2),
            sphereProj η.1 a b * du (embθVec (θ, η)) ⟨b.1 + 2, fin_add2_lt hm b⟩)) :=
      continuous_vecNormSq_of_coord (fun a =>
        continuous_finsetSum Finset.univ (fun b _ =>
          pcont_mul (continuous_sphereProj_entry (m - 2 + 1) a b)
            (hdu_slice θ ⟨b.1 + 2, fin_add2_lt hm b⟩)))
    rw [I₂.eval_congr _ (pcont_add hc1 hc2) (fun _ => rfl)]
    exact I₂.map_add _ _ hc1 hc2 (hab := pcont_add hc1 hc2)
  have hL_int :
      cInt 0 (2 * Real.pi) (fun θ =>
        I₂.eval (fun η => F_uSq (circleParam θ, η))
          (show Continuous (fun η => F_uSq (circleParam θ, η)) from
            hF_uSq_cont.comp (continuous_const.prodMk continuous_id))) =
      V₂ * cInt 0 (2 * Real.pi) (fun θ => (h θ) ^ 2) + cInt 0 (2 * Real.pi) H₂ := by
    rw [cInt_congr h2pi (fun θ _ => hslice_L2 θ),
      cInt_add h2pi (contOn_pt_const_mul V₂ (contOn_pt_pow hh_cont.continuousOn 2)) hH₂_cont.continuousOn,
      cInt_const_mul h2pi V₂ (contOn_pt_pow hh_cont.continuousOn 2)]
  have hR_int :
      cInt 0 (2 * Real.pi) (fun θ =>
        I₂.eval (fun η => F_grad (circleParam θ, η))
          (show Continuous (fun η => F_grad (circleParam θ, η)) from
            hF_grad_cont.comp (continuous_const.prodMk continuous_id))) =
      cInt 0 (2 * Real.pi) E₁ + cInt 0 (2 * Real.pi) E₂ := by
    rw [cInt_congr h2pi (fun θ _ => hslice_grad θ),
      cInt_add h2pi hE₁_cont.continuousOn hE₂_cont.continuousOn]
  have hwirt_mV :
      (m : ℝ) * (V₂ * cInt 0 (2 * Real.pi) (fun θ => (h θ) ^ 2)) ≤ cInt 0 (2 * Real.pi) E₁ := by
    have h1 : (m : ℝ) * (V₂ * cInt 0 (2 * Real.pi) (fun θ => (h θ) ^ 2)) ≤
        (m : ℝ) * (V₂ * cInt 0 (2 * Real.pi) (fun θ => (h' θ) ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwirt (le_of_lt hV₂_pos)) (le_of_lt hm_pos)
    have h2 : (m : ℝ) * (V₂ * cInt 0 (2 * Real.pi) (fun θ => (h' θ) ^ 2)) =
        cInt 0 (2 * Real.pi) (fun θ => (m : ℝ) * (V₂ * (h' θ) ^ 2)) := by
      rw [cInt_const_mul h2pi (m : ℝ) (contOn_pt_const_mul V₂ (contOn_pt_pow hh'_cont.continuousOn 2)),
        cInt_const_mul h2pi V₂ (contOn_pt_pow hh'_cont.continuousOn 2)]
    have h3 : cInt 0 (2 * Real.pi) (fun θ => (m : ℝ) * (V₂ * (h' θ) ^ 2)) ≤ cInt 0 (2 * Real.pi) E₁ :=
      cInt_mono h2pi
        (contOn_pt_const_mul (m : ℝ) (contOn_pt_const_mul V₂ (contOn_pt_pow hh'_cont.continuousOn 2)))
        hE₁_cont.continuousOn (fun θ _ => hE₁_bound θ)
    linarith
  have hfib_m : (m : ℝ) * cInt 0 (2 * Real.pi) H₂ ≤ cInt 0 (2 * Real.pi) E₂ := by
    rw [← cInt_const_mul h2pi (m : ℝ) hH₂_cont.continuousOn]
    exact cInt_mono h2pi (contOn_pt_const_mul (m : ℝ) hH₂_cont.continuousOn)
      hE₂_cont.continuousOn (fun θ _ => hE₂_bound θ)
  rw [hL_int, hR_int]
  have htot :
      (m : ℝ) * (V₂ * cInt 0 (2 * Real.pi) (fun θ => (h θ) ^ 2) + cInt 0 (2 * Real.pi) H₂) ≤
        cInt 0 (2 * Real.pi) E₁ + cInt 0 (2 * Real.pi) E₂ := by
    linarith [hwirt_mV, hfib_m]
  have hmulJ := mul_le_mul_of_nonneg_left htot (le_of_lt hJ_pos)
  linarith

/-! ### `C³` Upgrades and Concrete `SmoothMinimalHypersurfaceSpectralGeometry m` Realization -/

/-- `C³` defining function of `Σ_{1, m-1} ⊂ S^{m+1}` (with identically zero third partials). -/
def cliffordDefiningFunction3 (m : ℕ) : ThriceDiffAmbientFunction (m + 2) where
  toTwiceDiffAmbientFunction := cliffordDefiningFunction m
  third := fun _ _ _ _ => 0
  third_continuous := continuous_const
  third_symm_last := fun _ _ _ _ => rfl
  hasDerivAt_hess := fun _ _ _ _ => by
    simp only [zero_mul, Finset.sum_const_zero]
    exact hasDerivAt_const (0 : ℝ) _

/-- `C³` ambient coordinate function `x ↦ x_a`. -/
def ambientCoordFunction3 {d : ℕ} (a : Fin d) : ThriceDiffAmbientFunction d where
  toTwiceDiffAmbientFunction := ambientCoordFunction a
  third := fun _ _ _ _ => 0
  third_continuous := continuous_const
  third_symm_last := fun _ _ _ _ => rfl
  hasDerivAt_hess := fun _ _ _ _ => by
    simp only [zero_mul, Finset.sum_const_zero]
    exact hasDerivAt_const (0 : ℝ) _

/-- `C³` quadratic product eigenfunction `q(x) = x_0 * x_2` on `Σ_{1, m-1}` (`λ = 2 m`). -/
def cliffordQuadFunction3 (m : ℕ) (hm : 2 ≤ m) : ThriceDiffAmbientFunction (m + 2) where
  toTwiceDiffAmbientFunction := cliffordQuadFunction m hm
  third := fun _ _ _ _ => 0
  third_continuous := continuous_const
  third_symm_last := fun _ _ _ _ => rfl
  hasDerivAt_hess := fun _ _ _ _ => by
    simp only [zero_mul, Finset.sum_const_zero]
    exact hasDerivAt_const (0 : ℝ) _

/-- **Genuine Riemannian Surface-Measure Realization of `SmoothMinimalHypersurfaceSpectralGeometry m`
on Every Clifford Minimal Hypersurface `Σ_{1, m-1} ⊂ S^{m+1}` (`∀ m ≥ 2`)**. -/
noncomputable def cliffordSpectralGeometry (m : ℕ) (hm : 2 ≤ m) :
    SmoothMinimalHypersurfaceSpectralGeometry m where
  S := cliffordMinimalHypersurface m hm
  Phi3 := cliffordDefiningFunction3 m
  hPhi3 := rfl
  surf := cliffordRiemannianIntegral m hm
  hVolPos := cliffordRiemannianIntegral_vol_pos hm
  hFaithful := cliffordRiemannianIntegral_faithful hm
  lamOne := (m : ℝ)
  hLamOnePos := by
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  hStokesDivZero := cliffordRiemannianIntegral_stokes hm
  hRayleighRitz := cliffordRiemannianIntegral_poincare hm

@[simp] lemma cliffordSpectralGeometry_S (m : ℕ) (hm : 2 ≤ m) :
    (cliffordSpectralGeometry m hm).S = cliffordMinimalHypersurface m hm := rfl

@[simp] lemma cliffordSpectralGeometry_surf (m : ℕ) (hm : 2 ≤ m) :
    (cliffordSpectralGeometry m hm).surf = cliffordRiemannianIntegral m hm := rfl

@[simp] lemma cliffordSpectralGeometry_lamOne (m : ℕ) (hm : 2 ≤ m) :
    (cliffordSpectralGeometry m hm).lamOne = (m : ℝ) := rfl

/-- General pointwise spectral gap below `G.lamOne` on any `SmoothMinimalHypersurfaceSpectralGeometry m`:
no non-zero `C²` eigenfunction exists at any `0 < λ < G.lamOne`. -/
theorem SmoothMinimalHypersurfaceSpectralGeometry.no_nonzero_eigenfunction_below_lamOne {m : ℕ}
    (G : SmoothMinimalHypersurfaceSpectralGeometry m)
    (f : TwiceDiffAmbientFunction (m + 2)) {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_lt : lam < G.lamOne)
    (hEigen : ∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → G.S.Phi.val x = 0 →
      minimalSurfaceLaplaceBeltrami G.S.Phi f x + lam * f.val x = 0) :
    ∀ p : G.S.carrier, f.val p.1 = 0 := by
  have hgr1 := derived_green_first_identity G (ambientConstOneFunction (m + 2)) f
  dsimp only at hgr1
  have hgrad1_zero : ∀ p : G.S.carrier,
      (∑ i : Fin (m + 2),
        tangentialGradVec G.S.Phi (ambientConstOneFunction (m + 2)) p.1 i *
          tangentialGradVec G.S.Phi f p.1 i) = 0 := by
    intro p
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have hz : tangentialGradVec G.S.Phi (ambientConstOneFunction (m + 2)) p.1 i = 0 := by
      unfold tangentialGradVec ambientConstOneFunction; simp
    rw [hz, zero_mul]
  have hlap_eq : ∀ p : G.S.carrier,
      (ambientConstOneFunction (m + 2)).val p.1 * minimalSurfaceLaplaceBeltrami G.S.Phi f p.1 =
        (-lam) * f.val p.1 := by
    intro p
    have he := hEigen p.1 p.2.1 p.2.2
    have h1 : (ambientConstOneFunction (m + 2)).val p.1 = 1 := rfl
    rw [h1, one_mul]; linarith
  have hf_c : Continuous (fun p : G.S.carrier => f.val p.1) := cont_carrier_val G.S f
  rw [G.surf.eval_congr _ (pcont_const 0) hgrad1_zero, G.surf.map_zero, zero_add,
    G.surf.eval_congr _ (cont_const_mul (-lam) hf_c) hlap_eq,
    G.surf.map_const_mul (-lam) _ hf_c (hcf := cont_const_mul (-lam) hf_c)] at hgr1
  have hmean : G.surf.eval (fun p : G.S.carrier => f.val p.1) hf_c = 0 :=
    (mul_eq_zero.mp hgr1).resolve_left (by linarith)
  have hf_c1 : HasContPartialsOn (regularOpenSet G.S.Phi) f.val f.grad :=
    { grad_contOn := fun i => ((continuous_apply i).comp f.grad_continuous).continuousOn
      hasDerivAt_line := fun y _ u => f.hasDerivAt_val y u }
  have hmean' :
      G.surf.eval (fun p : G.S.carrier => f.val p.1)
        (continuous_on_carrier_of_regularOpenSet G.S f.continuous_val.continuousOn) = 0 := by
    rw [G.surf.eval_congr _ hf_c (fun _ => rfl)]; exact hmean
  have hrr := G.hRayleighRitz f.val f.grad f.continuous_val.continuousOn hf_c1 hmean'
  have hen := (derived_eigenfunction_energy_and_coord_orthogonality G f hEigen).1
  have hL_eq :
      G.surf.eval (fun p : G.S.carrier => (f.val p.1) ^ 2)
        (cont_sq (continuous_on_carrier_of_regularOpenSet G.S f.continuous_val.continuousOn)) =
      G.surf.eval (fun p : G.S.carrier => (f.val p.1) ^ 2) (cont_sq hf_c) :=
    G.surf.eval_congr _ _ (fun _ => rfl)
  have hR_eq :
      G.surf.eval
        (fun p : G.S.carrier =>
          vecNormSq (fun i => ∑ j : Fin (m + 2),
            tangentialProjectorEntry G.S.Phi p.1 i j * f.grad p.1 j))
        (continuous_tangentialGradNormSq_on_carrier G.S hf_c1) =
      lam * G.surf.eval (fun p : G.S.carrier => (f.val p.1) ^ 2) (cont_sq hf_c) := by
    rw [← hen]
    exact G.surf.eval_congr _ _ (fun _ => rfl)
  rw [hL_eq, hR_eq] at hrr
  intro p
  by_contra hp_ne
  have hpos := G.sq_integral_pos_of_exists_ne_zero hf_c ⟨p, hp_ne⟩
  nlinarith

/-- **Unconditional Clifford Theorem 1 — Exact First Eigenvalue `λ₁(Σ_{1, m-1}) = m` (`∀ m ≥ 2`)**:
1. **No eigenvalue in `(0, m)`**: Every `C²` eigenfunction `f` on `Σ_{1, m-1}` at any `0 < λ < m`
   vanishes identically at every point of `Σ_{1, m-1}`.
2. **Exact attainment at `λ = m`**: Every ambient coordinate function `x_a` (`a : Fin (m + 2)`) is a
   `C³` eigenfunction at `λ = m` with strictly positive `L²` norm on `Σ_{1, m-1}` (with respect to
   the true Riemannian surface measure `cliffordRiemannianIntegral m hm`). -/
theorem clifford_true_first_eigenvalue_eq_m {m : ℕ} (hm : 2 ≤ m) :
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
        (cont_sq (cont_carrier_val (cliffordMinimalHypersurface m hm) (ambientCoordFunction a)))) := by
  refine ⟨?_, ?_⟩
  · intro f lam hlam_pos hlam_lt hEigen
    have hlt' : lam < (cliffordSpectralGeometry m hm).lamOne := by
      rw [cliffordSpectralGeometry_lamOne]; exact hlam_lt
    exact (cliffordSpectralGeometry m hm).no_nonzero_eigenfunction_below_lamOne
      f hlam_pos hlt' hEigen
  · intro a
    refine ⟨takahashi_coordinate_eigenvalue_identity (cliffordDefiningFunction m) a, ?_⟩
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hr₁_pos : 0 < 1 / Real.sqrt (m : ℝ) := by positivity
    have hr₂_pos : 0 < Real.sqrt (((m : ℝ) - 1) / (m : ℝ)) :=
      Real.sqrt_pos.mpr (by positivity)
    refine cliffordRiemannianIntegral_pos_of_pos_at hm
      (cont_sq (cont_carrier_val (cliffordMinimalHypersurface m hm) (ambientCoordFunction a)))
      (fun _ => sq_nonneg _) ?_
    by_cases ha : a.1 < 2
    · let ξa : UnitSphere 1 :=
        if a.1 = 0 then circleParam 0 else circleParam (Real.pi / 2)
      let η0 : UnitSphere (m - 2 + 1) := unitSphereNorthPole (m - 2 + 1)
      refine ⟨cliffordProdEmbed m hm ξa η0, sq_pos_of_ne_zero ?_⟩
      have ha_eq : a = ⟨(⟨a.1, ha⟩ : Fin 2).1, fin_lt2_lt_add2 (⟨a.1, ha⟩ : Fin 2).2⟩ := Fin.ext rfl
      change cliffordProdVec m hm ξa.1 η0.1 a ≠ 0
      rw [ha_eq, cliffordProdVec_fst]
      refine mul_ne_zero (ne_of_gt hr₁_pos) ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha0 | ha1
      · have h0 : a.1 = 0 := by omega
        have hf0 : (⟨a.1, ha⟩ : Fin 2) = 0 := Fin.ext h0
        rw [hf0]; dsimp [ξa]; simp [h0, circleParam]
      · have hf1 : (⟨a.1, ha⟩ : Fin 2) = 1 := Fin.ext ha1
        have hne0 : a.1 ≠ 0 := by omega
        rw [hf1]; dsimp [ξa]; simp [hne0, circleParam]
    · let j : Fin (m - 2 + 2) := ⟨a.1 - 2, fin_sub2_lt a ha⟩
      let ηj : UnitSphere (m - 2 + 1) :=
        ⟨fun b => if b = j then 1 else 0, by
          unfold vecNormSq
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
          have hoff : ∑ b ∈ Finset.univ.erase j, (if b = j then (1 : ℝ) else 0) ^ 2 = 0 :=
            Finset.sum_eq_zero (fun b hb => by simp [Finset.ne_of_mem_erase hb])
          rw [hoff, add_zero]; simp⟩
      refine ⟨cliffordProdEmbed m hm (circleParam 0) ηj, sq_pos_of_ne_zero ?_⟩
      have ha_eq : a = ⟨j.1 + 2, by omega⟩ := by apply Fin.ext; dsimp [j]; omega
      change cliffordProdVec m hm (circleParam 0).1 ηj.1 a ≠ 0
      rw [ha_eq, cliffordProdVec_snd]
      refine mul_ne_zero (ne_of_gt hr₂_pos) ?_
      dsimp [ηj]; simp

/-- **Unconditional Clifford Theorem 2 — Pointwise First-Eigenspace Multiplicity Rigidity on
`Σ_{1, m-1}` (`∀ m ≥ 3`)**:
Every `C³` eigenfunction `f` at eigenvalue `m` (`Δ_Σ f + m f = 0`) on `Σ_{1, m-1}` that is `L²`-orthogonal
to the `(m + 2)` ambient coordinate functions `x_0, ..., x_{m+1}` with respect to the true Riemannian
surface measure `cliffordRiemannianIntegral m` vanishes **pointwise** at every point of `Σ_{1, m-1}`. -/
theorem clifford_unconditional_first_eigenspace_rigidity {m : ℕ} (hm : 3 ≤ m)
    (f : ThriceDiffAmbientFunction (m + 2))
    (hEigen : ∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → (cliffordDefiningFunction m).val x = 0 →
      minimalSurfaceLaplaceBeltrami (cliffordDefiningFunction m) f.toTwiceDiffAmbientFunction x +
        (m : ℝ) * f.toTwiceDiffAmbientFunction.val x = 0)
    (hOrth : ∀ i : Fin (m + 2),
      (cliffordRiemannianIntegral m (by omega)).eval
        (fun p => f.toTwiceDiffAmbientFunction.val p.1 * p.1 i)
        (cont_mul
          (cont_carrier_val (cliffordMinimalHypersurface m (by omega)) f.toTwiceDiffAmbientFunction)
          (cont_carrier_coord (cliffordMinimalHypersurface m (by omega)) i)) = 0) :
    ∀ p : (cliffordMinimalHypersurface m (by omega)).carrier,
      f.toTwiceDiffAmbientFunction.val p.1 = 0 := by
  have hm2 : 2 ≤ m := by omega
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let km : ℝ := Real.sqrt ((m : ℝ) - 1)
  let kp : ℝ := 1 / Real.sqrt ((m : ℝ) - 1)
  have hkm : 0 ≤ km := Real.sqrt_nonneg _
  have hkp : 0 ≤ kp := by dsimp [kp]; positivity
  have hCW : (m : ℝ) / 2 < (cliffordSpectralGeometry m hm2).lamOne := by
    rw [cliffordSpectralGeometry_lamOne]; linarith
  have hprof := (clifford_profiles_strictly_inside_asymmetric_pinching hm).1 1 le_rfl (by omega)
  simp only [Nat.cast_one] at hprof
  have hkm_eq : Real.sqrt (((m : ℝ) - 1) / 1) = km := by dsimp [km]; ring_nf
  have hkp_eq : Real.sqrt (1 / ((m : ℝ) - 1)) = kp := by
    dsimp [kp]; rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [hkm_eq, hkp_eq] at hprof
  have hPinch : asymmetricRWBound m ((m : ℝ) / 2) km kp ≤ (m : ℝ) :=
    le_of_lt (lt_of_le_of_lt hprof.1 hprof.2)
  have hrig :=
    (asymmetric_variableCurvature_yau_pinching (cliffordSpectralGeometry m hm2) hkm hkp hCW hPinch
      (fun _ hx1 hx0 u => (clifford_shapeOperator_asymmetric_bounds hm2 hx1 hx0 u).1)
      (fun _ hx1 hx0 u => (clifford_shapeOperator_asymmetric_bounds hm2 hx1 hx0 u).2)).2
  exact hrig (cliffordSpectralGeometry_lamOne m hm2) f hEigen hOrth

/-- **Unconditional Clifford Theorem 3 — Linear Higher-Eigenvalue Growth & Explicit `λ = 2 m`
Higher Eigenfunction on `Σ_{1, m-1}` (`∀ m ≥ 2`)**:
1. Every non-zero `C³` eigenfunction `f` on `Σ_{1, m-1}` (`Δ_Σ f + λ f = 0`, `λ ≥ m`) orthogonal to
   the coordinate space `V_X` satisfies `(3 / 2) m + 1 ≤ λ` (strictly `(3 / 2) m + 1 < λ` for `m ≥ 3`),
   and `(7 m² - 4 m - 4) / (4 (m - 1)) ≤ λ` when also orthogonal to `V_ν`.
2. Explicitly, `q = cliffordQuadFunction3 m hm` (`q(x) = x_0 x_2`) is a `C³` eigenfunction on
   `Σ_{1, m-1}` at `λ = 2 m`, strictly `L²`-positive under `cliffordRiemannianIntegral m hm`, and
   `L²`-orthogonal to all `(m + 2)` coordinate functions `x_0, ..., x_{m+1}`. -/
theorem clifford_unconditional_higher_eigenvalue_bound_and_witness {m : ℕ} (hm : 2 ≤ m) :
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
            (cont_carrier_coord (cliffordMinimalHypersurface m hm) i)) = 0)) := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  refine ⟨?_, ?_⟩
  · intro f lam hlam_ge hEigen ⟨p₀, hp₀⟩ hOrthX
    have hPos :
        0 < (cliffordSpectralGeometry m hm).surf.eval
          (fun p => (f.toTwiceDiffAmbientFunction.val p.1) ^ 2)
          (cont_sq (cont_carrier_val (cliffordSpectralGeometry m hm).S f.toTwiceDiffAmbientFunction)) :=
      cliffordRiemannianIntegral_pos_of_pos_at hm
        (cont_sq (cont_carrier_val (cliffordMinimalHypersurface m hm) f.toTwiceDiffAmbientFunction))
        (fun _ => sq_nonneg _) ⟨p₀, sq_pos_of_ne_zero hp₀⟩
    exact asymmetric_higher_eigenvalue_linear_growth (cliffordSpectralGeometry m hm)
      (cliffordSpectralGeometry_lamOne m hm) f hlam_ge hEigen hPos hOrthX
      (fun _ hx1 hx0 u => (clifford_shapeOperator_asymmetric_bounds hm hx1 hx0 u).1)
      (fun _ hx1 hx0 u => (clifford_shapeOperator_asymmetric_bounds hm hx1 hx0 u).2)
  · refine ⟨fun _ hx1 hx0 => clifford_quadratic_eigenfunction hm hx1 hx0, ?_, ?_⟩
    · refine cliffordRiemannianIntegral_pos_of_pos_at hm
        (cont_sq (cont_carrier_val (cliffordMinimalHypersurface m hm)
          (cliffordQuadFunction3 m hm).toTwiceDiffAmbientFunction))
        (fun _ => sq_nonneg _)
        ⟨⟨cliffordBasepoint m, cliffordBasepoint_mem hm⟩, sq_pos_of_ne_zero ?_⟩
      change cliffordBasepoint m ⟨0, fin_const0_lt m⟩ * cliffordBasepoint m ⟨2, by omega⟩ ≠ 0
      unfold cliffordBasepoint
      dsimp only
      simp only [↓reduceIte, OfNat.ofNat_ne_zero]
      exact mul_ne_zero
        (ne_of_gt (by positivity))
        (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
    · have hne_2m : 2 * (m : ℝ) ≠ (m : ℝ) := by linarith
      exact (derived_eigenfunction_energy_and_coord_orthogonality
        (cliffordSpectralGeometry m hm) (cliffordQuadFunction m hm)
        (fun _ hx1 hx0 => clifford_quadratic_eigenfunction hm hx1 hx0)).2.2 hne_2m

end TruthMines.YauMinimalHypersurfaceEigenvalue
