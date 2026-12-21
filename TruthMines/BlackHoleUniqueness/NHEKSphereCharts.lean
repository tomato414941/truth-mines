module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import TruthMines.BlackHoleUniqueness.DistortedExtremalKerrPolarCharts

/-!
# Two-Chart `C^∞(S²)` NHEK Linearized Classification, First-Order Kerr Quotient & Nonlinear Jet Bridge

Upgrades the 4D linearized Near-Horizon Extremal Kerr (`nhekMetric4 a₀`) transverse spectral
classification from cylindrical `(y, φ)` profiles to genuine two-chart `C^∞(S²)` stereographic
tensor fields across both poles (`(X, Y) = (0, 0)`), resolves the first-order (`n = 1`) trace/Kerr
scale and radial-gauge quotient, and establishes the nonlinear-to-linear NHEK blowup bridge for
arbitrary smooth (`C^∞`, non-axisymmetric, non-analytic) stationary 4D pure-vacuum horizon collars:

1. **1-parameter vacuum family & nonlinear-to-linear blowup bridge
   (`linearizedRicci4_zero_of_family_diff`, `linearizedRicci4_lieDerivMetric4_eq_zero`)**:
   Whenever two smooth 1-parameter metric families `g₁(s) = g₂(s) + s^n Δ(s)` (`n ≥ 1`) share the
   same `s = 0` limit `g₀` (`det g₀(x) ≠ 0`) and satisfy `Ric(g₁(s))(x) = Ric(g₂(s))(x)` for small
   `s ≠ 0`, the leading difference `Δ(0)` solves `linearizedRicci4 g₀ (Δ 0) x = 0`. In particular,
   `linearizedRicci4 g₀ (lieDerivMetric4 X g₀) = 0` for every vacuum metric `g₀` and `C³` field `X`.
2. **Two-chart `C^∞(S²)` NHEK background, `n = 1` boosted Kerr mode (`τ₁ = 2 / a₀`), and radial-gauge
   diffeomorphism generator (`nhekStereoMetric4`, `nhekKerrFirstOrderS2Pert4`,
   `nhekFirstOrderGaugeS2Pert4`, `nhekSpin2EigenS2Pert4`)**:
   Constructs the global North/South stereographic NHEK vacuum horizon metrics, the exact boosted
   first-order extremal Kerr perturbation (matching Li–Lucietti eq. (78) with trace `2 / a₀`), the
   radial-gauge-preserving `S²` diffeomorphism family `X_f` shifting `τ₁` by
   `div_γ(Γ₀ grad_γ f) - ∂_φ f`, and the two-chart `C^∞(S²)` extensions of all `n ≥ 2` spin-2
   eigenmodes `(c₁, c₂) ∈ ℝ²`.
3. **Complete two-chart `C^∞(S²)` non-axisymmetric classification (`n = 1` & `n ≥ 2`, `iff`) and
   nonlinear smooth stationary vacuum collar first-difference theorem**:
   Without assuming axisymmetry or cylindrical `IsSmooth2D` pole hypotheses, classifies all
   two-chart `C^∞(S²)` weight-`n` transverse linearized vacuum modes and proves that the leading
   weight-`n` difference of any two smooth (`C^∞`, non-axisymmetric) stationary 4D pure-vacuum
   Gaussian-null horizon collars agreeing below weight `n` automatically lies in the `1`-dimensional
   boosted Kerr line at `n = 1` (under constant expansion trace) and in the axisymmetric `2`-dimensional
   spin-2 Legendre plane at every `n ≥ 2`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Polynomial Set Topology
open scoped ContDiff

namespace TruthMines.BlackHoleUniqueness

/-! ### 1. Local smooth clamping into `(-1, 1)` and 1-parameter vacuum family blowup bridge -/

/-- For every interior point `y₀ ∈ (-1, 1)`, there exists a globally `C^∞(ℝ)` map `ψ : ℝ → ℝ`
mapping all of `ℝ` into `(-1, 1)` and agreeing with `id` on an open neighborhood of `y₀`. -/
private lemma exists_smoothClamp_Ioo {y₀ : ℝ} (hy₀ : y₀ ∈ Ioo (-1 : ℝ) 1) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      (∀ y : ℝ, ψ y ∈ Ioo (-1 : ℝ) 1) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ y : ℝ, |y - y₀| < ε → ψ y = y) := by
  have habs : |y₀| < 1 := abs_lt.mpr hy₀
  let ε : ℝ := (1 - |y₀|) / 4
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  let b : ContDiffBump y₀ :=
    { rIn := ε
      rOut := 2 * ε
      rIn_pos := hε_pos
      rIn_lt_rOut := by linarith }
  let ψ : ℝ → ℝ := fun y => y₀ + b y * (y - y₀)
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    contDiff_const.add ((b.contDiff (n := (⊤ : ℕ∞))).mul (contDiff_id.sub contDiff_const))
  refine ⟨ψ, hψ_cd, ?_, ⟨ε, hε_pos, ?_⟩⟩
  · intro y
    by_cases hdist : dist y y₀ < b.rOut
    · have hy_abs : |y - y₀| < 2 * ε := by simpa [b, Real.dist_eq] using hdist
      have hb0 : 0 ≤ b y := b.nonneg
      have hb1 : b y ≤ 1 := b.le_one
      have hmul : |b y * (y - y₀)| ≤ |y - y₀| := by
        rw [abs_mul, abs_of_nonneg hb0]
        exact mul_le_of_le_one_left (abs_nonneg _) hb1
      have hψ_abs : |ψ y| < 1 := by
        calc
          |ψ y| = |y₀ + b y * (y - y₀)| := rfl
          _ ≤ |y₀| + |b y * (y - y₀)| := abs_add_le _ _
          _ ≤ |y₀| + |y - y₀| := by linarith
          _ < |y₀| + 2 * ε := by linarith
          _ < 1 := by dsimp [ε]; linarith
      exact abs_lt.mp hψ_abs
    · have hb_zero : b y = 0 := b.zero_of_le_dist (not_lt.mp hdist)
      simpa [ψ, hb_zero] using hy₀
  · intro y hy
    have hmem : y ∈ Metric.closedBall y₀ b.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq]
      exact le_of_lt hy
    have hb1 : b y = 1 := b.one_of_mem_closedBall hmem
    dsimp [ψ]
    rw [hb1]
    ring

/-- Scalar homogeneity `palatiniRicci4 g₀ (c • H) = c * palatiniRicci4 g₀ H` for `C²` fields. -/
lemma palatiniRicci4_smul_field {g₀ H : Sym2Field4} {Ω : Set Vec4} {x : Vec4}
    (hΩ : IsOpen Ω) (hx : x ∈ Ω)
    (hg₀ : ∀ a b : Fin 4, ContDiffOn ℝ 2 (fun z => g₀ z a b) Ω)
    (hH : ∀ a b : Fin 4, ContDiffOn ℝ 2 (fun z => H z a b) Ω)
    (hdet : (g₀ x).det ≠ 0) (c : ℝ) (μ ν : Fin 4) :
    palatiniRicci4 g₀ (fun z => c • H z) x μ ν = c * palatiniRicci4 g₀ H x μ ν := by
  have hg₀x : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun z => g₀ z a b) x :=
    fun a b => (hg₀ a b).contDiffAt (hΩ.mem_nhds hx)
  have hHx : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun z => H z a b) x :=
    fun a b => (hH a b).contDiffAt (hΩ.mem_nhds hx)
  have hkb : ∀ z ∈ Ω, ∀ a b d : Fin 4,
      koszulBracket4 (fun w => c • H w) z a b d = c * koszulBracket4 H z a b d := by
    intro z hz a b d
    have hHz : ∀ p q : Fin 4, DifferentiableAt ℝ (fun w => H w p q) z := fun p q =>
      ((hH p q).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)
    have hpd : ∀ u p q : Fin 4,
        pderiv4 u (fun w => (c • H w) p q) z = c * pderiv4 u (fun w => H w p q) z := by
      intro u p q
      have heq : (fun w => (c • H w) p q) = fun w => c * H w p q := rfl
      rw [heq]
      simpa using pderiv4_const_mul (hHz p q) c u
    unfold koszulBracket4
    rw [hpd a b d, hpd b a d, hpd d a b]
    ring
  have hlc : ∀ z ∈ Ω, ∀ σ a b : Fin 4,
      linearizedChristoffel4 g₀ (fun w => c • H w) z σ a b =
        c * linearizedChristoffel4 g₀ H z σ a b := by
    intro z hz σ a b
    unfold linearizedChristoffel4
    simp only [hkb z hz, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four]
    ring
  have hev : ∀ σ a b : Fin 4,
      (fun z => linearizedChristoffel4 g₀ (fun w => c • H w) z σ a b) =ᶠ[𝓝 x]
        fun z => c * linearizedChristoffel4 g₀ H z σ a b := by
    intro σ a b
    filter_upwards [hΩ.mem_nhds hx] with z hz
    exact hlc z hz σ a b
  unfold palatiniRicci4
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [pderiv4_eq_of_eventuallyEq (hev σ ν μ) σ,
      pderiv4_eq_of_eventuallyEq (hev σ σ μ) ν,
      pderiv4_const_mul (differentiableAt_linearizedChristoffel4 hg₀x hHx hdet σ ν μ) c σ,
      pderiv4_const_mul (differentiableAt_linearizedChristoffel4 hg₀x hHx hdet σ σ μ) c ν]
  simp only [hlc x hx, Fin.sum_univ_four]
  ring

/-- Addition linearity `palatiniRicci4 g₀ (H₁ + H₂) = palatiniRicci4 g₀ H₁ + palatiniRicci4 g₀ H₂`. -/
lemma palatiniRicci4_add {g₀ H₁ H₂ : Sym2Field4} {Ω : Set Vec4} {x : Vec4}
    (hΩ : IsOpen Ω) (hx : x ∈ Ω)
    (hg₀ : ∀ a b : Fin 4, ContDiffOn ℝ 2 (fun z => g₀ z a b) Ω)
    (hH₁ : ∀ a b : Fin 4, ContDiffOn ℝ 2 (fun z => H₁ z a b) Ω)
    (hH₂ : ∀ a b : Fin 4, ContDiffOn ℝ 2 (fun z => H₂ z a b) Ω)
    (hdet : (g₀ x).det ≠ 0) (μ ν : Fin 4) :
    palatiniRicci4 g₀ (fun w => H₁ w + H₂ w) x μ ν =
      palatiniRicci4 g₀ H₁ x μ ν + palatiniRicci4 g₀ H₂ x μ ν := by
  have hneg₂ : ∀ a b : Fin 4, ContDiffOn ℝ 2 (fun z => (-H₂ z) a b) Ω :=
    fun a b => (hH₂ a b).neg
  have h1 := palatiniRicci4_sub hΩ hx hg₀ hH₁ hneg₂ hdet μ ν
  have h2 := palatiniRicci4_smul_field hΩ hx hg₀ hH₂ hdet (-1 : ℝ) μ ν
  have heq_add : (fun w => H₁ w - -H₂ w) = fun w => H₁ w + H₂ w := by
    ext w a b; simp [sub_neg_eq_add]
  have heq_neg : (fun w => (-1 : ℝ) • H₂ w) = fun w => -H₂ w := by
    ext w a b; simp
  rw [heq_add] at h1
  rw [heq_neg] at h2
  linarith

/-- Spatial partial derivative of a jointly `C^∞` parameter-spacetime function `(s, z) ↦ F s z` on
`Ioo (-δ) δ ×ˢ Ω` is again jointly `C^∞` on `Ioo (-δ) δ ×ˢ Ω`. -/
private lemma contDiffOn_param_pderiv4 {F : ℝ → Vec4 → ℝ} {δ : ℝ} {Ω : Set Vec4}
    (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => F p.1 p.2) (Ioo (-δ) δ ×ˢ Ω))
    (α : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => pderiv4 α (F p.1) p.2) (Ioo (-δ) δ ×ˢ Ω) := by
  let U : Set (ℝ × Vec4) := Ioo (-δ) δ ×ˢ Ω
  have hU_open : IsOpen U := isOpen_Ioo.prod hΩ
  have hdf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (fun p : ℝ × Vec4 => F p.1 p.2)) U :=
    hF.fderiv_of_isOpen hU_open (by simp)
  have hclm : ContDiff ℝ (⊤ : ℕ∞)
      (fun L : (ℝ × Vec4) →L[ℝ] ℝ => L ((0 : ℝ), basisVec4 α)) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basisVec4 α)).contDiff
  refine (hclm.comp_contDiffOn hdf).congr fun ⟨s, z⟩ hsz => ?_
  dsimp only [Function.comp_apply, ContinuousLinearMap.apply_apply, pderiv4]
  have hd : DifferentiableAt ℝ (fun p : ℝ × Vec4 => F p.1 p.2) (s, z) :=
    (hF.contDiffAt (hU_open.mem_nhds hsz)).differentiableAt (by simp)
  have hslice := (hasFDerivAt_const (𝕜 := ℝ) s z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
  have hcomp := HasFDerivAt.comp z hd.hasFDerivAt hslice
  change fderiv ℝ ((fun p : ℝ × Vec4 => F p.1 p.2) ∘ fun w : Vec4 => (s, w)) z (basisVec4 α) = _
  rw [hcomp.fderiv]
  rfl

private lemma continuousAt_sum_fin4 {α : Type*} [TopologicalSpace α] {a : α}
    {f : Fin 4 → α → ℝ} (hf : ∀ i : Fin 4, ContinuousAt (f i) a) :
    ContinuousAt (fun y => ∑ i : Fin 4, f i y) a := by
  simp only [Fin.sum_univ_four]
  exact (((hf 0).fun_add (hf 1)).fun_add (hf 2)).fun_add (hf 3)

private lemma continuousAt_fst_comp {f : ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContinuousAt f p.1) : ContinuousAt (fun q : ℝ × ℝ => f q.1) p :=
  ContinuousAt.comp (g := f) (f := Prod.fst) hf continuousAt_fst

/-- Joint continuity at `(s, u) = (0, 0)` of `palatiniRicci4 (g₂ s + u • Δ s) (Δ s) x μ ν` for
jointly `C^∞` metric families `g₂, Δ` on `Ioo (-δ) δ ×ˢ Ω` with `det (g₂ 0 x) ≠ 0`. -/
private lemma continuousAt_param_palatiniRicci4
    {g₂ Δ : ℝ → Sym2Field4} {δ : ℝ} {Ω : Set Vec4} {x : Vec4}
    (hδ : 0 < δ) (hΩ : IsOpen Ω) (hx : x ∈ Ω)
    (hg₂ : ∀ a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => g₂ p.1 p.2 a b) (Ioo (-δ) δ ×ˢ Ω))
    (hΔ : ∀ a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Δ p.1 p.2 a b) (Ioo (-δ) δ ×ˢ Ω))
    (hdet₀ : (g₂ 0 x).det ≠ 0) (μ ν : Fin 4) :
    ContinuousAt
      (fun q : ℝ × ℝ =>
        palatiniRicci4 (fun z => g₂ q.1 z + q.2 • Δ q.1 z) (Δ q.1) x μ ν)
      (0, 0) := by
  let U : Set (ℝ × Vec4) := Ioo (-δ) δ ×ˢ Ω
  have hU_open : IsOpen U := isOpen_Ioo.prod hΩ
  have h0x_mem : ((0 : ℝ), x) ∈ U := ⟨⟨by linarith, hδ⟩, hx⟩
  -- Continuity in `s` at `0` of 0-, 1-, and 2-jets of `g₂ s` and `Δ s` at `x`:
  have hline0 : ContinuousAt (fun s : ℝ => (s, x)) 0 :=
    continuousAt_id.prodMk continuousAt_const
  have hg₂_0 : ∀ a b : Fin 4, ContinuousAt (fun s : ℝ => g₂ s x a b) 0 := fun a b =>
    ContinuousAt.comp (g := fun p : ℝ × Vec4 => g₂ p.1 p.2 a b) (f := fun s : ℝ => (s, x))
      ((hg₂ a b).continuousOn.continuousAt (hU_open.mem_nhds h0x_mem)) hline0
  have hΔ_0 : ∀ a b : Fin 4, ContinuousAt (fun s : ℝ => Δ s x a b) 0 := fun a b =>
    ContinuousAt.comp (g := fun p : ℝ × Vec4 => Δ p.1 p.2 a b) (f := fun s : ℝ => (s, x))
      ((hΔ a b).continuousOn.continuousAt (hU_open.mem_nhds h0x_mem)) hline0
  have hdg₂_cd : ∀ α a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => pderiv4 α (fun z => g₂ p.1 z a b) p.2) U :=
    fun α a b => contDiffOn_param_pderiv4 (F := fun s z => g₂ s z a b) hΩ (hg₂ a b) α
  have hdΔ_cd : ∀ α a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => pderiv4 α (fun z => Δ p.1 z a b) p.2) U :=
    fun α a b => contDiffOn_param_pderiv4 (F := fun s z => Δ s z a b) hΩ (hΔ a b) α
  have hg₂_1 : ∀ α a b : Fin 4,
      ContinuousAt (fun s : ℝ => pderiv4 α (fun z => g₂ s z a b) x) 0 := fun α a b =>
    ContinuousAt.comp (g := fun p : ℝ × Vec4 => pderiv4 α (fun z => g₂ p.1 z a b) p.2)
      (f := fun s : ℝ => (s, x))
      ((hdg₂_cd α a b).continuousOn.continuousAt (hU_open.mem_nhds h0x_mem)) hline0
  have hΔ_1 : ∀ α a b : Fin 4,
      ContinuousAt (fun s : ℝ => pderiv4 α (fun z => Δ s z a b) x) 0 := fun α a b =>
    ContinuousAt.comp (g := fun p : ℝ × Vec4 => pderiv4 α (fun z => Δ p.1 z a b) p.2)
      (f := fun s : ℝ => (s, x))
      ((hdΔ_cd α a b).continuousOn.continuousAt (hU_open.mem_nhds h0x_mem)) hline0
  have hg₂_2 : ∀ β α a b : Fin 4,
      ContinuousAt (fun s : ℝ => pderiv4 β (pderiv4 α (fun z => g₂ s z a b)) x) 0 :=
    fun β α a b =>
      ContinuousAt.comp
        (g := fun p : ℝ × Vec4 => pderiv4 β (pderiv4 α (fun z => g₂ p.1 z a b)) p.2)
        (f := fun s : ℝ => (s, x))
        ((contDiffOn_param_pderiv4
          (F := fun s z => pderiv4 α (fun w => g₂ s w a b) z) hΩ (hdg₂_cd α a b) β).continuousOn.continuousAt
          (hU_open.mem_nhds h0x_mem)) hline0
  have hΔ_2 : ∀ β α a b : Fin 4,
      ContinuousAt (fun s : ℝ => pderiv4 β (pderiv4 α (fun z => Δ s z a b)) x) 0 :=
    fun β α a b =>
      ContinuousAt.comp
        (g := fun p : ℝ × Vec4 => pderiv4 β (pderiv4 α (fun z => Δ p.1 z a b)) p.2)
        (f := fun s : ℝ => (s, x))
        ((contDiffOn_param_pderiv4
          (F := fun s z => pderiv4 α (fun w => Δ s w a b) z) hΩ (hdΔ_cd α a b) β).continuousOn.continuousAt
          (hU_open.mem_nhds h0x_mem)) hline0
  let p00 : ℝ × ℝ := (0, 0)
  let G : ℝ × ℝ → Sym2Field4 := fun q z => g₂ q.1 z + q.2 • Δ q.1 z
  have hG_0 : ∀ a b : Fin 4, ContinuousAt (fun q : ℝ × ℝ => G q x a b) p00 := fun a b => by
    dsimp only [G]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (continuousAt_fst_comp (p := p00) (hg₂_0 a b)).fun_add
      (continuousAt_snd.fun_mul (continuousAt_fst_comp (p := p00) (hΔ_0 a b)))
  have hG_mat_cont : ContinuousAt (fun q : ℝ × ℝ => G q x) p00 :=
    continuousAt_pi.mpr fun a => continuousAt_pi.mpr fun b => hG_0 a b
  have hG_det_cont : ContinuousAt (fun q : ℝ × ℝ => (G q x).det) p00 :=
    ContinuousAt.comp (g := Matrix.det) (f := fun q : ℝ × ℝ => G q x)
      (Continuous.matrix_det continuous_id).continuousAt hG_mat_cont
  have hG_det0 : (G p00 x).det ≠ 0 := by simpa [G, p00] using hdet₀
  have hG_inv : ∀ a b : Fin 4, ContinuousAt (fun q : ℝ × ℝ => (G q x)⁻¹ a b) p00 := by
    intro a b
    have hadj : Continuous (fun A : Matrix (Fin 4) (Fin 4) ℝ => A.adjugate a b) :=
      (continuous_apply b |>.comp (continuous_apply a)).comp
        (Continuous.matrix_adjugate continuous_id)
    have hev : (fun q : ℝ × ℝ => ((G q x).det)⁻¹ * (G q x).adjugate a b) =ᶠ[𝓝 p00]
        fun q : ℝ × ℝ => (G q x)⁻¹ a b := by
      filter_upwards [hG_det_cont.eventually_ne hG_det0] with q hq
      simp [Matrix.inv_def, Ring.inverse_of_isUnit (isUnit_iff_ne_zero.mpr hq)]
    exact ((hG_det_cont.inv₀ hG_det0).fun_mul
      (ContinuousAt.comp (g := fun A : Matrix (Fin 4) (Fin 4) ℝ => A.adjugate a b)
        (f := fun q : ℝ × ℝ => G q x) hadj.continuousAt hG_mat_cont)).congr hev
  have hs_mem : ∀ᶠ q : ℝ × ℝ in 𝓝 p00, q.1 ∈ Ioo (-δ) δ ∧ IsUnit (G q x).det := by
    have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 p00, q.1 ∈ Ioo (-δ) δ :=
      continuousAt_fst.eventually (Ioo_mem_nhds (by linarith) hδ)
    have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 p00, (G q x).det ≠ 0 :=
      hG_det_cont.eventually_ne hG_det0
    filter_upwards [h1, h2] with q hq1 hq2 using ⟨hq1, isUnit_iff_ne_zero.mpr hq2⟩
  -- Smoothness in `z ∈ Ω` for fixed `q` with `|q.1| < δ`:
  have hg₂_s_cd : ∀ {s : ℝ}, s ∈ Ioo (-δ) δ → ∀ a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g₂ s z a b) Ω := by
    intro s hs a b
    exact (hg₂ a b).comp (contDiffOn_const.prodMk contDiffOn_id) fun z hz => ⟨hs, hz⟩
  have hΔ_s_cd : ∀ {s : ℝ}, s ∈ Ioo (-δ) δ → ∀ a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Δ s z a b) Ω := by
    intro s hs a b
    exact (hΔ a b).comp (contDiffOn_const.prodMk contDiffOn_id) fun z hz => ⟨hs, hz⟩
  have hG_q_cd : ∀ {q : ℝ × ℝ}, q.1 ∈ Ioo (-δ) δ → ∀ a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => G q z a b) Ω := fun hq a b =>
    (hg₂_s_cd hq a b).add (contDiffOn_const.mul (hΔ_s_cd hq a b))
  have hG_1 : ∀ α a b : Fin 4,
      ContinuousAt (fun q : ℝ × ℝ => pderiv4 α (fun z => G q z a b) x) p00 := by
    intro α a b
    have hc : ContinuousAt
        (fun q : ℝ × ℝ =>
          pderiv4 α (fun z => g₂ q.1 z a b) x + q.2 * pderiv4 α (fun z => Δ q.1 z a b) x)
        p00 :=
      (continuousAt_fst_comp (p := p00) (hg₂_1 α a b)).fun_add
        (continuousAt_snd.fun_mul (continuousAt_fst_comp (p := p00) (hΔ_1 α a b)))
    refine hc.congr ?_
    filter_upwards [hs_mem] with q ⟨hq1, _⟩
    have hd1 : DifferentiableAt ℝ (fun z => g₂ q.1 z a b) x :=
      ((hg₂_s_cd hq1 a b).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (fun z => Δ q.1 z a b) x :=
      ((hΔ_s_cd hq1 a b).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
    dsimp only [G]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [pderiv4_add hd1 (hd2.const_mul q.2) α, pderiv4_const_mul hd2 q.2 α]
  have hG_2 : ∀ β α a b : Fin 4,
      ContinuousAt (fun q : ℝ × ℝ => pderiv4 β (pderiv4 α (fun z => G q z a b)) x) p00 := by
    intro β α a b
    have hc : ContinuousAt
        (fun q : ℝ × ℝ =>
          pderiv4 β (pderiv4 α (fun z => g₂ q.1 z a b)) x +
            q.2 * pderiv4 β (pderiv4 α (fun z => Δ q.1 z a b)) x)
        p00 :=
      (continuousAt_fst_comp (p := p00) (hg₂_2 β α a b)).fun_add
        (continuousAt_snd.fun_mul (continuousAt_fst_comp (p := p00) (hΔ_2 β α a b)))
    refine hc.congr ?_
    filter_upwards [hs_mem] with q ⟨hq1, _⟩
    have hev : (fun z => pderiv4 α (fun w => G q w a b) z) =ᶠ[𝓝 x]
        fun z => pderiv4 α (fun w => g₂ q.1 w a b) z + q.2 * pderiv4 α (fun w => Δ q.1 w a b) z := by
      filter_upwards [hΩ.mem_nhds hx] with z hz
      have hd1 : DifferentiableAt ℝ (fun w => g₂ q.1 w a b) z :=
        ((hg₂_s_cd hq1 a b).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ (fun w => Δ q.1 w a b) z :=
        ((hΔ_s_cd hq1 a b).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
      dsimp only [G]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [pderiv4_add hd1 (hd2.const_mul q.2) α, pderiv4_const_mul hd2 q.2 α]
    rw [pderiv4_eq_of_eventuallyEq hev β]
    have hdp1 : DifferentiableAt ℝ (pderiv4 α (fun w => g₂ q.1 w a b)) x :=
      ((contDiffOn_pderiv4_top α hΩ (hg₂_s_cd hq1 a b)).contDiffAt
        (hΩ.mem_nhds hx)).differentiableAt (by simp)
    have hdp2 : DifferentiableAt ℝ (pderiv4 α (fun w => Δ q.1 w a b)) x :=
      ((contDiffOn_pderiv4_top α hΩ (hΔ_s_cd hq1 a b)).contDiffAt
        (hΩ.mem_nhds hx)).differentiableAt (by simp)
    rw [pderiv4_add hdp1 (hdp2.const_mul q.2) β, pderiv4_const_mul hdp2 q.2 β]
  -- Continuity of Koszul brackets and their derivatives:
  have hKB_G : ∀ a b d : Fin 4,
      ContinuousAt (fun q : ℝ × ℝ => koszulBracket4 (G q) x a b d) p00 := fun a b d => by
    unfold koszulBracket4
    exact ((hG_1 a b d).fun_add (hG_1 b a d)).fun_sub (hG_1 d a b)
  have hKB_Δ : ∀ a b d : Fin 4,
      ContinuousAt (fun q : ℝ × ℝ => koszulBracket4 (Δ q.1) x a b d) p00 := fun a b d => by
    unfold koszulBracket4
    exact ((continuousAt_fst_comp (p := p00) (hΔ_1 a b d)).fun_add
      (continuousAt_fst_comp (p := p00) (hΔ_1 b a d))).fun_sub
      (continuousAt_fst_comp (p := p00) (hΔ_1 d a b))
  have hdKB_G : ∀ γ a b d : Fin 4,
      ContinuousAt (fun q : ℝ × ℝ => pderiv4 γ (fun z => koszulBracket4 (G q) z a b d) x)
        p00 := by
    intro γ a b d
    have hc : ContinuousAt
        (fun q : ℝ × ℝ =>
          pderiv4 γ (pderiv4 a (fun z => G q z b d)) x +
          pderiv4 γ (pderiv4 b (fun z => G q z a d)) x -
          pderiv4 γ (pderiv4 d (fun z => G q z a b)) x) p00 :=
      ((hG_2 γ a b d).fun_add (hG_2 γ b a d)).fun_sub (hG_2 γ d a b)
    refine hc.congr ?_
    filter_upwards [hs_mem] with q ⟨hq1, _⟩
    have hd_ab : ∀ u p r : Fin 4, DifferentiableAt ℝ (pderiv4 u (fun z => G q z p r)) x :=
      fun u p r =>
        ((contDiffOn_pderiv4_top u hΩ (hG_q_cd hq1 p r)).contDiffAt
          (hΩ.mem_nhds hx)).differentiableAt (by simp)
    unfold koszulBracket4
    rw [pderiv4_sub ((hd_ab a b d).fun_add (hd_ab b a d)) (hd_ab d a b) γ,
        pderiv4_add (hd_ab a b d) (hd_ab b a d) γ]
  have hdKB_Δ : ∀ γ a b d : Fin 4,
      ContinuousAt (fun q : ℝ × ℝ => pderiv4 γ (fun z => koszulBracket4 (Δ q.1) z a b d) x)
        p00 := by
    intro γ a b d
    have hc : ContinuousAt
        (fun q : ℝ × ℝ =>
          pderiv4 γ (pderiv4 a (fun z => Δ q.1 z b d)) x +
          pderiv4 γ (pderiv4 b (fun z => Δ q.1 z a d)) x -
          pderiv4 γ (pderiv4 d (fun z => Δ q.1 z a b)) x) p00 :=
      ((continuousAt_fst_comp (p := p00) (hΔ_2 γ a b d)).fun_add
        (continuousAt_fst_comp (p := p00) (hΔ_2 γ b a d))).fun_sub
        (continuousAt_fst_comp (p := p00) (hΔ_2 γ d a b))
    refine hc.congr ?_
    filter_upwards [hs_mem] with q ⟨hq1, _⟩
    have hd_ab : ∀ u p r : Fin 4, DifferentiableAt ℝ (pderiv4 u (fun z => Δ q.1 z p r)) x :=
      fun u p r =>
        ((contDiffOn_pderiv4_top u hΩ (hΔ_s_cd hq1 p r)).contDiffAt
          (hΩ.mem_nhds hx)).differentiableAt (by simp)
    unfold koszulBracket4
    rw [pderiv4_sub ((hd_ab a b d).fun_add (hd_ab b a d)) (hd_ab d a b) γ,
        pderiv4_add (hd_ab a b d) (hd_ab b a d) γ]
  have hdG_inv : ∀ γ i j : Fin 4,
      ContinuousAt (fun q : ℝ × ℝ => pderiv4 γ (fun z => (G q z)⁻¹ i j) x) p00 := by
    intro γ i j
    have hc : ContinuousAt
        (fun q : ℝ × ℝ =>
          - ∑ r : Fin 4, ∑ l : Fin 4,
              (G q x)⁻¹ i r * pderiv4 γ (fun z => G q z r l) x * (G q x)⁻¹ l j)
        p00 :=
      (continuousAt_sum_fin4 fun r => continuousAt_sum_fin4 fun l =>
        ((hG_inv i r).fun_mul (hG_1 γ r l)).fun_mul (hG_inv l j)).fun_neg
    refine hc.congr ?_
    filter_upwards [hs_mem] with q ⟨hq1, huG⟩
    have hGd : ∀ r l : Fin 4, DifferentiableAt ℝ (fun z => G q z r l) x := fun r l =>
      ((hG_q_cd hq1 r l).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
    exact (pderiv4_matrix_inv_entry4 huG hGd γ i j).symm
  -- Continuity of `christoffel4 (G q)` and `linearizedChristoffel4 (G q) (Δ q.1)` + 1st derivs:
  have hChris : ∀ σ a b : Fin 4,
      ContinuousAt (fun q : ℝ × ℝ => christoffel4 (G q) x σ a b) p00 := fun σ a b => by
    unfold christoffel4
    exact continuousAt_const.fun_mul
      (continuousAt_sum_fin4 fun ρ => (hG_inv σ ρ).fun_mul (hKB_G a b ρ))
  have hLinChris : ∀ σ a b : Fin 4,
      ContinuousAt (fun q : ℝ × ℝ => linearizedChristoffel4 (G q) (Δ q.1) x σ a b) p00 :=
    fun σ a b => by
      unfold linearizedChristoffel4
      refine (continuousAt_const.fun_mul
        (continuousAt_sum_fin4 fun ρ => (hG_inv σ ρ).fun_mul (hKB_Δ a b ρ))).fun_sub ?_
      refine continuousAt_const.fun_mul (continuousAt_sum_fin4 fun ρ => ?_)
      exact (continuousAt_sum_fin4 fun r => continuousAt_sum_fin4 fun l =>
        ((hG_inv σ r).fun_mul (continuousAt_fst_comp (p := p00) (hΔ_0 r l))).fun_mul
          (hG_inv l ρ)).fun_mul (hKB_G a b ρ)
  have hdLinChris : ∀ γ σ a b : Fin 4,
      ContinuousAt
        (fun q : ℝ × ℝ => pderiv4 γ (fun z => linearizedChristoffel4 (G q) (Δ q.1) z σ a b) x)
        p00 := by
    intro γ σ a b
    let Term : ℝ × ℝ → ℝ := fun q =>
      (1 / 2 : ℝ) * (∑ ρ : Fin 4,
        (pderiv4 γ (fun z => (G q z)⁻¹ σ ρ) x * koszulBracket4 (Δ q.1) x a b ρ +
         (G q x)⁻¹ σ ρ * pderiv4 γ (fun z => koszulBracket4 (Δ q.1) z a b ρ) x)) -
      (1 / 2 : ℝ) * (∑ ρ : Fin 4,
        ((∑ r : Fin 4, ∑ l : Fin 4,
            ((pderiv4 γ (fun z => (G q z)⁻¹ σ r) x * Δ q.1 x r l +
              (G q x)⁻¹ σ r * pderiv4 γ (fun z => Δ q.1 z r l) x) * (G q x)⁻¹ l ρ +
             ((G q x)⁻¹ σ r * Δ q.1 x r l) * pderiv4 γ (fun z => (G q z)⁻¹ l ρ) x)) *
          koszulBracket4 (G q) x a b ρ +
         (∑ r : Fin 4, ∑ l : Fin 4, (G q x)⁻¹ σ r * Δ q.1 x r l * (G q x)⁻¹ l ρ) *
          pderiv4 γ (fun z => koszulBracket4 (G q) z a b ρ) x))
    have hc : ContinuousAt Term p00 := by
      dsimp only [Term]
      refine (continuousAt_const.fun_mul (continuousAt_sum_fin4 fun ρ =>
        ((hdG_inv γ σ ρ).fun_mul (hKB_Δ a b ρ)).fun_add
          ((hG_inv σ ρ).fun_mul (hdKB_Δ γ a b ρ)))).fun_sub ?_
      refine continuousAt_const.fun_mul (continuousAt_sum_fin4 fun ρ => ?_)
      refine ((continuousAt_sum_fin4 fun r => continuousAt_sum_fin4 fun l =>
        ((((hdG_inv γ σ r).fun_mul (continuousAt_fst_comp (p := p00) (hΔ_0 r l))).fun_add
          ((hG_inv σ r).fun_mul
            (continuousAt_fst_comp (p := p00) (hΔ_1 γ r l)))).fun_mul (hG_inv l ρ)).fun_add
          (((hG_inv σ r).fun_mul (continuousAt_fst_comp (p := p00) (hΔ_0 r l))).fun_mul
            (hdG_inv γ l ρ))).fun_mul (hKB_G a b ρ)).fun_add ?_
      exact (continuousAt_sum_fin4 fun r => continuousAt_sum_fin4 fun l =>
        ((hG_inv σ r).fun_mul (continuousAt_fst_comp (p := p00) (hΔ_0 r l))).fun_mul
          (hG_inv l ρ)).fun_mul (hdKB_G γ a b ρ)
    refine hc.congr ?_
    filter_upwards [hs_mem] with q ⟨hq1, huG⟩
    have hGx2 : ∀ p r : Fin 4, ContDiffAt ℝ 2 (fun z => G q z p r) x := fun p r =>
      ((hG_q_cd hq1 p r).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt (hΩ.mem_nhds hx)
    have hΔx2 : ∀ p r : Fin 4, ContDiffAt ℝ 2 (fun z => Δ q.1 z p r) x := fun p r =>
      ((hΔ_s_cd hq1 p r).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt (hΩ.mem_nhds hx)
    have hGd : ∀ p r : Fin 4, DifferentiableAt ℝ (fun z => G q z p r) x := fun p r =>
      (hGx2 p r).differentiableAt (by norm_num)
    have hΔd : ∀ p r : Fin 4, DifferentiableAt ℝ (fun z => Δ q.1 z p r) x := fun p r =>
      (hΔx2 p r).differentiableAt (by norm_num)
    have hinv_d : ∀ i j : Fin 4, DifferentiableAt ℝ (fun z => (G q z)⁻¹ i j) x :=
      fun i j => differentiableAt_matrix_inv_entry4 hGd huG i j
    have hkbG_d : ∀ d : Fin 4, DifferentiableAt ℝ (fun z => koszulBracket4 (G q) z a b d) x :=
      fun d => differentiableAt_koszulBracket4 hGx2 a b d
    have hkbΔ_d : ∀ d : Fin 4, DifferentiableAt ℝ (fun z => koszulBracket4 (Δ q.1) z a b d) x :=
      fun d => differentiableAt_koszulBracket4 hΔx2 a b d
    have hA_d : DifferentiableAt ℝ
        (fun z => ∑ ρ : Fin 4, (G q z)⁻¹ σ ρ * koszulBracket4 (Δ q.1) z a b ρ) x :=
      DifferentiableAt.fun_sum fun ρ _ => (hinv_d σ ρ).fun_mul (hkbΔ_d ρ)
    have hP_d : ∀ ρ : Fin 4, DifferentiableAt ℝ
        (fun z => ∑ r : Fin 4, ∑ l : Fin 4, (G q z)⁻¹ σ r * Δ q.1 z r l * (G q z)⁻¹ l ρ) x :=
      fun ρ => DifferentiableAt.fun_sum fun r _ => DifferentiableAt.fun_sum fun l _ =>
        ((hinv_d σ r).fun_mul (hΔd r l)).fun_mul (hinv_d l ρ)
    have hB_d : DifferentiableAt ℝ
        (fun z => ∑ ρ : Fin 4,
          (∑ r : Fin 4, ∑ l : Fin 4, (G q z)⁻¹ σ r * Δ q.1 z r l * (G q z)⁻¹ l ρ) *
            koszulBracket4 (G q) z a b ρ) x :=
      DifferentiableAt.fun_sum fun ρ _ => (hP_d ρ).fun_mul (hkbG_d ρ)
    symm
    unfold linearizedChristoffel4
    rw [pderiv4_sub (hA_d.const_mul _) (hB_d.const_mul _) γ,
        pderiv4_const_mul hA_d _ γ, pderiv4_const_mul hB_d _ γ]
    dsimp only [Term]
    congr 1
    · congr 1
      rw [pderiv4_sum univ (fun ρ _ => (hinv_d σ ρ).fun_mul (hkbΔ_d ρ)) γ]
      refine Finset.sum_congr rfl fun ρ _ => pderiv4_mul (hinv_d σ ρ) (hkbΔ_d ρ) γ
    · congr 1
      rw [pderiv4_sum univ (fun ρ _ => (hP_d ρ).fun_mul (hkbG_d ρ)) γ]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [pderiv4_mul (hP_d ρ) (hkbG_d ρ) γ]
      congr 2
      rw [pderiv4_sum univ (fun r _ => DifferentiableAt.fun_sum fun l _ =>
        ((hinv_d σ r).fun_mul (hΔd r l)).fun_mul (hinv_d l ρ)) γ]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [pderiv4_sum univ (fun l _ => ((hinv_d σ r).fun_mul (hΔd r l)).fun_mul (hinv_d l ρ)) γ]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [pderiv4_mul ((hinv_d σ r).fun_mul (hΔd r l)) (hinv_d l ρ) γ,
          pderiv4_mul (hinv_d σ r) (hΔd r l) γ]
  unfold palatiniRicci4
  refine continuousAt_sum_fin4 fun σ => ?_
  refine (((hdLinChris σ σ ν μ).fun_sub (hdLinChris ν σ σ μ)).fun_add ?_)
  refine continuousAt_sum_fin4 fun lam => ?_
  exact (((((hLinChris σ σ lam).fun_mul (hChris lam ν μ)).fun_add
    ((hChris σ σ lam).fun_mul (hLinChris lam ν μ))).fun_sub
    ((hLinChris σ ν lam).fun_mul (hChris lam σ μ))).fun_sub
    ((hChris σ ν lam).fun_mul (hLinChris lam σ μ)))

/-- **General 1-Parameter Vacuum Family & Nonlinear-to-Linear Blowup Theorem**:
If two jointly `C^∞` 1-parameter metric families `g₁(s) = g₂(s) + s^n • Δ(s)` (`n ≥ 1`) on
`(-δ, δ) × Ω` satisfy `det(g₂ 0 x) ≠ 0` and `ricci4 (g₁ s) x μ ν = ricci4 (g₂ s) x μ ν` for all
`s ∈ (-δ, δ) \ {0}`, then the leading difference `Δ 0` satisfies
`linearizedRicci4 (g₂ 0) (Δ 0) x μ ν = 0`. -/
theorem linearizedRicci4_zero_of_family_diff
    {g₂ Δ : ℝ → Sym2Field4} {δ : ℝ} {Ω : Set Vec4} {x : Vec4} {n : ℕ}
    (hδ : 0 < δ) (hn : 1 ≤ n) (hΩ : IsOpen Ω) (hx : x ∈ Ω)
    (hg₂ : ∀ a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => g₂ p.1 p.2 a b) (Ioo (-δ) δ ×ˢ Ω))
    (hΔ : ∀ a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Δ p.1 p.2 a b) (Ioo (-δ) δ ×ˢ Ω))
    (hdet₀ : (g₂ 0 x).det ≠ 0)
    (hric : ∀ s ∈ Ioo (-δ) δ, s ≠ 0 →
      ∀ μ ν : Fin 4, ricci4 (fun z => g₂ s z + (s ^ n) • Δ s z) x μ ν = ricci4 (g₂ s) x μ ν) :
    ∀ μ ν : Fin 4, linearizedRicci4 (g₂ 0) (Δ 0) x μ ν = 0 := by
  intro μ ν
  let F : ℝ × ℝ → ℝ := fun q =>
    palatiniRicci4 (fun z => g₂ q.1 z + q.2 • Δ q.1 z) (Δ q.1) x μ ν
  have hF_cont : ContinuousAt F (0, 0) :=
    continuousAt_param_palatiniRicci4 hδ hΩ hx hg₂ hΔ hdet₀ μ ν
  -- Choose `δ₁ ∈ (0, min δ 1)` so `det(g₂ s x + u • Δ s x) ≠ 0` whenever `|s| < δ₁` and `|u| < δ₁`:
  let Gdet : ℝ × ℝ → ℝ := fun q => (g₂ q.1 x + q.2 • Δ q.1 x).det
  have hGdet_cont : ContinuousAt Gdet (0, 0) := by
    let p00 : ℝ × ℝ := (0, 0)
    let U : Set (ℝ × Vec4) := Ioo (-δ) δ ×ˢ Ω
    have hU_open : IsOpen U := isOpen_Ioo.prod hΩ
    have h0x : ((0 : ℝ), x) ∈ U := ⟨⟨by linarith, hδ⟩, hx⟩
    have hline0 : ContinuousAt (fun s : ℝ => (s, x)) 0 :=
      continuousAt_id.prodMk continuousAt_const
    have hg0 : ∀ a b : Fin 4, ContinuousAt (fun s : ℝ => g₂ s x a b) 0 := fun a b =>
      ContinuousAt.comp (g := fun p : ℝ × Vec4 => g₂ p.1 p.2 a b) (f := fun s : ℝ => (s, x))
        ((hg₂ a b).continuousOn.continuousAt (hU_open.mem_nhds h0x)) hline0
    have hΔ0 : ∀ a b : Fin 4, ContinuousAt (fun s : ℝ => Δ s x a b) 0 := fun a b =>
      ContinuousAt.comp (g := fun p : ℝ × Vec4 => Δ p.1 p.2 a b) (f := fun s : ℝ => (s, x))
        ((hΔ a b).continuousOn.continuousAt (hU_open.mem_nhds h0x)) hline0
    have hM : ContinuousAt (fun q : ℝ × ℝ => g₂ q.1 x + q.2 • Δ q.1 x) p00 :=
      continuousAt_pi.mpr fun a => continuousAt_pi.mpr fun b => by
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        exact (continuousAt_fst_comp (p := p00) (hg0 a b)).fun_add
          (continuousAt_snd.fun_mul (continuousAt_fst_comp (p := p00) (hΔ0 a b)))
    exact ContinuousAt.comp (g := Matrix.det)
      (f := fun q : ℝ × ℝ => g₂ q.1 x + q.2 • Δ q.1 x)
      (Continuous.matrix_det continuous_id).continuousAt hM
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hGdet_cont.eventually_ne (by simpa [Gdet] using hdet₀))
  let δ₁ : ℝ := min (min δ 1) (r₀ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (lt_min hδ zero_lt_one) (by positivity)
  have h2top : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hg₂_s_cd2 : ∀ {s : ℝ}, s ∈ Ioo (-δ) δ → ∀ a b : Fin 4,
      ContDiffOn ℝ 2 (fun z => g₂ s z a b) Ω := fun hs a b =>
    ((hg₂ a b).comp (contDiffOn_const.prodMk contDiffOn_id) fun z hz => ⟨hs, hz⟩).of_le h2top
  have hΔ_s_cd2 : ∀ {s : ℝ}, s ∈ Ioo (-δ) δ → ∀ a b : Fin 4,
      ContDiffOn ℝ 2 (fun z => Δ s z a b) Ω := fun hs a b =>
    ((hΔ a b).comp (contDiffOn_const.prodMk contDiffOn_id) fun z hz => ⟨hs, hz⟩).of_le h2top
  -- For every `s ∈ (0, δ₁)`, MVT on `t ∈ [0, 1]` yields `t_s ∈ (0, 1)` with `F(s, t_s * s^n) = 0`:
  have hex_zero : ∀ s : ℝ, 0 < s → s < δ₁ → ∃ u : ℝ, |u| ≤ s ^ n ∧ F (s, u) = 0 := by
    intro s hs_pos hs_lt
    have hs_δ : s < δ := lt_of_lt_of_le hs_lt (le_trans (min_le_left _ _) (min_le_left _ _))
    have hs_1 : s < 1 := lt_of_lt_of_le hs_lt (le_trans (min_le_left _ _) (min_le_right _ _))
    have hs_r : s < r₀ / 2 := lt_of_lt_of_le hs_lt (min_le_right _ _)
    have hs_Ioo : s ∈ Ioo (-δ) δ := ⟨by linarith, hs_δ⟩
    have hsn_le_s : s ^ n ≤ s := by
      calc s ^ n ≤ s ^ 1 := pow_le_pow_of_le_one (le_of_lt hs_pos) (le_of_lt hs_1) hn
        _ = s := pow_one s
    have hdet_seg : ∀ t ∈ Icc (0 : ℝ) 1, (g₂ s x + (t * s ^ n) • Δ s x).det ≠ 0 := by
      intro t ht
      change Gdet (s, t * s ^ n) ≠ 0
      apply hr₀_ball
      rw [Metric.mem_ball, Prod.dist_eq]
      simp only [Real.dist_eq, sub_zero]
      refine max_lt (by rw [abs_of_pos hs_pos]; linarith) ?_
      have h0 : 0 ≤ t * s ^ n := mul_nonneg ht.1 (pow_nonneg (le_of_lt hs_pos) n)
      rw [abs_of_nonneg h0]
      have h1 : t * s ^ n ≤ 1 * s ^ n :=
        mul_le_mul_of_nonneg_right ht.2 (pow_nonneg (le_of_lt hs_pos) n)
      linarith
    let φ : ℝ → ℝ := fun t => ricci4 (fun z => g₂ s z + (t * s ^ n) • Δ s z) x μ ν
    have hφ_hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (s ^ n * F (s, t * s ^ n)) t := by
      intro t ht
      let Gt : Sym2Field4 := fun z => g₂ s z + (t * s ^ n) • Δ s z
      let Ht : Sym2Field4 := fun z => (s ^ n) • Δ s z
      have hGt_cd2 : ∀ a b : Fin 4, ContDiffOn ℝ 2 (fun z => Gt z a b) Ω := fun a b =>
        (hg₂_s_cd2 hs_Ioo a b).add (contDiffOn_const.mul (hΔ_s_cd2 hs_Ioo a b))
      have hHt_cd2 : ∀ a b : Fin 4, ContDiffOn ℝ 2 (fun z => Ht z a b) Ω := fun a b =>
        contDiffOn_const.mul (hΔ_s_cd2 hs_Ioo a b)
      have hpert := hasDerivAt_ricci4_pert hΩ hx hGt_cd2 hHt_cd2 (hdet_seg t ht) μ ν
      have hsmul := palatiniRicci4_smul_field hΩ hx hGt_cd2 (hΔ_s_cd2 hs_Ioo)
        (hdet_seg t ht) (s ^ n) μ ν
      dsimp only [Ht] at hpert
      rw [hsmul] at hpert
      have hsh : HasDerivAt (fun τ : ℝ => τ - t) 1 t := by
        simpa using (hasDerivAt_id t).sub_const t
      have hcomp :=
        (HasDerivAt.comp (h₂ := fun ε : ℝ => ricci4 (fun z => Gt z + ε • ((s ^ n) • Δ s z)) x μ ν)
          (h := fun τ : ℝ => τ - t) t (by simpa only [sub_self] using hpert) hsh).congr_deriv
          (mul_one _)
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
      dsimp [φ, Gt, Function.comp_apply]
      congr 1; ext z a b; simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ
      (fun t => s ^ n * F (s, t * s ^ n)) zero_lt_one
      (fun t ht => (hφ_hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => hφ_hd t (Ioo_subset_Icc_self ht))
    have hφ10 : φ 1 - φ 0 = 0 := by
      dsimp [φ]
      simp only [one_mul, zero_mul, zero_smul, add_zero]
      exact sub_eq_zero.mpr (hric s hs_Ioo (ne_of_gt hs_pos) μ ν)
    rw [hφ10, sub_zero, zero_div] at hc_eq
    have hsn_ne : s ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hs_pos)
    refine ⟨c * s ^ n, ?_, (mul_eq_zero.mp hc_eq).resolve_left hsn_ne⟩
    have hc_pos : 0 < c := hc_mem.1
    have hsn_pos : 0 < s ^ n := pow_pos hs_pos n
    rw [abs_of_pos (mul_pos hc_pos hsn_pos)]
    exact mul_le_of_le_one_left (le_of_lt hsn_pos) (le_of_lt hc_mem.2)
  -- Pass to the limit `s_k = δ₁ / (k + 2) → 0`:
  have hF00 : F (0, 0) = 0 := by
    by_contra hne
    obtain ⟨εF, hεF_pos, hF_ball⟩ := Metric.eventually_nhds_iff_ball.mp (hF_cont.eventually_ne hne)
    let s₀ : ℝ := min (δ₁ / 2) (min 1 (εF / 2))
    have hs₀_pos : 0 < s₀ := lt_min (by positivity) (lt_min zero_lt_one (by positivity))
    have hs₀_δ₁ : s₀ < δ₁ :=
      lt_of_le_of_lt (min_le_left _ _) (by linarith [hδ₁_pos])
    have hs₀_1 : s₀ ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hs₀_ε : s₀ < εF :=
      lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith [hεF_pos])
    obtain ⟨u₀, hu₀_le, hFu₀⟩ := hex_zero s₀ hs₀_pos hs₀_δ₁
    have hsn_le : s₀ ^ n ≤ s₀ := by
      calc s₀ ^ n ≤ s₀ ^ 1 := pow_le_pow_of_le_one (le_of_lt hs₀_pos) hs₀_1 hn
        _ = s₀ := pow_one s₀
    have hmem_ball : (s₀, u₀) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) εF := by
      rw [Metric.mem_ball, Prod.dist_eq]
      simp only [Real.dist_eq, sub_zero, abs_of_pos hs₀_pos]
      exact max_lt hs₀_ε (lt_of_le_of_lt (le_trans hu₀_le hsn_le) hs₀_ε)
    exact hF_ball (s₀, u₀) hmem_ball hFu₀
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  rw [linearizedRicci4_eq_palatiniRicci4 hΩ hx (hg₂_s_cd2 h0_mem) (hΔ_s_cd2 h0_mem) hdet₀ μ ν]
  simpa [F] using hF00

/-! #### 1.2 Parametric unit-interval integral and `s = 0` Hadamard division on `ℝ × Vec4` -/

private lemma paramVec4_decomp (v : ℝ × Vec4) :
    v = v.1 • ((1 : ℝ), (0 : Vec4)) + ∑ μ : Fin 4, (v.2 μ) • ((0 : ℝ), basisVec4 μ) := by
  refine Prod.ext ?_ ?_
  · simp [Prod.fst_sum]
  · ext i
    simp [Prod.snd_sum, basisVec4_apply]

private lemma contDiff_unitIntegral_paramVec4_nat :
    ∀ (k : ℕ) {F : (ℝ × Vec4) → ℝ → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) →
      ContDiff ℝ (k : ℕ∞ω) (fun p : ℝ × Vec4 => ∫ t in (0 : ℝ)..1, F p t)
  | 0, F, hF => by
      rw [Nat.cast_zero, contDiff_zero]
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF.continuous 0 1
  | k + 1, F, hF => by
      let Fs : (ℝ × Vec4) → ℝ → ℝ := fun p t =>
        fderiv ℝ (Function.uncurry F) (p, t) ((1, 0), 0)
      let Fz : Fin 4 → (ℝ × Vec4) → ℝ → ℝ := fun μ p t =>
        fderiv ℝ (Function.uncurry F) (p, t) ((0, basisVec4 μ), 0)
      have hdf_cd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (Function.uncurry F)) :=
        hF.fderiv_right (by simp)
      have hFs_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Fs) := by
        have heq : Function.uncurry Fs = fun q : (ℝ × Vec4) × ℝ =>
            fderiv ℝ (Function.uncurry F) q ((1, 0), 0) := rfl
        rw [heq]
        exact (ContinuousLinearMap.apply ℝ ℝ (((1 : ℝ), (0 : Vec4)), (0 : ℝ))).contDiff.comp hdf_cd
      have hFz_cd : ∀ μ : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (Fz μ)) := fun μ => by
        have heq : Function.uncurry (Fz μ) = fun q : (ℝ × Vec4) × ℝ =>
            fderiv ℝ (Function.uncurry F) q ((0, basisVec4 μ), 0) := rfl
        rw [heq]
        exact (ContinuousLinearMap.apply ℝ ℝ
          (((0 : ℝ), basisVec4 μ), (0 : ℝ))).contDiff.comp hdf_cd
      let clmS : (ℝ × Vec4) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ Vec4
      let clmZ : Fin 4 → (ℝ × Vec4) →L[ℝ] ℝ := fun μ =>
        (coordCLM4 μ).comp (ContinuousLinearMap.snd ℝ ℝ Vec4)
      let F' : (ℝ × Vec4) → ℝ → (ℝ × Vec4) →L[ℝ] ℝ := fun p t =>
        (Fs p t) • clmS + ∑ μ : Fin 4, (Fz μ p t) • clmZ μ
      have hF'_cont : Continuous (fun q : (ℝ × Vec4) × ℝ => F' q.1 q.2) :=
        (hFs_cd.continuous.smul continuous_const).add
          (continuous_finsetSum univ fun μ _ => (hFz_cd μ).continuous.smul continuous_const)
      have hhas : ∀ p₀ : ℝ × Vec4, HasFDerivAt (fun p => ∫ t in (0 : ℝ)..1, F p t)
          ((∫ t in (0 : ℝ)..1, Fs p₀ t) • clmS +
           ∑ μ : Fin 4, (∫ t in (0 : ℝ)..1, Fz μ p₀ t) • clmZ μ) p₀ := by
        intro p₀
        let Kset : Set ((ℝ × Vec4) × ℝ) := Metric.closedBall p₀ 1 ×ˢ uIcc (0 : ℝ) 1
        have hK_comp : IsCompact Kset := (isCompact_closedBall p₀ 1).prod isCompact_uIcc
        obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn hF'_cont.continuousOn
        have hdom : HasFDerivAt (fun p => ∫ t in (0 : ℝ)..1, F p t)
            (∫ t in (0 : ℝ)..1, F' p₀ t) p₀ := by
          refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
            (s := Metric.closedBall p₀ 1) (bound := fun _ => C)
            (Metric.closedBall_mem_nhds p₀ zero_lt_one) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
          · exact Eventually.of_forall fun p =>
              (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          · exact (hF.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
          · exact (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          · exact Eventually.of_forall fun t ht p hp =>
              hC (p, t) ⟨hp, uIoc_subset_uIcc ht⟩
          · refine Eventually.of_forall fun t _ p _ => ?_
            have hd_full : DifferentiableAt ℝ (Function.uncurry F) (p, t) :=
              hF.contDiffAt.differentiableAt (by simp)
            have hd_q : DifferentiableAt ℝ (fun q : ℝ × Vec4 => F q t) p :=
              (hF.comp (contDiff_id.prodMk contDiff_const)).contDiffAt.differentiableAt (by simp)
            have hdf_eq : fderiv ℝ (fun q : ℝ × Vec4 => F q t) p = F' p t := by
              refine ContinuousLinearMap.ext fun v => ?_
              have hl1 : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
                simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
              have hl2 : HasDerivAt (fun s : ℝ => (p + s • v, t)) (v, (0 : ℝ)) 0 := by
                simpa using
                  (((hasDerivAt_id (0 : ℝ)).smul_const (v, (0 : ℝ))).const_add (p, t))
              have hp0 : p + (0 : ℝ) • v = p := by simp
              have hfd1 : HasFDerivAt (fun q : ℝ × Vec4 => F q t)
                  (fderiv ℝ (fun q : ℝ × Vec4 => F q t) p) ((fun s : ℝ => p + s • v) 0) := by
                dsimp; rw [hp0]; exact hd_q.hasFDerivAt
              have hfd2 : HasFDerivAt (Function.uncurry F)
                  (fderiv ℝ (Function.uncurry F) (p, t)) ((fun s : ℝ => (p + s • v, t)) 0) := by
                dsimp; rw [hp0]; exact hd_full.hasFDerivAt
              have hd1 : HasDerivAt (fun s : ℝ => F (p + s • v) t)
                  (fderiv ℝ (fun q : ℝ × Vec4 => F q t) p v) 0 := by
                simpa [Function.comp_def] using hfd1.comp_hasDerivAt 0 hl1
              have hd2 : HasDerivAt (fun s : ℝ => F (p + s • v) t)
                  (fderiv ℝ (Function.uncurry F) (p, t) (v, 0)) 0 := by
                simpa [Function.comp_def, Function.uncurry] using hfd2.comp_hasDerivAt 0 hl2
              rw [hd1.unique hd2]
              let L := fderiv ℝ (Function.uncurry F) (p, t)
              have hv_lhs : L (v, 0) =
                  v.1 * Fs p t + ∑ μ : Fin 4, v.2 μ * Fz μ p t := by
                have hv0 : (v, (0 : ℝ)) =
                    v.1 • (((1 : ℝ), (0 : Vec4)), (0 : ℝ)) +
                    ∑ μ : Fin 4, (v.2 μ) • (((0 : ℝ), basisVec4 μ), (0 : ℝ)) := by
                  refine Prod.ext ?_ ?_
                  · conv_lhs => rw [paramVec4_decomp v]
                    simp [Prod.fst_sum]
                  · simp [Prod.snd_sum]
                rw [hv0, L.map_add, map_sum, L.map_smul]
                simp only [L.map_smul, smul_eq_mul]
                rfl
              change L (v, 0) = _
              rw [hv_lhs]
              dsimp [F', clmS, clmZ]
              simp [_root_.add_apply, _root_.sum_apply, _root_.smul_apply, mul_comm]
            rw [← hdf_eq]
            exact hd_q.hasFDerivAt
        have hiS : Continuous (fun t => (Fs p₀ t) • clmS) :=
          (hFs_cd.continuous.comp (continuous_const.prodMk continuous_id)).smul continuous_const
        have hiZ : ∀ μ : Fin 4, Continuous (fun t => (Fz μ p₀ t) • clmZ μ) := fun μ =>
          ((hFz_cd μ).continuous.comp (continuous_const.prodMk continuous_id)).smul continuous_const
        have hiZ_sum : Continuous (fun t => ∑ μ : Fin 4, (Fz μ p₀ t) • clmZ μ) :=
          continuous_finsetSum univ fun μ _ => hiZ μ
        have hint_lin : (∫ t in (0 : ℝ)..1, F' p₀ t) =
            (∫ t in (0 : ℝ)..1, Fs p₀ t) • clmS +
            ∑ μ : Fin 4, (∫ t in (0 : ℝ)..1, Fz μ p₀ t) • clmZ μ := by
          dsimp [F']
          rw [intervalIntegral.integral_add (hiS.intervalIntegrable 0 1)
              (hiZ_sum.intervalIntegrable 0 1),
            intervalIntegral.integral_smul_const,
            intervalIntegral.integral_finsetSum (fun μ _ => (hiZ μ).intervalIntegrable 0 1)]
          congr 1
          exact Finset.sum_congr rfl fun μ _ => intervalIntegral.integral_smul_const _ _
        rwa [hint_lin] at hdom
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
      refine ⟨fun p => (hhas p).differentiableAt, fun h => by simp at h, ?_⟩
      have hfd_eq : fderiv ℝ (fun p => ∫ t in (0 : ℝ)..1, F p t) =
          fun p => (∫ t in (0 : ℝ)..1, Fs p t) • clmS +
            ∑ μ : Fin 4, (∫ t in (0 : ℝ)..1, Fz μ p t) • clmZ μ :=
        funext fun p => (hhas p).fderiv
      rw [hfd_eq]
      exact ((contDiff_unitIntegral_paramVec4_nat k hFs_cd).smul contDiff_const).add
        (ContDiff.sum fun μ _ =>
          (contDiff_unitIntegral_paramVec4_nat k (hFz_cd μ)).smul contDiff_const)

lemma contDiff_unitIntegral_paramVec4 {F : (ℝ × Vec4) → ℝ → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => ∫ t in (0 : ℝ)..1, F p t) :=
  contDiff_infty.mpr fun k => contDiff_unitIntegral_paramVec4_nat k hF

/-- Smooth 1-parameter Hadamard quotient `(f(s, z) - f(0, z)) / s` at `s = 0` on `ℝ × Vec4`. -/
def hadamardParam0 (f : ℝ → Vec4 → ℝ) (s : ℝ) (z : Vec4) : ℝ :=
  ∫ t in (0 : ℝ)..1, deriv (fun u => f u z) (t * s)

lemma contDiff_hadamardParam0 {f : ℝ → Vec4 → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f)) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (hadamardParam0 f)) := by
  let ds : ℝ × Vec4 → ℝ := fun p => fderiv ℝ (Function.uncurry f) p (1, 0)
  have hds_cd : ContDiff ℝ (⊤ : ℕ∞) ds :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Vec4))).contDiff.comp
      (hf.fderiv_right (by simp))
  have hds_eq : ∀ u : ℝ, ∀ z : Vec4, deriv (fun s => f s z) u = ds (u, z) := by
    intro u z
    have hd : DifferentiableAt ℝ (Function.uncurry f) (u, z) :=
      hf.contDiffAt.differentiableAt (by simp)
    have hl : HasDerivAt (fun s : ℝ => (s, z)) (1, 0) u :=
      (hasDerivAt_id u).prodMk (hasDerivAt_const u z)
    exact (hd.hasFDerivAt.comp_hasDerivAt u hl).deriv
  let F : (ℝ × Vec4) → ℝ → ℝ := fun p t => ds (t * p.1, p.2)
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) :=
    hds_cd.comp ((contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).prodMk
      (contDiff_snd.comp contDiff_fst))
  have heq : Function.uncurry (hadamardParam0 f) =
      fun p : ℝ × Vec4 => ∫ t in (0 : ℝ)..1, F p t := by
    ext ⟨s, z⟩
    unfold hadamardParam0
    exact intervalIntegral.integral_congr fun t _ => hds_eq (t * s) z
  rw [heq]
  exact contDiff_unitIntegral_paramVec4 hF_cd

lemma mul_hadamardParam0 {f : ℝ → Vec4 → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f)) (s : ℝ) (z : Vec4) :
    s * hadamardParam0 f s z = f s z - f 0 z := by
  have hfz : ContDiff ℝ (⊤ : ℕ∞) (fun u => f u z) :=
    hf.comp (contDiff_id.prodMk contDiff_const)
  let g : ℝ → ℝ := fun t => f (t * s) z
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (deriv (fun u => f u z) (t * s) * s) t := by
    intro t
    have h1 : HasDerivAt (fun u => f u z) (deriv (fun u => f u z) (t * s)) (t * s) :=
      (hfz.contDiffAt.differentiableAt (by simp)).hasDerivAt
    have h2 : HasDerivAt (fun τ : ℝ => τ * s) s t := by
      simpa using (hasDerivAt_id t).mul_const s
    exact h1.comp t h2
  have hg'_cont : Continuous (fun t => deriv (fun u => f u z) (t * s) * s) := by
    have hd_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv (fun u => f u z)) := by
      have he : deriv (fun u => f u z) = fun u => fderiv ℝ (fun τ => f τ z) u 1 := funext fun _ => rfl
      rw [he]
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (hfz.fderiv_right (by simp))
    exact (hd_cd.continuous.comp (continuous_id.mul continuous_const)).mul continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hg_deriv t) (hg'_cont.intervalIntegrable 0 1)
  have hscale : (∫ t in (0 : ℝ)..1, deriv (fun u => f u z) (t * s) * s) =
      s * hadamardParam0 f s z := by
    unfold hadamardParam0
    simp_rw [mul_comm _ s]
    exact intervalIntegral.integral_const_mul s _
  rw [← hscale, hftc]
  simp [g]

lemma hadamardParam0_zero (f : ℝ → Vec4 → ℝ) (z : Vec4) :
    hadamardParam0 f 0 z = deriv (fun u => f u z) 0 := by
  unfold hadamardParam0
  simp

/-- Local smooth clamp on `ℝ × Vec4` around `(0, x) ∈ Ioo (-δ) δ ×ˢ W`. -/
lemma exists_smoothClamp_paramVec4 {δ : ℝ} (hδ : 0 < δ) {W : Set Vec4}
    (hW : IsOpen W) {x : Vec4} (hx : x ∈ W) :
    ∃ Ψ : ℝ × Vec4 → ℝ × Vec4,
      ContDiff ℝ (⊤ : ℕ∞) Ψ ∧
      (∀ p : ℝ × Vec4, Ψ p ∈ Ioo (-δ) δ ×ˢ W) ∧
      (∃ r_in : ℝ, 0 < r_in ∧
        ∀ s : ℝ, ∀ z : Vec4, |s| < r_in → dist z x < r_in → Ψ (s, z) = (s, z)) := by
  obtain ⟨rW, hrW_pos, hrW_sub⟩ := Metric.isOpen_iff.mp hW x hx
  let bs : ContDiffBump (0 : ℝ) :=
    { rIn := δ / 3
      rOut := δ / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let bz : ContDiffBump x :=
    { rIn := rW / 3
      rOut := rW / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let Ψ : ℝ × Vec4 → ℝ × Vec4 := fun p =>
    (bs p.1 * p.1, x + bz p.2 • (p.2 - x))
  have hΨ_cd : ContDiff ℝ (⊤ : ℕ∞) Ψ :=
    (((bs.contDiff (n := (⊤ : ℕ∞))).comp contDiff_fst).mul contDiff_fst).prodMk
      (contDiff_const.add (((bz.contDiff (n := (⊤ : ℕ∞))).comp contDiff_snd).smul
        (contDiff_snd.sub contDiff_const)))
  refine ⟨Ψ, hΨ_cd, ?_, ⟨min (δ / 3) (rW / 3), lt_min (by positivity) (by positivity), ?_⟩⟩
  · rintro ⟨s, z⟩
    refine ⟨?_, ?_⟩
    · by_cases hs_out : dist s 0 < bs.rOut
      · have hs_abs : |s| < δ / 2 := by simpa [bs, Real.dist_eq] using hs_out
        have hbs0 : 0 ≤ bs s := bs.nonneg
        have hbs1 : bs s ≤ 1 := bs.le_one
        change bs s * s ∈ Ioo (-δ) δ
        rw [Set.mem_Ioo, ← abs_lt, abs_mul, abs_of_nonneg hbs0]
        calc bs s * |s| ≤ 1 * |s| := mul_le_mul_of_nonneg_right hbs1 (abs_nonneg s)
          _ < δ := by linarith
      · have hbs0 : bs s = 0 := bs.zero_of_le_dist (not_lt.mp hs_out)
        change bs s * s ∈ Ioo (-δ) δ
        rw [hbs0, zero_mul]
        exact ⟨by linarith, hδ⟩
    · apply hrW_sub
      by_cases hz_out : dist z x < bz.rOut
      · have hz_norm : ‖z - x‖ < rW / 2 := by simpa [bz, dist_eq_norm] using hz_out
        have hbz0 : 0 ≤ bz z := bz.nonneg
        have hbz1 : bz z ≤ 1 := bz.le_one
        rw [Metric.mem_ball, dist_eq_norm]
        change ‖(x + bz z • (z - x)) - x‖ < rW
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hbz0]
        calc bz z * ‖z - x‖ ≤ 1 * ‖z - x‖ := mul_le_mul_of_nonneg_right hbz1 (norm_nonneg _)
          _ < rW := by linarith
      · have hbz0 : bz z = 0 := bz.zero_of_le_dist (not_lt.mp hz_out)
        change x + bz z • (z - x) ∈ Metric.ball x rW
        rw [hbz0, zero_smul, add_zero]
        exact Metric.mem_ball_self hrW_pos
  · intro s z hs hz
    have hs1 : bs s = 1 := bs.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact le_of_lt (lt_of_lt_of_le hs (min_le_left _ _)))
    have hz1 : bz z = 1 := bz.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall]
      exact le_of_lt (lt_of_lt_of_le hz (min_le_right _ _)))
    dsimp [Ψ]
    rw [hs1, hz1, one_mul, one_smul, add_sub_cancel]

/-- **Diffeomorphism Gauge Invariance of 4D Linearized Vacuum (`DRic_{g₀}(ℒ_X g₀) = 0`)**:
For every 4D Einstein pure-vacuum spacetime `(Ω, g₀)` (`SatisfiesEinsteinVacuum4 g₀ Ω`) and every
`C^∞` vector field `X` on `Ω`, the Lie derivative perturbation
`H(z) := Matrix.of (lieDerivMetric4 X g₀ z)` satisfies `linearizedRicci4 g₀ H x μ ν = 0` everywhere
on `Ω`. -/
theorem linearizedRicci4_lieDerivMetric4_eq_zero
    {g₀ : Sym2Field4} {Ω : Set Vec4} {X : VecField4}
    (hvac : SatisfiesEinsteinVacuum4 g₀ Ω)
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X Ω) :
    ∀ x ∈ Ω, ∀ μ ν : Fin 4,
      linearizedRicci4 g₀ (fun z => Matrix.of (lieDerivMetric4 X g₀ z)) x μ ν = 0 := by
  intro x hx
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hvac.isOpen_domain x hx
  let r₀ : ℝ := r₁ / 3
  have hr₀_pos : 0 < r₀ := by positivity
  let W : Set Vec4 := Metric.ball x r₀
  have hW_open : IsOpen W := Metric.isOpen_ball
  have hx_W : x ∈ W := Metric.mem_ball_self hr₀_pos
  have hcb_sub : Metric.closedBall x r₀ ⊆ Ω := fun z hz =>
    hr₁_sub (lt_of_le_of_lt hz (show r₀ < r₁ by dsimp [r₀]; linarith [hr₁_pos]))
  obtain ⟨MX, hMX⟩ := (isCompact_closedBall x r₀).exists_bound_of_continuousOn
    (hX.continuousOn.mono hcb_sub)
  let BX : ℝ := max MX 0 + 1
  have hBX_pos : 0 < BX := by dsimp [BX]; positivity
  let Jx : Matrix (Fin 4) (Fin 4) ℝ := jacobianMat4 X x
  have hdet_J0 : ContinuousAt (fun s : ℝ => ((1 : Matrix (Fin 4) (Fin 4) ℝ) + s • Jx).det) 0 :=
    ((Continuous.matrix_det continuous_id).comp
      (continuous_const.add (continuous_id.smul continuous_const))).continuousAt
  obtain ⟨δJ, hδJ_pos, hδJ_ball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hdet_J0.eventually_ne (show ((1 : Matrix (Fin 4) (Fin 4) ℝ) + (0 : ℝ) • Jx).det ≠ 0 by simp))
  let δ : ℝ := min (r₀ / BX) δJ
  have hδ_pos : 0 < δ := lt_min (by positivity) hδJ_pos
  let Φ : ℝ → Vec4 → Vec4 := fun s z => z + s • X z
  have hmaps_all : ∀ s ∈ Ioo (-δ) δ, MapsTo (Φ s) W Ω := by
    intro s hs z hz
    apply hr₁_sub
    rw [Metric.mem_ball] at hz ⊢
    have hXz : ‖X z‖ ≤ BX := by
      have h1 := hMX z (Metric.ball_subset_closedBall hz)
      have h2 : MX ≤ max MX 0 := le_max_left _ _
      dsimp [BX]; linarith
    have hs_abs : |s| < r₀ / BX := lt_of_lt_of_le (abs_lt.mpr hs) (min_le_left _ _)
    have hsX : |s| * ‖X z‖ < r₀ := by
      calc |s| * ‖X z‖ ≤ |s| * BX := mul_le_mul_of_nonneg_left hXz (abs_nonneg s)
        _ < (r₀ / BX) * BX := mul_lt_mul_of_pos_right hs_abs hBX_pos
        _ = r₀ := div_mul_cancel₀ r₀ (ne_of_gt hBX_pos)
    calc
      dist (z + s • X z) x ≤ dist (z + s • X z) z + dist z x := dist_triangle _ _ _
      _ = |s| * ‖X z‖ + dist z x := by rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      _ < r₀ + r₀ := add_lt_add hsX hz
      _ < r₁ := by dsimp [r₀]; linarith
  let g_pull : ℝ → Sym2Field4 := fun s z => pullbackSym2_4 (Φ s) g₀ z
  have hΦ_joint : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Φ p.1 p.2) (Ioo (-δ) δ ×ˢ W) :=
    contDiffOn_snd.add (contDiffOn_fst.smul (hX.comp contDiffOn_snd fun p hp =>
      hcb_sub (Metric.ball_subset_closedBall hp.2)))
  have hJΦ_eq : ∀ s : ℝ, ∀ z ∈ W,
      jacobianMat4 (Φ s) z = 1 + s • jacobianMat4 X z := by
    intro s z hz
    have hXz_d : ∀ i : Fin 4, DifferentiableAt ℝ (fun w => X w i) z := fun i =>
      (((contDiff_coord4 (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) i).comp_contDiffOn hX).contDiffAt
        (hvac.isOpen_domain.mem_nhds (hcb_sub (Metric.ball_subset_closedBall hz)))).differentiableAt
        (by simp)
    ext i j
    simp only [jacobianMat4, Φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply]
    rw [pderiv4_add (differentiableAt_coord4 i z) ((hXz_d i).const_mul s) j,
        pderiv4_coord j i z, pderiv4_const_mul (hXz_d i) s j]
  have hg_pull_joint : ∀ a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => g_pull p.1 p.2 a b) (Ioo (-δ) δ ×ˢ W) := by
    intro a b
    have heq : ∀ p ∈ Ioo (-δ) δ ×ˢ W,
        g_pull p.1 p.2 a b =
          ∑ i : Fin 4, ∑ j : Fin 4,
            ((1 + p.1 • jacobianMat4 X p.2) i a * g₀ (Φ p.1 p.2) i j *
              (1 + p.1 • jacobianMat4 X p.2) j b) := by
      rintro ⟨s, z⟩ ⟨_, hz⟩
      dsimp only [g_pull, pullbackSym2_4]
      rw [hJΦ_eq s z hz]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    refine (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_).congr heq
    have hJX : ∀ p₀ q₀ : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => jacobianMat4 X z p₀ q₀) W := fun p₀ q₀ =>
      (contDiffOn_pderiv4_top q₀ hvac.isOpen_domain
        ((contDiff_coord4 p₀).comp_contDiffOn hX)).mono
        (fun z hz => hcb_sub (Metric.ball_subset_closedBall hz))
    have hJ1 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 => (1 + p.1 • jacobianMat4 X p.2) i a) (Ioo (-δ) δ ×ˢ W) := by
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
      exact contDiffOn_const.add (contDiffOn_fst.mul ((hJX i a).comp contDiffOn_snd fun _ hp => hp.2))
    have hJ2 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 => (1 + p.1 • jacobianMat4 X p.2) j b) (Ioo (-δ) δ ×ˢ W) := by
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
      exact contDiffOn_const.add (contDiffOn_fst.mul ((hJX j b).comp contDiffOn_snd fun _ hp => hp.2))
    have hgij : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => g₀ (Φ p.1 p.2) i j)
        (Ioo (-δ) δ ×ˢ W) :=
      (hvac.smooth i j).comp hΦ_joint fun p hp => hmaps_all p.1 hp.1 hp.2
    exact (hJ1.mul hgij).mul hJ2
  -- Smoothly clamp `(s, z)` around `(0, x)` so `hadamardParam0` applies globally:
  obtain ⟨Ψ, hΨ_cd, hΨ_maps, r_in, hr_in_pos, hΨ_id⟩ :=
    exists_smoothClamp_paramVec4 hδ_pos hW_open hx_W
  let f_clamped : Fin 4 → Fin 4 → ℝ → Vec4 → ℝ := fun a b s z =>
    g_pull (Ψ (s, z)).1 (Ψ (s, z)).2 a b - g₀ (Ψ (s, z)).2 a b
  have hf_cd : ∀ a b : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (f_clamped a b)) := by
    intro a b
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => g_pull (Ψ p).1 (Ψ p).2 a b) :=
      (hg_pull_joint a b).comp_contDiff hΨ_cd hΨ_maps
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => g₀ (Ψ p).2 a b) :=
      (hvac.smooth a b).comp_contDiff (contDiff_snd.comp hΨ_cd)
        fun p => hcb_sub (Metric.ball_subset_closedBall (hΨ_maps p).2)
    exact h1.sub h2
  let Δ : ℝ → Sym2Field4 := fun s z =>
    Matrix.of fun a b => hadamardParam0 (f_clamped a b) s z
  let δ' : ℝ := min δ r_in
  have hδ'_pos : 0 < δ' := lt_min hδ_pos hr_in_pos
  let W' : Set Vec4 := Metric.ball x (min r₀ r_in)
  have hW'_open : IsOpen W' := Metric.isOpen_ball
  have hx_W' : x ∈ W' := Metric.mem_ball_self (lt_min hr₀_pos hr_in_pos)
  have hW'_sub_W : W' ⊆ W := Metric.ball_subset_ball (min_le_left _ _)
  have hW'_sub_Ω : W' ⊆ Ω := fun z hz => hcb_sub (Metric.ball_subset_closedBall (hW'_sub_W hz))
  have hΔ_cd : ∀ a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Δ p.1 p.2 a b) (Ioo (-δ') δ' ×ˢ W') :=
    fun a b => (contDiff_hadamardParam0 (hf_cd a b)).contDiffOn
  have hg₀_cd : ∀ a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => g₀ p.2 a b) (Ioo (-δ') δ' ×ˢ W') :=
    fun a b => (hvac.smooth a b).comp contDiffOn_snd fun p hp => hW'_sub_Ω hp.2
  have hf_zero : ∀ z ∈ W', ∀ a b : Fin 4, f_clamped a b 0 z = 0 := by
    intro z hz a b
    have h1 : |(0 : ℝ)| < r_in := by simpa using hr_in_pos
    have h2 : dist z x < r_in := lt_of_lt_of_le hz (min_le_right _ _)
    dsimp [f_clamped]
    rw [hΨ_id 0 z h1 h2]
    dsimp [g_pull, pullbackSym2_4, Φ]
    rw [hJΦ_eq 0 z (hW'_sub_W hz)]
    simp
  have hsum_eq : ∀ s ∈ Ioo (-δ') δ', ∀ z ∈ W',
      g₀ z + (s ^ 1) • Δ s z = g_pull s z := by
    intro s hs z hz
    have hs_in : |s| < r_in := lt_of_lt_of_le (abs_lt.mpr hs) (min_le_right _ _)
    have hz_in : dist z x < r_in := lt_of_lt_of_le hz (min_le_right _ _)
    ext a b
    simp only [pow_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Δ, Matrix.of_apply]
    rw [mul_hadamardParam0 (hf_cd a b) s z, hf_zero z hz a b, sub_zero]
    dsimp [f_clamped]
    rw [hΨ_id s z hs_in hz_in]
    ring
  have hΔ0_eq : ∀ z ∈ W', Δ 0 z = Matrix.of (lieDerivMetric4 X g₀ z) := by
    intro z hz
    have hz_Ω : z ∈ Ω := hW'_sub_Ω hz
    have hz_in : dist z x < r_in := lt_of_lt_of_le hz (min_le_right _ _)
    ext a b
    simp only [Δ, Matrix.of_apply, hadamardParam0_zero]
    have hev_u : (fun u => f_clamped a b u z) =ᶠ[𝓝 (0 : ℝ)]
        fun u => g_pull u z a b - g₀ z a b := by
      filter_upwards [Ioo_mem_nhds (by linarith : -r_in < 0) hr_in_pos] with u hu
      dsimp [f_clamped]
      rw [hΨ_id u z (abs_lt.mpr hu) hz_in]
    rw [hev_u.deriv_eq]
    -- Compute `(d/du)|_{u=0} (g_pull u z a b - g₀ z a b) = lieDerivMetric4 X g₀ z a b`:
    let Jz := jacobianMat4 X z
    have hpull_u : ∀ u : ℝ,
        g_pull u z a b =
          ∑ i : Fin 4, ∑ j : Fin 4,
            (((1 : Matrix (Fin 4) (Fin 4) ℝ) + u • Jz) i a * g₀ (z + u • X z) i j *
              ((1 : Matrix (Fin 4) (Fin 4) ℝ) + u • Jz) j b) := by
      intro u
      dsimp only [g_pull, pullbackSym2_4]
      rw [hJΦ_eq u z (hW'_sub_W hz)]
      dsimp only [Jz, Φ]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    simp_rw [hpull_u]
    have hg_d : ∀ i j : Fin 4,
        HasDerivAt (fun u : ℝ => g₀ (z + u • X z) i j)
          (∑ σ : Fin 4, X z σ * pderiv4 σ (fun w => g₀ w i j) z) 0 := by
      intro i j
      have hgd : DifferentiableAt ℝ (fun w => g₀ w i j) z :=
        ((hvac.smooth i j).contDiffAt (hvac.isOpen_domain.mem_nhds hz_Ω)).differentiableAt (by simp)
      have hline : HasDerivAt (fun u : ℝ => z + u • X z) (X z) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (X z)).const_add z
      have h0z : z + (0 : ℝ) • X z = z := by simp
      have hfd : HasFDerivAt (fun w => g₀ w i j) (fderiv ℝ (fun w => g₀ w i j) z)
          (z + (0 : ℝ) • X z) := by rw [h0z]; exact hgd.hasFDerivAt
      have hc := hfd.comp_hasDerivAt 0 hline
      have hdecomp : X z = ∑ σ : Fin 4, (X z σ) • basisVec4 σ := by
        ext k; simp [basisVec4_apply]
      have hval : fderiv ℝ (fun w => g₀ w i j) z (X z) =
          ∑ σ : Fin 4, X z σ * pderiv4 σ (fun w => g₀ w i j) z := by
        conv_lhs => rw [hdecomp]
        simp [map_sum, map_smul, pderiv4]
      rwa [hval] at hc
    have hJ_d : ∀ p q : Fin 4,
        HasDerivAt (fun u : ℝ => ((1 : Matrix (Fin 4) (Fin 4) ℝ) + u • Jz) p q) (Jz p q) 0 := by
      intro p q
      have h1 : HasDerivAt (fun u : ℝ => (1 : Matrix (Fin 4) (Fin 4) ℝ) p q + u * Jz p q)
          (Jz p q) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Jz p q)).const_add
          ((1 : Matrix (Fin 4) (Fin 4) ℝ) p q)
      exact h1
    have hsum_d : HasDerivAt
        (fun u : ℝ =>
          (∑ i : Fin 4, ∑ j : Fin 4,
            (((1 : Matrix (Fin 4) (Fin 4) ℝ) + u • Jz) i a * g₀ (z + u • X z) i j *
              ((1 : Matrix (Fin 4) (Fin 4) ℝ) + u • Jz) j b)) - g₀ z a b)
        (∑ i : Fin 4, ∑ j : Fin 4,
          ((Jz i a * g₀ z i j + (if i = a then 1 else 0) *
              (∑ σ : Fin 4, X z σ * pderiv4 σ (fun w => g₀ w i j) z)) *
            (if j = b then 1 else 0) +
           ((if i = a then 1 else 0) * g₀ z i j) * Jz j b)) 0 := by
      have hs1 := HasDerivAt.fun_sum (u := univ) fun i _ =>
        HasDerivAt.fun_sum (u := univ) fun j _ => by
          have h12 := (hJ_d i a).fun_mul (hg_d i j)
          have h123 := h12.fun_mul (hJ_d j b)
          have h01 : ((1 : Matrix (Fin 4) (Fin 4) ℝ) + (0 : ℝ) • Jz) i a =
              if i = a then 1 else 0 := by simp [Matrix.one_apply]
          have h02 : ((1 : Matrix (Fin 4) (Fin 4) ℝ) + (0 : ℝ) • Jz) j b =
              if j = b then 1 else 0 := by simp [Matrix.one_apply]
          have h03 : z + (0 : ℝ) • X z = z := by simp
          rw [h01, h02, h03] at h123
          exact h123
      exact hs1.sub_const (g₀ z a b)
    rw [hsum_d.deriv]
    unfold lieDerivMetric4
    dsimp only [Jz, jacobianMat4]
    simp only [Fin.sum_univ_four, Fin.isValue]
    fin_cases a <;> fin_cases b <;> simp <;> ring
  -- Apply `linearizedRicci4_zero_of_family_diff` at `x ∈ W'`:
  have hdet₀ : (g₀ x).det ≠ 0 := ne_of_lt (hvac.lorentzian x hx).det_neg
  have hric_eq : ∀ s ∈ Ioo (-δ') δ', s ≠ 0 →
      ∀ μ ν : Fin 4, ricci4 (fun z => g₀ z + (s ^ 1) • Δ s z) x μ ν = ricci4 g₀ x μ ν := by
    intro s hs _ μ ν
    -- Congruence of `ricci4` on open `W'` between `g₀ + s • Δ s` and `g_pull s`:
    have hev_g : ∀ p q : Fin 4,
        (fun z => (g₀ z + (s ^ 1) • Δ s z) p q) =ᶠ[𝓝 x] fun z => g_pull s z p q := by
      intro p q
      filter_upwards [hW'_open.mem_nhds hx_W'] with z hz
      exact congr_fun (congr_fun (hsum_eq s hs z hz) p) q
    have hchris_eq : ∀ z ∈ W', ∀ σ p q : Fin 4,
        christoffel4 (fun w => g₀ w + (s ^ 1) • Δ s w) z σ p q =
          christoffel4 (g_pull s) z σ p q := by
      intro z hz σ p q
      have hevz : ∀ i j : Fin 4,
          (fun w => (g₀ w + (s ^ 1) • Δ s w) i j) =ᶠ[𝓝 z] fun w => g_pull s w i j := by
        intro i j
        filter_upwards [hW'_open.mem_nhds hz] with w hw
        exact congr_fun (congr_fun (hsum_eq s hs w hw) i) j
      unfold christoffel4
      rw [show (fun w => g₀ w + (s ^ 1) • Δ s w) z = g_pull s z from hsum_eq s hs z hz]
      congr 1
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [pderiv4_eq_of_eventuallyEq (hevz p ρ) q,
          pderiv4_eq_of_eventuallyEq (hevz q ρ) p,
          pderiv4_eq_of_eventuallyEq (hevz p q) ρ]
    have hev_c : ∀ σ p q : Fin 4,
        (fun z => christoffel4 (fun w => g₀ w + (s ^ 1) • Δ s w) z σ p q) =ᶠ[𝓝 x]
          fun z => christoffel4 (g_pull s) z σ p q := by
      intro σ p q
      filter_upwards [hW'_open.mem_nhds hx_W'] with z hz
      exact hchris_eq z hz σ p q
    have hric_congr :
        ricci4 (fun w => g₀ w + (s ^ 1) • Δ s w) x μ ν = ricci4 (g_pull s) x μ ν := by
      unfold ricci4 riemann4
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [pderiv4_eq_of_eventuallyEq (hev_c σ ν μ) σ,
          pderiv4_eq_of_eventuallyEq (hev_c σ σ μ) ν]
      congr 1
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [hchris_eq x hx_W' σ σ lam, hchris_eq x hx_W' lam ν μ,
          hchris_eq x hx_W' σ ν lam, hchris_eq x hx_W' lam σ μ]
    rw [hric_congr, hvac.ricci_zero x hx μ ν]
    have hs_δ : s ∈ Ioo (-δ) δ :=
      ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hs.1,
       lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
    have hs_J : |s| < δJ :=
      lt_of_lt_of_le (abs_lt.mpr hs_δ) (min_le_right _ _)
    have hJx_unit : IsUnit (jacobianMat4 (Φ s) x).det := by
      rw [isUnit_iff_ne_zero, hJΦ_eq s x hx_W]
      apply hδJ_ball
      simpa [Metric.mem_ball, Real.dist_eq] using hs_J
    have hΦx_Ω : Φ s x ∈ Ω := hmaps_all s hs_δ hx_W
    have hGx_unit : IsUnit (g₀ (Φ s x)).det :=
      isUnit_iff_ne_zero.mpr (ne_of_lt (hvac.lorentzian (Φ s x) hΦx_Ω).det_neg)
    have h2top : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
    have h3top : (3 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
    have hΦs_cd : ContDiffOn ℝ 3 (Φ s) W :=
      (contDiffOn_id.add ((hX.mono fun z hz =>
        hcb_sub (Metric.ball_subset_closedBall hz)).const_smul s)).of_le h3top
    dsimp [g_pull]
    rw [ricci4_pullback_on hW_open hvac.isOpen_domain (hmaps_all s hs_δ) hΦs_cd
      (fun p q => (hvac.smooth p q).of_le h2top)
      (fun z hz => (hvac.lorentzian z hz).isSymm)
      hx_W hJx_unit hGx_unit μ ν]
    simp [hvac.ricci_zero (Φ s x) hΦx_Ω]
  have hlin0 := linearizedRicci4_zero_of_family_diff (g₂ := fun _ => g₀) (Δ := Δ)
    hδ'_pos (le_refl 1) hW'_open hx_W' hg₀_cd hΔ_cd hdet₀ hric_eq
  intro μ ν
  have h2top : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ') δ' := ⟨by linarith, hδ'_pos⟩
  have hΔ0_cd2 : ∀ a b : Fin 4, ContDiffOn ℝ 2 (fun z => Δ 0 z a b) W' := fun a b =>
    ((hΔ_cd a b).comp (contDiffOn_const.prodMk contDiffOn_id) fun z hz => ⟨h0_mem, hz⟩).of_le h2top
  have hL_cd2 : ∀ a b : Fin 4,
      ContDiffOn ℝ 2 (fun z => Matrix.of (lieDerivMetric4 X g₀ z) a b) W' := fun a b =>
    (hΔ0_cd2 a b).congr fun z hz => congr_fun (congr_fun (hΔ0_eq z hz).symm a) b
  rw [linearizedRicci4_eq_palatiniRicci4 hW'_open hx_W'
      (fun a b => ((hvac.smooth a b).mono hW'_sub_Ω).of_le h2top) hL_cd2 hdet₀ μ ν,
    ← palatiniRicci4_congr_on_open hW'_open hx_W' hΔ0_eq μ ν,
    ← linearizedRicci4_eq_palatiniRicci4 hW'_open hx_W'
      (fun a b => ((hvac.smooth a b).mono hW'_sub_Ω).of_le h2top) hΔ0_cd2 hdet₀ μ ν]
  exact hlin0 μ ν

/-! ### 2. Smoothness & diffeomorphism pullback of `palatiniRicci4`, two-chart `C^∞(S²)` NHEK
background, and the first-order (`n = 1`) boosted Kerr mode (`τ₁ = 2 / a₀`) -/

lemma contDiffOn_palatiniRicci4 {g₀ H : Sym2Field4} {Ω : Set Vec4}
    (hΩ : IsOpen Ω)
    (hg₀ : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g₀ z a b) Ω)
    (hH : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => H z a b) Ω)
    (hdet : ∀ z ∈ Ω, (g₀ z).det ≠ 0) (μ ν : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => palatiniRicci4 g₀ H z μ ν) Ω := by
  have hinv : ∀ i j : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (g₀ z)⁻¹ i j) Ω := fun i j z hz =>
    (contDiffAt_matrix_inv_entry4 (fun a b => (hg₀ a b).contDiffAt (hΩ.mem_nhds hz))
      (hdet z hz) i j).contDiffWithinAt
  have hkb_g : ∀ a b d : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => koszulBracket4 g₀ z a b d) Ω :=
    fun a b d => ((contDiffOn_pderiv4_top a hΩ (hg₀ b d)).add
      (contDiffOn_pderiv4_top b hΩ (hg₀ a d))).sub (contDiffOn_pderiv4_top d hΩ (hg₀ a b))
  have hkb_H : ∀ a b d : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => koszulBracket4 H z a b d) Ω :=
    fun a b d => ((contDiffOn_pderiv4_top a hΩ (hH b d)).add
      (contDiffOn_pderiv4_top b hΩ (hH a d))).sub (contDiffOn_pderiv4_top d hΩ (hH a b))
  have hchris : ∀ σ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g₀ z σ a b) Ω :=
    fun σ a b => contDiffOn_christoffel4 hΩ hg₀ hdet σ a b
  have hlchris : ∀ σ a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => linearizedChristoffel4 g₀ H z σ a b) Ω := fun σ a b => by
    unfold linearizedChristoffel4
    refine (contDiffOn_const.mul (ContDiffOn.sum fun ρ _ => (hinv σ ρ).mul (hkb_H a b ρ))).sub ?_
    exact contDiffOn_const.mul (ContDiffOn.sum fun ρ _ =>
      (ContDiffOn.sum fun r _ => ContDiffOn.sum fun s _ =>
        ((hinv σ r).mul (hH r s)).mul (hinv s ρ)).mul (hkb_g a b ρ))
  unfold palatiniRicci4
  refine ContDiffOn.sum fun σ _ => ?_
  refine ((contDiffOn_pderiv4_top σ hΩ (hlchris σ ν μ)).sub
    (contDiffOn_pderiv4_top ν hΩ (hlchris σ σ μ))).add ?_
  exact ContDiffOn.sum fun lam _ =>
    ((((hlchris σ σ lam).mul (hchris lam ν μ)).add
      ((hchris σ σ lam).mul (hlchris lam ν μ))).sub
      ((hlchris σ ν lam).mul (hchris lam σ μ))).sub
      ((hchris σ ν lam).mul (hlchris lam σ μ))

/-- Covariant diffeomorphism pullback formula for `linearizedRicci4`:
`DRic_{Φ^* g₀}(Φ^* H)(x) = (DΦ(x))ᵀ · DRic_{g₀}(H)(Φ(x)) · DΦ(x)`. -/
lemma linearizedRicci4_pullback_on {Φ : Vec4 → Vec4} {g₀ H : Sym2Field4}
    {U V : Set Vec4} {x : Vec4}
    (hU : IsOpen U) (hV : IsOpen V) (hmaps : MapsTo Φ U V)
    (hΦ : ContDiffOn ℝ 3 Φ U)
    (hg₀ : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun z => g₀ z p q) V)
    (hH : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun z => H z p q) V)
    (hg₀_symm : ∀ z ∈ V, (g₀ z).IsSymm)
    (hH_symm : ∀ z ∈ V, (H z).IsSymm)
    (hx : x ∈ U)
    (hJ : IsUnit (jacobianMat4 Φ x).det)
    (hG : IsUnit (g₀ (Φ x)).det) (i j : Fin 4) :
    linearizedRicci4 (pullbackSym2_4 Φ g₀) (pullbackSym2_4 Φ H) x i j =
      ∑ p : Fin 4, ∑ q : Fin 4,
        linearizedRicci4 g₀ H (Φ x) p q * jacobianMat4 Φ x p i * jacobianMat4 Φ x q j := by
  have hΦx : Φ x ∈ V := hmaps hx
  have hdetG : (g₀ (Φ x)).det ≠ 0 := isUnit_iff_ne_zero.mp hG
  have hpull_lin : ∀ (ε : ℝ) (z : Vec4),
      pullbackSym2_4 Φ g₀ z + ε • pullbackSym2_4 Φ H z =
        pullbackSym2_4 Φ (fun w => g₀ w + ε • H w) z := by
    intro ε z; ext a b
    simp only [pullbackSym2_4, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    ring
  have hev : (fun ε : ℝ => ricci4 (fun z => pullbackSym2_4 Φ g₀ z + ε • pullbackSym2_4 Φ H z) x i j)
      =ᶠ[𝓝 (0 : ℝ)]
      fun ε : ℝ => ∑ p : Fin 4, ∑ q : Fin 4,
        ricci4 (fun w => g₀ w + ε • H w) (Φ x) p q *
          jacobianMat4 Φ x p i * jacobianMat4 Φ x q j := by
    filter_upwards [eventually_det_pert_ne_zero4 (g₀ (Φ x)) (H (Φ x)) hdetG] with ε hε
    have hp_eq : (fun z => pullbackSym2_4 Φ g₀ z + ε • pullbackSym2_4 Φ H z) =
        pullbackSym2_4 Φ (fun w => g₀ w + ε • H w) := funext (hpull_lin ε)
    rw [hp_eq]
    refine ricci4_pullback_on hU hV hmaps hΦ
      (fun p q => (hg₀ p q).add (contDiffOn_const.mul (hH p q)))
      (fun z hz => ?_) hx hJ (isUnit_iff_ne_zero.mpr hε) i j
    change (g₀ z + ε • H z)ᵀ = g₀ z + ε • H z
    rw [Matrix.transpose_add, Matrix.transpose_smul, (hg₀_symm z hz).eq, (hH_symm z hz).eq]
  unfold linearizedRicci4
  rw [hev.deriv_eq]
  have hd_rhs : HasDerivAt
      (fun ε : ℝ => ∑ p : Fin 4, ∑ q : Fin 4,
        ricci4 (fun w => g₀ w + ε • H w) (Φ x) p q *
          jacobianMat4 Φ x p i * jacobianMat4 Φ x q j)
      (∑ p : Fin 4, ∑ q : Fin 4,
        palatiniRicci4 g₀ H (Φ x) p q * jacobianMat4 Φ x p i * jacobianMat4 Φ x q j) 0 := by
    refine HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ => ?_
    exact ((hasDerivAt_ricci4_pert hV hΦx hg₀ hH hdetG p q).mul_const
      (jacobianMat4 Φ x p i)).mul_const (jacobianMat4 Φ x q j)
  rw [hd_rhs.deriv]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [← linearizedRicci4_eq_palatiniRicci4 hV hΦx hg₀ hH hdetG p q]
  rfl

/-- `AxisymPolarData4` record for the 4D Near-Horizon Extremal Kerr (`nhekMetric4 a₀`) background. -/
def nhekPolarData4 (a₀ : ℝ) : AxisymPolarData4 where
  F00 := fun r y => (-extKerrGamma0 a₀ y + extKerrGpp a₀ y) * r ^ 2
  F01 := fun _ y => extKerrGamma0 a₀ y
  F11 := fun _ _ => 0
  F02 := fun _ _ => 0
  H03 := fun r y => r * (4 * a₀ ^ 2 / (1 + y ^ 2))
  H13 := fun _ _ => 0
  H22 := fun _ y => a₀ ^ 2 * (1 + y ^ 2)
  H23 := fun _ _ => 0
  H33 := fun _ y => 4 * a₀ ^ 2 / (1 + y ^ 2)
  Qpos := fun _ y => -a₀ ^ 2 * (1 + y) * (y ^ 2 + 3) / (1 + y ^ 2)
  Qneg := fun _ y => a₀ ^ 2 * (y - 1) * (y ^ 2 + 3) / (1 + y ^ 2)
  hQpos := fun _ y => by
    have h1p : 1 + y ^ 2 ≠ 0 := by positivity
    field_simp [h1p]; ring
  hQneg := fun _ y => by
    have h1p : 1 + y ^ 2 ≠ 0 := by positivity
    field_simp [h1p]; ring

/-- Global North (`isNorth = true`) and South (`isNorth = false`) 4D stereographic NHEK metric on
`ℝ⁴` across both poles `(X, Y) = (0, 0)`. -/
def nhekStereoMetric4 (isNorth : Bool) (a₀ : ℝ) : Sym2Field4 :=
  stereoSym2OfPolarData4 isNorth (nhekPolarData4 a₀)

lemma cylSym2OfPolarData4_nhekPolarData4 (a₀ : ℝ) (x : Vec4) :
    cylSym2OfPolarData4 (nhekPolarData4 a₀) x = nhekMetric4 a₀ x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [cylSym2OfPolarData4, nhekPolarData4, nhekMetric4, extKerrGyy, extKerrGpp,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    ring

lemma nhekStereoMetric4_chart_indep (a₀ : ℝ) (z : Vec4) :
    nhekStereoMetric4 false a₀ z = nhekStereoMetric4 true a₀ z := by
  have hyS : stereoY false (z 2) (z 3) = -stereoY true (z 2) (z 3) := by
    unfold stereoY poleSign; simp; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [nhekStereoMetric4, stereoSym2OfPolarData4, nhekPolarData4, extKerrGamma0,
      extKerrGpp, hyS, even_two.neg_pow, Bool.false_eq_true, ↓reduceIte,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      mul_zero, sub_zero, zero_sub, zero_div] <;>
    ring

lemma contDiff_nhekStereoMetric4 (isNorth : Bool) (a₀ : ℝ) (μ ν : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec4 => nhekStereoMetric4 isNorth a₀ z μ ν) := by
  rw [← contDiffOn_univ]
  have huniv : (univ : Set Vec4) = {z : Vec4 | z 1 ∈ (univ : Set ℝ)} := rfl
  rw [huniv]
  have h1p : ∀ p : ℝ × ℝ, 1 + p.2 ^ 2 ≠ 0 := fun p => by positivity
  have hgam : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => extKerrGamma0 a₀ p.2) :=
    contDiff_const.mul (contDiff_const.add (contDiff_snd.pow 2))
  have hgpp : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => extKerrGpp a₀ p.2) :=
    (contDiff_const.mul (contDiff_const.sub (contDiff_snd.pow 2))).div
      (contDiff_const.add (contDiff_snd.pow 2)) h1p
  refine contDiffOn_stereoSym2OfPolarData4 isNorth (nhekPolarData4 a₀) (I := univ)
    ((hgam.neg.add hgpp).mul (contDiff_fst.pow 2)).contDiffOn
    hgam.contDiffOn
    contDiffOn_const
    contDiffOn_const
    (contDiff_fst.mul (contDiff_const.div (contDiff_const.add (contDiff_snd.pow 2)) h1p)).contDiffOn
    contDiffOn_const
    contDiffOn_const
    (contDiff_const.div (contDiff_const.add (contDiff_snd.pow 2)) h1p).contDiffOn
    (((contDiff_const.mul (contDiff_const.add contDiff_snd)).mul
      ((contDiff_snd.pow 2).add contDiff_const)).div
      (contDiff_const.add (contDiff_snd.pow 2)) h1p).contDiffOn
    (((contDiff_const.mul (contDiff_snd.sub contDiff_const)).mul
      ((contDiff_snd.pow 2).add contDiff_const)).div
      (contDiff_const.add (contDiff_snd.pow 2)) h1p).contDiffOn
    μ ν

theorem satisfiesEinsteinVacuum4_nhekStereoMetric4 {a₀ : ℝ} (ha₀ : 0 < a₀) (isNorth : Bool) :
    SatisfiesEinsteinVacuum4 (nhekStereoMetric4 isNorth a₀) univ := by
  have huniv : (univ : Set Vec4) = {z : Vec4 | z 1 ∈ (univ : Set ℝ)} := rfl
  rw [huniv]
  have h1p : ∀ p : ℝ × ℝ, 1 + p.2 ^ 2 ≠ 0 := fun p => by positivity
  have hgam : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => extKerrGamma0 a₀ p.2) :=
    contDiff_const.mul (contDiff_const.add (contDiff_snd.pow 2))
  have hgpp : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => extKerrGpp a₀ p.2) :=
    (contDiff_const.mul (contDiff_const.sub (contDiff_snd.pow 2))).div
      (contDiff_const.add (contDiff_snd.pow 2)) h1p
  have hvac_nhek := satisfiesEinsteinVacuum4_nhekMetric4 ha₀
  have hdom_eq : {x : Vec4 | x 1 ∈ (univ : Set ℝ) ∧ |x 2| < 1} = nhekDomain4 := by
    ext x; simp [nhekDomain4]
  have hfun_eq : cylSym2OfPolarData4 (nhekPolarData4 a₀) = nhekMetric4 a₀ :=
    funext (cylSym2OfPolarData4_nhekPolarData4 a₀)
  refine satisfiesEinsteinVacuum4_stereoSym2OfPolarData4 isNorth (nhekPolarData4 a₀) isOpen_univ
    ((hgam.neg.add hgpp).mul (contDiff_fst.pow 2)).contDiffOn
    hgam.contDiffOn contDiffOn_const contDiffOn_const
    (contDiff_fst.mul (contDiff_const.div (contDiff_const.add (contDiff_snd.pow 2)) h1p)).contDiffOn
    contDiffOn_const contDiffOn_const
    (contDiff_const.div (contDiff_const.add (contDiff_snd.pow 2)) h1p).contDiffOn
    (((contDiff_const.mul (contDiff_const.add contDiff_snd)).mul
      ((contDiff_snd.pow 2).add contDiff_const)).div
      (contDiff_const.add (contDiff_snd.pow 2)) h1p).contDiffOn
    (((contDiff_const.mul (contDiff_snd.sub contDiff_const)).mul
      ((contDiff_snd.pow 2).add contDiff_const)).div
      (contDiff_const.add (contDiff_snd.pow 2)) h1p).contDiffOn
    (by rw [hdom_eq, hfun_eq]; exact hvac_nhek)
    (fun r _ => by
      dsimp [nhekPolarData4, extKerrGamma0]
      have hps : (poleSign isNorth) ^ 2 = 1 := poleSign_sq isNorth
      rw [hps]
      have ha4 : 0 < a₀ ^ 4 := pow_pos ha₀ 4
      linarith)
    (fun r _ => by
      dsimp [nhekPolarData4]
      positivity)

theorem isDegenerateKillingHorizon4_nhekStereoMetric4 {a₀ : ℝ} (ha₀ : 0 < a₀) (isNorth : Bool) :
    IsDegenerateKillingHorizon4 (nhekStereoMetric4 isNorth a₀) horizonGeneratorVec4
      univ {z : Vec4 | z 1 = 0} := by
  have huniv : (univ : Set Vec4) = {z : Vec4 | z 1 ∈ (univ : Set ℝ)} := rfl
  rw [huniv]
  refine isDegenerateKillingHorizon4_stereoSym2OfPolarData4 isNorth (nhekPolarData4 a₀)
    (Set.mem_univ (0 : ℝ))
    (by rw [← huniv]; exact satisfiesEinsteinVacuum4_nhekStereoMetric4 ha₀ isNorth)
    (fun y => by simp [nhekPolarData4])
    (fun y => by
      dsimp [nhekPolarData4]
      have hd : HasDerivAt (fun r : ℝ => (-extKerrGamma0 a₀ y + extKerrGpp a₀ y) * r ^ 2) 0 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (-extKerrGamma0 a₀ y + extKerrGpp a₀ y))
      exact hd.deriv)
    (fun y => ne_of_gt (extKerrGamma0_pos ha₀ y))
    (fun _ => rfl)
    (fun y => by simp [nhekPolarData4])

/-! #### 2.2 Near-horizon boost dilation `D_s`, division-free `dekScaledMetric4`, and the `n = 1`
boosted Kerr mode (`τ₁ = 2 / a₀`) -/

/-- Near-horizon boost dilation `D_s(v, r, z₂, z₃) = (v / s, s * r, z₂, z₃)`. -/
def nhekBoostDilation4 (s : ℝ) (x : Vec4) : Vec4 :=
  mkVec4 (x 0 / s) (s * x 1) (x 2) (x 3)

lemma contDiff_nhekBoostDilation4 (s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (nhekBoostDilation4 s) := by
  have heq : nhekBoostDilation4 s = fun x : Vec4 =>
      (x 0 / s) • basisVec4 0 + (s * x 1) • basisVec4 1 +
        (x 2) • basisVec4 2 + (x 3) • basisVec4 3 := by
    ext x i; fin_cases i <;> simp [nhekBoostDilation4, mkVec4, basisVec4_apply]
  rw [heq]
  exact (((((contDiff_coord4 0).div_const s).smul contDiff_const).add
    ((contDiff_const.mul (contDiff_coord4 1)).smul contDiff_const)).add
    ((contDiff_coord4 2).smul contDiff_const)).add
    ((contDiff_coord4 3).smul contDiff_const)

lemma jacobianMat4_nhekBoostDilation4 (s : ℝ) (x : Vec4) :
    jacobianMat4 (nhekBoostDilation4 s) x =
      !![1 / s, 0, 0, 0;
         0,     s, 0, 0;
         0,     0, 1, 0;
         0,     0, 0, 1] := by
  have hd0 : DifferentiableAt ℝ (fun z : Vec4 => z 0 / s) x :=
    ((contDiff_coord4 (n := 1) 0).div_const s).differentiable one_ne_zero x
  have hd1 : DifferentiableAt ℝ (fun z : Vec4 => s * z 1) x :=
    (contDiff_const.mul (contDiff_coord4 (n := 1) 1)).differentiable one_ne_zero x
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [jacobianMat4, nhekBoostDilation4, mkVec4_zero, mkVec4_one, mkVec4_two,
      mkVec4_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · have h : (fun z : Vec4 => z 0 / s) = fun z : Vec4 => (1 / s) * z 0 := by ext z; ring
    rw [h, pderiv4_const_mul (differentiableAt_coord4 0 x) (1 / s) 0, pderiv4_coord 0 0 x]; simp
  · exact pderiv4_eq_zero_of_indep hd0 fun t => by simp [basisVec4_apply]
  · exact pderiv4_eq_zero_of_indep hd0 fun t => by simp [basisVec4_apply]
  · exact pderiv4_eq_zero_of_indep hd0 fun t => by simp [basisVec4_apply]
  · exact pderiv4_eq_zero_of_indep hd1 fun t => by simp [basisVec4_apply]
  · rw [pderiv4_const_mul (differentiableAt_coord4 1 x) s 1, pderiv4_coord 1 1 x]; simp
  · exact pderiv4_eq_zero_of_indep hd1 fun t => by simp [basisVec4_apply]
  · exact pderiv4_eq_zero_of_indep hd1 fun t => by simp [basisVec4_apply]
  · exact pderiv4_coord 0 2 x
  · exact pderiv4_coord 1 2 x
  · exact pderiv4_coord 2 2 x
  · exact pderiv4_coord 3 2 x
  · exact pderiv4_coord 0 3 x
  · exact pderiv4_coord 1 3 x
  · exact pderiv4_coord 2 3 x
  · exact pderiv4_coord 3 3 x

lemma det_jacobianMat4_nhekBoostDilation4 {s : ℝ} (hs : s ≠ 0) (x : Vec4) :
    (jacobianMat4 (nhekBoostDilation4 s) x).det = 1 := by
  rw [jacobianMat4_nhekBoostDilation4 s x, det_block2_2_mat4]
  field_simp [hs]
  ring

/-- Division-free 1-parameter rescaled distorted extremal Kerr family `D_s^* G_{a₀, N, q}`, smooth
across `s = 0` with `s = 0` limit `nhekMetric4 a₀`. -/
def dekScaledMetric4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (s : ℝ) (x : Vec4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let y := x 2
  let rs := s * r
  let den := dekDen a₀ N q rs y
  let g00 := (-a₀ ^ 2 * r ^ 2 * (a₀ ^ 2 * (y ^ 4 + 6 * y ^ 2 - 3) +
      (4 * a₀ * rs + rs ^ 2) * (y ^ 2 - 1)) +
      a₀ ^ 2 * dekDDt a₀ N q rs y * s ^ 2 * r ^ 4) / den
  let g01 := dekF01 a₀ N q rs y / den
  let g03 := (-a₀ * r * (y ^ 2 - 1) * (4 * a₀ ^ 3 + a₀ ^ 2 * rs * (y ^ 2 + 7) +
      4 * a₀ * rs ^ 2 + rs ^ 3) +
      a₀ * dekDDt a₀ N q rs y * s ^ 3 * r ^ 4 +
      4 * a₀ ^ 2 * s ^ 2 * r ^ 3 * dekCombCt a₀ N q rs y) / den
  let g11 := s ^ 2 * dekF11 a₀ N q rs y / den
  let g13 := s * dekF13 a₀ N q rs y / den
  let g22 := dekBs a₀ N q rs y * dekEVs N q rs y / (dekEUs N q rs y * (1 - y ^ 2))
  let g33 := dekF33 a₀ N q rs y / den
  !![g00, g01, 0,   g03;
     g01, g11, 0,   g13;
     0,   0,   g22, 0;
     g03, g13, 0,   g33]

lemma dekScaledMetric4_eq_pullback (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) {s : ℝ} (hs : s ≠ 0) (x : Vec4) :
    dekScaledMetric4 a₀ N q s x =
      pullbackSym2_4 (nhekBoostDilation4 s) (distortedExtremalKerrMetric4 a₀ N q) x := by
  have hl : ∀ a u d : ℝ, a * (u / d) = (a * u) / d := fun _ _ _ => by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
  have hr : ∀ u d b : ℝ, (u / d) * b = (u * b) / d := fun _ _ _ => by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
  unfold pullbackSym2_4
  rw [jacobianMat4_nhekBoostDilation4 s x]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [dekScaledMetric4, distortedExtremalKerrMetric4, nhekBoostDilation4,
      dekF00, dekF03, mkVec4_one, mkVec4_two, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, one_div, hl, hr, zero_div] <;>
    try field_simp [hs]

lemma dekScaledMetric4_zero {a₀ : ℝ} (ha₀ : a₀ ≠ 0) (N : ℕ) (q : ℕ → ℝ) (x : Vec4) :
    dekScaledMetric4 a₀ N q 0 x = nhekMetric4 a₀ x := by
  have ha2 : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 ha₀
  have h1p : 1 + (x 2) ^ 2 ≠ 0 := by positivity
  have h1p' : (x 2) ^ 2 + 1 ≠ 0 := by positivity
  have hEUs0 : dekEUs N q 0 (x 2) = 1 := by simp [dekEUs]
  have hEVs0 : dekEVs N q 0 (x 2) = 1 := by simp [dekEVs]
  have hBs0 : dekBs a₀ N q 0 (x 2) = a₀ ^ 2 * (1 + (x 2) ^ 2) := by
    unfold dekBs; simp; ring
  have hDen0 : dekDen a₀ N q 0 (x 2) = a₀ ^ 2 * (1 + (x 2) ^ 2) := by
    unfold dekDen; rw [hEUs0, hBs0]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [dekScaledMetric4, nhekMetric4, dekF01, dekF33, extKerrGamma0, extKerrGyy,
      extKerrGpp, zero_mul, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
      zero_pow (by norm_num : 4 ≠ 0), mul_zero, add_zero, sub_zero, zero_div,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    try (
      try rw [show dekDen a₀ N q 0 (x 2) = a₀ ^ 2 * (1 + (x 2) ^ 2) from hDen0]
      try rw [show dekBs a₀ N q 0 (x 2) = a₀ ^ 2 * (1 + (x 2) ^ 2) from hBs0,
              show dekEVs N q 0 (x 2) = 1 from hEVs0,
              show dekEUs N q 0 (x 2) = 1 from hEUs0]
      apply sub_eq_zero.mp
      field_simp [ha2, h1p, h1p']
      ring)

/-- Explicit division-free difference `(D_s^* G_Kerr - g_NHEK) / s` for extremal Kerr (`q = 0`). -/
def extremalKerrScaledRem4 (a₀ s : ℝ) (x : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let y := x 2
  let rs := s * r
  let B := (a₀ + rs) ^ 2 + a₀ ^ 2 * y ^ 2
  let S := 1 + y ^ 2
  let d00 := -2 * a₀ ^ 2 * r ^ 3 * (a₀ * y ^ 4 - 6 * a₀ * y ^ 2 + a₀ - 3 * rs * y ^ 2 + rs) /
    (S * B)
  let d03 := -a₀ * r ^ 2 * (y ^ 2 - 1) *
    (a₀ ^ 2 * y ^ 4 + 8 * a₀ ^ 2 * y ^ 2 - a₀ ^ 2 + 4 * a₀ * rs * y ^ 2 +
      rs ^ 2 * y ^ 2 + rs ^ 2) / (S * B)
  let d13 := a₀ * (y ^ 2 - 1)
  let d22 := r * (2 * a₀ + rs) / (1 - y ^ 2)
  let d33 := -r * (y ^ 2 - 1) *
    (8 * a₀ ^ 3 * y ^ 2 + a₀ ^ 2 * rs * y ^ 4 + 8 * a₀ ^ 2 * rs * y ^ 2 + 3 * a₀ ^ 2 * rs +
      4 * a₀ * rs ^ 2 * y ^ 2 + 4 * a₀ * rs ^ 2 + rs ^ 3 * y ^ 2 + rs ^ 3) / (S * B)
  !![d00, 0,   0,   d03;
     0,   0,   0,   d13;
     0,   0,   d22, 0;
     d03, d13, 0,   d33]

lemma dekZero_helpers (a₀ r y : ℝ) :
    dekEUs 2 (fun _ => 0) r y = 1 ∧
    dekEVs 2 (fun _ => 0) r y = 1 ∧
    dekUp 2 (fun _ => 0) r y = 0 ∧
    dekVp 2 (fun _ => 0) r y = 0 ∧
    dekDB a₀ 2 (fun _ => 0) r y = 0 ∧
    dekDCt a₀ 2 (fun _ => 0) r y = 0 ∧
    dekDDt a₀ 2 (fun _ => 0) r y = 0 ∧
    dekDA3 a₀ 2 (fun _ => 0) r y = 0 ∧
    dekCombCt a₀ 2 (fun _ => 0) r y = 0 ∧
    dekBs a₀ 2 (fun _ => 0) r y = (a₀ + r) ^ 2 + a₀ ^ 2 * y ^ 2 ∧
    dekDen a₀ 2 (fun _ => 0) r y = (a₀ + r) ^ 2 + a₀ ^ 2 * y ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp [dekSh, dekUp, dekVp, dekDA3, dekDB, dekDCt, dekDDt, dekEUs, dekEVs, dekBs, dekDen,
      dekCombCt]; try ring)

lemma dekScaledMetric4_kerr_eq_add_rem {a₀ s : ℝ} {x : Vec4}
    (hB : (a₀ + s * x 1) ^ 2 + a₀ ^ 2 * (x 2) ^ 2 ≠ 0) (hx : x ∈ nhekDomain4) :
    dekScaledMetric4 a₀ 2 (fun _ => 0) s x =
      nhekMetric4 a₀ x + (s ^ 1) • extremalKerrScaledRem4 a₀ s x := by
  have h1p : 1 + (x 2) ^ 2 ≠ 0 := by positivity
  have h1my : 1 - (x 2) ^ 2 ≠ 0 := ne_of_gt (one_sub_sq_pos_of_mem_nhekDomain4 hx)
  obtain ⟨hEUs, hEVs, hUp, hVp, hDB, _, hDDt, hDA3, hComb, hBs, hDen⟩ :=
    dekZero_helpers a₀ (s * x 1) (x 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [dekScaledMetric4, nhekMetric4, extremalKerrScaledRem4,
      dekF01, dekF11, dekF13, dekF33, extKerrGamma0, extKerrGyy, extKerrGpp,
      pow_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      mul_zero, add_zero, zero_add] <;>
    try (
      simp only [show dekEUs 2 (fun _ => 0) (s * x 1) (x 2) = 1 from hEUs,
        show dekEVs 2 (fun _ => 0) (s * x 1) (x 2) = 1 from hEVs,
        show dekUp 2 (fun _ => 0) (s * x 1) (x 2) = 0 from hUp,
        show dekVp 2 (fun _ => 0) (s * x 1) (x 2) = 0 from hVp,
        show dekDB a₀ 2 (fun _ => 0) (s * x 1) (x 2) = 0 from hDB,
        show dekDDt a₀ 2 (fun _ => 0) (s * x 1) (x 2) = 0 from hDDt,
        show dekDA3 a₀ 2 (fun _ => 0) (s * x 1) (x 2) = 0 from hDA3,
        show dekCombCt a₀ 2 (fun _ => 0) (s * x 1) (x 2) = 0 from hComb,
        show dekBs a₀ 2 (fun _ => 0) (s * x 1) (x 2) = (a₀ + s * x 1) ^ 2 + a₀ ^ 2 * (x 2) ^ 2
          from hBs,
        show dekDen a₀ 2 (fun _ => 0) (s * x 1) (x 2) = (a₀ + s * x 1) ^ 2 + a₀ ^ 2 * (x 2) ^ 2
          from hDen]
      generalize hB_eq : (a₀ + s * x 1) ^ 2 + a₀ ^ 2 * (x 2) ^ 2 = B at hB ⊢
      apply sub_eq_zero.mp
      field_simp [hB, h1p, h1my]
      rw [← hB_eq]
      ring)

/-- First-order (`n = 1`) boosted extremal Kerr Gaussian-null metric perturbation around
`nhekMetric4 a₀` (matching Li–Lucietti eq. (78) with constant positive expansion trace
`τ₁ = 2 / a₀`). -/
def nhekKerrFirstOrderF (a₀ y : ℝ) : ℝ :=
  -a₀ * (y ^ 6 + 7 * y ^ 4 - 21 * y ^ 2 + 5) / (1 + y ^ 2) ^ 2

def nhekKerrFirstOrderHy (a₀ y : ℝ) : ℝ :=
  2 * a₀ * y * (2 - y ^ 2) / (1 + y ^ 2)

def nhekKerrFirstOrderHp (a₀ y : ℝ) : ℝ :=
  a₀ * (1 - y ^ 2) * (y ^ 4 + 10 * y ^ 2 - 3) / (1 + y ^ 2) ^ 2

def nhekKerrFirstOrderQ11 (a₀ y : ℝ) : ℝ :=
  (1 - y ^ 2) / (a₀ * (1 + y ^ 2))

def nhekKerrFirstOrderQ12 (a₀ y : ℝ) : ℝ :=
  y * (1 - y ^ 2) / (a₀ * (1 + y ^ 2))

def nhekKerrFirstOrderPert4 (a₀ : ℝ) : Sym2Field4 :=
  nhekTransversePert4 a₀ 1
    (fun y _ => nhekKerrFirstOrderF a₀ y)
    (fun y _ => nhekKerrFirstOrderHy a₀ y)
    (fun y _ => nhekKerrFirstOrderHp a₀ y)
    (fun _ _ => 2 / a₀)
    (fun y _ => nhekKerrFirstOrderQ11 a₀ y)
    (fun y _ => nhekKerrFirstOrderQ12 a₀ y)

/-- Gauge vector field `X_Kerr = -(r² (1 - y²) / (2 a₀ (1 + y²))) ∂_r + (r (1 + y²) / (4 a₀)) ∂_φ`
putting the first-order (`n = 1`) `extremalKerrMetric4 a₀` blowup into Gaussian-null radial gauge. -/
def nhekKerrGaugeVec4 (a₀ : ℝ) (x : Vec4) : Vec4 :=
  let r := x 1
  let y := x 2
  mkVec4 0 (-r ^ 2 * (1 - y ^ 2) / (2 * a₀ * (1 + y ^ 2))) 0 (r * (1 + y ^ 2) / (4 * a₀))

lemma contDiff_nhekKerrGaugeVec4 (a₀ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (nhekKerrGaugeVec4 a₀) := by
  have heq : nhekKerrGaugeVec4 a₀ = fun x : Vec4 =>
      (-(x 1) ^ 2 * (1 - (x 2) ^ 2) / (2 * a₀ * (1 + (x 2) ^ 2))) • basisVec4 1 +
      (x 1 * (1 + (x 2) ^ 2) / (4 * a₀)) • basisVec4 3 := by
    ext x i; fin_cases i <;> simp [nhekKerrGaugeVec4, mkVec4, basisVec4_apply]
  rw [heq]
  by_cases ha : a₀ = 0
  · subst ha
    have h0 : (fun x : Vec4 =>
        (-(x 1) ^ 2 * (1 - (x 2) ^ 2) / (2 * (0 : ℝ) * (1 + (x 2) ^ 2))) • basisVec4 1 +
        (x 1 * (1 + (x 2) ^ 2) / (4 * (0 : ℝ))) • basisVec4 3) = fun _ => 0 := by
      ext x i; simp
    rw [h0]; exact contDiff_const
  · have hden : ∀ x : Vec4, 2 * a₀ * (1 + (x 2) ^ 2) ≠ 0 := fun x =>
      mul_ne_zero (mul_ne_zero two_ne_zero ha) (by positivity)
    have hc1 : ContDiff ℝ (⊤ : ℕ∞)
        (fun x : Vec4 => -(x 1) ^ 2 * (1 - (x 2) ^ 2) / (2 * a₀ * (1 + (x 2) ^ 2))) :=
      ((((contDiff_coord4 1).pow 2).neg).mul (contDiff_const.sub ((contDiff_coord4 2).pow 2))).div
        (contDiff_const.mul (contDiff_const.add ((contDiff_coord4 2).pow 2))) hden
    have hc3 : ContDiff ℝ (⊤ : ℕ∞)
        (fun x : Vec4 => x 1 * (1 + (x 2) ^ 2) / (4 * a₀)) :=
      ((contDiff_coord4 1).mul (contDiff_const.add ((contDiff_coord4 2).pow 2))).div_const (4 * a₀)
    exact (hc1.smul contDiff_const).add (hc3.smul contDiff_const)

/-- Exact geometric decomposition of `nhekKerrFirstOrderPert4 a₀`:
`H_Kerr = (d/ds)|_{s=0}(D_s^* G_Kerr) + ℒ_{X_Kerr} g_NHEK` on `nhekDomain4`. -/
lemma nhekKerrFirstOrderPert4_eq_rem0_add_lie {a₀ : ℝ} (ha₀ : 0 < a₀)
    {x : Vec4} (hx : x ∈ nhekDomain4) :
    nhekKerrFirstOrderPert4 a₀ x =
      extremalKerrScaledRem4 a₀ 0 x +
        Matrix.of (lieDerivMetric4 (nhekKerrGaugeVec4 a₀) (nhekMetric4 a₀) x) := by
  set r := x 1
  set y := x 2
  have ha : a₀ ≠ 0 := ne_of_gt ha₀
  have ha2 : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have h1p : 1 + y ^ 2 ≠ 0 := by positivity
  have h1my : 1 - y ^ 2 ≠ 0 := ne_of_gt (one_sub_sq_pos_of_mem_nhekDomain4 hx)
  have h2a1p : 2 * a₀ * (1 + y ^ 2) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero ha) h1p
  have hXd : ∀ i : Fin 4, DifferentiableAt ℝ (fun z : Vec4 => nhekKerrGaugeVec4 a₀ z i) x :=
    fun i => (((contDiff_coord4 (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) i).comp
      (contDiff_nhekKerrGaugeVec4 a₀)).contDiffAt).differentiableAt (by simp)
  have hpX1_1 : pderiv4 1 (fun z : Vec4 => nhekKerrGaugeVec4 a₀ z 1) x =
      -2 * r * (1 - y ^ 2) / (2 * a₀ * (1 + y ^ 2)) := by
    refine pderiv4_eq_of_hasDerivAt (hXd 1) ?_
    have hsh : (fun t : ℝ => nhekKerrGaugeVec4 a₀ (x + t • basisVec4 1) 1) =
        fun t : ℝ => -(r + t) ^ 2 * (1 - y ^ 2) / (2 * a₀ * (1 + y ^ 2)) := by
      ext t; simp [nhekKerrGaugeVec4, basisVec4_apply, r, y]
    rw [hsh]
    exact ((((((hasDerivAt_id (0 : ℝ)).const_add r).pow 2).neg).mul_const (1 - y ^ 2)).div_const
      (2 * a₀ * (1 + y ^ 2))).congr_deriv (by simp)
  have hpX1_2 : pderiv4 2 (fun z : Vec4 => nhekKerrGaugeVec4 a₀ z 1) x =
      2 * r ^ 2 * y / (a₀ * (1 + y ^ 2) ^ 2) := by
    refine pderiv4_eq_of_hasDerivAt (hXd 1) ?_
    have hsh : (fun t : ℝ => nhekKerrGaugeVec4 a₀ (x + t • basisVec4 2) 1) =
        fun t : ℝ => -r ^ 2 * (1 - (y + t) ^ 2) / (2 * a₀ * (1 + (y + t) ^ 2)) := by
      ext t; simp [nhekKerrGaugeVec4, basisVec4_apply, r, y]
    rw [hsh]
    have hyt : HasDerivAt (fun t : ℝ => (y + t) ^ 2) (2 * y) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add y).pow 2).congr_deriv (by simp)
    have hnum : HasDerivAt (fun t : ℝ => -r ^ 2 * (1 - (y + t) ^ 2)) (2 * r ^ 2 * y) 0 :=
      ((hyt.const_sub (1 : ℝ)).const_mul (-r ^ 2)).congr_deriv (by ring)
    have hden : HasDerivAt (fun t : ℝ => 2 * a₀ * (1 + (y + t) ^ 2)) (4 * a₀ * y) 0 :=
      ((hyt.const_add (1 : ℝ)).const_mul (2 * a₀)).congr_deriv (by ring)
    exact (hnum.div hden (by simpa [y] using h2a1p)).congr_deriv
      (by field_simp [ha, h1p, h2a1p]; ring)
  have hpX1_0 : pderiv4 0 (fun z : Vec4 => nhekKerrGaugeVec4 a₀ z 1) x = 0 :=
    pderiv4_eq_zero_of_indep (hXd 1) fun t => by simp [nhekKerrGaugeVec4, basisVec4_apply]
  have hpX1_3 : pderiv4 3 (fun z : Vec4 => nhekKerrGaugeVec4 a₀ z 1) x = 0 :=
    pderiv4_eq_zero_of_indep (hXd 1) fun t => by simp [nhekKerrGaugeVec4, basisVec4_apply]
  have hpX3_1 : pderiv4 1 (fun z : Vec4 => nhekKerrGaugeVec4 a₀ z 3) x =
      (1 + y ^ 2) / (4 * a₀) := by
    refine pderiv4_eq_of_hasDerivAt (hXd 3) ?_
    have hsh : (fun t : ℝ => nhekKerrGaugeVec4 a₀ (x + t • basisVec4 1) 3) =
        fun t : ℝ => (r + t) * (1 + y ^ 2) / (4 * a₀) := by
      ext t; simp [nhekKerrGaugeVec4, basisVec4_apply, r, y]
    rw [hsh]
    exact ((((hasDerivAt_id (0 : ℝ)).const_add r).mul_const (1 + y ^ 2)).div_const
      (4 * a₀)).congr_deriv (by ring)
  have hpX3_2 : pderiv4 2 (fun z : Vec4 => nhekKerrGaugeVec4 a₀ z 3) x =
      r * y / (2 * a₀) := by
    refine pderiv4_eq_of_hasDerivAt (hXd 3) ?_
    have hsh : (fun t : ℝ => nhekKerrGaugeVec4 a₀ (x + t • basisVec4 2) 3) =
        fun t : ℝ => r * (1 + (y + t) ^ 2) / (4 * a₀) := by
      ext t; simp [nhekKerrGaugeVec4, basisVec4_apply, r, y]
    rw [hsh]
    have hyt : HasDerivAt (fun t : ℝ => (y + t) ^ 2) (2 * y) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add y).pow 2).congr_deriv (by simp)
    exact (((hyt.const_add (1 : ℝ)).const_mul r).div_const (4 * a₀)).congr_deriv
      (by field_simp [ha]; ring)
  have hpX3_0 : pderiv4 0 (fun z : Vec4 => nhekKerrGaugeVec4 a₀ z 3) x = 0 :=
    pderiv4_eq_zero_of_indep (hXd 3) fun t => by simp [nhekKerrGaugeVec4, basisVec4_apply]
  have hpX3_3 : pderiv4 3 (fun z : Vec4 => nhekKerrGaugeVec4 a₀ z 3) x = 0 :=
    pderiv4_eq_zero_of_indep (hXd 3) fun t => by simp [nhekKerrGaugeVec4, basisVec4_apply]
  have hpX0 : ∀ μ : Fin 4, pderiv4 μ (fun z : Vec4 => nhekKerrGaugeVec4 a₀ z 0) x = 0 := by
    intro μ
    have h0 : (fun z : Vec4 => nhekKerrGaugeVec4 a₀ z 0) = fun _ => (0 : ℝ) := by
      ext z; simp [nhekKerrGaugeVec4]
    rw [h0]; exact pderiv4_const μ 0 x
  have hpX2 : ∀ μ : Fin 4, pderiv4 μ (fun z : Vec4 => nhekKerrGaugeVec4 a₀ z 2) x = 0 := by
    intro μ
    have h0 : (fun z : Vec4 => nhekKerrGaugeVec4 a₀ z 2) = fun _ => (0 : ℝ) := by
      ext z; simp [nhekKerrGaugeVec4]
    rw [h0]; exact pderiv4_const μ 0 x
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.of_apply, lieDerivMetric4, Fin.sum_univ_four,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      pderiv4_nhekMetric4 a₀ hx, hpX0, hpX2, hpX1_0, hpX1_1, hpX1_2, hpX1_3,
      hpX3_0, hpX3_1, hpX3_2, hpX3_3] <;>
    simp only [nhekKerrFirstOrderPert4, nhekTransversePert4,
      nhekKerrFirstOrderF, nhekKerrFirstOrderHy, nhekKerrFirstOrderHp,
      nhekKerrFirstOrderQ11, nhekKerrFirstOrderQ12,
      extremalKerrScaledRem4, nhekMetric4, nhekKerrGaugeVec4,
      extKerrGamma0, extKerrGyy, extKerrGpp,
      mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, zero_mul, mul_zero, add_zero, zero_add] <;>
    try (
      dsimp only [r, y] at ha ha2 h1p h1my ⊢
      apply sub_eq_zero.mp
      field_simp [ha, ha2, h1p, h1my]
      ring)

/-- **Exact 16-component linearized Einstein vacuum satisfaction of `nhekKerrFirstOrderPert4`**:
For every `a₀ > 0`, the first-order (`n = 1`) boosted extremal Kerr mode (`τ₁ = 2 / a₀`) solves
`linearizedRicci4 (nhekMetric4 a₀) (nhekKerrFirstOrderPert4 a₀) x μ ν = 0` on `nhekDomain4`. -/
theorem linearizedRicci4_nhekKerrFirstOrderPert4_eq_zero {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∀ x ∈ nhekDomain4, ∀ μ ν : Fin 4,
      linearizedRicci4 (nhekMetric4 a₀) (nhekKerrFirstOrderPert4 a₀) x μ ν = 0 := by
  intro x hx
  let Rmax : ℝ := |x 1| + 1
  have hRmax_pos : 0 < Rmax := by dsimp [Rmax]; positivity
  let δ : ℝ := a₀ / (2 * Rmax)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  let W : Set Vec4 := {z : Vec4 | |z 1| < Rmax ∧ |z 2| < 1}
  have hW_open : IsOpen W :=
    (isOpen_lt (continuous_abs.comp (coordCLM4 1).continuous) continuous_const).inter
      isOpen_nhekDomain4
  have hx_W : x ∈ W := ⟨by dsimp [Rmax]; linarith, hx⟩
  have hW_sub : W ⊆ nhekDomain4 := fun _ hz => hz.2
  have hB_pos : ∀ p ∈ Ioo (-δ) δ ×ˢ W,
      0 < (a₀ + p.1 * (p.2 1)) ^ 2 + a₀ ^ 2 * (p.2 2) ^ 2 := by
    rintro ⟨s, z⟩ ⟨hs, hz1, _⟩
    have hs_abs : |s| < δ := abs_lt.mpr hs
    have hsr : |s * z 1| < a₀ / 2 := by
      rw [abs_mul]
      calc |s| * |z 1| ≤ |s| * Rmax := mul_le_mul_of_nonneg_left (le_of_lt hz1) (abs_nonneg s)
        _ < δ * Rmax := mul_lt_mul_of_pos_right hs_abs hRmax_pos
        _ = a₀ / 2 := by dsimp [δ]; field_simp [ne_of_gt hRmax_pos]
    have hars : a₀ / 2 < a₀ + s * z 1 := by
      have := (abs_lt.mp hsr).1; linarith
    have h1 : 0 < (a₀ + s * z 1) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith [sq_nonneg (a₀ * z 2)]
  -- Joint smoothness of `extremalKerrScaledRem4 a₀` on `Ioo (-δ) δ ×ˢ W`:
  have hRem_cd : ∀ a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => extremalKerrScaledRem4 a₀ p.1 p.2 a b)
        (Ioo (-δ) δ ×ˢ W) := by
    let U := Ioo (-δ) δ ×ˢ W
    have hs_c : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.1) U := contDiffOn_fst
    have hr_c : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.2 1) U :=
      (contDiff_coord4 1).comp_contDiffOn contDiffOn_snd
    have hy_c : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.2 2) U :=
      (contDiff_coord4 2).comp_contDiffOn contDiffOn_snd
    have hrs_c := hs_c.mul hr_c
    have hS_c : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => 1 + (p.2 2) ^ 2) U :=
      contDiffOn_const.add (hy_c.pow 2)
    have hB_c : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 => (a₀ + p.1 * (p.2 1)) ^ 2 + a₀ ^ 2 * (p.2 2) ^ 2) U :=
      ((contDiffOn_const.add hrs_c).pow 2).add (contDiffOn_const.mul (hy_c.pow 2))
    have hSB_ne : ∀ p ∈ U,
        (1 + (p.2 2) ^ 2) * ((a₀ + p.1 * (p.2 1)) ^ 2 + a₀ ^ 2 * (p.2 2) ^ 2) ≠ 0 :=
      fun p hp => mul_ne_zero (by positivity) (ne_of_gt (hB_pos p hp))
    have h1my_ne : ∀ p ∈ U, 1 - (p.2 2) ^ 2 ≠ 0 :=
      fun p hp => ne_of_gt (one_sub_sq_pos_of_mem_nhekDomain4 hp.2.2)
    have cd00 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 => extremalKerrScaledRem4 a₀ p.1 p.2 0 0) U := by
      dsimp [extremalKerrScaledRem4]
      exact (((contDiffOn_const.mul (hr_c.pow 3)).mul
        ((((contDiffOn_const.mul (hy_c.pow 4)).sub (contDiffOn_const.mul (hy_c.pow 2))).add
          contDiffOn_const).sub ((contDiffOn_const.mul hrs_c).mul (hy_c.pow 2)) |>.add hrs_c)).div
        (hS_c.mul hB_c) hSB_ne)
    have cd03 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 => extremalKerrScaledRem4 a₀ p.1 p.2 0 3) U := by
      dsimp [extremalKerrScaledRem4]
      exact ((((contDiffOn_const.mul (hr_c.pow 2)).mul ((hy_c.pow 2).sub contDiffOn_const)).mul
        ((((((contDiffOn_const.mul (hy_c.pow 4)).add
          (contDiffOn_const.mul (hy_c.pow 2))).sub contDiffOn_const).add
          ((contDiffOn_const.mul hrs_c).mul (hy_c.pow 2))).add
          ((hrs_c.pow 2).mul (hy_c.pow 2))).add (hrs_c.pow 2))).div
        (hS_c.mul hB_c) hSB_ne)
    have cd13 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 => extremalKerrScaledRem4 a₀ p.1 p.2 1 3) U := by
      dsimp [extremalKerrScaledRem4]
      exact contDiffOn_const.mul ((hy_c.pow 2).sub contDiffOn_const)
    have cd22 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 => extremalKerrScaledRem4 a₀ p.1 p.2 2 2) U := by
      dsimp [extremalKerrScaledRem4]
      exact (hr_c.mul (contDiffOn_const.add hrs_c)).div
        (contDiffOn_const.sub (hy_c.pow 2)) h1my_ne
    have cd33 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 => extremalKerrScaledRem4 a₀ p.1 p.2 3 3) U := by
      dsimp [extremalKerrScaledRem4]
      exact (((hr_c.neg.mul ((hy_c.pow 2).sub contDiffOn_const)).mul
        ((((((((contDiffOn_const.mul (hy_c.pow 2)).add
          ((contDiffOn_const.mul hrs_c).mul (hy_c.pow 4))).add
          ((contDiffOn_const.mul hrs_c).mul (hy_c.pow 2))).add
          (contDiffOn_const.mul hrs_c)).add
          ((contDiffOn_const.mul (hrs_c.pow 2)).mul (hy_c.pow 2))).add
          (contDiffOn_const.mul (hrs_c.pow 2))).add
          ((hrs_c.pow 3).mul (hy_c.pow 2))).add (hrs_c.pow 3))).div
        (hS_c.mul hB_c) hSB_ne)
    intro a b
    fin_cases a <;> fin_cases b <;>
      first | exact cd00 | exact cd03 | exact cd13 | exact cd22 | exact cd33 |
        (dsimp [extremalKerrScaledRem4]; exact contDiffOn_const)
  have hg₀_cd : ∀ a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => nhekMetric4 a₀ p.2 a b)
        (Ioo (-δ) δ ×ˢ W) :=
    fun a b => ((contDiffOn_nhekMetric4 a₀ a b).mono hW_sub).comp contDiffOn_snd
      fun _ hp => hp.2
  have hvac_nhek := satisfiesEinsteinVacuum4_nhekMetric4 ha₀
  have hvac_kerr := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ 2 (fun _ => 0)
  have hdet₀ : (nhekMetric4 a₀ x).det ≠ 0 :=
    ne_of_lt (hvac_nhek.lorentzian x hx).det_neg
  have hric_fam : ∀ s ∈ Ioo (-δ) δ, s ≠ 0 →
      ∀ μ ν : Fin 4,
        ricci4 (fun z => nhekMetric4 a₀ z + (s ^ 1) • extremalKerrScaledRem4 a₀ s z) x μ ν =
          ricci4 (nhekMetric4 a₀) x μ ν := by
    intro s hs hs_ne μ ν
    rw [hvac_nhek.ricci_zero x hx μ ν]
    have hmaps_s : MapsTo (nhekBoostDilation4 s) W
        (distortedExtremalKerrDomain4 a₀ 2 (fun _ => 0)) := by
      intro z hz
      refine ⟨?_, ?_⟩
      · change |z 2| < 1; exact hz.2
      · change 0 < distortedExtremalKerrB a₀ 2 (fun _ => 0) (s * z 1) (z 2)
        rw [← dekBs_eq_distortedExtremalKerrB, (dekZero_helpers a₀ (s * z 1) (z 2)).2.2.2.2.2.2.2.2.2.1]
        exact hB_pos (s, z) ⟨hs, hz⟩
    have hcongr_W : ∀ z ∈ W,
        nhekMetric4 a₀ z + (s ^ 1) • extremalKerrScaledRem4 a₀ s z =
          pullbackSym2_4 (nhekBoostDilation4 s) (distortedExtremalKerrMetric4 a₀ 2 (fun _ => 0)) z := by
      intro z hz
      rw [← dekScaledMetric4_kerr_eq_add_rem (ne_of_gt (hB_pos (s, z) ⟨hs, hz⟩)) hz.2,
        dekScaledMetric4_eq_pullback a₀ 2 (fun _ => 0) hs_ne z]
    have hric_congr :
        ricci4 (fun z => nhekMetric4 a₀ z + (s ^ 1) • extremalKerrScaledRem4 a₀ s z) x μ ν =
          ricci4 (pullbackSym2_4 (nhekBoostDilation4 s)
            (distortedExtremalKerrMetric4 a₀ 2 (fun _ => 0))) x μ ν :=
      ricci4_congr_open hW_open hcongr_W hx_W μ ν
    rw [hric_congr]
    have h2top : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
    have h3top : (3 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
    have hJ_unit : IsUnit (jacobianMat4 (nhekBoostDilation4 s) x).det := by
      rw [det_jacobianMat4_nhekBoostDilation4 hs_ne x]; exact isUnit_one
    have hx_kerr : nhekBoostDilation4 s x ∈ distortedExtremalKerrDomain4 a₀ 2 (fun _ => 0) :=
      hmaps_s hx_W
    have hG_unit :
        IsUnit (distortedExtremalKerrMetric4 a₀ 2 (fun _ => 0) (nhekBoostDilation4 s x)).det :=
      isUnit_iff_ne_zero.mpr (ne_of_lt (hvac_kerr.lorentzian _ hx_kerr).det_neg)
    rw [ricci4_pullback_on hW_open hvac_kerr.isOpen_domain hmaps_s
      ((contDiff_nhekBoostDilation4 s).contDiffOn.of_le h3top)
      (fun p q => (hvac_kerr.smooth p q).of_le h2top)
      (fun z hz => (hvac_kerr.lorentzian z hz).isSymm)
      hx_W hJ_unit hG_unit μ ν]
    simp [hvac_kerr.ricci_zero _ hx_kerr]
  have hrem0_zero := linearizedRicci4_zero_of_family_diff (g₂ := fun _ => nhekMetric4 a₀)
    (Δ := extremalKerrScaledRem4 a₀) (by positivity : 0 < δ) (le_refl 1) hW_open hx_W
    hg₀_cd hRem_cd hdet₀ hric_fam
  have hlie_zero := linearizedRicci4_lieDerivMetric4_eq_zero hvac_nhek
    (contDiff_nhekKerrGaugeVec4 a₀).contDiffOn x hx
  intro μ ν
  have h2top : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith [show 0 < δ by positivity], by positivity⟩
  have hrem0_cd2 : ∀ a b : Fin 4,
      ContDiffOn ℝ 2 (fun z => extremalKerrScaledRem4 a₀ 0 z a b) W := fun a b =>
    ((hRem_cd a b).comp (contDiffOn_const.prodMk contDiffOn_id) fun z hz => ⟨h0_mem, hz⟩).of_le h2top
  have hlie_cd2 : ∀ a b : Fin 4,
      ContDiffOn ℝ 2
        (fun z => Matrix.of (lieDerivMetric4 (nhekKerrGaugeVec4 a₀) (nhekMetric4 a₀) z) a b) W := by
    intro a b
    have hX_cd : ContDiffOn ℝ (⊤ : ℕ∞) (nhekKerrGaugeVec4 a₀) nhekDomain4 :=
      (contDiff_nhekKerrGaugeVec4 a₀).contDiffOn
    have hL_top : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => lieDerivMetric4 (nhekKerrGaugeVec4 a₀) (nhekMetric4 a₀) z a b) nhekDomain4 := by
      unfold lieDerivMetric4
      refine ((ContDiffOn.sum fun σ _ =>
        ((contDiff_coord4 σ).comp_contDiffOn hX_cd).mul
          (contDiffOn_pderiv4_top σ isOpen_nhekDomain4 (hvac_nhek.smooth a b))).add
        (ContDiffOn.sum fun σ _ =>
          (hvac_nhek.smooth σ b).mul
            (contDiffOn_pderiv4_top a isOpen_nhekDomain4
              ((contDiff_coord4 σ).comp_contDiffOn hX_cd)))).add
        (ContDiffOn.sum fun σ _ =>
          (hvac_nhek.smooth a σ).mul
            (contDiffOn_pderiv4_top b isOpen_nhekDomain4
              ((contDiff_coord4 σ).comp_contDiffOn hX_cd)))
    exact (hL_top.mono hW_sub).of_le h2top
  have hKerr_cd2 : ∀ a b : Fin 4,
      ContDiffOn ℝ 2 (fun z => nhekKerrFirstOrderPert4 a₀ z a b) W := fun a b =>
    ((hrem0_cd2 a b).add (hlie_cd2 a b)).congr fun z hz =>
      congr_fun (congr_fun (nhekKerrFirstOrderPert4_eq_rem0_add_lie ha₀ hz.2) a) b
  have hg₀_W2 : ∀ a b : Fin 4, ContDiffOn ℝ 2 (fun z => nhekMetric4 a₀ z a b) W :=
    fun a b => ((hvac_nhek.smooth a b).mono hW_sub).of_le h2top
  rw [linearizedRicci4_eq_palatiniRicci4 hW_open hx_W hg₀_W2 hKerr_cd2 hdet₀ μ ν,
    palatiniRicci4_congr_on_open hW_open hx_W
      (fun z hz => nhekKerrFirstOrderPert4_eq_rem0_add_lie ha₀ hz.2) μ ν,
    palatiniRicci4_add hW_open hx_W hg₀_W2 hrem0_cd2 hlie_cd2 hdet₀ μ ν,
    ← linearizedRicci4_eq_palatiniRicci4 hW_open hx_W hg₀_W2 hrem0_cd2 hdet₀ μ ν,
    ← linearizedRicci4_eq_palatiniRicci4 hW_open hx_W hg₀_W2 hlie_cd2 hdet₀ μ ν,
    hrem0_zero μ ν, hlie_zero μ ν, add_zero]

/-- `AxisymPolarData4` record for the `n = 1` boosted extremal Kerr mode (`τ₁ = 2 / a₀`),
certifying smooth two-chart `C^∞(S²)` extension across both poles `y = ±1`. -/
def nhekKerrFirstOrderPolarData4 (a₀ : ℝ) : AxisymPolarData4 where
  F00 := fun r y => r ^ 3 * nhekKerrFirstOrderF a₀ y
  F01 := fun _ _ => 0
  F11 := fun _ _ => 0
  F02 := fun r y => r ^ 2 * nhekKerrFirstOrderHy a₀ y
  H03 := fun r y => r ^ 2 * (a₀ * (y ^ 4 + 10 * y ^ 2 - 3) / (1 + y ^ 2) ^ 2)
  H13 := fun _ _ => 0
  H22 := fun r _ => 2 * a₀ * r
  H23 := fun r y => r * (2 * a₀ * y / (1 + y ^ 2))
  H33 := fun r y => 8 * a₀ * r * y ^ 2 / (1 + y ^ 2) ^ 2
  Qpos := fun r y => 2 * a₀ * r * (1 - y) * (1 + y) ^ 2 / (1 + y ^ 2) ^ 2
  Qneg := fun r y => 2 * a₀ * r * (1 - y) ^ 2 * (1 + y) / (1 + y ^ 2) ^ 2
  hQpos := fun r y => by
    have h1p : (1 + y ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
    field_simp [h1p]; ring
  hQneg := fun r y => by
    have h1p : (1 + y ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
    field_simp [h1p]; ring

/-- Global North/South 4D stereographic `n = 1` boosted extremal Kerr perturbation on `ℝ⁴`. -/
def nhekKerrFirstOrderStereoPert4 (isNorth : Bool) (a₀ : ℝ) : Sym2Field4 :=
  stereoSym2OfPolarData4 isNorth (nhekKerrFirstOrderPolarData4 a₀)

lemma cylSym2OfPolarData4_nhekKerrFirstOrder {a₀ : ℝ} (_ha₀ : a₀ ≠ 0) (x : Vec4) :
    cylSym2OfPolarData4 (nhekKerrFirstOrderPolarData4 a₀) x = nhekKerrFirstOrderPert4 a₀ x := by
  have h1p : 1 + (x 2) ^ 2 ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [cylSym2OfPolarData4, nhekKerrFirstOrderPolarData4, nhekKerrFirstOrderPert4,
      nhekTransversePert4, nhekKerrFirstOrderHp, nhekKerrFirstOrderQ11, nhekKerrFirstOrderQ12,
      extKerrGyy, extKerrGpp, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    try (apply sub_eq_zero.mp; field_simp [_ha₀, h1p]; ring)

lemma contDiff_nhekKerrFirstOrderStereoPert4 (isNorth : Bool) (a₀ : ℝ) (μ ν : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec4 => nhekKerrFirstOrderStereoPert4 isNorth a₀ z μ ν) := by
  rw [← contDiffOn_univ]
  have huniv : (univ : Set Vec4) = {z : Vec4 | z 1 ∈ (univ : Set ℝ)} := rfl
  rw [huniv]
  have h1p : ∀ p : ℝ × ℝ, 1 + p.2 ^ 2 ≠ 0 := fun p => by positivity
  have h1p2 : ∀ p : ℝ × ℝ, (1 + p.2 ^ 2) ^ 2 ≠ 0 := fun p => pow_ne_zero 2 (h1p p)
  have hr : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1) := contDiff_fst
  have hy : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.2) := contDiff_snd
  have hS : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => 1 + p.2 ^ 2) :=
    contDiff_const.add (hy.pow 2)
  have cF00 : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => p.1 ^ 3 * nhekKerrFirstOrderF a₀ p.2) :=
    (hr.pow 3).mul ((contDiff_const.mul
      ((((hy.pow 6).add (contDiff_const.mul (hy.pow 4))).sub
        (contDiff_const.mul (hy.pow 2))).add contDiff_const)).div (hS.pow 2) h1p2)
  have cF02 : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => p.1 ^ 2 * nhekKerrFirstOrderHy a₀ p.2) :=
    (hr.pow 2).mul (((contDiff_const.mul hy).mul (contDiff_const.sub (hy.pow 2))).div hS h1p)
  have cH03 : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => p.1 ^ 2 * (a₀ * (p.2 ^ 4 + 10 * p.2 ^ 2 - 3) / (1 + p.2 ^ 2) ^ 2)) :=
    (hr.pow 2).mul ((contDiff_const.mul
      (((hy.pow 4).add (contDiff_const.mul (hy.pow 2))).sub contDiff_const)).div (hS.pow 2) h1p2)
  have cH23 : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => p.1 * (2 * a₀ * p.2 / (1 + p.2 ^ 2))) :=
    hr.mul ((contDiff_const.mul hy).div hS h1p)
  have cH33 : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => 8 * a₀ * p.1 * p.2 ^ 2 / (1 + p.2 ^ 2) ^ 2) :=
    (((contDiff_const.mul hr).mul (hy.pow 2)).div (hS.pow 2) h1p2)
  have cQpos : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => 2 * a₀ * p.1 * (1 - p.2) * (1 + p.2) ^ 2 / (1 + p.2 ^ 2) ^ 2) :=
    ((((contDiff_const.mul hr).mul (contDiff_const.sub hy)).mul
      ((contDiff_const.add hy).pow 2)).div (hS.pow 2) h1p2)
  have cQneg : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => 2 * a₀ * p.1 * (1 - p.2) ^ 2 * (1 + p.2) / (1 + p.2 ^ 2) ^ 2) :=
    ((((contDiff_const.mul hr).mul ((contDiff_const.sub hy).pow 2)).mul
      (contDiff_const.add hy)).div (hS.pow 2) h1p2)
  exact contDiffOn_stereoSym2OfPolarData4 isNorth (nhekKerrFirstOrderPolarData4 a₀) (I := univ)
    cF00.contDiffOn contDiffOn_const contDiffOn_const cF02.contDiffOn cH03.contDiffOn
    contDiffOn_const cH23.contDiffOn cH33.contDiffOn cQpos.contDiffOn cQneg.contDiffOn μ ν

/-- Universal lemma transferring `linearizedRicci4 (nhekMetric4 a₀) H_cyl = 0` on `nhekDomain4`
across the poles `(X, Y) = (0, 0)` to `linearizedRicci4 (nhekStereoMetric4 isNorth a₀) H_stereo = 0`
on all of `ℝ⁴` whenever `H_stereo` is `C^∞(ℝ⁴)` and agrees with
`pullbackSym2_4 (stereoToCylX4 isNorth) H_cyl` on `{z 2 ≠ 0}`. -/
lemma linearizedRicci4_nhekStereo_eq_zero_of_cyl {a₀ : ℝ} (ha₀ : 0 < a₀) (isNorth : Bool)
    {H_stereo H_cyl : Sym2Field4}
    (hHs_cd : ∀ a b : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun z => H_stereo z a b))
    (hHc_cd : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => H_cyl x a b) nhekDomain4)
    (hHc_symm : ∀ x ∈ nhekDomain4, (H_cyl x).IsSymm)
    (hpull : ∀ z : Vec4, z 2 ≠ 0 →
      pullbackSym2_4 (stereoToCylX4 isNorth) H_cyl z = H_stereo z)
    (hlin_cyl : ∀ x ∈ nhekDomain4, ∀ μ ν : Fin 4,
      linearizedRicci4 (nhekMetric4 a₀) H_cyl x μ ν = 0) :
    ∀ z : Vec4, ∀ μ ν : Fin 4,
      linearizedRicci4 (nhekStereoMetric4 isNorth a₀) H_stereo z μ ν = 0 := by
  intro z μ ν
  have hvac_st := satisfiesEinsteinVacuum4_nhekStereoMetric4 ha₀ isNorth
  have hvac_cyl := satisfiesEinsteinVacuum4_nhekMetric4 ha₀
  have hdet_st : ∀ w ∈ (univ : Set Vec4), (nhekStereoMetric4 isNorth a₀ w).det ≠ 0 :=
    fun w hw => ne_of_lt (hvac_st.lorentzian w hw).det_neg
  have h2top : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have h3top : (3 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  rw [linearizedRicci4_eq_palatiniRicci4 isOpen_univ (Set.mem_univ z)
    (fun a b => (hvac_st.smooth a b).of_le h2top)
    (fun a b => (hHs_cd a b).contDiffOn.of_le h2top)
    (hdet_st z (Set.mem_univ z)) μ ν]
  refine eq_zero_on_of_eq_zero_off_coord_zero4 2 isOpen_univ
    (contDiffOn_palatiniRicci4 isOpen_univ hvac_st.smooth
      (fun a b => (hHs_cd a b).contDiffOn) hdet_st μ ν).continuousOn ?_ z (Set.mem_univ z)
  intro w _ hw2
  let U_X : Set Vec4 := {u : Vec4 | u 2 ≠ 0}
  have hUX_open : IsOpen U_X := isOpen_ne_fun (coordCLM4 2).continuous continuous_const
  have hw_UX : w ∈ U_X := hw2
  have hmaps_UX : MapsTo (stereoToCylX4 isNorth) U_X nhekDomain4 := by
    intro u hu2
    have hXY : (u 2) ^ 2 + (u 3) ^ 2 ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (sq_pos_of_ne_zero hu2) (by linarith [sq_nonneg (u 3)]))
    exact abs_stereoY_lt_one_of_ne hXY isNorth
  have hg_pull : ∀ u ∈ U_X,
      pullbackSym2_4 (stereoToCylX4 isNorth) (nhekMetric4 a₀) u =
        nhekStereoMetric4 isNorth a₀ u := by
    intro u hu2
    have h1 := pullback_stereoToCylX4_eq isNorth (nhekPolarData4 a₀) hu2
    rw [funext (cylSym2OfPolarData4_nhekPolarData4 a₀)] at h1
    exact h1
  -- Note `palatiniRicci4` agrees on `U_X` when both `g₀` and `H` agree on `U_X`:
  have hlin_congr :
      palatiniRicci4 (nhekStereoMetric4 isNorth a₀) H_stereo w μ ν =
        linearizedRicci4 (pullbackSym2_4 (stereoToCylX4 isNorth) (nhekMetric4 a₀))
          (pullbackSym2_4 (stereoToCylX4 isNorth) H_cyl) w μ ν := by
    rw [← linearizedRicci4_eq_palatiniRicci4 hUX_open hw_UX
      (fun a b => ((hvac_st.smooth a b).mono (subset_univ U_X)).of_le h2top)
      (fun a b => ((hHs_cd a b).contDiffOn (s := U_X)).of_le h2top)
      (hdet_st w (Set.mem_univ w)) μ ν]
    unfold linearizedRicci4
    congr 1; ext ε
    refine ricci4_congr_open hUX_open (fun u hu => ?_) hw_UX μ ν
    rw [hg_pull u hu, hpull u hu]
  rw [hlin_congr]
  have hJ_unit : IsUnit (jacobianMat4 (stereoToCylX4 isNorth) w).det := by
    rw [isUnit_iff_ne_zero, det_jacobianMat4_stereoToCylX4 isNorth hw2]
    exact div_ne_zero (mul_ne_zero (by norm_num) (poleSign_ne_zero isNorth))
      (pow_ne_zero 2 (one_add_sq_add_sq_ne_zero _ _))
  have hw_cyl : stereoToCylX4 isNorth w ∈ nhekDomain4 := hmaps_UX hw_UX
  have hG_unit : IsUnit (nhekMetric4 a₀ (stereoToCylX4 isNorth w)).det :=
    isUnit_iff_ne_zero.mpr (ne_of_lt (hvac_cyl.lorentzian _ hw_cyl).det_neg)
  rw [linearizedRicci4_pullback_on hUX_open hvac_cyl.isOpen_domain hmaps_UX
    ((contDiffOn_stereoToCylX4 isNorth).of_le h3top)
    (fun p q => (hvac_cyl.smooth p q).of_le h2top)
    (fun p q => (hHc_cd p q).of_le h2top)
    (fun x hx => (hvac_cyl.lorentzian x hx).isSymm)
    hHc_symm hw_UX hJ_unit hG_unit μ ν]
  simp [hlin_cyl _ hw_cyl]

/-- **Two-chart `C^∞(S²)` linearized vacuum theorem for the `n = 1` boosted extremal Kerr mode**:
For every `a₀ > 0` and both North (`isNorth = true`) and South (`isNorth = false`) charts,
`nhekKerrFirstOrderStereoPert4 isNorth a₀` solves `linearizedRicci4 = 0` on all of `ℝ⁴`
(including across both poles `(X, Y) = (0, 0)`). -/
theorem linearizedRicci4_nhekKerrFirstOrderStereoPert4_eq_zero
    {a₀ : ℝ} (ha₀ : 0 < a₀) (isNorth : Bool) :
    ∀ z : Vec4, ∀ μ ν : Fin 4,
      linearizedRicci4 (nhekStereoMetric4 isNorth a₀)
        (nhekKerrFirstOrderStereoPert4 isNorth a₀) z μ ν = 0 := by
  have h1p : ∀ y : ℝ, 1 + y ^ 2 ≠ 0 := fun y => by positivity
  have h1p2 : ∀ y : ℝ, (1 + y ^ 2) ^ 2 ≠ 0 := fun y => pow_ne_zero 2 (h1p y)
  have ha1p : ∀ y : ℝ, a₀ * (1 + y ^ 2) ≠ 0 := fun y => mul_ne_zero (ne_of_gt ha₀) (h1p y)
  have hy_id : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => y) := contDiff_id
  have hS_1 : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => 1 + y ^ 2) := contDiff_const.add (hy_id.pow 2)
  have hf1 : IsSmooth2D (fun y _ : ℝ => nhekKerrFirstOrderF a₀ y) :=
    isSmooth2D_lift1D ((contDiff_const.mul
      ((((hy_id.pow 6).add (contDiff_const.mul (hy_id.pow 4))).sub
        (contDiff_const.mul (hy_id.pow 2))).add contDiff_const)).div (hS_1.pow 2) h1p2)
  have hhy1 : IsSmooth2D (fun y _ : ℝ => nhekKerrFirstOrderHy a₀ y) :=
    isSmooth2D_lift1D ((((contDiff_const.mul hy_id).mul
      (contDiff_const.sub (hy_id.pow 2)))).div hS_1 h1p)
  have hhp1 : IsSmooth2D (fun y _ : ℝ => nhekKerrFirstOrderHp a₀ y) :=
    isSmooth2D_lift1D (((contDiff_const.mul (contDiff_const.sub (hy_id.pow 2))).mul
      (((hy_id.pow 4).add (contDiff_const.mul (hy_id.pow 2))).sub contDiff_const)).div
      (hS_1.pow 2) h1p2)
  have htau1 : IsSmooth2D (fun _ _ : ℝ => 2 / a₀) := contDiff_const
  have hq11_1 : IsSmooth2D (fun y _ : ℝ => nhekKerrFirstOrderQ11 a₀ y) :=
    isSmooth2D_lift1D ((contDiff_const.sub (hy_id.pow 2)).div (contDiff_const.mul hS_1) ha1p)
  have hq12_1 : IsSmooth2D (fun y _ : ℝ => nhekKerrFirstOrderQ12 a₀ y) :=
    isSmooth2D_lift1D ((hy_id.mul (contDiff_const.sub (hy_id.pow 2))).div
      (contDiff_const.mul hS_1) ha1p)
  refine linearizedRicci4_nhekStereo_eq_zero_of_cyl ha₀ isNorth
    (contDiff_nhekKerrFirstOrderStereoPert4 isNorth a₀)
    (contDiffOn_nhekTransversePert4 a₀ 1 hf1 hhy1 hhp1 htau1 hq11_1 hq12_1)
    (fun x _ => isSymm_nhekTransversePert4 a₀ 1 _ _ _ _ _ _ x)
    (fun z hz2 => ?_)
    (linearizedRicci4_nhekKerrFirstOrderPert4_eq_zero ha₀)
  have h1 := pullback_stereoToCylX4_eq isNorth (nhekKerrFirstOrderPolarData4 a₀) hz2
  rwa [funext (cylSym2OfPolarData4_nhekKerrFirstOrder (ne_of_gt ha₀))] at h1

/-! ### 3. Two-chart `C^∞(S²)` higher-order (`n ≥ 2`) spin-2 eigenmodes -/

/-- Factored polynomial core of `nhekEigenHpNumPoly n c₁ c₂ = (1 - X²) * nhekEigenHpCorePoly n c₁ c₂`. -/
def nhekEigenHpCorePoly (n : ℕ) (c₁ c₂ : ℝ) : Polynomial ℝ :=
  -Polynomial.C 2 *
    (((Polynomial.C (2 * (n : ℝ) - 2) * Polynomial.X ^ 4 -
        Polynomial.C (4 * (n : ℝ) + 16) * Polynomial.X ^ 2 +
        Polynomial.C (2 * (n : ℝ) + 2)) * Polynomial.C c₁ +
      (Polynomial.C (4 * (n : ℝ) + 8) * Polynomial.X ^ 3 -
        Polynomial.C (4 * (n : ℝ) + 10) * Polynomial.X +
        Polynomial.C 2 * Polynomial.X ^ 5) * Polynomial.C c₂) *
      nhekEigenP2Poly n +
     ((-Polynomial.C 2 * Polynomial.X ^ 5 + Polynomial.C 2 * Polynomial.X) * Polynomial.C c₁ +
      (Polynomial.X ^ 6 - Polynomial.X ^ 4 - Polynomial.X ^ 2 + 1) * Polynomial.C c₂) *
      nhekEigenP3Poly n)

private lemma eval_nhekEigenHpNumPoly_eq (n : ℕ) (c₁ c₂ y : ℝ) :
    (nhekEigenHpNumPoly n c₁ c₂).eval y =
      (1 - y ^ 2) * (nhekEigenHpCorePoly n c₁ c₂).eval y := by
  unfold nhekEigenHpNumPoly nhekEigenHpCorePoly
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  ring

/-- `AxisymPolarData4` record for the 2-parameter family `(c₁, c₂) ∈ ℝ²` of order-`n` (`n ≥ 2`)
NHEK spin-2 transverse eigenmodes, certifying smooth two-chart `C^∞(S²)` extension across both
poles `y = ±1` on all of `ℝ⁴`. -/
def nhekSpin2EigenPolarData4 (a₀ : ℝ) (n : ℕ) (c₁ c₂ : ℝ) : AxisymPolarData4 where
  F00 := fun r y => r ^ (n + 2) * nhekEigenF a₀ n c₁ c₂ y
  F01 := fun _ _ => 0
  F11 := fun _ _ => 0
  F02 := fun r y => r ^ (n + 1) * nhekEigenHy a₀ n c₁ c₂ y
  H03 := fun r y =>
    r ^ (n + 1) * (a₀ ^ 2 / ((n : ℝ) + 1)) *
      ((nhekEigenHpCorePoly n c₁ c₂).eval y / (y ^ 2 + 1) ^ 2)
  H13 := fun _ _ => 0
  H22 := fun r y => r ^ n * a₀ ^ 2 * (1 + y ^ 2) * nhekEigenQ11 n c₁ c₂ y
  H23 := fun r y =>
    r ^ n * (2 * a₀ ^ 2) * ((2 * c₁ * y + (1 - y ^ 2) * c₂) * (nhekEigenP2Poly n).eval y) /
      (y ^ 2 + 1)
  H33 := fun r y => -r ^ n * 4 * a₀ ^ 2 * nhekEigenQ11 n c₁ c₂ y / (1 + y ^ 2)
  Qpos := fun r y =>
    r ^ n * a₀ ^ 2 * ((1 + y ^ 2) ^ 2 + 4) * (1 + y) *
      ((1 - y ^ 2) * c₁ - 2 * c₂ * y) * (nhekEigenP2Poly n).eval y /
      ((1 + y ^ 2) * (y ^ 2 + 1))
  Qneg := fun r y =>
    r ^ n * a₀ ^ 2 * ((1 + y ^ 2) ^ 2 + 4) * (1 - y) *
      ((1 - y ^ 2) * c₁ - 2 * c₂ * y) * (nhekEigenP2Poly n).eval y /
      ((1 + y ^ 2) * (y ^ 2 + 1))
  hQpos := fun r y => by
    have h1 : 1 + y ^ 2 ≠ 0 := by positivity
    have h2 : y ^ 2 + 1 ≠ 0 := by positivity
    unfold nhekEigenQ11 nhekEigenQ11NumPoly
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    apply sub_eq_zero.mp
    field_simp [h1, h2]; ring
  hQneg := fun r y => by
    have h1 : 1 + y ^ 2 ≠ 0 := by positivity
    have h2 : y ^ 2 + 1 ≠ 0 := by positivity
    unfold nhekEigenQ11 nhekEigenQ11NumPoly
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    apply sub_eq_zero.mp
    field_simp [h1, h2]; ring

/-- Global North/South 4D stereographic order-`n` spin-2 eigenmode on `ℝ⁴`. -/
def nhekSpin2EigenStereoPert4 (isNorth : Bool) (a₀ : ℝ) (n : ℕ) (c₁ c₂ : ℝ) : Sym2Field4 :=
  stereoSym2OfPolarData4 isNorth (nhekSpin2EigenPolarData4 a₀ n c₁ c₂)

lemma cylSym2OfPolarData4_nhekSpin2Eigen (a₀ : ℝ) (n : ℕ) (c₁ c₂ : ℝ) (x : Vec4) :
    cylSym2OfPolarData4 (nhekSpin2EigenPolarData4 a₀ n c₁ c₂) x =
      nhekSpin2EigenPert4 a₀ n c₁ c₂ x := by
  have h1 : 1 + (x 2) ^ 2 ≠ 0 := by positivity
  have h2 : (x 2) ^ 2 + 1 ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [cylSym2OfPolarData4, nhekSpin2EigenPolarData4, nhekSpin2EigenPert4,
      nhekTransversePert4, nhekEigenHp, eval_nhekEigenHpNumPoly_eq,
      nhekEigenQ12, nhekEigenQ12NumPoly, extKerrGyy, extKerrGpp,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, zero_div, add_zero] <;>
    try (apply sub_eq_zero.mp; field_simp [h1, h2, hn1]; ring)

lemma contDiff_nhekSpin2EigenStereoPert4 (isNorth : Bool) (a₀ : ℝ) (n : ℕ) (c₁ c₂ : ℝ)
    (μ ν : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec4 => nhekSpin2EigenStereoPert4 isNorth a₀ n c₁ c₂ z μ ν) := by
  rw [← contDiffOn_univ]
  have huniv : (univ : Set Vec4) = {z : Vec4 | z 1 ∈ (univ : Set ℝ)} := rfl
  rw [huniv]
  have hr : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1) := contDiff_fst
  have hy : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.2) := contDiff_snd
  have h1p : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => 1 + p.2 ^ 2) :=
    contDiff_const.add (hy.pow 2)
  have hp1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.2 ^ 2 + 1) :=
    (hy.pow 2).add contDiff_const
  have h1p_ne : ∀ p : ℝ × ℝ, 1 + p.2 ^ 2 ≠ 0 := fun p => by positivity
  have hp1_ne : ∀ p : ℝ × ℝ, p.2 ^ 2 + 1 ≠ 0 := fun p => by positivity
  have hp1_2_ne : ∀ p : ℝ × ℝ, (p.2 ^ 2 + 1) ^ 2 ≠ 0 := fun p => pow_ne_zero 2 (hp1_ne p)
  have hprod_ne : ∀ p : ℝ × ℝ, (1 + p.2 ^ 2) * (p.2 ^ 2 + 1) ≠ 0 :=
    fun p => mul_ne_zero (h1p_ne p) (hp1_ne p)
  have cP2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (nhekEigenP2Poly n).eval p.2) :=
    (contDiff_eval_poly (nhekEigenP2Poly n)).comp hy
  have cCore : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (nhekEigenHpCorePoly n c₁ c₂).eval p.2) :=
    (contDiff_eval_poly (nhekEigenHpCorePoly n c₁ c₂)).comp hy
  have cQ11 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => nhekEigenQ11 n c₁ c₂ p.2) :=
    (contDiff_nhekEigenQ11 n c₁ c₂).comp hy
  have cF00 : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => p.1 ^ (n + 2) * nhekEigenF a₀ n c₁ c₂ p.2) :=
    (hr.pow (n + 2)).mul ((contDiff_nhekEigenF a₀ n c₁ c₂).comp hy)
  have cF02 : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => p.1 ^ (n + 1) * nhekEigenHy a₀ n c₁ c₂ p.2) :=
    (hr.pow (n + 1)).mul ((contDiff_nhekEigenHy a₀ n c₁ c₂).comp hy)
  have cH03 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
      p.1 ^ (n + 1) * (a₀ ^ 2 / ((n : ℝ) + 1)) *
        ((nhekEigenHpCorePoly n c₁ c₂).eval p.2 / (p.2 ^ 2 + 1) ^ 2)) :=
    ((hr.pow (n + 1)).mul contDiff_const).mul (cCore.div (hp1.pow 2) hp1_2_ne)
  have cH23 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
      p.1 ^ n * (2 * a₀ ^ 2) *
        ((2 * c₁ * p.2 + (1 - p.2 ^ 2) * c₂) * (nhekEigenP2Poly n).eval p.2) /
        (p.2 ^ 2 + 1)) :=
    (((hr.pow n).mul contDiff_const).mul
      (((contDiff_const.mul hy).add
        ((contDiff_const.sub (hy.pow 2)).mul contDiff_const)).mul cP2)).div hp1 hp1_ne
  have cH33 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
      -p.1 ^ n * 4 * a₀ ^ 2 * nhekEigenQ11 n c₁ c₂ p.2 / (1 + p.2 ^ 2)) :=
    ((((hr.pow n).neg.mul contDiff_const).mul contDiff_const).mul cQ11).div h1p h1p_ne
  have cQpos : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
      p.1 ^ n * a₀ ^ 2 * ((1 + p.2 ^ 2) ^ 2 + 4) * (1 + p.2) *
        ((1 - p.2 ^ 2) * c₁ - 2 * c₂ * p.2) * (nhekEigenP2Poly n).eval p.2 /
        ((1 + p.2 ^ 2) * (p.2 ^ 2 + 1))) :=
    ((((((hr.pow n).mul contDiff_const).mul ((h1p.pow 2).add contDiff_const)).mul
      (contDiff_const.add hy)).mul
      (((contDiff_const.sub (hy.pow 2)).mul contDiff_const).sub
        (contDiff_const.mul hy))).mul cP2).div (h1p.mul hp1) hprod_ne
  have cQneg : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
      p.1 ^ n * a₀ ^ 2 * ((1 + p.2 ^ 2) ^ 2 + 4) * (1 - p.2) *
        ((1 - p.2 ^ 2) * c₁ - 2 * c₂ * p.2) * (nhekEigenP2Poly n).eval p.2 /
        ((1 + p.2 ^ 2) * (p.2 ^ 2 + 1))) :=
    ((((((hr.pow n).mul contDiff_const).mul ((h1p.pow 2).add contDiff_const)).mul
      (contDiff_const.sub hy)).mul
      (((contDiff_const.sub (hy.pow 2)).mul contDiff_const).sub
        (contDiff_const.mul hy))).mul cP2).div (h1p.mul hp1) hprod_ne
  exact contDiffOn_stereoSym2OfPolarData4 isNorth (nhekSpin2EigenPolarData4 a₀ n c₁ c₂)
    (I := univ) cF00.contDiffOn contDiffOn_const contDiffOn_const cF02.contDiffOn cH03.contDiffOn
    contDiffOn_const cH23.contDiffOn cH33.contDiffOn cQpos.contDiffOn cQneg.contDiffOn μ ν

lemma nhekSpin2EigenStereoPert4_chart_compat (a₀ : ℝ) (n : ℕ) (c₁ c₂ : ℝ)
    {z : Vec4} (hz : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0) :
    pullbackSym2_4 stereoTransition4 (nhekSpin2EigenStereoPert4 false a₀ n c₁ c₂) z =
      nhekSpin2EigenStereoPert4 true a₀ n c₁ c₂ z :=
  pullback_stereoTransition4_eq (nhekSpin2EigenPolarData4 a₀ n c₁ c₂) hz

/-- **Two-chart `C^∞(S²)` linearized vacuum theorem for all `n ≥ 2` spin-2 eigenmodes**:
For every `a₀ > 0`, `n ≥ 2`, `(c₁, c₂) ∈ ℝ²`, and both North and South stereographic charts,
`nhekSpin2EigenStereoPert4 isNorth a₀ n c₁ c₂` solves `linearizedRicci4 = 0` on all of `ℝ⁴`
(including across both poles `(X, Y) = (0, 0)`). -/
theorem linearizedRicci4_nhekSpin2EigenStereoPert4_eq_zero
    {a₀ : ℝ} (ha₀ : 0 < a₀) {n : ℕ} (hn : 2 ≤ n) (c₁ c₂ : ℝ) (isNorth : Bool) :
    ∀ z : Vec4, ∀ μ ν : Fin 4,
      linearizedRicci4 (nhekStereoMetric4 isNorth a₀)
        (nhekSpin2EigenStereoPert4 isNorth a₀ n c₁ c₂) z μ ν = 0 := by
  refine linearizedRicci4_nhekStereo_eq_zero_of_cyl ha₀ isNorth
    (contDiff_nhekSpin2EigenStereoPert4 isNorth a₀ n c₁ c₂)
    (contDiffOn_nhekTransversePert4 a₀ n
      (isSmooth2D_lift1D (contDiff_nhekEigenF a₀ n c₁ c₂))
      (isSmooth2D_lift1D (contDiff_nhekEigenHy a₀ n c₁ c₂))
      (isSmooth2D_lift1D (contDiff_nhekEigenHp a₀ n c₁ c₂))
      (isSmooth2D_lift1D (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => (0 : ℝ))))
      (isSmooth2D_lift1D (contDiff_nhekEigenQ11 n c₁ c₂))
      (isSmooth2D_lift1D (contDiff_nhekEigenQ12 n c₁ c₂)))
    (fun x _ => isSymm_nhekTransversePert4 a₀ n _ _ _ _ _ _ x)
    (fun z hz2 => ?_)
    (linearizedRicci4_nhekSpin2EigenPert4_eq_zero ha₀ hn c₁ c₂)
  have h1 := pullback_stereoToCylX4_eq isNorth (nhekSpin2EigenPolarData4 a₀ n c₁ c₂) hz2
  rwa [funext (cylSym2OfPolarData4_nhekSpin2Eigen a₀ n c₁ c₂)] at h1

theorem nhekSpin2EigenStereoPert4_unique {a₀ : ℝ} (ha₀ : 0 < a₀) {n : ℕ} (hn : 2 ≤ n)
    (isNorth : Bool) (c₁ c₂ c₁' c₂' : ℝ) :
    (∀ z : Vec4,
      nhekSpin2EigenStereoPert4 isNorth a₀ n c₁ c₂ z =
        nhekSpin2EigenStereoPert4 isNorth a₀ n c₁' c₂' z) ↔
    (c₁ = c₁' ∧ c₂ = c₂') := by
  constructor
  · intro heq
    refine (nhekSpin2EigenPert4_unique ha₀ hn c₁ c₂ c₁' c₂').mp fun x hx => ?_
    rw [← cylSym2OfPolarData4_nhekSpin2Eigen a₀ n c₁ c₂ x,
        ← cylSym2OfPolarData4_nhekSpin2Eigen a₀ n c₁' c₂' x,
        ← pullback_cylToStereo4_eq isNorth (nhekSpin2EigenPolarData4 a₀ n c₁ c₂) hx,
        ← pullback_cylToStereo4_eq isNorth (nhekSpin2EigenPolarData4 a₀ n c₁' c₂') hx]
    unfold pullbackSym2_4
    change _ * (nhekSpin2EigenStereoPert4 isNorth a₀ n c₁ c₂ _) * _ =
      _ * (nhekSpin2EigenStereoPert4 isNorth a₀ n c₁' c₂' _) * _
    rw [heq]
  · rintro ⟨rfl, rfl⟩ _; rfl

/-! ### 4. Smooth `S²` scalar functions, `n = 1` radial-gauge orbit, and `S²` maximum-principle separation -/

/-- A globally smooth scalar function `f ∈ C^∞(S²)` represented in North (`true`) and South (`false`)
stereographic charts `(X, Y) ∈ ℝ²`, compatible under `Θ(X, Y) = (X / (X² + Y²), Y / (X² + Y²))`. -/
structure SmoothS2Func where
  chart : Bool → ℝ → ℝ → ℝ
  smooth : ∀ b : Bool, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (chart b))
  chart_compat : ∀ X Y : ℝ, X ^ 2 + Y ^ 2 ≠ 0 →
    chart false (X / (X ^ 2 + Y ^ 2)) (Y / (X ^ 2 + Y ^ 2)) = chart true X Y

namespace SmoothS2Func

/-- Negation `-f ∈ C^∞(S²)`. -/
def neg (f : SmoothS2Func) : SmoothS2Func where
  chart := fun b X Y => -f.chart b X Y
  smooth := fun b => (f.smooth b).neg
  chart_compat := fun X Y h => by simp [f.chart_compat X Y h]

lemma chart_compat_symm (f : SmoothS2Func) (b : Bool) {X Y : ℝ} (hXY : X ^ 2 + Y ^ 2 ≠ 0) :
    f.chart (!b) (X / (X ^ 2 + Y ^ 2)) (Y / (X ^ 2 + Y ^ 2)) = f.chart b X Y := by
  cases b
  · change f.chart true (X / (X ^ 2 + Y ^ 2)) (Y / (X ^ 2 + Y ^ 2)) = f.chart false X Y
    set ρ2 := X ^ 2 + Y ^ 2
    set U := X / ρ2
    set V := Y / ρ2
    have hUV : U ^ 2 + V ^ 2 = 1 / ρ2 := by dsimp [U, V, ρ2]; field_simp [hXY]
    have hUV_ne : U ^ 2 + V ^ 2 ≠ 0 := by rw [hUV]; exact one_div_ne_zero hXY
    have hX : U / (U ^ 2 + V ^ 2) = X := by rw [hUV]; dsimp [U]; field_simp [hXY]
    have hY : V / (U ^ 2 + V ^ 2) = Y := by rw [hUV]; dsimp [V]; field_simp [hXY]
    have hc := f.chart_compat U V hUV_ne
    rw [hX, hY] at hc
    exact hc.symm
  · exact f.chart_compat X Y hXY

/-- Every `f ∈ C^∞(S²)` attains a global maximum on `S²` at an interior point `(X₀, Y₀) ∈ ℝ²` of
either the North or South stereographic chart. -/
lemma exists_global_max (f : SmoothS2Func) :
    ∃ (b₀ : Bool) (X₀ Y₀ : ℝ), ∀ (b : Bool) (X Y : ℝ),
      f.chart b X Y ≤ f.chart b₀ X₀ Y₀ := by
  let K : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}
  have hK_sub : K ⊆ Metric.closedBall (0 : ℝ × ℝ) 1 := by
    intro ⟨u, v⟩ huv
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
    simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero]
    have hu2 : u ^ 2 ≤ 1 := by linarith [sq_nonneg v, show u ^ 2 + v ^ 2 ≤ 1 from huv]
    have hv2 : v ^ 2 ≤ 1 := by linarith [sq_nonneg u, show u ^ 2 + v ^ 2 ≤ 1 from huv]
    exact ⟨abs_le_one_iff_mul_self_le_one.mpr (by nlinarith),
           abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)⟩
  have hK_closed : IsClosed K :=
    isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have hK_comp : IsCompact K := (isCompact_closedBall (0 : ℝ × ℝ) 1).of_isClosed_subset hK_closed hK_sub
  have hK_ne : K.Nonempty := ⟨(0, 0), by simp [K]⟩
  obtain ⟨pN, _, hpN_max⟩ := hK_comp.exists_isMaxOn hK_ne (f.smooth true).continuous.continuousOn
  obtain ⟨pS, _, hpS_max⟩ := hK_comp.exists_isMaxOn hK_ne (f.smooth false).continuous.continuousOn
  have hN_le : ∀ {x y : ℝ}, x ^ 2 + y ^ 2 ≤ 1 → f.chart true x y ≤ f.chart true pN.1 pN.2 :=
    fun h => hpN_max (show (_, _) ∈ K from h)
  have hS_le : ∀ {x y : ℝ}, x ^ 2 + y ^ 2 ≤ 1 → f.chart false x y ≤ f.chart false pS.1 pS.2 :=
    fun h => hpS_max (show (_, _) ∈ K from h)
  by_cases hNS : f.chart false pS.1 pS.2 ≤ f.chart true pN.1 pN.2
  · refine ⟨true, pN.1, pN.2, fun b X Y => ?_⟩
    by_cases hXY : X ^ 2 + Y ^ 2 ≤ 1
    · cases b
      · exact le_trans (hS_le hXY) hNS
      · exact hN_le hXY
    · rw [not_le] at hXY
      have hne : X ^ 2 + Y ^ 2 ≠ 0 := ne_of_gt (lt_trans zero_lt_one hXY)
      rw [← f.chart_compat_symm b hne]
      have hinv_le : (X / (X ^ 2 + Y ^ 2)) ^ 2 + (Y / (X ^ 2 + Y ^ 2)) ^ 2 ≤ 1 := by
        have h1 : (X / (X ^ 2 + Y ^ 2)) ^ 2 + (Y / (X ^ 2 + Y ^ 2)) ^ 2 =
            1 / (X ^ 2 + Y ^ 2) := by field_simp [hne]
        rw [h1, div_le_one (lt_trans zero_lt_one hXY)]
        exact le_of_lt hXY
      cases b
      · exact hN_le hinv_le
      · exact le_trans (hS_le hinv_le) hNS
  · rw [not_le] at hNS
    refine ⟨false, pS.1, pS.2, fun b X Y => ?_⟩
    by_cases hXY : X ^ 2 + Y ^ 2 ≤ 1
    · cases b
      · exact hS_le hXY
      · exact le_trans (hN_le hXY) (le_of_lt hNS)
    · rw [not_le] at hXY
      have hne : X ^ 2 + Y ^ 2 ≠ 0 := ne_of_gt (lt_trans zero_lt_one hXY)
      rw [← f.chart_compat_symm b hne]
      have hinv_le : (X / (X ^ 2 + Y ^ 2)) ^ 2 + (Y / (X ^ 2 + Y ^ 2)) ^ 2 ≤ 1 := by
        have h1 : (X / (X ^ 2 + Y ^ 2)) ^ 2 + (Y / (X ^ 2 + Y ^ 2)) ^ 2 =
            1 / (X ^ 2 + Y ^ 2) := by field_simp [hne]
        rw [h1, div_le_one (lt_trans zero_lt_one hXY)]
        exact le_of_lt hXY
      cases b
      · exact le_trans (hN_le hinv_le) (le_of_lt hNS)
      · exact hS_le hinv_le

/-- Every `f ∈ C^∞(S²)` attains a global minimum on `S²`. -/
lemma exists_global_min (f : SmoothS2Func) :
    ∃ (b₁ : Bool) (X₁ Y₁ : ℝ), ∀ (b : Bool) (X Y : ℝ),
      f.chart b₁ X₁ Y₁ ≤ f.chart b X Y := by
  obtain ⟨b₁, X₁, Y₁, h⟩ := f.neg.exists_global_max
  exact ⟨b₁, X₁, Y₁, fun b X Y => neg_le_neg_iff.mp (h b X Y)⟩

end SmoothS2Func

/-- First and second directional-derivative sign test at an unconstrained global maximum `(X₀, Y₀)`
of a `C^∞` function `g : ℝ → ℝ → ℝ` on `ℝ²`. -/
private lemma smooth2D_global_max_first_second_deriv {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry g)) {X₀ Y₀ : ℝ}
    (hmax : ∀ X Y : ℝ, g X Y ≤ g X₀ Y₀) :
    pderivY g X₀ Y₀ = 0 ∧ pderivPhi g X₀ Y₀ = 0 ∧
    (∀ u v : ℝ,
      u ^ 2 * pderivY (pderivY g) X₀ Y₀ +
        2 * u * v * pderivY (pderivPhi g) X₀ Y₀ +
        v ^ 2 * pderivPhi (pderivPhi g) X₀ Y₀ ≤ 0) := by
  have hgY : IsSmooth2D (pderivY g) := isSmooth2D_pderivY hg
  have hgP : IsSmooth2D (pderivPhi g) := isSmooth2D_pderivPhi hg
  have h1D : ∀ u v : ℝ,
      let φ : ℝ → ℝ := fun t => g (X₀ + t * u) (Y₀ + t * v)
      deriv φ 0 = 0 ∧ deriv (deriv φ) 0 ≤ 0 := by
    intro u v
    let φ : ℝ → ℝ := fun t => g (X₀ + t * u) (Y₀ + t * v)
    have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
      hg.comp ((contDiff_const.add (contDiff_id.mul contDiff_const)).prodMk
        (contDiff_const.add (contDiff_id.mul contDiff_const)))
    have hφ_loc : IsLocalMax φ 0 := Filter.Eventually.of_forall fun t => by
      dsimp [φ]; simpa using hmax (X₀ + t * u) (Y₀ + t * v)
    have hd0 : deriv φ 0 = 0 := hφ_loc.deriv_eq_zero
    refine ⟨hd0, ?_⟩
    have hd2 : HasDerivAt (deriv φ) (deriv (deriv φ) 0) 0 :=
      (differentiable_deriv_of_contDiff_top hφ_cd 0).hasDerivAt
    have hex : ∀ n : ℕ, ∃ c ∈ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)),
        deriv φ c ≤ 0 := by
      intro n
      have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope φ hpos
        hφ_cd.continuous.continuousOn (hφ_cd.differentiable (by simp)).differentiableOn
      refine ⟨c, hc, ?_⟩
      rw [hslope, sub_zero]
      have hφ_le : φ (1 / ((n : ℝ) + 1)) ≤ φ 0 := by
        dsimp [φ]; simpa using hmax (X₀ + (1 / ((n : ℝ) + 1)) * u) (Y₀ + (1 / ((n : ℝ) + 1)) * v)
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hφ_le) (le_of_lt hpos)
    choose c hc_mem hc_le using hex
    have hc_tend : Tendsto c atTop (nhdsWithin 0 ({0}ᶜ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨squeeze_zero (fun n => le_of_lt (hc_mem n).1) (fun n => le_of_lt (hc_mem n).2)
                tendsto_one_div_add_atTop_nhds_zero_nat,
              Filter.Eventually.of_forall fun n => ne_of_gt (hc_mem n).1⟩
    have hsl : Tendsto (fun n => (c n)⁻¹ • (deriv φ (c n) - deriv φ 0)) atTop
        (nhds (deriv (deriv φ) 0)) := by
      simpa only [Function.comp_def, zero_add] using
        (hasDerivAt_iff_tendsto_slope_zero.mp hd2).comp hc_tend
    refine le_of_tendsto' hsl fun n => ?_
    simp only [hd0, sub_zero, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt (hc_mem n).1)) (hc_le n)
  have h2D_line : ∀ {h : ℝ → ℝ → ℝ}, IsSmooth2D h → ∀ u v t : ℝ,
      HasDerivAt (fun s => h (X₀ + s * u) (Y₀ + s * v))
        (u * pderivY h (X₀ + t * u) (Y₀ + t * v) +
          v * pderivPhi h (X₀ + t * u) (Y₀ + t * v)) t := by
    intro h hh u v t
    set xt := X₀ + t * u
    set yt := Y₀ + t * v
    have hd : DifferentiableAt ℝ (Function.uncurry h) (xt, yt) :=
      hh.contDiffAt.differentiableAt (by simp)
    have hl1 : HasDerivAt (fun s : ℝ => X₀ + s * u) u t :=
      (((hasDerivAt_id t).mul_const u).const_add X₀).congr_deriv (by simp)
    have hl2 : HasDerivAt (fun s : ℝ => Y₀ + s * v) v t :=
      (((hasDerivAt_id t).mul_const v).const_add Y₀).congr_deriv (by simp)
    have hl : HasDerivAt (fun s : ℝ => (X₀ + s * u, Y₀ + s * v)) (u, v) t :=
      hl1.prodMk hl2
    have hcomp := hd.hasFDerivAt.comp_hasDerivAt t hl
    have hdecomp : ((u : ℝ), (v : ℝ)) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    have h1 : fderiv ℝ (Function.uncurry h) (xt, yt) (1, 0) = pderivY h xt yt :=
      (hd.hasFDerivAt.comp_hasDerivAt xt
        ((hasDerivAt_id xt).prodMk (hasDerivAt_const xt yt))).deriv.symm
    have h2 : fderiv ℝ (Function.uncurry h) (xt, yt) (0, 1) = pderivPhi h xt yt :=
      (hd.hasFDerivAt.comp_hasDerivAt yt
        ((hasDerivAt_const yt xt).prodMk (hasDerivAt_id yt))).deriv.symm
    have hval : fderiv ℝ (Function.uncurry h) (xt, yt) (u, v) =
        u * pderivY h xt yt + v * pderivPhi h xt yt := by
      rw [hdecomp, map_add, map_smul, map_smul, h1, h2]
      simp [smul_eq_mul]
    rw [hval] at hcomp
    exact hcomp
  have hd10 := (h1D 1 0).1
  rw [(h2D_line hg 1 0 0).deriv] at hd10
  simp only [zero_mul, add_zero, one_mul] at hd10
  have hd01 := (h1D 0 1).1
  rw [(h2D_line hg 0 1 0).deriv] at hd01
  simp only [zero_mul, add_zero, zero_add, one_mul] at hd01
  refine ⟨hd10, hd01, fun u v => ?_⟩
  have hd2_le := (h1D u v).2
  have hd1_fn : deriv (fun s => g (X₀ + s * u) (Y₀ + s * v)) =
      fun t => u * pderivY g (X₀ + t * u) (Y₀ + t * v) +
        v * pderivPhi g (X₀ + t * u) (Y₀ + t * v) :=
    funext fun t => (h2D_line hg u v t).deriv
  rw [hd1_fn] at hd2_le
  have hchainY : HasDerivAt (fun t => pderivY g (X₀ + t * u) (Y₀ + t * v))
      (u * pderivY (pderivY g) X₀ Y₀ + v * pderivPhi (pderivY g) X₀ Y₀) 0 := by
    simpa using h2D_line hgY u v 0
  have hchainP : HasDerivAt (fun t => pderivPhi g (X₀ + t * u) (Y₀ + t * v))
      (u * pderivY (pderivPhi g) X₀ Y₀ + v * pderivPhi (pderivPhi g) X₀ Y₀) 0 := by
    simpa using h2D_line hgP u v 0
  rw [(((hchainY.const_mul u).fun_add (hchainP.const_mul v))).deriv,
      ← pderivY_pderivPhi_comm hg X₀ Y₀] at hd2_le
  linarith

/-- Diffeomorphism naturality of `lieDerivMetric4` for `Φ`-related smooth vector fields
`(jacobianMat4 Φ u) *ᵥ X_U u = X_V (Φ u)` on open sets `U → V`. -/
lemma lieDerivMetric4_pullback_on {Φ : Vec4 → Vec4} {X_U X_V : VecField4} {g_V : Sym2Field4}
    {U V : Set Vec4} {x : Vec4}
    (hU : IsOpen U) (hV : IsOpen V) (hmaps : MapsTo Φ U V)
    (hΦ : ContDiffOn ℝ 2 Φ U)
    (hXU : ContDiffOn ℝ 1 X_U U) (hXV : ContDiffOn ℝ 1 X_V V)
    (hgV : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun w => g_V w p q) V)
    (hrel : ∀ u ∈ U, ∀ α : Fin 4,
      (∑ k : Fin 4, jacobianMat4 Φ u α k * X_U u k) = X_V (Φ u) α)
    (hx : x ∈ U) (i j : Fin 4) :
    lieDerivMetric4 X_U (pullbackSym2_4 Φ g_V) x i j =
      pullbackSym2_4 Φ (fun w => Matrix.of (lieDerivMetric4 X_V g_V w)) x i j := by
  have hxV : Φ x ∈ V := hmaps hx
  have hΦ_at2 : ∀ α : Fin 4, ContDiffAt ℝ 2 (fun w => Φ w α) x := fun α =>
    ((contDiff_coord4 (n := 2) α).comp_contDiffOn hΦ).contDiffAt (hU.mem_nhds hx)
  have hΦ_diff : DifferentiableAt ℝ Φ x :=
    (hΦ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hJ_diff : ∀ α k : Fin 4, DifferentiableAt ℝ (fun u => jacobianMat4 Φ u α k) x :=
    fun α k => (contDiffAt_pderiv4 k (hΦ_at2 α) (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt
      one_ne_zero
  have hXU_diff : ∀ k : Fin 4, DifferentiableAt ℝ (fun u => X_U u k) x := fun k =>
    (((contDiff_coord4 (n := 1) k).comp_contDiffOn hXU).contDiffAt
      (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hXV_diff : ∀ α : Fin 4, DifferentiableAt ℝ (fun w => X_V w α) (Φ x) := fun α =>
    (((contDiff_coord4 (n := 1) α).comp_contDiffOn hXV).contDiffAt
      (hV.mem_nhds hxV)).differentiableAt one_ne_zero
  have hgV_diff : ∀ α β : Fin 4, DifferentiableAt ℝ (fun w => g_V w α β) (Φ x) := fun α β =>
    ((hgV α β).contDiffAt (hV.mem_nhds hxV)).differentiableAt one_ne_zero
  have hgV_comp_diff : ∀ α β : Fin 4, DifferentiableAt ℝ (fun u => g_V (Φ u) α β) x :=
    fun α β => (hgV_diff α β).comp x hΦ_diff
  -- Differentiate the `Φ`-relatedness identity along `c ∈ Fin 4`:
  have hrel_deriv : ∀ c α : Fin 4,
      (∑ γ : Fin 4, pderiv4 γ (fun w => X_V w α) (Φ x) * jacobianMat4 Φ x γ c) =
      ∑ k : Fin 4, (pderiv4 c (fun u => jacobianMat4 Φ u α k) x * X_U x k +
        jacobianMat4 Φ x α k * pderiv4 c (fun u => X_U u k) x) := by
    intro c α
    have hev : (fun u => ∑ k : Fin 4, jacobianMat4 Φ u α k * X_U u k) =ᶠ[nhds x]
        fun u => X_V (Φ u) α := by
      filter_upwards [hU.mem_nhds hx] with u hu using hrel u hu α
    have hlhs : pderiv4 c (fun u => X_V (Φ u) α) x =
        ∑ γ : Fin 4, pderiv4 γ (fun w => X_V w α) (Φ x) * jacobianMat4 Φ x γ c :=
      pderiv4_comp_vec4 (hXV_diff α) hΦ_diff c
    rw [← hlhs, ← pderiv4_eq_of_eventuallyEq hev c,
        pderiv4_sum Finset.univ (f := fun k u => jacobianMat4 Φ u α k * X_U u k)
          (fun k _ => (hJ_diff α k).mul (hXU_diff k)) c]
    refine Finset.sum_congr rfl fun k _ => pderiv4_mul (hJ_diff α k) (hXU_diff k) c
  -- Differentiate `(pullbackSym2_4 Φ g_V u) i j` along `k ∈ Fin 4`:
  have hP_eq : ∀ (u : Vec4) (a b : Fin 4),
      pullbackSym2_4 Φ g_V u a b =
        ∑ α : Fin 4, ∑ β : Fin 4,
          (jacobianMat4 Φ u α a * g_V (Φ u) α β) * jacobianMat4 Φ u β b := by
    intro u a b
    dsimp [pullbackSym2_4]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_mul]
  have hpull_deriv : ∀ k : Fin 4,
      pderiv4 k (fun u => pullbackSym2_4 Φ g_V u i j) x =
      ∑ α : Fin 4, ∑ β : Fin 4,
        ((pderiv4 k (fun u => jacobianMat4 Φ u α i) x * g_V (Φ x) α β +
          jacobianMat4 Φ x α i *
            (∑ γ : Fin 4, pderiv4 γ (fun w => g_V w α β) (Φ x) * jacobianMat4 Φ x γ k)) *
            jacobianMat4 Φ x β j +
          (jacobianMat4 Φ x α i * g_V (Φ x) α β) *
            pderiv4 k (fun u => jacobianMat4 Φ u β j) x) := by
    intro k
    have hfn : (fun u => pullbackSym2_4 Φ g_V u i j) =
        fun u => ∑ α : Fin 4, ∑ β : Fin 4,
          (jacobianMat4 Φ u α i * g_V (Φ u) α β) * jacobianMat4 Φ u β j :=
      funext fun u => hP_eq u i j
    rw [hfn]
    rw [pderiv4_sum Finset.univ
      (f := fun α u => ∑ β : Fin 4, (jacobianMat4 Φ u α i * g_V (Φ u) α β) * jacobianMat4 Φ u β j)
      (fun α _ => DifferentiableAt.fun_sum fun β _ =>
        ((hJ_diff α i).mul (hgV_comp_diff α β)).mul (hJ_diff β j)) k]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [pderiv4_sum Finset.univ
      (f := fun β u => (jacobianMat4 Φ u α i * g_V (Φ u) α β) * jacobianMat4 Φ u β j)
      (fun β _ => ((hJ_diff α i).mul (hgV_comp_diff α β)).mul (hJ_diff β j)) k]
    refine Finset.sum_congr rfl fun β _ => ?_
    have hm1 := pderiv4_mul
      (f₁ := fun u => jacobianMat4 Φ u α i * g_V (Φ u) α β)
      (f₂ := fun u => jacobianMat4 Φ u β j)
      ((hJ_diff α i).mul (hgV_comp_diff α β)) (hJ_diff β j) k
    have hm2 := pderiv4_mul
      (f₁ := fun u => jacobianMat4 Φ u α i)
      (f₂ := fun u => g_V (Φ u) α β)
      (hJ_diff α i) (hgV_comp_diff α β) k
    have hc1 := pderiv4_comp_vec4 (hgV_diff α β) hΦ_diff k
    rw [hm1, hm2, hc1]
  have hrhs : pullbackSym2_4 Φ (fun w => Matrix.of (lieDerivMetric4 X_V g_V w)) x i j =
      ∑ α : Fin 4, ∑ β : Fin 4,
        jacobianMat4 Φ x α i * lieDerivMetric4 X_V g_V (Φ x) α β * jacobianMat4 Φ x β j := by
    dsimp [pullbackSym2_4]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_mul]
  refine Eq.trans ?_ hrhs.symm
  have hT1 : (∑ k : Fin 4, X_U x k * pderiv4 k (fun u => pullbackSym2_4 Φ g_V u i j) x) =
      ∑ α : Fin 4, ∑ β : Fin 4,
        (∑ k : Fin 4, X_U x k *
          ((pderiv4 i (fun u => jacobianMat4 Φ u α k) x * g_V (Φ x) α β +
            jacobianMat4 Φ x α i *
              (∑ γ : Fin 4, pderiv4 γ (fun w => g_V w α β) (Φ x) * jacobianMat4 Φ x γ k)) *
              jacobianMat4 Φ x β j +
            (jacobianMat4 Φ x α i * g_V (Φ x) α β) *
              pderiv4 j (fun u => jacobianMat4 Φ u β k) x)) := by
    trans (∑ k : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      X_U x k *
        ((pderiv4 i (fun u => jacobianMat4 Φ u α k) x * g_V (Φ x) α β +
          jacobianMat4 Φ x α i *
            (∑ γ : Fin 4, pderiv4 γ (fun w => g_V w α β) (Φ x) * jacobianMat4 Φ x γ k)) *
            jacobianMat4 Φ x β j +
          (jacobianMat4 Φ x α i * g_V (Φ x) α β) *
            pderiv4 j (fun u => jacobianMat4 Φ u β k) x))
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [hpull_deriv k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      have hJi : pderiv4 k (fun u => jacobianMat4 Φ u α i) x =
          pderiv4 i (fun u => jacobianMat4 Φ u α k) x := pderiv4_comm k i (hΦ_at2 α)
      have hJj : pderiv4 k (fun u => jacobianMat4 Φ u β j) x =
          pderiv4 j (fun u => jacobianMat4 Φ u β k) x := pderiv4_comm k j (hΦ_at2 β)
      rw [hJi, hJj]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
  have hT2 : (∑ k : Fin 4, pullbackSym2_4 Φ g_V x k j * pderiv4 i (fun u => X_U u k) x) =
      ∑ α : Fin 4, ∑ β : Fin 4,
        (∑ k : Fin 4, (jacobianMat4 Φ x α k * g_V (Φ x) α β * jacobianMat4 Φ x β j) *
          pderiv4 i (fun u => X_U u k) x) := by
    trans (∑ k : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      (jacobianMat4 Φ x α k * g_V (Φ x) α β * jacobianMat4 Φ x β j) *
        pderiv4 i (fun u => X_U u k) x)
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [hP_eq x k j, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_mul ..
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
  have hT3 : (∑ k : Fin 4, pullbackSym2_4 Φ g_V x i k * pderiv4 j (fun u => X_U u k) x) =
      ∑ α : Fin 4, ∑ β : Fin 4,
        (∑ k : Fin 4, (jacobianMat4 Φ x α i * g_V (Φ x) α β * jacobianMat4 Φ x β k) *
          pderiv4 j (fun u => X_U u k) x) := by
    trans (∑ k : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      (jacobianMat4 Φ x α i * g_V (Φ x) α β * jacobianMat4 Φ x β k) *
        pderiv4 j (fun u => X_U u k) x)
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [hP_eq x i k, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_mul ..
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
  have hinner : ∀ α β : Fin 4,
      (∑ k : Fin 4, X_U x k *
          ((pderiv4 i (fun u => jacobianMat4 Φ u α k) x * g_V (Φ x) α β +
            jacobianMat4 Φ x α i *
              (∑ γ : Fin 4, pderiv4 γ (fun w => g_V w α β) (Φ x) * jacobianMat4 Φ x γ k)) *
              jacobianMat4 Φ x β j +
            (jacobianMat4 Φ x α i * g_V (Φ x) α β) *
              pderiv4 j (fun u => jacobianMat4 Φ u β k) x)) +
        (∑ k : Fin 4, (jacobianMat4 Φ x α k * g_V (Φ x) α β * jacobianMat4 Φ x β j) *
          pderiv4 i (fun u => X_U u k) x) +
        (∑ k : Fin 4, (jacobianMat4 Φ x α i * g_V (Φ x) α β * jacobianMat4 Φ x β k) *
          pderiv4 j (fun u => X_U u k) x) =
      jacobianMat4 Φ x α i *
        (∑ γ : Fin 4, X_V (Φ x) γ * pderiv4 γ (fun w => g_V w α β) (Φ x)) *
        jacobianMat4 Φ x β j +
      (∑ γ : Fin 4, pderiv4 γ (fun w => X_V w α) (Φ x) * jacobianMat4 Φ x γ i) *
        g_V (Φ x) α β * jacobianMat4 Φ x β j +
      jacobianMat4 Φ x α i * g_V (Φ x) α β *
        (∑ γ : Fin 4, pderiv4 γ (fun w => X_V w β) (Φ x) * jacobianMat4 Φ x γ j) := by
    intro α β
    simp only [← hrel x hx, hrel_deriv]
    simp only [Fin.sum_univ_four]; ring
  change (∑ k : Fin 4, X_U x k * pderiv4 k (fun u => pullbackSym2_4 Φ g_V u i j) x) +
      (∑ k : Fin 4, pullbackSym2_4 Φ g_V x k j * pderiv4 i (fun u => X_U u k) x) +
      (∑ k : Fin 4, pullbackSym2_4 Φ g_V x i k * pderiv4 j (fun u => X_U u k) x) = _
  rw [hT1, hT2, hT3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hcomb :
      (∑ α : Fin 4,
        ((∑ β : Fin 4,
            ∑ k : Fin 4, X_U x k *
              ((pderiv4 i (fun u => jacobianMat4 Φ u α k) x * g_V (Φ x) α β +
                jacobianMat4 Φ x α i *
                  (∑ γ : Fin 4, pderiv4 γ (fun w => g_V w α β) (Φ x) * jacobianMat4 Φ x γ k)) *
                  jacobianMat4 Φ x β j +
                (jacobianMat4 Φ x α i * g_V (Φ x) α β) *
                  pderiv4 j (fun u => jacobianMat4 Φ u β k) x)) +
          (∑ β : Fin 4,
            ∑ k : Fin 4, (jacobianMat4 Φ x α k * g_V (Φ x) α β * jacobianMat4 Φ x β j) *
              pderiv4 i (fun u => X_U u k) x) +
          (∑ β : Fin 4,
            ∑ k : Fin 4, (jacobianMat4 Φ x α i * g_V (Φ x) α β * jacobianMat4 Φ x β k) *
              pderiv4 j (fun u => X_U u k) x))) =
      ∑ α : Fin 4, ∑ β : Fin 4,
        (jacobianMat4 Φ x α i *
          (∑ γ : Fin 4, X_V (Φ x) γ * pderiv4 γ (fun w => g_V w α β) (Φ x)) *
          jacobianMat4 Φ x β j +
        (∑ γ : Fin 4, pderiv4 γ (fun w => X_V w α) (Φ x) * jacobianMat4 Φ x γ i) *
          g_V (Φ x) α β * jacobianMat4 Φ x β j +
        jacobianMat4 Φ x α i * g_V (Φ x) α β *
          (∑ γ : Fin 4, pderiv4 γ (fun w => X_V w β) (Φ x) * jacobianMat4 Φ x γ j)) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun β _ => hinner α β
  rw [hcomb]
  unfold lieDerivMetric4
  simp only [Fin.sum_univ_four]; ring
/-- Explicit rational formulas for the components of `nhekStereoMetric4 isNorth a₀ z` needed for
first-order radial-gauge and horizon-trace algebra. -/
lemma nhekStereoMetric4_entries (isNorth : Bool) (a₀ : ℝ) (z : Vec4) :
    let r := z 1
    let X := z 2
    let Y := z 3
    let ρ2 := X ^ 2 + Y ^ 2
    nhekStereoMetric4 isNorth a₀ z 0 1 =
      2 * a₀ ^ 2 * (ρ2 ^ 2 + 1) / (ρ2 + 1) ^ 2 ∧
    nhekStereoMetric4 isNorth a₀ z 1 0 =
      2 * a₀ ^ 2 * (ρ2 ^ 2 + 1) / (ρ2 + 1) ^ 2 ∧
    nhekStereoMetric4 isNorth a₀ z 1 1 = 0 ∧
    nhekStereoMetric4 isNorth a₀ z 1 2 = 0 ∧
    nhekStereoMetric4 isNorth a₀ z 2 1 = 0 ∧
    nhekStereoMetric4 isNorth a₀ z 1 3 = 0 ∧
    nhekStereoMetric4 isNorth a₀ z 3 1 = 0 ∧
    nhekStereoMetric4 isNorth a₀ z 0 2 =
      -8 * a₀ ^ 2 * r * Y / (ρ2 ^ 2 + 1) ∧
    nhekStereoMetric4 isNorth a₀ z 2 0 =
      -8 * a₀ ^ 2 * r * Y / (ρ2 ^ 2 + 1) ∧
    nhekStereoMetric4 isNorth a₀ z 0 3 =
      8 * a₀ ^ 2 * r * X / (ρ2 ^ 2 + 1) ∧
    nhekStereoMetric4 isNorth a₀ z 3 0 =
      8 * a₀ ^ 2 * r * X / (ρ2 ^ 2 + 1) ∧
    nhekStereoMetric4 isNorth a₀ z 2 2 =
      8 * a₀ ^ 2 * ((ρ2 ^ 2 + 1) ^ 2 + 4 * (ρ2 ^ 2 + ρ2 + 1) * Y ^ 2) /
        ((ρ2 + 1) ^ 4 * (ρ2 ^ 2 + 1)) ∧
    nhekStereoMetric4 isNorth a₀ z 2 3 =
      -32 * a₀ ^ 2 * X * Y * (ρ2 ^ 2 + ρ2 + 1) /
        ((ρ2 + 1) ^ 4 * (ρ2 ^ 2 + 1)) ∧
    nhekStereoMetric4 isNorth a₀ z 3 2 =
      -32 * a₀ ^ 2 * X * Y * (ρ2 ^ 2 + ρ2 + 1) /
        ((ρ2 + 1) ^ 4 * (ρ2 ^ 2 + 1)) ∧
    nhekStereoMetric4 isNorth a₀ z 3 3 =
      8 * a₀ ^ 2 * ((ρ2 ^ 2 + 1) ^ 2 + 4 * (ρ2 ^ 2 + ρ2 + 1) * X ^ 2) /
        ((ρ2 + 1) ^ 4 * (ρ2 ^ 2 + 1)) := by
  have hind : nhekStereoMetric4 isNorth a₀ z = nhekStereoMetric4 true a₀ z := by
    cases isNorth
    · exact nhekStereoMetric4_chart_indep a₀ z
    · rfl
  rw [hind]
  dsimp only
  have hp1 : 1 + ((z 2) ^ 2 + (z 3) ^ 2) ≠ 0 := one_add_sq_add_sq_ne_zero (z 2) (z 3)
  have hp1' : ((z 2) ^ 2 + (z 3) ^ 2) + 1 ≠ 0 := by positivity
  have hq4 : ((z 2) ^ 2 + (z 3) ^ 2) ^ 2 + 1 ≠ 0 := by positivity
  have hsy : 1 + (stereoY true (z 2) (z 3)) ^ 2 ≠ 0 := by positivity
  have hsy_def : stereoY true (z 2) (z 3) =
      (1 - ((z 2) ^ 2 + (z 3) ^ 2)) / (1 + ((z 2) ^ 2 + (z 3) ^ 2)) := by
    simp [stereoY, poleSign]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [nhekStereoMetric4, stereoSym2OfPolarData4, nhekPolarData4,
      extKerrGamma0, extKerrGpp, poleSign, ↓reduceIte,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, mul_zero, sub_zero, zero_sub, zero_div, add_zero]
    try (
      apply sub_eq_zero.mp
      field_simp [hp1, hp1', hq4, hsy]
      rw [hsy_def]
      field_simp [hp1, hp1', hq4]
      ring)

/-- First-order (`n = 1`) Gaussian-null radial-gauge generator `X_f` on `ℝ⁴` in chart `isNorth`
associated to a smooth function `f ∈ C^∞(S²)`. -/
def nhekFirstOrderGaugeStereoVec4 (isNorth : Bool) (f : SmoothS2Func) (z : Vec4) : Vec4 :=
  let r := z 1
  let X := z 2
  let Y := z 3
  let ρ2 := X ^ 2 + Y ^ 2
  let f0 := f.chart isNorth X Y
  let fX := pderivY (f.chart isNorth) X Y
  let fY := pderivPhi (f.chart isNorth) X Y
  let rd := X * fX + Y * fY
  let ad := -Y * fX + X * fY
  mkVec4
    (-f0 / 2)
    (-r ^ 2 * ((ρ2 ^ 2 - 1) * rd + (ρ2 ^ 2 + 1) * ad) / (4 * (ρ2 ^ 2 + 1)))
    (r * ((ρ2 ^ 2 + 1) ^ 2 * fX + 4 * (ρ2 ^ 2 + ρ2 + 1) * X * rd) / (8 * (ρ2 + 1) ^ 2))
    (r * ((ρ2 ^ 2 + 1) ^ 2 * fY + 4 * (ρ2 ^ 2 + ρ2 + 1) * Y * rd) / (8 * (ρ2 + 1) ^ 2))

lemma contDiff_nhekFirstOrderGaugeStereoVec4 (isNorth : Bool) (f : SmoothS2Func) :
    ContDiff ℝ (⊤ : ℕ∞) (nhekFirstOrderGaugeStereoVec4 isNorth f) := by
  have hf : IsSmooth2D (f.chart isNorth) := f.smooth isNorth
  have hfX : IsSmooth2D (pderivY (f.chart isNorth)) := isSmooth2D_pderivY hf
  have hfY : IsSmooth2D (pderivPhi (f.chart isNorth)) := isSmooth2D_pderivPhi hf
  have cr : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec4 => z 1) := contDiff_coord4 1
  have cX : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec4 => z 2) := contDiff_coord4 2
  have cY : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec4 => z 3) := contDiff_coord4 3
  have cρ2 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec4 => (z 2) ^ 2 + (z 3) ^ 2) :=
    (cX.pow 2).add (cY.pow 2)
  have cf0 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec4 => f.chart isNorth (z 2) (z 3)) :=
    contDiff_lift2DVec4 hf
  have cfX : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec4 => pderivY (f.chart isNorth) (z 2) (z 3)) :=
    contDiff_lift2DVec4 hfX
  have cfY : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec4 => pderivPhi (f.chart isNorth) (z 2) (z 3)) :=
    contDiff_lift2DVec4 hfY
  have crd := (cX.mul cfX).add (cY.mul cfY)
  have cad := (cY.neg.mul cfX).add (cX.mul cfY)
  have hden1 : ∀ z : Vec4, 4 * (((z 2) ^ 2 + (z 3) ^ 2) ^ 2 + 1) ≠ 0 := fun _ => by positivity
  have hden2 : ∀ z : Vec4, 8 * (((z 2) ^ 2 + (z 3) ^ 2) + 1) ^ 2 ≠ 0 := fun _ => by positivity
  have c1_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Vec4 => (1 : ℝ)) := contDiff_const
  have c4_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Vec4 => (4 : ℝ)) := contDiff_const
  have c8_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Vec4 => (8 : ℝ)) := contDiff_const
  have c0 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec4 => -f.chart isNorth (z 2) (z 3) / 2) :=
    cf0.neg.div_const (2 : ℝ)
  have c1 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec4 =>
      -(z 1) ^ 2 * ((((z 2) ^ 2 + (z 3) ^ 2) ^ 2 - 1) *
          (z 2 * pderivY (f.chart isNorth) (z 2) (z 3) +
            z 3 * pderivPhi (f.chart isNorth) (z 2) (z 3)) +
        (((z 2) ^ 2 + (z 3) ^ 2) ^ 2 + 1) *
          (-z 3 * pderivY (f.chart isNorth) (z 2) (z 3) +
            z 2 * pderivPhi (f.chart isNorth) (z 2) (z 3))) /
        (4 * (((z 2) ^ 2 + (z 3) ^ 2) ^ 2 + 1))) :=
    ((cr.pow 2).neg.mul
      ((((cρ2.pow 2).sub c1_const).mul crd).add
        (((cρ2.pow 2).add c1_const).mul cad))).div
      (c4_const.mul ((cρ2.pow 2).add c1_const)) hden1
  have c2 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec4 =>
      z 1 * (((((z 2) ^ 2 + (z 3) ^ 2) ^ 2 + 1) ^ 2 * pderivY (f.chart isNorth) (z 2) (z 3) +
        4 * (((z 2) ^ 2 + (z 3) ^ 2) ^ 2 + ((z 2) ^ 2 + (z 3) ^ 2) + 1) * z 2 *
          (z 2 * pderivY (f.chart isNorth) (z 2) (z 3) +
            z 3 * pderivPhi (f.chart isNorth) (z 2) (z 3)))) /
        (8 * (((z 2) ^ 2 + (z 3) ^ 2) + 1) ^ 2)) :=
    (cr.mul (((((cρ2.pow 2).add c1_const).pow 2).mul cfX).add
      (((c4_const.mul (((cρ2.pow 2).add cρ2).add c1_const)).mul cX).mul crd))).div
      (c8_const.mul ((cρ2.add c1_const).pow 2)) hden2
  have c3 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec4 =>
      z 1 * (((((z 2) ^ 2 + (z 3) ^ 2) ^ 2 + 1) ^ 2 * pderivPhi (f.chart isNorth) (z 2) (z 3) +
        4 * (((z 2) ^ 2 + (z 3) ^ 2) ^ 2 + ((z 2) ^ 2 + (z 3) ^ 2) + 1) * z 3 *
          (z 2 * pderivY (f.chart isNorth) (z 2) (z 3) +
            z 3 * pderivPhi (f.chart isNorth) (z 2) (z 3)))) /
        (8 * (((z 2) ^ 2 + (z 3) ^ 2) + 1) ^ 2)) :=
    (cr.mul (((((cρ2.pow 2).add c1_const).pow 2).mul cfY).add
      (((c4_const.mul (((cρ2.pow 2).add cρ2).add c1_const)).mul cY).mul crd))).div
      (c8_const.mul ((cρ2.add c1_const).pow 2)) hden2
  have heq : nhekFirstOrderGaugeStereoVec4 isNorth f = fun z : Vec4 =>
      (nhekFirstOrderGaugeStereoVec4 isNorth f z 0) • basisVec4 0 +
      (nhekFirstOrderGaugeStereoVec4 isNorth f z 1) • basisVec4 1 +
      (nhekFirstOrderGaugeStereoVec4 isNorth f z 2) • basisVec4 2 +
      (nhekFirstOrderGaugeStereoVec4 isNorth f z 3) • basisVec4 3 := by
    ext z i; fin_cases i <;> simp [basisVec4_apply]
  rw [heq]
  exact (((c0.smul contDiff_const).add (c1.smul contDiff_const)).add
    (c2.smul contDiff_const)).add (c3.smul contDiff_const)

/-- Exact `stereoTransition4`-relatedness `J_Θ *ᵥ X_{f, true} = X_{f, false} ∘ Θ` on `{X² + Y² ≠ 0}`. -/
lemma nhekFirstOrderGaugeStereoVec4_pushforward (f : SmoothS2Func)
    {z : Vec4} (hz : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0) (α : Fin 4) :
    (∑ k : Fin 4, jacobianMat4 stereoTransition4 z α k *
      nhekFirstOrderGaugeStereoVec4 true f z k) =
      nhekFirstOrderGaugeStereoVec4 false f (stereoTransition4 z) α := by
  set X := z 2
  set Y := z 3
  set ρ2 := X ^ 2 + Y ^ 2
  set U := X / ρ2
  set V := Y / ρ2
  have hfS : DifferentiableAt ℝ (Function.uncurry (f.chart false)) (U, V) :=
    (f.smooth false).contDiffAt.differentiableAt (by simp)
  have hfS' : DifferentiableAt ℝ (Function.uncurry (f.chart false))
      (X / (X ^ 2 + Y ^ 2), Y / (X ^ 2 + Y ^ 2)) := hfS
  -- Express `f_X, f_Y` at `(X, Y)` in terms of `f_U, f_V` at `(U, V)` via `f.chart_compat`:
  have hfX_eq : pderivY (f.chart true) X Y =
      ((Y ^ 2 - X ^ 2) / ρ2 ^ 2) * pderivY (f.chart false) U V +
      (-2 * X * Y / ρ2 ^ 2) * pderivPhi (f.chart false) U V := by
    have hev : (fun s => f.chart true s Y) =ᶠ[nhds X]
        fun s => f.chart false (s / (s ^ 2 + Y ^ 2)) (Y / (s ^ 2 + Y ^ 2)) := by
      have hopen : IsOpen {s : ℝ | s ^ 2 + Y ^ 2 ≠ 0} :=
        isOpen_ne_fun ((continuous_id.pow 2).add continuous_const) continuous_const
      filter_upwards [hopen.mem_nhds hz] with s hs using (f.chart_compat s Y hs).symm
    unfold pderivY
    rw [hev.deriv_eq]
    have hd1 : HasDerivAt (fun s : ℝ => s / (s ^ 2 + Y ^ 2)) ((Y ^ 2 - X ^ 2) / ρ2 ^ 2) X := by
      have hden : HasDerivAt (fun s : ℝ => s ^ 2 + Y ^ 2) (2 * X) X :=
        (((hasDerivAt_id X).pow 2).add_const (Y ^ 2)).congr_deriv (by simp)
      exact ((hasDerivAt_id X).div hden hz).congr_deriv (by dsimp [ρ2]; ring)
    have hd2 : HasDerivAt (fun s : ℝ => Y / (s ^ 2 + Y ^ 2)) (-2 * X * Y / ρ2 ^ 2) X := by
      have hden : HasDerivAt (fun s : ℝ => s ^ 2 + Y ^ 2) (2 * X) X :=
        (((hasDerivAt_id X).pow 2).add_const (Y ^ 2)).congr_deriv (by simp)
      exact ((hasDerivAt_const X Y).div hden hz).congr_deriv (by dsimp [ρ2]; ring)
    have hcomp := HasFDerivAt.comp_hasDerivAt X hfS'.hasFDerivAt (hd1.prodMk hd2)
    have hcomp_d : deriv (fun s => f.chart false (s / (s ^ 2 + Y ^ 2)) (Y / (s ^ 2 + Y ^ 2))) X =
        fderiv ℝ (Function.uncurry (f.chart false)) (U, V)
          ((Y ^ 2 - X ^ 2) / ρ2 ^ 2, -2 * X * Y / ρ2 ^ 2) := hcomp.deriv
    have hdecomp : ((Y ^ 2 - X ^ 2) / ρ2 ^ 2, -2 * X * Y / ρ2 ^ 2) =
        ((Y ^ 2 - X ^ 2) / ρ2 ^ 2) • ((1 : ℝ), (0 : ℝ)) +
        (-2 * X * Y / ρ2 ^ 2) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    have h1 : fderiv ℝ (Function.uncurry (f.chart false)) (U, V) (1, 0) =
        pderivY (f.chart false) U V :=
      (hfS.hasFDerivAt.comp_hasDerivAt U
        ((hasDerivAt_id U).prodMk (hasDerivAt_const U V))).deriv.symm
    have h2 : fderiv ℝ (Function.uncurry (f.chart false)) (U, V) (0, 1) =
        pderivPhi (f.chart false) U V :=
      (hfS.hasFDerivAt.comp_hasDerivAt V
        ((hasDerivAt_const V U).prodMk (hasDerivAt_id V))).deriv.symm
    rw [hcomp_d, hdecomp, map_add, map_smul, map_smul, h1, h2]
    simp [smul_eq_mul, pderivY]
  have hfY_eq : pderivPhi (f.chart true) X Y =
      (-2 * X * Y / ρ2 ^ 2) * pderivY (f.chart false) U V +
      ((X ^ 2 - Y ^ 2) / ρ2 ^ 2) * pderivPhi (f.chart false) U V := by
    have hev : (fun s => f.chart true X s) =ᶠ[nhds Y]
        fun s => f.chart false (X / (X ^ 2 + s ^ 2)) (s / (X ^ 2 + s ^ 2)) := by
      have hopen : IsOpen {s : ℝ | X ^ 2 + s ^ 2 ≠ 0} :=
        isOpen_ne_fun (continuous_const.add (continuous_id.pow 2)) continuous_const
      filter_upwards [hopen.mem_nhds hz] with s hs using (f.chart_compat X s hs).symm
    unfold pderivPhi
    rw [hev.deriv_eq]
    have hd1 : HasDerivAt (fun s : ℝ => X / (X ^ 2 + s ^ 2)) (-2 * X * Y / ρ2 ^ 2) Y := by
      have hden : HasDerivAt (fun s : ℝ => X ^ 2 + s ^ 2) (2 * Y) Y :=
        (((hasDerivAt_id Y).pow 2).const_add (X ^ 2)).congr_deriv (by simp)
      exact ((hasDerivAt_const Y X).div hden hz).congr_deriv (by dsimp [ρ2]; ring)
    have hd2 : HasDerivAt (fun s : ℝ => s / (X ^ 2 + s ^ 2)) ((X ^ 2 - Y ^ 2) / ρ2 ^ 2) Y := by
      have hden : HasDerivAt (fun s : ℝ => X ^ 2 + s ^ 2) (2 * Y) Y :=
        (((hasDerivAt_id Y).pow 2).const_add (X ^ 2)).congr_deriv (by simp)
      exact ((hasDerivAt_id Y).div hden hz).congr_deriv (by dsimp [ρ2]; ring)
    have hcomp := HasFDerivAt.comp_hasDerivAt Y hfS'.hasFDerivAt (hd1.prodMk hd2)
    have hcomp_d : deriv (fun s => f.chart false (X / (X ^ 2 + s ^ 2)) (s / (X ^ 2 + s ^ 2))) Y =
        fderiv ℝ (Function.uncurry (f.chart false)) (U, V)
          (-2 * X * Y / ρ2 ^ 2, (X ^ 2 - Y ^ 2) / ρ2 ^ 2) := hcomp.deriv
    have hdecomp : (-2 * X * Y / ρ2 ^ 2, (X ^ 2 - Y ^ 2) / ρ2 ^ 2) =
        (-2 * X * Y / ρ2 ^ 2) • ((1 : ℝ), (0 : ℝ)) +
        ((X ^ 2 - Y ^ 2) / ρ2 ^ 2) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    have h1 : fderiv ℝ (Function.uncurry (f.chart false)) (U, V) (1, 0) =
        pderivY (f.chart false) U V :=
      (hfS.hasFDerivAt.comp_hasDerivAt U
        ((hasDerivAt_id U).prodMk (hasDerivAt_const U V))).deriv.symm
    have h2 : fderiv ℝ (Function.uncurry (f.chart false)) (U, V) (0, 1) =
        pderivPhi (f.chart false) U V :=
      (hfS.hasFDerivAt.comp_hasDerivAt V
        ((hasDerivAt_const V U).prodMk (hasDerivAt_id V))).deriv.symm
    rw [hcomp_d, hdecomp, map_add, map_smul, map_smul, h1, h2]
    simp [smul_eq_mul, pderivPhi]
  rw [jacobianMat4_stereoTransition4 hz]
  have hf0_eq : f.chart false U V = f.chart true X Y := f.chart_compat X Y hz
  have h1pN : ρ2 + 1 ≠ 0 := by dsimp [ρ2]; positivity
  have h1qN : ρ2 ^ 2 + 1 ≠ 0 := by dsimp [ρ2]; positivity
  have h1pS : (U ^ 2 + V ^ 2) + 1 ≠ 0 := by positivity
  have h1qS : (U ^ 2 + V ^ 2) ^ 2 + 1 ≠ 0 := by positivity
  fin_cases α <;>
  · simp only [nhekFirstOrderGaugeStereoVec4, stereoTransition4, Fin.sum_univ_four,
      mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      zero_mul, one_mul, add_zero, zero_add]
    change _ = _
    try rw [show z 2 / ((z 2) ^ 2 + (z 3) ^ 2) = U from rfl,
            show z 3 / ((z 2) ^ 2 + (z 3) ^ 2) = V from rfl,
            show z 2 = X from rfl, show z 3 = Y from rfl]
    try rw [hf0_eq]
    try rw [hfX_eq, hfY_eq]
    try (
      dsimp only [U, V, ρ2] at h1pN h1qN h1pS h1qS hz ⊢
      apply sub_eq_zero.mp
      field_simp [hz, h1pN, h1qN, h1pS, h1qS]
      ring)

/-- First-order (`n = 1`) residual Gaussian-null radial-gauge metric perturbation
`ℒ_{X_f} g_NHEK` on `ℝ⁴` in chart `isNorth` associated to `f ∈ C^∞(S²)`. -/
def nhekFirstOrderGaugeStereoPert4 (isNorth : Bool) (a₀ : ℝ) (f : SmoothS2Func) : Sym2Field4 :=
  fun z => Matrix.of
    (lieDerivMetric4 (nhekFirstOrderGaugeStereoVec4 isNorth f)
      (nhekStereoMetric4 isNorth a₀) z)

lemma isSymm_nhekFirstOrderGaugeStereoPert4 (isNorth : Bool) (a₀ : ℝ) (f : SmoothS2Func)
    (z : Vec4) :
    (nhekFirstOrderGaugeStereoPert4 isNorth a₀ f z).IsSymm := by
  have hsym : ∀ w : Vec4, ∀ a b : Fin 4,
      nhekStereoMetric4 isNorth a₀ w a b = nhekStereoMetric4 isNorth a₀ w b a :=
    fun w a b => congr_fun (congr_fun (isSymm_stereoSym2OfPolarData4 isNorth (nhekPolarData4 a₀) w) b) a
  ext i j
  have hfn : (fun w => nhekStereoMetric4 isNorth a₀ w j i) =
      fun w => nhekStereoMetric4 isNorth a₀ w i j := funext fun w => hsym w j i
  simp only [Matrix.transpose_apply, nhekFirstOrderGaugeStereoPert4, Matrix.of_apply,
    lieDerivMetric4, hfn]
  have hsum2 : (∑ σ : Fin 4, nhekStereoMetric4 isNorth a₀ z σ i *
      pderiv4 j (fun w => nhekFirstOrderGaugeStereoVec4 isNorth f w σ) z) =
    ∑ σ : Fin 4, nhekStereoMetric4 isNorth a₀ z i σ *
      pderiv4 j (fun w => nhekFirstOrderGaugeStereoVec4 isNorth f w σ) z :=
    Finset.sum_congr rfl fun σ _ => by rw [hsym z σ i]
  have hsum3 : (∑ σ : Fin 4, nhekStereoMetric4 isNorth a₀ z j σ *
      pderiv4 i (fun w => nhekFirstOrderGaugeStereoVec4 isNorth f w σ) z) =
    ∑ σ : Fin 4, nhekStereoMetric4 isNorth a₀ z σ j *
      pderiv4 i (fun w => nhekFirstOrderGaugeStereoVec4 isNorth f w σ) z :=
    Finset.sum_congr rfl fun σ _ => by rw [hsym z j σ]
  rw [hsum2, hsum3]
  ring

lemma contDiff_nhekFirstOrderGaugeStereoPert4 (isNorth : Bool) (a₀ : ℝ) (f : SmoothS2Func)
    (μ ν : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Vec4 => nhekFirstOrderGaugeStereoPert4 isNorth a₀ f z μ ν) := by
  rw [← contDiffOn_univ]
  unfold nhekFirstOrderGaugeStereoPert4
  simp only [Matrix.of_apply, lieDerivMetric4]
  have hX := (contDiff_nhekFirstOrderGaugeStereoVec4 isNorth f).contDiffOn (s := univ)
  have hg := fun a b => (contDiff_nhekStereoMetric4 isNorth a₀ a b).contDiffOn (s := univ)
  refine ((ContDiffOn.sum fun σ _ =>
    ((contDiff_coord4 σ).comp_contDiffOn hX).mul
      (contDiffOn_pderiv4_top σ isOpen_univ (hg μ ν))).add
    (ContDiffOn.sum fun σ _ =>
      (hg σ ν).mul
        (contDiffOn_pderiv4_top μ isOpen_univ ((contDiff_coord4 σ).comp_contDiffOn hX)))).add
    (ContDiffOn.sum fun σ _ =>
      (hg μ σ).mul
        (contDiffOn_pderiv4_top ν isOpen_univ ((contDiff_coord4 σ).comp_contDiffOn hX)))

/-- `nhekFirstOrderGaugeStereoPert4` preserves the Gaussian-null radial gauge `H_{1, μ} = 0`
everywhere on `ℝ⁴`. -/
lemma nhekFirstOrderGaugeStereoPert4_radial_gauge (isNorth : Bool) (a₀ : ℝ) (f : SmoothS2Func)
    (z : Vec4) (μ : Fin 4) :
    nhekFirstOrderGaugeStereoPert4 isNorth a₀ f z 1 μ = 0 := by
  set r := z 1
  set X := z 2
  set Y := z 3
  set ρ2 := X ^ 2 + Y ^ 2
  have hent := fun w => nhekStereoMetric4_entries isNorth a₀ w
  have hf : IsSmooth2D (f.chart isNorth) := f.smooth isNorth
  have hX_cd := contDiff_nhekFirstOrderGaugeStereoVec4 isNorth f
  have hX_diff : ∀ σ : Fin 4,
      DifferentiableAt ℝ (fun w : Vec4 => nhekFirstOrderGaugeStereoVec4 isNorth f w σ) z :=
    fun σ => (((contDiff_coord4 (n := 1) σ).comp
      (hX_cd.of_le (by simp))).differentiable one_ne_zero) z
  have hg_diff : ∀ a b : Fin 4,
      DifferentiableAt ℝ (fun w : Vec4 => nhekStereoMetric4 isNorth a₀ w a b) z :=
    fun a b => ((contDiff_nhekStereoMetric4 isNorth a₀ a b).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable one_ne_zero z
  have hpX0 : ∀ a : Fin 4,
      pderiv4 a (fun w => nhekFirstOrderGaugeStereoVec4 isNorth f w 0) z =
        if a = 2 then -pderivY (f.chart isNorth) X Y / 2
        else if a = 3 then -pderivPhi (f.chart isNorth) X Y / 2
        else 0 := by
    intro a
    have hfn : (fun w : Vec4 => nhekFirstOrderGaugeStereoVec4 isNorth f w 0) =
        fun w : Vec4 => (-1 / 2 : ℝ) * lift2DVec4 (f.chart isNorth) w := by
      ext w; simp [nhekFirstOrderGaugeStereoVec4, lift2DVec4]; ring
    rw [hfn, pderiv4_const_mul ((contDiff_lift2DVec4 hf).differentiable (by simp) z) (-1 / 2) a,
        pderiv4_lift2DVec4 hf z a]
    fin_cases a <;> simp [X, Y] <;> ring
  have hpX1_1 : pderiv4 1 (fun w => nhekFirstOrderGaugeStereoVec4 isNorth f w 1) z =
      -2 * r * ((ρ2 ^ 2 - 1) * (X * pderivY (f.chart isNorth) X Y +
          Y * pderivPhi (f.chart isNorth) X Y) +
        (ρ2 ^ 2 + 1) * (-Y * pderivY (f.chart isNorth) X Y +
          X * pderivPhi (f.chart isNorth) X Y)) / (4 * (ρ2 ^ 2 + 1)) := by
    refine pderiv4_eq_of_hasDerivAt (hX_diff 1) ?_
    have hsh : (fun t : ℝ => nhekFirstOrderGaugeStereoVec4 isNorth f (z + t • basisVec4 1) 1) =
        fun t : ℝ => -(r + t) ^ 2 *
          ((ρ2 ^ 2 - 1) * (X * pderivY (f.chart isNorth) X Y +
              Y * pderivPhi (f.chart isNorth) X Y) +
            (ρ2 ^ 2 + 1) * (-Y * pderivY (f.chart isNorth) X Y +
              X * pderivPhi (f.chart isNorth) X Y)) / (4 * (ρ2 ^ 2 + 1)) := by
      ext t; simp [nhekFirstOrderGaugeStereoVec4, basisVec4_apply, r, X, Y, ρ2]
    rw [hsh]
    exact ((((((hasDerivAt_id (0 : ℝ)).const_add r).pow 2).neg).mul_const _).div_const
      _).congr_deriv (by simp)
  have hpX2_1 : pderiv4 1 (fun w => nhekFirstOrderGaugeStereoVec4 isNorth f w 2) z =
      ((ρ2 ^ 2 + 1) ^ 2 * pderivY (f.chart isNorth) X Y +
        4 * (ρ2 ^ 2 + ρ2 + 1) * X *
          (X * pderivY (f.chart isNorth) X Y + Y * pderivPhi (f.chart isNorth) X Y)) /
        (8 * (ρ2 + 1) ^ 2) := by
    refine pderiv4_eq_of_hasDerivAt (hX_diff 2) ?_
    have hsh : (fun t : ℝ => nhekFirstOrderGaugeStereoVec4 isNorth f (z + t • basisVec4 1) 2) =
        fun t : ℝ => (r + t) *
          (((ρ2 ^ 2 + 1) ^ 2 * pderivY (f.chart isNorth) X Y +
            4 * (ρ2 ^ 2 + ρ2 + 1) * X *
              (X * pderivY (f.chart isNorth) X Y + Y * pderivPhi (f.chart isNorth) X Y))) /
          (8 * (ρ2 + 1) ^ 2) := by
      ext t; simp [nhekFirstOrderGaugeStereoVec4, basisVec4_apply, r, X, Y, ρ2]
    rw [hsh]
    exact ((((hasDerivAt_id (0 : ℝ)).const_add r).mul_const _).div_const _).congr_deriv (by ring)
  have hpX3_1 : pderiv4 1 (fun w => nhekFirstOrderGaugeStereoVec4 isNorth f w 3) z =
      ((ρ2 ^ 2 + 1) ^ 2 * pderivPhi (f.chart isNorth) X Y +
        4 * (ρ2 ^ 2 + ρ2 + 1) * Y *
          (X * pderivY (f.chart isNorth) X Y + Y * pderivPhi (f.chart isNorth) X Y)) /
        (8 * (ρ2 + 1) ^ 2) := by
    refine pderiv4_eq_of_hasDerivAt (hX_diff 3) ?_
    have hsh : (fun t : ℝ => nhekFirstOrderGaugeStereoVec4 isNorth f (z + t • basisVec4 1) 3) =
        fun t : ℝ => (r + t) *
          (((ρ2 ^ 2 + 1) ^ 2 * pderivPhi (f.chart isNorth) X Y +
            4 * (ρ2 ^ 2 + ρ2 + 1) * Y *
              (X * pderivY (f.chart isNorth) X Y + Y * pderivPhi (f.chart isNorth) X Y))) /
          (8 * (ρ2 + 1) ^ 2) := by
      ext t; simp [nhekFirstOrderGaugeStereoVec4, basisVec4_apply, r, X, Y, ρ2]
    rw [hsh]
    exact ((((hasDerivAt_id (0 : ℝ)).const_add r).mul_const _).div_const _).congr_deriv (by ring)
  have hpG10_0 : pderiv4 0 (fun w => nhekStereoMetric4 isNorth a₀ w 1 0) z = 0 :=
    pderiv4_eq_zero_of_indep (hg_diff 1 0) fun t => by
      rw [(hent _).2.1, (hent z).2.1]; simp [basisVec4_apply]
  have hpG10_1 : pderiv4 1 (fun w => nhekStereoMetric4 isNorth a₀ w 1 0) z = 0 :=
    pderiv4_eq_zero_of_indep (hg_diff 1 0) fun t => by
      rw [(hent _).2.1, (hent z).2.1]; simp [basisVec4_apply]
  have h1p : ρ2 + 1 ≠ 0 := by dsimp [ρ2]; positivity
  have h1p2 : (ρ2 + 1) ^ 2 ≠ 0 := pow_ne_zero 2 h1p
  have h1q : ρ2 ^ 2 + 1 ≠ 0 := by dsimp [ρ2]; positivity
  have hpG10_2 : pderiv4 2 (fun w => nhekStereoMetric4 isNorth a₀ w 1 0) z =
      8 * a₀ ^ 2 * X * (ρ2 - 1) / (ρ2 + 1) ^ 3 := by
    refine pderiv4_eq_of_hasDerivAt (hg_diff 1 0) ?_
    have hsh : (fun t : ℝ => nhekStereoMetric4 isNorth a₀ (z + t • basisVec4 2) 1 0) =
        fun t : ℝ => 2 * a₀ ^ 2 * ((((X + t) ^ 2 + Y ^ 2) ^ 2 + 1)) /
          (((X + t) ^ 2 + Y ^ 2) + 1) ^ 2 := by
      ext t; rw [(hent _).2.1]; simp [basisVec4_apply, X, Y]
    rw [hsh]
    have hxt : HasDerivAt (fun t : ℝ => (X + t) ^ 2 + Y ^ 2) (2 * X) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_add X).pow 2).add_const (Y ^ 2)).congr_deriv (by simp)
    have hnum : HasDerivAt (fun t : ℝ => 2 * a₀ ^ 2 * ((((X + t) ^ 2 + Y ^ 2) ^ 2 + 1)))
        (8 * a₀ ^ 2 * X * ρ2) 0 :=
      (((hxt.pow 2).add_const 1).const_mul (2 * a₀ ^ 2)).congr_deriv (by dsimp [ρ2]; ring)
    have hden : HasDerivAt (fun t : ℝ => (((X + t) ^ 2 + Y ^ 2) + 1) ^ 2)
        (4 * X * (ρ2 + 1)) 0 :=
      ((hxt.add_const 1).pow 2).congr_deriv (by dsimp [ρ2]; ring)
    exact (hnum.div hden (by simpa [ρ2] using h1p2)).congr_deriv
      (by dsimp [ρ2] at h1p h1p2 ⊢; field_simp [h1p, h1p2]; ring)
  have hpG10_3 : pderiv4 3 (fun w => nhekStereoMetric4 isNorth a₀ w 1 0) z =
      8 * a₀ ^ 2 * Y * (ρ2 - 1) / (ρ2 + 1) ^ 3 := by
    refine pderiv4_eq_of_hasDerivAt (hg_diff 1 0) ?_
    have hsh : (fun t : ℝ => nhekStereoMetric4 isNorth a₀ (z + t • basisVec4 3) 1 0) =
        fun t : ℝ => 2 * a₀ ^ 2 * (((X ^ 2 + (Y + t) ^ 2) ^ 2 + 1)) /
          ((X ^ 2 + (Y + t) ^ 2) + 1) ^ 2 := by
      ext t; rw [(hent _).2.1]; simp [basisVec4_apply, X, Y]
    rw [hsh]
    have hyt : HasDerivAt (fun t : ℝ => X ^ 2 + (Y + t) ^ 2) (2 * Y) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_add Y).pow 2).const_add (X ^ 2)).congr_deriv (by simp)
    have hnum : HasDerivAt (fun t : ℝ => 2 * a₀ ^ 2 * (((X ^ 2 + (Y + t) ^ 2) ^ 2 + 1)))
        (8 * a₀ ^ 2 * Y * ρ2) 0 :=
      (((hyt.pow 2).add_const 1).const_mul (2 * a₀ ^ 2)).congr_deriv (by dsimp [ρ2]; ring)
    have hden : HasDerivAt (fun t : ℝ => ((X ^ 2 + (Y + t) ^ 2) + 1) ^ 2)
        (4 * Y * (ρ2 + 1)) 0 :=
      ((hyt.add_const 1).pow 2).congr_deriv (by dsimp [ρ2]; ring)
    exact (hnum.div hden (by simpa [ρ2] using h1p2)).congr_deriv
      (by dsimp [ρ2] at h1p h1p2 ⊢; field_simp [h1p, h1p2]; ring)
  have hpG1_zero : ∀ b : Fin 4, b ≠ 0 → ∀ σ : Fin 4,
      pderiv4 σ (fun w => nhekStereoMetric4 isNorth a₀ w 1 b) z = 0 := by
    intro b hb σ
    have h0 : (fun w => nhekStereoMetric4 isNorth a₀ w 1 b) = fun _ => 0 := by
      ext w
      fin_cases b
      · exact absurd rfl hb
      · exact (hent w).2.2.1
      · exact (hent w).2.2.2.1
      · exact (hent w).2.2.2.2.2.1
    rw [h0]; exact pderiv4_const σ 0 z
  obtain ⟨_, h10, h11, h12, h21, h13, h31, _, h20, _, h30, h22, h23, h32, h33⟩ := hent z
  unfold nhekFirstOrderGaugeStereoPert4
  simp only [Matrix.of_apply, lieDerivMetric4, Fin.sum_univ_four]
  fin_cases μ
  · simp only [Fin.zero_eta, Fin.isValue, hpG10_0, hpG10_1, hpG10_2, hpG10_3,
      hpX0, hpX1_1, hpX2_1, hpX3_1, Fin.reduceEq, ↓reduceIte,
      h10, h11, h12, h13, h20, h30, mul_zero, zero_mul, add_zero, zero_add]
    simp only [nhekFirstOrderGaugeStereoVec4, mkVec4_two, mkVec4_three]
    change _ = (0 : ℝ)
    dsimp only [r, X, Y, ρ2] at h1p h1q ⊢
    apply sub_eq_zero.mp
    field_simp [h1p, h1q]; ring
  · simp only [Fin.mk_one, Fin.isValue,
      hpG1_zero 1 (by decide), hpX0, Fin.reduceEq, ↓reduceIte,
      h10, h11, h12, h21, h13, h31, mul_zero, zero_mul, add_zero]
  · simp only [Fin.reduceFinMk, Fin.isValue,
      hpG1_zero 2 (by decide), hpX0, hpX2_1, hpX3_1, Fin.reduceEq, ↓reduceIte,
      h10, h12, h22, h32, h11, h13, mul_zero, zero_mul, add_zero, zero_add]
    dsimp only [r, X, Y, ρ2] at h1p h1q ⊢
    apply sub_eq_zero.mp
    field_simp [h1p, h1q]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue,
      hpG1_zero 3 (by decide), hpX0, hpX2_1, hpX3_1, Fin.reduceEq, ↓reduceIte,
      h10, h13, h23, h33, h11, h12, mul_zero, zero_mul, add_zero, zero_add]
    dsimp only [r, X, Y, ρ2] at h1p h1q ⊢
    apply sub_eq_zero.mp
    field_simp [h1p, h1q]; ring

/-- Chart-transition compatibility of `nhekFirstOrderGaugeStereoPert4` across `stereoTransition4`. -/
lemma nhekFirstOrderGaugeStereoPert4_chart_compat (a₀ : ℝ) (f : SmoothS2Func)
    {z : Vec4} (hz : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0) :
    pullbackSym2_4 stereoTransition4 (nhekFirstOrderGaugeStereoPert4 false a₀ f) z =
      nhekFirstOrderGaugeStereoPert4 true a₀ f z := by
  let U : Set Vec4 := {w : Vec4 | (w 2) ^ 2 + (w 3) ^ 2 ≠ 0}
  have hU_open : IsOpen U := isOpen_ne_fun
    (((coordCLM4 2).continuous.pow 2).add ((coordCLM4 3).continuous.pow 2)) continuous_const
  have hz_U : z ∈ U := hz
  have hmaps : MapsTo stereoTransition4 U univ := fun _ _ => Set.mem_univ _
  have h2top : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have h1top : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hg_pull : ∀ u ∈ U,
      pullbackSym2_4 stereoTransition4 (nhekStereoMetric4 false a₀) u =
        nhekStereoMetric4 true a₀ u :=
    fun _ hu => pullback_stereoTransition4_eq (nhekPolarData4 a₀) hu
  ext i j
  refine (lieDerivMetric4_pullback_on hU_open isOpen_univ hmaps
    (contDiffOn_stereoTransition4.of_le h2top)
    ((contDiff_nhekFirstOrderGaugeStereoVec4 true f).contDiffOn.of_le h1top)
    ((contDiff_nhekFirstOrderGaugeStereoVec4 false f).contDiffOn.of_le h1top)
    (fun p q => (contDiff_nhekStereoMetric4 false a₀ p q).contDiffOn.of_le h1top)
    (fun u hu α => nhekFirstOrderGaugeStereoVec4_pushforward f hu α)
    hz_U i j).symm.trans ?_
  unfold nhekFirstOrderGaugeStereoPert4
  simp only [Matrix.of_apply]
  have hev : ∀ p q : Fin 4,
      (fun u => pullbackSym2_4 stereoTransition4 (nhekStereoMetric4 false a₀) u p q) =ᶠ[nhds z]
      fun u => nhekStereoMetric4 true a₀ u p q := by
    intro p q
    filter_upwards [hU_open.mem_nhds hz_U] with u hu using
      congr_fun (congr_fun (hg_pull u hu) p) q
  unfold lieDerivMetric4
  rw [hg_pull z hz_U]
  congr 2
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [pderiv4_eq_of_eventuallyEq (hev i j) σ]

/-- **Two-chart `C^∞(S²)` linearized vacuum theorem for the `n = 1` residual radial-gauge orbit**:
For every `a₀ > 0`, `f ∈ C^∞(S²)`, and both North and South stereographic charts,
`nhekFirstOrderGaugeStereoPert4 isNorth a₀ f` solves `linearizedRicci4 = 0` on all of `ℝ⁴`. -/
theorem linearizedRicci4_nhekFirstOrderGaugeStereoPert4_eq_zero
    {a₀ : ℝ} (ha₀ : 0 < a₀) (f : SmoothS2Func) (isNorth : Bool) :
    ∀ z : Vec4, ∀ μ ν : Fin 4,
      linearizedRicci4 (nhekStereoMetric4 isNorth a₀)
        (nhekFirstOrderGaugeStereoPert4 isNorth a₀ f) z μ ν = 0 := fun z μ ν =>
  linearizedRicci4_lieDerivMetric4_eq_zero
    (satisfiesEinsteinVacuum4_nhekStereoMetric4 ha₀ isNorth)
    (contDiff_nhekFirstOrderGaugeStereoVec4 isNorth f).contDiffOn
    z (Set.mem_univ z) μ ν

/-- Inverse `2 × 2` angular metric components of `nhekStereoMetric4 isNorth a₀` on `S²`. -/
def nhekStereoAngInv22 (a₀ X Y : ℝ) : ℝ :=
  let ρ2 := X ^ 2 + Y ^ 2
  ((ρ2 ^ 2 + 1) ^ 2 + 4 * (ρ2 ^ 2 + ρ2 + 1) * X ^ 2) / (8 * a₀ ^ 2 * (ρ2 ^ 2 + 1))

def nhekStereoAngInv23 (a₀ X Y : ℝ) : ℝ :=
  let ρ2 := X ^ 2 + Y ^ 2
  X * Y * (ρ2 ^ 2 + ρ2 + 1) / (2 * a₀ ^ 2 * (ρ2 ^ 2 + 1))

def nhekStereoAngInv33 (a₀ X Y : ℝ) : ℝ :=
  let ρ2 := X ^ 2 + Y ^ 2
  ((ρ2 ^ 2 + 1) ^ 2 + 4 * (ρ2 ^ 2 + ρ2 + 1) * Y ^ 2) / (8 * a₀ ^ 2 * (ρ2 ^ 2 + 1))

/-- Intrinsic `S²` transverse horizon trace `γ^{AB} H_{AB}|_{r=1}` in stereographic coordinates. -/
def nhekStereoHorizonTrace (a₀ : ℝ) (H : Sym2Field4) (X Y : ℝ) : ℝ :=
  let z := mkVec4 0 1 X Y
  nhekStereoAngInv22 a₀ X Y * H z 2 2 +
    nhekStereoAngInv23 a₀ X Y * (H z 2 3 + H z 3 2) +
    nhekStereoAngInv33 a₀ X Y * H z 3 3

private lemma nhekStereoAngInv_mul_entries {a₀ : ℝ} (ha₀ : a₀ ≠ 0) (isNorth : Bool) (X Y : ℝ) :
    let z := mkVec4 0 1 X Y
    let g := nhekStereoMetric4 isNorth a₀ z
    nhekStereoAngInv22 a₀ X Y * g 2 2 + nhekStereoAngInv23 a₀ X Y * g 3 2 = 1 ∧
    nhekStereoAngInv22 a₀ X Y * g 2 3 + nhekStereoAngInv23 a₀ X Y * g 3 3 = 0 ∧
    nhekStereoAngInv23 a₀ X Y * g 2 2 + nhekStereoAngInv33 a₀ X Y * g 3 2 = 0 ∧
    nhekStereoAngInv23 a₀ X Y * g 2 3 + nhekStereoAngInv33 a₀ X Y * g 3 3 = 1 := by
  dsimp only
  have ha2 : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 ha₀
  have h1p : (X ^ 2 + Y ^ 2) + 1 ≠ 0 := by positivity
  have h1q : (X ^ 2 + Y ^ 2) ^ 2 + 1 ≠ 0 := by positivity
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h22, h23, h32, h33⟩ :=
    nhekStereoMetric4_entries isNorth a₀ (mkVec4 0 1 X Y)
  simp only [mkVec4_two, mkVec4_three] at h22 h23 h32 h33
  rw [h22, h23, h32, h33]
  unfold nhekStereoAngInv22 nhekStereoAngInv23 nhekStereoAngInv33
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply sub_eq_zero.mp; field_simp [ha2, h1p, h1q]; ring)

lemma nhekStereoHorizonTrace_kerrFirstOrder {a₀ : ℝ} (ha₀ : a₀ ≠ 0) (isNorth : Bool) (X Y : ℝ) :
    nhekStereoHorizonTrace a₀ (nhekKerrFirstOrderStereoPert4 isNorth a₀) X Y = 2 / a₀ := by
  have ha2 : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 ha₀
  have hp1 : 1 + (X ^ 2 + Y ^ 2) ≠ 0 := one_add_sq_add_sq_ne_zero X Y
  have hq4 : (X ^ 2 + Y ^ 2) ^ 2 + 1 ≠ 0 := by positivity
  have hsy : 1 + (stereoY isNorth X Y) ^ 2 ≠ 0 := by positivity
  have hsy_def : stereoY isNorth X Y =
      poleSign isNorth * (1 - (X ^ 2 + Y ^ 2)) / (1 + (X ^ 2 + Y ^ 2)) := rfl
  have hε2 : (poleSign isNorth) ^ 2 = 1 := poleSign_sq isNorth
  unfold nhekStereoHorizonTrace nhekStereoAngInv22 nhekStereoAngInv23 nhekStereoAngInv33
    nhekKerrFirstOrderStereoPert4 stereoSym2OfPolarData4 nhekKerrFirstOrderPolarData4
  simp only [mkVec4_one, mkVec4_two, mkVec4_three,
    Matrix.of_apply, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  cases isNorth <;>
  · simp only [poleSign, Bool.false_eq_true, ↓reduceIte] at hsy_def ⊢
    apply sub_eq_zero.mp
    field_simp [ha₀, ha2, hp1, hq4, hsy]
    rw [hsy_def]
    field_simp [ha₀, ha2, hp1, hq4]
    ring

/-- At a global maximum `(b₀, X₀, Y₀)` of `f ∈ C^∞(S²)`, the horizon trace of
`nhekFirstOrderGaugeStereoPert4 b₀ a₀ f` is `≤ 0`. -/
private lemma nhekStereoHorizonTrace_gauge_nonpos_at_max {a₀ : ℝ} (ha₀ : a₀ ≠ 0)
    (f : SmoothS2Func) {b₀ : Bool} {X₀ Y₀ : ℝ}
    (hmax : ∀ X Y : ℝ, f.chart b₀ X Y ≤ f.chart b₀ X₀ Y₀) :
    nhekStereoHorizonTrace a₀ (nhekFirstOrderGaugeStereoPert4 b₀ a₀ f) X₀ Y₀ ≤ 0 := by
  obtain ⟨hfX0, hfY0, hquad⟩ :=
    smooth2D_global_max_first_second_deriv (f.smooth b₀) hmax
  let z₀ := mkVec4 0 1 X₀ Y₀
  let Xf := nhekFirstOrderGaugeStereoVec4 b₀ f
  have hf : IsSmooth2D (f.chart b₀) := f.smooth b₀
  have hfX_s : IsSmooth2D (pderivY (f.chart b₀)) := isSmooth2D_pderivY hf
  have hfY_s : IsSmooth2D (pderivPhi (f.chart b₀)) := isSmooth2D_pderivPhi hf
  have hXf_cd := contDiff_nhekFirstOrderGaugeStereoVec4 b₀ f
  have hXf_diff : ∀ σ : Fin 4, DifferentiableAt ℝ (fun w => Xf w σ) z₀ :=
    fun σ => (((contDiff_coord4 (n := 1) σ).comp
      (hXf_cd.of_le (by simp))).differentiable one_ne_zero) z₀
  -- At `z₀`, `Xf z₀ 1 = Xf z₀ 2 = Xf z₀ 3 = 0` and `∂_A Xf_0(z₀) = 0`:
  have hXf1 : Xf z₀ 1 = 0 := by simp [Xf, z₀, nhekFirstOrderGaugeStereoVec4, hfX0, hfY0]
  have hXf2 : Xf z₀ 2 = 0 := by simp [Xf, z₀, nhekFirstOrderGaugeStereoVec4, hfX0, hfY0]
  have hXf3 : Xf z₀ 3 = 0 := by simp [Xf, z₀, nhekFirstOrderGaugeStereoVec4, hfX0, hfY0]
  have hpXf0_2 : pderiv4 2 (fun w => Xf w 0) z₀ = 0 := by
    have hfn : (fun w : Vec4 => Xf w 0) = fun w => (-1 / 2 : ℝ) * lift2DVec4 (f.chart b₀) w := by
      ext w; simp [Xf, nhekFirstOrderGaugeStereoVec4, lift2DVec4]; ring
    rw [hfn, pderiv4_const_mul ((contDiff_lift2DVec4 hf).differentiable (by simp) z₀) (-1 / 2) 2,
        pderiv4_lift2DVec4 hf z₀ 2]
    simp [z₀, hfX0]
  have hpXf0_3 : pderiv4 3 (fun w => Xf w 0) z₀ = 0 := by
    have hfn : (fun w : Vec4 => Xf w 0) = fun w => (-1 / 2 : ℝ) * lift2DVec4 (f.chart b₀) w := by
      ext w; simp [Xf, nhekFirstOrderGaugeStereoVec4, lift2DVec4]; ring
    rw [hfn, pderiv4_const_mul ((contDiff_lift2DVec4 hf).differentiable (by simp) z₀) (-1 / 2) 3,
        pderiv4_lift2DVec4 hf z₀ 3]
    simp [z₀, hfY0]
  have hpG_0 : ∀ a b : Fin 4,
      pderiv4 0 (fun w => nhekStereoMetric4 b₀ a₀ w a b) z₀ = 0 := by
    intro a b
    have hgd := ((contDiff_nhekStereoMetric4 b₀ a₀ a b).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable one_ne_zero z₀
    exact pderiv4_eq_zero_of_indep hgd fun t => by
      simp [nhekStereoMetric4, stereoSym2OfPolarData4, basisVec4_apply]
  obtain ⟨_, _, _, h12, h21, h13, h31, _⟩ := nhekStereoMetric4_entries b₀ a₀ z₀
  obtain ⟨hi1, hi2, hi3, hi4⟩ := nhekStereoAngInv_mul_entries ha₀ b₀ X₀ Y₀
  have h23_sym : nhekStereoMetric4 b₀ a₀ z₀ 3 2 = nhekStereoMetric4 b₀ a₀ z₀ 2 3 :=
    congr_fun (congr_fun (isSymm_stereoSym2OfPolarData4 b₀ (nhekPolarData4 a₀) z₀) 2) 3
  -- Thus the contracted trace at `z₀` collapses to `2 * (∂_2 Xf_2(z₀) + ∂_3 Xf_3(z₀))`!
  have htrace_eq :
      nhekStereoHorizonTrace a₀ (nhekFirstOrderGaugeStereoPert4 b₀ a₀ f) X₀ Y₀ =
        2 * (pderiv4 2 (fun w => Xf w 2) z₀ + pderiv4 3 (fun w => Xf w 3) z₀) := by
    unfold nhekStereoHorizonTrace nhekFirstOrderGaugeStereoPert4
    change nhekStereoAngInv22 a₀ X₀ Y₀ * lieDerivMetric4 Xf (nhekStereoMetric4 b₀ a₀) z₀ 2 2 +
        nhekStereoAngInv23 a₀ X₀ Y₀ *
          (lieDerivMetric4 Xf (nhekStereoMetric4 b₀ a₀) z₀ 2 3 +
            lieDerivMetric4 Xf (nhekStereoMetric4 b₀ a₀) z₀ 3 2) +
        nhekStereoAngInv33 a₀ X₀ Y₀ * lieDerivMetric4 Xf (nhekStereoMetric4 b₀ a₀) z₀ 3 3 = _
    unfold lieDerivMetric4
    simp only [Fin.sum_univ_four, Fin.isValue,
      hpG_0, hXf1, hXf2, hXf3, hpXf0_2, hpXf0_3, h12, h21, h13, h31,
      mul_zero, zero_mul, add_zero, zero_add]
    dsimp only [z₀] at h23_sym ⊢
    rw [h23_sym] at hi1 hi3 ⊢
    linear_combination
      (2 * pderiv4 2 (fun w => Xf w 2) (mkVec4 0 1 X₀ Y₀)) * hi1 +
      (2 * pderiv4 2 (fun w => Xf w 3) (mkVec4 0 1 X₀ Y₀)) * hi2 +
      (2 * pderiv4 3 (fun w => Xf w 2) (mkVec4 0 1 X₀ Y₀)) * hi3 +
      (2 * pderiv4 3 (fun w => Xf w 3) (mkVec4 0 1 X₀ Y₀)) * hi4
  rw [htrace_eq]
  set ρ2 := X₀ ^ 2 + Y₀ ^ 2
  have h1p2 : 8 * (ρ2 + 1) ^ 2 ≠ 0 := by dsimp [ρ2]; positivity
  -- Compute `pderiv4 2 (Xf · 2) z₀` and `pderiv4 3 (Xf · 3) z₀` using `hfX0 = hfY0 = 0`:
  have hp22 : pderiv4 2 (fun w => Xf w 2) z₀ =
      ((ρ2 ^ 2 + 1) ^ 2 * pderivY (pderivY (f.chart b₀)) X₀ Y₀ +
        4 * (ρ2 ^ 2 + ρ2 + 1) * X₀ *
          (X₀ * pderivY (pderivY (f.chart b₀)) X₀ Y₀ +
            Y₀ * pderivY (pderivPhi (f.chart b₀)) X₀ Y₀)) /
        (8 * (ρ2 + 1) ^ 2) := by
    refine pderiv4_eq_of_hasDerivAt (hXf_diff 2) ?_
    have hsh : (fun t : ℝ => Xf (z₀ + t • basisVec4 2) 2) = fun t : ℝ =>
        let Xt := X₀ + t
        let rt := Xt ^ 2 + Y₀ ^ 2
        (((rt ^ 2 + 1) ^ 2 * pderivY (f.chart b₀) Xt Y₀ +
          4 * (rt ^ 2 + rt + 1) * Xt *
            (Xt * pderivY (f.chart b₀) Xt Y₀ + Y₀ * pderivPhi (f.chart b₀) Xt Y₀))) /
          (8 * (rt + 1) ^ 2) := by
      ext t; simp [Xf, z₀, nhekFirstOrderGaugeStereoVec4, basisVec4_apply]
    rw [hsh]
    have hd_fX : HasDerivAt (fun t => pderivY (f.chart b₀) (X₀ + t) Y₀)
        (pderivY (pderivY (f.chart b₀)) X₀ Y₀) 0 := by
      have hd := hasDerivAt_pderivY hfX_s X₀ Y₀
      have h0 : X₀ + id (0 : ℝ) = X₀ := by simp
      rw [← h0] at hd
      simpa [Function.comp_def] using hd.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add X₀)
    have hd_fY : HasDerivAt (fun t => pderivPhi (f.chart b₀) (X₀ + t) Y₀)
        (pderivY (pderivPhi (f.chart b₀)) X₀ Y₀) 0 := by
      have hd := hasDerivAt_pderivY hfY_s X₀ Y₀
      have h0 : X₀ + id (0 : ℝ) = X₀ := by simp
      rw [← h0] at hd
      simpa [Function.comp_def] using hd.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add X₀)
    have hd_Xt : HasDerivAt (fun t : ℝ => X₀ + t) 1 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add X₀).congr_deriv (by simp)
    have hd_rt : HasDerivAt (fun t : ℝ => (X₀ + t) ^ 2 + Y₀ ^ 2) (2 * X₀) 0 :=
      ((hd_Xt.pow 2).add_const (Y₀ ^ 2)).congr_deriv (by ring)
    have hd_p1 : HasDerivAt (fun t : ℝ => (((X₀ + t) ^ 2 + Y₀ ^ 2) ^ 2 + 1) ^ 2)
        (8 * X₀ * ρ2 * (ρ2 ^ 2 + 1)) 0 :=
      (((hd_rt.pow 2).add_const 1).pow 2).congr_deriv (by dsimp [ρ2]; ring)
    have hd_p2 : HasDerivAt (fun t : ℝ =>
        4 * (((X₀ + t) ^ 2 + Y₀ ^ 2) ^ 2 + ((X₀ + t) ^ 2 + Y₀ ^ 2) + 1) * (X₀ + t))
        (4 * ((2 * ρ2 + 1) * (2 * X₀) * X₀ + (ρ2 ^ 2 + ρ2 + 1))) 0 :=
      ((((hd_rt.pow 2).fun_add hd_rt).add_const 1).const_mul 4 |>.fun_mul hd_Xt).congr_deriv
        (by dsimp [ρ2]; ring)
    have hd_rd : HasDerivAt (fun t : ℝ =>
        (X₀ + t) * pderivY (f.chart b₀) (X₀ + t) Y₀ +
          Y₀ * pderivPhi (f.chart b₀) (X₀ + t) Y₀)
        (X₀ * pderivY (pderivY (f.chart b₀)) X₀ Y₀ +
          Y₀ * pderivY (pderivPhi (f.chart b₀)) X₀ Y₀) 0 :=
      ((hd_Xt.fun_mul hd_fX).fun_add (hd_fY.const_mul Y₀)).congr_deriv
        (by simp [hfX0])
    have hd_num : HasDerivAt (fun t : ℝ =>
        (((X₀ + t) ^ 2 + Y₀ ^ 2) ^ 2 + 1) ^ 2 * pderivY (f.chart b₀) (X₀ + t) Y₀ +
          4 * (((X₀ + t) ^ 2 + Y₀ ^ 2) ^ 2 + ((X₀ + t) ^ 2 + Y₀ ^ 2) + 1) * (X₀ + t) *
            ((X₀ + t) * pderivY (f.chart b₀) (X₀ + t) Y₀ +
              Y₀ * pderivPhi (f.chart b₀) (X₀ + t) Y₀))
        ((ρ2 ^ 2 + 1) ^ 2 * pderivY (pderivY (f.chart b₀)) X₀ Y₀ +
          4 * (ρ2 ^ 2 + ρ2 + 1) * X₀ *
            (X₀ * pderivY (pderivY (f.chart b₀)) X₀ Y₀ +
              Y₀ * pderivY (pderivPhi (f.chart b₀)) X₀ Y₀)) 0 :=
      ((hd_p1.fun_mul hd_fX).fun_add (hd_p2.fun_mul hd_rd)).congr_deriv
        (by simp [hfX0, hfY0, ρ2])
    have hd_den : HasDerivAt (fun t : ℝ => 8 * (((X₀ + t) ^ 2 + Y₀ ^ 2) + 1) ^ 2)
        (32 * X₀ * (ρ2 + 1)) 0 :=
      (((hd_rt.add_const 1).pow 2).const_mul 8).congr_deriv (by dsimp [ρ2]; ring)
    exact (hd_num.div hd_den (by simpa [ρ2] using h1p2)).congr_deriv (by
      have hnum0 : ((((X₀ + (0 : ℝ)) ^ 2 + Y₀ ^ 2) ^ 2 + 1) ^ 2 *
          pderivY (f.chart b₀) (X₀ + 0) Y₀ +
        4 * (((X₀ + 0) ^ 2 + Y₀ ^ 2) ^ 2 + ((X₀ + 0) ^ 2 + Y₀ ^ 2) + 1) * (X₀ + 0) *
          ((X₀ + 0) * pderivY (f.chart b₀) (X₀ + 0) Y₀ +
            Y₀ * pderivPhi (f.chart b₀) (X₀ + 0) Y₀)) = 0 := by
        simp [hfX0, hfY0]
      rw [hnum0]
      simp only [zero_mul, sub_zero, add_zero]
      dsimp only [ρ2] at h1p2 ⊢
      field_simp [h1p2])
  have hp33 : pderiv4 3 (fun w => Xf w 3) z₀ =
      ((ρ2 ^ 2 + 1) ^ 2 * pderivPhi (pderivPhi (f.chart b₀)) X₀ Y₀ +
        4 * (ρ2 ^ 2 + ρ2 + 1) * Y₀ *
          (X₀ * pderivPhi (pderivY (f.chart b₀)) X₀ Y₀ +
            Y₀ * pderivPhi (pderivPhi (f.chart b₀)) X₀ Y₀)) /
        (8 * (ρ2 + 1) ^ 2) := by
    refine pderiv4_eq_of_hasDerivAt (hXf_diff 3) ?_
    have hsh : (fun t : ℝ => Xf (z₀ + t • basisVec4 3) 3) = fun t : ℝ =>
        let Yt := Y₀ + t
        let rt := X₀ ^ 2 + Yt ^ 2
        (((rt ^ 2 + 1) ^ 2 * pderivPhi (f.chart b₀) X₀ Yt +
          4 * (rt ^ 2 + rt + 1) * Yt *
            (X₀ * pderivY (f.chart b₀) X₀ Yt + Yt * pderivPhi (f.chart b₀) X₀ Yt))) /
          (8 * (rt + 1) ^ 2) := by
      ext t; simp [Xf, z₀, nhekFirstOrderGaugeStereoVec4, basisVec4_apply]
    rw [hsh]
    have hd_fX : HasDerivAt (fun t => pderivY (f.chart b₀) X₀ (Y₀ + t))
        (pderivPhi (pderivY (f.chart b₀)) X₀ Y₀) 0 := by
      have hd := hasDerivAt_pderivPhi hfX_s X₀ Y₀
      have h0 : Y₀ + id (0 : ℝ) = Y₀ := by simp
      rw [← h0] at hd
      simpa [Function.comp_def] using hd.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add Y₀)
    have hd_fY : HasDerivAt (fun t => pderivPhi (f.chart b₀) X₀ (Y₀ + t))
        (pderivPhi (pderivPhi (f.chart b₀)) X₀ Y₀) 0 := by
      have hd := hasDerivAt_pderivPhi hfY_s X₀ Y₀
      have h0 : Y₀ + id (0 : ℝ) = Y₀ := by simp
      rw [← h0] at hd
      simpa [Function.comp_def] using hd.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add Y₀)
    have hd_Yt : HasDerivAt (fun t : ℝ => Y₀ + t) 1 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add Y₀).congr_deriv (by simp)
    have hd_rt : HasDerivAt (fun t : ℝ => X₀ ^ 2 + (Y₀ + t) ^ 2) (2 * Y₀) 0 :=
      ((hd_Yt.pow 2).const_add (X₀ ^ 2)).congr_deriv (by ring)
    have hd_p1 : HasDerivAt (fun t : ℝ => ((X₀ ^ 2 + (Y₀ + t) ^ 2) ^ 2 + 1) ^ 2)
        (8 * Y₀ * ρ2 * (ρ2 ^ 2 + 1)) 0 :=
      (((hd_rt.pow 2).add_const 1).pow 2).congr_deriv (by dsimp [ρ2]; ring)
    have hd_p2 : HasDerivAt (fun t : ℝ =>
        4 * ((X₀ ^ 2 + (Y₀ + t) ^ 2) ^ 2 + (X₀ ^ 2 + (Y₀ + t) ^ 2) + 1) * (Y₀ + t))
        (4 * ((2 * ρ2 + 1) * (2 * Y₀) * Y₀ + (ρ2 ^ 2 + ρ2 + 1))) 0 :=
      ((((hd_rt.pow 2).fun_add hd_rt).add_const 1).const_mul 4 |>.fun_mul hd_Yt).congr_deriv
        (by dsimp [ρ2]; ring)
    have hd_rd : HasDerivAt (fun t : ℝ =>
        X₀ * pderivY (f.chart b₀) X₀ (Y₀ + t) +
          (Y₀ + t) * pderivPhi (f.chart b₀) X₀ (Y₀ + t))
        (X₀ * pderivPhi (pderivY (f.chart b₀)) X₀ Y₀ +
          Y₀ * pderivPhi (pderivPhi (f.chart b₀)) X₀ Y₀) 0 :=
      ((hd_fX.const_mul X₀).fun_add (hd_Yt.fun_mul hd_fY)).congr_deriv
        (by simp [hfY0])
    have hd_num : HasDerivAt (fun t : ℝ =>
        ((X₀ ^ 2 + (Y₀ + t) ^ 2) ^ 2 + 1) ^ 2 * pderivPhi (f.chart b₀) X₀ (Y₀ + t) +
          4 * ((X₀ ^ 2 + (Y₀ + t) ^ 2) ^ 2 + (X₀ ^ 2 + (Y₀ + t) ^ 2) + 1) * (Y₀ + t) *
            (X₀ * pderivY (f.chart b₀) X₀ (Y₀ + t) +
              (Y₀ + t) * pderivPhi (f.chart b₀) X₀ (Y₀ + t)))
        ((ρ2 ^ 2 + 1) ^ 2 * pderivPhi (pderivPhi (f.chart b₀)) X₀ Y₀ +
          4 * (ρ2 ^ 2 + ρ2 + 1) * Y₀ *
            (X₀ * pderivPhi (pderivY (f.chart b₀)) X₀ Y₀ +
              Y₀ * pderivPhi (pderivPhi (f.chart b₀)) X₀ Y₀)) 0 :=
      ((hd_p1.fun_mul hd_fY).fun_add (hd_p2.fun_mul hd_rd)).congr_deriv
        (by simp [hfX0, hfY0, ρ2])
    have hd_den : HasDerivAt (fun t : ℝ => 8 * ((X₀ ^ 2 + (Y₀ + t) ^ 2) + 1) ^ 2)
        (32 * Y₀ * (ρ2 + 1)) 0 :=
      (((hd_rt.add_const 1).pow 2).const_mul 8).congr_deriv (by dsimp [ρ2]; ring)
    exact (hd_num.div hd_den (by simpa [ρ2] using h1p2)).congr_deriv (by
      have hnum0 : (((X₀ ^ 2 + (Y₀ + (0 : ℝ)) ^ 2) ^ 2 + 1) ^ 2 *
          pderivPhi (f.chart b₀) X₀ (Y₀ + 0) +
        4 * ((X₀ ^ 2 + (Y₀ + 0) ^ 2) ^ 2 + (X₀ ^ 2 + (Y₀ + 0) ^ 2) + 1) * (Y₀ + 0) *
          (X₀ * pderivY (f.chart b₀) X₀ (Y₀ + 0) +
            (Y₀ + 0) * pderivPhi (f.chart b₀) X₀ (Y₀ + 0))) = 0 := by
        simp [hfX0, hfY0]
      rw [hnum0]
      simp only [zero_mul, sub_zero, add_zero]
      dsimp only [ρ2] at h1p2 ⊢
      field_simp [h1p2])
  rw [hp22, hp33, ← pderivY_pderivPhi_comm hf X₀ Y₀]
  have hXX : pderivY (pderivY (f.chart b₀)) X₀ Y₀ ≤ 0 := by
    simpa using hquad 1 0
  have hYY : pderivPhi (pderivPhi (f.chart b₀)) X₀ Y₀ ≤ 0 := by
    simpa using hquad 0 1
  have hXY0 := hquad X₀ Y₀
  have hc1 : 0 ≤ (ρ2 ^ 2 + 1) ^ 2 := by positivity
  have hc2 : 0 ≤ 4 * (ρ2 ^ 2 + ρ2 + 1) := by dsimp [ρ2]; positivity
  have hden_pos : 0 < 8 * (ρ2 + 1) ^ 2 := by dsimp [ρ2]; positivity
  have hnum_le :
      (ρ2 ^ 2 + 1) ^ 2 *
          (pderivY (pderivY (f.chart b₀)) X₀ Y₀ + pderivPhi (pderivPhi (f.chart b₀)) X₀ Y₀) +
        4 * (ρ2 ^ 2 + ρ2 + 1) *
          (X₀ ^ 2 * pderivY (pderivY (f.chart b₀)) X₀ Y₀ +
            2 * X₀ * Y₀ * pderivY (pderivPhi (f.chart b₀)) X₀ Y₀ +
            Y₀ ^ 2 * pderivPhi (pderivPhi (f.chart b₀)) X₀ Y₀) ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos hc1 (add_nonpos hXX hYY))
      (mul_nonpos_of_nonneg_of_nonpos hc2 hXY0)
  have hcomb :
      2 * (((ρ2 ^ 2 + 1) ^ 2 * pderivY (pderivY (f.chart b₀)) X₀ Y₀ +
          4 * (ρ2 ^ 2 + ρ2 + 1) * X₀ *
            (X₀ * pderivY (pderivY (f.chart b₀)) X₀ Y₀ +
              Y₀ * pderivY (pderivPhi (f.chart b₀)) X₀ Y₀)) /
          (8 * (ρ2 + 1) ^ 2) +
        ((ρ2 ^ 2 + 1) ^ 2 * pderivPhi (pderivPhi (f.chart b₀)) X₀ Y₀ +
          4 * (ρ2 ^ 2 + ρ2 + 1) * Y₀ *
            (X₀ * pderivY (pderivPhi (f.chart b₀)) X₀ Y₀ +
              Y₀ * pderivPhi (pderivPhi (f.chart b₀)) X₀ Y₀)) /
          (8 * (ρ2 + 1) ^ 2)) =
      2 * ((ρ2 ^ 2 + 1) ^ 2 *
          (pderivY (pderivY (f.chart b₀)) X₀ Y₀ + pderivPhi (pderivPhi (f.chart b₀)) X₀ Y₀) +
        4 * (ρ2 ^ 2 + ρ2 + 1) *
          (X₀ ^ 2 * pderivY (pderivY (f.chart b₀)) X₀ Y₀ +
            2 * X₀ * Y₀ * pderivY (pderivPhi (f.chart b₀)) X₀ Y₀ +
            Y₀ ^ 2 * pderivPhi (pderivPhi (f.chart b₀)) X₀ Y₀)) /
        (8 * (ρ2 + 1) ^ 2) := by
    field_simp [ne_of_gt hden_pos]; ring
  rw [hcomb]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hden_pos)

/-- Linearity of `nhekFirstOrderGaugeStereoPert4` under negation `f ↦ -f`. -/
lemma nhekFirstOrderGaugeStereoPert4_neg (isNorth : Bool) (a₀ : ℝ) (f : SmoothS2Func)
    (z : Vec4) :
    nhekFirstOrderGaugeStereoPert4 isNorth a₀ f.neg z =
      -nhekFirstOrderGaugeStereoPert4 isNorth a₀ f z := by
  have hf : IsSmooth2D (f.chart isNorth) := f.smooth isNorth
  have hpY_neg : ∀ u v : ℝ, pderivY (f.neg.chart isNorth) u v = -pderivY (f.chart isNorth) u v :=
    fun u v => ((hasDerivAt_pderivY hf u v).fun_neg).deriv
  have hpP_neg : ∀ u v : ℝ, pderivPhi (f.neg.chart isNorth) u v = -pderivPhi (f.chart isNorth) u v :=
    fun u v => ((hasDerivAt_pderivPhi hf u v).fun_neg).deriv
  have hvec_neg : ∀ (w : Vec4) (σ : Fin 4),
      nhekFirstOrderGaugeStereoVec4 isNorth f.neg w σ =
        -nhekFirstOrderGaugeStereoVec4 isNorth f w σ := by
    intro w σ
    revert σ
    refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    · dsimp only [nhekFirstOrderGaugeStereoVec4]
      rw [hpY_neg, hpP_neg]
      simp only [SmoothS2Func.neg, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
      ring
  ext i j
  simp only [nhekFirstOrderGaugeStereoPert4, Matrix.neg_apply, Matrix.of_apply,
    lieDerivMetric4, hvec_neg, pderiv4_neg, Fin.sum_univ_four]
  ring

/-- At a global minimum `(b₁, X₁, Y₁)` of `f ∈ C^∞(S²)`, the horizon trace of
`nhekFirstOrderGaugeStereoPert4 b₁ a₀ f` is `≥ 0`. -/
private lemma nhekStereoHorizonTrace_gauge_nonneg_at_min {a₀ : ℝ} (ha₀ : a₀ ≠ 0)
    (f : SmoothS2Func) {b₁ : Bool} {X₁ Y₁ : ℝ}
    (hmin : ∀ X Y : ℝ, f.chart b₁ X₁ Y₁ ≤ f.chart b₁ X Y) :
    0 ≤ nhekStereoHorizonTrace a₀ (nhekFirstOrderGaugeStereoPert4 b₁ a₀ f) X₁ Y₁ := by
  have hmax_neg : ∀ X Y : ℝ, f.neg.chart b₁ X Y ≤ f.neg.chart b₁ X₁ Y₁ :=
    fun X Y => neg_le_neg (hmin X Y)
  have hle := nhekStereoHorizonTrace_gauge_nonpos_at_max ha₀ f.neg hmax_neg
  have htr_neg : nhekStereoHorizonTrace a₀ (nhekFirstOrderGaugeStereoPert4 b₁ a₀ f.neg) X₁ Y₁ =
      -nhekStereoHorizonTrace a₀ (nhekFirstOrderGaugeStereoPert4 b₁ a₀ f) X₁ Y₁ := by
    dsimp only [nhekStereoHorizonTrace]
    simp only [nhekFirstOrderGaugeStereoPert4_neg, Matrix.neg_apply]
    ring
  linarith

/-- **`S²` maximum-principle disjointness of the physical `n = 1` Kerr mode from the residual
radial-gauge orbit**:
For `a₀ > 0`, `c ∈ ℝ`, and any `f ∈ C^∞(S²)`, if `c • nhekKerrFirstOrderStereoPert4` has the same
horizon trace on `S²` as `nhekFirstOrderGaugeStereoPert4 · a₀ f`, then `c = 0` (and in particular
`c • nhekKerrFirstOrderStereoPert4` lies in the radial-gauge orbit `{ℒ_{X_f} g_NHEK}` iff `c = 0`). -/
theorem nhekKerrFirstOrder_disjoint_gaugeOrbit {a₀ : ℝ} (ha₀ : 0 < a₀)
    (c : ℝ) (f : SmoothS2Func)
    (htrace : ∀ (b : Bool) (X Y : ℝ),
      nhekStereoHorizonTrace a₀ (fun z => c • nhekKerrFirstOrderStereoPert4 b a₀ z) X Y =
        nhekStereoHorizonTrace a₀ (nhekFirstOrderGaugeStereoPert4 b a₀ f) X Y) :
    c = 0 := by
  have ha : a₀ ≠ 0 := ne_of_gt ha₀
  have hsmul_tr : ∀ (b : Bool) (X Y : ℝ),
      nhekStereoHorizonTrace a₀ (fun z => c • nhekKerrFirstOrderStereoPert4 b a₀ z) X Y =
        c * (2 / a₀) := by
    intro b X Y
    rw [← nhekStereoHorizonTrace_kerrFirstOrder ha b X Y]
    unfold nhekStereoHorizonTrace
    simp [Matrix.smul_apply, smul_eq_mul]; ring
  obtain ⟨b₀, X₀, Y₀, hmax⟩ := f.exists_global_max
  obtain ⟨b₁, X₁, Y₁, hmin⟩ := f.exists_global_min
  have hle0 : c * (2 / a₀) ≤ 0 := by
    rw [← hsmul_tr b₀ X₀ Y₀, htrace b₀ X₀ Y₀]
    exact nhekStereoHorizonTrace_gauge_nonpos_at_max ha f (hmax b₀)
  have hge0 : 0 ≤ c * (2 / a₀) := by
    rw [← hsmul_tr b₁ X₁ Y₁, htrace b₁ X₁ Y₁]
    exact nhekStereoHorizonTrace_gauge_nonneg_at_min ha f (hmin b₁)
  have h0 : c * (2 / a₀) = 0 := le_antisymm hle0 hge0
  have h2a : (2 : ℝ) / a₀ ≠ 0 := div_ne_zero two_ne_zero ha
  exact (mul_eq_zero.mp h0).resolve_right h2a

/-! ### 5. Two-chart `C^∞(S²)` transverse vacuum classification & nonlinear collar bridge -/

/-- Boost radial exponent excess `![1, 0, 0, 0]` of `(v, r, X, Y)` over `r^n` in Gaussian-null
transverse perturbations (`H_{00} ~ r^(n+2)`, `H_{0A} ~ r^(n+1)`, `H_{AB} ~ r^n`). -/
def nhekBoostExp : Fin 4 → ℕ :=
  ![1, 0, 0, 0]

/-- Globally smooth two-chart `C^∞(S²)` order-`n` boosted Gaussian-null transverse metric
perturbation around `nhekStereoMetric4 · a₀`, represented in North (`true`) and South (`false`)
stereographic charts `(v, r, X, Y) ∈ ℝ⁴` and compatible under `stereoTransition4`. -/
@[ext]
structure SmoothS2TransversePert4 (n : ℕ) where
  chart : Bool → Sym2Field4
  smooth : ∀ (b : Bool) (μ ν : Fin 4), ContDiff ℝ (⊤ : ℕ∞) (fun z => chart b z μ ν)
  isSymm : ∀ (b : Bool) (z : Vec4), (chart b z).IsSymm
  radial_gauge : ∀ (b : Bool) (z : Vec4) (μ : Fin 4), chart b z 1 μ = 0
  boost_homog : ∀ (b : Bool) (z : Vec4) (μ ν : Fin 4),
    chart b z μ ν =
      (z 1) ^ (n + nhekBoostExp μ + nhekBoostExp ν) *
        chart b (mkVec4 0 1 (z 2) (z 3)) μ ν
  chart_compat : ∀ z : Vec4, (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 →
    pullbackSym2_4 stereoTransition4 (chart false) z = chart true z

namespace SmoothS2TransversePert4

lemma radial_gauge_right {n : ℕ} (H : SmoothS2TransversePert4 n)
    (b : Bool) (z : Vec4) (μ : Fin 4) :
    H.chart b z μ 1 = 0 := by
  have hsym := congr_fun (congr_fun (H.isSymm b z) 1) μ
  simp only [Matrix.transpose_apply] at hsym
  rw [hsym, H.radial_gauge b z μ]

/-- Zero perturbation `0 : SmoothS2TransversePert4 n`. -/
def zero (n : ℕ) : SmoothS2TransversePert4 n where
  chart := fun _ _ => 0
  smooth := fun _ _ _ => contDiff_const
  isSymm := fun _ _ => Matrix.isSymm_zero
  radial_gauge := fun _ _ _ => rfl
  boost_homog := fun _ _ _ _ => by simp
  chart_compat := fun _ _ => by simp [pullbackSym2_4]

/-- Sum `H₁ + H₂ : SmoothS2TransversePert4 n`. -/
def add {n : ℕ} (H₁ H₂ : SmoothS2TransversePert4 n) : SmoothS2TransversePert4 n where
  chart := fun b z => H₁.chart b z + H₂.chart b z
  smooth := fun b μ ν => (H₁.smooth b μ ν).add (H₂.smooth b μ ν)
  isSymm := fun b z => (H₁.isSymm b z).add (H₂.isSymm b z)
  radial_gauge := fun b z μ => by simp [H₁.radial_gauge, H₂.radial_gauge]
  boost_homog := fun b z μ ν => by
    simp only [Matrix.add_apply]
    rw [H₁.boost_homog b z μ ν, H₂.boost_homog b z μ ν]; ring
  chart_compat := fun z hz => by
    unfold pullbackSym2_4
    rw [Matrix.mul_add, Matrix.add_mul]
    exact congr_arg₂ (· + ·) (H₁.chart_compat z hz) (H₂.chart_compat z hz)

/-- Scalar multiple `c • H : SmoothS2TransversePert4 n`. -/
def smul {n : ℕ} (c : ℝ) (H : SmoothS2TransversePert4 n) : SmoothS2TransversePert4 n where
  chart := fun b z => c • H.chart b z
  smooth := fun b μ ν => contDiff_const.mul (H.smooth b μ ν)
  isSymm := fun b z => (H.isSymm b z).smul c
  radial_gauge := fun b z μ => by simp [H.radial_gauge]
  boost_homog := fun b z μ ν => by
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [H.boost_homog b z μ ν]; ring
  chart_compat := fun z hz => by
    have hc := H.chart_compat z hz
    unfold pullbackSym2_4 at hc ⊢
    rw [Matrix.mul_smul, Matrix.smul_mul, hc]

/-- Difference `H₁ - H₂ : SmoothS2TransversePert4 n`. -/
def sub {n : ℕ} (H₁ H₂ : SmoothS2TransversePert4 n) : SmoothS2TransversePert4 n :=
  H₁.add (H₂.smul (-1))

lemma sub_chart {n : ℕ} (H₁ H₂ : SmoothS2TransversePert4 n) (b : Bool) (z : Vec4) :
    (H₁.sub H₂).chart b z = H₁.chart b z - H₂.chart b z := by
  ext i j; simp [sub, add, smul, sub_eq_add_neg]

lemma eq_of_sub_eq_zero {n : ℕ} {H₁ H₂ : SmoothS2TransversePert4 n}
    (h : H₁.sub H₂ = zero n) : H₁ = H₂ := by
  ext b z i j
  have h0 := congr_fun (congr_fun (congr_fun (congr_fun (congr_arg chart h) b) z) i) j
  rw [sub_chart] at h0
  simp only [Matrix.sub_apply, zero, Matrix.zero_apply] at h0
  exact sub_eq_zero.mp h0

end SmoothS2TransversePert4

/-- Partial derivatives of a homogeneous radial-power function
`F(v, r, X, Y) = r^k * F(0, 1, X, Y)` (`k : ℕ`). -/
private lemma pderiv4_rPow_slice {F : Vec4 → ℝ} (k : ℕ) (hF : Differentiable ℝ F)
    (hhom : ∀ w : Vec4, F w = (w 1) ^ k * F (mkVec4 0 1 (w 2) (w 3))) (z : Vec4) :
    let z₁ := mkVec4 0 1 (z 2) (z 3)
    pderiv4 0 F z = 0 ∧
    pderiv4 1 F z₁ = (k : ℝ) * F z₁ ∧
    z 1 * pderiv4 1 F z = (z 1) ^ k * pderiv4 1 F z₁ ∧
    (1 ≤ k → pderiv4 1 F z = (z 1) ^ (k - 1) * pderiv4 1 F z₁) ∧
    pderiv4 2 F z = (z 1) ^ k * pderiv4 2 F z₁ ∧
    pderiv4 3 F z = (z 1) ^ k * pderiv4 3 F z₁ := by
  dsimp only
  set z₁ := mkVec4 0 1 (z 2) (z 3)
  have hp0 : pderiv4 0 F z = 0 :=
    pderiv4_eq_zero_of_indep (hF z) fun t => by
      rw [hhom (z + t • basisVec4 0), hhom z]; simp [basisVec4_apply]
  have hp1_all : ∀ u : Vec4,
      pderiv4 1 F u = (k : ℝ) * (u 1) ^ (k - 1) * F (mkVec4 0 1 (u 2) (u 3)) := by
    intro u
    refine pderiv4_eq_of_hasDerivAt (hF u) ?_
    have hsh : (fun t : ℝ => F (u + t • basisVec4 1)) =
        fun t : ℝ => (u 1 + t) ^ k * F (mkVec4 0 1 (u 2) (u 3)) := by
      ext t; rw [hhom (u + t • basisVec4 1)]; simp [basisVec4_apply]
    rw [hsh]
    exact ((((hasDerivAt_id (0 : ℝ)).const_add (u 1)).pow k).mul_const _).congr_deriv (by simp)
  have hp1_z1 : pderiv4 1 F z₁ = (k : ℝ) * F z₁ := by
    have h := hp1_all z₁
    have hz1_eq : mkVec4 0 1 (z₁ 2) (z₁ 3) = z₁ := by
      ext i; fin_cases i <;> simp [z₁, mkVec4]
    rw [hz1_eq] at h
    simpa [z₁] using h
  have hp1_mul : z 1 * pderiv4 1 F z = (z 1) ^ k * pderiv4 1 F z₁ := by
    rw [hp1_all z, hp1_z1]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    · have hrk : z 1 * (z 1) ^ (k - 1) = (z 1) ^ k := mul_pow_sub_one (Nat.ne_zero_of_lt hk_pos) (z 1)
      calc z 1 * ((k : ℝ) * (z 1) ^ (k - 1) * F z₁)
          = (k : ℝ) * (z 1 * (z 1) ^ (k - 1)) * F z₁ := by ring
        _ = (z 1) ^ k * ((k : ℝ) * F z₁) := by rw [hrk]; ring
  have hp1_pos : 1 ≤ k → pderiv4 1 F z = (z 1) ^ (k - 1) * pderiv4 1 F z₁ := by
    intro _
    rw [hp1_all z, hp1_z1]; ring
  have hp_ang : ∀ a : Fin 4, (a = 2 ∨ a = 3) →
      pderiv4 a F z = (z 1) ^ k * pderiv4 a F z₁ := by
    intro a ha
    have hline_z1 : HasDerivAt (fun t : ℝ => F (z₁ + t • basisVec4 a)) (pderiv4 a F z₁) 0 := by
      have hl : HasDerivAt (fun t : ℝ => z₁ + t • basisVec4 a) (basisVec4 a) 0 :=
        hasDerivAt_shift_basisVec4 z₁ a 0
      have h0 : z₁ + (0 : ℝ) • basisVec4 a = z₁ := by simp
      have hfd : HasFDerivAt F (fderiv ℝ F z₁) ((fun t : ℝ => z₁ + t • basisVec4 a) 0) := by
        dsimp; rw [h0]; exact (hF z₁).hasFDerivAt
      have hc := hfd.comp_hasDerivAt 0 hl
      exact hc
    refine pderiv4_eq_of_hasDerivAt (hF z) ?_
    have hsh : (fun t : ℝ => F (z + t • basisVec4 a)) =
        fun t : ℝ => (z 1) ^ k * F (z₁ + t • basisVec4 a) := by
      ext t
      rw [hhom (z + t • basisVec4 a), hhom (z₁ + t • basisVec4 a)]
      have hmk : mkVec4 0 1 ((z + t • basisVec4 a) 2) ((z + t • basisVec4 a) 3) =
          mkVec4 0 1 ((z₁ + t • basisVec4 a) 2) ((z₁ + t • basisVec4 a) 3) := by
        ext i; fin_cases i <;> simp [z₁, basisVec4_apply]
      rw [hmk]
      rcases ha with rfl | rfl <;> simp [z₁, basisVec4_apply]
    rw [hsh]
    exact hline_z1.const_mul ((z 1) ^ k)
  exact ⟨hp0, hp1_z1, hp1_mul, hp1_pos, hp_ang 2 (Or.inl rfl), hp_ang 3 (Or.inr rfl)⟩

/-- Packaged `SmoothS2TransversePert4 n` for the order-`n` spin-2 eigenmode `(c₁, c₂)`. -/
def nhekSpin2EigenS2Pert4 (a₀ : ℝ) (n : ℕ) (c₁ c₂ : ℝ) : SmoothS2TransversePert4 n where
  chart := fun b => nhekSpin2EigenStereoPert4 b a₀ n c₁ c₂
  smooth := fun b μ ν => contDiff_nhekSpin2EigenStereoPert4 b a₀ n c₁ c₂ μ ν
  isSymm := fun b z => isSymm_stereoSym2OfPolarData4 b (nhekSpin2EigenPolarData4 a₀ n c₁ c₂) z
  radial_gauge := fun b z μ => by
    fin_cases μ <;>
      simp [nhekSpin2EigenStereoPert4, stereoSym2OfPolarData4, nhekSpin2EigenPolarData4]
  boost_homog := fun b z μ ν => by
    fin_cases μ <;> fin_cases ν <;>
      simp only [nhekSpin2EigenStereoPert4, stereoSym2OfPolarData4, nhekSpin2EigenPolarData4,
        nhekBoostExp, mkVec4_one, mkVec4_two, mkVec4_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        one_pow, one_mul, mul_zero, zero_div, add_zero] <;>
      (try split_ifs) <;> ring
  chart_compat := fun _ hz => nhekSpin2EigenStereoPert4_chart_compat a₀ n c₁ c₂ hz

/-- Packaged `SmoothS2TransversePert4 1` for the `n = 1` boosted extremal Kerr mode (`τ₁ = 2 / a₀`). -/
def nhekKerrFirstOrderS2Pert4 (a₀ : ℝ) : SmoothS2TransversePert4 1 where
  chart := fun b => nhekKerrFirstOrderStereoPert4 b a₀
  smooth := fun b μ ν => contDiff_nhekKerrFirstOrderStereoPert4 b a₀ μ ν
  isSymm := fun b z => isSymm_stereoSym2OfPolarData4 b (nhekKerrFirstOrderPolarData4 a₀) z
  radial_gauge := fun b z μ => by
    fin_cases μ <;>
      simp [nhekKerrFirstOrderStereoPert4, stereoSym2OfPolarData4, nhekKerrFirstOrderPolarData4]
  boost_homog := fun b z μ ν => by
    fin_cases μ <;> fin_cases ν <;>
      simp only [nhekKerrFirstOrderStereoPert4, stereoSym2OfPolarData4, nhekKerrFirstOrderPolarData4,
        nhekBoostExp, mkVec4_one, mkVec4_two, mkVec4_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        one_pow, one_mul, mul_zero, zero_div, add_zero] <;>
      (try split_ifs) <;> ring
  chart_compat := fun _ hz => pullback_stereoTransition4_eq (nhekKerrFirstOrderPolarData4 a₀) hz

lemma nhekFirstOrderGaugeStereoPert4_boost_homog (isNorth : Bool) (a₀ : ℝ) (f : SmoothS2Func)
    (z : Vec4) (μ ν : Fin 4) :
    nhekFirstOrderGaugeStereoPert4 isNorth a₀ f z μ ν =
      (z 1) ^ (1 + nhekBoostExp μ + nhekBoostExp ν) *
        nhekFirstOrderGaugeStereoPert4 isNorth a₀ f (mkVec4 0 1 (z 2) (z 3)) μ ν := by
  set z₁ := mkVec4 0 1 (z 2) (z 3)
  by_cases hμ1 : μ = 1
  · subst hμ1
    rw [nhekFirstOrderGaugeStereoPert4_radial_gauge,
        nhekFirstOrderGaugeStereoPert4_radial_gauge, mul_zero]
  by_cases hν1 : ν = 1
  · subst hν1
    have hr_g : ∀ w : Vec4, nhekFirstOrderGaugeStereoPert4 isNorth a₀ f w μ 1 = 0 := fun w => by
      have hs := congr_fun (congr_fun (isSymm_nhekFirstOrderGaugeStereoPert4 isNorth a₀ f w) 1) μ
      simp only [Matrix.transpose_apply] at hs
      rw [hs, nhekFirstOrderGaugeStereoPert4_radial_gauge]
    rw [hr_g z, hr_g z₁, mul_zero]
  let Xf := nhekFirstOrderGaugeStereoVec4 isNorth f
  let G := nhekStereoMetric4 isNorth a₀
  have hXf_diff : ∀ σ : Fin 4, Differentiable ℝ (fun w => Xf w σ) := fun σ =>
    ((contDiff_coord4 (n := 1) σ).comp
      ((contDiff_nhekFirstOrderGaugeStereoVec4 isNorth f).of_le (by simp))).differentiable
      one_ne_zero
  have hG_diff : ∀ a b : Fin 4, Differentiable ℝ (fun w => G w a b) := fun a b =>
    ((contDiff_nhekStereoMetric4 isNorth a₀ a b).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable one_ne_zero
  have hX0_hom : ∀ w : Vec4, Xf w 0 = (w 1) ^ 0 * Xf (mkVec4 0 1 (w 2) (w 3)) 0 := fun w => by
    simp [Xf, nhekFirstOrderGaugeStereoVec4]
  have hX1_hom : ∀ w : Vec4, Xf w 1 = (w 1) ^ 2 * Xf (mkVec4 0 1 (w 2) (w 3)) 1 := fun w => by
    simp [Xf, nhekFirstOrderGaugeStereoVec4]; ring
  have hX2_hom : ∀ w : Vec4, Xf w 2 = (w 1) ^ 1 * Xf (mkVec4 0 1 (w 2) (w 3)) 2 := fun w => by
    simp [Xf, nhekFirstOrderGaugeStereoVec4]; ring
  have hX3_hom : ∀ w : Vec4, Xf w 3 = (w 1) ^ 1 * Xf (mkVec4 0 1 (w 2) (w 3)) 3 := fun w => by
    simp [Xf, nhekFirstOrderGaugeStereoVec4]; ring
  let gExp : Fin 4 → Fin 4 → ℕ := fun a b =>
    if a = 1 ∨ b = 1 then 0 else nhekBoostExp a + nhekBoostExp b
  have hG_hom : ∀ a b : Fin 4, ∀ w : Vec4,
      G w a b = (w 1) ^ (gExp a b) * G (mkVec4 0 1 (w 2) (w 3)) a b := by
    intro a b w
    fin_cases a <;> fin_cases b <;>
      simp only [G, gExp, nhekStereoMetric4, stereoSym2OfPolarData4, nhekPolarData4,
        nhekBoostExp, mkVec4_one, mkVec4_two, mkVec4_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, or_self, or_true,
        true_or, ↓reduceIte, pow_zero, pow_one, one_pow, one_mul, mul_zero, zero_div, add_zero] <;>
      ring
  have hG1_zero : ∀ w : Vec4, G w 1 1 = 0 ∧ G w 1 2 = 0 ∧ G w 2 1 = 0 ∧ G w 1 3 = 0 ∧ G w 3 1 = 0 :=
    fun w => by
      obtain ⟨_, _, h11, h12, h21, h13, h31, _⟩ := nhekStereoMetric4_entries isNorth a₀ w
      exact ⟨h11, h12, h21, h13, h31⟩
  have hpX0_0 : ∀ u : Vec4, pderiv4 0 (fun w => Xf w 0) u = 0 :=
    fun u => (pderiv4_rPow_slice 0 (hXf_diff 0) hX0_hom u).1
  have hpX1_0 : ∀ u : Vec4, pderiv4 0 (fun w => Xf w 1) u = 0 :=
    fun u => (pderiv4_rPow_slice 2 (hXf_diff 1) hX1_hom u).1
  have hpX2_0 : ∀ u : Vec4, pderiv4 0 (fun w => Xf w 2) u = 0 :=
    fun u => (pderiv4_rPow_slice 1 (hXf_diff 2) hX2_hom u).1
  have hpX3_0 : ∀ u : Vec4, pderiv4 0 (fun w => Xf w 3) u = 0 :=
    fun u => (pderiv4_rPow_slice 1 (hXf_diff 3) hX3_hom u).1
  have hpG_0 : ∀ a b : Fin 4, ∀ u : Vec4, pderiv4 0 (fun w => G w a b) u = 0 :=
    fun a b u => (pderiv4_rPow_slice (gExp a b) (hG_diff a b) (hG_hom a b) u).1
  have hpX0 := pderiv4_rPow_slice 0 (hXf_diff 0) hX0_hom z
  have hpX1 := pderiv4_rPow_slice 2 (hXf_diff 1) hX1_hom z
  have hpX2 := pderiv4_rPow_slice 1 (hXf_diff 2) hX2_hom z
  have hpX3 := pderiv4_rPow_slice 1 (hXf_diff 3) hX3_hom z
  have hpG := fun a b => pderiv4_rPow_slice (gExp a b) (hG_diff a b) (hG_hom a b) z
  have hpG_1_zero : ∀ a b : Fin 4, gExp a b = 0 → ∀ u : Vec4, pderiv4 1 (fun w => G w a b) u = 0 :=
    fun a b h0 u => pderiv4_eq_zero_of_indep (hG_diff a b u) fun t => by
      rw [hG_hom a b (u + t • basisVec4 1), hG_hom a b u, h0]
      simp [basisVec4_apply]
  change lieDerivMetric4 Xf G z μ ν = (z 1) ^ (1 + nhekBoostExp μ + nhekBoostExp ν) *
    lieDerivMetric4 Xf G z₁ μ ν
  unfold lieDerivMetric4
  fin_cases μ <;> fin_cases ν
  · -- (0, 0)
    simp only [Fin.zero_eta, Fin.isValue, Fin.sum_univ_four,
      hpX0_0, hpX1_0, hpX2_0, hpX3_0, hpG_0,
      (hpG 0 0).2.2.2.1 (by decide), (hpG 0 0).2.2.2.2.1, (hpG 0 0).2.2.2.2.2,
      hX1_hom z, hX2_hom z, hX3_hom z, mul_zero, add_zero, zero_add]
    dsimp only [z₁, gExp, nhekBoostExp]
    simp only [Fin.isValue, Fin.reduceEq, or_self, ↓reduceIte,
      Matrix.cons_val_zero]
    ring
  · exact absurd rfl hν1
  · -- (0, 2)
    simp only [Fin.zero_eta, Fin.reduceFinMk, Fin.isValue, Fin.sum_univ_four,
      hpX0_0, hpX1_0, hpX2_0, hpX3_0, hpG_0,
      hpX0.2.2.2.2.1, hpX1.2.2.2.2.1, hpX2.2.2.2.2.1, hpX3.2.2.2.2.1,
      (hpG 0 2).2.2.2.1 (by decide), (hpG 0 2).2.2.2.2.1, (hpG 0 2).2.2.2.2.2,
      hX1_hom z, hX2_hom z, hX3_hom z,
      hG_hom 0 0 z, hG_hom 0 1 z, hG_hom 0 2 z, hG_hom 0 3 z,
      (hG1_zero z).2.1, (hG1_zero z₁).2.1]
    dsimp only [z₁, gExp, nhekBoostExp]
    simp only [Fin.isValue, Fin.reduceEq, or_self, or_true, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  · -- (0, 3)
    simp only [Fin.zero_eta, Fin.reduceFinMk, Fin.isValue, Fin.sum_univ_four,
      hpX0_0, hpX1_0, hpX2_0, hpX3_0, hpG_0,
      hpX0.2.2.2.2.2, hpX1.2.2.2.2.2, hpX2.2.2.2.2.2, hpX3.2.2.2.2.2,
      (hpG 0 3).2.2.2.1 (by decide), (hpG 0 3).2.2.2.2.1, (hpG 0 3).2.2.2.2.2,
      hX1_hom z, hX2_hom z, hX3_hom z,
      hG_hom 0 0 z, hG_hom 0 1 z, hG_hom 0 2 z, hG_hom 0 3 z,
      (hG1_zero z).2.2.2.1, (hG1_zero z₁).2.2.2.1]
    dsimp only [z₁, gExp, nhekBoostExp]
    simp only [Fin.isValue, Fin.reduceEq, or_self, or_true, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  · exact absurd rfl hμ1
  · exact absurd rfl hμ1
  · exact absurd rfl hμ1
  · exact absurd rfl hμ1
  · -- (2, 0)
    simp only [Fin.zero_eta, Fin.reduceFinMk, Fin.isValue, Fin.sum_univ_four,
      hpX0_0, hpX1_0, hpX2_0, hpX3_0, hpG_0,
      hpX0.2.2.2.2.1, hpX1.2.2.2.2.1, hpX2.2.2.2.2.1, hpX3.2.2.2.2.1,
      (hpG 2 0).2.2.2.1 (by decide), (hpG 2 0).2.2.2.2.1, (hpG 2 0).2.2.2.2.2,
      hX1_hom z, hX2_hom z, hX3_hom z,
      hG_hom 0 0 z, hG_hom 1 0 z, hG_hom 2 0 z, hG_hom 3 0 z,
      (hG1_zero z).2.2.1, (hG1_zero z₁).2.2.1]
    dsimp only [z₁, gExp, nhekBoostExp]
    simp only [Fin.isValue, Fin.reduceEq, or_self, true_or, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  · exact absurd rfl hν1
  · -- (2, 2)
    simp only [Fin.reduceFinMk, Fin.isValue, Fin.sum_univ_four,
      hpG_0, hpG_1_zero 2 2 (by decide),
      (hpG 2 2).2.2.2.2.1, (hpG 2 2).2.2.2.2.2,
      hpX0.2.2.2.2.1, hpX2.2.2.2.2.1, hpX3.2.2.2.2.1,
      hX2_hom z, hX3_hom z,
      hG_hom 0 2 z, hG_hom 2 0 z, hG_hom 2 2 z, hG_hom 2 3 z, hG_hom 3 2 z,
      (hG1_zero z).2.1, (hG1_zero z).2.2.1, (hG1_zero z₁).2.1, (hG1_zero z₁).2.2.1]
    dsimp only [z₁, gExp, nhekBoostExp]
    simp only [Fin.isValue, Fin.reduceEq, or_self, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  · -- (2, 3)
    simp only [Fin.reduceFinMk, Fin.isValue, Fin.sum_univ_four,
      hpG_0, hpG_1_zero 2 3 (by decide),
      (hpG 2 3).2.2.2.2.1, (hpG 2 3).2.2.2.2.2,
      hpX0.2.2.2.2.1, hpX2.2.2.2.2.1, hpX3.2.2.2.2.1,
      hpX0.2.2.2.2.2, hpX2.2.2.2.2.2, hpX3.2.2.2.2.2,
      hX2_hom z, hX3_hom z,
      hG_hom 0 3 z, hG_hom 2 0 z, hG_hom 2 2 z, hG_hom 2 3 z, hG_hom 3 3 z,
      (hG1_zero z).2.2.1, (hG1_zero z).2.2.2.1, (hG1_zero z₁).2.2.1, (hG1_zero z₁).2.2.2.1]
    dsimp only [z₁, gExp, nhekBoostExp]
    simp only [Fin.isValue, Fin.reduceEq, or_self, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  · -- (3, 0)
    simp only [Fin.zero_eta, Fin.reduceFinMk, Fin.isValue, Fin.sum_univ_four,
      hpX0_0, hpX1_0, hpX2_0, hpX3_0, hpG_0,
      hpX0.2.2.2.2.2, hpX1.2.2.2.2.2, hpX2.2.2.2.2.2, hpX3.2.2.2.2.2,
      (hpG 3 0).2.2.2.1 (by decide), (hpG 3 0).2.2.2.2.1, (hpG 3 0).2.2.2.2.2,
      hX1_hom z, hX2_hom z, hX3_hom z,
      hG_hom 0 0 z, hG_hom 1 0 z, hG_hom 2 0 z, hG_hom 3 0 z,
      (hG1_zero z).2.2.2.2, (hG1_zero z₁).2.2.2.2]
    dsimp only [z₁, gExp, nhekBoostExp]
    simp only [Fin.isValue, Fin.reduceEq, or_self, true_or, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  · exact absurd rfl hν1
  · -- (3, 2)
    simp only [Fin.reduceFinMk, Fin.isValue, Fin.sum_univ_four,
      hpG_0, hpG_1_zero 3 2 (by decide),
      (hpG 3 2).2.2.2.2.1, (hpG 3 2).2.2.2.2.2,
      hpX0.2.2.2.2.1, hpX2.2.2.2.2.1, hpX3.2.2.2.2.1,
      hpX0.2.2.2.2.2, hpX2.2.2.2.2.2, hpX3.2.2.2.2.2,
      hX2_hom z, hX3_hom z,
      hG_hom 0 2 z, hG_hom 3 0 z, hG_hom 2 2 z, hG_hom 3 2 z, hG_hom 3 3 z,
      (hG1_zero z).2.1, (hG1_zero z).2.2.2.2, (hG1_zero z₁).2.1, (hG1_zero z₁).2.2.2.2]
    dsimp only [z₁, gExp, nhekBoostExp]
    simp only [Fin.isValue, Fin.reduceEq, or_self, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  · -- (3, 3)
    simp only [Fin.reduceFinMk, Fin.isValue, Fin.sum_univ_four,
      hpG_0, hpG_1_zero 3 3 (by decide),
      (hpG 3 3).2.2.2.2.1, (hpG 3 3).2.2.2.2.2,
      hpX0.2.2.2.2.2, hpX2.2.2.2.2.2, hpX3.2.2.2.2.2,
      hX2_hom z, hX3_hom z,
      hG_hom 0 3 z, hG_hom 3 0 z, hG_hom 2 3 z, hG_hom 3 2 z, hG_hom 3 3 z,
      (hG1_zero z).2.2.2.1, (hG1_zero z).2.2.2.2, (hG1_zero z₁).2.2.2.1, (hG1_zero z₁).2.2.2.2]
    dsimp only [z₁, gExp, nhekBoostExp]
    simp only [Fin.isValue, Fin.reduceEq, or_self, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring

/-- Packaged `SmoothS2TransversePert4 1` for the residual radial-gauge orbit `ℒ_{X_f} g_NHEK`. -/
def nhekFirstOrderGaugeS2Pert4 (a₀ : ℝ) (f : SmoothS2Func) : SmoothS2TransversePert4 1 where
  chart := fun b => nhekFirstOrderGaugeStereoPert4 b a₀ f
  smooth := fun b μ ν => contDiff_nhekFirstOrderGaugeStereoPert4 b a₀ f μ ν
  isSymm := fun b z => isSymm_nhekFirstOrderGaugeStereoPert4 b a₀ f z
  radial_gauge := fun b z μ => nhekFirstOrderGaugeStereoPert4_radial_gauge b a₀ f z μ
  boost_homog := fun b z μ ν => nhekFirstOrderGaugeStereoPert4_boost_homog b a₀ f z μ ν
  chart_compat := fun _ hz => nhekFirstOrderGaugeStereoPert4_chart_compat a₀ f hz

/-- Smoothness of `cylToStereo4 isNorth` on `nhekDomain4 = {|x 2| < 1}`. -/
lemma contDiffOn_cylToStereo4 (isNorth : Bool) :
    ContDiffOn ℝ (⊤ : ℕ∞) (cylToStereo4 isNorth) nhekDomain4 := by
  intro x hx
  have hlt := abs_lt.mp (show |x 2| < 1 from hx)
  set ε := poleSign isNorth
  have h1my : 0 < 1 - ε * x 2 := by dsimp [ε, poleSign]; cases isNorth <;> simp <;> linarith
  have h1py : 0 < 1 + ε * x 2 := by dsimp [ε, poleSign]; cases isNorth <;> simp <;> linarith
  have hq_ne : (1 - ε * x 2) / (1 + ε * x 2) ≠ 0 := ne_of_gt (div_pos h1my h1py)
  have hquot : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : Vec4 => (1 - ε * w 2) / (1 + ε * w 2)) x :=
    (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_coord4 2 x))).div
      (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_coord4 2 x))) (ne_of_gt h1py)
  have hρ : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : Vec4 => Real.sqrt ((1 - ε * w 2) / (1 + ε * w 2))) x :=
    hquot.sqrt hq_ne
  have hcos : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Vec4 => Real.cos (w 3)) x :=
    Real.contDiff_cos.contDiffAt.comp x (contDiffAt_coord4 3 x)
  have hsin : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Vec4 => Real.sin (w 3)) x :=
    Real.contDiff_sin.contDiffAt.comp x (contDiffAt_coord4 3 x)
  have heq : cylToStereo4 isNorth = fun w : Vec4 =>
      (w 0) • basisVec4 0 + (w 1) • basisVec4 1 +
      (Real.sqrt ((1 - ε * w 2) / (1 + ε * w 2)) * Real.cos (w 3)) • basisVec4 2 +
      (Real.sqrt ((1 - ε * w 2) / (1 + ε * w 2)) * Real.sin (w 3)) • basisVec4 3 := by
    ext w i; fin_cases i <;> simp [cylToStereo4, ε, basisVec4_apply]
  rw [heq]
  exact (((((contDiffAt_coord4 0 x).smul contDiffAt_const).add
    ((contDiffAt_coord4 1 x).smul contDiffAt_const)).add
    ((hρ.mul hcos).smul contDiffAt_const)).add
    ((hρ.mul hsin).smul contDiffAt_const)).contDiffWithinAt

lemma stereoTransition4_cylToStereo4_true {x : Vec4} (hx : |x 2| < 1) :
    stereoTransition4 (cylToStereo4 true x) = cylToStereo4 false x := by
  have hlt := abs_lt.mp hx
  have h1m : 0 < 1 - x 2 := by linarith
  have h1p : 0 < 1 + x 2 := by linarith
  set q := (1 - x 2) / (1 + x 2)
  have hq_pos : 0 < q := div_pos h1m h1p
  set ρ := Real.sqrt q
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hq_pos
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
  have hρ2 : (ρ * Real.cos (x 3)) ^ 2 + (ρ * Real.sin (x 3)) ^ 2 = ρ ^ 2 := by
    calc (ρ * Real.cos (x 3)) ^ 2 + (ρ * Real.sin (x 3)) ^ 2
        = ρ ^ 2 * ((Real.cos (x 3)) ^ 2 + (Real.sin (x 3)) ^ 2) := by ring
      _ = ρ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hρ_inv : 1 / ρ = Real.sqrt ((1 + x 2) / (1 - x 2)) := by
    have h1 : (1 + x 2) / (1 - x 2) = q⁻¹ := by dsimp [q]; rw [inv_div]
    rw [h1, Real.sqrt_inv, one_div]
  ext i
  fin_cases i
  · simp [stereoTransition4, cylToStereo4]
  · simp [stereoTransition4, cylToStereo4]
  · have hm1 : 1 - (-1 : ℝ) * x 2 = 1 + x 2 := by ring
    have hp1 : 1 + (-1 : ℝ) * x 2 = 1 - x 2 := by ring
    simp only [stereoTransition4, cylToStereo4, poleSign, Bool.false_eq_true, ↓reduceIte,
      one_mul, hm1, hp1, mkVec4_two, mkVec4_three]
    change ρ * Real.cos (x 3) / ((ρ * Real.cos (x 3)) ^ 2 + (ρ * Real.sin (x 3)) ^ 2) =
      Real.sqrt ((1 + x 2) / (1 - x 2)) * Real.cos (x 3)
    rw [hρ2, ← hρ_inv]
    field_simp [hρ_ne]
  · have hm1 : 1 - (-1 : ℝ) * x 2 = 1 + x 2 := by ring
    have hp1 : 1 + (-1 : ℝ) * x 2 = 1 - x 2 := by ring
    simp only [stereoTransition4, cylToStereo4, poleSign, Bool.false_eq_true, ↓reduceIte,
      one_mul, hm1, hp1, mkVec4_two, mkVec4_three]
    change ρ * Real.sin (x 3) / ((ρ * Real.cos (x 3)) ^ 2 + (ρ * Real.sin (x 3)) ^ 2) =
      Real.sqrt ((1 + x 2) / (1 - x 2)) * Real.sin (x 3)
    rw [hρ2, ← hρ_inv]
    field_simp [hρ_ne]

namespace SmoothS2TransversePert4

/-- Cylindrical `(v, r, y, φ)` pullback of `H : SmoothS2TransversePert4 n` via the North chart. -/
def cyl {n : ℕ} (H : SmoothS2TransversePert4 n) : Sym2Field4 :=
  pullbackSym2_4 (cylToStereo4 true) (H.chart true)

/-- On `nhekDomain4 = {|x 2| < 1}`, the North and South cylindrical pullbacks agree identically. -/
lemma cyl_eq_pullback_chart {n : ℕ} (H : SmoothS2TransversePert4 n) (b : Bool)
    {x : Vec4} (hx : x ∈ nhekDomain4) :
    H.cyl x = pullbackSym2_4 (cylToStereo4 b) (H.chart b) x := by
  cases b
  · have hlt : |x 2| < 1 := hx
    have h1m : 0 < 1 - x 2 := by linarith [(abs_lt.mp hlt).2]
    have h1p : 0 < 1 + x 2 := by linarith [(abs_lt.mp hlt).1]
    let z := cylToStereo4 true x
    have hz_ne : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 := by
      have hq : 0 < (1 - x 2) / (1 + x 2) := div_pos h1m h1p
      have hρ2 : (z 2) ^ 2 + (z 3) ^ 2 = (1 - x 2) / (1 + x 2) := by
        dsimp [z, cylToStereo4, poleSign]
        calc (Real.sqrt ((1 - 1 * x 2) / (1 + 1 * x 2)) * Real.cos (x 3)) ^ 2 +
              (Real.sqrt ((1 - 1 * x 2) / (1 + 1 * x 2)) * Real.sin (x 3)) ^ 2
            = (Real.sqrt ((1 - x 2) / (1 + x 2))) ^ 2 *
                ((Real.cos (x 3)) ^ 2 + (Real.sin (x 3)) ^ 2) := by simp only [one_mul]; ring
          _ = (1 - x 2) / (1 + x 2) := by
              rw [Real.cos_sq_add_sin_sq, mul_one, Real.sq_sqrt (le_of_lt hq)]
      rw [hρ2]; exact ne_of_gt hq
    let U_ne : Set Vec4 := {w : Vec4 | (w 2) ^ 2 + (w 3) ^ 2 ≠ 0}
    have hU_open : IsOpen U_ne := isOpen_ne_fun
      (((coordCLM4 2).continuous.pow 2).add ((coordCLM4 3).continuous.pow 2)) continuous_const
    have hΦ_diff : DifferentiableAt ℝ (cylToStereo4 true) x :=
      ((contDiffOn_cylToStereo4 true).contDiffAt
        (isOpen_nhekDomain4.mem_nhds hx)).differentiableAt (by simp)
    have hΘ_diff : ∀ α : Fin 4, DifferentiableAt ℝ (fun w => stereoTransition4 w α) z := fun α =>
      (((contDiff_coord4 α).comp_contDiffOn contDiffOn_stereoTransition4).contDiffAt
        (hU_open.mem_nhds hz_ne)).differentiableAt (by simp)
    have hJ_comp : jacobianMat4 (cylToStereo4 false) x =
        jacobianMat4 stereoTransition4 z * jacobianMat4 (cylToStereo4 true) x := by
      ext α a
      have hev : (fun u => cylToStereo4 false u α) =ᶠ[nhds x]
          fun u => stereoTransition4 (cylToStereo4 true u) α := by
        filter_upwards [isOpen_nhekDomain4.mem_nhds hx] with u hu using
          congr_arg (fun v : Vec4 => v α) (stereoTransition4_cylToStereo4_true hu).symm
      change pderiv4 a (fun u => cylToStereo4 false u α) x = _
      rw [pderiv4_eq_of_eventuallyEq hev a, pderiv4_comp_vec4 (hΘ_diff α) hΦ_diff a,
          Matrix.mul_apply]
      rfl
    unfold cyl pullbackSym2_4
    have hcompat := H.chart_compat z hz_ne
    unfold pullbackSym2_4 at hcompat
    dsimp only [z] at hcompat hJ_comp
    rw [← hcompat, stereoTransition4_cylToStereo4_true hlt, hJ_comp, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  · rfl

/-- Extracted cylindrical profile functions `(fn, hyn, hpn, tau, q11, q12)` on `ℝ × ℝ`. -/
def fn {n : ℕ} (H : SmoothS2TransversePert4 n) (y φ : ℝ) : ℝ :=
  H.cyl (mkVec4 0 1 y φ) 0 0

def hyn {n : ℕ} (H : SmoothS2TransversePert4 n) (y φ : ℝ) : ℝ :=
  H.cyl (mkVec4 0 1 y φ) 0 2

def hpn {n : ℕ} (H : SmoothS2TransversePert4 n) (y φ : ℝ) : ℝ :=
  H.cyl (mkVec4 0 1 y φ) 0 3

def tau {n : ℕ} (H : SmoothS2TransversePert4 n) (a₀ y φ : ℝ) : ℝ :=
  H.cyl (mkVec4 0 1 y φ) 2 2 / extKerrGyy a₀ y +
    H.cyl (mkVec4 0 1 y φ) 3 3 / extKerrGpp a₀ y

def q11 {n : ℕ} (H : SmoothS2TransversePert4 n) (a₀ y φ : ℝ) : ℝ :=
  (H.cyl (mkVec4 0 1 y φ) 2 2 / extKerrGyy a₀ y -
    H.cyl (mkVec4 0 1 y φ) 3 3 / extKerrGpp a₀ y) / 2

def q12 {n : ℕ} (H : SmoothS2TransversePert4 n) (a₀ y φ : ℝ) : ℝ :=
  H.cyl (mkVec4 0 1 y φ) 2 3 / (2 * a₀ ^ 2)

lemma cyl_periodic {n : ℕ} (H : SmoothS2TransversePert4 n) (x : Vec4) :
    H.cyl (mkVec4 (x 0) (x 1) (x 2) (x 3 + 2 * Real.pi)) = H.cyl x := by
  have hΦ : ∀ w : Vec4,
      cylToStereo4 true (mkVec4 (w 0) (w 1) (w 2) (w 3 + 2 * Real.pi)) = cylToStereo4 true w := by
    intro w
    ext i; fin_cases i <;> simp [cylToStereo4, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hJ : jacobianMat4 (cylToStereo4 true) (mkVec4 (x 0) (x 1) (x 2) (x 3 + 2 * Real.pi)) =
      jacobianMat4 (cylToStereo4 true) x := by
    ext α a
    let sh : Vec4 → Vec4 := fun w => w + (2 * Real.pi) • basisVec4 3
    have hsh_eq : mkVec4 (x 0) (x 1) (x 2) (x 3 + 2 * Real.pi) = sh x := by
      ext i; fin_cases i <;> simp [sh, basisVec4_apply]
    rw [hsh_eq]
    change pderiv4 a (fun w => cylToStereo4 true w α) (sh x) =
      pderiv4 a (fun w => cylToStereo4 true w α) x
    unfold pderiv4
    have htr : (fun w => cylToStereo4 true (w + (2 * Real.pi) • basisVec4 3) α) =
        fun w => cylToStereo4 true w α := by
      ext w
      have hw : w + (2 * Real.pi) • basisVec4 3 = mkVec4 (w 0) (w 1) (w 2) (w 3 + 2 * Real.pi) := by
        ext i; fin_cases i <;> simp [basisVec4_apply]
      rw [hw, hΦ w]
    let gα : Vec4 → ℝ := fun w => cylToStereo4 true w α
    have hfc : fderiv ℝ (fun w : Vec4 => gα (w + (2 * Real.pi) • basisVec4 3)) x =
        fderiv ℝ gα (x + (2 * Real.pi) • basisVec4 3) :=
      fderiv_comp_add_right ((2 * Real.pi) • basisVec4 3)
    have hfc_ap : (fderiv ℝ (fun w => cylToStereo4 true (w + (2 * Real.pi) • basisVec4 3) α) x)
        (basisVec4 a) =
        (fderiv ℝ (fun w => cylToStereo4 true w α) (x + (2 * Real.pi) • basisVec4 3))
          (basisVec4 a) := congr_arg (fun L => L (basisVec4 a)) hfc
    rw [htr] at hfc_ap
    exact hfc_ap.symm
  unfold cyl pullbackSym2_4
  have hx_eq : cylToStereo4 true (mkVec4 (x 0) (x 1) (x 2) (x 3 + 2 * Real.pi)) =
      cylToStereo4 true x := hΦ x
  rw [hJ, hx_eq]

lemma isPeriodic2Pi_q11 {n : ℕ} (H : SmoothS2TransversePert4 n) (a₀ : ℝ) :
    IsPeriodic2Pi (H.q11 a₀) := fun y φ => by
  unfold q11
  have h := H.cyl_periodic (mkVec4 0 1 y φ)
  simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three] at h
  rw [h]

lemma isPeriodic2Pi_q12 {n : ℕ} (H : SmoothS2TransversePert4 n) (a₀ : ℝ) :
    IsPeriodic2Pi (H.q12 a₀) := fun y φ => by
  unfold q12
  have h := H.cyl_periodic (mkVec4 0 1 y φ)
  simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three] at h
  rw [h]

lemma contDiffOn_cyl {n : ℕ} (H : SmoothS2TransversePert4 n) (μ ν : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => H.cyl x μ ν) nhekDomain4 := by
  have hΦ := contDiffOn_cylToStereo4 true
  have hJ : ∀ α a : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => jacobianMat4 (cylToStereo4 true) x α a) nhekDomain4 :=
    fun α a => contDiffOn_pderiv4_top a isOpen_nhekDomain4 ((contDiff_coord4 α).comp_contDiffOn hΦ)
  have heq : (fun x => H.cyl x μ ν) = fun x =>
      ∑ α : Fin 4, ∑ β : Fin 4,
        jacobianMat4 (cylToStereo4 true) x α μ * H.chart true (cylToStereo4 true x) α β *
          jacobianMat4 (cylToStereo4 true) x β ν :=
    funext fun x => pullbackSym2_4_apply _ _ x μ ν
  rw [heq]
  exact ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
    ((hJ α μ).mul ((H.smooth true α β).comp_contDiffOn hΦ)).mul (hJ β ν)

lemma isSymm_cyl {n : ℕ} (H : SmoothS2TransversePert4 n) (x : Vec4) :
    (H.cyl x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, cyl, pullbackSym2_4_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
  have hs := congr_fun (congr_fun (H.isSymm true (cylToStereo4 true x)) β) α
  simp only [Matrix.transpose_apply] at hs
  rw [hs]; ring

/-- On `nhekDomain4`, `H.cyl` equals `nhekTransversePert4` built from `H.fn, H.hyn, H.hpn, H.tau,
H.q11, H.q12`. -/
lemma cyl_eq_nhekTransversePert4 {n : ℕ} (H : SmoothS2TransversePert4 n)
    {a₀ : ℝ} (ha₀ : a₀ ≠ 0) {x : Vec4} (hx : x ∈ nhekDomain4) :
    H.cyl x =
      nhekTransversePert4 a₀ n H.fn H.hyn H.hpn (H.tau a₀) (H.q11 a₀) (H.q12 a₀) x := by
  have hlt : |x 2| < 1 := hx
  let x₁ := mkVec4 0 1 (x 2) (x 3)
  have hx₁_lt : |x₁ 2| < 1 := by simpa [x₁] using hlt
  have hJ_eq : jacobianMat4 (cylToStereo4 true) x = jacobianMat4 (cylToStereo4 true) x₁ := by
    rw [jacobianMat4_cylToStereo4 true hlt, jacobianMat4_cylToStereo4 true hx₁_lt]
    simp [x₁]
  have hΦ_coords : cylToStereo4 true x 1 = x 1 ∧
      cylToStereo4 true x 2 = cylToStereo4 true x₁ 2 ∧
      cylToStereo4 true x 3 = cylToStereo4 true x₁ 3 ∧
      cylToStereo4 true x₁ 1 = 1 := by
    simp [cylToStereo4, x₁]
  have hJ_blk : ∀ (a c : Fin 4), jacobianMat4 (cylToStereo4 true) x₁ a c ≠ 0 →
      nhekBoostExp a = nhekBoostExp c := by
    rw [jacobianMat4_cylToStereo4 true hx₁_lt]
    refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp [nhekBoostExp]
  have hcyl_hom : ∀ μ ν : Fin 4,
      H.cyl x μ ν = (x 1) ^ (n + nhekBoostExp μ + nhekBoostExp ν) * H.cyl x₁ μ ν := by
    intro μ ν
    rw [cyl, pullbackSym2_4_apply, pullbackSym2_4_apply, hJ_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [H.boost_homog true (cylToStereo4 true x) α β,
        H.boost_homog true (cylToStereo4 true x₁) α β,
        hΦ_coords.1, hΦ_coords.2.1, hΦ_coords.2.2.1, hΦ_coords.2.2.2, one_pow, one_mul]
    by_cases hJ1 : jacobianMat4 (cylToStereo4 true) x₁ α μ = 0
    · rw [hJ1]; ring
    by_cases hJ2 : jacobianMat4 (cylToStereo4 true) x₁ β ν = 0
    · rw [hJ2]; ring
    rw [hJ_blk α μ hJ1, hJ_blk β ν hJ2]; ring
  have hcyl_1 : ∀ μ : Fin 4, H.cyl x₁ 1 μ = 0 := by
    intro μ
    rw [cyl, pullbackSym2_4_apply, jacobianMat4_cylToStereo4 true hx₁_lt]
    simp only [Fin.sum_univ_four, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      zero_mul, one_mul, zero_add, add_zero]
    simp [H.radial_gauge]
  have ha2 : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 ha₀
  have h1p : 1 + (x 2) ^ 2 ≠ 0 := by positivity
  have h1y : 1 - (x 2) ^ 2 ≠ 0 := ne_of_gt (by nlinarith [(abs_lt.mp hlt).1, (abs_lt.mp hlt).2])
  have hgyy : extKerrGyy a₀ (x 2) ≠ 0 := by
    unfold extKerrGyy; exact div_ne_zero (mul_ne_zero ha2 h1p) h1y
  have hgpp : extKerrGpp a₀ (x 2) ≠ 0 := by
    unfold extKerrGpp; exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha2) h1y) h1p
  have hsym1 : ∀ a b : Fin 4, H.cyl x₁ b a = H.cyl x₁ a b :=
    fun a b => congr_fun (congr_fun (H.isSymm_cyl x₁) a) b
  ext i j
  rw [hcyl_hom i j]
  fin_cases i <;> fin_cases j <;>
    simp only [nhekTransversePert4, nhekBoostExp, fn, hyn, hpn, tau, q11, q12,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · dsimp only [x₁]
  · rw [hsym1 1 0, hcyl_1 0, mul_zero]
  · dsimp only [x₁]
  · dsimp only [x₁]
  · rw [hcyl_1 0, mul_zero]
  · rw [hcyl_1 1, mul_zero]
  · rw [hcyl_1 2, mul_zero]
  · rw [hcyl_1 3, mul_zero]
  · rw [hsym1 0 2]
  · rw [hsym1 1 2, hcyl_1 2, mul_zero]
  · dsimp only [x₁]; field_simp [hgyy, hgpp]; ring
  · dsimp only [x₁]; field_simp [ha2]; ring
  · rw [hsym1 0 3]
  · rw [hsym1 1 3, hcyl_1 3, mul_zero]
  · rw [hsym1 2 3]; dsimp only [x₁]; field_simp [ha2]; ring
  · dsimp only [x₁]; field_simp [hgyy, hgpp]; ring

/-- In either chart `b`, `H.tau a₀ y φ` equals `nhekStereoHorizonTrace a₀ (H.chart b)` at
`(ρ_b(y) cos φ, ρ_b(y) sin φ)`. -/
lemma tau_eq_stereoHorizonTrace {n : ℕ} (H : SmoothS2TransversePert4 n)
    {a₀ : ℝ} (ha₀ : a₀ ≠ 0) (b : Bool) {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) :
    let ε := poleSign b
    let ρ := Real.sqrt ((1 - ε * y) / (1 + ε * y))
    H.tau a₀ y φ =
      nhekStereoHorizonTrace a₀ (H.chart b) (ρ * Real.cos φ) (ρ * Real.sin φ) := by
  dsimp only
  set ε := poleSign b
  have h1my : 0 < 1 - ε * y := by dsimp [ε, poleSign]; cases b <;> simp <;> linarith [hy.1, hy.2]
  have h1py : 0 < 1 + ε * y := by dsimp [ε, poleSign]; cases b <;> simp <;> linarith [hy.1, hy.2]
  have hq_pos : 0 < (1 - ε * y) / (1 + ε * y) := div_pos h1my h1py
  set ρ := Real.sqrt ((1 - ε * y) / (1 + ε * y))
  have hρ_ne : ρ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq_pos)
  have hρ_sq : ρ ^ 2 = (1 - ε * y) / (1 + ε * y) := Real.sq_sqrt (le_of_lt hq_pos)
  have hε_sq : ε ^ 2 = 1 := poleSign_sq b
  set Xc := ρ * Real.cos φ
  set Yc := ρ * Real.sin φ
  have hXY_sq : Xc ^ 2 + Yc ^ 2 = ρ ^ 2 := by
    dsimp [Xc, Yc]
    calc (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2
        = ρ ^ 2 * ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) := by ring
      _ = ρ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  let x₁ := mkVec4 0 1 y φ
  have hx₁_dom : x₁ ∈ nhekDomain4 := by
    change |x₁ 2| < 1; simp [x₁, abs_lt, hy.1, hy.2]
  have hx₁_lt : |x₁ 2| < 1 := hx₁_dom
  have hΦ_x1 : cylToStereo4 b x₁ = mkVec4 0 1 Xc Yc := by
    ext i; fin_cases i <;> simp [cylToStereo4, x₁, Xc, Yc, ρ, ε]
  have h22_33 :
      H.cyl x₁ 2 2 =
        (-ε / ((1 + ε * y) ^ 2 * ρ)) ^ 2 *
          ((Real.cos φ) ^ 2 * H.chart b (mkVec4 0 1 Xc Yc) 2 2 +
           Real.cos φ * Real.sin φ *
             (H.chart b (mkVec4 0 1 Xc Yc) 2 3 + H.chart b (mkVec4 0 1 Xc Yc) 3 2) +
           (Real.sin φ) ^ 2 * H.chart b (mkVec4 0 1 Xc Yc) 3 3) ∧
      H.cyl x₁ 3 3 =
        ρ ^ 2 *
          ((Real.sin φ) ^ 2 * H.chart b (mkVec4 0 1 Xc Yc) 2 2 -
           Real.cos φ * Real.sin φ *
             (H.chart b (mkVec4 0 1 Xc Yc) 2 3 + H.chart b (mkVec4 0 1 Xc Yc) 3 2) +
           (Real.cos φ) ^ 2 * H.chart b (mkVec4 0 1 Xc Yc) 3 3) := by
    rw [H.cyl_eq_pullback_chart b hx₁_dom]
    constructor <;>
    · rw [pullbackSym2_4_apply, jacobianMat4_cylToStereo4 b hx₁_lt, hΦ_x1]
      simp only [Fin.sum_univ_four, Fin.isValue, x₁, mkVec4_two, mkVec4_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        zero_mul, zero_add]
      dsimp only [ρ, ε]; ring
  set M22 := H.chart b (mkVec4 0 1 Xc Yc) 2 2
  set M23 := H.chart b (mkVec4 0 1 Xc Yc) 2 3
  set M32 := H.chart b (mkVec4 0 1 Xc Yc) 3 2
  set M33 := H.chart b (mkVec4 0 1 Xc Yc) 3 3
  have hdr_sq : (-ε / ((1 + ε * y) ^ 2 * ρ)) ^ 2 = ε ^ 2 / ((1 + ε * y) ^ 4 * ρ ^ 2) := by
    field_simp [ne_of_gt h1py, hρ_ne]
  have hX_sq : Xc ^ 2 = ρ ^ 2 * (Real.cos φ) ^ 2 := by dsimp [Xc]; ring
  have hY_sq : Yc ^ 2 = ρ ^ 2 * (Real.sin φ) ^ 2 := by dsimp [Yc]; ring
  have hXY_mul : Xc * Yc = ρ ^ 2 * (Real.cos φ * Real.sin φ) := by dsimp [Xc, Yc]; ring
  have hsin_sq : (Real.sin φ) ^ 2 = 1 - (Real.cos φ) ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq φ]
  unfold tau nhekStereoHorizonTrace nhekStereoAngInv22 nhekStereoAngInv23 nhekStereoAngInv33
    extKerrGyy extKerrGpp
  dsimp only
  change H.cyl x₁ 2 2 / (a₀ ^ 2 * (1 + y ^ 2) / (1 - y ^ 2)) +
      H.cyl x₁ 3 3 / (4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2)) =
    (((Xc ^ 2 + Yc ^ 2) ^ 2 + 1) ^ 2 + 4 * ((Xc ^ 2 + Yc ^ 2) ^ 2 + (Xc ^ 2 + Yc ^ 2) + 1) * Xc ^ 2) /
        (8 * a₀ ^ 2 * ((Xc ^ 2 + Yc ^ 2) ^ 2 + 1)) * M22 +
      Xc * Yc * ((Xc ^ 2 + Yc ^ 2) ^ 2 + (Xc ^ 2 + Yc ^ 2) + 1) /
        (2 * a₀ ^ 2 * ((Xc ^ 2 + Yc ^ 2) ^ 2 + 1)) * (M23 + M32) +
      (((Xc ^ 2 + Yc ^ 2) ^ 2 + 1) ^ 2 + 4 * ((Xc ^ 2 + Yc ^ 2) ^ 2 + (Xc ^ 2 + Yc ^ 2) + 1) * Yc ^ 2) /
        (8 * a₀ ^ 2 * ((Xc ^ 2 + Yc ^ 2) ^ 2 + 1)) * M33
  rw [h22_33.1, h22_33.2, hdr_sq, hXY_sq, hX_sq, hY_sq, hXY_mul, hρ_sq, hε_sq, hsin_sq]
  have ha2 : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 ha₀
  have h1p : 1 + y ^ 2 ≠ 0 := by positivity
  have h1y : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
  have h1py_ne : 1 + ε * y ≠ 0 := ne_of_gt h1py
  have h1my_ne : 1 - ε * y ≠ 0 := ne_of_gt h1my
  have hq4_ne : ((1 - ε * y) / (1 + ε * y)) ^ 2 + 1 ≠ 0 := by positivity
  have h1my_pos_b : 1 - y ≠ 0 := by linarith [hy.2]
  have h1py_pos_b : 1 + y ≠ 0 := by linarith [hy.1]
  have hq4_eq : ((1 - ε * y) / (1 + ε * y)) ^ 2 + 1 = 2 * (1 + y ^ 2) / (1 + ε * y) ^ 2 := by
    cases b <;>
    · dsimp [ε, poleSign]
      simp only [one_mul, neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add]
      apply sub_eq_zero.mp
      field_simp [h1my_pos_b, h1py_pos_b]
      ring
  have hq3_eq : ((1 - ε * y) / (1 + ε * y)) ^ 2 + (1 - ε * y) / (1 + ε * y) + 1 =
      (3 + y ^ 2) / (1 + ε * y) ^ 2 := by
    cases b <;>
    · dsimp [ε, poleSign]
      simp only [one_mul, neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add]
      apply sub_eq_zero.mp
      field_simp [h1my_pos_b, h1py_pos_b]
      ring
  rw [hq3_eq, hq4_eq]
  dsimp only [M22, M23, M32, M33]
  cases b <;>
  · dsimp [ε, poleSign]
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add]
    apply sub_eq_zero.mp
    field_simp [ha2, h1p, h1y, h1my_pos_b, h1py_pos_b]
    ring

/-- If `H.cyl = 0` everywhere on `nhekDomain4`, then `H = zero n` on both charts of `ℝ⁴`. -/
lemma eq_zero_of_cyl_eq_zero {n : ℕ} {H : SmoothS2TransversePert4 n}
    (hcyl0 : ∀ x ∈ nhekDomain4, H.cyl x = 0) :
    H = zero n := by
  ext b z i j
  change H.chart b z i j = 0
  refine eq_zero_on_of_eq_zero_off_coord_zero4 2 isOpen_univ
    (H.smooth b i j).continuous.continuousOn ?_ z (Set.mem_univ z)
  intro w _ hw2
  set X := w 2
  set Y := w 3
  have hXY_pos : 0 < X ^ 2 + Y ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hw2) (by linarith [sq_nonneg Y])
  let y := stereoY b X Y
  have hy_lt : |y| < 1 := abs_stereoY_lt_one_of_ne (ne_of_gt hXY_pos) b
  let φ : ℝ := if 0 < X then Real.arctan (Y / X) else Real.arctan (Y / X) + Real.pi
  let x := mkVec4 (w 0) (w 1) y φ
  have hx_dom : x ∈ nhekDomain4 := hy_lt
  set ε := poleSign b
  have hε_sq : ε ^ 2 = 1 := poleSign_sq b
  have hquot_eq : (1 - ε * y) / (1 + ε * y) = X ^ 2 + Y ^ 2 := by
    have hd : 1 + (X ^ 2 + Y ^ 2) ≠ 0 := one_add_sq_add_sq_ne_zero X Y
    have h1py_eq : 1 + ε * y = 2 / (1 + (X ^ 2 + Y ^ 2)) := by
      dsimp [y, stereoY]
      apply sub_eq_zero.mp
      field_simp [hd]
      linear_combination (1 - (X ^ 2 + Y ^ 2)) * hε_sq
    have h1my_eq : 1 - ε * y = 2 * (X ^ 2 + Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) :=
      one_sub_poleSign_mul_stereoY b X Y
    rw [h1my_eq, h1py_eq]
    field_simp [hd]
  set ρ := Real.sqrt ((1 - ε * y) / (1 + ε * y))
  have hρ_eq : ρ = Real.sqrt (X ^ 2 + Y ^ 2) := by dsimp [ρ]; rw [hquot_eq]
  have hρ_pos : 0 < ρ := by rw [hρ_eq]; exact Real.sqrt_pos.mpr hXY_pos
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
  have h1py_pos : 0 < 1 + ε * y := by
    dsimp [ε, poleSign]; cases b <;> simp <;> linarith [(abs_lt.mp hy_lt).1, (abs_lt.mp hy_lt).2]
  set drho := -ε / ((1 + ε * y) ^ 2 * ρ)
  have hdrho_ne : drho ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (poleSign_ne_zero b))
      (mul_ne_zero (pow_ne_zero 2 (ne_of_gt h1py_pos)) hρ_ne)
  have hcos_sin : ρ * Real.cos φ = X ∧ ρ * Real.sin φ = Y := by
    have h1 : 1 + (Y / X) ^ 2 = (X ^ 2 + Y ^ 2) / X ^ 2 := by field_simp [hw2]
    have hsq : Real.sqrt (1 + (Y / X) ^ 2) = Real.sqrt (X ^ 2 + Y ^ 2) / |X| := by
      rw [h1, Real.sqrt_div (le_of_lt hXY_pos), Real.sqrt_sq_eq_abs]
    rcases lt_trichotomy X 0 with hX_neg | hX_zero | hX_pos
    · have hn : ¬ 0 < X := not_lt.mpr (le_of_lt hX_neg)
      have habs : |X| = -X := abs_of_neg hX_neg
      dsimp [φ]
      simp only [hn, ↓reduceIte]
      rw [Real.cos_add_pi, Real.sin_add_pi,
          Real.cos_arctan, Real.sin_arctan, hsq, habs, hρ_eq]
      have hsq_ne : Real.sqrt (X ^ 2 + Y ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hXY_pos)
      constructor <;> field_simp [hw2, hsq_ne]
    · exact absurd hX_zero hw2
    · have habs : |X| = X := abs_of_pos hX_pos
      dsimp [φ]
      simp only [hX_pos, ↓reduceIte]
      rw [Real.cos_arctan, Real.sin_arctan, hsq, habs, hρ_eq]
      have hsq_ne : Real.sqrt (X ^ 2 + Y ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hXY_pos)
      constructor <;> field_simp [hw2, hsq_ne]
  have hΦx : cylToStereo4 b x = w := by
    ext k; fin_cases k
    · simp [cylToStereo4, x]
    · simp [cylToStereo4, x]
    · simp only [cylToStereo4, x, mkVec4_two, mkVec4_three]
      exact hcos_sin.1
    · simp only [cylToStereo4, x, mkVec4_two, mkVec4_three]
      exact hcos_sin.2
  have hpull0 : pullbackSym2_4 (cylToStereo4 b) (H.chart b) x = 0 := by
    rw [← H.cyl_eq_pullback_chart b hx_dom]; exact hcyl0 x hx_dom
  unfold pullbackSym2_4 at hpull0
  rw [hΦx] at hpull0
  let J := jacobianMat4 (cylToStereo4 b) x
  let Jinv : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 0, 0,                   0;
       0, 1, 0,                   0;
       0, 0, Real.cos φ / drho,   Real.sin φ / drho;
       0, 0, -Real.sin φ / ρ,     Real.cos φ / ρ]
  have hJ_mul : J * Jinv = 1 := by
    have hx_lt : |x 2| < 1 := hx_dom
    have hJ_eq : J =
        !![1, 0, 0,                  0;
           0, 1, 0,                  0;
           0, 0, drho * Real.cos φ, -ρ * Real.sin φ;
           0, 0, drho * Real.sin φ,  ρ * Real.cos φ] := by
      dsimp [J]
      rw [jacobianMat4_cylToStereo4 b hx_lt]
      simp [x, drho, ρ, ε]
    rw [hJ_eq]
    dsimp [Jinv]
    have hsin_sq : (Real.sin φ) ^ 2 = 1 - (Real.cos φ) ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq φ]
    ext a c
    fin_cases a <;> fin_cases c <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        mul_zero, zero_mul, mul_one, add_zero, zero_add] <;>
      try (apply sub_eq_zero.mp; field_simp [hdrho_ne, hρ_ne]; (try rw [hsin_sq]); ring)
  have hJt_mul : Jinv.transpose * J.transpose = 1 := by
    rw [← Matrix.transpose_mul, hJ_mul, Matrix.transpose_one]
  have hHw : H.chart b w = 0 := by
    calc H.chart b w
        = 1 * H.chart b w * 1 := by simp
      _ = (Jinv.transpose * J.transpose) * H.chart b w * (J * Jinv) := by rw [hJt_mul, hJ_mul]
      _ = Jinv.transpose * (J.transpose * H.chart b w * J) * Jinv := by
            simp only [Matrix.mul_assoc]
      _ = Jinv.transpose * 0 * Jinv := by rw [hpull0]
      _ = 0 := by simp
  rw [hHw]; rfl

/-- If `H` solves `linearizedRicci4 = 0` on the North stereographic chart, then `H.cyl` solves
`linearizedRicci4 (nhekMetric4 a₀) H.cyl = 0` on `nhekDomain4`. -/
lemma linearizedRicci4_cyl_eq_zero {n : ℕ} (H : SmoothS2TransversePert4 n)
    {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hlin : ∀ z : Vec4, ∀ μ ν : Fin 4,
      linearizedRicci4 (nhekStereoMetric4 true a₀) (H.chart true) z μ ν = 0) :
    ∀ x ∈ nhekDomain4, ∀ μ ν : Fin 4,
      linearizedRicci4 (nhekMetric4 a₀) H.cyl x μ ν = 0 := by
  intro x hx μ ν
  have hlt : |x 2| < 1 := hx
  have hvac_st := satisfiesEinsteinVacuum4_nhekStereoMetric4 ha₀ true
  have hvac_cyl := satisfiesEinsteinVacuum4_nhekMetric4 ha₀
  have hmaps : MapsTo (cylToStereo4 true) nhekDomain4 univ := fun _ _ => Set.mem_univ _
  have h2top : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have h3top : (3 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hg_pull : ∀ u ∈ nhekDomain4,
      pullbackSym2_4 (cylToStereo4 true) (nhekStereoMetric4 true a₀) u = nhekMetric4 a₀ u := by
    intro u hu
    have h1 := pullback_cylToStereo4_eq true (nhekPolarData4 a₀) hu
    rwa [funext (cylSym2OfPolarData4_nhekPolarData4 a₀)] at h1
  have hcongr :
      linearizedRicci4 (nhekMetric4 a₀) H.cyl x μ ν =
        linearizedRicci4 (pullbackSym2_4 (cylToStereo4 true) (nhekStereoMetric4 true a₀))
          (pullbackSym2_4 (cylToStereo4 true) (H.chart true)) x μ ν := by
    unfold linearizedRicci4 cyl
    congr 1; ext t
    exact ricci4_congr_open isOpen_nhekDomain4 (fun u hu => by rw [hg_pull u hu]) hx μ ν
  rw [hcongr]
  have hJ_unit : IsUnit (jacobianMat4 (cylToStereo4 true) x).det := by
    rw [isUnit_iff_ne_zero, jacobianMat4_cylToStereo4 true hlt, det_block2_2_mat4]
    simp only [poleSign, ↓reduceIte, one_mul]
    have h1m : 0 < 1 - x 2 := by linarith [(abs_lt.mp hlt).2]
    have h1p : 0 < 1 + x 2 := by linarith [(abs_lt.mp hlt).1]
    set ρ := Real.sqrt ((1 - x 2) / (1 + x 2))
    set dr := -(1 : ℝ) / ((1 + x 2) ^ 2 * ρ)
    have hρ_ne : ρ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (div_pos h1m h1p))
    have hdr_ne : dr ≠ 0 :=
      div_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 (ne_of_gt h1p)) hρ_ne)
    have hdet2 : (1 - (0 : ℝ) ^ 2) *
        (dr * Real.cos (x 3) * (ρ * Real.cos (x 3)) -
          -ρ * Real.sin (x 3) * (dr * Real.sin (x 3))) =
        dr * ρ * ((Real.cos (x 3)) ^ 2 + (Real.sin (x 3)) ^ 2) := by ring
    rw [hdet2, Real.cos_sq_add_sin_sq, mul_one]
    exact mul_ne_zero hdr_ne hρ_ne
  have hG_unit : IsUnit (nhekStereoMetric4 true a₀ (cylToStereo4 true x)).det :=
    isUnit_iff_ne_zero.mpr (ne_of_lt (hvac_st.lorentzian _ (Set.mem_univ _)).det_neg)
  rw [linearizedRicci4_pullback_on isOpen_nhekDomain4 isOpen_univ hmaps
    ((contDiffOn_cylToStereo4 true).of_le h3top)
    (fun p q => (hvac_st.smooth p q).of_le h2top)
    (fun p q => (H.smooth true p q).contDiffOn.of_le h2top)
    (fun w _ => (hvac_st.lorentzian w (Set.mem_univ w)).isSymm)
    (fun w _ => H.isSymm true w) hx hJ_unit hG_unit μ ν]
  simp [hlin]

/-! #### 5.2 Interior `(-1, 1) × ℝ` PDE extraction via `exists_smoothClamp_Ioo` and two-chart
polar pole bounds -/

/-- Spin-2 rotated horizon profile `w₁(y, φ)` of `H : SmoothS2TransversePert4 n`. -/
def w1 {n : ℕ} (H : SmoothS2TransversePert4 n) (a₀ : ℝ) : ℝ → ℝ → ℝ :=
  nhekSpin2RotW1 (H.q11 a₀) (H.q12 a₀)

/-- Spin-2 rotated horizon profile `w₂(y, φ)` of `H : SmoothS2TransversePert4 n`. -/
def w2 {n : ℕ} (H : SmoothS2TransversePert4 n) (a₀ : ℝ) : ℝ → ℝ → ℝ :=
  nhekSpin2RotW2 (H.q11 a₀) (H.q12 a₀)

lemma isPeriodic2Pi_w1 {n : ℕ} (H : SmoothS2TransversePert4 n) (a₀ : ℝ) :
    IsPeriodic2Pi (H.w1 a₀) :=
  isPeriodic2Pi_nhekSpin2RotW1 (H.isPeriodic2Pi_q11 a₀) (H.isPeriodic2Pi_q12 a₀)

lemma isPeriodic2Pi_w2 {n : ℕ} (H : SmoothS2TransversePert4 n) (a₀ : ℝ) :
    IsPeriodic2Pi (H.w2 a₀) :=
  isPeriodic2Pi_nhekSpin2RotW2 (H.isPeriodic2Pi_q11 a₀) (H.isPeriodic2Pi_q12 a₀)

/-- Clamping the `y` coordinate by any smooth `ψ : ℝ → ℝ` with `ψ(ℝ) ⊆ (-1, 1)` turns all 6
cylindrical profiles of `H` into globally `IsSmooth2D` functions on `ℝ × ℝ`. -/
private lemma contDiff_cyl_clamped {n : ℕ} (H : SmoothS2TransversePert4 n)
    {ψ : ℝ → ℝ} (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_mem : ∀ y : ℝ, ψ y ∈ Ioo (-1 : ℝ) 1) (μ ν : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => H.cyl (mkVec4 0 1 (ψ p.1) p.2) μ ν) := by
  let emb : ℝ × ℝ → Vec4 := fun p =>
    basisVec4 1 + (ψ p.1) • basisVec4 2 + p.2 • basisVec4 3
  have hemb_eq : (fun p : ℝ × ℝ => H.cyl (mkVec4 0 1 (ψ p.1) p.2) μ ν) =
      (fun x => H.cyl x μ ν) ∘ emb := by
    ext p; dsimp [Function.comp_apply]
    congr 1; ext i; fin_cases i <;> simp [emb, basisVec4_apply]
  have hemb_cd : ContDiff ℝ (⊤ : ℕ∞) emb :=
    (contDiff_const.add ((hψ_cd.comp contDiff_fst).smul contDiff_const)).add
      (contDiff_snd.smul contDiff_const)
  have hemb_maps : MapsTo emb univ nhekDomain4 := by
    intro p _
    have h2 : (emb p) 2 = ψ p.1 := by simp [emb, basisVec4_apply]
    change |(emb p) 2| < 1
    rw [h2]; exact abs_lt.mpr (hψ_mem p.1)
  rw [hemb_eq, ← contDiffOn_univ]
  exact (H.contDiffOn_cyl μ ν).comp hemb_cd.contDiffOn hemb_maps

lemma isSmooth2D_clamped {n : ℕ} (H : SmoothS2TransversePert4 n)
    {a₀ : ℝ} (ha₀ : a₀ ≠ 0) {ψ : ℝ → ℝ} (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_mem : ∀ y : ℝ, ψ y ∈ Ioo (-1 : ℝ) 1) :
    IsSmooth2D (fun y φ => H.fn (ψ y) φ) ∧
    IsSmooth2D (fun y φ => H.hyn (ψ y) φ) ∧
    IsSmooth2D (fun y φ => H.hpn (ψ y) φ) ∧
    IsSmooth2D (fun y φ => H.tau a₀ (ψ y) φ) ∧
    IsSmooth2D (fun y φ => H.q11 a₀ (ψ y) φ) ∧
    IsSmooth2D (fun y φ => H.q12 a₀ (ψ y) φ) := by
  have ha2 : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 ha₀
  have hψ1y_ne : ∀ p : ℝ × ℝ, 1 - (ψ p.1) ^ 2 ≠ 0 := fun p => by
    have hm := hψ_mem p.1; nlinarith [hm.1, hm.2]
  have hψ1p_ne : ∀ p : ℝ × ℝ, 1 + (ψ p.1) ^ 2 ≠ 0 := fun p => by positivity
  have hgyy_ne : ∀ p : ℝ × ℝ, extKerrGyy a₀ (ψ p.1) ≠ 0 := fun p => by
    unfold extKerrGyy; exact div_ne_zero (mul_ne_zero ha2 (hψ1p_ne p)) (hψ1y_ne p)
  have hgpp_ne : ∀ p : ℝ × ℝ, extKerrGpp a₀ (ψ p.1) ≠ 0 := fun p => by
    unfold extKerrGpp
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha2) (hψ1y_ne p)) (hψ1p_ne p)
  have hψ_fst : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => ψ p.1) := hψ_cd.comp contDiff_fst
  have hgyy_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => extKerrGyy a₀ (ψ p.1)) :=
    (contDiff_const.mul (contDiff_const.add (hψ_fst.pow 2))).div
      (contDiff_const.sub (hψ_fst.pow 2)) hψ1y_ne
  have hgpp_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => extKerrGpp a₀ (ψ p.1)) :=
    (contDiff_const.mul (contDiff_const.sub (hψ_fst.pow 2))).div
      (contDiff_const.add (hψ_fst.pow 2)) hψ1p_ne
  have h22_div := (H.contDiff_cyl_clamped hψ_cd hψ_mem 2 2).div hgyy_cd hgyy_ne
  have h33_div := (H.contDiff_cyl_clamped hψ_cd hψ_mem 3 3).div hgpp_cd hgpp_ne
  exact ⟨H.contDiff_cyl_clamped hψ_cd hψ_mem 0 0,
    H.contDiff_cyl_clamped hψ_cd hψ_mem 0 2,
    H.contDiff_cyl_clamped hψ_cd hψ_mem 0 3,
    h22_div.add h33_div,
    (h22_div.sub h33_div).div_const 2,
    (H.contDiff_cyl_clamped hψ_cd hψ_mem 2 3).div_const (2 * a₀ ^ 2)⟩

/-- Local `nhekPalatini2D` vanishing on a clamped neighborhood `Ioo (y₀ - δ) (y₀ + δ) ⊆ (-1, 1)`
whenever `H` solves `linearizedRicci4 = 0` on the North stereographic chart. -/
lemma nhekPalatini2D_clamped_eq_zero {n : ℕ} (H : SmoothS2TransversePert4 n)
    {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hlin : ∀ z : Vec4, ∀ μ ν : Fin 4,
      linearizedRicci4 (nhekStereoMetric4 true a₀) (H.chart true) z μ ν = 0)
    {ψ : ℝ → ℝ} (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_mem : ∀ y : ℝ, ψ y ∈ Ioo (-1 : ℝ) 1)
    {a₁ b₁ : ℝ} (ha₁ : -1 ≤ a₁) (hb₁ : b₁ ≤ 1)
    (hψ_id : ∀ y ∈ Ioo a₁ b₁, ψ y = y) :
    ∀ y ∈ Ioo a₁ b₁, ∀ φ : ℝ, ∀ μ ν : Fin 4,
      nhekPalatini2D n
        (nhekLinChristoffel2D a₀ n
          (fun s t => H.fn (ψ s) t) (fun s t => H.hyn (ψ s) t) (fun s t => H.hpn (ψ s) t)
          (fun s t => H.tau a₀ (ψ s) t) (fun s t => H.q11 a₀ (ψ s) t)
          (fun s t => H.q12 a₀ (ψ s) t))
        μ ν y φ = 0 := by
  intro y hy φ μ ν
  have hy_Ioo : y ∈ Ioo (-1 : ℝ) 1 := ⟨lt_of_le_of_lt ha₁ hy.1, lt_of_lt_of_le hy.2 hb₁⟩
  obtain ⟨hfn, hhyn, hhpn, htau, hq11, hq12⟩ :=
    H.isSmooth2D_clamped (ne_of_gt ha₀) hψ_cd hψ_mem
  let Hψ := nhekTransversePert4 a₀ n
    (fun s t => H.fn (ψ s) t) (fun s t => H.hyn (ψ s) t) (fun s t => H.hpn (ψ s) t)
    (fun s t => H.tau a₀ (ψ s) t) (fun s t => H.q11 a₀ (ψ s) t)
    (fun s t => H.q12 a₀ (ψ s) t)
  have hHψ_cd : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Hψ z a b) nhekDomain4 :=
    contDiffOn_nhekTransversePert4 a₀ n hfn hhyn hhpn htau hq11 hq12
  let Ω₀ : Set Vec4 := {z : Vec4 | z 2 ∈ Ioo a₁ b₁}
  have hΩ₀_open : IsOpen Ω₀ := isOpen_Ioo.preimage (coordCLM4 2).continuous
  have hΩ₀_sub : Ω₀ ⊆ nhekDomain4 := fun z hz =>
    abs_lt.mpr ⟨lt_of_le_of_lt ha₁ hz.1, lt_of_lt_of_le hz.2 hb₁⟩
  let x := mkVec4 0 1 y φ
  have hx_Ω₀ : x ∈ Ω₀ := by simpa [Ω₀, x] using hy
  have hx_dom : x ∈ nhekDomain4 := hΩ₀_sub hx_Ω₀
  have hx1 : x 1 ≠ 0 := by simp [x]
  have hlin_cyl := H.linearizedRicci4_cyl_eq_zero ha₀ hlin x hx_dom μ ν
  have hH_eq : ∀ z ∈ Ω₀, Hψ z = H.cyl z := by
    intro z hz
    rw [H.cyl_eq_nhekTransversePert4 (ne_of_gt ha₀) (hΩ₀_sub hz)]
    dsimp only [Hψ]
    unfold nhekTransversePert4
    dsimp only
    rw [hψ_id (z 2) hz]
  have hp0 : palatiniRicci4 (nhekMetric4 a₀) Hψ x μ ν = 0 := by
    rw [palatiniRicci4_congr_on_open hΩ₀_open hx_Ω₀ hH_eq μ ν,
        ← linearizedRicci4_eq_palatiniRicci4 isOpen_nhekDomain4 hx_dom
          (fun a b => (contDiffOn_nhekMetric4 a₀ a b).of_le (by simp))
          (fun a b => (H.contDiffOn_cyl a b).of_le (by simp))
          (ne_of_lt (isLorentzianMetric4_nhekMetric4 ha₀ x hx_dom).det_neg) μ ν]
    exact hlin_cyl
  dsimp only [Hψ] at hp0
  rw [palatiniRicci4_nhekTransversePert4_eq_2D ha₀ n hfn hhyn hhpn htau hq11 hq12
    hx_dom hx1 μ ν] at hp0
  have hr1 : nhekRadialPow n (nhekWeight μ + nhekWeight ν) (x 1) ≠ 0 :=
    nhekRadialPow_ne_zero n _ hx1
  simpa [x] using (mul_eq_zero.mp hp0).resolve_left hr1

/-- Helper constructing a clamped interval `Ioo a₁ b₁ ⊆ (-1, 1)` around `y₀ ∈ (-1, 1)`. -/
private lemma exists_clamped_subinterval {y₀ : ℝ} (hy₀ : y₀ ∈ Ioo (-1 : ℝ) 1) :
    ∃ (ψ : ℝ → ℝ) (a₁ b₁ : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      (∀ y : ℝ, ψ y ∈ Ioo (-1 : ℝ) 1) ∧
      -1 ≤ a₁ ∧ b₁ ≤ 1 ∧ y₀ ∈ Ioo a₁ b₁ ∧
      (∀ y ∈ Ioo a₁ b₁, ψ y = y) := by
  obtain ⟨ψ, hψ_cd, hψ_mem, ε, hε_pos, hψ_id⟩ := exists_smoothClamp_Ioo hy₀
  let δ : ℝ := min ε (min ((y₀ - (-1)) / 2) ((1 - y₀) / 2))
  have hδ_pos : 0 < δ := lt_min hε_pos (lt_min (by linarith [hy₀.1]) (by linarith [hy₀.2]))
  have hδ_ε : δ ≤ ε := min_le_left _ _
  have hδ_l : δ ≤ (y₀ + 1) / 2 :=
    le_trans (min_le_right _ _) (by simp [sub_neg_eq_add])
  have hδ_r : δ ≤ (1 - y₀) / 2 :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨ψ, y₀ - δ, y₀ + δ, hψ_cd, hψ_mem, by linarith, by linarith,
    ⟨by linarith, by linarith⟩, fun y hy => hψ_id y (abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)⟩

/-- For `n ≥ 2`, the `(1, 1)` linearized vacuum equation forces `H.tau a₀ = 0` on `(-1, 1) × ℝ`. -/
lemma tau_eq_zero_of_higher {n : ℕ} (H : SmoothS2TransversePert4 n)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hn : 2 ≤ n)
    (hlin : ∀ z : Vec4, ∀ μ ν : Fin 4,
      linearizedRicci4 (nhekStereoMetric4 true a₀) (H.chart true) z μ ν = 0) :
    ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ, H.tau a₀ y φ = 0 := by
  intro y₀ hy₀ φ
  obtain ⟨ψ, a₁, b₁, hψ_cd, hψ_mem, ha₁, hb₁, hy₀_ab, hψ_id⟩ := exists_clamped_subinterval hy₀
  obtain ⟨_, hhyn, hhpn, htau, hq11, hq12⟩ :=
    H.isSmooth2D_clamped (ne_of_gt ha₀) hψ_cd hψ_mem
  have h11 := H.nhekPalatini2D_clamped_eq_zero ha₀ hlin hψ_cd hψ_mem ha₁ hb₁ hψ_id y₀ hy₀_ab φ 1 1
  rw [nhekPalatini2D_11 ha₀ n hhyn hhpn htau hq11 hq12 hy₀ φ] at h11
  have hcoeff : -((n : ℝ) * ((n : ℝ) - 1) / 2) ≠ 0 := by
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    intro hc; nlinarith
  have h0 := (mul_eq_zero.mp h11).resolve_left hcoeff
  simpa [hψ_id y₀ hy₀_ab] using h0

/-- Local coincidence of `pderivY` and `pderivPhi` up to 2nd order on `Ioo a₁ b₁ × ℝ`. -/
private lemma pderiv2D_congr_Ioo {f g : ℝ → ℝ → ℝ} {a₁ b₁ y₀ : ℝ}
    (hy₀ : y₀ ∈ Ioo a₁ b₁) (hfg : ∀ y ∈ Ioo a₁ b₁, ∀ φ : ℝ, f y φ = g y φ) (φ : ℝ) :
    pderivY f y₀ φ = pderivY g y₀ φ ∧
    pderivY (pderivY f) y₀ φ = pderivY (pderivY g) y₀ φ ∧
    pderivPhi f y₀ φ = pderivPhi g y₀ φ ∧
    pderivPhi (pderivPhi f) y₀ φ = pderivPhi (pderivPhi g) y₀ φ := by
  have hy1 : ∀ y ∈ Ioo a₁ b₁, pderivY f y φ = pderivY g y φ := fun y hy => by
    unfold pderivY
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with s hs using hfg s hs φ
  have hy2 : pderivY (pderivY f) y₀ φ = pderivY (pderivY g) y₀ φ := by
    unfold pderivY
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioo_mem_nhds hy₀.1 hy₀.2] with s hs using hy1 s hs
  have hp1 : ∀ t : ℝ, pderivPhi f y₀ t = pderivPhi g y₀ t := fun t => by
    unfold pderivPhi
    rw [show (fun s => f y₀ s) = fun s => g y₀ s from funext (hfg y₀ hy₀)]
  have hp2 : pderivPhi (pderivPhi f) y₀ φ = pderivPhi (pderivPhi g) y₀ φ := by
    change deriv (fun t => pderivPhi f y₀ t) φ = deriv (fun t => pderivPhi g y₀ t) φ
    rw [funext hp1]
  exact ⟨hy1 y₀ hy₀, hy2, hp1 φ, hp2⟩

/-- Whenever `H.tau a₀ = 0` on `(-1, 1) × ℝ` (`n ≥ 1`), `(H.w1 a₀, H.w2 a₀)` satisfies
`nhekTransverseSpin2Op n (H.w1 a₀) (H.w2 a₀) = (0, 0)` everywhere on `(-1, 1) × ℝ`. -/
lemma spin2Op_w1_w2_eq_zero {n : ℕ} (H : SmoothS2TransversePert4 n)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hn : 1 ≤ n)
    (hlin : ∀ z : Vec4, ∀ μ ν : Fin 4,
      linearizedRicci4 (nhekStereoMetric4 true a₀) (H.chart true) z μ ν = 0)
    (htau0 : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ, H.tau a₀ y φ = 0) :
    ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      nhekTransverseSpin2Op n (H.w1 a₀) (H.w2 a₀) y φ = (0, 0) := by
  intro y₀ hy₀ φ
  obtain ⟨ψ, a₁, b₁, hψ_cd, hψ_mem, ha₁, hb₁, hy₀_ab, hψ_id⟩ := exists_clamped_subinterval hy₀
  obtain ⟨hfn, hhyn, hhpn, _, hq11, hq12⟩ :=
    H.isSmooth2D_clamped (ne_of_gt ha₀) hψ_cd hψ_mem
  have htauψ_eq : (fun s t => H.tau a₀ (ψ s) t) = fun _ _ => (0 : ℝ) := by
    ext s t; exact htau0 (ψ s) (hψ_mem s) t
  have hpal := H.nhekPalatini2D_clamped_eq_zero ha₀ hlin hψ_cd hψ_mem ha₁ hb₁ hψ_id
  rw [htauψ_eq] at hpal
  have hspinψ := (nhekPalatini2D_tf_spin2Op_iff_Ioo ha₁ hb₁ ha₀ hn hfn hhyn hhpn hq11 hq12
    (fun y hy t => hpal y hy t 1 2) (fun y hy t => hpal y hy t 1 3)).mp
    (fun y hy t => ⟨hpal y hy t 2 2, hpal y hy t 2 3⟩) y₀ hy₀_ab φ
  let w1ψ := nhekSpin2RotW1 (fun s t => H.q11 a₀ (ψ s) t) (fun s t => H.q12 a₀ (ψ s) t)
  let w2ψ := nhekSpin2RotW2 (fun s t => H.q11 a₀ (ψ s) t) (fun s t => H.q12 a₀ (ψ s) t)
  have hw1_eq : ∀ y ∈ Ioo a₁ b₁, ∀ t : ℝ, H.w1 a₀ y t = w1ψ y t := fun y hy t => by
    dsimp [w1, w1ψ, nhekSpin2RotW1]; rw [hψ_id y hy]
  have hw2_eq : ∀ y ∈ Ioo a₁ b₁, ∀ t : ℝ, H.w2 a₀ y t = w2ψ y t := fun y hy t => by
    dsimp [w2, w2ψ, nhekSpin2RotW2]; rw [hψ_id y hy]
  obtain ⟨hd1_y, hd1_yy, hd1_p, hd1_pp⟩ := pderiv2D_congr_Ioo hy₀_ab hw1_eq φ
  obtain ⟨hd2_y, hd2_yy, hd2_p, hd2_pp⟩ := pderiv2D_congr_Ioo hy₀_ab hw2_eq φ
  have hval1 := hw1_eq y₀ hy₀_ab φ
  have hval2 := hw2_eq y₀ hy₀_ab φ
  have heq_op : nhekTransverseSpin2Op n (H.w1 a₀) (H.w2 a₀) y₀ φ =
      nhekTransverseSpin2Op n w1ψ w2ψ y₀ φ := by
    unfold nhekTransverseSpin2Op nhekTransverseSpin2Op1 nhekTransverseSpin2Op2
    rw [hd1_y, hd1_yy, hd1_p, hd1_pp, hd2_y, hd2_yy, hd2_p, hd2_pp, hval1, hval2]
  rw [heq_op]
  exact hspinψ

/-- Residual vanishing on `SmoothS2TransversePert4 n` (`n ≥ 1`): if `H` solves `linearizedRicci4 = 0`
on the North chart and `H.tau a₀ = H.q11 a₀ = H.q12 a₀ = 0` on `(-1, 1) × ℝ`, then `H = zero n`
globally on both stereographic charts of `ℝ⁴`. -/
lemma eq_zero_of_tau_q11_q12_eq_zero {n : ℕ} (H : SmoothS2TransversePert4 n)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hn : 1 ≤ n)
    (hlin : ∀ z : Vec4, ∀ μ ν : Fin 4,
      linearizedRicci4 (nhekStereoMetric4 true a₀) (H.chart true) z μ ν = 0)
    (htau0 : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ, H.tau a₀ y φ = 0)
    (hq11_0 : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ, H.q11 a₀ y φ = 0)
    (hq12_0 : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ, H.q12 a₀ y φ = 0) :
    H = zero n := by
  have ha2 : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt ha₀)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hz0 : IsSmooth2D (fun _ _ : ℝ => (0 : ℝ)) := contDiff_const
  have hhyn_hpn_0 : ∀ y₀ ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ, H.hyn y₀ φ = 0 ∧ H.hpn y₀ φ = 0 := by
    intro y₀ hy₀ φ
    obtain ⟨ψ, a₁, b₁, hψ_cd, hψ_mem, ha₁, hb₁, hy₀_ab, hψ_id⟩ := exists_clamped_subinterval hy₀
    obtain ⟨hfn, hhyn, hhpn, _, _, _⟩ :=
      H.isSmooth2D_clamped (ne_of_gt ha₀) hψ_cd hψ_mem
    have htauψ : (fun s t => H.tau a₀ (ψ s) t) = fun _ _ => (0 : ℝ) := by
      ext s t; exact htau0 (ψ s) (hψ_mem s) t
    have hq11ψ : (fun s t => H.q11 a₀ (ψ s) t) = fun _ _ => (0 : ℝ) := by
      ext s t; exact hq11_0 (ψ s) (hψ_mem s) t
    have hq12ψ : (fun s t => H.q12 a₀ (ψ s) t) = fun _ _ => (0 : ℝ) := by
      ext s t; exact hq12_0 (ψ s) (hψ_mem s) t
    have hpal := H.nhekPalatini2D_clamped_eq_zero ha₀ hlin hψ_cd hψ_mem ha₁ hb₁ hψ_id
    rw [htauψ, hq11ψ, hq12ψ] at hpal
    have h12 := hpal y₀ hy₀_ab φ 1 2
    have h13 := hpal y₀ hy₀_ab φ 1 3
    rw [nhekPalatini2D_tf_12 ha₀ n hfn hhyn hhpn hz0 hz0 hy₀ φ] at h12
    rw [nhekPalatini2D_tf_13 ha₀ n hfn hhyn hhpn hz0 hz0 hy₀ φ] at h13
    simp only [pderivY_zero, pderivPhi_zero, mul_zero, add_zero, sub_zero, zero_add] at h12 h13
    have h1p : y₀ ^ 2 + 1 ≠ 0 := by positivity
    have h1y : y₀ ^ 2 - 1 ≠ 0 := by nlinarith [hy₀.1, hy₀.2]
    have hnum12 := (div_eq_zero_iff.mp h12).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha2) h1y) h1p)
    have hmul12 : ((n : ℝ) * (2 * ((n : ℝ) + 1) * (y₀ ^ 2 - 1))) * H.hyn (ψ y₀) φ = 0 := by
      linarith
    have hhyn0 : H.hyn (ψ y₀) φ = 0 := (mul_eq_zero.mp hmul12).resolve_left
      (mul_ne_zero hn0 (mul_ne_zero (mul_ne_zero two_ne_zero hn1) h1y))
    have hnum13 := (div_eq_zero_iff.mp h13).resolve_right
      (mul_ne_zero (mul_ne_zero two_ne_zero ha2) (pow_ne_zero 2 h1p))
    have hmul13 : ((n : ℝ) * (((n : ℝ) + 1) * (y₀ ^ 2 + 1))) * H.hpn (ψ y₀) φ = 0 := by
      linarith
    have hhpn0 : H.hpn (ψ y₀) φ = 0 := (mul_eq_zero.mp hmul13).resolve_left
      (mul_ne_zero hn0 (mul_ne_zero hn1 h1p))
    rw [hψ_id y₀ hy₀_ab] at hhyn0 hhpn0
    exact ⟨hhyn0, hhpn0⟩
  have hfn_0 : ∀ y₀ ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ, H.fn y₀ φ = 0 := by
    intro y₀ hy₀ φ
    obtain ⟨ψ, a₁, b₁, hψ_cd, hψ_mem, ha₁, hb₁, hy₀_ab, hψ_id⟩ := exists_clamped_subinterval hy₀
    obtain ⟨hfn, _, _, _, _, _⟩ :=
      H.isSmooth2D_clamped (ne_of_gt ha₀) hψ_cd hψ_mem
    have hhynψ : (fun s t => H.hyn (ψ s) t) = fun _ _ => (0 : ℝ) := by
      ext s t; exact (hhyn_hpn_0 (ψ s) (hψ_mem s) t).1
    have hhpnψ : (fun s t => H.hpn (ψ s) t) = fun _ _ => (0 : ℝ) := by
      ext s t; exact (hhyn_hpn_0 (ψ s) (hψ_mem s) t).2
    have htauψ : (fun s t => H.tau a₀ (ψ s) t) = fun _ _ => (0 : ℝ) := by
      ext s t; exact htau0 (ψ s) (hψ_mem s) t
    have hq11ψ : (fun s t => H.q11 a₀ (ψ s) t) = fun _ _ => (0 : ℝ) := by
      ext s t; exact hq11_0 (ψ s) (hψ_mem s) t
    have hq12ψ : (fun s t => H.q12 a₀ (ψ s) t) = fun _ _ => (0 : ℝ) := by
      ext s t; exact hq12_0 (ψ s) (hψ_mem s) t
    have hpal := H.nhekPalatini2D_clamped_eq_zero ha₀ hlin hψ_cd hψ_mem ha₁ hb₁ hψ_id
    rw [hhynψ, hhpnψ, htauψ, hq11ψ, hq12ψ] at hpal
    have h01 := hpal y₀ hy₀_ab φ 0 1
    rw [nhekPalatini2D_pureFn_01 ha₀ n hfn hy₀ φ] at h01
    have h1p : y₀ ^ 2 + 1 ≠ 0 := by positivity
    have hnum01 := (div_eq_zero_iff.mp h01).resolve_right
      (mul_ne_zero (mul_ne_zero two_ne_zero ha2) h1p)
    have hmul01 : (((n : ℝ) + 1) * ((n : ℝ) + 2)) * H.fn (ψ y₀) φ = 0 := by linarith
    have hfn0 : H.fn (ψ y₀) φ = 0 := (mul_eq_zero.mp hmul01).resolve_left (mul_ne_zero hn1 hn2)
    rwa [hψ_id y₀ hy₀_ab] at hfn0
  refine H.eq_zero_of_cyl_eq_zero fun x hx => ?_
  have hy : x 2 ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hx
  rw [H.cyl_eq_nhekTransversePert4 (ne_of_gt ha₀) hx]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nhekTransversePert4, hfn_0 (x 2) hy (x 3), (hhyn_hpn_0 (x 2) hy (x 3)).1,
      (hhyn_hpn_0 (x 2) hy (x 3)).2, htau0 (x 2) hy (x 3), hq11_0 (x 2) hy (x 3),
      hq12_0 (x 2) hy (x 3)]

/-- Smooth polar lift of `(H.cyl 2 2 / g_yy, H.cyl 3 3 / g_φφ, q11, q12, w1, w2)` to
`((X, Y), φ) ∈ (ℝ × ℝ) × ℝ` on chart `b : Bool`. -/
private def polarQ11 {n : ℕ} (H : SmoothS2TransversePert4 n) (b : Bool) (a₀ : ℝ)
    (p : (ℝ × ℝ) × ℝ) : ℝ :=
  let Xc := p.1.1
  let Yc := p.1.2
  let φ := p.2
  let r2 := Xc ^ 2 + Yc ^ 2
  let yb := stereoY b Xc Yc
  let z := mkVec4 0 1 Xc Yc
  let gyyQ := ((1 + r2) / 2) ^ 2 / (a₀ ^ 2 * (1 + yb ^ 2)) *
    ((Real.cos φ) ^ 2 * H.chart b z 2 2 +
     Real.cos φ * Real.sin φ * (H.chart b z 2 3 + H.chart b z 3 2) +
     (Real.sin φ) ^ 2 * H.chart b z 3 3)
  let gppQ := ((1 + r2) / 2) ^ 2 * (1 + yb ^ 2) / (4 * a₀ ^ 2) *
    ((Real.sin φ) ^ 2 * H.chart b z 2 2 -
     Real.cos φ * Real.sin φ * (H.chart b z 2 3 + H.chart b z 3 2) +
     (Real.cos φ) ^ 2 * H.chart b z 3 3)
  (gyyQ - gppQ) / 2

private def polarQ12 {n : ℕ} (H : SmoothS2TransversePert4 n) (b : Bool) (a₀ : ℝ)
    (p : (ℝ × ℝ) × ℝ) : ℝ :=
  let Xc := p.1.1
  let Yc := p.1.2
  let φ := p.2
  let r2 := Xc ^ 2 + Yc ^ 2
  let z := mkVec4 0 1 Xc Yc
  (-poleSign b) * ((1 + r2) / 2) ^ 2 / (2 * a₀ ^ 2) *
    ((Real.cos φ) ^ 2 * H.chart b z 2 3 - (Real.sin φ) ^ 2 * H.chart b z 3 2 +
     Real.cos φ * Real.sin φ * (H.chart b z 3 3 - H.chart b z 2 2))

private def polarW1 {n : ℕ} (H : SmoothS2TransversePert4 n) (b : Bool) (a₀ : ℝ)
    (p : (ℝ × ℝ) × ℝ) : ℝ :=
  let yb := stereoY b p.1.1 p.1.2
  ((1 - yb ^ 2) * H.polarQ11 b a₀ p + 2 * yb * H.polarQ12 b a₀ p) / (1 + yb ^ 2)

private def polarW2 {n : ℕ} (H : SmoothS2TransversePert4 n) (b : Bool) (a₀ : ℝ)
    (p : (ℝ × ℝ) × ℝ) : ℝ :=
  let yb := stereoY b p.1.1 p.1.2
  (-2 * yb * H.polarQ11 b a₀ p + (1 - yb ^ 2) * H.polarQ12 b a₀ p) / (1 + yb ^ 2)

private lemma contDiff_polarChartEntry {n : ℕ} (H : SmoothS2TransversePert4 n)
    (b : Bool) (i j : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × ℝ => H.chart b (mkVec4 0 1 p.1.1 p.1.2) i j) := by
  let emb : (ℝ × ℝ) × ℝ → Vec4 := fun p =>
    basisVec4 1 + p.1.1 • basisVec4 2 + p.1.2 • basisVec4 3
  have cX : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × ℝ => p.1.1) :=
    contDiff_fst.comp contDiff_fst
  have cY : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × ℝ => p.1.2) :=
    contDiff_snd.comp contDiff_fst
  have heq : (fun p : (ℝ × ℝ) × ℝ => H.chart b (mkVec4 0 1 p.1.1 p.1.2) i j) =
      (fun z => H.chart b z i j) ∘ emb := by
    ext p; dsimp [Function.comp_apply]
    congr 1; ext k; fin_cases k <;> simp [emb, basisVec4_apply]
  rw [heq]
  exact (H.smooth b i j).comp
    ((contDiff_const.add (cX.smul contDiff_const)).add (cY.smul contDiff_const))

private lemma contDiff_polarStereoY (b : Bool) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × ℝ => stereoY b p.1.1 p.1.2) := by
  have cX : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × ℝ => p.1.1) :=
    contDiff_fst.comp contDiff_fst
  have cY : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × ℝ => p.1.2) :=
    contDiff_snd.comp contDiff_fst
  have cr2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × ℝ => p.1.1 ^ 2 + p.1.2 ^ 2) :=
    (cX.pow 2).add (cY.pow 2)
  exact (contDiff_const.mul (contDiff_const.sub cr2)).div
    (contDiff_const.add cr2) fun p => one_add_sq_add_sq_ne_zero p.1.1 p.1.2

private lemma contDiff_polarQ11 {n : ℕ} (H : SmoothS2TransversePert4 n) (b : Bool)
    {a₀ : ℝ} (ha₀ : a₀ ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (H.polarQ11 b a₀) := by
  have ha2 : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 ha₀
  have h1pyb_ne : ∀ p : (ℝ × ℝ) × ℝ, 1 + (stereoY b p.1.1 p.1.2) ^ 2 ≠ 0 := fun _ => by positivity
  have ha1pyb_ne : ∀ p : (ℝ × ℝ) × ℝ, a₀ ^ 2 * (1 + (stereoY b p.1.1 p.1.2) ^ 2) ≠ 0 :=
    fun p => mul_ne_zero ha2 (h1pyb_ne p)
  have cX : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × ℝ => p.1.1) :=
    contDiff_fst.comp contDiff_fst
  have cY : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × ℝ => p.1.2) :=
    contDiff_snd.comp contDiff_fst
  have cPhi : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × ℝ => p.2) := contDiff_snd
  have cCos : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × ℝ => Real.cos p.2) :=
    Real.contDiff_cos.comp cPhi
  have cSin : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × ℝ => Real.sin p.2) :=
    Real.contDiff_sin.comp cPhi
  have cr2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × ℝ => p.1.1 ^ 2 + p.1.2 ^ 2) :=
    (cX.pow 2).add (cY.pow 2)
  have cyb := contDiff_polarStereoY b
  have c1pr2_sq : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × ℝ => ((1 + (p.1.1 ^ 2 + p.1.2 ^ 2)) / 2) ^ 2) :=
    ((contDiff_const.add cr2).div_const 2).pow 2
  have c22 := H.contDiff_polarChartEntry b 2 2
  have c23_32 := (H.contDiff_polarChartEntry b 2 3).add (H.contDiff_polarChartEntry b 3 2)
  have c33 := H.contDiff_polarChartEntry b 3 3
  have c1pyb : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × ℝ => 1 + (stereoY b p.1.1 p.1.2) ^ 2) :=
    contDiff_const.add (cyb.pow 2)
  have cGyyQ := (c1pr2_sq.div (contDiff_const.mul c1pyb) ha1pyb_ne).mul
    ((((cCos.pow 2).mul c22).add ((cCos.mul cSin).mul c23_32)).add ((cSin.pow 2).mul c33))
  have cGppQ := ((c1pr2_sq.mul c1pyb).div_const (4 * a₀ ^ 2)).mul
    ((((cSin.pow 2).mul c22).sub ((cCos.mul cSin).mul c23_32)).add ((cCos.pow 2).mul c33))
  exact (cGyyQ.sub cGppQ).div_const 2

private lemma contDiff_polarQ12 {n : ℕ} (H : SmoothS2TransversePert4 n) (b : Bool) (a₀ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (H.polarQ12 b a₀) := by
  have cX : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × ℝ => p.1.1) :=
    contDiff_fst.comp contDiff_fst
  have cY : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × ℝ => p.1.2) :=
    contDiff_snd.comp contDiff_fst
  have cPhi : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × ℝ => p.2) := contDiff_snd
  have cCos : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × ℝ => Real.cos p.2) :=
    Real.contDiff_cos.comp cPhi
  have cSin : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × ℝ => Real.sin p.2) :=
    Real.contDiff_sin.comp cPhi
  have cr2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × ℝ => p.1.1 ^ 2 + p.1.2 ^ 2) :=
    (cX.pow 2).add (cY.pow 2)
  have c1pr2_sq : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × ℝ => ((1 + (p.1.1 ^ 2 + p.1.2 ^ 2)) / 2) ^ 2) :=
    ((contDiff_const.add cr2).div_const 2).pow 2
  exact ((contDiff_const.mul c1pr2_sq).div_const (2 * a₀ ^ 2)).mul
    ((((cCos.pow 2).mul (H.contDiff_polarChartEntry b 2 3)).sub
      ((cSin.pow 2).mul (H.contDiff_polarChartEntry b 3 2))).add
      ((cCos.mul cSin).mul
        ((H.contDiff_polarChartEntry b 3 3).sub (H.contDiff_polarChartEntry b 2 2))))

private lemma contDiff_polarW1_W2 {n : ℕ} (H : SmoothS2TransversePert4 n) (b : Bool)
    {a₀ : ℝ} (ha₀ : a₀ ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (H.polarW1 b a₀) ∧ ContDiff ℝ (⊤ : ℕ∞) (H.polarW2 b a₀) := by
  have h1pyb_ne : ∀ p : (ℝ × ℝ) × ℝ, 1 + (stereoY b p.1.1 p.1.2) ^ 2 ≠ 0 := fun _ => by positivity
  have cyb := contDiff_polarStereoY b
  have c1myb : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × ℝ => 1 - (stereoY b p.1.1 p.1.2) ^ 2) :=
    contDiff_const.sub (cyb.pow 2)
  have c1pyb : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × ℝ => 1 + (stereoY b p.1.1 p.1.2) ^ 2) :=
    contDiff_const.add (cyb.pow 2)
  have cQ11 := H.contDiff_polarQ11 b ha₀
  have cQ12 := H.contDiff_polarQ12 b a₀
  exact ⟨((c1myb.mul cQ11).add ((contDiff_const.mul cyb).mul cQ12)).div c1pyb h1pyb_ne,
    (((contDiff_const.mul cyb).mul cQ11).add (c1myb.mul cQ12)).div c1pyb h1pyb_ne⟩

/-- On `(-1, 1) × ℝ`, `(H.w1 a₀, H.w2 a₀)` agrees identically with `(H.polarW1 b a₀, H.polarW2 b a₀)`
evaluated at `((ρ_b(y) cos φ, ρ_b(y) sin φ), φ)`. -/
private lemma w1_w2_eq_polar {n : ℕ} (H : SmoothS2TransversePert4 n) (b : Bool)
    {a₀ : ℝ} (ha₀ : a₀ ≠ 0) {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) :
    let ε := poleSign b
    let ρ := Real.sqrt ((1 - ε * y) / (1 + ε * y))
    H.w1 a₀ y φ = H.polarW1 b a₀ ((ρ * Real.cos φ, ρ * Real.sin φ), φ) ∧
    H.w2 a₀ y φ = H.polarW2 b a₀ ((ρ * Real.cos φ, ρ * Real.sin φ), φ) := by
  dsimp only
  set ε := poleSign b
  have h1my : 0 < 1 - ε * y := by dsimp [ε, poleSign]; cases b <;> simp <;> linarith [hy.1, hy.2]
  have h1py : 0 < 1 + ε * y := by dsimp [ε, poleSign]; cases b <;> simp <;> linarith [hy.1, hy.2]
  have hq_pos : 0 < (1 - ε * y) / (1 + ε * y) := div_pos h1my h1py
  set ρ := Real.sqrt ((1 - ε * y) / (1 + ε * y))
  have hρ_ne : ρ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq_pos)
  have hρ_sq : ρ ^ 2 = (1 - ε * y) / (1 + ε * y) := Real.sq_sqrt (le_of_lt hq_pos)
  have hε_sq : ε ^ 2 = 1 := poleSign_sq b
  set Xc := ρ * Real.cos φ
  set Yc := ρ * Real.sin φ
  have hXY_sq : Xc ^ 2 + Yc ^ 2 = (1 - ε * y) / (1 + ε * y) := by
    dsimp [Xc, Yc]
    calc (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2
        = ρ ^ 2 * ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) := by ring
      _ = (1 - ε * y) / (1 + ε * y) := by rw [Real.cos_sq_add_sin_sq, mul_one, hρ_sq]
  have hyb_eq : stereoY b Xc Yc = y := by
    have h1my_pos_b : 1 - y ≠ 0 := by linarith [hy.2]
    have h1py_pos_b : 1 + y ≠ 0 := by linarith [hy.1]
    unfold stereoY
    change ε * (1 - (Xc ^ 2 + Yc ^ 2)) / (1 + (Xc ^ 2 + Yc ^ 2)) = y
    rw [hXY_sq]
    cases b <;>
    · dsimp [ε, poleSign]
      simp only [one_mul, neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add]
      have hd1 : 1 + (1 - y) / (1 + y) ≠ 0 := by
        intro h0
        have hmul := congr_arg (fun t => t * (1 + y)) h0
        simp only [add_mul, one_mul, div_mul_cancel₀ _ h1py_pos_b, zero_mul] at hmul
        linarith
      have hd2 : 1 + (1 + y) / (1 - y) ≠ 0 := by
        intro h0
        have hmul := congr_arg (fun t => t * (1 - y)) h0
        simp only [add_mul, one_mul, div_mul_cancel₀ _ h1my_pos_b, zero_mul] at hmul
        linarith
      apply sub_eq_zero.mp
      field_simp [h1my_pos_b, h1py_pos_b, hd1, hd2]
      ring
  have hhalf_eq : (1 + (Xc ^ 2 + Yc ^ 2)) / 2 = 1 / (1 + ε * y) := by
    rw [hXY_sq]
    have h1py_ne : 1 + ε * y ≠ 0 := ne_of_gt h1py
    field_simp [h1py_ne]; ring
  let x₁ := mkVec4 0 1 y φ
  have hx₁_dom : x₁ ∈ nhekDomain4 := by
    change |x₁ 2| < 1; simp [x₁, abs_lt, hy.1, hy.2]
  have hx₁_lt : |x₁ 2| < 1 := hx₁_dom
  have hΦ_x1 : cylToStereo4 b x₁ = mkVec4 0 1 Xc Yc := by
    ext i; fin_cases i <;> simp [cylToStereo4, x₁, Xc, Yc, ρ, ε]
  have h22_33_23 :
      H.cyl x₁ 2 2 =
        (-ε / ((1 + ε * y) ^ 2 * ρ)) ^ 2 *
          ((Real.cos φ) ^ 2 * H.chart b (mkVec4 0 1 Xc Yc) 2 2 +
           Real.cos φ * Real.sin φ *
             (H.chart b (mkVec4 0 1 Xc Yc) 2 3 + H.chart b (mkVec4 0 1 Xc Yc) 3 2) +
           (Real.sin φ) ^ 2 * H.chart b (mkVec4 0 1 Xc Yc) 3 3) ∧
      H.cyl x₁ 3 3 =
        ρ ^ 2 *
          ((Real.sin φ) ^ 2 * H.chart b (mkVec4 0 1 Xc Yc) 2 2 -
           Real.cos φ * Real.sin φ *
             (H.chart b (mkVec4 0 1 Xc Yc) 2 3 + H.chart b (mkVec4 0 1 Xc Yc) 3 2) +
           (Real.cos φ) ^ 2 * H.chart b (mkVec4 0 1 Xc Yc) 3 3) ∧
      H.cyl x₁ 2 3 =
        (-ε / ((1 + ε * y) ^ 2 * ρ)) * ρ *
          ((Real.cos φ) ^ 2 * H.chart b (mkVec4 0 1 Xc Yc) 2 3 -
           (Real.sin φ) ^ 2 * H.chart b (mkVec4 0 1 Xc Yc) 3 2 +
           Real.cos φ * Real.sin φ *
             (H.chart b (mkVec4 0 1 Xc Yc) 3 3 - H.chart b (mkVec4 0 1 Xc Yc) 2 2)) := by
    rw [H.cyl_eq_pullback_chart b hx₁_dom]
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [pullbackSym2_4_apply, jacobianMat4_cylToStereo4 b hx₁_lt, hΦ_x1]
      simp only [Fin.sum_univ_four, Fin.isValue, x₁, mkVec4_two, mkVec4_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        zero_mul, zero_add]
      dsimp only [ρ, ε]; ring
  have hdr_sq : (-ε / ((1 + ε * y) ^ 2 * ρ)) ^ 2 = 1 / ((1 + ε * y) ^ 3 * (1 - ε * y)) := by
    have h1 : (-ε / ((1 + ε * y) ^ 2 * ρ)) ^ 2 = ε ^ 2 / ((1 + ε * y) ^ 4 * ρ ^ 2) := by
      field_simp [ne_of_gt h1py, hρ_ne]
    rw [h1, hε_sq, hρ_sq]
    field_simp [ne_of_gt h1py, ne_of_gt h1my]
  have hdr_mul : (-ε / ((1 + ε * y) ^ 2 * ρ)) * ρ = -ε / (1 + ε * y) ^ 2 := by
    field_simp [ne_of_gt h1py, hρ_ne]
  have h1my2_fac : 1 - y ^ 2 = (1 - ε * y) * (1 + ε * y) := by
    cases b <;> (dsimp [ε, poleSign]; ring)
  have ha2 : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 ha₀
  have h1p : 1 + y ^ 2 ≠ 0 := by positivity
  have h1py_ne : 1 + ε * y ≠ 0 := ne_of_gt h1py
  have h1my_ne : 1 - ε * y ≠ 0 := ne_of_gt h1my
  have hq11_eq : H.q11 a₀ y φ = H.polarQ11 b a₀ ((Xc, Yc), φ) := by
    unfold q11 polarQ11 extKerrGyy extKerrGpp
    dsimp only
    change (H.cyl x₁ 2 2 / (a₀ ^ 2 * (1 + y ^ 2) / (1 - y ^ 2)) -
        H.cyl x₁ 3 3 / (4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2))) / 2 = _
    rw [hyb_eq, hhalf_eq, h22_33_23.1, h22_33_23.2.1, hdr_sq, hρ_sq, h1my2_fac]
    apply sub_eq_zero.mp
    field_simp [ha2, h1p, h1py_ne, h1my_ne]; ring
  have hq12_eq : H.q12 a₀ y φ = H.polarQ12 b a₀ ((Xc, Yc), φ) := by
    unfold q12 polarQ12
    dsimp only
    change H.cyl x₁ 2 3 / (2 * a₀ ^ 2) = _
    rw [hhalf_eq, h22_33_23.2.2, hdr_mul]
    change (-ε / (1 + ε * y) ^ 2 * _) / (2 * a₀ ^ 2) =
      (-ε) * (1 / (1 + ε * y)) ^ 2 / (2 * a₀ ^ 2) * _
    apply sub_eq_zero.mp
    field_simp [ha2, h1py_ne]; try ring
  unfold w1 w2 polarW1 polarW2 nhekSpin2RotW1 nhekSpin2RotW2
  dsimp only
  rw [hyb_eq, hq11_eq, hq12_eq]
  exact ⟨rfl, rfl⟩

/-- Derivative of `ρ_b(y) = √((1 - ε y) / (1 + ε y))` on `(-1, 1)`. -/
private lemma hasDerivAt_polarRho (b : Bool) {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    let ε := poleSign b
    let ρ := Real.sqrt ((1 - ε * y) / (1 + ε * y))
    HasDerivAt (fun s => Real.sqrt ((1 - ε * s) / (1 + ε * s)))
      (-ε / ((1 + ε * y) ^ 2 * ρ)) y := by
  dsimp only
  set ε := poleSign b
  have h1my : 0 < 1 - ε * y := by dsimp [ε, poleSign]; cases b <;> simp <;> linarith [hy.1, hy.2]
  have h1py : 0 < 1 + ε * y := by dsimp [ε, poleSign]; cases b <;> simp <;> linarith [hy.1, hy.2]
  have hq_pos : 0 < (1 - ε * y) / (1 + ε * y) := div_pos h1my h1py
  have hn1 : HasDerivAt (fun s : ℝ => 1 - ε * s) (-ε) y :=
    ((hasDerivAt_const y (1 : ℝ)).fun_sub ((hasDerivAt_id y).const_mul ε)).congr_deriv (by ring)
  have hd1 : HasDerivAt (fun s : ℝ => 1 + ε * s) ε y :=
    ((hasDerivAt_const y (1 : ℝ)).fun_add ((hasDerivAt_id y).const_mul ε)).congr_deriv (by ring)
  have hq_hd : HasDerivAt (fun s : ℝ => (1 - ε * s) / (1 + ε * s))
      (-2 * ε / (1 + ε * y) ^ 2) y := by
    convert hn1.div hd1 (ne_of_gt h1py) using 1
    field_simp [ne_of_gt h1py]; ring
  have hsq := hq_hd.sqrt (ne_of_gt hq_pos)
  refine hsq.congr_deriv ?_
  have hρ_ne : Real.sqrt ((1 - ε * y) / (1 + ε * y)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hq_pos)
  apply sub_eq_zero.mp
  field_simp [ne_of_gt h1py, hρ_ne]; ring

/-- Compact-disk polar hemisphere bounds: any `w(y, φ)` represented on `(-1, 1) × ℝ` by a smooth
polar function `PW : (ℝ × ℝ) × ℝ → ℝ` on chart `b` satisfies uniform bounds
`|w| ≤ C`, `|∂_φ w| ≤ 3 C`, and `|(1 - y²) ∂_y w| ≤ 2 C ρ_b(y)` on `{0 ≤ ε y} × [0, 2π]`. -/
private lemma polar_hemisphere_bounds (b : Bool) {w : ℝ → ℝ → ℝ} {PW : (ℝ × ℝ) × ℝ → ℝ}
    (hPW : ContDiff ℝ (⊤ : ℕ∞) PW)
    (hw_eq : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      w y φ = PW ((Real.sqrt ((1 - poleSign b * y) / (1 + poleSign b * y)) * Real.cos φ,
                   Real.sqrt ((1 - poleSign b * y) / (1 + poleSign b * y)) * Real.sin φ), φ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Ioo (-1 : ℝ) 1, 0 ≤ poleSign b * y →
      ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
        |w y φ| ≤ C ∧
        |pderivPhi w y φ| ≤ 3 * C ∧
        |(1 - y ^ 2) * pderivY w y φ| ≤
          2 * C * Real.sqrt ((1 - poleSign b * y) / (1 + poleSign b * y)) := by
  let eX : (ℝ × ℝ) × ℝ := ((1, 0), 0)
  let eY : (ℝ × ℝ) × ℝ := ((0, 1), 0)
  let eP : (ℝ × ℝ) × ℝ := ((0, 0), 1)
  let DX : (ℝ × ℝ) × ℝ → ℝ := fun q => fderiv ℝ PW q eX
  let DY : (ℝ × ℝ) × ℝ → ℝ := fun q => fderiv ℝ PW q eY
  let DP : (ℝ × ℝ) × ℝ → ℝ := fun q => fderiv ℝ PW q eP
  have hfd_cont : Continuous (fderiv ℝ PW) :=
    hPW.continuous_fderiv (by simp)
  have hDX_cont : Continuous DX := (ContinuousLinearMap.apply ℝ ℝ eX).continuous.comp hfd_cont
  have hDY_cont : Continuous DY := (ContinuousLinearMap.apply ℝ ℝ eY).continuous.comp hfd_cont
  have hDP_cont : Continuous DP := (ContinuousLinearMap.apply ℝ ℝ eP).continuous.comp hfd_cont
  let K : Set ((ℝ × ℝ) × ℝ) := Metric.closedBall (0 : ℝ × ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)
  have hK_comp : IsCompact K := (isCompact_closedBall (0 : ℝ × ℝ) 1).prod isCompact_Icc
  obtain ⟨C₀, hC₀⟩ := hK_comp.exists_bound_of_continuousOn hPW.continuous.continuousOn
  obtain ⟨CX, hCX⟩ := hK_comp.exists_bound_of_continuousOn hDX_cont.continuousOn
  obtain ⟨CY, hCY⟩ := hK_comp.exists_bound_of_continuousOn hDY_cont.continuousOn
  obtain ⟨CP, hCP⟩ := hK_comp.exists_bound_of_continuousOn hDP_cont.continuousOn
  let C : ℝ := max 0 (max (max C₀ CX) (max CY CP))
  refine ⟨C, le_max_left _ _, ?_⟩
  intro y hy hεy φ hφ
  set ε := poleSign b
  have hε_sq : ε ^ 2 = 1 := poleSign_sq b
  have h1my : 0 < 1 - ε * y := by dsimp [ε, poleSign]; cases b <;> simp <;> linarith [hy.1, hy.2]
  have h1py : 0 < 1 + ε * y := by dsimp [ε, poleSign]; cases b <;> simp <;> linarith [hy.1, hy.2]
  have hq_pos : 0 < (1 - ε * y) / (1 + ε * y) := div_pos h1my h1py
  have hq_le1 : (1 - ε * y) / (1 + ε * y) ≤ 1 :=
    (div_le_one h1py).mpr (by linarith)
  set ρ := Real.sqrt ((1 - ε * y) / (1 + ε * y))
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hq_pos
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
  have hρ_le1 : ρ ≤ 1 := by
    calc ρ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hq_le1
      _ = 1 := Real.sqrt_one
  have hρ_sq : ρ ^ 2 = (1 - ε * y) / (1 + ε * y) := Real.sq_sqrt (le_of_lt hq_pos)
  let q : (ℝ × ℝ) × ℝ := ((ρ * Real.cos φ, ρ * Real.sin φ), φ)
  have hq_K : q ∈ K := by
    refine ⟨?_, hφ⟩
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
    dsimp only [q]
    simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero, abs_mul,
      abs_of_pos hρ_pos]
    exact ⟨calc ρ * |Real.cos φ| ≤ 1 * 1 :=
            mul_le_mul hρ_le1 (Real.abs_cos_le_one φ) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1,
      calc ρ * |Real.sin φ| ≤ 1 * 1 :=
            mul_le_mul hρ_le1 (Real.abs_sin_le_one φ) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1⟩
  have hb0 : |PW q| ≤ C := le_trans (by simpa [Real.norm_eq_abs] using hC₀ q hq_K)
    (le_trans (le_trans (le_max_left C₀ CX) (le_max_left _ _)) (le_max_right 0 _))
  have hbX : |DX q| ≤ C := le_trans (by simpa [Real.norm_eq_abs] using hCX q hq_K)
    (le_trans (le_trans (le_max_right C₀ CX) (le_max_left _ _)) (le_max_right 0 _))
  have hbY : |DY q| ≤ C := le_trans (by simpa [Real.norm_eq_abs] using hCY q hq_K)
    (le_trans (le_trans (le_max_left CY CP) (le_max_right _ _)) (le_max_right 0 _))
  have hbP : |DP q| ≤ C := le_trans (by simpa [Real.norm_eq_abs] using hCP q hq_K)
    (le_trans (le_trans (le_max_right CY CP) (le_max_right _ _)) (le_max_right 0 _))
  have hPW_diff : DifferentiableAt ℝ PW q := hPW.contDiffAt.differentiableAt (by simp)
  have hL_decomp : ∀ a b c : ℝ,
      fderiv ℝ PW q ((a, b), c) = a * DX q + b * DY q + c * DP q := by
    intro a b c
    have hv : ((a, b), c) = a • eX + b • eY + c • eP := by
      dsimp [eX, eY, eP]; ext <;> simp
    rw [hv, map_add, map_add, map_smul, map_smul, map_smul]
    simp [DX, DY, DP, smul_eq_mul]
  -- 1. Value bound:
  have hbound0 : |w y φ| ≤ C := by rw [hw_eq y hy φ]; exact hb0
  -- 2. Azimuthal derivative bound:
  have hbound_phi : |pderivPhi w y φ| ≤ 3 * C := by
    unfold pderivPhi
    have hfn_eq : (fun s => w y s) = fun s => PW ((ρ * Real.cos s, ρ * Real.sin s), s) :=
      funext fun s => hw_eq y hy s
    rw [hfn_eq]
    have hcurve : HasDerivAt (fun s : ℝ => ((ρ * Real.cos s, ρ * Real.sin s), s))
        ((-ρ * Real.sin φ, ρ * Real.cos φ), 1) φ :=
      ((((Real.hasDerivAt_cos φ).const_mul ρ).congr_deriv (by ring)).prodMk
        ((Real.hasDerivAt_sin φ).const_mul ρ)).prodMk (hasDerivAt_id' φ)
    have hcomp := HasFDerivAt.comp_hasDerivAt
      (f := fun s : ℝ => ((ρ * Real.cos s, ρ * Real.sin s), s)) φ hPW_diff.hasFDerivAt hcurve
    have hd_eq : deriv (fun s => PW ((ρ * Real.cos s, ρ * Real.sin s), s)) φ =
        fderiv ℝ PW q ((-ρ * Real.sin φ, ρ * Real.cos φ), 1) := hcomp.deriv
    rw [hd_eq, hL_decomp]
    have h1 : |-ρ * Real.sin φ| ≤ 1 := by
      rw [abs_mul, abs_neg, abs_of_pos hρ_pos]
      calc ρ * |Real.sin φ| ≤ 1 * 1 :=
            mul_le_mul hρ_le1 (Real.abs_sin_le_one φ) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have h2 : |ρ * Real.cos φ| ≤ 1 := by
      rw [abs_mul, abs_of_pos hρ_pos]
      calc ρ * |Real.cos φ| ≤ 1 * 1 :=
            mul_le_mul hρ_le1 (Real.abs_cos_le_one φ) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have ht1 := abs_add_le ((-ρ * Real.sin φ) * DX q + (ρ * Real.cos φ) * DY q) (1 * DP q)
    have ht2 := abs_add_le ((-ρ * Real.sin φ) * DX q) ((ρ * Real.cos φ) * DY q)
    rw [one_mul] at ht1 ⊢
    rw [abs_mul (-ρ * Real.sin φ) (DX q), abs_mul (ρ * Real.cos φ) (DY q)] at ht2
    have hm1 : |-ρ * Real.sin φ| * |DX q| ≤ 1 * C :=
      mul_le_mul h1 hbX (abs_nonneg _) zero_le_one
    have hm2 : |ρ * Real.cos φ| * |DY q| ≤ 1 * C :=
      mul_le_mul h2 hbY (abs_nonneg _) zero_le_one
    linarith
  -- 3. Weighted `y`-derivative bound:
  have hbound_y : |(1 - y ^ 2) * pderivY w y φ| ≤ 2 * C * ρ := by
    unfold pderivY
    have hev : (fun s => w s φ) =ᶠ[𝓝 y]
        fun s => PW ((Real.sqrt ((1 - ε * s) / (1 + ε * s)) * Real.cos φ,
                      Real.sqrt ((1 - ε * s) / (1 + ε * s)) * Real.sin φ), φ) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with s hs using hw_eq s hs φ
    rw [hev.deriv_eq]
    set drho := -ε / ((1 + ε * y) ^ 2 * ρ)
    have hrho_hd : HasDerivAt (fun s => Real.sqrt ((1 - ε * s) / (1 + ε * s))) drho y :=
      hasDerivAt_polarRho b hy
    have hcurve : HasDerivAt
        (fun s : ℝ => ((Real.sqrt ((1 - ε * s) / (1 + ε * s)) * Real.cos φ,
                        Real.sqrt ((1 - ε * s) / (1 + ε * s)) * Real.sin φ), φ))
        ((drho * Real.cos φ, drho * Real.sin φ), 0) y :=
      ((hrho_hd.mul_const (Real.cos φ)).prodMk (hrho_hd.mul_const (Real.sin φ))).prodMk
        (hasDerivAt_const y φ)
    have hPW_y : HasFDerivAt PW (fderiv ℝ PW q)
        ((fun s : ℝ => ((Real.sqrt ((1 - ε * s) / (1 + ε * s)) * Real.cos φ,
                         Real.sqrt ((1 - ε * s) / (1 + ε * s)) * Real.sin φ), φ)) y) :=
      hPW_diff.hasFDerivAt
    have hcomp := hPW_y.comp_hasDerivAt y hcurve
    have hd_eq : deriv (fun s => PW ((Real.sqrt ((1 - ε * s) / (1 + ε * s)) * Real.cos φ,
                                      Real.sqrt ((1 - ε * s) / (1 + ε * s)) * Real.sin φ), φ)) y =
        fderiv ℝ PW q ((drho * Real.cos φ, drho * Real.sin φ), 0) := hcomp.deriv
    rw [hd_eq, hL_decomp]
    have hdr_id : (1 - y ^ 2) * drho = -ε * ρ := by
      have hfac : 1 - y ^ 2 = (1 - ε * y) * (1 + ε * y) := by
        cases b <;> (dsimp [ε, poleSign]; ring)
      dsimp [drho]
      rw [hfac]
      have h1 : (1 - ε * y) * (1 + ε * y) * (-ε / ((1 + ε * y) ^ 2 * ρ)) =
          -ε * ((1 - ε * y) / (1 + ε * y)) / ρ := by
        apply sub_eq_zero.mp
        field_simp [ne_of_gt h1py, hρ_ne]; ring
      rw [h1, ← hρ_sq]
      apply sub_eq_zero.mp
      field_simp [hρ_ne]; ring
    have hrew : (1 - y ^ 2) * (drho * Real.cos φ * DX q + drho * Real.sin φ * DY q + 0 * DP q) =
        ((-ε * Real.cos φ) * DX q + (-ε * Real.sin φ) * DY q) * ρ := by
      calc (1 - y ^ 2) * (drho * Real.cos φ * DX q + drho * Real.sin φ * DY q + 0 * DP q)
          = ((1 - y ^ 2) * drho) * Real.cos φ * DX q +
            ((1 - y ^ 2) * drho) * Real.sin φ * DY q := by ring
        _ = ((-ε * Real.cos φ) * DX q + (-ε * Real.sin φ) * DY q) * ρ := by rw [hdr_id]; ring
    rw [hrew, abs_mul, abs_of_pos hρ_pos]
    have hε_abs : |ε| = 1 := by dsimp [ε, poleSign]; cases b <;> simp
    have hc1 : |-ε * Real.cos φ| ≤ 1 := by
      rw [abs_mul, abs_neg, hε_abs, one_mul]; exact Real.abs_cos_le_one φ
    have hs1 : |-ε * Real.sin φ| ≤ 1 := by
      rw [abs_mul, abs_neg, hε_abs, one_mul]; exact Real.abs_sin_le_one φ
    have ht := abs_add_le ((-ε * Real.cos φ) * DX q) ((-ε * Real.sin φ) * DY q)
    rw [abs_mul (-ε * Real.cos φ) (DX q), abs_mul (-ε * Real.sin φ) (DY q)] at ht
    have hm1 : |-ε * Real.cos φ| * |DX q| ≤ 1 * C :=
      mul_le_mul hc1 hbX (abs_nonneg _) zero_le_one
    have hm2 : |-ε * Real.sin φ| * |DY q| ≤ 1 * C :=
      mul_le_mul hs1 hbY (abs_nonneg _) zero_le_one
    have hsum_le : |(-ε * Real.cos φ) * DX q + (-ε * Real.sin φ) * DY q| ≤ 2 * C := by linarith
    exact mul_le_mul_of_nonneg_right hsum_le (le_of_lt hρ_pos)
  exact ⟨hbound0, hbound_phi, hbound_y⟩

/-- A monotone function on `(-1, 1)` tending to `0` at both endpoints `-1⁺` and `1⁻` vanishes
identically on `(-1, 1)`. -/
private lemma eq_zero_on_Ioo_of_monotoneOn_tendsto_zero {g : ℝ → ℝ}
    (hmono : MonotoneOn g (Ioo (-1 : ℝ) 1))
    (hlim_l : Tendsto g (𝓝[>] (-1 : ℝ)) (𝓝 0))
    (hlim_r : Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 0)) :
    ∀ y ∈ Ioo (-1 : ℝ) 1, g y = 0 := by
  intro y hy
  have hnb_l : (𝓝[>] (-1 : ℝ)).NeBot := nhdsWithin_Ioi_neBot (le_refl (-1 : ℝ))
  have hnb_r : (𝓝[<] (1 : ℝ)).NeBot := nhdsWithin_Iio_neBot (le_refl (1 : ℝ))

  have hev_l' : ∀ᶠ s in 𝓝[>] (-1 : ℝ), g s ≤ g y := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds hy.1] with s hs_lt hs_gt
    exact hmono ⟨hs_gt, lt_trans hs_lt hy.2⟩ hy (le_of_lt hs_lt)
  have hev_r' : ∀ᶠ s in 𝓝[<] (1 : ℝ), g y ≤ g s := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Ioi_mem_nhds hy.2] with s hs_gt hs_lt
    exact hmono hy ⟨lt_trans hy.1 hs_gt, hs_lt⟩ (le_of_lt hs_gt)
  exact le_antisymm (ge_of_tendsto hlim_r hev_r') (le_of_tendsto hlim_l hev_l')

private lemma tendsto_polarRho_true :
    Tendsto (fun y : ℝ => Real.sqrt ((1 - y) / (1 + y))) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hcont : ContinuousAt (fun y : ℝ => Real.sqrt ((1 - y) / (1 + y))) 1 := by
    refine ContinuousAt.sqrt ?_
    exact (continuousAt_const.sub continuousAt_id).div
      (continuousAt_const.add continuousAt_id) (by norm_num)
  have hval : Real.sqrt ((1 - (1 : ℝ)) / (1 + 1)) = 0 := by simp
  rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_polarRho_false :
    Tendsto (fun y : ℝ => Real.sqrt ((1 + y) / (1 - y))) (𝓝[>] (-1 : ℝ)) (𝓝 0) := by
  have hcont : ContinuousAt (fun y : ℝ => Real.sqrt ((1 + y) / (1 - y))) (-1) := by
    refine ContinuousAt.sqrt ?_
    exact (continuousAt_const.add continuousAt_id).div
      (continuousAt_const.sub continuousAt_id) (by norm_num)
  have hval : Real.sqrt ((1 + (-1 : ℝ)) / (1 - (-1))) = 0 := by simp
  rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_zero_of_abs_le_tendsto_zero {f b : ℝ → ℝ} {l : Filter ℝ}
    (hb : Tendsto b l (𝓝 0)) (hle : ∀ᶠ y in l, |f y| ≤ b y) :
    Tendsto f l (𝓝 0) :=
  squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hle) hb

/-- **Two-chart `C^∞(S²)` axisymmetry derivation**: if `(H.w1 a₀, H.w2 a₀)` solves
`nhekTransverseSpin2Op n (H.w1 a₀) (H.w2 a₀) = (0, 0)` on `(-1, 1) × ℝ`, then
`∂_φ (H.w1 a₀) = ∂_φ (H.w2 a₀) = 0` and `H.w_i a₀ y φ = H.w_i a₀ y 0` on `(-1, 1) × ℝ`. -/
lemma axisymmetric_w1_w2 {n : ℕ} (H : SmoothS2TransversePert4 n)
    {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hsol : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      nhekTransverseSpin2Op n (H.w1 a₀) (H.w2 a₀) y φ = (0, 0)) :
    (∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      pderivPhi (H.w1 a₀) y φ = 0 ∧ pderivPhi (H.w2 a₀) y φ = 0) ∧
    (∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      H.w1 a₀ y φ = H.w1 a₀ y 0 ∧ H.w2 a₀ y φ = H.w2 a₀ y 0) := by
  have ha : a₀ ≠ 0 := ne_of_gt ha₀
  let F : ℝ → ℝ → ℝ := fun y φ =>
    (1 - y ^ 2) * (pderivY (H.w1 a₀) y φ * pderivPhi (H.w1 a₀) y φ +
      pderivY (H.w2 a₀) y φ * pderivPhi (H.w2 a₀) y φ)
  let J : ℝ → ℝ := fun y => ∫ φ in (0 : ℝ)..(2 * Real.pi), F y φ
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  -- Derivative of `J` on `(-1, 1)` via local `ψ`-clamping into `TransverseSpectrum` lemmas:
  have hJ_hd : ∀ y₀ ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt J
        ((2 * (n : ℝ) + 1) *
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            ((pderivPhi (H.w1 a₀) y₀ φ) ^ 2 + (pderivPhi (H.w2 a₀) y₀ φ) ^ 2))
        y₀ := by
    intro y₀ hy₀
    obtain ⟨ψ, a₁, b₁, hψ_cd, hψ_mem, _, _, hy₀_ab, hψ_id⟩ := exists_clamped_subinterval hy₀
    obtain ⟨_, _, _, _, hq11ψ, hq12ψ⟩ := H.isSmooth2D_clamped ha hψ_cd hψ_mem
    let w1ψ := nhekSpin2RotW1 (fun s t => H.q11 a₀ (ψ s) t) (fun s t => H.q12 a₀ (ψ s) t)
    let w2ψ := nhekSpin2RotW2 (fun s t => H.q11 a₀ (ψ s) t) (fun s t => H.q12 a₀ (ψ s) t)
    have hw1ψ : IsSmooth2D w1ψ := isSmooth2D_nhekSpin2RotW1 hq11ψ hq12ψ
    have hw2ψ : IsSmooth2D w2ψ := isSmooth2D_nhekSpin2RotW2 hq11ψ hq12ψ
    have hper1ψ : IsPeriodic2Pi w1ψ :=
      isPeriodic2Pi_nhekSpin2RotW1
        (fun s t => H.isPeriodic2Pi_q11 a₀ (ψ s) t)
        (fun s t => H.isPeriodic2Pi_q12 a₀ (ψ s) t)
    have hper2ψ : IsPeriodic2Pi w2ψ :=
      isPeriodic2Pi_nhekSpin2RotW2
        (fun s t => H.isPeriodic2Pi_q11 a₀ (ψ s) t)
        (fun s t => H.isPeriodic2Pi_q12 a₀ (ψ s) t)
    let Fψ : ℝ → ℝ → ℝ := fun y φ =>
      (1 - y ^ 2) * (pderivY w1ψ y φ * pderivPhi w1ψ y φ + pderivY w2ψ y φ * pderivPhi w2ψ y φ)
    let Fψ' : ℝ → ℝ → ℝ := fun y φ =>
      ((1 - y ^ 2) * pderivY (pderivY w1ψ) y φ - 2 * y * pderivY w1ψ y φ) * pderivPhi w1ψ y φ +
      ((1 - y ^ 2) * pderivY (pderivY w2ψ) y φ - 2 * y * pderivY w2ψ y φ) * pderivPhi w2ψ y φ +
      (1 - y ^ 2) * (pderivY w1ψ y φ * pderivY (pderivPhi w1ψ) y φ +
        pderivY w2ψ y φ * pderivY (pderivPhi w2ψ) y φ)
    have hwy1 := isSmooth2D_pderivY hw1ψ
    have hwy2 := isSmooth2D_pderivY hw2ψ
    have hwp1 := isSmooth2D_pderivPhi hw1ψ
    have hwp2 := isSmooth2D_pderivPhi hw2ψ
    have hFψ_cont : Continuous (Function.uncurry Fψ) :=
      (continuous_const.sub (continuous_fst.pow 2)).mul
        ((hwy1.continuous.mul hwp1.continuous).add (hwy2.continuous.mul hwp2.continuous))
    have hFψ'_cont : Continuous (Function.uncurry Fψ') := by
      have h1my : Continuous (fun p : ℝ × ℝ => 1 - p.1 ^ 2) :=
        continuous_const.sub (continuous_fst.pow 2)
      have h2y : Continuous (fun p : ℝ × ℝ => 2 * p.1) := continuous_const.mul continuous_fst
      exact ((((h1my.mul (isSmooth2D_pderivY hwy1).continuous).sub
          (h2y.mul hwy1.continuous)).mul hwp1.continuous).add
        (((h1my.mul (isSmooth2D_pderivY hwy2).continuous).sub
          (h2y.mul hwy2.continuous)).mul hwp2.continuous)).add
        (h1my.mul ((hwy1.continuous.mul (isSmooth2D_pderivY hwp1).continuous).add
          (hwy2.continuous.mul (isSmooth2D_pderivY hwp2).continuous)))
    have hJψ_hd : HasDerivAt (fun y => ∫ φ in (0 : ℝ)..(2 * Real.pi), Fψ y φ)
        (∫ φ in (0 : ℝ)..(2 * Real.pi), Fψ' y₀ φ) y₀ :=
      hasDerivAt_intervalIntegral_of_continuous 0 (2 * Real.pi) hFψ_cont hFψ'_cont
        (hasDerivAt_transverseEnergyIntegrand hw1ψ hw2ψ) y₀
    have hw1_eq : ∀ y ∈ Ioo a₁ b₁, ∀ t : ℝ, H.w1 a₀ y t = w1ψ y t := fun y hy t => by
      dsimp [w1, w1ψ, nhekSpin2RotW1]; rw [hψ_id y hy]
    have hw2_eq : ∀ y ∈ Ioo a₁ b₁, ∀ t : ℝ, H.w2 a₀ y t = w2ψ y t := fun y hy t => by
      dsimp [w2, w2ψ, nhekSpin2RotW2]; rw [hψ_id y hy]
    have hJ_ev : J =ᶠ[𝓝 y₀] (fun y => ∫ φ in (0 : ℝ)..(2 * Real.pi), Fψ y φ) := by
      filter_upwards [Ioo_mem_nhds hy₀_ab.1 hy₀_ab.2] with y hy
      refine intervalIntegral.integral_congr fun φ _ => ?_
      have hd1 := pderiv2D_congr_Ioo hy hw1_eq φ
      have hd2 := pderiv2D_congr_Ioo hy hw2_eq φ
      dsimp [F, Fψ]
      rw [hd1.1, hd1.2.2.1, hd2.1, hd2.2.2.1]
    -- Evaluate `∫₀^{2π} Fψ' y₀ φ dφ` using `hsol y₀ hy₀` and `2π`-periodicity of `G`:
    let dG : ℝ → ℝ := fun φ =>
      (1 - y₀ ^ 2) * (pderivY w1ψ y₀ φ * pderivY (pderivPhi w1ψ) y₀ φ +
          pderivY w2ψ y₀ φ * pderivY (pderivPhi w2ψ) y₀ φ) -
       ((1 + y₀ ^ 2) ^ 2 / (4 * (1 - y₀ ^ 2))) *
          (pderivPhi w1ψ y₀ φ * pderivPhi (pderivPhi w1ψ) y₀ φ +
           pderivPhi w2ψ y₀ φ * pderivPhi (pderivPhi w2ψ) y₀ φ) +
       (4 / (1 - y₀ ^ 2) - (n : ℝ) * ((n : ℝ) + 1)) *
          (w1ψ y₀ φ * pderivPhi w1ψ y₀ φ + w2ψ y₀ φ * pderivPhi w2ψ y₀ φ)
    have hFψ'_split : ∀ φ : ℝ,
        Fψ' y₀ φ = (2 * (n : ℝ) + 1) * ((pderivPhi w1ψ y₀ φ) ^ 2 + (pderivPhi w2ψ y₀ φ) ^ 2) +
          dG φ := by
      intro φ
      have hs : nhekTransverseSpin2Op n w1ψ w2ψ y₀ φ = (0, 0) := by
        rw [← hsol y₀ hy₀ φ]
        obtain ⟨hd1_y, hd1_yy, hd1_p, hd1_pp⟩ := pderiv2D_congr_Ioo hy₀_ab hw1_eq φ
        obtain ⟨hd2_y, hd2_yy, hd2_p, hd2_pp⟩ := pderiv2D_congr_Ioo hy₀_ab hw2_eq φ
        unfold nhekTransverseSpin2Op nhekTransverseSpin2Op1 nhekTransverseSpin2Op2
        rw [hd1_y, hd1_yy, hd1_p, hd1_pp, hd2_y, hd2_yy, hd2_p, hd2_pp,
            hw1_eq y₀ hy₀_ab φ, hw2_eq y₀ hy₀_ab φ]
      have hL1 : nhekTransverseSpin2Op1 n w1ψ w2ψ y₀ φ = 0 := congr_arg Prod.fst hs
      have hL2 : nhekTransverseSpin2Op2 n w1ψ w2ψ y₀ φ = 0 := congr_arg Prod.snd hs
      unfold nhekTransverseSpin2Op1 at hL1
      unfold nhekTransverseSpin2Op2 at hL2
      dsimp only [Fψ', dG]
      linear_combination -(pderivPhi w1ψ y₀ φ) * hL1 - (pderivPhi w2ψ y₀ φ) * hL2
    have hsq_cont : Continuous (fun φ => (pderivPhi w1ψ y₀ φ) ^ 2 + (pderivPhi w2ψ y₀ φ) ^ 2) :=
      ((hwp1.continuous.comp (continuous_const.prodMk continuous_id)).pow 2).add
        ((hwp2.continuous.comp (continuous_const.prodMk continuous_id)).pow 2)
    have hdG_cont : Continuous dG := by
      have hc : Continuous (Fψ' y₀) := hFψ'_cont.comp (continuous_const.prodMk continuous_id)
      have hsub : dG = fun φ =>
          Fψ' y₀ φ - (2 * (n : ℝ) + 1) * ((pderivPhi w1ψ y₀ φ) ^ 2 + (pderivPhi w2ψ y₀ φ) ^ 2) := by
        ext φ; linarith [hFψ'_split φ]
      rw [hsub]; exact hc.sub (continuous_const.mul hsq_cont)
    have hdG_int : ∫ φ in (0 : ℝ)..(2 * Real.pi), dG φ = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun φ => nhekAzimuthalFluxG n w1ψ w2ψ y₀ φ)
        (fun φ _ => hasDerivAt_nhekAzimuthalFluxG hw1ψ hw2ψ n y₀ φ)
        (hdG_cont.intervalIntegrable 0 (2 * Real.pi))]
      have hp_y1 := isPeriodic2Pi_pderivY hper1ψ y₀ 0
      have hp_y2 := isPeriodic2Pi_pderivY hper2ψ y₀ 0
      have hp_p1 := isPeriodic2Pi_pderivPhi hw1ψ hper1ψ y₀ 0
      have hp_p2 := isPeriodic2Pi_pderivPhi hw2ψ hper2ψ y₀ 0
      have hp_1 := hper1ψ y₀ 0
      have hp_2 := hper2ψ y₀ 0
      simp only [zero_add] at hp_y1 hp_y2 hp_p1 hp_p2 hp_1 hp_2
      unfold nhekAzimuthalFluxG
      rw [hp_y1, hp_y2, hp_p1, hp_p2, hp_1, hp_2, sub_self]
    have hint_eq : (∫ φ in (0 : ℝ)..(2 * Real.pi), Fψ' y₀ φ) =
        (2 * (n : ℝ) + 1) *
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            ((pderivPhi (H.w1 a₀) y₀ φ) ^ 2 + (pderivPhi (H.w2 a₀) y₀ φ) ^ 2) := by
      rw [funext hFψ'_split, intervalIntegral.integral_add
        ((hsq_cont.const_mul (2 * (n : ℝ) + 1)).intervalIntegrable 0 (2 * Real.pi))
        (hdG_cont.intervalIntegrable 0 (2 * Real.pi)),
        hdG_int, add_zero, intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun φ _ => ?_
      rw [(pderiv2D_congr_Ioo hy₀_ab hw1_eq φ).2.2.1, (pderiv2D_congr_Ioo hy₀_ab hw2_eq φ).2.2.1]
    rw [← hint_eq]
    exact hJψ_hd.congr_of_eventuallyEq hJ_ev
  -- Endpoint limits `J(y) → 0` as `y → 1⁻` (North chart) and `y → -1⁺` (South chart):
  have hJ_lim_b : ∀ b : Bool,
      ∃ K_b : ℝ, 0 ≤ K_b ∧ ∀ y ∈ Ioo (-1 : ℝ) 1, 0 ≤ poleSign b * y →
        |J y| ≤ K_b * Real.sqrt ((1 - poleSign b * y) / (1 + poleSign b * y)) := by
    intro b
    obtain ⟨hc1, hc2⟩ := H.contDiff_polarW1_W2 b ha
    obtain ⟨C1, hC1_nn, hb1⟩ := polar_hemisphere_bounds b hc1
      (fun y hy φ => (H.w1_w2_eq_polar b ha hy φ).1)
    obtain ⟨C2, hC2_nn, hb2⟩ := polar_hemisphere_bounds b hc2
      (fun y hy φ => (H.w1_w2_eq_polar b ha hy φ).2)
    refine ⟨(2 * Real.pi) * (6 * C1 ^ 2 + 6 * C2 ^ 2), by positivity, ?_⟩
    intro y hy hεy
    -- Continuity of `F y` via clamped `ψ`:
    obtain ⟨ψ, a₁, b₁, hψ_cd, hψ_mem, _, _, hy_ab, hψ_id⟩ := exists_clamped_subinterval hy
    obtain ⟨_, _, _, _, hq11ψ, hq12ψ⟩ := H.isSmooth2D_clamped ha hψ_cd hψ_mem
    let w1ψ := nhekSpin2RotW1 (fun s t => H.q11 a₀ (ψ s) t) (fun s t => H.q12 a₀ (ψ s) t)
    let w2ψ := nhekSpin2RotW2 (fun s t => H.q11 a₀ (ψ s) t) (fun s t => H.q12 a₀ (ψ s) t)
    have hw1ψ : IsSmooth2D w1ψ := isSmooth2D_nhekSpin2RotW1 hq11ψ hq12ψ
    have hw2ψ : IsSmooth2D w2ψ := isSmooth2D_nhekSpin2RotW2 hq11ψ hq12ψ
    have hw1_eq : ∀ s ∈ Ioo a₁ b₁, ∀ t : ℝ, H.w1 a₀ s t = w1ψ s t := fun s hs t => by
      dsimp [w1, w1ψ, nhekSpin2RotW1]; rw [hψ_id s hs]
    have hw2_eq : ∀ s ∈ Ioo a₁ b₁, ∀ t : ℝ, H.w2 a₀ s t = w2ψ s t := fun s hs t => by
      dsimp [w2, w2ψ, nhekSpin2RotW2]; rw [hψ_id s hs]
    have hFy_eq : F y = fun φ =>
        (1 - y ^ 2) * (pderivY w1ψ y φ * pderivPhi w1ψ y φ +
          pderivY w2ψ y φ * pderivPhi w2ψ y φ) := by
      ext φ
      dsimp [F]
      rw [(pderiv2D_congr_Ioo hy_ab hw1_eq φ).1, (pderiv2D_congr_Ioo hy_ab hw1_eq φ).2.2.1,
          (pderiv2D_congr_Ioo hy_ab hw2_eq φ).1, (pderiv2D_congr_Ioo hy_ab hw2_eq φ).2.2.1]
    have hFy_cont : Continuous (F y) := by
      rw [hFy_eq]
      exact continuous_const.mul
        ((((isSmooth2D_pderivY hw1ψ).continuous.comp (continuous_const.prodMk continuous_id)).mul
          ((isSmooth2D_pderivPhi hw1ψ).continuous.comp (continuous_const.prodMk continuous_id))).add
         (((isSmooth2D_pderivY hw2ψ).continuous.comp (continuous_const.prodMk continuous_id)).mul
          ((isSmooth2D_pderivPhi hw2ψ).continuous.comp (continuous_const.prodMk continuous_id))))
    set ρ := Real.sqrt ((1 - poleSign b * y) / (1 + poleSign b * y))
    have hpt : ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
        ‖F y φ‖ ≤ (6 * C1 ^ 2 + 6 * C2 ^ 2) * ρ := by
      intro φ hφ
      rw [Real.norm_eq_abs]
      dsimp [F]
      have hrew : (1 - y ^ 2) *
          (pderivY (H.w1 a₀) y φ * pderivPhi (H.w1 a₀) y φ +
            pderivY (H.w2 a₀) y φ * pderivPhi (H.w2 a₀) y φ) =
          ((1 - y ^ 2) * pderivY (H.w1 a₀) y φ) * pderivPhi (H.w1 a₀) y φ +
          ((1 - y ^ 2) * pderivY (H.w2 a₀) y φ) * pderivPhi (H.w2 a₀) y φ := by ring
      rw [hrew]
      have ht := abs_add_le (((1 - y ^ 2) * pderivY (H.w1 a₀) y φ) * pderivPhi (H.w1 a₀) y φ)
        (((1 - y ^ 2) * pderivY (H.w2 a₀) y φ) * pderivPhi (H.w2 a₀) y φ)
      rw [abs_mul ((1 - y ^ 2) * pderivY (H.w1 a₀) y φ),
          abs_mul ((1 - y ^ 2) * pderivY (H.w2 a₀) y φ)] at ht
      have h1 := hb1 y hy hεy φ hφ
      have h2 := hb2 y hy hεy φ hφ
      have hm1 : |(1 - y ^ 2) * pderivY (H.w1 a₀) y φ| * |pderivPhi (H.w1 a₀) y φ| ≤
          (2 * C1 * ρ) * (3 * C1) :=
        mul_le_mul h1.2.2 h1.2.1 (abs_nonneg _) (mul_nonneg (mul_nonneg zero_le_two hC1_nn)
          (Real.sqrt_nonneg _))
      have hm2 : |(1 - y ^ 2) * pderivY (H.w2 a₀) y φ| * |pderivPhi (H.w2 a₀) y φ| ≤
          (2 * C2 * ρ) * (3 * C2) :=
        mul_le_mul h2.2.2 h2.2.1 (abs_nonneg _) (mul_nonneg (mul_nonneg zero_le_two hC2_nn)
          (Real.sqrt_nonneg _))
      linarith
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 2 * Real.pi) (C := (6 * C1 ^ 2 + 6 * C2 ^ 2) * ρ)
      fun φ hφ => hpt φ (by rwa [uIoc_of_le (le_of_lt h2pi_pos)] at hφ |> Ioc_subset_Icc_self)
    rw [Real.norm_eq_abs, abs_of_pos (by linarith [h2pi_pos] : 0 < 2 * Real.pi - 0)] at hnorm
    dsimp [J]
    linarith
  have hJ_lim_r : Tendsto J (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    obtain ⟨K1, _, hK1⟩ := hJ_lim_b true
    refine tendsto_zero_of_abs_le_tendsto_zero
      (by simpa using tendsto_polarRho_true.const_mul K1) ?_
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with y hy0 hy1
    simpa [poleSign] using hK1 y ⟨by linarith [show (0 : ℝ) < y from hy0], hy1⟩
      (by simp [poleSign]; linarith [show (0 : ℝ) < y from hy0])
  have hJ_lim_l : Tendsto J (𝓝[>] (-1 : ℝ)) (𝓝 0) := by
    obtain ⟨K2, _, hK2⟩ := hJ_lim_b false
    refine tendsto_zero_of_abs_le_tendsto_zero
      (by simpa using tendsto_polarRho_false.const_mul K2) ?_
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with y hy0 hy1
    have h := hK2 y ⟨hy1, by linarith [show y < 0 from hy0]⟩
      (by simp [poleSign]; linarith [show y < 0 from hy0])
    simpa [poleSign, sub_neg_eq_add, ← sub_eq_add_neg] using h
  have hJ_mono : MonotoneOn J (Ioo (-1 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo (-1) 1)
      (fun y hy => (hJ_hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hJ_hd y (interior_subset hy)).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    have hy' : y ∈ Ioo (-1 : ℝ) 1 := interior_subset hy
    rw [(hJ_hd y hy').deriv]
    exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (le_of_lt h2pi_pos) fun φ _ => by positivity)
  have hJ_zero : ∀ y ∈ Ioo (-1 : ℝ) 1, J y = 0 :=
    eq_zero_on_Ioo_of_monotoneOn_tendsto_zero hJ_mono hJ_lim_l hJ_lim_r
  have hphi_zero : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      pderivPhi (H.w1 a₀) y φ = 0 ∧ pderivPhi (H.w2 a₀) y φ = 0 := by
    intro y hy φ
    have hJ_ev : J =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with s hs using hJ_zero s hs
    have hdJ0 : deriv J y = 0 := by rw [hJ_ev.deriv_eq, deriv_const]
    rw [(hJ_hd y hy).deriv] at hdJ0
    have hint0 : ∫ s in (0 : ℝ)..(2 * Real.pi),
        ((pderivPhi (H.w1 a₀) y s) ^ 2 + (pderivPhi (H.w2 a₀) y s) ^ 2) = 0 :=
      (mul_eq_zero.mp hdJ0).resolve_left (by positivity)
    -- Continuity and `2π`-periodicity of `pderivPhi (H.w_i a₀) y` via clamped `ψ`:
    obtain ⟨ψ, a₁, b₁, hψ_cd, hψ_mem, _, _, hy_ab, hψ_id⟩ := exists_clamped_subinterval hy
    obtain ⟨_, _, _, _, hq11ψ, hq12ψ⟩ := H.isSmooth2D_clamped ha hψ_cd hψ_mem
    let w1ψ := nhekSpin2RotW1 (fun s t => H.q11 a₀ (ψ s) t) (fun s t => H.q12 a₀ (ψ s) t)
    let w2ψ := nhekSpin2RotW2 (fun s t => H.q11 a₀ (ψ s) t) (fun s t => H.q12 a₀ (ψ s) t)
    have hw1ψ : IsSmooth2D w1ψ := isSmooth2D_nhekSpin2RotW1 hq11ψ hq12ψ
    have hw2ψ : IsSmooth2D w2ψ := isSmooth2D_nhekSpin2RotW2 hq11ψ hq12ψ
    have hper1ψ : IsPeriodic2Pi w1ψ :=
      isPeriodic2Pi_nhekSpin2RotW1
        (fun s t => H.isPeriodic2Pi_q11 a₀ (ψ s) t)
        (fun s t => H.isPeriodic2Pi_q12 a₀ (ψ s) t)
    have hper2ψ : IsPeriodic2Pi w2ψ :=
      isPeriodic2Pi_nhekSpin2RotW2
        (fun s t => H.isPeriodic2Pi_q11 a₀ (ψ s) t)
        (fun s t => H.isPeriodic2Pi_q12 a₀ (ψ s) t)
    have hw1_y : ∀ t : ℝ, H.w1 a₀ y t = w1ψ y t := fun t => by
      dsimp [w1, w1ψ, nhekSpin2RotW1]; rw [hψ_id y hy_ab]
    have hw2_y : ∀ t : ℝ, H.w2 a₀ y t = w2ψ y t := fun t => by
      dsimp [w2, w2ψ, nhekSpin2RotW2]; rw [hψ_id y hy_ab]
    have hp1_eq : ∀ t : ℝ, pderivPhi (H.w1 a₀) y t = pderivPhi w1ψ y t := fun t => by
      unfold pderivPhi; rw [funext hw1_y]
    have hp2_eq : ∀ t : ℝ, pderivPhi (H.w2 a₀) y t = pderivPhi w2ψ y t := fun t => by
      unfold pderivPhi; rw [funext hw2_y]
    have hsq_cont : Continuous (fun s =>
        (pderivPhi (H.w1 a₀) y s) ^ 2 + (pderivPhi (H.w2 a₀) y s) ^ 2) := by
      simp_rw [hp1_eq, hp2_eq]
      exact (((isSmooth2D_pderivPhi hw1ψ).continuous.comp
          (continuous_const.prodMk continuous_id)).pow 2).add
        (((isSmooth2D_pderivPhi hw2ψ).continuous.comp
          (continuous_const.prodMk continuous_id)).pow 2)
    have hsq_zero := eq_zero_on_Icc_of_nonneg_of_intervalIntegral_eq_zero h2pi_pos
      hsq_cont.continuousOn (fun s _ => by positivity) hint0
    let k : ℤ := ⌊φ / (2 * Real.pi)⌋
    let φ₀ : ℝ := φ - (k : ℝ) * (2 * Real.pi)
    have hφ₀_mem : φ₀ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
      refine ⟨?_, ?_⟩
      · have := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (φ / (2 * Real.pi)))
        dsimp [φ₀, k]; linarith
      · have := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (φ / (2 * Real.pi)))
        dsimp [φ₀, k]; linarith
    have hper_nat : ∀ (g : ℝ → ℝ → ℝ), IsPeriodic2Pi g → ∀ (s : ℝ) (m : ℕ),
        g y (s + (m : ℝ) * (2 * Real.pi)) = g y s := by
      intro g hg s m
      induction m with
      | zero => simp
      | succ m ihm =>
        have hstep : s + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) =
            (s + (m : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
        rw [hstep, hg, ihm]
    have hper_int : ∀ (g : ℝ → ℝ → ℝ), IsPeriodic2Pi g → ∀ m : ℤ,
        g y (φ₀ + (m : ℝ) * (2 * Real.pi)) = g y φ₀ := by
      intro g hg m
      cases m with
      | ofNat m => simpa using hper_nat g hg φ₀ m
      | negSucc m =>
        have hrev := hper_nat g hg (φ₀ + (Int.negSucc m : ℝ) * (2 * Real.pi)) (m + 1)
        have hcancel : (φ₀ + (Int.negSucc m : ℝ) * (2 * Real.pi)) +
            ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) = φ₀ := by
          simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]; ring
        rw [hcancel] at hrev; exact hrev.symm
    have hφ_eq : φ = φ₀ + (k : ℝ) * (2 * Real.pi) := by dsimp [φ₀]; ring
    have h0 := hsq_zero φ₀ hφ₀_mem
    have h1_0 : pderivPhi w1ψ y φ₀ = 0 := by
      rw [← hp1_eq φ₀]
      nlinarith [sq_nonneg (pderivPhi (H.w1 a₀) y φ₀), sq_nonneg (pderivPhi (H.w2 a₀) y φ₀)]
    have h2_0 : pderivPhi w2ψ y φ₀ = 0 := by
      rw [← hp2_eq φ₀]
      nlinarith [sq_nonneg (pderivPhi (H.w1 a₀) y φ₀), sq_nonneg (pderivPhi (H.w2 a₀) y φ₀)]
    rw [hp1_eq φ, hp2_eq φ, hφ_eq,
        hper_int (pderivPhi w1ψ) (isPeriodic2Pi_pderivPhi hw1ψ hper1ψ) k,
        hper_int (pderivPhi w2ψ) (isPeriodic2Pi_pderivPhi hw2ψ hper2ψ) k]
    exact ⟨h1_0, h2_0⟩
  refine ⟨hphi_zero, fun y hy φ => ?_⟩
  obtain ⟨ψ, a₁, b₁, hψ_cd, hψ_mem, _, _, hy_ab, hψ_id⟩ := exists_clamped_subinterval hy
  obtain ⟨_, _, _, _, hq11ψ, hq12ψ⟩ := H.isSmooth2D_clamped ha hψ_cd hψ_mem
  let w1ψ := nhekSpin2RotW1 (fun s t => H.q11 a₀ (ψ s) t) (fun s t => H.q12 a₀ (ψ s) t)
  let w2ψ := nhekSpin2RotW2 (fun s t => H.q11 a₀ (ψ s) t) (fun s t => H.q12 a₀ (ψ s) t)
  have hw1ψ : IsSmooth2D w1ψ := isSmooth2D_nhekSpin2RotW1 hq11ψ hq12ψ
  have hw2ψ : IsSmooth2D w2ψ := isSmooth2D_nhekSpin2RotW2 hq11ψ hq12ψ
  have hw1_y : ∀ t : ℝ, H.w1 a₀ y t = w1ψ y t := fun t => by
    dsimp [w1, w1ψ, nhekSpin2RotW1]; rw [hψ_id y hy_ab]
  have hw2_y : ∀ t : ℝ, H.w2 a₀ y t = w2ψ y t := fun t => by
    dsimp [w2, w2ψ, nhekSpin2RotW2]; rw [hψ_id y hy_ab]
  have hconst : ∀ (w : ℝ → ℝ → ℝ), IsSmooth2D w →
      (∀ t : ℝ, pderivPhi w y t = 0) → w y φ = w y 0 := by
    intro w hw h0
    let a : ℝ := min φ 0
    let b : ℝ := max φ 0
    have hw_cont : ContinuousOn (fun s => w y s) (Icc a b) :=
      (hw.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hw_diff : DifferentiableOn ℝ (fun s => w y s) (interior (Icc a b)) :=
      fun s _ => (hasDerivAt_pderivPhi hw y s).differentiableAt.differentiableWithinAt
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a b) hw_cont hw_diff fun s _ => by
      rw [show deriv (fun t => w y t) s = pderivPhi w y s from rfl, h0 s]
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc a b) hw_cont hw_diff fun s _ => by
      rw [show deriv (fun t => w y t) s = pderivPhi w y s from rfl, h0 s]
    have hab : a ≤ b := le_trans (min_le_left φ 0) (le_max_left φ 0)
    have heq_ab : w y a = w y b :=
      le_antisymm (hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab) (hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
    rcases le_total φ 0 with hle | hge
    · simpa [a, b, min_eq_left hle, max_eq_right hle] using heq_ab
    · simpa [a, b, min_eq_right hge, max_eq_left hge] using heq_ab.symm
  rw [hw1_y φ, hw1_y 0, hw2_y φ, hw2_y 0]
  refine ⟨hconst w1ψ hw1ψ fun t => ?_, hconst w2ψ hw2ψ fun t => ?_⟩
  · unfold pderivPhi; rw [← funext hw1_y]; exact (hphi_zero y hy t).1
  · unfold pderivPhi; rw [← funext hw2_y]; exact (hphi_zero y hy t).2

/-- 1D radial ODE classification on `(-1, 1)` for `(fun y => H.w_i a₀ y 0)` (`n = 1` and `n ≥ 2`). -/
private lemma radial_slice_smooth_and_ode {n : ℕ} (H : SmoothS2TransversePert4 n)
    {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hsol : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      nhekTransverseSpin2Op n (H.w1 a₀) (H.w2 a₀) y φ = (0, 0)) :
    (∀ y ∈ Ioo (-1 : ℝ) 1,
      DifferentiableAt ℝ (fun s => H.w1 a₀ s 0) y ∧
      DifferentiableAt ℝ (deriv (fun s => H.w1 a₀ s 0)) y ∧
      DifferentiableAt ℝ (fun s => H.w2 a₀ s 0) y ∧
      DifferentiableAt ℝ (deriv (fun s => H.w2 a₀ s 0)) y) ∧
    SatisfiesSpin2RadialODE n (fun y => H.w1 a₀ y 0) ∧
    SatisfiesSpin2RadialODE n (fun y => H.w2 a₀ y 0) := by
  have ha : a₀ ≠ 0 := ne_of_gt ha₀
  obtain ⟨hphi, _⟩ := H.axisymmetric_w1_w2 ha₀ hsol
  have hdiff : ∀ y₀ ∈ Ioo (-1 : ℝ) 1,
      DifferentiableAt ℝ (fun s => H.w1 a₀ s 0) y₀ ∧
      DifferentiableAt ℝ (deriv (fun s => H.w1 a₀ s 0)) y₀ ∧
      DifferentiableAt ℝ (fun s => H.w2 a₀ s 0) y₀ ∧
      DifferentiableAt ℝ (deriv (fun s => H.w2 a₀ s 0)) y₀ := by
    intro y₀ hy₀
    obtain ⟨ψ, a₁, b₁, hψ_cd, hψ_mem, _, _, hy₀_ab, hψ_id⟩ := exists_clamped_subinterval hy₀
    obtain ⟨_, _, _, _, hq11ψ, hq12ψ⟩ := H.isSmooth2D_clamped ha hψ_cd hψ_mem
    let u1ψ : ℝ → ℝ := fun s =>
      nhekSpin2RotW1 (fun r t => H.q11 a₀ (ψ r) t) (fun r t => H.q12 a₀ (ψ r) t) s 0
    let u2ψ : ℝ → ℝ := fun s =>
      nhekSpin2RotW2 (fun r t => H.q11 a₀ (ψ r) t) (fun r t => H.q12 a₀ (ψ r) t) s 0
    have hu1_cd : ContDiff ℝ (⊤ : ℕ∞) u1ψ :=
      (isSmooth2D_nhekSpin2RotW1 hq11ψ hq12ψ).comp (contDiff_id.prodMk contDiff_const)
    have hu2_cd : ContDiff ℝ (⊤ : ℕ∞) u2ψ :=
      (isSmooth2D_nhekSpin2RotW2 hq11ψ hq12ψ).comp (contDiff_id.prodMk contDiff_const)
    have hev1 : (fun s => H.w1 a₀ s 0) =ᶠ[𝓝 y₀] u1ψ := by
      filter_upwards [Ioo_mem_nhds hy₀_ab.1 hy₀_ab.2] with s hs
      dsimp [w1, u1ψ, nhekSpin2RotW1]; rw [hψ_id s hs]
    have hev1' : deriv (fun s => H.w1 a₀ s 0) =ᶠ[𝓝 y₀] deriv u1ψ := by
      filter_upwards [Ioo_mem_nhds hy₀_ab.1 hy₀_ab.2] with s hs
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      dsimp [w1, u1ψ, nhekSpin2RotW1]; rw [hψ_id r hr]
    have hev2 : (fun s => H.w2 a₀ s 0) =ᶠ[𝓝 y₀] u2ψ := by
      filter_upwards [Ioo_mem_nhds hy₀_ab.1 hy₀_ab.2] with s hs
      dsimp [w2, u2ψ, nhekSpin2RotW2]; rw [hψ_id s hs]
    have hev2' : deriv (fun s => H.w2 a₀ s 0) =ᶠ[𝓝 y₀] deriv u2ψ := by
      filter_upwards [Ioo_mem_nhds hy₀_ab.1 hy₀_ab.2] with s hs
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      dsimp [w2, u2ψ, nhekSpin2RotW2]; rw [hψ_id r hr]
    exact ⟨((hu1_cd.differentiable (by simp)) y₀).congr_of_eventuallyEq hev1,
      (differentiable_deriv_of_contDiff_top hu1_cd y₀).congr_of_eventuallyEq hev1',
      ((hu2_cd.differentiable (by simp)) y₀).congr_of_eventuallyEq hev2,
      (differentiable_deriv_of_contDiff_top hu2_cd y₀).congr_of_eventuallyEq hev2'⟩
  have hpphi2 : ∀ (w : ℝ → ℝ → ℝ),
      (∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ, pderivPhi w y φ = 0) →
      ∀ y ∈ Ioo (-1 : ℝ) 1, pderivPhi (pderivPhi w) y 0 = 0 := by
    intro w hw0 y hy
    unfold pderivPhi
    rw [show (fun s => deriv (fun t => w y t) s) = fun _ => (0 : ℝ) from funext (hw0 y hy),
        deriv_const]
  refine ⟨hdiff, ?_, ?_⟩
  · intro y hy
    have hL1 : nhekTransverseSpin2Op1 n (H.w1 a₀) (H.w2 a₀) y 0 = 0 :=
      congr_arg Prod.fst (hsol y hy 0)
    unfold nhekTransverseSpin2Op1 at hL1
    rw [(hphi y hy 0).1, (hphi y hy 0).2,
        hpphi2 (H.w1 a₀) (fun s hs t => (hphi s hs t).1) y hy] at hL1
    unfold pderivY at hL1
    linarith
  · intro y hy
    have hL2 : nhekTransverseSpin2Op2 n (H.w1 a₀) (H.w2 a₀) y 0 = 0 :=
      congr_arg Prod.snd (hsol y hy 0)
    unfold nhekTransverseSpin2Op2 at hL2
    rw [(hphi y hy 0).1, (hphi y hy 0).2,
        hpphi2 (H.w2 a₀) (fun s hs t => (hphi s hs t).2) y hy] at hL2
    unfold pderivY at hL2
    linarith

/-- Order `n = 1` two-chart `C^∞(S²)` spin-2 radial rigidity on `(-1, 1)`. -/
private lemma spin2RadialODE_n1_Ioo_eq_zero {u : ℝ → ℝ}
    (hd : ∀ y ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ u y ∧ DifferentiableAt ℝ (deriv u) y)
    (hode : SatisfiesSpin2RadialODE 1 u)
    (hlim_r : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Ioo (0 : ℝ) 1,
      |u y| ≤ C ∧ |(1 - y ^ 2) * deriv u y| ≤ 2 * C * Real.sqrt ((1 - y) / (1 + y)))
    (hlim_l : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Ioo (-1 : ℝ) 0,
      |u y| ≤ C ∧ |(1 - y ^ 2) * deriv u y| ≤ 2 * C * Real.sqrt ((1 + y) / (1 - y))) :
    ∀ y ∈ Ioo (-1 : ℝ) 1, u y = 0 := by
  let M : ℝ → ℝ := fun y => (1 - y ^ 2) * u y * deriv u y
  have hM_hd : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt M
      ((2 * (1 + y ^ 2) / (1 - y ^ 2)) * (u y) ^ 2 + (1 - y ^ 2) * (deriv u y) ^ 2) y := by
    intro y hy
    have h1y : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
    have hd1 : HasDerivAt M
        (((1 - y ^ 2) * deriv (deriv u) y - 2 * y * deriv u y) * u y +
          (1 - y ^ 2) * (deriv u y) ^ 2) y := by
      convert (((hasDerivAt_one_sub_sq y).fun_mul (hd y hy).1.hasDerivAt).fun_mul
        (hd y hy).2.hasDerivAt) using 1
      ring
    refine hd1.congr_deriv ?_
    have ho := hode y hy
    push_cast at ho
    have hrew : (1 - y ^ 2) * deriv (deriv u) y - 2 * y * deriv u y =
        (4 / (1 - y ^ 2) - 2) * u y := by linarith
    rw [hrew]; field_simp [h1y]; ring
  have hM_r : Tendsto M (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    obtain ⟨C, hC_nn, hC⟩ := hlim_r
    refine tendsto_zero_of_abs_le_tendsto_zero
      (by simpa using tendsto_polarRho_true.const_mul (2 * C ^ 2)) ?_
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with y hy0 hy1
    obtain ⟨hb0, hb1⟩ := hC y ⟨hy0, hy1⟩
    dsimp [M]
    have hr : (1 - y ^ 2) * u y * deriv u y = u y * ((1 - y ^ 2) * deriv u y) := by ring
    rw [hr, abs_mul]
    calc |u y| * |(1 - y ^ 2) * deriv u y|
        ≤ C * (2 * C * Real.sqrt ((1 - y) / (1 + y))) :=
          mul_le_mul hb0 hb1 (abs_nonneg _) hC_nn
      _ = 2 * C ^ 2 * Real.sqrt ((1 - y) / (1 + y)) := by ring
  have hM_l : Tendsto M (𝓝[>] (-1 : ℝ)) (𝓝 0) := by
    obtain ⟨C, hC_nn, hC⟩ := hlim_l
    refine tendsto_zero_of_abs_le_tendsto_zero
      (by simpa using tendsto_polarRho_false.const_mul (2 * C ^ 2)) ?_
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with y hy0 hy1
    obtain ⟨hb0, hb1⟩ := hC y ⟨hy1, hy0⟩
    dsimp [M]
    have hr : (1 - y ^ 2) * u y * deriv u y = u y * ((1 - y ^ 2) * deriv u y) := by ring
    rw [hr, abs_mul]
    calc |u y| * |(1 - y ^ 2) * deriv u y|
        ≤ C * (2 * C * Real.sqrt ((1 + y) / (1 - y))) :=
          mul_le_mul hb0 hb1 (abs_nonneg _) hC_nn
      _ = 2 * C ^ 2 * Real.sqrt ((1 + y) / (1 - y)) := by ring
  have hM_mono : MonotoneOn M (Ioo (-1 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo (-1) 1)
      (fun y hy => (hM_hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hM_hd y (interior_subset hy)).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    have hy' : y ∈ Ioo (-1 : ℝ) 1 := interior_subset hy
    have h1y_pos : 0 < 1 - y ^ 2 := by nlinarith [hy'.1, hy'.2]
    rw [(hM_hd y hy').deriv]
    positivity
  have hM_zero := eq_zero_on_Ioo_of_monotoneOn_tendsto_zero hM_mono hM_l hM_r
  intro y hy
  have h1y_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hM_ev : M =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with s hs using hM_zero s hs
  have hdM0 : deriv M y = 0 := by rw [hM_ev.deriv_eq, deriv_const]
  rw [(hM_hd y hy).deriv] at hdM0
  have hcoef_pos : 0 < 2 * (1 + y ^ 2) / (1 - y ^ 2) := by positivity
  have hterm2_nn : 0 ≤ (1 - y ^ 2) * (deriv u y) ^ 2 := by positivity
  have husq : (u y) ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith) hcoef_pos
  nlinarith [sq_nonneg (u y)]

/-- Higher-order (`n ≥ 2`) two-chart `C^∞(S²)` spin-2 radial classification on `(-1, 1)`. -/
private lemma spin2RadialODE_higher_Ioo_eq_mode {n : ℕ} (hn : 2 ≤ n) {u : ℝ → ℝ}
    (hd : ∀ y ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ u y ∧ DifferentiableAt ℝ (deriv u) y)
    (hode : SatisfiesSpin2RadialODE n u)
    (hlim_l : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Ioo (-1 : ℝ) 0,
      |u y| ≤ C ∧ |(1 - y ^ 2) * deriv u y| ≤ 2 * C * Real.sqrt ((1 + y) / (1 - y))) :
    ∃ c : ℝ, ∀ y ∈ Ioo (-1 : ℝ) 1, u y = c * spin2LegendreMode n y := by
  let wn : ℝ → ℝ := spin2LegendreMode n
  have hwn_cd : ContDiff ℝ (⊤ : ℕ∞) wn := contDiff_spin2LegendreMode n
  have hwn_ode : SatisfiesSpin2RadialODE n wn := satisfiesSpin2RadialODE_spin2LegendreMode n
  have hw1 : Differentiable ℝ wn := hwn_cd.differentiable (by simp)
  have hw2 : Differentiable ℝ (deriv wn) := differentiable_deriv_of_contDiff_top hwn_cd
  let W : ℝ → ℝ := fun y => (1 - y ^ 2) * (wn y * deriv u y - deriv wn y * u y)
  have hW_hd : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt W 0 y := by
    intro y hy
    have hinner := ((hw1 y).hasDerivAt.fun_mul (hd y hy).2.hasDerivAt).fun_sub
      ((hw2 y).hasDerivAt.fun_mul (hd y hy).1.hasDerivAt)
    have h1 : HasDerivAt W
        (wn y * ((1 - y ^ 2) * deriv (deriv u) y - 2 * y * deriv u y) -
         u y * ((1 - y ^ 2) * deriv (deriv wn) y - 2 * y * deriv wn y)) y := by
      convert (hasDerivAt_one_sub_sq y).fun_mul hinner using 1; ring
    refine h1.congr_deriv ?_
    have ho1 := hode y hy
    have ho2 := hwn_ode y hy
    have hr1 : (1 - y ^ 2) * deriv (deriv u) y - 2 * y * deriv u y =
        (4 / (1 - y ^ 2) - (n : ℝ) * ((n : ℝ) + 1)) * u y := by linarith
    have hr2 : (1 - y ^ 2) * deriv (deriv wn) y - 2 * y * deriv wn y =
        (4 / (1 - y ^ 2) - (n : ℝ) * ((n : ℝ) + 1)) * wn y := by linarith
    rw [hr1, hr2]; ring
  have hW_mono : MonotoneOn W (Ioo (-1 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ioo (-1) 1)
      (fun y hy => (hW_hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hW_hd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      fun y hy => by rw [(hW_hd y (interior_subset hy)).deriv]
  have hW_anti : AntitoneOn W (Ioo (-1 : ℝ) 1) :=
    antitoneOn_of_deriv_nonpos (convex_Ioo (-1) 1)
      (fun y hy => (hW_hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hW_hd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      fun y hy => by rw [(hW_hd y (interior_subset hy)).deriv]
  have hW_const : ∀ y ∈ Ioo (-1 : ℝ) 1, W y = W 0 := by
    intro y hy
    have h0_mem : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rcases le_total y 0 with hle | hge
    · exact le_antisymm (hW_mono hy h0_mem hle) (hW_anti hy h0_mem hle)
    · exact le_antisymm (hW_anti h0_mem hy hge) (hW_mono h0_mem hy hge)
  have hW_lim : Tendsto W (𝓝[>] (-1 : ℝ)) (𝓝 0) := by
    obtain ⟨C, hC_nn, hC⟩ := hlim_l
    obtain ⟨Kw, hKw⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-1 : ℝ) 0) hw1.continuous.continuousOn
    obtain ⟨Kdw, hKdw⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-1 : ℝ) 0) hw2.continuous.continuousOn
    let Kw' := max Kw 0
    let Kdw' := max Kdw 0
    have h1my2_lim : Tendsto (fun y : ℝ => 1 - y ^ 2) (𝓝[>] (-1 : ℝ)) (𝓝 0) := by
      have hc : ContinuousAt (fun y : ℝ => 1 - y ^ 2) (-1) :=
        continuousAt_const.sub (continuousAt_id.pow 2)
      have hv : 1 - (-1 : ℝ) ^ 2 = 0 := by norm_num
      rw [← hv]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have hbound_lim : Tendsto
        (fun y : ℝ => Kw' * (2 * C * Real.sqrt ((1 + y) / (1 - y))) +
          (1 - y ^ 2) * Kdw' * C)
        (𝓝[>] (-1 : ℝ)) (𝓝 0) := by
      have h1 := (tendsto_polarRho_false.const_mul (2 * C)).const_mul Kw'
      have h2 := (h1my2_lim.mul_const Kdw').mul_const C
      simpa using h1.add h2
    refine tendsto_zero_of_abs_le_tendsto_zero hbound_lim ?_
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with y hy0 hy1
    have hy_Icc : y ∈ Icc (-1 : ℝ) 0 := ⟨le_of_lt hy1, le_of_lt hy0⟩
    have hy0' : y < 0 := hy0
    have hy1' : -1 < y := hy1
    have h1my2_pos : 0 ≤ 1 - y ^ 2 := by nlinarith [hy0', hy1']
    obtain ⟨hb0, hb1⟩ := hC y ⟨hy1, hy0⟩
    have hbw : |wn y| ≤ Kw' :=
      le_trans (by simpa [Real.norm_eq_abs] using hKw y hy_Icc) (le_max_left _ _)
    have hbdw : |deriv wn y| ≤ Kdw' :=
      le_trans (by simpa [Real.norm_eq_abs] using hKdw y hy_Icc) (le_max_left _ _)
    dsimp [W]
    have hrew : (1 - y ^ 2) * (wn y * deriv u y - deriv wn y * u y) =
        wn y * ((1 - y ^ 2) * deriv u y) + (-((1 - y ^ 2) * deriv wn y * u y)) := by ring
    rw [hrew]
    have ht := abs_add_le (wn y * ((1 - y ^ 2) * deriv u y)) (-((1 - y ^ 2) * deriv wn y * u y))
    rw [abs_neg, abs_mul (wn y), abs_mul ((1 - y ^ 2) * deriv wn y),
        abs_mul (1 - y ^ 2) (deriv wn y), abs_of_nonneg h1my2_pos] at ht
    have hm1 : |wn y| * |(1 - y ^ 2) * deriv u y| ≤
        Kw' * (2 * C * Real.sqrt ((1 + y) / (1 - y))) :=
      mul_le_mul hbw hb1 (abs_nonneg _) (le_max_right _ _)
    have hm2 : (1 - y ^ 2) * |deriv wn y| * |u y| ≤ (1 - y ^ 2) * Kdw' * C :=
      mul_le_mul (mul_le_mul_of_nonneg_left hbdw h1my2_pos) hb0 (abs_nonneg _)
        (mul_nonneg h1my2_pos (le_max_right _ _))
    linarith
  have hW0 : W 0 = 0 := by
    have hnb : (𝓝[>] (-1 : ℝ)).NeBot := nhdsWithin_Ioi_neBot (le_refl (-1 : ℝ))
    have hconst_lim : Tendsto W (𝓝[>] (-1 : ℝ)) (𝓝 (W 0)) := by
      refine tendsto_const_nhds.congr' ?_
      change ∀ᶠ y in 𝓝[>] (-1 : ℝ), W 0 = W y
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1)] with y hy1 hy_gt
      exact (hW_const y ⟨hy_gt, hy1⟩).symm
    exact tendsto_nhds_unique hconst_lim hW_lim
  have hW_zero : ∀ y ∈ Ioo (-1 : ℝ) 1, W y = 0 := fun y hy => (hW_const y hy).trans hW0
  -- Gronwall uniqueness on any compact `[min y₀ y₁, max y₀ y₁] ⊂ (-1, 1)`:
  obtain ⟨y₀, hy₀, hwn_pos⟩ := spin2LegendreMode_exists_pos_on_Ioo hn
  have hwn_ne : wn y₀ ≠ 0 := ne_of_gt hwn_pos
  let c : ℝ := u y₀ / wn y₀
  refine ⟨c, fun y₁ hy₁ => ?_⟩
  let v : ℝ → ℝ := fun y => u y - c * wn y
  have hv_y0 : v y₀ = 0 := by dsimp [v, c]; field_simp [hwn_ne]; ring
  have hdv_eq : ∀ y ∈ Ioo (-1 : ℝ) 1, deriv v y = deriv u y - c * deriv wn y := fun y hy =>
    (((hd y hy).1.hasDerivAt).fun_sub (((hw1 y).hasDerivAt).const_mul c)).deriv
  have hddv_eq : ∀ y ∈ Ioo (-1 : ℝ) 1,
      deriv (deriv v) y = deriv (deriv u) y - c * deriv (deriv wn) y := by
    intro y hy
    have hev : deriv v =ᶠ[𝓝 y] fun s => deriv u s - c * deriv wn s := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with s hs using hdv_eq s hs
    rw [hev.deriv_eq]
    exact (((hd y hy).2.hasDerivAt).fun_sub (((hw2 y).hasDerivAt).const_mul c)).deriv
  have hdv_y0 : deriv v y₀ = 0 := by
    rw [hdv_eq y₀ hy₀]
    have hWy0 : W y₀ = 0 := hW_zero y₀ hy₀
    have h1y0 : 1 - y₀ ^ 2 ≠ 0 := by nlinarith [hy₀.1, hy₀.2]
    dsimp [W, c] at hWy0 ⊢
    have hinner0 : wn y₀ * deriv u y₀ - deriv wn y₀ * u y₀ = 0 :=
      (mul_eq_zero.mp hWy0).resolve_left h1y0
    field_simp [hwn_ne]; linarith
  have hv_ode : ∀ y ∈ Ioo (-1 : ℝ) 1,
      deriv (deriv v) y =
        (2 * y / (1 - y ^ 2)) * deriv v y +
          ((4 - (n : ℝ) * ((n : ℝ) + 1) * (1 - y ^ 2)) / (1 - y ^ 2) ^ 2) * v y := by
    intro y hy
    have h1y : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
    have h1 := hode y hy
    have h2 := hwn_ode y hy
    rw [hddv_eq y hy, hdv_eq y hy]
    dsimp only [v]
    have hlin : -((1 - y ^ 2) * (deriv (deriv u) y - c * deriv (deriv wn) y) -
          2 * y * (deriv u y - c * deriv wn y)) +
        (4 / (1 - y ^ 2) - (n : ℝ) * ((n : ℝ) + 1)) * (u y - c * wn y) = 0 := by
      linear_combination h1 - c * h2
    field_simp [h1y] at hlin ⊢; linarith
  let a : ℝ := min y₀ y₁
  let b : ℝ := max y₀ y₁
  have ha_gt : -1 < a := lt_min hy₀.1 hy₁.1
  have hb_lt : b < 1 := max_lt hy₀.2 hy₁.2
  have hsub_Ioo : Icc a b ⊆ Ioo (-1 : ℝ) 1 := fun y hy =>
    ⟨lt_of_lt_of_le ha_gt hy.1, lt_of_le_of_lt hy.2 hb_lt⟩
  let p : ℝ → ℝ := fun y => 2 * y / (1 - y ^ 2)
  let q : ℝ → ℝ := fun y => (4 - (n : ℝ) * ((n : ℝ) + 1) * (1 - y ^ 2)) / (1 - y ^ 2) ^ 2
  have hp_cont : ContinuousOn p (Icc a b) :=
    (continuousOn_const.mul continuousOn_id).div
      (continuousOn_const.sub (continuousOn_id.pow 2)) fun y hy => by
        have hy' := hsub_Ioo hy; nlinarith [hy'.1, hy'.2]
  have hq_cont : ContinuousOn q (Icc a b) :=
    (continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_const.sub (continuousOn_id.pow 2)))).div
      ((continuousOn_const.sub (continuousOn_id.pow 2)).pow 2) fun y hy => by
        have hy' := hsub_Ioo hy
        exact pow_ne_zero 2 (by nlinarith [hy'.1, hy'.2])
  obtain ⟨Cp, hCp⟩ := isCompact_Icc.exists_bound_of_continuousOn hp_cont
  obtain ⟨Cq, hCq⟩ := isCompact_Icc.exists_bound_of_continuousOn hq_cont
  let K : ℝ := max (max Cp Cq) 0
  have hp_le : ∀ y ∈ Icc a b, |p y| ≤ K := fun y hy =>
    le_trans (by simpa [Real.norm_eq_abs] using hCp y hy)
      (le_trans (le_max_left Cp Cq) (le_max_left _ 0))
  have hq_le : ∀ y ∈ Icc a b, |q y| ≤ K := fun y hy =>
    le_trans (by simpa [Real.norm_eq_abs] using hCq y hy)
      (le_trans (le_max_right Cp Cq) (le_max_left _ 0))
  let E : ℝ → ℝ := fun y => (v y) ^ 2 + (deriv v y) ^ 2
  have hE_y0 : E y₀ = 0 := by simp [E, hv_y0, hdv_y0]
  have hE_nn : ∀ y : ℝ, 0 ≤ E y := fun y => by dsimp [E]; positivity
  have hE_hd : ∀ y ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt E (2 * v y * deriv v y + 2 * deriv v y * deriv (deriv v) y) y := by
    intro y hy
    have hv1_d : HasDerivAt v (deriv v y) y :=
      (((hd y hy).1.sub ((hw1 y).const_mul c)).hasDerivAt)
    have hdv_d : DifferentiableAt ℝ (deriv v) y := by
      have hev : deriv v =ᶠ[𝓝 y] fun s => deriv u s - c * deriv wn s := by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with s hs using hdv_eq s hs
      exact ((hd y hy).2.sub ((hw2 y).const_mul c)).congr_of_eventuallyEq hev
    convert ((hv1_d.fun_pow 2).fun_add (hdv_d.hasDerivAt.fun_pow 2)) using 1
    simp
  let L : ℝ := 1 + 3 * K
  have hE'_bound : ∀ y ∈ Icc a b, |deriv E y| ≤ L * E y := by
    intro y hy
    rw [(hE_hd y (hsub_Ioo hy)).deriv, hv_ode y (hsub_Ioo hy)]
    change |2 * v y * deriv v y + 2 * deriv v y * (p y * deriv v y + q y * v y)| ≤
      (1 + 3 * K) * ((v y) ^ 2 + (deriv v y) ^ 2)
    have htri : |2 * v y * deriv v y + 2 * deriv v y * (p y * deriv v y + q y * v y)| ≤
        |2 * v y * deriv v y| + |p y| * (2 * (deriv v y) ^ 2) +
          |q y| * |2 * v y * deriv v y| := by
      have h1 : 2 * v y * deriv v y + 2 * deriv v y * (p y * deriv v y + q y * v y) =
          (2 * v y * deriv v y + p y * (2 * (deriv v y) ^ 2)) +
            q y * (2 * v y * deriv v y) := by ring
      rw [h1]
      have ha1 := abs_add_le (2 * v y * deriv v y + p y * (2 * (deriv v y) ^ 2))
        (q y * (2 * v y * deriv v y))
      have ha2 := abs_add_le (2 * v y * deriv v y) (p y * (2 * (deriv v y) ^ 2))
      rw [abs_mul (q y) (2 * v y * deriv v y)] at ha1
      rw [abs_mul (p y) (2 * (deriv v y) ^ 2),
          abs_of_nonneg (by positivity : 0 ≤ 2 * (deriv v y) ^ 2)] at ha2
      linarith
    have hamgm : |2 * v y * deriv v y| ≤ (v y) ^ 2 + (deriv v y) ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (v y + deriv v y), sq_nonneg (v y - deriv v y)]
    have hp_b := mul_le_mul_of_nonneg_right (hp_le y hy) (by positivity : 0 ≤ 2 * (deriv v y) ^ 2)
    have hq_b := mul_le_mul_of_nonneg_right (hq_le y hy) (abs_nonneg (2 * v y * deriv v y))
    have hK_nn : 0 ≤ K := le_max_right _ _
    nlinarith [sq_nonneg (v y), sq_nonneg (deriv v y), abs_nonneg (2 * v y * deriv v y)]
  have hv_y1 : v y₁ = 0 := by
    rcases le_total y₀ y₁ with hle | hge
    · have ha_eq : a = y₀ := min_eq_left hle
      have hb_eq : b = y₁ := max_eq_right hle
      let Φ : ℝ → ℝ := fun y => Real.exp (-L * (y - y₀)) * E y
      have hΦ_hd : ∀ y ∈ Ioo (-1 : ℝ) 1,
          HasDerivAt Φ (Real.exp (-L * (y - y₀)) * (deriv E y - L * E y)) y := by
        intro y hy
        have hexp : HasDerivAt (fun s => Real.exp (-L * (s - y₀)))
            (Real.exp (-L * (y - y₀)) * (-L)) y := by
          have hlin : HasDerivAt (fun s => -L * (s - y₀)) (-L) y := by
            simpa using (((hasDerivAt_id y).sub_const y₀).const_mul (-L))
          simpa [Function.comp_def] using (Real.hasDerivAt_exp (-L * (y - y₀))).comp y hlin
        convert hexp.fun_mul (hE_hd y hy) using 1
        rw [(hE_hd y hy).deriv]; ring
      have hΦ_anti : AntitoneOn Φ (Icc a b) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
          (fun y hy => (hΦ_hd y (hsub_Ioo hy)).continuousAt.continuousWithinAt)
          (fun y hy => (hΦ_hd y (hsub_Ioo (interior_subset hy))).differentiableAt.differentiableWithinAt) ?_
        intro y hy
        have hy_Icc : y ∈ Icc a b := interior_subset hy
        rw [(hΦ_hd y (hsub_Ioo hy_Icc)).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
          (by linarith [(abs_le.mp (hE'_bound y hy_Icc)).2])
      have hle_Φ : Φ y₁ ≤ Φ y₀ :=
        hΦ_anti (by rw [ha_eq, hb_eq]; exact ⟨le_rfl, hle⟩)
          (by rw [ha_eq, hb_eq]; exact ⟨hle, le_rfl⟩) hle
      have hΦ0 : Φ y₀ = 0 := by simp [Φ, hE_y0]
      have hΦ1_nn : 0 ≤ Φ y₁ := mul_nonneg (le_of_lt (Real.exp_pos _)) (hE_nn y₁)
      have hEy1 : E y₁ = 0 :=
        (mul_eq_zero.mp (by linarith : Φ y₁ = 0)).resolve_left (ne_of_gt (Real.exp_pos _))
      dsimp [E] at hEy1; nlinarith [sq_nonneg (v y₁), sq_nonneg (deriv v y₁)]
    · have ha_eq : a = y₁ := min_eq_right hge
      have hb_eq : b = y₀ := max_eq_left hge
      let Ψ : ℝ → ℝ := fun y => Real.exp (L * (y - y₀)) * E y
      have hΨ_hd : ∀ y ∈ Ioo (-1 : ℝ) 1,
          HasDerivAt Ψ (Real.exp (L * (y - y₀)) * (deriv E y + L * E y)) y := by
        intro y hy
        have hexp : HasDerivAt (fun s => Real.exp (L * (s - y₀)))
            (Real.exp (L * (y - y₀)) * L) y := by
          have hlin : HasDerivAt (fun s => L * (s - y₀)) L y := by
            simpa using (((hasDerivAt_id y).sub_const y₀).const_mul L)
          simpa [Function.comp_def] using (Real.hasDerivAt_exp (L * (y - y₀))).comp y hlin
        convert hexp.fun_mul (hE_hd y hy) using 1
        rw [(hE_hd y hy).deriv]; ring
      have hΨ_mono : MonotoneOn Ψ (Icc a b) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
          (fun y hy => (hΨ_hd y (hsub_Ioo hy)).continuousAt.continuousWithinAt)
          (fun y hy => (hΨ_hd y (hsub_Ioo (interior_subset hy))).differentiableAt.differentiableWithinAt) ?_
        intro y hy
        have hy_Icc : y ∈ Icc a b := interior_subset hy
        rw [(hΨ_hd y (hsub_Ioo hy_Icc)).deriv]
        exact mul_nonneg (le_of_lt (Real.exp_pos _))
          (by linarith [(abs_le.mp (hE'_bound y hy_Icc)).1])
      have hle_Ψ : Ψ y₁ ≤ Ψ y₀ :=
        hΨ_mono (by rw [ha_eq, hb_eq]; exact ⟨le_rfl, hge⟩)
          (by rw [ha_eq, hb_eq]; exact ⟨hge, le_rfl⟩) hge
      have hΨ0 : Ψ y₀ = 0 := by simp [Ψ, hE_y0]
      have hΨ1_nn : 0 ≤ Ψ y₁ := mul_nonneg (le_of_lt (Real.exp_pos _)) (hE_nn y₁)
      have hEy1 : E y₁ = 0 :=
        (mul_eq_zero.mp (by linarith : Ψ y₁ = 0)).resolve_left (ne_of_gt (Real.exp_pos _))
      dsimp [E] at hEy1; nlinarith [sq_nonneg (v y₁), sq_nonneg (deriv v y₁)]
  dsimp [v] at hv_y1; linarith

end SmoothS2TransversePert4

/-! #### 5.3 Main two-chart `C^∞(S²)` classification theorems (`n ≥ 2` and `n = 1`) &
nonlinear stationary vacuum horizon-collar first-difference classification -/

namespace SmoothS2TransversePert4

lemma cyl_add {n : ℕ} (H₁ H₂ : SmoothS2TransversePert4 n) (x : Vec4) :
    (H₁.add H₂).cyl x = H₁.cyl x + H₂.cyl x := by
  unfold cyl pullbackSym2_4 add
  dsimp only
  rw [Matrix.mul_add, Matrix.add_mul]

lemma cyl_smul {n : ℕ} (c : ℝ) (H : SmoothS2TransversePert4 n) (x : Vec4) :
    (H.smul c).cyl x = c • H.cyl x := by
  unfold cyl pullbackSym2_4 smul
  dsimp only
  rw [Matrix.mul_smul, Matrix.smul_mul]

lemma cyl_sub {n : ℕ} (H₁ H₂ : SmoothS2TransversePert4 n) (x : Vec4) :
    (H₁.sub H₂).cyl x = H₁.cyl x - H₂.cyl x := by
  unfold sub
  rw [cyl_add, cyl_smul]
  ext i j; simp [sub_eq_add_neg]

lemma linearizedRicci4_add {n : ℕ} (H₁ H₂ : SmoothS2TransversePert4 n)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (b : Bool)
    (h₁ : ∀ z : Vec4, ∀ μ ν : Fin 4,
      linearizedRicci4 (nhekStereoMetric4 b a₀) (H₁.chart b) z μ ν = 0)
    (h₂ : ∀ z : Vec4, ∀ μ ν : Fin 4,
      linearizedRicci4 (nhekStereoMetric4 b a₀) (H₂.chart b) z μ ν = 0) :
    ∀ z : Vec4, ∀ μ ν : Fin 4,
      linearizedRicci4 (nhekStereoMetric4 b a₀) ((H₁.add H₂).chart b) z μ ν = 0 := by
  intro z μ ν
  have hvac := satisfiesEinsteinVacuum4_nhekStereoMetric4 ha₀ b
  have hdet := ne_of_lt (hvac.lorentzian z (Set.mem_univ z)).det_neg
  have h2top : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  rw [linearizedRicci4_eq_palatiniRicci4 isOpen_univ (Set.mem_univ z)
    (fun p q => (hvac.smooth p q).of_le h2top)
    (fun p q => ((H₁.add H₂).smooth b p q).contDiffOn.of_le h2top) hdet μ ν]
  change palatiniRicci4 (nhekStereoMetric4 b a₀) (fun w => H₁.chart b w + H₂.chart b w) z μ ν = 0
  rw [palatiniRicci4_add isOpen_univ (Set.mem_univ z)
    (fun p q => (hvac.smooth p q).of_le h2top)
    (fun p q => (H₁.smooth b p q).contDiffOn.of_le h2top)
    (fun p q => (H₂.smooth b p q).contDiffOn.of_le h2top) hdet μ ν,
    ← linearizedRicci4_eq_palatiniRicci4 isOpen_univ (Set.mem_univ z)
      (fun p q => (hvac.smooth p q).of_le h2top)
      (fun p q => (H₁.smooth b p q).contDiffOn.of_le h2top) hdet μ ν,
    ← linearizedRicci4_eq_palatiniRicci4 isOpen_univ (Set.mem_univ z)
      (fun p q => (hvac.smooth p q).of_le h2top)
      (fun p q => (H₂.smooth b p q).contDiffOn.of_le h2top) hdet μ ν,
    h₁ z μ ν, h₂ z μ ν, add_zero]

lemma linearizedRicci4_smul {n : ℕ} (c : ℝ) (H : SmoothS2TransversePert4 n)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (b : Bool)
    (h : ∀ z : Vec4, ∀ μ ν : Fin 4,
      linearizedRicci4 (nhekStereoMetric4 b a₀) (H.chart b) z μ ν = 0) :
    ∀ z : Vec4, ∀ μ ν : Fin 4,
      linearizedRicci4 (nhekStereoMetric4 b a₀) ((H.smul c).chart b) z μ ν = 0 := by
  intro z μ ν
  have hvac := satisfiesEinsteinVacuum4_nhekStereoMetric4 ha₀ b
  have hdet := ne_of_lt (hvac.lorentzian z (Set.mem_univ z)).det_neg
  have h2top : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  rw [linearizedRicci4_eq_palatiniRicci4 isOpen_univ (Set.mem_univ z)
    (fun p q => (hvac.smooth p q).of_le h2top)
    (fun p q => ((H.smul c).smooth b p q).contDiffOn.of_le h2top) hdet μ ν]
  change palatiniRicci4 (nhekStereoMetric4 b a₀) (fun w => c • H.chart b w) z μ ν = 0
  rw [palatiniRicci4_smul_field isOpen_univ (Set.mem_univ z)
    (fun p q => (hvac.smooth p q).of_le h2top)
    (fun p q => (H.smooth b p q).contDiffOn.of_le h2top) hdet c μ ν,
    ← linearizedRicci4_eq_palatiniRicci4 isOpen_univ (Set.mem_univ z)
      (fun p q => (hvac.smooth p q).of_le h2top)
      (fun p q => (H.smooth b p q).contDiffOn.of_le h2top) hdet μ ν,
    h z μ ν, mul_zero]

lemma linearizedRicci4_sub {n : ℕ} (H₁ H₂ : SmoothS2TransversePert4 n)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (b : Bool)
    (h₁ : ∀ z : Vec4, ∀ μ ν : Fin 4,
      linearizedRicci4 (nhekStereoMetric4 b a₀) (H₁.chart b) z μ ν = 0)
    (h₂ : ∀ z : Vec4, ∀ μ ν : Fin 4,
      linearizedRicci4 (nhekStereoMetric4 b a₀) (H₂.chart b) z μ ν = 0) :
    ∀ z : Vec4, ∀ μ ν : Fin 4,
      linearizedRicci4 (nhekStereoMetric4 b a₀) ((H₁.sub H₂).chart b) z μ ν = 0 :=
  linearizedRicci4_add H₁ (H₂.smul (-1)) ha₀ b h₁ (linearizedRicci4_smul (-1) H₂ ha₀ b h₂)

end SmoothS2TransversePert4

/-- Difference `f₁ - f₂ ∈ C^∞(S²)`. -/
def SmoothS2Func.sub (f₁ f₂ : SmoothS2Func) : SmoothS2Func where
  chart := fun b X Y => f₁.chart b X Y - f₂.chart b X Y
  smooth := fun b => (f₁.smooth b).sub (f₂.smooth b)
  chart_compat := fun X Y h => by simp [f₁.chart_compat X Y h, f₂.chart_compat X Y h]

lemma nhekFirstOrderGaugeStereoVec4_sub (isNorth : Bool) (f₁ f₂ : SmoothS2Func) (z : Vec4) :
    nhekFirstOrderGaugeStereoVec4 isNorth (f₁.sub f₂) z =
      nhekFirstOrderGaugeStereoVec4 isNorth f₁ z -
        nhekFirstOrderGaugeStereoVec4 isNorth f₂ z := by
  have hpy : pderivY ((f₁.sub f₂).chart isNorth) (z 2) (z 3) =
      pderivY (f₁.chart isNorth) (z 2) (z 3) - pderivY (f₂.chart isNorth) (z 2) (z 3) :=
    ((hasDerivAt_pderivY (f₁.smooth isNorth) (z 2) (z 3)).fun_sub
      (hasDerivAt_pderivY (f₂.smooth isNorth) (z 2) (z 3))).deriv
  have hpp : pderivPhi ((f₁.sub f₂).chart isNorth) (z 2) (z 3) =
      pderivPhi (f₁.chart isNorth) (z 2) (z 3) - pderivPhi (f₂.chart isNorth) (z 2) (z 3) :=
    ((hasDerivAt_pderivPhi (f₁.smooth isNorth) (z 2) (z 3)).fun_sub
      (hasDerivAt_pderivPhi (f₂.smooth isNorth) (z 2) (z 3))).deriv
  ext i
  fin_cases i <;>
  · simp only [nhekFirstOrderGaugeStereoVec4, hpy, hpp, PiLp.sub_apply]
    dsimp [SmoothS2Func.sub]
    ring

lemma nhekFirstOrderGaugeStereoPert4_sub (isNorth : Bool) (a₀ : ℝ)
    (f₁ f₂ : SmoothS2Func) (z : Vec4) :
    nhekFirstOrderGaugeStereoPert4 isNorth a₀ (f₁.sub f₂) z =
      nhekFirstOrderGaugeStereoPert4 isNorth a₀ f₁ z -
        nhekFirstOrderGaugeStereoPert4 isNorth a₀ f₂ z := by
  have hd1 : ∀ σ : Fin 4,
      DifferentiableAt ℝ (fun w => nhekFirstOrderGaugeStereoVec4 isNorth f₁ w σ) z := fun σ =>
    (((contDiff_coord4 (n := 1) σ).comp
      ((contDiff_nhekFirstOrderGaugeStereoVec4 isNorth f₁).of_le (by simp))).differentiable
      one_ne_zero) z
  have hd2 : ∀ σ : Fin 4,
      DifferentiableAt ℝ (fun w => nhekFirstOrderGaugeStereoVec4 isNorth f₂ w σ) z := fun σ =>
    (((contDiff_coord4 (n := 1) σ).comp
      ((contDiff_nhekFirstOrderGaugeStereoVec4 isNorth f₂).of_le (by simp))).differentiable
      one_ne_zero) z
  have hp_sub : ∀ (a σ : Fin 4),
      pderiv4 a (fun w => nhekFirstOrderGaugeStereoVec4 isNorth (f₁.sub f₂) w σ) z =
        pderiv4 a (fun w => nhekFirstOrderGaugeStereoVec4 isNorth f₁ w σ) z -
          pderiv4 a (fun w => nhekFirstOrderGaugeStereoVec4 isNorth f₂ w σ) z := by
    intro a σ
    have hfn : (fun w => nhekFirstOrderGaugeStereoVec4 isNorth (f₁.sub f₂) w σ) =
        fun w => nhekFirstOrderGaugeStereoVec4 isNorth f₁ w σ -
          nhekFirstOrderGaugeStereoVec4 isNorth f₂ w σ := by
      ext w; rw [nhekFirstOrderGaugeStereoVec4_sub]; rfl
    rw [hfn, pderiv4_sub (hd1 σ) (hd2 σ) a]
  ext μ ν
  simp only [nhekFirstOrderGaugeStereoPert4, Matrix.of_apply, Matrix.sub_apply,
    lieDerivMetric4, Fin.sum_univ_four, hp_sub]
  simp only [nhekFirstOrderGaugeStereoVec4_sub, PiLp.sub_apply]
  ring

/-- **2D real parameter uniqueness (`dim_ℝ = 2`) of `nhekSpin2EigenS2Pert4` on `S²`**: -/
theorem nhekSpin2EigenS2Pert4_unique {a₀ : ℝ} (ha₀ : 0 < a₀) {n : ℕ} (hn : 2 ≤ n)
    (c₁ c₂ c₁' c₂' : ℝ) :
    nhekSpin2EigenS2Pert4 a₀ n c₁ c₂ = nhekSpin2EigenS2Pert4 a₀ n c₁' c₂' ↔
      (c₁ = c₁' ∧ c₂ = c₂') := by
  constructor
  · intro heq
    exact (nhekSpin2EigenStereoPert4_unique ha₀ hn true c₁ c₂ c₁' c₂').mp fun z =>
      congr_fun (congr_fun (congr_arg SmoothS2TransversePert4.chart heq) true) z
  · rintro ⟨rfl, rfl⟩; rfl

/-- **Main Two-Chart `C^∞(S²)` Higher-Order (`n ≥ 2`) Transverse Vacuum Classification (`iff`)**:
Without assuming axisymmetry (`∂_φ = 0` is derived from two-chart `S²` polar pole smoothness),
analyticity, or trace-vanishing (`τ_n = 0` is derived from the `(r, r)` vacuum equation), an
order-`n` (`n ≥ 2`) two-chart `C^∞(S²)` transverse Gaussian-null perturbation
`H : SmoothS2TransversePert4 n` solves `linearizedRicci4 (nhekStereoMetric4 b a₀) (H.chart b) = 0`
on `S²` if and only if `H = nhekSpin2EigenS2Pert4 a₀ n c₁ c₂` for `(c₁, c₂) ∈ ℝ²` (unique by
`nhekSpin2EigenS2Pert4_unique`). -/
theorem nhek_s2_higher_order_classification {a₀ : ℝ} (ha₀ : 0 < a₀) {n : ℕ} (hn : 2 ≤ n)
    (H : SmoothS2TransversePert4 n) :
    (∀ (b : Bool) (z : Vec4) (μ ν : Fin 4),
      linearizedRicci4 (nhekStereoMetric4 b a₀) (H.chart b) z μ ν = 0) ↔
    (∃ c₁ c₂ : ℝ, H = nhekSpin2EigenS2Pert4 a₀ n c₁ c₂) := by
  have ha : a₀ ≠ 0 := ne_of_gt ha₀
  constructor
  · intro hlin
    have htau0 := H.tau_eq_zero_of_higher ha₀ hn (hlin true)
    have hspin := H.spin2Op_w1_w2_eq_zero ha₀ (by omega) (hlin true) htau0
    obtain ⟨_, hconst⟩ := H.axisymmetric_w1_w2 ha₀ hspin
    obtain ⟨hdiff, hode1, hode2⟩ := H.radial_slice_smooth_and_ode ha₀ hspin
    obtain ⟨hc1_S, hc2_S⟩ := H.contDiff_polarW1_W2 false ha
    obtain ⟨C1, hC1_nn, hb1⟩ := SmoothS2TransversePert4.polar_hemisphere_bounds false hc1_S
      (fun y hy φ => (H.w1_w2_eq_polar false ha hy φ).1)
    obtain ⟨C2, hC2_nn, hb2⟩ := SmoothS2TransversePert4.polar_hemisphere_bounds false hc2_S
      (fun y hy φ => (H.w1_w2_eq_polar false ha hy φ).2)
    have h0_Icc : (0 : ℝ) ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨le_rfl, by positivity⟩
    have hlim1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Ioo (-1 : ℝ) 0,
        |H.w1 a₀ y 0| ≤ C ∧
          |(1 - y ^ 2) * deriv (fun s => H.w1 a₀ s 0) y| ≤
            2 * C * Real.sqrt ((1 + y) / (1 - y)) := by
      refine ⟨C1, hC1_nn, fun y hy => ?_⟩
      have hb := hb1 y ⟨hy.1, lt_trans hy.2 zero_lt_one⟩
        (by simp [poleSign]; linarith [hy.2]) 0 h0_Icc
      refine ⟨hb.1, ?_⟩
      simpa only [pderivY, poleSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul, sub_neg_eq_add,
        ← sub_eq_add_neg] using hb.2.2
    have hlim2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Ioo (-1 : ℝ) 0,
        |H.w2 a₀ y 0| ≤ C ∧
          |(1 - y ^ 2) * deriv (fun s => H.w2 a₀ s 0) y| ≤
            2 * C * Real.sqrt ((1 + y) / (1 - y)) := by
      refine ⟨C2, hC2_nn, fun y hy => ?_⟩
      have hb := hb2 y ⟨hy.1, lt_trans hy.2 zero_lt_one⟩
        (by simp [poleSign]; linarith [hy.2]) 0 h0_Icc
      refine ⟨hb.1, ?_⟩
      simpa only [pderivY, poleSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul, sub_neg_eq_add,
        ← sub_eq_add_neg] using hb.2.2
    obtain ⟨c₁, hc₁⟩ := SmoothS2TransversePert4.spin2RadialODE_higher_Ioo_eq_mode hn
      (fun y hy => ⟨(hdiff y hy).1, (hdiff y hy).2.1⟩) hode1 hlim1
    obtain ⟨c₂, hc₂⟩ := SmoothS2TransversePert4.spin2RadialODE_higher_Ioo_eq_mode hn
      (fun y hy => ⟨(hdiff y hy).2.2.1, (hdiff y hy).2.2.2⟩) hode2 hlim2
    have hq11_eq : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ, H.q11 a₀ y φ = nhekEigenQ11 n c₁ c₂ y := by
      intro y hy φ
      rw [← (nhekSpin2Inv_rot (H.q11 a₀) (H.q12 a₀) y φ).1,
          (nhekEigenQ_eq_nhekSpin2Inv n c₁ c₂ y φ).1]
      change nhekSpin2InvQ11 (H.w1 a₀) (H.w2 a₀) y φ = _
      unfold nhekSpin2InvQ11
      rw [(hconst y hy φ).1, (hconst y hy φ).2, hc₁ y hy, hc₂ y hy]
    have hq12_eq : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ, H.q12 a₀ y φ = nhekEigenQ12 n c₁ c₂ y := by
      intro y hy φ
      rw [← (nhekSpin2Inv_rot (H.q11 a₀) (H.q12 a₀) y φ).2,
          (nhekEigenQ_eq_nhekSpin2Inv n c₁ c₂ y φ).2]
      change nhekSpin2InvQ12 (H.w1 a₀) (H.w2 a₀) y φ = _
      unfold nhekSpin2InvQ12
      rw [(hconst y hy φ).1, (hconst y hy φ).2, hc₁ y hy, hc₂ y hy]
    let E := nhekSpin2EigenS2Pert4 a₀ n c₁ c₂
    let D := H.sub E
    have hE_cyl : ∀ x ∈ nhekDomain4, E.cyl x = nhekSpin2EigenPert4 a₀ n c₁ c₂ x := by
      intro x hx
      unfold SmoothS2TransversePert4.cyl
      dsimp only [E, nhekSpin2EigenS2Pert4, nhekSpin2EigenStereoPert4]
      rw [pullback_cylToStereo4_eq true (nhekSpin2EigenPolarData4 a₀ n c₁ c₂) hx,
          cylSym2OfPolarData4_nhekSpin2Eigen]
    have hD_lin := H.linearizedRicci4_sub E ha₀ true (hlin true)
      (linearizedRicci4_nhekSpin2EigenStereoPert4_eq_zero ha₀ hn c₁ c₂ true)
    have hD_zero : D = SmoothS2TransversePert4.zero n := by
      refine D.eq_zero_of_tau_q11_q12_eq_zero ha₀ (by omega) hD_lin ?_ ?_ ?_
      · intro y hy φ
        have hx : mkVec4 0 1 y φ ∈ nhekDomain4 := abs_lt.mpr hy
        have hgyy : extKerrGyy a₀ y ≠ 0 := ne_of_gt (extKerrGyy_pos ha₀ hx)
        have hgpp : extKerrGpp a₀ y ≠ 0 := ne_of_gt (extKerrGpp_pos ha₀ hx)
        unfold SmoothS2TransversePert4.tau
        rw [H.cyl_sub E (mkVec4 0 1 y φ), hE_cyl _ hx]
        have htr := htau0 y hy φ
        unfold SmoothS2TransversePert4.tau at htr
        simp only [Matrix.sub_apply, nhekSpin2EigenPert4, nhekTransversePert4,
          mkVec4_one, mkVec4_two, one_pow, one_mul, zero_div, add_zero,
          Matrix.of_apply, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
        field_simp [hgyy, hgpp] at htr ⊢
        linarith
      · intro y hy φ
        have hx : mkVec4 0 1 y φ ∈ nhekDomain4 := abs_lt.mpr hy
        have hgyy : extKerrGyy a₀ y ≠ 0 := ne_of_gt (extKerrGyy_pos ha₀ hx)
        have hgpp : extKerrGpp a₀ y ≠ 0 := ne_of_gt (extKerrGpp_pos ha₀ hx)
        unfold SmoothS2TransversePert4.q11
        rw [H.cyl_sub E (mkVec4 0 1 y φ), hE_cyl _ hx]
        have hq := hq11_eq y hy φ
        unfold SmoothS2TransversePert4.q11 at hq
        simp only [Matrix.sub_apply, nhekSpin2EigenPert4, nhekTransversePert4,
          mkVec4_one, mkVec4_two, one_pow, one_mul, zero_div, add_zero,
          Matrix.of_apply, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
        field_simp [hgyy, hgpp] at hq ⊢
        linarith
      · intro y hy φ
        have hx : mkVec4 0 1 y φ ∈ nhekDomain4 := abs_lt.mpr hy
        have ha2 : 2 * a₀ ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 ha)
        unfold SmoothS2TransversePert4.q12
        rw [H.cyl_sub E (mkVec4 0 1 y φ), hE_cyl _ hx]
        have hq := hq12_eq y hy φ
        unfold SmoothS2TransversePert4.q12 at hq
        simp only [Matrix.sub_apply, nhekSpin2EigenPert4, nhekTransversePert4,
          mkVec4_one, mkVec4_two, one_pow, one_mul,
          Matrix.of_apply, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
        field_simp [ha2] at hq ⊢
        linarith
    exact ⟨c₁, c₂, SmoothS2TransversePert4.eq_of_sub_eq_zero hD_zero⟩
  · rintro ⟨c₁, c₂, rfl⟩ b z μ ν
    exact linearizedRicci4_nhekSpin2EigenStereoPert4_eq_zero ha₀ hn c₁ c₂ b z μ ν

/-- **Two-Chart `C^∞(S²)` First-Order (`n = 1`) Trace-Free Rigidity (`iff`)**:
Without assuming axisymmetry or analyticity, an `n = 1` two-chart `C^∞(S²)` transverse perturbation
`H : SmoothS2TransversePert4 1` with vanishing horizon expansion trace on `S²` solves
`linearizedRicci4 (nhekStereoMetric4 b a₀) (H.chart b) = 0` iff `H = 0`. -/
theorem nhek_s2_first_order_trace_free_rigidity {a₀ : ℝ} (ha₀ : 0 < a₀)
    (H : SmoothS2TransversePert4 1) :
    ((∀ (b : Bool) (z : Vec4) (μ ν : Fin 4),
        linearizedRicci4 (nhekStereoMetric4 b a₀) (H.chart b) z μ ν = 0) ∧
      (∀ (b : Bool) (X Y : ℝ), nhekStereoHorizonTrace a₀ (H.chart b) X Y = 0)) ↔
    H = SmoothS2TransversePert4.zero 1 := by
  have ha : a₀ ≠ 0 := ne_of_gt ha₀
  constructor
  · rintro ⟨hlin, htr⟩
    have htau0 : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ, H.tau a₀ y φ = 0 := by
      intro y hy φ
      rw [H.tau_eq_stereoHorizonTrace ha true hy φ, htr true]
    have hspin := H.spin2Op_w1_w2_eq_zero ha₀ (le_refl 1) (hlin true) htau0
    obtain ⟨_, hconst⟩ := H.axisymmetric_w1_w2 ha₀ hspin
    obtain ⟨hdiff, hode1, hode2⟩ := H.radial_slice_smooth_and_ode ha₀ hspin
    have h0_Icc : (0 : ℝ) ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨le_rfl, by positivity⟩
    obtain ⟨hc1_N, hc2_N⟩ := H.contDiff_polarW1_W2 true ha
    obtain ⟨hc1_S, hc2_S⟩ := H.contDiff_polarW1_W2 false ha
    obtain ⟨CN1, hCN1_nn, hbN1⟩ := SmoothS2TransversePert4.polar_hemisphere_bounds true hc1_N
      (fun y hy φ => (H.w1_w2_eq_polar true ha hy φ).1)
    obtain ⟨CN2, hCN2_nn, hbN2⟩ := SmoothS2TransversePert4.polar_hemisphere_bounds true hc2_N
      (fun y hy φ => (H.w1_w2_eq_polar true ha hy φ).2)
    obtain ⟨CS1, hCS1_nn, hbS1⟩ := SmoothS2TransversePert4.polar_hemisphere_bounds false hc1_S
      (fun y hy φ => (H.w1_w2_eq_polar false ha hy φ).1)
    obtain ⟨CS2, hCS2_nn, hbS2⟩ := SmoothS2TransversePert4.polar_hemisphere_bounds false hc2_S
      (fun y hy φ => (H.w1_w2_eq_polar false ha hy φ).2)
    have hu1_zero := SmoothS2TransversePert4.spin2RadialODE_n1_Ioo_eq_zero
      (fun y hy => ⟨(hdiff y hy).1, (hdiff y hy).2.1⟩) hode1
      ⟨CN1, hCN1_nn, fun y hy => by
        have hb := hbN1 y ⟨lt_trans (by norm_num) hy.1, hy.2⟩
          (by simp [poleSign]; linarith [hy.1]) 0 h0_Icc
        exact ⟨hb.1, by simpa only [pderivY, poleSign, ↓reduceIte, one_mul] using hb.2.2⟩⟩
      ⟨CS1, hCS1_nn, fun y hy => by
        have hb := hbS1 y ⟨hy.1, lt_trans hy.2 zero_lt_one⟩
          (by simp [poleSign]; linarith [hy.2]) 0 h0_Icc
        exact ⟨hb.1, by simpa only [pderivY, poleSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul,
          sub_neg_eq_add, ← sub_eq_add_neg] using hb.2.2⟩⟩
    have hu2_zero := SmoothS2TransversePert4.spin2RadialODE_n1_Ioo_eq_zero
      (fun y hy => ⟨(hdiff y hy).2.2.1, (hdiff y hy).2.2.2⟩) hode2
      ⟨CN2, hCN2_nn, fun y hy => by
        have hb := hbN2 y ⟨lt_trans (by norm_num) hy.1, hy.2⟩
          (by simp [poleSign]; linarith [hy.1]) 0 h0_Icc
        exact ⟨hb.1, by simpa only [pderivY, poleSign, ↓reduceIte, one_mul] using hb.2.2⟩⟩
      ⟨CS2, hCS2_nn, fun y hy => by
        have hb := hbS2 y ⟨hy.1, lt_trans hy.2 zero_lt_one⟩
          (by simp [poleSign]; linarith [hy.2]) 0 h0_Icc
        exact ⟨hb.1, by simpa only [pderivY, poleSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul,
          sub_neg_eq_add, ← sub_eq_add_neg] using hb.2.2⟩⟩
    have hq11_0 : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ, H.q11 a₀ y φ = 0 := by
      intro y hy φ
      rw [← (nhekSpin2Inv_rot (H.q11 a₀) (H.q12 a₀) y φ).1]
      change nhekSpin2InvQ11 (H.w1 a₀) (H.w2 a₀) y φ = 0
      unfold nhekSpin2InvQ11
      rw [(hconst y hy φ).1, (hconst y hy φ).2, hu1_zero y hy, hu2_zero y hy]; ring
    have hq12_0 : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ, H.q12 a₀ y φ = 0 := by
      intro y hy φ
      rw [← (nhekSpin2Inv_rot (H.q11 a₀) (H.q12 a₀) y φ).2]
      change nhekSpin2InvQ12 (H.w1 a₀) (H.w2 a₀) y φ = 0
      unfold nhekSpin2InvQ12
      rw [(hconst y hy φ).1, (hconst y hy φ).2, hu1_zero y hy, hu2_zero y hy]; ring
    exact H.eq_zero_of_tau_q11_q12_eq_zero ha₀ (le_refl 1) (hlin true) htau0 hq11_0 hq12_0
  · rintro rfl
    refine ⟨fun b z μ ν => ?_, fun b X Y => ?_⟩
    · have h0_eq : (SmoothS2TransversePert4.zero 1).chart b =
          ((nhekKerrFirstOrderS2Pert4 a₀).smul 0).chart b := by
        ext w i j; simp [SmoothS2TransversePert4.zero, SmoothS2TransversePert4.smul]
      rw [h0_eq]
      exact (nhekKerrFirstOrderS2Pert4 a₀).linearizedRicci4_smul 0 ha₀ b
        (linearizedRicci4_nhekKerrFirstOrderStereoPert4_eq_zero ha₀ b) z μ ν
    · simp [nhekStereoHorizonTrace, SmoothS2TransversePert4.zero]

/-- **Two-Chart `C^∞(S²)` First-Order (`n = 1`) Constant-Trace Kerr Classification (`iff`)**:
An `n = 1` two-chart `C^∞(S²)` transverse perturbation `H : SmoothS2TransversePert4 1` with constant
horizon expansion trace across `S²` solves `linearizedRicci4 = 0` iff `H` lies in the 1-dimensional
boosted extremal Kerr line `ℝ • nhekKerrFirstOrderS2Pert4 a₀`. -/
theorem nhek_s2_first_order_constant_trace_classification {a₀ : ℝ} (ha₀ : 0 < a₀)
    (H : SmoothS2TransversePert4 1) :
    ((∀ (b : Bool) (z : Vec4) (μ ν : Fin 4),
        linearizedRicci4 (nhekStereoMetric4 b a₀) (H.chart b) z μ ν = 0) ∧
      (∃ τ₀ : ℝ, ∀ (b : Bool) (X Y : ℝ), nhekStereoHorizonTrace a₀ (H.chart b) X Y = τ₀)) ↔
    (∃ c : ℝ, H = (nhekKerrFirstOrderS2Pert4 a₀).smul c) := by
  have ha : a₀ ≠ 0 := ne_of_gt ha₀
  constructor
  · rintro ⟨hlin, ⟨τ₀, htr⟩⟩
    let c : ℝ := (a₀ / 2) * τ₀
    let K := (nhekKerrFirstOrderS2Pert4 a₀).smul c
    let D := H.sub K
    have hK_lin : ∀ (b : Bool) (z : Vec4) (μ ν : Fin 4),
        linearizedRicci4 (nhekStereoMetric4 b a₀) (K.chart b) z μ ν = 0 :=
      fun b => (nhekKerrFirstOrderS2Pert4 a₀).linearizedRicci4_smul c ha₀ b
        (linearizedRicci4_nhekKerrFirstOrderStereoPert4_eq_zero ha₀ b)
    have hD_lin : ∀ (b : Bool) (z : Vec4) (μ ν : Fin 4),
        linearizedRicci4 (nhekStereoMetric4 b a₀) (D.chart b) z μ ν = 0 :=
      fun b => H.linearizedRicci4_sub K ha₀ b (hlin b) (hK_lin b)
    have hD_tr : ∀ (b : Bool) (X Y : ℝ), nhekStereoHorizonTrace a₀ (D.chart b) X Y = 0 := by
      intro b X Y
      have hK_tr := nhekStereoHorizonTrace_kerrFirstOrder ha b X Y
      have h1 : nhekStereoHorizonTrace a₀ (D.chart b) X Y =
          nhekStereoHorizonTrace a₀ (H.chart b) X Y -
            c * nhekStereoHorizonTrace a₀ (nhekKerrFirstOrderStereoPert4 b a₀) X Y := by
        unfold nhekStereoHorizonTrace
        simp only [D, K, SmoothS2TransversePert4.sub_chart, SmoothS2TransversePert4.smul,
          nhekKerrFirstOrderS2Pert4, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [h1, htr b X Y, hK_tr]
      dsimp [c]; field_simp [ha]; ring
    have hD0 := (nhek_s2_first_order_trace_free_rigidity ha₀ D).mp ⟨hD_lin, hD_tr⟩
    exact ⟨c, SmoothS2TransversePert4.eq_of_sub_eq_zero hD0⟩
  · rintro ⟨c, rfl⟩
    refine ⟨fun b => (nhekKerrFirstOrderS2Pert4 a₀).linearizedRicci4_smul c ha₀ b
      (linearizedRicci4_nhekKerrFirstOrderStereoPert4_eq_zero ha₀ b),
      ⟨c * (2 / a₀), fun b X Y => ?_⟩⟩
    rw [← nhekStereoHorizonTrace_kerrFirstOrder ha b X Y]
    unfold nhekStereoHorizonTrace
    simp [SmoothS2TransversePert4.smul, nhekKerrFirstOrderS2Pert4,
      Matrix.smul_apply, smul_eq_mul]
    ring

/-- **Two-Chart `C^∞(S²)` First-Order (`n = 1`) Kerr + Radial-Gauge Orbit Classification**:
1. Any two-chart `C^∞(S²)` linearized vacuum perturbation `H : SmoothS2TransversePert4 1` equals
   `c • nhekKerrFirstOrderS2Pert4 a₀ + nhekFirstOrderGaugeS2Pert4 a₀ f` (`(c, f) ∈ ℝ × C^∞(S²)`)
   if and only if their horizon expansion traces agree on `S²` (`H` is uniquely determined on all 16
   metric components across `S²` by its scalar horizon trace).
2. The 1D Kerr scale parameter `c ∈ ℝ` in any decomposition `c • H_Kerr + ℒ_{X_f} g_NHEK` is
   strictly gauge-invariant on `S²` (`c₁ = c₂`), by the `S²` maximum/minimum principle. -/
theorem nhek_s2_first_order_gauge_orbit_classification {a₀ : ℝ} (ha₀ : 0 < a₀) :
    (∀ (H : SmoothS2TransversePert4 1),
      (∀ (b : Bool) (z : Vec4) (μ ν : Fin 4),
        linearizedRicci4 (nhekStereoMetric4 b a₀) (H.chart b) z μ ν = 0) →
      ∀ (c : ℝ) (f : SmoothS2Func),
        H = ((nhekKerrFirstOrderS2Pert4 a₀).smul c).add (nhekFirstOrderGaugeS2Pert4 a₀ f) ↔
        (∀ (b : Bool) (X Y : ℝ),
          nhekStereoHorizonTrace a₀ (H.chart b) X Y =
            c * (2 / a₀) +
              nhekStereoHorizonTrace a₀ (nhekFirstOrderGaugeStereoPert4 b a₀ f) X Y)) ∧
    (∀ (c₁ c₂ : ℝ) (f₁ f₂ : SmoothS2Func),
      ((nhekKerrFirstOrderS2Pert4 a₀).smul c₁).add (nhekFirstOrderGaugeS2Pert4 a₀ f₁) =
        ((nhekKerrFirstOrderS2Pert4 a₀).smul c₂).add (nhekFirstOrderGaugeS2Pert4 a₀ f₂) →
      c₁ = c₂) := by
  have ha : a₀ ≠ 0 := ne_of_gt ha₀
  refine ⟨?_, ?_⟩
  · intro H hlin c f
    let M := ((nhekKerrFirstOrderS2Pert4 a₀).smul c).add (nhekFirstOrderGaugeS2Pert4 a₀ f)
    have hM_tr : ∀ (b : Bool) (X Y : ℝ),
        nhekStereoHorizonTrace a₀ (M.chart b) X Y =
          c * (2 / a₀) +
            nhekStereoHorizonTrace a₀ (nhekFirstOrderGaugeStereoPert4 b a₀ f) X Y := by
      intro b X Y
      rw [← nhekStereoHorizonTrace_kerrFirstOrder ha b X Y]
      unfold nhekStereoHorizonTrace
      simp [M, SmoothS2TransversePert4.add, SmoothS2TransversePert4.smul,
        nhekKerrFirstOrderS2Pert4, nhekFirstOrderGaugeS2Pert4,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    constructor
    · rintro rfl b X Y; exact hM_tr b X Y
    · intro htr
      have hM_lin : ∀ (b : Bool) (z : Vec4) (μ ν : Fin 4),
          linearizedRicci4 (nhekStereoMetric4 b a₀) (M.chart b) z μ ν = 0 :=
        fun b => ((nhekKerrFirstOrderS2Pert4 a₀).smul c).linearizedRicci4_add
          (nhekFirstOrderGaugeS2Pert4 a₀ f) ha₀ b
          ((nhekKerrFirstOrderS2Pert4 a₀).linearizedRicci4_smul c ha₀ b
            (linearizedRicci4_nhekKerrFirstOrderStereoPert4_eq_zero ha₀ b))
          (linearizedRicci4_nhekFirstOrderGaugeStereoPert4_eq_zero ha₀ f b)
      let D := H.sub M
      have hD_lin : ∀ (b : Bool) (z : Vec4) (μ ν : Fin 4),
          linearizedRicci4 (nhekStereoMetric4 b a₀) (D.chart b) z μ ν = 0 :=
        fun b => H.linearizedRicci4_sub M ha₀ b (hlin b) (hM_lin b)
      have hD_tr : ∀ (b : Bool) (X Y : ℝ), nhekStereoHorizonTrace a₀ (D.chart b) X Y = 0 := by
        intro b X Y
        have h1 : nhekStereoHorizonTrace a₀ (D.chart b) X Y =
            nhekStereoHorizonTrace a₀ (H.chart b) X Y -
              nhekStereoHorizonTrace a₀ (M.chart b) X Y := by
          unfold nhekStereoHorizonTrace
          simp [D, SmoothS2TransversePert4.sub_chart, Matrix.sub_apply]
          ring
        rw [h1, htr b X Y, hM_tr b X Y, sub_self]
      exact SmoothS2TransversePert4.eq_of_sub_eq_zero
        ((nhek_s2_first_order_trace_free_rigidity ha₀ D).mp ⟨hD_lin, hD_tr⟩)
  · intro c₁ c₂ f₁ f₂ heq
    have hdiff_eq : ∀ (b : Bool) (z : Vec4),
        (c₁ - c₂) • nhekKerrFirstOrderStereoPert4 b a₀ z =
          nhekFirstOrderGaugeStereoPert4 b a₀ (f₂.sub f₁) z := by
      intro b z
      have hz := congr_fun (congr_fun (congr_arg SmoothS2TransversePert4.chart heq) b) z
      rw [nhekFirstOrderGaugeStereoPert4_sub]
      ext i j
      have hij := congr_fun (congr_fun hz i) j
      simp only [SmoothS2TransversePert4.add, SmoothS2TransversePert4.smul,
        nhekKerrFirstOrderS2Pert4, nhekFirstOrderGaugeS2Pert4,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
      linarith
    have h0 := nhekKerrFirstOrder_disjoint_gaugeOrbit ha₀ (c₁ - c₂) (f₂.sub f₁)
      (fun b X Y => by simp_rw [hdiff_eq b])
    linarith

/-! #### 5.4 Nonlinear two-chart `C^∞(S²)` stationary 4D pure-vacuum horizon-collar bridge -/

/-- A smooth (`C^∞`, not assumed axisymmetric or analytic) stationary 4D pure-vacuum spacetime
metric on the two-chart `S²` horizon collar `{z = (v, r, X, Y) | |r| < r₀}` (`r₀ > 0`) with
Gaussian-null NHEK near-horizon geometry `nhekStereoMetric4 · a₀` at `r = 0`. -/
structure SmoothStationaryS2VacuumCollar4 (a₀ r₀ : ℝ) where
  chart : Bool → Sym2Field4
  vacuum : ∀ b : Bool, SatisfiesEinsteinVacuum4 (chart b) {z : Vec4 | |z 1| < r₀}
  chart_compat : ∀ z : Vec4, |z 1| < r₀ → (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 →
    pullbackSym2_4 stereoTransition4 (chart false) z = chart true z
  stationary : ∀ (b : Bool) (z : Vec4), |z 1| < r₀ →
    chart b z = chart b (mkVec4 0 (z 1) (z 2) (z 3))
  nhek_limit : ∀ (b : Bool) (X Y : ℝ),
    chart b (mkVec4 0 0 X Y) 0 0 = 0 ∧
    pderiv4 1 (fun w => chart b w 0 0) (mkVec4 0 0 X Y) = 0 ∧
    pderiv4 1 (pderiv4 1 (fun w => chart b w 0 0)) (mkVec4 0 0 X Y) =
      2 * nhekStereoMetric4 b a₀ (mkVec4 0 1 X Y) 0 0 ∧
    chart b (mkVec4 0 0 X Y) 0 1 = nhekStereoMetric4 b a₀ (mkVec4 0 1 X Y) 0 1 ∧
    chart b (mkVec4 0 0 X Y) 0 2 = 0 ∧
    pderiv4 1 (fun w => chart b w 0 2) (mkVec4 0 0 X Y) =
      nhekStereoMetric4 b a₀ (mkVec4 0 1 X Y) 0 2 ∧
    chart b (mkVec4 0 0 X Y) 0 3 = 0 ∧
    pderiv4 1 (fun w => chart b w 0 3) (mkVec4 0 0 X Y) =
      nhekStereoMetric4 b a₀ (mkVec4 0 1 X Y) 0 3 ∧
    chart b (mkVec4 0 0 X Y) 2 2 = nhekStereoMetric4 b a₀ (mkVec4 0 1 X Y) 2 2 ∧
    chart b (mkVec4 0 0 X Y) 2 3 = nhekStereoMetric4 b a₀ (mkVec4 0 1 X Y) 2 3 ∧
    chart b (mkVec4 0 0 X Y) 3 3 = nhekStereoMetric4 b a₀ (mkVec4 0 1 X Y) 3 3

/-- Non-vacuity witness: `nhekStereoMetric4 · a₀` itself forms a `SmoothStationaryS2VacuumCollar4 a₀ r₀`
for every `a₀ > 0` and `r₀ > 0`. -/
def nhekStereoVacuumCollar4 {a₀ : ℝ} (ha₀ : 0 < a₀) (r₀ : ℝ) :
    SmoothStationaryS2VacuumCollar4 a₀ r₀ where
  chart := fun b => nhekStereoMetric4 b a₀
  vacuum := fun b => by
    have hv := satisfiesEinsteinVacuum4_nhekStereoMetric4 ha₀ b
    exact
      { isOpen_domain := isOpen_lt (( continuous_abs.comp (coordCLM4 1).continuous )) continuous_const
        smooth := fun p q => (hv.smooth p q).mono (subset_univ _)
        lorentzian := fun z _ => hv.lorentzian z (Set.mem_univ z)
        ricci_zero := fun z _ μ ν => hv.ricci_zero z (Set.mem_univ z) μ ν }
  chart_compat := fun _ _ hz => pullback_stereoTransition4_eq (nhekPolarData4 a₀) hz
  stationary := fun b z _ => by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nhekStereoMetric4, stereoSym2OfPolarData4, nhekPolarData4]
  nhek_limit := fun b X Y => by
    have hp00_1 : ∀ u : Vec4,
        pderiv4 1 (fun w => nhekStereoMetric4 b a₀ w 0 0) u =
          2 * u 1 * nhekStereoMetric4 b a₀ (mkVec4 0 1 (u 2) (u 3)) 0 0 := by
      intro u
      have hd : DifferentiableAt ℝ (fun w => nhekStereoMetric4 b a₀ w 0 0) u :=
        ((contDiff_nhekStereoMetric4 b a₀ 0 0).differentiable (by simp)) u
      refine pderiv4_eq_of_hasDerivAt hd ?_
      have hsh : (fun t : ℝ => nhekStereoMetric4 b a₀ (u + t • basisVec4 1) 0 0) =
          fun t : ℝ => (u 1 + t) ^ 2 * nhekStereoMetric4 b a₀ (mkVec4 0 1 (u 2) (u 3)) 0 0 := by
        ext t; simp [nhekStereoMetric4, stereoSym2OfPolarData4, nhekPolarData4, basisVec4_apply]
        try ring
      rw [hsh]
      exact ((((hasDerivAt_id (0 : ℝ)).const_add (u 1)).pow 2).mul_const _).congr_deriv
        (by simp)
    have hp00_2 : pderiv4 1 (pderiv4 1 (fun w => nhekStereoMetric4 b a₀ w 0 0)) (mkVec4 0 0 X Y) =
        2 * nhekStereoMetric4 b a₀ (mkVec4 0 1 X Y) 0 0 := by
      rw [funext hp00_1]
      have hd : DifferentiableAt ℝ
          (fun u : Vec4 => 2 * u 1 * nhekStereoMetric4 b a₀ (mkVec4 0 1 (u 2) (u 3)) 0 0)
          (mkVec4 0 0 X Y) := by
        have hc23 : ContDiff ℝ (⊤ : ℕ∞) (fun u : Vec4 => mkVec4 0 1 (u 2) (u 3)) := by
          have heq : (fun u : Vec4 => mkVec4 0 1 (u 2) (u 3)) =
              fun u : Vec4 => basisVec4 1 + (u 2) • basisVec4 2 + (u 3) • basisVec4 3 := by
            ext u k; fin_cases k <;> simp [basisVec4_apply]
          rw [heq]
          exact (contDiff_const.add ((contDiff_coord4 2).smul contDiff_const)).add
            ((contDiff_coord4 3).smul contDiff_const)
        exact (((contDiff_const.mul (contDiff_coord4 (n := (⊤ : ℕ∞)) 1)).mul
          ((contDiff_nhekStereoMetric4 b a₀ 0 0).comp hc23)).differentiable (by simp)) _
      refine pderiv4_eq_of_hasDerivAt hd ?_
      have hsh : (fun t : ℝ => 2 * ((mkVec4 0 0 X Y + t • basisVec4 1) 1) *
            nhekStereoMetric4 b a₀
              (mkVec4 0 1 ((mkVec4 0 0 X Y + t • basisVec4 1) 2)
                ((mkVec4 0 0 X Y + t • basisVec4 1) 3)) 0 0) =
          fun t : ℝ => (2 * nhekStereoMetric4 b a₀ (mkVec4 0 1 X Y) 0 0) * t := by
        ext t; simp [basisVec4_apply]; ring
      rw [hsh]
      exact ((hasDerivAt_id (0 : ℝ)).const_mul _).congr_deriv (mul_one _)
    have hp0A : ∀ a : Fin 4, (a = 2 ∨ a = 3) →
        pderiv4 1 (fun w => nhekStereoMetric4 b a₀ w 0 a) (mkVec4 0 0 X Y) =
          nhekStereoMetric4 b a₀ (mkVec4 0 1 X Y) 0 a := by
      intro a ha_or
      have hd : DifferentiableAt ℝ (fun w => nhekStereoMetric4 b a₀ w 0 a) (mkVec4 0 0 X Y) :=
        ((contDiff_nhekStereoMetric4 b a₀ 0 a).differentiable (by simp)) _
      refine pderiv4_eq_of_hasDerivAt hd ?_
      have hsh : (fun t : ℝ => nhekStereoMetric4 b a₀ (mkVec4 0 0 X Y + t • basisVec4 1) 0 a) =
          fun t : ℝ => (nhekStereoMetric4 b a₀ (mkVec4 0 1 X Y) 0 a) * t := by
        ext t
        rcases ha_or with rfl | rfl <;>
        · simp [nhekStereoMetric4, stereoSym2OfPolarData4, nhekPolarData4, basisVec4_apply]
          try ring
      rw [hsh]
      exact ((hasDerivAt_id (0 : ℝ)).const_mul _).congr_deriv (mul_one _)
    refine ⟨?_, ?_, hp00_2, ?_, ?_, hp0A 2 (Or.inl rfl), ?_, hp0A 3 (Or.inr rfl), ?_, ?_, ?_⟩
    · simp [nhekStereoMetric4, stereoSym2OfPolarData4, nhekPolarData4]
    · rw [hp00_1]; simp
    · simp [nhekStereoMetric4, stereoSym2OfPolarData4, nhekPolarData4]
    · simp [nhekStereoMetric4, stereoSym2OfPolarData4, nhekPolarData4]
    · simp [nhekStereoMetric4, stereoSym2OfPolarData4, nhekPolarData4]
    · simp [nhekStereoMetric4, stereoSym2OfPolarData4, nhekPolarData4]
    · simp [nhekStereoMetric4, stereoSym2OfPolarData4, nhekPolarData4]
    · simp [nhekStereoMetric4, stereoSym2OfPolarData4, nhekPolarData4]

/-- Extract the leading weight-`n` two-chart `C^∞(S²)` transverse difference
`H_lead : SmoothS2TransversePert4 n` of two `SmoothStationaryS2VacuumCollar4 a₀ r₀` metrics sharing
radial gauge and agreeing below boost weight `n` (`G₁ - G₂ = r^(n + e_μ + e_ν) R`). -/
def collarLeadingDiffS2Pert4 {a₀ r₀ : ℝ} (hr₀ : 0 < r₀) (n : ℕ)
    (G₁ G₂ : SmoothStationaryS2VacuumCollar4 a₀ r₀) (R : Bool → Sym2Field4)
    (hR_cd : ∀ (b : Bool) (μ ν : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => R b z μ ν) {z : Vec4 | |z 1| < r₀})
    (hrad : ∀ (b : Bool) (z : Vec4), |z 1| < r₀ → ∀ μ : Fin 4,
      G₁.chart b z 1 μ = G₂.chart b z 1 μ)
    (hdiff : ∀ (b : Bool) (z : Vec4), |z 1| < r₀ → ∀ μ ν : Fin 4,
      G₁.chart b z μ ν - G₂.chart b z μ ν =
        (z 1) ^ (n + nhekBoostExp μ + nhekBoostExp ν) * R b z μ ν) :
    SmoothS2TransversePert4 n := by
  have hslice_cd : ∀ (b : Bool) (μ ν : Fin 4),
      ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec4 => R b (mkVec4 0 0 (z 2) (z 3)) μ ν) := by
    intro b μ ν
    let proj : Vec4 → Vec4 := fun z => (z 2) • basisVec4 2 + (z 3) • basisVec4 3
    have hproj_eq : ∀ z : Vec4, proj z = mkVec4 0 0 (z 2) (z 3) := by
      intro z; ext k; fin_cases k <;> simp [proj, basisVec4_apply]
    have hproj_cd : ContDiff ℝ (⊤ : ℕ∞) proj :=
      ((contDiff_coord4 2).smul contDiff_const).add ((contDiff_coord4 3).smul contDiff_const)
    have hmaps : MapsTo proj univ {w : Vec4 | |w 1| < r₀} := by
      intro z _; rw [hproj_eq z]; simpa using hr₀
    have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => R b (proj z) μ ν) univ :=
      (hR_cd b μ ν).comp hproj_cd.contDiffOn hmaps
    have hfn : (fun z : Vec4 => R b (mkVec4 0 0 (z 2) (z 3)) μ ν) =
        fun z : Vec4 => R b (proj z) μ ν := by ext z; rw [hproj_eq z]
    rw [hfn, ← contDiffOn_univ]; exact hc
  have hR_line_cont : ∀ (b : Bool) (X Y : ℝ) (μ ν : Fin 4),
      ContinuousOn (fun t : ℝ => R b (mkVec4 0 t X Y) μ ν) (Ioo (-r₀) r₀) := by
    intro b X Y μ ν
    let line : ℝ → Vec4 := fun t => t • basisVec4 1 + X • basisVec4 2 + Y • basisVec4 3
    have hline_eq : ∀ t : ℝ, line t = mkVec4 0 t X Y := by
      intro t; ext k; fin_cases k <;> simp [line, basisVec4_apply]
    have hline_cont : Continuous line :=
      ((continuous_id.smul continuous_const).add continuous_const).add continuous_const
    have hmaps : MapsTo line (Ioo (-r₀) r₀) {w : Vec4 | |w 1| < r₀} := by
      intro t ht; rw [hline_eq t]
      change |t| < r₀; exact abs_lt.mpr ht
    have hc := (hR_cd b μ ν).continuousOn.comp hline_cont.continuousOn hmaps
    simpa [Function.comp_def, hline_eq] using hc
  have hR0_eq_of_punctured : ∀ (b : Bool) (X Y : ℝ) (f : ℝ → ℝ),
      ContinuousOn f (Ioo (-r₀) r₀) →
      (∀ t : ℝ, 0 < t → t < r₀ → f t = 0) → f 0 = 0 := by
    intro b X Y f hf hzero
    have h0_mem : (0 : ℝ) ∈ Ioo (-r₀) r₀ := ⟨by linarith, hr₀⟩
    have hc0 : ContinuousAt f 0 := hf.continuousAt (Ioo_mem_nhds (by linarith) hr₀)
    have hnb : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot (le_refl 0)
    have hlim1 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) := hc0.tendsto.mono_left nhdsWithin_le_nhds
    have hlim0 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      change ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 = f t
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Iio_mem_nhds hr₀] with t ht1 ht0 using (hzero t ht0 ht1).symm
    exact tendsto_nhds_unique hlim1 hlim0
  have hR0_symm : ∀ (b : Bool) (X Y : ℝ) (μ ν : Fin 4),
      R b (mkVec4 0 0 X Y) ν μ = R b (mkVec4 0 0 X Y) μ ν := by
    intro b X Y μ ν
    apply sub_eq_zero.mp
    refine hR0_eq_of_punctured b X Y
      (fun t => R b (mkVec4 0 t X Y) ν μ - R b (mkVec4 0 t X Y) μ ν)
      ((hR_line_cont b X Y ν μ).sub (hR_line_cont b X Y μ ν)) ?_
    intro t ht0 ht1
    let z := mkVec4 0 t X Y
    have hz : |z 1| < r₀ := by simp [z, abs_of_pos ht0, ht1]
    have hs1 := congr_fun (congr_fun (((G₁.vacuum b).lorentzian z hz).isSymm) μ) ν
    have hs2 := congr_fun (congr_fun (((G₂.vacuum b).lorentzian z hz).isSymm) μ) ν
    simp only [Matrix.transpose_apply] at hs1 hs2
    have hd1 := hdiff b z hz ν μ
    have hd2 := hdiff b z hz μ ν
    rw [hs1, hs2, show n + nhekBoostExp ν + nhekBoostExp μ =
        n + nhekBoostExp μ + nhekBoostExp ν by ring] at hd1
    have hpow_ne : (z 1) ^ (n + nhekBoostExp μ + nhekBoostExp ν) ≠ 0 :=
      pow_ne_zero _ (by simp [z, ne_of_gt ht0])
    have heq := mul_left_cancel₀ hpow_ne (hd1.symm.trans hd2)
    simpa [z] using sub_eq_zero.mpr heq
  have hR0_rad : ∀ (b : Bool) (X Y : ℝ) (μ : Fin 4), R b (mkVec4 0 0 X Y) 1 μ = 0 := by
    intro b X Y μ
    refine hR0_eq_of_punctured b X Y (fun t => R b (mkVec4 0 t X Y) 1 μ)
      (hR_line_cont b X Y 1 μ) ?_
    intro t ht0 ht1
    let z := mkVec4 0 t X Y
    have hz : |z 1| < r₀ := by simp [z, abs_of_pos ht0, ht1]
    have hd := hdiff b z hz 1 μ
    rw [hrad b z hz μ, sub_self] at hd
    have hpow_ne : (z 1) ^ (n + nhekBoostExp 1 + nhekBoostExp μ) ≠ 0 :=
      pow_ne_zero _ (by simp [z, ne_of_gt ht0])
    exact (mul_eq_zero.mp hd.symm).resolve_left hpow_ne
  refine
    { chart := fun b z => Matrix.of fun μ ν =>
        (z 1) ^ (n + nhekBoostExp μ + nhekBoostExp ν) * R b (mkVec4 0 0 (z 2) (z 3)) μ ν
      smooth := fun b μ ν =>
        ((contDiff_coord4 1).pow _).mul (hslice_cd b μ ν)
      isSymm := fun b z => by
        ext μ ν
        simp only [Matrix.transpose_apply, Matrix.of_apply, hR0_symm b (z 2) (z 3) ν μ]
        ring
      radial_gauge := fun b z μ => by
        simp [hR0_rad b (z 2) (z 3) μ]
      boost_homog := fun b z μ ν => by
        simp [Matrix.of_apply]
      chart_compat := fun z hz => by
        have hJ_blk : ∀ (a c : Fin 4), jacobianMat4 stereoTransition4 z a c ≠ 0 →
            nhekBoostExp a = nhekBoostExp c := by
          rw [jacobianMat4_stereoTransition4 hz]
          refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
            simp [nhekBoostExp]
        ext μ ν
        rw [pullbackSym2_4_apply]
        simp only [Matrix.of_apply]
        have hΘ_1 : (stereoTransition4 z) 1 = z 1 := by simp [stereoTransition4]
        have hΘ_J : ∀ t : ℝ,
            jacobianMat4 stereoTransition4 (mkVec4 0 t (z 2) (z 3)) =
              jacobianMat4 stereoTransition4 z := by
          intro t
          have hzt : (mkVec4 0 t (z 2) (z 3) 2) ^ 2 + (mkVec4 0 t (z 2) (z 3) 3) ^ 2 ≠ 0 := by
            simpa using hz
          rw [jacobianMat4_stereoTransition4 hzt, jacobianMat4_stereoTransition4 hz]
          simp
        -- Pull `(z 1) ^ (n + e_μ + e_ν)` outside the sum and pass to `t → 0⁺`:
        have hsum_hom :
            (∑ α : Fin 4, ∑ β : Fin 4,
              jacobianMat4 stereoTransition4 z α μ *
                ((stereoTransition4 z 1) ^ (n + nhekBoostExp α + nhekBoostExp β) *
                  R false (mkVec4 0 0 (stereoTransition4 z 2) (stereoTransition4 z 3)) α β) *
                jacobianMat4 stereoTransition4 z β ν) =
            (z 1) ^ (n + nhekBoostExp μ + nhekBoostExp ν) *
              (∑ α : Fin 4, ∑ β : Fin 4,
                jacobianMat4 stereoTransition4 z α μ *
                  R false (mkVec4 0 0 (stereoTransition4 z 2) (stereoTransition4 z 3)) α β *
                  jacobianMat4 stereoTransition4 z β ν) := by
          rw [hΘ_1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          by_cases h1 : jacobianMat4 stereoTransition4 z α μ = 0
          · rw [h1]; ring
          by_cases h2 : jacobianMat4 stereoTransition4 z β ν = 0
          · rw [h2]; ring
          rw [hJ_blk α μ h1, hJ_blk β ν h2]; ring
        rw [hsum_hom]
        congr 1
        apply sub_eq_zero.mp
        refine hR0_eq_of_punctured true (z 2) (z 3)
          (fun t =>
            (∑ α : Fin 4, ∑ β : Fin 4,
              jacobianMat4 stereoTransition4 z α μ *
                R false (mkVec4 0 t (stereoTransition4 z 2) (stereoTransition4 z 3)) α β *
                jacobianMat4 stereoTransition4 z β ν) -
            R true (mkVec4 0 t (z 2) (z 3)) μ ν)
          ((continuousOn_finsetSum univ fun α _ => continuousOn_finsetSum univ fun β _ =>
              (continuousOn_const.mul
                (hR_line_cont false (stereoTransition4 z 2) (stereoTransition4 z 3) α β)).mul
                continuousOn_const).sub
            (hR_line_cont true (z 2) (z 3) μ ν)) ?_
        intro t ht0 ht1
        let zt := mkVec4 0 t (z 2) (z 3)
        have hzt_r : |zt 1| < r₀ := by simp [zt, abs_of_pos ht0, ht1]
        have hzt_ne : (zt 2) ^ 2 + (zt 3) ^ 2 ≠ 0 := by simpa [zt] using hz
        have hΘ_zt : stereoTransition4 zt =
            mkVec4 0 t (stereoTransition4 z 2) (stereoTransition4 z 3) := by
          ext k; fin_cases k <;> simp [stereoTransition4, zt]
        have hΘ_zt_r : |(stereoTransition4 zt) 1| < r₀ := by rw [hΘ_zt]; simpa [abs_of_pos ht0] using ht1
        have hc1 := congr_fun (congr_fun (G₁.chart_compat zt hzt_r hzt_ne) μ) ν
        have hc2 := congr_fun (congr_fun (G₂.chart_compat zt hzt_r hzt_ne) μ) ν
        have hsub_c : pullbackSym2_4 stereoTransition4 (G₁.chart false) zt μ ν -
            pullbackSym2_4 stereoTransition4 (G₂.chart false) zt μ ν =
            G₁.chart true zt μ ν - G₂.chart true zt μ ν := by rw [hc1, hc2]
        rw [pullbackSym2_4_apply, pullbackSym2_4_apply, ← Finset.sum_sub_distrib] at hsub_c
        have hinner :
            (∑ α : Fin 4,
              ((∑ β : Fin 4,
                jacobianMat4 stereoTransition4 zt α μ *
                  G₁.chart false (stereoTransition4 zt) α β *
                  jacobianMat4 stereoTransition4 zt β ν) -
              (∑ β : Fin 4,
                jacobianMat4 stereoTransition4 zt α μ *
                  G₂.chart false (stereoTransition4 zt) α β *
                  jacobianMat4 stereoTransition4 zt β ν))) =
            t ^ (n + nhekBoostExp μ + nhekBoostExp ν) *
              (∑ α : Fin 4, ∑ β : Fin 4,
                jacobianMat4 stereoTransition4 z α μ *
                  R false (mkVec4 0 t (stereoTransition4 z 2) (stereoTransition4 z 3)) α β *
                  jacobianMat4 stereoTransition4 z β ν) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          have hsub_entry :
              jacobianMat4 stereoTransition4 zt α μ * G₁.chart false (stereoTransition4 zt) α β *
                  jacobianMat4 stereoTransition4 zt β ν -
                jacobianMat4 stereoTransition4 zt α μ * G₂.chart false (stereoTransition4 zt) α β *
                  jacobianMat4 stereoTransition4 zt β ν =
              jacobianMat4 stereoTransition4 zt α μ *
                (G₁.chart false (stereoTransition4 zt) α β -
                  G₂.chart false (stereoTransition4 zt) α β) *
                jacobianMat4 stereoTransition4 zt β ν := by ring
          rw [hsub_entry, hdiff false (stereoTransition4 zt) hΘ_zt_r α β, hΘ_zt, hΘ_J t]
          simp only [mkVec4_one]
          by_cases h1 : jacobianMat4 stereoTransition4 z α μ = 0
          · rw [h1]; ring
          by_cases h2 : jacobianMat4 stereoTransition4 z β ν = 0
          · rw [h2]; ring
          rw [hJ_blk α μ h1, hJ_blk β ν h2]; ring
        rw [hinner, hdiff true zt hzt_r μ ν] at hsub_c
        simp only [zt, mkVec4_one] at hsub_c
        have ht_ne : t ^ (n + nhekBoostExp μ + nhekBoostExp ν) ≠ 0 :=
          pow_ne_zero _ (ne_of_gt ht0)
        exact sub_eq_zero.mpr (mul_left_cancel₀ ht_ne hsub_c) }

/-- Elementary 1D second-derivative helper `d²/du²|_{u=0} (u² h(u)) = 2 h(0)` for `C^∞` `h`. -/
private lemma contDiff_param1d_slice {Q : ℝ → Vec4 → ℝ}
    (hQ : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Q)) (w : Vec4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => Q u w) := by
  have heq : (fun u : ℝ => Q u w) = Function.uncurry Q ∘ fun u : ℝ => (u, w) := rfl
  rw [heq]
  exact hQ.comp (contDiff_id.prodMk contDiff_const)

private lemma contDiff_param_sw_slice {Q : ℝ → Vec4 → ℝ}
    (hQ : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Q)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Q (p.1 * p.2 1) p.2) := by
  have heq : (fun p : ℝ × Vec4 => Q (p.1 * p.2 1) p.2) =
      Function.uncurry Q ∘ fun p : ℝ × Vec4 => (p.1 * p.2 1, p.2) := rfl
  rw [heq]
  exact hQ.comp ((contDiff_fst.mul ((contDiff_coord4 1).comp contDiff_snd)).prodMk contDiff_snd)

private lemma deriv2_sq_mul_zero {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    deriv (deriv (fun u : ℝ => u ^ 2 * h u)) 0 = 2 * h 0 := by
  have hd1 : Differentiable ℝ h := hh.differentiable (by simp)
  have hd2 : Differentiable ℝ (deriv h) := differentiable_deriv_of_contDiff_top hh
  have h1 : ∀ u : ℝ, HasDerivAt (fun τ : ℝ => τ ^ 2 * h τ)
      (2 * u * h u + u ^ 2 * deriv h u) u := fun u => by
    convert ((hasDerivAt_pow 2 u).fun_mul (hd1 u).hasDerivAt) using 1
    simp
  have heq : deriv (fun τ : ℝ => τ ^ 2 * h τ) = fun u : ℝ => 2 * u * h u + u ^ 2 * deriv h u :=
    funext fun u => (h1 u).deriv
  rw [heq]
  have ha : HasDerivAt (fun u : ℝ => 2 * u * h u) (2 * h 0) 0 := by
    convert (((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)).fun_mul (hd1 0).hasDerivAt) using 1
    simp
  have hb : HasDerivAt (fun u : ℝ => u ^ 2 * deriv h u) 0 0 := by
    convert ((hasDerivAt_pow 2 (0 : ℝ)).fun_mul (hd2 0).hasDerivAt) using 1
    simp
  exact ((ha.fun_add hb).congr_deriv (add_zero _)).deriv

set_option maxHeartbeats 800000 in
/-- **Nonlinear Two-Chart `C^∞(S²)` Stationary 4D Pure-Vacuum Horizon-Collar First-Difference
Theorem**:
Given any two smooth (`C^∞`, not assumed axisymmetric or analytic) stationary 4D pure-vacuum
spacetime metrics `G₁, G₂ : SmoothStationaryS2VacuumCollar4 a₀ r₀` (`a₀ > 0`, `r₀ > 0`) sharing
radial gauge on `{|r| < r₀}` and agreeing below boost weight `n` (`n ≥ 1`), their leading weight-`n`
two-chart `C^∞(S²)` difference `H_lead = collarLeadingDiffS2Pert4 hr₀ n G₁ G₂ R ...`:
1. Solves all 16 components of `linearizedRicci4 (nhekStereoMetric4 b a₀) (H_lead.chart b) = 0` on
   both North and South stereographic charts across `S²`;
2. If `n ≥ 2` (with no axisymmetry, analyticity, or trace assumption), equals a unique 2-parameter
   axisymmetric spin-2 Legendre mode `nhekSpin2EigenS2Pert4 a₀ n c₁ c₂` (`(c₁, c₂) ∈ ℝ²`);
3. If `n = 1` and `H_lead` has constant horizon expansion trace on `S²`, equals a unique scalar
   multiple `(nhekKerrFirstOrderS2Pert4 a₀).smul c` (`c ∈ ℝ`) of the boosted extremal Kerr mode. -/
theorem stationary_vacuum_s2_collar_first_diff_classification
    {a₀ r₀ : ℝ} (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) {n : ℕ} (hn : 1 ≤ n)
    (G₁ G₂ : SmoothStationaryS2VacuumCollar4 a₀ r₀) (R : Bool → Sym2Field4)
    (hR_cd : ∀ (b : Bool) (μ ν : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => R b z μ ν) {z : Vec4 | |z 1| < r₀})
    (hrad : ∀ (b : Bool) (z : Vec4), |z 1| < r₀ → ∀ μ : Fin 4,
      G₁.chart b z 1 μ = G₂.chart b z 1 μ)
    (hdiff : ∀ (b : Bool) (z : Vec4), |z 1| < r₀ → ∀ μ ν : Fin 4,
      G₁.chart b z μ ν - G₂.chart b z μ ν =
        (z 1) ^ (n + nhekBoostExp μ + nhekBoostExp ν) * R b z μ ν) :
    let H_lead := collarLeadingDiffS2Pert4 hr₀ n G₁ G₂ R hR_cd hrad hdiff
    (∀ (b : Bool) (z : Vec4) (μ ν : Fin 4),
      linearizedRicci4 (nhekStereoMetric4 b a₀) (H_lead.chart b) z μ ν = 0) ∧
    (2 ≤ n → ∃! p : ℝ × ℝ, H_lead = nhekSpin2EigenS2Pert4 a₀ n p.1 p.2) ∧
    (∀ h1 : n = 1,
      (∃ τ₀ : ℝ, ∀ (b : Bool) (X Y : ℝ), nhekStereoHorizonTrace a₀ (H_lead.chart b) X Y = τ₀) →
      ∃! c : ℝ, h1 ▸ H_lead = (nhekKerrFirstOrderS2Pert4 a₀).smul c) := by
  dsimp only
  set H_lead := collarLeadingDiffS2Pert4 hr₀ n G₁ G₂ R hR_cd hrad hdiff
  have hlin_all : ∀ (b : Bool) (z₀ : Vec4) (μ ν : Fin 4),
      linearizedRicci4 (nhekStereoMetric4 b a₀) (H_lead.chart b) z₀ μ ν = 0 := by
    intro b z₀
    let B_r : ℝ := |z₀ 1| + 2
    have hBr_pos : 0 < B_r := by dsimp [B_r]; positivity
    let Ω_loc : Set Vec4 := {w : Vec4 | |w 1 - z₀ 1| < 1}
    have hΩ_loc_open : IsOpen Ω_loc :=
      isOpen_lt (continuous_abs.comp ((coordCLM4 1).continuous.sub continuous_const))
        continuous_const
    have hz₀_mem : z₀ ∈ Ω_loc := by simp [Ω_loc]
    let δ : ℝ := r₀ / (2 * B_r)
    have hδ_pos : 0 < δ := div_pos hr₀ (mul_pos zero_lt_two hBr_pos)
    have hsw_lt : ∀ {s : ℝ}, s ∈ Ioo (-δ) δ → ∀ {w : Vec4}, w ∈ Ω_loc → |s * w 1| < r₀ / 2 := by
      intro s hs w hw
      have hs_abs : |s| < δ := abs_lt.mpr hs
      have hw_lt : |w 1| < B_r := by
        have h1 : |w 1 - z₀ 1| < 1 := hw
        have htri := abs_add_le (w 1 - z₀ 1) (z₀ 1)
        simp only [sub_add_cancel] at htri
        dsimp [B_r]; linarith
      rw [abs_mul]
      calc |s| * |w 1| ≤ |s| * B_r := mul_le_mul_of_nonneg_left (le_of_lt hw_lt) (abs_nonneg s)
        _ < δ * B_r := mul_lt_mul_of_pos_right hs_abs hBr_pos
        _ = r₀ / 2 := by dsimp [δ]; field_simp [ne_of_gt hBr_pos]
    let br : ContDiffBump (0 : ℝ) :=
      { rIn := r₀ / 2
        rOut := 3 * r₀ / 4
        rIn_pos := by positivity
        rIn_lt_rOut := by linarith }
    let χ : ℝ → ℝ := fun u => br u * u
    have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ := (br.contDiff (n := (⊤ : ℕ∞))).mul contDiff_id
    have hχ_lt : ∀ u : ℝ, |χ u| < r₀ := by
      intro u
      by_cases hdist : dist u 0 < br.rOut
      · have hu_abs : |u| < 3 * r₀ / 4 := by simpa [br, Real.dist_eq] using hdist
        dsimp [χ]
        rw [abs_mul, abs_of_nonneg br.nonneg]
        calc br u * |u| ≤ 1 * |u| := mul_le_mul_of_nonneg_right br.le_one (abs_nonneg u)
          _ < r₀ := by linarith
      · have hb0 : br u = 0 := br.zero_of_le_dist (not_lt.mp hdist)
        simpa [χ, hb0] using hr₀
    have hχ_id : ∀ u : ℝ, |u| ≤ r₀ / 2 → χ u = u := by
      intro u hu
      have hb1 : br u = 1 := br.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hu)
      dsimp [χ]; rw [hb1, one_mul]
    let emb : ℝ × Vec4 → Vec4 := fun p =>
      (χ p.1) • basisVec4 1 + (p.2 2) • basisVec4 2 + (p.2 3) • basisVec4 3
    have hemb_eq : ∀ u : ℝ, ∀ w : Vec4, emb (u, w) = mkVec4 0 (χ u) (w 2) (w 3) := by
      intro u w; ext k; fin_cases k <;> simp [emb, basisVec4_apply]
    have hemb_cd : ContDiff ℝ (⊤ : ℕ∞) emb :=
      (((hχ_cd.comp contDiff_fst).smul contDiff_const).add
        (((contDiff_coord4 2).comp contDiff_snd).smul contDiff_const)).add
        (((contDiff_coord4 3).comp contDiff_snd).smul contDiff_const)
    have hemb_maps : MapsTo emb univ {v : Vec4 | |v 1| < r₀} := by
      rintro ⟨u, w⟩ _; rw [hemb_eq u w]; simpa using hχ_lt u
    let fG : Fin 4 → Fin 4 → ℝ → Vec4 → ℝ := fun i j u w =>
      G₂.chart b (mkVec4 0 (χ u) (w 2) (w 3)) i j
    have hfG_cd : ∀ i j : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (fG i j)) := by
      intro i j
      have hfn : Function.uncurry (fG i j) = (fun v => G₂.chart b v i j) ∘ emb := by
        ext ⟨u, w⟩; dsimp [fG, Function.comp_apply]; rw [hemb_eq u w]
      rw [hfn, ← contDiffOn_univ]
      exact ((G₂.vacuum b).smooth i j).comp hemb_cd.contDiffOn hemb_maps
    let fR : Fin 4 → Fin 4 → ℝ → Vec4 → ℝ := fun i j u w =>
      R b (mkVec4 0 (χ u) (w 2) (w 3)) i j
    have hfR_cd : ∀ i j : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (fR i j)) := by
      intro i j
      have hfn : Function.uncurry (fR i j) = (fun v => R b v i j) ∘ emb := by
        ext ⟨u, w⟩; dsimp [fR, Function.comp_apply]; rw [hemb_eq u w]
      rw [hfn, ← contDiffOn_univ]
      exact (hR_cd b i j).comp hemb_cd.contDiffOn hemb_maps
    -- Symmetry of `G₂.chart b` and `(G₁ - G₂)(w) i j = 0` when `i = 1 ∨ j = 1`:
    have hG₂_symm : ∀ v : Vec4, |v 1| < r₀ → ∀ i j : Fin 4,
        G₂.chart b v j i = G₂.chart b v i j := fun v hv i j =>
      congr_fun (congr_fun (((G₂.vacuum b).lorentzian v hv).isSymm) i) j
    have hG₁_symm : ∀ v : Vec4, |v 1| < r₀ → ∀ i j : Fin 4,
        G₁.chart b v j i = G₁.chart b v i j := fun v hv i j =>
      congr_fun (congr_fun (((G₁.vacuum b).lorentzian v hv).isSymm) i) j
    -- Hadamard quotients at `u = 0` for `fG 0 0, fG 0 2, fG 0 3`:
    let Q1_00 := hadamardParam0 (fG 0 0)
    let Q2_00 := hadamardParam0 Q1_00
    let Q_02 := hadamardParam0 (fG 0 2)
    let Q_03 := hadamardParam0 (fG 0 3)
    have hQ1_00_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Q1_00) :=
      contDiff_hadamardParam0 (hfG_cd 0 0)
    have hQ2_00_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Q2_00) :=
      contDiff_hadamardParam0 hQ1_00_cd
    have hQ_02_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Q_02) :=
      contDiff_hadamardParam0 (hfG_cd 0 2)
    have hQ_03_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Q_03) :=
      contDiff_hadamardParam0 (hfG_cd 0 3)
    -- Relate `u = 0` derivatives of `fG` to `pderiv4 1` of `G₂.chart b` at `mkVec4 0 0 X Y`:
    have hfG_deriv1 : ∀ (i j : Fin 4) (w : Vec4) (u : ℝ), |u| < r₀ / 2 →
        deriv (fun τ => fG i j τ w) u =
          pderiv4 1 (fun v => G₂.chart b v i j) (mkVec4 0 u (w 2) (w 3)) := by
      intro i j w u hu
      have hev : (fun τ => fG i j τ w) =ᶠ[𝓝 u]
          fun τ => G₂.chart b (mkVec4 0 u (w 2) (w 3) + (τ - u) • basisVec4 1) i j := by
        have hopen : IsOpen {τ : ℝ | |τ| < r₀ / 2} := isOpen_lt continuous_abs continuous_const
        filter_upwards [hopen.mem_nhds hu] with τ hτ
        dsimp [fG]; rw [hχ_id τ (le_of_lt hτ)]
        congr 1; ext k; fin_cases k <;> simp [basisVec4_apply]
      rw [hev.deriv_eq]
      have hzu : |mkVec4 0 u (w 2) (w 3) 1| < r₀ := by simpa using lt_trans hu (by linarith [hr₀])
      have hd : DifferentiableAt ℝ (fun v => G₂.chart b v i j) (mkVec4 0 u (w 2) (w 3)) :=
        (((G₂.vacuum b).smooth i j).contDiffAt
          ((G₂.vacuum b).isOpen_domain.mem_nhds hzu)).differentiableAt (by simp)
      have hline : HasDerivAt
          (fun t : ℝ => G₂.chart b (mkVec4 0 u (w 2) (w 3) + t • basisVec4 1) i j)
          (pderiv4 1 (fun v => G₂.chart b v i j) (mkVec4 0 u (w 2) (w 3))) 0 := by
        have hl : HasDerivAt (fun t : ℝ => mkVec4 0 u (w 2) (w 3) + t • basisVec4 1)
            (basisVec4 1) 0 := hasDerivAt_shift_basisVec4 _ 1 0
        have h0 : mkVec4 0 u (w 2) (w 3) + (0 : ℝ) • basisVec4 1 = mkVec4 0 u (w 2) (w 3) := by
          simp
        have hfd : HasFDerivAt (fun v => G₂.chart b v i j)
            (fderiv ℝ (fun v => G₂.chart b v i j) (mkVec4 0 u (w 2) (w 3)))
            ((fun t : ℝ => mkVec4 0 u (w 2) (w 3) + t • basisVec4 1) 0) := by
          dsimp; rw [h0]; exact hd.hasFDerivAt
        exact hfd.comp_hasDerivAt 0 hl
      have hsh : HasDerivAt (fun τ : ℝ => τ - u) 1 u := by
        simpa using (hasDerivAt_id u).sub_const u
      exact ((HasDerivAt.comp u (by simpa only [sub_self] using hline) hsh).congr_deriv
        (mul_one _)).deriv
    have hfG_deriv2_00 : ∀ w : Vec4,
        deriv (deriv (fun τ => fG 0 0 τ w)) 0 =
          pderiv4 1 (pderiv4 1 (fun v => G₂.chart b v 0 0)) (mkVec4 0 0 (w 2) (w 3)) := by
      intro w
      have h0_lt : |(0 : ℝ)| < r₀ / 2 := by simpa using half_pos hr₀
      have hev : deriv (fun τ => fG 0 0 τ w) =ᶠ[𝓝 (0 : ℝ)]
          fun u => pderiv4 1 (fun v => G₂.chart b v 0 0)
            (mkVec4 0 0 (w 2) (w 3) + u • basisVec4 1) := by
        have hopen : IsOpen {u : ℝ | |u| < r₀ / 2} := isOpen_lt continuous_abs continuous_const
        filter_upwards [hopen.mem_nhds h0_lt] with u hu
        rw [hfG_deriv1 0 0 w u hu]
        congr 1; ext k; fin_cases k <;> simp [basisVec4_apply]
      rw [hev.deriv_eq]
      have hz0 : |mkVec4 0 0 (w 2) (w 3) 1| < r₀ := by simpa using hr₀
      have hd : DifferentiableAt ℝ (pderiv4 1 (fun v => G₂.chart b v 0 0))
          (mkVec4 0 0 (w 2) (w 3)) :=
        ((contDiffOn_pderiv4_top 1 (G₂.vacuum b).isOpen_domain
          ((G₂.vacuum b).smooth 0 0)).contDiffAt
          ((G₂.vacuum b).isOpen_domain.mem_nhds hz0)).differentiableAt (by simp)
      have hl : HasDerivAt (fun u : ℝ => mkVec4 0 0 (w 2) (w 3) + u • basisVec4 1)
          (basisVec4 1) 0 := hasDerivAt_shift_basisVec4 _ 1 0
      have h0 : mkVec4 0 0 (w 2) (w 3) + (0 : ℝ) • basisVec4 1 = mkVec4 0 0 (w 2) (w 3) := by simp
      have hfd : HasFDerivAt (pderiv4 1 (fun v => G₂.chart b v 0 0))
          (fderiv ℝ (pderiv4 1 (fun v => G₂.chart b v 0 0)) (mkVec4 0 0 (w 2) (w 3)))
          ((fun u : ℝ => mkVec4 0 0 (w 2) (w 3) + u • basisVec4 1) 0) := by
        dsimp; rw [h0]; exact hd.hasFDerivAt
      exact (hfd.comp_hasDerivAt 0 hl).deriv
    have hmul_02 : ∀ u : ℝ, ∀ w : Vec4, u * Q_02 u w = fG 0 2 u w := by
      intro u w
      rw [mul_hadamardParam0 (hfG_cd 0 2) u w]
      have h0 : fG 0 2 0 w = 0 := by
        dsimp [fG]; rw [hχ_id 0 (by rw [abs_zero]; positivity)]; exact (G₂.nhek_limit b (w 2) (w 3)).2.2.2.2.1
      rw [h0, sub_zero]
    have hmul_03 : ∀ u : ℝ, ∀ w : Vec4, u * Q_03 u w = fG 0 3 u w := by
      intro u w
      rw [mul_hadamardParam0 (hfG_cd 0 3) u w]
      have h0 : fG 0 3 0 w = 0 := by
        dsimp [fG]; rw [hχ_id 0 (by rw [abs_zero]; positivity)]
        exact (G₂.nhek_limit b (w 2) (w 3)).2.2.2.2.2.2.1
      rw [h0, sub_zero]
    have hmul_00 : ∀ u : ℝ, ∀ w : Vec4, u ^ 2 * Q2_00 u w = fG 0 0 u w := by
      intro u w
      have h1 : u * Q1_00 u w = fG 0 0 u w := by
        rw [mul_hadamardParam0 (hfG_cd 0 0) u w]
        have h0 : fG 0 0 0 w = 0 := by
          dsimp [fG]; rw [hχ_id 0 (by rw [abs_zero]; positivity)]; exact (G₂.nhek_limit b (w 2) (w 3)).1
        rw [h0, sub_zero]
      have h2 : u * Q2_00 u w = Q1_00 u w := by
        rw [mul_hadamardParam0 hQ1_00_cd u w]
        have h0 : Q1_00 0 w = 0 := by
          dsimp only [Q1_00]; rw [hadamardParam0_zero, hfG_deriv1 0 0 w 0 (by simpa using half_pos hr₀)]
          exact (G₂.nhek_limit b (w 2) (w 3)).2.1
        rw [h0, sub_zero]
      calc u ^ 2 * Q2_00 u w = u * (u * Q2_00 u w) := by ring
        _ = u * Q1_00 u w := by rw [h2]
        _ = fG 0 0 u w := h1
    have hQ2_00_zero : ∀ w : Vec4,
        Q2_00 0 w = nhekStereoMetric4 b a₀ (mkVec4 0 1 (w 2) (w 3)) 0 0 := by
      intro w
      have hQ_1d : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => Q2_00 u w) := contDiff_param1d_slice hQ2_00_cd w
      have hd2_lhs := deriv2_sq_mul_zero hQ_1d
      rw [show (fun u : ℝ => u ^ 2 * Q2_00 u w) = fun u : ℝ => fG 0 0 u w from
        funext fun u => hmul_00 u w,
        hfG_deriv2_00 w, (G₂.nhek_limit b (w 2) (w 3)).2.2.1] at hd2_lhs
      linarith
    have hQ_02_zero : ∀ w : Vec4,
        Q_02 0 w = nhekStereoMetric4 b a₀ (mkVec4 0 1 (w 2) (w 3)) 0 2 := by
      intro w
      dsimp only [Q_02]; rw [hadamardParam0_zero, hfG_deriv1 0 2 w 0 (by simpa using half_pos hr₀)]
      exact (G₂.nhek_limit b (w 2) (w 3)).2.2.2.2.2.1
    have hQ_03_zero : ∀ w : Vec4,
        Q_03 0 w = nhekStereoMetric4 b a₀ (mkVec4 0 1 (w 2) (w 3)) 0 3 := by
      intro w
      dsimp only [Q_03]; rw [hadamardParam0_zero, hfG_deriv1 0 3 w 0 (by simpa using half_pos hr₀)]
      exact (G₂.nhek_limit b (w 2) (w 3)).2.2.2.2.2.2.2.1
    -- Construct the smooth rescaled 1-parameter families `g₂` and `Δ` on `ℝ × Vec4`:
    let g₂ : ℝ → Sym2Field4 := fun s w =>
      let u := s * w 1
      !![(w 1) ^ 2 * Q2_00 u w, fG 0 1 u w,         w 1 * Q_02 u w,     w 1 * Q_03 u w;
         fG 0 1 u w,            s ^ 2 * fG 1 1 u w, s * fG 1 2 u w,     s * fG 1 3 u w;
         w 1 * Q_02 u w,        s * fG 1 2 u w,     fG 2 2 u w,         fG 2 3 u w;
         w 1 * Q_03 u w,        s * fG 1 3 u w,     fG 2 3 u w,         fG 3 3 u w]
    let Δ : ℝ → Sym2Field4 := fun s w => Matrix.of fun i j =>
      if i = 1 ∨ j = 1 then 0
      else (w 1) ^ (n + nhekBoostExp i + nhekBoostExp j) * fR i j (s * w 1) w
    have cw1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.2 1) :=
      (contDiff_coord4 1).comp contDiff_snd
    have cs : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.1) := contDiff_fst
    have hg₂_cd : ∀ a c : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => g₂ p.1 p.2 a c) (Ioo (-δ) δ ×ˢ Ω_loc) := by
      intro a c
      refine ContDiff.contDiffOn ?_
      fin_cases a <;> fin_cases c <;>
        simp only [g₂, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
      · exact (cw1.pow 2).mul (contDiff_param_sw_slice hQ2_00_cd)
      · exact contDiff_param_sw_slice (hfG_cd 0 1)
      · exact cw1.mul (contDiff_param_sw_slice hQ_02_cd)
      · exact cw1.mul (contDiff_param_sw_slice hQ_03_cd)
      · exact contDiff_param_sw_slice (hfG_cd 0 1)
      · exact (cs.pow 2).mul (contDiff_param_sw_slice (hfG_cd 1 1))
      · exact cs.mul (contDiff_param_sw_slice (hfG_cd 1 2))
      · exact cs.mul (contDiff_param_sw_slice (hfG_cd 1 3))
      · exact cw1.mul (contDiff_param_sw_slice hQ_02_cd)
      · exact cs.mul (contDiff_param_sw_slice (hfG_cd 1 2))
      · exact contDiff_param_sw_slice (hfG_cd 2 2)
      · exact contDiff_param_sw_slice (hfG_cd 2 3)
      · exact cw1.mul (contDiff_param_sw_slice hQ_03_cd)
      · exact cs.mul (contDiff_param_sw_slice (hfG_cd 1 3))
      · exact contDiff_param_sw_slice (hfG_cd 2 3)
      · exact contDiff_param_sw_slice (hfG_cd 3 3)
    have hΔ_cd : ∀ a c : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Δ p.1 p.2 a c) (Ioo (-δ) δ ×ˢ Ω_loc) := by
      intro a c
      refine ContDiff.contDiffOn ?_
      dsimp only [Δ, Matrix.of_apply]
      by_cases h1 : a = 1 ∨ c = 1
      · simp only [h1, ↓reduceIte]; exact contDiff_const
      · simp only [h1, ↓reduceIte]
        exact (cw1.pow _).mul (contDiff_param_sw_slice (hfR_cd a c))
    -- Verify `g₂ 0 = nhekStereoMetric4 b a₀` and `Δ 0 = H_lead.chart b`:
    have hg₂_0 : g₂ 0 = nhekStereoMetric4 b a₀ := by
      ext w i j
      have hlim := G₂.nhek_limit b (w 2) (w 3)
      have hf0 : ∀ p q : Fin 4, fG p q 0 w = G₂.chart b (mkVec4 0 0 (w 2) (w 3)) p q := by
        intro p q; dsimp [fG]; rw [hχ_id 0 (by rw [abs_zero]; positivity)]
      fin_cases i <;> fin_cases j <;>
        simp only [g₂, zero_mul, zero_pow (by norm_num : 2 ≠ 0),
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
      · rw [hQ2_00_zero]; simp [nhekStereoMetric4, stereoSym2OfPolarData4, nhekPolarData4]; try ring
      · rw [hf0, hlim.2.2.2.1]; simp [nhekStereoMetric4, stereoSym2OfPolarData4, nhekPolarData4]
      · rw [hQ_02_zero]; simp [nhekStereoMetric4, stereoSym2OfPolarData4, nhekPolarData4]; try ring
      · rw [hQ_03_zero]; simp [nhekStereoMetric4, stereoSym2OfPolarData4, nhekPolarData4]; try ring
      · rw [hf0, hlim.2.2.2.1]; simp [nhekStereoMetric4, stereoSym2OfPolarData4, nhekPolarData4]
      · simp [nhekStereoMetric4, stereoSym2OfPolarData4, nhekPolarData4]
      · simp [nhekStereoMetric4, stereoSym2OfPolarData4, nhekPolarData4]
      · simp [nhekStereoMetric4, stereoSym2OfPolarData4, nhekPolarData4]
      · rw [hQ_02_zero]; simp [nhekStereoMetric4, stereoSym2OfPolarData4, nhekPolarData4]; try ring
      · simp [nhekStereoMetric4, stereoSym2OfPolarData4, nhekPolarData4]
      · rw [hf0, hlim.2.2.2.2.2.2.2.2.1]
        simp [nhekStereoMetric4, stereoSym2OfPolarData4, nhekPolarData4]
      · rw [hf0, hlim.2.2.2.2.2.2.2.2.2.1]
        simp [nhekStereoMetric4, stereoSym2OfPolarData4, nhekPolarData4]
      · rw [hQ_03_zero]; simp [nhekStereoMetric4, stereoSym2OfPolarData4, nhekPolarData4]; try ring
      · simp [nhekStereoMetric4, stereoSym2OfPolarData4, nhekPolarData4]
      · rw [hf0, hlim.2.2.2.2.2.2.2.2.2.1]
        simp [nhekStereoMetric4, stereoSym2OfPolarData4, nhekPolarData4]
      · rw [hf0, hlim.2.2.2.2.2.2.2.2.2.2]
        simp [nhekStereoMetric4, stereoSym2OfPolarData4, nhekPolarData4]
    have hΔ_0 : Δ 0 = H_lead.chart b := by
      ext w i j
      dsimp only [Δ, H_lead, collarLeadingDiffS2Pert4, Matrix.of_apply, fR]
      rw [zero_mul, hχ_id 0 (by rw [abs_zero]; positivity)]
      by_cases h1 : i = 1 ∨ j = 1
      · simp only [h1, ↓reduceIte]
        rcases h1 with rfl | rfl
        · exact (H_lead.radial_gauge b w j).symm
        · exact (H_lead.radial_gauge_right b w i).symm
      · simp only [h1, ↓reduceIte]
    -- Verify `g₂ s = D_s^* (G₂.chart b)` and `g₂ s + s^n • Δ s = D_s^* (G₁.chart b)` on `Ω_loc`:
    have hg₂_pull : ∀ {s : ℝ}, s ∈ Ioo (-δ) δ → s ≠ 0 → ∀ w ∈ Ω_loc,
        g₂ s w = pullbackSym2_4 (nhekBoostDilation4 s) (G₂.chart b) w := by
      intro s hs hs0 w hw
      have hsw := hsw_lt hs hw
      have hsw_r : |s * w 1| < r₀ := lt_trans hsw (by linarith [hr₀])
      have hDs_r : |(nhekBoostDilation4 s w) 1| < r₀ := by simpa [nhekBoostDilation4] using hsw_r
      have hstat := G₂.stationary b (nhekBoostDilation4 s w) hDs_r
      simp only [nhekBoostDilation4, mkVec4_one, mkVec4_two, mkVec4_three] at hstat
      unfold pullbackSym2_4
      rw [jacobianMat4_nhekBoostDilation4 s w]
      change g₂ s w = _ * G₂.chart b (nhekBoostDilation4 s w) * _
      dsimp only [nhekBoostDilation4]
      rw [hstat]
      have hf_eq : ∀ p q : Fin 4,
          fG p q (s * w 1) w = G₂.chart b (mkVec4 0 (s * w 1) (w 2) (w 3)) p q := by
        intro p q; dsimp [fG]; rw [hχ_id _ (le_of_lt hsw)]
      have h00_eq : (w 1) ^ 2 * Q2_00 (s * w 1) w =
          (1 / s) * G₂.chart b (mkVec4 0 (s * w 1) (w 2) (w 3)) 0 0 * (1 / s) := by
        have hm := hmul_00 (s * w 1) w
        rw [hf_eq 0 0] at hm
        rw [← hm]; apply sub_eq_zero.mp; field_simp [hs0]; ring
      have h02_eq : w 1 * Q_02 (s * w 1) w =
          (1 / s) * G₂.chart b (mkVec4 0 (s * w 1) (w 2) (w 3)) 0 2 := by
        have hm := hmul_02 (s * w 1) w
        rw [hf_eq 0 2] at hm
        rw [← hm]; field_simp [hs0]
      have h03_eq : w 1 * Q_03 (s * w 1) w =
          (1 / s) * G₂.chart b (mkVec4 0 (s * w 1) (w 2) (w 3)) 0 3 := by
        have hm := hmul_03 (s * w 1) w
        rw [hf_eq 0 3] at hm
        rw [← hm]; field_simp [hs0]
      have hsym_u := fun p q =>
        hG₂_symm (mkVec4 0 (s * w 1) (w 2) (w 3)) (by simpa using hsw_r) p q
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [g₂, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
      · exact h00_eq
      · rw [hf_eq]; field_simp [hs0]
      · exact h02_eq
      · exact h03_eq
      · rw [hf_eq, hsym_u 0 1]; field_simp [hs0]
      · rw [hf_eq]; ring
      · rw [hf_eq]
      · rw [hf_eq]
      · rw [h02_eq, hsym_u 0 2]; ring
      · rw [hf_eq, hsym_u 1 2]; ring
      · rw [hf_eq]
      · rw [hf_eq]
      · rw [h03_eq, hsym_u 0 3]; ring
      · rw [hf_eq, hsym_u 1 3]; ring
      · rw [hf_eq, hsym_u 2 3]
      · rw [hf_eq]
    have hg₁_pull : ∀ {s : ℝ}, s ∈ Ioo (-δ) δ → s ≠ 0 → ∀ w ∈ Ω_loc,
        g₂ s w + (s ^ n) • Δ s w = pullbackSym2_4 (nhekBoostDilation4 s) (G₁.chart b) w := by
      intro s hs hs0 w hw
      rw [hg₂_pull hs hs0 w hw]
      have hsw := hsw_lt hs hw
      have hsw_r : |s * w 1| < r₀ := lt_trans hsw (by linarith [hr₀])
      have hDs_r : |(nhekBoostDilation4 s w) 1| < r₀ := by simpa [nhekBoostDilation4] using hsw_r
      let u := mkVec4 0 (s * w 1) (w 2) (w 3)
      have hu_r : |u 1| < r₀ := by simpa [u] using hsw_r
      have hstat1 := G₁.stationary b (nhekBoostDilation4 s w) hDs_r
      have hstat2 := G₂.stationary b (nhekBoostDilation4 s w) hDs_r
      simp only [nhekBoostDilation4, mkVec4_one, mkVec4_two, mkVec4_three] at hstat1 hstat2
      have hrad_r : ∀ μ : Fin 4, G₁.chart b u μ 1 = G₂.chart b u μ 1 := fun μ => by
        rw [hG₁_symm u hu_r 1 μ, hG₂_symm u hu_r 1 μ, hrad b u hu_r μ]
      unfold pullbackSym2_4
      rw [jacobianMat4_nhekBoostDilation4 s w]
      change _ * G₂.chart b (nhekBoostDilation4 s w) * _ + _ =
        _ * G₁.chart b (nhekBoostDilation4 s w) * _
      dsimp only [nhekBoostDilation4]
      rw [hstat1, hstat2]
      change _ * G₂.chart b u * _ + _ = _ * G₁.chart b u * _
      have hd_all : ∀ p q : Fin 4,
          G₁.chart b u p q =
            G₂.chart b u p q + (s * w 1) ^ (n + nhekBoostExp p + nhekBoostExp q) * R b u p q := by
        intro p q
        have h1 := hdiff b u hu_r p q
        simp only [u, mkVec4_one] at h1
        linarith
      have hfR_all : ∀ p q : Fin 4, fR p q (s * w 1) w = R b u p q := by
        intro p q; dsimp [fR, u]; rw [hχ_id _ (le_of_lt hsw)]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Δ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          or_self, or_true, true_or, ↓reduceIte,
          mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
      · rw [hfR_all 0 0, hd_all 0 0]
        dsimp only [nhekBoostExp]; simp only [Matrix.cons_val_zero]
        rw [mul_pow, pow_add, pow_add, pow_one]
        apply sub_eq_zero.mp; field_simp [hs0]; ring
      · rw [hrad_r 0]
      · rw [hfR_all 0 2, hd_all 0 2]
        dsimp only [nhekBoostExp]; simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, add_zero]
        rw [mul_pow, pow_add, pow_one]
        apply sub_eq_zero.mp; field_simp [hs0]; ring
      · rw [hfR_all 0 3, hd_all 0 3]
        dsimp only [nhekBoostExp]; simp only [Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, add_zero]
        rw [mul_pow, pow_add, pow_one]
        apply sub_eq_zero.mp; field_simp [hs0]; ring
      · rw [hrad b u hu_r 0]
      · rw [hrad b u hu_r 1]
      · rw [hrad b u hu_r 2]
      · rw [hrad b u hu_r 3]
      · rw [hfR_all 2 0, hd_all 2 0]
        dsimp only [nhekBoostExp]; simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, add_zero]
        rw [mul_pow, pow_add, pow_one]
        apply sub_eq_zero.mp; field_simp [hs0]; ring
      · rw [hrad_r 2]
      · rw [hfR_all 2 2, hd_all 2 2]
        dsimp only [nhekBoostExp]; simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, add_zero]
        rw [mul_pow]; ring
      · rw [hfR_all 2 3, hd_all 2 3]
        dsimp only [nhekBoostExp]; simp only [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, add_zero]
        rw [mul_pow]; ring
      · rw [hfR_all 3 0, hd_all 3 0]
        dsimp only [nhekBoostExp]; simp only [Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, add_zero]
        rw [mul_pow, pow_add, pow_one]
        apply sub_eq_zero.mp; field_simp [hs0]; ring
      · rw [hrad_r 3]
      · rw [hfR_all 3 2, hd_all 3 2]
        dsimp only [nhekBoostExp]; simp only [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, add_zero]
        rw [mul_pow]; ring
      · rw [hfR_all 3 3, hd_all 3 3]
        dsimp only [nhekBoostExp]; simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, add_zero]
        rw [mul_pow]; ring
    have hdet₀ : (g₂ 0 z₀).det ≠ 0 := by
      rw [hg₂_0]
      exact ne_of_lt
        ((satisfiesEinsteinVacuum4_nhekStereoMetric4 ha₀ b).lorentzian z₀ (Set.mem_univ z₀)).det_neg
    have hric : ∀ s ∈ Ioo (-δ) δ, s ≠ 0 →
        ∀ μ ν : Fin 4,
          ricci4 (fun w => g₂ s w + (s ^ n) • Δ s w) z₀ μ ν = ricci4 (g₂ s) z₀ μ ν := by
      intro s hs hs0 μ ν
      have hmaps_s : MapsTo (nhekBoostDilation4 s) Ω_loc {v : Vec4 | |v 1| < r₀} := fun w hw => by
        simpa [nhekBoostDilation4] using lt_trans (hsw_lt hs hw) (by linarith [hr₀])
      have hJ_unit : IsUnit (jacobianMat4 (nhekBoostDilation4 s) z₀).det := by
        rw [det_jacobianMat4_nhekBoostDilation4 hs0]; exact isUnit_one
      have h2top : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
      have h3top : (3 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
      have hric1 : ricci4 (fun w => g₂ s w + (s ^ n) • Δ s w) z₀ μ ν = 0 := by
        rw [ricci4_congr_open hΩ_loc_open (hg₁_pull hs hs0) hz₀_mem μ ν,
          ricci4_pullback_on hΩ_loc_open (G₁.vacuum b).isOpen_domain hmaps_s
            ((contDiff_nhekBoostDilation4 s).contDiffOn.of_le h3top)
            (fun p q => ((G₁.vacuum b).smooth p q).of_le h2top)
            (fun v hv => ((G₁.vacuum b).lorentzian v hv).isSymm)
            hz₀_mem hJ_unit
            (isUnit_iff_ne_zero.mpr
              (ne_of_lt ((G₁.vacuum b).lorentzian _ (hmaps_s hz₀_mem)).det_neg)) μ ν]
        simp [(G₁.vacuum b).ricci_zero _ (hmaps_s hz₀_mem)]
      have hric2 : ricci4 (g₂ s) z₀ μ ν = 0 := by
        rw [ricci4_congr_open hΩ_loc_open (hg₂_pull hs hs0) hz₀_mem μ ν,
          ricci4_pullback_on hΩ_loc_open (G₂.vacuum b).isOpen_domain hmaps_s
            ((contDiff_nhekBoostDilation4 s).contDiffOn.of_le h3top)
            (fun p q => ((G₂.vacuum b).smooth p q).of_le h2top)
            (fun v hv => ((G₂.vacuum b).lorentzian v hv).isSymm)
            hz₀_mem hJ_unit
            (isUnit_iff_ne_zero.mpr
              (ne_of_lt ((G₂.vacuum b).lorentzian _ (hmaps_s hz₀_mem)).det_neg)) μ ν]
        simp [(G₂.vacuum b).ricci_zero _ (hmaps_s hz₀_mem)]
      rw [hric1, hric2]
    have h0 := linearizedRicci4_zero_of_family_diff hδ_pos hn hΩ_loc_open hz₀_mem
      hg₂_cd hΔ_cd hdet₀ hric
    rwa [hg₂_0, hΔ_0] at h0
  refine ⟨hlin_all, ?_, ?_⟩
  · intro hn2
    obtain ⟨c₁, c₂, hH_eq⟩ := (nhek_s2_higher_order_classification ha₀ hn2 H_lead).mp hlin_all
    refine ⟨(c₁, c₂), hH_eq, ?_⟩
    rintro ⟨c₁', c₂'⟩ hH_eq'
    have hpair := (nhekSpin2EigenS2Pert4_unique ha₀ hn2 c₁' c₂' c₁ c₂).mp (hH_eq'.symm.trans hH_eq)
    exact Prod.ext hpair.1 hpair.2
  · intro h1 htr
    subst h1
    obtain ⟨c, hH_eq⟩ :=
      (nhek_s2_first_order_constant_trace_classification ha₀ H_lead).mp ⟨hlin_all, htr⟩
    refine ⟨c, hH_eq, fun c' hH_eq' => ?_⟩
    have ha : a₀ ≠ 0 := ne_of_gt ha₀
    have htr1 := nhekStereoHorizonTrace_kerrFirstOrder ha true 0 0
    have heq_chart := congr_fun (congr_arg SmoothS2TransversePert4.chart (hH_eq'.symm.trans hH_eq))
      true
    have htr_eq : nhekStereoHorizonTrace a₀
        (((nhekKerrFirstOrderS2Pert4 a₀).smul c').chart true) 0 0 =
        nhekStereoHorizonTrace a₀
        (((nhekKerrFirstOrderS2Pert4 a₀).smul c).chart true) 0 0 := by rw [heq_chart]
    have hsm : ∀ s : ℝ, nhekStereoHorizonTrace a₀
        (((nhekKerrFirstOrderS2Pert4 a₀).smul s).chart true) 0 0 = s * (2 / a₀) := by
      intro s
      rw [← htr1]
      unfold nhekStereoHorizonTrace
      simp [SmoothS2TransversePert4.smul, nhekKerrFirstOrderS2Pert4,
        Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hsm c', hsm c] at htr_eq
    exact mul_right_cancel₀ (div_ne_zero two_ne_zero ha) htr_eq

end TruthMines.BlackHoleUniqueness
