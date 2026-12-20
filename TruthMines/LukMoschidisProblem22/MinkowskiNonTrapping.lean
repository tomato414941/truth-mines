module

public import TruthMines.LukMoschidisProblem22.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Non-existence of compact trapped 2-surfaces under local isometries to 4D Minkowski spacetime

Complete `0-sorry` geometric theorems establishing:

1. **`no_embeddedSpacetimeTrappedSurface4_of_localIsometry_minkowski`**:
   If `(U, g^{(4)}, T_time)` is any open 4D Lorentzian spacetime admitting a `C²` time-orientation-
   preserving local isometric immersion `Ψ : (U, g^{(4)}) → (ℝ^{1+3}, m)` into flat 4D Minkowski
   spacetime, then `(U, g^{(4)}, T_time)` contains *no* embedded compact `C²` spacelike
   future-trapped `2`-surface `S` of any genus/topology or spacetime tilt.
2. **`no_embeddedSpacetimeTrappedSurface4_minkowski`**:
   Specializing `Ψ = id`, flat 4D Minkowski spacetime `(ℝ^{1+3}, m)` contains no embedded compact
   `C²` spacelike future-trapped `2`-surface.
3. **`isCauchyHypersurface4_minkowskiGraph`**:
   For every global homeomorphism/diffeomorphism `Φ : ℝ³ ≃ ℝ³` and uniformly spacelike `C¹` graph
   `f : ℝ³ → ℝ` (`0 ≤ θ < 1`, `|∇f(y)|_e ≤ θ`), the hypersurface
   `Σ_f = {(f(Φ x), Φ x) : x ∈ ℝ³} ⊂ (ℝ^{1+3}, m)` is a global Cauchy hypersurface of full 4D
   Minkowski spacetime (`IsCauchyHypersurface4`).
4. **`isGeodesicallyComplete4_minkowskiMetric4` &
   `isGloballyHyperbolicVacuumDevelopment4_minkowskiGraph`**:
   Full 4D Minkowski spacetime `(ℝ^{1+3}, m)` is geodesically complete (`IsGeodesicallyComplete4`)
   and forms a global coordinate-invariant `IsGloballyHyperbolicVacuumDevelopment4` of `(g₀, k₀)`
   with Cauchy time function `τ(p) = p⁰ - f(p_sp)` whenever `(f ∘ Φ, Φ)` is a uniformly spacelike
   `C³` isometric Cauchy-graph embedding of `(g₀, k₀)`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Matrix Set
open scoped ContDiff Real Topology

namespace TruthMines.LukMoschidisProblem22

open TruthMines.VacuumTrappedSurfaces

/-! ### 1. `2 × 2` Cholesky decomposition and 2D second-derivative local minimum test -/

private lemma posDef2_sum_two_squares {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.PosDef) :
    ∃ c0 c1 : Fin 2 → ℝ,
      ∀ A B : Fin 2, G A B = c0 A * c0 B + c1 A * c1 B := by
  have hsym : G 0 1 = G 1 0 := by
    have hH := hG.1
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hH
    have := congrFun (congrFun hH 1) 0
    simpa [Matrix.transpose_apply] using this
  have hpos : ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < ∑ A : Fin 2, ∑ B : Fin 2, v A * G A B * v B := by
    intro v hv
    have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp hG).2 hv
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hp ⊢
    nlinarith
  have hd0 : 0 < G 0 0 := by
    have h := hpos ![1, 0] (by intro hc; have := congrFun hc 0; norm_num at this)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    linarith
  let l00 : ℝ := Real.sqrt (G 0 0)
  have hl00_pos : 0 < l00 := Real.sqrt_pos.mpr hd0
  have hl00_ne : l00 ≠ 0 := ne_of_gt hl00_pos
  have hl00_sq : l00 ^ 2 = G 0 0 := Real.sq_sqrt (le_of_lt hd0)
  let l10 : ℝ := G 1 0 / l00
  have hd1 : 0 ≤ G 1 1 - l10 ^ 2 := by
    have h := hpos ![-G 1 0, G 0 0] (by
      intro hc; have := congrFun hc 1; simp at this; linarith)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    have hquad : -G 1 0 * G 0 0 * -G 1 0 + -G 1 0 * G 0 1 * G 0 0 +
        (G 0 0 * G 1 0 * -G 1 0 + G 0 0 * G 1 1 * G 0 0) =
        G 0 0 * (G 0 0 * G 1 1 - (G 1 0) ^ 2) := by
      rw [hsym]; ring
    rw [hquad] at h
    have hEq : G 0 0 * (G 1 1 - l10 ^ 2) = G 0 0 * G 1 1 - (G 1 0) ^ 2 := by
      dsimp [l10]; rw [div_pow, hl00_sq]; field_simp [ne_of_gt hd0]
    rw [← hEq] at h
    exact le_of_lt ((mul_pos_iff_of_pos_left hd0).mp ((mul_pos_iff_of_pos_left hd0).mp h))
  let l11 : ℝ := Real.sqrt (G 1 1 - l10 ^ 2)
  have hl11_sq : l11 ^ 2 = G 1 1 - l10 ^ 2 := Real.sq_sqrt hd1
  have hg10 : G 1 0 = l10 * l00 := by dsimp [l10]; exact (div_mul_cancel₀ _ hl00_ne).symm
  refine ⟨![l00, l10], ![0, l11], ?_⟩
  intro A B
  fin_cases A <;> fin_cases B <;>
    simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    linarith [hl00_sq, hl11_sq, hg10, hsym]

private lemma second_deriv_nonneg_of_isLocalMin {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hmin : IsLocalMin g 0) :
    0 ≤ deriv (deriv g) 0 := by
  by_contra hnot
  have hlt : deriv (deriv g) 0 < 0 := lt_of_not_ge hnot
  have hg1 : Differentiable ℝ g := hg.differentiable (by decide)
  have hcd1 : ContDiff ℝ 1 (deriv g) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) g from hg)).2.2
  have hg2 : DifferentiableAt ℝ (deriv g) 0 := (hcd1.differentiable (by decide)) 0
  have hd0 : deriv g 0 = 0 := hmin.deriv_eq_zero
  have hlim : Tendsto (fun s : ℝ => s⁻¹ * (deriv g s - deriv g 0))
      (nhdsWithin 0 ({0}ᶜ)) (nhds (deriv (deriv g) 0)) := by
    simpa [sub_zero] using hg2.hasDerivAt.tendsto_slope_zero
  have hev_neg : ∀ᶠ s in nhdsWithin (0 : ℝ) ({0}ᶜ), s⁻¹ * (deriv g s - deriv g 0) < 0 :=
    hlim.eventually (gt_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_neg
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := hev_neg
  rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hmin
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ := hmin
  let r : ℝ := min ε₁ ε₂ / 2
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < ε₁ := by
    have hmin1 : min ε₁ ε₂ ≤ ε₁ := min_le_left _ _
    dsimp [r]; linarith
  have hr_lt2 : r < ε₂ := by
    have hmin2 : min ε₁ ε₂ ≤ ε₂ := min_le_right _ _
    dsimp [r]; linarith
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope g hr_pos
    (hg1.continuous.continuousOn) (hg1.differentiableOn)
  have hc_pos : 0 < c := hc_mem.1
  have hc_lt1 : dist c 0 < ε₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc_pos]; linarith [hc_mem.2]
  have hslope_neg : c⁻¹ * (deriv g c - deriv g 0) < 0 :=
    hε₁ hc_lt1 (Set.mem_compl_singleton_iff.mpr (ne_of_gt hc_pos))
  rw [hd0, sub_zero] at hslope_neg
  have hderiv_c_neg : deriv g c < 0 := by
    have hcinv_pos : 0 < c⁻¹ := inv_pos.mpr hc_pos
    by_contra hnot_neg
    exact not_le_of_gt hslope_neg (mul_nonneg (le_of_lt hcinv_pos) (le_of_not_gt hnot_neg))
  have hgr_lt : g r < g 0 := by
    have h1 : g r - g 0 = deriv g c * r := by
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      rw [hc_eq, sub_zero]
      exact (div_mul_cancel₀ (g r - g 0) hr_ne).symm
    nlinarith
  have hgr_ge : g 0 ≤ g r := by
    apply hε₂
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
    exact hr_lt2
  linarith

private lemma trace_hessian2_nonneg_of_isLocalMin
    {h : (Fin 2 → ℝ) → ℝ} {G : Matrix (Fin 2) (Fin 2) ℝ}
    (hh : ContDiff ℝ 2 h) (hmin : IsLocalMin h 0) (hG : G.PosDef) :
    0 ≤ ∑ A : Fin 2, ∑ B : Fin 2, G A B *
      fderiv ℝ (fun w => fderiv ℝ h w (Pi.single B 1)) 0 (Pi.single A 1) := by
  have hdir : ∀ v : Fin 2 → ℝ,
      0 ≤ ∑ A : Fin 2, ∑ B : Fin 2, v A * v B *
        fderiv ℝ (fun w => fderiv ℝ h w (Pi.single B 1)) 0 (Pi.single A 1) := by
    intro v
    let φ : ℝ → (Fin 2 → ℝ) := fun s => s • v
    have hφ_cd : ContDiff ℝ 2 φ := contDiff_id.smul contDiff_const
    let g : ℝ → ℝ := h ∘ φ
    have hg_cd : ContDiff ℝ 2 g := hh.comp hφ_cd
    have hg_min : IsLocalMin g 0 := by
      have hφ0 : φ 0 = 0 := zero_smul ℝ v
      have hφ_lim : Tendsto φ (nhds 0) (nhds 0) := by
        have ht0 : Tendsto φ (nhds 0) (nhds (φ 0)) :=
          (hφ_cd.continuous.continuousAt (x := (0 : ℝ))).tendsto
        rwa [hφ0] at ht0
      rw [IsLocalMin, IsMinFilter] at hmin ⊢
      simpa [g, hφ0] using hφ_lim.eventually hmin
    have h0_le := second_deriv_nonneg_of_isLocalMin hg_cd hg_min
    have hφ_deriv : ∀ s : ℝ, HasDerivAt φ v s := by
      intro s
      simpa [φ, one_smul] using (hasDerivAt_id s).smul_const v
    have hv_decomp : v = ∑ B : Fin 2, v B • (Pi.single B (1 : ℝ) : Fin 2 → ℝ) := by
      ext B; fin_cases B <;> simp [Fin.sum_univ_two]
    have hg_d1 : deriv g = fun s : ℝ =>
        ∑ B : Fin 2, v B * fderiv ℝ h (φ s) (Pi.single B 1) := by
      ext s
      have hh_diff : DifferentiableAt ℝ h (φ s) :=
        (hh.differentiable (by decide)) (φ s)
      have hcomp := (hh_diff.hasFDerivAt.comp_hasDerivAt s (hφ_deriv s)).deriv
      rw [hcomp]
      conv_lhs => rw [hv_decomp]
      simp [map_smul, smul_eq_mul]
    rw [hg_d1] at h0_le
    have hterm_diff : ∀ B : Fin 2,
        HasDerivAt (fun s : ℝ => v B * fderiv ℝ h (φ s) (Pi.single B 1))
          (v B * ∑ A : Fin 2, v A *
            fderiv ℝ (fun w => fderiv ℝ h w (Pi.single B 1)) 0 (Pi.single A 1)) 0 := by
      intro B
      let ψB : (Fin 2 → ℝ) → ℝ := fun w => fderiv ℝ h w (Pi.single B 1)
      have hψB_cd : ContDiff ℝ 1 ψB := by
        have hfcd : ContDiff ℝ 1 (fderiv ℝ h) :=
          hh.fderiv_right (m := 1) (by decide)
        exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single B (1 : ℝ))).contDiff.of_le le_top).comp hfcd
      have hψB_diff : DifferentiableAt ℝ ψB (φ 0) :=
        (hψB_cd.differentiable (by decide)) (φ 0)
      have hd := hψB_diff.hasFDerivAt.comp_hasDerivAt 0 (hφ_deriv 0)
      have hval : (fderiv ℝ ψB (φ 0)) v =
          ∑ A : Fin 2, v A * fderiv ℝ ψB 0 (Pi.single A 1) := by
        have hφ0 : φ 0 = 0 := zero_smul ℝ v
        rw [hφ0]
        conv_lhs => rw [hv_decomp]
        simp [map_smul, smul_eq_mul]
      rw [hval] at hd
      exact hd.const_mul (v B)
    have hsum_deriv : HasDerivAt
        (fun s : ℝ => ∑ B : Fin 2, v B * fderiv ℝ h (φ s) (Pi.single B 1))
        (∑ B : Fin 2, v B * ∑ A : Fin 2, v A *
          fderiv ℝ (fun w => fderiv ℝ h w (Pi.single B 1)) 0 (Pi.single A 1)) 0 :=
      HasDerivAt.fun_sum fun B _ => hterm_diff B
    rw [hsum_deriv.deriv] at h0_le
    calc (0 : ℝ)
        ≤ ∑ B : Fin 2, v B * ∑ A : Fin 2, v A *
            fderiv ℝ (fun w => fderiv ℝ h w (Pi.single B 1)) 0 (Pi.single A 1) := h0_le
      _ = ∑ A : Fin 2, ∑ B : Fin 2, v A * v B *
            fderiv ℝ (fun w => fderiv ℝ h w (Pi.single B 1)) 0 (Pi.single A 1) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun B _ => ?_
            ring
  obtain ⟨c0, c1, hG_eq⟩ := posDef2_sum_two_squares hG
  have h0 := hdir c0
  have h1 := hdir c1
  have hsplit : ∑ A : Fin 2, ∑ B : Fin 2, G A B *
      fderiv ℝ (fun w => fderiv ℝ h w (Pi.single B 1)) 0 (Pi.single A 1) =
    (∑ A : Fin 2, ∑ B : Fin 2, c0 A * c0 B *
      fderiv ℝ (fun w => fderiv ℝ h w (Pi.single B 1)) 0 (Pi.single A 1)) +
    (∑ A : Fin 2, ∑ B : Fin 2, c1 A * c1 B *
      fderiv ℝ (fun w => fderiv ℝ h w (Pi.single B 1)) 0 (Pi.single A 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [hG_eq A B]; ring
  linarith

/-! ### 2. Vacuum verification and non-existence of compact trapped 2-surfaces in 4D Minkowski space -/

lemma christoffel4_minkowskiMetric4 (p : SpacetimePt4) (ρ α β : Fin 4) :
    christoffel4 minkowskiMetric4 p ρ α β = 0 := by
  unfold christoffel4 minkowskiMetric4 pderivE4
  simp

/-- Flat 4D Minkowski spacetime `(ℝ^{1+3}, m)` satisfies the 4D Lorentzian Einstein vacuum
equations `Ric^{(4)}(m) = 0` on `ℝ^{1+3}`. -/
theorem satisfiesEinsteinVacuum4_minkowskiMetric4 :
    SatisfiesEinsteinVacuum4 minkowskiMetric4 Set.univ where
  lorentzian := {
    symm := fun _ _ => Matrix.isSymm_diagonal _
    det_neg := fun _ _ => by
      unfold minkowskiMetric4
      rw [Matrix.det_diagonal, Fin.prod_univ_four]
      norm_num
    exists_timelike := fun _ _ => ⟨![1, 0, 0, 0], by
      unfold minkowskiMetric4
      simp [dotProduct, Matrix.mulVec, Matrix.diagonal, Fin.sum_univ_four]⟩
    spatial_posDef := fun _ _ => by
      let E : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of fun α i =>
        if α.val = i.val + 1 then (1 : ℝ) else 0
      refine ⟨E, ?_⟩
      have hId : Eᵀ * minkowskiMetric4 0 * E = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [E, minkowskiMetric4, Matrix.mul_apply, Matrix.diagonal,
            Fin.sum_univ_four]
      have hOnePos : (1 : Matrix (Fin 3) (Fin 3) ℝ).PosDef := by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨by simp [Matrix.IsHermitian], fun v hv => ?_⟩
        simp only [star_trivial, Matrix.one_mulVec, dotProduct, Fin.sum_univ_three]
        by_contra hle
        have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
        have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
        have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
        apply hv
        ext i; fin_cases i <;> assumption
      simpa [minkowskiMetric4] using (hId ▸ hOnePos)
  }
  ricci_eq_zero := fun p _ α β => by
    unfold ricci4 riemann4 pderivE4
    simp [christoffel4_minkowskiMetric4]

/-- Symmetry of mixed second partial derivatives `∂_α ∂_β f(p) = ∂_β ∂_α f(p)` at a `C²` point. -/
lemma pderivE4_comm {f : SpacetimePt4 → ℝ} {p : SpacetimePt4}
    (hf : ContDiffAt ℝ 2 f p) (α β : Fin 4) :
    pderivE4 α (pderivE4 β f) p = pderivE4 β (pderivE4 α f) p := by
  have hsym := hf.isSymmSndFDerivAt (by simp) (basisE4 α) (basisE4 β)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have happ : ∀ γ δ : Fin 4,
      pderivE4 γ (pderivE4 δ f) p = fderiv ℝ (fderiv ℝ f) p (basisE4 γ) (basisE4 δ) := by
    intro γ δ
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ (basisE4 δ)).hasFDerivAt.comp p
      hdf.hasFDerivAt).fderiv
    unfold pderivE4
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (basisE4 δ)) ∘ fderiv ℝ f) p (basisE4 γ) = _
    rw [hcomp]
    rfl
  rw [happ α β, happ β α, hsym]

private lemma sum4_pull_out (a : Fin 4 → Fin 4 → ℝ) (b : Fin 4 → ℝ)
    (c : Fin 4 → Fin 4 → Fin 4 → ℝ) (d1 d2 : Fin 4 → ℝ) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, a μ ν *
      (b ν + ∑ α : Fin 4, ∑ β : Fin 4, c ν α β * d1 α * d2 β) =
    (∑ μ : Fin 4, ∑ ν : Fin 4, a μ ν * b ν) +
    ∑ α : Fin 4, ∑ β : Fin 4,
      (∑ μ : Fin 4, ∑ ν : Fin 4, a μ ν * c ν α β) * d1 α * d2 β := by
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  calc ∑ μ : Fin 4, ∑ ν : Fin 4, a μ ν * ∑ α : Fin 4, ∑ β : Fin 4, c ν α β * d1 α * d2 β
      = ∑ μ : Fin 4, ∑ α : Fin 4, ∑ ν : Fin 4, ∑ β : Fin 4, a μ ν * (c ν α β * d1 α * d2 β) := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          simp only [Finset.mul_sum]
          exact Finset.sum_comm
    _ = ∑ α : Fin 4, ∑ μ : Fin 4, ∑ β : Fin 4, ∑ ν : Fin 4, a μ ν * (c ν α β * d1 α * d2 β) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ =>
            Finset.sum_congr rfl fun μ _ => Finset.sum_comm
    _ = ∑ α : Fin 4, ∑ β : Fin 4, (∑ μ : Fin 4, ∑ ν : Fin 4, a μ ν * c ν α β) * d1 α * d2 β := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => ?_
          simp only [Finset.sum_mul]
          refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

private lemma minkowski_Ltilde_sum (w : Fin 4 → ℝ) :
    ∑ κ : Fin 4, ∑ lam : Fin 4,
      minkowskiMetric4 0 κ lam * (![1, 1, 0, 0] : Fin 4 → ℝ) κ * w lam =
    -w 0 + w 1 := by
  simp only [minkowskiMetric4, Matrix.diagonal, Matrix.of_apply, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private lemma minkowski_Ltilde_dot (w : Fin 4 → ℝ) :
    dotProduct (![1, 1, 0, 0] : Fin 4 → ℝ) ((minkowskiMetric4 0).mulVec w) =
    -w 0 + w 1 := by
  simp only [dotProduct, Matrix.mulVec, minkowskiMetric4, Matrix.diagonal, Matrix.of_apply,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private lemma christoffel_pullback_minkowski
    (g4 : Sym2Field4) (U : Set SpacetimePt4) (Ψ : SpacetimePt4 → SpacetimePt4)
    (p_min : SpacetimePt4) (L Ltilde : Fin 4 → ℝ)
    (hU_open : IsOpen U) (hp_U : p_min ∈ U)
    (hdet_neg : (g4 p_min).det < 0)
    (hΨ_cdAt : ∀ c : Fin 4, ContDiffAt ℝ 2 (fun z => Ψ z c) p_min)
    (hΨ_pullback : ∀ p ∈ U, ∀ α β : Fin 4,
      g4 p α β = ∑ μ : Fin 4, ∑ ν : Fin 4,
        minkowskiMetric4 0 μ ν *
          pderivE4 α (fun q => Ψ q μ) p *
          pderivE4 β (fun q => Ψ q ν) p)
    (hJL : ∀ κ : Fin 4, ∑ μ : Fin 4, pderivE4 μ (fun q => Ψ q κ) p_min * L μ = Ltilde κ)
    (α β : Fin 4) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, g4 p_min μ ν * L μ * christoffel4 g4 p_min ν α β =
      ∑ κ : Fin 4, ∑ lam : Fin 4,
        minkowskiMetric4 0 κ lam * Ltilde κ *
          pderivE4 α (pderivE4 β (fun z => Ψ z lam)) p_min := by
  have hg_unit : IsUnit (g4 p_min).det :=
    isUnit_iff_ne_zero.mpr (ne_of_lt hdet_neg)
  have hg_inv : g4 p_min * (g4 p_min)⁻¹ = 1 := Matrix.mul_nonsing_inv (g4 p_min) hg_unit
  have hlow : ∀ μ : Fin 4,
      ∑ ν : Fin 4, g4 p_min μ ν * christoffel4 g4 p_min ν α β =
        (1 / 2 : ℝ) *
          (pderivE4 α (fun q => g4 q β μ) p_min +
           pderivE4 β (fun q => g4 q α μ) p_min -
           pderivE4 μ (fun q => g4 q α β) p_min) := by
    intro μ
    unfold christoffel4
    have h1 :
        ∑ ν : Fin 4, g4 p_min μ ν *
          ((1 / 2 : ℝ) * ∑ σ_idx : Fin 4, (g4 p_min)⁻¹ ν σ_idx *
            (pderivE4 α (fun q => g4 q β σ_idx) p_min +
             pderivE4 β (fun q => g4 q α σ_idx) p_min -
             pderivE4 σ_idx (fun q => g4 q α β) p_min)) =
        (1 / 2 : ℝ) * ∑ σ_idx : Fin 4,
          (∑ ν : Fin 4, g4 p_min μ ν * (g4 p_min)⁻¹ ν σ_idx) *
            (pderivE4 α (fun q => g4 q β σ_idx) p_min +
             pderivE4 β (fun q => g4 q α σ_idx) p_min -
             pderivE4 σ_idx (fun q => g4 q α β) p_min) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ_idx _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => by ring
    rw [h1]
    have hdelta : ∀ σ_idx : Fin 4,
        ∑ ν : Fin 4, g4 p_min μ ν * (g4 p_min)⁻¹ ν σ_idx = if μ = σ_idx then 1 else 0 := by
      intro σ_idx
      have := congrFun (congrFun hg_inv μ) σ_idx
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    simp [hdelta]
  have hpderiv_g : ∀ γ δ ε : Fin 4,
      pderivE4 γ (fun q => g4 q δ ε) p_min =
        ∑ κ : Fin 4, ∑ lam : Fin 4, minkowskiMetric4 0 κ lam *
          (pderivE4 γ (pderivE4 δ (fun z => Ψ z κ)) p_min *
             pderivE4 ε (fun z => Ψ z lam) p_min +
           pderivE4 δ (fun z => Ψ z κ) p_min *
             pderivE4 γ (pderivE4 ε (fun z => Ψ z lam)) p_min) := by
    intro γ δ ε
    have hev_g : (fun q => g4 q δ ε) =ᶠ[nhds p_min]
        (fun q => ∑ κ : Fin 4, ∑ lam : Fin 4,
          minkowskiMetric4 0 κ lam *
            pderivE4 δ (fun z => Ψ z κ) q *
            pderivE4 ε (fun z => Ψ z lam) q) := by
      filter_upwards [hU_open.mem_nhds hp_U] with q hq
      exact hΨ_pullback q hq δ ε
    unfold pderivE4
    rw [hev_g.fderiv_eq]
    have hdiff_p : ∀ ν : Fin 4, ∀ c : Fin 4,
        DifferentiableAt ℝ (pderivE4 ν (fun z => Ψ z c)) p_min := by
      intro ν c
      have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ (fun z => Ψ z c)) p_min :=
        (hΨ_cdAt c).fderiv_right (m := 1) (by decide)
      exact (((ContinuousLinearMap.apply ℝ ℝ (basisE4 ν)).contDiff.of_le le_top).contDiffAt.comp
        p_min hcd1).differentiableAt one_ne_zero
    have hsum_fd :
        HasFDerivAt
          (fun q => ∑ κ : Fin 4, ∑ lam : Fin 4,
            minkowskiMetric4 0 κ lam *
              (pderivE4 δ (fun z => Ψ z κ) q * pderivE4 ε (fun z => Ψ z lam) q))
          (∑ κ : Fin 4, ∑ lam : Fin 4,
            minkowskiMetric4 0 κ lam •
              ((pderivE4 ε (fun z => Ψ z lam) p_min) •
                  fderiv ℝ (pderivE4 δ (fun z => Ψ z κ)) p_min +
               (pderivE4 δ (fun z => Ψ z κ) p_min) •
                  fderiv ℝ (pderivE4 ε (fun z => Ψ z lam)) p_min))
          p_min := by
      refine HasFDerivAt.fun_sum fun κ _ => HasFDerivAt.fun_sum fun lam _ => ?_
      have hm := ((hdiff_p δ κ).hasFDerivAt.mul (hdiff_p ε lam).hasFDerivAt).const_mul
        (minkowskiMetric4 0 κ lam)
      simpa [add_comm] using hm
    have heq_fn :
        (fun q => ∑ κ : Fin 4, ∑ lam : Fin 4,
          minkowskiMetric4 0 κ lam *
            pderivE4 δ (fun z => Ψ z κ) q *
            pderivE4 ε (fun z => Ψ z lam) q) =
        (fun q => ∑ κ : Fin 4, ∑ lam : Fin 4,
          minkowskiMetric4 0 κ lam *
            (pderivE4 δ (fun z => Ψ z κ) q * pderivE4 ε (fun z => Ψ z lam) q)) := by
      ext q; simp only [mul_assoc]
    rw [heq_fn, hsum_fd.fderiv]
    simp only [_root_.sum_apply, _root_.smul_apply, _root_.add_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun lam _ => ?_
    unfold pderivE4
    ring
  have hkoszul : ∀ μ : Fin 4,
      (1 / 2 : ℝ) *
        (pderivE4 α (fun q => g4 q β μ) p_min +
         pderivE4 β (fun q => g4 q α μ) p_min -
         pderivE4 μ (fun q => g4 q α β) p_min) =
      ∑ κ : Fin 4, ∑ lam : Fin 4,
        minkowskiMetric4 0 κ lam *
          pderivE4 μ (fun z => Ψ z κ) p_min *
          pderivE4 α (pderivE4 β (fun z => Ψ z lam)) p_min := by
    intro μ
    rw [hpderiv_g α β μ, hpderiv_g β α μ, hpderiv_g μ α β]
    have hcomm : ∀ c : Fin 4, ∀ γ δ : Fin 4,
        pderivE4 γ (pderivE4 δ (fun z => Ψ z c)) p_min =
          pderivE4 δ (pderivE4 γ (fun z => Ψ z c)) p_min :=
      fun c γ δ => pderivE4_comm (hΨ_cdAt c) γ δ
    simp only [minkowskiMetric4, Matrix.diagonal, Matrix.of_apply, Fin.sum_univ_four]
    rw [hcomm 0 β α, hcomm 0 μ α, hcomm 0 μ β,
        hcomm 1 β α, hcomm 1 μ α, hcomm 1 μ β,
        hcomm 2 β α, hcomm 2 μ α, hcomm 2 μ β,
        hcomm 3 β α, hcomm 3 μ α, hcomm 3 μ β]
    norm_num
    ring
  calc ∑ μ : Fin 4, ∑ ν : Fin 4, g4 p_min μ ν * L μ * christoffel4 g4 p_min ν α β
      = ∑ μ : Fin 4, L μ * (∑ ν : Fin 4, g4 p_min μ ν * christoffel4 g4 p_min ν α β) := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ => by ring
    _ = ∑ μ : Fin 4, L μ *
          (∑ κ : Fin 4, ∑ lam : Fin 4,
            minkowskiMetric4 0 κ lam *
              pderivE4 μ (fun z => Ψ z κ) p_min *
              pderivE4 α (pderivE4 β (fun z => Ψ z lam)) p_min) := by
          refine Finset.sum_congr rfl fun μ _ => by rw [hlow μ, hkoszul μ]
    _ = ∑ κ : Fin 4, ∑ lam : Fin 4,
          minkowskiMetric4 0 κ lam *
            (∑ μ : Fin 4, pderivE4 μ (fun q => Ψ q κ) p_min * L μ) *
            pderivE4 α (pderivE4 β (fun z => Ψ z lam)) p_min := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun κ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun lam _ => ?_
          refine Finset.sum_congr rfl fun μ _ => by ring
    _ = ∑ κ : Fin 4, ∑ lam : Fin 4,
          minkowskiMetric4 0 κ lam * Ltilde κ *
            pderivE4 α (pderivE4 β (fun z => Ψ z lam)) p_min := by
          refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun lam _ => ?_
          rw [hJL κ]

/-- **Non-Existence of Embedded Compact Spacelike Trapped `2`-Surfaces under Any `C²` Local
Isometry into 4D Minkowski Spacetime**:
If `(U, g^{(4)}, T_time)` is an open 4D Lorentzian spacetime admitting a `C²` time-orientation-
preserving local isometric immersion `Ψ : (U, g^{(4)}) → (ℝ^{1+3}, m)` into flat 4D Minkowski
spacetime (not even required to be globally injective), then `(U, g^{(4)}, T_time)` contains *no*
embedded compact `C²` spacelike future-trapped `2`-surface `S` of any genus/topology or spacetime
tilt. -/
theorem no_embeddedSpacetimeTrappedSurface4_of_localIsometry_minkowski
    (g4 : Sym2Field4) (U : Set SpacetimePt4)
    (T_time : SpacetimePt4 → Fin 4 → ℝ)
    (Ψ : SpacetimePt4 → SpacetimePt4)
    (hU_open : IsOpen U)
    (hlor : IsLorentzianMetric4 g4 U)
    (hΨ_cd : ContDiffOn ℝ 2 Ψ U)
    (hΨ_pullback : ∀ p ∈ U, ∀ α β : Fin 4,
      g4 p α β = ∑ μ : Fin 4, ∑ ν : Fin 4,
        minkowskiMetric4 0 μ ν *
          pderivE4 α (fun q => Ψ q μ) p *
          pderivE4 β (fun q => Ψ q ν) p)
    (hT_timelike : ∀ p ∈ U, dotProduct (T_time p) ((g4 p).mulVec (T_time p)) < 0)
    (hT_future : ∀ p ∈ U, 0 < ∑ α : Fin 4, pderivE4 α (fun q => Ψ q 0) p * T_time p α)
    (S : Set SpacetimePt4) :
    ¬ IsEmbeddedSpacetimeTrappedSurface4 g4 U T_time S := by
  intro hS
  let φ : SpacetimePt4 → ℝ := fun p => Ψ p 0 - Ψ p 1
  have hΨ_contOn : ContinuousOn Ψ U := hΨ_cd.continuousOn
  have hφ_contOn : ContinuousOn φ S := by
    have hU : ContinuousOn φ U :=
      (((EuclideanSpace.proj (0 : Fin 4) : SpacetimePt4 →L[ℝ] ℝ).continuous.comp_continuousOn
        hΨ_contOn).sub
      ((EuclideanSpace.proj (1 : Fin 4) : SpacetimePt4 →L[ℝ] ℝ).continuous.comp_continuousOn
        hΨ_contOn))
    exact hU.mono hS.subset_U
  obtain ⟨p_min, hp_mem, hp_min⟩ :=
    hS.isCompact_S.exists_isMinOn hS.nonempty_S hφ_contOn
  have hp_U : p_min ∈ U := hS.subset_U hp_mem
  obtain ⟨σ, δ, hδ_pos, hσ_cd, hσ0, hσ_in, hγ_pos, htrap⟩ :=
    hS.local_trapped_chart p_min hp_mem
  have hσ_preU : IsOpen (σ ⁻¹' U) := hU_open.preimage hσ_cd.continuous
  have h0_preU : (0 : Fin 2 → ℝ) ∈ σ ⁻¹' U := by simp [hσ0, hp_U]
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.isOpen_iff.mp hσ_preU 0 h0_preU
  let r₀ : ℝ := min (δ / 2) (δ₁ / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
  have hr₀_lt_δ : r₀ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr₀_lt_δ₁ : r₀ < δ₁ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let ζ : (Fin 2 → ℝ) → ℝ := fun u =>
    Real.smoothTransition ((r₀ ^ 2 - ((u 0) ^ 2 + (u 1) ^ 2)) / (r₀ ^ 2 / 2))
  have hζ_cd : ContDiff ℝ 2 ζ := by
    have hu0 : ContDiff ℝ 2 (fun u : Fin 2 → ℝ => u 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)).contDiff.of_le le_top
    have hu1 : ContDiff ℝ 2 (fun u : Fin 2 → ℝ => u 1) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2)).contDiff.of_le le_top
    exact (Real.smoothTransition.contDiff : ContDiff ℝ 2 Real.smoothTransition).comp
      ((contDiff_const.sub ((hu0.pow 2).add (hu1.pow 2))).div_const (r₀ ^ 2 / 2))
  let u_cut : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u => ζ u • u
  have hu_cut_cd : ContDiff ℝ 2 u_cut := hζ_cd.smul contDiff_id
  have hu_cut_sq : ∀ u : Fin 2 → ℝ, (u_cut u 0) ^ 2 + (u_cut u 1) ^ 2 ≤ r₀ ^ 2 := by
    intro u
    by_cases hle : (u 0) ^ 2 + (u 1) ^ 2 ≤ r₀ ^ 2
    · have hζ0 : 0 ≤ ζ u := Real.smoothTransition.nonneg _
      have hζ1 : ζ u ≤ 1 := Real.smoothTransition.le_one _
      have hζ_sq : (ζ u) ^ 2 ≤ 1 := by nlinarith
      dsimp [u_cut]
      nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    · have hzero : ζ u = 0 := by
        apply Real.smoothTransition.zero_of_nonpos
        apply div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      simp [u_cut, hzero, sq_nonneg]
  have hσ_cut_in_U : ∀ u : Fin 2 → ℝ, σ (u_cut u) ∈ U := by
    intro u
    apply hδ₁_ball
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hδ₁_pos]
    intro A
    have hsq := hu_cut_sq u
    fin_cases A <;> simp only [Real.norm_eq_abs]
    · change |u_cut u 0| < δ₁
      have habs : |u_cut u 0| ≤ r₀ := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (le_of_lt hr₀_pos)]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u_cut u 1)])
      linarith
    · change |u_cut u 1| < δ₁
      have habs : |u_cut u 1| ≤ r₀ := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (le_of_lt hr₀_pos)]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u_cut u 0)])
      linarith
  have hu_cut_eq_near0 : ∀ u : Fin 2 → ℝ, (u 0) ^ 2 + (u 1) ^ 2 ≤ r₀ ^ 2 / 2 → u_cut u = u := by
    intro u hu
    have hζ1 : ζ u = 1 := by
      apply Real.smoothTransition.one_of_one_le
      have hr2_pos : 0 < r₀ ^ 2 / 2 := by positivity
      rw [le_div_iff₀ hr2_pos]
      linarith
    simp [u_cut, hζ1]
  let σtilde : (Fin 2 → ℝ) → SpacetimePt4 := fun u => Ψ (σ (u_cut u))
  have hσtilde_cd : ContDiff ℝ 2 σtilde :=
    hΨ_cd.comp_contDiff (hσ_cd.comp hu_cut_cd) hσ_cut_in_U
  let h : (Fin 2 → ℝ) → ℝ := fun u => σtilde u 0 - σtilde u 1
  have hh_cd : ContDiff ℝ 2 h :=
    (((EuclideanSpace.proj (0 : Fin 4) : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp
      hσtilde_cd).sub
    (((EuclideanSpace.proj (1 : Fin 4) : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp
      hσtilde_cd)
  have hball_eq : ∀ᶠ u : Fin 2 → ℝ in nhds 0, σtilde u = Ψ (σ u) := by
    rw [Metric.eventually_nhds_iff]
    refine ⟨r₀ / 2, by positivity, fun u hu => ?_⟩
    have hu_norm : ‖u‖ < r₀ / 2 := by simpa [dist_zero_right] using hu
    have h0 : |u 0| ≤ ‖u‖ := norm_le_pi_norm u 0
    have h1 : |u 1| ≤ ‖u‖ := norm_le_pi_norm u 1
    have hsq : (u 0) ^ 2 + (u 1) ^ 2 ≤ r₀ ^ 2 / 2 := by
      have h0sq : (u 0) ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [abs_nonneg (u 0), sq_abs (u 0)]
      have h1sq : (u 1) ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [abs_nonneg (u 1), sq_abs (u 1)]
      have hnsq : ‖u‖ ^ 2 < (r₀ / 2) ^ 2 := by nlinarith [norm_nonneg u]
      nlinarith [sq_pos_of_pos hr₀_pos]
    simp [σtilde, hu_cut_eq_near0 u hsq]
  have hh_min : IsLocalMin h 0 := by
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [hball_eq, Metric.ball_mem_nhds (0 : Fin 2 → ℝ) (show 0 < r₀ / 2 by positivity)]
      with u heq hu
    have hu_norm : ‖u‖ < r₀ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hu
    have h0 : |u 0| ≤ ‖u‖ := norm_le_pi_norm u 0
    have h1 : |u 1| ≤ ‖u‖ := norm_le_pi_norm u 1
    have hu_sq : (u 0) ^ 2 + (u 1) ^ 2 < δ ^ 2 := by
      have h0sq : (u 0) ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [abs_nonneg (u 0), sq_abs (u 0)]
      have h1sq : (u 1) ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [abs_nonneg (u 1), sq_abs (u 1)]
      have hnsq : ‖u‖ ^ 2 < (r₀ / 2) ^ 2 := by nlinarith [norm_nonneg u]
      have hr_sq : r₀ ^ 2 < δ ^ 2 := by nlinarith
      nlinarith [sq_pos_of_pos hr₀_pos]
    have h0_eq : σtilde 0 = Ψ p_min := by
      have h0_le : (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 ≤ r₀ ^ 2 / 2 := by
        have := sq_pos_of_pos hr₀_pos
        linarith
      simp [σtilde, hu_cut_eq_near0 0 h0_le, hσ0]
    have hle := hp_min (hσ_in u hu_sq)
    dsimp [h, φ] at hle ⊢
    rw [h0_eq, heq]
    exact hle
  -- Jacobian `J μ α = ∂_α Ψ^μ(p_min)` and metric factorization `g4 p_min = Jᵀ * m * J`
  let J : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ α => pderivE4 α (fun q => Ψ q μ) p_min
  have hg_fact : g4 p_min = Jᵀ * minkowskiMetric4 0 * J := by
    ext α β
    rw [hΨ_pullback p_min hp_U α β]
    simp only [J, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    ring
  have hJ_det_ne : J.det ≠ 0 := by
    have hdet_neg := hlor.det_neg p_min hp_U
    rw [hg_fact, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet_neg
    intro h0
    rw [h0, zero_mul, zero_mul] at hdet_neg
    exact lt_irrefl 0 hdet_neg
  have hJ_unit : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ_det_ne
  let Ltilde : Fin 4 → ℝ := ![1, 1, 0, 0]
  let L : Fin 4 → ℝ := J⁻¹.mulVec Ltilde
  have hJL : J.mulVec L = Ltilde := by
    dsimp [L]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J hJ_unit, Matrix.one_mulVec]
  have hL_ne : L ≠ 0 := by
    intro h0
    have : J.mulVec L = 0 := by rw [h0, Matrix.mulVec_zero]
    rw [hJL] at this
    have := congrFun this 0
    norm_num [Ltilde] at this
  have hquad_pull : ∀ v w : Fin 4 → ℝ,
      dotProduct v ((g4 p_min).mulVec w) =
        dotProduct (J.mulVec v) ((minkowskiMetric4 0).mulVec (J.mulVec w)) := by
    intro v w
    rw [hg_fact]
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
    simp only [Fin.sum_univ_four]
    ring
  have hL_null : dotProduct L ((g4 p_min).mulVec L) = 0 := by
    rw [hquad_pull L L, hJL]
    simp [Ltilde, minkowskiMetric4, dotProduct, Matrix.mulVec, Matrix.diagonal, Fin.sum_univ_four]
  have hL_fut : dotProduct L ((g4 p_min).mulVec (T_time p_min)) < 0 := by
    rw [hquad_pull L (T_time p_min), hJL]
    let V : Fin 4 → ℝ := J.mulVec (T_time p_min)
    have hV_time : dotProduct V ((minkowskiMetric4 0).mulVec V) < 0 := by
      rw [← hquad_pull (T_time p_min) (T_time p_min)]
      exact hT_timelike p_min hp_U
    have hV0_pos : 0 < V 0 := by
      dsimp [V, J, Matrix.mulVec, dotProduct]
      exact hT_future p_min hp_U
    simp only [minkowskiMetric4, dotProduct, Matrix.mulVec, Matrix.diagonal, Matrix.of_apply,
      Fin.sum_univ_four] at hV_time
    norm_num at hV_time
    have hV1_lt : V 1 < V 0 := by
      by_contra hge
      have hV0_le : V 0 ≤ V 1 := le_of_not_gt hge
      nlinarith [sq_nonneg (V 2), sq_nonneg (V 3)]
    change dotProduct Ltilde ((minkowskiMetric4 0).mulVec V) < 0
    simp only [Ltilde, minkowskiMetric4, dotProduct, Matrix.mulVec, Matrix.diagonal,
      Matrix.of_apply, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    linarith
  -- First and second derivatives of `σtilde = Ψ ∘ σ` near `u = 0`
  have hΨ_cdAt : ∀ q ∈ U, ∀ κ : Fin 4, ContDiffAt ℝ 2 (fun z => Ψ z κ) q := by
    intro q hq κ
    exact (((EuclideanSpace.proj κ : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).contDiffAt.comp
      q (hΨ_cd.contDiffAt (hU_open.mem_nhds hq)))
  have hσ_decomp : ∀ u : Fin 2 → ℝ, σ u = ∑ α : Fin 4, (σ u α) • basisE4 α := by
    intro u; ext α; fin_cases α <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four]
  have hσ_coord_cd : ∀ α : Fin 4, ContDiff ℝ 2 (fun u => σ u α) := fun α =>
    ((EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp hσ_cd
  have hσ_fderiv_decomp : ∀ v : Fin 2 → ℝ, ∀ B : Fin 2,
      fderiv ℝ σ v (Pi.single B 1) =
        ∑ β : Fin 4, (fderiv ℝ (fun u => σ u β) v (Pi.single B 1)) • basisE4 β := by
    intro v B
    have hsum0 : HasFDerivAt (fun u => ∑ β : Fin 4, (σ u β) • basisE4 β)
        (∑ β : Fin 4, (fderiv ℝ (fun u => σ u β) v).smulRight (basisE4 β)) v :=
      HasFDerivAt.fun_sum fun β _ =>
        (((hσ_coord_cd β).differentiable (by decide) v).hasFDerivAt).smul_const (basisE4 β)
    rw [← funext hσ_decomp] at hsum0
    rw [hsum0.fderiv]
    simp [_root_.sum_apply, ContinuousLinearMap.smulRight_apply]
  have hΨ_fderiv_decomp : ∀ q ∈ U, ∀ κ : Fin 4, ∀ w : SpacetimePt4,
      fderiv ℝ (fun z => Ψ z κ) q w =
        ∑ α : Fin 4, (w α) * pderivE4 α (fun z => Ψ z κ) q := by
    intro q hq κ w
    have hw : w = ∑ α : Fin 4, (w α) • basisE4 α := by
      ext α; fin_cases α <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four]
    conv_lhs => rw [hw]
    simp [pderivE4, map_sum, map_smul, smul_eq_mul]
  have h1st_chain : ∀ κ : Fin 4, ∀ B : Fin 2,
      fderiv ℝ (fun u => σtilde u κ) 0 (Pi.single B 1) =
        ∑ β : Fin 4, J κ β * fderiv ℝ (fun u => σ u β) 0 (Pi.single B 1) := by
    intro κ B
    have hev_κ : (fun u => σtilde u κ) =ᶠ[nhds 0] (fun u => Ψ (σ u) κ) :=
      hball_eq.mono fun u hu => congrArg (fun z : SpacetimePt4 => z κ) hu
    rw [hev_κ.fderiv_eq]
    have hcomp : fderiv ℝ (fun u => Ψ (σ u) κ) 0 =
        (fderiv ℝ (fun z => Ψ z κ) p_min).comp (fderiv ℝ σ 0) := by
      have hdΨ : DifferentiableAt ℝ (fun z => Ψ z κ) (σ 0) := by
        rw [hσ0]; exact (hΨ_cdAt p_min hp_U κ).differentiableAt (by decide)
      have hdσ : DifferentiableAt ℝ σ 0 := hσ_cd.differentiable (by decide) 0
      have hc := (hdΨ.hasFDerivAt.comp (0 : Fin 2 → ℝ) hdσ.hasFDerivAt).fderiv
      rwa [hσ0] at hc
    rw [hcomp, ContinuousLinearMap.comp_apply, hσ_fderiv_decomp 0 B,
      hΨ_fderiv_decomp p_min hp_U κ]
    refine Finset.sum_congr rfl fun β _ => ?_
    have hcoord : (∑ γ : Fin 4, (fderiv ℝ (fun u => σ u γ) 0 (Pi.single B 1)) • basisE4 γ) β =
        fderiv ℝ (fun u => σ u β) 0 (Pi.single B 1) := by
      fin_cases β <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four]
    rw [hcoord]
    dsimp [J]
    ring
  have hdh0 : fderiv ℝ h 0 = 0 := hh_min.fderiv_eq_zero
  have hfderiv_h : ∀ v : Fin 2 → ℝ,
      fderiv ℝ h v =
        fderiv ℝ (fun u => σtilde u 0) v - fderiv ℝ (fun u => σtilde u 1) v := by
    intro v
    have hd0 : DifferentiableAt ℝ (fun u => σtilde u 0) v :=
      ((((EuclideanSpace.proj (0 : Fin 4) : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp
        hσtilde_cd).differentiable (by decide)) v
    have hd1 : DifferentiableAt ℝ (fun u => σtilde u 1) v :=
      ((((EuclideanSpace.proj (1 : Fin 4) : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp
        hσtilde_cd).differentiable (by decide)) v
    exact (hd0.hasFDerivAt.sub hd1.hasFDerivAt).fderiv
  have hL_orth : ∀ A : Fin 2,
      ∑ α : Fin 4, ∑ β : Fin 4,
        g4 p_min α β * L α * fderiv ℝ (fun u => σ u β) 0 (Pi.single A 1) = 0 := by
    intro A
    have hA0 : fderiv ℝ h 0 (Pi.single A 1) = 0 := by rw [hdh0]; simp
    rw [hfderiv_h 0, _root_.sub_apply, h1st_chain 0 A, h1st_chain 1 A] at hA0
    simp only [Fin.sum_univ_four] at hA0
    have hpull :
        ∑ α : Fin 4, ∑ β : Fin 4,
          g4 p_min α β * L α * fderiv ℝ (fun u => σ u β) 0 (Pi.single A 1) =
        dotProduct L ((g4 p_min).mulVec (fun β => fderiv ℝ (fun u => σ u β) 0 (Pi.single A 1))) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
    rw [hpull, hquad_pull, hJL]
    have hJw : J.mulVec (fun β => fderiv ℝ (fun u => σ u β) 0 (Pi.single A 1)) =
        fun κ => ∑ β : Fin 4, J κ β * fderiv ℝ (fun u => σ u β) 0 (Pi.single A 1) := rfl
    rw [hJw]
    simp only [Ltilde, minkowskiMetric4, dotProduct, Matrix.mulVec, Matrix.diagonal,
      Matrix.of_apply, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    linarith
  have hneg := htrap L hL_ne hL_fut hL_null hL_orth
  dsimp only at hneg
  generalize hγ_def :
    (Matrix.of fun A B : Fin 2 =>
      ∑ α : Fin 4, ∑ β : Fin 4,
        g4 p_min α β *
          fderiv ℝ (fun u => σ u α) 0 (Pi.single A 1) *
          fderiv ℝ (fun u => σ u β) 0 (Pi.single B 1)) = γ_mat at hγ_pos hneg
  have hhess_nonneg := trace_hessian2_nonneg_of_isLocalMin hh_cd hh_min hγ_pos.inv
  -- Second-derivative chain rule for `σtilde^κ` at `u = 0`
  have h2nd_chain : ∀ κ : Fin 4, ∀ A B : Fin 2,
      fderiv ℝ (fun v => fderiv ℝ (fun u => σtilde u κ) v (Pi.single B 1)) 0 (Pi.single A 1) =
        ∑ ν : Fin 4, J κ ν *
          fderiv ℝ (fun v => fderiv ℝ (fun u => σ u ν) v (Pi.single B 1)) 0 (Pi.single A 1) +
        ∑ α : Fin 4, ∑ β : Fin 4,
          pderivE4 α (pderivE4 β (fun z => Ψ z κ)) p_min *
            fderiv ℝ (fun u => σ u α) 0 (Pi.single A 1) *
            fderiv ℝ (fun u => σ u β) 0 (Pi.single B 1) := by
    intro κ A B
    have hev_1st :
        (fun v => fderiv ℝ (fun u => σtilde u κ) v (Pi.single B 1)) =ᶠ[nhds 0]
        (fun v => ∑ β : Fin 4,
          pderivE4 β (fun z => Ψ z κ) (σ v) *
            fderiv ℝ (fun u => σ u β) v (Pi.single B 1)) := by
      have hev_open : ∀ᶠ v : Fin 2 → ℝ in nhds 0,
          (fun u => σtilde u κ) =ᶠ[nhds v] (fun u => Ψ (σ u) κ) := by
        obtain ⟨ε_b, hε_b_pos, hε_b⟩ := Metric.eventually_nhds_iff.mp hball_eq
        rw [Metric.eventually_nhds_iff]
        refine ⟨ε_b / 2, by positivity, fun v hv => ?_⟩
        rw [Filter.EventuallyEq, Metric.eventually_nhds_iff]
        refine ⟨ε_b / 2, by positivity, fun u hu => ?_⟩
        have hdist0 : dist u 0 < ε_b :=
          lt_of_le_of_lt (dist_triangle u v 0) (by linarith)
        exact congrArg (fun z : SpacetimePt4 => z κ) (hε_b hdist0)
      filter_upwards [hev_open, hσ_cd.continuous.continuousAt.eventually (hU_open.mem_nhds (by simpa [hσ0] using hp_U))]
        with v hev_v hσv_U
      rw [hev_v.fderiv_eq]
      have hdΨ : DifferentiableAt ℝ (fun z => Ψ z κ) (σ v) :=
        (hΨ_cdAt (σ v) hσv_U κ).differentiableAt (by decide)
      have hdσ : DifferentiableAt ℝ σ v := hσ_cd.differentiable (by decide) v
      have hcomp : fderiv ℝ (fun u => Ψ (σ u) κ) v =
          (fderiv ℝ (fun z => Ψ z κ) (σ v)).comp (fderiv ℝ σ v) :=
        (hdΨ.hasFDerivAt.comp v hdσ.hasFDerivAt).fderiv
      rw [hcomp, ContinuousLinearMap.comp_apply, hσ_fderiv_decomp v B,
        hΨ_fderiv_decomp (σ v) hσv_U κ]
      refine Finset.sum_congr rfl fun β _ => ?_
      have hcoord : (∑ γ : Fin 4, (fderiv ℝ (fun u => σ u γ) v (Pi.single B 1)) • basisE4 γ) β =
          fderiv ℝ (fun u => σ u β) v (Pi.single B 1) := by
        fin_cases β <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four]
      rw [hcoord, mul_comm]
    rw [hev_1st.fderiv_eq]
    have hdg : ∀ β : Fin 4,
        DifferentiableAt ℝ (fun v => pderivE4 β (fun z => Ψ z κ) (σ v)) 0 := by
      intro β
      have hd_pΨ : DifferentiableAt ℝ (pderivE4 β (fun z => Ψ z κ)) (σ 0) := by
        rw [hσ0]
        have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ (fun z => Ψ z κ)) p_min :=
          (hΨ_cdAt p_min hp_U κ).fderiv_right (m := 1) (by decide)
        exact (((ContinuousLinearMap.apply ℝ ℝ (basisE4 β)).contDiff.of_le le_top).contDiffAt.comp
          p_min hcd1).differentiableAt one_ne_zero
      exact hd_pΨ.comp 0 (hσ_cd.differentiable (by decide) 0)
    have hfg_eq : ∀ β : Fin 4,
        fderiv ℝ (fun v => pderivE4 β (fun z => Ψ z κ) (σ v)) 0 =
          (fderiv ℝ (pderivE4 β (fun z => Ψ z κ)) p_min).comp (fderiv ℝ σ 0) := by
      intro β
      have hd_pΨ : DifferentiableAt ℝ (pderivE4 β (fun z => Ψ z κ)) (σ 0) := by
        rw [hσ0]
        have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ (fun z => Ψ z κ)) p_min :=
          (hΨ_cdAt p_min hp_U κ).fderiv_right (m := 1) (by decide)
        exact (((ContinuousLinearMap.apply ℝ ℝ (basisE4 β)).contDiff.of_le le_top).contDiffAt.comp
          p_min hcd1).differentiableAt one_ne_zero
      have hc := fderiv_comp (0 : Fin 2 → ℝ) hd_pΨ (hσ_cd.differentiable (by decide) 0)
      rwa [hσ0] at hc
    have hdk : ∀ β : Fin 4,
        DifferentiableAt ℝ (fun v => fderiv ℝ (fun u => σ u β) v (Pi.single B 1)) 0 := by
      intro β
      exact (((ContinuousLinearMap.apply ℝ ℝ (Pi.single B (1 : ℝ))).contDiff.of_le le_top).comp
        ((hσ_coord_cd β).fderiv_right (m := 1) (by decide))).differentiable (by decide) 0
    have hsum_fderiv :
        fderiv ℝ (fun v => ∑ β : Fin 4,
          pderivE4 β (fun z => Ψ z κ) (σ v) *
            fderiv ℝ (fun u => σ u β) v (Pi.single B 1)) 0 =
        ∑ β : Fin 4,
          fderiv ℝ (fun v =>
            pderivE4 β (fun z => Ψ z κ) (σ v) *
              fderiv ℝ (fun u => σ u β) v (Pi.single B 1)) 0 :=
      fderiv_fun_sum fun β _ => (hdg β).mul (hdk β)
    rw [hsum_fderiv, _root_.sum_apply]
    have hmul_each : ∀ β : Fin 4,
        fderiv ℝ (fun v =>
          pderivE4 β (fun z => Ψ z κ) (σ v) *
            fderiv ℝ (fun u => σ u β) v (Pi.single B 1)) 0 (Pi.single A 1) =
        J κ β * fderiv ℝ (fun v => fderiv ℝ (fun u => σ u β) v (Pi.single B 1)) 0 (Pi.single A 1) +
        (fderiv ℝ (fun u => σ u β) 0 (Pi.single B 1)) *
          (fderiv ℝ (pderivE4 β (fun z => Ψ z κ)) p_min (fderiv ℝ σ 0 (Pi.single A 1))) := by
      intro β
      have hm := fderiv_fun_mul (hdg β) (hdk β)
      rw [hm, hfg_eq β, hσ0]
      simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
        smul_eq_mul, J, Matrix.of_apply]
    simp_rw [hmul_each]
    rw [Finset.sum_add_distrib]
    congr 1
    have hexp : ∀ β : Fin 4,
        fderiv ℝ (pderivE4 β (fun z => Ψ z κ)) p_min (fderiv ℝ σ 0 (Pi.single A 1)) =
          ∑ α : Fin 4, pderivE4 α (pderivE4 β (fun z => Ψ z κ)) p_min *
            fderiv ℝ (fun u => σ u α) 0 (Pi.single A 1) := by
      intro β
      rw [hσ_fderiv_decomp 0 A]
      simp only [map_sum, map_smul, smul_eq_mul, pderivE4]
      refine Finset.sum_congr rfl fun α _ => ?_
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    ring
  have hchrist_pull : ∀ α β : Fin 4,
      ∑ μ : Fin 4, ∑ ν : Fin 4, g4 p_min μ ν * L μ * christoffel4 g4 p_min ν α β =
        ∑ κ : Fin 4, ∑ lam : Fin 4,
          minkowskiMetric4 0 κ lam * Ltilde κ *
            pderivE4 α (pderivE4 β (fun z => Ψ z lam)) p_min :=
    christoffel_pullback_minkowski g4 U Ψ p_min L Ltilde hU_open hp_U
      (hlor.det_neg p_min hp_U) (hΨ_cdAt p_min hp_U) hΨ_pullback
      (fun κ => by
        have := congrFun hJL κ
        simpa [J, Matrix.mulVec, dotProduct] using this)
  have h2nd_h : ∀ A B : Fin 2,
      fderiv ℝ (fun w => fderiv ℝ h w (Pi.single B 1)) 0 (Pi.single A 1) =
        fderiv ℝ (fun v => fderiv ℝ (fun u => σtilde u 0) v (Pi.single B 1)) 0 (Pi.single A 1) -
        fderiv ℝ (fun v => fderiv ℝ (fun u => σtilde u 1) v (Pi.single B 1)) 0 (Pi.single A 1) := by
    intro A B
    have hfn : (fun w => fderiv ℝ h w (Pi.single B 1)) =
        (fun v => fderiv ℝ (fun u => σtilde u 0) v (Pi.single B 1) -
                  fderiv ℝ (fun u => σtilde u 1) v (Pi.single B 1)) := by
      ext v; rw [hfderiv_h v, _root_.sub_apply]
    rw [hfn]
    have hd0 : DifferentiableAt ℝ
        (fun v => fderiv ℝ (fun u => σtilde u 0) v (Pi.single B 1)) 0 := by
      have hcd : ContDiff ℝ 2 (fun u : Fin 2 → ℝ => σtilde u 0) :=
        ((EuclideanSpace.proj (0 : Fin 4) : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp
          hσtilde_cd
      exact (((ContinuousLinearMap.apply ℝ ℝ (Pi.single B (1 : ℝ))).contDiff.of_le le_top).comp
        (hcd.fderiv_right (m := 1) (by decide))).differentiable (by decide) 0
    have hd1 : DifferentiableAt ℝ
        (fun v => fderiv ℝ (fun u => σtilde u 1) v (Pi.single B 1)) 0 := by
      have hcd : ContDiff ℝ 2 (fun u : Fin 2 → ℝ => σtilde u 1) :=
        ((EuclideanSpace.proj (1 : Fin 4) : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp
          hσtilde_cd
      exact (((ContinuousLinearMap.apply ℝ ℝ (Pi.single B (1 : ℝ))).contDiff.of_le le_top).comp
        (hcd.fderiv_right (m := 1) (by decide))).differentiable (by decide) 0
    have hsub_fd :
        fderiv ℝ (fun v => fderiv ℝ (fun u => σtilde u 0) v (Pi.single B 1) -
                           fderiv ℝ (fun u => σtilde u 1) v (Pi.single B 1)) 0 =
        fderiv ℝ (fun v => fderiv ℝ (fun u => σtilde u 0) v (Pi.single B 1)) 0 -
        fderiv ℝ (fun v => fderiv ℝ (fun u => σtilde u 1) v (Pi.single B 1)) 0 :=
      (hd0.hasFDerivAt.sub hd1.hasFDerivAt).fderiv
    rw [hsub_fd, _root_.sub_apply]
  have hterm_AB : ∀ A B : Fin 2,
      ∑ μ : Fin 4, ∑ ν : Fin 4, g4 p_min μ ν * L μ *
        (fderiv ℝ (fun v => fderiv ℝ (fun u => σ u ν) v (Pi.single B 1)) 0 (Pi.single A 1) +
          ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g4 p_min ν α β *
              fderiv ℝ (fun u => σ u α) 0 (Pi.single A 1) *
              fderiv ℝ (fun u => σ u β) 0 (Pi.single B 1)) =
      -fderiv ℝ (fun w => fderiv ℝ h w (Pi.single B 1)) 0 (Pi.single A 1) := by
    intro A B
    have hsplit :
        ∑ μ : Fin 4, ∑ ν : Fin 4, g4 p_min μ ν * L μ *
          (fderiv ℝ (fun v => fderiv ℝ (fun u => σ u ν) v (Pi.single B 1)) 0 (Pi.single A 1) +
            ∑ α : Fin 4, ∑ β : Fin 4,
              christoffel4 g4 p_min ν α β *
                fderiv ℝ (fun u => σ u α) 0 (Pi.single A 1) *
                fderiv ℝ (fun u => σ u β) 0 (Pi.single B 1)) =
        (∑ μ : Fin 4, ∑ ν : Fin 4, g4 p_min μ ν * L μ *
          fderiv ℝ (fun v => fderiv ℝ (fun u => σ u ν) v (Pi.single B 1)) 0 (Pi.single A 1)) +
        ∑ α : Fin 4, ∑ β : Fin 4,
          (∑ μ : Fin 4, ∑ ν : Fin 4, g4 p_min μ ν * L μ * christoffel4 g4 p_min ν α β) *
            fderiv ℝ (fun u => σ u α) 0 (Pi.single A 1) *
            fderiv ℝ (fun u => σ u β) 0 (Pi.single B 1) :=
      sum4_pull_out (fun μ ν => g4 p_min μ ν * L μ)
        (fun ν => fderiv ℝ (fun v => fderiv ℝ (fun u => σ u ν) v (Pi.single B 1)) 0 (Pi.single A 1))
        (christoffel4 g4 p_min)
        (fun α => fderiv ℝ (fun u => σ u α) 0 (Pi.single A 1))
        (fun β => fderiv ℝ (fun u => σ u β) 0 (Pi.single B 1))
    rw [hsplit]
    have hfirst :
        ∑ μ : Fin 4, ∑ ν : Fin 4, g4 p_min μ ν * L μ *
          fderiv ℝ (fun v => fderiv ℝ (fun u => σ u ν) v (Pi.single B 1)) 0 (Pi.single A 1) =
        -(∑ ν : Fin 4, J 0 ν *
            fderiv ℝ (fun v => fderiv ℝ (fun u => σ u ν) v (Pi.single B 1)) 0 (Pi.single A 1)) +
         (∑ ν : Fin 4, J 1 ν *
            fderiv ℝ (fun v => fderiv ℝ (fun u => σ u ν) v (Pi.single B 1)) 0 (Pi.single A 1)) := by
      have hp1 :
          ∑ μ : Fin 4, ∑ ν : Fin 4, g4 p_min μ ν * L μ *
            fderiv ℝ (fun v => fderiv ℝ (fun u => σ u ν) v (Pi.single B 1)) 0 (Pi.single A 1) =
          dotProduct L ((g4 p_min).mulVec fun ν =>
            fderiv ℝ (fun v => fderiv ℝ (fun u => σ u ν) v (Pi.single B 1)) 0 (Pi.single A 1)) := by
        simp only [dotProduct, Matrix.mulVec]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => by ring
      rw [hp1, hquad_pull, hJL]
      dsimp [Ltilde]
      rw [minkowski_Ltilde_dot]
      rfl
    have hsecond :
        ∑ α : Fin 4, ∑ β : Fin 4,
          (∑ μ : Fin 4, ∑ ν : Fin 4, g4 p_min μ ν * L μ * christoffel4 g4 p_min ν α β) *
            fderiv ℝ (fun u => σ u α) 0 (Pi.single A 1) *
            fderiv ℝ (fun u => σ u β) 0 (Pi.single B 1) =
        -(∑ α : Fin 4, ∑ β : Fin 4,
            pderivE4 α (pderivE4 β (fun z => Ψ z 0)) p_min *
              fderiv ℝ (fun u => σ u α) 0 (Pi.single A 1) *
              fderiv ℝ (fun u => σ u β) 0 (Pi.single B 1)) +
         (∑ α : Fin 4, ∑ β : Fin 4,
            pderivE4 α (pderivE4 β (fun z => Ψ z 1)) p_min *
              fderiv ℝ (fun u => σ u α) 0 (Pi.single A 1) *
              fderiv ℝ (fun u => σ u β) 0 (Pi.single B 1)) := by
      have hcp : ∀ α β : Fin 4,
          ∑ μ : Fin 4, ∑ ν : Fin 4, g4 p_min μ ν * L μ * christoffel4 g4 p_min ν α β =
            -pderivE4 α (pderivE4 β (fun z => Ψ z 0)) p_min +
             pderivE4 α (pderivE4 β (fun z => Ψ z 1)) p_min := by
        intro α β
        rw [hchrist_pull α β]
        exact minkowski_Ltilde_sum (fun lam => pderivE4 α (pderivE4 β (fun z => Ψ z lam)) p_min)
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β _ => by
        rw [hcp α β]
        ring
    rw [hfirst, hsecond, h2nd_h A B, h2nd_chain 0 A B, h2nd_chain 1 A B]
    ring
  have heq_trace :
      -(∑ A : Fin 2, ∑ B : Fin 2, γ_mat⁻¹ A B *
          ∑ μ : Fin 4, ∑ ν : Fin 4, g4 p_min μ ν * L μ *
            (fderiv ℝ (fun v => fderiv ℝ (fun u => σ u ν) v (Pi.single B 1)) 0 (Pi.single A 1) +
              ∑ α : Fin 4, ∑ β : Fin 4,
                christoffel4 g4 p_min ν α β *
                  fderiv ℝ (fun u => σ u α) 0 (Pi.single A 1) *
                  fderiv ℝ (fun u => σ u β) 0 (Pi.single B 1))) =
      ∑ A : Fin 2, ∑ B : Fin 2, γ_mat⁻¹ A B *
        fderiv ℝ (fun w => fderiv ℝ h w (Pi.single B 1)) 0 (Pi.single A 1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [hterm_AB A B]
    ring
  linarith

/-- **Non-Existence of Embedded Compact Spacelike Trapped `2`-Surfaces in 4D Minkowski Spacetime**:
Flat 4D Minkowski spacetime `(ℝ^{1+3}, m)` contains *no* embedded compact `C²` spacelike
future-trapped `2`-surface `S` of any genus/topology or spacetime tilt. -/
theorem no_embeddedSpacetimeTrappedSurface4_minkowski
    (S : Set SpacetimePt4) :
    ¬ IsEmbeddedSpacetimeTrappedSurface4 minkowskiMetric4 Set.univ (fun _ => ![1, 0, 0, 0]) S := by
  intro hS
  let φ : SpacetimePt4 → ℝ := fun p => p 0 - p 1
  have hφ_cont : Continuous φ :=
    ((EuclideanSpace.proj (0 : Fin 4) : SpacetimePt4 →L[ℝ] ℝ).continuous).sub
      ((EuclideanSpace.proj (1 : Fin 4) : SpacetimePt4 →L[ℝ] ℝ).continuous)
  obtain ⟨p_min, hp_mem, hp_min⟩ :=
    hS.isCompact_S.exists_isMinOn hS.nonempty_S hφ_cont.continuousOn
  obtain ⟨σ, δ, hδ_pos, hσ_cd, hσ0, hσ_in, hγ_pos, htrap⟩ :=
    hS.local_trapped_chart p_min hp_mem
  let h : (Fin 2 → ℝ) → ℝ := fun u => σ u 0 - σ u 1
  have hh_cd : ContDiff ℝ 2 h := by
    have h0 : ContDiff ℝ 2 (fun u : Fin 2 → ℝ => σ u 0) :=
      ((EuclideanSpace.proj (0 : Fin 4) : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp hσ_cd
    have h1 : ContDiff ℝ 2 (fun u : Fin 2 → ℝ => σ u 1) :=
      ((EuclideanSpace.proj (1 : Fin 4) : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp hσ_cd
    exact h0.sub h1
  have hh_min : IsLocalMin h 0 := by
    rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
    refine ⟨δ / 2, by positivity, fun u hu => ?_⟩
    have hu_norm : ‖u‖ < δ / 2 := by simpa [dist_zero_right] using hu
    have hu0 : |u 0| ≤ ‖u‖ := norm_le_pi_norm u 0
    have hu1 : |u 1| ≤ ‖u‖ := norm_le_pi_norm u 1
    have hu_sq : (u 0) ^ 2 + (u 1) ^ 2 < δ ^ 2 := by
      have h0sq : (u 0) ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [abs_nonneg (u 0), sq_abs (u 0)]
      have h1sq : (u 1) ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [abs_nonneg (u 1), sq_abs (u 1)]
      have hnsq : ‖u‖ ^ 2 < (δ / 2) ^ 2 := by nlinarith [norm_nonneg u]
      have hδ_sq : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
      nlinarith
    have hmem : σ u ∈ S := hσ_in u hu_sq
    have hle := hp_min hmem
    simpa [h, φ, hσ0] using hle
  have hdh0 : fderiv ℝ h 0 = 0 := hh_min.fderiv_eq_zero
  let L : Fin 4 → ℝ := ![1, 1, 0, 0]
  have hL_ne : L ≠ 0 := by intro hc; have := congrFun hc 0; norm_num [L] at this
  have hL_fut : dotProduct L ((minkowskiMetric4 p_min).mulVec ![1, 0, 0, 0]) < 0 := by
    simp [L, minkowskiMetric4, dotProduct, Matrix.mulVec, Matrix.diagonal, Fin.sum_univ_four]
  have hL_null : dotProduct L ((minkowskiMetric4 p_min).mulVec L) = 0 := by
    simp [L, minkowskiMetric4, dotProduct, Matrix.mulVec, Matrix.diagonal, Fin.sum_univ_four]
  have hσ_diff : ∀ ν : Fin 4, ∀ v : Fin 2 → ℝ,
      DifferentiableAt ℝ (fun u : Fin 2 → ℝ => σ u ν) v := by
    intro ν v
    exact ((((EuclideanSpace.proj ν : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp
      hσ_cd).differentiable (by decide)) v
  have hfderiv_h : ∀ v : Fin 2 → ℝ,
      fderiv ℝ h v =
        fderiv ℝ (fun u : Fin 2 → ℝ => σ u 0) v -
        fderiv ℝ (fun u : Fin 2 → ℝ => σ u 1) v := by
    intro v
    exact ((hσ_diff 0 v).hasFDerivAt.sub (hσ_diff 1 v).hasFDerivAt).fderiv
  have hL_orth : ∀ A : Fin 2,
      ∑ α : Fin 4, ∑ β : Fin 4,
        minkowskiMetric4 p_min α β * L α *
          fderiv ℝ (fun u => σ u β) 0 (Pi.single A 1) = 0 := by
    intro A
    have hA0 : fderiv ℝ h 0 (Pi.single A 1) = 0 := by rw [hdh0]; simp
    rw [hfderiv_h 0, _root_.sub_apply] at hA0
    simp only [L, minkowskiMetric4, Matrix.diagonal, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    linarith
  have hneg := htrap L hL_ne hL_fut hL_null hL_orth
  let γ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun A B : Fin 2 =>
    ∑ α : Fin 4, ∑ β : Fin 4,
      minkowskiMetric4 p_min α β *
        fderiv ℝ (fun u => σ u α) 0 (Pi.single A 1) *
        fderiv ℝ (fun u => σ u β) 0 (Pi.single B 1)
  have hγ_inv_pos : γ⁻¹.PosDef := hγ_pos.inv
  have hhess_nonneg := trace_hessian2_nonneg_of_isLocalMin hh_cd hh_min hγ_inv_pos
  have h2nd : ∀ A B : Fin 2,
      fderiv ℝ (fun w => fderiv ℝ h w (Pi.single B 1)) 0 (Pi.single A 1) =
        fderiv ℝ (fun v => fderiv ℝ (fun u => σ u 0) v (Pi.single B 1)) 0 (Pi.single A 1) -
        fderiv ℝ (fun v => fderiv ℝ (fun u => σ u 1) v (Pi.single B 1)) 0 (Pi.single A 1) := by
    intro A B
    have hfn : (fun w => fderiv ℝ h w (Pi.single B 1)) =
        (fun v => fderiv ℝ (fun u => σ u 0) v (Pi.single B 1) -
                  fderiv ℝ (fun u => σ u 1) v (Pi.single B 1)) := by
      ext v; rw [hfderiv_h v, _root_.sub_apply]
    rw [hfn]
    have hd0 : DifferentiableAt ℝ
        (fun v => fderiv ℝ (fun u => σ u 0) v (Pi.single B 1)) 0 := by
      have hcd : ContDiff ℝ 2 (fun u : Fin 2 → ℝ => σ u 0) :=
        ((EuclideanSpace.proj (0 : Fin 4) : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp hσ_cd
      exact (((ContinuousLinearMap.apply ℝ ℝ (Pi.single B (1 : ℝ))).contDiff.of_le le_top).comp
        (hcd.fderiv_right (m := 1) (by decide))).differentiable (by decide) 0
    have hd1 : DifferentiableAt ℝ
        (fun v => fderiv ℝ (fun u => σ u 1) v (Pi.single B 1)) 0 := by
      have hcd : ContDiff ℝ 2 (fun u : Fin 2 → ℝ => σ u 1) :=
        ((EuclideanSpace.proj (1 : Fin 4) : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp hσ_cd
      exact (((ContinuousLinearMap.apply ℝ ℝ (Pi.single B (1 : ℝ))).contDiff.of_le le_top).comp
        (hcd.fderiv_right (m := 1) (by decide))).differentiable (by decide) 0
    have hsub_fd :
        fderiv ℝ (fun v => fderiv ℝ (fun u => σ u 0) v (Pi.single B 1) -
                           fderiv ℝ (fun u => σ u 1) v (Pi.single B 1)) 0 =
        fderiv ℝ (fun v => fderiv ℝ (fun u => σ u 0) v (Pi.single B 1)) 0 -
        fderiv ℝ (fun v => fderiv ℝ (fun u => σ u 1) v (Pi.single B 1)) 0 :=
      (hd0.hasFDerivAt.sub hd1.hasFDerivAt).fderiv
    rw [hsub_fd, _root_.sub_apply]
  have heq_trace :
      -(∑ A : Fin 2, ∑ B : Fin 2, γ⁻¹ A B *
          ∑ μ : Fin 4, ∑ ν : Fin 4, minkowskiMetric4 p_min μ ν * L μ *
            (fderiv ℝ (fun v => fderiv ℝ (fun u => σ u ν) v (Pi.single B 1)) 0 (Pi.single A 1) +
              ∑ α : Fin 4, ∑ β : Fin 4,
                christoffel4 minkowskiMetric4 p_min ν α β *
                  fderiv ℝ (fun u => σ u α) 0 (Pi.single A 1) *
                  fderiv ℝ (fun u => σ u β) 0 (Pi.single B 1))) =
      ∑ A : Fin 2, ∑ B : Fin 2, γ⁻¹ A B *
        fderiv ℝ (fun w => fderiv ℝ h w (Pi.single B 1)) 0 (Pi.single A 1) := by
    simp only [christoffel4_minkowskiMetric4, zero_mul, Finset.sum_const_zero, add_zero]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [h2nd A B]
    simp only [L, minkowskiMetric4, Matrix.diagonal, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    ring
  dsimp only at hneg
  change -(∑ A : Fin 2, ∑ B : Fin 2, γ⁻¹ A B * _) < 0 at hneg
  linarith

/-! ### 3. Global Cauchy-hypersurface theorem for uniformly spacelike graphs in 4D Minkowski space -/

private lemma cauchy_three_dot {a0 a1 a2 b0 b1 b2 : ℝ} :
    |a0 * b0 + a1 * b1 + a2 * b2| ≤
      Real.sqrt (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) * Real.sqrt (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) := by
  have hlag : (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) -
      (a0 * b0 + a1 * b1 + a2 * b2) ^ 2 =
      (a0 * b1 - a1 * b0) ^ 2 + (a1 * b2 - a2 * b1) ^ 2 + (a2 * b0 - a0 * b2) ^ 2 := by ring
  have hle : (a0 * b0 + a1 * b1 + a2 * b2) ^ 2 ≤
      (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) := by
    nlinarith [sq_nonneg (a0 * b1 - a1 * b0), sq_nonneg (a1 * b2 - a2 * b1),
      sq_nonneg (a2 * b0 - a0 * b2)]
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hle

/-- **Uniformly Spacelike Graphs Are Global Cauchy Hypersurfaces of 4D Minkowski Spacetime**:
For every bijection `Φ : ℝ³ ≃ ℝ³` and every `C¹` function `f : ℝ³ → ℝ` satisfying the uniform
spacelikeness bound `|∇f(y)|_e ≤ θ < 1` (`arXiv:2204.09855v3`, Section 3.2, equation (3.2)),
`Σ_f = {(f(Φ x), Φ x) : x ∈ ℝ³}` is a global Cauchy hypersurface of full 4D Minkowski spacetime
`(ℝ^{1+3}, m)`: every future- and past-inextendible `C¹` causal curve in `(ℝ^{1+3}, m)` intersects
`Σ_f` at a unique parameter `s ∈ ℝ`. -/
theorem isCauchyHypersurface4_minkowskiGraph
    (Φ : Vec3 ≃ Vec3) (f : Vec3 → ℝ) (θ : ℝ)
    (_hθ_nonneg : 0 ≤ θ) (hθ_lt : θ < 1)
    (hf_cd : ContDiff ℝ 1 f)
    (hf_grad : ∀ y : Vec3, Real.sqrt (∑ i : Fin 3, (pderiv3 i f y) ^ 2) ≤ θ) :
    IsCauchyHypersurface4 minkowskiMetric4 Set.univ (fun _ => ![1, 0, 0, 0])
      (Set.range fun x : Vec3 => mkSpacetimePt4 (f (Φ x)) (Φ x)) := by
  refine ⟨Set.subset_univ _, fun γ hγ => ?_⟩
  let t : ℝ → ℝ := fun s => γ s 0
  have hγ_coord_cd : ∀ α : Fin 4, ContDiff ℝ 1 (fun s : ℝ => γ s α) := fun α =>
    ((EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp hγ.contDiff
  have ht_diff : Differentiable ℝ t := (hγ_coord_cd 0).differentiable (by decide)
  have ht_deriv_pos : ∀ s : ℝ, 0 < deriv t s := by
    intro s
    have hfut := hγ.future_directed s
    simp only [minkowskiMetric4, dotProduct, Matrix.mulVec, Matrix.diagonal, Matrix.of_apply,
      Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one] at hfut
    norm_num at hfut
    dsimp [t]
    linarith
  have ht_mono : StrictMono t := strictMono_of_deriv_pos ht_deriv_pos
  have hspatial_bound : ∀ s : ℝ,
      Real.sqrt ((deriv (fun r => γ r 1) s) ^ 2 +
                 (deriv (fun r => γ r 2) s) ^ 2 +
                 (deriv (fun r => γ r 3) s) ^ 2) ≤ deriv t s := by
    intro s
    have hcaus := hγ.causal s
    simp only [minkowskiMetric4, dotProduct, Matrix.mulVec, Matrix.diagonal, Matrix.of_apply,
      Fin.sum_univ_four] at hcaus
    norm_num at hcaus
    have hsq : (deriv (fun r => γ r 1) s) ^ 2 +
               (deriv (fun r => γ r 2) s) ^ 2 +
               (deriv (fun r => γ r 3) s) ^ 2 ≤ (deriv t s) ^ 2 := by
      dsimp [t]; nlinarith
    calc Real.sqrt ((deriv (fun r => γ r 1) s) ^ 2 +
                    (deriv (fun r => γ r 2) s) ^ 2 +
                    (deriv (fun r => γ r 3) s) ^ 2)
        ≤ Real.sqrt ((deriv t s) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = deriv t s := Real.sqrt_sq (le_of_lt (ht_deriv_pos s))
  have hcoord_lip : ∀ (α : Fin 4) (a b : ℝ), a ≤ b →
      |γ b α - γ a α| ≤ t b - t a := by
    intro α a b hab
    have hcdα := hγ_coord_cd α
    have hd_bound : ∀ s : ℝ, ‖deriv (fun r => γ r α) s‖ ≤ deriv t s := by
      intro s
      rw [Real.norm_eq_abs]
      have hsp := hspatial_bound s
      fin_cases α <;> dsimp only
      · change |deriv t s| ≤ deriv t s
        rw [abs_of_pos (ht_deriv_pos s)]
      · change |deriv (fun r => γ r 1) s| ≤ deriv t s
        refine le_trans ?_ hsp
        rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt; nlinarith
      · change |deriv (fun r => γ r 2) s| ≤ deriv t s
        refine le_trans ?_ hsp
        rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt; nlinarith
      · change |deriv (fun r => γ r 3) s| ≤ deriv t s
        refine le_trans ?_ hsp
        rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt; nlinarith
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp [t]
    · have h1 : γ b α - γ a α ≤ t b - t a := by
        let gplus : ℝ → ℝ := fun s => t s - γ s α
        have hg_diff : Differentiable ℝ gplus :=
          ht_diff.sub (hcdα.differentiable (by decide))
        obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope gplus hlt
          hg_diff.continuous.continuousOn hg_diff.differentiableOn
        have hdc : 0 ≤ deriv gplus c := by
          have heq : deriv gplus c = deriv t c - deriv (fun r => γ r α) c :=
            deriv_sub (ht_diff c) ((hcdα.differentiable (by decide)) c)
          have hb := hd_bound c
          rw [Real.norm_eq_abs] at hb
          linarith [abs_le.mp hb]
        have hpos_ba : 0 < b - a := sub_pos.mpr hlt
        have hdiv : 0 ≤ (gplus b - gplus a) / (b - a) := by linarith
        have hnum : 0 ≤ gplus b - gplus a := by
          have hmul := mul_nonneg hdiv (le_of_lt hpos_ba)
          rwa [div_mul_cancel₀ _ (ne_of_gt hpos_ba)] at hmul
        dsimp [gplus] at hnum
        linarith
      have h2 : -(t b - t a) ≤ γ b α - γ a α := by
        let gminus : ℝ → ℝ := fun s => t s + γ s α
        have hg_diff : Differentiable ℝ gminus :=
          ht_diff.add (hcdα.differentiable (by decide))
        obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope gminus hlt
          hg_diff.continuous.continuousOn hg_diff.differentiableOn
        have hdc : 0 ≤ deriv gminus c := by
          have heq : deriv gminus c = deriv t c + deriv (fun r => γ r α) c :=
            deriv_add (ht_diff c) ((hcdα.differentiable (by decide)) c)
          have hb := hd_bound c
          rw [Real.norm_eq_abs] at hb
          linarith [abs_le.mp hb]
        have hpos_ba : 0 < b - a := sub_pos.mpr hlt
        have hdiv : 0 ≤ (gminus b - gminus a) / (b - a) := by linarith
        have hnum : 0 ≤ gminus b - gminus a := by
          have hmul := mul_nonneg hdiv (le_of_lt hpos_ba)
          rwa [div_mul_cancel₀ _ (ne_of_gt hpos_ba)] at hmul
        dsimp [gminus] at hnum
        linarith
      exact abs_le.mpr ⟨h2, h1⟩
  have ht_top : Tendsto t atTop atTop := by
    refine tendsto_atTop_atTop_of_monotone ht_mono.monotone ?_
    by_contra hbdd
    have hbdd' : ∃ B : ℝ, ∀ s : ℝ, t s < B := by
      simp only [not_forall, not_exists, not_le] at hbdd
      exact hbdd
    obtain ⟨B, hB⟩ := hbdd'
    have hbddAbove : BddAbove (Set.range t) := ⟨B, by rintro _ ⟨s, rfl⟩; exact le_of_lt (hB s)⟩
    have ht_lim : Tendsto t atTop (nhds (sSup (Set.range t))) :=
      tendsto_atTop_ciSup ht_mono.monotone hbddAbove
    have hcoord_lim : ∀ α : Fin 4, ∃ Lα : ℝ, Tendsto (fun s => γ s α) atTop (nhds Lα) := by
      intro α
      have hcauchy : CauchySeq (fun s : ℝ => γ s α) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        have ht_c := Metric.cauchySeq_iff.mp ht_lim.cauchySeq ε hε
        obtain ⟨N, hN⟩ := ht_c
        refine ⟨N, fun a ha b hb => ?_⟩
        rcases le_total a b with hab | hba
        · rw [Real.dist_eq]
          calc |γ a α - γ b α| = |γ b α - γ a α| := abs_sub_comm _ _
            _ ≤ t b - t a := hcoord_lip α a b hab
            _ ≤ |t a - t b| := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ht_mono.monotone hab))]
            _ < ε := by simpa [Real.dist_eq] using hN a ha b hb
        · rw [Real.dist_eq]
          calc |γ a α - γ b α| ≤ t a - t b := hcoord_lip α b a hba
            _ ≤ |t a - t b| := le_abs_self _
            _ < ε := by simpa [Real.dist_eq] using hN a ha b hb
      exact cauchySeq_tendsto_of_complete hcauchy
    choose Lvec hLvec using hcoord_lim
    let q : SpacetimePt4 := ∑ α : Fin 4, (Lvec α) • basisE4 α
    have hγ_decomp : ∀ r : ℝ, γ r = ∑ α : Fin 4, (γ r α) • basisE4 α := by
      intro r
      ext α
      fin_cases α <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four]
    have hq_lim : Tendsto γ atTop (nhds q) := by
      have hsum : Tendsto (fun s : ℝ => ∑ α : Fin 4, (γ s α) • basisE4 α) atTop (nhds q) :=
        tendsto_finsetSum _ fun α _ => (hLvec α).smul_const (basisE4 α)
      simpa only [← hγ_decomp] using hsum
    exact hγ.future_inextendible ⟨q, Set.mem_univ q, hq_lim⟩
  have ht_bot : Tendsto t atBot atBot := by
    have hneg_mono : Monotone (fun s : ℝ => -t (-s)) := fun a b hab =>
      neg_le_neg (ht_mono.monotone (neg_le_neg hab))
    suffices h : Tendsto (fun s : ℝ => -t (-s)) atTop atTop by
      rw [Filter.tendsto_atBot_atBot]
      intro b
      rw [Filter.tendsto_atTop_atTop] at h
      obtain ⟨N, hN⟩ := h (-b)
      refine ⟨-N, fun s hs => ?_⟩
      have := hN (-s) (by linarith)
      simp only [neg_neg] at this
      linarith
    refine tendsto_atTop_atTop_of_monotone hneg_mono ?_
    by_contra hbdd
    have hbdd' : ∃ B : ℝ, ∀ s : ℝ, -t (-s) < B := by
      simp only [not_forall, not_exists, not_le] at hbdd
      exact hbdd
    obtain ⟨B, hB⟩ := hbdd'
    have hbddAbove : BddAbove (Set.range fun s : ℝ => -t (-s)) :=
      ⟨B, by rintro _ ⟨s, rfl⟩; exact le_of_lt (hB s)⟩
    have ht_lim : Tendsto (fun s : ℝ => -t (-s)) atTop
        (nhds (sSup (Set.range fun s : ℝ => -t (-s)))) :=
      tendsto_atTop_ciSup hneg_mono hbddAbove
    have hcoord_lim : ∀ α : Fin 4,
        ∃ Lα : ℝ, Tendsto (fun s : ℝ => γ (-s) α) atTop (nhds Lα) := by
      intro α
      have hcauchy : CauchySeq (fun s : ℝ => γ (-s) α) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ht_lim.cauchySeq ε hε
        refine ⟨N, fun a ha b hb => ?_⟩
        have hdist : |(-t (-a)) - (-t (-b))| < ε := by
          have hd0 : dist (-t (-a)) (-t (-b)) < ε := hN a ha b hb
          rwa [Real.dist_eq] at hd0
        rcases le_total a b with hab | hba
        · rw [Real.dist_eq]
          calc |γ (-a) α - γ (-b) α| ≤ t (-a) - t (-b) :=
                hcoord_lip α (-b) (-a) (neg_le_neg hab)
            _ = (-t (-b)) - (-t (-a)) := by ring
            _ ≤ |(-t (-a)) - (-t (-b))| := by
                rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hneg_mono hab))]
            _ < ε := hdist
        · rw [Real.dist_eq]
          calc |γ (-a) α - γ (-b) α| = |γ (-b) α - γ (-a) α| := abs_sub_comm _ _
            _ ≤ t (-b) - t (-a) := hcoord_lip α (-a) (-b) (neg_le_neg hba)
            _ = (-t (-a)) - (-t (-b)) := by ring
            _ ≤ |(-t (-a)) - (-t (-b))| := le_abs_self _
            _ < ε := hdist
      exact cauchySeq_tendsto_of_complete hcauchy
    choose Lvec hLvec using hcoord_lim
    let q : SpacetimePt4 := ∑ α : Fin 4, (Lvec α) • basisE4 α
    have hγ_decomp : ∀ r : ℝ, γ r = ∑ α : Fin 4, (γ r α) • basisE4 α := by
      intro r
      ext α
      fin_cases α <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four]
    have hq_lim : Tendsto γ atBot (nhds q) := by
      have htop : Tendsto (fun s : ℝ => γ (-s)) atTop (nhds q) := by
        have hsum : Tendsto (fun s : ℝ => ∑ α : Fin 4, (γ (-s) α) • basisE4 α) atTop (nhds q) :=
          tendsto_finsetSum _ fun α _ => (hLvec α).smul_const (basisE4 α)
        simpa only [← hγ_decomp] using hsum
      have hcomp_eq : ((fun s : ℝ => γ (-s)) ∘ Neg.neg) = γ := by
        ext s α; simp
      rw [← hcomp_eq]
      exact htop.comp tendsto_neg_atBot_atTop
    exact hγ.past_inextendible ⟨q, Set.mem_univ q, hq_lim⟩
  let xSp : ℝ → Vec3 := fun s => spatialPart4 (γ s)
  have hxSp_sum : xSp = fun s => ∑ i : Fin 3, (γ s ⟨i.val + 1, by omega⟩) • basisVec3 i := by
    ext s i
    fin_cases i <;> simp [xSp, spatialPart4, basisVec3, EuclideanSpace.single,
      Fin.sum_univ_three]
  have hxSp_cd : ContDiff ℝ 1 xSp := by
    rw [hxSp_sum]
    exact ContDiff.sum fun i _ => (hγ_coord_cd ⟨i.val + 1, by omega⟩).smul contDiff_const
  let ψ : ℝ → ℝ := fun s => t s - f (xSp s)
  have hψ_cd : ContDiff ℝ 1 ψ := (hγ_coord_cd 0).sub (hf_cd.comp hxSp_cd)
  have hψ_diff : Differentiable ℝ ψ := hψ_cd.differentiable (by decide)
  have hψ_deriv : ∀ s : ℝ, (1 - θ) * deriv t s ≤ deriv ψ s := by
    intro s
    have hxSp_has : HasDerivAt xSp
        (∑ i : Fin 3, (deriv (fun r => γ r ⟨i.val + 1, by omega⟩) s) • basisVec3 i) s := by
      rw [hxSp_sum]
      exact HasDerivAt.fun_sum fun i _ =>
        (((hγ_coord_cd ⟨i.val + 1, by omega⟩).differentiable (by decide) s).hasDerivAt).smul_const
          (basisVec3 i)
    have hf_deriv_eq : deriv (fun r => f (xSp r)) s =
        ∑ i : Fin 3, deriv (fun r => γ r ⟨i.val + 1, by omega⟩) s *
          pderiv3 i f (xSp s) := by
      have hd := (((hf_cd.differentiable (by decide)) (xSp s)).hasFDerivAt.comp_hasDerivAt s
        hxSp_has).deriv
      change deriv (fun r => f (xSp r)) s = _ at hd
      rw [hd]
      simp [pderiv3, map_sum, map_smul, smul_eq_mul]
    have hψ_deriv_eq : deriv ψ s =
        deriv t s - ∑ i : Fin 3, deriv (fun r => γ r ⟨i.val + 1, by omega⟩) s *
          pderiv3 i f (xSp s) := by
      have hfx_diff : DifferentiableAt ℝ (fun r => f (xSp r)) s :=
        ((hf_cd.comp hxSp_cd).differentiable (by decide)) s
      have hd_sub : deriv ψ s = deriv t s - deriv (fun r => f (xSp r)) s :=
        ((ht_diff s).hasDerivAt.sub hfx_diff.hasDerivAt).deriv
      rw [hd_sub, hf_deriv_eq]
    rw [hψ_deriv_eq]
    have hcs : |∑ i : Fin 3, deriv (fun r => γ r ⟨i.val + 1, by omega⟩) s *
        pderiv3 i f (xSp s)| ≤ θ * deriv t s := by
      rw [Fin.sum_univ_three]
      calc |deriv (fun r => γ r 1) s * pderiv3 0 f (xSp s) +
            deriv (fun r => γ r 2) s * pderiv3 1 f (xSp s) +
            deriv (fun r => γ r 3) s * pderiv3 2 f (xSp s)|
          ≤ Real.sqrt ((deriv (fun r => γ r 1) s) ^ 2 +
                       (deriv (fun r => γ r 2) s) ^ 2 +
                       (deriv (fun r => γ r 3) s) ^ 2) *
            Real.sqrt ((pderiv3 0 f (xSp s)) ^ 2 +
                       (pderiv3 1 f (xSp s)) ^ 2 +
                       (pderiv3 2 f (xSp s)) ^ 2) := cauchy_three_dot
        _ ≤ deriv t s * θ := by
            apply mul_le_mul (hspatial_bound s)
            · simpa [Fin.sum_univ_three] using hf_grad (xSp s)
            · positivity
            · exact le_of_lt (ht_deriv_pos s)
        _ = θ * deriv t s := mul_comm _ _
    linarith [(abs_le.mp hcs).2]
  have hψ_mono : StrictMono ψ := strictMono_of_deriv_pos fun s => by
    have := hψ_deriv s
    have : 0 < (1 - θ) * deriv t s := mul_pos (by linarith) (ht_deriv_pos s)
    linarith
  have hmem_iff : ∀ s : ℝ,
      γ s ∈ Set.range (fun x : Vec3 => mkSpacetimePt4 (f (Φ x)) (Φ x)) ↔ ψ s = 0 := by
    intro s
    constructor
    · rintro ⟨x, hx⟩
      have h0 : γ s 0 = f (Φ x) := by rw [← hx]; rfl
      have hsp : spatialPart4 (γ s) = Φ x := by
        rw [← hx]
        ext i; simp [spatialPart4, mkSpacetimePt4]
      dsimp [ψ, t, xSp]
      rw [h0, hsp, sub_self]
    · intro h0
      refine ⟨Φ.symm (xSp s), ?_⟩
      ext α
      fin_cases α
      · simp [mkSpacetimePt4]
        dsimp [ψ, t] at h0
        linarith
      · simp [mkSpacetimePt4, xSp, spatialPart4]
      · simp [mkSpacetimePt4, xSp, spatialPart4]
      · simp [mkSpacetimePt4, xSp, spatialPart4]
  have hpos_s : ∃ s_hi : ℝ, 0 ≤ s_hi ∧ 0 ≤ ψ s_hi := by
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp ht_top
      (t 0 + (|ψ 0| + 1) / (1 - θ))
    let s_hi : ℝ := max 0 N
    refine ⟨s_hi, le_max_left 0 N, ?_⟩
    have ht_hi : t 0 + (|ψ 0| + 1) / (1 - θ) ≤ t s_hi := hN s_hi (le_max_right 0 N)
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ s_hi from le_max_left 0 N) with h0eq | h0lt
    · exfalso
      rw [← h0eq] at ht_hi
      have : 0 < (|ψ 0| + 1) / (1 - θ) := div_pos (by positivity) (by linarith)
      linarith
    · let g_lo : ℝ → ℝ := fun s => ψ s - (1 - θ) * t s
      have hg_diff : Differentiable ℝ g_lo := hψ_diff.sub (ht_diff.const_mul (1 - θ))
      obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope g_lo h0lt
        hg_diff.continuous.continuousOn hg_diff.differentiableOn
      have hdc : 0 ≤ deriv g_lo c := by
        have heq : deriv g_lo c = deriv ψ c - (1 - θ) * deriv t c :=
          (((hψ_diff c).hasDerivAt.sub (((ht_diff c).hasDerivAt).const_mul (1 - θ)))).deriv
        linarith [hψ_deriv c]
      have hdiv : 0 ≤ (g_lo s_hi - g_lo 0) / (s_hi - 0) := by linarith
      have hpos_hi : 0 < s_hi - 0 := sub_pos.mpr h0lt
      have hnum : 0 ≤ g_lo s_hi - g_lo 0 := by
        have hmul := mul_nonneg hdiv (le_of_lt hpos_hi)
        rwa [div_mul_cancel₀ _ (ne_of_gt hpos_hi)] at hmul
      dsimp [g_lo] at hnum
      have h1 : (1 - θ) * (t s_hi - t 0) ≥ |ψ 0| + 1 := by
        have hpos1 : 0 < 1 - θ := by linarith
        have := (div_le_iff₀ hpos1).mp (by linarith : (|ψ 0| + 1) / (1 - θ) ≤ t s_hi - t 0)
        linarith
      linarith [neg_abs_le (ψ 0)]
  have hneg_s : ∃ s_lo : ℝ, s_lo ≤ 0 ∧ ψ s_lo ≤ 0 := by
    obtain ⟨N, hN⟩ := Filter.tendsto_atBot_atBot.mp ht_bot
      (t 0 - (|ψ 0| + 1) / (1 - θ))
    let s_lo : ℝ := min 0 N
    refine ⟨s_lo, min_le_left 0 N, ?_⟩
    have ht_lo : t s_lo ≤ t 0 - (|ψ 0| + 1) / (1 - θ) := hN s_lo (min_le_right 0 N)
    rcases eq_or_lt_of_le (show s_lo ≤ (0 : ℝ) from min_le_left 0 N) with h0eq | h0lt
    · exfalso
      rw [h0eq] at ht_lo
      have : 0 < (|ψ 0| + 1) / (1 - θ) := div_pos (by positivity) (by linarith)
      linarith
    · let g_lo : ℝ → ℝ := fun s => ψ s - (1 - θ) * t s
      have hg_diff : Differentiable ℝ g_lo := hψ_diff.sub (ht_diff.const_mul (1 - θ))
      obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope g_lo h0lt
        hg_diff.continuous.continuousOn hg_diff.differentiableOn
      have hdc : 0 ≤ deriv g_lo c := by
        have heq : deriv g_lo c = deriv ψ c - (1 - θ) * deriv t c :=
          (((hψ_diff c).hasDerivAt.sub (((ht_diff c).hasDerivAt).const_mul (1 - θ)))).deriv
        linarith [hψ_deriv c]
      have hdiv : 0 ≤ (g_lo 0 - g_lo s_lo) / (0 - s_lo) := by linarith
      have hpos_lo : 0 < 0 - s_lo := sub_pos.mpr h0lt
      have hnum : 0 ≤ g_lo 0 - g_lo s_lo := by
        have hmul := mul_nonneg hdiv (le_of_lt hpos_lo)
        rwa [div_mul_cancel₀ _ (ne_of_gt hpos_lo)] at hmul
      dsimp [g_lo] at hnum
      have h1 : (1 - θ) * (t 0 - t s_lo) ≥ |ψ 0| + 1 := by
        have hpos1 : 0 < 1 - θ := by linarith
        have := (div_le_iff₀ hpos1).mp (by linarith : (|ψ 0| + 1) / (1 - θ) ≤ t 0 - t s_lo)
        linarith
      linarith [le_abs_self (ψ 0)]
  obtain ⟨s_hi, hs_hi0, hψ_hi⟩ := hpos_s
  obtain ⟨s_lo, hs_lo0, hψ_lo⟩ := hneg_s
  have hlo_le_hi : s_lo ≤ s_hi := le_trans hs_lo0 hs_hi0
  have hzero_mem : (0 : ℝ) ∈ Icc (ψ s_lo) (ψ s_hi) := ⟨hψ_lo, hψ_hi⟩
  obtain ⟨s_star, -, hs_star⟩ :=
    intermediate_value_Icc hlo_le_hi hψ_diff.continuous.continuousOn hzero_mem
  refine ⟨s_star, (hmem_iff s_star).mpr hs_star, fun s' hs' => ?_⟩
  exact hψ_mono.injective (((hmem_iff s').mp hs').trans hs_star.symm)

/-! ### 4. Geodesic completeness and global hyperbolicity of `(ℝ^{1+3}, m)` over `Σ_f` -/

lemma minkowskiMetric4_inv (p : SpacetimePt4) :
    (minkowskiMetric4 p)⁻¹ = minkowskiMetric4 p := by
  apply Matrix.inv_eq_left_inv
  ext α β
  fin_cases α <;> fin_cases β <;>
    simp [minkowskiMetric4, Matrix.mul_apply, Matrix.diagonal]

/-- Full 4D Minkowski spacetime `(ℝ^{1+3}, m)` is geodesically complete (`IsGeodesicallyComplete4`),
so no proper open subset can be maximal and `(ℝ^{1+3}, m)` admits no proper open extension. -/
theorem isGeodesicallyComplete4_minkowskiMetric4 :
    IsGeodesicallyComplete4 minkowskiMetric4 Set.univ := by
  intro p _ v
  let γ : ℝ → SpacetimePt4 := fun s => p + ∑ α : Fin 4, (s * v α) • basisE4 α
  have hcoord : ∀ (α : Fin 4) (s : ℝ), γ s α = p α + s * v α := by
    intro α s
    fin_cases α <;> simp [γ, basisE4, EuclideanSpace.single, Fin.sum_univ_four]
  have hcoord_fun : ∀ α : Fin 4, (fun s : ℝ => γ s α) = fun s : ℝ => p α + s * v α := by
    intro α; ext s; exact hcoord α s
  have hderiv1 : ∀ α : Fin 4, deriv (fun s : ℝ => γ s α) = fun _ : ℝ => v α := by
    intro α
    rw [hcoord_fun α]
    ext s
    have hd : HasDerivAt (fun r : ℝ => p α + r * v α) (0 + 1 * v α) s :=
      (hasDerivAt_const s (p α)).add ((hasDerivAt_id s).mul_const (v α))
    rw [hd.deriv]
    ring
  refine ⟨γ, fun _ => Set.mem_univ _, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.add
      (ContDiff.sum fun α _ => (contDiff_id.mul contDiff_const).smul contDiff_const)
  · ext α
    rw [hcoord α 0]
    ring
  · intro α
    rw [hderiv1 α]
  · intro s ρ
    rw [hderiv1 ρ]
    simp [christoffel4_minkowskiMetric4]

private def spatialPart4CLM : SpacetimePt4 →L[ℝ] Vec3 :=
  ∑ i : Fin 3,
    (EuclideanSpace.proj (⟨i.val + 1, by omega⟩ : Fin 4) : SpacetimePt4 →L[ℝ] ℝ).smulRight
      (basisVec3 i)

private lemma spatialPart4CLM_eq (p : SpacetimePt4) :
    spatialPart4CLM p = spatialPart4 p := by
  ext i
  fin_cases i <;>
    simp [spatialPart4CLM, spatialPart4, basisVec3, EuclideanSpace.single, Fin.sum_univ_three]

private lemma pderivE4_graphTime_zero {f : Vec3 → ℝ} (hf : ContDiff ℝ 1 f) (p : SpacetimePt4) :
    pderivE4 0 (fun q => q 0 - f (spatialPart4 q)) p = 1 := by
  have heq : (fun q : SpacetimePt4 => q 0 - f (spatialPart4 q)) =
      fun q : SpacetimePt4 => (EuclideanSpace.proj 0 : SpacetimePt4 →L[ℝ] ℝ) q -
        f (spatialPart4CLM q) := by
    ext q; simp [spatialPart4CLM_eq]
  rw [pderivE4, heq]
  have hf_diff : DifferentiableAt ℝ f (spatialPart4CLM p) := (hf.differentiable (by decide)) _
  have hd : HasFDerivAt
      (fun q : SpacetimePt4 => (EuclideanSpace.proj 0 : SpacetimePt4 →L[ℝ] ℝ) q -
        f (spatialPart4CLM q))
      ((EuclideanSpace.proj 0 : SpacetimePt4 →L[ℝ] ℝ) -
        (fderiv ℝ f (spatialPart4CLM p)).comp spatialPart4CLM) p :=
    (EuclideanSpace.proj 0 : SpacetimePt4 →L[ℝ] ℝ).hasFDerivAt.sub
      (hf_diff.hasFDerivAt.comp p spatialPart4CLM.hasFDerivAt)
  rw [hd.fderiv]
  have hb0 : spatialPart4CLM (basisE4 0) = 0 := by
    ext i
    fin_cases i <;>
      simp [spatialPart4CLM, basisE4, basisVec3, EuclideanSpace.single, Fin.sum_univ_three]
  simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, hb0, map_zero, sub_zero]
  simp [basisE4, EuclideanSpace.single]

private lemma pderivE4_graphTime_spatial {f : Vec3 → ℝ} (hf : ContDiff ℝ 1 f)
    (p : SpacetimePt4) (i : Fin 3) :
    pderivE4 ⟨i.val + 1, by omega⟩ (fun q => q 0 - f (spatialPart4 q)) p =
      -pderiv3 i f (spatialPart4 p) := by
  have heq : (fun q : SpacetimePt4 => q 0 - f (spatialPart4 q)) =
      fun q : SpacetimePt4 => (EuclideanSpace.proj 0 : SpacetimePt4 →L[ℝ] ℝ) q -
        f (spatialPart4CLM q) := by
    ext q; simp [spatialPart4CLM_eq]
  rw [pderivE4, heq]
  have hf_diff : DifferentiableAt ℝ f (spatialPart4CLM p) := (hf.differentiable (by decide)) _
  have hd : HasFDerivAt
      (fun q : SpacetimePt4 => (EuclideanSpace.proj 0 : SpacetimePt4 →L[ℝ] ℝ) q -
        f (spatialPart4CLM q))
      ((EuclideanSpace.proj 0 : SpacetimePt4 →L[ℝ] ℝ) -
        (fderiv ℝ f (spatialPart4CLM p)).comp spatialPart4CLM) p :=
    (EuclideanSpace.proj 0 : SpacetimePt4 →L[ℝ] ℝ).hasFDerivAt.sub
      (hf_diff.hasFDerivAt.comp p spatialPart4CLM.hasFDerivAt)
  rw [hd.fderiv]
  have hbi : spatialPart4CLM (basisE4 ⟨i.val + 1, by omega⟩) = basisVec3 i := by
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [spatialPart4CLM, basisE4, basisVec3, EuclideanSpace.single, Fin.sum_univ_three]
  have hproj0 :
      (EuclideanSpace.proj 0 : SpacetimePt4 →L[ℝ] ℝ) (basisE4 ⟨i.val + 1, by omega⟩) = 0 := by
    fin_cases i <;> simp [basisE4, EuclideanSpace.single]
  simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, hbi, hproj0,
    spatialPart4CLM_eq, zero_sub]
  rfl

/-- **Full 4D Minkowski Spacetime Is a Globally Hyperbolic Vacuum Development of `Σ_f`**:
Whenever `(g₀, k₀)` embeds isometrically into `(ℝ^{1+3}, m)` as a uniformly spacelike `C³` graph
`Σ_f = {(f(Φ x), Φ x)}` (`0 ≤ θ < 1`, `|∇f(y)|_e ≤ θ`), full geodesically complete 4D Minkowski
spacetime `(ℝ^{1+3}, m)` with Cauchy time function `τ(p) = p⁰ - f(p_sp)` is a global
coordinate-invariant `IsGloballyHyperbolicVacuumDevelopment4` of `(g₀, k₀)`. -/
theorem isGloballyHyperbolicVacuumDevelopment4_minkowskiGraph
    (g0 k0 : Sym2Field3)
    (Φ : Vec3 ≃ Vec3) (f : Vec3 → ℝ) (θ : ℝ) (nM : Vec3 → Fin 4 → ℝ)
    (hθ_nonneg : 0 ≤ θ) (hθ_lt : θ < 1)
    (hf_cd : ContDiff ℝ 3 f)
    (hf_grad : ∀ y : Vec3, Real.sqrt (∑ i : Fin 3, (pderiv3 i f y) ^ 2) ≤ θ)
    (hind : InducesCauchyData4 minkowskiMetric4 Set.univ
      (fun _ => ![1, 0, 0, 0])
      (fun x => mkSpacetimePt4 (f (Φ x)) (Φ x))
      nM g0 k0) :
    IsGloballyHyperbolicVacuumDevelopment4 g0 k0 Set.univ minkowskiMetric4
      (fun p => p 0 - f (spatialPart4 p))
      (fun x => mkSpacetimePt4 (f (Φ x)) (Φ x))
      nM := by
  let τ : SpacetimePt4 → ℝ := fun p => p 0 - f (spatialPart4 p)
  let ι : Vec3 → SpacetimePt4 := fun x => mkSpacetimePt4 (f (Φ x)) (Φ x)
  have hf_cd1 : ContDiff ℝ 1 f := hf_cd.of_le (by decide)
  have hτ_cd : ContDiff ℝ 3 τ := by
    have heq : τ = fun q : SpacetimePt4 =>
        (EuclideanSpace.proj 0 : SpacetimePt4 →L[ℝ] ℝ) q - f (spatialPart4CLM q) := by
      ext q; simp [τ, spatialPart4CLM_eq]
    rw [heq]
    exact ((EuclideanSpace.proj 0 : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).sub
      (hf_cd.comp (spatialPart4CLM.contDiff.of_le le_top))
  have hdτ0 : ∀ p : SpacetimePt4, pderivE4 0 τ p = 1 := pderivE4_graphTime_zero hf_cd1
  have hdτi : ∀ (p : SpacetimePt4) (i : Fin 3),
      pderivE4 ⟨i.val + 1, by omega⟩ τ p = -pderiv3 i f (spatialPart4 p) :=
    pderivE4_graphTime_spatial hf_cd1
  have hgrad_sq : ∀ y : Vec3, ∑ i : Fin 3, (pderiv3 i f y) ^ 2 ≤ θ ^ 2 := by
    intro y
    have hnn : 0 ≤ ∑ i : Fin 3, (pderiv3 i f y) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hle := hf_grad y
    calc ∑ i : Fin 3, (pderiv3 i f y) ^ 2
        = (Real.sqrt (∑ i : Fin 3, (pderiv3 i f y) ^ 2)) ^ 2 := (Real.sq_sqrt hnn).symm
      _ ≤ θ ^ 2 := by nlinarith [Real.sqrt_nonneg (∑ i : Fin 3, (pderiv3 i f y) ^ 2)]
  let T_τ : SpacetimePt4 → Fin 4 → ℝ :=
    fun p μ => -∑ ν : Fin 4, (minkowskiMetric4 p)⁻¹ μ ν * pderivE4 ν τ p
  have hT_τ_0 : ∀ p : SpacetimePt4, T_τ p 0 = 1 := by
    intro p
    dsimp [T_τ]
    rw [minkowskiMetric4_inv, Fin.sum_univ_four, hdτ0 p]
    simp [minkowskiMetric4, Matrix.diagonal]
  have hT_τ_sp : ∀ (p : SpacetimePt4) (i : Fin 3),
      T_τ p ⟨i.val + 1, by omega⟩ = pderiv3 i f (spatialPart4 p) := by
    intro p i
    dsimp [T_τ]
    rw [minkowskiMetric4_inv, Fin.sum_univ_four]
    fin_cases i
    · have h := hdτi p 0
      change pderivE4 1 τ p = _ at h
      rw [h]
      simp [minkowskiMetric4, Matrix.diagonal]
    · have h := hdτi p 1
      change pderivE4 2 τ p = _ at h
      rw [h]
      simp [minkowskiMetric4, Matrix.diagonal]
    · have h := hdτi p 2
      change pderivE4 3 τ p = _ at h
      rw [h]
      simp [minkowskiMetric4, Matrix.diagonal]
  have hzero_set : {p ∈ (Set.univ : Set SpacetimePt4) | τ p = 0} = Set.range ι := by
    ext p
    simp only [Set.mem_univ, true_and, Set.mem_range]
    change τ p = 0 ↔ _
    constructor
    · intro hp0
      refine ⟨Φ.symm (spatialPart4 p), ?_⟩
      ext α
      fin_cases α
      · change (ι (Φ.symm (spatialPart4 p))) 0 = p 0
        have h0 : (ι (Φ.symm (spatialPart4 p))) 0 = f (spatialPart4 p) := by
          simp [ι, mkSpacetimePt4]
        rw [h0]
        dsimp [τ] at hp0
        linarith
      · simp [ι, mkSpacetimePt4, spatialPart4]
      · simp [ι, mkSpacetimePt4, spatialPart4]
      · simp [ι, mkSpacetimePt4, spatialPart4]
    · rintro ⟨x, rfl⟩
      have hsp : spatialPart4 (ι x) = Φ x := by
        ext i; fin_cases i <;> simp [ι, spatialPart4, mkSpacetimePt4]
      dsimp [τ]
      rw [hsp]
      simp [ι, mkSpacetimePt4]
  refine
    { isOpen_U := isOpen_univ
      isPreconnected_U := isPreconnected_univ
      contDiff_g4 := fun _ _ => contDiffOn_const
      vacuum := satisfiesEinsteinVacuum4_minkowskiMetric4
      contDiff_τ := hτ_cd.contDiffOn
      timelike_dτ := ?_
      zero_set_τ := hzero_set
      inj_ι := fun x₁ x₂ h => by
        have h1 := congrArg spatialPart4 h
        have hsp_eq : ∀ x : Vec3, spatialPart4 (mkSpacetimePt4 (f (Φ x)) (Φ x)) = Φ x := fun x => by
          ext i; fin_cases i <;> simp [spatialPart4, mkSpacetimePt4]
        rw [hsp_eq, hsp_eq] at h1
        exact Φ.injective h1
      cauchy_slice := ?_
      compact_causal_between_slice := ?_
      induces_initial_data := ?_ }
  · intro p _
    rw [minkowskiMetric4_inv]
    simp only [minkowskiMetric4, Matrix.diagonal, Fin.sum_univ_four]
    norm_num
    have h0 := hdτ0 p
    have h1 := hdτi p 0
    have h2 := hdτi p 1
    have h3 := hdτi p 2
    change pderivE4 1 τ p = _ at h1
    change pderivE4 2 τ p = _ at h2
    change pderivE4 3 τ p = _ at h3
    rw [h0, h1, h2, h3]
    have hgs := hgrad_sq (spatialPart4 p)
    rw [Fin.sum_univ_three] at hgs
    nlinarith
  · have hbase := isCauchyHypersurface4_minkowskiGraph Φ f θ hθ_nonneg hθ_lt hf_cd1 hf_grad
    refine ⟨Set.subset_univ _, fun γ hγ => hbase.2 γ ?_⟩
    refine
      { mapsTo := hγ.mapsTo
        contDiff := hγ.contDiff
        future_directed := ?_
        causal := hγ.causal
        future_inextendible := hγ.future_inextendible
        past_inextendible := hγ.past_inextendible }
    intro s
    have hfut : dotProduct (fun α => deriv (fun r => γ r α) s)
        ((minkowskiMetric4 (γ s)).mulVec (T_τ (γ s))) < 0 := hγ.future_directed s
    have hcaus := hγ.causal s
    simp only [minkowskiMetric4, dotProduct, Matrix.mulVec, Matrix.diagonal,
      Fin.sum_univ_four] at hfut hcaus ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num at hfut hcaus ⊢
    have ht0 := hT_τ_0 (γ s)
    have ht1 := hT_τ_sp (γ s) 0
    have ht2 := hT_τ_sp (γ s) 1
    have ht3 := hT_τ_sp (γ s) 2
    change T_τ (γ s) 1 = _ at ht1
    change T_τ (γ s) 2 = _ at ht2
    change T_τ (γ s) 3 = _ at ht3
    rw [ht0, ht1, ht2, ht3] at hfut
    by_contra hnot
    have hw0_le : deriv (fun r => γ r 0) s ≤ 0 := by linarith
    have hsp_le : Real.sqrt ((deriv (fun r => γ r 1) s) ^ 2 +
                             (deriv (fun r => γ r 2) s) ^ 2 +
                             (deriv (fun r => γ r 3) s) ^ 2) ≤
        -deriv (fun r => γ r 0) s := by
      calc Real.sqrt ((deriv (fun r => γ r 1) s) ^ 2 +
                      (deriv (fun r => γ r 2) s) ^ 2 +
                      (deriv (fun r => γ r 3) s) ^ 2)
          ≤ Real.sqrt ((-deriv (fun r => γ r 0) s) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = -deriv (fun r => γ r 0) s := Real.sqrt_sq (by linarith)
    have hcs : |deriv (fun r => γ r 1) s * pderiv3 0 f (spatialPart4 (γ s)) +
                deriv (fun r => γ r 2) s * pderiv3 1 f (spatialPart4 (γ s)) +
                deriv (fun r => γ r 3) s * pderiv3 2 f (spatialPart4 (γ s))| ≤
        (-deriv (fun r => γ r 0) s) * θ := by
      calc |deriv (fun r => γ r 1) s * pderiv3 0 f (spatialPart4 (γ s)) +
            deriv (fun r => γ r 2) s * pderiv3 1 f (spatialPart4 (γ s)) +
            deriv (fun r => γ r 3) s * pderiv3 2 f (spatialPart4 (γ s))|
          ≤ Real.sqrt ((deriv (fun r => γ r 1) s) ^ 2 +
                       (deriv (fun r => γ r 2) s) ^ 2 +
                       (deriv (fun r => γ r 3) s) ^ 2) *
            Real.sqrt ((pderiv3 0 f (spatialPart4 (γ s))) ^ 2 +
                       (pderiv3 1 f (spatialPart4 (γ s))) ^ 2 +
                       (pderiv3 2 f (spatialPart4 (γ s))) ^ 2) := cauchy_three_dot
        _ ≤ (-deriv (fun r => γ r 0) s) * θ := by
            apply mul_le_mul hsp_le
            · simpa [Fin.sum_univ_three] using hf_grad (spatialPart4 (γ s))
            · positivity
            · linarith
    have htheta_le : (-deriv (fun r => γ r 0) s) * θ ≤ -deriv (fun r => γ r 0) s := by
      nlinarith
    linarith [(abs_le.mp hcs).1, (abs_le.mp hcs).2]
  · intro p_star _
    let B : ℝ := |τ p_star| / (1 - θ)
    have hB_nonneg : 0 ≤ B := div_nonneg (abs_nonneg _) (by linarith)
    refine ⟨Metric.closedBall p_star (2 * B), isCompact_closedBall p_star (2 * B),
      Set.subset_univ _, ?_⟩
    intro γ a b hab hγ_cd _ h_end h_dτ h_caus s hs
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · have hs_eq : s = a := le_antisymm hs.2 hs.1
      subst hs_eq
      rcases h_end with ⟨_, hps⟩ | ⟨hps, _⟩ <;>
        rw [hps] <;>
        exact Metric.mem_closedBall_self (by positivity)
    · have hγ_coord_cd : ∀ α : Fin 4, ContDiffOn ℝ 1 (fun r => γ r α) (Icc a b) := fun α =>
        ((EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp_contDiffOn
          hγ_cd
      have hτγ_cd : ContDiffOn ℝ 1 (fun r => τ (γ r)) (Icc a b) :=
        (hτ_cd.of_le (by decide)).comp_contDiffOn hγ_cd
      have h_int_bounds : ∀ c ∈ Ioo a b,
          0 ≤ deriv (fun r => γ r 0) c ∧
          (∀ α : Fin 4, |deriv (fun r => γ r α) c| ≤ deriv (fun r => γ r 0) c) ∧
          (1 - θ) * deriv (fun r => γ r 0) c ≤ deriv (fun r => τ (γ r)) c := by
        intro c hc
        have hmem_c : Icc a b ∈ nhds c := Icc_mem_nhds hc.1 hc.2
        have hdw : ∀ α : Fin 4,
            derivWithin (fun r => γ r α) (Icc a b) c = deriv (fun r => γ r α) c :=
          fun α => derivWithin_of_mem_nhds hmem_c
        have hc_icc : c ∈ Icc a b := ⟨le_of_lt hc.1, le_of_lt hc.2⟩
        have hdτ_c : 0 ≤ ∑ α : Fin 4,
            pderivE4 α τ (γ c) * derivWithin (fun r => γ r α) (Icc a b) c :=
          h_dτ c hc_icc
        have hcaus_c := h_caus c hc_icc
        simp only [hdw] at hdτ_c hcaus_c
        rw [Fin.sum_univ_four] at hdτ_c
        have hd0 := hdτ0 (γ c)
        have hd1 := hdτi (γ c) 0
        have hd2 := hdτi (γ c) 1
        have hd3 := hdτi (γ c) 2
        change pderivE4 1 τ (γ c) = _ at hd1
        change pderivE4 2 τ (γ c) = _ at hd2
        change pderivE4 3 τ (γ c) = _ at hd3
        rw [hd0, hd1, hd2, hd3] at hdτ_c
        simp only [minkowskiMetric4, dotProduct, Matrix.mulVec, Matrix.diagonal,
          Fin.sum_univ_four] at hcaus_c
        norm_num at hcaus_c
        have hsp_sq : (deriv (fun r => γ r 1) c) ^ 2 +
                      (deriv (fun r => γ r 2) c) ^ 2 +
                      (deriv (fun r => γ r 3) c) ^ 2 ≤
            (deriv (fun r => γ r 0) c) ^ 2 := by nlinarith
        have hcs_abs :
            |pderiv3 0 f (spatialPart4 (γ c)) * deriv (fun r => γ r 1) c +
             pderiv3 1 f (spatialPart4 (γ c)) * deriv (fun r => γ r 2) c +
             pderiv3 2 f (spatialPart4 (γ c)) * deriv (fun r => γ r 3) c| ≤
            θ * |deriv (fun r => γ r 0) c| := by
          calc |pderiv3 0 f (spatialPart4 (γ c)) * deriv (fun r => γ r 1) c +
                pderiv3 1 f (spatialPart4 (γ c)) * deriv (fun r => γ r 2) c +
                pderiv3 2 f (spatialPart4 (γ c)) * deriv (fun r => γ r 3) c|
              ≤ Real.sqrt ((pderiv3 0 f (spatialPart4 (γ c))) ^ 2 +
                           (pderiv3 1 f (spatialPart4 (γ c))) ^ 2 +
                           (pderiv3 2 f (spatialPart4 (γ c))) ^ 2) *
                Real.sqrt ((deriv (fun r => γ r 1) c) ^ 2 +
                           (deriv (fun r => γ r 2) c) ^ 2 +
                           (deriv (fun r => γ r 3) c) ^ 2) := cauchy_three_dot
            _ ≤ θ * |deriv (fun r => γ r 0) c| := by
                apply mul_le_mul
                · simpa [Fin.sum_univ_three] using hf_grad (spatialPart4 (γ c))
                · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsp_sq
                · positivity
                · linarith
        have hw0_nonneg : 0 ≤ deriv (fun r => γ r 0) c := by
          by_contra hlt0
          have hneg : deriv (fun r => γ r 0) c < 0 := lt_of_not_ge hlt0
          rw [abs_of_neg hneg] at hcs_abs
          have h1 := (abs_le.mp hcs_abs).1
          nlinarith
        rw [abs_of_nonneg hw0_nonneg] at hcs_abs
        have hγ_has : HasDerivAt γ (∑ α : Fin 4, (deriv (fun r => γ r α) c) • basisE4 α) c := by
          have hγ_sum : (fun r => ∑ α : Fin 4, (γ r α) • basisE4 α) = γ := by
            ext r α; fin_cases α <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four]
          have hsum_has :
              HasDerivAt (fun r => ∑ α : Fin 4, (γ r α) • basisE4 α)
                (∑ α : Fin 4, (deriv (fun r => γ r α) c) • basisE4 α) c :=
            HasDerivAt.fun_sum (u := Finset.univ) fun α _ =>
              (((hγ_coord_cd α).differentiableOn (by decide)).differentiableAt
                hmem_c).hasDerivAt.smul_const (basisE4 α)
          rwa [hγ_sum] at hsum_has
        have hτ_diff_c : DifferentiableAt ℝ τ (γ c) :=
          (hτ_cd.differentiable (by decide)) (γ c)
        have hτγ_deriv : deriv (fun r => τ (γ r)) c =
            deriv (fun r => γ r 0) c -
              (pderiv3 0 f (spatialPart4 (γ c)) * deriv (fun r => γ r 1) c +
               pderiv3 1 f (spatialPart4 (γ c)) * deriv (fun r => γ r 2) c +
               pderiv3 2 f (spatialPart4 (γ c)) * deriv (fun r => γ r 3) c) := by
          have hd := (hτ_diff_c.hasFDerivAt.comp_hasDerivAt c hγ_has).deriv
          change deriv (fun r => τ (γ r)) c = _ at hd
          rw [hd]
          simp only [Fin.sum_univ_four, map_add, map_smul, smul_eq_mul]
          rw [show (fderiv ℝ τ (γ c)) (basisE4 0) = pderivE4 0 τ (γ c) from rfl,
              show (fderiv ℝ τ (γ c)) (basisE4 1) = pderivE4 1 τ (γ c) from rfl,
              show (fderiv ℝ τ (γ c)) (basisE4 2) = pderivE4 2 τ (γ c) from rfl,
              show (fderiv ℝ τ (γ c)) (basisE4 3) = pderivE4 3 τ (γ c) from rfl,
              hd0, hd1, hd2, hd3]
          ring
        refine ⟨hw0_nonneg, fun α => ?_, ?_⟩
        · fin_cases α
          · exact le_of_eq (abs_of_nonneg hw0_nonneg)
          · change |deriv (fun r => γ r 1) c| ≤ deriv (fun r => γ r 0) c
            rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hw0_nonneg]
            exact Real.sqrt_le_sqrt (by nlinarith)
          · change |deriv (fun r => γ r 2) c| ≤ deriv (fun r => γ r 0) c
            rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hw0_nonneg]
            exact Real.sqrt_le_sqrt (by nlinarith)
          · change |deriv (fun r => γ r 3) c| ≤ deriv (fun r => γ r 0) c
            rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hw0_nonneg]
            exact Real.sqrt_le_sqrt (by nlinarith)
        · rw [hτγ_deriv]
          linarith [(abs_le.mp hcs_abs).2]
      have hcoord_lip_sub : ∀ (α : Fin 4) (u v : ℝ),
          a ≤ u → u ≤ v → v ≤ b → |γ v α - γ u α| ≤ γ v 0 - γ u 0 := by
        intro α u v hau huv hvb
        rcases eq_or_lt_of_le huv with rfl | huv_lt
        · simp
        · have hsub_icc : Icc u v ⊆ Icc a b := fun r hr => ⟨le_trans hau hr.1, le_trans hr.2 hvb⟩
          have hsub_ioo : Ioo u v ⊆ Ioo a b := fun r hr =>
            ⟨lt_of_le_of_lt hau hr.1, lt_of_lt_of_le hr.2 hvb⟩
          have h0_cont : ContinuousOn (fun r => γ r 0) (Icc u v) :=
            ((hγ_coord_cd 0).continuousOn).mono hsub_icc
          have hα_cont : ContinuousOn (fun r => γ r α) (Icc u v) :=
            ((hγ_coord_cd α).continuousOn).mono hsub_icc
          have h0_diff : DifferentiableOn ℝ (fun r => γ r 0) (Ioo u v) :=
            ((hγ_coord_cd 0).differentiableOn (by decide)).mono
              (Ioo_subset_Icc_self.trans hsub_icc)
          have hα_diff : DifferentiableOn ℝ (fun r => γ r α) (Ioo u v) :=
            ((hγ_coord_cd α).differentiableOn (by decide)).mono
              (Ioo_subset_Icc_self.trans hsub_icc)
          have h1 : γ v α - γ u α ≤ γ v 0 - γ u 0 := by
            let gp : ℝ → ℝ := fun r => γ r 0 - γ r α
            obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope gp huv_lt
              (h0_cont.sub hα_cont) (h0_diff.sub hα_diff)
            have hc_ab : c ∈ Ioo a b := hsub_ioo hc
            have hmem_c : Icc a b ∈ nhds c := Icc_mem_nhds hc_ab.1 hc_ab.2
            have hd_gp : deriv gp c = deriv (fun r => γ r 0) c - deriv (fun r => γ r α) c :=
              deriv_sub
                (((hγ_coord_cd 0).differentiableOn (by decide)).differentiableAt hmem_c)
                (((hγ_coord_cd α).differentiableOn (by decide)).differentiableAt hmem_c)
            have hdc : 0 ≤ deriv gp c := by
              rw [hd_gp]; linarith [(abs_le.mp ((h_int_bounds c hc_ab).2.1 α)).2]
            have hpos_vu : 0 < v - u := sub_pos.mpr huv_lt
            have hmul := mul_nonneg (by linarith : 0 ≤ (gp v - gp u) / (v - u)) (le_of_lt hpos_vu)
            rw [div_mul_cancel₀ _ (ne_of_gt hpos_vu)] at hmul
            dsimp [gp] at hmul; linarith
          have h2 : -(γ v 0 - γ u 0) ≤ γ v α - γ u α := by
            let gm : ℝ → ℝ := fun r => γ r 0 + γ r α
            obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope gm huv_lt
              (h0_cont.add hα_cont) (h0_diff.add hα_diff)
            have hc_ab : c ∈ Ioo a b := hsub_ioo hc
            have hmem_c : Icc a b ∈ nhds c := Icc_mem_nhds hc_ab.1 hc_ab.2
            have hd_gm : deriv gm c = deriv (fun r => γ r 0) c + deriv (fun r => γ r α) c :=
              deriv_add
                (((hγ_coord_cd 0).differentiableOn (by decide)).differentiableAt hmem_c)
                (((hγ_coord_cd α).differentiableOn (by decide)).differentiableAt hmem_c)
            have hdc : 0 ≤ deriv gm c := by
              rw [hd_gm]; linarith [(abs_le.mp ((h_int_bounds c hc_ab).2.1 α)).1]
            have hpos_vu : 0 < v - u := sub_pos.mpr huv_lt
            have hmul := mul_nonneg (by linarith : 0 ≤ (gm v - gm u) / (v - u)) (le_of_lt hpos_vu)
            rw [div_mul_cancel₀ _ (ne_of_gt hpos_vu)] at hmul
            dsimp [gm] at hmul; linarith
          exact abs_le.mpr ⟨h2, h1⟩
      have h_time_span : γ b 0 - γ a 0 ≤ B := by
        let gτ : ℝ → ℝ := fun r => τ (γ r) - (1 - θ) * γ r 0
        have hgτ_cont : ContinuousOn gτ (Icc a b) :=
          hτγ_cd.continuousOn.sub (continuousOn_const.mul (hγ_coord_cd 0).continuousOn)
        have hgτ_diff : DifferentiableOn ℝ gτ (Ioo a b) :=
          ((hτγ_cd.differentiableOn (by decide)).sub
            (((hγ_coord_cd 0).differentiableOn (by decide)).const_mul (1 - θ))).mono
              Ioo_subset_Icc_self
        obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope gτ hab_lt hgτ_cont hgτ_diff
        have hmem_c : Icc a b ∈ nhds c := Icc_mem_nhds hc.1 hc.2
        have hd_gτ : deriv gτ c = deriv (fun r => τ (γ r)) c - (1 - θ) * deriv (fun r => γ r 0) c :=
          (((hτγ_cd.differentiableOn (by decide)).differentiableAt hmem_c).hasDerivAt.sub
            ((((hγ_coord_cd 0).differentiableOn (by decide)).differentiableAt
              hmem_c).hasDerivAt.const_mul (1 - θ))).deriv
        have hdc : 0 ≤ deriv gτ c := by
          rw [hd_gτ]; linarith [(h_int_bounds c hc).2.2]
        have hpos_ba : 0 < b - a := sub_pos.mpr hab_lt
        have hmul := mul_nonneg (by linarith : 0 ≤ (gτ b - gτ a) / (b - a)) (le_of_lt hpos_ba)
        rw [div_mul_cancel₀ _ (ne_of_gt hpos_ba)] at hmul
        dsimp [gτ] at hmul
        have hτ_diff_le : τ (γ b) - τ (γ a) ≤ |τ p_star| := by
          rcases h_end with ⟨ha_mem, hb_eq⟩ | ⟨ha_eq, hb_mem⟩
          · have ha0 : τ (γ a) = 0 := by
              have : γ a ∈ {p ∈ (Set.univ : Set SpacetimePt4) | τ p = 0} :=
                hzero_set.symm ▸ ha_mem
              exact this.2
            rw [ha0, hb_eq, sub_zero]
            exact le_abs_self _
          · have hb0 : τ (γ b) = 0 := by
              have : γ b ∈ {p ∈ (Set.univ : Set SpacetimePt4) | τ p = 0} :=
                hzero_set.symm ▸ hb_mem
              exact this.2
            rw [hb0, ha_eq, zero_sub]
            exact neg_le_abs _
        have hpos1 : 0 < 1 - θ := by linarith
        exact (le_div_iff₀ hpos1).mpr (by linarith)
      have hcoord_B : ∀ α : Fin 4, |γ s α - p_star α| ≤ B := by
        intro α
        have h0_as : 0 ≤ γ s 0 - γ a 0 :=
          le_trans (abs_nonneg _) (hcoord_lip_sub 0 a s (le_refl a) hs.1 hs.2)
        have h0_sb : 0 ≤ γ b 0 - γ s 0 :=
          le_trans (abs_nonneg _) (hcoord_lip_sub 0 s b hs.1 hs.2 (le_refl b))
        rcases h_end with ⟨_, hb_eq⟩ | ⟨ha_eq, _⟩
        · rw [← hb_eq, abs_sub_comm]
          calc |γ b α - γ s α| ≤ γ b 0 - γ s 0 := hcoord_lip_sub α s b hs.1 hs.2 (le_refl b)
            _ ≤ γ b 0 - γ a 0 := by linarith
            _ ≤ B := h_time_span
        · rw [← ha_eq]
          calc |γ s α - γ a α| ≤ γ s 0 - γ a 0 := hcoord_lip_sub α a s (le_refl a) hs.1 hs.2
            _ ≤ γ b 0 - γ a 0 := by linarith
            _ ≤ B := h_time_span
      rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
      have hsq_coord : ∀ α : Fin 4, (γ s α - p_star α) ^ 2 ≤ B ^ 2 := fun α =>
        sq_le_sq.mpr (by rw [abs_of_nonneg hB_nonneg]; exact hcoord_B α)
      have hsum_sq : ∑ α : Fin 4, ‖(γ s - p_star) α‖ ^ 2 ≤ (2 * B) ^ 2 := by
        rw [Fin.sum_univ_four]
        have h0 := hsq_coord 0
        have h1 := hsq_coord 1
        have h2 := hsq_coord 2
        have h3 := hsq_coord 3
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        nlinarith
      calc Real.sqrt (∑ α : Fin 4, ‖(γ s - p_star) α‖ ^ 2)
          ≤ Real.sqrt ((2 * B) ^ 2) := Real.sqrt_le_sqrt hsum_sq
        _ = 2 * B := Real.sqrt_sq (by positivity)
  · refine
      { mapsTo := hind.mapsTo
        contDiff_ι := hind.contDiff_ι
        contDiff_n := hind.contDiff_n
        unit_timelike_n := hind.unit_timelike_n
        future_directed_n := ?_
        normal_to_slice := hind.normal_to_slice
        induced_metric := hind.induced_metric
        second_fundamental := hind.second_fundamental }
    intro x
    have hunit := hind.unit_timelike_n x
    have hfut0 := hind.future_directed_n x
    change dotProduct (nM x) ((minkowskiMetric4 (ι x)).mulVec (T_τ (ι x))) < 0
    simp only [minkowskiMetric4, dotProduct, Matrix.mulVec, Matrix.diagonal,
      Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one] at hunit hfut0 ⊢
    norm_num at hunit hfut0 ⊢
    have ht0 := hT_τ_0 (ι x)
    have ht1 := hT_τ_sp (ι x) 0
    have ht2 := hT_τ_sp (ι x) 1
    have ht3 := hT_τ_sp (ι x) 2
    change T_τ (ι x) 1 = _ at ht1
    change T_τ (ι x) 2 = _ at ht2
    change T_τ (ι x) 3 = _ at ht3
    rw [ht0, ht1, ht2, ht3]
    have hn0_pos : 0 < nM x 0 := by linarith
    have hsp_lt : Real.sqrt ((nM x 1) ^ 2 + (nM x 2) ^ 2 + (nM x 3) ^ 2) < nM x 0 := by
      rw [← Real.sqrt_sq (le_of_lt hn0_pos)]
      exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    have hcs : |nM x 1 * pderiv3 0 f (spatialPart4 (ι x)) +
                nM x 2 * pderiv3 1 f (spatialPart4 (ι x)) +
                nM x 3 * pderiv3 2 f (spatialPart4 (ι x))| ≤
        Real.sqrt ((nM x 1) ^ 2 + (nM x 2) ^ 2 + (nM x 3) ^ 2) * θ := by
      calc |nM x 1 * pderiv3 0 f (spatialPart4 (ι x)) +
            nM x 2 * pderiv3 1 f (spatialPart4 (ι x)) +
            nM x 3 * pderiv3 2 f (spatialPart4 (ι x))|
          ≤ Real.sqrt ((nM x 1) ^ 2 + (nM x 2) ^ 2 + (nM x 3) ^ 2) *
            Real.sqrt ((pderiv3 0 f (spatialPart4 (ι x))) ^ 2 +
                       (pderiv3 1 f (spatialPart4 (ι x))) ^ 2 +
                       (pderiv3 2 f (spatialPart4 (ι x))) ^ 2) := cauchy_three_dot
        _ ≤ Real.sqrt ((nM x 1) ^ 2 + (nM x 2) ^ 2 + (nM x 3) ^ 2) * θ := by
            apply mul_le_mul_of_nonneg_left
            · simpa [Fin.sum_univ_three] using hf_grad (spatialPart4 (ι x))
            · positivity
    have hprod_lt : Real.sqrt ((nM x 1) ^ 2 + (nM x 2) ^ 2 + (nM x 3) ^ 2) * θ < nM x 0 := by
      have h1 : Real.sqrt ((nM x 1) ^ 2 + (nM x 2) ^ 2 + (nM x 3) ^ 2) * θ ≤
          Real.sqrt ((nM x 1) ^ 2 + (nM x 2) ^ 2 + (nM x 3) ^ 2) * 1 := by
        apply mul_le_mul_of_nonneg_left (le_of_lt hθ_lt)
        positivity
      linarith
    linarith [(abs_le.mp hcs).2]

end TruthMines.LukMoschidisProblem22
end
