module

public import TruthMines.LukMoschidisProblem22.FlatMinkowskiEmbedding

/-!
# Global coordinate-invariant Minkowski isometric embedding and non-trapping

Glues local convex-ball parallel-transport frames (`FlatMinkowskiEmbedding`) along the normal
time-flow rays of any coordinate-invariant 4D globally hyperbolic Einstein vacuum development
`(U, g^{(4)}, τ, ι)` (`IsGloballyHyperbolicVacuumDevelopment4`) whose initial data `(g₀, k₀)` embed
isometrically as a spacelike `C³` graph `Σ_f = {(f(Φ x), Φ x)}` (`|∇f(y)|_e < 1`) in flat 4D
Minkowski spacetime `(ℝ^{1+3}, m)`:

* **`globallyHyperbolicVacuum_minkowskiGraph_rigidity_and_nonTrapping`**:
  Every coordinate-invariant `IsGloballyHyperbolicVacuumDevelopment4 g0 k0 U g4 τ ι n0` is
  Riemann-flat (`riemann4 g4 ≡ 0`), admits a globally injective `C²` time-orientation-preserving
  isometric embedding `Ψ : (U, g^{(4)}) → (ℝ^{1+3}, m)` (`IsTimeOrientedIsometricEmbedding4`)
  extending `Ψ(ι x) = (f(Φ x), Φ x)` and mapping `{p ∈ U | 0 ≤ τ p}` into
  `J^+_M(Σ_f) = {q ∈ ℝ^{1+3} | f(q_sp) ≤ q⁰}`, and contains no embedded compact `C²` spacelike
  future-trapped `2`-surface `S`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Matrix Set
open scoped ContDiff ENNReal NNReal Real Topology

namespace TruthMines.LukMoschidisProblem22

open TruthMines.VacuumTrappedSurfaces

private lemma eq_sum_basisE4 (v : SpacetimePt4) :
    v = ∑ α : Fin 4, (v α) • basisE4 α := by
  ext α; fin_cases α <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four]

private lemma fderiv_vec3_apply_eq_sum_pderiv3 (H : Vec3 → ℝ) (x w : Vec3) :
    fderiv ℝ H x w = ∑ a : Fin 3, pderiv3 a H x * w a := by
  have hw : w = ∑ a : Fin 3, (w a) • basisVec3 a := by
    ext b; fin_cases b <;> simp [basisVec3, EuclideanSpace.single, Fin.sum_univ_three]
  conv_lhs => rw [hw]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]; rfl

private lemma slice_ode_sum_swap4
    (fm0 fm_sl : Fin 4 → ℝ) (Γm : Fin 4 → Fin 4 → ℝ)
    (dι : Fin 3 → Fin 4 → ℝ) (wv : Fin 3 → ℝ) :
    (∑ a : Fin 3, (∑ γ : Fin 4, (∑ ρ : Fin 4, fm0 ρ * Γm ρ γ) * dι a γ) * wv a) -
      (∑ a : Fin 3, (∑ ρ : Fin 4, fm_sl ρ * ∑ γ : Fin 4, Γm ρ γ * dι a γ) * wv a) =
    ∑ ρ : Fin 4, (fm0 ρ - fm_sl ρ) *
      ∑ γ : Fin 4, Γm ρ γ * ∑ a : Fin 3, dι a γ * wv a := by
  simp only [Fin.sum_univ_three, Fin.sum_univ_four]; ring

private lemma initial_slice_frame_agrees_along_seg4
    {g4 : Sym2Field4} {U : Set SpacetimePt4} (hU : IsOpen U)
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {ι : Vec3 → SpacetimePt4} (hι_cd : ContDiff ℝ 3 ι)
    {F₀ : Vec3 → Matrix (Fin 4) (Fin 4) ℝ}
    (hF₀_cd2 : ∀ μ α : Fin 4, ContDiff ℝ 2 (fun x => F₀ x μ α))
    (hF₀_pd : ∀ (x : Vec3) (a : Fin 3) (μ α : Fin 4),
      pderiv3 a (fun y => F₀ y μ α) x =
        ∑ ρ : Fin 4, F₀ x μ ρ *
          ∑ γ : Fin 4, christoffel4 g4 (ι x) ρ γ α * pderiv3 a (fun y => ι y γ) x)
    (x_star w : Vec3) {B0 : Set SpacetimePt4} (hB0_open : IsOpen B0) (hB0_U : B0 ⊆ U)
    (hισ_B0 : ∀ u ∈ Icc (0 : ℝ) 1, ι (x_star + u • w) ∈ B0)
    {F_0 : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hF0_pc : F_0 (ι x_star) = F₀ x_star)
    (hF0_cd2 : ∀ μ α : Fin 4, ContDiffOn ℝ 2 (fun q => F_0 q μ α) B0)
    (hF0_pd : ∀ q ∈ B0, ∀ μ α β : Fin 4,
      pderivE4 β (fun z => F_0 z μ α) q = ∑ ρ : Fin 4, F_0 q μ ρ * christoffel4 g4 q ρ β α) :
    ∀ u ∈ Icc (0 : ℝ) 1, F_0 (ι (x_star + u • w)) = F₀ (x_star + u • w) := by
  let σ : ℝ → Vec3 := fun u => x_star + u • w
  have hσ_d : ∀ u : ℝ, HasDerivAt σ w u := fun u =>
    ((hasDerivAt_const u x_star).add ((hasDerivAt_id u).smul_const w)).congr_deriv
      ((zero_add _).trans (one_smul ℝ w))
  have hσ_cont : Continuous σ := continuous_const.add (continuous_id.smul continuous_const)
  have hισ_cont : Continuous (fun u : ℝ => ι (σ u)) := hι_cd.continuous.comp hσ_cont
  have hΓ2 := (contDiffOn_christoffel4_and_riemann4 hU hg4 hlor).1
  have hι_diff : ∀ z : Vec3, DifferentiableAt ℝ ι z :=
    (hι_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable one_ne_zero
  have hι_coord_cd : ∀ γ : Fin 4, ContDiff ℝ 2 (fun z => ι z γ) := fun γ =>
    ((EuclideanSpace.proj γ : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp
      (hι_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))
  let A_u : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun u =>
    Matrix.of fun ρ α =>
      ∑ γ : Fin 4, christoffel4 g4 (ι (σ u)) ρ γ α *
        ∑ a : Fin 3, pderiv3 a (fun z => ι z γ) (σ u) * w a
  have hA_cont : ContinuousOn (fun u : ℝ => ∑ ρ : Fin 4, ∑ α : Fin 4, |A_u u ρ α|)
      (Icc (0 : ℝ) 1) := by
    refine continuousOn_finsetSum Finset.univ fun ρ _ =>
      continuousOn_finsetSum Finset.univ fun α _ => ?_
    dsimp only [A_u, Matrix.of_apply]
    refine (continuousOn_finsetSum Finset.univ fun γ _ => ?_).abs
    have h1 : ContinuousOn (fun u : ℝ => christoffel4 g4 (ι (σ u)) ρ γ α) (Icc (0 : ℝ) 1) :=
      (hΓ2 ρ γ α).continuousOn.comp hισ_cont.continuousOn fun u hu => hB0_U (hισ_B0 u hu)
    have h2 : ContinuousOn
        (fun u : ℝ => ∑ a : Fin 3, pderiv3 a (fun z => ι z γ) (σ u) * w a) (Icc (0 : ℝ) 1) :=
      continuousOn_finsetSum Finset.univ fun a _ =>
        (((contDiff_pderiv3_br4 (n := 1) (hι_coord_cd γ) a).continuous.comp hσ_cont).mul
          continuous_const).continuousOn
    exact h1.mul h2
  obtain ⟨M_0, hM_0⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_cont
  let M_A : ℝ := max M_0 0
  have hM_A_nn : 0 ≤ M_A := le_max_right _ _
  have hA_norm : ∀ u ∈ Icc (0 : ℝ) 1, ‖matrixToCLM4 (A_u u)‖ ≤ M_A := fun u hu => by
    refine le_trans (norm_matrixToCLM4_le _) ?_
    have hm := hM_0 u hu
    rw [Real.norm_eq_abs] at hm
    exact le_trans (le_trans (le_abs_self _) hm) (le_max_left _ _)
  have hrow : ∀ (μ : Fin 4), ∀ u ∈ Icc (0 : ℝ) 1, ∀ α : Fin 4,
      F_0 (ι (σ u)) μ α = F₀ (σ u) μ α := by
    intro μ
    let D : ℝ → SpacetimePt4 := fun u =>
      (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun α => F_0 (ι (σ u)) μ α - F₀ (σ u) μ α)
    let D' : ℝ → SpacetimePt4 := fun u => matrixToCLM4 (A_u u) (D u)
    have hD0 : D 0 = 0 := by
      ext α; change F_0 (ι (σ 0)) μ α - F₀ (σ 0) μ α = 0
      dsimp only [σ]; rw [zero_smul, add_zero, hF0_pc, sub_self]
    have hD_d : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt D (D' u) (Icc (0 : ℝ) 1) u := by
      intro u hu
      have hισB := hισ_B0 u hu
      have hvec_eq : D = fun t =>
          ∑ α : Fin 4, (F_0 (ι (σ t)) μ α - F₀ (σ t) μ α) • basisE4 α :=
        funext fun t => eq_sum_basisE4 (D t)
      have hD'_eq : D' u =
          ∑ α : Fin 4,
            (∑ ρ : Fin 4, (F_0 (ι (σ u)) μ ρ - F₀ (σ u) μ ρ) * A_u u ρ α) • basisE4 α :=
        (eq_sum_basisE4 (D' u)).trans (Finset.sum_congr rfl fun α _ => by
          rw [matrixToCLM4_apply (A_u u) (D u) α]; rfl)
      rw [hvec_eq, hD'_eq]
      refine HasDerivWithinAt.fun_sum fun α _ => ?_
      have hd_F0 : DifferentiableAt ℝ (fun z : Vec3 => F_0 (ι z) μ α) (σ u) :=
        (differentiableAt_of_contDiffOn hB0_open Nat.one_le_ofNat
          (hF0_cd2 μ α) hισB).comp (σ u) (hι_diff (σ u))
      have hd_F₀ : DifferentiableAt ℝ (fun z : Vec3 => F₀ z μ α) (σ u) :=
        ((hF₀_cd2 μ α).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable
          one_ne_zero (σ u)
      have hc1 := (hd_F0.hasFDerivAt.comp_hasDerivAt u (hσ_d u)).hasDerivWithinAt
        (s := Icc (0 : ℝ) 1)
      have hc2 := (hd_F₀.hasFDerivAt.comp_hasDerivAt u (hσ_d u)).hasDerivWithinAt
        (s := Icc (0 : ℝ) 1)
      have hval : fderiv ℝ (fun z : Vec3 => F_0 (ι z) μ α) (σ u) w -
          fderiv ℝ (fun z : Vec3 => F₀ z μ α) (σ u) w =
          ∑ ρ : Fin 4, (F_0 (ι (σ u)) μ ρ - F₀ (σ u) μ ρ) * A_u u ρ α := by
        rw [fderiv_vec3_apply_eq_sum_pderiv3 _ (σ u) w,
          fderiv_vec3_apply_eq_sum_pderiv3 _ (σ u) w]
        have hp1 : ∀ a : Fin 3,
            pderiv3 a (fun z => F_0 (ι z) μ α) (σ u) =
              ∑ γ : Fin 4, (∑ ρ : Fin 4, F_0 (ι (σ u)) μ ρ * christoffel4 g4 (ι (σ u)) ρ γ α) *
                pderiv3 a (fun z => ι z γ) (σ u) := by
          intro a
          rw [pderiv3_comp_spacetime4
            (differentiableAt_of_contDiffOn hB0_open Nat.one_le_ofNat
              (hF0_cd2 μ α) hισB)
            (hι_diff (σ u)) a]
          exact Finset.sum_congr rfl fun γ _ => by
            rw [hF0_pd (ι (σ u)) hισB μ α γ]
        simp_rw [hp1, hF₀_pd (σ u)]
        dsimp only [A_u, Matrix.of_apply]
        exact slice_ode_sum_swap4
          (fun ρ => F_0 (ι (σ u)) μ ρ)
          (fun ρ => F₀ (σ u) μ ρ)
          (fun ρ γ => christoffel4 g4 (ι (σ u)) ρ γ α)
          (fun a γ => pderiv3 a (fun z => ι z γ) (σ u))
          (fun a => w a)
      exact ((hc1.sub hc2).congr_deriv hval).smul_const (basisE4 α)
    have herr := linearODE4_gronwall_error hM_A_nn le_rfl hD0 hD_d
      (fun u hu => by
        rw [add_zero]
        exact le_trans (ContinuousLinearMap.le_opNorm _ _)
          (mul_le_mul_of_nonneg_right (hA_norm u hu) (norm_nonneg _)))
    intro u hu α
    have h0_le := herr u hu
    rw [zero_mul] at h0_le
    have h0 : D u = 0 := norm_le_zero_iff.mp h0_le
    have hc : D u α = 0 := congrArg (fun v : SpacetimePt4 => v α) h0
    change F_0 (ι (σ u)) μ α - F₀ (σ u) μ α = 0 at hc
    linarith
  intro u hu; ext μ α; exact hrow μ u hu α

/-- Near any `x_* : Vec3` on the initial Cauchy hypersurface `ι(ℝ³)`, the local convex-ball flat
pair `(F_0, Ψ_0)` centered at `ι x_*` with initial value `(F₀ x_*, ι_M x_*)` agrees identically
with `(F₀ y, ι_M y)` at `ι y` for all `y` in a small `Vec3`-ball around `x_*`. -/
private lemma initial_slice_agrees_with_flatBall4
    {ιM : Vec3 → SpacetimePt4} (hιM_cd : ContDiff ℝ 3 ιM)
    {g4 : Sym2Field4} {U : Set SpacetimePt4} (hU : IsOpen U)
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {ι : Vec3 → SpacetimePt4} (hι_cd : ContDiff ℝ 3 ι)
    {F₀ : Vec3 → Matrix (Fin 4) (Fin 4) ℝ}
    (hF₀_cd2 : ∀ μ α : Fin 4, ContDiff ℝ 2 (fun x => F₀ x μ α))
    (hF₀_tang : ∀ (x : Vec3) (a : Fin 3),
      (F₀ x).mulVec (fun α => pderiv3 a (fun y => ι y α) x) =
        fun μ => pderiv3 a (fun y => ιM y μ) x)
    (hF₀_pd : ∀ (x : Vec3) (a : Fin 3) (μ α : Fin 4),
      pderiv3 a (fun y => F₀ y μ α) x =
        ∑ ρ : Fin 4, F₀ x μ ρ *
          ∑ γ : Fin 4, christoffel4 g4 (ι x) ρ γ α * pderiv3 a (fun y => ι y γ) x)
    (x_star : Vec3) {r_t : ℝ} (hr_t : 0 < r_t)
    (hball_U : Metric.closedBall (ι x_star) r_t ⊆ U)
    {F_0 : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ}
    {Ψ_0 : SpacetimePt4 → SpacetimePt4}
    (hF0_pc : F_0 (ι x_star) = F₀ x_star)
    (hΨ0_pc : Ψ_0 (ι x_star) = ιM x_star)
    (hF0_cd2 : ∀ μ α : Fin 4, ContDiffOn ℝ 2 (fun q => F_0 q μ α) (Metric.ball (ι x_star) r_t))
    (hF0_pd : ∀ q ∈ Metric.ball (ι x_star) r_t, ∀ μ α β : Fin 4,
      pderivE4 β (fun z => F_0 z μ α) q = ∑ ρ : Fin 4, F_0 q μ ρ * christoffel4 g4 q ρ β α)
    (hΨ0_cd2 : ContDiffOn ℝ 2 Ψ_0 (Metric.ball (ι x_star) r_t))
    (hΨ0_pd : ∀ q ∈ Metric.ball (ι x_star) r_t, ∀ μ α : Fin 4,
      pderivE4 α (fun z => Ψ_0 z μ) q = F_0 q μ α) :
    ∃ δ_x : ℝ, 0 < δ_x ∧ ∀ y : Vec3, dist y x_star < δ_x →
      ι y ∈ Metric.ball (ι x_star) r_t ∧ F_0 (ι y) = F₀ y ∧ Ψ_0 (ι y) = ιM y := by
  let B0 : Set SpacetimePt4 := Metric.ball (ι x_star) r_t
  have hB0_open : IsOpen B0 := Metric.isOpen_ball
  have hB0_U : B0 ⊆ U := subset_trans Metric.ball_subset_closedBall hball_U
  have hpre_open : IsOpen (ι ⁻¹' B0) := hB0_open.preimage hι_cd.continuous
  have hx_pre : x_star ∈ ι ⁻¹' B0 := Set.mem_preimage.mpr (Metric.mem_ball_self hr_t)
  obtain ⟨δ_x, hδ_x_pos, hδ_x_sub⟩ := Metric.isOpen_iff.mp hpre_open x_star hx_pre
  refine ⟨δ_x, hδ_x_pos, fun y hy => ?_⟩
  have hιy_B0 : ι y ∈ B0 := hδ_x_sub (Metric.mem_ball.mpr hy)
  let w : Vec3 := y - x_star
  let σ : ℝ → Vec3 := fun u => x_star + u • w
  have hσ_ball : ∀ u ∈ Icc (0 : ℝ) 1, σ u ∈ Metric.ball x_star δ_x := fun u hu => by
    rw [dist_eq_norm] at hy
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp only [σ, w]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hu.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hu.2) hy
  have hισ_B0 : ∀ u ∈ Icc (0 : ℝ) 1, ι (σ u) ∈ B0 := fun u hu => hδ_x_sub (hσ_ball u hu)
  have hσ_d : ∀ u : ℝ, HasDerivAt σ w u := fun u =>
    ((hasDerivAt_const u x_star).add ((hasDerivAt_id u).smul_const w)).congr_deriv
      ((zero_add _).trans (one_smul ℝ w))
  have hι_diff : ∀ z : Vec3, DifferentiableAt ℝ ι z :=
    (hι_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable one_ne_zero
  have hF_along : ∀ u ∈ Icc (0 : ℝ) 1, F_0 (ι (σ u)) = F₀ (σ u) :=
    initial_slice_frame_agrees_along_seg4 hU hg4 hlor hι_cd hF₀_cd2 hF₀_pd
      x_star w hB0_open hB0_U hισ_B0 hF0_pc hF0_cd2 hF0_pd
  have hF_y : F_0 (ι y) = F₀ y := by
    have h1 := hF_along 1 ⟨zero_le_one, le_rfl⟩
    dsimp only [σ, w] at h1; rwa [one_smul, add_sub_cancel] at h1
  refine ⟨hιy_B0, hF_y, ?_⟩
  ext μ
  let g_Ψ : ℝ → ℝ := fun u => Ψ_0 (ι (σ u)) μ - ιM (σ u) μ
  have hg0_val : g_Ψ 0 = 0 := by
    dsimp only [g_Ψ, σ]; rw [zero_smul, add_zero, hΨ0_pc, sub_self]
  have hg_d : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt g_Ψ 0 u := by
    intro u hu
    have hισB := hισ_B0 u hu
    have hΨ0_μ_cd : ContDiffOn ℝ 2 (fun q => Ψ_0 q μ) B0 :=
      ((EuclideanSpace.proj μ : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp_contDiffOn hΨ0_cd2
    have hd1 : DifferentiableAt ℝ (fun z : Vec3 => Ψ_0 (ι z) μ) (σ u) :=
      (differentiableAt_of_contDiffOn hB0_open Nat.one_le_ofNat hΨ0_μ_cd hισB).comp
        (σ u) (hι_diff (σ u))
    have hd2 : DifferentiableAt ℝ (fun z : Vec3 => ιM z μ) (σ u) :=
      (((EuclideanSpace.proj μ : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp
        (hιM_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3))).differentiable
          one_ne_zero (σ u)
    refine ((hd1.hasFDerivAt.comp_hasDerivAt u (hσ_d u)).sub
      (hd2.hasFDerivAt.comp_hasDerivAt u (hσ_d u))).congr_deriv ?_
    rw [fderiv_vec3_apply_eq_sum_pderiv3 _ (σ u) w,
      fderiv_vec3_apply_eq_sum_pderiv3 _ (σ u) w]
    have hterm_eq : ∀ a : Fin 3,
        pderiv3 a (fun z => Ψ_0 (ι z) μ) (σ u) = pderiv3 a (fun z => ιM z μ) (σ u) := by
      intro a
      rw [pderiv3_comp_spacetime4
        (differentiableAt_of_contDiffOn hB0_open Nat.one_le_ofNat hΨ0_μ_cd hισB)
        (hι_diff (σ u)) a]
      simp_rw [hΨ0_pd (ι (σ u)) hισB μ, hF_along u hu]
      exact congrFun (hF₀_tang (σ u) a) μ
    rw [Finset.sum_congr rfl fun a _ => by rw [hterm_eq a], sub_self]
  obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope g_Ψ zero_lt_one
    (fun u hu => (hg_d u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hg_d u (Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt)
  rw [(hg_d c (Ioo_subset_Icc_self hc)).deriv, sub_zero, div_one, hg0_val, sub_zero] at hc_eq
  dsimp only [g_Ψ, σ, w] at hc_eq
  rw [one_smul, add_sub_cancel] at hc_eq
  linarith
/-- Along any `C¹` curve `c : ℝ → SpacetimePt4` mapping `[s₁, s₂] ⊆ [0, 1]` into an open set
`W ⊆ U` carrying a `C¹` flat pair `(F_W, Ψ_W)`, any solution `Y μ` of the parallel-transport
linear ODE along `c` with `Y μ s₁ = F_W (c s₁) μ` satisfies `Y μ s = F_W (c s) μ` on `[s₁, s₂]`
and `Ψ_W (c s₂) μ = Ψ_W (c s₁) μ + ∫ s in s₁..s₂, ∑ α, Y μ s α * v_c s α`. -/
private lemma flatFrameMap_eval_along_curve4
    {g4 : Sym2Field4} {U : Set SpacetimePt4} (hU : IsOpen U)
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {W : Set SpacetimePt4} (hW_open : IsOpen W) (hW_U : W ⊆ U)
    {F_W : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ}
    {Ψ_W : SpacetimePt4 → SpacetimePt4}
    (hFW_cd : ∀ μ α : Fin 4, ContDiffOn ℝ 1 (fun z => F_W z μ α) W)
    (hFW_pd : ∀ z ∈ W, ∀ μ α β : Fin 4,
      pderivE4 β (fun w => F_W w μ α) z = ∑ ρ : Fin 4, F_W z μ ρ * christoffel4 g4 z ρ β α)
    (hΨW_cd : ContDiffOn ℝ 1 Ψ_W W)
    (hΨW_pd : ∀ z ∈ W, ∀ μ α : Fin 4, pderivE4 α (fun w => Ψ_W w μ) z = F_W z μ α)
    {c v_c : ℝ → SpacetimePt4}
    (hvc_cont : ContinuousOn v_c (Icc (0 : ℝ) 1))
    (hc_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt c (v_c s) (Icc (0 : ℝ) 1) s)
    {s₁ s₂ : ℝ} (hs₁_nn : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂_le1 : s₂ ≤ 1)
    (hc_W : ∀ s ∈ Icc s₁ s₂, c s ∈ W)
    {Y : Fin 4 → ℝ → SpacetimePt4}
    (hY_cont : ∀ μ : Fin 4, Continuous (Y μ))
    (hY_d : ∀ (μ : Fin 4), ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (Y μ)
        (matrixToCLM4 (Matrix.of fun ρ α =>
          ∑ β : Fin 4, christoffel4 g4 (c s) ρ β α * v_c s β) (Y μ s))
        (Icc (0 : ℝ) 1) s)
    (hY_init : ∀ μ α : Fin 4, Y μ s₁ α = F_W (c s₁) μ α) :
    (∀ s ∈ Icc s₁ s₂, ∀ μ α : Fin 4, Y μ s α = F_W (c s) μ α) ∧
    (∀ μ : Fin 4,
      Ψ_W (c s₂) μ = Ψ_W (c s₁) μ + ∫ s in s₁..s₂, ∑ α : Fin 4, Y μ s α * v_c s α) := by
  have hΓ2 := (contDiffOn_christoffel4_and_riemann4 hU hg4 hlor).1
  have hc_cont : ContinuousOn c (Icc (0 : ℝ) 1) := fun s hs => (hc_d s hs).continuousWithinAt
  have hIcc_sub : Icc s₁ s₂ ⊆ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨le_trans hs₁_nn hs.1, le_trans hs.2 hs₂_le1⟩
  have hY_eq : ∀ s ∈ Icc s₁ s₂, ∀ μ α : Fin 4, Y μ s α = F_W (c s) μ α := by
    let φ : ℝ → ℝ := fun u => s₁ + u * (s₂ - s₁)
    have hφ_maps12 : MapsTo φ (Icc (0 : ℝ) 1) (Icc s₁ s₂) := fun u hu =>
      ⟨by dsimp [φ]; nlinarith [hu.1, hs₁₂], by dsimp [φ]; nlinarith [hu.2, hs₁₂]⟩
    have hφ_maps01 : MapsTo φ (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
      fun u hu => hIcc_sub (hφ_maps12 hu)
    have hφ_cont : Continuous φ := continuous_const.add (continuous_id.mul continuous_const)
    have hφ_d : ∀ u : ℝ, HasDerivWithinAt φ (s₂ - s₁) (Icc (0 : ℝ) 1) u := fun u =>
      (((hasDerivAt_const u s₁).add
        ((hasDerivAt_id u).mul_const (s₂ - s₁))).congr_deriv (by ring)).hasDerivWithinAt
    let A_u : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun u =>
      Matrix.of fun ρ α =>
        (s₂ - s₁) * ∑ β : Fin 4, christoffel4 g4 (c (φ u)) ρ β α * v_c (φ u) β
    have hA_cont : ContinuousOn (fun u : ℝ => ∑ ρ : Fin 4, ∑ α : Fin 4, |A_u u ρ α|)
        (Icc (0 : ℝ) 1) := by
      refine continuousOn_finsetSum Finset.univ fun ρ _ =>
        continuousOn_finsetSum Finset.univ fun α _ => ?_
      dsimp [A_u]
      refine (continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun β _ => ?_)).abs
      have h1 : ContinuousOn (fun u : ℝ => christoffel4 g4 (c (φ u)) ρ β α) (Icc (0 : ℝ) 1) :=
        (hΓ2 ρ β α).continuousOn.comp (hc_cont.comp hφ_cont.continuousOn hφ_maps01)
          fun u hu => hW_U (hc_W (φ u) (hφ_maps12 hu))
      have h2 : ContinuousOn (fun u : ℝ => v_c (φ u) β) (Icc (0 : ℝ) 1) :=
        ((EuclideanSpace.proj β : SpacetimePt4 →L[ℝ] ℝ).continuous.comp_continuousOn hvc_cont).comp
          hφ_cont.continuousOn hφ_maps01
      exact h1.mul h2
    obtain ⟨M_0, hM_0⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_cont
    let M_A : ℝ := max M_0 0
    have hM_A_nn : 0 ≤ M_A := le_max_right _ _
    have hA_norm : ∀ u ∈ Icc (0 : ℝ) 1, ‖matrixToCLM4 (A_u u)‖ ≤ M_A := fun u hu => by
      refine le_trans (norm_matrixToCLM4_le _) ?_
      have hm := hM_0 u hu
      rw [Real.norm_eq_abs] at hm
      exact le_trans (le_trans (le_abs_self _) hm) (le_max_left _ _)
    have hrow_u : ∀ (μ : Fin 4), ∀ u ∈ Icc (0 : ℝ) 1, ∀ α : Fin 4,
        Y μ (φ u) α = F_W (c (φ u)) μ α := by
      intro μ
      let D : ℝ → SpacetimePt4 := fun u =>
        (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun α => Y μ (φ u) α - F_W (c (φ u)) μ α)
      let D' : ℝ → SpacetimePt4 := fun u => matrixToCLM4 (A_u u) (D u)
      have hD0 : D 0 = 0 := by
        ext α; change Y μ (φ 0) α - F_W (c (φ 0)) μ α = 0
        have hφ0 : φ 0 = s₁ := by dsimp [φ]; ring
        rw [hφ0, hY_init μ α, sub_self]
      have hD_d : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt D (D' u) (Icc (0 : ℝ) 1) u := by
        intro u hu
        have hφu_12 : φ u ∈ Icc s₁ s₂ := hφ_maps12 hu
        have hφu_01 : φ u ∈ Icc (0 : ℝ) 1 := hφ_maps01 hu
        have hcW : c (φ u) ∈ W := hc_W (φ u) hφu_12
        have hvec_eq : D = fun t =>
            ∑ α : Fin 4, (Y μ (φ t) α - F_W (c (φ t)) μ α) • basisE4 α :=
          funext fun t => eq_sum_basisE4 (D t)
        have hD'_eq : D' u =
            ∑ α : Fin 4,
              (∑ ρ : Fin 4, (Y μ (φ u) ρ - F_W (c (φ u)) μ ρ) * A_u u ρ α) • basisE4 α :=
          (eq_sum_basisE4 (D' u)).trans (Finset.sum_congr rfl fun α _ => by
            rw [matrixToCLM4_apply (A_u u) (D u) α]; rfl)
        rw [hvec_eq, hD'_eq]
        refine HasDerivWithinAt.fun_sum fun α _ => ?_
        have hY_comp : HasDerivWithinAt (fun t => Y μ (φ t) α)
            ((s₂ - s₁) * ∑ ρ : Fin 4, Y μ (φ u) ρ *
              ∑ β : Fin 4, christoffel4 g4 (c (φ u)) ρ β α * v_c (φ u) β)
            (Icc (0 : ℝ) 1) u := by
          have h1 := (hY_d μ (φ u) hφu_01).scomp u (hφ_d u) hφ_maps01
          let pr : SpacetimePt4 →L[ℝ] ℝ := EuclideanSpace.proj α
          have h2 := pr.hasFDerivAt.comp_hasDerivWithinAt u h1
          refine h2.congr_deriv ?_
          change pr ((s₂ - s₁) • matrixToCLM4 _ (Y μ (φ u))) = _
          rw [map_smul, smul_eq_mul]
          congr 1
          exact matrixToCLM4_apply _ (Y μ (φ u)) α
        have hc_φ_d : HasDerivWithinAt (fun t => c (φ t)) ((s₂ - s₁) • v_c (φ u))
            (Icc (0 : ℝ) 1) u :=
          (hc_d (φ u) hφu_01).scomp u (hφ_d u) hφ_maps01
        have hFW_diff : DifferentiableAt ℝ (fun z => F_W z μ α) (c (φ u)) :=
          differentiableAt_of_contDiffOn hW_open le_rfl (hFW_cd μ α) hcW
        have hFW_comp : HasDerivWithinAt (fun t => F_W (c (φ t)) μ α)
            ((s₂ - s₁) * ∑ ρ : Fin 4, F_W (c (φ u)) μ ρ *
              ∑ β : Fin 4, christoffel4 g4 (c (φ u)) ρ β α * v_c (φ u) β)
            (Icc (0 : ℝ) 1) u := by
          have h1 := hFW_diff.hasFDerivAt.comp_hasDerivWithinAt u hc_φ_d
          refine h1.congr_deriv ?_
          rw [map_smul, smul_eq_mul]
          congr 1
          have hv_sum : v_c (φ u) = ∑ β : Fin 4, (v_c (φ u) β) • basisE4 β := by
            ext κ; fin_cases κ <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four]
          conv_lhs => rw [hv_sum]
          rw [map_sum]
          have hsum_eq : (∑ β : Fin 4, fderiv ℝ (fun z => F_W z μ α) (c (φ u))
                ((v_c (φ u) β) • basisE4 β)) =
              ∑ β : Fin 4, (∑ ρ : Fin 4, F_W (c (φ u)) μ ρ *
                christoffel4 g4 (c (φ u)) ρ β α) * v_c (φ u) β := by
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [map_smul, smul_eq_mul, mul_comm]
            change pderivE4 β (fun z => F_W z μ α) (c (φ u)) * v_c (φ u) β = _
            rw [hFW_pd (c (φ u)) hcW μ α β]
          rw [hsum_eq]
          simp only [Fin.sum_univ_four]; ring
        refine ((hY_comp.sub hFW_comp).congr_deriv ?_).smul_const (basisE4 α)
        dsimp only [A_u, Matrix.of_apply]
        simp only [Fin.sum_univ_four]; ring
      have herr := linearODE4_gronwall_error hM_A_nn le_rfl hD0 hD_d
        (fun u hu => by
          rw [add_zero]
          exact le_trans (ContinuousLinearMap.le_opNorm _ _)
            (mul_le_mul_of_nonneg_right (hA_norm u hu) (norm_nonneg _)))
      intro u hu α
      have h0_le := herr u hu
      rw [zero_mul] at h0_le
      have h0 : D u = 0 := norm_le_zero_iff.mp h0_le
      have hc : D u α = 0 := congrArg (fun v : SpacetimePt4 => v α) h0
      change Y μ (φ u) α - F_W (c (φ u)) μ α = 0 at hc
      linarith
    intro s hs μ α
    rcases eq_or_lt_of_le hs₁₂ with rfl | hlt
    · have hse : s = s₁ := le_antisymm hs.2 hs.1
      rw [hse, hY_init μ α]
    · let u : ℝ := (s - s₁) / (s₂ - s₁)
      have hu_mem : u ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hs.1) (le_of_lt (sub_pos.mpr hlt)),
         (div_le_one (sub_pos.mpr hlt)).mpr (by linarith [hs.2])⟩
      have hφu : φ u = s := by
        dsimp [φ, u]; rw [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hlt))]; ring
      simpa [hφu] using hrow_u μ u hu_mem α
  refine ⟨hY_eq, fun μ => ?_⟩
  rcases eq_or_lt_of_le hs₁₂ with rfl | hlt
  · simp
  · let g_fn : ℝ → ℝ := fun s => Ψ_W (c s) μ
    let g_fn' : ℝ → ℝ := fun s => ∑ α : Fin 4, Y μ s α * v_c s α
    have hΨW_μ_cd : ContDiffOn ℝ 1 (fun z => Ψ_W z μ) W :=
      ((EuclideanSpace.proj μ : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp_contDiffOn hΨW_cd
    have hg_cont : ContinuousOn g_fn (Icc s₁ s₂) :=
      hΨW_μ_cd.continuousOn.comp (hc_cont.mono hIcc_sub) hc_W
    have hg_deriv : ∀ s ∈ Ioo s₁ s₂, HasDerivAt g_fn (g_fn' s) s := by
      intro s hs_ioo
      have hs_12 : s ∈ Icc s₁ s₂ := Ioo_subset_Icc_self hs_ioo
      have hnhds : Icc (0 : ℝ) 1 ∈ nhds s :=
        Icc_mem_nhds (lt_of_le_of_lt hs₁_nn hs_ioo.1) (lt_of_lt_of_le hs_ioo.2 hs₂_le1)
      have hc_at : HasDerivAt c (v_c s) s := (hc_d s (hIcc_sub hs_12)).hasDerivAt hnhds
      have hΨ_diff : DifferentiableAt ℝ (fun z => Ψ_W z μ) (c s) :=
        differentiableAt_of_contDiffOn hW_open le_rfl hΨW_μ_cd (hc_W s hs_12)
      refine (hΨ_diff.hasFDerivAt.comp_hasDerivAt s hc_at).congr_deriv ?_
      have hv_sum : v_c s = ∑ α : Fin 4, (v_c s α) • basisE4 α := by
        ext κ; fin_cases κ <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four]
      conv_lhs => rw [hv_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      change pderivE4 α (fun z => Ψ_W z μ) (c s) * v_c s α = Y μ s α * v_c s α
      rw [hΨW_pd (c s) (hc_W s hs_12) μ α, hY_eq s hs_12 μ α]
    have hg'_int : IntervalIntegrable g_fn' volume s₁ s₂ := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hs₁₂]
      refine continuousOn_finsetSum Finset.univ fun α _ => ?_
      have h1 : ContinuousOn (fun s => Y μ s α) (Icc s₁ s₂) :=
        ((EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).continuous.comp (hY_cont μ)).continuousOn
      have h2 : ContinuousOn (fun s => v_c s α) (Icc s₁ s₂) :=
        ((EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).continuous.comp_continuousOn hvc_cont).mono
          hIcc_sub
      exact h1.mul h2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs₁₂ hg_cont hg_deriv hg'_int
    dsimp [g_fn, g_fn'] at hftc
    linarith
/-- Unique `Vec3` footpoint `x₀(p)` on the initial Cauchy hypersurface `ι(ℝ³)` hit by the
`normalizedTimeVec4 g4 τ` flow from `p ∈ U` at parameter `- τ(p)`. -/
private def globalSliceFootpoint4
    {g0 k0 : Sym2Field3} {U : Set SpacetimePt4} {g4 : Sym2Field4}
    {τ : SpacetimePt4 → ℝ} {ι : Vec3 → SpacetimePt4} {n0 : Vec3 → Fin 4 → ℝ}
    (hdev : IsGloballyHyperbolicVacuumDevelopment4 g0 k0 U g4 τ ι n0)
    (p : SpacetimePt4) : Vec3 := by
  classical
  exact if hp : p ∈ U then
    (mem_odeMaxDomain_neg_tau_and_hit_slice
      hdev.isOpen_U hdev.contDiff_g4 hdev.vacuum.lorentzian
      hdev.contDiff_τ hdev.timelike_dτ hdev.zero_set_τ hdev.cauchy_slice hp).2.1.choose
  else 0

private lemma globalSliceFootpoint4_spec
    {g0 k0 : Sym2Field3} {U : Set SpacetimePt4} {g4 : Sym2Field4}
    {τ : SpacetimePt4 → ℝ} {ι : Vec3 → SpacetimePt4} {n0 : Vec3 → Fin 4 → ℝ}
    (hdev : IsGloballyHyperbolicVacuumDevelopment4 g0 k0 U g4 τ ι n0)
    {p : SpacetimePt4} (hp : p ∈ U) :
    ι (globalSliceFootpoint4 hdev p) =
      odeMaxTraj4 (normalizedTimeVec4 g4 τ) U p (- τ p) := by
  classical
  simp only [globalSliceFootpoint4, hp, ↓reduceDIte]
  exact (mem_odeMaxDomain_neg_tau_and_hit_slice
    hdev.isOpen_U hdev.contDiff_g4 hdev.vacuum.lorentzian
    hdev.contDiff_τ hdev.timelike_dτ hdev.zero_set_τ hdev.cauchy_slice hp).2.1.choose_spec

private lemma globalSliceFootpoint4_on_slice
    {g0 k0 : Sym2Field3} {U : Set SpacetimePt4} {g4 : Sym2Field4}
    {τ : SpacetimePt4 → ℝ} {ι : Vec3 → SpacetimePt4} {n0 : Vec3 → Fin 4 → ℝ}
    (hdev : IsGloballyHyperbolicVacuumDevelopment4 g0 k0 U g4 τ ι n0)
    (x : Vec3) :
    globalSliceFootpoint4 hdev (ι x) = x := by
  have hιx_mem : ι x ∈ {q ∈ U | τ q = 0} := hdev.zero_set_τ.symm ▸ ⟨x, rfl⟩
  have hιx_U : ι x ∈ U := hιx_mem.1
  have hτ0 : τ (ι x) = 0 := hιx_mem.2
  have hV_cd1 : ContDiffOn ℝ 1 (normalizedTimeVec4 g4 τ) U :=
    (normalizedTimeVec4_props hdev.isOpen_U hdev.contDiff_g4 hdev.vacuum.lorentzian
      hdev.contDiff_τ hdev.timelike_dτ).1.of_le (by decide)
  have h0_eq : odeMaxTraj4 (normalizedTimeVec4 g4 τ) U (ι x) 0 = ι x :=
    (odeMaxTraj4_props hdev.isOpen_U hV_cd1 hιx_U).2.2.2.1
  apply hdev.inj_ι
  rw [globalSliceFootpoint4_spec hdev hιx_U, hτ0, neg_zero, h0_eq]

private def globalRayClamp4 (g4 : Sym2Field4) (U : Set SpacetimePt4) (τ : SpacetimePt4 → ℝ)
    (p : SpacetimePt4) (s : ℝ) : SpacetimePt4 :=
  odeMaxTraj4 (normalizedTimeVec4 g4 τ) U p ((clamp01 s - 1) * τ p)

private def globalFlatRow4
    {g0 k0 : Sym2Field3} {U : Set SpacetimePt4} {g4 : Sym2Field4}
    {τ : SpacetimePt4 → ℝ} {ι : Vec3 → SpacetimePt4} {n0 : Vec3 → Fin 4 → ℝ}
    (ιM : Vec3 → SpacetimePt4) (nM : Vec3 → Fin 4 → ℝ)
    (hdev : IsGloballyHyperbolicVacuumDevelopment4 g0 k0 U g4 τ ι n0)
    (p : SpacetimePt4) (μ : Fin 4) : ℝ → SpacetimePt4 :=
  let V_norm := normalizedTimeVec4 g4 τ
  let F₀ := initialSliceIsoFrame4 ιM nM ι n0
  let x₀ := globalSliceFootpoint4 hdev p
  solveLinearODE4
    (fun s => matrixToCLM4 (Matrix.of fun ρ α =>
      ∑ β : Fin 4, christoffel4 g4 (globalRayClamp4 g4 U τ p s) ρ β α *
        (τ p * V_norm (globalRayClamp4 g4 U τ p s) β)))
    ((WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun α => F₀ x₀ μ α))

private def globalFlatFrame4
    {g0 k0 : Sym2Field3} {U : Set SpacetimePt4} {g4 : Sym2Field4}
    {τ : SpacetimePt4 → ℝ} {ι : Vec3 → SpacetimePt4} {n0 : Vec3 → Fin 4 → ℝ}
    (ιM : Vec3 → SpacetimePt4) (nM : Vec3 → Fin 4 → ℝ)
    (hdev : IsGloballyHyperbolicVacuumDevelopment4 g0 k0 U g4 τ ι n0)
    (p : SpacetimePt4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ α => globalFlatRow4 ιM nM hdev p μ 1 α

private def globalFlatMap4
    {g0 k0 : Sym2Field3} {U : Set SpacetimePt4} {g4 : Sym2Field4}
    {τ : SpacetimePt4 → ℝ} {ι : Vec3 → SpacetimePt4} {n0 : Vec3 → Fin 4 → ℝ}
    (ιM : Vec3 → SpacetimePt4) (nM : Vec3 → Fin 4 → ℝ)
    (hdev : IsGloballyHyperbolicVacuumDevelopment4 g0 k0 U g4 τ ι n0)
    (p : SpacetimePt4) : SpacetimePt4 :=
  let V_norm := normalizedTimeVec4 g4 τ
  ιM (globalSliceFootpoint4 hdev p) +
    ∑ μ : Fin 4,
      (∫ s in (0 : ℝ)..1,
        ∑ α : Fin 4, globalFlatRow4 ιM nM hdev p μ s α *
          (τ p * V_norm (globalRayClamp4 g4 U τ p s) α)) • basisE4 μ

/-- Recursive chain of local convex-ball flat frame/map pairs `(F_k, Ψ_k)` centered along a list
of centers `c_k` starting from `(F₀ x_*, ι_M x_*)` at `c_0 = ι x_*`. -/
private def ballChainFlatPair4 (g4 : Sym2Field4) (c : ℕ → SpacetimePt4)
    (F_init : Matrix (Fin 4) (Fin 4) ℝ) (Ψ_init : SpacetimePt4) :
    ℕ → (SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ) × (SpacetimePt4 → SpacetimePt4)
  | 0 => (convexBallFlatFrame4 g4 (c 0) F_init, convexBallFlatMap4 g4 (c 0) F_init Ψ_init)
  | k + 1 =>
      let prev := ballChainFlatPair4 g4 c F_init Ψ_init k
      (convexBallFlatFrame4 g4 (c (k + 1)) (prev.1 (c (k + 1))),
       convexBallFlatMap4 g4 (c (k + 1)) (prev.1 (c (k + 1))) (prev.2 (c (k + 1))))
/-- Continuous dependence of the slice-to-point ray `s ↦ globalRayClamp4 g4 U τ q s` (`s ∈ [0, 1]`)
on the endpoint `q` around any `p_c ∈ U`. -/
private lemma exists_ball_ray_close4
    {g0 k0 : Sym2Field3} {U : Set SpacetimePt4} {g4 : Sym2Field4}
    {τ : SpacetimePt4 → ℝ} {ι : Vec3 → SpacetimePt4} {n0 : Vec3 → Fin 4 → ℝ}
    (hdev : IsGloballyHyperbolicVacuumDevelopment4 g0 k0 U g4 τ ι n0)
    {p_c : SpacetimePt4} (hp_c : p_c ∈ U)
    {ε_target : ℝ} (hε : 0 < ε_target) :
    ∃ r_0 : ℝ, 0 < r_0 ∧ Metric.ball p_c r_0 ⊆ U ∧
      ∀ q ∈ Metric.ball p_c r_0, ∀ s ∈ Icc (0 : ℝ) 1,
        dist (globalRayClamp4 g4 U τ q s) (globalRayClamp4 g4 U τ p_c s) < ε_target := by
  let V_norm := normalizedTimeVec4 g4 τ
  have hV_cd1 : ContDiffOn ℝ 1 V_norm U :=
    (normalizedTimeVec4_props hdev.isOpen_U hdev.contDiff_g4 hdev.vacuum.lorentzian
      hdev.contDiff_τ hdev.timelike_dτ).1.of_le (by decide)
  obtain ⟨hJc_open, h0_Jc, hJc_conv, hcc0, hcc_deriv, _⟩ :=
    odeMaxTraj4_props hdev.isOpen_U hV_cd1 hp_c
  have hneg_Jc : (- τ p_c) ∈ odeMaxDomain4 V_norm U p_c :=
    (mem_odeMaxDomain_neg_tau_and_hit_slice hdev.isOpen_U hdev.contDiff_g4 hdev.vacuum.lorentzian
      hdev.contDiff_τ hdev.timelike_dτ hdev.zero_set_τ hdev.cauchy_slice hp_c).1
  let a_0 : ℝ := min 0 (- τ p_c)
  let b_0 : ℝ := max 0 (- τ p_c)
  have ha0_Jc : a_0 ∈ odeMaxDomain4 V_norm U p_c := by
    dsimp [a_0]; rcases min_cases 0 (- τ p_c) with ⟨h, _⟩ | ⟨h, _⟩ <;> rwa [h]
  have hb0_Jc : b_0 ∈ odeMaxDomain4 V_norm U p_c := by
    dsimp [b_0]; rcases max_cases 0 (- τ p_c) with ⟨h, _⟩ | ⟨h, _⟩ <;> rwa [h]
  obtain ⟨η₁, hη₁_pos, hη₁_sub⟩ := Metric.isOpen_iff.mp hJc_open a_0 ha0_Jc
  obtain ⟨η₂, hη₂_pos, hη₂_sub⟩ := Metric.isOpen_iff.mp hJc_open b_0 hb0_Jc
  let η_t : ℝ := min (η₁ / 2) (η₂ / 2)
  have hη_t_pos : 0 < η_t := lt_min (half_pos hη₁_pos) (half_pos hη₂_pos)
  let A_t : ℝ := a_0 - η_t
  let B_t : ℝ := b_0 + η_t
  have hAt_Jc : A_t ∈ odeMaxDomain4 V_norm U p_c := by
    apply hη₁_sub
    rw [Metric.mem_ball, Real.dist_eq, show A_t - a_0 = - η_t by dsimp [A_t]; ring,
      abs_neg, abs_of_pos hη_t_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη₁_pos)
  have hBt_Jc : B_t ∈ odeMaxDomain4 V_norm U p_c := by
    apply hη₂_sub
    rw [Metric.mem_ball, Real.dist_eq, show B_t - b_0 = η_t by dsimp [B_t]; ring,
      abs_of_pos hη_t_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη₂_pos)
  have hAB_Jc : Icc A_t B_t ⊆ odeMaxDomain4 V_norm U p_c :=
    hJc_conv.ordConnected.out hAt_Jc hBt_Jc
  have hAB_nonneg : 0 ≤ B_t - A_t := by
    have : a_0 ≤ b_0 := le_trans (min_le_left _ _) (le_max_left _ _)
    dsimp [A_t, B_t]; linarith
  let c_c : ℝ → SpacetimePt4 := odeMaxTraj4 V_norm U p_c
  have hcc_cont : ContinuousOn c_c (Icc A_t B_t) :=
    fun t ht => (hcc_deriv t (hAB_Jc ht)).2.continuousAt.continuousWithinAt
  let K_ext : Set SpacetimePt4 := c_c '' Icc A_t B_t
  have hK_ext_cpt : IsCompact K_ext := isCompact_Icc.image_of_continuousOn hcc_cont
  have hK_ext_U : K_ext ⊆ U := by
    rintro z ⟨t, ht, rfl⟩; exact (hcc_deriv t (hAB_Jc ht)).1
  obtain ⟨r_k, hr_k_pos, hK_big_cpt, _, hthick2_U⟩ :=
    exists_compact_thickening_subset_open4 hdev.isOpen_U hK_ext_cpt hK_ext_U
  let K_big : Set SpacetimePt4 := {z : SpacetimePt4 | ∃ y ∈ K_ext, dist z y ≤ r_k}
  have hK_big_U : K_big ⊆ U := fun z ⟨y, hy, hzy⟩ =>
    hthick2_U ⟨y, hy, le_trans hzy (by linarith)⟩
  obtain ⟨K_lip, hlip⟩ :=
    exists_lipschitzOnWith_compact_of_contDiffOn hdev.isOpen_U hV_cd1 hK_big_cpt hK_big_U
  obtain ⟨M_V0, hM_V0⟩ :=
    hK_big_cpt.exists_bound_of_continuousOn (hV_cd1.continuousOn.mono hK_big_U)
  let M_V : ℝ := max M_V0 0 + 1
  have hM_V_pos : 0 < M_V := by dsimp [M_V]; positivity
  have hV_bd : ∀ z ∈ K_big, ‖V_norm z‖ ≤ M_V := fun z hz =>
    le_trans (hM_V0 z hz) (by dsimp [M_V]; linarith [le_max_left M_V0 0])
  let ε_1 : ℝ := min (ε_target / 2) (r_k / 2)
  have hε_1_pos : 0 < ε_1 := lt_min (half_pos hε) (half_pos hr_k_pos)
  have hε_1_le_rk : ε_1 ≤ r_k := le_trans (min_le_right _ _) (by linarith)
  have hε_1_le_half : ε_1 ≤ ε_target / 2 := min_le_left _ _
  let E_lip : ℝ := Real.exp ((K_lip : ℝ) * (B_t - A_t))
  have hE_lip_ge1 : 1 ≤ E_lip := Real.one_le_exp (mul_nonneg K_lip.coe_nonneg hAB_nonneg)
  have hE_lip_pos : 0 < E_lip := lt_of_lt_of_le zero_lt_one hE_lip_ge1
  let δ_q : ℝ := ε_1 / (2 * E_lip)
  have hδ_q_pos : 0 < δ_q := div_pos hε_1_pos (by positivity)
  have hτ_contAt : ContinuousAt τ p_c :=
    hdev.contDiff_τ.continuousOn.continuousAt (hdev.isOpen_U.mem_nhds hp_c)
  let τ_tol : ℝ := min η_t (ε_target / (2 * M_V))
  have hτ_tol_pos : 0 < τ_tol := lt_min hη_t_pos (div_pos hε (by positivity))
  obtain ⟨δ_τ1, hδ_τ1_pos, hδ_τ1_prop⟩ := Metric.continuousAt_iff.mp hτ_contAt τ_tol hτ_tol_pos
  obtain ⟨δ_U, hδ_U_pos, hδ_U_sub⟩ := Metric.isOpen_iff.mp hdev.isOpen_U p_c hp_c
  let r_0 : ℝ := min (min δ_U δ_τ1) δ_q
  have hr_0_pos : 0 < r_0 := lt_min (lt_min hδ_U_pos hδ_τ1_pos) hδ_q_pos
  refine ⟨r_0, hr_0_pos,
    fun q hq => hδ_U_sub (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hq)
      (le_trans (min_le_left _ _) (min_le_left _ _)))),
    fun q hq s hs => ?_⟩
  have hq_dist0 : dist q p_c < r_0 := Metric.mem_ball.mp hq
  have hq_U : q ∈ U := hδ_U_sub (Metric.mem_ball.mpr
    (lt_of_lt_of_le hq_dist0 (le_trans (min_le_left _ _) (min_le_left _ _))))
  have hq_τ : |τ q - τ p_c| < τ_tol := by
    simpa [Real.dist_eq] using hδ_τ1_prop
      (lt_of_lt_of_le hq_dist0 (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hq_dist : dist q p_c < δ_q := lt_of_lt_of_le hq_dist0 (min_le_right _ _)
  obtain ⟨_, h0_Jq, hJq_conv, hcq0, hcq_deriv, _⟩ :=
    odeMaxTraj4_props hdev.isOpen_U hV_cd1 hq_U
  have hneg_Jq : (- τ q) ∈ odeMaxDomain4 V_norm U q :=
    (mem_odeMaxDomain_neg_tau_and_hit_slice hdev.isOpen_U hdev.contDiff_g4 hdev.vacuum.lorentzian
      hdev.contDiff_τ hdev.timelike_dτ hdev.zero_set_τ hdev.cauchy_slice hq_U).1
  let c_q : ℝ → SpacetimePt4 := odeMaxTraj4 V_norm U q
  let a_q : ℝ := min 0 (- τ q)
  let b_q : ℝ := max 0 (- τ q)
  have haq_Jq : a_q ∈ odeMaxDomain4 V_norm U q := by
    dsimp [a_q]; rcases min_cases 0 (- τ q) with ⟨h, _⟩ | ⟨h, _⟩ <;> rwa [h]
  have hbq_Jq : b_q ∈ odeMaxDomain4 V_norm U q := by
    dsimp [b_q]; rcases max_cases 0 (- τ q) with ⟨h, _⟩ | ⟨h, _⟩ <;> rwa [h]
  have hIq_Jq : Icc a_q b_q ⊆ odeMaxDomain4 V_norm U q :=
    hJq_conv.ordConnected.out haq_Jq hbq_Jq
  have hτ_diff_η : |τ q - τ p_c| < η_t := lt_of_lt_of_le hq_τ (min_le_left _ _)
  have hIq_AB : Icc a_q b_q ⊆ Icc A_t B_t := by
    intro t ht
    have h1 := (abs_lt.mp hτ_diff_η).1
    have h2 := (abs_lt.mp hτ_diff_η).2
    have ha0_le0 : a_0 ≤ 0 := min_le_left _ _
    have ha0_le_neg : a_0 ≤ - τ p_c := min_le_right _ _
    have h0_le_b0 : 0 ≤ b_0 := le_max_left _ _
    have hneg_le_b0 : - τ p_c ≤ b_0 := le_max_right _ _
    have haq_ge : A_t ≤ a_q := by
      dsimp [A_t, a_q]; exact le_min (by linarith) (by linarith)
    have hbq_le : b_q ≤ B_t := by
      dsimp [B_t, b_q]; exact max_le (by linarith) (by linarith)
    exact ⟨le_trans haq_ge ht.1, le_trans ht.2 hbq_le⟩
  have hcq_cont : ContinuousOn c_q (Icc a_q b_q) :=
    fun t ht => (hcq_deriv t (hIq_Jq ht)).2.continuousAt.continuousWithinAt
  have h0_iq : (0 : ℝ) ∈ Icc a_q b_q := ⟨min_le_left _ _, le_max_left _ _⟩
  have htraj_close : ∀ t ∈ Icc a_q b_q, dist (c_q t) (c_c t) < ε_1 := by
    by_contra hnot
    simp only [not_forall, exists_prop, not_lt] at hnot
    rcases hnot with ⟨t_bad, ht_bad_mem, ht_bad_ge⟩
    let d_fn : ℝ → ℝ := fun t => dist (c_q t) (c_c t)
    have hd_cont : ContinuousOn d_fn (Icc a_q b_q) :=
      continuous_dist.comp_continuousOn (hcq_cont.prodMk (hcc_cont.mono hIq_AB))
    let S_bad : Set ℝ := {t ∈ Icc a_q b_q | ε_1 ≤ d_fn t}
    have hS_ne : S_bad.Nonempty := ⟨t_bad, ht_bad_mem, ht_bad_ge⟩
    have hS_cpt : IsCompact S_bad := by
      have hclosed : IsClosed S_bad := by
        have h1 : S_bad = (Icc a_q b_q) ∩ {t | ε_1 ≤ dist (c_q (max a_q (min b_q t))) (c_c (max a_q (min b_q t)))} := by
          ext t
          refine ⟨fun ⟨ht, hge⟩ => ⟨ht, ?_⟩, fun ⟨ht, hge⟩ => ⟨ht, ?_⟩⟩
          · change ε_1 ≤ dist (c_q (max a_q (min b_q t))) (c_c (max a_q (min b_q t)))
            rwa [min_eq_right ht.2, max_eq_right ht.1]
          · change ε_1 ≤ dist (c_q (max a_q (min b_q t))) (c_c (max a_q (min b_q t))) at hge
            rwa [min_eq_right ht.2, max_eq_right ht.1] at hge
        rw [h1]
        have hclamp_iq : ∀ t : ℝ, max a_q (min b_q t) ∈ Icc a_q b_q := fun t => by
          have hab : a_q ≤ b_q := le_trans (min_le_left _ _) (le_max_left _ _)
          exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
        have hclamp_cont : Continuous (fun t : ℝ => max a_q (min b_q t)) :=
          continuous_const.max (continuous_const.min continuous_id)
        have hd_glob : Continuous (fun t : ℝ => d_fn (max a_q (min b_q t))) :=
          hd_cont.comp_continuous hclamp_cont hclamp_iq
        exact isClosed_Icc.inter (isClosed_le continuous_const hd_glob)
      exact isCompact_Icc.of_isClosed_subset hclosed Set.inter_subset_left
    obtain ⟨t_star, ht_star_S, ht_star_min⟩ :=
      hS_cpt.exists_isMinOn hS_ne continuous_abs.continuousOn
    have hd0_lt : d_fn 0 < ε_1 := by
      dsimp [d_fn, c_q, c_c]
      rw [hcq0, hcc0]
      calc dist q p_c < δ_q := hq_dist
        _ ≤ δ_q * E_lip := le_mul_of_one_le_right (le_of_lt hδ_q_pos) hE_lip_ge1
        _ = ε_1 / 2 := by dsimp [δ_q]; field_simp
        _ < ε_1 := half_lt_self hε_1_pos
    have ht_star_ne0 : t_star ≠ 0 := by
      intro h0; rw [h0] at ht_star_S; exact not_le_of_gt hd0_lt ht_star_S.2
    let A_s : ℝ := min 0 t_star
    let B_s : ℝ := max 0 t_star
    have hIs_iq : Icc A_s B_s ⊆ Icc a_q b_q :=
      (convex_Icc a_q b_q).ordConnected.out
        (by dsimp [A_s]; rcases min_cases 0 t_star with ⟨h, _⟩ | ⟨h, _⟩ <;> [rw [h]; rw [h]] <;> [exact h0_iq; exact ht_star_S.1])
        (by dsimp [B_s]; rcases max_cases 0 t_star with ⟨h, _⟩ | ⟨h, _⟩ <;> [rw [h]; rw [h]] <;> [exact h0_iq; exact ht_star_S.1])
    have hd_le_on_Is : ∀ u ∈ Icc A_s B_s, d_fn u ≤ ε_1 := by
      intro u hu
      by_cases hueq : u = t_star
      · rw [hueq]
        have hlim : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * t_star) atTop (nhds t_star) := by
          have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
            have hb := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
              (tendsto_add_atTop_nat 1)
            refine hb.congr fun n => ?_
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
            ring
          have hconst1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
          have hconst_t : Tendsto (fun _ : ℕ => t_star) atTop (nhds t_star) := tendsto_const_nhds
          simpa only [sub_zero, one_mul] using (hconst1.sub h1).mul hconst_t
        have hmem_Is : ∀ n : ℕ, (1 - 1 / ((n : ℝ) + 2)) * t_star ∈ Icc A_s B_s := fun n => by
          have hc_in : 1 - 1 / ((n : ℝ) + 2) ∈ Icc (0 : ℝ) 1 := by
            have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
            exact ⟨by rw [sub_nonneg, div_le_one hpos]; linarith [Nat.cast_nonneg (α := ℝ) n],
                   by linarith [div_pos zero_lt_one hpos]⟩
          rcases lt_trichotomy t_star 0 with hlt | h0 | hgt
          · simp only [A_s, B_s, min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]
            exact ⟨by nlinarith [hc_in.2], by nlinarith [hc_in.1]⟩
          · exact (ht_star_ne0 h0).elim
          · simp only [A_s, B_s, min_eq_left (le_of_lt hgt), max_eq_right (le_of_lt hgt)]
            exact ⟨by nlinarith [hc_in.1], by nlinarith [hc_in.2]⟩
        have hle_seq : ∀ n : ℕ, d_fn ((1 - 1 / ((n : ℝ) + 2)) * t_star) ≤ ε_1 := fun n => by
          by_contra hgt_n
          rw [not_le] at hgt_n
          have hmem_S : (1 - 1 / ((n : ℝ) + 2)) * t_star ∈ S_bad :=
            ⟨hIs_iq (hmem_Is n), le_of_lt hgt_n⟩
          have hmin_le : |t_star| ≤ |(1 - 1 / ((n : ℝ) + 2)) * t_star| := ht_star_min hmem_S
          have hpos_c : 0 < 1 - 1 / ((n : ℝ) + 2) := by
            have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
            rw [sub_pos, div_lt_one hpos]; linarith [Nat.cast_nonneg (α := ℝ) n]
          have hlt_one : 1 - 1 / ((n : ℝ) + 2) < 1 := by
            have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
            linarith [div_pos zero_lt_one hpos]
          rw [abs_mul, abs_of_pos hpos_c] at hmin_le
          have hts_pos : 0 < |t_star| := abs_pos.mpr ht_star_ne0
          nlinarith
        have hlim_d : Tendsto (fun n : ℕ => d_fn ((1 - 1 / ((n : ℝ) + 2)) * t_star))
            atTop (nhds (d_fn t_star)) :=
          (hd_cont.continuousWithinAt ht_star_S.1).tendsto.comp
            (tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun n => hIs_iq (hmem_Is n)⟩)
        exact le_of_tendsto' hlim_d hle_seq
      · have habs_lt : |u| < |t_star| := by
          rcases lt_trichotomy t_star 0 with hlt | h0 | hgt
          · simp only [A_s, B_s, min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)] at hu
            rw [abs_of_nonpos hu.2, abs_of_neg hlt]
            have : t_star < u := lt_of_le_of_ne hu.1 (Ne.symm hueq)
            linarith
          · exact (ht_star_ne0 h0).elim
          · simp only [A_s, B_s, min_eq_left (le_of_lt hgt), max_eq_right (le_of_lt hgt)] at hu
            rw [abs_of_nonneg hu.1, abs_of_pos hgt]
            exact lt_of_le_of_ne hu.2 hueq
        by_contra hge
        rw [not_le] at hge
        have hu_S : u ∈ S_bad := ⟨hIs_iq hu, le_of_lt hge⟩
        exact not_le_of_gt habs_lt (ht_star_min hu_S)
    have h0_Is : (0 : ℝ) ∈ Icc A_s B_s := ⟨min_le_left _ _, le_max_left _ _⟩
    have ht_star_Is : t_star ∈ Icc A_s B_s := ⟨min_le_right _ _, le_max_right _ _⟩
    have hgr := ode_dist_le_on_Icc4 (δ := δ_q) hlip h0_Is
      (fun u hu => (hcq_deriv u (hIq_Jq (hIs_iq hu))).2.hasDerivWithinAt)
      (fun u hu => ⟨c_c u, ⟨u, hIq_AB (hIs_iq hu), rfl⟩,
        le_trans (hd_le_on_Is u hu) hε_1_le_rk⟩)
      (fun u hu => (hcc_deriv u (hAB_Jc (hIq_AB (hIs_iq hu)))).2.hasDerivWithinAt)
      (fun u hu => ⟨c_c u, ⟨u, hIq_AB (hIs_iq hu), rfl⟩, by rw [dist_self]; exact le_of_lt hr_k_pos⟩)
      (by rw [hcq0, hcc0]; exact le_of_lt hq_dist)
      t_star ht_star_Is
    have habs_le : |t_star - 0| ≤ B_t - A_t := by
      rw [sub_zero]
      have hts_AB : t_star ∈ Icc A_t B_t := hIq_AB ht_star_S.1
      have h0_AB : (0 : ℝ) ∈ Icc A_t B_t := hIq_AB h0_iq
      rw [abs_le]
      exact ⟨by linarith [hts_AB.1, h0_AB.2], by linarith [hts_AB.2, h0_AB.1]⟩
    have hexp_le : Real.exp ((K_lip : ℝ) * |t_star - 0|) ≤ E_lip :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs_le K_lip.coe_nonneg)
    have hlt_ε1 : d_fn t_star < ε_1 := by
      calc d_fn t_star ≤ δ_q * Real.exp ((K_lip : ℝ) * |t_star - 0|) := hgr
        _ ≤ δ_q * E_lip := mul_le_mul_of_nonneg_left hexp_le (le_of_lt hδ_q_pos)
        _ = ε_1 / 2 := by dsimp [δ_q]; field_simp
        _ < ε_1 := half_lt_self hε_1_pos
    exact not_lt_of_ge ht_star_S.2 hlt_ε1
  -- Evaluate at `t_q = (s - 1) * τ q` and `t_c = (s - 1) * τ p_c`
  dsimp [globalRayClamp4]
  rw [clamp01_eq_self hs]
  let t_q : ℝ := (s - 1) * τ q
  let t_c : ℝ := (s - 1) * τ p_c
  have htq_iq : t_q ∈ Icc a_q b_q := by
    have hconv_eq : t_q = (1 - s) * (- τ q) + s * 0 := by dsimp [t_q]; ring
    rw [hconv_eq]
    exact (convex_Icc a_q b_q) ⟨min_le_right _ _, le_max_right _ _⟩ h0_iq
      (by linarith [hs.2]) hs.1 (by ring)
  have htc_AB : t_c ∈ Icc A_t B_t := by
    have h0_AB : (0 : ℝ) ∈ Icc A_t B_t := hIq_AB h0_iq
    have hneg_AB : (- τ p_c) ∈ Icc A_t B_t :=
      ⟨by dsimp [A_t]; linarith [min_le_right (0 : ℝ) (- τ p_c)],
       by dsimp [B_t]; linarith [le_max_right (0 : ℝ) (- τ p_c)]⟩
    have hconv_eq : t_c = (1 - s) * (- τ p_c) + s * 0 := by dsimp [t_c]; ring
    rw [hconv_eq]
    exact (convex_Icc A_t B_t) hneg_AB h0_AB (by linarith [hs.2]) hs.1 (by ring)
  have hcc_lip : dist (c_c t_q) (c_c t_c) ≤ M_V * |t_q - t_c| := by
    rw [dist_eq_norm]
    have hbd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := c_c) (f' := fun t => V_norm (c_c t)) (s := Icc A_t B_t) (C := M_V)
      (fun t ht => (hcc_deriv t (hAB_Jc ht)).2.hasDerivWithinAt)
      (fun t ht => hV_bd (c_c t) ⟨c_c t, ⟨t, ht, rfl⟩, by rw [dist_self]; exact le_of_lt hr_k_pos⟩)
      (convex_Icc A_t B_t) htc_AB (hIq_AB htq_iq)
    simpa [Real.norm_eq_abs] using hbd
  have hdiff_t : |t_q - t_c| ≤ |τ q - τ p_c| := by
    have heq : t_q - t_c = (s - 1) * (τ q - τ p_c) := by dsimp [t_q, t_c]; ring
    rw [heq, abs_mul, show |s - 1| = 1 - s from by rw [← abs_neg, neg_sub]; exact abs_of_nonneg (by linarith [hs.2])]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hs.1])
  have hτ_mv : |τ q - τ p_c| < ε_target / (2 * M_V) := lt_of_lt_of_le hq_τ (min_le_right _ _)
  have h2_lt : dist (c_c t_q) (c_c t_c) < ε_target / 2 := by
    calc dist (c_c t_q) (c_c t_c) ≤ M_V * |t_q - t_c| := hcc_lip
      _ ≤ M_V * |τ q - τ p_c| := mul_le_mul_of_nonneg_left hdiff_t (le_of_lt hM_V_pos)
      _ < M_V * (ε_target / (2 * M_V)) := mul_lt_mul_of_pos_left hτ_mv hM_V_pos
      _ = ε_target / 2 := by field_simp
  calc dist (c_q t_q) (c_c t_c)
      ≤ dist (c_q t_q) (c_c t_q) + dist (c_c t_q) (c_c t_c) := dist_triangle _ _ _
    _ < ε_1 + ε_target / 2 := add_lt_add (htraj_close t_q htq_iq) h2_lt
    _ ≤ ε_target / 2 + ε_target / 2 := add_le_add hε_1_le_half le_rfl
    _ = ε_target := add_halves ε_target
/-- Global `C²` smoothness, parallel-transport identity, Jacobian formula, metric pullback,
slice extension, and future time-orientation of `(globalFlatFrame4, globalFlatMap4)` on `U`. -/
private lemma globalFlatFrameMap4_props
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => k0 x i j))
    (hvac : SatisfiesVacuumConstraints3 g0 k0 Set.univ)
    {ιM : Vec3 → SpacetimePt4} {nM : Vec3 → Fin 4 → ℝ}
    (hindM : InducesCauchyData4 minkowskiMetric4 Set.univ (fun _ => ![1, 0, 0, 0]) ιM nM g0 k0)
    {U : Set SpacetimePt4} {g4 : Sym2Field4} {τ : SpacetimePt4 → ℝ}
    {ι : Vec3 → SpacetimePt4} {n0 : Vec3 → Fin 4 → ℝ}
    (hdev : IsGloballyHyperbolicVacuumDevelopment4 g0 k0 U g4 τ ι n0) :
    let F := globalFlatFrame4 ιM nM hdev
    let Ψ := globalFlatMap4 ιM nM hdev
    (∀ p ∈ U, ∀ ρ σ α β : Fin 4, riemann4 g4 p ρ σ α β = 0) ∧
    (∀ x : Vec3, F (ι x) = initialSliceIsoFrame4 ιM nM ι n0 x) ∧
    (∀ x : Vec3, Ψ (ι x) = ιM x) ∧
    (∀ μ α : Fin 4, ContDiffOn ℝ 2 (fun q => F q μ α) U) ∧
    (∀ p ∈ U, ∀ μ α β : Fin 4,
      pderivE4 β (fun q => F q μ α) p =
        ∑ ρ : Fin 4, F p μ ρ * christoffel4 g4 p ρ β α) ∧
    ContDiffOn ℝ 2 Ψ U ∧
    (∀ p ∈ U, ∀ μ α : Fin 4, pderivE4 α (fun q => Ψ q μ) p = F p μ α) ∧
    (∀ p ∈ U, (F p)ᵀ * minkowskiMetric4 0 * F p = g4 p) ∧
    (∀ p ∈ U,
      0 < ∑ α : Fin 4, F p 0 α * (- ∑ ν : Fin 4, (g4 p)⁻¹ α ν * pderivE4 ν τ p)) := by
  intro F Ψ
  have hg0 : IsRiemannianMetric3 g0 Set.univ := hvac.riemannian
  have hlor : IsLorentzianMetric4 g4 U := hdev.vacuum.lorentzian
  have hR_zero : ∀ p ∈ U, ∀ ρ σ α β : Fin 4, riemann4 g4 p ρ σ α β = 0 :=
    riemann4_eq_zero_of_globallyHyperbolicVacuum hg_smooth hk_smooth hg0 hindM hdev
  let F₀ := initialSliceIsoFrame4 ιM nM ι n0
  let V_norm := normalizedTimeVec4 g4 τ
  have hV_cd1 : ContDiffOn ℝ 1 V_norm U :=
    (normalizedTimeVec4_props hdev.isOpen_U hdev.contDiff_g4 hlor
      hdev.contDiff_τ hdev.timelike_dτ).1.of_le (by decide)
  obtain ⟨hF₀_cd2, hF₀_gram, _, hF₀_tang, hF₀_fut, hF₀_pd⟩ :=
    initialSliceIsoFrame4_props hg0 hindM hdev.isOpen_U hdev.contDiff_g4 hlor
      hdev.timelike_dτ hdev.induces_initial_data
  have hΓ2 := (contDiffOn_christoffel4_and_riemann4 hdev.isOpen_U hdev.contDiff_g4 hlor).1
  -- Basic ray properties for any `q ∈ U`
  have hray_props : ∀ q ∈ U,
      let γ_q := globalRayClamp4 g4 U τ q
      γ_q 0 = ι (globalSliceFootpoint4 hdev q) ∧
      γ_q 1 = q ∧
      Continuous γ_q ∧
      (∀ s : ℝ, γ_q s ∈ U) ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt γ_q (τ q • V_norm (γ_q s)) (Icc (0 : ℝ) 1) s) := by
    intro q hq γ_q
    obtain ⟨_, h0_Jq, hJq_conv, hcq0, hcq_deriv, _⟩ :=
      odeMaxTraj4_props hdev.isOpen_U hV_cd1 hq
    have hneg_Jq : (- τ q) ∈ odeMaxDomain4 V_norm U q :=
      (mem_odeMaxDomain_neg_tau_and_hit_slice hdev.isOpen_U hdev.contDiff_g4 hlor
        hdev.contDiff_τ hdev.timelike_dτ hdev.zero_set_τ hdev.cauchy_slice hq).1
    have hdom_mem : ∀ u ∈ Icc (0 : ℝ) 1, (u - 1) * τ q ∈ odeMaxDomain4 V_norm U q := fun u hu => by
      have heq : (u - 1) * τ q = (1 - u) • (- τ q) + u • (0 : ℝ) := by simp; ring
      rw [heq]
      exact hJq_conv hneg_Jq h0_Jq (by linarith [hu.2]) hu.1 (by ring)
    have hγ0 : γ_q 0 = ι (globalSliceFootpoint4 hdev q) := by
      dsimp [γ_q, globalRayClamp4]
      rw [clamp01_eq_self ⟨le_rfl, zero_le_one⟩, show (0 - 1) * τ q = - τ q by ring,
        globalSliceFootpoint4_spec hdev hq]
    have hγ1 : γ_q 1 = q := by
      dsimp [γ_q, globalRayClamp4]
      rw [clamp01_eq_self ⟨zero_le_one, le_rfl⟩, sub_self, zero_mul, hcq0]
    have hγ_U : ∀ s : ℝ, γ_q s ∈ U := fun s =>
      (hcq_deriv _ (hdom_mem (clamp01 s) (clamp01_mem_Icc s))).1
    have hlin_cont : Continuous (fun u : ℝ => (u - 1) * τ q) :=
      (continuous_id.sub continuous_const).mul continuous_const
    have hcq_contOn_dom : ContinuousOn (odeMaxTraj4 V_norm U q) (odeMaxDomain4 V_norm U q) :=
      fun t ht => (hcq_deriv t ht).2.continuousAt.continuousWithinAt
    have hcq_contOn : ContinuousOn (fun u : ℝ => odeMaxTraj4 V_norm U q ((u - 1) * τ q))
        (Icc (0 : ℝ) 1) :=
      hcq_contOn_dom.comp hlin_cont.continuousOn hdom_mem
    have hγ_cont : Continuous γ_q :=
      hcq_contOn.comp_continuous continuous_clamp01 clamp01_mem_Icc
    have hγ_d : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt γ_q (τ q • V_norm (γ_q s)) (Icc (0 : ℝ) 1) s := by
      intro s hs
      have h1 := (hcq_deriv ((s - 1) * τ q) (hdom_mem s hs)).2
      have h2 : HasDerivAt (fun u : ℝ => (u - 1) * τ q) (τ q) s :=
        (((hasDerivAt_id s).sub (hasDerivAt_const s 1)).mul_const (τ q)).congr_deriv (by ring)
      have h3 := (h1.scomp s h2).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
      have heq_on : ∀ u ∈ Icc (0 : ℝ) 1,
          γ_q u = odeMaxTraj4 V_norm U q ((u - 1) * τ q) := fun u hu => by
        dsimp [γ_q, globalRayClamp4]; rw [clamp01_eq_self hu]
      exact (h3.congr heq_on (heq_on s hs)).congr_deriv (by rw [heq_on s hs])
    exact ⟨hγ0, hγ1, hγ_cont, hγ_U, hγ_d⟩
  -- ODE properties of `globalFlatRow4` for any `q ∈ U`
  have hrow_props : ∀ q ∈ U, ∀ μ : Fin 4,
      let Y := globalFlatRow4 ιM nM hdev q μ
      Continuous Y ∧
      Y 0 = (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun α => F₀ (globalSliceFootpoint4 hdev q) μ α) ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt Y
          (matrixToCLM4 (Matrix.of fun ρ α =>
            ∑ β : Fin 4, christoffel4 g4 (globalRayClamp4 g4 U τ q s) ρ β α *
              (τ q * V_norm (globalRayClamp4 g4 U τ q s) β)) (Y s))
          (Icc (0 : ℝ) 1) s) := by
    intro q hq μ Y
    obtain ⟨_, _, hγ_cont, hγ_U, _⟩ := hray_props q hq
    let A_s : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s =>
      Matrix.of fun ρ α =>
        ∑ β : Fin 4, christoffel4 g4 (globalRayClamp4 g4 U τ q s) ρ β α *
          (τ q * V_norm (globalRayClamp4 g4 U τ q s) β)
    have hA_entry_cont : ∀ ρ α : Fin 4, Continuous (fun s => A_s s ρ α) := fun ρ α => by
      dsimp [A_s]
      refine continuous_finsetSum Finset.univ fun β _ => ?_
      have h1 : Continuous (fun s => christoffel4 g4 (globalRayClamp4 g4 U τ q s) ρ β α) :=
        (hΓ2 ρ β α).continuousOn.comp_continuous hγ_cont hγ_U
      have h2 : Continuous (fun s => V_norm (globalRayClamp4 g4 U τ q s) β) :=
        ((EuclideanSpace.proj β : SpacetimePt4 →L[ℝ] ℝ).continuous.comp_continuousOn
          hV_cd1.continuousOn).comp_continuous hγ_cont hγ_U
      exact h1.mul (continuous_const.mul h2)
    have hL_cont : Continuous (fun py : ℝ × SpacetimePt4 => matrixToCLM4 (A_s py.1) py.2) := by
      have h_eq : (fun py : ℝ × SpacetimePt4 => matrixToCLM4 (A_s py.1) py.2) =
          fun py => ∑ α : Fin 4, (∑ ρ : Fin 4, py.2 ρ * A_s py.1 ρ α) • basisE4 α := rfl
      rw [h_eq]
      refine continuous_finsetSum Finset.univ fun α _ => ?_
      have hsc : Continuous fun py : ℝ × SpacetimePt4 => ∑ ρ : Fin 4, py.2 ρ * A_s py.1 ρ α :=
        continuous_finsetSum Finset.univ fun ρ _ =>
          (((EuclideanSpace.proj ρ : SpacetimePt4 →L[ℝ] ℝ).continuous.comp continuous_snd).mul
            ((hA_entry_cont ρ α).comp continuous_fst))
      exact hsc.smul continuous_const
    have hA_sum_cont : ContinuousOn (fun s : ℝ => ∑ ρ : Fin 4, ∑ α : Fin 4, |A_s s ρ α|)
        (Icc (0 : ℝ) 1) :=
      (continuous_finsetSum Finset.univ fun ρ _ =>
        continuous_finsetSum Finset.univ fun α _ => (hA_entry_cont ρ α).abs).continuousOn
    obtain ⟨M_0, hM_0⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_sum_cont
    let M_A : ℝ := max M_0 0
    have hM_A_nn : 0 ≤ M_A := le_max_right _ _
    have hL_bd : ∀ s ∈ Icc (0 : ℝ) 1, ‖matrixToCLM4 (A_s s)‖ ≤ M_A := fun s hs => by
      refine le_trans (norm_matrixToCLM4_le _) ?_
      have hm := hM_0 s hs
      rw [Real.norm_eq_abs] at hm
      exact le_trans (le_trans (le_abs_self _) hm) (le_max_left _ _)
    obtain ⟨hY_c, hY0, _, hY_d⟩ := solveLinearODE4_props hL_cont hM_A_nn hL_bd
      ((WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun α => F₀ (globalSliceFootpoint4 hdev q) μ α))
    exact ⟨hY_c, hY0, hY_d⟩
  -- Values on `Set.range ι`
  have hF_slice : ∀ x : Vec3, F (ι x) = F₀ x := by
    intro x
    have hιx_mem : ι x ∈ {q ∈ U | τ q = 0} := hdev.zero_set_τ.symm ▸ ⟨x, rfl⟩
    have hιx_U : ι x ∈ U := hιx_mem.1
    have hτ0 : τ (ι x) = 0 := hιx_mem.2
    have hx0 : globalSliceFootpoint4 hdev (ι x) = x := globalSliceFootpoint4_on_slice hdev x
    ext μ α
    obtain ⟨hY_c, hY0, hY_d⟩ := hrow_props (ι x) hιx_U μ
    have hY_const : ∀ s ∈ Icc (0 : ℝ) 1, globalFlatRow4 ιM nM hdev (ι x) μ s α = F₀ x μ α := by
      have hd0 : ∀ s ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun t => globalFlatRow4 ιM nM hdev (ι x) μ t α) 0 (Icc (0 : ℝ) 1) s := by
        intro s hs
        let pr : SpacetimePt4 →L[ℝ] ℝ := EuclideanSpace.proj α
        have h1 := pr.hasFDerivAt.comp_hasDerivWithinAt s (hY_d s hs)
        refine h1.congr_deriv ?_
        change matrixToCLM4 _ _ α = 0
        rw [matrixToCLM4_apply]
        simp [hτ0]
      intro s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · have hc := congrArg (fun v : SpacetimePt4 => v α) hY0
        simpa [hx0] using hc
      · obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope
          (fun t => globalFlatRow4 ιM nM hdev (ι x) μ t α) hs_pos
          (fun t ht => (hd0 t ⟨ht.1, le_trans ht.2 hs.2⟩).continuousWithinAt.mono
            (Icc_subset_Icc_right hs.2))
          (fun t ht => ((hd0 t ⟨le_of_lt ht.1, le_trans (le_of_lt ht.2) hs.2⟩).hasDerivAt
            (Icc_mem_nhds ht.1 (lt_of_lt_of_le ht.2 hs.2))).differentiableAt.differentiableWithinAt)
        have hcd0 : deriv (fun t => globalFlatRow4 ιM nM hdev (ι x) μ t α) c = 0 :=
          ((hd0 c ⟨le_of_lt hc.1, le_trans (le_of_lt hc.2) hs.2⟩).hasDerivAt
            (Icc_mem_nhds hc.1 (lt_of_lt_of_le hc.2 hs.2))).deriv
        rw [hcd0, sub_zero] at hc_eq
        have hsub : globalFlatRow4 ιM nM hdev (ι x) μ s α -
            globalFlatRow4 ιM nM hdev (ι x) μ 0 α = 0 := by
          have := congrArg (· * s) hc_eq.symm
          dsimp only at this
          rwa [div_mul_cancel₀ _ (ne_of_gt hs_pos), zero_mul] at this
        have hc0 := congrArg (fun v : SpacetimePt4 => v α) hY0
        rw [hx0] at hc0
        change globalFlatRow4 ιM nM hdev (ι x) μ 0 α = F₀ x μ α at hc0
        linarith
    exact hY_const 1 ⟨zero_le_one, le_rfl⟩
  have hΨ_slice : ∀ x : Vec3, Ψ (ι x) = ιM x := by
    intro x
    have hιx_mem : ι x ∈ {q ∈ U | τ q = 0} := hdev.zero_set_τ.symm ▸ ⟨x, rfl⟩
    have hτ0 : τ (ι x) = 0 := hιx_mem.2
    dsimp [Ψ, globalFlatMap4]
    rw [globalSliceFootpoint4_on_slice hdev x]
    simp [hτ0]
  -- Core local ball-chain agreement around EVERY `p_c ∈ U`
  have hlocal_ball_agree : ∀ p_c ∈ U,
      ∃ (r_0 r_t : ℝ) (F_loc : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ)
        (Ψ_loc : SpacetimePt4 → SpacetimePt4),
        0 < r_0 ∧ 0 < r_t ∧
        r_0 ≤ r_t ∧
        Metric.closedBall p_c r_t ⊆ U ∧
        (∀ μ α : Fin 4, ContDiffOn ℝ 2 (fun q => F_loc q μ α) (Metric.ball p_c r_t)) ∧
        (∀ q ∈ Metric.ball p_c r_t, ∀ μ α β : Fin 4,
          pderivE4 β (fun z => F_loc z μ α) q =
            ∑ ρ : Fin 4, F_loc q μ ρ * christoffel4 g4 q ρ β α) ∧
        ContDiffOn ℝ 2 Ψ_loc (Metric.ball p_c r_t) ∧
        (∀ q ∈ Metric.ball p_c r_t, ∀ μ α : Fin 4,
          pderivE4 α (fun z => Ψ_loc z μ) q = F_loc q μ α) ∧
        (∀ q ∈ Metric.ball p_c r_t,
          (F_loc q)ᵀ * minkowskiMetric4 0 * F_loc q = g4 q) ∧
        (∀ q ∈ Metric.ball p_c r_0, F q = F_loc q ∧ Ψ q = Ψ_loc q) := by
    intro p_c hp_c
    obtain ⟨hγc0, hγc1, hγc_cont, hγc_U, _⟩ := hray_props p_c hp_c
    let γ_c := globalRayClamp4 g4 U τ p_c
    let x_star : Vec3 := globalSliceFootpoint4 hdev p_c
    let K_ray : Set SpacetimePt4 := γ_c '' Icc (0 : ℝ) 1
    have hK_ray_cpt : IsCompact K_ray := isCompact_Icc.image hγc_cont
    have hK_ray_U : K_ray ⊆ U := by rintro z ⟨s, _, rfl⟩; exact hγc_U s
    obtain ⟨r_t, hr_t_pos, _, _, hthick2_U⟩ :=
      exists_compact_thickening_subset_open4 hdev.isOpen_U hK_ray_cpt hK_ray_U
    have hray_cball_U : ∀ s ∈ Icc (0 : ℝ) 1, Metric.closedBall (γ_c s) r_t ⊆ U :=
      fun s hs z hz => hthick2_U ⟨γ_c s, ⟨s, hs, rfl⟩, le_trans hz (by linarith)⟩
    have hunif := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
      (hγc_cont.continuousOn (s := Icc (0 : ℝ) 1))
    obtain ⟨δ_s, hδ_s_pos, hδ_s_prop⟩ :=
      Metric.uniformContinuousOn_iff.mp hunif (r_t / 3) (by positivity)
    let N : ℕ := Nat.ceil (1 / δ_s) + 1
    have hN_pos : 0 < N := Nat.succ_pos _
    have hN_pos_R : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hstep_lt : (1 : ℝ) / (N : ℝ) < δ_s := by
      rw [div_lt_iff₀ hN_pos_R]
      have h1 : 1 / δ_s ≤ (Nat.ceil (1 / δ_s) : ℝ) := Nat.le_ceil _
      have h2 : 1 ≤ δ_s * (Nat.ceil (1 / δ_s) : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1 (le_of_lt hδ_s_pos)
        rwa [mul_one_div_cancel (ne_of_gt hδ_s_pos)] at this
      dsimp [N]; push_cast; linarith
    let s_pt : ℕ → ℝ := fun k => (k : ℝ) / (N : ℝ)
    let c_pt : ℕ → SpacetimePt4 := fun k => γ_c (s_pt k)
    have hs_mem : ∀ k ≤ N, s_pt k ∈ Icc (0 : ℝ) 1 := fun k hk =>
      ⟨div_nonneg (Nat.cast_nonneg k) (le_of_lt hN_pos_R),
       (div_le_one hN_pos_R).mpr (Nat.cast_le.mpr hk)⟩
    have hc0_eq : c_pt 0 = ι x_star := by
      dsimp [c_pt, s_pt, γ_c, x_star]; rw [Nat.cast_zero, zero_div]; exact hγc0
    have hcN_eq : c_pt N = p_c := by
      dsimp [c_pt, s_pt, γ_c]; rw [div_self (ne_of_gt hN_pos_R)]; exact hγc1
    have hcball_k : ∀ k ≤ N, Metric.closedBall (c_pt k) r_t ⊆ U :=
      fun k hk => hray_cball_U (s_pt k) (hs_mem k hk)
    let chain := ballChainFlatPair4 g4 c_pt (F₀ x_star) (ιM x_star)
    -- Induction proving `C²`, flat PDE, and metric pullback for every `(chain k)` (`k ≤ N`)
    have hchain_props : ∀ k ≤ N,
        let B_k := Metric.ball (c_pt k) r_t
        let F_k := (chain k).1
        let Ψ_k := (chain k).2
        (∀ μ α : Fin 4, ContDiffOn ℝ 2 (fun q => F_k q μ α) B_k) ∧
        (∀ q ∈ B_k, ∀ μ α β : Fin 4,
          pderivE4 β (fun z => F_k z μ α) q =
            ∑ ρ : Fin 4, F_k q μ ρ * christoffel4 g4 q ρ β α) ∧
        ContDiffOn ℝ 2 Ψ_k B_k ∧
        (∀ q ∈ B_k, ∀ μ α : Fin 4,
          pderivE4 α (fun z => Ψ_k z μ) q = F_k q μ α) ∧
        (∀ q ∈ B_k, (F_k q)ᵀ * minkowskiMetric4 0 * F_k q = g4 q) := by
      intro k
      induction k with
      | zero =>
          intro hk
          dsimp [chain, ballChainFlatPair4]
          obtain ⟨_, _, hF_cd, hF_pd, hΨ_cd, hΨ_pd, hgram⟩ :=
            convexBallFlatFrameMap4_props hdev.isOpen_U hdev.contDiff_g4 hlor hR_zero
              hr_t_pos (hcball_k 0 hk) (F₀ x_star) (ιM x_star)
          refine ⟨hF_cd, hF_pd, hΨ_cd, hΨ_pd, hgram ?_⟩
          rw [hc0_eq]; exact hF₀_gram x_star
      | succ k ih =>
          intro hk1
          have hk : k ≤ N := Nat.le_of_succ_le hk1
          have hk_lt : k < N := Nat.lt_of_succ_le hk1
          obtain ⟨_, _, _, _, hgram_prev⟩ := ih hk
          dsimp [chain, ballChainFlatPair4]
          obtain ⟨_, _, hF_cd, hF_pd, hΨ_cd, hΨ_pd, hgram⟩ :=
            convexBallFlatFrameMap4_props hdev.isOpen_U hdev.contDiff_g4 hlor hR_zero
              hr_t_pos (hcball_k (k + 1) hk1) ((chain k).1 (c_pt (k + 1))) ((chain k).2 (c_pt (k + 1)))
          have hc1_in_Bk : c_pt (k + 1) ∈ Metric.ball (c_pt k) r_t := by
            have hdiff : |s_pt (k + 1) - s_pt k| < δ_s := by
              have : s_pt (k + 1) - s_pt k = 1 / (N : ℝ) := by
                dsimp [s_pt]; push_cast; ring
              rw [this, abs_of_pos (div_pos zero_lt_one hN_pos_R)]
              exact hstep_lt
            have hd := hδ_s_prop (s_pt (k + 1)) (hs_mem (k + 1) hk1) (s_pt k) (hs_mem k hk) hdiff
            exact lt_trans hd (by linarith)
          exact ⟨hF_cd, hF_pd, hΨ_cd, hΨ_pd, hgram (hgram_prev (c_pt (k + 1)) hc1_in_Bk)⟩
    -- Overlap uniqueness on `B_k ∩ B_{k+1}` for every `k < N`
    have hchain_overlap : ∀ k < N,
        ∀ z ∈ Metric.ball (c_pt k) r_t ∩ Metric.ball (c_pt (k + 1)) r_t,
          (chain k).1 z = (chain (k + 1)).1 z ∧ (chain k).2 z = (chain (k + 1)).2 z := by
      intro k hk_lt z hz
      have hk : k ≤ N := le_of_lt hk_lt
      have hk1 : k + 1 ≤ N := hk_lt
      obtain ⟨hFk_cd, hFk_pd, hΨk_cd, hΨk_pd, _⟩ := hchain_props k hk
      obtain ⟨hFk1_cd, hFk1_pd, hΨk1_cd, hΨk1_pd, _⟩ := hchain_props (k + 1) hk1
      let W_ov : Set SpacetimePt4 := Metric.ball (c_pt k) r_t ∩ Metric.ball (c_pt (k + 1)) r_t
      have hW_open : IsOpen W_ov := Metric.isOpen_ball.inter Metric.isOpen_ball
      have hW_conv : Convex ℝ W_ov := (convex_ball _ _).inter (convex_ball _ _)
      have hW_U : W_ov ⊆ U := subset_trans Set.inter_subset_left
        (subset_trans Metric.ball_subset_closedBall (hcball_k k hk))
      have hc1_W : c_pt (k + 1) ∈ W_ov := by
        refine ⟨?_, Metric.mem_ball_self hr_t_pos⟩
        have hdiff : |s_pt (k + 1) - s_pt k| < δ_s := by
          have : s_pt (k + 1) - s_pt k = 1 / (N : ℝ) := by dsimp [s_pt]; push_cast; ring
          rw [this, abs_of_pos (div_pos zero_lt_one hN_pos_R)]
          exact hstep_lt
        exact lt_trans (hδ_s_prop _ (hs_mem (k + 1) hk1) _ (hs_mem k hk) hdiff) (by linarith)
      obtain ⟨hF_base, hΨ_base, _, _, _, _, _⟩ :=
        convexBallFlatFrameMap4_props hdev.isOpen_U hdev.contDiff_g4 hlor hR_zero
          hr_t_pos (hcball_k (k + 1) hk1) ((chain k).1 (c_pt (k + 1))) ((chain k).2 (c_pt (k + 1)))
      exact flatFrameMap_unique_on_convex4 hdev.isOpen_U hdev.contDiff_g4 hlor
        hW_open hW_conv hW_U
        (fun μ α => ((hFk_cd μ α).of_le (by norm_num)).mono Set.inter_subset_left)
        (fun μ α => ((hFk1_cd μ α).of_le (by norm_num)).mono Set.inter_subset_right)
        (fun w hw => hFk_pd w hw.1)
        (fun w hw => hFk1_pd w hw.2)
        ((hΨk_cd.of_le (by norm_num)).mono Set.inter_subset_left)
        ((hΨk1_cd.of_le (by norm_num)).mono Set.inter_subset_right)
        (fun w hw => hΨk_pd w hw.1)
        (fun w hw => hΨk1_pd w hw.2)
        hc1_W hF_base.symm hΨ_base.symm hz
    -- Slice agreement at `k = 0` (`c_pt 0 = ι x_star`)
    have hcball_xstar : Metric.closedBall (ι x_star) r_t ⊆ U := hc0_eq ▸ hcball_k 0 (Nat.zero_le N)
    obtain ⟨hF0_pc_x, hΨ0_pc_x, hF0_cd2_x, hF0_pd_x, hΨ0_cd2_x, hΨ0_pd_x, _⟩ :=
      convexBallFlatFrameMap4_props hdev.isOpen_U hdev.contDiff_g4 hlor hR_zero
        hr_t_pos hcball_xstar (F₀ x_star) (ιM x_star)
    obtain ⟨δ_x, hδ_x_pos, hslice_ag⟩ :=
      initial_slice_agrees_with_flatBall4 hindM.contDiff_ι hdev.isOpen_U hdev.contDiff_g4 hlor
        hdev.induces_initial_data.contDiff_ι hF₀_cd2 hF₀_tang hF₀_pd x_star hr_t_pos hcball_xstar
        hF0_pc_x hΨ0_pc_x hF0_cd2_x hF0_pd_x hΨ0_cd2_x hΨ0_pd_x
    obtain ⟨δ_p, hδ_p_pos, hpre_ag⟩ :=
      exists_slice_local_preimage_ball4 hg0 hdev.isOpen_U hlor hdev.contDiff_τ
        hdev.zero_set_τ hdev.inj_ι hdev.induces_initial_data x_star hδ_x_pos
    let ε_target : ℝ := min (r_t / 3) δ_p
    have hε_pos : 0 < ε_target := lt_min (by positivity) hδ_p_pos
    obtain ⟨r_00, hr_00_pos, hr_00_U, hray_close⟩ := exists_ball_ray_close4 hdev hp_c hε_pos
    let r_0 : ℝ := min r_00 (r_t / 2)
    have hr_0_pos : 0 < r_0 := lt_min hr_00_pos (half_pos hr_t_pos)
    have hr_0_le_rt : r_0 ≤ r_t := le_trans (min_le_right _ _) (by linarith)
    obtain ⟨hFN_cd, hFN_pd, hΨN_cd, hΨN_pd, hFN_gram⟩ := hchain_props N le_rfl
    rw [hcN_eq] at hFN_cd hFN_pd hΨN_cd hΨN_pd hFN_gram
    refine ⟨r_0, r_t, (chain N).1, (chain N).2, hr_0_pos, hr_t_pos, hr_0_le_rt,
      hcN_eq ▸ hcball_k N le_rfl, hFN_cd, hFN_pd, hΨN_cd, hΨN_pd, hFN_gram,
      fun q hq => ?_⟩
    have hq_00 : q ∈ Metric.ball p_c r_00 :=
      Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hq) (min_le_left _ _))
    have hq_U : q ∈ U := hr_00_U hq_00
    obtain ⟨hγq0, hγq1, hγq_cont, hγq_U, hγq_d⟩ := hray_props q hq_U
    let γ_q := globalRayClamp4 g4 U τ q
    let v_q : ℝ → SpacetimePt4 := fun s => τ q • V_norm (γ_q s)
    have hvq_cont : ContinuousOn v_q (Icc (0 : ℝ) 1) := by
      have hVc : Continuous fun s : ℝ => V_norm (γ_q s) :=
        hV_cd1.continuousOn.comp_continuous hγq_cont hγq_U
      exact ((continuous_const : Continuous fun _ : ℝ => τ q).smul hVc).continuousOn
    have hclose_s : ∀ s ∈ Icc (0 : ℝ) 1, dist (γ_q s) (γ_c s) < ε_target :=
      fun s hs => hray_close q hq_00 s hs
    -- Telescoping induction across `k = 0, ..., N`
    have htele : ∀ k ≤ N,
        γ_q (s_pt k) ∈ Metric.ball (c_pt k) r_t ∧
        (∀ μ α : Fin 4,
          globalFlatRow4 ιM nM hdev q μ (s_pt k) α = (chain k).1 (γ_q (s_pt k)) μ α) ∧
        (∀ μ : Fin 4,
          (chain k).2 (γ_q (s_pt k)) μ =
            ιM (globalSliceFootpoint4 hdev q) μ +
              ∫ s in (0 : ℝ)..(s_pt k),
                ∑ α : Fin 4, globalFlatRow4 ιM nM hdev q μ s α * v_q s α) := by
      intro k
      induction k with
      | zero =>
          intro _
          have hs0 : s_pt 0 = 0 := by dsimp [s_pt]; simp
          have hdist0 : dist (ι (globalSliceFootpoint4 hdev q)) (ι x_star) < δ_p := by
            have h1 := hclose_s 0 ⟨le_rfl, zero_le_one⟩
            dsimp [γ_q, γ_c, x_star] at h1
            rw [hγq0, hγc0] at h1
            exact lt_of_lt_of_le h1 (min_le_right _ _)
          have hx0_close : dist (globalSliceFootpoint4 hdev q) x_star < δ_x :=
            hpre_ag _ hdist0
          obtain ⟨hιq_B0, hF0_ag, hΨ0_ag⟩ := hslice_ag _ hx0_close
          dsimp only [chain, ballChainFlatPair4, γ_q]
          rw [hs0, hc0_eq, hγq0]
          refine ⟨hιq_B0, fun μ α => ?_, fun μ => ?_⟩
          · obtain ⟨_, hY0, _⟩ := hrow_props q hq_U μ
            have hc := congrArg (fun v : SpacetimePt4 => v α) hY0
            change globalFlatRow4 ιM nM hdev q μ 0 α =
              F₀ (globalSliceFootpoint4 hdev q) μ α at hc
            rw [hc]
            exact (congrFun (congrFun hF0_ag μ) α).symm
          · simp [hΨ0_ag]
      | succ k ih =>
          intro hk1
          have hk : k ≤ N := Nat.le_of_succ_le hk1
          have hk_lt : k < N := Nat.lt_of_succ_le hk1
          obtain ⟨_, hY_sk, hΨ_sk⟩ := ih hk
          obtain ⟨hFk_cd, hFk_pd, hΨk_cd, hΨk_pd, _⟩ := hchain_props k hk
          have hsk_le : s_pt k ≤ s_pt (k + 1) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) (le_of_lt hN_pos_R)
          have hγq_in_Bk : ∀ s ∈ Icc (s_pt k) (s_pt (k + 1)),
              γ_q s ∈ Metric.ball (c_pt k) r_t := by
            intro s hs
            have hs01 : s ∈ Icc (0 : ℝ) 1 :=
              ⟨le_trans (hs_mem k hk).1 hs.1, le_trans hs.2 (hs_mem (k + 1) hk1).2⟩
            have hd1 : dist (γ_q s) (γ_c s) < r_t / 3 :=
              lt_of_lt_of_le (hclose_s s hs01) (min_le_left _ _)
            have hdiff : |s - s_pt k| < δ_s := by
              rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
              have : s - s_pt k ≤ 1 / (N : ℝ) := by
                have hstep : s_pt (k + 1) - s_pt k = 1 / (N : ℝ) := by
                  dsimp [s_pt]; push_cast; ring
                linarith [hs.2]
              exact lt_of_le_of_lt this hstep_lt
            have hd2 : dist (γ_c s) (c_pt k) < r_t / 3 :=
              hδ_s_prop s hs01 (s_pt k) (hs_mem k hk) hdiff
            calc dist (γ_q s) (c_pt k)
                ≤ dist (γ_q s) (γ_c s) + dist (γ_c s) (c_pt k) := dist_triangle _ _ _
              _ < r_t / 3 + r_t / 3 := add_lt_add hd1 hd2
              _ < r_t := by linarith
          obtain ⟨hY_seg, hΨ_seg⟩ :=
            flatFrameMap_eval_along_curve4 hdev.isOpen_U hdev.contDiff_g4 hlor
              Metric.isOpen_ball
              (subset_trans Metric.ball_subset_closedBall (hcball_k k hk))
              (fun μ α => (hFk_cd μ α).of_le (by norm_num))
              hFk_pd
              (hΨk_cd.of_le (by norm_num))
              hΨk_pd
              hvq_cont hγq_d
              (hs_mem k hk).1 hsk_le (hs_mem (k + 1) hk1).2
              hγq_in_Bk
              (fun μ => (hrow_props q hq_U μ).1)
              (fun μ s hs => by
                simpa [v_q, PiLp.smul_apply, smul_eq_mul] using (hrow_props q hq_U μ).2.2 s hs)
              hY_sk
          have hγq_sk1_Bk1 : γ_q (s_pt (k + 1)) ∈ Metric.ball (c_pt (k + 1)) r_t := by
            have hd := lt_of_lt_of_le (hclose_s (s_pt (k + 1)) (hs_mem (k + 1) hk1)) (min_le_left _ _)
            exact lt_trans hd (by linarith)
          have hγq_sk1_ov : γ_q (s_pt (k + 1)) ∈
              Metric.ball (c_pt k) r_t ∩ Metric.ball (c_pt (k + 1)) r_t :=
            ⟨hγq_in_Bk (s_pt (k + 1)) ⟨hsk_le, le_rfl⟩, hγq_sk1_Bk1⟩
          obtain ⟨hF_ov, hΨ_ov⟩ := hchain_overlap k hk_lt (γ_q (s_pt (k + 1))) hγq_sk1_ov
          refine ⟨hγq_sk1_Bk1, fun μ α => ?_, fun μ => ?_⟩
          · rw [← hF_ov]
            exact hY_seg (s_pt (k + 1)) ⟨hsk_le, le_rfl⟩ μ α
          · have hint_all : ∀ (a b : ℝ),
                IntervalIntegrable
                  (fun s => ∑ α : Fin 4, globalFlatRow4 ιM nM hdev q μ s α * v_q s α)
                  volume a b := by
              intro a b
              refine (Continuous.intervalIntegrable ?_ a b)
              refine continuous_finsetSum Finset.univ fun α _ => ?_
              have h1 : Continuous (fun s => globalFlatRow4 ιM nM hdev q μ s α) :=
                (EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).continuous.comp
                  (hrow_props q hq_U μ).1
              have h2 : Continuous (fun s => v_q s α) :=
                continuous_const.mul
                  (((EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).continuous.comp_continuousOn
                    hV_cd1.continuousOn).comp_continuous hγq_cont hγq_U)
              exact h1.mul h2
            rw [← hΨ_ov, hΨ_seg μ, hΨ_sk μ, add_assoc,
              intervalIntegral.integral_add_adjacent_intervals (hint_all 0 (s_pt k))
                (hint_all (s_pt k) (s_pt (k + 1)))]
    obtain ⟨_, hYN, hΨN⟩ := htele N le_rfl
    have hsN : s_pt N = 1 := by dsimp [s_pt]; exact div_self (ne_of_gt hN_pos_R)
    rw [hsN] at hYN hΨN
    have hγq1_eq : γ_q 1 = q := hγq1
    rw [hγq1_eq] at hYN hΨN
    refine ⟨?_, ?_⟩
    · ext μ α; exact hYN μ α
    · ext μ
      have hΨ_coord : Ψ q μ = ιM (globalSliceFootpoint4 hdev q) μ +
          ∫ s in (0 : ℝ)..1,
            ∑ α : Fin 4, globalFlatRow4 ιM nM hdev q μ s α * v_q s α := by
        dsimp only [Ψ, globalFlatMap4, v_q, V_norm, γ_q]
        fin_cases μ <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four, smul_eq_mul]
      rw [hΨ_coord, ← hΨN μ]
  -- Global `C²`, `pderivE4`, and metric pullback on `U` immediately follow from `hlocal_ball_agree`
  have hF_cd2 : ∀ μ α : Fin 4, ContDiffOn ℝ 2 (fun q => F q μ α) U := by
    intro μ α p_c hp_c
    obtain ⟨r_0, r_t, F_loc, _, hr_0_pos, _, hr_0_le_rt, _, hFloc_cd, _, _, _, _, hagree⟩ :=
      hlocal_ball_agree p_c hp_c
    have hca : ContDiffAt ℝ 2 (fun q => F_loc q μ α) p_c :=
      (hFloc_cd μ α).contDiffAt (Metric.ball_mem_nhds p_c (lt_of_lt_of_le hr_0_pos hr_0_le_rt))
    have hev : (fun q => F_loc q μ α) =ᶠ[nhds p_c] (fun q => F q μ α) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds p_c hr_0_pos) fun q hq => by
        dsimp only; rw [(hagree q hq).1]
    exact (hca.congr_of_eventuallyEq hev.symm).contDiffWithinAt
  have hF_pd : ∀ p ∈ U, ∀ μ α β : Fin 4,
      pderivE4 β (fun q => F q μ α) p =
        ∑ ρ : Fin 4, F p μ ρ * christoffel4 g4 p ρ β α := by
    intro p_c hp_c μ α β
    obtain ⟨r_0, r_t, F_loc, _, hr_0_pos, hr_t_pos, _, _, _, hFloc_pd, _, _, _, hagree⟩ :=
      hlocal_ball_agree p_c hp_c
    have hev : (fun q => F q μ α) =ᶠ[nhds p_c] (fun q => F_loc q μ α) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds p_c hr_0_pos) fun q hq => by
        dsimp only; rw [(hagree q hq).1]
    unfold pderivE4
    rw [hev.fderiv_eq]
    change pderivE4 β (fun q => F_loc q μ α) p_c = _
    rw [hFloc_pd p_c (Metric.mem_ball_self hr_t_pos) μ α β,
      (hagree p_c (Metric.mem_ball_self hr_0_pos)).1]
  have hΨ_cd2 : ContDiffOn ℝ 2 Ψ U := by
    intro p_c hp_c
    obtain ⟨r_0, r_t, _, Ψ_loc, hr_0_pos, _, hr_0_le_rt, _, _, _, hΨloc_cd, _, _, hagree⟩ :=
      hlocal_ball_agree p_c hp_c
    have hca : ContDiffAt ℝ 2 Ψ_loc p_c :=
      hΨloc_cd.contDiffAt (Metric.ball_mem_nhds p_c (lt_of_lt_of_le hr_0_pos hr_0_le_rt))
    have hev : Ψ_loc =ᶠ[nhds p_c] Ψ :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds p_c hr_0_pos) fun q hq => (hagree q hq).2.symm
    exact (hca.congr_of_eventuallyEq hev.symm).contDiffWithinAt
  have hΨ_pd : ∀ p ∈ U, ∀ μ α : Fin 4, pderivE4 α (fun q => Ψ q μ) p = F p μ α := by
    intro p_c hp_c μ α
    obtain ⟨r_0, r_t, F_loc, Ψ_loc, hr_0_pos, hr_t_pos, _, _, _, _, _, hΨloc_pd, _, hagree⟩ :=
      hlocal_ball_agree p_c hp_c
    have hev : (fun q => Ψ q μ) =ᶠ[nhds p_c] (fun q => Ψ_loc q μ) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds p_c hr_0_pos) fun q hq => by
        dsimp only; rw [(hagree q hq).2]
    unfold pderivE4
    rw [hev.fderiv_eq]
    change pderivE4 α (fun q => Ψ_loc q μ) p_c = _
    rw [hΨloc_pd p_c (Metric.mem_ball_self hr_t_pos) μ α,
      (hagree p_c (Metric.mem_ball_self hr_0_pos)).1]
  have hF_gram : ∀ p ∈ U, (F p)ᵀ * minkowskiMetric4 0 * F p = g4 p := by
    intro p_c hp_c
    obtain ⟨r_0, r_t, F_loc, _, hr_0_pos, hr_t_pos, _, _, _, _, _, _, hFloc_gram, hagree⟩ :=
      hlocal_ball_agree p_c hp_c
    rw [(hagree p_c (Metric.mem_ball_self hr_0_pos)).1]
    exact hFloc_gram p_c (Metric.mem_ball_self hr_t_pos)
  -- Future time-orientation `0 < ∑ α, F p 0 α * T_time p α` along `γ_p`
  have hF_fut : ∀ p ∈ U,
      0 < ∑ α : Fin 4, F p 0 α * (- ∑ ν : Fin 4, (g4 p)⁻¹ α ν * pderivE4 ν τ p) := by
    intro p hp
    obtain ⟨hγ0, hγ1, hγ_cont, hγ_U, _⟩ := hray_props p hp
    let γ_p := globalRayClamp4 g4 U τ p
    let T_t : SpacetimePt4 → Fin 4 → ℝ :=
      fun q α => - ∑ ν : Fin 4, (g4 q)⁻¹ α ν * pderivE4 ν τ q
    let u_fn : ℝ → Fin 4 → ℝ := fun s μ => ∑ α : Fin 4, F (γ_p s) μ α * T_t (γ_p s) α
    have hg4_inv_cd : ∀ α ν : Fin 4, ContDiffOn ℝ 3 (fun q => (g4 q)⁻¹ α ν) U :=
      contDiffOn_inv_matrix4 hdev.contDiff_g4 fun q hq => ne_of_lt (hlor.det_neg q hq)
    have hT_cont : ∀ α : Fin 4, ContinuousOn (fun q => T_t q α) U := fun α =>
      (continuousOn_finsetSum Finset.univ fun ν _ =>
        (hg4_inv_cd α ν).continuousOn.mul
          (contDiffOn_pderivE4 hdev.isOpen_U (n := 2) hdev.contDiff_τ ν).continuousOn).neg
    have hu0_cont : ContinuousOn (fun s => u_fn s 0) (Icc (0 : ℝ) 1) := by
      refine continuousOn_finsetSum Finset.univ fun α _ => ?_
      exact ((hF_cd2 0 α).continuousOn.comp hγ_cont.continuousOn fun s _ => hγ_U s).mul
        ((hT_cont α).comp hγ_cont.continuousOn fun s _ => hγ_U s)
    have hu_timelike : ∀ s : ℝ, u_fn s 0 ≠ 0 := by
      intro s
      have hqU : γ_p s ∈ U := hγ_U s
      have hT_sq : dotProduct (T_t (γ_p s)) ((g4 (γ_p s)).mulVec (T_t (γ_p s))) < 0 := by
        have hinv_g := (g4_mul_inv_of_lorentzian hlor hqU).1
        have hsym_g := (hlor.symm (γ_p s) hqU).eq
        have heq_t : dotProduct (T_t (γ_p s)) ((g4 (γ_p s)).mulVec (T_t (γ_p s))) =
            ∑ α : Fin 4, ∑ β : Fin 4,
              (g4 (γ_p s))⁻¹ α β * pderivE4 α τ (γ_p s) * pderivE4 β τ (γ_p s) := by
          have h1 : ∀ β : Fin 4,
              ((g4 (γ_p s)).mulVec (T_t (γ_p s))) β = - pderivE4 β τ (γ_p s) := by
            intro β
            dsimp [T_t, Matrix.mulVec, dotProduct]
            have hmul : (∑ α : Fin 4, g4 (γ_p s) β α *
                (- ∑ ν : Fin 4, (g4 (γ_p s))⁻¹ α ν * pderivE4 ν τ (γ_p s))) =
                - ∑ ν : Fin 4, ((g4 (γ_p s) * (g4 (γ_p s))⁻¹) β ν) * pderivE4 ν τ (γ_p s) := by
              simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
            rw [hmul, hinv_g]
            simp [Matrix.one_apply]
          dsimp [dotProduct]
          simp_rw [h1]
          dsimp [T_t]
          have hinv_sym : ∀ α ν : Fin 4, (g4 (γ_p s))⁻¹ α ν = (g4 (γ_p s))⁻¹ ν α := by
            intro α ν
            have : ((g4 (γ_p s))⁻¹)ᵀ = (g4 (γ_p s))⁻¹ := by
              rw [Matrix.transpose_nonsing_inv, hsym_g]
            exact congrFun (congrFun this ν) α
          simp only [Fin.sum_univ_four,
            hinv_sym 1 0, hinv_sym 2 0, hinv_sym 3 0,
            hinv_sym 2 1, hinv_sym 3 1, hinv_sym 3 2]
          ring
        rw [heq_t]
        exact hdev.timelike_dτ (γ_p s) hqU
      have hgram_s := hF_gram (γ_p s) hqU
      have hmink_sq : dotProduct (u_fn s) ((minkowskiMetric4 0).mulVec (u_fn s)) =
          dotProduct (T_t (γ_p s)) ((g4 (γ_p s)).mulVec (T_t (γ_p s))) := by
        rw [← hgram_s]
        dsimp [u_fn, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
        simp only [Fin.sum_univ_four]; ring
      rw [← hmink_sq] at hT_sq
      simp only [minkowskiMetric4, dotProduct, Matrix.mulVec, Matrix.diagonal,
        Fin.sum_univ_four] at hT_sq
      norm_num at hT_sq
      intro h0
      rw [h0] at hT_sq
      nlinarith [sq_nonneg (u_fn s 1), sq_nonneg (u_fn s 2), sq_nonneg (u_fn s 3)]
    have hu0_pos : 0 < u_fn 0 0 := by
      dsimp [u_fn, γ_p]
      rw [hγ0, hF_slice (globalSliceFootpoint4 hdev p)]
      exact hF₀_fut (globalSliceFootpoint4 hdev p)
    by_contra hle
    rw [not_lt] at hle
    have hle1 : u_fn 1 0 ≤ 0 := by
      dsimp only [u_fn, T_t, γ_p]; rwa [hγ1]
    have h0_mem_iv : (0 : ℝ) ∈ Icc (u_fn 1 0) (u_fn 0 0) := ⟨hle1, le_of_lt hu0_pos⟩
    obtain ⟨s₀, hs₀, hs₀_eq⟩ := intermediate_value_Icc' zero_le_one hu0_cont h0_mem_iv
    exact hu_timelike s₀ hs₀_eq
  exact ⟨hR_zero, hF_slice, hΨ_slice, hF_cd2, hF_pd, hΨ_cd2, hΨ_pd, hF_gram, hF_fut⟩

/-! ### 5. Graph-height sign equivalence, global injectivity on `U`, and master rigidity theorem -/

private lemma cauchy_schwarz_three4 (a b : Fin 3 → ℝ) :
    (∑ i : Fin 3, a i * b i) ^ 2 ≤
      (∑ i : Fin 3, (a i) ^ 2) * (∑ i : Fin 3, (b i) ^ 2) := by
  have h0 : 0 ≤ (a 0 * b 1 - a 1 * b 0) ^ 2 + (a 0 * b 2 - a 2 * b 0) ^ 2 +
      (a 1 * b 2 - a 2 * b 1) ^ 2 := by positivity
  simp only [Fin.sum_univ_three]
  nlinarith

private lemma future_timelike_zero_pos4 (w u : Fin 4 → ℝ)
    (hu0 : 0 < u 0)
    (hu_tl : - (u 0) ^ 2 + ∑ i : Fin 3, (u i.succ) ^ 2 < 0)
    (hw_tl : - (w 0) ^ 2 + ∑ i : Fin 3, (w i.succ) ^ 2 < 0)
    (hwu : - w 0 * u 0 + ∑ i : Fin 3, w i.succ * u i.succ < 0) :
    0 < w 0 := by
  have hcs := cauchy_schwarz_three4 (fun i => w i.succ) (fun i => u i.succ)
  have hSw_nn : 0 ≤ ∑ i : Fin 3, (w i.succ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hSu_nn : 0 ≤ ∑ i : Fin 3, (u i.succ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hSw_lt : ∑ i : Fin 3, (w i.succ) ^ 2 < (w 0) ^ 2 := by linarith
  have hSu_lt : ∑ i : Fin 3, (u i.succ) ^ 2 < (u 0) ^ 2 := by linarith
  have hprod_lt : (∑ i : Fin 3, (w i.succ) ^ 2) * (∑ i : Fin 3, (u i.succ) ^ 2) <
      (w 0) ^ 2 * (u 0) ^ 2 := by
    nlinarith [sq_nonneg (w 0)]
  by_contra hle
  rw [not_lt] at hle
  have hw0_neg : w 0 < 0 := by
    rcases eq_or_lt_of_le hle with h0 | hlt
    · rw [h0] at hSw_lt; linarith
    · exact hlt
  have hpos_prod : 0 < (- w 0) * u 0 := mul_pos (neg_pos.mpr hw0_neg) hu0
  have hgt : (- w 0) * u 0 < - ∑ i : Fin 3, w i.succ * u i.succ := by linarith
  nlinarith

private lemma graph_slope_pos_of_timelike4 (df : Fin 3 → ℝ) (w : Fin 4 → ℝ)
    (hdf : Real.sqrt (∑ i : Fin 3, (df i) ^ 2) < 1)
    (hw0 : 0 < w 0)
    (hw_tl : - (w 0) ^ 2 + ∑ i : Fin 3, (w i.succ) ^ 2 < 0) :
    0 < w 0 - ∑ i : Fin 3, df i * w i.succ := by
  have hSdf_nn : 0 ≤ ∑ i : Fin 3, (df i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hSdf_lt1 : ∑ i : Fin 3, (df i) ^ 2 < 1 := by
    have hsq := Real.sq_sqrt hSdf_nn
    have hnn := Real.sqrt_nonneg (∑ i : Fin 3, (df i) ^ 2)
    nlinarith
  have hSw_nn : 0 ≤ ∑ i : Fin 3, (w i.succ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcs := cauchy_schwarz_three4 df (fun i => w i.succ)
  have hdot_sq_lt : (∑ i : Fin 3, df i * w i.succ) ^ 2 < (w 0) ^ 2 := by
    nlinarith
  by_contra hle
  rw [not_lt] at hle
  nlinarith

private def spatialPart4CLM_gme : SpacetimePt4 →L[ℝ] Vec3 :=
  ∑ a : Fin 3,
    ContinuousLinearMap.smulRight
      (EuclideanSpace.proj a.succ : SpacetimePt4 →L[ℝ] ℝ)
      (basisVec3 a)

private lemma spatialPart4CLM_gme_apply (p : SpacetimePt4) :
    spatialPart4CLM_gme p = spatialPart4 p := by
  ext a; fin_cases a <;>
    simp [spatialPart4CLM_gme, spatialPart4, basisVec3, Fin.sum_univ_three, EuclideanSpace.single]

private lemma mkSpacetimePt4_zero_and_spatial (t : ℝ) (x : Vec3) :
    mkSpacetimePt4 t x 0 = t ∧ spatialPart4 (mkSpacetimePt4 t x) = x := by
  refine ⟨by simp [mkSpacetimePt4], ?_⟩
  ext a; fin_cases a <;> simp [spatialPart4, mkSpacetimePt4]

private lemma fderiv_spacetime4_apply_eq_sum_pderivE4 (G : SpacetimePt4 → ℝ) (p v : SpacetimePt4) :
    fderiv ℝ G p v = ∑ α : Fin 4, pderivE4 α G p * v α := by
  conv_lhs => rw [eq_sum_basisE4 v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]; rfl

private lemma hasDerivAt_flatMap_coord4
    {U : Set SpacetimePt4} (hU : IsOpen U)
    {F : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ}
    {Ψ : SpacetimePt4 → SpacetimePt4}
    (hΨ_cd2 : ContDiffOn ℝ 2 Ψ U)
    (hΨ_pd : ∀ p ∈ U, ∀ μ α : Fin 4, pderivE4 α (fun q => Ψ q μ) p = F p μ α)
    {c : ℝ → SpacetimePt4} {v_s : SpacetimePt4} {s : ℝ}
    (hcs_U : c s ∈ U)
    (hc_d : HasDerivAt c v_s s) (μ : Fin 4) :
    HasDerivAt (fun r => Ψ (c r) μ) (∑ α : Fin 4, F (c s) μ α * v_s α) s := by
  have hΨμ_cd : ContDiffOn ℝ 2 (fun q => Ψ q μ) U :=
    ((EuclideanSpace.proj μ : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp_contDiffOn hΨ_cd2
  have hd : DifferentiableAt ℝ (fun q => Ψ q μ) (c s) :=
    differentiableAt_of_contDiffOn hU Nat.one_le_ofNat hΨμ_cd hcs_U
  refine (hd.hasFDerivAt.comp_hasDerivAt s hc_d).congr_deriv ?_
  rw [fderiv_spacetime4_apply_eq_sum_pderivE4 _ (c s) v_s]
  exact Finset.sum_congr rfl fun α _ => by rw [hΨ_pd (c s) hcs_U μ α]

/-- **Graph-Height Sign Equivalence**: for every `p ∈ U`, the Minkowski Cauchy-graph height
`Ψ p 0 - f (spatialPart4 (Ψ p))` equals `τ p * κ_pos` for a strictly positive factor `0 < κ_pos`. -/
private lemma globalFlatMap4_graph_height_sign4
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => k0 x i j))
    (hvac : SatisfiesVacuumConstraints3 g0 k0 Set.univ)
    {Φ : Vec3 ≃ Vec3} {f : Vec3 → ℝ} {nM : Vec3 → Fin 4 → ℝ}
    (hf_cd : ContDiff ℝ 3 f)
    (hf_lt1 : ∀ y : Vec3, Real.sqrt (∑ i : Fin 3, (pderiv3 i f y) ^ 2) < 1)
    (hindM : InducesCauchyData4 minkowskiMetric4 Set.univ
      (fun _ => ![1, 0, 0, 0]) (fun x => mkSpacetimePt4 (f (Φ x)) (Φ x)) nM g0 k0)
    {U : Set SpacetimePt4} {g4 : Sym2Field4} {τ : SpacetimePt4 → ℝ}
    {ι : Vec3 → SpacetimePt4} {n0 : Vec3 → Fin 4 → ℝ}
    (hdev : IsGloballyHyperbolicVacuumDevelopment4 g0 k0 U g4 τ ι n0)
    {p : SpacetimePt4} (hp : p ∈ U) :
    ∃ κ_pos : ℝ, 0 < κ_pos ∧
      globalFlatMap4 (fun x => mkSpacetimePt4 (f (Φ x)) (Φ x)) nM hdev p 0 -
        f (spatialPart4 (globalFlatMap4 (fun x => mkSpacetimePt4 (f (Φ x)) (Φ x)) nM hdev p)) =
      τ p * κ_pos := by
  let ιM : Vec3 → SpacetimePt4 := fun x => mkSpacetimePt4 (f (Φ x)) (Φ x)
  let F := globalFlatFrame4 ιM nM hdev
  let Ψ := globalFlatMap4 ιM nM hdev
  have hlor : IsLorentzianMetric4 g4 U := hdev.vacuum.lorentzian
  obtain ⟨_, _, hΨ_slice, _, _, hΨ_cd2, hΨ_pd, hF_gram, hF_fut⟩ :=
    globalFlatFrameMap4_props hg_smooth hk_smooth hvac hindM hdev
  obtain ⟨hV_cd2, _, _, hV_norm_sq, hV_T_dot⟩ :=
    normalizedTimeVec4_props hdev.isOpen_U hdev.contDiff_g4 hlor hdev.contDiff_τ hdev.timelike_dτ
  have hV_cd1 : ContDiffOn ℝ 1 (normalizedTimeVec4 g4 τ) U := hV_cd2.of_le (by decide)
  let V_norm := normalizedTimeVec4 g4 τ
  obtain ⟨_, h0_Jp, hJp_conv, hcp0, hcp_deriv, _⟩ :=
    odeMaxTraj4_props hdev.isOpen_U hV_cd1 hp
  have hneg_Jp : (- τ p) ∈ odeMaxDomain4 V_norm U p :=
    (mem_odeMaxDomain_neg_tau_and_hit_slice hdev.isOpen_U hdev.contDiff_g4 hlor
      hdev.contDiff_τ hdev.timelike_dτ hdev.zero_set_τ hdev.cauchy_slice hp).1
  have hdom_p : ∀ s ∈ Icc (0 : ℝ) 1, (s - 1) * τ p ∈ odeMaxDomain4 V_norm U p := fun s hs => by
    have heq : (s - 1) * τ p = (1 - s) • (- τ p) + s • (0 : ℝ) := by simp; ring
    rw [heq]
    exact hJp_conv hneg_Jp h0_Jp (by linarith [hs.2]) hs.1 (by ring)
  let γ_p : ℝ → SpacetimePt4 := fun s => odeMaxTraj4 V_norm U p ((s - 1) * τ p)
  have hγ_U : ∀ s ∈ Icc (0 : ℝ) 1, γ_p s ∈ U := fun s hs => (hcp_deriv _ (hdom_p s hs)).1
  have hγ_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt γ_p (τ p • V_norm (γ_p s)) s := fun s hs => by
    have h1 := (hcp_deriv ((s - 1) * τ p) (hdom_p s hs)).2
    have h2 : HasDerivAt (fun u : ℝ => (u - 1) * τ p) (τ p) s :=
      (((hasDerivAt_id s).sub (hasDerivAt_const s 1)).mul_const (τ p)).congr_deriv (by ring)
    exact h1.scomp s h2
  have hf_diff : ∀ y : Vec3, DifferentiableAt ℝ f y :=
    (hf_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable one_ne_zero
  let g_h : ℝ → ℝ := fun s => Ψ (γ_p s) 0 - f (spatialPart4 (Ψ (γ_p s)))
  let slope_fn : ℝ → ℝ := fun s =>
    ((F (γ_p s)).mulVec (fun α => V_norm (γ_p s) α)) 0 -
      ∑ i : Fin 3, pderiv3 i f (spatialPart4 (Ψ (γ_p s))) *
        ((F (γ_p s)).mulVec (fun α => V_norm (γ_p s) α)) i.succ
  have hg_h0 : g_h 0 = 0 := by
    dsimp only [g_h, γ_p, V_norm, Ψ, ιM]
    rw [show (0 - 1) * τ p = - τ p by ring, ← globalSliceFootpoint4_spec hdev hp,
      hΨ_slice (globalSliceFootpoint4 hdev p)]
    obtain ⟨h0_t, h0_sp⟩ :=
      mkSpacetimePt4_zero_and_spatial (f (Φ (globalSliceFootpoint4 hdev p)))
        (Φ (globalSliceFootpoint4 hdev p))
    rw [h0_t, h0_sp, sub_self]
  have hg_h1 : g_h 1 = Ψ p 0 - f (spatialPart4 (Ψ p)) := by
    dsimp only [g_h, γ_p, V_norm]; rw [sub_self, zero_mul, hcp0]
  have hg_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g_h (τ p * slope_fn s) s := by
    intro s hs
    have hq_U : γ_p s ∈ U := hγ_U s hs
    have hd0 := hasDerivAt_flatMap_coord4 hdev.isOpen_U hΨ_cd2 hΨ_pd hq_U (hγ_d s hs) 0
    have hd_Ψ : HasDerivAt (fun r => Ψ (γ_p r))
        (∑ μ : Fin 4, (∑ α : Fin 4, F (γ_p s) μ α * (τ p • V_norm (γ_p s)) α) • basisE4 μ) s := by
      have heq_Ψ : (fun r => Ψ (γ_p r)) = fun r => ∑ μ : Fin 4, (Ψ (γ_p r) μ) • basisE4 μ :=
        funext fun r => eq_sum_basisE4 (Ψ (γ_p r))
      rw [heq_Ψ]
      exact HasDerivAt.fun_sum fun μ _ =>
        (hasDerivAt_flatMap_coord4 hdev.isOpen_U hΨ_cd2 hΨ_pd hq_U (hγ_d s hs) μ).smul_const
          (basisE4 μ)
    have hd_sp : HasDerivAt (fun r => spatialPart4 (Ψ (γ_p r)))
        (spatialPart4CLM_gme
          (∑ μ : Fin 4, (∑ α : Fin 4, F (γ_p s) μ α * (τ p • V_norm (γ_p s)) α) • basisE4 μ)) s := by
      have heq_sp : (fun r => spatialPart4 (Ψ (γ_p r))) =
          fun r => spatialPart4CLM_gme (Ψ (γ_p r)) :=
        funext fun r => (spatialPart4CLM_gme_apply _).symm
      rw [heq_sp]
      exact spatialPart4CLM_gme.hasFDerivAt.comp_hasDerivAt s hd_Ψ
    have hd_f : HasDerivAt (fun r => f (spatialPart4 (Ψ (γ_p r))))
        (fderiv ℝ f (spatialPart4 (Ψ (γ_p s)))
          (spatialPart4CLM_gme
            (∑ μ : Fin 4, (∑ α : Fin 4, F (γ_p s) μ α * (τ p • V_norm (γ_p s)) α) • basisE4 μ))) s :=
      (hf_diff (spatialPart4 (Ψ (γ_p s)))).hasFDerivAt.comp_hasDerivAt s hd_sp
    refine (hd0.sub hd_f).congr_deriv ?_
    rw [fderiv_vec3_apply_eq_sum_pderiv3]
    have hsp_val : ∀ i : Fin 3,
        (spatialPart4CLM_gme
          (∑ μ : Fin 4, (∑ α : Fin 4, F (γ_p s) μ α * (τ p • V_norm (γ_p s)) α) • basisE4 μ)) i =
        ∑ α : Fin 4, F (γ_p s) i.succ α * (τ p * V_norm (γ_p s) α) := by
      intro i
      rw [spatialPart4CLM_gme_apply]
      fin_cases i <;>
        simp [spatialPart4, basisE4, EuclideanSpace.single, Fin.sum_univ_four, smul_eq_mul]
    simp_rw [hsp_val]
    dsimp only [slope_fn, Matrix.mulVec, dotProduct]
    simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three, Fin.sum_univ_four]
    ring
  have hslope_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < slope_fn s := by
    intro s hs
    have hq_U : γ_p s ∈ U := hγ_U s hs
    let q := γ_p s
    let T_t : Fin 4 → ℝ := fun α => - ∑ ν : Fin 4, (g4 q)⁻¹ α ν * pderivE4 ν τ q
    let w : Fin 4 → ℝ := (F q).mulVec (fun α => V_norm q α)
    let u : Fin 4 → ℝ := (F q).mulVec T_t
    have hu0 : 0 < u 0 := hF_fut q hq_U
    have hgram_q := hF_gram q hq_U
    have hbilin : ∀ a b : Fin 4 → ℝ,
        - ((F q).mulVec a) 0 * ((F q).mulVec b) 0 +
          ∑ i : Fin 3, ((F q).mulVec a) i.succ * ((F q).mulVec b) i.succ =
        dotProduct a ((g4 q).mulVec b) := by
      intro a b
      rw [← hgram_q]
      dsimp only [minkowskiMetric4, dotProduct, Matrix.mulVec, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.diagonal]
      simp only [Fin.sum_univ_three, Fin.sum_univ_four]
      norm_num
      ring
    have hu_tl : - (u 0) ^ 2 + ∑ i : Fin 3, (u i.succ) ^ 2 < 0 := by
      have hb := hbilin T_t T_t
      have hsq : - (u 0) ^ 2 + ∑ i : Fin 3, (u i.succ) ^ 2 =
          - u 0 * u 0 + ∑ i : Fin 3, u i.succ * u i.succ := by
        simp only [Fin.sum_univ_three]; ring
      rw [hsq, hb]
      have hinv_g := (g4_mul_inv_of_lorentzian hlor hq_U).1
      have hsym_g := (hlor.symm q hq_U).eq
      have h1 : ∀ β : Fin 4, ((g4 q).mulVec T_t) β = - pderivE4 β τ q := by
        intro β
        dsimp only [T_t, Matrix.mulVec, dotProduct]
        have hmul : (∑ α : Fin 4, g4 q β α * (- ∑ ν : Fin 4, (g4 q)⁻¹ α ν * pderivE4 ν τ q)) =
            - ∑ ν : Fin 4, ((g4 q * (g4 q)⁻¹) β ν) * pderivE4 ν τ q := by
          simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
        rw [hmul, hinv_g]; simp [Matrix.one_apply]
      have hinv_sym : ∀ α ν : Fin 4, (g4 q)⁻¹ α ν = (g4 q)⁻¹ ν α := by
        intro α ν
        have : ((g4 q)⁻¹)ᵀ = (g4 q)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hsym_g]
        exact congrFun (congrFun this ν) α
      have heq_t : dotProduct T_t ((g4 q).mulVec T_t) =
          ∑ α : Fin 4, ∑ β : Fin 4, (g4 q)⁻¹ α β * pderivE4 α τ q * pderivE4 β τ q := by
        dsimp only [dotProduct]; simp_rw [h1]; dsimp only [T_t]
        simp only [Fin.sum_univ_four,
          hinv_sym 1 0, hinv_sym 2 0, hinv_sym 3 0,
          hinv_sym 2 1, hinv_sym 3 1, hinv_sym 3 2]
        ring
      rw [heq_t]
      exact hdev.timelike_dτ q hq_U
    have hw_tl : - (w 0) ^ 2 + ∑ i : Fin 3, (w i.succ) ^ 2 < 0 := by
      have hb := hbilin (fun α => V_norm q α) (fun α => V_norm q α)
      have hsq : - (w 0) ^ 2 + ∑ i : Fin 3, (w i.succ) ^ 2 =
          - w 0 * w 0 + ∑ i : Fin 3, w i.succ * w i.succ := by
        simp only [Fin.sum_univ_three]; ring
      rw [hsq, hb, hV_norm_sq q hq_U]
      have hκ_pos : 0 < timeGradNorm4 g4 τ q := by
        dsimp [timeGradNorm4]
        exact Real.sqrt_pos.mpr (neg_pos.mpr (hdev.timelike_dτ q hq_U))
      exact div_neg_of_neg_of_pos (by norm_num) (pow_pos hκ_pos 2)
    have hwu : - w 0 * u 0 + ∑ i : Fin 3, w i.succ * u i.succ < 0 := by
      rw [hbilin (fun α => V_norm q α) T_t, hV_T_dot q hq_U]
      norm_num
    have hw0 : 0 < w 0 := future_timelike_zero_pos4 w u hu0 hu_tl hw_tl hwu
    exact graph_slope_pos_of_timelike4
      (fun i => pderiv3 i f (spatialPart4 (Ψ q))) w
      (hf_lt1 (spatialPart4 (Ψ q))) hw0 hw_tl
  obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope g_h zero_lt_one
    (fun s hs => (hg_d s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hg_d s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
  rw [(hg_d c (Ioo_subset_Icc_self hc)).deriv, sub_zero, div_one, hg_h0, sub_zero, hg_h1] at hc_eq
  exact ⟨slope_fn c, hslope_pos c (Ioo_subset_Icc_self hc), hc_eq.symm⟩

/-- Any maximal ODE trajectory `odeMaxTraj4 W U p` of a `C¹` vector field `W` on `U` that remains
inside a compact subset `K ⊆ U` on `odeMaxDomain4 W U p ∩ [0, L)` (`0 < L`) reaches time `L` inside
`odeMaxDomain4 W U p`. -/
private lemma odeMaxDomain_mem_of_trapped_in_compact4
    {U : Set SpacetimePt4} (hU : IsOpen U)
    {W : SpacetimePt4 → SpacetimePt4} (hW_cd1 : ContDiffOn ℝ 1 W U)
    {p : SpacetimePt4} (hp : p ∈ U)
    {K : Set SpacetimePt4} (hK_cpt : IsCompact K) (hK_U : K ⊆ U)
    {L : ℝ} (hL : 0 < L)
    (htrap : ∀ t ∈ odeMaxDomain4 W U p ∩ Ico (0 : ℝ) L, odeMaxTraj4 W U p t ∈ K) :
    L ∈ odeMaxDomain4 W U p := by
  let J := odeMaxDomain4 W U p
  let γ := odeMaxTraj4 W U p
  obtain ⟨hJ_open, h0_J, hJ_conv, hγ0, hγ_d, hγ_max⟩ := odeMaxTraj4_props hU hW_cd1 hp
  by_contra hL_not
  let S : Set ℝ := J ∩ Icc (0 : ℝ) L
  have h0_S : (0 : ℝ) ∈ S := ⟨h0_J, le_rfl, le_of_lt hL⟩
  have hS_ne : S.Nonempty := ⟨0, h0_S⟩
  have hS_bdd : BddAbove S := ⟨L, fun _ ht => ht.2.2⟩
  let b : ℝ := sSup S
  obtain ⟨r_J, hr_J_pos, hr_J_sub⟩ := Metric.isOpen_iff.mp hJ_open 0 h0_J
  let δ₀ : ℝ := min (r_J / 2) (L / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hr_J_pos) (half_pos hL)
  have hneg_δ₀_J : - δ₀ ∈ J := by
    apply hr_J_sub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ₀_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_J_pos)
  have hpos_δ₀_S : δ₀ ∈ S := by
    refine ⟨hr_J_sub ?_, le_of_lt hδ₀_pos, le_trans (min_le_right _ _) (by linarith)⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ₀_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_J_pos)
  have hb_pos : 0 < b := lt_of_lt_of_le hδ₀_pos (le_csSup hS_bdd hpos_δ₀_S)
  have hb_le_L : b ≤ L := csSup_le hS_ne fun _ ht => ht.2.2
  have hb_not_J : b ∉ J := by
    intro hbJ
    rcases eq_or_lt_of_le hb_le_L with hb_eq | hb_lt
    · exact hL_not (hb_eq ▸ hbJ)
    · obtain ⟨δ_b, hδ_b_pos, hδ_b_sub⟩ := Metric.isOpen_iff.mp hJ_open b hbJ
      let t_plus : ℝ := b + min (δ_b / 2) (L - b)
      have hmin_pos : 0 < min (δ_b / 2) (L - b) := lt_min (half_pos hδ_b_pos) (sub_pos.mpr hb_lt)
      have ht_plus_S : t_plus ∈ S := by
        refine ⟨hδ_b_sub ?_, by dsimp only [t_plus]; linarith,
          by dsimp only [t_plus]; linarith [min_le_right (δ_b / 2) (L - b)]⟩
        rw [Metric.mem_ball, Real.dist_eq]
        have : t_plus - b = min (δ_b / 2) (L - b) := by dsimp only [t_plus]; ring
        rw [this, abs_of_pos hmin_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_b_pos)
      exact not_lt_of_ge (le_csSup hS_bdd ht_plus_S) (by dsimp only [t_plus]; linarith)
  have hIoo_J : Ioo (- δ₀) b ⊆ J := by
    intro t ht
    obtain ⟨s, hs_S, hts⟩ := exists_lt_of_lt_csSup hS_ne ht.2
    exact hJ_conv.ordConnected.out hneg_δ₀_J hs_S.1 ⟨le_of_lt ht.1, le_of_lt hts⟩
  have hIco_K : ∀ t ∈ Ico (0 : ℝ) b, γ t ∈ K := fun t ht =>
    htrap t ⟨hIoo_J ⟨by linarith [ht.1], ht.2⟩, ht.1, lt_of_lt_of_le ht.2 hb_le_L⟩
  obtain ⟨M_0, hM_0⟩ := hK_cpt.exists_bound_of_continuousOn (hW_cd1.continuousOn.mono hK_U)
  let M_W : ℝ := max M_0 0
  have hMW_nn : 0 ≤ M_W := le_max_right _ _
  have hW_bd : ∀ z ∈ K, ‖W z‖ ≤ M_W := fun z hz => le_trans (hM_0 z hz) (le_max_left _ _)
  have hlip_γ : ∀ t₁ ∈ Ico (0 : ℝ) b, ∀ t₂ ∈ Ico (0 : ℝ) b,
      dist (γ t₁) (γ t₂) ≤ M_W * |t₁ - t₂| := by
    intro t₁ ht₁ t₂ ht₂
    let A : ℝ := min t₁ t₂
    let B : ℝ := max t₁ t₂
    have hAB_Ico : Icc A B ⊆ Ico (0 : ℝ) b := fun s hs =>
      ⟨le_trans (le_min ht₁.1 ht₂.1) hs.1, lt_of_le_of_lt hs.2 (max_lt ht₁.2 ht₂.2)⟩
    have hbound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := γ) (f' := fun s => W (γ s)) (s := Icc A B) (C := M_W)
      (fun s hs => (hγ_d s (hIoo_J ⟨by linarith [(hAB_Ico hs).1], (hAB_Ico hs).2⟩)).2.hasDerivWithinAt)
      (fun s hs => hW_bd (γ s) (hIco_K s (hAB_Ico hs)))
      (convex_Icc A B)
      (show t₂ ∈ Icc A B from ⟨min_le_right t₁ t₂, le_max_right t₁ t₂⟩)
      (show t₁ ∈ Icc A B from ⟨min_le_left t₁ t₂, le_max_left t₁ t₂⟩)
    rw [dist_eq_norm, ← Real.norm_eq_abs]
    exact hbound
  have hleft_ne : (nhdsWithin b (Iio b)).NeBot := nhdsWithin_Iio_neBot le_rfl
  have hcauchy : Cauchy (Filter.map γ (nhdsWithin b (Iio b))) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε_c hε_c => ?_⟩
    let δ_c : ℝ := min (b / 2) (ε_c / (M_W + 1))
    have hMW1_pos : 0 < M_W + 1 := by linarith
    have hδ_c_pos : 0 < δ_c := lt_min (half_pos hb_pos) (div_pos hε_c hMW1_pos)
    have hmem : Ioo (b - δ_c) b ∈ nhdsWithin b (Iio b) :=
      mem_nhdsWithin.mpr ⟨Ioi (b - δ_c), isOpen_Ioi, sub_lt_self b hδ_c_pos, fun _ hx => ⟨hx.1, hx.2⟩⟩
    refine ⟨γ '' Ioo (b - δ_c) b, Filter.image_mem_map hmem, ?_⟩
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
    have ht₁_Ico : t₁ ∈ Ico (0 : ℝ) b :=
      ⟨by have : δ_c ≤ b / 2 := min_le_left _ _; linarith [ht₁.1], ht₁.2⟩
    have ht₂_Ico : t₂ ∈ Ico (0 : ℝ) b :=
      ⟨by have : δ_c ≤ b / 2 := min_le_left _ _; linarith [ht₂.1], ht₂.2⟩
    have hdiff_lt : |t₁ - t₂| < δ_c := by
      rw [abs_lt]; exact ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.2, ht₂.1]⟩
    calc dist (γ t₁) (γ t₂)
        ≤ M_W * |t₁ - t₂| := hlip_γ t₁ ht₁_Ico t₂ ht₂_Ico
      _ ≤ M_W * δ_c := mul_le_mul_of_nonneg_left (le_of_lt hdiff_lt) hMW_nn
      _ < (M_W + 1) * δ_c := by nlinarith
      _ ≤ (M_W + 1) * (ε_c / (M_W + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hMW1_pos)
      _ = ε_c := mul_div_cancel₀ ε_c (ne_of_gt hMW1_pos)
  obtain ⟨q_lim, hγ_lim⟩ := cauchy_map_iff_exists_tendsto.mp hcauchy
  have hIoo0b_mem : Ioo (0 : ℝ) b ∈ nhdsWithin b (Iio b) :=
    mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, hb_pos, fun _ hx => ⟨hx.1, hx.2⟩⟩
  have hq_lim_K : q_lim ∈ K :=
    hK_cpt.isClosed.mem_of_tendsto hγ_lim
      (Filter.eventually_of_mem hIoo0b_mem fun t ht => hIco_K t ⟨le_of_lt ht.1, ht.2⟩)
  have hq_lim_U : q_lim ∈ U := hK_U hq_lim_K
  obtain ⟨hJ_lim_open, h0_J_lim, _, hη0, hη_d, _⟩ := odeMaxTraj4_props hU hW_cd1 hq_lim_U
  let η := odeMaxTraj4 W U q_lim
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hJ_lim_open 0 h0_J_lim
  have hIoo_ε : ∀ u : ℝ, |u| < ε → u ∈ odeMaxDomain4 W U q_lim := fun u hu => by
    apply hε_sub; rwa [Metric.mem_ball, Real.dist_eq, sub_zero]
  let γ_ext : ℝ → SpacetimePt4 := fun t => if t < b then γ t else η (t - b)
  have hγ_ext_b : γ_ext b = q_lim := by
    dsimp only [γ_ext, η]
    rw [ite_eq_right_iff.mpr fun h => (lt_irrefl b h).elim, sub_self, hη0]
  have hγ_ext_cont_b : ContinuousAt γ_ext b := by
    rw [continuousAt_iff_continuous_left'_right']
    refine ⟨?_, ?_⟩
    · rw [ContinuousWithinAt, hγ_ext_b]
      exact hγ_lim.congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => by
          dsimp only [γ_ext]
          exact (ite_eq_left_iff.mpr fun hnot => (hnot ht).elim).symm)
    · have hη_cont0 : ContinuousAt (fun t : ℝ => η (t - b)) b := by
        have h1 : ContinuousAt η (b - b) := by
          rw [sub_self]; exact (hη_d 0 h0_J_lim).2.continuousAt
        have h2 : ContinuousAt (fun t : ℝ => t - b) b :=
          (continuous_id.sub (continuous_const : Continuous fun _ : ℝ => b)).continuousAt
        exact ContinuousAt.comp (g := η) (f := fun t : ℝ => t - b) h1 h2
      have hη_b : η (b - b) = γ_ext b := by
        dsimp only [η]; rw [sub_self, hη0, hγ_ext_b]
      rw [ContinuousWithinAt, ← hη_b]
      exact hη_cont0.continuousWithinAt.congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => by
          dsimp only [γ_ext]
          exact (ite_eq_right_iff.mpr fun h => (not_lt.mpr (le_of_lt ht) h).elim).symm)
  have hγ_ext_d_ne : ∀ t ∈ Ioo (- δ₀) (b + ε), t ≠ b →
      γ_ext t ∈ U ∧ HasDerivAt γ_ext (W (γ_ext t)) t := by
    intro t ht hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ht_J : t ∈ J := hIoo_J ⟨ht.1, hlt⟩
      have hval : γ_ext t = γ t :=
        ite_eq_left_iff.mpr fun hnot => (hnot hlt).elim
      have hev : γ_ext =ᶠ[nhds t] γ :=
        Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs =>
          ite_eq_left_iff.mpr fun hnot => (hnot hs).elim
      rw [hval]
      exact ⟨(hγ_d t ht_J).1, (hγ_d t ht_J).2.congr_of_eventuallyEq hev⟩
    · have htb_J : t - b ∈ odeMaxDomain4 W U q_lim := by
        apply hIoo_ε
        rw [abs_of_pos (sub_pos.mpr hgt)]
        linarith [ht.2]
      have hval : γ_ext t = η (t - b) :=
        ite_eq_right_iff.mpr fun h => (not_lt.mpr (le_of_lt hgt) h).elim
      have hev : γ_ext =ᶠ[nhds t] (fun s => η (s - b)) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs =>
          ite_eq_right_iff.mpr fun h => (not_lt.mpr (le_of_lt hs) h).elim
      rw [hval]
      have hd_shift : HasDerivAt (fun s : ℝ => η (s - b)) (W (η (t - b))) t := by
        dsimp only [η]
        have hsub_d : HasDerivAt (fun s : ℝ => s - b) 1 t :=
          ((hasDerivAt_id t).sub (hasDerivAt_const t b)).congr_deriv (sub_zero 1)
        exact ((hη_d (t - b) htb_J).2.scomp t hsub_d).congr_deriv (one_smul ℝ _)
      exact ⟨(hη_d (t - b) htb_J).1, hd_shift.congr_of_eventuallyEq hev⟩
  have hγ_ext_d_b : HasDerivAt γ_ext (W (γ_ext b)) b := by
    have heq_ev : (fun t => ∑ α : Fin 4, (γ_ext t α) • basisE4 α) =ᶠ[nhds b] γ_ext :=
      Eventually.of_forall fun t => (eq_sum_basisE4 (γ_ext t)).symm
    have hWb_sum : W (γ_ext b) = ∑ α : Fin 4, (W (γ_ext b) α) • basisE4 α :=
      eq_sum_basisE4 (W (γ_ext b))
    rw [hWb_sum]
    refine (HasDerivAt.fun_sum fun α _ =>
      (?_ : HasDerivAt (fun t => γ_ext t α) (W (γ_ext b) α) b).smul_const (basisE4 α)).congr_of_eventuallyEq heq_ev.symm
    rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
    intro ε_d hε_d
    have hW_cont_b : ContinuousAt (fun t : ℝ => W (γ_ext t) α) b := by
      have hcW : ContinuousAt W (γ_ext b) :=
        hW_cd1.continuousOn.continuousAt (hU.mem_nhds (hγ_ext_b.symm ▸ hq_lim_U))
      exact (EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).continuous.continuousAt.comp
        (hcW.comp hγ_ext_cont_b)
    obtain ⟨δ_1, hδ_1_pos, hδ_1_prop⟩ :=
      Metric.continuousAt_iff.mp hW_cont_b (ε_d / 2) (half_pos hε_d)
    let δ_2 : ℝ := min δ_1 (min ((b + δ₀) / 2) (ε / 2))
    have hδ_2_pos : 0 < δ_2 :=
      lt_min hδ_1_pos (lt_min (half_pos (by linarith)) (half_pos hε_pos))
    have hmem_nb : Ioo (b - δ_2) (b + δ_2) \ {b} ∈ nhdsWithin b ({b}ᶜ) :=
      mem_nhdsWithin.mpr ⟨Ioo (b - δ_2) (b + δ_2), isOpen_Ioo,
        ⟨sub_lt_self b hδ_2_pos, lt_add_of_pos_right b hδ_2_pos⟩, fun _ hx => ⟨hx.1, hx.2⟩⟩
    refine Filter.eventually_of_mem hmem_nb fun t ⟨ht_in, ht_ne⟩ => ?_
    have ht_ne_b : t ≠ b := Set.mem_compl_singleton_iff.mp ht_ne
    let A_t : ℝ := min t b
    let B_t : ℝ := max t b
    have hAB_lt : A_t < B_t := min_lt_max.mpr ht_ne_b
    have hAB_sub : Icc A_t B_t ⊆ Ioo (- δ₀) (b + ε) := fun s hs => by
      have h1 : b - δ_2 < A_t := lt_min ht_in.1 (by linarith)
      have h2 : B_t < b + δ_2 := max_lt ht_in.2 (by linarith)
      have hd2a : δ_2 ≤ (b + δ₀) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hd2b : δ_2 ≤ ε / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hcont_AB : ContinuousOn (fun s : ℝ => γ_ext s α) (Icc A_t B_t) := by
      intro s hs
      by_cases hsb : s = b
      · rw [hsb]
        exact ((EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).continuous.continuousAt.comp
          hγ_ext_cont_b).continuousWithinAt
      · exact (((EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
          (hγ_ext_d_ne s (hAB_sub hs) hsb).2).continuousAt).continuousWithinAt
    have hdiff_AB : ∀ s ∈ Ioo A_t B_t,
        HasDerivAt (fun r : ℝ => γ_ext r α) (W (γ_ext s) α) s := by
      intro s hs
      have hsb : s ≠ b := by
        rcases lt_or_gt_of_ne ht_ne_b with hlt | hgt
        · have : B_t = b := max_eq_right (le_of_lt hlt)
          exact ne_of_lt (this ▸ hs.2)
        · have : A_t = b := min_eq_right (le_of_lt hgt)
          exact ne_of_gt (this ▸ hs.1)
      exact (EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
        (hγ_ext_d_ne s (hAB_sub (Ioo_subset_Icc_self hs)) hsb).2
    obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope (fun r : ℝ => γ_ext r α) hAB_lt
      hcont_AB (fun s hs => (hdiff_AB s hs).differentiableAt.differentiableWithinAt)
    have hslope_eq : slope (fun r : ℝ => γ_ext r α) b t =
        (γ_ext B_t α - γ_ext A_t α) / (B_t - A_t) := by
      rw [slope_def_field]
      rcases lt_or_gt_of_ne ht_ne_b with hlt | hgt
      · simp only [A_t, B_t, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
        have hne_sub : t - b ≠ 0 := sub_ne_zero.mpr ht_ne_b
        field_simp; ring
      · simp only [A_t, B_t, min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
    rw [hslope_eq, ← hc_eq, (hdiff_AB c hc).deriv]
    have hcb_lt : dist c b < δ_1 := by
      rw [Real.dist_eq, abs_lt]
      have hd2_1 : δ_2 ≤ δ_1 := min_le_left _ _
      have h1 : b - δ_2 < A_t := lt_min ht_in.1 (by linarith)
      have h2 : B_t < b + δ_2 := max_lt ht_in.2 (by linarith)
      exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
    exact lt_trans (hδ_1_prop hcb_lt) (half_lt_self hε_d)
  have hsol_ext : OdeSolOn4 W U p (- δ₀) (b + ε) γ_ext := by
    refine ⟨by linarith, by linarith, ?_, fun s hs => ?_⟩
    · dsimp only [γ_ext, γ]
      rw [ite_eq_left_iff.mpr fun h => (h hb_pos).elim, hγ0]
    · by_cases hsb : s = b
      · rw [hsb]; exact ⟨hγ_ext_b.symm ▸ hq_lim_U, hγ_ext_d_b⟩
      · exact hγ_ext_d_ne s hs hsb
  exact hb_not_J ((hγ_max hsol_ext).1 ⟨by linarith, by linarith⟩)

private def verticalMinkowskiField4
    (F : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ) (sgn : ℝ) (q : SpacetimePt4) :
    SpacetimePt4 :=
  ∑ α : Fin 4, ((F q)⁻¹ α 0 * sgn) • basisE4 α

private lemma verticalMinkowskiField4_props
    {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U)
    {τ : SpacetimePt4 → ℝ}
    {F : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hF_cd2 : ∀ μ α : Fin 4, ContDiffOn ℝ 2 (fun q => F q μ α) U)
    (hF_gram : ∀ q ∈ U, (F q)ᵀ * minkowskiMetric4 0 * F q = g4 q)
    (hF_fut : ∀ q ∈ U,
      0 < ∑ α : Fin 4, F q 0 α * (- ∑ ν : Fin 4, (g4 q)⁻¹ α ν * pderivE4 ν τ q))
    {sgn : ℝ} (hsgn : sgn = -1 ∨ sgn = 1) :
    let W := verticalMinkowskiField4 F sgn
    ContDiffOn ℝ 2 W U ∧
    (∀ q ∈ U, (F q).mulVec (fun α => W q α) = ![sgn, 0, 0, 0]) ∧
    (∀ q ∈ U, dotProduct (fun α => W q α) ((g4 q).mulVec (fun α => W q α)) = -1) ∧
    (∀ q ∈ U, 0 < sgn * (∑ α : Fin 4, pderivE4 α τ q * W q α)) := by
  intro W
  have hF_det_ne : ∀ q ∈ U, (F q).det ≠ 0 := by
    intro q hq hdet0
    have hd := congrArg Matrix.det (hF_gram q hq)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet0, zero_mul, zero_mul] at hd
    exact ne_of_lt (hlor.det_neg q hq) hd.symm
  have hFinv_cd2 : ∀ α μ : Fin 4, ContDiffOn ℝ 2 (fun q => (F q)⁻¹ α μ) U :=
    contDiffOn_inv_matrix4 hF_cd2 hF_det_ne
  have hW_cd2 : ContDiffOn ℝ 2 W U := by
    refine ContDiffOn.sum fun α _ => ?_
    exact ((hFinv_cd2 α 0).mul contDiffOn_const).smul contDiffOn_const
  have hW_coord : ∀ q : SpacetimePt4, ∀ α : Fin 4, W q α = (F q)⁻¹ α 0 * sgn := by
    intro q α
    fin_cases α <;>
      simp [W, verticalMinkowskiField4, basisE4, EuclideanSpace.single, Fin.sum_univ_four]
  have hFW : ∀ q ∈ U, (F q).mulVec (fun α => W q α) = ![sgn, 0, 0, 0] := by
    intro q hq
    have hmul : F q * (F q)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (F q) (isUnit_iff_ne_zero.mpr (hF_det_ne q hq))
    ext μ
    simp_rw [Matrix.mulVec, dotProduct, hW_coord q]
    have h1 : (∑ α : Fin 4, F q μ α * ((F q)⁻¹ α 0 * sgn)) =
        ((F q * (F q)⁻¹) μ 0) * sgn := by
      simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
    rw [h1, hmul]
    fin_cases μ <;> simp [Matrix.one_apply]
  have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hW_norm : ∀ q ∈ U, dotProduct (fun α => W q α) ((g4 q).mulVec (fun α => W q α)) = -1 := by
    intro q hq
    have hgram_q := hF_gram q hq
    have hbilin :
        dotProduct (fun α => W q α) ((g4 q).mulVec (fun α => W q α)) =
        dotProduct ((F q).mulVec (fun α => W q α))
          ((minkowskiMetric4 0).mulVec ((F q).mulVec (fun α => W q α))) := by
      rw [← hgram_q]
      dsimp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
      simp only [Fin.sum_univ_four]; ring
    rw [hbilin, hFW q hq]
    simp only [minkowskiMetric4, dotProduct, Matrix.mulVec, Matrix.diagonal, Fin.sum_univ_four]
    norm_num; nlinarith [hsgn_sq]
  have hW_dτ : ∀ q ∈ U, 0 < sgn * (∑ α : Fin 4, pderivE4 α τ q * W q α) := by
    intro q hq
    let T_t : Fin 4 → ℝ := fun α => - ∑ ν : Fin 4, (g4 q)⁻¹ α ν * pderivE4 ν τ q
    have hinv_g := (g4_mul_inv_of_lorentzian hlor hq).1
    have h1 : ∀ β : Fin 4, ((g4 q).mulVec T_t) β = - pderivE4 β τ q := by
      intro β
      dsimp only [T_t, Matrix.mulVec, dotProduct]
      have hmul : (∑ α : Fin 4, g4 q β α * (- ∑ ν : Fin 4, (g4 q)⁻¹ α ν * pderivE4 ν τ q)) =
          - ∑ ν : Fin 4, ((g4 q * (g4 q)⁻¹) β ν) * pderivE4 ν τ q := by
        simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
      rw [hmul, hinv_g]; simp [Matrix.one_apply]
    have hdτ_eq : (∑ α : Fin 4, pderivE4 α τ q * W q α) =
        - dotProduct (fun α => W q α) ((g4 q).mulVec T_t) := by
      dsimp only [dotProduct]; simp_rw [h1]; simp only [Fin.sum_univ_four]; ring
    have hgram_q := hF_gram q hq
    have hbilin : dotProduct (fun α => W q α) ((g4 q).mulVec T_t) =
        dotProduct ((F q).mulVec (fun α => W q α))
          ((minkowskiMetric4 0).mulVec ((F q).mulVec T_t)) := by
      rw [← hgram_q]
      dsimp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
      simp only [Fin.sum_univ_four]; ring
    rw [hdτ_eq, hbilin, hFW q hq]
    have hm_eval :
        - dotProduct (![sgn, 0, 0, 0] : Fin 4 → ℝ)
            ((minkowskiMetric4 0).mulVec ((F q).mulVec T_t)) =
        sgn * (∑ α : Fin 4, F q 0 α * T_t α) := by
      dsimp only [minkowskiMetric4, dotProduct, Matrix.mulVec, Matrix.diagonal]
      simp only [Fin.sum_univ_four]; norm_num; ring
    rw [hm_eval, ← mul_assoc, ← sq, hsgn_sq, one_mul]
    exact hF_fut q hq
  exact ⟨hW_cd2, hFW, hW_norm, hW_dτ⟩

/-- **Vertical Minkowski Flow Slice-Hitting Lemma**: for `sgn ∈ {-1, 1}` and `0 < L`, if `p ∈ U`
has Minkowski Cauchy-graph height `Ψ p 0 - f (spatialPart4 (Ψ p)) = - sgn * L`, then the integral
curve `odeMaxTraj4 W_sgn U p` is defined at `L` and hits the initial Cauchy slice at
`ι (Φ.symm (spatialPart4 (Ψ p)))`. -/
private lemma vertical_minkowski_flow_hits_slice4
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => k0 x i j))
    (hvac : SatisfiesVacuumConstraints3 g0 k0 Set.univ)
    {Φ : Vec3 ≃ Vec3} {f : Vec3 → ℝ} {nM : Vec3 → Fin 4 → ℝ}
    (hf_cd : ContDiff ℝ 3 f)
    (hf_lt1 : ∀ y : Vec3, Real.sqrt (∑ i : Fin 3, (pderiv3 i f y) ^ 2) < 1)
    (hindM : InducesCauchyData4 minkowskiMetric4 Set.univ
      (fun _ => ![1, 0, 0, 0]) (fun x => mkSpacetimePt4 (f (Φ x)) (Φ x)) nM g0 k0)
    {U : Set SpacetimePt4} {g4 : Sym2Field4} {τ : SpacetimePt4 → ℝ}
    {ι : Vec3 → SpacetimePt4} {n0 : Vec3 → Fin 4 → ℝ}
    (hdev : IsGloballyHyperbolicVacuumDevelopment4 g0 k0 U g4 τ ι n0)
    {sgn L : ℝ} (hsgn : sgn = -1 ∨ sgn = 1) (hL : 0 < L)
    {p : SpacetimePt4} (hp : p ∈ U)
    (hheight : globalFlatMap4 (fun x => mkSpacetimePt4 (f (Φ x)) (Φ x)) nM hdev p 0 -
      f (spatialPart4 (globalFlatMap4 (fun x => mkSpacetimePt4 (f (Φ x)) (Φ x)) nM hdev p)) =
      - sgn * L) :
    let ιM : Vec3 → SpacetimePt4 := fun x => mkSpacetimePt4 (f (Φ x)) (Φ x)
    let W := verticalMinkowskiField4 (globalFlatFrame4 ιM nM hdev) sgn
    ContDiffOn ℝ 1 W U ∧
    L ∈ odeMaxDomain4 W U p ∧
    odeMaxTraj4 W U p L = ι (Φ.symm (spatialPart4 (globalFlatMap4 ιM nM hdev p))) := by
  intro ιM W
  let F := globalFlatFrame4 ιM nM hdev
  let Ψ := globalFlatMap4 ιM nM hdev
  have hlor : IsLorentzianMetric4 g4 U := hdev.vacuum.lorentzian
  obtain ⟨_, _, hΨ_slice, hF_cd2, _, hΨ_cd2, hΨ_pd, hF_gram, hF_fut⟩ :=
    globalFlatFrameMap4_props hg_smooth hk_smooth hvac hindM hdev
  obtain ⟨hW_cd2, hFW, hW_norm, hW_dτ⟩ :=
    verticalMinkowskiField4_props hlor hF_cd2 hF_gram hF_fut hsgn
  have hW_cd1 : ContDiffOn ℝ 1 W U := hW_cd2.of_le (by decide)
  obtain ⟨hV_cd2, hV_dτ, _, hV_norm_sq, _⟩ :=
    normalizedTimeVec4_props hdev.isOpen_U hdev.contDiff_g4 hlor hdev.contDiff_τ hdev.timelike_dτ
  have hV_cd1 : ContDiffOn ℝ 1 (normalizedTimeVec4 g4 τ) U := hV_cd2.of_le (by decide)
  let V_norm := normalizedTimeVec4 g4 τ
  obtain ⟨_, h0_J, hJ_conv, hγ0, hγ_d, _⟩ := odeMaxTraj4_props hdev.isOpen_U hW_cd1 hp
  let J := odeMaxDomain4 W U p
  let γ := odeMaxTraj4 W U p
  have hγ_cd2 : ContDiffOn ℝ 2 γ J := contDiffOn_two_odeMaxTraj4 hdev.isOpen_U hW_cd2 hp
  have hΨ_evol : ∀ t ∈ J, 0 ≤ t →
      Ψ (γ t) 0 = Ψ p 0 + sgn * t ∧ spatialPart4 (Ψ (γ t)) = spatialPart4 (Ψ p) := by
    intro t htJ ht_nn
    have hIcc_J : Icc (0 : ℝ) t ⊆ J := hJ_conv.ordConnected.out h0_J htJ
    have hcoord_evol : ∀ μ : Fin 4,
        Ψ (γ t) μ = Ψ p μ + t * (![sgn, 0, 0, 0] : Fin 4 → ℝ) μ := by
      intro μ
      rcases eq_or_lt_of_le ht_nn with rfl | ht_pos
      · dsimp only [γ]; rw [hγ0, zero_mul, add_zero]
      · let g_μ : ℝ → ℝ := fun s => Ψ (γ s) μ - (Ψ p μ + s * (![sgn, 0, 0, 0] : Fin 4 → ℝ) μ)
        have hg0 : g_μ 0 = 0 := by dsimp only [g_μ, γ]; rw [hγ0, zero_mul, add_zero, sub_self]
        have hg_d : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt g_μ 0 s := by
          intro s hs
          have hsJ : s ∈ J := hIcc_J hs
          have hd1 := hasDerivAt_flatMap_coord4 hdev.isOpen_U hΨ_cd2 hΨ_pd
            (hγ_d s hsJ).1 (hγ_d s hsJ).2 μ
          have hd2 : HasDerivAt (fun r : ℝ => Ψ p μ + r * (![sgn, 0, 0, 0] : Fin 4 → ℝ) μ)
              ((![sgn, 0, 0, 0] : Fin 4 → ℝ) μ) s :=
            ((hasDerivAt_const s (Ψ p μ)).add
              ((hasDerivAt_id s).mul_const ((![sgn, 0, 0, 0] : Fin 4 → ℝ) μ))).congr_deriv (by ring)
          refine (hd1.sub hd2).congr_deriv ?_
          have hmv : (∑ α : Fin 4, F (γ s) μ α * W (γ s) α) =
              ((F (γ s)).mulVec (fun α => W (γ s) α)) μ := rfl
          rw [hmv, hFW (γ s) (hγ_d s hsJ).1, sub_self]
        obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope g_μ ht_pos
          (fun s hs => (hg_d s hs).continuousAt.continuousWithinAt)
          (fun s hs => (hg_d s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
        rw [(hg_d c (Ioo_subset_Icc_self hc)).deriv, hg0, sub_zero, sub_zero] at hc_eq
        have hgt0 : g_μ t = 0 := (div_eq_zero_iff.mp hc_eq.symm).resolve_right (ne_of_gt ht_pos)
        dsimp only [g_μ] at hgt0
        linarith
    refine ⟨by simpa [mul_comm] using hcoord_evol 0, ?_⟩
    ext i
    have hi := hcoord_evol i.succ
    fin_cases i <;> simp [spatialPart4] at hi ⊢ <;> linarith
  obtain ⟨K_p, hKp_cpt, hKp_U, hKp_diamond⟩ := hdev.compact_causal_between_slice p hp
  have hud01 : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have htrap : ∀ u ∈ J ∩ Ico (0 : ℝ) L, γ u ∈ K_p := by
    intro u ⟨hu_J, hu_nn, hu_lt⟩
    have hIcc_u : Icc (0 : ℝ) u ⊆ J := hJ_conv.ordConnected.out h0_J hu_J
    let q := γ u
    have hq_U : q ∈ U := (hγ_d u hu_J).1
    obtain ⟨hΨ0_u, hΨsp_u⟩ := hΨ_evol u hu_J hu_nn
    obtain ⟨κ_u, hκ_u_pos, hsign_u⟩ :=
      globalFlatMap4_graph_height_sign4 hg_smooth hk_smooth hvac hf_cd hf_lt1 hindM hdev hq_U
    have hheight_u : τ q * κ_u = - sgn * (L - u) := by
      change τ (γ u) * κ_u = - sgn * (L - u)
      rw [← hsign_u]
      change Ψ (γ u) 0 - f (spatialPart4 (Ψ (γ u))) = - sgn * (L - u)
      rw [hΨ0_u, hΨsp_u]
      linarith [hheight]
    obtain ⟨hneg_Jq, hhit_q, _⟩ :=
      mem_odeMaxDomain_neg_tau_and_hit_slice hdev.isOpen_U hdev.contDiff_g4 hlor
        hdev.contDiff_τ hdev.timelike_dτ hdev.zero_set_τ hdev.cauchy_slice hq_U
    obtain ⟨_, h0_Jq, hJq_conv, hcq0, hcq_d, _⟩ := odeMaxTraj4_props hdev.isOpen_U hV_cd1 hq_U
    let c_q := odeMaxTraj4 V_norm U q
    have hcq_cd2 : ContDiffOn ℝ 2 c_q (odeMaxDomain4 V_norm U q) :=
      contDiffOn_two_odeMaxTraj4 hdev.isOpen_U hV_cd2 hq_U
    rcases hsgn with hsgn_neg | hsgn_pos
    · have hτq_pos : 0 < τ q := by
        rw [hsgn_neg] at hheight_u
        nlinarith [sub_pos.mpr hu_lt]
      have hIcc_cq : Icc (- τ q) 0 ⊆ odeMaxDomain4 V_norm U q :=
        hJq_conv.ordConnected.out hneg_Jq h0_Jq
      let γ₁ : ℝ → SpacetimePt4 := fun s => c_q ((s - 1) * τ q)
      let γ₂ : ℝ → SpacetimePt4 := fun s => γ ((1 - s) * u)
      have hmap₁ : MapsTo (fun s : ℝ => (s - 1) * τ q) (Icc (0 : ℝ) 1) (Icc (- τ q) 0) :=
        fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
      have hmap₂ : MapsTo (fun s : ℝ => (1 - s) * u) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) u) :=
        fun s hs => ⟨mul_nonneg (by linarith [hs.2]) hu_nn, by nlinarith [hs.1]⟩
      have hγ₁_cd : ContDiffOn ℝ 1 γ₁ (Icc (0 : ℝ) 1) :=
        ((hcq_cd2.of_le (by decide)).mono hIcc_cq).comp
          ((contDiff_id.sub contDiff_const).mul contDiff_const).contDiffOn hmap₁
      have hγ₂_cd : ContDiffOn ℝ 1 γ₂ (Icc (0 : ℝ) 1) :=
        ((hγ_cd2.of_le (by decide)).mono hIcc_u).comp
          ((contDiff_const.sub contDiff_id).mul contDiff_const).contDiffOn hmap₂
      have hγ₁_dw : ∀ s ∈ Icc (0 : ℝ) 1, ∀ α : Fin 4,
          derivWithin (fun r => γ₁ r α) (Icc (0 : ℝ) 1) s = τ q * V_norm (γ₁ s) α := by
        intro s hs α
        have hlin : HasDerivAt (fun r : ℝ => (r - 1) * τ q) (τ q) s :=
          (((hasDerivAt_id s).sub (hasDerivAt_const s 1)).mul_const (τ q)).congr_deriv (by ring)
        have h1 := (hcq_d ((s - 1) * τ q) (hIcc_cq (hmap₁ hs))).2.scomp s hlin
        change HasDerivAt γ₁ (τ q • V_norm (γ₁ s)) s at h1
        have h2 : HasDerivAt (fun r => γ₁ r α) ((τ q • V_norm (γ₁ s)) α) s :=
          (EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s h1
        rw [h2.hasDerivWithinAt.derivWithin (hud01 s hs)]
        simp [PiLp.smul_apply, smul_eq_mul]
      have hγ₂_dw : ∀ s ∈ Icc (0 : ℝ) 1, ∀ α : Fin 4,
          derivWithin (fun r => γ₂ r α) (Icc (0 : ℝ) 1) s = (- u) * W (γ₂ s) α := by
        intro s hs α
        have hlin : HasDerivAt (fun r : ℝ => (1 - r) * u) (- u) s :=
          (((hasDerivAt_const s 1).sub (hasDerivAt_id s)).mul_const u).congr_deriv (by ring)
        have h1 := (hγ_d ((1 - s) * u) (hIcc_u (hmap₂ hs))).2.scomp s hlin
        change HasDerivAt γ₂ ((- u) • W (γ₂ s)) s at h1
        have h2 : HasDerivAt (fun r => γ₂ r α) (((- u) • W (γ₂ s)) α) s :=
          (EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s h1
        rw [h2.hasDerivWithinAt.derivWithin (hud01 s hs)]
        simp [PiLp.smul_apply, smul_eq_mul]
      obtain ⟨hΓ0, hΓ_half, hΓ1, hΓ_cd, hΓ_U, hΓ_fut, hΓ_wide⟩ :=
        smoothConcatCurves4_props (g4 := g4) (U := U) (τ := τ) (q₀ := q) (ε := 0)
          hγ₁_cd hγ₂_cd
          (fun s hs => (hcq_d _ (hIcc_cq (hmap₁ hs))).1)
          (fun s hs => (hγ_d _ (hIcc_u (hmap₂ hs))).1)
          (by dsimp only [γ₁, c_q, V_norm]; rw [sub_self, zero_mul, hcq0])
          (by dsimp only [γ₂, q]; rw [sub_zero, one_mul])
          (fun s hs => by
            simp_rw [hγ₁_dw s hs]
            have hsum : (∑ α : Fin 4, pderivE4 α τ (γ₁ s) * (τ q * V_norm (γ₁ s) α)) =
                τ q * ∑ α : Fin 4, pderivE4 α τ (γ₁ s) * V_norm (γ₁ s) α := by
              simp only [Fin.sum_univ_four]; ring
            rw [hsum, hV_dτ (γ₁ s) (hcq_d _ (hIcc_cq (hmap₁ hs))).1, mul_one]
            exact le_of_lt hτq_pos)
          (fun s hs => by
            simp_rw [hγ₂_dw s hs]
            have hsum : (∑ α : Fin 4, pderivE4 α τ (γ₂ s) * ((- u) * W (γ₂ s) α)) =
                u * ((-1) * ∑ α : Fin 4, pderivE4 α τ (γ₂ s) * W (γ₂ s) α) := by
              simp only [Fin.sum_univ_four]; ring
            rw [hsum, ← hsgn_neg]
            exact mul_nonneg hu_nn (le_of_lt (hW_dτ (γ₂ s) (hγ_d _ (hIcc_u (hmap₂ hs))).1)))
          (fun s hs => by
            simp only [sq, zero_mul]
            simp_rw [hγ₁_dw s hs]
            have hquad :
                dotProduct (fun α => τ q * V_norm (γ₁ s) α)
                  ((g4 (γ₁ s)).mulVec (fun α => τ q * V_norm (γ₁ s) α)) =
                (τ q) ^ 2 * dotProduct (fun α => V_norm (γ₁ s) α)
                  ((g4 (γ₁ s)).mulVec (fun α => V_norm (γ₁ s) α)) := by
              dsimp only [dotProduct, Matrix.mulVec]; simp only [Fin.sum_univ_four]; ring
            rw [hquad, hV_norm_sq (γ₁ s) (hcq_d _ (hIcc_cq (hmap₁ hs))).1]
            exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
              (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)))
          (fun s hs => by
            simp only [sq, zero_mul]
            simp_rw [hγ₂_dw s hs]
            have hquad :
                dotProduct (fun α => (- u) * W (γ₂ s) α)
                  ((g4 (γ₂ s)).mulVec (fun α => (- u) * W (γ₂ s) α)) =
                u ^ 2 * dotProduct (fun α => W (γ₂ s) α)
                  ((g4 (γ₂ s)).mulVec (fun α => W (γ₂ s) α)) := by
              dsimp only [dotProduct, Matrix.mulVec]; simp only [Fin.sum_univ_four]; ring
            rw [hquad, hW_norm (γ₂ s) (hγ_d _ (hIcc_u (hmap₂ hs))).1]
            nlinarith [sq_nonneg u])
      have hmem := hKp_diamond (smoothConcatCurves4 γ₁ γ₂ q) 0 1 zero_le_one hΓ_cd hΓ_U
        (Or.inl ⟨by rw [hΓ0]; dsimp only [γ₁, c_q, V_norm]; rw [show (0 - 1) * τ q = - τ q by ring]; exact hhit_q,
                 by rw [hΓ1]; dsimp only [γ₂, γ]; rw [sub_self, zero_mul, hγ0]⟩)
        hΓ_fut
        (fun s hs => by simpa only [sq, zero_mul] using hΓ_wide s hs)
        (1 / 2) ⟨by norm_num, by norm_num⟩
      rwa [hΓ_half] at hmem
    · have hτq_neg : τ q < 0 := by
        rw [hsgn_pos] at hheight_u
        nlinarith [sub_pos.mpr hu_lt]
      have hIcc_cq : Icc (0 : ℝ) (- τ q) ⊆ odeMaxDomain4 V_norm U q :=
        hJq_conv.ordConnected.out h0_Jq hneg_Jq
      let γ₁ : ℝ → SpacetimePt4 := fun s => γ (s * u)
      let γ₂ : ℝ → SpacetimePt4 := fun s => c_q (s * (- τ q))
      have hmap₁ : MapsTo (fun s : ℝ => s * u) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) u) :=
        fun s hs => ⟨mul_nonneg hs.1 hu_nn, by nlinarith [hs.2]⟩
      have hmap₂ : MapsTo (fun s : ℝ => s * (- τ q)) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) (- τ q)) :=
        fun s hs => ⟨mul_nonneg hs.1 (by linarith), by nlinarith [hs.2]⟩
      have hγ₁_cd : ContDiffOn ℝ 1 γ₁ (Icc (0 : ℝ) 1) :=
        ((hγ_cd2.of_le (by decide)).mono hIcc_u).comp
          (contDiff_id.mul contDiff_const).contDiffOn hmap₁
      have hγ₂_cd : ContDiffOn ℝ 1 γ₂ (Icc (0 : ℝ) 1) :=
        ((hcq_cd2.of_le (by decide)).mono hIcc_cq).comp
          (contDiff_id.mul contDiff_const).contDiffOn hmap₂
      have hγ₁_dw : ∀ s ∈ Icc (0 : ℝ) 1, ∀ α : Fin 4,
          derivWithin (fun r => γ₁ r α) (Icc (0 : ℝ) 1) s = u * W (γ₁ s) α := by
        intro s hs α
        have hlin : HasDerivAt (fun r : ℝ => r * u) u s :=
          ((hasDerivAt_id s).mul_const u).congr_deriv (one_mul u)
        have h1 := (hγ_d (s * u) (hIcc_u (hmap₁ hs))).2.scomp s hlin
        change HasDerivAt γ₁ (u • W (γ₁ s)) s at h1
        have h2 : HasDerivAt (fun r => γ₁ r α) ((u • W (γ₁ s)) α) s :=
          (EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s h1
        rw [h2.hasDerivWithinAt.derivWithin (hud01 s hs)]
        simp [PiLp.smul_apply, smul_eq_mul]
      have hγ₂_dw : ∀ s ∈ Icc (0 : ℝ) 1, ∀ α : Fin 4,
          derivWithin (fun r => γ₂ r α) (Icc (0 : ℝ) 1) s = (- τ q) * V_norm (γ₂ s) α := by
        intro s hs α
        have hlin : HasDerivAt (fun r : ℝ => r * (- τ q)) (- τ q) s :=
          ((hasDerivAt_id s).mul_const (- τ q)).congr_deriv (one_mul (- τ q))
        have h1 := (hcq_d (s * (- τ q)) (hIcc_cq (hmap₂ hs))).2.scomp s hlin
        change HasDerivAt γ₂ ((- τ q) • V_norm (γ₂ s)) s at h1
        have h2 : HasDerivAt (fun r => γ₂ r α) (((- τ q) • V_norm (γ₂ s)) α) s :=
          (EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s h1
        rw [h2.hasDerivWithinAt.derivWithin (hud01 s hs)]
        simp [PiLp.smul_apply, smul_eq_mul]
      obtain ⟨hΓ0, hΓ_half, hΓ1, hΓ_cd, hΓ_U, hΓ_fut, hΓ_wide⟩ :=
        smoothConcatCurves4_props (g4 := g4) (U := U) (τ := τ) (q₀ := q) (ε := 0)
          hγ₁_cd hγ₂_cd
          (fun s hs => (hγ_d _ (hIcc_u (hmap₁ hs))).1)
          (fun s hs => (hcq_d _ (hIcc_cq (hmap₂ hs))).1)
          (by dsimp only [γ₁, q]; rw [one_mul])
          (by dsimp only [γ₂, c_q, V_norm]; rw [zero_mul, hcq0])
          (fun s hs => by
            simp_rw [hγ₁_dw s hs]
            have hsum : (∑ α : Fin 4, pderivE4 α τ (γ₁ s) * (u * W (γ₁ s) α)) =
                u * (1 * ∑ α : Fin 4, pderivE4 α τ (γ₁ s) * W (γ₁ s) α) := by
              simp only [Fin.sum_univ_four]; ring
            rw [hsum, ← hsgn_pos]
            exact mul_nonneg hu_nn (le_of_lt (hW_dτ (γ₁ s) (hγ_d _ (hIcc_u (hmap₁ hs))).1)))
          (fun s hs => by
            simp_rw [hγ₂_dw s hs]
            have hsum : (∑ α : Fin 4, pderivE4 α τ (γ₂ s) * ((- τ q) * V_norm (γ₂ s) α)) =
                (- τ q) * ∑ α : Fin 4, pderivE4 α τ (γ₂ s) * V_norm (γ₂ s) α := by
              simp only [Fin.sum_univ_four]; ring
            rw [hsum, hV_dτ (γ₂ s) (hcq_d _ (hIcc_cq (hmap₂ hs))).1, mul_one]
            linarith)
          (fun s hs => by
            simp only [sq, zero_mul]
            simp_rw [hγ₁_dw s hs]
            have hquad :
                dotProduct (fun α => u * W (γ₁ s) α)
                  ((g4 (γ₁ s)).mulVec (fun α => u * W (γ₁ s) α)) =
                u ^ 2 * dotProduct (fun α => W (γ₁ s) α)
                  ((g4 (γ₁ s)).mulVec (fun α => W (γ₁ s) α)) := by
              dsimp only [dotProduct, Matrix.mulVec]; simp only [Fin.sum_univ_four]; ring
            rw [hquad, hW_norm (γ₁ s) (hγ_d _ (hIcc_u (hmap₁ hs))).1]
            nlinarith [sq_nonneg u])
          (fun s hs => by
            simp only [sq, zero_mul]
            simp_rw [hγ₂_dw s hs]
            have hquad :
                dotProduct (fun α => (- τ q) * V_norm (γ₂ s) α)
                  ((g4 (γ₂ s)).mulVec (fun α => (- τ q) * V_norm (γ₂ s) α)) =
                (- τ q) ^ 2 * dotProduct (fun α => V_norm (γ₂ s) α)
                  ((g4 (γ₂ s)).mulVec (fun α => V_norm (γ₂ s) α)) := by
              dsimp only [dotProduct, Matrix.mulVec]; simp only [Fin.sum_univ_four]; ring
            rw [hquad, hV_norm_sq (γ₂ s) (hcq_d _ (hIcc_cq (hmap₂ hs))).1]
            exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
              (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)))
      have hmem := hKp_diamond (smoothConcatCurves4 γ₁ γ₂ q) 0 1 zero_le_one hΓ_cd hΓ_U
        (Or.inr ⟨by rw [hΓ0]; dsimp only [γ₁, γ]; rw [zero_mul, hγ0],
                 by rw [hΓ1]; dsimp only [γ₂, c_q, V_norm]; rw [one_mul]; exact hhit_q⟩)
        hΓ_fut
        (fun s hs => by simpa only [sq, zero_mul] using hΓ_wide s hs)
        (1 / 2) ⟨by norm_num, by norm_num⟩
      rwa [hΓ_half] at hmem
  have hL_J : L ∈ J :=
    odeMaxDomain_mem_of_trapped_in_compact4 hdev.isOpen_U hW_cd1 hp hKp_cpt hKp_U hL htrap
  have hγL_U : γ L ∈ U := (hγ_d L hL_J).1
  obtain ⟨hΨ0_L, hΨsp_L⟩ := hΨ_evol L hL_J (le_of_lt hL)
  obtain ⟨κ_L, hκ_L_pos, hsign_L⟩ :=
    globalFlatMap4_graph_height_sign4 hg_smooth hk_smooth hvac hf_cd hf_lt1 hindM hdev hγL_U
  have hτL_zero : τ (γ L) = 0 := by
    have h0 : τ (γ L) * κ_L = 0 := by
      rw [← hsign_L]
      change Ψ (γ L) 0 - f (spatialPart4 (Ψ (γ L))) = 0
      rw [hΨ0_L, hΨsp_L]
      linarith [hheight]
    nlinarith
  have hmem_range : γ L ∈ Set.range ι := by
    rw [← hdev.zero_set_τ]; exact ⟨hγL_U, hτL_zero⟩
  obtain ⟨x_L, hx_L⟩ := hmem_range
  have hΦ_eq : Φ x_L = spatialPart4 (Ψ p) := by
    have h1 : spatialPart4 (Ψ (ι x_L)) = spatialPart4 (Ψ (γ L)) := by rw [hx_L]
    rw [hΨsp_L] at h1
    dsimp only [Ψ, ιM] at h1 ⊢
    rw [hΨ_slice x_L] at h1
    rwa [(mkSpacetimePt4_zero_and_spatial (f (Φ x_L)) (Φ x_L)).2] at h1
  have hx_eq : x_L = Φ.symm (spatialPart4 (Ψ p)) := by
    rw [← hΦ_eq]; exact (Φ.symm_apply_apply x_L).symm
  refine ⟨hW_cd1, hL_J, ?_⟩
  change γ L = ι (Φ.symm (spatialPart4 (Ψ p)))
  rw [← hx_L, hx_eq]

/-- **Global Injectivity of `globalFlatMap4` on `U`**: `Set.InjOn Ψ U`. -/
private lemma globalFlatMap4_injOn4
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => k0 x i j))
    (hvac : SatisfiesVacuumConstraints3 g0 k0 Set.univ)
    {Φ : Vec3 ≃ Vec3} {f : Vec3 → ℝ} {nM : Vec3 → Fin 4 → ℝ}
    (hf_cd : ContDiff ℝ 3 f)
    (hf_lt1 : ∀ y : Vec3, Real.sqrt (∑ i : Fin 3, (pderiv3 i f y) ^ 2) < 1)
    (hindM : InducesCauchyData4 minkowskiMetric4 Set.univ
      (fun _ => ![1, 0, 0, 0]) (fun x => mkSpacetimePt4 (f (Φ x)) (Φ x)) nM g0 k0)
    {U : Set SpacetimePt4} {g4 : Sym2Field4} {τ : SpacetimePt4 → ℝ}
    {ι : Vec3 → SpacetimePt4} {n0 : Vec3 → Fin 4 → ℝ}
    (hdev : IsGloballyHyperbolicVacuumDevelopment4 g0 k0 U g4 τ ι n0) :
    Set.InjOn (globalFlatMap4 (fun x => mkSpacetimePt4 (f (Φ x)) (Φ x)) nM hdev) U := by
  let ιM : Vec3 → SpacetimePt4 := fun x => mkSpacetimePt4 (f (Φ x)) (Φ x)
  let Ψ := globalFlatMap4 ιM nM hdev
  obtain ⟨_, _, hΨ_slice, _, _, _, _, _, _⟩ :=
    globalFlatFrameMap4_props hg_smooth hk_smooth hvac hindM hdev
  intro p₁ hp₁ p₂ hp₂ hΨ_eq
  let H_star : ℝ := Ψ p₁ 0 - f (spatialPart4 (Ψ p₁))
  have hH₂ : Ψ p₂ 0 - f (spatialPart4 (Ψ p₂)) = H_star := by
    dsimp only [H_star, Ψ, ιM]; rw [hΨ_eq]
  rcases lt_trichotomy H_star 0 with hneg | hzero | hpos
  · let L : ℝ := - H_star
    have hL : 0 < L := neg_pos.mpr hneg
    obtain ⟨hW_cd1, hL₁, hhit₁⟩ :=
      vertical_minkowski_flow_hits_slice4 hg_smooth hk_smooth hvac hf_cd hf_lt1 hindM hdev
        (sgn := 1) (L := L) (Or.inr rfl) hL hp₁ (by dsimp only [L, H_star, Ψ, ιM]; ring)
    obtain ⟨_, hL₂, hhit₂⟩ :=
      vertical_minkowski_flow_hits_slice4 hg_smooth hk_smooth hvac hf_cd hf_lt1 hindM hdev
        (sgn := 1) (L := L) (Or.inr rfl) hL hp₂ (by dsimp only [L, Ψ, ιM] at hH₂ ⊢; linarith)
    let W := verticalMinkowskiField4 (globalFlatFrame4 ιM nM hdev) 1
    obtain ⟨_, h0₁, hconv₁, hγ₁0, hγ₁_d, _⟩ := odeMaxTraj4_props hdev.isOpen_U hW_cd1 hp₁
    obtain ⟨_, h0₂, hconv₂, hγ₂0, hγ₂_d, _⟩ := odeMaxTraj4_props hdev.isOpen_U hW_cd1 hp₂
    have hIcc₁ : Icc (0 : ℝ) L ⊆ odeMaxDomain4 W U p₁ := hconv₁.ordConnected.out h0₁ hL₁
    have hIcc₂ : Icc (0 : ℝ) L ⊆ odeMaxDomain4 W U p₂ := hconv₂.ordConnected.out h0₂ hL₂
    have heq_all := ode_unique_on_Icc4 hdev.isOpen_U hW_cd1 (A := 0) (B := L) (t₀ := L)
      ⟨le_of_lt hL, le_rfl⟩
      (fun t ht => (hγ₁_d t (hIcc₁ ht)).2.hasDerivWithinAt)
      (fun t ht => (hγ₁_d t (hIcc₁ ht)).1)
      (fun t ht => (hγ₂_d t (hIcc₂ ht)).2.hasDerivWithinAt)
      (fun t ht => (hγ₂_d t (hIcc₂ ht)).1)
      (by rw [hhit₁, hhit₂]; exact congrArg (fun z => ι (Φ.symm (spatialPart4 z))) hΨ_eq)
      0 ⟨le_rfl, le_of_lt hL⟩
    rwa [hγ₁0, hγ₂0] at heq_all
  · obtain ⟨κ₁, hκ₁_pos, hsign₁⟩ :=
      globalFlatMap4_graph_height_sign4 hg_smooth hk_smooth hvac hf_cd hf_lt1 hindM hdev hp₁
    obtain ⟨κ₂, hκ₂_pos, hsign₂⟩ :=
      globalFlatMap4_graph_height_sign4 hg_smooth hk_smooth hvac hf_cd hf_lt1 hindM hdev hp₂
    have hτ₁ : τ p₁ = 0 := by dsimp only [H_star, Ψ, ιM] at hzero; nlinarith [hsign₁, hzero]
    have hτ₂ : τ p₂ = 0 := by dsimp only [Ψ, ιM] at hH₂; nlinarith [hsign₂, hH₂, hzero]
    have hr₁ : p₁ ∈ Set.range ι := by rw [← hdev.zero_set_τ]; exact ⟨hp₁, hτ₁⟩
    have hr₂ : p₂ ∈ Set.range ι := by rw [← hdev.zero_set_τ]; exact ⟨hp₂, hτ₂⟩
    obtain ⟨x₁, rfl⟩ := hr₁
    obtain ⟨x₂, rfl⟩ := hr₂
    have hsp : Φ x₁ = Φ x₂ := by
      have h1 : spatialPart4 (globalFlatMap4 (fun x => mkSpacetimePt4 (f (Φ x)) (Φ x)) nM hdev (ι x₁)) =
          spatialPart4 (globalFlatMap4 (fun x => mkSpacetimePt4 (f (Φ x)) (Φ x)) nM hdev (ι x₂)) :=
        congrArg spatialPart4 hΨ_eq
      rw [hΨ_slice x₁, hΨ_slice x₂] at h1
      rwa [(mkSpacetimePt4_zero_and_spatial _ _).2,
           (mkSpacetimePt4_zero_and_spatial _ _).2] at h1
    rw [Φ.injective hsp]
  · let L : ℝ := H_star
    have hL : 0 < L := hpos
    obtain ⟨hW_cd1, hL₁, hhit₁⟩ :=
      vertical_minkowski_flow_hits_slice4 hg_smooth hk_smooth hvac hf_cd hf_lt1 hindM hdev
        (sgn := -1) (L := L) (Or.inl rfl) hL hp₁ (by dsimp only [L, H_star, Ψ, ιM]; ring)
    obtain ⟨_, hL₂, hhit₂⟩ :=
      vertical_minkowski_flow_hits_slice4 hg_smooth hk_smooth hvac hf_cd hf_lt1 hindM hdev
        (sgn := -1) (L := L) (Or.inl rfl) hL hp₂ (by dsimp only [L, Ψ, ιM] at hH₂ ⊢; linarith)
    let W := verticalMinkowskiField4 (globalFlatFrame4 ιM nM hdev) (-1)
    obtain ⟨_, h0₁, hconv₁, hγ₁0, hγ₁_d, _⟩ := odeMaxTraj4_props hdev.isOpen_U hW_cd1 hp₁
    obtain ⟨_, h0₂, hconv₂, hγ₂0, hγ₂_d, _⟩ := odeMaxTraj4_props hdev.isOpen_U hW_cd1 hp₂
    have hIcc₁ : Icc (0 : ℝ) L ⊆ odeMaxDomain4 W U p₁ := hconv₁.ordConnected.out h0₁ hL₁
    have hIcc₂ : Icc (0 : ℝ) L ⊆ odeMaxDomain4 W U p₂ := hconv₂.ordConnected.out h0₂ hL₂
    have heq_all := ode_unique_on_Icc4 hdev.isOpen_U hW_cd1 (A := 0) (B := L) (t₀ := L)
      ⟨le_of_lt hL, le_rfl⟩
      (fun t ht => (hγ₁_d t (hIcc₁ ht)).2.hasDerivWithinAt)
      (fun t ht => (hγ₁_d t (hIcc₁ ht)).1)
      (fun t ht => (hγ₂_d t (hIcc₂ ht)).2.hasDerivWithinAt)
      (fun t ht => (hγ₂_d t (hIcc₂ ht)).1)
      (by rw [hhit₁, hhit₂]; exact congrArg (fun z => ι (Φ.symm (spatialPart4 z))) hΨ_eq)
      0 ⟨le_rfl, le_of_lt hL⟩
    rwa [hγ₁0, hγ₂0] at heq_all

/-- **Global Coordinate-Invariant Minkowski Isometric Embedding & Non-Trapping Theorem**:
Whenever `(g₀, k₀)` embeds isometrically as a spacelike `C³` graph `Σ_f = {(f(Φ x), Φ x)}`
(`|∇f(y)|_e < 1` everywhere on `ℝ³`) in flat 4D Minkowski spacetime `(ℝ^{1+3}, m)`, *every*
coordinate-invariant `C³` 4D globally hyperbolic Einstein vacuum development
`IsGloballyHyperbolicVacuumDevelopment4 g0 k0 U g4 τ ι n0` is Riemann-flat (`riemann4 g4 ≡ 0`),
admits a **globally injective** `C²` time-orientation-preserving isometric embedding
`Ψ : (U, g^{(4)}) → (ℝ^{1+3}, m)` (`IsTimeOrientedIsometricEmbedding4`) extending
`Ψ(ι x) = (f(Φ x), Φ x)` and mapping `{p ∈ U | 0 ≤ τ p}` into `J^+_M(Σ_f) = {q | f(q_sp) ≤ q⁰}`,
and contains *no* embedded compact `C²` spacelike future-trapped `2`-surface `S`. -/
theorem globallyHyperbolicVacuum_minkowskiGraph_rigidity_and_nonTrapping
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => k0 x i j))
    (hvac : SatisfiesVacuumConstraints3 g0 k0 Set.univ)
    {Φ : Vec3 ≃ Vec3} {f : Vec3 → ℝ} {nM : Vec3 → Fin 4 → ℝ}
    (hf_cd : ContDiff ℝ 3 f)
    (hf_lt1 : ∀ y : Vec3, Real.sqrt (∑ i : Fin 3, (pderiv3 i f y) ^ 2) < 1)
    (hindM : InducesCauchyData4 minkowskiMetric4 Set.univ
      (fun _ => ![1, 0, 0, 0]) (fun x => mkSpacetimePt4 (f (Φ x)) (Φ x)) nM g0 k0)
    {U : Set SpacetimePt4} {g4 : Sym2Field4} {τ : SpacetimePt4 → ℝ}
    {ι : Vec3 → SpacetimePt4} {n0 : Vec3 → Fin 4 → ℝ}
    (hdev : IsGloballyHyperbolicVacuumDevelopment4 g0 k0 U g4 τ ι n0) :
    let T_time : SpacetimePt4 → Fin 4 → ℝ :=
      fun p μ => - ∑ ν : Fin 4, (g4 p)⁻¹ μ ν * pderivE4 ν τ p
    (∀ p ∈ U, ∀ ρ σ α β : Fin 4, riemann4 g4 p ρ σ α β = 0) ∧
    (∃ Ψ : SpacetimePt4 → SpacetimePt4,
      IsTimeOrientedIsometricEmbedding4 g4 U T_time
        minkowskiMetric4 Set.univ (fun _ => ![1, 0, 0, 0]) Ψ ∧
      (∀ x : Vec3, Ψ (ι x) = mkSpacetimePt4 (f (Φ x)) (Φ x)) ∧
      (∀ p ∈ U, 0 < ∑ α : Fin 4, pderivE4 α (fun q => Ψ q 0) p * T_time p α) ∧
      (∀ p ∈ U, 0 ≤ τ p → f (spatialPart4 (Ψ p)) ≤ Ψ p 0)) ∧
    (∀ S : Set SpacetimePt4, ¬ IsEmbeddedSpacetimeTrappedSurface4 g4 U T_time S) := by
  intro T_time
  let ιM : Vec3 → SpacetimePt4 := fun x => mkSpacetimePt4 (f (Φ x)) (Φ x)
  let F := globalFlatFrame4 ιM nM hdev
  let Ψ := globalFlatMap4 ιM nM hdev
  have hlor : IsLorentzianMetric4 g4 U := hdev.vacuum.lorentzian
  obtain ⟨hR_zero, _, hΨ_slice, _, _, hΨ_cd2, hΨ_pd, hF_gram, hF_fut⟩ :=
    globalFlatFrameMap4_props hg_smooth hk_smooth hvac hindM hdev
  have hinj : Set.InjOn Ψ U :=
    globalFlatMap4_injOn4 hg_smooth hk_smooth hvac hf_cd hf_lt1 hindM hdev
  have hpull : ∀ p ∈ U, ∀ α β : Fin 4,
      g4 p α β = ∑ μ : Fin 4, ∑ ν : Fin 4,
        minkowskiMetric4 0 μ ν *
          pderivE4 α (fun q => Ψ q μ) p *
          pderivE4 β (fun q => Ψ q ν) p := by
    intro p hp α β
    have hg_eq : ((F p)ᵀ * minkowskiMetric4 0 * F p) α β = g4 p α β :=
      congrFun (congrFun (hF_gram p hp) α) β
    have hmat_exp : ((F p)ᵀ * minkowskiMetric4 0 * F p) α β =
        ∑ μ : Fin 4, ∑ ν : Fin 4, minkowskiMetric4 0 μ ν * F p μ α * F p ν β := by
      dsimp only [Matrix.mul_apply, Matrix.transpose_apply]
      simp only [Fin.sum_univ_four]; ring
    rw [← hg_eq, hmat_exp]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    dsimp only [Ψ, F, ιM]
    rw [hΨ_pd p hp μ α, hΨ_pd p hp ν β]
  have hT_fut : ∀ p ∈ U, 0 < ∑ α : Fin 4, pderivE4 α (fun q => Ψ q 0) p * T_time p α := by
    intro p hp
    refine lt_of_lt_of_eq (hF_fut p hp) ?_
    refine Finset.sum_congr rfl fun α _ => ?_
    dsimp only [Ψ, ιM, T_time]
    rw [hΨ_pd p hp 0 α]
  have htime_orient : ∀ p ∈ U,
      dotProduct (fun μ => ∑ α : Fin 4, pderivE4 α (fun q => Ψ q μ) p * T_time p α)
        ((minkowskiMetric4 (Ψ p)).mulVec ((fun _ => (![1, 0, 0, 0] : Fin 4 → ℝ)) (Ψ p))) < 0 := by
    intro p hp
    have hpos := hT_fut p hp
    rw [Fin.sum_univ_four] at hpos
    dsimp only [minkowskiMetric4, dotProduct, Matrix.mulVec, Matrix.diagonal]
    simp only [Fin.sum_univ_four]; norm_num
    linarith
  have hJplus : ∀ p ∈ U, 0 ≤ τ p → f (spatialPart4 (Ψ p)) ≤ Ψ p 0 := by
    intro p hp hτ_nn
    obtain ⟨κ_p, hκ_p_pos, hsign_p⟩ :=
      globalFlatMap4_graph_height_sign4 hg_smooth hk_smooth hvac hf_cd hf_lt1 hindM hdev hp
    have : 0 ≤ Ψ p 0 - f (spatialPart4 (Ψ p)) := by
      dsimp only [Ψ, ιM]
      rw [hsign_p]; exact mul_nonneg hτ_nn (le_of_lt hκ_p_pos)
    linarith
  have hT_timelike : ∀ p ∈ U, dotProduct (T_time p) ((g4 p).mulVec (T_time p)) < 0 := by
    intro p hp
    have hinv_g := (g4_mul_inv_of_lorentzian hlor hp).1
    have hsym_g := (hlor.symm p hp).eq
    have h1 : ∀ β : Fin 4, ((g4 p).mulVec (T_time p)) β = - pderivE4 β τ p := by
      intro β
      dsimp only [T_time, Matrix.mulVec, dotProduct]
      have hmul : (∑ α : Fin 4, g4 p β α * (- ∑ ν : Fin 4, (g4 p)⁻¹ α ν * pderivE4 ν τ p)) =
          - ∑ ν : Fin 4, ((g4 p * (g4 p)⁻¹) β ν) * pderivE4 ν τ p := by
        simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
      rw [hmul, hinv_g]; simp [Matrix.one_apply]
    have hinv_sym : ∀ α ν : Fin 4, (g4 p)⁻¹ α ν = (g4 p)⁻¹ ν α := by
      intro α ν
      have : ((g4 p)⁻¹)ᵀ = (g4 p)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hsym_g]
      exact congrFun (congrFun this ν) α
    have heq_t : dotProduct (T_time p) ((g4 p).mulVec (T_time p)) =
        ∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * pderivE4 α τ p * pderivE4 β τ p := by
      dsimp only [dotProduct]; simp_rw [h1]; dsimp only [T_time]
      simp only [Fin.sum_univ_four,
        hinv_sym 1 0, hinv_sym 2 0, hinv_sym 3 0,
        hinv_sym 2 1, hinv_sym 3 1, hinv_sym 3 2]
      ring
    rw [heq_t]
    exact hdev.timelike_dτ p hp
  have hiso : IsTimeOrientedIsometricEmbedding4 g4 U T_time
      minkowskiMetric4 Set.univ (fun _ => ![1, 0, 0, 0]) Ψ :=
    { mapsTo := fun _ _ => Set.mem_univ _
      injOn := hinj
      contDiffOn := hΨ_cd2
      metric_pullback := fun p hp α β => hpull p hp α β
      time_orientation := htime_orient }
  have hnotrap : ∀ S : Set SpacetimePt4, ¬ IsEmbeddedSpacetimeTrappedSurface4 g4 U T_time S :=
    fun S => no_embeddedSpacetimeTrappedSurface4_of_localIsometry_minkowski
      g4 U T_time Ψ hdev.isOpen_U hlor hΨ_cd2 hpull hT_timelike hT_fut S
  exact ⟨hR_zero, ⟨Ψ, hiso, hΨ_slice, hT_fut, hJplus⟩, hnotrap⟩

end TruthMines.LukMoschidisProblem22
end
