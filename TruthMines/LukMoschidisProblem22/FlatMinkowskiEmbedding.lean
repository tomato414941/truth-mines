module

public import TruthMines.LukMoschidisProblem22.BelRobinsonNonTrapping

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Matrix Set
open scoped ContDiff ENNReal NNReal Real Topology

namespace TruthMines.LukMoschidisProblem22

open TruthMines.VacuumTrappedSurfaces

/-! ### 3. Flat parallel transport, Minkowski isometric embedding, and global injectivity -/

/-- Initial `4 × 4` Minkowski frame transition matrix `F₀(x) = E_M(x) (E(x))⁻¹` along the Cauchy
hypersurface `ι : ℝ³ → U`, mapping `n₀(x) ↦ n_M(x)` and `∂_a ι(x) ↦ ∂_a ι_M(x)`. -/
def initialSliceIsoFrame4
    (ιM : Vec3 → SpacetimePt4) (nM : Vec3 → Fin 4 → ℝ)
    (ι : Vec3 → SpacetimePt4) (n0 : Vec3 → Fin 4 → ℝ) (x : Vec3) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  sliceFrame4 ιM nM x * (sliceFrame4 ι n0 x)⁻¹

private lemma contDiff_det_vec3 {n : WithTop ℕ∞}
    {M : Vec3 → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ α β : Fin 4, ContDiff ℝ n (fun x => M x α β)) :
    ContDiff ℝ n (fun x => (M x).det) := by
  have hdet_eq : (fun x => (M x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 4, M x (σ i) i := by
    ext x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq]
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  have hprod : ∀ (s : Finset (Fin 4)),
      ContDiff ℝ n (fun x => ∏ i ∈ s, M x (σ i) i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using contDiff_const
    | @insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact (hM (σ a) a).mul ih
  exact hprod Finset.univ

private lemma contDiff_inv_matrix_vec3 {n : WithTop ℕ∞}
    {M : Vec3 → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ α β : Fin 4, ContDiff ℝ n (fun x => M x α β))
    (hdet : ∀ x : Vec3, (M x).det ≠ 0) :
    ∀ α β : Fin 4, ContDiff ℝ n (fun x => (M x)⁻¹ α β) := by
  intro α β
  have hdet_cd : ContDiff ℝ n (fun x => (M x).det) := contDiff_det_vec3 hM
  have hadj_cd : ContDiff ℝ n (fun x => (M x).adjugate α β) := by
    have hadj_eq : (fun x => (M x).adjugate α β) =
        fun x => ((M x).updateRow β (Pi.single α 1)).det := by
      ext x; rw [Matrix.adjugate_apply]
    rw [hadj_eq]
    refine contDiff_det_vec3 fun i j => ?_
    by_cases hi : i = β
    · subst hi
      have : (fun x => (M x).updateRow i (Pi.single α 1) i j) =
          fun _ => (Pi.single α (1 : ℝ) : Fin 4 → ℝ) j := by
        ext x; simp [Matrix.updateRow_self]
      rw [this]; exact contDiff_const
    · have : (fun x => (M x).updateRow β (Pi.single α 1) i j) = fun x => M x i j := by
        ext x; simp [Matrix.updateRow_ne hi]
      rw [this]; exact hM i j
  have hfn : (fun x => (M x)⁻¹ α β) =
      fun x => ((M x).det)⁻¹ * (M x).adjugate α β := by
    ext x
    have hinv_mat : (M x)⁻¹ = ((M x).det)⁻¹ • (M x).adjugate := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    have h2 := congrFun (congrFun hinv_mat α) β
    simpa [Matrix.smul_apply, smul_eq_mul] using h2
  rw [hfn]
  exact (hdet_cd.inv hdet).mul hadj_cd

lemma cauchy_three_dot4 {a0 a1 a2 b0 b1 b2 : ℝ} :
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

lemma initialSliceIsoFrame4_props
    {g0 k0 : Sym2Field3} (hg0 : IsRiemannianMetric3 g0 Set.univ)
    {ιM : Vec3 → SpacetimePt4} {nM : Vec3 → Fin 4 → ℝ}
    (hindM : InducesCauchyData4 minkowskiMetric4 Set.univ (fun _ => ![1, 0, 0, 0]) ιM nM g0 k0)
    {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {τ : SpacetimePt4 → ℝ}
    (htimelike : ∀ p ∈ U,
      ∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * pderivE4 α τ p * pderivE4 β τ p < 0)
    {ι : Vec3 → SpacetimePt4} {n0 : Vec3 → Fin 4 → ℝ}
    (hind : InducesCauchyData4 g4 U
      (fun p μ => - ∑ ν : Fin 4, (g4 p)⁻¹ μ ν * pderivE4 ν τ p) ι n0 g0 k0) :
    let F₀ := initialSliceIsoFrame4 ιM nM ι n0
    (∀ μ α : Fin 4, ContDiff ℝ 2 (fun x => F₀ x μ α)) ∧
    (∀ x : Vec3, (F₀ x)ᵀ * minkowskiMetric4 0 * F₀ x = g4 (ι x)) ∧
    (∀ x : Vec3, (F₀ x).mulVec (n0 x) = nM x) ∧
    (∀ (x : Vec3) (a : Fin 3),
      (F₀ x).mulVec (fun α => pderiv3 a (fun y => ι y α) x) =
        fun μ => pderiv3 a (fun y => ιM y μ) x) ∧
    (∀ x : Vec3,
      0 < ∑ α : Fin 4, F₀ x 0 α * (- ∑ ν : Fin 4, (g4 (ι x))⁻¹ α ν * pderivE4 ν τ (ι x))) ∧
    (∀ (x : Vec3) (a : Fin 3) (μ α : Fin 4),
      pderiv3 a (fun y => F₀ y μ α) x =
        ∑ ρ : Fin 4, F₀ x μ ρ *
          ∑ γ : Fin 4, christoffel4 g4 (ι x) ρ γ α * pderiv3 a (fun y => ι y γ) x) := by
  intro F₀
  have hlorM := satisfiesEinsteinVacuum4_minkowskiMetric4.lorentzian
  have hEM_cd : ∀ α B : Fin 4, ContDiff ℝ 2 (fun x => sliceFrame4 ιM nM x α B) := by
    intro α B
    refine Fin.cases ?_ (fun i => ?_) B
    · simpa [sliceFrame4] using hindM.contDiff_n α
    · have hc3 : ContDiff ℝ 3 (fun y => ιM y α) :=
        ((EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp hindM.contDiff_ι
      simpa [sliceFrame4] using contDiff_pderiv3_br4 (n := 2) hc3 i
  have hE_cd : ∀ α B : Fin 4, ContDiff ℝ 2 (fun x => sliceFrame4 ι n0 x α B) := by
    intro α B
    refine Fin.cases ?_ (fun i => ?_) B
    · simpa [sliceFrame4] using hind.contDiff_n α
    · have hc3 : ContDiff ℝ 3 (fun y => ι y α) :=
        ((EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp hind.contDiff_ι
      simpa [sliceFrame4] using contDiff_pderiv3_br4 (n := 2) hc3 i
  have hE_unit : ∀ x : Vec3, IsUnit (sliceFrame4 ι n0 x).det :=
    fun x => (sliceFrame4_gram_and_inv hlor hg0 hind x).2.1
  have hEinv_cd : ∀ B α : Fin 4, ContDiff ℝ 2 (fun x => (sliceFrame4 ι n0 x)⁻¹ B α) :=
    contDiff_inv_matrix_vec3 hE_cd fun x => isUnit_iff_ne_zero.mp (hE_unit x)
  have hF0_cd : ∀ μ α : Fin 4, ContDiff ℝ 2 (fun x => F₀ x μ α) := by
    intro μ α
    have heq : (fun x => F₀ x μ α) =
        fun x => ∑ B : Fin 4, sliceFrame4 ιM nM x μ B * (sliceFrame4 ι n0 x)⁻¹ B α := by
      ext x; simp [F₀, initialSliceIsoFrame4, Matrix.mul_apply]
    rw [heq]
    exact ContDiff.sum fun B _ => (hEM_cd μ B).mul (hEinv_cd B α)
  have hF0_mul_E : ∀ x : Vec3, F₀ x * sliceFrame4 ι n0 x = sliceFrame4 ιM nM x := by
    intro x
    dsimp [F₀, initialSliceIsoFrame4]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hE_unit x), Matrix.mul_one]
  have hF0_gram : ∀ x : Vec3, (F₀ x)ᵀ * minkowskiMetric4 0 * F₀ x = g4 (ι x) := by
    intro x
    let E := sliceFrame4 ι n0 x
    let EM := sliceFrame4 ιM nM x
    have h1 := (sliceFrame4_gram_and_inv hlor hg0 hind x).1
    have h2 := (sliceFrame4_gram_and_inv hlorM hg0 hindM x).1
    change EMᵀ * minkowskiMetric4 0 * EM = sliceBlockMetric4 g0 x at h2
    have hEt_unit : IsUnit Eᵀ.det := by rw [Matrix.det_transpose]; exact hE_unit x
    have hconj : Eᵀ * ((F₀ x)ᵀ * minkowskiMetric4 0 * F₀ x) * E = Eᵀ * g4 (ι x) * E := by
      have hFE : F₀ x * E = EM := hF0_mul_E x
      have hEtFt : Eᵀ * (F₀ x)ᵀ = EMᵀ := by rw [← Matrix.transpose_mul, hFE]
      calc Eᵀ * ((F₀ x)ᵀ * minkowskiMetric4 0 * F₀ x) * E
          = (Eᵀ * (F₀ x)ᵀ) * minkowskiMetric4 0 * (F₀ x * E) := by simp only [Matrix.mul_assoc]
        _ = EMᵀ * minkowskiMetric4 0 * EM := by rw [hEtFt, hFE]
        _ = sliceBlockMetric4 g0 x := h2
        _ = Eᵀ * g4 (ι x) * E := h1.symm
    calc (F₀ x)ᵀ * minkowskiMetric4 0 * F₀ x
        = ((Eᵀ)⁻¹ * Eᵀ) * ((F₀ x)ᵀ * minkowskiMetric4 0 * F₀ x) * (E * E⁻¹) := by
            rw [Matrix.nonsing_inv_mul Eᵀ hEt_unit, Matrix.mul_nonsing_inv E (hE_unit x),
              Matrix.one_mul, Matrix.mul_one]
      _ = (Eᵀ)⁻¹ * (Eᵀ * ((F₀ x)ᵀ * minkowskiMetric4 0 * F₀ x) * E) * E⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = (Eᵀ)⁻¹ * (Eᵀ * g4 (ι x) * E) * E⁻¹ := by rw [hconj]
      _ = ((Eᵀ)⁻¹ * Eᵀ) * g4 (ι x) * (E * E⁻¹) := by simp only [Matrix.mul_assoc]
      _ = g4 (ι x) := by
            rw [Matrix.nonsing_inv_mul Eᵀ hEt_unit, Matrix.mul_nonsing_inv E (hE_unit x),
              Matrix.one_mul, Matrix.mul_one]
  have hF0_col : ∀ (x : Vec3) (B : Fin 4),
      (F₀ x).mulVec (fun α => sliceFrame4 ι n0 x α B) =
        fun μ => sliceFrame4 ιM nM x μ B := by
    intro x B
    ext μ
    have h := congrFun (congrFun (hF0_mul_E x) μ) B
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
  have hF0_n0 : ∀ x : Vec3, (F₀ x).mulVec (n0 x) = nM x := fun x => by
    simpa [sliceFrame4] using hF0_col x 0
  have hF0_dι : ∀ (x : Vec3) (a : Fin 3),
      (F₀ x).mulVec (fun α => pderiv3 a (fun y => ι y α) x) =
        fun μ => pderiv3 a (fun y => ιM y μ) x := fun x a => by
    simpa [sliceFrame4] using hF0_col x a.succ
  have hF0_fut : ∀ x : Vec3,
      0 < ∑ α : Fin 4, F₀ x 0 α * (- ∑ ν : Fin 4, (g4 (ι x))⁻¹ α ν * pderivE4 ν τ (ι x)) := by
    intro x
    let T_x : Fin 4 → ℝ := fun α => - ∑ ν : Fin 4, (g4 (ι x))⁻¹ α ν * pderivE4 ν τ (ι x)
    let w : Fin 4 → ℝ := (F₀ x).mulVec T_x
    change 0 < w 0
    have hquad : ∀ u v : Fin 4 → ℝ,
        dotProduct ((F₀ x).mulVec u) ((minkowskiMetric4 0).mulVec ((F₀ x).mulVec v)) =
          dotProduct u ((g4 (ι x)).mulVec v) := by
      intro u v
      rw [← hF0_gram x]
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_four]
      ring
    have hmw_nM : dotProduct (nM x) ((minkowskiMetric4 0).mulVec w) < 0 := by
      dsimp [w]
      rw [← hF0_n0 x, hquad (n0 x) T_x]
      exact hind.future_directed_n x
    have hmw_w : dotProduct w ((minkowskiMetric4 0).mulVec w) < 0 := by
      dsimp [w]
      rw [hquad T_x T_x]
      have hxU : ι x ∈ U := hind.mapsTo x
      have hmul := (g4_mul_inv_of_lorentzian hlor hxU).1
      have hginv_sym : ∀ c d : Fin 4, (g4 (ι x))⁻¹ c d = (g4 (ι x))⁻¹ d c :=
        fun c d => congrFun (congrFun (g4_mul_inv_of_lorentzian hlor hxU).2.2.eq d) c
      have hgT : ∀ α : Fin 4, ((g4 (ι x)).mulVec T_x) α = - pderivE4 α τ (ι x) := by
        intro α
        dsimp [Matrix.mulVec, dotProduct, T_x]
        have h1 : (∑ β : Fin 4, g4 (ι x) α β * (- ∑ ν : Fin 4, (g4 (ι x))⁻¹ β ν * pderivE4 ν τ (ι x))) =
            - ∑ ν : Fin 4, (∑ β : Fin 4, g4 (ι x) α β * (g4 (ι x))⁻¹ β ν) * pderivE4 ν τ (ι x) := by
          simp only [Fin.sum_univ_four]; ring
        rw [h1]
        have hd : ∀ ν : Fin 4, (∑ β : Fin 4, g4 (ι x) α β * (g4 (ι x))⁻¹ β ν) = if α = ν then 1 else 0 :=
          fun ν => by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hmul α) ν
        simp_rw [hd]; simp
      have hdot : dotProduct T_x ((g4 (ι x)).mulVec T_x) =
          ∑ α : Fin 4, ∑ ν : Fin 4, (g4 (ι x))⁻¹ α ν * pderivE4 α τ (ι x) * pderivE4 ν τ (ι x) := by
        simp only [dotProduct]
        simp_rw [hgT]
        dsimp [T_x]
        simp only [Fin.sum_univ_four]; ring
      rw [hdot]
      exact htimelike (ι x) hxU
    have hnM_unit := hindM.unit_timelike_n x
    have hnM_fut := hindM.future_directed_n x
    simp only [minkowskiMetric4, dotProduct, Matrix.mulVec, Matrix.diagonal,
      Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one] at hnM_unit hnM_fut hmw_nM hmw_w
    norm_num at hnM_unit hnM_fut hmw_nM hmw_w
    have hnM0_pos : 0 < nM x 0 := by linarith
    by_contra hw_not_pos
    have hw0_le : w 0 ≤ 0 := le_of_not_gt hw_not_pos
    have hw0_neg : w 0 < 0 := by
      rcases eq_or_lt_of_le hw0_le with hw00 | hlt
      · rw [hw00] at hmw_w; nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
      · exact hlt
    have hnM_sp : Real.sqrt ((nM x 1) ^ 2 + (nM x 2) ^ 2 + (nM x 3) ^ 2) < nM x 0 := by
      rw [← Real.sqrt_sq (le_of_lt hnM0_pos)]
      exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    have hw_sp : Real.sqrt ((w 1) ^ 2 + (w 2) ^ 2 + (w 3) ^ 2) < - w 0 := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ - w 0)]
      exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    have hcs := cauchy_three_dot4 (a0 := nM x 1) (a1 := nM x 2) (a2 := nM x 3)
      (b0 := w 1) (b1 := w 2) (b2 := w 3)
    have hprod :
        Real.sqrt ((nM x 1) ^ 2 + (nM x 2) ^ 2 + (nM x 3) ^ 2) *
          Real.sqrt ((w 1) ^ 2 + (w 2) ^ 2 + (w 3) ^ 2) <
        (nM x 0) * (- w 0) :=
      mul_lt_mul_of_nonneg_of_pos hnM_sp (le_of_lt hw_sp) (Real.sqrt_nonneg _)
        (by linarith)
    linarith [(abs_le.mp hcs).1]
  refine ⟨hF0_cd, hF0_gram, hF0_n0, hF0_dι, hF0_fut, fun x a μ α => ?_⟩
  have hGW_U := fun B ρ =>
    sliceCov4_sliceFrame4_eq_sliceGW4 hU hg4 hlor hg0 hind x a B ρ
  have hM_cd3 : ∀ α' β' : Fin 4,
      ContDiffOn ℝ 3 (fun p => minkowskiMetric4 p α' β') Set.univ :=
    fun _ _ => contDiffOn_const
  have hGW_M := fun B =>
    sliceCov4_sliceFrame4_eq_sliceGW4 isOpen_univ hM_cd3 hlorM hg0 hindM x a B μ
  have hF0_diff : ∀ α' : Fin 4, DifferentiableAt ℝ (fun y => F₀ y μ α') x :=
    fun α' => ((hF0_cd μ α').of_le (by norm_num)).differentiable one_ne_zero x
  have hE_diff : ∀ α' B : Fin 4, DifferentiableAt ℝ (fun y => sliceFrame4 ι n0 y α' B) x :=
    fun α' B => ((hE_cd α' B).of_le (by norm_num)).differentiable one_ne_zero x
  let diffMat : Fin 4 → ℝ := fun α' =>
    pderiv3 a (fun y => F₀ y μ α') x -
      ∑ ρ : Fin 4, F₀ x μ ρ *
        ∑ γ : Fin 4, christoffel4 g4 (ι x) ρ γ α' * pderiv3 a (fun y => ι y γ) x
  have hvanish_B : ∀ B : Fin 4, ∑ α' : Fin 4, diffMat α' * sliceFrame4 ι n0 x α' B = 0 := by
    intro B
    have hId_y : (fun y => ∑ α' : Fin 4, F₀ y μ α' * sliceFrame4 ι n0 y α' B) =
        (fun y => sliceFrame4 ιM nM y μ B) := by
      ext y
      simpa [Matrix.mul_apply] using congrFun (congrFun (hF0_mul_E y) μ) B
    have hd_lhs :
        pderiv3 a (fun y => ∑ α' : Fin 4, F₀ y μ α' * sliceFrame4 ι n0 y α' B) x =
        ∑ α' : Fin 4,
          (pderiv3 a (fun y => F₀ y μ α') x * sliceFrame4 ι n0 x α' B +
           F₀ x μ α' * pderiv3 a (fun y => sliceFrame4 ι n0 y α' B) x) := by
      rw [pderiv3_finset_sum Finset.univ fun α' _ => (hF0_diff α').fun_mul (hE_diff α' B)]
      exact Finset.sum_congr rfl fun α' _ => pderiv3_mul_br4 (hF0_diff α') (hE_diff α' B) a
    rw [hId_y] at hd_lhs
    have hd_M : pderiv3 a (fun y => sliceFrame4 ιM nM y μ B) x =
        ∑ D : Fin 4, sliceGW4 g0 k0 x a B D * sliceFrame4 ιM nM x μ D := by
      have h0 := hGW_M B
      unfold sliceCov4 sliceFrameCol4 at h0
      simp only [christoffel4_minkowskiMetric4, zero_mul, Finset.sum_const_zero, add_zero] at h0
      exact h0
    have hd_U : ∀ ρ : Fin 4,
        pderiv3 a (fun y => sliceFrame4 ι n0 y ρ B) x =
          (∑ D : Fin 4, sliceGW4 g0 k0 x a B D * sliceFrame4 ι n0 x ρ D) -
          ∑ γ : Fin 4, ∑ δ : Fin 4,
            christoffel4 g4 (ι x) ρ γ δ * pderiv3 a (fun y => ι y γ) x *
              sliceFrame4 ι n0 x δ B := by
      intro ρ
      have h0 := hGW_U B ρ
      unfold sliceCov4 sliceFrameCol4 at h0
      linarith
    have hEM_expand : ∀ D : Fin 4,
        sliceFrame4 ιM nM x μ D = ∑ ρ : Fin 4, F₀ x μ ρ * sliceFrame4 ι n0 x ρ D :=
      fun D => by simpa [Matrix.mul_apply] using (congrFun (congrFun (hF0_mul_E x) μ) D).symm
    rw [hd_M] at hd_lhs
    simp_rw [hd_U, hEM_expand] at hd_lhs
    dsimp only [diffMat]
    have hrearr :
        (∑ α' : Fin 4,
          (pderiv3 a (fun y => F₀ y μ α') x -
            ∑ ρ : Fin 4, F₀ x μ ρ *
              ∑ γ : Fin 4, christoffel4 g4 (ι x) ρ γ α' * pderiv3 a (fun y => ι y γ) x) *
          sliceFrame4 ι n0 x α' B) =
        (∑ α' : Fin 4,
          (pderiv3 a (fun y => F₀ y μ α') x * sliceFrame4 ι n0 x α' B +
           F₀ x μ α' *
            ((∑ D : Fin 4, sliceGW4 g0 k0 x a B D * sliceFrame4 ι n0 x α' D) -
             ∑ γ : Fin 4, ∑ δ : Fin 4,
              christoffel4 g4 (ι x) α' γ δ * pderiv3 a (fun y => ι y γ) x *
                sliceFrame4 ι n0 x δ B))) -
        (∑ D : Fin 4, sliceGW4 g0 k0 x a B D *
          ∑ ρ : Fin 4, F₀ x μ ρ * sliceFrame4 ι n0 x ρ D) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hrearr, ← hd_lhs, sub_self]
  have hrec : diffMat α =
      ∑ B : Fin 4, (∑ α' : Fin 4, diffMat α' * sliceFrame4 ι n0 x α' B) *
        (sliceFrame4 ι n0 x)⁻¹ B α := by
    have hmul := Matrix.mul_nonsing_inv (sliceFrame4 ι n0 x) (hE_unit x)
    have h1 :
        (∑ B : Fin 4, (∑ α' : Fin 4, diffMat α' * sliceFrame4 ι n0 x α' B) *
          (sliceFrame4 ι n0 x)⁻¹ B α) =
        ∑ α' : Fin 4, diffMat α' *
          (∑ B : Fin 4, sliceFrame4 ι n0 x α' B * (sliceFrame4 ι n0 x)⁻¹ B α) := by
      simp only [Fin.sum_univ_four]; ring
    rw [h1]
    have hd : ∀ α' : Fin 4,
        (∑ B : Fin 4, sliceFrame4 ι n0 x α' B * (sliceFrame4 ι n0 x)⁻¹ B α) =
          if α' = α then 1 else 0 :=
      fun α' => by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hmul α') α
    simp_rw [hd]; simp
  have hz : diffMat α = 0 := by rw [hrec]; simp [hvanish_B]
  dsimp only [diffMat] at hz
  linarith

/-- Local tubular open neighborhood around `ι(x_*)` constructed via the Inverse Function Theorem
on `Φ_tub(z) = ι(z_sp) + z⁰ • n₀(x_*)`. -/
private lemma exists_tubular_open_ball_slice4
    {g0 k0 : Sym2Field3} (hg0 : IsRiemannianMetric3 g0 Set.univ)
    {g4 : Sym2Field4} {U : Set SpacetimePt4} (hU : IsOpen U)
    (hlor : IsLorentzianMetric4 g4 U)
    {τ : SpacetimePt4 → ℝ} (hτ_cd : ContDiffOn ℝ 3 τ U)
    {ι : Vec3 → SpacetimePt4} {n0 : Vec3 → Fin 4 → ℝ}
    (hind : InducesCauchyData4 g4 U
      (fun p μ => - ∑ ν : Fin 4, (g4 p)⁻¹ μ ν * pderivE4 ν τ p) ι n0 g0 k0)
    (x_star : Vec3) {δ_x : ℝ} (hδ_x : 0 < δ_x) :
    let z_star : SpacetimePt4 := mkSpacetimePt4 0 x_star
    let n_vec : SpacetimePt4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm (n0 x_star)
    let Φ_tub : SpacetimePt4 → SpacetimePt4 := fun z => ι (spatialPart4 z) + (z 0) • n_vec
    ∃ (r_z δ_p : ℝ), 0 < r_z ∧ r_z ≤ δ_x ∧ 0 < δ_p ∧
      (∀ z ∈ Metric.ball z_star r_z,
        Φ_tub z ∈ U ∧ 0 < ∑ α : Fin 4, pderivE4 α τ (Φ_tub z) * n0 x_star α) ∧
      (∀ q ∈ Metric.ball (ι x_star) δ_p, ∃ z ∈ Metric.ball z_star r_z, Φ_tub z = q) := by
  intro z_star n_vec Φ_tub
  let sp_clm : SpacetimePt4 →L[ℝ] Vec3 :=
    { toLinearMap :=
        { toFun := spatialPart4
          map_add' := fun p q => by ext i; simp [spatialPart4]
          map_smul' := fun r p => by ext i; simp [spatialPart4] }
      cont := by
        have heq : (spatialPart4 : SpacetimePt4 → Vec3) =
            fun p => ∑ i : Fin 3, (p i.succ) • basisVec3 i := by
          ext p j; fin_cases j <;> simp [spatialPart4, basisVec3, EuclideanSpace.single, Fin.sum_univ_three]
        rw [heq]
        exact continuous_finsetSum Finset.univ fun i _ =>
          ((EuclideanSpace.proj i.succ : SpacetimePt4 →L[ℝ] ℝ).continuous).smul continuous_const }
  have hΦ_eq : Φ_tub = fun z =>
      ι (sp_clm z) + ((EuclideanSpace.proj (0 : Fin 4) : SpacetimePt4 →L[ℝ] ℝ) z) • n_vec := rfl
  have hΦ_cd : ContDiff ℝ 3 Φ_tub := by
    rw [hΦ_eq]
    exact (hind.contDiff_ι.comp (sp_clm.contDiff.of_le le_top)).add
      (((EuclideanSpace.proj (0 : Fin 4) : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).smul
        contDiff_const)
  have hsp_zstar : spatialPart4 z_star = x_star := by ext i; fin_cases i <;> rfl
  have hΦ_zstar : Φ_tub z_star = ι x_star := by
    change ι (spatialPart4 z_star) + (z_star 0) • n_vec = ι x_star
    have hz0 : z_star 0 = 0 := rfl
    rw [hsp_zstar, hz0, zero_smul, add_zero]
  let E_mat : Matrix (Fin 4) (Fin 4) ℝ := sliceFrame4 ι n0 x_star
  have hE_unit : IsUnit E_mat.det := (sliceFrame4_gram_and_inv hlor hg0 hind x_star).2.1
  let L_fwd : SpacetimePt4 →L[ℝ] SpacetimePt4 := fderiv ℝ Φ_tub z_star
  have hL_basis : ∀ (B α : Fin 4), L_fwd (basisE4 B) α = E_mat α B := by
    intro B α
    have hd_ι : HasFDerivAt ι (fderiv ℝ ι x_star) (sp_clm z_star) := by
      change HasFDerivAt ι (fderiv ℝ ι x_star) (spatialPart4 z_star)
      rw [hsp_zstar]
      exact ((hind.contDiff_ι.of_le (by norm_num)).differentiable one_ne_zero x_star).hasFDerivAt
    have hd_Φ : HasFDerivAt Φ_tub
        ((fderiv ℝ ι x_star).comp sp_clm +
          ((EuclideanSpace.proj (0 : Fin 4) : SpacetimePt4 →L[ℝ] ℝ).smulRight n_vec)) z_star := by
      rw [hΦ_eq]
      exact (hd_ι.comp z_star sp_clm.hasFDerivAt).add
        ((EuclideanSpace.proj (0 : Fin 4) : SpacetimePt4 →L[ℝ] ℝ).hasFDerivAt.smul_const n_vec)
    have h1 : L_fwd (basisE4 B) =
        fderiv ℝ ι x_star (sp_clm (basisE4 B)) + ((basisE4 B 0) • n_vec) := by
      dsimp [L_fwd]; rw [hd_Φ.fderiv]; rfl
    rw [h1]
    refine Fin.cases ?_ (fun i => ?_) B
    · have hsp0 : sp_clm (basisE4 0) = 0 := by
        ext j; fin_cases j <;> simp [sp_clm, spatialPart4, basisE4, EuclideanSpace.single]
      have hb0 : basisE4 0 0 = 1 := by simp [basisE4, EuclideanSpace.single]
      rw [hsp0, map_zero, zero_add, hb0, one_smul]
      rfl
    · have hspi : sp_clm (basisE4 i.succ) = basisVec3 i := by
        ext j; fin_cases i <;> fin_cases j <;>
          simp [sp_clm, spatialPart4, basisE4, basisVec3, EuclideanSpace.single]
      have hbi : basisE4 i.succ 0 = 0 := by
        fin_cases i <;> simp [basisE4, EuclideanSpace.single]
      rw [hspi, hbi, zero_smul, add_zero]
      let pr_α : SpacetimePt4 →L[ℝ] ℝ := EuclideanSpace.proj α
      have hd_coord : HasFDerivAt (fun y => ι y α) (pr_α.comp (fderiv ℝ ι x_star)) x_star :=
        pr_α.hasFDerivAt.comp x_star
          (((hind.contDiff_ι.of_le (by norm_num)).differentiable one_ne_zero x_star).hasFDerivAt)
      have hc := congrArg (fun L : Vec3 →L[ℝ] ℝ => L (basisVec3 i)) hd_coord.fderiv
      simpa [pr_α, pderiv3, E_mat, sliceFrame4] using hc.symm
  let L_inv : SpacetimePt4 →L[ℝ] SpacetimePt4 :=
    { toLinearMap :=
        { toFun := fun v => ∑ B : Fin 4, (∑ α : Fin 4, E_mat⁻¹ B α * v α) • basisE4 B
          map_add' := fun v w => by
            simp only [PiLp.add_apply]
            have : ∀ B : Fin 4,
                (∑ α : Fin 4, E_mat⁻¹ B α * (v α + w α)) • basisE4 B =
                (∑ α : Fin 4, E_mat⁻¹ B α * v α) • basisE4 B +
                (∑ α : Fin 4, E_mat⁻¹ B α * w α) • basisE4 B := by
              intro B; rw [← add_smul]; congr 1; simp only [Fin.sum_univ_four]; ring
            simp_rw [this, Finset.sum_add_distrib]
          map_smul' := fun r v => by
            simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
            refine Finset.sum_congr rfl fun B _ => ?_
            rw [smul_smul]; congr 1; simp only [Fin.sum_univ_four]; ring }
      cont := continuous_finsetSum Finset.univ fun B _ =>
        (continuous_finsetSum Finset.univ fun α _ =>
          continuous_const.mul (EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).continuous).smul
          continuous_const }
  let L_equiv : SpacetimePt4 ≃L[ℝ] SpacetimePt4 :=
    ContinuousLinearEquiv.equivOfInverse L_fwd L_inv
      (fun v => by
        have hv : v = ∑ C : Fin 4, (v C) • basisE4 C := by
          ext α; fin_cases α <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four]
        have hLw : ∀ w : SpacetimePt4, ∀ α : Fin 4,
            L_fwd w α = ∑ C : Fin 4, E_mat α C * w C := by
          intro w α
          have hw : w = ∑ C : Fin 4, (w C) • basisE4 C := by
            ext β; fin_cases β <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four]
          conv_lhs => arg 1; arg 2; rw [hw]
          rw [map_sum]
          have h1 : (∑ C : Fin 4, L_fwd ((w C) • basisE4 C)) α =
              ∑ C : Fin 4, w C * L_fwd (basisE4 C) α := by
            simp_rw [map_smul]
            fin_cases α <;> simp [Fin.sum_univ_four]
          rw [h1]
          exact Finset.sum_congr rfl fun C _ => by rw [hL_basis C α, mul_comm]
        have hmul := Matrix.nonsing_inv_mul E_mat hE_unit
        dsimp [L_inv]
        simp_rw [hLw v]
        have hcoeff : ∀ B : Fin 4,
            (∑ α : Fin 4, E_mat⁻¹ B α * ∑ C : Fin 4, E_mat α C * v C) = v B := by
          intro B
          have h1 : (∑ α : Fin 4, E_mat⁻¹ B α * ∑ C : Fin 4, E_mat α C * v C) =
              ∑ C : Fin 4, (∑ α : Fin 4, E_mat⁻¹ B α * E_mat α C) * v C := by
            simp only [Fin.sum_univ_four]; ring
          rw [h1]
          have hd : ∀ C : Fin 4, (∑ α : Fin 4, E_mat⁻¹ B α * E_mat α C) = if B = C then 1 else 0 :=
            fun C => by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hmul B) C
          simp_rw [hd]; simp
        simp_rw [hcoeff]
        exact hv.symm)
      (fun v => by
        dsimp [L_inv]
        rw [map_sum]
        simp_rw [map_smul]
        have hmul := Matrix.mul_nonsing_inv E_mat hE_unit
        ext γ
        have h1 : (∑ B : Fin 4, (∑ α : Fin 4, E_mat⁻¹ B α * v α) • L_fwd (basisE4 B)) γ =
            ∑ B : Fin 4, (∑ α : Fin 4, E_mat⁻¹ B α * v α) * E_mat γ B := by
          simp_rw [← hL_basis _ γ]
          fin_cases γ <;> simp [Fin.sum_univ_four]
        rw [h1]
        have h2 : (∑ B : Fin 4, (∑ α : Fin 4, E_mat⁻¹ B α * v α) * E_mat γ B) =
            ∑ α : Fin 4, (∑ B : Fin 4, E_mat γ B * E_mat⁻¹ B α) * v α := by
          simp only [Fin.sum_univ_four]; ring
        rw [h2]
        have hd : ∀ α : Fin 4, (∑ B : Fin 4, E_mat γ B * E_mat⁻¹ B α) = if γ = α then 1 else 0 :=
          fun α => by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hmul γ) α
        simp_rw [hd]; simp)
  have hstrict : HasStrictFDerivAt Φ_tub (L_equiv : SpacetimePt4 →L[ℝ] SpacetimePt4) z_star :=
    (hΦ_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).contDiffAt.hasStrictFDerivAt one_ne_zero
  let e_homeo := hstrict.toOpenPartialHomeomorph Φ_tub
  have hz_src : z_star ∈ e_homeo.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hxU : ι x_star ∈ U := hind.mapsTo x_star
  have hdτ_pos_at : 0 < ∑ α : Fin 4, pderivE4 α τ (Φ_tub z_star) * n0 x_star α := by
    rw [hΦ_zstar]
    have hfut := hind.future_directed_n x_star
    have hmul := (g4_mul_inv_of_lorentzian hlor hxU).1
    have hgT : ∀ α : Fin 4,
        ((g4 (ι x_star)).mulVec (fun μ => - ∑ ν : Fin 4, (g4 (ι x_star))⁻¹ μ ν * pderivE4 ν τ (ι x_star))) α =
          - pderivE4 α τ (ι x_star) := by
      intro α
      dsimp [Matrix.mulVec, dotProduct]
      have h1 :
          (∑ β : Fin 4, g4 (ι x_star) α β * (- ∑ ν : Fin 4, (g4 (ι x_star))⁻¹ β ν * pderivE4 ν τ (ι x_star))) =
          - ∑ ν : Fin 4, (∑ β : Fin 4, g4 (ι x_star) α β * (g4 (ι x_star))⁻¹ β ν) * pderivE4 ν τ (ι x_star) := by
        simp only [Fin.sum_univ_four]; ring
      rw [h1]
      have hd : ∀ ν : Fin 4,
          (∑ β : Fin 4, g4 (ι x_star) α β * (g4 (ι x_star))⁻¹ β ν) = if α = ν then 1 else 0 :=
        fun ν => by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hmul α) ν
      simp_rw [hd]; simp
    simp only [dotProduct] at hfut
    simp_rw [hgT] at hfut
    have hsum :
        (∑ α : Fin 4, n0 x_star α * (- pderivE4 α τ (ι x_star))) =
        - (∑ α : Fin 4, pderivE4 α τ (ι x_star) * n0 x_star α) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hsum] at hfut
    linarith only [hfut]
  have hdτ_contAt : ContinuousAt
      (fun z : SpacetimePt4 => ∑ α : Fin 4, pderivE4 α τ (Φ_tub z) * n0 x_star α) z_star := by
    change Tendsto (fun z : SpacetimePt4 => ∑ α : Fin 4, pderivE4 α τ (Φ_tub z) * n0 x_star α)
      (nhds z_star) (nhds (∑ α : Fin 4, pderivE4 α τ (Φ_tub z_star) * n0 x_star α))
    refine tendsto_finsetSum Finset.univ fun α _ => ?_
    have hdτ_cd2 : ContDiffOn ℝ 2 (pderivE4 α τ) U := contDiffOn_pderivE4 hU (n := 2) hτ_cd α
    have hc1 : ContinuousAt (pderivE4 α τ) (Φ_tub z_star) :=
      hdτ_cd2.continuousOn.continuousAt (hU.mem_nhds (by rwa [hΦ_zstar]))
    exact (hc1.comp hΦ_cd.continuous.continuousAt).mul continuousAt_const
  have hev_z : ∀ᶠ z in nhds z_star,
      z ∈ e_homeo.source ∧ Φ_tub z ∈ U ∧
      0 < ∑ α : Fin 4, pderivE4 α τ (Φ_tub z) * n0 x_star α := by
    have h1 : ∀ᶠ z in nhds z_star, z ∈ e_homeo.source :=
      e_homeo.open_source.mem_nhds hz_src
    have h2 : ∀ᶠ z in nhds z_star, Φ_tub z ∈ U :=
      hΦ_cd.continuous.continuousAt.eventually (hU.mem_nhds (by rwa [hΦ_zstar]))
    have h3 : ∀ᶠ z in nhds z_star,
        0 < ∑ α : Fin 4, pderivE4 α τ (Φ_tub z) * n0 x_star α :=
      hdτ_contAt.eventually ((isOpen_lt' (0 : ℝ)).mem_nhds hdτ_pos_at)
    filter_upwards [h1, h2, h3] with z hz1 hz2 hz3 using ⟨hz1, hz2, hz3⟩
  rw [Metric.eventually_nhds_iff_ball] at hev_z
  obtain ⟨r_0, hr_0_pos, hr_0_prop⟩ := hev_z
  let r_z : ℝ := min r_0 δ_x
  have hr_z_pos : 0 < r_z := lt_min hr_0_pos hδ_x
  have hball_src : Metric.ball z_star r_z ⊆ e_homeo.source :=
    fun z hz => (hr_0_prop z (Metric.ball_subset_ball (min_le_left _ _) hz)).1
  have hopen_img : IsOpen (e_homeo '' Metric.ball z_star r_z) :=
    e_homeo.isOpen_image_of_subset_source Metric.isOpen_ball hball_src
  have hmem_img : ι x_star ∈ e_homeo '' Metric.ball z_star r_z :=
    ⟨z_star, Metric.mem_ball_self hr_z_pos, by
      change Φ_tub z_star = ι x_star; exact hΦ_zstar⟩
  obtain ⟨δ_p, hδ_p_pos, hδ_p_sub⟩ := Metric.isOpen_iff.mp hopen_img (ι x_star) hmem_img
  refine ⟨r_z, δ_p, hr_z_pos, min_le_right _ _, hδ_p_pos,
    fun z hz => ⟨(hr_0_prop z (Metric.ball_subset_ball (min_le_left _ _) hz)).2.1,
      (hr_0_prop z (Metric.ball_subset_ball (min_le_left _ _) hz)).2.2⟩,
    fun q hq => ?_⟩
  obtain ⟨z, hz_ball, hz_eq⟩ := hδ_p_sub hq
  exact ⟨z, hz_ball, hz_eq⟩

/-- Inverse-function-theorem embedding neighborhood property for a Cauchy slice `ι : ℝ³ → U` with
`{q ∈ U | τ q = 0} = Set.range ι`: around every `x_* ∈ ℝ³`, for every `δ_x > 0` there exists
`δ_p > 0` such that every `y ∈ ℝ³` with `dist (ι y) (ι x_*) < δ_p` satisfies `dist y x_* < δ_x`. -/
lemma exists_slice_local_preimage_ball4
    {g0 k0 : Sym2Field3} (hg0 : IsRiemannianMetric3 g0 Set.univ)
    {g4 : Sym2Field4} {U : Set SpacetimePt4} (hU : IsOpen U)
    (hlor : IsLorentzianMetric4 g4 U)
    {τ : SpacetimePt4 → ℝ} (hτ_cd : ContDiffOn ℝ 3 τ U)
    {ι : Vec3 → SpacetimePt4} {n0 : Vec3 → Fin 4 → ℝ}
    (hzero_set : {q ∈ U | τ q = 0} = Set.range ι)
    (hinj : Function.Injective ι)
    (hind : InducesCauchyData4 g4 U
      (fun p μ => - ∑ ν : Fin 4, (g4 p)⁻¹ μ ν * pderivE4 ν τ p) ι n0 g0 k0)
    (x_star : Vec3) {δ_x : ℝ} (hδ_x : 0 < δ_x) :
    ∃ δ_p : ℝ, 0 < δ_p ∧ ∀ y : Vec3, dist (ι y) (ι x_star) < δ_p → dist y x_star < δ_x := by
  let z_star : SpacetimePt4 := mkSpacetimePt4 0 x_star
  let n_vec : SpacetimePt4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm (n0 x_star)
  let Φ_tub : SpacetimePt4 → SpacetimePt4 := fun z => ι (spatialPart4 z) + (z 0) • n_vec
  obtain ⟨r_z, δ_p, _hr_z_pos, hr_z_le, hδ_p_pos, hball_prop, hsurj⟩ :=
    exists_tubular_open_ball_slice4 hg0 hU hlor hτ_cd hind x_star hδ_x
  refine ⟨δ_p, hδ_p_pos, fun y hy_dist => ?_⟩
  obtain ⟨z, hz_ball, hz_eq⟩ := hsurj (ι y) hy_dist
  change Φ_tub z = ι y at hz_eq
  let x' : Vec3 := spatialPart4 z
  let u' : ℝ := z 0
  have hz_mk : z = mkSpacetimePt4 u' x' := by ext α; fin_cases α <;> rfl
  have hseg_in_ball : ∀ t : ℝ, t ^ 2 ≤ u' ^ 2 → mkSpacetimePt4 t x' ∈ Metric.ball z_star r_z := by
    intro t ht_sq
    rw [Metric.mem_ball, dist_eq_norm] at hz_ball ⊢
    have hnorm_le : ‖mkSpacetimePt4 t x' - z_star‖ ≤ ‖z - z_star‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      rw [hz_mk]
      simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
      have ha0 : (mkSpacetimePt4 t x' - z_star) 0 = t := by
        change t - 0 = t; ring
      have hb0 : (mkSpacetimePt4 u' x' - z_star) 0 = u' := by
        change u' - 0 = u'; ring
      have ha1 : (mkSpacetimePt4 t x' - z_star) 1 = (mkSpacetimePt4 u' x' - z_star) 1 := rfl
      have ha2 : (mkSpacetimePt4 t x' - z_star) 2 = (mkSpacetimePt4 u' x' - z_star) 2 := rfl
      have ha3 : (mkSpacetimePt4 t x' - z_star) 3 = (mkSpacetimePt4 u' x' - z_star) 3 := rfl
      rw [ha0, hb0, ha1, ha2, ha3]
      linarith only [ht_sq]
    exact lt_of_le_of_lt hnorm_le hz_ball
  have hτ_zero_slice : ∀ w : Vec3, τ (ι w) = 0 := by
    intro w
    have hm : ι w ∈ {q ∈ U | τ q = 0} := hzero_set.symm ▸ ⟨w, rfl⟩
    exact hm.2
  have hΦ_mk : ∀ t : ℝ, Φ_tub (mkSpacetimePt4 t x') = ι x' + t • n_vec := by
    intro t
    have hsp_t : spatialPart4 (mkSpacetimePt4 t x') = x' := by ext i; fin_cases i <;> rfl
    have ht0 : mkSpacetimePt4 t x' 0 = t := rfl
    dsimp [Φ_tub]; rw [hsp_t, ht0]
  have hu'_zero : u' = 0 := by
    let g_t : ℝ → ℝ := fun t => τ (Φ_tub (mkSpacetimePt4 t x'))
    have hg0 : g_t 0 = 0 := by
      dsimp [g_t]; rw [hΦ_mk 0, zero_smul, add_zero]; exact hτ_zero_slice x'
    have hgu : g_t u' = 0 := by
      dsimp [g_t]; rw [← hz_mk, hz_eq]; exact hτ_zero_slice y
    have hderiv_pos : ∀ t : ℝ, t ^ 2 ≤ u' ^ 2 →
        HasDerivAt g_t
          (∑ α : Fin 4, pderivE4 α τ (Φ_tub (mkSpacetimePt4 t x')) * n0 x_star α) t ∧
        0 < ∑ α : Fin 4, pderivE4 α τ (Φ_tub (mkSpacetimePt4 t x')) * n0 x_star α := by
      intro t ht_sq
      obtain ⟨hΦU, hpos⟩ := hball_prop _ (hseg_in_ball t ht_sq)
      have hcurve_eq : (fun s : ℝ => Φ_tub (mkSpacetimePt4 s x')) =
          fun s : ℝ => ι x' + s • n_vec := funext hΦ_mk
      have hd_curve : HasDerivAt (fun s : ℝ => Φ_tub (mkSpacetimePt4 s x')) n_vec t := by
        rw [hcurve_eq]
        exact ((hasDerivAt_const t (ι x')).add ((hasDerivAt_id t).smul_const n_vec)).congr_deriv
          (by simp)
      have hd_τ : DifferentiableAt ℝ τ (Φ_tub (mkSpacetimePt4 t x')) :=
        differentiableAt_of_contDiffOn hU (by decide) hτ_cd hΦU
      have hd_comp : HasDerivAt g_t (fderiv ℝ τ (Φ_tub (mkSpacetimePt4 t x')) n_vec) t :=
        hd_τ.hasFDerivAt.comp_hasDerivAt t hd_curve
      have hfn_eq : fderiv ℝ τ (Φ_tub (mkSpacetimePt4 t x')) n_vec =
          ∑ α : Fin 4, pderivE4 α τ (Φ_tub (mkSpacetimePt4 t x')) * n0 x_star α := by
        have hn_sum : n_vec = ∑ α : Fin 4, (n0 x_star α) • basisE4 α := by
          ext α; fin_cases α <;> simp [n_vec, basisE4, EuclideanSpace.single, Fin.sum_univ_four]
        conv_lhs => rw [hn_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]; rfl
      rw [hfn_eq] at hd_comp
      exact ⟨hd_comp, hpos⟩
    have hsq_u0 : ∀ t : ℝ, u' ≤ t → t ≤ 0 → t ^ 2 ≤ u' ^ 2 := fun t ht1 ht2 => by
      have h1 : 0 ≤ -t := by linarith only [ht2]
      have h2 : -t ≤ -u' := by linarith only [ht1]
      have hp := pow_le_pow_left₀ h1 h2 2
      linarith only [hp]
    have hsq_0u : ∀ t : ℝ, 0 ≤ t → t ≤ u' → t ^ 2 ≤ u' ^ 2 := fun t ht1 ht2 =>
      pow_le_pow_left₀ ht1 ht2 2
    rcases lt_trichotomy u' 0 with hlt | heq | hgt
    · have hcont : ContinuousOn g_t (Icc u' 0) := fun t ht =>
        (hderiv_pos t (hsq_u0 t ht.1 ht.2)).1.continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ g_t (Ioo u' 0) := fun t ht =>
        (hderiv_pos t (hsq_u0 t (le_of_lt ht.1) (le_of_lt ht.2))).1.differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope g_t hlt hcont hdiff
      obtain ⟨hdc, hpos_c⟩ := hderiv_pos c (hsq_u0 c (le_of_lt hc.1) (le_of_lt hc.2))
      rw [hdc.deriv, hg0, hgu, sub_self, zero_div] at hc_eq
      linarith only [hc_eq, hpos_c]
    · exact heq
    · have hcont : ContinuousOn g_t (Icc 0 u') := fun t ht =>
        (hderiv_pos t (hsq_0u t ht.1 ht.2)).1.continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ g_t (Ioo 0 u') := fun t ht =>
        (hderiv_pos t (hsq_0u t (le_of_lt ht.1) (le_of_lt ht.2))).1.differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope g_t hgt hcont hdiff
      obtain ⟨hdc, hpos_c⟩ := hderiv_pos c (hsq_0u c (le_of_lt hc.1) (le_of_lt hc.2))
      rw [hdc.deriv, hgu, hg0, sub_self, zero_div] at hc_eq
      linarith only [hc_eq, hpos_c]
  have hy_eq : y = x' := by
    apply hinj
    rw [← hz_eq, hz_mk, hu'_zero, hΦ_mk 0, zero_smul, add_zero]
  rw [hy_eq]
  have hx'_le : dist x' x_star ≤ dist z z_star := by
    rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    rw [hz_mk]
    simp only [Fin.sum_univ_three, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
    have h1 : (mkSpacetimePt4 u' x' - z_star) 1 = (x' - x_star) 0 := rfl
    have h2 : (mkSpacetimePt4 u' x' - z_star) 2 = (x' - x_star) 1 := rfl
    have h3 : (mkSpacetimePt4 u' x' - z_star) 3 = (x' - x_star) 2 := rfl
    rw [h1, h2, h3]
    linarith only [sq_nonneg ((mkSpacetimePt4 u' x' - z_star) 0)]
  exact lt_of_le_of_lt hx'_le (lt_of_lt_of_le hz_ball hr_z_le)

/-! #### 1D linear ODE Picard-series solver and inhomogeneous Grönwall stability on `[0, 1]` -/

def clamp01 (s : ℝ) : ℝ := max 0 (min 1 s)

lemma clamp01_mem_Icc (s : ℝ) : clamp01 s ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma clamp01_eq_self {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : clamp01 s = s := by
  dsimp [clamp01]
  rw [min_eq_right hs.2, max_eq_right hs.1]

lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

def picardIter4 (L : ℝ → SpacetimePt4 →L[ℝ] SpacetimePt4) (y₀ : SpacetimePt4) :
    ℕ → ℝ → SpacetimePt4
  | 0 => fun _ => y₀
  | n + 1 => fun s => y₀ + ∫ u in (0 : ℝ)..s, L u (picardIter4 L y₀ n u)

def solveLinearODE4 (L : ℝ → SpacetimePt4 →L[ℝ] SpacetimePt4) (y₀ : SpacetimePt4)
    (s : ℝ) : SpacetimePt4 :=
  y₀ + ∑' n : ℕ,
    (picardIter4 L y₀ (n + 1) (clamp01 s) - picardIter4 L y₀ n (clamp01 s))

lemma solveLinearODE4_props
    {L : ℝ → SpacetimePt4 →L[ℝ] SpacetimePt4}
    (hL_cont : Continuous fun p : ℝ × SpacetimePt4 => L p.1 p.2)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hL_bd : ∀ s ∈ Icc (0 : ℝ) 1, ‖L s‖ ≤ M)
    (y₀ : SpacetimePt4) :
    Continuous (solveLinearODE4 L y₀) ∧
    solveLinearODE4 L y₀ 0 = y₀ ∧
    (∀ s ∈ Icc (0 : ℝ) 1,
      solveLinearODE4 L y₀ s = y₀ + ∫ u in (0 : ℝ)..s, L u (solveLinearODE4 L y₀ u)) ∧
    (∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (solveLinearODE4 L y₀)
        (L s (solveLinearODE4 L y₀ s)) (Icc (0 : ℝ) 1) s) := by
  have hiter_cont : ∀ n : ℕ, Continuous (picardIter4 L y₀ n) := by
    intro n
    induction n with
    | zero => exact continuous_const
    | succ n ih =>
        have hg_cont : Continuous (fun u : ℝ => L u (picardIter4 L y₀ n u)) :=
          hL_cont.comp (continuous_id.prodMk ih)
        have hprim : Continuous (fun s : ℝ => ∫ u in (0 : ℝ)..s, L u (picardIter4 L y₀ n u)) :=
          intervalIntegral.continuous_primitive (fun a b => hg_cont.intervalIntegrable a b) 0
        exact continuous_const.add hprim
  have hdiff_bd : ∀ (n : ℕ), ∀ s ∈ Icc (0 : ℝ) 1,
      ‖picardIter4 L y₀ (n + 1) s - picardIter4 L y₀ n s‖ ≤
        ‖y₀‖ * (M * s) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
        intro s hs
        have hsub : picardIter4 L y₀ 1 s - picardIter4 L y₀ 0 s =
            ∫ u in (0 : ℝ)..s, L u y₀ := by
          dsimp [picardIter4]; abel
        rw [hsub, Nat.factorial_one, Nat.cast_one, div_one, pow_one]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
          (C := M * ‖y₀‖) fun u hu => by
            rw [Set.uIoc_of_le hs.1] at hu
            have hu_mem : u ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hu.1, le_trans hu.2 hs.2⟩
            exact le_trans (ContinuousLinearMap.le_opNorm (L u) y₀)
              (mul_le_mul_of_nonneg_right (hL_bd u hu_mem) (norm_nonneg y₀))
        rwa [sub_zero, abs_of_nonneg hs.1, show (M * ‖y₀‖) * s = ‖y₀‖ * (M * s) by ring] at hle
    | succ n ih =>
        intro s hs
        have hg1 : Continuous (fun u : ℝ => L u (picardIter4 L y₀ (n + 1) u)) :=
          hL_cont.comp (continuous_id.prodMk (hiter_cont (n + 1)))
        have hg0 : Continuous (fun u : ℝ => L u (picardIter4 L y₀ n u)) :=
          hL_cont.comp (continuous_id.prodMk (hiter_cont n))
        have hsub : picardIter4 L y₀ (n + 2) s - picardIter4 L y₀ (n + 1) s =
            ∫ u in (0 : ℝ)..s,
              L u (picardIter4 L y₀ (n + 1) u - picardIter4 L y₀ n u) := by
          have hstep2 : picardIter4 L y₀ (n + 2) s =
              y₀ + ∫ u in (0 : ℝ)..s, L u (picardIter4 L y₀ (n + 1) u) := rfl
          have hstep1 : picardIter4 L y₀ (n + 1) s =
              y₀ + ∫ u in (0 : ℝ)..s, L u (picardIter4 L y₀ n u) := rfl
          rw [hstep2, hstep1, add_sub_add_left_eq_sub,
            ← intervalIntegral.integral_sub (hg1.intervalIntegrable 0 s) (hg0.intervalIntegrable 0 s)]
          exact intervalIntegral.integral_congr fun u _ => (map_sub (L u) _ _).symm
        rw [hsub]
        let f_dom : ℝ → ℝ := fun u => M * (‖y₀‖ * (M * u) ^ (n + 1) / ((n + 1).factorial : ℝ))
        let F_prim : ℝ → ℝ := fun u => ‖y₀‖ * (M * u) ^ (n + 2) / ((n + 2).factorial : ℝ)
        have hF_deriv : ∀ u : ℝ, HasDerivAt F_prim (f_dom u) u := by
          intro u
          have hd1 : HasDerivAt (fun x : ℝ => M * x) M u :=
            ((hasDerivAt_id u).const_mul M).congr_deriv (mul_one M)
          have hd2 : HasDerivAt (fun x : ℝ => (M * x) ^ (n + 2))
              (((n + 2 : ℕ) : ℝ) * (M * u) ^ (n + 1) * M) u :=
            hd1.pow (n + 2)
          have hd3 : HasDerivAt F_prim
              (‖y₀‖ * (((n + 2 : ℕ) : ℝ) * (M * u) ^ (n + 1) * M) /
                ((n + 2).factorial : ℝ)) u :=
            (hd2.const_mul ‖y₀‖).div_const ((n + 2).factorial : ℝ)
          refine hd3.congr_deriv ?_
          dsimp [f_dom]
          have hfac : ((n + 2).factorial : ℝ) = ((n + 2 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) := by
            rw [Nat.factorial_succ (n + 1)]; push_cast; ring
          have hn2_ne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          have hfac1_ne : ((n + 1).factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          rw [hfac]
          field_simp [hn2_ne, hfac1_ne]
        have hf_int : IntervalIntegrable f_dom volume 0 s :=
          (continuous_const.mul ((continuous_const.mul
            ((continuous_const.mul continuous_id).pow (n + 1))).div_const _)).intervalIntegrable 0 s
        have hint_le :
            ‖∫ u in (0 : ℝ)..s,
              L u (picardIter4 L y₀ (n + 1) u - picardIter4 L y₀ n u)‖ ≤
              ∫ u in (0 : ℝ)..s, f_dom u := by
          refine intervalIntegral.norm_integral_le_of_norm_le hs.1 ?_ hf_int
          refine Eventually.of_forall fun u hu => ?_
          have hu_mem : u ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hu.1, le_trans hu.2 hs.2⟩
          dsimp [f_dom]
          calc ‖L u (picardIter4 L y₀ (n + 1) u - picardIter4 L y₀ n u)‖
              ≤ ‖L u‖ * ‖picardIter4 L y₀ (n + 1) u - picardIter4 L y₀ n u‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ M * (‖y₀‖ * (M * u) ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
                mul_le_mul (hL_bd u hu_mem) (ih u hu_mem) (norm_nonneg _) hM_nn
        have hint_eq : (∫ u in (0 : ℝ)..s, f_dom u) = F_prim s - F_prim 0 :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hF_deriv u) hf_int
        have hF0 : F_prim 0 = 0 := by dsimp [F_prim]; simp
        rw [hint_eq, hF0, sub_zero] at hint_le
        exact hint_le
  let bound_n : ℕ → ℝ := fun n => ‖y₀‖ * M ^ (n + 1) / ((n + 1).factorial : ℝ)
  have hbound_summable : Summable bound_n := by
    have hs1 : Summable (fun k : ℕ => M ^ k / (k.factorial : ℝ)) :=
      Real.summable_pow_div_factorial M
    have hs2 : Summable (fun n : ℕ => M ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
      (summable_nat_add_iff 1).mpr hs1
    simpa [bound_n, mul_div_assoc] using hs2.mul_left ‖y₀‖
  let term_n : ℕ → ℝ → SpacetimePt4 := fun n s =>
    picardIter4 L y₀ (n + 1) (clamp01 s) - picardIter4 L y₀ n (clamp01 s)
  have hterm_unif : ∀ (n : ℕ) (s : ℝ), ‖term_n n s‖ ≤ bound_n n := by
    intro n s
    have hcs := clamp01_mem_Icc s
    calc ‖term_n n s‖
        ≤ ‖y₀‖ * (M * clamp01 s) ^ (n + 1) / ((n + 1).factorial : ℝ) := hdiff_bd n _ hcs
      _ ≤ ‖y₀‖ * (M * 1) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg y₀)
          exact pow_le_pow_left₀ (mul_nonneg hM_nn hcs.1)
            (mul_le_mul_of_nonneg_left hcs.2 hM_nn) (n + 1)
      _ = bound_n n := by dsimp [bound_n]; rw [mul_one]
  have htend_tsum :
      TendstoUniformly (fun N s => ∑ k ∈ Finset.range N, term_n k s)
        (fun s => ∑' k : ℕ, term_n k s) atTop :=
    tendstoUniformly_tsum_nat hbound_summable hterm_unif
  have htele : ∀ (N : ℕ) (s : ℝ),
      y₀ + (∑ k ∈ Finset.range N, term_n k s) = picardIter4 L y₀ N (clamp01 s) := by
    intro N s
    induction N with
    | zero => simp [picardIter4]
    | succ N ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ih]
        dsimp [term_n]; abel
  have htend_Y :
      TendstoUniformly (fun N s => picardIter4 L y₀ N (clamp01 s))
        (solveLinearODE4 L y₀) atTop := by
    rw [Metric.tendstoUniformly_iff] at htend_tsum ⊢
    intro ε hε
    filter_upwards [htend_tsum ε hε] with N hN s
    rw [← htele N s]
    simpa [solveLinearODE4, dist_eq_norm] using hN s
  have hY_cont : Continuous (solveLinearODE4 L y₀) :=
    htend_Y.continuous
      (Eventually.of_forall (f := atTop) fun N => (hiter_cont N).comp continuous_clamp01).frequently
  have hY0 : solveLinearODE4 L y₀ 0 = y₀ := by
    have hclamp0 : clamp01 0 = 0 := clamp01_eq_self ⟨le_rfl, zero_le_one⟩
    have hterm0 : ∀ n : ℕ, term_n n 0 = 0 := by
      intro n
      dsimp [term_n]
      rw [hclamp0]
      cases n with
      | zero => simp [picardIter4]
      | succ n => simp [picardIter4]
    change y₀ + ∑' n : ℕ, term_n n 0 = y₀
    simp_rw [hterm0]
    simp
  have hY_fp : ∀ s ∈ Icc (0 : ℝ) 1,
      solveLinearODE4 L y₀ s = y₀ + ∫ u in (0 : ℝ)..s, L u (solveLinearODE4 L y₀ u) := by
    intro s hs
    have hpt1 : Tendsto (fun N => picardIter4 L y₀ (N + 1) s) atTop
        (nhds (solveLinearODE4 L y₀ s)) := by
      have h1 := (htend_Y.tendsto_at s).comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, clamp01_eq_self hs] using h1
    have hpt2 : Tendsto (fun N => y₀ + ∫ u in (0 : ℝ)..s, L u (picardIter4 L y₀ N u)) atTop
        (nhds (y₀ + ∫ u in (0 : ℝ)..s, L u (solveLinearODE4 L y₀ u))) := by
      refine tendsto_const_nhds.add ?_
      rw [Metric.tendsto_nhds]
      intro ε hε
      let δ : ℝ := ε / (M + 1)
      have hδ_pos : 0 < δ := div_pos hε (by linarith)
      have hunif := Metric.tendstoUniformly_iff.mp htend_Y δ hδ_pos
      filter_upwards [hunif] with N hN
      have hgN : Continuous (fun u : ℝ => L u (picardIter4 L y₀ N u)) :=
        hL_cont.comp (continuous_id.prodMk (hiter_cont N))
      have hgY : Continuous (fun u : ℝ => L u (solveLinearODE4 L y₀ u)) :=
        hL_cont.comp (continuous_id.prodMk hY_cont)
      rw [dist_eq_norm,
        ← intervalIntegral.integral_sub (hgN.intervalIntegrable 0 s) (hgY.intervalIntegrable 0 s)]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
        (f := fun u => L u (picardIter4 L y₀ N u) - L u (solveLinearODE4 L y₀ u))
        (C := M * δ) fun u hu => by
          rw [Set.uIoc_of_le hs.1] at hu
          have hu_mem : u ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hu.1, le_trans hu.2 hs.2⟩
          rw [← map_sub]
          have hd_u : ‖picardIter4 L y₀ N u - solveLinearODE4 L y₀ u‖ ≤ δ := by
            have h0 := le_of_lt (hN u)
            rwa [clamp01_eq_self hu_mem, dist_comm, dist_eq_norm] at h0
          exact le_trans (ContinuousLinearMap.le_opNorm (L u) _)
            (mul_le_mul (hL_bd u hu_mem) hd_u (norm_nonneg _) hM_nn)
      rw [sub_zero, abs_of_nonneg hs.1] at hbd
      have hlt : M * δ * s < ε := by
        have h1 : M * δ * s ≤ M * δ * 1 :=
          mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hM_nn (le_of_lt hδ_pos))
        have h2 : M * δ < (M + 1) * δ := mul_lt_mul_of_pos_right (by linarith) hδ_pos
        have h3 : (M + 1) * δ = ε := by
          dsimp [δ]; exact mul_div_cancel₀ ε (by linarith)
        linarith
      exact lt_of_le_of_lt hbd hlt
    exact tendsto_nhds_unique hpt1 hpt2
  refine ⟨hY_cont, hY0, hY_fp, fun s hs => ?_⟩
  have hgY : Continuous (fun u : ℝ => L u (solveLinearODE4 L y₀ u)) :=
    hL_cont.comp (continuous_id.prodMk hY_cont)
  let Φ_int : ℝ → SpacetimePt4 := fun t => y₀ + ∫ u in (0 : ℝ)..t, L u (solveLinearODE4 L y₀ u)
  have hd_int : HasDerivAt Φ_int (L s (solveLinearODE4 L y₀ s)) s := by
    have h0 := (intervalIntegral.integral_hasStrictDerivAt_right
      (hgY.intervalIntegrable 0 s) (hgY.stronglyMeasurableAtFilter volume (nhds s))
      hgY.continuousAt).hasDerivAt
    exact ((hasDerivAt_const s y₀).fun_add h0).congr_deriv (zero_add _)
  exact hd_int.hasDerivWithinAt.congr (fun t ht => hY_fp t ht) (hY_fp s hs)

lemma linearODE4_gronwall_error
    {D D' : ℝ → SpacetimePt4} {M ε : ℝ} (hM_nn : 0 ≤ M) (hε_nn : 0 ≤ ε)
    (hD0 : D 0 = 0)
    (hD_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt D (D' s) (Icc (0 : ℝ) 1) s)
    (hD'_bd : ∀ s ∈ Icc (0 : ℝ) 1, ‖D' s‖ ≤ M * ‖D s‖ + ε) :
    ∀ s ∈ Icc (0 : ℝ) 1, ‖D s‖ ≤ ε * Real.exp (M + 1) := by
  have hD_cont : ContinuousOn D (Icc (0 : ℝ) 1) := fun s hs => (hD_d s hs).continuousWithinAt
  have hD_ici : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivWithinAt D (D' s) (Ici s) s := by
    intro s hs
    have hnhds : Icc (0 : ℝ) 1 ∈ nhdsWithin s (Ici s) := by
      rw [mem_nhdsWithin]
      exact ⟨Iio 1, isOpen_Iio, hs.2, fun r ⟨hr_lt, hr_ge⟩ => ⟨le_trans hs.1 hr_ge, le_of_lt hr_lt⟩⟩
    exact (hD_d s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin hnhds
  have hbd_M1 : ∀ s ∈ Ico (0 : ℝ) 1, ‖D' s‖ ≤ (M + 1) * ‖D s‖ + ε := by
    intro s hs
    calc ‖D' s‖ ≤ M * ‖D s‖ + ε := hD'_bd s (Ico_subset_Icc_self hs)
      _ ≤ (M + 1) * ‖D s‖ + ε := by nlinarith [norm_nonneg (D s)]
  intro s hs
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hD_cont hD_ici
    (by rw [hD0, norm_zero]) hbd_M1 s hs
  have hM1_pos : 0 < M + 1 := by linarith
  have hM1_ne : M + 1 ≠ 0 := ne_of_gt hM1_pos
  rw [sub_zero] at hgr
  simp only [gronwallBound, hM1_ne, ↓reduceIte, zero_mul, zero_add] at hgr
  have hexp_le : Real.exp ((M + 1) * s) - 1 ≤ Real.exp (M + 1) := by
    have h1 : Real.exp ((M + 1) * s) ≤ Real.exp ((M + 1) * 1) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (le_of_lt hM1_pos))
    rw [mul_one] at h1
    linarith
  have hdiv_le : ε / (M + 1) ≤ ε :=
    div_le_self hε_nn (by linarith)
  have hexp_nn : 0 ≤ Real.exp ((M + 1) * s) - 1 := by
    have h0 : 1 ≤ Real.exp ((M + 1) * s) :=
      Real.one_le_exp (mul_nonneg (le_of_lt hM1_pos) hs.1)
    linarith
  calc ‖D s‖ ≤ (ε / (M + 1)) * (Real.exp ((M + 1) * s) - 1) := hgr
    _ ≤ ε * Real.exp (M + 1) := mul_le_mul hdiv_le hexp_le hexp_nn hε_nn

/-! #### Step 3B: Convex-ball radial parallel transport `(F_B, Ψ_B)` when `Rm^{(4)} ≡ 0` -/

def matrixToCLM4 (A : Matrix (Fin 4) (Fin 4) ℝ) : SpacetimePt4 →L[ℝ] SpacetimePt4 :=
  { toLinearMap :=
      { toFun := fun y => ∑ α : Fin 4, (∑ ρ : Fin 4, y ρ * A ρ α) • basisE4 α
        map_add' := fun y z => by
          simp only [PiLp.add_apply]
          have : ∀ α : Fin 4,
              (∑ ρ : Fin 4, (y ρ + z ρ) * A ρ α) • basisE4 α =
              (∑ ρ : Fin 4, y ρ * A ρ α) • basisE4 α +
              (∑ ρ : Fin 4, z ρ * A ρ α) • basisE4 α := by
            intro α; rw [← add_smul]; congr 1; simp only [Fin.sum_univ_four]; ring
          simp_rw [this, Finset.sum_add_distrib]
        map_smul' := fun r y => by
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [smul_smul]; congr 1; simp only [Fin.sum_univ_four]; ring }
    cont := continuous_finsetSum Finset.univ fun α _ =>
      (continuous_finsetSum Finset.univ fun ρ _ =>
        ((EuclideanSpace.proj ρ : SpacetimePt4 →L[ℝ] ℝ).continuous).mul continuous_const).smul
        continuous_const }

lemma matrixToCLM4_apply (A : Matrix (Fin 4) (Fin 4) ℝ) (y : SpacetimePt4) (α : Fin 4) :
    matrixToCLM4 A y α = ∑ ρ : Fin 4, y ρ * A ρ α := by
  dsimp [matrixToCLM4]
  fin_cases α <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four]

lemma norm_coord_le_norm4 (y : SpacetimePt4) (ρ : Fin 4) : |y ρ| ≤ ‖y‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have hs := Finset.single_le_sum (f := fun μ : Fin 4 => ‖y μ‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ ρ)
  simpa [Real.norm_eq_abs, sq_abs] using hs

lemma norm_basisE4_le_one (α : Fin 4) : ‖basisE4 α‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq]
  fin_cases α <;> simp [basisE4, EuclideanSpace.single]

lemma norm_matrixToCLM4_le (A : Matrix (Fin 4) (Fin 4) ℝ) :
    ‖matrixToCLM4 A‖ ≤ ∑ ρ : Fin 4, ∑ α : Fin 4, |A ρ α| := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) fun y => ?_
  dsimp [matrixToCLM4]
  calc ‖∑ α : Fin 4, (∑ ρ : Fin 4, y ρ * A ρ α) • basisE4 α‖
      ≤ ∑ α : Fin 4, ‖(∑ ρ : Fin 4, y ρ * A ρ α) • basisE4 α‖ := norm_sum_le _ _
    _ ≤ ∑ α : Fin 4, |∑ ρ : Fin 4, y ρ * A ρ α| := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact le_trans (mul_le_mul_of_nonneg_left (norm_basisE4_le_one α) (abs_nonneg _))
          (by rw [mul_one])
    _ ≤ ∑ α : Fin 4, ∑ ρ : Fin 4, (‖y‖ * |A ρ α|) := by
        refine Finset.sum_le_sum fun α _ => ?_
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ρ _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (norm_coord_le_norm4 y ρ) (abs_nonneg _)
    _ = (∑ ρ : Fin 4, ∑ α : Fin 4, |A ρ α|) * ‖y‖ := by
        rw [Finset.sum_comm]; simp only [Fin.sum_univ_four]; ring

private lemma c2_taylor_remainder_closedBall4
    {U : Set SpacetimePt4} (hU : IsOpen U)
    {f : SpacetimePt4 → ℝ} (hf : ContDiffOn ℝ 2 f U)
    {p_c : SpacetimePt4} {r : ℝ}
    (hball_U : Metric.closedBall p_c r ⊆ U) :
    ∃ C_2 : ℝ, 0 ≤ C_2 ∧ ∀ x ∈ Metric.closedBall p_c r, ∀ y ∈ Metric.closedBall p_c r,
      |f y - f x - ∑ β : Fin 4, pderivE4 β f x * (y - x) β| ≤ C_2 * ‖y - x‖ ^ 2 := by
  let K : Set SpacetimePt4 := Metric.closedBall p_c r
  have hK_cpt : IsCompact K := isCompact_closedBall p_c r
  have hK_conv : Convex ℝ K := convex_closedBall p_c r
  have hlip_each : ∀ β : Fin 4, ∃ K_β : ℝ≥0, LipschitzOnWith K_β (pderivE4 β f) K :=
    fun β => exists_lipschitzOnWith_compact_of_contDiffOn hU
      (contDiffOn_pderivE4 hU (n := 1) hf β) hK_cpt hball_U
  choose K_β hK_β using hlip_each
  let C_2 : ℝ := ∑ β : Fin 4, (K_β β : ℝ)
  refine ⟨C_2, Finset.sum_nonneg fun β _ => NNReal.coe_nonneg _, fun x hx y hy => ?_⟩
  let w : SpacetimePt4 := y - x
  let g_seg : ℝ → ℝ := fun t => f (x + t • w) - t * ∑ β : Fin 4, pderivE4 β f x * w β
  have hseg_K : ∀ t ∈ Icc (0 : ℝ) 1, x + t • w ∈ K := fun t ht => by
    have h1 : x + t • w = (1 - t) • x + t • y := by
      dsimp [w]; ext α; simp; ring
    rw [h1]
    exact hK_conv hx hy (by linarith [ht.2]) ht.1 (by ring)
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt g_seg
        (∑ β : Fin 4, (pderivE4 β f (x + t • w) - pderivE4 β f x) * w β) t := by
    intro t ht
    have hxt_U : x + t • w ∈ U := hball_U (hseg_K t ht)
    have hf_d : DifferentiableAt ℝ f (x + t • w) :=
      differentiableAt_of_contDiffOn hU (by decide) hf hxt_U
    have hlin_d : HasDerivAt (fun s : ℝ => x + s • w) w t :=
      ((hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const w)).congr_deriv (by simp)
    have hcomp_d : HasDerivAt (fun s : ℝ => f (x + s • w)) (fderiv ℝ f (x + t • w) w) t :=
      hf_d.hasFDerivAt.comp_hasDerivAt t hlin_d
    have hw_decomp : fderiv ℝ f (x + t • w) w =
        ∑ β : Fin 4, pderivE4 β f (x + t • w) * w β := by
      have hw_sum : w = ∑ β : Fin 4, (w β) • basisE4 β := by
        ext α; fin_cases α <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four]
      conv_lhs => arg 2; rw [hw_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]; rfl
    rw [hw_decomp] at hcomp_d
    have hsub_d := hcomp_d.fun_sub
      (((hasDerivAt_id t).mul_const (∑ β : Fin 4, pderivE4 β f x * w β)).congr_deriv (one_mul _))
    refine hsub_d.congr_deriv ?_
    simp only [Fin.sum_univ_four]; ring
  have hg_cont : ContinuousOn g_seg (Icc (0 : ℝ) 1) :=
    fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg_diff : DifferentiableOn ℝ g_seg (Ioo (0 : ℝ) 1) :=
    fun t ht => (hg_deriv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope g_seg zero_lt_one hg_cont hg_diff
  have hc_Icc : c ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hc
  rw [(hg_deriv c hc_Icc).deriv, sub_zero, div_one] at hc_eq
  have hg10 : g_seg 1 - g_seg 0 = f y - f x - ∑ β : Fin 4, pderivE4 β f x * w β := by
    dsimp [g_seg, w]
    rw [one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero, add_sub_cancel]
    ring
  rw [← hg10, ← hc_eq]
  calc |∑ β : Fin 4, (pderivE4 β f (x + c • w) - pderivE4 β f x) * w β|
      ≤ ∑ β : Fin 4, |(pderivE4 β f (x + c • w) - pderivE4 β f x) * w β| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ β : Fin 4, (K_β β : ℝ) * ‖w‖ ^ 2 := by
        refine Finset.sum_le_sum fun β _ => ?_
        rw [abs_mul]
        have hlip := (hK_β β).dist_le_mul (x + c • w) (hseg_K c hc_Icc) x hx
        rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hc_Icc.1] at hlip
        have h1 : |pderivE4 β f (x + c • w) - pderivE4 β f x| ≤ (K_β β : ℝ) * ‖w‖ :=
          le_trans hlip (mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_left (norm_nonneg w) hc_Icc.2) (NNReal.coe_nonneg _))
        calc |pderivE4 β f (x + c • w) - pderivE4 β f x| * |w β|
            ≤ ((K_β β : ℝ) * ‖w‖) * ‖w‖ :=
              mul_le_mul h1 (norm_coord_le_norm4 w β) (abs_nonneg _)
                (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg w))
          _ = (K_β β : ℝ) * ‖w‖ ^ 2 := by ring
    _ = C_2 * ‖w‖ ^ 2 := by dsimp [C_2]; rw [Finset.sum_mul]

def rayConnMat4 (g4 : Sym2Field4) (p_c q : SpacetimePt4) (s : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun ρ α =>
    ∑ γ : Fin 4, christoffel4 g4 (p_c + clamp01 s • (q - p_c)) ρ γ α * (q - p_c) γ

def convexBallFlatRow4 (g4 : Sym2Field4) (p_c : SpacetimePt4)
    (y₀ : SpacetimePt4) (q : SpacetimePt4) (s : ℝ) : SpacetimePt4 :=
  solveLinearODE4 (fun s => matrixToCLM4 (rayConnMat4 g4 p_c q s)) y₀ s

private lemma abstract_ray_remainder_id4
    (Y : Fin 4 → ℝ) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (dΓ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (δΓ : Fin 4 → Fin 4 → ℝ) (v h : Fin 4 → ℝ) (s : ℝ) (α : Fin 4)
    (hR : ∀ μ γ β : Fin 4,
      dΓ γ μ β α + (∑ ρ : Fin 4, Γ μ γ ρ * Γ ρ β α) =
      dΓ β μ γ α + (∑ ρ : Fin 4, Γ μ β ρ * Γ ρ γ α)) :
    (∑ ρ : Fin 4,
      (Y ρ + s * ∑ β : Fin 4, (∑ μ : Fin 4, Y μ * Γ μ β ρ) * h β) *
      (∑ γ : Fin 4, (Γ ρ γ α + s * (∑ β : Fin 4, dΓ β ρ γ α * h β) + δΓ ρ γ) * (v γ + h γ))) -
    ((∑ ρ : Fin 4, Y ρ * (∑ γ : Fin 4, Γ ρ γ α * v γ)) +
     (∑ ρ : Fin 4, Y ρ * (∑ β : Fin 4, Γ ρ β α * h β)) +
     s * (∑ ρ : Fin 4,
      ((∑ μ : Fin 4, Y μ * ∑ γ : Fin 4, Γ μ γ ρ * v γ) * (∑ β : Fin 4, Γ ρ β α * h β) +
       Y ρ * (∑ β : Fin 4, (∑ γ : Fin 4, dΓ γ ρ β α * v γ) * h β)))) =
    (∑ ρ : Fin 4, Y ρ * ∑ γ : Fin 4, δΓ ρ γ * (v γ + h γ)) +
    (s * ∑ ρ : Fin 4, Y ρ * ∑ γ : Fin 4, (∑ β : Fin 4, dΓ β ρ γ α * h β) * h γ) +
    (s * ∑ ρ : Fin 4,
      (∑ μ : Fin 4, Y μ * ∑ β : Fin 4, Γ μ β ρ * h β) *
      (∑ γ : Fin 4, Γ ρ γ α * h γ)) +
    (s * ∑ ρ : Fin 4,
      (∑ μ : Fin 4, Y μ * ∑ β : Fin 4, Γ μ β ρ * h β) *
      (∑ γ : Fin 4, (s * ∑ β : Fin 4, dΓ β ρ γ α * h β + δΓ ρ γ) * (v γ + h γ))) := by
  have hriem_sum :
      (∑ ρ : Fin 4,
        ((∑ μ : Fin 4, Y μ * ∑ γ : Fin 4, Γ μ γ ρ * v γ) * (∑ β : Fin 4, Γ ρ β α * h β) +
         Y ρ * (∑ β : Fin 4, (∑ γ : Fin 4, dΓ γ ρ β α * v γ) * h β))) =
      (∑ ρ : Fin 4,
        ((∑ μ : Fin 4, Y μ * ∑ β : Fin 4, Γ μ β ρ * h β) * (∑ γ : Fin 4, Γ ρ γ α * v γ) +
         Y ρ * (∑ γ : Fin 4, (∑ β : Fin 4, dΓ β ρ γ α * h β) * v γ))) := by
    trans (∑ μ : Fin 4, ∑ γ : Fin 4, ∑ β : Fin 4,
        Y μ * v γ * h β * (dΓ γ μ β α + ∑ ρ : Fin 4, Γ μ γ ρ * Γ ρ β α))
    · simp only [Fin.sum_univ_four]; ring
    · trans (∑ μ : Fin 4, ∑ γ : Fin 4, ∑ β : Fin 4,
          Y μ * v γ * h β * (dΓ β μ γ α + ∑ ρ : Fin 4, Γ μ β ρ * Γ ρ γ α))
      · refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun γ _ =>
          Finset.sum_congr rfl fun β _ => by rw [hR μ γ β]
      · simp only [Fin.sum_univ_four]; ring
  rw [hriem_sum]
  have hterm : ∀ ρ : Fin 4,
      (Y ρ + s * ∑ β : Fin 4, (∑ μ : Fin 4, Y μ * Γ μ β ρ) * h β) *
        (∑ γ : Fin 4, (Γ ρ γ α + s * (∑ β : Fin 4, dΓ β ρ γ α * h β) + δΓ ρ γ) * (v γ + h γ)) =
      Y ρ * (∑ γ : Fin 4, Γ ρ γ α * v γ) +
      Y ρ * (∑ γ : Fin 4, Γ ρ γ α * h γ) +
      s * Y ρ * (∑ γ : Fin 4, (∑ β : Fin 4, dΓ β ρ γ α * h β) * v γ) +
      s * Y ρ * (∑ γ : Fin 4, (∑ β : Fin 4, dΓ β ρ γ α * h β) * h γ) +
      Y ρ * (∑ γ : Fin 4, δΓ ρ γ * (v γ + h γ)) +
      s * (∑ μ : Fin 4, Y μ * ∑ β : Fin 4, Γ μ β ρ * h β) * (∑ γ : Fin 4, Γ ρ γ α * v γ) +
      s * (∑ μ : Fin 4, Y μ * ∑ β : Fin 4, Γ μ β ρ * h β) * (∑ γ : Fin 4, Γ ρ γ α * h γ) +
      s * (∑ μ : Fin 4, Y μ * ∑ β : Fin 4, Γ μ β ρ * h β) *
        (∑ γ : Fin 4, (s * (∑ β : Fin 4, dΓ β ρ γ α * h β) + δΓ ρ γ) * (v γ + h γ)) := by
    intro ρ
    have h1 : (∑ β : Fin 4, (∑ μ : Fin 4, Y μ * Γ μ β ρ) * h β) =
        ∑ μ : Fin 4, Y μ * ∑ β : Fin 4, Γ μ β ρ * h β := by
      simp only [Fin.sum_univ_four]; ring
    have h2 :
        (∑ γ : Fin 4, (Γ ρ γ α + s * (∑ β : Fin 4, dΓ β ρ γ α * h β) + δΓ ρ γ) * (v γ + h γ)) =
        (∑ γ : Fin 4, Γ ρ γ α * v γ) +
        (∑ γ : Fin 4, Γ ρ γ α * h γ) +
        s * (∑ γ : Fin 4, (∑ β : Fin 4, dΓ β ρ γ α * h β) * v γ) +
        s * (∑ γ : Fin 4, (∑ β : Fin 4, dΓ β ρ γ α * h β) * h γ) +
        (∑ γ : Fin 4, δΓ ρ γ * (v γ + h γ)) := by
      simp only [Fin.sum_univ_four]; ring
    have h3 :
        (∑ γ : Fin 4, (s * (∑ β : Fin 4, dΓ β ρ γ α * h β) + δΓ ρ γ) * (v γ + h γ)) =
        s * (∑ γ : Fin 4, (∑ β : Fin 4, dΓ β ρ γ α * h β) * v γ) +
        s * (∑ γ : Fin 4, (∑ β : Fin 4, dΓ β ρ γ α * h β) * h γ) +
        (∑ γ : Fin 4, δΓ ρ γ * (v γ + h γ)) := by
      simp only [Fin.sum_univ_four]; ring
    rw [h1, h2, h3]; ring
  simp_rw [hterm]
  simp only [Fin.sum_univ_four]
  ring

private lemma convexBallFlatRow4_hasFDerivAt
    {g4 : Sym2Field4} {U : Set SpacetimePt4} (hU : IsOpen U)
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    (hR_zero : ∀ z ∈ U, ∀ ρ σ α β : Fin 4, riemann4 g4 z ρ σ α β = 0)
    {p_c : SpacetimePt4} {r : ℝ} (hr_pos : 0 < r)
    (hball_U : Metric.closedBall p_c r ⊆ U)
    (y₀ : SpacetimePt4) {q : SpacetimePt4} (hq : q ∈ Metric.ball p_c r) :
    HasFDerivAt (fun z => convexBallFlatRow4 g4 p_c y₀ z 1)
      (∑ β : Fin 4,
        (EuclideanSpace.proj β : SpacetimePt4 →L[ℝ] ℝ).smulRight
          (∑ α : Fin 4,
            (∑ ρ : Fin 4, convexBallFlatRow4 g4 p_c y₀ q 1 ρ *
              christoffel4 g4 q ρ β α) • basisE4 α))
      q := by
  have hΓ2 := (contDiffOn_christoffel4_and_riemann4 hU hg4 hlor).1
  let K : Set SpacetimePt4 := Metric.closedBall p_c r
  have hK_cpt : IsCompact K := isCompact_closedBall p_c r
  have hK_conv : Convex ℝ K := convex_closedBall p_c r
  have hK_ne : K.Nonempty := ⟨p_c, Metric.mem_closedBall_self (le_of_lt hr_pos)⟩
  -- Uniform bounds on `Γ`, `∂Γ`, and `C²` Taylor remainder of `Γ` on `K`
  have hΓ_sum_cont : ContinuousOn
      (fun z : SpacetimePt4 => ∑ ρ : Fin 4, ∑ γ : Fin 4, ∑ α : Fin 4,
        |christoffel4 g4 z ρ γ α|) K :=
    continuousOn_finsetSum Finset.univ fun ρ _ =>
      continuousOn_finsetSum Finset.univ fun γ _ =>
        continuousOn_finsetSum Finset.univ fun α _ =>
          ((hΓ2 ρ γ α).continuousOn.mono hball_U).abs
  obtain ⟨M_Γ0, hM_Γ0⟩ := hK_cpt.exists_bound_of_continuousOn hΓ_sum_cont
  let M_Γ : ℝ := max M_Γ0 0 + 1
  have hM_Γ_pos : 0 < M_Γ := by dsimp [M_Γ]; positivity
  have hΓ_bd : ∀ z ∈ K, ∀ ρ γ α : Fin 4, |christoffel4 g4 z ρ γ α| ≤ M_Γ := by
    intro z hz ρ γ α
    have h1 : |christoffel4 g4 z ρ γ α| ≤
        ∑ ρ' : Fin 4, ∑ γ' : Fin 4, ∑ α' : Fin 4, |christoffel4 g4 z ρ' γ' α'| := by
      have ha := Finset.single_le_sum (f := fun α' : Fin 4 => |christoffel4 g4 z ρ γ α'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ α)
      have hb := Finset.single_le_sum
        (f := fun γ' : Fin 4 => ∑ α' : Fin 4, |christoffel4 g4 z ρ γ' α'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ γ)
      have hc := Finset.single_le_sum
        (f := fun ρ' : Fin 4 => ∑ γ' : Fin 4, ∑ α' : Fin 4, |christoffel4 g4 z ρ' γ' α'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ ρ)
      exact le_trans ha (le_trans hb hc)
    have h2 := hM_Γ0 z hz
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h2
    have h3 : M_Γ0 ≤ M_Γ := by dsimp [M_Γ]; linarith [le_max_left M_Γ0 0]
    linarith
  have hdΓ_sum_cont : ContinuousOn
      (fun z : SpacetimePt4 => ∑ β : Fin 4, ∑ ρ : Fin 4, ∑ γ : Fin 4, ∑ α : Fin 4,
        |pderivE4 β (fun w => christoffel4 g4 w ρ γ α) z|) K :=
    continuousOn_finsetSum Finset.univ fun β _ =>
      continuousOn_finsetSum Finset.univ fun ρ _ =>
        continuousOn_finsetSum Finset.univ fun γ _ =>
          continuousOn_finsetSum Finset.univ fun α _ =>
            ((contDiffOn_pderivE4 hU (n := 1) (hΓ2 ρ γ α) β).continuousOn.mono hball_U).abs
  obtain ⟨M_dΓ0, hM_dΓ0⟩ := hK_cpt.exists_bound_of_continuousOn hdΓ_sum_cont
  let M_dΓ : ℝ := max M_dΓ0 0 + 1
  have hM_dΓ_nn : 0 ≤ M_dΓ := by dsimp [M_dΓ]; positivity
  have hdΓ_bd : ∀ z ∈ K, ∀ β ρ γ α : Fin 4,
      |pderivE4 β (fun w => christoffel4 g4 w ρ γ α) z| ≤ M_dΓ := by
    intro z hz β ρ γ α
    have h4 := Finset.single_le_sum
      (f := fun α' : Fin 4 => |pderivE4 β (fun w => christoffel4 g4 w ρ γ α') z|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ α)
    have h3 := Finset.single_le_sum
      (f := fun γ' : Fin 4 => ∑ α' : Fin 4, |pderivE4 β (fun w => christoffel4 g4 w ρ γ' α') z|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ γ)
    have h2 := Finset.single_le_sum
      (f := fun ρ' : Fin 4 => ∑ γ' : Fin 4, ∑ α' : Fin 4,
        |pderivE4 β (fun w => christoffel4 g4 w ρ' γ' α') z|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ ρ)
    have h1 := Finset.single_le_sum
      (f := fun β' : Fin 4 => ∑ ρ' : Fin 4, ∑ γ' : Fin 4, ∑ α' : Fin 4,
        |pderivE4 β' (fun w => christoffel4 g4 w ρ' γ' α') z|)
      (fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ β)
    have hm := hM_dΓ0 z hz
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hm
    have hle : M_dΓ0 ≤ M_dΓ := by dsimp [M_dΓ]; linarith [le_max_left M_dΓ0 0]
    linarith
  have htaylor_each : ∀ idx : Fin 4 × Fin 4 × Fin 4,
      ∃ C_t : ℝ, 0 ≤ C_t ∧ ∀ x ∈ K, ∀ y ∈ K,
        |christoffel4 g4 y idx.1 idx.2.1 idx.2.2 -
          christoffel4 g4 x idx.1 idx.2.1 idx.2.2 -
          ∑ β : Fin 4, pderivE4 β (fun w => christoffel4 g4 w idx.1 idx.2.1 idx.2.2) x *
            (y - x) β| ≤ C_t * ‖y - x‖ ^ 2 :=
    fun idx => c2_taylor_remainder_closedBall4 hU (hΓ2 idx.1 idx.2.1 idx.2.2) hball_U
  choose C_idx hC_idx_nn hC_idx using htaylor_each
  let C_Γ2 : ℝ := ∑ idx : Fin 4 × Fin 4 × Fin 4, C_idx idx
  have hC_Γ2_nn : 0 ≤ C_Γ2 := Finset.sum_nonneg fun idx _ => hC_idx_nn idx
  have hΓ_taylor : ∀ x ∈ K, ∀ y ∈ K, ∀ ρ γ α : Fin 4,
      |christoffel4 g4 y ρ γ α - christoffel4 g4 x ρ γ α -
        ∑ β : Fin 4, pderivE4 β (fun w => christoffel4 g4 w ρ γ α) x * (y - x) β| ≤
      C_Γ2 * ‖y - x‖ ^ 2 := by
    intro x hx y hy ρ γ α
    have hle : C_idx (ρ, γ, α) ≤ C_Γ2 :=
      Finset.single_le_sum (fun idx _ => hC_idx_nn idx) (Finset.mem_univ (ρ, γ, α))
    exact le_trans (hC_idx (ρ, γ, α) x hx y hy)
      (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
  -- Properties of `Y z := convexBallFlatRow4 g4 p_c y₀ z` for any `z ∈ K`
  let M_L : ℝ := 64 * M_Γ * r
  have hM_L_nn : 0 ≤ M_L := by dsimp [M_L]; positivity
  have hray_in_K : ∀ z ∈ K, ∀ s : ℝ, p_c + clamp01 s • (z - p_c) ∈ K := by
    intro z hz s
    have hcs := clamp01_mem_Icc s
    have h1 : p_c + clamp01 s • (z - p_c) = (1 - clamp01 s) • p_c + clamp01 s • z := by
      ext α; simp; ring
    rw [h1]
    exact hK_conv (Metric.mem_closedBall_self (le_of_lt hr_pos)) hz
      (by linarith [hcs.2]) hcs.1 (by ring)
  have hL_props : ∀ z ∈ K,
      Continuous (fun py : ℝ × SpacetimePt4 =>
        matrixToCLM4 (rayConnMat4 g4 p_c z py.1) py.2) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ‖matrixToCLM4 (rayConnMat4 g4 p_c z s)‖ ≤ M_L := by
    intro z hz
    have hnorm_z : ‖z - p_c‖ ≤ r := by simpa [K, Metric.mem_closedBall, dist_eq_norm] using hz
    constructor
    · have h_eq : (fun py : ℝ × SpacetimePt4 =>
          matrixToCLM4 (rayConnMat4 g4 p_c z py.1) py.2) =
          fun py => ∑ α : Fin 4,
            (∑ ρ : Fin 4, py.2 ρ * rayConnMat4 g4 p_c z py.1 ρ α) • basisE4 α := rfl
      rw [h_eq]
      refine continuous_finsetSum Finset.univ fun α _ => ?_
      have hsc : Continuous fun py : ℝ × SpacetimePt4 =>
          ∑ ρ : Fin 4, py.2 ρ * rayConnMat4 g4 p_c z py.1 ρ α := by
        refine continuous_finsetSum Finset.univ fun ρ _ => ?_
        refine (((EuclideanSpace.proj ρ : SpacetimePt4 →L[ℝ] ℝ).continuous.comp
          continuous_snd).mul ?_)
        dsimp [rayConnMat4]
        refine continuous_finsetSum Finset.univ fun γ _ => ?_
        have hpath : Continuous (fun py : ℝ × SpacetimePt4 => p_c + clamp01 py.1 • (z - p_c)) :=
          continuous_const.add ((continuous_clamp01.comp continuous_fst).smul continuous_const)
        have hΓ_c : Continuous (fun py : ℝ × SpacetimePt4 =>
            christoffel4 g4 (p_c + clamp01 py.1 • (z - p_c)) ρ γ α) :=
          ((hΓ2 ρ γ α).continuousOn.mono hball_U).comp_continuous hpath fun py => hray_in_K z hz py.1
        exact hΓ_c.mul continuous_const
      exact hsc.smul continuous_const
    · intro s _
      refine le_trans (norm_matrixToCLM4_le _) ?_
      calc ∑ ρ : Fin 4, ∑ α : Fin 4, |rayConnMat4 g4 p_c z s ρ α|
          ≤ ∑ _ρ : Fin 4, ∑ _α : Fin 4, (4 * M_Γ * r) := by
            refine Finset.sum_le_sum fun ρ _ => Finset.sum_le_sum fun α _ => ?_
            dsimp [rayConnMat4]
            calc |∑ γ : Fin 4, christoffel4 g4 (p_c + clamp01 s • (z - p_c)) ρ γ α * (z - p_c) γ|
                ≤ ∑ γ : Fin 4, |christoffel4 g4 (p_c + clamp01 s • (z - p_c)) ρ γ α * (z - p_c) γ| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _γ : Fin 4, M_Γ * r := by
                  refine Finset.sum_le_sum fun γ _ => ?_
                  rw [abs_mul]
                  exact mul_le_mul (hΓ_bd _ (hray_in_K z hz s) ρ γ α)
                    (le_trans (norm_coord_le_norm4 (z - p_c) γ) hnorm_z)
                    (abs_nonneg _) (le_of_lt hM_Γ_pos)
              _ = 4 * M_Γ * r := by simp; ring
        _ = M_L := by dsimp [M_L]; simp; ring
  have hY_sol : ∀ z ∈ K,
      convexBallFlatRow4 g4 p_c y₀ z 0 = y₀ ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (convexBallFlatRow4 g4 p_c y₀ z)
          (matrixToCLM4 (rayConnMat4 g4 p_c z s) (convexBallFlatRow4 g4 p_c y₀ z s))
          (Icc (0 : ℝ) 1) s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        ‖convexBallFlatRow4 g4 p_c y₀ z s‖ ≤
          ‖y₀‖ * (1 + M_L * Real.exp (M_L + 1))) := by
    intro z hz
    obtain ⟨hLc, hLbd⟩ := hL_props z hz
    obtain ⟨_, h0, _, hd⟩ := solveLinearODE4_props hLc hM_L_nn hLbd y₀
    refine ⟨h0, hd, fun s hs => ?_⟩
    let D : ℝ → SpacetimePt4 := fun t => convexBallFlatRow4 g4 p_c y₀ z t - y₀
    let D' : ℝ → SpacetimePt4 := fun t =>
      matrixToCLM4 (rayConnMat4 g4 p_c z t) (convexBallFlatRow4 g4 p_c y₀ z t)
    have hD_err := linearODE4_gronwall_error (D := D) (D' := D')
      hM_L_nn (mul_nonneg hM_L_nn (norm_nonneg y₀))
      (by
        change solveLinearODE4 (fun s => matrixToCLM4 (rayConnMat4 g4 p_c z s)) y₀ 0 - y₀ = 0
        rw [h0, sub_self])
      (fun t ht => ((hd t ht).sub (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) y₀)).congr_deriv
        (sub_zero _))
      (fun t ht => by
        have h1 : convexBallFlatRow4 g4 p_c y₀ z t = D t + y₀ := by dsimp [D]; abel
        dsimp [D']
        rw [h1, map_add]
        calc ‖matrixToCLM4 (rayConnMat4 g4 p_c z t) (D t) +
                matrixToCLM4 (rayConnMat4 g4 p_c z t) y₀‖
            ≤ ‖matrixToCLM4 (rayConnMat4 g4 p_c z t) (D t)‖ +
                ‖matrixToCLM4 (rayConnMat4 g4 p_c z t) y₀‖ := norm_add_le _ _
          _ ≤ M_L * ‖D t‖ + M_L * ‖y₀‖ := add_le_add
              (le_trans (ContinuousLinearMap.le_opNorm _ _)
                (mul_le_mul_of_nonneg_right (hLbd t ht) (norm_nonneg _)))
              (le_trans (ContinuousLinearMap.le_opNorm _ _)
                (mul_le_mul_of_nonneg_right (hLbd t ht) (norm_nonneg _))))
      s hs
    calc ‖convexBallFlatRow4 g4 p_c y₀ z s‖
        ≤ ‖D s‖ + ‖y₀‖ := by dsimp [D]; exact norm_le_norm_sub_add _ _
      _ ≤ (M_L * ‖y₀‖) * Real.exp (M_L + 1) + ‖y₀‖ := add_le_add_left hD_err _
      _ = ‖y₀‖ * (1 + M_L * Real.exp (M_L + 1)) := by ring
  -- Difference-quotient `O(‖h‖²)` Grönwall bound around `q ∈ Metric.ball p_c r`
  have hq_K : q ∈ K := Metric.ball_subset_closedBall hq
  let B_Y : ℝ := ‖y₀‖ * (1 + M_L * Real.exp (M_L + 1))
  have hB_Y_nn : 0 ≤ B_Y := by dsimp [B_Y]; positivity
  let L_cand : SpacetimePt4 →L[ℝ] SpacetimePt4 :=
    ∑ β : Fin 4,
      (EuclideanSpace.proj β : SpacetimePt4 →L[ℝ] ℝ).smulRight
        (∑ α : Fin 4,
          (∑ ρ : Fin 4, convexBallFlatRow4 g4 p_c y₀ q 1 ρ *
            christoffel4 g4 q ρ β α) • basisE4 α)
  let δ_q : ℝ := min ((r - dist q p_c) / 2) 1
  have hδ_q_pos : 0 < δ_q := by
    have : dist q p_c < r := hq
    exact lt_min (by linarith) zero_lt_one
  let C_rem : ℝ :=
    4 * (16 * B_Y * C_Γ2 * (r + 1) + 64 * B_Y * M_dΓ + 256 * B_Y * M_Γ ^ 2 +
      1024 * B_Y * M_Γ * (M_dΓ + C_Γ2) * (r + 1))
  have hC_rem_nn : 0 ≤ C_rem := by dsimp [C_rem]; positivity
  have hquad_err : ∀ h : SpacetimePt4, ‖h‖ < δ_q →
      ‖convexBallFlatRow4 g4 p_c y₀ (q + h) 1 - convexBallFlatRow4 g4 p_c y₀ q 1 -
        L_cand h‖ ≤ (C_rem * Real.exp (M_L + 1)) * ‖h‖ ^ 2 := by
    intro h hh_lt
    have hh_le1 : ‖h‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hh_lt (min_le_right _ _))
    have hqh_K : q + h ∈ K := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hqr : ‖q - p_c‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hq
      have h1 : ‖(q + h) - p_c‖ ≤ ‖q - p_c‖ + ‖h‖ := by
        have : (q + h) - p_c = (q - p_c) + h := by abel
        rw [this]; exact norm_add_le _ _
      have h2 : ‖h‖ < (r - dist q p_c) / 2 := lt_of_lt_of_le hh_lt (min_le_left _ _)
      rw [dist_eq_norm] at h2
      linarith only [hqr, h1, h2]
    let Yq : ℝ → SpacetimePt4 := convexBallFlatRow4 g4 p_c y₀ q
    let Yqh : ℝ → SpacetimePt4 := convexBallFlatRow4 g4 p_c y₀ (q + h)
    let x_s : ℝ → SpacetimePt4 := fun s => p_c + s • (q - p_c)
    let v : SpacetimePt4 := q - p_c
    have hv_le : ‖v‖ ≤ r := by simpa [K, v, Metric.mem_closedBall, dist_eq_norm] using hq_K
    have hvh_le : ‖v + h‖ ≤ r + 1 := by
      calc ‖v + h‖ ≤ ‖v‖ + ‖h‖ := norm_add_le _ _
        _ ≤ r + 1 := add_le_add hv_le hh_le1
    let W_h : ℝ → SpacetimePt4 := fun s =>
      ∑ α : Fin 4,
        (∑ ρ : Fin 4, Yq s ρ *
          ∑ β : Fin 4, christoffel4 g4 (x_s s) ρ β α * h β) • basisE4 α
    let Φ_h : ℝ → SpacetimePt4 := fun s => Yq s + s • W_h s
    let Δ_h : ℝ → SpacetimePt4 := fun s => Yqh s - Φ_h s
    have hx_in_K : ∀ s ∈ Icc (0 : ℝ) 1, x_s s ∈ K := fun s hs => by
      have hmem := hray_in_K q hq_K s
      rwa [clamp01_eq_self hs] at hmem
    have hxh_in_K : ∀ s ∈ Icc (0 : ℝ) 1, x_s s + s • h ∈ K := fun s hs => by
      have hmem := hray_in_K (q + h) hqh_K s
      rw [clamp01_eq_self hs] at hmem
      have heq : p_c + s • (q + h - p_c) = x_s s + s • h := by
        dsimp [x_s]; ext α; simp; ring
      rwa [heq] at hmem
    -- Derivative of `W_h` on `Icc 0 1`
    let W_h' : ℝ → SpacetimePt4 := fun s =>
      ∑ α : Fin 4,
        (∑ ρ : Fin 4,
          ((∑ μ : Fin 4, Yq s μ * ∑ γ : Fin 4, christoffel4 g4 (x_s s) μ γ ρ * v γ) *
            (∑ β : Fin 4, christoffel4 g4 (x_s s) ρ β α * h β) +
           Yq s ρ *
            (∑ β : Fin 4,
              (∑ γ : Fin 4, pderivE4 γ (fun w => christoffel4 g4 w ρ β α) (x_s s) * v γ) *
              h β))) • basisE4 α
    have hW_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W_h (W_h' s) (Icc (0 : ℝ) 1) s := by
      intro s hs
      have hYq_d := (hY_sol q hq_K).2.1 s hs
      have hx_U : x_s s ∈ U := hball_U (hx_in_K s hs)
      refine HasDerivWithinAt.fun_sum fun α _ => ?_
      refine (HasDerivWithinAt.fun_sum fun ρ _ => ?_).smul_const (basisE4 α)
      have hYq_ρ_d : HasDerivWithinAt (fun t => Yq t ρ)
          (∑ μ : Fin 4, Yq s μ * ∑ γ : Fin 4, christoffel4 g4 (x_s s) μ γ ρ * v γ)
          (Icc (0 : ℝ) 1) s := by
        have hp := ((EuclideanSpace.proj ρ : SpacetimePt4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt
          s hYq_d)
        have hval : (EuclideanSpace.proj ρ : SpacetimePt4 →L[ℝ] ℝ)
            (matrixToCLM4 (rayConnMat4 g4 p_c q s) (Yq s)) =
            ∑ μ : Fin 4, Yq s μ * ∑ γ : Fin 4, christoffel4 g4 (x_s s) μ γ ρ * v γ := by
          change matrixToCLM4 (rayConnMat4 g4 p_c q s) (Yq s) ρ = _
          rw [matrixToCLM4_apply]
          dsimp [rayConnMat4, x_s, v]
          rw [clamp01_eq_self hs]
        exact hp.congr_deriv hval
      have hΓ_sum_d : HasDerivWithinAt
          (fun t => ∑ β : Fin 4, christoffel4 g4 (x_s t) ρ β α * h β)
          (∑ β : Fin 4,
            (∑ γ : Fin 4, pderivE4 γ (fun w => christoffel4 g4 w ρ β α) (x_s s) * v γ) * h β)
          (Icc (0 : ℝ) 1) s := by
        refine HasDerivWithinAt.fun_sum fun β _ => ?_
        have hΓ_diff : DifferentiableAt ℝ (fun w => christoffel4 g4 w ρ β α) (x_s s) :=
          differentiableAt_of_contDiffOn hU (by decide) (hΓ2 ρ β α) hx_U
        have hxs_d : HasDerivAt x_s v s :=
          ((hasDerivAt_const s p_c).add ((hasDerivAt_id s).smul_const v)).congr_deriv (by simp)
        have hc := (hΓ_diff.hasFDerivAt.comp_hasDerivAt s hxs_d).hasDerivWithinAt
          (s := Icc (0 : ℝ) 1)
        have hdecomp : fderiv ℝ (fun w => christoffel4 g4 w ρ β α) (x_s s) v =
            ∑ γ : Fin 4, pderivE4 γ (fun w => christoffel4 g4 w ρ β α) (x_s s) * v γ := by
          have hv_sum : v = ∑ γ : Fin 4, (v γ) • basisE4 γ := by
            ext κ; fin_cases κ <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four]
          conv_lhs => rw [hv_sum]
          rw [map_sum]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [map_smul, smul_eq_mul, mul_comm]; rfl
        rw [hdecomp] at hc
        exact hc.mul_const (h β)
      exact hYq_ρ_d.fun_mul hΓ_sum_d
    let Δ_h' : ℝ → SpacetimePt4 := fun s =>
      matrixToCLM4 (rayConnMat4 g4 p_c (q + h) s) (Yqh s) -
        (matrixToCLM4 (rayConnMat4 g4 p_c q s) (Yq s) + W_h s + s • W_h' s)
    have hΔ_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Δ_h (Δ_h' s) (Icc (0 : ℝ) 1) s := by
      intro s hs
      have hd_qh := (hY_sol (q + h) hqh_K).2.1 s hs
      have hd_q := (hY_sol q hq_K).2.1 s hs
      have hd_sW : HasDerivWithinAt (fun t : ℝ => t • W_h t)
          (s • W_h' s + (1 : ℝ) • W_h s) (Icc (0 : ℝ) 1) s :=
        (hasDerivWithinAt_id s (Icc (0 : ℝ) 1)).fun_smul (hW_deriv s hs)
      rw [one_smul] at hd_sW
      have hd_Φ : HasDerivWithinAt Φ_h
          (matrixToCLM4 (rayConnMat4 g4 p_c q s) (Yq s) + W_h s + s • W_h' s)
          (Icc (0 : ℝ) 1) s :=
        (hd_q.fun_add hd_sW).congr_deriv (by abel)
      exact hd_qh.fun_sub hd_Φ
    have hΔ0 : Δ_h 0 = 0 := by
      dsimp [Δ_h, Φ_h, Yqh, Yq]
      rw [(hY_sol (q + h) hqh_K).1, (hY_sol q hq_K).1, zero_smul, add_zero, sub_self]
    have hΔ_gronwall : ∀ s ∈ Icc (0 : ℝ) 1,
        ‖Δ_h' s‖ ≤ M_L * ‖Δ_h s‖ + C_rem * ‖h‖ ^ 2 := by
      intro s hs
      have hx_U : x_s s ∈ U := hball_U (hx_in_K s hs)
      have hsplit : Δ_h' s =
          matrixToCLM4 (rayConnMat4 g4 p_c (q + h) s) (Δ_h s) +
          (matrixToCLM4 (rayConnMat4 g4 p_c (q + h) s) (Φ_h s) -
            (matrixToCLM4 (rayConnMat4 g4 p_c q s) (Yq s) + W_h s + s • W_h' s)) := by
        dsimp [Δ_h', Δ_h]
        rw [map_sub]
        abel
      rw [hsplit]
      have hterm1 :
          ‖matrixToCLM4 (rayConnMat4 g4 p_c (q + h) s) (Δ_h s)‖ ≤ M_L * ‖Δ_h s‖ :=
        le_trans (ContinuousLinearMap.le_opNorm _ _)
          (mul_le_mul_of_nonneg_right ((hL_props (q + h) hqh_K).2 s hs) (norm_nonneg _))
      let Rem : SpacetimePt4 :=
        matrixToCLM4 (rayConnMat4 g4 p_c (q + h) s) (Φ_h s) -
          (matrixToCLM4 (rayConnMat4 g4 p_c q s) (Yq s) + W_h s + s • W_h' s)
      suffices hRem_bd : ‖Rem‖ ≤ C_rem * ‖h‖ ^ 2 by
        exact le_trans (norm_add_le _ _) (add_le_add hterm1 hRem_bd)
      -- Coordinate formula for `Rem α` using `riemann4 g4 (x_s s) = 0`!
      have hRem_coord : ∀ α : Fin 4,
          |Rem α| ≤ (C_rem / 4) * ‖h‖ ^ 2 := by
        intro α
        let δΓ : Fin 4 → Fin 4 → ℝ := fun ρ γ =>
          christoffel4 g4 (x_s s + s • h) ρ γ α - christoffel4 g4 (x_s s) ρ γ α -
            s * ∑ β : Fin 4, pderivE4 β (fun w => christoffel4 g4 w ρ γ α) (x_s s) * h β
        have hδΓ_bd : ∀ ρ γ : Fin 4, |δΓ ρ γ| ≤ C_Γ2 * ‖h‖ ^ 2 := by
          intro ρ γ
          have ht := hΓ_taylor (x_s s) (hx_in_K s hs) (x_s s + s • h) (hxh_in_K s hs) ρ γ α
          have hdiff_eq : (x_s s + s • h) - x_s s = s • h := add_sub_cancel_left _ _
          rw [hdiff_eq, norm_smul, Real.norm_of_nonneg hs.1] at ht
          have hsum_eq :
              (∑ β : Fin 4, pderivE4 β (fun w => christoffel4 g4 w ρ γ α) (x_s s) * (s • h) β) =
              s * ∑ β : Fin 4, pderivE4 β (fun w => christoffel4 g4 w ρ γ α) (x_s s) * h β := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ => ?_
            change _ * (s * h β) = _; ring
          rw [hsum_eq] at ht
          have hs2 : (s * ‖h‖) ^ 2 ≤ ‖h‖ ^ 2 := by
            calc (s * ‖h‖) ^ 2 = s ^ 2 * ‖h‖ ^ 2 := by ring
              _ ≤ 1 * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right
                  (by nlinarith [hs.1, hs.2] : s ^ 2 ≤ 1) (sq_nonneg _)
              _ = ‖h‖ ^ 2 := one_mul _
          exact le_trans ht (mul_le_mul_of_nonneg_left hs2 hC_Γ2_nn)
        have hRem_id :
            Rem α =
              (∑ ρ : Fin 4, Yq s ρ * ∑ γ : Fin 4, δΓ ρ γ * (v + h) γ) +
              (s * ∑ ρ : Fin 4, Yq s ρ *
                ∑ γ : Fin 4, (∑ β : Fin 4,
                  pderivE4 β (fun w => christoffel4 g4 w ρ γ α) (x_s s) * h β) * h γ) +
              (s * ∑ ρ : Fin 4,
                (∑ μ : Fin 4, Yq s μ * ∑ β : Fin 4, christoffel4 g4 (x_s s) μ β ρ * h β) *
                (∑ γ : Fin 4, christoffel4 g4 (x_s s) ρ γ α * h γ)) +
              (s * ∑ ρ : Fin 4,
                (∑ μ : Fin 4, Yq s μ * ∑ β : Fin 4, christoffel4 g4 (x_s s) μ β ρ * h β) *
                (∑ γ : Fin 4, (s * ∑ β : Fin 4,
                  pderivE4 β (fun w => christoffel4 g4 w ρ γ α) (x_s s) * h β + δΓ ρ γ) *
                  (v + h) γ)) := by
          have hqh_ray : ∀ ρ : Fin 4,
              rayConnMat4 g4 p_c (q + h) s ρ α =
                ∑ γ : Fin 4,
                  (christoffel4 g4 (x_s s) ρ γ α +
                    s * ∑ β : Fin 4, pderivE4 β (fun w => christoffel4 g4 w ρ γ α) (x_s s) * h β +
                    δΓ ρ γ) * (v γ + h γ) := by
            intro ρ
            dsimp only [rayConnMat4, δΓ, x_s, v, Matrix.of_apply]
            rw [clamp01_eq_self hs]
            have h1 : p_c + s • (q + h - p_c) = p_c + s • (q - p_c) + s • h := by
              ext κ; simp; ring
            rw [h1]
            refine Finset.sum_congr rfl fun γ _ => ?_
            have h2 : (q + h - p_c) γ = (q - p_c) γ + h γ := by change q γ + h γ - p_c γ = (q γ - p_c γ) + h γ; ring
            rw [h2]; ring
          have hq_ray : ∀ ρ : Fin 4,
              rayConnMat4 g4 p_c q s ρ α =
                ∑ γ : Fin 4, christoffel4 g4 (x_s s) ρ γ α * v γ := by
            intro ρ; dsimp only [rayConnMat4, x_s, v, Matrix.of_apply]; rw [clamp01_eq_self hs]
          have hW_α : ∀ w_vec : Fin 4 → ℝ,
              (∑ α' : Fin 4, w_vec α' • basisE4 α') α = w_vec α := by
            intro w_vec; fin_cases α <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four]
          have hΦ_coord : ∀ ρ : Fin 4,
              Φ_h s ρ = Yq s ρ + s * ∑ β : Fin 4,
                (∑ μ : Fin 4, Yq s μ * christoffel4 g4 (x_s s) μ β ρ) * h β := by
            intro ρ
            change Yq s ρ + s * (W_h s ρ) = _
            dsimp only [W_h]
            have hWρ : (∑ α' : Fin 4,
                (∑ μ : Fin 4, Yq s μ * ∑ β : Fin 4, christoffel4 g4 (x_s s) μ β α' * h β) •
                  basisE4 α') ρ =
                ∑ μ : Fin 4, Yq s μ * ∑ β : Fin 4, christoffel4 g4 (x_s s) μ β ρ * h β := by
              fin_cases ρ <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four]
            rw [hWρ]
            congr 1; congr 1
            simp only [Fin.sum_univ_four]; ring
          have hR_vanish : ∀ μ γ β : Fin 4,
              pderivE4 γ (fun w => christoffel4 g4 w μ β α) (x_s s) +
                (∑ ρ : Fin 4, christoffel4 g4 (x_s s) μ γ ρ * christoffel4 g4 (x_s s) ρ β α) =
              pderivE4 β (fun w => christoffel4 g4 w μ γ α) (x_s s) +
                (∑ ρ : Fin 4, christoffel4 g4 (x_s s) μ β ρ * christoffel4 g4 (x_s s) ρ γ α) := by
            intro μ γ β
            have hr0 := hR_zero (x_s s) hx_U μ α γ β
            unfold riemann4 at hr0
            simp only [Fin.sum_univ_four] at hr0 ⊢
            linarith only [hr0]
          change matrixToCLM4 (rayConnMat4 g4 p_c (q + h) s) (Φ_h s) α -
            (matrixToCLM4 (rayConnMat4 g4 p_c q s) (Yq s) α + W_h s α + s * W_h' s α) = _
          rw [matrixToCLM4_apply, matrixToCLM4_apply]
          dsimp only [W_h, W_h']
          rw [hW_α, hW_α]
          simp_rw [hqh_ray, hq_ray, hΦ_coord]
          have hvh_add : ∀ γ : Fin 4, (v + h) γ = v γ + h γ := fun _ => rfl
          simp_rw [hvh_add]
          exact abstract_ray_remainder_id4 (fun μ => Yq s μ) (christoffel4 g4 (x_s s))
            (fun β ρ γ κ => pderivE4 β (fun w => christoffel4 g4 w ρ γ κ) (x_s s))
            δΓ (fun γ => v γ) (fun β => h β) s α hR_vanish
        rw [hRem_id]
        have hY_bd : ∀ μ : Fin 4, |Yq s μ| ≤ B_Y := fun μ =>
          le_trans (norm_coord_le_norm4 (Yq s) μ) ((hY_sol q hq_K).2.2 s hs)
        have hh_c : ∀ β : Fin 4, |h β| ≤ ‖h‖ := norm_coord_le_norm4 h
        have hvh_c : ∀ γ : Fin 4, |(v + h) γ| ≤ r + 1 := fun γ =>
          le_trans (norm_coord_le_norm4 (v + h) γ) hvh_le
        have hs_abs : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2
        have ht1 :
            |∑ ρ : Fin 4, Yq s ρ * ∑ γ : Fin 4, δΓ ρ γ * (v + h) γ| ≤
              16 * B_Y * C_Γ2 * (r + 1) * ‖h‖ ^ 2 := by
          calc |∑ ρ : Fin 4, Yq s ρ * ∑ γ : Fin 4, δΓ ρ γ * (v + h) γ|
              ≤ ∑ ρ : Fin 4, |Yq s ρ| * ∑ γ : Fin 4, |δΓ ρ γ| * |(v + h) γ| := by
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ρ _ => ?_)
                rw [abs_mul]
                refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun γ _ => ?_)
                rw [abs_mul]
            _ ≤ ∑ _ρ : Fin 4, B_Y * ∑ _γ : Fin 4, (C_Γ2 * ‖h‖ ^ 2) * (r + 1) := by
                refine Finset.sum_le_sum fun ρ _ => mul_le_mul (hY_bd ρ)
                  (Finset.sum_le_sum fun γ _ => mul_le_mul (hδΓ_bd ρ γ) (hvh_c γ)
                    (abs_nonneg _) (mul_nonneg hC_Γ2_nn (sq_nonneg _)))
                  (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) hB_Y_nn
            _ = 16 * B_Y * C_Γ2 * (r + 1) * ‖h‖ ^ 2 := by simp; ring
        have ht2 :
            |s * ∑ ρ : Fin 4, Yq s ρ *
              ∑ γ : Fin 4, (∑ β : Fin 4,
                pderivE4 β (fun w => christoffel4 g4 w ρ γ α) (x_s s) * h β) * h γ| ≤
              64 * B_Y * M_dΓ * ‖h‖ ^ 2 := by
          rw [abs_mul]
          refine le_trans (mul_le_mul_of_nonneg_right hs_abs (abs_nonneg _)) ?_
          rw [one_mul]
          calc |∑ ρ : Fin 4, Yq s ρ *
                ∑ γ : Fin 4, (∑ β : Fin 4,
                  pderivE4 β (fun w => christoffel4 g4 w ρ γ α) (x_s s) * h β) * h γ|
              ≤ ∑ _ρ : Fin 4, B_Y * ∑ _γ : Fin 4, (4 * M_dΓ * ‖h‖) * ‖h‖ := by
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ρ _ => ?_)
                rw [abs_mul]
                refine mul_le_mul (hY_bd ρ) ?_ (abs_nonneg _) hB_Y_nn
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun γ _ => ?_)
                rw [abs_mul]
                refine mul_le_mul ?_ (hh_c γ) (abs_nonneg _) (by positivity)
                calc |∑ β : Fin 4, pderivE4 β (fun w => christoffel4 g4 w ρ γ α) (x_s s) * h β|
                    ≤ ∑ _β : Fin 4, M_dΓ * ‖h‖ := by
                      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun β _ => ?_)
                      rw [abs_mul]
                      exact mul_le_mul (hdΓ_bd _ (hx_in_K s hs) β ρ γ α) (hh_c β)
                        (abs_nonneg _) hM_dΓ_nn
                  _ = 4 * M_dΓ * ‖h‖ := by simp; ring
            _ = 64 * B_Y * M_dΓ * ‖h‖ ^ 2 := by simp; ring
        have hYΓh_bd : ∀ ρ : Fin 4,
            |∑ μ : Fin 4, Yq s μ * ∑ β : Fin 4, christoffel4 g4 (x_s s) μ β ρ * h β| ≤
              16 * B_Y * M_Γ * ‖h‖ := by
          intro ρ
          calc |∑ μ : Fin 4, Yq s μ * ∑ β : Fin 4, christoffel4 g4 (x_s s) μ β ρ * h β|
              ≤ ∑ _μ : Fin 4, B_Y * (4 * M_Γ * ‖h‖) := by
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun μ _ => ?_)
                rw [abs_mul]
                refine mul_le_mul (hY_bd μ) ?_ (abs_nonneg _) hB_Y_nn
                calc |∑ β : Fin 4, christoffel4 g4 (x_s s) μ β ρ * h β|
                    ≤ ∑ _β : Fin 4, M_Γ * ‖h‖ := by
                      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun β _ => ?_)
                      rw [abs_mul]
                      exact mul_le_mul (hΓ_bd _ (hx_in_K s hs) μ β ρ) (hh_c β)
                        (abs_nonneg _) (le_of_lt hM_Γ_pos)
                  _ = 4 * M_Γ * ‖h‖ := by simp; ring
            _ = 16 * B_Y * M_Γ * ‖h‖ := by simp; ring
        have ht3 :
            |s * ∑ ρ : Fin 4,
              (∑ μ : Fin 4, Yq s μ * ∑ β : Fin 4, christoffel4 g4 (x_s s) μ β ρ * h β) *
              (∑ γ : Fin 4, christoffel4 g4 (x_s s) ρ γ α * h γ)| ≤
              256 * B_Y * M_Γ ^ 2 * ‖h‖ ^ 2 := by
          rw [abs_mul]
          refine le_trans (mul_le_mul_of_nonneg_right hs_abs (abs_nonneg _)) ?_
          rw [one_mul]
          calc |∑ ρ : Fin 4,
                (∑ μ : Fin 4, Yq s μ * ∑ β : Fin 4, christoffel4 g4 (x_s s) μ β ρ * h β) *
                (∑ γ : Fin 4, christoffel4 g4 (x_s s) ρ γ α * h γ)|
              ≤ ∑ _ρ : Fin 4, (16 * B_Y * M_Γ * ‖h‖) * (4 * M_Γ * ‖h‖) := by
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ρ _ => ?_)
                rw [abs_mul]
                refine mul_le_mul (hYΓh_bd ρ) ?_ (abs_nonneg _) (by positivity)
                calc |∑ γ : Fin 4, christoffel4 g4 (x_s s) ρ γ α * h γ|
                    ≤ ∑ _γ : Fin 4, M_Γ * ‖h‖ := by
                      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun γ _ => ?_)
                      rw [abs_mul]
                      exact mul_le_mul (hΓ_bd _ (hx_in_K s hs) ρ γ α) (hh_c γ)
                        (abs_nonneg _) (le_of_lt hM_Γ_pos)
                  _ = 4 * M_Γ * ‖h‖ := by simp; ring
            _ = 256 * B_Y * M_Γ ^ 2 * ‖h‖ ^ 2 := by simp; ring
        have ht4 :
            |s * ∑ ρ : Fin 4,
              (∑ μ : Fin 4, Yq s μ * ∑ β : Fin 4, christoffel4 g4 (x_s s) μ β ρ * h β) *
              (∑ γ : Fin 4, (s * ∑ β : Fin 4,
                pderivE4 β (fun w => christoffel4 g4 w ρ γ α) (x_s s) * h β + δΓ ρ γ) *
                (v + h) γ)| ≤
              1024 * B_Y * M_Γ * (M_dΓ + C_Γ2) * (r + 1) * ‖h‖ ^ 2 := by
          rw [abs_mul]
          refine le_trans (mul_le_mul_of_nonneg_right hs_abs (abs_nonneg _)) ?_
          rw [one_mul]
          calc |∑ ρ : Fin 4,
                (∑ μ : Fin 4, Yq s μ * ∑ β : Fin 4, christoffel4 g4 (x_s s) μ β ρ * h β) *
                (∑ γ : Fin 4, (s * ∑ β : Fin 4,
                  pderivE4 β (fun w => christoffel4 g4 w ρ γ α) (x_s s) * h β + δΓ ρ γ) *
                  (v + h) γ)|
              ≤ ∑ _ρ : Fin 4, (16 * B_Y * M_Γ * ‖h‖) *
                  (4 * (4 * M_dΓ * ‖h‖ + C_Γ2 * ‖h‖) * (r + 1)) := by
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ρ _ => ?_)
                rw [abs_mul]
                refine mul_le_mul (hYΓh_bd ρ) ?_ (abs_nonneg _) (by positivity)
                calc |∑ γ : Fin 4, (s * ∑ β : Fin 4,
                      pderivE4 β (fun w => christoffel4 g4 w ρ γ α) (x_s s) * h β + δΓ ρ γ) *
                      (v + h) γ|
                    ≤ ∑ _γ : Fin 4, (4 * M_dΓ * ‖h‖ + C_Γ2 * ‖h‖) * (r + 1) := by
                      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun γ _ => ?_)
                      rw [abs_mul]
                      refine mul_le_mul ?_ (hvh_c γ) (abs_nonneg _) (by positivity)
                      refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
                      · rw [abs_mul]
                        refine le_trans (mul_le_mul_of_nonneg_right hs_abs (abs_nonneg _)) ?_
                        rw [one_mul]
                        calc |∑ β : Fin 4, pderivE4 β (fun w => christoffel4 g4 w ρ γ α) (x_s s) * h β|
                            ≤ ∑ _β : Fin 4, M_dΓ * ‖h‖ := by
                              refine le_trans (Finset.abs_sum_le_sum_abs _ _)
                                (Finset.sum_le_sum fun β _ => ?_)
                              rw [abs_mul]
                              exact mul_le_mul (hdΓ_bd _ (hx_in_K s hs) β ρ γ α) (hh_c β)
                                (abs_nonneg _) hM_dΓ_nn
                          _ = 4 * M_dΓ * ‖h‖ := by simp; ring
                      · calc |δΓ ρ γ| ≤ C_Γ2 * ‖h‖ ^ 2 := hδΓ_bd ρ γ
                          _ = C_Γ2 * ‖h‖ * ‖h‖ := by ring
                          _ ≤ C_Γ2 * ‖h‖ * 1 := mul_le_mul_of_nonneg_left hh_le1
                              (mul_nonneg hC_Γ2_nn (norm_nonneg h))
                          _ = C_Γ2 * ‖h‖ := mul_one _
                  _ = 4 * (4 * M_dΓ * ‖h‖ + C_Γ2 * ‖h‖) * (r + 1) := by simp; ring
            _ ≤ 1024 * B_Y * M_Γ * (M_dΓ + C_Γ2) * (r + 1) * ‖h‖ ^ 2 := by
                simp
                have hnn1 : 0 ≤ B_Y * M_Γ * M_dΓ * (r + 1) * ‖h‖ ^ 2 := by positivity
                have hnn2 : 0 ≤ B_Y * M_Γ * C_Γ2 * (r + 1) * ‖h‖ ^ 2 := by positivity
                linarith only [hnn1, hnn2]
        have htri1 := abs_add_le
          ((∑ ρ : Fin 4, Yq s ρ * ∑ γ : Fin 4, δΓ ρ γ * (v + h) γ) +
           (s * ∑ ρ : Fin 4, Yq s ρ *
              ∑ γ : Fin 4, (∑ β : Fin 4,
                pderivE4 β (fun w => christoffel4 g4 w ρ γ α) (x_s s) * h β) * h γ) +
           (s * ∑ ρ : Fin 4,
              (∑ μ : Fin 4, Yq s μ * ∑ β : Fin 4, christoffel4 g4 (x_s s) μ β ρ * h β) *
              (∑ γ : Fin 4, christoffel4 g4 (x_s s) ρ γ α * h γ)))
          (s * ∑ ρ : Fin 4,
              (∑ μ : Fin 4, Yq s μ * ∑ β : Fin 4, christoffel4 g4 (x_s s) μ β ρ * h β) *
              (∑ γ : Fin 4, (s * ∑ β : Fin 4,
                pderivE4 β (fun w => christoffel4 g4 w ρ γ α) (x_s s) * h β + δΓ ρ γ) *
                (v + h) γ))
        have htri2 := abs_add_le
          ((∑ ρ : Fin 4, Yq s ρ * ∑ γ : Fin 4, δΓ ρ γ * (v + h) γ) +
           (s * ∑ ρ : Fin 4, Yq s ρ *
              ∑ γ : Fin 4, (∑ β : Fin 4,
                pderivE4 β (fun w => christoffel4 g4 w ρ γ α) (x_s s) * h β) * h γ))
          (s * ∑ ρ : Fin 4,
              (∑ μ : Fin 4, Yq s μ * ∑ β : Fin 4, christoffel4 g4 (x_s s) μ β ρ * h β) *
              (∑ γ : Fin 4, christoffel4 g4 (x_s s) ρ γ α * h γ))
        have htri3 := abs_add_le
          (∑ ρ : Fin 4, Yq s ρ * ∑ γ : Fin 4, δΓ ρ γ * (v + h) γ)
          (s * ∑ ρ : Fin 4, Yq s ρ *
              ∑ γ : Fin 4, (∑ β : Fin 4,
                pderivE4 β (fun w => christoffel4 g4 w ρ γ α) (x_s s) * h β) * h γ)
        have hsum_eq_C :
            16 * B_Y * C_Γ2 * (r + 1) * ‖h‖ ^ 2 +
            64 * B_Y * M_dΓ * ‖h‖ ^ 2 +
            256 * B_Y * M_Γ ^ 2 * ‖h‖ ^ 2 +
            1024 * B_Y * M_Γ * (M_dΓ + C_Γ2) * (r + 1) * ‖h‖ ^ 2 =
            (C_rem / 4) * ‖h‖ ^ 2 := by
          dsimp [C_rem]; ring
        linarith only [htri1, htri2, htri3, ht1, ht2, ht3, ht4, hsum_eq_C]
      have hRem_sum : Rem = ∑ α : Fin 4, (Rem α) • basisE4 α := by
        ext α; fin_cases α <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four]
      rw [hRem_sum]
      calc ‖∑ α : Fin 4, (Rem α) • basisE4 α‖
          ≤ ∑ α : Fin 4, ‖(Rem α) • basisE4 α‖ := norm_sum_le _ _
        _ ≤ ∑ _α : Fin 4, (C_rem / 4) * ‖h‖ ^ 2 := by
            refine Finset.sum_le_sum fun α _ => ?_
            rw [norm_smul, Real.norm_eq_abs]
            exact le_trans (mul_le_mul_of_nonneg_left (norm_basisE4_le_one α) (abs_nonneg _))
              (by rw [mul_one]; exact hRem_coord α)
        _ = C_rem * ‖h‖ ^ 2 := by simp; ring
    have hgr1 := linearODE4_gronwall_error hM_L_nn
      (mul_nonneg hC_rem_nn (sq_nonneg ‖h‖)) hΔ0 hΔ_deriv hΔ_gronwall 1 ⟨zero_le_one, le_rfl⟩
    have hΔ1_eq : Δ_h 1 =
        convexBallFlatRow4 g4 p_c y₀ (q + h) 1 - convexBallFlatRow4 g4 p_c y₀ q 1 -
          L_cand h := by
      have hx1 : x_s 1 = q := by dsimp only [x_s]; rw [one_smul, add_sub_cancel]
      have hΦ1 : Φ_h 1 = convexBallFlatRow4 g4 p_c y₀ q 1 + W_h 1 := by
        dsimp only [Φ_h, Yq]; rw [one_smul]
      have hL_eq : L_cand h = W_h 1 := by
        dsimp only [L_cand, W_h, Yq]
        rw [hx1, _root_.sum_apply]
        ext α
        have hl :
            (∑ β : Fin 4,
              ((EuclideanSpace.proj β : SpacetimePt4 →L[ℝ] ℝ).smulRight
                (∑ α' : Fin 4,
                  (∑ ρ : Fin 4, convexBallFlatRow4 g4 p_c y₀ q 1 ρ *
                    christoffel4 g4 q ρ β α') • basisE4 α')) h) α =
            ∑ β : Fin 4, h β *
              (∑ ρ : Fin 4, convexBallFlatRow4 g4 p_c y₀ q 1 ρ *
                christoffel4 g4 q ρ β α) := by
          fin_cases α <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four]
        have hr :
            (∑ α' : Fin 4,
              (∑ ρ : Fin 4, convexBallFlatRow4 g4 p_c y₀ q 1 ρ *
                ∑ β : Fin 4, christoffel4 g4 q ρ β α' * h β) • basisE4 α') α =
            ∑ ρ : Fin 4, convexBallFlatRow4 g4 p_c y₀ q 1 ρ *
              ∑ β : Fin 4, christoffel4 g4 q ρ β α * h β := by
          fin_cases α <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four]
        rw [hl, hr]
        simp only [Fin.sum_univ_four]; ring
      change Yqh 1 - Φ_h 1 = _
      rw [hΦ1, hL_eq]; dsimp only [Yqh]; abel
    rw [← hΔ1_eq]
    calc ‖Δ_h 1‖ ≤ C_rem * ‖h‖ ^ 2 * Real.exp (M_L + 1) := hgr1
      _ = (C_rem * Real.exp (M_L + 1)) * ‖h‖ ^ 2 := by ring
  -- Deduce `HasFDerivAt` from the quadratic remainder bound `hquad_err`
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc_pos
  let C_tot : ℝ := C_rem * Real.exp (M_L + 1) + 1
  have hC_tot_pos : 0 < C_tot := by dsimp [C_tot]; positivity
  let δ_final : ℝ := min δ_q (c / C_tot)
  have hδ_final_pos : 0 < δ_final := lt_min hδ_q_pos (div_pos hc_pos hC_tot_pos)
  filter_upwards [Metric.ball_mem_nhds (0 : SpacetimePt4) hδ_final_pos] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh_q : ‖h‖ < δ_q := lt_of_lt_of_le hh (min_le_left _ _)
  have hh_c : ‖h‖ ≤ c / C_tot := le_of_lt (lt_of_lt_of_le hh (min_le_right _ _))
  calc ‖convexBallFlatRow4 g4 p_c y₀ (q + h) 1 - convexBallFlatRow4 g4 p_c y₀ q 1 - L_cand h‖
      ≤ (C_rem * Real.exp (M_L + 1)) * ‖h‖ ^ 2 := hquad_err h hh_q
    _ ≤ C_tot * (‖h‖ * ‖h‖) := by
        have : C_rem * Real.exp (M_L + 1) ≤ C_tot := by dsimp [C_tot]; linarith
        rw [sq]; exact mul_le_mul_of_nonneg_right this (mul_nonneg (norm_nonneg h) (norm_nonneg h))
    _ = (C_tot * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
        exact (le_div_iff₀' hC_tot_pos).mp hh_c

def convexBallFlatFrame4 (g4 : Sym2Field4) (p_c : SpacetimePt4)
    (F_c : Matrix (Fin 4) (Fin 4) ℝ) (q : SpacetimePt4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ α =>
    convexBallFlatRow4 g4 p_c ((WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun β => F_c μ β)) q 1 α

def convexBallFlatMap4 (g4 : Sym2Field4) (p_c : SpacetimePt4)
    (F_c : Matrix (Fin 4) (Fin 4) ℝ) (Ψ_c : SpacetimePt4) (q : SpacetimePt4) : SpacetimePt4 :=
  Ψ_c + ∑ μ : Fin 4,
    (∫ s in (0 : ℝ)..1,
      ∑ α : Fin 4, convexBallFlatFrame4 g4 p_c F_c (p_c + s • (q - p_c)) μ α *
        (q - p_c) α) • basisE4 μ

lemma convexBallFlatFrameMap4_props
    {g4 : Sym2Field4} {U : Set SpacetimePt4} (hU : IsOpen U)
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    (hR_zero : ∀ z ∈ U, ∀ ρ σ α β : Fin 4, riemann4 g4 z ρ σ α β = 0)
    {p_c : SpacetimePt4} {r : ℝ} (hr_pos : 0 < r)
    (hball_U : Metric.closedBall p_c r ⊆ U)
    (F_c : Matrix (Fin 4) (Fin 4) ℝ) (Ψ_c : SpacetimePt4) :
    let B := Metric.ball p_c r
    let F_B := convexBallFlatFrame4 g4 p_c F_c
    let Ψ_B := convexBallFlatMap4 g4 p_c F_c Ψ_c
    F_B p_c = F_c ∧
    Ψ_B p_c = Ψ_c ∧
    (∀ μ α : Fin 4, ContDiffOn ℝ 2 (fun q => F_B q μ α) B) ∧
    (∀ q ∈ B, ∀ μ α β : Fin 4,
      pderivE4 β (fun z => F_B z μ α) q =
        ∑ ρ : Fin 4, F_B q μ ρ * christoffel4 g4 q ρ β α) ∧
    ContDiffOn ℝ 2 Ψ_B B ∧
    (∀ q ∈ B, ∀ μ α : Fin 4,
      pderivE4 α (fun z => Ψ_B z μ) q = F_B q μ α) ∧
    (F_cᵀ * minkowskiMetric4 0 * F_c = g4 p_c →
      ∀ q ∈ B, (F_B q)ᵀ * minkowskiMetric4 0 * F_B q = g4 q) := by
  intro B F_B Ψ_B
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hB_U : B ⊆ U := subset_trans Metric.ball_subset_closedBall hball_U
  have hΓ2 := (contDiffOn_christoffel4_and_riemann4 hU hg4 hlor).1
  -- 1. Basepoint values `F_B p_c = F_c` and `Ψ_B p_c = Ψ_c`
  have hFB_pc : F_B p_c = F_c := by
    ext μ α
    let y₀ : SpacetimePt4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun β => F_c μ β)
    have hray0 : ∀ s : ℝ, rayConnMat4 g4 p_c p_c s = 0 := by
      intro s; ext ρ β; simp [rayConnMat4]
    have hL0 : (fun s : ℝ => matrixToCLM4 (rayConnMat4 g4 p_c p_c s)) = fun _ => 0 := by
      ext s v β; rw [hray0 s, matrixToCLM4_apply]; simp
    have hsol0 : convexBallFlatRow4 g4 p_c y₀ p_c 1 = y₀ := by
      dsimp only [convexBallFlatRow4]
      rw [hL0]
      have hfp := (solveLinearODE4_props (L := fun _ => (0 : SpacetimePt4 →L[ℝ] SpacetimePt4))
        continuous_const le_rfl (fun _ _ => by simp) y₀).2.2.1 1 ⟨zero_le_one, le_rfl⟩
      simpa using hfp
    change convexBallFlatRow4 g4 p_c y₀ p_c 1 α = F_c μ α
    rw [hsol0]; rfl
  have hΨB_pc : Ψ_B p_c = Ψ_c := by
    dsimp only [Ψ_B, convexBallFlatMap4]
    simp
  -- 2. Partial derivatives and `C²` bootstrap of `F_B` on `B`
  have hFB_fderiv : ∀ (μ α : Fin 4), ∀ q ∈ B,
      HasFDerivAt (fun z => F_B z μ α)
        (∑ β : Fin 4, (∑ ρ : Fin 4, F_B q μ ρ * christoffel4 g4 q ρ β α) •
          (EuclideanSpace.proj β : SpacetimePt4 →L[ℝ] ℝ)) q := by
    intro μ α q hq
    let y₀ : SpacetimePt4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun β => F_c μ β)
    have hrow := convexBallFlatRow4_hasFDerivAt hU hg4 hlor hR_zero hr_pos hball_U y₀ hq
    have hc := (EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ).hasFDerivAt.comp q hrow
    refine hc.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, _root_.sum_apply,
      ContinuousLinearMap.smulRight_apply, _root_.smul_apply,
      EuclideanSpace.coe_proj, smul_eq_mul]
    have hlhs :
        ((∑ β : Fin 4, v β • ∑ α' : Fin 4,
          (∑ ρ : Fin 4, convexBallFlatRow4 g4 p_c y₀ q 1 ρ * christoffel4 g4 q ρ β α') •
            basisE4 α') α) =
        ∑ β : Fin 4, v β * (∑ ρ : Fin 4, convexBallFlatRow4 g4 p_c y₀ q 1 ρ * christoffel4 g4 q ρ β α) := by
      fin_cases α <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four]
    rw [hlhs]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [mul_comm]
    rfl
  have hFB_pderiv : ∀ q ∈ B, ∀ μ α β : Fin 4,
      pderivE4 β (fun z => F_B z μ α) q =
        ∑ ρ : Fin 4, F_B q μ ρ * christoffel4 g4 q ρ β α := by
    intro q hq μ α β
    unfold pderivE4
    rw [(hFB_fderiv μ α q hq).fderiv]
    simp only [_root_.sum_apply, _root_.smul_apply,
      EuclideanSpace.coe_proj, smul_eq_mul]
    fin_cases β <;> simp [basisE4, EuclideanSpace.single]
  have hFB_cont : ∀ μ α : Fin 4, ContinuousOn (fun q => F_B q μ α) B :=
    fun μ α q hq => (hFB_fderiv μ α q hq).continuousAt.continuousWithinAt
  have hFB_cd1 : ∀ μ α : Fin 4, ContDiffOn ℝ 1 (fun q => F_B q μ α) B := by
    intro μ α
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hB_open]
    refine ⟨fun q hq => (hFB_fderiv μ α q hq).differentiableAt.differentiableWithinAt,
      fun h => by simp at h, ?_⟩
    have hfd_cd0 : ContDiffOn ℝ 0
        (fun q => ∑ β : Fin 4, (∑ ρ : Fin 4, F_B q μ ρ * christoffel4 g4 q ρ β α) •
          (EuclideanSpace.proj β : SpacetimePt4 →L[ℝ] ℝ)) B := by
      rw [contDiffOn_zero]
      refine continuousOn_finsetSum Finset.univ fun β _ =>
        (continuousOn_finsetSum Finset.univ fun ρ _ =>
          (hFB_cont μ ρ).mul ((hΓ2 ρ β α).continuousOn.mono hB_U)).smul continuousOn_const
    exact hfd_cd0.congr fun q hq => (hFB_fderiv μ α q hq).fderiv
  have hFB_cd2 : ∀ μ α : Fin 4, ContDiffOn ℝ 2 (fun q => F_B q μ α) B := by
    intro μ α
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hB_open]
    refine ⟨fun q hq => (hFB_fderiv μ α q hq).differentiableAt.differentiableWithinAt,
      fun h => by simp at h, ?_⟩
    have hfd_cd1 : ContDiffOn ℝ 1
        (fun q => ∑ β : Fin 4, (∑ ρ : Fin 4, F_B q μ ρ * christoffel4 g4 q ρ β α) •
          (EuclideanSpace.proj β : SpacetimePt4 →L[ℝ] ℝ)) B :=
      ContDiffOn.sum fun β _ =>
        (ContDiffOn.sum fun ρ _ =>
          (hFB_cd1 μ ρ).mul (((hΓ2 ρ β α).of_le (by norm_num)).mono hB_U)).smul contDiffOn_const
    exact hfd_cd1.congr fun q hq => (hFB_fderiv μ α q hq).fderiv
  -- 3. Derivative `∂_α Ψ_B^μ = F_B^μ_α` and `C²` smoothness of `Ψ_B` on `B`
  have hΨB_coord : ∀ (q : SpacetimePt4) (μ : Fin 4),
      Ψ_B q μ = Ψ_c μ + ∫ s in (0 : ℝ)..1,
        ∑ α : Fin 4, F_B (p_c + s • (q - p_c)) μ α * (q - p_c) α := by
    intro q μ
    dsimp only [Ψ_B, convexBallFlatMap4, F_B]
    fin_cases μ <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four]
  have hΨB_fderiv : ∀ (μ : Fin 4), ∀ q ∈ B,
      HasFDerivAt (fun z => Ψ_B z μ)
        (∑ α : Fin 4, F_B q μ α • (EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ)) q := by
    intro μ q hq
    let r' : ℝ := (dist q p_c + r) / 2
    have hq_lt_r' : dist q p_c < r' := by
      have : dist q p_c < r := hq
      dsimp [r']; linarith
    have hr'_lt_r : r' < r := by
      have : dist q p_c < r := hq
      dsimp [r']; linarith
    have hr'_pos : 0 < r' := lt_of_le_of_lt dist_nonneg hq_lt_r'
    let K' : Set SpacetimePt4 := Metric.closedBall p_c r'
    have hK'_B : K' ⊆ B := Metric.closedBall_subset_ball hr'_lt_r
    have hK'_conv : Convex ℝ K' := convex_closedBall p_c r'
    have hFB_taylor_each : ∀ α : Fin 4,
        ∃ C_α : ℝ, 0 ≤ C_α ∧ ∀ x ∈ K', ∀ y ∈ K',
          |F_B y μ α - F_B x μ α -
            ∑ β : Fin 4, pderivE4 β (fun z => F_B z μ α) x * (y - x) β| ≤ C_α * ‖y - x‖ ^ 2 :=
      fun α => c2_taylor_remainder_closedBall4 hB_open (hFB_cd2 μ α) hK'_B
    choose C_F hC_F_nn hC_F using hFB_taylor_each
    let C_Ftot : ℝ := ∑ α : Fin 4, C_F α
    have hC_Ftot_nn : 0 ≤ C_Ftot := Finset.sum_nonneg fun α _ => hC_F_nn α
    have hdF_sum_cont : ContinuousOn
        (fun z : SpacetimePt4 => ∑ α : Fin 4, ∑ β : Fin 4,
          |pderivE4 β (fun w => F_B w μ α) z|) K' :=
      continuousOn_finsetSum Finset.univ fun α _ =>
        continuousOn_finsetSum Finset.univ fun β _ =>
          ((contDiffOn_pderivE4 hB_open (n := 1) (hFB_cd2 μ α) β).continuousOn.mono hK'_B).abs
    obtain ⟨M_dF0, hM_dF0⟩ := (isCompact_closedBall p_c r').exists_bound_of_continuousOn hdF_sum_cont
    let M_dF : ℝ := max M_dF0 0 + 1
    have hM_dF_nn : 0 ≤ M_dF := by dsimp [M_dF]; positivity
    have hdF_bd : ∀ z ∈ K', ∀ α β : Fin 4,
        |pderivE4 β (fun w => F_B w μ α) z| ≤ M_dF := by
      intro z hz α β
      have h2 := Finset.single_le_sum
        (f := fun β' : Fin 4 => |pderivE4 β' (fun w => F_B w μ α) z|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ β)
      have h1 := Finset.single_le_sum
        (f := fun α' : Fin 4 => ∑ β' : Fin 4, |pderivE4 β' (fun w => F_B w μ α') z|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ α)
      have hm := hM_dF0 z hz
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hm
      have hle : M_dF0 ≤ M_dF := by dsimp [M_dF]; linarith [le_max_left M_dF0 0]
      linarith
    let δ_0 : ℝ := min ((r' - dist q p_c) / 2) 1
    have hδ_0_pos : 0 < δ_0 := lt_min (by linarith) zero_lt_one
    let C_Ψ : ℝ := 4 * C_Ftot * (r' + 1) + 16 * M_dF
    have hC_Ψ_nn : 0 ≤ C_Ψ := by dsimp [C_Ψ]; positivity
    have hΨ_quad : ∀ h : SpacetimePt4, ‖h‖ < δ_0 →
        |Ψ_B (q + h) μ - Ψ_B q μ - ∑ α : Fin 4, F_B q μ α * h α| ≤ C_Ψ * ‖h‖ ^ 2 := by
      intro h hh_lt
      have hh_le1 : ‖h‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hh_lt (min_le_right _ _))
      have hq_K' : q ∈ K' := Metric.mem_closedBall.mpr (le_of_lt hq_lt_r')
      have hqh_K' : q + h ∈ K' := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hqr' : ‖q - p_c‖ < r' := by simpa [dist_eq_norm] using hq_lt_r'
        have h1 : ‖(q + h) - p_c‖ ≤ ‖q - p_c‖ + ‖h‖ := by
          have : (q + h) - p_c = (q - p_c) + h := by abel
          rw [this]; exact norm_add_le _ _
        have h2 : ‖h‖ < (r' - dist q p_c) / 2 := lt_of_lt_of_le hh_lt (min_le_left _ _)
        rw [dist_eq_norm] at h2
        linarith only [hqr', h1, h2]
      let v : SpacetimePt4 := q - p_c
      have hvh_le : ‖v + h‖ ≤ r' + 1 := by
        calc ‖v + h‖ ≤ ‖v‖ + ‖h‖ := norm_add_le _ _
          _ ≤ r' + 1 := add_le_add (by simpa [K', v, Metric.mem_closedBall, dist_eq_norm] using hq_K') hh_le1
      let x_s : ℝ → SpacetimePt4 := fun s => p_c + s • v
      have hx_K' : ∀ s ∈ Icc (0 : ℝ) 1, x_s s ∈ K' := fun s hs => by
        have h1 : x_s s = (1 - s) • p_c + s • q := by dsimp [x_s, v]; ext α; simp; ring
        rw [h1]
        exact hK'_conv (Metric.mem_closedBall_self (le_of_lt hr'_pos)) hq_K'
          (by linarith [hs.2]) hs.1 (by ring)
      have hxh_K' : ∀ s ∈ Icc (0 : ℝ) 1, x_s s + s • h ∈ K' := fun s hs => by
        have h1 : x_s s + s • h = (1 - s) • p_c + s • (q + h) := by
          dsimp [x_s, v]; ext α; simp; ring
        rw [h1]
        exact hK'_conv (Metric.mem_closedBall_self (le_of_lt hr'_pos)) hqh_K'
          (by linarith [hs.2]) hs.1 (by ring)
      -- Exact FTC identity `∫_0^1 d/ds (s * ∑ α, F_B (x_s s) μ α * h α) ds = ∑ α, F_B q μ α * h α`
      let g_lin : ℝ → ℝ := fun s => s * ∑ α : Fin 4, F_B (x_s s) μ α * h α
      let g_lin' : ℝ → ℝ := fun s =>
        (∑ α : Fin 4, F_B (x_s s) μ α * h α) +
        s * ∑ α : Fin 4, (∑ β : Fin 4, pderivE4 β (fun z => F_B z μ α) (x_s s) * v β) * h α
      have hg_lin_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g_lin (g_lin' s) (Icc (0 : ℝ) 1) s := by
        intro s hs
        have hxs_B : x_s s ∈ B := hK'_B (hx_K' s hs)
        have hsum_d : HasDerivWithinAt (fun t => ∑ α : Fin 4, F_B (x_s t) μ α * h α)
            (∑ α : Fin 4, (∑ β : Fin 4, pderivE4 β (fun z => F_B z μ α) (x_s s) * v β) * h α)
            (Icc (0 : ℝ) 1) s := by
          refine HasDerivWithinAt.fun_sum fun α _ => ?_
          have hxs_d : HasDerivAt x_s v s :=
            ((hasDerivAt_const s p_c).add ((hasDerivAt_id s).smul_const v)).congr_deriv (by simp)
          have hc := ((hFB_fderiv μ α (x_s s) hxs_B).comp_hasDerivAt s hxs_d).hasDerivWithinAt
            (s := Icc (0 : ℝ) 1)
          have hval : (∑ β : Fin 4, (∑ ρ : Fin 4, F_B (x_s s) μ ρ * christoffel4 g4 (x_s s) ρ β α) •
              (EuclideanSpace.proj β : SpacetimePt4 →L[ℝ] ℝ)) v =
              ∑ β : Fin 4, pderivE4 β (fun z => F_B z μ α) (x_s s) * v β := by
            simp only [_root_.sum_apply, _root_.smul_apply,
              EuclideanSpace.coe_proj, smul_eq_mul, hFB_pderiv (x_s s) hxs_B μ α]
          rw [hval] at hc
          exact hc.mul_const (h α)
        have hd := (hasDerivWithinAt_id s (Icc (0 : ℝ) 1)).fun_mul hsum_d
        exact hd.congr_deriv (by dsimp only [g_lin', id]; ring)
      --Notice `pderivE4 β (F_B · μ α) = pderivE4 α (F_B · μ β)` on `B` by `christoffel4_symm`!
      have hdF_symm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ α β : Fin 4,
          pderivE4 β (fun z => F_B z μ α) (x_s s) =
            pderivE4 α (fun z => F_B z μ β) (x_s s) := by
        intro s hs α β
        have hxs_B : x_s s ∈ B := hK'_B (hx_K' s hs)
        rw [hFB_pderiv (x_s s) hxs_B μ α β, hFB_pderiv (x_s s) hxs_B μ β α]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [christoffel4_symm hU hlor (hB_U hxs_B) ρ β α]
      have hg_lin'_int : IntervalIntegrable g_lin' volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le zero_le_one]
        refine ContinuousOn.add
          (continuousOn_finsetSum Finset.univ fun α _ =>
            ((hFB_cont μ α).comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
              fun s hs => hK'_B (hx_K' s hs)).mul continuousOn_const)
          (continuousOn_id.mul (continuousOn_finsetSum Finset.univ fun α _ =>
            (continuousOn_finsetSum Finset.univ fun β _ =>
              (((contDiffOn_pderivE4 hB_open (n := 1) (hFB_cd2 μ α) β).continuousOn.comp
                (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
                fun s hs => hK'_B (hx_K' s hs))).mul continuousOn_const).mul continuousOn_const))
      have hg_lin_ftc : (∫ s in (0 : ℝ)..1, g_lin' s) = ∑ α : Fin 4, F_B q μ α * h α := by
        have hcont_g : ContinuousOn g_lin (Icc (0 : ℝ) 1) :=
          fun s hs => (hg_lin_d s hs).continuousWithinAt
        have hd_ioo : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt g_lin (g_lin' s) s :=
          fun s hs => (hg_lin_d s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont_g hd_ioo hg_lin'_int]
        dsimp [g_lin, x_s, v]
        simp [add_sub_cancel]
      have hf1_int : IntervalIntegrable
          (fun s => ∑ α : Fin 4, F_B (p_c + s • (q + h - p_c)) μ α * (q + h - p_c) α) volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le zero_le_one]
        refine continuousOn_finsetSum Finset.univ fun α _ =>
          ((hFB_cont μ α).comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
            fun s hs => by
              change p_c + s • (q + h - p_c) ∈ B
              have heq : p_c + s • (q + h - p_c) = x_s s + s • h := by
                dsimp [x_s, v]; ext κ; simp; ring
              rw [heq]; exact hK'_B (hxh_K' s hs)).mul continuousOn_const
      have hf0_int : IntervalIntegrable
          (fun s => ∑ α : Fin 4, F_B (p_c + s • (q - p_c)) μ α * (q - p_c) α) volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le zero_le_one]
        exact continuousOn_finsetSum Finset.univ fun α _ =>
          ((hFB_cont μ α).comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
            fun s hs => hK'_B (hx_K' s hs)).mul continuousOn_const
      rw [hΨB_coord (q + h) μ, hΨB_coord q μ, add_sub_add_left_eq_sub, ← hg_lin_ftc,
        ← intervalIntegral.integral_sub hf1_int hf0_int,
        ← intervalIntegral.integral_sub (hf1_int.sub hf0_int) hg_lin'_int]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (f := fun s =>
          ((∑ α : Fin 4, F_B (p_c + s • (q + h - p_c)) μ α * (q + h - p_c) α) -
           (∑ α : Fin 4, F_B (p_c + s • (q - p_c)) μ α * (q - p_c) α)) - g_lin' s)
        (C := C_Ψ * ‖h‖ ^ 2) fun s hs_ioc => by
          rw [Set.uIoc_of_le zero_le_one] at hs_ioc
          have hs : s ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hs_ioc.1, hs_ioc.2⟩
          rw [Real.norm_eq_abs]
          let δF : Fin 4 → ℝ := fun α =>
            F_B (x_s s + s • h) μ α - F_B (x_s s) μ α -
              s * ∑ β : Fin 4, pderivE4 β (fun z => F_B z μ α) (x_s s) * h β
          have hδF_bd : ∀ α : Fin 4, |δF α| ≤ C_F α * ‖h‖ ^ 2 := by
            intro α
            have ht := hC_F α (x_s s) (hx_K' s hs) (x_s s + s • h) (hxh_K' s hs)
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1] at ht
            have hsum_s :
                (∑ β : Fin 4, pderivE4 β (fun z => F_B z μ α) (x_s s) * (s • h) β) =
                s * ∑ β : Fin 4, pderivE4 β (fun z => F_B z μ α) (x_s s) * h β := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => ?_
              change _ * (s * h β) = _; ring
            rw [hsum_s] at ht
            have hs2 : (s * ‖h‖) ^ 2 ≤ ‖h‖ ^ 2 := by
              calc (s * ‖h‖) ^ 2 = s ^ 2 * ‖h‖ ^ 2 := by ring
                _ ≤ 1 * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right
                    (by nlinarith [hs.1, hs.2] : s ^ 2 ≤ 1) (sq_nonneg _)
                _ = ‖h‖ ^ 2 := one_mul _
            exact le_trans ht (mul_le_mul_of_nonneg_left hs2 (hC_F_nn α))
          have hpt_id :
              ((∑ α : Fin 4, F_B (p_c + s • (q + h - p_c)) μ α * (q + h - p_c) α) -
               (∑ α : Fin 4, F_B (p_c + s • (q - p_c)) μ α * (q - p_c) α)) - g_lin' s =
              (∑ α : Fin 4, δF α * (v + h) α) +
              s * (∑ α : Fin 4, ∑ β : Fin 4,
                pderivE4 β (fun z => F_B z μ α) (x_s s) * h β * h α) := by
            have heq_p : p_c + s • (q + h - p_c) = x_s s + s • h := by
              dsimp [x_s, v]; ext κ; simp; ring
            have heq_v : q + h - p_c = v + h := by dsimp [v]; abel
            have heq_x : p_c + s • (q - p_c) = x_s s := rfl
            have heq_q : q - p_c = v := rfl
            rw [heq_p, heq_v, heq_x, heq_q]
            have hF_exp : ∀ α : Fin 4,
                F_B (x_s s + s • h) μ α =
                  F_B (x_s s) μ α +
                  s * (∑ β : Fin 4, pderivE4 β (fun z => F_B z μ α) (x_s s) * h β) + δF α := by
              intro α; dsimp only [δF]; ring
            simp_rw [hF_exp]
            dsimp only [g_lin']
            have hsym_v :
                (∑ α : Fin 4, (∑ β : Fin 4, pderivE4 β (fun z => F_B z μ α) (x_s s) * v β) * h α) =
                ∑ α : Fin 4, (∑ β : Fin 4, pderivE4 β (fun z => F_B z μ α) (x_s s) * h β) * v α := by
              trans (∑ α : Fin 4, ∑ β : Fin 4,
                  pderivE4 α (fun z => F_B z μ β) (x_s s) * v β * h α)
              · refine Finset.sum_congr rfl fun α _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun β _ => ?_
                rw [hdF_symm s hs α β]
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun β _ => ?_
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun α _ => by ring
            rw [hsym_v]
            have hvh_add : ∀ α : Fin 4, (v + h) α = v α + h α := fun _ => rfl
            simp_rw [hvh_add]
            let fb : Fin 4 → ℝ := fun α => F_B (x_s s) μ α
            let dfb : Fin 4 → Fin 4 → ℝ := fun α β => pderivE4 β (fun z => F_B z μ α) (x_s s)
            change (∑ α : Fin 4, (fb α + s * (∑ β : Fin 4, dfb α β * h β) + δF α) * (v α + h α) -
                ∑ α : Fin 4, fb α * v α) -
              ((∑ α : Fin 4, fb α * h α) + s * (∑ α : Fin 4, (∑ β : Fin 4, dfb α β * h β) * v α)) =
              (∑ α : Fin 4, δF α * (v α + h α)) +
              s * (∑ α : Fin 4, ∑ β : Fin 4, dfb α β * h β * h α)
            simp only [Fin.sum_univ_four]; ring
          rw [hpt_id]
          have h1 : |∑ α : Fin 4, δF α * (v + h) α| ≤ C_Ftot * (r' + 1) * ‖h‖ ^ 2 := by
            calc |∑ α : Fin 4, δF α * (v + h) α|
                ≤ ∑ α : Fin 4, |δF α| * |(v + h) α| := by
                  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun α _ => ?_)
                  rw [abs_mul]
              _ ≤ ∑ α : Fin 4, (C_F α * ‖h‖ ^ 2) * (r' + 1) := by
                  refine Finset.sum_le_sum fun α _ => mul_le_mul (hδF_bd α)
                    (le_trans (norm_coord_le_norm4 (v + h) α) hvh_le)
                    (abs_nonneg _) (mul_nonneg (hC_F_nn α) (sq_nonneg _))
              _ = C_Ftot * (r' + 1) * ‖h‖ ^ 2 := by
                  dsimp [C_Ftot]; simp only [Fin.sum_univ_four]; ring
          have h2 : |s * ∑ α : Fin 4, ∑ β : Fin 4,
              pderivE4 β (fun z => F_B z μ α) (x_s s) * h β * h α| ≤
              16 * M_dF * ‖h‖ ^ 2 := by
            rw [abs_mul, abs_of_nonneg hs.1]
            refine le_trans (mul_le_of_le_one_left (abs_nonneg _) hs.2) ?_
            calc |∑ α : Fin 4, ∑ β : Fin 4, pderivE4 β (fun z => F_B z μ α) (x_s s) * h β * h α|
                ≤ ∑ _α : Fin 4, ∑ _β : Fin 4, M_dF * ‖h‖ * ‖h‖ := by
                  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun α _ => ?_)
                  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun β _ => ?_)
                  rw [abs_mul, abs_mul]
                  exact mul_le_mul
                    (mul_le_mul (hdF_bd _ (hx_K' s hs) α β) (norm_coord_le_norm4 h β)
                      (abs_nonneg _) hM_dF_nn)
                    (norm_coord_le_norm4 h α) (abs_nonneg _) (mul_nonneg hM_dF_nn (norm_nonneg h))
              _ = 16 * M_dF * ‖h‖ ^ 2 := by simp; ring
          have htri := abs_add_le
            (∑ α : Fin 4, δF α * (v + h) α)
            (s * ∑ α : Fin 4, ∑ β : Fin 4, pderivE4 β (fun z => F_B z μ α) (x_s s) * h β * h α)
          have hCF_nn : 0 ≤ C_Ftot * (r' + 1) * ‖h‖ ^ 2 := by positivity
          dsimp [C_Ψ]
          simp only [WithLp.ofLp_add, Pi.add_apply] at h1 htri ⊢
          linarith only [htri, h1, h2, hCF_nn]
      simpa [Real.norm_eq_abs] using hbd
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc_pos
    let C_tot : ℝ := C_Ψ + 1
    have hC_tot_pos : 0 < C_tot := by dsimp [C_tot]; positivity
    let δ_final : ℝ := min δ_0 (c / C_tot)
    have hδ_final_pos : 0 < δ_final := lt_min hδ_0_pos (div_pos hc_pos hC_tot_pos)
    filter_upwards [Metric.ball_mem_nhds (0 : SpacetimePt4) hδ_final_pos] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hh_0 : ‖h‖ < δ_0 := lt_of_lt_of_le hh (min_le_left _ _)
    have hh_c : ‖h‖ ≤ c / C_tot := le_of_lt (lt_of_lt_of_le hh (min_le_right _ _))
    rw [Real.norm_eq_abs]
    have hsum_app :
        ((∑ α : Fin 4, F_B q μ α • (EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ)) h) =
        ∑ α : Fin 4, F_B q μ α * h α := by
      simp [smul_eq_mul]
    rw [hsum_app]
    calc |Ψ_B (q + h) μ - Ψ_B q μ - ∑ α : Fin 4, F_B q μ α * h α|
        ≤ C_Ψ * ‖h‖ ^ 2 := hΨ_quad h hh_0
      _ ≤ (C_tot * ‖h‖) * ‖h‖ := by
          have : C_Ψ ≤ C_tot := by dsimp [C_tot]; linarith
          calc C_Ψ * ‖h‖ ^ 2 ≤ C_tot * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
            _ = (C_tot * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right
          ((le_div_iff₀' hC_tot_pos).mp hh_c) (norm_nonneg h)
  have hΨB_pderiv : ∀ q ∈ B, ∀ μ α : Fin 4,
      pderivE4 α (fun z => Ψ_B z μ) q = F_B q μ α := by
    intro q hq μ α
    unfold pderivE4
    rw [(hΨB_fderiv μ q hq).fderiv]
    simp only [_root_.sum_apply, _root_.smul_apply,
      EuclideanSpace.coe_proj, smul_eq_mul]
    fin_cases α <;> simp [basisE4, EuclideanSpace.single]
  have hΨB_cd2 : ContDiffOn ℝ 2 Ψ_B B := by
    refine contDiffOn_spacetimePt4_of_coords fun μ => ?_
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hB_open]
    refine ⟨fun q hq => (hΨB_fderiv μ q hq).differentiableAt.differentiableWithinAt,
      fun h => by simp at h, ?_⟩
    have hfd_cd1 : ContDiffOn ℝ 1
        (fun q => ∑ α : Fin 4, F_B q μ α • (EuclideanSpace.proj α : SpacetimePt4 →L[ℝ] ℝ)) B :=
      ContDiffOn.sum fun α _ => ((hFB_cd2 μ α).of_le (by norm_num)).smul contDiffOn_const
    exact hfd_cd1.congr fun q hq => (hΨB_fderiv μ q hq).fderiv
  -- 4. Metric pullback `F_Bᵀ * m * F_B = g4` on `B`
  refine ⟨hFB_pc, hΨB_pc, hFB_cd2, hFB_pderiv, hΨB_cd2, hΨB_pderiv, fun hFc_gram q hq => ?_⟩
  let v : SpacetimePt4 := q - p_c
  let x_s : ℝ → SpacetimePt4 := fun s => p_c + s • v
  have hx_B : ∀ s ∈ Icc (0 : ℝ) 1, x_s s ∈ B := fun s hs => by
    rw [Metric.mem_ball, dist_eq_norm] at hq ⊢
    dsimp [x_s, v]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2) hq
  let A_s : ℝ → Fin 4 → Fin 4 → ℝ := fun s ρ κ =>
    ∑ γ : Fin 4, christoffel4 g4 (x_s s) ρ γ κ * v γ
  let Δg : ℝ → Fin 4 → Fin 4 → ℝ := fun s α β =>
    ((F_B (x_s s))ᵀ * minkowskiMetric4 0 * F_B (x_s s)) α β - g4 (x_s s) α β
  have hΔg0 : ∀ α β : Fin 4, Δg 0 α β = 0 := fun α β => by
    dsimp [Δg, x_s]; rw [zero_smul, add_zero, hFB_pc, hFc_gram, sub_self]
  have hΔg_deriv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ α β : Fin 4,
      HasDerivAt (fun t => Δg t α β)
        ((∑ ρ : Fin 4, Δg s β ρ * A_s s ρ α) + (∑ ρ : Fin 4, Δg s α ρ * A_s s ρ β)) s := by
    intro s hs α β
    have hxs_B : x_s s ∈ B := hx_B s hs
    have hxs_U : x_s s ∈ U := hB_U hxs_B
    have hxs_d : HasDerivAt x_s v s :=
      ((hasDerivAt_const s p_c).add ((hasDerivAt_id s).smul_const v)).congr_deriv (by simp)
    have hFB_s_d : ∀ μ κ : Fin 4,
        HasDerivAt (fun t => F_B (x_s t) μ κ)
          (∑ ρ : Fin 4, F_B (x_s s) μ ρ * A_s s ρ κ) s := by
      intro μ κ
      have hc := (hFB_fderiv μ κ (x_s s) hxs_B).comp_hasDerivAt s hxs_d
      refine hc.congr_deriv ?_
      dsimp only [A_s]
      simp only [Fin.sum_univ_four, _root_.add_apply,
        _root_.smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
      ring
    have hgram_eq : ∀ t : ℝ, ∀ κ τ_i : Fin 4,
        ((F_B (x_s t))ᵀ * minkowskiMetric4 0 * F_B (x_s t)) κ τ_i =
        ∑ μ : Fin 4, ∑ ν : Fin 4, minkowskiMetric4 0 μ ν * F_B (x_s t) μ κ * F_B (x_s t) ν τ_i := by
      intro t κ τ_i
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]; ring
    have hgram_d :
        HasDerivAt (fun t => ((F_B (x_s t))ᵀ * minkowskiMetric4 0 * F_B (x_s t)) α β)
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            minkowskiMetric4 0 μ ν *
              ((∑ ρ : Fin 4, F_B (x_s s) μ ρ * A_s s ρ α) * F_B (x_s s) ν β +
               F_B (x_s s) μ α * (∑ ρ : Fin 4, F_B (x_s s) ν ρ * A_s s ρ β))) s := by
      simp_rw [fun t => hgram_eq t α β]
      refine HasDerivAt.fun_sum fun μ _ => HasDerivAt.fun_sum fun ν _ => ?_
      have hd_prod := ((hFB_s_d μ α).const_mul (minkowskiMetric4 0 μ ν)).fun_mul (hFB_s_d ν β)
      exact hd_prod.congr_deriv (by ring)
    have hg_s_d : HasDerivAt (fun t => g4 (x_s t) α β)
        ((∑ ρ : Fin 4, g4 (x_s s) β ρ * A_s s ρ α) +
         (∑ ρ : Fin 4, g4 (x_s s) α ρ * A_s s ρ β)) s := by
      have hg_diff : DifferentiableAt ℝ (fun z => g4 z α β) (x_s s) :=
        differentiableAt_of_contDiffOn hU (by decide) (hg4 α β) hxs_U
      have hc := hg_diff.hasFDerivAt.comp_hasDerivAt s hxs_d
      refine hc.congr_deriv ?_
      have hv_sum : v = ∑ γ : Fin 4, (v γ) • basisE4 γ := by
        ext κ; fin_cases κ <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four]
      conv_lhs => rw [hv_sum]
      rw [map_sum]
      have h1 : (∑ γ : Fin 4, (fderiv ℝ (fun z => g4 z α β) (x_s s)) ((v γ) • basisE4 γ)) =
          ∑ γ : Fin 4,
            ((∑ ρ : Fin 4, g4 (x_s s) β ρ * christoffel4 g4 (x_s s) ρ γ α) +
             (∑ ρ : Fin 4, g4 (x_s s) α ρ * christoffel4 g4 (x_s s) ρ γ β)) * v γ := by
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
        change pderivE4 γ (fun z => g4 z α β) (x_s s) * v γ = _
        rw [pderivE4_g4_eq_christoffel4 hU hlor hxs_U γ α β]
      rw [h1]
      dsimp only [A_s]
      simp only [Fin.sum_univ_four]; ring
    refine (hgram_d.sub hg_s_d).congr_deriv ?_
    dsimp only [Δg]
    simp_rw [hgram_eq s]
    let mm : Fin 4 → Fin 4 → ℝ := minkowskiMetric4 0
    let fm : Fin 4 → Fin 4 → ℝ := F_B (x_s s)
    let am : Fin 4 → Fin 4 → ℝ := A_s s
    let gm : Fin 4 → Fin 4 → ℝ := g4 (x_s s)
    have hm_sym : ∀ μ ν : Fin 4, mm μ ν = mm ν μ := fun μ ν =>
      congrFun (congrFun (satisfiesEinsteinVacuum4_minkowskiMetric4.lorentzian.symm 0 (Set.mem_univ _)).eq ν) μ
    change (∑ μ : Fin 4, ∑ ν : Fin 4,
        mm μ ν * ((∑ ρ : Fin 4, fm μ ρ * am ρ α) * fm ν β +
                  fm μ α * (∑ ρ : Fin 4, fm ν ρ * am ρ β))) -
      ((∑ ρ : Fin 4, gm β ρ * am ρ α) + (∑ ρ : Fin 4, gm α ρ * am ρ β)) =
      (∑ ρ : Fin 4, ((∑ μ : Fin 4, ∑ ν : Fin 4, mm μ ν * fm μ β * fm ν ρ) - gm β ρ) * am ρ α) +
      (∑ ρ : Fin 4, ((∑ μ : Fin 4, ∑ ν : Fin 4, mm μ ν * fm μ α * fm ν ρ) - gm α ρ) * am ρ β)
    have hsplit_sum :
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          mm μ ν * ((∑ ρ : Fin 4, fm μ ρ * am ρ α) * fm ν β +
                    fm μ α * (∑ ρ : Fin 4, fm ν ρ * am ρ β))) =
        (∑ μ : Fin 4, ∑ ν : Fin 4, mm μ ν * ((∑ ρ : Fin 4, fm μ ρ * am ρ α) * fm ν β)) +
        (∑ μ : Fin 4, ∑ ν : Fin 4, mm μ ν * (fm μ α * (∑ ρ : Fin 4, fm ν ρ * am ρ β))) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    have ht1 :
        (∑ μ : Fin 4, ∑ ν : Fin 4, mm μ ν * ((∑ ρ : Fin 4, fm μ ρ * am ρ α) * fm ν β)) =
        ∑ ρ : Fin 4, (∑ μ : Fin 4, ∑ ν : Fin 4, mm μ ν * fm μ β * fm ν ρ) * am ρ α := by
      calc (∑ μ : Fin 4, ∑ ν : Fin 4, mm μ ν * ((∑ ρ : Fin 4, fm μ ρ * am ρ α) * fm ν β))
          = ∑ μ : Fin 4, ∑ ν : Fin 4, mm ν μ * ((∑ ρ : Fin 4, fm ν ρ * am ρ α) * fm μ β) :=
            Finset.sum_comm
        _ = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, (mm μ ν * fm μ β * fm ν ρ) * am ρ α := by
            refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
            rw [hm_sym ν μ, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun ρ _ => by ring
        _ = ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ ν : Fin 4, (mm μ ν * fm μ β * fm ν ρ) * am ρ α :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, (mm μ ν * fm μ β * fm ν ρ) * am ρ α :=
            Finset.sum_comm
        _ = ∑ ρ : Fin 4, (∑ μ : Fin 4, ∑ ν : Fin 4, mm μ ν * fm μ β * fm ν ρ) * am ρ α := by
            refine Finset.sum_congr rfl fun ρ _ => ?_
            simp_rw [Finset.sum_mul]
    have ht2 :
        (∑ μ : Fin 4, ∑ ν : Fin 4, mm μ ν * (fm μ α * (∑ ρ : Fin 4, fm ν ρ * am ρ β))) =
        ∑ ρ : Fin 4, (∑ μ : Fin 4, ∑ ν : Fin 4, mm μ ν * fm μ α * fm ν ρ) * am ρ β := by
      calc (∑ μ : Fin 4, ∑ ν : Fin 4, mm μ ν * (fm μ α * (∑ ρ : Fin 4, fm ν ρ * am ρ β)))
          = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, (mm μ ν * fm μ α * fm ν ρ) * am ρ β := by
            refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun ρ _ => by ring
        _ = ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ ν : Fin 4, (mm μ ν * fm μ α * fm ν ρ) * am ρ β :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, (mm μ ν * fm μ α * fm ν ρ) * am ρ β :=
            Finset.sum_comm
        _ = ∑ ρ : Fin 4, (∑ μ : Fin 4, ∑ ν : Fin 4, mm μ ν * fm μ α * fm ν ρ) * am ρ β := by
            refine Finset.sum_congr rfl fun ρ _ => ?_
            simp_rw [Finset.sum_mul]
    rw [hsplit_sum, ht1, ht2]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    ring
  have hA_cont : ContinuousOn
      (fun s : ℝ => ∑ ρ : Fin 4, ∑ κ : Fin 4, |A_s s ρ κ|) (Icc (0 : ℝ) 1) := by
    refine continuousOn_finsetSum Finset.univ fun ρ _ =>
      continuousOn_finsetSum Finset.univ fun κ _ => ?_
    dsimp [A_s]
    refine (continuousOn_finsetSum Finset.univ fun γ _ => ?_).abs
    exact (((hΓ2 ρ γ κ).continuousOn.comp
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      fun s hs => hB_U (hx_B s hs))).mul continuousOn_const
  obtain ⟨M_A0, hM_A0⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_cont
  let M_A : ℝ := max M_A0 0 + 1
  have hM_A_pos : 0 < M_A := by dsimp [M_A]; positivity
  have hA_bd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ ρ κ : Fin 4, |A_s s ρ κ| ≤ M_A := by
    intro s hs ρ κ
    have h2 := Finset.single_le_sum (f := fun κ' : Fin 4 => |A_s s ρ κ'|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ κ)
    have h1 := Finset.single_le_sum (f := fun ρ' : Fin 4 => ∑ κ' : Fin 4, |A_s s ρ' κ'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ ρ)
    have hm := hM_A0 s hs
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hm
    have hle : M_A0 ≤ M_A := by dsimp [M_A]; linarith [le_max_left M_A0 0]
    linarith
  let S_fn : ℝ → ℝ := fun s => ∑ α : Fin 4, ∑ β : Fin 4, (Δg s α β) ^ 2
  let S_fn' : ℝ → ℝ := fun s =>
    ∑ α : Fin 4, ∑ β : Fin 4,
      2 * Δg s α β *
        ((∑ ρ : Fin 4, Δg s β ρ * A_s s ρ α) + (∑ ρ : Fin 4, Δg s α ρ * A_s s ρ β))
  have hS_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt S_fn (S_fn' s) (Icc (0 : ℝ) 1) s := by
    intro s hs
    dsimp only [S_fn, S_fn']
    refine HasDerivWithinAt.fun_sum fun α _ => HasDerivWithinAt.fun_sum fun β _ => ?_
    simp_rw [sq]
    exact (((hΔg_deriv s hs α β).fun_mul (hΔg_deriv s hs α β)).hasDerivWithinAt
      (s := Icc (0 : ℝ) 1)).congr_deriv (by ring)
  have hS_cont : ContinuousOn S_fn (Icc (0 : ℝ) 1) := fun s hs => (hS_d s hs).continuousWithinAt
  have hS_ici : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivWithinAt S_fn (S_fn' s) (Ici s) s := by
    intro s hs
    have hnhds : Icc (0 : ℝ) 1 ∈ nhdsWithin s (Ici s) := by
      rw [mem_nhdsWithin]
      exact ⟨Iio 1, isOpen_Iio, hs.2, fun r ⟨hr_lt, hr_ge⟩ => ⟨le_trans hs.1 hr_ge, le_of_lt hr_lt⟩⟩
    exact (hS_d s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin hnhds
  have hS'_bd : ∀ s ∈ Ico (0 : ℝ) 1, ‖S_fn' s‖ ≤ (16 * M_A) * ‖S_fn s‖ + 0 := by
    intro s hs_ico
    have hs : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs_ico
    have hS_nn : 0 ≤ S_fn s := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hS_nn, add_zero]
    have hpair_le : ∀ a b c d : Fin 4,
        |2 * Δg s a b * (Δg s c d * A_s s d a)| ≤ M_A * ((Δg s a b) ^ 2 + (Δg s c d) ^ 2) ∧
        |2 * Δg s a b * (Δg s c d * A_s s d b)| ≤ M_A * ((Δg s a b) ^ 2 + (Δg s c d) ^ 2) := by
      intro a b c d
      have h2ab : |2 * Δg s a b * Δg s c d| ≤ (Δg s a b) ^ 2 + (Δg s c d) ^ 2 := by
        rw [abs_le]
        exact ⟨by nlinarith [sq_nonneg (Δg s a b + Δg s c d)],
               by nlinarith [sq_nonneg (Δg s a b - Δg s c d)]⟩
      constructor
      · rw [show 2 * Δg s a b * (Δg s c d * A_s s d a) = (2 * Δg s a b * Δg s c d) * A_s s d a by ring,
          abs_mul, mul_comm M_A]
        exact mul_le_mul h2ab (hA_bd s hs d a) (abs_nonneg _)
          (add_nonneg (sq_nonneg _) (sq_nonneg _))
      · rw [show 2 * Δg s a b * (Δg s c d * A_s s d b) = (2 * Δg s a b * Δg s c d) * A_s s d b by ring,
          abs_mul, mul_comm M_A]
        exact mul_le_mul h2ab (hA_bd s hs d b) (abs_nonneg _)
          (add_nonneg (sq_nonneg _) (sq_nonneg _))
    calc |S_fn' s|
        ≤ ∑ α : Fin 4, ∑ β : Fin 4,
            ((∑ ρ : Fin 4, |2 * Δg s α β * (Δg s β ρ * A_s s ρ α)|) +
             (∑ ρ : Fin 4, |2 * Δg s α β * (Δg s α ρ * A_s s ρ β)|)) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun α _ => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun β _ => ?_)
          rw [mul_add]
          refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
          · rw [Finset.mul_sum]; exact Finset.abs_sum_le_sum_abs _ _
          · rw [Finset.mul_sum]; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ α : Fin 4, ∑ β : Fin 4,
            ((∑ ρ : Fin 4, M_A * ((Δg s α β) ^ 2 + (Δg s β ρ) ^ 2)) +
             (∑ ρ : Fin 4, M_A * ((Δg s α β) ^ 2 + (Δg s α ρ) ^ 2))) := by
          refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => add_le_add ?_ ?_
          · exact Finset.sum_le_sum fun ρ _ => (hpair_le α β β ρ).1
          · exact Finset.sum_le_sum fun ρ _ => (hpair_le α β α ρ).2
      _ = (16 * M_A) * S_fn s := by
          dsimp [S_fn]; simp only [Fin.sum_univ_four]; ring
  have hS0 : ‖S_fn 0‖ ≤ 0 := by
    dsimp [S_fn]; simp [hΔg0]
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hS_cont hS_ici hS0 hS'_bd 1
    ⟨zero_le_one, le_rfl⟩
  have h16_ne : 16 * M_A ≠ 0 := ne_of_gt (by positivity)
  simp only [gronwallBound, h16_ne, ↓reduceIte, zero_mul, zero_div, add_zero] at hgr
  have hS1_zero : S_fn 1 = 0 := norm_le_zero_iff.mp hgr
  ext α β
  have hsingle : (Δg 1 α β) ^ 2 ≤ S_fn 1 := by
    have h2 := Finset.single_le_sum (f := fun β' : Fin 4 => (Δg 1 α β') ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ β)
    have h1 := Finset.single_le_sum
      (f := fun α' : Fin 4 => ∑ β' : Fin 4, (Δg 1 α' β') ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ α)
    exact le_trans h2 h1
  rw [hS1_zero] at hsingle
  have h0 : Δg 1 α β = 0 := sq_eq_zero_iff.mp (le_antisymm hsingle (sq_nonneg _))
  dsimp [Δg, x_s, v] at h0
  rw [one_smul, add_sub_cancel] at h0
  linarith

/-- Uniqueness of flat `(F, Ψ)` pairs on any convex open subset `W ⊆ U` sharing a single basepoint
value `(F₁ q₀, Ψ₁ q₀) = (F₂ q₀, Ψ₂ q₀)`. -/
lemma flatFrameMap_unique_on_convex4
    {g4 : Sym2Field4} {U : Set SpacetimePt4} (hU : IsOpen U)
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {W : Set SpacetimePt4} (hW_open : IsOpen W) (hW_conv : Convex ℝ W) (hW_U : W ⊆ U)
    {F₁ F₂ : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ}
    {Ψ₁ Ψ₂ : SpacetimePt4 → SpacetimePt4}
    (hF₁_cd : ∀ μ α : Fin 4, ContDiffOn ℝ 1 (fun z => F₁ z μ α) W)
    (hF₂_cd : ∀ μ α : Fin 4, ContDiffOn ℝ 1 (fun z => F₂ z μ α) W)
    (hF₁_pd : ∀ z ∈ W, ∀ μ α β : Fin 4,
      pderivE4 β (fun w => F₁ w μ α) z = ∑ ρ : Fin 4, F₁ z μ ρ * christoffel4 g4 z ρ β α)
    (hF₂_pd : ∀ z ∈ W, ∀ μ α β : Fin 4,
      pderivE4 β (fun w => F₂ w μ α) z = ∑ ρ : Fin 4, F₂ z μ ρ * christoffel4 g4 z ρ β α)
    (hΨ₁_cd : ContDiffOn ℝ 1 Ψ₁ W)
    (hΨ₂_cd : ContDiffOn ℝ 1 Ψ₂ W)
    (hΨ₁_pd : ∀ z ∈ W, ∀ μ α : Fin 4, pderivE4 α (fun w => Ψ₁ w μ) z = F₁ z μ α)
    (hΨ₂_pd : ∀ z ∈ W, ∀ μ α : Fin 4, pderivE4 α (fun w => Ψ₂ w μ) z = F₂ z μ α)
    {q₀ : SpacetimePt4} (hq₀ : q₀ ∈ W)
    (hF0 : F₁ q₀ = F₂ q₀) (hΨ0 : Ψ₁ q₀ = Ψ₂ q₀)
    {q : SpacetimePt4} (hq : q ∈ W) :
    F₁ q = F₂ q ∧ Ψ₁ q = Ψ₂ q := by
  have hΓ2 := (contDiffOn_christoffel4_and_riemann4 hU hg4 hlor).1
  let v : SpacetimePt4 := q - q₀
  let x_s : ℝ → SpacetimePt4 := fun s => q₀ + s • v
  have hx_W : ∀ s ∈ Icc (0 : ℝ) 1, x_s s ∈ W := fun s hs => by
    have h1 : x_s s = (1 - s) • q₀ + s • q := by dsimp [x_s, v]; ext α; simp; ring
    rw [h1]
    exact hW_conv hq₀ hq (by linarith [hs.2]) hs.1 (by ring)
  have hxs_d : ∀ s : ℝ, HasDerivAt x_s v s := fun s =>
    ((hasDerivAt_const s q₀).add ((hasDerivAt_id s).smul_const v)).congr_deriv (by simp)
  have hF_along : ∀ s ∈ Icc (0 : ℝ) 1, F₁ (x_s s) = F₂ (x_s s) := by
    let A_s : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s =>
      Matrix.of fun ρ α => ∑ β : Fin 4, christoffel4 g4 (x_s s) ρ β α * v β
    have hA_cont : ContinuousOn (fun s : ℝ => ∑ ρ : Fin 4, ∑ α : Fin 4, |A_s s ρ α|)
        (Icc (0 : ℝ) 1) :=
      continuousOn_finsetSum Finset.univ fun ρ _ =>
        continuousOn_finsetSum Finset.univ fun α _ =>
          (continuousOn_finsetSum Finset.univ fun β _ =>
            (((hΓ2 ρ β α).continuousOn.comp
              (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
              fun s hs => hW_U (hx_W s hs))).mul continuousOn_const).abs
    obtain ⟨M_0, hM_0⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_cont
    let M_A : ℝ := max M_0 0
    have hM_A_nn : 0 ≤ M_A := le_max_right _ _
    have hA_norm : ∀ s ∈ Icc (0 : ℝ) 1, ‖matrixToCLM4 (A_s s)‖ ≤ M_A := fun s hs => by
      refine le_trans (norm_matrixToCLM4_le _) ?_
      have hm := hM_0 s hs
      rw [Real.norm_eq_abs] at hm
      exact le_trans (le_trans (le_abs_self _) hm) (le_max_left _ _)
    have hrow_eq : ∀ (μ : Fin 4), ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ α : Fin 4, F₁ (x_s s) μ α = F₂ (x_s s) μ α := by
      intro μ
      let D : ℝ → SpacetimePt4 := fun s =>
        (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun α => F₁ (x_s s) μ α - F₂ (x_s s) μ α)
      let D' : ℝ → SpacetimePt4 := fun s => matrixToCLM4 (A_s s) (D s)
      have hD0 : D 0 = 0 := by
        ext α; change F₁ (x_s 0) μ α - F₂ (x_s 0) μ α = 0
        dsimp [x_s]; rw [zero_smul, add_zero, hF0, sub_self]
      have hD_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt D (D' s) (Icc (0 : ℝ) 1) s := by
        intro s hs
        have hxsW := hx_W s hs
        have hvec_eq : D = fun t => ∑ α : Fin 4, (F₁ (x_s t) μ α - F₂ (x_s t) μ α) • basisE4 α := by
          ext t α; fin_cases α <;> simp [D, basisE4, EuclideanSpace.single, Fin.sum_univ_four]
        have hD'_eq : D' s =
            ∑ α : Fin 4,
              (∑ ρ : Fin 4, (F₁ (x_s s) μ ρ - F₂ (x_s s) μ ρ) * A_s s ρ α) • basisE4 α := by
          ext α
          have h1 : D' s α = ∑ ρ : Fin 4, D s ρ * A_s s ρ α := matrixToCLM4_apply (A_s s) (D s) α
          rw [h1]
          fin_cases α <;> simp [D, basisE4, EuclideanSpace.single, Fin.sum_univ_four]
        rw [hvec_eq, hD'_eq]
        refine HasDerivWithinAt.fun_sum fun α _ => ?_
        have hd1 : DifferentiableAt ℝ (fun z => F₁ z μ α) (x_s s) :=
          differentiableAt_of_contDiffOn hW_open le_rfl (hF₁_cd μ α) hxsW
        have hd2 : DifferentiableAt ℝ (fun z => F₂ z μ α) (x_s s) :=
          differentiableAt_of_contDiffOn hW_open le_rfl (hF₂_cd μ α) hxsW
        have hc1 := (hd1.hasFDerivAt.comp_hasDerivAt s (hxs_d s)).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
        have hc2 := (hd2.hasFDerivAt.comp_hasDerivAt s (hxs_d s)).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
        have hval : fderiv ℝ (fun z => F₁ z μ α) (x_s s) v -
            fderiv ℝ (fun z => F₂ z μ α) (x_s s) v =
            ∑ ρ : Fin 4, (F₁ (x_s s) μ ρ - F₂ (x_s s) μ ρ) * A_s s ρ α := by
          have hv_sum : v = ∑ β : Fin 4, (v β) • basisE4 β := by
            ext κ; fin_cases κ <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four]
          have he1 : fderiv ℝ (fun z => F₁ z μ α) (x_s s) v =
              ∑ β : Fin 4, pderivE4 β (fun z => F₁ z μ α) (x_s s) * v β := by
            conv_lhs => rw [hv_sum]; rw [map_sum]
            exact Finset.sum_congr rfl fun β _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
          have he2 : fderiv ℝ (fun z => F₂ z μ α) (x_s s) v =
              ∑ β : Fin 4, pderivE4 β (fun z => F₂ z μ α) (x_s s) * v β := by
            conv_lhs => rw [hv_sum]; rw [map_sum]
            exact Finset.sum_congr rfl fun β _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
          rw [he1, he2]
          simp_rw [hF₁_pd (x_s s) hxsW μ α, hF₂_pd (x_s s) hxsW μ α]
          dsimp [A_s]
          simp only [Fin.sum_univ_four]; ring
        exact ((hc1.sub hc2).congr_deriv hval).smul_const (basisE4 α)
      have herr := linearODE4_gronwall_error hM_A_nn le_rfl hD0 hD_d
        (fun s hs => by
          rw [add_zero]
          exact le_trans (ContinuousLinearMap.le_opNorm _ _)
            (mul_le_mul_of_nonneg_right (hA_norm s hs) (norm_nonneg _)))
      intro s hs α
      have h0 : D s = 0 := norm_le_zero_iff.mp (by simpa using herr s hs)
      have hc : D s α = 0 := congrArg (fun w : SpacetimePt4 => w α) h0
      change F₁ (x_s s) μ α - F₂ (x_s s) μ α = 0 at hc
      linarith
    intro s hs; ext μ α; exact hrow_eq μ s hs α
  have hF_q : F₁ q = F₂ q := by
    have h1 := hF_along 1 ⟨zero_le_one, le_rfl⟩
    dsimp [x_s, v] at h1
    rwa [one_smul, add_sub_cancel] at h1
  refine ⟨hF_q, ?_⟩
  ext μ
  let g_Ψ : ℝ → ℝ := fun s => Ψ₁ (x_s s) μ - Ψ₂ (x_s s) μ
  have hg0 : g_Ψ 0 = 0 := by
    dsimp [g_Ψ, x_s]; rw [zero_smul, add_zero, hΨ0, sub_self]
  have hg_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g_Ψ 0 s := by
    intro s hs
    have hxsW := hx_W s hs
    have hc1 : ContDiffOn ℝ 1 (fun z => Ψ₁ z μ) W :=
      ((EuclideanSpace.proj μ : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp_contDiffOn hΨ₁_cd
    have hc2 : ContDiffOn ℝ 1 (fun z => Ψ₂ z μ) W :=
      ((EuclideanSpace.proj μ : SpacetimePt4 →L[ℝ] ℝ).contDiff.of_le le_top).comp_contDiffOn hΨ₂_cd
    have hd1 := (differentiableAt_of_contDiffOn hW_open le_rfl hc1 hxsW).hasFDerivAt.comp_hasDerivAt
      s (hxs_d s)
    have hd2 := (differentiableAt_of_contDiffOn hW_open le_rfl hc2 hxsW).hasFDerivAt.comp_hasDerivAt
      s (hxs_d s)
    refine (hd1.sub hd2).congr_deriv ?_
    have hv_sum : v = ∑ α : Fin 4, (v α) • basisE4 α := by
      ext κ; fin_cases κ <;> simp [basisE4, EuclideanSpace.single, Fin.sum_univ_four]
    have he1 : fderiv ℝ (fun z => Ψ₁ z μ) (x_s s) v =
        ∑ α : Fin 4, F₁ (x_s s) μ α * v α := by
      conv_lhs => rw [hv_sum]; rw [map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      change pderivE4 α (fun z => Ψ₁ z μ) (x_s s) * v α = _
      rw [hΨ₁_pd (x_s s) hxsW μ α]
    have he2 : fderiv ℝ (fun z => Ψ₂ z μ) (x_s s) v =
        ∑ α : Fin 4, F₂ (x_s s) μ α * v α := by
      conv_lhs => rw [hv_sum]; rw [map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      change pderivE4 α (fun z => Ψ₂ z μ) (x_s s) * v α = _
      rw [hΨ₂_pd (x_s s) hxsW μ α]
    rw [he1, he2, hF_along s hs, sub_self]
  obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope g_Ψ zero_lt_one
    (fun s hs => (hg_d s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hg_d s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
  rw [(hg_d c (Ioo_subset_Icc_self hc)).deriv, sub_zero, div_one, hg0, sub_zero] at hc_eq
  dsimp [g_Ψ, x_s, v] at hc_eq
  rw [one_smul, add_sub_cancel] at hc_eq
  linarith

end TruthMines.LukMoschidisProblem22
end
