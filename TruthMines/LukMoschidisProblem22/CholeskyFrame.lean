module

public import TruthMines.LukMoschidisProblem22.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Explicit `3 × 3` Cholesky orthonormal frame, spin connection, and curvature identities on `(ℝ³, g₀)`

Pure Lean 4 coordinate-frame backbone (`0 sorry`, `0 native_decide`) for borderline-`L²` spacetime
Nester–Witten rigidity:

1. **Uniform metric bounds from `PosDef` + `C⁰₀` asymptotic flatness**
   (`exists_uniform_eigenbounds_of_c0`): every continuous Riemannian metric `g₀` on `ℝ³` with
   `g₀ - I₃ → 0` at spatial infinity is uniformly pinched `c₀² |v|² ≤ vᵀ g₀(x) v ≤ C₀² |v|²` on
   all of `ℝ³`.
2. **Explicit lower-triangular Cholesky coframe `choleskyF`, orthonormal frame `choleskyE`, and
   Riemannian volume density `volForm3 = √(det g₀)`**: closed-form `3 × 3` decomposition
   `g₀ = F Fᵀ`, `E F = F E = I₃`, `E g₀ Eᵀ = I₃`, `Eᵀ E = g₀⁻¹`, `C³` smoothness, Jacobi's
   determinant derivative formula `∂_k(√(det g₀)) = √(det g₀) ∑_m Γ^m_{km}(g₀)`, and pointwise
   Lipschitz / derivative bounds transferring `g₀ - I₃ ∈ C⁰₀ ∩ L²` and `∂g₀ ∈ L² ∩ L³` to
   `F - I₃`, `E - I₃`, `g₀⁻¹ - I₃`, `volForm3 - 1`, `∂F`, `∂E`, and `Γ(g₀)`.
3. **Levi-Civita spin connection `spinConn3` (`ω_{jab}`) and curvature `2`-form `spinCurv3`
   (`Ω_{mjab}`)**: skew-symmetry `ω_{jab} = -ω_{jba}`, `L² ∩ L³` integrability, covariant frame
   transport `∂_j E_{bi} + ∑_m Γ^i_{jm} E_{bm} = ∑_a ω_{jab} E_{ai}`, and exact Riemann and scalar
   curvature identities `Ω_{mjab} = ∑_{r,i} F_{ra} R^r_{imj}(g₀) E_{bi}` and
   `∑_{m,j,a,b} E_{am} E_{bj} Ω_{mjab} = R(g₀)`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Matrix Set
open scoped ContDiff ENNReal Real Topology

namespace TruthMines.LukMoschidisProblem22

open TruthMines.VacuumTrappedSurfaces

/-! ### 1. Directional calculus helpers for `pderiv3` and uniform `C⁰₀` metric eigenvalue bounds -/

lemma pderiv3_const (k : Fin 3) (c : ℝ) (x : Vec3) :
    pderiv3 k (fun _ : Vec3 => c) x = 0 := by
  simp [pderiv3]

lemma pderiv3_add (k : Fin 3) {f g : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv3 k (fun y => f y + g y) x = pderiv3 k f x + pderiv3 k g x := by
  unfold pderiv3
  have hfg : fderiv ℝ (fun y => f y + g y) x = fderiv ℝ f x + fderiv ℝ g x :=
    (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  rw [hfg, _root_.add_apply]

lemma pderiv3_sub (k : Fin 3) {f g : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv3 k (fun y => f y - g y) x = pderiv3 k f x - pderiv3 k g x := by
  unfold pderiv3
  have hfg : fderiv ℝ (fun y => f y - g y) x = fderiv ℝ f x - fderiv ℝ g x :=
    (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  rw [hfg, _root_.sub_apply]

lemma pderiv3_neg (k : Fin 3) (f : Vec3 → ℝ) (x : Vec3) :
    pderiv3 k (fun y => -f y) x = -pderiv3 k f x := by
  unfold pderiv3
  change fderiv ℝ (-f) x (basisVec3 k) = _
  rw [fderiv_neg, _root_.neg_apply]

lemma pderiv3_const_mul (k : Fin 3) (c : ℝ) {f : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) :
    pderiv3 k (fun y => c * f y) x = c * pderiv3 k f x := by
  unfold pderiv3
  have hcf : fderiv ℝ (fun y => c * f y) x = c • fderiv ℝ f x :=
    (hf.hasFDerivAt.const_mul c).fderiv
  rw [hcf, _root_.smul_apply, smul_eq_mul]

lemma pderiv3_mul (k : Fin 3) {f g : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv3 k (fun y => f y * g y) x = pderiv3 k f x * g x + f x * pderiv3 k g x := by
  unfold pderiv3
  change fderiv ℝ (f * g) x (basisVec3 k) = _
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp
  ring

lemma pderiv3_sum {ι : Type*} (k : Fin 3) (s : Finset ι) {f : ι → Vec3 → ℝ} {x : Vec3}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    pderiv3 k (fun y => ∑ a ∈ s, f a y) x = ∑ a ∈ s, pderiv3 k (f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pderiv3_const]
  | @insert a s ha ih =>
      have hfa : DifferentiableAt ℝ (f a) x := hf a (Finset.mem_insert_self a s)
      have hfs : DifferentiableAt ℝ (fun y => ∑ b ∈ s, f b y) x :=
        DifferentiableAt.fun_sum fun b hb => hf b (Finset.mem_insert_of_mem hb)
      simp only [Finset.sum_insert ha]
      rw [pderiv3_add k hfa hfs, ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))]

lemma contDiff_pderiv3 {n : ℕ} (k : Fin 3) {f : Vec3 → ℝ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) :
    ContDiff ℝ n (pderiv3 k f) := by
  have hfd : ContDiff ℝ n (fderiv ℝ f) :=
    hf.fderiv_right (by exact_mod_cast le_refl (n + 1))
  exact (ContinuousLinearMap.apply ℝ ℝ (basisVec3 k)).contDiff.comp hfd

lemma pderiv3_comm (m j : Fin 3) {f : Vec3 → ℝ} (hf : ContDiff ℝ 2 f) (x : Vec3) :
    pderiv3 m (pderiv3 j f) x = pderiv3 j (pderiv3 m f) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero x
  have heval : ∀ a b : Fin 3,
      pderiv3 a (pderiv3 b f) x = fderiv ℝ (fderiv ℝ f) x (basisVec3 a) (basisVec3 b) := by
    intro a b
    unfold pderiv3
    have hcomp : HasFDerivAt (fun y => fderiv ℝ f y (basisVec3 b))
        ((ContinuousLinearMap.apply ℝ ℝ (basisVec3 b)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      ((ContinuousLinearMap.apply ℝ ℝ (basisVec3 b)).hasFDerivAt).comp x hfd.hasFDerivAt
    rw [hcomp.fderiv]
    rfl
  rw [heval m j, heval j m]
  exact ((hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq (basisVec3 m) (basisVec3 j)
/-- Every continuous Riemannian metric `g₀` on `ℝ³` with `g₀ - I₃ ∈ C⁰₀(ℝ³)` satisfies uniform
eigenvalue pinching `c₀² ∑ vᵢ² ≤ ∑ vᵢ g₀(x)_{ij} vⱼ ≤ C₀² ∑ vᵢ²` (`0 < c₀ ≤ 1 ≤ C₀`) and uniform
entry bound `|g₀(x)_{ij}| ≤ C₀²` across all `x ∈ ℝ³`. -/
theorem exists_uniform_eigenbounds_of_c0
    {g0 : Sym2Field3}
    (hg_cont : ∀ i j : Fin 3, Continuous (fun x => g0 x i j))
    (hpos : IsRiemannianMetric3 g0 Set.univ)
    (hh_c0 : ∀ i j : Fin 3,
      Tendsto (fun x : Vec3 => g0 x i j - euclidMetric3 x i j) (cocompact Vec3) (nhds 0)) :
    ∃ (c0 C0 : ℝ), 0 < c0 ∧ c0 ≤ 1 ∧ 1 ≤ C0 ∧
      (∀ (x : Vec3) (v : Fin 3 → ℝ),
        c0 ^ 2 * (∑ i : Fin 3, (v i) ^ 2) ≤ ∑ i : Fin 3, ∑ j : Fin 3, v i * g0 x i j * v j ∧
        (∑ i : Fin 3, ∑ j : Fin 3, v i * g0 x i j * v j) ≤ C0 ^ 2 * (∑ i : Fin 3, (v i) ^ 2)) ∧
      (∀ (x : Vec3) (i j : Fin 3), |g0 x i j| ≤ C0 ^ 2) := by
  have hev_all : ∀ᶠ x : Vec3 in cocompact Vec3,
      ∀ i j : Fin 3, |g0 x i j - euclidMetric3 x i j| < (1 / 18 : ℝ) := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    have hball : Metric.ball (0 : ℝ) (1 / 18) ∈ nhds (0 : ℝ) :=
      Metric.ball_mem_nhds 0 (by norm_num)
    filter_upwards [(hh_c0 i j).eventually hball] with x hx
    simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hx
  obtain ⟨K0, hK0_cpt, hK0_sub⟩ := mem_cocompact.mp hev_all
  let K : Set Vec3 := insert (0 : Vec3) K0
  have hK_cpt : IsCompact K := hK0_cpt.insert 0
  have hK_ne : K.Nonempty := ⟨0, Set.mem_insert 0 K0⟩
  let S2 : Set Vec3 := Metric.sphere (0 : Vec3) 1
  have hS2_cpt : IsCompact S2 := isCompact_sphere (0 : Vec3) 1
  have hb0_mem : basisVec3 0 ∈ S2 := by
    simp [S2, basisVec3]
  have hKS_cpt : IsCompact (K ×ˢ S2) := hK_cpt.prod hS2_cpt
  have hKS_ne : (K ×ˢ S2).Nonempty := hK_ne.prod ⟨basisVec3 0, hb0_mem⟩
  let Q : Vec3 × Vec3 → ℝ := fun p =>
    ∑ i : Fin 3, ∑ j : Fin 3, p.2 i * g0 p.1 i j * p.2 j
  have hQ_cont : Continuous Q :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous.comp continuous_snd).mul
        ((hg_cont i j).comp continuous_fst)).mul
        ((EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).continuous.comp continuous_snd)
  obtain ⟨p_min, hp_min_mem, hp_min⟩ := hKS_cpt.exists_isMinOn hKS_ne hQ_cont.continuousOn
  obtain ⟨p_max, hp_max_mem, hp_max⟩ := hKS_cpt.exists_isMaxOn hKS_ne hQ_cont.continuousOn
  have hQ_min_pos : 0 < Q p_min := by
    have hpd : (g0 p_min.1).PosDef := hpos p_min.1 (Set.mem_univ _)
    have hu_norm : ‖p_min.2‖ = 1 := by
      simpa [S2, Metric.mem_sphere, dist_zero_right] using hp_min_mem.2
    have hu_ne : (p_min.2 : Fin 3 → ℝ) ≠ 0 := by
      intro h0
      have : p_min.2 = 0 := by ext i; exact congrFun h0 i
      rw [this, norm_zero] at hu_norm
      norm_num at hu_norm
    have hdot := hpd.dotProduct_mulVec_pos hu_ne
    have heq : star (p_min.2 : Fin 3 → ℝ) ⬝ᵥ ((g0 p_min.1) *ᵥ (p_min.2 : Fin 3 → ℝ)) = Q p_min := by
      simp [Q, dotProduct, mulVec, Finset.mul_sum, mul_assoc]
    rwa [heq] at hdot
  let m_sq : ℝ := min (1 / 2) (Q p_min)
  let M_sq : ℝ := max (3 / 2) (Q p_max)
  have hm_pos : 0 < m_sq := lt_min (by norm_num) hQ_min_pos
  have hm_le_one : m_sq ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hM_ge_one : 1 ≤ M_sq := le_trans (by norm_num : (1 : ℝ) ≤ 3 / 2) (le_max_left _ _)
  let c0 : ℝ := Real.sqrt m_sq
  let C0 : ℝ := Real.sqrt M_sq
  have hc0_pos : 0 < c0 := Real.sqrt_pos.mpr hm_pos
  have hc0_sq : c0 ^ 2 = m_sq := Real.sq_sqrt (le_of_lt hm_pos)
  have hC0_sq : C0 ^ 2 = M_sq := Real.sq_sqrt (le_trans zero_le_one hM_ge_one)
  have hc0_le_one : c0 ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hm_le_one
  have hC0_ge_one : 1 ≤ C0 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM_ge_one
  have hpinch : ∀ (x : Vec3) (v : Fin 3 → ℝ),
      c0 ^ 2 * (∑ i : Fin 3, (v i) ^ 2) ≤ ∑ i : Fin 3, ∑ j : Fin 3, v i * g0 x i j * v j ∧
      (∑ i : Fin 3, ∑ j : Fin 3, v i * g0 x i j * v j) ≤ C0 ^ 2 * (∑ i : Fin 3, (v i) ^ 2) := by
    intro x v
    rw [hc0_sq, hC0_sq]
    by_cases hxK : x ∈ K
    · by_cases hv0 : ∑ i : Fin 3, (v i) ^ 2 = 0
      · have hv_eq : ∀ i : Fin 3, v i = 0 := fun i => by
          have hle : (v i) ^ 2 ≤ ∑ j : Fin 3, (v j) ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
          nlinarith [sq_nonneg (v i)]
        simp [hv_eq]
      · have hv_pos : 0 < ∑ i : Fin 3, (v i) ^ 2 :=
          lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg (v i)) (Ne.symm hv0)
        let r : ℝ := Real.sqrt (∑ i : Fin 3, (v i) ^ 2)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hv_pos
        have hr_sq : r ^ 2 = ∑ i : Fin 3, (v i) ^ 2 := Real.sq_sqrt (le_of_lt hv_pos)
        let u : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => v i / r)
        have hu_mem : u ∈ S2 := by
          simp only [S2, Metric.mem_sphere, dist_zero_right]
          rw [EuclideanSpace.norm_eq]
          have hsum_u : (∑ i : Fin 3, ‖u i‖ ^ 2) = 1 := by
            have h1 : (∑ i : Fin 3, ‖u i‖ ^ 2) = (∑ i : Fin 3, (v i) ^ 2) / r ^ 2 := by
              simp only [u, WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs, div_pow,
                ← Finset.sum_div]
            rw [h1, hr_sq, div_self (ne_of_gt hv_pos)]
          rw [hsum_u, Real.sqrt_one]
        have hQ_scale :
            (∑ i : Fin 3, ∑ j : Fin 3, v i * g0 x i j * v j) = Q (x, u) * r ^ 2 := by
          dsimp [Q, u]
          have hr_ne : r ≠ 0 := ne_of_gt hr_pos
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          change v i * g0 x i j * v j = (v i / r) * g0 x i j * (v j / r) * r ^ 2
          field_simp [hr_ne]
        have hmin_le : m_sq ≤ Q (x, u) :=
          le_trans (min_le_right _ _) (hp_min ⟨hxK, hu_mem⟩)
        have hmax_ge : Q (x, u) ≤ M_sq :=
          le_trans (hp_max ⟨hxK, hu_mem⟩) (le_max_right _ _)
        rw [hQ_scale, ← hr_sq]
        exact ⟨mul_le_mul_of_nonneg_right hmin_le (sq_nonneg r),
          mul_le_mul_of_nonneg_right hmax_ge (sq_nonneg r)⟩
    · have hxK0 : x ∈ K0ᶜ := fun hx0 => hxK (Set.mem_insert_of_mem 0 hx0)
      have hdiff : ∀ i j : Fin 3, |g0 x i j - euclidMetric3 x i j| < (1 / 18 : ℝ) :=
        hK0_sub hxK0
      have heucl :
          (∑ i : Fin 3, ∑ j : Fin 3, v i * euclidMetric3 x i j * v j) =
            ∑ i : Fin 3, (v i) ^ 2 := by
        simp [euclidMetric3, Matrix.one_apply, sq]
      have herr_abs :
          |(∑ i : Fin 3, ∑ j : Fin 3, v i * g0 x i j * v j) - ∑ i : Fin 3, (v i) ^ 2| ≤
            (1 / 2 : ℝ) * ∑ i : Fin 3, (v i) ^ 2 := by
        have hinner :
            (∑ i : Fin 3, ∑ j : Fin 3, v i * g0 x i j * v j) - ∑ i : Fin 3, (v i) ^ 2 =
              ∑ i : Fin 3, ∑ j : Fin 3, v i * (g0 x i j - euclidMetric3 x i j) * v j := by
          rw [← heucl, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hinner]
        calc |∑ i : Fin 3, ∑ j : Fin 3, v i * (g0 x i j - euclidMetric3 x i j) * v j|
            ≤ ∑ i : Fin 3, |∑ j : Fin 3, v i * (g0 x i j - euclidMetric3 x i j) * v j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |v i * (g0 x i j - euclidMetric3 x i j) * v j| :=
              Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, (1 / 36 : ℝ) * ((v i) ^ 2 + (v j) ^ 2) := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul, abs_mul]
              have hij := le_of_lt (hdiff i j)
              have hprod : |v i| * |v j| ≤ ((v i) ^ 2 + (v j) ^ 2) / 2 := by
                nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
              have h1 : |v i| * |g0 x i j - euclidMetric3 x i j| * |v j| ≤
                  (1 / 18 : ℝ) * (|v i| * |v j|) := by
                calc |v i| * |g0 x i j - euclidMetric3 x i j| * |v j|
                    = |g0 x i j - euclidMetric3 x i j| * (|v i| * |v j|) := by ring
                  _ ≤ (1 / 18 : ℝ) * (|v i| * |v j|) :=
                      mul_le_mul_of_nonneg_right hij (by positivity)
              linarith
          _ ≤ (1 / 2 : ℝ) * ∑ i : Fin 3, (v i) ^ 2 := by
              simp only [Fin.sum_univ_three]
              nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      have herr := abs_le.mp herr_abs
      have hm_le_half : m_sq ≤ 1 / 2 := min_le_left _ _
      have hM_ge_32 : (3 / 2 : ℝ) ≤ M_sq := le_max_left _ _
      have hS_nn : 0 ≤ ∑ i : Fin 3, (v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      constructor <;> nlinarith
  refine ⟨c0, C0, hc0_pos, hc0_le_one, hC0_ge_one, hpinch, ?_⟩
  intro x i j
  have hsymm : (g0 x).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (hpos x (Set.mem_univ _)).isHermitian
  by_cases hij : i = j
  · subst hij
    let v : Fin 3 → ℝ := Pi.single i 1
    have hv_sum : (∑ a : Fin 3, (v a) ^ 2) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp [v]
      · intro b _ hbi; simp [v, Pi.single_eq_of_ne hbi]
      · simp
    have hv_quad : (∑ a : Fin 3, ∑ b : Fin 3, v a * g0 x a b * v b) = g0 x i i := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · simp [v]
        · intro b _ hbi; simp [v, Pi.single_eq_of_ne hbi]
        · simp
      · intro a _ hai
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [v, Pi.single_eq_of_ne hai]
      · simp
    have hbd := hpinch x v
    rw [hv_sum, hv_quad, mul_one, mul_one] at hbd
    rw [abs_of_nonneg (le_trans (sq_nonneg c0) hbd.1)]
    exact hbd.2
  · let vp : Fin 3 → ℝ := fun a => if a = i then 1 else if a = j then 1 else 0
    let vm : Fin 3 → ℝ := fun a => if a = i then 1 else if a = j then -1 else 0
    have hvp_sum : (∑ a : Fin 3, (vp a) ^ 2) = 2 := by
      fin_cases i <;> fin_cases j <;> simp at hij <;> simp [vp, Fin.sum_univ_three] <;> norm_num
    have hvm_sum : (∑ a : Fin 3, (vm a) ^ 2) = 2 := by
      fin_cases i <;> fin_cases j <;> simp at hij <;> simp [vm, Fin.sum_univ_three] <;> norm_num
    have hji : ∀ p q : Fin 3, g0 x q p = g0 x p q := fun p q => by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm p) q
    have hvp_quad :
        (∑ a : Fin 3, ∑ b : Fin 3, vp a * g0 x a b * vp b) =
          g0 x i i + g0 x j j + 2 * g0 x i j := by
      fin_cases i <;> fin_cases j <;> simp at hij <;>
        simp [vp, Fin.sum_univ_three, hji 0 1, hji 0 2, hji 1 2] <;> ring
    have hvm_quad :
        (∑ a : Fin 3, ∑ b : Fin 3, vm a * g0 x a b * vm b) =
          g0 x i i + g0 x j j - 2 * g0 x i j := by
      fin_cases i <;> fin_cases j <;> simp at hij <;>
        simp [vm, Fin.sum_univ_three, hji 0 1, hji 0 2, hji 1 2] <;> ring
    have hbd_p := hpinch x vp
    have hbd_m := hpinch x vm
    rw [hvp_sum, hvp_quad] at hbd_p
    rw [hvm_sum, hvm_quad] at hbd_m
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg c0]
/-! ### 2. Explicit `3 × 3` lower-triangular Cholesky coframe `F` and orthonormal frame `E` -/

def choleskyD0 (g0 : Sym2Field3) (x : Vec3) : ℝ := g0 x 0 0
def choleskyL00 (g0 : Sym2Field3) (x : Vec3) : ℝ := Real.sqrt (choleskyD0 g0 x)
def choleskyL10 (g0 : Sym2Field3) (x : Vec3) : ℝ := g0 x 1 0 / choleskyL00 g0 x
def choleskyL20 (g0 : Sym2Field3) (x : Vec3) : ℝ := g0 x 2 0 / choleskyL00 g0 x
def choleskyD1 (g0 : Sym2Field3) (x : Vec3) : ℝ := g0 x 1 1 - (choleskyL10 g0 x) ^ 2
def choleskyL11 (g0 : Sym2Field3) (x : Vec3) : ℝ := Real.sqrt (choleskyD1 g0 x)
def choleskyL21 (g0 : Sym2Field3) (x : Vec3) : ℝ :=
  (g0 x 2 1 - choleskyL20 g0 x * choleskyL10 g0 x) / choleskyL11 g0 x
def choleskyD2 (g0 : Sym2Field3) (x : Vec3) : ℝ :=
  g0 x 2 2 - (choleskyL20 g0 x) ^ 2 - (choleskyL21 g0 x) ^ 2
def choleskyL22 (g0 : Sym2Field3) (x : Vec3) : ℝ := Real.sqrt (choleskyD2 g0 x)

/-- Lower-triangular Cholesky coframe `F(x)` (`g₀(x) = F(x) F(x)ᵀ`). -/
def choleskyF (g0 : Sym2Field3) (x : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i a : Fin 3 =>
    if i = 0 then (if a = 0 then choleskyL00 g0 x else 0)
    else if i = 1 then
      (if a = 0 then choleskyL10 g0 x else if a = 1 then choleskyL11 g0 x else 0)
    else
      (if a = 0 then choleskyL20 g0 x else if a = 1 then choleskyL21 g0 x else choleskyL22 g0 x)

/-- Lower-triangular Cholesky orthonormal frame `E(x) = F(x)⁻¹`
(`E(x) g₀(x) E(x)ᵀ = I₃` and `E(x)ᵀ E(x) = g₀(x)⁻¹`). -/
def choleskyE (g0 : Sym2Field3) (x : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a i : Fin 3 =>
    if a = 0 then (if i = 0 then 1 / choleskyL00 g0 x else 0)
    else if a = 1 then
      (if i = 0 then -choleskyL10 g0 x / (choleskyL00 g0 x * choleskyL11 g0 x)
       else if i = 1 then 1 / choleskyL11 g0 x else 0)
    else
      (if i = 0 then
        (choleskyL10 g0 x * choleskyL21 g0 x - choleskyL11 g0 x * choleskyL20 g0 x) /
          (choleskyL00 g0 x * choleskyL11 g0 x * choleskyL22 g0 x)
       else if i = 1 then -choleskyL21 g0 x / (choleskyL11 g0 x * choleskyL22 g0 x)
       else 1 / choleskyL22 g0 x)

/-- Riemannian volume density `√(det g₀(x)) = ℓ₀₀(x) ℓ₁₁(x) ℓ₂₂(x)`. -/
def volForm3 (g0 : Sym2Field3) (x : Vec3) : ℝ :=
  choleskyL00 g0 x * choleskyL11 g0 x * choleskyL22 g0 x

/-- Pointwise Cholesky diagonal floors and entry bounds from `c₀² |v|² ≤ vᵀ g₀(x) v ≤ C₀² |v|²`. -/
lemma cholesky_pointwise_bounds
    {g0 : Sym2Field3} {x : Vec3} {c0 C0 : ℝ}
    (hc0 : 0 < c0) (hC0 : 1 ≤ C0)
    (hsymm : (g0 x).IsSymm)
    (hlow : ∀ v : Fin 3 → ℝ,
      c0 ^ 2 * (∑ i : Fin 3, (v i) ^ 2) ≤ ∑ i : Fin 3, ∑ j : Fin 3, v i * g0 x i j * v j)
    (hhigh : ∀ i j : Fin 3, |g0 x i j| ≤ C0 ^ 2) :
    c0 ^ 2 ≤ choleskyD0 g0 x ∧
    c0 ≤ choleskyL00 g0 x ∧ choleskyL00 g0 x ≤ C0 ∧
    c0 ^ 2 ≤ choleskyD1 g0 x ∧
    c0 ≤ choleskyL11 g0 x ∧ choleskyL11 g0 x ≤ C0 ∧
    c0 ^ 2 ≤ choleskyD2 g0 x ∧
    c0 ≤ choleskyL22 g0 x ∧ choleskyL22 g0 x ≤ C0 ∧
    |choleskyL10 g0 x| ≤ C0 ^ 2 / c0 ∧
    |choleskyL20 g0 x| ≤ C0 ^ 2 / c0 ∧
    |choleskyL21 g0 x| ≤ (C0 ^ 2 + C0 ^ 4 / c0 ^ 2) / c0 := by
  have hg01 : g0 x 0 1 = g0 x 1 0 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm 1) 0
  have hg02 : g0 x 0 2 = g0 x 2 0 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm 2) 0
  have hg12 : g0 x 1 2 = g0 x 2 1 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm 2) 1
  -- 1. `D0` and `L00`
  have hD0_ge : c0 ^ 2 ≤ choleskyD0 g0 x := by
    have h := hlow ![1, 0, 0]
    simpa [choleskyD0, Fin.sum_univ_three] using h
  have hD0_pos : 0 < choleskyD0 g0 x := lt_of_lt_of_le (sq_pos_of_pos hc0) hD0_ge
  have hL00_ge : c0 ≤ choleskyL00 g0 x := by
    rw [← Real.sqrt_sq (le_of_lt hc0)]
    exact Real.sqrt_le_sqrt hD0_ge
  have hL00_pos : 0 < choleskyL00 g0 x := lt_of_lt_of_le hc0 hL00_ge
  have hL00_ne : choleskyL00 g0 x ≠ 0 := ne_of_gt hL00_pos
  have hL00_sq : (choleskyL00 g0 x) ^ 2 = g0 x 0 0 :=
    Real.sq_sqrt (le_of_lt hD0_pos)
  have hC0_nn : 0 ≤ C0 := le_trans zero_le_one hC0
  have hL00_le : choleskyL00 g0 x ≤ C0 := by
    rw [← Real.sqrt_sq hC0_nn]
    exact Real.sqrt_le_sqrt (le_trans (le_abs_self _) (hhigh 0 0))
  have hL10_abs : |choleskyL10 g0 x| ≤ C0 ^ 2 / c0 := by
    unfold choleskyL10
    rw [abs_div, abs_of_pos hL00_pos]
    exact div_le_div₀ (sq_nonneg C0) (hhigh 1 0) hc0 hL00_ge
  have hL20_abs : |choleskyL20 g0 x| ≤ C0 ^ 2 / c0 := by
    unfold choleskyL20
    rw [abs_div, abs_of_pos hL00_pos]
    exact div_le_div₀ (sq_nonneg C0) (hhigh 2 0) hc0 hL00_ge
  -- 2. `D1` and `L11`
  have hD1_ge : c0 ^ 2 ≤ choleskyD1 g0 x := by
    let v1 : Fin 3 → ℝ := fun i => if i = 0 then -choleskyL10 g0 x / choleskyL00 g0 x else if i = 1 then 1 else 0
    have hlow1 := hlow v1
    have hsum1 : 1 ≤ ∑ i : Fin 3, (v1 i) ^ 2 := by
      simp only [v1, Fin.sum_univ_three]
      norm_num
      exact sq_nonneg _
    have hquad1 : (∑ i : Fin 3, ∑ j : Fin 3, v1 i * g0 x i j * v1 j) = choleskyD1 g0 x := by
      simp only [v1, choleskyD1, choleskyL10, Fin.sum_univ_three, hg01]
      norm_num
      field_simp [hL00_ne]
      rw [hL00_sq]
      ring
    rw [hquad1] at hlow1
    nlinarith [sq_nonneg c0]
  have hD1_pos : 0 < choleskyD1 g0 x := lt_of_lt_of_le (sq_pos_of_pos hc0) hD1_ge
  have hL11_ge : c0 ≤ choleskyL11 g0 x := by
    rw [← Real.sqrt_sq (le_of_lt hc0)]
    exact Real.sqrt_le_sqrt hD1_ge
  have hL11_pos : 0 < choleskyL11 g0 x := lt_of_lt_of_le hc0 hL11_ge
  have hL11_ne : choleskyL11 g0 x ≠ 0 := ne_of_gt hL11_pos
  have hL11_sq : (choleskyL11 g0 x) ^ 2 = choleskyD1 g0 x :=
    Real.sq_sqrt (le_of_lt hD1_pos)
  have hL11_le : choleskyL11 g0 x ≤ C0 := by
    rw [← Real.sqrt_sq hC0_nn]
    apply Real.sqrt_le_sqrt
    have h11 : g0 x 1 1 ≤ C0 ^ 2 := le_trans (le_abs_self _) (hhigh 1 1)
    unfold choleskyD1
    nlinarith [sq_nonneg (choleskyL10 g0 x)]
  have hL21_abs : |choleskyL21 g0 x| ≤ (C0 ^ 2 + C0 ^ 4 / c0 ^ 2) / c0 := by
    unfold choleskyL21
    rw [abs_div, abs_of_pos hL11_pos]
    apply div_le_div₀ (by positivity) _ hc0 hL11_ge
    calc |g0 x 2 1 - choleskyL20 g0 x * choleskyL10 g0 x|
        ≤ |g0 x 2 1| + |choleskyL20 g0 x * choleskyL10 g0 x| := abs_sub _ _
      _ = |g0 x 2 1| + |choleskyL20 g0 x| * |choleskyL10 g0 x| := by rw [abs_mul]
      _ ≤ C0 ^ 2 + (C0 ^ 2 / c0) * (C0 ^ 2 / c0) := by
          gcongr
          · exact hhigh 2 1
      _ = C0 ^ 2 + C0 ^ 4 / c0 ^ 2 := by ring
  -- 3. Quadratic decomposition & `D2`, `L22`
  have hquad_all : ∀ v : Fin 3 → ℝ,
      (∑ i : Fin 3, ∑ j : Fin 3, v i * g0 x i j * v j) =
        (choleskyL00 g0 x * v 0 + choleskyL10 g0 x * v 1 + choleskyL20 g0 x * v 2) ^ 2 +
        (choleskyL11 g0 x * v 1 + choleskyL21 g0 x * v 2) ^ 2 +
        choleskyD2 g0 x * (v 2) ^ 2 := by
    intro v
    have h0 : choleskyL00 g0 x * choleskyL10 g0 x = g0 x 1 0 :=
      mul_div_cancel₀ _ hL00_ne
    have h1 : choleskyL00 g0 x * choleskyL20 g0 x = g0 x 2 0 :=
      mul_div_cancel₀ _ hL00_ne
    have h2 : choleskyL11 g0 x * choleskyL21 g0 x =
        g0 x 2 1 - choleskyL20 g0 x * choleskyL10 g0 x :=
      mul_div_cancel₀ _ hL11_ne
    simp only [Fin.sum_univ_three, hg01, hg02, hg12, choleskyD2]
    calc v 0 * g0 x 0 0 * v 0 + v 0 * g0 x 1 0 * v 1 + v 0 * g0 x 2 0 * v 2 +
          (v 1 * g0 x 1 0 * v 0 + v 1 * g0 x 1 1 * v 1 + v 1 * g0 x 2 1 * v 2) +
          (v 2 * g0 x 2 0 * v 0 + v 2 * g0 x 2 1 * v 1 + v 2 * g0 x 2 2 * v 2)
        = (choleskyL00 g0 x) ^ 2 * (v 0) ^ 2 +
            2 * (choleskyL00 g0 x * choleskyL10 g0 x) * (v 0 * v 1) +
            2 * (choleskyL00 g0 x * choleskyL20 g0 x) * (v 0 * v 2) +
            ((choleskyD1 g0 x + (choleskyL10 g0 x) ^ 2) * (v 1) ^ 2) +
            2 * ((choleskyL11 g0 x * choleskyL21 g0 x) + choleskyL20 g0 x * choleskyL10 g0 x) *
              (v 1 * v 2) +
            g0 x 2 2 * (v 2) ^ 2 := by
          rw [hL00_sq, h0, h1, h2]
          unfold choleskyD1
          ring
      _ = (choleskyL00 g0 x * v 0 + choleskyL10 g0 x * v 1 + choleskyL20 g0 x * v 2) ^ 2 +
            (choleskyL11 g0 x * v 1 + choleskyL21 g0 x * v 2) ^ 2 +
            (g0 x 2 2 - choleskyL20 g0 x ^ 2 - choleskyL21 g0 x ^ 2) * v 2 ^ 2 := by
          rw [← hL11_sq]
          ring
  have hD2_ge : c0 ^ 2 ≤ choleskyD2 g0 x := by
    let w1 : ℝ := -choleskyL21 g0 x / choleskyL11 g0 x
    let w0 : ℝ := -(choleskyL10 g0 x * w1 + choleskyL20 g0 x) / choleskyL00 g0 x
    let v2 : Fin 3 → ℝ := fun i => if i = 0 then w0 else if i = 1 then w1 else 1
    have hlow2 := hlow v2
    have hsum2 : 1 ≤ ∑ i : Fin 3, (v2 i) ^ 2 := by
      simp only [v2, Fin.sum_univ_three]
      norm_num
      nlinarith [sq_nonneg w0, sq_nonneg w1]
    rw [hquad_all v2] at hlow2
    have hz1 : choleskyL11 g0 x * v2 1 + choleskyL21 g0 x * v2 2 = 0 := by
      simp only [v2, w1]
      norm_num
      field_simp [hL11_ne]
      ring
    have hz0 : choleskyL00 g0 x * v2 0 + choleskyL10 g0 x * v2 1 + choleskyL20 g0 x * v2 2 = 0 := by
      simp only [v2, w0]
      norm_num
      field_simp [hL00_ne]
      ring
    rw [hz0, hz1] at hlow2
    have hv2_2 : v2 2 = 1 := rfl
    rw [hv2_2] at hlow2
    nlinarith [sq_nonneg c0, hsum2, hlow2]
  have hD2_pos : 0 < choleskyD2 g0 x := lt_of_lt_of_le (sq_pos_of_pos hc0) hD2_ge
  have hL22_ge : c0 ≤ choleskyL22 g0 x := by
    rw [← Real.sqrt_sq (le_of_lt hc0)]
    exact Real.sqrt_le_sqrt hD2_ge
  have hL22_le : choleskyL22 g0 x ≤ C0 := by
    rw [← Real.sqrt_sq hC0_nn]
    apply Real.sqrt_le_sqrt
    have h22 : g0 x 2 2 ≤ C0 ^ 2 := le_trans (le_abs_self _) (hhigh 2 2)
    unfold choleskyD2
    nlinarith [sq_nonneg (choleskyL20 g0 x), sq_nonneg (choleskyL21 g0 x)]
  exact ⟨hD0_ge, hL00_ge, hL00_le, hD1_ge, hL11_ge, hL11_le, hD2_ge, hL22_ge, hL22_le,
    hL10_abs, hL20_abs, hL21_abs⟩

/-- Pointwise Cholesky factorization `F(x) F(x)ᵀ = g₀(x)`, inverse identities
`E(x) F(x) = F(x) E(x) = I₃`, frame orthonormality `E(x) g₀(x) E(x)ᵀ = I₃`, inverse metric
factorization `E(x)ᵀ E(x) = g₀(x)⁻¹`, and determinant formula `(volForm3 g₀ x)² = det(g₀ x)`. -/
theorem cholesky_algebraic_identities
    {g0 : Sym2Field3} {x : Vec3} (hpd : (g0 x).PosDef) :
    0 < choleskyL00 g0 x ∧
    0 < choleskyL11 g0 x ∧
    0 < choleskyL22 g0 x ∧
    0 < volForm3 g0 x ∧
    choleskyF g0 x * (choleskyF g0 x)ᵀ = g0 x ∧
    choleskyE g0 x * choleskyF g0 x = 1 ∧
    choleskyF g0 x * choleskyE g0 x = 1 ∧
    choleskyE g0 x * g0 x * (choleskyE g0 x)ᵀ = 1 ∧
    (choleskyE g0 x)ᵀ * choleskyE g0 x = (g0 x)⁻¹ ∧
    (volForm3 g0 x) ^ 2 = (g0 x).det := by
  have hsymm : (g0 x).IsSymm := Matrix.isHermitian_iff_isSymm.mp hpd.isHermitian
  have hg01 : g0 x 0 1 = g0 x 1 0 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm 1) 0
  have hg02 : g0 x 0 2 = g0 x 2 0 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm 2) 0
  have hg12 : g0 x 1 2 = g0 x 2 1 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm 2) 1
  have hpos_v : ∀ v : Fin 3 → ℝ, v ≠ 0 →
      0 < ∑ i : Fin 3, ∑ j : Fin 3, v i * g0 x i j * v j := by
    intro v hv
    have h := hpd.dotProduct_mulVec_pos hv
    simpa [dotProduct, mulVec, Finset.mul_sum, mul_assoc] using h
  have hD0_pos : 0 < choleskyD0 g0 x := by
    have h := hpos_v ![1, 0, 0] (by intro hc; have := congrFun hc 0; norm_num at this)
    simpa [choleskyD0, Fin.sum_univ_three] using h
  have hL00_pos : 0 < choleskyL00 g0 x := Real.sqrt_pos.mpr hD0_pos
  have hL00_ne : choleskyL00 g0 x ≠ 0 := ne_of_gt hL00_pos
  have hL00_sq : (choleskyL00 g0 x) ^ 2 = g0 x 0 0 := Real.sq_sqrt (le_of_lt hD0_pos)
  have hD1_pos : 0 < choleskyD1 g0 x := by
    let v1 : Fin 3 → ℝ := fun i => if i = 0 then -choleskyL10 g0 x / choleskyL00 g0 x else if i = 1 then 1 else 0
    have hv1_ne : v1 ≠ 0 := by intro hc; have := congrFun hc 1; norm_num [v1] at this
    have h := hpos_v v1 hv1_ne
    have hq : (∑ i : Fin 3, ∑ j : Fin 3, v1 i * g0 x i j * v1 j) = choleskyD1 g0 x := by
      simp only [v1, choleskyD1, choleskyL10, Fin.sum_univ_three, hg01]
      norm_num
      field_simp [hL00_ne]
      rw [hL00_sq]
      ring
    rwa [hq] at h
  have hL11_pos : 0 < choleskyL11 g0 x := Real.sqrt_pos.mpr hD1_pos
  have hL11_ne : choleskyL11 g0 x ≠ 0 := ne_of_gt hL11_pos
  have hL11_sq : (choleskyL11 g0 x) ^ 2 = choleskyD1 g0 x := Real.sq_sqrt (le_of_lt hD1_pos)
  have h0 : choleskyL00 g0 x * choleskyL10 g0 x = g0 x 1 0 := mul_div_cancel₀ _ hL00_ne
  have h1 : choleskyL00 g0 x * choleskyL20 g0 x = g0 x 2 0 := mul_div_cancel₀ _ hL00_ne
  have h2 : choleskyL11 g0 x * choleskyL21 g0 x =
      g0 x 2 1 - choleskyL20 g0 x * choleskyL10 g0 x := mul_div_cancel₀ _ hL11_ne
  have hD2_pos : 0 < choleskyD2 g0 x := by
    let w1 : ℝ := -choleskyL21 g0 x / choleskyL11 g0 x
    let w0 : ℝ := -(choleskyL10 g0 x * w1 + choleskyL20 g0 x) / choleskyL00 g0 x
    let v2 : Fin 3 → ℝ := fun i => if i = 0 then w0 else if i = 1 then w1 else 1
    have hv2_ne : v2 ≠ 0 := by intro hc; have := congrFun hc 2; norm_num [v2] at this
    have h := hpos_v v2 hv2_ne
    have hq : (∑ i : Fin 3, ∑ j : Fin 3, v2 i * g0 x i j * v2 j) = choleskyD2 g0 x := by
      have hz1 : choleskyL11 g0 x * v2 1 + choleskyL21 g0 x * v2 2 = 0 := by
        simp only [v2, w1]; norm_num
        field_simp [hL11_ne]; ring
      have hz0 : choleskyL00 g0 x * v2 0 + choleskyL10 g0 x * v2 1 + choleskyL20 g0 x * v2 2 = 0 := by
        simp only [v2, w0]; norm_num
        field_simp [hL00_ne]; ring
      calc (∑ i : Fin 3, ∑ j : Fin 3, v2 i * g0 x i j * v2 j)
          = (choleskyL00 g0 x * v2 0 + choleskyL10 g0 x * v2 1 + choleskyL20 g0 x * v2 2) ^ 2 +
            (choleskyL11 g0 x * v2 1 + choleskyL21 g0 x * v2 2) ^ 2 +
            choleskyD2 g0 x * (v2 2) ^ 2 := by
              simp only [Fin.sum_univ_three, hg01, hg02, hg12, choleskyD2]
              calc v2 0 * g0 x 0 0 * v2 0 + v2 0 * g0 x 1 0 * v2 1 + v2 0 * g0 x 2 0 * v2 2 +
                    (v2 1 * g0 x 1 0 * v2 0 + v2 1 * g0 x 1 1 * v2 1 + v2 1 * g0 x 2 1 * v2 2) +
                    (v2 2 * g0 x 2 0 * v2 0 + v2 2 * g0 x 2 1 * v2 1 + v2 2 * g0 x 2 2 * v2 2)
                  = (choleskyL00 g0 x) ^ 2 * (v2 0) ^ 2 +
                      2 * (choleskyL00 g0 x * choleskyL10 g0 x) * (v2 0 * v2 1) +
                      2 * (choleskyL00 g0 x * choleskyL20 g0 x) * (v2 0 * v2 2) +
                      ((choleskyD1 g0 x + (choleskyL10 g0 x) ^ 2) * (v2 1) ^ 2) +
                      2 * ((choleskyL11 g0 x * choleskyL21 g0 x) +
                        choleskyL20 g0 x * choleskyL10 g0 x) * (v2 1 * v2 2) +
                      g0 x 2 2 * (v2 2) ^ 2 := by
                    rw [hL00_sq, h0, h1, h2]; unfold choleskyD1; ring
                _ = _ := by rw [← hL11_sq]; ring
        _ = choleskyD2 g0 x := by
              rw [hz0, hz1]; simp [v2]
    rwa [hq] at h
  have hL22_pos : 0 < choleskyL22 g0 x := Real.sqrt_pos.mpr hD2_pos
  have hL22_ne : choleskyL22 g0 x ≠ 0 := ne_of_gt hL22_pos
  have hL22_sq : (choleskyL22 g0 x) ^ 2 = choleskyD2 g0 x := Real.sq_sqrt (le_of_lt hD2_pos)
  have hvol_pos : 0 < volForm3 g0 x :=
    mul_pos (mul_pos hL00_pos hL11_pos) hL22_pos
  have hFFT : choleskyF g0 x * (choleskyF g0 x)ᵀ = g0 x := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp only [choleskyF, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Fin.reduceEq, ↓reduceIte]
    · linarith [hL00_sq]
    · linarith [h0, hg01]
    · linarith [h1, hg02]
    · linarith [h0]
    · calc choleskyL10 g0 x * choleskyL10 g0 x + choleskyL11 g0 x * choleskyL11 g0 x + 0 * 0
          = (choleskyL10 g0 x) ^ 2 + (choleskyL11 g0 x) ^ 2 := by ring
        _ = g0 x 1 1 := by rw [hL11_sq]; unfold choleskyD1; ring
    · calc choleskyL10 g0 x * choleskyL20 g0 x + choleskyL11 g0 x * choleskyL21 g0 x + 0 * _
          = choleskyL20 g0 x * choleskyL10 g0 x + (choleskyL11 g0 x * choleskyL21 g0 x) := by ring
        _ = g0 x 1 2 := by rw [h2, hg12]; ring
    · linarith [h1]
    · calc choleskyL20 g0 x * choleskyL10 g0 x + choleskyL21 g0 x * choleskyL11 g0 x + _ * 0
          = choleskyL20 g0 x * choleskyL10 g0 x + (choleskyL11 g0 x * choleskyL21 g0 x) := by ring
        _ = g0 x 2 1 := by rw [h2]; ring
    · calc choleskyL20 g0 x * choleskyL20 g0 x + choleskyL21 g0 x * choleskyL21 g0 x +
            choleskyL22 g0 x * choleskyL22 g0 x
          = (choleskyL20 g0 x) ^ 2 + (choleskyL21 g0 x) ^ 2 + (choleskyL22 g0 x) ^ 2 := by ring
        _ = g0 x 2 2 := by rw [hL22_sq]; unfold choleskyD2; ring
  have hEF : choleskyE g0 x * choleskyF g0 x = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
    fin_cases a <;> fin_cases b <;>
      simp only [choleskyE, choleskyF, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
      field_simp [hL00_ne, hL11_ne, hL22_ne] <;> ring
  have hFE : choleskyF g0 x * choleskyE g0 x = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp only [choleskyE, choleskyF, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
      field_simp [hL00_ne, hL11_ne, hL22_ne] <;> ring
  have hEgET : choleskyE g0 x * g0 x * (choleskyE g0 x)ᵀ = 1 := by
    calc choleskyE g0 x * g0 x * (choleskyE g0 x)ᵀ
        = choleskyE g0 x * (choleskyF g0 x * (choleskyF g0 x)ᵀ) * (choleskyE g0 x)ᵀ := by
          rw [hFFT]
      _ = (choleskyE g0 x * choleskyF g0 x) * (choleskyE g0 x * choleskyF g0 x)ᵀ := by
          rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = 1 := by rw [hEF, Matrix.transpose_one, mul_one]
  have hETE : (choleskyE g0 x)ᵀ * choleskyE g0 x = (g0 x)⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    calc g0 x * ((choleskyE g0 x)ᵀ * choleskyE g0 x)
        = choleskyF g0 x * (choleskyF g0 x)ᵀ * ((choleskyE g0 x)ᵀ * choleskyE g0 x) := by
          rw [hFFT]
      _ = choleskyF g0 x * ((choleskyE g0 x * choleskyF g0 x)ᵀ * choleskyE g0 x) := by
          rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = 1 := by rw [hEF, Matrix.transpose_one, one_mul, hFE]
  have hdetF : (choleskyF g0 x).det = volForm3 g0 x := by
    rw [Matrix.det_fin_three]
    simp only [choleskyF, volForm3, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ring
  have hvol_sq : (volForm3 g0 x) ^ 2 = (g0 x).det := by
    rw [← hFFT, Matrix.det_mul, Matrix.det_transpose, hdetF, sq]
  exact ⟨hL00_pos, hL11_pos, hL22_pos, hvol_pos, hFFT, hEF, hFE, hEgET, hETE, hvol_sq⟩

/-! ### 3. `C³` smoothness, `C⁰₀ ∩ L²` perturbation bounds, `L² ∩ L³` derivative bounds, and Jacobi's formula -/

/-- `C³` smoothness of `choleskyF`, `choleskyE`, `volForm3`, and `g₀⁻¹`, and `C²` smoothness of
`christoffel3`, for any `C³` Riemannian metric `g₀` on `ℝ³`. -/
theorem contDiff_cholesky_all
    {g0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hpos : IsRiemannianMetric3 g0 Set.univ) :
    (∀ i a : Fin 3, ContDiff ℝ 3 (fun x => choleskyF g0 x i a)) ∧
    (∀ a i : Fin 3, ContDiff ℝ 3 (fun x => choleskyE g0 x a i)) ∧
    ContDiff ℝ 3 (volForm3 g0) ∧
    (∀ i j : Fin 3, ContDiff ℝ 3 (fun x => (g0 x)⁻¹ i j)) ∧
    (∀ c a b : Fin 3, ContDiff ℝ 2 (fun x => christoffel3 g0 x c a b)) := by
  have halg : ∀ x : Vec3,
      0 < choleskyL00 g0 x ∧ 0 < choleskyL11 g0 x ∧ 0 < choleskyL22 g0 x ∧
      (choleskyE g0 x)ᵀ * choleskyE g0 x = (g0 x)⁻¹ := fun x => by
    have h := cholesky_algebraic_identities (hpos x (Set.mem_univ x))
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2.2.2.1⟩
  have hD0_ne : ∀ x : Vec3, choleskyD0 g0 x ≠ 0 := fun x h0 => by
    have hpos0 := (halg x).1
    unfold choleskyL00 at hpos0
    rw [h0, Real.sqrt_zero] at hpos0
    exact lt_irrefl 0 hpos0
  have hc_L00 : ContDiff ℝ 3 (choleskyL00 g0) :=
    (hg_smooth 0 0).sqrt hD0_ne
  have hL00_ne : ∀ x : Vec3, choleskyL00 g0 x ≠ 0 := fun x => ne_of_gt (halg x).1
  have hc_L10 : ContDiff ℝ 3 (choleskyL10 g0) := (hg_smooth 1 0).div hc_L00 hL00_ne
  have hc_L20 : ContDiff ℝ 3 (choleskyL20 g0) := (hg_smooth 2 0).div hc_L00 hL00_ne
  have hc_D1 : ContDiff ℝ 3 (choleskyD1 g0) := (hg_smooth 1 1).sub (hc_L10.pow 2)
  have hD1_ne : ∀ x : Vec3, choleskyD1 g0 x ≠ 0 := fun x h0 => by
    have hpos1 := (halg x).2.1
    unfold choleskyL11 at hpos1
    rw [h0, Real.sqrt_zero] at hpos1
    exact lt_irrefl 0 hpos1
  have hc_L11 : ContDiff ℝ 3 (choleskyL11 g0) := hc_D1.sqrt hD1_ne
  have hL11_ne : ∀ x : Vec3, choleskyL11 g0 x ≠ 0 := fun x => ne_of_gt (halg x).2.1
  have hc_L21 : ContDiff ℝ 3 (choleskyL21 g0) :=
    ((hg_smooth 2 1).sub (hc_L20.mul hc_L10)).div hc_L11 hL11_ne
  have hc_D2 : ContDiff ℝ 3 (choleskyD2 g0) :=
    ((hg_smooth 2 2).sub (hc_L20.pow 2)).sub (hc_L21.pow 2)
  have hD2_ne : ∀ x : Vec3, choleskyD2 g0 x ≠ 0 := fun x h0 => by
    have hpos2 := (halg x).2.2.1
    unfold choleskyL22 at hpos2
    rw [h0, Real.sqrt_zero] at hpos2
    exact lt_irrefl 0 hpos2
  have hc_L22 : ContDiff ℝ 3 (choleskyL22 g0) := hc_D2.sqrt hD2_ne
  have hL22_ne : ∀ x : Vec3, choleskyL22 g0 x ≠ 0 := fun x => ne_of_gt (halg x).2.2.1
  have hc_F : ∀ i a : Fin 3, ContDiff ℝ 3 (fun x => choleskyF g0 x i a) := by
    intro i a
    fin_cases i <;> fin_cases a <;>
      simp only [choleskyF, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Fin.reduceEq, ↓reduceIte]
    · exact hc_L00
    · exact contDiff_const
    · exact contDiff_const
    · exact hc_L10
    · exact hc_L11
    · exact contDiff_const
    · exact hc_L20
    · exact hc_L21
    · exact hc_L22
  have hc_vol : ContDiff ℝ 3 (volForm3 g0) := (hc_L00.mul hc_L11).mul hc_L22
  have hvol_ne : ∀ x : Vec3, volForm3 g0 x ≠ 0 := fun x =>
    mul_ne_zero (mul_ne_zero (hL00_ne x) (hL11_ne x)) (hL22_ne x)
  have hc_E : ∀ a i : Fin 3, ContDiff ℝ 3 (fun x => choleskyE g0 x a i) := by
    intro a i
    fin_cases a <;> fin_cases i <;>
      simp only [choleskyE, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Fin.reduceEq, ↓reduceIte]
    · exact contDiff_const.div hc_L00 hL00_ne
    · exact contDiff_const
    · exact contDiff_const
    · exact hc_L10.neg.div (hc_L00.mul hc_L11) (fun x => mul_ne_zero (hL00_ne x) (hL11_ne x))
    · exact contDiff_const.div hc_L11 hL11_ne
    · exact contDiff_const
    · exact ((hc_L10.mul hc_L21).sub (hc_L11.mul hc_L20)).div hc_vol hvol_ne
    · exact hc_L21.neg.div (hc_L11.mul hc_L22) (fun x => mul_ne_zero (hL11_ne x) (hL22_ne x))
    · exact contDiff_const.div hc_L22 hL22_ne
  have hc_inv : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => (g0 x)⁻¹ i j) := by
    intro i j
    have heq : (fun x => (g0 x)⁻¹ i j) =
        fun x => ∑ a : Fin 3, choleskyE g0 x a i * choleskyE g0 x a j := by
      ext x
      rw [← (halg x).2.2.2, Matrix.mul_apply]
      simp [Matrix.transpose_apply]
    rw [heq]
    exact ContDiff.sum fun a _ => (hc_E a i).mul (hc_E a j)
  have hc_dg : ∀ k p q : Fin 3, ContDiff ℝ 2 (pderiv3 k (fun y => g0 y p q)) :=
    fun k p q => contDiff_pderiv3 k (hg_smooth p q)
  have hc_chris : ∀ c a b : Fin 3, ContDiff ℝ 2 (fun x => christoffel3 g0 x c a b) := by
    intro c a b
    unfold christoffel3
    refine contDiff_const.mul (ContDiff.sum fun d _ => ?_)
    exact ((hc_inv c d).of_le (by norm_num)).mul
      (((hc_dg a b d).add (hc_dg b a d)).sub (hc_dg d a b))
  exact ⟨hc_F, hc_E, hc_vol, hc_inv, hc_chris⟩

/-- Uniform supremum bounds and pointwise perturbation bounds on `choleskyF`, `choleskyE`, `g₀⁻¹`,
and `volForm3` for any continuous Riemannian metric `g₀` with `g₀ - I₃ ∈ C⁰₀(ℝ³)`. -/
theorem cholesky_uniform_and_perturbation_bounds
    {g0 : Sym2Field3}
    (hg_cont : ∀ i j : Fin 3, Continuous (fun x => g0 x i j))
    (hpos : IsRiemannianMetric3 g0 Set.univ)
    (hh_c0 : ∀ i j : Fin 3,
      Tendsto (fun x : Vec3 => g0 x i j - euclidMetric3 x i j) (cocompact Vec3) (nhds 0)) :
    ∃ (c_vol B C_lip : ℝ), 0 < c_vol ∧ 1 ≤ B ∧ 0 < C_lip ∧
      (∀ x : Vec3, c_vol ≤ volForm3 g0 x ∧ volForm3 g0 x ≤ B) ∧
      (∀ (x : Vec3) (i a : Fin 3),
        |choleskyF g0 x i a| ≤ B ∧ |choleskyE g0 x a i| ≤ B ∧ |(g0 x)⁻¹ i a| ≤ B) ∧
      (∀ x : Vec3,
        |volForm3 g0 x - 1| ≤
          C_lip * ∑ p : Fin 3, ∑ q : Fin 3, |g0 x p q - euclidMetric3 x p q|) ∧
      (∀ (x : Vec3) (i a : Fin 3),
        |choleskyF g0 x i a - euclidMetric3 x i a| ≤
          C_lip * ∑ p : Fin 3, ∑ q : Fin 3, |g0 x p q - euclidMetric3 x p q| ∧
        |choleskyE g0 x a i - euclidMetric3 x a i| ≤
          C_lip * ∑ p : Fin 3, ∑ q : Fin 3, |g0 x p q - euclidMetric3 x p q| ∧
        |(g0 x)⁻¹ i a - euclidMetric3 x i a| ≤
          C_lip * ∑ p : Fin 3, ∑ q : Fin 3, |g0 x p q - euclidMetric3 x p q|) := by
  obtain ⟨c0, C0, hc0_pos, hc0_le_one, hC0_ge_one, hpinch, hhigh⟩ :=
    exists_uniform_eigenbounds_of_c0 hg_cont hpos hh_c0
  have hC0_pos : 0 < C0 := lt_of_lt_of_le zero_lt_one hC0_ge_one
  let BF : ℝ := C0 + C0 ^ 2 / c0 + (C0 ^ 2 + C0 ^ 4 / c0 ^ 2) / c0
  have hBF_ge_C0 : C0 ≤ BF := by
    have : (0 : ℝ) ≤ C0 ^ 2 / c0 + (C0 ^ 2 + C0 ^ 4 / c0 ^ 2) / c0 := by positivity
    dsimp [BF]; linarith
  have hBF_ge_one : 1 ≤ BF := le_trans hC0_ge_one hBF_ge_C0
  let BE : ℝ := 1 / c0 + BF / c0 ^ 2 + 2 * BF ^ 2 / c0 ^ 3
  have hBE_ge_one : 1 ≤ BE := by
    have h1 : 1 ≤ 1 / c0 := (one_le_div hc0_pos).mpr hc0_le_one
    have h2 : 0 ≤ BF / c0 ^ 2 + 2 * BF ^ 2 / c0 ^ 3 := by positivity
    dsimp [BE]; linarith
  let B : ℝ := max (C0 ^ 3) (3 * BE ^ 2 + BF)
  have hB_ge_one : 1 ≤ B :=
    le_trans (one_le_pow₀ hC0_ge_one) (le_max_left _ _)
  have hpt_F_E : ∀ x : Vec3,
      c0 ^ 3 ≤ volForm3 g0 x ∧ volForm3 g0 x ≤ C0 ^ 3 ∧
      (∀ i a : Fin 3, |choleskyF g0 x i a| ≤ BF) ∧
      (∀ a i : Fin 3, |choleskyE g0 x a i| ≤ BE) := by
    intro x
    have hsymm : (g0 x).IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp (hpos x (Set.mem_univ x)).isHermitian
    obtain ⟨_, hL00_ge, hL00_le, _, hL11_ge, hL11_le, _, hL22_ge, hL22_le,
      hL10_abs, hL20_abs, hL21_abs⟩ :=
      cholesky_pointwise_bounds hc0_pos hC0_ge_one hsymm (fun v => (hpinch x v).1) (hhigh x)
    have hL00_pos : 0 < choleskyL00 g0 x := lt_of_lt_of_le hc0_pos hL00_ge
    have hL11_pos : 0 < choleskyL11 g0 x := lt_of_lt_of_le hc0_pos hL11_ge
    have hL22_pos : 0 < choleskyL22 g0 x := lt_of_lt_of_le hc0_pos hL22_ge
    have hvol_ge : c0 ^ 3 ≤ volForm3 g0 x := by
      unfold volForm3
      calc c0 ^ 3 = c0 * c0 * c0 := by ring
        _ ≤ choleskyL00 g0 x * choleskyL11 g0 x * choleskyL22 g0 x :=
          mul_le_mul (mul_le_mul hL00_ge hL11_ge (le_of_lt hc0_pos) (le_of_lt hL00_pos))
            hL22_ge (le_of_lt hc0_pos) (by positivity)
    have hvol_le : volForm3 g0 x ≤ C0 ^ 3 := by
      unfold volForm3
      calc choleskyL00 g0 x * choleskyL11 g0 x * choleskyL22 g0 x
          ≤ C0 * C0 * C0 :=
            mul_le_mul (mul_le_mul hL00_le hL11_le (le_of_lt hL11_pos) (le_of_lt hC0_pos))
              hL22_le (le_of_lt hL22_pos) (by positivity)
        _ = C0 ^ 3 := by ring
    have hF_bd : ∀ i a : Fin 3, |choleskyF g0 x i a| ≤ BF := by
      intro i a
      have h1 : (0 : ℝ) ≤ C0 ^ 2 / c0 := by positivity
      have h2 : (0 : ℝ) ≤ (C0 ^ 2 + C0 ^ 4 / c0 ^ 2) / c0 := by positivity
      have hBF_pos : 0 ≤ BF := le_trans zero_le_one hBF_ge_one
      fin_cases i <;> fin_cases a <;>
        simp only [choleskyF, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.isValue, Fin.reduceEq, ↓reduceIte]
      · rw [abs_of_pos hL00_pos]; dsimp [BF]; linarith
      · rw [abs_zero]; exact hBF_pos
      · rw [abs_zero]; exact hBF_pos
      · dsimp [BF]; linarith
      · rw [abs_of_pos hL11_pos]; dsimp [BF]; linarith
      · rw [abs_zero]; exact hBF_pos
      · dsimp [BF]; linarith
      · dsimp [BF]; linarith
      · rw [abs_of_pos hL22_pos]; dsimp [BF]; linarith
    have hE_bd : ∀ a i : Fin 3, |choleskyE g0 x a i| ≤ BE := by
      intro a i
      have hF10 : |choleskyL10 g0 x| ≤ BF := by simpa [choleskyF] using hF_bd 1 0
      have hF11 : |choleskyL11 g0 x| ≤ BF := by simpa [choleskyF] using hF_bd 1 1
      have hF20 : |choleskyL20 g0 x| ≤ BF := by simpa [choleskyF] using hF_bd 2 0
      have hF21 : |choleskyL21 g0 x| ≤ BF := by simpa [choleskyF] using hF_bd 2 1
      have hterm1 : (0 : ℝ) ≤ 1 / c0 := by positivity
      have hterm2 : (0 : ℝ) ≤ BF / c0 ^ 2 := by positivity
      have hterm3 : (0 : ℝ) ≤ 2 * BF ^ 2 / c0 ^ 3 := by positivity
      have hBE_pos : 0 ≤ BE := le_trans zero_le_one hBE_ge_one
      fin_cases a <;> fin_cases i <;>
        simp only [choleskyE, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.isValue, Fin.reduceEq, ↓reduceIte]
      · rw [abs_div, abs_one, abs_of_pos hL00_pos]
        have : 1 / choleskyL00 g0 x ≤ 1 / c0 := one_div_le_one_div_of_le hc0_pos hL00_ge
        dsimp [BE]; linarith
      · rw [abs_zero]; exact hBE_pos
      · rw [abs_zero]; exact hBE_pos
      · rw [abs_div, abs_neg, abs_mul, abs_of_pos hL00_pos, abs_of_pos hL11_pos]
        have hden : c0 ^ 2 ≤ choleskyL00 g0 x * choleskyL11 g0 x := by
          calc c0 ^ 2 = c0 * c0 := by ring
            _ ≤ _ := mul_le_mul hL00_ge hL11_ge (le_of_lt hc0_pos) (le_of_lt hL00_pos)
        have hdiv : |choleskyL10 g0 x| / (choleskyL00 g0 x * choleskyL11 g0 x) ≤ BF / c0 ^ 2 :=
          div_le_div₀ (by positivity) hF10 (sq_pos_of_pos hc0_pos) hden
        dsimp [BE]; linarith
      · rw [abs_div, abs_one, abs_of_pos hL11_pos]
        have : 1 / choleskyL11 g0 x ≤ 1 / c0 := one_div_le_one_div_of_le hc0_pos hL11_ge
        dsimp [BE]; linarith
      · rw [abs_zero]; exact hBE_pos
      · rw [abs_div, abs_of_pos (mul_pos (mul_pos hL00_pos hL11_pos) hL22_pos)]
        have hnum : |choleskyL10 g0 x * choleskyL21 g0 x - choleskyL11 g0 x * choleskyL20 g0 x| ≤
            2 * BF ^ 2 := by
          calc |choleskyL10 g0 x * choleskyL21 g0 x - choleskyL11 g0 x * choleskyL20 g0 x|
              ≤ |choleskyL10 g0 x * choleskyL21 g0 x| + |choleskyL11 g0 x * choleskyL20 g0 x| :=
                abs_sub _ _
            _ = |choleskyL10 g0 x| * |choleskyL21 g0 x| +
                  |choleskyL11 g0 x| * |choleskyL20 g0 x| := by rw [abs_mul, abs_mul]
            _ ≤ BF * BF + BF * BF :=
                add_le_add (mul_le_mul hF10 hF21 (abs_nonneg _) (by positivity))
                  (mul_le_mul hF11 hF20 (abs_nonneg _) (by positivity))
            _ = 2 * BF ^ 2 := by ring
        have hvol_ge' : c0 ^ 3 ≤ choleskyL00 g0 x * choleskyL11 g0 x * choleskyL22 g0 x := by
          simpa [volForm3] using hvol_ge
        have hdiv : |choleskyL10 g0 x * choleskyL21 g0 x - choleskyL11 g0 x * choleskyL20 g0 x| /
            (choleskyL00 g0 x * choleskyL11 g0 x * choleskyL22 g0 x) ≤ 2 * BF ^ 2 / c0 ^ 3 :=
          div_le_div₀ (by positivity) hnum (pow_pos hc0_pos 3) hvol_ge'
        dsimp [BE]; linarith
      · rw [abs_div, abs_neg, abs_mul, abs_of_pos hL11_pos, abs_of_pos hL22_pos]
        have hden : c0 ^ 2 ≤ choleskyL11 g0 x * choleskyL22 g0 x := by
          calc c0 ^ 2 = c0 * c0 := by ring
            _ ≤ _ := mul_le_mul hL11_ge hL22_ge (le_of_lt hc0_pos) (le_of_lt hL11_pos)
        have hdiv : |choleskyL21 g0 x| / (choleskyL11 g0 x * choleskyL22 g0 x) ≤ BF / c0 ^ 2 :=
          div_le_div₀ (by positivity) hF21 (sq_pos_of_pos hc0_pos) hden
        dsimp [BE]; linarith
      · rw [abs_div, abs_one, abs_of_pos hL22_pos]
        have : 1 / choleskyL22 g0 x ≤ 1 / c0 := one_div_le_one_div_of_le hc0_pos hL22_ge
        dsimp [BE]; linarith
    exact ⟨hvol_ge, hvol_le, hF_bd, hE_bd⟩
  -- Perturbation Lipschitz constants
  let CF1 : ℝ := 1 + BF / c0
  let CF2 : ℝ := (1 + BF / c0) / c0
  let CF : ℝ := 1 + 1 / c0 + CF1 + CF2 + BF / c0 + BF * CF2
  have hCF_pos : 0 < CF := by dsimp [CF, CF1, CF2]; positivity
  let C_lip : ℝ := (C0 ^ 2 + C0 + 1 + 3 * BE + 12 * BE ^ 2) * CF
  have hClip_pos : 0 < C_lip := by
    have : (0 : ℝ) < C0 ^ 2 + C0 + 1 + 3 * BE + 12 * BE ^ 2 := by positivity
    exact mul_pos this hCF_pos
  have hpt_lip : ∀ x : Vec3,
      let δ := ∑ p : Fin 3, ∑ q : Fin 3, |g0 x p q - euclidMetric3 x p q|;
      (∀ i a : Fin 3, |choleskyF g0 x i a - euclidMetric3 x i a| ≤ CF * δ) ∧
      |volForm3 g0 x - 1| ≤ C_lip * δ ∧
      (∀ a i : Fin 3, |choleskyE g0 x a i - euclidMetric3 x a i| ≤ 3 * BE * CF * δ) ∧
      (∀ i a : Fin 3, |(g0 x)⁻¹ i a - euclidMetric3 x i a| ≤ 12 * BE ^ 2 * CF * δ) := by
    intro x
    dsimp only
    let δ : ℝ := ∑ p : Fin 3, ∑ q : Fin 3, |g0 x p q - euclidMetric3 x p q|
    have hδ_nn : 0 ≤ δ :=
      Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => abs_nonneg _
    have hentry_le_δ : ∀ p q : Fin 3, |g0 x p q - euclidMetric3 x p q| ≤ δ := fun p q => by
      calc |g0 x p q - euclidMetric3 x p q|
          ≤ ∑ r : Fin 3, |g0 x p r - euclidMetric3 x p r| :=
            Finset.single_le_sum
              (f := fun r : Fin 3 => |g0 x p r - euclidMetric3 x p r|)
              (fun r _ => abs_nonneg _) (Finset.mem_univ q)
        _ ≤ δ :=
            Finset.single_le_sum
              (f := fun s : Fin 3 => ∑ r : Fin 3, |g0 x s r - euclidMetric3 x s r|)
              (fun s _ => Finset.sum_nonneg fun r _ => abs_nonneg _) (Finset.mem_univ p)
    have hsymm : (g0 x).IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp (hpos x (Set.mem_univ x)).isHermitian
    obtain ⟨hD0_ge, hL00_ge, hL00_le, hD1_ge, hL11_ge, hL11_le, hD2_ge, hL22_ge, hL22_le,
      _, _, _⟩ :=
      cholesky_pointwise_bounds hc0_pos hC0_ge_one hsymm (fun v => (hpinch x v).1) (hhigh x)
    obtain ⟨_, _, hF_bd, hE_bd⟩ := hpt_F_E x
    have halg := cholesky_algebraic_identities (hpos x (Set.mem_univ x))
    have hL00_pos : 0 < choleskyL00 g0 x := halg.1
    have hL11_pos : 0 < choleskyL11 g0 x := halg.2.1
    have hL22_pos : 0 < choleskyL22 g0 x := halg.2.2.1
    -- Helper: `|√d - 1| ≤ |d - 1|` for `0 ≤ d`
    have hsqrt_lip : ∀ d : ℝ, 0 ≤ d → |Real.sqrt d - 1| ≤ |d - 1| := by
      intro d hd
      have hprod : (Real.sqrt d - 1) * (Real.sqrt d + 1) = d - 1 := by
        calc (Real.sqrt d - 1) * (Real.sqrt d + 1) = (Real.sqrt d) ^ 2 - 1 := by ring
          _ = d - 1 := by rw [Real.sq_sqrt hd]
      have hge1 : 1 ≤ Real.sqrt d + 1 := by linarith [Real.sqrt_nonneg d]
      have habs := congrArg abs hprod
      rw [abs_mul, abs_of_pos (lt_of_lt_of_le zero_lt_one hge1)] at habs
      calc |Real.sqrt d - 1| = |Real.sqrt d - 1| * 1 := (mul_one _).symm
        _ ≤ |Real.sqrt d - 1| * (Real.sqrt d + 1) :=
          mul_le_mul_of_nonneg_left hge1 (abs_nonneg _)
        _ = |d - 1| := habs
    have hL00_diff : |choleskyL00 g0 x - 1| ≤ δ := by
      refine le_trans (hsqrt_lip _ (le_trans (sq_nonneg c0) hD0_ge)) ?_
      simpa [choleskyD0, euclidMetric3] using hentry_le_δ 0 0
    have hL10_diff : |choleskyL10 g0 x| ≤ (1 / c0) * δ := by
      unfold choleskyL10
      rw [abs_div, abs_of_pos hL00_pos]
      have h10 : |g0 x 1 0| ≤ δ := by simpa [euclidMetric3] using hentry_le_δ 1 0
      calc |g0 x 1 0| / choleskyL00 g0 x ≤ δ / c0 := div_le_div₀ hδ_nn h10 hc0_pos hL00_ge
        _ = (1 / c0) * δ := by ring
    have hL20_diff : |choleskyL20 g0 x| ≤ (1 / c0) * δ := by
      unfold choleskyL20
      rw [abs_div, abs_of_pos hL00_pos]
      have h20 : |g0 x 2 0| ≤ δ := by simpa [euclidMetric3] using hentry_le_δ 2 0
      calc |g0 x 2 0| / choleskyL00 g0 x ≤ δ / c0 := div_le_div₀ hδ_nn h20 hc0_pos hL00_ge
        _ = (1 / c0) * δ := by ring
    have hF10_bf : |choleskyL10 g0 x| ≤ BF := by simpa [choleskyF] using hF_bd 1 0
    have hF20_bf : |choleskyL20 g0 x| ≤ BF := by simpa [choleskyF] using hF_bd 2 0
    have hF21_bf : |choleskyL21 g0 x| ≤ BF := by simpa [choleskyF] using hF_bd 2 1
    have hL11_diff : |choleskyL11 g0 x - 1| ≤ CF1 * δ := by
      refine le_trans (hsqrt_lip _ (le_trans (sq_nonneg c0) hD1_ge)) ?_
      have h11 : |g0 x 1 1 - 1| ≤ δ := by simpa [euclidMetric3] using hentry_le_δ 1 1
      calc |choleskyD1 g0 x - 1|
          = |(g0 x 1 1 - 1) - (choleskyL10 g0 x) ^ 2| := by unfold choleskyD1; ring_nf
        _ ≤ |g0 x 1 1 - 1| + |(choleskyL10 g0 x) ^ 2| := abs_sub _ _
        _ = |g0 x 1 1 - 1| + |choleskyL10 g0 x| * |choleskyL10 g0 x| := by
            rw [sq, abs_mul]
        _ ≤ δ + BF * ((1 / c0) * δ) :=
            add_le_add h11 (mul_le_mul hF10_bf hL10_diff (abs_nonneg _) (by positivity))
        _ = CF1 * δ := by dsimp [CF1]; ring
    have hL21_diff : |choleskyL21 g0 x| ≤ CF2 * δ := by
      unfold choleskyL21
      rw [abs_div, abs_of_pos hL11_pos]
      have h21 : |g0 x 2 1| ≤ δ := by simpa [euclidMetric3] using hentry_le_δ 2 1
      have hnum : |g0 x 2 1 - choleskyL20 g0 x * choleskyL10 g0 x| ≤ (1 + BF / c0) * δ := by
        calc |g0 x 2 1 - choleskyL20 g0 x * choleskyL10 g0 x|
            ≤ |g0 x 2 1| + |choleskyL20 g0 x| * |choleskyL10 g0 x| := by
              rw [← abs_mul]; exact abs_sub _ _
          _ ≤ δ + BF * ((1 / c0) * δ) :=
              add_le_add h21 (mul_le_mul hF20_bf hL10_diff (abs_nonneg _) (by positivity))
          _ = (1 + BF / c0) * δ := by ring
      calc |g0 x 2 1 - choleskyL20 g0 x * choleskyL10 g0 x| / choleskyL11 g0 x
          ≤ ((1 + BF / c0) * δ) / c0 := div_le_div₀ (by positivity) hnum hc0_pos hL11_ge
        _ = CF2 * δ := by dsimp [CF2]; ring
    have hL22_diff : |choleskyL22 g0 x - 1| ≤ (1 + BF / c0 + BF * CF2) * δ := by
      refine le_trans (hsqrt_lip _ (le_trans (sq_nonneg c0) hD2_ge)) ?_
      have h22 : |g0 x 2 2 - 1| ≤ δ := by simpa [euclidMetric3] using hentry_le_δ 2 2
      calc |choleskyD2 g0 x - 1|
          = |(g0 x 2 2 - 1) - ((choleskyL20 g0 x) ^ 2 + (choleskyL21 g0 x) ^ 2)| := by
            unfold choleskyD2; ring_nf
        _ ≤ |g0 x 2 2 - 1| + (|choleskyL20 g0 x| * |choleskyL20 g0 x| +
              |choleskyL21 g0 x| * |choleskyL21 g0 x|) := by
            refine le_trans (abs_sub _ _) (add_le_add_right ?_ _)
            refine le_trans (abs_add_le _ _) ?_
            rw [sq, sq, abs_mul, abs_mul]
        _ ≤ δ + (BF * ((1 / c0) * δ) + BF * (CF2 * δ)) :=
            add_le_add h22 (add_le_add
              (mul_le_mul hF20_bf hL20_diff (abs_nonneg _) (by positivity))
              (mul_le_mul hF21_bf hL21_diff (abs_nonneg _) (by positivity)))
        _ = (1 + BF / c0 + BF * CF2) * δ := by ring
    have hF_lip : ∀ i a : Fin 3, |choleskyF g0 x i a - euclidMetric3 x i a| ≤ CF * δ := by
      intro i a
      have h1 : (0 : ℝ) ≤ (1 / c0) * δ := by positivity
      have h2 : (0 : ℝ) ≤ CF1 * δ := by dsimp [CF1]; positivity
      have h3 : (0 : ℝ) ≤ CF2 * δ := by dsimp [CF2]; positivity
      have h4 : (0 : ℝ) ≤ (BF / c0 + BF * CF2) * δ := by dsimp [CF2]; positivity
      have hCF_δ : 0 ≤ CF * δ := mul_nonneg (le_of_lt hCF_pos) hδ_nn
      have hCF_expand : CF * δ =
          δ + (1 / c0) * δ + CF1 * δ + CF2 * δ + (BF / c0 + BF * CF2) * δ := by
        dsimp [CF]; ring
      fin_cases i <;> fin_cases a <;>
        simp only [choleskyF, euclidMetric3, Matrix.of_apply, Matrix.one_apply, Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_zero, abs_zero]
      · linarith
      · exact hCF_δ
      · exact hCF_δ
      · linarith
      · linarith
      · exact hCF_δ
      · linarith
      · linarith
      · linarith
    have hvol_lip : |volForm3 g0 x - 1| ≤ C_lip * δ := by
      have hid : volForm3 g0 x - 1 =
          (choleskyL00 g0 x - 1) * (choleskyL11 g0 x * choleskyL22 g0 x) +
          (choleskyL11 g0 x - 1) * choleskyL22 g0 x +
          (choleskyL22 g0 x - 1) := by
        unfold volForm3; ring
      have hd0 : |choleskyL00 g0 x - 1| ≤ CF * δ := by
        simpa [choleskyF, euclidMetric3] using hF_lip 0 0
      have hd1 : |choleskyL11 g0 x - 1| ≤ CF * δ := by
        simpa [choleskyF, euclidMetric3] using hF_lip 1 1
      have hd2 : |choleskyL22 g0 x - 1| ≤ CF * δ := by
        simpa [choleskyF, euclidMetric3] using hF_lip 2 2
      rw [hid]
      calc |(choleskyL00 g0 x - 1) * (choleskyL11 g0 x * choleskyL22 g0 x) +
              (choleskyL11 g0 x - 1) * choleskyL22 g0 x + (choleskyL22 g0 x - 1)|
          ≤ |(choleskyL00 g0 x - 1) * (choleskyL11 g0 x * choleskyL22 g0 x)| +
              |(choleskyL11 g0 x - 1) * choleskyL22 g0 x| + |choleskyL22 g0 x - 1| := by
            refine le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) (le_refl _))
        _ = |choleskyL00 g0 x - 1| * (choleskyL11 g0 x * choleskyL22 g0 x) +
              |choleskyL11 g0 x - 1| * choleskyL22 g0 x + |choleskyL22 g0 x - 1| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos hL11_pos, abs_of_pos hL22_pos]
        _ ≤ (CF * δ) * C0 ^ 2 + (CF * δ) * C0 + CF * δ := by
            have h12 : choleskyL11 g0 x * choleskyL22 g0 x ≤ C0 ^ 2 := by
              calc choleskyL11 g0 x * choleskyL22 g0 x ≤ C0 * C0 :=
                    mul_le_mul hL11_le hL22_le (le_of_lt hL22_pos) (le_of_lt hC0_pos)
                _ = C0 ^ 2 := by ring
            refine add_le_add (add_le_add ?_ ?_) hd2
            · exact mul_le_mul hd0 h12 (by positivity) (by positivity)
            · exact mul_le_mul hd1 hL22_le (le_of_lt hL22_pos) (by positivity)
        _ ≤ C_lip * δ := by
            have hrem : 0 ≤ (3 * BE + 12 * BE ^ 2) * (CF * δ) := by positivity
            have heq : C_lip * δ =
                (CF * δ) * C0 ^ 2 + (CF * δ) * C0 + CF * δ +
                  (3 * BE + 12 * BE ^ 2) * (CF * δ) := by
              dsimp [C_lip]; ring
            linarith
    have hE_lip : ∀ a i : Fin 3,
        |choleskyE g0 x a i - euclidMetric3 x a i| ≤ 3 * BE * CF * δ := by
      intro a i
      have hEF := halg.2.2.2.2.2.1
      have hid_mat : choleskyE g0 x - 1 = -(choleskyE g0 x * (choleskyF g0 x - 1)) := by
        rw [Matrix.mul_sub, hEF, Matrix.mul_one]
        abel
      have hid : choleskyE g0 x a i - euclidMetric3 x a i =
          -∑ b : Fin 3, choleskyE g0 x a b * (choleskyF g0 x b i - euclidMetric3 x b i) := by
        have h := congrFun (congrFun hid_mat a) i
        simpa [euclidMetric3, Matrix.mul_apply, Matrix.sub_apply] using h
      rw [hid, abs_neg]
      calc |∑ b : Fin 3, choleskyE g0 x a b * (choleskyF g0 x b i - euclidMetric3 x b i)|
          ≤ ∑ b : Fin 3, |choleskyE g0 x a b * (choleskyF g0 x b i - euclidMetric3 x b i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _b : Fin 3, BE * (CF * δ) := by
            refine Finset.sum_le_sum fun b _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hE_bd a b) (hF_lip b i) (abs_nonneg _) (by positivity)
        _ = 3 * BE * CF * δ := by simp; ring
    have hinv_lip : ∀ i a : Fin 3,
        |(g0 x)⁻¹ i a - euclidMetric3 x i a| ≤ 12 * BE ^ 2 * CF * δ := by
      intro i a
      have hETE := halg.2.2.2.2.2.2.2.2.1
      have hid_mat : (g0 x)⁻¹ - 1 =
          (choleskyE g0 x)ᵀ * (choleskyE g0 x - 1) + ((choleskyE g0 x)ᵀ - 1) := by
        rw [← hETE, Matrix.mul_sub, Matrix.mul_one]
        abel
      have hid : (g0 x)⁻¹ i a - euclidMetric3 x i a =
          (∑ b : Fin 3, choleskyE g0 x b i * (choleskyE g0 x b a - euclidMetric3 x b a)) +
          (choleskyE g0 x a i - euclidMetric3 x a i) := by
        have h := congrFun (congrFun hid_mat i) a
        have h1_sym : euclidMetric3 x i a = euclidMetric3 x a i := by
          simp [euclidMetric3, Matrix.one_apply, eq_comm]
        simp only [euclidMetric3, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply,
          Matrix.transpose_apply] at h ⊢
        simp only [euclidMetric3] at h1_sym
        linarith
      rw [hid]
      calc |(∑ b : Fin 3, choleskyE g0 x b i * (choleskyE g0 x b a - euclidMetric3 x b a)) +
              (choleskyE g0 x a i - euclidMetric3 x a i)|
          ≤ (∑ b : Fin 3, |choleskyE g0 x b i| * |choleskyE g0 x b a - euclidMetric3 x b a|) +
              |choleskyE g0 x a i - euclidMetric3 x a i| := by
            refine le_trans (abs_add_le _ _) (add_le_add ?_ (le_refl _))
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun b _ => ?_)
            rw [abs_mul]
        _ ≤ (∑ _b : Fin 3, BE * (3 * BE * CF * δ)) + 3 * BE * CF * δ := by
            refine add_le_add (Finset.sum_le_sum fun b _ => ?_) (hE_lip a i)
            exact mul_le_mul (hE_bd b i) (hE_lip b a) (abs_nonneg _) (by positivity)
        _ ≤ 12 * BE ^ 2 * CF * δ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_ofNat]
            have hBE_sq : BE ≤ BE ^ 2 := le_self_pow₀ hBE_ge_one (by norm_num)
            have hmul : BE * (3 * CF * δ) ≤ BE ^ 2 * (3 * CF * δ) :=
              mul_le_mul_of_nonneg_right hBE_sq (by positivity)
            linarith
    exact ⟨hF_lip, hvol_lip, hE_lip, hinv_lip⟩
  refine ⟨c0 ^ 3, B, C_lip, pow_pos hc0_pos 3, hB_ge_one, hClip_pos, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨(hpt_F_E x).1, le_trans (hpt_F_E x).2.1 (le_max_left _ _)⟩
  · intro x i a
    obtain ⟨_, _, hF_bd, hE_bd⟩ := hpt_F_E x
    have hETE := (cholesky_algebraic_identities (hpos x (Set.mem_univ x))).2.2.2.2.2.2.2.2.1
    have hinv_bd : |(g0 x)⁻¹ i a| ≤ 3 * BE ^ 2 := by
      rw [← hETE, Matrix.mul_apply]
      calc |∑ b : Fin 3, (choleskyE g0 x)ᵀ i b * choleskyE g0 x b a|
          ≤ ∑ b : Fin 3, |choleskyE g0 x b i| * |choleskyE g0 x b a| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun b _ => ?_)
            simp [Matrix.transpose_apply, abs_mul]
        _ ≤ ∑ _b : Fin 3, BE * BE :=
            Finset.sum_le_sum fun b _ =>
              mul_le_mul (hE_bd b i) (hE_bd b a) (abs_nonneg _) (by positivity)
        _ = 3 * BE ^ 2 := by simp; ring
    have hBF_le_B : BF ≤ B :=
      le_trans (by linarith [sq_nonneg BE] : BF ≤ 3 * BE ^ 2 + BF) (le_max_right _ _)
    have hBE_le_B : BE ≤ B := by
      have hBE_sq : BE ≤ BE ^ 2 := le_self_pow₀ hBE_ge_one (by norm_num)
      exact le_trans (by linarith [hBF_ge_one] : BE ≤ 3 * BE ^ 2 + BF) (le_max_right _ _)
    have hinv_le_B : 3 * BE ^ 2 ≤ B :=
      le_trans (by linarith [hBF_ge_one] : 3 * BE ^ 2 ≤ 3 * BE ^ 2 + BF) (le_max_right _ _)
    exact ⟨le_trans (hF_bd i a) hBF_le_B, le_trans (hE_bd a i) hBE_le_B,
      le_trans hinv_bd hinv_le_B⟩
  · intro x
    exact (hpt_lip x).2.1
  · intro x i a
    obtain ⟨hF, _, hE, hinv⟩ := hpt_lip x
    have hδ_nn : 0 ≤ ∑ p : Fin 3, ∑ q : Fin 3, |g0 x p q - euclidMetric3 x p q| :=
      Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => abs_nonneg _
    have h1 : CF ≤ C_lip := by
      have : 0 ≤ (C0 ^ 2 + C0 + 3 * BE + 12 * BE ^ 2) * CF := by positivity
      have heq : C_lip = CF + (C0 ^ 2 + C0 + 3 * BE + 12 * BE ^ 2) * CF := by
        dsimp [C_lip]; ring
      linarith
    have h2 : 3 * BE * CF ≤ C_lip := by
      have : 0 ≤ (C0 ^ 2 + C0 + 1 + 12 * BE ^ 2) * CF := by positivity
      have heq : C_lip = 3 * BE * CF + (C0 ^ 2 + C0 + 1 + 12 * BE ^ 2) * CF := by
        dsimp [C_lip]; ring
      linarith
    have h3 : 12 * BE ^ 2 * CF ≤ C_lip := by
      have : 0 ≤ (C0 ^ 2 + C0 + 1 + 3 * BE) * CF := by positivity
      have heq : C_lip = 12 * BE ^ 2 * CF + (C0 ^ 2 + C0 + 1 + 3 * BE) * CF := by
        dsimp [C_lip]; ring
      linarith
    exact ⟨le_trans (hF i a) (mul_le_mul_of_nonneg_right h1 hδ_nn),
      le_trans (hE a i) (mul_le_mul_of_nonneg_right h2 hδ_nn),
      le_trans (hinv i a) (mul_le_mul_of_nonneg_right h3 hδ_nn)⟩

/-- Jacobi's determinant derivative formula and pointwise first-derivative bounds on `choleskyF`,
`choleskyE`, and `christoffel3`. -/
theorem cholesky_pderiv3_identities_and_bounds
    {g0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hpos : IsRiemannianMetric3 g0 Set.univ) :
    (∀ (k : Fin 3) (x : Vec3),
      pderiv3 k (volForm3 g0) x =
        volForm3 g0 x * ∑ m : Fin 3, christoffel3 g0 x m k m) ∧
    (∀ (k : Fin 3) (x : Vec3) (B : ℝ),
      1 ≤ B →
      (∀ i a : Fin 3,
        |choleskyF g0 x i a| ≤ B ∧ |choleskyE g0 x a i| ≤ B ∧ |(g0 x)⁻¹ i a| ≤ B) →
      let δ1 := ∑ p : Fin 3, ∑ q : Fin 3, |pderiv3 k (fun y => g0 y p q) x|;
      (∀ i a : Fin 3,
        |pderiv3 k (fun y => choleskyF g0 y i a) x| ≤ 3 * B ^ 3 * δ1 ∧
        |pderiv3 k (fun y => choleskyE g0 y a i) x| ≤ 3 * B ^ 3 * δ1)) ∧
    (∀ (x : Vec3) (B : ℝ),
      (∀ i a : Fin 3, |(g0 x)⁻¹ i a| ≤ B) →
      ∀ c a b : Fin 3,
        |christoffel3 g0 x c a b| ≤
          (9 / 2 : ℝ) * B *
            ∑ k : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3, |pderiv3 k (fun y => g0 y p q) x|) := by
  obtain ⟨hc_F, hc_E, _, _, _⟩ := contDiff_cholesky_all hg_smooth hpos
  have hdiff_F : ∀ (i a : Fin 3) (x : Vec3), DifferentiableAt ℝ (fun y => choleskyF g0 y i a) x :=
    fun i a x => (hc_F i a).differentiable (by norm_num) x
  have hdiff_E : ∀ (a i : Fin 3) (x : Vec3), DifferentiableAt ℝ (fun y => choleskyE g0 y a i) x :=
    fun a i x => (hc_E a i).differentiable (by norm_num) x
  -- Lower-triangularity of `dF` and `M = E * dF`
  have hdF_upper_zero : ∀ (k i a : Fin 3) (x : Vec3),
      i.val < a.val → pderiv3 k (fun y => choleskyF g0 y i a) x = 0 := by
    intro k i a x hlt
    have hzero : (fun y : Vec3 => choleskyF g0 y i a) = fun _ => 0 := by
      ext y; fin_cases i <;> fin_cases a <;> simp at hlt <;> rfl
    rw [hzero, pderiv3_const]
  have hE_upper_zero : ∀ (a i : Fin 3) (x : Vec3),
      a.val < i.val → choleskyE g0 x a i = 0 := by
    intro a i x hlt
    fin_cases a <;> fin_cases i <;> simp at hlt <;> rfl
  -- Differentiate `F * Fᵀ = g0`
  have hd_FFT : ∀ (k : Fin 3) (x : Vec3),
      let dF : Matrix (Fin 3) (Fin 3) ℝ :=
        Matrix.of fun i a => pderiv3 k (fun y => choleskyF g0 y i a) x;
      let dg : Matrix (Fin 3) (Fin 3) ℝ :=
        Matrix.of fun i j => pderiv3 k (fun y => g0 y i j) x;
      dF * (choleskyF g0 x)ᵀ + choleskyF g0 x * dFᵀ = dg := by
    intro k x
    ext i j
    have heq_fn : (fun y : Vec3 => g0 y i j) =
        fun y : Vec3 => ∑ a : Fin 3, choleskyF g0 y i a * choleskyF g0 y j a := by
      ext y
      have hFFT := (cholesky_algebraic_identities (hpos y (Set.mem_univ y))).2.2.2.2.1
      have h := congrFun (congrFun hFFT i) j
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using h.symm
    have hlhs : pderiv3 k (fun y => g0 y i j) x =
        ∑ a : Fin 3,
          (pderiv3 k (fun y => choleskyF g0 y i a) x * choleskyF g0 x j a +
           choleskyF g0 x i a * pderiv3 k (fun y => choleskyF g0 y j a) x) := by
      rw [heq_fn, pderiv3_sum k Finset.univ (fun a _ => (hdiff_F i a x).fun_mul (hdiff_F j a x))]
      refine Finset.sum_congr rfl fun a _ => ?_
      exact pderiv3_mul k (hdiff_F i a x) (hdiff_F j a x)
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      ← Finset.sum_add_distrib]
    exact hlhs.symm
  -- Core triangular `M = E * dF` relation `M + Mᵀ = E * dg * Eᵀ`
  have hM_sym : ∀ (k : Fin 3) (x : Vec3),
      let dF : Matrix (Fin 3) (Fin 3) ℝ :=
        Matrix.of fun i a => pderiv3 k (fun y => choleskyF g0 y i a) x;
      let dg : Matrix (Fin 3) (Fin 3) ℝ :=
        Matrix.of fun i j => pderiv3 k (fun y => g0 y i j) x;
      let M : Matrix (Fin 3) (Fin 3) ℝ := choleskyE g0 x * dF;
      M + Mᵀ = choleskyE g0 x * dg * (choleskyE g0 x)ᵀ ∧
      (∀ a b : Fin 3, a.val < b.val → M a b = 0) ∧
      (∀ a : Fin 3, M a a = choleskyE g0 x a a * pderiv3 k (fun y => choleskyF g0 y a a) x) := by
    intro k x
    dsimp only
    have halg := cholesky_algebraic_identities (hpos x (Set.mem_univ x))
    have hEF := halg.2.2.2.2.2.1
    refine ⟨?_, ?_, ?_⟩
    · calc choleskyE g0 x * (Matrix.of fun i a => pderiv3 k (fun y => choleskyF g0 y i a) x) +
            (choleskyE g0 x * (Matrix.of fun i a => pderiv3 k (fun y => choleskyF g0 y i a) x))ᵀ
          = choleskyE g0 x *
              ((Matrix.of fun i a => pderiv3 k (fun y => choleskyF g0 y i a) x) *
                (choleskyF g0 x)ᵀ +
               choleskyF g0 x *
                (Matrix.of fun i a => pderiv3 k (fun y => choleskyF g0 y i a) x)ᵀ) *
              (choleskyE g0 x)ᵀ := by
            rw [Matrix.mul_add, Matrix.add_mul]
            have hFTE : (choleskyF g0 x)ᵀ * (choleskyE g0 x)ᵀ = 1 := by
              rw [← Matrix.transpose_mul, hEF, Matrix.transpose_one]
            have h1 : choleskyE g0 x *
                ((Matrix.of fun i a => pderiv3 k (fun y => choleskyF g0 y i a) x) *
                  (choleskyF g0 x)ᵀ) * (choleskyE g0 x)ᵀ =
                choleskyE g0 x *
                  (Matrix.of fun i a => pderiv3 k (fun y => choleskyF g0 y i a) x) := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, hFTE, Matrix.mul_one]
            have h2 : choleskyE g0 x *
                (choleskyF g0 x *
                  (Matrix.of fun i a => pderiv3 k (fun y => choleskyF g0 y i a) x)ᵀ) *
                (choleskyE g0 x)ᵀ =
                (choleskyE g0 x *
                  (Matrix.of fun i a => pderiv3 k (fun y => choleskyF g0 y i a) x))ᵀ := by
              rw [← Matrix.mul_assoc (choleskyE g0 x) (choleskyF g0 x), hEF, Matrix.one_mul,
                Matrix.transpose_mul]
            rw [h1, h2]
        _ = choleskyE g0 x *
              (Matrix.of fun i j => pderiv3 k (fun y => g0 y i j) x) *
              (choleskyE g0 x)ᵀ := by
            rw [hd_FFT k x]
    · intro a b hlt
      simp only [Matrix.mul_apply, Matrix.of_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hai : a.val < i.val
      · rw [hE_upper_zero a i x hai, zero_mul]
      · have hib : i.val < b.val := by omega
        rw [hdF_upper_zero k i b x hib, mul_zero]
    · intro a
      simp only [Matrix.mul_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single a]
      · intro i _ hia
        by_cases hai : a.val < i.val
        · rw [hE_upper_zero a i x hai, zero_mul]
        · have hia' : i.val < a.val := by
            have : i.val ≠ a.val := fun h => hia (Fin.ext h)
            omega
          rw [hdF_upper_zero k i a x hia', mul_zero]
      · simp
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Jacobi's formula `pderiv3 k (volForm3 g0) x = volForm3 g0 x * ∑ m, christoffel3 g0 x m k m`
    intro k x
    have halg := cholesky_algebraic_identities (hpos x (Set.mem_univ x))
    have hL00_ne : choleskyL00 g0 x ≠ 0 := ne_of_gt halg.1
    have hL11_ne : choleskyL11 g0 x ≠ 0 := ne_of_gt halg.2.1
    have hL22_ne : choleskyL22 g0 x ≠ 0 := ne_of_gt halg.2.2.1
    have hETE := halg.2.2.2.2.2.2.2.2.1
    obtain ⟨hMMT, _, hM_diag⟩ := hM_sym k x
    have hd_vol : pderiv3 k (volForm3 g0) x =
        volForm3 g0 x *
          ((1 / choleskyL00 g0 x) * pderiv3 k (choleskyL00 g0) x +
           (1 / choleskyL11 g0 x) * pderiv3 k (choleskyL11 g0) x +
           (1 / choleskyL22 g0 x) * pderiv3 k (choleskyL22 g0) x) := by
      have h0 : DifferentiableAt ℝ (choleskyL00 g0) x := by simpa [choleskyF] using hdiff_F 0 0 x
      have h1 : DifferentiableAt ℝ (choleskyL11 g0) x := by simpa [choleskyF] using hdiff_F 1 1 x
      have h2 : DifferentiableAt ℝ (choleskyL22 g0) x := by simpa [choleskyF] using hdiff_F 2 2 x
      unfold volForm3
      rw [pderiv3_mul k (h0.fun_mul h1) h2, pderiv3_mul k h0 h1]
      field_simp [hL00_ne, hL11_ne, hL22_ne]
    have hdiag_sum :
        (1 / choleskyL00 g0 x) * pderiv3 k (choleskyL00 g0) x +
        (1 / choleskyL11 g0 x) * pderiv3 k (choleskyL11 g0) x +
        (1 / choleskyL22 g0 x) * pderiv3 k (choleskyL22 g0) x =
          (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
            (g0 x)⁻¹ i j * pderiv3 k (fun y => g0 y i j) x := by
      let dF : Matrix (Fin 3) (Fin 3) ℝ :=
        Matrix.of fun i a => pderiv3 k (fun y => choleskyF g0 y i a) x
      let dg : Matrix (Fin 3) (Fin 3) ℝ :=
        Matrix.of fun i j => pderiv3 k (fun y => g0 y i j) x
      let M : Matrix (Fin 3) (Fin 3) ℝ := choleskyE g0 x * dF
      have hM_diag' : ∀ a : Fin 3,
          M a a = choleskyE g0 x a a * pderiv3 k (fun y => choleskyF g0 y a a) x := hM_diag
      have hm0 : M 0 0 = (1 / choleskyL00 g0 x) * pderiv3 k (choleskyL00 g0) x := by
        rw [hM_diag' 0]; simp [choleskyE, choleskyF]
      have hm1 : M 1 1 = (1 / choleskyL11 g0 x) * pderiv3 k (choleskyL11 g0) x := by
        rw [hM_diag' 1]; simp [choleskyE, choleskyF]
      have hm2 : M 2 2 = (1 / choleskyL22 g0 x) * pderiv3 k (choleskyL22 g0) x := by
        rw [hM_diag' 2]; simp [choleskyE, choleskyF]
      rw [← hm0, ← hm1, ← hm2]
      have htr : M 0 0 + M 1 1 + M 2 2 =
          (1 / 2 : ℝ) * ∑ a : Fin 3, (M + Mᵀ) a a := by
        simp [Fin.sum_univ_three, Matrix.add_apply, Matrix.transpose_apply]
        ring
      rw [htr, hMMT]
      congr 1
      calc (∑ a : Fin 3, (choleskyE g0 x * dg * (choleskyE g0 x)ᵀ) a a)
          = ∑ a : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
              choleskyE g0 x a i * dg i j * choleskyE g0 x a j := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
            ring
        _ = ∑ i : Fin 3, ∑ j : Fin 3,
              (∑ a : Fin 3, choleskyE g0 x a i * choleskyE g0 x a j) * dg i j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by ring
        _ = ∑ i : Fin 3, ∑ j : Fin 3, (g0 x)⁻¹ i j * pderiv3 k (fun y => g0 y i j) x := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            have hij := congrFun (congrFun hETE i) j
            simp only [Matrix.mul_apply, Matrix.transpose_apply] at hij
            rw [hij]; rfl
    have hchris_tr :
        (∑ m : Fin 3, christoffel3 g0 x m k m) =
          (1 / 2 : ℝ) * ∑ m : Fin 3, ∑ d : Fin 3,
            (g0 x)⁻¹ m d * pderiv3 k (fun y => g0 y m d) x := by
      have hinv_sym : ∀ m d : Fin 3, (g0 x)⁻¹ d m = (g0 x)⁻¹ m d := fun m d => by
        rw [← hETE]
        simp [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
      unfold christoffel3
      rw [← Finset.mul_sum]
      congr 1
      have hsplit :
          (∑ m : Fin 3, ∑ d : Fin 3, (g0 x)⁻¹ m d *
            (pderiv3 k (fun y => g0 y m d) x +
             pderiv3 m (fun y => g0 y k d) x -
             pderiv3 d (fun y => g0 y k m) x)) =
          (∑ m : Fin 3, ∑ d : Fin 3, (g0 x)⁻¹ m d * pderiv3 k (fun y => g0 y m d) x) +
          ((∑ m : Fin 3, ∑ d : Fin 3, (g0 x)⁻¹ m d * pderiv3 m (fun y => g0 y k d) x) -
           (∑ m : Fin 3, ∑ d : Fin 3, (g0 x)⁻¹ m d * pderiv3 d (fun y => g0 y k m) x)) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun d _ => by ring
      rw [hsplit]
      have hcancel :
          (∑ m : Fin 3, ∑ d : Fin 3, (g0 x)⁻¹ m d * pderiv3 m (fun y => g0 y k d) x) =
          (∑ m : Fin 3, ∑ d : Fin 3, (g0 x)⁻¹ m d * pderiv3 d (fun y => g0 y k m) x) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun m _ => ?_
        rw [hinv_sym m d]
      rw [hcancel, sub_self, add_zero]
    rw [hd_vol, hdiag_sum, hchris_tr]
  · -- 2. Pointwise first-derivative bounds on `choleskyF` and `choleskyE`
    intro k x B hB_ge1 hB_bd
    dsimp only
    let δ1 : ℝ := ∑ p : Fin 3, ∑ q : Fin 3, |pderiv3 k (fun y => g0 y p q) x|
    let dF : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i a => pderiv3 k (fun y => choleskyF g0 y i a) x
    let dE : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun a i => pderiv3 k (fun y => choleskyE g0 y a i) x
    let dg : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j => pderiv3 k (fun y => g0 y i j) x
    let M : Matrix (Fin 3) (Fin 3) ℝ := choleskyE g0 x * dF
    obtain ⟨hMMT, hM_upper, _⟩ := hM_sym k x
    have hMMT' : M + Mᵀ = choleskyE g0 x * dg * (choleskyE g0 x)ᵀ := hMMT
    have hM_up : ∀ a b : Fin 3, a.val < b.val → M a b = 0 := hM_upper
    have halg := cholesky_algebraic_identities (hpos x (Set.mem_univ x))
    have hFE := halg.2.2.2.2.2.2.1
    have hM_bd : ∀ a b : Fin 3, |M a b| ≤ B ^ 2 * δ1 := by
      intro a b
      have hS_bd : |(choleskyE g0 x * dg * (choleskyE g0 x)ᵀ) a b| ≤ B ^ 2 * δ1 := by
        have hexp : (choleskyE g0 x * dg * (choleskyE g0 x)ᵀ) a b =
            ∑ p : Fin 3, ∑ q : Fin 3, choleskyE g0 x a p * dg p q * choleskyE g0 x b q := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
          ring
        rw [hexp]
        calc |∑ p : Fin 3, ∑ q : Fin 3, choleskyE g0 x a p * dg p q * choleskyE g0 x b q|
            ≤ ∑ p : Fin 3, ∑ q : Fin 3, |choleskyE g0 x a p * dg p q * choleskyE g0 x b q| := by
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
              exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ p : Fin 3, ∑ q : Fin 3, B ^ 2 * |dg p q| := by
              refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
              rw [abs_mul, abs_mul]
              have hEp := (hB_bd p a).2.1
              have hEq := (hB_bd q b).2.1
              calc |choleskyE g0 x a p| * |dg p q| * |choleskyE g0 x b q|
                  = (|choleskyE g0 x a p| * |choleskyE g0 x b q|) * |dg p q| := by ring
                _ ≤ (B * B) * |dg p q| :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul hEp hEq (abs_nonneg _) (by linarith)) (abs_nonneg _)
                _ = B ^ 2 * |dg p q| := by ring
          _ = B ^ 2 * δ1 := by
              simp only [δ1, dg, Matrix.of_apply, ← Finset.mul_sum]
      by_cases hlt : a.val < b.val
      · rw [hM_up a b hlt, abs_zero]
        have hδ1_nn : 0 ≤ δ1 :=
          Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => abs_nonneg _
        positivity
      · by_cases heq : a = b
        · subst heq
          have h2 : 2 * M a a = (choleskyE g0 x * dg * (choleskyE g0 x)ᵀ) a a := by
            rw [← hMMT']; simp [Matrix.add_apply, Matrix.transpose_apply]; ring
          have habs2 : 2 * |M a a| = |(choleskyE g0 x * dg * (choleskyE g0 x)ᵀ) a a| := by
            rw [← h2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [abs_nonneg (M a a)]
        · have hgt : b.val < a.val := by
            have : a.val ≠ b.val := fun h => heq (Fin.ext h)
            omega
          have h1 : M a b = (choleskyE g0 x * dg * (choleskyE g0 x)ᵀ) a b := by
            rw [← hMMT']
            simp [Matrix.add_apply, Matrix.transpose_apply, hM_up b a hgt]
          rwa [h1]
    have hdF_eq : dF = choleskyF g0 x * M := by
      dsimp [M]; rw [← Matrix.mul_assoc, hFE, Matrix.one_mul]
    have hd_EF : dE * choleskyF g0 x + choleskyE g0 x * dF = 0 := by
      ext a b
      have hconst : (fun y : Vec3 => ∑ j : Fin 3, choleskyE g0 y a j * choleskyF g0 y j b) =
          fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) a b := by
        ext y
        have h := (cholesky_algebraic_identities (hpos y (Set.mem_univ y))).2.2.2.2.2.1
        simpa [Matrix.mul_apply] using congrFun (congrFun h a) b
      have h0 : pderiv3 k
          (fun y : Vec3 => ∑ j : Fin 3, choleskyE g0 y a j * choleskyF g0 y j b) x = 0 := by
        rw [hconst, pderiv3_const]
      rw [pderiv3_sum k Finset.univ (fun j _ => (hdiff_E a j x).fun_mul (hdiff_F j b x))] at h0
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply,
        ← Finset.sum_add_distrib]
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (pderiv3_mul k (hdiff_E a j x) (hdiff_F j b x)).symm
    have hdE_eq : dE = -(M * choleskyE g0 x) := by
      have h1 : dE * choleskyF g0 x = -M := by
        dsimp [M]
        exact eq_neg_of_add_eq_zero_left hd_EF
      calc dE = (dE * choleskyF g0 x) * choleskyE g0 x := by
            rw [Matrix.mul_assoc, hFE, Matrix.mul_one]
        _ = (-M) * choleskyE g0 x := by rw [h1]
        _ = -(M * choleskyE g0 x) := Matrix.neg_mul M (choleskyE g0 x)
    intro i a
    constructor
    · change |dF i a| ≤ 3 * B ^ 3 * δ1
      rw [hdF_eq, Matrix.mul_apply]
      calc |∑ b : Fin 3, choleskyF g0 x i b * M b a|
          ≤ ∑ b : Fin 3, |choleskyF g0 x i b| * |M b a| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun b _ => ?_)
            rw [abs_mul]
        _ ≤ ∑ _b : Fin 3, B * (B ^ 2 * δ1) :=
            Finset.sum_le_sum fun b _ =>
              mul_le_mul (hB_bd i b).1 (hM_bd b a) (abs_nonneg _) (by linarith)
        _ = 3 * B ^ 3 * δ1 := by simp; ring
    · change |dE a i| ≤ 3 * B ^ 3 * δ1
      rw [hdE_eq, Matrix.neg_apply, abs_neg, Matrix.mul_apply]
      calc |∑ b : Fin 3, M a b * choleskyE g0 x b i|
          ≤ ∑ b : Fin 3, |M a b| * |choleskyE g0 x b i| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun b _ => ?_)
            rw [abs_mul]
        _ ≤ ∑ _b : Fin 3, (B ^ 2 * δ1) * B := by
            have hδ1_nn : 0 ≤ δ1 :=
              Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => abs_nonneg _
            refine Finset.sum_le_sum fun b _ =>
              mul_le_mul (hM_bd a b) (hB_bd i b).2.1 (abs_nonneg _) (by positivity)
        _ = 3 * B ^ 3 * δ1 := by simp; ring
  · -- 3. Pointwise Christoffel bound
    intro x B hinv c a b
    let S_all : ℝ := ∑ k : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3, |pderiv3 k (fun y => g0 y p q) x|
    have hle_all : ∀ k p q : Fin 3, |pderiv3 k (fun y => g0 y p q) x| ≤ S_all := fun k p q => by
      calc |pderiv3 k (fun y => g0 y p q) x|
          ≤ ∑ r : Fin 3, |pderiv3 k (fun y => g0 y p r) x| :=
            Finset.single_le_sum
              (f := fun r : Fin 3 => |pderiv3 k (fun y => g0 y p r) x|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ q)
        _ ≤ ∑ s : Fin 3, ∑ r : Fin 3, |pderiv3 k (fun y => g0 y s r) x| :=
            Finset.single_le_sum
              (f := fun s : Fin 3 => ∑ r : Fin 3, |pderiv3 k (fun y => g0 y s r) x|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p)
        _ ≤ S_all :=
            Finset.single_le_sum
              (f := fun k' : Fin 3 => ∑ s : Fin 3, ∑ r : Fin 3, |pderiv3 k' (fun y => g0 y s r) x|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
              (Finset.mem_univ k)
    have hS_nn : 0 ≤ S_all :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hB_nn : 0 ≤ B := le_trans (abs_nonneg _) (hinv 0 0)
    unfold christoffel3
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsum_le :
        |∑ d : Fin 3, (g0 x)⁻¹ c d *
          (pderiv3 a (fun y => g0 y b d) x +
           pderiv3 b (fun y => g0 y a d) x -
           pderiv3 d (fun y => g0 y a b) x)| ≤ 9 * B * S_all := by
      calc |∑ d : Fin 3, (g0 x)⁻¹ c d *
              (pderiv3 a (fun y => g0 y b d) x +
               pderiv3 b (fun y => g0 y a d) x -
               pderiv3 d (fun y => g0 y a b) x)|
          ≤ ∑ d : Fin 3, |(g0 x)⁻¹ c d| *
              (|pderiv3 a (fun y => g0 y b d) x| +
               |pderiv3 b (fun y => g0 y a d) x| +
               |pderiv3 d (fun y => g0 y a b) x|) := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d _ => ?_)
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact le_trans (abs_sub _ _) (add_le_add_left (abs_add_le _ _) _)
        _ ≤ ∑ _d : Fin 3, B * (S_all + S_all + S_all) :=
            Finset.sum_le_sum fun d _ =>
              mul_le_mul (hinv c d)
                (add_le_add (add_le_add (hle_all a b d) (hle_all b a d)) (hle_all d a b))
                (by positivity) hB_nn
        _ = 9 * B * S_all := by simp; ring
    change (1 / 2 : ℝ) * _ ≤ (9 / 2 : ℝ) * B * S_all
    linarith

/-! ### 4. Levi-Civita spin connection `spinConn3`, curvature `2`-form `spinCurv3`, and `L^p` bounds -/

/-- 3D Riemannian `(1, 3)` curvature tensor `R^r_{imj}(x)` of `g₀` in Cartesian coordinates
(whose contraction `∑_m R^m_{imj}(x)` equals `ricci3 g₀ x i j`). -/
def riemann3 (g0 : Sym2Field3) (x : Vec3) (r i m j : Fin 3) : ℝ :=
  (pderiv3 m (fun y => christoffel3 g0 y r j i) x -
   pderiv3 j (fun y => christoffel3 g0 y r m i) x) +
  ∑ l : Fin 3,
    (christoffel3 g0 x r m l * christoffel3 g0 x l j i -
     christoffel3 g0 x r j l * christoffel3 g0 x l m i)

/-- Levi-Civita spin-connection coefficients `ω_{jab}(x) = g₀(e_a, ∇_{∂_j} e_b)(x)` of the
Cholesky orthonormal frame `choleskyE g₀`. -/
def spinConn3 (g0 : Sym2Field3) (x : Vec3) (j a b : Fin 3) : ℝ :=
  ∑ k : Fin 3, choleskyF g0 x k a *
    (pderiv3 j (fun y => choleskyE g0 y b k) x +
     ∑ m : Fin 3, christoffel3 g0 x k j m * choleskyE g0 x b m)

/-- Spin-connection curvature `2`-form `Ω_{mjab}(x) = ∂_m ω_{jab} - ∂_j ω_{mab} + [ω_m, ω_j]_{ab}`. -/
def spinCurv3 (g0 : Sym2Field3) (x : Vec3) (m j a b : Fin 3) : ℝ :=
  (pderiv3 m (fun y => spinConn3 g0 y j a b) x -
   pderiv3 j (fun y => spinConn3 g0 y m a b) x) +
  ∑ c : Fin 3,
    (spinConn3 g0 x m a c * spinConn3 g0 x j c b -
     spinConn3 g0 x j a c * spinConn3 g0 x m c b)

lemma christoffel3_symm {g0 : Sym2Field3} (hsym : ∀ y : Vec3, (g0 y).IsSymm)
    (x : Vec3) (c a b : Fin 3) :
    christoffel3 g0 x c a b = christoffel3 g0 x c b a := by
  have hba : (fun y : Vec3 => g0 y b a) = fun y : Vec3 => g0 y a b := by
    ext y
    simpa [Matrix.transpose_apply] using congrFun (congrFun (hsym y) a) b
  unfold christoffel3
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hba]
  ring

lemma ricci3_eq_sum_riemann3 {g0 : Sym2Field3} (hsym : ∀ y : Vec3, (g0 y).IsSymm)
    (x : Vec3) (i j : Fin 3) :
    ricci3 g0 x i j = ∑ m : Fin 3, riemann3 g0 x m i m j := by
  unfold ricci3 riemann3
  rw [Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun m _ => ?_
    have h1 : (fun y => christoffel3 g0 y m j i) = fun y => christoffel3 g0 y m i j := by
      ext y; exact christoffel3_symm hsym y m j i
    have h2 : (fun y => christoffel3 g0 y m m i) = fun y => christoffel3 g0 y m i m := by
      ext y; exact christoffel3_symm hsym y m m i
    rw [h1, h2]
  · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
    rw [christoffel3_symm hsym x l j i, christoffel3_symm hsym x l m i]

/-- Metric compatibility `∂_j g_{ik} = ∑_l g_{il} Γ^l_{jk} + ∑_l g_{lk} Γ^l_{ji}` of `christoffel3`. -/
lemma pderiv3_metric_eq_christoffel3 {g0 : Sym2Field3}
    (hpos : IsRiemannianMetric3 g0 Set.univ) (x : Vec3) (j i k : Fin 3) :
    pderiv3 j (fun y => g0 y i k) x =
      (∑ l : Fin 3, g0 x i l * christoffel3 g0 x l j k) +
      (∑ l : Fin 3, g0 x l k * christoffel3 g0 x l j i) := by
  have hsym : ∀ y : Vec3, (g0 y).IsSymm := fun y =>
    Matrix.isHermitian_iff_isSymm.mp (hpos y (Set.mem_univ y)).isHermitian
  have halg := cholesky_algebraic_identities (hpos x (Set.mem_univ x))
  have hFFT := halg.2.2.2.2.1
  have hEF := halg.2.2.2.2.2.1
  have hFE := halg.2.2.2.2.2.2.1
  have hETE := halg.2.2.2.2.2.2.2.2.1
  have hginv : g0 x * (g0 x)⁻¹ = 1 := by
    rw [← hETE, ← hFFT]
    calc choleskyF g0 x * (choleskyF g0 x)ᵀ * ((choleskyE g0 x)ᵀ * choleskyE g0 x)
        = choleskyF g0 x * ((choleskyE g0 x * choleskyF g0 x)ᵀ * choleskyE g0 x) := by
          rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = 1 := by rw [hEF, Matrix.transpose_one, Matrix.one_mul, hFE]
  have hlower : ∀ p a b : Fin 3,
      (∑ l : Fin 3, g0 x p l * christoffel3 g0 x l a b) =
        (1 / 2 : ℝ) *
          (pderiv3 a (fun y => g0 y b p) x +
           pderiv3 b (fun y => g0 y a p) x -
           pderiv3 p (fun y => g0 y a b) x) := by
    intro p a b
    unfold christoffel3
    calc (∑ l : Fin 3, g0 x p l * ((1 / 2 : ℝ) * ∑ d : Fin 3, (g0 x)⁻¹ l d *
            (pderiv3 a (fun y => g0 y b d) x +
             pderiv3 b (fun y => g0 y a d) x -
             pderiv3 d (fun y => g0 y a b) x)))
        = (1 / 2 : ℝ) * ∑ d : Fin 3, (∑ l : Fin 3, g0 x p l * (g0 x)⁻¹ l d) *
            (pderiv3 a (fun y => g0 y b d) x +
             pderiv3 b (fun y => g0 y a d) x -
             pderiv3 d (fun y => g0 y a b) x) := by
          simp only [Fin.sum_univ_three]
          ring
      _ = (1 / 2 : ℝ) *
            (pderiv3 a (fun y => g0 y b p) x +
             pderiv3 b (fun y => g0 y a p) x -
             pderiv3 p (fun y => g0 y a b) x) := by
          congr 1
          have hdelta : ∀ d : Fin 3,
              (∑ l : Fin 3, g0 x p l * (g0 x)⁻¹ l d) = if p = d then 1 else 0 := fun d => by
            have h := congrFun (congrFun hginv p) d
            simpa [Matrix.mul_apply, Matrix.one_apply] using h
          simp_rw [hdelta]
          simp
  have hsym_lk : ∀ l : Fin 3, g0 x l k = g0 x k l := fun l => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (hsym x) k) l
  simp_rw [hsym_lk]
  rw [hlower i j k, hlower k j i]
  have hsym_fn : ∀ p q : Fin 3, (fun y : Vec3 => g0 y q p) = fun y : Vec3 => g0 y p q :=
    fun p q => by
      ext y; simpa [Matrix.transpose_apply] using congrFun (congrFun (hsym y) p) q
  rw [hsym_fn i k]
  ring

/-- Complete `C²` spin-connection and curvature identity suite for `spinConn3` and `spinCurv3`:
`C²` smoothness, skew-symmetry `ω_{jab} = -ω_{jba}`, frame and coframe covariant transport,
pointwise first-derivative bound, and exact Riemann and scalar curvature identities. -/
theorem spinConn3_and_curv3_identities
    {g0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hpos : IsRiemannianMetric3 g0 Set.univ) :
    (∀ j a b : Fin 3, ContDiff ℝ 2 (fun x => spinConn3 g0 x j a b)) ∧
    (∀ (x : Vec3) (j a b : Fin 3), spinConn3 g0 x j a b = -spinConn3 g0 x j b a) ∧
    (∀ (x : Vec3) (j b i : Fin 3),
      pderiv3 j (fun y => choleskyE g0 y b i) x +
        ∑ m : Fin 3, christoffel3 g0 x i j m * choleskyE g0 x b m =
      ∑ a : Fin 3, spinConn3 g0 x j a b * choleskyE g0 x a i) ∧
    (∀ (x : Vec3) (j i a : Fin 3),
      pderiv3 j (fun y => choleskyF g0 y i a) x -
        ∑ m : Fin 3, christoffel3 g0 x m j i * choleskyF g0 x m a =
      -∑ b : Fin 3, choleskyF g0 x i b * spinConn3 g0 x j a b) ∧
    (∀ (x : Vec3) (B : ℝ),
      1 ≤ B →
      (∀ i a : Fin 3,
        |choleskyF g0 x i a| ≤ B ∧ |choleskyE g0 x a i| ≤ B ∧ |(g0 x)⁻¹ i a| ≤ B) →
      ∀ j a b : Fin 3,
        |spinConn3 g0 x j a b| ≤
          50 * B ^ 4 *
            ∑ k : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3, |pderiv3 k (fun y => g0 y p q) x|) ∧
    (∀ (x : Vec3) (m j a b : Fin 3),
      spinCurv3 g0 x m j a b =
        ∑ r : Fin 3, ∑ i : Fin 3,
          choleskyF g0 x r a * riemann3 g0 x r i m j * choleskyE g0 x b i) ∧
    (∀ (x : Vec3) (r i m j : Fin 3),
      riemann3 g0 x r i m j =
        ∑ a : Fin 3, ∑ b : Fin 3,
          choleskyE g0 x a r * spinCurv3 g0 x m j a b * choleskyF g0 x i b) ∧
    (∀ x : Vec3,
      (∑ m : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        choleskyE g0 x a m * choleskyE g0 x b j * spinCurv3 g0 x m j a b) =
        scalarCurvature3 g0 x) := by
  obtain ⟨hc_F, hc_E, _, _, hc_chris⟩ := contDiff_cholesky_all hg_smooth hpos
  have hsym : ∀ y : Vec3, (g0 y).IsSymm := fun y =>
    Matrix.isHermitian_iff_isSymm.mp (hpos y (Set.mem_univ y)).isHermitian
  -- 1. `ContDiff ℝ 2` of `spinConn3`
  have hc_omega : ∀ j a b : Fin 3, ContDiff ℝ 2 (fun x => spinConn3 g0 x j a b) := by
    intro j a b
    unfold spinConn3
    refine ContDiff.sum fun k _ => ((hc_F k a).of_le (by norm_num)).mul ?_
    refine (contDiff_pderiv3 j (hc_E b k)).add ?_
    exact ContDiff.sum fun m _ => (hc_chris k j m).mul ((hc_E b m).of_le (by norm_num))
  -- 2. Skew-symmetry `spinConn3 g0 x j a b = -spinConn3 g0 x j b a`
  have hF_eq_gE : ∀ (y : Vec3) (k a : Fin 3),
      choleskyF g0 y k a = ∑ i : Fin 3, g0 y i k * choleskyE g0 y a i := by
    intro y k a
    have halg := cholesky_algebraic_identities (hpos y (Set.mem_univ y))
    have hFFT := halg.2.2.2.2.1
    have hEF := halg.2.2.2.2.2.1
    have hmat : g0 y * (choleskyE g0 y)ᵀ = choleskyF g0 y := by
      rw [← hFFT, Matrix.mul_assoc, ← Matrix.transpose_mul, hEF, Matrix.transpose_one,
        Matrix.mul_one]
    have h := congrFun (congrFun hmat k) a
    have hsym_y : ∀ i : Fin 3, g0 y k i = g0 y i k := fun i => by
      simpa [Matrix.transpose_apply] using congrFun (congrFun (hsym y) i) k
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => by rw [hsym_y i]
  have homega_antisymm : ∀ (x : Vec3) (j a b : Fin 3),
      spinConn3 g0 x j a b = -spinConn3 g0 x j b a := by
    intro x j a b
    suffices hsum : spinConn3 g0 x j a b + spinConn3 g0 x j b a = 0 by linarith
    have hdiff_E : ∀ c i : Fin 3, DifferentiableAt ℝ (fun y => choleskyE g0 y c i) x :=
      fun c i => (hc_E c i).differentiable (by norm_num) x
    have hdiff_g : ∀ i k : Fin 3, DifferentiableAt ℝ (fun y => g0 y i k) x :=
      fun i k => (hg_smooth i k).differentiable (by norm_num) x
    have hortho_const :
        (fun y : Vec3 => ∑ i : Fin 3, ∑ k : Fin 3,
          choleskyE g0 y a i * g0 y i k * choleskyE g0 y b k) =
        fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) a b := by
      ext y
      have hEgET := (cholesky_algebraic_identities (hpos y (Set.mem_univ y))).2.2.2.2.2.2.2.1
      have h := congrFun (congrFun hEgET a) b
      rw [← h]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
      ring
    have hd0 : pderiv3 j
        (fun y : Vec3 => ∑ i : Fin 3, ∑ k : Fin 3,
          choleskyE g0 y a i * g0 y i k * choleskyE g0 y b k) x = 0 := by
      rw [hortho_const, pderiv3_const]
    rw [pderiv3_sum j Finset.univ (fun i _ => DifferentiableAt.fun_sum fun k _ =>
        ((hdiff_E a i).fun_mul (hdiff_g i k)).fun_mul (hdiff_E b k))] at hd0
    have hd_expand :
        (∑ i : Fin 3, pderiv3 j
          (fun y => ∑ k : Fin 3, choleskyE g0 y a i * g0 y i k * choleskyE g0 y b k) x) =
        ∑ i : Fin 3, ∑ k : Fin 3,
          (pderiv3 j (fun y => choleskyE g0 y a i) x * g0 x i k * choleskyE g0 x b k +
           choleskyE g0 x a i * pderiv3 j (fun y => g0 y i k) x * choleskyE g0 x b k +
           choleskyE g0 x a i * g0 x i k * pderiv3 j (fun y => choleskyE g0 y b k) x) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pderiv3_sum j Finset.univ (fun k _ =>
        ((hdiff_E a i).fun_mul (hdiff_g i k)).fun_mul (hdiff_E b k))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pderiv3_mul j ((hdiff_E a i).fun_mul (hdiff_g i k)) (hdiff_E b k),
        pderiv3_mul j (hdiff_E a i) (hdiff_g i k)]
      ring
    rw [hd_expand] at hd0
    -- Rewrite `spinConn3 g0 x j a b + spinConn3 g0 x j b a` to match `hd0`
    unfold spinConn3
    simp_rw [hF_eq_gE x]
    have hmatch :
        (∑ k : Fin 3, (∑ i : Fin 3, g0 x i k * choleskyE g0 x a i) *
          (pderiv3 j (fun y => choleskyE g0 y b k) x +
            ∑ m : Fin 3, christoffel3 g0 x k j m * choleskyE g0 x b m)) +
        (∑ k : Fin 3, (∑ i : Fin 3, g0 x i k * choleskyE g0 x b i) *
          (pderiv3 j (fun y => choleskyE g0 y a k) x +
            ∑ m : Fin 3, christoffel3 g0 x k j m * choleskyE g0 x a m)) =
        ∑ i : Fin 3, ∑ k : Fin 3,
          (pderiv3 j (fun y => choleskyE g0 y a i) x * g0 x i k * choleskyE g0 x b k +
           choleskyE g0 x a i * pderiv3 j (fun y => g0 y i k) x * choleskyE g0 x b k +
           choleskyE g0 x a i * g0 x i k * pderiv3 j (fun y => choleskyE g0 y b k) x) := by
      simp_rw [pderiv3_metric_eq_christoffel3 hpos x j]
      have hsym_x : ∀ p q : Fin 3, g0 x q p = g0 x p q := fun p q => by
        simpa [Matrix.transpose_apply] using congrFun (congrFun (hsym x) p) q
      simp only [Fin.sum_univ_three]
      simp only [hsym_x 1 0, hsym_x 2 0, hsym_x 2 1]
      ring
    rw [hmatch, hd0]
  -- 3. Frame transport `∂_j E_{bi} + ∑_m Γ^i_{jm} E_{bm} = ∑_a ω_{jab} E_{ai}`
  have hdE_transport : ∀ (x : Vec3) (j b i : Fin 3),
      pderiv3 j (fun y => choleskyE g0 y b i) x +
        ∑ m : Fin 3, christoffel3 g0 x i j m * choleskyE g0 x b m =
      ∑ a : Fin 3, spinConn3 g0 x j a b * choleskyE g0 x a i := by
    intro x j b i
    have hFE := (cholesky_algebraic_identities (hpos x (Set.mem_univ x))).2.2.2.2.2.2.1
    unfold spinConn3
    calc pderiv3 j (fun y => choleskyE g0 y b i) x +
            ∑ m : Fin 3, christoffel3 g0 x i j m * choleskyE g0 x b m
        = ∑ k : Fin 3, (if k = i then (1 : ℝ) else 0) *
            (pderiv3 j (fun y => choleskyE g0 y b k) x +
             ∑ m : Fin 3, christoffel3 g0 x k j m * choleskyE g0 x b m) := by
          simp
      _ = ∑ k : Fin 3, (∑ a : Fin 3, choleskyF g0 x k a * choleskyE g0 x a i) *
            (pderiv3 j (fun y => choleskyE g0 y b k) x +
             ∑ m : Fin 3, christoffel3 g0 x k j m * choleskyE g0 x b m) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have h := congrFun (congrFun hFE k) i
          simp only [Matrix.mul_apply, Matrix.one_apply] at h
          rw [h]
      _ = ∑ a : Fin 3,
            (∑ k : Fin 3, choleskyF g0 x k a *
              (pderiv3 j (fun y => choleskyE g0 y b k) x +
               ∑ m : Fin 3, christoffel3 g0 x k j m * choleskyE g0 x b m)) *
            choleskyE g0 x a i := by
          simp only [Fin.sum_univ_three]
          ring
  -- 4. Coframe transport `∂_j F_{ia} - ∑_m Γ^m_{ji} F_{ma} = -∑_b F_{ib} ω_{jab}`
  have hdF_transport : ∀ (x : Vec3) (j i a : Fin 3),
      pderiv3 j (fun y => choleskyF g0 y i a) x -
        ∑ m : Fin 3, christoffel3 g0 x m j i * choleskyF g0 x m a =
      -∑ b : Fin 3, choleskyF g0 x i b * spinConn3 g0 x j a b := by
    intro x j i a
    have hdiff_F : ∀ p q : Fin 3, DifferentiableAt ℝ (fun y => choleskyF g0 y p q) x :=
      fun p q => (hc_F p q).differentiable (by norm_num) x
    have hdiff_E : ∀ p q : Fin 3, DifferentiableAt ℝ (fun y => choleskyE g0 y p q) x :=
      fun p q => (hc_E p q).differentiable (by norm_num) x
    have hEF := (cholesky_algebraic_identities (hpos x (Set.mem_univ x))).2.2.2.2.2.1
    have hd_FE : ∀ l : Fin 3,
        (∑ c : Fin 3, pderiv3 j (fun y => choleskyF g0 y i c) x * choleskyE g0 x c l) =
          -∑ c : Fin 3, choleskyF g0 x i c * pderiv3 j (fun y => choleskyE g0 y c l) x := by
      intro l
      have hconst : (fun y : Vec3 => ∑ c : Fin 3, choleskyF g0 y i c * choleskyE g0 y c l) =
          fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) i l := by
        ext y
        have h := (cholesky_algebraic_identities (hpos y (Set.mem_univ y))).2.2.2.2.2.2.1
        simpa [Matrix.mul_apply] using congrFun (congrFun h i) l
      have h0 : pderiv3 j
          (fun y : Vec3 => ∑ c : Fin 3, choleskyF g0 y i c * choleskyE g0 y c l) x = 0 := by
        rw [hconst, pderiv3_const]
      rw [pderiv3_sum j Finset.univ (fun c _ => (hdiff_F i c).fun_mul (hdiff_E c l))] at h0
      have hsplit :
          (∑ c : Fin 3, pderiv3 j (fun y => choleskyF g0 y i c * choleskyE g0 y c l) x) =
            (∑ c : Fin 3, pderiv3 j (fun y => choleskyF g0 y i c) x * choleskyE g0 x c l) +
            (∑ c : Fin 3, choleskyF g0 x i c * pderiv3 j (fun y => choleskyE g0 y c l) x) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => pderiv3_mul j (hdiff_F i c) (hdiff_E c l)
      rw [hsplit] at h0
      linarith
    have hdF_ia : pderiv3 j (fun y => choleskyF g0 y i a) x =
        ∑ l : Fin 3,
          (∑ c : Fin 3, pderiv3 j (fun y => choleskyF g0 y i c) x * choleskyE g0 x c l) *
          choleskyF g0 x l a := by
      calc pderiv3 j (fun y => choleskyF g0 y i a) x
          = ∑ c : Fin 3, pderiv3 j (fun y => choleskyF g0 y i c) x *
              (if c = a then (1 : ℝ) else 0) := by simp
        _ = ∑ c : Fin 3, pderiv3 j (fun y => choleskyF g0 y i c) x *
              (∑ l : Fin 3, choleskyE g0 x c l * choleskyF g0 x l a) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            have h := congrFun (congrFun hEF c) a
            simp only [Matrix.mul_apply, Matrix.one_apply] at h
            rw [h]
        _ = _ := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ =>
              Finset.sum_congr rfl fun c _ => by ring
    rw [hdF_ia]
    simp_rw [hd_FE]
    have hdE_sub : ∀ c l : Fin 3,
        pderiv3 j (fun y => choleskyE g0 y c l) x =
          (∑ d : Fin 3, spinConn3 g0 x j d c * choleskyE g0 x d l) -
          (∑ m : Fin 3, christoffel3 g0 x l j m * choleskyE g0 x c m) := fun c l =>
      eq_sub_of_add_eq (hdE_transport x j c l)
    simp_rw [hdE_sub]
    have hFE := (cholesky_algebraic_identities (hpos x (Set.mem_univ x))).2.2.2.2.2.2.1
    have hdelta_EF : ∀ d : Fin 3,
        (∑ l : Fin 3, choleskyE g0 x d l * choleskyF g0 x l a) = if d = a then 1 else 0 := fun d => by
      have h := congrFun (congrFun hEF d) a
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    have hdelta_FE : ∀ m : Fin 3,
        (∑ c : Fin 3, choleskyF g0 x i c * choleskyE g0 x c m) = if i = m then 1 else 0 := fun m => by
      have h := congrFun (congrFun hFE i) m
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    -- Simplify using `E * F = 1`, `F * E = 1`, and `ω_{jac} = -ω_{jca}`
    have hcalc :
        (∑ l : Fin 3,
          (-∑ c : Fin 3, choleskyF g0 x i c *
            ((∑ d : Fin 3, spinConn3 g0 x j d c * choleskyE g0 x d l) -
             (∑ m : Fin 3, christoffel3 g0 x l j m * choleskyE g0 x c m))) *
          choleskyF g0 x l a) =
        (-∑ c : Fin 3, choleskyF g0 x i c * spinConn3 g0 x j a c) +
        (∑ l : Fin 3, christoffel3 g0 x l j i * choleskyF g0 x l a) := by
      have h1 :
          (∑ l : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
            choleskyF g0 x i c * spinConn3 g0 x j d c * choleskyE g0 x d l * choleskyF g0 x l a) =
          ∑ c : Fin 3, choleskyF g0 x i c * spinConn3 g0 x j a c := by
        calc (∑ l : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
                choleskyF g0 x i c * spinConn3 g0 x j d c * choleskyE g0 x d l * choleskyF g0 x l a)
            = ∑ c : Fin 3, ∑ d : Fin 3,
                (choleskyF g0 x i c * spinConn3 g0 x j d c) *
                (∑ l : Fin 3, choleskyE g0 x d l * choleskyF g0 x l a) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by ring
          _ = ∑ c : Fin 3, choleskyF g0 x i c * spinConn3 g0 x j a c := by
              simp_rw [hdelta_EF]; simp
      have h2 :
          (∑ l : Fin 3, ∑ c : Fin 3, ∑ m : Fin 3,
            choleskyF g0 x i c * christoffel3 g0 x l j m * choleskyE g0 x c m * choleskyF g0 x l a) =
          ∑ l : Fin 3, christoffel3 g0 x l j i * choleskyF g0 x l a := by
        calc (∑ l : Fin 3, ∑ c : Fin 3, ∑ m : Fin 3,
                choleskyF g0 x i c * christoffel3 g0 x l j m * choleskyE g0 x c m *
                  choleskyF g0 x l a)
            = ∑ l : Fin 3, ∑ m : Fin 3,
                (christoffel3 g0 x l j m * choleskyF g0 x l a) *
                (∑ c : Fin 3, choleskyF g0 x i c * choleskyE g0 x c m) := by
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => by ring
          _ = ∑ l : Fin 3, christoffel3 g0 x l j i * choleskyF g0 x l a := by
              simp_rw [hdelta_FE]; simp
      rw [← h1, ← h2]
      simp only [Fin.sum_univ_three]
      ring
    rw [hcalc]
    linarith
  -- 5. Pointwise bound on `spinConn3`
  have homega_bd : ∀ (x : Vec3) (B : ℝ),
      1 ≤ B →
      (∀ i a : Fin 3,
        |choleskyF g0 x i a| ≤ B ∧ |choleskyE g0 x a i| ≤ B ∧ |(g0 x)⁻¹ i a| ≤ B) →
      ∀ j a b : Fin 3,
        |spinConn3 g0 x j a b| ≤
          50 * B ^ 4 *
            ∑ k : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3, |pderiv3 k (fun y => g0 y p q) x| := by
    intro x B hB1 hB_all j a b
    obtain ⟨_, hdFE_bd, hchris_bd⟩ := cholesky_pderiv3_identities_and_bounds hg_smooth hpos
    let S_all : ℝ := ∑ k : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3, |pderiv3 k (fun y => g0 y p q) x|
    have hS_nn : 0 ≤ S_all :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hdEj_le : ∀ k : Fin 3,
        |pderiv3 j (fun y => choleskyE g0 y b k) x| ≤ 3 * B ^ 3 * S_all := fun k => by
      have h1 := (hdFE_bd j x B hB1 hB_all k b).2
      have hle : (∑ p : Fin 3, ∑ q : Fin 3, |pderiv3 j (fun y => g0 y p q) x|) ≤ S_all :=
        Finset.single_le_sum
          (f := fun k' : Fin 3 => ∑ p : Fin 3, ∑ q : Fin 3, |pderiv3 k' (fun y => g0 y p q) x|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.mem_univ j)
      exact le_trans h1 (mul_le_mul_of_nonneg_left hle (by positivity))
    have hΓ_le : ∀ k m : Fin 3, |christoffel3 g0 x k j m| ≤ (9 / 2 : ℝ) * B * S_all :=
      fun k m => hchris_bd x B (fun p q => (hB_all p q).2.2) k j m
    unfold spinConn3
    calc |∑ k : Fin 3, choleskyF g0 x k a *
            (pderiv3 j (fun y => choleskyE g0 y b k) x +
             ∑ m : Fin 3, christoffel3 g0 x k j m * choleskyE g0 x b m)|
        ≤ ∑ k : Fin 3, |choleskyF g0 x k a| *
            (|pderiv3 j (fun y => choleskyE g0 y b k) x| +
             ∑ m : Fin 3, |christoffel3 g0 x k j m| * |choleskyE g0 x b m|) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left (le_trans (abs_add_le _ _) (add_le_add_right ?_ _))
            (abs_nonneg _)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m _ => ?_)
          rw [abs_mul]
      _ ≤ ∑ _k : Fin 3, B * (3 * B ^ 3 * S_all + ∑ _m : Fin 3, ((9 / 2 : ℝ) * B * S_all) * B) := by
          refine Finset.sum_le_sum fun k _ =>
            mul_le_mul (hB_all k a).1
              (add_le_add (hdEj_le k) (Finset.sum_le_sum fun m _ =>
                mul_le_mul (hΓ_le k m) (hB_all m b).2.1 (abs_nonneg _) (by positivity)))
              (by positivity) (by linarith)
      _ ≤ 50 * B ^ 4 * S_all := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat]
          have hB3_le : B ^ 3 ≤ B ^ 4 := by
            calc B ^ 3 = 1 * B ^ 3 := (one_mul _).symm
              _ ≤ B * B ^ 3 := mul_le_mul_of_nonneg_right hB1 (by positivity)
              _ = B ^ 4 := by ring
          have h1 : 3 * (B * (3 * B ^ 3 * S_all + 3 * (9 / 2 * B * S_all * B))) =
              9 * (B ^ 4 * S_all) + (81 / 2 : ℝ) * (B ^ 3 * S_all) := by ring
          have h2 : B ^ 3 * S_all ≤ B ^ 4 * S_all :=
            mul_le_mul_of_nonneg_right hB3_le hS_nn
          have hX_nn : 0 ≤ B ^ 4 * S_all := mul_nonneg (by positivity) hS_nn
          have h3 : 50 * B ^ 4 * S_all = 50 * (B ^ 4 * S_all) := by ring
          rw [h1, h3]
          linarith
  -- 6. Curvature 2-form identity `spinCurv3 = Fᵀ * riemann3 * E`
  have hcurv_eq : ∀ (x : Vec3) (m j a b : Fin 3),
      spinCurv3 g0 x m j a b =
        ∑ r : Fin 3, ∑ i : Fin 3,
          choleskyF g0 x r a * riemann3 g0 x r i m j * choleskyE g0 x b i := by
    intro x m j a b
    have hdiff_E : ∀ c r : Fin 3, DifferentiableAt ℝ (fun y => choleskyE g0 y c r) x :=
      fun c r => (hc_E c r).differentiable (by norm_num) x
    have hdiff_dE : ∀ k c r : Fin 3,
        DifferentiableAt ℝ (pderiv3 k (fun y => choleskyE g0 y c r)) x :=
      fun k c r => (contDiff_pderiv3 k (hc_E c r)).differentiable (by norm_num) x
    have hdiff_Γ : ∀ r k i : Fin 3, DifferentiableAt ℝ (fun y => christoffel3 g0 y r k i) x :=
      fun r k i => (hc_chris r k i).differentiable (by norm_num) x
    have hdiff_ω : ∀ k c d : Fin 3, DifferentiableAt ℝ (fun y => spinConn3 g0 y k c d) x :=
      fun k c d => (hc_omega k c d).differentiable (by norm_num) x
    -- Differentiate `(∇_j E_b)^r = ∑_c ω_{jcb} E_{cr}` with `∂_m` and subtract `(m ↔ j)`
    have hcomm_r : ∀ r : Fin 3,
        (∑ i : Fin 3, riemann3 g0 x r i m j * choleskyE g0 x b i) =
        ∑ c : Fin 3, spinCurv3 g0 x m j c b * choleskyE g0 x c r := by
      intro r
      have hfn : ∀ k : Fin 3,
          (fun y : Vec3 => pderiv3 k (fun z => choleskyE g0 z b r) y +
            ∑ i : Fin 3, christoffel3 g0 y r k i * choleskyE g0 y b i) =
          (fun y : Vec3 => ∑ c : Fin 3, spinConn3 g0 y k c b * choleskyE g0 y c r) := by
        intro k; ext y; exact hdE_transport y k b r
      have hdm := congrArg (fun fn => pderiv3 m fn x) (hfn j)
      have hdj := congrArg (fun fn => pderiv3 j fn x) (hfn m)
      rw [pderiv3_add m (hdiff_dE j b r)
            (DifferentiableAt.fun_sum fun i _ => (hdiff_Γ r j i).fun_mul (hdiff_E b i)),
          pderiv3_sum m Finset.univ (fun i _ => (hdiff_Γ r j i).fun_mul (hdiff_E b i)),
          pderiv3_sum m Finset.univ (fun c _ => (hdiff_ω j c b).fun_mul (hdiff_E c r))] at hdm
      rw [pderiv3_add j (hdiff_dE m b r)
            (DifferentiableAt.fun_sum fun i _ => (hdiff_Γ r m i).fun_mul (hdiff_E b i)),
          pderiv3_sum j Finset.univ (fun i _ => (hdiff_Γ r m i).fun_mul (hdiff_E b i)),
          pderiv3_sum j Finset.univ (fun c _ => (hdiff_ω m c b).fun_mul (hdiff_E c r))] at hdj
      have hL_m :
          (∑ i : Fin 3, pderiv3 m (fun y => christoffel3 g0 y r j i * choleskyE g0 y b i) x) =
            ∑ i : Fin 3,
              (pderiv3 m (fun y => christoffel3 g0 y r j i) x * choleskyE g0 x b i +
               christoffel3 g0 x r j i * pderiv3 m (fun y => choleskyE g0 y b i) x) :=
        Finset.sum_congr rfl fun i _ => pderiv3_mul m (hdiff_Γ r j i) (hdiff_E b i)
      have hR_m :
          (∑ c : Fin 3, pderiv3 m (fun y => spinConn3 g0 y j c b * choleskyE g0 y c r) x) =
            ∑ c : Fin 3,
              (pderiv3 m (fun y => spinConn3 g0 y j c b) x * choleskyE g0 x c r +
               spinConn3 g0 x j c b * pderiv3 m (fun y => choleskyE g0 y c r) x) :=
        Finset.sum_congr rfl fun c _ => pderiv3_mul m (hdiff_ω j c b) (hdiff_E c r)
      have hL_j :
          (∑ i : Fin 3, pderiv3 j (fun y => christoffel3 g0 y r m i * choleskyE g0 y b i) x) =
            ∑ i : Fin 3,
              (pderiv3 j (fun y => christoffel3 g0 y r m i) x * choleskyE g0 x b i +
               christoffel3 g0 x r m i * pderiv3 j (fun y => choleskyE g0 y b i) x) :=
        Finset.sum_congr rfl fun i _ => pderiv3_mul j (hdiff_Γ r m i) (hdiff_E b i)
      have hR_j :
          (∑ c : Fin 3, pderiv3 j (fun y => spinConn3 g0 y m c b * choleskyE g0 y c r) x) =
            ∑ c : Fin 3,
              (pderiv3 j (fun y => spinConn3 g0 y m c b) x * choleskyE g0 x c r +
               spinConn3 g0 x m c b * pderiv3 j (fun y => choleskyE g0 y c r) x) :=
        Finset.sum_congr rfl fun c _ => pderiv3_mul j (hdiff_ω m c b) (hdiff_E c r)
      rw [hL_m, hR_m] at hdm
      rw [hL_j, hR_j] at hdj
      have hschwarz :
          pderiv3 m (pderiv3 j (fun z => choleskyE g0 z b r)) x =
            pderiv3 j (pderiv3 m (fun z => choleskyE g0 z b r)) x :=
        pderiv3_comm m j ((hc_E b r).of_le (by norm_num)) x
      have hdE_sub : ∀ k d s : Fin 3,
          pderiv3 k (fun y => choleskyE g0 y d s) x =
            (∑ a' : Fin 3, spinConn3 g0 x k a' d * choleskyE g0 x a' s) -
            (∑ l : Fin 3, christoffel3 g0 x s k l * choleskyE g0 x d l) :=
        fun k d s => eq_sub_of_add_eq (hdE_transport x k d s)
      -- Add `∑ l, Γ^r_{ml} (∇_j E_b)^l - ∑ l, Γ^r_{jl} (∇_m E_b)^l` via `hdE_sub`
      have hsub := congrArg₂ (· - ·) hdm hdj
      rw [hschwarz] at hsub
      simp_rw [hdE_sub] at hsub
      unfold riemann3 spinCurv3
      simp only [Fin.sum_univ_three] at hsub ⊢
      linarith
    have hEF := (cholesky_algebraic_identities (hpos x (Set.mem_univ x))).2.2.2.2.2.1
    have hdelta : ∀ c : Fin 3,
        (∑ r : Fin 3, choleskyF g0 x r a * choleskyE g0 x c r) = if c = a then 1 else 0 := fun c => by
      have h := congrFun (congrFun hEF c) a
      simp only [Matrix.mul_apply, Matrix.one_apply] at h
      rw [← h]; refine Finset.sum_congr rfl fun r _ => by ring
    calc spinCurv3 g0 x m j a b
        = ∑ c : Fin 3, spinCurv3 g0 x m j c b * (if c = a then (1 : ℝ) else 0) := by simp
      _ = ∑ c : Fin 3, spinCurv3 g0 x m j c b *
            (∑ r : Fin 3, choleskyF g0 x r a * choleskyE g0 x c r) := by
          simp_rw [hdelta]
      _ = ∑ r : Fin 3, choleskyF g0 x r a *
            (∑ c : Fin 3, spinCurv3 g0 x m j c b * choleskyE g0 x c r) := by
          simp only [Fin.sum_univ_three]
          ring
      _ = ∑ r : Fin 3, ∑ i : Fin 3,
            choleskyF g0 x r a * riemann3 g0 x r i m j * choleskyE g0 x b i := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← hcomm_r r, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
  -- 7. Inverse Riemann reconstruction `riemann3 = Eᵀ * spinCurv3 * Fᵀ`
  have hriem_eq : ∀ (x : Vec3) (r i m j : Fin 3),
      riemann3 g0 x r i m j =
        ∑ a : Fin 3, ∑ b : Fin 3,
          choleskyE g0 x a r * spinCurv3 g0 x m j a b * choleskyF g0 x i b := by
    intro x r i m j
    have hFE := (cholesky_algebraic_identities (hpos x (Set.mem_univ x))).2.2.2.2.2.2.1
    have hd_FE : ∀ p q : Fin 3,
        (∑ a : Fin 3, choleskyF g0 x p a * choleskyE g0 x a q) = if p = q then 1 else 0 :=
      fun p q => by
        have h := congrFun (congrFun hFE p) q
        simpa [Matrix.mul_apply, Matrix.one_apply] using h
    symm
    calc (∑ a : Fin 3, ∑ b : Fin 3,
            choleskyE g0 x a r * spinCurv3 g0 x m j a b * choleskyF g0 x i b)
        = ∑ a : Fin 3, ∑ b : Fin 3,
            choleskyE g0 x a r *
              (∑ s : Fin 3, ∑ l : Fin 3,
                choleskyF g0 x s a * riemann3 g0 x s l m j * choleskyE g0 x b l) *
              choleskyF g0 x i b := by
          simp_rw [hcurv_eq]
      _ = ∑ s : Fin 3, ∑ l : Fin 3,
            riemann3 g0 x s l m j *
              (∑ a : Fin 3, choleskyF g0 x s a * choleskyE g0 x a r) *
              (∑ b : Fin 3, choleskyF g0 x i b * choleskyE g0 x b l) := by
          simp only [Fin.sum_univ_three]
          ring
      _ = riemann3 g0 x r i m j := by
          simp_rw [hd_FE]
          simp [eq_comm]
  -- 8. Scalar curvature contraction `∑_{m,j,a,b} E_{am} E_{bj} Ω_{mjab} = R(g₀)`
  have hscal_eq : ∀ x : Vec3,
      (∑ m : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        choleskyE g0 x a m * choleskyE g0 x b j * spinCurv3 g0 x m j a b) =
        scalarCurvature3 g0 x := by
    intro x
    have halg := cholesky_algebraic_identities (hpos x (Set.mem_univ x))
    have hFE := halg.2.2.2.2.2.2.1
    have hETE := halg.2.2.2.2.2.2.2.2.1
    have hd_FE : ∀ r m : Fin 3,
        (∑ a : Fin 3, choleskyF g0 x r a * choleskyE g0 x a m) = if r = m then 1 else 0 :=
      fun r m => by
        have h := congrFun (congrFun hFE r) m
        simpa [Matrix.mul_apply, Matrix.one_apply] using h
    have hd_ETE : ∀ i j : Fin 3,
        (∑ b : Fin 3, choleskyE g0 x b i * choleskyE g0 x b j) = (g0 x)⁻¹ i j :=
      fun i j => by
        have h := congrFun (congrFun hETE i) j
        simpa [Matrix.mul_apply, Matrix.transpose_apply] using h
    simp_rw [hcurv_eq]
    calc (∑ m : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
            choleskyE g0 x a m * choleskyE g0 x b j *
              (∑ r : Fin 3, ∑ i : Fin 3,
                choleskyF g0 x r a * riemann3 g0 x r i m j * choleskyE g0 x b i))
        = ∑ i : Fin 3, ∑ j : Fin 3,
            (∑ b : Fin 3, choleskyE g0 x b i * choleskyE g0 x b j) *
            (∑ m : Fin 3, ∑ r : Fin 3,
              (∑ a : Fin 3, choleskyF g0 x r a * choleskyE g0 x a m) *
              riemann3 g0 x r i m j) := by
          simp only [Fin.sum_univ_three]
          ring
      _ = ∑ i : Fin 3, ∑ j : Fin 3, (g0 x)⁻¹ i j * (∑ m : Fin 3, riemann3 g0 x m i m j) := by
          simp_rw [hd_ETE, hd_FE]
          simp
      _ = scalarCurvature3 g0 x := by
          unfold scalarCurvature3
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [ricci3_eq_sum_riemann3 hsym x i j]
  exact ⟨hc_omega, homega_antisymm, hdE_transport, hdF_transport, homega_bd,
    hcurv_eq, hriem_eq, hscal_eq⟩

/-- Transfer `MemLp · p` (`p : ℝ≥0∞`) from a finite sum of `L^p` functions via a pointwise linear
domination `|f x| ≤ C * ∑ a ∈ s, |g a x|` for continuous `f`. -/
lemma memLp_of_continuous_abs_le_sum {ι : Type*}
    {p : ℝ≥0∞} {f : Vec3 → ℝ} (hf_cont : Continuous f)
    {C : ℝ} (s : Finset ι) {g : ι → Vec3 → ℝ}
    (hg : ∀ a ∈ s, MemLp (g a) p (volume : Measure Vec3))
    (hdom : ∀ x : Vec3, |f x| ≤ C * ∑ a ∈ s, |g a x|) :
    MemLp f p (volume : Measure Vec3) := by
  classical
  have hsum_Lp : MemLp (fun x : Vec3 => ∑ a ∈ s, |g a x|) p (volume : Measure Vec3) := by
    clear hdom
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact MemLp.zero
    | @insert a s ha ih =>
        have ha_Lp : MemLp (fun x => |g a x|) p volume :=
          (hg a (Finset.mem_insert_self a s)).norm
        have hs_Lp : MemLp (fun x => ∑ b ∈ s, |g b x|) p volume :=
          ih fun b hb => hg b (Finset.mem_insert_of_mem hb)
        exact (memLp_congr_ae (Eventually.of_forall fun x => by
          simp [Finset.sum_insert ha])).mp (ha_Lp.add hs_Lp)
  have hdom_Lp : MemLp (fun x : Vec3 => C * ∑ a ∈ s, |g a x|) p (volume : Measure Vec3) :=
    hsum_Lp.const_mul C
  refine hdom_Lp.mono' hf_cont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact hdom x

end TruthMines.LukMoschidisProblem22
end
