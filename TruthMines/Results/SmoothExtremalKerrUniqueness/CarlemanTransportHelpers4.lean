module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TruthMines.Results.SmoothExtremalKerrUniqueness.Defs
import TruthMines.Results.DegenerateErgoregionKillingExtension.LocalKillingExtension4

/-!
# Internal Transverse-Geodesic Flowbox and Wave–Transport Carleman Helpers

Internal helper lemmas supporting `TimelikeKillingCarleman4.lean` without modifying
`TruthMines.DegenerateErgoregionKillingExtension`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory Matrix Metric Set Topology
open scoped ContDiff BigOperators NNReal

namespace TruthMines.Results.SmoothExtremalKerrUniqueness.Internal

open TruthMines.DegenerateErgoregionKillingExtension

lemma exists_smooth_linear_ode_fundamental_fin
    {E_p : Type*} [NormedAddCommGroup E_p] [NormedSpace ℝ E_p] [FiniteDimensional ℝ E_p]
    {m : ℕ} {W_p : Set E_p} (hW_p : IsOpen W_p) {y₀ : E_p} (hy₀ : y₀ ∈ W_p)
    {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    {A : E_p × ℝ → Fin m → Fin m → ℝ}
    (hA : ∀ i j : Fin m, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => A p i j) (W_p ×ˢ Ioo (-δ₁) δ₁)) :
    ∃ (r_ode δ_ode : ℝ),
      0 < r_ode ∧ 0 < δ_ode ∧ δ_ode < δ₁ ∧ ball y₀ r_ode ⊆ W_p ∧
      ∀ (δ₂ s_m : ℝ), 0 < δ₂ → δ₂ ≤ δ_ode → s_m ∈ Ioo (-δ₂) δ₂ →
        ∃ Φ : Fin m → E_p × ℝ → (Fin m → ℝ),
          (∀ k i : Fin m, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => Φ k p i)
            (ball y₀ r_ode ×ˢ Ioo (-δ₂) δ₂)) ∧
          (∀ k : Fin m, ∀ y ∈ ball y₀ r_ode, Φ k (y, s_m) = basisVecFin m k) ∧
          (∀ k : Fin m, ∀ y ∈ ball y₀ r_ode, ∀ s ∈ Ioo (-δ₂) δ₂, ∀ i : Fin m,
            HasDerivAt (fun τ => Φ k (y, τ) i)
              (∑ j : Fin m, A (y, s) i j * Φ k (y, s) j) s) := by
  let Ω_lin : Set (E_p × ℝ × (Fin m → ℝ)) :=
    W_p ×ˢ (Ioo (-δ₁) δ₁ ×ˢ (univ : Set (Fin m → ℝ)))
  have hΩ_lin_open : IsOpen Ω_lin := hW_p.prod (isOpen_Ioo.prod isOpen_univ)
  let F_lin : E_p × ℝ × (Fin m → ℝ) → E_p × ℝ × (Fin m → ℝ) :=
    fun q => ((0 : E_p), (1 : ℝ), fun i => ∑ j : Fin m, A (q.1, q.2.1) i j * q.2.2 j)
  have hF_lin_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_lin Ω_lin := by
    have hproj12 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : E_p × ℝ × (Fin m → ℝ) => (q.1, q.2.1)) Ω_lin :=
      contDiff_fst.contDiffOn.prodMk (contDiff_fst.comp contDiff_snd).contDiffOn
    have hmaps12 : MapsTo (fun q : E_p × ℝ × (Fin m → ℝ) => (q.1, q.2.1))
        Ω_lin (W_p ×ˢ Ioo (-δ₁) δ₁) := fun q hq => ⟨hq.1, hq.2.1⟩
    have hw_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : E_p × ℝ × (Fin m → ℝ) => fun i : Fin m =>
          ∑ j : Fin m, A (q.1, q.2.1) i j * q.2.2 j) Ω_lin := by
      rw [contDiffOn_pi]
      intro i
      refine ContDiffOn.sum fun j _ => ?_
      have hAij : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun q : E_p × ℝ × (Fin m → ℝ) => A (q.1, q.2.1) i j) Ω_lin :=
        ((hA i j).comp hproj12 hmaps12).congr fun _ _ => rfl
      have hqj : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun q : E_p × ℝ × (Fin m → ℝ) => q.2.2 j) Ω_lin :=
        ((ContinuousLinearMap.proj j : (Fin m → ℝ) →L[ℝ] ℝ).contDiff.comp
          (contDiff_snd.comp contDiff_snd)).contDiffOn
      exact hAij.mul hqj
    exact contDiffOn_const.prodMk (contDiffOn_const.prodMk hw_cd)
  have h0_mem : (y₀, ((0 : ℝ), (0 : Fin m → ℝ))) ∈ Ω_lin :=
    ⟨hy₀, ⟨by linarith, by linarith⟩, trivial⟩
  obtain ⟨r₀, ε₀, ψ, hr₀, hε₀, hball_sub, hψ_cd, hψ0, hψ_ode⟩ :=
    exists_smooth_ode_flow hΩ_lin_open hF_lin_cd (y₀, (0, 0)) h0_mem
  let r_ode : ℝ := r₀ / 2
  let δ_ode : ℝ := min (δ₁ / 2) (min (r₀ / 4) (ε₀ / 4))
  have hr_ode_pos : 0 < r_ode := half_pos hr₀
  have hδ_ode_pos : 0 < δ_ode :=
    lt_min (half_pos hδ₁) (lt_min (by positivity) (by positivity))
  have hδ_ode_lt : δ_ode < δ₁ :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁)
  have hball_Wp : ball y₀ r_ode ⊆ W_p := by
    intro y hy
    have hmem : (y, ((0 : ℝ), (0 : Fin m → ℝ))) ∈ ball (y₀, (0, 0)) r₀ := by
      rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
      simp only [dist_self]
      exact max_lt (lt_trans (mem_ball.mp hy) (half_lt_self hr₀)) (max_lt hr₀ hr₀)
    exact (hball_sub hmem).1
  refine ⟨r_ode, δ_ode, hr_ode_pos, hδ_ode_pos, hδ_ode_lt, hball_Wp, ?_⟩
  intro δ₂ s_m hδ₂_pos hδ₂_le hs_m
  let c : ℝ := r₀ / 2
  have hc_pos : 0 < c := half_pos hr₀
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hinit_in_ball : ∀ (k : Fin m), ∀ y ∈ ball y₀ r_ode,
      (y, (s_m, c • basisVecFin m k)) ∈ ball (y₀, (0, 0)) r₀ := by
    intro k y hy
    rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
    have hy_lt : dist y y₀ < r₀ := lt_trans (mem_ball.mp hy) (half_lt_self hr₀)
    have hs_lt : dist s_m 0 < r₀ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      have h1 : δ₂ ≤ r₀ / 4 :=
        hδ₂_le.trans ((min_le_right _ _).trans (min_le_left _ _))
      exact ⟨by linarith [hs_m.1, hr₀], by linarith [hs_m.2, hr₀]⟩
    have hw_lt : dist (c • basisVecFin m k) 0 < r₀ := by
      rw [dist_zero_right, pi_norm_lt_iff hr₀]
      intro i
      simp only [Pi.smul_apply, basisVecFin, smul_eq_mul, Real.norm_eq_abs]
      split_ifs
      · rw [mul_one, abs_of_pos hc_pos]; exact half_lt_self hr₀
      · rw [mul_zero, abs_zero]; exact hr₀
    exact max_lt hy_lt (max_lt hs_lt hw_lt)
  have htime_in_Ioo : ∀ s ∈ Ioo (-δ₂) δ₂, s - s_m ∈ Ioo (-ε₀) ε₀ := by
    intro s hs
    have h1 : δ₂ ≤ ε₀ / 4 :=
      hδ₂_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨by linarith [hs.1, hs_m.2, hε₀], by linarith [hs.2, hs_m.1, hε₀]⟩
  -- Along `ψ (y, (s_m, w₀)) t`, the first component is constantly `y` and the second is `s_m + t`
  have hψ_fst_snd : ∀ (k : Fin m), ∀ y ∈ ball y₀ r_ode, ∀ t ∈ Ioo (-ε₀) ε₀,
      (ψ (y, (s_m, c • basisVecFin m k)) t).1 = y ∧
      (ψ (y, (s_m, c • basisVecFin m k)) t).2.1 = s_m + t := by
    intro k y hy t ht
    let q_init := (y, (s_m, c • basisVecFin m k))
    have hq_mem : q_init ∈ ball (y₀, (0, 0)) r₀ := hinit_in_ball k y hy
    have h0_in : (0 : ℝ) ∈ Ioo (-ε₀) ε₀ := ⟨by linarith, by linarith⟩
    have hd_fst : ∀ τ ∈ Ioo (-ε₀) ε₀,
        HasDerivAt (fun u => (ψ q_init u).1) (0 : E_p) τ := fun τ hτ =>
      (ContinuousLinearMap.fst ℝ E_p (ℝ × (Fin m → ℝ))).hasFDerivAt.comp_hasDerivAt τ
        (hψ_ode q_init hq_mem τ hτ).2
    have hd_snd : ∀ τ ∈ Ioo (-ε₀) ε₀,
        HasDerivAt (fun u => (ψ q_init u).2.1 - (s_m + u)) (0 : ℝ) τ := by
      intro τ hτ
      have h1 : HasDerivAt (fun u => (ψ q_init u).2.1) (1 : ℝ) τ :=
        ((ContinuousLinearMap.fst ℝ ℝ (Fin m → ℝ)).comp
          (ContinuousLinearMap.snd ℝ E_p (ℝ × (Fin m → ℝ)))).hasFDerivAt.comp_hasDerivAt τ
          (hψ_ode q_init hq_mem τ hτ).2
      have h2 : HasDerivAt (fun u : ℝ => s_m + u) (1 : ℝ) τ := by
        simpa using (hasDerivAt_id' τ).const_add s_m
      convert h1.sub h2 using 1
      ring
    have hfst_eq : (ψ q_init t).1 = (ψ q_init 0).1 := by
      refine (convex_Ioo (-ε₀) ε₀).is_const_of_fderivWithin_eq_zero
        (fun τ hτ => (hd_fst τ hτ).differentiableAt.differentiableWithinAt) (fun τ hτ => ?_) ht h0_in
      rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hτ) (hd_fst τ hτ).differentiableAt]
      ext1
      simpa using (hd_fst τ hτ).deriv
    have hsnd_eq : (ψ q_init t).2.1 - (s_m + t) = (ψ q_init 0).2.1 - (s_m + 0) := by
      refine (convex_Ioo (-ε₀) ε₀).is_const_of_fderivWithin_eq_zero
        (fun τ hτ => (hd_snd τ hτ).differentiableAt.differentiableWithinAt) (fun τ hτ => ?_) ht h0_in
      rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hτ) (hd_snd τ hτ).differentiableAt]
      ext1
      simpa using (hd_snd τ hτ).deriv
    rw [hψ0 q_init hq_mem] at hfst_eq hsnd_eq
    simp only [q_init, add_zero, sub_self] at hfst_eq hsnd_eq
    exact ⟨hfst_eq, sub_eq_zero.mp hsnd_eq⟩
  let Φ : Fin m → E_p × ℝ → (Fin m → ℝ) :=
    fun k p => c⁻¹ • (ψ (p.1, (s_m, c • basisVecFin m k)) (p.2 - s_m)).2.2
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro k i
    let arg_k : E_p × ℝ → (E_p × ℝ × (Fin m → ℝ)) × ℝ :=
      fun p => ((p.1, (s_m, c • basisVecFin m k)), p.2 - s_m)
    have harg_cd : ContDiffOn ℝ (⊤ : ℕ∞) arg_k (ball y₀ r_ode ×ˢ Ioo (-δ₂) δ₂) :=
      (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_const)).prodMk
        (contDiff_snd.sub contDiff_const) |>.contDiffOn
    have harg_maps : MapsTo arg_k (ball y₀ r_ode ×ˢ Ioo (-δ₂) δ₂)
        (ball (y₀, (0, 0)) r₀ ×ˢ Ioo (-ε₀) ε₀) :=
      fun p hp => ⟨hinit_in_ball k p.1 hp.1, htime_in_Ioo p.2 hp.2⟩
    have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry ψ ∘ arg_k) (ball y₀ r_ode ×ˢ Ioo (-δ₂) δ₂) :=
      hψ_cd.comp harg_cd harg_maps
    have hpi : ContDiff ℝ (⊤ : ℕ∞)
        (fun q : E_p × ℝ × (Fin m → ℝ) => c⁻¹ * q.2.2 i) :=
      contDiff_const.mul
        (((ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).contDiff).comp
          (contDiff_snd.comp contDiff_snd))
    exact (hpi.comp_contDiffOn hcomp).congr fun p _ => rfl
  · intro k y hy
    dsimp [Φ]
    rw [sub_self, hψ0 _ (hinit_in_ball k y hy), inv_smul_smul₀ hc_ne]
  · intro k y hy s hs i
    let q_init := (y, (s_m, c • basisVecFin m k))
    have hq_mem : q_init ∈ ball (y₀, (0, 0)) r₀ := hinit_in_ball k y hy
    have ht_mem : s - s_m ∈ Ioo (-ε₀) ε₀ := htime_in_Ioo s hs
    have hode_i : HasDerivAt (fun u : ℝ => (ψ q_init u).2.2 i)
        ((F_lin (ψ q_init (s - s_m))).2.2 i) (s - s_m) :=
      (((ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ)).comp
          (ContinuousLinearMap.snd ℝ E_p (ℝ × (Fin m → ℝ))))).hasFDerivAt.comp_hasDerivAt
            (s - s_m) (hψ_ode q_init hq_mem (s - s_m) ht_mem).2)
    have hsh : HasDerivAt (fun τ : ℝ => τ - s_m) (1 : ℝ) s := by
      simpa using (hasDerivAt_id' s).sub_const s_m
    have hcoord_i : HasDerivAt (fun τ : ℝ => (ψ q_init (τ - s_m)).2.2 i)
        ((F_lin (ψ q_init (s - s_m))).2.2 i) s := by
      have hc0 : HasDerivAt ((fun u : ℝ => (ψ q_init u).2.2 i) ∘ fun τ : ℝ => τ - s_m)
          (((F_lin (ψ q_init (s - s_m))).2.2 i) * 1) s := HasDerivAt.comp s hode_i hsh
      rw [mul_one] at hc0
      exact hc0
    have hfs := hψ_fst_snd k y hy (s - s_m) ht_mem
    have hrhs : c⁻¹ * ((F_lin (ψ q_init (s - s_m))).2.2 i) =
        ∑ j : Fin m, A (y, s) i j * Φ k (y, s) j := by
      dsimp [F_lin, Φ]
      rw [hfs.1, hfs.2, add_sub_cancel, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change c⁻¹ * (A (y, s) i j * (ψ q_init (s - s_m)).2.2 j) =
        A (y, s) i j * (c⁻¹ * (ψ q_init (s - s_m)).2.2 j)
      ring
    have hcm := hcoord_i.const_mul c⁻¹
    rw [hrhs] at hcm
    exact hcm

lemma linear_ode_fin_unique_on_Ioo
    {m : ℕ} {a b s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b)
    {A : ℝ → Fin m → Fin m → ℝ}
    (hA_cont : ∀ i j : Fin m, ContinuousOn (fun s => A s i j) (Ioo a b))
    {u₁ u₂ : ℝ → (Fin m → ℝ)}
    (hinit : u₁ s₀ = u₂ s₀)
    (hu₁ : ∀ s ∈ Ioo a b, ∀ i : Fin m,
      HasDerivAt (fun τ => u₁ τ i) (∑ j : Fin m, A s i j * u₁ s j) s)
    (hu₂ : ∀ s ∈ Ioo a b, ∀ i : Fin m,
      HasDerivAt (fun τ => u₂ τ i) (∑ j : Fin m, A s i j * u₂ s j) s) :
    ∀ s ∈ Ioo a b, u₁ s = u₂ s := by
  intro s₁ hs₁
  let lo : ℝ := min s₀ s₁
  let hi : ℝ := max s₀ s₁
  have hlo_gt : a < lo := lt_min hs₀.1 hs₁.1
  have hhi_lt : hi < b := max_lt hs₀.2 hs₁.2
  let a' : ℝ := (a + lo) / 2
  let b' : ℝ := (hi + b) / 2
  have ha'_gt : a < a' := by dsimp [a']; linarith
  have ha'_lt_lo : a' < lo := by dsimp [a']; linarith
  have hhi_lt_b' : hi < b' := by dsimp [b']; linarith
  have hb'_lt : b' < b := by dsimp [b']; linarith
  have hIcc_sub : Icc a' b' ⊆ Ioo a b :=
    fun s hs => ⟨lt_of_lt_of_le ha'_gt hs.1, lt_of_le_of_lt hs.2 hb'_lt⟩
  let B_fn : ℝ → ℝ := fun s => ∑ i : Fin m, ∑ j : Fin m, |A s i j|
  have hB_cont : ContinuousOn B_fn (Icc a' b') :=
    continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun j _ => ((hA_cont i j).mono hIcc_sub).abs
  have hIcc_ne : (Icc a' b').Nonempty := ⟨s₀, ⟨le_of_lt (lt_of_lt_of_le ha'_lt_lo (min_le_left _ _)),
    le_of_lt (lt_of_le_of_lt (le_max_left _ _) hhi_lt_b')⟩⟩
  obtain ⟨s_max, _, hs_max⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hB_cont
  let K_real : ℝ := max (B_fn s_max) 0
  have hK_nn : 0 ≤ K_real := le_max_right _ _
  let K_lip : ℝ≥0 := ⟨K_real, hK_nn⟩
  let v_lin : ℝ → (Fin m → ℝ) → (Fin m → ℝ) :=
    fun s w i => ∑ j : Fin m, A s i j * w j
  have hlip : ∀ s ∈ Ioo a' b', LipschitzOnWith K_lip (v_lin s) univ := by
    intro s hs
    have hs_Icc : s ∈ Icc a' b' := Ioo_subset_Icc_self hs
    have hBs : B_fn s ≤ K_real := (hs_max hs_Icc).trans (le_max_left _ _)
    refine LipschitzWith.lipschitzOnWith ?_
    apply LipschitzWith.of_dist_le_mul
    intro w₁ w₂
    rw [dist_eq_norm, dist_eq_norm]
    change ‖v_lin s w₁ - v_lin s w₂‖ ≤ K_real * ‖w₁ - w₂‖
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hK_nn (norm_nonneg _))]
    intro i
    simp only [v_lin, Pi.sub_apply, Real.norm_eq_abs, ← Finset.sum_sub_distrib, ← mul_sub]
    calc
      |∑ j : Fin m, A s i j * (w₁ j - w₂ j)|
        ≤ ∑ j : Fin m, |A s i j * (w₁ j - w₂ j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin m, |A s i j| * |w₁ j - w₂ j| :=
          Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ j : Fin m, |A s i j| * ‖w₁ - w₂‖ :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (norm_le_pi_norm (w₁ - w₂) j) (abs_nonneg _)
      _ = (∑ j : Fin m, |A s i j|) * ‖w₁ - w₂‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ B_fn s * ‖w₁ - w₂‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact Finset.single_le_sum (f := fun k : Fin m => ∑ j : Fin m, |A s k j|)
            (fun k _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (Finset.mem_univ i)
      _ ≤ (K_lip : ℝ) * ‖w₁ - w₂‖ := mul_le_mul_of_nonneg_right hBs (norm_nonneg _)
  have hs₀_in : s₀ ∈ Ioo a' b' :=
    ⟨lt_of_lt_of_le ha'_lt_lo (min_le_left _ _), lt_of_le_of_lt (le_max_left _ _) hhi_lt_b'⟩
  have hs₁_in : s₁ ∈ Ioo a' b' :=
    ⟨lt_of_lt_of_le ha'_lt_lo (min_le_right _ _), lt_of_le_of_lt (le_max_right _ _) hhi_lt_b'⟩
  have hpi_deriv : ∀ (u : ℝ → Fin m → ℝ) (s : ℝ),
      (∀ i : Fin m, HasDerivAt (fun τ => u τ i) (v_lin s (u s) i) s) →
      HasDerivAt u (v_lin s (u s)) s := by
    intro u s hu
    have hsum : u = fun τ => ∑ i : Fin m, (u τ i) • basisVecFin m i :=
      funext fun τ => vecFin_eq_sum_basisVecFin (u τ)
    have hsum_v : v_lin s (u s) = ∑ i : Fin m, (v_lin s (u s) i) • basisVecFin m i :=
      vecFin_eq_sum_basisVecFin (v_lin s (u s))
    conv => enter [1]; rw [hsum]
    rw [hsum_v]
    exact HasDerivAt.fun_sum fun i _ => (hu i).smul_const (basisVecFin m i)
  exact ODE_solution_unique_of_mem_Ioo hlip hs₀_in
    (fun s hs => ⟨hpi_deriv u₁ s (hu₁ s (hIcc_sub (Ioo_subset_Icc_self hs))), trivial⟩)
    (fun s hs => ⟨hpi_deriv u₂ s (hu₂ s (hIcc_sub (Ioo_subset_Icc_self hs))), trivial⟩)
    hinit hs₁_in

lemma contDiffOn_riemannLow4 {g : Sym2Field4} {Ω : Set Vec4}
    (hΩ : IsOpen Ω)
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω)
    (hdet : ∀ x ∈ Ω, (g x).det ≠ 0) (a b c d : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => riemannLow4 g x a b c d) Ω := by
  unfold riemannLow4
  exact ContDiffOn.sum fun σ _ =>
    (hg a σ).mul (contDiffOn_riemann4 hΩ hg hdet σ b c d)

private lemma hasDerivAt_fiber_of_time_indep
    {W : Set Vec3} (hW : IsOpen W) {h : Vec4 → ℝ}
    (hh_eq : ∀ q ∈ W, ∀ τ : ℝ, h (spacetimePoint4 τ q) = h (spacetimePoint4 0 q))
    {γ : ℝ → Vec3} {s₀ : ℝ} (hγ_mem : γ s₀ ∈ W)
    {L_val : Vec4}
    (hγ_deriv : ∀ i : Fin 3, HasDerivAt (fun s => γ s i) (L_val i.succ) s₀)
    (t : ℝ) (hh_diff : DifferentiableAt ℝ h (spacetimePoint4 t (γ s₀))) :
    HasDerivAt (fun s => h (spacetimePoint4 0 (γ s)))
      (∑ μ : Fin 4, L_val μ * pderiv4 μ h (spacetimePoint4 t (γ s₀))) s₀ := by
  have hγ_cont : ContinuousAt γ s₀ :=
    continuousAt_pi.mpr fun i => (hγ_deriv i).continuousAt
  have hev : (fun s => h (spacetimePoint4 0 (γ s))) =ᶠ[nhds s₀]
      (fun s => h (spacetimePoint4 t (γ s))) := by
    filter_upwards [hγ_cont.preimage_mem_nhds (hW.mem_nhds hγ_mem)] with s hs
    exact (hh_eq (γ s) hs t).symm
  have hcurve : ∀ α : Fin 4,
      HasDerivAt (fun s => spacetimePoint4 t (γ s) α)
        (if h0 : α = 0 then 0 else L_val α) s₀ := by
    intro α
    refine Fin.cases ?_ ?_ α
    · simpa [spacetimePoint4] using hasDerivAt_const s₀ t
    · intro i
      simpa [spacetimePoint4] using hγ_deriv i
  have hcomp := hasDerivAt_comp_vec4_curve hh_diff hcurve
  have hp0 : pderiv4 0 h (spacetimePoint4 t (γ s₀)) = 0 :=
    pderiv4_zero_of_time_indep hh_eq (by simpa [stationaryCylinder4] using hγ_mem)
  have hsum_eq :
      (∑ α : Fin 4, (if h0 : α = 0 then (0 : ℝ) else L_val α) *
        pderiv4 α h (spacetimePoint4 t (γ s₀))) =
      ∑ μ : Fin 4, L_val μ * pderiv4 μ h (spacetimePoint4 t (γ s₀)) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases h0 : α = 0
    · subst h0; simp [hp0]
    · simp [h0]
  rw [hsum_eq] at hcomp
  exact hcomp.congr_of_eventuallyEq hev

private def complIdx1 (i : Fin 3) : Fin 3 :=
  match i with | 0 => 1 | 1 => 0 | 2 => 0

private def complIdx2 (i : Fin 3) : Fin 3 :=
  match i with | 0 => 2 | 1 => 2 | 2 => 1

private lemma complIdx_ne (i : Fin 3) :
    complIdx1 i ≠ complIdx2 i ∧ complIdx1 i ≠ i ∧ complIdx2 i ≠ i := by
  fin_cases i <;> decide

def mkFlowZ (y : Fin 2 → ℝ) (s : ℝ) : Vec3 :=
  fun k => match k with | 0 => y 0 | 1 => y 1 | 2 => s

def projFlowY (z : Vec3) : (Fin 2 → ℝ) :=
  fun j => match j with | 0 => z 0 | 1 => z 1

lemma mkFlowZ_eta (z : Vec3) : mkFlowZ (projFlowY z) (z 2) = z := by
  ext k; fin_cases k <;> rfl

lemma projFlowY_mkFlowZ (y : Fin 2 → ℝ) (s : ℝ) : projFlowY (mkFlowZ y s) = y := by
  ext j; fin_cases j <;> rfl

lemma contDiff_mkFlowZ :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 2 → ℝ) × ℝ => mkFlowZ p.1 p.2) := by
  rw [contDiff_pi]; intro k; fin_cases k
  · exact (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_fst
  · exact (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_fst
  · exact contDiff_snd

lemma contDiff_projFlowY : ContDiff ℝ (⊤ : ℕ∞) projFlowY := by
  rw [contDiff_pi]; intro j; fin_cases j
  · exact (coordCLM3 0).contDiff
  · exact (coordCLM3 1).contDiff

lemma exists_stationary_transverse_geodesic_flowbox
    {W_amb V_f : Set Vec3}
    (hW_amb : IsOpen W_amb) (hV_f : IsOpen V_f) (hV_f_sub : V_f ⊆ W_amb)
    {g : Sym2Field4}
    (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W_amb))
    (hT_kill : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W_amb))
    {q₀ : Vec3} (hq₀ : q₀ ∈ V_f)
    {f : Vec4 → ℝ}
    (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f (stationaryCylinder4 V_f))
    (hf_stat : ∀ x ∈ stationaryCylinder4 V_f, dirDeriv4 f x (stationaryVec4 x) = 0)
    (hf_grad : ∃ μ : Fin 4, pderiv4 μ f (spacetimePoint4 0 q₀) ≠ 0) :
    ∃ (V_q' : Set Vec3) (Ψ G : Vec3 → Vec3) (L_all : VecField4) (r_y1 δ₁ : ℝ),
      IsOpen V_q' ∧ q₀ ∈ V_q' ∧ V_q' ⊆ V_f ∧
      0 < r_y1 ∧ 0 < δ₁ ∧
      Ψ 0 = q₀ ∧ G q₀ = 0 ∧
      ContDiffOn ℝ (⊤ : ℕ∞) G V_q' ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (Fin 2 → ℝ) × ℝ => Ψ (mkFlowZ p.1 p.2))
        (ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁) ∧
      (∀ y ∈ ball (0 : Fin 2 → ℝ) r_y1, ∀ s ∈ Ioo (-δ₁) δ₁,
        Ψ (mkFlowZ y s) ∈ V_q' ∧ G (Ψ (mkFlowZ y s)) = mkFlowZ y s) ∧
      (∀ q ∈ V_q', Ψ (G q) = q) ∧
      (∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L_all x μ) (stationaryCylinder4 V_q')) ∧
      (∀ q : Vec3, ∀ t : ℝ, L_all (spacetimePoint4 t q) = L_all (spacetimePoint4 0 q)) ∧
      (∀ x ∈ stationaryCylinder4 V_q', covDerivVec4 g L_all L_all x = 0) ∧
      (∀ y ∈ ball (0 : Fin 2 → ℝ) r_y1, ∀ s ∈ Ioo (-δ₁) δ₁,
        ∀ i : Fin 3, HasDerivAt (fun τ => Ψ (mkFlowZ y τ) i)
          (L_all (spacetimePoint4 0 (Ψ (mkFlowZ y s))) i.succ) s) ∧
      (∀ y ∈ ball (0 : Fin 2 → ℝ) r_y1,
        StrictMonoOn (fun s => f (spacetimePoint4 0 (Ψ (mkFlowZ y s)))) (Ioo (-δ₁) δ₁)) ∧
      0 < dirDeriv4 f (spacetimePoint4 0 q₀) (L_all (spacetimePoint4 0 q₀)) := by
  let p₀ : Vec4 := spacetimePoint4 0 q₀
  have hp₀_Vf : p₀ ∈ stationaryCylinder4 V_f := by simpa [p₀, stationaryCylinder4] using hq₀
  have hUV_open : IsOpen (stationaryCylinder4 V_f) := isOpen_stationaryCylinder4 hV_f
  have hUW_amb_open : IsOpen (stationaryCylinder4 W_amb) := isOpen_stationaryCylinder4 hW_amb
  have hdet_amb : ∀ x ∈ stationaryCylinder4 W_amb, (g x).det ≠ 0 :=
    fun x hx => ne_of_lt (hg.lorentzian x hx).det_neg
  obtain ⟨_, _, hchris_time, _⟩ := stationary_metric_jets_time_indep hW_amb hg hT_kill
  have hf_time : ∀ q ∈ V_f, ∀ t : ℝ, f (spacetimePoint4 t q) = f (spacetimePoint4 0 q) :=
    fun q hq t => scalar_spacetimePoint4_eq_of_stationary hV_f (hf_cd.of_le (by simp)) hf_stat hq t
  have hp0_f : pderiv4 0 f p₀ = 0 := pderiv4_zero_of_time_indep hf_time hp₀_Vf
  have hex_i0 : ∃ i₀ : Fin 3, pderiv4 i₀.succ f p₀ ≠ 0 := by
    rcases hf_grad with ⟨μ, hμ⟩
    refine Fin.cases (fun h0 => absurd hp0_f h0) (fun i hi => ⟨i, hi⟩) μ hμ
  obtain ⟨i₀, hi₀_ne⟩ := hex_i0
  let a₀ : ℝ := pderiv4 i₀.succ f p₀
  have ha₀_abs_pos : 0 < |a₀| := abs_pos.mpr hi₀_ne
  let sgn₀ : ℝ := if 0 < a₀ then 1 else -1
  have hsgn₀_mul : sgn₀ * pderiv4 i₀.succ f p₀ = |a₀| := by
    change sgn₀ * a₀ = |a₀|
    dsimp [sgn₀]
    split_ifs with hpos
    · rw [one_mul, abs_of_pos hpos]
    · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (le_of_not_gt hpos) hi₀_ne)]
  have hsgn₀_ne : sgn₀ ≠ 0 := by dsimp [sgn₀]; split_ifs <;> norm_num
  let v₀ : Vec4 := sgn₀ • basisVec4 i₀.succ
  let j₁ : Fin 3 := complIdx1 i₀
  let j₂ : Fin 3 := complIdx2 i₀
  have hj_ne : j₁ ≠ j₂ ∧ j₁ ≠ i₀ ∧ j₂ ≠ i₀ := complIdx_ne i₀
  let Ω_geo : Set (Vec3 × Vec4) := V_f ×ˢ (univ : Set Vec4)
  have hΩ_geo_open : IsOpen Ω_geo := hV_f.prod isOpen_univ
  let F_geo : Vec3 × Vec4 → Vec3 × Vec4 :=
    fun r =>
      (spatialProj4 r.2,
       fun σ => -∑ α : Fin 4, ∑ β : Fin 4,
         christoffel4 g (spacetimePoint4 0 r.1) σ α β * r.2 α * r.2 β)
  have hF_geo_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_geo Ω_geo := by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun r : Vec3 × Vec4 => spatialProj4 r.2) Ω_geo :=
      (contDiff_spatialProj4.comp contDiff_snd).contDiffOn
    have hsp_maps : MapsTo (fun r : Vec3 × Vec4 => spacetimePoint4 0 r.1)
        Ω_geo (stationaryCylinder4 W_amb) :=
      fun r hr => by simpa [stationaryCylinder4] using hV_f_sub hr.1
    have h2 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun r : Vec3 × Vec4 => fun σ : Fin 4 =>
          -∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g (spacetimePoint4 0 r.1) σ α β * r.2 α * r.2 β) Ω_geo := by
      rw [contDiffOn_pi]; intro σ
      refine ContDiffOn.neg (ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ => ?_)
      have hc : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun r : Vec3 × Vec4 => christoffel4 g (spacetimePoint4 0 r.1) σ α β) Ω_geo :=
        (contDiffOn_christoffel4 hUW_amb_open hg.smooth hdet_amb σ α β).comp
          (contDiff_spacetimePoint4_zero.comp contDiff_fst).contDiffOn hsp_maps
      have hvα : ContDiffOn ℝ (⊤ : ℕ∞) (fun r : Vec3 × Vec4 => r.2 α) Ω_geo :=
        ((coordCLM4 α).contDiff.comp contDiff_snd).contDiffOn
      have hvβ : ContDiffOn ℝ (⊤ : ℕ∞) (fun r : Vec3 × Vec4 => r.2 β) Ω_geo :=
        ((coordCLM4 β).contDiff.comp contDiff_snd).contDiffOn
      exact (hc.mul hvα).mul hvβ
    exact h1.prodMk h2
  obtain ⟨r_geo, ε_geo, ψ_geo, hr_geo, hε_geo, _, hψ_geo_cd, hψ_geo0, hψ_geo_ode⟩ :=
    exists_smooth_ode_flow hΩ_geo_open hF_geo_cd (q₀, v₀) ⟨hq₀, trivial⟩
  let q_plane : Vec3 → Vec3 := fun z => q₀ + z 0 • basisVec3 j₁ + z 1 • basisVec3 j₂
  let r_z0 : ℝ := min (r_geo / 4) ε_geo
  have hr_z0_pos : 0 < r_z0 := lt_min (by positivity) hε_geo
  let U_z : Set Vec3 := ball (0 : Vec3) r_z0
  have hq_plane_ball : ∀ z ∈ U_z, (q_plane z, v₀) ∈ ball (q₀, v₀) r_geo := by
    intro z hz
    rw [mem_ball, Prod.dist_eq, dist_self]
    have hz_norm : ‖z‖ < r_geo / 4 :=
      lt_of_lt_of_le (mem_ball_zero_iff.mp hz) (min_le_left _ _)
    have hq_dist : dist (q_plane z) q₀ < r_geo := by
      rw [dist_eq_norm]
      have hsub : q_plane z - q₀ = z 0 • basisVec3 j₁ + z 1 • basisVec3 j₂ := by
        dsimp [q_plane]; abel
      rw [hsub]
      have hb1 : ‖basisVec3 j₁‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i; simp only [basisVec3, Real.norm_eq_abs]; split_ifs <;> norm_num
      have hb2 : ‖basisVec3 j₂‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i; simp only [basisVec3, Real.norm_eq_abs]; split_ifs <;> norm_num
      have hz0 : |z 0| < r_geo / 4 := lt_of_le_of_lt (norm_le_pi_norm z 0) hz_norm
      have hz1 : |z 1| < r_geo / 4 := lt_of_le_of_lt (norm_le_pi_norm z 1) hz_norm
      calc
        ‖z 0 • basisVec3 j₁ + z 1 • basisVec3 j₂‖
          ≤ ‖z 0 • basisVec3 j₁‖ + ‖z 1 • basisVec3 j₂‖ := norm_add_le _ _
        _ = |z 0| * ‖basisVec3 j₁‖ + |z 1| * ‖basisVec3 j₂‖ := by simp [norm_smul]
        _ ≤ |z 0| * 1 + |z 1| * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hb1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hb2 (abs_nonneg _))
        _ < r_geo := by linarith
    exact max_lt hq_dist hr_geo
  have hz2_Ioo : ∀ z ∈ U_z, z 2 ∈ Ioo (-ε_geo) ε_geo := by
    intro z hz
    have hz_norm : ‖z‖ < ε_geo :=
      lt_of_lt_of_le (mem_ball_zero_iff.mp hz) (min_le_right _ _)
    exact abs_lt.mp (lt_of_le_of_lt (norm_le_pi_norm z 2) hz_norm)
  let arg_geo : Vec3 → (Vec3 × Vec4) × ℝ := fun z => ((q_plane z, v₀), z 2)
  have harg_geo_cd : ContDiff ℝ (⊤ : ℕ∞) arg_geo := by
    have hqp : ContDiff ℝ (⊤ : ℕ∞) q_plane :=
      ((contDiff_const.add ((coordCLM3 0).contDiff.smul contDiff_const)).add
        ((coordCLM3 1).contDiff.smul contDiff_const))
    exact (hqp.prodMk contDiff_const).prodMk (coordCLM3 2).contDiff
  have harg_geo_maps : MapsTo arg_geo U_z (ball (q₀, v₀) r_geo ×ˢ Ioo (-ε_geo) ε_geo) :=
    fun z hz => ⟨hq_plane_ball z hz, hz2_Ioo z hz⟩
  let Flow_z : Vec3 → Vec3 × Vec4 := fun z => (uncurry ψ_geo) (arg_geo z)
  have hFlow_z_cd : ContDiffOn ℝ (⊤ : ℕ∞) Flow_z U_z :=
    hψ_geo_cd.comp harg_geo_cd.contDiffOn harg_geo_maps
  let Ψ : Vec3 → Vec3 := fun z => (Flow_z z).1
  have hΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ U_z := contDiff_fst.comp_contDiffOn hFlow_z_cd
  have h0_Uz : (0 : Vec3) ∈ U_z := mem_ball_self hr_z0_pos
  have hΨ0 : Ψ 0 = q₀ := by
    have hqp0 : q_plane 0 = q₀ := by simp [q_plane]
    change (ψ_geo (q_plane 0, v₀) ((0 : Vec3) 2)).1 = q₀
    have hz20 : ((0 : Vec3) 2) = 0 := rfl
    rw [hqp0, hz20, hψ_geo0 (q₀, v₀) (mem_ball_self hr_geo)]
  have hΨ_maps_Vf : MapsTo Ψ U_z V_f :=
    fun z hz => (hψ_geo_ode (q_plane z, v₀) (hq_plane_ball z hz) (z 2) (hz2_Ioo z hz)).1.1
  have hΨ_diff0 : DifferentiableAt ℝ Ψ 0 :=
    ((hΨ_cd.contDiffAt (isOpen_ball.mem_nhds h0_Uz)).of_le (by simp)).differentiableAt one_ne_zero
  have hfd_b0 : fderiv ℝ Ψ 0 (basisVec3 0) = basisVec3 j₁ := by
    have hline : HasDerivAt (fun t : ℝ => (0 : Vec3) + t • basisVec3 0) (basisVec3 0) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (basisVec3 0)
    have h0_pt : (0 : Vec3) + (0 : ℝ) • basisVec3 0 = 0 := by simp
    have hΨ' : HasFDerivAt Ψ (fderiv ℝ Ψ 0) ((0 : Vec3) + (0 : ℝ) • basisVec3 0) := by
      rw [h0_pt]; exact hΨ_diff0.hasFDerivAt
    have hcomp := hΨ'.comp_hasDerivAt 0 hline
    have hev : (fun t : ℝ => q₀ + t • basisVec3 j₁) =ᶠ[nhds 0]
        (Ψ ∘ fun t : ℝ => (0 : Vec3) + t • basisVec3 0) := by
      have hcont : ContinuousAt (fun t : ℝ => (0 : Vec3) + t • basisVec3 0) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have h0_nhds : U_z ∈ nhds ((0 : Vec3) + (0 : ℝ) • basisVec3 0) := by
        rw [h0_pt]; exact isOpen_ball.mem_nhds h0_Uz
      filter_upwards [hcont.preimage_mem_nhds h0_nhds] with t ht
      have ht2 : ((0 : Vec3) + t • basisVec3 0) 2 = 0 := by simp [basisVec3]
      have hqp_t : q_plane ((0 : Vec3) + t • basisVec3 0) = q₀ + t • basisVec3 j₁ := by
        simp [q_plane, basisVec3]
      change q₀ + t • basisVec3 j₁ =
        (ψ_geo (q_plane ((0 : Vec3) + t • basisVec3 0), v₀) (((0 : Vec3) + t • basisVec3 0) 2)).1
      rw [ht2, hψ_geo0 _ (hq_plane_ball _ ht), hqp_t]
    have hexact : HasDerivAt (fun t : ℝ => q₀ + t • basisVec3 j₁) (basisVec3 j₁) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (basisVec3 j₁)).const_add q₀
    exact (hcomp.congr_of_eventuallyEq hev).unique hexact
  have hfd_b1 : fderiv ℝ Ψ 0 (basisVec3 1) = basisVec3 j₂ := by
    have hline : HasDerivAt (fun t : ℝ => (0 : Vec3) + t • basisVec3 1) (basisVec3 1) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (basisVec3 1)
    have h0_pt : (0 : Vec3) + (0 : ℝ) • basisVec3 1 = 0 := by simp
    have hΨ' : HasFDerivAt Ψ (fderiv ℝ Ψ 0) ((0 : Vec3) + (0 : ℝ) • basisVec3 1) := by
      rw [h0_pt]; exact hΨ_diff0.hasFDerivAt
    have hcomp := hΨ'.comp_hasDerivAt 0 hline
    have hev : (fun t : ℝ => q₀ + t • basisVec3 j₂) =ᶠ[nhds 0]
        (Ψ ∘ fun t : ℝ => (0 : Vec3) + t • basisVec3 1) := by
      have hcont : ContinuousAt (fun t : ℝ => (0 : Vec3) + t • basisVec3 1) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have h0_nhds : U_z ∈ nhds ((0 : Vec3) + (0 : ℝ) • basisVec3 1) := by
        rw [h0_pt]; exact isOpen_ball.mem_nhds h0_Uz
      filter_upwards [hcont.preimage_mem_nhds h0_nhds] with t ht
      have ht2 : ((0 : Vec3) + t • basisVec3 1) 2 = 0 := by simp [basisVec3]
      have hqp_t : q_plane ((0 : Vec3) + t • basisVec3 1) = q₀ + t • basisVec3 j₂ := by
        simp [q_plane, basisVec3]
      change q₀ + t • basisVec3 j₂ =
        (ψ_geo (q_plane ((0 : Vec3) + t • basisVec3 1), v₀) (((0 : Vec3) + t • basisVec3 1) 2)).1
      rw [ht2, hψ_geo0 _ (hq_plane_ball _ ht), hqp_t]
    have hexact : HasDerivAt (fun t : ℝ => q₀ + t • basisVec3 j₂) (basisVec3 j₂) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (basisVec3 j₂)).const_add q₀
    exact (hcomp.congr_of_eventuallyEq hev).unique hexact
  have hfd_b2 : fderiv ℝ Ψ 0 (basisVec3 2) = sgn₀ • basisVec3 i₀ := by
    have hline : HasDerivAt (fun t : ℝ => (0 : Vec3) + t • basisVec3 2) (basisVec3 2) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (basisVec3 2)
    have h0_pt : (0 : Vec3) + (0 : ℝ) • basisVec3 2 = 0 := by simp
    have hΨ' : HasFDerivAt Ψ (fderiv ℝ Ψ 0) ((0 : Vec3) + (0 : ℝ) • basisVec3 2) := by
      rw [h0_pt]; exact hΨ_diff0.hasFDerivAt
    have hcomp := hΨ'.comp_hasDerivAt 0 hline
    have hev : ((ContinuousLinearMap.fst ℝ Vec3 Vec4) ∘ ψ_geo (q₀, v₀)) =ᶠ[nhds 0]
        (Ψ ∘ fun t : ℝ => (0 : Vec3) + t • basisVec3 2) := by
      refine Filter.Eventually.of_forall fun t => ?_
      have ht2 : ((0 : Vec3) + t • basisVec3 2) 2 = t := by simp [basisVec3]
      have hqp_t : q_plane ((0 : Vec3) + t • basisVec3 2) = q₀ := by simp [q_plane, basisVec3]
      change (ψ_geo (q₀, v₀) t).1 =
        (ψ_geo (q_plane ((0 : Vec3) + t • basisVec3 2), v₀) (((0 : Vec3) + t • basisVec3 2) 2)).1
      rw [ht2, hqp_t]
    have hode0 :=
      (ContinuousLinearMap.fst ℝ Vec3 Vec4).hasFDerivAt.comp_hasDerivAt 0
        (hψ_geo_ode (q₀, v₀) (mem_ball_self hr_geo) 0 ⟨by linarith, by linarith⟩).2
    have hF0 : (ContinuousLinearMap.fst ℝ Vec3 Vec4) (F_geo (ψ_geo (q₀, v₀) 0)) =
        sgn₀ • basisVec3 i₀ := by
      rw [hψ_geo0 (q₀, v₀) (mem_ball_self hr_geo)]
      ext k; simp [F_geo, v₀, spatialProj4, basisVec4, basisVec3]
    rw [hF0] at hode0
    exact (hcomp.congr_of_eventuallyEq hev).unique hode0
  have hdet_Ψ : ((fderiv ℝ Ψ 0 : Vec3 →ₗ[ℝ] Vec3).det) ≠ 0 := by
    refine det_clm3_ne_zero_of_ker_trivial (fderiv ℝ Ψ 0) ?_
    intro w hw
    have hw_sum : w = w 0 • basisVec3 0 + w 1 • basisVec3 1 + w 2 • basisVec3 2 := by
      have hs := vec3_eq_sum_basisVec3 w
      simpa [Fin.sum_univ_three, add_assoc] using hs
    have himg : fderiv ℝ Ψ 0 w =
        w 0 • basisVec3 j₁ + w 1 • basisVec3 j₂ + (w 2 * sgn₀) • basisVec3 i₀ := by
      conv_lhs => rw [hw_sum]
      simp only [map_add, map_smul, hfd_b0, hfd_b1, hfd_b2, smul_smul]
    rw [hw] at himg
    have hj1_val := congr_fun himg.symm j₁
    have hj2_val := congr_fun himg.symm j₂
    have hi0_val := congr_fun himg.symm i₀
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, basisVec3, smul_eq_mul,
      hj_ne.1, hj_ne.2.1, hj_ne.2.2, Ne.symm hj_ne.1, Ne.symm hj_ne.2.1, Ne.symm hj_ne.2.2,
      ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at hj1_val hj2_val hi0_val
    have hw2 : w 2 = 0 := (mul_eq_zero.mp hi0_val).resolve_right hsgn₀_ne
    ext k; fin_cases k
    · exact hj1_val
    · exact hj2_val
    · exact hw2
  obtain ⟨U_z', V_q', G, hU_z'_open, h0_Uz', hU_z'_sub, hV_q'_open, _,
      hG_cd, hΨ_maps', hG_maps', hGΨ, hΨG⟩ :=
    exists_smooth_local_inverse3 isOpen_ball hΨ_cd h0_Uz hdet_Ψ
  have hVq'_sub_Vf : V_q' ⊆ V_f := by
    intro q hq; rw [← hΨG q hq]; exact hΨ_maps_Vf (hU_z'_sub (hG_maps' hq))
  have hq0_Vq' : q₀ ∈ V_q' := by rw [← hΨ0]; exact hΨ_maps' h0_Uz'
  have hGq0 : G q₀ = 0 := by rw [← hΨ0]; exact hGΨ 0 h0_Uz'
  let L_all : VecField4 := fun x => (Flow_z (G (spatialProj4 x))).2
  have hL_all_time : ∀ q : Vec3, ∀ t : ℝ,
      L_all (spacetimePoint4 t q) = L_all (spacetimePoint4 0 q) := fun _ _ => rfl
  have hG_sp_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => G (spatialProj4 x))
      (stationaryCylinder4 V_q') :=
    hG_cd.comp contDiff_spatialProj4.contDiffOn (fun _ hx => hx)
  have hL_all_cd : ∀ μ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L_all x μ) (stationaryCylinder4 V_q') := by
    intro μ
    have hFl : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => Flow_z (G (spatialProj4 x)))
        (stationaryCylinder4 V_q') :=
      hFlow_z_cd.comp hG_sp_cd (fun _ hx => hU_z'_sub (hG_maps' hx))
    exact (((coordCLM4 μ).contDiff.comp contDiff_snd).comp_contDiffOn hFl).congr fun _ _ => rfl
  have hΨ_s_deriv : ∀ (y : Fin 2 → ℝ) (s : ℝ), mkFlowZ y s ∈ U_z' →
      (∀ i : Fin 3, HasDerivAt (fun τ => Ψ (mkFlowZ y τ) i)
        (L_all (spacetimePoint4 0 (Ψ (mkFlowZ y s))) i.succ) s) ∧
      (∀ σ : Fin 4, HasDerivAt (fun τ => L_all (spacetimePoint4 0 (Ψ (mkFlowZ y τ))) σ)
        (-∑ α : Fin 4, ∑ β : Fin 4,
          christoffel4 g (spacetimePoint4 0 (Ψ (mkFlowZ y s))) σ α β *
            L_all (spacetimePoint4 0 (Ψ (mkFlowZ y s))) α *
            L_all (spacetimePoint4 0 (Ψ (mkFlowZ y s))) β) s) := by
    intro y s hzs
    have hzs_Uz : mkFlowZ y s ∈ U_z := hU_z'_sub hzs
    let q_init := (q_plane (mkFlowZ y 0), v₀)
    have hqp_indep : ∀ τ : ℝ, q_plane (mkFlowZ y τ) = q_plane (mkFlowZ y 0) := by
      intro τ; simp [q_plane, mkFlowZ]
    have hq_ball : q_init ∈ ball (q₀, v₀) r_geo := by
      have := hq_plane_ball (mkFlowZ y s) hzs_Uz; rwa [hqp_indep s] at this
    have hs_Ioo : s ∈ Ioo (-ε_geo) ε_geo := by
      simpa [mkFlowZ] using hz2_Ioo (mkFlowZ y s) hzs_Uz
    have hode := (hψ_geo_ode q_init hq_ball s hs_Ioo).2
    have hΨ_eq_all : ∀ τ : ℝ, Ψ (mkFlowZ y τ) = (ψ_geo q_init τ).1 := by
      intro τ
      change (ψ_geo (q_plane (mkFlowZ y τ), v₀) τ).1 = (ψ_geo q_init τ).1
      rw [hqp_indep τ]
    have hL_eq_ev : (fun τ => L_all (spacetimePoint4 0 (Ψ (mkFlowZ y τ)))) =ᶠ[nhds s]
        (fun τ => (ψ_geo q_init τ).2) := by
      have hmk_cont : Continuous (fun τ : ℝ => mkFlowZ y τ) :=
        contDiff_mkFlowZ.continuous.comp (continuous_const.prodMk continuous_id)
      filter_upwards [hmk_cont.continuousAt.preimage_mem_nhds (hU_z'_open.mem_nhds hzs)]
        with τ hτ
      have hsp : spatialProj4 (spacetimePoint4 0 (Ψ (mkFlowZ y τ))) = Ψ (mkFlowZ y τ) :=
        spatialProj4_spacetimePoint4 0 _
      dsimp only [L_all]
      rw [hsp, hGΨ (mkFlowZ y τ) hτ]
      change (ψ_geo (q_plane (mkFlowZ y τ), v₀) τ).2 = (ψ_geo q_init τ).2
      rw [hqp_indep τ]
    have hLs : L_all (spacetimePoint4 0 (Ψ (mkFlowZ y s))) = (ψ_geo q_init s).2 :=
      hL_eq_ev.self_of_nhds
    constructor
    · intro i
      have hi : HasDerivAt (fun τ => (ψ_geo q_init τ).1 i) ((F_geo (ψ_geo q_init s)).1 i) s :=
        ((coordCLM3 i).comp (ContinuousLinearMap.fst ℝ Vec3 Vec4)).hasFDerivAt.comp_hasDerivAt
          s hode
      simp only [← hΨ_eq_all] at hi
      have hFi : (F_geo (ψ_geo q_init s)).1 i =
          L_all (spacetimePoint4 0 (Ψ (mkFlowZ y s))) i.succ := by
        dsimp [F_geo, spatialProj4]; rw [hLs]
      rwa [hFi] at hi
    · intro σ
      have hσ : HasDerivAt (fun τ => (ψ_geo q_init τ).2 σ) ((F_geo (ψ_geo q_init s)).2 σ) s :=
        ((coordCLM4 σ).comp (ContinuousLinearMap.snd ℝ Vec3 Vec4)).hasFDerivAt.comp_hasDerivAt
          s hode
      have hσ' : HasDerivAt (fun τ => L_all (spacetimePoint4 0 (Ψ (mkFlowZ y τ))) σ)
          ((F_geo (ψ_geo q_init s)).2 σ) s :=
        hσ.congr_of_eventuallyEq (hL_eq_ev.fun_comp (fun v : Vec4 => v σ))
      have hFσ : (F_geo (ψ_geo q_init s)).2 σ =
          -∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g (spacetimePoint4 0 (Ψ (mkFlowZ y s))) σ α β *
              L_all (spacetimePoint4 0 (Ψ (mkFlowZ y s))) α *
              L_all (spacetimePoint4 0 (Ψ (mkFlowZ y s))) β := by
        dsimp [F_geo]; rw [← hΨ_eq_all s, ← hLs]
      rwa [hFσ] at hσ'
  have hL_all_geod : ∀ x ∈ stationaryCylinder4 V_q', covDerivVec4 g L_all L_all x = 0 := by
    intro x hx
    let q := spatialProj4 x
    have hq_Vq' : q ∈ V_q' := hx
    let z := G q
    have hz_Uz' : z ∈ U_z' := hG_maps' hq_Vq'
    have hΨz : Ψ z = q := hΨG q hq_Vq'
    have hmk_z : mkFlowZ (projFlowY z) (z 2) ∈ U_z' := by rwa [mkFlowZ_eta z]
    obtain ⟨hγ_d, hL_d⟩ := hΨ_s_deriv (projFlowY z) (z 2) hmk_z
    ext σ
    have hU_Vq'_open : IsOpen (stationaryCylinder4 V_q') := isOpen_stationaryCylinder4 hV_q'_open
    have hx_eq : x = spacetimePoint4 (x 0) (Ψ (mkFlowZ (projFlowY z) (z 2))) := by
      rw [mkFlowZ_eta z, hΨz]; exact (spacetimePoint4_eta x).symm
    have hL_diff : DifferentiableAt ℝ (fun w => L_all w σ)
        (spacetimePoint4 (x 0) (Ψ (mkFlowZ (projFlowY z) (z 2)))) := by
      rw [← hx_eq]
      exact (((hL_all_cd σ).contDiffAt (hU_Vq'_open.mem_nhds hx)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hchain := hasDerivAt_fiber_of_time_indep hV_q'_open
      (fun r _ τ => congr_fun (hL_all_time r τ) σ)
      (by rw [mkFlowZ_eta z, hΨz]; exact hq_Vq')
      hγ_d (x 0) hL_diff
    have heq_d := hchain.unique (hL_d σ)
    rw [mkFlowZ_eta z, hΨz] at heq_d
    have hxt : x = spacetimePoint4 (x 0) q := (spacetimePoint4_eta x).symm
    unfold covDerivVec4 covDerivAlongVec4
    simp only [Pi.zero_apply]
    rw [hxt, hL_all_time q (x 0), heq_d]
    have hq_amb : q ∈ W_amb := hV_f_sub (hVq'_sub_Vf hq_Vq')
    simp_rw [hchris_time q hq_amb (x 0)]
    simp only [Fin.sum_univ_four]
    ring
  have hLf0 : dirDeriv4 f p₀ (L_all p₀) = |a₀| := by
    have hLp0 : L_all p₀ = v₀ := by
      have hsp0 : spatialProj4 p₀ = q₀ := spatialProj4_spacetimePoint4 0 q₀
      have hqp0 : q_plane 0 = q₀ := by simp [q_plane]
      have hz20 : ((0 : Vec3) 2) = 0 := rfl
      dsimp [L_all]
      rw [hsp0, hGq0]
      change (ψ_geo (q_plane 0, v₀) ((0 : Vec3) 2)).2 = v₀
      rw [hqp0, hz20, hψ_geo0 (q₀, v₀) (mem_ball_self hr_geo)]
    rw [hLp0]
    unfold dirDeriv4
    simp only [v₀, Pi.smul_apply, basisVec4, smul_eq_mul]
    rw [Finset.sum_eq_single i₀.succ]
    · simp; exact hsgn₀_mul
    · intro μ _ hμ; simp [hμ]
    · intro h; exact absurd (Finset.mem_univ _) h
  let Lf_q : Vec3 → ℝ := fun q => dirDeriv4 f (spacetimePoint4 0 q) (L_all (spacetimePoint4 0 q))
  have hLf_q_cont : ContinuousOn Lf_q V_q' := by
    unfold Lf_q dirDeriv4
    refine continuousOn_finsetSum _ fun μ _ => ?_
    have hLm : ContinuousOn (fun q => L_all (spacetimePoint4 0 q) μ) V_q' :=
      (hL_all_cd μ).continuousOn.comp contDiff_spacetimePoint4_zero.continuous.continuousOn
        (fun _ hq => by simpa [stationaryCylinder4] using hq)
    have hfm : ContinuousOn (fun q => pderiv4 μ f (spacetimePoint4 0 q)) V_q' :=
      (contDiffOn_pderiv4_top μ hUV_open hf_cd).continuousOn.comp
        contDiff_spacetimePoint4_zero.continuous.continuousOn
        (fun _ hq => by simpa [stationaryCylinder4] using hVq'_sub_Vf hq)
    exact hLm.mul hfm
  let U_z'' : Set Vec3 := {z ∈ U_z' | |a₀| / 2 < Lf_q (Ψ z)}
  have hU_z''_open : IsOpen U_z'' := by
    have hcont : ContinuousOn (fun z => Lf_q (Ψ z)) U_z' :=
      hLf_q_cont.comp (hΨ_cd.continuousOn.mono hU_z'_sub) hΨ_maps'
    exact hcont.isOpen_inter_preimage hU_z'_open isOpen_Ioi
  have h0_Uz'' : (0 : Vec3) ∈ U_z'' := by
    refine ⟨h0_Uz', ?_⟩
    rw [hΨ0]; change |a₀| / 2 < dirDeriv4 f p₀ (L_all p₀); rw [hLf0]; linarith
  obtain ⟨r_box, hr_box_pos, hball_Uz''⟩ := Metric.isOpen_iff.mp hU_z''_open 0 h0_Uz''
  let r_y1 : ℝ := r_box / 2
  let δ₁ : ℝ := r_box / 2
  have hr_y1_pos : 0 < r_y1 := half_pos hr_box_pos
  have hδ₁_pos : 0 < δ₁ := half_pos hr_box_pos
  have hmkZ_in_Uz'' : ∀ y ∈ ball (0 : Fin 2 → ℝ) r_y1, ∀ s ∈ Ioo (-δ₁) δ₁,
      mkFlowZ y s ∈ U_z'' := by
    intro y hy s hs
    apply hball_Uz''
    rw [mem_ball_zero_iff, pi_norm_lt_iff hr_box_pos]
    intro k
    have hy_norm : ‖y‖ < r_box / 2 := mem_ball_zero_iff.mp hy
    fin_cases k
    · exact lt_trans (lt_of_le_of_lt (norm_le_pi_norm y 0) hy_norm) (half_lt_self hr_box_pos)
    · exact lt_trans (lt_of_le_of_lt (norm_le_pi_norm y 1) hy_norm) (half_lt_self hr_box_pos)
    · exact lt_trans (abs_lt.mpr hs) (half_lt_self hr_box_pos)
  have hf_strict_mono : ∀ y ∈ ball (0 : Fin 2 → ℝ) r_y1,
      StrictMonoOn (fun s => f (spacetimePoint4 0 (Ψ (mkFlowZ y s)))) (Ioo (-δ₁) δ₁) := by
    intro y hy
    have hf_s : ∀ s ∈ Ioo (-δ₁) δ₁,
        HasDerivAt (fun τ => f (spacetimePoint4 0 (Ψ (mkFlowZ y τ))))
          (Lf_q (Ψ (mkFlowZ y s))) s ∧
        |a₀| / 2 < Lf_q (Ψ (mkFlowZ y s)) := by
      intro s hs
      have hzs'' := hmkZ_in_Uz'' y hy s hs
      obtain ⟨hγ_d, _⟩ := hΨ_s_deriv y s hzs''.1
      have hq_Vf : Ψ (mkFlowZ y s) ∈ V_f := hVq'_sub_Vf (hΨ_maps' hzs''.1)
      have hf_diff : DifferentiableAt ℝ f (spacetimePoint4 0 (Ψ (mkFlowZ y s))) :=
        ((hf_cd.contDiffAt (hUV_open.mem_nhds (by simpa [stationaryCylinder4] using hq_Vf))).of_le
          (by simp)).differentiableAt one_ne_zero
      exact ⟨hasDerivAt_fiber_of_time_indep hV_f hf_time hq_Vf hγ_d 0 hf_diff, hzs''.2⟩
    refine strictMonoOn_of_deriv_pos (convex_Ioo (-δ₁) δ₁) ?_ ?_
    · intro s hs
      exact (hf_s s hs).1.differentiableAt.continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ioo] at hs
      rw [(hf_s s hs).1.deriv]
      exact lt_trans (half_pos ha₀_abs_pos) (hf_s s hs).2
  have hq_box_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (Fin 2 → ℝ) × ℝ => Ψ (mkFlowZ p.1 p.2))
      (ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁) :=
    (hΨ_cd.mono hU_z'_sub).comp contDiff_mkFlowZ.contDiffOn
      (fun p hp => (hmkZ_in_Uz'' p.1 hp.1 p.2 hp.2).1)
  refine ⟨V_q', Ψ, G, L_all, r_y1, δ₁, hV_q'_open, hq0_Vq', hVq'_sub_Vf,
    hr_y1_pos, hδ₁_pos, hΨ0, hGq0, hG_cd, hq_box_cd,
    fun y hy s hs => ⟨hΨ_maps' (hmkZ_in_Uz'' y hy s hs).1, hGΨ _ (hmkZ_in_Uz'' y hy s hs).1⟩,
    hΨG, hL_all_cd, hL_all_time, hL_all_geod,
    fun y hy s hs => (hΨ_s_deriv y s (hmkZ_in_Uz'' y hy s hs).1).1,
    hf_strict_mono,
    by
      have h0p := h0_Uz''.2
      rw [hΨ0] at h0p
      exact lt_trans (half_pos ha₀_abs_pos) h0p⟩

lemma raise_covectorLower4_eq {g : Sym2Field4} {X : VecField4} {x : Vec4}
    (hdet : (g x).det ≠ 0) (ρ : Fin 4) :
    ∑ ν : Fin 4, (g x)⁻¹ ρ ν * covectorLower4 g X x ν = X x ρ := by
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr hdet
  have hmul := Matrix.nonsing_inv_mul (g x) hu
  unfold covectorLower4
  calc
    ∑ ν : Fin 4, (g x)⁻¹ ρ ν * (∑ σ : Fin 4, g x ν σ * X x σ)
      = ∑ σ : Fin 4, (((g x)⁻¹ * g x) ρ σ) * X x σ := by
          simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun σ _ => by ring
    _ = X x ρ := by rw [hmul]; simp [Matrix.one_apply]

lemma geod_second_covDeriv_comb4
    (L : Vec4) (dL : Fin 4 → Fin 4 → ℝ) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (F : Fin 4 → Fin 4 → ℝ) (dF : Fin 4 → Fin 4 → ℝ) (μ : Fin 4)
    (hgeod : ∀ τ : Fin 4, (∑ α : Fin 4, L α * dL α τ) =
      -∑ α : Fin 4, ∑ β : Fin 4, Γ τ α β * L α * L β) :
    (∑ α : Fin 4, L α * ∑ β : Fin 4, (dL α β * F β μ + L β * dF α β)) -
      (∑ ν : Fin 4, (∑ α : Fin 4, L α * Γ ν α μ) * (∑ β : Fin 4, L β * F β ν)) =
    ∑ α : Fin 4, ∑ β : Fin 4, L α * L β *
      (dF α β - ∑ τ : Fin 4, (Γ τ α β * F τ μ + Γ τ α μ * F β τ)) := by
  have h1 : (∑ α : Fin 4, L α * ∑ β : Fin 4, (dL α β * F β μ + L β * dF α β)) =
      (∑ τ : Fin 4, (∑ α : Fin 4, L α * dL α τ) * F τ μ) +
      (∑ α : Fin 4, ∑ β : Fin 4, L α * L β * dF α β) := by
    simp_rw [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun α _ => by ring
    · exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  rw [h1]
  simp_rw [hgeod]
  have h2 : (∑ τ : Fin 4, (-∑ α : Fin 4, ∑ β : Fin 4, Γ τ α β * L α * L β) * F τ μ) =
      -∑ α : Fin 4, ∑ β : Fin 4, ∑ τ : Fin 4, L α * L β * (Γ τ α β * F τ μ) := by
    simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun τ _ => by ring
  have h3 : (∑ ν : Fin 4, (∑ α : Fin 4, L α * Γ ν α μ) * (∑ β : Fin 4, L β * F β ν)) =
      ∑ α : Fin 4, ∑ β : Fin 4, ∑ τ : Fin 4, L α * L β * (Γ τ α μ * F β τ) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun τ _ => by ring
  rw [h2, h3]
  simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  ring

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.zero {U : Set Vec4} {ι : Type*} [Fintype ι]
    (fs : ι → Vec4 → ℝ) : IsSmoothLinCombOn U fs (fun _ => 0) :=
  ⟨fun _ _ => 0, fun _ => contDiffOn_const, fun _ _ => by simp⟩

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.basis {U : Set Vec4} {ι : Type*} [Fintype ι]
    (fs : ι → Vec4 → ℝ) (m₀ : ι) : IsSmoothLinCombOn U fs (fs m₀) := by
  classical
  refine ⟨fun m _ => if m = m₀ then 1 else 0, fun _ => contDiffOn_const, fun x _ => ?_⟩
  simp

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.congr {U : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {φ ψ : Vec4 → ℝ}
    (hφ : IsSmoothLinCombOn U fs φ) (heq : ∀ x ∈ U, ψ x = φ x) :
    IsSmoothLinCombOn U fs ψ := by
  rcases hφ with ⟨c, hc, hval⟩
  exact ⟨c, hc, fun x hx => (heq x hx).trans (hval x hx)⟩

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.add {U : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {φ ψ : Vec4 → ℝ}
    (hφ : IsSmoothLinCombOn U fs φ) (hψ : IsSmoothLinCombOn U fs ψ) :
    IsSmoothLinCombOn U fs (fun x => φ x + ψ x) := by
  rcases hφ with ⟨c₁, hc₁, hv₁⟩
  rcases hψ with ⟨c₂, hc₂, hv₂⟩
  refine ⟨fun m x => c₁ m x + c₂ m x, fun m => (hc₁ m).add (hc₂ m), fun x hx => ?_⟩
  dsimp only; rw [hv₁ x hx, hv₂ x hx, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.neg {U : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {φ : Vec4 → ℝ}
    (hφ : IsSmoothLinCombOn U fs φ) :
    IsSmoothLinCombOn U fs (fun x => -φ x) := by
  rcases hφ with ⟨c, hc, hv⟩
  refine ⟨fun m x => -c m x, fun m => (hc m).neg, fun x hx => ?_⟩
  dsimp only; rw [hv x hx, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.sub {U : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {φ ψ : Vec4 → ℝ}
    (hφ : IsSmoothLinCombOn U fs φ) (hψ : IsSmoothLinCombOn U fs ψ) :
    IsSmoothLinCombOn U fs (fun x => φ x - ψ x) := by
  simpa [sub_eq_add_neg] using hφ.add hψ.neg

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.smul_smooth {U : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {a φ : Vec4 → ℝ}
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a U) (hφ : IsSmoothLinCombOn U fs φ) :
    IsSmoothLinCombOn U fs (fun x => a x * φ x) := by
  rcases hφ with ⟨c, hc, hv⟩
  refine ⟨fun m x => a x * c m x, fun m => ha.mul (hc m), fun x hx => ?_⟩
  dsimp only; rw [hv x hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.mul_smooth {U : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {φ a : Vec4 → ℝ}
    (hφ : IsSmoothLinCombOn U fs φ) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a U) :
    IsSmoothLinCombOn U fs (fun x => φ x * a x) :=
  (hφ.smul_smooth ha).congr fun _ _ => mul_comm _ _

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.sum {U : Set Vec4} {ι κ : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} (S : Finset κ) {Φ : κ → Vec4 → ℝ}
    (hΦ : ∀ k ∈ S, IsSmoothLinCombOn U fs (Φ k)) :
    IsSmoothLinCombOn U fs (fun x => ∑ k ∈ S, Φ k x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using IsSmoothLinCombOn.zero fs
  | @insert k₀ S hk₀ ih =>
    have h1 := hΦ k₀ (Finset.mem_insert_self k₀ S)
    have h2 := ih (fun k hk => hΦ k (Finset.mem_insert_of_mem hk))
    refine (h1.add h2).congr fun x _ => ?_
    rw [Finset.sum_insert hk₀]

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.map_basis {U : Set Vec4} {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂]
    {fs : ι₁ → Vec4 → ℝ} {gs : ι₂ → Vec4 → ℝ} {φ : Vec4 → ℝ}
    (hfg : ∀ m : ι₁, IsSmoothLinCombOn U gs (fs m))
    (hφ : IsSmoothLinCombOn U fs φ) :
    IsSmoothLinCombOn U gs φ := by
  rcases hφ with ⟨c, hc, hv⟩
  refine (IsSmoothLinCombOn.sum Finset.univ (Φ := fun m x => c m x * fs m x)
    fun m _ => (hfg m).smul_smooth (hc m)).congr fun x hx => hv x hx

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.pderiv4_jet {U : Set Vec4} (hU : IsOpen U)
    {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ}
    (hfs_diff : ∀ m : ι, DifferentiableOn ℝ (fs m) U)
    {φ : Vec4 → ℝ} (hφ : IsSmoothLinCombOn U fs φ) (γ : Fin 4) :
    IsSmoothLinCombOn U
      (fun p : ι × Option (Fin 4) =>
        match p.2 with
        | none => fs p.1
        | some μ => pderiv4 μ (fs p.1))
      (pderiv4 γ φ) := by
  let gs : ι × Option (Fin 4) → Vec4 → ℝ := fun p =>
    match p.2 with
    | none => fs p.1
    | some μ => pderiv4 μ (fs p.1)
  rcases hφ with ⟨c, hc, hv⟩
  have hterm : ∀ m : ι, IsSmoothLinCombOn U gs (fun x =>
      pderiv4 γ (c m) x * fs m x + c m x * pderiv4 γ (fs m) x) := by
    intro m
    have h1 : IsSmoothLinCombOn U gs (fun x => pderiv4 γ (c m) x * fs m x) :=
      (IsSmoothLinCombOn.basis gs (m, none)).smul_smooth
        (contDiffOn_pderiv4_top γ hU (hc m))
    have h2 : IsSmoothLinCombOn U gs (fun x => c m x * pderiv4 γ (fs m) x) :=
      (IsSmoothLinCombOn.basis gs (m, some γ)).smul_smooth (hc m)
    exact h1.add h2
  refine (IsSmoothLinCombOn.sum Finset.univ (fun m _ => hterm m)).congr fun x hx => ?_
  have hev : φ =ᶠ[nhds x] (fun y => ∑ m : ι, c m y * fs m y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hv y hy
  have hc_d : ∀ m : ι, DifferentiableAt ℝ (c m) x := fun m =>
    (((hc m).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hf_d : ∀ m : ι, DifferentiableAt ℝ (fs m) x := fun m =>
    (hfs_diff m).differentiableAt (hU.mem_nhds hx)
  rw [pderiv4_eq_of_eventuallyEq hev γ,
      pderiv4_sum Finset.univ (fun m _ => (hc_d m).fun_mul (hf_d m)) γ]
  exact Finset.sum_congr rfl fun m _ => pderiv4_mul (hc_d m) (hf_d m) γ

lemma dirDeriv4_pderiv4_comm_vecField
    {U : Set Vec4} (hU : IsOpen U) {L : VecField4} {φ : Vec4 → ℝ}
    (hL_cd : ∀ ρ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => L y ρ) U)
    (hφ_cd : ContDiffOn ℝ 2 φ U)
    {x : Vec4} (hx : x ∈ U) (γ : Fin 4) :
    dirDeriv4 (pderiv4 γ φ) x (L x) =
      pderiv4 γ (fun y => dirDeriv4 φ y (L y)) x -
        ∑ ρ : Fin 4, pderiv4 γ (fun y => L y ρ) x * pderiv4 ρ φ x := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.dirDeriv4_pderiv4_comm_vecField hU hL_cd hφ_cd hx γ

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.abs_le_on_compact
    {U K : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {φ : Vec4 → ℝ}
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hφ : IsSmoothLinCombOn U fs φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, |φ x| ≤ C * ∑ m : ι, |fs m x| := by
  rcases hφ with ⟨c, hc, hv⟩
  by_cases hKne : K.Nonempty
  · let C_fn : Vec4 → ℝ := fun x => ∑ m : ι, |c m x|
    have hC_cont : ContinuousOn C_fn K :=
      continuousOn_finsetSum Finset.univ fun m _ =>
        ((hc m).continuousOn.mono hKU).abs
    obtain ⟨x_max, hx_max_K, hx_max⟩ := hK.exists_isMaxOn hKne hC_cont
    refine ⟨max 0 (C_fn x_max), le_max_left _ _, fun x hx => ?_⟩
    rw [hv x (hKU hx)]
    calc
      |∑ m : ι, c m x * fs m x|
          ≤ ∑ m : ι, |c m x * fs m x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m : ι, |c m x| * |fs m x| :=
          Finset.sum_congr rfl fun m _ => abs_mul _ _
      _ ≤ ∑ m : ι, max 0 (C_fn x_max) * |fs m x| := by
          refine Finset.sum_le_sum fun m _ =>
            mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have hm_le : |c m x| ≤ C_fn x :=
            Finset.single_le_sum (fun m' _ => abs_nonneg (c m' x)) (Finset.mem_univ m)
          exact le_trans (le_trans hm_le (hx_max hx)) (le_max_right _ _)
      _ = max 0 (C_fn x_max) * ∑ m : ι, |fs m x| := (Finset.mul_sum _ _ _).symm
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨0, le_rfl, fun x hx => by rw [hKne] at hx; exact False.elim hx⟩

lemma dirDeriv4_contract_vec_tensor1
    {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U)
    {L : VecField4} {v : Tensor04 1}
    (hL : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun y => L y μ) U)
    (hv : ∀ γ : Fin 1 → Fin 4, ContDiffOn ℝ 1 (fun y => v y γ) U)
    {x : Vec4} (hx : x ∈ U) :
    dirDeriv4 (fun y => ∑ β : Fin 4, L y β * v y ![β]) x (L x) =
      (∑ β : Fin 4, covDerivVec4 g L L x β * v x ![β]) +
      (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β * covDeriv04 g 1 v x ![μ, β]) := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.dirDeriv4_contract_vec_tensor1 hg hL hv hx

lemma dirDeriv4_contract_vec_tensor2
    {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U)
    {L : VecField4} {T : Tensor04 2}
    (hL : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun y => L y μ) U)
    (hT : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ 1 (fun y => T y γ) U)
    {x : Vec4} (hx : x ∈ U) (α : Fin 4) :
    dirDeriv4 (fun y => ∑ β : Fin 4, L y β * T y ![α, β]) x (L x) -
      ∑ τ : Fin 4, (∑ μ : Fin 4, L x μ * christoffel4 g x τ μ α) *
        (∑ β : Fin 4, L x β * T x ![τ, β]) =
      (∑ β : Fin 4, covDerivVec4 g L L x β * T x ![α, β]) +
      (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β * covDeriv04 g 2 T x ![μ, α, β]) := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.dirDeriv4_contract_vec_tensor2 hg hL hT hx α

lemma pderiv4_double_contract_vec_tensor2
    {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U)
    {L : VecField4} {S : Tensor04 2}
    (hL : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun y => L y μ) U)
    (hS : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ 1 (fun y => S y γ) U)
    {x : Vec4} (hx : x ∈ U) (α : Fin 4) :
    pderiv4 α (fun y => ∑ μ : Fin 4, ∑ β : Fin 4, L y μ * L y β * S y ![μ, β]) x =
      ∑ μ : Fin 4, ∑ β : Fin 4,
        (covDerivVecSlot4 g L x μ α * L x β * S x ![μ, β] +
         L x μ * covDerivVecSlot4 g L x β α * S x ![μ, β] +
         L x μ * L x β * covDeriv04 g 2 S x ![α, μ, β]) := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.pderiv4_double_contract_vec_tensor2 hg hL hS hx α

/-! Reuse the exact established Ionescu–Klainerman identities on the shared
    four-dimensional Killing-transport tensors. -/

lemma ikPi4_and_omega_from_ikB4
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    {Z : VecField4} {ω_skew : Sym2Field4}
    (hω_skew : ∀ y ∈ U, ∀ α β : Fin 4, ω_skew y β α = -ω_skew y α β)
    {x : Vec4} (hx : x ∈ U) (α β : Fin 4) :
    lieDerivMetric4 Z g x α β = ikB4 g Z ω_skew x ![α, β] + ikB4 g Z ω_skew x ![β, α] ∧
    ω_skew x α β = ikB4 g Z ω_skew x ![α, β] - ikB4 g Z ω_skew x ![β, α] := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.ikPi4_and_omega_from_ikB4 hg hω_skew hx α β

lemma ik_lemma_2_8_wave_W
    {g : Sym2Field4} {U : Set Vec4}
    (hg_vac : SatisfiesEinsteinVacuum4 g U)
    (L Z : VecField4) {ω_skew : Sym2Field4}
    (hZ : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Z y μ) U)
    (hω : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ω_skew y α β) U)
    (hω_skew : ∀ y ∈ U, ∀ α β : Fin 4, ω_skew y β α = -ω_skew y α β)
    (α : Fin 4 → Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (waveOp4 g (fun y => ikW4 g Z ω_skew y α)) := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.ik_lemma_2_8_wave_W hg_vac L Z hZ hω hω_skew α

lemma mem_ikFullJet_of_mem_ikZeroJet {U : Set Vec4}
    {g : Sym2Field4} {L Z : VecField4} {ω_skew : Sym2Field4} {φ : Vec4 → ℝ}
    (hφ : IsSmoothLinCombOn U (ikZeroJetField4 g L Z ω_skew) φ) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew) φ := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.mem_ikFullJet_of_mem_ikZeroJet hφ

lemma ik_lemma_2_7_transport_of_orthogonality
    {W_amb V_f W_loc : Set Vec3}
    (_hW_amb : IsOpen W_amb) (hW_loc : IsOpen W_loc)
    (hV_f_sub : V_f ⊆ W_amb) (hW_loc_sub : W_loc ⊆ V_f)
    {g : Sym2Field4}
    (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W_amb))
    {L Z_ext : VecField4} {ω_skew : Sym2Field4}
    (hL_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L x μ) (stationaryCylinder4 W_loc))
    (hZ_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z_ext x μ) (stationaryCylinder4 W_loc))
    (hω_cd : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ω_skew x α β) (stationaryCylinder4 W_loc))
    (hL_geod : ∀ x ∈ stationaryCylinder4 W_loc, covDerivVec4 g L L x = 0)
    (hω_skew : ∀ x ∈ stationaryCylinder4 W_loc, ∀ α β : Fin 4, ω_skew x β α = -ω_skew x α β)
    (hZ_jacobi : ∀ x ∈ stationaryCylinder4 W_loc, ∀ μ : Fin 4,
      ∑ α : Fin 4, ∑ β : Fin 4, L x α * L x β * covDeriv2Covec4 g Z_ext x α β μ =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
          L x α * L x β * riemannLow4 g x μ β α ρ * Z_ext x ρ)
    (hω_transport : ∀ x ∈ stationaryCylinder4 W_loc, ∀ α β : Fin 4,
      covDerivSym2Along4 g (L x) ω_skew x α β =
        ∑ ρ : Fin 4,
          (lieDerivMetric4 Z_ext g x α ρ * covDerivVecSlot4 g L x ρ β -
           lieDerivMetric4 Z_ext g x β ρ * covDerivVecSlot4 g L x ρ α))
    (h28 : ∀ x ∈ stationaryCylinder4 W_loc, ∀ α : Fin 4,
      ∑ β : Fin 4, L x β * lieDerivMetric4 Z_ext g x α β = 0)
    (b_idx : ikBaseTransIdx4) :
    IsSmoothLinCombOn (stationaryCylinder4 W_loc)
      (ikZeroJetField4 g L Z_ext ω_skew)
      (fun x => dirDeriv4 (ikBaseTransField4 g L Z_ext ω_skew b_idx) x (L x)) := by
  exact TruthMines.DegenerateErgoregionKillingExtension.KillingTransport.ik_lemma_2_7_transport_of_orthogonality _hW_amb hW_loc hV_f_sub hW_loc_sub hg hL_cd hZ_cd hω_cd hL_geod hω_skew hZ_jacobi hω_transport h28 b_idx

private lemma contDiffOn_covHessEntry4 {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) {φ : Vec4 → ℝ}
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ U) (α β : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => covHessEntry4 g φ x α β) U := by
  unfold covHessEntry4
  have hdet : ∀ x ∈ U, (g x).det ≠ 0 := fun x hx => ne_of_lt (hg.lorentzian x hx).det_neg
  exact (contDiffOn_pderiv4_top α hg.open_domain
    (contDiffOn_pderiv4_top β hg.open_domain hφ)).sub
    (ContDiffOn.sum fun σ _ =>
      (contDiffOn_christoffel4 hg.open_domain hg.smooth hdet σ α β).mul
        (contDiffOn_pderiv4_top σ hg.open_domain hφ))

lemma contDiffOn_waveOp4 {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) {φ : Vec4 → ℝ}
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (waveOp4 g φ) U := by
  have heq : waveOp4 g φ =
      fun x => ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ α β * covHessEntry4 g φ x α β := by
    ext x; rfl
  rw [heq]
  exact ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
    (contDiffOn_inv_metric_entry4 hg α β).mul (contDiffOn_covHessEntry4 hg hφ α β)

lemma exists_uniform_lipschitz_family_on_closedCube4
    {ι : Type*} [Fintype ι] {U : Set Vec4} (hU : IsOpen U)
    {p₀ : Vec4} {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (hK : closedCube4 p₀ R₀ ⊆ U)
    (F : ι → Vec4 → ℝ) (hF : ∀ i : ι, ContDiffOn ℝ (⊤ : ℕ∞) (F i) U) :
    ∃ B : ℝ, 1 ≤ B ∧
      (∀ i : ι, ∀ x ∈ closedCube4 p₀ R₀, |F i x| ≤ B) ∧
      (∀ i : ι, ∀ x ∈ closedCube4 p₀ R₀, |F i x - F i p₀| ≤ B * ‖x - p₀‖) := by
  have heach : ∀ i : ι, ∃ M : ℝ, 1 ≤ M ∧
      (∀ x ∈ closedCube4 p₀ R₀, |F i x| ≤ M) ∧
      (∀ x ∈ closedCube4 p₀ R₀, |F i x - F i p₀| ≤ M * ‖x - p₀‖) :=
    fun i => lipschitz_sub_center_on_closedCube4 hU hR₀ hK (hF i)
  choose M hM1 hMb hMlip using heach
  refine ⟨1 + ∑ i : ι, M i, ?_, ?_, ?_⟩
  · have : 0 ≤ ∑ i : ι, M i := Finset.sum_nonneg fun i _ => le_trans zero_le_one (hM1 i)
    linarith
  · intro i x hx
    have hi : M i ≤ ∑ j : ι, M j :=
      Finset.single_le_sum (fun j _ => le_trans zero_le_one (hM1 j)) (Finset.mem_univ i)
    linarith [hMb i x hx]
  · intro i x hx
    have hi : M i ≤ 1 + ∑ j : ι, M j := by
      have := Finset.single_le_sum (fun j _ => le_trans zero_le_one (hM1 j)) (Finset.mem_univ i)
      linarith
    exact (hMlip i x hx).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))

lemma dirDeriv4_mul4 {η H : Vec4 → ℝ} {x : Vec4}
    (hη : DifferentiableAt ℝ η x) (hH : DifferentiableAt ℝ H x) (V : Vec4) :
    dirDeriv4 (fun y => η y * H y) x V = η x * dirDeriv4 H x V + dirDeriv4 η x V * H x := by
  unfold dirDeriv4
  simp_rw [pderiv4_mul hη hH]
  simp only [Fin.sum_univ_four]; ring

lemma waveOp4_mul4 {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) {η G : Vec4 → ℝ} {x : Vec4}
    (hx : x ∈ U) (hη : ContDiffAt ℝ 2 η x) (hG : ContDiffAt ℝ 2 G x) :
    waveOp4 g (fun y => η y * G y) x =
      η x * waveOp4 g G x + (2 * gradPair4 g η G x + waveOp4 g η x * G x) := by
  have hev1 : ∀ ν : Fin 4,
      pderiv4 ν (fun y => η y * G y) =ᶠ[𝓝 x]
        fun y => pderiv4 ν η y * G y + η y * pderiv4 ν G y := by
    intro ν
    filter_upwards [hη.eventually (by simp), hG.eventually (by simp)] with y hyη hyG
    exact pderiv4_mul ((hyη.of_le one_le_two).differentiableAt one_ne_zero)
      ((hyG.of_le one_le_two).differentiableAt one_ne_zero) ν
  have hp1 : ∀ ν : Fin 4,
      pderiv4 ν (fun y => η y * G y) x = pderiv4 ν η x * G x + η x * pderiv4 ν G x :=
    fun ν => (hev1 ν).self_of_nhds
  have hp2 : ∀ μ ν : Fin 4,
      pderiv4 μ (pderiv4 ν (fun y => η y * G y)) x =
        pderiv4 μ (pderiv4 ν η) x * G x + pderiv4 ν η x * pderiv4 μ G x +
        pderiv4 μ η x * pderiv4 ν G x + η x * pderiv4 μ (pderiv4 ν G) x := by
    intro μ ν
    rw [pderiv4_eq_of_eventuallyEq (hev1 ν) μ]
    have hdη : DifferentiableAt ℝ η x := (hη.of_le one_le_two).differentiableAt one_ne_zero
    have hdG : DifferentiableAt ℝ G x := (hG.of_le one_le_two).differentiableAt one_ne_zero
    have hdpη : DifferentiableAt ℝ (pderiv4 ν η) x :=
      (contDiffAt_pderiv4 (n := 1) ν hη (by norm_num)).differentiableAt one_ne_zero
    have hdpG : DifferentiableAt ℝ (pderiv4 ν G) x :=
      (contDiffAt_pderiv4 (n := 1) ν hG (by norm_num)).differentiableAt one_ne_zero
    rw [pderiv4_add (hdpη.fun_mul hdG) (hdη.fun_mul hdpG) μ,
        pderiv4_mul hdpη hdG μ, pderiv4_mul hdη hdpG μ]
    ring
  have his : ∀ p q : Fin 4, (g x)⁻¹ p q = (g x)⁻¹ q p := fun p q => by
    have := congr_fun (congr_fun (isSymm_inv_of_isSymm4 (hg.lorentzian x hx).symm) q) p
    simpa [Matrix.transpose_apply] using this
  have hpair_swap :
      (∑ μ : Fin 4, ∑ ν : Fin 4, (g x)⁻¹ μ ν * (pderiv4 ν η x * pderiv4 μ G x)) =
        gradPair4 g η G x := by
    unfold gradPair4; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [his ν μ]; ring
  unfold waveOp4
  simp_rw [hp2, hp1]
  have hterm : ∀ μ ν : Fin 4,
      (g x)⁻¹ μ ν *
        (pderiv4 μ (pderiv4 ν η) x * G x + pderiv4 ν η x * pderiv4 μ G x +
         pderiv4 μ η x * pderiv4 ν G x + η x * pderiv4 μ (pderiv4 ν G) x -
         ∑ σ : Fin 4, christoffel4 g x σ μ ν * (pderiv4 σ η x * G x + η x * pderiv4 σ G x)) =
      (η x * ((g x)⁻¹ μ ν * (pderiv4 μ (pderiv4 ν G) x -
          ∑ σ : Fin 4, christoffel4 g x σ μ ν * pderiv4 σ G x)) +
       (g x)⁻¹ μ ν * (pderiv4 ν η x * pderiv4 μ G x)) +
      ((g x)⁻¹ μ ν * pderiv4 μ η x * pderiv4 ν G x +
       ((g x)⁻¹ μ ν * (pderiv4 μ (pderiv4 ν η) x -
          ∑ σ : Fin 4, christoffel4 g x σ μ ν * pderiv4 σ η x)) * G x) := by
    intro μ ν
    simp_rw [show ∀ σ : Fin 4,
        christoffel4 g x σ μ ν * (pderiv4 σ η x * G x + η x * pderiv4 σ G x) =
        G x * (christoffel4 g x σ μ ν * pderiv4 σ η x) +
        η x * (christoffel4 g x σ μ ν * pderiv4 σ G x) from fun _ => by ring]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hpair_swap]; unfold gradPair4; ring

lemma exists_cube_radial_cutoff4 (p₀ : Vec4) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : Vec4 → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) η ∧
      (∀ x : Vec4, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x : Vec4, euclidDistSq4 p₀ x ≤ (1 / 2 : ℝ) * ε ^ 20 → η x = 1) ∧
      (∀ x : Vec4, euclidDistSq4 p₀ x < (1 / 2 : ℝ) * ε ^ 20 →
        (∀ α : Fin 4, pderiv4 α η x = 0) ∧
        (∀ α β : Fin 4, pderiv4 α (pderiv4 β η) x = 0)) ∧
      (∀ (i : Fin 4) (y : Fin 3 → ℝ),
        (∀ᶠ z in 𝓝 (Fin.insertNth i (p₀ i + 2 * ε ^ 10) y), η z = 0) ∧
        (∀ᶠ z in 𝓝 (Fin.insertNth i (p₀ i - 2 * ε ^ 10) y), η z = 0)) := by
  let bump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  let η : Vec4 → ℝ := fun x => bump (euclidDistSq4 p₀ x / ε ^ 20)
  have hε20_pos : 0 < ε ^ 20 := by positivity
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η :=
    (bump.contDiff (n := (⊤ : ℕ∞))).comp ((contDiff_euclidDistSq4 p₀).div_const (ε ^ 20))
  have hη_one : ∀ x : Vec4, euclidDistSq4 p₀ x ≤ (1 / 2 : ℝ) * ε ^ 20 → η x = 1 := by
    intro x hx
    apply bump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero,
        abs_of_nonneg (div_nonneg (euclidDistSq4_nonneg p₀ x) (le_of_lt hε20_pos))]
    change euclidDistSq4 p₀ x / ε ^ 20 ≤ 1 / 2
    rwa [div_le_iff₀ hε20_pos]
  have hη_zero_ge : ∀ z : Vec4, (3 / 4 : ℝ) * ε ^ 20 ≤ euclidDistSq4 p₀ z → η z = 0 := by
    intro z hz
    apply bump.zero_of_le_dist
    rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (div_nonneg (euclidDistSq4_nonneg p₀ z) (le_of_lt hε20_pos))]
    change (3 / 4 : ℝ) ≤ euclidDistSq4 p₀ z / ε ^ 20
    rwa [le_div_iff₀ hε20_pos]
  refine ⟨η, hη_cd, fun x => ⟨bump.nonneg, bump.le_one⟩, hη_one, ?_, ?_⟩
  · intro x hx
    have hopen_in : IsOpen {z : Vec4 | euclidDistSq4 p₀ z < (1 / 2 : ℝ) * ε ^ 20} :=
      isOpen_lt (contDiff_euclidDistSq4 p₀).continuous continuous_const
    have hev1 : η =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [hopen_in.mem_nhds hx] with z hz
      exact hη_one z (le_of_lt hz)
    have hp1_zero : ∀ β : Fin 4, ∀ᶠ z in 𝓝 x, pderiv4 β η z = 0 := by
      intro β
      filter_upwards [hopen_in.mem_nhds hx] with z hz
      have hev_z : η =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
        filter_upwards [hopen_in.mem_nhds hz] with w hw
        exact hη_one w (le_of_lt hw)
      rw [pderiv4_eq_of_eventuallyEq hev_z β, pderiv4_const]
    refine ⟨fun α => (hp1_zero α).self_of_nhds, fun α β => ?_⟩
    have hev_p : pderiv4 β η =ᶠ[𝓝 x] fun _ => (0 : ℝ) := hp1_zero β
    rw [pderiv4_eq_of_eventuallyEq hev_p α, pderiv4_const]
  · intro i y
    have hface_ev : ∀ z₀ : Vec4, |z₀ i - p₀ i| = 2 * ε ^ 10 → ∀ᶠ z in 𝓝 z₀, η z = 0 := by
      intro z₀ hz₀
      have hopen_out : IsOpen {z : Vec4 | ε ^ 10 < |z i - p₀ i|} :=
        isOpen_lt continuous_const (((continuous_apply i).sub continuous_const).abs)
      have hz₀_mem : z₀ ∈ {z : Vec4 | ε ^ 10 < |z i - p₀ i|} := by
        change ε ^ 10 < |z₀ i - p₀ i|
        rw [hz₀]; have : 0 < ε ^ 10 := by positivity
        linarith
      filter_upwards [hopen_out.mem_nhds hz₀_mem] with z hz
      apply hη_zero_ge
      have hi_le : (z i - p₀ i) ^ 2 ≤ euclidDistSq4 p₀ z := by
        unfold euclidDistSq4
        exact Finset.single_le_sum (fun μ _ => sq_nonneg (z μ - p₀ μ)) (Finset.mem_univ i)
      have hsq_gt : ε ^ 20 ≤ (z i - p₀ i) ^ 2 := by
        have hlt : ε ^ 10 ≤ |z i - p₀ i| := le_of_lt hz
        have := pow_le_pow_left₀ (by positivity) hlt 2
        have h20 : (ε ^ 10) ^ 2 = ε ^ 20 := by ring
        rw [sq_abs, h20] at this; exact this
      linarith
    refine ⟨hface_ev _ ?_, hface_ev _ ?_⟩
    · simp [Fin.insertNth_apply_same, abs_of_pos (by positivity : 0 < 2 * ε ^ 10)]
    · have : (p₀ i - 2 * ε ^ 10) - p₀ i = -(2 * ε ^ 10) := by ring
      simp [Fin.insertNth_apply_same, this, abs_of_pos (by positivity : 0 < 2 * ε ^ 10)]

lemma sq_sum_abs_le_card_mul_sum_sq {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    (∑ k : ι, |a k|) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ k : ι, (a k) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) (fun k => |a k|)
  simpa [sq_abs] using h

lemma covDivVec4_const_mul {g : Sym2Field4} (c : ℝ) {X : VecField4} {x : Vec4}
    (hX : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => X y α) x) :
    covDivVec4 g (fun y α => c * X y α) x = c * covDivVec4 g X x := by
  have h := covDivVec4_smul (g := g) (φ := fun _ => c) (differentiableAt_const c) hX
  have hd0 : dirDeriv4 (fun _ : Vec4 => c) x (X x) = 0 := by
    unfold dirDeriv4; simp [pderiv4_const]
  rw [hd0, zero_add] at h
  exact h

lemma covDivVec4_finset_sum {ι : Type*} (s : Finset ι) {g : Sym2Field4}
    {X : ι → VecField4} {x : Vec4}
    (hX : ∀ k ∈ s, ∀ α : Fin 4, DifferentiableAt ℝ (fun y => X k y α) x) :
    covDivVec4 g (fun y α => ∑ k ∈ s, X k y α) x = ∑ k ∈ s, covDivVec4 g (X k) x := by
  unfold covDivVec4 covDerivVecSlot4
  have hp : ∀ α : Fin 4,
      pderiv4 α (fun y => ∑ k ∈ s, X k y α) x =
        ∑ k ∈ s, pderiv4 α (fun y => X k y α) x :=
    fun α => pderiv4_sum s (fun k hk => hX k hk α) α
  simp_rw [hp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

lemma pderiv4_exp_neg_mul4 {f_ε u : Vec4 → ℝ} (lam : ℝ) {x : Vec4}
    (hf : DifferentiableAt ℝ f_ε x) (hu : DifferentiableAt ℝ u x) (μ : Fin 4) :
    pderiv4 μ (fun y => Real.exp (-lam * f_ε y) * u y) x =
      -lam * pderiv4 μ f_ε x * (Real.exp (-lam * f_ε x) * u x) +
      Real.exp (-lam * f_ε x) * pderiv4 μ u x := by
  have hde : DifferentiableAt ℝ (fun z => Real.exp (-lam * f_ε z)) x :=
    (hf.const_mul (-lam)).exp
  have hp_exp : pderiv4 μ (fun z => Real.exp (-lam * f_ε z)) x =
      Real.exp (-lam * f_ε x) * (-lam * pderiv4 μ f_ε x) := by
    unfold pderiv4
    have h1 : HasFDerivAt (fun z => Real.exp (-lam * f_ε z))
        (Real.exp (-lam * f_ε x) • ((-lam) • fderiv ℝ f_ε x)) x :=
      (hf.hasFDerivAt.const_smul (-lam)).exp
    rw [h1.fderiv]; simp [smul_eq_mul]
  rw [pderiv4_mul hde hu μ, hp_exp]; ring

lemma sq_add4_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  have h1 : 0 ≤ (a - b) ^ 2 + (a - c) ^ 2 + (a - d) ^ 2 +
      (b - c) ^ 2 + (b - d) ^ 2 + (c - d) ^ 2 := by positivity
  linarith [show 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) - (a + b + c + d) ^ 2 =
    (a - b) ^ 2 + (a - c) ^ 2 + (a - d) ^ 2 +
    (b - c) ^ 2 + (b - d) ^ 2 + (c - d) ^ 2 by ring]

lemma sq_add2_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  have h1 : 0 ≤ (a - b) ^ 2 := sq_nonneg _
  linarith [show 2 * a ^ 2 + 2 * b ^ 2 - (a + b) ^ 2 = (a - b) ^ 2 by ring]

lemma sq_sub2_le (a b : ℝ) : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  have h1 : 0 ≤ (a + b) ^ 2 := sq_nonneg _
  linarith [show 2 * a ^ 2 + 2 * b ^ 2 - (a - b) ^ 2 = (a + b) ^ 2 by ring]

lemma two_sub_two_sq_ge (a b : ℝ) :
    2 * a ^ 2 - 4 * b ^ 2 ≤ (2 * a - 2 * b) ^ 2 := by
  have h1 : 0 ≤ (a - 2 * b) ^ 2 := sq_nonneg _
  linarith [show (2 * a - 2 * b) ^ 2 - (2 * a ^ 2 - 4 * b ^ 2) = 2 * (a - 2 * b) ^ 2 by ring]

lemma snd_eq_zero_of_mul_sum_sq_eq_zero {ιW ιT : Type*} [Fintype ιW] [Fintype ιT]
    {v : ℝ} (hv : 0 < v) {a : ιW → ℝ} {b : ιT → ℝ}
    (h : v * ((∑ i : ιW, (a i) ^ 2) + (∑ m : ιT, (b m) ^ 2)) = 0) (j : ιT) :
    b j = 0 := by
  rcases mul_eq_zero.mp h with hv0 | hsum0
  · linarith
  · have h1 : 0 ≤ ∑ i : ιW, (a i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : (b j) ^ 2 ≤ ∑ m : ιT, (b m) ^ 2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have h3 : (b j) ^ 2 ≤ 0 := by linarith
    exact sq_eq_zero_iff.mp (le_antisymm h3 (sq_nonneg _))

lemma pointwise_transport_carleman_step_at4
    {g : Sym2Field4} {c_L M₀ lam : ℝ} {f_ε η H_j : Vec4 → ℝ} {L : VecField4} {x : Vec4}
    (hc_L : 0 < c_L) (hlam_pos : 0 < lam)
    (hL_d1 : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => L y α) x)
    (hf_d1 : DifferentiableAt ℝ f_ε x)
    (hφ_d1 : DifferentiableAt ℝ (fun y => Real.exp (-lam * f_ε y) * (η y * H_j y)) x)
    (hdivL_b : |covDivVec4 g L x| ≤ M₀)
    (htransPos : c_L ≤ dirDeriv4 f_ε x (L x)) :
    let v_j : Vec4 → ℝ := fun y => η y * H_j y
    let φ_j : Vec4 → ℝ := fun y => Real.exp (-lam * f_ε y) * (η y * H_j y)
    (c_L * lam - M₀) * (φ_j x) ^ 2 ≤
      -covDivVec4 g (fun y α => (φ_j y) ^ 2 * L y α) x +
      (1 / (lam * c_L)) * Real.exp (-2 * lam * f_ε x) * (dirDeriv4 v_j x (L x)) ^ 2 := by
  intro v_j φ_j
  have hv_eq : (fun y => Real.exp (lam * f_ε y) * φ_j y) = v_j := by
    ext y; dsimp [φ_j, v_j]; rw [← mul_assoc, ← Real.exp_add]; simp
  have htc := transport_carleman_covDiv_identity (g := g) lam hL_d1 hf_d1 hφ_d1
  rw [hv_eq] at htc
  have hcs : 2 * φ_j x * (Real.exp (-lam * f_ε x) * dirDeriv4 v_j x (L x)) ≤
      lam * c_L * (φ_j x) ^ 2 +
      (1 / (lam * c_L)) * Real.exp (-2 * lam * f_ε x) * (dirDeriv4 v_j x (L x)) ^ 2 := by
    have hpos_lc : 0 < lam * c_L := mul_pos hlam_pos hc_L
    have hsq : 0 ≤ ((lam * c_L) * φ_j x -
        Real.exp (-lam * f_ε x) * dirDeriv4 v_j x (L x)) ^ 2 / (lam * c_L) :=
      div_nonneg (sq_nonneg _) (le_of_lt hpos_lc)
    have hexp2 : (Real.exp (-lam * f_ε x)) ^ 2 = Real.exp (-2 * lam * f_ε x) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hid : ((lam * c_L) * φ_j x -
          Real.exp (-lam * f_ε x) * dirDeriv4 v_j x (L x)) ^ 2 / (lam * c_L) =
        lam * c_L * (φ_j x) ^ 2 +
        (1 / (lam * c_L)) * (Real.exp (-lam * f_ε x)) ^ 2 * (dirDeriv4 v_j x (L x)) ^ 2 -
        2 * φ_j x * (Real.exp (-lam * f_ε x) * dirDeriv4 v_j x (L x)) := by
      have hne : lam * c_L ≠ 0 := ne_of_gt hpos_lc
      field_simp; ring
    rw [hid, hexp2] at hsq; linarith
  have hLf_lb : 2 * lam * c_L * (φ_j x) ^ 2 ≤
      2 * lam * dirDeriv4 f_ε x (L x) * (φ_j x) ^ 2 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left htransPos (by positivity)) (sq_nonneg _)
  have hdiv_ub : -M₀ * (φ_j x) ^ 2 ≤ -covDivVec4 g L x * (φ_j x) ^ 2 := by
    have : -M₀ ≤ -covDivVec4 g L x := by linarith [(le_abs_self _).trans hdivL_b]
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  linarith

end TruthMines.Results.SmoothExtremalKerrUniqueness.Internal
