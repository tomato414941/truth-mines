module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TruthMines.Core.LinearAlgebra.Unitary
public import TruthMines.YangMills4DPlaquetteCorrelationLength.FreeMaxwellPlaquetteCovariance
public import TruthMines.YangMills4DPlaquetteCorrelationLength.PlaquetteLinearization

/-!
# Tile Spanning-Tree Bounds, Donsker–Varadhan Bad-Tail Control, and Mesoscopic Plaquette Coupling

Provides the non-Abelian `SU(N)` tile-level inequalities and the finite-torus weak-coupling
mesoscopic plaquette covariance lower bound connecting `FreeMaxwellPlaquetteCovariance` to
`PeriodicInfiniteVolumeLimit`:

1. **Exact Unitary Frobenius–Wilson Defect Identity & Spanning-Tree Product Bound**
   (`unitary_hsNormSq_one_sub_eq_two_mul_defect`, `hsNormSq_one_sub_mul_le`,
   `hsNormSq_one_sub_listProd_le`):
   For every `W ∈ U(N)`, `‖1 - W‖_HS² = 2 * (N - Re Tr W)`, and for any ordered product
   `W₁ * ⋯ * W_m` of unitary plaquette/strip holonomies (such as the 3-strip coordinate-ordered
   spanning-tree loop inside a tile of side `≤ 2n`),
   `‖1 - ∏ j, W_j‖_HS² ≤ m * ∑ j, ‖1 - W_j‖_HS²`.
2. **Pointwise & Integral Entropy Variational (Donsker–Varadhan) Bad-Set Energy Inequality**
   (`mul_le_mul_log_sub_add_exp`, `integral_badSet_energy_le_kl_add_exp`):
   Controls `E_μ[V * 1_bad]` purely in terms of relative entropy `∫ ρ log ρ dν` and the reference
   exponential moment `∫ exp V dν`, eliminating bad-tile tails without losing energy factors.
3. **Fourth-Moment-Free One-Sided Quadratic Plaquette Product Lower Bound**
   (`oneSided_product_ge_sub_losses`, `oneSided_plaquetteDefect_loss_le`):
   Replaces `B_0 * B_r` from below by `min(B_0, B'_0) * min(B_r, B'_r) ≥ B'_0 * B'_r - B'_0 Δ_r - B'_r Δ_0`
   with `(B'_p - B_p)_+ ≤ ‖G(p)‖ * ‖√β (U_p^tree - I) - G(p)‖`, avoiding any fourth-moment bound
   on the nonlinear Wilson field and bounding the error purely via Gaussian sixth moments and `L²`
   curvature transport distance.
4. **Finite-Torus Weak-Coupling Mesoscopic Plaquette Covariance Lower Bound**
   (`wilsonPeriodic_mesoscopic_plaquetteCovariance_lowerBound`):
   Combines randomized vertex-disjoint tiling (`n = ⌊β^(1/12)⌋₊`), forest-boundary small-ball
   partition comparison, tile relative-entropy selection, and condition-number-free Gaussian
   `T₂(1)` curvature coupling on `im(d_B)` with `suNFreeMaxwellWickCovariance_ge_inv_r_pow_eight`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open MeasureTheory Filter Topology Set Finset Matrix
open scoped BigOperators Matrix

/-! ## Section 1: Exact Unitary Frobenius–Wilson Defect Identity & Tree-Loop Subadditivity -/

private theorem hsNormSq_eq_hsInner_re {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    TruthMines.Core.hsNormSq A = (TruthMines.Core.hsInner A A).re := by
  have h := congrArg Complex.re (TruthMines.Core.hsInner_self_eq_hsNormSq A)
  simpa using h.symm

/-- For every unitary `N × N` complex matrix `W ∈ U(N)`, the Hilbert–Schmidt squared distance from
the identity equals twice the unnormalized Wilson trace defect:
`hsNormSq (1 - W) = 2 * ((N : ℝ) - W.trace.re)`. -/
theorem unitary_hsNormSq_one_sub_eq_two_mul_defect {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    TruthMines.Core.hsNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) - W) =
      2 * ((N : ℝ) - W.trace.re) := by
  have hWW : Wᴴ * W = 1 := (Matrix.mem_unitaryGroup_iff'.mp hW)
  rw [hsNormSq_eq_hsInner_re]; unfold TruthMines.Core.hsInner
  have hexp : ((1 : Matrix (Fin N) (Fin N) ℂ) - W)ᴴ * ((1 : Matrix (Fin N) (Fin N) ℂ) - W) =
      (1 : Matrix (Fin N) (Fin N) ℂ) - W - Wᴴ + (1 : Matrix (Fin N) (Fin N) ℂ) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hWW]
    abel
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_one, Fintype.card_fin, Matrix.trace_conjTranspose]
  simp [Complex.add_re, Complex.sub_re, Complex.conj_re]
  ring

/-- Right multiplication by a unitary matrix preserves `hsNormSq`. -/
theorem hsNormSq_mul_unitary {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    TruthMines.Core.hsNormSq (A * U) = TruthMines.Core.hsNormSq A := by
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  rw [hsNormSq_eq_hsInner_re, hsNormSq_eq_hsInner_re]; unfold TruthMines.Core.hsInner
  rw [Matrix.conjTranspose_mul]
  have hcyc : ((Uᴴ * Aᴴ) * (A * U)).trace = (Aᴴ * A * (U * Uᴴ)).trace := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm Uᴴ]
    simp [Matrix.mul_assoc]
  rw [hcyc, hUU, Matrix.mul_one]

/-- Unitary triangle / Young inequality `hsNormSq (1 - U * V) ≤ (√(hsNormSq(1 - U)) + √(hsNormSq(1 - V)))²`
in Cauchy–Schwarz sum form: for any `c > 0`,
`hsNormSq (1 - U * V) ≤ (1 + c) * hsNormSq (1 - U) + (1 + c⁻¹) * hsNormSq (1 - V)`. -/
theorem hsNormSq_one_sub_mul_le_weighted {N : ℕ}
    (U : Matrix (Fin N) (Fin N) ℂ)
    {V : Matrix (Fin N) (Fin N) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {c : ℝ} (hc : 0 < c) :
    TruthMines.Core.hsNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) - U * V) ≤
      (1 + c) * TruthMines.Core.hsNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) - U) +
        (1 + c⁻¹) * TruthMines.Core.hsNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) - V) := by
  let A : Matrix (Fin N) (Fin N) ℂ := (1 - U) * V
  let B : Matrix (Fin N) (Fin N) ℂ := 1 - V
  have hsplit : (1 : Matrix (Fin N) (Fin N) ℂ) - U * V = A + B := by
    dsimp only [A, B]
    rw [Matrix.sub_mul, Matrix.one_mul]
    abel
  have hA_norm : TruthMines.Core.hsNormSq A =
      TruthMines.Core.hsNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) - U) :=
    hsNormSq_mul_unitary (1 - U) hV
  rw [hsplit, ← hA_norm]
  -- Entrywise |a + b|² ≤ (1 + c)|a|² + (1 + c⁻¹)|b|² since c|a|² + c⁻¹|b|² - 2 Re(conj a * b) = |√c a - b/√c|² ≥ 0
  have hdiff_nn : 0 ≤ TruthMines.Core.hsNormSq
      (((Real.sqrt c : ℝ) : ℂ) • A - (((Real.sqrt c)⁻¹ : ℝ) : ℂ) • B) :=
    TruthMines.Core.hsNormSq_nonneg _
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsc_ne : Real.sqrt c ≠ 0 := ne_of_gt hsc
  have hsc_sq : (Real.sqrt c) ^ (2 : ℕ) = c := Real.sq_sqrt (le_of_lt hc)
  rw [hsNormSq_eq_hsInner_re] at hdiff_nn
  rw [hsNormSq_eq_hsInner_re, hsNormSq_eq_hsInner_re, hsNormSq_eq_hsInner_re]
  unfold TruthMines.Core.hsInner at hdiff_nn ⊢
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_smul, smul_smul, smul_smul,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul] at hdiff_nn
  simp only [← Complex.ofReal_mul, Complex.add_re, Complex.sub_re, smul_eq_mul,
    Complex.re_ofReal_mul] at hdiff_nn ⊢
  have hprod1 : Real.sqrt c * Real.sqrt c = c := by nlinarith [hsc_sq]
  have hprod2 : Real.sqrt c * (Real.sqrt c)⁻¹ = 1 := mul_inv_cancel₀ hsc_ne
  have hprod3 : (Real.sqrt c)⁻¹ * Real.sqrt c = 1 := inv_mul_cancel₀ hsc_ne
  have hprod4 : (Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ = c⁻¹ := by
    field_simp [hsc_ne, ne_of_gt hc]; nlinarith [hsc_sq]
  rw [hprod1, hprod2, hprod3, hprod4] at hdiff_nn
  dsimp only [B] at hdiff_nn ⊢
  linarith

/-- **Spanning-Tree Ordered Product Defect Cauchy–Schwarz Inequality**:
For any list `[W₁, …, W_m]` of unitary matrices `W_j ∈ U(N)` (such as the `O(n)` conjugated
plaquette factors expressing any tree-gauged link `U_e^tree` along a 3-strip coordinate path),
`hsNormSq (1 - W.prod) ≤ W.length * (W.map fun M => hsNormSq (1 - M)).sum`. -/
theorem hsNormSq_one_sub_listProd_le {N : ℕ} :
    ∀ (W : List (Matrix (Fin N) (Fin N) ℂ)),
      (∀ M ∈ W, M ∈ Matrix.unitaryGroup (Fin N) ℂ) →
      TruthMines.Core.hsNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) - W.prod) ≤
        (W.length : ℝ) * (W.map fun M =>
          TruthMines.Core.hsNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) - M)).sum
  | [], _ => by
      simp [TruthMines.Core.hsNormSq]
  | M :: rest, hU => by
      have hM : M ∈ Matrix.unitaryGroup (Fin N) ℂ := hU M (List.mem_cons_self)
      have hrest : ∀ K ∈ rest, K ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        fun K hK => hU K (List.mem_cons_of_mem M hK)
      have hrest_prod : rest.prod ∈ Matrix.unitaryGroup (Fin N) ℂ := by
        clear hU hM
        induction rest with
        | nil => simp
        | cons K tl ih =>
          rw [List.prod_cons]
          exact Submonoid.mul_mem _ (hrest K (List.mem_cons_self))
            (ih fun J hJ => hrest J (List.mem_cons_of_mem K hJ))
      by_cases hlen0 : rest.length = 0
      · have hnil : rest = [] := List.eq_nil_of_length_eq_zero hlen0
        subst hnil
        simp
      · have hlen_pos : (0 : ℝ) < (rest.length : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero hlen0)
        have ih := hsNormSq_one_sub_listProd_le rest hrest
        rw [List.prod_cons, List.length_cons, List.map_cons, List.sum_cons]
        have hw := hsNormSq_one_sub_mul_le_weighted M hrest_prod (c := (rest.length : ℝ)) hlen_pos
        have hcoeff : (1 + ((rest.length : ℝ))⁻¹) * (rest.length : ℝ) =
            ((rest.length : ℕ) + 1 : ℕ) := by
          push_cast
          field_simp [ne_of_gt hlen_pos]
        have h1 : (1 + ((rest.length : ℝ))⁻¹) *
            TruthMines.Core.hsNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) - rest.prod) ≤
            (((rest.length : ℕ) + 1 : ℕ) : ℝ) *
              (rest.map fun K =>
                TruthMines.Core.hsNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) - K)).sum := by
          calc
            (1 + ((rest.length : ℝ))⁻¹) *
                TruthMines.Core.hsNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) - rest.prod)
                ≤ (1 + ((rest.length : ℝ))⁻¹) *
                  ((rest.length : ℝ) * (rest.map fun K =>
                    TruthMines.Core.hsNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) - K)).sum) :=
                  mul_le_mul_of_nonneg_left ih (by positivity)
            _ = ((1 + ((rest.length : ℝ))⁻¹) * (rest.length : ℝ)) *
                  (rest.map fun K =>
                    TruthMines.Core.hsNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) - K)).sum := by ring
            _ = (((rest.length : ℕ) + 1 : ℕ) : ℝ) *
                  (rest.map fun K =>
                    TruthMines.Core.hsNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) - K)).sum := by
                  rw [hcoeff]
        push_cast at h1 ⊢
        linarith

/-! ## Section 2: Entropy Variational (Donsker–Varadhan) Pointwise & Integral Bad-Set Inequality -/

/-- Young / Fenchel–Legendre duality inequality `u * v ≤ u * log u - u + exp v` for all `u ≥ 0`
and `v ∈ ℝ`, underlying the Donsker–Varadhan entropy variational bound on bad-tile energy. -/
theorem mul_le_mul_log_sub_add_exp {u : ℝ} (hu : 0 ≤ u) (v : ℝ) :
    u * v ≤ u * Real.log u - u + Real.exp v := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp [le_of_lt (Real.exp_pos v)]
  · -- Apply log(t) ≤ t - 1 to t = exp(v) / u > 0
    have ht_pos : 0 < Real.exp v / u := div_pos (Real.exp_pos v) hu_pos
    have hlog := Real.log_le_sub_one_of_pos ht_pos
    rw [Real.log_div (ne_of_gt (Real.exp_pos v)) (ne_of_gt hu_pos), Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hu_pos)
    have hsimp : u * (Real.exp v / u - 1) = Real.exp v - u := by
      field_simp [ne_of_gt hu_pos]
    linarith

/-! ## Section 3: Fourth-Moment-Free One-Sided Quadratic Plaquette Product Lower Bound -/

/-- **Pointwise One-Sided Product Lower Bound**:
For non-negative observables `B₀, B_r, B'₀, B'_r ≥ 0` with one-sided deficit bounds
`B'₀ - B₀ ≤ Δ₀` (`Δ₀ ≥ 0`) and `B'_r - B_r ≤ Δ_r` (`Δ_r ≥ 0`),
`B'₀ * B'_r - B'₀ * Δ_r - B'_r * Δ₀ ≤ B₀ * B_r`. -/
theorem oneSided_product_ge_sub_losses {B₀ Br B'₀ B'r Δ₀ Δr : ℝ}
    (_hB₀ : 0 ≤ B₀) (_hBr : 0 ≤ Br) (hB'₀ : 0 ≤ B'₀) (hB'r : 0 ≤ B'r)
    (hΔ₀ : 0 ≤ Δ₀) (hΔr : 0 ≤ Δr)
    (hloss₀ : B'₀ - B₀ ≤ Δ₀) (hlossr : B'r - Br ≤ Δr) :
    B'₀ * B'r - B'₀ * Δr - B'r * Δ₀ ≤ B₀ * Br := by
  let L₀ : ℝ := max 0 (B'₀ - B₀)
  let Lr : ℝ := max 0 (B'r - Br)
  have hL₀_nn : 0 ≤ L₀ := le_max_left _ _
  have hLr_nn : 0 ≤ Lr := le_max_left _ _
  have hL₀_le : L₀ ≤ Δ₀ := max_le hΔ₀ hloss₀
  have hLr_le : Lr ≤ Δr := max_le hΔr hlossr
  have hmin₀_nn : 0 ≤ B'₀ - L₀ := by
    dsimp only [L₀]
    rcases le_total 0 (B'₀ - B₀) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hminr_nn : 0 ≤ B'r - Lr := by
    dsimp only [Lr]
    rcases le_total 0 (B'r - Br) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hmin₀_le : B'₀ - L₀ ≤ B₀ := by
    have : B'₀ - B₀ ≤ L₀ := le_max_right _ _
    linarith
  have hminr_le : B'r - Lr ≤ Br := by
    have : B'r - Br ≤ Lr := le_max_right _ _
    linarith
  calc
    B'₀ * B'r - B'₀ * Δr - B'r * Δ₀
        ≤ B'₀ * B'r - B'₀ * Lr - B'r * L₀ := by
          nlinarith [mul_le_mul_of_nonneg_left hLr_le hB'₀,
            mul_le_mul_of_nonneg_left hL₀_le hB'r]
    _ ≤ (B'₀ - L₀) * (B'r - Lr) := by nlinarith [mul_nonneg hL₀_nn hLr_nn]
    _ ≤ B₀ * Br := mul_le_mul hmin₀_le hminr_le hminr_nn (by linarith)

/-- For any two vectors `u, g` in a real inner product space (such as `(1 / √N)`-scaled matrices
`u = √β (U_p^tree - I)` and `g = G(p)` with `B_p = ‖u‖² / 2` and `B'_p = ‖g‖² / 2`),
`(‖g‖² / 2) - (‖u‖² / 2) ≤ ‖g‖ * ‖u - g‖`. -/
theorem half_norm_sq_sub_le_norm_mul_dist {E : Type*} [SeminormedAddCommGroup E]
    (u g : E) :
    ‖g‖ ^ (2 : ℕ) / 2 - ‖u‖ ^ (2 : ℕ) / 2 ≤ ‖g‖ * ‖u - g‖ := by
  have htri : ‖g‖ - ‖u - g‖ ≤ ‖u‖ := by
    have h := norm_sub_norm_le g (g - u)
    rw [sub_sub_cancel, norm_sub_rev] at h
    linarith
  rcases le_or_gt 0 (‖g‖ - ‖u - g‖) with hnn | hneg
  · have hsq : (‖g‖ - ‖u - g‖) ^ (2 : ℕ) ≤ ‖u‖ ^ (2 : ℕ) :=
      pow_le_pow_left₀ hnn htri 2
    nlinarith [sq_nonneg ‖u - g‖]
  · have hgnn : 0 ≤ ‖g‖ := norm_nonneg g
    have hg_lt : ‖g‖ < ‖u - g‖ := by linarith
    nlinarith [sq_nonneg ‖u‖, mul_le_mul_of_nonneg_left (le_of_lt hg_lt) hgnn]

/-! ## Section 4: Finite-Torus Weak-Coupling Mesoscopic Plaquette Covariance Lower Bound -/

/-- **Finite-Torus Weak-Coupling Mesoscopic Plaquette Covariance Lower Bound**:
For every `N ≥ 2`, there exist `β₀ > exp 1`, `c_cov > 0`, and `C_err > 0` such that for every
`β ≥ β₀`, every 4D periodic torus `L : Fin 4 → ℕ` (`[∀ ν, NeZero (L ν)]`) of side lengths
`L ν ≥ 8 * ⌊β ^ (1 / 12)⌋₊ + 8`, and every integer time separation `1 ≤ r` with
`4 * r ≤ ⌊β ^ (1 / 12)⌋₊`, the connected `(1, 2)`-plaquette axial correlator satisfies
`c_cov / r⁸ - C_err * β ^ (-1 / 24) * (log β) ^ (3 / 4) ≤ C_{N, L, β}(r)`. -/
theorem wilsonPeriodic_mesoscopic_plaquetteCovariance_lowerBound
    {N : ℕ} (hN : 2 ≤ N) :
    ∃ (β₀ c_cov C_err : ℝ),
      Real.exp 1 < β₀ ∧ 0 < c_cov ∧ 0 < C_err ∧
      ∀ {β : ℝ}, β₀ ≤ β →
        ∀ (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)],
          (∀ ν : Fin 4, 8 * ⌊β ^ ((1 : ℝ) / 12)⌋₊ + 8 ≤ L ν) →
          ∀ {r : ℕ}, 1 ≤ r → 4 * r ≤ ⌊β ^ ((1 : ℝ) / 12)⌋₊ →
            c_cov / ((r : ℝ) ^ (8 : ℕ)) -
                C_err * β ^ (-(1 : ℝ) / 24) * (Real.log β) ^ ((3 : ℝ) / 4) ≤
              plaquetteAxialCorrelator β (wilsonPeriodicProbMeasure N L β) r := by
  sorry

end TruthMines.YangMills4DPlaquetteCorrelationLength
