import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.Fintype.Pigeonhole
import TruthMines.AdelicCasoratianAndUniformAbc.MultiCenterOrbitAbcAndRothSubspaceBridges

/-!
# End-to-End 3-Cusp Shifted Casoratian `abc` Engine, `{0, 1, ∞}` Belyi Rigidity, and Cone-Avoiding Saddle-Point Barrier

This module closes the multi-center shifted Casoratian Diophantine pipeline end-to-end and establishes
the exact algebraic and analytic limits of rational-orbit Casoratian determinants on
`ℙ¹ \ {0, 1, ∞}`:

1. **Multi-Layer Shifted Casoratian Projective Tuple Height Cancellation (`logHeight_casoratianPsi_le`)**:
   Bounds `Height.logHeight (casoratianPsi k m q v_vec z₀ ϖ₀)` across the `(k + 1)`-layer shifted grid
   `casoratianGrid k m q v_vec` for arbitrary `k ≥ 1`. Using Fejér arc cancellation
   `0 ≤ x_s + (∑_i v_i y_i) / (m * q) ≤ 2 + k` across all `k + 1` shift layers, this eliminates the
   `O(m * q)` exponent growth on `z₀ ^ x_s` and yields
   `Height.logHeight (casoratianPsi k m q v_vec z₀ ϖ₀) ≤ 2 * (k + 3) * ∑_ℓ |e_ℓ| h₁(g_ℓ) + (2 * paramK m q / μ + 2) * ∑_ℓ h₁(g_ℓ)`.

2. **End-to-End 3-Cusp `S₃`-Orbit Shifted Casoratian Sub-Exponential `abc` Engine
   (`sThreePowerCenters_collision_logHeight₁_le`, `extract_sThreeOrbit_power_simultaneous_proximity`,
   `casoratian3CuspMainExpC_lt_abcMainExpC`, `casoratian3Cusp_logHeight₁_le_exp`,
   `casoratian3Cusp_number_field_abc_subexponential`)**:
   - Proves that for every `x ∈ K \ {0, 1}` and `M ≥ 1`, whenever the powered `S₃`-orbit centers
     `sThreePowerCenters x M = fun j => (sThreeOrbitCenters x j) ^ M` hit `1` or fail to be pairwise
     injective, `Height.logHeight₁ x ≤ [K : ℚ] * log 2` (`absoluteLogHeight x ≤ log 2`).
   - Lifts simultaneous `{0, 1, ∞}` proximity extraction to `M = fieldExponent K` while retaining a
     single (`1 × [K : ℚ] * W`) radical rounding loss across `abcFinSupport x`.
   - Chains three cusp pigeonhole steps onto a single shared index fiber `Jset ⊆ [1, A_max / 4]` and
     a single shared Fejér prime/arc tuple `(q, j_sel, v_vec)`, eliminating all auxiliary
     `casoratianPsi`, `ϖ`, `ρ_star`, and `ρ` variables from `casoratian_placeDependent_adelic_determinant_bound`.
   - Operates at the sub-threshold dyadic prime scale `casoratian3CuspScaleC1 K = (3 / 4) * [K : ℚ] < [K : ℚ]`
     (strictly inside the regime `H_x / d < [K : ℚ] * W` where single-center Pasten proximity
     `H_x / d - [K : ℚ] * W` becomes nonpositive) and proves an unconditional quantitative
     sub-exponential `abc` bound with `4 * casoratian3CuspMainExpC K < abcMainExpC K`.

3. **`{0, 1, ∞}` Belyi–Mason–Stothers Cusp Rigidity and Cone-Avoiding Shifted Casoratian Saddle-Point
   Obstruction (`rational_map_3cusp_preimage_card_ge_deg_add_2`, `finitePlace_inv_proximity_iff`,
   `cone_avoiding_casoratian_saddle_point_barrier`)**:
   - Proves via polynomial Wronskians over any characteristic-zero algebraically closed field `L`
     that every non-constant coprime rational map `φ = A / B` of degree `D = max(deg A, deg B) ≥ 1`
     has at least `D + 2` distinct projective preimages in `φ⁻¹({0, 1, ∞})`; hence preserving
     `{0, 1, ∞}` without introducing new finite radical factors outside `{0, 1}` forces `D = 1`,
     while inversion pairs `(z, z⁻¹)` in `S₃` share identical active finite-place sets
     `{v | v z = 1 ∧ v (z - 1) < 1}` (leaving at most `k = 3` disjoint cusp regimes).
   - Proves that even after eliminating all Hasse–Schmidt Taylor-cone row overhead in favor of a
     single `k`-independent shared `AIndex m q` polynomial base block of weight `(m + 1) * 2^m + k`,
     the shifted Casoratian balance inequality forces `G_net ≥ min(α / (3 * (κ + 1)), c₀ / κ) * (W / log W)`
     across all `k ≥ 1` and `m ≥ 1`.
-/

set_option autoImplicit false

namespace TruthMines.AdelicCasoratianAndUniformAbc

open Polynomial
open TruthMines.NumberFieldSubexponentialAbc
open scoped Classical Finset BigOperators NumberField Matrix

/-! ## Section 1: Multi-Layer Shifted Casoratian Projective Tuple Height Cancellation -/

/-- **Multi-Layer Shifted Casoratian Projective Tuple Height Bound**:
Bounds `Height.logHeight (casoratianPsi k m q v_vec z₀ ϖ₀)` across `CasoratianCol k m q v_vec` in
terms of the generator heights `Height.logHeight₁ ((g ℓ : 𝓞 K) : K)` using Fejér arc cancellation
(`hv_approx`) and fractional-part bucket alignment (`hp_diff`). Across all `k + 1` shift layers of
`casoratianGrid k m q v_vec`, `0 ≤ x_s + (∑_i v_i y_i) / (m * q) ≤ 2 + k` cancels the `O(m * q)`
exponent growth of `z₀ ^ x_s` down to `2 * (k + 3)`. -/
theorem logHeight_casoratianPsi_le {K : Type*} [Field K] [NumberField K]
    {k m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    {A μ : ℕ} (hA : 0 < A) (hμ : 1 ≤ μ)
    {r_gen : ℕ} (g : Fin r_gen → 𝓞 K) (hg_ne : ∀ ℓ : Fin r_gen, g ℓ ≠ 0)
    (e : Fin r_gen → ℤ) {z₀ : K}
    (hz_prod : z₀ = ∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (e ℓ))
    (f : ℕ → Fin r_gen → ℤ) (p_err : ℕ → Fin r_gen → ℝ)
    (hfp : ∀ (j : ℕ) (ℓ : Fin r_gen),
      (f j ℓ : ℝ) = (e ℓ : ℝ) * ((j : ℝ) / (A : ℝ)) + p_err j ℓ)
    {j_star : ℕ} {j_sel : Fin m → ℕ}
    {ϖ₀ : Fin m → K}
    (hϖ_eq : ∀ i : Fin m,
      ϖ₀ i = ∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f (j_sel i) ℓ - f j_star ℓ))
    (hp_diff : ∀ (i : Fin m) (ℓ : Fin r_gen),
      |p_err (j_sel i) ℓ - p_err j_star ℓ| ≤ 1 / (μ : ℝ))
    (hv_approx : ∀ i : Fin m,
      |(((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) -
          (v_vec i : ℝ) / ((m : ℝ) * (q : ℝ))| ≤
        1 / (4 * (m : ℝ) * (q : ℝ))) :
    Height.logHeight (casoratianPsi k m q v_vec z₀ ϖ₀) ≤
      (2 * ((k : ℝ) + 3)) *
          (∑ ℓ : Fin r_gen, ((e ℓ).natAbs : ℝ) * Height.logHeight₁ ((g ℓ : 𝓞 K) : K)) +
        (2 * (paramK m q : ℝ) / (μ : ℝ) + 2) *
          (∑ ℓ : Fin r_gen, Height.logHeight₁ ((g ℓ : 𝓞 K) : K)) := by
  let ι := CasoratianCol k m q v_vec
  have hι_ne : Nonempty ι := ⟨⟨(0, 0), zero_mem_casoratianGrid hm hq hv⟩⟩
  let n_exp : Fin r_gen → ι → ℤ :=
    fun ℓ s => e ℓ * s.1.1 + ∑ i : Fin m, (s.1.2 i : ℤ) * (f (j_sel i) ℓ - f j_star ℓ)
  let F : Fin r_gen → ι → K :=
    fun ℓ s => ((g ℓ : 𝓞 K) : K) ^ (n_exp ℓ s)
  have hψ_prod :
      casoratianPsi k m q v_vec z₀ ϖ₀ =
        (fun I : Fin r_gen → ι => ∏ ℓ : Fin r_gen, F ℓ (I ℓ)) ∘
          (fun (s : ι) (_ : Fin r_gen) => s) := by
    ext s
    dsimp only [casoratianPsi, F, n_exp, Function.comp_apply]
    rw [hz_prod]
    have h1 :
        (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (e ℓ)) ^ s.1.1 =
          ∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (e ℓ * s.1.1) := by
      rw [← Finset.prod_zpow]
      refine Finset.prod_congr rfl fun ℓ _ => ?_
      rw [← zpow_mul]
    have h2 :
        (∏ i : Fin m, ϖ₀ i ^ s.1.2 i) =
          ∏ ℓ : Fin r_gen,
            ((g ℓ : 𝓞 K) : K) ^
              (∑ i : Fin m, (s.1.2 i : ℤ) * (f (j_sel i) ℓ - f j_star ℓ)) := by
      have hi :
          ∀ i : Fin m,
            ϖ₀ i ^ s.1.2 i =
              ∏ ℓ : Fin r_gen,
                ((g ℓ : 𝓞 K) : K) ^ ((s.1.2 i : ℤ) * (f (j_sel i) ℓ - f j_star ℓ)) := by
        intro i
        rw [hϖ_eq i, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun ℓ _ => ?_
        rw [← zpow_natCast _ (s.1.2 i), ← zpow_mul, mul_comm (f (j_sel i) ℓ - f j_star ℓ)]
      simp_rw [hi]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun ℓ _ => ?_
      have hne0 : ((g ℓ : 𝓞 K) : K) ≠ 0 :=
        NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (hg_ne ℓ)
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hne0, ih]
    rw [h1, h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ℓ _ => ?_
    exact (zpow_add₀ (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (hg_ne ℓ)) _ _).symm
  have hF_ne : ∀ ℓ : Fin r_gen, F ℓ ≠ 0 := by
    intro ℓ
    obtain ⟨s₀⟩ := hι_ne
    refine Function.ne_iff.mpr ⟨s₀, ?_⟩
    dsimp only [F]
    exact zpow_ne_zero _ (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (hg_ne ℓ))
  have hsegre :
      Height.logHeight (casoratianPsi k m q v_vec z₀ ϖ₀) ≤
        ∑ ℓ : Fin r_gen, Height.logHeight (F ℓ) := by
    rw [hψ_prod]
    exact (Height.logHeight_comp_le _ _).trans_eq (Height.logHeight_fun_prod_eq hF_ne)
  have hmq_pos : (0 : ℝ) < (m : ℝ) * (q : ℝ) := by positivity
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hμ)
  have _ : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  let B_ceil : ℕ := Nat.ceil ((paramK m q : ℝ) / (μ : ℝ))
  have hB_ceil_le : (B_ceil : ℝ) ≤ (paramK m q : ℝ) / (μ : ℝ) + 1 := by
    dsimp only [B_ceil]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hF_bound :
      ∀ ℓ : Fin r_gen,
        Height.logHeight (F ℓ) ≤
          ((2 * ((k : ℝ) + 3)) * ((e ℓ).natAbs : ℝ) + (2 * (paramK m q : ℝ) / (μ : ℝ) + 2)) *
            Height.logHeight₁ ((g ℓ : 𝓞 K) : K) := by
    intro ℓ
    let B_ℓ : ℕ := (k + 3) * (e ℓ).natAbs + B_ceil
    have hn_le : ∀ s : ι, (n_exp ℓ s).natAbs ≤ B_ℓ := by
      intro s
      suffices hreal : |((n_exp ℓ s : ℤ) : ℝ)| ≤ (B_ℓ : ℝ) by
        have h1 : (((n_exp ℓ s).natAbs : ℕ) : ℝ) ≤ (B_ℓ : ℝ) := by
          have hrw : (((n_exp ℓ s).natAbs : ℕ) : ℝ) = |((n_exp ℓ s : ℤ) : ℝ)| := by
            rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
          rwa [hrw]
        exact_mod_cast h1
      have hgrid_x :
          0 ≤ (s.1.1 : ℝ) + (∑ i : Fin m, (v_vec i : ℝ) * (s.1.2 i : ℝ)) / ((m : ℝ) * (q : ℝ)) ∧
            (s.1.1 : ℝ) + (∑ i : Fin m, (v_vec i : ℝ) * (s.1.2 i : ℝ)) / ((m : ℝ) * (q : ℝ)) ≤
              (k : ℝ) + 2 := by
        have hs_mem : s.1 ∈ (Finset.range (k + 1)).biUnion
            (fun r => (gridV m q v_vec).image (fun p => (p.1 + (r : ℤ), p.2))) := s.2
        rw [Finset.mem_biUnion] at hs_mem
        rcases hs_mem with ⟨r, hr_range, hs_img⟩
        have hr_le : (r : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_range)
        have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        rcases Finset.mem_image.mp hs_img with ⟨p, hpV, hsp⟩
        obtain ⟨_, h0, hlt⟩ := (mem_gridV_iff hm hq hv).mp hpV
        have h0_r : (0 : ℝ) ≤ (m : ℝ) * (q : ℝ) * (p.1 : ℝ) +
            ∑ i : Fin m, (v_vec i : ℝ) * (p.2 i : ℝ) := by exact_mod_cast h0
        have hlt_r : (m : ℝ) * (q : ℝ) * (p.1 : ℝ) +
            ∑ i : Fin m, (v_vec i : ℝ) * (p.2 i : ℝ) ≤ (paramK m q : ℝ) := by
          exact_mod_cast hlt.le
        have hK_le : (paramK m q : ℝ) ≤ 2 * ((m : ℝ) * (q : ℝ)) := by
          dsimp only [paramK]; push_cast; nlinarith
        have hcombine :
            (p.1 : ℝ) + (∑ i : Fin m, (v_vec i : ℝ) * (p.2 i : ℝ)) / ((m : ℝ) * (q : ℝ)) =
              ((m : ℝ) * (q : ℝ) * (p.1 : ℝ) +
                ∑ i : Fin m, (v_vec i : ℝ) * (p.2 i : ℝ)) / ((m : ℝ) * (q : ℝ)) := by
          field_simp [hmq_pos.ne']
        have hp_lo : 0 ≤ (p.1 : ℝ) +
            (∑ i : Fin m, (v_vec i : ℝ) * (p.2 i : ℝ)) / ((m : ℝ) * (q : ℝ)) := by
          rw [hcombine]; exact div_nonneg h0_r hmq_pos.le
        have hp_hi : (p.1 : ℝ) +
            (∑ i : Fin m, (v_vec i : ℝ) * (p.2 i : ℝ)) / ((m : ℝ) * (q : ℝ)) ≤ 2 := by
          rw [hcombine]; exact (div_le_iff₀ hmq_pos).mpr (by linarith)
        rw [← hsp]
        push_cast
        exact ⟨by linarith, by linarith⟩
      have hy_sum_le : (∑ i : Fin m, (s.1.2 i : ℝ)) ≤ (paramK m q : ℝ) := by
        exact_mod_cast (casoratianGrid_bounds hm hq hv s.2).1
      let δ_arc : Fin m → ℝ :=
        fun i => (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) -
          (v_vec i : ℝ) / ((m : ℝ) * (q : ℝ))
      have hn_real :
          ((n_exp ℓ s : ℤ) : ℝ) =
            (e ℓ : ℝ) *
              ((s.1.1 : ℝ) +
                (∑ i : Fin m, (v_vec i : ℝ) * (s.1.2 i : ℝ)) / ((m : ℝ) * (q : ℝ))) +
            (e ℓ : ℝ) * (∑ i : Fin m, (s.1.2 i : ℝ) * δ_arc i) +
            (∑ i : Fin m, (s.1.2 i : ℝ) * (p_err (j_sel i) ℓ - p_err j_star ℓ)) := by
        dsimp only [n_exp, δ_arc]
        push_cast
        have hdiff_i :
            ∀ i : Fin m,
              (f (j_sel i) ℓ : ℝ) - (f j_star ℓ : ℝ) =
                (e ℓ : ℝ) * (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) +
                  (p_err (j_sel i) ℓ - p_err j_star ℓ) := by
          intro i; rw [hfp (j_sel i) ℓ, hfp j_star ℓ]; ring
        simp_rw [hdiff_i]
        rw [mul_add, Finset.sum_div, Finset.mul_sum, Finset.mul_sum,
          add_assoc ((e ℓ : ℝ) * (s.1.1 : ℝ)), ← Finset.sum_add_distrib,
          add_assoc ((e ℓ : ℝ) * (s.1.1 : ℝ)), ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have he_abs : |(e ℓ : ℝ)| = ((e ℓ).natAbs : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      have ht1 :
          |(e ℓ : ℝ) *
              ((s.1.1 : ℝ) +
                (∑ i : Fin m, (v_vec i : ℝ) * (s.1.2 i : ℝ)) / ((m : ℝ) * (q : ℝ)))| ≤
            ((k : ℝ) + 2) * ((e ℓ).natAbs : ℝ) := by
        rw [abs_mul, he_abs, abs_of_nonneg hgrid_x.1]
        nlinarith [hgrid_x.2, Nat.cast_nonneg (α := ℝ) (e ℓ).natAbs]
      have harc_sum :
          |∑ i : Fin m, (s.1.2 i : ℝ) * δ_arc i| ≤ 1 / 2 := by
        calc
          |∑ i : Fin m, (s.1.2 i : ℝ) * δ_arc i|
            ≤ ∑ i : Fin m, |(s.1.2 i : ℝ) * δ_arc i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin m, (s.1.2 i : ℝ) * (1 / (4 * (m : ℝ) * (q : ℝ))) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              exact mul_le_mul_of_nonneg_left (hv_approx i) (Nat.cast_nonneg _)
          _ = (∑ i : Fin m, (s.1.2 i : ℝ)) * (1 / (4 * (m : ℝ) * (q : ℝ))) := by
              rw [← Finset.sum_mul]
          _ ≤ (paramK m q : ℝ) * (1 / (4 * (m : ℝ) * (q : ℝ))) :=
              mul_le_mul_of_nonneg_right hy_sum_le (by positivity)
          _ ≤ 1 / 2 := by
              have hK_le : (paramK m q : ℝ) ≤ 2 * ((m : ℝ) * (q : ℝ)) := by
                dsimp only [paramK]; push_cast; nlinarith
              rw [mul_one_div, div_le_iff₀ (by positivity)]
              linarith
      have ht2 :
          |(e ℓ : ℝ) * (∑ i : Fin m, (s.1.2 i : ℝ) * δ_arc i)| ≤
            (1 / 2) * ((e ℓ).natAbs : ℝ) := by
        rw [abs_mul, he_abs]
        nlinarith [abs_nonneg (∑ i : Fin m, (s.1.2 i : ℝ) * δ_arc i),
          Nat.cast_nonneg (α := ℝ) (e ℓ).natAbs]
      have ht3 :
          |∑ i : Fin m, (s.1.2 i : ℝ) * (p_err (j_sel i) ℓ - p_err j_star ℓ)| ≤
            (B_ceil : ℝ) := by
        calc
          |∑ i : Fin m, (s.1.2 i : ℝ) * (p_err (j_sel i) ℓ - p_err j_star ℓ)|
            ≤ ∑ i : Fin m, |(s.1.2 i : ℝ) * (p_err (j_sel i) ℓ - p_err j_star ℓ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin m, (s.1.2 i : ℝ) * (1 / (μ : ℝ)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              exact mul_le_mul_of_nonneg_left (hp_diff i ℓ) (Nat.cast_nonneg _)
          _ = (∑ i : Fin m, (s.1.2 i : ℝ)) / (μ : ℝ) := by
              rw [← Finset.sum_mul, mul_one_div]
          _ ≤ (paramK m q : ℝ) / (μ : ℝ) :=
              div_le_div_of_nonneg_right hy_sum_le hμ_pos.le
          _ ≤ (B_ceil : ℝ) := Nat.le_ceil _
      rw [hn_real]
      have htri1 := abs_add_le
        ((e ℓ : ℝ) * ((s.1.1 : ℝ) +
          (∑ i : Fin m, (v_vec i : ℝ) * (s.1.2 i : ℝ)) / ((m : ℝ) * (q : ℝ))) +
          (e ℓ : ℝ) * (∑ i : Fin m, (s.1.2 i : ℝ) * δ_arc i))
        (∑ i : Fin m, (s.1.2 i : ℝ) * (p_err (j_sel i) ℓ - p_err j_star ℓ))
      have htri2 := abs_add_le
        ((e ℓ : ℝ) * ((s.1.1 : ℝ) +
          (∑ i : Fin m, (v_vec i : ℝ) * (s.1.2 i : ℝ)) / ((m : ℝ) * (q : ℝ))))
        ((e ℓ : ℝ) * (∑ i : Fin m, (s.1.2 i : ℝ) * δ_arc i))
      dsimp only [B_ℓ]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) (e ℓ).natAbs]
    have htuple := logHeight_zpow_tuple_le
      (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (hg_ne ℓ)) (n_exp ℓ) hn_le
    refine htuple.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Height.zero_le_logHeight₁ _)
    dsimp only [B_ℓ]
    push_cast
    have h2div : 2 * ((paramK m q : ℝ) / (μ : ℝ)) = 2 * (paramK m q : ℝ) / (μ : ℝ) :=
      (mul_div_assoc _ _ _).symm
    linarith [hB_ceil_le, h2div]
  calc
    Height.logHeight (casoratianPsi k m q v_vec z₀ ϖ₀)
      ≤ ∑ ℓ : Fin r_gen, Height.logHeight (F ℓ) := hsegre
    _ ≤ ∑ ℓ : Fin r_gen,
          ((2 * ((k : ℝ) + 3)) * ((e ℓ).natAbs : ℝ) + (2 * (paramK m q : ℝ) / (μ : ℝ) + 2)) *
            Height.logHeight₁ ((g ℓ : 𝓞 K) : K) :=
          Finset.sum_le_sum fun ℓ _ => hF_bound ℓ
    _ = (2 * ((k : ℝ) + 3)) *
          (∑ ℓ : Fin r_gen, ((e ℓ).natAbs : ℝ) * Height.logHeight₁ ((g ℓ : 𝓞 K) : K)) +
        (2 * (paramK m q : ℝ) / (μ : ℝ) + 2) *
          (∑ ℓ : Fin r_gen, Height.logHeight₁ ((g ℓ : 𝓞 K) : K)) := by
          have hlin :
              ∀ ℓ : Fin r_gen,
                ((2 * ((k : ℝ) + 3)) * ((e ℓ).natAbs : ℝ) +
                    (2 * (paramK m q : ℝ) / (μ : ℝ) + 2)) *
                  Height.logHeight₁ ((g ℓ : 𝓞 K) : K) =
                (2 * ((k : ℝ) + 3)) * (((e ℓ).natAbs : ℝ) * Height.logHeight₁ ((g ℓ : 𝓞 K) : K)) +
                  (2 * (paramK m q : ℝ) / (μ : ℝ) + 2) *
                    Height.logHeight₁ ((g ℓ : 𝓞 K) : K) := fun _ => by ring
          simp_rw [hlin]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-! ## Section 2: End-to-End 3-Cusp `S₃`-Orbit Shifted Casoratian Sub-Exponential `abc` Engine -/

/-- Powered `S₃`-orbit centers `z_j = (sThreeOrbitCenters x j) ^ M` (`j : Fin 3`). -/
noncomputable def sThreePowerCenters {K : Type*} [Field K] (x : K) (M : ℕ) : Fin 3 → K :=
  fun j => (sThreeOrbitCenters x j) ^ M

/-- `abcFinSupport` is preserved across all three coordinates of `sThreeSourceOrbit x`. -/
lemma abcFinSupport_sThreeSourceOrbit_eq {K : Type*} [Field K] [NumberField K]
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (j : Fin 3) :
    abcFinSupport (sThreeSourceOrbit x j)
        (sThreeSourceOrbit_ne_zero_and_ne_one hx0 hx1 j).1
        (sThreeSourceOrbit_ne_zero_and_ne_one hx0 hx1 j).2 =
      abcFinSupport x hx0 hx1 := by
  have h1x_ne : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  ext v
  rw [mem_abcFinSupport_iff, mem_abcFinSupport_iff]
  fin_cases j
  · change (v (x⁻¹) ≠ 1 ∨ v (1 - x⁻¹) ≠ 1) ↔ (v x ≠ 1 ∨ v (1 - x) ≠ 1)
    have hsub : (1 : K) - x⁻¹ = -(1 - x) / x := by field_simp [hx0]; ring
    rw [map_inv₀, inv_ne_one, hsub, map_div₀, map_neg_eq_map]
    by_cases hvx : v x = 1 <;> simp [hvx]
  · change (v ((1 - x)⁻¹) ≠ 1 ∨ v (1 - (1 - x)⁻¹) ≠ 1) ↔ (v x ≠ 1 ∨ v (1 - x) ≠ 1)
    have hsub : (1 : K) - (1 - x)⁻¹ = -x / (1 - x) := by field_simp [h1x_ne]; ring
    rw [map_inv₀, inv_ne_one, hsub, map_div₀, map_neg_eq_map]
    by_cases hv1x : v (1 - x) = 1 <;> simp [hv1x]
  · rfl

/-- `logarithmicRadical` is invariant across all three coordinates of `sThreeSourceOrbit x`. -/
lemma logarithmicRadical_sThreeSourceOrbit_eq {K : Type*} [Field K] [NumberField K]
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (j : Fin 3) :
    logarithmicRadical (sThreeSourceOrbit x j) = logarithmicRadical x := by
  apply mul_left_cancel₀ (finrank_rat_cast_pos K).ne'
  rw [finrank_mul_logarithmicRadical_eq
      (sThreeSourceOrbit_ne_zero_and_ne_one hx0 hx1 j).1
      (sThreeSourceOrbit_ne_zero_and_ne_one hx0 hx1 j).2,
    finrank_mul_logarithmicRadical_eq hx0 hx1,
    abcFinSupport_sThreeSourceOrbit_eq hx0 hx1 j]

/-- Height of each `sThreeOrbitCenters x j` is at most `Height.logHeight₁ x + n_K * log 2`. -/
lemma logHeight₁_sThreeOrbitCenters_le {K : Type*} [Field K] [NumberField K]
    {x : K} (hx0 : x ≠ 0) (j : Fin 3) :
    Height.logHeight₁ (sThreeOrbitCenters x j) ≤
      Height.logHeight₁ x + (Module.finrank ℚ K : ℝ) * Real.log 2 := by
  fin_cases j
  · change Height.logHeight₁ ((1 - x)⁻¹) ≤ _
    rw [Height.logHeight₁_inv]
    have h := Height.logHeight₁_sub_le (1 : K) x
    rw [Height.logHeight₁_one, NumberField.totalWeight_eq_finrank] at h
    linarith
  · change Height.logHeight₁ (x⁻¹) ≤ _
    rw [Height.logHeight₁_inv]
    have hnn : 0 ≤ (Module.finrank ℚ K : ℝ) * Real.log 2 :=
      mul_nonneg (finrank_rat_cast_pos K).le (Real.log_nonneg (by norm_num))
    linarith
  · exact logHeight₁_abcInvolution_le hx0

/-- Height of each `sThreeOrbitCenters x j` is at least `Height.logHeight₁ x - n_K * log 2`. -/
lemma logHeight₁_le_sThreeOrbitCenters_add {K : Type*} [Field K] [NumberField K]
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (j : Fin 3) :
    Height.logHeight₁ x ≤
      Height.logHeight₁ (sThreeOrbitCenters x j) + (Module.finrank ℚ K : ℝ) * Real.log 2 := by
  fin_cases j
  · change Height.logHeight₁ x ≤ Height.logHeight₁ ((1 - x)⁻¹) + _
    rw [Height.logHeight₁_inv]
    have h := Height.logHeight₁_sub_le (1 : K) (1 - x)
    have heq : (1 : K) - (1 - x) = x := by ring
    rw [heq, Height.logHeight₁_one, NumberField.totalWeight_eq_finrank] at h
    linarith
  · change Height.logHeight₁ x ≤ Height.logHeight₁ (x⁻¹) + _
    rw [Height.logHeight₁_inv]
    have hnn : 0 ≤ (Module.finrank ℚ K : ℝ) * Real.log 2 :=
      mul_nonneg (finrank_rat_cast_pos K).le (Real.log_nonneg (by norm_num))
    linarith
  · exact logHeight₁_le_abcInvolution_add hx0 hx1

private lemma logHeight₁_eq_zero_of_pow_eq_one {K : Type*} [Field K] [NumberField K]
    {z : K} {M : ℕ} (hM : 1 ≤ M) (hz : z ^ M = 1) :
    Height.logHeight₁ z = 0 := by
  have h := Height.logHeight₁_pow z M
  rw [hz, Height.logHeight₁_one] at h
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  exact (mul_eq_zero.mp h.symm).resolve_left hM_ne

/-- **Powered `S₃`-Orbit Degeneracy & Collision Height Bound**:
For every `x ∈ K \ {0, 1}` and `1 ≤ M`:
1. `sThreePowerCenters x M j ≠ 0` for all `j : Fin 3`, and
2. Whenever `sThreePowerCenters x M` hits `1` or fails to be pairwise injective,
   `Height.logHeight₁ x ≤ [K : ℚ] * Real.log 2` (equivalently `absoluteLogHeight x ≤ Real.log 2`). -/
theorem sThreePowerCenters_collision_logHeight₁_le {K : Type*} [Field K] [NumberField K]
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) {M : ℕ} (hM : 1 ≤ M) :
    (∀ j : Fin 3, sThreePowerCenters x M j ≠ 0) ∧
      (((∃ j : Fin 3, sThreePowerCenters x M j = 1) ∨
          ¬ Function.Injective (sThreePowerCenters x M)) →
        Height.logHeight₁ x ≤ (Module.finrank ℚ K : ℝ) * Real.log 2) := by
  have h1x_ne : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hx1_ne : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have hnz_base : ∀ j : Fin 3, sThreeOrbitCenters x j ≠ 0 := by
    intro j
    rw [← abcInvolution_sThreeSourceOrbit_eq hx0 hx1 j]
    exact abcInvolution_ne_zero
      (sThreeSourceOrbit_ne_zero_and_ne_one hx0 hx1 j).1
      (sThreeSourceOrbit_ne_zero_and_ne_one hx0 hx1 j).2
  have hnz_pow : ∀ j : Fin 3, sThreePowerCenters x M j ≠ 0 :=
    fun j => pow_ne_zero M (hnz_base j)
  refine ⟨hnz_pow, ?_⟩
  intro hdeg
  rcases hdeg with ⟨j, hj1⟩ | hnot_inj
  · have h0 : Height.logHeight₁ (sThreeOrbitCenters x j) = 0 :=
      logHeight₁_eq_zero_of_pow_eq_one hM hj1
    have hle := logHeight₁_le_sThreeOrbitCenters_add hx0 hx1 j
    linarith
  · rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    rcases hnot_inj with ⟨j₁, j₂, heq, hne⟩
    have hneg_pow2 : ∀ {a : K}, (-a) ^ M = 1 → a ^ (2 * M) = 1 := by
      intro a ha
      calc
        a ^ (2 * M) = (a ^ 2) ^ M := pow_mul a 2 M
        _ = ((-a) ^ 2) ^ M := by rw [neg_sq]
        _ = (-a) ^ (2 * M) := (pow_mul (-a) 2 M).symm
        _ = ((-a) ^ M) ^ 2 := by rw [mul_comm 2 M, pow_mul]
        _ = 1 := by rw [ha, one_pow]
    have hpair01 : sThreePowerCenters x M 0 = sThreePowerCenters x M 1 →
        Height.logHeight₁ x ≤ (Module.finrank ℚ K : ℝ) * Real.log 2 := by
      intro h01
      have hquot : (-abcInvolution x) ^ M = 1 := by
        have hbase : -abcInvolution x = sThreeOrbitCenters x 0 / sThreeOrbitCenters x 1 := by
          change -(x / (x - 1)) = (1 - x)⁻¹ / x⁻¹
          field_simp [hx0, h1x_ne, hx1_ne]; ring
        rw [hbase, div_pow]
        change sThreePowerCenters x M 0 / sThreePowerCenters x M 1 = 1
        rw [h01, div_self (hnz_pow 1)]
      have h0 : Height.logHeight₁ (abcInvolution x) = 0 :=
        logHeight₁_eq_zero_of_pow_eq_one (by omega : 1 ≤ 2 * M) (hneg_pow2 hquot)
      have hle := logHeight₁_le_abcInvolution_add hx0 hx1
      linarith
    have hpair02 : sThreePowerCenters x M 0 = sThreePowerCenters x M 2 →
        Height.logHeight₁ x ≤ (Module.finrank ℚ K : ℝ) * Real.log 2 := by
      intro h02
      have hquot : (-x) ^ M = 1 := by
        have hbase : -x = sThreeOrbitCenters x 2 / sThreeOrbitCenters x 0 := by
          change -x = (x / (x - 1)) / (1 - x)⁻¹
          field_simp [h1x_ne, hx1_ne]; ring
        rw [hbase, div_pow]
        change sThreePowerCenters x M 2 / sThreePowerCenters x M 0 = 1
        rw [← h02, div_self (hnz_pow 0)]
      have h0 : Height.logHeight₁ x = 0 :=
        logHeight₁_eq_zero_of_pow_eq_one (by omega : 1 ≤ 2 * M) (hneg_pow2 hquot)
      have hnn : 0 ≤ (Module.finrank ℚ K : ℝ) * Real.log 2 :=
        mul_nonneg (finrank_rat_cast_pos K).le (Real.log_nonneg (by norm_num))
      linarith
    have hpair12 : sThreePowerCenters x M 1 = sThreePowerCenters x M 2 →
        Height.logHeight₁ x ≤ (Module.finrank ℚ K : ℝ) * Real.log 2 := by
      intro h12
      let ζ : K := x ^ 2 / (x - 1)
      have hζ_pow : ζ ^ M = 1 := by
        have hbase : ζ = sThreeOrbitCenters x 2 / sThreeOrbitCenters x 1 := by
          change x ^ 2 / (x - 1) = (x / (x - 1)) / x⁻¹
          field_simp [hx0, hx1_ne]
        rw [hbase, div_pow]
        change sThreePowerCenters x M 2 / sThreePowerCenters x M 1 = 1
        rw [← h12, div_self (hnz_pow 1)]
      have hreal_pow1 : ∀ {r : ℝ}, 0 ≤ r → r ^ M = 1 → r = 1 := by
        intro r hr hpow
        by_contra hne1
        rcases lt_or_gt_of_ne hne1 with hlt | hgt
        · linarith [pow_lt_one₀ hr hlt (by omega : M ≠ 0)]
        · linarith [one_lt_pow₀ hgt (by omega : M ≠ 0)]
      have hfin_one : ∀ v : NumberField.FinitePlace K, max (v x) 1 = 1 := by
        intro v
        have hvζ : v ζ = 1 := by
          apply hreal_pow1 (apply_nonneg v ζ)
          rw [← map_pow, hζ_pow, map_one]
        suffices hvx_le : v x ≤ 1 from max_eq_right hvx_le
        by_contra hgt
        push Not at hgt
        have hv1 : v (1 : K) = 1 := map_one v
        have hvx_le_sub : v x ≤ v (x - 1) := by
          have h := NumberField.FinitePlace.add_le v (x - 1) 1
          rw [sub_add_cancel, hv1] at h
          rcases le_max_iff.mp h with h1 | h2
          · exact h1
          · linarith
        have hvsub_le_x : v (x - 1) ≤ v x := by
          have h := NumberField.FinitePlace.add_le v x (-1)
          rw [← sub_eq_add_neg, map_neg_eq_map, hv1] at h
          exact h.trans (max_eq_left hgt.le).le
        have hveq : v (x - 1) = v x := le_antisymm hvsub_le_x hvx_le_sub
        have hvζ_eq : v ζ = v x := by
          dsimp only [ζ]
          rw [map_div₀, map_pow, hveq, sq, mul_div_cancel_right₀ _ (zero_lt_one.trans hgt).ne']
        linarith
      have harch_le2 : ∀ w : NumberField.InfinitePlace K, max (w x) 1 ≤ 2 := by
        intro w
        have hwζ : w ζ = 1 := by
          apply hreal_pow1 (apply_nonneg w ζ)
          rw [← map_pow, hζ_pow, map_one]
        have hx2_eq : x ^ 2 = ζ * (x - 1) := by
          dsimp only [ζ]; field_simp [hx1_ne]
        have hwx_sq : (w x) ^ 2 ≤ w x + 1 := by
          have h1 : (w x) ^ 2 = w (x - 1) := by
            rw [← map_pow, hx2_eq, map_mul, hwζ, one_mul]
          have h2 : w (x - 1) ≤ w x + 1 := by
            have htri : w (x + (-1)) ≤ w x + w (-1) := w.val.add_le x (-1)
            have hneg : w (-1 : K) = 1 := (w.1.map_neg 1).trans (map_one w)
            rwa [← sub_eq_add_neg, hneg] at htri
          linarith
        have hwx_le2 : w x ≤ 2 := by nlinarith [apply_nonneg w x]
        exact max_le hwx_le2 (by norm_num)
      have hmul_le : Height.mulHeight₁ x ≤ (2 : ℝ) ^ (Module.finrank ℚ K) := by
        rw [NumberField.mulHeight₁_eq x]
        have hfin_prod : (∏ᶠ v : NumberField.FinitePlace K, max (v x) 1) = 1 := by
          simp_rw [hfin_one]; exact finprod_one
        rw [hfin_prod, mul_one]
        calc
          (∏ w : NumberField.InfinitePlace K, max (w x) 1 ^ w.mult)
            ≤ ∏ w : NumberField.InfinitePlace K, (2 : ℝ) ^ w.mult := by
              refine Finset.prod_le_prod₀
                (fun w _ => pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _)
                fun w _ => pow_le_pow_left₀ (le_trans zero_le_one (le_max_right _ _))
                  (harch_le2 w) _
          _ = (2 : ℝ) ^ (Module.finrank ℚ K) := by
              rw [Finset.prod_pow_eq_pow_sum, NumberField.InfinitePlace.sum_mult_eq]
      rw [Height.logHeight₁_eq_log_mulHeight₁]
      have hlog := Real.log_le_log (Height.mulHeight₁_pos x) hmul_le
      rwa [Real.log_pow] at hlog
    fin_cases j₁ <;> fin_cases j₂
    · exact absurd rfl hne
    · exact hpair01 heq
    · exact hpair02 heq
    · exact hpair01 heq.symm
    · exact absurd rfl hne
    · exact hpair12 heq
    · exact hpair02 heq.symm
    · exact hpair12 heq.symm
    · exact absurd rfl hne

/-- **Power-Lifted 3-Cusp `S₃`-Orbit Simultaneous Adelic Proximity Extraction**:
Lifts `extract_sThreeOrbit_simultaneous_proximity` to `z = sThreePowerCenters x (fieldExponent K)`
while exposing `e_fin : FinitePlace K → ℕ` (`δ_fin v = (N(v) ^ (e_fin v))⁻¹`) and
`1 / 2 ≤ w (z j) ≤ 2`, retaining a single (`1 × [K : ℚ] * W`) radical rounding loss across
`abcFinSupport x`. -/
theorem extract_sThreeOrbit_power_simultaneous_proximity {K : Type*} [Field K] [NumberField K]
    {x : K} (hx_zero : x ≠ 0) (hx_one : x ≠ 1)
    {W : ℝ} (hW_rad : logarithmicRadical x ≤ W)
    {d : ℕ} (hd : 1 ≤ d) :
    let M_K : ℕ := fieldExponent K
    let z : Fin 3 → K := sThreePowerCenters x M_K
    let n_K : ℝ := (Module.finrank ℚ K : ℝ)
    ∃ (T_fin : Fin 3 → Finset (NumberField.FinitePlace K))
      (e_fin : NumberField.FinitePlace K → ℕ)
      (g_arch : Fin 3 → NumberField.InfinitePlace K → ℝ),
      let δ_fin : NumberField.FinitePlace K → ℝ :=
        fun v => (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (e_fin v))⁻¹
      let G_center : Fin 3 → ℝ := fun j =>
        (∑ v ∈ T_fin j, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
          ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch j w
      Pairwise (fun j₁ j₂ => Disjoint (T_fin j₁) (T_fin j₂)) ∧
      (∀ (j : Fin 3), ∀ v ∈ T_fin j, (1 : ℝ) < v (sThreeSourceOrbit x j)) ∧
      (∀ (j : Fin 3), ∀ v ∈ T_fin j, 0 < δ_fin v ∧ δ_fin v ≤ 1) ∧
      (∀ (j : Fin 3),
        (∑ v ∈ T_fin j, Real.log ((δ_fin v)⁻¹)) =
          ∑ v ∈ T_fin j, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ∧
      (∀ (j : Fin 3), ∀ v ∈ T_fin j,
        v (z j) = 1 ∧ ∀ q : ℕ, q ≤ d → v (z j - 1) ≤ (δ_fin v) ^ q) ∧
      (∀ (j : Fin 3) (w : NumberField.InfinitePlace K), 0 ≤ g_arch j w) ∧
      (∀ (w : NumberField.InfinitePlace K) (j₁ j₂ : Fin 3),
        0 < g_arch j₁ w → 0 < g_arch j₂ w → j₁ = j₂) ∧
      (∀ (j : Fin 3) (w : NumberField.InfinitePlace K), 0 < g_arch j w →
        1 / 2 ≤ w (z j) ∧ w (z j) ≤ 2 ∧
          ∀ q : ℕ, q ≤ d → w (z j - 1) ≤ Real.exp (-(q : ℝ) * g_arch j w)) ∧
      (3 * Height.logHeight₁ x - n_K * Real.log 2) / (d : ℝ) -
          n_K * W - 3 * n_K * Real.log (8 * (M_K : ℝ)) ≤ ∑ j : Fin 3, G_center j ∧
      ∑ j : Fin 3, G_center j ≤
        (3 * Height.logHeight₁ x + n_K * Real.log 2) / (d : ℝ) := by
  classical
  intro M_K z n_K
  let u : Fin 3 → K := sThreeSourceOrbit x
  have hM_pos : 1 ≤ M_K := fieldExponent_pos K
  have hM_ge1 : (1 : ℝ) ≤ (M_K : ℝ) := Nat.one_le_cast.mpr hM_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hd)
  have hu_nz : ∀ j : Fin 3, u j ≠ 0 :=
    fun j => (sThreeSourceOrbit_ne_zero_and_ne_one hx_zero hx_one j).1
  have hu_n1 : ∀ j : Fin 3, u j ≠ 1 :=
    fun j => (sThreeSourceOrbit_ne_zero_and_ne_one hx_zero hx_one j).2
  have hdiv_u : ∀ j : Fin 3, ∃ (a b : 𝓞 K), b ≠ 0 ∧ a ≠ 0 ∧ u j = (a : K) / (b : K) := by
    intro j
    obtain ⟨a, b, hb_mem, heq⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (u j)
    have hb_ne : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb_mem
    have hdiv : u j = (a : K) / (b : K) := by
      simpa [NumberField.RingOfIntegers.coe_eq_algebraMap] using heq.symm
    have ha_ne : a ≠ 0 := by
      intro ha0; apply hu_nz j; rw [hdiv, ha0]; simp
    exact ⟨a, b, hb_ne, ha_ne, hdiv⟩
  choose a_u b_u hb_ne ha_ne hu_div using hdiv_u
  let m_a : Fin 3 → NumberField.FinitePlace K → ℕ :=
    fun j v => multiplicity v.maximalIdeal.asIdeal (Ideal.span {a_u j})
  let m_b : Fin 3 → NumberField.FinitePlace K → ℕ :=
    fun j v => multiplicity v.maximalIdeal.asIdeal (Ideal.span {b_u j})
  let k_v : Fin 3 → NumberField.FinitePlace K → ℕ := fun j v => m_b j v - m_a j v
  let e_j : Fin 3 → NumberField.FinitePlace K → ℕ := fun j v => (k_v j v) / d
  let T_fin : Fin 3 → Finset (NumberField.FinitePlace K) := fun j =>
    (abcFinSupport x hx_zero hx_one).filter fun v => (1 : ℝ) < v (u j) ∧ 1 ≤ e_j j v
  let e_fin : NumberField.FinitePlace K → ℕ := fun v =>
    ∑ j : Fin 3, if (1 : ℝ) < v (u j) then e_j j v else 0
  let δ_fin : NumberField.FinitePlace K → ℝ :=
    fun v => (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (e_fin v))⁻¹
  let g_arch : Fin 3 → NumberField.InfinitePlace K → ℝ :=
    fun j w => max 0 (Real.log (w (u j) / (8 * (M_K : ℝ))) / (d : ℝ))
  have hvu_zpow : ∀ (j : Fin 3) (v : NumberField.FinitePlace K),
      v (u j) = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ ((m_b j v : ℤ) - (m_a j v : ℤ)) := by
    intro j v
    have hma := NumberField.FinitePlace.apply_mul_absNorm_pow_eq_one v (ha_ne j)
    have hmb := NumberField.FinitePlace.apply_mul_absNorm_pow_eq_one v (hb_ne j)
    have hN_pos : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast
        (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal))
    have hva : v (a_u j : K) =
        ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (-(m_a j v : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
      apply mul_right_cancel₀ (pow_pos hN_pos (m_a j v)).ne'
      rw [inv_mul_cancel₀ (pow_pos hN_pos (m_a j v)).ne']
      exact hma
    have hvb : v (b_u j : K) =
        ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (-(m_b j v : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
      apply mul_right_cancel₀ (pow_pos hN_pos (m_b j v)).ne'
      rw [inv_mul_cancel₀ (pow_pos hN_pos (m_b j v)).ne']
      exact hmb
    rw [hu_div j, map_div₀, hva, hvb, ← zpow_sub₀ hN_pos.ne']
    congr 1; ring
  have hvu_gt_iff : ∀ (j : Fin 3) (v : NumberField.FinitePlace K),
      (1 : ℝ) < v (u j) →
        v (u j) = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (k_v j v) ∧
        Real.posLog (v (u j)) =
          (k_v j v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    intro j v hvu
    have hN_gt1 : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    have hmb_gt : m_a j v < m_b j v := by
      by_contra hle
      have hle1 : v (u j) ≤ 1 := by
        rw [hvu_zpow j v]
        exact zpow_le_one_of_nonpos₀ hN_gt1.le (by omega)
      linarith
    have hk_eq : ((m_b j v : ℤ) - (m_a j v : ℤ)) = (k_v j v : ℤ) := by dsimp only [k_v]; omega
    have hv_pow : v (u j) = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (k_v j v) := by
      rw [hvu_zpow j v, hk_eq, zpow_natCast]
    refine ⟨hv_pow, ?_⟩
    rw [Real.posLog_eq_log_max_one (apply_nonneg v (u j)), max_eq_right hvu.le, hv_pow, Real.log_pow]
  have he_fin_eq : ∀ (j : Fin 3) (v : NumberField.FinitePlace K),
      (1 : ℝ) < v (u j) → e_fin v = e_j j v := by
    intro j v hvu
    dsimp only [e_fin]
    rw [Finset.sum_eq_single j]
    · simp only [hvu, ↓reduceIte]
    · intro j' _ hne
      have hnot : ¬ ((1 : ℝ) < v (u j')) := fun h' =>
        hne ((finitePlace_trichotomy_disjoint hx_zero hx_one v).1 j' j h' hvu)
      simp only [hnot, ↓reduceIte]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  have hT_disj : Pairwise fun j₁ j₂ => Disjoint (T_fin j₁) (T_fin j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hne ((finitePlace_trichotomy_disjoint hx_zero hx_one v).1 j₁ j₂
      (Finset.mem_filter.mp hv1).2.1 (Finset.mem_filter.mp hv2).2.1)
  have hg_pos_iff : ∀ (j : Fin 3) (w : NumberField.InfinitePlace K),
      0 < g_arch j w →
        g_arch j w = Real.log (w (u j) / (8 * (M_K : ℝ))) / (d : ℝ) ∧
          8 * (M_K : ℝ) < w (u j) := by
    intro j w hgw
    have hlog_pos : 0 < Real.log (w (u j) / (8 * (M_K : ℝ))) / (d : ℝ) := by
      dsimp only [g_arch] at hgw
      by_contra hle
      have hmax : max (0 : ℝ) (Real.log (w (u j) / (8 * (M_K : ℝ))) / (d : ℝ)) = 0 :=
        max_eq_left (not_lt.mp hle)
      linarith
    have hgw_eq : g_arch j w = Real.log (w (u j) / (8 * (M_K : ℝ))) / (d : ℝ) :=
      max_eq_right hlog_pos.le
    have hdiv_gt1 : 1 < w (u j) / (8 * (M_K : ℝ)) := by
      have hl : 0 < Real.log (w (u j) / (8 * (M_K : ℝ))) :=
        (div_pos_iff_of_pos_right hd_pos).mp hlog_pos
      by_contra hle
      have hnn : 0 ≤ w (u j) / (8 * (M_K : ℝ)) :=
        div_nonneg (apply_nonneg w (u j)) (by positivity)
      exact not_le_of_gt hl (Real.log_nonpos hnn (not_lt.mp hle))
    have h8M_pos : 0 < 8 * (M_K : ℝ) := by positivity
    have hwu_gt : 1 * (8 * (M_K : ℝ)) < w (u j) := (lt_div_iff₀ h8M_pos).mp hdiv_gt1
    exact ⟨hgw_eq, by linarith⟩
  let G_center : Fin 3 → ℝ := fun j =>
    (∑ v ∈ T_fin j, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
      ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch j w
  have hHu_each : ∀ j : Fin 3,
      Height.logHeight₁ (u j) =
        (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.posLog (w (u j))) +
          ∑ v ∈ abcFinSupport x hx_zero hx_one, Real.posLog (v (u j)) := by
    intro j
    rw [NumberField.logHeight₁_eq (u j)]
    congr 1
    refine finsum_eq_sum_of_support_subset _ fun v hv => ?_
    rw [Function.mem_support] at hv
    have hgt1 : (1 : ℝ) < v (u j) := by
      by_contra hle
      apply hv
      rw [Real.posLog_eq_log_max_one (apply_nonneg v (u j)), max_eq_left (not_lt.mp hle),
        Real.log_one]
    exact Finset.mem_coe.mpr ((finitePlace_trichotomy_disjoint hx_zero hx_one v).2.mpr ⟨j, hgt1⟩)
  have hHu_sum :
      (∑ j : Fin 3, Height.logHeight₁ (u j)) =
        2 * Height.logHeight₁ x + Height.logHeight₁ (1 - x) := by
    rw [Fin.sum_univ_three]
    change Height.logHeight₁ (x⁻¹) + Height.logHeight₁ ((1 - x)⁻¹) + Height.logHeight₁ x = _
    rw [Height.logHeight₁_inv, Height.logHeight₁_inv]
    ring
  refine ⟨T_fin, e_fin, g_arch, hT_disj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j v hv; exact (Finset.mem_filter.mp hv).2.1
  · intro j v _
    have hN_gt1 : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    refine ⟨by dsimp only [δ_fin]; positivity, ?_⟩
    dsimp only [δ_fin]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hN_gt1.le)
  · intro j
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [δ_fin]; rw [inv_inv, Real.log_pow]
  · intro j v hv
    have hvu : (1 : ℝ) < v (u j) := (Finset.mem_filter.mp hv).2.1
    have hv1 : v (1 : K) = 1 := map_one v
    have hvu_le : v (u j) ≤ v (u j - 1) := by
      have h := NumberField.FinitePlace.add_le v (u j - 1) 1
      rw [sub_add_cancel, hv1] at h
      rcases le_max_iff.mp h with h1 | h2
      · exact h1
      · linarith
    have hvsub_le : v (u j - 1) ≤ v (u j) := by
      have h := NumberField.FinitePlace.add_le v (u j) (-1)
      rw [← sub_eq_add_neg, map_neg_eq_map, hv1] at h
      exact h.trans (max_eq_left hvu.le).le
    have hv_eq : v (u j - 1) = v (u j) := le_antisymm hvsub_le hvu_le
    have hbase_eq : sThreeOrbitCenters x j = abcInvolution (u j) :=
      (abcInvolution_sThreeSourceOrbit_eq hx_zero hx_one j).symm
    have hv_base1 : v (sThreeOrbitCenters x j) = 1 := by
      rw [hbase_eq]; dsimp only [abcInvolution]
      rw [map_div₀, hv_eq, div_self (zero_lt_one.trans hvu).ne']
    have hvz1 : v (z j) = 1 := by
      dsimp only [z, sThreePowerCenters]; rw [map_pow, hv_base1, one_pow]
    refine ⟨hvz1, ?_⟩
    intro q hqd
    have hpow := finitePlace_pow_sub_one_le v hv_base1 M_K
    have hv_base_sub : v (sThreeOrbitCenters x j - 1) =
        (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (k_v j v))⁻¹ := by
      rw [hbase_eq, abcInvolution_sub_one (hu_n1 j), map_inv₀, hv_eq, (hvu_gt_iff j v hvu).1]
    have hqe_le : e_fin v * q ≤ k_v j v := by
      rw [he_fin_eq j v hvu]; dsimp only [e_j]
      calc
        (k_v j v / d) * q ≤ (k_v j v / d) * d := Nat.mul_le_mul_left _ hqd
        _ = d * (k_v j v / d) := mul_comm _ _
        _ ≤ k_v j v := Nat.mul_div_le (k_v j v) d
    have hN_gt1 : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    dsimp only [z, sThreePowerCenters, δ_fin]
    rw [inv_pow, ← pow_mul]
    exact hpow.trans (hv_base_sub ▸
      inv_anti₀ (pow_pos (zero_lt_one.trans hN_gt1) _) (pow_le_pow_right₀ hN_gt1.le hqe_le))
  · intro j w; exact le_max_left 0 _
  · intro w j₁ j₂ h1 h2
    have hw1 : (8 : ℝ) < w (u j₁) := by linarith [(hg_pos_iff j₁ w h1).2]
    have hw2 : (8 : ℝ) < w (u j₂) := by linarith [(hg_pos_iff j₂ w h2).2]
    exact infinitePlace_sThreeSourceOrbit_disjoint hx_zero hx_one w j₁ j₂ hw1 hw2
  · intro j w hgw
    obtain ⟨hgw_eq, hwu_gt⟩ := hg_pos_iff j w hgw
    have hbase_eq : sThreeOrbitCenters x j = abcInvolution (u j) :=
      (abcInvolution_sThreeSourceOrbit_eq hx_zero hx_one j).symm
    have hz_eq : z j = (abcInvolution (u j)) ^ M_K := by
      dsimp only [z, sThreePowerCenters]; rw [hbase_eq]
    obtain ⟨hlo, hsub1⟩ := infinitePlace_involution_pow_sub_one_le w (hu_n1 j) hM_pos hwu_gt
    rw [← hz_eq] at hlo hsub1
    have hhi : w (z j) ≤ 2 := by
      have htri : w (z j) ≤ w (1 : K) + w (z j - 1) := by
        have h := w.val.add_le 1 (z j - 1); rwa [add_sub_cancel] at h
      rw [map_one] at htri
      have hsub_le1 : w (z j - 1) ≤ 1 :=
        hsub1.trans ((div_le_one (by linarith)).mpr hwu_gt.le)
      linarith
    refine ⟨hlo, hhi, ?_⟩
    intro q hqd
    have hdiv_pos : 0 < (8 * (M_K : ℝ)) / w (u j) := div_pos (by positivity) (by linarith)
    have hlog_eq : Real.log ((8 * (M_K : ℝ)) / w (u j)) = -((d : ℝ) * g_arch j w) := by
      rw [hgw_eq, mul_div_cancel₀ _ hd_pos.ne', Real.log_div (by positivity) (by linarith),
        Real.log_div (by linarith) (by positivity)]
      ring
    have hqd_r : (q : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hqd
    calc
      w (z j - 1) ≤ (8 * (M_K : ℝ)) / w (u j) := hsub1
      _ = Real.exp (Real.log ((8 * (M_K : ℝ)) / w (u j))) := (Real.exp_log hdiv_pos).symm
      _ = Real.exp (-((d : ℝ) * g_arch j w)) := by rw [hlog_eq]
      _ ≤ Real.exp (-(q : ℝ) * g_arch j w) := by
          apply Real.exp_le_exp.mpr
          nlinarith [mul_le_mul_of_nonneg_right hqd_r hgw.le]
  · -- Lower bound: (3 * h₁(x) - n_K * log 2) / d - n_K * W - 3 * n_K * log (8 * M_K) ≤ ∑ j, G_center j
    have h1x_bound : Height.logHeight₁ x ≤ Height.logHeight₁ (1 - x) + n_K * Real.log 2 := by
      have h := Height.logHeight₁_sub_le (1 : K) (1 - x)
      have heq : (1 : K) - (1 - x) = x := by ring
      rw [heq, Height.logHeight₁_one, NumberField.totalWeight_eq_finrank] at h
      linarith
    have h1x_div :
        (3 * Height.logHeight₁ x - n_K * Real.log 2) / (d : ℝ) ≤
          (2 * Height.logHeight₁ x + Height.logHeight₁ (1 - x)) / (d : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hd_pos.le
    have hfin_joint_low :
        (∑ j : Fin 3, ∑ v ∈ abcFinSupport x hx_zero hx_one, Real.posLog (v (u j))) / (d : ℝ) -
            n_K * W ≤
          ∑ j : Fin 3,
            ∑ v ∈ T_fin j, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      have hrhs_swap :
          (∑ j : Fin 3,
              ∑ v ∈ T_fin j, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
            ∑ v ∈ abcFinSupport x hx_zero hx_one,
              ∑ j : Fin 3,
                (if v ∈ T_fin j then
                  (e_j j v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
                else 0) := by
        calc
          (∑ j : Fin 3,
              ∑ v ∈ T_fin j, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
            = ∑ j : Fin 3,
                ∑ v ∈ abcFinSupport x hx_zero hx_one,
                  (if v ∈ T_fin j then
                    (e_j j v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
                  else 0) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              have hcongr :
                  (∑ v ∈ T_fin j,
                      (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
                    ∑ v ∈ T_fin j,
                      (e_j j v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
                refine Finset.sum_congr rfl fun v hv => ?_
                rw [he_fin_eq j v (Finset.mem_filter.mp hv).2.1]
              rw [hcongr, ← Finset.sum_filter]
              congr 1; ext v; simp only [Finset.mem_filter]
              exact ⟨fun hv => ⟨Finset.filter_subset _ _ hv, hv⟩, fun h => h.2⟩
          _ = _ := Finset.sum_comm
      rw [Finset.sum_comm (s := Finset.univ), Finset.sum_div, hrhs_swap]
      have hrad_le :
          (∑ v ∈ abcFinSupport x hx_zero hx_one,
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤ n_K * W := by
        rw [← finrank_mul_logarithmicRadical_eq hx_zero hx_one]
        exact mul_le_mul_of_nonneg_left hW_rad (finrank_rat_cast_pos K).le
      suffices hpt :
          ∀ v ∈ abcFinSupport x hx_zero hx_one,
            (∑ j : Fin 3, Real.posLog (v (u j))) / (d : ℝ) -
                Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤
              ∑ j : Fin 3,
                (if v ∈ T_fin j then
                  (e_j j v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
                else 0) by
        have hsum_pt := Finset.sum_le_sum hpt
        rw [Finset.sum_sub_distrib] at hsum_pt
        linarith
      intro v hv
      obtain ⟨j₀, hj₀⟩ := (finitePlace_trichotomy_disjoint hx_zero hx_one v).2.mp hv
      have hsum_single :
          (∑ j : Fin 3, Real.posLog (v (u j))) = Real.posLog (v (u j₀)) := by
        rw [Finset.sum_eq_single j₀]
        · intro j _ hne
          have hle1 : v (u j) ≤ 1 := by
            by_contra hgt
            exact hne ((finitePlace_trichotomy_disjoint hx_zero hx_one v).1 j j₀
              (not_le.mp hgt) hj₀)
          rw [Real.posLog_eq_log_max_one (apply_nonneg v (u j)), max_eq_left hle1, Real.log_one]
        · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
      rw [hsum_single, (hvu_gt_iff j₀ v hj₀).2]
      have hlogN_nn : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
        Real.log_nonneg (by
          exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
      have hnonneg_other : ∀ j : Fin 3,
          0 ≤ (if v ∈ T_fin j then
                (e_j j v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
              else 0) := by
        intro j; split_ifs
        · positivity
        · exact le_rfl
      refine le_trans ?_
        (Finset.single_le_sum (fun j _ => hnonneg_other j) (Finset.mem_univ j₀))
      by_cases hvT : v ∈ T_fin j₀
      · simp only [hvT, ↓reduceIte]
        have hdiv_lt : (k_v j₀ v : ℝ) / (d : ℝ) - 1 ≤ (e_j j₀ v : ℝ) := by
          dsimp only [e_j]
          rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
          have hnat : k_v j₀ v < d * (k_v j₀ v / d + 1) := by
            have h1 := Nat.div_add_mod (k_v j₀ v) d
            have h2 := Nat.mod_lt (k_v j₀ v) (zero_lt_one.trans_le hd)
            nlinarith
          have hc : (k_v j₀ v : ℝ) < (d : ℝ) * ((k_v j₀ v / d : ℕ) + 1) := by
            exact_mod_cast hnat
          linarith
        have hm := mul_le_mul_of_nonneg_right hdiv_lt hlogN_nn
        linarith [show
          (k_v j₀ v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) / (d : ℝ) -
            Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) =
          ((k_v j₀ v : ℝ) / (d : ℝ) - 1) *
            Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) by ring]
      · simp only [hvT, ↓reduceIte]
        have he0 : e_j j₀ v = 0 := by
          by_contra hne
          exact hvT (Finset.mem_filter.mpr ⟨hv, hj₀, Nat.one_le_iff_ne_zero.mpr hne⟩)
        have hk_lt : k_v j₀ v < d :=
          (Nat.div_eq_zero_iff.mp he0).resolve_left (by omega)
        have hk_le : (k_v j₀ v : ℝ) / (d : ℝ) ≤ 1 := by
          rw [div_le_one hd_pos]; exact_mod_cast hk_lt.le
        have hm := mul_le_mul_of_nonneg_right hk_le hlogN_nn
        linarith [show
          (k_v j₀ v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) / (d : ℝ) =
          ((k_v j₀ v : ℝ) / (d : ℝ)) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) by ring]
    have harch_low : ∀ j : Fin 3,
        (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.posLog (w (u j))) / (d : ℝ) -
            n_K * Real.log (8 * (M_K : ℝ)) ≤
          ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch j w := by
      intro j
      have htot_w : (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ)) = n_K := by
        dsimp only [n_K]
        have hsum_nat : (∑ w : NumberField.InfinitePlace K, w.mult) = Module.finrank ℚ K := by
          rw [← NumberField.totalWeight_eq_sum_mult, NumberField.totalWeight_eq_finrank]
        exact_mod_cast hsum_nat
      have h8M_ge8 : (8 : ℝ) ≤ 8 * (M_K : ℝ) := by linarith
      have hlog8M_nn : (0 : ℝ) ≤ Real.log (8 * (M_K : ℝ)) := Real.log_nonneg (by linarith)
      suffices hpt : ∀ w : NumberField.InfinitePlace K,
          (w.mult : ℝ) * Real.posLog (w (u j)) / (d : ℝ) -
              (w.mult : ℝ) * Real.log (8 * (M_K : ℝ)) ≤
            (w.mult : ℝ) * g_arch j w by
        have hs := Finset.sum_le_sum (s := Finset.univ) fun w _ => hpt w
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, htot_w] at hs
        exact hs
      intro w
      have hwm_nn : (0 : ℝ) ≤ (w.mult : ℝ) := Nat.cast_nonneg w.mult
      have hwu_pos : 0 < w (u j) := NumberField.InfinitePlace.pos_iff.mpr (hu_nz j)
      have hsingle : Real.posLog (w (u j)) / (d : ℝ) - Real.log (8 * (M_K : ℝ)) ≤ g_arch j w := by
        dsimp only [g_arch]
        by_cases hwu1 : w (u j) ≤ 1
        · rw [Real.posLog_eq_log_max_one hwu_pos.le, max_eq_left hwu1, Real.log_one, zero_div,
            zero_sub]
          exact (by linarith : -Real.log (8 * (M_K : ℝ)) ≤ 0).trans (le_max_left 0 _)
        · push Not at hwu1
          rw [Real.posLog_eq_log_max_one hwu_pos.le, max_eq_right hwu1.le,
            Real.log_div hwu_pos.ne' (by positivity)]
          refine le_trans ?_ (le_max_right 0 _)
          rw [sub_div]
          have hdiv_le : Real.log (8 * (M_K : ℝ)) / (d : ℝ) ≤ Real.log (8 * (M_K : ℝ)) :=
            div_le_self hlog8M_nn (by exact_mod_cast hd)
          linarith
      have hm := mul_le_mul_of_nonneg_left hsingle hwm_nn
      linarith [show (w.mult : ℝ) * (Real.posLog (w (u j)) / (d : ℝ) - Real.log (8 * (M_K : ℝ))) =
        (w.mult : ℝ) * Real.posLog (w (u j)) / (d : ℝ) -
          (w.mult : ℝ) * Real.log (8 * (M_K : ℝ)) by ring]
    have harch_sum := Finset.sum_le_sum (s := Finset.univ) fun j _ => harch_low j
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_fin] at harch_sum
    have htot_eq :
        (2 * Height.logHeight₁ x + Height.logHeight₁ (1 - x)) / (d : ℝ) =
          (∑ j : Fin 3, ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.posLog (w (u j))) /
              (d : ℝ) +
            (∑ j : Fin 3, ∑ v ∈ abcFinSupport x hx_zero hx_one, Real.posLog (v (u j))) /
              (d : ℝ) := by
      rw [← hHu_sum, ← add_div]
      congr 1
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => hHu_each j
    have hG_sum :
        (∑ j : Fin 3, G_center j) =
          (∑ j : Fin 3,
              ∑ v ∈ T_fin j, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
            ∑ j : Fin 3, ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch j w :=
      Finset.sum_add_distrib
    rw [nsmul_eq_mul] at harch_sum
    push_cast at harch_sum
    linarith [h1x_div, htot_eq, hG_sum, hfin_joint_low, harch_sum]
  · -- Upper bound: ∑ j, G_center j ≤ (3 * h₁(x) + n_K * log 2) / d
    have hHu_sum_le :
        ∑ j : Fin 3, Height.logHeight₁ (u j) ≤
          3 * Height.logHeight₁ x + n_K * Real.log 2 := by
      rw [hHu_sum]
      have h := Height.logHeight₁_sub_le (1 : K) x
      rw [Height.logHeight₁_one, NumberField.totalWeight_eq_finrank] at h
      linarith
    have hup_each : ∀ j : Fin 3, G_center j ≤ Height.logHeight₁ (u j) / (d : ℝ) := by
      intro j
      dsimp only [G_center]
      rw [hHu_each j, add_comm (∑ w : NumberField.InfinitePlace K, _), add_div]
      refine add_le_add ?_ ?_
      · rw [Finset.sum_div]
        have hsub : T_fin j ⊆ abcFinSupport x hx_zero hx_one := Finset.filter_subset _ _
        refine le_trans (Finset.sum_le_sum fun v hv => ?_)
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ =>
            div_nonneg Real.posLog_nonneg hd_pos.le)
        have hvu : (1 : ℝ) < v (u j) := (Finset.mem_filter.mp hv).2.1
        rw [he_fin_eq j v hvu, (hvu_gt_iff j v hvu).2]
        have hlogN_nn : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
          Real.log_nonneg (by
            exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
        have hdiv_le : (e_j j v : ℝ) ≤ (k_v j v : ℝ) / (d : ℝ) := by
          dsimp only [e_j]
          rw [le_div_iff₀ hd_pos]
          have hnat : (k_v j v / d) * d ≤ k_v j v := by
            rw [mul_comm]; exact Nat.mul_div_le (k_v j v) d
          exact_mod_cast hnat
        have hm := mul_le_mul_of_nonneg_right hdiv_le hlogN_nn
        linarith [show
          (k_v j v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) / (d : ℝ) =
          ((k_v j v : ℝ) / (d : ℝ)) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) by ring]
      · rw [Finset.sum_div]
        refine Finset.sum_le_sum fun w _ => ?_
        have hwm_nn : (0 : ℝ) ≤ (w.mult : ℝ) := Nat.cast_nonneg w.mult
        have hwu_pos : 0 < w (u j) := NumberField.InfinitePlace.pos_iff.mpr (hu_nz j)
        have h8M_ge8 : (8 : ℝ) ≤ 8 * (M_K : ℝ) := by linarith
        have hsingle : g_arch j w ≤ Real.posLog (w (u j)) / (d : ℝ) := by
          dsimp only [g_arch]
          refine max_le (div_nonneg Real.posLog_nonneg hd_pos.le) ?_
          refine div_le_div_of_nonneg_right ?_ hd_pos.le
          by_cases hwu1 : w (u j) ≤ 1
          · rw [Real.posLog_eq_log_max_one hwu_pos.le, max_eq_left hwu1, Real.log_one]
            exact Real.log_nonpos (div_nonneg hwu_pos.le (by positivity))
              ((div_le_one (by positivity)).mpr (hwu1.trans (by linarith)))
          · push Not at hwu1
            rw [Real.posLog_eq_log_max_one hwu_pos.le, max_eq_right hwu1.le]
            exact Real.log_le_log (div_pos hwu_pos (by positivity))
              (div_le_self hwu_pos.le (by linarith))
        have hm := mul_le_mul_of_nonneg_left hsingle hwm_nn
        linarith [show (w.mult : ℝ) * (Real.posLog (w (u j)) / (d : ℝ)) =
          (w.mult : ℝ) * Real.posLog (w (u j)) / (d : ℝ) by ring]
    calc
      ∑ j : Fin 3, G_center j
        ≤ ∑ j : Fin 3, Height.logHeight₁ (u j) / (d : ℝ) :=
          Finset.sum_le_sum fun j _ => hup_each j
      _ = (∑ j : Fin 3, Height.logHeight₁ (u j)) / (d : ℝ) := (Finset.sum_div _ _ _).symm
      _ ≤ (3 * Height.logHeight₁ x + n_K * Real.log 2) / (d : ℝ) :=
          div_le_div_of_nonneg_right hHu_sum_le hd_pos.le

/-! ### Chained 3-Cusp Shell/Fractional Pigeonhole and Sub-Threshold Casoratian Constants -/

/-- Sub-threshold 3-cusp dyadic prime-scale constant `C₁^{(3)}(K) = (3 / 4) * [K : ℚ] < [K : ℚ]`,
operating strictly inside the prime-scale regime `H_x / d < [K : ℚ] * W` where single-center
Pasten proximity `H_x / d - [K : ℚ] * W` becomes nonpositive (and `16 / 3` times smaller than
`abcScaleC1 K = 4 * [K : ℚ]`). -/
noncomputable def casoratian3CuspScaleC1 (K : Type*) [Field K] [NumberField K] : ℝ :=
  (3 / 4) * (Module.finrank ℚ K : ℝ)

/-- Net 3-cusp Casoratian proximity constant dominating all three RHS contributions of
`casoratian_placeDependent_adelic_determinant_bound` (`k = 3`). -/
noncomputable def casoratian3CuspNetC (K : Type*) [Field K] [NumberField K] : ℝ :=
  5200 * genConstantH K * (Module.finrank ℚ K : ℝ) +
    600 * (Module.finrank ℚ K : ℝ) * genConstantW K +
    200 * (Module.finrank ℚ K : ℝ)

/-- Logarithmic radical floor absorbing `shellArchFactor K`, `fieldExponent K`, `genConstantW K`,
and `genConstantH K` logarithmically so `shellArchFactor K` disappears from the asymptotic
exponent constant. -/
noncomputable def casoratian3CuspLogFloor (K : Type*) [Field K] [NumberField K] : ℝ :=
  64 + 2 * casoratian3CuspNetC K / (Module.finrank ℚ K : ℝ) +
    32 * Real.log (8 * (fieldExponent K : ℝ)) +
    32 * Real.log (4 * shellArchFactor K) +
    Real.log (1 + genConstantW K) +
    Real.log (1 + genConstantH K * (Module.finrank ℚ K : ℝ))

/-- 3-cusp radical cutoff `exp (casoratian3CuspLogFloor K)`. -/
noncomputable def casoratian3CuspRadFloor (K : Type*) [Field K] [NumberField K] : ℝ :=
  Real.exp (casoratian3CuspLogFloor K)

/-- 3-cusp pigeonhole exponent coefficient (completely independent of `shellArchFactor K`). -/
noncomputable def casoratian3CuspStarC (K : Type*) [Field K] [NumberField K] : ℝ :=
  casoratian3CuspNetC K +
    3 * (Module.finrank ℚ K : ℝ) * genConstantW K +
    60 * (Module.finrank ℚ K : ℝ)

/-- Quantitative sub-exponential exponent constant `casoratian3CuspMainExpC K` for
`Height.logHeight₁ x` obtained via the 3-cusp `S₃`-orbit shifted Casoratian engine. -/
noncomputable def casoratian3CuspMainExpC (K : Type*) [Field K] [NumberField K] : ℝ :=
  2 * casoratian3CuspStarC K +
    15000 * (Module.finrank ℚ K : ℝ) +
    20 * genConstantW K

/-- **Strict Sub-Threshold Prime-Scale and `4×` Exponent Constant Reduction over Single-Center
Pasten (`SubexponentialBound.lean`)**:
For every algebraic number field `K`:
1. `casoratian3CuspScaleC1 K < [K : ℚ]` and `16 * casoratian3CuspScaleC1 K = 3 * abcScaleC1 K`,
2. `0 < casoratian3CuspMainExpC K`, and
3. `4 * casoratian3CuspMainExpC K < abcMainExpC K` (independent of `shellArchFactor K`). -/
theorem casoratian3CuspMainExpC_lt_abcMainExpC (K : Type*) [Field K] [NumberField K] :
    casoratian3CuspScaleC1 K < (Module.finrank ℚ K : ℝ) ∧
    16 * casoratian3CuspScaleC1 K = 3 * abcScaleC1 K ∧
    0 < casoratian3CuspMainExpC K ∧
    4 * casoratian3CuspMainExpC K < abcMainExpC K := by
  have hn : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.one_le_cast.mpr (finrank_rat_pos K)
  have hCW : 1 ≤ genConstantW K := one_le_genConstantW K
  have hCH : 1 ≤ genConstantH K := one_le_genConstantH K
  have hB0 : 4 ≤ shellArchFactor K := shellArchFactor_ge_four K
  unfold casoratian3CuspScaleC1 casoratian3CuspMainExpC casoratian3CuspStarC
    casoratian3CuspNetC abcMainExpC abcStarC abcNetC abcScaleC1
  refine ⟨by linarith, by ring, by nlinarith, by nlinarith⟩

private lemma casoratian3Cusp_large_W_bounds {K : Type*} [Field K] [NumberField K]
    {W : ℝ} (hW_floor : casoratian3CuspRadFloor K ≤ W) :
    let Ψ_W : ℝ := W * Real.log (Real.log W) / Real.log W
    0 < W ∧
    16 ≤ W ∧
    1 ≤ W ∧
    casoratian3CuspLogFloor K ≤ Real.log W ∧
    64 ≤ Real.log W ∧
    1 ≤ Real.log (Real.log W) ∧
    W / Real.log W ≤ Ψ_W ∧
    Real.log W ≤ Ψ_W ∧
    64 ≤ Ψ_W ∧
    W ≤ Real.exp Ψ_W ∧
    4 * shellArchFactor K ≤ Real.exp Ψ_W ∧
    genConstantW K ≤ Real.exp Ψ_W ∧
    genConstantH K * (Module.finrank ℚ K : ℝ) ≤ Real.exp Ψ_W := by
  intro Ψ_W
  have hn : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.one_le_cast.mpr (finrank_rat_pos K)
  have hCW : 1 ≤ genConstantW K := one_le_genConstantW K
  have hCH : 1 ≤ genConstantH K := one_le_genConstantH K
  have hB0 : 4 ≤ shellArchFactor K := shellArchFactor_ge_four K
  have hM : (1 : ℝ) ≤ (fieldExponent K : ℝ) := Nat.one_le_cast.mpr (fieldExponent_pos K)
  have hNet_pos : 0 < casoratian3CuspNetC K := by
    unfold casoratian3CuspNetC; nlinarith
  have hLF_bounds :
      64 ≤ casoratian3CuspLogFloor K ∧
      Real.log (4 * shellArchFactor K) ≤ casoratian3CuspLogFloor K ∧
      Real.log (1 + genConstantW K) ≤ casoratian3CuspLogFloor K ∧
      Real.log (1 + genConstantH K * (Module.finrank ℚ K : ℝ)) ≤ casoratian3CuspLogFloor K := by
    unfold casoratian3CuspLogFloor
    have h1 : 0 ≤ 2 * casoratian3CuspNetC K / (Module.finrank ℚ K : ℝ) := by positivity
    have h2 : 0 ≤ Real.log (8 * (fieldExponent K : ℝ)) := Real.log_nonneg (by linarith)
    have h3 : 0 ≤ Real.log (4 * shellArchFactor K) := Real.log_nonneg (by linarith)
    have h4 : 0 ≤ Real.log (1 + genConstantW K) := Real.log_nonneg (by linarith)
    have h5 : 0 ≤ Real.log (1 + genConstantH K * (Module.finrank ℚ K : ℝ)) :=
      Real.log_nonneg (by nlinarith)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hW_pos : 0 < W := (Real.exp_pos _).trans_le hW_floor
  have hlogW_ge_LF : casoratian3CuspLogFloor K ≤ Real.log W := by
    have h := Real.log_le_log (Real.exp_pos _) hW_floor
    rwa [Real.log_exp] at h
  have hlogW_ge64 : 64 ≤ Real.log W := hLF_bounds.1.trans hlogW_ge_LF
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith
  have hW_ge16 : 16 ≤ W := by
    have h16 : (16 : ℝ) ≤ casoratian3CuspRadFloor K := by
      unfold casoratian3CuspRadFloor
      calc
        (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2_le_e 4
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (casoratian3CuspLogFloor K) := Real.exp_le_exp.mpr (by linarith [hLF_bounds.1])
    exact h16.trans hW_floor
  have hW1 : 1 ≤ W := by linarith
  have hloglogW_ge1 : 1 ≤ Real.log (Real.log W) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have he1_le4 : Real.exp 1 ≤ 4 := by
      have hsq : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
        rw [← Real.exp_add]; norm_num
      nlinarith [exp_half_le_two, Real.exp_pos (1 / 2 : ℝ)]
    linarith
  have hdiv_le_Ψ : W / Real.log W ≤ Ψ_W := by
    dsimp only [Ψ_W]
    rw [mul_div_right_comm]
    exact le_mul_of_one_le_right (by positivity) hloglogW_ge1
  have hlogSq_le_W : (Real.log W) ^ 2 ≤ W := by
    set u : ℝ := Real.log W / 4
    have hu_ge16 : 16 ≤ u := by dsimp only [u]; linarith
    have hu4_le_W : u ^ 4 ≤ W := by
      calc
        u ^ 4 ≤ (Real.exp u) ^ 4 := pow_le_pow_left₀ (by linarith) (self_le_exp u) 4
        _ = Real.exp (4 * u) := by rw [← Real.exp_nat_mul]; norm_num
        _ = Real.exp (Real.log W) := by congr 1; dsimp only [u]; ring
        _ = W := Real.exp_log hW_pos
    have h16u2 : (Real.log W) ^ 2 = 16 * u ^ 2 := by dsimp only [u]; ring
    rw [h16u2]
    have hu2 : 16 ≤ u ^ 2 := by nlinarith
    have : 16 * u ^ 2 ≤ u ^ 4 := by
      calc
        16 * u ^ 2 ≤ u ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_right hu2 (sq_nonneg u)
        _ = u ^ 4 := by ring
    exact this.trans hu4_le_W
  have hlogW_le_div : Real.log W ≤ W / Real.log W := by
    rw [le_div_iff₀ (by linarith)]
    linarith [sq (Real.log W), hlogSq_le_W]
  have hlogW_le_Ψ : Real.log W ≤ Ψ_W := hlogW_le_div.trans hdiv_le_Ψ
  have hΨ_ge64 : 64 ≤ Ψ_W := hlogW_ge64.trans hlogW_le_Ψ
  have hW_le_expΨ : W ≤ Real.exp Ψ_W := by
    calc
      W = Real.exp (Real.log W) := (Real.exp_log hW_pos).symm
      _ ≤ Real.exp Ψ_W := Real.exp_le_exp.mpr hlogW_le_Ψ
  have h4B0_le : 4 * shellArchFactor K ≤ Real.exp Ψ_W := by
    have hpos : 0 < 4 * shellArchFactor K := by linarith
    calc
      4 * shellArchFactor K = Real.exp (Real.log (4 * shellArchFactor K)) :=
        (Real.exp_log hpos).symm
      _ ≤ Real.exp Ψ_W :=
          Real.exp_le_exp.mpr ((hLF_bounds.2.1.trans hlogW_ge_LF).trans hlogW_le_Ψ)
  have hCW_le : genConstantW K ≤ Real.exp Ψ_W := by
    have hpos : 0 < 1 + genConstantW K := by linarith
    calc
      genConstantW K ≤ 1 + genConstantW K := by linarith
      _ = Real.exp (Real.log (1 + genConstantW K)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp Ψ_W :=
          Real.exp_le_exp.mpr ((hLF_bounds.2.2.1.trans hlogW_ge_LF).trans hlogW_le_Ψ)
  have hCHn_le : genConstantH K * (Module.finrank ℚ K : ℝ) ≤ Real.exp Ψ_W := by
    have hpos : 0 < 1 + genConstantH K * (Module.finrank ℚ K : ℝ) := by nlinarith
    calc
      genConstantH K * (Module.finrank ℚ K : ℝ)
        ≤ 1 + genConstantH K * (Module.finrank ℚ K : ℝ) := by linarith
      _ = Real.exp (Real.log (1 + genConstantH K * (Module.finrank ℚ K : ℝ))) :=
          (Real.exp_log hpos).symm
      _ ≤ Real.exp Ψ_W :=
          Real.exp_le_exp.mpr ((hLF_bounds.2.2.2.trans hlogW_ge_LF).trans hlogW_le_Ψ)
  exact ⟨hW_pos, hW_ge16, hW1, hlogW_ge_LF, hlogW_ge64, hloglogW_ge1, hdiv_le_Ψ,
    hlogW_le_Ψ, hΨ_ge64, hW_le_expΨ, h4B0_le, hCW_le, hCHn_le⟩

/-- Fractional-part-only pigeonhole on an arbitrary nonempty index set `J_in : Finset ℕ`, used
on sub-threshold cusps whose proximity `G_c ≤ G_sub + n_K * log (4 * B_0)` is muted. -/
private lemma exists_fractional_only_pigeonhole
    {r_gen μ : ℕ} (hμ : 1 ≤ μ)
    {J_in : Finset ℕ} (hJ_ne : J_in.Nonempty)
    (p_err : ℕ → Fin r_gen → ℝ)
    (hp_err : ∀ j ∈ J_in, ∀ ℓ : Fin r_gen,
      -1 / 2 < p_err j ℓ ∧ p_err j ℓ ≤ 1 / 2) :
    ∃ J_out : Finset ℕ,
      J_out.Nonempty ∧
      J_out ⊆ J_in ∧
      (J_in.card : ℝ) ≤ (J_out.card : ℝ) * ((μ : ℝ) ^ r_gen) ∧
      (∀ j₁ ∈ J_out, ∀ j₂ ∈ J_out, ∀ ℓ : Fin r_gen,
        |p_err j₁ ℓ - p_err j₂ ℓ| ≤ 1 / (μ : ℝ)) := by
  classical
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hμ)
  let coordBkt : ℝ → Fin μ := fun t =>
    if ht : -1 / 2 < t ∧ t ≤ 1 / 2 then
      ⟨Nat.ceil ((μ : ℝ) * (t + 1 / 2)) - 1, by
        have hpos : 0 < (μ : ℝ) * (t + 1 / 2) := mul_pos hμ_pos (by linarith [ht.1])
        have hle1 : t + 1 / 2 ≤ 1 := by linarith [ht.2]
        have hceil_pos : 1 ≤ Nat.ceil ((μ : ℝ) * (t + 1 / 2)) :=
          Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
        have hceil_le : Nat.ceil ((μ : ℝ) * (t + 1 / 2)) ≤ μ := by
          rw [Nat.ceil_le]
          calc
            (μ : ℝ) * (t + 1 / 2) ≤ (μ : ℝ) * 1 := mul_le_mul_of_nonneg_left hle1 hμ_pos.le
            _ = (μ : ℝ) := mul_one _
        omega⟩
    else ⟨0, zero_lt_one.trans_le hμ⟩
  let bkt : ℕ → (Fin r_gen → Fin μ) := fun j ℓ => coordBkt (p_err j ℓ)
  let Imgs : Finset (Fin r_gen → Fin μ) := J_in.image bkt
  have hImgs_ne : Imgs.Nonempty := hJ_ne.image bkt
  have hImgs_card : Imgs.card ≤ μ ^ r_gen := by
    calc
      Imgs.card ≤ Fintype.card (Fin r_gen → Fin μ) := Finset.card_le_univ _
      _ = μ ^ r_gen := by simp
  have hpart : J_in.card = ∑ b ∈ Imgs, (J_in.filter (fun j => bkt j = b)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext j
      simp only [Imgs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun hj => ⟨bkt j, ⟨j, hj, rfl⟩, hj, rfl⟩, fun ⟨_, _, hj, _⟩ => hj⟩
    · intro b₁ _ b₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact hne ((Finset.mem_filter.mp hj1).2.symm.trans (Finset.mem_filter.mp hj2).2)
  have hexists_b : ∃ b ∈ Imgs, J_in.card ≤ Imgs.card * (J_in.filter (fun j => bkt j = b)).card := by
    by_contra hnot
    push Not at hnot
    have hlt := Finset.sum_lt_sum_of_nonempty hImgs_ne hnot
    have hsum_mul :
        Imgs.card * J_in.card =
          ∑ b ∈ Imgs, Imgs.card * (J_in.filter (fun j => bkt j = b)).card := by
      rw [hpart, Finset.mul_sum]
    rw [← hsum_mul, Finset.sum_const, smul_eq_mul] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨b₀, hb₀_mem, hb₀_card⟩ := hexists_b
  let J_out : Finset ℕ := J_in.filter fun j => bkt j = b₀
  have hJ_out_ne : J_out.Nonempty := by
    rcases Finset.mem_image.mp hb₀_mem with ⟨j₀, hj₀, rfl⟩
    exact ⟨j₀, Finset.mem_filter.mpr ⟨hj₀, rfl⟩⟩
  have hcard_nat : J_in.card ≤ J_out.card * (μ ^ r_gen) := by
    calc
      J_in.card ≤ Imgs.card * J_out.card := hb₀_card
      _ = J_out.card * Imgs.card := mul_comm _ _
      _ ≤ J_out.card * (μ ^ r_gen) := Nat.mul_le_mul_left _ hImgs_card
  refine ⟨J_out, hJ_out_ne, Finset.filter_subset _ _, ?_, ?_⟩
  · exact_mod_cast hcard_nat
  · intro j₁ hj₁ j₂ hj₂ ℓ
    have hj₁_in : j₁ ∈ J_in := (Finset.mem_filter.mp hj₁).1
    have hj₂_in : j₂ ∈ J_in := (Finset.mem_filter.mp hj₂).1
    have hsame : coordBkt (p_err j₁ ℓ) = coordBkt (p_err j₂ ℓ) := by
      have h1 := congr_fun (Finset.mem_filter.mp hj₁).2 ℓ
      have h2 := congr_fun (Finset.mem_filter.mp hj₂).2 ℓ
      exact h1.trans h2.symm
    have ht1 := hp_err j₁ hj₁_in ℓ
    have ht2 := hp_err j₂ hj₂_in ℓ
    dsimp only [coordBkt] at hsame
    rw [dite_eq_left_of_eq_true (eq_true ht1), dite_eq_left_of_eq_true (eq_true ht2)] at hsame
    have hval :
        Nat.ceil ((μ : ℝ) * (p_err j₁ ℓ + 1 / 2)) - 1 =
          Nat.ceil ((μ : ℝ) * (p_err j₂ ℓ + 1 / 2)) - 1 :=
      congr_arg Fin.val hsame
    have hc1_pos : 1 ≤ Nat.ceil ((μ : ℝ) * (p_err j₁ ℓ + 1 / 2)) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hμ_pos (by linarith [ht1.1]))).ne'
    have hc2_pos : 1 ≤ Nat.ceil ((μ : ℝ) * (p_err j₂ ℓ + 1 / 2)) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hμ_pos (by linarith [ht2.1]))).ne'
    have hceil_eq :
        Nat.ceil ((μ : ℝ) * (p_err j₁ ℓ + 1 / 2)) =
          Nat.ceil ((μ : ℝ) * (p_err j₂ ℓ + 1 / 2)) := by omega
    set k : ℕ := Nat.ceil ((μ : ℝ) * (p_err j₁ ℓ + 1 / 2))
    have hk_pos : 1 ≤ k := hc1_pos
    have hu1_hi : (μ : ℝ) * (p_err j₁ ℓ + 1 / 2) ≤ (k : ℝ) := Nat.le_ceil _
    have hu1_lo : ((k - 1 : ℕ) : ℝ) < (μ : ℝ) * (p_err j₁ ℓ + 1 / 2) :=
      Nat.lt_ceil.mp (Nat.sub_lt hk_pos Nat.one_pos)
    have hu2_hi : (μ : ℝ) * (p_err j₂ ℓ + 1 / 2) ≤ (k : ℝ) := by
      rw [hceil_eq]; exact Nat.le_ceil _
    have hu2_lo : ((k - 1 : ℕ) : ℝ) < (μ : ℝ) * (p_err j₂ ℓ + 1 / 2) := by
      rw [hceil_eq]; exact Nat.lt_ceil.mp (Nat.sub_lt hc2_pos Nat.one_pos)
    have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk_pos, Nat.cast_one]
    rw [hk_sub] at hu1_lo hu2_lo
    have hmul_abs : |(μ : ℝ) * (p_err j₁ ℓ - p_err j₂ ℓ)| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos hμ_pos] at hmul_abs
    rwa [le_div_iff₀' hμ_pos]

/-- Single re-indexed cusp pigeonhole step: given any nonempty index subset `J_in ⊆ [1, J]` and a
cusp's generator/proximity data, either runs `exists_shell_pigeonhole` (when `G_c` exceeds the
active threshold `G_sub + n_K * log (4 * B_0)`) or runs `exists_fractional_only_pigeonhole` and
mutes `(T_c, g_arch_c)` (when `G_c ≤ G_sub + n_K * log (4 * B_0)`), returning a nonempty subset
`J_out ⊆ J_in` with uniform denominator bound and net proximity lower bound. -/
private lemma chain_cusp_pigeonhole_step {K : Type*} [Field K] [NumberField K]
    {r_gen μ : ℕ} (hμ : 1 ≤ μ)
    (g : Fin r_gen → 𝓞 K) (hg_ne : ∀ ℓ : Fin r_gen, g ℓ ≠ 0)
    (f : ℕ → Fin r_gen → ℤ) (p_err : ℕ → Fin r_gen → ℝ)
    {J_in : Finset ℕ} (hJ_ne : J_in.Nonempty)
    (hp_err : ∀ j ∈ J_in, ∀ ℓ : Fin r_gen, -1 / 2 < p_err j ℓ ∧ p_err j ℓ ≤ 1 / 2)
    (T_c : Finset (NumberField.FinitePlace K)) (e_fin : NumberField.FinitePlace K → ℕ)
    (hg_unit : ∀ v ∈ T_c, ∀ ℓ : Fin r_gen, v ((g ℓ : 𝓞 K) : K) = 1)
    (g_arch_c : NumberField.InfinitePlace K → ℝ) (hg_nn : ∀ w, 0 ≤ g_arch_c w)
    {L_bound : ℝ} (hL_one : 1 ≤ L_bound)
    (hL_log : ∀ j ∈ J_in, ∀ w : NumberField.InfinitePlace K,
      0 < g_arch_c w →
        |Real.log (w (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f j ℓ)))| ≤ L_bound)
    {G_sub : ℝ} (hG_sub_gt : (Module.finrank ℚ K : ℝ) * Real.log 2 < G_sub) :
    let n : ℕ := Module.finrank ℚ K
    let n_K : ℝ := (n : ℝ)
    let B_0 : ℝ := shellArchFactor K
    let δ_fin : NumberField.FinitePlace K → ℝ :=
      fun v => (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (e_fin v))⁻¹
    let G_c : ℝ :=
      (∑ v ∈ T_c, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
        ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch_c w
    ∃ (J_out : Finset ℕ)
      (T_out : Finset (NumberField.FinitePlace K))
      (g_arch_out : NumberField.InfinitePlace K → ℝ)
      (ρ_map : ℕ → 𝓞 K)
      (B_c : ℝ),
      let G_out : ℝ :=
        (∑ v ∈ T_out, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
          ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch_out w
      J_out.Nonempty ∧
      J_out ⊆ J_in ∧
      T_out ⊆ T_c ∧
      (∀ w, 0 ≤ g_arch_out w ∧ (0 < g_arch_out w → g_arch_out w = g_arch_c w ∧ 0 < g_arch_c w)) ∧
      1 ≤ B_c ∧
      0 ≤ G_out - n_K * Real.log B_c ∧
      n_K * Real.log B_c ≤ G_c ∧
      (G_sub + n_K * Real.log (4 * B_0) < G_c → G_sub ≤ G_out - n_K * Real.log B_c) ∧
      (J_in.card : ℝ) ≤
        (J_out.card : ℝ) *
          ((2 * B_0) ^ n * (μ : ℝ) ^ r_gen * ((544 * (L_bound + 2)) ^ n) * Real.exp G_sub) ∧
      (∀ j ∈ J_out, ρ_map j ≠ 0) ∧
      (∀ j ∈ J_out, ∀ w : NumberField.InfinitePlace K, w ((ρ_map j : 𝓞 K) : K) ≤ B_c) ∧
      (∀ j₁ ∈ J_out, ∀ j₂ ∈ J_out, ∀ ℓ : Fin r_gen,
        |p_err j₁ ℓ - p_err j₂ ℓ| ≤ 1 / (μ : ℝ)) ∧
      (∀ j₁ ∈ J_out, ∀ j₂ ∈ J_out, ∀ v ∈ T_out,
        v (((ρ_map j₁ : 𝓞 K) : K) *
            (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f j₁ ℓ - f j₂ ℓ)) -
          ((ρ_map j₂ : 𝓞 K) : K)) ≤ δ_fin v) ∧
      (∀ j₁ ∈ J_out, ∀ j₂ ∈ J_out, ∀ w : NumberField.InfinitePlace K,
        0 < g_arch_out w →
          w ((((ρ_map j₁ : 𝓞 K) : K) *
              (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f j₁ ℓ - f j₂ ℓ))) /
            ((ρ_map j₂ : 𝓞 K) : K) - 1) ≤ Real.exp (-g_arch_out w)) := by
  classical
  intro n n_K B_0 δ_fin G_c
  have hn_ge1 : (1 : ℝ) ≤ n_K := Nat.one_le_cast.mpr (finrank_rat_pos K)
  have hn_pos : 0 < n_K := zero_lt_one.trans_le hn_ge1
  have hB0_ge4 : 4 ≤ B_0 := shellArchFactor_ge_four K
  have hB0_pos : 0 < B_0 := by linarith
  have hGc_nn : 0 ≤ G_c := by
    dsimp only [G_c]
    refine add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) ?_)
      (Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (hg_nn w))
    exact Real.log_nonneg (by
      exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
  by_cases hact : G_sub + n_K * Real.log (4 * B_0) < G_c
  · -- Active cusp: run re-indexed exists_shell_pigeonhole on Finset.Icc 1 J_in.card
    let R_real : ℝ := Real.exp ((G_c - G_sub) / n_K) / B_0
    have hR_real_gt4 : 4 < R_real := by
      dsimp only [R_real]
      rw [lt_div_iff₀ hB0_pos]
      have hlog : Real.log (4 * B_0) < (G_c - G_sub) / n_K := by
        rw [lt_div_iff₀ hn_pos]; linarith
      have hexp := Real.exp_lt_exp.mpr hlog
      rwa [Real.exp_log (by linarith)] at hexp
    let R_box : ℕ := Nat.floor R_real
    have hR_ge4 : 4 ≤ R_box := Nat.le_floor hR_real_gt4.le
    have hR_ge1 : 1 ≤ R_box := by omega
    have hR_le : (R_box : ℝ) ≤ R_real := Nat.floor_le (by positivity)
    have hR_lt_real : (R_box : ℝ) ≤ R_real := hR_le
    have hR_ge_half : R_real / 2 ≤ (R_box : ℝ) := by
      have hlt : R_real < (R_box : ℝ) + 1 := Nat.lt_floor_add_one R_real
      linarith
    let B_c : ℝ := B_0 * (R_box : ℝ)
    have hBc_ge1 : 1 ≤ B_c := by
      dsimp only [B_c]
      have : (1 : ℝ) ≤ (R_box : ℝ) := Nat.one_le_cast.mpr hR_ge1
      nlinarith
    have hBc_le_exp : B_c ≤ Real.exp ((G_c - G_sub) / n_K) := by
      dsimp only [B_c]
      have hm := mul_le_mul_of_nonneg_left hR_le hB0_pos.le
      have hrw : B_0 * R_real = Real.exp ((G_c - G_sub) / n_K) := by
        dsimp only [R_real]; exact mul_div_cancel₀ _ hB0_pos.ne'
      rwa [hrw] at hm
    have hGsub_le_diff : G_sub ≤ G_c - n_K * Real.log B_c := by
      have hlog := Real.log_le_log (by linarith) hBc_le_exp
      rw [Real.log_exp] at hlog
      have hm := (le_div_iff₀ hn_pos).mp hlog
      linarith
    have hG_sub_nn : 0 ≤ G_sub := by
      have : 0 ≤ n_K * Real.log 2 := mul_nonneg hn_pos.le (Real.log_nonneg (by norm_num))
      linarith
    have hG_gt_shell : n_K * Real.log (2 * B_c) < G_c := by
      rw [Real.log_mul (by norm_num) (by linarith), mul_add]
      linarith
    have hR_pow : Real.exp (G_c - G_sub) ≤ (2 * B_0) ^ n * (R_box : ℝ) ^ n := by
      have h1 : Real.exp ((G_c - G_sub) / n_K) ≤ (2 * B_0) * (R_box : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hR_ge_half (by linarith : 0 ≤ 2 * B_0)
        have hrw : (2 * B_0) * (R_real / 2) = Real.exp ((G_c - G_sub) / n_K) := by
          dsimp only [R_real]; field_simp [hB0_pos.ne']
        rwa [hrw] at hm
      have hpow := pow_le_pow_left₀ (Real.exp_pos _).le h1 n
      rw [← Real.exp_nat_mul, mul_pow] at hpow
      have hmul_n : (n : ℝ) * ((G_c - G_sub) / n_K) = G_c - G_sub :=
        mul_div_cancel₀ _ hn_pos.ne'
      rwa [hmul_n] at hpow
    -- Re-index J_in via Fintype.equivFin J_in onto Finset.Icc 1 J_in.card
    let N_in : ℕ := J_in.card
    have hN_in_pos : 1 ≤ N_in := Finset.card_pos.mpr hJ_ne
    let eqv : {x // x ∈ J_in} ≃ Fin N_in :=
      (Fintype.equivFin {x // x ∈ J_in}).trans (Equiv.cast (by rw [Fintype.card_coe]))
    let idx : ℕ → ℕ := fun k =>
      if hk : 1 ≤ k ∧ k ≤ N_in then (eqv.symm ⟨k - 1, by omega⟩).1 else 0
    have hidx_mem : ∀ k ∈ Finset.Icc 1 N_in, idx k ∈ J_in := by
      intro k hk
      have hbounds := Finset.mem_Icc.mp hk
      dsimp only [idx]
      rw [dite_eq_left_of_eq_true (eq_true hbounds)]
      exact (eqv.symm ⟨k - 1, by omega⟩).2
    have hidx_inj : Set.InjOn idx ↑(Finset.Icc 1 N_in) := by
      intro k₁ hk₁ k₂ hk₂ hEq
      have hb₁ := Finset.mem_Icc.mp hk₁
      have hb₂ := Finset.mem_Icc.mp hk₂
      dsimp only [idx] at hEq
      rw [dite_eq_left_of_eq_true (eq_true hb₁), dite_eq_left_of_eq_true (eq_true hb₂)] at hEq
      have hsub_eq : eqv.symm ⟨k₁ - 1, by omega⟩ = eqv.symm ⟨k₂ - 1, by omega⟩ :=
        Subtype.ext hEq
      have hfin_eq := congr_arg Fin.val (eqv.symm.injective hsub_eq)
      dsimp only at hfin_eq
      omega
    let f' : ℕ → Fin r_gen → ℤ := fun k ℓ => f (idx k) ℓ
    let p_err' : ℕ → Fin r_gen → ℝ := fun k ℓ => p_err (idx k) ℓ
    have hp_err' : ∀ k ∈ Finset.Icc 1 N_in, ∀ ℓ : Fin r_gen,
        -1 / 2 < p_err' k ℓ ∧ p_err' k ℓ ≤ 1 / 2 :=
      fun k hk ℓ => hp_err (idx k) (hidx_mem k hk) ℓ
    have hL_log' : ∀ k ∈ Finset.Icc 1 N_in, ∀ w : NumberField.InfinitePlace K,
        0 < g_arch_c w →
          |Real.log (w (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f' k ℓ)))| ≤ L_bound :=
      fun k hk w hgw => hL_log (idx k) (hidx_mem k hk) w hgw
    obtain ⟨Kset, ρ_k, hKset_ne, hKset_sub, hKset_card_raw,
        hρ_ne, hw_ρ_le, hp_diff_k, hv_res_k, hw_arch_k⟩ :=
      exists_shell_pigeonhole g hg_ne hN_in_pos hμ f' p_err' hp_err'
        T_c e_fin hg_unit g_arch_c hg_nn hL_one hL_log' hR_ge1 hG_gt_shell
    let J_out : Finset ℕ := Kset.image idx
    have hJ_out_ne : J_out.Nonempty := hKset_ne.image idx
    have hJ_out_sub : J_out ⊆ J_in := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
      exact hidx_mem k (hKset_sub hk)
    have hJ_out_card : J_out.card = Kset.card :=
      Finset.card_image_of_injOn (hidx_inj.mono (Finset.coe_subset.mpr hKset_sub))
    -- Inverse index invIdx : ℕ → ℕ sending idx k (for k ∈ Kset) back to k
    let invIdx : ℕ → ℕ := fun j =>
      if hj : j ∈ J_in then (eqv ⟨j, hj⟩).1 + 1 else 0
    have hinv_idx : ∀ k ∈ Kset, invIdx (idx k) = k := by
      intro k hk
      have hb := Finset.mem_Icc.mp (hKset_sub hk)
      have hmem : idx k ∈ J_in := hidx_mem k (hKset_sub hk)
      dsimp only [invIdx]
      rw [dite_eq_left_of_eq_true (eq_true hmem)]
      have hsub : (⟨idx k, hmem⟩ : {x // x ∈ J_in}) = eqv.symm ⟨k - 1, by omega⟩ := by
        apply Subtype.ext
        dsimp only [idx]
        rw [dite_eq_left_of_eq_true (eq_true hb)]
      rw [hsub, Equiv.apply_symm_apply]
      dsimp only
      omega
    have hidx_inv_mem : ∀ j ∈ J_out, invIdx j ∈ Kset ∧ idx (invIdx j) = j := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
      rw [hinv_idx k hk]
      exact ⟨hk, rfl⟩
    let ρ_map : ℕ → 𝓞 K := fun j => ρ_k (invIdx j)
    -- Cancel R_box ^ n against exp (G_c - G_sub)
    have hcard_cancel :
        (J_in.card : ℝ) ≤
          (J_out.card : ℝ) *
            ((2 * B_0) ^ n * (μ : ℝ) ^ r_gen * ((544 * (L_bound + 2)) ^ n) * Real.exp G_sub) := by
      rw [hJ_out_card]
      have hm1 := mul_le_mul_of_nonneg_left hR_pow (Nat.cast_nonneg N_in)
      have hm3 := mul_le_mul_of_nonneg_left hKset_card_raw
        (pow_nonneg (by linarith : 0 ≤ 2 * B_0) n)
      have hexp_split : Real.exp G_c = Real.exp G_sub * Real.exp (G_c - G_sub) := by
        rw [← Real.exp_add]; congr 1; ring
      have hcomb :
          (N_in : ℝ) * Real.exp (G_c - G_sub) ≤
            ((Kset.card : ℝ) *
              ((2 * B_0) ^ n * (μ : ℝ) ^ r_gen * ((544 * (L_bound + 2)) ^ n) * Real.exp G_sub)) *
              Real.exp (G_c - G_sub) := by
        calc
          (N_in : ℝ) * Real.exp (G_c - G_sub)
            ≤ (N_in : ℝ) * ((2 * B_0) ^ n * (R_box : ℝ) ^ n) := hm1
          _ = (2 * B_0) ^ n * ((N_in : ℝ) * (R_box : ℝ) ^ n) := by ring
          _ ≤ (2 * B_0) ^ n *
                ((Kset.card : ℝ) *
                  ((μ : ℝ) ^ r_gen * ((544 * (L_bound + 2)) ^ n) * Real.exp G_c)) := hm3
          _ = ((Kset.card : ℝ) *
                ((2 * B_0) ^ n * (μ : ℝ) ^ r_gen * ((544 * (L_bound + 2)) ^ n) * Real.exp G_sub)) *
                Real.exp (G_c - G_sub) := by
              rw [hexp_split]; ring
      exact le_of_mul_le_mul_right hcomb (Real.exp_pos _)
    refine ⟨J_out, T_c, g_arch_c, ρ_map, B_c,
      hJ_out_ne, hJ_out_sub, Finset.Subset.refl _,
      (fun w => ⟨hg_nn w, fun h => ⟨rfl, h⟩⟩),
      hBc_ge1, by linarith, by linarith, (fun _ => hGsub_le_diff), hcard_cancel,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj; exact hρ_ne (invIdx j) (hidx_inv_mem j hj).1
    · intro j hj w; exact hw_ρ_le (invIdx j) (hidx_inv_mem j hj).1 w
    · intro j₁ hj₁ j₂ hj₂ ℓ
      obtain ⟨hk₁, heq₁⟩ := hidx_inv_mem j₁ hj₁
      obtain ⟨hk₂, heq₂⟩ := hidx_inv_mem j₂ hj₂
      have h := hp_diff_k (invIdx j₁) hk₁ (invIdx j₂) hk₂ ℓ
      dsimp only [p_err'] at h
      rwa [heq₁, heq₂] at h
    · intro j₁ hj₁ j₂ hj₂ v hv
      obtain ⟨hk₁, heq₁⟩ := hidx_inv_mem j₁ hj₁
      obtain ⟨hk₂, heq₂⟩ := hidx_inv_mem j₂ hj₂
      have h := hv_res_k (invIdx j₁) hk₁ (invIdx j₂) hk₂ v hv
      dsimp only [f', ρ_map] at h ⊢
      rwa [heq₁, heq₂] at h
    · intro j₁ hj₁ j₂ hj₂ w hgw
      obtain ⟨hk₁, heq₁⟩ := hidx_inv_mem j₁ hj₁
      obtain ⟨hk₂, heq₂⟩ := hidx_inv_mem j₂ hj₂
      have h := hw_arch_k (invIdx j₁) hk₁ (invIdx j₂) hk₂ w hgw
      dsimp only [f', ρ_map] at h ⊢
      rwa [heq₁, heq₂] at h
  · -- Sub-threshold cusp: mute T_out = ∅ and g_arch_out = 0, run fractional-part pigeonhole
    have hG_sub_nn : 0 ≤ G_sub := by
      have : 0 ≤ n_K * Real.log 2 := mul_nonneg hn_pos.le (Real.log_nonneg (by norm_num))
      linarith
    obtain ⟨J_out, hJ_out_ne, hJ_sub, hcard_frac, hp_pair⟩ :=
      exists_fractional_only_pigeonhole hμ hJ_ne p_err hp_err
    refine ⟨J_out, ∅, (fun _ => 0), (fun _ => 1), 1,
      hJ_out_ne, hJ_sub, Finset.empty_subset _, ?_, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w; exact ⟨le_rfl, fun h => absurd h (lt_irrefl 0)⟩
    · simp
    · simpa using hGc_nn
    · intro hgt; exact absurd hgt hact
    · have hfac_ge1 :
          1 ≤ (2 * B_0) ^ n * ((544 * (L_bound + 2)) ^ n) * Real.exp G_sub := by
        have h1 : 1 ≤ (2 * B_0) ^ n := one_le_pow₀ (by linarith)
        have h2 : 1 ≤ (544 * (L_bound + 2)) ^ n := one_le_pow₀ (by linarith)
        have h3 : 1 ≤ Real.exp G_sub := Real.one_le_exp hG_sub_nn
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
      calc
        (J_in.card : ℝ) ≤ (J_out.card : ℝ) * ((μ : ℝ) ^ r_gen) := hcard_frac
        _ = ((J_out.card : ℝ) * ((μ : ℝ) ^ r_gen)) * 1 := (mul_one _).symm
        _ ≤ ((J_out.card : ℝ) * ((μ : ℝ) ^ r_gen)) *
              ((2 * B_0) ^ n * ((544 * (L_bound + 2)) ^ n) * Real.exp G_sub) :=
            mul_le_mul_of_nonneg_left hfac_ge1 (by positivity)
        _ = (J_out.card : ℝ) *
              ((2 * B_0) ^ n * (μ : ℝ) ^ r_gen * ((544 * (L_bound + 2)) ^ n) * Real.exp G_sub) := by
            ring
    · intro _ _; exact one_ne_zero
    · intro _ _ w; simp
    · exact hp_pair
    · intro _ _ _ _ v hv; exact absurd hv (Finset.notMem_empty v)
    · intro _ _ _ _ w hw; exact absurd hw (lt_irrefl 0)

set_option maxHeartbeats 800000 in
/-- **End-to-End 3-Cusp Shifted Casoratian Height Bound at Sub-Threshold Prime Scale**:
Proves `Height.logHeight₁ x ≤ Real.exp (casoratian3CuspMainExpC K * (W * log (log W) / log W))`
for every `x ∈ K \ {0, 1}` with `W = max (logarithmicRadical x) (casoratian3CuspRadFloor K)`,
executing the 3-cusp `S₃`-orbit shifted Casoratian matrix (`k = 3`) at the sub-threshold dyadic
prime scale `d = ⌊Height.logHeight₁ x / ((3 / 4) * [K : ℚ] * W)⌋` with all auxiliary
`casoratianPsi`, `ϖ`, `ρ_star`, and `ρ` variables eliminated. -/
theorem casoratian3Cusp_logHeight₁_le_exp {K : Type*} [Field K] [NumberField K]
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    let W : ℝ := max (logarithmicRadical x) (casoratian3CuspRadFloor K)
    Height.logHeight₁ x ≤
      Real.exp (casoratian3CuspMainExpC K * (W * Real.log (Real.log W) / Real.log W)) := by
  classical
  intro W
  by_contra h_gt
  push Not at h_gt
  have hW_rad : logarithmicRadical x ≤ W := le_max_left _ _
  have hW_floor : casoratian3CuspRadFloor K ≤ W := le_max_right _ _
  obtain ⟨hW_pos, hW_ge16, hW1, hlogW_ge_LF, hlogW_ge64, hloglogW_ge1, hdiv_le_Ψ,
      hlogW_le_Ψ, hΨ_ge64, hW_le_expΨ, h4B0_le_expΨ, hCW_le_expΨ, hCHn_le_expΨ⟩ :=
    casoratian3Cusp_large_W_bounds hW_floor
  let n : ℕ := Module.finrank ℚ K
  let n_K : ℝ := (n : ℝ)
  let M_K : ℕ := fieldExponent K
  let C_W : ℝ := genConstantW K
  let C_H : ℝ := genConstantH K
  let B_0 : ℝ := shellArchFactor K
  let C_1 : ℝ := casoratian3CuspScaleC1 K
  let C_net : ℝ := casoratian3CuspNetC K
  let C_star : ℝ := casoratian3CuspStarC K
  let Ψ_W : ℝ := W * Real.log (Real.log W) / Real.log W
  let H_x : ℝ := Height.logHeight₁ x
  let X_0 : ℝ := C_1 * W
  have hn_ge1 : (1 : ℝ) ≤ n_K := Nat.one_le_cast.mpr (finrank_rat_pos K)
  have hn_pos : 0 < n_K := zero_lt_one.trans_le hn_ge1
  have hM_pos : 1 ≤ M_K := fieldExponent_pos K
  have hM_ge1 : (1 : ℝ) ≤ (M_K : ℝ) := Nat.one_le_cast.mpr hM_pos
  have hCW_ge1 : 1 ≤ C_W := one_le_genConstantW K
  have hCW_pos : 0 < C_W := zero_lt_one.trans_le hCW_ge1
  have hCH_ge1 : 1 ≤ C_H := one_le_genConstantH K
  have hCH_pos : 0 < C_H := zero_lt_one.trans_le hCH_ge1
  have hB0_ge4 : 4 ≤ B_0 := shellArchFactor_ge_four K
  have hB0_pos : 0 < B_0 := by linarith
  have hX0_eq : X_0 = (3 / 4) * n_K * W := rfl
  have hX0_pos : 0 < X_0 := by rw [hX0_eq]; positivity
  have hCnet_pos : 0 < C_net := by dsimp only [C_net, casoratian3CuspNetC]; nlinarith
  have hCstar_pos : 0 < C_star := by dsimp only [C_star, casoratian3CuspStarC]; nlinarith
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; linarith
  -- Split H_x > exp(2 * C_star * Ψ_W) * exp(15000 * n_K * Ψ_W) * exp(20 * C_W * Ψ_W)
  have hHx_split :
      Real.exp (2 * C_star * Ψ_W) *
        Real.exp (15000 * n_K * Ψ_W) *
        Real.exp (20 * C_W * Ψ_W) < H_x := by
    rw [← Real.exp_add, ← Real.exp_add]
    have heq : 2 * C_star * Ψ_W + 15000 * n_K * Ψ_W + 20 * C_W * Ψ_W =
        casoratian3CuspMainExpC K * Ψ_W := by
      dsimp only [casoratian3CuspMainExpC, C_star, n_K, n, C_W]; ring
    rwa [heq]
  have hexp_15000 : 15000 * n_K * W ≤ Real.exp (15000 * n_K * Ψ_W) := by
    have h1 : 15000 * n_K + Real.log W ≤ 15000 * n_K * Ψ_W := by
      nlinarith [hΨ_ge64, hlogW_le_Ψ, hn_ge1]
    calc
      15000 * n_K * W = (15000 * n_K) * Real.exp (Real.log W) := by rw [Real.exp_log hW_pos]
      _ ≤ Real.exp (15000 * n_K) * Real.exp (Real.log W) :=
          mul_le_mul_of_nonneg_right (self_le_exp _) (Real.exp_pos _).le
      _ = Real.exp (15000 * n_K + Real.log W) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (15000 * n_K * Ψ_W) := Real.exp_le_exp.mpr h1
  have hexp_20CW : 20 * C_W * W ≤ Real.exp (20 * C_W * Ψ_W) := by
    have h1 : 20 * C_W + Real.log W ≤ 20 * C_W * Ψ_W := by
      nlinarith [hΨ_ge64, hlogW_le_Ψ, hCW_ge1]
    calc
      20 * C_W * W = (20 * C_W) * Real.exp (Real.log W) := by rw [Real.exp_log hW_pos]
      _ ≤ Real.exp (20 * C_W) * Real.exp (Real.log W) :=
          mul_le_mul_of_nonneg_right (self_le_exp _) (Real.exp_pos _).le
      _ = Real.exp (20 * C_W + Real.log W) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (20 * C_W * Ψ_W) := Real.exp_le_exp.mpr h1
  have hHx_ge_15000 : 15000 * n_K * W ≤ H_x := by
    have h1 : (1 : ℝ) ≤ Real.exp (2 * C_star * Ψ_W) := Real.one_le_exp (by positivity)
    have h2 : (1 : ℝ) ≤ Real.exp (20 * C_W * Ψ_W) := Real.one_le_exp (by positivity)
    calc
      15000 * n_K * W = 1 * (15000 * n_K * W) * 1 := by ring
      _ ≤ Real.exp (2 * C_star * Ψ_W) * Real.exp (15000 * n_K * Ψ_W) *
            Real.exp (20 * C_W * Ψ_W) :=
          mul_le_mul (mul_le_mul h1 hexp_15000 (by positivity) (Real.exp_pos _).le)
            h2 zero_le_one (by positivity)
      _ ≤ H_x := hHx_split.le
  have hHx_ge_20CW : 20 * C_W * W ≤ H_x := by
    have h1 : (1 : ℝ) ≤ Real.exp (2 * C_star * Ψ_W) := Real.one_le_exp (by positivity)
    have h2 : (1 : ℝ) ≤ Real.exp (15000 * n_K * Ψ_W) := Real.one_le_exp (by positivity)
    calc
      20 * C_W * W = 1 * 1 * (20 * C_W * W) := by ring
      _ ≤ Real.exp (2 * C_star * Ψ_W) * Real.exp (15000 * n_K * Ψ_W) *
            Real.exp (20 * C_W * Ψ_W) :=
          mul_le_mul (mul_le_mul h1 h2 zero_le_one (Real.exp_pos _).le)
            hexp_20CW (by positivity) (by positivity)
      _ ≤ H_x := hHx_split.le
  have hHx_gt_2nlog2 : 2 * (n_K * Real.log 2) < H_x := by
    nlinarith [hHx_ge_15000, hW_ge16, hn_ge1, hlog2_le1]
  -- Powered S₃ centers z = sThreePowerCenters x M_K are automatically valid and injective!
  let z : Fin 3 → K := sThreePowerCenters x M_K
  obtain ⟨hz_zero, hcoll⟩ := sThreePowerCenters_collision_logHeight₁_le hx0 hx1 hM_pos
  have hz_one : ∀ c : Fin 3, z c ≠ 1 := by
    intro c hc1
    have := hcoll (Or.inl ⟨c, hc1⟩)
    have hnl_nn : 0 ≤ n_K * Real.log 2 := mul_nonneg hn_pos.le (Real.log_nonneg (by norm_num))
    linarith
  have hz_inj : Function.Injective z := by
    by_contra hnot_inj
    have := hcoll (Or.inr hnot_inj)
    have hnl_nn : 0 ≤ n_K * Real.log 2 := mul_nonneg hn_pos.le (Real.log_nonneg (by norm_num))
    linarith
  -- Sub-threshold dyadic prime scale d = ⌊H_x / X_0⌋ ≥ 20000
  let d : ℕ := Nat.floor (H_x / X_0)
  have hratio_ge20000 : (20000 : ℝ) ≤ H_x / X_0 := by
    rw [le_div_iff₀ hX0_pos, hX0_eq]; linarith
  have hd_ge20000 : 20000 ≤ d := Nat.le_floor hratio_ge20000
  have hd_ge16384 : 16384 ≤ d := by omega
  have hd_ge1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hd_ge1)
  have hd_le_ratio : (d : ℝ) ≤ H_x / X_0 := Nat.floor_le (by positivity)
  have hratio_le_2d : (H_x / X_0) / 2 ≤ (d : ℝ) := by
    have hlt : H_x / X_0 < (d : ℝ) + 1 := Nat.lt_floor_add_one (H_x / X_0)
    linarith
  have hHxd_lo : X_0 ≤ H_x / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos, mul_comm]; exact (le_div_iff₀ hX0_pos).mp hd_le_ratio
  have hHxd_hi : H_x / (d : ℝ) ≤ 2 * X_0 := by
    rw [div_le_iff₀ hd_pos]
    have h1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hratio_le_2d
    have h2 := (div_le_iff₀ hX0_pos).mp h1
    linarith
  have hsqrt_d_ge : Real.exp (C_star * Ψ_W) ≤ Real.sqrt (d : ℝ) := by
    have hd_ge_exp2 : Real.exp (2 * C_star * Ψ_W) ≤ (d : ℝ) := by
      have h2X0 : 2 * X_0 ≤ Real.exp (15000 * n_K * Ψ_W) := by
        have : 2 * X_0 ≤ 15000 * n_K * W := by rw [hX0_eq]; nlinarith
        exact this.trans hexp_15000
      have h1 : (1 : ℝ) ≤ Real.exp (20 * C_W * Ψ_W) := Real.one_le_exp (by positivity)
      have hprod : Real.exp (2 * C_star * Ψ_W) * (2 * X_0) ≤ H_x := by
        have hm1 := mul_le_mul_of_nonneg_left h2X0 (Real.exp_pos (2 * C_star * Ψ_W)).le
        have hm2 : Real.exp (2 * C_star * Ψ_W) * Real.exp (15000 * n_K * Ψ_W) ≤
            Real.exp (2 * C_star * Ψ_W) * Real.exp (15000 * n_K * Ψ_W) *
              Real.exp (20 * C_W * Ψ_W) := le_mul_of_one_le_right (by positivity) h1
        exact (hm1.trans hm2).trans hHx_split.le
      have hdiv : Real.exp (2 * C_star * Ψ_W) ≤ (H_x / X_0) / 2 := by
        rw [div_div, le_div_iff₀ (by positivity)]
        rwa [mul_comm X_0 2]
      exact hdiv.trans hratio_le_2d
    have hsq : Real.exp (2 * C_star * Ψ_W) =
        Real.exp (C_star * Ψ_W) * Real.exp (C_star * Ψ_W) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← Real.sqrt_mul_self (Real.exp_pos (C_star * Ψ_W)).le, ← hsq]
    exact Real.sqrt_le_sqrt hd_ge_exp2
  -- Generator decompositions across all 3 cusps u c = sThreeSourceOrbit x c
  let u : Fin 3 → K := sThreeSourceOrbit x
  have hgen_all : ∀ c : Fin 3,
      ∃ (r_gen : ℕ) (g : Fin r_gen → 𝓞 K) (e : Fin r_gen → ℤ) (A : ℕ),
        0 < A ∧
        (∀ ℓ : Fin r_gen, g ℓ ≠ 0) ∧
        z c = (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (e ℓ)) ∧
        (∀ v : NumberField.FinitePlace K, (1 : ℝ) < v (u c) →
          ∀ ℓ : Fin r_gen, v ((g ℓ : 𝓞 K) : K) = 1) ∧
        (r_gen : ℝ) ≤ C_W * W / Real.log W ∧
        (∑ ℓ : Fin r_gen, Height.logHeight₁ ((g ℓ : 𝓞 K) : K)) ≤ C_W * W ∧
        (∑ ℓ : Fin r_gen, ((e ℓ).natAbs : ℝ) * Height.logHeight₁ ((g ℓ : 𝓞 K) : K)) ≤
          C_H * (2 * H_x) ∧
        (M_K : ℝ) * (H_x / 2) ≤ (A : ℝ) * (C_W * W) ∧
        (A : ℝ) ≤ C_H * (2 * H_x) := by
    intro c
    have hu0 := (sThreeSourceOrbit_ne_zero_and_ne_one hx0 hx1 c).1
    have hu1 := (sThreeSourceOrbit_ne_zero_and_ne_one hx0 hx1 c).2
    have hinv_eq : abcInvolution (u c) = sThreeOrbitCenters x c :=
      abcInvolution_sThreeSourceOrbit_eq hx0 hx1 c
    have hzc_ne1 : (abcInvolution (u c)) ^ M_K ≠ 1 := by
      rw [hinv_eq]; exact hz_one c
    have hrad_c : logarithmicRadical (u c) ≤ W := by
      rw [logarithmicRadical_sThreeSourceOrbit_eq hx0 hx1 c]; exact hW_rad
    obtain ⟨r_gen, g, e, A, _, hA_pos, hg_ne, hz_prod, hg_vu,
        hr_bound, hsum_g, hsum_eg, _, hA_lo, hA_hi⟩ :=
      exists_generator_decomposition hu0 hu1 hzc_ne1 hW_ge16 hrad_c
    have hHy_hi : Height.logHeight₁ (abcInvolution (u c)) ≤ 2 * H_x := by
      rw [hinv_eq]
      have h := logHeight₁_sThreeOrbitCenters_le hx0 c
      have hnl_nn : 0 ≤ n_K * Real.log 2 := mul_nonneg hn_pos.le (Real.log_nonneg (by norm_num))
      linarith
    have hHy_lo : H_x / 2 ≤ Height.logHeight₁ (abcInvolution (u c)) := by
      rw [hinv_eq]
      have h := logHeight₁_le_sThreeOrbitCenters_add hx0 hx1 c
      linarith
    refine ⟨r_gen, g, e, A, hA_pos, hg_ne, ?_, hg_vu, hr_bound, hsum_g,
      hsum_eg.trans (mul_le_mul_of_nonneg_left hHy_hi hCH_pos.le),
      (mul_le_mul_of_nonneg_left hHy_lo (Nat.cast_nonneg M_K)).trans hA_lo,
      hA_hi.trans (mul_le_mul_of_nonneg_left hHy_hi hCH_pos.le)⟩
    dsimp only [z, sThreePowerCenters]; rw [← hinv_eq]; exact hz_prod
  choose r_c g_c e_c A_c hAc_pos hgc_ne hzc_prod hgc_vu hrc_bound hsum_gc hsum_egc
    hAc_lo hAc_hi using hgen_all
  let A_max : ℕ := max (A_c 0) (max (A_c 1) (A_c 2))
  have hA0_le : A_c 0 ≤ A_max := le_max_left _ _
  have hA_pos : 0 < A_max := (hAc_pos 0).trans_le hA0_le
  have hA_ge1 : 1 ≤ A_max := hA_pos
  have hA_lo : (M_K : ℝ) * (H_x / 2) ≤ (A_max : ℝ) * (C_W * W) :=
    (hAc_lo 0).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hA0_le) (by positivity))
  have hA_hi : (A_max : ℝ) ≤ 2 * C_H * H_x := by
    have h0 : (A_c 0 : ℝ) ≤ 2 * C_H * H_x := by linarith [hAc_hi 0]
    have h1 : (A_c 1 : ℝ) ≤ 2 * C_H * H_x := by linarith [hAc_hi 1]
    have h2 : (A_c 2 : ℝ) ≤ 2 * C_H * H_x := by linarith [hAc_hi 2]
    have hm : (A_max : ℝ) = max (A_c 0 : ℝ) (max (A_c 1 : ℝ) (A_c 2 : ℝ)) := by
      dsimp only [A_max]; rw [Nat.cast_max, Nat.cast_max]
    rw [hm]
    exact max_le h0 (max_le h1 h2)
  have hA_ge10 : 10 ≤ A_max := by
    have h1 : 10 * (C_W * W) ≤ (M_K : ℝ) * (H_x / 2) := by
      calc
        10 * (C_W * W) ≤ 1 * (H_x / 2) := by linarith [hHx_ge_20CW]
        _ ≤ (M_K : ℝ) * (H_x / 2) := mul_le_mul_of_nonneg_right hM_ge1 (by positivity)
    have h2 : (10 : ℝ) ≤ (A_max : ℝ) :=
      le_of_mul_le_mul_right (h1.trans hA_lo) (mul_pos hCW_pos hW_pos)
    exact_mod_cast h2
  let J : ℕ := A_max / 4
  have hJ_ge1 : 1 ≤ J := by dsimp only [J]; omega
  -- Simultaneous power-lifted 3-cusp proximity extraction
  obtain ⟨T_fin, e_fin, g_arch, hT_disj, hT_vu, hδ_bounds, _, hv_z,
      hg_nn, hg_disj, hw_z, hG_sum_lo, hG_sum_hi⟩ :=
    extract_sThreeOrbit_power_simultaneous_proximity hx0 hx1 hW_rad hd_ge1
  dsimp only at hG_sum_lo hG_sum_hi
  let δ_fin : NumberField.FinitePlace K → ℝ :=
    fun v => (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (e_fin v))⁻¹
  let G_center : Fin 3 → ℝ := fun c =>
    (∑ v ∈ T_fin c, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
      ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch c w
  change (3 * H_x - n_K * Real.log 2) / (d : ℝ) - n_K * W -
      3 * n_K * Real.log (8 * (M_K : ℝ)) ≤ ∑ c : Fin 3, G_center c at hG_sum_lo
  change ∑ c : Fin 3, G_center c ≤ (3 * H_x + n_K * Real.log 2) / (d : ℝ) at hG_sum_hi
  -- Verify ∑ c, G_center c ≥ n_K * W > G_net + 3 * n_K * log (4 * B_0)
  have hLF_extra :
      2 * C_net / n_K ≤ Real.log W ∧
      32 * Real.log (8 * (M_K : ℝ)) ≤ Real.log W ∧
      32 * Real.log (4 * B_0) ≤ Real.log W := by
    have hLF := hlogW_ge_LF
    unfold casoratian3CuspLogFloor at hLF
    have h1 : 0 ≤ 2 * C_net / n_K := by positivity
    have h2 : 0 ≤ Real.log (8 * (M_K : ℝ)) := Real.log_nonneg (by linarith only [hM_ge1])
    have h3 : 0 ≤ Real.log (4 * B_0) := Real.log_nonneg (by linarith only [hB0_ge4])
    have h4 : 0 ≤ Real.log (1 + C_W) := Real.log_nonneg (by linarith only [hCW_ge1])
    have h5 : 0 ≤ Real.log (1 + C_H * n_K) := Real.log_nonneg (by nlinarith only [hCH_ge1, hn_ge1])
    dsimp only [C_net, n_K, n, M_K, B_0, C_W, C_H] at *
    exact ⟨by linarith only [hLF, h1, h2, h3, h4, h5],
      by linarith only [hLF, h1, h2, h3, h4, h5],
      by linarith only [hLF, h1, h2, h3, h4, h5]⟩
  have hlogW_le_W : Real.log W ≤ W :=
    (self_le_exp (Real.log W)).trans_eq (Real.exp_log hW_pos)
  have hW_div64 : 64 ≤ W / Real.log W := by
    have hlogW_le_div : Real.log W ≤ W / Real.log W := by
      set u4 : ℝ := Real.log W / 4
      have hu4_ge : 16 ≤ u4 := by dsimp only [u4]; linarith only [hlogW_ge64]
      have hu4_pow : u4 ^ 4 ≤ W := by
        calc
          u4 ^ 4 ≤ (Real.exp u4) ^ 4 := pow_le_pow_left₀ (by linarith only [hu4_ge]) (self_le_exp u4) 4
          _ = Real.exp (4 * u4) := by rw [← Real.exp_nat_mul]; norm_num
          _ = Real.exp (Real.log W) := by congr 1; dsimp only [u4]; ring
          _ = W := Real.exp_log hW_pos
      rw [le_div_iff₀ (by linarith only [hlogW_ge64])]
      have hu2 : 16 ≤ u4 ^ 2 := by nlinarith only [hu4_ge]
      have hsq4 : (Real.log W) ^ 2 ≤ u4 ^ 4 := by
        calc
          (Real.log W) ^ 2 = 16 * u4 ^ 2 := by dsimp only [u4]; ring
          _ ≤ u4 ^ 2 * u4 ^ 2 := mul_le_mul_of_nonneg_right hu2 (sq_nonneg u4)
          _ = u4 ^ 4 := by ring
      linarith only [sq (Real.log W), hsq4, hu4_pow]
    exact hlogW_ge64.trans hlogW_le_div
  have hG_tot_ge_nW : n_K * W ≤ ∑ c : Fin 3, G_center c := by
    have h3Hx_d : (9 / 4) * (n_K * W) ≤ 3 * H_x / (d : ℝ) := by
      have h1 : 3 * X_0 ≤ 3 * (H_x / (d : ℝ)) := by linarith only [hHxd_lo]
      have h2 : 3 * X_0 = (9 / 4) * (n_K * W) := by rw [hX0_eq]; ring
      have h3 : 3 * (H_x / (d : ℝ)) = 3 * H_x / (d : ℝ) := by ring
      linarith only [h1, h2, h3]
    have hlog2_d : n_K * Real.log 2 / (d : ℝ) ≤ (1 / 16) * (n_K * W) := by
      have hd16 : (16 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 16 ≤ d by omega)
      have h1 : n_K * Real.log 2 / (d : ℝ) ≤ n_K * 1 / 16 := by
        calc
          n_K * Real.log 2 / (d : ℝ) ≤ (n_K * 1) / (d : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog2_le1 hn_pos.le) hd_pos.le
          _ ≤ (n_K * 1) / 16 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hd16
      nlinarith only [h1, hW1, hn_pos]
    have h8M_le : 3 * n_K * Real.log (8 * (M_K : ℝ)) ≤ (3 / 32) * (n_K * W) := by
      have h1 : 3 * Real.log (8 * (M_K : ℝ)) ≤ (3 / 32) * W := by
        linarith only [hLF_extra.2.1, hlogW_le_W]
      have h2 := mul_le_mul_of_nonneg_left h1 hn_pos.le
      linarith only [h2, show n_K * ((3 / 32) * W) = (3 / 32) * (n_K * W) by ring,
        show n_K * (3 * Real.log (8 * (M_K : ℝ))) = 3 * n_K * Real.log (8 * (M_K : ℝ)) by ring]
    have hsplit : (3 * H_x - n_K * Real.log 2) / (d : ℝ) =
        3 * H_x / (d : ℝ) - n_K * Real.log 2 / (d : ℝ) := sub_div _ _ _
    have hnW_nn : 0 ≤ n_K * W := mul_nonneg hn_pos.le hW_pos.le
    linarith only [hG_sum_lo, hsplit, h3Hx_d, hlog2_d, h8M_le, hnW_nn]
  let G_net : ℝ := C_net * W / Real.log W
  let G_sub : ℝ := G_net / 3
  have hGnet_le_half : G_net ≤ (1 / 2) * (n_K * W) := by
    dsimp only [G_net]
    rw [div_le_iff₀ (by linarith only [hlogW_ge64])]
    have hm := (div_le_iff₀ hn_pos).mp hLF_extra.1
    nlinarith only [mul_le_mul_of_nonneg_right hm hW_pos.le]
  have h3log4B0_lt : 3 * n_K * Real.log (4 * B_0) < (1 / 2) * (n_K * W) := by
    have h1 : 3 * Real.log (4 * B_0) ≤ (3 / 32) * W := by
      linarith only [hLF_extra.2.2, hlogW_le_W]
    nlinarith only [mul_le_mul_of_nonneg_left h1 hn_pos.le, hW_ge16, hn_pos]
  have hactive_exists : ∃ c₀ : Fin 3, G_sub + n_K * Real.log (4 * B_0) < G_center c₀ := by
    by_contra hall_le
    push Not at hall_le
    have hsum_le : ∑ c : Fin 3, G_center c ≤ G_net + 3 * n_K * Real.log (4 * B_0) := by
      rw [Fin.sum_univ_three]
      dsimp only [G_sub] at hall_le
      linarith only [hall_le 0, hall_le 1, hall_le 2]
    linarith only [hG_tot_ge_nW, hsum_le, hGnet_le_half, h3log4B0_lt]
  have hG_sub_gt : n_K * Real.log 2 < G_sub := by
    have hW_div4 : (4 : ℝ) ≤ W / Real.log W := (by norm_num : (4 : ℝ) ≤ 64).trans hW_div64
    have hCnet_ge : 5200 * n_K ≤ C_net := by
      dsimp only [C_net, casoratian3CuspNetC]; nlinarith only [hn_ge1, hCW_ge1, hCH_ge1]
    have hGnet_ge : 5200 * n_K * 4 ≤ G_net := by
      dsimp only [G_net]; rw [mul_div_assoc]
      exact mul_le_mul hCnet_ge hW_div4 (by norm_num) hCnet_pos.le
    have hnl : n_K * Real.log 2 ≤ n_K := by
      simpa using mul_le_mul_of_nonneg_left hlog2_le1 hn_pos.le
    dsimp only [G_sub]
    linarith only [hGnet_ge, hnl, hn_ge1]
  -- Define nearest-integer generator schedules f_c, p_err_c with unified denominator A_max
  let m : ℕ := Nat.floor ((1 / 4) * Real.log W)
  have hm_ge16 : 16 ≤ m := Nat.le_floor (by linarith only [hlogW_ge64])
  have hm_ge2 : 2 ≤ m := by omega
  have hm_ge1 : 1 ≤ m := by omega
  let f_c : (c : Fin 3) → ℕ → Fin (r_c c) → ℤ :=
    fun c j ℓ => ⌊(e_c c ℓ : ℝ) * ((j : ℝ) / (A_max : ℝ)) + 1 / 2⌋
  let p_err_c : (c : Fin 3) → ℕ → Fin (r_c c) → ℝ :=
    fun c j ℓ => (f_c c j ℓ : ℝ) - (e_c c ℓ : ℝ) * ((j : ℝ) / (A_max : ℝ))
  have hfp_c : ∀ (c : Fin 3) (j : ℕ) (ℓ : Fin (r_c c)),
      (f_c c j ℓ : ℝ) = (e_c c ℓ : ℝ) * ((j : ℝ) / (A_max : ℝ)) + p_err_c c j ℓ := by
    intro c j ℓ; dsimp only [p_err_c]; ring
  have hp_err_Icc : ∀ (c : Fin 3), ∀ j ∈ Finset.Icc 1 J, ∀ ℓ : Fin (r_c c),
      -1 / 2 < p_err_c c j ℓ ∧ p_err_c c j ℓ ≤ 1 / 2 := by
    intro c j _ ℓ
    dsimp only [p_err_c, f_c]
    exact ⟨by linarith only [Int.lt_floor_add_one ((e_c c ℓ : ℝ) * ((j : ℝ) / (A_max : ℝ)) + 1 / 2)],
      by linarith only [Int.floor_le ((e_c c ℓ : ℝ) * ((j : ℝ) / (A_max : ℝ)) + 1 / 2)]⟩
  let L_bound : ℝ := 1 + C_W * W
  have hL_one : 1 ≤ L_bound := le_add_of_nonneg_right (mul_nonneg hCW_pos.le hW_pos.le)
  have hL_log_Icc : ∀ (c : Fin 3), ∀ j ∈ Finset.Icc 1 J, ∀ w : NumberField.InfinitePlace K,
      0 < g_arch c w →
        |Real.log (w (∏ ℓ : Fin (r_c c), ((g_c c ℓ : 𝓞 K) : K) ^ (f_c c j ℓ)))| ≤ L_bound := by
    intro c j hj w hgw
    obtain ⟨hw_lo, hw_hi, _⟩ := hw_z c w hgw
    have hp_abs : ∀ j' ∈ Finset.Icc 1 (A_max / 4), ∀ ℓ : Fin (r_c c), |p_err_c c j' ℓ| ≤ 1 / 2 :=
      fun j' hj' ℓ => abs_le.mpr ⟨by linarith only [(hp_err_Icc c j' hj' ℓ).1], (hp_err_Icc c j' hj' ℓ).2⟩
    exact active_log_generator_prod_le (g_c c) (hgc_ne c) (e_c c) (hzc_prod c) hA_pos
      (f_c c) (p_err_c c) (hfp_c c) hp_abs (hsum_gc c) hj hw_lo hw_hi
  have hgc_unit : ∀ (c : Fin 3), ∀ v ∈ T_fin c, ∀ ℓ : Fin (r_c c), v ((g_c c ℓ : 𝓞 K) : K) = 1 :=
    fun c v hv ℓ => hgc_vu c v (hT_vu c v hv) ℓ
  -- Chain the 3 cusp pigeonhole steps: J_0 = Icc 1 J ⊇ J_1 ⊇ J_2 ⊇ J_3
  let J_0 : Finset ℕ := Finset.Icc 1 J
  have hJ0_ne : J_0.Nonempty := Finset.nonempty_Icc.mpr hJ_ge1
  have hJ0_card : J_0.card = J := by simp [J_0]
  obtain ⟨J_1, T_out0, g_out0, ρ_map0, B_0c, hJ1_ne, hJ1_sub, hT0_sub, hg0_prop, hB0c_ge1,
      hG0_nn, hlogB0_le, hG0_act, hcard1, hρ0_ne, hw_ρ0, hp0, hv0, hw0⟩ :=
    chain_cusp_pigeonhole_step hm_ge1 (g_c 0) (hgc_ne 0) (f_c 0) (p_err_c 0) hJ0_ne
      (hp_err_Icc 0) (T_fin 0) e_fin (hgc_unit 0) (g_arch 0) (hg_nn 0) hL_one
      (hL_log_Icc 0) hG_sub_gt
  obtain ⟨J_2, T_out1, g_out1, ρ_map1, B_1c, hJ2_ne, hJ2_sub, hT1_sub, hg1_prop, hB1c_ge1,
      hG1_nn, hlogB1_le, hG1_act, hcard2, hρ1_ne, hw_ρ1, hp1, hv1, hw1⟩ :=
    chain_cusp_pigeonhole_step hm_ge1 (g_c 1) (hgc_ne 1) (f_c 1) (p_err_c 1) hJ1_ne
      (fun j hj => hp_err_Icc 1 j (hJ1_sub hj)) (T_fin 1) e_fin (hgc_unit 1) (g_arch 1) (hg_nn 1)
      hL_one (fun j hj => hL_log_Icc 1 j (hJ1_sub hj)) hG_sub_gt
  obtain ⟨J_3, T_out2, g_out2, ρ_map2, B_2c, hJ3_ne, hJ3_sub, hT2_sub, hg2_prop, hB2c_ge1,
      hG2_nn, hlogB2_le, hG2_act, hcard3, hρ2_ne, hw_ρ2, hp2, hv2, hw2⟩ :=
    chain_cusp_pigeonhole_step hm_ge1 (g_c 2) (hgc_ne 2) (f_c 2) (p_err_c 2) hJ2_ne
      (fun j hj => hp_err_Icc 2 j (hJ1_sub (hJ2_sub hj))) (T_fin 2) e_fin (hgc_unit 2)
      (g_arch 2) (hg_nn 2) hL_one (fun j hj => hL_log_Icc 2 j (hJ1_sub (hJ2_sub hj))) hG_sub_gt
  have hJ3_sub_J0 : J_3 ⊆ J_0 := hJ3_sub.trans (hJ2_sub.trans hJ1_sub)
  have hJ3_sub_J1 : J_3 ⊆ J_1 := hJ3_sub.trans hJ2_sub
  -- Multiply the 3 chained pigeonhole bounds and deduce J_3.card ≥ Fejér arc threshold
  let D_step : ℕ → ℝ := fun r =>
    (2 * B_0) ^ n * (m : ℝ) ^ r * ((544 * (L_bound + 2)) ^ n) * Real.exp G_sub
  have hD_nn : ∀ r, 0 ≤ D_step r := fun _ => by dsimp only [D_step]; positivity
  have hJ_le_J3 :
      (J : ℝ) ≤ (J_3.card : ℝ) * (D_step (r_c 0) * D_step (r_c 1) * D_step (r_c 2)) := by
    rw [← hJ0_card]
    calc
      (J_0.card : ℝ) ≤ (J_1.card : ℝ) * D_step (r_c 0) := hcard1
      _ ≤ ((J_2.card : ℝ) * D_step (r_c 1)) * D_step (r_c 0) :=
          mul_le_mul_of_nonneg_right hcard2 (hD_nn _)
      _ ≤ (((J_3.card : ℝ) * D_step (r_c 2)) * D_step (r_c 1)) * D_step (r_c 0) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard3 (hD_nn _)) (hD_nn _)
      _ = (J_3.card : ℝ) * (D_step (r_c 0) * D_step (r_c 1) * D_step (r_c 2)) := by ring
  have hJ_ge_d : (d : ℝ) / (32 * C_W) ≤ (J : ℝ) := by
    have hJ_A8 : (A_max : ℝ) / 8 ≤ (J : ℝ) := by
      have hnat : A_max ≤ 8 * J := by dsimp only [J]; omega
      have hc : (A_max : ℝ) ≤ 8 * (J : ℝ) := by exact_mod_cast hnat
      linarith only [hc]
    have hA_d : (d : ℝ) / (4 * C_W) ≤ (A_max : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (d : ℝ) * ((3 / 4) * W) ≤ H_x := by
        have hx0_le : (d : ℝ) * X_0 ≤ H_x := (le_div_iff₀ hX0_pos).mp hd_le_ratio
        rw [hX0_eq] at hx0_le
        have hnW : W ≤ n_K * W := le_mul_of_one_le_left hW_pos.le hn_ge1
        have hdw : (d : ℝ) * ((3 / 4) * W) ≤ (d : ℝ) * ((3 / 4) * n_K * W) :=
          mul_le_mul_of_nonneg_left (by linarith only [hnW]) hd_pos.le
        exact hdw.trans hx0_le
      have h2 : H_x / 2 ≤ (A_max : ℝ) * (C_W * W) :=
        (le_mul_of_one_le_left (by positivity) hM_ge1).trans hA_lo
      have h3 : ((d : ℝ) * (3 / 8)) * W ≤ ((A_max : ℝ) * C_W) * W := by linarith only [h1, h2]
      have h4 := le_of_mul_le_mul_right h3 hW_pos
      linarith only [h4, hd_pos]
    calc
      (d : ℝ) / (32 * C_W) = ((d : ℝ) / (4 * C_W)) / 8 := by ring
      _ ≤ (A_max : ℝ) / 8 := div_le_div_of_nonneg_right hA_d (by norm_num)
      _ ≤ (J : ℝ) := hJ_A8
  have hm_le_quarter : (m : ℝ) ≤ (1 / 4) * Real.log W :=
    Nat.floor_le (by linarith only [hlogW_ge64])
  have hm_le_W : (m : ℝ) ≤ W := by linarith only [hm_le_quarter, hlogW_le_W, hlogW_ge64]
  have hAd_le : 1 + (A_max : ℝ) / (d : ℝ) ≤ 4 * C_H * n_K * W := by
    have h1 : (A_max : ℝ) / (d : ℝ) ≤ 3 * C_H * n_K * W := by
      rw [div_le_iff₀ hd_pos]
      have hHx_d : H_x ≤ (3 / 2) * n_K * W * (d : ℝ) := by
        have hdiv := (div_le_iff₀ hd_pos).mp hHxd_hi
        rw [hX0_eq] at hdiv; linarith only [hdiv]
      have hm := mul_le_mul_of_nonneg_left hHx_d (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCH_pos.le)
      linarith only [hA_hi, hm, show (2 * C_H) * ((3 / 2) * n_K * W * (d : ℝ)) =
        (3 * C_H * n_K * W) * (d : ℝ) by ring]
    have h2 : (1 : ℝ) ≤ C_H * n_K * W :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCH_ge1 hn_ge1) hW1
    linarith only [h1, h2]
  have hN_large :
      131072 * (m : ℝ) ^ 6 * (1 + (A_max : ℝ) / (d : ℝ)) * Real.log (d : ℝ) ≤
        (J_3.card : ℝ) := by
    have hm6 : (m : ℝ) ^ 6 ≤ W ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_W 6
    have hlogd : Real.log (d : ℝ) ≤ Real.sqrt (d : ℝ) := by
      have hd_128 : (128 : ℝ) ^ 2 ≤ (d : ℝ) := by
        have hd16k : (16384 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge16384
        linarith only [hd16k, show (128 : ℝ) ^ 2 = 16384 by norm_num]
      have hsq_ge128 : (128 : ℝ) ≤ Real.sqrt (d : ℝ) := by
        have := Real.sqrt_le_sqrt hd_128
        rwa [Real.sqrt_sq (by norm_num)] at this
      set u_d : ℝ := Real.sqrt (d : ℝ) / 3
      have hu_ge27 : (27 : ℝ) ≤ u_d := by dsimp only [u_d]; linarith only [hsq_ge128]
      have hd_le_exp : (d : ℝ) ≤ Real.exp (Real.sqrt (d : ℝ)) := by
        calc
          (d : ℝ) = (Real.sqrt (d : ℝ)) ^ 2 := (Real.sq_sqrt hd_pos.le).symm
          _ = 9 * u_d ^ 2 := by dsimp only [u_d]; ring
          _ ≤ u_d * u_d ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [hu_ge27]) (sq_nonneg u_d)
          _ = u_d ^ 3 := by ring
          _ ≤ (Real.exp u_d) ^ 3 :=
              pow_le_pow_left₀ (by linarith only [hu_ge27]) (self_le_exp u_d) 3
          _ = Real.exp (3 * u_d) := by rw [← Real.exp_nat_mul]; norm_num
          _ = Real.exp (Real.sqrt (d : ℝ)) := by congr 1; dsimp only [u_d]; ring
      exact (Real.log_le_log hd_pos hd_le_exp).trans_eq (Real.log_exp _)
    let L_prod : ℝ := 131072 * (m : ℝ) ^ 6 * (1 + (A_max : ℝ) / (d : ℝ))
    let D_prod : ℝ := D_step (r_c 0) * D_step (r_c 1) * D_step (r_c 2)
    have hD_step_le : ∀ c : Fin 3,
        D_step (r_c c) ≤ Real.exp ((4 * n_K + n_K * C_W + C_net / 3) * Ψ_W) := by
      intro c
      have h2B0_pow : (2 * B_0) ^ n ≤ Real.exp (n_K * Ψ_W) := by
        have h1 : 2 * B_0 ≤ Real.exp Ψ_W := by linarith only [h4B0_le_expΨ, hB0_pos]
        calc
          (2 * B_0) ^ n ≤ (Real.exp Ψ_W) ^ n := pow_le_pow_left₀ (by positivity) h1 n
          _ = Real.exp (n_K * Ψ_W) := by rw [← Real.exp_nat_mul]
      have hm_rc : (m : ℝ) ^ (r_c c) ≤ Real.exp (n_K * C_W * Ψ_W) := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hm_ge1)
        have hm_ge1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
        have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm_ge1_r
        have hlogm_le : Real.log (m : ℝ) ≤ Real.log (Real.log W) :=
          Real.log_le_log hm_pos (by linarith only [hm_le_quarter, hlogW_ge64])
        have hrc_mul :
            (r_c c : ℝ) * Real.log (m : ℝ) ≤ n_K * C_W * Ψ_W := by
          calc
            (r_c c : ℝ) * Real.log (m : ℝ)
              ≤ (C_W * W / Real.log W) * Real.log (Real.log W) :=
                mul_le_mul (hrc_bound c) hlogm_le hlogm_nn (by positivity)
            _ = 1 * (C_W * Ψ_W) := by dsimp only [Ψ_W]; ring
            _ ≤ n_K * (C_W * Ψ_W) := mul_le_mul_of_nonneg_right hn_ge1 (by positivity)
            _ = n_K * C_W * Ψ_W := by ring
        calc
          (m : ℝ) ^ (r_c c) = (Real.exp (Real.log (m : ℝ))) ^ (r_c c) := by
            rw [Real.exp_log hm_pos]
          _ = Real.exp ((r_c c : ℝ) * Real.log (m : ℝ)) := by rw [← Real.exp_nat_mul]
          _ ≤ Real.exp (n_K * C_W * Ψ_W) := Real.exp_le_exp.mpr hrc_mul
      have h544_pow : (544 * (L_bound + 2)) ^ n ≤ Real.exp (3 * n_K * Ψ_W) := by
        have h2_12 : (4096 : ℝ) ≤ Real.exp Ψ_W := by
          calc
            (4096 : ℝ) = (2 : ℝ) ^ 12 := by norm_num
            _ ≤ (Real.exp 1) ^ 12 := pow_le_pow_left₀ (by norm_num) h2_le_e 12
            _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ Real.exp Ψ_W := Real.exp_le_exp.mpr (by linarith only [hΨ_ge64])
        have hbase : 544 * (L_bound + 2) ≤ Real.exp (3 * Ψ_W) := by
          have h1 : 544 * (L_bound + 2) ≤ 4096 * C_W * W := by
            dsimp only [L_bound]
            have hc1 : (1 : ℝ) ≤ C_W * W := one_le_mul_of_one_le_of_one_le hCW_ge1 hW1
            linarith only [hc1]
          calc
            544 * (L_bound + 2) ≤ 4096 * C_W * W := h1
            _ ≤ Real.exp Ψ_W * Real.exp Ψ_W * Real.exp Ψ_W :=
                mul_le_mul (mul_le_mul h2_12 hCW_le_expΨ hCW_pos.le (Real.exp_pos _).le)
                  hW_le_expΨ hW_pos.le (by positivity)
            _ = Real.exp (3 * Ψ_W) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc
          (544 * (L_bound + 2)) ^ n ≤ (Real.exp (3 * Ψ_W)) ^ n :=
            pow_le_pow_left₀ (by positivity) hbase n
          _ = Real.exp (3 * n_K * Ψ_W) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hGsub_exp : Real.exp G_sub ≤ Real.exp ((C_net / 3) * Ψ_W) := by
        apply Real.exp_le_exp.mpr
        dsimp only [G_sub, G_net]
        calc
          C_net * W / Real.log W / 3 = (C_net / 3) * (W / Real.log W) := by ring
          _ ≤ (C_net / 3) * Ψ_W := mul_le_mul_of_nonneg_left hdiv_le_Ψ (by positivity)
      calc
        D_step (r_c c)
          = (2 * B_0) ^ n * (m : ℝ) ^ (r_c c) * ((544 * (L_bound + 2)) ^ n) * Real.exp G_sub := rfl
        _ ≤ Real.exp (n_K * Ψ_W) * Real.exp (n_K * C_W * Ψ_W) *
              Real.exp (3 * n_K * Ψ_W) * Real.exp ((C_net / 3) * Ψ_W) :=
            mul_le_mul
              (mul_le_mul
                (mul_le_mul h2B0_pow hm_rc (by positivity) (Real.exp_pos _).le)
                h544_pow (by positivity) (by positivity))
              hGsub_exp (Real.exp_pos _).le (by positivity)
        _ = Real.exp ((4 * n_K + n_K * C_W + C_net / 3) * Ψ_W) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hD_prod_le : D_prod ≤ Real.exp ((12 * n_K + 3 * n_K * C_W + C_net) * Ψ_W) := by
      dsimp only [D_prod]
      calc
        D_step (r_c 0) * D_step (r_c 1) * D_step (r_c 2)
          ≤ Real.exp ((4 * n_K + n_K * C_W + C_net / 3) * Ψ_W) *
              Real.exp ((4 * n_K + n_K * C_W + C_net / 3) * Ψ_W) *
              Real.exp ((4 * n_K + n_K * C_W + C_net / 3) * Ψ_W) :=
            mul_le_mul
              (mul_le_mul (hD_step_le 0) (hD_step_le 1) (hD_nn _) (Real.exp_pos _).le)
              (hD_step_le 2) (hD_nn _) (by positivity)
        _ = Real.exp ((12 * n_K + 3 * n_K * C_W + C_net) * Ψ_W) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hL32_le : L_prod * (32 * C_W) ≤ Real.exp (10 * n_K * Ψ_W) := by
      have h2_24 : (16777216 : ℝ) ≤ Real.exp Ψ_W := by
        calc
          (16777216 : ℝ) = (2 : ℝ) ^ 24 := by norm_num
          _ ≤ (Real.exp 1) ^ 24 := pow_le_pow_left₀ (by norm_num) h2_le_e 24
          _ = Real.exp 24 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ Real.exp Ψ_W := Real.exp_le_exp.mpr (by linarith only [hΨ_ge64])
      have hW7 : W ^ 7 ≤ Real.exp (7 * Ψ_W) := by
        calc
          W ^ 7 ≤ (Real.exp Ψ_W) ^ 7 := pow_le_pow_left₀ hW_pos.le hW_le_expΨ 7
          _ = Real.exp (7 * Ψ_W) := by rw [← Real.exp_nat_mul]; norm_num
      have h1 : L_prod * (32 * C_W) ≤ 16777216 * W ^ 7 * (C_H * n_K) * C_W := by
        dsimp only [L_prod]
        have hm_ad : (m : ℝ) ^ 6 * (1 + (A_max : ℝ) / (d : ℝ)) ≤ W ^ 6 * (4 * C_H * n_K * W) :=
          mul_le_mul hm6 hAd_le (by positivity) (by positivity)
        calc
          131072 * (m : ℝ) ^ 6 * (1 + (A_max : ℝ) / (d : ℝ)) * (32 * C_W)
            = (131072 * 32 * C_W) * ((m : ℝ) ^ 6 * (1 + (A_max : ℝ) / (d : ℝ))) := by ring
          _ ≤ (131072 * 32 * C_W) * (W ^ 6 * (4 * C_H * n_K * W)) :=
              mul_le_mul_of_nonneg_left hm_ad (by positivity)
          _ = 16777216 * W ^ 7 * (C_H * n_K) * C_W := by ring
      calc
        L_prod * (32 * C_W) ≤ 16777216 * W ^ 7 * (C_H * n_K) * C_W := h1
        _ ≤ Real.exp Ψ_W * Real.exp (7 * Ψ_W) * Real.exp Ψ_W * Real.exp Ψ_W :=
            mul_le_mul
              (mul_le_mul
                (mul_le_mul h2_24 hW7 (by positivity) (Real.exp_pos _).le)
                hCHn_le_expΨ (by positivity) (by positivity))
              hCW_le_expΨ hCW_pos.le (by positivity)
        _ = Real.exp (10 * Ψ_W) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (10 * n_K * Ψ_W) :=
            Real.exp_le_exp.mpr (by nlinarith only [hn_ge1, hΨ_ge64])
    have hLD_exp : L_prod * (32 * C_W * D_prod) ≤ Real.exp (C_star * Ψ_W) := by
      have hD_nn_all : 0 ≤ D_prod := mul_nonneg (mul_nonneg (hD_nn _) (hD_nn _)) (hD_nn _)
      calc
        L_prod * (32 * C_W * D_prod) = (L_prod * (32 * C_W)) * D_prod := by ring
        _ ≤ Real.exp (10 * n_K * Ψ_W) * Real.exp ((12 * n_K + 3 * n_K * C_W + C_net) * Ψ_W) :=
            mul_le_mul hL32_le hD_prod_le hD_nn_all (Real.exp_pos _).le
        _ = Real.exp ((22 * n_K + 3 * n_K * C_W + C_net) * Ψ_W) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (C_star * Ψ_W) := by
            apply Real.exp_le_exp.mpr
            dsimp only [C_star, casoratian3CuspStarC, C_net, n_K, n, C_W]
            nlinarith only [hn_ge1, hΨ_ge64]
    have hD_pos_step : ∀ r, 0 < D_step r := by
      intro r; dsimp only [D_step]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hm_ge1)
      positivity
    have h32D_pos : 0 < 32 * C_W * D_prod := by
      dsimp only [D_prod]
      exact mul_pos (mul_pos (by norm_num) hCW_pos)
        (mul_pos (mul_pos (hD_pos_step _) (hD_pos_step _)) (hD_pos_step _))
    have hd_le_J3 : (d : ℝ) ≤ (J_3.card : ℝ) * (32 * C_W * D_prod) := by
      have h1 : (d : ℝ) ≤ (J : ℝ) * (32 * C_W) := (div_le_iff₀ (by positivity)).mp hJ_ge_d
      calc
        (d : ℝ) ≤ (J : ℝ) * (32 * C_W) := h1
        _ ≤ ((J_3.card : ℝ) * D_prod) * (32 * C_W) :=
            mul_le_mul_of_nonneg_right hJ_le_J3 (by positivity)
        _ = (J_3.card : ℝ) * (32 * C_W * D_prod) := by ring
    have hcomb :
        (L_prod * Real.log (d : ℝ)) * (32 * C_W * D_prod) ≤
          (J_3.card : ℝ) * (32 * C_W * D_prod) := by
      have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd_ge1)
      have hL_nn : 0 ≤ L_prod := by dsimp only [L_prod]; positivity
      calc
        (L_prod * Real.log (d : ℝ)) * (32 * C_W * D_prod)
          = (L_prod * (32 * C_W * D_prod)) * Real.log (d : ℝ) := by ring
        _ ≤ Real.exp (C_star * Ψ_W) * Real.sqrt (d : ℝ) :=
            mul_le_mul hLD_exp hlogd hlogd_nn (Real.exp_pos _).le
        _ ≤ Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) :=
            mul_le_mul_of_nonneg_right hsqrt_d_ge (Real.sqrt_nonneg _)
        _ = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
        _ ≤ (J_3.card : ℝ) * (32 * C_W * D_prod) := hd_le_J3
    exact le_of_mul_le_mul_right hcomb h32D_pos
  -- Shared prime q ∈ (d / 2, d] and Fejér arc points j_sel : Fin m → ℕ inside J_3
  obtain ⟨j_star, hj_star⟩ := hJ3_ne
  have hJ3_range : ∀ j ∈ J_3, 1 ≤ j ∧ j ≤ A_max / 4 :=
    fun j hj => Finset.mem_Icc.mp (hJ3_sub_J0 hj)
  obtain ⟨q, j_sel, v_vec, hq_prime, hq_gt, hq_le, hj_mem, hv_mod, hv_approx, hv_le_real⟩ :=
    exists_good_prime_and_arc_points hA_pos hm_ge2 hd_ge16384 hj_star hJ3_range hN_large
  have hv_le_int : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ) := by
    intro i
    have hr := hv_le_real i
    rw [← Int.cast_abs] at hr
    exact_mod_cast hr
  -- Package the 3-cusp Casoratian data on Fin 3
  let T_out : Fin 3 → Finset (NumberField.FinitePlace K) := ![T_out0, T_out1, T_out2]
  let g_out : Fin 3 → NumberField.InfinitePlace K → ℝ := ![g_out0, g_out1, g_out2]
  let B_arch : Fin 3 → ℝ := ![B_0c, B_1c, B_2c]
  let ρ_map : Fin 3 → ℕ → 𝓞 K := ![ρ_map0, ρ_map1, ρ_map2]
  let ρ_star : Fin 3 → K := fun c => ((ρ_map c j_star : 𝓞 K) : K)
  let ρ : Fin 3 → Fin m → K := fun c i => ((ρ_map c (j_sel i) : 𝓞 K) : K)
  let ϖ : Fin 3 → Fin m → K :=
    fun c i => ∏ ℓ : Fin (r_c c), ((g_c c ℓ : 𝓞 K) : K) ^ (f_c c (j_sel i) ℓ - f_c c j_star ℓ)
  have hT_out_sub : ∀ c : Fin 3, T_out c ⊆ T_fin c := by
    intro c; fin_cases c
    · exact hT0_sub
    · exact hT1_sub
    · exact hT2_sub
  have hg_out_prop : ∀ (c : Fin 3) (w : NumberField.InfinitePlace K),
      0 ≤ g_out c w ∧ (0 < g_out c w → g_out c w = g_arch c w ∧ 0 < g_arch c w) := by
    intro c w; fin_cases c
    · exact hg0_prop w
    · exact hg1_prop w
    · exact hg2_prop w
  have hB_one : ∀ c : Fin 3, 1 ≤ B_arch c := by
    intro c; fin_cases c
    · exact hB0c_ge1
    · exact hB1c_ge1
    · exact hB2c_ge1
  have hρ_map_ne : ∀ (c : Fin 3), ∀ j ∈ J_3, ρ_map c j ≠ 0 := by
    intro c j hj; fin_cases c
    · exact hρ0_ne j (hJ3_sub_J1 hj)
    · exact hρ1_ne j (hJ3_sub hj)
    · exact hρ2_ne j hj
  have hw_ρ_all : ∀ (c : Fin 3), ∀ j ∈ J_3, ∀ w : NumberField.InfinitePlace K,
      w ((ρ_map c j : 𝓞 K) : K) ≤ B_arch c := by
    intro c j hj w; fin_cases c
    · exact hw_ρ0 j (hJ3_sub_J1 hj) w
    · exact hw_ρ1 j (hJ3_sub hj) w
    · exact hw_ρ2 j hj w
  have hp_diff_all : ∀ (c : Fin 3) (i : Fin m) (ℓ : Fin (r_c c)),
      |p_err_c c (j_sel i) ℓ - p_err_c c j_star ℓ| ≤ 1 / (m : ℝ) := by
    intro c i ℓ; fin_cases c
    · exact hp0 (j_sel i) (hJ3_sub_J1 (hj_mem i)) j_star (hJ3_sub_J1 hj_star) ℓ
    · exact hp1 (j_sel i) (hJ3_sub (hj_mem i)) j_star (hJ3_sub hj_star) ℓ
    · exact hp2 (j_sel i) (hj_mem i) j_star hj_star ℓ
  have hv_prox_f : ∀ (c : Fin 3), ∀ v ∈ T_out c, ∀ i : Fin m,
      v (ρ c i * ϖ c i - ρ_star c) ≤ δ_fin v := by
    intro c v hv i; fin_cases c
    · exact hv0 (j_sel i) (hJ3_sub_J1 (hj_mem i)) j_star (hJ3_sub_J1 hj_star) v hv
    · exact hv1 (j_sel i) (hJ3_sub (hj_mem i)) j_star (hJ3_sub hj_star) v hv
    · exact hv2 (j_sel i) (hj_mem i) j_star hj_star v hv
  have hw_arch_f : ∀ (c : Fin 3) (w : NumberField.InfinitePlace K), 0 < g_out c w →
      ∀ i : Fin m, w (ρ c i * ϖ c i / ρ_star c - 1) ≤ Real.exp (-g_out c w) := by
    intro c w hgw i; fin_cases c
    · exact hw0 (j_sel i) (hJ3_sub_J1 (hj_mem i)) j_star (hJ3_sub_J1 hj_star) w hgw
    · exact hw1 (j_sel i) (hJ3_sub (hj_mem i)) j_star (hJ3_sub hj_star) w hgw
    · exact hw2 (j_sel i) (hj_mem i) j_star hj_star w hgw
  have hϖ_ne : ∀ (c : Fin 3) (i : Fin m), ϖ c i ≠ 0 :=
    fun c _ => Finset.prod_ne_zero_iff.mpr fun ℓ _ =>
      zpow_ne_zero _ (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (hgc_ne c ℓ))
  have hρ_star_ne : ∀ c : Fin 3, ρ_star c ≠ 0 :=
    fun c => NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (hρ_map_ne c j_star hj_star)
  have hρ_ne : ∀ (c : Fin 3) (i : Fin m), ρ c i ≠ 0 :=
    fun c i => NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (hρ_map_ne c (j_sel i) (hj_mem i))
  have hv_int_star : ∀ (v : NumberField.FinitePlace K) (c : Fin 3), v (ρ_star c) ≤ 1 := by
    intro v c
    dsimp only [ρ_star]
    rw [← NumberField.FinitePlace.norm_embedding_eq, NumberField.RingOfIntegers.coe_eq_algebraMap]
    exact NumberField.FinitePlace.norm_le_one K v.maximalIdeal (ρ_map c j_star)
  have hv_int_ρ : ∀ (v : NumberField.FinitePlace K) (c : Fin 3) (i : Fin m), v (ρ c i) ≤ 1 := by
    intro v c i
    dsimp only [ρ]
    rw [← NumberField.FinitePlace.norm_embedding_eq, NumberField.RingOfIntegers.coe_eq_algebraMap]
    exact NumberField.FinitePlace.norm_le_one K v.maximalIdeal (ρ_map c (j_sel i))
  have hT_out_disj : Pairwise fun j₁ j₂ => Disjoint (T_out j₁) (T_out j₂) :=
    fun j₁ j₂ hne => (hT_disj hne).mono (hT_out_sub j₁) (hT_out_sub j₂)
  have hv_unit_z : ∀ (c : Fin 3), ∀ v ∈ T_out c, v (z c) = 1 :=
    fun c v hv => (hv_z c v (hT_out_sub c hv)).1
  have hv_unit_ϖ : ∀ (c : Fin 3), ∀ v ∈ T_out c, ∀ i : Fin m, v (ϖ c i) = 1 := by
    intro c v hv i
    dsimp only [ϖ]
    rw [map_prod]
    refine Finset.prod_eq_one fun ℓ _ => ?_
    rw [map_zpow₀, hgc_unit c v (hT_out_sub c hv) ℓ, one_zpow]
  have hv_prox_zq : ∀ (c : Fin 3), ∀ v ∈ T_out c, v (z c - 1) ≤ (δ_fin v) ^ q :=
    fun c v hv => (hv_z c v (hT_out_sub c hv)).2 q hq_le
  have hg_out_disj : ∀ (w : NumberField.InfinitePlace K) (j₁ j₂ : Fin 3),
      0 < g_out j₁ w → 0 < g_out j₂ w → j₁ = j₂ :=
    fun w j₁ j₂ h1 h2 => hg_disj w j₁ j₂ ((hg_out_prop j₁ w).2 h1).2 ((hg_out_prop j₂ w).2 h2).2
  have hw_active : ∀ (c : Fin 3) (w : NumberField.InfinitePlace K), 0 < g_out c w →
      1 / 2 ≤ w (z c) ∧
      w (z c - 1) ≤ Real.exp (-(q : ℝ) * g_out c w) ∧
      ∀ i : Fin m, w (ρ c i * ϖ c i / ρ_star c - 1) ≤ Real.exp (-g_out c w) := by
    intro c w hgw
    obtain ⟨hgw_eq, hgw_arch⟩ := (hg_out_prop c w).2 hgw
    obtain ⟨hlo, _, hsub⟩ := hw_z c w hgw_arch
    refine ⟨hlo, ?_, hw_arch_f c w hgw⟩
    rw [hgw_eq]; exact hsub q hq_le
  -- Apply k = 3 shifted Casoratian place-dependent adelic determinant contraction
  have hadelic := casoratian_placeDependent_adelic_determinant_bound
    (by decide : 1 ≤ 3) hm_ge2 hq_prime hv_le_int hv_mod hz_inj hz_zero hz_one
    hϖ_ne hρ_star_ne hρ_ne hv_int_star hv_int_ρ
    T_out hT_out_disj δ_fin
    (fun c v hv => (hδ_bounds c v (hT_out_sub c hv)).1)
    (fun c v hv => (hδ_bounds c v (hT_out_sub c hv)).2)
    hv_unit_z hv_unit_ϖ hv_prox_zq hv_prox_f
    B_arch hB_one
    (fun w c => hw_ρ_all c j_star hj_star w)
    (fun w c i => hw_ρ_all c (j_sel i) (hj_mem i) w)
    g_out (fun c w => (hg_out_prop c w).1) hg_out_disj hw_active
  dsimp only at hadelic
  -- Lower bound LHS of hadelic by G_net / 6
  have hδ_log_pt : ∀ v : NumberField.FinitePlace K,
      Real.log ((δ_fin v)⁻¹) =
        (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    intro v; dsimp only [δ_fin]; rw [inv_inv, Real.log_pow]
  let G_out : Fin 3 → ℝ := fun c =>
    (∑ v ∈ T_out c, Real.log ((δ_fin v)⁻¹)) +
      ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_out c w
  have hG_out_rw : ∀ c : Fin 3,
      G_out c =
        (∑ v ∈ T_out c, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
          ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_out c w := by
    intro c; dsimp only [G_out]
    congr 1; exact Finset.sum_congr rfl fun v _ => hδ_log_pt v
  have hG_diff_nn : ∀ c : Fin 3, 0 ≤ G_out c - n_K * Real.log (B_arch c) := by
    intro c; rw [hG_out_rw c]; fin_cases c
    · exact hG0_nn
    · exact hG1_nn
    · exact hG2_nn
  have hG_diff_act : ∀ c : Fin 3,
      G_sub + n_K * Real.log (4 * B_0) < G_center c →
        G_sub ≤ G_out c - n_K * Real.log (B_arch c) := by
    intro c; rw [hG_out_rw c]; fin_cases c
    · exact hG0_act
    · exact hG1_act
    · exact hG2_act
  have hLHS_ge :
      G_net / 6 ≤ ((∑ c : Fin 3, G_out c) - n_K * ∑ c : Fin 3, Real.log (B_arch c)) / 2 := by
    obtain ⟨c₀, hc₀⟩ := hactive_exists
    have hact_c₀ := hG_diff_act c₀ hc₀
    have hsum_diff :
        G_sub ≤ (∑ c : Fin 3, G_out c) - n_K * ∑ c : Fin 3, Real.log (B_arch c) := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      fin_cases c₀
      · have h0 := hact_c₀; have h1 := hG_diff_nn 1; have h2 := hG_diff_nn 2
        change G_sub ≤ G_out 0 - n_K * Real.log (B_arch 0) at h0
        linarith only [h0, h1, h2]
      · have h0 := hG_diff_nn 0; have h1 := hact_c₀; have h2 := hG_diff_nn 2
        change G_sub ≤ G_out 1 - n_K * Real.log (B_arch 1) at h1
        linarith only [h0, h1, h2]
      · have h0 := hG_diff_nn 0; have h1 := hG_diff_nn 1; have h2 := hact_c₀
        change G_sub ≤ G_out 2 - n_K * Real.log (B_arch 2) at h2
        linarith only [h0, h1, h2]
    dsimp only [G_sub] at hsum_diff
    linarith only [hsum_diff]
  -- Upper bound each of the 3 RHS terms of hadelic strictly below G_net / 6
  have hm1_gt : (1 / 4) * Real.log W < (m : ℝ) + 1 := by
    dsimp only [m]; exact Nat.lt_floor_add_one _
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_prime.pos
  have hD_eq : (paramD m q : ℝ) = ((m : ℝ) + 1) * (q : ℝ) := by
    dsimp only [paramD]; push_cast; ring
  have hD_pos : (0 : ℝ) < (paramD m q : ℝ) := by rw [hD_eq]; positivity
  have hD_ge : (1 / 8) * Real.log W * (d : ℝ) ≤ (paramD m q : ℝ) := by
    rw [hD_eq]
    have h1 : (1 / 4) * Real.log W ≤ (m : ℝ) + 1 := hm1_gt.le
    have h2 : (d : ℝ) / 2 ≤ (q : ℝ) := by
      have hdq_nat : d ≤ 2 * q := by omega
      have hdq_real : (d : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hdq_nat
      linarith only [hdq_real]
    calc
      (1 / 8) * Real.log W * (d : ℝ) = ((1 / 4) * Real.log W) * ((d : ℝ) / 2) := by ring
      _ ≤ ((m : ℝ) + 1) * (q : ℝ) := mul_le_mul h1 h2 (by positivity) (by positivity)
  have hD_ge_100 : (100 : ℝ) ≤ (paramD m q : ℝ) := by
    have hd1 : (16384 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge16384
    nlinarith only [hD_ge, hlogW_ge64, hd1]
  have hterm1 :
      (∑ c : Fin 3, Height.logHeight (casoratianPsi 3 m q v_vec (z c) (ϖ c))) /
          (paramD m q : ℝ) ≤
        (864 * C_H * n_K + 60 * n_K * C_W) * (W / Real.log W) := by
    have hK_le : 2 * (paramK m q : ℝ) / (m : ℝ) + 2 ≤ 5 * (q : ℝ) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hm_ge1)
      have hm16 : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge16
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_prime.two_le
      have hK_eq : (paramK m q : ℝ) = ((m : ℝ) + 2) * (q : ℝ) := by
        dsimp only [paramK]; push_cast; ring
      have hK_num : 2 * (paramK m q : ℝ) + 2 * (m : ℝ) ≤ 5 * (q : ℝ) * (m : ℝ) := by
        rw [hK_eq]; nlinarith only [hm16, hq2]
      calc
        2 * (paramK m q : ℝ) / (m : ℝ) + 2
          = (2 * (paramK m q : ℝ) + 2 * (m : ℝ)) / (m : ℝ) := by
              rw [add_div, mul_div_cancel_right₀ _ hm_pos.ne']
        _ ≤ (5 * (q : ℝ) * (m : ℝ)) / (m : ℝ) := div_le_div_of_nonneg_right hK_num hm_pos.le
        _ = 5 * (q : ℝ) := mul_div_cancel_right₀ _ hm_pos.ne'
    have h5q_div_D : (5 * (q : ℝ)) / (paramD m q : ℝ) ≤ 20 / Real.log W := by
      rw [hD_eq, mul_div_mul_right _ _ hq_pos.ne', div_le_div_iff₀ (by positivity) (by linarith only [hlogW_ge64])]
      linarith only [hm1_gt]
    have hpsi_c : ∀ c : Fin 3,
        Height.logHeight (casoratianPsi 3 m q v_vec (z c) (ϖ c)) / (paramD m q : ℝ) ≤
          (288 * C_H * n_K + 20 * n_K * C_W) * (W / Real.log W) := by
      intro c
      have hpsi := logHeight_casoratianPsi_le (k := 3) hm_ge2 hq_prime.two_le hv_le_int
        hA_pos hm_ge1 (g_c c) (hgc_ne c) (e_c c) (hzc_prod c) (f_c c) (p_err_c c) (hfp_c c)
        (fun _ => rfl) (hp_diff_all c) hv_approx
      have hnum :
          Height.logHeight (casoratianPsi 3 m q v_vec (z c) (ϖ c)) ≤
            24 * C_H * H_x + (5 * (q : ℝ)) * (C_W * W) := by
        have h12 : ((2 * ((3 : ℕ) + 3 : ℝ))) = 12 := by norm_num
        rw [h12] at hpsi
        have ha : 12 * (∑ ℓ : Fin (r_c c),
            ((e_c c ℓ).natAbs : ℝ) * Height.logHeight₁ ((g_c c ℓ : 𝓞 K) : K)) ≤ 24 * C_H * H_x := by
          linarith only [hsum_egc c]
        have hb : (2 * (paramK m q : ℝ) / (m : ℝ) + 2) *
            (∑ ℓ : Fin (r_c c), Height.logHeight₁ ((g_c c ℓ : 𝓞 K) : K)) ≤
              (5 * (q : ℝ)) * (C_W * W) :=
          mul_le_mul hK_le (hsum_gc c)
            (Finset.sum_nonneg fun ℓ _ => Height.zero_le_logHeight₁ _) (by positivity)
        linarith only [hpsi, ha, hb]
      have hpartA : (24 * C_H * H_x) / (paramD m q : ℝ) ≤ 288 * C_H * n_K * (W / Real.log W) := by
        have h1 : (24 * C_H * H_x) / (paramD m q : ℝ) ≤
            (24 * C_H * H_x) / ((1 / 8) * Real.log W * (d : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hD_ge
        have h2 : H_x / (d : ℝ) ≤ (3 / 2) * n_K * W := by rw [hX0_eq] at hHxd_hi; linarith only [hHxd_hi]
        calc
          (24 * C_H * H_x) / (paramD m q : ℝ)
            ≤ (24 * C_H * H_x) / ((1 / 8) * Real.log W * (d : ℝ)) := h1
          _ = (192 * C_H / Real.log W) * (H_x / (d : ℝ)) := by ring
          _ ≤ (192 * C_H / Real.log W) * ((3 / 2) * n_K * W) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 288 * C_H * n_K * (W / Real.log W) := by ring
      have hpartB :
          ((5 * (q : ℝ)) * (C_W * W)) / (paramD m q : ℝ) ≤
            20 * n_K * C_W * (W / Real.log W) := by
        calc
          ((5 * (q : ℝ)) * (C_W * W)) / (paramD m q : ℝ)
            = ((5 * (q : ℝ)) / (paramD m q : ℝ)) * (C_W * W) := by ring
          _ ≤ (20 / Real.log W) * (C_W * W) :=
              mul_le_mul_of_nonneg_right h5q_div_D (by positivity)
          _ = 1 * (20 * C_W * (W / Real.log W)) := by ring
          _ ≤ n_K * (20 * C_W * (W / Real.log W)) :=
              mul_le_mul_of_nonneg_right hn_ge1 (by positivity)
          _ = 20 * n_K * C_W * (W / Real.log W) := by ring
      calc
        Height.logHeight (casoratianPsi 3 m q v_vec (z c) (ϖ c)) / (paramD m q : ℝ)
          ≤ (24 * C_H * H_x + (5 * (q : ℝ)) * (C_W * W)) / (paramD m q : ℝ) :=
            div_le_div_of_nonneg_right hnum hD_pos.le
        _ = (24 * C_H * H_x) / (paramD m q : ℝ) +
              ((5 * (q : ℝ)) * (C_W * W)) / (paramD m q : ℝ) := add_div _ _ _
        _ ≤ 288 * C_H * n_K * (W / Real.log W) + 20 * n_K * C_W * (W / Real.log W) :=
            add_le_add hpartA hpartB
        _ = (288 * C_H * n_K + 20 * n_K * C_W) * (W / Real.log W) := by ring
    rw [Fin.sum_univ_three, add_div, add_div]
    linarith only [hpsi_c 0, hpsi_c 1, hpsi_c 2]
  have hterm2 :
      n_K * (∑ c : Fin 3, Real.log (B_arch c)) / ((m : ℝ) + 1) ≤
        24 * n_K * (W / Real.log W) := by
    have hlogB_sum : n_K * (∑ c : Fin 3, Real.log (B_arch c)) ≤ 6 * n_K * W := by
      have h1 : n_K * (∑ c : Fin 3, Real.log (B_arch c)) ≤ ∑ c : Fin 3, G_center c := by
        rw [Fin.sum_univ_three, Fin.sum_univ_three]
        have hB0_eq : B_arch 0 = B_0c := rfl
        have hB1_eq : B_arch 1 = B_1c := rfl
        have hB2_eq : B_arch 2 = B_2c := rfl
        rw [hB0_eq, hB1_eq, hB2_eq]
        dsimp only [G_center]
        linarith only [hlogB0_le, hlogB1_le, hlogB2_le]
      have h2 : ∑ c : Fin 3, G_center c ≤ 4 * H_x / (d : ℝ) := by
        have hnlog2_nn : 0 ≤ n_K * Real.log 2 :=
          mul_nonneg hn_pos.le (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
        have hnum : 3 * H_x + n_K * Real.log 2 ≤ 4 * H_x := by
          linarith only [hHx_gt_2nlog2, hnlog2_nn]
        exact hG_sum_hi.trans (div_le_div_of_nonneg_right hnum hd_pos.le)
      have h3 : 4 * H_x / (d : ℝ) ≤ 6 * n_K * W := by
        have h2x : H_x / (d : ℝ) ≤ (3 / 2) * n_K * W := by rw [hX0_eq] at hHxd_hi; linarith only [hHxd_hi]
        linarith only [h2x, show 4 * H_x / (d : ℝ) = 4 * (H_x / (d : ℝ)) by ring]
      exact (h1.trans h2).trans h3
    calc
      n_K * (∑ c : Fin 3, Real.log (B_arch c)) / ((m : ℝ) + 1)
        ≤ (6 * n_K * W) / ((1 / 4) * Real.log W) := by
          exact (div_le_div_of_nonneg_right hlogB_sum (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) (by linarith only [hlogW_ge64]) hm1_gt.le)
      _ = 24 * n_K * (W / Real.log W) := by ring
  have hterm3 :
      n_K * (((m : ℝ) + 1) * (2 : ℝ) ^ m *
          (9 + 2 * (3 : ℝ) / (paramD m q : ℝ)) +
        (3 : ℝ) * (28 + 3 * (3 : ℝ) / (paramD m q : ℝ))) ≤
        7 * n_K * (W / Real.log W) := by
    have h6D : 2 * (3 : ℝ) / (paramD m q : ℝ) ≤ 1 := by
      rw [div_le_iff₀ hD_pos]; linarith only [hD_ge_100]
    have h9D : 3 * (3 : ℝ) / (paramD m q : ℝ) ≤ 1 := by
      rw [div_le_iff₀ hD_pos]; linarith only [hD_ge_100]
    have h87 : (3 : ℝ) * (28 + 3 * (3 : ℝ) / (paramD m q : ℝ)) ≤ 2 * (W / Real.log W) := by
      linarith only [h9D, hW_div64]
    have hm2m : ((m : ℝ) + 1) * (2 : ℝ) ^ m * 10 ≤ 5 * (W / Real.log W) := by
      set y4 : ℝ := Real.exp ((1 / 4) * Real.log W)
      have hy4_ge16 : 16 ≤ y4 := by
        have hse := self_le_exp ((1 / 4) * Real.log W)
        dsimp only [y4]; linarith only [hse, hlogW_ge64]
      have hy4_pow : y4 ^ 4 = W := by
        dsimp only [y4]
        rw [← Real.exp_nat_mul]
        have : (4 : ℕ) * ((1 / 4 : ℝ) * Real.log W) = Real.log W := by norm_num; ring
        rw [this, Real.exp_log hW_pos]
      have h2m_le : (2 : ℝ) ^ m ≤ y4 := by
        calc
          (2 : ℝ) ^ m ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ (by norm_num) h2_le_e m
          _ = Real.exp (m : ℝ) := by rw [← Real.exp_nat_mul]; simp
          _ ≤ y4 := Real.exp_le_exp.mpr hm_le_quarter
      have hm1_le : (m : ℝ) + 1 ≤ (1 / 2) * Real.log W := by linarith only [hm_le_quarter, hlogW_ge64]
      have hlog_y4 : Real.log W * y4 ≤ W / Real.log W := by
        rw [le_div_iff₀ (by linarith only [hlogW_ge64])]
        have hl_le : (1 / 4) * Real.log W ≤ y4 := self_le_exp _
        have hlog2 : (Real.log W) ^ 2 ≤ y4 ^ 3 := by
          calc
            (Real.log W) ^ 2 = 16 * ((1 / 4) * Real.log W) ^ 2 := by ring
            _ ≤ 16 * y4 ^ 2 := mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by linarith only [hlogW_ge64]) hl_le 2) (by norm_num)
            _ ≤ y4 * y4 ^ 2 := mul_le_mul_of_nonneg_right hy4_ge16 (sq_nonneg y4)
            _ = y4 ^ 3 := by ring
        calc
          Real.log W * y4 * Real.log W = (Real.log W) ^ 2 * y4 := by ring
          _ ≤ y4 ^ 3 * y4 := mul_le_mul_of_nonneg_right hlog2 (by positivity)
          _ = y4 ^ 4 := by ring
          _ = W := hy4_pow
      calc
        ((m : ℝ) + 1) * (2 : ℝ) ^ m * 10
          ≤ ((1 / 2) * Real.log W) * y4 * 10 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hm1_le h2m_le (by positivity) (by linarith only [hlogW_ge64])) (by norm_num)
        _ = 5 * (Real.log W * y4) := by ring
        _ ≤ 5 * (W / Real.log W) := mul_le_mul_of_nonneg_left hlog_y4 (by norm_num)
    have hinner :
        ((m : ℝ) + 1) * (2 : ℝ) ^ m * (9 + 2 * (3 : ℝ) / (paramD m q : ℝ)) +
          (3 : ℝ) * (28 + 3 * (3 : ℝ) / (paramD m q : ℝ)) ≤ 7 * (W / Real.log W) := by
      have hm_part :
          ((m : ℝ) + 1) * (2 : ℝ) ^ m * (9 + 2 * (3 : ℝ) / (paramD m q : ℝ)) ≤
            ((m : ℝ) + 1) * (2 : ℝ) ^ m * 10 :=
        mul_le_mul_of_nonneg_left (by linarith only [h6D]) (by positivity)
      linarith only [hm_part, hm2m, h87]
    calc
      n_K * (((m : ℝ) + 1) * (2 : ℝ) ^ m * (9 + 2 * (3 : ℝ) / (paramD m q : ℝ)) +
          (3 : ℝ) * (28 + 3 * (3 : ℝ) / (paramD m q : ℝ)))
        ≤ n_K * (7 * (W / Real.log W)) := mul_le_mul_of_nonneg_left hinner hn_pos.le
      _ = 7 * n_K * (W / Real.log W) := by ring
  -- Combine LHS ≥ G_net / 6 with RHS ≤ (864 * C_H * n_K + 60 * n_K * C_W + 31 * n_K) * (W / log W)
  have hRHS_lt :
      (864 * C_H * n_K + 60 * n_K * C_W + 31 * n_K) * (W / Real.log W) < G_net / 6 := by
    have hWlog_pos : 0 < W / Real.log W := div_pos hW_pos (by linarith only [hlogW_ge64])
    have hcoef_lt : 864 * C_H * n_K + 60 * n_K * C_W + 31 * n_K < C_net / 6 := by
      dsimp only [C_net, casoratian3CuspNetC, C_H, C_W, n_K, n]
      nlinarith only [hn_ge1, hCW_ge1, hCH_ge1]
    have hGnet_div6 : G_net / 6 = (C_net / 6) * (W / Real.log W) := by
      dsimp only [G_net]; ring
    rw [hGnet_div6]
    exact mul_lt_mul_of_pos_right hcoef_lt hWlog_pos
  have hadelic' :
      ((∑ c : Fin 3, G_out c) - n_K * ∑ c : Fin 3, Real.log (B_arch c)) / 2 ≤
        (864 * C_H * n_K + 60 * n_K * C_W + 31 * n_K) * (W / Real.log W) := by
    have h3cast : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
    rw [h3cast] at hadelic
    change ((∑ c : Fin 3, G_out c) - n_K * ∑ c : Fin 3, Real.log (B_arch c)) / 2 ≤
      (∑ c : Fin 3, Height.logHeight (casoratianPsi 3 m q v_vec (z c) (ϖ c))) /
          (paramD m q : ℝ) +
        n_K * (∑ c : Fin 3, Real.log (B_arch c)) / ((m : ℝ) + 1) +
        n_K * (((m : ℝ) + 1) * (2 : ℝ) ^ m *
            (9 + 2 * (3 : ℝ) / (paramD m q : ℝ)) +
          (3 : ℝ) * (28 + 3 * (3 : ℝ) / (paramD m q : ℝ))) at hadelic
    linarith only [hadelic, hterm1, hterm2, hterm3]
  linarith only [hLHS_ge, hadelic', hRHS_lt]

/-- **Quantitative and `ε`-Sub-Exponential Number-Field `abc` Bounds via the 3-Cusp Shifted
Casoratian Engine**:
For every algebraic number field `K`:
1. For all `x ∈ K \ {0, 1}` with `W = max (logarithmicRadical x) (casoratian3CuspRadFloor K)`,
   `Real.posLog (absoluteLogHeight x) ≤ casoratian3CuspMainExpC K * (W * log (log W) / log W)`,
   where `4 * casoratian3CuspMainExpC K < abcMainExpC K` and `casoratian3CuspMainExpC K` is
   independent of `shellArchFactor K`;
2. There exists `C_K > 0` such that for all `x ∈ K \ {0, 1}` with
   `W₀ = max (logarithmicRadical x) 16`,
   `Real.posLog (absoluteLogHeight x) ≤ C_K * (W₀ * log (log W₀) / log W₀)`. -/
theorem casoratian3Cusp_number_field_abc_subexponential (K : Type*) [Field K] [NumberField K] :
    (∀ x : K, x ≠ 0 → x ≠ 1 →
      let W : ℝ := max (logarithmicRadical x) (casoratian3CuspRadFloor K)
      Real.posLog (absoluteLogHeight x) ≤
        casoratian3CuspMainExpC K * (W * Real.log (Real.log W) / Real.log W)) ∧
    (∃ C_K : ℝ, 0 < C_K ∧
      ∀ x : K, x ≠ 0 → x ≠ 1 →
        let W₀ : ℝ := max (logarithmicRadical x) 16
        Real.posLog (absoluteLogHeight x) ≤
          C_K * (W₀ * Real.log (Real.log W₀) / Real.log W₀)) := by
  have hMain_pos : 0 < casoratian3CuspMainExpC K := (casoratian3CuspMainExpC_lt_abcMainExpC K).2.2.1
  have hn1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.one_le_cast.mpr (finrank_rat_pos K)
  have hpart1 :
      ∀ x : K, x ≠ 0 → x ≠ 1 →
        let W : ℝ := max (logarithmicRadical x) (casoratian3CuspRadFloor K)
        Real.posLog (absoluteLogHeight x) ≤
          casoratian3CuspMainExpC K * (W * Real.log (Real.log W) / Real.log W) := by
    intro x hx0 hx1 W
    have hexp := casoratian3Cusp_logHeight₁_le_exp hx0 hx1
    dsimp only at hexp
    obtain ⟨_, hW_ge16, _, _, _, _, _, _, hΨ_ge64, _, _, _, _⟩ :=
      casoratian3Cusp_large_W_bounds (W := W) (le_max_right _ _)
    have habs_le :
        absoluteLogHeight x ≤
          Real.exp (casoratian3CuspMainExpC K * (W * Real.log (Real.log W) / Real.log W)) := by
      unfold absoluteLogHeight
      exact (div_le_self (Height.zero_le_logHeight₁ x) hn1).trans hexp
    rw [Real.posLog_eq_log_max_one (absoluteLogHeight_nonneg x)]
    have hmax_le :
        max 1 (absoluteLogHeight x) ≤
          Real.exp (casoratian3CuspMainExpC K * (W * Real.log (Real.log W) / Real.log W)) :=
      max_le (Real.one_le_exp (mul_nonneg hMain_pos.le (by linarith))) habs_le
    have hlog := Real.log_le_log (lt_max_of_lt_left zero_lt_one) hmax_le
    rwa [Real.log_exp] at hlog
  refine ⟨hpart1, ?_⟩
  let W_K : ℝ := casoratian3CuspRadFloor K
  obtain ⟨_, hWK_ge16, _, _, _, _, _, _, hΨ_WK_ge64, _, _, _, _⟩ :=
    casoratian3Cusp_large_W_bounds (W := W_K) le_rfl
  let C_K : ℝ := casoratian3CuspMainExpC K * (1 + (W_K * Real.log (Real.log W_K) / Real.log W_K))
  have hCK_pos : 0 < C_K := by dsimp only [C_K]; nlinarith
  refine ⟨C_K, hCK_pos, ?_⟩
  intro x hx0 hx1 W₀
  have hW₀_ge16 : 16 ≤ W₀ := le_max_right _ _
  have hΨ_W₀_ge2 : 2 ≤ W₀ * Real.log (Real.log W₀) / Real.log W₀ :=
    two_le_W_mul_log_log_div_log hW₀_ge16
  have hposLog := hpart1 x hx0 hx1
  dsimp only at hposLog
  set W : ℝ := max (logarithmicRadical x) W_K
  rcases le_or_gt (logarithmicRadical x) W_K with hsmall | hlarge
  · have hW_eq : W = W_K := max_eq_right hsmall
    rw [hW_eq] at hposLog
    calc
      Real.posLog (absoluteLogHeight x)
        ≤ casoratian3CuspMainExpC K * (W_K * Real.log (Real.log W_K) / Real.log W_K) := hposLog
      _ = (casoratian3CuspMainExpC K * ((W_K * Real.log (Real.log W_K) / Real.log W_K) / 2)) * 2 := by
          ring
      _ ≤ (casoratian3CuspMainExpC K * ((W_K * Real.log (Real.log W_K) / Real.log W_K) / 2)) *
            (W₀ * Real.log (Real.log W₀) / Real.log W₀) :=
          mul_le_mul_of_nonneg_left hΨ_W₀_ge2 (by positivity)
      _ ≤ C_K * (W₀ * Real.log (Real.log W₀) / Real.log W₀) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          dsimp only [C_K]; nlinarith
  · have hW_eq : W = logarithmicRadical x := max_eq_left hlarge.le
    have hW₀_eq : W₀ = logarithmicRadical x := max_eq_left (hWK_ge16.trans hlarge.le)
    rw [hW_eq, ← hW₀_eq] at hposLog
    refine hposLog.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    dsimp only [C_K]; nlinarith

/-! ## Section 3: `{0, 1, ∞}` Belyi–Mason–Stothers Cusp Rigidity and Cone-Avoiding Saddle-Point Barrier -/

/-- Projective preimage count contribution at `∞` in `{0, 1, ∞}` for a rational map `A / B`:
equals `0` when `deg A = deg B` and `lc A ≠ lc B` (`(A / B)(∞) ∉ {0, 1, ∞}`), and `1`
otherwise (`(A / B)(∞) ∈ {0, 1, ∞}`). -/
noncomputable def rationalMap3CuspInfHit {L : Type*} [Field L] (A B : L[X]) : ℕ :=
  if A.natDegree = B.natDegree ∧ A.leadingCoeff ≠ B.leadingCoeff then 0 else 1

private lemma wronskian_root_dvd {L : Type*} [Field L]
    (A B : L[X]) (r : L) :
    (X - C r) ^ (A.rootMultiplicity r - 1) ∣ (A * Polynomial.derivative B - Polynomial.derivative A * B) := by
  have h1 : (X - C r) ^ (A.rootMultiplicity r - 1) ∣ A :=
    dvd_trans (pow_dvd_pow _ (Nat.sub_le _ 1)) (Polynomial.pow_rootMultiplicity_dvd A r)
  have h2 : (X - C r) ^ (A.rootMultiplicity r - 1) ∣ Polynomial.derivative A := by
    by_cases hm : A.rootMultiplicity r = 0
    · simp [hm]
    · have hm1 : 1 ≤ A.rootMultiplicity r := Nat.pos_of_ne_zero hm
      have hdiv : (X - C r) ^ A.rootMultiplicity r ∣ A := Polynomial.pow_rootMultiplicity_dvd A r
      rcases hdiv with ⟨Q, hQ⟩
      have hder := congr_arg Polynomial.derivative hQ
      rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one] at hder
      have hpow : (X - C r) ^ A.rootMultiplicity r =
          (X - C r) ^ (A.rootMultiplicity r - 1) * (X - C r) := by
        rw [← pow_succ, Nat.sub_add_cancel hm1]
      rw [hpow] at hder
      refine ⟨Polynomial.C (A.rootMultiplicity r : L) * Q + (X - C r) * Polynomial.derivative Q, ?_⟩
      calc
        Polynomial.derivative A
            = Polynomial.C (A.rootMultiplicity r : L) * (X - C r) ^ (A.rootMultiplicity r - 1) * Q +
                (X - C r) ^ (A.rootMultiplicity r - 1) * (X - C r) * Polynomial.derivative Q := hder
        _ = (X - C r) ^ (A.rootMultiplicity r - 1) *
              (Polynomial.C (A.rootMultiplicity r : L) * Q + (X - C r) * Polynomial.derivative Q) := by
            rw [mul_add, ← mul_assoc, mul_comm ((X - C r) ^ (A.rootMultiplicity r - 1)) (Polynomial.C _),
              mul_assoc, mul_assoc]
  exact dvd_sub (dvd_mul_of_dvd_left h1 (Polynomial.derivative B)) (dvd_mul_of_dvd_left h2 B)

/-- **`{0, 1, ∞}` Belyi–Mason–Stothers Cusp Rigidity Theorem**:
Over any characteristic-zero algebraically closed field `L`, every non-constant coprime rational
map `φ = A / B` (`A ≠ 0`, `B ≠ 0`, `A ≠ B`, `IsCoprime A B`, `1 ≤ max A.natDegree B.natDegree`)
has at least `max A.natDegree B.natDegree + 2` distinct projective preimages in `φ⁻¹({0, 1, ∞})`:
`max A.natDegree B.natDegree + 2 ≤ (A.roots.toFinset ∪ B.roots.toFinset ∪ (A - B).roots.toFinset).card + rationalMap3CuspInfHit A B`.
In particular, any rational map preserving `{0, 1, ∞}` without introducing finite radical support
outside `{0, 1}` must be a degree-1 Möbius transformation. -/
theorem rational_map_3cusp_preimage_card_ge_deg_add_2
    {L : Type*} [Field L] [IsAlgClosed L] [CharZero L]
    {A B : L[X]} (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A ≠ B) (hcop : IsCoprime A B)
    (hdeg : 1 ≤ max A.natDegree B.natDegree) :
    max A.natDegree B.natDegree + 2 ≤
      (A.roots.toFinset ∪ B.roots.toFinset ∪ (A - B).roots.toFinset).card +
        rationalMap3CuspInfHit A B := by
  classical
  let D : L[X] := A - B
  have hC : D ≠ 0 := sub_ne_zero.mpr hAB
  let W : L[X] := A * Polynomial.derivative B - Polynomial.derivative A * B
  have hW_ne : W ≠ 0 := by
    intro hW0
    have hEq : A * Polynomial.derivative B = Polynomial.derivative A * B := sub_eq_zero.mp hW0
    rcases le_total A.natDegree B.natDegree with hAB_le | hBA_le
    · have hB_pos : 0 < B.natDegree := by omega
      have hB_dvd : B ∣ Polynomial.derivative B := by
        exact hcop.symm.dvd_of_dvd_mul_left ⟨Polynomial.derivative A, by rw [hEq]; ring⟩
      have hB_der_ne : Polynomial.derivative B ≠ 0 :=
        Polynomial.derivative_ne_zero.mpr (Nat.ne_of_gt hB_pos)
      have hle := Polynomial.natDegree_le_of_dvd hB_dvd hB_der_ne
      have hlt := Polynomial.natDegree_derivative_lt (Nat.ne_of_gt hB_pos)
      omega
    · have hA_pos : 0 < A.natDegree := by omega
      have hA_dvd : A ∣ Polynomial.derivative A := by
        exact hcop.dvd_of_dvd_mul_right ⟨Polynomial.derivative B, by rw [← hEq]⟩
      have hA_der_ne : Polynomial.derivative A ≠ 0 :=
        Polynomial.derivative_ne_zero.mpr (Nat.ne_of_gt hA_pos)
      have hle := Polynomial.natDegree_le_of_dvd hA_dvd hA_der_ne
      have hlt := Polynomial.natDegree_derivative_lt (Nat.ne_of_gt hA_pos)
      omega
  have hW_AC : W = -(A * Polynomial.derivative D - Polynomial.derivative A * D) := by
    dsimp only [W, D]
    rw [map_sub]
    ring
  have hW_BC : W = -(B * Polynomial.derivative D - Polynomial.derivative B * D) := by
    dsimp only [W, D]
    rw [map_sub]
    ring
  have hcop_AC : IsCoprime A D := by
    rcases hcop with ⟨u, v, huv⟩
    refine ⟨u + v, -v, ?_⟩
    dsimp only [D]
    linear_combination huv
  have hcop_BC : IsCoprime B D := by
    rcases hcop with ⟨u, v, huv⟩
    refine ⟨u + v, u, ?_⟩
    dsimp only [D]
    linear_combination huv
  -- Disjoint root sets among A, B, D
  have hdisj_AB : Disjoint A.roots.toFinset B.roots.toFinset := by
    rw [Finset.disjoint_left]
    intro r hrA hrB
    have hdA : X - C r ∣ A := Polynomial.dvd_iff_isRoot.mpr (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hrA))
    have hdB : X - C r ∣ B := Polynomial.dvd_iff_isRoot.mpr (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hrB))
    rcases hcop with ⟨u, v, huv⟩
    have hd1 : X - C r ∣ 1 := by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hdA _) (dvd_mul_of_dvd_right hdB _)
    exact Polynomial.not_isUnit_X_sub_C r (isUnit_of_dvd_one hd1)
  have hdisj_AC : Disjoint A.roots.toFinset D.roots.toFinset := by
    rw [Finset.disjoint_left]
    intro r hrA hrC
    have hdA : X - C r ∣ A := Polynomial.dvd_iff_isRoot.mpr (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hrA))
    have hdC : X - C r ∣ D := Polynomial.dvd_iff_isRoot.mpr (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hrC))
    rcases hcop_AC with ⟨u, v, huv⟩
    have hd1 : X - C r ∣ 1 := by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hdA _) (dvd_mul_of_dvd_right hdC _)
    exact Polynomial.not_isUnit_X_sub_C r (isUnit_of_dvd_one hd1)
  have hdisj_BC : Disjoint B.roots.toFinset D.roots.toFinset := by
    rw [Finset.disjoint_left]
    intro r hrB hrC
    have hdB : X - C r ∣ B := Polynomial.dvd_iff_isRoot.mpr (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hrB))
    have hdC : X - C r ∣ D := Polynomial.dvd_iff_isRoot.mpr (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hrC))
    rcases hcop_BC with ⟨u, v, huv⟩
    have hd1 : X - C r ∣ 1 := by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hdB _) (dvd_mul_of_dvd_right hdC _)
    exact Polynomial.not_isUnit_X_sub_C r (isUnit_of_dvd_one hd1)
  -- Divisibility of W by (X - C r)^(m - 1) across all roots of A, B, D
  have hcard_union :
      (A.roots.toFinset ∪ B.roots.toFinset ∪ D.roots.toFinset).card =
        A.roots.toFinset.card + B.roots.toFinset.card + D.roots.toFinset.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_AC, hdisj_BC⟩),
      Finset.card_union_of_disjoint hdisj_AB]
  let P_tot : L[X] :=
    (∏ r ∈ A.roots.toFinset, (X - C r) ^ (A.rootMultiplicity r - 1)) *
      (∏ r ∈ B.roots.toFinset, (X - C r) ^ (B.rootMultiplicity r - 1)) *
      (∏ r ∈ D.roots.toFinset, (X - C r) ^ (D.rootMultiplicity r - 1))
  have hdvd_A : (∏ r ∈ A.roots.toFinset, (X - C r) ^ (A.rootMultiplicity r - 1)) ∣ W := by
    refine Finset.prod_dvd_of_coprime
      (fun r₁ _ r₂ _ hne => (Polynomial.pairwise_coprime_X_sub_C (K := L) Function.injective_id hne).pow)
      (fun r _ => wronskian_root_dvd A B r)
  have hdvd_B : (∏ r ∈ B.roots.toFinset, (X - C r) ^ (B.rootMultiplicity r - 1)) ∣ W := by
    refine Finset.prod_dvd_of_coprime
      (fun r₁ _ r₂ _ hne => (Polynomial.pairwise_coprime_X_sub_C (K := L) Function.injective_id hne).pow) ?_
    intro r _
    have h := wronskian_root_dvd B A r
    have hW_BA : W = -(B * Polynomial.derivative A - Polynomial.derivative B * A) := by
      dsimp only [W]; ring
    rw [hW_BA]
    exact dvd_neg.mpr h
  have hdvd_C : (∏ r ∈ D.roots.toFinset, (X - C r) ^ (D.rootMultiplicity r - 1)) ∣ W := by
    refine Finset.prod_dvd_of_coprime
      (fun r₁ _ r₂ _ hne => (Polynomial.pairwise_coprime_X_sub_C (K := L) Function.injective_id hne).pow) ?_
    intro r _
    have h := wronskian_root_dvd D A r
    have hW_CA : W = D * Polynomial.derivative A - Polynomial.derivative D * A := by
      rw [hW_AC]; ring
    rw [hW_CA]
    exact h
  have hcop_prod_AB : IsCoprime
      (∏ r ∈ A.roots.toFinset, (X - C r) ^ (A.rootMultiplicity r - 1))
      (∏ r ∈ B.roots.toFinset, (X - C r) ^ (B.rootMultiplicity r - 1)) := by
    refine IsCoprime.prod_left fun rA hrA => IsCoprime.prod_right fun rB hrB => ?_
    exact (Polynomial.pairwise_coprime_X_sub_C (K := L) Function.injective_id
      (fun h => Finset.disjoint_left.mp hdisj_AB hrA (by subst h; exact hrB))).pow
  have hcop_prod_ABC : IsCoprime
      ((∏ r ∈ A.roots.toFinset, (X - C r) ^ (A.rootMultiplicity r - 1)) *
        (∏ r ∈ B.roots.toFinset, (X - C r) ^ (B.rootMultiplicity r - 1)))
      (∏ r ∈ D.roots.toFinset, (X - C r) ^ (D.rootMultiplicity r - 1)) := by
    refine IsCoprime.mul_left ?_ ?_
    · refine IsCoprime.prod_left fun rA hrA => IsCoprime.prod_right fun rC hrC => ?_
      exact (Polynomial.pairwise_coprime_X_sub_C (K := L) Function.injective_id
        (fun h => Finset.disjoint_left.mp hdisj_AC hrA (by subst h; exact hrC))).pow
    · refine IsCoprime.prod_left fun rB hrB => IsCoprime.prod_right fun rC hrC => ?_
      exact (Polynomial.pairwise_coprime_X_sub_C (K := L) Function.injective_id
        (fun h => Finset.disjoint_left.mp hdisj_BC hrB (by subst h; exact hrC))).pow
  have hP_dvd_W : P_tot ∣ W :=
    hcop_prod_ABC.mul_dvd (hcop_prod_AB.mul_dvd hdvd_A hdvd_B) hdvd_C
  have hdeg_P_le_W : P_tot.natDegree ≤ W.natDegree := Polynomial.natDegree_le_of_dvd hP_dvd_W hW_ne
  -- Compute P_tot.natDegree = (deg A - #S_A) + (deg B - #S_B) + (deg D - #S_D)
  have hdeg_part : ∀ (Q : L[X]), Q ≠ 0 →
      (∏ r ∈ Q.roots.toFinset, (X - C r) ^ (Q.rootMultiplicity r - 1)).natDegree =
        Q.natDegree - Q.roots.toFinset.card ∧
      Q.roots.toFinset.card ≤ Q.natDegree := by
    intro Q hQ
    have hprod_deg :
        (∏ r ∈ Q.roots.toFinset, (X - C r) ^ (Q.rootMultiplicity r - 1)).natDegree =
          ∑ r ∈ Q.roots.toFinset, (Q.rootMultiplicity r - 1) := by
      rw [Polynomial.natDegree_prod _ _ (fun r _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero r))]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    have hsplits : Q.Splits := IsAlgClosed.splits Q
    have hdeg_eq : Q.natDegree = ∑ r ∈ Q.roots.toFinset, Q.rootMultiplicity r := by
      rw [hsplits.natDegree_eq_card_roots, ← Multiset.toFinset_sum_count_eq Q.roots]
      exact Finset.sum_congr rfl fun r _ => Polynomial.count_roots Q
    have h1 : ∀ r ∈ Q.roots.toFinset, 1 ≤ Q.rootMultiplicity r := fun r hr =>
      (Polynomial.rootMultiplicity_pos hQ).mpr (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hr))
    have hsum_ge : Q.roots.toFinset.card ≤ ∑ r ∈ Q.roots.toFinset, Q.rootMultiplicity r := by
      calc
        Q.roots.toFinset.card = ∑ _r ∈ Q.roots.toFinset, 1 := by simp
        _ ≤ ∑ r ∈ Q.roots.toFinset, Q.rootMultiplicity r := Finset.sum_le_sum h1
    have hadd :
        (∑ r ∈ Q.roots.toFinset, (Q.rootMultiplicity r - 1)) + Q.roots.toFinset.card =
          ∑ r ∈ Q.roots.toFinset, Q.rootMultiplicity r := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r hr => Nat.sub_add_cancel (h1 r hr)
    refine ⟨?_, hdeg_eq ▸ hsum_ge⟩
    omega
  have hP_deg :
      P_tot.natDegree =
        (A.natDegree - A.roots.toFinset.card) +
          (B.natDegree - B.roots.toFinset.card) +
          (D.natDegree - D.roots.toFinset.card) := by
    have hne_A : (∏ r ∈ A.roots.toFinset, (X - C r) ^ (A.rootMultiplicity r - 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero r)
    have hne_B : (∏ r ∈ B.roots.toFinset, (X - C r) ^ (B.rootMultiplicity r - 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero r)
    have hne_C : (∏ r ∈ D.roots.toFinset, (X - C r) ^ (D.rootMultiplicity r - 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero r)
    dsimp only [P_tot]
    rw [Polynomial.natDegree_mul (mul_ne_zero hne_A hne_B) hne_C,
      Polynomial.natDegree_mul hne_A hne_B,
      (hdeg_part A hA).1, (hdeg_part B hB).1, (hdeg_part D hC).1]
  have hSA := (hdeg_part A hA).2
  have hSB := (hdeg_part B hB).2
  have hSC := (hdeg_part D hC).2
  -- Case split on whether φ(∞) ∉ {0, 1, ∞} (deg A = deg B and lc A ≠ lc B)
  by_cases hinf : A.natDegree = B.natDegree ∧ A.leadingCoeff ≠ B.leadingCoeff
  · have hinf_zero : rationalMap3CuspInfHit A B = 0 := by simp [rationalMap3CuspInfHit, hinf]
    have hA_pos : 1 ≤ A.natDegree := by omega
    have hC_deg : D.natDegree = A.natDegree := by
      have hcoeff_ne : D.coeff A.natDegree ≠ 0 := by
        dsimp only [D]
        rw [Polynomial.coeff_sub, Polynomial.coeff_natDegree, hinf.1, Polynomial.coeff_natDegree]
        exact sub_ne_zero.mpr hinf.2
      exact le_antisymm
        ((Polynomial.natDegree_sub_le A B).trans (max_le le_rfl (le_of_eq hinf.1.symm)))
        (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)
    -- Let's bound W.natDegree ≤ 2 * A.natDegree - 2 since leading terms cancel!
    have hW_deg_le : W.natDegree ≤ A.natDegree + B.natDegree - 2 := by
      have hdeg_le1 : (A * Polynomial.derivative B).natDegree ≤ A.natDegree + (B.natDegree - 1) :=
        (Polynomial.natDegree_mul_le).trans (add_le_add le_rfl (Polynomial.natDegree_derivative_le B))
      have hdeg_le2 : (Polynomial.derivative A * B).natDegree ≤ (A.natDegree - 1) + B.natDegree :=
        (Polynomial.natDegree_mul_le).trans (add_le_add (Polynomial.natDegree_derivative_le A) le_rfl)
      have hW_le_top : W.natDegree ≤ A.natDegree + B.natDegree - 1 := by
        dsimp only [W]
        exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) (by omega))
      have hcoeff_mul_top : ∀ (P Q : L[X]) (m n : ℕ), P.natDegree ≤ m → Q.natDegree ≤ n →
          (P * Q).coeff (m + n) = P.coeff m * Q.coeff n := by
        intro P Q m n hPm hQn
        rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, n)]
        · intro x hx hne
          rw [Finset.mem_antidiagonal] at hx
          by_cases h1 : m < x.1
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPm h1), zero_mul]
          · have h2 : n < x.2 := by
              by_contra hle
              exact hne (Prod.ext (by omega) (by omega))
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQn h2), mul_zero]
        · intro hm_not
          exfalso; exact hm_not (Finset.mem_antidiagonal.mpr rfl)
      have hcoeff_zero : W.coeff (A.natDegree + B.natDegree - 1) = 0 := by
        dsimp only [W]
        rw [Polynomial.coeff_sub]
        have heq1 : A.natDegree + B.natDegree - 1 = A.natDegree + (B.natDegree - 1) := by omega
        have heq2 : A.natDegree + B.natDegree - 1 = (A.natDegree - 1) + B.natDegree := by omega
        have hc1 : (A * Polynomial.derivative B).coeff (A.natDegree + (B.natDegree - 1)) =
            A.leadingCoeff * ((B.natDegree : L) * B.leadingCoeff) := by
          rw [hcoeff_mul_top A (Polynomial.derivative B) A.natDegree (B.natDegree - 1)
            le_rfl (Polynomial.natDegree_derivative_le B)]
          congr 1
          rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ B.natDegree),
            ← Polynomial.leadingCoeff, ← Nat.cast_add_one,
            Nat.sub_add_cancel (by omega : 1 ≤ B.natDegree), mul_comm]
        have hc2 : (Polynomial.derivative A * B).coeff ((A.natDegree - 1) + B.natDegree) =
            ((A.natDegree : L) * A.leadingCoeff) * B.leadingCoeff := by
          rw [hcoeff_mul_top (Polynomial.derivative A) B (A.natDegree - 1) B.natDegree
            (Polynomial.natDegree_derivative_le A) le_rfl]
          congr 1
          rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hA_pos, ← Polynomial.leadingCoeff,
            ← Nat.cast_add_one, Nat.sub_add_cancel hA_pos, mul_comm]
        rw [heq1, hc1, ← heq1, heq2, hc2, hinf.1]
        ring
      by_cases htop : W.natDegree = A.natDegree + B.natDegree - 1
      · exfalso
        have hlc : W.leadingCoeff = 0 := by
          rw [Polynomial.leadingCoeff, htop]; exact hcoeff_zero
        exact hW_ne (Polynomial.leadingCoeff_eq_zero.mp hlc)
      · omega
    rw [hinf_zero, add_zero, hcard_union]
    omega
  · have hinf_one : rationalMap3CuspInfHit A B = 1 := by simp [rationalMap3CuspInfHit, hinf]
    rw [hinf_one, hcard_union]
    have hD_deg_if : A.natDegree ≠ B.natDegree → D.natDegree = max A.natDegree B.natDegree := by
      intro hne
      dsimp only [D]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [max_eq_right hlt.le, Polynomial.natDegree_sub_eq_right_of_natDegree_lt hlt]
      · rw [max_eq_left hgt.le, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hgt]
    have hmul_der_le : ∀ (P Q : L[X]),
        (P * Polynomial.derivative Q).natDegree ≤ P.natDegree + Q.natDegree - 1 := by
      intro P Q
      by_cases hQ0 : Q.natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hQ0, Polynomial.derivative_C, mul_zero,
          Polynomial.natDegree_zero]
        exact Nat.zero_le _
      · exact (Polynomial.natDegree_mul_le).trans
          (by have := Polynomial.natDegree_derivative_le Q; omega)
    have hW_deg_le : W.natDegree ≤ min A.natDegree B.natDegree + D.natDegree - 1 := by
      rcases le_total A.natDegree B.natDegree with hle | hle
      · rw [min_eq_left hle, hW_AC, Polynomial.natDegree_neg]
        have h1 := hmul_der_le A D
        have h2 : (Polynomial.derivative A * D).natDegree ≤ A.natDegree + D.natDegree - 1 := by
          rw [mul_comm]; exact hmul_der_le D A |>.trans_eq (by omega)
        exact (Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)
      · rw [min_eq_right hle, hW_BC, Polynomial.natDegree_neg]
        have h1 := hmul_der_le B D
        have h2 : (Polynomial.derivative B * D).natDegree ≤ B.natDegree + D.natDegree - 1 := by
          rw [mul_comm]; exact hmul_der_le D B |>.trans_eq (by omega)
        exact (Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)
    by_cases hne_deg : A.natDegree ≠ B.natDegree
    · have hD_eq := hD_deg_if hne_deg
      rcases le_total A.natDegree B.natDegree with hle | hle <;> omega
    · push Not at hne_deg
      have hmin_eq : min A.natDegree B.natDegree = A.natDegree := by omega
      have hmax_eq : max A.natDegree B.natDegree = A.natDegree := by omega
      omega

/-- **Inversion-Pair Finite-Place Proximity Equivalence (`z ↔ z⁻¹`)**:
For every non-archimedean place `v` of `K` and every `z ∈ K`, the finite-place proximity
condition `v z = 1 ∧ v (z - 1) < 1` is invariant under `z ↦ z⁻¹`, collapsing inversion pairs in
`S₃` to `k = 3` disjoint finite-place cusp regimes. -/
theorem finitePlace_inv_proximity_iff {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) (z : K) :
    (v z = 1 ∧ v (z - 1) < 1) ↔ (v (z⁻¹) = 1 ∧ v (z⁻¹ - 1) < 1) := by
  have hfwd : ∀ w : K, v w = 1 ∧ v (w - 1) < 1 → v (w⁻¹) = 1 ∧ v (w⁻¹ - 1) < 1 := by
    intro w ⟨hw1, hwsub⟩
    have hw0 : w ≠ 0 := by intro h0; rw [h0, map_zero] at hw1; norm_num at hw1
    have hwinv : v (w⁻¹) = 1 := by rw [map_inv₀, hw1, inv_one]
    have hsub : w⁻¹ - 1 = -(w - 1) * w⁻¹ := by field_simp [hw0]; ring
    refine ⟨hwinv, ?_⟩
    have hv_neg1 : v (-1) = 1 := by
      have hsq : v (-1) * v (-1) = 1 := by rw [← map_mul, neg_mul_neg, one_mul, map_one]
      have hnn : 0 ≤ v (-1) := by positivity
      nlinarith
    have hsub' : w⁻¹ - 1 = (-1) * (w - 1) * w⁻¹ := by rw [hsub]; ring
    rw [hsub', map_mul, map_mul, hv_neg1, one_mul, hwinv, mul_one]
    exact hwsub
  exact ⟨hfwd z, fun h => by simpa [inv_inv] using hfwd (z⁻¹) h⟩

/-- **Cone-Avoiding Shifted Casoratian Saddle-Point Obstruction**:
Even after eliminating all Hasse–Schmidt Taylor-cone row overhead in favor of a single
`k`-independent shared `AIndex m q` polynomial base block of weight `(m + 1) * 2 ^ m + k`,
any shifted Casoratian balance inequality
`α * W ≤ t + G_net` and `t / (m + 1) + c₀ * ((m + 1) * 2 ^ m + k) ≤ κ * G_net`
(`16 ≤ W`, `1 ≤ m`, `1 ≤ k`, `0 < α`, `0 < c₀`, `0 < κ`, `0 ≤ t`, `0 ≤ G_net`)
forces `min (α / (2 * κ + 1)) (c₀ / κ) * (W / Real.log W) ≤ G_net`. -/
theorem cone_avoiding_casoratian_saddle_point_barrier
    {α c₀ κ W t G_net : ℝ} {m k : ℕ}
    (_hα : 0 < α) (hc₀ : 0 < c₀) (hκ : 0 < κ)
    (hW : 16 ≤ W) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (ht : 0 ≤ t) (hG : 0 ≤ G_net)
    (hW_tot : α * W ≤ t + G_net)
    (hbal : t / ((m : ℝ) + 1) + c₀ * (((m : ℝ) + 1) * (2 : ℝ) ^ m + (k : ℝ)) ≤ κ * G_net) :
    min (α / (2 * κ + 1)) (c₀ / κ) * (W / Real.log W) ≤ G_net := by
  have hW_pos : 0 < W := by linarith
  have h2_gt_exp : Real.exp (1 / 2 : ℝ) < 2 := by
    have hlt := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
    have h_inv : (1 / 2 : ℝ) < (Real.exp (1 / 2 : ℝ))⁻¹ := by
      calc (1 / 2 : ℝ) = -1 / 2 + 1 := by norm_num
        _ < Real.exp (-1 / 2 : ℝ) := hlt
        _ = (Real.exp (1 / 2 : ℝ))⁻¹ := by rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg]
    calc Real.exp (1 / 2 : ℝ) = ((Real.exp (1 / 2 : ℝ))⁻¹)⁻¹ := (inv_inv _).symm
      _ < (1 / 2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) h_inv
      _ = 2 := by norm_num
  have hlogW_gt2 : 2 < Real.log W := by
    rw [Real.lt_log_iff_exp_lt hW_pos]
    have h1 : Real.exp 1 < 4 := by
      have hsq : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 : ℝ)]
  have hlogW_pos : 0 < Real.log W := by linarith
  by_cases hm_le : (m : ℝ) + 1 ≤ 2 * Real.log W
  · have hc₀_pos_term : 0 ≤ c₀ * (((m : ℝ) + 1) * (2 : ℝ) ^ m + (k : ℝ)) := by positivity
    have ht_div : t / ((m : ℝ) + 1) ≤ κ * G_net := by linarith
    have ht_le : t ≤ κ * ((m : ℝ) + 1) * G_net := by
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have := (div_le_iff₀ hm1_pos).mp ht_div
      linarith
    have ht_le_log : t ≤ 2 * κ * Real.log W * G_net := by
      have := mul_le_mul_of_nonneg_left hm_le (mul_nonneg hκ.le hG)
      linarith
    have hsum_le : α * W ≤ (2 * κ + 1) * Real.log W * G_net := by
      have hG_le : G_net ≤ Real.log W * G_net :=
        le_mul_of_one_le_left hG (by linarith)
      linarith
    have hG_lb : α / (2 * κ + 1) * (W / Real.log W) ≤ G_net := by
      rw [div_mul_div_comm, div_le_iff₀ (mul_pos (by linarith) hlogW_pos)]
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (div_nonneg hW_pos.le hlogW_pos.le))
      hG_lb
  · have hm1_gt : 2 * Real.log W < (m : ℝ) + 1 := not_le.mp hm_le
    have hm_ge_log : 2 * Real.log W - 1 ≤ (m : ℝ) := by linarith
    have h2m_ge : W / 2 ≤ (2 : ℝ) ^ m := by
      have hexp_ge : Real.exp (Real.log W - 1 / 2) ≤ (2 : ℝ) ^ m := by
        have h1 : Real.exp (Real.log W - 1 / 2) ≤ Real.exp ((1 / 2 : ℝ) * (m : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp ((1 / 2 : ℝ) * (m : ℝ)) = (Real.exp (1 / 2 : ℝ)) ^ m := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        have h3 : (Real.exp (1 / 2 : ℝ)) ^ m ≤ (2 : ℝ) ^ m :=
          pow_le_pow_left₀ (Real.exp_pos _).le h2_gt_exp.le m
        exact h1.trans (h2 ▸ h3)
      have hW_half : W / 2 ≤ Real.exp (Real.log W - 1 / 2) := by
        rw [Real.exp_sub, Real.exp_log hW_pos]
        exact div_le_div_of_nonneg_left hW_pos.le (Real.exp_pos _) h2_gt_exp.le
      exact hW_half.trans hexp_ge
    have hprod_ge : W * Real.log W ≤ ((m : ℝ) + 1) * (2 : ℝ) ^ m := by
      have := mul_le_mul hm1_gt.le h2m_ge (by positivity) (by positivity)
      linarith
    have hdiv_le_mul : W / Real.log W ≤ W * Real.log W := by
      rw [div_le_iff₀ hlogW_pos]
      have : 1 ≤ Real.log W * Real.log W := by nlinarith
      nlinarith
    have hbal_c0 : c₀ * (W / Real.log W) ≤ κ * G_net := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have ht_nn : 0 ≤ t / ((m : ℝ) + 1) := div_nonneg ht (by positivity)
      have h1 : W / Real.log W ≤ ((m : ℝ) + 1) * (2 : ℝ) ^ m + (k : ℝ) := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h1 hc₀.le]
    have hG_lb : (c₀ / κ) * (W / Real.log W) ≤ G_net := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hκ]
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (div_nonneg hW_pos.le hlogW_pos.le))
      hG_lb

end TruthMines.AdelicCasoratianAndUniformAbc
