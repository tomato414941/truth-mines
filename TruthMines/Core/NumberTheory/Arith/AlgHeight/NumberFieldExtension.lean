module

public import TruthMines.Core.NumberTheory.NumberFieldHeightsAndSUnits
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Scalar extension of number-field Weil heights

The logarithmic height defined by the relative place normalization scales
exactly by the degree of the extension. This is the existing real and
finite place comparison used for number-field elliptic heights.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.NumberTheory.Arith

open NumberField
open scoped Classical

/-- Rewriting weighted sums over `InfinitePlace F` as unweighted sums over complex embeddings
`φ : F →+* ℂ`. -/
theorem sum_infinitePlace_mult_mul_eq_sum_embeddings
    {F : Type*} [Field F] [NumberField F] (g : ℝ → ℝ) (x : F) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * g (w x) = ∑ φ : F →+* ℂ, g ‖φ x‖ := by
  rw [← Finset.univ.sum_fiberwise (fun φ : F →+* ℂ ↦ InfinitePlace.mk φ)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hcongr :
      ∑ φ ∈ Finset.univ.filter (fun φ : F →+* ℂ ↦ InfinitePlace.mk φ = w), g ‖φ x‖ =
        ∑ _φ ∈ Finset.univ.filter (fun φ : F →+* ℂ ↦ InfinitePlace.mk φ = w), g (w x) := by
    refine Finset.sum_congr rfl fun φ hφ ↦ ?_
    have hw : InfinitePlace.mk φ = w := (Finset.mem_filter.mp hφ).2
    rw [← hw, InfinitePlace.apply]
  rw [hcongr, Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]

private theorem sum_embeddings_algebraMap_eq_finrank_mul
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (g : ℝ → ℝ) (x : K) :
    ∑ φ : L →+* ℂ, g ‖φ (algebraMap K L x)‖ =
      (Module.finrank K L : ℝ) * ∑ τ : K →+* ℂ, g ‖τ x‖ := by
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  rw [← Finset.univ.sum_fiberwise (fun φ : L →+* ℂ ↦ φ.comp (algebraMap K L)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hval :
      ∑ φ ∈ Finset.univ.filter (fun φ : L →+* ℂ ↦ φ.comp (algebraMap K L) = τ),
          g ‖φ (algebraMap K L x)‖ =
        ∑ _φ ∈ Finset.univ.filter (fun φ : L →+* ℂ ↦ φ.comp (algebraMap K L) = τ),
          g ‖τ x‖ := by
    refine Finset.sum_congr rfl fun φ hφ ↦ ?_
    have hτ : φ.comp (algebraMap K L) = τ := (Finset.mem_filter.mp hφ).2
    have hx : φ (algebraMap K L x) = τ x := RingHom.congr_fun hτ x
    rw [hx]
  rw [hval, Finset.sum_const, nsmul_eq_mul]
  congr 1
  let _ : Algebra K ℂ := τ.toAlgebra
  have halg : algebraMap K ℂ = τ := rfl
  let e : (L →ₐ[K] ℂ) ≃ {φ : L →+* ℂ // φ.comp (algebraMap K L) = τ} :=
    { toFun := fun ψ ↦ ⟨ψ.toRingHom, RingHom.ext fun k ↦ (ψ.commutes k).trans (by rw [halg])⟩
      invFun := fun φ ↦
        { φ.1 with
          commutes' := fun k ↦ (RingHom.congr_fun φ.2 k).trans (by rw [halg]) }
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  have hcard :
      (Finset.univ.filter (fun φ : L →+* ℂ ↦ φ.comp (algebraMap K L) = τ)).card =
        Module.finrank K L := by
    rw [← Fintype.card_subtype, ← Fintype.card_congr e, AlgHom.card K L ℂ]
  exact_mod_cast hcard

private theorem ringOfIntegers_algebraMap_injective
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] :
    Function.Injective (algebraMap (𝓞 K) (𝓞 L)) := by
  intro a b hab
  have hsub : algebraMap (𝓞 K) (𝓞 L) (a - b) = 0 := by rw [map_sub, hab, sub_self]
  have hmem : a - b ∈ RingHom.ker (algebraMap (𝓞 K) (𝓞 L)) := RingHom.mem_ker.mpr hsub
  rw [NumberField.RingOfIntegers.ker_algebraMap_eq_bot (K := K) (L := L)] at hmem
  exact sub_eq_zero.mp hmem

private theorem ringOfIntegers_module_flat
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] :
    Module.Flat (𝓞 K) (𝓞 L) := by
  rw [IsDedekindDomain.flat_iff_torsion_eq_bot, eq_bot_iff]
  rintro y ⟨⟨r, hr⟩, hry⟩
  change (r : 𝓞 K) • y = 0 at hry
  have hr_ne : r ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hr
  have hmap_ne : algebraMap (𝓞 K) (𝓞 L) r ≠ 0 :=
    fun h0 ↦ hr_ne (ringOfIntegers_algebraMap_injective K L
      (h0.trans (map_zero (algebraMap (𝓞 K) (𝓞 L))).symm))
  rw [Algebra.smul_def] at hry
  exact (mul_eq_zero.mp hry).resolve_left hmap_ne

private theorem sum_finitePlace_posLog_algebraMap_eq_int_finrank_mul
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (x : K) :
    (∑ᶠ w : FinitePlace L, Real.posLog (w (algebraMap K L x))) =
      (Module.finrank (𝓞 K) (𝓞 L) : ℝ) * (∑ᶠ v : FinitePlace K, Real.posLog (v x)) := by
  by_cases hx : x = 0
  · subst hx
    have h0L : (∑ᶠ w : FinitePlace L, Real.posLog (w (algebraMap K L (0 : K)))) = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun w ↦ ?_
      simp
    have h0K : (∑ᶠ v : FinitePlace K, Real.posLog (v (0 : K))) = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun v ↦ ?_
      simp
    rw [h0L, h0K, mul_zero]
  · have hxL : algebraMap K L x ≠ 0 := (map_ne_zero (algebraMap K L)).mpr hx
    have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
    have : Module.Finite (𝓞 K) (𝓞 L) := Module.IsNoetherian.finite (𝓞 K) (𝓞 L)
    have : Module.Flat (𝓞 K) (𝓞 L) := ringOfIntegers_module_flat K L
    have hsuppK : (fun v : FinitePlace K ↦ Real.posLog (v x)).HasFiniteSupport := by
      refine (FinitePlace.hasFiniteMulSupport hx).subset fun v hv ↦ ?_
      rw [Function.mem_support] at hv
      rw [Function.mem_mulSupport]
      intro h1; apply hv; rw [h1, Real.posLog_one]
    let S_K : Finset (FinitePlace K) := hsuppK.toFinset
    let S_L : Finset (FinitePlace L) := TruthMines.Core.liftFinitePlaceSet L S_K
    have hsumK : (∑ᶠ v : FinitePlace K, Real.posLog (v x)) =
        ∑ v ∈ S_K, Real.posLog (v x) := by
      refine finsum_eq_sum_of_support_subset _ fun v hv ↦ ?_
      exact Finset.mem_coe.mpr (hsuppK.mem_toFinset.mpr hv)
    have hsumL : (∑ᶠ w : FinitePlace L, Real.posLog (w (algebraMap K L x))) =
        ∑ w ∈ S_L, Real.posLog (w (algebraMap K L x)) := by
      refine finsum_eq_sum_of_support_subset _ fun w hw ↦ ?_
      rw [Finset.mem_coe, TruthMines.Core.mem_liftFinitePlaceSet_iff]
      rw [Function.mem_support, TruthMines.Core.finitePlace_algebraMap_eq_pow_restrict] at hw
      refine hsuppK.mem_toFinset.mpr ?_
      rw [Function.mem_support]
      intro hv0
      apply hw
      have hle1 : TruthMines.Core.restrictFinitePlace K w x ≤ 1 := by
        rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg _ _)] at hv0
        exact hv0
      rw [Real.posLog_eq_zero_iff, abs_of_nonneg (pow_nonneg (apply_nonneg _ _) _)]
      exact pow_le_one₀ (apply_nonneg _ _) hle1
    rw [hsumL, hsumK, Finset.mul_sum]
    have hfib : S_L.sum (fun w ↦ Real.posLog (w (algebraMap K L x))) =
        ∑ v ∈ S_K, ∑ w ∈ S_L.filter (fun w ↦ TruthMines.Core.restrictFinitePlace K w = v),
          Real.posLog (w (algebraMap K L x)) := by
      refine (Finset.sum_fiberwise_of_maps_to (fun w hw ↦ ?_) _).symm
      exact (TruthMines.Core.mem_liftFinitePlaceSet_iff S_K w).mp hw
    rw [hfib]
    refine Finset.sum_congr rfl fun v hvS ↦ ?_
    let p : Ideal (𝓞 K) := v.maximalIdeal.asIdeal
    have : p.IsPrime := v.maximalIdeal.isPrime
    have hp_ne : p ≠ ⊥ := v.maximalIdeal.ne_bot
    have hQ_ne_bot : ∀ Q : p.primesOver (𝓞 L), Q.1 ≠ ⊥ := by
      intro Q hbot
      have hover : Q.1.under (𝓞 K) = p := Q.2.2.over.symm
      rw [hbot] at hover
      apply hp_ne
      rw [← hover]
      exact Ideal.comap_bot_of_injective (algebraMap (𝓞 K) (𝓞 L))
        (ringOfIntegers_algebraMap_injective K L)
    let ψ : p.primesOver (𝓞 L) → FinitePlace L :=
      fun Q ↦ FinitePlace.equivHeightOneSpectrum.symm ⟨Q.1, Q.2.1, hQ_ne_bot Q⟩
    have hψ_inj : Function.Injective ψ := by
      intro Q₁ Q₂ h
      have h' := FinitePlace.equivHeightOneSpectrum.symm.injective h
      exact Subtype.ext (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal h')
    have hψ_restrict : ∀ Q : p.primesOver (𝓞 L),
        TruthMines.Core.restrictFinitePlace K (ψ Q) = v := by
      intro Q
      dsimp [TruthMines.Core.restrictFinitePlace, ψ]
      have hmax : (FinitePlace.equivHeightOneSpectrum.symm
          ⟨Q.1, Q.2.1, hQ_ne_bot Q⟩).maximalIdeal = ⟨Q.1, Q.2.1, hQ_ne_bot Q⟩ :=
        FinitePlace.equivHeightOneSpectrum.apply_symm_apply _
      have hover : Q.1.under (𝓞 K) = v.maximalIdeal.asIdeal := Q.2.2.over.symm
      have hspec :
          (⟨(FinitePlace.equivHeightOneSpectrum.symm
              ⟨Q.1, Q.2.1, hQ_ne_bot Q⟩).maximalIdeal.asIdeal.under (𝓞 K),
            Ideal.comap_isPrime (algebraMap (𝓞 K) (𝓞 L)) _,
            Ideal.under_ne_bot (𝓞 K)
              (FinitePlace.equivHeightOneSpectrum.symm ⟨Q.1, Q.2.1, hQ_ne_bot Q⟩).maximalIdeal.ne_bot⟩ :
              IsDedekindDomain.HeightOneSpectrum (𝓞 K)) =
          v.maximalIdeal := by
        ext1
        change (FinitePlace.equivHeightOneSpectrum.symm
          ⟨Q.1, Q.2.1, hQ_ne_bot Q⟩).maximalIdeal.asIdeal.under (𝓞 K) = v.maximalIdeal.asIdeal
        rw [hmax]
        exact hover
      rw [hspec]
      exact FinitePlace.equivHeightOneSpectrum.symm_apply_apply v
    have hfilter_eq :
        S_L.filter (fun w ↦ TruthMines.Core.restrictFinitePlace K w = v) =
          (Finset.univ : Finset (p.primesOver (𝓞 L))).image ψ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, hres⟩
        have hover : w.maximalIdeal.asIdeal.under (𝓞 K) = p := by
          have hv_eq : FinitePlace.equivHeightOneSpectrum
              (TruthMines.Core.restrictFinitePlace K w) = v.maximalIdeal :=
            congrArg FinitePlace.equivHeightOneSpectrum hres
          dsimp [TruthMines.Core.restrictFinitePlace] at hv_eq
          rw [FinitePlace.equivHeightOneSpectrum.apply_symm_apply] at hv_eq
          exact congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hv_eq
        let Q : p.primesOver (𝓞 L) :=
          ⟨w.maximalIdeal.asIdeal, ⟨w.maximalIdeal.isPrime, ⟨hover.symm⟩⟩⟩
        refine ⟨Q, ?_⟩
        dsimp [ψ, Q]
        have hspec : (⟨w.maximalIdeal.asIdeal, w.maximalIdeal.isPrime, hQ_ne_bot Q⟩ :
            IsDedekindDomain.HeightOneSpectrum (𝓞 L)) = w.maximalIdeal := by
          ext1; rfl
        rw [hspec]
        exact FinitePlace.equivHeightOneSpectrum.symm_apply_apply w
      · rintro ⟨Q, rfl⟩
        refine ⟨?_, hψ_restrict Q⟩
        rw [TruthMines.Core.mem_liftFinitePlaceSet_iff, hψ_restrict Q]
        exact hvS
    rw [hfilter_eq, Finset.sum_image (fun Q₁ _ Q₂ _ h ↦ hψ_inj h)]
    have hterm : ∀ Q : p.primesOver (𝓞 L),
        Real.posLog (ψ Q (algebraMap K L x)) =
          ((Q.1.ramificationIdx (𝓞 K) * Q.1.inertiaDeg (𝓞 K) : ℕ) : ℝ) * Real.posLog (v x) := by
      intro Q
      rw [TruthMines.Core.finitePlace_algebraMap_eq_pow_restrict, hψ_restrict Q]
      have hmax : (ψ Q).maximalIdeal.asIdeal = Q.1 := by
        dsimp [ψ]
        exact congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal
          (FinitePlace.equivHeightOneSpectrum.apply_symm_apply ⟨Q.1, Q.2.1, hQ_ne_bot Q⟩)
      rw [hmax]
      have hvx_pos : 0 < v x := lt_of_le_of_ne (apply_nonneg v x)
        (Ne.symm ((map_ne_zero v).mpr hx))
      simp only [Real.posLog_def, Pi.sup_apply, Pi.zero_apply, Real.log_pow]
      by_cases hv1 : 1 ≤ v x
      · have hlog_nn : 0 ≤ Real.log (v x) := Real.log_nonneg hv1
        rw [max_eq_right hlog_nn,
          max_eq_right (mul_nonneg (Nat.cast_nonneg _) hlog_nn)]
      · push Not at hv1
        have hlog_le : Real.log (v x) ≤ 0 := Real.log_nonpos hvx_pos.le hv1.le
        rw [max_eq_left hlog_le,
          max_eq_left (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hlog_le), mul_zero]
    simp_rw [hterm]
    rw [← Finset.sum_mul]
    congr 1
    exact_mod_cast Ideal.sum_ramification_inertia_eq_finrank p (𝓞 L)

private theorem logHeight₁_two_eq_finrank_mul_log_two
    (F : Type*) [Field F] [NumberField F] :
    Height.logHeight₁ (2 : F) = (Module.finrank ℚ F : ℝ) * Real.log 2 ∧
      (∑ᶠ v : FinitePlace F, Real.posLog (v ((2 : F)⁻¹))) =
        (Module.finrank ℚ F : ℝ) * Real.log 2 := by
  have hfin2 : (∑ᶠ v : FinitePlace F, Real.posLog (v (2 : F))) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun v ↦ ?_
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg v _)]
    have h11 : (2 : F) = (1 : F) + 1 := one_add_one_eq_two.symm
    rw [h11]
    exact (FinitePlace.add_le v 1 1).trans (by simp)
  have harch2 : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (2 : F)) =
      (Module.finrank ℚ F : ℝ) * Real.log 2 := by
    rw [sum_infinitePlace_mult_mul_eq_sum_embeddings Real.posLog (2 : F)]
    have hval : ∀ φ : F →+* ℂ, Real.posLog ‖φ (2 : F)‖ = Real.log 2 := by
      intro φ
      rw [map_ofNat, Complex.norm_ofNat, Real.posLog_eq_log (by norm_num)]
    simp_rw [hval]
    rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card F ℂ, nsmul_eq_mul]
  have h2 : Height.logHeight₁ (2 : F) = (Module.finrank ℚ F : ℝ) * Real.log 2 := by
    rw [NumberField.logHeight₁_eq (2 : F), harch2, hfin2, add_zero]
  refine ⟨h2, ?_⟩
  have hinv_eq : Height.logHeight₁ ((2 : F)⁻¹) = (Module.finrank ℚ F : ℝ) * Real.log 2 := by
    rw [Height.logHeight₁_inv, h2]
  have harch_inv : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w ((2 : F)⁻¹)) = 0 := by
    rw [sum_infinitePlace_mult_mul_eq_sum_embeddings Real.posLog ((2 : F)⁻¹)]
    refine Finset.sum_eq_zero fun φ _ ↦ ?_
    rw [map_inv₀, map_ofNat, norm_inv, Complex.norm_ofNat,
      Real.posLog_eq_zero_iff]
    norm_num
  rw [NumberField.logHeight₁_eq ((2 : F)⁻¹), harch_inv, zero_add] at hinv_eq
  exact hinv_eq

private theorem finrank_ringOfIntegers_eq_finrank
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] :
    Module.finrank (𝓞 K) (𝓞 L) = Module.finrank K L := by
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have h1 := sum_finitePlace_posLog_algebraMap_eq_int_finrank_mul (L := L) ((2 : K)⁻¹)
  have hmap : algebraMap K L ((2 : K)⁻¹) = (2 : L)⁻¹ := by
    simp only [map_inv₀, map_ofNat]
  rw [hmap, (logHeight₁_two_eq_finrank_mul_log_two L).2,
    (logHeight₁_two_eq_finrank_mul_log_two K).2] at h1
  have htower : (Module.finrank ℚ L : ℝ) =
      (Module.finrank K L : ℝ) * (Module.finrank ℚ K : ℝ) := by
    rw [mul_comm]; exact_mod_cast (Module.finrank_mul_finrank ℚ K L).symm
  rw [htower] at h1
  have hpos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) * Real.log 2 :=
    mul_pos (TruthMines.Core.finrank_rat_cast_pos K) (Real.log_pos (by norm_num))
  have hreal : (Module.finrank (𝓞 K) (𝓞 L) : ℝ) = (Module.finrank K L : ℝ) :=
    mul_right_cancel₀ hpos.ne' (by linarith)
  exact_mod_cast hreal.symm.symm

private theorem sum_finitePlace_posLog_algebraMap_eq_finrank_mul
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (x : K) :
    (∑ᶠ w : FinitePlace L, Real.posLog (w (algebraMap K L x))) =
      (Module.finrank K L : ℝ) * (∑ᶠ v : FinitePlace K, Real.posLog (v x)) := by
  rw [sum_finitePlace_posLog_algebraMap_eq_int_finrank_mul,
    finrank_ringOfIntegers_eq_finrank K L]

/-- **Exact Weil Height Scaling Under Number-Field Extensions (`K ⊆ L`)**:
`Height.logHeight₁ (algebraMap K L x) = [L : K] * Height.logHeight₁ x`, and consequently
`TruthMines.Core.absoluteLogHeight (algebraMap K L x) = TruthMines.Core.absoluteLogHeight x`. -/
theorem logHeight₁_algebraMap_eq_finrank_mul
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (x : K) :
    Height.logHeight₁ (algebraMap K L x) =
      (Module.finrank K L : ℝ) * Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq (algebraMap K L x), NumberField.logHeight₁_eq x,
    sum_infinitePlace_mult_mul_eq_sum_embeddings Real.posLog (algebraMap K L x),
    sum_infinitePlace_mult_mul_eq_sum_embeddings Real.posLog x,
    sum_embeddings_algebraMap_eq_finrank_mul Real.posLog x,
    sum_finitePlace_posLog_algebraMap_eq_finrank_mul x, mul_add]

end TruthMines.Core.NumberTheory.Arith
