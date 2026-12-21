module

public import TruthMines.SprungPositiveSlopeValuations.RootValuesAndContinuants
public import TruthMines.SprungPositiveSlopeValuations.UniformPositiveSlopeValuations
public import TruthMines.SprungPositiveSlopeValuations.CriticalSlopeFiniteInvariant
public import TruthMines.SprungPositiveSlopeValuations.AlgebraicEigenformSignedBridge

/-!
# Headline Theorem: Period-Free Signed `p`-Adic `L`-Pairs, Rigid-Analytic `Log_{α,β}` Equivalence,
  and Uniform Cyclotomic Valuations for Positive-Slope Algebraic Weight-Two Cusp Forms

This module exports `headline_sprung_positive_slope_valuations` (`0 sorry`, `0 native_decide`,
standard Lean 4 axioms `{propext, Classical.choice, Quot.sound}` only), advancing the analytic
and cyclotomic valuation theory of **F. Sprung, *Algebra & Number Theory* 11(4), 885–928 (2017)**
([`doi:10.2140/ant.2017.11.885`](https://doi.org/10.2140/ant.2017.11.885), Remark 1.8,
Definitions 8.1–8.4, Theorem 8.5, Proposition 8.12, and Lemma 8.15) directly on Mathlib's
`CuspForm (CongruenceSubgroup.Gamma0 N) 2` for arbitrary positive-slope algebraic-integer Hecke
eigenvalues (`IsIntegral ℤ a_p`, `ι a_p ≠ 0`, `‖ι a_p‖ < 1`), including fractional slopes in
ramified extensions of `ℚ_p` and the positive-slope sporadic tie locus
(`v_p(ι a_p) = p⁻ᵏ / 2` with `v₂ = p⁻ᵏ (1 + p⁻¹ - p⁻²)`) excluded in Sprung (2017), Remark 1.8,
Definition 8.3, Theorem 8.5, Proposition 8.12, and Lemma 8.15, without assuming period
rationality or finite-extension discrete-valuation coefficient rings.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open PowerSeries Matrix Filter Topology
open scoped PowerSeries.WithPiTopology BigOperators
open TruthMines.SprungChromaticConjectures
open TruthMines.SprungChromaticConjectures.SignedReciprocity
open TruthMines.SprungChromaticConjectures.BoundedKernel
open TruthMines.SprungChromaticConjectures.PeriodLift
open TruthMines.SprungChromaticConjectures.CuspSigned
open CongruenceSubgroup UpperHalfPlane

namespace TruthMines.SprungPositiveSlopeValuations

open CompactAlgebraicIntegerLift PositiveSlopeRigidSprungLog StepMatrixToCuspSignedBridge
open UniformValuation AlgebraicEigenformPositiveSlope

private lemma lift_seriesPair_with_small
    {p : ℕ} [Fact p.Prime] {F : Table p ℂ} {a_p : ℂ} {ι : ℂ →+* ℂ_[p]} {P_small : Prop}
    {S : Set ℂ} (hS : S.Finite)
    (hF_span : ∀ n x, F n x ∈ Submodule.span ℤ S)
    (ha_int : IsIntegral ℤ a_p)
    (hdist : HeckeTrace.Distribution p a_p F)
    (hcoh : P_small → ∃ u_mult : ℤ_[p]⟦X⟧, ∀ n, PeriodLift.Rel F ι u_mult n)
    (hprim_small : P_small →
      ∀ j : ℕ, ∃ K_cut : ℕ, ∀ k ≥ K_cut, ∀ n : ℕ, n = 9 + j + 64 * k →
        ∃ u_idx : ZMod (p ^ (n + 1)), IsUnit u_idx ∧
          FrickeInterpolation.dft (F (n + 1)) u_idx ≠ 0)
    (ha_nz : ι a_p ≠ 0) (ha_lt : ‖ι a_p‖ < 1) :
    ∃ (V : SeriesPair p) (Λ_per : Set ℂ_[p]),
      IsCompact Λ_per ∧
      InterpolationPos F ι (ι a_p) V ∧
      (∀ m : ℕ, coeff m V.1 ∈ Λ_per ∧ coeff m V.2 ∈ Λ_per ∧
        coeff m (-V.1) ∈ Λ_per ∧ coeff m (-V.2) ∈ Λ_per) ∧
      (P_small →
        V.1 ≠ 0 ∧ V.2 ≠ 0 ∧
        (∀ c₁ c₂ : ℂ_[p], (c₁ ≠ 0 ∨ c₂ ≠ 0) →
          PowerSeries.C c₁ * V.1 + PowerSeries.C c₂ * V.2 ≠ 0) ∧
        ∃ (m₀ : ℕ) (u₀ : ZMod (p ^ (m₀ + 1))), IsUnit u₀ ∧
          FrickeInterpolation.dft (F (m₀ + 1)) u₀ ≠ 0) := by
  let aO : O p := ⟨ι a_p, norm_le_one_of_isIntegral_int ha_int ι⟩
  have haO_lt : ‖inc p aO‖ < 1 := ha_lt
  have haO_ne : aO ≠ 0 := fun h0 ↦ ha_nz (congrArg (inc p) h0)
  obtain ⟨d, hd, U, Λ_per, hΛ_compact, hU_data, hΛ_mem0⟩ :=
    lift_table_algebraic hS hF_span ha_int hdist ι
  refine ⟨upPair d U, Λ_per, hΛ_compact, ?_, hΛ_mem0, ?_⟩
  · exact (iff_dataPos (F := F) (ι := ι) (a := aO) (U := U) hd).mpr hU_data
  · exact abstract_table_small_law hd haO_lt haO_ne hU_data hcoh hprim_small

/-- Abstract table-level positive-slope signed interpolation, rigid-analytic `Log_{α,β}`
equivalence, and uniform cyclotomic valuation engine on an opaque `F : Table p ℂ`. -/
private theorem table_positive_slope_engine
    {p : ℕ} [Fact p.Prime] {F : Table p ℂ} {a_p : ℂ} {ι : ℂ →+* ℂ_[p]} {P_small : Prop}
    {S : Set ℂ} (hS : S.Finite)
    (hF_span : ∀ n x, F n x ∈ Submodule.span ℤ S)
    (ha_int : IsIntegral ℤ a_p)
    (hdist : HeckeTrace.Distribution p a_p F)
    (hcoh : P_small → ∃ u_mult : ℤ_[p]⟦X⟧, ∀ n, PeriodLift.Rel F ι u_mult n)
    (hprim_small : P_small →
      ∀ j : ℕ, ∃ K_cut : ℕ, ∀ k ≥ K_cut, ∀ n : ℕ, n = 9 + j + 64 * k →
        ∃ u_idx : ZMod (p ^ (n + 1)), IsUnit u_idx ∧
          FrickeInterpolation.dft (F (n + 1)) u_idx ≠ 0)
    (ha_nz : ι a_p ≠ 0) (ha_lt : ‖ι a_p‖ < 1) :
    CriticalSlopeInvariantPackage ha_nz ha_lt ∧
    ∃ (V : SeriesPair p) (Λ_per : Set ℂ_[p]),
      IsCompact Λ_per ∧
      InterpolationPos F ι (ι a_p) V ∧
      (∀ U, InterpolationPos F ι (ι a_p) U → U = V) ∧
      (∀ m : ℕ, coeff m V.1 ∈ Λ_per ∧ coeff m V.2 ∈ Λ_per ∧
        coeff m (-V.1) ∈ Λ_per ∧ coeff m (-V.2) ∈ Λ_per) ∧
      (∀ (α β : ℂ_[p]), α + β = ι a_p → α * β = (p : ℂ_[p]) → α ≠ β →
        (InterpolationPos F ι (ι a_p) V ↔
          RigidLogInterpolationPos F ι ha_lt α β V)) ∧
      (∀ (n : ℕ) (u_idx : ZMod (p ^ (n + 1))), IsUnit u_idx →
        UniformValuation.P (ι a_p) 1 (ι (ZMod.stdAddChar u_idx)) n
          (fun k ↦ coeff k (-V.1)) (fun k ↦ coeff k (-V.2)) =
            ι (FrickeInterpolation.dft (F (n + 1)) u_idx)) ∧
      ((∃ (m₀ : ℕ) (u₀ : ZMod (p ^ (m₀ + 1))), IsUnit u₀ ∧
          FrickeInterpolation.dft (F (m₀ + 1)) u₀ ≠ 0) →
        ∃ (i j N₀ : ℕ),
          ((fun k ↦ coeff k (-V.1)) = 0 ∨ TailEstimate.Leading (fun k ↦ coeff k (-V.1)) i) ∧
          ((fun k ↦ coeff k (-V.2)) = 0 ∨ TailEstimate.Leading (fun k ↦ coeff k (-V.2)) j) ∧
          ∀ n ≥ N₀, ∀ u_idx : ZMod (p ^ (n + 1)), IsUnit u_idx →
            FrickeInterpolation.dft (F (n + 1)) u_idx ≠ 0 ∧
            SprungStepValuation.Prediction p n (ι a_p) 1 (ι (ZMod.stdAddChar u_idx))
              (fun k ↦ coeff k (-V.1)) (fun k ↦ coeff k (-V.2)) i j ∧
            ∀ u_idx' : ZMod (p ^ (n + 1)), IsUnit u_idx' →
              RootValues.v (ι (FrickeInterpolation.dft (F (n + 1)) u_idx)) =
                RootValues.v (ι (FrickeInterpolation.dft (F (n + 1)) u_idx'))) ∧
      (P_small →
        V.1 ≠ 0 ∧ V.2 ≠ 0 ∧
        (∀ c₁ c₂ : ℂ_[p], (c₁ ≠ 0 ∨ c₂ ≠ 0) →
          PowerSeries.C c₁ * V.1 + PowerSeries.C c₂ * V.2 ≠ 0) ∧
        ∃ (m₀ : ℕ) (u₀ : ZMod (p ^ (m₀ + 1))), IsUnit u₀ ∧
          FrickeInterpolation.dft (F (m₀ + 1)) u₀ ≠ 0) := by
  obtain ⟨V, Λ_per, hΛ_compact, hI, hΛ_mem, hsmall⟩ :=
    lift_seriesPair_with_small hS hF_span ha_int hdist hcoh hprim_small ha_nz ha_lt
  have hP_eval : ∀ (n : ℕ) (u_idx : ZMod (p ^ (n + 1))), IsUnit u_idx →
      UniformValuation.P (ι a_p) 1 (ι (ZMod.stdAddChar u_idx)) n
        (fun k ↦ coeff k (-V.1)) (fun k ↦ coeff k (-V.2)) =
          ι (FrickeInterpolation.dft (F (n + 1)) u_idx) :=
    fun n u_idx hu ↦ uniformValuationP_eq_dft_of_interpolationPos hI n u_idx hu
  refine ⟨criticalSlopeInvariantPackage_holds ha_nz ha_lt, ?_⟩
  refine ⟨V, Λ_per, hΛ_compact, hI, ?_, hΛ_mem, ?_, hP_eval, ?_, hsmall⟩
  · exact fun W hW ↦ interpolationPos_unique ha_lt hW hI
  · exact fun α β hsum hprod hdiff ↦
      rigid_sprungLogMatrixPos_bounded_interpolation_iff
        (F := F) (ι := ι) (V := V) ha_lt hsum hprod hdiff
  · exact abstract_table_val_law ha_nz ha_lt hΛ_compact hI
      (fun m ↦ (hΛ_mem m).2.2.1) (fun m ↦ (hΛ_mem m).2.2.2) hP_eval

/-- **Headline Theorem (Period-Free Positive-Slope Chromatic Signed `p`-Adic `L`-Pairs, Two-Way `↔`
Rigid-Analytic `Log_{α,β}` Equivalence, Tower-Independent Critical-Slope Invariants, and Uniform
Cyclotomic Valuation Law for Weight-Two Cusp Forms)**:
for every prime `p`, every level `N` (`[NeZero N]`, `¬ p ∣ N`), every Fricke sign `w ∈ {1, -1}`
and modular-symbol sign `e ∈ {1, -1}`, every normalized Fricke weight-2 cusp form
`f : CuspForm (CongruenceSubgroup.Gamma0 N) 2` (`f(-1 / (N z)) = -w N z^2 f(z)`,
`coeff 1 (qExpansion 1 f) = 1`, polynomial Fourier growth `‖coeff m (qExpansion 1 f)‖^8 ≤ C^8 m^5`,
and good-prime `T_p` Fourier recurrence with algebraic-integer eigenvalue `IsIntegral ℤ a_p`), and
every cyclotomic unit chart `H : FrickeInterpolation.Chart p c g`:
1. Supporting setup and model-fidelity facts: `Nonempty (ℂ →+* ℂ_[p])`, canonical unit-chart
   realizability `FrickeInterpolation.Chart p (canonicalC p) (canonicalG p)` for all primes `p`
   with `(p = 2 ∨ p = 3) → FrickeInterpolation.Small p (canonicalC p)`, and exact cyclotomic-matrix
   agreement of `SprungStepValuation.step` with Mathlib's `Polynomial.cyclotomic (p ^ (i + 1)) ℂ_[p]`
   (Sprung 2017, Definition 8.1);
2. For every embedding `ι : ℂ →+* ℂ_[p]` at which `a_p` has positive finite `p`-adic slope
   (`ι a_p ≠ 0` and `‖ι a_p‖ < 1`, covering arbitrary fractional positive slopes and the sporadic
   critical-tie locus `v_p(ι a_p) = p⁻ᵏ / 2` with `v₂ = p⁻ᵏ (1 + p⁻¹ - p⁻²)` excluded in
   Sprung 2017, Remark 1.8, Definition 8.3, Theorem 8.5, Proposition 8.12, and Lemma 8.15):
   - the tower-independent finite critical-slope invariant `(k_*, ℓ_*)`
     (`CriticalSlopeInvariantPackage ha_nz ha_lt`) uniquely identifies any boundary break index
     and characterizes strict continuant stabilization (`ℓ_* ≠ 0`) versus infinite
     parity-alternating cancellation ties (`ℓ_* = 0`);
   - there exists a unique uniformly bounded signed power-series pair
     `V : ℂ_[p]⟦X⟧ × ℂ_[p]⟦X⟧` interpolating `cuspSymbolTable p N f w e g c`, with all coefficients
     contained in a single compact period subset `Λ_per ⊆ ℂ_[p]`;
   - for all distinct Frobenius roots `α, β ∈ ℂ_[p]` (`α + β = ι a_p`, `α * β = p`, `α ≠ β`),
     `InterpolationPos` is equivalent (`↔`) to Sprung's rigid-analytic logarithm-matrix evaluation
     formula `RigidLogInterpolationPos` on `OpenUnitDiscSeries ℂ_[p]`;
   - at every level `n + 1` and primitive unit `u_idx : ZMod (p ^ (n + 1))`, the signed evaluation
     functional `UniformValuation.P` equals `ι (dft (cuspSymbolTable p N f w e g c (n + 1)) u_idx)`,
     and whenever some primitive cyclotomic twist is nonzero, ultrametric compactness attains first
     norm-maximum indices `(i, j)` yielding nonvanishing and exact uniform `p`-adic valuations
     across all `(p - 1) p^n` primitive characters of level `p ^ (n + 1)` for all `n ≥ N₀`;
   - in the canonical small-prime regime `FrickeInterpolation.Small p c`, co-final primitive
     nonvanishing, simultaneous chromatic nonvanishing `V.1 ≠ 0 ∧ V.2 ≠ 0`, and `ℂ_[p]`-linear
     independence `C c₁ * V.1 + C c₂ * V.2 ≠ 0` hold unconditionally for arbitrary fractional
     positive slope `0 < v_p(ι a_p) < ∞`. -/
theorem headline_sprung_positive_slope_valuations
    {p N c g : ℕ} [Fact p.Prime] [NeZero N] (hN : ¬ p ∣ N)
    {w e a_p : ℂ} (hw : FrickeInterpolation.Sign w) (he : FrickeInterpolation.Sign e)
    {f : CuspForm (Gamma0 N) 2} (hf_fricke : FrickeForms.Fricke f w)
    (hf_norm : coeff 1 (qExpansion 1 f) = 1)
    {C : ℝ} (hC_pos : 0 < C)
    (hf_grow : ∀ m : ℕ, m ≠ 0 → ‖coeff m (qExpansion 1 f)‖ ^ 8 ≤ C ^ 8 * (m : ℝ) ^ 5)
    (ha_int : IsIntegral ℤ a_p)
    (hf_hecke : ∀ m : ℕ, m ≠ 0 →
      coeff (p * m) (qExpansion 1 f) =
        a_p * coeff m (qExpansion 1 f) -
          if p ∣ m then (p : ℂ) * coeff (m / p) (qExpansion 1 f) else 0)
    (H : FrickeInterpolation.Chart p c g) :
    Nonempty (ℂ →+* ℂ_[p]) ∧
    FrickeInterpolation.Chart p (canonicalC p) (canonicalG p) ∧
    ((p = 2 ∨ p = 3) → FrickeInterpolation.Small p (canonicalC p)) ∧
    (∀ (a' e' z : ℂ_[p]) (i : ℕ),
      SprungStepValuation.step a' e' (z ^ (p ^ i)) =
        !![a', 1; -(e' * Polynomial.eval z (Polynomial.cyclotomic (p ^ (i + 1)) ℂ_[p])), 0]) ∧
    ∀ (ι : ℂ →+* ℂ_[p]) (ha_nz : ι a_p ≠ 0) (ha_lt : ‖ι a_p‖ < 1),
      CriticalSlopeInvariantPackage ha_nz ha_lt ∧
      ∃ (V : SeriesPair p) (Λ_per : Set ℂ_[p]),
        IsCompact Λ_per ∧
        InterpolationPos (cuspSymbolTable p N f w e g c) ι (ι a_p) V ∧
        (∀ U, InterpolationPos (cuspSymbolTable p N f w e g c) ι (ι a_p) U → U = V) ∧
        (∀ m : ℕ, coeff m V.1 ∈ Λ_per ∧ coeff m V.2 ∈ Λ_per ∧
          coeff m (-V.1) ∈ Λ_per ∧ coeff m (-V.2) ∈ Λ_per) ∧
        (∀ (α β : ℂ_[p]), α + β = ι a_p → α * β = (p : ℂ_[p]) → α ≠ β →
          (InterpolationPos (cuspSymbolTable p N f w e g c) ι (ι a_p) V ↔
            RigidLogInterpolationPos (cuspSymbolTable p N f w e g c) ι ha_lt α β V)) ∧
        (∀ (n : ℕ) (u_idx : ZMod (p ^ (n + 1))), IsUnit u_idx →
          UniformValuation.P (ι a_p) 1 (ι (ZMod.stdAddChar u_idx)) n
            (fun k ↦ coeff k (-V.1)) (fun k ↦ coeff k (-V.2)) =
              ι (FrickeInterpolation.dft (cuspSymbolTable p N f w e g c (n + 1)) u_idx)) ∧
        ((∃ (m₀ : ℕ) (u₀ : ZMod (p ^ (m₀ + 1))), IsUnit u₀ ∧
            FrickeInterpolation.dft (cuspSymbolTable p N f w e g c (m₀ + 1)) u₀ ≠ 0) →
          ∃ (i j N₀ : ℕ),
            ((fun k ↦ coeff k (-V.1)) = 0 ∨ TailEstimate.Leading (fun k ↦ coeff k (-V.1)) i) ∧
            ((fun k ↦ coeff k (-V.2)) = 0 ∨ TailEstimate.Leading (fun k ↦ coeff k (-V.2)) j) ∧
            ∀ n ≥ N₀, ∀ u_idx : ZMod (p ^ (n + 1)), IsUnit u_idx →
              FrickeInterpolation.dft (cuspSymbolTable p N f w e g c (n + 1)) u_idx ≠ 0 ∧
              SprungStepValuation.Prediction p n (ι a_p) 1 (ι (ZMod.stdAddChar u_idx))
                (fun k ↦ coeff k (-V.1)) (fun k ↦ coeff k (-V.2)) i j ∧
              ∀ u_idx' : ZMod (p ^ (n + 1)), IsUnit u_idx' →
                RootValues.v (ι (FrickeInterpolation.dft
                  (cuspSymbolTable p N f w e g c (n + 1)) u_idx)) =
                RootValues.v (ι (FrickeInterpolation.dft
                  (cuspSymbolTable p N f w e g c (n + 1)) u_idx'))) ∧
        (FrickeInterpolation.Small p c →
          V.1 ≠ 0 ∧ V.2 ≠ 0 ∧
          (∀ c₁ c₂ : ℂ_[p], (c₁ ≠ 0 ∨ c₂ ≠ 0) →
            PowerSeries.C c₁ * V.1 + PowerSeries.C c₂ * V.2 ≠ 0) ∧
          ∃ (m₀ : ℕ) (u₀ : ZMod (p ^ (m₀ + 1))), IsUnit u₀ ∧
            FrickeInterpolation.dft (cuspSymbolTable p N f w e g c (m₀ + 1)) u₀ ≠ 0) :=
  ⟨exists_complex_to_padicComplex_ringHom p,
    canonical_chart_all_primes p,
    small_canonicalC,
    SprungStepValuation.step_exact,
    fun ι ha_nz ha_lt ↦ by
      have ha_coeff : SplitSymbol.Coeff (FrickeForms.coeffs f) C :=
        coeff_of_qExpansion_growth hC_pos hf_norm hf_grow
      obtain ⟨S, hS, hF_span⟩ := SymbolPeriods.finite_span hf_fricke ha_coeff he hN H
      exact table_positive_slope_engine (F := cuspSymbolTable p N f w e g c)
        (P_small := FrickeInterpolation.Small p c) hS hF_span ha_int
        (signed_trace_of_qExpansion_hecke ha_coeff hN H hf_hecke)
        (fun hsmall ↦ PeriodLift.coherent (a := FrickeForms.coeffs f) (κ := FrickeForms.kappa N)
          (ι := ι) hsmall H hN hw he)
        (fun hsmall j ↦ FrickeForms.primitive_nonvanishing hsmall H hf_fricke ha_coeff hw he hN j)
        ha_nz ha_lt⟩

end TruthMines.SprungPositiveSlopeValuations
end
