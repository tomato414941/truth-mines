/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AdjoinRoot
import TruthMines.DecomposableFormSubexponential.TriangleBridgeHyperplaneGraphs

/-!
# Sub-Exponential Bounds for Multi-Component Tower Norm Forms and Monogenic `S`-Order Equations

This module instantiates the two-tier `(𝒢, ℋ)`-triangle-bridge framework of
`TriangleBridgeHyperplaneGraphs.lean` on the two canonical algebraic families of higher-degree
decomposable form equations over arbitrary algebraic number fields `K`:

1. **Multi-Component (`k = [F : K]`) Tower Norm-Form Equations in `m = [F : K] + 1` Variables
   (`tower_norm_form_affine_subexponential`, `tower_norm_form_projective_sunit_subexponential`)**:
   For any tower of number fields `K ⊆ F ⊆ M` with `[F : K] = r ≥ 1`, `[M : F] ≥ 3`, a `K`-basis
   `v₁, …, vᵣ` of `F`, and a relative primitive generator `θ ∈ M` (`F(θ) = M`), the `(r + 1)`-variable
   norm form
     `N_{M/K}(x₁ v₁ + ⋯ + xᵣ vᵣ + x_{r+1} θ)`
   splits over the normal closure `L / K` of `M` into `r · [M : F]` linear forms partitioned into
   `r` triangle cliques (one per `K`-embedding `τ : F →ₐ[K] L`) bridged by the single coordinate
   form `b₀(x) = x_{r+1}`. For `|S| ≥ 3` with comparable prime norms (`P_S' ≥ Q_S^η`), this
   improves the `P_S' / log* P_S'` exponential-in-`siegelLogConductor S` bounds of Bugeaud and
   Győry (*Acta Arithmetica* 74, 1996) and Győry (*Publ. Math. Debrecen* 95, 2019 /
   `arXiv:1901.11289v1`, Theorem 3 & Corollary 4) to `exp(C₁ * subexpPsi(max(r_K(S) + 2 h_K(δ), 16)))`
   (and pure `r_K(S)` in the projective `S`-unit case), while removing class-number and regulator
   factors.
2. **Sharp Bridge Non-Vanishing Counterexample (`sextic_pell_tower_norm_form_bridge_sharpness`)**:
   On the sextic tower `ℚ ⊂ ℚ(√2) ⊂ ℚ(√2, ∛2)` (`r = 2`, `[M : F] = 3`, `m = 3`), we verify both
   non-vacuity when `x₃ ≠ 0` and an infinite `ℤ`-integral Pell family `x^{(k)} = (p_k, q_k, 0)` at
   `S = ∅` satisfying `N_{M/ℚ}(p_k + q_k √2 + 0 · ∛2) = (p_k² - 2 q_k²)³ = 1` whose affine and
   projective heights grow linearly in `k`, proving necessity of Győry's bridge hypothesis `x_{r+1} ≠ 0`.
3. **Single-Component (`k = 1`, `ℬ = ∅`) Projective `S`-Unit Relative Discriminant-Form and
   Monogenic `S`-Order Bounds (`discriminant_form_projective_sunit_subexponential`,
   `monogenic_sOrder_index_projective_subexponential`, `discriminant_form_affine_subexponential`)**:
   For any extension `M / K` of relative degree `m + 1 ≥ 3` (`2 ≤ m`) and any `K`-basis
   `ω₀ = 1, ω₁, …, ωₘ` of `M`, the relative power-discriminant
     `D_{M/K}(1, α, …, α^m)`  for  `α = x₀ + x₁ ω₁ + ⋯ + xₘ ωₘ`
   factors via Vandermonde into `∏_{i < j} (ℓ_{i,j}(x₁, …, xₘ))²` over `L` with a single connected
   triangle component (`ℬ = ∅`, zero bridge side conditions) of full rank `m`, completely
   invariant under `K`-translations `x₀ ∈ K`. In particular, when `D_{M/K}(1, α, …, α^m) / δ₀` is
   an `S`-unit (covering all monogenic `S`-order generators `𝓞_{M, S} = 𝓞_{K, S}[α]` at
   `δ₀ = D_{M/K}(ω)` where `D_{M/K}(α)` varies over unbounded `S`-units `δ₀ · 𝓞_{K, S}ˣ`), the
   projective height of `(x₁, …, xₘ)` is bounded sub-exponentially in `siegelLogConductor S` alone
   — improving Evertse and Győry (*Discriminant Equations in Diophantine Number Theory*, Cambridge
   University Press, 2017, Chapters 6 & 8) in the `|S| ≥ 3` Siegel-conductor regime.
-/

set_option autoImplicit false

namespace TruthMines.DecomposableFormSubexponential

open scoped Classical Finset BigOperators Matrix NumberField Polynomial
open NumberField
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential

/-! ## Section 1: Normal-Closure Splitting Extensions and Matrix Adjugate Dual Span -/

/-- Canonical normal-closure splitting number field of `M / K` inside `AlgebraicClosure K`. -/
noncomputable abbrev NormalClosureSplit (K M : Type*) [Field K] [Field M] [Algebra K M] : Type _ :=
  ↥(IntermediateField.normalClosure K M (AlgebraicClosure K))

private lemma finiteDimensional_of_numberField_tower
    (K M : Type*) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] :
    FiniteDimensional K M := by
  have : IsScalarTower ℚ K M := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact Module.Finite.of_restrictScalars_finite ℚ K M

noncomputable instance instNumberFieldNormalClosureSplit
    (K M : Type*) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] :
    NumberField (NormalClosureSplit K M) := by
  have : FiniteDimensional K M := finiteDimensional_of_numberField_tower K M
  have : FiniteDimensional K (NormalClosureSplit K M) :=
    normalClosure.is_finiteDimensional K M (AlgebraicClosure K)
  have : IsScalarTower ℚ K (NormalClosureSplit K M) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : FiniteDimensional ℚ (NormalClosureSplit K M) :=
    Module.Finite.trans K (NormalClosureSplit K M)
  exact {}

/-- Bijection between `K`-embeddings of `M` into `NormalClosureSplit K M` and into
`AlgebraicClosure K`. -/
private noncomputable def algHomNormalClosureEquiv
    (K M : Type*) [Field K] [Field M] [Algebra K M] :
    (M →ₐ[K] NormalClosureSplit K M) ≃ (M →ₐ[K] AlgebraicClosure K) where
  toFun g := (IntermediateField.val _).comp g
  invFun f :=
    f.codRestrict (IntermediateField.normalClosure K M (AlgebraicClosure K)).toSubalgebra
      (fun x => AlgHom.fieldRange_le_normalClosure f ⟨x, rfl⟩)
  left_inv g := by ext x; rfl
  right_inv f := by ext x; rfl

private lemma card_algHom_normalClosureSplit
    (K M : Type*) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] :
    Fintype.card (M →ₐ[K] NormalClosureSplit K M) = Module.finrank K M := by
  have : FiniteDimensional K M := finiteDimensional_of_numberField_tower K M
  rw [Fintype.card_congr (algHomNormalClosureEquiv K M)]
  exact AlgHom.card K M (AlgebraicClosure K)

private lemma algebraMap_norm_eq_prod_normalClosureSplit
    (K M : Type*) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] (z : M) :
    algebraMap K (NormalClosureSplit K M) (Algebra.norm K z) =
      ∏ σ : (M →ₐ[K] NormalClosureSplit K M), σ z := by
  have : FiniteDimensional K M := finiteDimensional_of_numberField_tower K M
  let ι : NormalClosureSplit K M →ₐ[K] AlgebraicClosure K := IntermediateField.val _
  apply ι.injective
  change ι (algebraMap K (NormalClosureSplit K M) (Algebra.norm K z)) =
    ι (∏ σ : (M →ₐ[K] NormalClosureSplit K M), σ z)
  rw [ι.commutes (Algebra.norm K z), Algebra.norm_eq_prod_embeddings K (AlgebraicClosure K) z,
    map_prod]
  exact (Equiv.prod_comp (algHomNormalClosureEquiv K M) (fun f => f z)).symm

private lemma algebraMap_discr_eq_det_pow_two_normalClosureSplit
    {κ : Type*} [DecidableEq κ] [Fintype κ]
    (K M : Type*) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    (b : κ → M) (e : κ ≃ (M →ₐ[K] NormalClosureSplit K M)) :
    algebraMap K (NormalClosureSplit K M) (Algebra.discr K b) =
      (Matrix.of (fun i j : κ => (e j) (b i))).det ^ 2 := by
  have : FiniteDimensional K M := finiteDimensional_of_numberField_tower K M
  let ι : NormalClosureSplit K M →ₐ[K] AlgebraicClosure K := IntermediateField.val _
  apply ι.injective
  change ι (algebraMap K (NormalClosureSplit K M) (Algebra.discr K b)) =
    ι ((Matrix.of (fun i j : κ => (e j) (b i))).det ^ 2)
  rw [ι.commutes (Algebra.discr K b),
    Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two K (AlgebraicClosure K) b
      (e.trans (algHomNormalClosureEquiv K M)),
    map_pow]
  have hdet_map :
      ι (Matrix.of (fun i j : κ => (e j) (b i))).det =
        (ι.toRingHom.mapMatrix (Matrix.of (fun i j : κ => (e j) (b i)))).det :=
    RingHom.map_det ι.toRingHom _
  rw [hdet_map]
  congr 2

/-- If an `r × r` matrix `E` over a field `L` has `E.det ≠ 0`, its columns `(fun u => E u k)` span
`Fin r → L`. -/
private lemma pi_single_mem_span_cols_of_det_ne_zero
    {L : Type*} [Field L] {r : ℕ} {E : Matrix (Fin r) (Fin r) L} (hdet : E.det ≠ 0)
    {S : Submodule L (Fin r → L)} (hcols : ∀ k : Fin r, (fun u : Fin r => E u k) ∈ S)
    (u₀ : Fin r) :
    (Pi.single u₀ (1 : L) : Fin r → L) ∈ S := by
  let B : Matrix (Fin r) (Fin r) L := (E.det)⁻¹ • E.adjugate
  have hEB : E * B = 1 := by
    dsimp only [B]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  have hlin :
      (Pi.single u₀ (1 : L) : Fin r → L) =
        ∑ k : Fin r, B k u₀ • (fun u : Fin r => E u k) := by
    ext u
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hentry : (E * B) u u₀ = (1 : Matrix (Fin r) (Fin r) L) u u₀ := by rw [hEB]
    simp only [Matrix.mul_apply, Matrix.one_apply] at hentry
    have hcomm : ∑ k : Fin r, B k u₀ * E u k = ∑ k : Fin r, E u k * B k u₀ :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [Pi.single_apply, hcomm, hentry]
  rw [hlin]
  exact Submodule.sum_mem S fun k _ => Submodule.smul_mem S _ (hcols k)

/-- If an `(m + 1) × (m + 1)` matrix `E` over a field `L` has `E.det ≠ 0` and top row
`E 0 k = 1` for all `k`, then the `m` difference columns `fun u : Fin m => E u.succ j.succ - E u.succ 0`
span `Fin m → L`. -/
private lemma span_diff_cols_eq_top_of_det_ne_zero_top_row_one
    {L : Type*} [Field L] {m : ℕ} {E : Matrix (Fin (m + 1)) (Fin (m + 1)) L}
    (hdet : E.det ≠ 0) (htop : ∀ k : Fin (m + 1), E 0 k = 1)
    {S : Submodule L (Fin m → L)}
    (hdiff : ∀ j : Fin m, (fun u : Fin m => E u.succ j.succ - E u.succ 0) ∈ S) :
    S = ⊤ := by
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) L := (E.det)⁻¹ • E.adjugate
  have hEB : E * B = 1 := by
    dsimp only [B]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  have hsingle : ∀ u₀ : Fin m, (Pi.single u₀ (1 : L) : Fin m → L) ∈ S := by
    intro u₀
    have hrow0 : B 0 u₀.succ = - ∑ j : Fin m, B j.succ u₀.succ := by
      have h0 : (E * B) 0 u₀.succ = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) L) 0 u₀.succ := by
        rw [hEB]
      simp only [Matrix.mul_apply, htop, one_mul, Matrix.one_apply,
        (Fin.succ_ne_zero u₀).symm, ↓reduceIte] at h0
      rw [Fin.sum_univ_succ] at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hlin :
        (Pi.single u₀ (1 : L) : Fin m → L) =
          ∑ j : Fin m, B j.succ u₀.succ • (fun u : Fin m => E u.succ j.succ - E u.succ 0) := by
      ext u
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hentry :
          (E * B) u.succ u₀.succ =
            (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) L) u.succ u₀.succ := by
        rw [hEB]
      simp only [Matrix.mul_apply, Matrix.one_apply, Fin.succ_inj] at hentry
      rw [Fin.sum_univ_succ, hrow0] at hentry
      have hcalc :
          ∑ j : Fin m, B j.succ u₀.succ * (E u.succ j.succ - E u.succ 0) =
            E u.succ 0 * (- ∑ j : Fin m, B j.succ u₀.succ) +
              ∑ j : Fin m, E u.succ j.succ * B j.succ u₀.succ := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        have hc1 :
            ∑ j : Fin m, B j.succ u₀.succ * E u.succ j.succ =
              ∑ j : Fin m, E u.succ j.succ * B j.succ u₀.succ :=
          Finset.sum_congr rfl fun j _ => mul_comm _ _
        have hc2 :
            (∑ j : Fin m, B j.succ u₀.succ * E u.succ 0) =
              E u.succ 0 * ∑ j : Fin m, B j.succ u₀.succ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [hc1, hc2]
        ring
      rw [Pi.single_apply, hcalc, hentry]
    rw [hlin]
    exact Submodule.sum_mem S fun j _ => Submodule.smul_mem S _ (hdiff j)
  rw [eq_top_iff]
  intro w _
  have hw : w = ∑ u : Fin m, w u • (Pi.single u (1 : L) : Fin m → L) := by
    ext u
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hw]
  exact Submodule.sum_mem S fun u _ => Submodule.smul_mem S _ (hsingle u)

/-! ## Section 2: Multi-Component Tower Norm-Form Equations and Bridge Sharpness -/

/-- The `(r + 1)`-variable `K`-linear combination
`∑_{u < r} x_u v_u + x_r θ ∈ M` associated to a `K`-basis `v : Fin r → F` and an element `θ ∈ M`
in a field tower `K ⊆ F ⊆ M`. -/
noncomputable def towerLinearComb
    {K F M : Type*} [Field K] [Field F] [Field M]
    [Algebra K F] [Algebra F M] [Algebra K M] [IsScalarTower K F M]
    {r : ℕ} (v : Module.Basis (Fin r) K F) (θ : M) (x : Fin (r + 1) → K) : M :=
  (∑ u : Fin r, algebraMap K M (x (Fin.castSucc u)) * algebraMap F M (v u)) +
    algebraMap K M (x (Fin.last r)) * θ

/-- The `(r + 1)`-variable tower norm form `N_{M/K}(∑_{u < r} x_u v_u + x_r θ) ∈ K`. -/
noncomputable def towerNormForm
    {K F M : Type*} [Field K] [Field F] [Field M]
    [Algebra K F] [Algebra F M] [Algebra K M] [IsScalarTower K F M]
    {r : ℕ} (v : Module.Basis (Fin r) K F) (θ : M) (x : Fin (r + 1) → K) : K :=
  Algebra.norm K (towerLinearComb v θ x)

private lemma algHom_eq_of_eq_on_base_and_gen
    {K F M L : Type*} [Field K] [Field F] [Field M] [Field L]
    [Algebra K F] [Algebra F M] [Algebra K M] [IsScalarTower K F M] [Algebra K L]
    {θ : M} (hθ : IntermediateField.adjoin F ({θ} : Set M) = ⊤)
    {σ₁ σ₂ : M →ₐ[K] L}
    (hF : ∀ y : F, σ₁ (algebraMap F M y) = σ₂ (algebraMap F M y))
    (hgen : σ₁ θ = σ₂ θ) :
    σ₁ = σ₂ := by
  let E_eq : IntermediateField F M :=
    { carrier := {z : M | σ₁ z = σ₂ z}
      mul_mem' := fun {a b} ha hb => by
        change σ₁ (a * b) = σ₂ (a * b)
        rw [map_mul, map_mul, ha, hb]
      one_mem' := by
        change σ₁ 1 = σ₂ 1
        rw [map_one, map_one]
      add_mem' := fun {a b} ha hb => by
        change σ₁ (a + b) = σ₂ (a + b)
        rw [map_add, map_add, ha, hb]
      zero_mem' := by
        change σ₁ 0 = σ₂ 0
        rw [map_zero, map_zero]
      algebraMap_mem' := fun y => hF y
      inv_mem' := fun a ha => by
        change σ₁ a⁻¹ = σ₂ a⁻¹
        rw [map_inv₀, map_inv₀, ha] }
  have hle : IntermediateField.adjoin F ({θ} : Set M) ≤ E_eq :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hgen)
  rw [hθ] at hle
  ext z
  exact hle ( trivial : z ∈ (⊤ : IntermediateField F M) )

set_option linter.style.haveILetI false in
private lemma exists_fiber_finset_normalClosureSplit
    {K F M : Type*} [Field K] [NumberField K] [Field F] [NumberField F]
    [Field M] [NumberField M]
    [Algebra K F] [Algebra F M] [Algebra K M] [IsScalarTower K F M]
    (τ_bar : F →ₐ[K] AlgebraicClosure K) :
    ∃ S_fib : Finset (M →ₐ[K] NormalClosureSplit K M),
      S_fib.card = Module.finrank F M ∧
        ∀ σ ∈ S_fib, ∀ y : F,
          (IntermediateField.val _) (σ (algebraMap F M y)) = τ_bar y := by
  have : FiniteDimensional F M := finiteDimensional_of_numberField_tower F M
  letI : Algebra F (AlgebraicClosure K) := τ_bar.toAlgebra
  have : IsScalarTower K F (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq (fun c => (τ_bar.commutes c).symm)
  let liftFn : (M →ₐ[F] AlgebraicClosure K) → (M →ₐ[K] NormalClosureSplit K M) :=
    fun g => (algHomNormalClosureEquiv K M).symm (g.restrictScalars K)
  have hinj : Function.Injective liftFn := by
    intro g₁ g₂ h
    have h1 : g₁.restrictScalars K = g₂.restrictScalars K :=
      (algHomNormalClosureEquiv K M).symm.injective h
    ext z
    exact AlgHom.congr_fun h1 z
  refine ⟨Finset.univ.image liftFn, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
      AlgHom.card F M (AlgebraicClosure K)]
  · intro σ hσ y
    rcases Finset.mem_image.mp hσ with ⟨g, _, rfl⟩
    have hval : (IntermediateField.val _).comp (liftFn g) = g.restrictScalars K :=
      (algHomNormalClosureEquiv K M).apply_symm_apply (g.restrictScalars K)
    have hy : (IntermediateField.val _) ((liftFn g) (algebraMap F M y)) = g (algebraMap F M y) :=
      AlgHom.congr_fun hval (algebraMap F M y)
    exact hy.trans (g.commutes y)

private noncomputable def towerLinearFormOfEmb
    {K F M : Type*} [Field K] [Field F] [Field M]
    [Algebra K F] [Algebra F M] [Algebra K M] [IsScalarTower K F M]
    {r : ℕ} (v : Module.Basis (Fin r) K F) (θ : M)
    (σ : M →ₐ[K] NormalClosureSplit K M) :
    Fin (r + 1) → NormalClosureSplit K M :=
  Fin.lastCases (σ θ) (fun u => σ (algebraMap F M (v u)))

private lemma evalLinearForm_towerLinearFormOfEmb
    {K F M : Type*} [Field K] [Field F] [Field M]
    [Algebra K F] [Algebra F M] [Algebra K M] [IsScalarTower K F M]
    {r : ℕ} (v : Module.Basis (Fin r) K F) (θ : M)
    (σ : M →ₐ[K] NormalClosureSplit K M) (x : Fin (r + 1) → K) :
    evalLinearForm (towerLinearFormOfEmb v θ σ)
        (fun w => algebraMap K (NormalClosureSplit K M) (x w)) =
      σ (towerLinearComb v θ x) := by
  unfold evalLinearForm towerLinearFormOfEmb towerLinearComb
  rw [Fin.sum_univ_castSucc, Fin.lastCases_last, map_add, map_sum, map_mul, σ.commutes]
  congr 1
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fin.lastCases_castSucc, map_mul, σ.commutes, mul_comm]
  · rw [mul_comm]

private lemma towerNormForm_factored_and_connected
    {K F M : Type*} [Field K] [NumberField K] [Field F] [NumberField F]
    [Field M] [NumberField M]
    [Algebra K F] [Algebra F M] [Algebra K M] [IsScalarTower K F M]
    {r : ℕ} (hr : 1 ≤ r) (hd : 3 ≤ Module.finrank F M)
    (v : Module.Basis (Fin r) K F) {θ : M}
    (hθ : IntermediateField.adjoin F ({θ} : Set M) = ⊤) :
    let L := NormalClosureSplit K M
    let n := Fintype.card (M →ₐ[K] L)
    let e_emb : Fin n ≃ (M →ₐ[K] L) := (Fintype.equivFin (M →ₐ[K] L)).symm
    let ℒ : Fin n → Fin (r + 1) → L := fun i => towerLinearFormOfEmb v θ (e_emb i)
    let b₀ : Fin (r + 1) → L := Pi.single (Fin.last r) (1 : L)
    IsFactoredMap L (towerNormForm v θ) (1 : L) ℒ (fun _ => 1) ∧
      IsGyoryConnected ℒ {b₀} := by
  intro L n e_emb ℒ b₀
  have hfd_KF : FiniteDimensional K F := finiteDimensional_of_numberField_tower K F
  have hfd_FM : FiniteDimensional F M := finiteDimensional_of_numberField_tower F M
  have hfd_KM : FiniteDimensional K M := finiteDimensional_of_numberField_tower K M
  have hfinrank_KF : Module.finrank K F = r := by
    rw [Module.finrank_eq_card_basis v, Fintype.card_fin]
  have hn_eq : n = r * Module.finrank F M := by
    dsimp only [n, L]
    rw [card_algHom_normalClosureSplit K M, ← Module.finrank_mul_finrank K F M, hfinrank_KF]
  have hn_pos : 0 < n := by
    have : 3 ≤ n := by nlinarith [hr, hd, hn_eq]
    omega
  have hfac : IsFactoredMap L (towerNormForm v θ) (1 : L) ℒ (fun _ => 1) := by
    refine ⟨one_ne_zero, fun _ => le_rfl, fun x => ?_⟩
    unfold towerNormForm evalFactoredDecomposable
    rw [one_mul, algebraMap_norm_eq_prod_normalClosureSplit K M (towerLinearComb v θ x)]
    rw [← Equiv.prod_comp e_emb (fun σ => σ (towerLinearComb v θ x))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [pow_one, evalLinearForm_towerLinearFormOfEmb]
  -- Helper: any two distinct indices sharing the same F-restriction are TriangleAdj
  have htri_of_same_base :
      ∀ {i₁ i₂ : Fin n}, i₁ ≠ i₂ →
        (∀ y : F, (e_emb i₁) (algebraMap F M y) = (e_emb i₂) (algebraMap F M y)) →
        TriangleAdj ℒ i₁ i₂ := by
    intro i₁ i₂ hne12 hbase12
    let σ₁ : M →ₐ[K] L := e_emb i₁
    let σ₂ : M →ₐ[K] L := e_emb i₂
    let τ_bar : F →ₐ[K] AlgebraicClosure K :=
      ((IntermediateField.val _).comp σ₁).comp (IsScalarTower.toAlgHom K F M)
    obtain ⟨S_fib, hcard_fib, hmem_fib⟩ := exists_fiber_finset_normalClosureSplit (M := M) τ_bar
    have hcard_er : 1 ≤ ((S_fib.erase σ₁).erase σ₂).card := by
      have h1 : (S_fib.erase σ₁).card + 1 ≥ S_fib.card := by
        by_cases hmem : σ₁ ∈ S_fib
        · have := Finset.card_erase_add_one hmem; omega
        · rw [Finset.erase_eq_of_notMem hmem]; omega
      by_cases hmem2 : σ₂ ∈ S_fib.erase σ₁
      · have := Finset.card_erase_add_one hmem2; omega
      · rw [Finset.erase_eq_of_notMem hmem2]; omega
    obtain ⟨σ₃, hσ₃_mem⟩ := Finset.card_pos.mp (by omega : 0 < ((S_fib.erase σ₁).erase σ₂).card)
    have hσ₃_ne2 : σ₃ ≠ σ₂ := (Finset.mem_erase.mp hσ₃_mem).1
    have hσ₃_er1 : σ₃ ∈ S_fib.erase σ₁ := (Finset.mem_erase.mp hσ₃_mem).2
    have hσ₃_ne1 : σ₃ ≠ σ₁ := (Finset.mem_erase.mp hσ₃_er1).1
    have hσ₃_S : σ₃ ∈ S_fib := Finset.mem_of_mem_erase hσ₃_er1
    have hbase31 : ∀ y : F, σ₃ (algebraMap F M y) = σ₁ (algebraMap F M y) := by
      intro y
      apply (IntermediateField.val _).injective
      exact hmem_fib σ₃ hσ₃_S y
    let i₃ : Fin n := e_emb.symm σ₃
    have he3 : e_emb i₃ = σ₃ := e_emb.apply_symm_apply σ₃
    have hσ₁_ne_σ₂ : σ₁ ≠ σ₂ := fun h => hne12 (e_emb.injective h)
    have ht12 : σ₁ θ ≠ σ₂ θ := fun h =>
      hσ₁_ne_σ₂ (algHom_eq_of_eq_on_base_and_gen hθ hbase12 h)
    have ht23 : σ₂ θ ≠ σ₃ θ := fun h =>
      hσ₃_ne2.symm (algHom_eq_of_eq_on_base_and_gen hθ
        (fun y => (hbase12 y).symm.trans (hbase31 y).symm) h)
    have ht31 : σ₃ θ ≠ σ₁ θ := fun h =>
      hσ₃_ne1 (algHom_eq_of_eq_on_base_and_gen hθ hbase31 h)
    refine ⟨i₃, σ₂ θ - σ₃ θ, σ₃ θ - σ₁ θ, σ₁ θ - σ₂ θ,
      sub_ne_zero.mpr ht23, sub_ne_zero.mpr ht31, sub_ne_zero.mpr ht12, ?_⟩
    intro w
    refine Fin.lastCases ?_ ?_ w
    · dsimp only [ℒ, towerLinearFormOfEmb]
      rw [he3, Fin.lastCases_last, Fin.lastCases_last, Fin.lastCases_last]
      change (σ₂ θ - σ₃ θ) * σ₁ θ + (σ₃ θ - σ₁ θ) * σ₂ θ + (σ₁ θ - σ₂ θ) * σ₃ θ = 0
      ring
    · intro u
      dsimp only [ℒ, towerLinearFormOfEmb]
      rw [he3, Fin.lastCases_castSucc, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      change (σ₂ θ - σ₃ θ) * σ₁ (algebraMap F M (v u)) +
        (σ₃ θ - σ₁ θ) * σ₂ (algebraMap F M (v u)) +
        (σ₁ θ - σ₂ θ) * σ₃ (algebraMap F M (v u)) = 0
      rw [← hbase12 (v u), hbase31 (v u)]
      ring
  -- Every triangle component contains the bridge form b₀ = Pi.single (Fin.last r) 1
  have hb₀_in_comp : ∀ i : Fin n, b₀ ∈ triangleComponentSpan ℒ i := by
    intro i
    let σ₁ : M →ₐ[K] L := e_emb i
    let τ_bar : F →ₐ[K] AlgebraicClosure K :=
      ((IntermediateField.val _).comp σ₁).comp (IsScalarTower.toAlgHom K F M)
    obtain ⟨S_fib, hcard_fib, hmem_fib⟩ := exists_fiber_finset_normalClosureSplit (M := M) τ_bar
    have hcard_er : 0 < (S_fib.erase σ₁).card := by
      by_cases hmem : σ₁ ∈ S_fib
      · have := Finset.card_erase_add_one hmem; omega
      · rw [Finset.erase_eq_of_notMem hmem]; omega
    obtain ⟨σ₂, hσ₂_er⟩ := Finset.card_pos.mp hcard_er
    have hσ₂_ne1 : σ₂ ≠ σ₁ := (Finset.mem_erase.mp hσ₂_er).1
    have hσ₂_S : σ₂ ∈ S_fib := Finset.mem_of_mem_erase hσ₂_er
    have hbase12 : ∀ y : F, σ₁ (algebraMap F M y) = σ₂ (algebraMap F M y) := by
      intro y
      apply (IntermediateField.val _).injective
      exact (hmem_fib σ₂ hσ₂_S y).symm
    let i₂ : Fin n := e_emb.symm σ₂
    have he2 : e_emb i₂ = σ₂ := e_emb.apply_symm_apply σ₂
    have hne_i : i ≠ i₂ := fun h => hσ₂_ne1 (by rw [← he2, ← h])
    have hbase_i : ∀ y : F, (e_emb i) (algebraMap F M y) = (e_emb i₂) (algebraMap F M y) := by
      intro y; rw [he2]; exact hbase12 y
    have htri : TriangleAdj ℒ i i₂ := htri_of_same_base hne_i hbase_i
    have hmem_i : ℒ i ∈ triangleComponentSpan ℒ i :=
      Submodule.subset_span ⟨i, Relation.ReflTransGen.refl, rfl⟩
    have hmem_i₂ : ℒ i₂ ∈ triangleComponentSpan ℒ i :=
      Submodule.subset_span ⟨i₂, Relation.ReflTransGen.single htri, rfl⟩
    have ht12 : σ₁ θ ≠ σ₂ θ := fun h =>
      hσ₂_ne1.symm (algHom_eq_of_eq_on_base_and_gen hθ hbase12 h)
    have hb₀_eq : b₀ = (σ₁ θ - σ₂ θ)⁻¹ • (ℒ i - ℒ i₂) := by
      funext w
      refine Fin.lastCases ?_ ?_ w
      · simp only [b₀, ℒ, towerLinearFormOfEmb, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, he2,
          Pi.single_eq_same, Fin.lastCases_last]
        exact (inv_mul_cancel₀ (sub_ne_zero.mpr ht12)).symm
      · intro u
        simp only [b₀, ℒ, towerLinearFormOfEmb, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, he2,
          Pi.single_eq_of_ne (Fin.castSucc_ne_last u), Fin.lastCases_castSucc]
        change 0 = (σ₁ θ - σ₂ θ)⁻¹ * (σ₁ (algebraMap F M (v u)) - σ₂ (algebraMap F M (v u)))
        rw [hbase12 (v u), sub_self, mul_zero]
    rw [hb₀_eq]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hmem_i hmem_i₂)
  refine ⟨hfac, ⟨Fin.pos_iff_nonempty.mp hn_pos, ?_, ?_⟩⟩
  · -- Full dual rank r + 1: Submodule.span L (Set.range ℒ) = ⊤
    let S_all : Submodule L (Fin (r + 1) → L) := Submodule.span L (Set.range ℒ)
    let i₀ : Fin n := ⟨0, hn_pos⟩
    have hcomp_le : triangleComponentSpan ℒ i₀ ≤ S_all :=
      Submodule.span_mono (Set.image_subset_range ℒ _)
    have hb₀_mem : b₀ ∈ S_all := hcomp_le (hb₀_in_comp i₀)
    have hcard_F : Fintype.card (F →ₐ[K] AlgebraicClosure K) = r := by
      rw [AlgHom.card K F (AlgebraicClosure K), hfinrank_KF]
    let e_F : Fin r ≃ (F →ₐ[K] AlgebraicClosure K) :=
      (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_F]))
    have hex_rep : ∀ k : Fin r,
        ∃ i : Fin n, ∀ y : F,
          (IntermediateField.val _) ((e_emb i) (algebraMap F M y)) = (e_F k) y := by
      intro k
      obtain ⟨S_fib, hcard_fib, hmem_fib⟩ :=
        exists_fiber_finset_normalClosureSplit (M := M) (e_F k)
      obtain ⟨σ, hσ⟩ := Finset.card_pos.mp (by omega : 0 < S_fib.card)
      refine ⟨e_emb.symm σ, fun y => ?_⟩
      rw [e_emb.apply_symm_apply]
      exact hmem_fib σ hσ y
    choose rep hrep using hex_rep
    let E_F : Matrix (Fin r) (Fin r) L :=
      Matrix.of fun u k : Fin r => (e_emb (rep k)) (algebraMap F M (v u))
    have hEF_det : E_F.det ≠ 0 := by
      intro h0
      let ι : L →ₐ[K] AlgebraicClosure K := IntermediateField.val _
      have hmap_det :
          (Algebra.embeddingsMatrixReindex K (AlgebraicClosure K) v e_F).det =
            ι.toRingHom E_F.det := by
        rw [RingHom.map_det]
        congr 1
        ext u k
        exact (hrep k (v u)).symm
      have hdiscr :=
        Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two K (AlgebraicClosure K) v e_F
      rw [hmap_det, h0, map_zero, zero_pow (by norm_num : 2 ≠ 0)] at hdiscr
      exact Algebra.discr_not_zero_of_basis K v
        ((RingHom.injective (algebraMap K (AlgebraicClosure K)))
          (hdiscr.trans (map_zero _).symm))
    let liftSub : (Fin r → L) →ₗ[L] (Fin (r + 1) → L) :=
      { toFun := fun w => Fin.lastCases 0 w
        map_add' := fun w₁ w₂ => by
          ext z; refine Fin.lastCases ?_ ?_ z <;> simp
        map_smul' := fun c w => by
          ext z; refine Fin.lastCases ?_ ?_ z <;> simp }
    let S_sub : Submodule L (Fin r → L) := S_all.comap liftSub
    have hcols_sub : ∀ k : Fin r, (fun u : Fin r => E_F u k) ∈ S_sub := by
      intro k
      change Fin.lastCases (0 : L) (fun u : Fin r => E_F u k) ∈ S_all
      have hcol_eq :
          Fin.lastCases (0 : L) (fun u : Fin r => E_F u k) =
            ℒ (rep k) - ((e_emb (rep k)) θ) • b₀ := by
        ext z
        refine Fin.lastCases ?_ ?_ z
        · simp [ℒ, towerLinearFormOfEmb, b₀, Fin.lastCases_last]
        · intro u
          simp [ℒ, towerLinearFormOfEmb, b₀, E_F, Fin.lastCases_castSucc]
      rw [hcol_eq]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨rep k, rfl⟩)
        (Submodule.smul_mem _ _ hb₀_mem)
    have hsingle_cast : ∀ u₀ : Fin r,
        (Pi.single (Fin.castSucc u₀) (1 : L) : Fin (r + 1) → L) ∈ S_all := by
      intro u₀
      have hmem : (Pi.single u₀ (1 : L) : Fin r → L) ∈ S_sub :=
        pi_single_mem_span_cols_of_det_ne_zero hEF_det hcols_sub u₀
      have heq : liftSub (Pi.single u₀ (1 : L)) = Pi.single (Fin.castSucc u₀) (1 : L) := by
        ext z
        refine Fin.lastCases ?_ ?_ z
        · dsimp only [liftSub]
          simp
        · intro u
          dsimp only [liftSub]
          simp [Pi.single_apply]
      rwa [Submodule.mem_comap, heq] at hmem
    rw [eq_top_iff]
    intro w _
    have hw :
        w = (∑ u : Fin r, w (Fin.castSucc u) • Pi.single (Fin.castSucc u) (1 : L)) +
              w (Fin.last r) • b₀ := by
      ext z
      refine Fin.lastCases ?_ ?_ z
      · simp only [b₀, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_same, mul_one]
        have hz0 : ∑ u : Fin r, w (Fin.castSucc u) *
            (Pi.single (Fin.castSucc u) (1 : L) : Fin (r + 1) → L) (Fin.last r) = 0 :=
          Finset.sum_eq_zero fun u _ => by
            rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last u).symm, mul_zero]
        rw [hz0, zero_add]
      · intro u
        simp [b₀, Finset.sum_apply, Pi.single_apply, (Fin.castSucc_ne_last u)]
    rw [hw]
    exact Submodule.add_mem _
      (Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (hsingle_cast u))
      (Submodule.smul_mem _ _ hb₀_mem)
  · -- Connectedness across {b₀}
    intro i j
    refine Relation.ReflTransGen.single (Or.inr ?_)
    exact ⟨b₀, Finset.mem_singleton_self b₀, hb₀_in_comp i, hb₀_in_comp j⟩

/-- **Sub-Exponential Projective `S`-Unit Multi-Component Tower Norm-Form Theorem**:
For any tower of algebraic number fields `K ⊆ F ⊆ M` with `[F : K] = r ≥ 1`, `[M : F] ≥ 3`,
`K`-basis `v : Module.Basis (Fin r) K F`, and relative primitive generator `θ ∈ M` (`F(θ) = M`),
there exist `C₀, C₁ > 0` (independent of `S` and `x`) such that every `S`-integral tuple
`x : Fin (r + 1) → K` with `x (Fin.last r) ≠ 0` and `N_{M/K}(∑_{u < r} x_u v_u + x_r θ) ∈ 𝓞_{K, S}ˣ`
satisfies
`Height.logHeight x / [K : ℚ] ≤ C₀ * exp(C₁ * subexpPsi (max (siegelLogConductor S) 16))`. -/
theorem tower_norm_form_projective_sunit_subexponential
    {K F M : Type*} [Field K] [NumberField K] [Field F] [NumberField F]
    [Field M] [NumberField M]
    [Algebra K F] [Algebra F M] [Algebra K M] [IsScalarTower K F M]
    {r : ℕ} (hr : 1 ≤ r) (hd : 3 ≤ Module.finrank F M)
    (v : Module.Basis (Fin r) K F) {θ : M}
    (hθ : IntermediateField.adjoin F ({θ} : Set M) = ⊤) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) (x : Fin (r + 1) → K),
        (∀ w : Fin (r + 1), IsSIntegral S (x w)) →
        IsSUnit S (towerNormForm v θ x) →
        x (Fin.last r) ≠ 0 →
        let W₀ := max (siegelLogConductor S) 16
        Height.logHeight x / (Module.finrank ℚ K : ℝ) ≤
          C₀ * Real.exp (C₁ * subexpPsi W₀) := by
  let L := NormalClosureSplit K M
  let n := Fintype.card (M →ₐ[K] L)
  let e_emb : Fin n ≃ (M →ₐ[K] L) := (Fintype.equivFin (M →ₐ[K] L)).symm
  let ℒ : Fin n → Fin (r + 1) → L := fun i => towerLinearFormOfEmb v θ (e_emb i)
  let b₀ : Fin (r + 1) → L := Pi.single (Fin.last r) (1 : L)
  obtain ⟨hfac, hgyory⟩ := towerNormForm_factored_and_connected hr hd v hθ
  obtain ⟨C₀, C₁, hC₀, hC₁, hbound⟩ :=
    factored_map_projective_sunit_subexponential (towerNormForm v θ) (1 : L) ℒ (fun _ => 1) {b₀}
      hfac hgyory
  refine ⟨C₀, C₁, hC₀, hC₁, fun S x hx_int hunit hx_last => hbound S x hx_int hunit ?_⟩
  intro b hb
  rw [Finset.mem_singleton] at hb
  rw [hb]
  unfold evalLinearForm
  rw [Finset.sum_eq_single (Fin.last r)]
  · simp [b₀, hx_last]
  · intro w _ hw
    simp [b₀, Pi.single_eq_of_ne hw]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- **Sub-Exponential Affine Multi-Component Tower Norm-Form Theorem
(Improving Bugeaud–Győry 1996 and Győry 2019 `arXiv:1901.11289v1`, Theorem 3 & Corollary 4 in
the `|S| ≥ 3` Siegel-Conductor Regime)**:
For any tower of algebraic number fields `K ⊆ F ⊆ M` with `[F : K] = r ≥ 1`, `[M : F] ≥ 3`,
`K`-basis `v : Module.Basis (Fin r) K F`, and relative primitive generator `θ ∈ M` (`F(θ) = M`),
there exist `C₀, C₁ > 0` (independent of `S`, `δ`, and `x`) such that every `S`-integral solution
`x : Fin (r + 1) → K` to `N_{M/K}(∑_{u < r} x_u v_u + x_r θ) = δ` (`δ ∈ K \ {0}`) with
`x (Fin.last r) ≠ 0` satisfies
`max_w h_K(x_w) ≤ C₀ * (1 + h_K(δ)) * exp(C₁ * subexpPsi (max (siegelLogConductor S + 2 * h_K(δ)) 16))`. -/
theorem tower_norm_form_affine_subexponential
    {K F M : Type*} [Field K] [NumberField K] [Field F] [NumberField F]
    [Field M] [NumberField M]
    [Algebra K F] [Algebra F M] [Algebra K M] [IsScalarTower K F M]
    {r : ℕ} (hr : 1 ≤ r) (hd : 3 ≤ Module.finrank F M)
    (v : Module.Basis (Fin r) K F) {θ : M}
    (hθ : IntermediateField.adjoin F ({θ} : Set M) = ⊤) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) {δ : K}, δ ≠ 0 →
        ∀ (x : Fin (r + 1) → K),
          (∀ w : Fin (r + 1), IsSIntegral S (x w)) →
          towerNormForm v θ x = δ →
          x (Fin.last r) ≠ 0 →
          let W_δ := max (siegelLogConductor S + 2 * absoluteLogHeight δ) 16
          ∀ w : Fin (r + 1),
            absoluteLogHeight (x w) ≤
              C₀ * (1 + absoluteLogHeight δ) * Real.exp (C₁ * subexpPsi W_δ) := by
  let L := NormalClosureSplit K M
  let n := Fintype.card (M →ₐ[K] L)
  let e_emb : Fin n ≃ (M →ₐ[K] L) := (Fintype.equivFin (M →ₐ[K] L)).symm
  let ℒ : Fin n → Fin (r + 1) → L := fun i => towerLinearFormOfEmb v θ (e_emb i)
  let b₀ : Fin (r + 1) → L := Pi.single (Fin.last r) (1 : L)
  obtain ⟨hfac, hgyory⟩ := towerNormForm_factored_and_connected hr hd v hθ
  obtain ⟨C₀, C₁, hC₀, hC₁, hbound⟩ :=
    factored_map_affine_subexponential (towerNormForm v θ) (1 : L) ℒ (fun _ => 1) {b₀}
      hfac hgyory
  refine ⟨C₀, C₁, hC₀, hC₁, fun S δ hδ x hx_int hFx hx_last =>
    hbound S hδ x hx_int hFx ?_⟩
  intro b hb
  rw [Finset.mem_singleton] at hb
  rw [hb]
  unfold evalLinearForm
  rw [Finset.sum_eq_single (Fin.last r)]
  · simp [b₀, hx_last]
  · intro w _ hw
    simp [b₀, Pi.single_eq_of_ne hw]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-! ## Section 3: Single-Component Relative Discriminant-Form and Monogenic `S`-Order Bounds -/

/-- Element `α(x₀, x) = x₀ + ∑_{u=0}^{m-1} x_u ω_{u+1} ∈ M` parametrized by a `K`-shift `x₀ ∈ K`
and the `m` non-constant coordinates `x : Fin m → K` with respect to a `K`-basis
`ω : Fin (m + 1) → M` satisfying `ω 0 = 1`. -/
noncomputable def basisShiftedElem
    {K M : Type*} [Field K] [Field M] [Algebra K M] {m : ℕ}
    (ω : Module.Basis (Fin (m + 1)) K M) (x₀ : K) (x : Fin m → K) : M :=
  algebraMap K M x₀ + ∑ u : Fin m, algebraMap K M (x u) * ω u.succ

/-- Relative power-basis discriminant `D_{M/K}(1, α, α², …, α^m) ∈ K` of
`α = basisShiftedElem ω x₀ x`. -/
noncomputable def relativePowerDiscrForm
    {K M : Type*} [Field K] [Field M] [Algebra K M] {m : ℕ}
    (ω : Module.Basis (Fin (m + 1)) K M) (x₀ : K) (x : Fin m → K) : K :=
  Algebra.discr K (fun j : Fin (m + 1) => (basisShiftedElem ω x₀ x) ^ (j : ℕ))

private abbrev OrderedFinPairs (N : ℕ) : Type :=
  { p : Fin N × Fin N // p.1 < p.2 }

private noncomputable def discrRootDiffForm
    {K M : Type*} [Field K] [Field M] [Algebra K M] {m : ℕ}
    (ω : Module.Basis (Fin (m + 1)) K M)
    (e_emb : Fin (m + 1) ≃ (M →ₐ[K] NormalClosureSplit K M))
    (i j : Fin (m + 1)) : Fin m → NormalClosureSplit K M :=
  fun u => (e_emb j) (ω u.succ) - (e_emb i) (ω u.succ)

private lemma evalLinearForm_discrRootDiffForm
    {K M : Type*} [Field K] [Field M] [Algebra K M] {m : ℕ}
    (ω : Module.Basis (Fin (m + 1)) K M)
    (e_emb : Fin (m + 1) ≃ (M →ₐ[K] NormalClosureSplit K M))
    (i j : Fin (m + 1)) (x₀ : K) (x : Fin m → K) :
    evalLinearForm (discrRootDiffForm ω e_emb i j)
        (fun u => algebraMap K (NormalClosureSplit K M) (x u)) =
      (e_emb j) (basisShiftedElem ω x₀ x) - (e_emb i) (basisShiftedElem ω x₀ x) := by
  unfold evalLinearForm discrRootDiffForm basisShiftedElem
  rw [map_add, map_add, (e_emb j).commutes x₀, (e_emb i).commutes x₀,
    add_sub_add_left_eq_sub, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul, map_mul, (e_emb j).commutes (x u), (e_emb i).commutes (x u)]
  ring

private lemma algebraMap_relativePowerDiscrForm_eq_prod_pairs
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    {m : ℕ} (ω : Module.Basis (Fin (m + 1)) K M)
    (e_emb : Fin (m + 1) ≃ (M →ₐ[K] NormalClosureSplit K M))
    (x₀ : K) (x : Fin m → K) :
    algebraMap K (NormalClosureSplit K M) (relativePowerDiscrForm ω x₀ x) =
      ∏ p : OrderedFinPairs (m + 1),
        (evalLinearForm (discrRootDiffForm ω e_emb p.1.1 p.1.2)
          (fun u => algebraMap K (NormalClosureSplit K M) (x u))) ^ 2 := by
  let L := NormalClosureSplit K M
  let α : M := basisShiftedElem ω x₀ x
  have hdiscr :=
    algebraMap_discr_eq_det_pow_two_normalClosureSplit K M
      (fun j : Fin (m + 1) => α ^ (j : ℕ)) e_emb
  change algebraMap K L (relativePowerDiscrForm ω x₀ x) =
    (Matrix.of (fun j k : Fin (m + 1) => (e_emb k) (α ^ (j : ℕ)))).det ^ 2 at hdiscr
  have hmat_tr :
      (Matrix.of (fun j k : Fin (m + 1) => (e_emb k) (α ^ (j : ℕ))))ᵀ =
        Matrix.vandermonde (fun k : Fin (m + 1) => (e_emb k) α) := by
    ext k j
    simp [Matrix.vandermonde]
  have hdet :
      (Matrix.of (fun j k : Fin (m + 1) => (e_emb k) (α ^ (j : ℕ)))).det =
        ∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, ((e_emb j) α - (e_emb i) α) := by
    rw [← Matrix.det_transpose, hmat_tr, Matrix.det_vandermonde]
  rw [hdiscr, hdet]
  have hrew :
      (∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, ((e_emb j) α - (e_emb i) α)) ^ 2 =
        ∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i,
          (evalLinearForm (discrRootDiffForm ω e_emb i j)
            (fun u => algebraMap K L (x u))) ^ 2 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [evalLinearForm_discrRootDiffForm ω e_emb i j x₀ x]
  rw [hrew, Finset.prod_sigma']
  refine Finset.prod_bij
    (fun s hs => (⟨(s.1, s.2), by simpa [Finset.mem_sigma, Finset.mem_Ioi] using hs⟩ :
      OrderedFinPairs (m + 1)))
    (fun _ _ => Finset.mem_univ _)
    (fun a₁ _ a₂ _ h => by
      rcases a₁ with ⟨i₁, j₁⟩
      rcases a₂ with ⟨i₂, j₂⟩
      rcases Prod.mk.inj (congrArg Subtype.val h) with ⟨rfl, rfl⟩
      rfl)
    (fun p _ => ⟨⟨p.1.1, p.1.2⟩,
      by simp [Finset.mem_sigma, Finset.mem_Ioi, p.2],
      by ext <;> rfl⟩)
    (fun _ _ => rfl)

/-- **Exact `K`-Translation Invariance of the Relative Power Discriminant**:
Shifting `α` by any base-field scalar `x₀ ∈ K` leaves `D_{M/K}(1, α, …, α^m)` unchanged. -/
theorem relativePowerDiscrForm_translation_invariant
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    {m : ℕ} (ω : Module.Basis (Fin (m + 1)) K M) (x₀ : K) (x : Fin m → K) :
    relativePowerDiscrForm ω x₀ x = relativePowerDiscrForm ω 0 x := by
  let L := NormalClosureSplit K M
  have hcard : Fintype.card (M →ₐ[K] L) = m + 1 := by
    rw [card_algHom_normalClosureSplit K M, Module.finrank_eq_card_basis ω, Fintype.card_fin]
  let e_emb : Fin (m + 1) ≃ (M →ₐ[K] L) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
  apply (RingHom.injective (algebraMap K L))
  rw [algebraMap_relativePowerDiscrForm_eq_prod_pairs ω e_emb x₀ x,
    algebraMap_relativePowerDiscrForm_eq_prod_pairs ω e_emb 0 x]

private lemma triangleAdj_symm {L : Type*} [Field L] {m n : ℕ}
    {ℒ : Fin n → Fin m → L} {i j : Fin n} (h : TriangleAdj ℒ i j) :
    TriangleAdj ℒ j i := by
  rcases h with ⟨c, a₁, a₂, a₃, ha₁, ha₂, ha₃, hsum⟩
  refine ⟨c, a₂, a₁, a₃, ha₂, ha₁, ha₃, fun u => ?_⟩
  have hu := hsum u
  linear_combination hu

private lemma reflTransGen_triangleAdj_symm {L : Type*} [Field L] {m n : ℕ}
    {ℒ : Fin n → Fin m → L} {i j : Fin n}
    (h : Relation.ReflTransGen (TriangleAdj ℒ) i j) :
    Relation.ReflTransGen (TriangleAdj ℒ) j i := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    exact (Relation.ReflTransGen.single (triangleAdj_symm hbc)).trans ih

private lemma reflTransGen_triangle_to_gyory {L : Type*} [Field L] {m n : ℕ}
    {ℒ : Fin n → Fin m → L} {ℬ : Finset (Fin m → L)} {i j : Fin n}
    (h : Relation.ReflTransGen (TriangleAdj ℒ) i j) :
    Relation.ReflTransGen (fun a b => TriangleAdj ℒ a b ∨ BridgeAdj ℒ ℬ a b) i j := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    exact Relation.ReflTransGen.tail ih (Or.inl hbc)

private lemma relativePowerDiscrForm_div_factored_and_connected
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    {m : ℕ} (hm : 2 ≤ m) (ω : Module.Basis (Fin (m + 1)) K M) (hω0 : ω 0 = 1)
    {δ₀ : K} (hδ₀ : δ₀ ≠ 0) :
    let L := NormalClosureSplit K M
    let n_p := Fintype.card (OrderedFinPairs (m + 1))
    ∃ (c₀ : L) (ℒ : Fin n_p → Fin m → L),
      IsFactoredMap L (fun x => relativePowerDiscrForm ω 0 x / δ₀) c₀ ℒ (fun _ => 2) ∧
        IsGyoryConnected ℒ ∅ := by
  intro L n_p
  have hcard : Fintype.card (M →ₐ[K] L) = m + 1 := by
    rw [card_algHom_normalClosureSplit K M, Module.finrank_eq_card_basis ω, Fintype.card_fin]
  let e_emb : Fin (m + 1) ≃ (M →ₐ[K] L) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
  let e_pair : Fin n_p ≃ OrderedFinPairs (m + 1) :=
    (Fintype.equivFin (OrderedFinPairs (m + 1))).symm
  let c₀ : L := (algebraMap K L δ₀)⁻¹
  have hc₀_ne : c₀ ≠ 0 :=
    inv_ne_zero ((map_ne_zero_iff (algebraMap K L) (RingHom.injective _)).mpr hδ₀)
  let ℒ : Fin n_p → Fin m → L :=
    fun q => discrRootDiffForm ω e_emb (e_pair q).1.1 (e_pair q).1.2
  refine ⟨c₀, ℒ, ⟨hc₀_ne, fun _ => by norm_num, ?_⟩, ?_⟩
  · intro x
    rw [map_div₀, div_eq_inv_mul,
      algebraMap_relativePowerDiscrForm_eq_prod_pairs ω e_emb 0 x]
    unfold evalFactoredDecomposable
    congr 1
    rw [← Equiv.prod_comp e_pair]
  · let idx1 : Fin (m + 1) := ⟨1, by omega⟩
    have h01 : (0 : Fin (m + 1)) < idx1 := by simp [Fin.lt_def, idx1]
    let p₀ : OrderedFinPairs (m + 1) := ⟨(0, idx1), h01⟩
    let q₀ : Fin n_p := e_pair.symm p₀
    have hnonempty : Nonempty (Fin n_p) := ⟨q₀⟩
    -- 1. Full dual rank m via span_diff_cols_eq_top_of_det_ne_zero_top_row_one
    have hspan : Submodule.span L (Set.range ℒ) = ⊤ := by
      let E : Matrix (Fin (m + 1)) (Fin (m + 1)) L :=
        Matrix.of fun r k : Fin (m + 1) => (e_emb k) (ω r)
      have hdet : E.det ≠ 0 := by
        intro h0
        have hdiscr := algebraMap_discr_eq_det_pow_two_normalClosureSplit K M ω e_emb
        change algebraMap K L (Algebra.discr K ω) = E.det ^ 2 at hdiscr
        rw [h0, zero_pow (by norm_num : 2 ≠ 0)] at hdiscr
        have : FiniteDimensional K M := finiteDimensional_of_numberField_tower K M
        exact Algebra.discr_not_zero_of_basis K ω
          ((RingHom.injective (algebraMap K L)) (hdiscr.trans (map_zero _).symm))
      have htop : ∀ k : Fin (m + 1), E 0 k = 1 := by
        intro k
        change (e_emb k) (ω 0) = 1
        rw [hω0, map_one]
      refine span_diff_cols_eq_top_of_det_ne_zero_top_row_one hdet htop fun j => ?_
      let p_j : OrderedFinPairs (m + 1) := ⟨(0, j.succ), Fin.succ_pos j⟩
      let q_j : Fin n_p := e_pair.symm p_j
      have hℒ_eq : ℒ q_j = fun u : Fin m => E u.succ j.succ - E u.succ 0 := by
        dsimp only [ℒ, q_j]
        rw [e_pair.apply_symm_apply]
        rfl
      rw [← hℒ_eq]
      exact Submodule.subset_span ⟨q_j, rfl⟩
    -- 2. Single-component TriangleAdj connectedness (ℬ = ∅)
    have htri_triple :
        ∀ {a b c : Fin (m + 1)} (hab : a < b) (hbc : b < c),
          let q_ab := e_pair.symm ⟨(a, b), hab⟩
          let q_bc := e_pair.symm ⟨(b, c), hbc⟩
          let q_ac := e_pair.symm ⟨(a, c), hab.trans hbc⟩
          TriangleAdj ℒ q_ab q_ac ∧ TriangleAdj ℒ q_ab q_bc := by
      intro a b c hab hbc q_ab q_bc q_ac
      have hab_eq : e_pair q_ab = ⟨(a, b), hab⟩ := e_pair.apply_symm_apply _
      have hbc_eq : e_pair q_bc = ⟨(b, c), hbc⟩ := e_pair.apply_symm_apply _
      have hac_eq : e_pair q_ac = ⟨(a, c), hab.trans hbc⟩ := e_pair.apply_symm_apply _
      constructor
      · refine ⟨q_bc, 1, -1, 1, one_ne_zero, neg_ne_zero.mpr one_ne_zero, one_ne_zero, fun u => ?_⟩
        dsimp only [ℒ]
        rw [hab_eq, hbc_eq, hac_eq]
        unfold discrRootDiffForm
        ring
      · refine ⟨q_ac, 1, 1, -1, one_ne_zero, one_ne_zero, neg_ne_zero.mpr one_ne_zero, fun u => ?_⟩
        dsimp only [ℒ]
        rw [hab_eq, hbc_eq, hac_eq]
        unfold discrRootDiffForm
        ring
    have hconn_from_q₀ :
        ∀ q : Fin n_p, Relation.ReflTransGen (TriangleAdj ℒ) q₀ q := by
      intro q
      have hrow0 :
          ∀ (c : Fin (m + 1)) (h0c : (0 : Fin (m + 1)) < c),
            Relation.ReflTransGen (TriangleAdj ℒ) q₀ (e_pair.symm ⟨(0, c), h0c⟩) := by
        intro c h0c
        by_cases hc1 : c = idx1
        · subst hc1
          exact Relation.ReflTransGen.refl
        · have h1c : idx1 < c := by
            have h0lt : 0 < c.val := h0c
            have hne1 : c.val ≠ 1 := fun h => hc1 (Fin.ext h)
            exact Fin.mk_lt_mk.mpr (by omega)
          exact Relation.ReflTransGen.single (htri_triple h01 h1c).1
      rcases hp : e_pair q with ⟨⟨a, b⟩, hab⟩
      have hq_eq : q = e_pair.symm ⟨(a, b), hab⟩ := by
        apply e_pair.injective
        rw [hp, e_pair.apply_symm_apply]
      rw [hq_eq]
      by_cases ha0 : a = 0
      · subst ha0
        exact hrow0 b hab
      · have h0a : (0 : Fin (m + 1)) < a := Fin.pos_iff_ne_zero.mpr ha0
        have hstep1 := hrow0 a h0a
        have hstep2 :
            TriangleAdj ℒ (e_pair.symm ⟨(0, a), h0a⟩) (e_pair.symm ⟨(a, b), hab⟩) :=
          (htri_triple h0a hab).2
        exact Relation.ReflTransGen.tail hstep1 hstep2
    refine ⟨hnonempty, hspan, fun q₁ q₂ => ?_⟩
    have h1 : Relation.ReflTransGen (TriangleAdj ℒ) q₁ q₀ :=
      reflTransGen_triangleAdj_symm (hconn_from_q₀ q₁)
    exact reflTransGen_triangle_to_gyory (h1.trans (hconn_from_q₀ q₂))

/-- **Sub-Exponential Projective `S`-Unit Relative Discriminant-Form Theorem
(Improving Evertse–Győry 2017, Chapters 6 & 8 in the `|S| ≥ 3` Siegel-Conductor Regime)**:
For any extension of algebraic number fields `M / K` of relative degree `m + 1 ≥ 3` (`2 ≤ m`),
any `K`-basis `ω : Module.Basis (Fin (m + 1)) K M` with `ω 0 = 1`, and any nonzero scalar
`δ₀ ∈ K \ {0}`, there exist `C₀, C₁ > 0` (independent of `S`, `x₀`, and `x`) such that for every
finite set of places `S : Finset (FinitePlace K)`, every shift `x₀ : K`, and every `S`-integral
tuple `x : Fin m → K` satisfying `D_{M/K}(1, α, …, α^m) / δ₀ ∈ 𝓞_{K, S}ˣ`
(`α = x₀ + ∑_{u=0}^{m-1} x_u ω_{u+1}`),
`Height.logHeight x / [K : ℚ] ≤ C₀ * exp(C₁ * subexpPsi (max (siegelLogConductor S) 16))`. -/
theorem discriminant_form_projective_sunit_subexponential
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    {m : ℕ} (hm : 2 ≤ m) (ω : Module.Basis (Fin (m + 1)) K M) (hω0 : ω 0 = 1)
    {δ₀ : K} (hδ₀ : δ₀ ≠ 0) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) (x₀ : K) (x : Fin m → K),
        (∀ u : Fin m, IsSIntegral S (x u)) →
        IsSUnit S (relativePowerDiscrForm ω x₀ x / δ₀) →
        let W₀ := max (siegelLogConductor S) 16
        Height.logHeight x / (Module.finrank ℚ K : ℝ) ≤
          C₀ * Real.exp (C₁ * subexpPsi W₀) := by
  obtain ⟨c₀, ℒ, hfac, hgyory⟩ :=
    relativePowerDiscrForm_div_factored_and_connected hm ω hω0 hδ₀
  obtain ⟨C₀, C₁, hC₀, hC₁, hbound⟩ :=
    factored_map_projective_sunit_subexponential
      (fun x => relativePowerDiscrForm ω 0 x / δ₀) c₀ ℒ (fun _ => 2) ∅ hfac hgyory
  refine ⟨C₀, C₁, hC₀, hC₁, fun S x₀ x hx_int hunit => ?_⟩
  rw [relativePowerDiscrForm_translation_invariant ω x₀ x] at hunit
  exact hbound S x hx_int hunit (by simp)

/-- **Sub-Exponential Projective `S`-Unit Bound for Monogenic `S`-Order / Index-Form Generators**:
Specializing `discriminant_form_projective_sunit_subexponential` to `δ₀ = D_{M/K}(ω) ≠ 0` bounds the
projective height of `(x₁, …, xₘ)` whenever the squared index ratio
`I(x)² = D_{M/K}(1, α, …, α^m) / D_{M/K}(ω)` is an `S`-unit — covering all monogenic `S`-order
generators `𝓞_{M, S} = 𝓞_{K, S}[α]` even though `D_{M/K}(1, α, …, α^m)` varies over unbounded
`S`-units. -/
theorem monogenic_sOrder_index_projective_subexponential
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    {m : ℕ} (hm : 2 ≤ m) (ω : Module.Basis (Fin (m + 1)) K M) (hω0 : ω 0 = 1) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) (x₀ : K) (x : Fin m → K),
        (∀ u : Fin m, IsSIntegral S (x u)) →
        IsSUnit S (relativePowerDiscrForm ω x₀ x / Algebra.discr K ω) →
        let W₀ := max (siegelLogConductor S) 16
        Height.logHeight x / (Module.finrank ℚ K : ℝ) ≤
          C₀ * Real.exp (C₁ * subexpPsi W₀) := by
  have : FiniteDimensional K M := finiteDimensional_of_numberField_tower K M
  exact discriminant_form_projective_sunit_subexponential hm ω hω0
    (Algebra.discr_not_zero_of_basis K ω)

/-- **Sub-Exponential Affine Relative Discriminant-Form Equation Theorem**:
For any extension of algebraic number fields `M / K` of relative degree `m + 1 ≥ 3` (`2 ≤ m`) and
any `K`-basis `ω : Module.Basis (Fin (m + 1)) K M` with `ω 0 = 1`, there exist `C₀, C₁ > 0`
(independent of `S`, `δ`, `x₀`, and `x`) such that every `S`-integral tuple `x : Fin m → K` and
arbitrary shift `x₀ : K` solving `D_{M/K}(1, α, …, α^m) = δ` (`δ ∈ K \ {0}`) satisfies
`max_u h_K(x_u) ≤ C₀ * (1 + h_K(δ)) * exp(C₁ * subexpPsi (max (siegelLogConductor S + 2 * h_K(δ)) 16))`. -/
theorem discriminant_form_affine_subexponential
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    {m : ℕ} (hm : 2 ≤ m) (ω : Module.Basis (Fin (m + 1)) K M) (hω0 : ω 0 = 1) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) {δ : K}, δ ≠ 0 →
        ∀ (x₀ : K) (x : Fin m → K),
          (∀ u : Fin m, IsSIntegral S (x u)) →
          relativePowerDiscrForm ω x₀ x = δ →
          let W_δ := max (siegelLogConductor S + 2 * absoluteLogHeight δ) 16
          ∀ u : Fin m,
            absoluteLogHeight (x u) ≤
              C₀ * (1 + absoluteLogHeight δ) * Real.exp (C₁ * subexpPsi W_δ) := by
  obtain ⟨c₀, ℒ, hfac, hgyory⟩ :=
    relativePowerDiscrForm_div_factored_and_connected hm ω hω0 (one_ne_zero : (1 : K) ≠ 0)
  have hfac1 : IsFactoredMap (NormalClosureSplit K M)
      (fun x => relativePowerDiscrForm ω 0 x) c₀ ℒ (fun _ => 2) := by
    refine ⟨hfac.c₀_ne_zero, hfac.pos_exp, fun x => ?_⟩
    have hm := hfac.map_eval x
    rwa [div_one] at hm
  obtain ⟨C₀, C₁, hC₀, hC₁, hbound⟩ :=
    factored_map_affine_subexponential
      (fun x => relativePowerDiscrForm ω 0 x) c₀ ℒ (fun _ => 2) ∅ hfac1 hgyory
  refine ⟨C₀, C₁, hC₀, hC₁, fun S δ hδ x₀ x hx_int hFx => ?_⟩
  rw [relativePowerDiscrForm_translation_invariant ω x₀ x] at hFx
  exact hbound S hδ x hx_int hFx (by simp)

/-! ## Section 4: Constructive Sharpness and Non-Vacuity Certificates -/

private lemma log_nat_le_absoluteLogHeight_rat {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ absoluteLogHeight (n : ℚ) := by
  have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [← absoluteLogHeight_inv (n : ℚ)]
  obtain ⟨m, hm_ne, hm_le, hm_int⟩ := NumberField.exists_nat_le_mulHeight₁ ((n : ℚ)⁻¹)
  obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ)).mp hm_int
  have hmul_q : (z : ℚ) * (n : ℚ) = (m : ℚ) := by
    have hz' : (z : ℚ) = (m : ℚ) * (n : ℚ)⁻¹ := hz
    rw [hz', inv_mul_cancel_right₀ hn_ne]
  have hmul_z : z * (n : ℤ) = (m : ℤ) := by exact_mod_cast hmul_q
  have hdvd : (n : ℤ) ∣ (m : ℤ) := ⟨z, by linarith⟩
  have hnm : n ≤ m := by
    have hle_z : (n : ℤ) ≤ (m : ℤ) := Int.le_of_dvd (by omega : (0 : ℤ) < (m : ℤ)) hdvd
    exact_mod_cast hle_z
  have hreal : (n : ℝ) ≤ Height.mulHeight₁ ((n : ℚ)⁻¹) :=
    (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ)).trans hm_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog := Real.log_le_log hn_pos hreal
  rw [← Height.logHeight₁_eq_log_mulHeight₁] at hlog
  unfold absoluteLogHeight
  rw [Module.finrank_self ℚ, Nat.cast_one, div_one]
  exact hlog

private lemma irreducible_of_natDegree_two_or_three_no_root
    {K : Type*} [Field K] {p : K[X]}
    (hdeg : p.natDegree = 2 ∨ p.natDegree = 3)
    (hnoroot : ∀ a : K, p.eval a ≠ 0) :
    Irreducible p := by
  have hp_ne : p ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have hnot_unit : ¬ IsUnit p := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hnot_unit, fun g h hpgh => ?_⟩
  have hg_ne : g ≠ 0 := fun hg0 => hp_ne (by rw [hpgh, hg0, zero_mul])
  have hh_ne : h ≠ 0 := fun hh0 => hp_ne (by rw [hpgh, hh0, mul_zero])
  have hsum : p.natDegree = g.natDegree + h.natDegree := by
    rw [hpgh, Polynomial.natDegree_mul hg_ne hh_ne]
  by_cases hgu : IsUnit g
  · exact Or.inl hgu
  · by_cases hhu : IsUnit h
    · exact Or.inr hhu
    · have hg_pos : 1 ≤ g.natDegree := by
        by_contra hlt
        have hg0 : g.natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hg0] at hgu hg_ne
        have hc : g.coeff 0 ≠ 0 := fun hc => hg_ne (by simp [hc])
        exact hgu (IsUnit.map Polynomial.C (Ne.isUnit hc))
      have hh_pos : 1 ≤ h.natDegree := by
        by_contra hlt
        have hh0 : h.natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hh0] at hhu hh_ne
        have hc : h.coeff 0 ≠ 0 := fun hc => hh_ne (by simp [hc])
        exact hhu (IsUnit.map Polynomial.C (Ne.isUnit hc))
      have hone : g.natDegree = 1 ∨ h.natDegree = 1 := by omega
      have hex_root : ∀ {q : K[X]}, q ≠ 0 → q.natDegree = 1 → ∃ a : K, q.eval a = 0 := by
        intro q hq_ne hq1
        have hq_eq := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hq1)
        have hc1_ne : q.coeff 1 ≠ 0 := by
          intro hc1
          rw [hc1, map_zero, zero_mul, zero_add] at hq_eq
          rw [hq_eq, Polynomial.natDegree_C] at hq1
          omega
        refine ⟨- q.coeff 0 / q.coeff 1, ?_⟩
        have heval := congrArg (Polynomial.eval (- q.coeff 0 / q.coeff 1)) hq_eq
        rw [heval]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        field_simp [hc1_ne]
        ring
      rcases hone with hg1 | hh1
      · obtain ⟨a, ha⟩ := hex_root hg_ne hg1
        exact False.elim (hnoroot a (by rw [hpgh, Polynomial.eval_mul, ha, zero_mul]))
      · obtain ⟨a, ha⟩ := hex_root hh_ne hh1
        exact False.elim (hnoroot a (by rw [hpgh, Polynomial.eval_mul, ha, mul_zero]))

private lemma rat_sq_ne_two (a : ℚ) : a ^ 2 ≠ 2 := by
  intro h
  have hden_ne : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_nz
  have hq : (a.num : ℚ) ^ 2 = 2 * (a.den : ℚ) ^ 2 := by
    have ha : a = (a.num : ℚ) / (a.den : ℚ) := (Rat.num_div_den a).symm
    rw [ha, div_pow] at h
    field_simp [hden_ne] at h
    linarith
  have hz : a.num ^ 2 = 2 * (a.den : ℤ) ^ 2 := by exact_mod_cast hq
  have hdvd_num : (2 : ℤ) ∣ a.num := by
    have hmod : a.num % 2 = 0 ∨ a.num % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · exact Int.dvd_of_emod_eq_zero h0
    · have : (a.num ^ 2) % 2 = 1 := by
        have hdecomp : a.num = 2 * (a.num / 2) + 1 := by omega
        have hsq : a.num ^ 2 = 2 * (2 * (a.num / 2) ^ 2 + 2 * (a.num / 2)) + 1 := by
          calc a.num ^ 2 = (2 * (a.num / 2) + 1) ^ 2 := by rw [← hdecomp]
            _ = 2 * (2 * (a.num / 2) ^ 2 + 2 * (a.num / 2)) + 1 := by ring
        omega
      omega
  rcases hdvd_num with ⟨k, hk⟩
  have hden_sq : (a.den : ℤ) ^ 2 = 2 * k ^ 2 := by
    rw [hk] at hz; linarith
  have hdvd_den_z : (2 : ℤ) ∣ (a.den : ℤ) := by
    have hmod : (a.den : ℤ) % 2 = 0 ∨ (a.den : ℤ) % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · exact Int.dvd_of_emod_eq_zero h0
    · have : ((a.den : ℤ) ^ 2) % 2 = 1 := by
        have hdecomp : (a.den : ℤ) = 2 * ((a.den : ℤ) / 2) + 1 := by omega
        have hsq : (a.den : ℤ) ^ 2 =
            2 * (2 * ((a.den : ℤ) / 2) ^ 2 + 2 * ((a.den : ℤ) / 2)) + 1 := by
          calc (a.den : ℤ) ^ 2 = (2 * ((a.den : ℤ) / 2) + 1) ^ 2 := by rw [← hdecomp]
            _ = 2 * (2 * ((a.den : ℤ) / 2) ^ 2 + 2 * ((a.den : ℤ) / 2)) + 1 := by ring
        omega
      omega
  have hdvd_abs : 2 ∣ a.num.natAbs := by
    have : (2 : ℤ) ∣ a.num := ⟨k, hk⟩
    exact Int.natAbs_dvd_natAbs.mpr this
  have hdvd_den : 2 ∣ a.den := Int.ofNat_dvd.mp hdvd_den_z
  have h1 : 2 ∣ Nat.gcd a.num.natAbs a.den := Nat.dvd_gcd hdvd_abs hdvd_den
  rw [a.reduced] at h1
  omega

private lemma rat_cube_ne_two (a : ℚ) : a ^ 3 ≠ 2 := by
  intro h
  have hden_ne : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_nz
  have hq : (a.num : ℚ) ^ 3 = 2 * (a.den : ℚ) ^ 3 := by
    have ha : a = (a.num : ℚ) / (a.den : ℚ) := (Rat.num_div_den a).symm
    rw [ha, div_pow] at h
    field_simp [hden_ne] at h
    linarith
  have hz : a.num ^ 3 = 2 * (a.den : ℤ) ^ 3 := by exact_mod_cast hq
  have hdvd_num : (2 : ℤ) ∣ a.num := by
    have hmod : a.num % 2 = 0 ∨ a.num % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · exact Int.dvd_of_emod_eq_zero h0
    · have : (a.num ^ 3) % 2 = 1 := by
        have hdecomp : a.num = 2 * (a.num / 2) + 1 := by omega
        have hcb : a.num ^ 3 =
            2 * (4 * (a.num / 2) ^ 3 + 6 * (a.num / 2) ^ 2 + 3 * (a.num / 2)) + 1 := by
          calc a.num ^ 3 = (2 * (a.num / 2) + 1) ^ 3 := by rw [← hdecomp]
            _ = 2 * (4 * (a.num / 2) ^ 3 + 6 * (a.num / 2) ^ 2 + 3 * (a.num / 2)) + 1 := by ring
        omega
      omega
  rcases hdvd_num with ⟨k, hk⟩
  have hden_cb : (a.den : ℤ) ^ 3 = 4 * k ^ 3 := by
    rw [hk] at hz; linarith
  have hdvd_den_z : (2 : ℤ) ∣ (a.den : ℤ) := by
    have hmod : (a.den : ℤ) % 2 = 0 ∨ (a.den : ℤ) % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · exact Int.dvd_of_emod_eq_zero h0
    · have : ((a.den : ℤ) ^ 3) % 2 = 1 := by
        have hdecomp : (a.den : ℤ) = 2 * ((a.den : ℤ) / 2) + 1 := by omega
        have hcb : (a.den : ℤ) ^ 3 =
            2 * (4 * ((a.den : ℤ) / 2) ^ 3 + 6 * ((a.den : ℤ) / 2) ^ 2 +
              3 * ((a.den : ℤ) / 2)) + 1 := by
          calc (a.den : ℤ) ^ 3 = (2 * ((a.den : ℤ) / 2) + 1) ^ 3 := by rw [← hdecomp]
            _ = 2 * (4 * ((a.den : ℤ) / 2) ^ 3 + 6 * ((a.den : ℤ) / 2) ^ 2 +
                  3 * ((a.den : ℤ) / 2)) + 1 := by ring
        omega
      omega
  have hdvd_abs : 2 ∣ a.num.natAbs := Int.natAbs_dvd_natAbs.mpr ⟨k, hk⟩
  have hdvd_den : 2 ∣ a.den := Int.ofNat_dvd.mp hdvd_den_z
  have h1 : 2 ∣ Nat.gcd a.num.natAbs a.den := Nat.dvd_gcd hdvd_abs hdvd_den
  rw [a.reduced] at h1
  omega

private lemma adjoinRoot_adjoin_eq_top
    {K : Type*} [Field K] {f : K[X]} [Fact (Irreducible f)] :
    IntermediateField.adjoin K ({AdjoinRoot.root f} : Set (AdjoinRoot f)) = ⊤ := by
  have hf_ne : f ≠ 0 := (Fact.out : Irreducible f).ne_zero
  let pb := AdjoinRoot.powerBasis hf_ne
  rw [eq_top_iff]
  intro z _
  rw [← pb.basis.sum_repr z]
  refine Subalgebra.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def, pb.basis_eq_pow i, AdjoinRoot.powerBasis_gen]
  exact mul_mem (IntermediateField.algebraMap_mem _ _)
    (pow_mem (IntermediateField.mem_adjoin_simple_self K (AdjoinRoot.root f)) _)

private def pellPair : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => (3 * (pellPair k).1 + 4 * (pellPair k).2,
              2 * (pellPair k).1 + 3 * (pellPair k).2)

private lemma pellPair_spec (k : ℕ) :
    (pellPair k).1 ^ 2 - 2 * (pellPair k).2 ^ 2 = 1 ∧
      (3 : ℤ) ^ k ≤ (pellPair k).1 ∧
      0 ≤ (pellPair k).2 := by
  induction k with
  | zero => simp [pellPair]
  | succ k ih =>
    rcases ih with ⟨hpell, hp, hq⟩
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [pellPair]
      linear_combination hpell
    · dsimp only [pellPair]
      rw [pow_succ']
      linarith
    · dsimp only [pellPair]
      have : (0 : ℤ) ≤ (3 : ℤ) ^ k := by positivity
      linarith

private lemma pellPair_snd_ge (k : ℕ) (hk : 1 ≤ k) :
    2 * (3 : ℤ) ^ (k - 1) ≤ (pellPair k).2 := by
  cases k with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel, pellPair]
    rcases pellPair_spec m with ⟨_, hp, hq⟩
    linarith

set_option linter.style.haveILetI false in
/-- **Sharp Sextic Pell Counterexample and Non-Vacuity for Multi-Component Tower Norm Forms**:
Constructs the sextic tower `ℚ ⊂ F = ℚ(√2) ⊂ M = ℚ(√2, ∛2)` (`r = 2`, `[M : F] = 3`, `m = 3`),
`ℚ`-basis `v : Module.Basis (Fin 2) ℚ F`, and primitive generator `θ = ∛2 ∈ M` satisfying all
hypotheses of `tower_norm_form_projective_sunit_subexponential` and
`tower_norm_form_affine_subexponential`, and establishes:
1. **Non-Vacuity (`x₃ ≠ 0`)**: an `∅`-integral (`ℤ`-integral) witness `x_pos` with
   `x_pos (Fin.last 2) ≠ 0` and `towerNormForm v θ x_pos ≠ 0`;
2. **Sharp Bridge Necessity (`x₃ = 0`)**: an infinite `ℤ`-integral Pell family `x_pell k` at
   `S = ∅` (`siegelLogConductor ∅ = 0`) with `x_pell k (Fin.last 2) = 0` and
   `towerNormForm v θ (x_pell k) = 1` whose affine coordinate height and normalized projective
   tuple height both grow at least linearly in `k`, refuting both affine and projective height
   bounds when Győry's bridge hypothesis `x (Fin.last r) ≠ 0` is dropped. -/
theorem sextic_pell_tower_norm_form_bridge_sharpness :
    ∃ (F M : Type) (_ : Field F) (_ : NumberField F) (_ : Field M) (_ : NumberField M)
      (_ : Algebra ℚ F) (_ : Algebra F M) (_ : Algebra ℚ M) (_ : IsScalarTower ℚ F M)
      (v : Module.Basis (Fin 2) ℚ F) (θ : M),
      3 ≤ Module.finrank F M ∧
      IntermediateField.adjoin F ({θ} : Set M) = ⊤ ∧
      (∃ x_pos : Fin 3 → ℚ,
        (∀ w : Fin 3, IsSIntegral ∅ (x_pos w)) ∧
        x_pos (Fin.last 2) ≠ 0 ∧
        towerNormForm v θ x_pos ≠ 0) ∧
      (∃ x_pell : ℕ → Fin 3 → ℚ,
        ∀ k : ℕ, 1 ≤ k →
          (∀ w : Fin 3, IsSIntegral ∅ (x_pell k w)) ∧
          x_pell k (Fin.last 2) = 0 ∧
          towerNormForm v θ (x_pell k) = 1 ∧
          IsSUnit ∅ (towerNormForm v θ (x_pell k)) ∧
          (k : ℝ) * Real.log 3 ≤ absoluteLogHeight (x_pell k 0) ∧
          ((k - 1 : ℕ) : ℝ) * Real.log 3 + Real.log 2 ≤
            Height.logHeight (x_pell k) / (Module.finrank ℚ ℚ : ℝ)) := by
  let f₂ : ℚ[X] := Polynomial.X ^ 2 - Polynomial.C 2
  have hf₂_deg : f₂.natDegree = 2 := by
    dsimp only [f₂]
    compute_degree!
  have hf₂_irr : Irreducible f₂ := by
    refine irreducible_of_natDegree_two_or_three_no_root (Or.inl hf₂_deg) fun a => ?_
    dsimp only [f₂]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.mpr (rat_sq_ne_two a)
  haveI hfact_f₂ : Fact (Irreducible f₂) := ⟨hf₂_irr⟩
  let F : Type := AdjoinRoot f₂
  let pb₂ : PowerBasis ℚ F := AdjoinRoot.powerBasis hf₂_irr.ne_zero
  have hdim₂ : pb₂.dim = 2 := by
    dsimp only [pb₂]
    rw [AdjoinRoot.powerBasis_dim, hf₂_deg]
  haveI hfd_QF : FiniteDimensional ℚ F := pb₂.finite
  haveI hnf_F : NumberField F := {}
  let v : Module.Basis (Fin 2) ℚ F := pb₂.basis.reindex (finCongr hdim₂)
  let r₂ : F := AdjoinRoot.root f₂
  have hr₂_sq : r₂ ^ 2 = 2 := by
    have hroot : Polynomial.aeval r₂ f₂ = 0 :=
      (AdjoinRoot.aeval_eq f₂).trans AdjoinRoot.mk_self
    dsimp only [f₂] at hroot
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at hroot
    exact sub_eq_zero.mp hroot
  have hv0 : v 0 = 1 := by
    dsimp only [v]
    rw [Module.Basis.reindex_apply, finCongr_symm, pb₂.basis_eq_pow]
    simp
  have hv1 : v 1 = r₂ := by
    dsimp only [v]
    rw [Module.Basis.reindex_apply, finCongr_symm, pb₂.basis_eq_pow]
    simp [pb₂, r₂, AdjoinRoot.powerBasis_gen]
  -- Irreducibility of f₃ = X^3 - 2 over F = ℚ(√2)
  let f₃ : F[X] := Polynomial.X ^ 3 - Polynomial.C 2
  have hf₃_deg : f₃.natDegree = 3 := by
    dsimp only [f₃]
    compute_degree!
  have hf₃_irr : Irreducible f₃ := by
    refine irreducible_of_natDegree_two_or_three_no_root (Or.inr hf₃_deg) fun α => ?_
    dsimp only [f₃]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    intro hsub
    have hα_cb : α ^ 3 = 2 := sub_eq_zero.mp hsub
    let a : ℚ := v.repr α 0
    let b : ℚ := v.repr α 1
    have hα_decomp : α = algebraMap ℚ F a + algebraMap ℚ F b * r₂ := by
      have hs := (v.sum_repr α).symm
      rw [Fin.sum_univ_two, hv0, hv1] at hs
      simpa [a, b, Algebra.smul_def] using hs
    have hcb_expand :
        α ^ 3 =
          algebraMap ℚ F (a ^ 3 + 6 * a * b ^ 2) +
            algebraMap ℚ F (3 * a ^ 2 * b + 2 * b ^ 3) * r₂ := by
      rw [hα_decomp]
      have hmap2 : (2 : F) = algebraMap ℚ F 2 := by simp
      calc
        (algebraMap ℚ F a + algebraMap ℚ F b * r₂) ^ 3
            = (algebraMap ℚ F a) ^ 3 + 3 * (algebraMap ℚ F a) ^ 2 * (algebraMap ℚ F b) * r₂ +
                3 * (algebraMap ℚ F a) * (algebraMap ℚ F b) ^ 2 * r₂ ^ 2 +
                (algebraMap ℚ F b) ^ 3 * (r₂ ^ 2 * r₂) := by ring
        _ = (algebraMap ℚ F a) ^ 3 + 3 * (algebraMap ℚ F a) ^ 2 * (algebraMap ℚ F b) * r₂ +
              3 * (algebraMap ℚ F a) * (algebraMap ℚ F b) ^ 2 * algebraMap ℚ F 2 +
              (algebraMap ℚ F b) ^ 3 * (algebraMap ℚ F 2 * r₂) := by
              rw [hr₂_sq, hmap2]
        _ = algebraMap ℚ F (a ^ 3 + 6 * a * b ^ 2) +
              algebraMap ℚ F (3 * a ^ 2 * b + 2 * b ^ 3) * r₂ := by
              simp only [map_add, map_mul, map_pow, map_ofNat]
              ring
    have hlin_eq :
        (a ^ 3 + 6 * a * b ^ 2 - 2) • v 0 + (3 * a ^ 2 * b + 2 * b ^ 3) • v 1 = 0 := by
      rw [hv0, hv1, Algebra.smul_def, Algebra.smul_def, mul_one]
      have hdiff : α ^ 3 - 2 = 0 := sub_eq_zero.mpr hα_cb
      rw [hcb_expand] at hdiff
      simp only [map_sub, map_ofNat] at hdiff ⊢
      linear_combination hdiff
    have hrepr_zero := congrArg v.repr hlin_eq
    simp only [map_add, map_smul, Module.Basis.repr_self, map_zero] at hrepr_zero
    have hc1 : 3 * a ^ 2 * b + 2 * b ^ 3 = 0 := by
      have h1 := Finsupp.ext_iff.mp hrepr_zero 1
      simpa using h1
    have hc0 : a ^ 3 + 6 * a * b ^ 2 - 2 = 0 := by
      have h0 := Finsupp.ext_iff.mp hrepr_zero 0
      simpa using h0
    have hb0 : b = 0 := by
      have hfac : b * (3 * a ^ 2 + 2 * b ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hb | hpos
      · exact hb
      · nlinarith [sq_nonneg a, sq_nonneg b]
    rw [hb0] at hc0
    have ha3 : a ^ 3 = 2 := by linarith
    exact rat_cube_ne_two a ha3
  haveI hfact_f₃ : Fact (Irreducible f₃) := ⟨hf₃_irr⟩
  let M : Type := AdjoinRoot f₃
  let pb₃ : PowerBasis F M := AdjoinRoot.powerBasis hf₃_irr.ne_zero
  have hfinrank_FM : Module.finrank F M = 3 := by
    rw [pb₃.finrank]
    dsimp only [pb₃]
    rw [AdjoinRoot.powerBasis_dim, hf₃_deg]
  haveI hfd_FM : FiniteDimensional F M := pb₃.finite
  haveI hfd_QM : FiniteDimensional ℚ M := Module.Finite.trans F M
  haveI hcz_M : CharZero M :=
    ⟨fun a b h => Nat.cast_injective ((algebraMap ℚ M).injective (by simpa using h))⟩
  haveI hnf_M : NumberField M := {}
  let θ : M := AdjoinRoot.root f₃
  have hθ_cb : θ ^ 3 = 2 := by
    have hroot : Polynomial.aeval θ f₃ = 0 :=
      (AdjoinRoot.aeval_eq f₃).trans AdjoinRoot.mk_self
    dsimp only [f₃] at hroot
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at hroot
    exact sub_eq_zero.mp hroot
  have hθ_ne : θ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num : 3 ≠ 0)] at hθ_cb
    norm_num at hθ_cb
  have hθ_adjoin : IntermediateField.adjoin F ({θ} : Set M) = ⊤ := adjoinRoot_adjoin_eq_top
  -- Compute norm in F: N_{F/ℚ}(p + q r₂) = p^2 - 2 q^2
  have hnorm_F : ∀ p q : ℚ,
      Algebra.norm ℚ (algebraMap ℚ F p + algebraMap ℚ F q * r₂) = p ^ 2 - 2 * q ^ 2 := by
    intro p q
    let L₂ := NormalClosureSplit ℚ F
    have hcard₂ : Fintype.card (F →ₐ[ℚ] L₂) = 2 := by
      rw [card_algHom_normalClosureSplit ℚ F, pb₂.finrank, hdim₂]
    let e₂ : Fin 2 ≃ (F →ₐ[ℚ] L₂) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard₂])
    let σ₀ : F →ₐ[ℚ] L₂ := e₂ 0
    let σ₁ : F →ₐ[ℚ] L₂ := e₂ 1
    have hσ_ne : σ₀ ≠ σ₁ := fun h => by
      have : (0 : Fin 2) = 1 := e₂.injective h
      omega
    have hF_top : IntermediateField.adjoin ℚ ({r₂} : Set F) = ⊤ := adjoinRoot_adjoin_eq_top
    have hr_ne : σ₀ r₂ ≠ σ₁ r₂ := fun h =>
      hσ_ne (algHom_eq_of_eq_on_base_and_gen (F := ℚ) hF_top
        (fun y => by rw [σ₀.commutes, σ₁.commutes]) h)
    have hσ₀_sq : (σ₀ r₂) ^ 2 = 2 := by
      calc (σ₀ r₂) ^ 2 = σ₀ (r₂ ^ 2) := (map_pow σ₀ r₂ 2).symm
        _ = σ₀ 2 := by rw [hr₂_sq]
        _ = 2 := map_ofNat σ₀ 2
    have hσ₁_sq : (σ₁ r₂) ^ 2 = 2 := by
      calc (σ₁ r₂) ^ 2 = σ₁ (r₂ ^ 2) := (map_pow σ₁ r₂ 2).symm
        _ = σ₁ 2 := by rw [hr₂_sq]
        _ = 2 := map_ofNat σ₁ 2
    have hσ₁_neg : σ₁ r₂ = - σ₀ r₂ := by
      have hmul : (σ₀ r₂ - σ₁ r₂) * (σ₀ r₂ + σ₁ r₂) = 0 := by
        calc (σ₀ r₂ - σ₁ r₂) * (σ₀ r₂ + σ₁ r₂) = (σ₀ r₂) ^ 2 - (σ₁ r₂) ^ 2 := by ring
          _ = 2 - 2 := by rw [hσ₀_sq, hσ₁_sq]
          _ = 0 := sub_self _
      rcases mul_eq_zero.mp hmul with hsub | hadd
      · exact False.elim (hr_ne (sub_eq_zero.mp hsub))
      · exact eq_neg_of_add_eq_zero_right hadd
    let z : F := algebraMap ℚ F p + algebraMap ℚ F q * r₂
    apply (RingHom.injective (algebraMap ℚ L₂))
    rw [algebraMap_norm_eq_prod_normalClosureSplit ℚ F z, ← Equiv.prod_comp e₂,
      Fin.prod_univ_two]
    change σ₀ z * σ₁ z = algebraMap ℚ L₂ (p ^ 2 - 2 * q ^ 2)
    dsimp only [z]
    rw [map_add, map_mul, σ₀.commutes p, σ₀.commutes q,
      map_add, map_mul, σ₁.commutes p, σ₁.commutes q, hσ₁_neg]
    calc
      (algebraMap ℚ L₂ p + algebraMap ℚ L₂ q * σ₀ r₂) *
          (algebraMap ℚ L₂ p + algebraMap ℚ L₂ q * -σ₀ r₂)
          = (algebraMap ℚ L₂ p) ^ 2 - (algebraMap ℚ L₂ q) ^ 2 * (σ₀ r₂) ^ 2 := by ring
      _ = (algebraMap ℚ L₂ p) ^ 2 - (algebraMap ℚ L₂ q) ^ 2 * 2 := by rw [hσ₀_sq]
      _ = algebraMap ℚ L₂ (p ^ 2 - 2 * q ^ 2) := by
            simp only [map_sub, map_mul, map_pow, map_ofNat]
            ring
  refine ⟨F, M, inferInstance, hnf_F, inferInstance, hnf_M, inferInstance, inferInstance,
    inferInstance, inferInstance, v, θ, by omega, hθ_adjoin, ?_, ?_⟩
  · -- 1. Non-vacuity witness at x = ![0, 0, 1]
    let x_pos : Fin 3 → ℚ := ![0, 0, 1]
    refine ⟨x_pos, ?_, ?_, ?_⟩
    · intro w
      fin_cases w
      · simpa [x_pos] using IsSIntegral.zero (∅ : Finset (FinitePlace ℚ))
      · simpa [x_pos] using IsSIntegral.zero (∅ : Finset (FinitePlace ℚ))
      · simpa [x_pos] using IsSIntegral.one (∅ : Finset (FinitePlace ℚ))
    · simp [x_pos, Fin.last]
    · unfold towerNormForm towerLinearComb
      rw [Fin.sum_univ_two]
      have hcomb :
          (algebraMap ℚ M (x_pos (Fin.castSucc 0)) * algebraMap F M (v 0) +
              algebraMap ℚ M (x_pos (Fin.castSucc 1)) * algebraMap F M (v 1)) +
            algebraMap ℚ M (x_pos (Fin.last 2)) * θ = θ := by
        change (algebraMap ℚ M 0 * algebraMap F M (v 0) +
            algebraMap ℚ M 0 * algebraMap F M (v 1)) +
          algebraMap ℚ M 1 * θ = θ
        simp
      rw [hcomb]
      exact Algebra.norm_ne_zero_iff.mpr hθ_ne
  · -- 2. Infinite Pell counterexample family when x (Fin.last 2) = 0
    let x_pell : ℕ → Fin 3 → ℚ := fun k => ![((pellPair k).1 : ℚ), ((pellPair k).2 : ℚ), 0]
    refine ⟨x_pell, fun k hk => ?_⟩
    set p_k : ℤ := (pellPair k).1
    set q_k : ℤ := (pellPair k).2
    rcases pellPair_spec k with ⟨hpell, hp_ge, hq_nn⟩
    have hqk_ge : 2 * (3 : ℤ) ^ (k - 1) ≤ q_k := pellPair_snd_ge k hk
    have hqk_pos : (0 : ℤ) < q_k := by
      have : (1 : ℤ) ≤ (3 : ℤ) ^ (k - 1) := one_le_pow₀ (by norm_num)
      linarith
    have hpk_pos : (0 : ℤ) < p_k := by
      have : (1 : ℤ) ≤ (3 : ℤ) ^ k := one_le_pow₀ (by norm_num)
      linarith
    have hint : ∀ w : Fin 3, IsSIntegral ∅ (x_pell k w) := by
      intro w
      fin_cases w
      · simpa [x_pell] using IsSIntegral.intCast (∅ : Finset (FinitePlace ℚ)) p_k
      · simpa [x_pell] using IsSIntegral.intCast (∅ : Finset (FinitePlace ℚ)) q_k
      · simpa [x_pell] using IsSIntegral.zero (∅ : Finset (FinitePlace ℚ))
    have hlast0 : x_pell k (Fin.last 2) = 0 := rfl
    have hnorm1 : towerNormForm v θ (x_pell k) = 1 := by
      unfold towerNormForm towerLinearComb
      rw [Fin.sum_univ_two]
      let z_F : F := algebraMap ℚ F (p_k : ℚ) + algebraMap ℚ F (q_k : ℚ) * r₂
      have hcomb :
          (algebraMap ℚ M (x_pell k (Fin.castSucc 0)) * algebraMap F M (v 0) +
              algebraMap ℚ M (x_pell k (Fin.castSucc 1)) * algebraMap F M (v 1)) +
            algebraMap ℚ M (x_pell k (Fin.last 2)) * θ = algebraMap F M z_F := by
        change (algebraMap ℚ M (p_k : ℚ) * algebraMap F M (v 0) +
            algebraMap ℚ M (q_k : ℚ) * algebraMap F M (v 1)) +
          algebraMap ℚ M 0 * θ = algebraMap F M z_F
        rw [hv0, hv1, IsScalarTower.algebraMap_eq ℚ F M]
        dsimp only [z_F]
        simp [map_add, map_mul]
      rw [hcomb, ← Algebra.norm_norm (S := F), Algebra.norm_algebraMap, hfinrank_FM, map_pow]
      dsimp only [z_F]
      rw [hnorm_F (p_k : ℚ) (q_k : ℚ)]
      have hpell_q : (p_k : ℚ) ^ 2 - 2 * (q_k : ℚ) ^ 2 = 1 := by exact_mod_cast hpell
      rw [hpell_q, one_pow]
    have hsunit : IsSUnit ∅ (towerNormForm v θ (x_pell k)) := by
      rw [hnorm1]; exact IsSUnit.one ∅
    have haff_growth : (k : ℝ) * Real.log 3 ≤ absoluteLogHeight (x_pell k 0) := by
      change (k : ℝ) * Real.log 3 ≤ absoluteLogHeight (p_k : ℚ)
      let p_nat : ℕ := p_k.toNat
      have hp_eq : (p_nat : ℤ) = p_k := Int.toNat_of_nonneg hpk_pos.le
      have hp_nat_ge1 : 1 ≤ p_nat := by omega
      have hcast_eq : (p_k : ℚ) = (p_nat : ℚ) := by exact_mod_cast hp_eq.symm
      rw [hcast_eq]
      have h1 := log_nat_le_absoluteLogHeight_rat hp_nat_ge1
      have h3pow : (3 : ℝ) ^ k ≤ (p_nat : ℝ) := by
        have hz : (3 : ℤ) ^ k ≤ (p_nat : ℤ) := by rwa [hp_eq]
        exact_mod_cast hz
      have hlog3 : (k : ℝ) * Real.log 3 ≤ Real.log (p_nat : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) h3pow
      exact hlog3.trans h1
    have hproj_growth :
        ((k - 1 : ℕ) : ℝ) * Real.log 3 + Real.log 2 ≤
          Height.logHeight (x_pell k) / (Module.finrank ℚ ℚ : ℝ) := by
      rw [Module.finrank_self ℚ, Nat.cast_one, div_one]
      let g : Fin 2 → Fin 3 := ![0, 1]
      have hcomp_le : Height.logHeight ((x_pell k) ∘ g) ≤ Height.logHeight (x_pell k) :=
        Height.logHeight_comp_le g (x_pell k)
      have hqk_q_ne : (q_k : ℚ) ≠ 0 := by exact_mod_cast hqk_pos.ne'
      have hsmul :
          Height.logHeight (((q_k : ℚ)⁻¹) • ((x_pell k) ∘ g)) =
            Height.logHeight ((x_pell k) ∘ g) :=
        Height.logHeight_smul_eq_logHeight _ (inv_ne_zero hqk_q_ne)
      have hvec_eq :
          (((q_k : ℚ)⁻¹) • ((x_pell k) ∘ g)) = ![(p_k : ℚ) / (q_k : ℚ), 1] := by
        ext i
        fin_cases i
        · change (q_k : ℚ)⁻¹ * (p_k : ℚ) = (p_k : ℚ) / (q_k : ℚ)
          rw [div_eq_inv_mul]
        · change (q_k : ℚ)⁻¹ * (q_k : ℚ) = 1
          exact inv_mul_cancel₀ hqk_q_ne
      have h1_eq : Height.logHeight ![(p_k : ℚ) / (q_k : ℚ), 1] =
          Height.logHeight₁ ((p_k : ℚ) / (q_k : ℚ)) :=
        (Height.logHeight₁_eq_logHeight ((p_k : ℚ) / (q_k : ℚ))).symm
      obtain ⟨m, hm_ne, hm_le, hm_int⟩ :=
        NumberField.exists_nat_le_mulHeight₁ ((p_k : ℚ) / (q_k : ℚ))
      obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ)).mp hm_int
      have hmul_q : (m : ℚ) * (p_k : ℚ) = (z : ℚ) * (q_k : ℚ) := by
        have hz' : (z : ℚ) = (m : ℚ) * ((p_k : ℚ) / (q_k : ℚ)) := hz
        rw [hz', ← mul_div_assoc, div_mul_cancel₀ _ hqk_q_ne]
      have hmul_z : (m : ℤ) * p_k = z * q_k := by exact_mod_cast hmul_q
      have hdvd_qk : q_k ∣ (m : ℤ) := by
        refine ⟨z * p_k - 2 * (m : ℤ) * q_k, ?_⟩
        calc
          (m : ℤ) = (m : ℤ) * 1 := (mul_one _).symm
          _ = (m : ℤ) * (p_k ^ 2 - 2 * q_k ^ 2) := by rw [hpell]
          _ = ((m : ℤ) * p_k) * p_k - 2 * (m : ℤ) * q_k * q_k := by ring
          _ = (z * q_k) * p_k - 2 * (m : ℤ) * q_k * q_k := by rw [hmul_z]
          _ = q_k * (z * p_k - 2 * (m : ℤ) * q_k) := by ring
      have hqk_le_m : q_k ≤ (m : ℤ) := Int.le_of_dvd (by omega : (0 : ℤ) < (m : ℤ)) hdvd_qk
      have hqk_real_le : (q_k : ℝ) ≤ Height.mulHeight₁ ((p_k : ℚ) / (q_k : ℚ)) :=
        (by exact_mod_cast hqk_le_m : (q_k : ℝ) ≤ (m : ℝ)).trans hm_le
      have h23_le : (2 : ℝ) * (3 : ℝ) ^ (k - 1) ≤ (q_k : ℝ) := by exact_mod_cast hqk_ge
      have hlog_le :
          ((k - 1 : ℕ) : ℝ) * Real.log 3 + Real.log 2 ≤
            Height.logHeight₁ ((p_k : ℚ) / (q_k : ℚ)) := by
        rw [Height.logHeight₁_eq_log_mulHeight₁]
        have hl := Real.log_le_log (by positivity) (h23_le.trans hqk_real_le)
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl
        linarith
      calc
        ((k - 1 : ℕ) : ℝ) * Real.log 3 + Real.log 2
            ≤ Height.logHeight₁ ((p_k : ℚ) / (q_k : ℚ)) := hlog_le
        _ = Height.logHeight ![(p_k : ℚ) / (q_k : ℚ), 1] := h1_eq.symm
        _ = Height.logHeight ((x_pell k) ∘ g) := by rw [← hvec_eq, hsmul]
        _ ≤ Height.logHeight (x_pell k) := hcomp_le
    exact ⟨hint, hlast0, hnorm1, hsunit, haff_growth, hproj_growth⟩

set_option linter.style.haveILetI false in
/-- **Non-Vacuity and `K`-Translation Sharpness for Monogenic `S`-Order Discriminant Equations**:
Constructs the cubic number field `E = ℚ(∛2)` (`m = 2 ≥ 2`, `[E : ℚ] = 3`) and its power basis
`ω : Module.Basis (Fin 3) ℚ E` (`ω 0 = 1`) satisfying all hypotheses of
`discriminant_form_projective_sunit_subexponential`,
`monogenic_sOrder_index_projective_subexponential`, and `discriminant_form_affine_subexponential`,
and exhibits the `ℤ`-integral translated generators `α_k = k + ∛2` (`x₀ = k`, `x = ![1, 0]`) for
all `k ≥ 1`, all having identical nonzero power discriminant `D_{E/ℚ}(1, α_k, α_k²) = D_{E/ℚ}(ω)`
(so `D_{E/ℚ}(1, α_k, α_k²) / D_{E/ℚ}(ω) = 1 ∈ 𝓞_{ℚ, ∅}ˣ`) while `h_ℚ(x₀) ≥ log k → +∞`. -/
theorem cubic_monogenic_translation_sharpness_and_nonvacuity :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra ℚ E)
      (ω : Module.Basis (Fin 3) ℚ E),
      ω 0 = 1 ∧
      Algebra.discr ℚ ω ≠ 0 ∧
      ∃ x_gen : Fin 2 → ℚ,
        (∀ u : Fin 2, IsSIntegral ∅ (x_gen u)) ∧
        ∀ k : ℕ, 1 ≤ k →
          IsSIntegral ∅ (k : ℚ) ∧
          relativePowerDiscrForm ω (k : ℚ) x_gen = Algebra.discr ℚ ω ∧
          IsSUnit ∅ (relativePowerDiscrForm ω (k : ℚ) x_gen / Algebra.discr ℚ ω) ∧
          Real.log (k : ℝ) ≤ absoluteLogHeight (k : ℚ) := by
  let f₃ : ℚ[X] := Polynomial.X ^ 3 - Polynomial.C 2
  have hf₃_deg : f₃.natDegree = 3 := by
    dsimp only [f₃]
    compute_degree!
  have hf₃_irr : Irreducible f₃ := by
    refine irreducible_of_natDegree_two_or_three_no_root (Or.inr hf₃_deg) fun a => ?_
    dsimp only [f₃]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.mpr (rat_cube_ne_two a)
  haveI hfact_f₃ : Fact (Irreducible f₃) := ⟨hf₃_irr⟩
  let E : Type := AdjoinRoot f₃
  let pb : PowerBasis ℚ E := AdjoinRoot.powerBasis hf₃_irr.ne_zero
  have hdim : pb.dim = 3 := by
    dsimp only [pb]
    rw [AdjoinRoot.powerBasis_dim, hf₃_deg]
  haveI hfd : FiniteDimensional ℚ E := pb.finite
  haveI hnf_E : NumberField E := {}
  let ω : Module.Basis (Fin 3) ℚ E := pb.basis.reindex (finCongr hdim)
  have hω_pow : ∀ j : Fin 3, ω j = pb.gen ^ (j : ℕ) := by
    intro j
    dsimp only [ω]
    rw [Module.Basis.reindex_apply, finCongr_symm, pb.basis_eq_pow]
    rfl
  have hω0 : ω 0 = 1 := by
    rw [hω_pow 0]; simp
  have hdiscr_ne : Algebra.discr ℚ ω ≠ 0 := Algebra.discr_not_zero_of_basis ℚ ω
  let x_gen : Fin 2 → ℚ := ![1, 0]
  refine ⟨E, inferInstance, hnf_E, inferInstance, ω, hω0, hdiscr_ne, x_gen, ?_, ?_⟩
  · intro u
    fin_cases u
    · simpa [x_gen] using IsSIntegral.one (∅ : Finset (FinitePlace ℚ))
    · simpa [x_gen] using IsSIntegral.zero (∅ : Finset (FinitePlace ℚ))
  · intro k hk
    have hdiscr_eq : relativePowerDiscrForm ω (k : ℚ) x_gen = Algebra.discr ℚ ω := by
      rw [relativePowerDiscrForm_translation_invariant ω (k : ℚ) x_gen]
      unfold relativePowerDiscrForm
      have hα : basisShiftedElem ω 0 x_gen = pb.gen := by
        unfold basisShiftedElem
        rw [Fin.sum_univ_two]
        change algebraMap ℚ E 0 + (algebraMap ℚ E 1 * ω 1 + algebraMap ℚ E 0 * ω 2) = pb.gen
        rw [hω_pow 1]
        simp
      congr 1
      ext j
      rw [hα, hω_pow j]
    refine ⟨IsSIntegral.natCast ∅ k, hdiscr_eq, ?_, log_nat_le_absoluteLogHeight_rat hk⟩
    rw [hdiscr_eq, div_self hdiscr_ne]
    exact IsSUnit.one ∅

end TruthMines.DecomposableFormSubexponential
