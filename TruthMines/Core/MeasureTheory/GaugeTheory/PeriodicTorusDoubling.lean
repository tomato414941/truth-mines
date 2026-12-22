module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPeriodicPartition

/-!
# Periodic 4D Torus Axis Symmetry, Spectral Doubling Inequalities, and Transfer Gap Extraction

Axis-permutation invariance, Hilbert spectral trace formulas, reflection-positive doubling
inequalities, 4-axis quadratic Rényi-2 partition-defect contraction, and physical transfer-matrix
spectral-gap extraction for 4D `SU(N)` Wilson lattice gauge theory on periodic tori
(Osterwalder–Seiler, *Ann. Physics* **110** (1978), 440–471; Lüscher, *Commun. Math. Phys.* **54**
(1977), 283–292; Frohlich–Israel–Lieb–Simon, *Commun. Math. Phys.* **62** (1978), 1–34):

1. **4D Hypercubic Axis-Permutation Invariance (`partitionFunction_comp_perm`)**:
   - `partitionFunction N (L ∘ σ) β = partitionFunction N L β` for every `σ : Equiv.Perm (Fin 4)`
     and every `β : ℝ`.
2. **Hilbert Eigenbasis of `spatialPhysicalWilsonTransfer` and Nonnegative Spectral Trace Series**:
   - `exists_hilbertBasis_eigenvectors_of_isCompact_isPositive`: constructs an orthonormal
     `HilbertBasis` of real nonnegative eigenvectors for any compact positive operator on a complex
     Hilbert space;
   - `exists_hilbertBasis_eigenvalues_spatialPhysicalWilsonTransfer`: expresses
     `partitionFunction N (Fin.cons T S) β` for every `T ≥ 1` (`β ≥ 0`) as `∑' j, (λ j) ^ T` over
     the physical transfer eigenvalues `λ j ≥ 0` on `gaugeFixed (S := S) (N := N)`.
3. **All-Scale (`b ≥ 1`) Axis Doubling Positivity, Pressure Monotonicity, and Exterior-Square
   Quadratic Contraction**:
   - `axisDoublingDefect_nonneg` (`Z_N(L[μ := 2 b]) ≤ Z_N(L[μ := b])^2`),
     `torusPressure_update_two_mul_le`, and `axisDoublingDefect_double_le_five_quarters_sq`
     (`x ≤ 1 / 11 ⟹ y ≤ (5 / 4) x²` for all `b ≥ 1`, `β ≥ 0`).
4. **4-Axis Isotropic Single-Torus Quadratic Cascade (`a_N(2 b) ≤ 88 a_N(b)²` for all `b ≥ 1`)**:
   - `singleTorusPartitionDefect_two_mul_and_pressure_step_le`,
     `singleTorusPartitionDefect_two_mul_le_eightyEight_mul_sq`, and
     `singleTorusPartitionDefect_pow_two_mul_le`.
5. **Physical Transfer Vacuum Dominance and Spectral-Gap Extraction**:
   - `exists_vacuum_and_spectralGap_of_doublingDefect_lt`: whenever
     `log Z_N(Fin.cons b S; β) - (1 / 2) log Z_N(Fin.cons (2 * b) S; β) < (1 / 2) log 2` (`β ≥ 0`),
     `spatialPhysicalWilsonTransfer β` on `gaugeFixed (S := S) (N := N)` possesses a normalized
     ground-state eigenvector `Ω` (`‖Ω‖ = 1`) with strict spectral contraction on `Ωᗮ`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Finset Matrix Filter Topology InnerProductSpace
open scoped BigOperators Matrix ComplexConjugate InnerProductSpace

open WilsonTransfer

/-! ## Section 1: 4D Hypercubic Axis-Permutation Invariance of `partitionFunction` -/

instance instNeZeroCompPerm (L : Fin 4 → ℕ) [hL : ∀ μ, NeZero (L μ)]
    (σ : Equiv.Perm (Fin 4)) (i : Fin 4) : NeZero ((L ∘ σ) i) :=
  hL (σ i)

instance instNeZeroFinCons (T : ℕ) [NeZero T] (S : Fin 3 → ℕ) [hS : ∀ j, NeZero (S j)]
    (i : Fin 4) : NeZero ((Fin.cons T S : Fin 4 → ℕ) i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change NeZero T
    infer_instance
  · change NeZero (S j)
    exact hS j

instance instNeZeroUpdate (L : Fin 4 → ℕ) [hL : ∀ ν, NeZero (L ν)]
    (μ : Fin 4) (m : ℕ) [NeZero m] (ν : Fin 4) :
    NeZero (Function.update L μ m ν) := by
  by_cases h : ν = μ
  · subst h; rw [Function.update_self]; infer_instance
  · rw [Function.update_of_ne h]; exact hL ν

instance instNeZeroTwoMulNat (b : ℕ) [NeZero b] : NeZero (2 * b) :=
  ⟨Nat.mul_ne_zero (by decide) (NeZero.ne b)⟩

instance instNeZeroFourMulNat (b : ℕ) [NeZero b] : NeZero (4 * b) :=
  ⟨Nat.mul_ne_zero (by decide) (NeZero.ne b)⟩

instance instNeZeroPowTwoMulNat (n b : ℕ) [NeZero b] : NeZero (2 ^ n * b) :=
  ⟨Nat.mul_ne_zero (by positivity) (NeZero.ne b)⟩

/-- Site equivalence `Site4D (L ∘ σ) ≃ Site4D L` induced by an axis permutation `σ`. -/
def permSiteEquiv (L : Fin 4 → ℕ) (σ : Equiv.Perm (Fin 4)) :
    Site4D (L ∘ σ) ≃ Site4D L :=
  (Equiv.piCongrLeft' (fun μ : Fin 4 => ZMod (L μ)) σ.symm).symm

private theorem permSiteEquiv_symm_shiftSite {L : Fin 4 → ℕ}
    (σ : Equiv.Perm (Fin 4)) (z : Site4D L) (i : Fin 4) :
    shiftSite ((permSiteEquiv L σ).symm z) i =
      (permSiteEquiv L σ).symm (shiftSite z (σ i)) := by
  funext j
  change Function.update (fun k => z (σ k)) i (z (σ i) + 1) j =
    Function.update z (σ i) (z (σ i) + 1) (σ j)
  by_cases hji : j = i
  · subst hji
    rw [Function.update_self, Function.update_self]
  · have hσ : σ j ≠ σ i := σ.injective.ne hji
    rw [Function.update_of_ne hji, Function.update_of_ne hσ]

private theorem re_trace_inv_sun_eq {N : ℕ} (W : SUN N) :
    ((W⁻¹).1.trace).re = (W.1.trace).re := by
  have hinv : (W⁻¹).1 = (W.1)ᴴ := by
    change (star W).1 = (W.1)ᴴ
    simp [Matrix.star_eq_conjTranspose]
  rw [hinv, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

/-- Exact 4D hypercubic axis-permutation invariance of the periodic Wilson partition function:
`partitionFunction N (L ∘ σ) β = partitionFunction N L β` for every `σ : Equiv.Perm (Fin 4)`. -/
theorem partitionFunction_comp_perm (N : ℕ) (σ : Equiv.Perm (Fin 4))
    (L : Fin 4 → ℕ) [hL : ∀ μ, NeZero (L μ)] (β : ℝ) :
    partitionFunction N (L ∘ σ) β = partitionFunction N L β := by
  let e_site : Site4D (L ∘ σ) ≃ Site4D L := permSiteEquiv L σ
  let e_link : Link4D (L ∘ σ) ≃ Link4D L := e_site.prodCongr σ
  let e_cfg : GaugeConfig N L ≃ᵐ GaugeConfig N (L ∘ σ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Link4D L => SUN N) e_link).symm
  have hmp : MeasurePreserving e_cfg (configHaar N L) (configHaar N (L ∘ σ)) :=
    (measurePreserving_piCongrLeft (fun _ : Link4D L => sunHaar N) e_link).symm _
  let e_plaq : Plaquette4D (L ∘ σ) ≃ Plaquette4D L :=
    { toFun := fun ⟨⟨y, i, j⟩, hij⟩ =>
        if h : σ i < σ j then ⟨(e_site y, σ i, σ j), h⟩
        else ⟨(e_site y, σ j, σ i),
          lt_of_le_of_ne (not_lt.mp h) (σ.injective.ne (ne_of_lt hij)).symm⟩
      invFun := fun ⟨⟨z, μ, ν⟩, hμν⟩ =>
        if h : σ.symm μ < σ.symm ν then ⟨(e_site.symm z, σ.symm μ, σ.symm ν), h⟩
        else ⟨(e_site.symm z, σ.symm ν, σ.symm μ),
          lt_of_le_of_ne (not_lt.mp h) (σ.symm.injective.ne (ne_of_lt hμν)).symm⟩
      left_inv := fun ⟨⟨y, i, j⟩, hij⟩ => by
        by_cases h : σ i < σ j
        · simp [h, hij]
        · have hnot : ¬(j < i) := not_lt.mpr (le_of_lt hij)
          simp [h, hnot]
      right_inv := fun ⟨⟨z, μ, ν⟩, hμν⟩ => by
        by_cases h : σ.symm μ < σ.symm ν
        · simp [h, hμν]
        · have hnot : ¬(ν < μ) := not_lt.mpr (le_of_lt hμν)
          simp [h, hnot] }
  have hact : ∀ U : GaugeConfig N L, wilsonAction β (e_cfg U) = wilsonAction β U := by
    intro U
    unfold wilsonAction
    congr 1
    rw [← Equiv.sum_comp e_plaq (fun q : Plaquette4D L =>
      1 - ((plaquetteHolonomy U q).1.trace.re) / (N : ℝ))]
    refine Finset.sum_congr rfl fun ⟨⟨y, i, j⟩, hij⟩ _ => ?_
    let z : Site4D L := e_site y
    have hy : y = e_site.symm z := (e_site.symm_apply_apply y).symm
    have happly : ∀ (x : Site4D (L ∘ σ)) (k : Fin 4),
        e_cfg U (x, k) = U (e_site x, σ k) := fun _ _ => rfl
    have hsh_i : e_site (shiftSite y i) = shiftSite z (σ i) := by
      rw [hy, permSiteEquiv_symm_shiftSite, e_site.apply_symm_apply]
    have hsh_j : e_site (shiftSite y j) = shiftSite z (σ j) := by
      rw [hy, permSiteEquiv_symm_shiftSite, e_site.apply_symm_apply]
    by_cases h : σ i < σ j
    · have he_plaq : e_plaq ⟨(y, i, j), hij⟩ = ⟨(e_site y, σ i, σ j), h⟩ := by
        simp [e_plaq, h]
      have hp : plaquetteHolonomy (e_cfg U) ⟨(y, i, j), hij⟩ =
          plaquetteHolonomy U (e_plaq ⟨(y, i, j), hij⟩) := by
        rw [he_plaq]
        unfold plaquetteHolonomy
        dsimp only [z] at hsh_i hsh_j ⊢
        rw [happly, happly, happly, happly, hsh_i, hsh_j]
      rw [hp]
    · have hji : σ j < σ i :=
        lt_of_le_of_ne (not_lt.mp h) (σ.injective.ne (ne_of_lt hij)).symm
      have he_plaq : e_plaq ⟨(y, i, j), hij⟩ = ⟨(e_site y, σ j, σ i), hji⟩ := by
        simp [e_plaq, h]
      have hp : plaquetteHolonomy (e_cfg U) ⟨(y, i, j), hij⟩ =
          (plaquetteHolonomy U (e_plaq ⟨(y, i, j), hij⟩))⁻¹ := by
        rw [he_plaq]
        unfold plaquetteHolonomy
        dsimp only [z] at hsh_i hsh_j ⊢
        rw [happly, happly, happly, happly, hsh_i, hsh_j]
        group
      rw [hp, re_trace_inv_sun_eq]
  unfold partitionFunction
  rw [← hmp.integral_comp' (fun W => boltzmannWeight β W)]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only
  unfold boltzmannWeight
  rw [hact U]

theorem partitionFunction_congr_dim (N : ℕ) {L₁ L₂ : Fin 4 → ℕ}
    [∀ μ, NeZero (L₁ μ)] [∀ μ, NeZero (L₂ μ)] (h : L₁ = L₂) (β : ℝ) :
    partitionFunction N L₁ β = partitionFunction N L₂ β := by
  subst h; rfl

/-! ## Section 2: Compact Positive Operator Hilbert Eigenbasis & Nonnegative Spectral Trace Series -/

private theorem eigenspace_eq_ker_clm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (μ : ℂ) :
    Module.End.eigenspace (T : Module.End ℂ E) μ =
      LinearMap.ker ((T - μ • ContinuousLinearMap.id ℂ E : E →L[ℂ] E) : E →ₗ[ℂ] E) := by
  ext x
  rw [Module.End.mem_eigenspace_iff, LinearMap.mem_ker]
  change T x = μ • x ↔ T x - μ • x = 0
  exact sub_eq_zero.symm

/-- Every compact positive continuous linear operator `T` on a complex Hilbert space `E` admits
an orthonormal `HilbertBasis ι ℂ E` of eigenvectors with real nonnegative eigenvalues `λ j ≥ 0`. -/
theorem exists_hilbertBasis_eigenvectors_of_isCompact_isPositive.{u}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T : E →L[ℂ] E} (hT_comp : IsCompactOperator T) (hT_pos : T.IsPositive) :
    ∃ (ι : Type u) (e : HilbertBasis ι ℂ E) (lam : ι → ℝ),
      (∀ j, 0 ≤ lam j) ∧ (∀ j, T (e j) = (lam j : ℂ) • e j) := by
  classical
  let eigSub (μ : ℂ) : Submodule ℂ E := Module.End.eigenspace (T : Module.End ℂ E) μ
  have hclosed : ∀ μ : ℂ, IsClosed (eigSub μ : Set E) := by
    intro μ
    dsimp only [eigSub]
    rw [eigenspace_eq_ker_clm T μ]
    exact (T - μ • ContinuousLinearMap.id ℂ E).isClosed_ker
  have hcomp_sub : ∀ μ : ℂ, CompleteSpace (eigSub μ) :=
    fun μ => (hclosed μ).completeSpace_coe
  choose w b _ using fun μ : ℂ =>
    @exists_hilbertBasis ℂ _ (eigSub μ) _ _ (hcomp_sub μ)
  let ι : Type u := ULift.{0} (Σ μ : ℂ, w μ)
  let v : ι → E := fun j => (b j.down.1 j.down.2 : E)
  have hv_ortho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    rintro ⟨⟨μ₁, x₁⟩⟩ ⟨⟨μ₂, x₂⟩⟩
    by_cases hμ : μ₁ = μ₂
    · subst hμ
      have h1 := (orthonormal_iff_ite.mp (b μ₁).orthonormal) x₁ x₂
      by_cases hx : x₁ = x₂
      · subst hx
        simpa [v] using h1
      · have hne : (⟨⟨μ₁, x₁⟩⟩ : ι) ≠ ⟨⟨μ₁, x₂⟩⟩ := fun h => hx ( by simpa using h )
        simp only [hne, ↓reduceIte]
        simpa [v, hx] using h1
    · have hneq : (⟨⟨μ₁, x₁⟩⟩ : ι) ≠ ⟨⟨μ₂, x₂⟩⟩ :=
        fun h => hμ (congrArg (fun q : ι => q.down.1) h)
      simp only [hneq, ↓reduceIte]
      have horth := hT_pos.isSymmetric.orthogonalFamily_eigenspaces.pairwise hμ
        (b μ₁ x₁).2 _ (b μ₂ x₂).2
      exact inner_eq_zero_symm.mp horth
  have hv_bot : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    have hle_z : (⨆ μ : ℂ, eigSub μ) ≤ (Submodule.span ℂ ({z} : Set E))ᗮ := by
      refine iSup_le fun μ y hy => ?_
      let _ : CompleteSpace (eigSub μ) := hcomp_sub μ
      let z_μ : eigSub μ := (eigSub μ).orthogonalProjectionOnto z
      have hz_μ_zero : z_μ = 0 := by
        apply (b μ).repr.injective
        rw [map_zero]
        ext x
        rw [(b μ).repr_apply_apply, lp.coeFn_zero, Pi.zero_apply]
        apply inner_eq_zero_symm.mp
        dsimp only [z_μ]
        rw [(eigSub μ).inner_orthogonalProjectionOnto_eq_of_mem_right (b μ x) z]
        have hmem : v ⟨⟨μ, x⟩⟩ ∈ Submodule.span ℂ (Set.range v) :=
          Submodule.subset_span ⟨⟨⟨μ, x⟩⟩, rfl⟩
        exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hz _ hmem)
      have hzy : ⟪z, y⟫_ℂ = 0 := by
        have hproj : ⟪z_μ, (⟨y, hy⟩ : eigSub μ)⟫_ℂ = ⟪z, y⟫_ℂ :=
          (eigSub μ).inner_orthogonalProjectionOnto_eq_of_mem_right ⟨y, hy⟩ z
        rw [← hproj, hz_μ_zero, inner_zero_left]
      rw [Submodule.mem_orthogonal]
      intro u hu
      rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
      rw [inner_smul_left, hzy, mul_zero]
    have hz_all : z ∈ (⨆ μ : ℂ, eigSub μ)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      have hzw : ⟪z, w⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ _).mp (hle_z hw) z (Submodule.mem_span_singleton_self z)
      exact inner_eq_zero_symm.mp hzw
    have hbot : (⨆ μ : ℂ, eigSub μ)ᗮ = ⊥ :=
      T.orthogonalComplement_iSup_eigenspaces_eq_bot hT_comp hT_pos.isSymmetric
    rw [hbot] at hz_all
    exact hz_all
  let e : HilbertBasis ι ℂ E := HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_bot
  have he_apply : ∀ j : ι, e j = v j := fun j =>
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv_ortho hv_bot) j
  have heig_C : ∀ j : ι, T (e j) = j.down.1 • (e j) := by
    rintro ⟨⟨μ, x⟩⟩
    rw [he_apply]
    exact Module.End.mem_eigenspace_iff.mp (b μ x).2
  let lam : ι → ℝ := fun j => j.down.1.re
  refine ⟨ι, e, lam, ?_, ?_⟩
  · intro j
    have hpos_j := ((ContinuousLinearMap.isPositive_iff_complex T).mp hT_pos (e j)).2
    have hnorm : ⟪e j, e j⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 j]
      norm_num
    rw [heig_C j, inner_smul_left, hnorm, mul_one] at hpos_j
    simpa [lam] using hpos_j
  · intro j
    have hreal_j := ((ContinuousLinearMap.isPositive_iff_complex T).mp hT_pos (e j)).1
    have hnorm : ⟪e j, e j⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 j]
      norm_num
    rw [heig_C j, inner_smul_left, hnorm, mul_one] at hreal_j
    have hj_eq : j.down.1 = (lam j : ℂ) := by
      have him0 : j.down.1.im = 0 := by
        have him := congrArg Complex.im hreal_j
        simp at him
        exact him
      apply Complex.ext
      · rfl
      · simpa using him0
    rw [heig_C j, hj_eq]

private theorem clm_pow_eigenvector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (v : E) (c : ℝ) (hv : T v = (c : ℂ) • v) (n : ℕ) :
    (T ^ n) v = ((c ^ n : ℝ) : ℂ) • v := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
        map_smul, hv, smul_smul, pow_succ, ← Complex.ofReal_mul]

/-- Exact spectral trace series for the periodic 4D `SU(N)` Wilson partition function:
for every `N : ℕ`, spatial torus `S : Fin 3 → ℕ` (`S j ≥ 1`), and `β ≥ 0`, there exists a
`HilbertBasis` `e` of `gaugeFixed (S := S) (N := N)` with real nonnegative eigenvalues `λ j ≥ 0`
of `spatialPhysicalWilsonTransfer β` such that
`HasSum (fun j => (λ j) ^ T) (partitionFunction N (Fin.cons T S) β)` for every `T ≥ 1`. -/
theorem exists_hilbertBasis_eigenvalues_spatialPhysicalWilsonTransfer
    (N : ℕ) (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (ι : Type) (e : HilbertBasis ι ℂ (gaugeFixed (S := S) (N := N))) (lam : ι → ℝ),
      (∀ j, 0 ≤ lam j) ∧
      (∀ j, spatialPhysicalWilsonTransfer (S := S) (N := N) β (e j) = (lam j : ℂ) • e j) ∧
      (∀ (T : ℕ) [NeZero T],
        HasSum (fun j => (lam j) ^ T) (partitionFunction N (Fin.cons T S) β)) := by
  obtain ⟨ι, e, lam, hlam_nn, heig⟩ :=
    exists_hilbertBasis_eigenvectors_of_isCompact_isPositive
      (spatialPhysicalWilsonTransfer_compact (S := S) (N := N) hβ)
      (spatialPhysicalWilsonTransfer_positive (S := S) (N := N) hβ)
  refine ⟨ι, e, lam, hlam_nn, heig, fun T _ => ?_⟩
  have hC : HasSum
      (fun j : ι => ⟪e j, (spatialPhysicalWilsonTransfer (S := S) (N := N) β ^ T) (e j)⟫_ℂ)
      ((partitionFunction N (Fin.cons T S) β : ℝ) : ℂ) :=
    partitionFunction_hasSum_physicalWilsonTransfer (L := Fin.cons T S) hβ e
  have hterm : ∀ j : ι,
      ⟪e j, (spatialPhysicalWilsonTransfer (S := S) (N := N) β ^ T) (e j)⟫_ℂ =
        (((lam j) ^ T : ℝ) : ℂ) := by
    intro j
    rw [clm_pow_eigenvector _ (e j) (lam j) (heig j) T, inner_smul_right]
    have hnorm : ⟪e j, e j⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 j]; norm_num
    rw [hnorm, mul_one]
  simp_rw [hterm] at hC
  have hre := Complex.reCLM.hasSum hC
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
  exact hre

/-! ## Section 3: All-Scale (`b ≥ 1`) Axis Doubling Positivity, Pressure Monotonicity, and Exterior-Square Trace Contraction -/

private theorem hasSum_update_axis_eigenvalues
    (N : ℕ) (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (μ : Fin 4) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (ι : Type) (lam : ι → ℝ),
      (∀ j, 0 ≤ lam j) ∧
      ∀ (m : ℕ) [NeZero m],
        HasSum (fun j => (lam j) ^ m) (partitionFunction N (Function.update L μ m) β) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 μ
  let S : Fin 3 → ℕ := fun j => (L ∘ σ) j.succ
  obtain ⟨ι, _, lam, hlam_nn, _, hsum⟩ :=
    exists_hilbertBasis_eigenvalues_spatialPhysicalWilsonTransfer N S hβ
  refine ⟨ι, lam, hlam_nn, fun m _ => ?_⟩
  have hdim_eq : Fin.cons m S = (Function.update L μ m) ∘ σ := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change m = Function.update L μ m (Equiv.swap 0 μ 0)
      rw [Equiv.swap_apply_left, Function.update_self]
    · change L (Equiv.swap 0 μ j.succ) = Function.update L μ m (Equiv.swap 0 μ j.succ)
      have hne0 : j.succ ≠ (0 : Fin 4) := Fin.succ_ne_zero j
      have hswap_ne : Equiv.swap 0 μ j.succ ≠ μ := by
        intro heq
        exact hne0 ((Equiv.swap 0 μ).injective (heq.trans (Equiv.swap_apply_left 0 μ).symm))
      rw [Function.update_of_ne hswap_ne]
  have hZ : partitionFunction N (Fin.cons m S) β =
      partitionFunction N (Function.update L μ m) β := by
    calc partitionFunction N (Fin.cons m S) β
        = partitionFunction N ((Function.update L μ m) ∘ σ) β :=
            partitionFunction_congr_dim N hdim_eq β
      _ = partitionFunction N (Function.update L μ m) β :=
            partitionFunction_comp_perm N σ (Function.update L μ m) β
  rw [← hZ]
  exact hsum m

/-- Rényi-2 axis doubling defect along spacetime direction `μ : Fin 4` at scale `b ≥ 1`:
`axisDoublingDefect N L μ b β := log Z_N(L[μ := b]; β) - (1 / 2) log Z_N(L[μ := 2 * b]; β)`. -/
noncomputable def axisDoublingDefect (N : ℕ) (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (μ : Fin 4) (b : ℕ) [NeZero b] (β : ℝ) : ℝ :=
  Real.log (partitionFunction N (Function.update L μ b) β) -
    (1 / 2 : ℝ) * Real.log (partitionFunction N (Function.update L μ (2 * b)) β)

/-- Universal axis-doubling submultiplicativity `Z_N(L[μ := 2 * b]; β) ≤ Z_N(L[μ := b]; β)^2`
for every `b ≥ 1` and `β ≥ 0`. -/
theorem partitionFunction_update_two_mul_le_sq
    (N : ℕ) (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (μ : Fin 4) (b : ℕ) [NeZero b] {β : ℝ} (hβ : 0 ≤ β) :
    partitionFunction N (Function.update L μ (2 * b)) β ≤
      (partitionFunction N (Function.update L μ b) β) ^ 2 := by
  obtain ⟨ι, lam, hlam_nn, hsum⟩ := hasSum_update_axis_eigenvalues N L μ hβ
  have h1 := hsum b
  have h2 := hsum (2 * b)
  let c : ι → ℝ := fun j => (lam j) ^ b
  have hc_nn : ∀ j, 0 ≤ c j := fun j => pow_nonneg (hlam_nn j) b
  have hfn2 : (fun j : ι => (lam j) ^ (2 * b)) = fun j => (c j) ^ 2 := by
    funext j; dsimp only [c]; rw [← pow_mul, mul_comm]
  have h2_c : HasSum (fun j => (c j) ^ 2)
      (partitionFunction N (Function.update L μ (2 * b)) β) := hfn2 ▸ h2
  have hfin : ∀ F : Finset ι, (∑ j ∈ F, (c j) ^ 2) ≤ (∑ j ∈ F, c j) ^ 2 := by
    classical
    intro F
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have hs_nn : 0 ≤ ∑ j ∈ s, c j := Finset.sum_nonneg fun j _ => hc_nn j
        have hcross : 0 ≤ 2 * c a * (∑ j ∈ s, c j) :=
          mul_nonneg (mul_nonneg (by norm_num) (hc_nn a)) hs_nn
        nlinarith
  exact le_of_tendsto_of_tendsto h2_c (h1.pow 2) (Eventually.of_forall hfin)

/-- Nonnegativity `0 ≤ axisDoublingDefect N L μ b β` for every `b ≥ 1` and `β ≥ 0`. -/
theorem axisDoublingDefect_nonneg
    (N : ℕ) (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (μ : Fin 4) (b : ℕ) [NeZero b] {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ axisDoublingDefect N L μ b β := by
  unfold axisDoublingDefect
  have hZ2_pos := partitionFunction_pos N (Function.update L μ (2 * b)) β
  have hle := partitionFunction_update_two_mul_le_sq N L μ b hβ
  have hlog := Real.log_le_log hZ2_pos hle
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- Specific-volume torus pressure `(∏ μ, L μ)⁻¹ log Z_N(L; β)`. -/
noncomputable def torusPressure (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) : ℝ :=
  Real.log (partitionFunction N L β) / (∏ μ : Fin 4, (L μ : ℝ))

theorem torusPressure_congr_dim (N : ℕ) {L₁ L₂ : Fin 4 → ℕ}
    [∀ μ, NeZero (L₁ μ)] [∀ μ, NeZero (L₂ μ)] (h : L₁ = L₂) (β : ℝ) :
    torusPressure N L₁ β = torusPressure N L₂ β := by
  subst h; rfl

/-- Doubling any spacetime axis `μ : Fin 4` (`L μ → 2 * L μ`) monotonically decreases the
periodic torus pressure for all `L μ ≥ 1` and `β ≥ 0`. -/
theorem torusPressure_update_two_mul_le
    (N : ℕ) (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (μ : Fin 4) {β : ℝ} (hβ : 0 ≤ β) :
    torusPressure N (Function.update L μ (2 * L μ)) β ≤ torusPressure N L β := by
  have hnn := axisDoublingDefect_nonneg N L μ (L μ) hβ
  unfold axisDoublingDefect at hnn
  have hself : Function.update L μ (L μ) = L := Function.update_eq_self μ L
  rw [partitionFunction_congr_dim N hself β] at hnn
  unfold torusPressure
  have hvol_pos : (0 : ℝ) < ∏ ν : Fin 4, (L ν : ℝ) :=
    Finset.prod_pos fun ν _ => Nat.cast_pos.mpr (NeZero.pos (L ν))
  have hvol_two : (∏ ν : Fin 4, (Function.update L μ (2 * L μ) ν : ℝ)) =
      2 * (∏ ν : Fin 4, (L ν : ℝ)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ μ),
      ← Finset.mul_prod_erase Finset.univ (fun ν => (L ν : ℝ)) (Finset.mem_univ μ),
      Function.update_self]
    have herase : (∏ ν ∈ Finset.univ.erase μ, (Function.update L μ (2 * L μ) ν : ℝ)) =
        ∏ ν ∈ Finset.univ.erase μ, (L ν : ℝ) :=
      Finset.prod_congr rfl fun ν hν => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hν)]
    rw [herase]
    push_cast; ring
  rw [hvol_two]
  have hdiv : Real.log (partitionFunction N (Function.update L μ (2 * L μ)) β) /
      (2 * ∏ ν : Fin 4, (L ν : ℝ)) =
      ((1 / 2 : ℝ) * Real.log (partitionFunction N (Function.update L μ (2 * L μ)) β)) /
        (∏ ν : Fin 4, (L ν : ℝ)) := by ring
  rw [hdiv]
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hvol_pos)

private theorem finset_two_mul_sq_sum_sq_sub_sum_pow_four_le
    {ι : Type*} (F : Finset ι) (c : ι → ℝ) (hc : ∀ i ∈ F, 0 ≤ c i) :
    2 * ((∑ i ∈ F, (c i) ^ 2) ^ 2 - ∑ i ∈ F, (c i) ^ 4) ≤
      ((∑ i ∈ F, c i) ^ 2 - ∑ i ∈ F, (c i) ^ 2) ^ 2 := by
  classical
  let A : ι × ι → ℝ := fun p => if p.1 = p.2 then 0 else c p.1 * c p.2
  have hA_nn : ∀ p ∈ F ×ˢ F, 0 ≤ A p := by
    rintro ⟨i, j⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hi, hj⟩
    dsimp only [A]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hc i hi) (hc j hj)
  have hS1 : (∑ i ∈ F, c i) ^ 2 - ∑ i ∈ F, (c i) ^ 2 = ∑ p ∈ F ×ˢ F, A p := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    have hdiag : (∑ i ∈ F, (c i) ^ 2) =
        ∑ p ∈ F ×ˢ F, (if p.1 = p.2 then c p.1 * c p.2 else 0) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [hi, sq]
    rw [hdiag, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
    dsimp only [A]
    split_ifs <;> ring
  have hS2 : 2 * ((∑ i ∈ F, (c i) ^ 2) ^ 2 - ∑ i ∈ F, (c i) ^ 4) =
      ∑ p ∈ F ×ˢ F, (if p.1 = p.2 then 0 else 2 * (c p.1) ^ 2 * (c p.2) ^ 2) := by
    have hdiff : (∑ i ∈ F, (c i) ^ 2) ^ 2 - ∑ i ∈ F, (c i) ^ 4 =
        ∑ p ∈ F ×ˢ F, (if p.1 = p.2 then 0 else (c p.1) ^ 2 * (c p.2) ^ 2) := by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      have hdiag : (∑ i ∈ F, (c i) ^ 4) =
          ∑ p ∈ F ×ˢ F, (if p.1 = p.2 then (c p.1) ^ 2 * (c p.2) ^ 2 else 0) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun i hi => ?_
        have h4 : (c i) ^ 4 = (c i) ^ 2 * (c i) ^ 2 := by ring
        simp [hi, h4]
      rw [hdiag, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
      split_ifs <;> ring
    rw [hdiff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
    split_ifs <;> ring
  rw [hS1, hS2, sq, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  rcases p with ⟨i, j⟩
  rcases Finset.mem_product.mp hp with ⟨hi, hj⟩
  by_cases hij : i = j
  · subst hij
    dsimp only [A]
    simp
  · have hswap_mem : (j, i) ∈ F ×ˢ F := Finset.mem_product.mpr ⟨hj, hi⟩
    have hne_pair : (i, j) ≠ (j, i) := fun h => hij (Prod.mk.inj h).1
    have hsub : ({(i, j), (j, i)} : Finset (ι × ι)) ⊆ F ×ˢ F := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact hp
      · exact hswap_mem
    have hnonneg_all : ∀ q ∈ F ×ˢ F, q ∉ ({(i, j), (j, i)} : Finset (ι × ι)) →
        0 ≤ A (i, j) * A q := fun q hq _ => mul_nonneg (hA_nn (i, j) hp) (hA_nn q hq)
    have hpair_le := Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg_all
    rw [Finset.sum_pair hne_pair] at hpair_le
    have hval : A (i, j) * A (i, j) + A (i, j) * A (j, i) =
        2 * (c i) ^ 2 * (c j) ^ 2 := by
      dsimp only [A]
      simp only [hij, Ne.symm hij, ↓reduceIte]
      ring
    simp only [hij, ↓reduceIte]
    linarith

private theorem hasSum_two_mul_sq_sub_four_le
    {ι : Type*} {c : ι → ℝ} {T₁ T₂ T₄ : ℝ}
    (hc : ∀ i, 0 ≤ c i)
    (h1 : HasSum c T₁) (h2 : HasSum (fun i => (c i) ^ 2) T₂)
    (h4 : HasSum (fun i => (c i) ^ 4) T₄) :
    2 * (T₂ ^ 2 - T₄) ≤ (T₁ ^ 2 - T₂) ^ 2 := by
  have htL : Tendsto (fun F : Finset ι =>
      2 * ((∑ i ∈ F, (c i) ^ 2) ^ 2 - ∑ i ∈ F, (c i) ^ 4)) atTop (𝓝 (2 * (T₂ ^ 2 - T₄))) :=
    ((h2.pow 2).sub h4).const_mul 2
  have htR : Tendsto (fun F : Finset ι =>
      ((∑ i ∈ F, c i) ^ 2 - ∑ i ∈ F, (c i) ^ 2) ^ 2) atTop (𝓝 ((T₁ ^ 2 - T₂) ^ 2)) :=
    ((h1.pow 2).sub h2).pow 2
  exact le_of_tendsto_of_tendsto htL htR
    (Eventually.of_forall fun F =>
      finset_two_mul_sq_sum_sq_sub_sum_pow_four_le F c (fun i _ => hc i))

private theorem neg_half_log_one_sub_half_exp_two_mul_sub_one_sq_le
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 11) :
    -(1 / 2 : ℝ) * Real.log (1 - (1 / 2 : ℝ) * (Real.exp (2 * x) - 1) ^ 2) ≤
      (5 / 4 : ℝ) * x ^ 2 := by
  have hexp_sub : Real.exp (2 * x) - 1 ≤ (221 / 100 : ℝ) * x := by
    let y₀ : ℝ := Real.exp (x / 64)
    have hy₀_pos : 0 < y₀ := Real.exp_pos _
    have hinv : (1 - x / 64) * y₀ ≤ 1 := by
      have h1 := Real.add_one_le_exp (-(x / 64))
      have hprod : Real.exp (-(x / 64)) * y₀ = 1 := by
        dsimp only [y₀]; rw [← Real.exp_add]; simp
      have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hy₀_pos)
      linarith
    have hc0 : y₀ ≤ 1 + (11 / 703 : ℝ) * x := by
      have hquad : 1 ≤ (1 - x / 64) * (1 + (11 / 703 : ℝ) * x) := by nlinarith
      nlinarith
    have sq_step : ∀ {u a b : ℝ}, 0 ≤ u → u ≤ 1 + a * x →
        2 * a + a ^ 2 * (1 / 11 : ℝ) ≤ b → u ^ 2 ≤ 1 + b * x := by
      intro u a b hu hua hab
      have h1 : u ^ 2 ≤ (1 + a * x) ^ 2 := by nlinarith
      have h2 : a ^ 2 * x ^ 2 ≤ a ^ 2 * (1 / 11 : ℝ) * x := by
        have hxx : x ^ 2 ≤ (1 / 11 : ℝ) * x := by nlinarith
        nlinarith [sq_nonneg a]
      nlinarith
    have hc1 : y₀ ^ 2 ≤ 1 + (314 / 10000 : ℝ) * x :=
      sq_step (le_of_lt hy₀_pos) hc0 (by norm_num)
    have hc2 : (y₀ ^ 2) ^ 2 ≤ 1 + (629 / 10000 : ℝ) * x :=
      sq_step (sq_nonneg _) hc1 (by norm_num)
    have hc3 : ((y₀ ^ 2) ^ 2) ^ 2 ≤ 1 + (1262 / 10000 : ℝ) * x :=
      sq_step (sq_nonneg _) hc2 (by norm_num)
    have hc4 : (((y₀ ^ 2) ^ 2) ^ 2) ^ 2 ≤ 1 + (2539 / 10000 : ℝ) * x :=
      sq_step (sq_nonneg _) hc3 (by norm_num)
    have hc5 : ((((y₀ ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤ 1 + (5137 / 10000 : ℝ) * x :=
      sq_step (sq_nonneg _) hc4 (by norm_num)
    have hc6 : (((((y₀ ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤ 1 + (10514 / 10000 : ℝ) * x :=
      sq_step (sq_nonneg _) hc5 (by norm_num)
    have hc7 : ((((((y₀ ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤ 1 + (221 / 100 : ℝ) * x :=
      sq_step (sq_nonneg _) hc6 (by norm_num)
    have hexp2x_eq : Real.exp (2 * x) = ((((((y₀ ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by
      have hpow128 : ((((((y₀ ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 = y₀ ^ (128 : ℕ) := by ring
      rw [hpow128]
      dsimp only [y₀]
      rw [← Real.exp_nat_mul]
      congr 1; ring
    linarith
  have hexp_sub_nn : 0 ≤ Real.exp (2 * x) - 1 := by
    have hge1 : 1 ≤ Real.exp (2 * x) := Real.one_le_exp (by linarith)
    linarith
  have hsq_le : (1 / 2 : ℝ) * (Real.exp (2 * x) - 1) ^ 2 ≤ (48841 / 20000 : ℝ) * x ^ 2 := by
    nlinarith
  have hexp_neg_le : Real.exp (-(5 / 2 : ℝ) * x ^ 2) ≤ 1 - (605 / 247 : ℝ) * x ^ 2 := by
    have h1 := Real.add_one_le_exp ((5 / 2 : ℝ) * x ^ 2)
    have hprod : Real.exp (-(5 / 2 : ℝ) * x ^ 2) * Real.exp ((5 / 2 : ℝ) * x ^ 2) = 1 := by
      rw [← Real.exp_add]; simp
    have hpos_e : 0 < Real.exp (-(5 / 2 : ℝ) * x ^ 2) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hpos_e)
    have hquad : 1 ≤ (1 - (605 / 247 : ℝ) * x ^ 2) * ((5 / 2 : ℝ) * x ^ 2 + 1) := by
      have hx_sq : x ^ 2 ≤ 1 / 121 := by nlinarith
      nlinarith [sq_nonneg x]
    nlinarith
  have harg_ge : Real.exp (-(5 / 2 : ℝ) * x ^ 2) ≤
      1 - (1 / 2 : ℝ) * (Real.exp (2 * x) - 1) ^ 2 := by
    nlinarith [sq_nonneg x]
  have hlog_ge : -(5 / 2 : ℝ) * x ^ 2 ≤
      Real.log (1 - (1 / 2 : ℝ) * (Real.exp (2 * x) - 1) ^ 2) := by
    have hlog := Real.log_le_log (Real.exp_pos _) harg_ge
    rwa [Real.log_exp] at hlog
  linarith

/-- Single-axis exterior-square quadratic doubling contraction (`b → 2 * b` for all `b ≥ 1`):
if `axisDoublingDefect N L μ b β ≤ 1 / 11` (`β ≥ 0`), then
`axisDoublingDefect N L μ (2 * b) β ≤ (5 / 4) * (axisDoublingDefect N L μ b β) ^ 2`. -/
theorem axisDoublingDefect_double_le_five_quarters_sq
    (N : ℕ) (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (μ : Fin 4) (b : ℕ) [NeZero b] {β : ℝ} (hβ : 0 ≤ β)
    (hx : axisDoublingDefect N L μ b β ≤ 1 / 11) :
    axisDoublingDefect N L μ (2 * b) β ≤
      (5 / 4 : ℝ) * (axisDoublingDefect N L μ b β) ^ 2 := by
  obtain ⟨ι, lam, hlam_nn, hsum⟩ := hasSum_update_axis_eigenvalues N L μ hβ
  set T₁ := partitionFunction N (Function.update L μ b) β
  set T₂ := partitionFunction N (Function.update L μ (2 * b)) β
  set T₄ := partitionFunction N (Function.update L μ (2 * (2 * b))) β
  have hT₁_pos : 0 < T₁ := partitionFunction_pos N (Function.update L μ b) β
  have hT₂_pos : 0 < T₂ := partitionFunction_pos N (Function.update L μ (2 * b)) β
  have hT₄_pos : 0 < T₄ := partitionFunction_pos N (Function.update L μ (2 * (2 * b))) β
  let c : ι → ℝ := fun j => (lam j) ^ b
  have hc_nn : ∀ j, 0 ≤ c j := fun j => pow_nonneg (hlam_nn j) b
  have hc1 : HasSum c T₁ := hsum b
  have hfn2 : (fun j : ι => (lam j) ^ (2 * b)) = fun j => (c j) ^ 2 := by
    funext j; dsimp only [c]; rw [← pow_mul, mul_comm]
  have hc2 : HasSum (fun j => (c j) ^ 2) T₂ := hfn2 ▸ (hsum (2 * b))
  have hfn4 : (fun j : ι => (lam j) ^ (2 * (2 * b))) = fun j => (c j) ^ 4 := by
    funext j; dsimp only [c]; rw [← pow_mul]; congr 1; ring
  have hc4 : HasSum (fun j => (c j) ^ 4) T₄ := hfn4 ▸ (hsum (2 * (2 * b)))
  have hext := hasSum_two_mul_sq_sub_four_le hc_nn hc1 hc2 hc4
  set x := axisDoublingDefect N L μ b β
  have hx_nn : 0 ≤ x := axisDoublingDefect_nonneg N L μ b hβ
  have hexp2x : Real.exp (2 * x) = T₁ ^ 2 / T₂ := by
    have h2x : 2 * x = Real.log (T₁ ^ 2 / T₂) := by
      change 2 * (Real.log T₁ - (1 / 2 : ℝ) * Real.log T₂) = Real.log (T₁ ^ 2 / T₂)
      rw [Real.log_div (ne_of_gt (sq_pos_of_pos hT₁_pos)) (ne_of_gt hT₂_pos), Real.log_pow]
      push_cast; ring
    rw [h2x, Real.exp_log (div_pos (sq_pos_of_pos hT₁_pos) hT₂_pos)]
  have hratio_ge : 1 - (1 / 2 : ℝ) * (Real.exp (2 * x) - 1) ^ 2 ≤ T₄ / T₂ ^ 2 := by
    rw [hexp2x]
    have hT₂_ne : T₂ ≠ 0 := ne_of_gt hT₂_pos
    have hT₂_sq_pos : 0 < T₂ ^ 2 := sq_pos_of_pos hT₂_pos
    have h2T₂_pos : 0 < 2 * T₂ ^ 2 := mul_pos (by norm_num : (0 : ℝ) < 2) hT₂_sq_pos
    have hdiv := div_le_div_of_nonneg_right hext (le_of_lt h2T₂_pos)
    have hL : 2 * (T₂ ^ 2 - T₄) / (2 * T₂ ^ 2) = 1 - T₄ / T₂ ^ 2 := by
      field_simp [hT₂_ne]
    have hR : (T₁ ^ 2 - T₂) ^ 2 / (2 * T₂ ^ 2) = (1 / 2 : ℝ) * (T₁ ^ 2 / T₂ - 1) ^ 2 := by
      field_simp [hT₂_ne]
    rw [hL, hR] at hdiv
    linarith
  have hpos_lhs : 0 < 1 - (1 / 2 : ℝ) * (Real.exp (2 * x) - 1) ^ 2 := by
    have hexp_le : Real.exp (2 * x) ≤ 4 / 3 := by
      have h1 := Real.add_one_le_exp (-(2 * x))
      have hprod : Real.exp (-(2 * x)) * Real.exp (2 * x) = 1 := by
        rw [← Real.exp_add]; simp
      have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (2 * x)))
      nlinarith
    have hexp_ge : 1 ≤ Real.exp (2 * x) := Real.one_le_exp (by linarith)
    nlinarith
  have hlog_ratio := Real.log_le_log hpos_lhs hratio_ge
  have hy_eq : axisDoublingDefect N L μ (2 * b) β = -(1 / 2 : ℝ) * Real.log (T₄ / T₂ ^ 2) := by
    change Real.log T₂ - (1 / 2 : ℝ) * Real.log T₄ = _
    rw [Real.log_div (ne_of_gt hT₄_pos) (ne_of_gt (sq_pos_of_pos hT₂_pos)), Real.log_pow]
    push_cast; ring
  have hy_le : axisDoublingDefect N L μ (2 * b) β ≤
      -(1 / 2 : ℝ) * Real.log (1 - (1 / 2 : ℝ) * (Real.exp (2 * x) - 1) ^ 2) := by
    rw [hy_eq]; linarith
  exact le_trans hy_le (neg_half_log_one_sub_half_exp_two_mul_sub_one_sq_le hx_nn hx)

/-! ## Section 4: 4-Axis Isotropic Single-Torus Quadratic Cascade (`a_N(2 b) ≤ 88 a_N(b)²`) -/

/-- Explicit 4D dimension tuple `(L₀, L₁, L₂, L₃)`. -/
def vec4Dim (L₀ L₁ L₂ L₃ : ℕ) : Fin 4 → ℕ
  | 0 => L₀
  | 1 => L₁
  | 2 => L₂
  | 3 => L₃

instance instNeZeroVec4Dim (L₀ L₁ L₂ L₃ : ℕ)
    [NeZero L₀] [NeZero L₁] [NeZero L₂] [NeZero L₃] (μ : Fin 4) :
    NeZero (vec4Dim L₀ L₁ L₂ L₃ μ) := by
  fin_cases μ <;> dsimp [vec4Dim] <;> infer_instance

/-- Half-box dimension `(b, 2 b, 2 b, 2 b)`. -/
def halfTorusDim (b : ℕ) : Fin 4 → ℕ :=
  vec4Dim b (2 * b) (2 * b) (2 * b)

/-- Isotropic doubled-box dimension `(2 b, 2 b, 2 b, 2 b)`. -/
def isoDoubleTorusDim (b : ℕ) : Fin 4 → ℕ :=
  vec4Dim (2 * b) (2 * b) (2 * b) (2 * b)

instance instNeZeroHalfTorusDim (b : ℕ) [NeZero b] (μ : Fin 4) :
    NeZero (halfTorusDim b μ) := by
  unfold halfTorusDim; infer_instance

instance instNeZeroIsoDoubleTorusDim (b : ℕ) [NeZero b] (μ : Fin 4) :
    NeZero (isoDoubleTorusDim b μ) := by
  unfold isoDoubleTorusDim; infer_instance

/-- Boundary-pin-free periodic single-torus Rényi-2 partition defect at block scale `b ≥ 1`:
`singleTorusPartitionDefect N b β := log Z_N(b, 2b, 2b, 2b; β) - (1 / 2) log Z_N(2b, 2b, 2b, 2b; β)`. -/
noncomputable def singleTorusPartitionDefect (N b : ℕ) [NeZero b] (β : ℝ) : ℝ :=
  Real.log (partitionFunction N (halfTorusDim b) β) -
    (1 / 2 : ℝ) * Real.log (partitionFunction N (isoDoubleTorusDim b) β)

theorem singleTorusPartitionDefect_congr (N : ℕ) {b₁ b₂ : ℕ} [NeZero b₁] [NeZero b₂]
    (hb : b₁ = b₂) (β : ℝ) :
    singleTorusPartitionDefect N b₁ β = singleTorusPartitionDefect N b₂ β := by
  subst hb; rfl

theorem singleTorusPartitionDefect_nonneg (N b : ℕ) [NeZero b] {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ singleTorusPartitionDefect N b β := by
  have hnn := axisDoublingDefect_nonneg N (isoDoubleTorusDim b) 0 b hβ
  unfold axisDoublingDefect at hnn
  have h1 : Function.update (isoDoubleTorusDim b) 0 b = halfTorusDim b := by
    funext μ; fin_cases μ <;> rfl
  have h2 : Function.update (isoDoubleTorusDim b) 0 (2 * b) = isoDoubleTorusDim b := by
    funext μ; fin_cases μ <;> rfl
  rw [partitionFunction_congr_dim N h1 β, partitionFunction_congr_dim N h2 β] at hnn
  exact hnn

private theorem axisDoublingDefect_congr_dim
    (N : ℕ) {L₁ L₂ : Fin 4 → ℕ} [∀ ν, NeZero (L₁ ν)] [∀ ν, NeZero (L₂ ν)]
    (hL : L₁ = L₂) (μ : Fin 4) {b₁ b₂ : ℕ} [NeZero b₁] [NeZero b₂] (hb : b₁ = b₂) (β : ℝ) :
    axisDoublingDefect N L₁ μ b₁ β = axisDoublingDefect N L₂ μ b₂ β := by
  unfold axisDoublingDefect
  have hu1 : Function.update L₁ μ b₁ = Function.update L₂ μ b₂ := by rw [hL, hb]
  have hu2 : Function.update L₁ μ (2 * b₁) = Function.update L₂ μ (2 * b₂) := by rw [hL, hb]
  rw [partitionFunction_congr_dim N hu1 β, partitionFunction_congr_dim N hu2 β]

private theorem axisDoublingDefect_step_next_axis_le
    (N : ℕ) (L : Fin 4 → ℕ) [∀ ρ, NeZero (L ρ)]
    (μ ν : Fin 4) (hμν : μ ≠ ν) (b : ℕ) [NeZero b]
    (hLμ : L μ = 2 * b) (hLν : L ν = 2 * b) {β : ℝ} (hβ : 0 ≤ β) :
    axisDoublingDefect N (Function.update L μ (4 * b)) ν b β ≤
      2 * axisDoublingDefect N L μ b β + axisDoublingDefect N L μ (2 * b) β := by
  let L' := Function.update L μ (4 * b)
  let H_μ := Function.update L μ b
  let H'_ν := Function.update L ν b
  let H_next := Function.update L' ν b
  have hperm_H : partitionFunction N H'_ν β = partitionFunction N H_μ β := by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap μ ν
    have hcomp : H'_ν ∘ σ = H_μ := by
      funext ρ
      by_cases hρμ : ρ = μ
      · subst hρμ
        change Function.update L ν b (Equiv.swap ρ ν ρ) = Function.update L ρ b ρ
        rw [Equiv.swap_apply_left, Function.update_self, Function.update_self]
      · by_cases hρν : ρ = ν
        · subst hρν
          change Function.update L ρ b (Equiv.swap μ ρ ρ) = Function.update L μ b ρ
          rw [Equiv.swap_apply_right, Function.update_of_ne hμν,
            Function.update_of_ne (Ne.symm hμν), hLμ, hLν]
        · change Function.update L ν b (Equiv.swap μ ν ρ) = Function.update L μ b ρ
          rw [Equiv.swap_apply_of_ne_of_ne hρμ hρν,
            Function.update_of_ne hρν, Function.update_of_ne hρμ]
    rw [← partitionFunction_comp_perm N σ H'_ν β]
    exact partitionFunction_congr_dim N hcomp β
  have hH_upd2 : Function.update H'_ν μ (2 * b) = H'_ν := by
    funext ρ
    by_cases h : ρ = μ
    · subst h; rw [Function.update_self]; dsimp only [H'_ν]
      rw [Function.update_of_ne hμν, hLμ]
    · rw [Function.update_of_ne h]
  have hH_upd4 : Function.update H'_ν μ (2 * (2 * b)) = H_next := by
    funext ρ
    by_cases h1 : ρ = μ
    · subst h1
      rw [Function.update_self]
      dsimp only [H_next, L']
      rw [Function.update_of_ne hμν, Function.update_self]
      omega
    · rw [Function.update_of_ne h1]
      dsimp only [H_next, H'_ν, L']
      by_cases h2 : ρ = ν
      · subst h2; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne h2, Function.update_of_ne h2, Function.update_of_ne h1]
  have hscreen : 0 ≤ Real.log (partitionFunction N H_μ β) -
      (1 / 2 : ℝ) * Real.log (partitionFunction N H_next β) := by
    have hnn := axisDoublingDefect_nonneg N H'_ν μ (2 * b) hβ
    unfold axisDoublingDefect at hnn
    rw [partitionFunction_congr_dim N hH_upd2 β,
      partitionFunction_congr_dim N hH_upd4 β, hperm_H] at hnn
    exact hnn
  have hL_self : Function.update L μ (2 * b) = L := by
    rw [← hLμ, Function.update_eq_self]
  have hL'_self : Function.update L' ν (2 * b) = L' := by
    funext ρ
    by_cases h : ρ = ν
    · subst h; rw [Function.update_self]; dsimp only [L']
      rw [Function.update_of_ne (Ne.symm hμν), hLν]
    · rw [Function.update_of_ne h]
  have hu_μ : axisDoublingDefect N L μ b β =
      Real.log (partitionFunction N H_μ β) - (1 / 2 : ℝ) * Real.log (partitionFunction N L β) := by
    unfold axisDoublingDefect
    rw [partitionFunction_congr_dim N hL_self β]
  have hy_μ : axisDoublingDefect N L μ (2 * b) β =
      Real.log (partitionFunction N L β) - (1 / 2 : ℝ) * Real.log (partitionFunction N L' β) := by
    unfold axisDoublingDefect
    have hu4 : Function.update L μ (2 * (2 * b)) = L' := by
      dsimp only [L']; congr 1; omega
    rw [partitionFunction_congr_dim N hL_self β, partitionFunction_congr_dim N hu4 β]
  have hu_next : axisDoublingDefect N L' ν b β =
      Real.log (partitionFunction N H_next β) -
        (1 / 2 : ℝ) * Real.log (partitionFunction N L' β) := by
    unfold axisDoublingDefect
    rw [partitionFunction_congr_dim N hL'_self β]
  change axisDoublingDefect N L' ν b β ≤ _
  rw [hu_next, hu_μ, hy_μ]
  linarith

/-- Joint 4-axis isotropic single-torus renormalization step and pressure contraction (`b → 2 * b`
for all `b ≥ 1`, `β ≥ 0`): whenever `singleTorusPartitionDefect N b β ≤ 1 / 100`,
1. `singleTorusPartitionDefect N (2 * b) β ≤ 88 * (singleTorusPartitionDefect N b β) ^ 2`,
2. `(2 * b : ℝ) ^ 4 * (torusPressure N (isoDoubleTorusDim b) β - torusPressure N (isoDoubleTorusDim (2 * b)) β) ≤ 20 * (singleTorusPartitionDefect N b β) ^ 2`,
3. `axisDoublingDefect N (isoDoubleTorusDim b) 0 (2 * b) β ≤ (5 / 4) * (singleTorusPartitionDefect N b β) ^ 2`. -/
theorem singleTorusPartitionDefect_two_mul_and_pressure_step_le
    (N b : ℕ) [NeZero b] {β : ℝ} (hβ : 0 ≤ β)
    (ha : singleTorusPartitionDefect N b β ≤ 1 / 100) :
    singleTorusPartitionDefect N (2 * b) β ≤
      88 * (singleTorusPartitionDefect N b β) ^ 2 ∧
    ((2 * b : ℕ) : ℝ) ^ 4 *
      (torusPressure N (isoDoubleTorusDim b) β -
        torusPressure N (isoDoubleTorusDim (2 * b)) β) ≤
      20 * (singleTorusPartitionDefect N b β) ^ 2 ∧
    axisDoublingDefect N (isoDoubleTorusDim b) 0 (2 * b) β ≤
      (5 / 4 : ℝ) * (singleTorusPartitionDefect N b β) ^ 2 := by
  let D₀ : Fin 4 → ℕ := vec4Dim (2 * b) (2 * b) (2 * b) (2 * b)
  let D₁ : Fin 4 → ℕ := vec4Dim (4 * b) (2 * b) (2 * b) (2 * b)
  let D₂ : Fin 4 → ℕ := vec4Dim (4 * b) (4 * b) (2 * b) (2 * b)
  let D₃ : Fin 4 → ℕ := vec4Dim (4 * b) (4 * b) (4 * b) (2 * b)
  let D₄ : Fin 4 → ℕ := vec4Dim (4 * b) (4 * b) (4 * b) (4 * b)
  have hD₀_upd : Function.update D₀ 0 (4 * b) = D₁ := by funext ν; fin_cases ν <;> rfl
  have hD₁_upd : Function.update D₁ 1 (4 * b) = D₂ := by funext ν; fin_cases ν <;> rfl
  have hD₂_upd : Function.update D₂ 2 (4 * b) = D₃ := by funext ν; fin_cases ν <;> rfl
  have hD₃_upd : Function.update D₃ 3 (4 * b) = D₄ := by funext ν; fin_cases ν <;> rfl
  let u₀ := axisDoublingDefect N D₀ 0 b β
  let u₁ := axisDoublingDefect N D₁ 1 b β
  let u₂ := axisDoublingDefect N D₂ 2 b β
  let u₃ := axisDoublingDefect N D₃ 3 b β
  let y₀ := axisDoublingDefect N D₀ 0 (2 * b) β
  let y₁ := axisDoublingDefect N D₁ 1 (2 * b) β
  let y₂ := axisDoublingDefect N D₂ 2 (2 * b) β
  let y₃ := axisDoublingDefect N D₃ 3 (2 * b) β
  have hu₀_eq : u₀ = singleTorusPartitionDefect N b β := by
    dsimp only [u₀]
    unfold axisDoublingDefect singleTorusPartitionDefect
    have h1 : Function.update D₀ 0 b = halfTorusDim b := by funext ν; fin_cases ν <;> rfl
    have h2 : Function.update D₀ 0 (2 * b) = isoDoubleTorusDim b := by
      funext ν; fin_cases ν <;> rfl
    rw [partitionFunction_congr_dim N h1 β, partitionFunction_congr_dim N h2 β]
  have hy₃_eq : y₃ = singleTorusPartitionDefect N (2 * b) β := by
    dsimp only [y₃]
    unfold axisDoublingDefect singleTorusPartitionDefect
    have h1 : Function.update D₃ 3 (2 * b) = D₃ := by funext ν; fin_cases ν <;> rfl
    have hperm : partitionFunction N D₃ β = partitionFunction N (halfTorusDim (2 * b)) β := by
      let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 3
      have hcomp : D₃ ∘ σ = halfTorusDim (2 * b) := by
        funext ν
        fin_cases ν <;>
          (simp [Function.comp, σ, D₃, halfTorusDim, vec4Dim, Equiv.swap_apply_def]; try omega)
      rw [← partitionFunction_comp_perm N σ D₃ β]
      exact partitionFunction_congr_dim N hcomp β
    have h2 : Function.update D₃ 3 (2 * (2 * b)) = isoDoubleTorusDim (2 * b) := by
      funext ν
      fin_cases ν <;> (simp [D₃, isoDoubleTorusDim, vec4Dim]; try omega)
    rw [partitionFunction_congr_dim N h1 β, hperm, partitionFunction_congr_dim N h2 β]
  have hu₀_nn : 0 ≤ u₀ := axisDoublingDefect_nonneg N D₀ 0 b hβ
  have hu₁_nn : 0 ≤ u₁ := axisDoublingDefect_nonneg N D₁ 1 b hβ
  have hu₂_nn : 0 ≤ u₂ := axisDoublingDefect_nonneg N D₂ 2 b hβ
  have hu₃_nn : 0 ≤ u₃ := axisDoublingDefect_nonneg N D₃ 3 b hβ
  have hu₀_le : u₀ ≤ 1 / 100 := hu₀_eq ▸ ha
  have hy₀ : y₀ ≤ (5 / 4 : ℝ) * u₀ ^ 2 :=
    axisDoublingDefect_double_le_five_quarters_sq N D₀ 0 b hβ (by linarith)
  have hstep1 : u₁ ≤ 2 * u₀ + y₀ := by
    dsimp only [u₁, u₀, y₀]
    rw [← axisDoublingDefect_congr_dim N hD₀_upd 1 rfl β]
    exact axisDoublingDefect_step_next_axis_le N D₀ 0 1 (by decide) b rfl rfl hβ
  have hu₁_lin : u₁ ≤ (161 / 80 : ℝ) * u₀ := by nlinarith
  have hy₁ : y₁ ≤ (5 / 4 : ℝ) * u₁ ^ 2 :=
    axisDoublingDefect_double_le_five_quarters_sq N D₁ 1 b hβ (by linarith)
  have hy₁_u₀ : y₁ ≤ (25921 / 5120 : ℝ) * u₀ ^ 2 := by
    have hsq : u₁ ^ 2 ≤ ((161 / 80 : ℝ) * u₀) ^ 2 := by nlinarith
    nlinarith
  have hstep2 : u₂ ≤ 2 * u₁ + y₁ := by
    dsimp only [u₂, u₁, y₁]
    rw [← axisDoublingDefect_congr_dim N hD₁_upd 2 rfl β]
    exact axisDoublingDefect_step_next_axis_le N D₁ 1 2 (by decide) b rfl rfl hβ
  have hu₂_lin : u₂ ≤ (1019 / 250 : ℝ) * u₀ := by nlinarith
  have hy₂ : y₂ ≤ (5 / 4 : ℝ) * u₂ ^ 2 :=
    axisDoublingDefect_double_le_five_quarters_sq N D₂ 2 b hβ (by linarith)
  have hy₂_u₀ : y₂ ≤ (1038361 / 50000 : ℝ) * u₀ ^ 2 := by
    have hsq : u₂ ^ 2 ≤ ((1019 / 250 : ℝ) * u₀) ^ 2 := by nlinarith
    nlinarith
  have hstep3 : u₃ ≤ 2 * u₂ + y₂ := by
    dsimp only [u₃, u₂, y₂]
    rw [← axisDoublingDefect_congr_dim N hD₂_upd 3 rfl β]
    exact axisDoublingDefect_step_next_axis_le N D₂ 2 3 (by decide) b rfl rfl hβ
  have hu₃_lin : u₃ ≤ (4181 / 500 : ℝ) * u₀ := by nlinarith
  have hy₃ : y₃ ≤ (5 / 4 : ℝ) * u₃ ^ 2 :=
    axisDoublingDefect_double_le_five_quarters_sq N D₃ 3 b hβ (by linarith)
  have hy₃_u₀ : y₃ ≤ 88 * u₀ ^ 2 := by
    have hsq : u₃ ^ 2 ≤ ((4181 / 500 : ℝ) * u₀) ^ 2 := by nlinarith
    nlinarith
  have hD₀_iso : isoDoubleTorusDim b = D₀ := rfl
  have hD₄_iso : isoDoubleTorusDim (2 * b) = D₄ := by
    funext ν; fin_cases ν <;> (dsimp [D₄, isoDoubleTorusDim, vec4Dim]; omega)
  have hy_def : ∀ (X Y : Fin 4 → ℕ) [∀ ν, NeZero (X ν)] [∀ ν, NeZero (Y ν)] (μ : Fin 4),
      X μ = 2 * b → Function.update X μ (4 * b) = Y →
      axisDoublingDefect N X μ (2 * b) β =
        Real.log (partitionFunction N X β) -
          (1 / 2 : ℝ) * Real.log (partitionFunction N Y β) := by
    intro X Y _ _ μ hX hXY
    unfold axisDoublingDefect
    have hu2 : Function.update X μ (2 * b) = X := by
      rw [← hX, Function.update_eq_self]
    have hu4 : Function.update X μ (2 * (2 * b)) = Y := by
      rw [← hXY]; congr 1; omega
    rw [partitionFunction_congr_dim N hu2 β, partitionFunction_congr_dim N hu4 β]
  have hy₀_d : y₀ = Real.log (partitionFunction N D₀ β) -
      (1 / 2 : ℝ) * Real.log (partitionFunction N D₁ β) := hy_def D₀ D₁ 0 rfl hD₀_upd
  have hy₁_d : y₁ = Real.log (partitionFunction N D₁ β) -
      (1 / 2 : ℝ) * Real.log (partitionFunction N D₂ β) := hy_def D₁ D₂ 1 rfl hD₁_upd
  have hy₂_d : y₂ = Real.log (partitionFunction N D₂ β) -
      (1 / 2 : ℝ) * Real.log (partitionFunction N D₃ β) := hy_def D₂ D₃ 2 rfl hD₂_upd
  have hy₃_d : y₃ = Real.log (partitionFunction N D₃ β) -
      (1 / 2 : ℝ) * Real.log (partitionFunction N D₄ β) := hy_def D₃ D₄ 3 rfl hD₃_upd
  have hvol_D₀ : (∏ ν : Fin 4, (D₀ ν : ℝ)) = ((2 * b : ℕ) : ℝ) ^ 4 := by
    rw [Fin.prod_univ_four]; dsimp [D₀, vec4Dim]; ring
  have hvol_D₄ : (∏ ν : Fin 4, (D₄ ν : ℝ)) = 16 * ((2 * b : ℕ) : ℝ) ^ 4 := by
    rw [Fin.prod_univ_four]; dsimp [D₄, vec4Dim]
    have h42 : ((4 * b : ℕ) : ℝ) = 2 * ((2 * b : ℕ) : ℝ) := by push_cast; ring
    rw [h42]; ring
  have h2b_pos : 0 < ((2 * b : ℕ) : ℝ) ^ 4 :=
    pow_pos (Nat.cast_pos.mpr (by have := NeZero.pos b; omega)) 4
  have hpress_eq : ((2 * b : ℕ) : ℝ) ^ 4 *
      (torusPressure N (isoDoubleTorusDim b) β -
        torusPressure N (isoDoubleTorusDim (2 * b)) β) =
      y₀ + (1 / 2 : ℝ) * y₁ + (1 / 4 : ℝ) * y₂ + (1 / 8 : ℝ) * y₃ := by
    rw [torusPressure_congr_dim N hD₀_iso β, torusPressure_congr_dim N hD₄_iso β]
    unfold torusPressure
    rw [hvol_D₀, hvol_D₄, hy₀_d, hy₁_d, hy₂_d, hy₃_d]
    have halg : ∀ (V A B : ℝ), V ≠ 0 → V * (A / V - B / (16 * V)) = A - (1 / 16 : ℝ) * B := by
      intro V A B hV; field_simp [hV]
    rw [halg (((2 * b : ℕ) : ℝ) ^ 4) _ _ (ne_of_gt h2b_pos)]
    ring
  have hpress_le : ((2 * b : ℕ) : ℝ) ^ 4 *
      (torusPressure N (isoDoubleTorusDim b) β -
        torusPressure N (isoDoubleTorusDim (2 * b)) β) ≤ 20 * u₀ ^ 2 := by
    rw [hpress_eq]
    nlinarith [sq_nonneg u₀]
  refine ⟨?_, ?_, ?_⟩
  · rwa [← hy₃_eq, ← hu₀_eq]
  · rwa [← hu₀_eq]
  · rw [← hu₀_eq]; exact hy₀

/-- 4-axis quadratic single-torus renormalization step `a_N(2 * b) ≤ 88 * a_N(b)^2` for all
`b ≥ 1` and `β ≥ 0` whenever `a_N(b) ≤ 1 / 100`. -/
theorem singleTorusPartitionDefect_two_mul_le_eightyEight_mul_sq
    (N b : ℕ) [NeZero b] {β : ℝ} (hβ : 0 ≤ β)
    (ha : singleTorusPartitionDefect N b β ≤ 1 / 100) :
    singleTorusPartitionDefect N (2 * b) β ≤
      88 * (singleTorusPartitionDefect N b β) ^ 2 :=
  (singleTorusPartitionDefect_two_mul_and_pressure_step_le N b hβ ha).1

/-- Arbitrary-depth super-exponential 4-axis isotropic doubling cascade (`b → 2^n * b` for all
`b ≥ 1`, `β ≥ 0`): whenever `singleTorusPartitionDefect N b β ≤ 1 / 100`,
`88 * singleTorusPartitionDefect N (2^n * b) β ≤ (88 * singleTorusPartitionDefect N b β)^(2^n)`
and `singleTorusPartitionDefect N (2^n * b) β ≤ (1 / 88) * (22 / 25)^(2^n)` for every `n : ℕ`. -/
theorem singleTorusPartitionDefect_pow_two_mul_le
    (N b : ℕ) [NeZero b] {β : ℝ} (hβ : 0 ≤ β)
    (ha : singleTorusPartitionDefect N b β ≤ 1 / 100) :
    ∀ n : ℕ,
      88 * singleTorusPartitionDefect N (2 ^ n * b) β ≤
        (88 * singleTorusPartitionDefect N b β) ^ (2 ^ n) ∧
      singleTorusPartitionDefect N (2 ^ n * b) β ≤
        (1 / 88 : ℝ) * (22 / 25 : ℝ) ^ (2 ^ n) := by
  have ha_nn : 0 ≤ singleTorusPartitionDefect N b β :=
    singleTorusPartitionDefect_nonneg N b hβ
  have h88_le : 88 * singleTorusPartitionDefect N b β ≤ 22 / 25 := by linarith
  intro n
  induction n with
  | zero =>
      have h0 : 2 ^ 0 * b = b := by simp
      rw [singleTorusPartitionDefect_congr N h0 β, pow_zero, pow_one, pow_one]
      exact ⟨le_refl _, by linarith⟩
  | succ k ih =>
      let bk : ℕ := 2 ^ k * b
      have h2bk : 2 ^ (k + 1) * b = 2 * bk := by dsimp [bk]; ring
      have hpow_le : (22 / 25 : ℝ) ^ (2 ^ k) ≤ 22 / 25 := by
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hm := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 22 / 25)
          (by norm_num : (22 / 25 : ℝ) ≤ 1) hpos
        simpa using hm
      have hbk_le : singleTorusPartitionDefect N bk β ≤ 1 / 100 := by
        have h1 := ih.2
        change singleTorusPartitionDefect N bk β ≤ _ at h1
        linarith
      have hstep := singleTorusPartitionDefect_two_mul_le_eightyEight_mul_sq N bk hβ hbk_le
      have hbk_nn : 0 ≤ singleTorusPartitionDefect N bk β :=
        singleTorusPartitionDefect_nonneg N bk hβ
      rw [singleTorusPartitionDefect_congr N h2bk β]
      have hmul88 : 88 * singleTorusPartitionDefect N (2 * bk) β ≤
          (88 * singleTorusPartitionDefect N bk β) ^ 2 := by nlinarith
      have hsq1 : (88 * singleTorusPartitionDefect N bk β) ^ 2 ≤
          ((88 * singleTorusPartitionDefect N b β) ^ (2 ^ k)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) ih.1 2
      have hexp_eq : ((88 * singleTorusPartitionDefect N b β) ^ (2 ^ k)) ^ 2 =
          (88 * singleTorusPartitionDefect N b β) ^ (2 ^ (k + 1)) := by
        rw [← pow_mul, pow_succ]
      have hfirst : 88 * singleTorusPartitionDefect N (2 * bk) β ≤
          (88 * singleTorusPartitionDefect N b β) ^ (2 ^ (k + 1)) :=
        le_trans hmul88 (hexp_eq ▸ hsq1)
      have hsecond_88 : (88 * singleTorusPartitionDefect N b β) ^ (2 ^ (k + 1)) ≤
          (22 / 25 : ℝ) ^ (2 ^ (k + 1)) :=
        pow_le_pow_left₀ (by positivity) h88_le _
      exact ⟨hfirst, by linarith⟩

/-! ## Section 5: Physical Transfer Vacuum Dominance and Spectral-Gap Extraction -/

private theorem clm_pow_isSymmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E →L[ℂ] E} (hT : T.IsSymmetric) (n : ℕ) :
    ∀ x y : E, ⟪(T ^ n) x, y⟫_ℂ = ⟪x, (T ^ n) y⟫_ℂ := by
  induction n with
  | zero =>
      intro x y
      exact rfl
  | succ k ih =>
      intro x y
      have hleft : (T ^ (k + 1)) x = T ((T ^ k) x) := by
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      have hright : (T ^ (k + 1)) y = (T ^ k) (T y) := by
        rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      have h1 : ⟪T ((T ^ k) x), y⟫_ℂ = ⟪(T ^ k) x, T y⟫_ℂ := hT ((T ^ k) x) y
      rw [hleft, hright, h1, ih x (T y)]

/-- Doubling defect along axis `0` for spatial torus `S : Fin 3 → ℕ` and slab thickness `b ≥ 1`:
`temporalDoublingDefect N b S β := log Z_N(Fin.cons b S; β) - (1 / 2) log Z_N(Fin.cons (2 * b) S; β)`. -/
noncomputable def temporalDoublingDefect (N b : ℕ) [NeZero b]
    (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] (β : ℝ) : ℝ :=
  Real.log (partitionFunction N (Fin.cons b S) β) -
    (1 / 2 : ℝ) * Real.log (partitionFunction N (Fin.cons (2 * b) S) β)

/-- On the isotropic spatial torus `S = (2 b, 2 b, 2 b)`, `temporalDoublingDefect` coincides
identically with `singleTorusPartitionDefect N b β`. -/
theorem temporalDoublingDefect_const_two_mul_eq_singleTorusPartitionDefect
    (N b : ℕ) [NeZero b] (β : ℝ) :
    temporalDoublingDefect N b (fun _ => 2 * b) β = singleTorusPartitionDefect N b β := by
  unfold temporalDoublingDefect singleTorusPartitionDefect
  have h1 : (Fin.cons b (fun _ : Fin 3 => 2 * b) : Fin 4 → ℕ) = halfTorusDim b := by
    funext μ; fin_cases μ <;> rfl
  have h2 : (Fin.cons (2 * b) (fun _ : Fin 3 => 2 * b) : Fin 4 → ℕ) = isoDoubleTorusDim b := by
    funext μ; fin_cases μ <;> rfl
  rw [partitionFunction_congr_dim N h1 β, partitionFunction_congr_dim N h2 β]

/-- General positive-operator vacuum dominance and spectral-gap extraction from a single
Rényi-2 trace doubling defect:
Let `T : E →L[ℂ] E` be a positive operator on a complex Hilbert space `E` with orthonormal
eigenbasis `e : HilbertBasis ι ℂ E` and nonnegative eigenvalues `lam : ι → ℝ` such that
`∑_j (lam j)^b = Z₁ > 0` and `∑_j (lam j)^(2 b) = Z₂ > 0`. Whenever
`a := log Z₁ - (1 / 2) log Z₂ < (1 / 2) log 2`, there exist a normalized eigenvector `Ω` and
positive eigenvalue `lam₀ > 0` of `T` with `((1 + δ) / 2) Z₁ ≤ lam₀ ^ b` and
`‖(T ^ b) ψ‖ ≤ ((1 - δ) / (1 + δ)) lam₀ ^ b ‖ψ‖` on `Ωᗮ`, where `δ = √(2 e^{-2 a} - 1)`. -/
theorem exists_vacuum_and_spectralGap_of_hasSum_eigenvalues
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T : E →L[ℂ] E} (hT_pos : T.IsPositive)
    {ι : Type*} (e : HilbertBasis ι ℂ E) (lam : ι → ℝ)
    (hlam_nn : ∀ j, 0 ≤ lam j)
    (heig : ∀ j, T (e j) = (lam j : ℂ) • e j)
    (b : ℕ) [NeZero b] {Z₁ Z₂ a : ℝ}
    (hZ₁_pos : 0 < Z₁) (hZ₂_pos : 0 < Z₂)
    (hsum1 : HasSum (fun j => (lam j) ^ b) Z₁)
    (hsum2 : HasSum (fun j => (lam j) ^ (2 * b)) Z₂)
    (ha_def : a = Real.log Z₁ - (1 / 2 : ℝ) * Real.log Z₂)
    (ha_lt : a < (1 / 2 : ℝ) * Real.log 2) :
    ∃ (Ω : E) (lam₀ : ℝ),
      ‖Ω‖ = 1 ∧
      0 < lam₀ ∧
      T Ω = (lam₀ : ℂ) • Ω ∧
      ((1 + Real.sqrt (2 * Real.exp (-2 * a) - 1)) / 2) * Z₁ ≤ lam₀ ^ b ∧
      ∀ ψ : E, ⟪Ω, ψ⟫_ℂ = 0 →
        ‖(T ^ b) ψ‖ ≤
          ((1 - Real.sqrt (2 * Real.exp (-2 * a) - 1)) /
            (1 + Real.sqrt (2 * Real.exp (-2 * a) - 1))) * lam₀ ^ b * ‖ψ‖ := by
  have hZ₁_ne : Z₁ ≠ 0 := ne_of_gt hZ₁_pos
  let p : ι → ℝ := fun j => (lam j ^ b) / Z₁
  have hp_nn : ∀ j, 0 ≤ p j := fun j => div_nonneg (pow_nonneg (hlam_nn j) b) (le_of_lt hZ₁_pos)
  have hp1 : HasSum p 1 := by
    have hd := hsum1.div_const Z₁
    rwa [div_self hZ₁_ne] at hd
  have hexp2a : Real.exp (-2 * a) = Z₂ / Z₁ ^ 2 := by
    have harg : -2 * a = Real.log (Z₂ / Z₁ ^ 2) := by
      rw [ha_def, Real.log_div (ne_of_gt hZ₂_pos) (ne_of_gt (sq_pos_of_pos hZ₁_pos)), Real.log_pow]
      push_cast; ring
    rw [harg, Real.exp_log (div_pos hZ₂_pos (sq_pos_of_pos hZ₁_pos))]
  have hp2 : HasSum (fun j => (p j) ^ 2) (Real.exp (-2 * a)) := by
    rw [hexp2a]
    have hd := hsum2.div_const (Z₁ ^ 2)
    have hfn : (fun j : ι => (lam j) ^ (2 * b) / Z₁ ^ 2) = fun j => (p j) ^ 2 := by
      funext j; dsimp only [p]
      rw [div_pow, ← pow_mul, mul_comm]
    exact hfn ▸ hd
  have hhalf_lt : (1 / 2 : ℝ) < Real.exp (-2 * a) := by
    have hlog_half : Real.log (1 / 2 : ℝ) < -2 * a := by
      rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]
      linarith
    have he := Real.exp_lt_exp.mpr hlog_half
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)] at he
  have hexists_j₀ : ∃ j₀ : ι, (1 / 2 : ℝ) < p j₀ := by
    by_contra hnot
    have hnot' : ∀ j, p j ≤ 1 / 2 := fun j => not_lt.mp fun h => hnot ⟨j, h⟩
    have hle_pt : ∀ j, (p j) ^ 2 ≤ (1 / 2 : ℝ) * p j := fun j => by
      have := hp_nn j; have := hnot' j; nlinarith
    have hle_sum := hasSum_le hle_pt hp2 (hp1.mul_left (1 / 2 : ℝ))
    linarith
  obtain ⟨j₀, hj₀_gt⟩ := hexists_j₀
  classical
  have hp_j₀_le1 : p j₀ ≤ 1 := by
    have hsing := sum_le_hasSum ({j₀} : Finset ι) (fun k _ => hp_nn k) hp1
    simpa using hsing
  let s : ℝ := 1 - p j₀
  have hs_nn : 0 ≤ s := by dsimp [s]; linarith
  have hs_lt_half : s < 1 / 2 := by dsimp [s]; linarith
  have hp_other_le : ∀ j : ι, j ≠ j₀ → p j ≤ s := by
    intro j hj
    have hpair := sum_le_hasSum ({j₀, j} : Finset ι) (fun k _ => hp_nn k) hp1
    rw [Finset.sum_pair hj.symm] at hpair
    dsimp only [s]; linarith
  let r : ι → ℝ := fun j => if j = j₀ then 0 else p j
  have hr_nn : ∀ j, 0 ≤ r j := fun j => by
    dsimp only [r]; split_ifs with h
    · exact le_rfl
    · exact hp_nn j
  have hr_le_s : ∀ j, r j ≤ s := fun j => by
    dsimp only [r]; split_ifs with h
    · exact hs_nn
    · exact hp_other_le j h
  have hr1 : HasSum r s := by
    have hq : HasSum (fun j => if j = j₀ then p j₀ else (0 : ℝ)) (p j₀) :=
      hasSum_ite_eq j₀ (p j₀)
    have hdiff := hp1.sub hq
    have hfn : (fun j : ι => p j - (if j = j₀ then p j₀ else 0)) = r := by
      funext j; dsimp only [r]; split_ifs with h
      · subst h; ring
      · ring
    exact hfn ▸ hdiff
  have hr2 : HasSum (fun j => (r j) ^ 2) (Real.exp (-2 * a) - (p j₀) ^ 2) := by
    have hq2 : HasSum (fun j => if j = j₀ then (p j₀) ^ 2 else (0 : ℝ)) ((p j₀) ^ 2) :=
      hasSum_ite_eq j₀ ((p j₀) ^ 2)
    have hdiff := hp2.sub hq2
    have hfn : (fun j : ι => (p j) ^ 2 - (if j = j₀ then (p j₀) ^ 2 else 0)) =
        fun j => (r j) ^ 2 := by
      funext j; dsimp only [r]; split_ifs with h
      · subst h; ring
      · ring
    exact hfn ▸ hdiff
  have hr2_le : Real.exp (-2 * a) - (p j₀) ^ 2 ≤ s ^ 2 := by
    have hpt : ∀ j, (r j) ^ 2 ≤ s * r j := fun j => by
      have := hr_nn j; have := hr_le_s j; nlinarith
    have hle := hasSum_le hpt hr2 (hr1.mul_left s)
    rwa [← sq] at hle
  set δ : ℝ := Real.sqrt (2 * Real.exp (-2 * a) - 1)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by linarith)
  have h1m2s_ge : δ ≤ 1 - 2 * s := by
    have hsq_ge : 2 * Real.exp (-2 * a) - 1 ≤ (1 - 2 * s) ^ 2 := by
      have hp_s : p j₀ = 1 - s := by dsimp [s]; ring
      rw [hp_s] at hr2_le
      nlinarith
    have hsqrt_le := Real.sqrt_le_sqrt hsq_ge
    rwa [Real.sqrt_sq (by linarith)] at hsqrt_le
  have hs_ub : s ≤ (1 - δ) / 2 := by linarith
  have hp_j₀_lb : (1 + δ) / 2 ≤ p j₀ := by dsimp [s] at hs_ub; linarith
  have hlam₀_pow_lb : ((1 + δ) / 2) * Z₁ ≤ (lam j₀) ^ b := by
    have hm := mul_le_mul_of_nonneg_right hp_j₀_lb (le_of_lt hZ₁_pos)
    have hpZ : p j₀ * Z₁ = (lam j₀) ^ b := div_mul_cancel₀ _ hZ₁_ne
    rwa [hpZ] at hm
  have hlam₀_pos : 0 < lam j₀ := by
    have hpow_pos : 0 < (lam j₀) ^ b :=
      lt_of_lt_of_le (mul_pos (by linarith) hZ₁_pos) hlam₀_pow_lb
    by_contra hle0
    have h0 : lam j₀ = 0 := le_antisymm (not_lt.mp hle0) (hlam_nn j₀)
    rw [h0, zero_pow (NeZero.ne b)] at hpow_pos
    exact lt_irrefl 0 hpow_pos
  set ρ : ℝ := (1 - δ) / (1 + δ)
  have hρ_nn : 0 ≤ ρ := by
    have hδ_le1 : δ ≤ 1 := by linarith
    exact div_nonneg (by linarith) (by linarith)
  have hlam_other_le : ∀ j : ι, j ≠ j₀ → (lam j) ^ b ≤ ρ * (lam j₀) ^ b := by
    intro j hj
    have hpj : p j ≤ ((1 - δ) / 2) := le_trans (hp_other_le j hj) hs_ub
    have h1d_pos : 0 < (1 + δ) / 2 := by linarith
    have hrat : p j ≤ ρ * p j₀ := by
      have h1 : p j * ((1 + δ) / 2) ≤ ((1 - δ) / 2) * p j₀ := by
        calc p j * ((1 + δ) / 2)
            ≤ ((1 - δ) / 2) * ((1 + δ) / 2) :=
              mul_le_mul_of_nonneg_right hpj (le_of_lt h1d_pos)
          _ ≤ ((1 - δ) / 2) * p j₀ :=
              mul_le_mul_of_nonneg_left hp_j₀_lb (by linarith [hs_nn, hs_ub])
      dsimp only [ρ]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 + δ)]
      have h1_lin : p j * (1 + δ) = 2 * (p j * ((1 + δ) / 2)) := by ring
      have h2_lin : (1 - δ) * p j₀ = 2 * (((1 - δ) / 2) * p j₀) := by ring
      linarith
    have hm := mul_le_mul_of_nonneg_right hrat (le_of_lt hZ₁_pos)
    have hpZ_j : p j * Z₁ = (lam j) ^ b := div_mul_cancel₀ _ hZ₁_ne
    have hpZ_0 : (ρ * p j₀) * Z₁ = ρ * (lam j₀) ^ b := by
      rw [mul_assoc, div_mul_cancel₀ _ hZ₁_ne]
    rwa [hpZ_j, hpZ_0] at hm
  have hTb_symm : ∀ x y : E, ⟪(T ^ b) x, y⟫_ℂ = ⟪x, (T ^ b) y⟫_ℂ :=
    clm_pow_isSymmetric hT_pos.isSymmetric b
  refine ⟨e j₀, lam j₀, e.orthonormal.1 j₀, hlam₀_pos, heig j₀, hlam₀_pow_lb, fun ψ hψ_ortho => ?_⟩
  have hparseval : ∀ φ : E, HasSum (fun j : ι => ‖⟪e j, φ⟫_ℂ‖ ^ 2) (‖φ‖ ^ 2) := by
    intro φ
    have hC := e.hasSum_inner_mul_inner φ φ
    have hre := Complex.reCLM.hasSum hC
    have hgoal_rhs : (⟪φ, φ⟫_ℂ).re = ‖φ‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [show Complex.reCLM ⟪φ, φ⟫_ℂ = (⟪φ, φ⟫_ℂ).re from rfl, hgoal_rhs] at hre
    have hfn : (fun j : ι => (⟪φ, e j⟫_ℂ * ⟪e j, φ⟫_ℂ).re) = fun j => ‖⟪e j, φ⟫_ℂ‖ ^ 2 := by
      funext j
      rw [← inner_conj_symm φ (e j), mul_comm, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    exact hfn ▸ hre
  have hcoeff_Tb : ∀ j : ι,
      ‖⟪e j, (T ^ b) ψ⟫_ℂ‖ ^ 2 = ((lam j ^ b) ^ 2) * ‖⟪e j, ψ⟫_ℂ‖ ^ 2 := by
    intro j
    have hsym := (hTb_symm (e j) ψ).symm
    rw [hsym, clm_pow_eigenvector T (e j) (lam j) (heig j) b, inner_smul_left]
    simp only [Complex.conj_ofReal, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (hlam_nn j) b), mul_pow]
  have hTb_sum := hparseval ((T ^ b) ψ)
  simp_rw [hcoeff_Tb] at hTb_sum
  have hψ_sum := (hparseval ψ).mul_left ((ρ * (lam j₀) ^ b) ^ 2)
  have hterm_le : ∀ j : ι,
      ((lam j ^ b) ^ 2) * ‖⟪e j, ψ⟫_ℂ‖ ^ 2 ≤
        ((ρ * (lam j₀) ^ b) ^ 2) * ‖⟪e j, ψ⟫_ℂ‖ ^ 2 := by
    intro j
    by_cases hj : j = j₀
    · subst hj
      simp [hψ_ortho]
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact pow_le_pow_left₀ (pow_nonneg (hlam_nn j) b) (hlam_other_le j hj) 2
  have hsq_le : ‖(T ^ b) ψ‖ ^ 2 ≤ (ρ * (lam j₀) ^ b * ‖ψ‖) ^ 2 := by
    have h1 := hasSum_le hterm_le hTb_sum hψ_sum
    rwa [← mul_pow] at h1
  have hrhs_nn : 0 ≤ ρ * (lam j₀) ^ b * ‖ψ‖ :=
    mul_nonneg (mul_nonneg hρ_nn (pow_nonneg (le_of_lt hlam₀_pos) b)) (norm_nonneg ψ)
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hrhs_nn] at hsqrt

/-- Physical transfer vacuum dominance and spectral-gap extraction from a single periodic
partition-function doubling defect:
Let `S : Fin 3 → ℕ` (`S j ≥ 1`), `b ≥ 1`, `β ≥ 0`, and `a := temporalDoublingDefect N b S β`.
Whenever `a < (1 / 2) log 2` (in particular whenever `a ≤ 1 / 100`), there exist a normalized
eigenvector `Ω ∈ gaugeFixed (S := S) (N := N)` (`‖Ω‖ = 1`) and positive eigenvalue `λ₀ > 0` of
`spatialPhysicalWilsonTransfer β` such that:
1. `spatialPhysicalWilsonTransfer β Ω = (λ₀ : ℂ) • Ω`,
2. `((1 + √(2 e^{-2 a} - 1)) / 2) * Z_N(Fin.cons b S; β) ≤ λ₀ ^ b`, and
3. for every physical state `ψ ∈ gaugeFixed (S := S) (N := N)` orthogonal to `Ω` (`⟪Ω, ψ⟫_ℂ = 0`),
   `‖(spatialPhysicalWilsonTransfer β ^ b) ψ‖ ≤ ((1 - √(2 e^{-2 a} - 1)) / (1 + √(2 e^{-2 a} - 1))) * λ₀ ^ b * ‖ψ‖`. -/
theorem exists_vacuum_and_spectralGap_of_doublingDefect_lt
    (N b : ℕ) [NeZero b] (S : Fin 3 → ℕ) [∀ j, NeZero (S j)]
    {β : ℝ} (hβ : 0 ≤ β)
    (ha_lt : temporalDoublingDefect N b S β < (1 / 2 : ℝ) * Real.log 2) :
    ∃ (Ω : gaugeFixed (S := S) (N := N)) (lam₀ : ℝ),
      ‖Ω‖ = 1 ∧
      0 < lam₀ ∧
      spatialPhysicalWilsonTransfer (S := S) (N := N) β Ω = (lam₀ : ℂ) • Ω ∧
      ((1 + Real.sqrt (2 * Real.exp (-2 * temporalDoublingDefect N b S β) - 1)) / 2) *
          partitionFunction N (Fin.cons b S) β ≤ lam₀ ^ b ∧
      ∀ ψ : gaugeFixed (S := S) (N := N), ⟪Ω, ψ⟫_ℂ = 0 →
        ‖(spatialPhysicalWilsonTransfer (S := S) (N := N) β ^ b) ψ‖ ≤
          ((1 - Real.sqrt (2 * Real.exp (-2 * temporalDoublingDefect N b S β) - 1)) /
            (1 + Real.sqrt (2 * Real.exp (-2 * temporalDoublingDefect N b S β) - 1))) *
              lam₀ ^ b * ‖ψ‖ := by
  obtain ⟨ι, e, lam, hlam_nn, heig, hsum⟩ :=
    exists_hilbertBasis_eigenvalues_spatialPhysicalWilsonTransfer N S hβ
  exact exists_vacuum_and_spectralGap_of_hasSum_eigenvalues
    (spatialPhysicalWilsonTransfer_positive (S := S) (N := N) hβ)
    e lam hlam_nn heig b
    (partitionFunction_pos N (Fin.cons b S) β)
    (partitionFunction_pos N (Fin.cons (2 * b) S) β)
    (hsum b) (hsum (2 * b)) rfl ha_lt

end TruthMines.Core.MeasureTheory.GaugeTheory
