module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPeriodicPartition
public import TruthMines.Core.OperatorTheory.CompactPositiveEigenbasis

/-!
# Periodic 4D Wilson Axis Symmetry, Physical Transfer Eigenvalue Series, and Pressure Monotonicity

Classical hypercubic axis-permutation symmetry, nonnegative physical transfer eigenvalue trace
expansion, and periodic doubling submultiplicativity for 4D `SU(N)` Wilson lattice gauge theory on
finite periodic tori (Wilson, *Phys. Rev. D* **10** (1974), 2445–2459, Section II;
Osterwalder–Seiler, *Ann. Physics* **110** (1978), 440–471, Section II;
Fröhlich–Israel–Lieb–Simon, *Commun. Math. Phys.* **62** (1978), 1–34, Section 2;
Seiler, *Gauge Theories as a Problem of Constructive Quantum Field Theory and Statistical
Mechanics*, LNP **159** (1982), Section II.A & Theorem 2.3;
Lüscher, *Selected Topics in Lattice Field Theory*, Les Houches Session XLIX (1988), Section 2.2,
Eq. (2.13)):

1. **4D Hypercubic Axis-Permutation Invariance (`partitionFunction_comp_perm`)**:
   - `partitionFunction N (L ∘ σ) β = partitionFunction N L β` for every `σ : Equiv.Perm (Fin 4)`
     and every `β : ℝ`, reusing `re_trace_sun_inv` for reversed plaquette orientations.
2. **Nonnegative Physical Transfer Eigenvalue Series
   (`exists_hilbertBasis_eigenvalues_spatialPhysicalWilsonTransfer`)**:
   - Diagonalizes the compact positive self-adjoint physical transfer operator
     `spatialPhysicalWilsonTransfer β` (`β ≥ 0`) on `gaugeFixed (S := S) (N := N)` via
     `TruthMines.Core.OperatorTheory.exists_hilbertBasis_eigenvectors_of_isCompact_isPositive` and
     identifies `partitionFunction N (Fin.cons T S) β = ∑' j, (λ j) ^ T` (`λ j ≥ 0`) for every
     temporal extent `T ≥ 1`.
3. **Periodic Axis-Doubling Submultiplicativity and Pressure Monotonicity**:
   - `partitionFunction_update_two_mul_le_sq`:
     `partitionFunction N (Function.update L μ (2 * b)) β ≤ (partitionFunction N (Function.update L μ b) β) ^ 2`
     for every spacetime direction `μ : Fin 4`, extent `b ≥ 1`, and coupling `β ≥ 0`;
   - `torusPressure_update_two_mul_le`: finite-volume pressure `(∏ ν, L ν)⁻¹ log Z_N(L; β)`
     decreases monotonically when any periodic spacetime axis `μ` is doubled (`L μ ↦ 2 * L μ`,
     `β ≥ 0`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Finset Matrix Filter Topology InnerProductSpace
open scoped BigOperators Matrix ComplexConjugate InnerProductSpace

open TruthMines.Core.OperatorTheory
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
      rw [hp, re_trace_sun_inv]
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

/-! ## Section 2: Nonnegative Eigenvalue Series of `spatialPhysicalWilsonTransfer` -/

private theorem clm_pow_eigenvector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (v : E) (c : ℝ) (hv : T v = (c : ℂ) • v) (n : ℕ) :
    (T ^ n) v = ((c ^ n : ℝ) : ℂ) • v := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
        map_smul, hv, smul_smul, pow_succ, ← Complex.ofReal_mul]

/-- Exact nonnegative spectral trace series for the periodic 4D `SU(N)` Wilson partition function
(Lüscher, Les Houches Session XLIX (1988), Section 2.2, Eq. (2.13)):
for every `N : ℕ`, spatial torus `S : Fin 3 → ℕ` (`S j ≥ 1`), and `β ≥ 0`, there exists an
orthonormal `HilbertBasis` `e` of `gaugeFixed (S := S) (N := N)` with real nonnegative eigenvalues
`λ j ≥ 0` of `spatialPhysicalWilsonTransfer β` such that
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

/-! ## Section 3: Periodic Axis-Doubling Submultiplicativity and Pressure Monotonicity -/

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

/-- Universal periodic axis-doubling submultiplicativity
`Z_N(L[μ := 2 * b]; β) ≤ Z_N(L[μ := b]; β)^2` for every `b ≥ 1` and `β ≥ 0`. -/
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

/-- Specific-volume periodic torus pressure `(∏ μ, L μ)⁻¹ log Z_N(L; β)`. -/
noncomputable def torusPressure (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) : ℝ :=
  Real.log (partitionFunction N L β) / (∏ μ : Fin 4, (L μ : ℝ))

/-- Doubling any spacetime axis `μ : Fin 4` (`L μ ↦ 2 * L μ`) monotonically decreases the
periodic torus pressure for all `L μ ≥ 1` and `β ≥ 0`. -/
theorem torusPressure_update_two_mul_le
    (N : ℕ) (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (μ : Fin 4) {β : ℝ} (hβ : 0 ≤ β) :
    torusPressure N (Function.update L μ (2 * L μ)) β ≤ torusPressure N L β := by
  have hZ2_pos := partitionFunction_pos N (Function.update L μ (2 * L μ)) β
  have hle := partitionFunction_update_two_mul_le_sq N L μ (L μ) hβ
  have hself : Function.update L μ (L μ) = L := Function.update_eq_self μ L
  rw [partitionFunction_congr_dim N hself β] at hle
  have hlog := Real.log_le_log hZ2_pos hle
  rw [Real.log_pow] at hlog
  push_cast at hlog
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

end TruthMines.Core.MeasureTheory.GaugeTheory
