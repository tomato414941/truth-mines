module

public import TruthMines.Results.FiniteDimensionalRotationStability.Statement
public import TruthMines.Results.FiniteDimensionalRotationStability.CompactConvex
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Extreme
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The `p = ∞` endpoint: 3-bounded shear extension of subspace isometries in `ℓ_∞^n`

Proves `Claim.lpSpace_inf_subspace_isometry_extension`: every linear isometry `u : E ≃ₗᵢ[𝕂] F`
between subspaces of `ℓ_∞^n` over `𝕂 ∈ {ℝ, ℂ}` extends to an automorphism `T : ℓ_∞^n ≃L[𝕂] ℓ_∞^n`
with `max ‖T‖ ‖T⁻¹‖ ≤ 3`.
-/

open scoped ENNReal BigOperators

@[expose] public section

namespace TruthMines.Results.FiniteDimensionalRotationStability

section LinfShear

/-- Multiplication by a unit-modulus scalar preserves extreme points of the dual unit ball. -/
private lemma smul_mem_extremePoints_closedBall {𝕂 E : Type*} [RCLike 𝕂]
    [NormedAddCommGroup E] [NormedSpace 𝕂 E]
    {φ : StrongDual 𝕂 E} {ω : 𝕂} (hω : ‖ω‖ = 1)
    (hφ : φ ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual 𝕂 E) 1)) :
    ω • φ ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual 𝕂 E) 1) := by
  have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; norm_num)
  have hω_inv_norm : ‖ω⁻¹‖ = 1 := by rw [norm_inv, hω, inv_one]
  refine ⟨?_, ?_⟩
  · have hmem : ‖φ‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hφ.1
    simpa [Metric.mem_closedBall, norm_smul, hω] using hmem
  · intro x hx y hy hseg
    have hx' : ω⁻¹ • x ∈ Metric.closedBall (0 : StrongDual 𝕂 E) 1 := by
      have : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hx
      simpa [Metric.mem_closedBall, norm_smul, hω_inv_norm] using this
    have hy' : ω⁻¹ • y ∈ Metric.closedBall (0 : StrongDual 𝕂 E) 1 := by
      have : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hy
      simpa [Metric.mem_closedBall, norm_smul, hω_inv_norm] using this
    rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    have hcomb' : a • (ω⁻¹ • x) + b • (ω⁻¹ • y) = φ := by
      have h1 : ω⁻¹ • (a • x + b • y) = ω⁻¹ • (ω • φ) := congrArg (ω⁻¹ • ·) hcomb
      rw [smul_add, smul_comm ω⁻¹ a x, smul_comm ω⁻¹ b y, inv_smul_smul₀ hω_ne] at h1
      exact h1
    have heq := hφ.2 hx' hy' ⟨a, b, ha, hb, hab, hcomb'⟩
    have h2 : ω • (ω⁻¹ • x) = ω • φ := congrArg (ω • ·) heq
    rwa [smul_inv_smul₀ hω_ne] at h2

/-- Any functional in `convexHull ℝ { ω • α r | r ∈ R, ‖ω‖ = 1 }` is a `𝕂`-linear combination
`∑ r : R, c r • α r` with `∑ r : R, ‖c r‖ ≤ 1`. -/
private lemma exists_l1_combination_of_mem_convexHull {𝕂 E : Type*} [RCLike 𝕂]
    [NormedAddCommGroup E] [NormedSpace 𝕂 E] {n : ℕ}
    (α : Fin n → StrongDual 𝕂 E) (R : Finset (Fin n))
    {φ : StrongDual 𝕂 E}
    (hφ : φ ∈ convexHull ℝ { ψ : StrongDual 𝕂 E | ∃ r ∈ R, ∃ ω : 𝕂, ‖ω‖ = 1 ∧ ψ = ω • α r }) :
    ∃ c : R → 𝕂, φ = ∑ r : R, c r • α r.1 ∧ ∑ r : R, ‖c r‖ ≤ 1 := by
  classical
  rw [convexHull_eq] at hφ
  rcases hφ with ⟨ι, t, w, z, hw_nn, hw_sum, hz_mem, hcomb⟩
  have hchoose : ∀ i : t, ∃ r : R, ∃ ω : 𝕂, ‖ω‖ = 1 ∧ z i.1 = ω • α r.1 := fun i => by
    rcases hz_mem i.1 i.2 with ⟨r, hr, ω, hω, hzi⟩
    exact ⟨⟨r, hr⟩, ω, hω, hzi⟩
  let rOf : t → R := fun i => Classical.choose (hchoose i)
  let ωOf : t → 𝕂 := fun i => Classical.choose (Classical.choose_spec (hchoose i))
  have hωOf_norm : ∀ i : t, ‖ωOf i‖ = 1 :=
    fun i => (Classical.choose_spec (Classical.choose_spec (hchoose i))).1
  have hz_eq : ∀ i : t, z i.1 = ωOf i • α (rOf i).1 :=
    fun i => (Classical.choose_spec (Classical.choose_spec (hchoose i))).2
  let c : R → 𝕂 := fun r => ∑ i ∈ Finset.univ.filter (fun i : t => rOf i = r),
    ((w i.1 : ℝ) : 𝕂) * ωOf i
  refine ⟨c, ?_, ?_⟩
  · have hcomb' : φ = ∑ i : t, w i.1 • z i.1 := by
      rw [← hcomb, Finset.centerMass_eq_of_sum_1 t z hw_sum]
      exact (Finset.sum_coe_sort t (fun i => w i • z i)).symm
    rw [hcomb']
    have hsplit : ∑ i : t, w i.1 • z i.1 =
        ∑ r : R, ∑ i ∈ Finset.univ.filter (fun i : t => rOf i = r), w i.1 • z i.1 := by
      exact (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
    rw [hsplit]
    refine Finset.sum_congr rfl fun r _ => ?_
    ext x
    simp only [c, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hr : rOf i = r := (Finset.mem_filter.mp hi).2
    rw [hz_eq i, hr]
    simp [RCLike.real_smul_eq_coe_mul, mul_assoc]
  · calc ∑ r : R, ‖c r‖
        ≤ ∑ r : R, ∑ i ∈ Finset.univ.filter (fun i : t => rOf i = r),
            ‖((w i.1 : ℝ) : 𝕂) * ωOf i‖ :=
          Finset.sum_le_sum fun r _ => norm_sum_le _ _
      _ = ∑ r : R, ∑ i ∈ Finset.univ.filter (fun i : t => rOf i = r), w i.1 := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hw_nn i.1 i.2), hωOf_norm i, mul_one]
      _ = ∑ i : t, w i.1 :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      _ = ∑ i ∈ t, w i := Finset.sum_coe_sort t w
      _ = 1 := hw_sum

/-- Compactness of `{ ω • α i | i ∈ I, ‖ω‖ = 1 }` in `StrongDual 𝕂 E`. -/
private lemma isCompact_unimodular_orbit {𝕂 E : Type*} [RCLike 𝕂]
    [NormedAddCommGroup E] [NormedSpace 𝕂 E] {n : ℕ}
    (α : Fin n → StrongDual 𝕂 E) (I : Finset (Fin n)) :
    IsCompact { ψ : StrongDual 𝕂 E | ∃ r ∈ I, ∃ ω : 𝕂, ‖ω‖ = 1 ∧ ψ = ω • α r } := by
  have : FiniteDimensional ℝ 𝕂 := finiteDimensional_real_of_rclike 𝕂
  let f : (I × Metric.sphere (0 : 𝕂) 1) → StrongDual 𝕂 E := fun p => p.2.1 • α p.1.1
  have hcomp : IsCompact (Set.univ : Set (I × Metric.sphere (0 : 𝕂) 1)) := by
    have hsph : IsCompact (Metric.sphere (0 : 𝕂) 1) := isCompact_sphere (0 : 𝕂) 1
    have : CompactSpace (Metric.sphere (0 : 𝕂) 1) := isCompact_iff_compactSpace.mp hsph
    exact isCompact_univ
  have hcont : Continuous f := by
    refine Continuous.smul (continuous_subtype_val.comp continuous_snd) ?_
    exact (continuous_of_discreteTopology (f := fun i : I => α i.1)).comp continuous_fst
  have himg : { ψ : StrongDual 𝕂 E | ∃ r ∈ I, ∃ ω : 𝕂, ‖ω‖ = 1 ∧ ψ = ω • α r } =
      f '' Set.univ := by
    ext ψ
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and, Prod.exists,
      Subtype.exists, Metric.mem_sphere, dist_zero_right, f]
    constructor
    · rintro ⟨r, hr, ω, hω, rfl⟩; exact ⟨r, hr, ω, hω, rfl⟩
    · rintro ⟨r, hr, ω, hω, rfl⟩; exact ⟨r, hr, ω, hω, rfl⟩
  rw [himg]
  exact hcomp.image hcont

/-- **The `p = ∞` endpoint**: every linear isometry between subspaces of `ℓ_∞^n` over
`𝕂 ∈ {ℝ, ℂ}` extends to an automorphism `T : ℓ_∞^n ≃L[𝕂] ℓ_∞^n` with `max ‖T‖ ‖T⁻¹‖ ≤ 3`. -/
theorem lpSpace_inf_subspace_isometry_extension_proof :
    Claim.lpSpace_inf_subspace_isometry_extension := by
  classical
  intro 𝕂 _ n E F u
  by_cases hE : E = ⊥
  · refine ⟨ContinuousLinearEquiv.refl 𝕂 (LpSpace 𝕂 ∞ n), fun x => ?_, ?_⟩
    · have hx0 : x = 0 := by
        apply Subtype.ext
        have hx : (x : LpSpace 𝕂 ∞ n) ∈ (⊥ : Submodule 𝕂 (LpSpace 𝕂 ∞ n)) := hE ▸ x.2
        simpa using hx
      subst hx0; simp
    · rw [max_le_iff]
      constructor <;> exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => by
        change ‖x‖ ≤ 3 * ‖x‖; linarith [norm_nonneg x]
  · -- `E` is nontrivial, hence `n ≥ 1`
    have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      apply hE
      rw [eq_bot_iff]
      intro x _
      have hx0 : x = 0 := Subsingleton.elim x 0
      simp [hx0]
    let α : Fin n → StrongDual 𝕂 E := fun i =>
      { toFun := fun x => (x : LpSpace 𝕂 ∞ n) i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := (PiLp.continuous_apply ∞ (fun _ : Fin n => 𝕂) i).comp continuous_subtype_val }
    let β : Fin n → StrongDual 𝕂 E := fun i =>
      { toFun := fun x => (u x : LpSpace 𝕂 ∞ n) i
        map_add' := fun x y => by simp
        map_smul' := fun c x => by simp
        cont := (PiLp.continuous_apply ∞ (fun _ : Fin n => 𝕂) i).comp
          (continuous_subtype_val.comp u.continuous) }
    have hα_norm : ∀ i, ‖α i‖ ≤ 1 := fun i =>
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        rw [one_mul]; exact PiLp.norm_apply_le (x : LpSpace 𝕂 ∞ n) i
    have hβ_norm : ∀ i, ‖β i‖ ≤ 1 := fun i =>
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        rw [one_mul, ← u.norm_map x]; exact PiLp.norm_apply_le (u x : LpSpace 𝕂 ∞ n) i
    let K : Set (StrongDual 𝕂 E) := Metric.closedBall (0 : StrongDual 𝕂 E) 1
    let SA : Set (StrongDual 𝕂 E) :=
      { ψ | ∃ i ∈ (Finset.univ : Finset (Fin n)), ∃ ω : 𝕂, ‖ω‖ = 1 ∧ ψ = ω • α i }
    let SB : Set (StrongDual 𝕂 E) :=
      { ψ | ∃ i ∈ (Finset.univ : Finset (Fin n)), ∃ ω : 𝕂, ‖ω‖ = 1 ∧ ψ = ω • β i }
    have hSA_eq : convexHull ℝ SA = K := by
      apply Set.Subset.antisymm
      · refine convexHull_min ?_ (convex_closedBall (0 : StrongDual 𝕂 E) 1)
        rintro ψ ⟨i, _, ω, hω, rfl⟩
        simpa [K, Metric.mem_closedBall, norm_smul, hω] using hα_norm i
      · intro Λ hΛ
        have hΛ1 : ‖Λ‖ ≤ 1 := by simpa [K, Metric.mem_closedBall] using hΛ
        refine mem_convexHull_of_norm_le
          (⟨α ⟨0, hn_pos⟩, ⟨0, hn_pos⟩, Finset.mem_univ _, 1, norm_one, (one_smul _ _).symm⟩ : SA.Nonempty)
          (isCompact_unimodular_orbit α Finset.univ) ?_ ?_ hΛ1
        · rintro ψ ⟨i, hi, ω₁, hω₁, rfl⟩ ω₂ hω₂
          exact ⟨i, hi, ω₂ * ω₁, by rw [norm_mul, hω₂, hω₁, mul_one], (mul_smul _ _ _).symm⟩
        · intro x hx
          change ‖(x : LpSpace 𝕂 ∞ n)‖ ≤ 1
          have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
          rw [PiLp.norm_eq_ciSup]
          refine ciSup_le fun i => ?_
          have hmem : α i ∈ SA := ⟨i, Finset.mem_univ i, 1, norm_one, (one_smul _ _).symm⟩
          exact hx (α i) hmem
    have hSB_eq : convexHull ℝ SB = K := by
      apply Set.Subset.antisymm
      · refine convexHull_min ?_ (convex_closedBall (0 : StrongDual 𝕂 E) 1)
        rintro ψ ⟨i, _, ω, hω, rfl⟩
        simpa [K, Metric.mem_closedBall, norm_smul, hω] using hβ_norm i
      · intro Λ hΛ
        have hΛ1 : ‖Λ‖ ≤ 1 := by simpa [K, Metric.mem_closedBall] using hΛ
        refine mem_convexHull_of_norm_le
          (⟨β ⟨0, hn_pos⟩, ⟨0, hn_pos⟩, Finset.mem_univ _, 1, norm_one, (one_smul _ _).symm⟩ : SB.Nonempty)
          (isCompact_unimodular_orbit β Finset.univ) ?_ ?_ hΛ1
        · rintro ψ ⟨i, hi, ω₁, hω₁, rfl⟩ ω₂ hω₂
          exact ⟨i, hi, ω₂ * ω₁, by rw [norm_mul, hω₂, hω₁, mul_one], (mul_smul _ _ _).symm⟩
        · intro x hx
          rw [← u.norm_map x]
          change ‖(u x : LpSpace 𝕂 ∞ n)‖ ≤ 1
          have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
          rw [PiLp.norm_eq_ciSup]
          refine ciSup_le fun i => ?_
          have hmem : β i ∈ SB := ⟨i, Finset.mem_univ i, 1, norm_one, (one_smul _ _).symm⟩
          exact hx (β i) hmem
    have hextA : Set.extremePoints ℝ K ⊆ SA := by
      rw [← hSA_eq]; exact extremePoints_convexHull_subset
    have hextB : Set.extremePoints ℝ K ⊆ SB := by
      rw [← hSB_eq]; exact extremePoints_convexHull_subset
    -- Pick one canonical representative `r ∈ RA` per unimodular orbit of extreme `α i`
    let IA : Finset (Fin n) := Finset.univ.filter fun i => α i ∈ Set.extremePoints ℝ K
    let orbitClass : Fin n → Finset (Fin n) := fun i =>
      IA.filter fun j => ∃ ω : 𝕂, ‖ω‖ = 1 ∧ α i = ω • α j
    have horbit_self : ∀ i ∈ IA, i ∈ orbitClass i := fun i hi =>
      Finset.mem_filter.mpr ⟨hi, 1, norm_one, (one_smul _ _).symm⟩
    let rep : Fin n → Fin n := fun i =>
      if hi : i ∈ IA then (orbitClass i).min' ⟨i, horbit_self i hi⟩ else i
    let RA : Finset (Fin n) := IA.image rep
    have hrep_mem_IA : ∀ i ∈ IA, rep i ∈ IA := fun i hi => by
      dsimp only [rep]; rw [dite_eq_left hi]
      exact (Finset.mem_filter.mp (Finset.min'_mem _ ⟨i, horbit_self i hi⟩)).1
    have hrep_rel : ∀ i ∈ IA, ∃ ω : 𝕂, ‖ω‖ = 1 ∧ α i = ω • α (rep i) := fun i hi => by
      dsimp only [rep]; rw [dite_eq_left hi]
      exact (Finset.mem_filter.mp (Finset.min'_mem _ ⟨i, horbit_self i hi⟩)).2
    have horbit_eq : ∀ {i j : Fin n}, (∃ ω : 𝕂, ‖ω‖ = 1 ∧ α i = ω • α j) →
        orbitClass i = orbitClass j := by
      rintro i j ⟨ω, hω, hij⟩
      have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; norm_num)
      ext k
      simp only [orbitClass, Finset.mem_filter]
      constructor
      · rintro ⟨hk, ω', hω', hik⟩
        refine ⟨hk, ω⁻¹ * ω', by rw [norm_mul, norm_inv, hω, hω', inv_one, mul_one], ?_⟩
        rw [mul_smul, ← hik, hij, inv_smul_smul₀ hω_ne]
      · rintro ⟨hk, ω', hω', hjk⟩
        refine ⟨hk, ω * ω', by rw [norm_mul, hω, hω', mul_one], ?_⟩
        rw [hij, hjk, mul_smul]
    have hrep_idemp : ∀ i ∈ IA, rep (rep i) = rep i := fun i hi => by
      have hri : rep i ∈ IA := hrep_mem_IA i hi
      have hrel := hrep_rel i hi
      have heq := horbit_eq hrel
      have h1 : rep (rep i) = (orbitClass (rep i)).min' ⟨rep i, horbit_self _ hri⟩ :=
        dite_eq_left hri
      have h2 : rep i = (orbitClass i).min' ⟨i, horbit_self _ hi⟩ :=
        dite_eq_left hi
      calc rep (rep i)
          = (orbitClass (rep i)).min' ⟨rep i, horbit_self _ hri⟩ := h1
        _ = (orbitClass i).min' ⟨i, horbit_self _ hi⟩ := by congr 1; exact heq.symm
        _ = rep i := h2.symm
    have hRA_sub : RA ⊆ IA := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
      exact hrep_mem_IA i hi
    have hRA_distinct : ∀ {r₁ r₂ : Fin n}, r₁ ∈ RA → r₂ ∈ RA →
        (∃ ω : 𝕂, ‖ω‖ = 1 ∧ α r₁ = ω • α r₂) → r₁ = r₂ := by
      intro r₁ r₂ hr₁ hr₂ hrel
      rcases Finset.mem_image.mp hr₁ with ⟨i₁, hi₁, rfl⟩
      rcases Finset.mem_image.mp hr₂ with ⟨i₂, hi₂, rfl⟩
      have heq := horbit_eq hrel
      have h1 := hrep_idemp i₁ hi₁
      have h2 := hrep_idemp i₂ hi₂
      rw [← h1, ← h2]
      dsimp only [rep]
      rw [dite_eq_left (hrep_mem_IA i₁ hi₁), dite_eq_left (hrep_mem_IA i₂ hi₂)]
      congr 1
    -- Every extreme point of `K` lies in `SR = { ω • α r | r ∈ RA, ‖ω‖ = 1 }`
    let SR : Set (StrongDual 𝕂 E) := { ψ | ∃ r ∈ RA, ∃ ω : 𝕂, ‖ω‖ = 1 ∧ ψ = ω • α r }
    have hext_sub_SR : Set.extremePoints ℝ K ⊆ SR := by
      intro ψ hψ
      rcases hextA hψ with ⟨i, _, ω₁, hω₁, rfl⟩
      have hω₁_ne : ω₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hω₁]; norm_num)
      have hαi_ext : α i ∈ Set.extremePoints ℝ K := by
        have h := smul_mem_extremePoints_closedBall (ω := ω₁⁻¹) (by rw [norm_inv, hω₁, inv_one]) hψ
        rwa [inv_smul_smul₀ hω₁_ne] at h
      have hi_IA : i ∈ IA := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hαi_ext⟩
      rcases hrep_rel i hi_IA with ⟨ω₂, hω₂, hrel⟩
      exact ⟨rep i, Finset.mem_image_of_mem rep hi_IA, ω₁ * ω₂,
        by rw [norm_mul, hω₁, hω₂, mul_one], by rw [hrel, mul_smul]⟩
    -- Krein–Milman + Carathéodory compactness: `K ⊆ convexHull ℝ SR`
    have hK_sub_hull : K ⊆ convexHull ℝ SR := by
      have : FiniteDimensional ℝ 𝕂 := finiteDimensional_real_of_rclike 𝕂
      have hfinDual : FiniteDimensional ℝ (StrongDual 𝕂 E) :=
        Module.Finite.trans 𝕂 (StrongDual 𝕂 E)
      have : ProperSpace (StrongDual 𝕂 E) := FiniteDimensional.proper ℝ (StrongDual 𝕂 E)
      have hK_comp : IsCompact K := isCompact_closedBall (0 : StrongDual 𝕂 E) 1
      have hSR_comp : IsCompact SR := isCompact_unimodular_orbit α RA
      have hHull_closed : IsClosed (convexHull ℝ SR) :=
        (isCompact_convexHull_finiteDimensional hSR_comp).isClosed
      have hKM : closure (convexHull ℝ (Set.extremePoints ℝ K)) = K :=
        closure_convexHull_extremePoints hK_comp (convex_closedBall (0 : StrongDual 𝕂 E) 1)
      rw [← hKM]
      exact closure_minimal (convexHull_mono hext_sub_SR) hHull_closed
    -- Match each `r ∈ RA` to a coordinate `σ r : Fin n` and phase `ωR r` with `α r = ωR r • β (σ r)`
    have hmatch : ∀ r : RA, ∃ j : Fin n, ∃ ω : 𝕂, ‖ω‖ = 1 ∧ α r.1 = ω • β j := fun r => by
      have hr_ext : α r.1 ∈ Set.extremePoints ℝ K := (Finset.mem_filter.mp (hRA_sub r.2)).2
      rcases hextB hr_ext with ⟨j, _, ω, hω, heq⟩
      exact ⟨j, ω, hω, heq⟩
    let σ : RA → Fin n := fun r => Classical.choose (hmatch r)
    let ωR : RA → 𝕂 := fun r => Classical.choose (Classical.choose_spec (hmatch r))
    have hωR_norm : ∀ r : RA, ‖ωR r‖ = 1 :=
      fun r => (Classical.choose_spec (Classical.choose_spec (hmatch r))).1
    have hωR_eq : ∀ r : RA, α r.1 = ωR r • β (σ r) :=
      fun r => (Classical.choose_spec (Classical.choose_spec (hmatch r))).2
    have hσ_inj : Function.Injective σ := by
      intro r₁ r₂ hσeq
      have hω₂_ne : ωR r₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [hωR_norm r₂]; norm_num)
      have hrel : α r₁.1 = (ωR r₁ * (ωR r₂)⁻¹) • α r₂.1 := by
        rw [hωR_eq r₁, hωR_eq r₂, hσeq, mul_smul, inv_smul_smul₀ hω₂_ne]
      exact Subtype.ext (hRA_distinct r₁.2 r₂.2 ⟨ωR r₁ * (ωR r₂)⁻¹,
        by rw [norm_mul, norm_inv, hωR_norm, hωR_norm, inv_one, mul_one], hrel⟩)
    -- Extend `σ : RA ↪ Fin n` to a bijection `π : Fin n ≃ Fin n`
    let RB : Finset (Fin n) := Finset.univ.image σ
    have hcard_RB : RB.card = RA.card := by
      rw [Finset.card_image_of_injective _ hσ_inj, Finset.card_univ, Fintype.card_coe]
    have hcard_compl : Fintype.card {i : Fin n // i ∉ RA} = Fintype.card {j : Fin n // j ∉ RB} := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe,
        hcard_RB]
    let eRest : {i : Fin n // i ∉ RA} ≃ {j : Fin n // j ∉ RB} := Fintype.equivOfCardEq hcard_compl
    have hσ_mem_RB : ∀ r : RA, σ r ∈ RB := fun r => Finset.mem_image_of_mem σ (Finset.mem_univ r)
    let σInv : ∀ j : Fin n, j ∈ RB → RA := fun j hj =>
      Classical.choose (Finset.mem_image.mp hj)
    have hσInv_spec : ∀ j (hj : j ∈ RB), σ (σInv j hj) = j := fun j hj =>
      (Classical.choose_spec (Finset.mem_image.mp hj)).2
    let π : Fin n ≃ Fin n :=
      { toFun := fun i => if hi : i ∈ RA then σ ⟨i, hi⟩ else (eRest ⟨i, hi⟩).1
        invFun := fun j => if hj : j ∈ RB then (σInv j hj).1 else (eRest.symm ⟨j, hj⟩).1
        left_inv := fun i => by
          by_cases hi : i ∈ RA
          · simp only [dite_eq_left hi, dite_eq_left (hσ_mem_RB ⟨i, hi⟩)]
            have h1 := hσ_inj (hσInv_spec (σ ⟨i, hi⟩) (hσ_mem_RB ⟨i, hi⟩))
            exact congrArg Subtype.val h1
          · have hnot : (eRest ⟨i, hi⟩).1 ∉ RB := (eRest ⟨i, hi⟩).2
            simp only [dite_eq_right hi, dite_eq_right hnot, Subtype.coe_eta, Equiv.symm_apply_apply]
        right_inv := fun j => by
          by_cases hj : j ∈ RB
          · simp only [dite_eq_left hj, dite_eq_left (σInv j hj).2, Subtype.coe_eta, hσInv_spec j hj]
          · have hnot : (eRest.symm ⟨j, hj⟩).1 ∉ RA := (eRest.symm ⟨j, hj⟩).2
            simp only [dite_eq_right hj, dite_eq_right hnot, Subtype.coe_eta, Equiv.apply_symm_apply] }
    have hπ_on_RA : ∀ r : RA, π r.1 = σ r := fun r => by simp [π, r.2]
    have hπ_mem_RB_iff : ∀ j : Fin n, j ∈ RB ↔ π.symm j ∈ RA := fun j => by
      constructor
      · intro hj; simp [π, hj, (σInv j hj).2]
      · intro hi
        by_contra hnot
        have : π.symm j = (eRest.symm ⟨j, hnot⟩).1 := by simp [π, hnot]
        rw [this] at hi
        exact (eRest.symm ⟨j, hnot⟩).2 hi
    -- Express every `α i` and `β j` as an `ℓ_1`-contractive linear combination of `{α r | r ∈ RA}`
    have hcA_ex : ∀ i : Fin n, ∃ c : RA → 𝕂, α i = ∑ r : RA, c r • α r.1 ∧ ∑ r : RA, ‖c r‖ ≤ 1 :=
      fun i => exists_l1_combination_of_mem_convexHull α RA
        (hK_sub_hull (by simpa [K, Metric.mem_closedBall] using hα_norm i))
    have hcB_ex : ∀ j : Fin n, ∃ c : RA → 𝕂, β j = ∑ r : RA, c r • α r.1 ∧ ∑ r : RA, ‖c r‖ ≤ 1 :=
      fun j => exists_l1_combination_of_mem_convexHull α RA
        (hK_sub_hull (by simpa [K, Metric.mem_closedBall] using hβ_norm j))
    let cA : Fin n → RA → 𝕂 := fun i => Classical.choose (hcA_ex i)
    have hcA_eq : ∀ i, α i = ∑ r : RA, cA i r • α r.1 := fun i => (Classical.choose_spec (hcA_ex i)).1
    have hcA_l1 : ∀ i, ∑ r : RA, ‖cA i r‖ ≤ 1 := fun i => (Classical.choose_spec (hcA_ex i)).2
    let cB : Fin n → RA → 𝕂 := fun j => Classical.choose (hcB_ex j)
    have hcB_eq : ∀ j, β j = ∑ r : RA, cB j r • α r.1 := fun j => (Classical.choose_spec (hcB_ex j)).1
    have hcB_l1 : ∀ j, ∑ r : RA, ‖cB j r‖ ≤ 1 := fun j => (Classical.choose_spec (hcB_ex j)).2
    -- Phased permutation isometry `P : ℓ_∞^n ≃ₗᵢ[𝕂] ℓ_∞^n`
    let ph : Fin n → 𝕂 := fun i => if hi : i ∈ RA then ωR ⟨i, hi⟩ else 1
    have hph_norm : ∀ i, ‖ph i‖ = 1 := fun i => by
      dsimp only [ph]; split_ifs with hi
      · exact hωR_norm ⟨i, hi⟩
      · exact norm_one
    have hph_ne : ∀ i, ph i ≠ 0 := fun i => norm_ne_zero_iff.mp (by rw [hph_norm i]; norm_num)
    let P : LpSpace 𝕂 ∞ n ≃ₗᵢ[𝕂] LpSpace 𝕂 ∞ n :=
      { toFun := fun x => WithLp.toLp ∞ fun j => (ph (π.symm j))⁻¹ * x (π.symm j)
        invFun := fun y => WithLp.toLp ∞ fun i => ph i * y (π i)
        left_inv := fun x => by ext i; simp [mul_inv_cancel_left₀ (hph_ne i)]
        right_inv := fun y => by ext j; simp [inv_mul_cancel_left₀ (hph_ne (π.symm j))]
        map_add' := fun x y => by ext j; change (ph (π.symm j))⁻¹ * (x (π.symm j) + y (π.symm j)) = _; exact mul_add _ _ _
        map_smul' := fun c x => by ext j; change (ph (π.symm j))⁻¹ * (c * x (π.symm j)) = c * ((ph (π.symm j))⁻¹ * x (π.symm j)); ring
        norm_map' := fun x => by
          rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
          change ⨆ j : Fin n, ‖(ph (π.symm j))⁻¹ * x (π.symm j)‖ = ⨆ i : Fin n, ‖x i‖
          have h1 : ∀ j : Fin n, ‖(ph (π.symm j))⁻¹ * x (π.symm j)‖ = ‖x (π.symm j)‖ := fun j => by
            rw [norm_mul, norm_inv, hph_norm, inv_one, one_mul]
          simp_rw [h1]
          exact π.symm.iSup_comp (g := fun i => ‖x i‖) }
    -- Shear operator `S_s` (`s = 1` forward, `s = -1` inverse)
    let shearLin : 𝕂 → LpSpace 𝕂 ∞ n →ₗ[𝕂] LpSpace 𝕂 ∞ n := fun s =>
      { toFun := fun y => WithLp.toLp ∞ fun j =>
          if j ∈ RB then y j
          else y j + s * ∑ r : RA, (cB j r - cA (π.symm j) r) * (ωR r * y (σ r))
        map_add' := fun y₁ y₂ => by
          ext j; simp only [PiLp.add_apply]
          split_ifs
          · rfl
          · have hs : ∑ r : RA, (cB j r - cA (π.symm j) r) * (ωR r * (y₁ (σ r) + y₂ (σ r))) =
                (∑ r : RA, (cB j r - cA (π.symm j) r) * (ωR r * y₁ (σ r))) +
                (∑ r : RA, (cB j r - cA (π.symm j) r) * (ωR r * y₂ (σ r))) := by
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ => by ring
            rw [hs]; ring
        map_smul' := fun c y => by
          ext j; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs
          · rfl
          · have hs : ∑ r : RA, (cB j r - cA (π.symm j) r) * (ωR r * (c * y (σ r))) =
                c * ∑ r : RA, (cB j r - cA (π.symm j) r) * (ωR r * y (σ r)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
            rw [hs]; ring }
    have hshear_inv : ∀ (s : 𝕂) (y : LpSpace 𝕂 ∞ n),
        shearLin (-s) (shearLin s y) = y := by
      intro s y
      ext j
      simp only [shearLin, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
      split_ifs with hj
      · rfl
      · have hRB : ∀ r : RA, (if σ r ∈ RB then y (σ r) else
            y (σ r) + s * ∑ r' : RA, (cB (σ r) r' - cA (π.symm (σ r)) r') * (ωR r' * y (σ r'))) =
            y (σ r) := fun r => ite_eq_left (hσ_mem_RB r)
        simp_rw [hRB]
        ring
    have hshear_norm : ∀ (s : 𝕂), ‖s‖ = 1 → ∀ y : LpSpace 𝕂 ∞ n,
        ‖shearLin s y‖ ≤ 3 * ‖y‖ := by
      intro s hs y
      have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
      rw [PiLp.norm_eq_ciSup]
      refine ciSup_le fun j => ?_
      simp only [shearLin, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
      split_ifs with hj
      · exact (PiLp.norm_apply_le y j).trans (by linarith [norm_nonneg y])
      · calc ‖y j + s * ∑ r : RA, (cB j r - cA (π.symm j) r) * (ωR r * y (σ r))‖
            ≤ ‖y j‖ + ‖s * ∑ r : RA, (cB j r - cA (π.symm j) r) * (ωR r * y (σ r))‖ :=
              norm_add_le _ _
          _ = ‖y j‖ + ‖∑ r : RA, (cB j r - cA (π.symm j) r) * (ωR r * y (σ r))‖ := by
              rw [norm_mul, hs, one_mul]
          _ ≤ ‖y‖ + ∑ r : RA, ‖(cB j r - cA (π.symm j) r) * (ωR r * y (σ r))‖ :=
              add_le_add (PiLp.norm_apply_le y j) (norm_sum_le _ _)
          _ ≤ ‖y‖ + ∑ r : RA, (‖cB j r‖ + ‖cA (π.symm j) r‖) * ‖y‖ := by
              refine add_le_add le_rfl (Finset.sum_le_sum fun r _ => ?_)
              rw [norm_mul, norm_mul, hωR_norm r, one_mul]
              exact mul_le_mul (norm_sub_le _ _) (PiLp.norm_apply_le y (σ r)) (norm_nonneg _) (by positivity)
          _ = ‖y‖ + (∑ r : RA, ‖cB j r‖ + ∑ r : RA, ‖cA (π.symm j) r‖) * ‖y‖ := by
              rw [← Finset.sum_mul, Finset.sum_add_distrib]
          _ ≤ ‖y‖ + (1 + 1) * ‖y‖ := by
              nlinarith [hcB_l1 j, hcA_l1 (π.symm j), norm_nonneg y]
          _ = 3 * ‖y‖ := by ring
    let S_lin : LpSpace 𝕂 ∞ n ≃ₗ[𝕂] LpSpace 𝕂 ∞ n :=
      LinearEquiv.ofLinearMap (shearLin 1) (shearLin (-1))
        (LinearMap.ext fun y => by
          have h := hshear_inv (-1) y; rwa [neg_neg] at h)
        (LinearMap.ext (hshear_inv 1))
    let S_equiv : LpSpace 𝕂 ∞ n ≃L[𝕂] LpSpace 𝕂 ∞ n := S_lin.toContinuousLinearEquiv
    let T : LpSpace 𝕂 ∞ n ≃L[𝕂] LpSpace 𝕂 ∞ n := P.toContinuousLinearEquiv.trans S_equiv
    refine ⟨T, ?_, ?_⟩
    · intro x
      ext j
      change (shearLin 1 (P (x : LpSpace 𝕂 ∞ n))) j = (u x : LpSpace 𝕂 ∞ n) j
      have hP_on_σ : ∀ r : RA, ωR r * P (x : LpSpace 𝕂 ∞ n) (σ r) = α r.1 x := fun r => by
        have hπsymm : π.symm (σ r) = r.1 := by rw [← hπ_on_RA r, Equiv.symm_apply_apply]
        change ωR r * ((ph (π.symm (σ r)))⁻¹ * (x : LpSpace 𝕂 ∞ n) (π.symm (σ r))) = _
        rw [hπsymm]
        simp only [ph, dite_eq_left r.2, Subtype.coe_eta]
        rw [mul_inv_cancel_left₀ (norm_ne_zero_iff.mp (by rw [hωR_norm r]; norm_num))]
        rfl
      simp only [shearLin, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
      split_ifs with hj
      · set r : RA := σInv j hj
        have hrj : σ r = j := hσInv_spec j hj
        have hωr_ne : ωR r ≠ 0 := norm_ne_zero_iff.mp (by rw [hωR_norm r]; norm_num)
        have h1 := hP_on_σ r
        rw [hrj] at h1
        have h2 : α r.1 x = ωR r * β j x := by
          have := congrArg (fun f : StrongDual 𝕂 E => f x) (hωR_eq r)
          simpa [hrj] using this
        rw [h2] at h1
        exact mul_left_cancel₀ hωr_ne h1
      · have hi_not : π.symm j ∉ RA := fun hi => hj ((hπ_mem_RB_iff j).mpr hi)
        have hPj : P (x : LpSpace 𝕂 ∞ n) j = α (π.symm j) x := by
          change (ph (π.symm j))⁻¹ * (x : LpSpace 𝕂 ∞ n) (π.symm j) = _
          simp only [ph, dite_eq_right hi_not, inv_one, one_mul]
          rfl
        simp_rw [hP_on_σ]
        rw [hPj, one_mul]
        have hα_eval : α (π.symm j) x = ∑ r : RA, cA (π.symm j) r * α r.1 x := by
          have := congrArg (fun f : StrongDual 𝕂 E => f x) (hcA_eq (π.symm j))
          simpa [FunLike.coe_sum, Finset.sum_apply] using this
        have hβ_eval : β j x = ∑ r : RA, cB j r * α r.1 x := by
          have := congrArg (fun f : StrongDual 𝕂 E => f x) (hcB_eq j)
          simpa [FunLike.coe_sum, Finset.sum_apply] using this
        rw [hα_eval]
        change (∑ r : RA, cA (π.symm j) r * α r.1 x) +
            ∑ r : RA, (cB j r - cA (π.symm j) r) * α r.1 x = β j x
        rw [← Finset.sum_add_distrib, hβ_eval]
        refine Finset.sum_congr rfl fun r _ => by ring
    · rw [max_le_iff]
      constructor
      · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
        change ‖shearLin 1 (P x)‖ ≤ 3 * ‖x‖
        calc ‖shearLin 1 (P x)‖ ≤ 3 * ‖P x‖ := hshear_norm 1 norm_one (P x)
          _ = 3 * ‖x‖ := by rw [P.norm_map]
      · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y => ?_
        change ‖P.symm (shearLin (-1) y)‖ ≤ 3 * ‖y‖
        rw [P.symm.norm_map]
        exact hshear_norm (-1) (by simp) y

end LinfShear

end TruthMines.Results.FiniteDimensionalRotationStability
