module

public import TruthMines.Results.HeckeTwistDensity.Statement
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.FinitePlace
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes.Hecke
import TruthMines.Core.NumberTheory.Arith.Artin.AnalyticDedekind
import TruthMines.Core.NumberTheory.Arith.Artin.AnalyticLead
import TruthMines.Core.NumberTheory.Arith.Artin.GaloisAPI
import TruthMines.Core.NumberTheory.Arith.Artin.Sum
import TruthMines.Core.NumberTheory.Arith.CFT.Field
import TruthMines.Core.NumberTheory.Arith.CFT.HeckeNorm
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory

/-!
# Conductor norm algebra and unconditional critical-line nonvanishing for `CFT.Hecke`

This module establishes two core inputs for `TruthMines.Results.HeckeTwistDensity`:

1. **Finite-order Hecke conductor norm algebra**: Every `ψ : CFT.Hecke K` is trivial on
   sufficiently deep local higher unit groups `U_v^{(m)}` at every finite place `v`, has
   finite conductor support (`localConductorExp = 0 ↔ ψ.Unramified v`), and satisfies
   `1 ≤ conductorNorm (fun t => (ψ t : ℂ))` together with submultiplicativity
   `conductorNorm (ψ₁ * ψ₂⁻¹) ≤ conductorNorm ψ₁ * conductorNorm ψ₂`.
2. **Unconditional nonvanishing on `Re(s) > 1 / 2`**: Combining `TruthMines.Core`'s
   unconditional Dedekind ERH (`ERH.extended_riemann_hypothesis`), global class field
   theory (`ExtendedRiemannHypothesis.classFieldTheory`), cyclic Galois Artin induction
   (`Artin.character_ind_sum`), and 1-line nonvanishing (`Primes.hecke_residue`), every
   finite-order Hecke `L`-function `ψ.L S s` over any number field `K` is nonvanishing on
   `1 / 2 < s.re` (away from `s = 1` when `ψ = 1`).
-/

@[expose] public section

namespace TruthMines.Results.HeckeTwistDensity

open Complex NumberField Filter Set
open scoped Classical Topology
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence

attribute [local instance] Thesis.assemblyStepLTheory

/-! ## Section 1: Local unit filtration and conductor norm algebra for `CFT.Hecke K` -/

section ConductorAlgebra

variable {K : Type*} [Field K] [NumberField K]

lemma inHigherUnitGroup_mem_subgroup (v : FinPlace K) (m : ℕ)
    {u : (Place.fin v).Completionˣ} (hu : inHigherUnitGroup v m u) :
    u ∈ (Place.fin v).subgroup := by
  unfold inHigherUnitGroup at hu
  split_ifs at hu with hm
  · exact hu
  · exact hu.1

lemma inHigherUnitGroup_anti (v : FinPlace K) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂)
    {u : (Place.fin v).Completionˣ} (hu : inHigherUnitGroup v m₂ u) :
    inHigherUnitGroup v m₁ u := by
  have hsub : u ∈ (Place.fin v).subgroup := inHigherUnitGroup_mem_subgroup v m₂ hu
  unfold inHigherUnitGroup
  split_ifs with hm₁
  · exact hsub
  · refine ⟨hsub, ?_⟩
    have hm₂ : m₂ ≠ 0 := by omega
    unfold inHigherUnitGroup at hu
    rw [ite_eq_right hm₂] at hu
    refine hu.2.trans ?_
    exact zpow_le_zpow_right₀ v.one_lt_step.le (by omega)

lemma inHigherUnitGroup_one (v : FinPlace K) (m : ℕ) :
    inHigherUnitGroup v m 1 := by
  unfold inHigherUnitGroup
  split_ifs with hm
  · exact (Place.fin v).subgroup.one_mem
  · refine ⟨(Place.fin v).subgroup.one_mem, ?_⟩
    simpa using (zpow_pos v.step_pos (-(m : ℤ))).le

lemma inHigherUnitGroup_inv (v : FinPlace K) (m : ℕ)
    {u : (Place.fin v).Completionˣ} (hu : inHigherUnitGroup v m u) :
    inHigherUnitGroup v m u⁻¹ := by
  have hsub : u ∈ (Place.fin v).subgroup := inHigherUnitGroup_mem_subgroup v m hu
  have hsub_inv : u⁻¹ ∈ (Place.fin v).subgroup := (Place.fin v).subgroup.inv_mem hsub
  unfold inHigherUnitGroup
  split_ifs with hm
  · exact hsub_inv
  · refine ⟨hsub_inv, ?_⟩
    unfold inHigherUnitGroup at hu
    rw [ite_eq_right hm] at hu
    have hnorm_inv : ‖((u⁻¹ : (Place.fin v).Completionˣ) : (Place.fin v).Completion)‖ = 1 :=
      (Place.mem_subgroup_fin (w := v) u⁻¹).mp hsub_inv
    have hdiff : ((u⁻¹ : (Place.fin v).Completionˣ) : (Place.fin v).Completion) - 1 =
        ((u⁻¹ : (Place.fin v).Completionˣ) : (Place.fin v).Completion) *
          (1 - (u : (Place.fin v).Completion)) := by
      rw [mul_sub, mul_one, Units.inv_mul]
    rw [hdiff, norm_mul, hnorm_inv, one_mul, norm_sub_rev]
    exact hu.2

lemma trivialOnLevel_anti {φ : Idele K → ℂ} (v : FinPlace K) {m₁ m₂ : ℕ}
    (hle : m₁ ≤ m₂) (h : TrivialOnLevel φ v m₁) :
    TrivialOnLevel φ v m₂ :=
  fun u hu => h u (inHigherUnitGroup_anti v hle hu)

lemma trivialOnLevel_zero_iff_unramified (ψ : CFT.Hecke K) (v : FinPlace K) :
    TrivialOnLevel (fun t => (ψ t : ℂ)) v 0 ↔ ψ.Unramified v := by
  constructor
  · intro h u hu
    have h1 : (ψ (Idele.single (Place.fin v) u) : ℂ) = 1 := h u (by simp [inHigherUnitGroup, hu])
    exact Subtype.ext h1
  · intro h u hu
    have hsub : u ∈ (Place.fin v).subgroup := by simpa [inHigherUnitGroup] using hu
    have h1 : ψ (Idele.single (Place.fin v) u) = 1 := h u hsub
    simp [h1]

lemma exists_trivialOnLevel_hecke (ψ : CFT.Hecke K) (v : FinPlace K) :
    ∃ m : ℕ, TrivialOnLevel (fun t => (ψ t : ℂ)) v m := by
  let χ := ψ.component (Place.fin v)
  have hind := Units.isInducing_embedProduct (M := (Place.fin v).Completion)
  have hnhds : (χ.ker : Set (Place.fin v).Completionˣ) ∈ 𝓝 1 :=
    χ.isOpen_ker.mem_nhds χ.ker.one_mem
  rw [hind.nhds_eq_comap, Filter.mem_comap] at hnhds
  obtain ⟨U, hU, hUsub⟩ := hnhds
  rw [Metric.mem_nhds_iff] at hU
  obtain ⟨ε, hε, hball⟩ := hU
  have htend : Tendsto (fun m : ℕ => v.step ^ (-(m : ℤ))) atTop (𝓝 0) := by
    have hinv : (v.step⁻¹ : ℝ) < 1 := inv_lt_one_of_one_lt₀ v.one_lt_step
    have h0 : 0 ≤ (v.step⁻¹ : ℝ) := inv_nonneg.mpr v.step_pos.le
    simpa [zpow_neg, inv_zpow', zpow_natCast] using tendsto_pow_atTop_nhds_zero_of_lt_one h0 hinv
  obtain ⟨m, hm⟩ := ((htend.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 1)).exists
  refine ⟨m, fun u hu => ?_⟩
  have hm0 : m ≠ 0 := by omega
  have hinv_u : inHigherUnitGroup v m u⁻¹ := inHigherUnitGroup_inv v m hu
  unfold inHigherUnitGroup at hu hinv_u
  rw [ite_eq_right hm0] at hu hinv_u
  have hdist1 : dist (u : (Place.fin v).Completion) 1 < ε := by
    rw [dist_eq_norm]
    exact hu.2.trans_lt hm.1
  have hdist2 : dist (MulOpposite.op ((u⁻¹ : (Place.fin v).Completionˣ) : (Place.fin v).Completion))
      (MulOpposite.op (1 : (Place.fin v).Completion)) < ε := by
    rw [MulOpposite.dist_op, dist_eq_norm]
    exact hinv_u.2.trans_lt hm.1
  have hmem_ball : Units.embedProduct (Place.fin v).Completion u ∈
      Metric.ball (Units.embedProduct (Place.fin v).Completion 1) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hdist1, hdist2⟩
  have hker : u ∈ χ.ker := hUsub (hball hmem_ball)
  change (ψ (Idele.single (Place.fin v) u) : ℂ) = 1
  have h1 : ψ (Idele.single (Place.fin v) u) = 1 := hker
  simp [h1]

lemma localConductorExp_spec_hecke (ψ : CFT.Hecke K) (v : FinPlace K) :
    TrivialOnLevel (fun t => (ψ t : ℂ)) v (localConductorExp (fun t => (ψ t : ℂ)) v) := by
  have hex := exists_trivialOnLevel_hecke ψ v
  rw [localConductorExp, dite_eq_left hex]
  exact Nat.find_spec hex

lemma localConductorExp_le_of_trivialOnLevel (ψ : CFT.Hecke K) (v : FinPlace K) {m : ℕ}
    (hm : TrivialOnLevel (fun t => (ψ t : ℂ)) v m) :
    localConductorExp (fun t => (ψ t : ℂ)) v ≤ m := by
  have hex := exists_trivialOnLevel_hecke ψ v
  rw [localConductorExp, dite_eq_left hex]
  exact Nat.find_le hm

lemma localConductorExp_eq_zero_iff (ψ : CFT.Hecke K) (v : FinPlace K) :
    localConductorExp (fun t => (ψ t : ℂ)) v = 0 ↔ ψ.Unramified v := by
  rw [← trivialOnLevel_zero_iff_unramified]
  constructor
  · intro h0
    simpa [h0] using localConductorExp_spec_hecke ψ v
  · intro h0
    exact Nat.eq_zero_of_le_zero (localConductorExp_le_of_trivialOnLevel ψ v h0)

lemma hasFiniteMulSupport_conductorFactor (ψ : CFT.Hecke K) :
    Function.HasFiniteMulSupport
      (fun v : FinPlace K =>
        (v.asIdeal.absNorm : ℝ) ^ localConductorExp (fun t => (ψ t : ℂ)) v) := by
  change ∀ᶠ v : FinPlace K in cofinite,
    (v.asIdeal.absNorm : ℝ) ^ localConductorExp (fun t => (ψ t : ℂ)) v = 1
  filter_upwards [ψ.eventually_unramified] with v hv
  rw [(localConductorExp_eq_zero_iff ψ v).mpr hv, pow_zero]

lemma one_le_conductorFactor (φ : Idele K → ℂ) (v : FinPlace K) :
    1 ≤ (v.asIdeal.absNorm : ℝ) ^ localConductorExp φ v := by
  have h1 : (1 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le
  exact one_le_pow₀ h1

lemma one_le_conductorNorm_hecke (ψ : CFT.Hecke K) :
    1 ≤ conductorNorm (fun t => (ψ t : ℂ)) := by
  unfold conductorNorm
  exact one_le_finprod fun v => one_le_conductorFactor _ v

lemma conductorNorm_pos_hecke (ψ : CFT.Hecke K) :
    0 < conductorNorm (fun t => (ψ t : ℂ)) :=
  zero_lt_one.trans_le (one_le_conductorNorm_hecke ψ)

@[simp]
lemma localConductorExp_one (v : FinPlace K) :
    localConductorExp (fun _ : Idele K => (1 : ℂ)) v = 0 := by
  have h0 : TrivialOnLevel (fun _ : Idele K => (1 : ℂ)) v 0 := fun _ _ => rfl
  have hex : ∃ m : ℕ, TrivialOnLevel (fun _ : Idele K => (1 : ℂ)) v m := ⟨0, h0⟩
  rw [localConductorExp, dite_eq_left hex]
  exact Nat.eq_zero_of_le_zero (Nat.find_le h0)

@[simp]
lemma conductorNorm_one :
    conductorNorm (fun _ : Idele K => (1 : ℂ)) = 1 := by
  simp [conductorNorm]

lemma trivialOnLevel_inv (ψ : CFT.Hecke K) (v : FinPlace K) (m : ℕ) :
    TrivialOnLevel (fun t => ((ψ⁻¹) t : ℂ)) v m ↔
      TrivialOnLevel (fun t => (ψ t : ℂ)) v m := by
  constructor
  · intro h u hu
    have h1 : ((ψ⁻¹) (Idele.single (Place.fin v) u⁻¹) : ℂ) = 1 :=
      h u⁻¹ (inHigherUnitGroup_inv v m hu)
    simpa [map_inv] using h1
  · intro h u hu
    have h1 : (ψ (Idele.single (Place.fin v) u⁻¹) : ℂ) = 1 :=
      h u⁻¹ (inHigherUnitGroup_inv v m hu)
    simpa [map_inv] using h1

lemma localConductorExp_inv (ψ : CFT.Hecke K) (v : FinPlace K) :
    localConductorExp (fun t => ((ψ⁻¹) t : ℂ)) v =
      localConductorExp (fun t => (ψ t : ℂ)) v := by
  apply le_antisymm
  · exact localConductorExp_le_of_trivialOnLevel (ψ⁻¹) v
      ((trivialOnLevel_inv ψ v _).mpr (localConductorExp_spec_hecke ψ v))
  · exact localConductorExp_le_of_trivialOnLevel ψ v
      ((trivialOnLevel_inv ψ v _).mp (localConductorExp_spec_hecke (ψ⁻¹) v))

lemma conductorNorm_inv (ψ : CFT.Hecke K) :
    conductorNorm (fun t => ((ψ⁻¹) t : ℂ)) =
      conductorNorm (fun t => (ψ t : ℂ)) := by
  unfold conductorNorm
  exact finprod_congr fun v => by rw [localConductorExp_inv]

lemma localConductorExp_mul_le (ψ₁ ψ₂ : CFT.Hecke K) (v : FinPlace K) :
    localConductorExp (fun t => ((ψ₁ * ψ₂) t : ℂ)) v ≤
      max (localConductorExp (fun t => (ψ₁ t : ℂ)) v)
        (localConductorExp (fun t => (ψ₂ t : ℂ)) v) := by
  apply localConductorExp_le_of_trivialOnLevel
  intro u hu
  have h₁ : (ψ₁ (Idele.single (Place.fin v) u) : ℂ) = 1 :=
    trivialOnLevel_anti v (le_max_left _ _) (localConductorExp_spec_hecke ψ₁ v) u hu
  have h₂ : (ψ₂ (Idele.single (Place.fin v) u) : ℂ) = 1 :=
    trivialOnLevel_anti v (le_max_right _ _) (localConductorExp_spec_hecke ψ₂ v) u hu
  change ((ψ₁ (Idele.single (Place.fin v) u) * ψ₂ (Idele.single (Place.fin v) u) : qbar) : ℂ) = 1
  rw [IntermediateField.coe_mul, h₁, h₂, mul_one]

lemma conductorNorm_mul_le (ψ₁ ψ₂ : CFT.Hecke K) :
    conductorNorm (fun t => ((ψ₁ * ψ₂) t : ℂ)) ≤
      conductorNorm (fun t => (ψ₁ t : ℂ)) *
        conductorNorm (fun t => (ψ₂ t : ℂ)) := by
  unfold conductorNorm
  rw [← finprod_mul_distrib (hasFiniteMulSupport_conductorFactor ψ₁)
    (hasFiniteMulSupport_conductorFactor ψ₂)]
  refine finprod_le_finprod₀ (hasFiniteMulSupport_conductorFactor (ψ₁ * ψ₂))
    (fun v => (zero_le_one.trans (one_le_conductorFactor _ v)))
    ((hasFiniteMulSupport_conductorFactor ψ₁).mul (hasFiniteMulSupport_conductorFactor ψ₂))
    fun v => ?_
  rw [← pow_add]
  have h1 : (1 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le
  exact pow_le_pow_right₀ h1 ((localConductorExp_mul_le ψ₁ ψ₂ v).trans (max_le_add_of_nonneg
    (Nat.zero_le _) (Nat.zero_le _)))

lemma conductorNorm_mul_inv_le (ψ₁ ψ₂ : CFT.Hecke K) :
    conductorNorm (fun t => ((ψ₁ * ψ₂⁻¹) t : ℂ)) ≤
      conductorNorm (fun t => (ψ₁ t : ℂ)) *
        conductorNorm (fun t => (ψ₂ t : ℂ)) := by
  simpa only [conductorNorm_inv] using conductorNorm_mul_le ψ₁ (ψ₂⁻¹)

end ConductorAlgebra

/-! ## Section 2: Unconditional critical-line nonvanishing for finite-order Hecke `L`-functions -/

section HeckeCriticalLine

open ExtendedRiemannHypothesis

private lemma unramified_baseChange_equiv {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L] (e : K ≃+* L)
    (ψ : CFT.Hecke K) (w : FinPlace L) :
    (ψ.baseChange e.toRingHom).Unramified w ↔ ψ.Unramified (finPlaceEquiv e w) := by
  constructor
  · intro hw
    have hcomp : (ψ.baseChange e.toRingHom).baseChange e.symm.toRingHom = ψ := by
      rw [← CFT.Hecke.baseChange_comp, show e.symm.toRingHom.comp e.toRingHom = RingHom.id K from
        RingHom.ext fun x => e.symm_apply_apply x, CFT.Hecke.baseChange_id]
    have h' := hw.baseChange (i := e.symm.toRingHom)
      (w := finPlaceEquiv e w) (by
        change (finPlaceEquiv e.symm (finPlaceEquiv e w)) = w
        exact (finPlaceEquiv e).symm_apply_apply w)
    rwa [hcomp] at h'
  · intro hv
    exact hv.baseChange rfl

private lemma euler_baseChange_equiv {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L] (e : K ≃+* L)
    (ψ : CFT.Hecke K) (w : FinPlace L) :
    (ψ.baseChange e.toRingHom).euler w = ψ.euler (finPlaceEquiv e w) := by
  by_cases hv : ψ.Unramified (finPlaceEquiv e w)
  · have he := hv.euler_baseChange (i := e.toRingHom) (w := w) rfl
    rwa [FinPlace.relF_equiv, pow_one] at he
  · have hw : ¬ (ψ.baseChange e.toRingHom).Unramified w := by
      rwa [unramified_baseChange_equiv]
    rw [CFT.Hecke.euler, CFT.Hecke.euler, ite_eq_right hw, ite_eq_right hv]

private lemma eulerDen_baseChange_equiv {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L] (e : K ≃+* L)
    (ψ : CFT.Hecke K) (w : FinPlace L) (s : ℂ) :
    (ψ.baseChange e.toRingHom).eulerDen w s = ψ.eulerDen (finPlaceEquiv e w) s := by
  unfold CFT.Hecke.eulerDen
  rw [euler_baseChange_equiv e ψ w, absNorm_finPlaceEquiv e w]

private lemma hecke_L_empty_baseChange_equiv {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L] (e : K ≃+* L)
    (ψ : CFT.Hecke K) :
    (ψ.baseChange e.toRingHom).L ∅ = ψ.L ∅ := by
  refine Thesis.meroNF_ext (x := 2) ((ψ.baseChange e.toRingHom).L_meromorphicNFOn ∅)
    (ψ.L_meromorphicNFOn ∅) ?_
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt
    (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
  have hp1 := (ψ.baseChange e.toRingHom).L_empty_hasProd hs
  have hp2 := ((finPlaceEquiv e).hasProd_iff (f := fun v => (ψ.eulerDen v s)⁻¹)).mpr
    (ψ.L_empty_hasProd hs)
  refine hp1.unique ?_
  convert hp2 using 1
  funext w
  dsimp only [Function.comp_apply]
  rw [eulerDen_baseChange_equiv e ψ w s]

private lemma isDedekindZeta_hecke_one (H : Type) [Field H] [NumberField H] :
    ERH.IsDedekindZeta H ((1 : CFT.Hecke H).L ∅) := by
  refine ⟨fun s hs => ((1 : CFT.Hecke H).L_analyticAt ∅ (fun _ => hs)).differentiableAt.differentiableWithinAt,
    fun s hs => ?_⟩
  have hp1 := (1 : CFT.Hecke H).L_empty_hasProd hs
  have hp2 := Artin.Dedekind.euler H hs
  refine hp1.unique ?_
  convert hp2 using 1
  funext v
  simp [CFT.Hecke.eulerDen, Artin.Dedekind.weight]

private lemma hecke_L_empty_ne_zero_subfield
    {k : IntermediateField ℚ ℂ} [NumberField k]
    (ψ : CFT.Hecke k) {s : ℂ} (hs_half : 1 / 2 < s.re) (hs_lt_one : s.re < 1) :
    ψ.L ∅ s ≠ 0 := by
  have : CFT.Full := classFieldTheory
  have : Artin.ComplexTheory := Artin.Euler.theory
  let χ : CFT.GalChar k := ψ.galois
  have hmatch : CFT.Match χ ψ := ψ.match_galois
  let H : IntermediateField ℚ ℂ := χ.H
  have hle : k ≤ H := χ.le_H
  let n : ℕ := orderOf χ
  have hn_pos : 0 < n := by
    dsimp only [n]
    rw [CFT.Char.orderOf_eq _ χ.finiteIndex_ker]
    exact Nat.pos_of_ne_zero χ.finiteIndex_ker.index_ne_zero
  let fam : Fin n → CFT.GalChar k := fun i => χ ^ (i : ℕ)
  have hbase : ∀ i : Fin n, (fam i).baseChange hle = (1 : CFT.GalChar H) := by
    intro i
    refine CFT.Char.ext fun g => ?_
    have hg : Subgroup.inclusion (GK_antitone hle) g ∈ χ.ker := by
      rw [← χ.GKrel_H]
      exact g.prop
    rw [CFT.GalChar.baseChange_apply, CFT.Char.one_apply]
    dsimp only [fam]
    rw [CFT.Char.pow_apply, χ.mem_ker.mp hg, one_pow]
  have hinj : Function.Injective fam := by
    intro i j hij
    ext
    exact pow_injOn_Iio_orderOf i.isLt j.isLt hij
  have hcard : (letI := incAlg hle; Fintype.card (Fin n) = Module.finrank k H) := by
    simpa [n] using χ.finrank_H.symm
  have hchar : (((1 : CFT.GalChar H).toArtin.ind hle).character) =
      (Artin.directSum (fun i : Fin n => (fam i).toArtin)).character := by
    rw [Artin.character_ind_sum hle fam 1 hbase hinj hcard, Artin.character_directSum]
    ext g
    simp
  have hne_one : s ≠ 1 := by
    intro h1
    rw [h1] at hs_lt_one
    norm_num at hs_lt_one
  have hH_zeta : (1 : CFT.Hecke H).L ∅ s ≠ 0 := by
    intro hz
    have hline := ERH.extended_riemann_hypothesis H ((1 : CFT.Hecke H).L ∅)
      (isDedekindZeta_hecke_one H) s (by linarith) hs_lt_one hz
    linarith
  have hH_artin : ((1 : CFT.GalChar H).toArtin).complexL ∅ s ≠ 0 := by
    rwa [Artin.Euler.complex_char ∅ CFT.Match.one]
  have hord_H : ((1 : CFT.GalChar H).toArtin).ordL ∅ s = 0 :=
    (((1 : CFT.GalChar H).toArtin).complexL_val_ne_iff ∅ s).mp hH_artin
  have hover : overPlaces (inc hle) (∅ : Finset (FinPlace k)) = ∅ := by
    ext w
    simp [overPlaces]
  have hord_sum :
      ∑ i : Fin n, ((fam i).toArtin).ordL ∅ s = 0 := by
    have h1 : (((1 : CFT.GalChar H).toArtin.ind hle)).ordL ∅ s = 0 := by
      rw [Artin.ordL_ind, hover, hord_H]
    have h2 : (((1 : CFT.GalChar H).toArtin.ind hle)).ordL ∅ s =
        (Artin.directSum (fun i : Fin n => (fam i).toArtin)).ordL ∅ s :=
      (Artin.isAdditive_ordL (K := k) ∅ s).congr hchar
    have h3 : (Artin.directSum (fun i : Fin n => (fam i).toArtin)).ordL ∅ s =
        ∑ i : Fin n, ((fam i).toArtin).ordL ∅ s :=
      (Artin.isAdditive_ordL (K := k) ∅ s).directSum _
    linarith
  have hnonneg : ∀ i : Fin n, 0 ≤ ((fam i).toArtin).ordL ∅ s := by
    intro i
    have hm : CFT.Match (fam i) (ψ ^ (i : ℕ)) := hmatch.pow (i : ℕ)
    have hce := Artin.Euler.complex_char (S := (∅ : Finset (FinPlace k))) hm
    have hana : AnalyticAt ℂ (((fam i).toArtin).complexL ∅) s := by
      rw [hce]
      exact (ψ ^ (i : ℕ)).L_analyticAt ∅ (fun _ => hne_one)
    have hmo := hana.meromorphicOrderAt_nonneg
    rw [Artin.ordL_eq, ← WithTop.coe_zero, WithTop.coe_le_coe] at hmo
    exact hmo
  have hall_zero : ∀ i : Fin n, ((fam i).toArtin).ordL ∅ s = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnonneg j).mp hord_sum i (Finset.mem_univ i)
  by_cases hχ1 : χ = 1
  · have hψ1 : ψ = 1 := hmatch.unique_right (hχ1 ▸ CFT.Match.one)
    subst hψ1
    have hi0 : ((fam ⟨0, hn_pos⟩).toArtin).ordL ∅ s = 0 := hall_zero ⟨0, hn_pos⟩
    have hne : ((fam ⟨0, hn_pos⟩).toArtin).complexL ∅ s ≠ 0 :=
      (((fam ⟨0, hn_pos⟩).toArtin).complexL_val_ne_iff ∅ s).mpr hi0
    simpa [fam, Artin.Euler.complex_char ∅ CFT.Match.one] using hne
  · have hn_gt : 1 < n := lt_of_le_of_ne hn_pos (Ne.symm (orderOf_eq_one_iff.not.mpr hχ1))
    have hi1 : ((fam ⟨1, hn_gt⟩).toArtin).ordL ∅ s = 0 := hall_zero ⟨1, hn_gt⟩
    have hne : ((fam ⟨1, hn_gt⟩).toArtin).complexL ∅ s ≠ 0 :=
      (((fam ⟨1, hn_gt⟩).toArtin).complexL_val_ne_iff ∅ s).mpr hi1
    simpa [fam, pow_one, Artin.Euler.complex_char ∅ hmatch] using hne

private lemma hecke_L_empty_ne_zero_of_one_le
    {K : Type} [Field K] [NumberField K]
    (ψ : CFT.Hecke K) {s : ℂ} (hs : 1 ≤ s.re) (h1 : ψ = 1 → s ≠ 1) :
    ψ.L ∅ s ≠ 0 := by
  have hres := Primes.hecke_residue ψ hs
  have hcond : ¬ (s = 1 ∧ ψ = 1) := fun ⟨hs1, hψ1⟩ => h1 hψ1 hs1
  rw [ite_eq_right hcond, neg_eq_zero, Int.cast_eq_zero] at hres
  have hana : AnalyticAt ℂ (ψ.L ∅) s := ψ.L_analyticAt ∅ h1
  have hne_top : meromorphicOrderAt (ψ.L ∅) s ≠ ⊤ := by
    have h2 := (ψ.L_meromorphicNFAt ∅ 2).meromorphicOrderAt_eq_zero_iff.mpr
      (ψ.L_ne_zero ∅ (by norm_num))
    exact (ψ.L_meromorphicOn ∅).meromorphicOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (mem_univ 2) (mem_univ s) (by simp [h2])
  have hord0 : meromorphicOrderAt (ψ.L ∅) s = 0 := by
    rw [← WithTop.coe_untop₀_of_ne_top hne_top, hres, WithTop.coe_zero]
  exact (ψ.L_meromorphicNFAt ∅ s).meromorphicOrderAt_eq_zero_iff.mp hord0

/-- **Unconditional critical-line nonvanishing for finite-order Hecke `L`-functions**:
For every number field `K`, every finite-order Hecke character `ψ : CFT.Hecke K`,
every finite set of excluded places `S : Finset (FinPlace K)`, and every `s : ℂ`
with `1 / 2 < s.re` (and `s ≠ 1` if `ψ = 1`), `ψ.L S s ≠ 0`. -/
theorem hecke_L_ne_zero_of_half_lt
    {K : Type} [Field K] [NumberField K]
    (ψ : CFT.Hecke K) (S : Finset (FinPlace K)) {s : ℂ}
    (hs : 1 / 2 < s.re) (h1 : ψ = 1 → s ≠ 1) :
    ψ.L S s ≠ 0 := by
  rw [ψ.L_excision S s]
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun v _ =>
    ψ.eulerDen_ne_zero v (by linarith))
  rcases lt_or_ge s.re 1 with hlt | hge
  · let ι : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
    let e : K ≃+* ι.fieldRange := ι.equivFieldRange.toRingEquiv
    have : NumberField ι.fieldRange := NumberField.of_ringEquiv _ _ e
    rw [← hecke_L_empty_baseChange_equiv e ψ]
    exact hecke_L_empty_ne_zero_subfield (ψ.baseChange e.toRingHom) hs hlt
  · exact hecke_L_empty_ne_zero_of_one_le ψ hge h1

end HeckeCriticalLine

end TruthMines.Results.HeckeTwistDensity
