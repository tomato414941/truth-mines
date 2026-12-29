module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Compact Convex Hulls and Finite-Dimensional Bipolar Separation

Shared finite-dimensional convex geometry helpers:
- `isCompact_convexHull_finiteDimensional`: in a finite-dimensional real normed space, the convex
  hull of a compact set is compact (via Carathéodory's theorem).
- `exists_eval_eq_of_finiteDimensional`: every continuous real-linear functional on the dual
  `V →L[𝕂] 𝕂` of a finite-dimensional normed space over `𝕂 ∈ {ℝ, ℂ}` has the form
  `φ ↦ RCLike.re (φ v)` for some `v : V`.
- `mem_convexHull_of_norm_le`: finite-dimensional balanced bipolar theorem.
-/

set_option autoImplicit false

open scoped BigOperators

@[expose] public section

namespace TruthMines.Results.FiniteDimensionalRotationStability

/-- In a finite-dimensional real normed space, the convex hull of a compact set is compact
(Carathéodory's theorem). -/
theorem isCompact_convexHull_finiteDimensional {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  let d : ℕ := Module.finrank ℝ E
  let N : ℕ := d + 1
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let f : (Fin N → ℝ) × (Fin N → s) → E := fun p => ∑ i : Fin N, p.1 i • (p.2 i).1
  have hf_cont : Continuous f :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).smul
        (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
  let Δ : Set (Fin N → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hΔ_comp : IsCompact Δ := by
    refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
    · have hcl : IsClosed ((⋂ i : Fin N, {w : Fin N → ℝ | 0 ≤ w i}) ∩
          {w : Fin N → ℝ | ∑ i : Fin N, w i = 1}) :=
        (isClosed_iInter fun i =>
          isClosed_le (continuous_const : Continuous fun _ : Fin N → ℝ => (0 : ℝ))
            (continuous_apply i)).inter
          (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
            continuous_const)
      convert hcl using 1
      ext w
      simp [Δ]
    · intro w ⟨h0, hsum⟩ i _
      refine ⟨h0 i, ?_⟩
      calc w i ≤ ∑ j : Fin N, w j := Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
        _ = 1 := hsum
  have hK_comp : IsCompact (Δ ×ˢ (Set.univ : Set (Fin N → s))) :=
    hΔ_comp.prod isCompact_univ
  have h_eq : convexHull ℝ s = f '' (Δ ×ˢ (Set.univ : Set (Fin N → s))) := by
    apply Set.Subset.antisymm
    · intro x hx
      rw [convexHull_eq_union] at hx
      rcases Set.mem_iUnion.mp hx with ⟨t, hx⟩
      rcases Set.mem_iUnion.mp hx with ⟨ht_sub, hx⟩
      rcases Set.mem_iUnion.mp hx with ⟨ht_indep, hxt⟩
      have hcard_le : t.card ≤ N := by
        have h1 : Fintype.card t ≤ Module.finrank ℝ E + 1 :=
          (ht_indep.card_le_finrank_succ).trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
        simpa [N, d] using h1
      rw [Finset.convexHull_eq] at hxt
      rcases hxt with ⟨w, hw_nonneg, hw_sum, hw_eq⟩
      let e : Fin t.card ≃ t := t.equivFin.symm
      let w' : Fin N → ℝ := fun i =>
        if h : i.1 < t.card then w (e ⟨i.1, h⟩).1 else 0
      let g' : Fin N → s := fun i =>
        if h : i.1 < t.card then ⟨(e ⟨i.1, h⟩).1, ht_sub (e ⟨i.1, h⟩).2⟩ else ⟨x₀, hx₀⟩
      refine ⟨(w', g'), ⟨⟨?_, ?_⟩, Set.mem_univ _⟩, ?_⟩
      · intro i
        dsimp only [w']
        split_ifs with h
        · exact hw_nonneg _ (e ⟨i.1, h⟩).2
        · exact le_rfl
      · have hsum1 : ∑ i : Fin N, w' i = ∑ j : Fin t.card, w (e j).1 := by
          let emb : Fin t.card ↪ Fin N := ⟨fun j => ⟨j.1, lt_of_lt_of_le j.2 hcard_le⟩,
            fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)⟩
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
          · rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hj : (emb j).1 < t.card := j.2
            dsimp only [w']
            rw [dite_eq_left hj]
            rfl
          · intro i _ hi
            have hnot : ¬ i.1 < t.card := by
              intro hlt
              apply hi
              rw [Finset.mem_map]
              exact ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
            simp [w', hnot]
        rw [hsum1]
        have hsum2 : ∑ j : Fin t.card, w (e j).1 = ∑ y ∈ t, w y := by
          rw [← Finset.sum_coe_sort t (fun y => w y)]
          exact Fintype.sum_equiv e (fun j => w (e j).1) (fun y => w y.1) (fun _ => rfl)
        rw [hsum2, hw_sum]
      · dsimp only [f]
        have hsum1 : ∑ i : Fin N, w' i • (g' i).1 = ∑ j : Fin t.card, w (e j).1 • (e j).1 := by
          let emb : Fin t.card ↪ Fin N := ⟨fun j => ⟨j.1, lt_of_lt_of_le j.2 hcard_le⟩,
            fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)⟩
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
          · rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hj : (emb j).1 < t.card := j.2
            dsimp only [w', g']
            rw [dite_eq_left hj, dite_eq_left hj]
            rfl
          · intro i _ hi
            have hnot : ¬ i.1 < t.card := by
              intro hlt
              apply hi
              rw [Finset.mem_map]
              exact ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
            simp [w', hnot]
        rw [hsum1]
        have hsum2 : ∑ j : Fin t.card, w (e j).1 • (e j).1 = ∑ y ∈ t, w y • y := by
          rw [← Finset.sum_coe_sort t (fun y => w y • y)]
          exact Fintype.sum_equiv e (fun j => w (e j).1 • (e j).1) (fun y => w y.1 • y.1)
            (fun _ => rfl)
        rw [hsum2, ← hw_eq, Finset.centerMass_eq_of_sum_1 t id hw_sum]
        rfl
    · rintro x ⟨⟨w, g⟩, ⟨hw, _⟩, rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw.1 i) hw.2
        fun i _ => subset_convexHull ℝ s (g i).2
  rw [h_eq]
  exact hK_comp.image hf_cont

/-- Every continuous real-linear functional on `V →L[𝕂] 𝕂` (for finite-dimensional `V` over
`𝕂 ∈ {ℝ, ℂ}`) is represented as `φ ↦ RCLike.re (φ v)` for some `v : V`. -/
theorem exists_eval_eq_of_finiteDimensional {𝕂 V : Type*} [RCLike 𝕂]
    [NormedAddCommGroup V] [NormedSpace 𝕂 V] [FiniteDimensional 𝕂 V]
    (L : (V →L[𝕂] 𝕂) →L[ℝ] ℝ) :
    ∃ v : V, ∀ φ : V →L[𝕂] 𝕂, L φ = RCLike.re (φ v) := by
  let b := Module.finBasis 𝕂 V
  let e : Fin (Module.finrank 𝕂 V) → (V →L[𝕂] 𝕂) := fun i =>
    (b.coord i).toContinuousLinearMap
  let a : Fin (Module.finrank 𝕂 V) → 𝕂 := fun i =>
    (L (e i) : 𝕂) - (L ((RCLike.I : 𝕂) • e i) : 𝕂) * (RCLike.I : 𝕂)
  refine ⟨∑ i, a i • b i, fun φ => ?_⟩
  have hφ_eq : φ = ∑ i, (φ (b i)) • e i := by
    ext x
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, e, LinearMap.coe_toContinuousLinearMap']
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm, Module.Basis.coord_apply]
  have hterm : ∀ (i : Fin (Module.finrank 𝕂 V)) (c : 𝕂),
      L (c • e i) = RCLike.re (c * a i) := by
    intro i c
    have hc : c • e i = (RCLike.re c) • e i + (RCLike.im c) • ((RCLike.I : 𝕂) • e i) := by
      have hdecomp : c = ((RCLike.re c : ℝ) : 𝕂) + ((RCLike.im c : ℝ) : 𝕂) * (RCLike.I : 𝕂) :=
        (RCLike.re_add_im c).symm
      ext x
      simp only [add_apply, smul_apply, smul_eq_mul, RCLike.real_smul_eq_coe_mul]
      conv_lhs => rw [hdecomp]
      ring
    rw [hc, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have ha_re : RCLike.re (a i) = L (e i) := by
      simp [a, RCLike.I_re]
    have ha_im : RCLike.im (a i) = -(L ((RCLike.I : 𝕂) • e i) * (RCLike.im (RCLike.I : 𝕂))) := by
      simp [a]
    rw [RCLike.mul_re, ha_re, ha_im]
    rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕂) with hI0 | hI1
    · have him : RCLike.im c = 0 := by
        have h := congrArg RCLike.im (RCLike.re_add_im c)
        rw [hI0, mul_zero, add_zero, RCLike.ofReal_im] at h
        exact h.symm
      rw [him, hI0]
      simp
    · rw [hI1]
      ring
  conv_lhs => rw [hφ_eq, map_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hterm i (φ (b i)), map_smul, smul_eq_mul, mul_comm]

/-- Any `RCLike` scalar field is finite-dimensional over `ℝ`. -/
lemma finiteDimensional_real_of_rclike (𝕂 : Type*) [RCLike 𝕂] :
    FiniteDimensional ℝ 𝕂 := by
  refine Module.Finite.of_fg_top ⟨{(1 : 𝕂), (RCLike.I : 𝕂)}, ?_⟩
  rw [eq_top_iff]
  intro c _
  have h1 : (1 : 𝕂) ∈ Submodule.span ℝ ({(1 : 𝕂), (RCLike.I : 𝕂)} : Finset 𝕂) :=
    Submodule.subset_span (by simp)
  have hI : (RCLike.I : 𝕂) ∈ Submodule.span ℝ ({(1 : 𝕂), (RCLike.I : 𝕂)} : Finset 𝕂) :=
    Submodule.subset_span (by simp)
  have hmem : (RCLike.re c) • (1 : 𝕂) + (RCLike.im c) • (RCLike.I : 𝕂) ∈
      Submodule.span ℝ ({(1 : 𝕂), (RCLike.I : 𝕂)} : Finset 𝕂) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ hI)
  have heq : (RCLike.re c) • (1 : 𝕂) + (RCLike.im c) • (RCLike.I : 𝕂) = c := by
    rw [RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul, mul_one, RCLike.re_add_im]
  rwa [heq] at hmem

/-- Finite-dimensional balanced bipolar theorem: if `S ⊆ (V →L[𝕂] 𝕂)` is nonempty, compact,
unimodular-invariant, and determines the unit ball of `V` via
`(∀ φ ∈ S, ‖φ v‖ ≤ 1) → ‖v‖ ≤ 1`, then every functional `Λ : V →L[𝕂] 𝕂` with `‖Λ‖ ≤ 1` belongs
to `convexHull ℝ S`. -/
theorem mem_convexHull_of_norm_le {𝕂 V : Type*} [RCLike 𝕂]
    [NormedAddCommGroup V] [NormedSpace 𝕂 V] [FiniteDimensional 𝕂 V]
    {S : Set (V →L[𝕂] 𝕂)} (hS_ne : S.Nonempty) (hS_comp : IsCompact S)
    (hS_bal : ∀ φ ∈ S, ∀ ω : 𝕂, ‖ω‖ = 1 → ω • φ ∈ S)
    (hS_norm : ∀ v : V, (∀ φ ∈ S, ‖φ v‖ ≤ 1) → ‖v‖ ≤ 1)
    {Λ : V →L[𝕂] 𝕂} (hΛ : ‖Λ‖ ≤ 1) :
    Λ ∈ convexHull ℝ S := by
  have : FiniteDimensional ℝ 𝕂 := finiteDimensional_real_of_rclike 𝕂
  have : FiniteDimensional ℝ (V →L[𝕂] 𝕂) := Module.Finite.trans 𝕂 (V →L[𝕂] 𝕂)
  have hK_comp : IsCompact (convexHull ℝ S) := isCompact_convexHull_finiteDimensional hS_comp
  have hK_closed : IsClosed (convexHull ℝ S) := hK_comp.isClosed
  have h0_mem : (0 : V →L[𝕂] 𝕂) ∈ convexHull ℝ S := by
    rcases hS_ne with ⟨φ₀, hφ₀⟩
    have hneg : (-φ₀) ∈ S := by
      have h1 : ‖(-1 : 𝕂)‖ = 1 := by simp
      have h2 := hS_bal φ₀ hφ₀ (-1 : 𝕂) h1
      have h3 : (-1 : 𝕂) • φ₀ = -φ₀ := by ext x; simp
      rwa [h3] at h2
    have hmid : (1 / 2 : ℝ) • φ₀ + (1 / 2 : ℝ) • (-φ₀) ∈ convexHull ℝ S :=
      (convex_convexHull ℝ S) (subset_convexHull ℝ S hφ₀) (subset_convexHull ℝ S hneg)
        (by norm_num) (by norm_num) (by norm_num)
    simpa [smul_neg] using hmid
  by_contra hnot
  obtain ⟨L, c, hLc, hcΛ⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ S) hK_closed hnot
  have hc_pos : 0 < c := by
    have h0 := hLc 0 h0_mem
    simpa using h0
  obtain ⟨v, hv⟩ := exists_eval_eq_of_finiteDimensional L
  let w : V := ((c⁻¹ : ℝ) : 𝕂) • v
  have hw_S : ∀ φ ∈ S, ‖φ w‖ ≤ 1 := by
    intro φ hφ
    by_cases h0 : φ w = 0
    · simp [h0]
    · let ω : 𝕂 := star (φ w) / ((‖φ w‖ : ℝ) : 𝕂)
      have hω_norm : ‖ω‖ = 1 := by
        simp only [ω, norm_div, norm_star, RCLike.norm_ofReal, abs_of_pos (norm_pos_iff.mpr h0),
          div_self (norm_ne_zero_iff.mpr h0)]
      have hωφ : ω • φ ∈ S := hS_bal φ hφ ω hω_norm
      have hlt : L (ω • φ) < c := hLc _ (subset_convexHull ℝ S hωφ)
      rw [hv] at hlt
      have hval : (ω • φ) v = ((c : ℝ) : 𝕂) * (ω * φ w) := by
        have hv_eq : v = ((c : ℝ) : 𝕂) • w := by
          dsimp only [w]; rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hc_pos.ne', RCLike.ofReal_one, one_smul]
        rw [hv_eq, smul_apply, map_smul, smul_eq_mul, smul_eq_mul]; ring
      have hprod : ω * φ w = ((‖φ w‖ : ℝ) : 𝕂) := by
        dsimp only [ω]
        rw [div_mul_eq_mul_div, RCLike.star_def, RCLike.conj_mul]
        have hpos : (‖φ w‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr h0
        have hsq : ((‖φ w‖ : ℝ) : 𝕂) ^ 2 = ((‖φ w‖ : ℝ) : 𝕂) * ((‖φ w‖ : ℝ) : 𝕂) := sq _
        rw [hsq, mul_div_cancel_right₀ _ (by exact_mod_cast hpos)]
      rw [hval, hprod, ← RCLike.ofReal_mul, RCLike.ofReal_re] at hlt
      nlinarith
  have hw_norm : ‖w‖ ≤ 1 := hS_norm w hw_S
  have hΛ_bound : L Λ ≤ c := by
    rw [hv]
    have hv_eq : v = ((c : ℝ) : 𝕂) • w := by
      dsimp only [w]; rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hc_pos.ne', RCLike.ofReal_one, one_smul]
    rw [hv_eq, map_smul, smul_eq_mul, RCLike.re_ofReal_mul]
    have hre_le : RCLike.re (Λ w) ≤ ‖Λ w‖ := RCLike.re_le_norm (Λ w)
    have hnorm_le : ‖Λ w‖ ≤ 1 := by
      calc ‖Λ w‖ ≤ ‖Λ‖ * ‖w‖ := Λ.le_opNorm w
        _ ≤ 1 * 1 := mul_le_mul hΛ hw_norm (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    nlinarith
  linarith

end TruthMines.Results.FiniteDimensionalRotationStability
