module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonHeatBath.HaarIBP
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonHeatBath.SingleLink

/-!
# Finite-volume SU(2) Wilson force and Schwinger–Dyson identities

The Creutz heat-bath law and action/force equalities at every real coupling on
periodic tori with periods at least two. The action is the canonical Wilson action.
There is no continuum-limit assertion.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Filter Set Finset Matrix SU2WilsonBessel
open scoped BigOperators Matrix

/-- Every elementary 4D plaquette has `4` distinct boundary links when `∀ μ, 2 ≤ L μ`. -/
theorem card_plaquetteEdgeSet_eq_four {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (p : Plaquette4D L) :
    (plaquetteEdgeSet p).card = 4 := by
  rcases p with ⟨⟨z, α, γ⟩, hlt⟩
  have hαγ : α ≠ γ := ne_of_lt hlt
  have hsh_α : shiftSite z α ≠ z := shiftSite_ne_self_of_ge2 hge2 z α
  have hsh_γ : shiftSite z γ ≠ z := shiftSite_ne_self_of_ge2 hge2 z γ
  have h12 : ((z, α) : Link4D L) ≠ (shiftSite z α, γ) := fun h => hαγ (Prod.mk.inj h).2
  have h13 : ((z, α) : Link4D L) ≠ (shiftSite z γ, α) := fun h => hsh_γ (Prod.mk.inj h).1.symm
  have h14 : ((z, α) : Link4D L) ≠ (z, γ) := fun h => hαγ (Prod.mk.inj h).2
  have h23 : ((shiftSite z α, γ) : Link4D L) ≠ (shiftSite z γ, α) :=
    fun h => hαγ.symm (Prod.mk.inj h).2
  have h24 : ((shiftSite z α, γ) : Link4D L) ≠ (z, γ) := fun h => hsh_α (Prod.mk.inj h).1
  have h34 : ((shiftSite z γ, α) : Link4D L) ≠ (z, γ) := fun h => hαγ (Prod.mk.inj h).2
  rw [plaquetteEdgeSet_eq_boundary]
  dsimp only
  have nm1 : ((z, α) : Link4D L) ∉
      ({(shiftSite z α, γ), (shiftSite z γ, α), (z, γ)} : Finset (Link4D L)) := by
    simp [h12, h13, h14]
  have nm2 : ((shiftSite z α, γ) : Link4D L) ∉
      ({(shiftSite z γ, α), (z, γ)} : Finset (Link4D L)) := by
    simp [h23, h24]
  have nm3 : ((shiftSite z γ, α) : Link4D L) ∉ ({(z, γ)} : Finset (Link4D L)) := by
    simp [h34]
  rw [Finset.card_insert_of_notMem nm1, Finset.card_insert_of_notMem nm2,
    Finset.card_insert_of_notMem nm3, Finset.card_singleton]

/-- Double counting over link-plaquette incidence on a 4D periodic torus (`∀ μ, 2 ≤ L μ`):
`∑ e : Link4D L, ∑ p ∈ (WilsonPolymer.sourceFaces {e}), f p = 4 * ∑ p : Plaquette4D L, f p`. -/
theorem sum_incidentPlaquettes_eq_four_mul {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (f : Plaquette4D L → ℝ) :
    (∑ e : Link4D L, ∑ p ∈ (WilsonPolymer.sourceFaces {e}), f p) =
      4 * ∑ p : Plaquette4D L, f p := by
  have hrew : ∀ e : Link4D L,
      (∑ p ∈ (WilsonPolymer.sourceFaces {e}), f p) =
        ∑ p : Plaquette4D L, if e ∈ plaquetteEdgeSet p then f p else 0 := by
    intro e
    have hset : WilsonPolymer.sourceFaces {e} = Finset.univ.filter
        (fun p => e ∈ plaquetteEdgeSet p) := by
      ext p
      simp [mem_sourceFaces_singleton_iff]
    rw [hset, Finset.sum_filter]
  simp_rw [hrew]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_filter]
  have hfeq : Finset.univ.filter (fun e : Link4D L => e ∈ plaquetteEdgeSet p) =
      plaquetteEdgeSet p := by
    ext e; simp
  rw [hfeq, Finset.sum_const, nsmul_eq_mul, card_plaquetteEdgeSet_eq_four hge2 p]
  norm_num

/-- Total normalized plaquette trace `U_tot(U) = ∑ p, ½ Re Tr(U_p)`, satisfying
`wilsonAction 1 U = |𝒫| - totalPlaquetteTrace U`. -/
noncomputable def totalPlaquetteTrace {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig 2 L) : ℝ :=
  ∑ p : Plaquette4D L, halfTrace (plaquetteHolonomy U p)

theorem wilsonAction_one_eq_card_sub_totalPlaquetteTrace {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig 2 L) :
    wilsonAction 1 U = (Fintype.card (Plaquette4D L) : ℝ) - totalPlaquetteTrace U := by
  unfold wilsonAction totalPlaquetteTrace halfTrace
  simp only [Nat.cast_ofNat, one_mul, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]

theorem continuous_totalPlaquetteTrace {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] :
    Continuous (totalPlaquetteTrace (L := L)) :=
  continuous_finsetSum _ fun p _ =>
    continuous_halfTrace.comp (continuous_plaquetteHolonomy p)

/-- Incident plaquette projection `X_e(U) = ∑_{p ∋ e} ½ Re Tr(U_p)` at link `e`. -/
noncomputable def linkStapleProj {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig 2 L) (e : Link4D L) : ℝ :=
  ∑ p ∈ (WilsonPolymer.sourceFaces {e}), halfTrace (plaquetteHolonomy U p)

theorem continuous_linkStapleProj {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (e : Link4D L) :
    Continuous (fun U : GaugeConfig 2 L => linkStapleProj U e) :=
  continuous_finsetSum _ fun p _ =>
    continuous_halfTrace.comp (continuous_plaquetteHolonomy p)

theorem sum_linkStapleProj_eq {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (U : GaugeConfig 2 L) :
    (∑ e : Link4D L, linkStapleProj U e) = 4 * totalPlaquetteTrace U :=
  sum_incidentPlaquettes_eq_four_mul hge2 (fun p => halfTrace (plaquetteHolonomy U p))

noncomputable def linkStapleNormSq {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig 2 L) (e : Link4D L) : ℝ :=
  ‖(linkStapleMatrix U e) 0 0‖ ^ 2 + ‖(linkStapleMatrix U e) 0 1‖ ^ 2

/-- Squared `SU(2)` link color-force `4 ‖F̂_e(U)‖² = κ_e(U)² - X_e(U)²` and global force sum
`D_force(U) = ∑_e (κ_e(U)² - X_e(U)²)`. -/
noncomputable def linkForceSq {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig 2 L) (e : Link4D L) : ℝ :=
  linkStapleNormSq U e - (linkStapleProj U e) ^ 2

noncomputable def totalForceSq {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig 2 L) : ℝ :=
  ∑ e : Link4D L, linkForceSq U e

private theorem continuous_eval_link {L : Fin 4 → ℕ} (e' : Link4D L) :
    Continuous (fun U : GaugeConfig 2 L => U e') := by
  change Continuous (fun U : Link4D L → SUN 2 => U e')
  exact continuous_apply e'

private theorem continuous_stapleOfPlaquette {L : Fin 4 → ℕ}
    (e : Link4D L) (p : Plaquette4D L) :
    Continuous (fun U : GaugeConfig 2 L => stapleOfPlaquette U e p) := by
  let z := p.1.1
  let α := p.1.2.1
  let γ := p.1.2.2
  by_cases h1 : e = (z, α)
  · have heq : (fun U : GaugeConfig 2 L => stapleOfPlaquette U e p) =
        fun U => U (shiftSite z α, γ) * (U (shiftSite z γ, α))⁻¹ * (U (z, γ))⁻¹ := by
      funext U; unfold stapleOfPlaquette; dsimp only
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    rw [heq]
    exact (((continuous_eval_link (shiftSite z α, γ)).mul
      (continuous_eval_link (shiftSite z γ, α)).inv).mul
      (continuous_eval_link (z, γ)).inv)
  · by_cases h2 : e = (shiftSite z α, γ)
    · have heq : (fun U : GaugeConfig 2 L => stapleOfPlaquette U e p) =
          fun U => (U (shiftSite z γ, α))⁻¹ * (U (z, γ))⁻¹ * U (z, α) := by
        funext U; unfold stapleOfPlaquette; dsimp only
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
      rw [heq]
      exact (((continuous_eval_link (shiftSite z γ, α)).inv.mul
        (continuous_eval_link (z, γ)).inv).mul
        (continuous_eval_link (z, α)))
    · by_cases h3 : e = (shiftSite z γ, α)
      · have heq : (fun U : GaugeConfig 2 L => stapleOfPlaquette U e p) =
            fun U => (U (shiftSite z α, γ))⁻¹ * (U (z, α))⁻¹ * U (z, γ) := by
          funext U; unfold stapleOfPlaquette; dsimp only
          rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
            ite_eq_right_of_eq_false _ _ (eq_false h2),
            ite_eq_left_of_eq_true _ _ (eq_true h3)]
        rw [heq]
        exact (((continuous_eval_link (shiftSite z α, γ)).inv.mul
          (continuous_eval_link (z, α)).inv).mul
          (continuous_eval_link (z, γ)))
      · have heq : (fun U : GaugeConfig 2 L => stapleOfPlaquette U e p) =
            fun U => U (shiftSite z γ, α) * (U (shiftSite z α, γ))⁻¹ * (U (z, α))⁻¹ := by
          funext U; unfold stapleOfPlaquette; dsimp only
          rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
            ite_eq_right_of_eq_false _ _ (eq_false h2),
            ite_eq_right_of_eq_false _ _ (eq_false h3)]
        rw [heq]
        exact (((continuous_eval_link (shiftSite z γ, α)).mul
          (continuous_eval_link (shiftSite z α, γ)).inv).mul
          (continuous_eval_link (z, α)).inv)

theorem continuous_linkStapleNormSq {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (e : Link4D L) :
    Continuous (fun U : GaugeConfig 2 L => linkStapleNormSq U e) := by
  unfold linkStapleNormSq linkStapleMatrix
  have hentry (j : Fin 2) : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 j) := by
    change Continuous (fun M : Fin 2 → Fin 2 → ℂ => M 0 j)
    exact (continuous_apply j).comp (continuous_apply 0)
  have hmat : Continuous (fun U : GaugeConfig 2 L =>
      ∑ p ∈ (WilsonPolymer.sourceFaces {e}), (stapleOfPlaquette U e p).1) :=
    continuous_finsetSum _ fun p _ =>
      continuous_subtype_val.comp (continuous_stapleOfPlaquette e p)
  exact ((continuous_norm.comp ((hentry 0).comp hmat)).pow 2).add
    ((continuous_norm.comp ((hentry 1).comp hmat)).pow 2)

theorem continuous_linkForceSq {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (e : Link4D L) :
    Continuous (fun U : GaugeConfig 2 L => linkForceSq U e) :=
  (continuous_linkStapleNormSq e).sub ((continuous_linkStapleProj e).pow 2)

theorem continuous_totalForceSq {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] :
    Continuous (totalForceSq (L := L)) :=
  continuous_finsetSum _ fun e _ => continuous_linkForceSq e

/-- Exact single-link staple decomposition: for any `U : GaugeConfig 2 L` and `e : Link4D L`
(`∀ μ, 2 ≤ L μ`), there exist `0 ≤ κ ≤ ((WilsonPolymer.sourceFaces {e})).card` and `V_mode : SUN 2` such that
for **every** `g : SUN 2`,
`linkStapleNormSq (update U e g) e = κ²` and
`linkStapleProj (update U e g) e = κ * halfTrace (g * V_mode⁻¹)`. -/
private theorem linkStaple_decomp_update {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (U : GaugeConfig 2 L) (e : Link4D L) :
    ∃ (κ : ℝ) (V_mode : SUN 2),
      0 ≤ κ ∧ κ ≤ (((WilsonPolymer.sourceFaces {e})).card : ℝ) ∧
        linkStapleMatrix U e = (κ : ℂ) • (V_mode⁻¹).1 ∧
        (∀ g : SUN 2, linkStapleNormSq (Function.update U e g) e = κ ^ 2) ∧
        (∀ g : SUN 2,
          linkStapleProj (Function.update U e g) e = κ * halfTrace (g * V_mode⁻¹)) := by
  obtain ⟨κ, M_dir, hκ_nn, hκ_le, hsum⟩ :=
    su2_sum_eq_norm_smul ((WilsonPolymer.sourceFaces {e})) (stapleOfPlaquette U e)
  let V_mode : SUN 2 := M_dir⁻¹
  refine ⟨κ, V_mode, hκ_nn, hκ_le, ?_, ?_, ?_⟩
  · simpa [linkStapleMatrix, V_mode] using hsum
  · intro g
    unfold linkStapleNormSq
    rw [linkStapleMatrix_update_eq_self hge2 U e g]
    have hmat : linkStapleMatrix U e = (κ : ℂ) • M_dir.1 := hsum
    rw [hmat]
    simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hκ_nn, mul_pow, ← mul_add, (sun2_entries_eq M_dir).2.2, mul_one]
  · intro g
    unfold linkStapleProj halfTrace
    rw [← Finset.sum_div]
    have htr_eq : (∑ p ∈ (WilsonPolymer.sourceFaces {e}),
        (plaquetteHolonomy (Function.update U e g) p).1.trace.re) =
        (g.1 * ∑ p ∈ (WilsonPolymer.sourceFaces {e}), (stapleOfPlaquette U e p).1).trace.re := by
      calc
        (∑ p ∈ (WilsonPolymer.sourceFaces {e}),
            (plaquetteHolonomy (Function.update U e g) p).1.trace.re)
            = ∑ p ∈ (WilsonPolymer.sourceFaces {e}), (g.1 * (stapleOfPlaquette U e p).1).trace.re :=
              Finset.sum_congr rfl fun p hp => trace_re_plaquetteHolonomy_update hge2 U e g hp
        _ = (g.1 * ∑ p ∈ (WilsonPolymer.sourceFaces {e}), (stapleOfPlaquette U e p).1).trace.re := by
              rw [Matrix.mul_sum]
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply, Complex.re_sum]
              rw [Finset.sum_comm]
    rw [htr_eq, hsum]
    have hvm : M_dir = V_mode⁻¹ := by simp [V_mode]
    rw [hvm, Matrix.mul_smul, Matrix.trace_smul]
    change ((κ : ℂ) * ((g * V_mode⁻¹).1).trace).re / 2 = κ * (((g * V_mode⁻¹).1).trace.re / 2)
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring

private theorem totalPlaquetteTrace_update_split {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig 2 L) (e : Link4D L) (g : SUN 2) :
    totalPlaquetteTrace (Function.update U e g) =
      (∑ p ∈ Finset.univ.filter (fun p : Plaquette4D L => p ∉ (WilsonPolymer.sourceFaces {e})),
        halfTrace (plaquetteHolonomy U p)) + linkStapleProj (Function.update U e g) e := by
  let U_ext : ℝ := ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D L => p ∉ (WilsonPolymer.sourceFaces {e})),
    halfTrace (plaquetteHolonomy U p)
  change _ = U_ext + _
  unfold totalPlaquetteTrace
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Plaquette4D L)))
    (p := fun p => p ∈ (WilsonPolymer.sourceFaces {e}))
    (f := fun p => halfTrace (plaquetteHolonomy (Function.update U e g) p))).symm
  have hfilt : Finset.univ.filter (fun p => p ∈ (WilsonPolymer.sourceFaces {e})) = (WilsonPolymer.sourceFaces {e}) := by
    ext p; simp
  rw [hfilt] at hsplit
  rw [hsplit]
  have hnon_inc : ∑ p ∈ Finset.univ.filter (fun p => p ∉ (WilsonPolymer.sourceFaces {e})),
      halfTrace (plaquetteHolonomy (Function.update U e g) p) = U_ext := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_filter] at hp
    have hnot : e ∉ plaquetteEdgeSet p := fun he =>
      hp.2 ((mem_sourceFaces_singleton_iff e p).mpr he)
    have hph : plaquetteHolonomy (Function.update U e g) p = plaquetteHolonomy U p :=
      WilsonPolymer.plaquetteHolonomy_eq_of_edge_agreement p fun i => by
        let e' := WilsonGradient.plaquetteEdge p i
        have he' : e' ∈ plaquetteEdgeSet p := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
        have hne : e' ≠ e := fun h => hnot (h ▸ he')
        exact Function.update_of_ne hne g U
    rw [hph]
  rw [hnon_inc]
  unfold linkStapleProj
  ring

/-- The staple expression is exactly four times the sum of squared infinitesimal
Wilson action derivatives along the three Pauli Lie directions. -/
theorem linkForceSq_eq_action_deriv_sq {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (U : GaugeConfig 2 L) (e : Link4D L) :
    linkForceSq U e = 4 * ∑ a : Fin 3,
      (deriv (fun t : ℝ => wilsonAction 1
        (Function.update U e (su2Rot a t * U e))) 0) ^ 2 := by
  obtain ⟨κ, V, _, _, _, hn, hp⟩ := linkStaple_decomp_update hge2 U e
  let M := U e * V⁻¹
  let C : ℝ := ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D L => p ∉ (WilsonPolymer.sourceFaces {e})),
    halfTrace (plaquetteHolonomy U p)
  have hderiv (a : Fin 3) : HasDerivAt (fun t : ℝ => wilsonAction 1
      (Function.update U e (su2Rot a t * U e))) (-(κ * su2LieDir a M)) 0 := by
    have hfun : (fun t : ℝ => wilsonAction 1 (Function.update U e (su2Rot a t * U e))) =
        fun t => (Fintype.card (Plaquette4D L) : ℝ) -
          (C + κ * (Real.cos (t / 2) * halfTrace M + 2 * Real.sin (t / 2) * su2LieDir a M)) := by
      funext t
      rw [wilsonAction_one_eq_card_sub_totalPlaquetteTrace, totalPlaquetteTrace_update_split,
        hp, mul_assoc, halfTrace_su2Rot_mul]
    rw [hfun]
    have hh : HasDerivAt (fun t : ℝ => t / 2) (1 / 2 : ℝ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).div_const (2 : ℝ)
    have hc : HasDerivAt (fun t : ℝ => Real.cos (t / 2)) 0 0 := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos ((0 : ℝ) / 2)).comp 0 hh
    have hs : HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (1 / 2 : ℝ) 0 := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin ((0 : ℝ) / 2)).comp 0 hh
    have hv := (hc.mul_const (halfTrace M)).fun_add ((hs.const_mul 2).mul_const (su2LieDir a M))
    have h := (hasDerivAt_const (0 : ℝ) (Fintype.card (Plaquette4D L) : ℝ)).fun_sub
      ((hasDerivAt_const (0 : ℝ) C).fun_add (hv.const_mul κ))
    convert h using 1
    ring
  have hU : Function.update U e (U e) = U := Function.update_eq_self e U
  have hn0 := hn (U e)
  have hp0 := hp (U e)
  rw [hU] at hn0 hp0
  unfold linkForceSq
  rw [hn0, hp0]
  simp_rw [(hderiv _).deriv, neg_sq, mul_pow, ← Finset.mul_sum]
  have hpy := su2_pythagorean_lieDir_sq M
  change κ ^ 2 - κ ^ 2 * halfTrace M ^ 2 = 4 * (κ ^ 2 * ∑ a : Fin 3, (su2LieDir a M) ^ 2)
  linear_combination -(κ ^ 2) * hpy

/-- Unified single-link conditional Dyson–Schwinger identity on `blockHeatBath 2 β {e}` (`∀ μ, 2 ≤ L μ`,
arbitrary `β a₀ a₁ : ℝ`):
`blockHeatBath 2 β {e} (fun X => (a₁ + β * (a₀ + a₁ * U_tot X)) * linkForceSq X e - 3 * linkStapleProj X e * (a₀ + a₁ * U_tot X)) U = 0`. -/
theorem su2_blockHeatBath_dysonSchwinger_affine {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (β a₀ a₁ : ℝ) (e : Link4D L) (U : GaugeConfig 2 L) :
    blockHeatBath 2 β {e}
      (fun X =>
        (a₁ + β * (a₀ + a₁ * totalPlaquetteTrace X)) * linkForceSq X e -
          3 * linkStapleProj X e * (a₀ + a₁ * totalPlaquetteTrace X)) U = 0 := by
  obtain ⟨κ, V_mode, _hκ_nn, _hκ_le, hpol, hnorm, hproj⟩ := linkStaple_decomp_update hge2 U e
  let U_ext : ℝ :=
    ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D L => p ∉ (WilsonPolymer.sourceFaces {e})),
      halfTrace (plaquetteHolonomy U p)
  let S_ext : ℝ := -β * ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D L => p ∉ (WilsonPolymer.sourceFaces {e})),
    (1 - halfTrace (plaquetteHolonomy U p)) - β * (((WilsonPolymer.sourceFaces {e})).card : ℝ)
  have hsplice_eq : ∀ W : GaugeConfig 2 L, spliceConfig {e} W U = Function.update U e (W e) := by
    intro W; funext e'
    by_cases h : e' = e
    · subst h; simp [spliceConfig, Finset.piecewise]
    · simp [spliceConfig, Finset.piecewise, h]
  have hUtot_upd (g : SUN 2) :
      totalPlaquetteTrace (Function.update U e g) =
        U_ext + κ * halfTrace (g * V_mode⁻¹) := by
    rw [totalPlaquetteTrace_update_split U e g, hproj]
  have hboltz : ∀ g : SUN 2,
      boltzmannWeight β (Function.update U e g) =
        Real.exp S_ext * Real.exp ((β * κ) * halfTrace (g * V_mode⁻¹)) := by
    intro g
    rw [singleton_update_boltzmann hge2 β e U g, stapleWeight_polar hpol]
    rfl
  have hmp_ev : MeasurePreserving (fun W : GaugeConfig 2 L => W e) (configHaar 2 L) (sunHaar 2) :=
    MeasureTheory.measurePreserving_eval (fun _ : Link4D L => sunHaar 2) e
  unfold blockHeatBath
  simp_rw [hsplice_eq]
  suffices hnum_zero :
      (∫ W : GaugeConfig 2 L,
        boltzmannWeight β (Function.update U e (W e)) *
          ((a₁ + β * (a₀ + a₁ * totalPlaquetteTrace (Function.update U e (W e)))) *
              linkForceSq (Function.update U e (W e)) e -
            3 * linkStapleProj (Function.update U e (W e)) e *
              (a₀ + a₁ * totalPlaquetteTrace (Function.update U e (W e))))
          ∂(configHaar 2 L)) = 0 by
    rw [hnum_zero, zero_div]
  let c₀ : ℝ := κ * (a₀ + a₁ * U_ext)
  let c₁ : ℝ := a₁ * κ ^ 2
  let K : ℝ := β * κ
  have hrew_int : ∀ g : SUN 2,
      boltzmannWeight β (Function.update U e g) *
        ((a₁ + β * (a₀ + a₁ * totalPlaquetteTrace (Function.update U e g))) *
            linkForceSq (Function.update U e g) e -
          3 * linkStapleProj (Function.update U e g) e *
            (a₀ + a₁ * totalPlaquetteTrace (Function.update U e g))) =
      Real.exp S_ext *
        (((c₁ + K * (c₀ + c₁ * halfTrace (g * V_mode⁻¹))) *
            (1 - (halfTrace (g * V_mode⁻¹)) ^ 2) -
          3 * halfTrace (g * V_mode⁻¹) * (c₀ + c₁ * halfTrace (g * V_mode⁻¹))) *
          Real.exp (K * halfTrace (g * V_mode⁻¹))) := by
    intro g
    unfold linkForceSq
    rw [hboltz g, hUtot_upd g, hnorm g, hproj g]
    dsimp only [c₀, c₁, K]
    ring
  simp_rw [hrew_int]
  rw [integral_const_mul]
  have hc_g : Continuous (fun g : SUN 2 =>
      ((c₁ + K * (c₀ + c₁ * halfTrace (g * V_mode⁻¹))) *
          (1 - (halfTrace (g * V_mode⁻¹)) ^ 2) -
        3 * halfTrace (g * V_mode⁻¹) * (c₀ + c₁ * halfTrace (g * V_mode⁻¹))) *
        Real.exp (K * halfTrace (g * V_mode⁻¹))) := by
    have hu : Continuous (fun g : SUN 2 => halfTrace (g * V_mode⁻¹)) :=
      continuous_halfTrace.comp (continuous_mul_const V_mode⁻¹)
    exact ((((continuous_const.add (continuous_const.mul
      (continuous_const.add (continuous_const.mul hu)))).mul
      (continuous_const.sub (hu.pow 2))).sub
      ((continuous_const.mul hu).mul (continuous_const.add (continuous_const.mul hu)))).mul
      (Real.continuous_exp.comp (continuous_const.mul hu)))
  have hev_eq : (∫ W : GaugeConfig 2 L,
        ((c₁ + K * (c₀ + c₁ * halfTrace (W e * V_mode⁻¹))) *
            (1 - (halfTrace (W e * V_mode⁻¹)) ^ 2) -
          3 * halfTrace (W e * V_mode⁻¹) * (c₀ + c₁ * halfTrace (W e * V_mode⁻¹))) *
          Real.exp (K * halfTrace (W e * V_mode⁻¹)) ∂(configHaar 2 L)) =
      ∫ g : SUN 2,
        ((c₁ + K * (c₀ + c₁ * halfTrace (g * V_mode⁻¹))) *
            (1 - (halfTrace (g * V_mode⁻¹)) ^ 2) -
          3 * halfTrace (g * V_mode⁻¹) * (c₀ + c₁ * halfTrace (g * V_mode⁻¹))) *
          Real.exp (K * halfTrace (g * V_mode⁻¹)) ∂(sunHaar 2) := by
    rw [← hmp_ev.map_eq, integral_map (measurable_pi_apply e).aemeasurable
      hc_g.aestronglyMeasurable]
  rw [hev_eq, su2_haar_dysonSchwinger_affine K c₀ c₁ V_mode, mul_zero]

/-- **Exact Single-Link 4D `SU(2)` Dyson–Schwinger Equation of State on `wilsonMeasure 2 L β`**:
For every `β : ℝ` and every link `e : Link4D L` on a 4D periodic torus (`∀ μ, 2 ≤ L μ`),
`3 * ∫ U, linkStapleProj U e ∂(wilsonMeasure 2 L β) = β * ∫ U, linkForceSq U e ∂(wilsonMeasure 2 L β)`. -/
theorem su2_wilsonMeasure_dysonSchwinger_link {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (β : ℝ) (e : Link4D L) :
    3 * (∫ U, linkStapleProj U e ∂(wilsonMeasure 2 L β)) =
      β * (∫ U, linkForceSq U e ∂(wilsonMeasure 2 L β)) := by
  let F : GaugeConfig 2 L → ℝ := fun X =>
    (0 + β * (1 + 0 * totalPlaquetteTrace X)) * linkForceSq X e -
      3 * linkStapleProj X e * (1 + 0 * totalPlaquetteTrace X)
  have hF_c : Continuous F := by
    dsimp only [F]
    exact (((continuous_const.add (continuous_const.mul
      (continuous_const.add (continuous_const.mul continuous_totalPlaquetteTrace)))).mul
      (continuous_linkForceSq e)).sub
      ((continuous_const.mul (continuous_linkStapleProj e)).mul
        (continuous_const.add (continuous_const.mul continuous_totalPlaquetteTrace))))
  have hzero : ∫ U, F U ∂(wilsonMeasure 2 L β) = 0 := by
    rw [← integral_wilsonMeasure_blockHeatBath 2 β {e} hF_c]
    dsimp only [F]
    simp_rw [su2_blockHeatBath_dysonSchwinger_affine hge2 β 1 0 e]
    simp only [integral_zero]
  have hF_simp : F = fun X : GaugeConfig 2 L => β * linkForceSq X e - 3 * linkStapleProj X e := by
    funext X; dsimp only [F]; ring
  rw [hF_simp] at hzero
  have hi1 : Integrable (fun X : GaugeConfig 2 L => β * linkForceSq X e) (wilsonMeasure 2 L β) :=
    (continuous_const.mul (continuous_linkForceSq e)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun X : GaugeConfig 2 L => 3 * linkStapleProj X e) (wilsonMeasure 2 L β) :=
    (continuous_const.mul (continuous_linkStapleProj e)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub hi1 hi2, integral_const_mul, integral_const_mul] at hzero
  linarith

/-- **Exact Global 4D `SU(2)` Dyson–Schwinger Equation of State on `wilsonMeasure 2 L β`**:
For every `β : ℝ` on any 4D periodic torus (`∀ μ, 2 ≤ L μ`),
`12 * ∫ U, totalPlaquetteTrace U ∂(wilsonMeasure 2 L β) = β * ∫ U, totalForceSq U ∂(wilsonMeasure 2 L β)`. -/
theorem su2_wilsonMeasure_dysonSchwinger_global {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (β : ℝ) :
    12 * (∫ U, totalPlaquetteTrace U ∂(wilsonMeasure 2 L β)) =
      β * (∫ U, totalForceSq U ∂(wilsonMeasure 2 L β)) := by
  have hsum_links : ∑ e : Link4D L, (3 * ∫ U, linkStapleProj U e ∂(wilsonMeasure 2 L β)) =
      ∑ e : Link4D L, (β * ∫ U, linkForceSq U e ∂(wilsonMeasure 2 L β)) :=
    Finset.sum_congr rfl fun e _ => su2_wilsonMeasure_dysonSchwinger_link hge2 β e
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum_links
  have hi_proj (e : Link4D L) : Integrable (fun U => linkStapleProj U e) (wilsonMeasure 2 L β) :=
    (continuous_linkStapleProj e).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi_force (e : Link4D L) : Integrable (fun U => linkForceSq U e) (wilsonMeasure 2 L β) :=
    (continuous_linkForceSq e).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_finsetSum Finset.univ fun e _ => hi_proj e,
    ← integral_finsetSum Finset.univ fun e _ => hi_force e] at hsum_links
  have hproj_eq : (fun U : GaugeConfig 2 L => ∑ e : Link4D L, linkStapleProj U e) =
      fun U => 4 * totalPlaquetteTrace U := by
    funext U; exact sum_linkStapleProj_eq hge2 U
  have hforce_eq : (fun U : GaugeConfig 2 L => ∑ e : Link4D L, linkForceSq U e) =
      totalForceSq := rfl
  rw [hproj_eq, hforce_eq, integral_const_mul] at hsum_links
  linarith

/-- **Exact Second-Order 4D `SU(2)` Dyson–Schwinger Specific-Heat / Action-Variance Identity**:
On any 4D periodic torus (`∀ μ, 2 ≤ L μ`) and at every coupling `β : ℝ`,
`12 * Var_μ(S₁) = ∫ totalForceSq ∂μ + β * Cov_μ(totalPlaquetteTrace, totalForceSq)`. -/
theorem su2_wilsonMeasure_dysonSchwinger_variance {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (β : ℝ) :
    let μ := wilsonMeasure 2 L β
    let s_mean := ∫ V, wilsonAction 1 V ∂μ
    let u_mean := ∫ V, totalPlaquetteTrace V ∂μ
    12 * (∫ U, (wilsonAction 1 U - s_mean) ^ 2 ∂μ) =
      (∫ U, totalForceSq U ∂μ) +
        β * (∫ U, (totalPlaquetteTrace U - u_mean) * totalForceSq U ∂μ) := by
  intro μ s_mean u_mean
  have hlink (e : Link4D L) :
      3 * (∫ U, linkStapleProj U e * (totalPlaquetteTrace U - u_mean) ∂μ) =
        ∫ U, (1 + β * (totalPlaquetteTrace U - u_mean)) * linkForceSq U e ∂μ := by
    let F : GaugeConfig 2 L → ℝ := fun X =>
      (1 + β * (-u_mean + 1 * totalPlaquetteTrace X)) * linkForceSq X e -
        3 * linkStapleProj X e * (-u_mean + 1 * totalPlaquetteTrace X)
    have hF_c : Continuous F := by
      dsimp only [F]
      exact (((continuous_const.add (continuous_const.mul
        (continuous_const.add (continuous_const.mul continuous_totalPlaquetteTrace)))).mul
        (continuous_linkForceSq e)).sub
        ((continuous_const.mul (continuous_linkStapleProj e)).mul
          (continuous_const.add (continuous_const.mul continuous_totalPlaquetteTrace))))
    have hzero : ∫ U, F U ∂μ = 0 := by
      dsimp only [μ]
      rw [← integral_wilsonMeasure_blockHeatBath 2 β {e} hF_c]
      dsimp only [F]
      simp_rw [su2_blockHeatBath_dysonSchwinger_affine hge2 β (-u_mean) 1 e]
      simp only [integral_zero]
    have hF_eq : F = fun X : GaugeConfig 2 L =>
        (1 + β * (totalPlaquetteTrace X - u_mean)) * linkForceSq X e -
          3 * (linkStapleProj X e * (totalPlaquetteTrace X - u_mean)) := by
      funext X; dsimp only [F]; ring
    rw [hF_eq] at hzero
    have hi1 : Integrable (fun X : GaugeConfig 2 L =>
        (1 + β * (totalPlaquetteTrace X - u_mean)) * linkForceSq X e) μ :=
      ((continuous_const.add (continuous_const.mul
        (continuous_totalPlaquetteTrace.sub continuous_const))).mul
        (continuous_linkForceSq e)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun X : GaugeConfig 2 L =>
        3 * (linkStapleProj X e * (totalPlaquetteTrace X - u_mean))) μ :=
      (continuous_const.mul ((continuous_linkStapleProj e).mul
        (continuous_totalPlaquetteTrace.sub continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_sub hi1 hi2, integral_const_mul] at hzero
    linarith
  have hsum : ∑ e : Link4D L,
        (3 * ∫ U, linkStapleProj U e * (totalPlaquetteTrace U - u_mean) ∂μ) =
      ∑ e : Link4D L,
        ∫ U, (1 + β * (totalPlaquetteTrace U - u_mean)) * linkForceSq U e ∂μ :=
    Finset.sum_congr rfl fun e _ => hlink e
  rw [← Finset.mul_sum] at hsum
  have hi_L (e : Link4D L) : Integrable (fun U : GaugeConfig 2 L =>
      linkStapleProj U e * (totalPlaquetteTrace U - u_mean)) μ :=
    ((continuous_linkStapleProj e).mul
      (continuous_totalPlaquetteTrace.sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi_R (e : Link4D L) : Integrable (fun U : GaugeConfig 2 L =>
      (1 + β * (totalPlaquetteTrace U - u_mean)) * linkForceSq U e) μ :=
    ((continuous_const.add (continuous_const.mul
      (continuous_totalPlaquetteTrace.sub continuous_const))).mul
      (continuous_linkForceSq e)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_finsetSum Finset.univ fun e _ => hi_L e,
    ← integral_finsetSum Finset.univ fun e _ => hi_R e] at hsum
  have hL_eq : (fun U : GaugeConfig 2 L =>
        ∑ e : Link4D L, linkStapleProj U e * (totalPlaquetteTrace U - u_mean)) =
      fun U => 4 * totalPlaquetteTrace U * (totalPlaquetteTrace U - u_mean) := by
    funext U
    rw [← Finset.sum_mul, sum_linkStapleProj_eq hge2 U]
  have hR_eq : (fun U : GaugeConfig 2 L =>
        ∑ e : Link4D L, (1 + β * (totalPlaquetteTrace U - u_mean)) * linkForceSq U e) =
      fun U => totalForceSq U + β * ((totalPlaquetteTrace U - u_mean) * totalForceSq U) := by
    funext U
    rw [← Finset.mul_sum]
    change (1 + β * (totalPlaquetteTrace U - u_mean)) * totalForceSq U = _
    ring
  rw [hL_eq, hR_eq] at hsum
  have hi_utot : Integrable (totalPlaquetteTrace (L := L)) μ :=
    continuous_totalPlaquetteTrace.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi_force : Integrable (totalForceSq (L := L)) μ :=
    continuous_totalForceSq.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi_cov : Integrable (fun U : GaugeConfig 2 L =>
      (totalPlaquetteTrace U - u_mean) * totalForceSq U) μ :=
    ((continuous_totalPlaquetteTrace.sub continuous_const).mul
      continuous_totalForceSq).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add hi_force (hi_cov.const_mul β), integral_const_mul] at hsum
  -- Relate `∫ 4 * U_tot * (U_tot - u_mean)` to `4 * ∫ (S₁ - s_mean)²`:
  have hmean_rel : s_mean = (Fintype.card (Plaquette4D L) : ℝ) - u_mean := by
    dsimp only [s_mean, u_mean]
    have hpt : (fun V : GaugeConfig 2 L => wilsonAction 1 V) =
        fun V => (Fintype.card (Plaquette4D L) : ℝ) - totalPlaquetteTrace V :=
      funext wilsonAction_one_eq_card_sub_totalPlaquetteTrace
    rw [hpt, integral_sub (integrable_const _) hi_utot]
    have : IsProbabilityMeasure μ := instIsProbabilityMeasureWilsonMeasure 2 L β
    simp
  have hvar_eq : (∫ U, 4 * totalPlaquetteTrace U * (totalPlaquetteTrace U - u_mean) ∂μ) =
      4 * ∫ U, (wilsonAction 1 U - s_mean) ^ 2 ∂μ := by
    have hsq_pt : (fun U : GaugeConfig 2 L => (wilsonAction 1 U - s_mean) ^ 2) =
        fun U => totalPlaquetteTrace U * (totalPlaquetteTrace U - u_mean) -
          u_mean * (totalPlaquetteTrace U - u_mean) := by
      funext U
      rw [wilsonAction_one_eq_card_sub_totalPlaquetteTrace U, hmean_rel]
      ring
    have hi_term1 : Integrable (fun U : GaugeConfig 2 L =>
        totalPlaquetteTrace U * (totalPlaquetteTrace U - u_mean)) μ :=
      (continuous_totalPlaquetteTrace.mul
        (continuous_totalPlaquetteTrace.sub continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi_term2 : Integrable (fun U : GaugeConfig 2 L =>
        u_mean * (totalPlaquetteTrace U - u_mean)) μ :=
      (continuous_const.mul
        (continuous_totalPlaquetteTrace.sub continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsub_zero : ∫ U, (totalPlaquetteTrace U - u_mean) ∂μ = 0 := by
      rw [integral_sub hi_utot (integrable_const u_mean)]
      have : IsProbabilityMeasure μ := instIsProbabilityMeasureWilsonMeasure 2 L β
      simp [u_mean]
    rw [hsq_pt, integral_sub hi_term1 hi_term2, integral_const_mul, hsub_zero, mul_zero, sub_zero,
      ← integral_const_mul]
    congr 1; funext U; ring
  rw [hvar_eq] at hsum
  linarith


end TruthMines.Core.MeasureTheory.GaugeTheory
