module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonHeatBath.HaarIBP
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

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
`∑ e : Link4D L, ∑ p ∈ incidentPlaquettes e, f p = 4 * ∑ p : Plaquette4D L, f p`. -/
theorem sum_incidentPlaquettes_eq_four_mul {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (f : Plaquette4D L → ℝ) :
    (∑ e : Link4D L, ∑ p ∈ incidentPlaquettes e, f p) =
      4 * ∑ p : Plaquette4D L, f p := by
  have hrew : ∀ e : Link4D L,
      (∑ p ∈ incidentPlaquettes e, f p) =
        ∑ p : Plaquette4D L, if e ∈ plaquetteEdgeSet p then f p else 0 := by
    intro e
    unfold incidentPlaquettes
    rw [Finset.sum_filter]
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
  ∑ p ∈ incidentPlaquettes e, halfTrace (plaquetteHolonomy U p)

theorem continuous_linkStapleProj {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (e : Link4D L) :
    Continuous (fun U : GaugeConfig 2 L => linkStapleProj U e) :=
  continuous_finsetSum _ fun p _ =>
    continuous_halfTrace.comp (continuous_plaquetteHolonomy p)

theorem sum_linkStapleProj_eq {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (U : GaugeConfig 2 L) :
    (∑ e : Link4D L, linkStapleProj U e) = 4 * totalPlaquetteTrace U :=
  sum_incidentPlaquettes_eq_four_mul hge2 (fun p => halfTrace (plaquetteHolonomy U p))

/-- Matrix staple sum `∑_{p ∋ e} stapleOfPlaquette U e p` and its squared quaternion norm
`κ_e(U)² = ‖M₀₀‖² + ‖M₀₁‖²`. -/
noncomputable def linkStapleMatrix {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig 2 L) (e : Link4D L) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ p ∈ incidentPlaquettes e, (stapleOfPlaquette U e p).1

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
      ∑ p ∈ incidentPlaquettes e, (stapleOfPlaquette U e p).1) :=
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

private theorem stapleOfPlaquette_update_self {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (U : GaugeConfig 2 L) (e : Link4D L) (g : SUN 2)
    {p : Plaquette4D L} (hp : p ∈ incidentPlaquettes e) :
    stapleOfPlaquette (Function.update U e g) e p = stapleOfPlaquette U e p := by
  rw [incidentPlaquettes, Finset.mem_filter] at hp
  have hp_mem := hp.2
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
  simp only [plaquetteEdgeSet_eq_boundary, Finset.mem_insert, Finset.mem_singleton] at hp_mem
  rcases hp_mem with rfl | rfl | rfl | rfl
  · unfold stapleOfPlaquette; dsimp only; simp only [↓reduceIte]
    rw [Function.update_of_ne h12.symm, Function.update_of_ne h13.symm,
      Function.update_of_ne h14.symm]
  · unfold stapleOfPlaquette; dsimp only; simp only [h12.symm, ↓reduceIte]
    rw [Function.update_of_ne h23.symm, Function.update_of_ne h24.symm, Function.update_of_ne h12]
  · unfold stapleOfPlaquette; dsimp only; simp only [h13.symm, h23.symm, ↓reduceIte]
    rw [Function.update_of_ne h23, Function.update_of_ne h13, Function.update_of_ne h34.symm]
  · unfold stapleOfPlaquette; dsimp only; simp only [h14.symm, h24.symm, h34.symm, ↓reduceIte]
    rw [Function.update_of_ne h34, Function.update_of_ne h24, Function.update_of_ne h14]

/-- Exact single-link staple decomposition: for any `U : GaugeConfig 2 L` and `e : Link4D L`
(`∀ μ, 2 ≤ L μ`), there exist `0 ≤ κ ≤ (incidentPlaquettes e).card` and `V_mode : SUN 2` such that
for **every** `g : SUN 2`,
`linkStapleNormSq (update U e g) e = κ²` and
`linkStapleProj (update U e g) e = κ * halfTrace (g * V_mode⁻¹)`. -/
private theorem linkStaple_decomp_update {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (U : GaugeConfig 2 L) (e : Link4D L) :
    ∃ (κ : ℝ) (V_mode : SUN 2),
      0 ≤ κ ∧ κ ≤ ((incidentPlaquettes e).card : ℝ) ∧
        (∀ g : SUN 2, linkStapleNormSq (Function.update U e g) e = κ ^ 2) ∧
        (∀ g : SUN 2,
          linkStapleProj (Function.update U e g) e = κ * halfTrace (g * V_mode⁻¹)) := by
  obtain ⟨κ, M_dir, hκ_nn, hκ_le, hsum⟩ :=
    su2_sum_eq_norm_smul (incidentPlaquettes e) (stapleOfPlaquette U e)
  let V_mode : SUN 2 := M_dir⁻¹
  refine ⟨κ, V_mode, hκ_nn, hκ_le, ?_, ?_⟩
  · intro g
    unfold linkStapleNormSq linkStapleMatrix
    have hmat_eq : (∑ p ∈ incidentPlaquettes e, (stapleOfPlaquette (Function.update U e g) e p).1) =
        (κ : ℂ) • M_dir.1 := by
      rw [← hsum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [stapleOfPlaquette_update_self hge2 U e g hp]
    rw [hmat_eq]
    simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hκ_nn, mul_pow, ← mul_add, (sun2_entries_eq M_dir).2.2, mul_one]
  · intro g
    unfold linkStapleProj halfTrace
    rw [← Finset.sum_div]
    have htr_eq : (∑ p ∈ incidentPlaquettes e,
        (plaquetteHolonomy (Function.update U e g) p).1.trace.re) =
        (g.1 * ∑ p ∈ incidentPlaquettes e, (stapleOfPlaquette U e p).1).trace.re := by
      calc
        (∑ p ∈ incidentPlaquettes e,
            (plaquetteHolonomy (Function.update U e g) p).1.trace.re)
            = ∑ p ∈ incidentPlaquettes e, (g.1 * (stapleOfPlaquette U e p).1).trace.re :=
              Finset.sum_congr rfl fun p hp => trace_re_plaquetteHolonomy_update hge2 U e g hp
        _ = (g.1 * ∑ p ∈ incidentPlaquettes e, (stapleOfPlaquette U e p).1).trace.re := by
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
      (∑ p ∈ Finset.univ.filter (fun p : Plaquette4D L => p ∉ incidentPlaquettes e),
        halfTrace (plaquetteHolonomy U p)) + linkStapleProj (Function.update U e g) e := by
  let U_ext : ℝ := ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D L => p ∉ incidentPlaquettes e),
    halfTrace (plaquetteHolonomy U p)
  change _ = U_ext + _
  unfold totalPlaquetteTrace
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Plaquette4D L)))
    (p := fun p => p ∈ incidentPlaquettes e)
    (f := fun p => halfTrace (plaquetteHolonomy (Function.update U e g) p))).symm
  have hfilt : Finset.univ.filter (fun p => p ∈ incidentPlaquettes e) = incidentPlaquettes e := by
    ext p; simp
  rw [hfilt] at hsplit
  rw [hsplit]
  have hnon_inc : ∑ p ∈ Finset.univ.filter (fun p => p ∉ incidentPlaquettes e),
      halfTrace (plaquetteHolonomy (Function.update U e g) p) = U_ext := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_filter] at hp
    have hnot : e ∉ plaquetteEdgeSet p := fun he =>
      hp.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ p, he⟩)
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
  obtain ⟨κ, V, _, _, hn, hp⟩ := linkStaple_decomp_update hge2 U e
  let M := U e * V⁻¹
  let C : ℝ := ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D L => p ∉ incidentPlaquettes e),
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

/-- **Pointwise Nonnegativity and Linear Action Bound on the Global Color-Force Sum
(`0 ≤ totalForceSq U ≤ 48 * wilsonAction 1 U`)**:
At **every** gauge configuration `U : GaugeConfig 2 L` on any 4D periodic torus (`∀ μ, 2 ≤ L μ`),
`0 ≤ linkForceSq U e` for every link `e`, and `0 ≤ totalForceSq U ≤ 48 * wilsonAction 1 U`. -/
theorem totalForceSq_bounds_wilsonAction {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (U : GaugeConfig 2 L) :
    (∀ e : Link4D L, 0 ≤ linkForceSq U e) ∧
      0 ≤ totalForceSq U ∧ totalForceSq U ≤ 48 * wilsonAction 1 U := by
  have hlink : ∀ e : Link4D L,
      0 ≤ linkForceSq U e ∧
        linkForceSq U e ≤ 12 * (∑ p ∈ incidentPlaquettes e,
          (1 - halfTrace (plaquetteHolonomy U p))) := by
    intro e
    obtain ⟨κ, V_mode, hκ_nn, hκ_le, hnorm, hproj⟩ := linkStaple_decomp_update hge2 U e
    have hU : Function.update U e (U e) = U := Function.update_eq_self e U
    have hn_eq : linkStapleNormSq U e = κ ^ 2 := by simpa [hU] using hnorm (U e)
    have hp_eq : linkStapleProj U e = κ * halfTrace (U e * V_mode⁻¹) := by
      simpa [hU] using hproj (U e)
    have hu_abs : |halfTrace (U e * V_mode⁻¹)| ≤ 1 := abs_halfTrace_le_one _
    have hu_sq : (halfTrace (U e * V_mode⁻¹)) ^ 2 ≤ 1 := by
      nlinarith [abs_le.mp hu_abs]
    have hnn : 0 ≤ linkForceSq U e := by
      unfold linkForceSq
      rw [hn_eq, hp_eq]
      nlinarith [sq_nonneg κ]
    let m : ℝ := ((incidentPlaquettes e).card : ℝ)
    have hm_le6 : m ≤ 6 := Nat.cast_le.mpr (card_incidentPlaquettes_le_six e)
    have hsum_def : ∑ p ∈ incidentPlaquettes e, (1 - halfTrace (plaquetteHolonomy U p)) =
        m - linkStapleProj U e := by
      unfold linkStapleProj
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hm_sub_nn : 0 ≤ m - linkStapleProj U e := by
      rw [← hsum_def]
      refine Finset.sum_nonneg fun p _ => ?_
      have hb := abs_le.mp (abs_halfTrace_le_one (plaquetteHolonomy U p))
      linarith
    have hub : linkForceSq U e ≤ 12 * (m - linkStapleProj U e) := by
      unfold linkForceSq
      rw [hn_eq]
      have h1 : κ ^ 2 - (linkStapleProj U e) ^ 2 ≤ 2 * m * (m - linkStapleProj U e) := by
        have hκ_sq : κ ^ 2 ≤ m ^ 2 := by nlinarith
        nlinarith [sq_nonneg (m - linkStapleProj U e)]
      nlinarith
    rw [hsum_def]
    exact ⟨hnn, hub⟩
  refine ⟨fun e => (hlink e).1, Finset.sum_nonneg fun e _ => (hlink e).1, ?_⟩
  calc
    totalForceSq U = ∑ e : Link4D L, linkForceSq U e := rfl
    _ ≤ ∑ e : Link4D L, 12 * ∑ p ∈ incidentPlaquettes e,
          (1 - halfTrace (plaquetteHolonomy U p)) :=
        Finset.sum_le_sum fun e _ => (hlink e).2
    _ = 12 * ∑ e : Link4D L, ∑ p ∈ incidentPlaquettes e,
          (1 - halfTrace (plaquetteHolonomy U p)) := by rw [← Finset.mul_sum]
    _ = 12 * (4 * ∑ p : Plaquette4D L, (1 - halfTrace (plaquetteHolonomy U p))) := by
        rw [sum_incidentPlaquettes_eq_four_mul hge2]
    _ = 48 * wilsonAction 1 U := by
        rw [wilsonAction_one_eq_card_sub_totalPlaquetteTrace]
        unfold totalPlaquetteTrace
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        ring

/-- Unified single-link conditional Dyson–Schwinger identity on `blockHeatBath 2 β {e}` (`∀ μ, 2 ≤ L μ`,
arbitrary `β a₀ a₁ : ℝ`):
`blockHeatBath 2 β {e} (fun X => (a₁ + β * (a₀ + a₁ * U_tot X)) * linkForceSq X e - 3 * linkStapleProj X e * (a₀ + a₁ * U_tot X)) U = 0`. -/
theorem su2_blockHeatBath_dysonSchwinger_affine {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (β a₀ a₁ : ℝ) (e : Link4D L) (U : GaugeConfig 2 L) :
    blockHeatBath 2 β {e}
      (fun X =>
        (a₁ + β * (a₀ + a₁ * totalPlaquetteTrace X)) * linkForceSq X e -
          3 * linkStapleProj X e * (a₀ + a₁ * totalPlaquetteTrace X)) U = 0 := by
  obtain ⟨κ, V_mode, _hκ_nn, _hκ_le, hnorm, hproj⟩ := linkStaple_decomp_update hge2 U e
  let U_ext : ℝ :=
    ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D L => p ∉ incidentPlaquettes e),
      halfTrace (plaquetteHolonomy U p)
  let S_ext : ℝ := -β * ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D L => p ∉ incidentPlaquettes e),
    (1 - halfTrace (plaquetteHolonomy U p)) - β * ((incidentPlaquettes e).card : ℝ)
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
    have hw_mul : wilsonAction β (Function.update U e g) =
        β * wilsonAction 1 (Function.update U e g) := by
      unfold wilsonAction; simp [one_mul]
    unfold boltzmannWeight
    rw [hw_mul, wilsonAction_one_eq_card_sub_totalPlaquetteTrace, hUtot_upd g,
      ← Real.exp_add]
    congr 1
    have hcard_split : (Fintype.card (Plaquette4D L) : ℝ) =
        ((incidentPlaquettes e).card : ℝ) +
          ((Finset.univ.filter (fun p : Plaquette4D L => p ∉ incidentPlaquettes e)).card : ℝ) := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Plaquette4D L))) (p := fun p => p ∈ incidentPlaquettes e)
      have hf : Finset.univ.filter (fun p => p ∈ incidentPlaquettes e) = incidentPlaquettes e := by
        ext p; simp
      rw [hf, Finset.card_univ] at h
      exact_mod_cast h.symm
    dsimp only [S_ext, U_ext]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_split]
    ring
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

/-- **Unconditional Non-Perturbative 4D `SU(2)` Wilson Action Lower Bound (`≥ |𝒫| / (1 + 4 β)`)**:
Combining the global Dyson–Schwinger equation of state with `totalForceSq U ≤ 48 * wilsonAction 1 U`
proves that for every `0 ≤ β` and every 4D periodic torus (`∀ μ, 2 ≤ L μ`),
`(Fintype.card (Plaquette4D L) : ℝ) / (1 + 4 * β) ≤ ∫ U, wilsonAction 1 U ∂(wilsonMeasure 2 L β)`. -/
theorem su2_wilsonMeasure_action_ge {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) {β : ℝ} (hβ : 0 ≤ β) :
    (Fintype.card (Plaquette4D L) : ℝ) / (1 + 4 * β) ≤
      ∫ U, wilsonAction 1 U ∂(wilsonMeasure 2 L β) := by
  have hds := su2_wilsonMeasure_dysonSchwinger_global hge2 β
  have hi_act : Integrable (fun U : GaugeConfig 2 L => wilsonAction 1 U) (wilsonMeasure 2 L β) :=
    (continuous_wilsonAction 1).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi_utot : Integrable (totalPlaquetteTrace (L := L)) (wilsonMeasure 2 L β) :=
    continuous_totalPlaquetteTrace.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi_force : Integrable (totalForceSq (L := L)) (wilsonMeasure 2 L β) :=
    continuous_totalForceSq.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hforce_le : ∫ U, totalForceSq U ∂(wilsonMeasure 2 L β) ≤
      48 * ∫ U, wilsonAction 1 U ∂(wilsonMeasure 2 L β) := by
    rw [← integral_const_mul]
    exact integral_mono hi_force (hi_act.const_mul 48) fun U =>
      (totalForceSq_bounds_wilsonAction hge2 U).2.2
  have hutot_eq : ∫ U, totalPlaquetteTrace U ∂(wilsonMeasure 2 L β) =
      (Fintype.card (Plaquette4D L) : ℝ) - ∫ U, wilsonAction 1 U ∂(wilsonMeasure 2 L β) := by
    have hpt : (fun U : GaugeConfig 2 L => wilsonAction 1 U) =
        fun U => (Fintype.card (Plaquette4D L) : ℝ) - totalPlaquetteTrace U :=
      funext wilsonAction_one_eq_card_sub_totalPlaquetteTrace
    have hint := congrArg (fun f => ∫ U, f U ∂(wilsonMeasure 2 L β)) hpt
    dsimp only at hint
    rw [integral_sub (integrable_const _) hi_utot] at hint
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      one_mul] at hint
    linarith
  have hmul : β * ∫ U, totalForceSq U ∂(wilsonMeasure 2 L β) ≤
      48 * β * ∫ U, wilsonAction 1 U ∂(wilsonMeasure 2 L β) := by
    nlinarith
  have hden : 0 < 1 + 4 * β := by linarith
  rw [div_le_iff₀ hden]
  nlinarith [hds, hutot_eq, hmul]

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

/-- **Conditional Exclusion of `Θ(L⁸)` Latent-Heat Specific-Heat Blowup Under Nonpositive Force-Trace
Covariance**:
Whenever `0 < β` and `β * Cov_μ(totalPlaquetteTrace, totalForceSq) ≤ 0` (the weak-coupling /
negative action-force correlation regime), the total action variance satisfies
`Var_μ(S₁) ≤ (1 / 12) * ∫ totalForceSq ∂μ ≤ |𝒫| / β = O(L⁴)`. -/
theorem su2_wilsonMeasure_var_action_le_of_nonpos_cov {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) {β : ℝ} (hβ : 0 < β)
    (hcov : β * (∫ U, (totalPlaquetteTrace U -
        ∫ V, totalPlaquetteTrace V ∂(wilsonMeasure 2 L β)) *
        totalForceSq U ∂(wilsonMeasure 2 L β)) ≤ 0) :
    let μ := wilsonMeasure 2 L β
    let s_mean := ∫ V, wilsonAction 1 V ∂μ
    (∫ U, (wilsonAction 1 U - s_mean) ^ 2 ∂μ) ≤ (1 / 12 : ℝ) * (∫ U, totalForceSq U ∂μ) ∧
      (∫ U, (wilsonAction 1 U - s_mean) ^ 2 ∂μ) ≤ (Fintype.card (Plaquette4D L) : ℝ) / β := by
  intro μ s_mean
  have hvar := su2_wilsonMeasure_dysonSchwinger_variance hge2 β
  dsimp only at hvar
  have h1 : (∫ U, (wilsonAction 1 U - s_mean) ^ 2 ∂μ) ≤
      (1 / 12 : ℝ) * (∫ U, totalForceSq U ∂μ) := by
    linarith
  refine ⟨h1, h1.trans ?_⟩
  have hds := su2_wilsonMeasure_dysonSchwinger_global hge2 β
  have hi_utot : Integrable (totalPlaquetteTrace (L := L)) μ :=
    continuous_totalPlaquetteTrace.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hutot_le : ∫ U, totalPlaquetteTrace U ∂μ ≤ (Fintype.card (Plaquette4D L) : ℝ) := by
    have : IsProbabilityMeasure μ := instIsProbabilityMeasureWilsonMeasure 2 L β
    calc
      ∫ U, totalPlaquetteTrace U ∂μ
          ≤ ∫ _U, (Fintype.card (Plaquette4D L) : ℝ) ∂μ := by
            refine integral_mono hi_utot (integrable_const _) fun U => ?_
            unfold totalPlaquetteTrace
            calc
              ∑ p : Plaquette4D L, halfTrace (plaquetteHolonomy U p)
                  ≤ ∑ _p : Plaquette4D L, (1 : ℝ) :=
                    Finset.sum_le_sum fun p _ => (abs_le.mp (abs_halfTrace_le_one _)).2
              _ = (Fintype.card (Plaquette4D L) : ℝ) := by simp
      _ = (Fintype.card (Plaquette4D L) : ℝ) := by simp
  rw [le_div_iff₀ hβ]
  nlinarith [hds, hutot_le]

/-- Single-link `blockHeatBath 2 β {e}` representation on `sunHaar 2` as an `SU(2)` von Mises–Fisher
expectation with concentration `0 ≤ κ ≤ 6`. -/
theorem su2_singleton_blockHeatBath_eq_vmf {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (β : ℝ) (e : Link4D L) (U : GaugeConfig 2 L) :
    ∃ (κ : ℝ) (V_mode : SUN 2), 0 ≤ κ ∧ κ ≤ 6 ∧
      ∀ {φ : SUN 2 → ℝ}, Continuous φ →
        blockHeatBath 2 β {e} (fun X => φ (X e)) U =
          (∫ g : SUN 2, φ g * Real.exp ((β * κ) * halfTrace (g * V_mode⁻¹)) ∂(sunHaar 2)) /
            (∫ g : SUN 2, Real.exp ((β * κ) * halfTrace (g * V_mode⁻¹)) ∂(sunHaar 2)) := by
  obtain ⟨κ, M_dir, hκ_nn, hκ_card, hstaple_sum⟩ :=
    su2_sum_eq_norm_smul (incidentPlaquettes e) (stapleOfPlaquette U e)
  have hκ_le6 : κ ≤ 6 := hκ_card.trans (Nat.cast_le.mpr (card_incidentPlaquettes_le_six e))
  let V_mode : SUN 2 := M_dir⁻¹
  refine ⟨κ, V_mode, hκ_nn, hκ_le6, ?_⟩
  intro φ hφ_c
  let S_ext : ℝ := -β * ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D L => p ∉ incidentPlaquettes e),
    (1 - halfTrace (plaquetteHolonomy U p)) - β * ((incidentPlaquettes e).card : ℝ)
  have hsplice_eq : ∀ W : GaugeConfig 2 L, spliceConfig {e} W U = Function.update U e (W e) := by
    intro W; funext e'
    by_cases h : e' = e
    · subst h; simp [spliceConfig, Finset.piecewise]
    · simp [spliceConfig, Finset.piecewise, h]
  have hboltz : ∀ g : SUN 2,
      boltzmannWeight β (Function.update U e g) =
        Real.exp S_ext * Real.exp ((β * κ) * halfTrace (g * V_mode⁻¹)) := by
    intro g
    have hw_mul : wilsonAction β (Function.update U e g) =
        β * wilsonAction 1 (Function.update U e g) := by
      unfold wilsonAction; simp [one_mul]
    unfold boltzmannWeight
    rw [hw_mul, wilsonAction_one_eq_card_sub_totalPlaquetteTrace]
    unfold totalPlaquetteTrace
    have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Plaquette4D L)))
      (p := fun p => p ∈ incidentPlaquettes e)
      (f := fun p => halfTrace (plaquetteHolonomy (Function.update U e g) p))).symm
    have hfilt : Finset.univ.filter (fun p => p ∈ incidentPlaquettes e) = incidentPlaquettes e := by
      ext p; simp
    rw [hfilt] at hsplit
    have hnon_inc : ∑ p ∈ Finset.univ.filter (fun p => p ∉ incidentPlaquettes e),
        halfTrace (plaquetteHolonomy (Function.update U e g) p) =
        ∑ p ∈ Finset.univ.filter (fun p => p ∉ incidentPlaquettes e),
          halfTrace (plaquetteHolonomy U p) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_filter] at hp
      have hnot : e ∉ plaquetteEdgeSet p := fun he =>
        hp.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ p, he⟩)
      rw [WilsonPolymer.plaquetteHolonomy_eq_of_edge_agreement
        (U := Function.update U e g) (V := U) p fun i => by
        let e' := WilsonGradient.plaquetteEdge p i
        have he' : e' ∈ plaquetteEdgeSet p := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
        have hne : e' ≠ e := fun h => hnot (h ▸ he')
        exact Function.update_of_ne hne g U]
    have hinc : ∑ p ∈ incidentPlaquettes e,
        halfTrace (plaquetteHolonomy (Function.update U e g) p) =
        κ * halfTrace (g * V_mode⁻¹) := by
      unfold halfTrace
      rw [← Finset.sum_div]
      have hrew : (∑ p ∈ incidentPlaquettes e,
          (plaquetteHolonomy (Function.update U e g) p).1.trace.re) =
          ∑ p ∈ incidentPlaquettes e, (g.1 * (stapleOfPlaquette U e p).1).trace.re :=
        Finset.sum_congr rfl fun p hp => trace_re_plaquetteHolonomy_update hge2 U e g hp
      rw [hrew]
      have htr_sum : (∑ p ∈ incidentPlaquettes e, (g.1 * (stapleOfPlaquette U e p).1).trace.re) =
          (g.1 * ∑ p ∈ incidentPlaquettes e, (stapleOfPlaquette U e p).1).trace.re := by
        rw [Matrix.mul_sum]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply, Complex.re_sum]
        rw [Finset.sum_comm]
      rw [htr_sum, hstaple_sum]
      have hvm : M_dir = V_mode⁻¹ := by simp [V_mode]
      rw [hvm, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      change (κ * (g.1 * (V_mode⁻¹).1).trace.re) / 2 = κ * ((g.1 * (V_mode⁻¹).1).trace.re / 2)
      ring
    have hcard_split : (Fintype.card (Plaquette4D L) : ℝ) =
        ((incidentPlaquettes e).card : ℝ) +
          ((Finset.univ.filter (fun p : Plaquette4D L => p ∉ incidentPlaquettes e)).card : ℝ) := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Plaquette4D L))) (p := fun p => p ∈ incidentPlaquettes e)
      rw [hfilt, Finset.card_univ] at h
      exact_mod_cast h.symm
    rw [hsplit, hnon_inc, hinc, ← Real.exp_add]
    congr 1
    dsimp only [S_ext]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_split]
    ring
  have hmp_ev : MeasurePreserving (fun W : GaugeConfig 2 L => W e) (configHaar 2 L) (sunHaar 2) :=
    MeasureTheory.measurePreserving_eval (fun _ : Link4D L => sunHaar 2) e
  have hw_c : Continuous (fun g : SUN 2 => Real.exp ((β * κ) * halfTrace (g * V_mode⁻¹))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_halfTrace.comp (continuous_mul_const V_mode⁻¹)))
  unfold blockHeatBath blockPartition
  simp_rw [hsplice_eq, Function.update_self, hboltz]
  have hnum_pt : (fun W : GaugeConfig 2 L =>
      (Real.exp S_ext * Real.exp ((β * κ) * halfTrace (W e * V_mode⁻¹))) * φ (W e)) =
      fun W => Real.exp S_ext * (φ (W e) * Real.exp ((β * κ) * halfTrace (W e * V_mode⁻¹))) := by
    funext W; ring
  rw [hnum_pt, integral_const_mul, integral_const_mul,
    mul_div_mul_left _ _ (Real.exp_pos S_ext).ne']
  have hnum_ev : (∫ W : GaugeConfig 2 L,
      φ (W e) * Real.exp ((β * κ) * halfTrace (W e * V_mode⁻¹)) ∂(configHaar 2 L)) =
      ∫ g : SUN 2, φ g * Real.exp ((β * κ) * halfTrace (g * V_mode⁻¹)) ∂(sunHaar 2) := by
    rw [← hmp_ev.map_eq,
      integral_map (measurable_pi_apply e).aemeasurable (hφ_c.mul hw_c).aestronglyMeasurable]
  have hden_ev : (∫ W : GaugeConfig 2 L,
      Real.exp ((β * κ) * halfTrace (W e * V_mode⁻¹)) ∂(configHaar 2 L)) =
      ∫ g : SUN 2, Real.exp ((β * κ) * halfTrace (g * V_mode⁻¹)) ∂(sunHaar 2) := by
    rw [← hmp_ev.map_eq,
      integral_map (measurable_pi_apply e).aemeasurable hw_c.aestronglyMeasurable]
  rw [hnum_ev, hden_ev]


/-- The marginal of the actual block heat-bath probability kernel on the resampled
link is the normalized von Mises–Fisher measure (the Creutz conditional law).
The assertion is a measure equality, not only a formula for a selected test. -/
theorem su2_singleton_blockHeatBathMeasure_eq_vmf {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (β : ℝ) (e : Link4D L) (U : GaugeConfig 2 L) :
    ∃ (κ : ℝ) (V : SUN 2), 0 ≤ κ ∧ κ ≤ 6 ∧
      Measure.map (fun X : GaugeConfig 2 L => X e) (blockHeatBathMeasure 2 β {e} U) =
        (sunHaar 2).withDensity (fun g => ENNReal.ofReal
          (Real.exp ((β * κ) * halfTrace (g * V⁻¹)) /
            ∫ h : SUN 2, Real.exp ((β * κ) * halfTrace (h * V⁻¹)) ∂(sunHaar 2))) := by
  obtain ⟨κ, V, hn, hle, htest⟩ := su2_singleton_blockHeatBath_eq_vmf hge2 β e U
  refine ⟨κ, V, hn, hle, ?_⟩
  let w : SUN 2 → ℝ := fun g => Real.exp ((β * κ) * halfTrace (g * V⁻¹))
  let Z : ℝ := ∫ h, w h ∂(sunHaar 2)
  have hw : Continuous w := Real.continuous_exp.comp
    (continuous_const.mul (continuous_halfTrace.comp (continuous_mul_const V⁻¹)))
  have hiw : Integrable w (sunHaar 2) :=
    hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZ : 0 < Z := by
    have hlow (g : SUN 2) : Real.exp (-|β * κ|) ≤ w g := by
      apply Real.exp_le_exp.mpr
      have h := abs_mul (β * κ) (halfTrace (g * V⁻¹))
      have h' := mul_le_mul_of_nonneg_left (abs_halfTrace_le_one (g * V⁻¹))
        (abs_nonneg (β * κ))
      linarith [neg_abs_le ((β * κ) * halfTrace (g * V⁻¹))]
    have hm := integral_mono (integrable_const (Real.exp (-|β * κ|))) hiw hlow
    have hc : (∫ _g : SUN 2, Real.exp (-|β * κ|) ∂(sunHaar 2)) =
        Real.exp (-|β * κ|) := by simp [Measure.real, measure_univ]
    exact lt_of_lt_of_le (Real.exp_pos _) (hc ▸ hm)
  let d : SUN 2 → ℝ := fun g => w g / Z
  have hd : Continuous d := hw.div_const Z
  have hdnn (g : SUN 2) : 0 ≤ d g := div_nonneg (Real.exp_pos _).le hZ.le
  have hid : Integrable d (sunHaar 2) :=
    hd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let : IsFiniteMeasure ((sunHaar 2).withDensity (fun g => ENNReal.ofReal (d g))) :=
    isFiniteMeasure_withDensity_ofReal hid.hasFiniteIntegral
  let _ := (blockHeatBathMeasure 2 β {e} U).isFiniteMeasure_map
    (fun X : GaugeConfig 2 L => X e)
  change Measure.map (fun X : GaugeConfig 2 L => X e) _ =
    (sunHaar 2).withDensity (fun g => ENNReal.ofReal (d g))
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let φ : SUN 2 → ℝ := fun g => f g
  have hφ : Continuous φ := f.continuous
  have hEval : Continuous (fun X : GaugeConfig 2 L => X e) := continuous_apply e
  change (∫ g, φ g ∂Measure.map (fun X : GaugeConfig 2 L => X e)
    (blockHeatBathMeasure 2 β {e} U)) =
      ∫ g, φ g ∂(sunHaar 2).withDensity (fun g => ENNReal.ofReal (d g))
  rw [integral_map hEval.measurable.aemeasurable hφ.aestronglyMeasurable]
  rw [integral_blockHeatBathMeasure 2 β {e} U
    (F := fun X => φ (X e)) (hφ.comp hEval)]
  rw [htest hφ]
  have hdm : AEMeasurable (fun g => ENNReal.ofReal (d g)) (sunHaar 2) :=
    (ENNReal.continuous_ofReal.comp hd).aemeasurable
  rw [integral_withDensity_eq_integral_toReal_smul₀ hdm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hdnn _), smul_eq_mul]
  change (∫ g, φ g * w g ∂(sunHaar 2)) / Z = ∫ g, d g * φ g ∂(sunHaar 2)
  rw [show (fun g => d g * φ g) = fun g => Z⁻¹ * (φ g * w g) by
    funext g; dsimp only [d]; ring, integral_const_mul]
  ring

end TruthMines.Core.MeasureTheory.GaugeTheory
