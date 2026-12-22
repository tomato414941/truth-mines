module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis.FluxLimit

/-!
# The covariant Laplacian of the flat field

The covariant shifts of `flatField` commute and are orthogonal.  Therefore the curl and the
divergence of a lattice gauge field add up to the energy of its four components, and the divergence
of a lattice gradient is the covariant Laplacian.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis

open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ}

/-- Shift by one site as a permutation. -/
def shiftPerm (μ : Fin 4) : Equiv.Perm (Site4D L) where
  toFun x := shiftSite x μ
  invFun x := Function.update x μ (x μ - 1)
  left_inv x := by simp [shiftSite]
  right_inv x := by simp [shiftSite]

theorem seamSign_mul_self (x : Site4D L) (μ : Fin 4) (c : Fin 3) :
    seamSign x μ c * seamSign x μ c = 1 := by
  unfold seamSign
  split_ifs
  · revert μ c
    have h : ∀ (μ : Fin 4) (c : Fin 3),
        (![![1, 1, 1], ![1, 1, 1], ![-1, -1, 1], ![-1, 1, -1]] : Fin 4 → Fin 3 → ℝ) μ c *
          (![![1, 1, 1], ![1, 1, 1], ![-1, -1, 1], ![-1, 1, -1]] : Fin 4 → Fin 3 → ℝ) μ c = 1 := by
      intro μ c
      fin_cases μ <;> fin_cases c <;> simp
    exact fun μ c _ => h μ c
  · exact one_mul 1

theorem seamSign_shift {μ ν : Fin 4} (h : μ ≠ ν) (x : Site4D L) (c : Fin 3) :
    seamSign (shiftSite x ν) μ c = seamSign x μ c := by
  unfold seamSign
  rw [shiftSite, Function.update_of_ne h]

/-- The covariant shift as a linear map. -/
def transportLin (μ : Fin 4) : (Site4D L → Fin 3 → ℝ) →ₗ[ℝ] (Site4D L → Fin 3 → ℝ) where
  toFun := transport μ
  map_add' f g := by funext x c; simp [transport, mul_add]
  map_smul' r f := by funext x c; simp [transport, mul_left_comm]

/-- The inverse covariant shift. -/
def transportBack (μ : Fin 4) : (Site4D L → Fin 3 → ℝ) →ₗ[ℝ] (Site4D L → Fin 3 → ℝ) where
  toFun f x c := seamSign ((shiftPerm μ).symm x) μ c * f ((shiftPerm μ).symm x) c
  map_add' f g := by funext x c; simp [mul_add]
  map_smul' r f := by funext x c; simp [mul_left_comm]

theorem transportLin_back (μ : Fin 4) (f : Site4D L → Fin 3 → ℝ) :
    transportLin μ (transportBack μ f) = f := by
  funext x c
  change seamSign x μ c * (seamSign ((shiftPerm μ).symm (shiftPerm μ x)) μ c *
    f ((shiftPerm μ).symm (shiftPerm μ x)) c) = f x c
  rw [Equiv.symm_apply_apply, ← mul_assoc, seamSign_mul_self, one_mul]

theorem transportLin_comm (μ ν : Fin 4) (f : Site4D L → Fin 3 → ℝ) :
    transportLin μ (transportLin ν f) = transportLin ν (transportLin μ f) := by
  by_cases h : μ = ν
  · rw [h]
  · funext x c
    change seamSign x μ c * (seamSign (shiftSite x μ) ν c * f (shiftSite (shiftSite x μ) ν) c) =
      seamSign x ν c * (seamSign (shiftSite x ν) μ c * f (shiftSite (shiftSite x ν) μ) c)
    rw [seamSign_shift (Ne.symm h), seamSign_shift h, shiftSite_comm]
    ring

/-- The covariant difference `f - T_μ f`. -/
def covDiff (μ : Fin 4) : (Site4D L → Fin 3 → ℝ) →ₗ[ℝ] (Site4D L → Fin 3 → ℝ) :=
  LinearMap.id - transportLin μ

theorem covDiff_apply (μ : Fin 4) (f : Site4D L → Fin 3 → ℝ) :
    covDiff μ f = f - transportLin μ f := rfl

theorem covDiff_comm (μ ν : Fin 4) (f : Site4D L → Fin 3 → ℝ) :
    covDiff μ (covDiff ν f) = covDiff ν (covDiff μ f) := by
  simp only [covDiff_apply, map_sub, transportLin_comm μ ν]
  abel

/-- The component of a lattice gauge field in direction `μ`. -/
def comp (y : Link4D L → Fin 3 → ℝ) (μ : Fin 4) : Site4D L → Fin 3 → ℝ := fun x => y (x, μ)

theorem latticeCurl_eq (y : Link4D L → Fin 3 → ℝ) (p : Plaquette4D L) (c : Fin 3) :
    latticeCurl y p c = (covDiff p.1.2.2 (comp y p.1.2.1) - covDiff p.1.2.1 (comp y p.1.2.2))
      p.1.1 c := by
  change _ = (y (p.1.1, p.1.2.1) c - transport p.1.2.2 (fun x => y (x, p.1.2.1)) p.1.1 c) -
    (y (p.1.1, p.1.2.2) c - transport p.1.2.1 (fun x => y (x, p.1.2.2)) p.1.1 c)
  unfold latticeCurl
  ring

theorem comp_gaugeShift (φ : Site4D L → Fin 3 → ℝ) (μ : Fin 4) :
    comp (gaugeShift φ) μ = covDiff μ φ := rfl

theorem comp_add (y z : Link4D L → Fin 3 → ℝ) (μ : Fin 4) : comp (y + z) μ = comp y μ + comp z μ :=
  rfl

theorem latticeCurl_add_gaugeShift (y : Link4D L → Fin 3 → ℝ) (φ : Site4D L → Fin 3 → ℝ)
    (p : Plaquette4D L) : latticeCurl (y + gaugeShift φ) p = latticeCurl y p := by
  funext c
  rw [latticeCurl_eq, latticeCurl_eq]
  simp only [comp_add, comp_gaugeShift, map_add, covDiff_comm p.1.2.2 p.1.2.1]
  rw [add_sub_add_right_eq_sub]

/-- The covariant divergence, the transpose of `gaugeShift`. -/
def divergence : (Link4D L → Fin 3 → ℝ) →ₗ[ℝ] (Site4D L → Fin 3 → ℝ) where
  toFun y := ∑ μ, (comp y μ - transportBack μ (comp y μ))
  map_add' y z := by
    simp only [comp_add, map_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ => by abel
  map_smul' r y := by
    have h : ∀ μ, comp (r • y) μ = r • comp y μ := fun _ => rfl
    simp only [h, map_smul, ← smul_sub, ← Finset.smul_sum, RingHom.id_apply]

/-- The covariant Laplacian `∑ μ, (2 - T_μ - T_μ⁻¹)`. -/
def covLaplacian (L : Fin 4 → ℕ) : (Site4D L → Fin 3 → ℝ) →ₗ[ℝ] (Site4D L → Fin 3 → ℝ) :=
  ∑ μ, (LinearMap.id - transportBack μ) ∘ₗ covDiff μ

theorem covLaplacian_apply (φ : Site4D L → Fin 3 → ℝ) :
    covLaplacian L φ = ∑ μ, (covDiff μ φ - transportBack μ (covDiff μ φ)) := by
  simp only [covLaplacian, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply]

theorem divergence_gaugeShift (φ : Site4D L → Fin 3 → ℝ) :
    divergence (gaugeShift φ) = covLaplacian L φ := (covLaplacian_apply φ).symm

variable [∀ μ, NeZero (L μ)]

/-- The Euclidean inner product of adjoint fields. -/
def fieldInner (f g : Site4D L → Fin 3 → ℝ) : ℝ := ∑ x, ∑ c, f x c * g x c

theorem fieldInner_comm (f g : Site4D L → Fin 3 → ℝ) : fieldInner f g = fieldInner g f := by
  simp only [fieldInner, mul_comm]

theorem fieldInner_sub_left (f g h : Site4D L → Fin 3 → ℝ) :
    fieldInner (f - g) h = fieldInner f h - fieldInner g h := by
  simp only [fieldInner, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem fieldInner_sub_right (f g h : Site4D L → Fin 3 → ℝ) :
    fieldInner f (g - h) = fieldInner f g - fieldInner f h := by
  rw [fieldInner_comm, fieldInner_sub_left, fieldInner_comm g, fieldInner_comm h]

theorem fieldInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → Site4D L → Fin 3 → ℝ)
    (g : Site4D L → Fin 3 → ℝ) : fieldInner (∑ i ∈ s, f i) g = ∑ i ∈ s, fieldInner (f i) g := by
  simp only [fieldInner, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]

theorem fieldInner_sum_right {ι : Type*} (s : Finset ι) (f : ι → Site4D L → Fin 3 → ℝ)
    (g : Site4D L → Fin 3 → ℝ) : fieldInner g (∑ i ∈ s, f i) = ∑ i ∈ s, fieldInner g (f i) := by
  rw [fieldInner_comm, fieldInner_sum_left]
  exact Finset.sum_congr rfl fun i _ => fieldInner_comm _ _

theorem fieldInner_self (f : Site4D L → Fin 3 → ℝ) : fieldInner f f = algSq f := by
  simp only [fieldInner, algSq, sq]

theorem fieldInner_transport (μ : Fin 4) (f g : Site4D L → Fin 3 → ℝ) :
    fieldInner (transportLin μ f) (transportLin μ g) = fieldInner f g := by
  unfold fieldInner
  rw [← Equiv.sum_comp (shiftPerm μ) fun x => ∑ c, f x c * g x c]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c _ => ?_
  change seamSign x μ c * f (shiftSite x μ) c * (seamSign x μ c * g (shiftSite x μ) c) =
    f (shiftSite x μ) c * g (shiftSite x μ) c
  rw [mul_mul_mul_comm, seamSign_mul_self, one_mul]

theorem fieldInner_back_left (μ : Fin 4) (f g : Site4D L → Fin 3 → ℝ) :
    fieldInner (transportBack μ f) g = fieldInner f (transportLin μ g) := by
  rw [← fieldInner_transport μ, transportLin_back]

theorem fieldInner_back_right (μ : Fin 4) (f g : Site4D L → Fin 3 → ℝ) :
    fieldInner f (transportBack μ g) = fieldInner (transportLin μ f) g := by
  rw [fieldInner_comm, fieldInner_back_left, fieldInner_comm]

theorem fieldInner_back_back (μ ν : Fin 4) (f g : Site4D L → Fin 3 → ℝ) :
    fieldInner (transportBack μ f) (transportBack ν g) =
      fieldInner (transportLin ν f) (transportLin μ g) := by
  rw [fieldInner_back_right, ← fieldInner_transport μ (transportLin ν (transportBack μ f)),
    transportLin_comm, transportLin_back]

theorem fieldInner_covDiff (μ : Fin 4) (f g : Site4D L → Fin 3 → ℝ) :
    fieldInner f (covDiff μ g - transportBack μ (covDiff μ g)) =
      fieldInner (covDiff μ f) (covDiff μ g) := by
  rw [fieldInner_sub_right, fieldInner_back_right, ← fieldInner_sub_left, ← covDiff_apply]

/-- The energy of an adjoint field. -/
theorem fieldInner_covLaplacian (φ : Site4D L → Fin 3 → ℝ) :
    fieldInner φ (covLaplacian L φ) = ∑ μ, algSq (covDiff μ φ) := by
  rw [covLaplacian_apply, fieldInner_sum_right]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [fieldInner_covDiff, fieldInner_self]

theorem covLaplacian_symm (φ ψ : Site4D L → Fin 3 → ℝ) :
    fieldInner φ (covLaplacian L ψ) = fieldInner (covLaplacian L φ) ψ := by
  rw [covLaplacian_apply, covLaplacian_apply, fieldInner_sum_right, fieldInner_sum_left]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [fieldInner_covDiff, fieldInner_comm (_ - _) ψ, fieldInner_covDiff, fieldInner_comm]

theorem algSq_divergence (y : Link4D L → Fin 3 → ℝ) : algSq (divergence y) =
    ∑ μ, ∑ ν, fieldInner (covDiff ν (comp y μ)) (covDiff μ (comp y ν)) := by
  rw [← fieldInner_self]
  change fieldInner (∑ μ, (comp y μ - transportBack μ (comp y μ)))
    (∑ μ, (comp y μ - transportBack μ (comp y μ))) = _
  rw [fieldInner_sum_left]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [fieldInner_sum_right]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [fieldInner_sub_left, fieldInner_sub_right, fieldInner_sub_right, fieldInner_back_back,
    fieldInner_back_left, fieldInner_back_right]
  simp only [covDiff_apply, fieldInner_sub_left, fieldInner_sub_right]

theorem sum_plaquette_directions (f : Site4D L → Fin 4 → Fin 4 → ℝ) :
    ∑ p : Plaquette4D L, f p.1.1 p.1.2.1 p.1.2.2 =
      ∑ μ, ∑ ν, if μ < ν then ∑ x, f x μ ν else 0 := by
  have h1 := Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
    (p := fun p : Site4D L × Fin 4 × Fin 4 => p.2.1 < p.2.2) (fun p => f p.1 p.2.1 p.2.2)
  have h2 : ∑ p : Plaquette4D L, f p.1.1 p.1.2.1 p.1.2.2 =
      ∑ p ∈ Finset.univ.filter fun p : Site4D L × Fin 4 × Fin 4 => p.2.1 < p.2.2,
        f p.1 p.2.1 p.2.2 := by
    rw [← h1]
    simp
  rw [h2, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  split_ifs <;> simp

/-- **Energy identity.**  Curl and divergence add up to the energy of the components. -/
theorem curlAction_add_divergence (y : Link4D L → Fin 3 → ℝ) :
    curlAction y + algSq (divergence y) / 4 =
      ∑ μ, fieldInner (comp y μ) (covLaplacian L (comp y μ)) / 4 := by
  have h1 : curlAction y = ∑ μ, ∑ ν, if μ < ν then
      algSq (covDiff ν (comp y μ) - covDiff μ (comp y ν)) / 4 else 0 := by
    refine Eq.trans ?_ ((sum_plaquette_directions fun x μ ν => ∑ c,
      (covDiff ν (comp y μ) - covDiff μ (comp y ν)) x c ^ 2 / 4).trans ?_)
    · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun c _ => ?_
      rw [latticeCurl_eq]
    · simp only [algSq, Finset.sum_div]
  have h3 : ∀ μ ν, algSq (covDiff ν (comp y μ) - covDiff μ (comp y ν)) =
      algSq (covDiff ν (comp y μ)) + algSq (covDiff μ (comp y ν)) -
        2 * fieldInner (covDiff ν (comp y μ)) (covDiff μ (comp y ν)) := by
    intro μ ν
    simp only [← fieldInner_self, fieldInner_sub_left, fieldInner_sub_right]
    rw [fieldInner_comm (covDiff μ (comp y ν)) (covDiff ν (comp y μ))]
    ring
  rw [h1, algSq_divergence]
  simp only [h3, fieldInner_covLaplacian]
  have h4 : ∀ μ, fieldInner (covDiff μ (comp y μ)) (covDiff μ (comp y μ)) =
      algSq (covDiff μ (comp y μ)) := fun μ => fieldInner_self _
  have h5 : ∀ μ ν, fieldInner (covDiff ν (comp y μ)) (covDiff μ (comp y ν)) =
      fieldInner (covDiff μ (comp y ν)) (covDiff ν (comp y μ)) := fun μ ν => fieldInner_comm _ _
  generalize ha : (fun μ ν => algSq (covDiff ν (comp y μ))) = a at *
  generalize hb : (fun μ ν => fieldInner (covDiff ν (comp y μ)) (covDiff μ (comp y ν))) = b at *
  have ha' : ∀ μ ν, algSq (covDiff ν (comp y μ)) = a μ ν := fun μ ν => by rw [← ha]
  have hb' : ∀ μ ν, fieldInner (covDiff ν (comp y μ)) (covDiff μ (comp y ν)) = b μ ν :=
    fun μ ν => by rw [← hb]
  simp only [ha', hb'] at h4 h5 ⊢
  simp only [Fin.sum_univ_four, Fin.reduceLT, ite_true, ite_false, lt_self_iff_false]
  linarith [h4 0, h4 1, h4 2, h4 3, h5 0 1, h5 0 2, h5 0 3, h5 1 2, h5 1 3, h5 2 3]

end TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis
