import TruthMines.ShannonCapacityComputability.FiniteTensorSoundness

/-!
# Infinite-Dimensional Spatial-Tensor Fock-Space Separation for Meiburg's Unmixed Graph-Capacity NPO

Constructs bounded coordinate-mask projections (`maskCLM`) and injective pullback/pushforward
partial isometries (`pullCLM` / `pushCLM`) on the separable complex Hilbert space
`ℓ²(α) = lp (fun _ : α => ℂ) 2`, and instantiates them on `α = List V × List V`
(canonically the infinite-dimensional spatial tensor product `ℓ²(V*) ⊗̂ ℓ²(V*)` with local shift
factors `A_g ⊗ I` and `I ⊗ A_h`) via Cuntz–Toeplitz unilateral backward shifts:
* `U_{g,0} f (w₁, w₂) = f (g :: w₁, w₂)` (co-isometry: `U_{g,0} U_{g,0}† = 1`)
* `U_{0,h} f (w₁, w₂) = f (w₁, h :: w₂)` (co-isometry: `U_{0,h} U_{0,h}† = 1`)
* `S f (w₁, w₂) = f (w₂, w₁)`
* `D` = orthogonal projection onto diagonal basis states `{ (w, w) }`
* `F` = orthogonal projection onto equal-length basis states `{ (w₁, w₂) | |w₁| = |w₂| }`

Operator-theoretic mechanism and exact eigenvalue objective:
* In finite dimensions every co-isometry is automatically unitary, whereas on infinite-dimensional
  `ℓ²(V*)` unilateral backward-shift co-isometries possess a rich open-disc point spectrum: the
  diagonal geometric vector `ψ(w, w) = r^{|w|}` belongs to `ℓ²(List V × List V)` whenever
  `|V| r² < 1` (`0 < r < 1 / √|V|`) and satisfies `objectiveOp (fockNPO V) ψ = (|V| r) ψ`.
* Consequently, for **every** finite simple graph `G : SimpleGraph V` (`[Fintype V]`):
  1. `fockNPO V` satisfies **both** `IsMeiburgForwardNPO G (fockNPO V)` (§6.2 forward closure)
     **and** `IsMeiburgBackwardNPO G (fockNPO V)` (§4.3 Algorithm-1 backwards closure)
     simultaneously under the unmixed §6.4.1 / Appendix-B partial-isometry transition constraints.
  2. Whenever `[Nonempty V]`, every `lam ∈ (0, √|V|)` in the open interval is achieved as an
     **exact real right eigenvalue** of `objectiveOp (fockNPO V)` (`HasRightEigenvalue`, equivalent
     to Meiburg's §6.3 Eq. (18) / Appendix-C Hermitian polynomial equation `M P = P²` via
     `HasHermitianSqEigenvalue`), establishing `√|V|` as an unconditional lower bound on the
     suprema:
     `√|V| ≤ meiburgForwardCommutingValue G` and `√|V| ≤ meiburgBackwardCommutingValue G`.

Scope notes:
* Because `fockNPO V` acts locally on the two factors of `ℓ²(List V × List V) ≅ ℓ²(V*) ⊗̂ ℓ²(V*)`,
  it is itself an **infinite-dimensional spatial tensor-product model**. Against
  `meiburgForwardFiniteTensorValue ⊤ = 1` / `meiburgBackwardFiniteTensorValue ⊤ = 1`, this refutes
  Meiburg's §6.5 assertion that *"searching through finite-dimensional values converges to the
  tensor-product value from below"* and breaks the proposed §6.5 two-sided finite-dimensional + SOS
  algorithm under the unmixed constraints, while leaving Conjecture 1 (unrestricted spatial tensor
  vs. non-tensor commuting operators) open.
* `fockNPO V` does not satisfy the literal §6.2 mixed-positivity inequality
  `0 ≤ U_{g,0} U_{0,g}† ≤ 1` (`arXiv:2403.10985v1`, §6.2 line 346); equality under that literal
  mixed inequality also remains open.
-/

set_option autoImplicit false

namespace TruthMines.ShannonCapacityComputability

open SimpleGraph ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate ENNReal

noncomputable section

/-! ## Bounded mask projections and injective shift operators on `ℓ²(α, ℂ)` -/

/-- Shorthand for the complex sequence Hilbert space `ℓ²(α, ℂ) = lp (fun _ : α => ℂ) 2`. -/
abbrev L2Seq (α : Type*) : Type _ :=
  lp (fun _ : α => ℂ) 2

private lemma two_toReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num

private lemma two_toReal_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num

private lemma mask_sum_rpow_le {α : Type*} (P : α → Prop) [DecidablePred P]
    (f : L2Seq α) (s : Finset α) :
    ∑ i ∈ s, ‖(if P i then f i else 0)‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖f‖ ^ (2 : ℝ≥0∞).toReal := by
  calc
    ∑ i ∈ s, ‖(if P i then f i else 0)‖ ^ (2 : ℝ≥0∞).toReal
        ≤ ∑ i ∈ s, ‖f i‖ ^ (2 : ℝ≥0∞).toReal := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · exact le_refl _
          · rw [norm_zero, Real.zero_rpow two_toReal_pos.ne']
            exact Real.rpow_nonneg (norm_nonneg _) _
    _ ≤ ‖f‖ ^ (2 : ℝ≥0∞).toReal := lp.sum_rpow_le_norm_rpow two_toReal_pos f s

/-- Coordinate-mask orthogonal projection `(maskCLM P f) i = if P i then f i else 0` on `ℓ²(α)`. -/
def maskCLM {α : Type*} (P : α → Prop) [DecidablePred P] : L2Seq α →L[ℂ] L2Seq α :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨fun i => if P i then f i else 0,
          memℓp_gen' (C := ‖f‖ ^ (2 : ℝ≥0∞).toReal) (mask_sum_rpow_le P f)⟩
      map_add' := fun f g => by
        apply lp.ext; funext i
        change (if P i then f i + g i else 0) =
          (if P i then f i else 0) + (if P i then g i else 0)
        split_ifs <;> simp
      map_smul' := fun c f => by
        apply lp.ext; funext i
        change (if P i then c * f i else 0) = c * (if P i then f i else 0)
        split_ifs <;> simp }
    1
    (fun f => by
      rw [one_mul]
      exact lp.norm_le_of_forall_sum_le two_toReal_pos (norm_nonneg f) (mask_sum_rpow_le P f))

@[simp]
theorem maskCLM_apply {α : Type*} (P : α → Prop) [DecidablePred P] (f : L2Seq α) (i : α) :
    (maskCLM P f) i = if P i then f i else 0 := rfl

theorem maskCLM_star {α : Type*} (P : α → Prop) [DecidablePred P] :
    star (maskCLM P) = maskCLM P := by
  symm
  change maskCLM P = adjoint (maskCLM P)
  rw [eq_adjoint_iff]
  intro x y
  change (∑' i : α, ⟪(maskCLM P x) i, y i⟫_ℂ) = ∑' i : α, ⟪x i, (maskCLM P y) i⟫_ℂ
  refine tsum_congr fun i => ?_
  simp only [maskCLM_apply]
  split_ifs <;> simp

theorem maskCLM_idem {α : Type*} (P : α → Prop) [DecidablePred P] :
    maskCLM P * maskCLM P = maskCLM P := by
  ext f : 1
  apply lp.ext; funext i
  simp only [mul_apply_eq_comp, maskCLM_apply]
  split_ifs <;> rfl

theorem maskCLM_nonneg {α : Type*} (P : α → Prop) [DecidablePred P] :
    (0 : L2Seq α →L[ℂ] L2Seq α) ≤ maskCLM P := by
  rw [ContinuousLinearMap.le_def, sub_zero]
  exact IsPositive.of_isStarProjection ⟨maskCLM_idem P, maskCLM_star P⟩

theorem maskCLM_le_one {α : Type*} (P : α → Prop) [DecidablePred P] :
    maskCLM P ≤ (1 : L2Seq α →L[ℂ] L2Seq α) := by
  rw [ContinuousLinearMap.le_def]
  have hstar1 : star (1 : L2Seq α →L[ℂ] L2Seq α) = 1 := isPositive_one.isSelfAdjoint
  refine IsPositive.of_isStarProjection ⟨?_, ?_⟩
  · simp only [IsIdempotentElem, sub_mul, mul_sub, one_mul, mul_one, maskCLM_idem, sub_self,
      sub_zero]
  · simp only [IsSelfAdjoint, star_sub, hstar1, maskCLM_star]

theorem maskCLM_mono {α : Type*} {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ i : α, P i → Q i) :
    maskCLM P ≤ maskCLM Q := by
  rw [proj_le_iff_mul_eq (maskCLM_star P) (maskCLM_idem P) (maskCLM_star Q) (maskCLM_idem Q)]
  ext f : 1
  apply lp.ext; funext i
  simp only [mul_apply_eq_comp, maskCLM_apply]
  by_cases hP : P i
  · simp [hP, hPQ i hP]
  · simp [hP]

private lemma pull_sum_rpow_le {α : Type*} {e : α → α} (he : Function.Injective e)
    (f : L2Seq α) (s : Finset α) :
    ∑ i ∈ s, ‖f (e i)‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖f‖ ^ (2 : ℝ≥0∞).toReal := by
  classical
  let g : α → ℝ := fun j => ‖f j‖ ^ (2 : ℝ≥0∞).toReal
  have himg : ∑ i ∈ s, g (e i) = ∑ j ∈ s.image e, g j :=
    (Finset.sum_image (f := g) fun x _ y _ hxy => he hxy).symm
  dsimp only [g] at himg
  rw [himg]
  exact lp.sum_rpow_le_norm_rpow two_toReal_pos f (s.image e)

/-- Injective pullback operator `(pullCLM e he f) i = f (e i)` on `ℓ²(α)`. -/
def pullCLM {α : Type*} (e : α → α) (he : Function.Injective e) : L2Seq α →L[ℂ] L2Seq α :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨fun i => f (e i),
          memℓp_gen' (C := ‖f‖ ^ (2 : ℝ≥0∞).toReal) (pull_sum_rpow_le he f)⟩
      map_add' := fun _ _ => by apply lp.ext; funext i; rfl
      map_smul' := fun _ _ => by apply lp.ext; funext i; rfl }
    1
    (fun f => by
      rw [one_mul]
      exact lp.norm_le_of_forall_sum_le two_toReal_pos (norm_nonneg f) (pull_sum_rpow_le he f))

@[simp]
theorem pullCLM_apply {α : Type*} (e : α → α) (he : Function.Injective e)
    (f : L2Seq α) (i : α) :
    (pullCLM e he f) i = f (e i) := rfl

private lemma push_sum_rpow_le {α : Type*} (e : α → α)
    (f : L2Seq α) (s : Finset α) :
    ∑ j ∈ s, ‖(open Classical in if h : ∃ i, e i = j then f h.choose else 0)‖ ^
      (2 : ℝ≥0∞).toReal ≤ ‖f‖ ^ (2 : ℝ≥0∞).toReal := by
  classical
  let s₀ : Finset { j : α // ∃ i, e i = j } := s.subtype (fun j => ∃ i, e i = j)
  let φ : { j : α // ∃ i, e i = j } → α := fun j => j.2.choose
  have hφ_inj : Function.Injective φ := by
    intro j₁ j₂ hEq
    apply Subtype.ext
    have h1 : e (φ j₁) = j₁.1 := j₁.2.choose_spec
    have h2 : e (φ j₂) = j₂.1 := j₂.2.choose_spec
    rw [← h1, ← h2, hEq]
  let g : α → ℝ := fun i => ‖f i‖ ^ (2 : ℝ≥0∞).toReal
  have hsum_eq :
      ∑ j ∈ s, ‖(if h : ∃ i, e i = j then f h.choose else 0)‖ ^ (2 : ℝ≥0∞).toReal =
      ∑ j ∈ s₀, g (φ j) := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun j => ∃ i, e i = j)]
    have hzero :
        ∑ j ∈ s.filter (fun j => ¬∃ i, e i = j),
          ‖(if h : ∃ i, e i = j then f h.choose else 0)‖ ^ (2 : ℝ≥0∞).toReal = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hnj : ¬∃ i, e i = j := (Finset.mem_filter.mp hj).2
      rw [dite_eq_right_iff.mpr fun h => False.elim (hnj h), norm_zero,
          Real.zero_rpow two_toReal_pos.ne']
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩)
      (fun j hj => Finset.mem_subtype.mpr (Finset.mem_filter.mp hj).1)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun ⟨j, hj⟩ hmem => ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hmem, hj⟩, rfl⟩)
      (fun j hj => ?_)
    have h1 : ∃ i, e i = j := (Finset.mem_filter.mp hj).2
    dsimp only [g, φ]
    simp [h1]
  rw [hsum_eq, ← Finset.sum_image (f := g) fun x _ y _ hxy => hφ_inj hxy]
  exact lp.sum_rpow_le_norm_rpow two_toReal_pos f (s₀.image φ)

/-- Injective pushforward isometric operator `(pushCLM e he f) (e i) = f i` (and `0` outside
`Set.range e`) on `ℓ²(α)`. -/
def pushCLM {α : Type*} (e : α → α) (_he : Function.Injective e) : L2Seq α →L[ℂ] L2Seq α :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨fun j => open Classical in if h : ∃ i, e i = j then f h.choose else 0,
          memℓp_gen' (C := ‖f‖ ^ (2 : ℝ≥0∞).toReal) (push_sum_rpow_le e f)⟩
      map_add' := fun f g => by
        classical
        apply lp.ext; funext j
        change (if h : ∃ i, e i = j then f h.choose + g h.choose else 0) =
          (if h : ∃ i, e i = j then f h.choose else 0) +
          (if h : ∃ i, e i = j then g h.choose else 0)
        split_ifs <;> simp
      map_smul' := fun c f => by
        classical
        apply lp.ext; funext j
        change (if h : ∃ i, e i = j then c * f h.choose else 0) =
          c * (if h : ∃ i, e i = j then f h.choose else 0)
        split_ifs <;> simp }
    1
    (fun f => by
      rw [one_mul]
      exact lp.norm_le_of_forall_sum_le two_toReal_pos (norm_nonneg f) (push_sum_rpow_le e f))

theorem pushCLM_apply_image {α : Type*} (e : α → α) (he : Function.Injective e)
    (f : L2Seq α) (i : α) :
    (pushCLM e he f) (e i) = f i := by
  classical
  have hex : ∃ i', e i' = e i := ⟨i, rfl⟩
  change (if h : ∃ i', e i' = e i then f h.choose else 0) = f i
  simp [hex, he hex.choose_spec]

theorem pushCLM_apply_not_mem {α : Type*} (e : α → α) (he : Function.Injective e)
    (f : L2Seq α) {j : α} (hj : ¬∃ i, e i = j) :
    (pushCLM e he f) j = 0 := by
  classical
  change (if h : ∃ i', e i' = j then f h.choose else 0) = 0
  simp [hj]

/-- The adjoint of `pullCLM e he` is `pushCLM e he`. -/
theorem pullCLM_star {α : Type*} (e : α → α) (he : Function.Injective e) :
    star (pullCLM e he) = pushCLM e he := by
  symm
  change pushCLM e he = adjoint (pullCLM e he)
  rw [eq_adjoint_iff]
  intro x y
  change (∑' j : α, ⟪(pushCLM e he x) j, y j⟫_ℂ) = ∑' i : α, ⟪x i, y (e i)⟫_ℂ
  symm
  have hsupp : Function.support (fun j : α => ⟪(pushCLM e he x) j, y j⟫_ℂ) ⊆ Set.range e := by
    intro j hj
    by_contra hnot
    have h0 : (pushCLM e he x) j = 0 := pushCLM_apply_not_mem e he x hnot
    apply hj
    simp [h0]
  rw [← he.tsum_eq hsupp]
  refine tsum_congr fun i => ?_
  rw [pushCLM_apply_image]

/-- Every `pullCLM e he` is a co-isometry: `pullCLM e he * star (pullCLM e he) = 1`. -/
theorem pullCLM_mul_star {α : Type*} (e : α → α) (he : Function.Injective e) :
    pullCLM e he * star (pullCLM e he) = 1 := by
  rw [pullCLM_star]
  ext f : 1
  apply lp.ext; funext i
  simp [mul_apply_eq_comp, pushCLM_apply_image]

/-- `star (pullCLM e he) * pullCLM e he` is the orthogonal projection onto `Set.range e`. -/
theorem star_pullCLM_mul {α : Type*} (e : α → α) (he : Function.Injective e) :
    star (pullCLM e he) * pullCLM e he =
      open Classical in maskCLM (fun j => ∃ i, e i = j) := by
  classical
  rw [pullCLM_star]
  ext f : 1
  apply lp.ext; funext j
  simp only [mul_apply_eq_comp, maskCLM_apply]
  by_cases hj : ∃ i, e i = j
  · rcases hj with ⟨i, rfl⟩
    have hex : ∃ i', e i' = e i := ⟨i, rfl⟩
    simp [pushCLM_apply_image, hex]
  · simp [pushCLM_apply_not_mem e he _ hj, hj]

theorem pullCLM_partialIso {α : Type*} (e : α → α) (he : Function.Injective e) :
    pullCLM e he * star (pullCLM e he) * pullCLM e he = pullCLM e he := by
  rw [pullCLM_mul_star, one_mul]

theorem pullCLM_dom_bounds {α : Type*} (e : α → α) (he : Function.Injective e) :
    (0 : L2Seq α →L[ℂ] L2Seq α) ≤ star (pullCLM e he) * pullCLM e he ∧
      star (pullCLM e he) * pullCLM e he ≤ 1 := by
  classical
  rw [star_pullCLM_mul]
  exact ⟨maskCLM_nonneg _, maskCLM_le_one _⟩

theorem pullCLM_cod_bounds {α : Type*} (e : α → α) (he : Function.Injective e) :
    (0 : L2Seq α →L[ℂ] L2Seq α) ≤ pullCLM e he * star (pullCLM e he) ∧
      pullCLM e he * star (pullCLM e he) ≤ 1 := by
  rw [pullCLM_mul_star]
  refine ⟨?_, le_refl _⟩
  rw [ContinuousLinearMap.le_def, sub_zero]
  exact isPositive_one

theorem pullCLM_equiv_star {α : Type*} (e : α ≃ α) :
    star (pullCLM e e.injective) = pullCLM e.symm e.symm.injective := by
  rw [pullCLM_star]
  ext f : 1
  apply lp.ext; funext j
  conv_lhs => rw [← e.apply_symm_apply j]
  rw [pushCLM_apply_image]
  rfl

theorem pullCLM_equiv_star_mul {α : Type*} (e : α ≃ α) :
    star (pullCLM e e.injective) * pullCLM e e.injective = 1 := by
  rw [pullCLM_equiv_star]
  ext f : 1
  apply lp.ext; funext i
  simp [mul_apply_eq_comp]

/-! ## Cuntz–Toeplitz Fock-space NPO assignment on `ℓ²(List V × List V)` -/

/-- Left prepend map `(w₁, w₂) ↦ (g :: w₁, w₂)`. -/
def fockLeftPrepend {V : Type*} (g : V) : List V × List V → List V × List V :=
  fun p => (g :: p.1, p.2)

/-- Right prepend map `(w₁, w₂) ↦ (w₁, h :: w₂)`. -/
def fockRightPrepend {V : Type*} (h : V) : List V × List V → List V × List V :=
  fun p => (p.1, h :: p.2)

theorem fockLeftPrepend_injective {V : Type*} (g : V) :
    Function.Injective (fockLeftPrepend g) := by
  rintro ⟨w₁, w₂⟩ ⟨u₁, u₂⟩ h
  dsimp only [fockLeftPrepend] at h
  injection h with h1 h2
  injection h1 with _ hw
  subst hw h2
  rfl

theorem fockRightPrepend_injective {V : Type*} (h : V) :
    Function.Injective (fockRightPrepend h) := by
  rintro ⟨w₁, w₂⟩ ⟨u₁, u₂⟩ heq
  dsimp only [fockRightPrepend] at heq
  injection heq with h1 h2
  injection h2 with _ hu
  subst h1 hu
  rfl

/-- Fock-space NPO operator assignment on `ℓ²(List V × List V)`. -/
def fockNPO (V : Type*) [DecidableEq V] :
    MeiburgNPOOperatorData V (L2Seq (List V × List V)) where
  U_L g := pullCLM (fockLeftPrepend g) (fockLeftPrepend_injective g)
  U_R h := pullCLM (fockRightPrepend h) (fockRightPrepend_injective h)
  U g h := pullCLM (fockLeftPrepend g) (fockLeftPrepend_injective g) *
           pullCLM (fockRightPrepend h) (fockRightPrepend_injective h)
  S := pullCLM (Equiv.prodComm (List V) (List V)) (Equiv.prodComm (List V) (List V)).injective
  D := maskCLM (fun p : List V × List V => p.1 = p.2)
  F := maskCLM (fun p : List V × List V => p.1.length = p.2.length)

theorem fockNPO_U_apply {V : Type*} [DecidableEq V] (g h : V)
    (f : L2Seq (List V × List V)) (w₁ w₂ : List V) :
    ((fockNPO V).U g h f) (w₁, w₂) = f (g :: w₁, h :: w₂) := rfl

/-- `F` commutes with `(fockNPO V).U g h` for all `g, h : V`. -/
theorem fockNPO_final_comm_U {V : Type*} [DecidableEq V] (g h : V) :
    (fockNPO V).F * (fockNPO V).U g h = (fockNPO V).U g h * (fockNPO V).F := by
  ext f : 1
  apply lp.ext; funext ⟨w₁, w₂⟩
  simp only [fockNPO, mul_apply_eq_comp, maskCLM_apply, pullCLM_apply, fockLeftPrepend,
    fockRightPrepend, List.length_cons, Nat.add_right_cancel_iff]

/-- `fockNPO V` satisfies **both** `IsMeiburgForwardNPO G` and `IsMeiburgBackwardNPO G`
simultaneously for **every** simple graph `G : SimpleGraph V`. -/
theorem fockNPO_valid {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    IsMeiburgForwardNPO G (fockNPO V) ∧ IsMeiburgBackwardNPO G (fockNPO V) := by
  have hS_sa : star (fockNPO V).S = (fockNPO V).S := by
    dsimp only [fockNPO]
    rw [pullCLM_equiv_star]
    rfl
  have hD_sa : star (fockNPO V).D = (fockNPO V).D := maskCLM_star _
  have hD_id : (fockNPO V).D * (fockNPO V).D = (fockNPO V).D := maskCLM_idem _
  have hF_sa : star (fockNPO V).F = (fockNPO V).F := maskCLM_star _
  have hF_id : (fockNPO V).F * (fockNPO V).F = (fockNPO V).F := maskCLM_idem _
  have hD_le_F : (fockNPO V).D ≤ (fockNPO V).F :=
    maskCLM_mono fun _ h => congrArg List.length h
  have hcore : IsMeiburgCoreValid G (fockNPO V) :=
    { comm := fun g h => by
        ext f : 1; apply lp.ext; funext ⟨w₁, w₂⟩; rfl
      prod_eq := fun _ _ => rfl
      ul_dom_le := fun g => pullCLM_dom_bounds (fockLeftPrepend g) (fockLeftPrepend_injective g)
      ul_cod_le := fun g => pullCLM_cod_bounds (fockLeftPrepend g) (fockLeftPrepend_injective g)
      ul_partialIso := fun g =>
        pullCLM_partialIso (fockLeftPrepend g) (fockLeftPrepend_injective g)
      ur_dom_le := fun h => pullCLM_dom_bounds (fockRightPrepend h) (fockRightPrepend_injective h)
      ur_cod_le := fun h => pullCLM_cod_bounds (fockRightPrepend h) (fockRightPrepend_injective h)
      ur_partialIso := fun h =>
        pullCLM_partialIso (fockRightPrepend h) (fockRightPrepend_injective h)
      swap_selfAdjoint := hS_sa
      swap_sq := by
        ext f : 1; apply lp.ext; funext ⟨w₁, w₂⟩; rfl
      swap_intertwine := fun g => by
        ext f : 1; apply lp.ext; funext ⟨w₁, w₂⟩; rfl
      diag_selfAdjoint := hD_sa
      diag_idem := hD_id
      final_selfAdjoint := hF_sa
      final_idem := hF_id
      swap_comm_diag := by
        ext f : 1; apply lp.ext; funext ⟨w₁, w₂⟩
        simp only [fockNPO, mul_apply_eq_comp, maskCLM_apply, pullCLM_apply,
          Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, eq_comm]
      swap_comm_final := by
        ext f : 1; apply lp.ext; funext ⟨w₁, w₂⟩
        simp only [fockNPO, mul_apply_eq_comp, maskCLM_apply, pullCLM_apply,
          Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, eq_comm]
      diag_comm_final := by
        rw [(proj_le_iff_mul_eq hD_sa hD_id hF_sa hF_id).mp hD_le_F]
        have hs := congrArg star ((proj_le_iff_mul_eq hD_sa hD_id hF_sa hF_id).mp hD_le_F)
        simpa [star_mul, hD_sa, hF_sa] using hs
      diag_le_final := hD_le_F
      diag_closed := fun g => by
        rw [proj_conj_eq_iff hD_sa hD_id]
        ext f : 1; apply lp.ext; funext ⟨w₁, w₂⟩
        simp only [fockNPO, mul_apply_eq_comp, maskCLM_apply, pullCLM_apply,
          fockLeftPrepend, fockRightPrepend, List.cons.injEq, true_and]
        split_ifs <;> rfl
      confusable_orth := fun g h hadj => by
        rw [confusable_orth_iff hD_sa hD_id hF_sa]
        have hne : g ≠ h := G.ne_of_adj hadj
        ext f : 1; apply lp.ext; funext ⟨w₁, w₂⟩
        rw [zero_apply]
        simp only [fockNPO, mul_apply_eq_comp, maskCLM_apply, pullCLM_apply,
          fockLeftPrepend, fockRightPrepend, List.cons.injEq, hne, false_and, ↓reduceIte,
          ite_self]
        rfl }
  have hFU : ∀ g h : V, (fockNPO V).F * (fockNPO V).U g h * (fockNPO V).F =
      (fockNPO V).U g h * (fockNPO V).F := by
    intro g h
    rw [fockNPO_final_comm_U g h, mul_assoc, hF_id]
  have hFstarU : ∀ g h : V, (fockNPO V).F * star ((fockNPO V).U g h) * (fockNPO V).F =
      star ((fockNPO V).U g h) * (fockNPO V).F := by
    intro g h
    have hcomm : (fockNPO V).F * star ((fockNPO V).U g h) =
        star ((fockNPO V).U g h) * (fockNPO V).F := by
      have hs := congrArg star (fockNPO_final_comm_U g h)
      simpa [star_mul, hF_sa] using hs.symm
    rw [hcomm, mul_assoc, hF_id]
  have hfwd : IsForwardFinalClosed G (fockNPO V) :=
    ⟨fun g => (proj_conj_eq_iff hF_sa hF_id _).mpr (hFU g g),
     fun g h _ => (proj_conj_eq_iff hF_sa hF_id _).mpr (hFU g h)⟩
  have hbwd : IsBackwardFinalClosed G (fockNPO V) :=
    ⟨fun g => by
        have := (proj_conj_eq_iff hF_sa hF_id (star ((fockNPO V).U g g))).mpr (hFstarU g g)
        simpa [star_star] using this,
     fun g h _ => by
        have := (proj_conj_eq_iff hF_sa hF_id (star ((fockNPO V).U g h))).mpr (hFstarU g h)
        simpa [star_star] using this⟩
  exact ⟨⟨hcore, hfwd⟩, ⟨hcore, hbwd⟩⟩

/-! ## Normalizable exact Fock-space right eigenvectors for every `lam ∈ (0, √|V|)` -/

/-- Exact enumeration of all `List V` words of length `n`. -/
def wordsOfLength (V : Type*) [Fintype V] [DecidableEq V] : ℕ → Finset (List V)
  | 0 => {[]}
  | n + 1 => (Finset.univ ×ˢ wordsOfLength V n).map
      ⟨fun p => p.1 :: p.2, fun p₁ p₂ h => by
        injection h with h1 h2; exact Prod.ext h1 h2⟩

theorem card_wordsOfLength (V : Type*) [Fintype V] [DecidableEq V] :
    ∀ n : ℕ, (wordsOfLength V n).card = (Fintype.card V) ^ n
  | 0 => by simp [wordsOfLength]
  | n + 1 => by
      simp [wordsOfLength, card_wordsOfLength V n, pow_succ']

theorem mem_wordsOfLength_iff {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ {n : ℕ} {w : List V}, w ∈ wordsOfLength V n ↔ w.length = n
  | 0, [] => by simp [wordsOfLength]
  | 0, _ :: _ => by simp [wordsOfLength]
  | n + 1, [] => by simp [wordsOfLength]
  | n + 1, g :: u => by
      simp only [wordsOfLength, Finset.mem_map, Finset.mem_product, Finset.mem_univ, true_and,
        Prod.exists, List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨a, v, hv, hEq⟩
        injection hEq with _ huv
        subst huv
        exact mem_wordsOfLength_iff.mp hv
      · intro hlen
        exact ⟨g, u, mem_wordsOfLength_iff.mpr hlen, rfl⟩

/-- Elementary geometric partial-sum bound `∑_{n < N} q^n ≤ 1 / (1 - q)` for `0 ≤ q < 1`. -/
theorem geom_sum_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, q ^ n ≤ 1 / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rw [le_div_iff₀ h1q]
  have hident : (∑ n ∈ Finset.range N, q ^ n) * (1 - q) = 1 - q ^ N := by
    induction N with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
        ring
  rw [hident]
  have hpow : 0 ≤ q ^ N := pow_nonneg hq0 N
  linarith

/-- Diagonal pairs `(w, w)` with `|w| < N`. -/
def diagWordsBelow (V : Type*) [Fintype V] [DecidableEq V] (N : ℕ) :
    Finset (List V × List V) :=
  (Finset.range N).biUnion fun n =>
    (wordsOfLength V n).map
      ⟨fun w => (w, w), fun _ _ h => (Prod.mk.inj h).1⟩

/-- For `r ≥ 0` with `|V| * r² < 1`, the diagonal geometric vector
`(w₁, w₂) ↦ if w₁ = w₂ then r^{|w₁|} else 0` lies in `ℓ²(List V × List V)`. -/
theorem memℓp_fockEigFun {V : Type*} [Fintype V] [DecidableEq V] {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : (Fintype.card V : ℝ) * r ^ 2 < 1) :
    Memℓp (fun p : List V × List V =>
      if p.1 = p.2 then ((r : ℂ) ^ p.1.length) else (0 : ℂ)) 2 := by
  let q : ℝ := (Fintype.card V : ℝ) * r ^ 2
  have hq0 : 0 ≤ q := by positivity
  refine memℓp_gen' (C := 1 / (1 - q)) fun s => ?_
  let N : ℕ := s.sup (fun p => p.1.length) + 1
  have hterm : ∀ p : List V × List V,
      ‖(if p.1 = p.2 then ((r : ℂ) ^ p.1.length) else (0 : ℂ))‖ ^ (2 : ℝ≥0∞).toReal =
        if p.1 = p.2 then (r ^ 2) ^ p.1.length else 0 := by
    intro p
    split_ifs
    · rw [two_toReal, Real.rpow_two, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hr0, ← pow_mul, mul_comm, pow_mul]
    · rw [norm_zero, Real.zero_rpow two_toReal_pos.ne']
  simp_rw [hterm]
  have hsub : s.filter (fun p => p.1 = p.2) ⊆ diagWordsBelow V N := by
    intro ⟨w₁, w₂⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hmem, hEq⟩
    dsimp only at hEq
    subst hEq
    refine Finset.mem_biUnion.mpr ⟨w₁.length, Finset.mem_range.mpr ?_, ?_⟩
    · exact Nat.lt_succ_of_le (Finset.le_sup (f := fun p : List V × List V => p.1.length) hmem)
    · exact Finset.mem_map.mpr ⟨w₁, mem_wordsOfLength_iff.mpr rfl, rfl⟩
  calc
    (∑ p ∈ s, if p.1 = p.2 then (r ^ 2) ^ p.1.length else 0)
        = ∑ p ∈ s.filter (fun p => p.1 = p.2), (r ^ 2) ^ p.1.length := by
          rw [← Finset.sum_filter]
    _ ≤ ∑ p ∈ diagWordsBelow V N, (r ^ 2) ^ p.1.length := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ n ∈ Finset.range N, q ^ n := by
          unfold diagWordsBelow
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun n _ => ?_
            rw [Finset.sum_map]
            have hconst : ∀ w ∈ wordsOfLength V n,
                (r ^ 2) ^ ((⟨fun w => (w, w), fun _ _ h => (Prod.mk.inj h).1⟩ :
                  List V ↪ List V × List V) w).1.length = (r ^ 2) ^ n := by
              intro w hw
              change (r ^ 2) ^ w.length = (r ^ 2) ^ n
              rw [mem_wordsOfLength_iff.mp hw]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_wordsOfLength,
                nsmul_eq_mul, Nat.cast_pow, ← mul_pow]
          · intro n₁ _ n₂ _ hne t ht₁ ht₂ p hp
            rcases Finset.mem_map.mp (ht₁ hp) with ⟨w₁, hw₁, rfl⟩
            rcases Finset.mem_map.mp (ht₂ hp) with ⟨w₂, hw₂, hEq⟩
            have hw : w₂ = w₁ := (Prod.mk.inj hEq).1
            subst hw
            exact False.elim
              (hne ((mem_wordsOfLength_iff.mp hw₁).symm.trans (mem_wordsOfLength_iff.mp hw₂)))
    _ ≤ 1 / (1 - q) := geom_sum_le_inv_one_sub hq0 hr1 N

/-- Every `lam ∈ (0, √|V|)` is an exact right eigenvalue (and Appendix-C Hermitian-square
eigenvalue) of `objectiveOp (fockNPO V)`. -/
theorem fockNPO_hasHermitianSqEigenvalue {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {lam : ℝ} (hpos : 0 < lam) (hlt : lam < Real.sqrt (Fintype.card V)) :
    HasHermitianSqEigenvalue (objectiveOp (fockNPO V)) lam := by
  rw [← hasRightEigenvalue_iff_hasHermitianSqEigenvalue hpos.le]
  have hk_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let r : ℝ := lam / (Fintype.card V : ℝ)
  have hr0 : 0 ≤ r := div_nonneg hpos.le hk_pos.le
  have hr1 : (Fintype.card V : ℝ) * r ^ 2 < 1 := by
    have hsq : lam ^ 2 < (Fintype.card V : ℝ) := by
      have h1 := sq_lt_sq₀ hpos.le (Real.sqrt_nonneg _) |>.mpr hlt
      rwa [Real.sq_sqrt hk_pos.le] at h1
    dsimp only [r]
    rw [div_pow, mul_div_assoc', div_lt_one (sq_pos_of_pos hk_pos)]
    nlinarith
  let ψ : L2Seq (List V × List V) :=
    ⟨fun p => if p.1 = p.2 then ((r : ℂ) ^ p.1.length) else 0, memℓp_fockEigFun hr0 hr1⟩
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have h1 : ψ ([], []) = (0 : L2Seq (List V × List V)) ([], []) := congrArg (fun f => f ([], [])) h0
    change (1 : ℂ) = 0 at h1
    exact one_ne_zero h1
  have hDψ : (fockNPO V).D ψ = ψ := by
    apply lp.ext; funext ⟨w₁, w₂⟩
    change (if w₁ = w₂ then ψ (w₁, w₂) else 0) = ψ (w₁, w₂)
    by_cases h : w₁ = w₂ <;> simp [ψ, h]
  have hMψ : objectiveOp (fockNPO V) ψ = (lam : ℂ) • ψ := by
    unfold objectiveOp
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hDψ]
    apply lp.ext; funext ⟨w₁, w₂⟩
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hw : w₁ = w₂
    · subst hw
      have hsum_apply : (((∑ g : V, (fockNPO V).U g g) ψ)) (w₁, w₁) =
          ∑ g : V, ((fockNPO V).U g g ψ) (w₁, w₁) := by
        rw [sum_apply, lp.coeFn_sum]
        simp
      change (if w₁ = w₁ then (((∑ g : V, (fockNPO V).U g g) ψ)) (w₁, w₁) else 0) =
        (lam : ℂ) * ψ (w₁, w₁)
      simp only [↓reduceIte, hsum_apply]
      have hterm : ∀ g : V, ((fockNPO V).U g g ψ) (w₁, w₁) = (r : ℂ) * (r : ℂ) ^ w₁.length := by
        intro g
        change ψ (g :: w₁, g :: w₁) = _
        simp [ψ, pow_succ']
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hkC : ((Fintype.card V : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hkr : ((Fintype.card V : ℕ) : ℂ) * (r : ℂ) = (lam : ℂ) := by
        dsimp only [r]
        push_cast
        exact mul_div_cancel₀ (lam : ℂ) hkC
      change (((Fintype.card V : ℕ) : ℂ) * ((r : ℂ) * (r : ℂ) ^ w₁.length)) =
        (lam : ℂ) * (if w₁ = w₁ then (r : ℂ) ^ w₁.length else 0)
      simp only [↓reduceIte, ← mul_assoc, hkr]
    · change (if w₁ = w₂ then (((∑ g : V, (fockNPO V).U g g) ψ)) (w₁, w₂) else 0) =
        (lam : ℂ) * (if w₁ = w₂ then (r : ℂ) ^ w₁.length else 0)
      simp [hw]
  exact Or.inr ⟨hpos, ψ, hψ_ne, hMψ⟩

/-- Reindex a `MeiburgNPOOperatorData V' H` along an equivalence `e : V ≃ V'` (used to witness
Hilbert spaces in `Type` for arbitrary universe `V : Type*`). -/
def reindexNPO {V V' : Type*} (e : V ≃ V')
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (op : MeiburgNPOOperatorData V' H) : MeiburgNPOOperatorData V H where
  U_L g := op.U_L (e g)
  U_R h := op.U_R (e h)
  U g h := op.U (e g) (e h)
  S := op.S
  D := op.D
  F := op.F

theorem objectiveOp_reindexNPO {V V' : Type*} [Fintype V] [Fintype V'] (e : V ≃ V')
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (op : MeiburgNPOOperatorData V' H) :
    objectiveOp (reindexNPO e op) = objectiveOp op := by
  unfold objectiveOp reindexNPO
  dsimp only
  congr 2
  exact Equiv.sum_comp e (fun x => op.U x x)

/-- **Universal Fock-Space Lower Bound on Forward-Closed Commuting-Operator Value**:
For every nonempty finite graph `G : SimpleGraph V`,
`√|V| ≤ meiburgForwardCommutingValue G`. -/
theorem sqrt_card_le_meiburgForwardCommutingValue {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    Real.sqrt (Fintype.card V) ≤ meiburgForwardCommutingValue G := by
  classical
  by_contra hlt
  have hlt' : meiburgForwardCommutingValue G < Real.sqrt (Fintype.card V) := lt_of_not_ge hlt
  have h0_le : 0 ≤ meiburgForwardCommutingValue G :=
    le_csSup (bddAbove_forwardCommutingScoreSet G) (zero_mem_forwardCommutingScoreSet G)
  let lam : ℝ := (meiburgForwardCommutingValue G + Real.sqrt (Fintype.card V)) / 2
  have hpos : 0 < lam := by dsimp only [lam]; linarith
  have hlam_lt : lam < Real.sqrt (Fintype.card V) := by dsimp only [lam]; linarith
  let k : ℕ := Fintype.card V
  let e : V ≃ Fin k := Fintype.equivFin V
  have : Nonempty (Fin k) := e.symm.nonempty
  have hval' := (fockNPO_valid (V := Fin k) (⊤ : SimpleGraph (Fin k))).1
  let opV : MeiburgNPOOperatorData V (L2Seq (List (Fin k) × List (Fin k))) :=
    reindexNPO e (fockNPO (Fin k))
  have hvalidV : IsMeiburgForwardNPO G opV :=
    { left :=
        { comm := fun g h => hval'.1.comm (e g) (e h)
          prod_eq := fun g h => hval'.1.prod_eq (e g) (e h)
          ul_dom_le := fun g => hval'.1.ul_dom_le (e g)
          ul_cod_le := fun g => hval'.1.ul_cod_le (e g)
          ul_partialIso := fun g => hval'.1.ul_partialIso (e g)
          ur_dom_le := fun h => hval'.1.ur_dom_le (e h)
          ur_cod_le := fun h => hval'.1.ur_cod_le (e h)
          ur_partialIso := fun h => hval'.1.ur_partialIso (e h)
          swap_selfAdjoint := hval'.1.swap_selfAdjoint
          swap_sq := hval'.1.swap_sq
          swap_intertwine := fun g => hval'.1.swap_intertwine (e g)
          diag_selfAdjoint := hval'.1.diag_selfAdjoint
          diag_idem := hval'.1.diag_idem
          final_selfAdjoint := hval'.1.final_selfAdjoint
          final_idem := hval'.1.final_idem
          swap_comm_diag := hval'.1.swap_comm_diag
          swap_comm_final := hval'.1.swap_comm_final
          diag_comm_final := hval'.1.diag_comm_final
          diag_le_final := hval'.1.diag_le_final
          diag_closed := fun g => hval'.1.diag_closed (e g)
          confusable_orth := fun g h hadj =>
            hval'.1.confusable_orth (e g) (e h) (e.injective.ne (G.ne_of_adj hadj)) }
      right :=
        ⟨fun g => hval'.2.1 (e g),
         fun g h hadj => hval'.2.2 (e g) (e h) (e.injective.ne (G.ne_of_adj hadj))⟩ }
  have hlam' : lam < Real.sqrt (Fintype.card (Fin k)) := by simpa [k] using hlam_lt
  have hscore : HasHermitianSqEigenvalue (objectiveOp opV) lam := by
    rw [objectiveOp_reindexNPO e (fockNPO (Fin k))]
    exact fockNPO_hasHermitianSqEigenvalue hpos hlam'
  have hmem : lam ∈ forwardCommutingScoreSet G :=
    Or.inr ⟨L2Seq (List (Fin k) × List (Fin k)), inferInstance, inferInstance, inferInstance,
      opV, hvalidV, hscore⟩
  have hlam_le : lam ≤ meiburgForwardCommutingValue G :=
    le_csSup (bddAbove_forwardCommutingScoreSet G) hmem
  dsimp only [lam] at hlam_le
  linarith

/-- **Universal Fock-Space Lower Bound on Backwards-Closed Commuting-Operator Value**:
For every nonempty finite graph `G : SimpleGraph V`,
`√|V| ≤ meiburgBackwardCommutingValue G`. -/
theorem sqrt_card_le_meiburgBackwardCommutingValue {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    Real.sqrt (Fintype.card V) ≤ meiburgBackwardCommutingValue G := by
  classical
  by_contra hlt
  have hlt' : meiburgBackwardCommutingValue G < Real.sqrt (Fintype.card V) := lt_of_not_ge hlt
  have h0_le : 0 ≤ meiburgBackwardCommutingValue G :=
    le_csSup (bddAbove_backwardCommutingScoreSet G) (zero_mem_backwardCommutingScoreSet G)
  let lam : ℝ := (meiburgBackwardCommutingValue G + Real.sqrt (Fintype.card V)) / 2
  have hpos : 0 < lam := by dsimp only [lam]; linarith
  have hlam_lt : lam < Real.sqrt (Fintype.card V) := by dsimp only [lam]; linarith
  let k : ℕ := Fintype.card V
  let e : V ≃ Fin k := Fintype.equivFin V
  have : Nonempty (Fin k) := e.symm.nonempty
  have hval' := (fockNPO_valid (V := Fin k) (⊤ : SimpleGraph (Fin k))).2
  let opV : MeiburgNPOOperatorData V (L2Seq (List (Fin k) × List (Fin k))) :=
    reindexNPO e (fockNPO (Fin k))
  have hvalidV : IsMeiburgBackwardNPO G opV :=
    { left :=
        { comm := fun g h => hval'.1.comm (e g) (e h)
          prod_eq := fun g h => hval'.1.prod_eq (e g) (e h)
          ul_dom_le := fun g => hval'.1.ul_dom_le (e g)
          ul_cod_le := fun g => hval'.1.ul_cod_le (e g)
          ul_partialIso := fun g => hval'.1.ul_partialIso (e g)
          ur_dom_le := fun h => hval'.1.ur_dom_le (e h)
          ur_cod_le := fun h => hval'.1.ur_cod_le (e h)
          ur_partialIso := fun h => hval'.1.ur_partialIso (e h)
          swap_selfAdjoint := hval'.1.swap_selfAdjoint
          swap_sq := hval'.1.swap_sq
          swap_intertwine := fun g => hval'.1.swap_intertwine (e g)
          diag_selfAdjoint := hval'.1.diag_selfAdjoint
          diag_idem := hval'.1.diag_idem
          final_selfAdjoint := hval'.1.final_selfAdjoint
          final_idem := hval'.1.final_idem
          swap_comm_diag := hval'.1.swap_comm_diag
          swap_comm_final := hval'.1.swap_comm_final
          diag_comm_final := hval'.1.diag_comm_final
          diag_le_final := hval'.1.diag_le_final
          diag_closed := fun g => hval'.1.diag_closed (e g)
          confusable_orth := fun g h hadj =>
            hval'.1.confusable_orth (e g) (e h) (e.injective.ne (G.ne_of_adj hadj)) }
      right :=
        ⟨fun g => hval'.2.1 (e g),
         fun g h hadj => hval'.2.2 (e g) (e h) (e.injective.ne (G.ne_of_adj hadj))⟩ }
  have hlam' : lam < Real.sqrt (Fintype.card (Fin k)) := by simpa [k] using hlam_lt
  have hscore : HasHermitianSqEigenvalue (objectiveOp opV) lam := by
    rw [objectiveOp_reindexNPO e (fockNPO (Fin k))]
    exact fockNPO_hasHermitianSqEigenvalue hpos hlam'
  have hmem : lam ∈ backwardCommutingScoreSet G :=
    Or.inr ⟨L2Seq (List (Fin k) × List (Fin k)), inferInstance, inferInstance, inferInstance,
      opV, hvalidV, hscore⟩
  have hlam_le : lam ≤ meiburgBackwardCommutingValue G :=
    le_csSup (bddAbove_backwardCommutingScoreSet G) hmem
  dsimp only [lam] at hlam_le
  linarith

end

end TruthMines.ShannonCapacityComputability
