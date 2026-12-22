import TruthMines.NeumannUniversal.Plancherel
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# The Neumann form domain of a bounded set

`V` is the closure in `L²(Ω)^(n+1)` of pairs of a smooth function and its scaled gradient. No
boundary regularity or compactness is used. Restrictions of smooth functions are stable under
multiplication by coordinates and contain the plane waves, which gives a `WaveModel`.
-/

open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate Real ContDiff

noncomputable section
namespace TruthMines.NeumannUniversal

/-- A bounded measurable set of positive volume with a frequency scale. -/
structure Setup (n : ℕ) where
  Ω : Set (Space n)
  meas : MeasurableSet Ω
  bdd : Bornology.IsBounded Ω
  pos : 0 < volume.real Ω
  s : ℝ
  s_pos : 0 < s

/-- Partial derivative of a complex function. -/
def pd {n : ℕ} (a : Fin n) (u : Space n → ℂ) (x : Space n) : ℂ := fderiv ℝ u x (dir a)

namespace Setup

variable {n : ℕ} (S : Setup n)

abbrev μ : Measure (Space n) := volume.restrict S.Ω
abbrev L := Lp ℂ 2 S.μ

instance : IsFiniteMeasure S.μ := isFiniteMeasure_restrict.mpr S.bdd.measure_lt_top.ne

lemma bound {E : Type*} [NormedAddCommGroup E] {f : Space n → E} (hf : Continuous f) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ S.Ω, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := S.bdd.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun x hx => (hC x (subset_closure hx)).trans (le_max_left _ _)⟩

lemma memLp {f : Space n → ℂ} (hf : Continuous f) : MemLp f 2 S.μ := by
  obtain ⟨C, -, hC⟩ := S.bound hf
  exact MemLp.of_bound hf.aestronglyMeasurable C (ae_restrict_of_forall_mem S.meas hC)

/-- Class of a continuous function. -/
def cls (f : Space n → ℂ) (hf : Continuous f) : S.L := (S.memLp hf).toLp f

lemma cls_ae (f : Space n → ℂ) (hf : Continuous f) : S.cls f hf =ᵐ[S.μ] f := MemLp.coeFn_toLp _

lemma cls_eq {f : Space n → ℂ} (hf : Continuous f) {g : S.L} (h : g =ᵐ[S.μ] f) :
    S.cls f hf = g := Lp.ext ((S.cls_ae f hf).trans h.symm)

lemma norm_cls (f : Space n → ℂ) (hf : Continuous f) :
    ‖S.cls f hf‖ ^ 2 = ∫ x in S.Ω, ‖f x‖ ^ 2 := by
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) (S.cls f hf)
  rw [L2.inner_def] at h
  have h2 : ∫ x, ⟪S.cls f hf x, S.cls f hf x⟫_ℂ ∂S.μ = ((∫ x in S.Ω, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [S.cls_ae f hf] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K]; simp
  rw [h2] at h
  exact h.symm.trans (Complex.ofReal_re _)

lemma mul_bound (m : Space n → ℝ) (hm : Continuous m) (g : S.L) :
    ∀ᵐ x ∂S.μ, ‖(m x : ℂ) * g x‖ ≤ (S.bound hm).choose * ‖g x‖ :=
  ae_restrict_of_forall_mem S.meas fun x hx => by
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right ((S.bound hm).choose_spec.2 x hx) (norm_nonneg _)

lemma mul_memLp (m : Space n → ℝ) (hm : Continuous m) (g : S.L) :
    MemLp (fun x => (m x : ℂ) * g x) 2 S.μ :=
  (Lp.memLp g).of_le_mul ((Complex.continuous_ofReal.comp hm).aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable g)) (S.mul_bound m hm g)

/-- Multiplication by a continuous real function. -/
def mul (m : Space n → ℝ) (hm : Continuous m) : S.L →L[ℂ] S.L :=
  LinearMap.mkContinuous
    { toFun := fun g => (S.mul_memLp m hm g).toLp _
      map_add' := fun g h => Lp.ext <| by
        filter_upwards [(S.mul_memLp m hm (g + h)).coeFn_toLp, (S.mul_memLp m hm g).coeFn_toLp, (S.mul_memLp m hm h).coeFn_toLp,
          Lp.coeFn_add g h, Lp.coeFn_add ((S.mul_memLp m hm g).toLp _) ((S.mul_memLp m hm h).toLp _)] with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
      map_smul' := fun c g => Lp.ext <| by
        filter_upwards [(S.mul_memLp m hm (c • g)).coeFn_toLp, (S.mul_memLp m hm g).coeFn_toLp,
          Lp.coeFn_smul c g, Lp.coeFn_smul c ((S.mul_memLp m hm g).toLp _)] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]
        ring }
    (S.bound hm).choose fun g => by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [S.mul_bound m hm g, (S.mul_memLp m hm g).coeFn_toLp] with x h1 h2
      change ‖(S.mul_memLp m hm g).toLp _ x‖ ≤ _
      rw [h2]; exact h1

lemma mul_ae (m : Space n → ℝ) (hm : Continuous m) (g : S.L) :
    S.mul m hm g =ᵐ[S.μ] fun x => (m x : ℂ) * g x :=
  (S.mul_memLp m hm g).coeFn_toLp

lemma mul_symm (m : Space n → ℝ) (hm : Continuous m) (g h : S.L) :
    ⟪S.mul m hm g, h⟫_ℂ = ⟪g, S.mul m hm h⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [S.mul_ae m hm g, S.mul_ae m hm h] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply]
  simp only [map_mul, Complex.conj_ofReal]
  ring

lemma mul_cls (m : Space n → ℝ) (hm : Continuous m) (f : Space n → ℂ) (hf : Continuous f) :
    S.mul m hm (S.cls f hf) = S.cls (fun x => (m x : ℂ) * f x) (by fun_prop) := by
  symm
  refine S.cls_eq _ ?_
  filter_upwards [S.mul_ae m hm (S.cls f hf), S.cls_ae f hf] with x h1 h2
  rw [h1, h2]

lemma cls_add (f g : Space n → ℂ) (hf : Continuous f) (hg : Continuous g)
    (h : Continuous (f + g)) : S.cls (f + g) h = S.cls f hf + S.cls g hg := MemLp.toLp_add _ _

lemma cls_smul (c : ℂ) (f : Space n → ℂ) (hf : Continuous f) (h : Continuous (c • f)) :
    S.cls (c • f) h = c • S.cls f hf := MemLp.toLp_const_smul _ _

/-- Smooth complex functions on the whole space. -/
def smooth (n : ℕ) : Submodule ℂ (Space n → ℂ) where
  carrier := {u | ContDiff ℝ ∞ u}
  add_mem' {u v} (h1 : ContDiff ℝ ∞ u) (h2 : ContDiff ℝ ∞ v) := ContDiff.add h1 h2
  zero_mem' := (contDiff_const : ContDiff ℝ ∞ fun _ : Space n => (0 : ℂ))
  smul_mem' c u (h : ContDiff ℝ ∞ u) := h.const_smul c

lemma smooth_cont (u : smooth n) : Continuous u.1 := ContDiff.continuous (n := ∞) u.2

lemma pd_cont (a : Fin n) (u : smooth n) : Continuous (pd a u.1) := by
  have h : ContDiff ℝ ∞ u.1 := u.2
  exact (h.continuous_fderiv (by simp)).clm_apply continuous_const

lemma pd_diff (u : smooth n) : Differentiable ℝ u.1 :=
  ContDiff.differentiable (n := ∞) u.2 (by simp)

/-- Graph space. -/
abbrev G := PiLp 2 fun _ : Option (Fin n) => S.L

/-- A smooth function with its scaled gradient. -/
def jet : smooth n →ₗ[ℂ] S.G where
  toFun u := WithLp.toLp 2 fun o => match o with
    | none => S.cls u.1 (smooth_cont u)
    | some a => ((S.s⁻¹ : ℝ) : ℂ) • S.cls (pd a u.1) (pd_cont a u)
  map_add' u v := by
    ext1 o
    rcases o with _ | a
    · exact S.cls_add u.1 v.1 (smooth_cont u) (smooth_cont v) (smooth_cont (u + v))
    · change ((S.s⁻¹ : ℝ) : ℂ) • S.cls (pd a (u + v).1) (pd_cont a (u + v)) =
        ((S.s⁻¹ : ℝ) : ℂ) • S.cls (pd a u.1) (pd_cont a u) +
          ((S.s⁻¹ : ℝ) : ℂ) • S.cls (pd a v.1) (pd_cont a v)
      rw [← smul_add, ← S.cls_add _ _ _ _ ((pd_cont a u).add (pd_cont a v))]
      congr 2
      funext x
      simp only [pd, Submodule.coe_add, Pi.add_apply]
      rw [fderiv_add (pd_diff u x) (pd_diff v x)]; rfl
  map_smul' c u := by
    ext1 o
    rcases o with _ | a
    · exact S.cls_smul c u.1 (smooth_cont u) (smooth_cont (c • u))
    · change ((S.s⁻¹ : ℝ) : ℂ) • S.cls (pd a (c • u).1) (pd_cont a (c • u)) =
        c • ((S.s⁻¹ : ℝ) : ℂ) • S.cls (pd a u.1) (pd_cont a u)
      rw [smul_comm, ← S.cls_smul c _ _ ((pd_cont a u).const_smul c)]
      congr 2
      funext x
      simp only [pd, Submodule.coe_smul, Pi.smul_apply]
      rw [fderiv_const_smul (pd_diff u x)]; rfl

lemma jet_none (u : smooth n) :
    S.jet u none = S.cls u.1 (smooth_cont u) := rfl

lemma jet_some (u : smooth n) (a : Fin n) :
    S.jet u (some a) = ((S.s⁻¹ : ℝ) : ℂ) • S.cls (pd a u.1) (pd_cont a u) := rfl

/-- Form domain. -/
def V : Submodule ℂ S.G := (LinearMap.range S.jet).topologicalClosure

instance : CompleteSpace S.V := Submodule.topologicalClosure.completeSpace _

lemma coord_cont (a : Fin n) : Continuous fun x : Space n => S.s * x a := by fun_prop

/-- Component of the graph space. -/
abbrev comp (o : Option (Fin n)) : S.G →L[ℂ] S.L :=
  PiLp.proj 2 (fun _ : Option (Fin n) => S.L) o

/-- Components of coordinate multiplication on the graph space. -/
def shiftComp (a : Fin n) : Option (Fin n) → (S.G →L[ℂ] S.L)
  | none => S.mul _ (S.coord_cont a) ∘L S.comp none
  | some b => S.mul _ (S.coord_cont a) ∘L S.comp (some b) + if b = a then S.comp none else 0

/-- Coordinate multiplication on the graph space. -/
def shift (a : Fin n) : S.G →L[ℂ] S.G :=
  (PiLp.continuousLinearEquiv 2 ℂ fun _ : Option (Fin n) => S.L).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (S.shiftComp a)

lemma shift_none (a : Fin n) (g : S.G) :
    S.shift a g none = S.mul _ (S.coord_cont a) (g none) := rfl

lemma shift_some (a b : Fin n) (g : S.G) : S.shift a g (some b) =
    S.mul _ (S.coord_cont a) (g (some b)) + if b = a then g none else 0 := by
  change (S.mul _ (S.coord_cont a) ∘L S.comp (some b) +
    if b = a then S.comp none else 0) g = _
  split_ifs <;> simp

/-- Smooth function times a scaled coordinate. -/
def coordMul (a : Fin n) (u : smooth n) : smooth n :=
  ⟨fun x => ((S.s * x a : ℝ) : ℂ) * u.1 x, by
    have h : ContDiff ℝ ∞ fun x : Space n => S.s * x a := by fun_prop
    exact (Complex.ofRealCLM.contDiff.comp h).mul u.2⟩

lemma pd_coordMul (a b : Fin n) (u : smooth n) : pd b (S.coordMul a u).1 =
    (fun x => ((S.s * x a : ℝ) : ℂ) * pd b u.1 x) + if b = a then (S.s : ℂ) • u.1 else 0 := by
  funext x
  have h1 : HasFDerivAt (fun x : Space n => ((S.s * x a : ℝ) : ℂ))
      (Complex.ofRealCLM ∘L (S.s • (EuclideanSpace.proj a : Space n →L[ℝ] ℝ))) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x
      (((EuclideanSpace.proj a : Space n →L[ℝ] ℝ).hasFDerivAt).const_smul S.s)
  have h2 := h1.mul (pd_diff u x).hasFDerivAt
  change fderiv ℝ ((fun x : Space n => ((S.s * x a : ℝ) : ℂ)) * u.1) x (dir b) = _
  rw [h2.fderiv]
  by_cases hba : b = a
  · subst hba; simp [pd]; ring
  · simp [pd, hba, Ne.symm hba]

lemma shift_jet (a : Fin n) (u : smooth n) : S.shift a (S.jet u) = S.jet (S.coordMul a u) := by
  ext1 o
  rcases o with _ | b
  · rw [shift_none, jet_none, jet_none, mul_cls]; rfl
  · rw [shift_some, jet_some, jet_some, jet_none, map_smul, mul_cls]
    have hu : Continuous u.1 := smooth_cont u
    have hp := pd_cont b u
    by_cases hba : b = a
    · have h1 : pd b (S.coordMul a u).1 =
          (fun x => ((S.s * x a : ℝ) : ℂ) * pd b u.1 x) + (S.s : ℂ) • u.1 := by
        rw [pd_coordMul]; simp [hba]
      have h2 : S.cls _ (pd_cont b (S.coordMul a u)) =
          S.cls ((fun x => ((S.s * x a : ℝ) : ℂ) * pd b u.1 x) + (S.s : ℂ) • u.1)
            (by rw [← h1]; exact pd_cont b _) := by congr 1
      rw [h2, S.cls_add _ _ (by fun_prop) (by fun_prop), S.cls_smul _ _ hu, smul_add, smul_smul]
      simp [hba, S.s_pos.ne']
    · have h1 : pd b (S.coordMul a u).1 = fun x => ((S.s * x a : ℝ) : ℂ) * pd b u.1 x := by
        rw [pd_coordMul]; simp [hba]
      simp only [hba, ite_false, add_zero, h1]

lemma shift_mem (a : Fin n) (v : S.V) : S.shift a v.1 ∈ S.V := by
  refine map_mem_closure (S.shift a).continuous v.2 ?_
  rintro _ ⟨u, rfl⟩
  exact ⟨S.coordMul a u, (S.shift_jet a u).symm⟩

/-- Normalization of the plane waves. -/
def amp : ℝ := (Real.sqrt (volume.real S.Ω))⁻¹

lemma amp_sq : S.amp ^ 2 = (volume.real S.Ω)⁻¹ := by
  rw [amp, inv_pow, Real.sq_sqrt S.pos.le]

/-- Normalized plane wave as a smooth function. -/
def planeWave (ξ : Space n) : smooth n :=
  ⟨(S.amp : ℂ) • osc S.s ξ, by
    have h : ContDiff ℝ ∞ (osc S.s ξ) := (osc_contDiff S.s ξ).of_le le_top
    exact h.const_smul (S.amp : ℂ)⟩

lemma pd_planeWave (a : Fin n) (ξ : Space n) : pd a (S.planeWave ξ).1 =
    ((S.s : ℂ) * (Complex.I * (ξ a : ℂ))) • (S.planeWave ξ).1 := by
  funext x
  have h1 : HasFDerivAt (fun x : Space n => S.s * ⟪ξ, x⟫_ℝ) (S.s • innerSL ℝ ξ) x :=
    ((innerSL ℝ ξ).hasFDerivAt).const_smul S.s
  have h2 := (((Complex.ofRealCLM.hasFDerivAt.comp x h1).const_mul Complex.I).cexp).const_smul
    (S.amp : ℂ)
  have h3 : fderiv ℝ (S.planeWave ξ).1 x = _ := h2.fderiv
  rw [pd, h3]
  simp [planeWave, osc, EuclideanSpace.inner_single_right]
  ring

/-- The Neumann model. -/
def model : WaveModel n S.V S.L where
  J := (S.comp none).toLinearMap ∘ₗ S.V.subtype
  D a := (S.comp (some a)).toLinearMap ∘ₗ S.V.subtype
  X a := ((S.shift a).toLinearMap ∘ₗ S.V.subtype).codRestrict S.V (S.shift_mem a)
  x a := (S.mul _ (S.coord_cont a)).toLinearMap
  x_symm a := S.mul_symm _ _
  J_X a v := S.shift_none a v.1
  D_X a b v := S.shift_some a b v.1
  W ξ := ⟨S.jet (S.planeWave ξ), Submodule.le_topologicalClosure _ ⟨_, rfl⟩⟩
  D_W a ξ := by
    change S.jet (S.planeWave ξ) (some a) = _ • S.jet (S.planeWave ξ) none
    have hc : Continuous (S.planeWave ξ).1 := smooth_cont _
    have h : S.cls _ (pd_cont a (S.planeWave ξ)) =
        S.cls (((S.s : ℂ) * (Complex.I * (ξ a : ℂ))) • (S.planeWave ξ).1) (by fun_prop) := by
      congr 1; exact S.pd_planeWave a ξ
    rw [jet_some, jet_none, h, S.cls_smul _ _ hc, smul_smul]
    congr 1
    have : (S.s : ℂ) ≠ 0 := by exact_mod_cast S.s_pos.ne'
    push_cast
    field_simp
  norm_W ξ := by
    change ‖S.cls (S.planeWave ξ).1 (smooth_cont _)‖ = 1
    have h := S.norm_cls (S.planeWave ξ).1 (smooth_cont _)
    have h2 : ∀ x, ‖(S.planeWave ξ).1 x‖ ^ 2 = (volume.real S.Ω)⁻¹ := fun x => by
      simp only [planeWave, Pi.smul_apply, norm_smul, norm_osc, Complex.norm_real, mul_one]
      rw [Real.norm_eq_abs, sq_abs, amp_sq]
    simp_rw [h2] at h
    rw [setIntegral_const, smul_eq_mul, mul_inv_cancel₀ S.pos.ne'] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

/-- Plancherel constant. -/
def kap : ℝ := (volume.real S.Ω)⁻¹ * (2 * π / S.s) ^ n

lemma inner_wave (g : S.L) (ξ : Space n) :
    ⟪g, S.model.J (S.model.W ξ)⟫_ℂ = (S.amp : ℂ) * pair S.Ω S.s g ξ := by
  change ⟪g, S.cls (S.planeWave ξ).1 (smooth_cont _)⟫_ℂ = _
  rw [L2.inner_def, pair, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [S.cls_ae (S.planeWave ξ).1 (smooth_cont _)]
    with x hx
  rw [hx, RCLike.inner_apply]
  simp only [planeWave, Pi.smul_apply, smul_eq_mul]
  ring

lemma calculus : WaveCalculus S.model S.kap where
  nonneg := by
    have := S.pos; have := S.s_pos
    unfold kap; positivity
  cont g := by
    simp_rw [inner_wave]
    exact continuous_const.mul (pair_continuous ((Lp.memLp g).integrable (by norm_num)) _)
  deriv g a ξ := by
    obtain ⟨R, -, hR⟩ := S.bound (f := fun x : Space n => x) continuous_id
    have h := pair_deriv ((Lp.memLp g).integrable (by norm_num)) S.meas S.s hR a ξ
    simp_rw [inner_wave]
    refine HasDerivAt.congr_deriv (HasDerivAt.const_mul (S.amp : ℂ) h) ?_
    change _ = Complex.I * ⟪g, S.mul _ (S.coord_cont a)
      (S.cls (S.planeWave ξ).1 (smooth_cont _))⟫_ℂ
    rw [mul_cls, L2.inner_def, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [S.cls_ae (fun x => ((S.s * x a : ℝ) : ℂ) * (S.planeWave ξ).1 x) (by
      have : Continuous (S.planeWave ξ).1 := smooth_cont _
      fun_prop)] with x hx
    rw [hx, RCLike.inner_apply]
    simp only [planeWave, Pi.smul_apply, smul_eq_mul]
    ring
  int g h := by
    have hp := (pair_plancherel S.meas S.bdd.measure_lt_top.ne S.s_pos (Lp.memLp g)
      (Lp.memLp h)).1
    refine (hp.const_mul ((S.amp : ℂ) ^ 2)).congr (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [inner_wave, map_mul, Complex.conj_ofReal]
    ring
  plancherel g h := by
    have hp := (pair_plancherel S.meas S.bdd.measure_lt_top.ne S.s_pos (Lp.memLp g)
      (Lp.memLp h)).2
    have he : ∀ ξ, conj ⟪g, S.model.J (S.model.W ξ)⟫_ℂ * ⟪h, S.model.J (S.model.W ξ)⟫_ℂ =
        (S.amp : ℂ) ^ 2 * (conj (pair S.Ω S.s g ξ) * pair S.Ω S.s h ξ) := fun ξ => by
      simp only [inner_wave, map_mul, Complex.conj_ofReal]; ring
    simp_rw [he]
    rw [integral_const_mul, hp, L2.inner_def, ← Complex.ofReal_pow, amp_sq, kap, ← mul_assoc,
      ← Complex.ofReal_mul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [RCLike.inner_apply]
    exact mul_comm _ _

end Setup
end TruthMines.NeumannUniversal
