module

public import TruthMines.Core.Geometry.Hodge.ComplexTori.DolbeaultHomotopy
public import TruthMines.Core.Geometry.Hodge.ComplexTori.LefschetzWedge

/-! # Nonresonant translated Fourier differential on a complex torus

The scalar Dolbeault complex with a constant unitary connection has a
translated Fourier symbol. A nonintegral phase excludes all resonances,
including the zero integer frequency. Uniformly bounded Koszul insertion
preserves rapid decay. Both the bottom kernel and all positive-degree
cohomology vanish. -/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.Geometry.Hodge.TorusShiftedDolbeault

noncomputable section
open scoped BigOperators ContDiff
open Classical

section ShiftedDolbeault

open TruthMines.Core.Geometry.Hodge.TorusHodge
open TruthMines.Core.Geometry.Hodge.TorusHodge.Spectral
open TorusDolbeaultSymbols TorusDolbeaultModes TorusDolbeaultFourier
open TorusFourierSynthesis TorusFourierWeights TorusModeVector DerivativeTypes
open ContinuousAlternatingMap

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [Fintype ι]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
  (b : Module.Basis ι ℤ L)

/-- The antiholomorphic logarithmic derivative of a real-phase character. -/
public def shiftEta (r : ι → ℝ) : E →L[ℝ] ℂ :=
  minusPart (realModeLinear L b r)

private theorem shiftEta_im (r : ι → ℝ) (x : E) :
    (shiftEta L b r x).im = Real.pi * (∑ j, r j * (b.ofZLatticeBasis ℝ L).coord j x) := by
  simp only [shiftEta, minusPart, _root_.smul_apply, _root_.add_apply,
    ContinuousLinearMap.comp_apply, Slots.J_apply, smul_eq_mul, Complex.mul_im, Complex.add_im,
    Complex.add_re, Complex.div_re, Complex.div_im, Complex.one_re, Complex.one_im,
    Complex.normSq_ofNat, Complex.I_re, Complex.I_im,realModeLinear_re,realModeLinear_im,zero_mul,one_mul,
    zero_add,add_zero,realModeReal_apply]
  norm_num [Complex.mul_re,Complex.mul_im,realModeLinear_re]
  ring

public theorem shiftEta_I (r : ι → ℝ) (x : E) :
    shiftEta L b r (Complex.I • x) = -Complex.I * shiftEta L b r x := by
  rw [shiftEta,minusPart_complex_smul,Complex.conj_I]
  rfl

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem shiftDirection_coord (r : ι → ℝ) (j : ι) :
    (b.ofZLatticeBasis ℝ L).coord j (realModeDirection (b.ofZLatticeBasis ℝ L) r) = r j := by
  classical
  simp [realModeDirection,Module.Basis.coord_apply,Finsupp.single_apply]

private theorem shiftEta_dir_im (r : ι → ℝ) :
    (shiftEta L b r (realModeDirection (b.ofZLatticeBasis ℝ L) r)).im = Real.pi * realSquares r := by
  simp only [shiftEta_im,shiftDirection_coord,realSquares,pow_two]

private def shiftContraction (r : ι → ℝ) : E :=
  normalizedContraction (shiftEta L b r) (realModeDirection (b.ofZLatticeBasis ℝ L) r)

private theorem shiftContraction_eval (r : ι → ℝ) (hr : 0 < realSquares r) :
    shiftEta L b r (shiftContraction L b r) = 1 := by
  have hn : shiftEta L b r (realModeDirection (b.ofZLatticeBasis ℝ L) r) ≠ 0 := by
    intro h
    have hi := shiftEta_dir_im L b r
    rw [h,Complex.zero_im] at hi
    exact (ne_of_gt (mul_pos Real.pi_pos hr)) hi.symm
  unfold shiftContraction normalizedContraction shiftEta
  rw [minusPart_complex_smul,Complex.conj_conj]
  exact inv_mul_cancel₀ hn

/-- A lower bound on the shifted frequency distance controls the whole
contracting family uniformly, including arbitrarily large frequencies. -/
private theorem shiftContraction_bound (r : ι → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hr : ε ≤ realSquares r) :
    ‖shiftContraction L b r‖ ≤ (1+ε⁻¹)*basisNormSum (b.ofZLatticeBasis ℝ L)/Real.pi := by
  have hs : 0 < realSquares r := hε.trans_le hr
  have hp : Real.pi * realSquares r ≤ ‖shiftEta L b r (realModeDirection (b.ofZLatticeBasis ℝ L) r)‖ := by
    rw [← shiftEta_dir_im L b r]
    exact Complex.im_le_norm _
  have hpositive := (mul_pos Real.pi_pos hs).trans_le hp
  let B := b.ofZLatticeBasis ℝ L
  have hB : 0 ≤ basisNormSum B := Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  have hK : 0 ≤ (1+ε⁻¹)*basisNormSum B/Real.pi := by positivity
  have hOne : 1 ≤ realSquares r / ε := (le_div_iff₀ hε).2 (by simpa using hr)
  have habs (j : ι) : |r j| ≤ realSquares r * (1+ε⁻¹) := by
    have hsq : (r j)^2 ≤ realSquares r :=
      Finset.single_le_sum (fun i _=>sq_nonneg (r i)) (Finset.mem_univ j)
    have hn : |r j| ≤ (r j)^2+1 := by nlinarith [sq_nonneg (|r j|-1/2),sq_abs (r j)]
    calc
      _ ≤ realSquares r+1 := by linarith
      _ ≤ realSquares r+realSquares r/ε := add_le_add_right hOne _
      _ = _ := by ring
  have hd : ‖realModeDirection (b.ofZLatticeBasis ℝ L) r‖ ≤ realSquares r*(1+ε⁻¹)*basisNormSum B := by
    calc
      _ ≤ ∑ j, ‖r j • B j‖ := norm_sum_le _ _
      _ ≤ ∑ j, (realSquares r*(1+ε⁻¹))*‖B j‖ := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (habs j) (norm_nonneg _)
      _ = _ := by rw [basisNormSum,Finset.mul_sum]
  rw [shiftContraction,normalizedContraction,norm_smul,Complex.norm_conj,norm_inv,← div_eq_inv_mul,div_le_iff₀ hpositive]
  calc
    _ ≤ realSquares r*(1+ε⁻¹)*basisNormSum B := hd
    _ = (1+ε⁻¹)*basisNormSum B/Real.pi*(Real.pi*realSquares r) := by
      field_simp [Real.pi_ne_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_left hp hK

/-- A single nonintegral phase coordinate excludes resonance and gives a
strict lower bound for all translated integral frequencies. -/
public theorem shift_gap (α : ι → ℝ) (j : ι) (hn : ∀ m : ℤ, α j ≠ (m : ℝ)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ m : ι → ℤ, ε ≤ realSquares (fun i => (m i : ℝ)+α i) := by
  let z := ⌊α j⌋
  let a := α j-(z:ℝ)
  have h0 : 0 < a := sub_pos.mpr (lt_of_le_of_ne (Int.floor_le _) (Ne.symm (hn z)))
  have h1 : a < 1 := by
    change Int.fract (α j)<1
    exact Int.fract_lt_one _
  let δ := min a (1-a)
  have hδ : 0 < δ := lt_min h0 (sub_pos.mpr h1)
  refine ⟨δ^2,sq_pos_of_pos hδ,fun m=>?_⟩
  have he : (m j : ℝ)+α j = ((m j+z : ℤ):ℝ)+a := by push_cast; dsimp [a]; ring
  have hm : δ ≤ |(m j : ℝ)+α j| := by
    rw [he]
    by_cases hz : 0 ≤ m j+z
    · have hzr : (0:ℝ) ≤ ((m j+z : ℤ):ℝ) := by exact_mod_cast hz
      exact (min_le_left _ _).trans (le_trans (by linarith) (le_abs_self _))
    · have hz' : m j+z ≤ -1 := by omega
      have hzr : ((m j+z : ℤ):ℝ) ≤ -1 := by exact_mod_cast hz'
      exact (min_le_right _ _).trans (le_trans (by linarith) (neg_le_abs _))
  have hsq : δ^2 ≤ ((m j : ℝ)+α j)^2 := by
    rw [← sq_abs ((m j : ℝ)+α j)]
    exact pow_le_pow_left₀ hδ.le hm _
  exact hsq.trans (Finset.single_le_sum (fun i _=>sq_nonneg ((m i:ℝ)+α i)) (Finset.mem_univ j))

variable {k : ℕ}

/-- The Koszul contracting identity for a nonresonant translated frequency. -/
private theorem shiftedKoszul (r : ι → ℝ) (hr : 0 < realSquares r) (a : Alt (k+1) E) :
    antiInterior (shiftContraction L b r) (leftWedge (shiftEta L b r) a) +
      leftWedge (shiftEta L b r) (antiInterior (shiftContraction L b r) a) = a := by
  rw [antiInterior_koszul (shiftEta L b r) (shiftEta_I L b r),
    shiftContraction_eval L b r hr, one_smul]

/-- The translated mode contraction preserves rapid decay, using the uniform
lower bound rather than a bound depending on the individual mode. -/
private theorem shiftedRapid (α : ι → ℝ) {ε : ℝ} (hε : 0<ε)
    (hgap : ∀ m : ι → ℤ, ε ≤ realSquares (fun i=>(m i:ℝ)+α i))
    (a : (ι→ℤ)→Alt (k+1) E) (ha : RapidDecay a) :
    RapidDecay (fun m=>antiInterior (shiftContraction L b (fun i=>(m i:ℝ)+α i)) (a m)) := by
  intro n
  obtain ⟨C,hC,h⟩ := ha n
  let R := (1+ε⁻¹)*basisNormSum (b.ofZLatticeBasis ℝ L)/Real.pi
  have hR : 0 ≤ R := (norm_nonneg _).trans (shiftContraction_bound L b _ hε (hgap 0))
  refine ⟨R*C,mul_nonneg hR hC,fun m=>?_⟩
  calc
    _ ≤ freqHeight m^n * (‖a m‖ * ‖shiftContraction L b (fun i=>(m i:ℝ)+α i)‖) :=
      mul_le_mul_of_nonneg_left (norm_antiInterior_le _ _) (pow_nonneg (height_pos m).le _)
    _ ≤ freqHeight m^n*(‖a m‖*R) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (shiftContraction_bound L b _ hε (hgap m)) (norm_nonneg _))
      (pow_nonneg (height_pos m).le _)
    _ = R*(freqHeight m^n*‖a m‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h m) hR

end ShiftedDolbeault

section ShiftedDolbeaultActual

open TruthMines.Core.Geometry.Hodge.TorusHodge
open TruthMines.Core.Geometry.Hodge.TorusHodge.Spectral
open TorusDolbeaultSymbols TorusDolbeaultModes TorusDolbeaultFourier TorusLefschetzWedge TorusDolbeault
open TorusFourierSynthesis TorusFourierWeights TorusModeVector DerivativeTypes ExponentialSeries TorusFourierCoefficients
open ContinuousAlternatingMap

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [Fintype ι]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
  (b : Module.Basis ι ℤ L) {k : ℕ}

private theorem shiftEta_shift (α : ι → ℝ) (m : ι → ℤ) :
    shiftEta L b (fun i=>(m i:ℝ)+α i) = etaMode L b m+shiftEta L b α := by
  have hp : realModeLinear L b (fun i=>(m i:ℝ)+α i)=modeLinear L b m+realModeLinear L b α := by
    ext x
    apply Complex.ext
    · simp only [_root_.add_apply,Complex.add_re,realModeLinear_re,modeLinear_re,add_zero]
    · simp only [_root_.add_apply,Complex.add_im,realModeLinear_im,modeLinear_im,realModeReal_apply,modeReal_apply,
        Module.Basis.equivFun_apply,Module.Basis.coord_apply,add_mul,Finset.sum_add_distrib,mul_add]
  rw [shiftEta,etaMode,hp,shiftEta]
  ext x
  simp [minusPart,smul_eq_mul]
  ring

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
private theorem leftWedge_covector_add (u v : E →L[ℝ] ℂ) (a : Alt k E) :
    leftWedge (u+v) a = leftWedge u a+leftWedge v a := by
  ext w
  simp only [leftWedge_apply,_root_.add_apply,ContinuousAlternatingMap.add_apply,add_mul,smul_add,
    Finset.sum_add_distrib]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
private theorem rapidDecay_constWedge (ξ : E →L[ℝ] ℂ) (a : (ι→ℤ)→Alt k E) (ha : RapidDecay a) :
    RapidDecay (fun m=>leftWedge ξ (a m)) := by
  intro n
  obtain ⟨C,hC,h⟩:=ha n
  let W : Alt k E →L[ℂ] Alt (k+1) E := leftWedgeCLM ξ
  let R := ‖W‖
  have hR : 0≤R := norm_nonneg W
  refine ⟨R*C,mul_nonneg hR hC,fun m=>?_⟩
  have hW : W (a m)=leftWedge ξ (a m) := leftWedgeCLM_apply ξ (a m)
  have hnorm : ‖leftWedge ξ (a m)‖≤R*‖a m‖ := by rw [←hW]; exact W.le_opNorm _
  calc
    _ ≤ freqHeight m^n * (R*‖a m‖) :=
      mul_le_mul_of_nonneg_left hnorm (pow_nonneg (height_pos m).le _)
    _ = R*(freqHeight m^n*‖a m‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h m) hR

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
private theorem rapidDecay_add (a c : (ι→ℤ)→Alt k E) (ha : RapidDecay a) (hc : RapidDecay c) :
    RapidDecay (fun m=>a m+c m) := by
  intro n
  obtain ⟨A,hA,ha⟩:=ha n
  obtain ⟨C,hC,hc⟩:=hc n
  refine ⟨A+C,add_nonneg hA hC,fun m=>?_⟩
  calc
    _ ≤ freqHeight m^n * (‖a m‖+‖c m‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (height_pos m).le _)
    _ = freqHeight m^n*‖a m‖+freqHeight m^n*‖c m‖ := by ring
    _ ≤ _ := add_le_add (ha m) (hc m)

private theorem rapidDecay_shiftWedge (α : ι→ℝ) (a : (ι→ℤ)→Alt k E) (ha : RapidDecay a) :
    RapidDecay (fun m=>leftWedge (shiftEta L b (fun i=>(m i:ℝ)+α i)) (a m)) := by
  simp only [shiftEta_shift,leftWedge_covector_add]
  exact rapidDecay_add _ _ (rapidDecay_wedgeMode L b _ ha) (rapidDecay_constWedge (shiftEta L b α) _ ha)

/-- The actual scalar Dolbeault differential after passing from unitary
quasiperiodic functions to periodic forms using the exponential character. -/
public def shiftedDifferential (α : ι→ℝ) (p : ℕ) (a : TorusSmoothForm L k) :=
  dTypeMinus p a+wedgeOneForm L (shiftEta L b α) a

private theorem shiftedDifferential_synthesize (α : ι→ℝ) (p : ℕ) (hp : p≤k)
    (A : (ι→ℤ)→Alt k E) (hA : RapidDecay A)
    (hweight : ∀ m,K (A m)=weight k p • A m) :
    shiftedDifferential L b α p (synthesize L b A hA) =
      synthesize L b (fun m=>leftWedge (shiftEta L b (fun i=>(m i:ℝ)+α i)) (A m))
        (rapidDecay_shiftWedge L b α A hA) := by
  let a := synthesize L b A hA
  let B (m:ι→ℤ) := leftWedge (etaMode L b m) (A m)
  have hB : RapidDecay B := rapidDecay_wedgeMode L b A hA
  have hd : dTypeMinus p a=synthesize L b B hB := by
    have hcoeff (m:ι→ℤ) : formCoeff L b (dTypeMinus p a) m=B m := by
      rw [coeff_dbar L b p hp a (synthesize_pure L b p A hA hweight)]
      dsimp only [a]
      rw [coeff_synthesize]
    apply TorusSmoothForm.ext_of_lift
    funext x
    have h := congrArg (fun f:TorusSmoothForm L (k+1)=>f.lift x)
      (synthesize_fourier_coeff L b (dTypeMinus p a))
    rw [lift_synthesize] at h
    rw [← h,lift_synthesize]
    exact tsum_congr (fun m=>by rw [show torusCoeff L b (smoothCoverCoeff L (dTypeMinus p a)).toFun m = B m from hcoeff m])
  apply TorusSmoothForm.ext_of_lift
  funext x
  change (shiftedDifferential L b α p a).lift x = _
  rw [shiftedDifferential,TorusSmoothForm.lift_add,Pi.add_apply,hd,lift_wedgeOneForm,lift_synthesize,lift_synthesize]
  let ξ := shiftEta L b α
  have h1 := term_summable L b _ hB x
  have h2 := term_summable L b _ (rapidDecay_constWedge ξ A hA) x
  have hMap := (leftWedgeCLM ξ : Alt k E →L[ℂ] Alt (k+1) E).map_tsum
    (term_summable L b A hA x)
  rw [lift_synthesize]
  change (∑' m,term (modeLinear L b m) (B m) x) +
      leftWedge ξ (∑' m,term (modeLinear L b m) (A m) x) = _
  rw [← leftWedgeCLM_apply,hMap]
  have hMapMode (m : ι→ℤ) : leftWedgeCLM ξ (term (modeLinear L b m) (A m) x)=
      term (modeLinear L b m) (leftWedge ξ (A m)) x := by
    simp only [term,map_smul,leftWedgeCLM_apply]
  simp_rw [hMapMode]
  rw [← h1.tsum_add h2]
  apply tsum_congr
  intro m
  rw [shiftEta_shift,leftWedge_covector_add]
  simp [term,smul_add,ξ,B]

public theorem shiftedDifferential_coeff (α : ι→ℝ) (p : ℕ) (hp : p≤k)
    (a : TorusSmoothForm L k) (ha : a∈torusPureForms L p) (m : ι→ℤ) :
    formCoeff L b (shiftedDifferential L b α p a) m =
      leftWedge (shiftEta L b (fun i=>(m i:ℝ)+α i)) (formCoeff L b a m) := by
  have hA := formCoeff_rapid L b a
  have hw := coeff_pure L b p a ha
  have h := shiftedDifferential_synthesize L b α p hp (formCoeff L b a) hA hw
  have hre : synthesize L b (formCoeff L b a) hA=a := synthesize_fourier_coeff L b a
  rw [hre] at h
  rw [h,coeff_synthesize]

/-- A genuine closed form for a nonresonant flat character connection is
exact. The primitive is a smooth Fourier synthesis with bounded contraction
at every translated mode. -/
public theorem shifted_exact (α : ι→ℝ) (j : ι) (hn : ∀ m:ℤ,α j≠(m:ℝ))
    (p : ℕ) (hp : p≤k) (a : TorusSmoothForm L (k+1)) (ha : a∈torusPureForms L p)
    (hz : shiftedDifferential L b α p a=0) :
    ∃ c : TorusSmoothForm L k, c∈torusPureForms L p ∧ shiftedDifferential L b α p c=a := by
  obtain ⟨ε,hε,hgap⟩ := shift_gap α j hn
  let A := formCoeff L b a
  let C (m : ι→ℤ) := antiInterior (shiftContraction L b (fun i=>(m i:ℝ)+α i)) (A m)
  have hC : RapidDecay C := shiftedRapid L b α hε hgap A (formCoeff_rapid L b a)
  have hw : ∀ m,K (C m)=weight k p • C m := fun m=>antiInterior_weight _ _ (coeff_pure L b p a ha m) _
  refine ⟨synthesize L b C hC,synthesize_pure L b p C hC hw,?_⟩
  have hZ (m : ι→ℤ) : leftWedge (shiftEta L b (fun i=>(m i:ℝ)+α i)) (A m)=0 := by
    rw [← shiftedDifferential_coeff L b α p (hp.trans (Nat.le_succ k)) a ha m,hz,formCoeff_zero]
  have hQ (m : ι→ℤ) : leftWedge (shiftEta L b (fun i=>(m i:ℝ)+α i)) (C m)=A m := by
    have h := shiftedKoszul L b _ (hε.trans_le (hgap m)) (A m)
    rw [hZ] at h
    have hz' : antiInterior (shiftContraction L b (fun i=>(m i:ℝ)+α i)) (0 : Alt (k+2) E)=0 := by
      ext v
      simp [antiInterior]
    rw [hz',zero_add] at h
    exact h
  rw [shiftedDifferential_synthesize L b α p hp C hC hw]
  apply TorusSmoothForm.ext_of_lift
  funext x
  rw [lift_synthesize,← synthesize_fourier_coeff L b a, lift_synthesize]
  exact tsum_congr (fun m=>by rw [hQ]; rfl)

private theorem shiftedKoszul_bottom (r : ι → ℝ) (hr : 0 < realSquares r)
    (p : ℕ) (a : Alt p E) (ha : K a = weight p p • a) :
    antiInterior (shiftContraction L b r) (leftWedge (shiftEta L b r) a) = a := by
  cases p with
  | zero =>
      rw [antiInterior_leftWedge_degreeZero (shiftEta L b r) (shiftEta_I L b r),
        shiftContraction_eval L b r hr, one_smul]
  | succ p =>
      have he := shiftedKoszul L b r hr a
      have hzero : leftWedge (shiftEta L b r) (0 : Alt p E) = 0 := by
        rw [← leftWedgeCLM_apply, _root_.map_zero]
      rw [antiInterior_holomorphic_zero a ha, hzero, add_zero] at he
      exact he

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem form_eq_zero_of_coeff (a : TorusSmoothForm L k)
    (h : ∀ m, formCoeff L b a m = 0) : a = 0 := by
  apply TorusSmoothForm.ext_of_lift
  rw [← synthesize_fourier_coeff L b a, lift_synthesize, TorusSmoothForm.lift_zero]
  funext x
  change (∑' m, term (modeLinear L b m) (formCoeff L b a m) x) = 0
  simp [h, term]

/-- At nonresonant phase, the bottom antiholomorphic degree has zero kernel. -/
public theorem shifted_bottom_zero (α : ι → ℝ) (j : ι)
    (hn : ∀ m : ℤ, α j ≠ (m : ℝ)) (p : ℕ)
    (a : TorusSmoothForm L p) (ha : a ∈ torusPureForms L p)
    (hz : shiftedDifferential L b α p a = 0) : a = 0 := by
  obtain ⟨ε,hε,hgap⟩ := shift_gap α j hn
  apply form_eq_zero_of_coeff L b a
  intro m
  have hZ : leftWedge (shiftEta L b (fun i => (m i : ℝ) + α i)) (formCoeff L b a m) = 0 := by
    rw [← shiftedDifferential_coeff L b α p (le_refl _) a ha m, hz, formCoeff_zero]
  have he := shiftedKoszul_bottom L b _ (hε.trans_le (hgap m)) p (formCoeff L b a m)
    (coeff_pure L b p a ha m)
  rw [hZ] at he
  have hzero : antiInterior (shiftContraction L b (fun i => (m i : ℝ) + α i))
      (0 : Alt (p+1) E) = 0 := by
    ext v
    simp [antiInterior]
  rw [hzero] at he
  exact he.symm

/-- The shifted differential preserves holomorphic weight. -/
public theorem shiftedDifferential_pure (α : ι → ℝ) (p : ℕ) (hp : p ≤ k)
    (a : TorusSmoothForm L k) (ha : a ∈ torusPureForms L p) :
    shiftedDifferential L b α p a ∈ torusPureForms L p := by
  have hw := (mem_torusPureForms_iff L p a).1 ha
  have hW : wedgeOneForm L (shiftEta L b α) a ∈ torusPureForms L p := by
    apply (mem_torusPureForms_iff L p _).2
    intro x
    rw [lift_wedgeOneForm, shiftEta]
    change K (leftWedge (minusPart (realModeLinear L b α)) (a.lift x)) =
      weight (k+1) p • leftWedge (minusPart (realModeLinear L b α)) (a.lift x)
    rw [← boundedWeight_wedgeOne p hp (realModeLinear L b α) _ (hw x), boundedWeight_eq]
    exact (K_split (leftWedge (realModeLinear L b α) (a.lift x))).2 p
  exact (torusPureForms L p).add_mem
    ((mem_torusPureForms_iff L p _).2 (dTypeMinus_weight p a)) hW

/-- The actual shifted differential squares to zero in every type. -/
public theorem shiftedDifferential_squared (α : ι → ℝ) (p : ℕ) (hp : p ≤ k)
    (a : TorusSmoothForm L k) (ha : a ∈ torusPureForms L p) :
    shiftedDifferential L b α p (shiftedDifferential L b α p a) = 0 := by
  apply form_eq_zero_of_coeff L b _
  intro m
  rw [shiftedDifferential_coeff L b α p (hp.trans (Nat.le_succ k)) _
    (shiftedDifferential_pure L b α p hp a ha) m,
    shiftedDifferential_coeff L b α p hp a ha m, leftWedge_self]

end ShiftedDolbeaultActual

end
end TruthMines.Core.Geometry.Hodge.TorusShiftedDolbeault
