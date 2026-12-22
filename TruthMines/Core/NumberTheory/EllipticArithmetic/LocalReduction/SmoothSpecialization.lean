module
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.InfinityChart
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Smooth projective specialization on native Weierstrass points

Specialization is defined using primitive homogeneous coordinates on the
native Mathlib points. In either affine chart a unit partial derivative
lifts a smooth residue point uniquely once the other coordinate is fixed.
This gives a surjection onto the smooth points of the minimal reduction,
with the chart at infinity describing its identity fiber. The domain here
is a set of points, not a separately postulated group.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

open WeierstrassCurve Filter Set Metric
open TruthMines.Core.NumberTheory.Arith.Local
  (integers mem_integers residue_eq_zero_iff_norm isUnit_iff_norm)
open scoped Topology Classical

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

private def cubicRootStep (a b c d z : K) : K := -((d + b*z^2 + c*z^3) / a)

omit [CompleteSpace K] in
private theorem cubicRootStep_contract {a b c d x y : K} (ha : ‖a‖ = 1)
    (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) {r : ℝ} (hr : r ≤ 1)
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖cubicRootStep a b c d x - cubicRootStep a b c d y‖ ≤ r * ‖x-y‖ := by
  have he : cubicRootStep a b c d x - cubicRootStep a b c d y =
      -((b*(x^2 - y^2) + c*(x^3 - y^3))/a) := by
    unfold cubicRootStep
    ring
  rw [he, norm_neg, norm_div, ha, div_one]
  apply add_norm_bound
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans (norm_sq_gap hx hy)
  · rw [norm_mul]
    have hr' : 0 ≤ r := (norm_nonneg _).trans hx
    have hr₂ : r^2 ≤ r := by
      rw [pow_two]
      exact mul_le_of_le_one_right hr' hr
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans
      ((norm_cube_gap hx hy).trans (mul_le_mul_of_nonneg_right hr₂ (norm_nonneg _)))

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem cubicRootStep_iff {a b c d z : K} (ha : a ≠ 0) :
    cubicRootStep a b c d z = z ↔ d + a*z + b*z^2 + c*z^3 = 0 := by
  unfold cubicRootStep
  rw [← neg_div, div_eq_iff ha]
  constructor <;> intro h <;> linear_combination -h

/-- The disk of a simple residual zero contains a unique root of any
integral cubic. No separation of residue characteristics is needed. -/
private theorem existsUnique_cubicRoot_in_disk {a b c d : K} (ha : ‖a‖ = 1)
    (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ < 1) :
    ∃! z : K, ‖z‖ < 1 ∧ d + a*z + b*z^2 + c*z^3 = 0 := by
  have ha0 : a ≠ 0 := norm_pos_iff.mp (ha.symm ▸ zero_lt_one)
  let r := ‖d‖
  let B : Set K := {z | ‖z‖ ≤ r}
  have hzero : (0 : K) ∈ B := by simp [B, r]
  have hBc : IsClosed B := isClosed_le continuous_norm continuous_const
  let _ : CompleteSpace B := hBc.completeSpace_coe
  let _ : Nonempty B := ⟨⟨0,hzero⟩⟩
  have hF : MapsTo (cubicRootStep a b c d) B B := by
    intro z hz
    have h := cubicRootStep_contract (d := d) ha hb hc hd.le hz hzero
    rw [sub_zero] at h
    have h1 : ‖cubicRootStep a b c d z-cubicRootStep a b c d 0‖ ≤ r :=
      h.trans ((mul_le_of_le_one_left (norm_nonneg z) hd.le).trans hz)
    have h2 : ‖cubicRootStep a b c d 0‖ ≤ r := by
      simp [cubicRootStep, norm_div, ha, r]
    change ‖cubicRootStep a b c d z‖ ≤ r
    simpa only [sub_add_cancel] using add_norm_bound h1 h2
  let f : B → B := hF.restrict (cubicRootStep a b c d) B B
  have hC : ContractingWith ⟨r,norm_nonneg d⟩ f := by
    refine ⟨hd, LipschitzWith.of_dist_le_mul (fun x y ↦ ?_)⟩
    change dist (cubicRootStep a b c d x.val) (cubicRootStep a b c d y.val) ≤
      r * dist x.val y.val
    simpa only [dist_eq_norm] using cubicRootStep_contract (d := d) ha hb hc hd.le x.property y.property
  let z := ContractingWith.fixedPoint f hC
  have hz : cubicRootStep a b c d z.val = z.val :=
    congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt hC)
  refine ⟨z.val, ⟨z.property.trans_lt hd, (cubicRootStep_iff ha0).mp hz⟩, ?_⟩
  rintro y ⟨hy, hy'⟩
  set s := max ‖y‖ ‖z.val‖
  have hs : s < 1 := max_lt hy (z.property.trans_lt hd)
  have he := cubicRootStep_contract (d := d) ha hb hc hs.le
    (le_max_left ‖y‖ ‖z.val‖) (le_max_right ‖y‖ ‖z.val‖)
  rw [(cubicRootStep_iff ha0).mpr hy', hz] at he
  by_contra h
  exact (not_lt_of_ge he) (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr h)) hs)

section NativeResidue

open IsLocalRing

local notation "O" => integers K

private theorem integralCubic_simpleRoot {a b c d : O}
    (ha : residue O a ≠ 0) (hd : residue O d = 0) :
    ∃! z : O, residue O z = 0 ∧ d + a*z + b*z^2 + c*z^3 = 0 := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_cubicRoot_in_disk
    (isUnit_iff_norm.mp ((IsLocalRing.residue_ne_zero_iff_isUnit a).mp ha))
    (mem_integers.mp b.property) (mem_integers.mp c.property)
    ((residue_eq_zero_iff_norm (x := d)).mp hd)
  let z : O := ⟨u, mem_integers.mpr hu.1.le⟩
  refine ⟨z, ⟨(residue_eq_zero_iff_norm (x := z)).mpr hu.1, ?_⟩, ?_⟩
  · apply Subtype.ext
    exact hu.2
  · intro v hv
    apply Subtype.ext
    exact huniq (v : K) ⟨(residue_eq_zero_iff_norm (x := v)).mp hv.1,
      congrArg (fun x : O => (x : K)) hv.2⟩

def affineError {A : Type*} [CommRing A] (V : WeierstrassCurve A) (x y : A) : A :=
  y^2+V.a₁*x*y+V.a₃*y - (x^3+V.a₂*x^2+V.a₄*x+V.a₆)

theorem affineError_zero_iff {A : Type*} [CommRing A] (V : WeierstrassCurve A) (x y : A) :
    affineError V x y = 0 ↔ V.toAffine.Equation x y :=
  (V.toAffine.equation_iff' x y).symm

theorem affineError_map {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (V : WeierstrassCurve A) (x y : A) :
    g (affineError V x y) = affineError (V.map g) (g x) (g y) := by simp [affineError]

theorem affineGradientX_map {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (V : WeierstrassCurve A) (x y : A) :
    g (affineGradientX V x y) = affineGradientX (V.map g) (g x) (g y) := by
  simp [affineGradientX, show g (3 : A) = 3 from map_natCast g 3,
    show g (2 : A) = 2 from map_natCast g 2]

theorem affineGradientY_map {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (V : WeierstrassCurve A) (x y : A) :
    g (affineGradientY V x y) = affineGradientY (V.map g) (g x) (g y) := by
  simp [affineGradientY, show g (2 : A) = 2 from map_natCast g 2]

private theorem affineError_shiftY {A : Type*} [CommRing A] (V : WeierstrassCurve A) (x y z : A) :
    affineError V x (y+z) = affineError V x y + affineGradientY V x y * z + z^2 := by
  unfold affineError affineGradientY
  ring

private theorem affineError_shiftX {A : Type*} [CommRing A] (V : WeierstrassCurve A) (x y z : A) :
    affineError V (x+z) y = affineError V x y + affineGradientX V x y * z
      + (-(3*x+V.a₂))*z^2 + (-1)*z^3 := by
  unfold affineError affineGradientX
  ring

/-- The Y-unramified residue disk is parameterized by the exact X residue
fiber. Both the equation and the residue constraints are native. -/
theorem affineSmooth_chartY (V : WeierstrassCurve O) {xbar ybar : ResidueField O}
    (he : (V.map (residue O)).toAffine.Equation xbar ybar)
    (hg : affineGradientY (V.map (residue O)) xbar ybar ≠ 0) (x : O) (hx : residue O x = xbar) :
    ∃! y : O, residue O y = ybar ∧ V.toAffine.Equation x y := by
  obtain ⟨y0, hy0⟩ := IsLocalRing.residue_surjective (R := O) ybar
  have ha : residue O (affineGradientY V x y0) ≠ 0 := by
    rwa [affineGradientY_map, hx, hy0]
  have hd : residue O (affineError V x y0) = 0 := by
    rw [affineError_map, hx, hy0]
    exact (affineError_zero_iff _ _ _).mpr he
  obtain ⟨z, hz, huniq⟩ := integralCubic_simpleRoot (b := (1 : O)) (c := 0) ha hd
  refine ⟨y0+z, ⟨by simp [hy0, hz.1], ?_⟩, ?_⟩
  · apply (affineError_zero_iff V x (y0+z)).mp
    rw [affineError_shiftY]
    simpa using hz.2
  · rintro y ⟨hy, hyEq⟩
    have h' : y-y0 = z := huniq (y-y0) ⟨by simp [hy, hy0], by
      have hh := (affineError_zero_iff V x y).mpr hyEq
      rw [show y = y0 + (y-y0) by ring, affineError_shiftY] at hh
      simpa using hh⟩
    exact (sub_eq_iff_eq_add.mp h').trans (add_comm _ _)

/-- The X-unramified residue disk is parameterized by the exact Y residue
fiber, so vertical tangent charts and residue characteristics 2 and 3
are included. -/
theorem affineSmooth_chartX (V : WeierstrassCurve O) {xbar ybar : ResidueField O}
    (he : (V.map (residue O)).toAffine.Equation xbar ybar)
    (hg : affineGradientX (V.map (residue O)) xbar ybar ≠ 0) (y : O) (hy : residue O y = ybar) :
    ∃! x : O, residue O x = xbar ∧ V.toAffine.Equation x y := by
  obtain ⟨x0, hx0⟩ := IsLocalRing.residue_surjective (R := O) xbar
  have ha : residue O (affineGradientX V x0 y) ≠ 0 := by
    rwa [affineGradientX_map, hx0, hy]
  have hd : residue O (affineError V x0 y) = 0 := by
    rw [affineError_map, hx0, hy]
    exact (affineError_zero_iff _ _ _).mpr he
  obtain ⟨z, hz, huniq⟩ := integralCubic_simpleRoot (b := -(3*x0+V.a₂)) (c := -1) ha hd
  refine ⟨x0+z, ⟨by simp [hx0, hz.1], ?_⟩, ?_⟩
  · apply (affineError_zero_iff V (x0+z) y).mp
    rw [affineError_shiftX]
    exact hz.2
  · rintro x ⟨hx, hxEq⟩
    have h' : x-x0 = z := huniq (x-x0) ⟨by simp [hx, hx0], by
      have hh := (affineError_zero_iff V x y).mpr hxEq
      rw [show x = x0 + (x-x0) by ring, affineError_shiftX] at hh
      exact hh⟩
    exact (sub_eq_iff_eq_add.mp h').trans (add_comm _ _)


omit [CompleteSpace K] in
theorem nativePoint_nonsingular_of_integral_equation (W : WeierstrassCurve K)
    [W.IsElliptic] [WeierstrassCurve.IsIntegral O W] {x y : O}
    (he : (W.integralModel O).toAffine.Equation x y) :
    W.toAffine.Nonsingular (x : K) (y : K) := by
  apply (W.toAffine.equation_iff_nonsingular).mp
  apply (affineError_zero_iff W _ _).mp
  have hh := congrArg (algebraMap O K) ((affineError_zero_iff (W.integralModel O) x y).mpr he)
  rw [map_zero, affineError_map] at hh
  have hW : (W.integralModel O).map (algebraMap O K) = W := baseChange_integralModel_eq O W
  rwa [hW] at hh

section SmoothSpecialization

variable [IsDiscreteValuationRing (integers K)]

/-- Projective specialization to an actual smooth point of the chosen
minimal reduction, allowing all reduction types. -/
def nativeSmoothSpecializes (W : WeierstrassCurve K) [W.IsMinimal O] :
    W.toAffine.Point → (W.reduction O).toAffine.Point → Prop
  | .zero, .zero => True
  | .zero, .some _ _ _ => False
  | .some x y h, .zero => nativeProjectiveSpecializesInfinity W (.some x y h)
  | .some x y _, .some xbar ybar _ =>
      ∃ X Y : O, (X : K) = x ∧ (Y : K) = y ∧ residue O X = xbar ∧ residue O Y = ybar

theorem nativeSmoothSpecializes_surjective (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] (Q : (W.reduction O).toAffine.Point) :
    ∃ P : W.toAffine.Point, nativeSmoothSpecializes W P Q := by
  cases Q with
  | zero => exact ⟨.zero,trivial⟩
  | some xbar ybar h =>
    let V := W.integralModel O
    have h' : (V.map (residue O)).toAffine.Nonsingular xbar ybar := h
    have hh := ((V.map (residue O)).toAffine.nonsingular_iff' xbar ybar).mp h'
    rcases hh.2 with hx | hy
    · obtain ⟨Y,hY⟩ := IsLocalRing.residue_surjective (R := O) ybar
      obtain ⟨X,hX,_⟩ := affineSmooth_chartX V hh.1 hx Y hY
      exact ⟨.some X Y (nativePoint_nonsingular_of_integral_equation W hX.2),
        X,Y,rfl,rfl,hX.1,hY⟩
    · obtain ⟨X,hX⟩ := IsLocalRing.residue_surjective (R := O) xbar
      obtain ⟨Y,hY,_⟩ := affineSmooth_chartY V hh.1 hy X hX
      exact ⟨.some X Y (nativePoint_nonsingular_of_integral_equation W hY.2),
        X,Y,rfl,rfl,hX,hY.1⟩

omit [CompleteSpace K] [IsDiscreteValuationRing (integers K)] in
private theorem not_specializesInfinity_of_ordinate_integral (W : WeierstrassCurve K)
    {x y : K} (h : W.toAffine.Nonsingular x y) (hy : ‖y‖ ≤ 1) :
    ¬nativeProjectiveSpecializesInfinity W (.some x y h) := by
  intro h'
  have hp := (nativeProjectiveSpecializesInfinity_iff W (.some x y h)).mp h'
  exact (not_lt_of_ge hy) ((reduces_infinity_affine_iff (x := x) (y := y)).mp hp).1

omit [CompleteSpace K] in
theorem nativeSmoothSpecializes_unique (W : WeierstrassCurve K) [W.IsMinimal O]
    {P : W.toAffine.Point} {Q₁ Q₂ : (W.reduction O).toAffine.Point}
    (h₁ : nativeSmoothSpecializes W P Q₁) (h₂ : nativeSmoothSpecializes W P Q₂) : Q₁ = Q₂ := by
  cases P with
  | zero =>
    cases Q₁ <;> cases Q₂ <;> simp_all [nativeSmoothSpecializes]
  | some x y h =>
    cases Q₁ with
    | zero =>
      cases Q₂ with
      | zero => rfl
      | some vx vy _ =>
        obtain ⟨_, Y, _, hY, _, _⟩ := h₂
        exact (not_specializesInfinity_of_ordinate_integral W h
          (hY ▸ mem_integers.mp Y.property) h₁).elim
    | some ux uy hu =>
      obtain ⟨X, Y, hX, hY, hrX, hrY⟩ := h₁
      cases Q₂ with
      | zero =>
        exact (not_specializesInfinity_of_ordinate_integral W h
          (hY ▸ mem_integers.mp Y.property) h₂).elim
      | some vx vy hv =>
        obtain ⟨X', Y', hX', hY', hrX', hrY'⟩ := h₂
        have hXX : X = X' := Subtype.ext (hX.trans hX'.symm)
        have hYY : Y = Y' := Subtype.ext (hY.trans hY'.symm)
        have hx : ux = vx := hrX.symm.trans ((congrArg (residue O) hXX).trans hrX')
        have hy : uy = vy := hrY.symm.trans ((congrArg (residue O) hYY).trans hrY')
        cases hx
        cases hy
        rfl

/-- The domain consists of the actual elliptic points whose projective
specialization is smooth; no group structure is postulated here. -/
def NativeSmoothDomain (W : WeierstrassCurve K) [W.IsMinimal O] :=
  { P : W.toAffine.Point // ∃ Q, nativeSmoothSpecializes W P Q }

def nativeSmoothReduction (W : WeierstrassCurve K) [W.IsMinimal O]
    (P : NativeSmoothDomain W) : (W.reduction O).toAffine.Point :=
  P.property.choose

theorem nativeSmoothReduction_surjective (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] : Function.Surjective (nativeSmoothReduction W) := by
  intro Q
  obtain ⟨P,hP⟩ := nativeSmoothSpecializes_surjective W Q
  let T : NativeSmoothDomain W := ⟨P,⟨Q,hP⟩⟩
  exact ⟨T, nativeSmoothSpecializes_unique W T.property.choose_spec hP⟩

omit [CompleteSpace K] in
theorem nativeSmoothReduction_eq_zero_iff (W : WeierstrassCurve K)
    [W.IsMinimal O] (P : NativeSmoothDomain W) :
    nativeSmoothReduction W P = 0 ↔ nativeProjectiveSpecializesInfinity W P.val := by
  have he : nativeSmoothSpecializes W P.val (nativeSmoothReduction W P) :=
    P.property.choose_spec
  have hdef : nativeSmoothSpecializes W P.val 0 ↔ nativeProjectiveSpecializesInfinity W P.val := by
    cases P.val <;> rfl
  rw [← hdef]
  exact ⟨fun h ↦ h ▸ he, nativeSmoothSpecializes_unique W he⟩

end SmoothSpecialization

end NativeResidue

end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
