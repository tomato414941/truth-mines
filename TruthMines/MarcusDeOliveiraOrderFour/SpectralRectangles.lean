module

public import TruthMines.MarcusDeOliveiraOrderFour.Coordinates
import Mathlib.Tactic.Ring

/-! # Real and imaginary constraints from four matching products

Every bipartite matching rectangle splits as a pair of independent swaps.
Real projection alone destroys the resulting binomial. A *single common*
imaginary profile must supply both its real quadratic defect and its zero
polar part, on every rectangle and for one common support constant.
-/

@[expose] public section
namespace TruthMines.MarcusDeOliveiraOrderFour

/-- Entries are ordered (00,01,10,11), before applying the two disjoint swaps. -/
def spectralRectangle (z : Values) (i j k l : Fin 4) : Fin 4 → ℂ :=
  ![z i j k l,z i j l k,z j i k l,z j i l k]

def rectQuad {R : Type*} [CommRing R] (g : Fin 4 → R) : R :=
  g 0 * g 3 - g 1 * g 2

def rectPolar {R : Type*} [CommRing R] (g h : Fin 4 → R) : R :=
  g 0*h 3 + g 3*h 0 - g 1*h 2 - g 2*h 1

/-- Actual matching products, including an arbitrary phase and scaling.
Relabeling the two quartets selects any partition into pairs. -/
theorem matching_rectangle_zero (a b : Quartet) (phase : ℂ) (i j k l : Fin 4) :
    rectQuad (fun t => phase*spectralRectangle (differenceProducts a b) i j k l t) = 0 := by
  simp [rectQuad, spectralRectangle, differenceProducts]
  ring

/-- Exact real and imaginary form of the complex matching-binomial equation. -/
theorem rectQuad_complex_iff (z : Fin 4 → ℂ) :
    rectQuad z = 0 ↔
      rectQuad (fun t => (z t).im) = rectQuad (fun t => (z t).re) ∧
      rectPolar (fun t => (z t).re) (fun t => (z t).im) = 0 := by
  rw [Complex.ext_iff]
  simp [rectQuad, rectPolar, Complex.mul_re, Complex.mul_im]
  constructor <;> rintro ⟨hr,hi⟩ <;> constructor <;> linarith

/-- The full function of the column assignment, with rows in their original order. -/
def matchingProfile (a b : Quartet) (π : Fin 4 → Fin 4) : ℂ := ∏ i, (a i-b (π i))

/-- Select four entries of one profile with an arbitrary ordering of the rows. -/
def rowRectangle {R : Type*} (z : (Fin 4 → Fin 4) → R) (ρ : Equiv.Perm (Fin 4))
    (i j k l : Fin 4) : Fin 4 → R :=
  ![z (![i,j,k,l] ∘ ρ.symm), z (![i,j,l,k] ∘ ρ.symm),
    z (![j,i,k,l] ∘ ρ.symm), z (![j,i,l,k] ∘ ρ.symm)]

private theorem matchingProfile_reordered (a b : Quartet) (ρ : Equiv.Perm (Fin 4))
    (v : Fin 4 → Fin 4) :
    matchingProfile a b (v ∘ ρ.symm) = ∏ i, (a (ρ i)-b (v i)) := by
  simpa [matchingProfile, Function.comp_def] using
    (Equiv.prod_comp ρ (fun i => a i-b (v (ρ.symm i)))).symm

/-- One real imaginary profile works at once for every ordering of both
quartets. Replacing it separately for each rectangle is not a spectral test. -/
theorem matching_real_projection_has_common_imaginary (a b : Quartet) (phase : ℂ) (c : ℝ) :
    ∃ y : (Fin 4 → Fin 4) → ℝ, ∀ (ρ : Equiv.Perm (Fin 4)) (i j k l : Fin 4),
      let z := rowRectangle (matchingProfile a b) ρ i j k l
      let yy := rowRectangle y ρ i j k l
      let g := fun t => c+(phase*z t).re
      rectQuad yy = rectQuad (fun t => g t-c) ∧
      rectPolar (fun t => g t-c) yy = 0 := by
  refine ⟨fun π => (phase*matchingProfile a b π).im, ?_⟩
  intro ρ i j k l
  have h := (rectQuad_complex_iff _).mp
    (matching_rectangle_zero (fun t => a (ρ t)) b phase i j k l)
  simpa [rowRectangle, spectralRectangle, rectQuad, rectPolar, matchingProfile_reordered,
    differenceProducts, Fin.prod_univ_succ, mul_assoc] using h

/-- At three contacts, the fourth gap is controlled by the order of the
imaginary parts. No division is needed, including for a contact at zero. -/
theorem rect_three_contact_identity (z : Fin 4 → ℂ) (m : ℝ) (hz : rectQuad z=0)
    (h0 : (z 0).re=m) (h1 : (z 1).re=m) (h2 : (z 2).re=m) :
    ((z 3).re-m)*(m^2+(z 0).im^2) =
      -m*(((z 1).im-(z 0).im)*((z 2).im-(z 0).im)) := by
  have hr := congrArg Complex.re hz
  have hi := congrArg Complex.im hz
  simp [rectQuad, Complex.mul_re, Complex.mul_im, h0,h1,h2] at hr hi
  linear_combination m*hr + (z 0).im*hi

/-- On a strictly negative support line the common corner of a three-contact
rectangle cannot lie between the other two contacts along the line. -/
theorem rect_negative_support_order (z : Fin 4 → ℂ) (m : ℝ) (hm : m<0)
    (hz : rectQuad z=0) (h0 : (z 0).re=m) (h1 : (z 1).re=m) (h2 : (z 2).re=m)
    (h3 : m ≤ (z 3).re) :
    0 ≤ ((z 1).im-(z 0).im)*((z 2).im-(z 0).im) := by
  have hp := mul_nonneg (sub_nonneg.mpr h3) (add_nonneg (sq_nonneg m) (sq_nonneg (z 0).im))
  rw [rect_three_contact_identity z m hz h0 h1 h2] at hp
  exact nonneg_of_mul_nonneg_right hp (neg_pos.mpr hm)

/-- Four points of a complex product rectangle on a common nonzero support
line force an actual complex equality along one of the two edges. -/
theorem rect_four_contacts_force_equal (z : Fin 4 → ℂ) (m : ℝ) (hm : m≠0)
    (hz : rectQuad z=0) (hh : ∀ t, (z t).re=m) :
    z 0=z 1 ∨ z 0=z 2 := by
  have h := rect_three_contact_identity z m hz (hh 0) (hh 1) (hh 2)
  rw [hh 3,sub_self,zero_mul] at h
  have he := (mul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr hm)
  rcases mul_eq_zero.mp he with h|h
  · left
    exact Complex.ext ((hh 0).trans (hh 1).symm) (sub_eq_zero.mp h).symm
  · right
    exact Complex.ext ((hh 0).trans (hh 2).symm) (sub_eq_zero.mp h).symm

private theorem swap_unequal (a b c d : ℂ) (hab : a≠b) (hcd : c≠d) :
    (a-c)*(b-d) ≠ (a-d)*(b-c) := by
  apply sub_ne_zero.mp
  rw [show (a-c)*(b-d)-(a-d)*(b-c)=(a-b)*(c-d) by ring]
  exact mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hcd)

/-- Distinct eigenvalues in the two row pairs and the two column pairs exclude
a complete matching rectangle on any nonzero common projected level. -/
theorem matching_no_four_contacts (a b : Quartet) (phase : ℂ) (i j k l : Fin 4)
    (ha : a 0≠a 1) (ha' : a 2≠a 3) (hb : b i≠b j) (hb' : b k≠b l)
    (m : ℝ) (hm : m≠0) :
    ¬∀ t : Fin 4, (phase*spectralRectangle (differenceProducts a b) i j k l t).re=m := by
  intro hh
  let u := (a 0-b i)*(a 1-b j)
  let u' := (a 0-b j)*(a 1-b i)
  let v := (a 2-b k)*(a 3-b l)
  let v' := (a 2-b l)*(a 3-b k)
  have huv : phase*(u*v) ≠ 0 := by
    intro h
    have e := hh 0
    change (phase*(((a 0-b i)*(a 1-b j))*(a 2-b k)*(a 3-b l))).re=m at e
    have e' : (phase*(u*v)).re=m := by simpa [u,v,mul_assoc] using e
    rw [h] at e'
    exact hm (by simpa using e'.symm)
  have hphase := (mul_ne_zero_iff.mp huv).1
  have un := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp huv).2).1
  have vn := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp huv).2).2
  have he := rect_four_contacts_force_equal _ m hm (matching_rectangle_zero a b phase i j k l) hh
  rcases he with he|he
  · have eq : phase*(u*v)=phase*(u*v') := by
      simpa [u,v,v',spectralRectangle,differenceProducts,mul_assoc] using he
    exact swap_unequal _ _ _ _ ha' hb' (mul_left_cancel₀ un (mul_left_cancel₀ hphase eq))
  · have eq : phase*(u*v)=phase*(u'*v) := by
      simpa [u,u',v,spectralRectangle,differenceProducts,mul_assoc] using he
    exact swap_unequal _ _ _ _ ha hb (mul_right_cancel₀ vn (mul_left_cancel₀ hphase eq))

/-- Real cross-ratio test without dividing by a possibly vanishing difference. -/
def mixedOrientation (a b c d : ℂ) : ℝ :=
  (((a-c)*(b-d))*star ((a-d)*(b-c))).im

private theorem imaginary_line_test (w a b : ℂ) (hw : w≠0)
    (ha : (w*a).re=0) (hb : (w*b).re=0) : (a*star b).im=0 := by
  have h : ((w*a)*star (w*b)).im = 0 := by
    rw [Complex.mul_im, ha]
    change 0 * _ + _ * (w*b).re = 0
    rw [hb]
    ring
  have e : ((w*a)*star (w*b)).im = Complex.normSq w * (a*star b).im := by
    simp [Complex.mul_im, Complex.mul_re, Complex.normSq_apply]
    ring
  rw [e] at h
  exact (mul_eq_zero.mp h).resolve_left (Complex.normSq_pos.mpr hw).ne'

/-- If a complete rectangle lies on a line through zero, both mixed four-mark
cross ratios are real. This is the remaining exception to the nonzero-level
exclusion; it disappears for generic spectral marks. -/
theorem matching_zero_level_forces_mixed_orientations
    (a b : Quartet) (phase : ℂ) (i j k l : Fin 4) (hp : phase ≠ 0)
    (hne : differenceProducts a b i j k l ≠ 0)
    (hh : ∀ t : Fin 4, (phase*spectralRectangle (differenceProducts a b) i j k l t).re=0) :
    mixedOrientation (a 0) (a 1) (b i) (b j)=0 ∧
    mixedOrientation (a 2) (a 3) (b k) (b l)=0 := by
  let u := (a 0-b i)*(a 1-b j)
  let u' := (a 0-b j)*(a 1-b i)
  let v := (a 2-b k)*(a 3-b l)
  let v' := (a 2-b l)*(a 3-b k)
  have ht : u*v ≠ 0 := by simpa [u,v,differenceProducts,mul_assoc] using hne
  have h₀ : ((phase*v)*u).re=0 := by
    simpa [u,v,spectralRectangle,differenceProducts,mul_assoc,mul_comm,mul_left_comm] using hh 0
  have h₁ : ((phase*u)*v').re=0 := by
    simpa [u,v',spectralRectangle,differenceProducts,mul_assoc] using hh 1
  have h₂ : ((phase*v)*u').re=0 := by
    simpa [u',v,spectralRectangle,differenceProducts,mul_assoc,mul_comm,mul_left_comm] using hh 2
  have h₃ : ((phase*u)*v).re=0 := by
    simpa [u,v,spectralRectangle,differenceProducts,mul_assoc] using hh 0
  exact ⟨imaginary_line_test _ _ _ (mul_ne_zero hp (mul_ne_zero_iff.mp ht).2) h₀ h₂,
    imaginary_line_test _ _ _ (mul_ne_zero hp (mul_ne_zero_iff.mp ht).1) h₃ h₁⟩

end TruthMines.MarcusDeOliveiraOrderFour
