module

public import TruthMines.MarcusDeOliveiraOrderFour.PhysicalCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single weak edge and both of its physical endpoints -/

@[expose] public section
namespace TruthMines.MarcusDeOliveiraOrderFour

private theorem endpoint_ordered_bound (x y a b m : ℝ)
    (hy : 0≤y) (hxy : y≤x) (ha : 0≤a) (hb : 0≤b) (hm : 0≤m)
    (hx : x^2-a^2≤m^2) (hy' : y^2-b^2≤m^2) :
    (x+y)^2-(a+b)^2≤(x-y+2*m)^2 := by
  rcases le_total y m with h | h
  · have hh := mul_self_le_mul_self (by linarith : 0≤x+y)
        (by linarith : x+y≤x-y+2*m)
    nlinarith only [hh,sq_nonneg (a+b)]
  · have hv : 0≤y^2-m^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0≤y+m)]
    have hab := mul_le_mul (by linarith only [hx] : x^2-m^2≤a^2)
      (by linarith only [hy'] : y^2-m^2≤b^2) hv (sq_nonneg a)
    have hfac := mul_nonneg (mul_nonneg (by linarith : 0≤x+m) (sub_nonneg.mpr h))
      (mul_nonneg hm (sub_nonneg.mpr hxy))
    have hbnd : (x+m)*(y-m)≤a*b := le_of_sq_le_sq
      (by nlinarith only [hab,hfac]) (mul_nonneg ha hb)
    nlinarith only [hx,hy',hbnd,sq_nonneg (x-y),mul_nonneg hm (sub_nonneg.mpr hxy)]

theorem endpoint_lorentz_bound (x y a b m : ℝ)
    (hx : 0≤x) (hy : 0≤y) (ha : 0≤a) (hb : 0≤b) (hm : 0≤m)
    (hx' : x^2-a^2≤m^2) (hy' : y^2-b^2≤m^2) :
    (x+y)^2-(a+b)^2≤(|x-y|+2*m)^2 := by
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact endpoint_ordered_bound x y a b m hy h ha hb hm hx' hy'
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have hh:=endpoint_ordered_bound y x b a m hx h hb ha hm hy' hx'
    linarith only [hh]

private theorem small_side_sum (x y m : ℝ) (h : |y|≤m) :
    |x+y| ≤ |x-y|+2*m := calc
  |x+y|=|(x-y)+(2:ℝ)*y| := by ring_nf
  _ ≤ |x-y|+|2*y| := abs_add_le _ _
  _ ≤ |x-y|+2*m := by rw [abs_mul];norm_num;linarith

private theorem same_rays (x y : ℝ) (h : 0<x*y) :
    |x| * |y| = x*y := by rw [←abs_mul,abs_of_pos h]

private theorem endpoint_sq_bound (x y a b m : ℝ)
    (hm : 0≤m) (hx : x^2-a^2≤m^2) (hy : y^2-b^2≤m^2)
    (hrays : 0<x*y → m < |x| → m < |y| → 0<a*b) :
    (x+y)^2-(a+b)^2≤(|x-y|+2*m)^2 := by
  have hj : 0 ≤ |x-y| * m := mul_nonneg (abs_nonneg _) hm
  by_cases hh : x*y≤0
  · nlinarith only [hh,sq_abs (x-y),hj,sq_nonneg m,sq_nonneg (a+b)]
  have hxy := lt_of_not_ge hh
  by_cases ham : |x|≤m
  · have hs:=small_side_sum y x m ham
    rw [add_comm y x,abs_sub_comm y x] at hs
    have hs':=mul_self_le_mul_self (abs_nonneg (x+y)) hs
    nlinarith only [hs',sq_abs (x+y),sq_nonneg (a+b)]
  by_cases hbm : |y|≤m
  · have hs':=mul_self_le_mul_self (abs_nonneg (x+y)) (small_side_sum x y m hbm)
    nlinarith only [hs',sq_abs (x+y),sq_nonneg (a+b)]
  have hab:=hrays hxy (lt_of_not_ge ham) (lt_of_not_ge hbm)
  have h1:=same_rays x y hxy
  have h2:=same_rays a b hab
  have hu : abs (|x| - |y|) = |x-y| := by
    rcases mul_pos_iff.mp hxy with h | h
    · rw [abs_of_pos h.1,abs_of_pos h.2]
    · rw [abs_of_neg h.1,abs_of_neg h.2]
      rw [show -x - -y = -(x-y) by ring,abs_neg]
  have H:=endpoint_lorentz_bound |x| |y| |a| |b| m (abs_nonneg _) (abs_nonneg _)
    (abs_nonneg _) (abs_nonneg _) hm (by simpa only [sq_abs] using hx)
    (by simpa only [sq_abs] using hy)
  rw [hu] at H
  nlinarith only [H,h1,h2,sq_abs x,sq_abs y,sq_abs a,sq_abs b]

private theorem endpoint_pair_order (a b c d : ℝ) (h : |a*c-b*d| < |a*b-c*d|) :
    (d^2<a^2 ∧ c^2<b^2) ∨ (a^2<d^2 ∧ b^2<c^2) := by
  have hh:=mul_self_lt_mul_self (abs_nonneg (a*c-b*d)) h
  have prod : 0<(a^2-d^2)*(b^2-c^2) := by
    nlinarith only [hh,sq_abs (a*c-b*d),sq_abs (a*b-c*d)]
  rcases mul_pos_iff.mp prod with hh | hh
  · exact Or.inl ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
  · exact Or.inr ⟨by linarith only [hh.1],by linarith only [hh.2]⟩

private theorem endpoint_product_strict (a b c d : ℝ)
    (ha : d^2<a^2) (hb : c^2<b^2) : (c*d)^2<(a*b)^2 := by
  have h₁:=mul_le_mul_of_nonneg_right ha.le (sq_nonneg c)
  have h₂:=mul_lt_mul_of_pos_left hb (lt_of_le_of_lt (sq_nonneg d) ha)
  nlinarith only [h₁,h₂]

/-- Both squared endpoint violations cannot have the same orientation on the
two coordinate pairs when the quaternion norms agree. -/
private theorem endpoint_oriented_order (a b c d e f g h : ℝ)
    (hn : a^2+b^2+e^2+f^2=c^2+d^2+g^2+h^2)
    (h0 : |a*c-b*d| < |a*b-c*d|) (h1 : |e*g-f*h| < |e*f-g*h|) :
    ((a*b)^2-(c*d)^2)*((e*f)^2-(g*h)^2)<0 := by
  rcases endpoint_pair_order a b c d h0 with H | H <;>
    rcases endpoint_pair_order e f g h h1 with J | J
  · linarith only [hn,H.1,H.2,J.1,J.2]
  · apply mul_neg_of_pos_of_neg
    · exact sub_pos.mpr (endpoint_product_strict a b c d H.1 H.2)
    · exact sub_neg.mpr (by simpa [mul_comm] using endpoint_product_strict h g f e J.1 J.2)
  · apply mul_neg_of_neg_of_pos
    · exact sub_neg.mpr (by simpa [mul_comm] using endpoint_product_strict d c b a H.1 H.2)
    · exact sub_pos.mpr (endpoint_product_strict e f g h J.1 J.2)
  · linarith only [hn,H.1,H.2,J.1,J.2]

private theorem endpoint_halves (A B : ℝ) : |A+B| + |A-B| = 2*max |A| |B| := by
  rcases le_total |A| |B| with h | h
  · rw [max_eq_right h]
    rcases le_total 0 B with hb | hb
    · rw [abs_of_nonneg hb] at h ⊢
      have H:=abs_le.mp h
      rw [abs_of_nonneg (by linarith : 0≤A+B),abs_of_nonpos (by linarith : A-B≤0)]
      ring
    · rw [abs_of_nonpos hb] at h ⊢
      have H:=abs_le.mp h
      rw [abs_of_nonpos (by linarith : A+B≤0),abs_of_nonneg (by linarith : 0≤A-B)]
      ring
  · rw [max_eq_left h]
    rcases le_total 0 A with ha | ha
    · rw [abs_of_nonneg ha] at h ⊢
      have H:=abs_le.mp h
      rw [abs_of_nonneg (by linarith : 0≤A+B),abs_of_nonneg (by linarith : 0≤A-B)]
      ring
    · rw [abs_of_nonpos ha] at h ⊢
      have H:=abs_le.mp h
      rw [abs_of_nonpos (by linarith : A+B≤0),abs_of_nonpos (by linarith : A-B≤0)]
      ring

/-- The homogeneous eight-coordinate inequality underlying an edge and its
two endpoints. Only equality of the two squared norms is needed. -/
theorem endpoint_quaternion_algebra (a b c d e f g h : ℝ)
    (hn : a^2+b^2+e^2+f^2 = c^2+d^2+g^2+h^2) :
    let A:=a*c-b*d
    let B:=e*g-f*h
    4*(a*b-g*h)*(e*f-c*d) ≤
      (|A+B| + |A-B| + |a*b+g*h-e*f-c*d|)^2 := by
  let A:=a*c-b*d
  let B:=e*g-f*h
  let m:=max |A| |B|
  let u:=a*b;let U:=c*d;let v:=e*f;let V:=g*h
  have hm : 0≤m := (abs_nonneg A).trans (le_max_left _ _)
  have hA : |A|≤m := le_max_left _ _
  have hB : |B|≤m := le_max_right _ _
  have hA2 : A^2≤m^2 := by
    nlinarith only [mul_self_le_mul_self (abs_nonneg A) hA, sq_abs A]
  have hB2 : B^2≤m^2 := by
    nlinarith only [mul_self_le_mul_self (abs_nonneg B) hB, sq_abs B]
  have hx : (u-U)^2-(u+U)^2≤m^2 := by
    dsimp [A] at hA2
    dsimp [u,U]
    nlinarith only [hA2,sq_nonneg (a*c+b*d)]
  have hy : (v-V)^2-(-(v+V))^2≤m^2 := by
    dsimp [B] at hB2
    dsimp [v,V]
    nlinarith only [hB2,sq_nonneg (e*g+f*h)]
  have H:=endpoint_sq_bound (u-U) (v-V) (u+U) (-(v+V)) m hm hx hy (by
    intro hxy h0 h1
    have ht:=endpoint_oriented_order a b c d e f g h hn (hA.trans_lt h0) (hB.trans_lt h1)
    change (u^2-U^2)*(v^2-V^2)<0 at ht
    have hv : 0<((u-U)*(v-V))*((u+U)*(-(v+V))) := by nlinarith only [ht]
    exact (mul_pos_iff_of_pos_left hxy).mp hv)
  change 4*(u-V)*(v-U) ≤ (|A+B| + |A-B| + |u+V-v-U|)^2
  rw [endpoint_halves]
  change 4*(u-V)*(v-U) ≤ (2*m + |u+V-v-U|)^2
  rw [show (u-U)-(v-V)=u+V-v-U by ring] at H
  nlinarith only [H]

/-- A normalized edge cap for the actual two diagonal entries and the actual
weak 01-to-13 minor of one quaternionic orthogonal transition. -/
theorem physical_edge_two_endpoints (q r : RQuartet)
    (hq : quaternionNormSq q=1) (hr : quaternionNormSq r=1) :
    let T:=realTransition q r
    2*physicalCenter T+(T 1 1)^2+(T 2 2)^2 ≤
      (|T 1 1| + |T 2 2| + |selectedMinor T 2|)^2 := by
  dsimp only
  rw [physicalCenter_realTransition q r hq hr,selectedMinor_unit q r hq hr]
  have hn : q 0^2+q 3^2+q 1^2+q 2^2 = r 0^2+r 3^2+r 1^2+r 2^2 := by
    unfold quaternionNormSq at hq hr
    linarith only [hq,hr]
  have H:=endpoint_quaternion_algebra (q 0) (q 3) (r 0) (r 3) (q 1) (q 2) (r 1) (r 2) hn
  dsimp only at H
  let A:=q 0*r 0-q 3*r 3
  let B:=q 1*r 1-q 2*r 2
  let m:=q 0*q 3+r 1*r 2-q 1*q 2-r 0*r 3
  have hx : realTransition q r 1 1=A+B := by
    change q 0*r 0+q 1*r 1-q 2*r 2-q 3*r 3=A+B
    dsimp [A,B];ring
  have hy : realTransition q r 2 2=A-B := by
    change q 0*r 0-q 1*r 1+q 2*r 2-q 3*r 3=A-B
    dsimp [A,B];ring
  have hm : planeEntry (realRotation q) (realRotation r) 2/2=m := by
    change (-(2*(q 1*q 2-q 0*q 3))+2*(r 1*r 2-r 0*r 3))/2=m
    dsimp [m];ring
  rw [hx,hy,hm]
  calc
    _ = 4*(q 0*q 3-r 1*r 2)*(q 1*q 2-r 0*r 3) := by dsimp [realCap,A,B];ring
    _ ≤ _ := H

private theorem endpoint_weighted_square (A B C x y z : ℝ)
    (hA : 0<A) (hB : 0<B) (hC : 0<C)
    (hw : A*B+B*C+C*A≤A*B*C) :
    (x+y+z)^2≤A*x^2+B*y^2+C*z^2 := by
  have hsum : 0≤A*x^2+B*y^2+C*z^2 := by positivity
  have hrest:=mul_nonneg (sub_nonneg.mpr hw) hsum
  have h₁:=mul_nonneg hC.le (sq_nonneg (A*x-B*y))
  have h₂:=mul_nonneg hB.le (sq_nonneg (A*x-C*z))
  have h₃:=mul_nonneg hA.le (sq_nonneg (B*y-C*z))
  apply le_of_mul_le_mul_left (a:=A*B*C) _ (by positivity)
  nlinarith only [hrest,h₁,h₂,h₃]

/-- The reciprocal threshold for one active weak edge and its two endpoints,
stated without division. Other nonnegative costs are not needed. -/
theorem physical_edge_endpoint_cost (q r : RQuartet)
    (hq : quaternionNormSq q=1) (hr : quaternionNormSq r=1)
    (s t w : ℝ) (hs : 0≤s) (ht : 0≤t) (hw : 0<w)
    (hc : (1+2*s)*(1+2*t)+(1+2*t)*(2*w)+(2*w)*(1+2*s)≤(1+2*s)*(1+2*t)*(2*w)) :
    let T:=realTransition q r
    physicalCenter T≤s*(T 1 1)^2+t*(T 2 2)^2+w*(selectedMinor T 2)^2 := by
  let T:=realTransition q r
  have H:=physical_edge_two_endpoints q r hq hr
  change 2*physicalCenter T+(T 1 1)^2+(T 2 2)^2≤
    (|T 1 1| + |T 2 2| + |selectedMinor T 2|)^2 at H
  have H':=endpoint_weighted_square (1+2*s) (1+2*t) (2*w) |T 1 1| |T 2 2| |selectedMinor T 2|
    (by positivity) (by positivity) (by positivity) hc
  simp only [sq_abs] at H'
  change physicalCenter T≤s*(T 1 1)^2+t*(T 2 2)^2+w*(selectedMinor T 2)^2
  nlinarith only [H,H']

end TruthMines.MarcusDeOliveiraOrderFour