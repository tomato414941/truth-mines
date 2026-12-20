import TruthMines.MarcusDeOliveiraOrderFour.OrderedPairCap

namespace TruthMines.MarcusDeOliveiraOrderFour

private structure SplitMass where
  u : ℝ
  a : ℝ
  b : ℝ
  x : ℝ
  y : ℝ
  nonneg : 0 ≤ u
  le_one : u ≤ 1
  first_sq : x^2+a^2=u^2
  last_sq : y^2+b^2=(1-u)^2

private def SplitMass.flip (q : SplitMass) : SplitMass where
  u := 1-q.u
  a := q.b
  b := q.a
  x := q.y
  y := q.x
  nonneg := sub_nonneg.mpr q.le_one
  le_one := by linarith [q.nonneg]
  first_sq := q.last_sq
  last_sq := by rw [q.first_sq]; ring

private noncomputable def massEnergy (q r : SplitMass) : ℝ :=
  (q.a*q.b+r.a*r.b-q.u*r.u-(1-q.u)*(1-r.u)-q.x*r.x-q.y*r.y)/2

private def massSum (q r : SplitMass) : ℝ := q.u+r.u-1
private def weakSize (q : SplitMass) : ℝ := |q.a-q.b|

private theorem SplitMass.first_abs (q : SplitMass) : |q.a| ≤ q.u := by
  apply le_of_sq_le_sq _ q.nonneg
  rw [sq_abs]
  linarith only [q.first_sq, sq_nonneg q.x]

private theorem SplitMass.last_abs (q : SplitMass) : |q.b| ≤ 1-q.u := by
  apply le_of_sq_le_sq _ (sub_nonneg.mpr q.le_one)
  rw [sq_abs]
  linarith only [q.last_sq, sq_nonneg q.y]

private theorem small_mass_bracket (r : SplitMass) (hv : 0<r.u) (hside : r.u≤1/2) :
    r.b^2/(1-r.u)-r.a^2/r.u ≤ 2 * |r.b-r.a| := by
  have hv' : 0 < 1-r.u := by linarith
  have hc : r.a^2/(1-r.u) ≤ r.a^2/r.u :=
    div_le_div_of_nonneg_left (sq_nonneg _) hv (by linarith)
  have hd : r.b^2-r.a^2 ≤ |r.b-r.a| := by
    calc
      _ = (r.b+r.a)*(r.b-r.a) := by ring
      _ ≤ abs ((r.b+r.a)*(r.b-r.a)) := le_abs_self _
      _ = abs (r.b+r.a) * abs (r.b-r.a) := abs_mul _ _
      _ ≤ (abs r.b + abs r.a) * abs (r.b-r.a) :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)
      _ ≤ 1 * abs (r.b-r.a) := mul_le_mul_of_nonneg_right
        (by linarith only [r.first_abs, r.last_abs]) (abs_nonneg _)
      _ = _ := one_mul _
  have ht : (r.b^2-r.a^2)/(1-r.u) ≤ 2 * |r.b-r.a| := (div_le_iff₀ hv').2 (by
    nlinarith only [hd, mul_nonneg (abs_nonneg (r.b-r.a)) (show 0 ≤ 1-2*r.u by linarith)])
  rw [sub_div] at ht
  linarith only [hc,ht]

private theorem ordered_closed (q r : SplitMass) (hvu : r.u ≤ q.u)
    (hn : 0 ≤ massSum q r) (hside : r.u ≤ 1/2) :
    massEnergy q r ≤ massSum q r * weakSize r / 2 := by
  have hsum : 0 ≤ q.u+r.u-1 := hn
  have hh : 2 * massEnergy q r =
      q.a*q.b+r.a*r.b-q.u*r.u-(1-q.u)*(1-r.u)-q.x*r.x-q.y*r.y := by
    unfold massEnergy; ring
  rcases eq_or_lt_of_le r.nonneg with hr0 | hrpos
  · have hr : r.u=0 := hr0.symm
    have hq : q.u=1 := by linarith only [hsum,hr,q.le_one]
    have hzr : r.x^2+r.a^2=0 := by simpa [hr] using r.first_sq
    have hzq : q.y^2+q.b^2=0 := by simpa [hq] using q.last_sq
    have hxr : r.x=0 := sq_eq_zero_iff.mp (by linarith only [hzr,sq_nonneg r.x,sq_nonneg r.a])
    have har : r.a=0 := sq_eq_zero_iff.mp (by linarith only [hzr,sq_nonneg r.x,sq_nonneg r.a])
    have hyq : q.y=0 := sq_eq_zero_iff.mp (by linarith only [hzq,sq_nonneg q.y,sq_nonneg q.b])
    have hbq : q.b=0 := sq_eq_zero_iff.mp (by linarith only [hzq,sq_nonneg q.y,sq_nonneg q.b])
    simp [massEnergy,massSum,hxr,har,hyq,hbq,hq,hr]
  · rcases lt_or_eq_of_le q.le_one with hqu | hq
    · have h := ordered_opposite_weak_cap hrpos hqu hvu hsum hside q.first_sq q.last_sq
        r.first_sq r.last_sq hh r.first_abs r.last_abs
      simpa only [massSum,weakSize,abs_sub_comm r.b r.a] using h
    · have hzq : q.y^2+q.b^2=0 := by simpa [hq] using q.last_sq
      have hyq : q.y=0 := sq_eq_zero_iff.mp (by linarith only [hzq,sq_nonneg q.y,sq_nonneg q.b])
      have hbq : q.b=0 := sq_eq_zero_iff.mp (by linarith only [hzq,sq_nonneg q.y,sq_nonneg q.b])
      have hp := pair_mass_square_bound (u:=q.u) (v:=r.u) (by linarith) hrpos
        q.first_sq r.first_sq
      have hv' : 0<1-r.u := by linarith
      have hf : r.a*r.b-(1/r.u)*r.a^2/2 =
          -(((1-r.u)*r.a-r.u*r.b)^2/(2*r.u*(1-r.u))) +
            r.u/2*(r.b^2/(1-r.u)-r.a^2/r.u) := by
        field_simp [ne_of_gt hrpos,ne_of_gt hv']
        ring
      have hnon : 0 ≤ ((1-r.u)*r.a-r.u*r.b)^2/(2*r.u*(1-r.u)) := by positivity
      have ha0 : 0 ≤ r.u*q.a^2 := mul_nonneg r.nonneg (sq_nonneg q.a)
      rw [hq,hbq,hyq] at hh
      rw [hq] at hp
      have hstep : 2*massEnergy q r ≤ r.a*r.b-(1/r.u)*r.a^2/2 := by
        linarith only [hh,hp,ha0]
      have hbr := small_mass_bracket r hrpos hside
      have hmul := mul_le_mul_of_nonneg_left hbr (div_nonneg r.nonneg (by norm_num : (0:ℝ) ≤ 2))
      unfold massSum weakSize
      rw [hq,abs_sub_comm r.a r.b]
      linarith only [hstep,hf,hnon,hmul]

private theorem positive_sum_cap (q r : SplitMass)
    (hn : 0 ≤ massSum q r) (hs : (2*q.u-1)*(2*r.u-1)≤0) :
    massEnergy q r ≤ massSum q r * max (weakSize q) (weakSize r)/2 := by
  rcases le_total r.u q.u with hrq | hqr
  · have hv : r.u≤1/2 := by
      by_contra! bad
      have h1 : 0<2*q.u-1 := by linarith
      have h2 : 0<2*r.u-1 := by linarith
      exact (not_lt_of_ge hs) (mul_pos h1 h2)
    have h := ordered_closed q r hrq hn hv
    have hmax := mul_le_mul_of_nonneg_left (le_max_right (weakSize q) (weakSize r)) hn
    linarith only [h,hmax]
  · have hv : q.u≤1/2 := by
      by_contra! bad
      have h1 : 0<2*q.u-1 := by linarith
      have h2 : 0<2*r.u-1 := by linarith
      exact (not_lt_of_ge hs) (mul_pos h1 h2)
    have hsw : massSum r q=massSum q r := by unfold massSum; ring
    have hesw : massEnergy r q=massEnergy q r := by unfold massEnergy; ring
    have h := ordered_closed r q hqr (hsw ▸ hn) hv
    rw [hsw,hesw] at h
    have hmax := mul_le_mul_of_nonneg_left (le_max_left (weakSize q) (weakSize r)) hn
    linarith only [h,hmax]

private theorem all_mass_cap (q r : SplitMass) (hs : (2*q.u-1)*(2*r.u-1)≤0) :
    massEnergy q r ≤ |massSum q r| * max (weakSize q) (weakSize r)/2 := by
  by_cases hn : 0≤massSum q r
  · rw [abs_of_nonneg hn]
    exact positive_sum_cap q r hn hs
  · have hs' : (2*q.flip.u-1)*(2*r.flip.u-1)≤0 := by
      change (2*(1-q.u)-1)*(2*(1-r.u)-1)≤0
      nlinarith only [hs]
    have hn' : massSum q.flip r.flip = -massSum q r := by
      simp only [massSum,SplitMass.flip]; ring
    have he' : massEnergy q.flip r.flip = massEnergy q r := by
      simp only [massEnergy,SplitMass.flip]; ring
    have hg (z : SplitMass) : weakSize z.flip=weakSize z := abs_sub_comm _ _
    have h := positive_sum_cap q.flip r.flip (by rw [hn']; linarith) hs'
    simpa only [hn',he',hg,abs_of_neg (lt_of_not_ge hn)] using h

private def splitQuaternion (q : RQuartet) (hq : quaternionNormSq q=1) : SplitMass where
  u := q 0^2+q 1^2
  a := 2*q 0*q 1
  b := 2*q 2*q 3
  x := q 0^2-q 1^2
  y := q 2^2-q 3^2
  nonneg := by positivity
  le_one := by unfold quaternionNormSq at hq; linarith only [hq,sq_nonneg (q 2),sq_nonneg (q 3)]
  first_sq := by ring
  last_sq := by
    have h : 1-(q 0^2+q 1^2)=q 2^2+q 3^2 := by unfold quaternionNormSq at hq; linarith
    rw [h]; ring

/-- The complete opposite-sign estimate in the quaternion coordinates, including boundary masses. -/
theorem realCap_opposite_weak_pair (q r : RQuartet)
    (hq : quaternionNormSq q=1) (hr : quaternionNormSq r=1)
    (hopp : rotationDiagonal q 0*rotationDiagonal r 0 ≤ 0) :
    realCap q r ≤ |q 0^2+q 1^2+r 0^2+r 1^2-1| *
      max |2*q 0*q 1-2*q 2*q 3| |2*r 0*r 1-2*r 2*r 3| / 2 := by
  let a := splitQuaternion q hq
  let b := splitQuaternion r hr
  have hqc : 1-(q 0^2+q 1^2)=q 2^2+q 3^2 := by unfold quaternionNormSq at hq; linarith
  have hrc : 1-(r 0^2+r 1^2)=r 2^2+r 3^2 := by unfold quaternionNormSq at hr; linarith
  have hdq : 2*a.u-1=rotationDiagonal q 0 := by
    simp [a,splitQuaternion,rotationDiagonal]; linarith only [hqc]
  have hdr : 2*b.u-1=rotationDiagonal r 0 := by
    simp [b,splitQuaternion,rotationDiagonal]; linarith only [hrc]
  have hE : massEnergy a b=realCap q r := by
    simp only [a,b,splitQuaternion,massEnergy,realCap]
    rw [hqc,hrc]
    ring
  have hg := all_mass_cap a b (by rw [hdq,hdr]; exact hopp)
  rw [hE] at hg
  simpa only [a,b,splitQuaternion,massSum,weakSize,add_assoc] using hg

/-- The opposite-axis estimate for actual principal and complementary weak minors. -/
theorem physicalCenter_opposite_weak_pair (q r : RQuartet)
    (hq : quaternionNormSq q=1) (hr : quaternionNormSq r=1)
    (hopp : rotationDiagonal q 0*rotationDiagonal r 0 ≤ 0) :
    let T := realTransition q r
    physicalCenter T ≤ |selectedMinor T 0| * (|selectedMinor T 5| + |selectedMinor T 7|)/2 := by
  let T := realTransition q r
  let n := selectedMinor T 0
  let x := selectedMinor T 5
  let y := selectedMinor T 7
  let u := 2*q 0*q 1-2*q 2*q 3
  let v := 2*r 0*r 1-2*r 2*r 3
  have hn : n=q 0^2+q 1^2+r 0^2+r 1^2-1 := by
    dsimp only [n,T]
    rw [selectedMinor_unit q r hq hr]
    simp [planeEntry,realRotation,rotationDiagonal]
    unfold quaternionNormSq at hq hr
    linarith only [hq,hr]
  have hu : u = -(x+y) := by
    dsimp only [u,x,y,T]
    simp_rw [selectedMinor_unit q r hq hr]
    simp [planeEntry,realRotation]
    ring
  have hv : v=x-y := by
    dsimp only [v,x,y,T]
    simp_rw [selectedMinor_unit q r hq hr]
    simp [planeEntry,realRotation]
    ring
  have hmax : max |u| |v| ≤ |x| + |y| := by
    apply max_le
    · rw [hu,abs_neg]
      exact abs_add_le _ _
    · rw [hv,sub_eq_add_neg]
      simpa only [abs_neg] using abs_add_le x (-y)
  have h := realCap_opposite_weak_pair q r hq hr hopp
  change realCap q r ≤ _ * max |u| |v| / 2 at h
  rw [←hn] at h
  change physicalCenter (realTransition q r) ≤ |n| * (|x|+|y|)/2
  rw [physicalCenter_realTransition q r hq hr]
  exact h.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmax (abs_nonneg n)) (by norm_num))

private theorem weighted_opposite_pair (n x y d P Q : ℝ)
    (hp : 0<P) (hq : 0<Q) (hc : P+Q≤16*d*P*Q) :
    |n| * (|x|+|y|)/2 ≤ d*n^2+P*x^2+Q*y^2 := by
  apply (mul_le_mul_iff_of_pos_left (by positivity : 0 < 4*P*Q)).mp
  have hi : 4*P*Q*(d*n^2+P*x^2+Q*y^2) - 4*P*Q*(|n| * (|x|+|y|)/2) =
      Q*(2*P*|x|-|n|/2)^2 + P*(2*Q*|y|-|n|/2)^2 + (4*d*P*Q-(P+Q)/4)*|n|^2 := by
    have e1 := sq_abs n
    have e2 := sq_abs x
    have e3 := sq_abs y
    linear_combination (norm := ring_nf) -4*d*P*Q*e1 - 4*P^2*Q*e2 - 4*P*Q^2*e3
  have hc' : 0≤4*d*P*Q-(P+Q)/4 := by linarith only [hc]
  linarith only [hi, mul_nonneg (le_of_lt hq) (sq_nonneg (2*P*|x|-|n|/2)),
    mul_nonneg (le_of_lt hp) (sq_nonneg (2*Q*|y|-|n|/2)),
    mul_nonneg hc' (sq_nonneg |n|)]

/-- A full open cone with both complementary weak masses active is physically safe. -/
theorem physicalCenter_le_opposite_weak_cost (q r : RQuartet)
    (hq : quaternionNormSq q=1) (hr : quaternionNormSq r=1)
    (d P Q : ℝ) (hd : 1/2≤d) (hP : 0<P) (hQ : 0<Q)
    (hcoeff : P+Q≤16*d*P*Q) :
    let T := realTransition q r
    physicalCenter T ≤ d*(selectedMinor T 0)^2+P*(selectedMinor T 5)^2+
      Q*(selectedMinor T 7)^2 := by
  let T := realTransition q r
  change physicalCenter T ≤ _
  by_cases h : d*(selectedMinor T 0)^2 < physicalCenter T
  · have hop := opposite_axis_sign_of_principal_cost_lt_cap q r hq hr d hd h
    exact (physicalCenter_opposite_weak_pair q r hq hr (le_of_lt hop)).trans
      (weighted_opposite_pair _ _ _ _ _ _ hP hQ hcoeff)
  · have hp' := mul_nonneg (le_of_lt hP) (sq_nonneg (selectedMinor T 5))
    have hq' := mul_nonneg (le_of_lt hQ) (sq_nonneg (selectedMinor T 7))
    linarith only [le_of_not_gt h,hp',hq']

end TruthMines.MarcusDeOliveiraOrderFour
