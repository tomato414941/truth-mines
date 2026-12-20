module

public import TruthMines.MarcusDeOliveiraOrderFour.Flattening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A dominance obstruction at every bad quaternionic center

For real order-four transitions, the two unit quaternions determine the
center mass and the three diagonal entries of each associated rotation.
A strictly negative center requires the squared diagonals of one rotation
to dominate those of the other in *all three* axes. No spectral, contact-set,
or weak-gap hypothesis enters the quaternion inequality below.
-/

@[expose] public section
namespace TruthMines.MarcusDeOliveiraOrderFour

abbrev RQuartet := Fin 4 → ℝ

def quaternionNormSq (q : RQuartet) : ℝ := q 0^2 + q 1^2 + q 2^2 + q 3^2

def realCap (q r : RQuartet) : ℝ :=
  2 * (q 0*q 1*q 2*q 3 + r 0*r 1*r 2*r 3) -
    (q 0^2*r 0^2 + q 1^2*r 1^2 + q 2^2*r 2^2 + q 3^2*r 3^2)

def rotationDiagonal (q : RQuartet) : Fin 3 → ℝ :=
  ![q 0^2+q 1^2-q 2^2-q 3^2, q 0^2+q 2^2-q 3^2-q 1^2,
    q 0^2+q 3^2-q 1^2-q 2^2]

private theorem folded_triangle (d e u v l m : ℝ) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (h₁ : d^2+u^2=l^2) (h₂ : e^2+v^2=m^2) :
    (|d|+|e|)^2 + (u+v)^2 ≤ (l+m)^2 := by
  have hc : (|d| * |e|+u*v)^2 ≤ (l*m)^2 := calc
    _ ≤ (|d|^2+u^2)*(|e|^2+v^2) := by
      nlinarith only [sq_nonneg (|d| * v-|e| * u)]
    _ = _ := by rw [sq_abs, sq_abs, h₁, h₂]; ring
  have hz := le_of_sq_le_sq hc (mul_nonneg hl hm)
  nlinarith only [hz, h₁, h₂, sq_abs d, sq_abs e]

private theorem weighted_pair (r s p q : ℝ) :
    (r*p-s*q)^2 ≤ (|r|+|s|)*(|r| * p^2+|s| * q^2) := by
  rcases le_total 0 r with hr|hr <;> rcases le_total 0 s with hs|hs
  · rw [abs_of_nonneg hr, abs_of_nonneg hs]
    nlinarith only [mul_nonneg (mul_nonneg hr hs) (sq_nonneg (p+q))]
  · rw [abs_of_nonneg hr, abs_of_nonpos hs]
    nlinarith only [mul_nonneg (mul_nonpos_of_nonneg_of_nonpos hr hs |> neg_nonneg.mpr)
      (sq_nonneg (p-q))]
  · rw [abs_of_nonpos hr, abs_of_nonneg hs]
    nlinarith only [mul_nonneg (mul_nonpos_of_nonpos_of_nonneg hr hs |> neg_nonneg.mpr)
      (sq_nonneg (p-q))]
  · rw [abs_of_nonpos hr, abs_of_nonpos hs]
    nlinarith only [mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hr hs) (sq_nonneg (p+q))]

private theorem contraction_three (k d U V u v : ℝ) (hn : k^2+2*U^2+2*V^2 ≤ 1) :
    2*(k*d+U*u-V*v)^2 ≤ 2*d^2+u^2+v^2 := calc
  _ ≤ (k^2+2*U^2+2*V^2)*(2*d^2+u^2+v^2) := by
    nlinarith only [sq_nonneg (k*u-2*U*d), sq_nonneg (k*v+2*V*d), sq_nonneg (U*v+V*u)]
  _ ≤ _ := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hn) (by positivity : 0 ≤ 2*d^2+u^2+v^2)]

private theorem folded_bounds (p q r s U V u v t h : ℝ)
    (hn : (|r|+|s|)^2+2*U^2+2*V^2 ≤ 1)
    (ht : t=r*p-s*q+U*u-V*v) (hh : h=2*t^2-p^2-q^2-u^2-v^2) :
    (|r|+|s|)*h ≤ (|r|-|s|)*(p^2-q^2) ∧
      (0 < h → 0 < (r^2-s^2)*(p^2-q^2)) := by
  let k := |r|+|s|
  have hk : 0 ≤ k := by dsimp [k]; positivity
  rcases eq_or_lt_of_le hk with hz|hk'
  · have hr : r = 0 := abs_eq_zero.mp (by dsimp [k] at hz; linarith [abs_nonneg r, abs_nonneg s])
    have hs : s = 0 := abs_eq_zero.mp (by dsimp [k] at hz; linarith [abs_nonneg r, abs_nonneg s])
    subst r; subst s
    simp only [abs_zero, zero_add, zero_mul, sub_zero] at hn ht ⊢
    have hc := contraction_three 0 0 U V u v hn
    constructor
    · simp
    · intro hpos
      exfalso
      rw [ht] at hh
      nlinarith only [hh, hpos, hc, sq_nonneg p, sq_nonneg q]
  · let d := (r*p-s*q)/k
    have hkd : k*d = r*p-s*q := by
      dsimp [d]
      field_simp
    have hw : k*d^2 ≤ |r| * p^2+|s| * q^2 := by
      apply (mul_le_mul_iff_of_pos_left hk').mp
      have e := congrArg (fun z : ℝ => z^2) hkd
      have hpair := weighted_pair r s p q
      change (r*p-s*q)^2 ≤ k*(|r| * p^2+|s| * q^2) at hpair
      nlinarith only [e, hpair]
    have hc := contraction_three k d U V u v hn
    rw [hkd, ← ht] at hc
    have hm : k*h ≤ (|r|-|s|)*(p^2-q^2) := by
      have hb : h ≤ 2*d^2-p^2-q^2 := by linarith only [hh,hc]
      have hscaled := mul_le_mul_of_nonneg_left hb hk
      dsimp [k] at hw hscaled ⊢
      nlinarith only [hw,hscaled]
    refine ⟨hm, fun hpos => ?_⟩
    have hstrict := lt_of_lt_of_le (mul_pos hk' hpos) hm
    have hprod := mul_pos hk' hstrict
    dsimp [k] at hprod
    nlinarith only [hprod, sq_abs r, sq_abs s]

private noncomputable def foldD (x y : ℝ) := (x^2-y^2)/2
private noncomputable def foldL (x y : ℝ) := (x^2+y^2)/2

private theorem fold_circle (x y : ℝ) : (foldD x y)^2+(x*y)^2=(foldL x y)^2 := by
  unfold foldD foldL
  ring

private theorem folded_norm (a b c d e f g h : ℝ)
    (ha : a^2+b^2+c^2+d^2=1) (hb : e^2+f^2+g^2+h^2=1) :
    (|foldD a d-foldD e h|+|foldD b c-foldD f g|)^2+
      2*(a*d+b*c)^2+2*(e*h+f*g)^2 ≤ 1 := by
  have z₁ := folded_triangle (foldD a d) (foldD b c) (a*d) (b*c)
    (foldL a d) (foldL b c) (by unfold foldL; positivity) (by unfold foldL; positivity)
    (fold_circle a d) (fold_circle b c)
  have z₂ := folded_triangle (foldD e h) (foldD f g) (e*h) (f*g)
    (foldL e h) (foldL f g) (by unfold foldL; positivity) (by unfold foldL; positivity)
    (fold_circle e h) (fold_circle f g)
  have l₁ : foldL a d+foldL b c=1/2 := by unfold foldL; linarith
  have l₂ : foldL e h+foldL f g=1/2 := by unfold foldL; linarith
  rw [l₁] at z₁
  rw [l₂] at z₂
  have ax : |foldD a d-foldD e h| ≤ |foldD a d|+|foldD e h| := abs_sub _ _
  have ay : |foldD b c-foldD f g| ≤ |foldD b c|+|foldD f g| := abs_sub _ _
  let X := |foldD a d|+|foldD b c|
  let Y := |foldD e h|+|foldD f g|
  have hsum : |foldD a d-foldD e h|+|foldD b c-foldD f g| ≤ X+Y := by dsimp [X,Y]; linarith
  have hxy : 0 ≤ X+Y := by dsimp [X,Y]; positivity
  have hzz : 0 ≤ |foldD a d-foldD e h| + |foldD b c-foldD f g| := by positivity
  have hsq := sq_le_sq' (by linarith : -(X+Y) ≤ |foldD a d-foldD e h| + |foldD b c-foldD f g|) hsum
  have hdif := sq_nonneg (X-Y)
  dsimp [X,Y] at hsq hdif
  nlinarith only [hsq, hdif, z₁, z₂]

/-- In a fixed pair of axes the bad-center mass forces the ordering of both
squared rotation-diagonal entries to agree. The other pairs follow by cycling. -/
private theorem realCap_pair_bounds (q r : RQuartet)
    (hq : quaternionNormSq q = 1) (hr : quaternionNormSq r = 1) (hc : 0 < realCap q r) :
    0 < ((rotationDiagonal q 0)^2-(rotationDiagonal r 0)^2)*
      ((rotationDiagonal q 1)^2-(rotationDiagonal r 1)^2) ∧
      realCap q r ≤ |((rotationDiagonal q 0+rotationDiagonal r 0)/2)*
        ((rotationDiagonal q 1+rotationDiagonal r 1)/2)| := by
  let p := foldD (q 0) (q 3)+foldD (r 0) (r 3)
  let z := foldD (q 1) (q 2)+foldD (r 1) (r 2)
  let a := foldD (q 0) (q 3)-foldD (r 0) (r 3)
  let b := foldD (q 1) (q 2)-foldD (r 1) (r 2)
  let U := q 0*q 3+q 1*q 2
  let V := r 0*r 3+r 1*r 2
  let u := q 0*q 3-q 1*q 2
  let v := r 0*r 3-r 1*r 2
  let t := foldL (q 0) (q 3)-foldL (r 0) (r 3)
  have hn := folded_norm (q 0) (q 1) (q 2) (q 3) (r 0) (r 1) (r 2) (r 3) hq hr
  have ht : t=a*p-b*z+U*u-V*v := by
    have hq' : foldL (q 1) (q 2)=1/2-foldL (q 0) (q 3) := by
      unfold foldL; unfold quaternionNormSq at hq; linarith
    have hr' : foldL (r 1) (r 2)=1/2-foldL (r 0) (r 3) := by
      unfold foldL; unfold quaternionNormSq at hr; linarith
    calc
      _ = (foldL (q 0) (q 3))^2-(foldL (q 1) (q 2))^2+
          (foldL (r 1) (r 2))^2-(foldL (r 0) (r 3))^2 := by rw [hq',hr']; dsimp [t]; ring
      _ = _ := by dsimp [a,b,p,z,U,u,V,v,foldL,foldD]; ring
  have hh : realCap q r = 2*t^2-p^2-z^2-u^2-v^2 := by
    dsimp [realCap,t,p,z,u,v,foldL,foldD]
    unfold quaternionNormSq at hq hr
    linear_combination -(q 0^2-q 1^2-q 2^2+q 3^2-r 0^2+r 1^2+r 2^2-r 3^2)/4 * (hq-hr)
  have raw := folded_bounds p z a b U V u v t (realCap q r) hn ht hh
  have hit := raw.2 hc
  have heq : ((rotationDiagonal q 0)^2-(rotationDiagonal r 0)^2)*
      ((rotationDiagonal q 1)^2-(rotationDiagonal r 1)^2) = 16*((a^2-b^2)*(p^2-z^2)) := by
    simp [rotationDiagonal, a,b,p,z,foldD]
    ring
  refine ⟨?_,?_⟩
  · rw [heq]
    linarith only [hit]
  · have hk : 0 < |a|+|b| := by
      by_contra hn
      have ha : a = 0 := abs_eq_zero.mp (by linarith [abs_nonneg a,abs_nonneg b])
      have hb : b = 0 := abs_eq_zero.mp (by linarith [abs_nonneg a,abs_nonneg b])
      rw [ha,hb] at hit
      norm_num at hit
    have hu : (|a|-|b|)*(p^2-z^2) ≤ (|a|+|b|)*|p^2-z^2| := by
      rcases le_total 0 (p^2-z^2) with hp|hp
      · rw [abs_of_nonneg hp]
        exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg b]) hp
      · rw [abs_of_nonpos hp]
        nlinarith only [mul_nonneg (abs_nonneg a) (neg_nonneg.mpr hp)]
    have hbound := (mul_le_mul_iff_of_pos_left hk).mp (raw.1.trans hu)
    have hfactor : ((rotationDiagonal q 0+rotationDiagonal r 0)/2)*
        ((rotationDiagonal q 1+rotationDiagonal r 1)/2) = p^2-z^2 := by
      simp [rotationDiagonal,p,z,foldD]
      ring
    rwa [hfactor]

theorem realCap_positive_pair_dominance (q r : RQuartet)
    (hq : quaternionNormSq q = 1) (hr : quaternionNormSq r = 1) (hc : 0 < realCap q r) :
    0 < ((rotationDiagonal q 0)^2-(rotationDiagonal r 0)^2)*
      ((rotationDiagonal q 1)^2-(rotationDiagonal r 1)^2) :=
  (realCap_pair_bounds q r hq hr hc).1

theorem realCap_le_principal_product (q r : RQuartet)
    (hq : quaternionNormSq q = 1) (hr : quaternionNormSq r = 1) :
    realCap q r ≤ |((rotationDiagonal q 0+rotationDiagonal r 0)/2)*
      ((rotationDiagonal q 1+rotationDiagonal r 1)/2)| := by
  rcases lt_or_ge 0 (realCap q r) with hp|hn
  · exact (realCap_pair_bounds q r hq hr hp).2
  · exact hn.trans (abs_nonneg _)

def cycleQuaternion (q : RQuartet) : RQuartet := ![q 0,q 2,q 3,q 1]

@[simp] theorem quaternionNormSq_cycle (q : RQuartet) :
    quaternionNormSq (cycleQuaternion q) = quaternionNormSq q := by
  simp [quaternionNormSq,cycleQuaternion]
  ring

@[simp] theorem realCap_cycle (q r : RQuartet) :
    realCap (cycleQuaternion q) (cycleQuaternion r) = realCap q r := by
  simp [realCap,cycleQuaternion]
  ring

theorem realCap_positive_uniform_dominance (q r : RQuartet)
    (hq : quaternionNormSq q = 1) (hr : quaternionNormSq r = 1) (hc : 0 < realCap q r) :
    (∀ i, (rotationDiagonal q i)^2 < (rotationDiagonal r i)^2) ∨
    (∀ i, (rotationDiagonal r i)^2 < (rotationDiagonal q i)^2) := by
  let a (i : Fin 3) := (rotationDiagonal q i)^2-(rotationDiagonal r i)^2
  have h01 : 0 < a 0 * a 1 := realCap_positive_pair_dominance q r hq hr hc
  have h12' := realCap_positive_pair_dominance (cycleQuaternion q) (cycleQuaternion r)
    (by simpa using hq) (by simpa using hr) (by simpa using hc)
  have h12 : 0 < a 1 * a 2 := by
    simpa [a,cycleQuaternion,rotationDiagonal] using h12'
  rcases (mul_pos_iff.mp h01) with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · right
    have h2 : 0 < a 2 := (mul_pos_iff_of_pos_left h1).mp h12
    intro i
    fin_cases i <;> first | exact sub_pos.mp h0 | exact sub_pos.mp h1 | exact sub_pos.mp h2
  · left
    have h2 : a 2 < 0 := by
      rcases mul_pos_iff.mp h12 with ⟨ha,_⟩ | ⟨_,ha⟩
      · linarith
      · exact ha
    intro i
    fin_cases i <;> first | exact sub_neg.mp h0 | exact sub_neg.mp h1 | exact sub_neg.mp h2

end TruthMines.MarcusDeOliveiraOrderFour
