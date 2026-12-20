import TruthMines.MarcusDeOliveiraOrderFour.WeakGap

namespace TruthMines.MarcusDeOliveiraOrderFour

/-- The signed principal product is covered by its three costs whenever one
coefficient times the sum of the other two is at least one quarter. -/
theorem principal_product_le_three_costs (x y z d e f : ℝ)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (hcoef : 1 ≤ 4*d*(e+f)) : |x*y*z| ≤ d*x^2+e*y^2+f*z^2 := by
  have hd' : 0<d := by
    by_contra! h
    have hh : d=0 := le_antisymm h hd
    rw [hh] at hcoef
    linarith only [hcoef]
  have hybox : 0 ≤ (1-abs y)*(1+abs y) := mul_nonneg (sub_nonneg.mpr hy) (by positivity)
  have hzbox : 0 ≤ (1-abs z)*(1+abs z) := mul_nonneg (sub_nonneg.mpr hz) (by positivity)
  have hy' : y^2 ≤ 1 := by nlinarith only [sq_abs y,hybox]
  have hz' : z^2 ≤ 1 := by nlinarith only [sq_abs z,hzbox]
  have hcost : (e+f)*(y*z)^2 ≤ e*y^2+f*z^2 := by
    nlinarith only [mul_nonneg (mul_nonneg he (sq_nonneg y)) (sub_nonneg.mpr hz'),
      mul_nonneg (mul_nonneg hf (sq_nonneg z)) (sub_nonneg.mpr hy')]
  have hbox : abs x * abs (y*z) ≤ d*x^2+(e+f)*(y*z)^2 := by
    apply (mul_le_mul_iff_of_pos_left (by positivity : 0<4*d)).mp
    have hId : 4*d*(d*x^2+(e+f)*(y*z)^2) - 4*d*(abs x * abs (y*z)) =
        (2*d*abs x-abs (y*z))^2+(4*d*(e+f)-1)*(abs (y*z))^2 := by
      linear_combination (norm := ring_nf) -4*d^2*(sq_abs x) -
        4*d*(e+f)*(sq_abs (y*z))
    linarith only [hId, sq_nonneg (2*d*abs x-abs (y*z)),
      mul_nonneg (sub_nonneg.mpr hcoef) (sq_nonneg (abs (y*z)))]
  rw [mul_assoc,abs_mul]
  linarith only [hbox,hcost]

/-- Twice the diagonal part of the weak-free pencil in opposite pair sums. -/
def weakFreeDiagonalForm (a b c y z w : ℝ) : ℝ :=
  2*((a-1)*y^2+(b-1)*z^2+(c-1)*w^2) + (y+z+w)^2

theorem weakFreeDiagonalForm_small (a b c u v : ℝ)
    (ha : a<1) (hb : b<1) (hc : c<1) (hne : u≠0 ∨ v≠0) :
    weakFreeDiagonalForm a b c (-(u+v)) u v < 0 := by
  unfold weakFreeDiagonalForm
  have h₁ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_lt ha)) (sq_nonneg (u+v))
  have h₂ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_lt hb)) (sq_nonneg u)
  have h₃ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_lt hc)) (sq_nonneg v)
  rcases hne with h | h
  · nlinarith only [h₁,h₂,h₃,mul_neg_of_neg_of_pos (sub_neg.mpr hb) (sq_pos_of_ne_zero h)]
  · nlinarith only [h₁,h₂,h₃,mul_neg_of_neg_of_pos (sub_neg.mpr hc) (sq_pos_of_ne_zero h)]

private theorem binary_positive (A B C u v : ℝ) (hA : 0<A)
    (hdet : 0<A*C-B^2) (hne : u≠0 ∨ v≠0) :
    0<A*u^2-2*B*u*v+C*v^2 := by
  by_cases hv : v=0
  · have hu := hne.resolve_right (not_not.mpr hv)
    subst v
    simpa using mul_pos hA (sq_pos_of_ne_zero hu)
  · have hi : A*(A*u^2-2*B*u*v+C*v^2) =
        (A*u-B*v)^2+(A*C-B^2)*v^2 := by ring
    have ht := add_pos_of_nonneg_of_pos (sq_nonneg (A*u-B*v))
      (mul_pos hdet (sq_pos_of_ne_zero hv))
    rw [←hi] at ht
    exact (mul_pos_iff_of_pos_left hA).mp ht

/-- If the largest principal coefficient is big and physical safety did not
already apply, a different explicit two-plane is strictly negative. -/
theorem weakFreeDiagonalForm_large (a b c u v : ℝ)
    (ha : 1≤a) (hb : 0≤b) (hc : 0≤c) (hbudget : a*(b+c)<1)
    (hne : u≠0 ∨ v≠0) :
    weakFreeDiagonalForm a b c (-(u+v)) ((2*a-1)*u) ((2*a-1)*v) < 0 := by
  let l:=2*a-1
  let A:=a-l*b
  let C:=a-l*c
  have ha' : 0<a := by linarith
  have hl : 0<l := by dsimp [l]; linarith
  have hab : a*b<1 := by nlinarith only [hbudget,mul_nonneg (le_of_lt ha') hc]
  have hA : 0<A := by
    have hi : a*A=(a-1)^2+l*(1-a*b) := by dsimp [A,l]; ring
    have hp := add_pos_of_nonneg_of_pos (sq_nonneg (a-1)) (mul_pos hl (sub_pos.mpr hab))
    rw [←hi] at hp
    exact (mul_pos_iff_of_pos_left ha').mp hp
  have hd : 0<A*C-(a-1)^2 := by
    have hi : A*C-(a-1)^2=l*(1-a*(b+c)+l*b*c) := by dsimp [A,C,l]; ring
    rw [hi]
    exact mul_pos hl (add_pos_of_pos_of_nonneg (sub_pos.mpr hbudget)
      (mul_nonneg (mul_nonneg (le_of_lt hl) hb) hc))
  have hq:=binary_positive A (a-1) C u v hA hd hne
  have hi : weakFreeDiagonalForm a b c (-(u+v)) (l*u) (l*v) =
      -2*l*(A*u^2-2*(a-1)*u*v+C*v^2) := by dsimp [weakFreeDiagonalForm,A,C,l];ring
  change weakFreeDiagonalForm a b c (-(u+v)) (l*u) (l*v)<0
  rw [hi]
  exact mul_neg_of_neg_of_pos (by linarith only [hl] : -2*l<0) hq

/-- The residual in the singleton monotonicity inequality in an isotropic
orthonormal basis is the sum of a diagonal-difference and an off-diagonal square. -/
theorem singleton_gram_residual (u v x y z : ℝ) :
    2*(u^2+v^2)+x^2+z^2+2*y^2-(x+z)^2/2 - 2*(u^2+v^2) =
      (x-z)^2/2+2*y^2 := by ring

end TruthMines.MarcusDeOliveiraOrderFour
