/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BeyondEndoscopySymPower.ArchimedeanResidue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Explicit finite-interval estimates for the symmetric-square residue

All approximations below use rational Taylor polynomials together with
the proven Euler–Maclaurin remainder. The final finite interval
inequalities are checked by the Lean kernel; they bound the whole compact
interval, and are combined with the analytic estimates near zero and at
infinity.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Results.BeyondEndoscopySymPower

open Complex Filter MeasureTheory Set
open scoped BigOperators Topology ComplexConjugate
noncomputable section

private def qLog (n : ℕ) : ℚ :=
  match n with
  | 1 => 0
  | 2 => 693147/1000000
  | 3 => 1098612/1000000
  | 4 => 1386294/1000000
  | 5 => 1609438/1000000
  | 6 => 1791759/1000000
  | 7 => 1945910/1000000
  | 8 => 2079442/1000000
  | 9 => 2197225/1000000
  | 10 => 2302585/1000000
  | 11 => 2397895/1000000
  | 12 => 2484907/1000000
  | _ => 0

private def realExpPoly (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 24, x^j/(j.factorial : ℝ)

private theorem realExpPoly_error {x : ℝ} (hx : |x| ≤ 4) :
    |Real.exp x - realExpPoly x| ≤ 2*|x|^24/(24.factorial : ℝ) := by
  have h := Complex.exp_bound' (x := (x : ℂ)) (n := 24)
    (by rw [Complex.norm_real]; norm_num; linarith)
  have he : (∑ j ∈ Finset.range 24, (x : ℂ)^j/(j.factorial : ℂ)) =
      ((realExpPoly x : ℝ) : ℂ) := by
    unfold realExpPoly
    push_cast
    rfl
  rw [he, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real,
    Complex.norm_real] at h
  simpa [mul_div_assoc',mul_comm,mul_left_comm] using h

private theorem qLog_error {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 12) :
    |Real.log (n : ℝ) - (qLog n : ℝ)| ≤ 1/1000000 := by
  have h₁ : |(qLog n : ℝ) - 1/1000000| ≤ 4 := by
    interval_cases n <;> norm_num [qLog]
  have h₂ : |(qLog n : ℝ) + 1/1000000| ≤ 4 := by
    interval_cases n <;> norm_num [qLog]
  have e₁ := realExpPoly_error h₁
  have e₂ := realExpPoly_error h₂
  have hlo : Real.exp ((qLog n : ℝ)-1/1000000) ≤ (n : ℝ) := by
    have h := (abs_le.mp e₁).2
    suffices realExpPoly ((qLog n : ℝ)-1/1000000) +
        2*|(qLog n : ℝ)-1/1000000|^24/(24.factorial:ℝ) ≤ (n : ℝ) by linarith
    interval_cases n <;> norm_num [qLog,realExpPoly,Finset.sum_range_succ]
  have hhi : (n : ℝ) ≤ Real.exp ((qLog n : ℝ)+1/1000000) := by
    have h := (abs_le.mp e₂).1
    suffices (n : ℝ) ≤ realExpPoly ((qLog n : ℝ)+1/1000000) -
        2*|(qLog n : ℝ)+1/1000000|^24/(24.factorial:ℝ) by linarith
    interval_cases n <;> norm_num [qLog,realExpPoly,Finset.sum_range_succ]
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hloglo := (Real.le_log_iff_exp_le hp).mpr hlo
  have hloghi := (Real.log_le_iff_le_exp hp).mpr hhi
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private def qPi : ℚ := 314159265/100000000

private theorem qPi_error : |Real.pi-(qPi:ℝ)| ≤ 1/100000000 := by
  apply abs_le.mpr
  norm_num [qPi]
  constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]

private def phaseIndex (y : ℚ) (n : ℕ) : ℤ :=
  ⌊((-y*qLog n)+qPi)/(2*qPi)⌋

private def phaseQ (y : ℚ) (n : ℕ) : ℚ :=
  -y*qLog n - (phaseIndex y n : ℚ)*(2*qPi)

private theorem phaseIndex_le {y : ℚ} (hy : 0≤y) (hy' : y≤32)
    {n : ℕ} (hn : 1≤n) (hn' : n≤12) :
    |phaseIndex y n| ≤ 20 := by
  have h₀ : 0 ≤ qLog n := by interval_cases n <;> norm_num [qLog]
  have h₁ : qLog n ≤ 5/2 := by interval_cases n <;> norm_num [qLog]
  have hlo := Int.floor_le ((-y*qLog n+qPi)/(2*qPi))
  have hhi := Int.lt_floor_add_one ((-y*qLog n+qPi)/(2*qPi))
  unfold phaseIndex
  apply abs_le.mpr
  constructor
  · have hprod := mul_le_mul hy' h₁ h₀ (by norm_num : (0:ℚ)≤32)
    have hlow : (-20:ℚ) ≤ (((⌊(-y*qLog n+qPi)/(2*qPi)⌋:ℤ):ℚ)) := by
      have h := (lt_div_iff₀ (by norm_num [qPi] : (0:ℚ)<2*qPi)).mpr
        (show (-19:ℚ)*(2*qPi) < -y*qLog n+qPi by norm_num [qPi]; linarith)
      linarith
    exact_mod_cast hlow
  · have hhigh : (((⌊(-y*qLog n+qPi)/(2*qPi)⌋:ℤ):ℚ)) ≤ 20 := by
      have h := (div_le_iff₀ (by norm_num [qPi] : (0:ℚ)<2*qPi)).mpr
        (show -y*qLog n+qPi≤(20:ℚ)*(2*qPi) by norm_num [qPi]; nlinarith)
      exact hlo.trans h
    exact_mod_cast hhigh

private theorem phaseQ_abs_le (y : ℚ) (n : ℕ) : |phaseQ y n| ≤ 4 := by
  have hlo := Int.floor_le ((-y*qLog n+qPi)/(2*qPi))
  have hhi := Int.lt_floor_add_one ((-y*qLog n+qPi)/(2*qPi))
  apply abs_le.mpr
  unfold phaseQ phaseIndex
  have h₀ := (le_div_iff₀ (by norm_num [qPi] : (0:ℚ)<2*qPi)).mp hlo
  have h₁ := (div_lt_iff₀ (by norm_num [qPi] : (0:ℚ)<2*qPi)).mp hhi
  norm_num [qPi] at *
  constructor <;> linarith

private abbrev QPlane := ℚ × ℚ
private def qval (z : QPlane) : ℂ := ((z.1 : ℚ) : ℂ) + I*((z.2:ℚ):ℂ)
private def qscale (a : ℚ) (z : QPlane) : QPlane := (a*z.1,a*z.2)
private def qmul (z w : QPlane) : QPlane :=
  (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1)
private def qNormSq (z : QPlane) : ℚ := z.1^2+z.2^2

private lemma qval_add (z w : QPlane) : qval (z+w) = qval z+qval w := by
  cases z; cases w; simp [qval]; push_cast; ring

private lemma qval_scale (a : ℚ) (z : QPlane) : qval (qscale a z) = (a:ℂ)*qval z := by
  simp [qval,qscale]; push_cast; ring

private lemma qval_mul (z w : QPlane) : qval (qmul z w) = qval z*qval w := by
  simp [qval,qmul]; push_cast; linear_combination (z.2:ℂ)*(w.2:ℂ)*I_sq

private lemma qval_sum {ι : Type*} (S : Finset ι) (f : ι→QPlane) :
    qval (∑ i∈S, f i) = ∑ i∈S, qval (f i) := by
  induction S using Finset.cons_induction with
  | empty => simp [qval]
  | cons i S hi ih => rw [Finset.sum_cons,Finset.sum_cons,qval_add,ih]

private lemma qval_normSq (z : QPlane) : ‖qval z‖^2 = (qNormSq z : ℝ) := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [qNormSq,qval,Complex.normSq_apply,pow_two]

private def qCos (x : ℚ) : ℚ :=
  ∑ j∈Finset.range 12, (-1:ℚ)^j*x^(2*j)/((2*j).factorial : ℚ)

private def qSin (x : ℚ) : ℚ :=
  ∑ j∈Finset.range 12, (-1:ℚ)^j*x^(2*j+1)/((2*j+1).factorial : ℚ)

private def qExpPhase (y : ℚ) (n : ℕ) : QPlane :=
  (qCos (phaseQ y n),qSin (phaseQ y n))

private theorem qval_cos_sin_poly (x : ℚ) :
    qval (qCos x,qSin x) = ∑ j∈Finset.range 24, (I*(x:ℂ))^j/(j.factorial : ℂ) := by
  unfold qval qCos qSin
  push_cast
  have h (n : ℕ) :
      (∑ j∈Finset.range n, (-1:ℂ)^j*(x:ℂ)^(2*j)/((2*j).factorial:ℂ)) +
      I*(∑ j∈Finset.range n, (-1:ℂ)^j*(x:ℂ)^(2*j+1)/((2*j+1).factorial:ℂ)) =
        ∑ j∈Finset.range (2*n), (I*(x:ℂ))^j/(j.factorial:ℂ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ,show 2*(n+1)=2*n+1+1 by omega,
        Finset.sum_range_succ,Finset.sum_range_succ]
      rw [show (I*(x:ℂ))^(2*n) = (-1:ℂ)^n*(x:ℂ)^(2*n) by rw [mul_pow,pow_mul I 2 n,I_sq],
        show (I*(x:ℂ))^(2*n+1) = I*((-1:ℂ)^n*(x:ℂ)^(2*n+1)) by
          rw [pow_succ,mul_pow,pow_mul I 2 n,I_sq,pow_succ (x:ℂ)]; ring]
      linear_combination ih
  simpa using h 12

private theorem exp_I_lipschitz (x y : ℝ) :
    ‖Complex.exp (I*(x:ℂ))-Complex.exp (I*(y:ℂ))‖ ≤ |x-y| := by
  have h : Complex.exp (I*(x:ℂ))-Complex.exp (I*(y:ℂ)) =
      Complex.exp (I*(y:ℂ))*(Complex.exp (I*((x-y:ℝ):ℂ))-1) := by
    rw [mul_sub,← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
    · ring
  rw [h,norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul]
  exact Complex.norm_exp_I_mul_ofReal_sub_one_le

private theorem qExpPhase_error {y : ℚ} (hy : 0≤y) (hy' : y≤32)
    {n : ℕ} (hn : 1≤n) (hn' : n≤12) :
    ‖Complex.exp (I*(-(y:ℝ)*Real.log (n:ℝ):ℝ)) - qval (qExpPhase y n)‖ ≤
      1/10000 := by
  let k := phaseIndex y n
  let p := phaseQ y n
  have hk := phaseIndex_le hy hy' hn hn'
  have hp := phaseQ_abs_le y n
  have hphase : |(-(y:ℝ)*Real.log (n:ℝ) - (k:ℝ)*(2*Real.pi))-(p:ℝ)| ≤ 1/20000 := by
    have hl := qLog_error hn hn'
    have hπ := qPi_error
    have hyR : |(y:ℝ)| ≤ 32 := by rw [abs_of_nonneg (by exact_mod_cast hy)]; exact_mod_cast hy'
    have hkR : |(k:ℝ)| ≤ 20 := by exact_mod_cast hk
    have he : -(y:ℝ)*Real.log (n:ℝ)-(k:ℝ)*(2*Real.pi)-(p:ℝ) =
      -(y:ℝ)*(Real.log (n:ℝ)-(qLog n:ℝ)) - 2*(k:ℝ)*(Real.pi-(qPi:ℝ)) := by
      dsimp [p,phaseQ,k]; push_cast; ring
    rw [he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_nonneg (by norm_num:(0:ℝ)≤2)]
    have h1 := mul_le_mul hyR hl (abs_nonneg _) (by norm_num)
    have h2 := mul_le_mul hkR hπ (abs_nonneg _) (by norm_num)
    nlinarith
  have hperiod : Complex.exp (I*(-(y:ℝ)*Real.log (n:ℝ):ℝ)) =
      Complex.exp (I*((-(y:ℝ)*Real.log (n:ℝ)-(k:ℝ)*(2*Real.pi):ℝ):ℂ)) := by
    have h := Complex.exp_int_mul_two_pi_mul_I k
    rw [show I*(-(y:ℝ)*Real.log (n:ℝ):ℝ) =
      I*((-(y:ℝ)*Real.log (n:ℝ)-(k:ℝ)*(2*Real.pi):ℝ):ℂ) +
        (k:ℂ)*(2*(Real.pi:ℂ)*I) by push_cast; ring,
      Complex.exp_add,h,mul_one]
  rw [hperiod]
  have happrox := Complex.exp_bound' (x := I*(p:ℂ)) (n := 24) (by
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_ratCast]
    have hpr : (|p| : ℝ) ≤ 4 := by exact_mod_cast hp
    norm_num
    linarith)
  rw [show qval (qExpPhase y n) = ∑ j∈Finset.range 24, (I*(p:ℂ))^j/(j.factorial:ℂ) by
    exact qval_cos_sin_poly p]
  have hpr : ‖I*(p:ℂ)‖≤4 := by
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_ratCast]
    exact_mod_cast hp
  have happrox' : ‖Complex.exp (I*(p:ℂ)) -
      ∑ j∈Finset.range 24, (I*(p:ℂ))^j/(j.factorial:ℂ)‖ ≤ 1/1000000 := by
    refine happrox.trans ?_
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hpr 24
    norm_num at *
    linarith
  exact (norm_sub_le _ _ _).trans ((add_le_add ((exp_I_lipschitz _ _).trans hphase) happrox').trans
    (by norm_num))

end

end TruthMines.Results.BeyondEndoscopySymPower
