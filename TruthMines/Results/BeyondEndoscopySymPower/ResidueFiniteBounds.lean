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
    |Real.exp x - realExpPoly x| ≤ 2*|x|^24/((24:ℕ).factorial : ℝ) := by
  have h := Complex.exp_bound' (x := (x : ℂ)) (n := 24)
    (by rw [Complex.norm_real]; norm_num; linarith)
  have he : (∑ j ∈ Finset.range 24, (x : ℂ)^j/(j.factorial : ℂ)) =
      ((realExpPoly x : ℝ) : ℂ) := by
    unfold realExpPoly
    push_cast
    rfl
  rw [he, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real,
    Complex.norm_real] at h
  convert h using 1 <;> simp [Real.norm_eq_abs] <;> ring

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
        2*|(qLog n : ℝ)-1/1000000|^24/((24:ℕ).factorial:ℝ) ≤ (n : ℝ) by linarith
    interval_cases n <;> norm_num [qLog,realExpPoly,Finset.sum_range_succ]
  have hhi : (n : ℝ) ≤ Real.exp ((qLog n : ℝ)+1/1000000) := by
    have h := (abs_le.mp e₂).1
    suffices (n : ℝ) ≤ realExpPoly ((qLog n : ℝ)+1/1000000) -
        2*|(qLog n : ℝ)+1/1000000|^24/((24:ℕ).factorial:ℝ) by linarith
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
  simp [qval,qmul]; push_cast; linear_combination -(z.2:ℂ)*(w.2:ℂ)*I_sq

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
  simpa [Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=x-y))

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
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add ((exp_I_lipschitz _ _).trans hphase) happrox').trans
    (by norm_num))

private def eNative (y : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (I*((-y*Real.log (n:ℝ):ℝ):ℂ))

private def finiteZeta (y : ℝ) : ℂ :=
  (∑ j ∈ Finset.range 11, (1/((j+1:ℕ):ℂ))*eNative y (j+1)) +
    eNative y 12 * (-I/(y:ℂ)+1/24)

private def finiteZetaSlope (y : ℝ) : ℂ :=
  (∑ j ∈ Finset.range 11, (-I*((Real.log (j+1:ℕ):ℝ):ℂ)/((j+1:ℕ):ℂ))*
      eNative y (j+1)) +
    eNative y 12 * ((-(Real.log (12:ℝ):ℂ)/(y:ℂ)) +
      I*(1/(y:ℂ)^2-(Real.log (12:ℝ):ℂ)/24))

private def qZeta (y : ℚ) : QPlane :=
  (∑ j∈Finset.range 11, qscale (1/(j+1:ℕ)) (qExpPhase y (j+1))) +
    qmul (qExpPhase y 12) (1/24,-1/y)

private def qSlope (y : ℚ) : QPlane :=
  (∑ j∈Finset.range 11, qmul (0,-qLog (j+1)/(j+1:ℕ)) (qExpPhase y (j+1))) +
    qmul (qExpPhase y 12) (-qLog 12/y,1/y^2-qLog 12/24)

private theorem qval_Zeta (y : ℚ) :
    qval (qZeta y) =
      (∑ j∈Finset.range 11, (1/((j+1:ℕ):ℂ))*qval (qExpPhase y (j+1))) +
        qval (qExpPhase y 12)*(-I/(y:ℂ)+1/24) := by
  rw [qZeta,qval_add,qval_sum,qval_mul]
  simp_rw [qval_scale]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    push_cast
    rfl
  · congr 1
    unfold qval
    push_cast
    ring

private theorem qval_Slope (y : ℚ) :
    qval (qSlope y) =
      (∑ j∈Finset.range 11, (-I*(qLog (j+1):ℂ)/((j+1:ℕ):ℂ))*
        qval (qExpPhase y (j+1))) +
      qval (qExpPhase y 12)*((-(qLog 12:ℂ)/(y:ℂ))+
        I*(1/(y:ℂ)^2-(qLog 12:ℂ)/24)) := by
  rw [qSlope,qval_add,qval_sum,qval_mul]
  simp_rw [qval_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    congr 1
    unfold qval
    push_cast
    ring
  · congr 1
    unfold qval
    push_cast
    ring

private theorem eNative_norm (y : ℝ) (n : ℕ) : ‖eNative y n‖=1 := by
  exact Complex.norm_exp_I_mul_ofReal _

private theorem qExp_norm_le {y : ℚ} (hy : 0≤y) (hy' : y≤32)
    {n : ℕ} (hn : 1≤n) (hn' : n≤12) : ‖qval (qExpPhase y n)‖ ≤ 1+1/10000 := by
  have h := qExpPhase_error hy hy' hn hn'
  change ‖eNative (y:ℝ) n - qval (qExpPhase y n)‖ ≤ _ at h
  calc
    ‖qval (qExpPhase y n)‖ ≤ ‖qval (qExpPhase y n)-eNative (y:ℝ) n‖+‖eNative (y:ℝ) n‖ := by
      have h := norm_add_le (qval (qExpPhase y n)-eNative (y:ℝ) n) (eNative (y:ℝ) n)
      rwa [sub_add_cancel] at h
    _ ≤ 1+1/10000 := by rw [norm_sub_rev,eNative_norm]; linarith

private theorem log_nat_le_two_half {n : ℕ} (hn : 1≤n) (hn' : n≤12) :
    0≤Real.log (n:ℝ) ∧ Real.log (n:ℝ)≤5/2 := by
  have h := qLog_error hn hn'
  have hu : (qLog n:ℝ)+1/1000000 ≤ 5/2 := by interval_cases n <;> norm_num [qLog]
  refine ⟨Real.log_nonneg (by exact_mod_cast hn),?_⟩
  linarith [(abs_le.mp h).2]

private theorem finiteHarmonic_le :
    (∑ j∈Finset.range 11, 1/((j+1:ℕ):ℝ)) ≤ 4 := by
  norm_num [Finset.sum_range_succ]

private theorem finiteLogSquare_le :
    ∑ j∈Finset.range 11, (Real.log ((j+1:ℕ):ℝ))^2/((j+1:ℕ):ℝ) ≤ 6 := by
  calc
    ∑ j∈Finset.range 11, (Real.log ((j+1:ℕ):ℝ))^2/((j+1:ℕ):ℝ) ≤
        ∑ j∈Finset.range 11, ((qLog (j+1):ℝ)+1/1000000)^2/((j+1:ℕ):ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j+1 ≤ 12 := by have := Finset.mem_range.mp hj; omega
      have hb := qLog_error (by omega : 1≤j+1) hj'
      have hl := (log_nat_le_two_half (by omega : 1≤j+1) hj').1
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ hl (by linarith [(abs_le.mp hb).2]) 2
    _ ≤ 6 := by norm_num [Finset.sum_range_succ,qLog]

private theorem finiteZeta_error {y : ℝ} (hy : 0<y) :
    ‖riemannZeta (1+I*(y:ℂ)) - finiteZeta y‖ ≤
      (y^2+5/2)/(12*12*11) := by
  let s : ℂ := 1+I*(y:ℂ)
  have hs : s.re=1 := by simp [s]
  have hsne : s≠1 := by intro h; have := congrArg Complex.im h; simp [s] at this; linarith
  have hpow (n : ℕ) (hn : 0<n) :
      (((n:ℝ):ℂ)^(-s)) = (1/(n:ℂ))*eNative y n := by
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    rw [show -s = (-1:ℂ)+I*((-y:ℝ):ℂ) by dsimp [s]; push_cast; ring,
      cpow_add _ _ (ofReal_ne_zero.mpr hn'.ne'),Complex.cpow_neg_one,
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr hn'.ne'),← Complex.ofReal_log hn'.le]
    unfold eNative
    rw [show (Real.log (n:ℝ):ℂ)*(I*((-y:ℝ):ℂ)) = I*((-y*Real.log (n:ℝ):ℝ):ℂ) by
      push_cast; ring]
    push_cast
    ring
  have hpow12 : (((12:ℝ):ℂ)^(1-s)) = eNative y 12 := by
    rw [show 1-s = I*((-y:ℝ):ℂ) by dsimp [s]; push_cast; ring,
      cpow_def_of_ne_zero (by norm_num),← Complex.ofReal_log (by norm_num : (0:ℝ)≤12)]
    unfold eNative
    norm_num
    congr 1
    ring
  have h := riemannZeta_eq_trapezoid_cutoff 12 (by omega) (s := s)
    (by rw [hs]; norm_num) hsne
  have he : riemannZeta s - finiteZeta y =
      (s*(s+1)/2)*∑' m : ℕ, trapezoidTerm (m+11) s := by
    rw [h]
    simp only [show (12:ℕ)-1=11 by rfl]
    have hp₁ : (((12:ℕ):ℝ):ℂ)^(1-s) = eNative y 12 := by exact_mod_cast hpow12
    have hp₂ : (((12:ℕ):ℝ):ℂ)^(-s) = (1/(12:ℂ))*eNative y 12 := by exact_mod_cast hpow 12 (by omega)
    rw [show s-1 = I*(y:ℂ) by dsimp [s]; ring,hp₁,hp₂]
    unfold finiteZeta
    have hh : (∑ j∈Finset.range 11, (((j+1:ℝ):ℂ)^(-s))) =
        ∑ j∈Finset.range 11,(1/((j+1:ℕ):ℂ))*eNative y (j+1) := by
      apply Finset.sum_congr rfl
      intro j _
      exact_mod_cast hpow (j+1) (by omega)
    rw [hh]
    have hi : I ≠ 0 := I_ne_zero
    have hyc : (y:ℂ)≠0 := ofReal_ne_zero.mpr hy.ne'
    field_simp [hi,hyc]
    ring_nf
    simp [Complex.I_sq]
  change ‖riemannZeta s - finiteZeta y‖ ≤ _
  rw [he,norm_mul,norm_div,norm_mul]
  have hs₀ : ‖s‖^2=1+y^2 := by rw [← Complex.normSq_eq_norm_sq]; simp [s,Complex.normSq_apply] <;> ring
  have hs₁ : ‖s+1‖^2=4+y^2 := by rw [← Complex.normSq_eq_norm_sq]; simp [s,Complex.normSq_apply] <;> ring
  have hprod : ‖s‖*‖s+1‖ ≤ y^2+5/2 := by nlinarith [sq_nonneg (‖s‖-‖s+1‖)]
  have htail := norm_trapezoid_tail_le (N:=12) (by omega) (s:=s) (by rw [hs]; norm_num)
  rw [hs] at htail
  norm_num [Real.rpow_neg_one] at htail
  norm_num [Complex.norm_ofNat]
  calc ‖s‖*‖s+1‖/2 * ‖∑' m : ℕ,trapezoidTerm (m+11) s‖ ≤
      (y^2+5/2)/2 * (1/(6*12*11)) :=
      mul_le_mul (div_le_div_of_nonneg_right hprod (by norm_num))
        (by norm_num; exact htail) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem norm_product_error (u v a b : ℂ) :
    ‖u*v-a*b‖ ≤ ‖u‖*‖v-b‖+‖u-a‖*‖b‖ := by
  rw [show u*v-a*b = u*(v-b)+(u-a)*b by ring]
  exact (norm_add_le _ _).trans (by rw [norm_mul,norm_mul])

private theorem finiteZeta_approx_error {y : ℚ} (hy : (1/2:ℚ)≤y) (hy' : y≤32) :
    ‖finiteZeta (y:ℝ) - qval (qZeta y)‖ ≤ 1/1000 := by
  have hyR : (1/2:ℝ)≤y := by
    have h : ((1/2:ℚ):ℝ)≤(y:ℝ) := by exact_mod_cast hy
    simpa using h
  have hy0 : (0:ℚ)≤y := by linarith
  rw [qval_Zeta,finiteZeta]
  have hsum : ‖(∑ j∈Finset.range 11,(1/((j+1:ℕ):ℂ))*eNative (y:ℝ) (j+1)) -
      ∑ j∈Finset.range 11,(1/((j+1:ℕ):ℂ))*qval (qExpPhase y (j+1))‖ ≤
        4/10000 := by
    rw [← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      ∑ j∈Finset.range 11,
          ‖(1/((j+1:ℕ):ℂ))*eNative (y:ℝ) (j+1) -
            (1/((j+1:ℕ):ℂ))*qval (qExpPhase y (j+1))‖ ≤
        ∑ j∈Finset.range 11, (1/((j+1:ℕ):ℝ))*(1/10000) := by
        apply Finset.sum_le_sum
        intro j hj
        have h := qExpPhase_error hy0 hy' (n:=j+1) (by omega)
          (by have := Finset.mem_range.mp hj; omega)
        rw [← mul_sub,norm_mul,norm_div,norm_one,Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ _ := by rw [← Finset.sum_mul]; linarith [finiteHarmonic_le]
  have hvertex : ‖eNative (y:ℝ) 12 * (-I/((y:ℝ):ℂ)+1/24) -
      qval (qExpPhase y 12)*(-I/(y:ℂ)+1/24)‖ ≤ (2+1/24)*(1/10000) := by
    rw [← show ((y:ℝ):ℂ)=(y:ℂ) by norm_cast,← sub_mul,norm_mul]
    have h := qExpPhase_error hy0 hy' (n:=12) (by omega) (by omega)
    have hb : ‖-I/((y:ℝ):ℂ)+1/24‖ ≤ (2:ℝ)+1/24 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_div,norm_neg,Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg (by linarith),
        show ‖(1/24:ℂ)‖ = 1/24 by norm_num]
      have h := (div_le_iff₀ (by linarith : (0:ℝ)<y)).mpr (show (1:ℝ)≤2*(y:ℝ) by linarith)
      linarith
    exact (mul_le_mul h hb (norm_nonneg _) (by norm_num)).trans (by ring_nf; norm_num)
  rw [show (∑ j∈Finset.range 11,(1/((j+1:ℕ):ℂ))*eNative (y:ℝ) (j+1)) +
    eNative (y:ℝ) 12*(-I/((y:ℝ):ℂ)+1/24) -
    ((∑ j∈Finset.range 11,(1/((j+1:ℕ):ℂ))*qval (qExpPhase y (j+1))) +
      qval (qExpPhase y 12)*(-I/(y:ℂ)+1/24)) =
    ((∑ j∈Finset.range 11,(1/((j+1:ℕ):ℂ))*eNative (y:ℝ) (j+1)) -
      (∑ j∈Finset.range 11,(1/((j+1:ℕ):ℂ))*qval (qExpPhase y (j+1)))) +
    (eNative (y:ℝ) 12*(-I/((y:ℝ):ℂ)+1/24) -
      qval (qExpPhase y 12)*(-I/(y:ℂ)+1/24)) by ring]
  exact (norm_add_le _ _).trans ((add_le_add hsum hvertex).trans (by norm_num))

private theorem finiteSlope_approx_error {y : ℚ} (hy : (1/2:ℚ)≤y) (hy' : y≤32) :
    ‖finiteZetaSlope (y:ℝ) - qval (qSlope y)‖ ≤ 1/200 := by
  have hy0 : (0:ℚ)≤y := by linarith
  have hyR : (1/2:ℝ)≤y := by
    have h : ((1/2:ℚ):ℝ)≤(y:ℝ) := by exact_mod_cast hy
    simpa using h
  have hy_pos : 0 < (y:ℝ) := by linarith
  have h_inv : 1/(y:ℝ) ≤ 2 := (div_le_iff₀ hy_pos).mpr (by linarith)
  have h_inv_sq : 1/(y:ℝ)^2 ≤ 4 := by
    rw [← one_pow 2,← div_pow]
    have h := pow_le_pow_left₀ (by positivity) h_inv 2
    norm_num at h ⊢
    exact h
  rw [qval_Slope, finiteZetaSlope]
  have hsum : ‖(∑ j∈Finset.range 11, (-I*((Real.log (j+1:ℕ):ℝ):ℂ)/((j+1:ℕ):ℂ))*
      eNative (y:ℝ) (j+1)) -
      ∑ j∈Finset.range 11, (-I*(qLog (j+1):ℂ)/((j+1:ℕ):ℂ))*qval (qExpPhase y (j+1))‖ ≤
        1/800 := by
    rw [← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      ∑ j∈Finset.range 11,
          ‖(-I*((Real.log (j+1:ℕ):ℝ):ℂ)/((j+1:ℕ):ℂ))*eNative (y:ℝ) (j+1) -
            (-I*(qLog (j+1):ℂ)/((j+1:ℕ):ℂ))*qval (qExpPhase y (j+1))‖ ≤
        ∑ j∈Finset.range 11, (5/2/10000+1/1000000*(1+1/10000))/((j+1:ℕ):ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : j+1≤12 := by have := Finset.mem_range.mp hj; omega
        have hL := log_nat_le_two_half (by omega : 1≤j+1) hj'
        have hlog := qLog_error (by omega : 1≤j+1) hj'
        have hE := qExpPhase_error hy0 hy' (by omega : 1≤j+1) hj'
        change ‖eNative (y:ℝ) (j+1) - qval (qExpPhase y (j+1))‖≤_ at hE
        have hQ := qExp_norm_le hy0 hy' (by omega : 1≤j+1) hj'
        have hc : ‖-I*((Real.log (j+1:ℕ):ℝ):ℂ)/((j+1:ℕ):ℂ)‖ ≤
            (5/2:ℝ)/((j+1:ℕ):ℝ) := by
          rw [norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
            Real.norm_of_nonneg hL.1,Complex.norm_natCast]
          exact div_le_div_of_nonneg_right hL.2 (by positivity)
        have hcd : ‖-I*((Real.log (j+1:ℕ):ℝ):ℂ)/((j+1:ℕ):ℂ) -
            (-I*(qLog (j+1):ℂ)/((j+1:ℕ):ℂ))‖ ≤
            (1/1000000:ℝ)/((j+1:ℕ):ℝ) := by
          rw [← sub_div,← mul_sub,← show ((qLog (j+1):ℝ):ℂ) = (qLog (j+1):ℂ) by norm_cast,
            ← Complex.ofReal_sub,norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,
            Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
          exact div_le_div_of_nonneg_right hlog (by positivity)
        refine (norm_product_error _ _ _ _).trans ?_
        have h := add_le_add (mul_le_mul hc hE (norm_nonneg _) (by positivity))
          (mul_le_mul hcd hQ (norm_nonneg _) (by positivity))
        convert h using 1
        ring
      _ ≤ 1/800 := by
        rw [show (∑ j∈Finset.range 11, (5/2/10000+1/1000000*(1+1/10000))/((j+1:ℕ):ℝ)) =
          (5/2/10000+1/1000000*(1+1/10000))*(∑ j∈Finset.range 11,1/((j+1:ℕ):ℝ)) by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring]
        have h := mul_le_mul_of_nonneg_left finiteHarmonic_le
          (by norm_num : (0:ℝ)≤5/2/10000+1/1000000*(1+1/10000))
        linarith
  let C : ℂ := (-(Real.log (12:ℝ):ℂ)/((y:ℝ):ℂ)) +
    I*(1/((y:ℝ):ℂ)^2-(Real.log (12:ℝ):ℂ)/24)
  let Qc : ℂ := (-(qLog 12:ℂ)/(y:ℂ)) + I*(1/(y:ℂ)^2-(qLog 12:ℂ)/24)
  have hL := log_nat_le_two_half (n:=12) (by omega) (by omega)
  have hlog := qLog_error (n:=12) (by omega) (by omega)
  norm_num only [Nat.cast_ofNat] at hL hlog
  have hE := qExpPhase_error hy0 hy' (n:=12) (by omega) (by omega)
  change ‖eNative (y:ℝ) 12 - qval (qExpPhase y 12)‖≤_ at hE
  have hQ := qExp_norm_le hy0 hy' (n:=12) (by omega) (by omega)
  have hny : ‖(y:ℂ)‖=(y:ℝ) := by
    rw [← show ((y:ℝ):ℂ)=(y:ℂ) by norm_cast,Complex.norm_real,Real.norm_of_nonneg hy_pos.le]
  have hC : ‖C‖≤10 := by
    dsimp [C]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg hL.1,
      hny,norm_mul,Complex.norm_I,one_mul]
    refine (add_le_add le_rfl (norm_sub_le _ _)).trans ?_
    rw [norm_div,norm_one,norm_pow,hny,
      norm_div,Complex.norm_real,Real.norm_of_nonneg hL.1,Complex.norm_ofNat]
    have hh := mul_le_mul hL.2 h_inv (by positivity) (by norm_num)
    simp only [div_eq_mul_inv,one_mul] at hh h_inv_sq ⊢
    linarith
  have hCd : ‖C-Qc‖≤3/1000000 := by
    rw [show C-Qc =
      -(((Real.log (12:ℝ)-(qLog 12:ℝ)):ℝ):ℂ)/((y:ℝ):ℂ) -
        I*(((Real.log (12:ℝ)-(qLog 12:ℝ)):ℝ):ℂ)/24 by
          dsimp [C,Qc]; push_cast; ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,
      Real.norm_of_nonneg hy_pos.le,norm_div,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]
    have hh := mul_le_mul hlog h_inv (by positivity) (by norm_num)
    simp only [div_eq_mul_inv,one_mul] at hh ⊢
    linarith
  have hvertex : ‖eNative (y:ℝ) 12*C-qval (qExpPhase y 12)*Qc‖≤1/500 := by
    rw [mul_comm (eNative (y:ℝ) 12),mul_comm (qval (qExpPhase y 12))]
    exact (norm_product_error _ _ _ _).trans
      ((add_le_add (mul_le_mul hC hE (norm_nonneg _) (by norm_num))
        (mul_le_mul hCd hQ (norm_nonneg _) (by norm_num))).trans (by norm_num))
  change ‖(∑ j∈Finset.range 11, (-I*((Real.log (j+1:ℕ):ℝ):ℂ)/((j+1:ℕ):ℂ))*
      eNative (y:ℝ) (j+1)) + eNative (y:ℝ) 12*C -
      ((∑ j∈Finset.range 11, (-I*(qLog (j+1):ℂ)/((j+1:ℕ):ℂ))*
      qval (qExpPhase y (j+1))) + qval (qExpPhase y 12)*Qc)‖ ≤ _
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add hsum hvertex).trans (by norm_num))

private theorem eNative_lipschitz {n : ℕ} (hn : 1≤n) (y c : ℝ) :
    ‖eNative y n - eNative c n‖ ≤ |y-c| * Real.log (n:ℝ) := by
  unfold eNative
  apply (exp_I_lipschitz _ _).trans
  rw [show -y*Real.log (n:ℝ) - -c*Real.log (n:ℝ) = -(y-c)*Real.log (n:ℝ) by ring,
    abs_mul,abs_neg,abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hn))]

private theorem eNative_linear_error {n : ℕ} (hn : 1≤n) (y c : ℝ)
    (h : |y-c| *Real.log (n:ℝ)≤1) :
    ‖eNative y n - eNative c n -
      ((y-c:ℝ):ℂ)*((-I*(Real.log (n:ℝ):ℂ))*eNative c n)‖ ≤
      (y-c)^2*(Real.log (n:ℝ))^2 := by
  let z : ℂ := I*((-(y-c)*Real.log (n:ℝ):ℝ):ℂ)
  have hz : ‖z‖ = |y-c| *Real.log (n:ℝ) := by
    dsimp [z]; rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_mul,abs_neg,abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hn))]
  have he : eNative y n = eNative c n * Complex.exp z := by
    unfold eNative z
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he,show eNative c n * Complex.exp z - eNative c n -
      ((y-c:ℝ):ℂ)*((-I*(Real.log (n:ℝ):ℂ))*eNative c n) =
        eNative c n*(Complex.exp z-1-z) by dsimp [z]; push_cast; ring,
    norm_mul,eNative_norm,one_mul]
  have h' := Complex.norm_exp_sub_one_sub_id_le (show ‖z‖≤1 by rwa [hz])
  rw [hz,mul_pow,sq_abs] at h'
  exact h'

private def poleFactor (y : ℝ) : ℂ := -I/(y:ℂ)+1/24
private def poleSlope (y : ℝ) : ℂ := I/(y:ℂ)^2

private theorem poleFactor_norm_le {a y : ℝ} (ha : 0<a) (hy : a≤y) :
    ‖poleFactor y‖ ≤ 1/a+1/24 := by
  unfold poleFactor
  refine (norm_add_le _ _).trans ?_
  rw [norm_div,norm_neg,Complex.norm_I,Complex.norm_real,
    Real.norm_of_nonneg (ha.trans_le hy).le,show ‖(1/24:ℂ)‖=1/24 by norm_num]
  exact add_le_add (one_div_le_one_div_of_le ha hy) le_rfl

private theorem poleFactor_lipschitz {a y c : ℝ} (ha : 0<a) (hy : a≤y) (hc : a≤c) :
    ‖poleFactor y - poleFactor c‖ ≤ |y-c|/a^2 := by
  have hy0 := ha.trans_le hy
  have hc0 := ha.trans_le hc
  have he : poleFactor y-poleFactor c = I*((y-c:ℝ):ℂ)/((y:ℂ)*(c:ℂ)) := by
    unfold poleFactor
    push_cast
    field_simp [ofReal_ne_zero.mpr hy0.ne',ofReal_ne_zero.mpr hc0.ne']
    ring
  rw [he,norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hy0.le,
    Real.norm_of_nonneg hc0.le]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    (by rw [pow_two]; exact mul_le_mul hy hc ha.le hy0.le)

private theorem poleFactor_linear_error {a y c : ℝ} (ha : 0<a) (hy : a≤y) (hc : a≤c) :
    ‖poleFactor y-poleFactor c-((y-c:ℝ):ℂ)*poleSlope c‖ ≤ (y-c)^2/a^3 := by
  have hy0 := ha.trans_le hy
  have hc0 := ha.trans_le hc
  have he : poleFactor y-poleFactor c-((y-c:ℝ):ℂ)*poleSlope c =
      -I*((((y-c)^2):ℝ):ℂ)/((y:ℂ)*(c:ℂ)^2) := by
    unfold poleFactor poleSlope
    push_cast
    field_simp [ofReal_ne_zero.mpr hy0.ne',ofReal_ne_zero.mpr hc0.ne']
    ring
  rw [he,norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _),norm_mul,norm_pow,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg hy0.le,Real.norm_of_nonneg hc0.le]
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  rw [pow_succ]
  exact mul_le_mul (pow_le_pow_left₀ ha.le hc 2) hy ha.le (by positivity) |>.trans_eq (by ring)

private def remainderCoeff (a : ℝ) : ℝ :=
  6+(25/4)*(1/a+1/24)+(5/2)/a^2+1/a^3

private theorem finiteZeta_taylor {a y c : ℝ} (ha : 0<a) (hy : a≤y) (hc : a≤c)
    (hsmall : |y-c|≤1/5) :
    ‖finiteZeta y-finiteZeta c-((y-c:ℝ):ℂ)*finiteZetaSlope c‖ ≤
      (y-c)^2*remainderCoeff a := by
  let δ := y-c
  let L := Real.log (12:ℝ)
  let E := eNative c 12
  let Ed := -I*(L:ℂ)*E
  have hL0 := log_nat_le_two_half (n:=12) (by omega) (by omega)
  have hL : 0≤L ∧ L≤5/2 := by simpa [L] using hL0
  have hD : |δ| * L≤1 := by
    have h := mul_le_mul hsmall hL.2 hL.1 (by norm_num)
    change |δ| * L≤(1/5:ℝ)*(5/2) at h
    linarith
  have hsum :
      ‖(∑ j∈Finset.range 11,(1/((j+1:ℕ):ℂ))*eNative y (j+1)) -
        (∑ j∈Finset.range 11,(1/((j+1:ℕ):ℂ))*eNative c (j+1)) -
          (δ:ℂ)*(∑ j∈Finset.range 11,
            (-I*((Real.log (j+1:ℕ):ℝ):ℂ)/((j+1:ℕ):ℂ))*eNative c (j+1))‖≤
        δ^2*6 := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ j∈Finset.range 11,
        ‖(1/((j+1:ℕ):ℂ))*eNative y (j+1) -
          (1/((j+1:ℕ):ℂ))*eNative c (j+1) -
            (δ:ℂ)*((-I*((Real.log (j+1:ℕ):ℝ):ℂ)/((j+1:ℕ):ℂ))*eNative c (j+1))‖ ≤
          ∑ j∈Finset.range 11,
            δ^2*((Real.log ((j+1:ℕ):ℝ))^2/((j+1:ℕ):ℝ)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : j+1≤12 := by have := Finset.mem_range.mp hj; omega
        have hlog := log_nat_le_two_half (by omega : 1≤j+1) hj'
        have hsm : |y-c| * Real.log ((j+1:ℕ):ℝ)≤1 := by
          have h := mul_le_mul hsmall hlog.2 hlog.1 (by norm_num)
          linarith
        have hb := eNative_linear_error (by omega : 1≤j+1) y c hsm
        rw [show (1/((j+1:ℕ):ℂ))*eNative y (j+1) -
            (1/((j+1:ℕ):ℂ))*eNative c (j+1) -
              (δ:ℂ)*((-I*((Real.log (j+1:ℕ):ℝ):ℂ)/((j+1:ℕ):ℂ))*eNative c (j+1)) =
            (1/((j+1:ℕ):ℂ))*(eNative y (j+1)-eNative c (j+1) -
              (δ:ℂ)*((-I*((Real.log (j+1:ℕ):ℝ):ℂ))*eNative c (j+1))) by ring,
          norm_mul,norm_div,norm_one,Complex.norm_natCast]
        have h := mul_le_mul_of_nonneg_left hb (by positivity : 0≤1/((j+1:ℕ):ℝ))
        convert h using 1
        ring
      _ ≤ δ^2*6 := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left finiteLogSquare_le (sq_nonneg _)
  have hvertex :
      ‖eNative y 12*poleFactor y - E*poleFactor c -
          (δ:ℂ)*(Ed*poleFactor c+E*poleSlope c)‖ ≤
        δ^2*((25/4)*(1/a+1/24)+(5/2)/a^2+1/a^3) := by
    have hId : eNative y 12*poleFactor y-E*poleFactor c-
        (δ:ℂ)*(Ed*poleFactor c+E*poleSlope c)=
      (eNative y 12-E-(δ:ℂ)*Ed)*poleFactor c+
      E*(poleFactor y-poleFactor c-(δ:ℂ)*poleSlope c)+
      (eNative y 12-E)*(poleFactor y-poleFactor c) := by ring
    rw [hId]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    rw [norm_mul,norm_mul,norm_mul,show ‖E‖=1 by exact eNative_norm c 12,one_mul]
    have hE := eNative_linear_error (n:=12) (by omega) y c (by simpa [δ,L] using hD)
    change ‖eNative y 12-E-(δ:ℂ)*Ed‖≤δ^2*L^2 at hE
    have hE' := eNative_lipschitz (n:=12) (by omega) y c
    change ‖eNative y 12-E‖≤|δ| * L at hE'
    have hP := poleFactor_norm_le ha hc
    have hP' := poleFactor_lipschitz ha hy hc
    change ‖poleFactor y-poleFactor c‖≤ |δ| / a^2 at hP'
    have hP'' := poleFactor_linear_error ha hy hc
    change ‖poleFactor y-poleFactor c-(δ:ℂ)*poleSlope c‖≤δ^2/a^3 at hP''
    have hLsq : L^2≤25/4 := by nlinarith [mul_nonneg hL.1 (sub_nonneg.mpr hL.2)]
    have h₁ := mul_le_mul (hE.trans (mul_le_mul_of_nonneg_left hLsq (sq_nonneg δ))) hP
      (norm_nonneg _) (by positivity)
    have h₂ := mul_le_mul (hE'.trans (mul_le_mul_of_nonneg_left hL.2 (abs_nonneg δ))) hP'
      (norm_nonneg _) (by positivity)
    have h₃ := add_le_add (add_le_add h₁ hP'') h₂
    refine h₃.trans_eq ?_
    rw [show (|δ| * (5/2))* (|δ| / a^2)=δ^2*((5/2)/a^2) by
      rw [div_eq_mul_inv,show |δ| * (5/2)*(|δ| *  (a^2)⁻¹)=|δ| ^ 2*((5/2)*(a^2)⁻¹) by ring,sq_abs]]
    ring
  have hEq : Ed*poleFactor c+E*poleSlope c =
      eNative c 12*((-(Real.log (12:ℝ):ℂ)/(c:ℂ))+I*(1/(c:ℂ)^2-(Real.log (12:ℝ):ℂ)/24)) := by
    dsimp [Ed,E,L,poleFactor,poleSlope]
    ring_nf
    simp [Complex.I_sq]
    ring
  unfold finiteZeta finiteZetaSlope
  change ‖(∑ j∈Finset.range 11,(1/((j+1:ℕ):ℂ))*eNative y (j+1)) +
      eNative y 12*poleFactor y -
      ((∑ j∈Finset.range 11,(1/((j+1:ℕ):ℂ))*eNative c (j+1))+E*poleFactor c) -
      (δ:ℂ)*((∑ j∈Finset.range 11,
        (-I*((Real.log (j+1:ℕ):ℝ):ℂ)/((j+1:ℕ):ℂ))*eNative c (j+1))+
          eNative c 12*((-(Real.log (12:ℝ):ℂ)/(c:ℂ))+I*(1/(c:ℂ)^2-(Real.log (12:ℝ):ℂ)/24)))‖ ≤ _
  rw [← hEq]
  rw [mul_add, add_sub_add_comm, add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add hsum hvertex).trans_eq (by unfold remainderCoeff; ring))

private def intervalError (a b d : ℚ) : ℚ :=
  let h := (b-a)/2
  1/1000+(d+1/200)*h+
    (6+(25/4)*(1/a+1/24)+(5/2)/a^2+1/a^3)*h^2+
    (b^2+5/2)/(12*12*11)

private theorem intervalZeta_distance {a b d : ℚ} (ha : 1/2≤a) (hab : a≤b)
    (hb : b≤32) (hh : (b-a)/2≤1/5) (hd : 0≤d)
    (hslope : qNormSq (qSlope ((a+b)/2))≤d^2)
    {y : ℝ} (hy : (a:ℝ)≤y) (hy' : y≤(b:ℝ)) :
    ‖riemannZeta (1+I*(y:ℂ))-qval (qZeta ((a+b)/2))‖≤(intervalError a b d:ℝ) := by
  let c : ℚ := (a+b)/2
  let h : ℚ := (b-a)/2
  have hc : 1/2≤c := by dsimp [c]; linarith
  have hc' : c≤32 := by dsimp [c]; linarith
  have hR : |y-(c:ℝ)| ≤ (h:ℝ) := by
    apply abs_le.mpr
    dsimp [c,h]
    push_cast
    constructor <;> linarith
  have haR : (1/2:ℝ)≤a := by
    have h : ((1/2:ℚ):ℝ)≤(a:ℝ) := by exact_mod_cast ha
    simpa using h
  have habR : (a:ℝ)≤b := by exact_mod_cast hab
  have hsmall : |y-(c:ℝ)|≤1/5 := hR.trans (by
    have hh' : (h:ℝ)≤((1/5:ℚ):ℝ) := by exact_mod_cast hh
    simpa using hh')
  have hcR : (a:ℝ)≤c := by dsimp [c]; push_cast; linarith
  have hpos : 0<(a:ℝ) := by linarith
  have ht := finiteZeta_taylor hpos hy hcR hsmall
  have hz := finiteZeta_approx_error hc hc'
  have hs := finiteSlope_approx_error hc hc'
  have hdR : 0≤(d:ℝ) := by exact_mod_cast hd
  have hnorm : ‖qval (qSlope c)‖≤(d:ℝ) := by
    apply (sq_le_sq₀ (norm_nonneg _) hdR).mp
    rw [qval_normSq]
    exact_mod_cast hslope
  have hs' : ‖finiteZetaSlope (c:ℝ)‖≤(d:ℝ)+1/200 := by
    have h := norm_add_le (finiteZetaSlope (c:ℝ)-qval (qSlope c)) (qval (qSlope c))
    rw [sub_add_cancel] at h
    linarith
  have hf : ‖finiteZeta y-qval (qZeta c)‖≤
      1/1000+((d:ℝ)+1/200)*(h:ℝ)+remainderCoeff (a:ℝ)*(h:ℝ)^2 := by
    have he : finiteZeta y-qval (qZeta c)=
        (finiteZeta y-finiteZeta (c:ℝ)-((y-(c:ℝ):ℝ):ℂ)*finiteZetaSlope (c:ℝ))+
          ((y-(c:ℝ):ℝ):ℂ)*finiteZetaSlope (c:ℝ)+
          (finiteZeta (c:ℝ)-qval (qZeta c)) := by ring
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hsq : (y-(c:ℝ))^2≤(h:ℝ)^2 := by
      rw [← sq_abs (y-(c:ℝ))]
      exact pow_le_pow_left₀ (abs_nonneg _) hR 2
    have hm : 0≤remainderCoeff (a:ℝ) := by unfold remainderCoeff; positivity
    have h₁ := mul_le_mul_of_nonneg_right hsq hm
    have h₂ := mul_le_mul hR hs' (norm_nonneg _) (by positivity : 0≤(h:ℝ))
    linarith
  have he := finiteZeta_error (hpos.trans_le hy)
  have hbnd : (y^2+5/2)/(12*12*11)≤((b:ℝ)^2+5/2)/(12*12*11) := by
    have hs := pow_le_pow_left₀ (hpos.trans_le hy).le hy' 2
    linarith
  refine (norm_sub_le_norm_sub_add_norm_sub _ (finiteZeta y) _).trans ?_
  have hsum := add_le_add (he.trans hbnd) hf
  refine hsum.trans_eq ?_
  unfold intervalError remainderCoeff
  push_cast
  dsimp [h]
  push_cast
  ring

end

end TruthMines.Results.BeyondEndoscopySymPower
