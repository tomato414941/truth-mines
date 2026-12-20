module

public import TruthMines.MarcusDeOliveiraOrderFour.Questions
public import TruthMines.MarcusDeOliveiraOrderFour.Flattening
public import TruthMines.MarcusDeOliveiraOrderFour.SpectralRectangles
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Orientation of a projected spectral profile

The signed quadratic moment of the 24 projected vertex heights is insensitive
to the additive support constant. It factors through the two planar circle
determinants. This tests actual eigenvalue data, not arbitrary heights.
-/

@[expose] public section
namespace TruthMines.MarcusDeOliveiraOrderFour
open Matrix
abbrev PermFour := Equiv.Perm (Fin 4)

noncomputable def altValue {K : Type*} [CommRing K] (f : PermFour → K) : K :=
  ∑ σ, ((Equiv.Perm.sign σ : ℤ) : K) * f σ

private theorem alt_add {K : Type*} [CommRing K] (f g : PermFour → K) :
    altValue (fun σ => f σ+g σ)=altValue f+altValue g := by
  simp [altValue, mul_add, Finset.sum_add_distrib]

private theorem alt_scale {K : Type*} [CommRing K] (d : K) (f : PermFour → K) :
    altValue (fun σ => d*f σ)=d*altValue f := by
  simp [altValue, Finset.mul_sum, mul_left_comm]

private theorem alt_re (f : PermFour → ℂ) :
    altValue (fun σ => (f σ).re)=(altValue f).re := by
  simp [altValue, Complex.re_sum, Complex.mul_re]

/-- Any quadratic in the sum of a row and column mark factors through
three columns. This intercepts the constant, linear and square moments. -/
theorem additiveQuadratic_det_zero {K : Type*} [Field K]
    (a b : Fin 4 → K) (x y z : K) :
    (Matrix.of fun j i : Fin 4 => x+y*(a i+b j)+z*(a i+b j)^2).det=0 := by
  classical
  let L : Matrix (Fin 4) (Fin 3) K := Matrix.of fun j => ![1,b j,(b j)^2]
  let R : Matrix (Fin 3) (Fin 4) K := Matrix.of fun k i =>
    ![x+y*a i+z*(a i)^2, y+2*z*a i,z] k
  have fac : (Matrix.of fun j i : Fin 4 => x+y*(a i+b j)+z*(a i+b j)^2) = L*R := by
    ext j i
    simp [L,R,Matrix.mul_apply,Fin.sum_univ_succ]
    ring
  rw [fac]
  by_contra hn
  have h := Matrix.rank_of_det_ne_zero hn
  have hle := (Matrix.rank_mul_le_left L R).trans L.rank_le_card_width
  rw [h] at hle
  norm_num at hle

private theorem vertex_power_alt_zero (a b : Fin 4 → ℂ) (k : Fin 3) :
    altValue (fun σ => (vertex a b σ)^(k:ℕ))=0 := by
  have hf : altValue (fun σ => (vertex a b σ)^(k:ℕ)) =
      (Matrix.of fun j i : Fin 4 => (a i+b j)^(k:ℕ)).det := by
    simp [altValue, Matrix.det_apply', vertex, Finset.prod_pow]
  rw [hf]
  fin_cases k
  · simpa using additiveQuadratic_det_zero a b 1 0 0
  · simpa using additiveQuadratic_det_zero a b 0 1 0
  · simpa using additiveQuadratic_det_zero a b 0 0 1

/-- Row features of the usual real four-point circle/line determinant. -/
def circleFeatures (a : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i => ![1,(a i).re,(a i).im,Complex.normSq (a i)]

private def circleForm : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0,0,0,1],![0,2,0,0],![0,0,2,0],![1,0,0,0]]

private theorem circleForm_det : circleForm.det = -4 := by
  norm_num [circleForm, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Matrix.submatrix_apply, Fin.succAbove]

theorem determinant_normSq_sums (a b : Fin 4 → ℂ) :
    (Matrix.of fun j i : Fin 4 => Complex.normSq (a i+b j)).det =
      -4 * (circleFeatures a).det * (circleFeatures b).det := by
  have hf : (Matrix.of fun j i : Fin 4 => Complex.normSq (a i+b j)) =
      circleFeatures b * circleForm * (circleFeatures a).transpose := by
    ext j i
    simp [circleForm, circleFeatures, Matrix.mul_apply, Fin.sum_univ_succ,
      Complex.normSq_apply]
    ring
  rw [hf, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, circleForm_det]
  ring

/-- The signed quadratic moment has an exact value independent of the
translation of the support. The two circle determinants refer to the actual
quartets in the unrestricted target's sum convention. -/
theorem spectral_signed_square_factor (a b : Fin 4 → ℂ) (η : ℂ) (c : ℝ) :
    altValue (fun σ => (c+(η*vertex a b σ).re)^2) =
      -2 * Complex.normSq η * (circleFeatures a).det * (circleFeatures b).det := by
  let z := fun σ : PermFour => η*vertex a b σ
  have hz : altValue z=0 := by
    change altValue (fun σ => η*vertex a b σ)=0
    rw [alt_scale]
    have h := vertex_power_alt_zero a b 1
    simpa using congrArg (fun v : ℂ => η*v) h
  have hzz : altValue (fun σ => (z σ)^2)=0 := by
    change altValue (fun σ => (η*vertex a b σ)^2)=0
    simp only [mul_pow, alt_scale]
    have h : altValue (fun σ => (vertex a b σ)^2)=0 := by
      simpa using vertex_power_alt_zero a b 2
    rw [h,mul_zero]
  have hone : altValue (fun _ : PermFour => (1:ℝ))=0 := by
    have h := congrArg Complex.re (vertex_power_alt_zero a b 0)
    rw [← alt_re] at h
    simpa using h
  have hnorm : altValue (fun σ => Complex.normSq (z σ)) =
      Complex.normSq η * (Matrix.of fun j i : Fin 4 => Complex.normSq (a i+b j)).det := by
    simp [z, vertex, altValue, Matrix.det_apply', Finset.mul_sum, map_prod, mul_left_comm]
  have term (σ : PermFour) : 2*(c+(z σ).re)^2 =
      2*c^2*1 + 4*c*(z σ).re + ((z σ)^2).re + Complex.normSq (z σ) := by
    simp [Complex.normSq_apply, pow_two, Complex.mul_re]
    ring
  have work : 2*altValue (fun σ => (c+(z σ).re)^2) =
      Complex.normSq η * (Matrix.of fun j i : Fin 4 => Complex.normSq (a i+b j)).det := calc
    _ = altValue (fun σ => 2*(c+(z σ).re)^2) := (alt_scale _ _).symm
    _ = altValue (fun σ => 2*c^2*1 + 4*c*(z σ).re + ((z σ)^2).re + Complex.normSq (z σ)) :=
      congrArg altValue (funext term)
    _ = _ := by
      rw [alt_add,alt_add,alt_add, alt_scale, alt_scale, hone,alt_re,hz,alt_re,hzz,hnorm]
      simp
  rw [determinant_normSq_sums] at work
  change altValue (fun σ => (c+(z σ).re)^2) = _
  linarith only [work]

/-- Unless one quartet has vanishing circle determinant, the signed moment is
nonzero for every support offset and every nonzero projection direction. -/
theorem spectral_signed_square_zero_iff (a b : Fin 4 → ℂ) (η : ℂ) (hη : η≠0) (c : ℝ) :
    altValue (fun σ => (c+(η*vertex a b σ).re)^2)=0 ↔
      (circleFeatures a).det=0 ∨ (circleFeatures b).det=0 := by
  rw [spectral_signed_square_factor]
  simp [mul_eq_zero, (Complex.normSq_pos.mpr hη).ne']

private theorem circleFeatures_injective {a : Fin 4 → ℂ} (h : (circleFeatures a).det≠0) :
    Function.Injective a := by
  intro i j hij
  by_contra hn
  apply h
  apply Matrix.det_zero_of_row_eq hn
  funext t
  simp [circleFeatures,hij]

/-- A nonzero signed height moment rules out four-to-a-line at any nonzero
level, using only the vertex data. No distinctness hypothesis is needed:
the moment forces distinctness on both sides. Negating the second quartet
converts the sum convention to the matching-rectangle difference convention. -/
theorem no_matching_rectangle_of_nonzero_signed_square (a b : Fin 4 → ℂ) (η : ℂ) (c m : ℝ)
    (hD : altValue (fun σ => (c+(η*vertex a b σ).re)^2)≠0) (hm : m≠0)
    (i j k l : Fin 4) (hij : i≠j) (hkl : k≠l) :
    ¬∀ t : Fin 4,
      (η*spectralRectangle (differenceProducts a (fun s => -b s)) i j k l t).re=m := by
  rw [spectral_signed_square_factor] at hD
  have ha : (circleFeatures a).det≠0 := fun h => hD (by rw [h]; ring)
  have hb : (circleFeatures b).det≠0 := fun h => hD (by rw [h]; ring)
  apply matching_no_four_contacts
  · exact (circleFeatures_injective ha).ne (by decide)
  · exact (circleFeatures_injective ha).ne (by decide)
  · simpa using (circleFeatures_injective hb).ne hij
  · simpa using (circleFeatures_injective hb).ne hkl
  · exact hm

end TruthMines.MarcusDeOliveiraOrderFour
