module

public import TruthMines.RegulatorFields.CofactorChart
public import TruthMines.RegulatorFields.FirstOrder
import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# First variations of a cofactor

At a point where the translation columns vanish and the matrix becomes
an invertible N, multiply Cramer's numerators by N. Their first variations
are the variations of the original translations times det N. A common
rescaling then adjusts the first variation of the base determinant freely.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open Matrix Polynomial

variable {I U ι k A B : Type*} [Fintype I] [DecidableEq I]
  [Field k] [CommRing A] [CommRing B]

/-- The base determinant and fixed linear combinations of its single-column
increments. The enumeration records a choice of scalar translation entries. -/
def variations (N M : Matrix I I A) (b : U → I → A) (s : ι → U × I) : Option ι → A
  | none => M.det
  | some j => (N *ᵥ M.cramer (b (s j).1)) (s j).2

lemma map_variation (φ : A →+* B) (N M : Matrix I I A) (b : I → A) (i : I) :
    φ ((N *ᵥ M.cramer b) i) =
      (φ.mapMatrix N *ᵥ (φ.mapMatrix M).cramer (φ ∘ b)) i := by
  have hc : φ ∘ M.cramer b = (φ.mapMatrix M).cramer (φ ∘ b) := by
    funext j
    rw [Function.comp_apply, cramer_apply, φ.map_det, cramer_apply]
    change ((M.updateCol j b).map φ).det = ((M.map φ).updateCol j _).det
    rw [map_updateCol]
  rw [φ.map_mulVec, hc]
  rfl

theorem map_variations (φ : A →+* B) (N M : Matrix I I A) (b : U → I → A)
    (s : ι → U × I) :
    φ ∘ variations N M b s =
      variations (φ.mapMatrix N) (φ.mapMatrix M) (fun u => φ ∘ b u) s := by
  funext i
  cases i with
  | none => exact φ.map_det _
  | some j => exact map_variation φ _ _ _ _

private def stretch (a : k) := 1 + C a * X

private lemma stretch_pow (a : k) (n : ℕ) :
    ((stretch a) ^ n).coeff 0 = 1 ∧ ((stretch a) ^ n).coeff 1 = n * a := by
  induction n with
  | zero => simp [coeff_one]
  | succ n ih =>
    rw [pow_succ, mul_coeff_zero, mul_coeff_one, ih.1, ih.2]
    simp [stretch, coeff_one, add_mul, add_comm]

private lemma stretch_zero (a : k) (H : Matrix I I k[X]) :
    (evalRingHom 0).mapMatrix (stretch a • H) = (evalRingHom 0).mapMatrix H := by
  ext i j
  change eval 0 (stretch a * H i j) = eval 0 (H i j)
  simp [stretch]

private lemma stretch_det [CharZero k] [Nonempty I] (N : Matrix I I k) (hN : N.det ≠ 0)
    (H : Matrix I I k[X]) (hH : (evalRingHom 0).mapMatrix H = N) (y : k) :
    ∃ a : k, ((stretch a • H).det).coeff 0 = N.det ∧
      ((stretch a • H).det).coeff 1 = y := by
  have h0 : H.det.coeff 0 = N.det := by
    rw [coeff_zero_eq_eval_zero, ← coe_evalRingHom, RingHom.map_det, hH]
  let d : k := Fintype.card I
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let a := (y - H.det.coeff 1) / (d * N.det)
  refine ⟨a, ?_⟩
  rw [det_smul, mul_coeff_zero, mul_coeff_one, (stretch_pow _ _).1,
    (stretch_pow _ _).2, h0, one_mul, one_mul]
  refine ⟨rfl, ?_⟩
  have ha : a * (d * N.det) = y - H.det.coeff 1 := div_mul_cancel₀ _ (mul_ne_zero hd hN)
  change _ + _ = _
  unfold d at ha
  linear_combination ha

private lemma variation_velocity (N : Matrix I I k) (M : Matrix I I k[X])
    (hM : (evalRingHom 0).mapMatrix M = N) (v : I → k[X]) (i : I) :
    let z := ((C : k →+* k[X]).mapMatrix N *ᵥ M.cramer ((X : k[X]) • v)) i
    z.coeff 0 = 0 ∧ z.coeff 1 = N.det * eval 0 (v i) := by
  have hN : (evalRingHom 0).mapMatrix (C.mapMatrix N) = N := by
    ext j l
    exact eval_C
  dsimp only
  rw [map_smul, mulVec_smul, Pi.smul_apply, smul_eq_mul, coeff_X_mul_zero,
    show (1 : ℕ) = 0+1 from rfl, coeff_X_mul, coeff_zero_eq_eval_zero,
    ← coe_evalRingHom, map_variation, hM, hN, mulVec_cramer]
  exact ⟨rfl,rfl⟩

/-- A criterion for recovering one algebraically independent number per
selected entry, in addition to the base determinant. -/
theorem variations_independent [Algebra k A] [CharZero k] [Nonempty I]
    (N : Matrix I I k) (M : Matrix I I A) (b : U → I → A)
    (s : ι → U × I) (hN : N.det ≠ 0)
    (paths : ∀ w : ι → k, ∃ H : Matrix I I k[X],
      (evalRingHom 0).mapMatrix H = N ∧
      ∀ a : k, ∃ φ : A →ₐ[k] k[X], φ.mapMatrix M = (1 + C a * X) • H ∧
        ∀ j, ∃ v : I → k[X], φ ∘ b (s j).1 = (X : k[X]) • v ∧ eval 0 (v (s j).2) = w j) :
    AlgebraicIndependent k (variations ((algebraMap k A).mapMatrix N) M b s) := by
  have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  apply independent_of_paths _ (fun j => j.elim N.det fun _ => 0)
  intro y
  obtain ⟨H,hH,hpath⟩ := paths fun j => y (some j) / N.det
  obtain ⟨a,ha,ha'⟩ := stretch_det N hN H hH (y none)
  obtain ⟨φ,hφ,hb⟩ := hpath a
  change φ.toRingHom.mapMatrix M = stretch a • H at hφ
  refine ⟨φ, fun j => ?_⟩
  cases j with
  | none =>
    rw [variations, φ.map_det]
    change ((φ.toRingHom.mapMatrix M).det).coeff _ = _ ∧
      ((φ.toRingHom.mapMatrix M).det).coeff _ = _
    rw [hφ]
    exact ⟨ha, ha'⟩
  | some j =>
    have hc : φ.toRingHom.mapMatrix ((algebraMap k A).mapMatrix N) = C.mapMatrix N := by
      refine Matrix.ext fun i l => ?_
      exact φ.commutes (N i l)
    obtain ⟨v,hv,hw⟩ := hb j
    change φ.toRingHom ∘ b (s j).1 = (X : k[X]) • v at hv
    let B := (algebraMap k A).mapMatrix N
    change (φ.toRingHom ((B *ᵥ M.cramer _) _)).coeff _ = _ ∧
      (φ.toRingHom ((B *ᵥ M.cramer _) _)).coeff _ = _
    unfold B
    rw [map_variation, hφ, hc, hv]
    have h := variation_velocity N (stretch a • H) ((stretch_zero a H).trans hH) v (s j).2
    simpa only [hw, mul_div_cancel₀ _ hN, Option.elim] using h

end TruthMines.RegulatorFields
