module

public import Mathlib.NumberTheory.ModularForms.Cusps
public import Mathlib.Data.ZMod.Units

/-!
# Cusps of the Hecke congruence subgroups

The Γ₀(N)-orbit type is Mathlib's actual cusp-orbit quotient. The
coordinate at a rational cusp is transported from infinity by an integral
special linear matrix.
-/

@[expose] public section

open Matrix Matrix.SpecialLinearGroup ModularGroup CongruenceSubgroup
open scoped MatrixGroups

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

/-- Mathlib's actual orbits of parabolic fixed points for the real image of Γ₀(N). -/
abbrev Gamma0Cusps (N : ℕ) :=
  CuspOrbits (Gamma0 N : Subgroup (GL (Fin 2) ℝ))

/-- The cusp represented by the first column of the integral matrix 'g'. -/
noncomputable def gamma0Cusp (N : ℕ) [NeZero N] (g : SL(2, ℤ)) : Gamma0Cusps N :=
  cosetToCuspOrbit (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) ⟦g⁻¹⟧

/-- The standard labels for Γ₀(N)-cusps: reduced denominator divisor and numerator residue. -/
def Gamma0CuspLabels (N : ℕ) :=
  Σ d : {d : ℕ // d ∈ N.divisors}, (ZMod (Nat.gcd d.val (N / d.val)))ˣ

/-- Target: the classical all-level classification, with the label on each
normalized primitive first column specified. This proposition is not a theorem in the draft. -/
def TargetGamma0CuspClassification (N : ℕ) [NeZero N] : Prop :=
  ∃ e : Gamma0Cusps N ≃ Gamma0CuspLabels N,
    (∀ g : SL(2, ℤ), (e (gamma0Cusp N g)).1.val = Nat.gcd (g 1 0).natAbs N) ∧
    (∀ (g : SL(2, ℤ)) (d : {d : ℕ // d ∈ N.divisors}), g 1 0 = (d.val : ℤ) →
      ∃ u : (ZMod (Nat.gcd d.val (N / d.val)))ˣ,
        e (gamma0Cusp N g) = ⟨d, u⟩ ∧
          (u : ZMod (Nat.gcd d.val (N / d.val))) = (g 0 0 : ℤ))

/-- Lower-left entry of a transport between two integral cusp coordinates. -/
theorem cuspTransport_lowerLeft (g h : SL(2, ℤ)) (t : ℤ) :
    (h * T ^ t * g⁻¹ : SL(2, ℤ)) 1 0 =
      h 1 0 * g 1 1 - g 1 0 * h 1 1 - t * g 1 0 * h 1 0 := by
  simp [coe_mul, coe_T_zpow, coe_inv, Matrix.adjugate_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Lower-left entry of a translation in the coordinate at a single cusp. -/
theorem cuspTranslation_lowerLeft (g : SL(2, ℤ)) (t : ℤ) :
    (g * T ^ t * g⁻¹ : SL(2, ℤ)) 1 0 = -t * (g 1 0)^2 := by
  rw [cuspTransport_lowerLeft]
  ring

/-- Membership in Γ₀(N) of a translation in the actual cusp coordinate. -/
theorem cuspTranslation_mem_iff (N : ℕ) (g : SL(2, ℤ)) (t : ℤ) :
    g * T ^ t * g⁻¹ ∈ Gamma0 N ↔ (N : ℤ) ∣ t * (g 1 0)^2 := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd, cuspTranslation_lowerLeft, neg_mul]
  exact dvd_neg

/-- The exact integral width formula for the cusp represented by a matrix. -/
def gamma0CuspWidth (N : ℕ) (g : SL(2, ℤ)) : ℤ :=
  (N : ℤ) / (Int.gcd (N : ℤ) ((g 1 0)^2) : ℤ)

theorem gamma0CuspWidth_mem_iff (N : ℕ) [NeZero N] (g : SL(2, ℤ)) (t : ℤ) :
    g * T ^ t * g⁻¹ ∈ Gamma0 N ↔ gamma0CuspWidth N g ∣ t := by
  rw [cuspTranslation_mem_iff]
  let a : ℤ := N
  let b : ℤ := (g 1 0)^2
  let d : ℤ := Int.gcd a b
  change a ∣ t * b ↔ a / d ∣ t
  have haze : a ≠ 0 := by
    change (N : ℤ) ≠ 0
    exact_mod_cast (NeZero.ne N)
  have hdNat : 0 < Int.gcd a b := Int.gcd_pos_of_ne_zero_left b haze
  have hd : d ≠ 0 := by
    change (Int.gcd a b : ℤ) ≠ 0
    exact_mod_cast hdNat.ne'
  have hA : (a / d) * d = a := Int.ediv_mul_cancel (Int.gcd_dvd_left a b)
  have hB : (b / d) * d = b := Int.ediv_mul_cancel (Int.gcd_dvd_right a b)
  have hc : Int.gcd (a / d) (b / d) = 1 := Int.gcd_ediv_gcd_ediv_gcd hdNat
  constructor
  · rintro ⟨k, hk⟩
    apply Int.dvd_of_dvd_mul_left_of_gcd_one _ hc
    refine ⟨k, mul_right_cancel₀ hd ?_⟩
    calc
      (t * (b / d)) * d = t * ((b / d) * d) := by ring
      _ = t * b := congrArg (t * ·) hB
      _ = a * k := hk
      _ = ((a / d) * d) * k := congrArg (· * k) hA.symm
      _ = ((a / d) * k) * d := by ring
  · rintro ⟨k, hk⟩
    refine ⟨k * (b / d), ?_⟩
    calc
      t * b = ((a / d) * k) * b := congrArg (· * b) hk
      _ = ((a / d) * k) * ((b / d) * d) := congrArg (((a / d) * k) * ·) hB.symm
      _ = ((a / d) * d) * (k * (b / d)) := by ring
      _ = a * (k * (b / d)) := congrArg (· * (k * (b / d))) hA

theorem gamma0CuspWidth_pos (N : ℕ) [NeZero N] (g : SL(2, ℤ)) :
    0 < gamma0CuspWidth N g := by
  let a : ℤ := N
  let b : ℤ := (g 1 0)^2
  let d : ℤ := Int.gcd a b
  change 0 < a / d
  have ha : 0 < a := by
    change 0 < (N : ℤ)
    exact_mod_cast (NeZero.pos N)
  have hd : 0 ≤ d := by
    change 0 ≤ (Int.gcd a b : ℤ)
    exact_mod_cast (Nat.zero_le (Int.gcd a b))
  have hmul : (a / d) * d = a := Int.ediv_mul_cancel (Int.gcd_dvd_left a b)
  exact pos_of_mul_pos_left (hmul.symm ▸ ha) hd

/-- The classical Γ₀(N) cusp-width theorem: the formula is the least positive
integer translation carrying this cusp coordinate back to Γ₀(N). -/
theorem gamma0CuspWidth_isLeast (N : ℕ) [NeZero N] (g : SL(2, ℤ)) :
    IsLeast {t : ℤ | 0 < t ∧ g * T ^ t * g⁻¹ ∈ Gamma0 N} (gamma0CuspWidth N g) := by
  refine ⟨⟨gamma0CuspWidth_pos N g, (gamma0CuspWidth_mem_iff N g _).2 dvd_rfl⟩, ?_⟩
  intro t ht
  exact Int.le_of_dvd ht.1 ((gamma0CuspWidth_mem_iff N g t).1 ht.2)

#print axioms gamma0CuspWidth_isLeast

end TruthMines.Core.NumberTheory.EllipticArithmetic
