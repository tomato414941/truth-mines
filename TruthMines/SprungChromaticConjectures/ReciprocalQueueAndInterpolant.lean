module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Ring.MinimalAxioms
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Integral Reciprocal Queues, Unique `ℂ_[p]` Signed Interpolants, Sharp Cubic Independence,
  Two-Row Mixed-Sign Determinants, and the Dyadic Hatted Factorization Obstruction

This module establishes the integral Iwasawa-algebra (`ℤ_[p]⟦X⟧`) and `ℂ_[p]` primitive-root
interpolation theory underlying Sprung's Conjectures 6.15 and 7.15 and Adachi's 2-adic
Conjecture 2.21, together with the universal pointwise counterexample/obstruction to the printed
`p = 2` completed (`hatted`) factorization of Sprung (2017):

1. **Existence, Uniqueness, and Sharp Order-Gap `≤ 1` (`SignedReciprocity`)**:
   - `interpolant`: Every queue `P_n ∈ ℤ_[p]⟦X⟧` (`P_{n+2} ≡ a P_{n+1} - Φ_{p^{n+1}}(1+X) P_n`
     modulo `(1+X)^{p^{n+1}} - 1`, `a ∈ p ℤ_[p]`) admits a **unique** pair
     `W = (L^♯, L^♭) ∈ ℤ_[p]⟦X⟧²` interpolating `(P_m(z - 1), 0)` against Sprung's literal ordered
     uncompleted matrix product `Ỹ A_1 ⋯ A_m` at all primitive `p^m`-th roots of unity `z ∈ ℂ_[p]`.
   - `interpolant_nonzero` & `interpolant_sharp`: When `a ≠ 0`, `P` is nonzero at some finite
     level, and `P_m(z - 1) = u(z - 1) P_m(z⁻¹ - 1)` for a multiplier `u ∈ ℤ_[p]⟦X⟧`, both
     `L^♯ ≠ 0` and `L^♭ ≠ 0` with `|ord_X(L^♯) - ord_X(L^♭)| ≤ 1`, and `(1, 0)` is sharp.
   - `interpolant_trace_zero`: At `a = 0`, nonvanishing of one odd and one even level quotient
     implies `L^♯ ≠ 0` and `L^♭ ≠ 0`.
2. **Uniform Cubic Transfer and `GL₂(ℂ_[p])`-Invariant Linear Independence `≤ r + 3`
   (`SignedReciprocity.Cubic`)**:
   - `independent` & `sharp`: For every prime `p`, `0 ≠ a ∈ p ℤ_[p]`, and nonzero reciprocal
     queue, `ord_X(A L^♯ + B L^♭) ≤ r + 3` for all `(A, B) ∈ ℂ_[p]² \ {(0, 0)}`, and `r + 3` is
     sharp by `p`-adic Hensel lifting.
3. **Two-Row Mixed-Sign Determinant Nonvanishing (`SignedReciprocity.TwoRowMixedSign`)**:
   - `interpolant_mixed_sign_det_nonzero`: At `p ∈ {2, 3}` with `0 ≠ a ∈ p ℤ_[p]`, any two nonzero
     reciprocal queues `P_W, P_Z` (even with distinct multipliers `u_W, u_Z`) have
     `W^♯ Z^♭ + W^♭ Z^♯ ≠ 0` with exact order `∈ {r + s, r + s + 1}`, supplying the split-prime
     mixed-sign local determinant required for Adachi's Conjecture 2.21 over `ℚ(√D)` when `a_2 = ±2`.
4. **Universal Pointwise Obstruction to the Printed `p = 2` Hatted Completion
   (`DyadicHattedCompletion`)**:
   - `obstruction`, `boundedObstruction`, `firstLayer`: For every nonzero integral queue at `p = 2`
     with `a = ±2`, the printed hatted product of Sprung (*Algebra & Number Theory* **11**(4), 2017,
     Definition 4.1 & Theorem 2.14(a)) fails pointwise primitive-root interpolation at all but at
     most one level.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.SprungChromaticConjectures

/-! ## Part A: Integral Signed Reciprocity and Unique `ℂ_[p]` Primitive-Root Interpolants -/

namespace SignedReciprocity

open PowerSeries
open scoped PowerSeries.WithPiTopology NNReal

variable {R : Type*} [CommRing R]

def geom (m k : ℕ) : R⟦X⟧ :=
  ∑ i ∈ Finset.range m, (1 + X : R⟦X⟧) ^ (k * i)

lemma geom_zero (m k : ℕ) : constantCoeff (geom (R := R) m k) = m := by
  simp [geom]

lemma geom_one (m k : ℕ) :
    2 * coeff 1 (geom (R := R) m k) = (k : R) * (m : R) * ((m : R) - 1) := by
  unfold geom
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, map_add, mul_add, ih, coeff_one_pow]
    simp [coeff_one, coeff_X]
    ring

def negInv : R⟦X⟧ := -invOfUnit (1 + X) 1

lemma negInv_zero : constantCoeff (negInv (R := R)) = -1 := by
  simp [negInv, constantCoeff_invOfUnit]

lemma changeOfVariable :
    (1 + X : R⟦X⟧) * (1 + X * negInv) = 1 := by
  have e := mul_invOfUnit (1 + X : R⟦X⟧) 1 (by simp)
  unfold negInv
  linear_combination -X * e

def rev : R⟦X⟧ →ₐ[R] R⟦X⟧ :=
  substAlgHom (R := R) (S := R) (a := X * negInv)
    (HasSubst.of_constantCoeff_zero' (by simp))

lemma revX : rev (X : R⟦X⟧) = X * negInv :=
  substAlgHom_X _

lemma revC (b : R) : rev (C b) = C b :=
  AlgHom.commutes _ _

lemma rev_low (f : R⟦X⟧) :
    constantCoeff (rev f) = constantCoeff f ∧ coeff 1 (rev f) = -coeff 1 f := by
  obtain ⟨g, hg⟩ := X_dvd_iff.mpr
    (show constantCoeff (f - C (constantCoeff f)) = 0 by simp)
  have h : f = X * g + C (constantCoeff f) := sub_eq_iff_eq_add.mp hg
  generalize constantCoeff f = b at h
  rw [h, map_add, map_mul, revX, revC]
  have h' : constantCoeff (rev g) = constantCoeff g := by
    obtain ⟨k, hk⟩ := X_dvd_iff.mpr
      (show constantCoeff (g - C (constantCoeff g)) = 0 by simp)
    have hu := sub_eq_iff_eq_add.mp hk
    generalize constantCoeff g = c at hu
    rw [hu, map_add, map_mul, revX, revC]
    simp
  simp [coeff_one_mul, negInv_zero, h']

def base (q a : R) (v : R × R) : R × R := (a * v.1 - q * v.2, v.1)

def Both (d : R) (v : R × R) : Prop := d ∣ v.1 ∧ d ∣ v.2

section DomainRecovery
variable [IsDomain R]

lemma pair_back {q a : R} (hq : q ≠ 0) (ha : q ∣ a) (k : ℕ) (v : R × R)
    (h : Both (q ^ (k + 1)) (base q a (base q a v))) : Both (q ^ k) v := by
  rcases v with ⟨x, y⟩
  simp only [Both, base, pow_succ'] at h
  have hx : q ^ k ∣ x := by
    apply (mul_dvd_mul_iff_left hq).mp
    rw [show q * x = a * (a * x - q * y) - (a * (a * x - q * y) - q * x) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right h.2 a) h.1
  refine ⟨hx, (mul_dvd_mul_iff_left hq).mp ?_⟩
  rw [show q * y = a * x - (a * x - q * y) by ring]
  exact dvd_sub (mul_dvd_mul ha hx) h.2

lemma pair_pull {q a : R} (hq : q ≠ 0) (ha : q ∣ a)
    (v : ℕ → R × R) (hv : ∀ n, v (n + 1) = base q a (v n))
    (k d : ℕ) (h : Both (q ^ (d + k)) (v (2 * k))) : Both (q ^ d) (v 0) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Nat.mul_succ, hv (2 * k + 1), hv (2 * k)] at h
    exact ih (pair_back hq ha (d + k) _ h)

lemma recover {q a : R} (hq : q ≠ 0) (ha : q ∣ a)
    (sep : ∀ y : R, (∀ d : ℕ, q ^ d ∣ y) → y = 0)
    (v : ℕ → R × R) (hv : ∀ n, v (n + 1) = base q a (v n))
    (hd : ∀ n, Both (q ^ n) (v n)) : v 0 = 0 := by
  have he (k : ℕ) : Both (q ^ k) (v 0) := by
    apply pair_pull hq ha v hv k
    simpa [two_mul] using hd (2 * k)
  exact Prod.ext (sep _ fun k ↦ (he k).1) (sep _ fun k ↦ (he k).2)

lemma separated (p : ℕ) [Fact p.Prime] (y : ℤ_[p])
    (hy : ∀ d : ℕ, (p : ℤ_[p]) ^ d ∣ y) : y = 0 := by
  by_contra h
  obtain ⟨z, hz⟩ := hy (y.valuation + 1)
  have hz' : z ≠ 0 := by intro e; rw [e, mul_zero] at hz; contradiction
  have he := congrArg PadicInt.valuation hz
  rw [PadicInt.valuation_p_pow_mul _ _ hz'] at he
  omega

end DomainRecovery

def Reciprocal (p n : ℕ) (u f : R⟦X⟧) : Prop :=
  geom (p ^ n) 1 ∣ f - u * rev f

lemma low {p n : ℕ} {u f : R⟦X⟧} (h : Reciprocal p n u f) :
    (p : R) ^ n ∣ (1 - constantCoeff u) * constantCoeff f ∧
    (p : R) ^ n ∣ 2 * ((1 + constantCoeff u) * coeff 1 f - coeff 1 u * constantCoeff f) := by
  obtain ⟨z, hz⟩ := h
  have hz₀ := congrArg constantCoeff hz
  have hz₁ := congrArg (coeff 1) hz
  rw [map_sub, map_mul, (rev_low f).1, map_mul, geom_zero, Nat.cast_pow] at hz₀
  rw [map_sub, coeff_one_mul, (rev_low f).1, (rev_low f).2,
    coeff_one_mul, geom_zero, Nat.cast_pow] at hz₁
  constructor
  · exact ⟨constantCoeff z, by linear_combination hz₀⟩
  · have ht := geom_one (R := R) (p ^ n) 1
    rw [Nat.cast_one, Nat.cast_pow] at ht
    refine ⟨((p : R) ^ n - 1) * constantCoeff z + 2 * coeff 1 z, ?_⟩
    linear_combination 2 * hz₁ + constantCoeff z * ht

/-- Ordered product recursion of Sprung's original uncompleted cyclotomic matrices. -/
def walk (p : ℕ) (a : R) (w : R⟦X⟧ × R⟦X⟧) : ℕ → R⟦X⟧ × R⟦X⟧
  | 0 => w
  | n + 1 => (C a * (walk p a w n).1 - geom p (p ^ n) * (walk p a w n).2, (walk p a w n).1)

def System (p : ℕ) (a : R) (u : R⟦X⟧) (w : R⟦X⟧ × R⟦X⟧) : Prop :=
  ∀ n, Reciprocal p n u (walk p a w n).2

def vals (w : R⟦X⟧ × R⟦X⟧) : R × R := (constantCoeff w.1, constantCoeff w.2)

lemma walk_zero (p : ℕ) (a : R) (w : R⟦X⟧ × R⟦X⟧) (n : ℕ) :
    vals (walk p a w (n + 1)) = base (p : R) a (vals (walk p a w n)) := by
  simp only [vals, walk, map_sub, map_mul, constantCoeff_C, geom_zero, base]

lemma both_low {p n : ℕ} {a : R} {u : R⟦X⟧} {w : R⟦X⟧ × R⟦X⟧}
    (h : System p a u w) :
    Both ((p : R) ^ n) ((1 - constantCoeff u) • vals (walk p a w n)) := by
  have hf := (low (h (n + 1))).1
  rw [walk] at hf
  exact ⟨dvd_trans (pow_dvd_pow (p : R) (Nat.le_succ n)) hf, (low (h n)).1⟩

def gap (q a : R) : R := (q + 1) ^ 2 - a ^ 2

/-- Homogeneous linear jet making the constant and linear Taylor coefficients obey the same
two-step `base` recursion. -/
def jet (q a d t : R) (w : R⟦X⟧ × R⟦X⟧) : R × R :=
  (gap q a * (2 * (2 * coeff 1 w.1 - d * constantCoeff w.1)) +
     2 * t * (-q * (q + 1) * constantCoeff w.1 + a * q ^ 2 * constantCoeff w.2),
   gap q a * (2 * (2 * coeff 1 w.2 - d * constantCoeff w.2)) +
     2 * t * (-a * constantCoeff w.1 + (a ^ 2 - q - 1) * constantCoeff w.2))

lemma jet_step (p : ℕ) (a d : R) (w : R⟦X⟧ × R⟦X⟧) (n : ℕ) :
    jet (p : R) a d ((p : R) ^ (n + 1)) (walk p a w (n + 1)) =
    base (p : R) a (jet (p : R) a d ((p : R) ^ n) (walk p a w n)) := by
  have phi := geom_one (R := R) p (p ^ n)
  rw [Nat.cast_pow] at phi
  rw [walk, pow_succ]
  generalize walk p a w n = v
  apply Prod.ext
  · simp [jet, base, coeff_one_mul, geom_zero, gap]
    linear_combination (-2 * (((p : R) + 1) ^ 2 - a ^ 2) * constantCoeff v.2) * phi
  · simp [jet, base, gap, geom_zero]
    ring

lemma jet_div {p n : ℕ} {a : R} {u : R⟦X⟧} {w : R⟦X⟧ × R⟦X⟧}
    (h : System p a u w) (hu : constantCoeff u = 1) :
    Both ((p : R) ^ n) (jet (p : R) a (coeff 1 u) ((p : R) ^ n) (walk p a w n)) := by
  have hf := (low (h (n + 1))).2
  have hg := (low (h n)).2
  rw [walk] at hf
  rw [hu, one_add_one_eq_two] at hf hg
  exact ⟨dvd_add (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow (p : R) (Nat.le_succ n)) hf) _)
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _),
    dvd_add (dvd_mul_of_dvd_right hg _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)⟩

section SignedOrder
variable [IsDomain R]

lemma system_jet {p : ℕ} {a : R} {u : R⟦X⟧} {w : R⟦X⟧ × R⟦X⟧}
    (hp : (p : R) ≠ 0) (ha : (p : R) ∣ a)
    (sep : ∀ y : R, (∀ d : ℕ, (p : R) ^ d ∣ y) → y = 0)
    (h : System p a u w) (hb : vals w ≠ 0) :
    constantCoeff u = 1 ∧ jet (p : R) a (coeff 1 u) 1 w = 0 := by
  have hz := recover hp ha sep
    (fun n ↦ (1 - constantCoeff u) • vals (walk p a w n))
    (by
      intro n
      rw [walk_zero]
      apply Prod.ext
      · simp [base]; ring
      · simp [base])
    (fun _ ↦ both_low h)
  rw [walk] at hz
  have hu := (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hb)).symm
  refine ⟨hu, ?_⟩
  have hj := recover hp ha sep
    (fun n ↦ jet (p : R) a (coeff 1 u) ((p : R) ^ n) (walk p a w n))
    (jet_step p a (coeff 1 u) w) (fun _ ↦ jet_div h hu)
  rwa [pow_zero, walk] at hj

lemma starts {q a d : R} (hq : q ≠ 0) (ha : a ≠ 0) (ht : (2 : R) ≠ 0)
    {f g : R⟦X⟧} (hv : vals (f, g) ≠ 0) (hj : jet q a d 1 (f, g) = 0) :
    (coeff 0 f ≠ 0 ∨ coeff 1 f ≠ 0) ∧ (coeff 0 g ≠ 0 ∨ coeff 1 g ≠ 0) := by
  rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply]
  constructor
  · refine or_iff_not_imp_left.mpr fun h₀ h₁ ↦ hv ?_
    have hf := not_ne_iff.mp h₀
    have h := congrArg Prod.fst hj
    simp [jet, hf, h₁, ha, hq, ht] at h
    exact Prod.ext hf h
  · refine or_iff_not_imp_left.mpr fun h₀ h₁ ↦ hv ?_
    have hg := not_ne_iff.mp h₀
    have h := congrArg Prod.snd hj
    simp [jet, hg, h₁, ha, ht] at h
    exact Prod.ext h hg

lemma geom_cancel {p n : ℕ} (hp : (p : R) ≠ 0) {f : R⟦X⟧}
    (h : geom (p ^ n) 1 ∣ X * f) : geom (p ^ n) 1 ∣ f := by
  obtain ⟨b, hb⟩ := h
  have hz := congrArg constantCoeff hb
  rw [map_mul, constantCoeff_X, zero_mul, map_mul, geom_zero, Nat.cast_pow] at hz
  obtain ⟨c, hc⟩ := X_dvd_iff.mpr ((mul_eq_zero.mp hz.symm).resolve_left (pow_ne_zero _ hp))
  refine ⟨c, mul_left_cancel₀ PowerSeries.X_ne_zero ?_⟩
  rw [hb, hc]
  ring

omit [IsDomain R] in
lemma walk_mul (p : ℕ) (a : R) (f g : R⟦X⟧) (n : ℕ) :
    walk p a (X * f, X * g) n = (X * (walk p a (f, g) n).1, X * (walk p a (f, g) n).2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk, ih, walk]
    apply Prod.ext
    · dsimp; ring
    · rfl

lemma descend {p : ℕ} {a : R} {u f g : R⟦X⟧} (hp : (p : R) ≠ 0)
    (h : System p a u (X * f, X * g)) : System p a (u * negInv) (f, g) := by
  intro n
  apply geom_cancel hp
  have hd := h n
  unfold Reciprocal at hd
  rw [walk_mul] at hd
  dsimp only at hd
  rw [map_mul, revX] at hd
  convert hd using 1
  ring

lemma strip {p : ℕ} {a : R} {u f g : R⟦X⟧} (hp : (p : R) ≠ 0)
    (h : System p a u (f, g)) (hn : f ≠ 0 ∨ g ≠ 0) :
    ∃ (r : ℕ) (b c : R⟦X⟧), f = X ^ r * b ∧ g = X ^ r * c ∧
      vals (b, c) ≠ 0 ∧ System p a (u * negInv ^ r) (b, c) := by
  obtain ⟨k, hk⟩ : ∃ k, coeff k f ≠ 0 ∨ coeff k g ≠ 0 := by
    rcases hn with hf | hg
    · exact ⟨_, Or.inl (coeff_order hf)⟩
    · exact ⟨_, Or.inr (coeff_order hg)⟩
  clear hn
  induction k generalizing f g u with
  | zero =>
    refine ⟨0, f, g, by simp, by simp, ?_, by simpa using h⟩
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply] at hk
    intro e
    exact hk.elim (fun hf ↦ hf (congrArg Prod.fst e)) (fun hg ↦ hg (congrArg Prod.snd e))
  | succ k ih =>
    by_cases hzero : vals (f, g) = 0
    · obtain ⟨f, rfl⟩ := X_dvd_iff.mpr (show constantCoeff f = 0 from congrArg Prod.fst hzero)
      obtain ⟨g, rfl⟩ := X_dvd_iff.mpr (show constantCoeff g = 0 from congrArg Prod.snd hzero)
      rw [coeff_succ_X_mul, coeff_succ_X_mul] at hk
      obtain ⟨r, b, c, hf, hg, hv, hs⟩ := ih (descend hp h) hk
      exact ⟨r + 1, b, c, by rw [hf, pow_succ', mul_assoc], by rw [hg, pow_succ', mul_assoc], hv,
        by rw [pow_succ', ← mul_assoc]; exact hs⟩
    · exact ⟨0, f, g, by simp, by simp, hzero, by simpa using h⟩

omit [IsDomain R] in
lemma order_bound {f : R⟦X⟧} (h : coeff 0 f ≠ 0 ∨ coeff 1 f ≠ 0) :
    f ≠ 0 ∧ f.order ≤ 1 := by
  constructor
  · rintro rfl; simp at h
  · rcases h with h | h
    · exact (PowerSeries.order_le 0 h).trans (by simp)
    · simpa using PowerSeries.order_le 1 h

theorem both_signed {p : ℕ} {a : R} {u f g : R⟦X⟧}
    (hp : (p : R) ≠ 0) (ha : (p : R) ∣ a) (hne : a ≠ 0) (ht : (2 : R) ≠ 0)
    (sep : ∀ y : R, (∀ d : ℕ, (p : R) ^ d ∣ y) → y = 0)
    (h : System p a u (f, g)) (hn : f ≠ 0 ∨ g ≠ 0) :
    f ≠ 0 ∧ g ≠ 0 ∧ f.order ≤ g.order + 1 ∧ g.order ≤ f.order + 1 := by
  obtain ⟨r, b, c, rfl, rfl, hv, hs⟩ := strip hp h hn
  have hh := starts hp hne ht hv (system_jet hp ha sep hs hv).2
  obtain ⟨hb, hb'⟩ := order_bound hh.1
  obtain ⟨hc, hc'⟩ := order_bound hh.2
  have hx := pow_ne_zero r (PowerSeries.X_ne_zero (R := R))
  refine ⟨mul_ne_zero hx hb, mul_ne_zero hx hc, ?_⟩
  rw [order_mul, order_mul, add_assoc, add_assoc]
  exact ⟨add_le_add_right (hb'.trans le_add_self) _,
    add_le_add_right (hc'.trans le_add_self) _⟩

end SignedOrder

/-- Over `ℤ_[p]⟦X⟧`, every nonzero reciprocal pair with `0 ≠ a ∈ p ℤ_[p]` has both components
nonzero and vanishing orders differing by at most `1`. -/
theorem padic_signed {p : ℕ} [Fact p.Prime] {a : ℤ_[p]} {u f g : ℤ_[p]⟦X⟧}
    (ha : (p : ℤ_[p]) ∣ a) (hne : a ≠ 0)
    (h : System p a u (f, g)) (hn : f ≠ 0 ∨ g ≠ 0) :
    f ≠ 0 ∧ g ≠ 0 ∧ f.order ≤ g.order + 1 ∧ g.order ≤ f.order + 1 :=
  both_signed (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    ha hne (by norm_num) (separated p) h hn

def omega (p n : ℕ) : R⟦X⟧ := (1 + X) ^ (p ^ n) - 1

lemma omega_geom (p n : ℕ) : omega (R := R) p n = X * geom (p ^ n) 1 := by
  have ht := mul_geom_sum (1 + X : R⟦X⟧) (p ^ n)
  rw [show (1 + X : R⟦X⟧) - 1 = X by ring] at ht
  simpa [omega, geom] using ht.symm

lemma omega_step (p n : ℕ) :
    omega (R := R) p (n + 1) = omega p n * geom p (p ^ n) := by
  unfold omega geom
  rw [pow_succ, pow_mul]
  simp_rw [pow_mul (1 + X : R⟦X⟧) (p ^ n)]
  exact (mul_geom_sum _ _).symm

def Queue (p : ℕ) (a : R) (P : ℕ → R⟦X⟧) : Prop :=
  ∀ n, omega p (n + 1) ∣ P (n + 2) - (C a * P (n + 1) - geom p (p ^ n) * P n)

def Lifts (p : ℕ) (a : R) (P : ℕ → R⟦X⟧) (w : R⟦X⟧ × R⟦X⟧) : Prop :=
  ∀ n, omega p n ∣ (walk p a w n).2 - P n

lemma walk_sub (p : ℕ) (a : R) (w v : R⟦X⟧ × R⟦X⟧) (n : ℕ) :
    walk p a (w - v) n = walk p a w n - walk p a v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk, ih, walk, walk]
    apply Prod.ext
    · simp only [Prod.fst_sub, Prod.snd_sub]; ring
    · rfl

lemma multiple (p : ℕ) (a : R) (n : ℕ) (x y : R⟦X⟧) :
    ∃ w, walk p a w n = (omega p n * x, omega p n * y) ∧
      ∀ i < n, omega p i ∣ (walk p a w i).2 := by
  induction n generalizing x y with
  | zero => exact ⟨_, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw, hh⟩ := ih (geom p (p ^ n) * y) (C a * y - x)
    refine ⟨w, ?_, ?_⟩
    · rw [walk, hw, omega_step]
      dsimp
      congr 1 <;> ring
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · exact hh i hi
      · rw [hw]; exact dvd_mul_right _ _

lemma finite_lift {p : ℕ} {a : R} {P : ℕ → R⟦X⟧} (h : Queue p a P) (n : ℕ) :
    ∃ w, ∀ i ≤ n + 1, omega p i ∣ (walk p a w i).2 - P i := by
  induction n with
  | zero =>
    refine ⟨(P 1, P 0), ?_⟩
    intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp [walk]
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    have e : omega p (n + 1) ∣ (walk p a w (n + 2)).2 - P (n + 2) := by
      have h₀ := hw n (Nat.le_succ n)
      have h₁ := hw (n + 1) le_rfl
      rw [walk] at h₁
      have h₂ : omega p (n + 1) ∣ geom p (p ^ n) * ((walk p a w n).2 - P n) := by
        rw [omega_step, mul_comm (geom p (p ^ n))]
        exact mul_dvd_mul h₀ dvd_rfl
      rw [walk, walk]
      dsimp
      convert dvd_sub (dvd_sub (dvd_mul_of_dvd_right h₁ (C a)) h₂) (h n) using 1
      dsimp
      ring
    obtain ⟨x, hx⟩ := e
    obtain ⟨v, hv, hb⟩ := multiple p a (n + 1) x 0
    refine ⟨w - v, ?_⟩
    intro i hi
    rw [walk_sub, Prod.snd_sub, sub_right_comm]
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    · refine dvd_sub (hw i (Nat.le_of_lt_succ hi)) ?_
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with he | he
      · exact hb i he
      · simp [he, hv]
    · rw [hx, walk, hv]; simp

section CompactLifting
variable [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [CompactSpace R]

omit [CommRing R] [IsTopologicalRing R] [T2Space R] in
lemma series_compact : CompactSpace R⟦X⟧ := by
  change CompactSpace ((Unit →₀ ℕ) → R)
  infer_instance

omit [T2Space R] [CompactSpace R] in
lemma cont_walk (p : ℕ) (a : R) (n : ℕ) : Continuous (fun w ↦ walk p a w n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih =>
    simp only [walk]
    exact ((continuous_const.mul ih.fst).sub (continuous_const.mul ih.snd)).prodMk ih.fst

lemma closed_dvd (u : R⟦X⟧) : IsClosed {x | u ∣ x} := by
  let _ := series_compact (R := R)
  have e : {x | u ∣ x} = (fun y ↦ u * y) '' Set.univ := by
    ext x; simp [dvd_def, eq_comm]
  rw [e]
  exact (isCompact_univ.image (continuous_const.mul continuous_id)).isClosed

theorem lift_exists {p : ℕ} {a : R} {P : ℕ → R⟦X⟧} (h : Queue p a P) :
    ∃ w, Lifts p a P w := by
  let _ := series_compact (R := R)
  let s (n : ℕ) := {w | ∀ i ≤ n + 1, omega p i ∣ (walk p a w i).2 - P i}
  have hs (n : ℕ) : IsClosed (s n) := by
    simp only [s, Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro _
    exact (closed_dvd (omega p i)).preimage ((cont_walk p a i).snd.sub continuous_const)
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed s
    (fun _ _ hw i hi ↦ hw i (Nat.le_succ_of_le hi)) (finite_lift h) (hs 0).isCompact hs
  exact ⟨w, fun n ↦ (Set.mem_iInter.mp hw n) n (Nat.le_succ n)⟩

end CompactLifting

lemma rev_x : (1 + X : R⟦X⟧) * rev (1 + X) = 1 := by
  rw [map_add, map_one, revX]
  exact changeOfVariable

lemma rev_omega_eq (p n : ℕ) :
    rev (omega (R := R) p n) = omega p n * (-(rev (1 + X)) ^ (p ^ n)) := by
  have hu := congrArg (fun x : R⟦X⟧ ↦ x ^ (p ^ n)) rev_x
  rw [mul_pow, one_pow] at hu
  rw [omega, map_sub, map_pow, map_one]
  linear_combination hu

lemma rev_omega (p n : ℕ) : omega (R := R) p n ∣ rev (omega p n) :=
  ⟨_, rev_omega_eq p n⟩

lemma lift_system {p : ℕ} {a : R} {P : ℕ → R⟦X⟧} {u : R⟦X⟧}
    {w : R⟦X⟧ × R⟦X⟧} (hl : Lifts p a P w)
    (he : ∀ n, Reciprocal p n u (P n)) : System p a u w := by
  intro n
  have hn : geom (p ^ n) 1 ∣ omega (R := R) p n := by
    rw [omega_geom]; exact dvd_mul_left _ _
  have hv := map_dvd rev (hl n)
  rw [map_sub] at hv
  have hs := dvd_mul_of_dvd_right (dvd_trans hn (dvd_trans (rev_omega p n) hv)) u
  unfold Reciprocal
  convert dvd_add (he n) (dvd_sub (dvd_trans hn (hl n)) hs) using 1
  ring

section PadicQueue

variable {p : ℕ} [Fact p.Prime] {a : ℤ_[p]} {P : ℕ → ℤ_[p]⟦X⟧}

lemma zero_system {w : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧} (ha : (p : ℤ_[p]) ∣ a)
    (h : System p a 0 w) : w = 0 := by
  obtain ⟨f, g⟩ := w
  by_contra hw
  have hn : f ≠ 0 ∨ g ≠ 0 := by
    by_contra! e
    exact hw (Prod.ext e.1 e.2)
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨r, b, c, _, _, hv, hs⟩ := strip hp h hn
  have he := (system_jet hp ha (separated p) hs hv).1
  simp at he

theorem unique_lift (ha : (p : ℤ_[p]) ∣ a) (h : Queue p a P) :
    ∃! w, Lifts p a P w := by
  obtain ⟨w, hw⟩ := lift_exists h
  refine ⟨w, hw, fun v hv ↦ sub_eq_zero.mp (zero_system ha ?_)⟩
  intro n
  rw [Reciprocal, walk_sub, Prod.snd_sub, zero_mul, sub_zero]
  have he := dvd_sub (hv n) (hw n)
  rw [sub_sub_sub_cancel_right, omega_geom] at he
  exact dvd_trans (dvd_mul_left _ _) he

theorem signed_queue {u : ℤ_[p]⟦X⟧} (ha : (p : ℤ_[p]) ∣ a) (ha' : a ≠ 0)
    (h : Queue p a P) (he : ∀ n, Reciprocal p n u (P n))
    (hn : ∃ n, ¬ omega p n ∣ P n) :
    ∃! w, Lifts p a P w ∧ w.1 ≠ 0 ∧ w.2 ≠ 0 ∧
      w.1.order ≤ w.2.order + 1 ∧ w.2.order ≤ w.1.order + 1 := by
  obtain ⟨⟨f, g⟩, hl, hi⟩ := unique_lift ha h
  refine ⟨(f, g), ⟨hl, padic_signed ha ha' (lift_system hl he) ?_⟩, fun v hv ↦ hi v hv.1⟩
  by_contra! hz
  obtain ⟨n, hn⟩ := hn
  have hzero : ∀ i, walk p a (f, g) i = 0 := by
    intro i
    induction i with
    | zero => exact Prod.ext hz.1 hz.2
    | succ i ih => simp [walk, ih]
  have hh := hl n
  simp [hzero] at hh
  exact hn hh

end PadicQueue

section InvolutionProps

lemma rev_twice (h : R⟦X⟧) : rev (rev h) = h := by
  have hv := congrArg rev (rev_x (R := R))
  rw [map_mul, map_one] at hv
  have he := left_inv_eq_right_inv (rev_x (R := R)) hv
  rw [map_add, map_one, map_add, map_one] at he
  have hh : rev (rev X) = (X : R⟦X⟧) := (add_left_cancel he).symm
  rw [revX] at hh
  let hs : HasSubst (X * negInv : R⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  unfold rev at hh ⊢
  simp only [coe_substAlgHom] at hh ⊢
  rw [subst_comp_subst_apply hs hs, hh, X_subst]

lemma rev_geom {p : ℕ} [IsDomain R] (hp : (p : R) ≠ 0) (n : ℕ) :
    omega (R := R) p (n + 1) ∣ rev (geom p (p ^ n)) - geom p (p ^ n) := by
  have hw : omega (R := R) p n ≠ 0 := by
    rw [omega_geom]
    apply mul_ne_zero PowerSeries.X_ne_zero
    intro h
    have hz := congrArg constantCoeff h
    rw [geom_zero, Nat.cast_pow, map_zero] at hz
    exact pow_ne_zero n hp hz
  let y := rev (1 + X : R⟦X⟧)
  have hy : (1 + X : R⟦X⟧) ^ (p ^ n) * y ^ (p ^ n) = 1 := by
    rw [← mul_pow, show (1 + X : R⟦X⟧) * y = 1 from rev_x, one_pow]
  have he := rev_omega_eq (R := R) p (n + 1)
  rw [omega_step, map_mul, rev_omega_eq] at he
  have e : rev (geom p (p ^ n)) =
      geom (R := R) p (p ^ n) * ((1 + X) ^ (p ^ n) * y ^ (p ^ (n + 1))) := by
    apply mul_left_cancel₀ hw
    change omega p n * (-y ^ (p ^ n)) * rev (geom p (p ^ n)) =
      omega p n * geom p (p ^ n) * (-y ^ (p ^ (n + 1))) at he
    linear_combination -((1 + X) ^ (p ^ n)) * he - omega p n * rev (geom p (p ^ n)) * hy
  rw [e]
  have h₁ : omega p n ∣ (y ^ (p ^ (n + 1)) - 1) := by
    have hd := rev_omega (R := R) p (n + 1)
    have hd' : omega p n ∣ rev (omega (R := R) p (n + 1)) := by
      apply dvd_trans _ hd
      rw [omega_step]
      exact dvd_mul_right _ _
    conv_rhs at hd' => rw [omega, map_sub, map_pow, map_one]
    exact hd'
  have h₂ : omega p n ∣ ((1 + X) ^ (p ^ n) * y ^ (p ^ (n + 1)) - 1) := by
    convert dvd_add (dvd_mul_of_dvd_right h₁ ((1 + X) ^ (p ^ n))) (dvd_refl (omega p n)) using 1
    unfold omega
    ring
  rw [omega_step]
  convert mul_dvd_mul h₂ (dvd_refl (geom p (p ^ n))) using 1
  ring

lemma geom_trace (p n : ℕ) :
    omega (R := R) p n ∣ geom p (p ^ n) - C (p : R) := by
  have h (i : ℕ) : omega (R := R) p n ∣ (1 + X) ^ (p ^ n * i) - 1 := by
    simpa only [omega, pow_mul, one_pow] using sub_dvd_pow_sub_pow ((1 + X : R⟦X⟧) ^ (p ^ n)) 1 i
  have he := Finset.dvd_sum (s := Finset.range p)
    (f := fun i ↦ (1 + X : R⟦X⟧) ^ (p ^ n * i) - 1) (fun i _ ↦ h i)
  simpa [geom, Finset.sum_sub_distrib] using he

def Primitive (p : ℕ) (a : R) (P : ℕ → R⟦X⟧) (w : R⟦X⟧ × R⟦X⟧) : Prop :=
  ∀ n, geom p (p ^ n) ∣ (walk p a w (n + 1)).2 - P (n + 1)

lemma walk_neg (p : ℕ) (a : R) (w : R⟦X⟧ × R⟦X⟧) (n : ℕ) :
    walk p a (-w) n = -walk p a w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk, ih, walk]
    apply Prod.ext
    · simp; ring
    · rfl

end InvolutionProps

section PadicInterpolant

variable {p : ℕ} [Fact p.Prime] {a : ℤ_[p]} {P : ℕ → ℤ_[p]⟦X⟧}

lemma Queue.transform (h : Queue p a P) (u : ℤ_[p]⟦X⟧) :
    Queue p a (fun n ↦ P n - u * rev (P n)) := by
  intro n
  have hr := dvd_trans (rev_omega p (n + 1)) (map_dvd rev (h n))
  simp only [map_sub, map_mul, revC] at hr
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hd := dvd_mul_of_dvd_left (rev_geom hp n) (rev (P n))
  convert dvd_sub (h n) (dvd_mul_of_dvd_right (dvd_sub hr hd) u) using 1
  ring

lemma walk_queue (w : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧) :
    Queue p a (fun n ↦ (walk p a w n).2) := by
  intro n
  simp only [walk, sub_self, dvd_zero]

lemma example_queue (a : ℤ_[p]) (b c : ℤ_[p]) :
    ∃ P, Queue p a P ∧ (∀ n, rev (P n) = P n) ∧
       constantCoeff (P 1) = 2 * b ∧ constantCoeff (P 0) = 2 * c := by
  let P := fun n ↦ (walk p a (C b, C c) n).2
  have e : Queue p a P := walk_queue _
  refine ⟨_, e.transform (-1), ?_, ?_, ?_⟩
  · intro n; simp [rev_twice, add_comm]
  · simp [P, walk, revC, two_mul]
  · simp [P, walk, revC, two_mul]

lemma p_dvd_of_reduce {f : ℤ_[p]⟦X⟧} (h : PowerSeries.map PadicInt.toZMod f = 0) :
    C (p : ℤ_[p]) ∣ f := by
  have e (i : ℕ) : (p : ℤ_[p]) ∣ coeff i f := by
    have hi := congrArg (coeff i) h
    rw [coeff_map, map_zero, ← RingHom.mem_ker, PadicInt.ker_toZMod,
      PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hi
    exact hi
  choose g hg using e
  refine ⟨PowerSeries.mk g, ?_⟩
  ext i
  rw [coeff_C_mul, coeff_mk, hg]

lemma norm_red (n : ℕ) :
    PowerSeries.map PadicInt.toZMod (geom (R := ℤ_[p]) (p ^ n) 1) ≠ 0 := by
  let _ : CharP (ZMod p)⟦X⟧ p := ⟨by
    intro i
    rw [← map_natCast (C (R := ZMod p)), ← map_zero (C (R := ZMod p)),
      PowerSeries.C_injective.eq_iff, CharP.cast_eq_zero_iff (ZMod p) p i]⟩
  intro h
  have e := congrArg (PowerSeries.map PadicInt.toZMod) (omega_geom (R := ℤ_[p]) p n)
  rw [map_mul, h, mul_zero, omega, map_sub, map_pow, map_add, map_one, map_X,
    add_pow_char_pow, one_pow, add_sub_cancel_left] at e
  exact pow_ne_zero _ PowerSeries.X_ne_zero e

lemma norm_p_cancel {n : ℕ} {t : ℤ_[p]⟦X⟧}
    (h : geom (p ^ n) 1 ∣ C (p : ℤ_[p]) * t) : geom (p ^ n) 1 ∣ t := by
  obtain ⟨g, hg⟩ := h
  have e := congrArg (PowerSeries.map PadicInt.toZMod) hg
  rw [map_mul, map_C, map_natCast, ZMod.natCast_self, map_zero, zero_mul, map_mul] at e
  obtain ⟨z, hz⟩ := p_dvd_of_reduce ((mul_eq_zero.mp e.symm).resolve_left (norm_red n))
  have hp : C (p : ℤ_[p]) ≠ 0 := by
    intro hi
    have hh := congrArg constantCoeff hi
    rw [constantCoeff_C, map_zero] at hh
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hh
  refine ⟨z, mul_left_cancel₀ hp ?_⟩
  rw [hg, hz]
  ring

lemma combine {n : ℕ} {f : ℤ_[p]⟦X⟧}
    (h : geom (p ^ n) 1 ∣ f) (h' : geom p (p ^ n) ∣ f) :
    geom (p ^ (n + 1)) 1 ∣ f := by
  obtain ⟨t, rfl⟩ := h'
  have ht : geom (p ^ n) 1 ∣ geom (R := ℤ_[p]) p (p ^ n) - C (p : ℤ_[p]) := by
    have hov := geom_trace (R := ℤ_[p]) p n
    rw [omega_geom] at hov
    exact dvd_trans (dvd_mul_left _ _) hov
  obtain ⟨s, hs⟩ : geom (p ^ n) 1 ∣ t := by
    apply norm_p_cancel
    convert dvd_sub h (dvd_mul_of_dvd_left ht t) using 1
    ring
  have he := omega_step (R := ℤ_[p]) p n
  rw [omega_geom, omega_geom, mul_assoc] at he
  rw [mul_left_cancel₀ PowerSeries.X_ne_zero he, hs]
  exact ⟨s, by ring⟩

lemma Queue.propagate (h : Queue p a P) (he : ∀ n, geom p (p ^ n) ∣ P (n + 1)) (n : ℕ) :
    geom (p ^ n) 1 ∣ P n ∧ geom (p ^ n) 1 ∣ P (n + 1) := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    have hk := combine ih.2 (he n)
    refine ⟨hk, ?_⟩
    have hw := h n
    rw [omega_geom] at hw
    have hw' := dvd_trans (dvd_mul_left _ _) hw
    have ho := omega_step (R := ℤ_[p]) p n
    rw [omega_geom, omega_geom, mul_assoc] at ho
    have hr : geom (p ^ (n + 1)) 1 ∣ geom p (p ^ n) * P n := by
      rw [mul_left_cancel₀ PowerSeries.X_ne_zero ho, mul_comm]
      exact mul_dvd_mul dvd_rfl ih.1
    convert dvd_add hw' (dvd_sub (dvd_mul_of_dvd_right hk (C a)) hr) using 1
    ring

lemma Lifts.primitive {w : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧} (h : Lifts p a P w) :
    Primitive p a P w := by
  intro n
  have he := h (n + 1)
  rw [omega_step] at he
  exact dvd_trans (dvd_mul_left _ _) he

theorem primitive_iff_lifts (ha : (p : ℤ_[p]) ∣ a) (h : Queue p a P)
    (w : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧) : Primitive p a P w ↔ Lifts p a P w := by
  refine ⟨fun hw ↦ ?_, Lifts.primitive⟩
  obtain ⟨v, hv⟩ := lift_exists h
  have e : w = v := by
    apply sub_eq_zero.mp
    apply zero_system ha
    have hi : ∀ n, geom p (p ^ n) ∣ (walk p a (w - v) (n + 1)).2 := by
      intro n
      rw [walk_sub, Prod.snd_sub]
      simpa only [sub_sub_sub_cancel_right] using dvd_sub (hw n) (hv.primitive n)
    intro n
    rw [Reciprocal, zero_mul, sub_zero]
    exact ((walk_queue _).propagate hi n).1
  exact e.symm ▸ hv

theorem primitive_signed {u : ℤ_[p]⟦X⟧}
    (ha : (p : ℤ_[p]) ∣ a) (ha' : a ≠ 0)
    (h : Queue p a P) (he : ∀ n, geom p (p ^ n) ∣ P (n + 1) - u * rev (P (n + 1)))
    (hn : ∃ n, ¬ omega p n ∣ P n) :
    ∃! w, Primitive p a P w ∧ w.1 ≠ 0 ∧ w.2 ≠ 0 ∧
      w.1.order ≤ w.2.order + 1 ∧ w.2.order ≤ w.1.order + 1 := by
  simp only [primitive_iff_lifts ha h]
  exact signed_queue ha ha' h (fun n ↦ ((h.transform u).propagate he n).1) hn

lemma omega_const {n : ℕ} {h : ℤ_[p]⟦X⟧} (hd : omega p n ∣ h) :
    constantCoeff h = 0 := by
  rw [omega_geom] at hd
  exact X_dvd_iff.mp (dvd_trans (dvd_mul_right _ _) hd)

theorem optimal (ha : (p : ℤ_[p]) ∣ a) (ha' : a ≠ 0) :
    ∃ (P : ℕ → ℤ_[p]⟦X⟧) (w : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧),
      Queue p a P ∧ (∀ n, rev (P n) = P n) ∧ (¬ omega p 0 ∣ P 0) ∧
      Primitive p a P w ∧ w.1.order = 1 ∧ w.2.order = 0 := by
  obtain ⟨P, hP, he, he₁, he₀⟩ := example_queue a 0 1
  have h₀ : constantCoeff (P 0) ≠ 0 := by rw [he₀]; norm_num
  have hn : ¬ omega p 0 ∣ P 0 := fun hd ↦ h₀ (omega_const hd)
  obtain ⟨w, ⟨hw, _, _, h₁, _⟩, _⟩ := primitive_signed (u := 1) ha ha' hP
    (fun n ↦ by rw [he]; simp) ⟨0, hn⟩
  have hl := (primitive_iff_lifts ha hP w).mp hw
  have hf : constantCoeff w.1 = 0 := by
    have e := omega_const (hl 1)
    rw [map_sub, he₁, mul_zero, sub_zero] at e
    exact e
  have hg : w.2.order = 0 := by
    have e := omega_const (hl 0)
    rw [map_sub] at e
    by_contra hg
    exact h₀ ((sub_eq_zero.mp e).symm.trans (order_ne_zero_iff_constCoeff_eq_zero.mp hg))
  rw [hg, zero_add] at h₁
  exact ⟨P, w, hP, he, hn, hw, le_antisymm h₁ (one_le_order_iff_constCoeff_eq_zero.mpr hf), hg⟩

lemma trace_zero_dvd (w : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧) (i k : ℕ) :
    (walk p 0 w i).2 ∣ (walk p 0 w (i + 2 * k)).2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    change _ ∣ C (0 : ℤ_[p]) * (walk p 0 w (i + 2 * k)).1 -
      geom p (p ^ (i + 2 * k)) * (walk p 0 w (i + 2 * k)).2
    rw [map_zero, zero_mul, zero_sub, dvd_neg]
    exact dvd_mul_of_dvd_right ih _

theorem trace_zero (h : Queue p 0 P)
    (hn : ∃ k, ¬ omega p (1 + 2 * k) ∣ P (1 + 2 * k))
    (hm : ∃ k, ¬ omega p (0 + 2 * k) ∣ P (0 + 2 * k)) :
    ∃! w, Primitive p 0 P w ∧ w.1 ≠ 0 ∧ w.2 ≠ 0 := by
  obtain ⟨w, hw, hi⟩ := unique_lift (dvd_zero _) h
  have he (i : ℕ) (e : ∃ k, ¬ omega p (i + 2 * k) ∣ P (i + 2 * k)) :
      (walk p 0 w i).2 ≠ 0 := by
    intro hz
    obtain ⟨k, hk⟩ := e
    have hd := trace_zero_dvd w i k
    rw [hz, zero_dvd_iff] at hd
    have ht := hw (i + 2 * k)
    rw [hd, zero_sub, dvd_neg] at ht
    exact hk ht
  exact ⟨w, ⟨hw.primitive, he 1 hn, he 0 hm⟩, fun v hv ↦
    hi v ((primitive_iff_lifts (dvd_zero _) h v).mp hv.1)⟩

lemma root_small {z : ℂ_[p]} {n : ℕ} (hz : z ^ (p ^ n) = 1) : ‖z - 1‖ < 1 := by
  let v := NormedField.valuation (K := ℂ_[p])
  have hp : v (p : ℂ_[p]) < 1 := by
    have h : ‖(p : ℂ_[p])‖ < 1 := by
      simpa using (PadicComplex.norm_extends' p (p : ℚ_[p])).trans_lt Padic.norm_p_lt_one
    exact show ‖(p : ℂ_[p])‖₊ < 1 from h
  have hv : v z = 1 := by
    apply (pow_left_inj₀ zero_le zero_le (pow_ne_zero n (Fact.out : p.Prime).ne_zero)).mp
    rw [← map_pow, hz, map_one, one_pow]
  let y : v.valuationSubring := ⟨z, hv.le⟩
  let _ : CharP (IsLocalRing.ResidueField v.valuationSubring) p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2
    rw [← map_natCast (IsLocalRing.residue v.valuationSubring),
      IsLocalRing.residue_eq_zero_iff, v.mem_maximalIdeal_iff]
    simpa using hp
  have hy : y ^ (p ^ n) = 1 := by
    apply Subtype.ext
    simpa [y] using hz
  have ht : IsLocalRing.residue v.valuationSubring (y - 1) = 0 := by
    apply eq_zero_of_pow_eq_zero (n := p ^ n)
    rw [map_sub, map_one, sub_pow_char_pow, ← map_pow, hy, map_one, one_pow, sub_self]
  rw [IsLocalRing.residue_eq_zero_iff, v.mem_maximalIdeal_iff] at ht
  exact show ‖z - 1‖₊ < 1 from ht

def includeZ (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* ℂ_[p] :=
  (algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])

lemma norm_include (a : ℤ_[p]) : ‖includeZ p a‖ ≤ 1 :=
  (PadicComplex.norm_extends' p (a : ℚ_[p])).trans_le a.property

def term (z : ℂ_[p]) (f : ℤ_[p]⟦X⟧) (n : ℕ) : ℂ_[p] :=
  includeZ p (coeff n f) * (z - 1) ^ n

def value (z : ℂ_[p]) (f : ℤ_[p]⟦X⟧) : ℂ_[p] := ∑' n, term z f n

lemma summable_term {z : ℂ_[p]} (hz : ‖z - 1‖ < 1) (f : ℤ_[p]⟦X⟧) :
    Summable (fun n ↦ ‖term z f n‖) := by
  apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    _ (summable_geometric_of_lt_one (norm_nonneg _) hz)
  intro n
  rw [term, norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) (norm_include _)

lemma value_C (z : ℂ_[p]) (b : ℤ_[p]) : value z (C b) = includeZ p b := by
  unfold value
  rw [tsum_eq_single 0]
  · simp [term]
  · intro n hn; simp [term, coeff_C, hn]

lemma value_X (z : ℂ_[p]) : value z X = z - 1 := by
  unfold value
  rw [tsum_eq_single 1]
  · simp [term]
  · intro n hn; simp [term, coeff_X, hn]

lemma value_mul {z : ℂ_[p]} (hz : ‖z - 1‖ < 1) (f g : ℤ_[p]⟦X⟧) :
    value z (f * g) = value z f * value z g := by
  unfold value
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_term hz f) (summable_term hz g)]
  apply tsum_congr
  intro n
  rw [term, coeff_mul, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  rw [map_mul, term, term, ← Finset.mem_antidiagonal.mp hij, pow_add]
  ring

def evaluate (z : ℂ_[p]) (hz : ‖z - 1‖ < 1) : ℤ_[p]⟦X⟧ →+* ℂ_[p] where
  toFun := value z
  map_one' := by simpa using value_C z 1
  map_zero' := by simpa using value_C z 0
  map_mul' := value_mul hz
  map_add' f g := by
    unfold value
    rw [← (summable_term hz f).of_norm.tsum_add (summable_term hz g).of_norm]
    apply tsum_congr
    intro n
    simp [term, add_mul]

lemma eval_C {z : ℂ_[p]} (hz : ‖z - 1‖ < 1) (b : ℤ_[p]) :
    evaluate z hz (C b) = includeZ p b := value_C _ _

lemma eval_X {z : ℂ_[p]} (hz : ‖z - 1‖ < 1) :
    evaluate z hz X = z - 1 := value_X _

lemma eval_x {z : ℂ_[p]} (hz : ‖z - 1‖ < 1) :
    evaluate z hz (1 + X) = z := by
  rw [map_add, map_one, eval_X]
  ring

lemma eval_bound {z : ℂ_[p]} (hz : ‖z - 1‖ < 1) (f : ℤ_[p]⟦X⟧) :
    ‖evaluate z hz f‖ ≤ (1 - ‖z - 1‖)⁻¹ := by
  refine (norm_tsum_le_tsum_norm (summable_term hz f)).trans ?_
  have hg := summable_geometric_of_lt_one (norm_nonneg _) hz
  rw [← tsum_geometric_of_lt_one (norm_nonneg _) hz]
  apply (summable_term hz f).tsum_le_tsum _ hg
  intro n
  rw [term, norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) (norm_include _)

lemma eval_rev {z : ℂ_[p]} {m : ℕ} (hz : z ^ (p ^ m) = 1) (f : ℤ_[p]⟦X⟧) :
    value z (rev f) = value z⁻¹ f := by
  have hn : z ≠ 0 := fun e ↦ by
    rw [e, zero_pow (pow_ne_zero m (Fact.out : p.Prime).ne_zero)] at hz
    exact zero_ne_one hz
  have hi : (z⁻¹) ^ (p ^ m) = 1 := by rw [inv_pow, hz, inv_one]
  have hs := root_small hz
  have ht := root_small hi
  have hx : evaluate z hs (rev X) = z⁻¹ - 1 := by
    have he := congrArg (evaluate z hs) (rev_x (R := ℤ_[p]))
    rw [map_mul, eval_x, map_one, map_add, map_one, map_add, map_one] at he
    apply mul_left_cancel₀ hn
    rw [mul_sub, mul_inv_cancel₀ hn]
    linear_combination he
  let d (g : ℤ_[p]⟦X⟧) := evaluate z hs (rev g) - evaluate z⁻¹ ht g
  have step (k : ℕ) (g : ℤ_[p]⟦X⟧) : ∃ h, d g = (z⁻¹ - 1) ^ k * d h := by
    induction k generalizing g with
    | zero => exact ⟨g, by simp⟩
    | succ k ih =>
      obtain ⟨h, hh⟩ := X_dvd_iff.mpr
        (show constantCoeff (g - C (constantCoeff g)) = 0 by simp)
      have e := sub_eq_iff_eq_add.mp hh
      generalize constantCoeff g = c at e
      obtain ⟨l, hl⟩ := ih h
      refine ⟨l, ?_⟩
      rw [pow_succ', mul_assoc, ← hl, e]
      simp only [d, map_add, map_mul, revC, eval_C, hx, eval_X]
      ring
  have hd : ‖d f‖ ≤ 0 := by
    let M := (1 - ‖z - 1‖)⁻¹ + (1 - ‖z⁻¹ - 1‖)⁻¹
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ht).mul_const M
    rw [zero_mul] at hlim
    apply ge_of_tendsto' hlim
    intro i
    obtain ⟨h, he⟩ := step i f
    rw [he, norm_mul, norm_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (norm_sub_le _ _).trans (add_le_add (eval_bound hs _) (eval_bound ht _))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hd)

lemma eval_geom {z : ℂ_[p]} {n : ℕ} (hz : IsPrimitiveRoot z (p ^ (n + 1))) :
    evaluate z (root_small hz.pow_eq_one) (geom p (p ^ n)) = 0 := by
  have he := congrArg (evaluate z (root_small hz.pow_eq_one))
    (omega_step (R := ℤ_[p]) p n)
  rw [map_mul, omega, omega, map_sub, map_sub, map_pow, map_pow, eval_x, map_one,
    hz.pow_eq_one, sub_self] at he
  have hp := (Fact.out : p.Prime)
  have hn := hz.pow_ne_one_of_pos_of_lt (pow_ne_zero n hp.ne_zero)
    (pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self n))
  exact (mul_eq_zero.mp he.symm).resolve_left (sub_ne_zero.mpr hn)

lemma kernel_step {K : Type*} [CommRing K] [IsDomain K]
    (e : ℤ_[p]⟦X⟧ →+* K) (hx : e X ≠ 0)
    {F : ℤ_[p]⟦X⟧} (hc : constantCoeff F = p) (hF : e F = 0)
    {f : ℤ_[p]⟦X⟧} (hf : e f = 0) (n : ℕ) :
    ∃ q, X ^ n ∣ f - F * q := by
  induction n generalizing f with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    have hu : ¬ IsUnit (constantCoeff f) := by
      intro h
      have hv := (PowerSeries.isUnit_iff_constantCoeff.mpr h).map e
      rw [hf] at hv
      exact not_isUnit_zero hv
    obtain ⟨b, hb⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp hu)
    obtain ⟨g, hg⟩ := X_dvd_iff.mpr
      (show constantCoeff (f - F * C b) = 0 by
        rw [map_sub, map_mul, hc, constantCoeff_C, hb, sub_self])
    have he := congrArg e hg
    rw [map_sub, map_mul, hf, hF, zero_mul, sub_zero, map_mul] at he
    obtain ⟨q, y, hy⟩ := ih ((mul_eq_zero.mp he.symm).resolve_left hx)
    refine ⟨C b + X * q, y, ?_⟩
    rw [pow_succ']
    linear_combination hg + X * hy

lemma kernel_principal {K : Type*} [CommRing K] [IsDomain K]
    (e : ℤ_[p]⟦X⟧ →+* K) (hx : e X ≠ 0)
    {F : ℤ_[p]⟦X⟧} (hc : constantCoeff F = p) (hF : e F = 0)
    (f : ℤ_[p]⟦X⟧) : e f = 0 ↔ F ∣ f := by
  refine ⟨fun hf ↦ ?_, fun h ↦ ?_⟩
  · let _ := series_compact (R := ℤ_[p])
    let s (n : ℕ) := {q | X ^ n ∣ f - F * q}
    have hs (n : ℕ) : IsClosed (s n) :=
      (closed_dvd (X ^ n)).preimage (continuous_const.sub (continuous_const.mul continuous_id))
    obtain ⟨q, hq⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed s
      (fun n _ ht ↦ dvd_trans (pow_dvd_pow X (Nat.le_succ n)) ht)
      (kernel_step e hx hc hF hf) (hs 0).isCompact hs
    refine ⟨q, sub_eq_zero.mp ?_⟩
    apply PowerSeries.ext
    intro i
    rw [map_zero]
    exact X_pow_dvd_iff.mp (Set.mem_iInter.mp hq (i + 1)) i (Nat.lt_succ_self i)
  · obtain ⟨g, rfl⟩ := h
    rw [map_mul, hF, zero_mul]

lemma value_zero {z : ℂ_[p]} {n : ℕ} (hz : IsPrimitiveRoot z (p ^ (n + 1)))
    (f : ℤ_[p]⟦X⟧) : value z f = 0 ↔ geom p (p ^ n) ∣ f := by
  apply kernel_principal (evaluate z (root_small hz.pow_eq_one)) _ (geom_zero _ _) (eval_geom hz)
  rw [eval_X]
  exact sub_ne_zero.mpr (hz.ne_one (one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.succ_ne_zero n)))

lemma values_equal {n : ℕ} {f g : ℤ_[p]⟦X⟧} :
    (∀ z : ℂ_[p], IsPrimitiveRoot z (p ^ (n + 1)) → value z f = value z g) ↔
    geom p (p ^ n) ∣ f - g := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] (p ^ (n + 1))
    apply (value_zero hz _).mp
    change evaluate z (root_small hz.pow_eq_one) (f - g) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (h z hz)
  · intro h z hz
    have hh := (value_zero hz _).mpr h
    change evaluate z (root_small hz.pow_eq_one) (f - g) = 0 at hh
    rw [map_sub] at hh
    exact sub_eq_zero.mp hh

/-- Ordered right multiplication `w Y A_1 ⋯ A_n` matching Sprung (2012), Notation 3.7. -/
def H (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) (w : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧) :
    ℕ → ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧
  | 0 => (-w.2, w.1 - C a * w.2)
  | n + 1 => (C a * (H p a w n).1 - (H p a w n).2, geom p (p ^ n) * (H p a w n).1)

lemma H_eq (a : ℤ_[p]) (w : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧) (n : ℕ) :
    H p a w n = (-(walk p a w n).2, (walk p a w n).1 - C a * (walk p a w n).2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [H, ih, walk]
    dsimp
    apply Prod.ext <;> dsimp <;> ring

/-- Primitive-root interpolation predicate `[w Y A_1 ⋯ A_{n+1}]_{X = z - 1} = (P_{n+1}(z - 1), 0)`
in `ℂ_[p]` ([Sprung 2012, Proposition 6.5](https://arxiv.org/pdf/0903.3419#page=15)). -/
def Interpolates (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) (P : ℕ → ℤ_[p]⟦X⟧)
    (w : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧) : Prop :=
  ∀ (n : ℕ) (z : ℂ_[p]), IsPrimitiveRoot z (p ^ (n + 1)) →
    (value z (H p a w (n + 1)).1, value z (H p a w (n + 1)).2) = (value z (P (n + 1)), 0)

lemma interpolates_iff {w : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧} :
    Interpolates p a P w ↔ Primitive p a P (-w) := by
  constructor
  · intro h n
    rw [← values_equal]
    intro z hz
    have he := congrArg Prod.fst (h n z hz)
    rw [H_eq] at he
    rw [walk_neg, Prod.snd_neg]
    exact he
  · intro h n z hz
    have he := values_equal.mpr (h n) z hz
    rw [walk_neg, Prod.snd_neg] at he
    apply Prod.ext
    · rw [H_eq]; exact he
    · change value z (H p a w (n + 1)).2 = 0
      rw [H]
      exact (value_zero hz _).mpr (dvd_mul_right _ _)

/-- Primitive-root functional equation `P_{n+1}(z - 1) = u(z - 1) P_{n+1}(z⁻¹ - 1)` in `ℂ_[p]`. -/
def FE (p : ℕ) [Fact p.Prime] (u : ℤ_[p]⟦X⟧) (P : ℕ → ℤ_[p]⟦X⟧) : Prop :=
  ∀ (n : ℕ) (z : ℂ_[p]), IsPrimitiveRoot z (p ^ (n + 1)) →
    value z (P (n + 1)) = value z u * value z⁻¹ (P (n + 1))

lemma FE.primitive {u : ℤ_[p]⟦X⟧} (h : FE p u P) (n : ℕ) :
    geom p (p ^ n) ∣ P (n + 1) - u * rev (P (n + 1)) := by
  rw [← values_equal]
  intro z hz
  rw [value_mul (root_small hz.pow_eq_one), eval_rev hz.pow_eq_one]
  exact h n z hz

theorem interpolant (ha : (p : ℤ_[p]) ∣ a) (h : Queue p a P) :
    ∃! w, Interpolates p a P w := by
  obtain ⟨v, hv, hi⟩ := unique_lift ha h
  refine ⟨-v, interpolates_iff.mpr (by simpa using hv.primitive), ?_⟩
  intro w hw
  have he := hi (-w) ((primitive_iff_lifts ha h _).mp (interpolates_iff.mp hw))
  exact neg_eq_iff_eq_neg.mp he

theorem interpolant_nonzero {w : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧}
    (ha : (p : ℤ_[p]) ∣ a) (ha' : a ≠ 0)
    (h : Queue p a P) {u : ℤ_[p]⟦X⟧} (he : FE p u P)
    (hn : ∃ n, ¬ omega p n ∣ P n) (hw : Interpolates p a P w) :
    w.1 ≠ 0 ∧ w.2 ≠ 0 ∧ w.1.order ≤ w.2.order + 1 ∧ w.2.order ≤ w.1.order + 1 := by
  obtain ⟨v, ⟨hv, hv'⟩, _⟩ := primitive_signed ha ha' h he.primitive hn
  have e : w = -v :=
    (interpolant ha h).unique hw (interpolates_iff.mpr (by simpa using hv))
  simpa [e, PowerSeries.order_neg] using hv'

theorem interpolant_sharp (ha : (p : ℤ_[p]) ∣ a) (ha' : a ≠ 0) :
    ∃ P w, Queue p a P ∧ FE p 1 P ∧ (¬ omega p 0 ∣ P 0) ∧ Interpolates p a P w ∧
      w.1.order = 1 ∧ w.2.order = 0 := by
  obtain ⟨Q, v, hq, he, hn, hv, hf, hg⟩ := optimal ha ha'
  refine ⟨Q, -v, hq, ?_, hn, interpolates_iff.mpr (by simpa using hv), ?_⟩
  · intro n z hz
    have e := eval_rev hz.pow_eq_one (Q (n + 1))
    rw [he] at e
    have ho : value z 1 = 1 := (evaluate z (root_small hz.pow_eq_one)).map_one
    rw [ho, one_mul, e]
  · simp [PowerSeries.order_neg, hf, hg]

theorem interpolant_trace_zero {w : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧} (h : Queue p 0 P)
    (hn : ∃ k, ¬ omega p (1 + 2 * k) ∣ P (1 + 2 * k))
    (hm : ∃ k, ¬ omega p (0 + 2 * k) ∣ P (0 + 2 * k))
    (hw : Interpolates p 0 P w) : w.1 ≠ 0 ∧ w.2 ≠ 0 := by
  obtain ⟨v, ⟨hv, hv'⟩, _⟩ := trace_zero h hn hm
  have e : w = -v :=
    (interpolant (dvd_zero _) h).unique hw (interpolates_iff.mpr (by simpa using hv))
  simpa [e] using hv'

end PadicInterpolant

end SignedReciprocity

/-! ## Part B: Uniform Cubic Transfer, `GL₂(ℂ_[p])`-Invariant Linear Independence (`≤ r + 3`),
    and Hensel Sharpness (`= 3`) -/

namespace SignedReciprocity.Cubic

open PowerSeries

variable {R : Type*} [CommRing R]

/-- Truncated 4-jet ring tracking the first four Taylor coefficients after `1 + X = exp(12 s)`. -/
@[ext] structure J (S : Type*) where
  b : S
  d : S
  e : S
  h : S

instance : Add (J R) := ⟨fun x y ↦ ⟨x.b + y.b, x.d + y.d, x.e + y.e, x.h + y.h⟩⟩
instance : Neg (J R) := ⟨fun x ↦ ⟨-x.b, -x.d, -x.e, -x.h⟩⟩
instance : Zero (J R) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (J R) := ⟨⟨1, 0, 0, 0⟩⟩
instance : Mul (J R) := ⟨fun x y ↦
  ⟨x.b * y.b,
   x.d * y.b + x.b * y.d,
   x.e * y.b + x.d * y.d + x.b * y.e,
   x.h * y.b + x.e * y.d + x.d * y.e + x.b * y.h⟩⟩

lemma jAdd (x y : J R) : x + y = ⟨x.b + y.b, x.d + y.d, x.e + y.e, x.h + y.h⟩ := rfl
lemma jNeg (x : J R) : -x = ⟨-x.b, -x.d, -x.e, -x.h⟩ := rfl
lemma jZero : (0 : J R) = ⟨0, 0, 0, 0⟩ := rfl
lemma jOne : (1 : J R) = ⟨1, 0, 0, 0⟩ := rfl
lemma jMul (x y : J R) : x * y =
    ⟨x.b * y.b,
     x.d * y.b + x.b * y.d,
     x.e * y.b + x.d * y.d + x.b * y.e,
     x.h * y.b + x.e * y.d + x.d * y.e + x.b * y.h⟩ := rfl

instance : CommRing (J R) := by
  apply CommRing.ofMinimalAxioms <;> intros <;> apply J.ext <;>
    simp only [jAdd, jMul, jNeg, jZero, jOne] <;> ring

def con : R →+* J R where
  toFun a := ⟨a, 0, 0, 0⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' a b := by apply J.ext <;> first | rfl | exact (add_zero _).symm
  map_mul' a b := by
    change (⟨a * b, 0, 0, 0⟩ : J R) =
      ⟨a * b, 0 * b + a * 0, 0 * b + 0 * 0 + a * 0, 0 * b + 0 * 0 + 0 * 0 + a * 0⟩
    simp

def aug (f : R⟦X⟧) : J R :=
  ⟨constantCoeff f, 12 * coeff 1 f,
    72 * coeff 1 f + 144 * coeff 2 f,
    288 * coeff 1 f + 1728 * coeff 2 f + 1728 * coeff 3 f⟩

lemma aug_mul (f g : R⟦X⟧) : aug (f * g) = aug f * aug g := by
  have e₂ : coeff 2 (f * g) = coeff 2 f * constantCoeff g + coeff 1 f * coeff 1 g +
      constantCoeff f * coeff 2 g := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i f * coeff j g)]
    norm_num [Finset.sum_range_succ, coeff_zero_eq_constantCoeff]
    ring
  have e₃ : coeff 3 (f * g) = coeff 3 f * constantCoeff g + coeff 2 f * coeff 1 g +
      coeff 1 f * coeff 2 g + constantCoeff f * coeff 3 g := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i f * coeff j g)]
    norm_num [Finset.sum_range_succ, coeff_zero_eq_constantCoeff]
    ring
  apply J.ext <;> simp only [aug, jMul, map_mul, coeff_one_mul, e₂, e₃] <;> ring

def take : R⟦X⟧ →+* J R where
  toFun := aug
  map_one' := by simp [aug, coeff_one, jOne]
  map_zero' := by simp [aug, jZero]
  map_add' f g := by
    apply J.ext <;> simp only [aug, jAdd, map_add] <;> ring
  map_mul' := aug_mul

lemma con_def (a : R) : con a = ⟨a, 0, 0, 0⟩ := rfl
lemma take_def (f : R⟦X⟧) : take f = aug f := rfl

lemma take_C (a : R) : take (C a) = con a := by
  simp [take_def, aug, con_def]

def ex (b : R) : J R := ⟨1, 12 * b, 72 * b ^ 2, 288 * b ^ 3⟩

lemma ex_add (a b : R) : ex (a + b) = ex a * ex b := by
  apply J.ext <;> simp only [ex, jMul] <;> ring

lemma ex_zero : ex (0 : R) = 1 := by simp [ex, jOne]

lemma ex_pow (b : R) (n : ℕ) : ex b ^ n = ex (b * (n : R)) := by
  induction n with
  | zero => simp [ex_zero]
  | succ n ih => rw [pow_succ, ih, ← ex_add, Nat.cast_succ, mul_add, mul_one]

lemma take_x : take (1 + X : R⟦X⟧) = ex 1 := by
  simp [take_def, aug, ex, coeff_one, coeff_X]

lemma take_inv : take (rev (1 + X) : R⟦X⟧) = ex (-1) := by
  have e := congrArg take (rev_x (R := R))
  rw [map_mul, take_x, map_one] at e
  exact (left_inv_eq_right_inv (by rw [← ex_add, neg_add_cancel, ex_zero]) e).symm

def factor (q t : R) : J R :=
  ⟨q, 6 * q * (q - 1) * t, 12 * q * (q - 1) * (2 * q - 1) * t ^ 2,
   72 * q ^ 2 * (q - 1) ^ 2 * t ^ 3⟩

lemma sum_ex (b : R) (n : ℕ) :
    (∑ i ∈ Finset.range n, ex (b * (i : R))) = factor (n : R) b := by
  induction n with
  | zero => simp [factor, jZero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    apply J.ext <;> simp only [factor, ex, jAdd] <;> ring

lemma take_geom (p n : ℕ) :
    take (geom (R := R) p n) = factor (p : R) (n : R) := by
  rw [geom, map_sum, ← sum_ex]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_pow, take_x, ex_pow, one_mul, Nat.cast_mul]

lemma take_rev_geom (p n : ℕ) :
    take (rev (geom (R := R) p n)) = factor (p : R) (-(n : R)) := by
  rw [geom, map_sum, map_sum, ← sum_ex]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_pow, map_pow, take_inv, ex_pow, neg_one_mul, Nat.cast_mul, neg_mul]

lemma take_norm_dvd (p n : ℕ) :
    con ((p : R) ^ n) ∣ take (geom (R := R) (p ^ n) 1) := by
  rw [take_geom, Nat.cast_pow, Nat.cast_one]
  let q := (p : R) ^ n
  refine ⟨⟨1, 6 * (q - 1), 12 * (q - 1) * (2 * q - 1), 72 * q * (q - 1) ^ 2⟩, ?_⟩
  apply J.ext <;> simp only [factor, con_def, jMul, q] <;> ring

lemma con_dvd (q : R) (x : J R) (h : con q ∣ x) :
    q ∣ x.b ∧ q ∣ x.d ∧ q ∣ x.e ∧ q ∣ x.h := by
  obtain ⟨u, rfl⟩ := h
  simp [con_def, jMul]

def ell (q a : R) : R := (q ^ 2 + q + 1) * ((q ^ 3 + 1) ^ 2 - a ^ 2 * q ^ 2)
def scale (q a : R) : R := gap q a * ell q a

def kappa (q a : R) : R :=
  -2 * a ^ 2 * q ^ 4 - 2 * a ^ 2 * q ^ 3 - 2 * a ^ 2 * q ^ 2 + q ^ 8 + q ^ 7 +
    2 * q ^ 6 + q ^ 5 + 5 * q ^ 4 + 2 * q ^ 3 + 2 * q ^ 2 + 2 * q + 2

def phi (q a : R) : R :=
  q * (q + 1) * (-a ^ 2 * q ^ 6 + 2 * a ^ 2 * q ^ 3 + 2 * a ^ 2 * q ^ 2 + q ^ 8 -
    3 * q ^ 7 + 2 * q ^ 6 - 3 * q ^ 5 - q ^ 4 - 4 * q ^ 3 - 2 * q - 2)

def l (q a : R) : R :=
  a ^ 2 * q ^ 4 + a ^ 2 * q ^ 3 + a ^ 2 * q ^ 2 - q ^ 6 + q ^ 5 - 3 * q ^ 4 - q ^ 2 - q - 1

def m (q a : R) : R :=
  a ^ 2 * q ^ 5 + a ^ 2 * q ^ 4 + a ^ 2 * q ^ 3 - q ^ 7 + q ^ 6 - 2 * q ^ 5 +
    q ^ 4 - q ^ 3 + 2 * q ^ 2 - 2 * q + 2

def v11 (q a t : R) : J R :=
  ⟨scale q a, 12 * ell q a * q * (q + 1) * t, 72 * ell q a * q ^ 2 * t ^ 2,
    144 * (kappa q a * q * (q + 1) + phi q a) * t ^ 3⟩

def v12 (q a t : R) : J R :=
  ⟨0, 12 * ell q a * a * t, 72 * ell q a * a * t ^ 2, 144 * kappa q a * a * t ^ 3⟩

def v21 (q a t : R) : J R :=
  ⟨0, -12 * ell q a * a * q ^ 2 * t, -72 * ell q a * a * q ^ 2 * t ^ 2,
    144 * (-kappa q a * a * q ^ 2 + a * q ^ 2 * (q ^ 2 - 1) * l q a) * t ^ 3⟩

def v22 (q a t : R) : J R :=
  ⟨scale q a, 12 * ell q a * (q + 1 - a ^ 2) * t, 72 * ell q a * (1 - a ^ 2) * t ^ 2,
    144 * (kappa q a * (q + 1 - a ^ 2) + phi q a + q * (q ^ 2 - 1) * m q a) * t ^ 3⟩

lemma E11 (q a t : R) :
    con a * v11 q a t - factor q t * v12 q a t =
      con a * v11 q a (t * q) + v21 q a (t * q) := by
  apply J.ext <;> simp only [sub_eq_add_neg, jAdd, jNeg, jMul, con_def, factor,
    v11, v12, v21, scale, gap, ell, kappa, phi, l] <;> ring

lemma E12 (q a t : R) :
    v11 q a t = con a * v12 q a (t * q) + v22 q a (t * q) := by
  apply J.ext <;> simp only [jAdd, jMul, con_def, v11, v12, v22, scale, gap, ell, kappa, phi, m] <;>
    ring

lemma E21 (q a t : R) :
    con a * v21 q a t - factor q t * v22 q a t =
      -factor q (-t) * v11 q a (t * q) := by
  apply J.ext <;> simp only [sub_eq_add_neg, jAdd, jNeg, jMul, con_def, factor,
    v11, v22, v21, scale, gap, ell, kappa, phi, l, m] <;> ring

lemma E22 (q a t : R) :
    v21 q a t = -factor q (-t) * v12 q a (t * q) := by
  apply J.ext <;> simp only [jNeg, jMul, factor, v21, v12, ell, kappa, l] <;> ring

def mix (q a t : R) (w z : J R × J R) : J R × J R :=
  (con (scale q a) * w.1 - z.1 * v11 q a t - z.2 * v21 q a t,
   con (scale q a) * w.2 - z.1 * v12 q a t - z.2 * v22 q a t)

lemma mix_step (q a t : R) (w z : J R × J R) :
    mix q a (t * q) (base (factor q t) (con a) w) (base (factor q (-t)) (con a) z) =
      base (factor q t) (con a) (mix q a t w z) := by
  apply Prod.ext
  · simp only [mix, base]
    linear_combination z.1 * E11 q a t + z.2 * E21 q a t
  · simp only [mix, base]
    linear_combination z.1 * E12 q a t + z.2 * E22 q a t

lemma tail_dvd (a b c d : R) : con d ∣ (⟨0, a * d, b * d ^ 2, c * d ^ 3⟩ : J R) := by
  refine ⟨⟨0, a, b * d, c * d ^ 2⟩, ?_⟩
  apply J.ext <;> simp only [con_def, jMul] <;> ring

lemma tail_dvd' (x a b c d : R) : con d ∣ (⟨x, a * d, b * d ^ 2, c * d ^ 3⟩ : J R) - con x := by
  convert tail_dvd a b c d using 1
  apply J.ext <;> simp [sub_eq_add_neg, jAdd, jNeg, con_def]

lemma mix_dvd (q a t : R) (w z : J R × J R)
    (h : Both (con t) (w - z)) : Both (con t) (mix q a t w z) := by
  have ha : con t ∣ v11 q a t - con (scale q a) := tail_dvd' _ _ _ _ _
  have hb : con t ∣ v12 q a t := tail_dvd _ _ _ _
  have hc : con t ∣ v21 q a t := tail_dvd _ _ _ _
  have hd : con t ∣ v22 q a t - con (scale q a) := tail_dvd' _ _ _ _ _
  constructor
  · convert dvd_sub (dvd_sub (dvd_mul_of_dvd_right h.1 (con (scale q a)))
      (dvd_mul_of_dvd_right ha z.1)) (dvd_mul_of_dvd_right hc z.2) using 1
    simp only [mix, Prod.fst_sub]; ring
  · convert dvd_sub (dvd_sub (dvd_mul_of_dvd_right h.2 (con (scale q a)))
      (dvd_mul_of_dvd_right hb z.1)) (dvd_mul_of_dvd_right hd z.2) using 1
    simp only [mix, Prod.snd_sub]; ring

def left (p : ℕ) (a : R) (w : R⟦X⟧ × R⟦X⟧) (n : ℕ) : J R × J R :=
  (take (walk p a w n).1, take (walk p a w n).2)

def right (p : ℕ) (a : R) (u : R⟦X⟧) (z : R⟦X⟧ × R⟦X⟧) (n : ℕ) : J R × J R :=
  (take (u * rev (walk p a z n).1), take (u * rev (walk p a z n).2))

lemma left_step (p : ℕ) (a : R) (w : R⟦X⟧ × R⟦X⟧) (n : ℕ) :
    left p a w (n + 1) = base (factor (p : R) ((p : R) ^ n)) (con a) (left p a w n) := by
  simp only [left, walk, map_sub, map_mul, take_C, take_geom, Nat.cast_pow, base]

lemma right_step (p : ℕ) (a : R) (u : R⟦X⟧) (z : R⟦X⟧ × R⟦X⟧) (n : ℕ) :
    right p a u z (n + 1) = base (factor (p : R) (-((p : R) ^ n))) (con a) (right p a u z n) := by
  simp only [right, walk, map_sub, map_mul, revC, take_C, take_rev_geom, Nat.cast_pow, base]
  apply Prod.ext
  · dsimp; ring
  · rfl

def Match (p : ℕ) (a : R) (u : R⟦X⟧) (w z : R⟦X⟧ × R⟦X⟧) : Prop :=
  ∀ n, geom (p ^ n) 1 ∣ (walk p a w n).2 - u * rev (walk p a z n).2

lemma match_dvd {p : ℕ} {a : R} {u : R⟦X⟧} {w z : R⟦X⟧ × R⟦X⟧}
    (h : Match p a u w z) (n : ℕ) :
    Both (con ((p : R) ^ n)) (left p a w n - right p a u z n) := by
  have aux (k : ℕ) := dvd_trans (take_norm_dvd (R := R) p k) (map_dvd take (h k))
  have h₀ := aux n
  have h₁ := aux (n + 1)
  rw [map_sub] at h₀
  rw [map_sub, walk, walk] at h₁
  exact ⟨dvd_trans (map_dvd con (pow_dvd_pow (p : R) (Nat.le_succ n))) h₁, h₀⟩

def proj (f : J R → R) (v : J R × J R) : R × R := (f v.1, f v.2)

def wedge (x y A B C D : R) : R := x ^ 2 * B + x * y * (D - A) - y ^ 2 * C

lemma wedge_id (x y t f g r s A B C D : R)
    (h₁ : t * f - r * A - s * C = 0) (h₂ : t * g - r * B - s * D = 0)
    (hw : x * g - y * f = 0) (hz : x * s - y * r = 0) :
    r * wedge x y A B C D = 0 ∧ s * wedge x y A B C D = 0 := by
  unfold wedge
  constructor
  · linear_combination x * y * h₁ - x ^ 2 * h₂ + x * t * hw - (x * D - y * C) * hz
  · linear_combination y ^ 2 * h₁ - x * y * h₂ + y * t * hw + (x * B - y * A) * hz

lemma J.cancel [IsDomain R] {x y : J R} (hx : x.b ≠ 0) (h : x * y = 0) : y = 0 := by
  have h₀ := congrArg J.b h
  have h₁ := congrArg J.d h
  have h₂ := congrArg J.e h
  have h₃ := congrArg J.h h
  simp [jMul, jZero, hx] at h₀
  simp [jMul, jZero, hx, h₀] at h₁
  simp [jMul, jZero, hx, h₀, h₁] at h₂
  simp [jMul, jZero, hx, h₀, h₁, h₂] at h₃
  exact J.ext h₀ h₁ h₂ h₃

lemma take_four {f : R⟦X⟧} (h : X ^ 4 ∣ f) : take f = 0 := by
  have he := X_pow_dvd_iff.mp h
  have h₀ := he 0 (by decide)
  rw [coeff_zero_eq_constantCoeff_apply] at h₀
  simp [take_def, aug, h₀, he 1 (by decide), he 2 (by decide), he 3 (by decide), jZero]

def obstruction (q a x y : R) : J R := wedge (con x) (con y)
  (v11 q a 1) (v12 q a 1) (v21 q a 1) (v22 q a 1)

def first (q a x y : R) : R := a * x ^ 2 + (1 - q ^ 2 - a ^ 2) * x * y + a * q ^ 2 * y ^ 2
def last (q a x y : R) : R := x * m q a - a * q * l q a * y

lemma obstruction_one (q a x y : R) :
    (obstruction q a x y).d = 12 * ell q a * first q a x y := by
  simp only [obstruction, wedge, sq, sub_eq_add_neg, jAdd, jMul, jNeg, con_def,
    v11, v12, v21, v22, first]
  ring

lemma obstruction_two (q a x y : R) :
    (obstruction q a x y).e = 72 * ell q a * first q a x y := by
  simp only [obstruction, wedge, sq, sub_eq_add_neg, jAdd, jMul, jNeg, con_def,
    v11, v12, v21, v22, first]
  ring

lemma obstruction_three (q a x y : R) :
    (obstruction q a x y).h =
      144 * (kappa q a * first q a x y + q * (q ^ 2 - 1) * y * last q a x y) := by
  simp only [obstruction, wedge, sq, sub_eq_add_neg, jAdd, jMul, jNeg, con_def,
    v11, v12, v21, v22, first, last]
  ring

def defect (q a : R) : R :=
  a ^ 2 * q * (l q a) ^ 2 + (1 - q ^ 2 - a ^ 2) * l q a * m q a + q * (m q a) ^ 2

lemma first_last (q a x y : R) :
    (m q a) ^ 2 * first q a x y - a * q * y ^ 2 * defect q a =
      (a * x * m q a + a ^ 2 * q * l q a * y + (1 - q ^ 2 - a ^ 2) * y * m q a) * last q a x y := by
  unfold first last defect
  ring

lemma defect_dvd {q a : R} (ha : q ∣ a) : q ^ 2 ∣ defect q a + 2 - 4 * q := by
  obtain ⟨b, rfl⟩ := ha
  have hl : ∃ t, l q (q * b) = -1 - q + q ^ 2 * t :=
    ⟨(q * b) ^ 2 * (q ^ 2 + q + 1) - q ^ 4 + q ^ 3 - 3 * q ^ 2 - 1, by unfold l; ring⟩
  have hm : ∃ s, m q (q * b) = 2 - 2 * q + q ^ 2 * s :=
    ⟨(q * b) ^ 2 * (q ^ 3 + q ^ 2 + q) - q ^ 5 + q ^ 4 - 2 * q ^ 3 + q ^ 2 - q + 2, by
      unfold m; ring⟩
  let L := l q (q * b)
  let M := m q (q * b)
  obtain ⟨t, ht⟩ := hl
  obtain ⟨s, hs⟩ := hm
  refine ⟨b ^ 2 * q * L ^ 2 - (1 + b ^ 2) * L * M + 2 + t * M + (-1 - q) * s +
      (-2 + q * s) * (M + 2), ?_⟩
  dsimp [L, M, defect]
  rw [ht, hs]
  ring

def RankTwo (w : R⟦X⟧ × R⟦X⟧) (r : ℕ) : Prop :=
  (∀ i < r, coeff i w.1 = 0 ∧ coeff i w.2 = 0) ∧
  ∃ j : ℕ, j ≤ 3 ∧
    coeff r w.1 * coeff (r + j) w.2 ≠ coeff r w.2 * coeff (r + j) w.1

lemma RankTwo.bound {K : Type*} [CommRing K] [IsDomain K]
    (ι : R →+* K) (hi : Function.Injective ι)
    {f g : R⟦X⟧} {r : ℕ} (hr : RankTwo (f, g) r) (A B : K) (hn : A ≠ 0 ∨ B ≠ 0) :
    (C A * PowerSeries.map ι f + C B * PowerSeries.map ι g).order ≤ ↑(r + 3) := by
  obtain ⟨j, hj, h⟩ := hr.2
  have ht := hi.ne h
  dsimp only at ht
  rw [map_mul, map_mul] at ht
  have hk := sub_ne_zero.mpr ht
  by_contra! he
  have hh := coeff_of_lt_order (φ := C A * PowerSeries.map ι f + C B * PowerSeries.map ι g)
  have he₀ := hh r (lt_of_le_of_lt (by exact_mod_cast Nat.le_add_right r 3) he)
  have he₁ := hh (r + j) (lt_of_le_of_lt (by exact_mod_cast Nat.add_le_add_left hj r) he)
  simp only [map_add, coeff_C_mul, coeff_map] at he₀ he₁
  rcases hn with hA | hB
  · apply mul_ne_zero hA hk
    linear_combination ι (coeff (r + j) g) * he₀ - ι (coeff r g) * he₁
  · apply mul_ne_zero hB hk
    linear_combination ι (coeff r f) * he₁ - ι (coeff (r + j) f) * he₀

section PadicCubic

variable {p : ℕ} [Fact p.Prime] {a : ℤ_[p]}

lemma clear_proj (ha : (p : ℤ_[p]) ∣ a) (f : J ℤ_[p] → ℤ_[p])
    (hf : ∀ x : J ℤ_[p], ∀ d : ℤ_[p], con d ∣ x → d ∣ f x)
    (v : ℕ → J ℤ_[p] × J ℤ_[p])
    (hv : ∀ n, proj f (v (n + 1)) = base (p : ℤ_[p]) a (proj f (v n)))
    (hd : ∀ n, Both (con ((p : ℤ_[p]) ^ n)) (v n)) (n : ℕ) :
    f (v n).1 = 0 ∧ f (v n).2 = 0 := by
  have he : ∀ k, proj f (v k) = 0 := by
    intro k
    induction k with
    | zero =>
      exact recover (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) ha (separated p)
        (fun i ↦ proj f (v i)) hv
        (fun i ↦ ⟨hf _ _ (hd i).1, hf _ _ (hd i).2⟩)
    | succ k ih => simp [hv, ih, base]
  exact ⟨congrArg Prod.fst (he n), congrArg Prod.snd (he n)⟩

lemma recover_four (ha : (p : ℤ_[p]) ∣ a) (v : ℕ → J ℤ_[p] × J ℤ_[p])
    (hv : ∀ n, v (n + 1) = base (factor (p : ℤ_[p]) ((p : ℤ_[p]) ^ n)) (con a) (v n))
    (hd : ∀ n, Both (con ((p : ℤ_[p]) ^ n)) (v n)) : v 0 = 0 := by
  have hb := clear_proj ha J.b (fun x q h ↦ (con_dvd q x h).1) v (by
    intro n; rw [hv]
    simp only [proj, base, sub_eq_add_neg, jAdd, jNeg, jMul, con_def, factor]) hd
  have hd' := clear_proj ha J.d (fun x q h ↦ (con_dvd q x h).2.1) v (by
    intro n; rw [hv]
    simp [proj, base, sub_eq_add_neg, jAdd, jNeg, jMul, con_def, factor, (hb n).2]) hd
  have he := clear_proj ha J.e (fun x q h ↦ (con_dvd q x h).2.2.1) v (by
    intro n; rw [hv]
    simp [proj, base, sub_eq_add_neg, jAdd, jNeg, jMul, con_def, factor, (hb n).2, (hd' n).2]) hd
  have hh := clear_proj ha J.h (fun x q h ↦ (con_dvd q x h).2.2.2) v (by
    intro n; rw [hv]
    simp [proj, base, sub_eq_add_neg, jAdd, jNeg, jMul, con_def, factor, (hb n).2, (hd' n).2,
      (he n).2]) hd
  exact Prod.ext (J.ext (hb 0).1 (hd' 0).1 (he 0).1 (hh 0).1)
    (J.ext (hb 0).2 (hd' 0).2 (he 0).2 (hh 0).2)

theorem transfer {u : ℤ_[p]⟦X⟧} {w z : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧}
    (ha : (p : ℤ_[p]) ∣ a) (hw : Match p a u w z) :
    mix (p : ℤ_[p]) a 1 (take w.1, take w.2)
      (take (u * rev z.1), take (u * rev z.2)) = 0 := by
  let v n := mix (p : ℤ_[p]) a ((p : ℤ_[p]) ^ n) (left p a w n) (right p a u z n)
  have h := recover_four ha v (by
    intro n; simp only [v, pow_succ, left_step, right_step, mix_step])
    (fun n ↦ mix_dvd _ _ _ _ _ (match_dvd hw n))
  simpa only [v, pow_zero, left, right, walk] using h

lemma transfer_wedge {u : ℤ_[p]⟦X⟧} {w : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧}
    (ha : (p : ℤ_[p]) ∣ a) (hw : System p a u w)
    (hv : vals w ≠ 0) (x y : ℤ_[p]) (h : X ^ 4 ∣ C x * w.2 - C y * w.1) :
    obstruction (p : ℤ_[p]) a x y = 0 := by
  have hm := transfer ha (show Match p a u w w from hw)
  have hr := take_four h
  rw [map_sub, map_mul, map_mul, take_C, take_C] at hr
  have hh : X ^ 4 ∣ rev (C x * w.2 - C y * w.1) := by
    apply dvd_trans _ (map_dvd rev h)
    rw [map_pow, revX, mul_pow]
    exact dvd_mul_right _ _
  have hs := take_four (dvd_mul_of_dvd_right hh u)
  rw [map_sub, map_mul rev, map_mul rev, revC, revC, mul_sub,
    mul_left_comm u, mul_left_comm u, map_sub, map_mul take (C x), map_mul take (C y),
    take_C, take_C] at hs
  have ho := wedge_id (con x) (con y) (con (scale (p : ℤ_[p]) a))
    (take w.1) (take w.2) (take (u * rev w.1)) (take (u * rev w.2))
    (v11 (p : ℤ_[p]) a 1) (v12 (p : ℤ_[p]) a 1)
    (v21 (p : ℤ_[p]) a 1) (v22 (p : ℤ_[p]) a 1)
    (congrArg Prod.fst hm) (congrArg Prod.snd hm) hr hs
  have hu := (system_jet (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    ha (separated p) hw hv).1
  by_cases hb : constantCoeff w.1 = 0
  · refine J.cancel ?_ ho.2
    change constantCoeff (u * rev w.2) ≠ 0
    rw [map_mul, hu, one_mul, (rev_low _).1]
    exact fun he ↦ hv (Prod.ext hb he)
  · refine J.cancel ?_ ho.1
    change constantCoeff (u * rev w.1) ≠ 0
    rwa [map_mul, hu, one_mul, (rev_low _).1]

lemma defect_ne (ha : (p : ℤ_[p]) ∣ a) : defect (p : ℤ_[p]) a ≠ 0 := by
  intro h
  have he := defect_dvd ha
  rw [h, zero_add] at he
  have h' : (p : ℤ_[p]) ^ 2 ∣ ((2 - 4 * (p : ℤ) : ℤ) : ℤ_[p]) := by push_cast; exact he
  rw [PadicInt.pow_p_dvd_int_iff] at h'
  have hd : (p : ℤ) ∣ 2 := by
    convert dvd_add (dvd_trans (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)) h')
      (dvd_mul_left (p : ℤ) 4) using 1
    ring
  have hp := (Fact.out : p.Prime).two_le
  have he₂ : (p : ℤ) ≤ 2 := Int.le_of_dvd (by decide) hd
  have he₃ : p = 2 := by omega
  subst p
  norm_num at h'

lemma constants (ha : (p : ℤ_[p]) ∣ a) :
    ell (p : ℤ_[p]) a ≠ 0 ∧ gap (p : ℤ_[p]) a ≠ 0 ∧ (p : ℤ_[p]) ^ 2 - 1 ≠ 0 := by
  have er : PadicInt.toZMod a = 0 := by
    rwa [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton]
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have he := congrArg PadicInt.toZMod h <;>
    simp [ell, gap, er] at he

lemma no_line (ha : (p : ℤ_[p]) ∣ a) (ha' : a ≠ 0) (x y : ℤ_[p])
    (h : obstruction (p : ℤ_[p]) a x y = 0) : x = 0 ∧ y = 0 := by
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h₁ := congrArg J.d h
  rw [obstruction_one] at h₁
  have hh : first (p : ℤ_[p]) a x y = 0 :=
    (mul_eq_zero.mp h₁).resolve_left (mul_ne_zero (by norm_num) (constants ha).1)
  suffices hy : y = 0 by
    rw [hy] at hh
    simp [first, ha'] at hh
    exact ⟨hh, hy⟩
  by_contra hy
  have h₃ := congrArg J.h h
  rw [obstruction_three, hh, mul_zero, zero_add] at h₃
  have hl : last (p : ℤ_[p]) a x y = 0 := by
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_left (by norm_num))).resolve_left
      (mul_ne_zero (mul_ne_zero hp (constants ha).2.2) hy)
  have hk := first_last (p : ℤ_[p]) a x y
  rw [hh, hl, mul_zero, mul_zero, zero_sub, neg_eq_zero] at hk
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha' hp) (pow_ne_zero 2 hy)) (defect_ne ha) hk

lemma sep_four {u : ℤ_[p]⟦X⟧} {w : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧}
    (ha : (p : ℤ_[p]) ∣ a) (ha' : a ≠ 0)
    (h : System p a u w) (hv : vals w ≠ 0) (x y : ℤ_[p])
    (hd : X ^ 4 ∣ C x * w.2 - C y * w.1) : x = 0 ∧ y = 0 :=
  no_line ha ha' x y (transfer_wedge ha h hv x y hd)

lemma sep_rank {u : ℤ_[p]⟦X⟧} {w : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧}
    (ha : (p : ℤ_[p]) ∣ a) (ha' : a ≠ 0)
    (h : System p a u w) (hv : vals w ≠ 0) :
    ∃ j : ℕ, j ≤ 3 ∧
    constantCoeff w.1 * coeff j w.2 ≠ constantCoeff w.2 * coeff j w.1 := by
  by_contra! hh
  apply hv
  have he : X ^ 4 ∣ C (constantCoeff w.1) * w.2 - C (constantCoeff w.2) * w.1 := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [map_sub, coeff_C_mul, coeff_C_mul, hh i (by omega), sub_self]
  have e := sep_four ha ha' h hv _ _ he
  exact Prod.ext e.1 e.2

theorem four {u : ℤ_[p]⟦X⟧} {w : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧}
    (ha : (p : ℤ_[p]) ∣ a) (ha' : a ≠ 0)
    (h : System p a u w) (hn : w.1 ≠ 0 ∨ w.2 ≠ 0) : ∃ r, RankTwo w r := by
  obtain ⟨f, g⟩ := w
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨r, b, c, rfl, rfl, hv, hs⟩ := strip hp h hn
  obtain ⟨j, hj, he⟩ := sep_rank ha ha' hs hv
  refine ⟨r, ?_, j, hj, ?_⟩
  · intro i hi
    exact ⟨X_pow_dvd_iff.mp (dvd_mul_right _ _) i hi, X_pow_dvd_iff.mp (dvd_mul_right _ _) i hi⟩
  · have hc (x : ℤ_[p]⟦X⟧) : coeff r (X ^ r * x) = constantCoeff x := by
      simpa using coeff_X_pow_mul x r 0
    dsimp only
    rw [add_comm r j, hc, hc, coeff_X_pow_mul, coeff_X_pow_mul]
    exact he

theorem rank_two {P : ℕ → ℤ_[p]⟦X⟧} {u : ℤ_[p]⟦X⟧} {w : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧}
    (ha : (p : ℤ_[p]) ∣ a) (ha' : a ≠ 0) (h : Queue p a P)
    (he : FE p u P) (hn : ∃ n, ¬ omega p n ∣ P n) (hw : Interpolates p a P w) :
    ∃ r, RankTwo w r := by
  have hl := (primitive_iff_lifts ha h _).mp (interpolates_iff.mp hw)
  have hs := lift_system (u := u) hl (fun i ↦ ((h.transform u).propagate he.primitive i).1)
  have hh : System p a u w := by
    intro n
    have ht := hs n
    simp only [Reciprocal, walk_neg, Prod.snd_neg, map_neg, mul_neg,
      ← neg_sub'] at ht
    simpa [Reciprocal] using (dvd_neg.mpr ht)
  exact four ha ha' hh (Or.inl (interpolant_nonzero ha ha' h he hn hw).1)

lemma eigen (ha : (p : ℤ_[p]) ∣ a) : ∃ y, first (p : ℤ_[p]) a 1 y = 0 := by
  let b := 1 - (p : ℤ_[p]) ^ 2 - a ^ 2
  have hb : ‖b‖ = 1 := by
    apply PadicInt.isUnit_iff.mp
    by_contra h
    have hd := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp h)
    have hp : (p : ℤ_[p]) ∣ 1 := by
      convert dvd_add (dvd_add hd (dvd_pow_self (p : ℤ_[p]) (by decide : 2 ≠ 0)))
        (dvd_trans ha (dvd_pow_self a (by decide : 2 ≠ 0))) using 1
      unfold b; ring
    exact (show ¬ IsUnit (p : ℤ_[p]) from PadicInt.p_nonunit) (isUnit_of_dvd_one hp)
  let F : Polynomial ℤ_[p] := Polynomial.C a + Polynomial.C b * Polynomial.X +
    Polynomial.C (a * (p : ℤ_[p]) ^ 2) * Polynomial.X ^ 2
  have h₀ : ‖F.aeval (0 : ℤ_[p])‖ < ‖F.derivative.aeval (0 : ℤ_[p])‖ ^ 2 := by
    simpa [F, Polynomial.derivative_mul, hb] using (PadicInt.norm_lt_one_iff_dvd a).mpr ha
  obtain ⟨y, hy, _⟩ := hensels_lemma h₀
  exact ⟨y, by simpa [F, first, b] using hy⟩

lemma cubic_order {f : ℤ_[p]⟦X⟧} {s : ℤ_[p]} (hs : s ≠ 0)
    (h₀ : (con s * take f).b = 0) (h₁ : (con s * take f).d = 0)
    (h₂ : (con s * take f).e = 0) (hn : con s * take f ≠ 0) :
    f.order = 3 := by
  have hc : constantCoeff f = 0 := by
    simpa [con_def, take_def, aug, jMul, hs] using h₀
  have hd : coeff 1 f = 0 := by
    simp [con_def, take_def, aug, jMul, hs] at h₁; exact h₁
  have he : coeff 2 f = 0 := by
    simp [con_def, take_def, aug, jMul, hs, hd] at h₂; exact h₂
  have hh : coeff 3 f ≠ 0 := by
    intro h; apply hn
    simp [take_def, aug, hc, hd, he, h, jZero, jMul]
  have h3 : f.order = (↑(3 : ℕ) : ℕ∞) := by
    apply order_eq_nat.mpr
    refine ⟨hh, ?_⟩
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl
    · rwa [coeff_zero_eq_constantCoeff_apply]
    · exact hd
    · exact he
  exact h3

lemma symmetric_jet {w : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧} (ha : (p : ℤ_[p]) ∣ a) (y : ℤ_[p])
    (hw : Match p a 1 (w - (C 1, C y)) (C 1, C y)) :
    con (scale (p : ℤ_[p]) a) * take (w.2 - C y * w.1) = obstruction (p : ℤ_[p]) a 1 y := by
  have hr := transfer ha hw
  simp only [Prod.fst_sub, Prod.snd_sub, one_mul, revC, map_sub, take_C, map_one] at hr
  have he₁ := congrArg Prod.fst hr
  have he₂ := congrArg Prod.snd hr
  simp only [mix, Prod.fst_zero, Prod.snd_zero] at he₁ he₂
  rw [map_sub, map_mul, take_C]
  simp only [obstruction, wedge, map_one]
  linear_combination he₂ - con y * he₁

lemma optimal_order {w : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧} (ha : (p : ℤ_[p]) ∣ a) (ha' : a ≠ 0)
    (y : ℤ_[p]) (hy : first (p : ℤ_[p]) a 1 y = 0)
    (hw : Match p a 1 (w - (C 1, C y)) (C 1, C y)) :
    (w.2 - C y * w.1).order = 3 := by
  have hs : scale (p : ℤ_[p]) a ≠ 0 := mul_ne_zero (constants ha).2.1 (constants ha).1
  apply cubic_order hs
  · rw [symmetric_jet ha y hw]
    simp [obstruction, wedge, con_def, jMul, jAdd, sub_eq_add_neg, jNeg, v11, v12, v21, v22]
  · rw [symmetric_jet ha y hw, obstruction_one, hy, mul_zero]
  · rw [symmetric_jet ha y hw, obstruction_two, hy, mul_zero]
  · rw [symmetric_jet ha y hw]
    exact fun h ↦ one_ne_zero (no_line ha ha' 1 y h).1

/-- Sharpness of the cubic order bound `r + 3` on reciprocal queues for every prime `p` and
every nonzero `a ∈ p ℤ_[p]`. -/
theorem sharp (ha : (p : ℤ_[p]) ∣ a) (ha' : a ≠ 0) :
    ∃ (Q : ℕ → ℤ_[p]⟦X⟧) (v : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧) (y : ℤ_[p]),
      Queue p a Q ∧ FE p 1 Q ∧ (¬ omega p 1 ∣ Q 1) ∧ Interpolates p a Q v ∧
      v.1.order = 0 ∧ (v.2 - C y * v.1).order = 3 := by
  obtain ⟨y, hy⟩ := eigen ha
  let b : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧ := (C 1, C y)
  let S (n : ℕ) := (walk p a b n).2
  let Q (n : ℕ) := S n - (-1) * rev (S n)
  have hq : Queue p a Q := (show Queue p a S from walk_queue _).transform (-1)
  obtain ⟨v, hv⟩ := lift_exists hq
  have he : constantCoeff (Q 1) = 2 := by
    rw [← one_add_one_eq_two]
    simp [Q, S, b, walk]
  have hn : ¬ omega p 1 ∣ Q 1 := by
    intro hh
    have h := omega_const hh
    rw [he] at h
    norm_num at h
  have hm : Match p a 1 (v - b) b := by
    intro n
    have h := hv n
    rw [omega_geom] at h
    apply dvd_trans (dvd_mul_left _ _) at h
    rw [walk_sub, Prod.snd_sub, one_mul]
    convert h using 1
    unfold Q S; ring
  refine ⟨Q, -v, y, hq, ?_, hn, interpolates_iff.mpr (by simpa using hv.primitive), ?_, ?_⟩
  · intro n z hz
    have hr (k : ℕ) : rev (Q k) = Q k := by simp [Q, rev_twice, add_comm]
    have e := eval_rev hz.pow_eq_one (Q (n + 1))
    rw [hr] at e
    have ho : value z 1 = 1 := (evaluate z (root_small hz.pow_eq_one)).map_one
    rw [ho, one_mul, e]
  · rw [Prod.fst_neg, order_neg]
    by_contra hz
    have hh := omega_const (hv 1)
    rw [map_sub, he] at hh
    have eg : constantCoeff v.1 = 2 := sub_eq_zero.mp hh
    rw [order_ne_zero_iff_constCoeff_eq_zero.mp hz] at eg
    norm_num at eg
  · rw [Prod.fst_neg, Prod.snd_neg, mul_neg,
      show -v.2 - -(C y * v.1) = -(v.2 - C y * v.1) by ring, order_neg]
    exact optimal_order ha ha' y hy hm

/-- **Uniform `ℂ_[p]`-Linear Independence and `r + 3` Order Bound**:
for every prime `p`, every nonzero `a ∈ p ℤ_[p]`, and every nonzero reciprocal queue `P`, its
unique signed interpolant `w = (L^♯, L^♭)` satisfies `ord_X(A L^♯ + B L^♭) ≤ r + 3` for all
`(A, B) ∈ ℂ_[p]² \ {(0, 0)}`. -/
theorem independent {P : ℕ → ℤ_[p]⟦X⟧} {u : ℤ_[p]⟦X⟧} {w : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧}
    (ha : (p : ℤ_[p]) ∣ a) (ha' : a ≠ 0) (h : Queue p a P)
    (he : FE p u P) (hn : ∃ n, ¬ omega p n ∣ P n) (hw : Interpolates p a P w) :
    ∃ r, RankTwo w r ∧ ∀ A B : ℂ_[p], (A ≠ 0 ∨ B ≠ 0) →
      (C A * PowerSeries.map (includeZ p) w.1 +
       C B * PowerSeries.map (includeZ p) w.2).order ≤ ↑(r + 3) := by
  obtain ⟨r, hr⟩ := rank_two ha ha' h he hn hw
  have hi : Function.Injective (includeZ p) := by
    intro x y he
    have hh := (algebraMap ℚ_[p] ℂ_[p]).injective he
    exact Subtype.ext hh
  exact ⟨r, hr, RankTwo.bound (includeZ p) hi hr⟩

end PadicCubic

end SignedReciprocity.Cubic

/-! ## Part C: Two-Row Mixed-Sign Determinant Nonvanishing (`W^♯ Z^♭ + W^♭ Z^♯ ≠ 0`) for
    Adachi's 2-adic Conjecture 2.21 at Split Primes (`p ∈ {2, 3}`, `a = ±p`) -/

namespace SignedReciprocity.TwoRowMixedSign

open PowerSeries SignedReciprocity

private lemma zmod3_unit_add_sq_ne_zero :
    ∀ u v : ZMod 3, IsUnit u → IsUnit v → u ^ 2 + v ^ 2 ≠ 0 := by
  decide

lemma padicInt_add_sq_eq_zero_of_two_or_three {p : ℕ} [Fact p.Prime]
    (hp23 : p = 2 ∨ p = 3) {x y : ℤ_[p]} (hxy : x ^ 2 + y ^ 2 = 0) :
    x = 0 ∧ y = 0 := by
  by_cases hx : x = 0
  · subst hx
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      sq_eq_zero_iff] at hxy
    exact ⟨rfl, hxy⟩
  · by_cases hy : y = 0
    · subst hy
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        sq_eq_zero_iff] at hxy
      exact ⟨hxy, rfl⟩
    · exfalso
      let ux : ℤ_[p]ˣ := x.unitCoeff hx
      let uy : ℤ_[p]ˣ := y.unitCoeff hy
      let kx : ℕ := x.valuation
      let ky : ℕ := y.valuation
      have hxk : x = (ux : ℤ_[p]) * (p : ℤ_[p]) ^ kx := PadicInt.unitCoeff_spec hx
      have hyk : y = (uy : ℤ_[p]) * (p : ℤ_[p]) ^ ky := PadicInt.unitCoeff_spec hy
      have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      have hval_eq : kx = ky := by
        rcases lt_trichotomy kx ky with hlt | heq | hgt
        · exfalso
          obtain ⟨d, hd⟩ : ∃ d : ℕ, ky = kx + (d + 1) := ⟨ky - kx - 1, by omega⟩
          have hpk_ne : ((p : ℤ_[p]) ^ kx) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero kx hp_ne)
          have hrel : (ux : ℤ_[p]) ^ 2 +
              (p : ℤ_[p]) * ((p : ℤ_[p]) ^ (2 * d + 1) * (uy : ℤ_[p]) ^ 2) = 0 := by
            apply mul_left_cancel₀ hpk_ne
            calc ((p : ℤ_[p]) ^ kx) ^ 2 *
                  ((ux : ℤ_[p]) ^ 2 + (p : ℤ_[p]) * ((p : ℤ_[p]) ^ (2 * d + 1) * (uy : ℤ_[p]) ^ 2))
                = ((ux : ℤ_[p]) * (p : ℤ_[p]) ^ kx) ^ 2 +
                    ((uy : ℤ_[p]) * (p : ℤ_[p]) ^ (kx + (d + 1))) ^ 2 := by ring
              _ = x ^ 2 + y ^ 2 := by rw [← hd, ← hxk, ← hyk]
              _ = 0 := hxy
              _ = ((p : ℤ_[p]) ^ kx) ^ 2 * 0 := (mul_zero _).symm
          let ψ : ℤ_[p] →+* ZMod p := PadicInt.toZMod
          have hmod := congrArg ψ hrel
          rw [map_add, map_pow, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero,
            map_zero] at hmod
          exact (ux.isUnit.map ψ).ne_zero (sq_eq_zero_iff.mp hmod)
        · exact heq
        · exfalso
          obtain ⟨d, hd⟩ : ∃ d : ℕ, kx = ky + (d + 1) := ⟨kx - ky - 1, by omega⟩
          have hpk_ne : ((p : ℤ_[p]) ^ ky) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero ky hp_ne)
          have hrel : (p : ℤ_[p]) * ((p : ℤ_[p]) ^ (2 * d + 1) * (ux : ℤ_[p]) ^ 2) +
              (uy : ℤ_[p]) ^ 2 = 0 := by
            apply mul_left_cancel₀ hpk_ne
            calc ((p : ℤ_[p]) ^ ky) ^ 2 *
                  ((p : ℤ_[p]) * ((p : ℤ_[p]) ^ (2 * d + 1) * (ux : ℤ_[p]) ^ 2) + (uy : ℤ_[p]) ^ 2)
                = ((ux : ℤ_[p]) * (p : ℤ_[p]) ^ (ky + (d + 1))) ^ 2 +
                    ((uy : ℤ_[p]) * (p : ℤ_[p]) ^ ky) ^ 2 := by ring
              _ = x ^ 2 + y ^ 2 := by rw [← hd, ← hxk, ← hyk]
              _ = 0 := hxy
              _ = ((p : ℤ_[p]) ^ ky) ^ 2 * 0 := (mul_zero _).symm
          let ψ : ℤ_[p] →+* ZMod p := PadicInt.toZMod
          have hmod := congrArg ψ hrel
          rw [map_add, map_pow, map_mul, map_natCast, ZMod.natCast_self, zero_mul, zero_add,
            map_zero] at hmod
          exact (uy.isUnit.map ψ).ne_zero (sq_eq_zero_iff.mp hmod)
      have hpk_ne : ((p : ℤ_[p]) ^ kx) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero kx hp_ne)
      have hunit_sq : (ux : ℤ_[p]) ^ 2 + (uy : ℤ_[p]) ^ 2 = 0 := by
        apply mul_left_cancel₀ hpk_ne
        calc ((p : ℤ_[p]) ^ kx) ^ 2 * ((ux : ℤ_[p]) ^ 2 + (uy : ℤ_[p]) ^ 2)
            = ((ux : ℤ_[p]) * (p : ℤ_[p]) ^ kx) ^ 2 +
                ((uy : ℤ_[p]) * (p : ℤ_[p]) ^ kx) ^ 2 := by ring
          _ = ((ux : ℤ_[p]) * (p : ℤ_[p]) ^ kx) ^ 2 +
                ((uy : ℤ_[p]) * (p : ℤ_[p]) ^ ky) ^ 2 := by rw [hval_eq]
          _ = x ^ 2 + y ^ 2 := by rw [← hxk, ← hyk]
          _ = 0 := hxy
          _ = ((p : ℤ_[p]) ^ kx) ^ 2 * 0 := (mul_zero _).symm
      rcases hp23 with rfl | rfl
      · let φ : ℤ_[2] →+* ZMod (2 ^ 2) := PadicInt.toZModPow 2
        have hxu : IsUnit (φ (ux : ℤ_[2])) := ux.isUnit.map φ
        have hyu : IsUnit (φ (uy : ℤ_[2])) := uy.isUnit.map φ
        have hmod := congrArg φ hunit_sq
        rw [map_add, map_pow, map_pow, map_zero] at hmod
        exact (by decide : ∀ u v : ZMod (2 ^ 2), IsUnit u → IsUnit v → u ^ 2 + v ^ 2 ≠ 0)
          _ _ hxu hyu hmod
      · let φ : ℤ_[3] →+* ZMod 3 := PadicInt.toZMod
        have hxu : IsUnit (φ (ux : ℤ_[3])) := ux.isUnit.map φ
        have hyu : IsUnit (φ (uy : ℤ_[3])) := uy.isUnit.map φ
        have hmod := congrArg φ hunit_sq
        rw [map_add, map_pow, map_pow, map_zero] at hmod
        exact zmod3_unit_add_sq_ne_zero _ _ hxu hyu hmod

lemma padicInt_sq_add_p_sq_mul_sq_ne_zero {p : ℕ} [Fact p.Prime]
    (hp23 : p = 2 ∨ p = 3) {b₁ b₂ : ℤ_[p]} (hb : b₁ ≠ 0 ∨ b₂ ≠ 0) :
    b₁ ^ 2 + (p : ℤ_[p]) ^ 2 * b₂ ^ 2 ≠ 0 := by
  intro h0
  have hsum : b₁ ^ 2 + ((p : ℤ_[p]) * b₂) ^ 2 = 0 := by
    calc b₁ ^ 2 + ((p : ℤ_[p]) * b₂) ^ 2 = b₁ ^ 2 + (p : ℤ_[p]) ^ 2 * b₂ ^ 2 := by ring
      _ = 0 := h0
  obtain ⟨hb₁0, hpb₂0⟩ := padicInt_add_sq_eq_zero_of_two_or_three hp23 hsum
  have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hb₂0 : b₂ = 0 := (mul_eq_zero.mp hpb₂0).resolve_left hp_ne
  exact hb.elim (fun h ↦ h hb₁0) (fun h ↦ h hb₂0)

lemma mixed_jet_first_coeff_ne_zero {p : ℕ} [Fact p.Prime] (hp23 : p = 2 ∨ p = 3)
    {a dw dz : ℤ_[p]} (ha' : a ≠ 0)
    {b₁ b₂ c₁ c₂ : ℤ_[p]⟦X⟧}
    (hb : vals (b₁, b₂) ≠ 0) (hc : vals (c₁, c₂) ≠ 0)
    (hjb : jet (p : ℤ_[p]) a dw 1 (b₁, b₂) = 0)
    (hjc : jet (p : ℤ_[p]) a dz 1 (c₁, c₂) = 0) :
    constantCoeff (b₁ * c₂ + b₂ * c₁) ≠ 0 ∨ coeff 1 (b₁ * c₂ + b₂ * c₁) ≠ 0 := by
  by_cases h0 : constantCoeff (b₁ * c₂ + b₂ * c₁) ≠ 0
  · exact Or.inl h0
  · right
    have h0_eq : constantCoeff b₁ * constantCoeff c₂ +
        constantCoeff b₂ * constantCoeff c₁ = 0 := by
      have := not_ne_iff.mp h0
      simpa only [map_add, map_mul] using this
    have hjb1 := congrArg Prod.fst hjb
    have hjb2 := congrArg Prod.snd hjb
    have hjc1 := congrArg Prod.fst hjc
    have hjc2 := congrArg Prod.snd hjc
    simp only [jet, Prod.fst_zero, Prod.snd_zero] at hjb1 hjb2 hjc1 hjc2
    let D := gap (p : ℤ_[p]) a
    let b₁₀ := constantCoeff b₁
    let b₂₀ := constantCoeff b₂
    let c₁₀ := constantCoeff c₁
    let c₂₀ := constantCoeff c₂
    let g₁ := coeff 1 (b₁ * c₂ + b₂ * c₁)
    have hg₁_expand : g₁ =
        coeff 1 b₁ * c₂₀ + b₁₀ * coeff 1 c₂ + coeff 1 b₂ * c₁₀ + b₂₀ * coeff 1 c₁ := by
      dsimp [g₁, b₁₀, b₂₀, c₁₀, c₂₀]
      rw [map_add, coeff_one_mul, coeff_one_mul]
      ring
    have hcomb : 4 * D * g₁ = 4 * a * (b₁₀ * c₁₀ - (p : ℤ_[p]) ^ 2 * b₂₀ * c₂₀) := by
      rw [hg₁_expand]
      dsimp [D, b₁₀, b₂₀, c₁₀, c₂₀]
      linear_combination
        c₂₀ * hjb1 + b₁₀ * hjc2 + c₁₀ * hjb2 + b₂₀ * hjc1 +
          (2 * gap (p : ℤ_[p]) a * (dw + dz) -
            2 * (a ^ 2 - (p : ℤ_[p]) ^ 2 - 2 * (p : ℤ_[p]) - 1)) * h0_eq
    have hb_or : b₁₀ ≠ 0 ∨ b₂₀ ≠ 0 := by
      by_contra! hboth
      exact hb (Prod.ext hboth.1 hboth.2)
    have hc_or : c₁₀ ≠ 0 ∨ c₂₀ ≠ 0 := by
      by_contra! hboth
      exact hc (Prod.ext hboth.1 hboth.2)
    have hnorm_b : b₁₀ ^ 2 + (p : ℤ_[p]) ^ 2 * b₂₀ ^ 2 ≠ 0 :=
      padicInt_sq_add_p_sq_mul_sq_ne_zero hp23 hb_or
    have hquad_ne : b₁₀ * c₁₀ - (p : ℤ_[p]) ^ 2 * b₂₀ * c₂₀ ≠ 0 := by
      intro hq0
      rcases hc_or with hc1 | hc2
      · have hid1 : b₁₀ * (b₁₀ * c₁₀ - (p : ℤ_[p]) ^ 2 * b₂₀ * c₂₀) +
            (p : ℤ_[p]) ^ 2 * b₂₀ * (b₁₀ * c₂₀ + b₂₀ * c₁₀) =
              c₁₀ * (b₁₀ ^ 2 + (p : ℤ_[p]) ^ 2 * b₂₀ ^ 2) := by ring
        change b₁₀ * c₂₀ + b₂₀ * c₁₀ = 0 at h0_eq
        rw [hq0, h0_eq, mul_zero, mul_zero, add_zero] at hid1
        exact mul_ne_zero hc1 hnorm_b hid1.symm
      · have hid2 : -b₂₀ * (b₁₀ * c₁₀ - (p : ℤ_[p]) ^ 2 * b₂₀ * c₂₀) +
            b₁₀ * (b₁₀ * c₂₀ + b₂₀ * c₁₀) =
              c₂₀ * (b₁₀ ^ 2 + (p : ℤ_[p]) ^ 2 * b₂₀ ^ 2) := by ring
        change b₁₀ * c₂₀ + b₂₀ * c₁₀ = 0 at h0_eq
        rw [hq0, h0_eq, mul_zero, mul_zero, add_zero] at hid2
        exact mul_ne_zero hc2 hnorm_b hid2.symm
    have h4a_ne : 4 * a * (b₁₀ * c₁₀ - (p : ℤ_[p]) ^ 2 * b₂₀ * c₂₀) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) ha') hquad_ne
    intro hg₁0
    change g₁ = 0 at hg₁0
    rw [hg₁0, mul_zero] at hcomb
    exact h4a_ne hcomb.symm

/-- **Two-Row Mixed-Sign Determinant Theorem on Reciprocal Systems (`p ∈ {2, 3}`, `0 ≠ a ∈ p ℤ_[p]`)**:
for any two nonzero reciprocal rows `w = (w₁, w₂)` and `z = (z₁, z₂)` over `ℤ_[p]⟦X⟧` (allowing
distinct multipliers `u_w, u_z`), `w₁ * z₂ + w₂ * z₁ ≠ 0` and its vanishing order lies in
`{r + s, r + s + 1}` where `r, s` are the minimum row orders of `w, z`. -/
theorem system_mixed_sign_det_nonzero {p : ℕ} [Fact p.Prime] (hp23 : p = 2 ∨ p = 3)
    {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a) (ha' : a ≠ 0)
    {uw uz : ℤ_[p]⟦X⟧} {w z : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧}
    (hw_sys : System p a uw w) (hz_sys : System p a uz z)
    (hw_ne : w.1 ≠ 0 ∨ w.2 ≠ 0) (hz_ne : z.1 ≠ 0 ∨ z.2 ≠ 0) :
    w.1 * z.2 + w.2 * z.1 ≠ 0 ∧
      ∃ r s : ℕ,
        (∀ i < r, coeff i w.1 = 0 ∧ coeff i w.2 = 0) ∧
        (coeff r w.1 ≠ 0 ∨ coeff r w.2 ≠ 0) ∧
        (∀ j < s, coeff j z.1 = 0 ∧ coeff j z.2 = 0) ∧
        (coeff s z.1 ≠ 0 ∨ coeff s z.2 ≠ 0) ∧
        ((r + s : ℕ) : ℕ∞) ≤ (w.1 * z.2 + w.2 * z.1).order ∧
        (w.1 * z.2 + w.2 * z.1).order ≤ ((r + s + 1 : ℕ) : ℕ∞) := by
  have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨r, b₁, b₂, hw1, hw2, hvb, hsb⟩ := strip hp_ne hw_sys hw_ne
  obtain ⟨s, c₁, c₂, hz1, hz2, hvc, hsc⟩ := strip hp_ne hz_sys hz_ne
  have hjb := (system_jet hp_ne ha (separated p) hsb hvb).2
  have hjc := (system_jet hp_ne ha (separated p) hsc hvc).2
  have hg_start := mixed_jet_first_coeff_ne_zero hp23 ha' hvb hvc hjb hjc
  have hg_start' : coeff 0 (b₁ * c₂ + b₂ * c₁) ≠ 0 ∨ coeff 1 (b₁ * c₂ + b₂ * c₁) ≠ 0 := by
    rwa [coeff_zero_eq_constantCoeff_apply]
  obtain ⟨hg_ne, hg_ord⟩ := order_bound hg_start'
  have hdet_eq : w.1 * z.2 + w.2 * z.1 = X ^ (r + s) * (b₁ * c₂ + b₂ * c₁) := by
    rw [hw1, hw2, hz1, hz2, pow_add]; ring
  have hXrs_ne : (X : ℤ_[p]⟦X⟧) ^ (r + s) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  refine ⟨by rw [hdet_eq]; exact mul_ne_zero hXrs_ne hg_ne, r, s, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hw1, hw2]
    exact ⟨X_pow_dvd_iff.mp (dvd_mul_right _ _) i hi,
      X_pow_dvd_iff.mp (dvd_mul_right _ _) i hi⟩
  · rw [hw1, hw2]
    have hc1 : coeff r (X ^ r * b₁) = constantCoeff b₁ := by simpa using coeff_X_pow_mul b₁ r 0
    have hc2 : coeff r (X ^ r * b₂) = constantCoeff b₂ := by simpa using coeff_X_pow_mul b₂ r 0
    rw [hc1, hc2]
    by_contra! hboth
    exact hvb (Prod.ext hboth.1 hboth.2)
  · intro j hj
    rw [hz1, hz2]
    exact ⟨X_pow_dvd_iff.mp (dvd_mul_right _ _) j hj,
      X_pow_dvd_iff.mp (dvd_mul_right _ _) j hj⟩
  · rw [hz1, hz2]
    have hc1 : coeff s (X ^ s * c₁) = constantCoeff c₁ := by simpa using coeff_X_pow_mul c₁ s 0
    have hc2 : coeff s (X ^ s * c₂) = constantCoeff c₂ := by simpa using coeff_X_pow_mul c₂ s 0
    rw [hc1, hc2]
    by_contra! hboth
    exact hvc (Prod.ext hboth.1 hboth.2)
  · rw [hdet_eq, order_mul, order_X_pow]
    exact le_self_add
  · rw [hdet_eq, order_mul, order_X_pow]
    simpa [Nat.cast_add] using add_le_add_left hg_ord ((r + s : ℕ) : ℕ∞)

/-- **Two-Row Mixed-Sign Determinant Theorem for Signed Queue Interpolants**:
at `p ∈ {2, 3}` with `0 ≠ a ∈ p ℤ_[p]`, the unique signed interpolants `W = (W^♯, W^♭)` and
`Z = (Z^♯, Z^♭)` of any two nonzero reciprocal queues `P_W, P_Z` satisfy
`W^♯ Z^♭ + W^♭ Z^♯ ≠ 0` with exact vanishing order in `{r + s, r + s + 1}`. -/
theorem interpolant_mixed_sign_det_nonzero {p : ℕ} [Fact p.Prime] (hp23 : p = 2 ∨ p = 3)
    {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a) (ha' : a ≠ 0)
    {PW PZ : ℕ → ℤ_[p]⟦X⟧} {uw uz : ℤ_[p]⟦X⟧}
    {W Z : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧}
    (hQW : Queue p a PW) (hQZ : Queue p a PZ)
    (hFEW : FE p uw PW) (hFEZ : FE p uz PZ)
    (hnW : ∃ n, ¬ omega p n ∣ PW n) (hnZ : ∃ n, ¬ omega p n ∣ PZ n)
    (hIW : Interpolates p a PW W) (hIZ : Interpolates p a PZ Z) :
    W.1 * Z.2 + W.2 * Z.1 ≠ 0 ∧
      ∃ r s : ℕ,
        (∀ i < r, coeff i W.1 = 0 ∧ coeff i W.2 = 0) ∧
        (coeff r W.1 ≠ 0 ∨ coeff r W.2 ≠ 0) ∧
        (∀ j < s, coeff j Z.1 = 0 ∧ coeff j Z.2 = 0) ∧
        (coeff s Z.1 ≠ 0 ∨ coeff s Z.2 ≠ 0) ∧
        ((r + s : ℕ) : ℕ∞) ≤ (W.1 * Z.2 + W.2 * Z.1).order ∧
        (W.1 * Z.2 + W.2 * Z.1).order ≤ ((r + s + 1 : ℕ) : ℕ∞) := by
  have hsysW : System p a uw W := by
    have hl := (primitive_iff_lifts ha hQW _).mp (interpolates_iff.mp hIW)
    have hs := lift_system (u := uw) hl (fun i ↦ ((hQW.transform uw).propagate hFEW.primitive i).1)
    intro n
    have ht := hs n
    simp only [Reciprocal, walk_neg, Prod.snd_neg, map_neg, mul_neg, ← neg_sub'] at ht
    simpa [Reciprocal] using (dvd_neg.mpr ht)
  have hsysZ : System p a uz Z := by
    have hl := (primitive_iff_lifts ha hQZ _).mp (interpolates_iff.mp hIZ)
    have hs := lift_system (u := uz) hl (fun i ↦ ((hQZ.transform uz).propagate hFEZ.primitive i).1)
    intro n
    have ht := hs n
    simp only [Reciprocal, walk_neg, Prod.snd_neg, map_neg, mul_neg, ← neg_sub'] at ht
    simpa [Reciprocal] using (dvd_neg.mpr ht)
  exact system_mixed_sign_det_nonzero hp23 ha ha' hsysW hsysZ
    (Or.inl (interpolant_nonzero ha ha' hQW hFEW hnW hIW).1)
    (Or.inl (interpolant_nonzero ha ha' hQZ hFEZ hnZ hIZ).1)

end SignedReciprocity.TwoRowMixedSign

/-! ## Part D: Universal Pointwise Obstruction to the Printed `p = 2` Hatted Completion
    ([Sprung 2017, Definition 4.1 & Theorem 2.14(a)](https://msp.org/ant/2017/11-4/ant-v11-n4-p04-p.pdf#page=17)) -/

namespace DyadicHattedCompletion

open Filter
open scoped Topology

variable {K : Type*} [Field K] [CharZero K]

def symbol (P : ℕ → ℕ → ℤ) (k : ℕ) (z : K) : K :=
  ∑ j ∈ Finset.range (2 ^ k), (P k j : K) * z ^ j

def Queue (a : ℤ) (P : ℕ → ℕ → ℤ) : Prop :=
  ∀ n j : ℕ, j < 2 ^ (n + 1) →
    P (n + 2) j + P (n + 2) (2 ^ (n + 1) + j) = a * P (n + 1) j - P n (j % 2 ^ n)

lemma fold [IsAlgClosed K] (P : ℕ → ℕ → ℤ) (n : ℕ)
    (h : ∀ z : K, z ^ (2 ^ n) = -1 → symbol P (n + 1) z = 0) :
    ∀ j : ℕ, j < 2 ^ n → P (n + 1) j = P (n + 1) (2 ^ n + j) := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (n := 2 ^ n) (by positivity)
  have hz0 : z ≠ 0 := by
    intro he
    rw [he, zero_pow (by positivity)] at hz
    exact neg_ne_zero.mpr one_ne_zero hz.symm
  have : NeZero ((2 : ℕ) : K) := ⟨by norm_num⟩
  obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (2 ^ n)
  let f : Fin (2 ^ n) → K := fun j ↦ z * w ^ j.val
  have hf : Function.Injective f := by
    intro i j h'
    exact Fin.ext (hw.pow_inj i.isLt j.isLt (mul_left_cancel₀ hz0 h'))
  have hr (i : Fin (2 ^ n)) : f i ^ (2 ^ n) = -1 := by
    dsimp [f]
    rw [mul_pow, hz, ← pow_mul, mul_comm i.val, pow_mul, hw.pow_eq_one, one_pow, mul_one]
  let v : Fin (2 ^ n) → K := fun j ↦ (P (n + 1) j.val : K) - P (n + 1) (2 ^ n + j.val)
  have hv : v = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hf
    intro i
    have hi := h (f i) (hr i)
    unfold symbol at hi
    rw [pow_succ, mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib] at hi
    dsimp [v]
    rw [Fin.sum_univ_eq_sum_range
      (fun j : ℕ ↦ ((P (n + 1) j : K) - P (n + 1) (2 ^ n + j)) * f i ^ j)]
    refine Eq.trans (Finset.sum_congr rfl ?_) hi
    intro j _
    rw [pow_add, hr]
    ring
  intro j hj
  have hh := congrFun hv ⟨j, hj⟩
  change (P (n + 1) j : K) - P (n + 1) (2 ^ n + j) = 0 at hh
  exact_mod_cast (sub_eq_zero.mp hh)

section ParityPropagation

variable {P : ℕ → ℕ → ℤ} {a : ℤ} {n : ℕ}

def OddLayer (P : ℕ → ℕ → ℤ) (n : ℕ) : Prop :=
  ∃ j : ℕ, j < 2 ^ n ∧ ¬ 2 ∣ P n j

def Missing (P : ℕ → ℕ → ℤ) (m : ℕ) : Prop :=
  ∀ j : ℕ, j < 2 ^ m → P (m + 1) j = P (m + 1) (2 ^ m + j)

lemma skew (ha : a = 2 ∨ a = -2) (hq : Queue a P) (h : OddLayer P n) :
    ∃ j : ℕ, j < 2 ^ (n + 1) ∧ ¬ 2 ∣ P (n + 2) j - P (n + 2) (2 ^ (n + 1) + j) := by
  obtain ⟨j, hj, ho⟩ := h
  have hi : j < 2 ^ (n + 1) := by rw [pow_succ]; omega
  have he := hq n j hi
  rw [Nat.mod_eq_of_lt hj] at he
  refine ⟨j, hi, ?_⟩
  rcases ha with rfl | rfl <;> omega

lemma propagate (ha : a = 2 ∨ a = -2) (hq : Queue a P) (h : OddLayer P n) (k : ℕ) :
    OddLayer P (n + 2 * k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    obtain ⟨j, hj, ho⟩ := skew ha hq ih
    let b := n + 2 * k
    change j < 2 ^ (b + 1) at hj
    change ¬ 2 ∣ P (b + 2) j - P (b + 2) (2 ^ (b + 1) + j) at ho
    have he : 2 ^ (b + 2) = 2 ^ (b + 1) * 2 := pow_succ _ _
    by_cases hd : 2 ∣ P (b + 2) j
    · exact ⟨2 ^ (b + 1) + j, by change _ < 2 ^ (b + 2); omega,
        fun hc ↦ ho (dvd_sub hd hc)⟩
    · exact ⟨j, by change _ < 2 ^ (b + 2); omega, hd⟩

lemma cannotMiss (ha : a = 2 ∨ a = -2) (hq : Queue a P) (h : OddLayer P n) :
    ¬ Missing P (n + 1) := by
  intro bad
  obtain ⟨j, hj, ho⟩ := skew ha hq h
  exact ho (by rw [bad j hj, sub_self]; exact dvd_zero _)

lemma otherParity (ha : a = 2 ∨ a = -2) (hq : Queue a P) (h : OddLayer P n)
    (hm : Missing P (n + 2)) : OddLayer P (n + 3) := by
  obtain ⟨j, hj, ho⟩ := skew ha hq h
  have he : 2 ^ (n + 2) = 2 ^ (n + 1) * 2 := pow_succ _ _
  have he' : 2 ^ (n + 3) = 2 ^ (n + 2) * 2 := pow_succ _ _
  have hj' : j < 2 ^ (n + 2) := by omega
  have ht : 2 ^ (n + 1) + j < 2 ^ (n + 2) := by omega
  have h₁ := hq (n + 1) j hj'
  have h₂ := hq (n + 1) (2 ^ (n + 1) + j) ht
  change P (n + 3) j + P (n + 3) (2 ^ (n + 2) + j) =
    a * P (n + 2) j - P (n + 1) (j % 2 ^ (n + 1)) at h₁
  change P (n + 3) (2 ^ (n + 1) + j) + P (n + 3) (2 ^ (n + 2) + (2 ^ (n + 1) + j)) =
    a * P (n + 2) (2 ^ (n + 1) + j) - P (n + 1) ((2 ^ (n + 1) + j) % 2 ^ (n + 1)) at h₂
  rw [← hm j hj', Nat.mod_eq_of_lt hj] at h₁
  rw [← hm _ ht, Nat.add_mod_left, Nat.mod_eq_of_lt hj] at h₂
  by_cases hd : 2 ∣ P (n + 3) j
  · refine ⟨2 ^ (n + 1) + j, by omega, ?_⟩
    intro hc
    apply ho
    rcases ha with rfl | rfl
    · rw [show P (n + 2) j - P (n + 2) (2 ^ (n + 1) + j) =
        P (n + 3) j - P (n + 3) (2 ^ (n + 1) + j) by
          apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
          linear_combination h₂ - h₁]
      exact dvd_sub hd hc
    · rw [show P (n + 2) j - P (n + 2) (2 ^ (n + 1) + j) =
        P (n + 3) (2 ^ (n + 1) + j) - P (n + 3) j by
          apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
          linear_combination h₁ - h₂]
      exact dvd_sub hc hd
  · exact ⟨j, by omega, hd⟩

lemma location (ha : a = 2 ∨ a = -2) (hq : Queue a P) (h : OddLayer P n)
    {m : ℕ} (hm : n < m) (he : Missing P m) :
    ∃ k : ℕ, m = n + 2 * k + 2 := by
  by_cases h' : m = n + 2 * ((m - n - 1) / 2) + 1
  · rw [h'] at he
    exact (cannotMiss ha hq (propagate ha hq h _) he).elim
  · exact ⟨(m - n - 2) / 2, by omega⟩

theorem atMostOne (ha : a = 2 ∨ a = -2) (hq : Queue a P) (h : OddLayer P n)
    {m l : ℕ} (hm : n < m) (hl : m < l) (he : Missing P m) : ¬ Missing P l := by
  intro he'
  obtain ⟨k, rfl⟩ := location ha hq h hm he
  obtain ⟨j, rfl⟩ := location ha hq h (hm.trans hl) he'
  have hop := otherParity ha hq (propagate ha hq h k) he
  obtain ⟨i, hi⟩ := location ha hq hop (by omega : n + 2 * k + 3 < n + 2 * j + 2) he'
  omega

lemma normalize (hq : Queue a P) (hne : ∃ i j : ℕ, j < 2 ^ i ∧ P i j ≠ 0) :
    ∃ (Q : ℕ → ℕ → ℤ) (c : ℤ) (n : ℕ), c ≠ 0 ∧ Queue a Q ∧ OddLayer Q n ∧
      ∀ i j : ℕ, j < 2 ^ i → P i j = c * Q i j := by
  classical
  let E (k : ℕ) := ∃ i j : ℕ, j < 2 ^ i ∧ ¬ (2 : ℤ) ^ k ∣ P i j
  have ex : ∃ k, E k := by
    obtain ⟨i, j, hj, hn⟩ := hne
    refine ⟨(P i j).natAbs, i, j, hj, fun hd ↦ hn ?_⟩
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
      (by simpa using (Nat.lt_two_pow_self (n := (P i j).natAbs)))
  generalize hk : Nat.find ex = m
  have hm := Nat.find_spec ex
  rw [hk] at hm
  obtain ⟨n, j, hj, hnd⟩ := hm
  cases m with
  | zero => simp at hnd
  | succ k =>
    let c : ℤ := 2 ^ k
    let Q (r i : ℕ) := P r i / c
    have hc : c ≠ 0 := by unfold c; positivity
    have he (r i : ℕ) (hi : i < 2 ^ r) : P r i = c * Q r i := by
      have hd : c ∣ P r i := by
        by_contra h
        exact Nat.find_min ex (show k < Nat.find ex by omega) ⟨r, i, hi, h⟩
      exact (Int.mul_ediv_cancel' hd).symm
    refine ⟨Q, c, n, hc, ?_, ⟨j, hj, ?_⟩, he⟩
    · intro r i hi
      have hpow : 2 ^ (r + 2) = 2 ^ (r + 1) * 2 := pow_succ _ _
      have h := hq r i hi
      rw [he (r + 2) i (by omega), he (r + 2) _ (by omega), he _ _ hi,
        he r _ (Nat.mod_lt _ (by positivity)), mul_left_comm a c,
        ← mul_add, ← mul_sub] at h
      exact mul_left_cancel₀ hc h
    · intro hd
      apply hnd
      rw [he _ _ hj, pow_succ]
      exact mul_dvd_mul_left c hd

lemma atMostOneScaled (ha : a = 2 ∨ a = -2) (hq : Queue a P)
    (hne : ∃ i j : ℕ, j < 2 ^ i ∧ P i j ≠ 0) :
    ∃ n : ℕ, ∀ m l : ℕ, n < m → m < l → Missing P m → ¬ Missing P l := by
  obtain ⟨Q, c, n, hc, hq', ho, he⟩ := normalize hq hne
  have ht (m : ℕ) (hm : Missing P m) : Missing Q m := by
    intro i hi
    have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ _ _
    have h := hm i hi
    rw [he (m + 1) i (by omega), he (m + 1) _ (by omega)] at h
    exact mul_left_cancel₀ hc h
  exact ⟨n, fun m l hm hl h₁ h₂ ↦ atMostOne ha hq' ho hm hl (ht m h₁) (ht l h₂)⟩

end ParityPropagation

/-- Zero-based printed dyadic factor from Sprung (2017), Definition 4.1 (`Φ̂_2 = Φ_2`,
`Φ̂_{2^{i+2}}(z) = z^{-2^i} (1 + z^{2^{i+1}})`). -/
def phi (z : K) : ℕ → K
  | 0 => 1 + z
  | i + 1 => (1 + z ^ (2 ^ (i + 1))) / z ^ (2 ^ i)

/-- Right multiplication by the first `m` hatted `2 × 2` factors. -/
def row (a z : K) (v : K × K) : ℕ → K × K
  | 0 => v
  | i + 1 => (a * (row a z v i).1 - phi z i * (row a z v i).2, (row a z v i).1)

def eigen (a r : K) (w : K × K) : K := -w.1 + (a - r) * w.2

def approx (a z r : K) (v : K × K) (m : ℕ) : K :=
  eigen a r (row a z v m) / r ^ (m + 3)

omit [CharZero K] in
lemma atRoot {n : ℕ} {z : K} (hz : z ^ (2 ^ n) = -1) : phi z n = 0 := by
  cases n with
  | zero => simp [phi] at hz ⊢; rw [hz]; ring
  | succ n => simp [phi, hz]

lemma afterRoot {n : ℕ} {z : K} (hz : z ^ (2 ^ n) = -1) : phi z (n + 1) = -2 := by
  rw [phi, pow_succ, pow_mul, hz]
  norm_num

lemma pastRoot {n m : ℕ} {z : K} (hz : z ^ (2 ^ n) = -1) (h : n + 2 ≤ m) :
    phi z m = 2 := by
  have hp (j : ℕ) (hj : n + 1 ≤ j) : z ^ (2 ^ j) = 1 := by
    induction j, hj using Nat.le_induction with
    | base => rw [pow_succ, pow_mul, hz]; norm_num
    | succ j _ ih => rw [pow_succ, pow_mul, ih, one_pow]
  cases m with
  | zero => omega
  | succ i => rw [phi, hp (i + 1) (by omega), hp i (by omega)]; norm_num

lemma evaluate {a r z : K} {n : ℕ} (hz : z ^ (2 ^ n) = -1)
    (hr : r * (a - r) = 2) (v : K × K) :
    eigen a r (row a z v (n + 2)) = -(r ^ 2 + 4) * (row a z v n).1 := by
  simp only [eigen, row, atRoot hz, afterRoot hz]
  linear_combination -(row a z v n).1 * hr

lemma stationary {a r z : K} {n : ℕ} (hz : z ^ (2 ^ n) = -1)
    (hr : r * (a - r) = 2) (v : K × K) (m : ℕ) (h : n + 2 ≤ m) :
    approx a z r v m = -(r ^ 2 + 4) * (row a z v n).1 / r ^ (n + 2 + 3) := by
  induction m, h using Nat.le_induction with
  | base => exact congrArg (fun y ↦ y / r ^ (n + 2 + 3)) (evaluate hz hr v)
  | succ m hm ih =>
    have hr0 : r ≠ 0 := by intro e; rw [e] at hr; norm_num at hr
    have he : eigen a r (row a z v (m + 1)) = r * eigen a r (row a z v m) := by
      rw [row, pastRoot hz hm]
      simp only [eigen]
      linear_combination -(row a z v m).2 * hr
    rw [← ih]
    unfold approx
    rw [he, show m + 1 + 3 = (m + 3) + 1 by omega, pow_succ']
    exact mul_div_mul_left _ _ hr0

section HausdorffObstruction

variable [TopologicalSpace K] [T2Space K]

lemma forced {n : ℕ} {z a r y : K} (hz : z ^ (2 ^ n) = -1)
    (hr : r * (a - r) = 2) (v : K × K)
    (h : Tendsto (approx a z r v) atTop (𝓝 (y / r ^ (n + 3)))) :
    -(r ^ 2 + 4) * (row a z v n).1 = r ^ 2 * y := by
  have hr0 : r ≠ 0 := by intro e; rw [e] at hr; norm_num at hr
  have hu : Tendsto (approx a z r v) atTop
      (𝓝 (-(r ^ 2 + 4) * (row a z v n).1 / r ^ (n + 2 + 3))) :=
    tendsto_nhds_of_eventually_eq (eventually_atTop.mpr ⟨n + 2, stationary hz hr v⟩)
  have he := (div_eq_iff (pow_ne_zero (n + 2 + 3) hr0)).mp (tendsto_nhds_unique hu h)
  rw [he, show n + 2 + 3 = 2 + (n + 3) by omega, pow_add r 2 (n + 3)]
  rw [← mul_assoc, mul_comm (_ / _) _, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hr0)]

lemma incompatible {n : ℕ} {z a α β y : K} (hz : z ^ (2 ^ n) = -1)
    (ha : a ≠ 0) (hs : α + β = a) (hp : α * β = 2) (hd : α ≠ β)
    (hy : y ≠ 0) (v : K × K)
    (hα : Tendsto (approx a z α v) atTop (𝓝 (y / α ^ (n + 3))))
    (hβ : Tendsto (approx a z β v) atTop (𝓝 (y / β ^ (n + 3)))) : False := by
  have h₁ := forced hz (r := α) (a := a) (by rw [← hs, add_sub_cancel_left, hp]) v hα
  have h₂ := forced hz (r := β) (a := a) (by rw [← hs, add_sub_cancel_right, mul_comm, hp]) v hβ
  have h₃ : 4 * (α - β) * a * y = 0 := by
    rw [← hs]
    linear_combination -(β ^ 2 + 4) * h₁ + (α ^ 2 + 4) * h₂
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hd)) ha) hy) h₃

def Conflict (P : ℕ → ℕ → ℤ) (a : ℤ) (α β : K) (m : ℕ) : Prop :=
  ∃ z : K, z ^ (2 ^ m) = -1 ∧ symbol P (m + 1) z ≠ 0 ∧
    ∀ (c : K), c ≠ 0 → ∀ (v : K × K),
      ¬ (Tendsto (approx (a : K) z α v) atTop (𝓝 (c * symbol P (m + 1) z / α ^ (m + 3))) ∧
         Tendsto (approx (a : K) z β v) atTop (𝓝 (c * symbol P (m + 1) z / β ^ (m + 3))))

lemma missed [IsAlgClosed K] {P : ℕ → ℕ → ℤ} {a : ℤ} (ha : a ≠ 0)
    {α β : K} (hs : α + β = (a : K)) (hp : α * β = 2) (hd : α ≠ β)
    {m : ℕ} (h : ¬ Conflict P a α β m) : Missing P m := by
  apply fold (K := K)
  intro z hz
  by_contra hy
  apply h
  refine ⟨z, hz, hy, ?_⟩
  rintro c hc v ⟨hα, hβ⟩
  exact incompatible hz (by exact_mod_cast ha) hs hp hd (mul_ne_zero hc hy) v hα hβ

theorem obstruction [IsAlgClosed K] {P : ℕ → ℕ → ℤ} {a : ℤ}
    (ha : a = 2 ∨ a = -2) (hq : Queue a P)
    (hne : ∃ i j : ℕ, j < 2 ^ i ∧ P i j ≠ 0)
    {α β : K} (hs : α + β = (a : K)) (hp : α * β = 2) (hd : α ≠ β) :
    ∃ n : ℕ, ∀ m l : ℕ, n < m → m < l → Conflict P a α β m ∨ Conflict P a α β l := by
  obtain ⟨n, h⟩ := atMostOneScaled ha hq hne
  have hn : a ≠ 0 := by omega
  refine ⟨n, ?_⟩
  intro m l hm hl
  by_contra! hh
  exact h m l hm hl (missed hn hs hp hd hh.1) (missed hn hs hp hd hh.2)

theorem firstLayer {P : ℕ → ℕ → ℤ} {α β : K} (hs : α + β = (-2 : K))
    (hp : α * β = 2) (hd : α ≠ β) (hp₀ : P 1 0 = 1) (hp₁ : P 1 1 = -1) :
    Conflict P (-2) α β 0 := by
  have hz : (-1 : K) ^ (2 ^ 0) = -1 := by norm_num
  have hy : symbol P 1 (-1 : K) ≠ 0 := by
    norm_num [symbol, Finset.sum_range_succ, hp₀, hp₁]
  refine ⟨-1, hz, hy, ?_⟩
  rintro c hc v ⟨hα, hβ⟩
  exact incompatible hz (a := ((-2 : ℤ) : K)) (by norm_num) (by simpa using hs)
    hp hd (mul_ne_zero hc hy) v hα hβ

end HausdorffObstruction

end DyadicHattedCompletion

end TruthMines.SprungChromaticConjectures
end
