module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Detecting algebraic independence by polynomial paths

It suffices to realize every first-order velocity at a common point.
The coordinates need not be algebra generators and the paths need
not be linear in the parameter.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open MvPolynomial

variable {ι k A : Type*} [Field k] [CommRing A] [Algebra k A]

private lemma scaled_monomial (g : ι → Polynomial k) (d : ι →₀ ℕ) (a : k) :
    aeval (fun i => Polynomial.X * g i) (monomial d a) =
      Polynomial.X ^ d.degree * aeval g (monomial d a) := by
  simp only [aeval_monomial, Finsupp.prod, Finsupp.degree_apply, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

private lemma first_component (p : MvPolynomial ι k) (m : ℕ)
    (hm : ∀ d ∈ p.support, m ≤ d.degree)
    (g : ι → Polynomial k) :
    (aeval (fun i => Polynomial.X * g i) p).coeff m =
      eval (fun i => (g i).coeff 0) (homogeneousComponent m p) := by
  conv_lhs => arg 1; arg 1; rw [p.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff, homogeneousComponent_apply, map_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [scaled_monomial, Polynomial.coeff_X_pow_mul']
  rcases (hm d hd).eq_or_lt with h | h
  · rw [← h, ite_eq_left le_rfl, ite_eq_left rfl, tsub_self]
    have hc := comp_aeval g (Polynomial.aeval (0 : k))
    have hh := DFunLike.congr_fun hc (monomial d (p.coeff d))
    simp only [AlgHom.comp_apply, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
      aeval_eq_eval] at hh ⊢
    exact hh
  · rw [ite_eq_right h.not_ge, ite_eq_right h.ne']

private lemma independent_at_origin [Infinite k] (x : ι → A)
    (h : ∀ y : ι → k, ∃ φ : A →ₐ[k] Polynomial k,
      ∀ i, (φ (x i)).coeff 0 = 0 ∧ (φ (x i)).coeff 1 = y i) :
    AlgebraicIndependent k x := by
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hn
  obtain ⟨d,hd,hmin⟩ :=
    Finset.exists_min_image p.support Finsupp.degree (support_nonempty.mpr hn)
  have he : homogeneousComponent d.degree p = 0 := by
    refine MvPolynomial.funext fun y => ?_
    obtain ⟨φ,hφ⟩ := h y
    let g (i : ι) := (φ (x i)).divX
    have hg : (fun i => Polynomial.X * g i) = fun i => φ (x i) := by
      funext i
      simpa only [g, (hφ i).1, map_zero, add_zero] using
        Polynomial.X_mul_divX_add (φ (x i))
    have hy : (fun i => (g i).coeff 0) = y := by
      funext i
      rw [show g i = _ from rfl, Polynomial.coeff_divX]
      exact (hφ i).2
    rw [map_zero, ← hy, ← first_component p _ hmin g, hg, ← comp_aeval,
      AlgHom.comp_apply, hp, map_zero, Polynomial.coeff_zero]
  have hc := congrArg (fun q : MvPolynomial ι k => q.coeff d) he
  rw [coeff_homogeneousComponent, ite_eq_left rfl] at hc
  simp only [AddMonoidAlgebra.coeff_zero] at hc
  exact mem_support_iff.mp hd hc

theorem independent_of_paths [Infinite k] (x : ι → A) (c : ι → k)
    (h : ∀ y : ι → k, ∃ φ : A →ₐ[k] Polynomial k,
      ∀ i, (φ (x i)).coeff 0 = c i ∧ (φ (x i)).coeff 1 = y i) :
    AlgebraicIndependent k x := by
  let z (i : ι) := x i - algebraMap k A (c i)
  have hz : AlgebraicIndependent k z := by
    apply independent_at_origin
    intro y
    obtain ⟨φ,hφ⟩ := h y
    refine ⟨φ, fun i => ?_⟩
    simp [z, φ.commutes, (hφ i).1, (hφ i).2]
  let T : MvPolynomial ι k →ₐ[k] MvPolynomial ι k := aeval fun i => X i + C (c i)
  let S : MvPolynomial ι k →ₐ[k] MvPolynomial ι k := aeval fun i => X i - C (c i)
  have hT : (aeval z).comp T = aeval x := by
    ext i
    simp [T, z]
  have hS : S.comp T = AlgHom.id k _ := by
    ext i
    simp [S, T]
  rw [algebraicIndependent_iff]
  intro p hp
  rw [← hT, AlgHom.comp_apply] at hp
  have ht := algebraicIndependent_iff.mp hz (T p) hp
  change AlgHom.id k _ p = 0
  rw [← hS, AlgHom.comp_apply, ht, map_zero]

end TruthMines.RegulatorFields
