import TruthMines.JacobianLaurentFactor.Closed
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# No nontrivial Laurent decomposition over the first component
-/

set_option autoImplicit false

namespace TruthMines.JacobianLaurentFactor

open MvPolynomial JacobianConjecture

variable {K : Type*} [Field K] {P Q F G : MvPolynomial (Fin 2) K}

private theorem change_base {L : Type*} [Field L] (f : K →+* L) (B : Polynomial K) :
    map f (Polynomial.aeval P B) = Polynomial.aeval (map f P) (B.map f) := by
  induction B using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.map_C,Polynomial.aeval_C,Polynomial.aeval_C,
      algebraMap_eq,algebraMap_eq,map_C]
  | add p q hp hq => rw [Polynomial.map_add,map_add,map_add,map_add,hp,hq]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,Polynomial.map_mul,Polynomial.map_X,map_mul,map_mul,
      Polynomial.aeval_X,ih,map_mul,Polynomial.aeval_X]

variable [CharZero K]

/-- In a plane Keller pair, the second coordinate cannot be a Laurent
polynomial of map degree at least two in a rational function over K(P).
The displayed polynomial identity clears all denominators. -/
theorem no_laurent_factor (h : IsPlanarKellerPair P Q)
    (hf : F ≠ 0) (hg : G ≠ 0) {m n : ℕ} (hn : 0 < n) (hd : 2 ≤ m+n)
    {B : Polynomial K} {A : ℕ → Polynomial K}
    (hb : B ≠ 0) (ht : A (m+n) ≠ 0) (h₀ : 0 < m → A 0 ≠ 0)
    (he : Polynomial.aeval P B * Q * F^m * G^n =
      ∑ i ∈ Finset.range (m+n+1), Polynomial.aeval P (A i) * F^i * G^(m+n-i)) :
    False := by
  let f := algebraMap K (AlgebraicClosure K)
  have hj : IsPlanarKellerPair (map f P) (map f Q) := by
    obtain ⟨c,hc⟩ := h
    refine ⟨Units.mk0 (f c) ((map_ne_zero_iff f f.injective).mpr c.ne_zero),?_⟩
    change jacobianBracket _ _ = C (f c)
    have hw := congrArg (map f) hc
    simpa only [jacobianBracket,pderiv_map,map_sub,map_mul,map_C] using hw
  have mv {X : MvPolynomial (Fin 2) K} (hx : X≠0) : map f X≠0 :=
    (map_ne_zero_iff _ (map_injective f f.injective)).mpr hx
  have poly {D : Polynomial K} (hD : D≠0) : D.map f≠0 :=
    fun hh => hD ((Polynomial.map_injective f f.injective) (hh.trans (Polynomial.map_zero f).symm))
  apply over_closed (A:=fun i => (A i).map f) hj (mv hf) (mv hg) hn hd
    (poly hb) (poly ht) (fun hm => poly (h₀ hm))
  have eq := congrArg (map f) he
  simpa only [form,map_sum,map_mul,map_pow,change_base] using eq

end TruthMines.JacobianLaurentFactor
