import TruthMines.PlaneValueSemigroup.Terminal

/-!
# Distinct leading exponents of standard products

Multiplication by an arbitrary nonzero coefficient in the first variable
adds a nonnegative multiple of the first leading exponent.
-/

noncomputable section

namespace TruthMines.PlaneValueSemigroup

open Polynomial
open scoped MonomialOrder

variable {K : Type*} [Field K] {o : MonomialOrder (Fin 2)} {P Q : Plane K}

theorem peel {R : Type*} [CommRing R] [IsDomain R] {H Z : Polynomial R} (hh : H ≠ 0)
    (hz : Z.Monic) (he : Z.natDegree = H.natDegree)
    (hn : H - C H.leadingCoeff * Z ≠ 0) :
    (H - C H.leadingCoeff * Z).natDegree < H.natDegree := by
  have hc := leadingCoeff_ne_zero.mpr hh
  have ht := mul_ne_zero (C_ne_zero.mpr hc) hz.ne_zero
  apply natDegree_lt_natDegree hn
  apply degree_sub_lt_left _ hh
  · rw [leadingCoeff_mul_monic hz, leadingCoeff_C]
  · rw [degree_eq_natDegree hh, degree_eq_natDegree ht, natDegree_C_mul hc, he]

theorem coefficient_lead (hp : o.degree P ≠ 0) {c : Polynomial K} (hc : c ≠ 0) :
    aeval P c ≠ 0 ∧ o.degree (aeval P c) = c.natDegree • o.degree P := by
  induction c using (measure (fun q : Polynomial K => q.natDegree)).wf.induction with
  | h c ih =>
    let Xn : Polynomial K := X ^ c.natDegree
    let T := c - C c.leadingCoeff * Xn
    have hn : (MvPolynomial.C c.leadingCoeff : Plane K) ≠ 0 :=
      MvPolynomial.C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hc)
    have hpow := pow_ne_zero c.natDegree (o.ne_zero_of_degree_ne_zero hp)
    have hlt : aeval P T ≠ 0 →
        o.degree (aeval P T) ≺[o] o.degree (MvPolynomial.C c.leadingCoeff * P ^ c.natDegree) := by
      intro ht
      have hne : T ≠ 0 := fun e => ht (by rw [e, map_zero])
      have hdeg := peel hc (monic_X_pow _) (natDegree_X_pow _) hne
      rw [(ih T hdeg hne).2, o.degree_mul hn hpow, o.degree_C, zero_add, o.degree_pow]
      exact ray_strict o hp hdeg
    have he : aeval P T + MvPolynomial.C c.leadingCoeff * P ^ c.natDegree = aeval P c := by
      unfold T Xn
      rw [map_sub, map_mul, eval_const, map_pow, aeval_X, sub_add_cancel]
    have hk := keep_sum o (mul_ne_zero hn hpow) hlt
    rw [he, o.degree_mul hn hpow, o.degree_C, zero_add, o.degree_pow] at hk
    exact hk

namespace Terminal

variable (D : Terminal o P Q)

include D in
theorem p_ne : o.degree P ≠ 0 := by
  rw [D.ray.eq]
  intro he
  have h : o.toSyn (D.d • D.a) = o.toSyn ((0 : ℕ) • D.a) := by rw [he, zero_smul]
  exact D.ray.pos.ne' ((ray_strict o D.ray.ne).injective h)

/-- Leading exponent of the monic product in outer degree `n`. -/
def pivot (n : ℕ) : Exp := D.s (n%D.r) • D.a + (n/D.r) • D.v

theorem column (n : ℕ) :
    Column o P Q (productRow D.r D.W D.U n) n (D.pivot n) :=
  D.rows.product D.last n

theorem separate {i j x y k l : ℕ} (hi : i < D.r) (hj : j < D.r)
    (e : D.s i • D.a + x • o.degree P + k • D.v =
      D.s j • D.a + y • o.degree P + l • D.v) : i = j ∧ x = y ∧ k = l := by
  rw [D.ray.eq, ← mul_smul, ← mul_smul, ← add_smul, ← add_smul] at e
  obtain ⟨he, hkl⟩ := D.ray.transverse_unique o D.transverse e
  have hm := congrArg (· % D.d) he
  simp only [Nat.add_mul_mod_self_right] at hm
  have hij := D.rows.sep _ hi _ hj hm
  subst j
  exact ⟨rfl, Nat.mul_right_cancel D.ray.pos (Nat.add_left_cancel he), hkl⟩

theorem distinguish {n m x y : ℕ}
    (he : D.pivot n + x • o.degree P = D.pivot m + y • o.degree P) : n = m ∧ x = y := by
  rw [pivot, pivot, add_right_comm, add_right_comm (D.s (m%D.r) • D.a)] at he
  obtain ⟨hr, hx, hq⟩ := D.separate (Nat.mod_lt n D.rows.rpos) (Nat.mod_lt m D.rows.rpos) he
  refine ⟨?_, hx⟩
  calc
    n = n % D.r + D.r * (n / D.r) := (Nat.mod_add_div _ _).symm
    _ = m := by rw [hr, hq, Nat.mod_add_div]

theorem multiple {c : Polynomial K} (hc : c ≠ 0) (n : ℕ) :
    sub P Q (C c * productRow D.r D.W D.U n) ≠ 0 ∧
    o.degree (sub P Q (C c * productRow D.r D.W D.U n)) =
      D.pivot n + c.natDegree • o.degree P := by
  have hz := D.column n
  obtain ⟨hn, he⟩ := coefficient_lead D.p_ne hc
  rw [map_mul, sub_C, o.degree_mul hn hz.ne, he, hz.lead, add_comm]
  exact ⟨mul_ne_zero hn hz.ne, rfl⟩

end Terminal

end TruthMines.PlaneValueSemigroup
