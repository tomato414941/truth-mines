import TruthMines.JacobianF11.FirstWall
import TruthMines.JacobianF11.Incident
import TruthMines.JacobianF11.Shear

/-!
# Removing poles of the first chart

Three translations of the second variable suffice. Each preserves the initial
weight and can only lower the second degree. In particular no Laurent term is
discarded by polynomial truncation.
-/

set_option autoImplicit false

namespace TruthMines.JacobianF11

open JacobianConjecture JacobianConjecture.LaurentPolyY

noncomputable section

variable {K : Type*} [Field K]

variable {m n : ℕ} {P Q : LaurentPolyY K} {a b c t : K} {r s k : ℤ}

/-- A slope strictly between two consecutive integers is nonintegral. -/
theorem no_integer_between (hr : 0 < r) (hl : k * r < s) (hu : s < (k + 1) * r) :
    ¬r ∣ s := by
  rintro ⟨w, rfl⟩
  rw [mul_comm k r] at hl
  rw [mul_comm (k + 1) r] at hu
  have := lt_of_mul_lt_mul_left hl hr.le
  have := lt_of_mul_lt_mul_left hu hr.le
  omega

/-- Fixed-weight data of the first chart. Here the variables are v and z. -/
structure Pole (m n : ℕ) (P Q : LaurentPolyY K) (a b c t : K) : Prop where
  seed : Seed m n 2 1 P Q (initial t) a b
  ht : t ≠ 0
  hc : c ≠ 0
  jp : laurentBracket P Q = monom 1 0 c
  zP : Bound 0 1 (m * 7) P
  zQ : Bound 0 1 (n * 7) Q

theorem Pole.shear (h : Pole m n P Q a b c t) (hk : 0 ≤ k) (u : K) :
    Pole m n (shearAut k u P) (shearAut k u Q) a b c t := by
  have hs : 2 * (-k) < 1 := by omega
  have hj : laurentBracket (shearAut k u P) (shearAut k u Q) = monom 1 0 c := by
    rw [laurentBracket_shearAut, h.jp, shearAut_monom, pow_zero, mul_one]
  refine ⟨⟨h.seed.idx, h.seed.hr, h.seed.ha, h.seed.hb, h.seed.hf, h.seed.prim,
    h.seed.bp.shear hs.le u, h.seed.bq.shear hs.le u, ?_,
    (h.seed.bp.strict_shear hs u).trans h.seed.fp,
    (h.seed.bq.strict_shear hs u).trans h.seed.fq⟩,
    h.ht, h.hc, hj, h.zP.shear (by simp) u, h.zQ.shear (by simp) u⟩
  rw [hj]
  exact bound_xterm 2 1 1 c

theorem tip_of_initial (ha : a ≠ 0) (fp : face 2 1 (m * 7) P = Polynomial.C a * initial t ^ m) :
    Tip ((m : ℤ) * 0) (m * 7) P := by
  have hw : 2 * ((m : ℤ) * 0) + 1 * (↑(m * 7 : ℕ) : ℤ) = m * 7 := by omega
  unfold Tip
  rw [← coeff_face (by decide : (2 : ℤ) ≠ 0) hw, fp, Polynomial.coeff_C_mul,
    ← initial_degree t, Polynomial.coeff_pow_mul_natDegree]
  exact mul_ne_zero ha (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr (initial_ne t)))

variable [CharZero K]

theorem Pole.single (h : Pole m n P Q a b c t) (hr : r < 0) (hs : 0 < s)
    (hp : Bound r s (m * (r * 0 + s * 7)) P)
    (hq : Bound r s (n * (r * 0 + s * 7)) Q) :
    Single r s (r * 0 + s * 7) 7 m n P Q := by
  have hw : r * 0 + s * 7 = 7 * s := by ring
  rw [hw] at hp hq ⊢
  have hv : Visible r s (7 * s) 7 m n P Q := by
    apply visible hr.ne (I := 0) (by push_cast; ring) hp hq
      (tip_of_initial h.seed.ha h.seed.fp) (tip_of_initial h.seed.hb h.seed.fq)
    intro i j hi _
    have hh := h.zP _ hi
    simp [weight] at hh
    omega
  apply hv.seventh h.seed h.ht h.hc _ hr hs
  · rw [h.jp]
    simpa using bound_xterm r s 1 c
  rw [h.jp]
  simpa using face_xterm 2 1 1 c

theorem Pole.next (h : Pole m n P Q a b c t) (hk : 0 ≤ k)
    (p : Corner (-1) (k+1) ((m : ℤ) * 0) (m * 7) P)
    (q : Corner (-1) (k+1) ((n : ℤ) * 0) (n * 7) Q) :
    Bound (-1) k (m * ((-1) * 0 + k * 7)) P ∧
    Bound (-1) k (n * ((-1) * 0 + k * 7)) Q := by
  have hm := h.seed.idx.lower
  have ht := advance (r₁ := -1) (s₁ := k) p q (by omega) (by
    intro u v hu hv r s er es hp hq
    have hr : r < 0 := by linarith
    have hl : k * (-r) < s := by rw [er, es]; linarith
    have hh : s < (k + 1) * (-r) := by rw [er, es]; linarith
    have hs : 0 < s := lt_of_le_of_lt (mul_nonneg hk (by omega)) hl
    refine ⟨hr.ne, ?_, ?_⟩
    · rw [← neg_dvd]
      exact no_integer_between (by omega) hl hh
    · norm_num at hp hq ⊢
      simpa only [Nat.cast_ofNat, mul_zero, zero_add] using
        h.single hr hs (by simpa using hp) (by simpa using hq))
  simpa only [Nat.cast_ofNat] using ht

theorem Pole.cut (h : Pole m n P Q a b c t) (hk : 0 < k)
    (p : Bound (-1) k (m * ((-1) * 0 + k * 7)) P)
    (q : Bound (-1) k (n * ((-1) * 0 + k * 7)) Q) :
    ∃ P' Q' : LaurentPolyY K, Pole m n P' Q' a b c t ∧
      Bound (-1) (k-1) (m * ((-1) * 0 + (k-1) * 7)) P' ∧
      Bound (-1) (k-1) (n * ((-1) * 0 + (k-1) * 7)) Q' := by
  have hv : Single (-1) k ((-1) * 0 + k * (↑(7 : ℕ) : ℤ)) 7 m n P Q :=
    by simpa only [Nat.cast_ofNat] using h.single (by decide) hk p q
  obtain ⟨u, hp, hq⟩ := hv.cut (I := 0) (k := k) (by decide) (by ring)
    (by simpa only [Nat.cast_ofNat] using p) (by simpa only [Nat.cast_ofNat] using q)
  exact ⟨_, _, h.shear hk.le u, (h.shear hk.le u).next (k := k-1) (by omega)
    (by simpa using hp) (by simpa using hq)⟩

theorem Pole.clear (h : Pole m n P Q a b c t)
    (hp : Bound (-1) 3 (m * 21) P) (hq : Bound (-1) 3 (n * 21) Q) :
    ∃ P' Q' : LaurentPolyY K, Pole m n P' Q' a b c t ∧
      IsPolynomialSupport P' ∧ IsPolynomialSupport Q' := by
  obtain ⟨_, _, h₂, hp₂, hq₂⟩ := h.cut (k := 3) (by decide) hp hq
  obtain ⟨_, _, h₁, hp₁, hq₁⟩ := h₂.cut (k := 2) (by decide) hp₂ hq₂
  obtain ⟨P', Q', h₀, hp₀, hq₀⟩ := h₁.cut (k := 1) (by decide) hp₁ hq₁
  exact ⟨P', Q', h₀, fun p h' => by simpa [weight] using hp₀ p h',
    fun p h' => by simpa [weight] using hq₀ p h'⟩

end
end TruthMines.JacobianF11
