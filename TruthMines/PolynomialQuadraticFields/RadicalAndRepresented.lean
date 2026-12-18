module

public import TruthMines.Core.NumberTheory.PowerFree.BelyiDivisors
public import TruthMines.PolynomialQuadraticFields.Squareclasses

/-!
# Unconditional Elkies–Granville polynomial radical bound and represented squarefree counts

Unconditional proofs of **Lemma 1** and the upper bound of **Theorem 3A** of Cutter, Granville,
and Tucker (*Canad. Math. Bull.* **46** (2003), 71–79):

* **Individual polynomial excess bound** (`polynomial_excess_upper_bound`): combines marked Belyi
  two-fibre pullbacks and signed `abc` primitive-triple counting
  (`TruthMines.Core.NumberTheory.PowerFree.large_values`) to prove
  `excess (|f(z)|) ≤ C_{f, ε} (max |z| 1)^{1 + ε}` for every `ℚ`-separable `f ∈ ℤ[X]`.
* **Unconditional Elkies–Granville radical bound** (`polynomial_radical_lower_bound`,
  Cutter–Granville–Tucker Lemma 1): for every `ℚ`-separable `f ∈ ℤ[X]` and `ε > 0`, there exists
  `c > 0` such that `radical(|f(z)|) ≥ c * (max |z| 1)^{deg f - 1 - ε}` whenever `f(z) ≠ 0`.
* **Represented squarefree integers** (`representedSquarefrees`, `representedSquarefreeCount`,
  `represented_squarefree_upper_bound`, Cutter–Granville–Tucker Theorem 3A upper bound): for every
  `ℚ`-separable `f ∈ ℤ[X]` of degree `d ≥ 3` and `ε > 0`,
  `A_f(D) ≤ C_{f, ε} * D^{1 / (d - 2) + ε}` for all `D ≥ 1`.
-/

@[expose] public noncomputable section

open Filter Finset Polynomial
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.PowerFree
open scoped Classical

namespace PolynomialQuadraticFields

/-! ## Belyi pullback + unconditional `abc` bound on repeated-factor excess -/

private lemma simple_comp_neg {F : ℤ[X]} (hF : Simple F) : Simple (F.comp (-X)) := by
  unfold Simple at hF ⊢
  have hmap : (F.comp (-X)).map (algebraMap ℤ ℚ) =
      (F.map (algebraMap ℤ ℚ)).comp (-X) := by
    rw [Polynomial.map_comp, Polynomial.map_neg, map_X]
  rw [hmap]
  set p : ℚ[X] := F.map (algebraMap ℤ ℚ)
  obtain ⟨u, v, huv⟩ := hF
  have hcomp := congrArg (fun Q : ℚ[X] => Q.comp (-X)) huv
  simp only [add_comp, mul_comp, one_comp] at hcomp
  have hderiv : derivative (p.comp (-X)) = -((derivative p).comp (-X)) := by
    rw [derivative_comp, derivative_neg, derivative_X]
    ring
  refine ⟨u.comp (-X), -(v.comp (-X)), ?_⟩
  rw [hderiv]
  calc u.comp (-X) * p.comp (-X) + -(v.comp (-X)) * -(derivative p).comp (-X)
      = u.comp (-X) * p.comp (-X) + v.comp (-X) * (derivative p).comp (-X) := by ring
    _ = 1 := hcomp

private lemma nat_polynomial_excess_upper_bound {F : ℤ[X]} (hF : Simple F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (excess (value F n) : ℝ) ≤ C * ((max n 1 : ℕ) : ℝ) ^ (1 + ε) := by
  obtain ⟨C₀, hC₀, hlv⟩ := large_values hF hε
  refine ⟨C₀ * (2 : ℝ) ^ (1 + ε), by positivity, fun n => ?_⟩
  rcases eq_or_lt_of_le (weight_nonneg F n) with hw0 | hw_pos
  · unfold weight at hw0
    rw [← hw0]
    positivity
  · have hsingle := hlv (n + 1) (by omega) (weight F n) hw_pos {n}
      (fun k hk => by rw [mem_singleton.mp hk]; exact mem_range.mpr (Nat.lt_succ_self n))
      (fun k hk => by rw [mem_singleton.mp hk])
    rw [card_singleton, Nat.cast_one, one_mul] at hsingle
    unfold weight at hsingle
    have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * ((max n 1 : ℕ) : ℝ) := by
      have : n + 1 ≤ 2 * max n 1 := by omega
      exact_mod_cast this
    calc (excess (value F n) : ℝ)
        ≤ C₀ * ((n + 1 : ℕ) : ℝ) ^ (1 + ε) := hsingle
      _ ≤ C₀ * (2 * ((max n 1 : ℕ) : ℝ)) ^ (1 + ε) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) hn1_le (by positivity)) hC₀.le
      _ = (C₀ * (2 : ℝ) ^ (1 + ε)) * ((max n 1 : ℕ) : ℝ) ^ (1 + ε) := by
          rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _), mul_assoc]

/-- **Unconditional polynomial repeated-factor excess bound**:
For every `ℚ`-separable integer polynomial `f ∈ ℤ[X]` and every `ε > 0`, there exists `C > 0`
such that `excess ((f.eval z).natAbs) ≤ C * (max |z| 1)^{1 + ε}` for all `z ∈ ℤ`. -/
theorem polynomial_excess_upper_bound {f : ℤ[X]}
    (hsep : (f.map (algebraMap ℤ ℚ)).Separable) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℤ,
      (excess (f.eval z).natAbs : ℝ) ≤ C * ((max z.natAbs 1 : ℕ) : ℝ) ^ (1 + ε) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := nat_polynomial_excess_upper_bound hsep hε
  obtain ⟨_, _, hb₂⟩ := nat_polynomial_excess_upper_bound (simple_comp_neg hsep) hε
  rename_i C₂ _
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun z => ?_⟩
  rcases le_or_gt 0 z with hz | hz
  · have hzeq : z = (z.natAbs : ℤ) := (Int.ofNat_natAbs_of_nonneg hz).symm
    have hval : (f.eval z).natAbs = value f z.natAbs := by
      unfold value; rw [← hzeq]
    rw [hval]
    exact (hb₁ z.natAbs).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (by positivity))
  · have hzeq : z = -(z.natAbs : ℤ) := by
      have := Int.ofNat_natAbs_of_nonpos hz.le
      omega
    have hval : (f.eval z).natAbs = value (f.comp (-X)) z.natAbs := by
      unfold value
      rw [eval_comp, eval_neg, eval_X, ← hzeq]
    rw [hval]
    exact (hb₂ z.natAbs).trans
      (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (by positivity))

/-! ## Cutter–Granville–Tucker Lemma 1 (unconditional Elkies–Granville radical bound) -/

private lemma poly_natAbs_lower_bound {f : ℤ[X]} (hd : 1 ≤ f.natDegree) :
    ∃ Z₀ : ℕ, 1 ≤ Z₀ ∧ ∀ z : ℤ, Z₀ ≤ z.natAbs →
      (1 / 2 : ℝ) * (z.natAbs : ℝ) ^ f.natDegree ≤ ((f.eval z).natAbs : ℝ) := by
  set d := f.natDegree
  have hf0 : f ≠ 0 := by intro h0; simp [h0, d] at hd
  set M_f : ℝ := 1 + ∑ j ∈ range d, |(f.coeff j : ℝ)|
  have hMf_pos : 0 < M_f := by
    have : 0 ≤ ∑ j ∈ range d, |(f.coeff j : ℝ)| := sum_nonneg fun _ _ => abs_nonneg _
    dsimp [M_f]; linarith
  set Z₀ : ℕ := Nat.ceil (2 * M_f) + 2
  refine ⟨Z₀, by dsimp [Z₀]; omega, fun z hz => ?_⟩
  have hz_ge1 : (1 : ℝ) ≤ (z.natAbs : ℝ) := by
    have : 1 ≤ z.natAbs := le_trans (by dsimp [Z₀]; omega) hz
    exact_mod_cast this
  have hz_gt_2M : 2 * M_f ≤ (z.natAbs : ℝ) := by
    have h1 : 2 * M_f ≤ (Nat.ceil (2 * M_f) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil (2 * M_f) + 2 : ℕ) : ℝ) ≤ (z.natAbs : ℝ) := by exact_mod_cast hz
    push_cast at h2
    linarith
  have habs_z : |(z : ℝ)| = (z.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have habs_ev : ((f.eval z).natAbs : ℝ) = |((f.eval z : ℤ) : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hev_split : ((f.eval z : ℤ) : ℝ) =
      (f.coeff d : ℝ) * (z : ℝ) ^ d + ∑ j ∈ range d, (f.coeff j : ℝ) * (z : ℝ) ^ j := by
    have := congrArg (Int.cast : ℤ → ℝ) (f.eval_eq_sum_range z)
    push_cast at this
    rw [this, sum_range_succ, add_comm]
  have hlead_ge : (z.natAbs : ℝ) ^ d ≤ |(f.coeff d : ℝ) * (z : ℝ) ^ d| := by
    rw [abs_mul, abs_pow, habs_z]
    have hlc_ge1 : (1 : ℝ) ≤ |(f.coeff d : ℝ)| := by
      have hlc_ne : f.coeff d ≠ 0 := leadingCoeff_ne_zero.mpr hf0
      have hnat : 1 ≤ (f.coeff d).natAbs := Int.natAbs_pos.mpr hlc_ne
      have hc : |(f.coeff d : ℝ)| = ((f.coeff d).natAbs : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      rw [hc]
      exact_mod_cast hnat
    exact le_mul_of_one_le_left (by positivity) hlc_ge1
  have hlow_le : |∑ j ∈ range d, (f.coeff j : ℝ) * (z : ℝ) ^ j| ≤
      (1 / 2 : ℝ) * (z.natAbs : ℝ) ^ d := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hsum_le : ∑ j ∈ range d, |(f.coeff j : ℝ) * (z : ℝ) ^ j| ≤
        M_f * (z.natAbs : ℝ) ^ (d - 1) := by
      calc ∑ j ∈ range d, |(f.coeff j : ℝ) * (z : ℝ) ^ j|
          ≤ ∑ j ∈ range d, |(f.coeff j : ℝ)| * (z.natAbs : ℝ) ^ (d - 1) := by
            refine sum_le_sum fun j hj => ?_
            rw [mem_range] at hj
            rw [abs_mul, abs_pow, habs_z]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz_ge1 (by omega)) (abs_nonneg _)
        _ = (∑ j ∈ range d, |(f.coeff j : ℝ)|) * (z.natAbs : ℝ) ^ (d - 1) := (sum_mul ..).symm
        _ ≤ M_f * (z.natAbs : ℝ) ^ (d - 1) :=
            mul_le_mul_of_nonneg_right (by dsimp [M_f]; linarith) (by positivity)
    refine hsum_le.trans ?_
    have hpow_d : (z.natAbs : ℝ) ^ d = (z.natAbs : ℝ) * (z.natAbs : ℝ) ^ (d - 1) := by
      rw [mul_comm, ← pow_succ, show d - 1 + 1 = d by omega]
    rw [hpow_d, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [hMf_pos]) (by positivity)
  rw [habs_ev, hev_split]
  set A := (f.coeff d : ℝ) * (z : ℝ) ^ d
  set B := ∑ j ∈ range d, (f.coeff j : ℝ) * (z : ℝ) ^ j
  have htri : |A| ≤ |A + B| + |B| := by
    calc |A| = |(A + B) - B| := by ring_nf
      _ ≤ |A + B| + |B| := abs_sub _ _
  linarith

/-- **Unconditional Elkies–Granville polynomial radical bound (Cutter–Granville–Tucker Lemma 1)**:
For every `ℚ`-separable polynomial `f ∈ ℤ[X]` and every `ε > 0`, there exists `c > 0` such that
for every `z ∈ ℤ` with `f(z) ≠ 0`,
`c * (max |z| 1)^{deg f - 1 - ε} ≤ radical (|f(z)|)`. -/
theorem polynomial_radical_lower_bound {f : ℤ[X]}
    (hsep : (f.map (algebraMap ℤ ℚ)).Separable) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℤ, f.eval z ≠ 0 →
      c * ((max z.natAbs 1 : ℕ) : ℝ) ^ ((f.natDegree : ℝ) - 1 - ε) ≤
        ((UniqueFactorizationMonoid.radical (f.eval z).natAbs : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos f.natDegree with hd0 | hd_pos
  · refine ⟨1, zero_lt_one, fun z _ => ?_⟩
    rw [hd0, Nat.cast_zero, one_mul]
    have hmax_ge1 : (1 : ℝ) ≤ ((max z.natAbs 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    have hexp_le : (0 : ℝ) - 1 - ε ≤ 0 := by linarith
    have hrpow_le1 : ((max z.natAbs 1 : ℕ) : ℝ) ^ ((0 : ℝ) - 1 - ε) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hmax_ge1 hexp_le).trans_eq (Real.rpow_zero _)
    have hrad_ge1 : (1 : ℝ) ≤ ((UniqueFactorizationMonoid.radical (f.eval z).natAbs : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.radical_pos (f.eval z).natAbs)
    exact hrpow_le1.trans hrad_ge1
  · obtain ⟨C_e, hC_e, hexcess⟩ := polynomial_excess_upper_bound hsep hε
    obtain ⟨Z₀, hZ₀_ge1, hgrowth⟩ := poly_natAbs_lower_bound hd_pos
    set d := f.natDegree
    set c_all : ℝ := min (1 / (2 * C_e)) (1 / ((Z₀ : ℝ) ^ (d : ℝ)))
    have hZ₀_pos : (0 : ℝ) < (Z₀ : ℝ) := Nat.cast_pos.mpr hZ₀_ge1
    have hc_pos : 0 < c_all := by dsimp [c_all]; positivity
    refine ⟨c_all, hc_pos, fun z _ => ?_⟩
    set X_z : ℝ := ((max z.natAbs 1 : ℕ) : ℝ)
    have hXz_ge1 : (1 : ℝ) ≤ X_z := by dsimp [X_z]; exact_mod_cast le_max_right _ _
    have hXz_pos : 0 < X_z := lt_of_lt_of_le zero_lt_one hXz_ge1
    by_cases hz : Z₀ ≤ z.natAbs
    · have hmax_eq : max z.natAbs 1 = z.natAbs := max_eq_left (hZ₀_ge1.trans hz)
      have hXz_eq : X_z = (z.natAbs : ℝ) := by dsimp [X_z]; rw [hmax_eq]
      have hprod_eq : ((UniqueFactorizationMonoid.radical (f.eval z).natAbs : ℕ) : ℝ) *
          (excess (f.eval z).natAbs : ℝ) = ((f.eval z).natAbs : ℝ) := by
        exact_mod_cast radical_excess (f.eval z).natAbs
      have hlb_val : (1 / 2 : ℝ) * X_z ^ (d : ℝ) ≤ ((f.eval z).natAbs : ℝ) := by
        rw [Real.rpow_natCast, hXz_eq]
        exact hgrowth z hz
      have hub_exc : (excess (f.eval z).natAbs : ℝ) ≤ C_e * X_z ^ (1 + ε) := hexcess z
      have hden_pos : 0 < C_e * X_z ^ (1 + ε) := by positivity
      have hmain : (1 / (2 * C_e)) * X_z ^ ((d : ℝ) - 1 - ε) ≤
          ((UniqueFactorizationMonoid.radical (f.eval z).natAbs : ℕ) : ℝ) := by
        apply le_of_mul_le_mul_right _ hden_pos
        have hexp_sum : ((d : ℝ) - 1 - ε) + (1 + ε) = (d : ℝ) := by ring
        calc (1 / (2 * C_e)) * X_z ^ ((d : ℝ) - 1 - ε) * (C_e * X_z ^ (1 + ε))
            = (1 / 2 : ℝ) * (X_z ^ ((d : ℝ) - 1 - ε) * X_z ^ (1 + ε)) := by
                field_simp [hC_e.ne']
          _ = (1 / 2 : ℝ) * X_z ^ (d : ℝ) := by
                rw [← Real.rpow_add hXz_pos, hexp_sum]
          _ ≤ ((f.eval z).natAbs : ℝ) := hlb_val
          _ = ((UniqueFactorizationMonoid.radical (f.eval z).natAbs : ℕ) : ℝ) *
                (excess (f.eval z).natAbs : ℝ) := hprod_eq.symm
          _ ≤ ((UniqueFactorizationMonoid.radical (f.eval z).natAbs : ℕ) : ℝ) *
                (C_e * X_z ^ (1 + ε)) :=
              mul_le_mul_of_nonneg_left hub_exc (Nat.cast_nonneg _)
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hmain
    · push Not at hz
      have hXz_le : X_z ≤ (Z₀ : ℝ) := by
        dsimp [X_z]
        exact_mod_cast (max_le hz.le hZ₀_ge1)
      have hrpow_le : X_z ^ ((d : ℝ) - 1 - ε) ≤ (Z₀ : ℝ) ^ (d : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hXz_ge1 (by linarith)).trans
          (Real.rpow_le_rpow hXz_pos.le hXz_le (Nat.cast_nonneg d))
      have hrad_ge1 : (1 : ℝ) ≤ ((UniqueFactorizationMonoid.radical (f.eval z).natAbs : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.radical_pos (f.eval z).natAbs)
      calc c_all * X_z ^ ((d : ℝ) - 1 - ε)
          ≤ (1 / ((Z₀ : ℝ) ^ (d : ℝ))) * ((Z₀ : ℝ) ^ (d : ℝ)) :=
            mul_le_mul (min_le_right _ _) hrpow_le (by positivity) (by positivity)
        _ = 1 := one_div_mul_cancel (Real.rpow_pos_of_pos hZ₀_pos _).ne'
        _ ≤ ((UniqueFactorizationMonoid.radical (f.eval z).natAbs : ℕ) : ℝ) := hrad_ge1

/-! ## Represented squarefree integers `A_f(D)` and Cutter–Granville–Tucker Theorem 3A (upper) -/

/-- Finite set of squarefree integers `s ∈ [-D, D]` represented by `f` up to squares, i.e.,
`f(n) = s * m²` for some `n, m ∈ ℤ` with `m ≠ 0` (Cutter–Granville–Tucker 2003, §1 & §3). -/
def representedSquarefrees (f : ℤ[X]) (D : ℕ) : Finset ℤ :=
  (Icc (-(D : ℤ)) (D : ℤ)).filter fun s : ℤ =>
    Squarefree s ∧ ∃ n m : ℤ, m ≠ 0 ∧ f.eval n = s * m ^ 2

/-- Counting function `A_f(D) = #(representedSquarefrees f D)` of Cutter–Granville–Tucker (2003). -/
def representedSquarefreeCount (f : ℤ[X]) (D : ℕ) : ℕ :=
  #(representedSquarefrees f D)

lemma mem_representedSquarefrees_iff {f : ℤ[X]} {D : ℕ} {s : ℤ} :
    s ∈ representedSquarefrees f D ↔
      s.natAbs ≤ D ∧ ∃ n : ℤ, f.eval n ≠ 0 ∧ sqfreePart (f.eval n) = s := by
  unfold representedSquarefrees
  rw [mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨_, _⟩, hsf, n, m, hm0, heq⟩
    have habs : s.natAbs ≤ D := by omega
    have hm_pos : 0 < m.natAbs := Int.natAbs_pos.mpr hm0
    have heq_nat : f.eval n = s * (m.natAbs : ℤ) ^ 2 := by
      rw [Int.natAbs_sq]
      exact heq
    have hfn : f.eval n ≠ 0 := by
      rw [heq]
      exact mul_ne_zero hsf.ne_zero (pow_ne_zero 2 hm0)
    exact ⟨habs, n, hfn, (eq_sqfreePart_and_sqRootFactor hsf hm_pos heq_nat).1⟩
  · rintro ⟨habs, n, hfn, rfl⟩
    refine ⟨⟨by omega, by omega⟩, squarefree_sqfreePart hfn, n, (sqRootFactor (f.eval n) : ℤ),
      Nat.cast_ne_zero.mpr (sqRootFactor_pos hfn).ne', (sqfreePart_mul_sq (f.eval n)).symm⟩

/-- **Cutter–Granville–Tucker Theorem 3A (upper bound)**:
For every `ℚ`-separable polynomial `f ∈ ℤ[X]` of degree `d ≥ 3` and every `ε > 0`, there exists
`C > 0` such that `A_f(D) ≤ C * D^{1 / (d - 2) + ε}` for all `D ≥ 1`. -/
theorem represented_squarefree_upper_bound {f : ℤ[X]}
    (hsep : (f.map (algebraMap ℤ ℚ)).Separable) (hd : 3 ≤ f.natDegree)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, 1 ≤ D →
      (representedSquarefreeCount f D : ℝ) ≤
        C * (D : ℝ) ^ (1 / ((f.natDegree : ℝ) - 2) + ε) := by
  set d := f.natDegree
  set u : ℝ := (d : ℝ) - 2
  have hu_ge1 : (1 : ℝ) ≤ u := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp [u]; linarith
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge1
  set η : ℝ := (ε * u ^ 2) / (2 * (1 + ε * u))
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hu_sub_pos : 0 < u - 2 * η := by
    have hrew : u - 2 * η = u / (1 + ε * u) := by
      dsimp [η]
      field_simp [show (1 + ε * u) ≠ 0 by positivity]
      ring
    rw [hrew]
    positivity
  set γ : ℝ := 1 / u + ε
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have hexp_inv : 1 / (u - 2 * η) = γ := by
    have hrew : u - 2 * η = u / (1 + ε * u) := by
      dsimp [η]
      field_simp [show (1 + ε * u) ≠ 0 by positivity]
      ring
    rw [hrew, one_div_div]
    dsimp [γ]
    field_simp [hu_pos.ne']
  obtain ⟨C_e, hC_e, hexcess⟩ := polynomial_excess_upper_bound hsep hη_pos
  obtain ⟨Z₀, hZ₀_ge1, hgrowth⟩ := poly_natAbs_lower_bound (by omega : 1 ≤ f.natDegree)
  set A_coef : ℝ := max (Z₀ : ℝ) ((2 * C_e ^ 2) ^ γ)
  have hA_pos : 0 < A_coef := lt_of_lt_of_le (Nat.cast_pos.mpr hZ₀_ge1) (le_max_left _ _)
  refine ⟨2 * A_coef + 1, by positivity, fun D hD => ?_⟩
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hD_pos : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le zero_lt_one hD_ge1
  have hDrpow_ge1 : (1 : ℝ) ≤ (D : ℝ) ^ γ := Real.one_le_rpow hD_ge1 hγ_pos.le
  set K_D : ℕ := Nat.floor (A_coef * (D : ℝ) ^ γ)
  have hsub : representedSquarefrees f D ⊆
      (Icc (-(K_D : ℤ)) (K_D : ℤ)).image (fun n : ℤ => sqfreePart (f.eval n)) := by
    intro s hs
    obtain ⟨hs_abs, n, hfn, hsq_eq⟩ := mem_representedSquarefrees_iff.mp hs
    suffices hn_le : n.natAbs ≤ K_D by
      refine mem_image.mpr ⟨n, mem_Icc.mpr ⟨by omega, by omega⟩, hsq_eq⟩
    apply Nat.le_floor
    by_cases hn_Z : n.natAbs < Z₀
    · calc (n.natAbs : ℝ) ≤ (Z₀ : ℝ) := by exact_mod_cast hn_Z.le
        _ ≤ A_coef * 1 := by rw [mul_one]; exact le_max_left _ _
        _ ≤ A_coef * (D : ℝ) ^ γ := mul_le_mul_of_nonneg_left hDrpow_ge1 hA_pos.le
    · push Not at hn_Z
      have hn_ge1 : 1 ≤ n.natAbs := hZ₀_ge1.trans hn_Z
      have hn_pos : (0 : ℝ) < (n.natAbs : ℝ) := Nat.cast_pos.mpr hn_ge1
      have hmax_n : max n.natAbs 1 = n.natAbs := max_eq_left hn_ge1
      set m := sqRootFactor (f.eval n)
      have hval_decomp : (f.eval n).natAbs = s.natAbs * m ^ 2 := by
        have := congrArg Int.natAbs (sqfreePart_mul_sq (f.eval n)).symm
        rw [hsq_eq, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at this
        exact this
      have hm_dvd_exc : m ∣ excess (f.eval n).natAbs := by
        have hsq_dvd : m ^ (1 + 1) ∣ (f.eval n).natAbs := ⟨s.natAbs, by rw [hval_decomp, mul_comm]⟩
        simpa using power_dvd_excess hsq_dvd
      have hm_le_exc : (m : ℝ) ≤ C_e * (n.natAbs : ℝ) ^ (1 + η) := by
        have h1 : (m : ℝ) ≤ (excess (f.eval n).natAbs : ℝ) := by
          exact_mod_cast Nat.le_of_dvd (excess_pos (Int.natAbs_pos.mpr hfn).ne') hm_dvd_exc
        have h2 := hexcess n
        rw [hmax_n] at h2
        exact h1.trans h2
      have hval_lb : (1 / 2 : ℝ) * (n.natAbs : ℝ) ^ (d : ℝ) ≤ ((f.eval n).natAbs : ℝ) := by
        rw [Real.rpow_natCast]
        exact hgrowth n hn_Z
      have hval_ub : ((f.eval n).natAbs : ℝ) ≤
          (D : ℝ) * C_e ^ 2 * (n.natAbs : ℝ) ^ (2 + 2 * η) := by
        have hcast : ((f.eval n).natAbs : ℝ) = (s.natAbs : ℝ) * (m : ℝ) ^ 2 := by
          exact_mod_cast hval_decomp
        have hs_D : (s.natAbs : ℝ) ≤ (D : ℝ) := by exact_mod_cast hs_abs
        have hm_sq : (m : ℝ) ^ 2 ≤ C_e ^ 2 * (n.natAbs : ℝ) ^ (2 + 2 * η) := by
          calc (m : ℝ) ^ 2
              ≤ (C_e * (n.natAbs : ℝ) ^ (1 + η)) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le_exc 2
            _ = C_e ^ 2 * ((n.natAbs : ℝ) ^ (1 + η)) ^ (2 : ℕ) := mul_pow _ _ _
            _ = C_e ^ 2 * (n.natAbs : ℝ) ^ (2 + 2 * η) := by
                rw [← Real.rpow_mul_natCast hn_pos.le]
                congr 2; ring
        rw [hcast]
        calc (s.natAbs : ℝ) * (m : ℝ) ^ 2
            ≤ (D : ℝ) * (C_e ^ 2 * (n.natAbs : ℝ) ^ (2 + 2 * η)) :=
              mul_le_mul hs_D hm_sq (by positivity) (by positivity)
          _ = (D : ℝ) * C_e ^ 2 * (n.natAbs : ℝ) ^ (2 + 2 * η) := by ring
      have hrpow_bound : (n.natAbs : ℝ) ^ (u - 2 * η) ≤ 2 * C_e ^ 2 * (D : ℝ) := by
        have hden : 0 < (n.natAbs : ℝ) ^ (2 + 2 * η) := Real.rpow_pos_of_pos hn_pos _
        apply le_of_mul_le_mul_right _ hden
        have hexp_d : (u - 2 * η) + (2 + 2 * η) = (d : ℝ) := by dsimp [u]; ring
        have hcomb := hval_lb.trans hval_ub
        calc (n.natAbs : ℝ) ^ (u - 2 * η) * (n.natAbs : ℝ) ^ (2 + 2 * η)
            = (n.natAbs : ℝ) ^ (d : ℝ) := by rw [← Real.rpow_add hn_pos, hexp_d]
          _ ≤ 2 * ((D : ℝ) * C_e ^ 2 * (n.natAbs : ℝ) ^ (2 + 2 * η)) := by linarith
          _ = (2 * C_e ^ 2 * (D : ℝ)) * (n.natAbs : ℝ) ^ (2 + 2 * η) := by ring
      calc (n.natAbs : ℝ)
          = ((n.natAbs : ℝ) ^ (u - 2 * η)) ^ γ := by
              rw [← Real.rpow_mul hn_pos.le, ← hexp_inv,
                mul_one_div_cancel hu_sub_pos.ne', Real.rpow_one]
        _ ≤ (2 * C_e ^ 2 * (D : ℝ)) ^ γ :=
              Real.rpow_le_rpow (by positivity) hrpow_bound hγ_pos.le
        _ = (2 * C_e ^ 2) ^ γ * (D : ℝ) ^ γ :=
              Real.mul_rpow (by positivity) hD_pos.le
        _ ≤ A_coef * (D : ℝ) ^ γ :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hcard_nat : representedSquarefreeCount f D ≤ 2 * K_D + 1 := by
    unfold representedSquarefreeCount
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    rw [Int.card_Icc]
    omega
  have hKD_le : (K_D : ℝ) ≤ A_coef * (D : ℝ) ^ γ :=
    Nat.floor_le (by positivity)
  calc (representedSquarefreeCount f D : ℝ)
      ≤ ((2 * K_D + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    _ = 2 * (K_D : ℝ) + 1 := by push_cast; ring
    _ ≤ 2 * (A_coef * (D : ℝ) ^ γ) + 1 * (D : ℝ) ^ γ := by
        linarith [hDrpow_ge1, mul_le_mul_of_nonneg_left hKD_le (by norm_num : (0 : ℝ) ≤ 2)]
    _ = (2 * A_coef + 1) * (D : ℝ) ^ (1 / ((f.natDegree : ℝ) - 2) + ε) := by
        dsimp [γ, u, d]; ring

end PolynomialQuadraticFields
