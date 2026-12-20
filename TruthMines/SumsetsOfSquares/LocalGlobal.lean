module

public import TruthMines.SumsetsOfSquares.Charts
public import TruthMines.Core.NumberTheory.AdelicPlaceCharges
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adelic local-global height balance on normalized `4 × 4` square grids

For any coprime `4 × 4` square grid `x : Fin 7 → ℕ` (`NormGrid4 x`):

1. **Finite places**: At every rational prime `p = w.resPrime.val`, coprimality supplies an
   anchor coordinate `x r₀` prime to `p`, and greedy `p`-adic parent selection produces an
   integral spanning-tree chart `c_w` whose vertex-difference valuation sum equals
   `∑_{t ≥ 1} (8 - K_t)`, where `K_t` is the number of distinct residue classes among the
   eight signed vertices modulo `p^t`. A sharp 8-vertex bipartite coloring inequality with
   anti-diagonal scaled weights `weight6 a j ∈ {2, 3}` shows that at every level
   `1 ≤ t ≤ E_max` (where `E_max = max_{a, j} v_p(u_a + v_j)` is even because every
   `u_a + v_j` is a positive square),
   `(∑_{a, j : p^t ∣ (u_a + v_j)} weight6 a j) + 3 ≤ 6 (8 - K_t)`.
   When `E_max ≥ 2`, the accumulated `+3 E_max ≥ 6` surplus absorbs the one-time nonunit chart
   penalty `6 · penalty_w ≤ 6 log p`.

2. **Archimedean place**: Choosing the star chart rooted at `0` with anchor `7` yields
   `log |J|_∞ - log(v₃⁷) = -∑_{k < 7} log x_k`.

3. **Global contradiction**: Summing over `Place ℚ` via the product formula and applying an
   exact transportation decomposition of `weight6` leaves a positive surplus
   `2 log(x₂ + x₆) ≥ 2 log max(x₂, x₆)` against the Vojta upper bound `log max(x₂, x₆)`
   (`6 · (1/6)`), forcing `x` onto the exceptional hypersurface `aeval (ratioVec x) P₀ = 0`
   whenever `max(x₂, x₆) ≥ max(B₀, 2)`.
-/

@[expose] public noncomputable section

open Real Finset MvPolynomial NumberField
  TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Arith.Gauge
  TruthMines.Core.NumberTheory.AdelicPlaceCharges
  TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian

namespace TruthMines.SumsetsOfSquares

/-! ## Sharp 8-vertex bipartite coloring inequality for `weight6` -/

private lemma subset_weight6_le :
    ∀ S T : Finset (Fin 4), 1 ≤ S.card + T.card → S.card + T.card ≤ 7 →
      ∑ a ∈ S, ∑ j ∈ T, weight6 a j ≤ 6 * (S.card + T.card - 1) := by
  decide

private lemma subset_weight6_strict_le :
    ∀ S T : Finset (Fin 4), 1 ≤ S.card → 1 ≤ T.card → S.card + T.card ≤ 7 →
      (∑ a ∈ S, ∑ j ∈ T, weight6 a j) + 3 ≤ 6 * (S.card + T.card - 1) := by
  decide

/-- If `col : Fin 8 → ℤ` takes at least two distinct values and assigns the same color to at least
one row vertex `a₀ < 4` and column vertex `j₀ + 4`, then the `weight6`-sum of bichromatic collisions
plus `3` is at most `6 * (8 - #(image col))`. -/
private lemma weight6_sum_le_of_coloring (col : Fin 8 → ℤ) (a₀ j₀ : Fin 4)
    (hmatch : col ⟨a₀.val, by omega⟩ = col ⟨j₀.val + 4, by omega⟩)
    (k₁ k₂ : Fin 8) (hk_ne : col k₁ ≠ col k₂) :
    (∑ a : Fin 4, ∑ j : Fin 4,
      if col ⟨a.val, by omega⟩ = col ⟨j.val + 4, by omega⟩ then weight6 a j else 0) + 3 ≤
      6 * (8 - (univ.image col).card) := by
  let C_set : Finset ℤ := univ.image col
  let A_r (r : ℤ) : Finset (Fin 4) := univ.filter (fun a : Fin 4 => col ⟨a.val, by omega⟩ = r)
  let B_r (r : ℤ) : Finset (Fin 4) := univ.filter (fun j : Fin 4 => col ⟨j.val + 4, by omega⟩ = r)
  have hA_sum : ∑ r ∈ C_set, (A_r r).card = 4 := by
    have hmaps : Set.MapsTo (fun a : Fin 4 => col ⟨a.val, by omega⟩)
        (↑(univ : Finset (Fin 4))) (↑C_set) :=
      fun a _ => mem_image_of_mem col (mem_univ _)
    have hfib := card_eq_sum_card_fiberwise hmaps
    simpa [A_r] using hfib.symm
  have hB_sum : ∑ r ∈ C_set, (B_r r).card = 4 := by
    have hmaps : Set.MapsTo (fun j : Fin 4 => col ⟨j.val + 4, by omega⟩)
        (↑(univ : Finset (Fin 4))) (↑C_set) :=
      fun j _ => mem_image_of_mem col (mem_univ _)
    have hfib := card_eq_sum_card_fiberwise hmaps
    simpa [B_r] using hfib.symm
  have hle7 : ∀ r : ℤ, (A_r r).card + (B_r r).card ≤ 7 := by
    intro r
    by_contra hgt
    have hA_le : (A_r r).card ≤ 4 := (card_le_univ _).trans (by simp)
    have hB_le : (B_r r).card ≤ 4 := (card_le_univ _).trans (by simp)
    have hA4 : A_r r = univ := eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
    have hB4 : B_r r = univ := eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
    have hall (k : Fin 8) : col k = r := by
      by_cases hk : k.val < 4
      · have hm : (⟨k.val, hk⟩ : Fin 4) ∈ A_r r := by rw [hA4]; exact mem_univ _
        simpa [A_r] using hm
      · have hm : (⟨k.val - 4, by omega⟩ : Fin 4) ∈ B_r r := by rw [hB4]; exact mem_univ _
        have hcol : col ⟨(⟨k.val - 4, by omega⟩ : Fin 4).val + 4, by omega⟩ = r :=
          (mem_filter.mp hm).2
        have hkeq : (⟨(⟨k.val - 4, by omega⟩ : Fin 4).val + 4, by omega⟩ : Fin 8) = k := by
          ext; dsimp; omega
        rwa [hkeq] at hcol
    exact hk_ne ((hall k₁).trans (hall k₂).symm)
  have hnonempty : ∀ r ∈ C_set, 1 ≤ (A_r r).card + (B_r r).card := by
    intro r hr
    obtain ⟨k, _, rfl⟩ := mem_image.mp hr
    by_cases hk : k.val < 4
    · have hmem : (⟨k.val, hk⟩ : Fin 4) ∈ A_r (col k) := mem_filter.mpr ⟨mem_univ _, rfl⟩
      have hpos : 0 < (A_r (col k)).card := card_pos.mpr ⟨_, hmem⟩
      omega
    · have hkeq : (⟨(⟨k.val - 4, by omega⟩ : Fin 4).val + 4, by omega⟩ : Fin 8) = k := by
        ext; dsimp; omega
      have hmem : (⟨k.val - 4, by omega⟩ : Fin 4) ∈ B_r (col k) :=
        mem_filter.mpr ⟨mem_univ _, congrArg col hkeq⟩
      have hpos : 0 < (B_r (col k)).card := card_pos.mpr ⟨_, hmem⟩
      omega
  have hsum_deg : ∑ r ∈ C_set, ((A_r r).card + (B_r r).card - 1) = 8 - C_set.card := by
    have hadd : (∑ r ∈ C_set, ((A_r r).card + (B_r r).card - 1)) + C_set.card = 8 := by
      have h1 : C_set.card = ∑ _r ∈ C_set, 1 := by simp
      rw [h1, ← sum_add_distrib]
      have heq : ∑ r ∈ C_set, ((A_r r).card + (B_r r).card - 1 + 1) =
          ∑ r ∈ C_set, ((A_r r).card + (B_r r).card) := by
        refine sum_congr rfl fun r hr => ?_
        have := hnonempty r hr
        omega
      rw [heq, sum_add_distrib, hA_sum, hB_sum]
    omega
  have hdecomp :
      (∑ a : Fin 4, ∑ j : Fin 4,
        if col ⟨a.val, by omega⟩ = col ⟨j.val + 4, by omega⟩ then weight6 a j else 0) =
      ∑ r ∈ C_set, ∑ a ∈ A_r r, ∑ j ∈ B_r r, weight6 a j := by
    have hmaps : Set.MapsTo (fun a : Fin 4 => col ⟨a.val, by omega⟩)
        (↑(univ : Finset (Fin 4))) (↑C_set) :=
      fun a _ => mem_image_of_mem col (mem_univ _)
    symm
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun r _ => sum_congr rfl fun a ha => ?_
    rw [sum_filter]
    have har : col ⟨a.val, by omega⟩ = r := (mem_filter.mp ha).2
    exact sum_congr rfl fun j _ => if_congr (by rw [har, eq_comm]) rfl rfl
  let r₀ : ℤ := col (⟨a₀.val, by omega⟩ : Fin 8)
  have hr₀_mem : r₀ ∈ C_set := mem_image_of_mem col (mem_univ (⟨a₀.val, by omega⟩ : Fin 8))
  have ha₀_pos : 1 ≤ (A_r r₀).card :=
    card_pos.mpr ⟨a₀, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hj₀_pos : 1 ≤ (B_r r₀).card :=
    card_pos.mpr ⟨j₀, mem_filter.mpr ⟨mem_univ _, hmatch.symm⟩⟩
  rw [hdecomp, ← hsum_deg, ← add_sum_erase _ _ hr₀_mem,
    ← add_sum_erase C_set (fun r => (A_r r).card + (B_r r).card - 1) hr₀_mem, Nat.mul_add]
  have hhead := subset_weight6_strict_le (A_r r₀) (B_r r₀) ha₀_pos hj₀_pos (hle7 r₀)
  have htail : ∑ r ∈ C_set.erase r₀, ∑ a ∈ A_r r, ∑ j ∈ B_r r, weight6 a j ≤
      6 * ∑ r ∈ C_set.erase r₀, ((A_r r).card + (B_r r).card - 1) := by
    rw [mul_sum]
    exact sum_le_sum fun r hr =>
      subset_weight6_le (A_r r) (B_r r) (hnonempty r (mem_of_mem_erase hr)) (hle7 r)
  omega

open scoped Classical

/-! ## Finite-place valuation identities and greedy spanning-tree selection -/

private lemma ord_nat_eq_factorization (w : FinPlace ℚ) {n : ℕ} (hn : n ≠ 0) :
    ord w.place (n : ℚ) = (n.factorization w.resPrime.val : ℝ) * log (w.resPrime.val : ℝ) := by
  let p := w.resPrime.val
  have hp : p.Prime := w.resPrime.property
  let e := n.factorization p
  have hdvd : p ^ e ∣ n := (hp.pow_dvd_iff_le_factorization hn).mpr le_rfl
  obtain ⟨m, hm⟩ := hdvd
  have hnot_dvd : ¬ p ∣ m := by
    intro hpm
    obtain ⟨k, rfl⟩ := hpm
    have hmore : p ^ (e + 1) ∣ n := ⟨k, by rw [hm, pow_succ]; ring⟩
    have hle := (hp.pow_dvd_iff_le_factorization hn).mp hmore
    omega
  have hcop_nat : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hnot_dvd
  have hcop_int : IsCoprime (p : ℤ) (m : ℤ) :=
    ⟨Nat.gcdA p m, Nat.gcdB p m, by
      rw [mul_comm (Nat.gcdA p m), mul_comm (Nat.gcdB p m), ← Nat.gcd_eq_gcd_ab,
        hcop_nat.gcd_eq_one]
      simp⟩
  have hm_unit : w.abv (m : ℚ) = 1 := unit_coprime w hcop_int w.abv_resPrime_lt_one.ne
  have habv_n : w.abv (n : ℚ) = ((p : ℝ)⁻¹) ^ e := by
    rw [hm, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, hm_unit, mul_one, w.abv_resPrime]
  change -log (w.abv (n : ℚ)) = (e : ℝ) * log (p : ℝ)
  rw [habv_n, log_pow, log_inv, mul_neg, neg_neg]

private lemma ord_int_eq_factorization (w : FinPlace ℚ) {z : ℤ} (hz : z ≠ 0) :
    ord w.place (z : ℚ) =
      (z.natAbs.factorization w.resPrime.val : ℝ) * log (w.resPrime.val : ℝ) := by
  have habv : w.abv (z : ℚ) = w.abv (z.natAbs : ℚ) := by
    rcases Int.natAbs_eq z with h | h
    · conv_lhs => rw [h, Int.cast_natCast]
    · conv_lhs => rw [h, Int.cast_neg, Int.cast_natCast]
      exact w.abv.map_neg (z.natAbs : ℚ)
  have hord : ord w.place (z : ℚ) = ord w.place (z.natAbs : ℚ) := by
    simp [ord, habv]
  rw [hord]
  exact ord_nat_eq_factorization w (Int.natAbs_ne_zero.mpr hz)

private lemma abv_int_eq_one_of_factorization_zero (w : FinPlace ℚ) {z : ℤ} (hz : z ≠ 0)
    (hf : z.natAbs.factorization w.resPrime.val = 0) :
    w.abv (z : ℚ) = 1 := by
  have hord := ord_int_eq_factorization w hz
  rw [hf, Nat.cast_zero, zero_mul] at hord
  have hlog : log (w.abv (z : ℚ)) = 0 := neg_eq_zero.mp hord
  have hpos : 0 < w.abv (z : ℚ) := w.abv.pos (Int.cast_ne_zero.mpr hz)
  exact ((log_eq_zero.mp hlog).resolve_left hpos.ne').resolve_right (by linarith)

private lemma step_finPlace_le_log (w : FinPlace ℚ) :
    step w.place ≤ log (w.resPrime.val : ℝ) := by
  have hp : w.resPrime.val.Prime := w.resPrime.property
  have hle := step_le_ord w hp.pos w.abv_resPrime_lt_one.ne
  have hord : ord w.place (w.resPrime.val : ℚ) = log (w.resPrime.val : ℝ) := by
    change -log (w.abv (w.resPrime.val : ℚ)) = _
    rw [w.abv_resPrime, log_inv, neg_neg]
  linarith

private lemma prime_pow_dvd_sub_iff_le_factorization {p t : ℕ} (hp : p.Prime) {z₁ z₂ : ℤ}
    (hne : z₁ - z₂ ≠ 0) :
    z₁ % ((p ^ t : ℕ) : ℤ) = z₂ % ((p ^ t : ℕ) : ℤ) ↔
      t ≤ (z₁ - z₂).natAbs.factorization p := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero,
    ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  exact hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hne)

private lemma even_factorization_square_pos {n : ℕ} (hn : 0 < n) (hsq : IsSquare n) (p : ℕ) :
    Even (n.factorization p) := by
  obtain ⟨r, rfl⟩ := hsq
  have hr : r ≠ 0 := fun h => hn.ne' (by simp [h])
  rw [← sq, Nat.factorization_pow]
  exact ⟨r.factorization p, by simp [two_mul]⟩

/-- Local gain of chart `c` at place `v : Place ℚ`. -/
private def placeGain (c : TreeChart) (x : Fin 7 → ℕ) (v : Place ℚ) : ℝ :=
  log (v.abv (treeJac c (ratioVec x))) - penalty v (treeCoord c (ratioVec x))

/-- At every finite place `w : FinPlace ℚ`, there exists a spanning-tree chart `c` whose
6-fold local gain minus `6 log |(x 6)^7|_w` dominates the `weight6`-sum of `ord_w (u_a + v_j)`. -/
private lemma exists_finPlace_chart {x : Fin 7 → ℕ} (hx : NormGrid4 x) (w : FinPlace ℚ) :
    ∃ c : TreeChart,
      (∑ p : Fin 4 × Fin 4,
        (weight6 p.1 p.2 : ℝ) * ord w.place ((rowVal x p.1 + colVal x p.2 : ℕ) : ℚ)) +
        6 * log (w.abv ((x 6 : ℚ) ^ 7)) ≤
        6 * placeGain c x w.place := by
  let p := w.resPrime.val
  have hp : p.Prime := w.resPrime.property
  have hlogp_pos : 0 < log (p : ℝ) := log_pos (by exact_mod_cast hp.one_lt)
  -- Step 1: Pick anchor `r₀ : Fin 7` with `¬ p ∣ x r₀` using `hx.coprime`.
  have hex_anc : ∃ r₀ : Fin 7, ¬ p ∣ x r₀ := by
    by_contra! hall
    have hdvd_gcd : p ∣ tupleGcd x := Finset.dvd_gcd fun k _ => hall k
    rw [hx.coprime] at hdvd_gcd
    exact hp.not_dvd_one hdvd_gcd
  obtain ⟨r₀, hr₀_not_dvd⟩ := hex_anc
  have hanc_natAbs : (signedVertex x (ancVertex r₀)).natAbs = x r₀ := by
    fin_cases r₀ <;> simp [ancVertex, signedVertex, rowVal, colVal]
  have hanc_fac0 : (signedVertex x (ancVertex r₀)).natAbs.factorization p = 0 := by
    rw [hanc_natAbs]
    exact Nat.factorization_eq_zero_of_not_dvd hr₀_not_dvd
  have hanc_unit : w.abv (signedVertex x (ancVertex r₀) : ℚ) = 1 :=
    abv_int_eq_one_of_factorization_zero w (hx.signedVertex_anc_ne_zero r₀) hanc_fac0
  -- Step 2: Greedy `p`-adic parent choice for each `m : Fin 6`.
  let edgeVp (m : Fin 6) (idx : Fin (m.val + 2)) : ℕ :=
    (signedVertex x (remVertex r₀ m) -
      signedVertex x (visited r₀ ⟨idx.val, by omega⟩)).natAbs.factorization p
  have hex_par (m : Fin 6) :
      ∃ idx : Fin (m.val + 2), ∀ idx' : Fin (m.val + 2), edgeVp m idx' ≤ edgeVp m idx := by
    obtain ⟨idx, _, hmax⟩ := exists_max_image univ (edgeVp m) univ_nonempty
    exact ⟨idx, fun idx' => hmax idx' (mem_univ _)⟩
  choose parents hparents using hex_par
  let c : TreeChart := (r₀, parents)
  let M_val (m : Fin 6) : ℕ := edgeVp m (parents m)
  refine ⟨c, ?_⟩
  -- Step 3: Compute `log (w.abv (treeJac c (ratioVec x)))`.
  have hsign_unit : w.abv (anchorSign r₀ : ℚ) = 1 := by
    have habs := anchorSign_abs r₀
    rcases abs_cases (anchorSign r₀) with ⟨h1, _⟩ | ⟨h1, _⟩
    · have : anchorSign r₀ = 1 := by omega
      simp [this]
    · have : anchorSign r₀ = -1 := by omega
      simp [this]
  have hx6_ne : (x 6 : ℚ) ^ 7 ≠ 0 := pow_ne_zero 7 (Nat.cast_ne_zero.mpr (hx.pos 6).ne')
  have hdiff_ne (m : Fin 6) :
      ((signedVertex x (remVertex r₀ m) - signedVertex x (parentVertex c m) : ℤ) : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (hx.signedVertex_diff_ne_zero c m)
  have hlog_jac :
      log (w.abv (treeJac c (ratioVec x))) =
        log (w.abv ((x 6 : ℚ) ^ 7)) + (∑ m : Fin 6, (M_val m : ℝ)) * log (p : ℝ) := by
    rw [hx.treeJac_eq c]
    change log (w.abv ((anchorSign r₀ : ℚ) * (x 6 : ℚ) ^ 7 /
      ((signedVertex x (ancVertex r₀) : ℚ) *
        ∏ m : Fin 6,
          ((signedVertex x (remVertex r₀ m) - signedVertex x (parentVertex c m) : ℤ) : ℚ)))) = _
    have hprod_pos : 0 < w.abv (∏ m : Fin 6,
        ((signedVertex x (remVertex r₀ m) - signedVertex x (parentVertex c m) : ℤ) : ℚ)) :=
      w.abv.pos (prod_ne_zero_iff.mpr fun m _ => hdiff_ne m)
    rw [map_div₀, map_mul, map_mul, hsign_unit, hanc_unit, one_mul, one_mul,
      log_div (w.abv.pos hx6_ne).ne' hprod_pos.ne', map_prod,
      log_prod (fun m _ => (w.abv.pos (hdiff_ne m)).ne'), sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    rw [sum_mul]
    refine sum_congr rfl fun m _ => ?_
    exact ord_int_eq_factorization w (hx.signedVertex_diff_ne_zero c m)
  -- Step 4: Evaluate LHS `ord` sum in terms of `(rowVal x a + colVal x j).factorization p`.
  have hrc_pos (a j : Fin 4) : 0 < rowVal x a + colVal x j := by
    have hcj : 0 < colVal x j := by fin_cases j <;> exact hx.pos _
    omega
  have hlhs_ord :
      (∑ q : Fin 4 × Fin 4,
        (weight6 q.1 q.2 : ℝ) * ord w.place ((rowVal x q.1 + colVal x q.2 : ℕ) : ℚ)) =
      ((∑ q : Fin 4 × Fin 4,
        weight6 q.1 q.2 * (rowVal x q.1 + colVal x q.2).factorization p : ℕ) : ℝ) *
        log (p : ℝ) := by
    rw [Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun q _ => ?_
    rw [ord_nat_eq_factorization w (hrc_pos q.1 q.2).ne', Nat.cast_mul, mul_assoc]
  -- Let `E_max` be the maximum `p`-adic valuation over the 16 square grid entries.
  obtain ⟨q₀, _, hq₀_max⟩ := exists_max_image (univ : Finset (Fin 4 × Fin 4))
    (fun q => (rowVal x q.1 + colVal x q.2).factorization p) univ_nonempty
  let E_max : ℕ := (rowVal x q₀.1 + colVal x q₀.2).factorization p
  have hE_even : Even E_max :=
    even_factorization_square_pos (hrc_pos q₀.1 q₀.2) (hx.squares q₀.1 q₀.2) p
  by_cases hE0 : E_max = 0
  · -- Case `E_max = 0`: every `u_a + v_j` is coprime to `p`, so LHS weight sum is `0`.
    have hsum0 : ∑ q : Fin 4 × Fin 4,
        weight6 q.1 q.2 * (rowVal x q.1 + colVal x q.2).factorization p = 0 := by
      refine sum_eq_zero fun q _ => ?_
      have hle0 : (rowVal x q.1 + colVal x q.2).factorization p ≤ 0 :=
        hE0 ▸ hq₀_max q (mem_univ q)
      simp [Nat.eq_zero_of_le_zero hle0]
    rw [hlhs_ord, hsum0, Nat.cast_zero, zero_mul, zero_add]
    unfold placeGain
    change 6 * log (w.abv ((x 6 : ℚ) ^ 7)) ≤
      6 * (log (w.abv (treeJac c (ratioVec x))) - penalty w.place (treeCoord c (ratioVec x)))
    rw [hlog_jac]
    by_cases hM0 : ∑ m : Fin 6, M_val m = 0
    · have hall0 (m : Fin 6) : M_val m = 0 :=
        Nat.eq_zero_of_le_zero ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ m)).trans hM0.le)
      have hunit_all (m : Fin 6) : w.place.abv (treeCoord c (ratioVec x) m) = 1 := by
        change w.abv (treeCoord c (ratioVec x) m) = 1
        rw [hx.treeCoord_eq c m, map_div₀, hanc_unit, div_one]
        exact abv_int_eq_one_of_factorization_zero w (hx.signedVertex_diff_ne_zero c m) (hall0 m)
      rw [penalty_of_unit hunit_all]
      have hMr0 : ∑ m : Fin 6, (M_val m : ℝ) = 0 := by
        simp [hall0]
      rw [hMr0, zero_mul, add_zero, sub_zero]
    · have hM_ge1 : (1 : ℝ) ≤ ∑ m : Fin 6, (M_val m : ℝ) := by
        have : 1 ≤ ∑ m : Fin 6, M_val m := Nat.pos_of_ne_zero hM0
        exact_mod_cast this
      have hpen_le : penalty w.place (treeCoord c (ratioVec x)) ≤ log (p : ℝ) :=
        (penalty_le w.place _).trans (step_finPlace_le_log w)
      have hprod_ge : log (p : ℝ) ≤ (∑ m : Fin 6, (M_val m : ℝ)) * log (p : ℝ) := by
        nlinarith
      linarith
  · -- Case `E_max > 0`: since `E_max` is even, `2 ≤ E_max`.
    obtain ⟨T, hT_eq⟩ := hE_even
    have hE_ge2 : 2 ≤ E_max := by omega
    -- Layer-counting identity at each level `t ≥ 1`.
    have hlayer : ∀ t ∈ Icc 1 E_max,
        (∑ a : Fin 4, ∑ j : Fin 4,
          if p ^ t ∣ (rowVal x a + colVal x j) then weight6 a j else 0) + 3 ≤
          6 * (univ.filter (fun m : Fin 6 => t ≤ M_val m)).card := by
      intro t ht
      have ht1 : 1 ≤ t := (mem_Icc.mp ht).1
      have htE : t ≤ E_max := (mem_Icc.mp ht).2
      let col_t (k : Fin 8) : ℤ := signedVertex x k % ((p ^ t : ℕ) : ℤ)
      -- First verify `col_t` matches `p^t ∣ (rowVal x a + colVal x j)`.
      have hcol_iff (a j : Fin 4) :
          col_t ⟨a.val, by omega⟩ = col_t ⟨j.val + 4, by omega⟩ ↔
            p ^ t ∣ (rowVal x a + colVal x j) := by
        have hdiff_eq : signedVertex x ⟨a.val, by omega⟩ -
            signedVertex x ⟨j.val + 4, by omega⟩ = ((rowVal x a + colVal x j : ℕ) : ℤ) := by
          have ha_lt : a.val < 4 := a.isLt
          have hj_not : ¬ (j.val + 4 < 4) := by omega
          have hj_sub : j.val + 4 - 4 = j.val := by omega
          simp [signedVertex, ha_lt, hj_not, hj_sub, sub_neg_eq_add]
        have hne_sub : signedVertex x ⟨a.val, by omega⟩ -
            signedVertex x ⟨j.val + 4, by omega⟩ ≠ 0 := by
          rw [hdiff_eq]
          exact Int.natCast_ne_zero.mpr (hrc_pos a j).ne'
        rw [show col_t ⟨a.val, by omega⟩ = col_t ⟨j.val + 4, by omega⟩ ↔
          t ≤ (signedVertex x ⟨a.val, by omega⟩ -
            signedVertex x ⟨j.val + 4, by omega⟩).natAbs.factorization p from
          prime_pow_dvd_sub_iff_le_factorization hp hne_sub]
        rw [hdiff_eq, Int.natAbs_natCast]
        exact (hp.pow_dvd_iff_le_factorization (hrc_pos a j).ne').symm
      -- Verify `q₀` collides at level `t` since `t ≤ E_max`.
      have hq₀_match : col_t ⟨q₀.1.val, by omega⟩ = col_t ⟨q₀.2.val + 4, by omega⟩ :=
        (hcol_iff q₀.1 q₀.2).mpr ((hp.pow_dvd_iff_le_factorization (hrc_pos q₀.1 q₀.2).ne').mpr htE)
      -- Count `(univ.image col_t).card` via first appearances along `visited r₀`.
      let isFirst (idx : Fin 8) : Prop :=
        ∀ prev : Fin 8, prev < idx → col_t (visited r₀ idx) ≠ col_t (visited r₀ prev)
      let firstSet := univ.filter isFirst
      let repeatSet := univ.filter (fun idx => ¬ isFirst idx)
      have hfirst_card : firstSet.card = (univ.image col_t).card := by
        refine card_bij (fun idx _ => col_t (visited r₀ idx)) ?_ ?_ ?_
        · intro idx _
          exact mem_image_of_mem col_t (mem_univ _)
        · intro i₁ hi₁ i₂ hi₂ heq
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact ((mem_filter.mp hi₂).2 i₁ hlt) heq.symm
          · exact ((mem_filter.mp hi₁).2 i₂ hgt) heq
        · intro r hr
          obtain ⟨k, _, rfl⟩ := mem_image.mp hr
          have hsurj : Function.Surjective (visited r₀) :=
            (Finite.injective_iff_bijective.mp (visited_injective r₀)).2
          obtain ⟨idx₀, hidx₀⟩ := hsurj k
          let fib := univ.filter (fun idx : Fin 8 => col_t (visited r₀ idx) = col_t k)
          have hfib_ne : fib.Nonempty := ⟨idx₀, mem_filter.mpr ⟨mem_univ _, by rw [hidx₀]⟩⟩
          let m_min := fib.min' hfib_ne
          have hm_mem := min'_mem fib hfib_ne
          have hm_col : col_t (visited r₀ m_min) = col_t k := (mem_filter.mp hm_mem).2
          refine ⟨m_min, mem_filter.mpr ⟨mem_univ _, fun prev hlt hcol => ?_⟩, hm_col⟩
          have hprev_mem : prev ∈ fib := mem_filter.mpr ⟨mem_univ _, hcol.symm.trans hm_col⟩
          exact (min'_le fib prev hprev_mem).not_gt hlt
      have hrepeat_card : repeatSet.card = 8 - (univ.image col_t).card := by
        have hpart : firstSet.card + repeatSet.card = 8 := by
          simpa [firstSet, repeatSet] using
            Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 8))) isFirst
        omega
      -- Show `repeatSet` corresponds bijectively to `{m : Fin 6 | t ≤ M_val m}`.
      have h0_first : isFirst 0 := fun prev hlt => (Nat.not_lt_zero prev.val hlt).elim
      have h1_first : isFirst 1 := by
        intro prev hlt
        have hp0 : prev = 0 := Fin.ext (by omega)
        subst hp0
        have hv1 : visited r₀ 1 = ancVertex r₀ := rfl
        have hv0 : visited r₀ 0 = 0 := rfl
        rw [hv1, hv0]
        intro hcol
        have hs0 : signedVertex x 0 = 0 := rfl
        have hle_fac := (prime_pow_dvd_sub_iff_le_factorization hp
          (by rw [hs0, sub_zero]; exact hx.signedVertex_anc_ne_zero r₀)).mp hcol
        rw [hs0, sub_zero, hanc_fac0] at hle_fac
        omega
      have hrem_repeat (m : Fin 6) : ¬ isFirst ⟨m.val + 2, by omega⟩ ↔ t ≤ M_val m := by
        simp only [isFirst, not_forall, Classical.not_not]
        have hvm : visited r₀ ⟨m.val + 2, by omega⟩ = remVertex r₀ m := by simp [visited]
        rw [hvm]
        constructor
        · rintro ⟨prev, hlt, hcol⟩
          let p_idx : Fin (m.val + 2) := ⟨prev.val, hlt⟩
          have hne_sub : signedVertex x (remVertex r₀ m) -
              signedVertex x (visited r₀ prev) ≠ 0 := by
            rw [← hvm]
            exact sub_ne_zero.mpr fun h =>
              hlt.ne' (visited_injective r₀ (signedVertex_injective hx h))
          have hle_prev := (prime_pow_dvd_sub_iff_le_factorization hp hne_sub).mp hcol
          exact hle_prev.trans (hparents m p_idx)
        · intro hle_M
          let p_idx := parents m
          refine ⟨⟨p_idx.val, by omega⟩, p_idx.isLt, ?_⟩
          exact (prime_pow_dvd_sub_iff_le_factorization hp
            (hx.signedVertex_diff_ne_zero c m)).mpr hle_M
      have hrepeat_eq : repeatSet =
          (univ.filter (fun m : Fin 6 => t ≤ M_val m)).image
            (fun m : Fin 6 => (⟨m.val + 2, by omega⟩ : Fin 8)) := by
        ext idx
        simp only [repeatSet, mem_filter, mem_univ, true_and, mem_image]
        constructor
        · intro hnot
          have hge2 : 2 ≤ idx.val := by
            by_contra hlt2
            have h01 : idx = 0 ∨ idx = 1 := by
              rcases Nat.lt_trichotomy idx.val 1 with h0 | h1 | h2
              · left; exact Fin.ext (by omega)
              · right; exact Fin.ext h1
              · omega
            rcases h01 with rfl | rfl
            · exact hnot h0_first
            · exact hnot h1_first
          let m : Fin 6 := ⟨idx.val - 2, by omega⟩
          have hm_idx : (⟨m.val + 2, by omega⟩ : Fin 8) = idx := Fin.ext (by dsimp [m]; omega)
          rw [← hm_idx] at hnot
          exact ⟨m, (hrem_repeat m).mp hnot, hm_idx⟩
        · rintro ⟨m, hm, rfl⟩
          exact (hrem_repeat m).mpr hm
      have hcard_m : (univ.filter (fun m : Fin 6 => t ≤ M_val m)).card =
          8 - (univ.image col_t).card := by
        rw [← hrepeat_card, hrepeat_eq, card_image_of_injective]
        intro m₁ m₂ heq
        have hval := congrArg Fin.val heq
        dsimp at hval
        exact Fin.ext (by omega)
      have hcol_ne : col_t (ancVertex r₀) ≠ col_t 0 := by
        simpa [visited] using h1_first 0 (by decide)
      have hcol_ineq :=
        weight6_sum_le_of_coloring col_t q₀.1 q₀.2 hq₀_match (ancVertex r₀) 0 hcol_ne
      rw [← hcard_m] at hcol_ineq
      have hsum_eq :
          (∑ a : Fin 4, ∑ j : Fin 4,
            if p ^ t ∣ (rowVal x a + colVal x j) then weight6 a j else 0) =
          (∑ a : Fin 4, ∑ j : Fin 4,
            if col_t ⟨a.val, by omega⟩ = col_t ⟨j.val + 4, by omega⟩ then weight6 a j else 0) :=
        sum_congr rfl fun a _ => sum_congr rfl fun j _ =>
          if_congr (hcol_iff a j).symm rfl rfl
      rwa [hsum_eq]
    -- Sum `hlayer` over `t ∈ Icc 1 E_max`.
    have hsum_layers := sum_le_sum hlayer
    have hlhs_layers :
        ∑ t ∈ Icc 1 E_max,
          ((∑ a : Fin 4, ∑ j : Fin 4,
            if p ^ t ∣ (rowVal x a + colVal x j) then weight6 a j else 0) + 3) =
        (∑ q : Fin 4 × Fin 4,
          weight6 q.1 q.2 * (rowVal x q.1 + colVal x q.2).factorization p) + 3 * E_max := by
      rw [sum_add_distrib, sum_const, Nat.card_Icc, show E_max + 1 - 1 = E_max by omega,
        smul_eq_mul, mul_comm E_max 3]
      congr 1
      rw [Fintype.sum_prod_type]
      simp_rw [sum_comm (s := Icc 1 E_max)]
      refine sum_congr rfl fun a _ => ?_
      refine sum_congr rfl fun j _ => ?_
      let e_aj := (rowVal x a + colVal x j).factorization p
      have he_le : e_aj ≤ E_max := hq₀_max (a, j) (mem_univ _)
      have hiff_t : ∀ t ∈ Icc 1 E_max,
          (p ^ t ∣ (rowVal x a + colVal x j) ↔ t ≤ e_aj) :=
        fun t _ => hp.pow_dvd_iff_le_factorization (hrc_pos a j).ne'
      have hrew : ∑ t ∈ Icc 1 E_max,
          (if p ^ t ∣ (rowVal x a + colVal x j) then weight6 a j else 0) =
          ∑ t ∈ (Icc 1 E_max).filter (fun t => t ≤ e_aj), weight6 a j := by
        rw [sum_filter]
        exact sum_congr rfl fun t ht => by simp [hiff_t t ht]
      have hfilt_eq : (Icc 1 E_max).filter (fun t => t ≤ e_aj) = Icc 1 e_aj := by
        ext t
        simp only [mem_filter, mem_Icc]
        omega
      rw [hrew, hfilt_eq, sum_const, Nat.card_Icc, show e_aj + 1 - 1 = e_aj by omega,
        smul_eq_mul, mul_comm]
    have hrhs_layers :
        ∑ t ∈ Icc 1 E_max, 6 * (univ.filter (fun m : Fin 6 => t ≤ M_val m)).card ≤
          6 * ∑ m : Fin 6, M_val m := by
      rw [← mul_sum]
      apply Nat.mul_le_mul_left
      simp_rw [card_filter]
      rw [sum_comm]
      refine sum_le_sum fun m _ => ?_
      rw [← card_filter]
      have hsub : (Icc 1 E_max).filter (fun t => t ≤ M_val m) ⊆ Icc 1 (M_val m) := by
        intro t ht
        simp only [mem_filter, mem_Icc] at ht ⊢
        omega
      exact (card_le_card hsub).trans (by simp [Nat.card_Icc])
    let S_nat : ℕ :=
      ∑ q : Fin 4 × Fin 4, weight6 q.1 q.2 * (rowVal x q.1 + colVal x q.2).factorization p
    have hnat_ineq : S_nat + 6 ≤ 6 * ∑ m : Fin 6, M_val m := by
      have h1 : S_nat + 3 * E_max ≤ 6 * ∑ m : Fin 6, M_val m :=
        hlhs_layers ▸ hsum_layers.trans hrhs_layers
      omega
    have hreal_ineq :
        ((S_nat : ℝ) + 6) * log (p : ℝ) ≤
          6 * ((∑ m : Fin 6, (M_val m : ℝ)) * log (p : ℝ)) := by
      have hcast : ((S_nat + 6 : ℕ) : ℝ) ≤ ((6 * ∑ m : Fin 6, M_val m : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat_ineq
      simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sum] at hcast
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcast hlogp_pos.le
    have hpen_le : penalty w.place (treeCoord c (ratioVec x)) ≤ log (p : ℝ) :=
      (penalty_le w.place _).trans (step_finPlace_le_log w)
    rw [hlhs_ord]
    unfold placeGain
    change (S_nat : ℝ) * log (p : ℝ) + 6 * log (w.abv ((x 6 : ℚ) ^ 7)) ≤
      6 * (log (w.abv (treeJac c (ratioVec x))) - penalty w.place (treeCoord c (ratioVec x)))
    rw [hlog_jac]
    linarith only [hreal_ineq, hpen_le]

/-! ## Infinite-place star chart evaluation -/

/-- Star chart anchored at vertex `7` (`r₀ = 6`) with all six edges rooted at vertex `0`. -/
private def starChart : TreeChart :=
  (6, fun _ => ⟨0, by omega⟩)

private lemma remVertex_star (m : Fin 6) : remVertex starChart.1 m = m.castSucc.succ := by
  revert m
  decide

private lemma infPlace_gain_eq {x : Fin 7 → ℕ} (hx : NormGrid4 x) (w : InfinitePlace ℚ) :
    placeGain starChart x (.inf w) =
      log ((Place.inf w).abv ((x 6 : ℚ) ^ 7)) - ∑ k : Fin 7, log (x k : ℝ) := by
  have hpen0 : penalty (Place.inf w) (treeCoord starChart (ratioVec x)) = 0 :=
    le_antisymm (penalty_le _ _) (penalty_nonneg _ _)
  unfold placeGain
  rw [hpen0, sub_zero, hx.treeJac_eq starChart, at_infinity, at_infinity]
  have hanc : signedVertex x (ancVertex starChart.1) = -(x 6 : ℤ) := rfl
  have hx_pos (k : Fin 7) : (0 : ℝ) < (x k : ℝ) := Nat.cast_pos.mpr (hx.pos k)
  have hrem_diff (m : Fin 6) :
      |(signedVertex x (remVertex starChart.1 m) -
        signedVertex x (parentVertex starChart m) : ℝ)| = (x m.castSucc : ℝ) := by
    have hpar : signedVertex x (parentVertex starChart m) = 0 := rfl
    rw [hpar, Int.cast_zero, sub_zero, remVertex_star m]
    fin_cases m <;>
      simp [signedVertex, rowVal, colVal, abs_of_pos (hx_pos _)]
  have hsign : (anchorSign starChart.1 : ℚ) = 1 := rfl
  rw [hsign, one_mul, hanc]
  push_cast
  rw [abs_div, abs_of_pos (pow_pos (hx_pos 6) 7), abs_mul, abs_neg, abs_of_pos (hx_pos 6),
    Finset.abs_prod]
  simp_rw [hrem_diff]
  have hprod7 : (x 6 : ℝ) * (∏ m : Fin 6, (x m.castSucc : ℝ)) = ∏ k : Fin 7, (x k : ℝ) := by
    rw [mul_comm]
    exact (Fin.prod_univ_castSucc (fun k : Fin 7 => (x k : ℝ))).symm
  rw [hprod7, log_div (pow_pos (hx_pos 6) 7).ne' (prod_pos fun k _ => hx_pos k).ne',
    log_prod fun k _ => (hx_pos k).ne']

/-! ## Exact Archimedean transportation lower bound and global contradiction -/

private lemma archimedean_transportation_ge {x : Fin 7 → ℕ} (hx : NormGrid4 x) :
    2 * log ((max (x 2) (x 6) : ℕ) : ℝ) ≤
      (∑ q : Fin 4 × Fin 4,
        (weight6 q.1 q.2 : ℝ) * log ((rowVal x q.1 + colVal x q.2 : ℕ) : ℝ)) -
        6 * ∑ k : Fin 7, log (x k : ℝ) := by
  let L (a j : Fin 4) : ℝ := log ((rowVal x a + colVal x j : ℕ) : ℝ)
  let X (k : Fin 7) : ℝ := log (x k : ℝ)
  have hpos (k : Fin 7) : (0 : ℝ) < (x k : ℝ) := Nat.cast_pos.mpr (hx.pos k)
  have hL00 : L 0 0 = X 3 := by simp [L, X, rowVal, colVal]
  have hL01 : L 0 1 = X 4 := by simp [L, X, rowVal, colVal]
  have hL02 : L 0 2 = X 5 := by simp [L, X, rowVal, colVal]
  have hL03 : L 0 3 = X 6 := by simp [L, X, rowVal, colVal]
  have hU0 (j : Fin 4) : X 0 ≤ L 1 j :=
    log_le_log (hpos 0) (by exact_mod_cast (show x 0 ≤ x 0 + colVal x j from Nat.le_add_right _ _))
  have hU1 (j : Fin 4) : X 1 ≤ L 2 j :=
    log_le_log (hpos 1) (by exact_mod_cast (show x 1 ≤ x 1 + colVal x j from Nat.le_add_right _ _))
  have hU2 (j : Fin 4) : X 2 ≤ L 3 j :=
    log_le_log (hpos 2) (by exact_mod_cast (show x 2 ≤ x 2 + colVal x j from Nat.le_add_right _ _))
  have hV0 (a : Fin 4) : X 3 ≤ L a 0 :=
    log_le_log (hpos 3) (by exact_mod_cast (show x 3 ≤ rowVal x a + x 3 from Nat.le_add_left _ _))
  have hV1 (a : Fin 4) : X 4 ≤ L a 1 :=
    log_le_log (hpos 4) (by exact_mod_cast (show x 4 ≤ rowVal x a + x 4 from Nat.le_add_left _ _))
  have hV2 (a : Fin 4) : X 5 ≤ L a 2 :=
    log_le_log (hpos 5) (by exact_mod_cast (show x 5 ≤ rowVal x a + x 5 from Nat.le_add_left _ _))
  have hV3 (a : Fin 4) : X 6 ≤ L a 3 :=
    log_le_log (hpos 6) (by exact_mod_cast (show x 6 ≤ rowVal x a + x 6 from Nat.le_add_left _ _))
  have h10_u := hU0 0; have h10_v := hV0 1
  have h11_u := hU0 1; have h11_v := hV1 1
  have h12_u := hU0 2
  have h13_u := hU0 3; have h13_v := hV3 1
  have h20_u := hU1 0; have h20_v := hV0 2
  have h21_u := hU1 1
  have h22_u := hU1 2; have h22_v := hV2 2
  have h23_u := hU1 3; have h23_v := hV3 2
  have h30_u := hU2 0
  have h31_u := hU2 1; have h31_v := hV1 3
  have h32_u := hU2 2; have h32_v := hV2 3
  have h33_u := hU2 3
  have hmax_le : log ((max (x 2) (x 6) : ℕ) : ℝ) ≤ L 3 3 := by
    have hmax_pos : (0 : ℝ) < ((max (x 2) (x 6) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr ((hx.pos 2).trans_le (le_max_left _ _))
    refine log_le_log hmax_pos ?_
    have : max (x 2) (x 6) ≤ rowVal x 3 + colVal x 3 := by
      simp [rowVal, colVal]
    exact_mod_cast this
  have hsum16 :
      (∑ q : Fin 4 × Fin 4,
        (weight6 q.1 q.2 : ℝ) * log ((rowVal x q.1 + colVal x q.2 : ℕ) : ℝ)) =
      3 * L 0 0 + 3 * L 0 1 + 3 * L 0 2 + 2 * L 0 3 +
      3 * L 1 0 + 3 * L 1 1 + 2 * L 1 2 + 3 * L 1 3 +
      3 * L 2 0 + 2 * L 2 1 + 3 * L 2 2 + 3 * L 2 3 +
      2 * L 3 0 + 3 * L 3 1 + 3 * L 3 2 + 3 * L 3 3 := by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_four, weight6, L]
    norm_num
    ring
  have hsum7 :
      ∑ k : Fin 7, log (x k : ℝ) = X 0 + X 1 + X 2 + X 3 + X 4 + X 5 + X 6 := by
    simp only [Fin.sum_univ_seven, X]
  rw [hsum16, hsum7, hL00, hL01, hL02, hL03]
  linarith

/-- Every normalized coprime `4 × 4` square grid `x` with `max (x 2) (x 6) ≥ max B₀ 2` lies on
one fixed nonzero polynomial hypersurface `aeval (ratioVec x) P₀ = 0`. -/
theorem normGrid4_vanishing :
    ∃ (B : ℕ) (P₀ : MvPolynomial (Fin 6) ℚ), P₀ ≠ 0 ∧
      ∀ x : Fin 7 → ℕ, NormGrid4 x → B ≤ max (x 2) (x 6) →
        MvPolynomial.aeval (ratioVec x) P₀ = 0 := by
  obtain ⟨B₀, P₀, hP₀, hvojta⟩ := normGrid4_vojta_bound
  refine ⟨max B₀ 2, P₀, hP₀, fun x hx hB => ?_⟩
  by_contra hne
  have hB₀ : B₀ ≤ max (x 2) (x 6) := (le_max_left B₀ 2).trans hB
  have hB2 : 2 ≤ max (x 2) (x 6) := (le_max_right B₀ 2).trans hB
  have hlogB_pos : 0 < log ((max (x 2) (x 6) : ℕ) : ℝ) :=
    log_pos (by exact_mod_cast (show 1 < max (x 2) (x 6) by omega))
  -- Build the adelic lower-bound place function and placewise chart selector `sel`.
  let R : ℝ := 6 * ∑ k : Fin 7, log (x k : ℝ)
  let lhs (v : Place ℚ) : ℝ :=
    (∑ q : Fin 4 × Fin 4,
      (weight6 q.1 q.2 : ℝ) * contribution (rowVal x q.1 + colVal x q.2) v) -
      arch v R + 6 * log (v.abv ((x 6 : ℚ) ^ 7))
  have hx6_pow_ne : ((x 6 : ℚ) ^ 7) ≠ 0 :=
    pow_ne_zero 7 (Nat.cast_ne_zero.mpr (hx.pos 6).ne')
  have hm_x6 : HasMean (fun v : Place ℚ => 6 * log (v.abv ((x 6 : ℚ) ^ 7))) 0 := by
    simpa only [abv_place, mul_zero] using (hasMean_log (P := Place ℚ) ((x 6 : ℚ) ^ 7)).const_mul 6
  have hm_lhs : HasMean lhs
      ((∑ q : Fin 4 × Fin 4,
        (weight6 q.1 q.2 : ℝ) * log ((rowVal x q.1 + colVal x q.2 : ℕ) : ℝ)) - R) := by
    have hm_sum : HasMean
        (fun v : Place ℚ => ∑ q ∈ (univ : Finset (Fin 4 × Fin 4)),
          (weight6 q.1 q.2 : ℝ) * contribution (rowVal x q.1 + colVal x q.2) v)
        (∑ q ∈ (univ : Finset (Fin 4 × Fin 4)),
          (weight6 q.1 q.2 : ℝ) * log ((rowVal x q.1 + colVal x q.2 : ℕ) : ℝ)) :=
      hasMean_sum (s := (univ : Finset (Fin 4 × Fin 4)))
        (f := fun q v => (weight6 q.1 q.2 : ℝ) * contribution (rowVal x q.1 + colVal x q.2) v)
        (m := fun q => (weight6 q.1 q.2 : ℝ) * log ((rowVal x q.1 + colVal x q.2 : ℕ) : ℝ))
        (fun q _ => (contribution_mean (rowVal x q.1 + colVal x q.2)).const_mul _)
    have hm_comb := (hm_sum.sub (hasMean_arch R)).add hm_x6
    rw [add_zero] at hm_comb
    exact hm_comb
  have hex_sel (v : Place ℚ) : ∃ c : TreeChart, lhs v ≤ 6 * placeGain c x v := by
    cases v with
    | inf w =>
      refine ⟨starChart, ?_⟩
      have hinf := infPlace_gain_eq hx w
      have harch : IsArch (.inf w : Place ℚ) := by simp [Place.IsInf]
      simp only [lhs, contribution_inf, mul_zero, sum_const_zero, zero_sub, arch_eq harch, R,
        hinf]
      linarith only
    | fin w =>
      obtain ⟨c, hc⟩ := exists_finPlace_chart hx w
      refine ⟨c, ?_⟩
      have hnarch : ¬ IsArch w.place := by simp [Place.IsInf, FinPlace.place]
      have hlhs_fin : lhs w.place =
          (∑ q : Fin 4 × Fin 4,
            (weight6 q.1 q.2 : ℝ) * ord w.place ((rowVal x q.1 + colVal x q.2 : ℕ) : ℚ)) +
          6 * log (w.abv ((x 6 : ℚ) ^ 7)) := by
        dsimp only [lhs]
        simp_rw [contribution_fin]
        rw [arch_eq_zero hnarch, sub_zero]
        rfl
      rw [hlhs_fin]
      exact hc
  choose sel hsel using hex_sel
  let rhs (v : Place ℚ) : ℝ := 6 * placeGain (sel v) x v
  have hm_gain : HasMean (fun v : Place ℚ => placeGain (sel v) x v)
      (mean (fun v : Place ℚ => placeGain (sel v) x v)) := by
    refine ⟨(light_place _).mpr ?_, rfl⟩
    exact (finiteSupport_log (fun c => treeJac c (ratioVec x)) sel).sub
      (finiteSupport_penalty (fun c m => hx.treeCoord_ne_zero c m) sel)
  have hm_rhs : HasMean rhs (6 * mean (fun v : Place ℚ => placeGain (sel v) x v)) :=
    hm_gain.const_mul 6
  have hglobal_le :
      (∑ q : Fin 4 × Fin 4,
        (weight6 q.1 q.2 : ℝ) * log ((rowVal x q.1 + colVal x q.2 : ℕ) : ℝ)) - R ≤
      6 * mean (fun v : Place ℚ => placeGain (sel v) x v) :=
    hm_lhs.le hm_rhs hsel
  have htrans := archimedean_transportation_ge hx
  have hvojta_sel := hvojta x hx hB₀ hne sel
  have hmean_eq :
      mean (fun v : Place ℚ => placeGain (sel v) x v) =
        ∑ᶠ v : Place ℚ, v.weight *
          (log (v.abv (treeJac (sel v) (ratioVec x))) -
            penalty v (treeCoord (sel v) (ratioVec x))) := by
    rw [mean_place]
    rfl
  rw [← hmean_eq, ← Nat.cast_max] at hvojta_sel
  linarith only [hglobal_le, htrans, hvojta_sel, hlogB_pos]

end TruthMines.SumsetsOfSquares

end
