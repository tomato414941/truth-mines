module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions and primitive normalization for grids of squares

An `M × M` grid of squares consists of two strictly increasing sequences
`u, v : Fin M → ℕ` whose `M²` pairwise sums `u i + v j` are all squares in `ℕ`.
Specializing to `4 × 4` grids with `0 < v 0`, translating by `u 0` produces positive
shifts `0 < u₁ < u₂ < u₃` and `0 < v₀ < v₁ < v₂ < v₃` such that every `vⱼ` and every
`uₐ + vⱼ` is a square. Because `v₀` and `uₐ + v₀` are positive squares, the greatest
common divisor of all seven coordinates has even `p`-adic valuation at every prime `p`,
hence is itself a perfect square `g₀²`. Dividing by `g₀²` produces a coprime normalized
`4 × 4` square-grid tuple (`NormGrid4`) with identical projective ratios modulo `v₃`.
-/

@[expose] public section

namespace TruthMines.SumsetsOfSquares

/-- An `M × M` bipartite grid of squares in `ℕ`: two strictly increasing `M`-tuples
whose pairwise sums are all perfect squares. -/
def IsSquareGrid (M : ℕ) (u v : Fin M → ℕ) : Prop :=
  StrictMono u ∧ StrictMono v ∧ ∀ i j : Fin M, IsSquare (u i + v j)

/-- Anti-diagonal scaled weights `6 * w_{a, j}` on a `4 × 4` grid:
`2` along the anti-diagonal `a + j = 3`, and `3` off the anti-diagonal. -/
def weight6 (a j : Fin 4) : ℕ :=
  if a.val + j.val = 3 then 2 else 3

/-- The four row coordinates `0, x 0, x 1, x 2` associated with `x : Fin 7 → ℕ`. -/
def rowVal (x : Fin 7 → ℕ) (a : Fin 4) : ℕ :=
  match a with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => x 0
  | ⟨2, _⟩ => x 1
  | ⟨3, _⟩ => x 2

/-- The four column coordinates `x 3, x 4, x 5, x 6` associated with `x : Fin 7 → ℕ`. -/
def colVal (x : Fin 7 → ℕ) (j : Fin 4) : ℕ :=
  match j with
  | ⟨0, _⟩ => x 3
  | ⟨1, _⟩ => x 4
  | ⟨2, _⟩ => x 5
  | ⟨3, _⟩ => x 6

/-- The eight signed homogeneous coordinates `(0, u₁, u₂, u₃, -v₀, -v₁, -v₂, -v₃)` in `ℤ`. -/
def signedVertex (x : Fin 7 → ℕ) (k : Fin 8) : ℤ :=
  if h : k.val < 4 then
    (rowVal x ⟨k.val, h⟩ : ℤ)
  else
    -(colVal x ⟨k.val - 4, by omega⟩ : ℤ)

/-- Greatest common divisor of the seven coordinates of `x : Fin 7 → ℕ`. -/
def tupleGcd (x : Fin 7 → ℕ) : ℕ :=
  Finset.univ.gcd x

/-- A normalized coprime `4 × 4` grid of positive squares `(u₁, u₂, u₃, v₀, v₁, v₂, v₃)`. -/
structure NormGrid4 (x : Fin 7 → ℕ) : Prop where
  row_lt : ∀ a b : Fin 4, a < b → rowVal x a < rowVal x b
  col_pos : 0 < colVal x 0
  col_lt : ∀ i j : Fin 4, i < j → colVal x i < colVal x j
  coprime : tupleGcd x = 1
  squares : ∀ a j : Fin 4, IsSquare (rowVal x a + colVal x j)

/-- Projective ratio vector `(u₁/v₃, u₂/v₃, u₃/v₃, v₀/v₃, v₁/v₃, v₂/v₃) ∈ ℚ⁶`. -/
def ratioVec (x : Fin 7 → ℕ) (i : Fin 6) : ℚ :=
  (x i.castSucc : ℚ) / (x 6 : ℚ)

lemma NormGrid4.pos {x : Fin 7 → ℕ} (hx : NormGrid4 x) (k : Fin 7) : 0 < x k := by
  fin_cases k
  · simpa [rowVal] using hx.row_lt 0 1 (by decide)
  · exact (hx.row_lt 0 1 (by decide)).trans (hx.row_lt 1 2 (by decide))
  · exact (hx.row_lt 0 1 (by decide)).trans ((hx.row_lt 1 2 (by decide)).trans
      (hx.row_lt 2 3 (by decide)))
  · simpa [colVal] using hx.col_pos
  · exact hx.col_pos.trans (hx.col_lt 0 1 (by decide))
  · exact hx.col_pos.trans ((hx.col_lt 0 1 (by decide)).trans (hx.col_lt 1 2 (by decide)))
  · exact hx.col_pos.trans ((hx.col_lt 0 1 (by decide)).trans
      ((hx.col_lt 1 2 (by decide)).trans (hx.col_lt 2 3 (by decide))))

lemma NormGrid4.le_max {x : Fin 7 → ℕ} (hx : NormGrid4 x) (k : Fin 7) :
    x k ≤ max (x 2) (x 6) := by
  fin_cases k
  · exact ((hx.row_lt 1 2 (by decide)).trans (hx.row_lt 2 3 (by decide))).le.trans
      (le_max_left _ _)
  · exact (hx.row_lt 2 3 (by decide)).le.trans (le_max_left _ _)
  · exact le_max_left _ _
  · exact ((hx.col_lt 0 1 (by decide)).trans ((hx.col_lt 1 2 (by decide)).trans
      (hx.col_lt 2 3 (by decide)))).le.trans (le_max_right _ _)
  · exact ((hx.col_lt 1 2 (by decide)).trans (hx.col_lt 2 3 (by decide))).le.trans
      (le_max_right _ _)
  · exact (hx.col_lt 2 3 (by decide)).le.trans (le_max_right _ _)
  · exact le_max_right _ _

private lemma even_factorization_of_isSquare {n : ℕ} (hn : n ≠ 0) (hs : IsSquare n) (p : ℕ) :
    Even (n.factorization p) := by
  obtain ⟨r, rfl⟩ := hs
  have hr : r ≠ 0 := fun h => hn (by simp [h])
  rw [← sq, Nat.factorization_pow]
  exact ⟨r.factorization p, by simp [two_mul]⟩

private lemma isSquare_of_even_factorization :
    ∀ g : ℕ, g ≠ 0 → (∀ p : ℕ, Even (g.factorization p)) → IsSquare g := by
  intro g
  induction g using Nat.strong_induction_on with
  | h g ih =>
    intro hg he
    by_cases h1 : g = 1
    · exact h1 ▸ ⟨1, rfl⟩
    · let p := g.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      have hpd : p ∣ g := Nat.minFac_dvd g
      have hfp_pos : 1 ≤ g.factorization p :=
        (hp.pow_dvd_iff_le_factorization hg).mp (by simpa using hpd)
      obtain ⟨m, hm⟩ := he p
      have h2 : 2 ≤ g.factorization p := by omega
      obtain ⟨g', hg'⟩ := (hp.pow_dvd_iff_le_factorization hg).mpr h2
      have hg'0 : g' ≠ 0 := fun h0 => hg (by simp [hg', h0])
      have hp_gt : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
      have hlt : g' < g := by
        calc
          g' = 1 * g' := (one_mul g').symm
          _ < p ^ 2 * g' := Nat.mul_lt_mul_of_pos_right hp_gt (Nat.pos_of_ne_zero hg'0)
          _ = g := hg'.symm
      have he' (q : ℕ) : Even (g'.factorization q) := by
        have hfac := he q
        rw [hg', Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hg'0,
          Nat.factorization_pow] at hfac
        simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul] at hfac
        obtain ⟨k, hk⟩ := hfac
        exact ⟨k - p.factorization q, by omega⟩
      obtain ⟨r, hr⟩ := ih g' hlt hg'0 he'
      exact ⟨p * r, by rw [hg', hr, sq]; ring⟩

/-- If every `colVal x j` and every `rowVal x a + colVal x j` is a positive square,
then `tupleGcd x` is itself a positive perfect square. -/
lemma isSquare_tupleGcd {x : Fin 7 → ℕ}
    (hpos : ∀ k : Fin 7, 0 < x k)
    (hsq : ∀ a j : Fin 4, IsSquare (rowVal x a + colVal x j)) :
    ∃ g₀ : ℕ, 0 < g₀ ∧ tupleGcd x = g₀ * g₀ := by
  let g := tupleGcd x
  have hg_dvd (k : Fin 7) : g ∣ x k := Finset.gcd_dvd (Finset.mem_univ k)
  have hg0 : g ≠ 0 := fun h => (hpos 0).ne' (Nat.eq_zero_of_zero_dvd (h ▸ hg_dvd 0))
  have heven (p : ℕ) : Even (g.factorization p) := by
    by_cases hp : p.Prime
    · have hmin : ∃ k : Fin 7, (x k).factorization p = g.factorization p := by
        by_contra! hlt
        have hall : ∀ k : Fin 7, p ^ (g.factorization p + 1) ∣ x k := by
          intro k
          have hle : g.factorization p ≤ (x k).factorization p :=
            ((Nat.factorization_le_iff_dvd hg0 (hpos k).ne').mpr (hg_dvd k)) p
          have hge : g.factorization p + 1 ≤ (x k).factorization p :=
            Nat.lt_iff_add_one_le.mp (lt_of_le_of_ne hle (hlt k).symm)
          exact (hp.pow_dvd_iff_le_factorization (hpos k).ne').mpr hge
        have hdvd_g : p ^ (g.factorization p + 1) ∣ g :=
          Finset.dvd_gcd fun k _ => hall k
        have hle_g := (hp.pow_dvd_iff_le_factorization hg0).mp hdvd_g
        omega
      by_cases he : Even (g.factorization p)
      · exact he
      · obtain ⟨k, hk⟩ := hmin
        have hv_even (j : Fin 4) : Even ((colVal x j).factorization p) := by
          have hs0 := hsq 0 j
          simp only [rowVal, zero_add] at hs0
          have hcj : colVal x j ≠ 0 := by
            fin_cases j <;> exact (hpos _).ne'
          exact even_factorization_of_isSquare hcj hs0 p
        have hk_row : k.val < 3 := by
          by_contra! hge
          have hce : Even ((x k).factorization p) := by
            fin_cases k
            · simp at hge
            · simp at hge
            · simp at hge
            · simpa [colVal] using hv_even 0
            · simpa [colVal] using hv_even 1
            · simpa [colVal] using hv_even 2
            · simpa [colVal] using hv_even 3
          exact he (hk ▸ hce)
        have hv0_gt : g.factorization p + 1 ≤ (x 3).factorization p := by
          have hle3 : g.factorization p ≤ (x 3).factorization p :=
            ((Nat.factorization_le_iff_dvd hg0 (hpos 3).ne').mpr (hg_dvd 3)) p
          have hne3 : (x 3).factorization p ≠ g.factorization p := fun h3 =>
            he (h3 ▸ (by simpa [colVal] using hv_even 0))
          omega
        obtain ⟨q_k, hqk⟩ := (hp.pow_dvd_iff_le_factorization (hpos k).ne').mpr hk.ge
        have hnot_p : ¬ p ∣ q_k := by
          intro hpq
          obtain ⟨q', rfl⟩ := hpq
          have hdvd_more : p ^ (g.factorization p + 1) ∣ x k :=
            ⟨q', by rw [hqk, pow_succ]; ring⟩
          have := (hp.pow_dvd_iff_le_factorization (hpos k).ne').mp hdvd_more
          omega
        obtain ⟨q_3, hq3⟩ := (hp.pow_dvd_iff_le_factorization (hpos 3).ne').mpr hv0_gt
        have hsum_eq : x k + x 3 = p ^ (g.factorization p) * (q_k + p * q_3) := by
          rw [hqk, hq3, pow_succ]
          ring
        have hnot_sum : ¬ p ∣ (q_k + p * q_3) := by
          intro hps
          exact hnot_p ((Nat.dvd_add_iff_left (dvd_mul_right p q_3)).mpr hps)
        have hfac_sum : (x k + x 3).factorization p = g.factorization p := by
          rw [hsum_eq, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero)
            (fun h0 => hnot_sum (by rw [h0]; exact dvd_zero p))]
          simp [Nat.Prime.factorization_pow hp,
            Nat.factorization_eq_zero_of_not_dvd hnot_sum]
        have hsq_sum : IsSquare (x k + x 3) := by
          fin_cases k
          · simpa [rowVal, colVal] using hsq 1 0
          · simpa [rowVal, colVal] using hsq 2 0
          · simpa [rowVal, colVal] using hsq 3 0
          all_goals simp at hk_row
        have hne_sum : x k + x 3 ≠ 0 := by
          have := hpos k
          omega
        have he_sum := even_factorization_of_isSquare hne_sum hsq_sum p
        exact (he (hfac_sum ▸ he_sum)).elim
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  obtain ⟨g₀, hg₀⟩ := isSquare_of_even_factorization g hg0 heven
  have hg₀_pos : 0 < g₀ := Nat.pos_of_ne_zero fun h => hg0 (by simp [hg₀, h])
  exact ⟨g₀, hg₀_pos, hg₀⟩

/-- Every `4 × 4` square grid `(u, v)` with `0 < v 0` normalizes (by translating by `u 0` and
dividing out `tupleGcd`) to a coprime `NormGrid4` tuple with identical projective ratios. -/
theorem normGrid4_of_squareGrid4 {u v : Fin 4 → ℕ}
    (hgrid : IsSquareGrid 4 u v) (hv0 : 0 < v 0) :
    let raw : Fin 7 → ℕ := ![u 1 - u 0, u 2 - u 0, u 3 - u 0,
      v 0 + u 0, v 1 + u 0, v 2 + u 0, v 3 + u 0]
    ∃ x : Fin 7 → ℕ, NormGrid4 x ∧ ratioVec x = ratioVec raw := by
  intro raw
  have hu01 : u 0 < u 1 := hgrid.1 (by decide : (0 : Fin 4) < 1)
  have hu12 : u 1 < u 2 := hgrid.1 (by decide : (1 : Fin 4) < 2)
  have hu23 : u 2 < u 3 := hgrid.1 (by decide : (2 : Fin 4) < 3)
  have hv01 : v 0 < v 1 := hgrid.2.1 (by decide : (0 : Fin 4) < 1)
  have hv12 : v 1 < v 2 := hgrid.2.1 (by decide : (1 : Fin 4) < 2)
  have hv23 : v 2 < v 3 := hgrid.2.1 (by decide : (2 : Fin 4) < 3)
  have hraw_pos (k : Fin 7) : 0 < raw k := by
    fin_cases k <;> simp [raw] <;> omega
  have hraw_sq (a j : Fin 4) : IsSquare (rowVal raw a + colVal raw j) := by
    have heq : rowVal raw a + colVal raw j = u a + v j := by
      fin_cases a <;> fin_cases j <;> simp [rowVal, colVal, raw] <;> omega
    rw [heq]
    exact hgrid.2.2 a j
  obtain ⟨g₀, hg₀_pos, hg_eq⟩ := isSquare_tupleGcd hraw_pos hraw_sq
  let g := g₀ * g₀
  have hg_pos : 0 < g := Nat.mul_pos hg₀_pos hg₀_pos
  have hg_dvd (k : Fin 7) : g ∣ raw k := by
    rw [show g = tupleGcd raw from hg_eq.symm]
    exact Finset.gcd_dvd (Finset.mem_univ k)
  let x : Fin 7 → ℕ := fun k => raw k / g
  have hmul (k : Fin 7) : g * x k = raw k := Nat.mul_div_cancel' (hg_dvd k)
  refine ⟨x, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      have hraw_lt : rowVal raw a < rowVal raw b := by
        fin_cases a <;> fin_cases b <;> simp_all [rowVal, raw] <;> omega
      have hrow_mul (c : Fin 4) : g * rowVal x c = rowVal raw c := by
        fin_cases c <;> simp [rowVal, hmul]
      rw [← hrow_mul a, ← hrow_mul b] at hraw_lt
      exact lt_of_mul_lt_mul_left hraw_lt (Nat.zero_le g)
    · have h0 : g * colVal x 0 = colVal raw 0 := by simp [colVal, hmul]
      have hpos0 : 0 < colVal raw 0 := by simp [colVal, raw]; omega
      rw [← h0] at hpos0
      exact Nat.pos_of_mul_pos_left hpos0
    · intro i j hij
      have hraw_lt : colVal raw i < colVal raw j := by
        fin_cases i <;> fin_cases j <;> simp_all [colVal, raw] <;> omega
      have hcol_mul (c : Fin 4) : g * colVal x c = colVal raw c := by
        fin_cases c <;> simp [colVal, hmul]
      rw [← hcol_mul i, ← hcol_mul j] at hraw_lt
      exact lt_of_mul_lt_mul_left hraw_lt (Nat.zero_le g)
    · have hdvd_raw : g * tupleGcd x ∣ tupleGcd raw := by
        refine Finset.dvd_gcd fun k _ => ?_
        rw [← hmul k]
        exact Nat.mul_dvd_mul_left g (Finset.gcd_dvd (Finset.mem_univ k))
      rw [show tupleGcd raw = g * 1 by rw [hg_eq, mul_one]] at hdvd_raw
      exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_left hg_pos hdvd_raw)
    · intro a j
      obtain ⟨s, hs⟩ := hraw_sq a j
      have hrc_mul : g * (rowVal x a + colVal x j) = rowVal raw a + colVal raw j := by
        have hr : g * rowVal x a = rowVal raw a := by fin_cases a <;> simp [rowVal, hmul]
        have hc : g * colVal x j = colVal raw j := by fin_cases j <;> simp [colVal, hmul]
        linarith
      rw [← hrc_mul] at hs
      have hdvd_s : g₀ ∣ s := by
        have hd2 : g₀ ^ 2 ∣ s ^ 2 := ⟨rowVal x a + colVal x j, by
          simpa [sq, g, mul_assoc] using hs.symm⟩
        exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd2
      obtain ⟨t, rfl⟩ := hdvd_s
      refine ⟨t, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      calc
        g * (rowVal x a + colVal x j) = (g₀ * t) * (g₀ * t) := hs
        _ = g * (t * t) := by unfold g; ring
  · funext i
    simp only [ratioVec]
    have h1 : (raw i.castSucc : ℚ) = (g : ℚ) * (x i.castSucc : ℚ) := by
      exact_mod_cast (hmul i.castSucc).symm
    have h2 : (raw 6 : ℚ) = (g : ℚ) * (x 6 : ℚ) := by
      exact_mod_cast (hmul 6).symm
    have hgq : (g : ℚ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    rw [h1, h2, mul_div_mul_left _ _ hgq]

end TruthMines.SumsetsOfSquares

end
