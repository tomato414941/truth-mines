module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.Card
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import TruthMines.PositiveCharPowering.Defs
public import TruthMines.PositiveCharPowering.Lifting

/-!
# Explicit Polynomial-Size Hitting Sets for Depth-4 Sparse Powering Circuits in Positive Characteristic

Combines the arbitrary-characteristic Klivans–Spielman sparse-polynomial generator (`STOC 2001`;
see also Shpilka and Tal, `arXiv:2602.20832`, Lemma 2.5, and Kaplan, Shpilka, and Tal,
`arXiv:2611.07106`, Corollary 4.4) with our two-stage affine-line black-box PIT lifting theorem
(`TruthMines.PositiveCharPowering.Lifting`) to construct explicit polynomial-size hitting sets for
depth-4 sparse powering circuits `Σ^[r] ∧^[d] Σ^[s] Π^[Δ]` (`Depth4SparsePowering n r d s Δ F`)
under the sharp positive-characteristic condition `PowerSumAdmissible (ringChar F) r d Δ`:

- `r ≤ 2`: arbitrary `d ≥ 1` and arbitrary characteristic `p ≥ 0`;
- `r = 3`: `3 ≤ charFreeExp p d` in **arbitrary** characteristic `p ≥ 0` (including `p = 2`,
  independent of `n, s, Δ`);
- general `r`: `(r - 1)^2 ≤ charFreeExp p d + 1` and (`p = 0` or `charFreeExp p d * Δ < p`),
  completely independent of `n`, `s`, `r`, and `p^{v_p(d)}`.

This improves the positive-characteristic requirements of both Shpilka and Tal (`arXiv:2602.20832`,
Theorems 1.1 and 3.2, requiring `p ≥ r d Δ (s^2 n + Δ)`) and Kaplan, Shpilka, and Tal
(`arXiv:2611.07106`, Theorem 4.1, requiring `p > r d s^3 Δ^3 n^2`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.PositiveCharPowering

open Polynomial

/-! ## Explicit Klivans–Spielman Sparse-Polynomial Generator via Bertrand's Postulate -/

/-- Prime-selection lower threshold `max(Δ, (M - 1)(n - 1)) + 1` for `M`-sparse `n`-variate
polynomials of total degree at most `Δ`. -/
def ksThreshold (M n Δ : ℕ) : ℕ :=
  max Δ ((M - 1) * (n - 1)) + 1

/-- Canonical prime `q > ksThreshold M n Δ` with `q ≤ 2 * ksThreshold M n Δ` guaranteed by
Bertrand's postulate. -/
def ksPrime (M n Δ : ℕ) : ℕ :=
  Nat.find (Nat.exists_prime_lt_and_le_two_mul (ksThreshold M n Δ) (Nat.succ_ne_zero _))

private theorem ksPrime_prime (M n Δ : ℕ) : Nat.Prime (ksPrime M n Δ) :=
  (Nat.find_spec (Nat.exists_prime_lt_and_le_two_mul (ksThreshold M n Δ) (Nat.succ_ne_zero _))).1

private theorem ksThreshold_lt_ksPrime (M n Δ : ℕ) : ksThreshold M n Δ < ksPrime M n Δ :=
  (Nat.find_spec (Nat.exists_prime_lt_and_le_two_mul (ksThreshold M n Δ) (Nat.succ_ne_zero _))).2.1

private theorem ksPrime_le_two_mul (M n Δ : ℕ) : ksPrime M n Δ ≤ 2 * ksThreshold M n Δ :=
  (Nat.find_spec (Nat.exists_prime_lt_and_le_two_mul (ksThreshold M n Δ) (Nat.succ_ne_zero _))).2.2

/-- Number of modular weight seeds `(M - 1)(n - 1) + 1` needed to isolate a nonzero monomial of an
`M`-sparse `n`-variate polynomial. -/
def ksSeedCount (M n : ℕ) : ℕ :=
  (M - 1) * (n - 1) + 1

/-- Number of univariate evaluation points `Δ (ksPrime M n Δ - 1) + 1` needed after the
Klivans–Spielman monomial substitution. -/
def ksEvalCount (M n Δ : ℕ) : ℕ :=
  Δ * (ksPrime M n Δ - 1) + 1

/-- Closed-form size `ksSeedCount M n * ksEvalCount M n Δ` of the Klivans–Spielman indexed hitting
family for `M`-sparse `n`-variate polynomials of total degree at most `Δ`. -/
def ksBaseSize (M n Δ : ℕ) : ℕ :=
  ksSeedCount M n * ksEvalCount M n Δ

/-- Explicit polynomial upper bound `ksBaseSize (2 * s) n Δ ≤ (2 s n + 1)(2 Δ (2 s n + Δ + 1) + 1)`
for `2 s`-sparse polynomials (`Σ^2 (Σ^[s] Π^[Δ])`). -/
private theorem ksBaseSize_two_mul_le (n s Δ : ℕ) :
    ksBaseSize (2 * s) n Δ ≤ (2 * s * n + 1) * (2 * Δ * (2 * s * n + Δ + 1) + 1) := by
  have hseed : ksSeedCount (2 * s) n ≤ 2 * s * n + 1 := by
    dsimp [ksSeedCount]
    have h1 : 2 * s - 1 ≤ 2 * s := Nat.sub_le _ _
    have h2 : n - 1 ≤ n := Nat.sub_le _ _
    have hmul : (2 * s - 1) * (n - 1) ≤ (2 * s) * n := Nat.mul_le_mul h1 h2
    linarith
  have hthresh : ksThreshold (2 * s) n Δ ≤ 2 * s * n + Δ + 1 := by
    dsimp [ksThreshold]
    have h1 : 2 * s - 1 ≤ 2 * s := Nat.sub_le _ _
    have h2 : n - 1 ≤ n := Nat.sub_le _ _
    have hmul : (2 * s - 1) * (n - 1) ≤ 2 * s * n := by
      simpa [mul_assoc] using Nat.mul_le_mul h1 h2
    have hmax : max Δ ((2 * s - 1) * (n - 1)) ≤ 2 * s * n + Δ :=
      max_le (by omega) (by omega)
    omega
  have hq : ksPrime (2 * s) n Δ - 1 ≤ 2 * (2 * s * n + Δ + 1) := by
    have hle := ksPrime_le_two_mul (2 * s) n Δ
    omega
  have heval : ksEvalCount (2 * s) n Δ ≤ 2 * Δ * (2 * s * n + Δ + 1) + 1 := by
    dsimp [ksEvalCount]
    nlinarith
  dsimp [ksBaseSize]
  exact Nat.mul_le_mul hseed heval

/-- Klivans–Spielman evaluation point `(τ^{(k^j mod q)})_{j ∈ Fin n} ∈ E^n`. -/
def ksPoint {E : Type*} [Monoid E] (n q k : ℕ) (τ : E) : Fin n → E :=
  fun j => τ ^ ((k ^ (j : ℕ)) % q)

/-- Explicit indexed Klivans–Spielman hitting family `Fin (ksBaseSize M n Δ) → (Fin n → E)`. -/
def ksIndexedFamily {E : Type*} [Monoid E] (M n Δ : ℕ)
    (τ : Fin (ksEvalCount M n Δ) → E) : Fin (ksBaseSize M n Δ) → Fin n → E :=
  fun idx =>
    let p := finProdFinEquiv.symm idx
    ksPoint n (ksPrime M n Δ) (p.1 : ℕ) (τ p.2)

/-- Explicit Klivans–Spielman `Finset` hitting set for `M`-sparse `n`-variate polynomials of total
degree at most `Δ`. -/
def ksHittingSet {E : Type*} [Monoid E] {n : ℕ} [DecidableEq (Fin n → E)] (M Δ : ℕ)
    (τ : Fin (ksEvalCount M n Δ) → E) : Finset (Fin n → E) :=
  Finset.univ.image (ksIndexedFamily M n Δ τ)

/-! ## Arbitrary-Characteristic Correctness of the Klivans–Spielman Generator -/

private theorem exists_eval_ne_zero_fin {E : Type*} [Field E]
    {P : Polynomial E} (hP : P ≠ 0) {B : ℕ} (hdeg : P.natDegree < B)
    (τ : Fin B → E) (hτ : Function.Injective τ) :
    ∃ idx : Fin B, P.eval (τ idx) ≠ 0 := by
  classical
  let S : Finset E := Finset.univ.image τ
  have hcard : S.card = B := by
    rw [Finset.card_image_of_injective _ hτ, Finset.card_fin]
  by_contra hall
  push Not at hall
  have hsub : S.val ⊆ P.roots := by
    intro x hx
    have hx' : x ∈ S := hx
    rw [Finset.mem_image] at hx'
    rcases hx' with ⟨idx, _, rfl⟩
    exact (Polynomial.mem_roots hP).mpr (hall idx)
  have hle := Polynomial.card_le_degree_of_subset_roots hsub
  omega

/-- Arbitrary-characteristic Klivans–Spielman hitting-set property (internal ingredient):
over any field `E` and for any `n, M, Δ : ℕ`, given `ksEvalCount M n Δ` distinct evaluation
points `τ` in `E`, `ksHittingSet M Δ τ` hits every nonzero `M`-sparse `n`-variate polynomial
over `E` of total degree at most `Δ`. -/
private theorem isHittingSetFor_sparseDegClass_ks
    {E : Type*} [Field E] {n M Δ : ℕ} [DecidableEq (Fin n → E)]
    (τ : Fin (ksEvalCount M n Δ) → E) (hτ : Function.Injective τ) :
    IsHittingSetFor (SparseDegClass n M Δ E) (ksHittingSet M Δ τ) := by
  classical
  let q : ℕ := ksPrime M n Δ
  have hq_prime : Nat.Prime q := ksPrime_prime M n Δ
  have hfact_q : Fact q.Prime := ⟨hq_prime⟩
  have hthresh_lt : ksThreshold M n Δ < q := ksThreshold_lt_ksPrime M n Δ
  have hΔ_lt_q : Δ < q := lt_of_le_of_lt (Nat.le_trans (le_max_left _ _) (Nat.le_succ _)) hthresh_lt
  have hseed_le_q : ksSeedCount M n ≤ q := by
    dsimp [ksSeedCount, ksThreshold] at hthresh_lt ⊢
    have : (M - 1) * (n - 1) ≤ max Δ ((M - 1) * (n - 1)) := le_max_right _ _
    omega
  intro G ⟨hG_deg, hG_supp⟩ hG_ne
  rcases MvPolynomial.support_nonempty.mpr hG_ne with ⟨e₀, he₀_mem⟩
  have hcoeff_e₀ : G.coeff e₀ ≠ 0 := MvPolynomial.mem_support_iff.mp he₀_mem
  -- Step 1: Find a seed k < ksSeedCount M n isolating monomial e₀ from G.support.erase e₀
  have hex_k : ∃ k : Fin (ksSeedCount M n),
      ∀ e ∈ G.support.erase e₀,
        (∑ j : Fin n, e j * (((k : ℕ) ^ (j : ℕ)) % q)) ≠
          (∑ j : Fin n, e₀ j * (((k : ℕ) ^ (j : ℕ)) % q)) := by
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨⟨0, Nat.succ_pos _⟩, ?_⟩
      intro e he
      exfalso
      have hne : e ≠ e₀ := Finset.ne_of_mem_erase he
      apply hne
      ext j
      exact j.elim0
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      let Rpoly : (Fin n →₀ ℕ) → Polynomial (ZMod q) := fun e =>
        ∑ j : Fin n, Polynomial.monomial (j : ℕ) ((e j : ZMod q) - (e₀ j : ZMod q))
      have hR_ne : ∀ e ∈ G.support.erase e₀, Rpoly e ≠ 0 := by
        intro e he hR0
        have he_ne : e ≠ e₀ := Finset.ne_of_mem_erase he
        have hex_j : ∃ j : Fin n, e j ≠ e₀ j := by
          by_contra hall_eq
          push Not at hall_eq
          exact he_ne (Finsupp.ext hall_eq)
        rcases hex_j with ⟨j₀, hj₀_ne⟩
        have hcoeff0 := congr_arg (fun P => P.coeff (j₀ : ℕ)) hR0
        simp only [Rpoly, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hcoeff0
        rw [Finset.sum_eq_single j₀] at hcoeff0
        · rw [Polynomial.coeff_monomial_same, sub_eq_zero] at hcoeff0
          have he_le : e j₀ ≤ Δ := by
            have h1 : e j₀ ≤ e.sum (fun _ m => m) := by
              by_cases hj_supp : j₀ ∈ e.support
              · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj_supp
              · simp [Finsupp.notMem_support_iff.mp hj_supp]
            exact le_trans h1 (le_trans (MvPolynomial.le_totalDegree (Finset.mem_of_mem_erase he)) hG_deg)
          have he₀_le : e₀ j₀ ≤ Δ := by
            have h1 : e₀ j₀ ≤ e₀.sum (fun _ m => m) := by
              by_cases hj_supp : j₀ ∈ e₀.support
              · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj_supp
              · simp [Finsupp.notMem_support_iff.mp hj_supp]
            exact le_trans h1 (le_trans (MvPolynomial.le_totalDegree he₀_mem) hG_deg)
          have hval := congr_arg ZMod.val hcoeff0
          rw [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (lt_of_le_of_lt he_le hΔ_lt_q),
            Nat.mod_eq_of_lt (lt_of_le_of_lt he₀_le hΔ_lt_q)] at hval
          exact hj₀_ne hval
        · intro j _ hne_j
          rw [Polynomial.coeff_monomial]
          split_ifs with hval_eq
          · exact absurd (Fin.ext hval_eq) hne_j
          · rfl
        · intro hnot
          exact absurd (Finset.mem_univ j₀) hnot
      have hR_deg : ∀ e ∈ G.support.erase e₀, (Rpoly e).natDegree ≤ n - 1 := by
        intro e _
        dsimp [Rpoly]
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
        refine le_trans (Polynomial.natDegree_monomial_le _) ?_
        have hlt := j.isLt
        omega
      let Rprod : Polynomial (ZMod q) := ∏ e ∈ G.support.erase e₀, Rpoly e
      have hRprod_ne : Rprod ≠ 0 := Finset.prod_ne_zero_iff.mpr hR_ne
      have hRprod_deg : Rprod.natDegree < ksSeedCount M n := by
        have hgen : ∀ (S : Finset (Fin n →₀ ℕ)),
            (∀ e ∈ S, (Rpoly e).natDegree ≤ n - 1) →
            (∏ e ∈ S, Rpoly e).natDegree ≤ S.card * (n - 1) := by
          intro S
          induction S using Finset.induction_on with
          | empty => intro _; simp
          | @insert a S ha ih =>
            intro hS
            have ha_deg : (Rpoly a).natDegree ≤ n - 1 := hS a (Finset.mem_insert_self a S)
            have hih := ih fun e he => hS e (Finset.mem_insert_of_mem he)
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul,
              add_comm _ (n - 1)]
            exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add ha_deg hih)
        have h1 : Rprod.natDegree ≤ (G.support.erase e₀).card * (n - 1) :=
          hgen (G.support.erase e₀) hR_deg
        have herase_le : (G.support.erase e₀).card ≤ M - 1 := by
          rw [Finset.card_erase_of_mem he₀_mem]
          omega
        have h2 : (G.support.erase e₀).card * (n - 1) ≤ (M - 1) * (n - 1) :=
          Nat.mul_le_mul_right (n - 1) herase_le
        dsimp [ksSeedCount]
        omega
      let seedCast : Fin (ksSeedCount M n) → ZMod q := fun k => ((k : ℕ) : ZMod q)
      have hseed_inj : Function.Injective seedCast := by
        intro k₁ k₂ heq
        have hv := congr_arg ZMod.val heq
        dsimp [seedCast] at hv
        rw [ZMod.val_natCast, ZMod.val_natCast,
          Nat.mod_eq_of_lt (lt_of_lt_of_le k₁.isLt hseed_le_q),
          Nat.mod_eq_of_lt (lt_of_lt_of_le k₂.isLt hseed_le_q)] at hv
        exact Fin.ext hv
      rcases exists_eval_ne_zero_fin hRprod_ne hRprod_deg seedCast hseed_inj with ⟨k, hk_ne⟩
      refine ⟨k, fun e he hsum_eq => ?_⟩
      have hRe_ne : (Rpoly e).eval (seedCast k) ≠ 0 := by
        intro h0
        apply hk_ne
        dsimp [Rprod]
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero he h0
      apply hRe_ne
      dsimp [Rpoly, seedCast]
      rw [Polynomial.eval_finsetSum]
      have hcast := congr_arg (fun m : ℕ => (m : ZMod q)) hsum_eq
      simp only [Nat.cast_sum, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow] at hcast
      have heval_sum : (∑ j : Fin n,
          (Polynomial.monomial (j : ℕ) ((e j : ZMod q) - (e₀ j : ZMod q))).eval ((k : ℕ) : ZMod q)) =
          (∑ j : Fin n, (e j : ZMod q) * ((k : ℕ) : ZMod q) ^ (j : ℕ)) -
            (∑ j : Fin n, (e₀ j : ZMod q) * ((k : ℕ) : ZMod q) ^ (j : ℕ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Polynomial.eval_monomial, sub_mul]
      rw [heval_sum, hcast, sub_self]
  rcases hex_k with ⟨k, hk_isol⟩
  -- Step 2: Substitute X_j ↦ X^{k^j mod q} ∈ E[X] and check g_k ≠ 0, g_k.natDegree ≤ Δ (q - 1)
  let w : Fin n → ℕ := fun j => ((k : ℕ) ^ (j : ℕ)) % q
  let gk : Polynomial E := MvPolynomial.aeval (fun j : Fin n => (X : Polynomial E) ^ (w j)) G
  have hgk_eq : gk = ∑ e ∈ G.support,
      Polynomial.monomial (∑ j : Fin n, e j * w j) (G.coeff e) := by
    dsimp [gk]
    conv_lhs => rw [G.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Finsupp.prod]
    have hsub_prod : (∏ j ∈ e.support, ((X : Polynomial E) ^ (w j)) ^ (e j)) =
        X ^ (∑ j : Fin n, e j * w j) := by
      have h1 : (∏ j ∈ e.support, ((X : Polynomial E) ^ (w j)) ^ (e j)) =
          ∏ j : Fin n, (X : Polynomial E) ^ (e j * w j) := by
        have hsupp_sub : e.support ⊆ Finset.univ := Finset.subset_univ _
        rw [Finset.prod_subset hsupp_sub]
        · refine Finset.prod_congr rfl fun j _ => ?_
          rw [← pow_mul, mul_comm (w j)]
        · intro j _ hnot
          rw [Finsupp.notMem_support_iff.mp hnot, pow_zero]
      have hpow_sum : ∀ (S : Finset (Fin n)),
          (∏ j ∈ S, (X : Polynomial E) ^ (e j * w j)) = X ^ (∑ j ∈ S, e j * w j) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_add]
      rw [h1, hpow_sum Finset.univ]
    rw [hsub_prod, ← Polynomial.C_mul', Polynomial.C_mul_X_pow_eq_monomial]
  have hgk_ne : gk ≠ 0 := by
    intro h0
    have hc := congr_arg (fun P => P.coeff (∑ j : Fin n, e₀ j * w j)) h0
    rw [hgk_eq, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single e₀] at hc
    · rw [Polynomial.coeff_monomial_same] at hc
      exact hcoeff_e₀ hc
    · intro e he hne
      rw [Polynomial.coeff_monomial]
      split_ifs with hexp_eq
      · exfalso
        exact hk_isol e (Finset.mem_erase.mpr ⟨hne, he⟩) hexp_eq
      · rfl
    · intro hnot
      exact absurd he₀_mem hnot
  have hgk_deg : gk.natDegree < ksEvalCount M n Δ := by
    rw [hgk_eq]
    have hle : (∑ e ∈ G.support,
        Polynomial.monomial (∑ j : Fin n, e j * w j) (G.coeff e)).natDegree ≤ Δ * (q - 1) := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he => ?_
      refine le_trans (Polynomial.natDegree_monomial_le _) ?_
      calc
        (∑ j : Fin n, e j * w j)
            ≤ ∑ j : Fin n, e j * (q - 1) := by
                refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left (e j) ?_
                have hlt : w j < q := Nat.mod_lt _ hq_prime.pos
                omega
        _ = (∑ j : Fin n, e j) * (q - 1) := (Finset.sum_mul _ _ _).symm
        _ = (e.sum fun _ m => m) * (q - 1) := by
              congr 1
              rw [Finsupp.sum]
              refine (Finset.sum_subset (Finset.subset_univ e.support) fun j _ hnot => ?_).symm
              exact Finsupp.notMem_support_iff.mp hnot
        _ ≤ Δ * (q - 1) :=
              Nat.mul_le_mul_right (q - 1) (le_trans (MvPolynomial.le_totalDegree he) hG_deg)
    dsimp [ksEvalCount, q] at hle ⊢
    omega
  rcases exists_eval_ne_zero_fin hgk_ne hgk_deg τ hτ with ⟨t_idx, ht_ne⟩
  let idx : Fin (ksBaseSize M n Δ) := finProdFinEquiv (k, t_idx)
  refine ⟨ksIndexedFamily M n Δ τ idx, Finset.mem_image_of_mem _ (Finset.mem_univ idx), ?_⟩
  have hpt_eq : ksIndexedFamily M n Δ τ idx = ksPoint n q (k : ℕ) (τ t_idx) := by
    dsimp [ksIndexedFamily, idx, q]
    rw [Equiv.symm_apply_apply]
  rw [hpt_eq]
  have hev_eq : MvPolynomial.eval (ksPoint n q (k : ℕ) (τ t_idx)) G = gk.eval (τ t_idx) := by
    dsimp [gk]
    let evHom : Polynomial E →+* E := Polynomial.evalRingHom (τ t_idx)
    change _ = evHom ((MvPolynomial.aeval fun j : Fin n => (X : Polynomial E) ^ (w j)).toRingHom G)
    have hhom : evHom.comp (MvPolynomial.aeval fun j : Fin n => (X : Polynomial E) ^ (w j)).toRingHom =
        MvPolynomial.eval (ksPoint n q (k : ℕ) (τ t_idx)) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [evHom]
      · intro j; simp [evHom, ksPoint, w]
    exact (RingHom.congr_fun hhom G).symm
  rw [hev_eq]
  exact ht_ne

/-! ## Explicit Polynomial-Size Hitting Sets for Depth-4 Sparse Powering Circuits -/

/-- Explicit end-to-end hitting set in `E^n` for `n`-variate depth-4 sparse powering circuits
`Σ^[r] ∧^[d] Σ^[s] Π^[Δ]` over `F`, obtained by composing the `2 s`-sparse Klivans–Spielman
family `ksIndexedFamily (2 * s) n Δ τ` with two-stage affine-line Lagrange lifting. -/
noncomputable def depth4SparsePoweringHittingSet {E : Type*} [Field E]
    {n : ℕ} [DecidableEq (Fin n → E)] (s Δ : ℕ)
    (τ : Fin (ksEvalCount (2 * s) n Δ) → E)
    (a : Fin (ksBaseSize (2 * s) n Δ) → E)
    (U₀ V₀ T₀ : Finset E) : Finset (Fin n → E) :=
  affineLineLiftHittingSet (F := E) (E := E)
    (ksIndexedFamily (2 * s) n Δ τ) a U₀ V₀ T₀

/-- The depth-4 sparse powering hitting set has cardinality at most `|U₀| · |V₀| · |T₀|`. -/
theorem card_depth4SparsePoweringHittingSet_le {E : Type*} [Field E]
    {n : ℕ} [DecidableEq (Fin n → E)] (s Δ : ℕ)
    (τ : Fin (ksEvalCount (2 * s) n Δ) → E)
    (a : Fin (ksBaseSize (2 * s) n Δ) → E)
    (U₀ V₀ T₀ : Finset E) :
    (depth4SparsePoweringHittingSet s Δ τ a U₀ V₀ T₀).card ≤
      U₀.card * V₀.card * T₀.card :=
  card_affineLineLiftHittingSet_le _ a U₀ V₀ T₀

private theorem sigma2_sparseDegClass_subset (n s Δ : ℕ) (E : Type*) [CommRing E] :
    Sigma2Class (SparseDegClass n s Δ E) ⊆ SparseDegClass n (2 * s) Δ E := by
  classical
  rintro Q ⟨a, b, f, g, ⟨hf_deg, hf_supp⟩, ⟨hg_deg, hg_supp⟩, rfl⟩
  have hsupp_sub : (a • f + b • g).support ⊆ f.support ∪ g.support := by
    intro m hm
    have hm' : m ∈ (a • f).support ∪ (b • g).support := MvPolynomial.support_add hm
    rw [Finset.mem_union] at hm' ⊢
    rcases hm' with h1 | h2
    · exact Or.inl (MvPolynomial.support_smul h1)
    · exact Or.inr (MvPolynomial.support_smul h2)
  refine ⟨?_, ?_⟩
  · rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun m hm => ?_
    rcases Finset.mem_union.mp (hsupp_sub hm) with hmf | hmg
    · exact le_trans (MvPolynomial.le_totalDegree hmf) hf_deg
    · exact le_trans (MvPolynomial.le_totalDegree hmg) hg_deg
  · calc
      (a • f + b • g).support.card
          ≤ (f.support ∪ g.support).card := Finset.card_le_card hsupp_sub
      _ ≤ f.support.card + g.support.card := Finset.card_union_le _ _
      _ ≤ s + s := Nat.add_le_add hf_supp hg_supp
      _ = 2 * s := (two_mul s).symm

private theorem ringChar_eq_ext (F E : Type*) [Field F] [Field E] [Algebra F E] :
    ringChar E = ringChar F := by
  apply Nat.dvd_antisymm
  · rw [← ringChar.spec, ← map_natCast (algebraMap F E), ringChar.Nat.cast_ringChar, map_zero]
  · rw [← ringChar.spec]
    have h : (algebraMap F E) (ringChar E : F) = 0 := by
      rw [map_natCast, ringChar.Nat.cast_ringChar]
    exact (RingHom.injective (algebraMap F E)) (h.trans (map_zero _).symm)

/-- **Explicit Polynomial-Size Hitting Set for Depth-4 Sparse Powering Circuits
`Σ^[r] ∧^[d] Σ^[s] Π^[Δ]` in Positive Characteristic.**
For any field `F` of characteristic `p = ringChar F`, any `n, r, d, s, Δ : ℕ` with `d ≥ 1` and
`PowerSumAdmissible p r d Δ`, and any extension field `E / F` containing distinct Klivans–Spielman
nodes `τ`, distinct Lagrange interpolation nodes `a`, and evaluation grids `U₀, V₀, T₀ ⊆ E` with
`|U₀| > r Δ (ksBaseSize (2 * s) n Δ - 1)`, `|V₀| > C(r, 2) Δ (ksBaseSize (2 * s) n Δ - 1)`, and
`|T₀| > d Δ`, `depth4SparsePoweringHittingSet s Δ τ a U₀ V₀ T₀` hits every nonzero polynomial in
`Depth4SparsePowering n r d s Δ F`. -/
theorem isExtHittingSetFor_depth4SparsePowering
    {F E : Type*} [Field F] [Field E] [Algebra F E] {n r d s Δ : ℕ}
    [DecidableEq (Fin n → E)]
    (hd : 0 < d)
    (hadm : PowerSumAdmissible (ringChar F) r d Δ)
    (τ : Fin (ksEvalCount (2 * s) n Δ) → E) (hτ : Function.Injective τ)
    (a : Fin (ksBaseSize (2 * s) n Δ) → E) (ha : Function.Injective a)
    (U₀ V₀ T₀ : Finset E)
    (hU₀ : r * Δ * (ksBaseSize (2 * s) n Δ - 1) < U₀.card)
    (hV₀ : r.choose 2 * Δ * (ksBaseSize (2 * s) n Δ - 1) < V₀.card)
    (hT₀ : d * Δ < T₀.card) :
    IsExtHittingSetFor (Depth4SparsePowering n r d s Δ F)
      (depth4SparsePoweringHittingSet s Δ τ a U₀ V₀ T₀) := by
  classical
  have hinj_alg : Function.Injective (algebraMap F E) := RingHom.injective _
  have hadm_E : PowerSumAdmissible (ringChar E) r d Δ :=
    (ringChar_eq_ext F E) ▸ hadm
  have hks := isHittingSetFor_sparseDegClass_ks (n := n) (M := 2 * s) (Δ := Δ) τ hτ
  have hH_sigma2 : ∀ Q ∈ Sigma2Class (SparseDegClass n s Δ E), Q ≠ 0 →
      ∃ idx : Fin (ksBaseSize (2 * s) n Δ),
        MvPolynomial.eval (ksIndexedFamily (2 * s) n Δ τ idx) Q ≠ 0 := by
    intro Q hQ hQ_ne
    rcases hks Q (sigma2_sparseDegClass_subset n s Δ E hQ) hQ_ne with ⟨pt, hpt_mem, hpt_ne⟩
    rw [ksHittingSet, Finset.mem_image] at hpt_mem
    rcases hpt_mem with ⟨idx, _, rfl⟩
    exact ⟨idx, hpt_ne⟩
  have hlift := isExtHittingSetFor_powerSumClass_affineLineLift
    (σ := Fin n) (F := E) (E := E) (C := SparseDegClass n s Δ E)
    hd (fun _ hf => hf.1) hadm_E (ksIndexedFamily (2 * s) n Δ τ) hH_sigma2
    a ha U₀ V₀ T₀ hU₀ hV₀ hT₀
  intro P hP_mem hP_ne
  let PE : MvPolynomial (Fin n) E := MvPolynomial.map (algebraMap F E) P
  have hPE_ne : PE ≠ 0 := fun h0 =>
    hP_ne (MvPolynomial.map_injective (algebraMap F E) hinj_alg (h0.trans (map_zero _).symm))
  have hPE_mem : PE ∈ PowerSumClass r d (SparseDegClass n s Δ E) := by
    rcases hP_mem with ⟨m, hm_le_r, c, f, hf_mem, rfl⟩
    refine ⟨m, hm_le_r, (fun i => algebraMap F E (c i)),
      (fun i => MvPolynomial.map (algebraMap F E) (f i)), ?_, ?_⟩
    · intro i
      rcases hf_mem i with ⟨hdeg, hsupp⟩
      refine ⟨?_, ?_⟩
      · dsimp [MvPolynomial.totalDegree]
        exact Finset.sup_le fun m hm =>
          le_trans (Finset.le_sup (f := fun t : Fin n →₀ ℕ => t.sum fun _ e => e)
            (MvPolynomial.support_map_subset (algebraMap F E) (f i) hm)) hdeg
      · exact le_trans
          (Finset.card_le_card (MvPolynomial.support_map_subset (algebraMap F E) (f i))) hsupp
    · dsimp [PE]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← MvPolynomial.C_mul', map_mul, MvPolynomial.map_C, map_pow, MvPolynomial.C_mul']
  rcases hlift PE hPE_mem hPE_ne with ⟨x, hx_mem, hx_ne⟩
  refine ⟨x, hx_mem, ?_⟩
  have hev : MvPolynomial.aeval x P = MvPolynomial.aeval x PE := by
    dsimp [PE]
    rw [MvPolynomial.aeval_def]
    simp [MvPolynomial.eval_map]
  rw [hev]
  exact hx_ne

/-- Closed-form polynomial upper bound on the size of our depth-4 sparse powering hitting set:
`O(r^3 d Δ^5 (s n + Δ)^4) = poly(n, r, s, d, Δ)`. -/
def depth4SparsePoweringSizeBound (n r d s Δ : ℕ) : ℕ :=
  let A_max := (2 * s * n + 1) * (2 * Δ * (2 * s * n + Δ + 1) + 1)
  (r * Δ * (A_max - 1) + 1) * (r.choose 2 * Δ * (A_max - 1) + 1) * (d * Δ + 1)

/-- **Unconditional Extension-Field Polynomial-Size Hitting Set over Any Field `F`.**
Over **every** field `F` (finite or infinite, including small prime fields `𝔽_p` such as `𝔽_2`
when `r = 3, 3 ≤ charFreeExp 2 d` or `𝔽_p` with `charFreeExp p d * Δ < p`), whenever `d ≥ 1` and
`PowerSumAdmissible (ringChar F) r d Δ` holds, there exists a finite extension-field hitting set
`H ⊆ (AlgebraicClosure F)^n` for `Depth4SparsePowering n r d s Δ F` of explicit polynomial size
`H.card ≤ depth4SparsePoweringSizeBound n r d s Δ`. -/
theorem exists_extHittingSetFor_depth4SparsePowering
    {F : Type*} [Field F] (n r d s Δ : ℕ)
    (hd : 0 < d) (hadm : PowerSumAdmissible (ringChar F) r d Δ) :
    ∃ H : Finset (Fin n → AlgebraicClosure F),
      IsExtHittingSetFor (Depth4SparsePowering n r d s Δ F) H ∧
      H.card ≤ depth4SparsePoweringSizeBound n r d s Δ := by
  classical
  let E := AlgebraicClosure F
  let emb : ℕ ↪ E := Infinite.natEmbedding E
  let τ : Fin (ksEvalCount (2 * s) n Δ) → E := fun i => emb (i : ℕ)
  have hτ : Function.Injective τ := fun _ _ h => Fin.ext (emb.injective h)
  let A : ℕ := ksBaseSize (2 * s) n Δ
  let a : Fin A → E := fun i => emb (i : ℕ)
  have ha : Function.Injective a := fun _ _ h => Fin.ext (emb.injective h)
  let U₀ : Finset E := (Finset.range (r * Δ * (A - 1) + 1)).map emb
  let V₀ : Finset E := (Finset.range (r.choose 2 * Δ * (A - 1) + 1)).map emb
  let T₀ : Finset E := (Finset.range (d * Δ + 1)).map emb
  have hU₀_card : U₀.card = r * Δ * (A - 1) + 1 := by simp [U₀]
  have hV₀_card : V₀.card = r.choose 2 * Δ * (A - 1) + 1 := by simp [V₀]
  have hT₀_card : T₀.card = d * Δ + 1 := by simp [T₀]
  let H : Finset (Fin n → E) := depth4SparsePoweringHittingSet s Δ τ a U₀ V₀ T₀
  refine ⟨H, isExtHittingSetFor_depth4SparsePowering (F := F) (E := E)
    hd hadm τ hτ a ha U₀ V₀ T₀
    (by rw [hU₀_card]; exact Nat.lt_succ_self _)
    (by rw [hV₀_card]; exact Nat.lt_succ_self _)
    (by rw [hT₀_card]; exact Nat.lt_succ_self _), ?_⟩
  have hA_le : A - 1 ≤ (2 * s * n + 1) * (2 * Δ * (2 * s * n + Δ + 1) + 1) - 1 :=
    Nat.sub_le_sub_right (ksBaseSize_two_mul_le n s Δ) 1
  calc
    H.card ≤ U₀.card * V₀.card * T₀.card :=
      card_depth4SparsePoweringHittingSet_le s Δ τ a U₀ V₀ T₀
    _ = (r * Δ * (A - 1) + 1) * (r.choose 2 * Δ * (A - 1) + 1) * (d * Δ + 1) := by
      rw [hU₀_card, hV₀_card, hT₀_card]
    _ ≤ depth4SparsePoweringSizeBound n r d s Δ := by
      dsimp [depth4SparsePoweringSizeBound]
      refine Nat.mul_le_mul_right (d * Δ + 1) (Nat.mul_le_mul ?_ ?_)
      · exact Nat.succ_le_succ (Nat.mul_le_mul_left (r * Δ) hA_le)
      · exact Nat.succ_le_succ (Nat.mul_le_mul_left (r.choose 2 * Δ) hA_le)

/-- **Unconditional Same-Field Polynomial-Size Hitting Set over Any Infinite Field.**
Over any infinite field `F` (of characteristic `0` or positive characteristic `p > 0`, such as
`𝔽_p(u)` or `AlgebraicClosure 𝔽_p`), whenever `d ≥ 1` and `PowerSumAdmissible (ringChar F) r d Δ`
holds, there exists a finite hitting set `H ⊆ F^n` for `Depth4SparsePowering n r d s Δ F` of
explicit polynomial size `H.card ≤ depth4SparsePoweringSizeBound n r d s Δ`. -/
theorem exists_hittingSetFor_depth4SparsePowering_of_infinite
    {F : Type*} [Field F] [Infinite F] (n r d s Δ : ℕ)
    (hd : 0 < d) (hadm : PowerSumAdmissible (ringChar F) r d Δ) :
    ∃ H : Finset (Fin n → F),
      IsHittingSetFor (Depth4SparsePowering n r d s Δ F) H ∧
      H.card ≤ depth4SparsePoweringSizeBound n r d s Δ := by
  classical
  let emb : ℕ ↪ F := Infinite.natEmbedding F
  let τ : Fin (ksEvalCount (2 * s) n Δ) → F := fun i => emb (i : ℕ)
  have hτ : Function.Injective τ := fun _ _ h => Fin.ext (emb.injective h)
  let A : ℕ := ksBaseSize (2 * s) n Δ
  let a : Fin A → F := fun i => emb (i : ℕ)
  have ha : Function.Injective a := fun _ _ h => Fin.ext (emb.injective h)
  let U₀ : Finset F := (Finset.range (r * Δ * (A - 1) + 1)).map emb
  let V₀ : Finset F := (Finset.range (r.choose 2 * Δ * (A - 1) + 1)).map emb
  let T₀ : Finset F := (Finset.range (d * Δ + 1)).map emb
  have hU₀_card : U₀.card = r * Δ * (A - 1) + 1 := by simp [U₀]
  have hV₀_card : V₀.card = r.choose 2 * Δ * (A - 1) + 1 := by simp [V₀]
  have hT₀_card : T₀.card = d * Δ + 1 := by simp [T₀]
  let H : Finset (Fin n → F) := depth4SparsePoweringHittingSet s Δ τ a U₀ V₀ T₀
  have hext := isExtHittingSetFor_depth4SparsePowering (F := F) (E := F)
    hd hadm τ hτ a ha U₀ V₀ T₀
    (by rw [hU₀_card]; exact Nat.lt_succ_self _)
    (by rw [hV₀_card]; exact Nat.lt_succ_self _)
    (by rw [hT₀_card]; exact Nat.lt_succ_self _)
  refine ⟨H, ?_, ?_⟩
  · intro P hP hP_ne
    rcases hext P hP hP_ne with ⟨x, hx_mem, hx_ne⟩
    refine ⟨x, hx_mem, ?_⟩
    simpa [MvPolynomial.aeval_def] using hx_ne
  · have hA_le : A - 1 ≤ (2 * s * n + 1) * (2 * Δ * (2 * s * n + Δ + 1) + 1) - 1 :=
      Nat.sub_le_sub_right (ksBaseSize_two_mul_le n s Δ) 1
    calc
      H.card ≤ U₀.card * V₀.card * T₀.card :=
        card_depth4SparsePoweringHittingSet_le s Δ τ a U₀ V₀ T₀
      _ = (r * Δ * (A - 1) + 1) * (r.choose 2 * Δ * (A - 1) + 1) * (d * Δ + 1) := by
        rw [hU₀_card, hV₀_card, hT₀_card]
      _ ≤ depth4SparsePoweringSizeBound n r d s Δ := by
        dsimp [depth4SparsePoweringSizeBound]
        refine Nat.mul_le_mul_right (d * Δ + 1) (Nat.mul_le_mul ?_ ?_)
        · exact Nat.succ_le_succ (Nat.mul_le_mul_left (r * Δ) hA_le)
        · exact Nat.succ_le_succ (Nat.mul_le_mul_left (r.choose 2 * Δ) hA_le)

end TruthMines.PositiveCharPowering
