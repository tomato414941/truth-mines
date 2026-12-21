import TruthMines.PHPPseudoSolutions.Lemma4BridgeAndTrees
import TruthMines.PHPPseudoSolutions.ConflictAndRestrictedOmega

/-!
# Refuting Krajíček's PHP Pseudo-Solution Conjectures and Search-Tree Hypothesis

Main results addressing the candidate pigeonhole pseudo-solution program of Jan Krajíček:
1. *Pseudo-solutions of polynomial systems and the lower bound problem for $\mathrm{AC}^0[p]$-Frege
   systems* (`arXiv:2609.35927v2`, September 30, 2026), **Lemma 5.1** actual design-sampling error
   (`Lemma4.lemma5_1ExpectedError`) and **Theorem 6.1** uniform-path search-tree hypothesis
   (`Lemma4.krajicekChiEvent`, Equation (3)) on $\Omega(n, d)$ (**Definition 4.3**), interfaced
   directly with `TruthMines.PvsNPBarriers.Lemma4`.
2. *Extended Nullstellensatz proof systems*, Proceedings of the American Mathematical Society
   152(11) (2024), 4881–4892 (`arXiv:2301.10617v3`), **Problem 4.4** (and the **Theorem 3.2** /
   **Problem 3.5** candidate family $\Omega_{n, \epsilon}$ of **Definition 4.2**, parameterized by
   arbitrary even or odd remaining-hole count $n_\rho = m$).

## Summary of main theorems

- **Direct `TruthMines.PvsNPBarriers.Lemma4` interface (`Lemma4BridgeAndTrees.lean` & below)**:
  - `nonempty_phpFiniteDesign_of_two_mul_le`: Discharges `Nonempty (Lemma4.PhpFiniteDesign Fq d ρ)`
    constructively for **all** degrees `1 ≤ d` with `2 * d ≤ m + 1` over any commutative ring `Fq`
    (extending `Lemma4.nonempty_phpFiniteDesign_degree2` from `d = 2` to all `d ≥ 1`).
  - `exists_adaptive_phpSearchTree_lemma5_1_and_chi_le`: Constructs an adaptive degree-`≤ 1` tree
    `T' : Lemma4.PhpSearchTree Fq n e'` (`Nat.clog 2 n + t + Nat.clog 2 (n + 1) ≤ e'`) achieving
    **both** actual Lemma 5.1 design-sampling error `Lemma4.lemma5_1ExpectedError d T' ≤
    1 / |Fq|^t + 1 / |Fq|^m` and pointwise uniform-path Eq. (3) error `Pr_P[krajicekChiEvent d T' ρ P]
    ≤ 1 / |Fq|^(t + Nat.clog 2 (n + 1))` (contrasting with read-once / literal unpadded Lemma 4.4
    trees in `KrajicekLemma4Obstructions.lean`, whose actual Lemma 5.1 error is `≥ (n - 2d) / n`).
  - `refute_krajicek_2026_theorem_6_1_hypothesis`: Unconditionally refutes the search-tree
    lower-bound hypothesis (Eq. (3)) of Theorem 6.1 (`arXiv:2609.35927v2`) simultaneously in both
    the actual Lemma 5.1 model and the uniform-path $\chi(P, \rho)$ model over every finite field
    `Fq` across the entire super-logarithmic degree regime $d(n) / \lceil \log_2 k(n) \rceil \to \infty$,
    $e'(n) \ge d(n) \lceil \log_2 k(n) \rceil$.
- **Distinct-map pseudo-solution bounds on $\Omega_{n, \epsilon}$ (`ConflictAndRestrictedOmega.lean` & below)**:
  - `omegaWithHoles_nonempty_and_designs`, `omegaRestrictedWithHoles_nonempty_and_designs`, and
    `exists_conflict_tree_omegaRestrictedWithHoles_le`: Constructive non-vacuity and degree-2
    adaptive conflict search trees of height `≤ Nat.clog 2 n + t` with failure probability at most
    `(8 / 3) * (1 / p^t + 1 / p^m)` on the distinct-map set
    `OmegaRestrictedWithHoles n p m d₀ d hd` for arbitrary (even or odd) `m` with `2 * d ≤ m ≤ n`.
  - `not_isPseudoSolution_omegaRestrictedWithHoles_all_primes` &
    `refute_krajicek_2024_ens_and_subexp_all_primes`: For **all primes $p \ge 2$** (including
    $p = 2$), rules out `(d₀, e, 1 / S)`-pseudo-solutions whenever `Nat.clog 2 S + 3 ≤ m` and
    `Nat.clog 2 S + Nat.clog 2 n + 3 ≤ e` — refuting the Theorem 3.2 ENS refutation regime
    ($e = (2p + 1) \ln S > 3.46 \log_2 S$) and Problem 4.4 Question 2 across all exponent triples
    $0 < \delta_3 < \min(\delta_2, \epsilon)$.
  - `not_isPseudoSolution_omegaRestrictedWithHoles_odd_prime` &
    `refute_krajicek_2024_problem_4_4_odd_prime`: For **all odd primes $p \ge 3$**, rules out
    `(d₀, e, 1 / S)`-pseudo-solutions whenever `2 * Nat.clog 2 S + 10 ≤ 3 * m` and
    `2 * Nat.clog 2 S + 3 * Nat.clog 2 n + 10 ≤ 3 * e` — negatively resolving Problem 4.4
    Question 1 (on Problem 3.5, under both natural $\lfloor r \ln n \rfloor$ and base-2
    $r \lfloor \log_2 n \rfloor$ heights and for arbitrary even or odd $m(n)$) as well as
    unit-constant equal-exponent Question 2 ($e = \lfloor n^\delta \rfloor$,
    $\gamma = 2^{-\lfloor n^\delta \rfloor}$, $0 < \delta \le \epsilon$).
-/

set_option autoImplicit false

namespace TruthMines.PHPPseudoSolutions

open TruthMines.PvsNPBarriers
open scoped BigOperators Classical

/-! ### Part 1: Asymptotic Refutation of Krajíček's `arXiv:2609.35927v2` Theorem 6.1 Hypothesis -/

/-- **Refutation of Krajíček's `arXiv:2609.35927v2` Theorem 6.1 Search-Tree Hypothesis (Eq. (3))**:
Over **every** finite field `Fq` (including `ZMod p` for every prime `p ≥ 2`), for any proof-size
schedule `k : ℕ → ℕ` with `n + 1 ≤ k n` eventually and `k n → ∞`, any remaining-hole and degree
schedules `m d : ℕ → ℕ` with `1 ≤ d n`, `2 * d n ≤ m n ≤ n` eventually (including `m n = 2 * d n`
of Definition 4.3), `d n / Nat.clog 2 (k n) → ∞` (the exact super-logarithmic regime
$d = (\log k)^{\Theta(\ell)}$ with $\Theta(\ell) > 1$ of Theorem 3.3 and Theorem 6.1), and any
depth schedule `e' n ≥ d n * Nat.clog 2 (k n)`, for every constant exponent `C : ℕ` and every
`c₀ : ℚ` with `0 < c₀`, for all sufficiently large `n` there exists an adaptive tree
`T' : Lemma4.PhpSearchTree Fq n (e' n)` whose **actual Lemma 5.1 design-sampling error** and
**pointwise uniform-path Equation (3) probability** are simultaneously strictly below
`c₀ / (k n)^C`. -/
theorem refute_krajicek_2026_theorem_6_1_hypothesis
    (Fq : Type) [Field Fq] [Fintype Fq]
    (k m d e' : ℕ → ℕ)
    (hk_ge : ∃ N₀, ∀ n ≥ N₀, n + 1 ≤ k n)
    (hk_tendsto : ∀ B : ℕ, ∃ N₀, ∀ n ≥ N₀, B ≤ k n)
    (hm_range : ∃ N₀, ∀ n ≥ N₀, 1 ≤ d n ∧ 2 * d n ≤ m n ∧ m n ≤ n)
    (hd_superlog : ∀ M : ℕ, ∃ N₀, ∀ n ≥ N₀, M * Nat.clog 2 (k n) ≤ d n)
    (he' : ∃ N₀, ∀ n ≥ N₀, d n * Nat.clog 2 (k n) ≤ e' n) :
    ∀ C : ℕ, ∀ c₀ : ℚ, 0 < c₀ →
      ∃ N₀ : ℕ, ∀ n ≥ N₀,
        Nonempty (Lemma4.PhpRestriction n (m n)) ∧
        (∀ ρ : Lemma4.PhpRestriction n (m n), Nonempty (Lemma4.PhpFiniteDesign Fq (d n) ρ)) ∧
        ∃ T' : Lemma4.PhpSearchTree Fq n (e' n),
          Lemma4.lemma5_1ExpectedError (Fq := Fq) (n := n) (m := m n) (d n) T' <
            c₀ / ((k n : ℚ) ^ C) ∧
          ∀ ρ : Lemma4.PhpRestriction n (m n),
            (((Finset.univ.filter (fun P : Fin (e' n) → Fq =>
                Lemma4.krajicekChiEvent (d n) T' ρ P)).card : ℚ) /
              ((Fintype.card Fq : ℚ) ^ (e' n))) <
            c₀ / ((k n : ℚ) ^ C) := by
  intro C c₀ hc₀
  have hq_ge2 : 2 ≤ Fintype.card Fq := by
    have hpair : ({(0 : Fq), 1} : Finset Fq).card = 2 := Finset.card_pair zero_ne_one
    rw [← hpair]
    exact Finset.card_le_univ _
  let q_bound : ℚ := (2 : ℚ) / c₀
  let B₀ : ℕ := q_bound.num.natAbs + 1
  have hB₀ : (2 : ℚ) / c₀ < (B₀ : ℚ) := by
    have hq_pos : 0 < q_bound := div_pos (by norm_num) hc₀
    have hden_ge1 : (1 : ℚ) ≤ (q_bound.den : ℚ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr q_bound.den_nz
    have hnum_nonneg : (0 : ℚ) ≤ (q_bound.num : ℚ) := by
      have : 0 < q_bound.num := Rat.num_pos.mpr hq_pos
      exact_mod_cast le_of_lt this
    have hdiv_le : q_bound ≤ (q_bound.num : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den q_bound]
      exact div_le_self hnum_nonneg hden_ge1
    have hnum_le_abs : (q_bound.num : ℚ) ≤ (q_bound.num.natAbs : ℚ) := by
      have hpos : 0 ≤ q_bound.num := le_of_lt (Rat.num_pos.mpr hq_pos)
      have habs : (q_bound.num.natAbs : ℤ) = q_bound.num := Int.natAbs_of_nonneg hpos
      rw [← Int.cast_natCast, habs]
    have habs_lt : (q_bound.num.natAbs : ℚ) < (B₀ : ℚ) := by
      dsimp [B₀]; push_cast; linarith
    exact lt_of_le_of_lt (hdiv_le.trans hnum_le_abs) habs_lt
  rcases hk_ge with ⟨N₁, hN₁⟩
  rcases hk_tendsto (max B₀ 4) with ⟨N₂, hN₂⟩
  rcases hm_range with ⟨N₃, hN₃⟩
  rcases hd_superlog (C + 3) with ⟨N₄, hN₄⟩
  rcases he' with ⟨N₅, hN₅⟩
  let N₀ := max (max (max N₁ N₂) (max N₃ N₄)) (max N₅ 1)
  refine ⟨N₀, ?_⟩
  intro n hn
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hn)
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hn)
  have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hn)
  have hn4 : N₄ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hn)
  have hn5 : N₅ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn_pos : 1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hkn_ge : n + 1 ≤ k n := hN₁ n hn1
  have hkn_B : max B₀ 4 ≤ k n := hN₂ n hn2
  have hkn_4 : 4 ≤ k n := le_trans (le_max_right _ _) hkn_B
  have hkn_B₀ : B₀ ≤ k n := le_trans (le_max_left _ _) hkn_B
  rcases hN₃ n hn3 with ⟨hd_pos, hdm, hmn⟩
  have hd_M : (C + 3) * Nat.clog 2 (k n) ≤ d n := hN₄ n hn4
  have he_M : d n * Nat.clog 2 (k n) ≤ e' n := hN₅ n hn5
  let L := Nat.clog 2 (k n)
  have hL_pos : 1 ≤ L := by
    have : 1 < k n := by omega
    exact Nat.clog_pos (by norm_num : 1 < 2) this
  let t := (C + 1) * L
  have hclog_n : Nat.clog 2 n ≤ L := Nat.clog_mono_right 2 (by omega)
  have hclog_n1 : Nat.clog 2 (n + 1) ≤ L := Nat.clog_mono_right 2 hkn_ge
  have hdepth_le : Nat.clog 2 n + t + Nat.clog 2 (n + 1) ≤ e' n := by
    have h1 : Nat.clog 2 n + t + Nat.clog 2 (n + 1) ≤ (C + 3) * L := by
      dsimp [t]; linarith
    have h2 : (C + 3) * L ≤ d n * L := by
      have hd_ge : C + 3 ≤ d n := by
        nlinarith
      exact Nat.mul_le_mul_right L hd_ge
    exact h1.trans (h2.trans he_M)
  have htm : t ≤ m n := by
    have h1 : t ≤ (C + 3) * Nat.clog 2 (k n) := by dsimp [t, L]; nlinarith
    omega
  rcases exists_adaptive_phpSearchTree_lemma5_1_and_chi_le Fq t (e' n)
      hn_pos hd_pos hdm hmn hdepth_le with ⟨T', herr, hchi⟩
  -- Compare 2 / |Fq|^t with c₀ / (k n)^C
  let q := Fintype.card Fq
  have hkn_le_qt : (k n) ^ (C + 1) ≤ q ^ t := by
    have hk_pow2 : k n ≤ 2 ^ L := Nat.le_pow_clog (by norm_num : 1 < 2) (k n)
    have h2_powq : 2 ^ L ≤ q ^ L := Nat.pow_le_pow_left hq_ge2 L
    calc (k n) ^ (C + 1)
      _ ≤ (q ^ L) ^ (C + 1) := Nat.pow_le_pow_left (hk_pow2.trans h2_powq) (C + 1)
      _ = q ^ t := by rw [← pow_mul, Nat.mul_comm]
  have hqt_pos : (0 : ℚ) < (q : ℚ) ^ t :=
    pow_pos (by exact_mod_cast (by omega : 0 < q)) t
  have hqm_pos : (0 : ℚ) < (q : ℚ) ^ (m n) :=
    pow_pos (by exact_mod_cast (by omega : 0 < q)) (m n)
  have hqtk_pos : (0 : ℚ) < (q : ℚ) ^ (t + Nat.clog 2 (n + 1)) :=
    pow_pos (by exact_mod_cast (by omega : 0 < q)) (t + Nat.clog 2 (n + 1))
  have hk_pos : (0 : ℚ) < (k n : ℚ) := by exact_mod_cast (by omega : 0 < k n)
  have hkC_pos : (0 : ℚ) < (k n : ℚ) ^ C := pow_pos hk_pos C
  have hkC1_pos : (0 : ℚ) < (k n : ℚ) ^ (C + 1) := pow_pos hk_pos (C + 1)
  have h2_qt_lt : (2 : ℚ) / ((q : ℚ) ^ t) < c₀ / ((k n : ℚ) ^ C) := by
    have h1 : (2 : ℚ) / ((q : ℚ) ^ t) ≤ (2 : ℚ) / ((k n : ℚ) ^ (C + 1)) := by
      rw [div_le_div_iff₀ hqt_pos hkC1_pos]
      have hcast : ((k n : ℚ) ^ (C + 1)) ≤ ((q : ℚ) ^ t) := by exact_mod_cast hkn_le_qt
      linarith
    have h2 : (2 : ℚ) / ((k n : ℚ) ^ (C + 1)) < c₀ / ((k n : ℚ) ^ C) := by
      rw [div_lt_div_iff₀ hkC1_pos hkC_pos, pow_succ]
      have h2_lt_ck : (2 : ℚ) < c₀ * (k n : ℚ) := by
        have hB_lt : (2 : ℚ) / c₀ < (k n : ℚ) :=
          lt_of_lt_of_le hB₀ (by exact_mod_cast hkn_B₀)
        have := (div_lt_iff₀ hc₀).mp hB_lt
        linarith
      nlinarith
    exact lt_of_le_of_lt h1 h2
  have hqm_le : (1 : ℚ) / ((q : ℚ) ^ (m n)) ≤ (1 : ℚ) / ((q : ℚ) ^ t) := by
    rw [div_le_div_iff₀ hqm_pos hqt_pos, one_mul, one_mul]
    have hnat : q ^ t ≤ q ^ (m n) := Nat.pow_le_pow_right (by omega) htm
    exact_mod_cast hnat
  have hqtk_le : (1 : ℚ) / ((q : ℚ) ^ (t + Nat.clog 2 (n + 1))) ≤ (2 : ℚ) / ((q : ℚ) ^ t) := by
    have h1 : (1 : ℚ) / ((q : ℚ) ^ (t + Nat.clog 2 (n + 1))) ≤ (1 : ℚ) / ((q : ℚ) ^ t) := by
      rw [div_le_div_iff₀ hqtk_pos hqt_pos, one_mul, one_mul]
      have hnat : q ^ t ≤ q ^ (t + Nat.clog 2 (n + 1)) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_add_right t _)
      exact_mod_cast hnat
    have h12 : (1 : ℚ) / ((q : ℚ) ^ t) ≤ (2 : ℚ) / ((q : ℚ) ^ t) :=
      div_le_div_of_nonneg_right (by norm_num) (le_of_lt hqt_pos)
    exact h1.trans h12
  refine ⟨⟨Lemma4.canonicalPhpRestriction hmn⟩,
    fun ρ => nonempty_phpFiniteDesign_of_two_mul_le Fq hd_pos (by omega) ρ,
    T', ?_, ?_⟩
  · have hsum : (1 : ℚ) / ((q : ℚ) ^ t) + (1 : ℚ) / ((q : ℚ) ^ (m n)) ≤
        (2 : ℚ) / ((q : ℚ) ^ t) := by
      have : (1 : ℚ) / ((q : ℚ) ^ t) + (1 : ℚ) / ((q : ℚ) ^ t) = (2 : ℚ) / ((q : ℚ) ^ t) := by
        ring
      linarith
    exact lt_of_le_of_lt (herr.trans hsum) h2_qt_lt
  · intro ρ
    exact lt_of_le_of_lt ((hchi ρ).trans hqtk_le) h2_qt_lt

/-! ### Part 2: Finite-`n` and Asymptotic Refutations on `OmegaRestrictedWithHoles` (*Proc. AMS* 2024) -/

/-- **Exact Finite-`n` All-Primes Pseudo-Solution Threshold on `OmegaRestrictedWithHoles`**:
For **every** prime `p ≥ 2` (including `p = 2`), `2 ≤ d₀ ≤ d`, `2 * d ≤ m ≤ n`, and `1 ≤ S`,
whenever `Nat.clog 2 S + 3 ≤ m` and `Nat.clog 2 S + Nat.clog 2 n + 3 ≤ e`,
`OmegaRestrictedWithHoles n p m d₀ d hd` is **not** a `(d₀, e, 1 / S)`-pseudo-solution of
`negPHPSystem n p` (a degree-2 tree of height `≤ e` achieves failure probability `≤ 2 / (3 * S) < 1 / S`). -/
theorem not_isPseudoSolution_omegaRestrictedWithHoles_all_primes
    (n p m d₀ d e S : ℕ) [Fact p.Prime]
    (hd2 : 2 ≤ d₀) (hd : d₀ ≤ d) (hdm : 2 * d ≤ m) (hmn : m ≤ n) (hS : 1 ≤ S)
    (hm_S : Nat.clog 2 S + 3 ≤ m)
    (he_S : Nat.clog 2 S + Nat.clog 2 n + 3 ≤ e) :
    (OmegaRestrictedWithHoles n p m d₀ d hd).Nonempty ∧
    (∀ ω ∈ OmegaRestrictedWithHoles n p m d₀ d hd, IsDesign (negPHPSystem n p) d₀ ω) ∧
    ¬ IsPseudoSolution (negPHPSystem n p) d₀ e ((1 : ℚ) / (S : ℚ))
        (OmegaRestrictedWithHoles n p m d₀ d hd) := by
  have hne_des := omegaRestrictedWithHoles_nonempty_and_designs n p m d₀ d
    (by omega) hd (by omega) hmn
  refine ⟨hne_des.1, hne_des.2, ?_⟩
  let t := Nat.clog 2 S + 3
  rcases exists_conflict_tree_omegaRestrictedWithHoles_le n p m d₀ d t hd2 hd hdm hmn with
    ⟨T, hT_height, hT_fail⟩
  intro hps
  have hT_le_e : T.height ≤ e := hT_height.trans (by dsimp [t]; omega)
  have hge := hps.2.2 T hT_le_e
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h8S_le_pt : 8 * S ≤ p ^ t := by
    have hS_pow : S ≤ 2 ^ (Nat.clog 2 S) := Nat.le_pow_clog (by norm_num : 1 < 2) S
    calc 8 * S
      _ ≤ 8 * 2 ^ (Nat.clog 2 S) := Nat.mul_le_mul_left 8 hS_pow
      _ = 2 ^ t := by dsimp [t]; rw [pow_add]; ring
      _ ≤ p ^ t := Nat.pow_le_pow_left hp2 t
  have h8S_le_pm : 8 * S ≤ p ^ m :=
    h8S_le_pt.trans (Nat.pow_le_pow_right (by omega) hm_S)
  have hS_pos : (0 : ℚ) < (S : ℚ) := by exact_mod_cast (by omega : 0 < S)
  have h8S_pos : (0 : ℚ) < 8 * (S : ℚ) := by linarith
  have hpt_pos : (0 : ℚ) < (p : ℚ) ^ t :=
    pow_pos (by exact_mod_cast (by omega : 0 < p)) t
  have hpm_pos : (0 : ℚ) < (p : ℚ) ^ m :=
    pow_pos (by exact_mod_cast (by omega : 0 < p)) m
  have h1_pt : (1 : ℚ) / ((p : ℚ) ^ t) ≤ (1 : ℚ) / (8 * (S : ℚ)) := by
    rw [div_le_div_iff₀ hpt_pos h8S_pos, one_mul, one_mul]
    exact_mod_cast h8S_le_pt
  have h1_pm : (1 : ℚ) / ((p : ℚ) ^ m) ≤ (1 : ℚ) / (8 * (S : ℚ)) := by
    rw [div_le_div_iff₀ hpm_pos h8S_pos, one_mul, one_mul]
    exact_mod_cast h8S_le_pm
  have hfail_lt :
      conflictFailProb (OmegaRestrictedWithHoles n p m d₀ d hd) T < (1 : ℚ) / (S : ℚ) := by
    have hle : conflictFailProb (OmegaRestrictedWithHoles n p m d₀ d hd) T ≤
        (2 : ℚ) / (3 * (S : ℚ)) := by
      have halg : (8 / 3 : ℚ) * ((1 : ℚ) / (8 * (S : ℚ)) + (1 : ℚ) / (8 * (S : ℚ))) =
          (2 : ℚ) / (3 * (S : ℚ)) := by ring
      linarith
    have hlt : (2 : ℚ) / (3 * (S : ℚ)) < (1 : ℚ) / (S : ℚ) := by
      rw [div_lt_div_iff₀ (by linarith) hS_pos]
      linarith
    exact lt_of_le_of_lt hle hlt
  linarith

/-- **Exact Finite-`n` Odd-Prime Pseudo-Solution Threshold on `OmegaRestrictedWithHoles`**:
For **every** odd prime `p ≥ 3`, `2 ≤ d₀ ≤ d`, `2 * d ≤ m ≤ n`, and `1 ≤ S`, whenever
`2 * Nat.clog 2 S + 10 ≤ 3 * m` and `2 * Nat.clog 2 S + 3 * Nat.clog 2 n + 10 ≤ 3 * e`,
`OmegaRestrictedWithHoles n p m d₀ d hd` is **not** a `(d₀, e, 1 / S)`-pseudo-solution of
`negPHPSystem n p` (since $p^2 \ge 9 > 8 = 2^3$, a degree-2 tree of height `≤ e` achieves
failure probability `≤ 16 / (27 * S) < 1 / S`). -/
theorem not_isPseudoSolution_omegaRestrictedWithHoles_odd_prime
    (n p m d₀ d e S : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (hd2 : 2 ≤ d₀) (hd : d₀ ≤ d) (hdm : 2 * d ≤ m) (hmn : m ≤ n) (hS : 1 ≤ S)
    (hm_S : 2 * Nat.clog 2 S + 10 ≤ 3 * m)
    (he_S : 2 * Nat.clog 2 S + 3 * Nat.clog 2 n + 10 ≤ 3 * e) :
    (OmegaRestrictedWithHoles n p m d₀ d hd).Nonempty ∧
    (∀ ω ∈ OmegaRestrictedWithHoles n p m d₀ d hd, IsDesign (negPHPSystem n p) d₀ ω) ∧
    ¬ IsPseudoSolution (negPHPSystem n p) d₀ e ((1 : ℚ) / (S : ℚ))
        (OmegaRestrictedWithHoles n p m d₀ d hd) := by
  have hne_des := omegaRestrictedWithHoles_nonempty_and_designs n p m d₀ d
    (by omega) hd (by omega) hmn
  refine ⟨hne_des.1, hne_des.2, ?_⟩
  let k := (Nat.clog 2 S + 2) / 3
  let t := 2 * k + 2
  have hk_ge : Nat.clog 2 S ≤ 3 * k := by dsimp [k]; omega
  have h3t_le : 3 * t ≤ 2 * Nat.clog 2 S + 10 := by dsimp [t, k]; omega
  have htm : t ≤ m := by omega
  have hte : Nat.clog 2 n + t ≤ e := by omega
  rcases exists_conflict_tree_omegaRestrictedWithHoles_le n p m d₀ d t hd2 hd hdm hmn with
    ⟨T, hT_height, hT_fail⟩
  intro hps
  have hT_le_e : T.height ≤ e := hT_height.trans hte
  have hge := hps.2.2 T hT_le_e
  have h9S_le_pt : 9 * S ≤ p ^ t := by
    have hS_pow : S ≤ 2 ^ (3 * k) :=
      (Nat.le_pow_clog (by norm_num : 1 < 2) S).trans
        (Nat.pow_le_pow_right (by norm_num) hk_ge)
    have h8_9 : 2 ^ (3 * k) ≤ 3 ^ (2 * k) := by
      calc 2 ^ (3 * k)
        _ = (2 ^ 3) ^ k := pow_mul 2 3 k
        _ ≤ (3 ^ 2) ^ k := Nat.pow_le_pow_left (by decide : 2 ^ 3 ≤ 3 ^ 2) k
        _ = 3 ^ (2 * k) := (pow_mul 3 2 k).symm
    calc 9 * S
      _ ≤ 9 * 2 ^ (3 * k) := Nat.mul_le_mul_left 9 hS_pow
      _ ≤ 9 * 3 ^ (2 * k) := Nat.mul_le_mul_left 9 h8_9
      _ = 3 ^ t := by dsimp [t]; rw [pow_add]; ring
      _ ≤ p ^ t := Nat.pow_le_pow_left hp t
  have h9S_le_pm : 9 * S ≤ p ^ m :=
    h9S_le_pt.trans (Nat.pow_le_pow_right (by omega) htm)
  have hS_pos : (0 : ℚ) < (S : ℚ) := by exact_mod_cast (by omega : 0 < S)
  have h9S_pos : (0 : ℚ) < 9 * (S : ℚ) := by linarith
  have hpt_pos : (0 : ℚ) < (p : ℚ) ^ t :=
    pow_pos (by exact_mod_cast (by omega : 0 < p)) t
  have hpm_pos : (0 : ℚ) < (p : ℚ) ^ m :=
    pow_pos (by exact_mod_cast (by omega : 0 < p)) m
  have h1_pt : (1 : ℚ) / ((p : ℚ) ^ t) ≤ (1 : ℚ) / (9 * (S : ℚ)) := by
    rw [div_le_div_iff₀ hpt_pos h9S_pos, one_mul, one_mul]
    exact_mod_cast h9S_le_pt
  have h1_pm : (1 : ℚ) / ((p : ℚ) ^ m) ≤ (1 : ℚ) / (9 * (S : ℚ)) := by
    rw [div_le_div_iff₀ hpm_pos h9S_pos, one_mul, one_mul]
    exact_mod_cast h9S_le_pm
  have hfail_lt :
      conflictFailProb (OmegaRestrictedWithHoles n p m d₀ d hd) T < (1 : ℚ) / (S : ℚ) := by
    have hle : conflictFailProb (OmegaRestrictedWithHoles n p m d₀ d hd) T ≤
        (16 : ℚ) / (27 * (S : ℚ)) := by
      have halg : (8 / 3 : ℚ) * ((1 : ℚ) / (9 * (S : ℚ)) + (1 : ℚ) / (9 * (S : ℚ))) =
          (16 : ℚ) / (27 * (S : ℚ)) := by ring
      linarith
    have hlt : (16 : ℚ) / (27 * (S : ℚ)) < (1 : ℚ) / (S : ℚ) := by
      rw [div_lt_div_iff₀ (by linarith) hS_pos]
      linarith
    exact lt_of_le_of_lt hle hlt
  linarith

/-- **Negative Resolution of Krajíček's *Proc. AMS* 2024 Problem 4.4 (Question 1, Odd Primes)**:
For every odd prime `p ≥ 3` and every remaining-hole and degree schedule `m d : ℕ → ℕ` with
`2 * d n ≤ m n ≤ n` eventually and `d n / Nat.clog 2 n → ∞` (covering arbitrary even or odd
$m(n) = \lfloor n^\epsilon \rfloor$ with $d(n) = m(n) / 2$ in Definition 4.2), there exists
`r₀ ≥ 1` such that for every integer `r ≥ r₀`, every query-degree schedule `2 ≤ d₀ n ≤ d n`
(including $d_0(n) = \lfloor (\log n)^r \rfloor$ and $d_0(n) = d(n)$), and every height schedule
`e n ≥ (69 * r * Nat.log 2 n) / 100` (covering **both** natural logarithm $\lfloor r \ln n \rfloor$,
since $\ln 2 > 0.6931 > 69 / 100$, and base-2 logarithm $r \lfloor \log_2 n \rfloor$), for all
sufficiently large `n`, `OmegaRestrictedWithHoles n p (m n) (d₀ n) (d n) (hdd n)` is **not** a
`(d₀ n, e n, 1 / n^r)`-pseudo-solution of `negPHPSystem n p`. -/
theorem refute_krajicek_2024_problem_4_4_odd_prime
    (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (m d : ℕ → ℕ)
    (hm_range : ∃ N₀, ∀ n ≥ N₀, 2 * d n ≤ m n ∧ m n ≤ n)
    (hd_superlog : ∀ M : ℕ, ∃ N₀, ∀ n ≥ N₀, M * Nat.clog 2 n ≤ d n) :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ r ≥ r₀,
      ∀ (d₀ e : ℕ → ℕ) (hdd : ∀ n, d₀ n ≤ d n),
        (∃ N₀, ∀ n ≥ N₀, 2 ≤ d₀ n) →
        (∃ N₀, ∀ n ≥ N₀, (69 * r * Nat.log 2 n) / 100 ≤ e n) →
        ∃ N₀ : ℕ, ∀ n ≥ N₀,
          (OmegaRestrictedWithHoles n p (m n) (d₀ n) (d n) (hdd n)).Nonempty ∧
          (∀ ω ∈ OmegaRestrictedWithHoles n p (m n) (d₀ n) (d n) (hdd n),
            IsDesign (negPHPSystem n p) (d₀ n) ω) ∧
          ¬ IsPseudoSolution (negPHPSystem n p) (d₀ n) (e n)
              ((1 : ℚ) / ((n : ℚ) ^ r))
              (OmegaRestrictedWithHoles n p (m n) (d₀ n) (d n) (hdd n)) := by
  refine ⟨200, by norm_num, ?_⟩
  intro r hr d₀ e hdd hd₀_ge2 he_ge
  rcases hm_range with ⟨N₁, hN₁⟩
  rcases hd_superlog (r + 5) with ⟨N₂, hN₂⟩
  rcases hd₀_ge2 with ⟨N₃, hN₃⟩
  rcases he_ge with ⟨N₄, hN₄⟩
  let N₀ := max (max N₁ N₂) (max (max N₃ N₄) (2 ^ 40))
  refine ⟨N₀, ?_⟩
  intro n hn
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn3 : N₃ ≤ n := le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
  have hn4 : N₄ ≤ n := le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
  have hn_pow40 : 2 ^ 40 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  rcases hN₁ n hn1 with ⟨hdm, hmn⟩
  have hd_M : (r + 5) * Nat.clog 2 n ≤ d n := hN₂ n hn2
  have hd₀_2 : 2 ≤ d₀ n := hN₃ n hn3
  have he_low : (69 * r * Nat.log 2 n) / 100 ≤ e n := hN₄ n hn4
  have hlog_ge40 : 40 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by norm_num : 1 < 2) hn_pow40
  have hclog_le : Nat.clog 2 n ≤ Nat.log 2 n + 1 := by
    refine Nat.clog_le_of_le_pow ?_
    exact le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n)
  have hclog_nr : Nat.clog 2 (n ^ r) ≤ r * Nat.clog 2 n := by
    refine Nat.clog_le_of_le_pow ?_
    calc n ^ r
      _ ≤ (2 ^ (Nat.clog 2 n)) ^ r :=
          Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num : 1 < 2) n) r
      _ = 2 ^ (r * Nat.clog 2 n) := by rw [← pow_mul, Nat.mul_comm]
  have hm_S : 2 * Nat.clog 2 (n ^ r) + 10 ≤ 3 * m n := by
    have hclog_pos : 1 ≤ Nat.clog 2 n :=
      Nat.clog_pos (by norm_num : 1 < 2) (by omega)
    nlinarith
  have he_S : 2 * Nat.clog 2 (n ^ r) + 3 * Nat.clog 2 n + 10 ≤ 3 * e n := by
    have hdiv : 69 * r * Nat.log 2 n ≤ 100 * ((69 * r * Nat.log 2 n) / 100) + 99 := by omega
    have h1 : 2 * Nat.clog 2 (n ^ r) + 3 * Nat.clog 2 n + 10 ≤
        2 * r * (Nat.log 2 n + 1) + 3 * (Nat.log 2 n + 1) + 10 := by
      nlinarith
    have h2 : 100 * (2 * r * (Nat.log 2 n + 1) + 3 * (Nat.log 2 n + 1) + 10) + 297 ≤
        3 * (69 * r * Nat.log 2 n) := by
      nlinarith
    have h3 : 2 * r * (Nat.log 2 n + 1) + 3 * (Nat.log 2 n + 1) + 10 ≤
        3 * ((69 * r * Nat.log 2 n) / 100) := by
      omega
    exact h1.trans (h3.trans (Nat.mul_le_mul_left 3 he_low))
  have hcast_pow : ((1 : ℚ) / ((n : ℚ) ^ r)) = (1 : ℚ) / ((n ^ r : ℕ) : ℚ) := by
    push_cast; rfl
  rw [hcast_pow]
  exact not_isPseudoSolution_omegaRestrictedWithHoles_odd_prime
    n p (m n) (d₀ n) (d n) (e n) (n ^ r) hp hd₀_2 (hdd n) hdm hmn
    (Nat.one_le_pow r n (by omega)) hm_S he_S

/-- **Refutation of Krajíček's *Proc. AMS* 2024 Theorem 3.2 ENS & Subexponential Question 2
Regime for All Primes $p \ge 2$ (Including $p = 2$)**:
For **every** prime `p ≥ 2` (including `p = 2`), any size schedule `S : ℕ → ℕ` with `1 ≤ S n`
eventually, any remaining-hole and degree schedules `m d₀ d : ℕ → ℕ` with `2 ≤ d₀ n ≤ d n`,
`2 * d n ≤ m n ≤ n` (handling both even and odd $m(n)$), `Nat.clog 2 (S n) + 3 ≤ m n` eventually,
and any tree-height schedule `e n ≥ Nat.clog 2 (S n) + Nat.clog 2 n + 3` eventually (strictly
below Theorem 3.2's ENS lower-bound height $(2p + 1) \ln S(n) > 3.46 \log_2 S(n)$ for $S(n) \ge n^2$,
and covering Problem 4.4 Question 2 across all exponent triples $0 < \delta_3 < \min(\delta_2, \epsilon)$),
for all sufficiently large `n`, `OmegaRestrictedWithHoles n p (m n) (d₀ n) (d n) (hdd n)` is
**not** a `(d₀ n, e n, 1 / S n)`-pseudo-solution of `negPHPSystem n p`. -/
theorem refute_krajicek_2024_ens_and_subexp_all_primes
    (p : ℕ) [Fact p.Prime]
    (S m d₀ d e : ℕ → ℕ) (hdd : ∀ n, d₀ n ≤ d n)
    (hS_pos : ∃ N₀, ∀ n ≥ N₀, 1 ≤ S n)
    (hm_range : ∃ N₀, ∀ n ≥ N₀, 2 ≤ d₀ n ∧ 2 * d n ≤ m n ∧ m n ≤ n)
    (hm_dom : ∃ N₀, ∀ n ≥ N₀, Nat.clog 2 (S n) + 3 ≤ m n)
    (he_dom : ∃ N₀, ∀ n ≥ N₀, Nat.clog 2 (S n) + Nat.clog 2 n + 3 ≤ e n) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (OmegaRestrictedWithHoles n p (m n) (d₀ n) (d n) (hdd n)).Nonempty ∧
      (∀ ω ∈ OmegaRestrictedWithHoles n p (m n) (d₀ n) (d n) (hdd n),
        IsDesign (negPHPSystem n p) (d₀ n) ω) ∧
      ¬ IsPseudoSolution (negPHPSystem n p) (d₀ n) (e n)
          ((1 : ℚ) / (S n : ℚ))
          (OmegaRestrictedWithHoles n p (m n) (d₀ n) (d n) (hdd n)) := by
  rcases hS_pos with ⟨N₁, hN₁⟩
  rcases hm_range with ⟨N₂, hN₂⟩
  rcases hm_dom with ⟨N₃, hN₃⟩
  rcases he_dom with ⟨N₄, hN₄⟩
  let N₀ := max (max N₁ N₂) (max N₃ N₄)
  refine ⟨N₀, ?_⟩
  intro n hn
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn3 : N₃ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn4 : N₄ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  rcases hN₂ n hn2 with ⟨hd₀_2, hdm, hmn⟩
  exact not_isPseudoSolution_omegaRestrictedWithHoles_all_primes
    n p (m n) (d₀ n) (d n) (e n) (S n) hd₀_2 (hdd n) hdm hmn
    (hN₁ n hn1) (hN₃ n hn3) (hN₄ n hn4)

end TruthMines.PHPPseudoSolutions
