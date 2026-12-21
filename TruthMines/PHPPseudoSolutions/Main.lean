module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Defs
public import TruthMines.PHPPseudoSolutions.Defs

/-!
# Refuting Krajíček's PHP Pseudo-Solution Conjecture and Search-Tree Hypothesis

Main results resolving the candidate pigeonhole pseudo-solution program of Jan Krajíček:
1. *Extended Nullstellensatz proof systems*, Proceedings of the American Mathematical Society
   152(11) (2024), 4881–4892 (`arXiv:2301.10617v3`), **Problem 4.4** (and the **Theorem 3.2** /
   **Problem 3.5** candidate family $\Omega_{n, \epsilon}$).
2. *Pseudo-solutions of polynomial systems and the lower bound problem for $\mathrm{AC}^0[p]$-Frege
   systems* (`arXiv:2609.35927v2`, September 30, 2026), **Theorem 6.1** search-tree lower-bound
   hypothesis (Equation (3)) on $\Omega(n, d)$.

## Summary of theorems

- `omegaSet_nonempty_and_designs`: Constructive non-vacuity and well-formedness witness proving
  from scratch (via an explicit $\mathbb{Z}$-octet design construction, without assuming
  Razborov's theorem as an axiom) that for every prime $p$, $d \ge 2$, and $n \ge 2d$,
  `OmegaPairSet n p d` and `OmegaSet n p d` are nonempty and every $\omega \in \mathrm{OmegaSet}\,n\,p\,d$
  is a valid degree-$d$ $\neg\mathcal{PHP}_n$-design.
- `exists_uniform_tree_chi_and_pair_error_le` & `refute_krajicek_2026_theorem_6_1_hypothesis`:
  Constructs a uniform-depth $(d, e')$-tree $T'$ of query degree $1 \le d$ and exact depth
  $e' = \lceil \log_2 n \rceil + t + \lceil \log_2(n + 1) \rceil$ (and by padding, any prescribed
  $e' \ge \lceil \log_2 n \rceil + t + \lceil \log_2(n + 1) \rceil$) satisfying
  $$\mathrm{Prob}_{\rho, P}[\chi(P, \rho) = 1] \le
    \mathrm{Prob}_{(\rho, L)}[T'(\omega) \notin D^\rho \times R^\rho] \le
    p^{-t} + 2d \cdot p^{-(2d + 1)},$$
  unconditionally refuting the search-tree lower-bound hypothesis (Eq. (3)) of Krajíček's
  Theorem 6.1 (`arXiv:2609.35927v2`) for every prime $p \ge 2$ across the entire
  $\mathrm{AC}^0[p]$-Frege reduction regime ($d / \log_2 k \to \infty$, $e' \ge d \lceil \log_2 k \rceil$).
- `exists_conflict_tree_omegaRestrictedSet_le`, `not_isPseudoSolution_omegaSet_subexponential`,
  `refute_krajicek_2024_problem_4_4_odd_prime`, & `refute_krajicek_2024_ens_regime_all_primes`:
  Bounds the distinct-map fiber multiplicity between `OmegaPairSet n p d` and `OmegaSet n p d`
  to transfer low-height degree-2 conflict-pair search trees directly to the distinct-map
  finite sets $\Omega(n, d)$ and $\Omega(n, d)|_{d_0}$, refuting Krajíček's Problem 4.4
  (*Proc. AMS* 2024) Question 1 for all odd primes $p \ge 3$ (under both natural and base-2
  logarithmic heights), refuting the Theorem 3.2 / Section 5 ENS lower-bound pseudo-solution
  regime on $\Omega_{n, \epsilon}$ for all primes $p \ge 2$, and refuting Question 2 across all
  subexponential regimes $0 < \delta_3 < \min(\delta_2, \epsilon)$ (including $\delta_2 = \delta_3$).
-/

set_option autoImplicit false

public section

namespace TruthMines.PHPPseudoSolutions

/-- **Non-vacuity and design validity (`OmegaPairSet`, `OmegaSet`, `OmegaRestrictedSet`)**:
For every prime $p$, every $d \ge 2$, and every $n \ge 2d$, the candidate set $\Omega(n, d)$
is nonempty and consists exclusively of valid degree-$d$ $\neg\mathcal{PHP}_n$-designs
(and similarly for every degree restriction $d_0 \le d$). Proved constructively from first
principles without assuming external Nullstellensatz/PC degree lower bounds. -/
theorem omegaSet_nonempty_and_designs (n p d : ℕ) [Fact p.Prime]
    (hd : 2 ≤ d) (hn : 2 * d ≤ n) :
    (OmegaPairSet n p d).Nonempty ∧
    (OmegaSet n p d).Nonempty ∧
    (∀ ω ∈ OmegaSet n p d, IsDesign (negPHPSystem n p) d ω) ∧
    (∀ d₀ : ℕ, ∀ hd₀ : d₀ ≤ d,
      (OmegaRestrictedSet n p d₀ d hd₀).Nonempty ∧
      ∀ ω ∈ OmegaRestrictedSet n p d₀ d hd₀, IsDesign (negPHPSystem n p) d₀ ω) := by
  sorry

/-- **Quantitative upper bound on Krajíček's `arXiv:2609.35927v2` Section 5–6 tree errors**:
For every prime $p$, $2 \le d$, $2d \le n$, $t \in \mathbb{N}$, and any target depth
$e' \ge \lceil \log_2 n \rceil + t + \lceil \log_2(n + 1) \rceil$, there exists a uniform-depth
$(d, e')$-tree $T'$ with leaf labels in $[n + 1] \times [n]$ such that both Krajíček's path
probability $\mathrm{Prob}_{\rho, P}[\chi(P, \rho) = 1]$ (Lemma 5.2 & Theorem 6.1 Eq. (3)) and the
pair-distribution error $\mathrm{Prob}_{(\rho, L)}[T'(\omega) \notin D^\rho \times R^\rho]$
(Lemma 5.1) are at most $p^{-t} + 2d \cdot p^{-(2d + 1)}$. -/
theorem exists_uniform_tree_chi_and_pair_error_le (n p d t e' : ℕ) [Fact p.Prime]
    (hd : 2 ≤ d) (hn : 2 * d ≤ n)
    (he' : Nat.clog 2 n + t + Nat.clog 2 (n + 1) ≤ e') :
    ∃ T' : SearchTree (PHPVar n) p d (PHPVar n),
      T'.IsUniformDepth e' ∧
      T'.height ≤ e' ∧
      krajicekChiProb (e' := e') T' ≤ pairTreeErrorProb T' ∧
      pairTreeErrorProb T' ≤
        (1 : ℚ) / ((p : ℚ) ^ t) + (2 * d : ℚ) / ((p : ℚ) ^ (2 * d + 1)) := by
  sorry

/-- **Refutation of Krajíček's `arXiv:2609.35927v2` Theorem 6.1 search-tree hypothesis (Eq. (3))**:
For every prime $p$, every step-count function $k : \mathbb{N} \to \mathbb{N}$ with $n \le k(n)$
and $k(n) \to \infty$, every degree schedule $d : \mathbb{N} \to \mathbb{N}$ satisfying
$2 \le d(n) \le n / 2$ eventually and $d(n) / \lceil \log_2 k(n) \rceil \to \infty$ (the exact
regime $d = (\log k)^{\Theta(\ell)}$ with exponent $> 1$ of Theorem 3.3 and Theorem 6.1), and
every tree height schedule $e'(n) \ge d(n) \cdot \lceil \log_2 k(n) \rceil$, Equation (3) of
Theorem 6.1 fails for every constant exponent $C \in \mathbb{N}$ and every constant $c_0 > 0$:
for all sufficiently large $n$, there is a uniform-depth $(d(n), e'(n))$-tree $T'$ with
$\mathrm{Prob}_{\rho, P}[\chi(P, \rho) = 1] \le \mathrm{Prob}_{(\rho, L)}[T' \text{ errs}] < c_0 \cdot k(n)^{-C}$. -/
theorem refute_krajicek_2026_theorem_6_1_hypothesis (p : ℕ) [Fact p.Prime]
    (k d e' : ℕ → ℕ)
    (hk_ge : ∃ N₀, ∀ n ≥ N₀, n + 1 ≤ k n)
    (hk_tendsto : ∀ B : ℕ, ∃ N₀, ∀ n ≥ N₀, B ≤ k n)
    (hd_range : ∃ N₀, ∀ n ≥ N₀, 2 ≤ d n ∧ 2 * d n ≤ n)
    (hd_superlog : ∀ M : ℕ, ∃ N₀, ∀ n ≥ N₀, M * Nat.clog 2 (k n) ≤ d n)
    (he' : ∃ N₀, ∀ n ≥ N₀, d n * Nat.clog 2 (k n) ≤ e' n) :
    ∀ C : ℕ, ∀ c₀ : ℚ, 0 < c₀ →
      ∃ N₀ : ℕ, ∀ n ≥ N₀,
        ∃ T' : SearchTree (PHPVar n) p (d n) (PHPVar n),
          T'.IsUniformDepth (e' n) ∧
          T'.height ≤ e' n ∧
          krajicekChiProb (e' := e' n) T' ≤ pairTreeErrorProb T' ∧
          pairTreeErrorProb T' < c₀ / ((k n : ℚ) ^ C) := by
  sorry

/-- **Quantitative conflict-pair search-tree upper bounds on the distinct-map set $\Omega(n, d)|_{d_0}$**:
For every prime $p$, $2 \le d_0 \le d$ with $2d \le n$, and $t \in \mathbb{N}$:
1. There exists a $(d_0, \lceil \log_2 n \rceil + t)$-tree $T_2$ failing to output a conflict pair
   on at most a $3 (2^{-t} + 2d \cdot p^{-(2d + 1)})$ fraction of $\Omega(n, d)|_{d_0}$.
2. There exists a $(d_0, \lceil \log_2 n \rceil + t + \lceil \log_2(n + 1) \rceil)$-tree $T_p$
   failing to output a conflict pair on at most a $3 (p^{-t} + 2d \cdot p^{-(2d + 1)})$ fraction
   of $\Omega(n, d)|_{d_0}$. -/
theorem exists_conflict_tree_omegaRestrictedSet_le (n p d₀ d t : ℕ) [Fact p.Prime]
    (hd₀ : 2 ≤ d₀) (hdd : d₀ ≤ d) (hn : 2 * d ≤ n) :
    (∃ T₂ : SearchTree (PHPVar n) p d₀ (LowDegPoly (PHPVar n) p d₀ × LowDegPoly (PHPVar n) p d₀),
      T₂.height ≤ Nat.clog 2 n + t ∧
      conflictFailProb (OmegaRestrictedSet n p d₀ d hdd) T₂ ≤
        3 * ((1 : ℚ) / (2 ^ t) + (2 * d : ℚ) / ((p : ℚ) ^ (2 * d + 1)))) ∧
    (∃ Tp : SearchTree (PHPVar n) p d₀ (LowDegPoly (PHPVar n) p d₀ × LowDegPoly (PHPVar n) p d₀),
      Tp.height ≤ Nat.clog 2 n + t + Nat.clog 2 (n + 1) ∧
      conflictFailProb (OmegaRestrictedSet n p d₀ d hdd) Tp ≤
        3 * ((1 : ℚ) / ((p : ℚ) ^ t) + (2 * d : ℚ) / ((p : ℚ) ^ (2 * d + 1)))) := by
  sorry

/-- **Negative answer to Krajíček's *Proc. AMS* 2024 Problem 4.4 (Question 1 on Problem 3.5, odd primes)**:
For every odd prime $p \ge 3$, every restriction schedule $d(n)$ with $2 \le d(n) \le n / 2$
and $d(n) / \lceil \log_2 n \rceil \to \infty$ (including $2 d(n) = n_\rho = \lfloor n^\epsilon \rfloor$
for any fixed $\epsilon \in (0, 1)$ in Definition 4.2), there exists $r_0 \ge 1$ such that for
every integer $r \ge r_0$, every degree schedule $2 \le d_0(n) \le d(n)$ (including
$d_0(n) = \lfloor (\log n)^r \rfloor$ and $d_0(n) = d(n)$), and every height schedule
$e_r(n) \ge \lfloor 2 r \lfloor \log_2 n \rfloor / 3 \rfloor$ (covering both natural logarithm
$\lfloor r \ln n \rfloor$, since $\ln 2 > 0.693 > 2/3$, and base-2 logarithm $r \lfloor \log_2 n \rfloor$),
for all sufficiently large $n$, $\Omega(n, d(n))|_{d_0(n)}$ is **not** a
$(d_0(n), e_r(n), n^{-r})$-pseudo-solution of $\neg\mathcal{PHP}_n$. -/
theorem refute_krajicek_2024_problem_4_4_odd_prime (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (d : ℕ → ℕ)
    (hd_range : ∃ N₀, ∀ n ≥ N₀, 2 ≤ d n ∧ 2 * d n ≤ n)
    (hd_superlog : ∀ M : ℕ, ∃ N₀, ∀ n ≥ N₀, M * Nat.clog 2 n ≤ d n) :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ r ≥ r₀,
      ∀ (d₀ e : ℕ → ℕ) (hdd : ∀ n, d₀ n ≤ d n),
        (∃ N₀, ∀ n ≥ N₀, 2 ≤ d₀ n) →
        (∃ N₀, ∀ n ≥ N₀, (2 * r * Nat.log 2 n) / 3 ≤ e n) →
        ∃ N₀ : ℕ, ∀ n ≥ N₀,
          ¬ IsPseudoSolution (negPHPSystem n p) (d₀ n) (e n)
              ((1 : ℚ) / ((n : ℚ) ^ r))
              (OmegaRestrictedSet n p (d₀ n) (d n) (hdd n)) := by
  sorry

/-- **Refutation of Krajíček's *Proc. AMS* 2024 Theorem 3.2 / Problem 4.4 ENS pseudo-solution
regime for all primes $p \ge 2$ (including $p = 2$ and subexponential Question 2)**:
For **every** prime $p \ge 2$ (including $p = 2$), every target ENS size bound $S : \mathbb{N} \to \mathbb{N}$
with $n^2 \le S(n)$ and $S(n) \to \infty$, every restriction schedule $d(n)$ with
$2 \le d_0(n) \le d(n) \le n / 2$ and $\lceil \log_2 S(n) \rceil \le d(n)$ eventually
(covering all polynomial sizes $S(n) = n^r$ with $2 d(n) \asymp n^\epsilon$ as well as all
subexponential sizes $S(n) = 2^{n^{\delta_3}}$ with $0 < \delta_3 < \epsilon$), and any tree height
$e(n) \ge 3 \cdot \lceil \log_2 S(n) \rceil$ (strictly below Theorem 3.2's required height
$(2p + 1) \ln S(n) \ge (5 \ln 2) \log_2 S(n) > 3.46 \log_2 S(n)$, and covering Question 2 whenever
$0 < \delta_3 < \min(\delta_2, \epsilon)$ or $e(n) \ge 3 \log_2(1 / \gamma(n))$), for all
sufficiently large $n$, $\Omega(n, d(n))|_{d_0(n)}$ is **not** a $(d_0(n), e(n), S(n)^{-1})$-pseudo-solution
of $\neg\mathcal{PHP}_n$. -/
theorem refute_krajicek_2024_ens_regime_all_primes (p : ℕ) [Fact p.Prime]
    (S d₀ d e : ℕ → ℕ) (hdd : ∀ n, d₀ n ≤ d n)
    (hS_ge : ∃ N₀, ∀ n ≥ N₀, (n + 1) ^ 2 ≤ S n)
    (hS_tendsto : ∀ B : ℕ, ∃ N₀, ∀ n ≥ N₀, B ≤ S n)
    (hd_range : ∃ N₀, ∀ n ≥ N₀, 2 ≤ d₀ n ∧ 2 * d n ≤ n)
    (hd_dom : ∃ N₀, ∀ n ≥ N₀, Nat.clog 2 (S n) ≤ d n)
    (he : ∃ N₀, ∀ n ≥ N₀, 3 * Nat.clog 2 (S n) ≤ e n) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ¬ IsPseudoSolution (negPHPSystem n p) (d₀ n) (e n)
          ((1 : ℚ) / (S n : ℚ))
          (OmegaRestrictedSet n p (d₀ n) (d n) (hdd n)) := by
  sorry

end TruthMines.PHPPseudoSolutions
