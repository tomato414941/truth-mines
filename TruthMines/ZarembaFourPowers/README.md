# Hensley's Sharp `4`-Zaremba Bound on Composite Power Sequences via Half-Integer Continuant Pairs

This package develops a machine-checked Lean 4 theory of **half-integer continuant pair folding at partial-quotient bound $M = 4$** (`HalfPair4 q`), settling **Hensley's $4$-Zaremba Conjecture** ($K(q) \le 4$) for all five classical $\{2, 3\}$- and $\{2, 5\}$-composite geometric sequences $6^n$ ($n \ge 2$), $10^n$ ($n \ge 1$, together with $2 \cdot 10^n$ for all $n \ge 0$), $12^n$ ($n \ge 1$), $18^n$ ($n \ge 1$), and $20^n$ ($n \ge 1$), expressed directly in terms of Mathlib's `GenContFract.of ((a : ℚ) / (q : ℚ))`.

## Mathematical background and prior art

For an integer $q \ge 2$, write $K(q) := \min_{\gcd(a, q) = 1} \max_i c_i(a / q)$ for the minimum largest partial quotient over all reduced proper fractions $a / q = [0; c_1, \dots, c_r]$.

- **Zaremba's bound $5$ vs. Hensley's sharp bound $4$.** S. K. Zaremba (*Applications of Number Theory to Numerical Analysis*, Academic Press, 1972, pp. 39–119) conjectured $K(q) \le 5$ for every $q \ge 2$ and observed that $q \in \{6, 54, 150\}$ require partial quotient $5$; Hensley's $4$-Zaremba Conjecture (OEIS A195901; formalized as `HensleyFourZarembaConjecture` in `TruthMines.ZarembaHyperbinaryRadical.Questions`) predicts $K(q) \le 4$ for every $q \ge 2$ outside $\{6, 54, 150\}$.
- **The single-word folding barrier on composite power sequences.** Classical single-word continued-fraction folding $q \mapsto z \cdot q^2$ inserts a bridge partial quotient $z - 1$, forcing $z \le M + 1$ at bound $M$. Consequently, single-word folding (and its dyadic-tower generalizations in `TruthMines.ZarembaHyperbinaryRadical`) can only multiply by integers $z \in \{1, 2, 3, 4, 5\}$ at bound $M = 4$ — which never reaches composite multipliers $d \ge 6$ across general non-$2^N$ exponents $d^n$. Prior deterministic bounds on composite power sequences therefore stalled above $M = 4$:
  - **Powers of $6$:** Yodphotong and Laohakosol (2002) and Shulga (*Bull. London Math. Soc.* 56(8) (2024), 2615–2624) proved $K(6^n) \le 5$ for $n \ge 1$.
  - **Powers of $12$ and $18$:** Dubno (*Amer. Math. Monthly* 131 (2024), Corollary 7, via $d = x^2 y \implies K(d^n) \le x y - 1$) and Shulga (*Bull. LMS* 2024) proved $K(12^n) \le 5$ and $K(18^n) \le 5$ for $n \ge 1$.
  - **Powers of $10$ and $2 \cdot 10^n$:** Shulga's radical bound (*Bull. LMS* 2024) gives $K(10^n) \le 9$ and $K(2 \cdot 10^n) \le 9$; a December 2026 pair-folding construction (`continuable-intelligence/continuable-intelligence-mathematical-results`, `problems/zaremba-powers-of-ten`) lowered both to $K(10^n) \le 5$ and $K(2 \cdot 10^n) \le 5$.
  - **Powers of $20$:** Both Shulga's radical bound $\operatorname{rad}(20) - 1 = 9$ and Dubno's $x^2 y$ bound ($20 = 2^2 \cdot 5 \implies 2 \cdot 5 - 1 = 9$) give only $K(20^n) \le 9$.

| Sequence | Prior best published / preprint bound | This package (`ZarembaFourPowers`) | Uniform optimality |
| --- | --- | --- | --- |
| $6^n$ ($n \ge 2$) | $K(6^n) \le 5$ (Yodphotong–Laohakosol 2002; Shulga 2024) | **$K(6^n) \le 4$** (`zarembaBounded_six_pow_four`, `zarembaBounded_six_pow_four_iff`) | Sharp: $K(6^1) = 5$, $K(6^3) = K(216) = 4$ |
| $10^n$ ($n \ge 1$) | $K(10^n) \le 9$ (Shulga 2024); $\le 5$ (Dec 2026 preprint) | **$K(10^n) \le 4$** (`zarembaBounded_ten_pow_four`) | Matches Niederreiter's $K(5^n) \le 4$ |
| $2 \cdot 10^n$ ($n \ge 0$) | $K(2 \cdot 10^n) \le 9$ (Shulga 2024); $\le 5$ (Dec 2026 preprint) | **$K(2 \cdot 10^n) \le 4$** (`zarembaBounded_two_mul_ten_pow_four`) | Sharp: $K(2 \cdot 10^1) = K(20) = 4$ |
| $12^n$ ($n \ge 1$) | $K(12^n) \le 5$ (Dubno *Monthly* 2024; Shulga 2024) | **$K(12^n) \le 4$** (`zarembaBounded_twelve_pow_four`) | Resolves Hensley's bound $4$ |
| $18^n$ ($n \ge 1$) | $K(18^n) \le 5$ (Dubno *Monthly* 2024; Shulga 2024) | **$K(18^n) \le 4$** (`zarembaBounded_eighteen_pow_four`) | Resolves Hensley's bound $4$ |
| $20^n$ ($n \ge 1$) | $K(20^n) \le 9$ (Shulga 2024; Dubno *Monthly* 2024) | **$K(20^n) \le 4$** (`zarembaBounded_twenty_pow_four`) | Sharp: $K(20^1) = K(20) = 4$ |

## Proof architecture: asymmetric $z = 1$ seam cancellation and dyadic shell closure

1. **Uniqueness of half-integer pairs ($d = 2$) and `HalfPair4 q`.** A closed cyclic constellation of $d \ge 2$ fractions shifted by $1/d \pmod 1$ spans at least $(d - 1)/d$, whereas every bound-$M$ continued fraction lies in $(\frac{1}{M+1}, \frac{M}{M+1})$ of width $\frac{M - 1}{M + 1}$; hence $d < \frac{M + 1}{2}$, making $d = 2$ (half-integer pairs) the unique cyclic order at bounds $M \in \{4, 5\}$. We define `HalfPair4 q` as a pair of determinant-$+1$ bound-$4$ continuant words $(w, v)$ of common denominator $q$, prefix classes `StartA4 w` ($a_w / q \in (1/5, 1/2)$) and `StartB4 v` ($a_v / q \in (1/2, 4/5)$), forward shift $a_v - a_w = q / 2$, and matched canonical/split-tail suffix classes `(EndA4 w ∧ EndB4 v)` or `(EndB4 w ∧ EndA4 v)` with reversed shift $b_v - b_w = \pm q / 2$.
2. **Zero-blowup asymmetric $z = 1$ seam cancellation at $M = 4$.** In a half-integer cross-fold with multiplier $\frac{2 m - 1}{2}$, the two bridge parameters are $(x, y) \in \{(m, m - 1), (m - 1, m)\}$. For $\mu = \frac{3}{2}$ ($m = 2$), one bridge parameter equals $z = 1$. Whereas symmetric $z = 1$ folding $u \cdot \text{bridge}(1) \cdot r^T$ sums the boundary partial quotients and overflows bound $4$, in `HalfPair4` the $z = 1$ cross-fold always pairs a split-tail word `EndB4 u` ($u = u_{\mathrm{init}} \mathbin{+\!+} [c, 1]$, $c \in \{1, 2, 3\}$) with a canonical-tail word `EndA4 r` ($r = r_{\mathrm{init}} \mathbin{+\!+} [k]$, $k \in \{2, 3, 4\}$). The continuant matrix identity
   $$\begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix} \begin{pmatrix} 1 & -1 \\ 1 & 0 \end{pmatrix} \begin{pmatrix} k & 1 \\ 1 & 0 \end{pmatrix} = \begin{pmatrix} 2 & 1 \\ 1 & 0 \end{pmatrix} \begin{pmatrix} k - 1 & 1 \\ 1 & 0 \end{pmatrix}$$
   absorbs the trailing $1$ of $u$ and replaces the seam by $[2, k - 1] \subseteq \{1, 2, 3\}$ (`exists_word_fold_one_endB_endA`), while $z \in \{2, 3, 4, 5\}$ uses $[z - 1, 1, k - 1]$ on `EndA4 r` and $[z - 1, c + 1]$ on `EndB4 r` (`exists_word_fold_ge_two`). Consequently, **all eight** multipliers
   $$\mu \in \left\{\frac{3}{2},\, 2,\, \frac{5}{2},\, 3,\, \frac{7}{2},\, 4,\, \frac{9}{2},\, 5\right\}$$
   preserve `HalfPair4` without increasing the maximum partial quotient beyond $4$ (`HalfPair4.mul_int`, `HalfPair4.mul_half`).
3. **Three parametrized dyadic shell-induction engines (`TwoOddState`, `FourOddState`, `TwoSqState`).** Because both $p / 2$ and $p$ belong to the closed multiplier set for $p \in \{3, 5\}$, finite shift bundles propagate cleanly from $k$ to both $2 k$ and $2 k + 1$:
   - `TwoOddState p k` ($\{p (2p)^{k-1}, (2p)^k, 2 (2p)^k\}$): closes $6^n$ from shell $k \in [10, 19]$ and $10^n, 2 \cdot 10^n$ from shell $k \in [8, 15]$;
   - `FourOddState p k` ($\{2p (4p)^{k-1}, (4p)^k, 2 (4p)^k, 4 (4p)^k\}$): closes $12^n$ from shell $k \in [6, 11]$ and $20^n$ from shell $k \in [5, 9]$;
   - `TwoSqState p k` ($6$-shift bundle $\{p^t \cdot 2^s (2 p^2)^k : s \in \{-1, 0, 1\},\, t \in \{0, 1\}\}$): closes $18^n$ from shell $k \in [6, 11]$.
4. **Kernel-only verification (`0 sorry`, `0 native_decide`).** All $95$ base `HalfPair4` seeds and small-exponent single words are checked via pure-`ℕ` continuant evaluation (`wordMatNat`, `halfPair4_of_check`, `zarembaBounded_of_checkSingle4`) by `rfl`, and all five sharpness lower bounds (`not_zarembaBounded_six_four`, `not_zarembaBounded_54_four`, `not_zarembaBounded_150_four`, `not_zarembaBounded_216_three`, `not_zarembaBounded_twenty_three`) are checked via a pure-`ℕ` fuel-bounded Euclidean binary-tree verifier (`checkNotZarembaBounded`, `not_zarembaBounded_of_check`) proved sound against `GenContFract.of`.

## Module layout

| File | Contents |
| --- | --- |
| [PairEngine.lean](PairEngine.lean) | `NatMat2` / `wordMatNat`, `HalfPair4`, `HalfPair4.zarembaBounded`, asymmetric $z = 1$ and $z \in \{2..5\}$ seam identities, `HalfPair4.mul_int` / `HalfPair4.mul_half`, `checkHalfPair4` / `checkSingle4` soundness, and the `TwoOddState`, `FourOddState`, and `TwoSqState` dyadic shell engines |
| [CertificatesSixTen.lean](CertificatesSixTen.lean) | Kernel-verified (`rfl`) base certificates closing `TwoOddState 3` on $[10, 19]$ ($6^n$) and `TwoOddState 5` on $[8, 15]$ ($10^n$ and $2 \cdot 10^n$) |
| [CertificatesTwelveTwentyEighteen.lean](CertificatesTwelveTwentyEighteen.lean) | Kernel-verified (`rfl`) base certificates closing `FourOddState 3` on $[6, 11]$ ($12^n$), `FourOddState 5` on $[5, 9]$ ($20^n$), and `TwoSqState 3` on $[6, 11]$ ($18^n$) |
| [Sharpness.lean](Sharpness.lean) | Sound pure-`ℕ` Euclidean negative checker `checkNotZarembaBounded` and proofs of `¬ ZarembaBounded q 4` for $q \in \{6, 54, 150\}$ and `¬ ZarembaBounded q 3` for $q \in \{20, 216\}$ |
| [Main.lean](Main.lean) | Headline theorems `zarembaBounded_six_pow_four`, `zarembaBounded_six_pow_four_iff`, `zarembaBounded_ten_pow_four`, `zarembaBounded_two_mul_ten_pow_four`, `zarembaBounded_twelve_pow_four`, `zarembaBounded_eighteen_pow_four`, `zarembaBounded_twenty_pow_four`, and `hensley_four_zaremba_composite_powers` |
