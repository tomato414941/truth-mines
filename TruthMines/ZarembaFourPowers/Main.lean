import TruthMines.ZarembaFourPowers.CertificatesSixTen
import TruthMines.ZarembaFourPowers.CertificatesTwelveTwentyEighteen
import TruthMines.ZarembaFourPowers.CertificatesConeThree
import TruthMines.ZarembaFourPowers.CertificatesConeFive
import TruthMines.ZarembaFourPowers.Sharpness

set_option autoImplicit false

/-!
# Hensley's Sharp `4`-Zaremba Bound on Two-Parameter Smooth Cones and Composite Power Sequences

This module assembles the half-integer continuant pair-folding engine (`PairEngine`, `ConeEngine`),
the kernel-checked dyadic shell certificates (`CertificatesSixTen`,
`CertificatesTwelveTwentyEighteen`, `CertificatesConeThree`, `CertificatesConeFive`), and the sound
Euclidean sharpness certificates (`Sharpness`) to establish Hensley's `4`-Zaremba bound
(`ZarembaBounded q 4`) across two-parameter `{2, 3}`- and `{2, 5}`-smooth cones as well as
composite geometric sequences:

* **Exact two-parameter `{2, 3}`-cone characterization**
  (`zarembaBounded_two_pow_mul_three_pow_four_cone_iff`): for all `a, b : ℕ` with `1 ≤ a + b` and
  `b ≤ 2 * a + 4` (covering `3/4` of `[0, N]²` asymptotically, and `2/3` of `{a + b ≤ N}`),
  `ZarembaBounded (2 ^ a * 3 ^ b) 4 ↔ ¬ (a = 1 ∧ b = 1) ∧ ¬ (a = 1 ∧ b = 3)`,
  improving Shulga (*Bull. London Math. Soc.* 2024, Corollary 1.4) from `5` to the sharp uniform
  bound `4` on the cone `b ≤ 2 a + 4` and characterizing `6 = 2 · 3` and `54 = 2 · 3^3` as the
  exact two counterexamples;
* **Zero-exception two-parameter `{2, 5}`-cone bound**
  (`zarembaBounded_two_pow_mul_five_pow_four_cone`): for all `a, c : ℕ` with `1 ≤ a + c` and
  `c ≤ 2 * a + 4` (covering `3/4` of `[0, N]²` asymptotically, and `2/3` of `{a + c ≤ N}`),
  `ZarembaBounded (2 ^ a * 5 ^ c) 4` holds with zero exceptions (improving Shulga
  *Bull. London Math. Soc.* 2024, Theorem 1.2 from radical bound `9` to the sharp uniform bound
  `4` on the cone `c ≤ 2 a + 4`);
* **Powers of `50` and general `{2, 3}` / `{2, 5}` cone bases** (`zarembaBounded_fifty_pow_four`,
  `zarembaBounded_three_cone_base_pow_four_iff`, `zarembaBounded_five_cone_base_pow_four`),
  improving the `x y - 1 = 9` bound given by Dubno (*Amer. Math. Monthly* 2024, Algorithm 5) and
  Shulga (2024, Theorem 1.2) on `50^n` (`50 = 5^2 · 2`) to `4`, alongside every base
  `2^α · p^β` (`p ∈ {3, 5}`, `1 ≤ α`, `β ≤ 2 α`), in addition to `6^n`, `10^n`, `2 · 10^n`,
  `12^n`, `18^n`, and `20^n`.
-/

namespace TruthMines.ZarembaFourPowers

open TruthMines.ZarembaHyperbinaryRadical

/-- **Exact Two-Parameter Cone `4`-Zaremba Characterization for `2^a · 3^b`**: for all `a, b : ℕ`
with `1 ≤ a + b` and `b ≤ 2 * a + 4`,
`ZarembaBounded (2 ^ a * 3 ^ b) 4 ↔ ¬ (a = 1 ∧ b = 1) ∧ ¬ (a = 1 ∧ b = 3)`,
improving Shulga (*Bull. London Math. Soc.* 2024, Corollary 1.4) from `5` to Hensley's optimal
bound `4` across the cone `b ≤ 2 a + 4` and identifying `6 = 2 · 3` and `54 = 2 · 3^3` as the
exact two counterexamples. -/
theorem zarembaBounded_two_pow_mul_three_pow_four_cone_iff {a b : ℕ}
    (hab : 1 ≤ a + b) (hcone : b ≤ 2 * a + 4) :
    ZarembaBounded (2 ^ a * 3 ^ b) 4 ↔ ¬ (a = 1 ∧ b = 1) ∧ ¬ (a = 1 ∧ b = 3) := by
  constructor
  · intro hz
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl, rfl⟩
      exact not_zarembaBounded_six_four (by simpa using hz)
    · rintro ⟨rfl, rfl⟩
      exact not_zarembaBounded_54_four (by simpa using hz)
  · rintro ⟨h11, h13⟩
    exact zarembaBounded_two_pow_mul_three_pow_four_cone hab hcone h11 h13

/-- **Powers of `50` at Hensley's bound `4`**: for every `n ≥ 1`, `ZarembaBounded (50 ^ n) 4`
(improving the bound `9` from Dubno *Amer. Math. Monthly* 2024, Algorithm 5 and Shulga 2024,
Theorem 1.2 to `4`). -/
theorem zarembaBounded_fifty_pow_four {n : ℕ} (hn : 1 ≤ n) :
    ZarembaBounded (50 ^ n) 4 := by
  have heq : 50 ^ n = 2 ^ n * 5 ^ (2 * n) := by
    rw [show (50 : ℕ) = 2 * 5 ^ 2 from by decide, mul_pow, ← pow_mul]
  rw [heq]
  exact zarembaBounded_two_pow_mul_five_pow_four_cone (by omega) (by omega)

/-- **Exact `4`-Zaremba Characterization for All `{2, 3}`-Composite Cone Power Sequences**:
for every base `2^α · 3^β` with `1 ≤ α`, `β ≤ 2 * α` and every `n ≥ 1`,
`ZarembaBounded ((2 ^ α * 3 ^ β) ^ n) 4 ↔ ¬ (α = 1 ∧ β = 1 ∧ n = 1)`. -/
theorem zarembaBounded_three_cone_base_pow_four_iff {α β n : ℕ}
    (hα : 1 ≤ α) (hβ : β ≤ 2 * α) (hn : 1 ≤ n) :
    ZarembaBounded ((2 ^ α * 3 ^ β) ^ n) 4 ↔ ¬ (α = 1 ∧ β = 1 ∧ n = 1) := by
  have heq : (2 ^ α * 3 ^ β) ^ n = 2 ^ (α * n) * 3 ^ (β * n) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  rw [heq]
  have hpos : 1 ≤ α * n := Nat.mul_le_mul hα hn
  have hcone : β * n ≤ 2 * (α * n) + 4 := by
    have h1 : β * n ≤ 2 * (α * n) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right n hβ
    omega
  rw [zarembaBounded_two_pow_mul_three_pow_four_cone_iff (by omega) hcone]
  constructor
  · rintro ⟨h11, _⟩ ⟨rfl, rfl, rfl⟩
    exact h11 ⟨rfl, rfl⟩
  · intro hnot
    refine ⟨?_, ?_⟩
    · rintro ⟨hαn, hβn⟩
      have hα1 : α = 1 := Nat.eq_one_of_mul_eq_one_right hαn
      have hn1 : n = 1 := Nat.eq_one_of_mul_eq_one_left hαn
      subst hα1; subst hn1
      exact hnot ⟨rfl, by omega, rfl⟩
    · rintro ⟨hαn, hβn⟩
      have hα1 : α = 1 := Nat.eq_one_of_mul_eq_one_right hαn
      have hn1 : n = 1 := Nat.eq_one_of_mul_eq_one_left hαn
      subst hα1; subst hn1
      omega

/-- **Zero-Exception `4`-Zaremba Bound for All `{2, 5}`-Composite Cone Power Sequences**:
for every base `2^α · 5^β` with `1 ≤ α`, `β ≤ 2 * α` and every `n ≥ 1`,
`ZarembaBounded ((2 ^ α * 5 ^ β) ^ n) 4`. -/
theorem zarembaBounded_five_cone_base_pow_four {α β n : ℕ}
    (hα : 1 ≤ α) (hβ : β ≤ 2 * α) (hn : 1 ≤ n) :
    ZarembaBounded ((2 ^ α * 5 ^ β) ^ n) 4 := by
  have heq : (2 ^ α * 5 ^ β) ^ n = 2 ^ (α * n) * 5 ^ (β * n) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  rw [heq]
  have hpos : 1 ≤ α * n := Nat.mul_le_mul hα hn
  have hcone : β * n ≤ 2 * (α * n) + 4 := by
    have h1 : β * n ≤ 2 * (α * n) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right n hβ
    omega
  exact zarembaBounded_two_pow_mul_five_pow_four_cone (by omega) hcone

/-- **Powers of `6` at Hensley's bound `4`**: for every `n ≥ 2`, `6^n` admits a coprime numerator
whose regular continued fraction has all partial quotients at most `4` (improving
Yodphotong–Laohakosol 2002 and Shulga 2024 from `5` to the optimal uniform bound `4`). -/
theorem zarembaBounded_six_pow_four {n : ℕ} (hn : 2 ≤ n) :
    ZarembaBounded (6 ^ n) 4 := by
  by_cases hlt : n < 10
  · exact zarembaBounded_six_small hn hlt
  · have hpair : HalfPair4 ((2 * 3) ^ n) := (twoOddState_six_all (by omega)).2.1
    simpa using hpair.zarembaBounded

/-- **Exact `4`-Zaremba characterization for powers of `6`**: for `n ≥ 1`,
`ZarembaBounded (6 ^ n) 4 ↔ 2 ≤ n`, reflecting the unique exception `6^1 = 6` (`K(6) = 5`). -/
theorem zarembaBounded_six_pow_four_iff {n : ℕ} (hn : 1 ≤ n) :
    ZarembaBounded (6 ^ n) 4 ↔ 2 ≤ n := by
  constructor
  · intro hz
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    exact not_zarembaBounded_six_four (by simpa using hz)
  · exact zarembaBounded_six_pow_four

/-- **Powers of `10` at Hensley's bound `4`**: for every `n ≥ 1`, `ZarembaBounded (10 ^ n) 4`
(improving Shulga 2024 from `9` to `4`). -/
theorem zarembaBounded_ten_pow_four {n : ℕ} (hn : 1 ≤ n) :
    ZarembaBounded (10 ^ n) 4 := by
  by_cases hlt : n < 8
  · exact zarembaBounded_ten_small hn hlt
  · have hpair : HalfPair4 ((2 * 5) ^ n) := (twoOddState_ten_all (by omega)).2.1
    simpa using hpair.zarembaBounded

/-- **Doubled powers `2 · 10^n` at Hensley's optimal bound `4`**: for every `n : ℕ`,
`ZarembaBounded (2 * 10 ^ n) 4`. -/
theorem zarembaBounded_two_mul_ten_pow_four (n : ℕ) :
    ZarembaBounded (2 * 10 ^ n) 4 := by
  by_cases hlt : n < 8
  · exact zarembaBounded_two_mul_ten_small hlt
  · have hpair : HalfPair4 (2 * (2 * 5) ^ n) := (twoOddState_ten_all (by omega)).2.2
    simpa using hpair.zarembaBounded

/-- **Powers of `12` at Hensley's bound `4`**: for every `n ≥ 1`, `ZarembaBounded (12 ^ n) 4`
(improving Dubno *Amer. Math. Monthly* 2024, Corollary 7 and Shulga 2024 from `5` to `4`). -/
theorem zarembaBounded_twelve_pow_four {n : ℕ} (hn : 1 ≤ n) :
    ZarembaBounded (12 ^ n) 4 := by
  by_cases hlt : n < 6
  · exact zarembaBounded_twelve_small hn hlt
  · have hpair : HalfPair4 ((4 * 3) ^ n) := (fourOddState_twelve_all (by omega)).2.1
    simpa using hpair.zarembaBounded

/-- **Powers of `18` at Hensley's bound `4`**: for every `n ≥ 1`, `ZarembaBounded (18 ^ n) 4`
(improving Dubno *Amer. Math. Monthly* 2024, Corollary 7 and Shulga 2024 from `5` to `4`). -/
theorem zarembaBounded_eighteen_pow_four {n : ℕ} (hn : 1 ≤ n) :
    ZarembaBounded (18 ^ n) 4 := by
  by_cases hlt : n < 6
  · exact zarembaBounded_eighteen_small hn hlt
  · have hpair : HalfPair4 ((2 * 3 ^ 2) ^ n) := (twoSqState_eighteen_all (by omega)).2.1
    simpa using hpair.zarembaBounded

/-- **Powers of `20` at Hensley's optimal bound `4`**: for every `n ≥ 1`,
`ZarembaBounded (20 ^ n) 4` (improving Shulga 2024 and Dubno 2024 from `9` to the optimal uniform
bound `4`). -/
theorem zarembaBounded_twenty_pow_four {n : ℕ} (hn : 1 ≤ n) :
    ZarembaBounded (20 ^ n) 4 := by
  by_cases hlt : n < 5
  · exact zarembaBounded_twenty_small hn hlt
  · have hpair : HalfPair4 ((4 * 5) ^ n) := (fourOddState_twenty_all (by omega)).2.1
    simpa using hpair.zarembaBounded

/-- **Combined Sharp `4`-Zaremba Theorem for Composite Power Sequences**: simultaneous bound-`4`
bounds across `6^n`, `10^n`, `2 · 10^n`, `12^n`, `18^n`, and `20^n`, together with the direct
uniform-optimality certificates `¬ ZarembaBounded (6 ^ 3) 3` and `¬ ZarembaBounded 20 3`. -/
def HensleyFourZarembaCompositePowers : Prop :=
  (∀ n : ℕ, 1 ≤ n → (ZarembaBounded (6 ^ n) 4 ↔ 2 ≤ n)) ∧
  (∀ n : ℕ, 1 ≤ n → ZarembaBounded (10 ^ n) 4) ∧
  (∀ n : ℕ, ZarembaBounded (2 * 10 ^ n) 4) ∧
  (∀ n : ℕ, 1 ≤ n → ZarembaBounded (12 ^ n) 4) ∧
  (∀ n : ℕ, 1 ≤ n → ZarembaBounded (18 ^ n) 4) ∧
  (∀ n : ℕ, 1 ≤ n → ZarembaBounded (20 ^ n) 4) ∧
  ¬ ZarembaBounded (6 ^ 3) 3 ∧
  ¬ ZarembaBounded 20 3

theorem hensley_four_zaremba_composite_powers : HensleyFourZarembaCompositePowers :=
  ⟨fun _ hn => zarembaBounded_six_pow_four_iff hn,
   fun _ hn => zarembaBounded_ten_pow_four hn,
   zarembaBounded_two_mul_ten_pow_four,
   fun _ hn => zarembaBounded_twelve_pow_four hn,
   fun _ hn => zarembaBounded_eighteen_pow_four hn,
   fun _ hn => zarembaBounded_twenty_pow_four hn,
   not_zarembaBounded_216_three,
   not_zarembaBounded_twenty_three⟩

end TruthMines.ZarembaFourPowers
