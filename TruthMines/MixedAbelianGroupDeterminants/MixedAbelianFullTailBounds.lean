import TruthMines.MixedAbelianGroupDeterminants.FrobeniusGroupRingLinearization
import TruthMines.ThreeGroupDeterminants.Cyclotomic9Fourier

/-!
# Sub-Mossinghoff–Pinner Full-Tail Group Determinant Bounds for Mixed Abelian `p`-Groups

Combining the single-generator Frobenius group-ring linearization on `ℤ_{p^t} × ℤ_p`
(`FrobeniusGroupRingLinearization.lean`), the universal index-`p` cyclic-power extension transfer
(`CyclicPowerExtensionTransfer.lean`), and the general-base elementary abelian transfer
(`TruthMines.ThreeGroupDeterminants.Cyclotomic9Fourier`), this module establishes strictly improved
all-parameter full-tail integer group determinant bounds directly advancing Theorems 3.2(i) and 3.3
(Equations (14) and (22)) of Michael J. Mossinghoff and Christopher Pinner, *The integer group
determinants for `ℤ_p^n`* (`arXiv:2609.21224v1`, September 2026):

1. **Direct All-`(p, t)` Improvement of Theorem 3.2(i) (`p^{2 t p + 2} ℤ ⊆ S_0(ℤ_{p^t} × ℤ_p)`)**:
   * For `p = 5` and all `t ≥ 2`: `5^{10 t - 1} ℤ ⊆ S(ℤ_{5^t} × ℤ_5)`
     (`zmod_pow_prod_zmod_full_tail_five`), saving `3` powers of `5` (`5^{19} < 5^{22}` at `t = 2`,
     `5^{29} < 5^{32}` at `t = 3`, ...), plus an augmentation-matched `5^{10 t}` witness
     (`exists_zmod_pow_prod_zmod_witness_five`).
   * For **every** prime `p ≥ 7` (both regular and irregular!) and all `t ≥ 2`:
     `p^{2 t p - p + 5} ℤ ⊆ S(ℤ_{p^t} × ℤ_p)` (`zmod_pow_prod_zmod_full_tail_ge_7`), saving
     `p - 3 ≥ 4` powers of `p` (`7^{26} < 7^{30}`, `11^{38} < 11^{46}`, `37^{116} < 37^{150}` at
     irregular prime `p = 37`), plus an augmentation-matched witness
     (`exists_zmod_pow_prod_zmod_witness_ge_7`).
2. **Direct Improvement of Theorem 3.3 / Equation (14) (`p^{2 t p^s + 2 s} ℤ ⊆ S_0(ℤ_{p^t} × ℤ_{p^s})`)**:
   * For **every** prime `p ≥ 7` and all `t ≥ 2, s ≥ 2`:
     `p^{p^{s - 1} (2 t p - p + 5) + 2 (p^{s - 1} - 1) / (p - 1)} ℤ ⊆ S(ℤ_{p^t} × ℤ_{p^s})`
     (`zmod_pow_prod_zmod_pow_full_tail_ge_7`), whose exponent is **strictly below even the
     isolated single-point exponent `2 t p^s`** by more than `p^{s - 1}`
     (`twoFactorExponent_ge7_lt_mossinghoffPinner`; e.g., `7^{184} < 7^{200}` on `ℤ_{49}^2` and
     `11^{420} < 11^{488}` on `ℤ_{121}^2`).
   * For `p = 5` and all `t ≥ 2`: `5^{50 t + 2} ℤ ⊆ S(ℤ_{5^t} × ℤ_{25})`
     (`zmod_pow_prod_zmod25_full_tail_five`), strictly improving Equation (14)'s `5^{50 t + 4} ℤ`
     (`5^{102} < 5^{104}` on `ℤ_{25} × ℤ_{25}`).
3. **Higher-Rank Mixed Abelian `p`-Groups `ℤ_{p^t} × ℤ_p^{n - 1}` (`n ≥ 3, t ≥ 2, p ≥ 5`)**:
   * For all `p ≥ 7, t ≥ 2, n ≥ 3`:
     `p^{p^{n - 2} (2 t p - p + 5) + 2 (p^{n - 2} - 1) / (p - 1)} ℤ ⊆ S(ℤ_{p^t} × ℤ_p^{n - 1})`
     (`zmod_pow_prod_elemAbelian_full_tail_ge_7`), strictly below `2 t p^{n - 1}` and therefore
     strictly beating both Theorem 3.2(i) + Theorem 2.3 and Equation (22)
     `2 t p^{n - 1} + e(ℤ_p^{n - 1})` for every positive `e(ℤ_p^{n - 1})`.
   * For `p = 5, t ≥ 2, n ≥ 3`:
     `5^{10 t · 5^{n - 2} + 2 (5^{n - 2} - 1) / 4} ℤ ⊆ S(ℤ_{5^t} × ℤ_5^{n - 1})`
     (`zmod_pow_prod_elemAbelian_full_tail_five`), strictly beating Equation (22) against Theorem
     2.1's divisibility lower bound `e(ℤ_5^{n - 1}) ≥ 5^{n - 2} + 2 · 5^{n - 3} + 3`
     (`mixedElemAbelian5Exponent_lt_eq22`; e.g., `5^{102} < 5^{108}` on `ℤ_{25} × ℤ_5^2`).
-/

set_option autoImplicit false

namespace TruthMines.MixedAbelianGroupDeterminants

open scoped BigOperators
open Finset TruthMines.VandiverBernoulliGroupDeterminants TruthMines.ThreeGroupDeterminants

/-! ## Rank-2 Mixed Abelian Groups `ℤ_{p^t} × ℤ_p` (`t ≥ 2, p ≥ 5`) — Improving Theorem 3.2(i) -/

/-- **All-`t` Sub-Theorem-3.2(i) Full-Tail Theorem for `ℤ_{5^t} × ℤ_5` (`t ≥ 2`)**:
`5^{10 t - 1} ℤ ⊆ S(ℤ_{5^t} × ℤ_5)`, improving Mossinghoff–Pinner Theorem 3.2(i)'s
`5^{10 t + 2} ℤ` by `3` powers of `5` for every `t ≥ 2`. -/
theorem zmod_pow_prod_zmod_full_tail_five {t : ℕ} (ht : 2 ≤ t) (k : ℤ) :
    ((5 : ℤ) ^ (10 * t - 1) * k) ∈ groupDetSet (ZMod (5 ^ t) × ZMod 5) := by
  obtain ⟨v, _, hdet⟩ := exists_mixed_zmod5_vec ht k
  exact ⟨v, hdet⟩

/-- Augmentation-matched `5^{10 t}` witness on `ℤ_{5^t} × ℤ_5` (`∑ v = 5^{t + 1}`,
`groupDet v = 5^{10 t}`) for every `t ≥ 2`. -/
theorem exists_zmod_pow_prod_zmod_witness_five {t : ℕ} (ht : 2 ≤ t) :
    ∃ v : ZMod (5 ^ t) × ZMod 5 → ℤ,
      (∑ u : ZMod (5 ^ t) × ZMod 5, v u =
        (Fintype.card (ZMod (5 ^ t) × ZMod 5) : ℤ)) ∧
      groupDet v = (5 : ℤ) ^ (10 * t) := by
  obtain ⟨v, hsum, hdet⟩ := exists_mixed_zmod5_vec ht 5
  refine ⟨v, ?_, ?_⟩
  · rw [hsum, Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Nat.cast_pow]
    norm_num
  · rw [hdet]
    conv_rhs => rw [show 10 * t = (10 * t - 1) + 1 by omega, pow_succ]

/-- **All-`(p, t)` Sub-Theorem-3.2(i) Full-Tail Theorem for `ℤ_{p^t} × ℤ_p` (`p ≥ 7, t ≥ 2`)**:
For every prime `p ≥ 7` (regular or irregular!) and every `t ≥ 2`,
`p^{2 t p - p + 5} ℤ ⊆ S(ℤ_{p^t} × ℤ_p)`, improving Mossinghoff–Pinner Theorem 3.2(i)'s
`p^{2 t p + 2} ℤ` by `p - 3 ≥ 4` powers of `p`. -/
theorem zmod_pow_prod_zmod_full_tail_ge_7 {p : ℕ} [NeZero p] (hp : p.Prime) (hp7 : 7 ≤ p)
    {t : ℕ} (ht : 2 ≤ t) (m : ℤ) :
    ((p : ℤ) ^ (2 * t * p - p + 5) * m) ∈ groupDetSet (ZMod (p ^ t) × ZMod p) := by
  obtain ⟨v, _, hdet⟩ := exists_mixed_zmod_ge7_vec hp hp7 ht m
  exact ⟨v, hdet⟩

/-- Augmentation-matched `p^{2 t p - p + 5}` witness on `ℤ_{p^t} × ℤ_p` (`∑ v = p^{t + 1}`,
`groupDet v = p^{2 t p - p + 5}`) for every prime `p ≥ 7` and `t ≥ 2`. -/
theorem exists_zmod_pow_prod_zmod_witness_ge_7 {p : ℕ} [NeZero p] (hp : p.Prime) (hp7 : 7 ≤ p)
    {t : ℕ} (ht : 2 ≤ t) :
    ∃ v : ZMod (p ^ t) × ZMod p → ℤ,
      (∑ u : ZMod (p ^ t) × ZMod p, v u =
        (Fintype.card (ZMod (p ^ t) × ZMod p) : ℤ)) ∧
      groupDet v = (p : ℤ) ^ (2 * t * p - p + 5) := by
  obtain ⟨v, hsum, hdet⟩ := exists_mixed_zmod_ge7_vec hp hp7 ht 1
  refine ⟨v, ?_, by simpa using hdet⟩
  rw [hsum, mul_one, Fintype.card_prod, ZMod.card, ZMod.card, pow_succ,
    Nat.cast_mul, Nat.cast_pow]

/-- Exact exponent saving `3` over Mossinghoff–Pinner Theorem 3.2(i) at `p = 5`. -/
theorem mixedRank2Exponent_five_lt_mossinghoffPinner {t : ℕ} (ht : 2 ≤ t) :
    (10 * t - 1) + 3 = 2 * t * 5 + 2 ∧ 10 * t - 1 < 2 * t * 5 + 2 := by
  omega

/-- Exact exponent saving `p - 3 ≥ 4` over Mossinghoff–Pinner Theorem 3.2(i) for all `p ≥ 7`. -/
theorem mixedRank2Exponent_ge7_lt_mossinghoffPinner {p t : ℕ} (hp7 : 7 ≤ p) (ht : 2 ≤ t) :
    (2 * t * p - p + 5) + (p - 3) = 2 * t * p + 2 ∧
      4 ≤ p - 3 ∧
      2 * t * p - p + 5 < 2 * t * p + 2 := by
  have hp_le : p ≤ 2 * t * p := by
    calc
      p = 1 * p := (one_mul p).symm
      _ ≤ (2 * t) * p := Nat.mul_le_mul_right p (by omega)
  omega

/-! ## Two-Factor Groups `ℤ_{p^t} × ℤ_{p^s}` (`t, s ≥ 2`) — Improving Theorem 3.3 / Eq. (14) -/

/-- **Sub-Equation-(14) Full-Tail Theorem for `ℤ_{p^t} × ℤ_{p^s}` (`p ≥ 7, t ≥ 2, s ≥ 2`)**:
Every integer multiple of `p^{p^{s - 1} (2 t p - p + 5) + 2 (p^{s - 1} - 1) / (p - 1)}` is realized
as an integer group determinant of `ℤ_{p^t} × ℤ_{p^s}`. -/
theorem zmod_pow_prod_zmod_pow_full_tail_ge_7 {p : ℕ} [NeZero p] (hp : p.Prime) (hp7 : 7 ≤ p)
    {t s : ℕ} (ht : 2 ≤ t) (hs : 2 ≤ s) (k : ℤ) :
    ((p : ℤ) ^ higherRankTransferExponent p (2 * t * p - p + 5) (s - 1) * k) ∈
      groupDetSet (ZMod (p ^ t) × ZMod (p ^ s)) := by
  obtain ⟨v₁, hsum₁, hdet₁⟩ := exists_zmod_pow_prod_zmod_witness_ge_7 hp hp7 ht
  exact full_tail_prod_zmod_pow_of_witness hp (by omega) v₁ hsum₁ hdet₁ hs k

/-- For every `p ≥ 7`, `t ≥ 2`, and `s ≥ 2`, our `ℤ_{p^t} × ℤ_{p^s}` full-tail exponent lies
strictly below even Mossinghoff–Pinner's isolated single-point exponent `2 t p^s` by more than
`p^{s - 1}`, and strictly below Equation (14)'s full-tail exponent `2 t p^s + 2 s` by more than
`p^{s - 1} + 2 s`. -/
theorem twoFactorExponent_ge7_lt_mossinghoffPinner {p t s : ℕ}
    (hp7 : 7 ≤ p) (ht : 2 ≤ t) (hs : 2 ≤ s) :
    higherRankTransferExponent p (2 * t * p - p + 5) (s - 1) + p ^ (s - 1) < 2 * t * p ^ s ∧
      higherRankTransferExponent p (2 * t * p - p + 5) (s - 1) < 2 * t * p ^ s + 2 * s := by
  unfold higherRankTransferExponent
  have hpow_pos : 1 ≤ p ^ (s - 1) := Nat.one_le_pow (s - 1) p (by omega)
  set q := (p ^ (s - 1) - 1) / (p - 1)
  have h2q_lt : 2 * q < p ^ (s - 1) := by
    have h1 : 2 * q ≤ (p - 1) * q := Nat.mul_le_mul_right q (by omega)
    have h2 : (p - 1) * q ≤ p ^ (s - 1) - 1 := Nat.mul_div_le (p ^ (s - 1) - 1) (p - 1)
    omega
  have hp_le : p ≤ 2 * t * p := by
    calc
      p = 1 * p := (one_mul p).symm
      _ ≤ (2 * t) * p := Nat.mul_le_mul_right p (by omega)
  have hbase_le : 2 * t * p - p + 5 ≤ 2 * t * p - 2 := by omega
  have hmul_le : p ^ (s - 1) * (2 * t * p - p + 5) + 2 * p ^ (s - 1) ≤ 2 * t * p ^ s := by
    have hstep := Nat.mul_le_mul_left (p ^ (s - 1)) hbase_le
    have hrhs : p ^ (s - 1) * (2 * t * p - 2) + 2 * p ^ (s - 1) = 2 * t * p ^ s := by
      have hps : p ^ s = p ^ (s - 1) * p := by
        conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
      rw [hps]
      zify [show 2 ≤ 2 * t * p by omega]
      ring
    omega
  omega

/-- General `p = 5` two-factor cyclic-power full-tail bound on `ℤ_{5^t} × ℤ_{5^s}` (`t, s ≥ 2`). -/
theorem zmod_pow_prod_zmod_pow_full_tail_five {t s : ℕ} (ht : 2 ≤ t) (hs : 2 ≤ s) (k : ℤ) :
    ((5 : ℤ) ^ higherRankTransferExponent 5 (10 * t) (s - 1) * k) ∈
      groupDetSet (ZMod (5 ^ t) × ZMod (5 ^ s)) := by
  have hp5 : Nat.Prime 5 := by decide
  obtain ⟨v₁, hsum₁, hdet₁⟩ := exists_zmod_pow_prod_zmod_witness_five ht
  exact full_tail_prod_zmod_pow_of_witness hp5 (by decide) v₁ hsum₁ hdet₁ hs k

/-- **Sub-Equation-(14) Full-Tail Theorem for `ℤ_{5^t} × ℤ_{25}` (`t ≥ 2`)**:
`5^{50 t + 2} ℤ ⊆ S(ℤ_{5^t} × ℤ_{25})`, strictly improving Mossinghoff–Pinner Theorem 3.3 /
Equation (14)'s `5^{50 t + 4} ℤ` by `2` powers of `5` (in particular `5^{102} ℤ ⊆ S(ℤ_{25}^2)`
versus `5^{104} ℤ`). -/
theorem zmod_pow_prod_zmod25_full_tail_five {t : ℕ} (ht : 2 ≤ t) (k : ℤ) :
    ((5 : ℤ) ^ (50 * t + 2) * k) ∈ groupDetSet (ZMod (5 ^ t) × ZMod 25) ∧
      50 * t + 2 < 2 * t * 5 ^ 2 + 2 * 2 := by
  refine ⟨?_, by omega⟩
  obtain ⟨w, hw⟩ := zmod_pow_prod_zmod_pow_full_tail_five ht (s := 2) le_rfl k
  let e := prodZModCongrAddEquiv (ZMod (5 ^ t)) (show 25 = 5 ^ 2 by decide)
  refine ⟨w ∘ e, ?_⟩
  rw [groupDet_comp_addEquiv e w, hw]
  have hexp : higherRankTransferExponent 5 (10 * t) (2 - 1) = 50 * t + 2 := by
    unfold higherRankTransferExponent
    omega
  rw [hexp]

/-! ## Higher-Rank Mixed Abelian `p`-Groups `ℤ_{p^t} × ℤ_p^{n - 1}` (`n ≥ 3, t ≥ 2, p ≥ 5`) -/

/-- Canonical additive equivalence splitting `ZMod (p ^ t) × C_p^{m + 1}` as
`(ZMod (p ^ t) × ZMod p) × C_p^m` (peeling the first elementary abelian coordinate). -/
def zmodPowProdElemAbelianSplitAddEquiv (p t m : ℕ) :
    ZMod (p ^ t) × ElemAbelianGroup p (m + 1) ≃+
      (ZMod (p ^ t) × ZMod p) × ElemAbelianGroup p m where
  toFun x := ((x.1, x.2 0), fun i => x.2 i.succ)
  invFun y := (y.1.1, Fin.cons y.1.2 y.2)
  left_inv x := by
    ext i
    · rfl
    · exact Fin.cases rfl (fun _ => rfl) i
  right_inv y := by
    rcases y with ⟨⟨a, b⟩, f⟩
    ext
    · rfl
    · rfl
    · rfl
  map_add' x₁ x₂ := by
    ext
    · rfl
    · rfl
    · rfl

/-- **All-`(p, t, n)` Higher-Rank Mixed Full-Tail Theorem (`p ≥ 7, t ≥ 2, n ≥ 3`)**:
`p^{p^{n - 2} (2 t p - p + 5) + 2 (p^{n - 2} - 1) / (p - 1)} ℤ ⊆ S(ℤ_{p^t} × ℤ_p^{n - 1})`. -/
theorem zmod_pow_prod_elemAbelian_full_tail_ge_7 {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp7 : 7 ≤ p) {t n : ℕ} (ht : 2 ≤ t) (hn : 3 ≤ n) (k : ℤ) :
    ((p : ℤ) ^ higherRankTransferExponent p (2 * t * p - p + 5) (n - 2) * k) ∈
      groupDetSet (ZMod (p ^ t) × ElemAbelianGroup p (n - 1)) := by
  obtain ⟨m, hm_eq⟩ : ∃ m, n - 1 = m + 1 := ⟨n - 2, by omega⟩
  have hm_pos : 1 ≤ m := by omega
  have hm_n2 : n - 2 = m := by omega
  obtain ⟨v₁, hsum₁, hdet₁⟩ := exists_zmod_pow_prod_zmod_witness_ge_7 hp hp7 ht
  obtain ⟨w, hw⟩ :=
    full_tail_prod_elemAbelian_of_witness hp (by omega) v₁ hsum₁ hdet₁ hm_pos k
  rw [hm_n2, hm_eq]
  let e := zmodPowProdElemAbelianSplitAddEquiv p t m
  exact ⟨w ∘ e, by rw [groupDet_comp_addEquiv e w, hw]⟩

/-- For all `p ≥ 7, t ≥ 2, n ≥ 3`, our higher-rank mixed full-tail exponent on
`ℤ_{p^t} × ℤ_p^{n - 1}` is strictly smaller than `2 t p^{n - 1}`, hence strictly beats both
Theorem 3.2(i) + Theorem 2.3 and Equation (22) `2 t p^{n - 1} + e(ℤ_p^{n - 1})` for every
`e(ℤ_p^{n - 1}) ≥ 0`. -/
theorem mixedElemAbelianGe7Exponent_lt_eq22 {p t n : ℕ}
    (hp7 : 7 ≤ p) (ht : 2 ≤ t) (hn : 3 ≤ n) (e_sub : ℕ) :
    higherRankTransferExponent p (2 * t * p - p + 5) (n - 2) <
      2 * t * p ^ (n - 1) + e_sub := by
  have h := (twoFactorExponent_ge7_lt_mossinghoffPinner hp7 ht (s := n - 1) (by omega)).1
  have hsub : n - 1 - 1 = n - 2 := by omega
  rw [hsub] at h
  have hpos : 1 ≤ p ^ (n - 2) := Nat.one_le_pow (n - 2) p (by omega)
  omega

/-- **All-`(t, n)` Higher-Rank Mixed Full-Tail Theorem at `p = 5` (`t ≥ 2, n ≥ 3`)**:
`5^{10 t · 5^{n - 2} + 2 (5^{n - 2} - 1) / 4} ℤ ⊆ S(ℤ_{5^t} × ℤ_5^{n - 1})`. -/
theorem zmod_pow_prod_elemAbelian_full_tail_five {t n : ℕ}
    (ht : 2 ≤ t) (hn : 3 ≤ n) (k : ℤ) :
    ((5 : ℤ) ^ higherRankTransferExponent 5 (10 * t) (n - 2) * k) ∈
      groupDetSet (ZMod (5 ^ t) × ElemAbelianGroup 5 (n - 1)) := by
  have hp5 : Nat.Prime 5 := by decide
  obtain ⟨m, hm_eq⟩ : ∃ m, n - 1 = m + 1 := ⟨n - 2, by omega⟩
  have hm_pos : 1 ≤ m := by omega
  have hm_n2 : n - 2 = m := by omega
  obtain ⟨v₁, hsum₁, hdet₁⟩ := exists_zmod_pow_prod_zmod_witness_five ht
  obtain ⟨w, hw⟩ :=
    full_tail_prod_elemAbelian_of_witness hp5 (by decide) v₁ hsum₁ hdet₁ hm_pos k
  rw [hm_n2, hm_eq]
  let e := zmodPowProdElemAbelianSplitAddEquiv 5 t m
  exact ⟨w ∘ e, by rw [groupDet_comp_addEquiv e w]; simpa using hw⟩

/-- Strict improvement of `zmod_pow_prod_elemAbelian_full_tail_five` over Mossinghoff–Pinner
Equation (22) combined with Theorem 2.1's divisibility lower bound
`e(ℤ_5^{n - 1}) ≥ 5^{n - 2} + 2 · 5^{n - 3} + 3` for all `t ≥ 2, n ≥ 3`. -/
theorem mixedElemAbelian5Exponent_lt_eq22 {t n : ℕ} (_ht : 2 ≤ t) (hn : 3 ≤ n) :
    higherRankTransferExponent 5 (10 * t) (n - 2) <
      2 * t * 5 ^ (n - 1) + (5 ^ (n - 2) + 2 * 5 ^ (n - 3) + 3) := by
  unfold higherRankTransferExponent
  have h5_split : 5 ^ (n - 1) = 5 ^ (n - 2) * 5 := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
  have h1 : 2 * t * 5 ^ (n - 1) = 5 ^ (n - 2) * (10 * t) := by
    rw [h5_split]; ring
  set q := (5 ^ (n - 2) - 1) / (5 - 1)
  have hq : 4 * q ≤ 5 ^ (n - 2) - 1 := Nat.mul_div_le (5 ^ (n - 2) - 1) 4
  have hpow_pos : 1 ≤ 5 ^ (n - 2) := Nat.one_le_pow (n - 2) 5 (by decide)
  omega

end TruthMines.MixedAbelianGroupDeterminants
