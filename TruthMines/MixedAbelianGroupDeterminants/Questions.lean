import TruthMines.Frontier
import TruthMines.MixedAbelianGroupDeterminants.MixedAbelianFullTailBounds

/-!
# Named Questions and Frontier for Mixed Abelian `p`-Group Integer Determinants

Registers the settled level-2 cyclotomic telescoping theorems (including proofs of the previously
open `ZMod25ProdZ5FullTailImprovementQuestion` and `ZMod27ProdZ3FullTailImprovementQuestion`) and
the remaining sharp full-tail exponent and asymptotic slope questions for mixed abelian `p`-groups
following our improvements over Michael J. Mossinghoff and Christopher Pinner,
*The integer group determinants for `ℤ_p^n`* (`arXiv:2609.21224v1`, September 18, 2026):

## Settled questions
* `ZMod25ProdZ5FullTailImprovementQuestion` (**proved** at `e = 16 < 19` by
  `zmod25ProdZ5FullTailImprovementQuestion_proved`): two-level cyclotomic telescoping on
  `ℤ_{25} × ℤ_5` establishes `5^{16} ℤ ⊆ S(ℤ_{25} × ℤ_5)` (`zmod25_prod_zmod5_full_tail_sixteen`),
  improving `zmod_pow_prod_zmod_full_tail_five` at `t = 2` (`5^{19} ℤ`) by `3` powers of `5` and
  Mossinghoff–Pinner Theorem 3.2(i) (`5^{22} ℤ`) by `6` powers of `5`.
* `ZMod27ProdZ3FullTailImprovementQuestion` (**proved** at `e = 17 < 20` by
  `zmod27ProdZ3FullTailImprovementQuestion_proved`): level-2 Frobenius linearization in `ℤ[ℤ_9]`
  establishes `3^{17} ℤ ⊆ S(ℤ_{27} × ℤ_3)` (`zmod27_prod_zmod3_full_tail`), improving
  Mossinghoff–Pinner Theorem 3.2(i) (`3^{20} ℤ` at `p = 3, t = 3`) by `3` powers of `3`.
* `PrimeThreeAllTMixedRank2FullTailBound` (**proved**): `3^{6 t - 1} ℤ ⊆ S(ℤ_{3^t} × ℤ_3)` for all
  `t ≥ 3` (`zmod_pow_prod_zmod_full_tail_three`, improving Theorem 3.2(i)'s `3^{6 t + 2} ℤ` by `3`
  powers of `3`).
* `PrimeThreeAllTMixedZMod9FullTailBound` (**proved**): `3^{18 t + 2} ℤ ⊆ S(ℤ_{3^t} × ℤ_9)` for all
  `t ≥ 3` (`zmod_pow_prod_zmod9_full_tail_three`, improving Theorem 3.3 / Equation (14)'s
  `3^{18 t + 4} ℤ` by `2` powers of `3`).
* `PrimeThreeAllTHigherRankMixedFullTailBound` (**proved**):
  `3^{(6 t + 1) · 3^{n - 2} - 1} ℤ ⊆ S(ℤ_{3^t} × ℤ_3^{n - 1})` for all `t ≥ 3, n ≥ 3`
  (`zmod_pow_prod_elemAbelian_full_tail_three`, beating Equation (22)'s
  `3^{6 t · 3^{n - 2} + e(ℤ_3^{n - 1})} ℤ` by `4` at `n = 3`, `12` at `n = 4`, and at least
  `3^{n - 2} + 1` for all `n ≥ 3`).
* `ZMod25SqFullTailBound82` (**proved**): `5^{82} ℤ ⊆ S(ℤ_{25} × ℤ_{25})`
  (`zmod25_sq_full_tail_eighty_two`, improving `zmod_pow_prod_zmod25_full_tail_five` at `t = 2`
  (`5^{102} ℤ`) by `20` powers of `5` and Equation (14)'s `5^{104} ℤ` by `22` powers of `5`).
* `ZMod25HigherRankElemAbelian5FullTailBound` (**proved**):
  `5^{16 · 5^{n - 2} + 2 (5^{n - 2} - 1) / 4} ℤ ⊆ S(ℤ_{25} × ℤ_5^{n - 1})` for all `n ≥ 3`
  (`zmod25_prod_elemAbelian_full_tail_sixteen`, improving `zmod_pow_prod_elemAbelian_full_tail_five`
  at `t = 2` by `4 · 5^{n - 2} ≥ 20` powers of `5`).

## Open frontier questions
* `LinearSlopeMixedAbelianFullTailQuestion`: whether for every prime `p ≥ 5` there exists a
  `t`-independent constant `C` such that `p^{t p + C} ℤ ⊆ S(ℤ_{p^t} × ℤ_p)` for all `t ≥ 2`,
  closing the asymptotic leading-slope gap in `t` between Mossinghoff–Pinner Theorem 3.1's
  divisibility floor `t p + 3` and our sub-Theorem-3.2(i) bounds `10 t - 1` (`p = 5`) and
  `2 t p - p + 5` (`p ≥ 7`) (with the analogous `3 t + O(1)` versus `6 t - 1` slope gap now opened
  at `p = 3` as well).
* `ZMod25ProdZ5BelowSixteenFullTailQuestion`: whether `S(ℤ_{25} × ℤ_5)` admits a full-tail exponent
  `e < 16` strictly below `5^{16} ℤ ⊆ S(ℤ_{25} × ℤ_5)` (`zmod25_prod_zmod5_full_tail_sixteen`),
  where Theorem 3.2(ii) proves `5^{13} ∉ S_0(ℤ_{25} × ℤ_5)` (`14 ≤ e ≤ 16`).
* `ZMod27ProdZ3BelowSeventeenFullTailQuestion`: whether `S(ℤ_{27} × ℤ_3)` admits a full-tail
  exponent `e < 17` strictly below `3^{17} ℤ ⊆ S(ℤ_{27} × ℤ_3)` (`zmod27_prod_zmod3_full_tail`),
  where Theorem 3.2(ii) proves `3^{12} ∉ S_0(ℤ_{27} × ℤ_3)` (`13 ≤ e ≤ 17`).
-/

set_option autoImplicit false

namespace TruthMines.MixedAbelianGroupDeterminants

open TruthMines.VandiverBernoulliGroupDeterminants

/-! ## Settled questions -/

/-- **Order-125 Mixed `5`-Group `ℤ_{25} × ℤ_5` Full-Tail Threshold Question (`arXiv:2609.21224v1`,
Theorems 3.1 & 3.2(i))**:
Does `S(ℤ_{25} × ℤ_5)` admit a full-tail power `5^e ℤ ⊆ S(ℤ_{25} × ℤ_5)` with `e < 19` strictly
below our level-1 bound `5^{19} ℤ ⊆ S(ℤ_{25} × ℤ_5)` (`zmod_pow_prod_zmod_full_tail_five` at
`t = 2`, between Theorem 3.1's divisibility lower bound `13` and `19`)? -/
@[open_question, search_keys "2609.21224" "Mossinghoff" "Pinner" "Theorem 3.2" "Z_25 x Z_5" "integer group determinants"]
def ZMod25ProdZ5FullTailImprovementQuestion : Prop :=
  ∃ e : ℕ, e < 19 ∧ ∀ k : ℤ, ((5 : ℤ) ^ e * k) ∈ groupDetSet (ZMod 25 × ZMod 5)

theorem zmod25ProdZ5FullTailImprovementQuestion_proved :
    ZMod25ProdZ5FullTailImprovementQuestion :=
  ⟨16, by decide, zmod25_prod_zmod5_full_tail_sixteen⟩

/-- **Order-81 Mixed `3`-Group `ℤ_{27} × ℤ_3` Full-Tail Threshold Question (`arXiv:2609.21224v1`,
Theorems 3.1 & 3.2(i))**:
Does `S(ℤ_{27} × ℤ_3)` admit a full-tail power `3^e ℤ ⊆ S(ℤ_{27} × ℤ_3)` with `e < 20` strictly
below Mossinghoff–Pinner Theorem 3.2(i)'s bound `3^{20} ℤ` at `p = 3, t = 3` (where Theorem 3.1
gives the divisibility lower bound `(t + 1) · 3 = 12 ≤ e`)? -/
@[open_question, search_keys "2609.21224" "Mossinghoff" "Pinner" "Theorem 3.2" "Z_27 x Z_3" "integer group determinants"]
def ZMod27ProdZ3FullTailImprovementQuestion : Prop :=
  ∃ e : ℕ, e < 20 ∧ ∀ k : ℤ, ((3 : ℤ) ^ e * k) ∈ groupDetSet (ZMod 27 × ZMod 3)

theorem zmod27ProdZ3FullTailImprovementQuestion_proved :
    ZMod27ProdZ3FullTailImprovementQuestion :=
  ⟨17, by decide, zmod27_prod_zmod3_full_tail⟩

/-- **All-`t` (`t ≥ 3`) Rank-2 Mixed `3`-Group Full-Tail Theorem (`3^{6 t - 1} ℤ ⊆ S(ℤ_{3^t} × ℤ_3)`)**:
strictly improves Mossinghoff–Pinner Theorem 3.2(i)'s `3^{6 t + 2} ℤ` (`arXiv:2609.21224v1`) by `3`
powers of `3` for every `t ≥ 3`. -/
@[open_question, search_keys "2609.21224" "Mossinghoff" "Pinner" "Theorem 3.2" "Z_{3^t} x Z_3" "6t - 1"]
def PrimeThreeAllTMixedRank2FullTailBound : Prop :=
  ∀ {t : ℕ}, 3 ≤ t → ∀ k : ℤ,
    ((3 : ℤ) ^ (6 * t - 1) * k) ∈ groupDetSet (ZMod (3 ^ t) × ZMod 3)

theorem primeThreeAllTMixedRank2FullTailBound_proved :
    PrimeThreeAllTMixedRank2FullTailBound :=
  fun {_} ht k => zmod_pow_prod_zmod_full_tail_three ht k

/-- **All-`t` (`t ≥ 3`) Two-Factor Mixed `3`-Group Full-Tail Theorem
(`3^{18 t + 2} ℤ ⊆ S(ℤ_{3^t} × ℤ_9)`)**:
strictly improves Mossinghoff–Pinner Theorem 3.3 / Equation (14)'s `3^{18 t + 4} ℤ`
(`arXiv:2609.21224v1`, at `p = 3, s = 2 < t`) by `2` powers of `3` for every `t ≥ 3`. -/
@[open_question, search_keys "2609.21224" "Mossinghoff" "Pinner" "Theorem 3.3" "Z_{3^t} x Z_9" "18t + 2"]
def PrimeThreeAllTMixedZMod9FullTailBound : Prop :=
  ∀ {t : ℕ}, 3 ≤ t → ∀ k : ℤ,
    ((3 : ℤ) ^ (18 * t + 2) * k) ∈ groupDetSet (ZMod (3 ^ t) × ZMod 9)

theorem primeThreeAllTMixedZMod9FullTailBound_proved :
    PrimeThreeAllTMixedZMod9FullTailBound :=
  fun {_} ht k => zmod_pow_prod_zmod9_full_tail_three ht k

/-- **All-`t, n` (`t ≥ 3, n ≥ 3`) Higher-Rank Mixed `3`-Group Full-Tail Theorem
(`3^{(6 t + 1) · 3^{n - 2} - 1} ℤ ⊆ S(ℤ_{3^t} × ℤ_3^{n - 1})`)**:
strictly improves Mossinghoff–Pinner Equation (22)'s `3^{6 t · 3^{n - 2} + e(ℤ_3^{n - 1})} ℤ`
(`arXiv:2609.21224v1`) across all `t ≥ 3, n ≥ 3`. -/
@[open_question, search_keys "2609.21224" "Mossinghoff" "Pinner" "Equation 22" "Z_{3^t} x Z_3^{n-1}" "mixed 3-group"]
def PrimeThreeAllTHigherRankMixedFullTailBound : Prop :=
  ∀ {t n : ℕ}, 3 ≤ t → 3 ≤ n → ∀ k : ℤ,
    ((3 : ℤ) ^ ((6 * t + 1) * 3 ^ (n - 2) - 1) * k) ∈
      groupDetSet (ZMod (3 ^ t) × ElemAbelianGroup 3 (n - 1))

theorem primeThreeAllTHigherRankMixedFullTailBound_proved :
    PrimeThreeAllTHigherRankMixedFullTailBound :=
  fun {_ _} ht hn k => zmod_pow_prod_elemAbelian_full_tail_three ht hn k

/-- **Homocyclic `ℤ_{25} × ℤ_{25}` Full-Tail Theorem (`5^{82} ℤ ⊆ S(ℤ_{25} × ℤ_{25})`)**:
strictly improves `zmod_pow_prod_zmod25_full_tail_five` at `t = 2` (`5^{102} ℤ`) by `20` powers of
`5` and Mossinghoff–Pinner Theorem 3.3 / Equation (14)'s `5^{104} ℤ` (`arXiv:2609.21224v1`) by `22`
powers of `5`. -/
@[open_question, search_keys "2609.21224" "Mossinghoff" "Pinner" "Theorem 3.3" "Z_25 x Z_25" "5^82"]
def ZMod25SqFullTailBound82 : Prop :=
  ∀ k : ℤ, ((5 : ℤ) ^ 82 * k) ∈ groupDetSet (ZMod 25 × ZMod 25)

theorem zMod25SqFullTailBound82_proved :
    ZMod25SqFullTailBound82 :=
  zmod25_sq_full_tail_eighty_two

/-- **Higher-Rank Mixed `5`-Group `ℤ_{25} × ℤ_5^{n - 1}` (`n ≥ 3`) Full-Tail Theorem**:
establishes `5^{16 · 5^{n - 2} + 2 (5^{n - 2} - 1) / 4} ℤ ⊆ S(ℤ_{25} × ℤ_5^{n - 1})`, saving
`4 · 5^{n - 2} ≥ 20` powers of `5` over `zmod_pow_prod_elemAbelian_full_tail_five` at `t = 2` and
at least `26` powers of `5` over Mossinghoff–Pinner Equation (22) (`arXiv:2609.21224v1`). -/
@[open_question, search_keys "2609.21224" "Mossinghoff" "Pinner" "Equation 22" "Z_25 x Z_5^{n-1}" "mixed 5-group"]
def ZMod25HigherRankElemAbelian5FullTailBound : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → ∀ k : ℤ,
    ((5 : ℤ) ^ higherRankTransferExponent 5 16 (n - 2) * k) ∈
      groupDetSet (ZMod 25 × ElemAbelianGroup 5 (n - 1))

theorem zMod25HigherRankElemAbelian5FullTailBound_proved :
    ZMod25HigherRankElemAbelian5FullTailBound :=
  fun {_} hn k => zmod25_prod_elemAbelian_full_tail_sixteen hn k

/-! ## Open frontier questions -/

/-- **Asymptotic `t p + O_p(1)` Full-Tail Slope Question for `ℤ_{p^t} × ℤ_p` (`arXiv:2609.21224v1`,
Theorems 3.1 & 3.2(i))**:
For every prime `p ≥ 5`, does there exist a constant `C : ℕ` (independent of `t`) such that
`p^{t p + C} ℤ ⊆ S(ℤ_{p^t} × ℤ_p)` holds for all `t ≥ 2` (matching the leading `t p` slope of
Theorem 3.1's divisibility floor `t p + 3`, strictly below our `2 t p - p + 5` and `10 t - 1`
bounds)? -/
@[open_question, search_keys "2609.21224" "Mossinghoff" "Pinner" "Theorem 3.2" "mixed abelian p-group" "integer group determinants"]
def LinearSlopeMixedAbelianFullTailQuestion : Prop :=
  ∀ (p : ℕ) [NeZero p], p.Prime → 5 ≤ p →
    ∃ C : ℕ, ∀ t : ℕ, 2 ≤ t → ∀ k : ℤ,
      ((p : ℤ) ^ (t * p + C) * k) ∈ groupDetSet (ZMod (p ^ t) × ZMod p)

/-- **Sharpened Order-125 `ℤ_{25} × ℤ_5` Sub-`5^{16}` Full-Tail Threshold Question
(`arXiv:2609.21224v1`, Theorems 3.1 & 3.2)**:
Does `S(ℤ_{25} × ℤ_5)` admit a full-tail power `5^e ℤ ⊆ S(ℤ_{25} × ℤ_5)` with `e < 16` strictly
below our two-level cyclotomic telescoping bound `5^{16} ℤ ⊆ S(ℤ_{25} × ℤ_5)`
(`zmod25_prod_zmod5_full_tail_sixteen`, where Theorem 3.2(ii) proves `5^{13} ∉ S_0(ℤ_{25} × ℤ_5)`,
so the minimal full-tail exponent lies in `{14, 15, 16}`)? -/
@[open_question, search_keys "2609.21224" "Mossinghoff" "Pinner" "Theorem 3.2" "Z_25 x Z_5" "below 5^16"]
def ZMod25ProdZ5BelowSixteenFullTailQuestion : Prop :=
  ∃ e : ℕ, e < 16 ∧ ∀ k : ℤ, ((5 : ℤ) ^ e * k) ∈ groupDetSet (ZMod 25 × ZMod 5)

/-- **Sharpened Order-81 `ℤ_{27} × ℤ_3` Sub-`3^{17}` Full-Tail Threshold Question
(`arXiv:2609.21224v1`, Theorems 3.1 & 3.2)**:
Does `S(ℤ_{27} × ℤ_3)` admit a full-tail power `3^e ℤ ⊆ S(ℤ_{27} × ℤ_3)` with `e < 17` strictly
below our level-2 Frobenius linearization bound `3^{17} ℤ ⊆ S(ℤ_{27} × ℤ_3)`
(`zmod27_prod_zmod3_full_tail`, where Theorem 3.2(ii) proves `3^{12} ∉ S_0(ℤ_{27} × ℤ_3)`, so the
minimal full-tail exponent lies in `{13, 14, 15, 16, 17}`)? -/
@[open_question, search_keys "2609.21224" "Mossinghoff" "Pinner" "Theorem 3.2" "Z_27 x Z_3" "below 3^17"]
def ZMod27ProdZ3BelowSeventeenFullTailQuestion : Prop :=
  ∃ e : ℕ, e < 17 ∧ ∀ k : ℤ, ((3 : ℤ) ^ e * k) ∈ groupDetSet (ZMod 27 × ZMod 3)

end TruthMines.MixedAbelianGroupDeterminants
