/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.Frontier
import TruthMines.ThreeAgentMMS.AtomicTensor

/-!
# Open Questions and Exact Finite-Polytope Equivalences for 3-Agent Additive MMS Fair Division

For indivisible-item fair division among three equal-entitlement agents with nonnegative additive
valuations (goods) or additive costs (chores):

* **Goods (`ThreeAgentAdditiveGoodsMMS α`)**: Uriel Feige, Ariel Sapir, and Laliv Tauber (*A Tight
  Negative Example for MMS Fair Allocations*, WINE 2021) proved that full `1`-MMS allocations need
  not exist for 3 agents and 9 goods, establishing an upper bound of `39 / 40 = 0.975`. Uriel Feige
  and Alexey Norkin (*Improved maximin fair allocation of indivisible items to three agents*,
  `arXiv:2205.05363`, May 2022) proved that an `(11 / 12)`-MMS allocation always exists (using a
  9-bundle `3 × 3` intersection reduction that relaxes the third agent's maximin share to her
  proportional share). Closing or narrowing `[11 / 12, 39 / 40]` remains open.
* **Chores (`ThreeAgentAdditiveChoresMMS β`)**: Feige, Sapir, and Tauber (2021) established a lower
  bound of `44 / 43`, and Feige and Norkin (`arXiv:2205.05363`, 2022) proved an upper bound of
  `19 / 18`. Closing or narrowing `[44 / 43, 19 / 18]` likewise remains open.

This module registers both frontier questions (`ThreeAgentAdditiveGoodsMMSBeyond11Div12` and
`ThreeAgentAdditiveChoresMMSBelow19Div18`) and proves exact bidirectional equivalences (`↔`)
between universal `α`-MMS / `β`-MMS existence over arbitrary finite item sets and:
1. identical-order preference (IDO) instances on `Fin m` (`threeAgentAdditiveGoodsMMS_iff_ordered`,
   `threeAgentAdditiveChoresMMS_iff_ordered`), and
2. solvability of the compact 81-variable symmetry-broken `3 × 3 × 3` unit-slice polytopes
   `IsHardSliceTensor27Goods α` and `IsHardSliceTensor27Chores β` on `Atom27`
   (`threeAgentAdditiveGoodsMMS_iff_hardSliceTensor27`,
   `threeAgentAdditiveChoresMMS_iff_hardSliceTensor27`).
-/

set_option autoImplicit false

namespace TruthMines.ThreeAgentMMS

/-- Universal existence of `α`-maximin-share (`α`-MMS) allocations for three agents with
nonnegative additive valuations over every finite set of indivisible goods `M`. -/
def ThreeAgentAdditiveGoodsMMS (α : ℝ) : Prop :=
  ∀ (M : Type) [Fintype M] [DecidableEq M] (v : Fin 3 → M → ℝ),
    (∀ (i : Fin 3) (e : M), 0 ≤ v i e) →
    ∃ A : Fin 3 → Finset M, IsAlphaMMSGoods α v A

/-- Universal existence of `β`-minimax-share (`β`-MMS) allocations for three agents with
nonnegative additive costs over every finite set of indivisible chores `M`. -/
def ThreeAgentAdditiveChoresMMS (β : ℝ) : Prop :=
  ∀ (M : Type) [Fintype M] [DecidableEq M] (c : Fin 3 → M → ℝ),
    (∀ (i : Fin 3) (e : M), 0 ≤ c i e) →
    ∃ A : Fin 3 → Finset M, IsBetaMMSChores β c A

/-- **Exact IDO Equivalence (Goods)**: universal 3-agent `α`-MMS existence holds over all finite
item sets `M` if and only if it holds over all ordered (identical-order preference) instances on
`Fin m` for every `m : ℕ`. -/
theorem threeAgentAdditiveGoodsMMS_iff_ordered (α : ℝ) :
    ThreeAgentAdditiveGoodsMMS α ↔
      ∀ (m : ℕ) (vOrd : Fin 3 → Fin m → ℝ), IsOrderedInstance vOrd →
        ∃ R : Fin 3 → Finset (Fin m), IsAlphaMMSGoods α vOrd R := by
  constructor
  · intro hAll m vOrd hOrd
    exact hAll (Fin m) vOrd hOrd.1
  · intro hOrd M _ _ v hv
    exact exists_alphaMMSGoods_of_ordered (rfl : Fintype.card M = Fintype.card M) v hv
      (hOrd (Fintype.card M))

/-- **Exact IDO Equivalence (Chores)**: universal 3-agent `β`-MMS existence holds over all finite
chore sets `M` if and only if it holds over all ordered (identical-order preference) instances on
`Fin m` for every `m : ℕ`. -/
theorem threeAgentAdditiveChoresMMS_iff_ordered (β : ℝ) :
    ThreeAgentAdditiveChoresMMS β ↔
      ∀ (m : ℕ) (cOrd : Fin 3 → Fin m → ℝ), IsOrderedInstance cOrd →
        ∃ R : Fin 3 → Finset (Fin m), IsBetaMMSChores β cOrd R := by
  constructor
  · intro hAll m cOrd hOrd
    exact hAll (Fin m) cOrd hOrd.1
  · intro hOrd M _ _ c hc
    exact exists_betaMMSChores_of_ordered (rfl : Fintype.card M = Fintype.card M) c hc
      (hOrd (Fintype.card M))

/-- **Exact 27-Atom Polytope Equivalence (Goods)**: for `α ≤ 1`, universal 3-agent additive
`α`-MMS existence over *all* finite item sets `M` holds if and only if every 81-variable tensor
`w` in the compact symmetry-broken polytope `IsHardSliceTensor27Goods α` on `Atom27` admits a
3-partition giving all three agents bundle value `≥ α`. -/
theorem threeAgentAdditiveGoodsMMS_iff_hardSliceTensor27 {α : ℝ} (hα1 : α ≤ 1) :
    ThreeAgentAdditiveGoodsMMS α ↔
      ∀ w : Fin 3 → Atom27 → ℝ, IsHardSliceTensor27Goods α w →
        ∃ Q : Fin 3 → Finset Atom27,
          IsPartition 3 Q ∧ ∀ i : Fin 3, α ≤ bundleVal (w i) (Q i) := by
  constructor
  · intro hAll w hw
    rcases hAll Atom27 w hw.1.1 with ⟨Q, hQ_part, hQ_val⟩
    refine ⟨Q, hQ_part, fun i => ?_⟩
    have hi := hQ_val i
    rw [hw.1.maximinShare_eq_one i, mul_one] at hi
    exact hi
  · intro hHard M _ _ v hv
    exact exists_alphaMMSGoods_of_hardSliceTensor27 hα1 hHard v hv

/-- **Exact 27-Atom Polytope Equivalence (Chores)**: for `1 ≤ β`, universal 3-agent additive
`β`-MMS existence over *all* finite chore sets `M` holds if and only if every 81-variable tensor
`w` in the compact symmetry-broken polytope `IsHardSliceTensor27Chores β` on `Atom27` admits a
3-partition giving all three agents bundle cost `≤ β`. -/
theorem threeAgentAdditiveChoresMMS_iff_hardSliceTensor27 {β : ℝ} (hβ1 : 1 ≤ β) :
    ThreeAgentAdditiveChoresMMS β ↔
      ∀ w : Fin 3 → Atom27 → ℝ, IsHardSliceTensor27Chores β w →
        ∃ Q : Fin 3 → Finset Atom27,
          IsPartition 3 Q ∧ ∀ i : Fin 3, bundleVal (w i) (Q i) ≤ β := by
  constructor
  · intro hAll w hw
    rcases hAll Atom27 w hw.1.1 with ⟨Q, hQ_part, hQ_val⟩
    refine ⟨Q, hQ_part, fun i => ?_⟩
    have hi := hQ_val i
    rw [hw.1.minimaxShare_eq_one i, mul_one] at hi
    exact hi
  · intro hHard M _ _ c hc
    exact exists_betaMMSChores_of_hardSliceTensor27 hβ1 hHard c hc

/-- **Open Question (3-Agent Additive Goods MMS Beyond `11 / 12`)**:
Does there exist an approximation factor `α > 11 / 12` such that every 3-agent additive goods
instance admits an `α`-maximin-share allocation, strictly improving the `11 / 12` guarantee of
Feige and Norkin (`arXiv:2205.05363`, 2022) toward the `39 / 40` upper bound of Feige, Sapir, and
Tauber (WINE 2021)? -/
@[open_question, search_keys "2205.05363" "Feige Norkin" "maximin share" "three agents" "11/12"
  "39/40"]
def ThreeAgentAdditiveGoodsMMSBeyond11Div12 : Prop :=
  ∃ α : ℝ, (11 : ℝ) / 12 < α ∧ ThreeAgentAdditiveGoodsMMS α

/-- **Open Question (3-Agent Additive Chores MMS Below `19 / 18`)**:
Does there exist an approximation factor `β < 19 / 18` such that every 3-agent additive chores
instance admits a `β`-minimax-share allocation, strictly improving the `19 / 18` guarantee of
Feige and Norkin (`arXiv:2205.05363`, 2022) toward the `44 / 43` lower bound of Feige, Sapir, and
Tauber (WINE 2021)? -/
@[open_question, search_keys "2205.05363" "Feige Norkin" "minimax share" "chores" "three agents"
  "19/18" "44/43"]
def ThreeAgentAdditiveChoresMMSBelow19Div18 : Prop :=
  ∃ β : ℝ, β < (19 : ℝ) / 18 ∧ ThreeAgentAdditiveChoresMMS β

end TruthMines.ThreeAgentMMS
