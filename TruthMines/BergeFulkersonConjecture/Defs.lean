import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TruthMines.TutteFiveFlowConjecture.CubicCutParity
import TruthMines.TutteFiveFlowConjecture.Defs
import TruthMines.TutteFiveFlowConjecture.PetersenTwoFactor
import TruthMines.TutteFiveFlowConjecture.SnarkStrictDefs

/-!
# The Berge–Fulkerson Conjecture: Core Definitions and Cut-Parity Identities

Core definitions for the **Berge–Fulkerson Conjecture** (D. R. Fulkerson, *Blocking and
anti-blocking pairs of polyhedra*, *Math. Programming* **1** (1971), 168–194; P. D. Seymour,
*On multi-colourings of cubic graphs, and conjectures of Fulkerson and Tutte*, *Proc. London Math.
Soc.* (3) **38** (1979), 423–450): every finite bridgeless loopless cubic multigraph `G` admits six
`1`-factors (perfect matchings, with repetition permitted) covering every edge of `G` twice.

Built directly on `OrientedGraph`, `IsBridgeless`, `IsLooplessCubic`, `IsOneFactor`, `IsTwoFactor`,
`cutEdges`, and `internalEdges` from `TruthMines.TutteFiveFlowConjecture`.
-/

set_option autoImplicit false

namespace TruthMines.BergeFulkersonConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors
open TruthMines.TutteFiveFlowConjecture

/-! ### Target Predicate and Intermediate Packing Spaces -/

/-- A finite oriented multigraph `G` admits a **Berge–Fulkerson `6`-cover** (`6`-list of
`1`-factors covering every edge of `G` exactly twice). -/
def HasBergeFulkersonCover {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) : Prop :=
  ∃ M : Fin 6 → Finset E,
    (∀ i : Fin 6, IsOneFactor G (M i)) ∧
    (∀ e : E, ((Finset.univ : Finset (Fin 6)).filter (fun i => e ∈ M i)).card = 2)

/-- Multiplicity of edge `e` in the `4`-regular pair-complement `ℋ(M₀, M₁) = 2E(G) - M₀ - M₁`. -/
def pairComplementMult {E : Type} [DecidableEq E]
    (M₀ M₁ : Finset E) (e : E) : ℕ :=
  2 - (if e ∈ M₀ then 1 else 0) - (if e ∈ M₁ then 1 else 0)

/-- Stage-1 clean pair space `𝒱(G)`: two `1`-factors `M₀, M₁` of `G` whose `4`-regular
pair-complement `ℋ(M₀, M₁) = 2E(G) - M₀ - M₁` is `4`-edge-connected. -/
def IsFourECPair {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (M₀ M₁ : Finset E) : Prop :=
  IsOneFactor G M₀ ∧ IsOneFactor G M₁ ∧
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
    4 ≤ ∑ e ∈ cutEdges G S, pairComplementMult M₀ M₁ e

/-- Fan–Raspaud triple space `ℱℛ(G)` (G. Fan and A. Raspaud, *Fulkerson's conjecture and circuit
covers*, *J. Combin. Theory Ser. B* **61** (1994), 133–138): three `1`-factors of `G` with empty
common intersection `M₀ ∩ M₁ ∩ M₂ = ∅`. -/
def IsFanRaspaudTriple {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (M₀ M₁ M₂ : Finset E) : Prop :=
  IsOneFactor G M₀ ∧ IsOneFactor G M₁ ∧ IsOneFactor G M₂ ∧ (M₀ ∩ M₁ ∩ M₂) = ∅

/-- Multiplicity of edge `e` in the `3`-regular triple-complement
`𝒢₃(M₀, M₁, M₂) = 2E(G) - (M₀ + M₁ + M₂)`. -/
def tripleComplementMult {E : Type} [DecidableEq E]
    (M₀ M₁ M₂ : Finset E) (e : E) : ℕ :=
  2 - ((if e ∈ M₀ then 1 else 0) + (if e ∈ M₁ then 1 else 0) + (if e ∈ M₂ then 1 else 0))

/-- Stage-2/3 `4`-matching packing space `𝒬₄(G)`: four `1`-factors of `G` covering every edge of
`G` at most twice. -/
def IsFourPacking {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (M : Fin 4 → Finset E) : Prop :=
  (∀ i : Fin 4, IsOneFactor G (M i)) ∧
  (∀ e : E, ((Finset.univ : Finset (Fin 4)).filter (fun i => e ∈ M i)).card ≤ 2)

/-- All-`6`-pairs `4`-edge-connected subspace `𝒬₄^{4EC}(G) ⊆ 𝒬₄(G)`. -/
def IsAllSixFourEC {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (M : Fin 4 → Finset E) : Prop :=
  IsFourPacking G M ∧ ∀ i j : Fin 4, i ≠ j → IsFourECPair G (M i) (M j)

/-! ### Elementary `3`-Edge-Coloring & `6`-Cover Bridge -/

/-- Any `3`-edge-colorable cubic multigraph (partitioned into three pairwise-disjoint `1`-factors
`M₀, M₁, M₂` covering `E`) admits a Berge–Fulkerson `6`-cover by repeating each `1`-factor twice. -/
theorem hasBergeFulkersonCover_of_threeOneFactors
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {M₀ M₁ M₂ : Finset E}
    (h0 : IsOneFactor G M₀) (h1 : IsOneFactor G M₁) (h2 : IsOneFactor G M₂)
    (hpart : ∀ e : E,
      (if e ∈ M₀ then 1 else 0) + (if e ∈ M₁ then 1 else 0) + (if e ∈ M₂ then 1 else 0) = 1) :
    HasBergeFulkersonCover G := by
  let M : Fin 6 → Finset E := ![M₀, M₀, M₁, M₁, M₂, M₂]
  refine ⟨M, ?_, ?_⟩
  · intro i
    fin_cases i <;> simpa [M]
  · intro e
    have hp := hpart e
    have hcard :
        ((Finset.univ : Finset (Fin 6)).filter (fun i => e ∈ M i)).card =
          ∑ i : Fin 6, (if e ∈ M i then 1 else 0) := by
      rw [Finset.sum_boole, Nat.cast_id]
    rw [hcard, Fin.sum_univ_six]
    dsimp [M]
    by_cases he0 : e ∈ M₀ <;> by_cases he1 : e ∈ M₁ <;> by_cases he2 : e ∈ M₂ <;>
      simp_all

/-! ### `1`-Factor Handshaking Cut-Parity and Pair-Complement Eulerian Identities -/

/-- **`1`-Factor Handshaking Formula on Vertex Subsets**:
for every `1`-factor `M` of a loopless oriented multigraph `G` and every `S ⊆ V`,
`S.card = 2 * (internalEdges G S ∩ M).card + (cutEdges G S ∩ M).card`. -/
theorem card_eq_two_mul_internal_inter_add_cut_inter_of_isOneFactor
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {M : Finset E} (hM : IsOneFactor G M) (S : Finset V) :
    S.card = 2 * (internalEdges G S ∩ M).card + (cutEdges G S ∩ M).card := by
  have hsum : ∑ v ∈ S, (incidentEdges G v ∩ M).card = S.card := by
    have hconst : ∀ v ∈ S, (incidentEdges G v ∩ M).card = 1 := fun v _ => hM v
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_one]
  have hinc_split :
      ∀ v : V,
        (incidentEdges G v ∩ M).card =
          (Finset.univ.filter (fun e : E => G.src e = v ∧ e ∈ M)).card +
          (Finset.univ.filter (fun e : E => G.dst e = v ∧ e ∈ M)).card := by
    intro v
    have heq :
        incidentEdges G v ∩ M =
          Finset.univ.filter (fun e : E => G.src e = v ∧ e ∈ M) ∪
          Finset.univ.filter (fun e : E => G.dst e = v ∧ e ∈ M) := by
      ext e
      simp only [incidentEdges, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      tauto
    have hdisj :
        Disjoint (Finset.univ.filter (fun e : E => G.src e = v ∧ e ∈ M))
          (Finset.univ.filter (fun e : E => G.dst e = v ∧ e ∈ M)) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hloop e (h1.2.1.trans h2.2.1.symm)
    rw [heq, Finset.card_union_of_disjoint hdisj]
  have hdouble :
      (∑ v ∈ S, (incidentEdges G v ∩ M).card : ℤ) =
        2 * ((internalEdges G S ∩ M).card : ℤ) + ((cutEdges G S ∩ M).card : ℤ) := by
    have h1 :
        (∑ v ∈ S, (incidentEdges G v ∩ M).card : ℤ) =
          (∑ v ∈ S, ∑ e ∈ Finset.univ.filter (fun e : E => G.src e = v),
              (if e ∈ M then (1 : ℤ) else 0)) +
          (∑ v ∈ S, ∑ e ∈ Finset.univ.filter (fun e : E => G.dst e = v),
              (if e ∈ M then (1 : ℤ) else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hinc_split v]
      have hs :
          ((Finset.univ.filter (fun e : E => G.src e = v ∧ e ∈ M)).card : ℤ) =
            ∑ e ∈ Finset.univ.filter (fun e : E => G.src e = v),
              (if e ∈ M then (1 : ℤ) else 0) := by
        rw [← Finset.sum_filter]
        have hf :
            (Finset.univ.filter (fun e : E => G.src e = v)).filter (fun x => x ∈ M) =
              Finset.univ.filter (fun e : E => G.src e = v ∧ e ∈ M) := by
          ext e; simp
        rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hd :
          ((Finset.univ.filter (fun e : E => G.dst e = v ∧ e ∈ M)).card : ℤ) =
            ∑ e ∈ Finset.univ.filter (fun e : E => G.dst e = v),
              (if e ∈ M then (1 : ℤ) else 0) := by
        rw [← Finset.sum_filter]
        have hf :
            (Finset.univ.filter (fun e : E => G.dst e = v)).filter (fun x => x ∈ M) =
              Finset.univ.filter (fun e : E => G.dst e = v ∧ e ∈ M) := by
          ext e; simp
        rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one]
      push_cast
      linarith
    rw [h1, sum_endpoint_in_set_eq S G.src (fun e => if e ∈ M then (1 : ℤ) else 0),
      sum_endpoint_in_set_eq S G.dst (fun e => if e ∈ M then (1 : ℤ) else 0),
      ← Finset.sum_add_distrib]
    have hrhs :
        2 * ((internalEdges G S ∩ M).card : ℤ) + ((cutEdges G S ∩ M).card : ℤ) =
          ∑ e : E,
            ((if e ∈ internalEdges G S ∩ M then (2 : ℤ) else 0) +
             (if e ∈ cutEdges G S ∩ M then (1 : ℤ) else 0)) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      have hi : Finset.univ.filter (fun x => x ∈ internalEdges G S ∩ M) = internalEdges G S ∩ M := by
        ext e; simp
      have hc : Finset.univ.filter (fun x => x ∈ cutEdges G S ∩ M) = cutEdges G S ∩ M := by
        ext e; simp
      rw [hi, hc]
      simp [mul_comm]
    rw [hrhs]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hm : e ∈ M <;> by_cases hs : G.src e ∈ S <;> by_cases hd : G.dst e ∈ S <;>
      simp [internalEdges, cutEdges, outCutEdges, inCutEdges, hm, hs, hd]
  have hsumZ : (∑ v ∈ S, (incidentEdges G v ∩ M).card : ℤ) = (S.card : ℤ) := by
    exact_mod_cast hsum
  have hnat : (S.card : ℤ) =
      2 * ((internalEdges G S ∩ M).card : ℤ) + ((cutEdges G S ∩ M).card : ℤ) := by
    linarith
  exact_mod_cast hnat

/-- Every `1`-factor `M` of a loopless graph `G` crosses every cut `S` with the same parity as
`S.card`. -/
theorem odd_cutEdges_inter_iff_odd_card_of_isOneFactor
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {M : Finset E} (hM : IsOneFactor G M) (S : Finset V) :
    Odd (cutEdges G S ∩ M).card ↔ Odd S.card := by
  have h := card_eq_two_mul_internal_inter_add_cut_inter_of_isOneFactor hloop hM S
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨(internalEdges G S ∩ M).card + k, ?_⟩
    omega
  · rintro ⟨k, hk⟩
    by_contra hnot
    rcases Nat.not_odd_iff_even.mp hnot with ⟨m, hm⟩
    omega

/-- Exact cut-boundary identity for `ℋ(M₀, M₁) = 2E(G) - M₀ - M₁`:
`∑_{e ∈ ∂_G(S)} pairComplementMult M₀ M₁ e = 2|∂_G(S)| - |∂_G(S) ∩ M₀| - |∂_G(S) ∩ M₁|`. -/
theorem sum_pairComplementMult_cutEdges_eq
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (M₀ M₁ : Finset E) (S : Finset V) :
    (∑ e ∈ cutEdges G S, pairComplementMult M₀ M₁ e) +
      (cutEdges G S ∩ M₀).card + (cutEdges G S ∩ M₁).card =
      2 * (cutEdges G S).card := by
  have h0 :
      (cutEdges G S ∩ M₀).card = ∑ e ∈ cutEdges G S, (if e ∈ M₀ then 1 else 0) := by
    rw [← Finset.sum_filter]
    have hf : (cutEdges G S).filter (fun e => e ∈ M₀) = cutEdges G S ∩ M₀ := by
      ext e; simp
    rw [hf, Finset.sum_const, smul_eq_mul, mul_one]
  have h1 :
      (cutEdges G S ∩ M₁).card = ∑ e ∈ cutEdges G S, (if e ∈ M₁ then 1 else 0) := by
    rw [← Finset.sum_filter]
    have hf : (cutEdges G S).filter (fun e => e ∈ M₁) = cutEdges G S ∩ M₁ := by
      ext e; simp
    rw [hf, Finset.sum_const, smul_eq_mul, mul_one]
  have h2 :
      2 * (cutEdges G S).card = ∑ _e ∈ cutEdges G S, 2 := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h0, h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold pairComplementMult
  by_cases hm0 : e ∈ M₀ <;> by_cases hm1 : e ∈ M₁ <;> simp [hm0, hm1]

/-- Eulerian even-cut identity: for any two `1`-factors `M₀, M₁` of a loopless graph `G` and any
vertex subset `S ⊆ V`, the `ℋ(M₀, M₁)`-cut size `∑_{e ∈ ∂_G(S)} pairComplementMult M₀ M₁ e` is
even. -/
theorem even_sum_pairComplementMult_cutEdges
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {M₀ M₁ : Finset E} (hM0 : IsOneFactor G M₀) (hM1 : IsOneFactor G M₁) (S : Finset V) :
    Even (∑ e ∈ cutEdges G S, pairComplementMult M₀ M₁ e) := by
  have hcut := sum_pairComplementMult_cutEdges_eq G M₀ M₁ S
  have hp0 := card_eq_two_mul_internal_inter_add_cut_inter_of_isOneFactor hloop hM0 S
  have hp1 := card_eq_two_mul_internal_inter_add_cut_inter_of_isOneFactor hloop hM1 S
  refine ⟨(cutEdges G S).card + (internalEdges G S ∩ M₀).card +
      (internalEdges G S ∩ M₁).card - S.card, ?_⟩
  omega

end TruthMines.BergeFulkersonConjecture
