module

public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import TruthMines.ReedLocalSparsity.Defs

/-!
# Critical-Graph Local Sparsity and King's Maximum-Clique Transversal Theorem

First-principles formalization of the two structural graph-coloring pillars connecting local
`σ`-sparsity coloring to Reed's `ω, Δ, χ` Conjecture:

1. **Delcourt–Postle Critical-Graph Local Sparsity Theorem** (`delcourt_postle_critical_sparsity`,
   after Delcourt–Postle, *Electronic Notes in Discrete Mathematics* 61:343–349, 2017, and
   Kelly–Postle, `arXiv:1911.02672`, Section 5):
   - `delcourt_postle_list_coloring`: strengthened Erdős–Rubin–Taylor list-coloring lemma for a
     graph `G[A]` with a complement matching `M`, proved via Hall's Marriage Theorem
     (`Finset.all_card_le_biUnion_card_iff_exists_injective`).
   - `critical_induce_orderedNonEdges_ge`: for any `k`-color-critical graph `G` (`¬ G.Colorable k`
     and every proper induced subgraph is `k`-colorable, with `s := G.maxDegree + 1 - k`), any
     subset `A : Finset V`, and any complement matching `M` inside `A` of size `m`, `A` contains at
     least `2 * ((m - s) * (A.card - m - s))` ordered non-adjacent pairs.
   - `delcourt_postle_critical_sparsity`: combining a maximal complement matching inside each open
     neighborhood `N_G(v)` (`2 * m ≥ d_G(v) + 1 - ω(G)`) with the concave degree-deficit identity
     proves that every `k`-color-critical graph with `k ≥ (1 - ε)(Δ(G) + 1)` and
     `ω(G) ≤ (1 - α)(Δ(G) + 1)` (`2 * ε ≤ α ≤ 1`, `Δ(G) ≥ 2`) satisfies
     `IsLocallySparse G (criticalSparsity α ε - 6 / (G.maxDegree : ℝ))`.

2. **King's Maximum-Clique Transversal Theorem** (`exists_indepSet_hitting_maxCliques` and
   `exists_peeling_indepSet_of_large_cliqueNum`, after King, *Bull. London Math. Soc.* 43:579–583,
   2011, and King–Reed, `arXiv:1211.1410`, Appendix A.2).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ReedLocalSparsity

open Finset

/-! ## Complement Matchings on Vertex Subsets and `K_n - M` List Coloring -/

section DelcourtPostleKnMinusM

/-- A subset `A : Finset V` of `G` is `L`-list-colorable if each `u ∈ A` can be assigned a color
`f u hu ∈ L u` so that adjacent vertices in `A` receive distinct colors. -/
def IsListColorableOn {V α : Type*} (G : SimpleGraph V) (A : Finset V) (L : V → Finset α) : Prop :=
  ∃ f : ∀ u ∈ A, α,
    (∀ u (hu : u ∈ A), f u hu ∈ L u) ∧
    (∀ u (hu : u ∈ A) v (hv : v ∈ A), G.Adj u v → f u hu ≠ f v hv)

/-- A matching of non-edges of `G` inside a vertex subset `A : Finset V`, represented as a finite
set of ordered pairs `(a, b)` of distinct non-adjacent vertices in `A` whose `2 * pairs.card`
endpoints are all pairwise distinct. -/
structure ComplMatchingOn {V : Type*} (G : SimpleGraph V) (A : Finset V) where
  pairs : Finset (V × V)
  fst_mem : ∀ p ∈ pairs, p.1 ∈ A
  snd_mem : ∀ p ∈ pairs, p.2 ∈ A
  ne_endpoints : ∀ p ∈ pairs, p.1 ≠ p.2
  nonadj : ∀ p ∈ pairs, ¬ G.Adj p.1 p.2
  disjoint_pairs : ∀ p ∈ pairs, ∀ q ∈ pairs, p ≠ q →
    p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

/-- The set of matched vertices covered by `M : ComplMatchingOn G A`. -/
def ComplMatchingOn.verts {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A : Finset V}
    (M : ComplMatchingOn G A) : Finset V :=
  M.pairs.image Prod.fst ∪ M.pairs.image Prod.snd

lemma ComplMatchingOn.verts_subset {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A : Finset V}
    (M : ComplMatchingOn G A) : M.verts ⊆ A := by
  intro x hx
  rcases Finset.mem_union.mp hx with h1 | h2
  · rcases Finset.mem_image.mp h1 with ⟨p, hp, rfl⟩
    exact M.fst_mem p hp
  · rcases Finset.mem_image.mp h2 with ⟨p, hp, rfl⟩
    exact M.snd_mem p hp

lemma ComplMatchingOn.fst_mem_verts {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A : Finset V}
    (M : ComplMatchingOn G A) {p : V × V} (hp : p ∈ M.pairs) : p.1 ∈ M.verts :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)

lemma ComplMatchingOn.snd_mem_verts {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A : Finset V}
    (M : ComplMatchingOn G A) {p : V × V} (hp : p ∈ M.pairs) : p.2 ∈ M.verts :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)

lemma ComplMatchingOn.mem_verts_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A : Finset V}
    (M : ComplMatchingOn G A) {x : V} :
    x ∈ M.verts ↔ ∃ p ∈ M.pairs, x = p.1 ∨ x = p.2 := by
  unfold ComplMatchingOn.verts
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨p, hp, Or.inl rfl⟩
    · exact ⟨p, hp, Or.inr rfl⟩
  · rintro ⟨p, hp, rfl | rfl⟩
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr ⟨p, hp, rfl⟩

lemma ComplMatchingOn.card_verts {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A : Finset V}
    (M : ComplMatchingOn G A) : M.verts.card = 2 * M.pairs.card := by
  unfold ComplMatchingOn.verts
  have hdisj : Disjoint (M.pairs.image Prod.fst) (M.pairs.image Prod.snd) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨q, hq, heq⟩
    by_cases hpq : p = q
    · subst hpq; exact M.ne_endpoints p hp heq.symm
    · exact (M.disjoint_pairs p hp q hq hpq).2.1 heq.symm
  have hinj1 : Set.InjOn Prod.fst (M.pairs : Set (V × V)) := by
    intro p hp q hq heq
    by_contra hpq
    exact (M.disjoint_pairs p hp q hq hpq).1 heq
  have hinj2 : Set.InjOn Prod.snd (M.pairs : Set (V × V)) := by
    intro p hp q hq heq
    by_contra hpq
    exact (M.disjoint_pairs p hp q hq hpq).2.2.2 heq
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj1,
    Finset.card_image_of_injOn hinj2]
  ring

lemma ComplMatchingOn.two_mul_card_le {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A : Finset V}
    (M : ComplMatchingOn G A) : 2 * M.pairs.card ≤ A.card := by
  rw [← M.card_verts]
  exact Finset.card_le_card M.verts_subset

/-- Removing one matched pair `p₀ ∈ M.pairs` while shrinking `A` to `A' ⊆ A` containing all other
pairs. -/
def ComplMatchingOn.erasePair {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A : Finset V}
    (M : ComplMatchingOn G A) (p₀ : V × V)
    (A' : Finset V) (hA' : ∀ q ∈ M.pairs.erase p₀, q.1 ∈ A' ∧ q.2 ∈ A') :
    ComplMatchingOn G A' where
  pairs := M.pairs.erase p₀
  fst_mem := fun q hq => (hA' q hq).1
  snd_mem := fun q hq => (hA' q hq).2
  ne_endpoints := fun q hq => M.ne_endpoints q (Finset.mem_of_mem_erase hq)
  nonadj := fun q hq => M.nonadj q (Finset.mem_of_mem_erase hq)
  disjoint_pairs := fun p hp q hq hpq =>
    M.disjoint_pairs p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq) hpq

/-- Keeping all pairs of `M` when deleting an unmatched vertex `u ∉ M.verts` from `A`. -/
def ComplMatchingOn.eraseUnmatched {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A : Finset V}
    (M : ComplMatchingOn G A) {u : V} (hu : u ∉ M.verts) :
    ComplMatchingOn G (A.erase u) where
  pairs := M.pairs
  fst_mem := fun p hp => Finset.mem_erase.mpr
    ⟨fun h => hu (h ▸ M.fst_mem_verts hp), M.fst_mem p hp⟩
  snd_mem := fun p hp => Finset.mem_erase.mpr
    ⟨fun h => hu (h ▸ M.snd_mem_verts hp), M.snd_mem p hp⟩
  ne_endpoints := M.ne_endpoints
  nonadj := M.nonadj
  disjoint_pairs := M.disjoint_pairs

/-- Restricting a complement matching to a sub-family of pairs `P₀ ⊆ M.pairs`. -/
def ComplMatchingOn.restrictPairs {V : Type*} {G : SimpleGraph V} {A : Finset V}
    (M : ComplMatchingOn G A) (P₀ : Finset (V × V)) (hP₀ : P₀ ⊆ M.pairs) :
    ComplMatchingOn G A where
  pairs := P₀
  fst_mem := fun p hp => M.fst_mem p (hP₀ hp)
  snd_mem := fun p hp => M.snd_mem p (hP₀ hp)
  ne_endpoints := fun p hp => M.ne_endpoints p (hP₀ hp)
  nonadj := fun p hp => M.nonadj p (hP₀ hp)
  disjoint_pairs := fun p hp q hq hpq => M.disjoint_pairs p (hP₀ hp) q (hP₀ hq) hpq

/-- Every subset `A : Finset V` admits a maximal complement matching `M` whose uncovered vertices
`A \ M.verts` form a clique in `G`. -/
lemma exists_maximal_complMatchingOn {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    ∃ M : ComplMatchingOn G A, G.IsClique ((A \ M.verts : Finset V) : Set V) := by
  suffices h : ∀ fuel : ℕ, ∀ M : ComplMatchingOn G A,
      A.card - 2 * M.pairs.card ≤ fuel →
      ∃ M' : ComplMatchingOn G A, G.IsClique ((A \ M'.verts : Finset V) : Set V) by
    exact h A.card
      ⟨∅, by simp, by simp, by simp, by simp, by simp⟩
      (Nat.sub_le _ _)
  intro fuel
  induction fuel with
  | zero =>
      intro M h0
      have hcard : (A \ M.verts).card = 0 := by
        rw [Finset.card_sdiff_of_subset M.verts_subset, M.card_verts]
        omega
      have hemp : A \ M.verts = ∅ := Finset.card_eq_zero.mp hcard
      refine ⟨M, ?_⟩
      rw [hemp]; simp
  | succ fuel ih =>
      intro M hle
      open Classical in
      by_cases hcl : G.IsClique ((A \ M.verts : Finset V) : Set V)
      · exact ⟨M, hcl⟩
      · have hnot_pw : ¬ ((A \ M.verts : Finset V) : Set V).Pairwise G.Adj := hcl
        simp only [Set.Pairwise, Finset.mem_coe, not_forall] at hnot_pw
        rcases hnot_pw with ⟨a, ha, b, hb, hab_ne, hnot_adj⟩
        rcases Finset.mem_sdiff.mp ha with ⟨haA, haM⟩
        rcases Finset.mem_sdiff.mp hb with ⟨hbA, hbM⟩
        let M₁ : ComplMatchingOn G A :=
          { pairs := insert (a, b) M.pairs
            fst_mem := fun p hp => by
              rcases Finset.mem_insert.mp hp with rfl | hp'
              · exact haA
              · exact M.fst_mem p hp'
            snd_mem := fun p hp => by
              rcases Finset.mem_insert.mp hp with rfl | hp'
              · exact hbA
              · exact M.snd_mem p hp'
            ne_endpoints := fun p hp => by
              rcases Finset.mem_insert.mp hp with rfl | hp'
              · exact hab_ne
              · exact M.ne_endpoints p hp'
            nonadj := fun p hp => by
              rcases Finset.mem_insert.mp hp with rfl | hp'
              · exact hnot_adj
              · exact M.nonadj p hp'
            disjoint_pairs := fun p hp q hq hpq => by
              rcases Finset.mem_insert.mp hp with rfl | hp' <;>
                rcases Finset.mem_insert.mp hq with rfl | hq'
              · exact (hpq rfl).elim
              · dsimp only
                refine ⟨fun h => haM (by rw [h]; exact M.fst_mem_verts hq'),
                  fun h => haM (by rw [h]; exact M.snd_mem_verts hq'),
                  fun h => hbM (by rw [h]; exact M.fst_mem_verts hq'),
                  fun h => hbM (by rw [h]; exact M.snd_mem_verts hq')⟩
              · dsimp only
                refine ⟨fun h => haM (by rw [← h]; exact M.fst_mem_verts hp'),
                  fun h => hbM (by rw [← h]; exact M.fst_mem_verts hp'),
                  fun h => haM (by rw [← h]; exact M.snd_mem_verts hp'),
                  fun h => hbM (by rw [← h]; exact M.snd_mem_verts hp')⟩
              · exact M.disjoint_pairs p hp' q hq' hpq }
        have hnot_mem : (a, b) ∉ M.pairs := fun hmem => haM (M.fst_mem_verts hmem)
        have hcard_M₁ : M₁.pairs.card = M.pairs.card + 1 := Finset.card_insert_of_notMem hnot_mem
        have h2le : 2 * M₁.pairs.card ≤ A.card := M₁.two_mul_card_le
        exact ih M₁ (by omega)

/-- If `X ⊆ A` contains at most one endpoint from every pair `p ∈ M.pairs`, then
`(X ∩ M.verts).card ≤ M.pairs.card`. -/
private lemma card_inter_verts_le_of_no_pair {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {A : Finset V} (M : ComplMatchingOn G A) (X : Finset V)
    (hno : ∀ p ∈ M.pairs, ¬ (p.1 ∈ X ∧ p.2 ∈ X)) :
    (X ∩ M.verts).card ≤ M.pairs.card := by
  have hsub : X ∩ M.verts ⊆ M.pairs.biUnion (fun p => ({p.1, p.2} : Finset V) ∩ X) := by
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxX, hxM⟩
    rcases M.mem_verts_iff.mp hxM with ⟨p, hp, rfl | rfl⟩
    · exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_inter.mpr ⟨by simp, hxX⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_inter.mpr ⟨by simp, hxX⟩⟩
  calc
    (X ∩ M.verts).card
        ≤ (M.pairs.biUnion (fun p => ({p.1, p.2} : Finset V) ∩ X)).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ p ∈ M.pairs, (({p.1, p.2} : Finset V) ∩ X).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ M.pairs, 1 := by
          refine Finset.sum_le_sum fun p hp => ?_
          by_cases h1 : p.1 ∈ X
          · have h2 : p.2 ∉ X := fun h2 => hno p hp ⟨h1, h2⟩
            have hsub1 : ({p.1, p.2} : Finset V) ∩ X ⊆ {p.1} := by
              intro z hz
              rcases Finset.mem_inter.mp hz with ⟨hzp, hzX⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hzp ⊢
              rcases hzp with rfl | rfl
              · rfl
              · exact (h2 hzX).elim
            exact le_trans (Finset.card_le_card hsub1) (by simp)
          · have hsub2 : ({p.1, p.2} : Finset V) ∩ X ⊆ {p.2} := by
              intro z hz
              rcases Finset.mem_inter.mp hz with ⟨hzp, hzX⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hzp ⊢
              rcases hzp with rfl | rfl
              · exact (h1 hzX).elim
              · rfl
            exact le_trans (Finset.card_le_card hsub2) (by simp)
    _ = M.pairs.card := by simp

/-- **Delcourt–Postle `K_n - M` List-Coloring Lemma** (Delcourt–Postle 2017; Kelly–Postle,
`arXiv:1911.02672`, Lemma 5.2):
If `M` is a complement matching on `A : Finset V` of size `m := M.pairs.card` (`n := A.card`), and
`L : V → Finset α` satisfies:
1. for every `(a, b) ∈ M.pairs`, `m ≤ (L a).card`, `m ≤ (L b).card`, and
   `n ≤ (L a).card + (L b).card`;
2. for every `v ∈ A \ M.verts`, `n - m ≤ (L v).card`;
then `IsListColorableOn G A L`. -/
theorem delcourt_postle_list_coloring {V α : Type*} [DecidableEq V] [DecidableEq α]
    (G : SimpleGraph V) (A : Finset V) (M : ComplMatchingOn G A) (L : V → Finset α)
    (h_pair : ∀ p ∈ M.pairs,
      M.pairs.card ≤ (L p.1).card ∧
      M.pairs.card ≤ (L p.2).card ∧
      A.card ≤ (L p.1).card + (L p.2).card)
    (h_unmatched : ∀ v ∈ A \ M.verts, A.card - M.pairs.card ≤ (L v).card) :
    IsListColorableOn G A L := by
  suffices h_ind : ∀ n : ℕ, ∀ (A : Finset V) (M : ComplMatchingOn G A) (L : V → Finset α),
      A.card = n →
      (∀ p ∈ M.pairs,
        M.pairs.card ≤ (L p.1).card ∧
        M.pairs.card ≤ (L p.2).card ∧
        A.card ≤ (L p.1).card + (L p.2).card) →
      (∀ v ∈ A \ M.verts, A.card - M.pairs.card ≤ (L v).card) →
      IsListColorableOn G A L by
    exact h_ind A.card A M L rfl h_pair h_unmatched
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro A M L hAn h_pair h_unmatched
      rcases A.eq_empty_or_nonempty with rfl | hA_ne
      · refine ⟨fun _ h => (Finset.notMem_empty _ h).elim,
          fun _ h => (Finset.notMem_empty _ h).elim,
          fun _ h => (Finset.notMem_empty _ h).elim⟩
      · by_cases h_common : ∃ p ∈ M.pairs, (L p.1 ∩ L p.2).Nonempty
        · rcases h_common with ⟨p₀, hp₀, c, hc_inter⟩
          rcases Finset.mem_inter.mp hc_inter with ⟨hc1, hc2⟩
          have haA : p₀.1 ∈ A := M.fst_mem p₀ hp₀
          have hbA : p₀.2 ∈ A := M.snd_mem p₀ hp₀
          have hab_ne : p₀.1 ≠ p₀.2 := M.ne_endpoints p₀ hp₀
          have hab_nonadj : ¬ G.Adj p₀.1 p₀.2 := M.nonadj p₀ hp₀
          have hb_er : p₀.2 ∈ A.erase p₀.1 := Finset.mem_erase.mpr ⟨hab_ne.symm, hbA⟩
          let A' : Finset V := (A.erase p₀.1).erase p₀.2
          have hA'_card : A'.card = A.card - 2 := by
            dsimp only [A']
            rw [Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem haA]
            omega
          have hm1 : 1 ≤ M.pairs.card := Finset.card_pos.mpr ⟨p₀, hp₀⟩
          have h2le : 2 ≤ A.card := by
            have := M.two_mul_card_le; omega
          have hA'_lt : A'.card < n := by omega
          have hA'_mem : ∀ q ∈ M.pairs.erase p₀, q.1 ∈ A' ∧ q.2 ∈ A' := by
            intro q hq
            rcases Finset.mem_erase.mp hq with ⟨hq_ne, hqM⟩
            have hdisj := M.disjoint_pairs q hqM p₀ hp₀ hq_ne
            refine ⟨Finset.mem_erase.mpr ⟨hdisj.2.1, Finset.mem_erase.mpr ⟨hdisj.1, M.fst_mem q hqM⟩⟩,
              Finset.mem_erase.mpr ⟨hdisj.2.2.2, Finset.mem_erase.mpr ⟨hdisj.2.2.1, M.snd_mem q hqM⟩⟩⟩
          let M' : ComplMatchingOn G A' := M.erasePair p₀ A' hA'_mem
          have hM'_card : M'.pairs.card = M.pairs.card - 1 := Finset.card_erase_of_mem hp₀
          let L' : V → Finset α := fun v => L v \ {c}
          have hL'_card : ∀ v : V, (L v).card - 1 ≤ (L' v).card := by
            intro v
            dsimp only [L']
            have := Finset.card_sdiff_add_card_inter (L v) {c}
            have hinter : (L v ∩ {c}).card ≤ 1 :=
              le_trans (Finset.card_le_card Finset.inter_subset_right) (by simp)
            omega
          have h_pair' : ∀ q ∈ M'.pairs,
              M'.pairs.card ≤ (L' q.1).card ∧
              M'.pairs.card ≤ (L' q.2).card ∧
              A'.card ≤ (L' q.1).card + (L' q.2).card := by
            intro q hq
            have hqM : q ∈ M.pairs := Finset.mem_of_mem_erase hq
            rcases h_pair q hqM with ⟨h1, h2, hsum⟩
            have h1' := hL'_card q.1
            have h2' := hL'_card q.2
            refine ⟨by omega, by omega, by omega⟩
          have h_unmatched' : ∀ v ∈ A' \ M'.verts, A'.card - M'.pairs.card ≤ (L' v).card := by
            intro v hv
            rcases Finset.mem_sdiff.mp hv with ⟨hvA', hvM'⟩
            have hv_ne_b : v ≠ p₀.2 := (Finset.mem_erase.mp hvA').1
            have hv_ne_a : v ≠ p₀.1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hvA')).1
            have hvA : v ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hvA')
            have hvM : v ∉ M.verts := by
              intro hmem
              rcases M.mem_verts_iff.mp hmem with ⟨q, hq, hvq⟩
              by_cases hqp : q = p₀
              · subst hqp
                rcases hvq with hva | hvb
                · exact hv_ne_a hva
                · exact hv_ne_b hvb
              · exact hvM' (M'.mem_verts_iff.mpr ⟨q, Finset.mem_erase.mpr ⟨hqp, hq⟩, hvq⟩)
            have hun := h_unmatched v (Finset.mem_sdiff.mpr ⟨hvA, hvM⟩)
            have hL'v := hL'_card v
            omega
          rcases ih A'.card hA'_lt A' M' L' rfl h_pair' h_unmatched' with ⟨f', hf'_mem, hf'_prop⟩
          have hmem_A' : ∀ w ∈ A, ¬ (w = p₀.1 ∨ w = p₀.2) → w ∈ A' := by
            intro w hw hwp
            push Not at hwp
            exact Finset.mem_erase.mpr ⟨hwp.2, Finset.mem_erase.mpr ⟨hwp.1, hw⟩⟩
          let f : ∀ u ∈ A, α := fun u hu =>
            if hup : u = p₀.1 ∨ u = p₀.2 then c
            else f' u (hmem_A' u hu hup)
          refine ⟨f, ?_, ?_⟩
          · intro u hu
            dsimp only [f]
            by_cases hup : u = p₀.1 ∨ u = p₀.2
            · simp only [hup, ↓reduceDIte]
              rcases hup with rfl | rfl
              · exact hc1
              · exact hc2
            · simp only [hup, ↓reduceDIte]
              exact (Finset.mem_sdiff.mp (hf'_mem u (hmem_A' u hu hup))).1
          · intro u hu v hv hadj
            dsimp only [f]
            by_cases hup : u = p₀.1 ∨ u = p₀.2 <;> by_cases hvp : v = p₀.1 ∨ v = p₀.2
            · exfalso
              rcases hup with rfl | rfl <;> rcases hvp with rfl | rfl
              · exact G.ne_of_adj hadj rfl
              · exact hab_nonadj hadj
              · exact hab_nonadj (G.adj_symm hadj)
              · exact G.ne_of_adj hadj rfl
            · simp only [hup, hvp, ↓reduceDIte]
              have hmem' := hf'_mem v (hmem_A' v hv hvp)
              exact fun heq => (Finset.mem_sdiff.mp hmem').2 (Finset.mem_singleton.mpr heq.symm)
            · simp only [hup, hvp, ↓reduceDIte]
              have hmem' := hf'_mem u (hmem_A' u hu hup)
              exact fun heq => (Finset.mem_sdiff.mp hmem').2 (Finset.mem_singleton.mpr heq)
            · simp only [hup, hvp, ↓reduceDIte]
              exact hf'_prop u (hmem_A' u hu hup) v (hmem_A' v hv hvp) hadj
        · have h_disj : ∀ p ∈ M.pairs, Disjoint (L p.1) (L p.2) := by
            intro p hp
            rw [Finset.disjoint_iff_inter_eq_empty]
            by_contra hne
            exact h_common ⟨p, hp, Finset.nonempty_iff_ne_empty.mpr hne⟩
          have h_hall : ∀ s : Finset {u : V // u ∈ A},
              s.card ≤ (s.biUnion (fun u => L u.1)).card := by
            intro s
            let X : Finset V := s.image Subtype.val
            have hX_card : X.card = s.card :=
              Finset.card_image_of_injective s Subtype.val_injective
            have hX_sub : X ⊆ A := by
              intro x hx
              rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
              exact u.2
            have hbiU : s.biUnion (fun u => L u.1) = X.biUnion L := by
              ext c
              simp only [Finset.mem_biUnion, Finset.mem_image, X]
              constructor
              · rintro ⟨u, hu, hc⟩; exact ⟨u.1, ⟨u, hu, rfl⟩, hc⟩
              · rintro ⟨x, ⟨u, hu, rfl⟩, hc⟩; exact ⟨u, hu, hc⟩
            rw [← hX_card, hbiU]
            rcases X.eq_empty_or_nonempty with hX0 | hX_ne
            · rw [hX0]; simp
            · by_cases h_both : ∃ p ∈ M.pairs, p.1 ∈ X ∧ p.2 ∈ X
              · rcases h_both with ⟨p, hp, h1, h2⟩
                have hsub_u : L p.1 ∪ L p.2 ⊆ X.biUnion L := by
                  intro c hc
                  rcases Finset.mem_union.mp hc with hc1 | hc2
                  · exact Finset.mem_biUnion.mpr ⟨p.1, h1, hc1⟩
                  · exact Finset.mem_biUnion.mpr ⟨p.2, h2, hc2⟩
                calc
                  X.card ≤ A.card := Finset.card_le_card hX_sub
                  _ ≤ (L p.1).card + (L p.2).card := (h_pair p hp).2.2
                  _ = (L p.1 ∪ L p.2).card := (Finset.card_union_of_disjoint (h_disj p hp)).symm
                  _ ≤ (X.biUnion L).card := Finset.card_le_card hsub_u
              · have h_inter_le : (X ∩ M.verts).card ≤ M.pairs.card :=
                  card_inter_verts_le_of_no_pair M X (fun p hp h => h_both ⟨p, hp, h⟩)
                rcases (X \ M.verts).eq_empty_or_nonempty with h_unm_emp | ⟨v, hv⟩
                · have hX_sub_M : X ⊆ M.verts := Finset.sdiff_eq_empty_iff_subset.mp h_unm_emp
                  have hX_le_m : X.card ≤ M.pairs.card := by
                    have : X ∩ M.verts = X := Finset.inter_eq_left.mpr hX_sub_M
                    rwa [this] at h_inter_le
                  rcases hX_ne with ⟨x, hxX⟩
                  rcases M.mem_verts_iff.mp (hX_sub_M hxX) with ⟨p, hp, rfl | rfl⟩
                  · exact le_trans hX_le_m (le_trans (h_pair p hp).1
                      (Finset.card_le_card (Finset.subset_biUnion_of_mem L hxX)))
                  · exact le_trans hX_le_m (le_trans (h_pair p hp).2.1
                      (Finset.card_le_card (Finset.subset_biUnion_of_mem L hxX)))
                · have hv_sdiff_A : v ∈ A \ M.verts :=
                    Finset.mem_sdiff.mpr ⟨hX_sub (Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hv).2⟩
                  have hsdiff_sub : X \ M.verts ⊆ A \ M.verts :=
                    Finset.sdiff_subset_sdiff hX_sub (Finset.Subset.refl _)
                  have hA_sdiff : (A \ M.verts).card = A.card - 2 * M.pairs.card := by
                    rw [Finset.card_sdiff_of_subset M.verts_subset, M.card_verts]
                  have hX_split : X.card = (X \ M.verts).card + (X ∩ M.verts).card :=
                    (Finset.card_sdiff_add_card_inter X M.verts).symm
                  have hX_le_nm : X.card ≤ A.card - M.pairs.card := by
                    have := Finset.card_le_card hsdiff_sub
                    have := M.two_mul_card_le
                    omega
                  exact le_trans hX_le_nm (le_trans (h_unmatched v hv_sdiff_A)
                    (Finset.card_le_card (Finset.subset_biUnion_of_mem L (Finset.mem_sdiff.mp hv).1)))
          rcases (Finset.all_card_le_biUnion_card_iff_exists_injective
            (fun u : {u : V // u ∈ A} => L u.1)).mp h_hall with ⟨g, hg_inj, hg_mem⟩
          refine ⟨fun u hu => g ⟨u, hu⟩, fun u hu => hg_mem ⟨u, hu⟩, ?_⟩
          intro u hu v hv hadj heq
          exact G.ne_of_adj hadj (congrArg Subtype.val (hg_inj heq))

end DelcourtPostleKnMinusM

/-! ## `k`-Critical Graphs and the Delcourt–Postle Critical-Graph Sparsity Theorem -/

section CriticalDensityLemma

/-- A finite simple graph `G` is `k`-color-critical (`aicstrong.tex`, Subsection 3.2: not properly
`k`-colorable, while every proper induced subgraph is properly `k`-colorable). -/
def IsColorCritical {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ¬ G.Colorable k ∧
  ∀ S : Finset V, S ≠ Finset.univ → (G.induce (S : Set V)).Colorable k

/-- Every finite graph `G` satisfying `¬ G.Colorable k` contains an induced subgraph `G[S]` that is
`k`-color-critical. -/
lemma exists_colorCritical_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k : ℕ} (hnot : ¬ G.Colorable k) :
    ∃ S : Finset V, IsColorCritical (G.induce (S : Set V)) k := by
  suffices h : ∀ n : ℕ, ∀ S : Finset V, S.card = n →
      ¬ (G.induce (S : Set V)).Colorable k →
      ∃ T : Finset V, T ⊆ S ∧ IsColorCritical (G.induce (T : Set V)) k by
    have huniv_not : ¬ (G.induce ((Finset.univ : Finset V) : Set V)).Colorable k := by
      intro ⟨c⟩
      exact hnot ⟨SimpleGraph.Coloring.mk (fun v => c ⟨v, Finset.mem_univ v⟩)
        (fun hadj => c.valid hadj)⟩
    rcases h (Finset.univ : Finset V).card Finset.univ rfl huniv_not with ⟨T, _, hcrit⟩
    exact ⟨T, hcrit⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro S hSn hS_not
      open Classical in
      by_cases h_min : ∀ T : Finset V, T ⊂ S → (G.induce (T : Set V)).Colorable k
      · refine ⟨S, Finset.Subset.refl S, hS_not, ?_⟩
        intro U hU_ne
        let T : Finset V := U.image Subtype.val
        have hT_sub : T ⊆ S := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
          exact u.2
        have hT_ssub : T ⊂ S := by
          refine lt_of_le_of_ne hT_sub fun hTS => hU_ne ?_
          apply Finset.eq_univ_of_forall
          intro u
          have huT : u.1 ∈ T := hTS.symm ▸ u.2
          rcases Finset.mem_image.mp huT with ⟨u', hu'U, heq⟩
          rwa [Subtype.ext heq] at hu'U
        rcases h_min T hT_ssub with ⟨cT⟩
        refine ⟨SimpleGraph.Coloring.mk
          (fun w => cT ⟨w.1.1, Finset.mem_image.mpr ⟨w.1, w.2, rfl⟩⟩)
          (fun hadj => cT.valid hadj)⟩
      · push Not at h_min
        rcases h_min with ⟨T, hT_ssub, hT_not⟩
        rcases ih T.card (hSn ▸ Finset.card_lt_card hT_ssub) T rfl hT_not with ⟨T', hT'T, hcrit⟩
        exact ⟨T', le_trans hT'T (le_of_lt hT_ssub), hcrit⟩

/-- Any `k`-color-critical graph `G` satisfies `k ≤ G.maxDegree`. -/
lemma le_maxDegree_of_isColorCritical {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hcrit : IsColorCritical G k) : k ≤ G.maxDegree := by
  by_contra hgt
  have hle : G.maxDegree + 1 ≤ k := by omega
  suffices hgreedy : ∀ (n : ℕ) (S : Finset V), S.card = n →
      (G.induce (S : Set V)).Colorable (G.maxDegree + 1) by
    rcases hgreedy (Finset.univ : Finset V).card Finset.univ rfl with ⟨c⟩
    have hcol : G.Colorable (G.maxDegree + 1) :=
      ⟨SimpleGraph.Coloring.mk (fun v => c ⟨v, Finset.mem_univ v⟩) (fun hadj => c.valid hadj)⟩
    exact hcrit.1 (hcol.mono hle)
  intro n
  induction n with
  | zero =>
      intro S hS0
      have hemp : S = ∅ := Finset.card_eq_zero.mp hS0
      subst hemp
      exact ⟨SimpleGraph.Coloring.mk (fun x => (Finset.notMem_empty x.1 x.2).elim)
        (fun {x} => (Finset.notMem_empty x.1 x.2).elim)⟩
  | succ n ih =>
      intro S hSn
      rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨v₀, hv₀⟩
      rcases ih (S.erase v₀) (by rw [Finset.card_erase_of_mem hv₀]; omega) with ⟨c'⟩
      let used : Finset (Fin (G.maxDegree + 1)) :=
        ((S.erase v₀).attach.filter (fun u => G.Adj v₀ u.1)).image c'
      have hused_lt : used.card < (Finset.univ : Finset (Fin (G.maxDegree + 1))).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        have h1 : used.card ≤ ((S.erase v₀).attach.filter (fun u => G.Adj v₀ u.1)).card :=
          Finset.card_image_le
        have h2 : ((S.erase v₀).attach.filter (fun u => G.Adj v₀ u.1)).card ≤
            (G.neighborFinset v₀).card := by
          refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
          intro u hu
          exact (G.mem_neighborFinset v₀ u.1).mpr (Finset.mem_filter.mp hu).2
        rw [G.card_neighborFinset_eq_degree v₀] at h2
        exact Nat.lt_succ_of_le (le_trans h1 (le_trans h2 (G.degree_le_maxDegree v₀)))
      rcases Finset.exists_mem_notMem_of_card_lt_card hused_lt with ⟨c₀, _, hc₀_not⟩
      refine ⟨SimpleGraph.Coloring.mk
        (fun x => if hxv : x.1 = v₀ then c₀ else c' ⟨x.1, Finset.mem_erase.mpr ⟨hxv, x.2⟩⟩) ?_⟩
      intro x y hadj
      change (if hxv : x.1 = v₀ then c₀ else c' ⟨x.1, Finset.mem_erase.mpr ⟨hxv, x.2⟩⟩) ≠
        (if hyv : y.1 = v₀ then c₀ else c' ⟨y.1, Finset.mem_erase.mpr ⟨hyv, y.2⟩⟩)
      by_cases hx : x.1 = v₀ <;> by_cases hy : y.1 = v₀
      · exfalso; exact G.ne_of_adj hadj (hx.trans hy.symm)
      · simp only [hx, hy, ↓reduceDIte]
        intro heq
        apply hc₀_not
        rw [heq]
        refine Finset.mem_image.mpr ⟨⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩, ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
        change G.Adj v₀ y.1
        rw [← hx]; exact hadj
      · simp only [hx, hy, ↓reduceDIte]
        intro heq
        apply hc₀_not
        rw [← heq]
        refine Finset.mem_image.mpr ⟨⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩, ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
        change G.Adj v₀ x.1
        rw [← hy]; exact G.adj_symm hadj
      · simp only [hx, hy, ↓reduceDIte]
        exact c'.valid hadj

/-- Ordered non-adjacent distinct pairs inside `A : Finset V`. -/
def orderedNonEdges {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : Finset (V × V) :=
  (A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)

/-- Number of non-neighbors of `u` inside `A.erase u`. -/
def nonEdgeDegOn {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (u : V) : ℕ :=
  ((A.erase u).filter (fun y => ¬ G.Adj u y)).card

/-- Number of `G`-neighbors of `u` inside `A.erase u`. -/
def edgeDegOn {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (u : V) : ℕ :=
  ((A.erase u).filter (fun y => G.Adj u y)).card

lemma edgeDegOn_add_nonEdgeDegOn {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V} {u : V} (hu : u ∈ A) :
    edgeDegOn G A u + nonEdgeDegOn G A u = A.card - 1 := by
  unfold edgeDegOn nonEdgeDegOn
  rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hu]

lemma orderedNonEdges_card_erase {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V} {a : V} (ha : a ∈ A) :
    (orderedNonEdges G A).card =
      (orderedNonEdges G (A.erase a)).card + 2 * nonEdgeDegOn G A a := by
  let S₀ := orderedNonEdges G (A.erase a)
  let S₁ := ((A.erase a).filter (fun y => ¬ G.Adj a y)).image (fun y => (a, y))
  let S₂ := ((A.erase a).filter (fun y => ¬ G.Adj a y)).image (fun y => (y, a))
  have hpart : orderedNonEdges G A = S₀ ∪ (S₁ ∪ S₂) := by
    ext ⟨x, y⟩
    simp only [orderedNonEdges, S₀, S₁, S₂, Finset.mem_filter, Finset.mem_product,
      Finset.mem_union, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hxA, hyA⟩, hne, hna⟩
      by_cases hxa : x = a
      · subst hxa
        exact Or.inr (Or.inl ⟨y, ⟨⟨hne.symm, hyA⟩, hna⟩, rfl⟩)
      · by_cases hya : y = a
        · subst hya
          exact Or.inr (Or.inr ⟨x, ⟨⟨hxa, hxA⟩, fun h => hna (G.adj_symm h)⟩, rfl⟩)
        · exact Or.inl ⟨⟨⟨hxa, hxA⟩, ⟨hya, hyA⟩⟩, hne, hna⟩
    · rintro (⟨⟨⟨hxa, hxA⟩, ⟨hya, hyA⟩⟩, hne, hna⟩ | ⟨z, ⟨⟨hza, hzA⟩, hna⟩, heq⟩ | ⟨z, ⟨⟨hza, hzA⟩, hna⟩, heq⟩)
      · exact ⟨⟨hxA, hyA⟩, hne, hna⟩
      · cases heq; exact ⟨⟨ha, hzA⟩, Ne.symm hza, hna⟩
      · cases heq; exact ⟨⟨hzA, ha⟩, hza, fun h => hna (G.adj_symm h)⟩
  have hdisj₁₂ : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨z, _, heq⟩
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).1 (Prod.mk.inj heq).2.symm
  have hdisj₀ : Disjoint S₀ (S₁ ∪ S₂) := by
    rw [Finset.disjoint_left]
    intro p hp0 hp12
    rcases Finset.mem_filter.mp hp0 with ⟨hp_prod, _⟩
    rcases Finset.mem_product.mp hp_prod with ⟨hp1_er, hp2_er⟩
    rcases Finset.mem_union.mp hp12 with hp1 | hp2
    · rcases Finset.mem_image.mp hp1 with ⟨y, _, rfl⟩
      exact (Finset.mem_erase.mp hp1_er).1 rfl
    · rcases Finset.mem_image.mp hp2 with ⟨y, _, rfl⟩
      exact (Finset.mem_erase.mp hp2_er).1 rfl
  have hinj1 : Function.Injective (fun y : V => (a, y)) := fun _ _ h => (Prod.mk.inj h).2
  have hinj2 : Function.Injective (fun y : V => (y, a)) := fun _ _ h => (Prod.mk.inj h).1
  rw [hpart, Finset.card_union_of_disjoint hdisj₀, Finset.card_union_of_disjoint hdisj₁₂,
    Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2]
  unfold nonEdgeDegOn
  ring

lemma nonEdgeDegOn_erase_of_nonadj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V} {a b : V}
    (ha : a ∈ A) (hab : a ≠ b) (hna : ¬ G.Adj a b) :
    nonEdgeDegOn G A b = nonEdgeDegOn G (A.erase a) b + 1 := by
  unfold nonEdgeDegOn
  have ha_mem : a ∈ (A.erase b).filter (fun y => ¬ G.Adj b y) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, ha⟩, fun h => hna (G.adj_symm h)⟩
  have heq : ((A.erase a).erase b).filter (fun y => ¬ G.Adj b y) =
      ((A.erase b).filter (fun y => ¬ G.Adj b y)).erase a := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [heq, Finset.card_erase_of_mem ha_mem]
  have hpos : 1 ≤ ((A.erase b).filter (fun y => ¬ G.Adj b y)).card :=
    Finset.card_pos.mpr ⟨a, ha_mem⟩
  omega

/-- Exact link between `(G.induce (G.neighborSet v)).edgeFinset.card` and
`(orderedNonEdges G (G.neighborFinset v)).card`:
`2 * |E(G[N(v)])| + |orderedNonEdges G N(v)| = d_G(v) * (d_G(v) - 1)`. -/
lemma two_mul_neighborSet_edges_add_orderedNonEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    2 * (G.induce (G.neighborSet v)).edgeFinset.card +
      (orderedNonEdges G (G.neighborFinset v)).card =
      (G.neighborFinset v).card * ((G.neighborFinset v).card - 1) := by
  let N := G.neighborFinset v
  let H := G.induce (G.neighborSet v)
  have hdeg_H : ∀ x : G.neighborSet v, H.degree x = edgeDegOn G N x.1 := by
    intro x
    rw [← H.card_neighborFinset_eq_degree]
    unfold edgeDegOn
    refine Finset.card_bij (fun y _ => y.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro y hy
      have hadj : G.Adj x.1 y.1 := (H.mem_neighborFinset x y).mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨(G.ne_of_adj hadj).symm, (G.mem_neighborFinset v y.1).mpr y.2⟩, hadj⟩
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hw_er, hadj⟩
      exact ⟨⟨w, (G.mem_neighborFinset v w).mp (Finset.mem_of_mem_erase hw_er)⟩,
        (H.mem_neighborFinset x _).mpr hadj, rfl⟩
  have h2E : 2 * H.edgeFinset.card = ∑ u ∈ N, edgeDegOn G N u := by
    rw [← H.sum_degrees_eq_twice_card_edges]
    simp_rw [hdeg_H]
    refine Finset.sum_bij (fun (x : G.neighborSet v) _ => x.1)
      (fun x _ => (G.mem_neighborFinset v x.1).mpr x.2) (fun _ _ _ _ h => Subtype.ext h)
      (fun u hu => ⟨⟨u, (G.mem_neighborFinset v u).mp hu⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hnonE : (orderedNonEdges G N).card = ∑ u ∈ N, nonEdgeDegOn G N u := by
    have hbij : orderedNonEdges G N =
        N.biUnion (fun u => ((N.erase u).filter (fun y => ¬ G.Adj u y)).image (fun y => (u, y))) := by
      ext ⟨x, y⟩
      simp only [orderedNonEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hxN, hyN⟩, hne, hna⟩
        exact ⟨x, hxN, y, ⟨⟨hne.symm, hyN⟩, hna⟩, rfl⟩
      · rintro ⟨u, huN, z, ⟨⟨hzu, hzN⟩, hna⟩, heq⟩
        cases heq
        exact ⟨⟨huN, hzN⟩, Ne.symm hzu, hna⟩
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      rfl
    · intro u _ w _ huw
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨y, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨z, _, heq⟩
      exact huw (Prod.mk.inj heq).1.symm
  rw [h2E, hnonE, ← Finset.sum_add_distrib]
  calc
    ∑ u ∈ N, (edgeDegOn G N u + nonEdgeDegOn G N u)
        = ∑ _u ∈ N, (N.card - 1) :=
          Finset.sum_congr rfl fun u hu => edgeDegOn_add_nonEdgeDegOn G hu
    _ = N.card * (N.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

/-- **Delcourt–Postle Critical Complement-Edge Bound** (Delcourt–Postle 2017; refining
Kelly–Postle, `arXiv:1911.02672`, Theorem 5.1):
In any `k`-color-critical graph `G` with `s := G.maxDegree + 1 - k`, for every subset `A : Finset V`
and every complement matching `M : ComplMatchingOn G A`,
`2 * ((M.pairs.card - s) * (A.card - M.pairs.card - s)) ≤ (orderedNonEdges G A).card`. -/
theorem critical_induce_orderedNonEdges_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hcrit : IsColorCritical G k) (A : Finset V) (M : ComplMatchingOn G A) :
    2 * ((M.pairs.card - (G.maxDegree + 1 - k)) *
      (A.card - M.pairs.card - (G.maxDegree + 1 - k))) ≤
      (orderedNonEdges G A).card := by
  rcases (⟨G.maxDegree + 1 - k, rfl⟩ : ∃ x : ℕ, x = G.maxDegree + 1 - k) with ⟨s, hs_def⟩
  rw [← hs_def]
  have hk_le_Δ : k ≤ G.maxDegree := le_maxDegree_of_isColorCritical hcrit
  have hs_eq : k + s = G.maxDegree + 1 := by omega
  suffices h_ind : ∀ n : ℕ, ∀ (A : Finset V) (M : ComplMatchingOn G A),
      A.card = n →
      2 * ((M.pairs.card - s) * (A.card - M.pairs.card - s)) ≤ (orderedNonEdges G A).card by
    exact h_ind A.card A M rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro A M hAn
      have h2m_le : 2 * M.pairs.card ≤ A.card := M.two_mul_card_le
      by_cases h_triv : M.pairs.card ≤ s ∨ A.card - M.pairs.card ≤ s
      · rcases h_triv with hms | hnm
        · rw [Nat.sub_eq_zero_of_le hms]; simp
        · rw [Nat.sub_eq_zero_of_le hnm]; simp
      push Not at h_triv
      rcases h_triv with ⟨hs_lt_m, hs_lt_nm⟩
      have hA_pos : 1 ≤ A.card := by omega
      have hA_ne : A.Nonempty := Finset.card_pos.mp hA_pos
      have hcompl_ne : Finset.univ \ A ≠ (Finset.univ : Finset V) := by
        rcases hA_ne with ⟨u₀, hu₀⟩
        intro heq
        have : u₀ ∈ Finset.univ \ A := heq.symm ▸ Finset.mem_univ u₀
        exact (Finset.mem_sdiff.mp this).2 hu₀
      rcases hcrit.2 (Finset.univ \ A) hcompl_ne with ⟨φ⟩
      let L' : V → Finset (Fin k) := fun u =>
        Finset.univ \
          ((Finset.univ \ A).attach.filter (fun w => G.Adj u w.1)).image φ
      have hnot_list : ¬ IsListColorableOn G A L' := by
        rintro ⟨ψ, hψ_mem, hψ_prop⟩
        apply hcrit.1
        refine ⟨SimpleGraph.Coloring.mk
          (fun v => if hv : v ∈ A then ψ v hv
            else φ ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩) ?_⟩
        intro u v hadj
        change (if hu : u ∈ A then ψ u hu
          else φ ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩) ≠
          (if hv : v ∈ A then ψ v hv
          else φ ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩)
        by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
        · simp only [hu, hv, ↓reduceDIte]
          exact hψ_prop u hu v hv hadj
        · simp only [hu, hv, ↓reduceDIte]
          have hmem := hψ_mem u hu
          intro heq
          apply (Finset.mem_sdiff.mp hmem).2
          refine Finset.mem_image.mpr
            ⟨⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩, ?_, heq.symm⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hadj⟩
        · simp only [hu, hv, ↓reduceDIte]
          have hmem := hψ_mem v hv
          intro heq
          apply (Finset.mem_sdiff.mp hmem).2
          refine Finset.mem_image.mpr
            ⟨⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩, ?_, heq⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, G.adj_symm hadj⟩
        · simp only [hu, hv, ↓reduceDIte]
          exact φ.valid hadj
      have hL'_lb : ∀ u ∈ A, A.card ≤ (L' u).card + nonEdgeDegOn G A u + s := by
        intro u huA
        let extN := (Finset.univ \ A).attach.filter (fun w => G.Adj u w.1)
        have h1 : (extN.image φ).card ≤ extN.card := Finset.card_image_le
        have h2 : extN.card + edgeDegOn G A u = G.degree u := by
          rw [← G.card_neighborFinset_eq_degree u]
          have hext_card : extN.card = ((G.neighborFinset u) \ A).card := by
            refine Finset.card_bij (fun w _ => w.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
            · intro w hw
              rcases Finset.mem_filter.mp hw with ⟨_, hadj⟩
              exact Finset.mem_sdiff.mpr
                ⟨(G.mem_neighborFinset u w.1).mpr hadj, (Finset.mem_sdiff.mp w.2).2⟩
            · intro z hz
              rcases Finset.mem_sdiff.mp hz with ⟨hzN, hzA⟩
              exact ⟨⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzA⟩⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (G.mem_neighborFinset u z).mp hzN⟩,
                rfl⟩
          have hint_card : edgeDegOn G A u = (G.neighborFinset u ∩ A).card := by
            unfold edgeDegOn
            congr 1; ext z
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter, G.mem_neighborFinset]
            constructor
            · rintro ⟨⟨_, hzA⟩, hadj⟩; exact ⟨hadj, hzA⟩
            · rintro ⟨hadj, hzA⟩; exact ⟨⟨(G.ne_of_adj hadj).symm, hzA⟩, hadj⟩
          rw [hext_card, hint_card, Finset.card_sdiff_add_card_inter]
        have hL'_card : k - (extN.image φ).card ≤ (L' u).card := by
          dsimp only [L']
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        have hdeg_le : G.degree u ≤ G.maxDegree := G.degree_le_maxDegree u
        have hsum_deg : edgeDegOn G A u + nonEdgeDegOn G A u + 1 = A.card := by
          have := edgeDegOn_add_nonEdgeDegOn G huA
          omega
        omega
      have h_fail :
          (∃ p ∈ M.pairs, (L' p.1).card < M.pairs.card) ∨
          (∃ p ∈ M.pairs, (L' p.2).card < M.pairs.card) ∨
          (∃ p ∈ M.pairs, (L' p.1).card + (L' p.2).card < A.card) ∨
          (∃ v ∈ A \ M.verts, (L' v).card < A.card - M.pairs.card) := by
        by_contra h_all
        push Not at h_all
        rcases h_all with ⟨h1, h2, h3, h4⟩
        exact hnot_list (delcourt_postle_list_coloring G A M L'
          (fun p hp => ⟨h1 p hp, h2 p hp, h3 p hp⟩) h4)
      rcases h_fail with ⟨p, hp, hlt1⟩ | ⟨p, hp, hlt2⟩ | ⟨p, hp, hlt_sum⟩ | ⟨v, hv, hlt_unm⟩
      · -- Case 1a: `(L' p.1).card < M.pairs.card`:
        have haA : p.1 ∈ A := M.fst_mem p hp
        have hlb := hL'_lb p.1 haA
        have hdeg_a : (A.card - M.pairs.card - s) + 1 ≤ nonEdgeDegOn G A p.1 := by omega
        have hA'_card : (A.erase p.1).card = A.card - 1 := Finset.card_erase_of_mem haA
        have hA'_mem : ∀ q ∈ M.pairs.erase p, q.1 ∈ A.erase p.1 ∧ q.2 ∈ A.erase p.1 := by
          intro q hq
          rcases Finset.mem_erase.mp hq with ⟨hq_ne, hqM⟩
          have hd := M.disjoint_pairs q hqM p hp hq_ne
          exact ⟨Finset.mem_erase.mpr ⟨hd.1, M.fst_mem q hqM⟩,
            Finset.mem_erase.mpr ⟨hd.2.2.1, M.snd_mem q hqM⟩⟩
        let M' := M.erasePair p (A.erase p.1) hA'_mem
        have hM'_card : M'.pairs.card = M.pairs.card - 1 := Finset.card_erase_of_mem hp
        have hih := ih (A.erase p.1).card (by omega) (A.erase p.1) M' rfl
        rw [hM'_card, hA'_card,
          show A.card - 1 - (M.pairs.card - 1) - s = A.card - M.pairs.card - s by omega] at hih
        have hstep : 2 * ((M.pairs.card - s) * (A.card - M.pairs.card - s)) ≤
            2 * ((M.pairs.card - 1 - s) * (A.card - M.pairs.card - s)) +
              2 * nonEdgeDegOn G A p.1 := by
          have hm_split : M.pairs.card - s = (M.pairs.card - 1 - s) + 1 := by omega
          rw [hm_split, add_mul, one_mul, mul_add]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (le_trans (Nat.le_succ _) hdeg_a)) _
        rw [orderedNonEdges_card_erase G haA]
        exact le_trans hstep (Nat.add_le_add_right hih _)
      · -- Case 1b: `(L' p.2).card < M.pairs.card`:
        have hbA : p.2 ∈ A := M.snd_mem p hp
        have hlb := hL'_lb p.2 hbA
        have hdeg_b : (A.card - M.pairs.card - s) + 1 ≤ nonEdgeDegOn G A p.2 := by omega
        have hA'_card : (A.erase p.2).card = A.card - 1 := Finset.card_erase_of_mem hbA
        have hA'_mem : ∀ q ∈ M.pairs.erase p, q.1 ∈ A.erase p.2 ∧ q.2 ∈ A.erase p.2 := by
          intro q hq
          rcases Finset.mem_erase.mp hq with ⟨hq_ne, hqM⟩
          have hd := M.disjoint_pairs q hqM p hp hq_ne
          exact ⟨Finset.mem_erase.mpr ⟨hd.2.1, M.fst_mem q hqM⟩,
            Finset.mem_erase.mpr ⟨hd.2.2.2, M.snd_mem q hqM⟩⟩
        let M' := M.erasePair p (A.erase p.2) hA'_mem
        have hM'_card : M'.pairs.card = M.pairs.card - 1 := Finset.card_erase_of_mem hp
        have hih := ih (A.erase p.2).card (by omega) (A.erase p.2) M' rfl
        rw [hM'_card, hA'_card,
          show A.card - 1 - (M.pairs.card - 1) - s = A.card - M.pairs.card - s by omega] at hih
        have hstep : 2 * ((M.pairs.card - s) * (A.card - M.pairs.card - s)) ≤
            2 * ((M.pairs.card - 1 - s) * (A.card - M.pairs.card - s)) +
              2 * nonEdgeDegOn G A p.2 := by
          have hm_split : M.pairs.card - s = (M.pairs.card - 1 - s) + 1 := by omega
          rw [hm_split, add_mul, one_mul, mul_add]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (le_trans (Nat.le_succ _) hdeg_b)) _
        rw [orderedNonEdges_card_erase G hbA]
        exact le_trans hstep (Nat.add_le_add_right hih _)
      · -- Case 2: `(L' p.1).card + (L' p.2).card < A.card`:
        have haA : p.1 ∈ A := M.fst_mem p hp
        have hbA : p.2 ∈ A := M.snd_mem p hp
        have hab_ne : p.1 ≠ p.2 := M.ne_endpoints p hp
        have hab_na : ¬ G.Adj p.1 p.2 := M.nonadj p hp
        have hb_er : p.2 ∈ A.erase p.1 := Finset.mem_erase.mpr ⟨hab_ne.symm, hbA⟩
        have hlba := hL'_lb p.1 haA
        have hlbb := hL'_lb p.2 hbA
        have hdeg_ab : (A.card - 2 * s) + 1 ≤ nonEdgeDegOn G A p.1 + nonEdgeDegOn G A p.2 := by
          omega
        have hA''_card : ((A.erase p.1).erase p.2).card = A.card - 2 := by
          rw [Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem haA]; omega
        have hA''_mem : ∀ q ∈ M.pairs.erase p,
            q.1 ∈ (A.erase p.1).erase p.2 ∧ q.2 ∈ (A.erase p.1).erase p.2 := by
          intro q hq
          rcases Finset.mem_erase.mp hq with ⟨hq_ne, hqM⟩
          have hd := M.disjoint_pairs q hqM p hp hq_ne
          exact ⟨Finset.mem_erase.mpr ⟨hd.2.1, Finset.mem_erase.mpr ⟨hd.1, M.fst_mem q hqM⟩⟩,
            Finset.mem_erase.mpr ⟨hd.2.2.2, Finset.mem_erase.mpr ⟨hd.2.2.1, M.snd_mem q hqM⟩⟩⟩
        let M' := M.erasePair p ((A.erase p.1).erase p.2) hA''_mem
        have hM'_card : M'.pairs.card = M.pairs.card - 1 := Finset.card_erase_of_mem hp
        have hih := ih ((A.erase p.1).erase p.2).card (by omega) ((A.erase p.1).erase p.2) M' rfl
        rw [hM'_card, hA''_card,
          show A.card - 2 - (M.pairs.card - 1) - s = A.card - M.pairs.card - s - 1 by omega] at hih
        have h_alg :
            (M.pairs.card - s) * (A.card - M.pairs.card - s) + 1 =
              (M.pairs.card - 1 - s) * (A.card - M.pairs.card - s - 1) + (A.card - 2 * s) := by
          set u1 := M.pairs.card - 1 - s
          set u2 := A.card - M.pairs.card - s - 1
          have h1 : M.pairs.card - s = u1 + 1 := by omega
          have h2 : A.card - M.pairs.card - s = u2 + 1 := by omega
          have h3 : A.card - 2 * s = u1 + u2 + 2 := by omega
          rw [h1, h2, h3]; ring
        have hdeg_b_er := nonEdgeDegOn_erase_of_nonadj G haA hab_ne hab_na
        have h_two_deg : 2 * (A.card - 2 * s) ≤
            2 * nonEdgeDegOn G (A.erase p.1) p.2 + 2 * nonEdgeDegOn G A p.1 := by omega
        rw [orderedNonEdges_card_erase G haA, orderedNonEdges_card_erase G hb_er, Nat.add_assoc]
        calc
          2 * ((M.pairs.card - s) * (A.card - M.pairs.card - s))
              ≤ 2 * ((M.pairs.card - s) * (A.card - M.pairs.card - s) + 1) :=
                Nat.mul_le_mul_left 2 (Nat.le_succ _)
          _ = 2 * ((M.pairs.card - 1 - s) * (A.card - M.pairs.card - s - 1)) +
                2 * (A.card - 2 * s) := by rw [h_alg, mul_add]
          _ ≤ (orderedNonEdges G ((A.erase p.1).erase p.2)).card +
                (2 * nonEdgeDegOn G (A.erase p.1) p.2 + 2 * nonEdgeDegOn G A p.1) :=
                Nat.add_le_add hih h_two_deg
      · -- Case 3: unmatched `v ∈ A \ M.verts` with `(L' v).card < A.card - M.pairs.card`:
        rcases Finset.mem_sdiff.mp hv with ⟨hvA, hvM⟩
        have hlbv := hL'_lb v hvA
        have hdeg_v : (M.pairs.card - s) + 1 ≤ nonEdgeDegOn G A v := by omega
        have hA'_card : (A.erase v).card = A.card - 1 := Finset.card_erase_of_mem hvA
        let M' := M.eraseUnmatched hvM
        have hM'_card : M'.pairs.card = M.pairs.card := rfl
        have hih := ih (A.erase v).card (by omega) (A.erase v) M' rfl
        rw [hM'_card, hA'_card] at hih
        have hstep : 2 * ((M.pairs.card - s) * (A.card - M.pairs.card - s)) ≤
            2 * ((M.pairs.card - s) * (A.card - 1 - M.pairs.card - s)) +
              2 * nonEdgeDegOn G A v := by
          have hnm_split : A.card - M.pairs.card - s = (A.card - 1 - M.pairs.card - s) + 1 := by
            omega
          rw [hnm_split, mul_add, mul_one, mul_add]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (le_trans (Nat.le_succ _) hdeg_v)) _
        rw [orderedNonEdges_card_erase G hvA]
        exact le_trans hstep (Nat.add_le_add_right hih _)

/-- Concave degree-deficit quadratic inequality for `0 ≤ d ≤ Δ`:
for `2 ≤ Δ`, `0 ≤ A ≤ B`, and `A + B ≤ Δ - 1 / 2`,
`A * B ≤ d * (2 * Δ - d - 1) / 2 + max 0 (A - d / 2) * max 0 (B - d / 2)`. -/
private lemma degree_deficit_quadratic_ge {Δ d A B : ℝ}
    (hΔ : 2 ≤ Δ) (hd0 : 0 ≤ d) (hdΔ : d ≤ Δ)
    (hA0 : 0 ≤ A) (hAB : A ≤ B) (hsum : A + B ≤ Δ - 1 / 2) :
    A * B ≤ d * (2 * Δ - d - 1) / 2 + max 0 (A - d / 2) * max 0 (B - d / 2) := by
  have h2A_Δ : 2 * A ≤ Δ := by linarith
  rcases le_or_gt (d / 2) A with hd_small | hd_large
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    have hid : d * (2 * Δ - d - 1) / 2 + (A - d / 2) * (B - d / 2) - A * B =
        (d / 2) * ((2 * Δ - 1 - (A + B)) - d / 2) := by ring
    have hpos : 0 ≤ (d / 2) * ((2 * Δ - 1 - (A + B)) - d / 2) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · have hprod_nn : 0 ≤ max 0 (A - d / 2) * max 0 (B - d / 2) :=
      mul_nonneg (le_max_left _ _) (le_max_left _ _)
    suffices hg : A * B ≤ d * (2 * Δ - d - 1) / 2 by linarith
    have hg_2A : A * B ≤ (2 * A) * (2 * Δ - (2 * A) - 1) / 2 := by
      have hid : (2 * A) * (2 * Δ - (2 * A) - 1) / 2 - A * B =
          A * ((2 * Δ - 1 - (A + B)) - A) := by ring
      have : 0 ≤ A * ((2 * Δ - 1 - (A + B)) - A) := mul_nonneg hA0 (by linarith)
      linarith
    have hg_Δ : A * B ≤ Δ * (2 * Δ - Δ - 1) / 2 := by
      have h_amgm : A * B ≤ ((A + B) / 2) ^ 2 := by nlinarith [sq_nonneg (A - B)]
      have h_sum2 : ((A + B) / 2) ^ 2 ≤ ((Δ - 1 / 2) / 2) ^ 2 := by
        have hnn : 0 ≤ A + B := by linarith
        nlinarith
      have h_gap : ((Δ - 1 / 2) / 2) ^ 2 ≤ Δ * (2 * Δ - Δ - 1) / 2 := by nlinarith
      linarith
    rcases eq_or_lt_of_le h2A_Δ with h_eq | h_lt
    · have hd_eq : d = Δ := by linarith
      subst hd_eq
      exact hg_Δ
    · have h_conc :
          (Δ - 2 * A) * (d * (2 * Δ - d - 1) / 2) =
            (Δ - d) * ((2 * A) * (2 * Δ - (2 * A) - 1) / 2) +
              (d - 2 * A) * (Δ * (2 * Δ - Δ - 1) / 2) +
                (Δ - 2 * A) * (d - 2 * A) * (Δ - d) / 2 := by ring
      have h1 : (Δ - d) * (A * B) ≤ (Δ - d) * ((2 * A) * (2 * Δ - (2 * A) - 1) / 2) :=
        mul_le_mul_of_nonneg_left hg_2A (by linarith)
      have h2 : (d - 2 * A) * (A * B) ≤ (d - 2 * A) * (Δ * (2 * Δ - Δ - 1) / 2) :=
        mul_le_mul_of_nonneg_left hg_Δ (by linarith)
      have h3 : 0 ≤ (Δ - 2 * A) * (d - 2 * A) * (Δ - d) / 2 :=
        div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by norm_num)
      have h_comb : (Δ - 2 * A) * (A * B) ≤ (Δ - 2 * A) * (d * (2 * Δ - d - 1) / 2) := by
        have : (Δ - 2 * A) * (A * B) = (Δ - d) * (A * B) + (d - 2 * A) * (A * B) := by ring
        linarith
      exact le_of_mul_le_mul_left h_comb (by linarith)

/-- Pure real/integer algebra step converting `2 * e_nhbd + 2 * ((m₀ - s) * (r - m₀ - s)) ≤ r * (r - 1)`
at `m₀ = (r + 2 - ω) / 2` into `e_nhbd ≤ (1 - (criticalSparsity α ε - 6 / Δ)) * (Δ * (Δ - 1) / 2)`. -/
private lemma critical_sparsity_real_bound
    {Δ ω s r e_nhbd : ℕ} {α ε : ℝ}
    (hΔ : 2 ≤ Δ) (hω1 : 1 ≤ ω) (hωΔ : ω ≤ Δ + 1) (hrΔ : r ≤ Δ)
    (hε0 : 0 ≤ ε) (h2ε_α : 2 * ε ≤ α) (hα1 : α ≤ 1)
    (hω_α : (ω : ℝ) ≤ (1 - α) * ((Δ : ℝ) + 1))
    (hs_E : (s : ℝ) ≤ ε * ((Δ : ℝ) + 1))
    (h_nat : 2 * e_nhbd + 2 * (((r + 2 - ω) / 2 - s) * (r - (r + 2 - ω) / 2 - s)) ≤ r * (r - 1)) :
    (e_nhbd : ℝ) ≤
      (1 - (criticalSparsity α ε - 6 / (Δ : ℝ))) * ((Δ : ℝ) * ((Δ : ℝ) - 1) / 2) := by
  let m₀ : ℕ := (r + 2 - ω) / 2
  have hm₀_r : m₀ ≤ r := by dsimp only [m₀]; omega
  have h_nonE_real :
      max 0 ((m₀ : ℝ) - (s : ℝ)) * max 0 ((r : ℝ) - (m₀ : ℝ) - (s : ℝ)) ≤
        ((r : ℝ) * ((r : ℝ) - 1) / 2) - (e_nhbd : ℝ) := by
    have h_cast : (2 : ℝ) * (e_nhbd : ℝ) +
        (2 : ℝ) * (((m₀ - s : ℕ) : ℝ) * ((r - m₀ - s : ℕ) : ℝ)) ≤
        ((r * (r - 1) : ℕ) : ℝ) := by exact_mod_cast h_nat
    have hr_rr1 : ((r * (r - 1) : ℕ) : ℝ) = (r : ℝ) * ((r : ℝ) - 1) := by
      rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
      · rw [hr0]; simp
      · rw [Nat.cast_mul, Nat.cast_sub hr_pos, Nat.cast_one]
    have hmax1 : max 0 ((m₀ : ℝ) - (s : ℝ)) = ((m₀ - s : ℕ) : ℝ) := by
      rcases le_or_gt m₀ s with hle | hgt
      · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero, max_eq_left]
        linarith [show (m₀ : ℝ) ≤ (s : ℝ) from Nat.cast_le.mpr hle]
      · rw [Nat.cast_sub (le_of_lt hgt), max_eq_right]
        linarith [show (s : ℝ) ≤ (m₀ : ℝ) from Nat.cast_le.mpr (le_of_lt hgt)]
    have hmax2 : max 0 ((r : ℝ) - (m₀ : ℝ) - (s : ℝ)) = ((r - m₀ - s : ℕ) : ℝ) := by
      rcases le_or_gt (r - m₀) s with hle | hgt
      · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero, max_eq_left]
        have h1 : ((r - m₀ : ℕ) : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hle
        rw [Nat.cast_sub hm₀_r] at h1; linarith
      · rw [Nat.cast_sub (le_of_lt hgt), Nat.cast_sub hm₀_r, max_eq_right]
        have h1 : (s : ℝ) ≤ ((r - m₀ : ℕ) : ℝ) := Nat.cast_le.mpr (le_of_lt hgt)
        rw [Nat.cast_sub hm₀_r] at h1; linarith
    rw [hmax1, hmax2]; rw [hr_rr1] at h_cast; linarith
  let d : ℝ := (Δ : ℝ) - (r : ℝ)
  have hd0 : 0 ≤ d := sub_nonneg.mpr (Nat.cast_le.mpr hrΔ)
  have hdΔ : d ≤ (Δ : ℝ) := by dsimp only [d]; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ (r : ℝ))]
  have hbinom_split :
      ((Δ : ℝ) * ((Δ : ℝ) - 1) / 2) - ((r : ℝ) * ((r : ℝ) - 1) / 2) =
        d * (2 * (Δ : ℝ) - d - 1) / 2 := by dsimp only [d]; ring
  let x : ℝ := ((Δ : ℝ) + 1 - (ω : ℝ)) / 2
  let E : ℝ := ε * ((Δ : ℝ) + 1)
  let A' : ℝ := max 0 (x - E - 1 / 2)
  let B' : ℝ := max 0 ((Δ : ℝ) - x - E - 1 / 2)
  have hA'0 : 0 ≤ A' := le_max_left _ _
  have hΔ_ge2_r : (2 : ℝ) ≤ (Δ : ℝ) := Nat.ofNat_le_cast.mpr hΔ
  have hω_ge1_r : (1 : ℝ) ≤ (ω : ℝ) := Nat.one_le_cast.mpr hω1
  have hω_le_Δ1_r : (ω : ℝ) ≤ (Δ : ℝ) + 1 := by
    have h1 : (ω : ℝ) ≤ ((Δ + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hωΔ
    rwa [Nat.cast_add, Nat.cast_one] at h1
  have hE_nn : 0 ≤ E := mul_nonneg hε0 (by linarith only [hΔ_ge2_r])
  have hA'B' : A' ≤ B' :=
    max_le_max (le_refl 0) (by dsimp only [x]; linarith)
  have hAB_sum : A' + B' ≤ (Δ : ℝ) - 1 / 2 := by
    have hx_le_Δ2 : x ≤ (Δ : ℝ) / 2 := by dsimp only [x]; linarith
    have hx_nn : 0 ≤ x := by dsimp only [x]; linarith
    dsimp only [A', B']
    rcases le_total 0 (x - E - 1 / 2) with h1 | h1 <;>
      rcases le_total 0 ((Δ : ℝ) - x - E - 1 / 2) with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2]; linarith
    · rw [max_eq_right h1, max_eq_left h2]; linarith
    · rw [max_eq_left h1, max_eq_right h2]; linarith
    · rw [max_eq_left h1, max_eq_left h2]; linarith
  have h_quad := degree_deficit_quadratic_ge hΔ_ge2_r hd0 hdΔ hA'0 hA'B' hAB_sum
  have h_max_prod :
      max 0 (A' - d / 2) * max 0 (B' - d / 2) ≤
        max 0 ((m₀ : ℝ) - (s : ℝ)) * max 0 ((r : ℝ) - (m₀ : ℝ) - (s : ℝ)) := by
    rcases le_or_gt (A' - d / 2) 0 with hA'_le0 | hA'_pos
    · rw [max_eq_left hA'_le0, zero_mul]
      exact mul_nonneg (le_max_left _ _) (le_max_left _ _)
    · -- `0 < A' - d / 2` forces `A' = x - E - 1 / 2` and `ω ≤ r < r + 2`!
      have hxE_pos : 0 < x - E - 1 / 2 := by
        by_contra hle
        have : A' = 0 := max_eq_left (le_of_not_gt hle)
        linarith
      have hA'_eq : A' = x - E - 1 / 2 := max_eq_right (le_of_lt hxE_pos)
      have hω_lt_r : (ω : ℝ) < (r : ℝ) := by
        rw [hA'_eq] at hA'_pos
        dsimp only [x, d] at hA'_pos
        linarith
      have hω_le_r2 : ω ≤ r + 2 := by
        have : ω < r := Nat.cast_lt.mp hω_lt_r
        omega
      have hω_le_r1 : ω ≤ r + 1 := by
        have : ω < r := Nat.cast_lt.mp hω_lt_r
        omega
      have hm₀_lo : x - d / 2 ≤ (m₀ : ℝ) := by
        have hnat : r + 1 - ω ≤ 2 * m₀ := by dsimp only [m₀]; omega
        have hr1 : ((r + 1 - ω : ℕ) : ℝ) ≤ ((2 * m₀ : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_sub hω_le_r1, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_two] at hr1
        dsimp only [x, d]; linarith
      have hrm₀_lo : ((Δ : ℝ) - x - 1 / 2) - d / 2 ≤ (r : ℝ) - (m₀ : ℝ) := by
        have h2m₀_hi : 2 * m₀ ≤ r + 2 - ω := Nat.mul_div_le (r + 2 - ω) 2
        have hr1 : ((2 * m₀ : ℕ) : ℝ) ≤ ((r + 2 - ω : ℕ) : ℝ) := by exact_mod_cast h2m₀_hi
        rw [Nat.cast_mul, Nat.cast_two, Nat.cast_sub hω_le_r2, Nat.cast_add, Nat.cast_two] at hr1
        dsimp only [x, d]; linarith
      have hm1 : max 0 (A' - d / 2) ≤ max 0 ((m₀ : ℝ) - (s : ℝ)) := by
        rw [hA'_eq]
        exact max_le_max (le_refl 0) (by dsimp only [E]; linarith)
      have hm2 : max 0 (B' - d / 2) ≤ max 0 ((r : ℝ) - (m₀ : ℝ) - (s : ℝ)) := by
        have hB'_pos : 0 ≤ (Δ : ℝ) - x - E - 1 / 2 := by
          have : x ≤ (Δ : ℝ) / 2 := by dsimp only [x]; linarith
          linarith
        have hB'_eq : B' = (Δ : ℝ) - x - E - 1 / 2 := max_eq_right hB'_pos
        rw [hB'_eq]
        exact max_le_max (le_refl 0) (by dsimp only [E]; linarith)
      exact mul_le_mul hm1 hm2 (le_max_left _ _) (le_max_left _ _)
  have h_deficit_AB :
      A' * B' ≤ ((Δ : ℝ) * ((Δ : ℝ) - 1) / 2) - (e_nhbd : ℝ) := by
    linarith [h_quad, h_max_prod, h_nonE_real, hbinom_split]
  let x_min : ℝ := (α / 2) * ((Δ : ℝ) + 1)
  have hx_min_le_x : x_min ≤ x := by dsimp only [x_min, x]; linarith
  have hx_le_half : x ≤ (Δ : ℝ) / 2 := by dsimp only [x]; linarith
  have h_err_eq : (6 / (Δ : ℝ)) * ((Δ : ℝ) * ((Δ : ℝ) - 1) / 2) = 3 * ((Δ : ℝ) - 1) := by
    field_simp [show (Δ : ℝ) ≠ 0 by linarith]; ring
  suffices h_ab_target :
      criticalSparsity α ε * ((Δ : ℝ) * ((Δ : ℝ) - 1) / 2) - 3 * ((Δ : ℝ) - 1) ≤ A' * B' by
    have : (1 - (criticalSparsity α ε - 6 / (Δ : ℝ))) * ((Δ : ℝ) * ((Δ : ℝ) - 1) / 2) =
        ((Δ : ℝ) * ((Δ : ℝ) - 1) / 2) -
          (criticalSparsity α ε * ((Δ : ℝ) * ((Δ : ℝ) - 1) / 2) -
            (6 / (Δ : ℝ)) * ((Δ : ℝ) * ((Δ : ℝ) - 1) / 2)) := by ring
    linarith
  have hcs_binom :
      criticalSparsity α ε * ((Δ : ℝ) * ((Δ : ℝ) - 1) / 2) ≤
        (x_min - E) * ((1 - α / 2 - ε) * ((Δ : ℝ) + 1)) := by
    have hcs_nn : 0 ≤ criticalSparsity α ε := by
      unfold criticalSparsity
      exact mul_nonneg (by linarith only [hα1, h2ε_α, hε0]) (by linarith only [h2ε_α])
    have h1 : (Δ : ℝ) * ((Δ : ℝ) - 1) / 2 ≤ ((Δ : ℝ) + 1) ^ 2 / 2 := by
      have hid : ((Δ : ℝ) + 1) ^ 2 / 2 - (Δ : ℝ) * ((Δ : ℝ) - 1) / 2 =
          (3 * (Δ : ℝ) + 1) / 2 := by ring
      linarith only [hid, hΔ_ge2_r]
    have h2 : criticalSparsity α ε * (((Δ : ℝ) + 1) ^ 2 / 2) =
        (x_min - E) * ((1 - α / 2 - ε) * ((Δ : ℝ) + 1)) := by
      unfold criticalSparsity; dsimp only [x_min, E]; ring
    have hm := mul_le_mul_of_nonneg_left h1 hcs_nn
    linarith only [hm, h2]
  rcases le_or_gt 0 (x_min - E - 1 / 2) with hpos1 | hneg1
  · have h1 : 0 ≤ x - E - 1 / 2 := by linarith only [hpos1, hx_min_le_x]
    have h2 : 0 ≤ (Δ : ℝ) - x - E - 1 / 2 := by linarith only [hpos1, hx_min_le_x, hx_le_half]
    have hA'_eq : A' = x - E - 1 / 2 := max_eq_right h1
    have hB'_eq : B' = (Δ : ℝ) - x - E - 1 / 2 := max_eq_right h2
    rw [hA'_eq, hB'_eq]
    have hdiff1 : (x - E - 1 / 2) * ((Δ : ℝ) - x - E - 1 / 2) -
        (x_min - E - 1 / 2) * ((Δ : ℝ) - x_min - E - 1 / 2) =
        (x - x_min) * ((Δ : ℝ) - x - x_min) := by ring
    have hnn1 : 0 ≤ (x - x_min) * ((Δ : ℝ) - x - x_min) :=
      mul_nonneg (by linarith only [hx_min_le_x]) (by linarith only [hx_min_le_x, hx_le_half])
    have hexp2 :
        (x_min - E - 1 / 2) * ((Δ : ℝ) - x_min - E - 1 / 2) =
          (x_min - E) * ((1 - α / 2 - ε) * ((Δ : ℝ) + 1)) -
            ((1 + α - 4 * ε) / 2) * ((Δ : ℝ) + 1) + 3 / 4 := by
      dsimp only [x_min, E]; ring
    have hlin_loss :
        ((1 + α - 4 * ε) / 2) * ((Δ : ℝ) + 1) - 3 / 4 ≤ 3 * ((Δ : ℝ) - 1) := by
      have hc1 : (1 + α - 4 * ε) / 2 ≤ 1 := by linarith only [hα1, hε0]
      have hm := mul_le_mul_of_nonneg_right hc1 (by linarith only [hΔ_ge2_r] : (0 : ℝ) ≤ (Δ : ℝ) + 1)
      linarith only [hm, hΔ_ge2_r]
    linarith only [hcs_binom, hdiff1, hnn1, hexp2, hlin_loss]
  · have h0_AB : 0 ≤ A' * B' := mul_nonneg hA'0 (le_max_left _ _)
    have h1 : x_min - E ≤ 1 / 2 := by linarith only [hneg1]
    have h2 : 0 ≤ (1 - α / 2 - ε) * ((Δ : ℝ) + 1) :=
      mul_nonneg (by linarith only [hα1, h2ε_α, hε0]) (by linarith only [hΔ_ge2_r])
    have h3 : (1 - α / 2 - ε) * ((Δ : ℝ) + 1) ≤ (Δ : ℝ) + 1 := by
      have hc1 : 1 - α / 2 - ε ≤ 1 := by linarith only [h2ε_α, hε0]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hc1 (by linarith only [hΔ_ge2_r] : (0 : ℝ) ≤ (Δ : ℝ) + 1)
    have h4 : (x_min - E) * ((1 - α / 2 - ε) * ((Δ : ℝ) + 1)) ≤ (1 / 2) * ((Δ : ℝ) + 1) :=
      le_trans (mul_le_mul_of_nonneg_right h1 h2)
        (mul_le_mul_of_nonneg_left h3 (by norm_num))
    have h5 : (1 / 2) * ((Δ : ℝ) + 1) ≤ 3 * ((Δ : ℝ) - 1) := by linarith only [hΔ_ge2_r]
    linarith only [hcs_binom, h4, h5, h0_AB]

/-- **Delcourt–Postle Critical-Graph Local Sparsity Theorem** (Delcourt–Postle 2017; Hurley,
de Joannis de Verclos, and Kang, `arXiv:2007.07874`, Theorem 3.3 with explicit finite-`Δ` error):
If `G` is `k`-color-critical with `2 ≤ G.maxDegree`, `0 ≤ ε`, `2 * ε ≤ α ≤ 1`,
`(G.cliqueNum : ℝ) ≤ (1 - α) * (G.maxDegree + 1)`, and
`(1 - ε) * (G.maxDegree + 1) ≤ (k : ℝ)`, then
`IsLocallySparse G (criticalSparsity α ε - 6 / (G.maxDegree : ℝ))`. -/
theorem delcourt_postle_critical_sparsity {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {α ε : ℝ}
    (hcrit : IsColorCritical G k) (hΔ : 2 ≤ G.maxDegree)
    (hε0 : 0 ≤ ε) (h2ε_α : 2 * ε ≤ α) (hα1 : α ≤ 1)
    (hω : (G.cliqueNum : ℝ) ≤ (1 - α) * ((G.maxDegree : ℝ) + 1))
    (hk : (1 - ε) * ((G.maxDegree : ℝ) + 1) ≤ (k : ℝ)) :
    IsLocallySparse G (criticalSparsity α ε - 6 / (G.maxDegree : ℝ)) := by
  have hk_le_Δ : k ≤ G.maxDegree := le_maxDegree_of_isColorCritical hcrit
  have hs_le_E : ((G.maxDegree + 1 - k : ℕ) : ℝ) ≤ ε * ((G.maxDegree : ℝ) + 1) := by
    have hk_le1 : k ≤ G.maxDegree + 1 := Nat.le_succ_of_le hk_le_Δ
    rw [Nat.cast_sub hk_le1, Nat.cast_add, Nat.cast_one]
    linarith
  have hne_V : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have : G.maxDegree = 0 := G.maxDegree_of_subsingleton
    omega
  have hω_ge1 : 1 ≤ G.cliqueNum := Nat.one_le_iff_ne_zero.mpr G.cliqueNum_ne_zero_of_finite
  have hω_le_Δ1 : G.cliqueNum ≤ G.maxDegree + 1 := by
    have hr : (G.cliqueNum : ℝ) ≤ ((G.maxDegree + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      have hΔ1_nn : (0 : ℝ) ≤ (G.maxDegree : ℝ) + 1 := by positivity
      have : (1 - α) * ((G.maxDegree : ℝ) + 1) ≤ 1 * ((G.maxDegree : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) hΔ1_nn
      linarith
    exact Nat.cast_le.mp hr
  intro v
  let N : Finset V := G.neighborFinset v
  have hr_le_Δ : N.card ≤ G.maxDegree := by
    dsimp only [N]
    rw [G.card_neighborFinset_eq_degree v]
    exact G.degree_le_maxDegree v
  rcases exists_maximal_complMatchingOn G N with ⟨M_max, hcl_rem⟩
  have hrem_lt_ω : (N \ M_max.verts).card + 1 ≤ G.cliqueNum := by
    let K : Finset V := insert v (N \ M_max.verts)
    have hv_not : v ∉ N \ M_max.verts := fun h =>
      G.loopless.irrefl v ((G.mem_neighborFinset v v).mp (Finset.mem_sdiff.mp h).1)
    have hK_cl : G.IsClique (K : Set V) := by
      intro x hx y hy hxy
      simp only [K, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
      · exact (hxy rfl).elim
      · exact (G.mem_neighborFinset x y).mp (Finset.mem_sdiff.mp hy').1
      · exact G.adj_symm ((G.mem_neighborFinset y x).mp (Finset.mem_sdiff.mp hx').1)
      · exact hcl_rem hx' hy' hxy
    have hK_le : K.card ≤ G.cliqueNum := hK_cl.card_le_cliqueNum
    rwa [Finset.card_insert_of_notMem hv_not] at hK_le
  have h2m_max : N.card + 1 ≤ 2 * M_max.pairs.card + G.cliqueNum := by
    have hsdiff : (N \ M_max.verts).card = N.card - 2 * M_max.pairs.card := by
      rw [Finset.card_sdiff_of_subset M_max.verts_subset, M_max.card_verts]
    have h2le := M_max.two_mul_card_le
    omega
  have hm₀_le_max : (N.card + 2 - G.cliqueNum) / 2 ≤ M_max.pairs.card := by omega
  rcases Finset.exists_subset_card_eq hm₀_le_max with ⟨P₀, hP₀_sub, hP₀_card⟩
  let M₀ : ComplMatchingOn G N := M_max.restrictPairs P₀ hP₀_sub
  have hcrit_nonE := critical_induce_orderedNonEdges_ge hcrit N M₀
  change 2 * ((P₀.card - (G.maxDegree + 1 - k)) * (N.card - P₀.card - (G.maxDegree + 1 - k))) ≤
    (orderedNonEdges G N).card at hcrit_nonE
  rw [hP₀_card] at hcrit_nonE
  have h_sum_edges := two_mul_neighborSet_edges_add_orderedNonEdges G v
  change 2 * (G.induce (G.neighborSet v)).edgeFinset.card + (orderedNonEdges G N).card =
    N.card * (N.card - 1) at h_sum_edges
  exact critical_sparsity_real_bound hΔ hω_ge1 hω_le_Δ1 hr_le_Δ hε0 h2ε_α hα1 hω hs_le_E (by omega)

end CriticalDensityLemma

/-! ## Lopsided Independent Systems of Representatives (Aharoni–Berger–Ziv) -/

section LopsidedISR

/-- An independent system of representatives of the first `r` parts `0, …, r - 1` of a partition
`part : W → Fin (r + 1)`. -/
def IsLowerISR {W : Type*} [DecidableEq W]
    (H : SimpleGraph W) {r : ℕ} (part : W → Fin (r + 1)) (R : Finset W) : Prop :=
  H.IsIndepSet (R : Set W) ∧
  (∀ x ∈ R, part x ≠ Fin.last r) ∧
  (∀ i : Fin r, (R.filter (fun x => part x = i.castSucc)).card = 1)

lemma IsLowerISR.part_injOn {W : Type*} [DecidableEq W]
    {H : SimpleGraph W} {r : ℕ} {part : W → Fin (r + 1)} {R : Finset W}
    (hR : IsLowerISR H part R) {x y : W} (hx : x ∈ R) (hy : y ∈ R) (hp : part x = part y) :
    x = y := by
  have hx_ne : part x ≠ Fin.last r := hR.2.1 x hx
  let i : Fin r := (part x).castPred hx_ne
  have hi_eq : i.castSucc = part x := Fin.castSucc_castPred (part x) hx_ne
  have hx_f : x ∈ R.filter (fun z => part z = i.castSucc) :=
    Finset.mem_filter.mpr ⟨hx, hi_eq.symm⟩
  have hy_f : y ∈ R.filter (fun z => part z = i.castSucc) :=
    Finset.mem_filter.mpr ⟨hy, hp.symm.trans hi_eq.symm⟩
  have h1 : (R.filter (fun z => part z = i.castSucc)).card ≤ 1 := le_of_eq (hR.2.2 i)
  exact Finset.card_le_one.mp h1 x hx_f y hy_f

lemma IsLowerISR.insert_erase {W : Type*} [DecidableEq W]
    {H : SimpleGraph W} {r : ℕ} {part : W → Fin (r + 1)} {R : Finset W}
    (hR : IsLowerISR H part R) {y w : W} (hy : y ∈ R) (hp : part w = part y)
    (hno_adj : ∀ z ∈ R, ¬ H.Adj w z) :
    IsLowerISR H part (insert w (R.erase y)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu v hv huv
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with rfl | hu_er <;>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hv) with rfl | hv_er
    · exact (huv rfl).elim
    · exact hno_adj v (Finset.mem_of_mem_erase hv_er)
    · exact fun hadj => hno_adj u (Finset.mem_of_mem_erase hu_er) (H.adj_symm hadj)
    · exact hR.1 (Finset.mem_of_mem_erase hu_er) (Finset.mem_of_mem_erase hv_er) huv
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx_er
    · rw [hp]; exact hR.2.1 y hy
    · exact hR.2.1 x (Finset.mem_of_mem_erase hx_er)
  · intro i
    by_cases hpi : part y = i.castSucc
    · have h_eq : (insert w (R.erase y)).filter (fun x => part x = i.castSucc) = {w} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | ⟨hzy, hzR⟩, hzp⟩
          · rfl
          · exfalso; exact hzy (hR.part_injOn hzR hy (hzp.trans hpi.symm))
        · rintro rfl
          exact ⟨Or.inl rfl, hp.trans hpi⟩
      rw [h_eq, Finset.card_singleton]
    · have h_eq : (insert w (R.erase y)).filter (fun x => part x = i.castSucc) =
          R.filter (fun x => part x = i.castSucc) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨_, hzR⟩, hzp⟩
          · exfalso; exact hpi (hp.symm.trans hzp)
          · exact ⟨hzR, hzp⟩
        · rintro ⟨hzR, hzp⟩
          refine ⟨Or.inr ⟨fun hzy => hpi (hzy ▸ hzp), hzR⟩, hzp⟩
      rw [h_eq, hR.2.2 i]

/-- Aharoni–Berger–Ziv augmenting chain of length `m ≥ 1` (`easyreed.tex`, Lemma A.5). -/
private structure ABZChain {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {r : ℕ}
    (part : W → Fin (r + 1)) (v₀ : W) (m : ℕ) where
  hm : 1 ≤ m
  x : Fin m → W
  R : Fin m → Finset W
  x_zero : x ⟨0, hm⟩ = v₀
  is_isr : ∀ j : Fin m, IsLowerISR H part (R j)
  y_nonempty : ∀ j : Fin m, (R j ∩ H.neighborFinset (x j)).Nonempty
  compat : ∀ (l j : Fin m), l.1 < j.1 →
    R j ∩ H.neighborFinset (x l) = R l ∩ H.neighborFinset (x l)
  x_part : ∀ j : Fin m, 0 < j.1 →
    ∃ l : Fin m, l.1 < j.1 ∧ ∃ y ∈ R l ∩ H.neighborFinset (x l), part (x j) = part y
  x_no_adj_x : ∀ (l j : Fin m), l.1 < j.1 → ¬ H.Adj (x j) (x l)
  x_no_adj_y : ∀ (l j : Fin m), l.1 < j.1 →
    ∀ y ∈ R l ∩ H.neighborFinset (x l), ¬ H.Adj (x j) y
  minimal : ∀ (j : Fin m) (R' : Finset W), IsLowerISR H part R' →
    (∀ l : Fin m, l.1 < j.1 → R' ∩ H.neighborFinset (x l) = R l ∩ H.neighborFinset (x l)) →
    (R j ∩ H.neighborFinset (x j)).card ≤ (R' ∩ H.neighborFinset (x j)).card

private def ABZChain.Y' {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {r : ℕ}
    {part : W → Fin (r + 1)} {v₀ : W} {m : ℕ}
    (C : ABZChain H part v₀ m) (j : Fin m) : Finset W :=
  C.R j ∩ H.neighborFinset (C.x j)

private def ABZChain.X {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {r : ℕ}
    {part : W → Fin (r + 1)} {v₀ : W} {m : ℕ}
    (C : ABZChain H part v₀ m) : Finset W :=
  Finset.univ.image C.x

private def ABZChain.Y {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {r : ℕ}
    {part : W → Fin (r + 1)} {v₀ : W} {m : ℕ}
    (C : ABZChain H part v₀ m) : Finset W :=
  Finset.univ.biUnion C.Y'

private lemma ABZChain.Y'_subset_last {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {r : ℕ}
    {part : W → Fin (r + 1)} {v₀ : W} {m : ℕ}
    (C : ABZChain H part v₀ m) (j : Fin m) :
    C.Y' j ⊆ C.R ⟨m - 1, Nat.sub_lt C.hm Nat.one_pos⟩ := by
  let j_last : Fin m := ⟨m - 1, Nat.sub_lt C.hm Nat.one_pos⟩
  rcases Nat.eq_or_lt_of_le (Nat.le_sub_one_of_lt j.2) with heq | hlt
  · have hj : j = j_last := Fin.ext heq
    rw [hj]; exact Finset.inter_subset_left
  · unfold ABZChain.Y'
    rw [← C.compat j j_last hlt]
    exact Finset.inter_subset_left

private lemma ABZChain.Y_subset_last {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {r : ℕ}
    {part : W → Fin (r + 1)} {v₀ : W} {m : ℕ}
    (C : ABZChain H part v₀ m) :
    C.Y ⊆ C.R ⟨m - 1, Nat.sub_lt C.hm Nat.one_pos⟩ := by
  intro y hy
  rcases Finset.mem_biUnion.mp hy with ⟨j, _, hyj⟩
  exact C.Y'_subset_last j hyj

private lemma ABZChain.disjoint_Y' {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {r : ℕ}
    {part : W → Fin (r + 1)} {v₀ : W} {m : ℕ}
    (C : ABZChain H part v₀ m) {l j : Fin m} (hlj : l ≠ j) :
    Disjoint (C.Y' l) (C.Y' j) := by
  rw [Finset.disjoint_left]
  intro y hyl hyj
  rcases lt_trichotomy l.1 j.1 with hlt | heq | hgt
  · have hadj : H.Adj (C.x j) y := (H.mem_neighborFinset (C.x j) y).mp (Finset.mem_inter.mp hyj).2
    exact C.x_no_adj_y l j hlt y hyl hadj
  · exact hlj (Fin.ext heq)
  · have hadj : H.Adj (C.x l) y := (H.mem_neighborFinset (C.x l) y).mp (Finset.mem_inter.mp hyl).2
    exact C.x_no_adj_y j l hgt y hyj hadj

private lemma ABZChain.x_injective {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {r : ℕ}
    {part : W → Fin (r + 1)} {v₀ : W} {m : ℕ}
    (C : ABZChain H part v₀ m) : Function.Injective C.x := by
  intro l j heq
  rcases lt_trichotomy l.1 j.1 with hlt | hval | hgt
  · exfalso
    rcases C.y_nonempty l with ⟨y, hyl⟩
    have hadj : H.Adj (C.x l) y := (H.mem_neighborFinset (C.x l) y).mp (Finset.mem_inter.mp hyl).2
    rw [heq] at hadj
    exact C.x_no_adj_y l j hlt y hyl hadj
  · exact Fin.ext hval
  · exfalso
    rcases C.y_nonempty j with ⟨y, hyj⟩
    have hadj : H.Adj (C.x j) y := (H.mem_neighborFinset (C.x j) y).mp (Finset.mem_inter.mp hyj).2
    rw [← heq] at hadj
    exact C.x_no_adj_y j l hgt y hyj hadj

private lemma ABZChain.card_X_le_card_Y {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {r : ℕ}
    {part : W → Fin (r + 1)} {v₀ : W} {m : ℕ}
    (C : ABZChain H part v₀ m) : C.X.card = m ∧ m ≤ C.Y.card := by
  have hX : C.X.card = m := by
    unfold ABZChain.X
    rw [Finset.card_image_of_injective _ C.x_injective, Finset.card_univ, Fintype.card_fin]
  have hY : m ≤ C.Y.card := by
    unfold ABZChain.Y
    rw [Finset.card_biUnion (fun l _ j _ hlj => C.disjoint_Y' hlj)]
    calc
      m = ∑ _j : Fin m, 1 := by simp
      _ ≤ ∑ j : Fin m, (C.Y' j).card :=
          Finset.sum_le_sum fun j _ => Finset.card_pos.mpr (C.y_nonempty j)
  exact ⟨hX, hY⟩

private lemma ABZChain.disjoint_X_Y {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {r : ℕ}
    {part : W → Fin (r + 1)} {v₀ : W} {m : ℕ}
    (C : ABZChain H part v₀ m) : Disjoint C.X C.Y := by
  rw [Finset.disjoint_left]
  intro z hzX hzY
  rcases Finset.mem_image.mp hzX with ⟨i, _, rfl⟩
  rcases Finset.mem_biUnion.mp hzY with ⟨j, _, hzj⟩
  have hadj : H.Adj (C.x j) (C.x i) :=
    (H.mem_neighborFinset (C.x j) (C.x i)).mp (Finset.mem_inter.mp hzj).2
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · exact C.x_no_adj_x i j hlt hadj
  · rw [Fin.ext heq] at hadj
    exact H.loopless.irrefl _ hadj
  · exact C.x_no_adj_x j i hgt (H.adj_symm hadj)

/-- Extending an `ABZChain` by one step when `C.X ∪ C.Y` does not totally dominate
`V_{I(C.Y)} ∪ {v₀}`. -/
private lemma ABZChain.extend {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {r : ℕ}
    {part : W → Fin (r + 1)} {v₀ : W} {m : ℕ}
    (C : ABZChain H part v₀ m)
    {w : W} (hw_part : ∃ y ∈ C.Y, part w = part y)
    (hw_noadj : ∀ z ∈ C.X ∪ C.Y, ¬ H.Adj w z) :
    Nonempty (ABZChain H part v₀ (m + 1)) := by
  open Classical in
  let Cand : Finset (Finset W) :=
    (Finset.univ : Finset (Finset W)).filter (fun R' =>
      IsLowerISR H part R' ∧ ∀ l : Fin m, R' ∩ H.neighborFinset (C.x l) = C.Y' l)
  let j_last : Fin m := ⟨m - 1, Nat.sub_lt C.hm Nat.one_pos⟩
  have hlast_mem : C.R j_last ∈ Cand := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.is_isr j_last, fun l => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_sub_one_of_lt l.2) with heq | hlt
    · have hl : l = j_last := Fin.ext heq
      rw [hl]; rfl
    · exact C.compat l j_last hlt
  rcases Finset.exists_min_image Cand (fun R' => (R' ∩ H.neighborFinset w).card)
    ⟨C.R j_last, hlast_mem⟩ with ⟨R_new, hR_new_mem, hR_new_min⟩
  rcases (Finset.mem_filter.mp hR_new_mem).2 with ⟨hR_new_isr, hR_new_compat⟩
  have hY'_new_ne : (R_new ∩ H.neighborFinset w).Nonempty := by
    by_contra hnot_ne
    have hemp : R_new ∩ H.neighborFinset w = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnot_ne
    rcases hw_part with ⟨y, hyY, hpw⟩
    rcases Finset.mem_biUnion.mp hyY with ⟨j, _, hy_j⟩
    have hy_Rnew : y ∈ R_new := by
      have : y ∈ R_new ∩ H.neighborFinset (C.x j) := (hR_new_compat j).symm ▸ hy_j
      exact (Finset.mem_inter.mp this).1
    have hw_noadj_Rnew : ∀ z ∈ R_new, ¬ H.Adj w z := by
      intro z hz hadj
      have : z ∈ R_new ∩ H.neighborFinset w :=
        Finset.mem_inter.mpr ⟨hz, (H.mem_neighborFinset w z).mpr hadj⟩
      rw [hemp] at this
      exact Finset.notMem_empty z this
    let R_swap : Finset W := insert w (R_new.erase y)
    have hR_swap_isr : IsLowerISR H part R_swap :=
      hR_new_isr.insert_erase hy_Rnew hpw hw_noadj_Rnew
    have hR_swap_lt_j : ∀ l : Fin m, l.1 < j.1 →
        R_swap ∩ H.neighborFinset (C.x l) = C.Y' l := by
      intro l hlt
      have hw_not_l : w ∉ H.neighborFinset (C.x l) := by
        intro hmem
        have hadj : H.Adj w (C.x l) := H.adj_symm ((H.mem_neighborFinset (C.x l) w).mp hmem)
        exact hw_noadj (C.x l)
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩)) hadj
      have hy_not_l : y ∉ H.neighborFinset (C.x l) := by
        intro hmem
        have hy_l : y ∈ C.Y' l := by
          rw [← hR_new_compat l]
          exact Finset.mem_inter.mpr ⟨hy_Rnew, hmem⟩
        exact Finset.disjoint_left.mp (C.disjoint_Y' (Fin.ne_of_lt hlt)) hy_l hy_j
      have heq_inter : R_swap ∩ H.neighborFinset (C.x l) = R_new ∩ H.neighborFinset (C.x l) := by
        ext z
        simp only [R_swap, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨_, hzR⟩, hzN⟩
          · exact (hw_not_l hzN).elim
          · exact ⟨hzR, hzN⟩
        · rintro ⟨hzR, hzN⟩
          exact ⟨Or.inr ⟨fun hzy => hy_not_l (hzy ▸ hzN), hzR⟩, hzN⟩
      rw [heq_inter, hR_new_compat l]
    have hw_not_j : w ∉ H.neighborFinset (C.x j) := by
      intro hmem
      have hadj : H.Adj w (C.x j) := H.adj_symm ((H.mem_neighborFinset (C.x j) w).mp hmem)
      exact hw_noadj (C.x j)
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)) hadj
    have hR_swap_at_j : R_swap ∩ H.neighborFinset (C.x j) = (C.Y' j).erase y := by
      rw [← hR_new_compat j]
      ext z
      simp only [R_swap, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hzy, hzR⟩, hzN⟩
        · exact (hw_not_j hzN).elim
        · exact ⟨hzy, hzR, hzN⟩
      · rintro ⟨hzy, hzR, hzN⟩
        exact ⟨Or.inr ⟨hzy, hzR⟩, hzN⟩
    have hmin_j := C.minimal j R_swap hR_swap_isr hR_swap_lt_j
    change (C.Y' j).card ≤ (R_swap ∩ H.neighborFinset (C.x j)).card at hmin_j
    rw [hR_swap_at_j, Finset.card_erase_of_mem hy_j] at hmin_j
    have hpos_j : 1 ≤ (C.Y' j).card := Finset.card_pos.mpr ⟨y, hy_j⟩
    omega
  let x' : Fin (m + 1) → W := fun i =>
    if hi : i.1 < m then C.x ⟨i.1, hi⟩ else w
  let R' : Fin (m + 1) → Finset W := fun i =>
    if hi : i.1 < m then C.R ⟨i.1, hi⟩ else R_new
  have hm_pos : 0 < m := C.hm
  have hN_pos : ∀ (k : Fin (m + 1)) (hk : k.1 < m),
      H.neighborFinset (x' k) = H.neighborFinset (C.x ⟨k.1, hk⟩) := by
    intro k hk
    ext z; simp only [SimpleGraph.mem_neighborFinset, x', hk, ↓reduceDIte]
  have hN_neg : ∀ (k : Fin (m + 1)) (hk : ¬ k.1 < m),
      H.neighborFinset (x' k) = H.neighborFinset w := by
    intro k hk
    ext z; simp only [SimpleGraph.mem_neighborFinset, x', hk, ↓reduceDIte]
  have hR_pos : ∀ (k : Fin (m + 1)) (hk : k.1 < m), R' k = C.R ⟨k.1, hk⟩ := by
    intro k hk; simp only [R', hk, ↓reduceDIte]
  have hR_neg : ∀ (k : Fin (m + 1)) (hk : ¬ k.1 < m), R' k = R_new := by
    intro k hk; simp only [R', hk, ↓reduceDIte]
  refine ⟨{
    hm := Nat.le_add_left 1 m
    x := x'
    R := R'
    x_zero := by
      simp only [x', hm_pos, ↓reduceDIte]
      exact C.x_zero
    is_isr := fun i => by
      by_cases hi : i.1 < m
      · rw [hR_pos i hi]; exact C.is_isr ⟨i.1, hi⟩
      · rw [hR_neg i hi]; exact hR_new_isr
    y_nonempty := fun i => by
      by_cases hi : i.1 < m
      · rw [hR_pos i hi, hN_pos i hi]; exact C.y_nonempty ⟨i.1, hi⟩
      · rw [hR_neg i hi, hN_neg i hi]; exact hY'_new_ne
    compat := fun l j hlt => by
      have hl : l.1 < m := Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ j.2)
      rw [hN_pos l hl, hR_pos l hl]
      by_cases hj : j.1 < m
      · rw [hR_pos j hj]; exact C.compat ⟨l.1, hl⟩ ⟨j.1, hj⟩ hlt
      · rw [hR_neg j hj]; exact hR_new_compat ⟨l.1, hl⟩
    x_part := fun j hj_pos => by
      by_cases hj : j.1 < m
      · simp only [x', hj, ↓reduceDIte]
        rcases C.x_part ⟨j.1, hj⟩ hj_pos with ⟨l, hlt, y, hyl, hp⟩
        let l' : Fin (m + 1) := ⟨l.1, Nat.lt_succ_of_lt l.2⟩
        refine ⟨l', hlt, ?_⟩
        rw [hR_pos l' l.2, hN_pos l' l.2]
        exact ⟨y, hyl, hp⟩
      · simp only [x', hj, ↓reduceDIte]
        have hj_eq : j.1 = m := by have := j.2; omega
        rcases hw_part with ⟨y, hyY, hpw⟩
        rcases Finset.mem_biUnion.mp hyY with ⟨l, _, hyl⟩
        let l' : Fin (m + 1) := ⟨l.1, Nat.lt_succ_of_lt l.2⟩
        have hlt' : l'.1 < j.1 := by
          have := l.2; dsimp only [l']; omega
        refine ⟨l', hlt', ?_⟩
        rw [hR_pos l' l.2, hN_pos l' l.2]
        exact ⟨y, hyl, hpw⟩
    x_no_adj_x := fun l j hlt => by
      have hl : l.1 < m := Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ j.2)
      by_cases hj : j.1 < m
      · simp only [x', hl, hj, ↓reduceDIte]; exact C.x_no_adj_x ⟨l.1, hl⟩ ⟨j.1, hj⟩ hlt
      · simp only [x', hl, hj, ↓reduceDIte]
        exact hw_noadj (C.x ⟨l.1, hl⟩)
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨l.1, hl⟩, Finset.mem_univ _, rfl⟩))
    x_no_adj_y := fun l j hlt y hyl => by
      have hl : l.1 < m := Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ j.2)
      rw [hR_pos l hl, hN_pos l hl] at hyl
      by_cases hj : j.1 < m
      · simp only [x', hj, ↓reduceDIte]; exact C.x_no_adj_y ⟨l.1, hl⟩ ⟨j.1, hj⟩ hlt y hyl
      · simp only [x', hj, ↓reduceDIte]
        exact hw_noadj y
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨l.1, hl⟩, Finset.mem_univ _, hyl⟩))
    minimal := fun j R_cand h_isr h_cmp => by
      by_cases hj : j.1 < m
      · rw [hR_pos j hj, hN_pos j hj]
        refine C.minimal ⟨j.1, hj⟩ R_cand h_isr fun l hlt => ?_
        let l' : Fin (m + 1) := ⟨l.1, Nat.lt_succ_of_lt l.2⟩
        have h1 := h_cmp l' hlt
        rwa [hR_pos l' l.2, hN_pos l' l.2] at h1
      · rw [hR_neg j hj, hN_neg j hj]
        have hj_eq : j.1 = m := by have := j.2; omega
        have hmem_cand : R_cand ∈ Cand := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_isr, fun l => ?_⟩
          let l' : Fin (m + 1) := ⟨l.1, Nat.lt_succ_of_lt l.2⟩
          have hlt_m : l'.1 < j.1 := by
            have := l.2; dsimp only [l']; omega
          have h1 := h_cmp l' hlt_m
          rwa [hR_pos l' l.2, hN_pos l' l.2] at h1
        exact hR_new_min R_cand hmem_cand
  }⟩

/-- **Aharoni–Berger–Ziv Dominating-Obstruction Lemma** (`easyreed.tex`, Lemma A.5). -/
lemma aharoni_berger_ziv_isr_step {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {r : ℕ}
    (part : W → Fin (r + 1)) (v₀ : W)
    (h_exists_lower : ∃ R₀ : Finset W, IsLowerISR H part R₀)
    (h_no_full : ∀ R : Finset W, IsLowerISR H part R → (R ∩ H.neighborFinset v₀).Nonempty) :
    ∃ X Y : Finset W,
      Disjoint X Y ∧
      v₀ ∈ X ∧
      X.card ≤ Y.card ∧
      (∀ y ∈ Y, part y ≠ Fin.last r) ∧
      (∀ y₁ ∈ Y, ∀ y₂ ∈ Y, part y₁ = part y₂ → y₁ = y₂) ∧
      (∀ w : W, ((∃ y ∈ Y, part w = part y) ∨ w = v₀) → ∃ z ∈ X ∪ Y, H.Adj w z) := by
  open Classical in
  rcases h_exists_lower with ⟨R₀, hR₀⟩
  let AllISR : Finset (Finset W) :=
    (Finset.univ : Finset (Finset W)).filter (fun R' => IsLowerISR H part R')
  have hR₀_mem : R₀ ∈ AllISR := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR₀⟩
  rcases Finset.exists_min_image AllISR (fun R' => (R' ∩ H.neighborFinset v₀).card)
    ⟨R₀, hR₀_mem⟩ with ⟨R₁, hR₁_mem, hR₁_min⟩
  have hR₁_isr : IsLowerISR H part R₁ := (Finset.mem_filter.mp hR₁_mem).2
  let C₁ : ABZChain H part v₀ 1 :=
    { hm := le_refl 1
      x := fun _ => v₀
      R := fun _ => R₁
      x_zero := rfl
      is_isr := fun _ => hR₁_isr
      y_nonempty := fun _ => h_no_full R₁ hR₁_isr
      compat := fun l j hlt => by omega
      x_part := fun j hj => by omega
      x_no_adj_x := fun l j hlt => by omega
      x_no_adj_y := fun l j hlt => by omega
      minimal := fun _ R' hR' _ => hR₁_min R' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR'⟩) }
  suffices h_iter : ∀ (fuel m : ℕ), m + fuel = Fintype.card W + 1 →
      ABZChain H part v₀ m →
      ∃ X Y : Finset W,
        Disjoint X Y ∧
        v₀ ∈ X ∧
        X.card ≤ Y.card ∧
        (∀ y ∈ Y, part y ≠ Fin.last r) ∧
        (∀ y₁ ∈ Y, ∀ y₂ ∈ Y, part y₁ = part y₂ → y₁ = y₂) ∧
        (∀ w : W, ((∃ y ∈ Y, part w = part y) ∨ w = v₀) → ∃ z ∈ X ∪ Y, H.Adj w z) by
    exact h_iter (Fintype.card W) 1 (Nat.add_comm _ _) C₁
  intro fuel
  induction fuel with
  | zero =>
      intro m hm_eq C
      exfalso
      have hcard_Y : C.Y.card ≤ Fintype.card W := Finset.card_le_univ C.Y
      have hm_le_Y : m ≤ C.Y.card := C.card_X_le_card_Y.2
      omega
  | succ fuel ih =>
      intro m hm_eq C
      by_cases h_ext : ∃ w : W, (∃ y ∈ C.Y, part w = part y) ∧ (∀ z ∈ C.X ∪ C.Y, ¬ H.Adj w z)
      · rcases h_ext with ⟨w, hw_p, hw_na⟩
        rcases C.extend hw_p hw_na with ⟨C'⟩
        exact ih (m + 1) (by omega) C'
      · refine ⟨C.X, C.Y, C.disjoint_X_Y, ?_, ?_, ?_, ?_, ?_⟩
        · exact Finset.mem_image.mpr ⟨⟨0, C.hm⟩, Finset.mem_univ _, C.x_zero⟩
        · rw [C.card_X_le_card_Y.1]; exact C.card_X_le_card_Y.2
        · intro y hy
          exact (C.is_isr ⟨m - 1, Nat.sub_lt C.hm Nat.one_pos⟩).2.1 y (C.Y_subset_last hy)
        · intro y₁ hy₁ y₂ hy₂ hp
          exact (C.is_isr ⟨m - 1, Nat.sub_lt C.hm Nat.one_pos⟩).part_injOn
            (C.Y_subset_last hy₁) (C.Y_subset_last hy₂) hp
        · intro w hw
          rcases hw with hw_part | hw_eq
          · by_contra hno_z
            push Not at hno_z
            exact h_ext ⟨w, hw_part, hno_z⟩
          · rcases C.y_nonempty ⟨0, C.hm⟩ with ⟨y₀, hy₀⟩
            have hadj : H.Adj w y₀ := by
              rw [hw_eq, ← C.x_zero]
              exact (H.mem_neighborFinset _ y₀).mp (Finset.mem_inter.mp hy₀).2
            refine ⟨y₀, Finset.mem_union_right _ ?_, hadj⟩
            exact Finset.mem_biUnion.mpr ⟨⟨0, C.hm⟩, Finset.mem_univ _, hy₀⟩

/-- **Lopsided Degree ISR Theorem** (`easyreed.tex`, Theorem A.6):
Let `1 ≤ k` and let `H : SimpleGraph W` be partitioned into `r` independent sets by `part : W → Fin r`
(`∀ u v, H.Adj u v → part u ≠ part v`), with `V_part i := Finset.univ.filter (fun w => part w = i)`.
If every part satisfies `k < (V_part i).card` and every `w : W` satisfies
`H.degree w ≤ k` and `H.degree w ≤ (V_part (part w)).card - k`, then `H` admits an independent set
`R : Finset W` meeting each part `V_part i` in exactly one vertex. -/
theorem exists_isr_of_lopsided_part_degree {k : ℕ} (hk : 1 ≤ k) :
    ∀ (r : ℕ) {W : Type*} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj] (part : W → Fin r),
      (∀ u v : W, H.Adj u v → part u ≠ part v) →
      (∀ i : Fin r, k < (Finset.univ.filter (fun w : W => part w = i)).card) →
      (∀ w : W, H.degree w ≤ k ∧
        H.degree w ≤ (Finset.univ.filter (fun u : W => part u = part w)).card - k) →
      ∃ R : Finset W, H.IsIndepSet (R : Set W) ∧
        ∀ i : Fin r, (R.filter (fun w => part w = i)).card = 1 := by
  intro r
  induction r with
  | zero =>
      intro W _ _ H _ _ _ _ _
      exact ⟨∅, by simp, fun i => i.elim0⟩
  | succ r ih =>
      intro W _ _ H _ part hpart_indep hpart_gt hdeg
      let V_part : Fin (r + 1) → Finset W := fun i =>
        Finset.univ.filter (fun w : W => part w = i)
      -- Obtain a lower ISR `R₀` on `W' := {w : W // part w ≠ Fin.last r}`:
      let W' := {w : W // part w ≠ Fin.last r}
      let H' : SimpleGraph W' := H.induce {w : W | part w ≠ Fin.last r}
      let part' : W' → Fin r := fun w => (part w.1).castPred w.2
      have hpart'_indep : ∀ u v : W', H'.Adj u v → part' u ≠ part' v := by
        intro u v hadj heq
        have hp : part u.1 = part v.1 := by
          have := congrArg Fin.castSucc heq
          simpa only [part', Fin.castSucc_castPred] using this
        exact hpart_indep u.1 v.1 hadj hp
      have hV'_card : ∀ i : Fin r,
          (Finset.univ.filter (fun w : W' => part' w = i)).card = (V_part i.castSucc).card := by
        intro i
        refine Finset.card_bij (fun w _ => w.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
        · intro w hw
          have hp : part' w = i := (Finset.mem_filter.mp hw).2
          have hp1 : part w.1 = i.castSucc := by
            rw [← hp]; exact (Fin.castSucc_castPred (part w.1) w.2).symm
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1⟩
        · intro u hu
          have hp1 : part u = i.castSucc := (Finset.mem_filter.mp hu).2
          have hne_last : part u ≠ Fin.last r := by
            rw [hp1]; exact Fin.castSucc_ne_last i
          refine ⟨⟨u, hne_last⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          dsimp only [part']
          simp [hp1]
      have hpart'_gt : ∀ i : Fin r,
          k < (Finset.univ.filter (fun w : W' => part' w = i)).card := by
        intro i; rw [hV'_card i]; exact hpart_gt i.castSucc
      have hdeg' : ∀ w : W', H'.degree w ≤ k ∧
          H'.degree w ≤ (Finset.univ.filter (fun u : W' => part' u = part' w)).card - k := by
        intro w
        have hdeg_le : H'.degree w ≤ H.degree w.1 := by
          rw [← H'.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
          refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
          intro u hu
          exact (H.mem_neighborFinset w.1 u.1).mpr ((H'.mem_neighborFinset w u).mp hu)
        have hcard_eq :
            (Finset.univ.filter (fun u : W' => part' u = part' w)).card =
              (V_part (part w.1)).card := by
          rw [hV'_card (part' w)]
          dsimp only [part']
          rw [Fin.castSucc_castPred (part w.1) w.2]
        rw [hcard_eq]
        exact ⟨le_trans hdeg_le (hdeg w.1).1, le_trans hdeg_le (hdeg w.1).2⟩
      rcases ih H' part' hpart'_indep hpart'_gt hdeg' with ⟨R'_low, hR'_indep, hR'_one⟩
      let R₀ : Finset W := R'_low.image Subtype.val
      have hR₀_lower : IsLowerISR H part R₀ := by
        refine ⟨?_, ?_, ?_⟩
        · intro x hx y hy hxy
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨x', hx', rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨y', hy', rfl⟩
          exact hR'_indep hx' hy' (fun h => hxy (congrArg Subtype.val h))
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨x', _, rfl⟩
          exact x'.2
        · intro i
          refine Eq.trans (Finset.card_bij (fun (w : W') _ => w.1) ?_
            (fun _ _ _ _ h => Subtype.ext h) ?_).symm (hR'_one i)
          · intro w hw
            rcases Finset.mem_filter.mp hw with ⟨hwR, hpw⟩
            have hp1 : part w.1 = i.castSucc := by
              rw [← hpw]; exact (Fin.castSucc_castPred (part w.1) w.2).symm
            exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨w, hwR, rfl⟩, hp1⟩
          · intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hxR₀, hpx⟩
            rcases Finset.mem_image.mp hxR₀ with ⟨w, hwR, rfl⟩
            refine ⟨w, Finset.mem_filter.mpr ⟨hwR, ?_⟩, rfl⟩
            dsimp only [part']; simp [hpx]
      -- Pick any `v₀ ∈ V_part (Fin.last r)`:
      have hv₀_exists : (V_part (Fin.last r)).Nonempty :=
        Finset.card_pos.mp (lt_trans ( Nat.lt_of_lt_of_le Nat.zero_lt_one hk ) (hpart_gt (Fin.last r)))
      rcases hv₀_exists with ⟨v₀, hv₀_mem⟩
      have hv₀_part : part v₀ = Fin.last r := (Finset.mem_filter.mp hv₀_mem).2
      -- Either some lower ISR avoids `H.neighborFinset v₀`, or ABZ yields a degree-sum contradiction:
      open Classical in
      by_cases h_win : ∃ R : Finset W, IsLowerISR H part R ∧ (R ∩ H.neighborFinset v₀) = ∅
      · rcases h_win with ⟨R, hR_isr, hR_disj⟩
        refine ⟨insert v₀ R, ?_, ?_⟩
        · intro x hx y hy hxy
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
          rcases hx with rfl | hxR <;> rcases hy with rfl | hyR
          · exact (hxy rfl).elim
          · intro hadj
            have : y ∈ R ∩ H.neighborFinset x :=
              Finset.mem_inter.mpr ⟨hyR, (H.mem_neighborFinset x y).mpr hadj⟩
            rw [hR_disj] at this; exact Finset.notMem_empty y this
          · intro hadj
            have : x ∈ R ∩ H.neighborFinset y :=
              Finset.mem_inter.mpr ⟨hxR, (H.mem_neighborFinset y x).mpr (H.adj_symm hadj)⟩
            rw [hR_disj] at this; exact Finset.notMem_empty x this
          · exact hR_isr.1 hxR hyR hxy
        · intro i
          refine Fin.lastCases (motive := fun j => ((insert v₀ R).filter (fun w => part w = j)).card = 1)
            ?_ ?_ i
          · -- `i = Fin.last r`:
            have heq_last : (insert v₀ R).filter (fun w => part w = Fin.last r) = {v₀} := by
              ext z
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | hzR, hzp⟩
                · rfl
                · exact (hR_isr.2.1 z hzR hzp).elim
              · rintro rfl
                exact ⟨Or.inl rfl, hv₀_part⟩
            rw [heq_last, Finset.card_singleton]
          · -- `i = j.castSucc`:
            intro j
            have heq_low : (insert v₀ R).filter (fun w => part w = j.castSucc) =
                R.filter (fun w => part w = j.castSucc) := by
              ext z
              simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hzR, hzp⟩
                · exfalso; exact Fin.castSucc_ne_last j (hzp.symm.trans hv₀_part)
                · exact ⟨hzR, hzp⟩
              · rintro ⟨hzR, hzp⟩
                exact ⟨Or.inr hzR, hzp⟩
            rw [heq_low]; exact hR_isr.2.2 j
      · exfalso
        have h_no_full : ∀ R : Finset W, IsLowerISR H part R → (R ∩ H.neighborFinset v₀).Nonempty := by
          intro R hR
          by_contra hnot
          exact h_win ⟨R, hR, Finset.not_nonempty_iff_eq_empty.mp hnot⟩
        rcases aharoni_berger_ziv_isr_step H part v₀ ⟨R₀, hR₀_lower⟩ h_no_full with
          ⟨X, Y, hXY_disj, _, hXY_card, hY_not_last, hY_inj, h_dom⟩
        let U_low : Finset W := Y.biUnion (fun y => V_part (part y))
        let U : Finset W := insert v₀ U_low
        have hv₀_not_Ulow : v₀ ∉ U_low := by
          intro hmem
          rcases Finset.mem_biUnion.mp hmem with ⟨y, hyY, hv₀_y⟩
          have hp : part v₀ = part y := (Finset.mem_filter.mp hv₀_y).2
          exact hY_not_last y hyY (hp.symm.trans hv₀_part)
        have hUlow_card : U_low.card = ∑ y ∈ Y, (V_part (part y)).card := by
          dsimp only [U_low]
          rw [Finset.card_biUnion]
          intro y₁ hy₁ y₂ hy₂ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          have hp1 : part w = part y₁ := (Finset.mem_filter.mp hw1).2
          have hp2 : part w = part y₂ := (Finset.mem_filter.mp hw2).2
          exact hne (hY_inj y₁ hy₁ y₂ hy₂ (hp1.symm.trans hp2))
        have hU_card : U.card = 1 + ∑ y ∈ Y, (V_part (part y)).card := by
          dsimp only [U]
          rw [Finset.card_insert_of_notMem hv₀_not_Ulow, hUlow_card, Nat.add_comm]
        -- Every `w ∈ U` is adjacent to some `z ∈ X ∪ Y`:
        have hU_sub_nhbd : U ⊆ (X ∪ Y).biUnion (fun z => H.neighborFinset z) := by
          intro w hw
          have hcond : (∃ y ∈ Y, part w = part y) ∨ w = v₀ := by
            rcases Finset.mem_insert.mp hw with rfl | hw_low
            · exact Or.inr rfl
            · rcases Finset.mem_biUnion.mp hw_low with ⟨y, hyY, hwy⟩
              exact Or.inl ⟨y, hyY, (Finset.mem_filter.mp hwy).2⟩
          rcases h_dom w hcond with ⟨z, hz, hadj⟩
          exact Finset.mem_biUnion.mpr ⟨z, hz, (H.mem_neighborFinset z w).mpr (H.adj_symm hadj)⟩
        have h_dom_sum : U.card ≤ ∑ x ∈ X, H.degree x + ∑ y ∈ Y, H.degree y := by
          calc
            U.card ≤ ((X ∪ Y).biUnion (fun z => H.neighborFinset z)).card :=
              Finset.card_le_card hU_sub_nhbd
            _ ≤ ∑ z ∈ X ∪ Y, (H.neighborFinset z).card := Finset.card_biUnion_le
            _ = ∑ z ∈ X ∪ Y, H.degree z :=
              Finset.sum_congr rfl fun z _ => H.card_neighborFinset_eq_degree z
            _ = ∑ x ∈ X, H.degree x + ∑ y ∈ Y, H.degree y :=
              Finset.sum_union hXY_disj
        have hX_sum : ∑ x ∈ X, H.degree x ≤ Y.card * k := by
          calc
            ∑ x ∈ X, H.degree x ≤ ∑ _x ∈ X, k := Finset.sum_le_sum fun x _ => (hdeg x).1
            _ = X.card * k := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ Y.card * k := Nat.mul_le_mul_right k hXY_card
        have hY_sum : ∑ y ∈ Y, H.degree y ≤ ∑ y ∈ Y, ((V_part (part y)).card - k) :=
          Finset.sum_le_sum fun y _ => (hdeg y).2
        have hXY_le_V : Y.card * k + ∑ y ∈ Y, ((V_part (part y)).card - k) =
            ∑ y ∈ Y, (V_part (part y)).card := by
          have hkY : Y.card * k = ∑ _y ∈ Y, k := by rw [Finset.sum_const, smul_eq_mul]
          rw [hkY, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hgt_y : k < (V_part (part y)).card := hpart_gt (part y)
          omega
        omega

end LopsidedISR

/-! ## Hajnal's Lemma, Kostochka's Lemma, and King's Theorem -/

section KingsTheorem

/-- Common intersection `⋂_{C ∈ 𝒞} C` of a family `𝒞` of vertex subsets inside `[Fintype V]`. -/
def cliqueFamilyInter {V : Type*} [Fintype V] [DecidableEq V] (𝒞 : Finset (Finset V)) : Finset V :=
  Finset.univ.filter (fun v => ∀ C ∈ 𝒞, v ∈ C)

lemma mem_cliqueFamilyInter {V : Type*} [Fintype V] [DecidableEq V] {𝒞 : Finset (Finset V)} {v : V} :
    v ∈ cliqueFamilyInter 𝒞 ↔ ∀ C ∈ 𝒞, v ∈ C := by
  simp [cliqueFamilyInter]

lemma cliqueFamilyInter_singleton {V : Type*} [Fintype V] [DecidableEq V] (C : Finset V) :
    cliqueFamilyInter ({C} : Finset (Finset V)) = C := by
  ext v; simp [cliqueFamilyInter]

lemma cliqueFamilyInter_insert_empty {V : Type*} [Fintype V] [DecidableEq V] (C : Finset V) :
    cliqueFamilyInter (insert C (∅ : Finset (Finset V))) = C := by
  ext v; simp [cliqueFamilyInter]

lemma cliqueFamilyInter_insert {V : Type*} [Fintype V] [DecidableEq V]
    (C : Finset V) (𝒞 : Finset (Finset V)) :
    cliqueFamilyInter (insert C 𝒞) = C ∩ cliqueFamilyInter 𝒞 := by
  ext v
  simp only [cliqueFamilyInter, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_inter]
  constructor
  · intro h; exact ⟨h C (Or.inl rfl), fun C' hC' => h C' (Or.inr hC')⟩
  · rintro ⟨hC, h𝒞⟩ C' (rfl | hC')
    · exact hC
    · exact h𝒞 C' hC'

/-- **Hajnal's Lemma** (Hajnal 1965; `easyreed.tex`, Lemma A.2):
For any nonempty collection `𝒞` of maximum cliques of `G`,
`2 * G.cliqueNum ≤ (cliqueFamilyInter 𝒞).card + (𝒞.biUnion id).card`. -/
theorem hajnal_maxClique_inter_union_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (𝒞 : Finset (Finset V)) (h𝒞_ne : 𝒞.Nonempty)
    (h𝒞_max : ∀ C ∈ 𝒞, G.IsNClique G.cliqueNum C) :
    2 * G.cliqueNum ≤ (cliqueFamilyInter 𝒞).card + (𝒞.biUnion id).card := by
  induction 𝒞 using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty h𝒞_ne).elim
  | @insert C 𝒞' hC_not ih =>
      rcases 𝒞'.eq_empty_or_nonempty with rfl | h𝒞'_ne
      · rw [cliqueFamilyInter_insert_empty, Finset.biUnion_insert, Finset.biUnion_empty,
          Finset.union_empty, id_eq]
        have hcard : C.card = G.cliqueNum := (h𝒞_max C (Finset.mem_insert_self C ∅)).card_eq
        omega
      · have hC_cl := h𝒞_max C (Finset.mem_insert_self C 𝒞')
        have h𝒞'_max : ∀ C' ∈ 𝒞', G.IsNClique G.cliqueNum C' := fun C' hC' =>
          h𝒞_max C' (Finset.mem_insert_of_mem hC')
        let F' := cliqueFamilyInter 𝒞'
        let D' := 𝒞'.biUnion id
        have h_ih : 2 * G.cliqueNum ≤ F'.card + D'.card := ih h𝒞'_ne h𝒞'_max
        let A := F' \ C
        let B := C \ D'
        have hF_card : (cliqueFamilyInter (insert C 𝒞')).card + A.card = F'.card := by
          rw [cliqueFamilyInter_insert, Finset.inter_comm]
          exact Finset.card_inter_add_card_sdiff F' C
        have hD_card : ((insert C 𝒞').biUnion id).card = D'.card + B.card := by
          rw [Finset.biUnion_insert, id_eq, Finset.union_comm]
          have : D' ∪ C = D' ∪ B := by
            ext x; simp only [B, Finset.mem_union, Finset.mem_sdiff]; tauto
          have hdisj : Disjoint D' B := Finset.disjoint_sdiff
          rw [this, Finset.card_union_of_disjoint hdisj]
        rcases le_or_gt A.card B.card with hAB | hBA
        · omega
        · -- Otherwise `(C ∩ D') ∪ (F' \ C)` is a clique of size `> G.cliqueNum`, contradiction!
          exfalso
          let K : Finset V := (C ∩ D') ∪ A
          have hdisj_K : Disjoint (C ∩ D') A := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
          have hCD'_B : (C ∩ D').card + B.card = C.card := Finset.card_inter_add_card_sdiff C D'
          have hK_card : G.cliqueNum < K.card := by
            have hCc : C.card = G.cliqueNum := hC_cl.card_eq
            have hK_eq : K.card = (C ∩ D').card + A.card := Finset.card_union_of_disjoint hdisj_K
            omega
          have hK_clique : G.IsClique (K : Set V) := by
            intro x hx y hy hxy
            simp only [K, Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
            rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2
            · exact hC_cl.isClique (Finset.mem_inter.mp hx1).1 (Finset.mem_inter.mp hy1).1 hxy
            · rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp hx1).2 with ⟨C₁, hC₁, hxC₁⟩
              have hyC₁ : y ∈ C₁ := (mem_cliqueFamilyInter.mp (Finset.mem_sdiff.mp hy2).1) C₁ hC₁
              exact (h𝒞'_max C₁ hC₁).isClique hxC₁ hyC₁ hxy
            · rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp hy1).2 with ⟨C₁, hC₁, hyC₁⟩
              have hxC₁ : x ∈ C₁ := (mem_cliqueFamilyInter.mp (Finset.mem_sdiff.mp hx2).1) C₁ hC₁
              exact (h𝒞'_max C₁ hC₁).isClique hxC₁ hyC₁ hxy
            · rcases h𝒞'_ne with ⟨C₁, hC₁⟩
              have hxC₁ : x ∈ C₁ := (mem_cliqueFamilyInter.mp (Finset.mem_sdiff.mp hx2).1) C₁ hC₁
              have hyC₁ : y ∈ C₁ := (mem_cliqueFamilyInter.mp (Finset.mem_sdiff.mp hy2).1) C₁ hC₁
              exact (h𝒞'_max C₁ hC₁).isClique hxC₁ hyC₁ hxy
          have hle := hK_clique.card_le_cliqueNum
          omega

/-- Any two intersecting maximum cliques intersect in at least `2 * ω(G) - (Δ(G) + 1)` vertices. -/
lemma card_inter_maxCliques_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C₁ C₂ : Finset V}
    (h1 : G.IsNClique G.cliqueNum C₁) (h2 : G.IsNClique G.cliqueNum C₂)
    (h_inter : (C₁ ∩ C₂).Nonempty) :
    2 * G.cliqueNum - (G.maxDegree + 1) ≤ (C₁ ∩ C₂).card := by
  rcases h_inter with ⟨x, hx⟩
  rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
  have hunion_sub : (C₁ ∪ C₂).erase x ⊆ G.neighborFinset x := by
    intro y hy
    rcases Finset.mem_erase.mp hy with ⟨hyx, hy_u⟩
    rw [G.mem_neighborFinset]
    rcases Finset.mem_union.mp hy_u with hy1 | hy2
    · exact h1.isClique hx1 hy1 hyx.symm
    · exact h2.isClique hx2 hy2 hyx.symm
  have hx_u : x ∈ C₁ ∪ C₂ := Finset.mem_union_left _ hx1
  have hunion_le : (C₁ ∪ C₂).card ≤ G.maxDegree + 1 := by
    have hcard_er := Finset.card_erase_of_mem hx_u
    have hpos : 1 ≤ (C₁ ∪ C₂).card := Finset.card_pos.mpr ⟨x, hx_u⟩
    have hle := Finset.card_le_card hunion_sub
    rw [G.card_neighborFinset_eq_degree x] at hle
    have hdeg := G.degree_le_maxDegree x
    omega
  have hsum := Finset.card_union_add_card_inter C₁ C₂
  rw [h1.card_eq, h2.card_eq] at hsum
  omega

/-- **Kostochka's Transitivity & Core Lemma** (Kostochka 1980; `easyreed.tex`, Lemma A.3):
When `2 * (G.maxDegree + 1) < 3 * G.cliqueNum`, maximum-clique intersection is transitive, and every
nonempty pairwise-intersecting family `𝒞` of maximum cliques satisfies `(cliqueFamilyInter 𝒞).Nonempty`,
`(𝒞.biUnion id).card ≤ G.maxDegree + 1`, and
`2 * G.cliqueNum - (G.maxDegree + 1) ≤ (cliqueFamilyInter 𝒞).card`. -/
theorem kostochka_maxClique_inter_trans {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : 2 * (G.maxDegree + 1) < 3 * G.cliqueNum)
    {C₁ C₂ C₃ : Finset V}
    (h1 : G.IsNClique G.cliqueNum C₁) (h2 : G.IsNClique G.cliqueNum C₂)
    (h3c : G.IsNClique G.cliqueNum C₃)
    (h12 : (C₁ ∩ C₂).Nonempty) (h23 : (C₂ ∩ C₃).Nonempty) :
    (C₁ ∩ C₃).Nonempty := by
  have hcard12 := card_inter_maxCliques_ge G h1 h2 h12
  have hcard23 := card_inter_maxCliques_ge G h2 h3c h23
  have hsub : (C₁ ∩ C₂) ∪ (C₂ ∩ C₃) ⊆ C₂ :=
    Finset.union_subset Finset.inter_subset_right Finset.inter_subset_left
  have hunion_le : ((C₁ ∩ C₂) ∪ (C₂ ∩ C₃)).card ≤ G.cliqueNum := by
    rw [← h2.card_eq]; exact Finset.card_le_card hsub
  have hsum := Finset.card_union_add_card_inter (C₁ ∩ C₂) (C₂ ∩ C₃)
  have hpos : 1 ≤ ((C₁ ∩ C₂) ∩ (C₂ ∩ C₃)).card := by omega
  rcases Finset.card_pos.mp hpos with ⟨x, hx⟩
  exact ⟨x, Finset.mem_inter.mpr
    ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1,
     (Finset.mem_inter.mp (Finset.mem_inter.mp hx).2).2⟩⟩

lemma kostochka_maxClique_family_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : 2 * (G.maxDegree + 1) < 3 * G.cliqueNum)
    (𝒞 : Finset (Finset V)) (h𝒞_ne : 𝒞.Nonempty)
    (h𝒞_max : ∀ C ∈ 𝒞, G.IsNClique G.cliqueNum C)
    (h𝒞_pw : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, (C₁ ∩ C₂).Nonempty) :
    (cliqueFamilyInter 𝒞).Nonempty ∧
    (𝒞.biUnion id).card ≤ G.maxDegree + 1 ∧
    2 * G.cliqueNum - (G.maxDegree + 1) ≤ (cliqueFamilyInter 𝒞).card := by
  induction 𝒞 using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty h𝒞_ne).elim
  | @insert C 𝒞' _ ih =>
      have hC_max : G.IsNClique G.cliqueNum C := h𝒞_max C (Finset.mem_insert_self C 𝒞')
      rcases 𝒞'.eq_empty_or_nonempty with rfl | h𝒞'_ne
      · rw [cliqueFamilyInter_insert_empty, Finset.biUnion_insert, Finset.biUnion_empty,
          Finset.union_empty, id_eq]
        have hne_C : C.Nonempty := Finset.card_pos.mp (by rw [hC_max.card_eq]; omega)
        rcases hne_C with ⟨x, hxC⟩
        have hsub : C.erase x ⊆ G.neighborFinset x := by
          intro y hy
          rcases Finset.mem_erase.mp hy with ⟨hyx, hyC⟩
          exact (G.mem_neighborFinset x y).mpr (hC_max.isClique hxC hyC hyx.symm)
        have hC_le : C.card ≤ G.maxDegree + 1 := by
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hxC, G.card_neighborFinset_eq_degree x] at h1
          have h2 := G.degree_le_maxDegree x
          have h3' : 1 ≤ C.card := Finset.card_pos.mpr ⟨x, hxC⟩
          omega
        refine ⟨⟨x, hxC⟩, hC_le, ?_⟩
        rw [hC_max.card_eq] at hC_le ⊢
        omega
      · have h𝒞'_max : ∀ C' ∈ 𝒞', G.IsNClique G.cliqueNum C' := fun C' hC' =>
          h𝒞_max C' (Finset.mem_insert_of_mem hC')
        have h𝒞'_pw : ∀ C₁ ∈ 𝒞', ∀ C₂ ∈ 𝒞', (C₁ ∩ C₂).Nonempty := fun C₁ h1 C₂ h2 =>
          h𝒞_pw C₁ (Finset.mem_insert_of_mem h1) C₂ (Finset.mem_insert_of_mem h2)
        rcases ih h𝒞'_ne h𝒞'_max h𝒞'_pw with ⟨_, _, hF'_ge⟩
        rcases h𝒞'_ne with ⟨C₁, hC₁⟩
        have hC₁_max : G.IsNClique G.cliqueNum C₁ := h𝒞'_max C₁ hC₁
        have hCC₁_ne : (C ∩ C₁).Nonempty :=
          h𝒞_pw C (Finset.mem_insert_self C 𝒞') C₁ (Finset.mem_insert_of_mem hC₁)
        have hCC₁_ge := card_inter_maxCliques_ge G hC_max hC₁_max hCC₁_ne
        have hsub_C₁ : cliqueFamilyInter 𝒞' ∪ (C ∩ C₁) ⊆ C₁ := by
          refine Finset.union_subset ?_ Finset.inter_subset_right
          intro x hx; exact (mem_cliqueFamilyInter.mp hx) C₁ hC₁
        have hunion_le : (cliqueFamilyInter 𝒞' ∪ (C ∩ C₁)).card ≤ G.cliqueNum := by
          rw [← hC₁_max.card_eq]; exact Finset.card_le_card hsub_C₁
        have hsum := Finset.card_union_add_card_inter (cliqueFamilyInter 𝒞') (C ∩ C₁)
        have hpos : 1 ≤ (cliqueFamilyInter 𝒞' ∩ (C ∩ C₁)).card := by omega
        rcases Finset.card_pos.mp hpos with ⟨z, hz⟩
        have hz_F : z ∈ cliqueFamilyInter (insert C 𝒞') := by
          rw [cliqueFamilyInter_insert]
          exact Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hz).2).1, (Finset.mem_inter.mp hz).1⟩
        have hz_D : z ∈ (insert C 𝒞').biUnion id :=
          Finset.mem_biUnion.mpr ⟨C, Finset.mem_insert_self C 𝒞',
            (Finset.mem_inter.mp (Finset.mem_inter.mp hz).2).1⟩
        have hD_sub : ((insert C 𝒞').biUnion id).erase z ⊆ G.neighborFinset z := by
          intro y hy
          rcases Finset.mem_erase.mp hy with ⟨hyz, hyD⟩
          rcases Finset.mem_biUnion.mp hyD with ⟨C₂, hC₂, hyC₂⟩
          have hzC₂ : z ∈ C₂ := (mem_cliqueFamilyInter.mp hz_F) C₂ hC₂
          exact (G.mem_neighborFinset z y).mpr ((h𝒞_max C₂ hC₂).isClique hzC₂ hyC₂ hyz.symm)
        have hD_le : ((insert C 𝒞').biUnion id).card ≤ G.maxDegree + 1 := by
          have h1 := Finset.card_le_card hD_sub
          rw [Finset.card_erase_of_mem hz_D, G.card_neighborFinset_eq_degree z] at h1
          have h2 := G.degree_le_maxDegree z
          have h3' : 1 ≤ ((insert C 𝒞').biUnion id).card := Finset.card_pos.mpr ⟨z, hz_D⟩
          omega
        have hhaj := hajnal_maxClique_inter_union_card G (insert C 𝒞')
          ⟨C, Finset.mem_insert_self C 𝒞'⟩ h𝒞_max
        refine ⟨⟨z, hz_F⟩, hD_le, by omega⟩

/-- **King's Maximum-Clique Transversal Theorem** (King, *Bull. London Math. Soc.* 43:579–583, 2011;
King–Reed, `arXiv:1211.1410`, Theorem 3 / Appendix A.2):
Every finite simple graph `G` satisfying `2 * (G.maxDegree + 1) < 3 * G.cliqueNum` contains an
independent set `I : Finset V` intersecting every maximum clique of `G`. -/
theorem exists_indepSet_hitting_maxCliques {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : 2 * (G.maxDegree + 1) < 3 * G.cliqueNum) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧
      ∀ C : Finset V, G.IsNClique G.cliqueNum C → (C ∩ I).Nonempty := by
  open Classical in
  have hω_pos : 1 ≤ G.cliqueNum := by omega
  rcases G.exists_isNClique_cliqueNum with ⟨C_wit, hC_wit⟩
  rcases Finset.card_pos.mp (by rw [hC_wit.card_eq]; exact hω_pos) with ⟨v_wit, hv_wit⟩
  have hω_le_Δ1 : G.cliqueNum ≤ G.maxDegree + 1 := by
    have hsub : C_wit.erase v_wit ⊆ G.neighborFinset v_wit := by
      intro y hy
      rcases Finset.mem_erase.mp hy with ⟨hyv, hyC⟩
      exact (G.mem_neighborFinset v_wit y).mpr (hC_wit.isClique hv_wit hyC hyv.symm)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv_wit, hC_wit.card_eq, G.card_neighborFinset_eq_degree v_wit] at h1
    have h2 := G.degree_le_maxDegree v_wit
    omega
  let ℳ : Finset (Finset V) :=
    (Finset.univ : Finset (Finset V)).filter (fun C => G.IsNClique G.cliqueNum C)
  have h_mem_ℳ : ∀ C : Finset V, C ∈ ℳ ↔ G.IsNClique G.cliqueNum C := by
    intro C; simp [ℳ]
  let eqClass : Finset V → Finset (Finset V) := fun C =>
    ℳ.filter (fun C' => (C ∩ C').Nonempty)
  let Classes : Finset (Finset (Finset V)) := ℳ.image eqClass
  -- Properties of equivalence classes `𝒞 ∈ Classes`:
  have hClass_props : ∀ 𝒞 ∈ Classes,
      𝒞.Nonempty ∧
      (∀ C ∈ 𝒞, G.IsNClique G.cliqueNum C) ∧
      (∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, (C₁ ∩ C₂).Nonempty) := by
    intro 𝒞 h𝒞
    rcases Finset.mem_image.mp h𝒞 with ⟨C₀, hC₀_M, rfl⟩
    have hC₀ : G.IsNClique G.cliqueNum C₀ := (h_mem_ℳ C₀).mp hC₀_M
    have hC₀_ne : C₀.Nonempty := Finset.card_pos.mp (by rw [hC₀.card_eq]; exact hω_pos)
    have hC₀_self : C₀ ∈ eqClass C₀ := by
      refine Finset.mem_filter.mpr ⟨hC₀_M, ?_⟩
      rwa [Finset.inter_self]
    refine ⟨⟨C₀, hC₀_self⟩, ?_, ?_⟩
    · intro C hC
      exact (h_mem_ℳ C).mp (Finset.mem_filter.mp hC).1
    · intro C₁ h1 C₂ h2
      have hC₁ : G.IsNClique G.cliqueNum C₁ := (h_mem_ℳ C₁).mp (Finset.mem_filter.mp h1).1
      have hC₂ : G.IsNClique G.cliqueNum C₂ := (h_mem_ℳ C₂).mp (Finset.mem_filter.mp h2).1
      have h01 : (C₁ ∩ C₀).Nonempty := by
        rw [Finset.inter_comm]; exact (Finset.mem_filter.mp h1).2
      have h02 : (C₀ ∩ C₂).Nonempty := (Finset.mem_filter.mp h2).2
      exact kostochka_maxClique_inter_trans G h3 hC₁ hC₀ hC₂ h01 h02
  have hClass_eq_of_inter : ∀ 𝒞₁ ∈ Classes, ∀ 𝒞₂ ∈ Classes,
      ∀ C₁ ∈ 𝒞₁, ∀ C₂ ∈ 𝒞₂, (C₁ ∩ C₂).Nonempty → 𝒞₁ = 𝒞₂ := by
    intro 𝒞₁ h𝒞₁ 𝒞₂ h𝒞₂ C₁ hC₁ C₂ hC₂ h12
    rcases Finset.mem_image.mp h𝒞₁ with ⟨A₁, hA₁_M, rfl⟩
    rcases Finset.mem_image.mp h𝒞₂ with ⟨A₂, hA₂_M, rfl⟩
    have hA₁ : G.IsNClique G.cliqueNum A₁ := (h_mem_ℳ A₁).mp hA₁_M
    have hA₂ : G.IsNClique G.cliqueNum A₂ := (h_mem_ℳ A₂).mp hA₂_M
    have hC₁_cl : G.IsNClique G.cliqueNum C₁ := (h_mem_ℳ C₁).mp (Finset.mem_filter.mp hC₁).1
    have hC₂_cl : G.IsNClique G.cliqueNum C₂ := (h_mem_ℳ C₂).mp (Finset.mem_filter.mp hC₂).1
    have hA₁C₁ : (A₁ ∩ C₁).Nonempty := (Finset.mem_filter.mp hC₁).2
    have hC₂A₂ : (C₂ ∩ A₂).Nonempty := by
      rw [Finset.inter_comm]; exact (Finset.mem_filter.mp hC₂).2
    have hA₁C₂ : (A₁ ∩ C₂).Nonempty :=
      kostochka_maxClique_inter_trans G h3 hA₁ hC₁_cl hC₂_cl hA₁C₁ h12
    have hA₁A₂ : (A₁ ∩ A₂).Nonempty :=
      kostochka_maxClique_inter_trans G h3 hA₁ hC₂_cl hA₂ hA₁C₂ hC₂A₂
    ext B
    simp only [eqClass, Finset.mem_filter]
    constructor
    · rintro ⟨hB_M, hA₁B⟩
      have hB : G.IsNClique G.cliqueNum B := (h_mem_ℳ B).mp hB_M
      have hA₂A₁ : (A₂ ∩ A₁).Nonempty := by rwa [Finset.inter_comm]
      exact ⟨hB_M, kostochka_maxClique_inter_trans G h3 hA₂ hA₁ hB hA₂A₁ hA₁B⟩
    · rintro ⟨hB_M, hA₂B⟩
      have hB : G.IsNClique G.cliqueNum B := (h_mem_ℳ B).mp hB_M
      exact ⟨hB_M, kostochka_maxClique_inter_trans G h3 hA₁ hA₂ hB hA₁A₂ hA₂B⟩
  have hClass_disj_union : ∀ 𝒞₁ ∈ Classes, ∀ 𝒞₂ ∈ Classes, 𝒞₁ ≠ 𝒞₂ →
      Disjoint (cliqueFamilyInter 𝒞₁) (𝒞₂.biUnion id) := by
    intro 𝒞₁ h𝒞₁ 𝒞₂ h𝒞₂ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases (hClass_props 𝒞₁ h𝒞₁).1 with ⟨C₁, hC₁⟩
    have hxC₁ : x ∈ C₁ := (mem_cliqueFamilyInter.mp hx1) C₁ hC₁
    rcases Finset.mem_biUnion.mp hx2 with ⟨C₂, hC₂, hxC₂⟩
    exact hne (hClass_eq_of_inter 𝒞₁ h𝒞₁ 𝒞₂ h𝒞₂ C₁ hC₁ C₂ hC₂ ⟨x, Finset.mem_inter.mpr ⟨hxC₁, hxC₂⟩⟩)
  have hClass_disj_cores : ∀ 𝒞₁ ∈ Classes, ∀ 𝒞₂ ∈ Classes, 𝒞₁ ≠ 𝒞₂ →
      Disjoint (cliqueFamilyInter 𝒞₁) (cliqueFamilyInter 𝒞₂) := by
    intro 𝒞₁ h𝒞₁ 𝒞₂ h𝒞₂ hne
    refine Disjoint.mono_right ?_ (hClass_disj_union 𝒞₁ h𝒞₁ 𝒞₂ h𝒞₂ hne)
    rcases (hClass_props 𝒞₂ h𝒞₂).1 with ⟨C₂, hC₂⟩
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨C₂, hC₂, (mem_cliqueFamilyInter.mp hx) C₂ hC₂⟩
  -- Case A: `G.cliqueNum = G.maxDegree + 1` -> cores are isolated `K_{Δ+1}` components!
  rcases Nat.eq_or_lt_of_le hω_le_Δ1 with hω_eq | hω_lt
  · let rep : ∀ 𝒞 ∈ Classes, V := fun 𝒞 h𝒞 =>
      (kostochka_maxClique_family_bounds G h3 𝒞 (hClass_props 𝒞 h𝒞).1
        (hClass_props 𝒞 h𝒞).2.1 (hClass_props 𝒞 h𝒞).2.2).1.choose
    have hrep_mem : ∀ 𝒞 (h𝒞 : 𝒞 ∈ Classes), rep 𝒞 h𝒞 ∈ cliqueFamilyInter 𝒞 := fun 𝒞 h𝒞 =>
      (kostochka_maxClique_family_bounds G h3 𝒞 (hClass_props 𝒞 h𝒞).1
        (hClass_props 𝒞 h𝒞).2.1 (hClass_props 𝒞 h𝒞).2.2).1.choose_spec
    let I : Finset V := Classes.attach.image (fun p => rep p.1 p.2)
    refine ⟨I, ?_, ?_⟩
    · intro x hx y hy hxy hadj
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨p₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨p₂, _, rfl⟩
      have hp_ne : p₁.1 ≠ p₂.1 := fun h => hxy (congrArg (fun p : {𝒞 // 𝒞 ∈ Classes} => rep p.1 p.2) (Subtype.ext h))
      rcases (hClass_props p₁.1 p₁.2).1 with ⟨C₁, hC₁⟩
      have hC₁_max := (hClass_props p₁.1 p₁.2).2.1 C₁ hC₁
      have hx_C₁ : rep p₁.1 p₁.2 ∈ C₁ := (mem_cliqueFamilyInter.mp (hrep_mem p₁.1 p₁.2)) C₁ hC₁
      have hy_not_C₁ : rep p₂.1 p₂.2 ∉ C₁ := by
        intro hyC₁
        have hy_D₁ : rep p₂.1 p₂.2 ∈ p₁.1.biUnion id :=
          Finset.mem_biUnion.mpr ⟨C₁, hC₁, hyC₁⟩
        exact Finset.disjoint_left.mp (hClass_disj_union p₂.1 p₂.2 p₁.1 p₁.2 hp_ne.symm)
          (hrep_mem p₂.1 p₂.2) hy_D₁
      have hsub : insert (rep p₂.1 p₂.2) (C₁.erase (rep p₁.1 p₁.2)) ⊆
          G.neighborFinset (rep p₁.1 p₁.2) := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz_er
        · exact (G.mem_neighborFinset _ _).mpr hadj
        · rcases Finset.mem_erase.mp hz_er with ⟨hzx, hzC₁⟩
          exact (G.mem_neighborFinset _ _).mpr (hC₁_max.isClique hx_C₁ hzC₁ hzx.symm)
      have hcard_ins : (insert (rep p₂.1 p₂.2) (C₁.erase (rep p₁.1 p₁.2))).card =
          G.maxDegree + 1 := by
        have hnot_er : rep p₂.1 p₂.2 ∉ C₁.erase (rep p₁.1 p₁.2) :=
          fun h => hy_not_C₁ (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem hnot_er, Finset.card_erase_of_mem hx_C₁,
          hC₁_max.card_eq, hω_eq]
        omega
      have hle := Finset.card_le_card hsub
      rw [hcard_ins, G.card_neighborFinset_eq_degree] at hle
      have hdeg := G.degree_le_maxDegree (rep p₁.1 p₁.2)
      omega
    · intro C hC
      have hC_M : C ∈ ℳ := (h_mem_ℳ C).mpr hC
      have heq_mem : eqClass C ∈ Classes := Finset.mem_image.mpr ⟨C, hC_M, rfl⟩
      have hC_self : C ∈ eqClass C := by
        refine Finset.mem_filter.mpr ⟨hC_M, ?_⟩
        rw [Finset.inter_self]
        exact Finset.card_pos.mp (by rw [hC.card_eq]; exact hω_pos)
      refine ⟨rep (eqClass C) heq_mem, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · exact (mem_cliqueFamilyInter.mp (hrep_mem (eqClass C) heq_mem)) C hC_self
      · exact Finset.mem_image.mpr ⟨⟨eqClass C, heq_mem⟩, Finset.mem_attach _ _, rfl⟩
  -- Case B: `G.cliqueNum ≤ G.maxDegree` -> apply `exists_isr_of_lopsided_part_degree` with
  -- `k := G.maxDegree + 1 - G.cliqueNum ≥ 1`:
  · let k : ℕ := G.maxDegree + 1 - G.cliqueNum
    have hk_pos : 1 ≤ k := by omega
    let r : ℕ := Fintype.card {𝒞 // 𝒞 ∈ Classes}
    let e : Fin r ≃ {𝒞 // 𝒞 ∈ Classes} := (Fintype.equivFin {𝒞 // 𝒞 ∈ Classes}).symm
    let U : Finset V := Classes.biUnion cliqueFamilyInter
    let W := {v : V // v ∈ U}
    have hexists_idx : ∀ w : W, ∃ i : Fin r, w.1 ∈ cliqueFamilyInter (e i).1 := by
      intro w
      rcases Finset.mem_biUnion.mp w.2 with ⟨𝒞, h𝒞, hw𝒞⟩
      refine ⟨e.symm ⟨𝒞, h𝒞⟩, ?_⟩
      simpa using hw𝒞
    let part : W → Fin r := fun w => (hexists_idx w).choose
    have hpart_mem : ∀ w : W, w.1 ∈ cliqueFamilyInter (e (part w)).1 :=
      fun w => (hexists_idx w).choose_spec
    have hpart_unique : ∀ (w : W) (i : Fin r),
        w.1 ∈ cliqueFamilyInter (e i).1 → part w = i := by
      intro w i hwi
      by_contra hne
      have hne_cl : (e (part w)).1 ≠ (e i).1 := fun h => hne (e.injective (Subtype.ext h))
      exact Finset.disjoint_left.mp
        (hClass_disj_cores (e (part w)).1 (e (part w)).2 (e i).1 (e i).2 hne_cl)
        (hpart_mem w) hwi
    let H : SimpleGraph W :=
      { Adj := fun w₁ w₂ => part w₁ ≠ part w₂ ∧ G.Adj w₁.1 w₂.1
        symm := ⟨fun _ _ h => ⟨h.1.symm, G.adj_symm h.2⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    have hV_part_card : ∀ i : Fin r,
        (Finset.univ.filter (fun w : W => part w = i)).card =
          (cliqueFamilyInter (e i).1).card := by
      intro i
      refine Finset.card_bij (fun w _ => w.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro w hw
        have hp : part w = i := (Finset.mem_filter.mp hw).2
        rw [← hp]; exact hpart_mem w
      · intro v hv
        have hvU : v ∈ U := Finset.mem_biUnion.mpr ⟨(e i).1, (e i).2, hv⟩
        refine ⟨⟨v, hvU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        exact hpart_unique ⟨v, hvU⟩ i hv
    have hpart_gt : ∀ i : Fin r,
        k < (Finset.univ.filter (fun w : W => part w = i)).card := by
      intro i
      rw [hV_part_card i]
      have hk_bound := (kostochka_maxClique_family_bounds G h3 (e i).1
        (hClass_props (e i).1 (e i).2).1
        (hClass_props (e i).1 (e i).2).2.1
        (hClass_props (e i).1 (e i).2).2.2).2.2
      dsimp only [k]
      omega
    have hdeg_H : ∀ w : W,
        H.degree w ≤ k ∧
        H.degree w ≤ (Finset.univ.filter (fun u : W => part u = part w)).card - k := by
      intro w
      let i := part w
      let 𝒞 := (e i).1
      have h𝒞 : 𝒞 ∈ Classes := (e i).2
      rcases hClass_props 𝒞 h𝒞 with ⟨h𝒞_ne, h𝒞_max, _⟩
      let D_i : Finset V := 𝒞.biUnion id
      have hw_F : w.1 ∈ cliqueFamilyInter 𝒞 := hpart_mem w
      rcases h𝒞_ne with ⟨C₀, hC₀⟩
      have hw_D : w.1 ∈ D_i := Finset.mem_biUnion.mpr ⟨C₀, hC₀, (mem_cliqueFamilyInter.mp hw_F) C₀ hC₀⟩
      have hC₀_card : G.cliqueNum ≤ D_i.card := by
        rw [← (h𝒞_max C₀ hC₀).card_eq]
        exact Finset.card_le_card (Finset.subset_biUnion_of_mem id hC₀)
      -- Every `D_i.erase w.1` vertex is in `G.neighborFinset w.1`, while every `H`-neighbor of `w`
      -- lies in `G.neighborFinset w.1 \ D_i`:
      have hDi_sub_N : D_i.erase w.1 ⊆ G.neighborFinset w.1 := by
        intro z hz
        rcases Finset.mem_erase.mp hz with ⟨hzw, hzD⟩
        rcases Finset.mem_biUnion.mp hzD with ⟨C₁, hC₁, hzC₁⟩
        have hwC₁ : w.1 ∈ C₁ := (mem_cliqueFamilyInter.mp hw_F) C₁ hC₁
        exact (G.mem_neighborFinset w.1 z).mpr ((h𝒞_max C₁ hC₁).isClique hwC₁ hzC₁ hzw.symm)
      have hH_le_ext : H.degree w ≤ (G.neighborFinset w.1 \ D_i).card := by
        rw [← H.card_neighborFinset_eq_degree]
        refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
        intro u hu
        have hadj : H.Adj w u := (H.mem_neighborFinset w u).mp hu
        refine Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset w.1 u.1).mpr hadj.2, ?_⟩
        intro hu_Di
        have hne_cl : (e (part u)).1 ≠ 𝒞 :=
          fun h => hadj.1 (e.injective (Subtype.ext h)).symm
        exact Finset.disjoint_left.mp
          (hClass_disj_union (e (part u)).1 (e (part u)).2 𝒞 h𝒞 hne_cl)
          (hpart_mem u) hu_Di
      have hext_le : (G.neighborFinset w.1 \ D_i).card + (D_i.card - 1) ≤ G.maxDegree := by
        have hdisj : Disjoint (G.neighborFinset w.1 \ D_i) (D_i.erase w.1) :=
          Disjoint.mono_right (Finset.erase_subset w.1 D_i) Finset.sdiff_disjoint
        have hunion_sub : (G.neighborFinset w.1 \ D_i) ∪ (D_i.erase w.1) ⊆ G.neighborFinset w.1 :=
          Finset.union_subset Finset.sdiff_subset hDi_sub_N
        have h1 := Finset.card_le_card hunion_sub
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hw_D,
          G.card_neighborFinset_eq_degree w.1] at h1
        exact le_trans h1 (G.degree_le_maxDegree w.1)
      have hhaj := hajnal_maxClique_inter_union_card G 𝒞 ⟨C₀, hC₀⟩ h𝒞_max
      change 2 * G.cliqueNum ≤ (cliqueFamilyInter 𝒞).card + D_i.card at hhaj
      rw [hV_part_card i]
      change H.degree w ≤ k ∧ H.degree w ≤ (cliqueFamilyInter 𝒞).card - k
      have hDi_pos : 1 ≤ D_i.card := Finset.card_pos.mpr ⟨w.1, hw_D⟩
      dsimp only [k]
      omega
    rcases exists_isr_of_lopsided_part_degree hk_pos r H part (fun _ _ h => h.1)
      hpart_gt hdeg_H with ⟨R, hR_indep, hR_one⟩
    let I : Finset V := R.image Subtype.val
    refine ⟨I, ?_, ?_⟩
    · intro x hx y hy hxy hadj
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨w₁, hw₁, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨w₂, hw₂, rfl⟩
      have hw_ne : w₁ ≠ w₂ := fun h => hxy (congrArg Subtype.val h)
      have hp_ne : part w₁ ≠ part w₂ := by
        intro hp
        have h1 : (R.filter (fun w => part w = part w₁)).card ≤ 1 := le_of_eq (hR_one (part w₁))
        exact hw_ne (Finset.card_le_one.mp h1
          w₁ (Finset.mem_filter.mpr ⟨hw₁, rfl⟩) w₂ (Finset.mem_filter.mpr ⟨hw₂, hp.symm⟩))
      exact hR_indep hw₁ hw₂ hw_ne ⟨hp_ne, hadj⟩
    · intro C hC
      have hC_M : C ∈ ℳ := (h_mem_ℳ C).mpr hC
      have heq_mem : eqClass C ∈ Classes := Finset.mem_image.mpr ⟨C, hC_M, rfl⟩
      have hC_self : C ∈ eqClass C := by
        refine Finset.mem_filter.mpr ⟨hC_M, ?_⟩
        rw [Finset.inter_self]
        exact Finset.card_pos.mp (by rw [hC.card_eq]; exact hω_pos)
      let i : Fin r := e.symm ⟨eqClass C, heq_mem⟩
      have hfilter_ne : (R.filter (fun w => part w = i)).Nonempty :=
        Finset.card_pos.mp (by rw [hR_one i]; exact Nat.one_pos)
      rcases hfilter_ne with ⟨w, hw⟩
      rcases Finset.mem_filter.mp hw with ⟨hwR, hpw⟩
      have hw_F : w.1 ∈ cliqueFamilyInter (eqClass C) := by
        have := hpart_mem w
        rw [hpw] at this
        simpa [i] using this
      exact ⟨w.1, Finset.mem_inter.mpr
        ⟨(mem_cliqueFamilyInter.mp hw_F) C hC_self,
         Finset.mem_image.mpr ⟨w, hwR, rfl⟩⟩⟩

/-- Every independent set `I : Finset V` extends to a maximal independent set `I_max ⊇ I` such
that every vertex `v ∉ I_max` has a neighbor in `I_max`. -/
lemma exists_maximal_indepSet_superset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) :
    ∃ I_max : Finset V, I ⊆ I_max ∧
      G.IsIndepSet (I_max : Set V) ∧
      ∀ v : V, v ∉ I_max → ∃ u ∈ I_max, G.Adj v u := by
  suffices h : ∀ fuel : ℕ, ∀ J : Finset V,
      Fintype.card V - J.card ≤ fuel →
      G.IsIndepSet (J : Set V) →
      ∃ I_max : Finset V, J ⊆ I_max ∧
        G.IsIndepSet (I_max : Set V) ∧
        ∀ v : V, v ∉ I_max → ∃ u ∈ I_max, G.Adj v u by
    exact h (Fintype.card V) I (Nat.sub_le _ _) hI
  intro fuel
  induction fuel with
  | zero =>
      intro J h0 hJ
      have hJ_univ : J = Finset.univ :=
        Finset.eq_univ_of_card J (le_antisymm (Finset.card_le_univ J) (by omega))
      refine ⟨J, Finset.Subset.refl J, hJ, fun v hv => ?_⟩
      rw [hJ_univ] at hv
      exact (hv (Finset.mem_univ v)).elim
  | succ fuel ih =>
      intro J hle hJ
      by_cases hex : ∃ v : V, v ∉ J ∧ ∀ u ∈ J, ¬ G.Adj v u
      · rcases hex with ⟨v, hvJ, hno⟩
        have hJ' : G.IsIndepSet ((insert v J : Finset V) : Set V) := by
          intro x hx y hy hxy
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
          rcases hx with rfl | hxJ <;> rcases hy with rfl | hyJ
          · exact (hxy rfl).elim
          · exact hno y hyJ
          · exact fun hadj => hno x hxJ (G.adj_symm hadj)
          · exact hJ hxJ hyJ hxy
        have hcard : (insert v J).card = J.card + 1 := Finset.card_insert_of_notMem hvJ
        have hle_univ : (insert v J).card ≤ Fintype.card V := Finset.card_le_univ _
        rcases ih (insert v J) (by omega) hJ' with ⟨I_max, hsub, hI_max, hdom⟩
        exact ⟨I_max, le_trans (Finset.subset_insert v J) hsub, hI_max, hdom⟩
      · push Not at hex
        exact ⟨J, Finset.Subset.refl J, hJ, hex⟩

/-- **King's Maximal Independent-Set Peeling Step**:
When `2 * (G.maxDegree + 1) < 3 * G.cliqueNum`, there exists an independent set `I : Finset V`
such that `G' := G.induce ((Finset.univ \ I : Finset V) : Set V)` satisfies:
1. `G'.cliqueNum + 1 ≤ G.cliqueNum`,
2. `G'.maxDegree ≤ G.maxDegree - 1`, and
3. for every `c : ℕ`, `G'.Colorable c → G.Colorable (c + 1)`. -/
theorem exists_peeling_indepSet_of_large_cliqueNum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : 2 * (G.maxDegree + 1) < 3 * G.cliqueNum) :
    ∃ I : Finset V,
      let G' := G.induce ((Finset.univ \ I : Finset V) : Set V)
      G.IsIndepSet (I : Set V) ∧
      G'.cliqueNum + 1 ≤ G.cliqueNum ∧
      G'.maxDegree ≤ G.maxDegree - 1 ∧
      ∀ c : ℕ, G'.Colorable c → G.Colorable (c + 1) := by
  rcases exists_indepSet_hitting_maxCliques G h3 with ⟨I₀, hI₀_indep, hI₀_hit⟩
  rcases exists_maximal_indepSet_superset G hI₀_indep with ⟨I, hI₀_sub, hI_indep, hI_dom⟩
  let S : Finset V := Finset.univ \ I
  let G' := G.induce (S : Set V)
  refine ⟨I, hI_indep, ?_, ?_, ?_⟩
  · -- `G'.cliqueNum + 1 ≤ G.cliqueNum`:
    rcases G'.exists_isNClique_cliqueNum with ⟨C', hC'⟩
    let C : Finset V := C'.image Subtype.val
    have hC_card : C.card = G'.cliqueNum := by
      rw [Finset.card_image_of_injective C' Subtype.val_injective, hC'.card_eq]
    have hC_cl : G.IsClique (C : Set V) := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨x', hx', rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨y', hy', rfl⟩
      exact hC'.isClique hx' hy' (fun h => hxy (congrArg Subtype.val h))
    have hC_le : G'.cliqueNum ≤ G.cliqueNum := by
      rw [← hC_card]; exact hC_cl.card_le_cliqueNum
    rcases Nat.eq_or_lt_of_le hC_le with heq | hlt
    · exfalso
      have hC_max : G.IsNClique G.cliqueNum C := ⟨hC_cl, hC_card.trans heq⟩
      rcases hI₀_hit C hC_max with ⟨v, hv⟩
      rcases Finset.mem_inter.mp hv with ⟨hvC, hvI₀⟩
      rcases Finset.mem_image.mp hvC with ⟨v', _, rfl⟩
      exact (Finset.mem_sdiff.mp v'.2).2 (hI₀_sub hvI₀)
    · exact hlt
  · -- `G'.maxDegree ≤ G.maxDegree - 1`:
    apply G'.maxDegree_le_of_forall_degree_le
    intro x
    have hx_not_I : x.1 ∉ I := (Finset.mem_sdiff.mp x.2).2
    rcases hI_dom x.1 hx_not_I with ⟨u, huI, hadj_xu⟩
    -- Every `G'`-neighbor of `x` maps into `(G.neighborFinset x.1).erase u`:
    have hdeg_er : G'.degree x ≤ ((G.neighborFinset x.1).erase u).card := by
      rw [← G'.card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
      intro y hy
      have hadj : G.Adj x.1 y.1 := (G'.mem_neighborFinset x y).mp hy
      refine Finset.mem_erase.mpr ⟨?_, (G.mem_neighborFinset x.1 y.1).mpr hadj⟩
      intro hyu
      exact (Finset.mem_sdiff.mp y.2).2 (hyu ▸ huI)
    have hu_mem_N : u ∈ G.neighborFinset x.1 := (G.mem_neighborFinset x.1 u).mpr hadj_xu
    rw [Finset.card_erase_of_mem hu_mem_N, G.card_neighborFinset_eq_degree x.1] at hdeg_er
    have hdeg_le := G.degree_le_maxDegree x.1
    omega
  · -- `G'.Colorable c → G.Colorable (c + 1)`:
    intro c ⟨φ⟩
    refine ⟨SimpleGraph.Coloring.mk
      (fun v => if hv : v ∈ I then ⟨c, Nat.lt_succ_self c⟩
        else ⟨(φ ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩).1,
          Nat.lt_succ_of_lt (φ ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩).2⟩) ?_⟩
    intro u v hadj
    change (if hu : u ∈ I then (⟨c, Nat.lt_succ_self c⟩ : Fin (c + 1))
      else ⟨(φ ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩).1, _⟩) ≠
      (if hv : v ∈ I then (⟨c, Nat.lt_succ_self c⟩ : Fin (c + 1))
      else ⟨(φ ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩).1, _⟩)
    by_cases hu : u ∈ I <;> by_cases hv : v ∈ I
    · exfalso; exact hI_indep hu hv (G.ne_of_adj hadj) hadj
    · simp only [hu, hv, ↓reduceDIte]
      intro heq
      have hlt := (φ ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩).2
      have hval := congrArg Fin.val heq
      dsimp only at hval
      omega
    · simp only [hu, hv, ↓reduceDIte]
      intro heq
      have hlt := (φ ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩).2
      have hval := congrArg Fin.val heq
      dsimp only at hval
      omega
    · simp only [hu, hv, ↓reduceDIte]
      intro heq
      have hadj' : (G.induce ((Finset.univ \ I : Finset V) : Set V)).Adj
          ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩
          ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩ := hadj
      have hval : (φ ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩).1 =
          (φ ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩).1 :=
        congrArg (Fin.val : Fin (c + 1) → ℕ) heq
      exact φ.valid hadj' (Fin.ext hval)

end KingsTheorem

end TruthMines.ReedLocalSparsity
