import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TruthMines.ShannonCapacityComputability.MatchingSplitFactor

/-!
# Layered Shift-Slope Graphs: Auxiliary-Factor Multiplicativity Across Unbounded Chromatic Number and `3 < χ_f → 4`

Acín, Duan, Roberson, Sainz, & Winter (*Discrete Applied Mathematics* **216**, 2017, 489–501, §6;
`arXiv:1505.01265`), Lavi & Sason (*AIMS Mathematics* 2026, §8 Question 4; `arXiv:2509.24600`),
and Chen, Chen, Liang, Mao, & Zuoning (`arXiv:2612.24294v1`, §§25–27, Theorem 27.2) study whether
the auxiliary-channel Shannon-capacity factor `Λ(G) := sup_{H ≠ ∅} Θ(G ⊠ H) / Θ(H)` always equals
the fractional independence number `α_f(G)`.

All previously resolved triangle-free graph families in `arXiv:2612.24294v1` and in this directory
satisfy both `χ(G) ≤ 4` and `χ_f(G) ≤ 3`:
- pulling back the dimension-`2` circular-graph certificates `G_far` (`arXiv:2612.24294v1`,
  Theorem 26.1 & Lemma 26.2) reaches only graphs with `χ_f(G) ≤ χ_c(G) < 3` (`χ(G) ≤ 3`);
- `PetersenAuxiliaryFactor.lean` (`KG(5, 2)` and triangle-free `GP(n, s)`) has `χ_f(G) ≤ χ(G) ≤ 3`;
- `FourChromaticAuxiliaryFactor.lean` (Chvátal's graph with `χ_f = 3`, cycle Mycielskians `μ(C_m)`
  for `m ≥ 6` with `χ_f < 3`, and triangle-free Schrijver graphs `SG(2k + 2, k)` for `k ≥ 3` with
  `χ_f = (2k + 2) / k < 3`) and `GrotzschAuxiliaryFactor.lean` (`μ(C_5)` with `χ_f = 29 / 10 < 3`)
  all have `χ(G) = 4` and `χ_f(G) ≤ 3`.

This module establishes exact auxiliary-factor multiplicativity `Λ(G) = α_f(G)` across an explicit
family of triangle-free graphs of arbitrarily large chromatic number (`χ → ∞`) and fractional
chromatic number `3 < χ_f(G) ≤ 4` converging to `4`:

- **Even-layered shift-slope graphs `shiftSlopeGraph M (2 * K)`** on
  `Fin (2 * K) × { p : Fin M × Fin M // p.1 ≠ p.2 }` (`2 K M (M - 1)` vertices):
  - `shiftSlopeOrder`: an explicit single-block `SlopeOrder`, implying triangle-freeness
    (`shiftSlopeGraph_cliqueFree_three`) and `Λ(W(M, L)) ≥ |V| / 2`;
  - `shiftSlopeMatchEquiv`: an explicit involutive `1`-regular perfect matching pairing
    `(2k, (s, c)) ↔ (2k + 1, (c, s))`, proving exact auxiliary-factor multiplicativity
    `Λ(W(M, 2K)) = α_f(W(M, 2K)) = K M (M - 1)` for all `M ≥ 2, K ≥ 1`
    (`shiftSlopeGraph_auxiliaryFactor_eq`);
  - `erdosHajnalToShiftSlopeHom` & `shiftSlopeGraph_not_colorable`: embedding Erdős & Hajnal's
    shift graph `Sh(M, 2)` (`erdosHajnalShiftGraph M`, proved non-`q`-colorable whenever
    `2 ^ q < M`) into `shiftSlopeGraph M L` (`M ≤ L`) proves `¬ (W(M, L)).Colorable q` (`χ → ∞`,
    giving `χ ≥ 5` at `q = 4, M = 17` and arbitrarily high `χ > q` for all `q`);
  - `SlopeOrder.fractionalChromaticNumber_le_four`, `four_mul_indepNum_shiftSlopeGraph_le`,
    `three_lt_fractionalChromaticNumber_shiftSlopeGraph`, and
    `exists_shiftSlopeGraph_fractionalChromaticNumber_gt`: combining uniform slope-coin fractional
    `4`-coloring (`χ_f ≤ 4`) with telescoping layer-prefix counting (`4 * α(W(M, L)) ≤ L M^2 + 4 M^2`)
    proves `3 < χ_f(W(M, 6M)) ≤ 4` for all `M ≥ 7` and `4 - ε < χ_f(W(M, 2 M^2)) ≤ 4` as `M → ∞`,
    while ruling out graph homomorphisms from `highChromaticShiftGraph q` (`q ≥ 3`) into any
    `q`-colorable graph or any `χ_f ≤ 3` graph (`highChromaticShiftGraph_hom_isEmpty`).
-/

set_option autoImplicit false

namespace TruthMines.ShannonCapacityComputability

open SimpleGraph BigOperators
open TruthMines.ShannonCapacitySevenCycle

/-! ## Section 1: Single-Block `SlopeOrder` Auxiliary-Factor Bound and Fractional Chromatic Number -/

section FractionalChromaticAndSingleSlope

variable {α β : Type*}

/-- Any single-block `SlopeOrder` on `G` canonically yields a `MonoCrossSplitCert` on `α ⊕ Empty`
with empty right block. -/
def SlopeOrder.toMonoCrossSplitCert {G : SimpleGraph α} (so : SlopeOrder G) :
    MonoCrossSplitCert (G.comap (Equiv.sumEmpty α Empty)) where
  slopeA :=
    { bound := so.bound
      ord := so.ord
      slope := so.slope
      ord_ne := fun u v h => so.ord_ne u v h
      proper := fun u v h => so.proper u v h
      merge := fun i u w h1 h2 o1 o2 => so.merge i u w h1 h2 o1 o2 }
  slopeB :=
    { bound := 0
      ord := Empty.elim
      slope := Empty.elim
      ord_ne := fun u => Empty.elim u
      proper := fun u => Empty.elim u
      merge := fun i => Empty.elim i }
  crossSlopeA := fun _ => 0
  crossSlopeB := Empty.elim
  cross_adj := fun _ b => Empty.elim b

/-- Canonical graph homomorphism `G →g G.comap (Equiv.sumEmpty α Empty)` into `Sum.inl`. -/
def sumEmptyInlHom (G : SimpleGraph α) :
    G →g G.comap (Equiv.sumEmpty α Empty) where
  toFun := Sum.inl
  map_rel' h := h

/-- Any nonempty finite graph `G` admitting both a `SlopeOrder` and an adjacent permutation
`π : α ≃ α` (`∀ v, G.Adj v (π v)`) satisfies `Λ(G) = |V(G)| / 2` and `Λ(G) = α_f(G)`. -/
theorem SlopeOrder.auxiliaryFactor_eq_of_adjEquiv [Fintype α] [Nonempty α] [DecidableEq α]
    {G : SimpleGraph α} (so : SlopeOrder G) (π : α ≃ α) (hπ : ∀ v, G.Adj v (π v)) :
    auxiliaryFactor G = (Fintype.card α : ℝ) / 2 ∧
      auxiliaryFactor G = fractionalIndependenceNumber G :=
  ⟨auxiliaryFactor_eq_half_of_hom_monoCrossSplit_adjEquiv
      (sumEmptyInlHom G) so.toMonoCrossSplitCert π hπ,
   auxiliaryFactor_eq_fractionalIndependenceNumber_of_hom_monoCrossSplit_adjEquiv
      (sumEmptyInlHom G) so.toMonoCrossSplitCert π hπ⟩

/-- A primal fractional coloring (fractional independent-set cover) of a finite simple graph `G`:
a nonnegative weight assignment `w : Finset α → ℝ` supported on independent sets of `G` that covers
every vertex with total weight at least `1`. -/
def IsFractionalColoring [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (w : Finset α → ℝ) : Prop :=
  (∀ I : Finset α, 0 ≤ w I) ∧
    (∀ I : Finset α, w I ≠ 0 → G.IsIndepSet (I : Set α)) ∧
    (∀ v : α, (1 : ℝ) ≤ ∑ I : Finset α, if v ∈ I then w I else 0)

/-- The fractional chromatic number `χ_f(G)` of a finite simple graph `G`, defined as the infimum
of total weights `∑ I, w I` over all primal fractional colorings `w` of `G`. -/
noncomputable def fractionalChromaticNumber [Fintype α] [DecidableEq α] (G : SimpleGraph α) : ℝ :=
  sInf { t : ℝ | ∃ w : Finset α → ℝ, IsFractionalColoring G w ∧ t = ∑ I : Finset α, w I }

lemma fractionalChromaticNumber_bddBelow [Fintype α] [DecidableEq α] (G : SimpleGraph α) :
    BddBelow { t : ℝ | ∃ w : Finset α → ℝ, IsFractionalColoring G w ∧ t = ∑ I : Finset α, w I } := by
  refine ⟨0, ?_⟩
  rintro t ⟨w, ⟨hw0, _, _⟩, rfl⟩
  exact Finset.sum_nonneg fun I _ => hw0 I

lemma fractionalChromaticNumber_nonempty [Fintype α] [DecidableEq α] (G : SimpleGraph α) :
    { t : ℝ | ∃ w : Finset α → ℝ, IsFractionalColoring G w ∧
      t = ∑ I : Finset α, w I }.Nonempty := by
  let w : Finset α → ℝ := fun I => if ∃ v : α, I = {v} then 1 else 0
  refine ⟨∑ I : Finset α, w I, w, ⟨?_, ?_, ?_⟩, rfl⟩
  · intro I
    dsimp [w]
    split_ifs <;> norm_num
  · intro I hne
    dsimp [w] at hne
    split_ifs at hne with hex
    · rcases hex with ⟨v, rfl⟩
      simp
    · exact absurd rfl hne
  · intro v
    have hmem : ({v} : Finset α) ∈ (Finset.univ : Finset (Finset α)) := Finset.mem_univ _
    have hnonneg : ∀ I ∈ (Finset.univ : Finset (Finset α)),
        0 ≤ (if v ∈ I then w I else 0) := by
      intro I _
      split_ifs
      · dsimp [w]; split_ifs <;> norm_num
      · norm_num
    have hsingle : (if v ∈ ({v} : Finset α) then w {v} else 0) = 1 := by
      simp [w]
    calc
      (1 : ℝ) = (if v ∈ ({v} : Finset α) then w {v} else 0) := hsingle.symm
      _ ≤ ∑ I : Finset α, if v ∈ I then w I else 0 :=
          Finset.single_le_sum hnonneg hmem

/-- Any valid primal fractional coloring `w` upper-bounds `fractionalChromaticNumber G`. -/
theorem fractionalChromaticNumber_le_of_isFractionalColoring [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {w : Finset α → ℝ} (hw : IsFractionalColoring G w) :
    fractionalChromaticNumber G ≤ ∑ I : Finset α, w I :=
  csInf_le (fractionalChromaticNumber_bddBelow G) ⟨w, hw, rfl⟩

/-- **Weak Duality Product Bound (`|V(G)| ≤ α(G) · χ_f(G)`)**:
For every finite simple graph `G`, `(Fintype.card α : ℝ) ≤ G.indepNum * fractionalChromaticNumber G`. -/
theorem card_le_indepNum_mul_fractionalChromaticNumber [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) :
    (Fintype.card α : ℝ) ≤ (G.indepNum : ℝ) * fractionalChromaticNumber G := by
  by_cases hα : Nonempty α
  · have hpos : (0 : ℝ) < (G.indepNum : ℝ) := by
      rcases hα with ⟨v₀⟩
      have hind : G.IsIndepSet (({v₀} : Finset α) : Set α) := by simp
      have h1 : 1 ≤ G.indepNum := by simpa using hind.card_le_indepNum
      exact_mod_cast (by omega : 0 < G.indepNum)
    rw [← div_le_iff₀' hpos]
    apply le_csInf (fractionalChromaticNumber_nonempty G)
    rintro t ⟨w, ⟨hw0, hwind, hwcov⟩, rfl⟩
    rw [div_le_iff₀' hpos]
    have h1 : (Fintype.card α : ℝ) ≤
        ∑ v : α, ∑ I : Finset α, if v ∈ I then w I else 0 := by
      calc
        (Fintype.card α : ℝ) = ∑ _v : α, (1 : ℝ) := by simp
        _ ≤ ∑ v : α, ∑ I : Finset α, if v ∈ I then w I else 0 :=
            Finset.sum_le_sum fun v _ => hwcov v
    have hswap : (∑ v : α, ∑ I : Finset α, if v ∈ I then w I else 0) =
        ∑ I : Finset α, (I.card : ℝ) * w I := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ => ?_
      have hinner : (∑ v : α, if v ∈ I then w I else 0) = ∑ _v ∈ I, w I := by
        rw [← Finset.sum_filter]
        congr 1
        ext v
        simp
      rw [hinner, Finset.sum_const, nsmul_eq_mul]
    have hterm : ∀ I : Finset α, (I.card : ℝ) * w I ≤ (G.indepNum : ℝ) * w I := by
      intro I
      by_cases hwz : w I = 0
      · simp [hwz]
      · have hind : G.IsIndepSet (I : Set α) := hwind I hwz
        have hle_nat : I.card ≤ G.indepNum := hind.card_le_indepNum
        have hle_real : (I.card : ℝ) ≤ (G.indepNum : ℝ) := by exact_mod_cast hle_nat
        exact mul_le_mul_of_nonneg_right hle_real (hw0 I)
    calc
      (Fintype.card α : ℝ) ≤ ∑ I : Finset α, (I.card : ℝ) * w I := by linarith [h1, hswap]
      _ ≤ ∑ I : Finset α, (G.indepNum : ℝ) * w I := Finset.sum_le_sum fun I _ => hterm I
      _ = (G.indepNum : ℝ) * ∑ I : Finset α, w I := by rw [← Finset.mul_sum]
  · have hempty : Fintype.card α = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hα)
    have hnn : 0 ≤ fractionalChromaticNumber G :=
      le_csInf (fractionalChromaticNumber_nonempty G) (by
        rintro t ⟨w, ⟨hw0, _, _⟩, rfl⟩
        exact Finset.sum_nonneg fun I _ => hw0 I)
    rw [hempty]
    simp only [Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hnn

/-- **Weak Duality Ratio Lower Bound (`|V(G)| / α(G) ≤ χ_f(G)`)** on nonempty finite graphs. -/
theorem card_div_indepNum_le_fractionalChromaticNumber [Fintype α] [DecidableEq α] [Nonempty α]
    (G : SimpleGraph α) :
    (Fintype.card α : ℝ) / (G.indepNum : ℝ) ≤ fractionalChromaticNumber G := by
  have hpos : (0 : ℝ) < (G.indepNum : ℝ) := by
    rcases ‹Nonempty α› with ⟨v₀⟩
    have hind : G.IsIndepSet (({v₀} : Finset α) : Set α) := by simp
    have h1 : 1 ≤ G.indepNum := by simpa using hind.card_le_indepNum
    exact_mod_cast (by omega : 0 < G.indepNum)
  rw [div_le_iff₀' hpos]
  exact card_le_indepNum_mul_fractionalChromaticNumber G

/-- **Homomorphism Monotonicity of Fractional Chromatic Number (`G →g H ⟹ χ_f(G) ≤ χ_f(H)`)**. -/
theorem fractionalChromaticNumber_le_of_hom [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {G : SimpleGraph α} {H : SimpleGraph β} (φ : G →g H) :
    fractionalChromaticNumber G ≤ fractionalChromaticNumber H := by
  apply le_csInf (fractionalChromaticNumber_nonempty H)
  rintro t ⟨wH, ⟨hw0, hwind, hwcov⟩, rfl⟩
  let pre : Finset β → Finset α := fun J => Finset.univ.filter fun v : α => φ v ∈ J
  let wG : Finset α → ℝ := fun I =>
    ∑ J ∈ Finset.univ.filter (fun J : Finset β => pre J = I), wH J
  have hwG : IsFractionalColoring G wG := by
    refine ⟨?_, ?_, ?_⟩
    · intro I
      exact Finset.sum_nonneg fun J _ => hw0 J
    · intro I hne
      obtain ⟨J, hJmem, hJnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hpre : pre J = I := (Finset.mem_filter.mp hJmem).2
      have hJind : H.IsIndepSet (J : Set β) := hwind J hJnz
      subst hpre
      intro u hu v hv _ hadj
      have huJ : φ u ∈ (J : Set β) := by
        have := (Finset.mem_filter.mp hu).2; simpa using this
      have hvJ : φ v ∈ (J : Set β) := by
        have := (Finset.mem_filter.mp hv).2; simpa using this
      have hadjH : H.Adj (φ u) (φ v) := φ.map_rel hadj
      exact hJind huJ hvJ hadjH.ne hadjH
    · intro v
      have hsum_eq : (∑ I : Finset α, if v ∈ I then wG I else 0) =
          ∑ J : Finset β, if φ v ∈ J then wH J else 0 := by
        simp only [wG]
        have h1 : ∀ I : Finset α,
            (if v ∈ I then ∑ J ∈ Finset.univ.filter (fun J => pre J = I), wH J else 0) =
            ∑ J ∈ Finset.univ.filter (fun J => pre J = I), if φ v ∈ J then wH J else 0 := by
          intro I
          by_cases hv : v ∈ I
          · simp only [hv, ↓reduceIte]
            refine Finset.sum_congr rfl fun J hJ => ?_
            have hp : pre J = I := (Finset.mem_filter.mp hJ).2
            rw [← hp] at hv
            have hφ : φ v ∈ J := (Finset.mem_filter.mp hv).2
            simp only [hφ, ↓reduceIte]
          · simp only [hv, ↓reduceIte]
            symm
            refine Finset.sum_eq_zero fun J hJ => ?_
            have hp : pre J = I := (Finset.mem_filter.mp hJ).2
            rw [← hp] at hv
            have hφ : φ v ∉ J := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
            simp only [hφ, ↓reduceIte]
        simp_rw [h1]
        exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      rw [hsum_eq]
      exact hwcov (φ v)
  have htot : (∑ I : Finset α, wG I) = ∑ J : Finset β, wH J :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  rw [← htot]
  exact fractionalChromaticNumber_le_of_isFractionalColoring hwG

end FractionalChromaticAndSingleSlope

/-! ## Section 2: Slope-Coin Fractional `4`-Coloring (`χ_f ≤ 4`) -/

section SlopeCoinColoring

/-- Flip a Boolean coin assignment at a single coordinate `s₀`. -/
private def flipCoinAt {S : Type*} [DecidableEq S] (s₀ : S) (ω : S → Bool) : S → Bool :=
  fun s => if s = s₀ then !(ω s) else ω s

private lemma flipCoinAt_involutive {S : Type*} [DecidableEq S] (s₀ : S) :
    Function.Involutive (flipCoinAt s₀) := by
  intro ω
  ext s
  dsimp [flipCoinAt]
  by_cases h : s = s₀
  · subst h; simp
  · simp [h]

private lemma card_filter_coin_true {S : Type*} [Fintype S] [DecidableEq S] (s₀ : S) :
    2 * (Finset.univ.filter (fun ω : S → Bool => ω s₀ = true)).card =
      Fintype.card (S → Bool) := by
  let A := Finset.univ.filter (fun ω : S → Bool => ω s₀ = true)
  let B := Finset.univ.filter (fun ω : S → Bool => ω s₀ = false)
  have hbij : A.card = B.card := by
    refine Finset.card_bij (fun ω _ => flipCoinAt s₀ ω) ?_ ?_ ?_
    · intro ω hω
      have ht : ω s₀ = true := (Finset.mem_filter.mp hω).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [flipCoinAt, ht]⟩
    · intro ω₁ _ ω₂ _ heq
      have := congrArg (flipCoinAt s₀) heq
      rwa [flipCoinAt_involutive s₀ ω₁, flipCoinAt_involutive s₀ ω₂] at this
    · intro ω hω
      have hf : ω s₀ = false := (Finset.mem_filter.mp hω).2
      refine ⟨flipCoinAt s₀ ω, ?_, flipCoinAt_involutive s₀ ω⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [flipCoinAt, hf]⟩
  have hunion : A ∪ B = Finset.univ := by
    ext ω
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, B]
    cases ω s₀ <;> simp
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_filter]
    intro ω _ ht hf
    rw [ht] at hf
    exact Bool.noConfusion hf
  have htot : A.card + B.card = Fintype.card (S → Bool) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  change 2 * A.card = Fintype.card (S → Bool)
  omega

private lemma card_filter_coin_true_false {S : Type*} [Fintype S] [DecidableEq S]
    (s₁ s₂ : S) (hne : s₁ ≠ s₂) :
    4 * (Finset.univ.filter (fun ω : S → Bool => ω s₁ = true ∧ ω s₂ = false)).card =
      Fintype.card (S → Bool) := by
  let q (b₁ b₂ : Bool) : Finset (S → Bool) :=
    Finset.univ.filter (fun ω : S → Bool => ω s₁ = b₁ ∧ ω s₂ = b₂)
  have h12 : (q true false).card = (q false false).card := by
    refine Finset.card_bij (fun ω _ => flipCoinAt s₁ ω) ?_ ?_ ?_
    · intro ω hω
      rcases (Finset.mem_filter.mp hω).2 with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [flipCoinAt, h1], by simp [flipCoinAt, hne.symm, h2]⟩
    · intro ω₁ _ ω₂ _ heq
      have := congrArg (flipCoinAt s₁) heq
      rwa [flipCoinAt_involutive s₁ ω₁, flipCoinAt_involutive s₁ ω₂] at this
    · intro ω hω
      rcases (Finset.mem_filter.mp hω).2 with ⟨h1, h2⟩
      refine ⟨flipCoinAt s₁ ω, ?_, flipCoinAt_involutive s₁ ω⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [flipCoinAt, h1], by simp [flipCoinAt, hne.symm, h2]⟩
  have h13 : (q true false).card = (q true true).card := by
    refine Finset.card_bij (fun ω _ => flipCoinAt s₂ ω) ?_ ?_ ?_
    · intro ω hω
      rcases (Finset.mem_filter.mp hω).2 with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [flipCoinAt, hne, h1], by simp [flipCoinAt, h2]⟩
    · intro ω₁ _ ω₂ _ heq
      have := congrArg (flipCoinAt s₂) heq
      rwa [flipCoinAt_involutive s₂ ω₁, flipCoinAt_involutive s₂ ω₂] at this
    · intro ω hω
      rcases (Finset.mem_filter.mp hω).2 with ⟨h1, h2⟩
      refine ⟨flipCoinAt s₂ ω, ?_, flipCoinAt_involutive s₂ ω⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [flipCoinAt, hne, h1], by simp [flipCoinAt, h2]⟩
  have h34 : (q true true).card = (q false true).card := by
    refine Finset.card_bij (fun ω _ => flipCoinAt s₁ ω) ?_ ?_ ?_
    · intro ω hω
      rcases (Finset.mem_filter.mp hω).2 with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [flipCoinAt, h1], by simp [flipCoinAt, hne.symm, h2]⟩
    · intro ω₁ _ ω₂ _ ωeq
      have := congrArg (flipCoinAt s₁) ωeq
      rwa [flipCoinAt_involutive s₁ ω₁, flipCoinAt_involutive s₁ ω₂] at this
    · intro ω hω
      rcases (Finset.mem_filter.mp hω).2 with ⟨h1, h2⟩
      refine ⟨flipCoinAt s₁ ω, ?_, flipCoinAt_involutive s₁ ω⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [flipCoinAt, h1], by simp [flipCoinAt, hne.symm, h2]⟩
  have hpart : Fintype.card (S → Bool) =
      (q true false).card + (q false false).card + (q true true).card + (q false true).card := by
    let p : (S → Bool) → Bool × Bool := fun ω => (ω s₁, ω s₂)
    have hfib : ∀ b : Bool × Bool, (Finset.univ.filter (fun ω => p ω = b)).card =
        (q b.1 b.2).card := by
      intro ⟨b₁, b₂⟩
      exact congrArg Finset.card (by ext ω; simp [q, p])
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := p) (s := (Finset.univ : Finset (S → Bool))) (t := (Finset.univ : Finset (Bool × Bool)))
      (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ] at hsum
    simp only [hfib, Fintype.sum_prod_type, Fintype.univ_bool, Finset.mem_singleton,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Bool.true_eq_false] at hsum
    linarith
  change 4 * (q true false).card = Fintype.card (S → Bool)
  omega

/-- **Universal Fractional `4`-Colorability of `SlopeOrder` Graphs (`χ_f(G) ≤ 4`)**:
Every finite simple graph `G` admitting a `SlopeOrder` satisfies
`fractionalChromaticNumber G ≤ 4` (even though its ordinary chromatic number `χ(G)` can be
arbitrarily large). -/
theorem SlopeOrder.fractionalChromaticNumber_le_four {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (so : SlopeOrder G) :
    fractionalChromaticNumber G ≤ 4 := by
  classical
  let S : Finset ℚ := Finset.univ.image so.slope
  let Ω := { s : ℚ // s ∈ S } → Bool
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    have : Nonempty Ω := ⟨fun _ => false⟩
    exact_mod_cast Fintype.card_pos
  let slOf (v : α) : { s : ℚ // s ∈ S } :=
    ⟨so.slope v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
  let indepOf (ω : Ω) : Finset α :=
    Finset.univ.filter fun v : α =>
      ω (slOf v) = true ∧
        ∀ u : α, G.Adj v u → (so.ord u).1 < (so.ord v).1 → ω (slOf u) = false
  have hindep : ∀ ω : Ω, G.IsIndepSet (indepOf ω : Set α) := by
    intro ω u hu v hv _ hadj
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    have hne_ord : (so.ord u).1 ≠ (so.ord v).1 :=
      fun h => so.ord_ne u v hadj (Fin.ext h)
    by_cases hlt : (so.ord u).1 < (so.ord v).1
    · have hf : ω (slOf u) = false := hv'.2 u hadj.symm hlt
      rw [hu'.1] at hf
      exact Bool.noConfusion hf
    · have hgt : (so.ord v).1 < (so.ord u).1 := by omega
      have hf : ω (slOf v) = false := hu'.2 v hadj hgt
      rw [hv'.1] at hf
      exact Bool.noConfusion hf
  have hcov_card : ∀ v : α,
      Fintype.card Ω ≤ 4 * (Finset.univ.filter (fun ω : Ω => v ∈ indepOf ω)).card := by
    intro v
    by_cases hex : ∃ u : α, G.Adj v u ∧ (so.ord u).1 < (so.ord v).1
    · rcases hex with ⟨u₀, hadj₀, hlt₀⟩
      have hne_sl : slOf v ≠ slOf u₀ := by
        intro heq
        exact so.proper v u₀ hadj₀ (congrArg Subtype.val heq)
      have hfilt_eq : Finset.univ.filter (fun ω : Ω => v ∈ indepOf ω) =
          Finset.univ.filter (fun ω : Ω => ω (slOf v) = true ∧ ω (slOf u₀) = false) := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, indepOf]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1, h2 u₀ hadj₀ hlt₀⟩
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun u hadj hlt => ?_⟩
          have hmerge : so.slope u = so.slope u₀ :=
            so.merge v u u₀ hadj hadj₀ hlt hlt₀
          have hsl : slOf u = slOf u₀ := Subtype.ext hmerge
          rwa [hsl]
      rw [hfilt_eq, card_filter_coin_true_false (slOf v) (slOf u₀) hne_sl]
    · push Not at hex
      have hfilt_eq : Finset.univ.filter (fun ω : Ω => v ∈ indepOf ω) =
          Finset.univ.filter (fun ω : Ω => ω (slOf v) = true) := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, indepOf]
        constructor
        · exact And.left
        · intro h1
          refine ⟨h1, fun u hadj hlt => absurd hlt (not_lt.mpr (hex u hadj))⟩
      rw [hfilt_eq]
      have h2 : 2 * (Finset.univ.filter (fun ω : Ω => ω (slOf v) = true)).card =
          Fintype.card Ω := card_filter_coin_true (slOf v)
      omega
  let w : Finset α → ℝ := fun I =>
    ∑ _ω ∈ Finset.univ.filter (fun ω : Ω => indepOf ω = I), (4 : ℝ) / (Fintype.card Ω : ℝ)
  have hw : IsFractionalColoring G w := by
    refine ⟨?_, ?_, ?_⟩
    · intro I
      exact Finset.sum_nonneg fun _ _ => div_nonneg (by norm_num) (le_of_lt hΩ_pos)
    · intro I hne
      obtain ⟨ω, hωmem, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have heq : indepOf ω = I := (Finset.mem_filter.mp hωmem).2
      rw [← heq]
      exact hindep ω
    · intro v
      have hsum_eq : (∑ I : Finset α, if v ∈ I then w I else 0) =
          ∑ ω : Ω, if v ∈ indepOf ω then (4 : ℝ) / (Fintype.card Ω : ℝ) else 0 := by
        simp only [w]
        have h1 : ∀ I : Finset α,
            (if v ∈ I then ∑ _ω ∈ Finset.univ.filter (fun ω => indepOf ω = I),
              (4 : ℝ) / (Fintype.card Ω : ℝ) else 0) =
            ∑ ω ∈ Finset.univ.filter (fun ω => indepOf ω = I),
              if v ∈ indepOf ω then (4 : ℝ) / (Fintype.card Ω : ℝ) else 0 := by
          intro I
          by_cases hv : v ∈ I
          · simp only [hv, ↓reduceIte]
            refine Finset.sum_congr rfl fun ω hω => ?_
            have hp : indepOf ω = I := (Finset.mem_filter.mp hω).2
            rw [hp]; simp only [hv, ↓reduceIte]
          · simp only [hv, ↓reduceIte]
            symm
            refine Finset.sum_eq_zero fun ω hω => ?_
            have hp : indepOf ω = I := (Finset.mem_filter.mp hω).2
            rw [hp]; simp only [hv, ↓reduceIte]
        simp_rw [h1]
        exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      rw [hsum_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hle_real : (Fintype.card Ω : ℝ) ≤
          4 * ((Finset.univ.filter (fun ω : Ω => v ∈ indepOf ω)).card : ℝ) := by
        exact_mod_cast hcov_card v
      calc
        (1 : ℝ) ≤ (4 * ((Finset.univ.filter (fun ω : Ω => v ∈ indepOf ω)).card : ℝ)) /
            (Fintype.card Ω : ℝ) := (le_div_iff₀ hΩ_pos).mpr (by linarith)
        _ = ((Finset.univ.filter (fun ω : Ω => v ∈ indepOf ω)).card : ℝ) *
            ((4 : ℝ) / (Fintype.card Ω : ℝ)) := by ring
  have htot : (∑ I : Finset α, w I) = 4 := by
    have hfib : (∑ I : Finset α, w I) =
        ∑ _ω : Ω, (4 : ℝ) / (Fintype.card Ω : ℝ) :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [hfib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [ne_of_gt hΩ_pos]
  calc
    fractionalChromaticNumber G ≤ ∑ I : Finset α, w I :=
        fractionalChromaticNumber_le_of_isFractionalColoring hw
    _ = 4 := htot

end SlopeCoinColoring

/-! ## Section 3: Erdős–Hajnal Shift Graphs `Sh(n, 2)` and Unbounded Chromatic Number -/

section ErdosHajnalShiftGraph

/-- Ordered vertex pairs `(i, j)` with `i < j` in `Fin n` (vertices of `Sh(n, 2)`). -/
abbrev ShiftPair (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

/-- Erdős & Hajnal's shift graph `Sh(n, 2)` on `ShiftPair n`, with `(i, j) ~ (j, k)` for
`i < j < k`. -/
def erdosHajnalShiftGraph (n : ℕ) : SimpleGraph (ShiftPair n) where
  Adj u v := u.1.2 = v.1.1 ∨ v.1.2 = u.1.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro u h
    rcases h with h1 | h2
    · exact (ne_of_lt u.2) h1.symm
    · exact (ne_of_lt u.2) h2.symm⟩

/-- **Chromatic Lower Bound on `Sh(n, 2)` (`2^q < n ⟹ ¬ Sh(n, 2).Colorable q`)**:
By pigeonhole on the forward color-profile map `i ↦ { col (i, j) | i < j } ∈ Finset (Fin q)`,
`Sh(n, 2)` is not `q`-colorable whenever `2 ^ q < n`. -/
theorem erdosHajnalShiftGraph_not_colorable {n q : ℕ} (h : 2 ^ q < n) :
    ¬ (erdosHajnalShiftGraph n).Colorable q := by
  classical
  rintro ⟨col⟩
  let profile : Fin n → Finset (Fin q) := fun i =>
    Finset.univ.filter fun c : Fin q =>
      ∃ (j : Fin n) (hij : i < j), col ⟨(i, j), hij⟩ = c
  have hcard_lt : Fintype.card (Finset (Fin q)) < Fintype.card (Fin n) := by
    simpa [Fintype.card_finset, Fintype.card_fin] using h
  obtain ⟨i, j, hij_ne, hprof⟩ := Fintype.exists_ne_map_eq_of_card_lt profile hcard_lt
  wlog hij : i < j generalizing i j
  · have hji : j < i := lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm
    exact this j i hij_ne.symm hprof.symm hji
  · let u : ShiftPair n := ⟨(i, j), hij⟩
    have hmem_i : col u ∈ profile i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hij, rfl⟩
    rw [hprof] at hmem_i
    rcases (Finset.mem_filter.mp hmem_i).2 with ⟨k, hjk, hcol_eq⟩
    let v : ShiftPair n := ⟨(j, k), hjk⟩
    have hadj : (erdosHajnalShiftGraph n).Adj u v := Or.inl rfl
    exact col.valid hadj hcol_eq.symm

end ErdosHajnalShiftGraph

/-! ## Section 4: Layered Shift-Slope Graphs `W(M, L)` — Exact `Λ = α_f`, `χ → ∞`, and `χ_f → 4` -/

section LayeredShiftSlopeGraph

/-- Off-diagonal ordered slope pairs `(s, c)` with `s ≠ c` in `Fin M`. -/
abbrev SlopePair (M : ℕ) := { p : Fin M × Fin M // p.1 ≠ p.2 }

/-- Vertex type `Fin L × SlopePair M` of the `L`-layer shift-slope graph `W(M, L)`. -/
abbrev ShiftSlopeVert (M L : ℕ) := Fin L × SlopePair M

lemma card_slopePair (M : ℕ) : Fintype.card (SlopePair M) = M * (M - 1) := by
  classical
  have h1 : Fintype.card (SlopePair M) =
      (Finset.univ.filter (fun p : Fin M × Fin M => p.1 ≠ p.2)).card :=
    Fintype.card_subtype _
  rw [h1]
  have hcomp : (Finset.univ.filter (fun p : Fin M × Fin M => p.1 ≠ p.2)).card +
      (Finset.univ.filter (fun p : Fin M × Fin M => p.1 = p.2)).card =
      Fintype.card (Fin M × Fin M) := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin M × Fin M))) (p := fun p : Fin M × Fin M => p.1 ≠ p.2)
    simpa using this
  have hdiag : (Finset.univ.filter (fun p : Fin M × Fin M => p.1 = p.2)).card = M := by
    calc
      (Finset.univ.filter (fun p : Fin M × Fin M => p.1 = p.2)).card =
          (Finset.univ : Finset (Fin M)).card := by
        symm
        refine Finset.card_bij (fun i _ => (i, i)) ?_ ?_ ?_
        · intro i _; simp
        · intro i₁ _ i₂ _ h; exact (Prod.mk.inj h).1
        · intro ⟨i, j⟩ hp
          have hij : i = j := (Finset.mem_filter.mp hp).2
          subst hij
          exact ⟨i, Finset.mem_univ i, rfl⟩
      _ = M := by simp
  have hprod : Fintype.card (Fin M × Fin M) = M * M := by simp
  rw [hdiag, hprod] at hcomp
  rcases M with _ | m
  · simp at hcomp ⊢
  · simp only [Nat.add_sub_cancel]
    have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    omega

lemma card_shiftSlopeVert (M L : ℕ) :
    Fintype.card (ShiftSlopeVert M L) = L * (M * (M - 1)) := by
  rw [Fintype.card_prod, Fintype.card_fin, card_slopePair]

/-- The `L`-layer shift-slope graph `W(M, L)` on `Fin L × SlopePair M`:
`(t₁, (s₁, c₁)) ~ (t₂, (s₂, c₂))` iff `t₁ < t₂ ∧ s₁ = c₂` or `t₂ < t₁ ∧ s₂ = c₁`. -/
def shiftSlopeGraph (M L : ℕ) : SimpleGraph (ShiftSlopeVert M L) where
  Adj x y :=
    (x.1.1 < y.1.1 ∧ x.2.1.1 = y.2.1.2) ∨ (y.1.1 < x.1.1 ∧ y.2.1.1 = x.2.1.2)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro x h
    rcases h with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> exact Nat.lt_irrefl _ hlt⟩

/-- Canonical single-block `SlopeOrder` on `shiftSlopeGraph M L` (`ord = layer`, `slope = s`). -/
def shiftSlopeOrder (M L : ℕ) : SlopeOrder (shiftSlopeGraph M L) where
  bound := L
  ord x := ⟨x.1.1, Nat.lt_succ_of_lt x.1.2⟩
  slope x := (x.2.1.1.1 : ℚ)
  ord_ne u v hadj heq := by
    have hv : u.1.1 = v.1.1 := by simpa using congrArg Fin.val heq
    rcases hadj with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> omega
  proper u v hadj heq := by
    have hs : u.2.1.1.1 = v.2.1.1.1 := by exact_mod_cast heq
    have hfin : u.2.1.1 = v.2.1.1 := Fin.ext hs
    rcases hadj with ⟨_, hsc⟩ | ⟨_, hsc⟩
    · exact v.2.2 (hfin.symm.trans hsc)
    · exact u.2.2 (hfin.trans hsc)
  merge i u w hiu hiw hou how := by
    have hu : u.2.1.1 = i.2.1.2 := by
      rcases hiu with ⟨hlt, _⟩ | ⟨_, hsc⟩
      · dsimp at hou; omega
      · exact hsc
    have hw : w.2.1.1 = i.2.1.2 := by
      rcases hiw with ⟨hlt, _⟩ | ⟨_, hsc⟩
      · dsimp at how; omega
      · exact hsc
    rw [hu, hw]

/-- Every `shiftSlopeGraph M L` is triangle-free (`CliqueFree 3`). -/
theorem shiftSlopeGraph_cliqueFree_three (M L : ℕ) :
    (shiftSlopeGraph M L).CliqueFree 3 :=
  (shiftSlopeOrder M L).cliqueFree_three

/-- Every `shiftSlopeGraph M L` satisfies `fractionalChromaticNumber (shiftSlopeGraph M L) ≤ 4`. -/
theorem shiftSlopeGraph_fractionalChromaticNumber_le_four (M L : ℕ) :
    fractionalChromaticNumber (shiftSlopeGraph M L) ≤ 4 :=
  (shiftSlopeOrder M L).fractionalChromaticNumber_le_four

/-- Parity-flip involution `2k ↔ 2k + 1` on `Fin (2 * K)`. -/
def layerPairFlip (K : ℕ) (t : Fin (2 * K)) : Fin (2 * K) :=
  if h : t.1 % 2 = 0 then ⟨t.1 + 1, by have := t.2; omega⟩
  else ⟨t.1 - 1, by have := t.2; omega⟩

lemma layerPairFlip_involutive (K : ℕ) : Function.Involutive (layerPairFlip K) := by
  intro t
  apply Fin.ext
  dsimp [layerPairFlip]
  by_cases h : t.1 % 2 = 0
  · have h1 : ¬ ((t.1 + 1) % 2 = 0) := by omega
    simp [h, h1]
  · have h1 : (t.1 - 1) % 2 = 0 := by omega
    simp [h, h1]
    omega

/-- Swap `(s, c) ↦ (c, s)` on `SlopePair M`. -/
def slopePairSwap (M : ℕ) (p : SlopePair M) : SlopePair M :=
  ⟨(p.1.2, p.1.1), p.2.symm⟩

lemma slopePairSwap_involutive (M : ℕ) : Function.Involutive (slopePairSwap M) := by
  intro ⟨⟨s, c⟩, h⟩
  rfl

/-- Explicit `1`-regular involutive perfect matching `(2k, (s, c)) ↔ (2k + 1, (c, s))` on
`shiftSlopeGraph M (2 * K)`. -/
def shiftSlopeMatchEquiv (M K : ℕ) :
    ShiftSlopeVert M (2 * K) ≃ ShiftSlopeVert M (2 * K) where
  toFun x := (layerPairFlip K x.1, slopePairSwap M x.2)
  invFun x := (layerPairFlip K x.1, slopePairSwap M x.2)
  left_inv x := Prod.ext (layerPairFlip_involutive K x.1) (slopePairSwap_involutive M x.2)
  right_inv x := Prod.ext (layerPairFlip_involutive K x.1) (slopePairSwap_involutive M x.2)

lemma shiftSlopeMatchEquiv_adj (M K : ℕ) (x : ShiftSlopeVert M (2 * K)) :
    (shiftSlopeGraph M (2 * K)).Adj x (shiftSlopeMatchEquiv M K x) := by
  change (x.1.1 < (layerPairFlip K x.1).1 ∧ x.2.1.1 = (slopePairSwap M x.2).1.2) ∨
    ((layerPairFlip K x.1).1 < x.1.1 ∧ (slopePairSwap M x.2).1.1 = x.2.1.2)
  by_cases h : x.1.1 % 2 = 0
  · left
    simp only [layerPairFlip, slopePairSwap, h, ↓reduceDIte, and_true]
    omega
  · right
    simp only [layerPairFlip, slopePairSwap, h, ↓reduceDIte, and_true]
    have := x.1.2
    omega

private lemma nonempty_shiftSlopeVert {M L : ℕ} (hM : 2 ≤ M) (hL : 1 ≤ L) :
    Nonempty (ShiftSlopeVert M L) :=
  ⟨(⟨0, by omega⟩, ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
    fun h => by have := congrArg Fin.val h; norm_num at this⟩)⟩

/-- **Exact Auxiliary-Factor Multiplicativity on Even-Layer Shift-Slope Graphs (`W(M, 2K)`)**:
For every `M ≥ 2` and `K ≥ 1`, `Λ(W(M, 2K)) = K * M * (M - 1) = α_f(W(M, 2K))`. -/
theorem shiftSlopeGraph_auxiliaryFactor_eq (M K : ℕ) (hM : 2 ≤ M) (hK : 1 ≤ K) :
    auxiliaryFactor (shiftSlopeGraph M (2 * K)) = (K : ℝ) * ((M : ℝ) * ((M - 1 : ℕ) : ℝ)) ∧
      auxiliaryFactor (shiftSlopeGraph M (2 * K)) =
        fractionalIndependenceNumber (shiftSlopeGraph M (2 * K)) := by
  have : Nonempty (ShiftSlopeVert M (2 * K)) := nonempty_shiftSlopeVert hM (by omega)
  rcases (shiftSlopeOrder M (2 * K)).auxiliaryFactor_eq_of_adjEquiv
      (shiftSlopeMatchEquiv M K) (shiftSlopeMatchEquiv_adj M K) with ⟨hhalf, hfrac⟩
  refine ⟨?_, hfrac⟩
  rw [hhalf, card_shiftSlopeVert]
  push_cast
  ring

/-- Graph homomorphism `Sh(M, 2) →g W(M, L)` whenever `M ≤ L`, mapping `(i, j)` (`i < j`) to
`(i, (j, i))`. -/
def erdosHajnalToShiftSlopeHom (M L : ℕ) (hML : M ≤ L) :
    erdosHajnalShiftGraph M →g shiftSlopeGraph M L where
  toFun u := (⟨u.1.1.1, lt_of_lt_of_le u.1.1.2 hML⟩, ⟨(u.1.2, u.1.1), ne_of_gt u.2⟩)
  map_rel' {u v} hadj := by
    rcases hadj with h1 | h2
    · left
      have hlt : u.1.1.1 < v.1.1.1 := by
        have : u.1.1 < u.1.2 := u.2
        rw [h1] at this
        exact this
      exact ⟨hlt, h1⟩
    · right
      have hlt : v.1.1.1 < u.1.1.1 := by
        have : v.1.1 < v.1.2 := v.2
        rw [h2] at this
        exact this
      exact ⟨hlt, h2⟩

/-- **Unbounded Chromatic Number of `shiftSlopeGraph M L` (`2^q < M ≤ L ⟹ ¬ W(M, L).Colorable q`)**. -/
theorem shiftSlopeGraph_not_colorable {M L q : ℕ} (hq : 2 ^ q < M) (hML : M ≤ L) :
    ¬ (shiftSlopeGraph M L).Colorable q := by
  rintro ⟨col⟩
  apply erdosHajnalShiftGraph_not_colorable hq
  exact ⟨col.comp (erdosHajnalToShiftSlopeHom M L hML)⟩

/-- Elementary AM-GM bound `4 * p * (M - p) ≤ M ^ 2` in `ℕ` for `p ≤ M`. -/
private lemma four_mul_sub_le_sq {M p : ℕ} (hp : p ≤ M) :
    4 * (p * (M - p)) ≤ M ^ 2 := by
  have h_int : 4 * ((p : ℤ) * ((M : ℤ) - (p : ℤ))) ≤ (M : ℤ) ^ 2 := by
    have hsq : 0 ≤ ((M : ℤ) - 2 * (p : ℤ)) ^ 2 := sq_nonneg _
    linarith
  have hcast : ((M - p : ℕ) : ℤ) = (M : ℤ) - (p : ℤ) := Nat.cast_sub hp
  rw [← hcast] at h_int
  exact_mod_cast h_int

/-- **Telescoping Independence Upper Bound on `shiftSlopeGraph M L`**:
Every independent set `I` of `W(M, L)` satisfies `4 * I.card ≤ L * M ^ 2 + 4 * M ^ 2`, and hence
`4 * (shiftSlopeGraph M L).indepNum ≤ L * M ^ 2 + 4 * M ^ 2`. -/
theorem four_mul_indepNum_shiftSlopeGraph_le (M L : ℕ) :
    4 * (shiftSlopeGraph M L).indepNum ≤ L * M ^ 2 + 4 * M ^ 2 := by
  classical
  obtain ⟨I, hI_ind, hI_card⟩ := (shiftSlopeGraph M L).exists_isNIndepSet_indepNum
  rw [← hI_card]
  -- Cumulative active slope prefix `P k` across layers `< k` (`0 ≤ k ≤ L`)
  let P (k : ℕ) : Finset (Fin M) :=
    Finset.univ.filter fun s : Fin M =>
      ∃ x ∈ I, x.1.1 < k ∧ x.2.1.1 = s
  have hP0 : (P 0).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _ ⟨x, _, hlt, _⟩
    omega
  have hPL : (P L).card ≤ M := by
    calc
      (P L).card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = M := Fintype.card_fin M
  have hP_mono : ∀ k : ℕ, P k ⊆ P (k + 1) := by
    intro k s hs
    rcases (Finset.mem_filter.mp hs).2 with ⟨x, hxI, hlt, hxs⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, x, hxI, by omega, hxs⟩
  -- Slice `I_t` of `I` in layer `t : Fin L`
  let slice (t : Fin L) : Finset (SlopePair M) :=
    Finset.univ.filter fun p : SlopePair M => (t, p) ∈ I
  have hI_sum : I.card = ∑ t : Fin L, (slice t).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := Prod.fst) (s := I) (t := (Finset.univ : Finset (Fin L)))
      (fun _ _ => Finset.mem_univ _)
    rw [hfib]
    refine Finset.sum_congr rfl fun t _ => ?_
    refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
    · intro ⟨t', p⟩ hx
      rcases Finset.mem_filter.mp hx with ⟨hxI, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hxI⟩
    · intro ⟨t₁, p₁⟩ h1 ⟨t₂, p₂⟩ h2 hp
      have ht1 : t₁ = t := (Finset.mem_filter.mp h1).2
      have ht2 : t₂ = t := (Finset.mem_filter.mp h2).2
      subst ht1 ht2 hp
      rfl
    · intro p hp
      have hpI : (t, p) ∈ I := (Finset.mem_filter.mp hp).2
      exact ⟨(t, p), Finset.mem_filter.mpr ⟨hpI, rfl⟩, rfl⟩
  have hslice_le : ∀ t : Fin L,
      4 * (slice t).card ≤ M ^ 2 + 4 * M * ((P (t.1 + 1)).card - (P t.1).card) := by
    intro t
    have hinj_box : (slice t).card ≤ (P (t.1 + 1) ×ˢ (Finset.univ \ P t.1)).card := by
      refine Finset.card_le_card_of_injOn (fun p => p.1) ?_ ?_
      · intro p hp
        have hpI : (t, p) ∈ I := (Finset.mem_filter.mp hp).2
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (t, p), hpI, Nat.lt_succ_self t.1, rfl⟩
        · rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ _, ?_⟩
          intro hc_mem
          rcases (Finset.mem_filter.mp hc_mem).2 with ⟨x, hxI, hxt, hxs⟩
          have hadj : (shiftSlopeGraph M L).Adj x (t, p) := Or.inl ⟨hxt, hxs⟩
          have hne : x ≠ (t, p) := fun heq => by rw [heq] at hxt; exact Nat.lt_irrefl _ hxt
          exact hI_ind hxI hpI hne hadj
      · intro p₁ _ p₂ _ heq
        exact Subtype.ext heq
    have hPt_le : (P t.1).card ≤ M := by
      calc
        (P t.1).card ≤ (Finset.univ : Finset (Fin M)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = M := Fintype.card_fin M
    have hP_step : (P t.1).card ≤ (P (t.1 + 1)).card :=
      Finset.card_le_card (hP_mono t.1)
    have hbox_card : (P (t.1 + 1) ×ˢ (Finset.univ \ P t.1)).card =
        (P (t.1 + 1)).card * (M - (P t.1).card) := by
      rw [Finset.card_product, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fin]
    have hsplit : (P (t.1 + 1)).card * (M - (P t.1).card) ≤
        (P t.1).card * (M - (P t.1).card) + ((P (t.1 + 1)).card - (P t.1).card) * M := by
      have h1 : (P (t.1 + 1)).card = (P t.1).card + ((P (t.1 + 1)).card - (P t.1).card) := by omega
      have h2 : M - (P t.1).card ≤ M := Nat.sub_le M _
      calc
        (P (t.1 + 1)).card * (M - (P t.1).card)
            = (P t.1).card * (M - (P t.1).card) +
                ((P (t.1 + 1)).card - (P t.1).card) * (M - (P t.1).card) := by
              conv_lhs => rw [h1]
              rw [Nat.add_mul]
        _ ≤ (P t.1).card * (M - (P t.1).card) + ((P (t.1 + 1)).card - (P t.1).card) * M :=
              Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _
    have hamgm := four_mul_sub_le_sq hPt_le
    calc
      4 * (slice t).card ≤ 4 * ((P t.1).card * (M - (P t.1).card) +
          ((P (t.1 + 1)).card - (P t.1).card) * M) := by
        rw [hbox_card] at hinj_box
        have := le_trans hinj_box hsplit
        omega
      _ = 4 * ((P t.1).card * (M - (P t.1).card)) +
          4 * M * ((P (t.1 + 1)).card - (P t.1).card) := by ring
      _ ≤ M ^ 2 + 4 * M * ((P (t.1 + 1)).card - (P t.1).card) :=
          Nat.add_le_add_right hamgm _
  -- Telescope across `t : Fin L`
  have htele : ∀ n : ℕ, ∑ k ∈ Finset.range n, ((P (k + 1)).card - (P k).card) =
      (P n).card - (P 0).card := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have hle0 : (P 0).card ≤ (P n).card := by rw [hP0]; exact Nat.zero_le _
        have hlen : (P n).card ≤ (P (n + 1)).card := Finset.card_le_card (hP_mono n)
        omega
  rw [hI_sum, Finset.mul_sum]
  calc
    ∑ t : Fin L, 4 * (slice t).card
        ≤ ∑ t : Fin L, (M ^ 2 + 4 * M * ((P (t.1 + 1)).card - (P t.1).card)) :=
          Finset.sum_le_sum fun t _ => hslice_le t
    _ = L * M ^ 2 + 4 * M * ∑ t : Fin L, ((P (t.1 + 1)).card - (P t.1).card) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, ← Finset.mul_sum]
    _ = L * M ^ 2 + 4 * M * ∑ k ∈ Finset.range L, ((P (k + 1)).card - (P k).card) := by
          rw [Fin.sum_univ_eq_sum_range (fun k => (P (k + 1)).card - (P k).card) L]
    _ = L * M ^ 2 + 4 * M * ((P L).card - (P 0).card) := by rw [htele L]
    _ ≤ L * M ^ 2 + 4 * M * M := by
          rw [hP0, Nat.sub_zero]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hPL) _
    _ = L * M ^ 2 + 4 * M ^ 2 := by ring

/-- **Strict `|V| > 3 α` Bound on `shiftSlopeGraph M (6 * M)` for `M ≥ 7`**:
`3 * (shiftSlopeGraph M (6 * M)).indepNum < Fintype.card (ShiftSlopeVert M (6 * M))`. -/
theorem three_mul_indepNum_lt_card_shiftSlopeGraph {M : ℕ} (hM : 7 ≤ M) :
    3 * (shiftSlopeGraph M (6 * M)).indepNum < Fintype.card (ShiftSlopeVert M (6 * M)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hM
  have h4 := four_mul_indepNum_shiftSlopeGraph_le (7 + d) (6 * (7 + d))
  rw [card_shiftSlopeVert]
  have hsub : 7 + d - 1 = 6 + d := by omega
  rw [hsub]
  have hpoly : 3 * ((6 * (7 + d)) * (7 + d) ^ 2 + 4 * (7 + d) ^ 2) <
      4 * ((6 * (7 + d)) * ((7 + d) * (6 + d))) := by
    nlinarith
  linarith

/-- **Strict Fractional Chromatic Lower Bound `3 < χ_f(W(M, 6M)) ≤ 4` for All `M ≥ 7`**. -/
theorem three_lt_fractionalChromaticNumber_shiftSlopeGraph {M : ℕ} (hM : 7 ≤ M) :
    (3 : ℝ) < fractionalChromaticNumber (shiftSlopeGraph M (6 * M)) ∧
      fractionalChromaticNumber (shiftSlopeGraph M (6 * M)) ≤ 4 := by
  have hne : Nonempty (ShiftSlopeVert M (6 * M)) := nonempty_shiftSlopeVert (by omega) (by omega)
  refine ⟨?_, shiftSlopeGraph_fractionalChromaticNumber_le_four M (6 * M)⟩
  have hlt_nat := three_mul_indepNum_lt_card_shiftSlopeGraph hM
  have hlt_real : (3 : ℝ) * ((shiftSlopeGraph M (6 * M)).indepNum : ℝ) <
      (Fintype.card (ShiftSlopeVert M (6 * M)) : ℝ) := by exact_mod_cast hlt_nat
  have hind_pos : (0 : ℝ) < ((shiftSlopeGraph M (6 * M)).indepNum : ℝ) := by
    rcases hne with ⟨v₀⟩
    have hind : (shiftSlopeGraph M (6 * M)).IsIndepSet (({v₀} : Finset _) : Set _) := by simp
    have h1 : 1 ≤ (shiftSlopeGraph M (6 * M)).indepNum := by simpa using hind.card_le_indepNum
    exact_mod_cast (by omega : 0 < (shiftSlopeGraph M (6 * M)).indepNum)
  have hdiv : (3 : ℝ) <
      (Fintype.card (ShiftSlopeVert M (6 * M)) : ℝ) /
        ((shiftSlopeGraph M (6 * M)).indepNum : ℝ) :=
    (lt_div_iff₀ hind_pos).mpr hlt_real
  exact lt_of_lt_of_le hdiv (card_div_indepNum_le_fractionalChromaticNumber _)

/-- **Asymptotic Fractional Chromatic Limit `χ_f(W(M, 2K)) → 4` on Even-Layer Shift-Slope Graphs**:
For every `ε > 0`, there exist `M ≥ 2` and `K ≥ 1` such that the even-layer shift-slope graph
`W(M, 2K)` (which is triangle-free and satisfies `Λ(W(M, 2K)) = α_f(W(M, 2K)) = |V| / 2`) has
`4 - ε < fractionalChromaticNumber (shiftSlopeGraph M (2 * K)) ≤ 4`. -/
theorem exists_shiftSlopeGraph_fractionalChromaticNumber_gt {ε : ℝ} (hε : 0 < ε) :
    ∃ M K : ℕ, 2 ≤ M ∧ 1 ≤ K ∧
      4 - ε < fractionalChromaticNumber (shiftSlopeGraph M (2 * K)) ∧
      fractionalChromaticNumber (shiftSlopeGraph M (2 * K)) ≤ 4 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (12 / ε)
  let M : ℕ := max 2 (N + 1)
  let K : ℕ := M ^ 2
  have hM2 : 2 ≤ M := le_max_left _ _
  have hMN : N + 1 ≤ M := le_max_right _ _
  have hK1 : 1 ≤ K := by dsimp [K]; nlinarith
  refine ⟨M, K, hM2, hK1, ?_, shiftSlopeGraph_fractionalChromaticNumber_le_four M (2 * K)⟩
  have hne : Nonempty (ShiftSlopeVert M (2 * K)) := nonempty_shiftSlopeVert hM2 (by omega)
  have h4_nat := four_mul_indepNum_shiftSlopeGraph_le M (2 * K)
  have hcard_eq : Fintype.card (ShiftSlopeVert M (2 * K)) = 2 * M ^ 3 * (M - 1) := by
    rw [card_shiftSlopeVert]
    dsimp [K]
    ring
  have h4_bound : 4 * (shiftSlopeGraph M (2 * K)).indepNum ≤ 2 * M ^ 4 + 4 * M ^ 2 := by
    dsimp [K] at h4_nat
    linarith
  have hM_gt : 12 / ε < (M : ℝ) := by
    calc
      12 / ε < (N : ℝ) := hN
      _ < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
      _ ≤ (M : ℝ) := by exact_mod_cast hMN
  have hεM : 12 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM_gt
  have hind_pos : (0 : ℝ) < ((shiftSlopeGraph M (2 * K)).indepNum : ℝ) := by
    rcases hne with ⟨v₀⟩
    have hind : (shiftSlopeGraph M (2 * K)).IsIndepSet (({v₀} : Finset _) : Set _) := by simp
    have h1 : 1 ≤ (shiftSlopeGraph M (2 * K)).indepNum := by simpa using hind.card_le_indepNum
    exact_mod_cast (by omega : 0 < (shiftSlopeGraph M (2 * K)).indepNum)
  have hM_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
  have hsub_cast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ M)]; norm_num
  have hcard_real : (Fintype.card (ShiftSlopeVert M (2 * K)) : ℝ) =
      2 * (M : ℝ) ^ 3 * ((M : ℝ) - 1) := by
    rw [hcard_eq]
    push_cast [hsub_cast]
    ring
  have hind_real : 4 * ((shiftSlopeGraph M (2 * K)).indepNum : ℝ) ≤
      2 * (M : ℝ) ^ 4 + 4 * (M : ℝ) ^ 2 := by
    exact_mod_cast h4_bound
  have hkey : (4 - ε) * ((shiftSlopeGraph M (2 * K)).indepNum : ℝ) <
      (Fintype.card (ShiftSlopeVert M (2 * K)) : ℝ) := by
    by_cases h4ε : 4 - ε ≤ 0
    · have hneg : (4 - ε) * ((shiftSlopeGraph M (2 * K)).indepNum : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h4ε (le_of_lt hind_pos)
      have hM3_pos : (0 : ℝ) < 2 * (M : ℝ) ^ 3 := by positivity
      have hMm1_pos : (0 : ℝ) < (M : ℝ) - 1 := by linarith
      have hpos_card : (0 : ℝ) < (Fintype.card (ShiftSlopeVert M (2 * K)) : ℝ) := by
        rw [hcard_real]; exact mul_pos hM3_pos hMm1_pos
      linarith
    · push Not at h4ε
      have hmul : 4 * ((4 - ε) * ((shiftSlopeGraph M (2 * K)).indepNum : ℝ)) ≤
          (4 - ε) * (2 * (M : ℝ) ^ 4 + 4 * (M : ℝ) ^ 2) := by
        have := mul_le_mul_of_nonneg_left hind_real (le_of_lt h4ε)
        linarith
      have hstrict : (4 - ε) * (2 * (M : ℝ) ^ 4 + 4 * (M : ℝ) ^ 2) <
          4 * (2 * (M : ℝ) ^ 3 * ((M : ℝ) - 1)) := by
        have hM2_pos : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
        -- Equivalent after dividing by `2 M^2 > 0` to `4 M + 8 < ε M^2 + 2 ε`
        have h1 : 4 * (M : ℝ) + 8 < ε * (M : ℝ) ^ 2 + 2 * ε := by
          have h12M : 12 * (M : ℝ) < ε * (M : ℝ) ^ 2 := by nlinarith
          nlinarith
        nlinarith
      rw [hcard_real]
      linarith
  have hdiv : 4 - ε <
      (Fintype.card (ShiftSlopeVert M (2 * K)) : ℝ) /
        ((shiftSlopeGraph M (2 * K)).indepNum : ℝ) :=
    (lt_div_iff₀ hind_pos).mpr hkey
  exact lt_of_lt_of_le hdiv (card_div_indepNum_le_fractionalChromaticNumber _)

/-! ## Section 5: Master High-Chromatic Triangle-Free Package (`q ≥ 3`, `χ > q`, `3 < χ_f ≤ 4`) -/

/-- Explicit triangle-free graph `highChromaticShiftGraph q` (`q ≥ 3`) with `M = 2 ^ q + 1` slopes
and `L = 6 * (2 ^ q + 1)` even layers (`χ > q`, `3 < χ_f ≤ 4`, and `Λ = α_f = |V| / 2 > α`). -/
abbrev highChromaticShiftGraph (q : ℕ) :
    SimpleGraph (ShiftSlopeVert (2 ^ q + 1) (6 * (2 ^ q + 1))) :=
  shiftSlopeGraph (2 ^ q + 1) (6 * (2 ^ q + 1))

/-- **Unbounded-Chromatic Triangle-Free Auxiliary-Factor Theorem & No-Homomorphism Separation**:
For every `q ≥ 3` (in particular at `q = 4`, where `χ ≥ 5`, and for arbitrarily large `q`),
`G_q := highChromaticShiftGraph q` is triangle-free and simultaneously satisfies:
1. `¬ G_q.Colorable q` (`χ(G_q) ≥ q + 1`),
2. `3 < fractionalChromaticNumber G_q ≤ 4`,
3. `(G_q.indepNum : ℝ) < fractionalIndependenceNumber G_q` (strict gap `α(G_q) < α_f(G_q)`),
4. `auxiliaryFactor G_q = fractionalIndependenceNumber G_q` (`Λ(G_q) = α_f(G_q)`),
5. `IsEmpty (G_q →g H)` for every finite simple graph `H` that is either `q`-colorable or satisfies
   `fractionalChromaticNumber H ≤ 3`. -/
theorem highChromaticShiftGraph_auxiliaryFactor_summary (q : ℕ) (hq : 3 ≤ q) :
    (highChromaticShiftGraph q).CliqueFree 3 ∧
      ¬ (highChromaticShiftGraph q).Colorable q ∧
      (3 : ℝ) < fractionalChromaticNumber (highChromaticShiftGraph q) ∧
      fractionalChromaticNumber (highChromaticShiftGraph q) ≤ 4 ∧
      ((highChromaticShiftGraph q).indepNum : ℝ) <
        fractionalIndependenceNumber (highChromaticShiftGraph q) ∧
      auxiliaryFactor (highChromaticShiftGraph q) =
        fractionalIndependenceNumber (highChromaticShiftGraph q) := by
  let M : ℕ := 2 ^ q + 1
  have hpow : 8 ≤ 2 ^ q := by
    calc
      8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
  have hM7 : 7 ≤ M := by dsimp [M]; omega
  have h2q : 2 ^ q < M := by dsimp [M]; omega
  have hML : M ≤ 6 * M := by omega
  have heven : 6 * M = 2 * (3 * M) := by ring
  rcases three_lt_fractionalChromaticNumber_shiftSlopeGraph hM7 with ⟨hgt3, hle4⟩
  have haux : auxiliaryFactor (highChromaticShiftGraph q) =
      (3 * M : ℝ) * ((M : ℝ) * ((M - 1 : ℕ) : ℝ)) ∧
      auxiliaryFactor (highChromaticShiftGraph q) =
        fractionalIndependenceNumber (highChromaticShiftGraph q) := by
    dsimp [highChromaticShiftGraph]
    change auxiliaryFactor (shiftSlopeGraph M (6 * M)) = _ ∧ _
    rw [heven]
    have heq := shiftSlopeGraph_auxiliaryFactor_eq M (3 * M) (by omega) (by omega)
    refine ⟨?_, heq.2⟩
    rw [heq.1]
    push_cast
    ring
  have hgap : ((highChromaticShiftGraph q).indepNum : ℝ) <
      fractionalIndependenceNumber (highChromaticShiftGraph q) := by
    have h3lt := three_mul_indepNum_lt_card_shiftSlopeGraph hM7
    have h3real : (3 : ℝ) * ((highChromaticShiftGraph q).indepNum : ℝ) <
        (Fintype.card (ShiftSlopeVert M (6 * M)) : ℝ) := by exact_mod_cast h3lt
    have hfrac_eq : fractionalIndependenceNumber (highChromaticShiftGraph q) =
        (Fintype.card (ShiftSlopeVert M (6 * M)) : ℝ) / 2 := by
      rw [← haux.2, haux.1, card_shiftSlopeVert]
      push_cast
      ring
    rw [hfrac_eq]
    linarith
  exact ⟨shiftSlopeGraph_cliqueFree_three M (6 * M),
    shiftSlopeGraph_not_colorable h2q hML,
    hgt3, hle4, hgap, haux.2⟩

/-- **No-Homomorphism Corollary into Bounded-Chromatic or `χ_f ≤ 3` Targets**:
For every `q ≥ 3` and every finite simple graph `H`, if `H.Colorable q` or
`fractionalChromaticNumber H ≤ 3`, then no graph homomorphism `highChromaticShiftGraph q →g H`
exists. -/
theorem highChromaticShiftGraph_hom_isEmpty {γ : Type*} [Fintype γ] [DecidableEq γ]
    (q : ℕ) (hq : 3 ≤ q) (H : SimpleGraph γ)
    (hH : H.Colorable q ∨ fractionalChromaticNumber H ≤ 3) :
    IsEmpty (highChromaticShiftGraph q →g H) := by
  refine ⟨fun φ => ?_⟩
  rcases highChromaticShiftGraph_auxiliaryFactor_summary q hq with
    ⟨_, hnot_col, hgt3, _, _, _⟩
  rcases hH with hcolH | hcf3
  · rcases hcolH with ⟨colH⟩
    exact hnot_col ⟨colH.comp φ⟩
  · have hle := fractionalChromaticNumber_le_of_hom φ
    linarith

end LayeredShiftSlopeGraph

end TruthMines.ShannonCapacityComputability
