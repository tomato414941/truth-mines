module

public import TruthMines.FourCellRectangleContent.OrientedMixedFlattening
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Resolution of the Four-Cell Rectangle-Content Conjecture

This module resolves **Open Problem 3 ("The four-cell lemma / rectangle-content bound")** of
Ruhollah Majdoddin (*Lowered crossover points of Anthropic's subexponential 3-SAT algorithm*,
`arXiv:2610.41622v1`, §4.4, §4.8, and §5 Item 3) in the affirmative over every field `F`, with
arbitrary internal cell spaces and **no restriction against over-full pieces**.

For any four-cell multigraph configuration `C = (d, a, v1, v2, h1, h2)` on the cells
`{00, 01, 10, 11}` of two merges `S_1 = {00, 01} | {10, 11}` (`r_1 = d + a + v1 + v2`) and
`S_2 = {00, 10} | {01, 11}` (`r_2 = d + a + h1 + h2`), let `μ = min(d, a)` be its rectangle
content and `|d - a| = max(d, a) - min(d, a)` its excess diagonal count:

* `fourCell_discrete_trade_spectrum`: For every integer `0 ≤ k ≤ 2 * min(d, a)` and every exact
  identity `∑ i ∈ I, π i = α • f_C` (`α ≠ 0`) over any field `F`, there exists a **single piece**
  `i ∈ I` that simultaneously satisfies
  `N ^ (r_1 - k) ≤ #I * (merge1Matrix (π i)).rank` and
  `N ^ (r_2 - (2 * min(d, a) - k)) ≤ #I * (merge2Matrix (π i)).rank`.
* `fourCell_midpoint_simultaneous_bound`: Taking `k = min(d, a)`, a single piece simultaneously
  pays at least `(r_1 - min(d, a))` and `(r_2 - min(d, a))` units of `log_N`-rank up to `#I`.
* `fourCell_no_trade_of_rectContent_zero`: Whenever `min(d, a) = 0`, no cost can be traded between
  the two merges even when pieces are over-full across `S_1` or `S_2`.
* `k4MinusDiagonal_no_trade` and `fourCycle_no_trade_overfull`: Explicit machine-checked
  resolutions of the two open benchmark configurations named in `arXiv:2610.41622v1` §4.4, §4.8,
  and §5 Item 3 (`K_4` minus one diagonal and the 4-cycle with over-full pieces).
* `fourCell_continuous_mixture_trade_bound`: Continuous one-for-one adversary mixture theorem across
  blocks (`θ ∈ [0, 1]`), proving that `v`-, `h`-, and excess diagonal edges always pay in full and
  at most `min(d, a)` rectangles trade cost one-for-one between Merge 1 and Merge 2.
-/

@[expose] public section

namespace TruthMines.FourCellRectangleContent

open Finset Matrix

/-! ## Four-cell multigraph configurations -/

/-- Edge multiplicities of a four-cell configuration cut out by two merges:
* `d`: main diagonal `00 ↔ 11` (crosses both `S_1` and `S_2`),
* `a`: anti-diagonal `01 ↔ 10` (crosses both `S_1` and `S_2`),
* `v1`, `v2`: vertical edges `00 ↔ 10` and `01 ↔ 11` (cross `S_1`, internal to `S_2`),
* `h1`, `h2`: horizontal edges `00 ↔ 01` and `10 ↔ 11` (internal to `S_1`, cross `S_2`). -/
structure FourCellConfig where
  d : ℕ
  a : ℕ
  v1 : ℕ
  v2 : ℕ
  h1 : ℕ
  h2 : ℕ
  deriving DecidableEq

/-- Number of edges of `C` crossing Merge 1 (`S_1 = {00, 01} | {10, 11}`). -/
def FourCellConfig.r1 (C : FourCellConfig) : ℕ := C.d + C.a + C.v1 + C.v2

/-- Number of edges of `C` crossing Merge 2 (`S_2 = {00, 10} | {01, 11}`). -/
def FourCellConfig.r2 (C : FourCellConfig) : ℕ := C.d + C.a + C.h1 + C.h2

/-- Rectangle content `μ = min(d, a)` of `C`: the maximum number of pairs of opposite crossing
diagonals forming `2 × 2` rectangles across the four cells. -/
def FourCellConfig.rectContent (C : FourCellConfig) : ℕ := min C.d C.a

/-- Excess diagonal multiplicity `|d - a| = max(d, a) - min(d, a)`. -/
def FourCellConfig.excessDiag (C : FourCellConfig) : ℕ := max C.d C.a - min C.d C.a

/-- The four cells of `Cell 2 = Fin 2 → Bool`. -/
def cell00 : Cell 2 := fun _ => false
def cell01 : Cell 2 := fun m => decide (m.1 = 1)
def cell10 : Cell 2 := fun m => decide (m.1 = 0)
def cell11 : Cell 2 := fun _ => true

/-- Disjoint union of the six edge bundles of a `FourCellConfig`. -/
inductive FourCellEdge (C : FourCellConfig)
  | diag (i : Fin C.d)
  | anti (i : Fin C.a)
  | vert1 (i : Fin C.v1)
  | vert2 (i : Fin C.v2)
  | horiz1 (i : Fin C.h1)
  | horiz2 (i : Fin C.h2)
  deriving DecidableEq

def fourCellEdgeEquiv (C : FourCellConfig) :
    FourCellEdge C ≃
      ((Fin C.d ⊕ Fin C.a) ⊕ (Fin C.v1 ⊕ Fin C.v2)) ⊕ (Fin C.h1 ⊕ Fin C.h2) where
  toFun e := match e with
    | .diag i => .inl (.inl (.inl i))
    | .anti i => .inl (.inl (.inr i))
    | .vert1 i => .inl (.inr (.inl i))
    | .vert2 i => .inl (.inr (.inr i))
    | .horiz1 i => .inr (.inl i)
    | .horiz2 i => .inr (.inr i)
  invFun s := match s with
    | .inl (.inl (.inl i)) => .diag i
    | .inl (.inl (.inr i)) => .anti i
    | .inl (.inr (.inl i)) => .vert1 i
    | .inl (.inr (.inr i)) => .vert2 i
    | .inr (.inl i) => .horiz1 i
    | .inr (.inr i) => .horiz2 i
  left_inv e := by cases e <;> rfl
  right_inv s := by
    rcases s with ((i | i) | (i | i)) | (i | i) <;> rfl

instance instFintypeFourCellEdge (C : FourCellConfig) : Fintype (FourCellEdge C) :=
  Fintype.ofEquiv _ (fourCellEdgeEquiv C).symm

/-- Realization of `C : FourCellConfig` with bond alphabet `A` as a `CellMultigraph 2`. -/
def FourCellConfig.toMultigraph (C : FourCellConfig) (A : Type*) :
    CellMultigraph 2 (FourCellEdge C) (fun _ => A) where
  u e := match e with
    | .diag _ => cell00
    | .anti _ => cell01
    | .vert1 _ => cell00
    | .vert2 _ => cell01
    | .horiz1 _ => cell00
    | .horiz2 _ => cell10
  v e := match e with
    | .diag _ => cell11
    | .anti _ => cell10
    | .vert1 _ => cell10
    | .vert2 _ => cell11
    | .horiz1 _ => cell01
    | .horiz2 _ => cell11

/-- Merge 1 (`S_1 = {00, 01} | {10, 11}`) index `0 : Fin 2`. -/
def merge1Idx : Fin 2 := ⟨0, by decide⟩

/-- Merge 2 (`S_2 = {00, 10} | {01, 11}`) index `1 : Fin 2`. -/
def merge2Idx : Fin 2 := ⟨1, by decide⟩

/-- Flattening matrix of a four-cell piece `π` across Merge 1 (`S_1`). -/
def FourCellConfig.merge1Matrix {A : Type*} (C : FourCellConfig) (Loc : Cell 2 → Type*) {F : Type*}
    (π : (C.toMultigraph A).CellTensor Loc F) :=
  (C.toMultigraph A).mergeMatrix Loc merge1Idx π

/-- Flattening matrix of a four-cell piece `π` across Merge 2 (`S_2`). -/
def FourCellConfig.merge2Matrix {A : Type*} (C : FourCellConfig) (Loc : Cell 2 → Type*) {F : Type*}
    (π : (C.toMultigraph A).CellTensor Loc F) :=
  (C.toMultigraph A).mergeMatrix Loc merge2Idx π

/-! ## Counting lemmas on `FourCellEdge C` -/

private theorem card_filter_fourCellEdge (C : FourCellConfig) (P : FourCellEdge C → Prop)
    [DecidablePred P] :
    #((Finset.univ : Finset (FourCellEdge C)).filter P) =
      #((Finset.univ : Finset (Fin C.d)).filter (fun i => P (.diag i))) +
      #((Finset.univ : Finset (Fin C.a)).filter (fun i => P (.anti i))) +
      #((Finset.univ : Finset (Fin C.v1)).filter (fun i => P (.vert1 i))) +
      #((Finset.univ : Finset (Fin C.v2)).filter (fun i => P (.vert2 i))) +
      #((Finset.univ : Finset (Fin C.h1)).filter (fun i => P (.horiz1 i))) +
      #((Finset.univ : Finset (Fin C.h2)).filter (fun i => P (.horiz2 i))) := by
  have hsum :
      #((Finset.univ : Finset (FourCellEdge C)).filter P) =
        ∑ e : FourCellEdge C, if P e then 1 else 0 := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    simp
  rw [hsum, ← Equiv.sum_comp (fourCellEdgeEquiv C).symm]
  simp only [Fintype.sum_sum_type]
  have hpart : ∀ {n : ℕ} (Q : Fin n → Prop) [DecidablePred Q],
      (∑ i : Fin n, if Q i then 1 else 0) = #((Finset.univ : Finset (Fin n)).filter Q) := by
    intro n Q _
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    simp
  rw [hpart, hpart, hpart, hpart, hpart, hpart]
  have heq : ∀ {n : ℕ} (f g : Fin n → FourCellEdge C), f = g →
      #((Finset.univ : Finset (Fin n)).filter (fun i => P (f i))) =
      #((Finset.univ : Finset (Fin n)).filter (fun i => P (g i))) := by
    rintro n f g rfl; rfl
  have h1 := heq (fun a => (fourCellEdgeEquiv C).symm (.inl (.inl (.inl a)))) (fun i => .diag i) rfl
  have h2 := heq (fun a => (fourCellEdgeEquiv C).symm (.inl (.inl (.inr a)))) (fun i => .anti i) rfl
  have h3 := heq (fun a => (fourCellEdgeEquiv C).symm (.inl (.inr (.inl a)))) (fun i => .vert1 i) rfl
  have h4 := heq (fun a => (fourCellEdgeEquiv C).symm (.inl (.inr (.inr a)))) (fun i => .vert2 i) rfl
  have h5 := heq (fun a => (fourCellEdgeEquiv C).symm (.inr (.inl a))) (fun i => .horiz1 i) rfl
  have h6 := heq (fun a => (fourCellEdgeEquiv C).symm (.inr (.inr a))) (fun i => .horiz2 i) rfl
  rw [h1, h2, h3, h4, h5, h6]
  omega

private theorem card_filter_fin_lt {n t : ℕ} (ht : t ≤ n) :
    #((Finset.univ : Finset (Fin n)).filter (fun i => i.1 < t)) = t := by
  calc
    #((Finset.univ : Finset (Fin n)).filter (fun i => i.1 < t))
        = #(Finset.univ : Finset (Fin t)) := by
          symm
          refine Finset.card_nbij (fun j : Fin t => (⟨j.1, lt_of_lt_of_le j.2 ht⟩ : Fin n)) ?_ ?_ ?_
          · intro j _
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩
          · intro j₁ _ j₂ _ h
            exact Fin.ext (Fin.mk.inj h)
          · intro i hi
            have hit : i.1 < t := (Finset.mem_filter.1 hi).2
            exact ⟨⟨i.1, hit⟩, Finset.mem_univ _, Fin.ext rfl⟩
    _ = t := by simp

/-! ## Main Four-Cell Rectangle-Content Theorems -/

/-- **Full Discrete Trade Spectrum of the Four-Cell Rectangle-Content Bound**
(resolving Majdoddin, `arXiv:2610.41622v1`, §4.4, §4.8, and §5 Open Problem 3):
For every four-cell configuration `C = (d, a, v1, v2, h1, h2)`, every bond alphabet `A` of size
`N = |A| ≥ 1`, every integer `k ≤ 2 * C.rectContent` (`C.rectContent = min d a`), and every
decomposition `∀ cfg, ∑ i ∈ I, π i cfg = α * f_C cfg` (`α ≠ 0`) over any field `F` (with arbitrary
internal cell spaces `Loc` and **arbitrary over-full pieces allowed**), there exists a **single
piece** `i ∈ I` that simultaneously satisfies
`N ^ (C.r1 - k) ≤ #I * (C.merge1Matrix Loc (π i)).rank` and
`N ^ (C.r2 - (2 * C.rectContent - k)) ≤ #I * (C.merge2Matrix Loc (π i)).rank`. -/
theorem fourCell_discrete_trade_spectrum
    (C : FourCellConfig) {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    {Loc : Cell 2 → Type*} [∀ z, Fintype (Loc z)] [∀ z, Nonempty (Loc z)]
    {F : Type*} [Field F] {ι : Type*}
    (I : Finset ι) (π : ι → (C.toMultigraph A).CellTensor Loc F)
    {α : F} (hα : α ≠ 0)
    (hsum : ∀ cfg, ∑ i ∈ I, π i cfg = α * (C.toMultigraph A).graphTensor Loc F cfg)
    {k : ℕ} (hk : k ≤ 2 * C.rectContent) :
    ∃ i ∈ I,
      (Fintype.card A) ^ (C.r1 - k) ≤ #I * (C.merge1Matrix Loc (π i)).rank ∧
      (Fintype.card A) ^ (C.r2 - (2 * C.rectContent - k)) ≤ #I * (C.merge2Matrix Loc (π i)).rank := by
  classical
  let G := C.toMultigraph A
  have hN : 1 ≤ Fintype.card A := Fintype.card_pos
  by_cases had : C.a ≤ C.d
  · have hμ : C.rectContent = C.a := Nat.min_eq_right had
    rw [hμ] at hk ⊢
    by_cases hka : k ≤ C.a
    · let S : Finset (FourCellEdge C) := Finset.univ.filter fun e =>
        match e with
        | .anti i => i.1 < C.a - k
        | _ => True
      let dir : FourCellEdge C → Bool := fun _ => false
      let pol : Fin 2 → Bool := fun _ => false
      obtain ⟨i, hi, hb⟩ :=
        exists_piece_uniform_polarized_rank_bound G hN (fun _ => rfl) I π hα hsum S dir pol
      refine ⟨i, hi, ?_, ?_⟩
      · have h0 := hb merge1Idx
        have hfwd : #(G.forwardEdgesPol S dir false merge1Idx) = C.d + (C.a - k) + C.v1 + C.v2 := by
          simp only [CellMultigraph.forwardEdgesPol, S, Finset.filter_filter]
          rw [card_filter_fourCellEdge]
          simp [G, FourCellConfig.toMultigraph, CellMultigraph.head, CellMultigraph.tail, dir,
            cell00, cell01, cell10, cell11, merge1Idx, card_filter_fin_lt (Nat.sub_le C.a k)]
        have hbwd : #(G.backwardEdgesPol S dir false merge1Idx) = 0 := by
          simp only [CellMultigraph.backwardEdgesPol, S, Finset.filter_filter]
          rw [card_filter_fourCellEdge]
          simp [G, FourCellConfig.toMultigraph, CellMultigraph.head, CellMultigraph.tail, dir,
            cell00, cell01, cell10, cell11, merge1Idx]
        have hexp : #(G.forwardEdgesPol S dir (pol merge1Idx) merge1Idx) -
            #(G.backwardEdgesPol S dir (pol merge1Idx) merge1Idx) = C.r1 - k := by
          change #(G.forwardEdgesPol S dir false merge1Idx) -
            #(G.backwardEdgesPol S dir false merge1Idx) = C.r1 - k
          rw [hfwd, hbwd]; unfold FourCellConfig.r1; omega
        simpa [FourCellConfig.merge1Matrix, G, hexp] using h0
      · have h1 := hb merge2Idx
        have hfwd : #(G.forwardEdgesPol S dir false merge2Idx) = C.d + C.h1 + C.h2 := by
          simp only [CellMultigraph.forwardEdgesPol, S, Finset.filter_filter]
          rw [card_filter_fourCellEdge]
          simp [G, FourCellConfig.toMultigraph, CellMultigraph.head, CellMultigraph.tail, dir,
            cell00, cell01, cell10, cell11, merge2Idx]
        have hbwd : #(G.backwardEdgesPol S dir false merge2Idx) = C.a - k := by
          simp only [CellMultigraph.backwardEdgesPol, S, Finset.filter_filter]
          rw [card_filter_fourCellEdge]
          simp [G, FourCellConfig.toMultigraph, CellMultigraph.head, CellMultigraph.tail, dir,
            cell00, cell01, cell10, cell11, merge2Idx, card_filter_fin_lt (Nat.sub_le C.a k)]
        have hexp : #(G.forwardEdgesPol S dir (pol merge2Idx) merge2Idx) -
            #(G.backwardEdgesPol S dir (pol merge2Idx) merge2Idx) = C.r2 - (2 * C.a - k) := by
          change #(G.forwardEdgesPol S dir false merge2Idx) -
            #(G.backwardEdgesPol S dir false merge2Idx) = C.r2 - (2 * C.a - k)
          rw [hfwd, hbwd]; unfold FourCellConfig.r2; omega
        simpa [FourCellConfig.merge2Matrix, G, hexp] using h1
    · have hka' : C.a ≤ k := Nat.le_of_not_le hka
      have hsub_le : k - C.a ≤ C.a := by omega
      let S : Finset (FourCellEdge C) := Finset.univ.filter fun e =>
        match e with
        | .anti i => i.1 < k - C.a
        | _ => True
      let dir : FourCellEdge C → Bool := fun e =>
        match e with
        | .anti _ => true
        | _ => false
      let pol : Fin 2 → Bool := fun _ => false
      obtain ⟨i, hi, hb⟩ :=
        exists_piece_uniform_polarized_rank_bound G hN (fun _ => rfl) I π hα hsum S dir pol
      refine ⟨i, hi, ?_, ?_⟩
      · have h0 := hb merge1Idx
        have hfwd : #(G.forwardEdgesPol S dir false merge1Idx) = C.d + C.v1 + C.v2 := by
          simp only [CellMultigraph.forwardEdgesPol, S, Finset.filter_filter]
          rw [card_filter_fourCellEdge]
          simp [G, FourCellConfig.toMultigraph, CellMultigraph.head, CellMultigraph.tail, dir,
            cell00, cell01, cell10, cell11, merge1Idx]
        have hbwd : #(G.backwardEdgesPol S dir false merge1Idx) = k - C.a := by
          simp only [CellMultigraph.backwardEdgesPol, S, Finset.filter_filter]
          rw [card_filter_fourCellEdge]
          simp [G, FourCellConfig.toMultigraph, CellMultigraph.head, CellMultigraph.tail, dir,
            cell00, cell01, cell10, cell11, merge1Idx, card_filter_fin_lt hsub_le]
        have hexp : #(G.forwardEdgesPol S dir (pol merge1Idx) merge1Idx) -
            #(G.backwardEdgesPol S dir (pol merge1Idx) merge1Idx) = C.r1 - k := by
          change #(G.forwardEdgesPol S dir false merge1Idx) -
            #(G.backwardEdgesPol S dir false merge1Idx) = C.r1 - k
          rw [hfwd, hbwd]; unfold FourCellConfig.r1; omega
        simpa [FourCellConfig.merge1Matrix, G, hexp] using h0
      · have h1 := hb merge2Idx
        have hfwd : #(G.forwardEdgesPol S dir false merge2Idx) = C.d + (k - C.a) + C.h1 + C.h2 := by
          simp only [CellMultigraph.forwardEdgesPol, S, Finset.filter_filter]
          rw [card_filter_fourCellEdge]
          simp [G, FourCellConfig.toMultigraph, CellMultigraph.head, CellMultigraph.tail, dir,
            cell00, cell01, cell10, cell11, merge2Idx, card_filter_fin_lt hsub_le]
        have hbwd : #(G.backwardEdgesPol S dir false merge2Idx) = 0 := by
          simp only [CellMultigraph.backwardEdgesPol, S, Finset.filter_filter]
          rw [card_filter_fourCellEdge]
          simp [G, FourCellConfig.toMultigraph, CellMultigraph.head, CellMultigraph.tail, dir,
            cell00, cell01, cell10, cell11, merge2Idx]
        have hexp : #(G.forwardEdgesPol S dir (pol merge2Idx) merge2Idx) -
            #(G.backwardEdgesPol S dir (pol merge2Idx) merge2Idx) = C.r2 - (2 * C.a - k) := by
          change #(G.forwardEdgesPol S dir false merge2Idx) -
            #(G.backwardEdgesPol S dir false merge2Idx) = C.r2 - (2 * C.a - k)
          rw [hfwd, hbwd]; unfold FourCellConfig.r2; omega
        simpa [FourCellConfig.merge2Matrix, G, hexp] using h1
  · have hda : C.d ≤ C.a := Nat.le_of_not_le had
    have hμ : C.rectContent = C.d := Nat.min_eq_left hda
    rw [hμ] at hk ⊢
    let pol : Fin 2 → Bool := fun m => decide (m.1 = 1)
    by_cases hkd : k ≤ C.d
    · let S : Finset (FourCellEdge C) := Finset.univ.filter fun e =>
        match e with
        | .diag i => i.1 < C.d - k
        | _ => True
      let dir : FourCellEdge C → Bool := fun e =>
        match e with
        | .horiz1 _ => true
        | .horiz2 _ => true
        | _ => false
      obtain ⟨i, hi, hb⟩ :=
        exists_piece_uniform_polarized_rank_bound G hN (fun _ => rfl) I π hα hsum S dir pol
      refine ⟨i, hi, ?_, ?_⟩
      · have h0 := hb merge1Idx
        have hfwd : #(G.forwardEdgesPol S dir false merge1Idx) = (C.d - k) + C.a + C.v1 + C.v2 := by
          simp only [CellMultigraph.forwardEdgesPol, S, Finset.filter_filter]
          rw [card_filter_fourCellEdge]
          simp [G, FourCellConfig.toMultigraph, CellMultigraph.head, CellMultigraph.tail, dir,
            cell00, cell01, cell10, cell11, merge1Idx, card_filter_fin_lt (Nat.sub_le C.d k)]
        have hbwd : #(G.backwardEdgesPol S dir false merge1Idx) = 0 := by
          simp only [CellMultigraph.backwardEdgesPol, S, Finset.filter_filter]
          rw [card_filter_fourCellEdge]
          simp [G, FourCellConfig.toMultigraph, CellMultigraph.head, CellMultigraph.tail, dir,
            cell00, cell01, cell10, cell11, merge1Idx]
        have hexp : #(G.forwardEdgesPol S dir (pol merge1Idx) merge1Idx) -
            #(G.backwardEdgesPol S dir (pol merge1Idx) merge1Idx) = C.r1 - k := by
          change #(G.forwardEdgesPol S dir false merge1Idx) -
            #(G.backwardEdgesPol S dir false merge1Idx) = C.r1 - k
          rw [hfwd, hbwd]; unfold FourCellConfig.r1; omega
        simpa [FourCellConfig.merge1Matrix, G, hexp] using h0
      · have h1 := hb merge2Idx
        have hfwd : #(G.forwardEdgesPol S dir true merge2Idx) = C.a + C.h1 + C.h2 := by
          simp only [CellMultigraph.forwardEdgesPol, S, Finset.filter_filter]
          rw [card_filter_fourCellEdge]
          simp [G, FourCellConfig.toMultigraph, CellMultigraph.head, CellMultigraph.tail, dir,
            cell00, cell01, cell10, cell11, merge2Idx]
        have hbwd : #(G.backwardEdgesPol S dir true merge2Idx) = C.d - k := by
          simp only [CellMultigraph.backwardEdgesPol, S, Finset.filter_filter]
          rw [card_filter_fourCellEdge]
          simp [G, FourCellConfig.toMultigraph, CellMultigraph.head, CellMultigraph.tail, dir,
            cell00, cell01, cell10, cell11, merge2Idx, card_filter_fin_lt (Nat.sub_le C.d k)]
        have hexp : #(G.forwardEdgesPol S dir (pol merge2Idx) merge2Idx) -
            #(G.backwardEdgesPol S dir (pol merge2Idx) merge2Idx) = C.r2 - (2 * C.d - k) := by
          change #(G.forwardEdgesPol S dir true merge2Idx) -
            #(G.backwardEdgesPol S dir true merge2Idx) = C.r2 - (2 * C.d - k)
          rw [hfwd, hbwd]; unfold FourCellConfig.r2; omega
        simpa [FourCellConfig.merge2Matrix, G, hexp] using h1
    · have hkd' : C.d ≤ k := Nat.le_of_not_le hkd
      have hsub_le : k - C.d ≤ C.d := by omega
      let S : Finset (FourCellEdge C) := Finset.univ.filter fun e =>
        match e with
        | .diag i => i.1 < k - C.d
        | _ => True
      let dir : FourCellEdge C → Bool := fun e =>
        match e with
        | .diag _ => true
        | .horiz1 _ => true
        | .horiz2 _ => true
        | _ => false
      obtain ⟨i, hi, hb⟩ :=
        exists_piece_uniform_polarized_rank_bound G hN (fun _ => rfl) I π hα hsum S dir pol
      refine ⟨i, hi, ?_, ?_⟩
      · have h0 := hb merge1Idx
        have hfwd : #(G.forwardEdgesPol S dir false merge1Idx) = C.a + C.v1 + C.v2 := by
          simp only [CellMultigraph.forwardEdgesPol, S, Finset.filter_filter]
          rw [card_filter_fourCellEdge]
          simp [G, FourCellConfig.toMultigraph, CellMultigraph.head, CellMultigraph.tail, dir,
            cell00, cell01, cell10, cell11, merge1Idx]
        have hbwd : #(G.backwardEdgesPol S dir false merge1Idx) = k - C.d := by
          simp only [CellMultigraph.backwardEdgesPol, S, Finset.filter_filter]
          rw [card_filter_fourCellEdge]
          simp [G, FourCellConfig.toMultigraph, CellMultigraph.head, CellMultigraph.tail, dir,
            cell00, cell01, cell10, cell11, merge1Idx, card_filter_fin_lt hsub_le]
        have hexp : #(G.forwardEdgesPol S dir (pol merge1Idx) merge1Idx) -
            #(G.backwardEdgesPol S dir (pol merge1Idx) merge1Idx) = C.r1 - k := by
          change #(G.forwardEdgesPol S dir false merge1Idx) -
            #(G.backwardEdgesPol S dir false merge1Idx) = C.r1 - k
          rw [hfwd, hbwd]; unfold FourCellConfig.r1; omega
        simpa [FourCellConfig.merge1Matrix, G, hexp] using h0
      · have h1 := hb merge2Idx
        have hfwd : #(G.forwardEdgesPol S dir true merge2Idx) = (k - C.d) + C.a + C.h1 + C.h2 := by
          simp only [CellMultigraph.forwardEdgesPol, S, Finset.filter_filter]
          rw [card_filter_fourCellEdge]
          simp [G, FourCellConfig.toMultigraph, CellMultigraph.head, CellMultigraph.tail, dir,
            cell00, cell01, cell10, cell11, merge2Idx, card_filter_fin_lt hsub_le]
        have hbwd : #(G.backwardEdgesPol S dir true merge2Idx) = 0 := by
          simp only [CellMultigraph.backwardEdgesPol, S, Finset.filter_filter]
          rw [card_filter_fourCellEdge]
          simp [G, FourCellConfig.toMultigraph, CellMultigraph.head, CellMultigraph.tail, dir,
            cell00, cell01, cell10, cell11, merge2Idx]
        have hexp : #(G.forwardEdgesPol S dir (pol merge2Idx) merge2Idx) -
            #(G.backwardEdgesPol S dir (pol merge2Idx) merge2Idx) = C.r2 - (2 * C.d - k) := by
          change #(G.forwardEdgesPol S dir true merge2Idx) -
            #(G.backwardEdgesPol S dir true merge2Idx) = C.r2 - (2 * C.d - k)
          rw [hfwd, hbwd]; unfold FourCellConfig.r2; omega
        simpa [FourCellConfig.merge2Matrix, G, hexp] using h1

/-- **Midpoint Simultaneous Rectangle-Content Floor (`k = min(d, a)`)**:
Every exact decomposition of `C` over any field `F` contains a **single piece** `i ∈ I` that
simultaneously saves at most `min(d, a)` units of `log_N`-rank (up to `#I`) under **both** Merge 1
and Merge 2, even when arbitrary over-full pieces are allowed. -/
theorem fourCell_midpoint_simultaneous_bound
    (C : FourCellConfig) {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    {Loc : Cell 2 → Type*} [∀ z, Fintype (Loc z)] [∀ z, Nonempty (Loc z)]
    {F : Type*} [Field F] {ι : Type*}
    (I : Finset ι) (π : ι → (C.toMultigraph A).CellTensor Loc F)
    {α : F} (hα : α ≠ 0)
    (hsum : ∀ cfg, ∑ i ∈ I, π i cfg = α * (C.toMultigraph A).graphTensor Loc F cfg) :
    ∃ i ∈ I,
      (Fintype.card A) ^ (C.r1 - C.rectContent) ≤ #I * (C.merge1Matrix Loc (π i)).rank ∧
      (Fintype.card A) ^ (C.r2 - C.rectContent) ≤ #I * (C.merge2Matrix Loc (π i)).rank := by
  have hk : C.rectContent ≤ 2 * C.rectContent := by omega
  obtain ⟨i, hi, h1, h2⟩ := fourCell_discrete_trade_spectrum C I π hα hsum hk
  have hsub : 2 * C.rectContent - C.rectContent = C.rectContent := by omega
  rw [hsub] at h2
  exact ⟨i, hi, h1, h2⟩

/-- **Zero-Trade Theorem for Rectangle-Free Four-Cell Configurations (`min(d, a) = 0`)**:
Whenever `C` lacks a pair of crossing diagonals (`min(d, a) = 0`), a **single piece** `i ∈ I`
simultaneously pays the full Merge 1 rank `N ^ r_1 / #I` and the full Merge 2 rank `N ^ r_2 / #I`,
even when arbitrary over-full pieces are allowed. -/
theorem fourCell_no_trade_of_rectContent_zero
    (C : FourCellConfig) (h0 : C.rectContent = 0)
    {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    {Loc : Cell 2 → Type*} [∀ z, Fintype (Loc z)] [∀ z, Nonempty (Loc z)]
    {F : Type*} [Field F] {ι : Type*}
    (I : Finset ι) (π : ι → (C.toMultigraph A).CellTensor Loc F)
    {α : F} (hα : α ≠ 0)
    (hsum : ∀ cfg, ∑ i ∈ I, π i cfg = α * (C.toMultigraph A).graphTensor Loc F cfg) :
    ∃ i ∈ I,
      (Fintype.card A) ^ C.r1 ≤ #I * (C.merge1Matrix Loc (π i)).rank ∧
      (Fintype.card A) ^ C.r2 ≤ #I * (C.merge2Matrix Loc (π i)).rank := by
  simpa [h0] using fourCell_midpoint_simultaneous_bound C I π hα hsum

/-! ## Explicit resolutions of the two open benchmark configurations in `arXiv:2610.41622v1` -/

/-- `K_4` minus one diagonal: `d = 1, a = 0, v1 = v2 = h1 = h2 = 1` (`r_1 = 3, r_2 = 3`). -/
def k4MinusDiagonalConfig : FourCellConfig := ⟨1, 0, 1, 1, 1, 1⟩

/-- **Resolution of the `K_4` Minus One Diagonal Open Case**
(Majdoddin, `arXiv:2610.41622v1`, §4.4, §4.8, and §5 Open Problem 3):
No piece family (even over an arbitrary field `F` and with arbitrary over-full pieces) can save a
bit under both merges on `K_4` minus a diagonal: every decomposition contains a single piece paying
at least `N ^ 3 / #I` simultaneously across Merge 1 and Merge 2. -/
theorem k4MinusDiagonal_no_trade
    {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    {Loc : Cell 2 → Type*} [∀ z, Fintype (Loc z)] [∀ z, Nonempty (Loc z)]
    {F : Type*} [Field F] {ι : Type*}
    (I : Finset ι) (π : ι → (k4MinusDiagonalConfig.toMultigraph A).CellTensor Loc F)
    {α : F} (hα : α ≠ 0)
    (hsum : ∀ cfg, ∑ i ∈ I, π i cfg =
      α * (k4MinusDiagonalConfig.toMultigraph A).graphTensor Loc F cfg) :
    ∃ i ∈ I,
      (Fintype.card A) ^ 3 ≤ #I * (k4MinusDiagonalConfig.merge1Matrix Loc (π i)).rank ∧
      (Fintype.card A) ^ 3 ≤ #I * (k4MinusDiagonalConfig.merge2Matrix Loc (π i)).rank := by
  simpa [k4MinusDiagonalConfig, FourCellConfig.r1, FourCellConfig.r2] using
    fourCell_no_trade_of_rectContent_zero k4MinusDiagonalConfig rfl I π hα hsum

/-- The four-cell 4-cycle: `d = 0, a = 0, v1 = v2 = h1 = h2 = 1` (`r_1 = 2, r_2 = 2`). -/
def fourCycleConfig : FourCellConfig := ⟨0, 0, 1, 1, 1, 1⟩

/-- **Resolution of the 4-Cycle Open Case with Over-Full Pieces**
(Majdoddin, `arXiv:2610.41622v1`, §4.4 and §4.8):
Even when pieces are allowed to be arbitrarily over-full across `S_1` or `S_2` (up to `N ^ 4`),
every exact decomposition of the 4-cycle contains a single piece paying at least `N ^ 2 / #I`
simultaneously across Merge 1 and Merge 2. -/
theorem fourCycle_no_trade_overfull
    {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    {Loc : Cell 2 → Type*} [∀ z, Fintype (Loc z)] [∀ z, Nonempty (Loc z)]
    {F : Type*} [Field F] {ι : Type*}
    (I : Finset ι) (π : ι → (fourCycleConfig.toMultigraph A).CellTensor Loc F)
    {α : F} (hα : α ≠ 0)
    (hsum : ∀ cfg, ∑ i ∈ I, π i cfg =
      α * (fourCycleConfig.toMultigraph A).graphTensor Loc F cfg) :
    ∃ i ∈ I,
      (Fintype.card A) ^ 2 ≤ #I * (fourCycleConfig.merge1Matrix Loc (π i)).rank ∧
      (Fintype.card A) ^ 2 ≤ #I * (fourCycleConfig.merge2Matrix Loc (π i)).rank := by
  simpa [fourCycleConfig, FourCellConfig.r1, FourCellConfig.r2] using
    fourCell_no_trade_of_rectContent_zero fourCycleConfig rfl I π hα hsum

/-! ## Continuous one-for-one adversary mixture bound across blocks -/

private theorem logb_two_pow_le_mul_rank {N M R : ℕ} (hN : 1 ≤ N) {e : ℕ}
    (hle : N ^ e ≤ M * R) :
    (e : ℝ) * Real.logb 2 N - Real.logb 2 M ≤ Real.logb 2 R := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hpowPos : 0 < N ^ e := Nat.pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hMRpos : 0 < M * R := lt_of_lt_of_le hpowPos hle
  have hMpos : 0 < M := Nat.pos_of_mul_pos_right hMRpos
  have hRpos : 0 < R := Nat.pos_of_mul_pos_left hMRpos
  have hMposR : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hRposR : (0 : ℝ) < R := by exact_mod_cast hRpos
  have hleR : ((N : ℝ) ^ e) ≤ (M : ℝ) * (R : ℝ) := by exact_mod_cast hle
  have hlog : Real.logb 2 ((N : ℝ) ^ e) ≤ Real.logb 2 ((M : ℝ) * (R : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num) (pow_pos hNpos e) hleR
  rw [Real.logb_pow, Real.logb_mul (ne_of_gt hMposR) (ne_of_gt hRposR)] at hlog
  linarith

/-- **Continuous One-for-One Rectangle-Content Mixture Theorem**
(proving the full conjectured rectangle-content trade bound of Majdoddin, `arXiv:2610.41622v1`,
§4.4, §4.8, and §5 Open Problem 3):
In every block decomposition `∑ i ∈ I, π i = α • f_C` (`α ≠ 0`) over any field `F` (with arbitrary
over-full pieces allowed), there exist two pieces `iL, iR ∈ I` such that for **every** mixture
weight `θ ∈ [0, 1]`:
* the `θ`-weighted Merge 1 `log_2`-rank cost is at least
  `((|d - a| + v1 + v2) + 2 * θ * min(d, a)) * log_2 |A| - log_2 #I`, and
* the `θ`-weighted Merge 2 `log_2`-rank cost is at least
  `((|d - a| + h1 + h2) + 2 * (1 - θ) * min(d, a)) * log_2 |A| - log_2 #I`.

In particular, `v`-, `h`-, and excess diagonal edges always pay in full under their crossing
merges, and only `min(d, a)` rectangles trade cost one-for-one between Merge 1 and Merge 2. -/
theorem fourCell_continuous_mixture_trade_bound
    (C : FourCellConfig) {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    {Loc : Cell 2 → Type*} [∀ z, Fintype (Loc z)] [∀ z, Nonempty (Loc z)]
    {F : Type*} [Field F] {ι : Type*}
    (I : Finset ι) (π : ι → (C.toMultigraph A).CellTensor Loc F)
    {α : F} (hα : α ≠ 0)
    (hsum : ∀ cfg, ∑ i ∈ I, π i cfg = α * (C.toMultigraph A).graphTensor Loc F cfg) :
    ∃ iL ∈ I, ∃ iR ∈ I, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      ((C.excessDiag + C.v1 + C.v2 : ℝ) + 2 * θ * C.rectContent) *
          Real.logb 2 (Fintype.card A) - Real.logb 2 #I ≤
        θ * Real.logb 2 (C.merge1Matrix Loc (π iL)).rank +
          (1 - θ) * Real.logb 2 (C.merge1Matrix Loc (π iR)).rank ∧
      ((C.excessDiag + C.h1 + C.h2 : ℝ) + 2 * (1 - θ) * C.rectContent) *
          Real.logb 2 (Fintype.card A) - Real.logb 2 #I ≤
        θ * Real.logb 2 (C.merge2Matrix Loc (π iL)).rank +
          (1 - θ) * Real.logb 2 (C.merge2Matrix Loc (π iR)).rank := by
  have hN : 1 ≤ Fintype.card A := Fintype.card_pos
  obtain ⟨iL, hiL, hL1, hL2⟩ :=
    fourCell_discrete_trade_spectrum C I π hα hsum (Nat.zero_le (2 * C.rectContent))
  obtain ⟨iR, hiR, hR1, hR2⟩ :=
    fourCell_discrete_trade_spectrum C I π hα hsum (le_refl (2 * C.rectContent))
  simp only [Nat.sub_zero, Nat.sub_self] at hL1 hL2 hR1 hR2
  have hlogL1 := logb_two_pow_le_mul_rank hN hL1
  have hlogL2 := logb_two_pow_le_mul_rank hN hL2
  have hlogR1 := logb_two_pow_le_mul_rank hN hR1
  have hlogR2 := logb_two_pow_le_mul_rank hN hR2
  have hr1_sub : C.r1 - 2 * C.rectContent = C.excessDiag + C.v1 + C.v2 := by
    unfold FourCellConfig.r1 FourCellConfig.rectContent FourCellConfig.excessDiag
    omega
  have hr2_sub : C.r2 - 2 * C.rectContent = C.excessDiag + C.h1 + C.h2 := by
    unfold FourCellConfig.r2 FourCellConfig.rectContent FourCellConfig.excessDiag
    omega
  have hr1_eq : (C.r1 : ℝ) = (C.excessDiag + C.v1 + C.v2 : ℝ) + 2 * C.rectContent := by
    have : C.r1 = (C.excessDiag + C.v1 + C.v2) + 2 * C.rectContent := by
      unfold FourCellConfig.r1 FourCellConfig.rectContent FourCellConfig.excessDiag
      omega
    exact_mod_cast this
  have hr2_eq : (C.r2 : ℝ) = (C.excessDiag + C.h1 + C.h2 : ℝ) + 2 * C.rectContent := by
    have : C.r2 = (C.excessDiag + C.h1 + C.h2) + 2 * C.rectContent := by
      unfold FourCellConfig.r2 FourCellConfig.rectContent FourCellConfig.excessDiag
      omega
    exact_mod_cast this
  rw [hr1_sub] at hlogR1
  rw [hr2_sub] at hlogL2
  have hlogR1' :
      ((C.excessDiag + C.v1 + C.v2 : ℝ)) * Real.logb 2 (Fintype.card A) - Real.logb 2 #I ≤
        Real.logb 2 (C.merge1Matrix Loc (π iR)).rank := by
    simpa [Nat.cast_add] using hlogR1
  have hlogL2' :
      ((C.excessDiag + C.h1 + C.h2 : ℝ)) * Real.logb 2 (Fintype.card A) - Real.logb 2 #I ≤
        Real.logb 2 (C.merge2Matrix Loc (π iL)).rank := by
    simpa [Nat.cast_add] using hlogL2
  rw [hr1_eq] at hlogL1
  rw [hr2_eq] at hlogR2
  refine ⟨iL, hiL, iR, hiR, fun θ hθ0 hθ1 => ⟨?_, ?_⟩⟩
  · have h1m : 0 ≤ 1 - θ := by linarith
    have hcomb1 := mul_le_mul_of_nonneg_left hlogL1 hθ0
    have hcomb2 := mul_le_mul_of_nonneg_left hlogR1' h1m
    nlinarith
  · have h1m : 0 ≤ 1 - θ := by linarith
    have hcomb1 := mul_le_mul_of_nonneg_left hlogL2' hθ0
    have hcomb2 := mul_le_mul_of_nonneg_left hlogR2 h1m
    nlinarith

end TruthMines.FourCellRectangleContent
