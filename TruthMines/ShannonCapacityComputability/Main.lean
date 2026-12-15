import TruthMines.ShannonCapacityComputability.BaumslagSolitarUnitary

/-!
# Disproof of Meiburg's Conjecture 1 on Commuting-Operator vs. Tensor-Product Graph Capacity

Main entry point for `TruthMines.ShannonCapacityComputability`, disproving **Conjecture 1** of
Alexander Meiburg, *"Bounding the Graph Capacity With Quantum Mechanics and Finite Automata"*,
*IEEE Transactions on Information Theory* **71**(5), 3305–3316 (May 2025),
`DOI: 10.1109/TIT.2025.3544970` (`arXiv:2403.10985`, Section 5.5, Conjecture 1).

1. **`meiburg_conjecture1_disproved_forward`** & **`meiburg_conjecture1_disproved_backward`**:
   For every finite vertex type `V` with `2 ≤ |V|`, on the complete graph `⊤ : SimpleGraph V`
   (where `shannonCapacity ⊤ = 1`), the finite-dimensional bipartite tensor-product value equals `1`
   while the commuting-operator value satisfies `√|V| ≤ value ≤ |V|`, both under Meiburg's literal
   §5.2 forward closure (`IsMeiburgForwardNPO`) and under the Algorithm-1 backwards closure
   (`IsMeiburgBackwardNPO`).
2. **`meiburg_unbounded_commuting_tensor_gap`**:
   For every threshold `M : ℝ`, there exists `k ≥ 2` such that on `K_k = (⊤ : SimpleGraph (Fin k))`,
   both finite-dimensional tensor-product values equal `1` while both commuting-operator values
   strictly exceed `M`.
3. **`meiburg_commuting_values_exceed_shannonCapacity`** &
   **`meiburg_theorem11_join_amplification_diverges`**:
   For every nonempty finite graph `G : SimpleGraph V` with `shannonCapacity G < √|V|`, both
   commuting-operator values strictly exceed `shannonCapacity G`. Moreover, along Meiburg's
   Theorem-11 graph-join sequence `graphJoin G (⊤ : SimpleGraph (Fin m))` (`G + K_m`),
   `shannonCapacity (G + K_m) = shannonCapacity G` remains constant while both commuting-operator
   values satisfy `√(|V| + m) ≤ value` and diverge as `m → ∞`.
4. **`forwardNPO_unitary_collapses_to_zero`** & **`exists_unitary_backwardNPO_approxEigenvalue_card`**:
   Strengthening transitions to full unitaries (`IsUnitaryTransitions`) forces `D = 0` and
   `objectiveOp op = 0` under literal §5.2 forward closure on every graph with an edge, while
   achieving approximate eigenvalue `|V|` on `im(D)` under Algorithm-1 backwards closure on every
   nonempty finite graph.

The Turing-computability of `shannonCapacity G` for general finite graphs remains open.
-/

set_option autoImplicit false

namespace TruthMines.ShannonCapacityComputability

open SimpleGraph TruthMines.ShannonCapacitySevenCycle

/-- **Disproof of Meiburg's Conjecture 1 (Literal §5.2 Forward-Closed NPO)**:
For every finite vertex type `V` with `2 ≤ |V|`, on the complete graph `K_V = (⊤ : SimpleGraph V)`,
`shannonCapacity K_V = 1` and `meiburgForwardTensorValue K_V = 1`, whereas
`√|V| ≤ meiburgForwardCommutingValue K_V ≤ |V|` (so `meiburgForwardTensorValue K_V < meiburgForwardCommutingValue K_V`). -/
theorem meiburg_conjecture1_disproved_forward {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) :
    shannonCapacity (⊤ : SimpleGraph V) = 1 ∧
      meiburgForwardTensorValue (⊤ : SimpleGraph V) = 1 ∧
      Real.sqrt (Fintype.card V : ℝ) ≤ meiburgForwardCommutingValue (⊤ : SimpleGraph V) ∧
      meiburgForwardCommutingValue (⊤ : SimpleGraph V) ≤ (Fintype.card V : ℝ) ∧
      meiburgForwardTensorValue (⊤ : SimpleGraph V) <
        meiburgForwardCommutingValue (⊤ : SimpleGraph V) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hcap : shannonCapacity (⊤ : SimpleGraph V) = 1 := shannonCapacity_top
  have hten : meiburgForwardTensorValue (⊤ : SimpleGraph V) = 1 :=
    meiburgForwardTensorValue_top_eq_one
  have hlo : Real.sqrt (Fintype.card V : ℝ) ≤ meiburgForwardCommutingValue (⊤ : SimpleGraph V) :=
    sqrt_card_le_meiburgForwardCommutingValue (⊤ : SimpleGraph V)
  have hhi : meiburgForwardCommutingValue (⊤ : SimpleGraph V) ≤ (Fintype.card V : ℝ) :=
    meiburgForwardCommutingValue_le_card (⊤ : SimpleGraph V)
  have hgt1 : (1 : ℝ) < Real.sqrt (Fintype.card V : ℝ) := by
    have hk1 : (1 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast (by omega : 1 < Fintype.card V)
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (Fintype.card V : ℝ) := Real.sqrt_lt_sqrt zero_le_one hk1
  have hlt : meiburgForwardTensorValue (⊤ : SimpleGraph V) <
      meiburgForwardCommutingValue (⊤ : SimpleGraph V) := by
    rw [hten]
    exact lt_of_lt_of_le hgt1 hlo
  exact ⟨hcap, hten, hlo, hhi, hlt⟩

/-- **Disproof of Meiburg's Conjecture 1 (Algorithm-1 Backwards-Closed NPO)**:
For every finite vertex type `V` with `2 ≤ |V|`, on the complete graph `K_V = (⊤ : SimpleGraph V)`,
`shannonCapacity K_V = 1` and `meiburgBackwardTensorValue K_V = 1`, whereas
`√|V| ≤ meiburgBackwardCommutingValue K_V ≤ |V|` (so `meiburgBackwardTensorValue K_V < meiburgBackwardCommutingValue K_V`). -/
theorem meiburg_conjecture1_disproved_backward {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) :
    shannonCapacity (⊤ : SimpleGraph V) = 1 ∧
      meiburgBackwardTensorValue (⊤ : SimpleGraph V) = 1 ∧
      Real.sqrt (Fintype.card V : ℝ) ≤ meiburgBackwardCommutingValue (⊤ : SimpleGraph V) ∧
      meiburgBackwardCommutingValue (⊤ : SimpleGraph V) ≤ (Fintype.card V : ℝ) ∧
      meiburgBackwardTensorValue (⊤ : SimpleGraph V) <
        meiburgBackwardCommutingValue (⊤ : SimpleGraph V) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hcap : shannonCapacity (⊤ : SimpleGraph V) = 1 := shannonCapacity_top
  have hten : meiburgBackwardTensorValue (⊤ : SimpleGraph V) = 1 :=
    meiburgBackwardTensorValue_top_eq_one
  have hlo : Real.sqrt (Fintype.card V : ℝ) ≤ meiburgBackwardCommutingValue (⊤ : SimpleGraph V) :=
    sqrt_card_le_meiburgBackwardCommutingValue (⊤ : SimpleGraph V)
  have hhi : meiburgBackwardCommutingValue (⊤ : SimpleGraph V) ≤ (Fintype.card V : ℝ) :=
    meiburgBackwardCommutingValue_le_card (⊤ : SimpleGraph V)
  have hgt1 : (1 : ℝ) < Real.sqrt (Fintype.card V : ℝ) := by
    have hk1 : (1 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast (by omega : 1 < Fintype.card V)
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (Fintype.card V : ℝ) := Real.sqrt_lt_sqrt zero_le_one hk1
  have hlt : meiburgBackwardTensorValue (⊤ : SimpleGraph V) <
      meiburgBackwardCommutingValue (⊤ : SimpleGraph V) := by
    rw [hten]
    exact lt_of_lt_of_le hgt1 hlo
  exact ⟨hcap, hten, hlo, hhi, hlt⟩

/-- **Unbounded Multiplicative Separation Between Commuting-Operator and Tensor-Product Values**:
For every real threshold `M`, there exists `k ≥ 2` such that on `K_k = (⊤ : SimpleGraph (Fin k))`,
both finite-dimensional tensor-product values equal `1` while both commuting-operator values
strictly exceed `M`. -/
theorem meiburg_unbounded_commuting_tensor_gap (M : ℝ) :
    ∃ k : ℕ, 2 ≤ k ∧
      meiburgForwardTensorValue (⊤ : SimpleGraph (Fin k)) = 1 ∧
      meiburgBackwardTensorValue (⊤ : SimpleGraph (Fin k)) = 1 ∧
      M < meiburgForwardCommutingValue (⊤ : SimpleGraph (Fin k)) ∧
      M < meiburgBackwardCommutingValue (⊤ : SimpleGraph (Fin k)) := by
  let M₀ : ℝ := max 0 M
  let k : ℕ := max 2 (Nat.ceil (M₀ ^ 2) + 1)
  have hk2 : 2 ≤ k := le_max_left 2 _
  have hcard : 2 ≤ Fintype.card (Fin k) := by simpa [Fintype.card_fin] using hk2
  rcases meiburg_conjecture1_disproved_forward (V := Fin k) hcard with ⟨_, hft, hflo, _, _⟩
  rcases meiburg_conjecture1_disproved_backward (V := Fin k) hcard with ⟨_, hbt, hblo, _, _⟩
  have hsq_lt : M₀ ^ 2 < (k : ℝ) := by
    have hk_le : Nat.ceil (M₀ ^ 2) + 1 ≤ k := le_max_right 2 _
    calc
      M₀ ^ 2 ≤ (Nat.ceil (M₀ ^ 2) : ℝ) := Nat.le_ceil _
      _ < ((Nat.ceil (M₀ ^ 2) + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (Nat.lt_succ_self _)
      _ ≤ (k : ℝ) := Nat.cast_le.mpr hk_le
  have hM_lt_sqrt : M < Real.sqrt (Fintype.card (Fin k) : ℝ) := by
    rw [Fintype.card_fin]
    have h0 : 0 ≤ M₀ := le_max_left 0 M
    have hle : M ≤ M₀ := le_max_right 0 M
    have hlt : M₀ < Real.sqrt (k : ℝ) := by
      calc
        M₀ = Real.sqrt (M₀ ^ 2) := (Real.sqrt_sq h0).symm
        _ < Real.sqrt (k : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    exact lt_of_le_of_lt hle hlt
  exact ⟨k, hk2, hft, hbt, lt_of_lt_of_le hM_lt_sqrt hflo, lt_of_lt_of_le hM_lt_sqrt hblo⟩

/-- **Strict Failure of Commuting-Operator Capacity Convergence**:
For every nonempty finite graph `G : SimpleGraph V` with `shannonCapacity G < √|V|`, both
commuting-operator NPO values strictly exceed `shannonCapacity G`. -/
theorem meiburg_commuting_values_exceed_shannonCapacity {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hG : shannonCapacity G < Real.sqrt (Fintype.card V : ℝ)) :
    shannonCapacity G < meiburgForwardCommutingValue G ∧
      shannonCapacity G < meiburgBackwardCommutingValue G :=
  ⟨lt_of_lt_of_le hG (sqrt_card_le_meiburgForwardCommutingValue G),
   lt_of_lt_of_le hG (sqrt_card_le_meiburgBackwardCommutingValue G)⟩

/-- Graph join `G + H` on `V ⊕ W` (`arXiv:2403.10985`, §4 Theorem 11): internal edges follow `G`
and `H`, while every vertex in `V` is adjacent to every vertex in `W`. -/
def graphJoin {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) where
  Adj x y :=
    match x, y with
    | Sum.inl v₁, Sum.inl v₂ => G.Adj v₁ v₂
    | Sum.inr w₁, Sum.inr w₂ => H.Adj w₁ w₂
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
  symm.symm x y := by
    cases x <;> cases y <;> simp only
    · exact fun h => h.symm
    · exact id
    · exact id
    · exact fun h => h.symm
  loopless.irrefl x := by
    cases x <;> simp

private lemma strongPower_graphJoin_top_adj_of_proj {V W : Type*} (v₀ : V)
    (G : SimpleGraph V) {d : ℕ} {f g : Fin d → V ⊕ W} (hne : f ≠ g)
    (hcoord : ∀ i : Fin d,
      Sum.elim id (fun _ => v₀) (f i) = Sum.elim id (fun _ => v₀) (g i) ∨
        G.Adj (Sum.elim id (fun _ => v₀) (f i)) (Sum.elim id (fun _ => v₀) (g i))) :
    (strongPower (graphJoin G (⊤ : SimpleGraph W)) d).Adj f g := by
  refine ⟨hne, fun i => ?_⟩
  have hi := hcoord i
  cases hfi : f i with
  | inl v₁ =>
      cases hgi : g i with
      | inl v₂ =>
          rw [hfi, hgi] at hi
          dsimp only [Sum.elim_inl, id_eq] at hi
          exact hi.imp (congrArg Sum.inl) id
      | inr w₂ => exact Or.inr trivial
  | inr w₁ =>
      cases hgi : g i with
      | inl v₂ => exact Or.inr trivial
      | inr w₂ =>
          by_cases hw : w₁ = w₂
          · exact Or.inl (congrArg Sum.inr hw)
          · exact Or.inr hw

/-- Joining any nonempty finite graph `G` with a complete graph `⊤ : SimpleGraph W` preserves the
independence number of every strong power `d`. -/
theorem indepNum_strongPower_graphJoin_top {V W : Type*} [Fintype V] [Nonempty V] [Fintype W]
    (G : SimpleGraph V) (d : ℕ) :
    (strongPower (graphJoin G (⊤ : SimpleGraph W)) d).indepNum =
      (strongPower G d).indepNum := by
  classical
  apply le_antisymm
  · rcases (strongPower (graphJoin G (⊤ : SimpleGraph W)) d).exists_isNIndepSet_indepNum with
      ⟨s, hs, hcard⟩
    rw [← hcard]
    let v₀ : V := Classical.arbitrary V
    let π : (Fin d → V ⊕ W) → (Fin d → V) := fun f i => Sum.elim id (fun _ => v₀) (f i)
    have hinj : Set.InjOn π (s : Set (Fin d → V ⊕ W)) := by
      intro f hf g hg hπ
      by_contra hne
      exact hs hf hg hne
        (strongPower_graphJoin_top_adj_of_proj v₀ G hne fun i => Or.inl (congrFun hπ i))
    have hind : (strongPower G d).IsIndepSet ((s.image π : Finset (Fin d → V)) : Set (Fin d → V)) := by
      rw [Finset.coe_image, isIndepSet_iff]
      rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ hne hadj
      have hfg_ne : f ≠ g := fun h => hne (congrArg π h)
      exact hs hf hg hfg_ne (strongPower_graphJoin_top_adj_of_proj v₀ G hfg_ne hadj.2)
    calc
      s.card = (s.image π).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (strongPower G d).indepNum := hind.card_le_indepNum
  · rcases (strongPower G d).exists_isNIndepSet_indepNum with ⟨s, hs, hcard⟩
    rw [← hcard]
    let ι : (Fin d → V) → (Fin d → V ⊕ W) := fun f i => Sum.inl (f i)
    have hinj : Function.Injective ι := fun f g hfg =>
      funext fun i => Sum.inl.inj (congrFun hfg i)
    have hind : (strongPower (graphJoin G (⊤ : SimpleGraph W)) d).IsIndepSet
        ((s.image ι : Finset (Fin d → V ⊕ W)) : Set (Fin d → V ⊕ W)) := by
      rw [Finset.coe_image, isIndepSet_iff]
      rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ hne hadj
      have hfg_ne : f ≠ g := fun h => hne (congrArg ι h)
      refine hs hf hg hfg_ne ⟨hfg_ne, fun i => ?_⟩
      exact (hadj.2 i).imp Sum.inl.inj id
    calc
      s.card = (s.image ι).card := (Finset.card_image_of_injective s hinj).symm
      _ ≤ (strongPower (graphJoin G (⊤ : SimpleGraph W)) d).indepNum := hind.card_le_indepNum

/-- Joining any nonempty finite graph `G` with a complete graph preserves Shannon capacity:
`Θ(G + K_W) = Θ(G)` (`arXiv:2403.10985`, §4 Theorem 11). -/
theorem shannonCapacity_graphJoin_top {V W : Type*} [Fintype V] [Nonempty V] [Fintype W]
    (G : SimpleGraph V) :
    shannonCapacity (graphJoin G (⊤ : SimpleGraph W)) = shannonCapacity G := by
  unfold shannonCapacity
  congr 1
  funext n
  rw [indepNum_strongPower_graphJoin_top]

/-- **Divergence of Commuting-Operator Values Along Meiburg's Theorem-11 Graph-Join Sequence**:
For every nonempty finite graph `G : SimpleGraph V` and every `m : ℕ`, the graph join
`G_m = graphJoin G (⊤ : SimpleGraph (Fin m))` (`G + K_m`) satisfies
`shannonCapacity G_m = shannonCapacity G`, whereas both commuting-operator NPO values satisfy
`√(|V| + m) ≤ value` (hence diverge to `+∞` as `m → ∞` rather than converging to `Θ(G)`). -/
theorem meiburg_theorem11_join_amplification_diverges {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (m : ℕ) :
    let Gm := graphJoin G (⊤ : SimpleGraph (Fin m))
    shannonCapacity Gm = shannonCapacity G ∧
      Real.sqrt ((Fintype.card V : ℝ) + (m : ℝ)) ≤ meiburgForwardCommutingValue Gm ∧
      Real.sqrt ((Fintype.card V : ℝ) + (m : ℝ)) ≤ meiburgBackwardCommutingValue Gm := by
  let Gm := graphJoin G (⊤ : SimpleGraph (Fin m))
  have hcard : (Fintype.card (V ⊕ Fin m) : ℝ) = (Fintype.card V : ℝ) + (m : ℝ) := by
    simp [Fintype.card_sum, Fintype.card_fin]
  refine ⟨shannonCapacity_graphJoin_top G, ?_, ?_⟩
  · simpa [hcard] using sqrt_card_le_meiburgForwardCommutingValue Gm
  · simpa [hcard] using sqrt_card_le_meiburgBackwardCommutingValue Gm

/-- **Full-Unitary Collapse Under Literal §5.2 Forward Closure**:
On any graph `G` containing at least one edge `G.Adj g₁ g₂`, imposing unitary transitions
(`IsUnitaryTransitions op`) alongside literal §5.2 forward closure (`IsMeiburgForwardNPO G op`)
forces `op.D = 0` and `objectiveOp op = 0`. -/
theorem forwardNPO_unitary_collapses_to_zero {V : Type*} [Fintype V]
    {G : SimpleGraph V} {g₁ g₂ : V} (hadj : G.Adj g₁ g₂)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {op : MeiburgNPOOperatorData V H}
    (h : IsMeiburgForwardNPO G op) (hunit : IsUnitaryTransitions op) :
    op.D = 0 ∧ objectiveOp op = 0 := by
  have hD : op.D = 0 := h.diag_eq_zero_of_isometry hadj (hunit g₁).1 (hunit g₂).2.2.1
  exact ⟨hD, by simp [objectiveOp, hD]⟩

end TruthMines.ShannonCapacityComputability
