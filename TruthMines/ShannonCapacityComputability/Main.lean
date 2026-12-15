import TruthMines.ShannonCapacityComputability.FockSpaceCounterexample
import TruthMines.ShannonCapacityComputability.LiteralMixedCondition

/-!
# Disproof of the Unmixed Formulation of Meiburg's Conjecture 1 (Finite-Dimensional Tensor vs. Commuting-Operator Graph Capacity)

Main entry point for `TruthMines.ShannonCapacityComputability`, establishing an unbounded
multiplicative separation between the **finite-dimensional tensor-product value** and the
**infinite-dimensional Hilbert-space commuting-operator value** of the noncommutative polynomial
optimization (NPO) formulation of Alexander Meiburg, *"Bounding the Graph Capacity With Quantum
Mechanics and Finite Automata"*, *IEEE Transactions on Information Theory* **71**(5), 3305–3316
(May 2025), `DOI: 10.1109/TIT.2025.3544970` (`arXiv:2403.10985v1`, Section 6.5, Conjecture 1),
under the **unmixed §6.4.1 / Appendix-B partial-isometry / contraction transition formulation**:

1. **`meiburg_unmixed_conjecture1_disproved_forward`** &
   **`meiburg_unmixed_conjecture1_disproved_backward`**:
   For every finite vertex type `V` with `2 ≤ |V|`, on the complete graph `⊤ : SimpleGraph V`
   (where `shannonCapacity ⊤ = 1`), the finite-dimensional bipartite tensor-product value
   (defined as the supremum over all finite `ℂ^{d_A} ⊗ ℂ^{d_B}` per Meiburg's §6.4.1 embedding and
   §6.5 finite-dimensional convergence specification) equals `1` while the commuting-operator
   value satisfies `√|V| ≤ value ≤ |V|`, both under Meiburg's §6.2 forward closure
   (`IsMeiburgForwardNPO`) and under the §4.3 Algorithm-1 backwards closure
   (`IsMeiburgBackwardNPO`) with the unmixed §6.4.1 / Appendix-B transition constraints.
   Because our infinite-dimensional Cuntz–Toeplitz witness acts on
   `ℓ²(List V × List V) ≅ ℓ²(V*) ⊗̂ ℓ²(V*)` via local spatial tensor factors `A_g ⊗ I` and
   `I ⊗ A_h`, this separates **finite-dimensional** tensor models from **infinite-dimensional**
   Hilbert-space models rather than non-tensor commuting operators from spatial tensor products.
2. **`meiburg_unbounded_commuting_tensor_gap`**:
   For every threshold `M : ℝ`, there exists `k ≥ 2` such that on `K_k = (⊤ : SimpleGraph (Fin k))`,
   both finite-dimensional tensor-product values equal `1` while both commuting-operator values
   under the unmixed §6.4.1 / Appendix-B transition formulation strictly exceed `M`.
3. **Model-fidelity justification (`meiburg_section62_literal_mixed_dichotomy`)**:
   Under the literal mixed-positivity formula `0 ≤ U_{g,0} U_{0,g}† ≤ 1` written in §6.2 line 346
   of `arXiv:2403.10985v1`, both finite-dimensional tensor values on `⊤ : SimpleGraph V` still
   equal `1`, whereas Meiburg's §6.4.1 reversible-DFA completeness construction fails: on `C_5`
   (`α(C_5) = 2 < √5 ≤ Θ(C_5)`), Meiburg's Appendix-A 6-state reversible-DFA witness `meiburgC5NPO`
   is feasible and achieves exact eigenvalue `√5` under the unmixed `IsMeiburgBackwardNPO`
   constraints, while violating `IsLiteralMixedCoreValid`, and **every** `k`-state §6.4.1
   reversible-DFA embedding satisfying the literal §6.2 mixed condition is capped at `≤ 2 < √5`.

**Explicit Open Scope Boundaries:**
* Because our infinite-dimensional Cuntz–Toeplitz witness does not satisfy the literal §6.2
  mixed-positivity inequality `0 ≤ U_{g,0} U_{0,g}† ≤ 1`, **Conjecture 1 under the literal §6.2
  mixed-positivity condition remains open**.
* As direct corollaries of the universal `√|V|` lower bound under the unmixed transition
  formulation, `meiburg_commuting_values_exceed_shannonCapacity` and
  `meiburg_theorem11_join_amplification_diverges` record why the unmixed commuting-operator value
  diverges at rate `≥ √(|V| + m)` along Meiburg's §5.1 Theorem-11 graph-join sequence `G + K_m`.
  **Whether the Shannon zero-error capacity `shannonCapacity G` of general finite graphs is
  Turing-computable remains open.**
-/

set_option autoImplicit false

namespace TruthMines.ShannonCapacityComputability

open SimpleGraph TruthMines.ShannonCapacitySevenCycle

/-- **Disproof of the Unmixed §6.4.1 / Appendix-B Formulation of Meiburg's Conjecture 1
(§6.2 Forward-Closed NPO, Finite-Dimensional Tensor vs. Infinite-Dimensional Commuting-Operator)**:
For every finite vertex type `V` with `2 ≤ |V|`, on the complete graph `K_V = (⊤ : SimpleGraph V)`,
`shannonCapacity K_V = 1` and `meiburgForwardTensorValue K_V = 1`, whereas
`√|V| ≤ meiburgForwardCommutingValue K_V ≤ |V|` (so `meiburgForwardTensorValue K_V < meiburgForwardCommutingValue K_V`). -/
theorem meiburg_unmixed_conjecture1_disproved_forward {V : Type*} [Fintype V]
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

/-- **Disproof of the Unmixed §6.4.1 / Appendix-B Formulation of Meiburg's Conjecture 1
(§4.3 Algorithm-1 Backwards-Closed NPO, Finite-Dimensional Tensor vs. Infinite-Dimensional
Commuting-Operator)**:
For every finite vertex type `V` with `2 ≤ |V|`, on the complete graph `K_V = (⊤ : SimpleGraph V)`,
`shannonCapacity K_V = 1` and `meiburgBackwardTensorValue K_V = 1`, whereas
`√|V| ≤ meiburgBackwardCommutingValue K_V ≤ |V|` (so `meiburgBackwardTensorValue K_V < meiburgBackwardCommutingValue K_V`). -/
theorem meiburg_unmixed_conjecture1_disproved_backward {V : Type*} [Fintype V]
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

/-- **Unbounded Multiplicative Separation Between Infinite-Dimensional Commuting-Operator and
Finite-Dimensional Tensor-Product Values (Unmixed §6.4.1 / Appendix-B Formulation)**:
For every real threshold `M`, there exists `k ≥ 2` such that on `K_k = (⊤ : SimpleGraph (Fin k))`,
both finite-dimensional tensor-product values equal `1` while both commuting-operator values under
the unmixed §6.4.1 / Appendix-B transition constraints strictly exceed `M`. -/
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
  rcases meiburg_unmixed_conjecture1_disproved_forward (V := Fin k) hcard with ⟨_, hft, hflo, _, _⟩
  rcases meiburg_unmixed_conjecture1_disproved_backward (V := Fin k) hcard with ⟨_, hbt, hblo, _, _⟩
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

/-- Corollary of the `√|V|` lower bound: for every nonempty finite graph `G : SimpleGraph V` with
`shannonCapacity G < √|V|`, both commuting-operator NPO values strictly exceed `shannonCapacity G`. -/
theorem meiburg_commuting_values_exceed_shannonCapacity {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hG : shannonCapacity G < Real.sqrt (Fintype.card V : ℝ)) :
    shannonCapacity G < meiburgForwardCommutingValue G ∧
      shannonCapacity G < meiburgBackwardCommutingValue G :=
  ⟨lt_of_lt_of_le hG (sqrt_card_le_meiburgForwardCommutingValue G),
   lt_of_lt_of_le hG (sqrt_card_le_meiburgBackwardCommutingValue G)⟩

/-- Graph join `G + H` on `V ⊕ W` (`arXiv:2403.10985v1`, §5.1 Theorem 11): internal edges follow `G`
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
`Θ(G + K_W) = Θ(G)` (`arXiv:2403.10985v1`, §5.1 Theorem 11). -/
theorem shannonCapacity_graphJoin_top {V W : Type*} [Fintype V] [Nonempty V] [Fintype W]
    (G : SimpleGraph V) :
    shannonCapacity (graphJoin G (⊤ : SimpleGraph W)) = shannonCapacity G := by
  unfold shannonCapacity
  congr 1
  funext n
  rw [indepNum_strongPower_graphJoin_top]

/-- Corollary of the `√|V|` lower bound along Meiburg's §5.1 Theorem-11 graph-join sequence:
for every nonempty finite graph `G : SimpleGraph V` and every `m : ℕ`, the graph join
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

/-- **Model-Fidelity Justification: Unmixed §6.4.1 / Appendix-B Transitions vs. Literal §6.2 Mixed
Formula `0 ≤ U_{g,0} U_{0,g}† ≤ 1`** (supporting the unmixed transition choice; whether the
finite-dimensional tensor-product value equals the commuting-operator value under the literal §6.2
mixed inequality remains open):
1. Even under the literal §6.2 mixed condition alone, both finite-dimensional tensor values on
   `⊤ : SimpleGraph V` equal `1` for every nonempty finite `V`.
2. On `C_5 = SimpleGraph.cycleGraph 5`, Meiburg's Appendix-A 6-state reversible-DFA witness
   `meiburgC5NPO` satisfies the unmixed `IsMeiburgBackwardNPO` constraints and achieves exact
   eigenvalue `√5` (`√5 ≤ meiburgBackwardTensorValue C_5`), whereas it violates
   `IsLiteralMixedCoreValid` and every `k`-state §6.4.1 reversible-DFA embedding satisfying the
   literal §6.2 mixed condition (under either forward or backwards closure) is capped at `≤ 2 < √5`. -/
theorem meiburg_section62_literal_mixed_dichotomy {V : Type*} [Fintype V] [Nonempty V] :
    (meiburgLiteralForwardTensorValue (⊤ : SimpleGraph V) = 1 ∧
      meiburgLiteralBackwardTensorValue (⊤ : SimpleGraph V) = 1) ∧
    (IsMeiburgBackwardNPO (SimpleGraph.cycleGraph 5) meiburgC5NPO ∧
      HasHermitianSqEigenvalue (objectiveOp meiburgC5NPO) (Real.sqrt 5) ∧
      Real.sqrt 5 ≤ meiburgBackwardTensorValue (SimpleGraph.cycleGraph 5) ∧
      ¬ IsLiteralMixedCoreValid (SimpleGraph.cycleGraph 5) meiburgC5NPO) ∧
    (∀ {k : ℕ} (M : ReversiblePartialDFA (Fin 5) k)
      (op : MeiburgNPOOperatorData (Fin 5) (EuclideanSpace ℂ (Fin k × Fin k))),
      (∀ g : Fin 5, op.U_L g = kronLeft (dfaSubpermOp M g)) →
      (∀ h : Fin 5, op.U_R h = kronRight (dfaSubpermOp M h)) →
      op.D = finMaskCLM (fun p : Fin k × Fin k => p.1 = p.2) →
      (IsMeiburgLiteralForwardNPO (SimpleGraph.cycleGraph 5) op ∨
        IsMeiburgLiteralBackwardNPO (SimpleGraph.cycleGraph 5) op) →
      ∀ {lam : ℝ}, HasHermitianSqEigenvalue (objectiveOp op) lam →
        lam ≤ 2 ∧ lam < Real.sqrt 5 ∧ lam < shannonCapacity (SimpleGraph.cycleGraph 5)) :=
  ⟨⟨meiburgLiteralForwardTensorValue_top_eq_one, meiburgLiteralBackwardTensorValue_top_eq_one⟩,
   ⟨meiburgC5NPO_backwardValid, meiburgC5NPO_hasEigenvalue_sqrt5,
    sqrt_five_le_meiburgBackwardTensorValue_cycleGraph5, meiburgC5NPO_not_literalMixed⟩,
   fun {_} M op hUL hUR hD hvalid {_} hlam =>
     c5_dfaTensor_literalMixed_lt_shannonCapacity M op hUL hUR hD hvalid hlam⟩

end TruthMines.ShannonCapacityComputability
