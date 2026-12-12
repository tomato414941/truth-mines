import TruthMines.HodgeConjecture.MultilinearBlockDeterminantBridge

/-!
# Direct-Sum `(V × U)` Pure-`V` Slot Projection and Maximum Staircase Capacity

Proves that any nonzero block-symmetric `O(V, B)` `det`-eigenform on `(V × U)^M` (with trivial
`O(V, B)` action on `U`) restricts along its pure-`V` slots to a nonzero block-symmetric
`det`-eigenform on `V` (`gottscheDirectSum_detEigen_projects_to_pureV`, powering the inductive
multi-orthogonal invariant-collapse step under real multiplication), and defines
`maxStaircaseParts n = max {k ≤ n | triangularNum k ≤ n}`.
-/

set_option autoImplicit false

namespace TruthMines.HodgeConjecture

open scoped BigOperators

section GottscheDirectSumBlockModules

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Extension of `g ∈ O(V, B)` to `V × U` acting as `g` on `V` and as the identity on the
`O(V, B)`-trivial summand `U`. -/
def prodOrthLinearEquiv (B : LinearMap.BilinForm K V) (U : Type*) [AddCommGroup U] [Module K U]
    (g : OrthogonalSubgroup B) : (V × U) ≃ₗ[K] (V × U) where
  toFun x := ((g : V ≃ₗ[K] V) x.1, x.2)
  map_add' x y := by simp [map_add]
  map_smul' c x := by simp [map_smul]
  invFun x := ((g : V ≃ₗ[K] V).symm x.1, x.2)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

/-- Diagonal `O(V, B)`-representation on `M`-slot multilinear forms over `V × U`, acting via
`g⁻¹` on the `V`-coordinate and trivially on `U`. -/
def gottscheDirectSumOrthAction (B : LinearMap.BilinForm K V)
    (U : Type*) [AddCommGroup U] [Module K U] (M : ℕ) :
    OrthogonalSubgroup B →*
      (MultilinearMap K (fun _ : Fin M => V × U) K ≃ₗ[K]
        MultilinearMap K (fun _ : Fin M => V × U) K) where
  toFun g :=
    { toLinearMap :=
        multilinearPullback M (prodOrthLinearEquiv B U g⁻¹).toLinearMap
      invFun :=
        multilinearPullback M (prodOrthLinearEquiv B U g).toLinearMap
      left_inv := fun Ψ => by
        ext w
        change Ψ (fun j => (((g⁻¹ : OrthogonalSubgroup B) : V ≃ₗ[K] V)
          ((g : V ≃ₗ[K] V) (w j).1), (w j).2)) = Ψ w
        have hEq :
            (fun j => (((g⁻¹ : OrthogonalSubgroup B) : V ≃ₗ[K] V)
              ((g : V ≃ₗ[K] V) (w j).1), (w j).2)) = w := by
          ext j
          · exact (g : V ≃ₗ[K] V).symm_apply_apply (w j).1
          · rfl
        rw [hEq]
      right_inv := fun Ψ => by
        ext w
        change Ψ (fun j => ((g : V ≃ₗ[K] V)
          (((g⁻¹ : OrthogonalSubgroup B) : V ≃ₗ[K] V) (w j).1), (w j).2)) = Ψ w
        have hEq :
            (fun j => ((g : V ≃ₗ[K] V)
              (((g⁻¹ : OrthogonalSubgroup B) : V ≃ₗ[K] V) (w j).1), (w j).2)) = w := by
          ext j
          · exact (g : V ≃ₗ[K] V).apply_symm_apply (w j).1
          · rfl
        rw [hEq] }
  map_one' := by ext Ψ w; rfl
  map_mul' _ _ := by ext Ψ w; rfl

@[simp]
theorem gottscheDirectSumOrthAction_apply (B : LinearMap.BilinForm K V)
    (U : Type*) [AddCommGroup U] [Module K U] (M : ℕ)
    (g : OrthogonalSubgroup B)
    (Ψ : MultilinearMap K (fun _ : Fin M => V × U) K)
    (w : Fin M → V × U) :
    gottscheDirectSumOrthAction B U M g Ψ w =
      Ψ (fun j => (((g⁻¹ : OrthogonalSubgroup B) : V ≃ₗ[K] V) (w j).1, (w j).2)) := rfl

theorem gottscheDirectSumOrthAction_comm_slotPerm
    (B : LinearMap.BilinForm K V) (U : Type*) [AddCommGroup U] [Module K U] (M : ℕ)
    (g : OrthogonalSubgroup B) (σ : Equiv.Perm (Fin M))
    (Ψ : MultilinearMap K (fun _ : Fin M => V × U) K) :
    gottscheDirectSumOrthAction B U M g (multilinearSlotPerm K (V × U) M σ Ψ) =
      multilinearSlotPerm K (V × U) M σ (gottscheDirectSumOrthAction B U M g Ψ) := by
  ext w
  rfl

theorem gottscheDirectSumOrthAction_mem_blockSymmetric
    (B : LinearMap.BilinForm K V) (U : Type*) [AddCommGroup U] [Module K U]
    {M : ℕ} {BIdx : Type*} (blockOf : Fin M → BIdx)
    (g : OrthogonalSubgroup B)
    {Ψ : MultilinearMap K (fun _ : Fin M => V × U) K}
    (hΨ : Ψ ∈ blockSymmetricSubmodule (K := K) (V := V × U) blockOf) :
    gottscheDirectSumOrthAction B U M g Ψ ∈
      blockSymmetricSubmodule (K := K) (V := V × U) blockOf := by
  intro σ hσ
  rw [← gottscheDirectSumOrthAction_comm_slotPerm, hΨ σ hσ]

/-- Restricted `O(V, B)`-representation on the block-symmetric Göttsche submodule
`blockSymmetricSubmodule (V := V × U) blockOf`. -/
def gottscheBlockSymmetricOrthAction
    (B : LinearMap.BilinForm K V) (U : Type*) [AddCommGroup U] [Module K U]
    {M : ℕ} {BIdx : Type*} (blockOf : Fin M → BIdx) :
    OrthogonalSubgroup B →*
      (blockSymmetricSubmodule (K := K) (V := V × U) blockOf ≃ₗ[K]
        blockSymmetricSubmodule (K := K) (V := V × U) blockOf) where
  toFun g :=
    { toFun := fun x =>
        ⟨gottscheDirectSumOrthAction B U M g x.1,
          gottscheDirectSumOrthAction_mem_blockSymmetric B U blockOf g x.2⟩
      map_add' := fun x y => by apply Subtype.ext; exact map_add _ x.1 y.1
      map_smul' := fun c x => by apply Subtype.ext; exact map_smul _ c x.1
      invFun := fun x =>
        ⟨gottscheDirectSumOrthAction B U M g⁻¹ x.1,
          gottscheDirectSumOrthAction_mem_blockSymmetric B U blockOf g⁻¹ x.2⟩
      left_inv := fun x => by
        apply Subtype.ext
        change (gottscheDirectSumOrthAction B U M g⁻¹ *
          gottscheDirectSumOrthAction B U M g) x.1 = x.1
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl
      right_inv := fun x => by
        apply Subtype.ext
        change (gottscheDirectSumOrthAction B U M g *
          gottscheDirectSumOrthAction B U M g⁻¹) x.1 = x.1
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl }
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

/-- Pure-component projection of a single slot `(v, u) ∈ V × (∀ d : Fin D, Ufam d)` indexed by
`Option (Fin D)`: `none` selects `(v, 0)` (transcendental `V`-slot of half-degree `1`), and
`some d` selects `(0, Pi.single d (u d))` (trivial `Ufam d`-slot of half-degree `d.1`). -/
def gradedSlotSingle {D : ℕ} {Ufam : Fin D → Type*}
    [∀ d, AddCommGroup (Ufam d)] [∀ d, Module K (Ufam d)]
    (c : Option (Fin D)) (x : V × (∀ d : Fin D, Ufam d)) :
    V × (∀ d : Fin D, Ufam d) :=
  match c with
  | none => (x.1, 0)
  | some d => (0, Pi.single d (x.2 d))

omit [Module K V] in
theorem sum_gradedSlotSingle {D : ℕ} {Ufam : Fin D → Type*}
    [∀ d, AddCommGroup (Ufam d)] [∀ d, Module K (Ufam d)]
    (x : V × (∀ d : Fin D, Ufam d)) :
    (∑ c : Option (Fin D), gradedSlotSingle (K := K) (V := V) c x) = x := by
  rw [Fintype.sum_option]
  dsimp [gradedSlotSingle]
  ext
  · simp [Prod.fst_sum]
  · rename_i d'
    simp [Prod.snd_sum, Finset.sum_apply]

/-- Slot-wise pure-grade projection of an `M`-tuple `w : Fin M → V × (∀ d : Fin D, Ufam d)`
along `γ : Fin M → Option (Fin D)`. -/
def gradedSlotProj {M D : ℕ} {Ufam : Fin D → Type*}
    [∀ d, AddCommGroup (Ufam d)] [∀ d, Module K (Ufam d)]
    (γ : Fin M → Option (Fin D))
    (w : Fin M → V × (∀ d : Fin D, Ufam d)) (j : Fin M) :
    V × (∀ d : Fin D, Ufam d) :=
  gradedSlotSingle (K := K) (V := V) (γ j) (w j)

/-- Partial slot projection operating only on coordinates in `A ⊆ Fin M` (for inductive multilinearity
expansion across `(Fin M → Option (Fin D))`). -/
private def hybridGradedSlot {M D : ℕ} {Ufam : Fin D → Type*}
    [∀ d, AddCommGroup (Ufam d)] [∀ d, Module K (Ufam d)]
    (A : Finset (Fin M)) (γ : ∀ j : Fin M, j ∈ A → Option (Fin D))
    (w : Fin M → V × (∀ d : Fin D, Ufam d)) (j : Fin M) :
    V × (∀ d : Fin D, Ufam d) :=
  if hj : j ∈ A then gradedSlotSingle (K := K) (V := V) (γ j hj) (w j) else w j

/-- **Multilinear Direct-Sum Graded Expansion**:
Every multilinear form `Ψ` on `(V × (∀ d : Fin D, Ufam d))^M` equals the sum of its evaluations
over all `(D + 1)^M` pure-component slot configurations `γ : Fin M → Option (Fin D)`. -/
theorem multilinear_graded_prod_sum_over_configs
    {M D : ℕ} {Ufam : Fin D → Type*}
    [∀ d, AddCommGroup (Ufam d)] [∀ d, Module K (Ufam d)]
    (Ψ : MultilinearMap K (fun _ : Fin M => V × (∀ d : Fin D, Ufam d)) K)
    (w : Fin M → V × (∀ d : Fin D, Ufam d)) :
    Ψ w = ∑ γ : Fin M → Option (Fin D),
      Ψ (gradedSlotProj (K := K) (V := V) γ w) := by
  have hAux :
      ∀ (A : Finset (Fin M)),
        Ψ w = ∑ γ : (∀ j : Fin M, j ∈ A → Option (Fin D)),
          Ψ (hybridGradedSlot (K := K) (V := V) A γ w) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      let uDef : ∀ j : Fin M, j ∈ (∅ : Finset (Fin M)) → Option (Fin D) :=
        fun _ h => False.elim (Finset.notMem_empty _ h)
      rw [Finset.sum_eq_single uDef]
      · congr 1
      · intro γ _ hNe
        exact False.elim (hNe (funext fun _ => funext fun h => False.elim (Finset.notMem_empty _ h)))
      · intro hNot
        exact False.elim (hNot (Finset.mem_univ uDef))
    | @insert a A ha ih =>
      let eSplit :
          (∀ j : Fin M, j ∈ insert a A → Option (Fin D)) ≃
            Option (Fin D) × (∀ j : Fin M, j ∈ A → Option (Fin D)) :=
        { toFun := fun γ => (γ a (Finset.mem_insert_self a A),
            fun j hj => γ j (Finset.mem_insert_of_mem hj))
          invFun := fun p j hj =>
            if hja : j = a then p.1
            else p.2 j ((Finset.mem_insert.mp hj).resolve_left hja)
          left_inv := fun γ => by
            funext j hj
            by_cases hja : j = a
            · subst hja; simp
            · simp [hja]
          right_inv := fun p => by
            rcases p with ⟨c, γ₀⟩
            apply Prod.ext
            · simp
            · funext j hj
              have hne : j ≠ a := fun h => ha (h ▸ hj)
              simp [hne] }
      rw [Fintype.sum_equiv eSplit _ (fun p => Ψ (hybridGradedSlot (insert a A) (eSplit.symm p) w))
        (fun γ => by rw [eSplit.symm_apply_apply]), Fintype.sum_prod_type_right]
      rw [ih]
      refine Finset.sum_congr rfl fun γ₀ _ => ?_
      have hUpdate :
          ∀ c : Option (Fin D),
            hybridGradedSlot (K := K) (V := V) (insert a A) (eSplit.symm (c, γ₀)) w =
              Function.update (hybridGradedSlot (K := K) (V := V) A γ₀ w) a
                (gradedSlotSingle (K := K) (V := V) c (w a)) := by
        intro c
        funext j
        by_cases hja : j = a
        · subst hja
          simp [hybridGradedSlot, eSplit]
        · have hMemIff : j ∈ insert a A ↔ j ∈ A := by simp [hja]
          by_cases hjA : j ∈ A
          · have hjIns : j ∈ insert a A := Finset.mem_insert_of_mem hjA
            simp [hybridGradedSlot, eSplit, hja, hjA, hjIns]
          · have hjNotIns : j ∉ insert a A := fun h => hjA (hMemIff.mp h)
            simp [hybridGradedSlot, hja, hjA, hjNotIns]
      simp_rw [hUpdate]
      rw [← Ψ.map_update_sum Finset.univ a
        (fun c => gradedSlotSingle (K := K) (V := V) c (w a))
        (hybridGradedSlot (K := K) (V := V) A γ₀ w), sum_gradedSlotSingle]
      have hBase : Function.update (hybridGradedSlot (K := K) (V := V) A γ₀ w) a (w a) =
          hybridGradedSlot (K := K) (V := V) A γ₀ w := by
        funext j
        by_cases hja : j = a
        · subst hja; simp [Function.update_self, hybridGradedSlot, ha]
        · simp [Function.update_of_ne hja]
      rw [hBase]
  have hUniv := hAux Finset.univ
  let eUniv : (∀ j : Fin M, j ∈ (Finset.univ : Finset (Fin M)) → Option (Fin D)) ≃
      (Fin M → Option (Fin D)) :=
    { toFun := fun γ j => γ j (Finset.mem_univ j)
      invFun := fun γ j _ => γ j
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [hUniv]
  refine Fintype.sum_equiv eUniv _ _ fun γ => ?_
  congr 1
  funext j
  simp [hybridGradedSlot, gradedSlotProj, eUniv]

/-- Extension of a permutation `τSub` of `{j : Fin M // j ∈ S}` by the identity outside `S`. -/
def extendSubtypePerm {M : ℕ} {S : Finset (Fin M)}
    (τSub : Equiv.Perm {j : Fin M // j ∈ S}) : Equiv.Perm (Fin M) where
  toFun j := if hj : j ∈ S then (τSub ⟨j, hj⟩).1 else j
  invFun j := if hj : j ∈ S then (τSub.symm ⟨j, hj⟩).1 else j
  left_inv j := by
    by_cases hj : j ∈ S
    · have hMem : (τSub ⟨j, hj⟩).1 ∈ S := (τSub ⟨j, hj⟩).2
      simp only [hj, hMem, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
    · simp [hj]
  right_inv j := by
    by_cases hj : j ∈ S
    · have hMem : (τSub.symm ⟨j, hj⟩).1 ∈ S := (τSub.symm ⟨j, hj⟩).2
      simp only [hj, hMem, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
    · simp [hj]

@[simp]
theorem extendSubtypePerm_of_mem {M : ℕ} {S : Finset (Fin M)}
    (τSub : Equiv.Perm {j : Fin M // j ∈ S}) {j : Fin M} (hj : j ∈ S) :
    extendSubtypePerm τSub j = (τSub ⟨j, hj⟩).1 := by
  simp [extendSubtypePerm, hj]

@[simp]
theorem extendSubtypePerm_of_not_mem {M : ℕ} {S : Finset (Fin M)}
    (τSub : Equiv.Perm {j : Fin M // j ∈ S}) {j : Fin M} (hj : j ∉ S) :
    extendSubtypePerm τSub j = j := by
  simp [extendSubtypePerm, hj]

/-- Embeds an `N`-tuple `v : Fin N → V` into `(V × U)^M` along `e : Fin N ≃ {j // j ∈ S}`, placing
`(v (e⁻¹ j), 0)` on `j ∈ S` and freezing `(0, u₀ j)` on `j ∉ S`. -/
def liftToGottscheSlots {U : Type*} [AddCommGroup U] [Module K U]
    {M N : ℕ} {S : Finset (Fin M)}
    (e : Fin N ≃ {j : Fin M // j ∈ S}) (u₀ : Fin M → U)
    (v : Fin N → V) (j : Fin M) : V × U :=
  if hj : j ∈ S then (v (e.symm ⟨j, hj⟩), 0) else (0, u₀ j)

/-- Pure-`V` multilinear restriction of `Ψ : MultilinearMap K (fun _ : Fin M => V × U) K` along
`e : Fin N ≃ {j // j ∈ S}` with frozen `U`-background `u₀`. -/
def restrictGottscheToPureV {U : Type*} [AddCommGroup U] [Module K U]
    {M N : ℕ} {S : Finset (Fin M)}
    (e : Fin N ≃ {j : Fin M // j ∈ S}) (u₀ : Fin M → U)
    (Ψ : MultilinearMap K (fun _ : Fin M => V × U) K) :
    MultilinearMap K (fun _ : Fin N => V) K where
  toFun v := Ψ (liftToGottscheSlots (K := K) e u₀ v)
  map_update_add' v i x y := by
    have hUpd :
        ∀ z : V,
          liftToGottscheSlots (K := K) e u₀ (Function.update v i z) =
            Function.update (liftToGottscheSlots (K := K) e u₀ v) (e i).1 (z, 0) := by
      intro z
      funext j
      by_cases hje : j = (e i).1
      · subst hje
        have hMem : (e i).1 ∈ S := (e i).2
        have hSymm : e.symm ⟨(e i).1, hMem⟩ = i := e.symm_apply_apply i
        simp [liftToGottscheSlots, hMem, hSymm]
      · simp only [Function.update_of_ne hje]
        by_cases hjS : j ∈ S
        · have hNeI : e.symm ⟨j, hjS⟩ ≠ i := by
            intro hEq
            apply hje
            have hAp := congrArg (fun t => (e t).1) hEq
            simpa using hAp
          simp [liftToGottscheSlots, hjS, hNeI]
        · simp [liftToGottscheSlots, hjS]
    have hPairAdd : ((x + y : V), (0 : U)) = (x, 0) + (y, 0) := by ext <;> simp
    rw [hUpd (x + y), hUpd x, hUpd y, hPairAdd, Ψ.map_update_add]
  map_update_smul' v i c x := by
    have hUpd :
        ∀ z : V,
          liftToGottscheSlots (K := K) e u₀ (Function.update v i z) =
            Function.update (liftToGottscheSlots (K := K) e u₀ v) (e i).1 (z, 0) := by
      intro z
      funext j
      by_cases hje : j = (e i).1
      · subst hje
        have hMem : (e i).1 ∈ S := (e i).2
        have hSymm : e.symm ⟨(e i).1, hMem⟩ = i := e.symm_apply_apply i
        simp [liftToGottscheSlots, hMem, hSymm]
      · simp only [Function.update_of_ne hje]
        by_cases hjS : j ∈ S
        · have hNeI : e.symm ⟨j, hjS⟩ ≠ i := by
            intro hEq
            apply hje
            have hAp := congrArg (fun t => (e t).1) hEq
            simpa using hAp
          simp [liftToGottscheSlots, hjS, hNeI]
        · simp [liftToGottscheSlots, hjS]
    have hPairSmul : ((c • x : V), (0 : U)) = c • ((x : V), (0 : U)) := by ext <;> simp
    rw [hUpd (c • x), hUpd x, hPairSmul, Ψ.map_update_smul]

/-- Restricting a block-symmetric `det`-eigenform on `(V × U)^M` along `e : Fin N ≃ {j // j ∈ S}`
preserves both block symmetry (with induced block map `s ↦ blockOf (e s).1`) and `det`-equivariance
under `O(V, B)`. -/
theorem restrictGottscheToPureV_mem_blockSymmetric_and_detEigen
    [CharZero K] (B : LinearMap.BilinForm K V)
    {U : Type*} [AddCommGroup U] [Module K U]
    {M N : ℕ} {BIdx : Type*} (blockOf : Fin M → BIdx)
    {S : Finset (Fin M)} (e : Fin N ≃ {j : Fin M // j ∈ S}) (u₀ : Fin M → U)
    {Ψ : MultilinearMap K (fun _ : Fin M => V × U) K}
    (hSym : Ψ ∈ blockSymmetricSubmodule (K := K) (V := V × U) blockOf)
    (hDet : Ψ ∈ oDetEigenSubmodule B (gottscheDirectSumOrthAction B U M)) :
    restrictGottscheToPureV (K := K) e u₀ Ψ ∈
        blockSymmetricSubmodule (K := K) (V := V) (fun s : Fin N => blockOf (e s).1) ∧
      restrictGottscheToPureV (K := K) e u₀ Ψ ∈
        oDetEigenSubmodule B (multilinearOrthAction B N) := by
  constructor
  · intro τ hτ
    ext v
    let τSub : Equiv.Perm {j : Fin M // j ∈ S} := e.symm.trans (τ.trans e)
    let σ : Equiv.Perm (Fin M) := extendSubtypePerm τSub
    have hσBlock : σ ∈ BlockPermSubgroup blockOf := by
      intro j
      by_cases hj : j ∈ S
      · dsimp [σ, τSub]
        rw [extendSubtypePerm_of_mem _ hj]
        have hτAt := hτ (e.symm ⟨j, hj⟩)
        simpa using hτAt
      · dsimp [σ]
        rw [extendSubtypePerm_of_not_mem _ hj]
    have hSlotEq :
        liftToGottscheSlots (K := K) e u₀ (v ∘ τ) =
          liftToGottscheSlots (K := K) e u₀ v ∘ σ := by
      funext j
      by_cases hj : j ∈ S
      · have hσMem : σ j ∈ S := by
          dsimp [σ]
          rw [extendSubtypePerm_of_mem _ hj]
          exact (τSub ⟨j, hj⟩).2
        have hSubEq : (⟨σ j, hσMem⟩ : {k : Fin M // k ∈ S}) = e (τ (e.symm ⟨j, hj⟩)) := by
          apply Subtype.ext
          dsimp [σ, τSub]
          exact extendSubtypePerm_of_mem _ hj
        simp only [Function.comp_apply, liftToGottscheSlots, hj, hσMem, ↓reduceDIte]
        rw [hSubEq, Equiv.symm_apply_apply]
      · have hσEq : σ j = j := extendSubtypePerm_of_not_mem _ hj
        simp [Function.comp_apply, liftToGottscheSlots, hj, hσEq]
    change Ψ (liftToGottscheSlots (K := K) e u₀ (v ∘ τ)) =
      Ψ (liftToGottscheSlots (K := K) e u₀ v)
    rw [hSlotEq]
    exact MultilinearMap.congr_fun (hSym σ hσBlock) (liftToGottscheSlots (K := K) e u₀ v)
  · intro g
    ext v
    have hActEq :
        liftToGottscheSlots (K := K) e u₀ (fun s => ((g⁻¹ : OrthogonalSubgroup B) : V ≃ₗ[K] V) (v s)) =
          fun j => (((g⁻¹ : OrthogonalSubgroup B) : V ≃ₗ[K] V)
            (liftToGottscheSlots (K := K) e u₀ v j).1,
            (liftToGottscheSlots (K := K) e u₀ v j).2) := by
      funext j
      by_cases hj : j ∈ S <;> simp [liftToGottscheSlots, hj]
    change Ψ (liftToGottscheSlots (K := K) e u₀
        (fun s => ((g⁻¹ : OrthogonalSubgroup B) : V ≃ₗ[K] V) (v s))) =
      orthDet B g * Ψ (liftToGottscheSlots (K := K) e u₀ v)
    rw [hActEq]
    exact MultilinearMap.congr_fun (hDet g) (liftToGottscheSlots (K := K) e u₀ v)

/-- Ungraded pure-`V` projection theorem: every nonzero block-symmetric `det`-eigenform on
`(V × U)^M` restricts along some subset `S ⊆ Fin M` (`N = S.card`) to a nonzero pure-`V`
block-symmetric `det`-eigenform. -/
theorem gottscheDirectSum_detEigen_projects_to_pureV
    [CharZero K] (B : LinearMap.BilinForm K V)
    {U : Type*} [AddCommGroup U] [Module K U]
    {M : ℕ} {BIdx : Type*} (blockOf : Fin M → BIdx)
    {Ψ : MultilinearMap K (fun _ : Fin M => V × U) K}
    (hSym : Ψ ∈ blockSymmetricSubmodule (K := K) (V := V × U) blockOf)
    (hDet : Ψ ∈ oDetEigenSubmodule B (gottscheDirectSumOrthAction B U M))
    (hNe : Ψ ≠ 0) :
    ∃ (S : Finset (Fin M)) (e : Fin S.card ≃ {j : Fin M // j ∈ S})
      (Φ : MultilinearMap K (fun _ : Fin S.card => V) K),
      Φ ∈ blockSymmetricSubmodule (K := K) (V := V) (fun s => blockOf (e s).1) ∧
      Φ ∈ oDetEigenSubmodule B (multilinearOrthAction B S.card) ∧
      Φ ≠ 0 := by
  have hExistsW : ∃ w₀ : Fin M → V × U, Ψ w₀ ≠ 0 := by
    by_contra hAll
    push Not at hAll
    apply hNe
    ext w
    exact hAll w
  obtain ⟨w₀, hw₀Ne⟩ := hExistsW
  let Ufam : Fin 1 → Type _ := fun _ => U
  let eProd : (V × (∀ d : Fin 1, Ufam d)) ≃ₗ[K] (V × U) :=
    { toFun := fun p => (p.1, p.2 0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p => (p.1, fun _ => p.2)
      left_inv := fun p => by
        ext
        · rfl
        · rename_i d; fin_cases d; rfl
      right_inv := fun _ => rfl }
  let Ψ1 : MultilinearMap K (fun _ : Fin M => V × (∀ d : Fin 1, Ufam d)) K :=
    Ψ.compLinearMap (fun _ => eProd.toLinearMap)
  let w1 : Fin M → V × (∀ d : Fin 1, Ufam d) := fun j => eProd.symm (w₀ j)
  have hΨ1Ne : Ψ1 w1 ≠ 0 := by
    have hComp : (fun j => eProd (w1 j)) = w₀ := by
      funext j
      exact eProd.apply_symm_apply (w₀ j)
    change Ψ (fun j => eProd (w1 j)) ≠ 0
    rwa [hComp]
  rw [multilinear_graded_prod_sum_over_configs (K := K) (V := V) Ψ1 w1] at hΨ1Ne
  obtain ⟨γ, _, hγNe⟩ := Finset.exists_ne_zero_of_sum_ne_zero hΨ1Ne
  let S : Finset (Fin M) := Finset.univ.filter (fun j : Fin M => γ j = none)
  let e : Fin S.card ≃ {j : Fin M // j ∈ S} :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let u₀ : Fin M → U := fun j => (eProd (gradedSlotProj (K := K) (V := V) γ w1 j)).2
  let Φ := restrictGottscheToPureV (K := K) e u₀ Ψ
  obtain ⟨hΦSym, hΦDet⟩ :=
    restrictGottscheToPureV_mem_blockSymmetric_and_detEigen B blockOf e u₀ hSym hDet
  refine ⟨S, e, Φ, hΦSym, hΦDet, ?_⟩
  intro hΦZero
  apply hγNe
  let v₀ : Fin S.card → V := fun s => (w₀ (e s).1).1
  have hEvalZero : Φ v₀ = 0 := by simp [hΦZero]
  have hMatch :
      liftToGottscheSlots (K := K) e u₀ v₀ =
        fun j => eProd.toLinearMap (gradedSlotProj (K := K) (V := V) γ w1 j) := by
    ext j
    · by_cases hj : j ∈ S
      · have hγNone : γ j = none := (Finset.mem_filter.mp hj).2
        simp [liftToGottscheSlots, hj, v₀, gradedSlotProj, gradedSlotSingle, hγNone, eProd, w1]
      · have hγSome : γ j ≠ none := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        cases hγ : γ j with
        | none => exact False.elim (hγSome hγ)
        | some d =>
          simp [liftToGottscheSlots, hj, gradedSlotProj, gradedSlotSingle, hγ, eProd]
    · by_cases hj : j ∈ S
      · have hγNone : γ j = none := (Finset.mem_filter.mp hj).2
        simp [liftToGottscheSlots, hj, gradedSlotProj, gradedSlotSingle, hγNone, eProd]
      · simp [liftToGottscheSlots, hj, u₀, eProd]
  change Ψ1 (gradedSlotProj (K := K) (V := V) γ w1) = 0
  change Ψ (fun j => eProd.toLinearMap (gradedSlotProj (K := K) (V := V) γ w1 j)) = 0
  rw [← hMatch]
  exact hEvalZero

end GottscheDirectSumBlockModules

section HeterogeneousMixedDimensionAndEquivariantSource

variable {K : Type*} [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Maximum number of distinct positive part sizes supported by a partition of `n`:
`max {k ∈ [0, n] | triangularNum k ≤ n}`. -/
def maxStaircaseParts (n : ℕ) : ℕ :=
  ((Finset.Icc 0 n).filter (fun k => triangularNum k ≤ n)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩, by simp⟩⟩

theorem triangularNum_le_iff_le_maxStaircaseParts (k n : ℕ) :
    triangularNum k ≤ n ↔ k ≤ maxStaircaseParts n := by
  let S : Finset ℕ := (Finset.Icc 0 n).filter (fun s => triangularNum s ≤ n)
  have hNe : S.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩, by simp⟩⟩
  change triangularNum k ≤ n ↔ k ≤ S.max' hNe
  constructor
  · intro hTri
    have hkLeTri : k ≤ triangularNum k := by
      have hTwo := two_mul_triangularNum k
      nlinarith
    have hkMem : k ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le k, le_trans hkLeTri hTri⟩, hTri⟩
    exact Finset.le_max' S k hkMem
  · intro hkLe
    have hMaxMem : S.max' hNe ∈ S := Finset.max'_mem S hNe
    have hMaxTri : triangularNum (S.max' hNe) ≤ n := (Finset.mem_filter.mp hMaxMem).2
    exact le_trans (triangularNum_mono hkLe) hMaxTri

end HeterogeneousMixedDimensionAndEquivariantSource

end TruthMines.HodgeConjecture
