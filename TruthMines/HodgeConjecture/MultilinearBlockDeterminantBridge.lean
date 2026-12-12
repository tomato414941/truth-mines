import TruthMines.HodgeConjecture.PartitionCapacityAndPowerThresholds
import Mathlib.Algebra.Polynomial.Roots

/-!
# Block-Symmetrized Multilinear `O(V, B)`-Modules and Active-Block Rank Lower Bound

Defines the diagonal `O(V, B)`-representation `multilinearOrthAction B N` and slot-permutation
representation `multilinearSlotPerm K V N` on `MultilinearMap K (fun _ : Fin N => V) K`, and
proves via characteristic-zero Finset polarization and hyperbolic two-reflection `SO(V, B)`
rescaling (`card_active_blocks_ge_finrank_of_blockSymmetric_detEigen_ne_zero`) that every nonzero
block-symmetric `det`-eigenform requires at least `Module.finrank K V` distinct active blocks.
-/

set_option autoImplicit false

namespace TruthMines.HodgeConjecture

open scoped BigOperators

section MultilinearOrthogonalAndBlockSymmetry

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Diagonal pullback of `N`-slot multilinear forms along a linear endomorphism `f : V →ₗ[K] V`. -/
def multilinearPullback (N : ℕ) (f : V →ₗ[K] V) :
    MultilinearMap K (fun _ : Fin N => V) K →ₗ[K]
      MultilinearMap K (fun _ : Fin N => V) K where
  toFun Φ :=
    { toFun := fun v => Φ (fun i => f (v i))
      map_update_add' := fun v i x y => by
        have hXY :
            (fun j => f (Function.update v i (x + y) j)) =
              Function.update (fun j => f (v j)) i (f x + f y) := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [map_add]
          · simp [hji]
        have hX :
            (fun j => f (Function.update v i x j)) =
              Function.update (fun j => f (v j)) i (f x) := by
          ext j; by_cases hji : j = i <;> simp [hji]
        have hY :
            (fun j => f (Function.update v i y j)) =
              Function.update (fun j => f (v j)) i (f y) := by
          ext j; by_cases hji : j = i <;> simp [hji]
        rw [hXY, hX, hY, Φ.map_update_add]
      map_update_smul' := fun v i c x => by
        have hCX :
            (fun j => f (Function.update v i (c • x) j)) =
              Function.update (fun j => f (v j)) i (c • f x) := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [map_smul]
          · simp [hji]
        have hX :
            (fun j => f (Function.update v i x j)) =
              Function.update (fun j => f (v j)) i (f x) := by
          ext j; by_cases hji : j = i <;> simp [hji]
        rw [hCX, hX, Φ.map_update_smul] }
  map_add' _ _ := by ext v; rfl
  map_smul' _ _ := by ext v; rfl

@[simp]
theorem multilinearPullback_apply (N : ℕ) (f : V →ₗ[K] V)
    (Φ : MultilinearMap K (fun _ : Fin N => V) K) (v : Fin N → V) :
    multilinearPullback N f Φ v = Φ (fun i => f (v i)) := rfl

/-- Diagonal left representation `(ρ(g) Φ)(v) = Φ(g⁻¹ ∘ v)` of `OrthogonalSubgroup B` on
`MultilinearMap K (fun _ : Fin N => V) K`. -/
def multilinearOrthAction (B : LinearMap.BilinForm K V) (N : ℕ) :
    OrthogonalSubgroup B →*
      (MultilinearMap K (fun _ : Fin N => V) K ≃ₗ[K]
        MultilinearMap K (fun _ : Fin N => V) K) where
  toFun g :=
    { toLinearMap := multilinearPullback N (((g⁻¹ : OrthogonalSubgroup B) : V ≃ₗ[K] V) : V →ₗ[K] V)
      invFun := multilinearPullback N ((g : V ≃ₗ[K] V) : V →ₗ[K] V)
      left_inv := fun Φ => by
        ext v
        change Φ (fun i => (g⁻¹ : OrthogonalSubgroup B).1 ((g : V ≃ₗ[K] V) (v i))) = Φ v
        have hEq : (fun i => (g⁻¹ : OrthogonalSubgroup B).1 ((g : V ≃ₗ[K] V) (v i))) = v := by
          ext i
          exact (g : V ≃ₗ[K] V).symm_apply_apply (v i)
        rw [hEq]
      right_inv := fun Φ => by
        ext v
        change Φ (fun i => (g : V ≃ₗ[K] V) ((g⁻¹ : OrthogonalSubgroup B).1 (v i))) = Φ v
        have hEq : (fun i => (g : V ≃ₗ[K] V) ((g⁻¹ : OrthogonalSubgroup B).1 (v i))) = v := by
          ext i
          exact (g : V ≃ₗ[K] V).apply_symm_apply (v i)
        rw [hEq] }
  map_one' := by ext Φ v; rfl
  map_mul' g h := by ext Φ v; rfl

@[simp]
theorem multilinearOrthAction_apply (B : LinearMap.BilinForm K V) (N : ℕ)
    (g : OrthogonalSubgroup B) (Φ : MultilinearMap K (fun _ : Fin N => V) K) (v : Fin N → V) :
    multilinearOrthAction B N g Φ v = Φ (fun i => (g⁻¹ : OrthogonalSubgroup B).1 (v i)) := rfl

/-- Slot-permutation representation `(τ(σ) Φ)(v) = Φ(v ∘ σ)` of `Equiv.Perm (Fin N)` on
`MultilinearMap K (fun _ : Fin N => V) K`. -/
def multilinearSlotPerm (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (N : ℕ) :
    Equiv.Perm (Fin N) →*
      (MultilinearMap K (fun _ : Fin N => V) K ≃ₗ[K]
        MultilinearMap K (fun _ : Fin N => V) K) where
  toFun σ :=
    { toFun := fun Φ =>
        { toFun := fun v => Φ (v ∘ σ)
          map_update_add' := fun v i x y => by
            have hXY :
                Function.update v i (x + y) ∘ σ =
                  Function.update (v ∘ σ) (σ.symm i) (x + y) := by
              ext j
              by_cases hj : j = σ.symm i
              · subst hj; simp
              · have hne : σ j ≠ i := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
                simp [hj, hne]
            have hX : Function.update v i x ∘ σ = Function.update (v ∘ σ) (σ.symm i) x := by
              ext j
              by_cases hj : j = σ.symm i
              · subst hj; simp
              · have hne : σ j ≠ i := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
                simp [hj, hne]
            have hY : Function.update v i y ∘ σ = Function.update (v ∘ σ) (σ.symm i) y := by
              ext j
              by_cases hj : j = σ.symm i
              · subst hj; simp
              · have hne : σ j ≠ i := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
                simp [hj, hne]
            rw [hXY, hX, hY, Φ.map_update_add]
          map_update_smul' := fun v i c x => by
            have hCX :
                Function.update v i (c • x) ∘ σ =
                  Function.update (v ∘ σ) (σ.symm i) (c • x) := by
              ext j
              by_cases hj : j = σ.symm i
              · subst hj; simp
              · have hne : σ j ≠ i := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
                simp [hj, hne]
            have hX : Function.update v i x ∘ σ = Function.update (v ∘ σ) (σ.symm i) x := by
              ext j
              by_cases hj : j = σ.symm i
              · subst hj; simp
              · have hne : σ j ≠ i := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
                simp [hj, hne]
            rw [hCX, hX, Φ.map_update_smul] }
      map_add' := fun _ _ => by ext v; rfl
      map_smul' := fun _ _ => by ext v; rfl
      invFun := fun Φ =>
        { toFun := fun v => Φ (v ∘ σ.symm)
          map_update_add' := fun v i x y => by
            have hXY :
                Function.update v i (x + y) ∘ σ.symm =
                  Function.update (v ∘ σ.symm) (σ i) (x + y) := by
              ext j
              by_cases hj : j = σ i
              · subst hj; simp
              · have hne : σ.symm j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
                simp [hj, hne]
            have hX : Function.update v i x ∘ σ.symm = Function.update (v ∘ σ.symm) (σ i) x := by
              ext j
              by_cases hj : j = σ i
              · subst hj; simp
              · have hne : σ.symm j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
                simp [hj, hne]
            have hY : Function.update v i y ∘ σ.symm = Function.update (v ∘ σ.symm) (σ i) y := by
              ext j
              by_cases hj : j = σ i
              · subst hj; simp
              · have hne : σ.symm j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
                simp [hj, hne]
            rw [hXY, hX, hY, Φ.map_update_add]
          map_update_smul' := fun v i c x => by
            have hCX :
                Function.update v i (c • x) ∘ σ.symm =
                  Function.update (v ∘ σ.symm) (σ i) (c • x) := by
              ext j
              by_cases hj : j = σ i
              · subst hj; simp
              · have hne : σ.symm j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
                simp [hj, hne]
            have hX : Function.update v i x ∘ σ.symm = Function.update (v ∘ σ.symm) (σ i) x := by
              ext j
              by_cases hj : j = σ i
              · subst hj; simp
              · have hne : σ.symm j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
                simp [hj, hne]
            rw [hCX, hX, Φ.map_update_smul] }
      left_inv := fun Φ => by
        ext v
        change Φ ((v ∘ σ.symm) ∘ σ) = Φ v
        have hComp : (v ∘ σ.symm) ∘ σ = v := by ext i; exact congrArg v (σ.symm_apply_apply i)
        rw [hComp]
      right_inv := fun Φ => by
        ext v
        change Φ ((v ∘ σ) ∘ σ.symm) = Φ v
        have hComp : (v ∘ σ) ∘ σ.symm = v := by ext i; exact congrArg v (σ.apply_symm_apply i)
        rw [hComp] }
  map_one' := by ext Φ v; rfl
  map_mul' _ _ := by ext Φ v; rfl

@[simp]
theorem multilinearSlotPerm_apply (N : ℕ) (σ : Equiv.Perm (Fin N))
    (Φ : MultilinearMap K (fun _ : Fin N => V) K) (v : Fin N → V) :
    multilinearSlotPerm K V N σ Φ v = Φ (v ∘ σ) := rfl

/-- **Exact Commutation of Orthogonal and Slot-Permutation Actions**:
The diagonal `O(V, B)`-action commutes with every slot permutation `σ ∈ Perm (Fin N)`. -/
theorem multilinearOrthAction_comm_slotPerm
    (B : LinearMap.BilinForm K V) (N : ℕ)
    (g : OrthogonalSubgroup B) (σ : Equiv.Perm (Fin N))
    (Φ : MultilinearMap K (fun _ : Fin N => V) K) :
    multilinearOrthAction B N g (multilinearSlotPerm K V N σ Φ) =
      multilinearSlotPerm K V N σ (multilinearOrthAction B N g Φ) := by
  ext v
  rfl

/-- The submodule `⨂_b Sym^{q_b}(V*)` of `N`-slot multilinear forms invariant under all block-
preserving permutations `BlockPermSubgroup blockOf`. -/
def blockSymmetricSubmodule {N : ℕ} {BIdx : Type*} (blockOf : Fin N → BIdx) :
    Submodule K (MultilinearMap K (fun _ : Fin N => V) K) where
  carrier :=
    {Φ | ∀ σ ∈ BlockPermSubgroup blockOf, multilinearSlotPerm K V N σ Φ = Φ}
  zero_mem' σ _ := map_zero _
  add_mem' {Φ Ψ} hΦ hΨ σ hσ := by rw [map_add, hΦ σ hσ, hΨ σ hσ]
  smul_mem' c {Φ} hΦ σ hσ := by rw [map_smul, hΦ σ hσ]

/-- **Why `O(V, B)` Respects Partition Blocks**:
`multilinearOrthAction B N g` preserves `blockSymmetricSubmodule blockOf` for every `g ∈ O(V, B)`. -/
theorem multilinearOrthAction_mem_blockSymmetricSubmodule
    (B : LinearMap.BilinForm K V) {N : ℕ} {BIdx : Type*} (blockOf : Fin N → BIdx)
    (g : OrthogonalSubgroup B)
    {Φ : MultilinearMap K (fun _ : Fin N => V) K}
    (hΦ : Φ ∈ blockSymmetricSubmodule (K := K) (V := V) blockOf) :
    multilinearOrthAction B N g Φ ∈ blockSymmetricSubmodule (K := K) (V := V) blockOf := by
  intro σ hσ
  rw [← multilinearOrthAction_comm_slotPerm, hΦ σ hσ]

/-- Restricted `O(V, B)`-representation on `blockSymmetricSubmodule blockOf`. -/
def blockSymmetricOrthAction
    (B : LinearMap.BilinForm K V) {N : ℕ} {BIdx : Type*} (blockOf : Fin N → BIdx) :
    OrthogonalSubgroup B →*
      (blockSymmetricSubmodule (K := K) (V := V) blockOf ≃ₗ[K]
        blockSymmetricSubmodule (K := K) (V := V) blockOf) where
  toFun g :=
    { toFun := fun Φ =>
        ⟨multilinearOrthAction B N g Φ.1,
          multilinearOrthAction_mem_blockSymmetricSubmodule B blockOf g Φ.2⟩
      map_add' := fun _ _ => by ext v; rfl
      map_smul' := fun _ _ => by ext v; rfl
      invFun := fun Φ =>
        ⟨multilinearOrthAction B N g⁻¹ Φ.1,
          multilinearOrthAction_mem_blockSymmetricSubmodule B blockOf g⁻¹ Φ.2⟩
      left_inv := fun Φ => by
        apply Subtype.ext
        have hMul := LinearEquiv.congr_fun (map_mul (multilinearOrthAction B N) g⁻¹ g).symm Φ.1
        rw [inv_mul_cancel, map_one] at hMul
        exact hMul
      right_inv := fun Φ => by
        apply Subtype.ext
        have hMul := LinearEquiv.congr_fun (map_mul (multilinearOrthAction B N) g g⁻¹).symm Φ.1
        rw [mul_inv_cancel, map_one] at hMul
        exact hMul }
  map_one' := by ext Φ v; rfl
  map_mul' _ _ := by ext Φ v; rfl

/-- `blockSymmetrizer` commutes with `multilinearOrthAction` and projects onto
`blockSymmetricSubmodule blockOf`. -/
theorem blockSymmetrizer_equivariant_and_proj [CharZero K]
    (B : LinearMap.BilinForm K V) {N : ℕ} {BIdx : Type*} [DecidableEq BIdx]
    (blockOf : Fin N → BIdx) (Φ : MultilinearMap K (fun _ : Fin N => V) K) :
    (∀ g : OrthogonalSubgroup B,
      blockSymmetrizer (K := K) blockOf (multilinearSlotPerm K V N)
        (multilinearOrthAction B N g Φ) =
      multilinearOrthAction B N g
        (blockSymmetrizer (K := K) blockOf (multilinearSlotPerm K V N) Φ)) ∧
    blockSymmetrizer (K := K) blockOf (multilinearSlotPerm K V N) Φ ∈
      blockSymmetricSubmodule (K := K) (V := V) blockOf ∧
    (Φ ∈ blockSymmetricSubmodule (K := K) (V := V) blockOf →
      blockSymmetrizer (K := K) blockOf (multilinearSlotPerm K V N) Φ = Φ) := by
  let S := Finset.univ.filter (· ∈ BlockPermSubgroup blockOf)
  have hSNonempty : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (BlockPermSubgroup blockOf).one_mem⟩⟩
  have hCardNe : (S.card : K) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hSNonempty).ne'
  refine ⟨?_, ?_, ?_⟩
  · intro g
    dsimp [blockSymmetrizer, blockSymmetrizerSum]
    rw [map_smul, map_sum]
    rfl
  · intro τ hτ
    dsimp [blockSymmetrizer, blockSymmetrizerSum]
    rw [map_smul, map_sum]
    congr 1
    refine Finset.sum_bij (fun σ _ => τ * σ) ?_ ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      exact ⟨Finset.mem_univ _, (BlockPermSubgroup blockOf).mul_mem hτ hσ.2⟩
    · intro σa _ σb _ hEq
      exact mul_left_cancel hEq
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      refine ⟨τ⁻¹ * σ, ?_, by simp⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _,
        (BlockPermSubgroup blockOf).mul_mem ((BlockPermSubgroup blockOf).inv_mem hτ) hσ.2⟩
    · intro σ _
      rw [map_mul]
      rfl
  · intro hΦ
    dsimp [blockSymmetrizer, blockSymmetrizerSum]
    have hSum : (∑ σ ∈ S, multilinearSlotPerm K V N σ Φ) = S.card • Φ := by
      calc
        (∑ σ ∈ S, multilinearSlotPerm K V N σ Φ) = ∑ _σ ∈ S, Φ := by
          refine Finset.sum_congr rfl fun σ hσ => hΦ σ (Finset.mem_filter.mp hσ).2
        _ = S.card • Φ := Finset.sum_const Φ
    change ((S.card : K)⁻¹) • (∑ σ ∈ S, multilinearSlotPerm K V N σ Φ) = Φ
    rw [hSum, ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hCardNe, one_smul]

end MultilinearOrthogonalAndBlockSymmetry

section CharacteristicZeroBlockPolarization

variable {K : Type*} [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V]

omit [CharZero K] in
/-- Inclusion-exclusion identity over supersets `I ⊆ S ⊆ Fin q`: the signed sum
`∑_{I ⊆ S ⊆ Fin q} (-1)^{q - |S|}` equals `1` if `I = Finset.univ` and `0` otherwise. -/
theorem alternating_superset_sum_powerset {q : ℕ} (I : Finset (Fin q)) :
    (∑ S ∈ (Finset.univ : Finset (Fin q)).powerset.filter (fun S => I ⊆ S),
      (-1 : K) ^ (q - S.card)) =
      if I = Finset.univ then 1 else 0 := by
  by_cases hUniv : I = Finset.univ
  · simp only [hUniv, ↓reduceIte]
    have hFilter :
        (Finset.univ : Finset (Fin q)).powerset.filter (fun S => Finset.univ ⊆ S) = {Finset.univ} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_singleton]
      exact ⟨fun h => Finset.eq_univ_of_forall fun a => h (Finset.mem_univ a),
        fun h => h ▸ Finset.Subset.refl _⟩
    rw [hFilter, Finset.sum_singleton, Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero]
  · simp only [hUniv, ↓reduceIte]
    have hExistsOut : ∃ a₀ : Fin q, a₀ ∉ I := by
      by_contra hAll
      push Not at hAll
      exact hUniv (Finset.eq_univ_of_forall hAll)
    obtain ⟨a₀, ha₀NotI⟩ := hExistsOut
    let AllSup := (Finset.univ : Finset (Fin q)).powerset.filter (fun S => I ⊆ S)
    let Without := AllSup.filter (fun S => a₀ ∉ S)
    let WithElem := AllSup.filter (fun S => a₀ ∈ S)
    have hSplit :
        (∑ S ∈ AllSup, (-1 : K) ^ (q - S.card)) =
          (∑ S ∈ WithElem, (-1 : K) ^ (q - S.card)) +
            (∑ S ∈ Without, (-1 : K) ^ (q - S.card)) := by
      simpa [WithElem, Without] using
        (Finset.sum_filter_add_sum_filter_not AllSup (fun S => a₀ ∈ S)
          (fun S => (-1 : K) ^ (q - S.card))).symm
    have hCancel :
        (∑ S ∈ Without, (-1 : K) ^ (q - S.card)) =
          -(∑ S ∈ WithElem, (-1 : K) ^ (q - S.card)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun S _ => insert a₀ S) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [Without, WithElem, AllSup, Finset.mem_filter, Finset.mem_powerset,
          Finset.subset_univ, true_and] at hS ⊢
        exact ⟨le_trans hS.1 (Finset.subset_insert a₀ S), Finset.mem_insert_self a₀ S⟩
      · intro Sa hSa Sb hSb hEq
        simp only [Without, Finset.mem_filter] at hSa hSb
        have hErase := congrArg (fun T : Finset (Fin q) => T.erase a₀) hEq
        simpa [Finset.erase_insert hSa.2, Finset.erase_insert hSb.2] using hErase
      · intro T hT
        simp only [WithElem, Without, AllSup, Finset.mem_filter, Finset.mem_powerset,
          Finset.subset_univ, true_and] at hT ⊢
        refine ⟨T.erase a₀, ⟨?_, Finset.notMem_erase a₀ T⟩, Finset.insert_erase hT.2⟩
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun hEq => ha₀NotI (hEq ▸ hx), hT.1 hx⟩
      · intro S hS
        simp only [Without, Finset.mem_filter] at hS
        have hCardIns : (insert a₀ S).card = S.card + 1 := Finset.card_insert_of_notMem hS.2
        have hLeQ : (insert a₀ S).card ≤ q := by
          simpa using Finset.card_le_univ (insert a₀ S)
        have hSub : q - S.card = (q - (insert a₀ S).card) + 1 := by omega
        rw [hSub, pow_succ]
        ring
    rw [hSplit, hCancel, add_neg_cancel]

/-- **Symmetric Multilinear Polarization in Characteristic Zero**:
Any fully symmetric multilinear map `ψ : V^q → K` vanishing on all diagonal inputs `(u, ..., u)`
vanishes identically. -/
theorem symmetric_multilinear_eq_zero_of_const_eq_zero
    {q : ℕ} (ψ : MultilinearMap K (fun _ : Fin q => V) K)
    (hSymm : ∀ (σ : Equiv.Perm (Fin q)) (x : Fin q → V), ψ (x ∘ σ) = ψ x)
    (hDiag : ∀ u : V, ψ (fun _ => u) = 0)
    (x : Fin q → V) :
    ψ x = 0 := by
  have hZeroTotal :
      (∑ S ∈ (Finset.univ : Finset (Fin q)).powerset,
        (-1 : K) ^ (q - S.card) * ψ (fun _ => ∑ a ∈ S, x a)) = 0 := by
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [hDiag (∑ a ∈ S, x a), mul_zero]
  have hExpandEach :
      ∀ S : Finset (Fin q),
        ψ (fun _ => ∑ a ∈ S, x a) =
          ∑ f : Fin q → Fin q, if Finset.univ.image f ⊆ S then ψ (x ∘ f) else 0 := by
    intro S
    rw [MultilinearMap.map_sum_finset (f := ψ) (A := fun _ => S) (g := fun _ a => x a)]
    have hPiEq :
        Fintype.piFinset (fun _ : Fin q => S) =
          (Finset.univ : Finset (Fin q → Fin q)).filter (fun f => Finset.univ.image f ⊆ S) := by
      ext f
      simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.image_subset_iff]
      exact ⟨fun h a _ => h a, fun h a => h a trivial⟩
    rw [hPiEq, Finset.sum_filter]
    rfl
  have hSwap :
      (∑ S ∈ (Finset.univ : Finset (Fin q)).powerset,
        (-1 : K) ^ (q - S.card) * ψ (fun _ => ∑ a ∈ S, x a)) =
      ∑ f : Fin q → Fin q,
        (∑ S ∈ (Finset.univ : Finset (Fin q)).powerset.filter (fun S => Finset.univ.image f ⊆ S),
          (-1 : K) ^ (q - S.card)) * ψ (x ∘ f) := by
    simp_rw [hExpandEach, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> ring
  rw [hSwap] at hZeroTotal
  simp_rw [alternating_superset_sum_powerset] at hZeroTotal
  have hPermSum :
      (∑ f : Fin q → Fin q, (if Finset.univ.image f = Finset.univ then (1 : K) else 0) * ψ (x ∘ f)) =
        (Nat.factorial q : K) * ψ x := by
    have hFilter :
        (∑ f : Fin q → Fin q,
          (if Finset.univ.image f = Finset.univ then (1 : K) else 0) * ψ (x ∘ f)) =
        ∑ f ∈ (Finset.univ : Finset (Fin q → Fin q)).filter
          (fun f => Finset.univ.image f = Finset.univ), ψ (x ∘ f) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun f _ => ?_
      split_ifs <;> ring
    rw [hFilter]
    have hBijSum :
        (∑ σ : Equiv.Perm (Fin q), ψ (x ∘ σ)) =
          ∑ f ∈ (Finset.univ : Finset (Fin q → Fin q)).filter
            (fun f => Finset.univ.image f = Finset.univ), ψ (x ∘ f) := by
      refine Finset.sum_bij (fun σ _ => (σ : Fin q → Fin q)) ?_ ?_ ?_ ?_
      · intro σ _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Finset.eq_univ_of_forall fun a => ?_⟩
        exact Finset.mem_image.mpr ⟨σ.symm a, Finset.mem_univ _, σ.apply_symm_apply a⟩
      · intro σa _ σb _ hEq
        exact Equiv.coe_fn_injective hEq
      · intro f hf
        rw [Finset.mem_filter] at hf
        have hSurj : Function.Surjective f := fun a => by
          have ha : a ∈ Finset.univ.image f := hf.2.symm ▸ Finset.mem_univ a
          rcases Finset.mem_image.mp ha with ⟨b, _, hfb⟩
          exact ⟨b, hfb⟩
        have hBij : Function.Bijective f := Finite.surjective_iff_bijective.mp hSurj
        exact ⟨Equiv.ofBijective f hBij, Finset.mem_univ _, by ext i; rfl⟩
      · intro _ _; rfl
    rw [← hBijSum]
    have hConst : (∑ σ : Equiv.Perm (Fin q), ψ (x ∘ σ)) = ∑ _σ : Equiv.Perm (Fin q), ψ x :=
      Finset.sum_congr rfl fun σ _ => hSymm σ x
    rw [hConst, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hPermSum] at hZeroTotal
  have hFactNe : (Nat.factorial q : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  exact (mul_eq_zero.mp hZeroTotal).resolve_left hFactNe

/-- Single-block polarization step: if `Φ ∈ blockSymmetricSubmodule blockOf` vanishes whenever
every slot in block `b` receives the same vector `u` (keeping all other slots at `v`), then
`Φ v = 0`. -/
theorem blockSymmetric_eq_zero_of_fiber_const_eq_zero
    {N : ℕ} {BIdx : Type*} [DecidableEq BIdx]
    (blockOf : Fin N → BIdx)
    {Φ : MultilinearMap K (fun _ : Fin N => V) K}
    (hΦ : Φ ∈ blockSymmetricSubmodule (K := K) (V := V) blockOf)
    (b : BIdx) (v : Fin N → V)
    (hConst : ∀ u : V, Φ (fun i => if blockOf i = b then u else v i) = 0) :
    Φ v = 0 := by
  let F : Finset (Fin N) := Finset.univ.filter (fun i => blockOf i = b)
  let q : ℕ := Fintype.card {i : Fin N // i ∈ F}
  let e : Fin q ≃ {i : Fin N // i ∈ F} := (Fintype.equivFin {i : Fin N // i ∈ F}).symm
  let splice : (Fin q → V) → (Fin N → V) :=
    fun x i => if h : i ∈ F then x (e.symm ⟨i, h⟩) else v i
  have hSpliceUpd :
      ∀ [DecidableEq (Fin q)] (x : Fin q → V) (k : Fin q) (z : V),
        splice (Function.update x k z) = Function.update (splice x) (e k).1 z := by
    intro _ x k z
    let i₀ : Fin N := (e k).1
    have hi₀ : i₀ ∈ F := (e k).2
    ext i
    by_cases hi : i = i₀
    · rw [hi]
      change (if h : i₀ ∈ F then Function.update x k z (e.symm ⟨i₀, h⟩) else v i₀) =
        Function.update (splice x) i₀ z i₀
      rw [Function.update_self]
      simp only [hi₀, ↓reduceDIte]
      have hSub : (⟨i₀, hi₀⟩ : {j // j ∈ F}) = e k := Subtype.ext rfl
      rw [hSub, Equiv.symm_apply_apply, Function.update_self]
    · change (if h : i ∈ F then Function.update x k z (e.symm ⟨i, h⟩) else v i) =
        Function.update (splice x) i₀ z i
      rw [Function.update_of_ne hi]
      by_cases hMem : i ∈ F
      · simp only [splice, hMem, ↓reduceDIte]
        have hNeK : e.symm ⟨i, hMem⟩ ≠ k := by
          intro hEq
          have hSub := congrArg e hEq
          rw [Equiv.apply_symm_apply] at hSub
          exact hi (congrArg Subtype.val hSub)
        rw [Function.update_of_ne hNeK]
      · simp only [splice, hMem, ↓reduceDIte]
  let ψ : MultilinearMap K (fun _ : Fin q => V) K :=
    { toFun := fun x => Φ (splice x)
      map_update_add' := fun x k y₁ y₂ => by
        rw [hSpliceUpd x k (y₁ + y₂), hSpliceUpd x k y₁, hSpliceUpd x k y₂, Φ.map_update_add]
      map_update_smul' := fun x k c y => by
        rw [hSpliceUpd x k (c • y), hSpliceUpd x k y, Φ.map_update_smul] }
  have hΨSymm : ∀ (τ : Equiv.Perm (Fin q)) (x : Fin q → V), ψ (x ∘ τ) = ψ x := by
    intro τ x
    let σ : Equiv.Perm (Fin N) :=
      { toFun := fun i => if h : i ∈ F then (e (τ (e.symm ⟨i, h⟩))).1 else i
        invFun := fun i => if h : i ∈ F then (e (τ.symm (e.symm ⟨i, h⟩))).1 else i
        left_inv := fun i => by
          by_cases h : i ∈ F
          · have hy : (e (τ (e.symm ⟨i, h⟩))).1 ∈ F := (e (τ (e.symm ⟨i, h⟩))).2
            simp only [h, ↓reduceDIte]
            simp only [hy, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply,
              Equiv.apply_symm_apply]
          · simp only [h, ↓reduceDIte]
        right_inv := fun i => by
          by_cases h : i ∈ F
          · have hy : (e (τ.symm (e.symm ⟨i, h⟩))).1 ∈ F := (e (τ.symm (e.symm ⟨i, h⟩))).2
            simp only [h, ↓reduceDIte]
            simp only [hy, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply,
              Equiv.apply_symm_apply]
          · simp only [h, ↓reduceDIte] }
    have hσMem : σ ∈ BlockPermSubgroup blockOf := by
      intro i
      dsimp [σ]
      by_cases h : i ∈ F
      · simp only [h, ↓reduceDIte]
        have hSrc : blockOf i = b := (Finset.mem_filter.mp h).2
        have hDst : blockOf (e (τ (e.symm ⟨i, h⟩))).1 = b :=
          (Finset.mem_filter.mp (e (τ (e.symm ⟨i, h⟩))).2).2
        rw [hSrc, hDst]
      · simp only [h, ↓reduceDIte]
    have hSplice : splice (x ∘ τ) = splice x ∘ σ := by
      ext i
      by_cases h : i ∈ F
      · have hy : (e (τ (e.symm ⟨i, h⟩))).1 ∈ F := (e (τ (e.symm ⟨i, h⟩))).2
        change (if h' : i ∈ F then x (τ (e.symm ⟨i, h'⟩)) else v i) =
          splice x (if h' : i ∈ F then (e (τ (e.symm ⟨i, h'⟩))).1 else i)
        simp only [h, ↓reduceDIte]
        change x (τ (e.symm ⟨i, h⟩)) =
          if h' : (e (τ (e.symm ⟨i, h⟩))).1 ∈ F then
            x (e.symm ⟨(e (τ (e.symm ⟨i, h⟩))).1, h'⟩)
          else v (e (τ (e.symm ⟨i, h⟩))).1
        simp only [hy, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
      · change (if h' : i ∈ F then x (τ (e.symm ⟨i, h'⟩)) else v i) =
          splice x (if h' : i ∈ F then (e (τ (e.symm ⟨i, h'⟩))).1 else i)
        simp only [h, ↓reduceDIte, splice]
    change Φ (splice (x ∘ τ)) = Φ (splice x)
    rw [hSplice]
    exact MultilinearMap.congr_fun (hΦ σ hσMem) (splice x)
  have hΨDiag : ∀ u : V, ψ (fun _ => u) = 0 := by
    intro u
    change Φ (splice (fun _ => u)) = 0
    have hEq : splice (fun _ => u) = (fun i => if blockOf i = b then u else v i) := by
      ext i
      dsimp [splice]
      by_cases h : blockOf i = b
      · have hMem : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        simp [hMem, h]
      · have hNot : i ∉ F := fun hMem => h (Finset.mem_filter.mp hMem).2
        simp [hNot, h]
    rw [hEq]
    exact hConst u
  have hTarget : splice (fun k => v (e k).1) = v := by
    ext i
    dsimp [splice]
    split_ifs with h
    · simp [Equiv.apply_symm_apply]
    · rfl
  have hZero := symmetric_multilinear_eq_zero_of_const_eq_zero ψ hΨSymm hΨDiag (fun k => v (e k).1)
  change Φ (splice (fun k => v (e k).1)) = 0 at hZero
  rwa [hTarget] at hZero

/-- **Multi-Block Polarization Theorem**:
Every block-symmetric multilinear form `Φ ∈ blockSymmetricSubmodule blockOf` over a characteristic-
zero field `K` that vanishes on all block-constant tuples `i ↦ w (blockOf i)` vanishes identically. -/
theorem blockSymmetric_eq_zero_of_blockConstant_eq_zero
    {N : ℕ} {BIdx : Type*} [DecidableEq BIdx]
    (blockOf : Fin N → BIdx)
    {Φ : MultilinearMap K (fun _ : Fin N => V) K}
    (hΦ : Φ ∈ blockSymmetricSubmodule (K := K) (V := V) blockOf)
    (hBlockConst : ∀ w : BIdx → V, Φ (fun i => w (blockOf i)) = 0) :
    Φ = 0 := by
  suffices hStep :
      ∀ (Rem : Finset BIdx) (v : Fin N → V),
        (∀ i j : Fin N, blockOf i = blockOf j → blockOf i ∉ Rem → v i = v j) →
        Φ v = 0 by
    ext v
    exact hStep (Finset.univ.image blockOf) v fun i _ _ hNot =>
      False.elim (hNot (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  intro Rem
  induction Rem using Finset.induction_on with
  | empty =>
    intro v hvConst
    classical
    let w : BIdx → V :=
      fun b => if h : ∃ i : Fin N, blockOf i = b then v (Classical.choose h) else 0
    have hw : (fun i => w (blockOf i)) = v := by
      ext i
      have hex : ∃ j : Fin N, blockOf j = blockOf i := ⟨i, rfl⟩
      dsimp [w]
      simp only [hex, ↓reduceDIte]
      exact hvConst (Classical.choose hex) i (Classical.choose_spec hex) (Finset.notMem_empty _)
    rw [← hw]
    exact hBlockConst w
  | @insert b Rem hbNotMem ih =>
    intro v hvConst
    refine blockSymmetric_eq_zero_of_fiber_const_eq_zero blockOf hΦ b v fun u => ?_
    refine ih (fun i => if blockOf i = b then u else v i) fun i j hEq hNotRem => ?_
    by_cases hib : blockOf i = b
    · have hjb : blockOf j = b := hEq.symm.trans hib
      simp [hib, hjb]
    · have hjb : blockOf j ≠ b := fun h => hib (hEq.trans h)
      have hNotIns : blockOf i ∉ insert b Rem := by
        simp [Finset.mem_insert, hib, hNotRem]
      simp [hib, hjb, hvConst i j hEq hNotIns]

end CharacteristicZeroBlockPolarization

section ActiveBlockRankBoundAndUniqueStaircaseLine

variable {K : Type*} [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V]

omit [CharZero K] in
/-- Multilinear evaluation along a scalar affine line `s ↦ w₀ + s • w₁` on a subset `S ⊆ Fin N`
is a univariate polynomial in `s` of `natDegree ≤ S.card`. -/
theorem exists_poly_multilinear_affine_subset
    {N : ℕ} (Φ : MultilinearMap K (fun _ : Fin N => V) K)
    (S : Finset (Fin N)) :
    ∀ (w₀ w₁ : Fin N → V),
      ∃ P : Polynomial K,
        P.natDegree ≤ S.card ∧
          ∀ s : K, Φ (fun i => w₀ i + if i ∈ S then s • w₁ i else 0) = P.eval s := by
  induction S using Finset.induction_on with
  | empty =>
    intro w₀ _
    refine ⟨Polynomial.C (Φ w₀), by simp, fun s => ?_⟩
    simp
  | @insert i₀ S hi₀NotMem ih =>
    intro w₀ w₁
    obtain ⟨P₀, hDeg₀, hEval₀⟩ := ih w₀ w₁
    obtain ⟨P₁, hDeg₁, hEval₁⟩ := ih (Function.update w₀ i₀ (w₁ i₀)) w₁
    refine ⟨P₀ + Polynomial.X * P₁, ?_, ?_⟩
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · rw [Finset.card_insert_of_notMem hi₀NotMem]
        exact le_trans hDeg₀ (Nat.le_succ _)
      · rw [Finset.card_insert_of_notMem hi₀NotMem]
        by_cases hP₁Zero : P₁ = 0
        · simp [hP₁Zero]
        · rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hP₁Zero, Polynomial.natDegree_X]
          omega
    · intro s
      let baseVec : Fin N → V := fun i => w₀ i + if i ∈ S then s • w₁ i else 0
      have hInsEq :
          (fun i => w₀ i + if i ∈ insert i₀ S then s • w₁ i else 0) =
            Function.update baseVec i₀ (w₀ i₀ + s • w₁ i₀) := by
        ext i
        by_cases hi : i = i₀
        · subst hi
          simp [baseVec]
        · simp [baseVec, hi]
      have hUpdZero : Function.update baseVec i₀ (w₀ i₀) = baseVec := by
        ext i
        by_cases hi : i = i₀
        · subst hi
          simp [baseVec, hi₀NotMem]
        · simp [hi]
      have hUpdOne :
          Function.update baseVec i₀ (w₁ i₀) =
            (fun i => Function.update w₀ i₀ (w₁ i₀) i + if i ∈ S then s • w₁ i else 0) := by
        ext i
        by_cases hi : i = i₀
        · subst hi
          simp [baseVec, hi₀NotMem]
        · simp [baseVec, hi]
      rw [hInsEq, Φ.map_update_add, Φ.map_update_smul, hUpdZero, hUpdOne]
      dsimp [baseVec]
      rw [hEval₀ s, hEval₁ s]
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]

/-- If `P : Polynomial K` (`CharZero K`) has `natDegree ≤ N` and agrees with `P.eval 1` at
`s = 1, 2, ..., N + 1`, then `P.eval 0 = P.eval 1`. -/
theorem eval_zero_eq_eval_one_of_const_on_pos_nat
    {N : ℕ} (P : Polynomial K) (hDeg : P.natDegree ≤ N)
    (hConst : ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 → P.eval (m : K) = P.eval 1) :
    P.eval 0 = P.eval 1 := by
  classical
  let Q : Polynomial K := P - Polynomial.C (P.eval 1)
  have hQZero : Q = 0 := by
    by_contra hQNe
    let Z : Finset K := (Finset.Icc 1 (N + 1)).image (fun m : ℕ => (m : K))
    have hZCard : Z.card = N + 1 := by
      dsimp [Z]
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
      omega
    have hZSub : Z.val ⊆ Q.roots := by
      intro z hz
      have hzMem : z ∈ Z := hz
      rcases Finset.mem_image.mp hzMem with ⟨m, hmIcc, rfl⟩
      rcases Finset.mem_Icc.mp hmIcc with ⟨hmLo, hmHi⟩
      rw [Polynomial.mem_roots hQNe, Polynomial.IsRoot.def]
      simp [Q, hConst m hmLo hmHi]
    have hCardLe : Z.card ≤ Q.natDegree := Polynomial.card_le_degree_of_subset_roots hZSub
    have hQDeg : Q.natDegree ≤ N := by
      dsimp [Q]
      exact le_trans (Polynomial.natDegree_sub_le _ _)
        (max_le hDeg (by simp [Polynomial.natDegree_C]))
    omega
  have hEvalZero : P.eval 0 - P.eval 1 = 0 := by
    have h0 : Q.eval 0 = 0 := by simp [hQZero]
    simpa [Q] using h0
  exact sub_eq_zero.mp hEvalZero

omit [CharZero K] in
/-- On a finite-dimensional space `V`, any family of fewer than `finrank K V` vectors admits a
nonzero right-orthogonal vector `u₀ ≠ 0` (`∀ b ∈ A, B (w b) u₀ = 0`). -/
theorem exists_nonzero_perp_of_card_lt_finrank
    [FiniteDimensional K V] (B : LinearMap.BilinForm K V)
    {BIdx : Type*} (A : Finset BIdx) (w : BIdx → V)
    (hLt : A.card < Module.finrank K V) :
    ∃ u₀ : V, u₀ ≠ 0 ∧ ∀ b ∈ A, B (w b) u₀ = 0 := by
  let evalMap : V →ₗ[K] (A → K) :=
    { toFun := fun u b => B (w b.1) u
      map_add' := fun u₁ u₂ => by ext b; simp [map_add]
      map_smul' := fun c u => by ext b; simp [map_smul] }
  have hNotInj : ¬ Function.Injective evalMap := by
    intro hInj
    have hLe := LinearMap.finrank_le_finrank_of_injective hInj
    rw [Module.finrank_pi, Fintype.card_coe] at hLe
    omega
  rw [← LinearMap.ker_eq_bot] at hNotInj
  obtain ⟨u₀, hu₀Mem, hu₀Ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNotInj
  refine ⟨u₀, hu₀Ne, fun b hb => ?_⟩
  exact congrFun hu₀Mem ⟨b, hb⟩

/-- Anisotropic reflection vanishing on block-constant tuples: if `u ∈ V` satisfies `B u u ≠ 0` and
`∀ b ∈ univ.image blockOf, B (w b) u = 0`, then any `Φ ∈ oDetEigenSubmodule` vanishes on
`i ↦ w (blockOf i)`. -/
theorem blockConstant_detEigen_eq_zero_of_anisotropic_perp
    [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm)
    {N : ℕ} {BIdx : Type*} [DecidableEq BIdx]
    (blockOf : Fin N → BIdx)
    {Φ : MultilinearMap K (fun _ : Fin N => V) K}
    (hDet : Φ ∈ oDetEigenSubmodule B (multilinearOrthAction B N))
    (w : BIdx → V) {u : V} (huAniso : B u u ≠ 0)
    (huPerp : ∀ b ∈ Finset.univ.image blockOf, B (w b) u = 0) :
    Φ (fun i => w (blockOf i)) = 0 := by
  let sRefl : OrthogonalSubgroup B :=
    ⟨householderReflectionEquiv B huAniso,
      fun x y => householderReflectionEquiv_preserves_bilin B hSymm huAniso x y⟩
  have hsDet : orthDet B sRefl = -1 :=
    det_householderReflectionMap_eq_neg_one B huAniso
  have hsInvEq : ∀ i : Fin N, (sRefl⁻¹ : OrthogonalSubgroup B).1 (w (blockOf i)) = w (blockOf i) := by
    intro i
    have hMem : blockOf i ∈ Finset.univ.image blockOf :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    change (householderReflectionEquiv B huAniso).symm (w (blockOf i)) = w (blockOf i)
    change householderReflectionMap B u (w (blockOf i)) = w (blockOf i)
    exact householderReflectionMap_of_ortho B u (huPerp (blockOf i) hMem)
  have hActFix : multilinearOrthAction B N sRefl Φ (fun i => w (blockOf i)) =
      Φ (fun i => w (blockOf i)) := by
    change Φ (fun i => (sRefl⁻¹ : OrthogonalSubgroup B).1 (w (blockOf i))) =
      Φ (fun i => w (blockOf i))
    have hFunEq :
        (fun i => (sRefl⁻¹ : OrthogonalSubgroup B).1 (w (blockOf i))) =
          (fun i => w (blockOf i)) := funext hsInvEq
    rw [hFunEq]
  have hActNeg : multilinearOrthAction B N sRefl Φ (fun i => w (blockOf i)) =
      -Φ (fun i => w (blockOf i)) := by
    have hEigen := MultilinearMap.congr_fun (hDet sRefl) (fun i => w (blockOf i))
    rw [hsDet] at hEigen
    simpa using hEigen
  have hTwo : (2 : K) * Φ (fun i => w (blockOf i)) = 0 := by
    linear_combination hActNeg - hActFix
  exact (mul_eq_zero.mp hTwo).resolve_left two_ne_zero

/-- **Block-Constant Determinant Vanishing Below Rank**:
On any finite-dimensional nondegenerate symmetric bilinear space `(V, B)` in characteristic zero,
if `(Finset.univ.image blockOf).card < Module.finrank K V`, then every `det`-eigenform `Φ`
vanishes on every block-constant tuple `i ↦ w (blockOf i)`. -/
theorem blockConstant_detEigen_eq_zero_of_card_lt_finrank
    [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate)
    {N : ℕ} {BIdx : Type*} [DecidableEq BIdx]
    (blockOf : Fin N → BIdx)
    {Φ : MultilinearMap K (fun _ : Fin N => V) K}
    (hDet : Φ ∈ oDetEigenSubmodule B (multilinearOrthAction B N))
    (hCardLt : (Finset.univ.image blockOf).card < Module.finrank K V)
    (w : BIdx → V) :
    Φ (fun i => w (blockOf i)) = 0 := by
  let A : Finset BIdx := Finset.univ.image blockOf
  obtain ⟨u₀, hu₀Ne, hu₀Perp⟩ := exists_nonzero_perp_of_card_lt_finrank B A w hCardLt
  by_cases hu₀Aniso : B u₀ u₀ ≠ 0
  · exact blockConstant_detEigen_eq_zero_of_anisotropic_perp B hSymm blockOf hDet w hu₀Aniso hu₀Perp
  · push Not at hu₀Aniso
    have hExistsPair : ∃ z₀ : V, B u₀ z₀ ≠ 0 := by
      by_contra hAllZero
      push Not at hAllZero
      exact hu₀Ne (hNondegen.1 u₀ hAllZero)
    obtain ⟨z₀, hz₀Ne⟩ := hExistsPair
    let z₁ : V := (B u₀ z₀)⁻¹ • z₀
    have hz₁Pair : B u₀ z₁ = 1 := by
      dsimp [z₁]
      simp [map_smul, inv_mul_cancel₀ hz₀Ne]
    let z' : V := z₁ - (B z₁ z₁ / 2) • u₀
    have hu₀z' : B u₀ z' = 1 := by
      dsimp [z']
      simp [map_sub, map_smul, hz₁Pair, hu₀Aniso]
    have hz'u₀ : B z' u₀ = 1 := (hSymm.eq z' u₀).trans hu₀z'
    have hz'Iso : B z' z' = 0 := by
      dsimp [z']
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hz₁Pair, hu₀Aniso]
      have hz₁u₀ : B z₁ u₀ = 1 := (hSymm.eq z₁ u₀).trans hz₁Pair
      rw [hz₁u₀]
      ring
    let α : BIdx → K := fun b => B (w b) z'
    let wCirc : BIdx → V := fun b => w b - α b • u₀
    have hwCircU₀ : ∀ b ∈ A, B (wCirc b) u₀ = 0 := by
      intro b hb
      dsimp [wCirc]
      simp [map_sub, map_smul, hu₀Perp b hb, hu₀Aniso]
    have hwCircZ' : ∀ b ∈ A, B (wCirc b) z' = 0 := by
      intro b hb
      dsimp [wCirc, α]
      simp [map_sub, map_smul, hu₀z']
    have hwDecomp : ∀ i : Fin N, w (blockOf i) = wCirc (blockOf i) + (1 : K) • (α (blockOf i) • u₀) := by
      intro i
      dsimp [wCirc]
      simp
    have hHypNorm : ∀ s : K, B (u₀ - s • z') (u₀ - s • z') = -(2 * s) := by
      intro s
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hu₀Aniso, hu₀z', hz'u₀, hz'Iso]
      ring
    have hvOneAniso : B (u₀ - (1 : K) • z') (u₀ - (1 : K) • z') ≠ 0 := by
      rw [hHypNorm 1]
      exact neg_ne_zero.mpr (by simp)
    let sOne : OrthogonalSubgroup B :=
      ⟨householderReflectionEquiv B hvOneAniso,
        fun x y => householderReflectionEquiv_preserves_bilin B hSymm hvOneAniso x y⟩
    have hsOneDet : orthDet B sOne = -1 := det_householderReflectionMap_eq_neg_one B hvOneAniso
    have hRescale :
        ∀ {s : K}, s ≠ 0 →
          Φ (fun i => wCirc (blockOf i) + s • (α (blockOf i) • u₀)) =
            Φ (fun i => w (blockOf i)) := by
      intro s hsNe
      have hvsAniso : B (u₀ - s • z') (u₀ - s • z') ≠ 0 := by
        rw [hHypNorm s]
        exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero hsNe)
      let sParam : OrthogonalSubgroup B :=
        ⟨householderReflectionEquiv B hvsAniso,
          fun x y => householderReflectionEquiv_preserves_bilin B hSymm hvsAniso x y⟩
      have hsParamDet : orthDet B sParam = -1 := det_householderReflectionMap_eq_neg_one B hvsAniso
      let gRot : OrthogonalSubgroup B := sParam * sOne
      have hgRotDet : orthDet B gRot = 1 := by
        rw [orthDet_mul, hsParamDet, hsOneDet]
        ring
      have hEigen := MultilinearMap.congr_fun (hDet gRot) (fun i => w (blockOf i))
      rw [hgRotDet, one_smul] at hEigen
      have hgInvApply :
          ∀ i : Fin N,
            (gRot⁻¹ : OrthogonalSubgroup B).1 (w (blockOf i)) =
              wCirc (blockOf i) + s • (α (blockOf i) • u₀) := by
        intro i
        have hMem : blockOf i ∈ A := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
        have hInvEq :
            (gRot⁻¹ : OrthogonalSubgroup B).1 (w (blockOf i)) =
              householderReflectionMap B (u₀ - (1 : K) • z')
                (householderReflectionMap B (u₀ - s • z') (w (blockOf i))) := by
          change ((sOne⁻¹ * sParam⁻¹ : OrthogonalSubgroup B).1) (w (blockOf i)) = _
          rfl
        rw [hInvEq]
        have hwSplit : w (blockOf i) = wCirc (blockOf i) + α (blockOf i) • u₀ := by
          dsimp [wCirc]; abel
        have hOrthoS : B (wCirc (blockOf i)) (u₀ - s • z') = 0 := by
          simp [map_sub, hwCircU₀ (blockOf i) hMem, hwCircZ' (blockOf i) hMem]
        have hOrthoOne : B (wCirc (blockOf i)) (u₀ - (1 : K) • z') = 0 := by
          simp [map_sub, hwCircU₀ (blockOf i) hMem, hwCircZ' (blockOf i) hMem]
        have hMapS_u₀ : householderReflectionMap B (u₀ - s • z') u₀ = s • z' := by
          change u₀ - ((2 : K) * B u₀ (u₀ - s • z') / B (u₀ - s • z') (u₀ - s • z')) •
            (u₀ - s • z') = s • z'
          have hNum : B u₀ (u₀ - s • z') = -s := by
            simp [map_sub, map_smul, hu₀Aniso, hu₀z']
          rw [hNum, hHypNorm s]
          have hQuo : (2 : K) * (-s) / -(2 * s) = 1 := by
            have hDen : -(2 * s) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero two_ne_zero hsNe)
            field_simp [hDen]
          rw [hQuo, one_smul]
          abel
        have hMapOne_z' : householderReflectionMap B (u₀ - (1 : K) • z') z' = u₀ := by
          change z' - ((2 : K) * B z' (u₀ - (1 : K) • z') /
            B (u₀ - (1 : K) • z') (u₀ - (1 : K) • z')) • (u₀ - (1 : K) • z') = u₀
          have hNum : B z' (u₀ - (1 : K) • z') = 1 := by
            simp [map_sub, hz'u₀, hz'Iso]
          rw [hNum, hHypNorm 1]
          have hQuo : (2 : K) * 1 / -(2 * 1) = -1 := by
            have hDen : -((2 : K) * 1) ≠ 0 := by simp
            field_simp [hDen]
          rw [hQuo, neg_one_smul, one_smul]
          abel
        rw [hwSplit, map_add, map_smul,
          householderReflectionMap_of_ortho B (u₀ - s • z') hOrthoS, hMapS_u₀,
          map_add, map_smul,
          householderReflectionMap_of_ortho B (u₀ - (1 : K) • z') hOrthoOne,
          map_smul, hMapOne_z', smul_comm]
      have hFunEq :
          (fun i => (gRot⁻¹ : OrthogonalSubgroup B).1 (w (blockOf i))) =
            (fun i => wCirc (blockOf i) + s • (α (blockOf i) • u₀)) :=
        funext hgInvApply
      change Φ (fun i => (gRot⁻¹ : OrthogonalSubgroup B).1 (w (blockOf i))) = _ at hEigen
      rwa [hFunEq] at hEigen
    obtain ⟨P, hPDeg, hPEval⟩ :=
      exists_poly_multilinear_affine_subset Φ Finset.univ
        (fun i => wCirc (blockOf i)) (fun i => α (blockOf i) • u₀)
    rw [Finset.card_univ, Fintype.card_fin] at hPDeg
    have hPEvalSimp :
        ∀ s : K, P.eval s = Φ (fun i => wCirc (blockOf i) + s • (α (blockOf i) • u₀)) := by
      intro s
      simpa using (hPEval s).symm
    have hPConstNat : ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 → P.eval (m : K) = P.eval 1 := by
      intro m hmLo _
      have hmNe : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hPEvalSimp (m : K), hPEvalSimp 1, hRescale hmNe, hRescale one_ne_zero]
    have hZeroEqOne := eval_zero_eq_eval_one_of_const_on_pos_nat P hPDeg hPConstNat
    rw [hPEvalSimp 0, hPEvalSimp 1, hRescale one_ne_zero] at hZeroEqOne
    have hAtZero : Φ (fun i => wCirc (blockOf i)) = 0 := by
      have hPlusAniso : B (u₀ + z') (u₀ + z') ≠ 0 := by
        have hCalc : B (u₀ + z') (u₀ + z') = 2 := by
          simp only [map_add, LinearMap.add_apply, hu₀Aniso, hu₀z', hz'u₀, hz'Iso]
          ring
        rw [hCalc]
        exact two_ne_zero
      have hPlusPerp : ∀ b ∈ A, B (wCirc b) (u₀ + z') = 0 := by
        intro b hb
        simp [map_add, hwCircU₀ b hb, hwCircZ' b hb]
      exact blockConstant_detEigen_eq_zero_of_anisotropic_perp B hSymm blockOf hDet wCirc
        hPlusAniso hPlusPerp
    simpa [hAtZero] using hZeroEqOne.symm

/-- **Active-Block Rank Lower Bound for Nonzero Block-Symmetric Determinant Classes**:
Let `(V, B)` be a finite-dimensional nondegenerate symmetric bilinear space over a characteristic-
zero field `K`. If `Φ ∈ blockSymmetricSubmodule blockOf ⊓ oDetEigenSubmodule B (multilinearOrthAction B N)`
is nonzero, then at least `Module.finrank K V` distinct blocks occur in `Finset.univ.image blockOf`. -/
theorem card_active_blocks_ge_finrank_of_blockSymmetric_detEigen_ne_zero
    [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate)
    {N : ℕ} {BIdx : Type*} [DecidableEq BIdx]
    (blockOf : Fin N → BIdx)
    {Φ : MultilinearMap K (fun _ : Fin N => V) K}
    (hSym : Φ ∈ blockSymmetricSubmodule (K := K) (V := V) blockOf)
    (hDet : Φ ∈ oDetEigenSubmodule B (multilinearOrthAction B N))
    (hNeZero : Φ ≠ 0) :
    Module.finrank K V ≤ (Finset.univ.image blockOf).card := by
  by_contra hLt
  push Not at hLt
  apply hNeZero
  exact blockSymmetric_eq_zero_of_blockConstant_eq_zero blockOf hSym fun w =>
    blockConstant_detEigen_eq_zero_of_card_lt_finrank B hSymm hNondegen blockOf hDet hLt w

end ActiveBlockRankBoundAndUniqueStaircaseLine

end TruthMines.HodgeConjecture
