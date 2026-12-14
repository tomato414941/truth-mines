/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ThreeAgentMMS.Defs

/-!
# Identical-Order Preference (IDO) Reduction for Additive Goods and Chores

Following Bouveret and Lemaître (2016) for goods and Huang and Lu (2021) for chores, any `n`-agent
additive fair-division instance over a finite item set `M` of cardinality `m` can be reduced
without loss in the multiplicative MMS factor to an **identical-order preference (IDO)** (or
*ordered*) instance on `Fin m`, in which all `n` agents agree on the decreasing order of item
values or costs:

`∀ (i : Fin n) (a b : Fin m), a ≤ b → w i b ≤ w i a`.

We prove a single real-valued master picking-sequence theorem (`exists_equiv_dominating_ordered`)
by induction on `m` using `Fin.succAbove`: given any slot owner assignment `owner : Fin m → Fin n`
and per-agent antitone rankings `σ i : Fin m ≃ M`, top-down slot-by-slot greedy selection produces
a bijection `φ : Fin m ≃ M` such that every slot `k` receives an item `φ k` worth at least
`u (owner k) (σ (owner k) k)` to its owner. Applying this directly to `v` gives the goods IDO
reduction (`exists_alphaMMSGoods_of_ordered`), and applying it to `-c` composed with `Fin.revPerm`
gives the chores IDO reduction (`exists_betaMMSChores_of_ordered`).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.ThreeAgentMMS

/-- An `n`-agent additive instance `w : Fin n → Fin m → ℝ` on `Fin m` is **ordered** (has
identical-order preferences, IDO) if every weight is nonnegative and `k ↦ w i k` is antitone
(`a ≤ b → w i b ≤ w i a`) for every agent `i`. -/
def IsOrderedInstance {n m : ℕ} (w : Fin n → Fin m → ℝ) : Prop :=
  (∀ (i : Fin n) (k : Fin m), 0 ≤ w i k) ∧ ∀ (i : Fin n), Antitone (w i)

section Sorting

/-- Lift a permutation `π : Equiv.Perm (Fin m)` to `Fin (m + 1)` fixing `0` and acting on
`j.succ`. -/
private def liftSuccPerm {m : ℕ} (π : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun j => (π j).succ)
  invFun := Fin.cases 0 (fun j => (π.symm j).succ)
  left_inv x := by
    refine Fin.cases ?_ (fun j => ?_) x
    · rfl
    · simp
  right_inv x := by
    refine Fin.cases ?_ (fun j => ?_) x
    · rfl
    · simp

/-- Every real tuple `u : Fin m → ℝ` admits a permutation `π : Equiv.Perm (Fin m)` sorting `u`
into antitone (nonincreasing) order. -/
lemma exists_antitone_perm : ∀ (m : ℕ) (u : Fin m → ℝ),
    ∃ π : Equiv.Perm (Fin m), Antitone (fun k => u (π k))
  | 0, _ => ⟨Equiv.refl (Fin 0), fun a => Fin.elim0 a⟩
  | m + 1, u => by
      rcases Finset.exists_max_image (Finset.univ : Finset (Fin (m + 1))) u
        Finset.univ_nonempty with ⟨i_max, _, hmax⟩
      let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i_max
      rcases exists_antitone_perm m (fun j : Fin m => u (τ j.succ)) with ⟨π', hπ'⟩
      refine ⟨(liftSuccPerm π').trans τ, ?_⟩
      intro a b
      refine Fin.cases ?_ (fun a' => ?_) a
      · refine Fin.cases ?_ (fun b' => ?_) b
        · intro _
          exact le_rfl
        · intro _
          simpa [liftSuccPerm, τ] using hmax (τ (π' b').succ) (Finset.mem_univ _)
      · refine Fin.cases ?_ (fun b' => ?_) b
        · intro hlt
          exact absurd (Fin.le_iff_val_le_val.mp hlt) (by simp)
        · intro hab'
          have ha'b' : a' ≤ b' := Fin.succ_le_succ_iff.mp hab'
          simpa [liftSuccPerm] using hπ' ha'b'

/-- Every weight function `w : M → ℝ` on a finite set `M` of cardinality `m` admits a bijection
`σ : Fin m ≃ M` such that `k ↦ w (σ k)` is antitone (`a ≤ b → w (σ b) ≤ w (σ a)`). -/
lemma exists_antitone_equiv {M : Type*} [Fintype M] {m : ℕ} (hm : Fintype.card M = m)
    (w : M → ℝ) :
    ∃ σ : Fin m ≃ M, Antitone (fun k => w (σ k)) := by
  let e₀ : Fin m ≃ M := (Fintype.equivFinOfCardEq hm).symm
  rcases exists_antitone_perm m (fun k => w (e₀ k)) with ⟨π, hπ⟩
  exact ⟨π.trans e₀, hπ⟩

end Sorting

section PickingSequence

/-- For every `r : Fin (m + 1)` and `j : Fin m`, `r.succAbove j ≤ j.succ`. -/
private lemma succAbove_le_succ {m : ℕ} (r : Fin (m + 1)) (j : Fin m) :
    r.succAbove j ≤ j.succ := by
  rw [Fin.le_iff_val_le_val]
  by_cases h : j.castSucc < r
  · rw [Fin.succAbove_of_castSucc_lt r j h]
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  · rw [Fin.succAbove_of_le_castSucc r j (not_lt.mp h)]

private lemma card_subtype_ne {M : Type*} [Fintype M] [DecidableEq M] {m : ℕ}
    (hm : Fintype.card M = m + 1) (e₀ : M) :
    Fintype.card {e : M // e ≠ e₀} = m := by
  have h1 : Fintype.card {e : M // e ≠ e₀} = (Finset.univ.erase e₀).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
        invFun := fun y => ⟨y.1, (Finset.mem_erase.mp y.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h1, Finset.card_erase_of_mem (Finset.mem_univ e₀), Finset.card_univ, hm]
  omega

/-- Puncturing a bijection `σ : Fin (m + 1) ≃ M` at `(σ.symm e₀, e₀)` via `Fin.succAbove`. -/
private noncomputable def punctureEquiv {M : Type*} [Fintype M] [DecidableEq M] {m : ℕ}
    (hm : Fintype.card M = m + 1) (σ : Fin (m + 1) ≃ M) (e₀ : M) :
    Fin m ≃ {e : M // e ≠ e₀} := by
  let f : Fin m → {e : M // e ≠ e₀} := fun j =>
    ⟨σ ((σ.symm e₀).succAbove j), by
      intro heq
      have h1 : (σ.symm e₀).succAbove j = σ.symm e₀ :=
        σ.injective (heq.trans (σ.apply_symm_apply e₀).symm)
      exact Fin.succAbove_ne (σ.symm e₀) j h1⟩
  have hinj : Function.Injective f := by
    intro j₁ j₂ h
    have h1 : σ ((σ.symm e₀).succAbove j₁) = σ ((σ.symm e₀).succAbove j₂) :=
      congrArg Subtype.val h
    exact Fin.succAbove_right_injective (σ.injective h1)
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by rw [Fintype.card_fin, card_subtype_ne hm e₀]⟩
  exact Equiv.ofBijective f hbij

private lemma punctureEquiv_val {M : Type*} [Fintype M] [DecidableEq M] {m : ℕ}
    (hm : Fintype.card M = m + 1) (σ : Fin (m + 1) ≃ M) (e₀ : M) (j : Fin m) :
    (punctureEquiv hm σ e₀ j).1 = σ ((σ.symm e₀).succAbove j) :=
  rfl

/-- Gluing `0 ↦ e₀` with `j.succ ↦ (φ' j).1` into a bijection `Fin (m + 1) ≃ M`. -/
private noncomputable def glueEquiv {M : Type*} [Fintype M] [DecidableEq M] {m : ℕ}
    (hm : Fintype.card M = m + 1) (e₀ : M) (φ' : Fin m ≃ {e : M // e ≠ e₀}) :
    Fin (m + 1) ≃ M := by
  let g : Fin (m + 1) → M := Fin.cases e₀ (fun j => (φ' j).1)
  have hinj : Function.Injective g := by
    intro a b
    refine Fin.cases ?_ (fun a' => ?_) a
    · refine Fin.cases ?_ (fun b' => ?_) b
      · intro _
        rfl
      · intro heq
        exact absurd (heq.symm : (φ' b').1 = e₀) (φ' b').2
    · refine Fin.cases ?_ (fun b' => ?_) b
      · intro heq
        exact absurd (heq : (φ' a').1 = e₀) (φ' a').2
      · intro heq
        exact congrArg Fin.succ (φ'.injective (Subtype.ext (heq : (φ' a').1 = (φ' b').1)))
  have hbij : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by rw [Fintype.card_fin, hm]⟩
  exact Equiv.ofBijective g hbij

@[simp]
private lemma glueEquiv_zero {M : Type*} [Fintype M] [DecidableEq M] {m : ℕ}
    (hm : Fintype.card M = m + 1) (e₀ : M) (φ' : Fin m ≃ {e : M // e ≠ e₀}) :
    glueEquiv hm e₀ φ' 0 = e₀ :=
  rfl

@[simp]
private lemma glueEquiv_succ {M : Type*} [Fintype M] [DecidableEq M] {m : ℕ}
    (hm : Fintype.card M = m + 1) (e₀ : M) (φ' : Fin m ≃ {e : M // e ≠ e₀}) (j : Fin m) :
    glueEquiv hm e₀ φ' j.succ = (φ' j).1 :=
  rfl

/-- **Master Real-Valued Antitone Picking-Sequence Lemma**:
Given `n` agents with arbitrary real-valued item utilities `u : Fin n → M → ℝ`, per-agent
antitone rankings `σ i : Fin m ≃ M`, and any slot assignment `owner : Fin m → Fin n`, there exists
a bijection `φ : Fin m ≃ M` such that every slot `k : Fin m` receives an item `φ k` satisfying
`u (owner k) (σ (owner k) k) ≤ u (owner k) (φ k)`. -/
theorem exists_equiv_dominating_ordered {n : ℕ} :
    ∀ (m : ℕ) {M : Type*} [Fintype M] [DecidableEq M]
      (_hm : Fintype.card M = m)
      (u : Fin n → M → ℝ)
      (σ : Fin n → (Fin m ≃ M))
      (_hσ : ∀ i : Fin n, Antitone (fun k => u i (σ i k)))
      (owner : Fin m → Fin n),
      ∃ φ : Fin m ≃ M, ∀ k : Fin m, u (owner k) (σ (owner k) k) ≤ u (owner k) (φ k)
  | 0, M, _, _, hm, _, _, _, _ =>
      ⟨(Fintype.equivFinOfCardEq hm).symm, fun k => Fin.elim0 k⟩
  | m + 1, M, _, _, hm, u, σ, hσ, owner => by
      let i₀ : Fin n := owner 0
      let e₀ : M := σ i₀ 0
      let M' := {e : M // e ≠ e₀}
      have hm' : Fintype.card M' = m := card_subtype_ne hm e₀
      let u' : Fin n → M' → ℝ := fun i x => u i x.1
      let σ' : Fin n → (Fin m ≃ M') := fun i => punctureEquiv hm (σ i) e₀
      have hσ' : ∀ i : Fin n, Antitone (fun j => u' i (σ' i j)) := by
        intro i a b hab
        simp only [u', σ']
        rw [punctureEquiv_val, punctureEquiv_val]
        exact hσ i ((Fin.succAboveOrderEmb ((σ i).symm e₀)).monotone hab)
      rcases exists_equiv_dominating_ordered m hm' u' σ' hσ' (fun j => owner j.succ) with
        ⟨φ', hφ'⟩
      refine ⟨glueEquiv hm e₀ φ', fun k => ?_⟩
      refine Fin.cases ?_ (fun j => ?_) k
      · simp [glueEquiv_zero, i₀, e₀]
      · simp only [glueEquiv_succ]
        have hstep1 : u (owner j.succ) (σ (owner j.succ) j.succ) ≤
            u' (owner j.succ) (σ' (owner j.succ) j) := by
          simp only [u', σ']
          rw [punctureEquiv_val]
          exact hσ (owner j.succ) (succAbove_le_succ ((σ (owner j.succ)).symm e₀) j)
        exact le_trans hstep1 (hφ' j)

/-- Partition-level dominance from `exists_equiv_dominating_ordered`: any partition
`R : Fin n → Finset (Fin m)` of slots lifts to an item partition `A : Fin n → Finset M` such that
`bundleVal (fun k => u i (σ i k)) (R i) ≤ bundleVal (u i) (A i)` for every agent `i`. -/
lemma exists_partition_dominating_ordered {M : Type*} [Fintype M] [DecidableEq M]
    {n m : ℕ} (hm : Fintype.card M = m) (u : Fin n → M → ℝ)
    (σ : Fin n → (Fin m ≃ M)) (hσ : ∀ i : Fin n, Antitone (fun k => u i (σ i k)))
    {R : Fin n → Finset (Fin m)} (hR : IsPartition n R) :
    ∃ A : Fin n → Finset M, IsPartition n A ∧
      ∀ i : Fin n, bundleVal (fun k => u i (σ i k)) (R i) ≤ bundleVal (u i) (A i) := by
  let owner : Fin m → Fin n := fun k => Classical.choose (hR.exists_mem k)
  have howner_mem : ∀ k : Fin m, k ∈ R (owner k) :=
    fun k => Classical.choose_spec (hR.exists_mem k)
  have howner_eq : ∀ (i : Fin n) (k : Fin m), k ∈ R i → owner k = i := by
    intro i k hk
    by_contra hne
    exact Finset.disjoint_left.mp (hR.1 (owner k) i hne) (howner_mem k) hk
  rcases exists_equiv_dominating_ordered m hm u σ hσ owner with ⟨φ, hφ⟩
  refine ⟨mapPartition φ R, isPartition_mapPartition φ hR, fun i => ?_⟩
  rw [mapPartition, bundleVal_map]
  refine Finset.sum_le_sum fun k hk => ?_
  have hown : owner k = i := howner_eq i k hk
  simpa [hown] using hφ k

/-- **Bouveret–Lemaître Ordered Reduction for Additive Goods**:
If every ordered `n`-agent goods instance on `Fin m` admits an `α`-MMS allocation, then every
nonnegative `n`-agent additive goods instance on any `m`-element item set `M` admits an `α`-MMS
allocation. -/
theorem exists_alphaMMSGoods_of_ordered {M : Type*} [Fintype M] [DecidableEq M]
    {n m : ℕ} (hm : Fintype.card M = m) {α : ℝ}
    (v : Fin n → M → ℝ) (hv : ∀ (i : Fin n) (e : M), 0 ≤ v i e)
    (hOrd : ∀ vOrd : Fin n → Fin m → ℝ, IsOrderedInstance vOrd →
      ∃ R : Fin n → Finset (Fin m), IsAlphaMMSGoods α vOrd R) :
    ∃ A : Fin n → Finset M, IsAlphaMMSGoods α v A := by
  choose σ hσ using fun i : Fin n => exists_antitone_equiv hm (v i)
  let vOrd : Fin n → Fin m → ℝ := fun i k => v i (σ i k)
  have hIsOrd : IsOrderedInstance vOrd := ⟨fun i k => hv i (σ i k), hσ⟩
  rcases hOrd vOrd hIsOrd with ⟨R, hR_part, hR_mms⟩
  rcases exists_partition_dominating_ordered hm v σ hσ hR_part with ⟨A, hA_part, hA_dom⟩
  refine ⟨A, hA_part, fun i => ?_⟩
  have hmms_eq : maximinShare n (vOrd i) = maximinShare n (v i) :=
    maximinShare_comp_equiv n (σ i) (v i)
  calc
    α * maximinShare n (v i)
        = α * maximinShare n (vOrd i) := by rw [hmms_eq]
    _ ≤ bundleVal (vOrd i) (R i) := hR_mms i
    _ ≤ bundleVal (v i) (A i) := hA_dom i

/-- **Huang–Lu Ordered Reduction for Additive Chores**:
If every ordered `n`-agent chores instance on `Fin m` admits a `β`-MMS allocation, then every
nonnegative `n`-agent additive chores instance on any `m`-element chore set `M` admits a `β`-MMS
allocation. -/
theorem exists_betaMMSChores_of_ordered {M : Type*} [Fintype M] [DecidableEq M]
    {n m : ℕ} (hm : Fintype.card M = m) {β : ℝ}
    (c : Fin n → M → ℝ) (hc : ∀ (i : Fin n) (e : M), 0 ≤ c i e)
    (hOrd : ∀ cOrd : Fin n → Fin m → ℝ, IsOrderedInstance cOrd →
      ∃ R : Fin n → Finset (Fin m), IsBetaMMSChores β cOrd R) :
    ∃ A : Fin n → Finset M, IsBetaMMSChores β c A := by
  choose σ hσ using fun i : Fin n => exists_antitone_equiv hm (c i)
  let cOrd : Fin n → Fin m → ℝ := fun i k => c i (σ i k)
  have hIsOrd : IsOrderedInstance cOrd := ⟨fun i k => hc i (σ i k), hσ⟩
  rcases hOrd cOrd hIsOrd with ⟨R, hR_part, hR_mms⟩
  -- Reverse the slot order and negate costs so `-c i` becomes antitone along `Fin.revPerm.trans (σ i)`!
  let u : Fin n → M → ℝ := fun i e => -c i e
  let σRev : Fin n → (Fin m ≃ M) := fun i => Fin.revPerm.trans (σ i)
  have hσRev : ∀ i : Fin n, Antitone (fun k => u i (σRev i k)) := by
    intro i a b hab
    simp only [u, σRev, Equiv.trans_apply, neg_le_neg_iff]
    exact hσ i (Fin.rev_le_rev.mpr hab)
  let RRev : Fin n → Finset (Fin m) := mapPartition Fin.revPerm R
  have hRRev_part : IsPartition n RRev := isPartition_mapPartition Fin.revPerm hR_part
  rcases exists_partition_dominating_ordered hm u σRev hσRev hRRev_part with ⟨A, hA_part, hA_dom⟩
  refine ⟨A, hA_part, fun i => ?_⟩
  have hdom_i := hA_dom i
  have hRRev_val :
      bundleVal (fun k => u i (σRev i k)) (RRev i) = -bundleVal (cOrd i) (R i) := by
    rw [show RRev i = (R i).map Fin.revPerm.toEmbedding from rfl, bundleVal_map]
    simp [u, σRev, cOrd, bundleVal, Finset.sum_neg_distrib]
  have hA_val : bundleVal (u i) (A i) = -bundleVal (c i) (A i) := by
    simp [u, bundleVal, Finset.sum_neg_distrib]
  rw [hRRev_val, hA_val] at hdom_i
  have hle : bundleVal (c i) (A i) ≤ bundleVal (cOrd i) (R i) := by linarith
  have hmms_eq : minimaxShare n (cOrd i) = minimaxShare n (c i) :=
    minimaxShare_comp_equiv n (σ i) (c i)
  calc
    bundleVal (c i) (A i)
        ≤ bundleVal (cOrd i) (R i) := hle
    _ ≤ β * minimaxShare n (cOrd i) := hR_mms i
    _ = β * minimaxShare n (c i) := by rw [hmms_eq]

end PickingSequence

end TruthMines.ThreeAgentMMS
