-- SPDX-License-Identifier: MIT
import TruthMines.HigherDimAreaLaw.Defs

/-!
# Pure-State Site-Ordering Conditional-Entropy Functional

Formalizes the site-ordering conditional-entropy functional
`F_A(π) = ∑_{x ∈ π ∩ A} (S(π_{≤ x}) - S(π_{< x}))` (`entropyChain`) for a pure-state subsystem
entropy profile `S : Finset α → ℝ` on a finite lattice `Λ : Finset α`, together with its four
foundational identities and inequalities:

1. **Sorted bipartition identity** (`entropyChain_sorted_eq`): if `π = π_A ++ π_B` orders `A`
   before `Λ \ A`, then `entropyChain S A π = S A`.
2. **Pure-state reversal antisymmetry** (`entropyChain_reverse`): for every duplicate-free ordering
   `π` of `Λ`, `entropyChain S A π.reverse = - entropyChain S A π`; hence comparing any ordering
   with an `A`-first ordering and its reverse recovers `2 * S A` (`two_mul_entropy_eq_chain_diff`).
3. **Strong-subadditivity adjacent swap bound** (`abs_entropyChain_swap_le_cmi`): swapping two
   adjacent disjoint blocks `πX` and `πY` after prefix `πU` changes `F_A` by at most
   `I(X : Y | U) = S(U ∪ X) + S(U ∪ Y) - S(U) - S(U ∪ X ∪ Y)`.
4. **Minority-site adjacent swap bound** (`abs_entropyChain_swap_le_minority`): the same swap
   changes `F_A` by at most `2 * logq * min(|(X ∪ Y) ∩ A|, |(X ∪ Y) \ A|)`.
-/

set_option autoImplicit false

namespace TruthMines.HigherDimAreaLaw

/-- Axioms of a pure-state subsystem entropy profile `S` on a finite lattice `Λ` with single-site
entropy step bounded by `logq` (`log q` for local spin dimension `q`). -/
structure PureEntropyProfile {α : Type*} [DecidableEq α]
    (Λ : Finset α) (logq : ℝ) (S : Finset α → ℝ) : Prop where
  logq_nonneg : 0 ≤ logq
  empty_eq : S ∅ = 0
  compl_eq : ∀ W : Finset α, W ⊆ Λ → S (Λ \ W) = S W
  single_step : ∀ W : Finset α, W ⊆ Λ → ∀ x ∈ Λ, x ∉ W →
    |S (insert x W) - S W| ≤ logq
  ssa : ∀ U X Y : Finset α, U ⊆ Λ → X ⊆ Λ → Y ⊆ Λ →
    Disjoint U X → Disjoint U Y → Disjoint X Y →
      0 ≤ S (U ∪ X) + S (U ∪ Y) - S U - S (U ∪ X ∪ Y)

/-- Conditional mutual information `I(X : Y | U) = S(U ∪ X) + S(U ∪ Y) - S(U) - S(U ∪ X ∪ Y)`. -/
def condMutualInfo {α : Type*} [DecidableEq α] (S : Finset α → ℝ)
    (U X Y : Finset α) : ℝ :=
  S (U ∪ X) + S (U ∪ Y) - S U - S (U ∪ X ∪ Y)

/-- Accumulator form of the site-ordering conditional-entropy functional starting from an already
revealed prefix `U : Finset α`. -/
def entropyChainAcc {α : Type*} [DecidableEq α] (S : Finset α → ℝ) (A : Finset α) :
    Finset α → List α → ℝ
  | _U, [] => 0
  | U, x :: xs =>
      (if x ∈ A then S (insert x U) - S U else 0) +
        entropyChainAcc S A (insert x U) xs

/-- Site-ordering conditional-entropy functional `F_A(π)` starting from the empty prefix `∅`. -/
def entropyChain {α : Type*} [DecidableEq α] (S : Finset α → ℝ) (A : Finset α)
    (π : List α) : ℝ :=
  entropyChainAcc S A ∅ π

theorem entropyChainAcc_append {α : Type*} [DecidableEq α] (S : Finset α → ℝ) (A : Finset α)
    (U : Finset α) (π₁ π₂ : List α) :
    entropyChainAcc S A U (π₁ ++ π₂) =
      entropyChainAcc S A U π₁ + entropyChainAcc S A (U ∪ π₁.toFinset) π₂ := by
  induction π₁ generalizing U with
  | nil =>
      simp [entropyChainAcc]
  | cons x xs ih =>
      simp only [List.cons_append, entropyChainAcc, ih (insert x U), List.toFinset_cons]
      have hunion : insert x U ∪ xs.toFinset = U ∪ insert x xs.toFinset := by
        ext z; simp
      rw [hunion]
      ring

theorem entropyChainAcc_of_forall_mem {α : Type*} [DecidableEq α] (S : Finset α → ℝ)
    (A U : Finset α) (π : List α) (hmem : ∀ x ∈ π, x ∈ A) :
    entropyChainAcc S A U π = S (U ∪ π.toFinset) - S U := by
  induction π generalizing U with
  | nil =>
      simp [entropyChainAcc]
  | cons x xs ih =>
      have hx : x ∈ A := hmem x List.mem_cons_self
      have hxs : ∀ y ∈ xs, y ∈ A := fun y hy => hmem y (List.mem_cons_of_mem x hy)
      simp only [entropyChainAcc, hx, ↓reduceIte, ih (insert x U) hxs, List.toFinset_cons]
      have hunion : insert x U ∪ xs.toFinset = U ∪ insert x xs.toFinset := by
        ext z; simp
      rw [hunion]
      ring

theorem entropyChainAcc_of_forall_not_mem {α : Type*} [DecidableEq α] (S : Finset α → ℝ)
    (A U : Finset α) (π : List α) (hnot : ∀ x ∈ π, x ∉ A) :
    entropyChainAcc S A U π = 0 := by
  induction π generalizing U with
  | nil =>
      simp [entropyChainAcc]
  | cons x xs ih =>
      have hx : x ∉ A := hnot x List.mem_cons_self
      have hxs : ∀ y ∈ xs, y ∉ A := fun y hy => hnot y (List.mem_cons_of_mem x hy)
      simp [entropyChainAcc, hx, ih (insert x U) hxs]

/-- When `π = πA ++ πB` places `A` before `Λ \ A`, `F_A(π) = S(A)`. -/
theorem entropyChain_sorted_eq {α : Type*} [DecidableEq α] {S : Finset α → ℝ}
    (hS0 : S ∅ = 0) {A : Finset α} {πA πB : List α}
    (hA : πA.toFinset = A) (hB : ∀ x ∈ πB, x ∉ A) :
    entropyChain S A (πA ++ πB) = S A := by
  unfold entropyChain
  rw [entropyChainAcc_append,
    entropyChainAcc_of_forall_mem S A ∅ πA (fun x hx => by rw [← hA]; exact List.mem_toFinset.mpr hx),
    entropyChainAcc_of_forall_not_mem S A (∅ ∪ πA.toFinset) πB hB]
  simp [hA, hS0]

private theorem entropyChainAcc_reverse_aux {α : Type*} [DecidableEq α]
    {Λ : Finset α} {logq : ℝ} {S : Finset α → ℝ} (hP : PureEntropyProfile Λ logq S)
    (A : Finset α) :
    ∀ (π : List α) (U : Finset α),
      π.Nodup → U ⊆ Λ → π.toFinset ⊆ Λ → Disjoint U π.toFinset →
        entropyChainAcc S A (Λ \ (U ∪ π.toFinset)) π.reverse = - entropyChainAcc S A U π
  | [], U, _hnd, _hU, _hπ, _hdisj => by
      simp [entropyChainAcc]
  | x :: xs, U, hnd, hU, hπ, hdisj => by
      rcases List.nodup_cons.mp hnd with ⟨hx_not_xs, hnd_xs⟩
      have hx_mem_π : x ∈ (x :: xs).toFinset := by simp
      have hx_Λ : x ∈ Λ := hπ hx_mem_π
      have hx_not_U : x ∉ U := Finset.disjoint_right.mp hdisj hx_mem_π
      have hxs_sub : xs.toFinset ⊆ Λ := fun z hz => hπ (by simp [hz])
      have hU'_sub : insert x U ⊆ Λ := Finset.insert_subset_iff.mpr ⟨hx_Λ, hU⟩
      have hdisj' : Disjoint (insert x U) xs.toFinset := by
        rw [Finset.disjoint_left]
        intro z hzU hzxs
        rcases Finset.mem_insert.mp hzU with rfl | hzU'
        · exact hx_not_xs (List.mem_toFinset.mp hzxs)
        · exact Finset.disjoint_left.mp hdisj hzU' (by simp [hzxs])
      have hunion_eq : insert x U ∪ xs.toFinset = U ∪ (x :: xs).toFinset := by
        ext z; simp
      have hW_xs : (Λ \ (U ∪ (x :: xs).toFinset)) ∪ xs.toFinset = Λ \ insert x U := by
        ext z
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, List.toFinset_cons]
        constructor
        · rintro (⟨hzΛ, hnot⟩ | hzxs)
          · refine ⟨hzΛ, ?_⟩
            rintro (rfl | hzU)
            · exact hnot (Or.inr (Or.inl rfl))
            · exact hnot (Or.inl hzU)
          · refine ⟨hxs_sub hzxs, ?_⟩
            rintro (rfl | hzU)
            · exact hx_not_xs (List.mem_toFinset.mp hzxs)
            · exact Finset.disjoint_left.mp hdisj hzU (by simp [hzxs])
        · rintro ⟨hzΛ, hnot⟩
          by_cases hzxs : z ∈ xs.toFinset
          · exact Or.inr hzxs
          · left
            refine ⟨hzΛ, ?_⟩
            rintro (hzU | rfl | hzxs')
            · exact hnot (Or.inr hzU)
            · exact hnot (Or.inl rfl)
            · exact hzxs hzxs'
      have hW_ins : insert x (Λ \ insert x U) = Λ \ U := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_sdiff]
        constructor
        · rintro (rfl | ⟨hzΛ, hnot⟩)
          · exact ⟨hx_Λ, hx_not_U⟩
          · exact ⟨hzΛ, fun hzU => hnot (Or.inr hzU)⟩
        · rintro ⟨hzΛ, hznotU⟩
          by_cases hzx : z = x
          · exact Or.inl hzx
          · exact Or.inr ⟨hzΛ, fun h => h.elim hzx hznotU⟩
      rw [List.reverse_cons, entropyChainAcc_append, List.toFinset_reverse]
      have hih := entropyChainAcc_reverse_aux hP A xs (insert x U) hnd_xs hU'_sub hxs_sub hdisj'
      rw [hunion_eq] at hih
      rw [hih, hW_xs]
      simp only [entropyChainAcc, hW_ins]
      rw [hP.compl_eq U hU, hP.compl_eq (insert x U) hU'_sub]
      by_cases hxA : x ∈ A <;> simp [hxA]

/-- Pure-state reversal antisymmetry: `F_A(π.reverse) = - F_A(π)` for every duplicate-free ordering
`π` of `Λ`. -/
theorem entropyChain_reverse {α : Type*} [DecidableEq α]
    {Λ : Finset α} {logq : ℝ} {S : Finset α → ℝ} (hP : PureEntropyProfile Λ logq S)
    (A : Finset α) {π : List α} (hnd : π.Nodup) (hπ : π.toFinset = Λ) :
    entropyChain S A π.reverse = - entropyChain S A π := by
  have h := entropyChainAcc_reverse_aux hP A π ∅ hnd (Finset.empty_subset Λ)
    (by rw [hπ]) (Finset.disjoint_empty_left _)
  simpa [entropyChain, hπ] using h

/-- Comparing any duplicate-free ordering `π` of `Λ` against an `A`-first ordering `π₀ = πA ++ πB`
and its reversal `π₀.reverse` yields `2 * S(A)` identically:
`2 * S(A) = (F_A(π₀) - F_A(π)) + (F_A(π) - F_A(π₀.reverse))`. -/
theorem two_mul_entropy_eq_chain_diff {α : Type*} [DecidableEq α]
    {Λ : Finset α} {logq : ℝ} {S : Finset α → ℝ} (hP : PureEntropyProfile Λ logq S)
    {A : Finset α} {πA πB : List α} (hnd₀ : (πA ++ πB).Nodup)
    (hπ₀ : (πA ++ πB).toFinset = Λ) (hA : πA.toFinset = A) (hB : ∀ x ∈ πB, x ∉ A)
    (π : List α) :
    2 * S A =
      (entropyChain S A (πA ++ πB) - entropyChain S A π) +
        (entropyChain S A π - entropyChain S A (πA ++ πB).reverse) := by
  have hsort := entropyChain_sorted_eq hP.empty_eq hA hB
  have hrev := entropyChain_reverse hP A hnd₀ hπ₀
  linarith

private theorem entropyChainAcc_conditioning_drop_bounds {α : Type*} [DecidableEq α]
    {Λ : Finset α} {logq : ℝ} {S : Finset α → ℝ} (hP : PureEntropyProfile Λ logq S)
    (A Y : Finset α) (hY : Y ⊆ Λ) :
    ∀ (πX : List α) (U : Finset α),
      πX.Nodup → U ⊆ Λ → πX.toFinset ⊆ Λ →
      Disjoint U Y → Disjoint U πX.toFinset → Disjoint Y πX.toFinset →
        0 ≤ entropyChainAcc S A U πX - entropyChainAcc S A (U ∪ Y) πX ∧
          entropyChainAcc S A U πX - entropyChainAcc S A (U ∪ Y) πX ≤
            condMutualInfo S U πX.toFinset Y
  | [], U, _hnd, _hU, _hX, _hUY, _hUX, _hYX => by
      simp [entropyChainAcc, condMutualInfo]
  | x :: xs, U, hnd, hU, hX, hUY, hUX, hYX => by
      rcases List.nodup_cons.mp hnd with ⟨hx_not_xs, hnd_xs⟩
      have hx_mem : x ∈ (x :: xs).toFinset := by simp
      have hx_Λ : x ∈ Λ := hX hx_mem
      have hxs_sub : xs.toFinset ⊆ Λ := fun z hz => hX (by simp [hz])
      have hx_not_U : x ∉ U := Finset.disjoint_right.mp hUX hx_mem
      have hx_not_Y : x ∉ Y := Finset.disjoint_right.mp hYX hx_mem
      have hU'_sub : insert x U ⊆ Λ := Finset.insert_subset_iff.mpr ⟨hx_Λ, hU⟩
      have hU'Y : Disjoint (insert x U) Y :=
        Finset.disjoint_insert_left.mpr ⟨hx_not_Y, hUY⟩
      have hU'xs : Disjoint (insert x U) xs.toFinset := by
        rw [Finset.disjoint_left]
        intro z hz hzxs
        rcases Finset.mem_insert.mp hz with rfl | hzU
        · exact hx_not_xs (List.mem_toFinset.mp hzxs)
        · exact Finset.disjoint_left.mp hUX hzU (by simp [hzxs])
      have hYxs : Disjoint Y xs.toFinset :=
        Finset.disjoint_of_subset_right (fun _ hz => by simp [hz]) hYX
      have hih := entropyChainAcc_conditioning_drop_bounds hP A Y hY xs (insert x U)
        hnd_xs hU'_sub hxs_sub hU'Y hU'xs hYxs
      have hssa_step : 0 ≤ S (insert x U) + S (U ∪ Y) - S U - S (insert x (U ∪ Y)) := by
        have h1 := hP.ssa U {x} Y hU (Finset.singleton_subset_iff.mpr hx_Λ) hY
          (Finset.disjoint_singleton_right.mpr hx_not_U) hUY
          (Finset.disjoint_singleton_left.mpr hx_not_Y)
        have hu1 : U ∪ {x} = insert x U := by ext z; simp
        have hu2 : U ∪ {x} ∪ Y = insert x (U ∪ Y) := by rw [hu1, Finset.insert_union]
        simpa [hu1, hu2] using h1
      have hstep_bounds :
          0 ≤ (if x ∈ A then S (insert x U) - S U else 0) -
                (if x ∈ A then S (insert x (U ∪ Y)) - S (U ∪ Y) else 0) ∧
          (if x ∈ A then S (insert x U) - S U else 0) -
            (if x ∈ A then S (insert x (U ∪ Y)) - S (U ∪ Y) else 0) ≤
              S (insert x U) + S (U ∪ Y) - S U - S (insert x (U ∪ Y)) := by
        by_cases hxA : x ∈ A
        · simp only [hxA, ↓reduceIte]; exact ⟨by linarith, by linarith⟩
        · simp only [hxA, ↓reduceIte, sub_zero]; exact ⟨le_refl _, hssa_step⟩
      have hcmi_split :
          (S (insert x U) + S (U ∪ Y) - S U - S (insert x (U ∪ Y))) +
            condMutualInfo S (insert x U) xs.toFinset Y =
            condMutualInfo S U (x :: xs).toFinset Y := by
        simp only [condMutualInfo, List.toFinset_cons, Finset.insert_union, Finset.union_insert]
        ring
      rw [Finset.insert_union] at hih
      simp only [entropyChainAcc]
      constructor <;> linarith [hih.1, hih.2, hstep_bounds.1, hstep_bounds.2, hcmi_split]

/-- Swapping two adjacent disjoint blocks `πX` and `πY` in an ordering of a subset of `Λ` changes
`F_A` by at most `I(X : Y | U)`, where `U = πU.toFinset`, `X = πX.toFinset`, `Y = πY.toFinset`. -/
theorem abs_entropyChain_swap_le_cmi {α : Type*} [DecidableEq α]
    {Λ : Finset α} {logq : ℝ} {S : Finset α → ℝ} (hP : PureEntropyProfile Λ logq S)
    (A : Finset α) {πU πX πY πR : List α}
    (hndX : πX.Nodup) (hndY : πY.Nodup)
    (hU : πU.toFinset ⊆ Λ) (hX : πX.toFinset ⊆ Λ) (hY : πY.toFinset ⊆ Λ)
    (hUX : Disjoint πU.toFinset πX.toFinset)
    (hUY : Disjoint πU.toFinset πY.toFinset)
    (hXY : Disjoint πX.toFinset πY.toFinset) :
    |entropyChain S A (πU ++ πY ++ πX ++ πR) -
        entropyChain S A (πU ++ πX ++ πY ++ πR)| ≤
      condMutualInfo S πU.toFinset πX.toFinset πY.toFinset := by
  let U := πU.toFinset
  let X := πX.toFinset
  let Y := πY.toFinset
  have hcomm : U ∪ Y ∪ X = U ∪ X ∪ Y := by
    ext z; simp only [Finset.mem_union]; tauto
  have hexp1 : entropyChain S A (πU ++ πY ++ πX ++ πR) =
      entropyChainAcc S A ∅ πU + entropyChainAcc S A U πY +
        entropyChainAcc S A (U ∪ Y) πX + entropyChainAcc S A (U ∪ X ∪ Y) πR := by
    unfold entropyChain
    simp only [entropyChainAcc_append, Finset.empty_union, List.toFinset_append]
    change entropyChainAcc S A ∅ πU + entropyChainAcc S A U πY +
      entropyChainAcc S A (U ∪ Y) πX + entropyChainAcc S A (U ∪ Y ∪ X) πR = _
    rw [hcomm]
  have hexp2 : entropyChain S A (πU ++ πX ++ πY ++ πR) =
      entropyChainAcc S A ∅ πU + entropyChainAcc S A U πX +
        entropyChainAcc S A (U ∪ X) πY + entropyChainAcc S A (U ∪ X ∪ Y) πR := by
    unfold entropyChain
    simp only [entropyChainAcc_append, Finset.empty_union, List.toFinset_append]
    rfl
  have hX_drop := entropyChainAcc_conditioning_drop_bounds hP A Y hY πX U
    hndX hU hX hUY hUX hXY.symm
  have hY_drop := entropyChainAcc_conditioning_drop_bounds hP A X hX πY U
    hndY hU hY hUX hUY hXY
  have hcmi_symm : condMutualInfo S U Y X = condMutualInfo S U X Y := by
    simp only [condMutualInfo, hcomm]
    ring
  rw [hcmi_symm] at hY_drop
  rw [hexp1, hexp2, abs_le]
  constructor <;> linarith [hX_drop.1, hX_drop.2, hY_drop.1, hY_drop.2]

private theorem abs_entropyChainAcc_le_inter_card {α : Type*} [DecidableEq α]
    {Λ : Finset α} {logq : ℝ} {S : Finset α → ℝ} (hP : PureEntropyProfile Λ logq S)
    (A : Finset α) :
    ∀ (π : List α) (U : Finset α),
      π.Nodup → U ⊆ Λ → π.toFinset ⊆ Λ → Disjoint U π.toFinset →
        |entropyChainAcc S A U π| ≤ logq * ((π.toFinset ∩ A).card : ℝ)
  | [], U, _hnd, _hU, _hπ, _hdisj => by
      simp [entropyChainAcc]
  | x :: xs, U, hnd, hU, hπ, hdisj => by
      rcases List.nodup_cons.mp hnd with ⟨hx_not_xs, hnd_xs⟩
      have hx_mem : x ∈ (x :: xs).toFinset := by simp
      have hx_Λ : x ∈ Λ := hπ hx_mem
      have hx_not_U : x ∉ U := Finset.disjoint_right.mp hdisj hx_mem
      have hxs_sub : xs.toFinset ⊆ Λ := fun z hz => hπ (by simp [hz])
      have hU'_sub : insert x U ⊆ Λ := Finset.insert_subset_iff.mpr ⟨hx_Λ, hU⟩
      have hdisj' : Disjoint (insert x U) xs.toFinset := by
        rw [Finset.disjoint_left]
        intro z hz hzxs
        rcases Finset.mem_insert.mp hz with rfl | hzU
        · exact hx_not_xs (List.mem_toFinset.mp hzxs)
        · exact Finset.disjoint_left.mp hdisj hzU (by simp [hzxs])
      have hih := abs_entropyChainAcc_le_inter_card hP A xs (insert x U) hnd_xs hU'_sub hxs_sub hdisj'
      have hstep := hP.single_step U hU x hx_Λ hx_not_U
      simp only [entropyChainAcc, List.toFinset_cons]
      by_cases hxA : x ∈ A
      · have hinter : (insert x xs.toFinset) ∩ A = insert x (xs.toFinset ∩ A) := by
          ext z; simp [hxA]
        have hx_not_inter : x ∉ xs.toFinset ∩ A := fun h =>
          hx_not_xs (List.mem_toFinset.mp (Finset.mem_inter.mp h).1)
        rw [hinter, Finset.card_insert_of_notMem hx_not_inter]
        push_cast
        simp only [hxA, ↓reduceIte]
        calc |(S (insert x U) - S U) + entropyChainAcc S A (insert x U) xs|
            ≤ |S (insert x U) - S U| + |entropyChainAcc S A (insert x U) xs| := abs_add_le _ _
          _ ≤ logq + logq * ((xs.toFinset ∩ A).card : ℝ) := add_le_add hstep hih
          _ = logq * (((xs.toFinset ∩ A).card : ℝ) + 1) := by ring
      · have hinter : (insert x xs.toFinset) ∩ A = xs.toFinset ∩ A := by
          ext z
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hz, hzA⟩
            · exact absurd hzA hxA
            · exact ⟨hz, hzA⟩
          · rintro ⟨hz, hzA⟩
            exact ⟨Or.inr hz, hzA⟩
        rw [hinter]
        simpa [hxA] using hih

private theorem entropyChainAcc_add_sdiff {α : Type*} [DecidableEq α]
    (S : Finset α → ℝ) (Λ A : Finset α) :
    ∀ (π : List α) (U : Finset α),
      π.toFinset ⊆ Λ →
        entropyChainAcc S A U π + entropyChainAcc S (Λ \ A) U π =
          S (U ∪ π.toFinset) - S U
  | [], U, _hπ => by
      simp [entropyChainAcc]
  | x :: xs, U, hπ => by
      have hx_Λ : x ∈ Λ := hπ (by simp)
      have hxs : xs.toFinset ⊆ Λ := fun z hz => hπ (by simp [hz])
      have hih := entropyChainAcc_add_sdiff S Λ A xs (insert x U) hxs
      have hunion : insert x U ∪ xs.toFinset = U ∪ (x :: xs).toFinset := by
        ext z; simp
      rw [hunion] at hih
      simp only [entropyChainAcc]
      by_cases hxA : x ∈ A
      · have hnot : x ∉ Λ \ A := by simp [hxA]
        simp only [hxA, hnot, ↓reduceIte]
        linarith
      · have hmem : x ∈ Λ \ A := Finset.mem_sdiff.mpr ⟨hx_Λ, hxA⟩
        simp only [hxA, hmem, ↓reduceIte]
        linarith

/-- Minority-site swap bound: swapping two adjacent disjoint blocks `πX` and `πY` changes `F_A`
by at most `2 * logq * min(|(X ∪ Y) ∩ A|, |(X ∪ Y) \ A|)`. -/
theorem abs_entropyChain_swap_le_minority {α : Type*} [DecidableEq α]
    {Λ : Finset α} {logq : ℝ} {S : Finset α → ℝ} (hP : PureEntropyProfile Λ logq S)
    (A : Finset α) {πU πX πY πR : List α}
    (hndX : πX.Nodup) (hndY : πY.Nodup)
    (hU : πU.toFinset ⊆ Λ) (hX : πX.toFinset ⊆ Λ) (hY : πY.toFinset ⊆ Λ)
    (hUX : Disjoint πU.toFinset πX.toFinset)
    (hUY : Disjoint πU.toFinset πY.toFinset)
    (hXY : Disjoint πX.toFinset πY.toFinset) :
    |entropyChain S A (πU ++ πY ++ πX ++ πR) -
        entropyChain S A (πU ++ πX ++ πY ++ πR)| ≤
      2 * logq * ((min ((πX.toFinset ∪ πY.toFinset) ∩ A).card
        ((πX.toFinset ∪ πY.toFinset) \ A).card : ℕ) : ℝ) := by
  let U := πU.toFinset
  let X := πX.toFinset
  let Y := πY.toFinset
  have hndXY : (πX ++ πY).Nodup := List.nodup_append.mpr ⟨hndX, hndY,
    fun a ha b hb hab => by
      subst hab
      exact Finset.disjoint_left.mp hXY (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)⟩
  have hndYX : (πY ++ πX).Nodup := List.nodup_append.mpr ⟨hndY, hndX,
    fun a ha b hb hab => by
      subst hab
      exact Finset.disjoint_right.mp hXY (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)⟩
  have hXY_sub : (πX ++ πY).toFinset ⊆ Λ := by
    rw [List.toFinset_append]; exact Finset.union_subset hX hY
  have hYX_sub : (πY ++ πX).toFinset ⊆ Λ := by
    rw [List.toFinset_append]; exact Finset.union_subset hY hX
  have hdisjXY : Disjoint U (πX ++ πY).toFinset := by
    rw [List.toFinset_append]; exact Finset.disjoint_union_right.mpr ⟨hUX, hUY⟩
  have hdisjYX : Disjoint U (πY ++ πX).toFinset := by
    rw [List.toFinset_append]; exact Finset.disjoint_union_right.mpr ⟨hUY, hUX⟩
  have hdiff_eq : ∀ B : Finset α,
      entropyChain S B (πU ++ πY ++ πX ++ πR) -
        entropyChain S B (πU ++ πX ++ πY ++ πR) =
        entropyChainAcc S B U (πY ++ πX) - entropyChainAcc S B U (πX ++ πY) := by
    intro B
    have hcomm : U ∪ Y ∪ X = U ∪ X ∪ Y := by ext z; simp only [Finset.mem_union]; tauto
    unfold entropyChain
    simp only [entropyChainAcc_append, Finset.empty_union, List.toFinset_append]
    change (entropyChainAcc S B ∅ πU + entropyChainAcc S B U πY +
        entropyChainAcc S B (U ∪ Y) πX + entropyChainAcc S B (U ∪ Y ∪ X) πR) -
      (entropyChainAcc S B ∅ πU + entropyChainAcc S B U πX +
        entropyChainAcc S B (U ∪ X) πY + entropyChainAcc S B (U ∪ X ∪ Y) πR) =
      (entropyChainAcc S B U πY + entropyChainAcc S B (U ∪ Y) πX) -
        (entropyChainAcc S B U πX + entropyChainAcc S B (U ∪ X) πY)
    rw [hcomm]
    ring
  have hbound_inter : |entropyChain S A (πU ++ πY ++ πX ++ πR) -
      entropyChain S A (πU ++ πX ++ πY ++ πR)| ≤
      2 * logq * (((X ∪ Y) ∩ A).card : ℝ) := by
    rw [hdiff_eq A]
    have hb1 := abs_entropyChainAcc_le_inter_card hP A (πY ++ πX) U hndYX hU hYX_sub hdisjYX
    have hb2 := abs_entropyChainAcc_le_inter_card hP A (πX ++ πY) U hndXY hU hXY_sub hdisjXY
    rw [List.toFinset_append, Finset.union_comm Y X] at hb1
    rw [List.toFinset_append] at hb2
    calc |entropyChainAcc S A U (πY ++ πX) - entropyChainAcc S A U (πX ++ πY)|
        ≤ |entropyChainAcc S A U (πY ++ πX)| + |entropyChainAcc S A U (πX ++ πY)| :=
          abs_sub _ _
      _ ≤ logq * (((X ∪ Y) ∩ A).card : ℝ) + logq * (((X ∪ Y) ∩ A).card : ℝ) :=
          add_le_add hb1 hb2
      _ = 2 * logq * (((X ∪ Y) ∩ A).card : ℝ) := by ring
  have hbound_sdiff : |entropyChain S A (πU ++ πY ++ πX ++ πR) -
      entropyChain S A (πU ++ πX ++ πY ++ πR)| ≤
      2 * logq * (((X ∪ Y) \ A).card : ℝ) := by
    rw [hdiff_eq A]
    have hsum1 := entropyChainAcc_add_sdiff S Λ A (πY ++ πX) U hYX_sub
    have hsum2 := entropyChainAcc_add_sdiff S Λ A (πX ++ πY) U hXY_sub
    rw [List.toFinset_append, Finset.union_comm Y X] at hsum1
    rw [List.toFinset_append] at hsum2
    have hneg : entropyChainAcc S A U (πY ++ πX) - entropyChainAcc S A U (πX ++ πY) =
        - (entropyChainAcc S (Λ \ A) U (πY ++ πX) - entropyChainAcc S (Λ \ A) U (πX ++ πY)) := by
      linarith
    rw [hneg, abs_neg]
    have hb1 := abs_entropyChainAcc_le_inter_card hP (Λ \ A) (πY ++ πX) U hndYX hU hYX_sub hdisjYX
    have hb2 := abs_entropyChainAcc_le_inter_card hP (Λ \ A) (πX ++ πY) U hndXY hU hXY_sub hdisjXY
    have hsdiff_eq : (X ∪ Y) ∩ (Λ \ A) = (X ∪ Y) \ A := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨hz, _, hnot⟩; exact ⟨hz, hnot⟩
      · rintro ⟨hz, hnot⟩
        exact ⟨hz, Finset.union_subset hX hY hz, hnot⟩
    rw [List.toFinset_append, Finset.union_comm Y X, hsdiff_eq] at hb1
    rw [List.toFinset_append, hsdiff_eq] at hb2
    calc |entropyChainAcc S (Λ \ A) U (πY ++ πX) - entropyChainAcc S (Λ \ A) U (πX ++ πY)|
        ≤ |entropyChainAcc S (Λ \ A) U (πY ++ πX)| + |entropyChainAcc S (Λ \ A) U (πX ++ πY)| :=
          abs_sub _ _
      _ ≤ logq * (((X ∪ Y) \ A).card : ℝ) + logq * (((X ∪ Y) \ A).card : ℝ) :=
          add_le_add hb1 hb2
      _ = 2 * logq * (((X ∪ Y) \ A).card : ℝ) := by ring
  change _ ≤ 2 * logq * ((min ((X ∪ Y) ∩ A).card ((X ∪ Y) \ A).card : ℕ) : ℝ)
  by_cases hle : ((X ∪ Y) ∩ A).card ≤ ((X ∪ Y) \ A).card
  · rw [Nat.min_eq_left hle]
    exact hbound_inter
  · have hgt : ((X ∪ Y) \ A).card ≤ ((X ∪ Y) ∩ A).card := by omega
    rw [Nat.min_eq_right hgt]
    exact hbound_sdiff

/-- Unconditioned mutual information `I(X : Y) = S(X) + S(Y) - S(X ∪ Y)`. -/
def mutualInfo {α : Type*} [DecidableEq α] (S : Finset α → ℝ) (X Y : Finset α) : ℝ :=
  S X + S Y - S (X ∪ Y)

/-- Exact chain rule for conditional mutual information in the first argument:
`I(X₁ ∪ X₂ : Y | U) = I(X₁ : Y | U) + I(X₂ : Y | U ∪ X₁)`. -/
theorem condMutualInfo_union_left {α : Type*} [DecidableEq α] (S : Finset α → ℝ)
    (U X₁ X₂ Y : Finset α) :
    condMutualInfo S U (X₁ ∪ X₂) Y =
      condMutualInfo S U X₁ Y + condMutualInfo S (U ∪ X₁) X₂ Y := by
  simp only [condMutualInfo, ← Finset.union_assoc]
  ring

/-- Sequential conditioning sum `∑_t I(H_t : B | W₀ ∪ H_{< t})` across a list of hole cells. -/
def holeChainSum {α : Type*} [DecidableEq α] (S : Finset α → ℝ)
    (W₀ B : Finset α) : List (Finset α) → ℝ
  | [] => 0
  | H :: hs => condMutualInfo S W₀ H B + holeChainSum S (W₀ ∪ H) B hs

/-- Telescoping identity expanding `I(⋃_{H ∈ holes} H : B | W₀)` into `holeChainSum S W₀ B holes`. -/
theorem condMutualInfo_foldr_eq_holeChainSum {α : Type*} [DecidableEq α] (S : Finset α → ℝ)
    (W₀ B : Finset α) (holes : List (Finset α)) :
    condMutualInfo S W₀ (holes.foldr (· ∪ ·) ∅) B = holeChainSum S W₀ B holes := by
  induction holes generalizing W₀ with
  | nil =>
      simp [holeChainSum, condMutualInfo]
  | cons H hs ih =>
      simp only [List.foldr_cons, holeChainSum, condMutualInfo_union_left, ih (W₀ ∪ H)]

/-- Strong subadditivity at `∅` gives `I(X : Y | U) ≤ I(X : Y ∪ U)` whenever `U, X ⊆ Λ` are
disjoint (`I(X : Y ∪ U) - I(X : Y | U) = I(X : U) ≥ 0`). -/
theorem condMutualInfo_le_mutualInfo_union {α : Type*} [DecidableEq α]
    {Λ : Finset α} {logq : ℝ} {S : Finset α → ℝ} (hP : PureEntropyProfile Λ logq S)
    {U X : Finset α} (Y : Finset α)
    (hU : U ⊆ Λ) (hX : X ⊆ Λ) (hUX : Disjoint U X) :
    condMutualInfo S U X Y ≤ mutualInfo S X (Y ∪ U) := by
  have hssa0 := hP.ssa ∅ U X (Finset.empty_subset Λ) hU hX
    (Finset.disjoint_empty_left U) (Finset.disjoint_empty_left X) hUX
  simp only [Finset.empty_union, hP.empty_eq] at hssa0
  have h1 : Y ∪ U = U ∪ Y := Finset.union_comm Y U
  have h2 : X ∪ (Y ∪ U) = U ∪ X ∪ Y := by
    ext z; simp only [Finset.mem_union]; tauto
  unfold condMutualInfo mutualInfo
  rw [h2, h1]
  linarith

/-- Pure-state duality for conditional mutual information: on a pure state on `Λ`, if `W, X, Y ⊆ Λ`
are pairwise disjoint and `E = Λ \ (W ∪ X ∪ Y)` is the complementary exterior, then
`I(X : Y | W) = I(X : Y | E)` identically. -/
theorem condMutualInfo_pure_compl {α : Type*} [DecidableEq α]
    {Λ : Finset α} {logq : ℝ} {S : Finset α → ℝ} (hP : PureEntropyProfile Λ logq S)
    {W X Y : Finset α} (hW : W ⊆ Λ) (hX : X ⊆ Λ) (hY : Y ⊆ Λ)
    (hWX : Disjoint W X) (hWY : Disjoint W Y) (hXY : Disjoint X Y) :
    condMutualInfo S W X Y = condMutualInfo S (Λ \ (W ∪ X ∪ Y)) X Y := by
  let E := Λ \ (W ∪ X ∪ Y)
  have hWX_sub : W ∪ X ⊆ Λ := Finset.union_subset hW hX
  have hWY_sub : W ∪ Y ⊆ Λ := Finset.union_subset hW hY
  have hWXY_sub : W ∪ X ∪ Y ⊆ Λ := Finset.union_subset hWX_sub hY
  have hc1 : Λ \ (W ∪ X) = E ∪ Y := by
    ext z
    simp only [E, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hzΛ, hnot⟩
      by_cases hzY : z ∈ Y
      · exact Or.inr hzY
      · exact Or.inl ⟨hzΛ, fun h => h.elim hnot hzY⟩
    · rintro (⟨hzΛ, hnot⟩ | hzY)
      · exact ⟨hzΛ, fun h => hnot (Or.inl h)⟩
      · refine ⟨hY hzY, ?_⟩
        rintro (hzW | hzX)
        · exact Finset.disjoint_left.mp hWY hzW hzY
        · exact Finset.disjoint_left.mp hXY hzX hzY
  have hc2 : Λ \ (W ∪ Y) = E ∪ X := by
    ext z
    simp only [E, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hzΛ, hnot⟩
      by_cases hzX : z ∈ X
      · exact Or.inr hzX
      · exact Or.inl ⟨hzΛ, fun h => by rcases h with (hW' | hX') | hY' <;> tauto⟩
    · rintro (⟨hzΛ, hnot⟩ | hzX)
      · exact ⟨hzΛ, fun h => by rcases h with hW' | hY' <;> [exact hnot (Or.inl (Or.inl hW')); exact hnot (Or.inr hY')]⟩
      · refine ⟨hX hzX, ?_⟩
        rintro (hzW | hzY)
        · exact Finset.disjoint_left.mp hWX hzW hzX
        · exact Finset.disjoint_right.mp hXY hzY hzX
  have hc3 : Λ \ W = E ∪ X ∪ Y := by
    ext z
    simp only [E, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hzΛ, hnotW⟩
      by_cases hzY : z ∈ Y
      · exact Or.inr hzY
      · left
        by_cases hzX : z ∈ X
        · exact Or.inr hzX
        · exact Or.inl ⟨hzΛ, fun h => by rcases h with (hW' | hX') | hY' <;> tauto⟩
    · rintro ((⟨hzΛ, hnot⟩ | hzX) | hzY)
      · exact ⟨hzΛ, fun hzW => hnot (Or.inl (Or.inl hzW))⟩
      · exact ⟨hX hzX, fun hzW => Finset.disjoint_left.mp hWX hzW hzX⟩
      · exact ⟨hY hzY, fun hzW => Finset.disjoint_left.mp hWY hzW hzY⟩
  unfold condMutualInfo
  rw [← hP.compl_eq (W ∪ X) hWX_sub, ← hP.compl_eq (W ∪ Y) hWY_sub,
    ← hP.compl_eq W hW, ← hP.compl_eq (W ∪ X ∪ Y) hWXY_sub, hc1, hc2, hc3]
  change S (E ∪ Y) + S (E ∪ X) - S (E ∪ X ∪ Y) - S E =
    S (E ∪ X) + S (E ∪ Y) - S E - S (E ∪ X ∪ Y)
  ring

/-- **Pure-State Two-Label Conditional Mutual Information Reduction**:
if `G, B, U ⊆ Λ` are pairwise disjoint and `G = D₀ ∪ H ∪ D₁` is partitioned into two label classes
`D₀, D₁` and a family `holes` of codimension-2 hole cells (`H = holes.foldr (· ∪ ·) ∅`, with
`D₀, H, D₁` pairwise disjoint), then on any pure state on `Λ`,
`I(G : B | U) ≤ I(D₀ : B ∪ U) + I(D₁ : B ∪ (Λ \ (U ∪ G ∪ B))) + holeChainSum S (U ∪ D₀) B holes`.
Unlike mixed classical distributions (e.g. `U = X ⊕ Y`), purity of the global state on `Λ` converts
`I(D₁ : B | U ∪ D₀ ∪ H)` into `I(D₁ : B | E₁) ≤ I(D₁ : B ∪ E₁)` on the complementary label-`1`
exterior `E₁ = Λ \ (U ∪ G ∪ B)`. -/
theorem condMutualInfo_twoLabel_le {α : Type*} [DecidableEq α]
    {Λ : Finset α} {logq : ℝ} {S : Finset α → ℝ} (hP : PureEntropyProfile Λ logq S)
    {G B U D₀ D₁ : Finset α} (holes : List (Finset α))
    (hG : G ⊆ Λ) (hB : B ⊆ Λ) (hU : U ⊆ Λ)
    (hUG : Disjoint U G) (hUB : Disjoint U B) (hGB : Disjoint G B)
    (hpart : G = D₀ ∪ holes.foldr (· ∪ ·) ∅ ∪ D₁)
    (hD01 : Disjoint D₀ D₁)
    (hHD1 : Disjoint (holes.foldr (· ∪ ·) ∅) D₁) :
    condMutualInfo S U G B ≤
      mutualInfo S D₀ (B ∪ U) +
        mutualInfo S D₁ (B ∪ (Λ \ (U ∪ G ∪ B))) +
        holeChainSum S (U ∪ D₀) B holes := by
  let H := holes.foldr (· ∪ ·) ∅
  have hD0_G : D₀ ⊆ G := by rw [hpart]; exact Finset.subset_union_left.trans Finset.subset_union_left
  have hH_G : H ⊆ G := by rw [hpart]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have hD1_G : D₁ ⊆ G := by rw [hpart]; exact Finset.subset_union_right
  have hD0 : D₀ ⊆ Λ := hD0_G.trans hG
  have hH : H ⊆ Λ := hH_G.trans hG
  have hD1 : D₁ ⊆ Λ := hD1_G.trans hG
  have hUD0 : Disjoint U D₀ := Finset.disjoint_of_subset_right hD0_G hUG
  let W := U ∪ D₀ ∪ H
  have hW_sub : W ⊆ Λ := Finset.union_subset (Finset.union_subset hU hD0) hH
  have hWD1 : Disjoint W D₁ := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, hD01⟩, hHD1⟩
    exact Finset.disjoint_of_subset_right hD1_G hUG
  have hWB : Disjoint W B := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hUB, ?_⟩, ?_⟩
    · exact Finset.disjoint_of_subset_left hD0_G hGB
    · exact Finset.disjoint_of_subset_left hH_G hGB
  have hD1B : Disjoint D₁ B := Finset.disjoint_of_subset_left hD1_G hGB
  have hE1_eq : Λ \ (W ∪ D₁ ∪ B) = Λ \ (U ∪ G ∪ B) := by
    have hu : W ∪ D₁ = U ∪ G := by
      dsimp only [W, H]
      rw [hpart]
      ext z; simp only [Finset.mem_union]; tauto
    rw [hu]
  let E₁ := Λ \ (U ∪ G ∪ B)
  have hE1_sub : E₁ ⊆ Λ := Finset.sdiff_subset
  have hE1D1 : Disjoint E₁ D₁ := by
    rw [Finset.disjoint_left]
    intro z hzE hzD1
    have hzG := hD1_G hzD1
    exact (Finset.mem_sdiff.mp hzE).2 (by simp [hzG])
  have hchain : condMutualInfo S U G B =
      condMutualInfo S U D₀ B + condMutualInfo S (U ∪ D₀) H B + condMutualInfo S W D₁ B := by
    calc condMutualInfo S U G B
        = condMutualInfo S U ((D₀ ∪ H) ∪ D₁) B := by rw [← hpart]
      _ = condMutualInfo S U (D₀ ∪ H) B + condMutualInfo S (U ∪ (D₀ ∪ H)) D₁ B :=
          condMutualInfo_union_left S U (D₀ ∪ H) D₁ B
      _ = condMutualInfo S U D₀ B + condMutualInfo S (U ∪ D₀) H B + condMutualInfo S W D₁ B := by
          rw [condMutualInfo_union_left S U D₀ H B, ← Finset.union_assoc]
  have hb0 : condMutualInfo S U D₀ B ≤ mutualInfo S D₀ (B ∪ U) :=
    condMutualInfo_le_mutualInfo_union hP B hU hD0 hUD0
  have hb1 : condMutualInfo S W D₁ B ≤ mutualInfo S D₁ (B ∪ E₁) := by
    rw [condMutualInfo_pure_compl hP hW_sub hD1 hB hWD1 hWB hD1B, hE1_eq]
    exact condMutualInfo_le_mutualInfo_union hP B hE1_sub hD1 hE1D1
  have hbH : condMutualInfo S (U ∪ D₀) H B = holeChainSum S (U ∪ D₀) B holes :=
    condMutualInfo_foldr_eq_holeChainSum S (U ∪ D₀) B holes
  linarith

end TruthMines.HigherDimAreaLaw
