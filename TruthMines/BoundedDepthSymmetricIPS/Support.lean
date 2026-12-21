module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Option

/-!
# Elementary Bochert 3-Cycle and Support Extraction for Bounded-Index Permutation Subgroups

Self-contained elementary proof (via Bochert's 1889 overlapping-support commutator and a
`p`-block disjoint-transposition bootstrap, with no primitive-group classification) that any
subgroup `H ≤ Sym_n` of index strictly less than `min (k₀!) (m^p)` (when `4 k₀ ≤ n` and
`4 k₀ (p m + 2) ≤ n`) admits a canonical support `S ⊆ Fin n` of cardinality `|S| < p` such that
every `3`-cycle `threeCycle x y z` on `(Fin n) \ S` belongs to `H`.
-/

@[expose] public section

namespace TruthMines.BoundedDepthSymmetricIPS

/-! ## 1. `3`-cycles and Bochert's commutator identity -/

private lemma perm_apply_inv_self {α : Type*} (σ : Equiv.Perm α) (x : α) :
    σ (σ⁻¹ x) = x := by
  change (σ * σ⁻¹) x = x
  simp

private lemma perm_inv_apply_self {α : Type*} (σ : Equiv.Perm α) (x : α) :
    σ⁻¹ (σ x) = x := by
  change (σ⁻¹ * σ) x = x
  simp

/-- The `3`-cycle `(x  y  z) := swap x y * swap y z`, mapping `x ↦ y ↦ z ↦ x` when
`x, y, z` are pairwise distinct. -/
def threeCycle {α : Type*} [DecidableEq α] (x y z : α) : Equiv.Perm α :=
  Equiv.swap x y * Equiv.swap y z

lemma threeCycle_apply_first {α : Type*} [DecidableEq α] {x y z : α}
    (hxy : x ≠ y) (hxz : x ≠ z) :
    threeCycle x y z x = y := by
  simp [threeCycle, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxy hxz]

lemma threeCycle_apply_second {α : Type*} [DecidableEq α] {x y z : α}
    (hxz : x ≠ z) (hyz : y ≠ z) :
    threeCycle x y z y = z := by
  simp [threeCycle, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (Ne.symm hxz) (Ne.symm hyz)]

lemma threeCycle_apply_third {α : Type*} [DecidableEq α] (x y z : α) :
    threeCycle x y z z = x := by
  simp [threeCycle, Equiv.Perm.mul_apply]

lemma threeCycle_apply_of_ne {α : Type*} [DecidableEq α] {x y z u : α}
    (hux : u ≠ x) (huy : u ≠ y) (huz : u ≠ z) :
    threeCycle x y z u = u := by
  simp [threeCycle, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne huy huz,
    Equiv.swap_apply_of_ne_of_ne hux huy]

lemma threeCycle_rotate {α : Type*} [DecidableEq α] {x y z : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    threeCycle x y z = threeCycle y z x := by
  refine Equiv.ext fun u => ?_
  by_cases hux : u = x
  · subst u
    rw [threeCycle_apply_first hxy hxz, threeCycle_apply_third]
  · by_cases huy : u = y
    · subst u
      rw [threeCycle_apply_second hxz hyz, threeCycle_apply_first hyz (Ne.symm hxy)]
    · by_cases huz : u = z
      · subst u
        rw [threeCycle_apply_third, threeCycle_apply_second (Ne.symm hxy) (Ne.symm hxz)]
      · rw [threeCycle_apply_of_ne hux huy huz, threeCycle_apply_of_ne huy huz hux]

lemma threeCycle_inv {α : Type*} [DecidableEq α] {x y z : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (threeCycle x y z)⁻¹ = threeCycle x z y := by
  refine Equiv.ext fun u => ?_
  rw [Equiv.Perm.inv_eq_iff_eq]
  by_cases hux : u = x
  · subst u
    rw [threeCycle_apply_first hxz hxy, threeCycle_apply_third]
  · by_cases huy : u = y
    · subst u
      rw [threeCycle_apply_third, threeCycle_apply_first hxy hxz]
    · by_cases huz : u = z
      · subst u
        rw [threeCycle_apply_second hxy (Ne.symm hyz),
            threeCycle_apply_second hxz hyz]
      · rw [threeCycle_apply_of_ne hux huz huy, threeCycle_apply_of_ne hux huy huz]

lemma conj_swap_eq {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) (x y : α) :
    σ * Equiv.swap x y * σ⁻¹ = Equiv.swap (σ x) (σ y) := by
  refine Equiv.ext fun u => ?_
  simp only [Equiv.Perm.mul_apply]
  by_cases h1 : σ⁻¹ u = x
  · have hu : u = σ x := by rw [← h1, perm_apply_inv_self]
    rw [h1, hu]
    simp
  · by_cases h2 : σ⁻¹ u = y
    · have hu : u = σ y := by rw [← h2, perm_apply_inv_self]
      rw [h2, hu]
      simp
    · have hu1 : u ≠ σ x := fun h => h1 (by rw [h, perm_inv_apply_self])
      have hu2 : u ≠ σ y := fun h => h2 (by rw [h, perm_inv_apply_self])
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
          Equiv.swap_apply_of_ne_of_ne hu1 hu2,
          perm_apply_inv_self]

lemma conj_threeCycle {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) (x y z : α) :
    σ * threeCycle x y z * σ⁻¹ = threeCycle (σ x) (σ y) (σ z) := by
  calc σ * (Equiv.swap x y * Equiv.swap y z) * σ⁻¹
      = (σ * Equiv.swap x y * σ⁻¹) * (σ * Equiv.swap y z * σ⁻¹) := by
          simp [mul_assoc]
    _ = Equiv.swap (σ x) (σ y) * Equiv.swap (σ y) (σ z) := by
          rw [conj_swap_eq, conj_swap_eq]
    _ = threeCycle (σ x) (σ y) (σ z) := rfl

/-- If `σ : Perm α` fixes every point outside `S : Finset α`, then `σ` maps `S` into `S`,
and so does `σ⁻¹`. -/
lemma mem_of_fix_compl {α : Type*} [DecidableEq α] {S : Finset α} {σ : Equiv.Perm α}
    (hfix : ∀ u, u ∉ S → σ u = u) :
    (∀ u, u ∉ S → σ⁻¹ u = u) ∧ (∀ u ∈ S, σ u ∈ S) ∧ (∀ u ∈ S, σ⁻¹ u ∈ S) := by
  have hinv : ∀ u, u ∉ S → σ⁻¹ u = u := by
    intro u hu
    exact σ.injective (by rw [perm_apply_inv_self, hfix u hu])
  have hmap : ∀ u ∈ S, σ u ∈ S := by
    intro u hu
    by_contra hnot
    have := hinv (σ u) hnot
    rw [perm_inv_apply_self] at this
    exact hnot (this ▸ hu)
  have hmap_inv : ∀ u ∈ S, σ⁻¹ u ∈ S := by
    intro u hu
    by_contra hnot
    have := hfix (σ⁻¹ u) hnot
    rw [perm_apply_inv_self] at this
    exact hnot (this ▸ hu)
  exact ⟨hinv, hmap, hmap_inv⟩

/-- **Bochert's 1889 overlapping-support commutator lemma:**
If `g` is supported in `B`, `h` is supported in `T ∪ {x}` with `Disjoint T B` and `x ∈ B`,
`g x ≠ x`, and `h x ≠ x`, then `(h * g * h⁻¹) * g⁻¹ = threeCycle x (h x) (g x)` with
`x, h x, g x` pairwise distinct. -/
lemma bochert_commutator_eq_threeCycle {α : Type*} [DecidableEq α]
    {T B : Finset α} (hdisj : Disjoint T B)
    {g h : Equiv.Perm α} {x : α} (hxB : x ∈ B)
    (hg_supp : ∀ u, u ∉ B → g u = u)
    (hh_supp : ∀ u, u ∉ insert x T → h u = u)
    (hgx : g x ≠ x) (hhx : h x ≠ x) :
    x ≠ h x ∧ x ≠ g x ∧ h x ≠ g x ∧
      (h * g * h⁻¹) * g⁻¹ = threeCycle x (h x) (g x) := by
  obtain ⟨hg_inv_supp, hg_map, hg_inv_map⟩ := mem_of_fix_compl hg_supp
  obtain ⟨hh_inv_supp, hh_map, hh_inv_map⟩ := mem_of_fix_compl hh_supp
  have hyB : g x ∈ B := hg_map x hxB
  have hz_mem : h x ∈ insert x T := hh_map x (Finset.mem_insert_self x T)
  have hzT : h x ∈ T := by
    rcases Finset.mem_insert.mp hz_mem with hEq | hT
    · exact absurd hEq hhx
    · exact hT
  have hxz : x ≠ h x := Ne.symm hhx
  have hxy : x ≠ g x := Ne.symm hgx
  have hzy : h x ≠ g x := fun hEq =>
    Finset.disjoint_left.mp hdisj hzT (hEq ▸ hyB)
  have hw_mem : h⁻¹ x ∈ insert x T := hh_inv_map x (Finset.mem_insert_self x T)
  have hwT : h⁻¹ x ∈ T := by
    rcases Finset.mem_insert.mp hw_mem with hEq | hT
    · exfalso
      have := congrArg h hEq
      rw [perm_apply_inv_self] at this
      exact hhx this.symm
    · exact hT
  refine ⟨hxz, hxy, hzy, ?_⟩
  refine Equiv.ext fun u => ?_
  simp only [Equiv.Perm.mul_apply]
  by_cases hux : u = x
  · subst u
    rw [threeCycle_apply_first hxz hxy]
    have hdB : g⁻¹ x ∈ B := hg_inv_map x hxB
    have hdx : g⁻¹ x ≠ x := fun hEq => by
      have := congrArg g hEq
      rw [perm_apply_inv_self] at this
      exact hgx this.symm
    have hd_not : g⁻¹ x ∉ insert x T := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hdx, fun hT => Finset.disjoint_left.mp hdisj hT hdB⟩
    rw [hh_inv_supp (g⁻¹ x) hd_not, perm_apply_inv_self]
  · by_cases huz : u = h x
    · rw [huz, threeCycle_apply_second hxy hzy]
      have hz_notB : h x ∉ B := Finset.disjoint_left.mp hdisj hzT
      have hy_not : g x ∉ insert x T := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hgx, fun hT => Finset.disjoint_left.mp hdisj hT hyB⟩
      rw [hg_inv_supp (h x) hz_notB, perm_inv_apply_self, hh_supp (g x) hy_not]
    · by_cases huy : u = g x
      · rw [huy, threeCycle_apply_third]
        have hw_notB : h⁻¹ x ∉ B := Finset.disjoint_left.mp hdisj hwT
        have hg_inv_gx : g⁻¹ (g x) = x := perm_inv_apply_self g x
        rw [hg_inv_gx, hg_supp (h⁻¹ x) hw_notB, perm_apply_inv_self]
      · rw [threeCycle_apply_of_ne hux huz huy]
        by_cases huT : u ∈ T
        · have hu_notB : u ∉ B := Finset.disjoint_left.mp hdisj huT
          rw [hg_inv_supp u hu_notB]
          have hq_mem : h⁻¹ u ∈ insert x T :=
            hh_inv_map u (Finset.mem_insert_of_mem huT)
          have hqx : h⁻¹ u ≠ x := fun hEq => by
            have := congrArg h hEq
            rw [perm_apply_inv_self] at this
            exact huz this
          have hqT : h⁻¹ u ∈ T := by
            rcases Finset.mem_insert.mp hq_mem with hEq | hT
            · exact absurd hEq hqx
            · exact hT
          have hq_notB : h⁻¹ u ∉ B := Finset.disjoint_left.mp hdisj hqT
          rw [hg_supp (h⁻¹ u) hq_notB, perm_apply_inv_self]
        · have hu_not_ins : u ∉ insert x T := by
            simp only [Finset.mem_insert, not_or]
            exact ⟨hux, huT⟩
          by_cases huB : u ∈ B
          · have hvB : g⁻¹ u ∈ B := hg_inv_map u huB
            have hvx : g⁻¹ u ≠ x := fun hEq => by
              have := congrArg g hEq
              rw [perm_apply_inv_self] at this
              exact huy this
            have hv_not_ins : g⁻¹ u ∉ insert x T := by
              simp only [Finset.mem_insert, not_or]
              exact ⟨hvx, fun hT => Finset.disjoint_left.mp hdisj hT hvB⟩
            rw [hh_inv_supp (g⁻¹ u) hv_not_ins, perm_apply_inv_self, hh_supp u hu_not_ins]
          · rw [hg_inv_supp u huB, hh_inv_supp u hu_not_ins,
                hg_supp u huB, hh_supp u hu_not_ins]

/-! ## 2. Bounded-index permutation subgroup predicate and `3`-cycle equivalence -/

/-- A subgroup predicate on `Equiv.Perm (Fin n)` admitting at most `s` distinct left cosets. -/
structure BoundedIndexPermGroup (n s : ℕ) where
  mem : Equiv.Perm (Fin n) → Prop
  one_mem : mem 1
  mul_mem : ∀ {a b}, mem a → mem b → mem (a * b)
  inv_mem : ∀ {a}, mem a → mem a⁻¹
  exists_coset_collision :
    ∀ {ι : Type} [Fintype ι], s < Fintype.card ι →
      ∀ f : ι → Equiv.Perm (Fin n),
        ∃ i j : ι, i ≠ j ∧ mem ((f i)⁻¹ * f j)

namespace BoundedIndexPermGroup

lemma conj_mem {n s : ℕ} (H : BoundedIndexPermGroup n s)
    {g h : Equiv.Perm (Fin n)} (hg : H.mem g) (hh : H.mem h) :
    H.mem (g * h * g⁻¹) :=
  H.mul_mem (H.mul_mem hg hh) (H.inv_mem hg)

/-- `x` and `y` are `3`-cycle equivalent in `H` if `x = y` or some `3`-cycle `(x  y  z)` lies in `H`. -/
def relH {n s : ℕ} (H : BoundedIndexPermGroup n s) (x y : Fin n) : Prop :=
  x = y ∨ ∃ z : Fin n, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ H.mem (threeCycle x y z)

lemma relH_refl {n s : ℕ} (H : BoundedIndexPermGroup n s) (x : Fin n) :
    H.relH x x :=
  Or.inl rfl

lemma relH_symm {n s : ℕ} (H : BoundedIndexPermGroup n s) {x y : Fin n}
    (h : H.relH x y) : H.relH y x := by
  rcases h with rfl | ⟨z, hxy, hxz, hyz, hmem⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨z, Ne.symm hxy, hyz, hxz, ?_⟩
    have hinv := H.inv_mem hmem
    rw [threeCycle_inv hxy hxz hyz,
        threeCycle_rotate hxz hxy (Ne.symm hyz),
        threeCycle_rotate (Ne.symm hyz) (Ne.symm hxz) (Ne.symm hxy)] at hinv
    exact hinv

lemma relH_trans {n s : ℕ} (H : BoundedIndexPermGroup n s) {a b d : Fin n}
    (hab : H.relH a b) (hbd : H.relH b d) : H.relH a d := by
  rcases hab with rfl | ⟨c, hab_ne, hac_ne, hbc_ne, hc1⟩
  · exact hbd
  rcases hbd with rfl | ⟨e, hbd_ne, hbe_ne, hde_ne, hc2⟩
  · exact Or.inr ⟨c, hab_ne, hac_ne, hbc_ne, hc1⟩
  by_cases had : a = d
  · exact Or.inl had
  by_cases hcd : c = d
  · subst c
    have hinv := H.inv_mem hc1
    rw [threeCycle_inv hab_ne hac_ne hbc_ne] at hinv
    exact Or.inr ⟨b, had, hab_ne, Ne.symm hbc_ne, hinv⟩
  · by_cases hea : e = a
    · subst e
      have hinv := H.inv_mem hc2
      rw [threeCycle_inv hbd_ne hbe_ne hde_ne,
          threeCycle_rotate hbe_ne hbd_ne (Ne.symm hde_ne)] at hinv
      exact Or.inr ⟨b, had, hab_ne, Ne.symm hbd_ne, hinv⟩
    · by_cases hce : c = e
      · subst e
        have hconj := H.conj_mem hc2 hc1
        rw [conj_threeCycle,
            threeCycle_apply_of_ne hab_ne had hac_ne,
            threeCycle_apply_first hbd_ne hbc_ne,
            threeCycle_apply_third] at hconj
        exact Or.inr ⟨b, had, hab_ne, Ne.symm hbd_ne, hconj⟩
      · have hconj := H.conj_mem hc2 hc1
        rw [conj_threeCycle,
            threeCycle_apply_of_ne hab_ne had (Ne.symm hea),
            threeCycle_apply_first hbd_ne hbe_ne,
            threeCycle_apply_of_ne (Ne.symm hbc_ne) hcd hce] at hconj
        exact Or.inr ⟨c, had, hac_ne, Ne.symm hcd, hconj⟩

/-- On any `relH`-equivalence class, `H` contains every `3`-cycle of distinct elements. -/
lemma mem_threeCycle_of_relH {n s : ℕ} (H : BoundedIndexPermGroup n s)
    {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hr1 : H.relH x y) (hr2 : H.relH y z) :
    H.mem (threeCycle x y z) := by
  rcases hr1 with rfl | ⟨w, _, hxw, hyw, h1⟩
  · exact absurd rfl hxy
  by_cases hwz : w = z
  · subst w; exact h1
  rcases hr2 with rfl | ⟨u, _, hyu, hzu, h2⟩
  · exact absurd rfl hyz
  by_cases hux : u = x
  · subst u
    rw [threeCycle_rotate hxy hxz hyz, threeCycle_rotate hyz (Ne.symm hxy) (Ne.symm hxz)]
    rw [threeCycle_rotate hyz hyu hzu] at h2
    exact h2
  by_cases huw : u = w
  · subst u
    have h2inv := H.inv_mem h2
    rw [threeCycle_inv hyz hyu hzu] at h2inv
    have hc1 := H.conj_mem h2inv h1
    rw [conj_threeCycle,
        threeCycle_apply_of_ne hxy hxw hxz,
        threeCycle_apply_first hyu hyz,
        threeCycle_apply_second hyz (Ne.symm hzu)] at hc1
    have hc2 := H.conj_mem h1 hc1
    rw [conj_threeCycle,
        threeCycle_apply_first hxy hxw,
        threeCycle_apply_third,
        threeCycle_apply_of_ne (Ne.symm hxz) (Ne.symm hyz) (Ne.symm hwz)] at hc2
    have hc3 := H.inv_mem hc2
    rw [threeCycle_inv (Ne.symm hxy) hyz hxz,
        ← threeCycle_rotate hxy hxz hyz] at hc3
    exact hc3
  · have hc1 := H.conj_mem h2 h1
    rw [conj_threeCycle,
        threeCycle_apply_of_ne hxy hxz (Ne.symm hux),
        threeCycle_apply_first hyz hyu,
        threeCycle_apply_of_ne (Ne.symm hyw) hwz (Ne.symm huw)] at hc1
    have hc2 := H.conj_mem h1 hc1
    rw [conj_threeCycle,
        threeCycle_apply_first hxy hxw,
        threeCycle_apply_of_ne (Ne.symm hxz) (Ne.symm hyz) (Ne.symm hwz),
        threeCycle_apply_third,
        ← threeCycle_rotate hxy hxz hyz] at hc2
    exact hc2

/-! ## 3. Bochert `3`-cycle extraction on subsets of size `≥ 2 k₀` -/

/-- Extending a permutation on `{u : Fin n // u ∈ A}` by the identity outside `A` fixes `Aᶜ`. -/
lemma ofSubtype_apply_of_not_mem {n : ℕ} {A : Finset (Fin n)}
    (α : Equiv.Perm {u : Fin n // u ∈ A}) {u : Fin n} (hu : u ∉ A) :
    Equiv.Perm.ofSubtype α u = u :=
  Equiv.Perm.ofSubtype_apply_of_not_mem α hu

/-- If `s < k₀!` and `A.card = k₀`, then `H` contains a non-identity permutation supported in `A`. -/
lemma exists_nontrivial_perm_on_finset {n s k₀ : ℕ}
    (H : BoundedIndexPermGroup n s) (hs : s < Nat.factorial k₀)
    {A : Finset (Fin n)} (hA : A.card = k₀) :
    ∃ g : Equiv.Perm (Fin n), g ≠ 1 ∧ H.mem g ∧ ∀ u, u ∉ A → g u = u := by
  have hcard : Fintype.card (Equiv.Perm {u : Fin n // u ∈ A}) = Nat.factorial k₀ := by
    rw [Fintype.card_perm, Fintype.card_coe, hA]
  have hlt : s < Fintype.card (Equiv.Perm {u : Fin n // u ∈ A}) := by
    rw [hcard]; exact hs
  obtain ⟨α₁, α₂, hne, hmem⟩ :=
    H.exists_coset_collision hlt (fun α : Equiv.Perm {u : Fin n // u ∈ A} =>
      Equiv.Perm.ofSubtype α)
  refine ⟨(Equiv.Perm.ofSubtype α₁)⁻¹ * Equiv.Perm.ofSubtype α₂, ?_, hmem, ?_⟩
  · intro hEq
    have hinj := Equiv.Perm.ofSubtype_injective (p := fun u : Fin n => u ∈ A)
    have hmul := congrArg (fun σ => Equiv.Perm.ofSubtype α₁ * σ) hEq
    simp only [mul_one, mul_inv_cancel_left] at hmul
    exact hne (hinj hmul.symm)
  · intro u hu
    rw [ ← map_inv, ← map_mul]
    exact Equiv.Perm.ofSubtype_apply_of_not_mem (α₁⁻¹ * α₂) hu

/-- **Bochert's `3`-cycle extraction on subsets:**
If `1 ≤ k₀`, `s < k₀!`, and `W ⊆ Fin n` satisfies `2 * k₀ ≤ W.card`, then `W` contains two
distinct elements `x ≠ y` with `H.relH x y`. -/
lemma exists_relH_pair_in_subset {n s k₀ : ℕ}
    (H : BoundedIndexPermGroup n s) (_hk₀ : 1 ≤ k₀) (hs : s < Nat.factorial k₀)
    {W : Finset (Fin n)} (hW : 2 * k₀ ≤ W.card) :
    ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ H.relH x y := by
  classical
  let IsTrivialOn : Finset (Fin n) → Prop := fun T =>
    ∀ g : Equiv.Perm (Fin n), H.mem g → (∀ u, u ∉ T → g u = u) → g = 1
  let validT : Finset (Finset (Fin n)) := W.powerset.filter IsTrivialOn
  have hemp : (∅ : Finset (Fin n)) ∈ validT := by
    refine Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset W, ?_⟩
    intro g _ hfix
    exact Equiv.ext fun u => hfix u (Finset.notMem_empty u)
  obtain ⟨T, hT_mem, hT_max⟩ := Finset.exists_max_image validT Finset.card ⟨∅, hemp⟩
  have hTW : T ⊆ W := Finset.mem_powerset.mp (Finset.mem_filter.mp hT_mem).1
  have hT_triv : IsTrivialOn T := (Finset.mem_filter.mp hT_mem).2
  have hT_lt : T.card < k₀ := by
    by_contra hge
    have hkT : k₀ ≤ T.card := Nat.le_of_not_lt hge
    obtain ⟨A, hAT, hAcard⟩ := Finset.exists_subset_card_eq hkT
    obtain ⟨g, hg_ne, hg_mem, hg_supp⟩ := H.exists_nontrivial_perm_on_finset hs hAcard
    exact hg_ne (hT_triv g hg_mem fun u hu => hg_supp u fun huA => hu (hAT huA))
  have hWT_card : k₀ ≤ (W \ T).card := by
    rw [Finset.card_sdiff_of_subset hTW]
    omega
  obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hWT_card
  have hdisj : Disjoint T B := by
    rw [Finset.disjoint_left]
    intro u huT huB
    exact (Finset.mem_sdiff.mp (hB_sub huB)).2 huT
  obtain ⟨g, hg_ne, hg_mem, hg_supp⟩ := H.exists_nontrivial_perm_on_finset hs hB_card
  have hex_x : ∃ x : Fin n, g x ≠ x := by
    by_contra hall
    apply hg_ne
    refine Equiv.ext fun u => ?_
    by_contra hne
    exact hall ⟨u, hne⟩
  rcases hex_x with ⟨x, hgx⟩
  have hxB : x ∈ B := by
    by_contra hxnotB
    exact hgx (hg_supp x hxnotB)
  have hxW : x ∈ W := (Finset.mem_sdiff.mp (hB_sub hxB)).1
  have hxnotT : x ∉ T := (Finset.mem_sdiff.mp (hB_sub hxB)).2
  have hins_sub : insert x T ⊆ W := Finset.insert_subset_iff.mpr ⟨hxW, hTW⟩
  have hins_not_triv : ¬ IsTrivialOn (insert x T) := by
    intro htriv
    have hmem_ins : insert x T ∈ validT :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hins_sub, htriv⟩
    have hle := hT_max (insert x T) hmem_ins
    rw [Finset.card_insert_of_notMem hxnotT] at hle
    omega
  have hex_h : ∃ h : Equiv.Perm (Fin n),
      H.mem h ∧ (∀ u, u ∉ insert x T → h u = u) ∧ h ≠ 1 := by
    by_contra hno
    apply hins_not_triv
    intro h hh_mem hh_supp
    by_contra hh_ne
    exact hno ⟨h, hh_mem, hh_supp, hh_ne⟩
  rcases hex_h with ⟨h, hh_mem, hh_supp, hh_ne⟩
  have hhx : h x ≠ x := by
    intro hhx_eq
    apply hh_ne
    refine hT_triv h hh_mem fun u huT => ?_
    by_cases hux : u = x
    · subst u; exact hhx_eq
    · have hu_not : u ∉ insert x T := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hux, huT⟩
      exact hh_supp u hu_not
  obtain ⟨hxz, hxy, hzy, hcomm⟩ :=
    bochert_commutator_eq_threeCycle hdisj hxB hg_supp hh_supp hgx hhx
  have hc_mem : H.mem (threeCycle x (h x) (g x)) := by
    rw [← hcomm]
    exact H.mul_mem (H.conj_mem hh_mem hg_mem) (H.inv_mem hg_mem)
  have hc_inv : H.mem (threeCycle x (g x) (h x)) := by
    have hi := H.inv_mem hc_mem
    rw [threeCycle_inv hxz hxy hzy] at hi
    exact hi
  have hyB : g x ∈ B := (mem_of_fix_compl hg_supp).2.1 x hxB
  have hyW : g x ∈ W := (Finset.mem_sdiff.mp (hB_sub hyB)).1
  exact ⟨x, hxW, g x, hyW, hxy, Or.inr ⟨h x, hxy, hxz, Ne.symm hzy, hc_inv⟩⟩

/-! ## 4. Prefix disjoint-block swaps and bootstrap to support size `< p` -/

private def prefixBlockPerm {n p m : ℕ}
    (b : Fin p → Fin n) (A : Fin p → Fin m → Fin n) (v : Fin p → Fin m) :
    ∀ k : ℕ, k ≤ p → Equiv.Perm (Fin n)
  | 0, _ => 1
  | k + 1, hk =>
      Equiv.swap (b ⟨k, hk⟩) (A ⟨k, hk⟩ (v ⟨k, hk⟩)) *
        prefixBlockPerm b A v k (Nat.le_of_succ_le hk)

private lemma prefixBlockPerm_apply_b {n p m : ℕ}
    (b : Fin p → Fin n) (A : Fin p → Fin m → Fin n) (v : Fin p → Fin m)
    (hb_inj : Function.Injective b)
    (hA_inj : ∀ i₁ j₁ i₂ j₂, A i₁ j₁ = A i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂)
    (hbA_ne : ∀ i₁ i₂ j₂, b i₁ ≠ A i₂ j₂)
    (i : Fin p) :
    ∀ (k : ℕ) (hk : k ≤ p),
      prefixBlockPerm b A v k hk (b i) = if i.1 < k then A i (v i) else b i
  | 0, _ => by simp [prefixBlockPerm]
  | k + 1, hk => by
    simp only [prefixBlockPerm, Equiv.Perm.mul_apply]
    rw [prefixBlockPerm_apply_b b A v hb_inj hA_inj hbA_ne i k (Nat.le_of_succ_le hk)]
    by_cases hik : i.1 < k
    · have hik1 : i.1 < k + 1 := Nat.lt_succ_of_lt hik
      have hine : i ≠ ⟨k, hk⟩ := fun h => by subst h; exact Nat.lt_irrefl _ hik
      simp only [hik, hik1, ↓reduceIte]
      have hne1 : A i (v i) ≠ b ⟨k, hk⟩ := Ne.symm (hbA_ne _ _ _)
      have hne2 : A i (v i) ≠ A ⟨k, hk⟩ (v ⟨k, hk⟩) :=
        fun h => hine (hA_inj _ _ _ _ h).1
      exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
    · by_cases hieq : i.1 = k
      · have hi_eq : i = ⟨k, hk⟩ := Fin.ext hieq
        rw [hi_eq]
        simp
      · have hik1 : ¬ i.1 < k + 1 := by omega
        have hine : b i ≠ b ⟨k, hk⟩ := fun h => hieq (congrArg Fin.val (hb_inj h))
        have hAne : b i ≠ A ⟨k, hk⟩ (v ⟨k, hk⟩) := hbA_ne _ _ _
        simp only [hik, hik1, ↓reduceIte]
        exact Equiv.swap_apply_of_ne_of_ne hine hAne

private lemma prefixBlockPerm_apply_A {n p m : ℕ}
    (b : Fin p → Fin n) (A : Fin p → Fin m → Fin n) (v : Fin p → Fin m)
    (hb_inj : Function.Injective b)
    (hA_inj : ∀ i₁ j₁ i₂ j₂, A i₁ j₁ = A i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂)
    (hbA_ne : ∀ i₁ i₂ j₂, b i₁ ≠ A i₂ j₂)
    (i : Fin p) (j : Fin m) :
    ∀ (k : ℕ) (hk : k ≤ p),
      prefixBlockPerm b A v k hk (A i j) =
        if i.1 < k ∧ j = v i then b i else A i j
  | 0, _ => by simp [prefixBlockPerm]
  | k + 1, hk => by
    simp only [prefixBlockPerm, Equiv.Perm.mul_apply]
    rw [prefixBlockPerm_apply_A b A v hb_inj hA_inj hbA_ne i j k (Nat.le_of_succ_le hk)]
    by_cases hik : i.1 < k
    · have hik1 : i.1 < k + 1 := Nat.lt_succ_of_lt hik
      have hine : i ≠ ⟨k, hk⟩ := fun h => by subst h; exact Nat.lt_irrefl _ hik
      by_cases hj : j = v i
      · simp only [hik, hik1, hj, and_self, ↓reduceIte]
        have hne1 : b i ≠ b ⟨k, hk⟩ := fun h => hine (hb_inj h)
        exact Equiv.swap_apply_of_ne_of_ne hne1 (hbA_ne _ _ _)
      · simp only [hik, hik1, hj, and_false, ↓reduceIte]
        exact Equiv.swap_apply_of_ne_of_ne (Ne.symm (hbA_ne _ _ _))
          (fun h => hine (hA_inj _ _ _ _ h).1)
    · by_cases hieq : i.1 = k
      · have hi_eq : i = ⟨k, hk⟩ := Fin.ext hieq
        by_cases hj : j = v i
        · rw [hj, hi_eq]
          simp
        · have hj' : j ≠ v ⟨k, hk⟩ := by rwa [← hi_eq]
          rw [hi_eq]
          simp only [Nat.lt_irrefl, Nat.lt_succ_self, hj', false_and, true_and, ↓reduceIte]
          exact Equiv.swap_apply_of_ne_of_ne (Ne.symm (hbA_ne _ _ _))
            (fun h => hj' (hA_inj _ _ _ _ h).2)
      · have hik1 : ¬ i.1 < k + 1 := by omega
        simp only [hik, hik1, false_and, ↓reduceIte]
        exact Equiv.swap_apply_of_ne_of_ne (Ne.symm (hbA_ne _ _ _))
          (fun h => hieq (congrArg Fin.val (hA_inj _ _ _ _ h).1))

private lemma prefixBlockPerm_apply_other {n p m : ℕ}
    (b : Fin p → Fin n) (A : Fin p → Fin m → Fin n) (v : Fin p → Fin m)
    {z : Fin n} (hzb : ∀ i, z ≠ b i) (hzA : ∀ i j, z ≠ A i j) :
    ∀ (k : ℕ) (hk : k ≤ p), prefixBlockPerm b A v k hk z = z
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [prefixBlockPerm, Equiv.Perm.mul_apply]
    rw [prefixBlockPerm_apply_other b A v hzb hzA k (Nat.le_of_succ_le hk)]
    exact Equiv.swap_apply_of_ne_of_ne (hzb _) (hzA _ _)

/-- **Elementary Support Extraction Theorem:**
If `1 ≤ p`, `1 ≤ k₀`, `1 ≤ m`, `4 * k₀ ≤ n`, `4 * k₀ * (p * m + 2) ≤ n`, and
`s < min (k₀!) (m^p)`, then there exists a support `S ⊆ Fin n` of size `S.card < p` such that
`H` contains every `3`-cycle `threeCycle x y z` of distinct elements `x, y, z ∉ S`. -/
theorem exists_support_lt_of_bounded_index {n s p k₀ m : ℕ}
    (H : BoundedIndexPermGroup n s)
    (_hp : 1 ≤ p) (hk₀ : 1 ≤ k₀) (hm : 1 ≤ m)
    (_hBochert : 4 * k₀ ≤ n)
    (hBoot : 4 * k₀ * (p * m + 2) ≤ n)
    (hs : s < min (Nat.factorial k₀) (m ^ p)) :
    ∃ S : Finset (Fin n),
      S.card < p ∧
      ∀ {x y z : Fin n}, x ∉ S → y ∉ S → z ∉ S →
        x ≠ y → x ≠ z → y ≠ z → H.mem (threeCycle x y z) := by
  classical
  have hs_fact : s < Nat.factorial k₀ := lt_of_lt_of_le hs (Nat.min_le_left _ _)
  have hs_pow : s < m ^ p := lt_of_lt_of_le hs (Nat.min_le_right _ _)
  -- Step 1: Canonical representative `rep x` of each `relH`-equivalence class.
  let cls : Fin n → Finset (Fin n) := fun x => Finset.univ.filter (fun y => H.relH x y)
  have hcls_nonempty : ∀ x : Fin n, (cls x).Nonempty := fun x =>
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, H.relH_refl x⟩⟩
  have hcls_eq : ∀ {x y : Fin n}, H.relH x y → cls x = cls y := by
    intro x y hxy
    ext u
    simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hxu => H.relH_trans (H.relH_symm hxy) hxu,
           fun hyu => H.relH_trans hxy hyu⟩
  let rep : Fin n → Fin n := fun x => (cls x).min' (hcls_nonempty x)
  have hrep_rel : ∀ x : Fin n, H.relH x (rep x) := fun x =>
    (Finset.mem_filter.mp ((cls x).min'_mem (hcls_nonempty x))).2
  have hrep_eq_iff : ∀ x y : Fin n, rep x = rep y ↔ H.relH x y := by
    intro x y
    constructor
    · intro hEq
      have h1 := hrep_rel x
      rw [hEq] at h1
      exact H.relH_trans h1 (H.relH_symm (hrep_rel y))
    · intro hxy
      dsimp only [rep]
      simp_rw [hcls_eq hxy]
  let R : Finset (Fin n) := Finset.univ.image rep
  have hrep_idem : ∀ r ∈ R, rep r = r := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨x, _, rfl⟩
    exact (hrep_eq_iff (rep x) x).mpr (H.relH_symm (hrep_rel x))
  have hR_lt : R.card < 2 * k₀ := by
    by_contra hge
    have hR_ge : 2 * k₀ ≤ R.card := Nat.le_of_not_lt hge
    obtain ⟨x, hxR, y, hyR, hxy_ne, hxy_rel⟩ :=
      H.exists_relH_pair_in_subset hk₀ hs_fact hR_ge
    have hxeq := (hrep_eq_iff x y).mpr hxy_rel
    rw [hrep_idem x hxR, hrep_idem y hyR] at hxeq
    exact hxy_ne hxeq
  -- Step 2: Partition `Fin n` by `rep` to find a class `C₁` of size `≥ p * m + 1`.
  have hpart : n = ∑ r ∈ R, (Finset.univ.filter (fun x : Fin n => rep x = r)).card := by
    calc n = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
      _ = ∑ r ∈ R, (Finset.univ.filter (fun x : Fin n => rep x = r)).card :=
          Finset.card_eq_sum_card_image rep Finset.univ
  have hex_big : ∃ r₀ ∈ R,
      p * m + 1 ≤ (Finset.univ.filter (fun x : Fin n => rep x = r₀)).card := by
    by_contra hno
    have hle : ∀ r ∈ R, (Finset.univ.filter (fun x : Fin n => rep x = r)).card ≤ p * m := by
      intro r hr
      by_contra hgt
      exact hno ⟨r, hr, by omega⟩
    have hsum_le :
        (∑ r ∈ R, (Finset.univ.filter (fun x : Fin n => rep x = r)).card) ≤
          R.card * (p * m) := by
      calc (∑ r ∈ R, (Finset.univ.filter (fun x : Fin n => rep x = r)).card)
          ≤ ∑ _r ∈ R, (p * m) := Finset.sum_le_sum hle
        _ = R.card * (p * m) := by simp
    rw [← hpart] at hsum_le
    have hbound : R.card * (p * m) < 4 * k₀ * (p * m + 2) := by
      have h1 : R.card < 4 * k₀ := by omega
      have h2 : p * m < p * m + 2 := by omega
      exact Nat.mul_lt_mul_of_lt_of_le h1 (le_of_lt h2) (by omega)
    omega
  rcases hex_big with ⟨r₀, hr₀R, hC₁_card⟩
  let C₁ : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => rep x = r₀)
  have hC₁_rel : ∀ {x : Fin n}, x ∈ C₁ ↔ H.relH r₀ x := by
    intro x
    simp only [C₁, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      have hrr : rep r₀ = rep x := by rw [hrep_idem r₀ hr₀R, hx]
      exact (hrep_eq_iff r₀ x).mp hrr
    · intro hrx
      have hrr : rep r₀ = rep x := (hrep_eq_iff r₀ x).mpr hrx
      rw [hrep_idem r₀ hr₀R] at hrr
      exact hrr.symm
  let S : Finset (Fin n) := Finset.univ \ C₁
  -- Step 3: Prove `S.card < p` via `p`-block disjoint swaps.
  have hS_lt : S.card < p := by
    by_contra hS_ge_not
    have hS_ge : p ≤ S.card := Nat.le_of_not_lt hS_ge_not
    obtain ⟨Bset, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hS_ge
    obtain ⟨Aset, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hC₁_card
    let eB : Fin p ≃ {u : Fin n // u ∈ Bset} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB_card])).symm
    let eA : Fin (p * m + 1) ≃ {u : Fin n // u ∈ Aset} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA_card])).symm
    let b : Fin p → Fin n := fun i => (eB i).1
    let A : Fin p → Fin m → Fin n := fun i j =>
      (eA ⟨i.1 * m + j.1, by
        have hi : i.1 + 1 ≤ p := i.2
        have hj : j.1 < m := j.2
        calc i.1 * m + j.1 < i.1 * m + m := Nat.add_lt_add_left hj _
          _ = (i.1 + 1) * m := (Nat.succ_mul i.1 m).symm
          _ ≤ p * m := Nat.mul_le_mul_right m hi
          _ < p * m + 1 := Nat.lt_succ_self _⟩).1
    let z : Fin n := (eA ⟨p * m, Nat.lt_succ_self _⟩).1
    have hb_inj : Function.Injective b := fun i₁ i₂ h => eB.injective (Subtype.ext h)
    have hA_inj : ∀ i₁ j₁ i₂ j₂, A i₁ j₁ = A i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂ := by
      intro i₁ j₁ i₂ j₂ h
      have hidx := congrArg Fin.val (eA.injective (Subtype.ext h))
      dsimp only at hidx
      have hi_eq : i₁.1 = i₂.1 := by
        have h1 := j₁.2
        have h2 := j₂.2
        have hdiv1 : (i₁.1 * m + j₁.1) / m = i₁.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h1, add_zero]
        have hdiv2 : (i₂.1 * m + j₂.1) / m = i₂.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h2, add_zero]
        rw [← hdiv1, hidx, hdiv2]
      have hj_eq : j₁.1 = j₂.1 := by rw [hi_eq] at hidx; omega
      exact ⟨Fin.ext hi_eq, Fin.ext hj_eq⟩
    have hb_in_S : ∀ i, b i ∈ S := fun i => hB_sub (eB i).2
    have hA_in_C₁ : ∀ i j, A i j ∈ C₁ := fun i j => hA_sub (eA _).2
    have hz_in_C₁ : z ∈ C₁ := hA_sub (eA _).2
    have hbA_ne : ∀ i₁ i₂ j₂, b i₁ ≠ A i₂ j₂ := by
      intro i₁ i₂ j₂ hEq
      have hnot : b i₁ ∉ C₁ := (Finset.mem_sdiff.mp (hb_in_S i₁)).2
      exact hnot (hEq ▸ hA_in_C₁ i₂ j₂)
    have hzb_ne : ∀ i, z ≠ b i := by
      intro i hEq
      have hnot : b i ∉ C₁ := (Finset.mem_sdiff.mp (hb_in_S i)).2
      exact hnot (hEq ▸ hz_in_C₁)
    have hzA_ne : ∀ i j, z ≠ A i j := by
      intro i j hEq
      have hidx := congrArg Fin.val (eA.injective (Subtype.ext hEq))
      dsimp only at hidx
      have hi : i.1 + 1 ≤ p := i.2
      have hj : j.1 < m := j.2
      have hlt : i.1 * m + j.1 < p * m := by
        calc i.1 * m + j.1 < i.1 * m + m := Nat.add_lt_add_left hj _
          _ = (i.1 + 1) * m := (Nat.succ_mul i.1 m).symm
          _ ≤ p * m := Nat.mul_le_mul_right m hi
      omega
    let τ : (Fin p → Fin m) → Equiv.Perm (Fin n) :=
      fun v => prefixBlockPerm b A v p (le_refl p)
    have hcard_pi : Fintype.card (Fin p → Fin m) = m ^ p := by
      simp
    have hlt_pi : s < Fintype.card (Fin p → Fin m) := by rw [hcard_pi]; exact hs_pow
    obtain ⟨v₁, v₂, hv_ne, hg_mem⟩ := H.exists_coset_collision hlt_pi τ
    have hex_i₀ : ∃ i₀ : Fin p, v₁ i₀ ≠ v₂ i₀ := by
      by_contra hall
      apply hv_ne
      refine funext fun i => ?_
      by_contra hne
      exact hall ⟨i, hne⟩
    rcases hex_i₀ with ⟨i₀, hvi₀⟩
    let x₀ := A i₀ (v₁ i₀)
    let y₀ := A i₀ (v₂ i₀)
    have hx₀y₀ : x₀ ≠ y₀ := fun h => hvi₀ (hA_inj _ _ _ _ h).2
    have hx₀z : x₀ ≠ z := Ne.symm (hzA_ne _ _)
    have hy₀z : y₀ ≠ z := Ne.symm (hzA_ne _ _)
    have htc_mem : H.mem (threeCycle x₀ y₀ z) :=
      H.mem_threeCycle_of_relH hx₀y₀ hx₀z hy₀z
        (H.relH_trans (H.relH_symm (hC₁_rel.mp (hA_in_C₁ i₀ (v₁ i₀))))
          (hC₁_rel.mp (hA_in_C₁ i₀ (v₂ i₀))))
        (H.relH_trans (H.relH_symm (hC₁_rel.mp (hA_in_C₁ i₀ (v₂ i₀))))
          (hC₁_rel.mp hz_in_C₁))
    let g := (τ v₁)⁻¹ * τ v₂
    have hτ2_x₀ : τ v₂ x₀ = x₀ := by
      dsimp only [τ, x₀]
      rw [prefixBlockPerm_apply_A b A v₂ hb_inj hA_inj hbA_ne]
      simp [hvi₀]
    have hτ1_inv_x₀ : (τ v₁)⁻¹ x₀ = b i₀ := by
      rw [Equiv.Perm.inv_eq_iff_eq]
      dsimp only [τ, x₀]
      rw [prefixBlockPerm_apply_b b A v₁ hb_inj hA_inj hbA_ne]
      simp [i₀.2]
    have hgx₀ : g x₀ = b i₀ := by
      change (τ v₁)⁻¹ (τ v₂ x₀) = b i₀
      rw [hτ2_x₀, hτ1_inv_x₀]
    have hτ2_y₀ : τ v₂ y₀ = b i₀ := by
      dsimp only [τ, y₀]
      rw [prefixBlockPerm_apply_A b A v₂ hb_inj hA_inj hbA_ne]
      simp [i₀.2]
    have hτ1_inv_bi₀ : (τ v₁)⁻¹ (b i₀) = x₀ := by
      rw [Equiv.Perm.inv_eq_iff_eq]
      dsimp only [τ, x₀]
      rw [prefixBlockPerm_apply_A b A v₁ hb_inj hA_inj hbA_ne]
      simp [i₀.2]
    have hgy₀ : g y₀ = x₀ := by
      change (τ v₁)⁻¹ (τ v₂ y₀) = x₀
      rw [hτ2_y₀, hτ1_inv_bi₀]
    have hτ2_z : τ v₂ z = z :=
      prefixBlockPerm_apply_other b A v₂ hzb_ne hzA_ne p (le_refl p)
    have hτ1_inv_z : (τ v₁)⁻¹ z = z := by
      rw [Equiv.Perm.inv_eq_iff_eq]
      exact (prefixBlockPerm_apply_other b A v₁ hzb_ne hzA_ne p (le_refl p)).symm
    have hgz : g z = z := by
      change (τ v₁)⁻¹ (τ v₂ z) = z
      rw [hτ2_z, hτ1_inv_z]
    have hconj_mem : H.mem (threeCycle (b i₀) x₀ z) := by
      have hc := H.conj_mem hg_mem htc_mem
      rw [conj_threeCycle, hgx₀, hgy₀, hgz] at hc
      exact hc
    have hrel_b_x₀ : H.relH (b i₀) x₀ :=
      Or.inr ⟨z, hbA_ne _ _ _, Ne.symm (hzb_ne _), hx₀z, hconj_mem⟩
    have hrel_r₀_b : H.relH r₀ (b i₀) :=
      H.relH_trans (hC₁_rel.mp (hA_in_C₁ i₀ (v₁ i₀))) (H.relH_symm hrel_b_x₀)
    have hb_in_C₁ : b i₀ ∈ C₁ := hC₁_rel.mpr hrel_r₀_b
    exact (Finset.mem_sdiff.mp (hb_in_S i₀)).2 hb_in_C₁
  refine ⟨S, hS_lt, ?_⟩
  intro x y z hxS hyS hzS hxy hxz hyz
  have hxC : x ∈ C₁ := by
    by_contra hnot; exact hxS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩)
  have hyC : y ∈ C₁ := by
    by_contra hnot; exact hyS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hnot⟩)
  have hzC : z ∈ C₁ := by
    by_contra hnot; exact hzS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hnot⟩)
  exact H.mem_threeCycle_of_relH hxy hxz hyz
    (H.relH_trans (H.relH_symm (hC₁_rel.mp hxC)) (hC₁_rel.mp hyC))
    (H.relH_trans (H.relH_symm (hC₁_rel.mp hyC)) (hC₁_rel.mp hzC))

end BoundedIndexPermGroup

/-! ## 5. `3`-cycle transitivity on injective tuples and uniform-fiber aggregation -/

/-- Injective `k`-tuples of elements drawn from `U ⊆ Fin n`. -/
abbrev InjTuple {n : ℕ} (U : Finset (Fin n)) (k : ℕ) : Type :=
  { f : Fin k → Fin n // (∀ i : Fin k, f i ∈ U) ∧ Function.Injective f }

/-- Any permutation predicate `P` closed under `1` and `*` and containing all `3`-cycles of
distinct elements of `U` acts transitively on `InjTuple U k` whenever `k + 2 ≤ U.card`, via
permutations fixing `Uᶜ` pointwise. -/
lemma exists_perm_eq_on_injTuple {n : ℕ} {U : Finset (Fin n)}
    {P : Equiv.Perm (Fin n) → Prop}
    (h1 : P 1)
    (hmul : ∀ {a b}, P a → P b → P (a * b))
    (h3 : ∀ {x y z : Fin n}, x ∈ U → y ∈ U → z ∈ U →
      x ≠ y → x ≠ z → y ≠ z → P (threeCycle x y z)) :
    ∀ {k : ℕ}, k + 2 ≤ U.card →
      ∀ (f₁ f₂ : Fin k → Fin n),
        (∀ i, f₁ i ∈ U) → Function.Injective f₁ →
        (∀ i, f₂ i ∈ U) → Function.Injective f₂ →
        ∃ τ : Equiv.Perm (Fin n),
          P τ ∧ (∀ u, u ∉ U → τ u = u) ∧ (∀ i : Fin k, τ (f₁ i) = f₂ i)
  | 0, _, _, _, _, _, _, _ =>
      ⟨1, h1, fun _ _ => rfl, fun i => Fin.elim0 i⟩
  | k + 1, hk, f₁, f₂, hf₁U, hf₁_inj, hf₂U, hf₂_inj => by
      classical
      let f₁' : Fin k → Fin n := fun i => f₁ i.castSucc
      let f₂' : Fin k → Fin n := fun i => f₂ i.castSucc
      obtain ⟨τ₀, hP₀, hfix₀, heq₀⟩ :=
        exists_perm_eq_on_injTuple h1 hmul h3 (k := k) (by omega) f₁' f₂'
          (fun i => hf₁U i.castSucc)
          (fun _ _ h => Fin.castSucc_inj.mp (hf₁_inj h))
          (fun i => hf₂U i.castSucc)
          (fun _ _ h => Fin.castSucc_inj.mp (hf₂_inj h))
      let x : Fin n := τ₀ (f₁ (Fin.last k))
      let y : Fin n := f₂ (Fin.last k)
      by_cases hxy : x = y
      · refine ⟨τ₀, hP₀, hfix₀, fun i => ?_⟩
        rcases Fin.lastCases (motive := fun i => τ₀ (f₁ i) = f₂ i) hxy heq₀ i with h
        exact h
      · have hxU : x ∈ U := (mem_of_fix_compl hfix₀).2.1 _ (hf₁U (Fin.last k))
        have hyU : y ∈ U := hf₂U (Fin.last k)
        let img : Finset (Fin n) := Finset.univ.image f₂'
        have himg_sub : img ⊆ U := by
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
          exact hf₂U i.castSucc
        have himg_card : img.card ≤ k :=
          le_trans Finset.card_image_le (by simp)
        have hx_not_img : x ∉ img := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
          rw [← heq₀ i] at hi
          have hidx := hf₁_inj (τ₀.injective hi)
          exact Fin.castSucc_ne_last i hidx
        have hy_not_img : y ∉ img := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
          have hidx := hf₂_inj hi
          exact Fin.castSucc_ne_last i hidx
        let rem : Finset (Fin n) := U \ insert x (insert y img)
        have hforb_card : (insert x (insert y img)).card ≤ k + 2 := by
          calc (insert x (insert y img)).card
              ≤ (insert y img).card + 1 := Finset.card_insert_le x _
            _ ≤ (img.card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le y _) 1
            _ ≤ k + 2 := by omega
        have hrem_pos : 0 < rem.card := by
          have hsub : insert x (insert y img) ⊆ U :=
            Finset.insert_subset_iff.mpr ⟨hxU, Finset.insert_subset_iff.mpr ⟨hyU, himg_sub⟩⟩
          have hsum := Finset.card_sdiff_add_card_eq_card hsub
          dsimp only [rem]
          omega
        obtain ⟨z, hz_rem⟩ := Finset.card_pos.mp hrem_pos
        have hzU : z ∈ U := (Finset.mem_sdiff.mp hz_rem).1
        have hz_not : z ∉ insert x (insert y img) := (Finset.mem_sdiff.mp hz_rem).2
        have hzx : z ≠ x := fun h => hz_not (by simp [h])
        have hzy : z ≠ y := fun h => hz_not (by simp [h])
        have hz_not_img : z ∉ img := fun h => hz_not (by simp [h])
        let γ := threeCycle x y z
        have hPγ : P γ := h3 hxU hyU hzU hxy (Ne.symm hzx) (Ne.symm hzy)
        refine ⟨γ * τ₀, hmul hPγ hP₀, ?_, ?_⟩
        · intro u hu
          simp only [Equiv.Perm.mul_apply, hfix₀ u hu]
          exact threeCycle_apply_of_ne
            (fun h => hu (h ▸ hxU)) (fun h => hu (h ▸ hyU)) (fun h => hu (h ▸ hzU))
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simp only [Equiv.Perm.mul_apply]
            exact threeCycle_apply_first hxy (Ne.symm hzx)
          · intro j
            simp only [Equiv.Perm.mul_apply]
            have hj_eq : τ₀ (f₁ j.castSucc) = f₂ j.castSucc := heq₀ j
            rw [hj_eq]
            have hj_mem : f₂ j.castSucc ∈ img :=
              Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
            exact threeCycle_apply_of_ne
              (fun h => hx_not_img (h ▸ hj_mem))
              (fun h => hy_not_img (h ▸ hj_mem))
              (fun h => hz_not_img (h ▸ hj_mem))

/-- Uniform-fiber counting lemma: if every fiber of `q : A → B` over `S` on `T` has cardinality
`m`, then filtering `S` by `P ∘ q` has cardinality `m` times filtering `T` by `P`. -/
lemma card_filter_uniform_fiber {A B : Type*} [DecidableEq A] [DecidableEq B]
    (S : Finset A) (T : Finset B) (q : A → B) (m : ℕ)
    (hmaps : ∀ a ∈ S, q a ∈ T)
    (hfiber : ∀ b ∈ T, (S.filter (fun a => q a = b)).card = m)
    (P : B → Prop) [DecidablePred P] :
    (S.filter (fun a => P (q a))).card = m * (T.filter P).card := by
  have hpart :
      (S.filter (fun a => P (q a))).card =
        ∑ b ∈ T.filter P, ((S.filter (fun a => P (q a))).filter (fun a => q a = b)).card := by
    refine Finset.card_eq_sum_card_fiberwise (f := q) (s := S.filter (fun a => P (q a)))
      (t := T.filter P) ?_
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨haS, haP⟩
    exact Finset.mem_filter.mpr ⟨hmaps a haS, haP⟩
  have hinner : ∀ b ∈ T.filter P,
      ((S.filter (fun a => P (q a))).filter (fun a => q a = b)).card = m := by
    intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbT, hbP⟩
    have hfeq :
        (S.filter (fun a => P (q a))).filter (fun a => q a = b) =
          S.filter (fun a => q a = b) := by
      ext a
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨haS, _⟩, hqb⟩ => ⟨haS, hqb⟩,
             fun ⟨haS, hqb⟩ => ⟨⟨haS, hqb ▸ hbP⟩, hqb⟩⟩
    rw [hfeq, hfiber b hbT]
  rw [hpart, Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]

/-- If `f₁` on `O₁` and `f₂` on `O₂` attain every value `v` with identical multiplicities, then
they have identical sums and products. -/
lemma sum_and_prod_eq_of_count_eq {α β : Type*} [DecidableEq α] [CommRing β] [DecidableEq β]
    (f₁ f₂ : α → β) :
    ∀ {k : ℕ} (O₁ O₂ : Finset α),
      O₁.card = k →
      (∀ v : β, (O₁.filter (fun u => f₁ u = v)).card = (O₂.filter (fun u => f₂ u = v)).card) →
      (∑ u ∈ O₁, f₁ u) = (∑ u ∈ O₂, f₂ u) ∧
      (∏ u ∈ O₁, f₁ u) = (∏ u ∈ O₂, f₂ u)
  | 0, O₁, O₂, hcard, hcnt => by
      have hO₁ : O₁ = ∅ := Finset.card_eq_zero.mp hcard
      have hO₂ : O₂ = ∅ := by
        by_contra hne
        obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hpos : 0 < (O₂.filter (fun u => f₂ u = f₂ w)).card :=
          Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, rfl⟩⟩
        rw [← hcnt (f₂ w), hO₁] at hpos
        simp at hpos
      subst hO₁; subst hO₂
      simp
  | k + 1, O₁, O₂, hcard, hcnt => by
      obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < O₁.card)
      let v₀ := f₁ u₀
      have hpos₂ : 0 < (O₂.filter (fun u => f₂ u = v₀)).card := by
        rw [← hcnt v₀]
        exact Finset.card_pos.mpr ⟨u₀, Finset.mem_filter.mpr ⟨hu₀, rfl⟩⟩
      obtain ⟨w₀, hw₀_filt⟩ := Finset.card_pos.mp hpos₂
      rcases Finset.mem_filter.mp hw₀_filt with ⟨hw₀, hfw₀⟩
      let O₁' := O₁.erase u₀
      let O₂' := O₂.erase w₀
      have hcard' : O₁'.card = k := by
        rw [Finset.card_erase_of_mem hu₀, hcard]
        rfl
      have hcnt' : ∀ v : β,
          (O₁'.filter (fun u => f₁ u = v)).card = (O₂'.filter (fun u => f₂ u = v)).card := by
        intro v
        by_cases hv : v = v₀
        · subst v
          have h1 : O₁.filter (fun u => f₁ u = v₀) =
              insert u₀ (O₁'.filter (fun u => f₁ u = v₀)) := by
            ext u
            simp only [O₁', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
            constructor
            · intro ⟨hu, hfu⟩
              by_cases huu : u = u₀
              · exact Or.inl huu
              · exact Or.inr ⟨⟨huu, hu⟩, hfu⟩
            · rintro (rfl | ⟨⟨_, hu⟩, hfu⟩)
              · exact ⟨hu₀, rfl⟩
              · exact ⟨hu, hfu⟩
          have h2 : O₂.filter (fun u => f₂ u = v₀) =
              insert w₀ (O₂'.filter (fun u => f₂ u = v₀)) := by
            ext u
            simp only [O₂', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
            constructor
            · intro ⟨hu, hfu⟩
              by_cases huw : u = w₀
              · exact Or.inl huw
              · exact Or.inr ⟨⟨huw, hu⟩, hfu⟩
            · rintro (rfl | ⟨⟨_, hu⟩, hfu⟩)
              · exact ⟨hw₀, hfw₀⟩
              · exact ⟨hu, hfu⟩
          have hnot1 : u₀ ∉ O₁'.filter (fun u => f₁ u = v₀) := by simp [O₁']
          have hnot2 : w₀ ∉ O₂'.filter (fun u => f₂ u = v₀) := by simp [O₂']
          have hc := hcnt v₀
          rw [h1, h2, Finset.card_insert_of_notMem hnot1,
              Finset.card_insert_of_notMem hnot2] at hc
          omega
        · have h1 : O₁'.filter (fun u => f₁ u = v) = O₁.filter (fun u => f₁ u = v) := by
            ext u
            simp only [O₁', Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, hu⟩, hfu⟩ => ⟨hu, hfu⟩,
                   fun ⟨hu, hfu⟩ => ⟨⟨fun hEq => hv (by rw [← hfu, hEq]), hu⟩, hfu⟩⟩
          have h2 : O₂'.filter (fun u => f₂ u = v) = O₂.filter (fun u => f₂ u = v) := by
            ext u
            simp only [O₂', Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, hu⟩, hfu⟩ => ⟨hu, hfu⟩,
                   fun ⟨hu, hfu⟩ => ⟨⟨fun hEq => hv (by rw [← hfu, hEq, hfw₀]), hu⟩, hfu⟩⟩
          rw [h1, h2, hcnt v]
      obtain ⟨hsum, hprod⟩ := sum_and_prod_eq_of_count_eq f₁ f₂ O₁' O₂' hcard' hcnt'
      constructor
      · rw [← Finset.add_sum_erase O₁ f₁ hu₀, ← Finset.add_sum_erase O₂ f₂ hw₀,
            hfw₀, hsum]
      · rw [← Finset.mul_prod_erase O₁ f₁ hu₀, ← Finset.mul_prod_erase O₂ f₂ hw₀,
            hfw₀, hprod]

end TruthMines.BoundedDepthSymmetricIPS
