import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TruthMines.StarTokenGraphDomination.Basic

/-!
# Typed Zero-Sum Hypergraph Templates and Improved Domination Bounds for `F_5(S_n)`, `F_6(S_n)`, `F_7(S_n)`

For `k ≥ 5`, closing the gap between the asymptotic lower and upper bounds on
`γ(F_k(S_n)) = γ(B(n; k - 1, k))` was posed as an open problem by Kalinowski and
Leck (*Discrete Applied Mathematics* **357**, 2024, Section 4, Problem 1) and
discussed in Section 4.5 and Section 7 of Acosta Troncoso, Hernández-Cruz, and
Trujillo-Negrete (*Token graphs of stars*, `arXiv:2611.11191v1`, 2026). Prior
constructions gave:
* for `k = 5`: `(101 / 128 + o(1)) C(n, 4) ≈ 0.7891 C(n, 4)` (`arXiv:2611.11191v1`,
  Theorem 4.5), `≈ 0.6823 C(n, 4)` (Kalinowski–Leck 2024, Theorem 3), and
  `(5 / 8 + o(1)) C(n, 4) = 0.6250 C(n, 4)` (Fabila-Monroy and Gómez-Galicia,
  `arXiv:2509.16448v1`, Section 3);
* for `k = 6`: `(1001 / 1250 + o(1)) C(n, 5) ≈ 0.7952 C(n, 5)`
  (`arXiv:2611.11191v1`), `(9 / 10 + o(1)) C(n, 5) = 0.9000 C(n, 5)`
  (`arXiv:2509.16448v1`), and `≈ 0.6722 C(n, 5)` (Kalinowski–Leck 2024);
* for `k = 7`: `≈ 0.7991 C(n, 6)` (`arXiv:2611.11191v1`), `≈ 0.6651 C(n, 6)`
  (Kalinowski–Leck 2024), and `(5 / 8 + o(1)) C(n, 6) = 0.6250 C(n, 6)`
  (`arXiv:2509.16448v1`).

This module develops an explicit, Rödl-nibble-free zero-sum hypergraph template
method on `m` parts `Fin m × Fin q` (`q = n / m`). Each template `(t, i₀)` with
`∑ i, t_i = k` and `t_{i₀} = 1` defines a zero-sum `k`-uniform family
`templateSet q t` of exact size `∏_{i ≠ i₀} C(q, t_i)` that covers `(k - 1)`
times as many `(k - 1)`-edges with zero lower-order collision loss for every
`q ≥ 1`. Whenever a finite template list passes the kernel-checked `K_k^{(k-1)}`-freeness
and shadow-disjointness test ` validTemplateSpecs`, we obtain an exact all-`n`
polynomial upper bound on `γ(F_k(S_n))`. Instantiating this engine yields:

* `γ(F_5(S_n)) ≤ (17 / 32 + o(1)) C(n, 4)` (`17 / 32 = 0.53125 < 0.6250`);
* `γ(F_6(S_n)) ≤ (69 / 125 + o(1)) C(n, 5)` (`69 / 125 = 0.55200 < 0.6722`);
* `γ(F_7(S_n)) ≤ (113 / 243 + o(1)) C(n, 6)` (`113 / 243 ≈ 0.46502 < 1 / 2 < 0.6250`).
-/

set_option autoImplicit false

namespace TruthMines.StarTokenGraphDomination

section GridZeroSumTemplates

/-- Fiber of `A ⊆ Fin m × Fin q` over part `i : Fin m`. -/
def partFiber {m q : ℕ} (A : Finset (Fin m × Fin q)) (i : Fin m) : Finset (Fin q) :=
  Finset.univ.filter (fun x => (i, x) ∈ A)

@[simp]
lemma mem_partFiber {m q : ℕ} {A : Finset (Fin m × Fin q)} {i : Fin m} {x : Fin q} :
    x ∈ partFiber A i ↔ (i, x) ∈ A := by
  simp [partFiber]

/-- Occupation vector `( |A ∩ V_0|, …, |A ∩ V_{m-1}| )` of `A ⊆ Fin m × Fin q`. -/
def occVec {m q : ℕ} (A : Finset (Fin m × Fin q)) : Fin m → ℕ :=
  fun i => (partFiber A i).card

/-- occupation list `[ |A ∩ V_0|, …, |A ∩ V_{m-1}| ]` of length `m`. -/
def occList {m q : ℕ} (A : Finset (Fin m × Fin q)) : List ℕ :=
  (List.finRange m).map (occVec A)

/-- Sum of second-coordinate values of `A ⊆ Fin m × Fin q`. -/
def coordSum {m q : ℕ} (A : Finset (Fin m × Fin q)) : ℕ :=
  ∑ p ∈ A, p.2.1

/-- Embedding `b ↦ (a, b)` into a product type. -/
def pairRightEmbedding {α β : Type*} (a : α) : β ↪ α × β where
  toFun b := (a, b)
  inj' _ _ h := (Prod.mk.inj h).2

@[simp]
lemma pairRightEmbedding_apply {α β : Type*} (a : α) (b : β) :
    pairRightEmbedding a b = (a, b) := rfl

lemma card_eq_sum_occVec {m q : ℕ} (A : Finset (Fin m × Fin q)) :
    A.card = ∑ i : Fin m, occVec A i := by
  let partSlice : Fin m → Finset (Fin m × Fin q) :=
    fun i => (partFiber A i).map (pairRightEmbedding i)
  have hdisj : ∀ i₁ ∈ (Finset.univ : Finset (Fin m)),
      ∀ i₂ ∈ (Finset.univ : Finset (Fin m)), i₁ ≠ i₂ →
      Disjoint (partSlice i₁) (partSlice i₂) := by
    intro i₁ _ i₂ _ hne
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_map.mp hp1 with ⟨x₁, -, rfl⟩
    rcases Finset.mem_map.mp hp2 with ⟨x₂, -, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm
  have hEq : Finset.univ.biUnion partSlice = A := by
    ext ⟨i, x⟩
    simp [partSlice]
  calc A.card
      = (Finset.univ.biUnion partSlice).card := by rw [hEq]
    _ = ∑ i : Fin m, (partSlice i).card := Finset.card_biUnion hdisj
    _ = ∑ i : Fin m, occVec A i := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp [partSlice, occVec]

lemma partFiber_insert_eq {m q : ℕ} (e : Finset (Fin m × Fin q))
    (j : Fin m) (y : Fin q) :
    partFiber (insert (j, y) e) j = insert y (partFiber e j) := by
  ext x
  simp [partFiber]

lemma partFiber_insert_ne {m q : ℕ} (e : Finset (Fin m × Fin q))
    {j i : Fin m} (y : Fin q) (hij : i ≠ j) :
    partFiber (insert (j, y) e) i = partFiber e i := by
  ext x
  simp [partFiber, hij]

lemma partFiber_erase_eq {m q : ℕ} (A : Finset (Fin m × Fin q))
    (j : Fin m) (y : Fin q) :
    partFiber (A.erase (j, y)) j = (partFiber A j).erase y := by
  ext x
  simp only [mem_partFiber, Finset.mem_erase]
  exact ⟨fun ⟨hne, hmem⟩ => ⟨fun hxy => hne (congrArg (Prod.mk j) hxy), hmem⟩,
    fun ⟨hxy, hmem⟩ => ⟨fun h => hxy (Prod.mk.inj h).2, hmem⟩⟩

lemma partFiber_erase_ne {m q : ℕ} (A : Finset (Fin m × Fin q))
    {j i : Fin m} (y : Fin q) (hij : i ≠ j) :
    partFiber (A.erase (j, y)) i = partFiber A i := by
  ext x
  simp [partFiber, hij]

lemma occVec_insert_of_notMem {m q : ℕ} {e : Finset (Fin m × Fin q)}
    {j : Fin m} {y : Fin q} (hnot : (j, y) ∉ e) :
    occVec (insert (j, y) e) = Function.update (occVec e) j (occVec e j + 1) := by
  ext i
  by_cases hij : i = j
  · subst hij
    rw [Function.update_self]
    dsimp [occVec]
    rw [partFiber_insert_eq, Finset.card_insert_of_notMem (by simpa using hnot)]
  · rw [Function.update_of_ne hij]
    dsimp [occVec]
    rw [partFiber_insert_ne e y hij]

lemma occVec_erase_of_mem {m q : ℕ} {A : Finset (Fin m × Fin q)}
    {j : Fin m} {y : Fin q} (hmem : (j, y) ∈ A) :
    occVec (A.erase (j, y)) = Function.update (occVec A) j (occVec A j - 1) := by
  ext i
  by_cases hij : i = j
  · subst hij
    rw [Function.update_self]
    dsimp [occVec]
    rw [partFiber_erase_eq, Finset.card_erase_of_mem (by simpa using hmem)]
  · rw [Function.update_of_ne hij]
    dsimp [occVec]
    rw [partFiber_erase_ne A y hij]

/-- Zero-sum `k`-subsets of `Fin m × Fin q` having exact occupation vector `t`. -/
def templateSet {m : ℕ} (q : ℕ) (t : Fin m → ℕ) :
    Finset (Finset (Fin m × Fin q)) :=
  (Finset.univ : Finset (Fin m × Fin q)).powerset.filter
    (fun A => occVec A = t ∧ coordSum A % q = 0)

/-- Unique residue in `Fin q` completing `s` to `0 mod q` (`1 ≤ q`). -/
def complResidue {q : ℕ} (hq : 1 ≤ q) (s : ℕ) : Fin q :=
  ⟨(q - s % q) % q, Nat.mod_lt _ (by omega)⟩

lemma add_complResidue_mod_eq_zero {q : ℕ} (hq : 1 ≤ q) (s : ℕ) :
    ((complResidue hq s).1 + s) % q = 0 := by
  dsimp [complResidue]
  have hlt : s % q < q := Nat.mod_lt s (by omega)
  by_cases h0 : s % q = 0
  · rw [h0, Nat.sub_zero, Nat.mod_self, zero_add, h0]
  · have hlt2 : q - s % q < q := by omega
    rw [Nat.mod_eq_of_lt hlt2, ← Nat.add_mod_mod, Nat.sub_add_cancel (Nat.le_of_lt hlt),
      Nat.mod_self]

lemma complResidue_unique {q : ℕ} (hq : 1 ≤ q) {s : ℕ} (y : Fin q)
    (hy : (y.1 + s) % q = 0) :
    y = complResidue hq s := by
  apply Fin.ext
  dsimp [complResidue]
  have hy_lt : y.1 < q := y.2
  have hs_lt : s % q < q := Nat.mod_lt s (by omega)
  have hmod : (y.1 + s % q) % q = 0 := by rwa [Nat.add_mod_mod]
  by_cases h0 : s % q = 0
  · rw [h0, add_zero, Nat.mod_eq_of_lt hy_lt] at hmod
    rw [h0, Nat.sub_zero, Nat.mod_self, hmod]
  · have hsum_lt : y.1 + s % q < 2 * q := by omega
    have hsum_pos : 0 < y.1 + s % q := by omega
    have hsum_eq : y.1 + s % q = q := by
      rcases Nat.dvd_of_mod_eq_zero hmod with ⟨c, hc⟩
      have hc1 : c = 1 := by nlinarith
      subst hc1; omega
    have hsub_lt : q - s % q < q := by omega
    rw [Nat.mod_eq_of_lt hsub_lt]
    omega

/-- Exact cardinality of `templateSet q t` when `t i₀ = 1` and `1 ≤ q`:
choosing `t_i`-subsets on all parts `i ≠ i₀` uniquely determines the single
vertex in part `i₀` via `coordSum A % q = 0`. -/
theorem card_templateSet {m q : ℕ} (hq : 1 ≤ q) (t : Fin m → ℕ) (i₀ : Fin m)
    (hti₀ : t i₀ = 1) :
    (templateSet q t).card =
      ∏ i ∈ Finset.univ.erase i₀, Nat.choose q (t i) := by
  let S_idx : Fin m → Finset (Finset (Fin q)) :=
    fun i => (Finset.univ : Finset (Fin q)).powersetCard (t i)
  let PiSet := (Finset.univ.erase i₀).pi S_idx
  have hPi_card : PiSet.card = ∏ i ∈ Finset.univ.erase i₀, Nat.choose q (t i) := by
    dsimp [PiSet, S_idx]
    rw [Finset.card_pi]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hPi_card]
  -- Bijection from `templateSet q t` to `PiSet` restricting to `partFiber A` on `i ≠ i₀`
  let toPi : ∀ A ∈ templateSet q t, ∀ i ∈ Finset.univ.erase i₀, Finset (Fin q) :=
    fun A _ i _ => partFiber A i
  have htoPi_mem : ∀ A (hA : A ∈ templateSet q t), toPi A hA ∈ PiSet := by
    intro A hA
    rcases (Finset.mem_filter.mp hA).2 with ⟨hocc, -⟩
    refine Finset.mem_pi.mpr (fun i _ => ?_)
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    exact congrFun hocc i
  -- Build inverse map from `f ∈ PiSet`
  let liftSlice (i : Fin m) (F : Finset (Fin q)) : Finset (Fin m × Fin q) :=
    F.map (pairRightEmbedding i)
  let fromPi (f : ∀ i ∈ Finset.univ.erase i₀, Finset (Fin q)) :
      Finset (Fin m × Fin q) :=
    let base := (Finset.univ.erase i₀).attach.biUnion
      (fun i => liftSlice i.1 (f i.1 i.2))
    insert (i₀, complResidue hq (coordSum base)) base
  refine Finset.card_bij toPi htoPi_mem ?_ ?_
  · -- Injectivity of `toPi`
    intro A₁ hA₁ A₂ hA₂ hEqPi
    rcases (Finset.mem_filter.mp hA₁).2 with ⟨hocc₁, hmod₁⟩
    rcases (Finset.mem_filter.mp hA₂).2 with ⟨hocc₂, hmod₂⟩
    have hfib_ne : ∀ i : Fin m, i ≠ i₀ → partFiber A₁ i = partFiber A₂ i := by
      intro i hi
      have hmem : i ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
      exact congrFun (congrFun hEqPi i) hmem
    -- Both `partFiber A₁ i₀` and `partFiber A₂ i₀` are singletons with equal coordinate mod `q`
    have hc1 : (partFiber A₁ i₀).card = 1 := by rw [← hti₀]; exact congrFun hocc₁ i₀
    have hc2 : (partFiber A₂ i₀).card = 1 := by rw [← hti₀]; exact congrFun hocc₂ i₀
    rcases Finset.card_eq_one.mp hc1 with ⟨y₁, hy₁Eq⟩
    rcases Finset.card_eq_one.mp hc2 with ⟨y₂, hy₂Eq⟩
    have hy₁A : (i₀, y₁) ∈ A₁ := by
      rw [← mem_partFiber, hy₁Eq]; exact Finset.mem_singleton_self y₁
    have hy₂A : (i₀, y₂) ∈ A₂ := by
      rw [← mem_partFiber, hy₂Eq]; exact Finset.mem_singleton_self y₂
    have hA₁_er_eq : A₁.erase (i₀, y₁) = A₂.erase (i₀, y₂) := by
      ext ⟨i, x⟩
      by_cases hi : i = i₀
      · subst hi
        rw [← mem_partFiber, ← mem_partFiber, partFiber_erase_eq, partFiber_erase_eq,
          hy₁Eq, hy₂Eq]
        simp
      · rw [← mem_partFiber, ← mem_partFiber, partFiber_erase_ne _ _ hi,
          partFiber_erase_ne _ _ hi, hfib_ne i hi]
    have hsum1 : (y₁.1 + coordSum (A₁.erase (i₀, y₁))) % q = 0 := by
      have hsplit : coordSum A₁ = y₁.1 + coordSum (A₁.erase (i₀, y₁)) := by
        dsimp [coordSum]
        rw [← Finset.add_sum_erase A₁ (fun p => p.2.1) hy₁A]
      rwa [← hsplit]
    have hsum2 : (y₂.1 + coordSum (A₁.erase (i₀, y₁))) % q = 0 := by
      rw [hA₁_er_eq]
      have hsplit : coordSum A₂ = y₂.1 + coordSum (A₂.erase (i₀, y₂)) := by
        dsimp [coordSum]
        rw [← Finset.add_sum_erase A₂ (fun p => p.2.1) hy₂A]
      rwa [← hsplit]
    have hy_eq : y₁ = y₂ :=
      (complResidue_unique hq y₁ hsum1).trans (complResidue_unique hq y₂ hsum2).symm
    subst hy_eq
    calc A₁ = insert (i₀, y₁) (A₁.erase (i₀, y₁)) := (Finset.insert_erase hy₁A).symm
      _ = insert (i₀, y₁) (A₂.erase (i₀, y₁)) := by rw [hA₁_er_eq]
      _ = A₂ := Finset.insert_erase hy₂A
  · -- Surjectivity of `toPi`
    intro f hf
    let base : Finset (Fin m × Fin q) :=
      (Finset.univ.erase i₀).attach.biUnion (fun i => liftSlice i.1 (f i.1 i.2))
    let y₀ : Fin q := complResidue hq (coordSum base)
    let A : Finset (Fin m × Fin q) := insert (i₀, y₀) base
    have hy₀_not_base : (i₀, y₀) ∉ base := by
      intro hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨⟨i, hi⟩, -, hslice⟩
      rcases Finset.mem_map.mp hslice with ⟨x, -, hEq⟩
      exact (Finset.mem_erase.mp hi).1 (Prod.mk.inj hEq).1
    have hfib_base_ne : ∀ i (hi : i ∈ Finset.univ.erase i₀),
        partFiber base i = f i hi := by
      intro i hi
      ext x
      simp only [mem_partFiber, base, Finset.mem_biUnion, Finset.mem_attach, true_and,
        Subtype.exists, liftSlice, Finset.mem_map, pairRightEmbedding_apply]
      constructor
      · rintro ⟨i', hi', x', hx', hEq⟩
        cases (Prod.mk.inj hEq).1
        cases (Prod.mk.inj hEq).2
        exact hx'
      · intro hx
        exact ⟨i, hi, x, hx, rfl⟩
    have hfib_base_i₀ : partFiber base i₀ = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      rw [mem_partFiber] at hx
      rcases Finset.mem_biUnion.mp hx with ⟨⟨i, hi⟩, -, hslice⟩
      rcases Finset.mem_map.mp hslice with ⟨x', -, hEq⟩
      exact (Finset.mem_erase.mp hi).1 (Prod.mk.inj hEq).1
    have hA_fib_ne : ∀ i (hi : i ∈ Finset.univ.erase i₀),
        partFiber A i = f i hi := by
      intro i hi
      dsimp [A]
      rw [partFiber_insert_ne base y₀ (Finset.mem_erase.mp hi).1]
      exact hfib_base_ne i hi
    have hA_occ : occVec A = t := by
      ext i
      by_cases hi : i = i₀
      · subst hi
        dsimp [occVec, A]
        rw [partFiber_insert_eq, hfib_base_i₀, hti₀]
        rfl
      · have hmem : i ∈ Finset.univ.erase i₀ :=
          Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
        dsimp [occVec]
        rw [hA_fib_ne i hmem]
        exact (Finset.mem_powersetCard.mp (Finset.mem_pi.mp hf i hmem)).2
    have hA_mod : coordSum A % q = 0 := by
      dsimp [A, coordSum]
      rw [Finset.sum_insert hy₀_not_base]
      exact add_complResidue_mod_eq_zero hq (coordSum base)
    have hA_mem : A ∈ templateSet q t :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ A), hA_occ, hA_mod⟩
    refine ⟨A, hA_mem, ?_⟩
    ext i hi x
    change x ∈ partFiber A i ↔ x ∈ f i hi
    rw [hA_fib_ne i hi]

/-- Occupation vector obtained by decrementing coordinate `j` by `1`. -/
def faceVec {m : ℕ} (t : Fin m → ℕ) (j : Fin m) : Fin m → ℕ :=
  Function.update t j (t j - 1)

/-- `(k - 1)`-subsets of `Fin m × Fin q` of occupation `faceVec t j` covered by
`templateSet q t` through inserting their unique completing residue in part `j`. -/
def coveredFaceSetAt {m q : ℕ} (hq : 1 ≤ q) (t : Fin m → ℕ) (j : Fin m) :
    Finset (Finset (Fin m × Fin q)) :=
  (Finset.univ : Finset (Fin m × Fin q)).powerset.filter
    (fun e => occVec e = faceVec t j ∧ (j, complResidue hq (coordSum e)) ∉ e)

lemma mem_templateSet_insert_complResidue {m q : ℕ} (hq : 1 ≤ q)
    {t : Fin m → ℕ} {j : Fin m} (htj : 1 ≤ t j)
    {e : Finset (Fin m × Fin q)} (he : e ∈ coveredFaceSetAt hq t j) :
    insert (j, complResidue hq (coordSum e)) e ∈ templateSet q t ∧
      e ⊆ insert (j, complResidue hq (coordSum e)) e := by
  rcases (Finset.mem_filter.mp he).2 with ⟨hocc, hnot⟩
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_, ?_⟩,
    Finset.subset_insert _ _⟩
  · rw [occVec_insert_of_notMem hnot, hocc]
    ext i
    by_cases hij : i = j
    · subst hij
      simp only [faceVec, Function.update_self]
      omega
    · simp [faceVec, hij]
  · change (∑ p ∈ insert (j, complResidue hq (coordSum e)) e, p.2.1) % q = 0
    rw [Finset.sum_insert hnot]
    exact add_complResidue_mod_eq_zero hq (coordSum e)

/-- Exact cardinality of `coveredFaceSetAt hq t j`: erasing any of the `t j`
elements of `A` in part `j` from `A ∈ templateSet q t` bijects with
`coveredFaceSetAt hq t j`. -/
theorem card_coveredFaceSetAt {m q : ℕ} (hq : 1 ≤ q)
    (t : Fin m → ℕ) (j : Fin m) (htj : 1 ≤ t j) :
    (coveredFaceSetAt hq t j).card = t j * (templateSet q t).card := by
  let Pairs : Finset (Finset (Fin m × Fin q) × Fin q) :=
    (templateSet q t).biUnion (fun A =>
      (partFiber A j).map (pairRightEmbedding A))
  have hPairs_card : Pairs.card = t j * (templateSet q t).card := by
    have hdisj : ∀ A₁ ∈ templateSet q t, ∀ A₂ ∈ templateSet q t, A₁ ≠ A₂ →
        Disjoint
          ((partFiber A₁ j).map (pairRightEmbedding A₁))
          ((partFiber A₂ j).map (pairRightEmbedding A₂)) := by
      intro A₁ _ A₂ _ hne
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_map.mp hp1 with ⟨y₁, -, rfl⟩
      rcases Finset.mem_map.mp hp2 with ⟨y₂, -, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
    dsimp [Pairs]
    rw [Finset.card_biUnion hdisj]
    have hpoint : ∀ A ∈ templateSet q t,
        ((partFiber A j).map (pairRightEmbedding A)).card = t j := by
      intro A hA
      rw [Finset.card_map]
      exact congrFun (Finset.mem_filter.mp hA).2.1 j
    rw [Finset.sum_congr rfl hpoint, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hPairs_card]
  refine Finset.card_bij'
    (fun e _ => (insert (j, complResidue hq (coordSum e)) e, complResidue hq (coordSum e)))
    (fun p _ => p.1.erase (j, p.2))
    ?_ ?_ ?_ ?_
  · intro e he
    have hins := (mem_templateSet_insert_complResidue hq htj he).1
    refine Finset.mem_biUnion.mpr ⟨insert (j, complResidue hq (coordSum e)) e, hins, ?_⟩
    refine Finset.mem_map.mpr ⟨complResidue hq (coordSum e), ?_, rfl⟩
    rw [mem_partFiber]
    exact Finset.mem_insert_self _ _
  · intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨A, hA, hpMap⟩
    rcases Finset.mem_map.mp hpMap with ⟨y, hyFib, hpEq⟩
    rw [pairRightEmbedding_apply] at hpEq
    subst hpEq
    have hjyA : (j, y) ∈ A := mem_partFiber.mp hyFib
    rcases (Finset.mem_filter.mp hA).2 with ⟨hoccA, hmodA⟩
    have her_occ : occVec (A.erase (j, y)) = faceVec t j := by
      rw [occVec_erase_of_mem hjyA, hoccA]
      rfl
    have hy_compl : y = complResidue hq (coordSum (A.erase (j, y))) := by
      apply complResidue_unique hq y
      have hsplit : coordSum A = y.1 + coordSum (A.erase (j, y)) := by
        dsimp [coordSum]
        rw [← Finset.add_sum_erase A (fun q_pt => q_pt.2.1) hjyA]
      rwa [← hsplit]
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), her_occ, ?_⟩
    dsimp
    rw [← hy_compl]
    exact Finset.notMem_erase (j, y) A
  · intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨-, hnot⟩
    exact Finset.erase_insert hnot
  · intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨A, hA, hpMap⟩
    rcases Finset.mem_map.mp hpMap with ⟨y, hyFib, hpEq⟩
    rw [pairRightEmbedding_apply] at hpEq
    subst hpEq
    have hjyA : (j, y) ∈ A := mem_partFiber.mp hyFib
    rcases (Finset.mem_filter.mp hA).2 with ⟨-, hmodA⟩
    have hy_compl : y = complResidue hq (coordSum (A.erase (j, y))) := by
      apply complResidue_unique hq y
      have hsplit : coordSum A = y.1 + coordSum (A.erase (j, y)) := by
        dsimp [coordSum]
        rw [← Finset.add_sum_erase A (fun q_pt => q_pt.2.1) hjyA]
      rwa [← hsplit]
    dsimp
    rw [← hy_compl, Finset.insert_erase hjyA]

end GridZeroSumTemplates

section DecidableTemplateEngine

/-- Boolean equality test on `Fin m → ℕ`. -/
def vecEq {m : ℕ} (f g : Fin m → ℕ) : Bool :=
  (List.finRange m).all (fun i => decide (f i = g i))

lemma vecEq_eq_true_iff {m : ℕ} {f g : Fin m → ℕ} :
    vecEq f g = true ↔ f = g := by
  simp [vecEq, List.all_eq_true, List.mem_finRange, funext_iff]

/-- Prepend a head value `a` to `rest : Fin m → ℕ` to form `Fin (m + 1) → ℕ`. -/
def consFin {m : ℕ} (a : ℕ) (rest : Fin m → ℕ) : Fin (m + 1) → ℕ :=
  Fin.cases a rest

/-- Complete enumeration of all weak compositions `u : Fin m → ℕ` summing to `s`. -/
def weakCompositionsFin : (m : ℕ) → ℕ → List (Fin m → ℕ)
  | 0, 0 => [Fin.elim0]
  | 0, _ + 1 => []
  | m + 1, s =>
      (List.range (s + 1)).flatMap (fun a =>
        (weakCompositionsFin m (s - a)).map (consFin a))

lemma mem_weakCompositionsFin {m s : ℕ} (u : Fin m → ℕ)
    (hsum : ∑ i : Fin m, u i = s) :
    u ∈ weakCompositionsFin m s := by
  induction m generalizing s with
  | zero =>
    have hs0 : s = 0 := by simpa using hsum.symm
    subst hs0
    have hu : u = Fin.elim0 := by ext i; exact Fin.elim0 i
    rw [hu]
    simp [weakCompositionsFin]
  | succ m ih =>
    rw [Fin.sum_univ_succ] at hsum
    have ha_lt : u 0 < s + 1 := by omega
    have hrest_sum : ∑ j : Fin m, u j.succ = s - u 0 := by omega
    have hih := ih (fun j => u j.succ) hrest_sum
    have hcons : consFin (u 0) (fun j => u j.succ) = u := by
      ext i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j; rfl
    dsimp [weakCompositionsFin]
    rw [List.mem_flatMap]
    refine ⟨u 0, List.mem_range.mpr ha_lt, ?_⟩
    rw [List.mem_map]
    exact ⟨fun j => u j.succ, hih, hcons⟩

/-- Boolean check that all vectors in `L : List (Fin m → ℕ)` are pairwise distinct. -/
def pairwiseDistinctVecs {m : ℕ} : List (Fin m → ℕ) → Bool
  | [] => true
  | v :: vs => !(vs.any (vecEq v)) && pairwiseDistinctVecs vs

lemma nodup_of_pairwiseDistinctVecs {m : ℕ} {L : List (Fin m → ℕ)}
    (h : pairwiseDistinctVecs L = true) : L.Nodup := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons v vs ih =>
    dsimp [pairwiseDistinctVecs] at h
    rw [Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.Nodup.cons ?_ (ih h.2)
    intro hmem
    have hany : vs.any (vecEq v) = true :=
      List.any_eq_true.mpr ⟨v, hmem, vecEq_eq_true_iff.mpr rfl⟩
    rw [h.1] at hany
    cases hany

/-- Active covered directions `j ≠ i₀` with `1 ≤ t j` for a single template `(t, i₀)`. -/
def activeDirs {m : ℕ} (t : Fin m → ℕ) (i₀ : Fin m) : List (Fin m) :=
  (List.finRange m).filter (fun j => decide (j ≠ i₀) && decide (1 ≤ t j))

lemma mem_activeDirs_iff {m : ℕ} {t : Fin m → ℕ} {i₀ j : Fin m} :
    j ∈ activeDirs t i₀ ↔ j ≠ i₀ ∧ 1 ≤ t j := by
  simp [activeDirs, List.mem_finRange]

lemma nodup_activeDirs {m : ℕ} (t : Fin m → ℕ) (i₀ : Fin m) :
    (activeDirs t i₀).Nodup :=
  (List.nodup_finRange m).filter _

/-- All face occupation vectors covered across `specs : List ((Fin m → ℕ) × Fin m)`. -/
def allCoveredFaceVecs {m : ℕ} (specs : List ((Fin m → ℕ) × Fin m)) :
    List (Fin m → ℕ) :=
  specs.flatMap (fun p => (activeDirs p.1 p.2).map (fun j => faceVec p.1 j))

/-- Kernel-decidable validity check on a finite template list `specs`:
1. every `(t, i₀) ∈ specs` has `∑ i, t i = k` and `t i₀ = 1`;
2. the template vectors `t` are pairwise distinct;
3. all covered face vectors `faceVec t j` (`j ∈ activeDirs t i₀`) are pairwise distinct;
4. every weak composition `u` of `k` into `m` parts has some `j` (`1 ≤ u j`) whose
   decremented face `faceVec u j` does not appear in `allCoveredFaceVecs specs`. -/
private lemma sum_map_finRange {m : ℕ} (f : Fin m → ℕ) :
    ((List.finRange m).map f).sum = ∑ i : Fin m, f i := by
  rw [← List.sum_toFinset f (List.nodup_finRange m)]
  have huniv : (List.finRange m).toFinset = (Finset.univ : Finset (Fin m)) := by
    ext i; simp
  rw [huniv]

def validTemplateSpecs (m k : ℕ) (specs : List ((Fin m → ℕ) × Fin m)) : Bool :=
  let faceVecs := allCoveredFaceVecs specs
  specs.all (fun p =>
    decide (((List.finRange m).map p.1).sum = k) && decide (p.1 p.2 = 1)) &&
  pairwiseDistinctVecs (specs.map Prod.fst) &&
  pairwiseDistinctVecs faceVecs &&
  (weakCompositionsFin m k).all (fun u =>
    (List.finRange m).any (fun j =>
      decide (1 ≤ u j) && !(faceVecs.any (vecEq (faceVec u j)))))

/-- Total cardinality `∑_{(t, i₀) ∈ specs} ∏_{i ≠ i₀} C(q, t_i)` of the union of
`templateSet q t` over `specs`. -/
def templateUnionCard {m : ℕ} (q : ℕ) (specs : List ((Fin m → ℕ) × Fin m)) : ℕ :=
  (specs.map (fun p => ∏ i ∈ Finset.univ.erase p.2, Nat.choose q (p.1 i))).sum

private lemma list_disjoint_foldr_card {α : Type*} [DecidableEq α]
    (L : List (Finset α))
    (hdisj : L.Pairwise Disjoint) :
    (L.foldr (· ∪ ·) ∅).card = (L.map Finset.card).sum := by
  induction L with
  | nil => simp
  | cons s rest ih =>
    rcases List.pairwise_cons.mp hdisj with ⟨hhead, htail⟩
    dsimp
    have hdisj_union : ∀ L' : List (Finset α), (∀ u ∈ L', Disjoint s u) →
        Disjoint s (L'.foldr (· ∪ ·) ∅) := by
      intro L' hL'
      induction L' with
      | nil => simp
      | cons t ts iht =>
        dsimp
        rw [Finset.disjoint_union_right]
        exact ⟨hL' t List.mem_cons_self,
          iht (fun u hu => hL' u (List.mem_cons_of_mem t hu))⟩
    rw [Finset.card_union_of_disjoint (hdisj_union rest hhead), ih htail]
    rfl

private lemma list_sum_flatMap {α : Type*} (L : List α) (f : α → List ℕ) :
    (L.flatMap f).sum = (L.map (fun a => (f a).sum)).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma mem_foldr_union_iff {α : Type*} [DecidableEq α]
    {L : List (Finset α)} {x : α} :
    x ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ L, x ∈ s := by
  induction L with
  | nil => simp
  | cons s rest ih =>
    dsimp
    rw [Finset.mem_union, ih]
    exact ⟨fun h => h.elim (fun hs => ⟨s, List.mem_cons_self, hs⟩)
        (fun ⟨t, ht, hxt⟩ => ⟨t, List.mem_cons_of_mem s ht, hxt⟩),
      fun ⟨t, ht, hxt⟩ => by
        rcases List.mem_cons.mp ht with rfl | hrest
        · exact Or.inl hxt
        · exact Or.inr ⟨t, hrest, hxt⟩⟩

private lemma sum_activeDirs_eq_sub_one {m k : ℕ} {t : Fin m → ℕ} {i₀ : Fin m}
    (hsum : ∑ i : Fin m, t i = k) (hti₀ : t i₀ = 1) :
    ((activeDirs t i₀).map t).sum = k - 1 := by
  have hnodup : (activeDirs t i₀).Nodup := nodup_activeDirs t i₀
  let S : Finset (Fin m) := (activeDirs t i₀).toFinset
  have hlist_sum : ((activeDirs t i₀).map t).sum = ∑ j ∈ S, t j := by
    dsimp [S]
    rw [List.sum_toFinset _ hnodup]
  rw [hlist_sum]
  have hsub : S ⊆ Finset.univ.erase i₀ := by
    intro j hj
    rw [List.mem_toFinset, mem_activeDirs_iff] at hj
    exact Finset.mem_erase.mpr ⟨hj.1, Finset.mem_univ j⟩
  have hEq_sum : ∑ j ∈ S, t j = ∑ j ∈ Finset.univ.erase i₀, t j := by
    apply Finset.sum_subset hsub
    intro j hjEr hjNotS
    rw [List.mem_toFinset, mem_activeDirs_iff] at hjNotS
    have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp hjEr).1
    omega
  rw [hEq_sum]
  have htot := Finset.add_sum_erase (Finset.univ : Finset (Fin m)) t (Finset.mem_univ i₀)
  rw [hsum, hti₀] at htot
  omega

/-- Master all-`n` polynomial upper bound from any kernel-validated template list:
if `validTemplateSpecs m k specs = true` (`k ≥ 2`), then for every `n : ℕ`,
`γ(F_k(S_n)) + (k - 2) * templateUnionCard (n / m) specs ≤ C(n, k - 1)`. -/
theorem dominationNumber_tokenGraph_star_add_saving_le_of_validTemplateSpecs
    {m k : ℕ} (hk : 2 ≤ k) (specs : List ((Fin m → ℕ) × Fin m))
    (hvalid : validTemplateSpecs m k specs = true) (n : ℕ) :
    dominationNumber (tokenGraph (starGraph n) k) +
      (k - 2) * templateUnionCard (n / m) specs ≤ Nat.choose n (k - 1) := by
  set q := n / m with hq_def
  by_cases hq0 : q = 0
  · -- When `q = 0`, every `∏_{i ≠ i₀} C(0, t_i)` vanishes because `∑ t_i = k ≥ 2` and `t_{i₀} = 1`.
    have hzero : templateUnionCard q specs = 0 := by
      dsimp [templateUnionCard]
      apply List.sum_eq_zero
      intro x hx
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      dsimp [validTemplateSpecs] at hvalid
      simp only [Bool.and_eq_true] at hvalid
      have hp_ok0 := List.all_eq_true.mp hvalid.1.1.1 p hp
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, sum_map_finRange] at hp_ok0
      have hp_ok := hp_ok0
      -- Since `∑ i, p.1 i = k ≥ 2` and `p.1 p.2 = 1`, some `i ∈ univ.erase p.2` has `1 ≤ p.1 i`
      have hex_pos : ∃ i ∈ Finset.univ.erase p.2, 1 ≤ p.1 i := by
        by_contra hall0
        have hsum_er : ∑ i ∈ Finset.univ.erase p.2, p.1 i = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          by_contra hne0
          exact hall0 ⟨i, hi, Nat.pos_of_ne_zero hne0⟩
        have htot := Finset.add_sum_erase (Finset.univ : Finset (Fin m)) p.1
          (Finset.mem_univ p.2)
        rw [hp_ok.1, hp_ok.2, hsum_er] at htot
        omega
      rcases hex_pos with ⟨i₁, hi₁, hpos₁⟩
      rw [hq0]
      refine Finset.prod_eq_zero hi₁ ?_
      exact Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero, mul_zero, add_zero]
    -- Trivial upper bound `γ(B(n; k-1, k)) ≤ C(n, k - 1)` from empty `H` and `Dk`
    have htriv := dominationNumber_bipartiteInclusion_add_le_of_cliqueFree_cover
      (n := n) (k := k) ∅ ∅ (by simp) (by simp)
      (fun U hU => by
        have hpos : 0 < U.card := by omega
        rcases Finset.card_pos.mp hpos with ⟨v, hv⟩
        exact ⟨v, hv, Finset.notMem_empty _⟩)
      (by simp)
    rw [dominationNumber_tokenGraph_star_eq n k (by omega)]
    simpa using htriv
  · have hq : 1 ≤ q := Nat.pos_of_ne_zero hq0
    dsimp [validTemplateSpecs] at hvalid
    simp only [Bool.and_eq_true] at hvalid
    rcases hvalid with ⟨⟨⟨hspecs_all, hnodup_t⟩, hnodup_faces⟩, hclique_all⟩
    have hspecs_ok : ∀ p ∈ specs, (∑ i : Fin m, p.1 i = k) ∧ p.1 p.2 = 1 := by
      intro p hp
      have h := List.all_eq_true.mp hspecs_all p hp
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, sum_map_finRange] at h
      exact h
    have hnodup_fst : (specs.map Prod.fst).Nodup := nodup_of_pairwiseDistinctVecs hnodup_t
    have hnodup_fvecs : (allCoveredFaceVecs specs).Nodup :=
      nodup_of_pairwiseDistinctVecs hnodup_faces
    -- Build `Dk` and `H` on `Fin m × Fin q`
    let DkList : List (Finset (Finset (Fin m × Fin q))) :=
      specs.map (fun p => templateSet q p.1)
    let Dk : Finset (Finset (Fin m × Fin q)) := DkList.foldr (· ∪ ·) ∅
    let HList : List (Finset (Finset (Fin m × Fin q))) :=
      specs.flatMap (fun p =>
        (activeDirs p.1 p.2).map (fun j => coveredFaceSetAt hq p.1 j))
    let H : Finset (Finset (Fin m × Fin q)) := HList.foldr (· ∪ ·) ∅
    -- Pairwise disjointness of `DkList` from `hnodup_fst`
    have hDk_pw : DkList.Pairwise Disjoint := by
      have hmap_pw : (specs.map Prod.fst).Pairwise (fun t₁ t₂ =>
          Disjoint (templateSet q t₁) (templateSet q t₂)) := by
        refine hnodup_fst.imp ?_
        intro t₁ t₂ hne
        rw [Finset.disjoint_left]
        intro A hA₁ hA₂
        exact hne ((Finset.mem_filter.mp hA₁).2.1.symm.trans (Finset.mem_filter.mp hA₂).2.1)
      simpa [DkList, List.pairwise_map] using List.pairwise_map.mp hmap_pw
    have hDk_card_eq : Dk.card = templateUnionCard q specs := by
      dsimp [Dk]
      rw [list_disjoint_foldr_card DkList hDk_pw]
      dsimp [DkList, templateUnionCard]
      rw [List.map_map]
      congr 1
      refine List.map_congr_left (fun p hp => ?_)
      exact card_templateSet hq p.1 p.2 (hspecs_ok p hp).2
    -- Pairwise disjointness of `HList` from `hnodup_fvecs`
    have hHList_fvecs : HList.Pairwise Disjoint := by
      -- Notice `allCoveredFaceVecs specs` is the exact parallel list of occupation vectors!
      let pairsList : List ((Fin m → ℕ) × Fin m) :=
        specs.flatMap (fun p => (activeDirs p.1 p.2).map (fun j => (p.1, j)))
      have hfvecs_eq : pairsList.map (fun pj => faceVec pj.1 pj.2) =
          allCoveredFaceVecs specs := by
        dsimp [pairsList, allCoveredFaceVecs]
        rw [List.map_flatMap]
        refine List.flatMap_congr (fun p _ => ?_)
        rw [List.map_map]; rfl
      have hHList_eq : pairsList.map (fun pj => coveredFaceSetAt hq pj.1 pj.2) = HList := by
        dsimp [pairsList, HList]
        rw [List.map_flatMap]
        refine List.flatMap_congr (fun p _ => ?_)
        rw [List.map_map]; rfl
      rw [← hfvecs_eq] at hnodup_fvecs
      rw [← hHList_eq, List.pairwise_map]
      have hpw_f := hnodup_fvecs.imp (α := Fin m → ℕ)
        (R := fun v₁ v₂ => v₁ ≠ v₂) (fun h => h)
      rw [List.pairwise_map] at hpw_f
      refine hpw_f.imp ?_
      intro pj₁ pj₂ hne
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      exact hne ((Finset.mem_filter.mp he₁).2.1.symm.trans (Finset.mem_filter.mp he₂).2.1)
    have hH_card_eq : H.card = (k - 1) * templateUnionCard q specs := by
      dsimp [H]
      rw [list_disjoint_foldr_card HList hHList_fvecs]
      dsimp [HList, templateUnionCard]
      rw [List.map_flatMap, list_sum_flatMap]
      have hcongr : specs.map (fun p =>
          (((activeDirs p.1 p.2).map (fun j => coveredFaceSetAt hq p.1 j)).map
            Finset.card).sum) =
          specs.map (fun p => (k - 1) * ∏ i ∈ Finset.univ.erase p.2, Nat.choose q (p.1 i)) := by
        refine List.map_congr_left (fun p hp => ?_)
        rw [List.map_map]
        have hpt : (activeDirs p.1 p.2).map
            ((Finset.card ∘ fun j => coveredFaceSetAt hq p.1 j)) =
            (activeDirs p.1 p.2).map (fun j => p.1 j * (templateSet q p.1).card) := by
          refine List.map_congr_left (fun j hj => ?_)
          exact card_coveredFaceSetAt hq p.1 j (mem_activeDirs_iff.mp hj).2
        rw [hpt]
        have hmul_sum : ∀ L : List (Fin m),
            (L.map (fun j => p.1 j * (templateSet q p.1).card)).sum =
              (L.map p.1).sum * (templateSet q p.1).card := by
          intro L
          induction L with
          | nil => simp
          | cons a as iha => simp only [List.map_cons, List.sum_cons, iha]; ring
        rw [hmul_sum, sum_activeDirs_eq_sub_one (hspecs_ok p hp).1 (hspecs_ok p hp).2,
          card_templateSet hq p.1 p.2 (hspecs_ok p hp).2]
      rw [hcongr]
      have hconst_mul : ∀ L : List ((Fin m → ℕ) × Fin m),
          (L.map (fun p => (k - 1) * ∏ i ∈ Finset.univ.erase p.2, Nat.choose q (p.1 i))).sum =
            (k - 1) * (L.map (fun p => ∏ i ∈ Finset.univ.erase p.2, Nat.choose q (p.1 i))).sum := by
        intro L
        induction L with
        | nil => simp
        | cons a as iha => simp only [List.map_cons, List.sum_cons, iha]; ring
      exact hconst_mul specs
    -- Verify uniform sizes, covering, and K_k^{(k-1)}-freeness for `dominationNumber_tokenGraph_star_add_le_of_embedded_cover`
    have hH_unif : ∀ e ∈ H, e.card = k - 1 := by
      intro e he
      rcases mem_foldr_union_iff.mp he with ⟨s, hs, hes⟩
      dsimp [HList] at hs
      rcases List.mem_flatMap.mp hs with ⟨p, hp, hs_p⟩
      rcases List.mem_map.mp hs_p with ⟨j, hj, rfl⟩
      have hocc : occVec e = faceVec p.1 j := (Finset.mem_filter.mp hes).2.1
      rw [card_eq_sum_occVec, hocc]
      have htj : 1 ≤ p.1 j := (mem_activeDirs_iff.mp hj).2
      have htot := Finset.add_sum_erase (Finset.univ : Finset (Fin m)) (faceVec p.1 j)
        (Finset.mem_univ j)
      have htot_p := Finset.add_sum_erase (Finset.univ : Finset (Fin m)) p.1
        (Finset.mem_univ j)
      have her_eq : ∑ i ∈ Finset.univ.erase j, faceVec p.1 j i =
          ∑ i ∈ Finset.univ.erase j, p.1 i := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        exact Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
      have hself : faceVec p.1 j j = p.1 j - 1 := by
        dsimp [faceVec]
        exact Function.update_self j (p.1 j - 1) p.1
      rw [her_eq, hself] at htot
      rw [(hspecs_ok p hp).1] at htot_p
      omega
    have hDk_unif : ∀ A ∈ Dk, A.card = k := by
      intro A hA
      rcases mem_foldr_union_iff.mp hA with ⟨s, hs, hAs⟩
      rcases List.mem_map.mp hs with ⟨p, hp, rfl⟩
      rw [card_eq_sum_occVec, (Finset.mem_filter.mp hAs).2.1, (hspecs_ok p hp).1]
    have hcover : ∀ e ∈ H, ∃ A ∈ Dk, e ⊆ A := by
      intro e he
      rcases mem_foldr_union_iff.mp he with ⟨s, hs, hes⟩
      rcases List.mem_flatMap.mp hs with ⟨p, hp, hs_p⟩
      rcases List.mem_map.mp hs_p with ⟨j, hj, rfl⟩
      have htj : 1 ≤ p.1 j := (mem_activeDirs_iff.mp hj).2
      rcases mem_templateSet_insert_complResidue hq htj hes with ⟨hins_mem, hsub⟩
      refine ⟨insert (j, complResidue hq (coordSum e)) e, ?_, hsub⟩
      exact mem_foldr_union_iff.mpr ⟨templateSet q p.1, List.mem_map_of_mem hp, hins_mem⟩
    have hH_free : ∀ U : Finset (Fin m × Fin q), U.card = k → ∃ v ∈ U, U.erase v ∉ H := by
      intro U hU
      have hu_mem : occVec U ∈ weakCompositionsFin m k :=
        mem_weakCompositionsFin (occVec U) ((card_eq_sum_occVec U).symm.trans hU)
      have hu_any := List.all_eq_true.mp hclique_all (occVec U) hu_mem
      rcases List.any_eq_true.mp hu_any with ⟨j, -, hj_ok⟩
      rw [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hj_ok
      have hpos_fib : 0 < (partFiber U j).card := hj_ok.1
      rcases Finset.card_pos.mp hpos_fib with ⟨y, hy⟩
      have hjyU : (j, y) ∈ U := mem_partFiber.mp hy
      refine ⟨(j, y), hjyU, ?_⟩
      intro hmemH
      rcases mem_foldr_union_iff.mp hmemH with ⟨s, hs, hes⟩
      rcases List.mem_flatMap.mp hs with ⟨p, hp, hs_p⟩
      rcases List.mem_map.mp hs_p with ⟨j', hj', rfl⟩
      have hocc_er : faceVec (occVec U) j = faceVec p.1 j' := by
        calc faceVec (occVec U) j
            = occVec (U.erase (j, y)) := (occVec_erase_of_mem hjyU).symm
          _ = faceVec p.1 j' := (Finset.mem_filter.mp hes).2.1
      have hmem_fvecs : faceVec p.1 j' ∈ allCoveredFaceVecs specs := by
        dsimp [allCoveredFaceVecs]
        rw [List.mem_flatMap]
        exact ⟨p, hp, List.mem_map.mpr ⟨j', hj', rfl⟩⟩
      have hany_true : (allCoveredFaceVecs specs).any
          (vecEq (faceVec (occVec U) j)) = true :=
        List.any_eq_true.mpr ⟨faceVec p.1 j', hmem_fvecs, vecEq_eq_true_iff.mpr hocc_er⟩
      rw [hj_ok.2] at hany_true
      cases hany_true
    have hmq : m * q ≤ n := Nat.mul_div_le n m
    have hemb := dominationNumber_tokenGraph_star_add_le_of_embedded_cover
      hk (gridToFinEmbedding hmq) H Dk hH_unif hDk_unif hH_free hcover
    rw [hH_card_eq, hDk_card_eq] at hemb
    have hsplit : (k - 1) * templateUnionCard q specs =
        (k - 2) * templateUnionCard q specs + templateUnionCard q specs := by
      have hk1 : k - 1 = (k - 2) + 1 := by omega
      rw [hk1, Nat.add_mul, Nat.one_mul]
    omega

end DecidableTemplateEngine


section SmallOrderRecords

/-- Length-`3` vector literal `Fin 3 → ℕ`. -/
def vec3 (a b c : ℕ) : Fin 3 → ℕ := fun i => [a, b, c].getD i.1 0

/-- Length-`4` vector literal `Fin 4 → ℕ`. -/
def vec4 (a b c d : ℕ) : Fin 4 → ℕ := fun i => [a, b, c, d].getD i.1 0

/-- Length-`5` vector literal `Fin 5 → ℕ`. -/
def vec5 (a b c d e : ℕ) : Fin 5 → ℕ := fun i => [a, b, c, d, e].getD i.1 0

/-- Cyclic shift `(fun i => t (i - s))` of an occupation vector `t : Fin m → ℕ`. -/
def cycShift {m : ℕ} [NeZero m] (t : Fin m → ℕ) (s : Fin m) : Fin m → ℕ :=
  fun i => t (i - s)

/-- Full cyclic orbit of template `(t, i₀)` on `Fin m`. -/
def cycOrbitSpecs {m : ℕ} [NeZero m] (t : Fin m → ℕ) (i₀ : Fin m) :
    List ((Fin m → ℕ) × Fin m) :=
  (List.finRange m).map (fun s => (cycShift t s, i₀ + s))

lemma templateUnionCard_append {m : ℕ} (q : ℕ)
    (L₁ L₂ : List ((Fin m → ℕ) × Fin m)) :
    templateUnionCard q (L₁ ++ L₂) =
      templateUnionCard q L₁ + templateUnionCard q L₂ := by
  simp [templateUnionCard, List.map_append, List.sum_append]

lemma prod_erase_cycShift {m : ℕ} [NeZero m] (q : ℕ)
    (t : Fin m → ℕ) (i₀ s : Fin m) :
    ∏ i ∈ Finset.univ.erase (i₀ + s), Nat.choose q (cycShift t s i) =
      ∏ j ∈ Finset.univ.erase i₀, Nat.choose q (t j) := by
  refine Finset.prod_bij (fun i _ => i - s) ?_ ?_ ?_ ?_
  · intro i hi
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro hEq
    apply (Finset.mem_erase.mp hi).1
    calc i = (i - s) + s := (sub_add_cancel i s).symm
      _ = i₀ + s := by rw [hEq]
  · intro i₁ _ i₂ _ hEq
    calc i₁ = (i₁ - s) + s := (sub_add_cancel i₁ s).symm
      _ = (i₂ - s) + s := by rw [hEq]
      _ = i₂ := sub_add_cancel i₂ s
  · intro j hj
    refine ⟨j + s, ?_, add_sub_cancel_right j s⟩
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro hEq
    exact (Finset.mem_erase.mp hj).1 (add_right_cancel hEq)
  · intro _ _; rfl

lemma templateUnionCard_cycOrbitSpecs {m : ℕ} [NeZero m] (q : ℕ)
    (t : Fin m → ℕ) (i₀ : Fin m) :
    templateUnionCard q (cycOrbitSpecs t i₀) =
      m * ∏ j ∈ Finset.univ.erase i₀, Nat.choose q (t j) := by
  dsimp [templateUnionCard, cycOrbitSpecs]
  rw [List.map_map]
  have hconst : (List.finRange m).map
      ((fun p : (Fin m → ℕ) × Fin m =>
          ∏ i ∈ Finset.univ.erase p.2, Nat.choose q (p.1 i)) ∘
        fun s => (cycShift t s, i₀ + s)) =
      (List.finRange m).map
        (fun _ => ∏ j ∈ Finset.univ.erase i₀, Nat.choose q (t j)) := by
    refine List.map_congr_left (fun s _ => ?_)
    exact prod_erase_cycShift q t i₀ s
  rw [hconst, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]

/-- The `8` zero-sum templates on `4` parts for `k = 5`: cyclic orbits of
`((0, 1, 2, 2), 1)` and `((0, 3, 1, 1), 2)`. -/
def specs5 : List ((Fin 4 → ℕ) × Fin 4) :=
  cycOrbitSpecs (vec4 0 1 2 2) 1 ++ cycOrbitSpecs (vec4 0 3 1 1) 2

theorem validTemplateSpecs_specs5 : validTemplateSpecs 4 5 specs5 = true := by
  decide

lemma templateUnionCard_specs5 (q : ℕ) :
    templateUnionCard q specs5 =
      4 * (Nat.choose q 2) ^ 2 + 4 * q * Nat.choose q 3 := by
  dsimp [specs5]
  rw [templateUnionCard_append, templateUnionCard_cycOrbitSpecs,
    templateUnionCard_cycOrbitSpecs]
  have her1 : (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := by decide
  have her2 : (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
  rw [her1, her2]
  simp only [Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({3} : Finset (Fin 4))),
    Finset.prod_singleton]
  change 4 * (Nat.choose q 0 * (Nat.choose q 2 * Nat.choose q 2)) +
      4 * (Nat.choose q 0 * (Nat.choose q 3 * Nat.choose q 1)) =
    4 * (Nat.choose q 2) ^ 2 + 4 * q * Nat.choose q 3
  rw [Nat.choose_zero_right, Nat.choose_one_right]
  ring

/-- Exact all-`n` polynomial domination bound for `5`-token graphs of stars:
`γ(F_5(S_n)) + 12 C(n / 4, 2)^2 + 12 (n / 4) C(n / 4, 3) ≤ C(n, 4)`. -/
theorem dominationNumber_tokenGraph_star_5_add_le (n : ℕ) :
    dominationNumber (tokenGraph (starGraph n) 5) +
      (12 * (Nat.choose (n / 4) 2) ^ 2 + 12 * (n / 4) * Nat.choose (n / 4) 3) ≤
      Nat.choose n 4 := by
  have h := dominationNumber_tokenGraph_star_add_saving_le_of_validTemplateSpecs
    (by omega : 2 ≤ 5) specs5 validTemplateSpecs_specs5 n
  rw [templateUnionCard_specs5] at h
  linarith

/-- Subtracted all-`n` polynomial domination bound for `F_5(S_n)`. -/
theorem dominationNumber_tokenGraph_star_5_le (n : ℕ) :
    dominationNumber (tokenGraph (starGraph n) 5) ≤
      Nat.choose n 4 -
        (12 * (Nat.choose (n / 4) 2) ^ 2 + 12 * (n / 4) * Nat.choose (n / 4) 3) := by
  have h := dominationNumber_tokenGraph_star_5_add_le n
  omega

/-- Standalone pure-Mathlib `Finset` formulation of the all-`n` `k = 5` star-token
domination bound, with zero custom definitions in the statement. -/
theorem exists_star_5_token_dominating_finset_le (n : ℕ) :
    ∃ 𝒟 : Finset (Finset (Option (Fin n))),
      (∀ S ∈ 𝒟, S.card = 5) ∧
      (∀ T : Finset (Option (Fin n)), T.card = 5 →
        T ∈ 𝒟 ∨ ∃ S ∈ 𝒟, (symmDiff T S).card = 2 ∧ (none : Option (Fin n)) ∈ symmDiff T S) ∧
      𝒟.card ≤ Nat.choose n 4 -
        (12 * (Nat.choose (n / 4) 2) ^ 2 + 12 * (n / 4) * Nat.choose (n / 4) 3) :=
  exists_star_token_dominating_finset_le (dominationNumber_tokenGraph_star_5_le n)

/-- The `15` zero-sum templates on `5` parts for `k = 6`: cyclic orbits of
`((0, 1, 1, 2, 2), 1)`, `((0, 1, 3, 1, 1), 1)`, and `((0, 3, 1, 1, 1), 4)`. -/
def specs6 : List ((Fin 5 → ℕ) × Fin 5) :=
  cycOrbitSpecs (vec5 0 1 1 2 2) 1 ++
  cycOrbitSpecs (vec5 0 1 3 1 1) 1 ++
  cycOrbitSpecs (vec5 0 3 1 1 1) 4

set_option maxRecDepth 4096 in
theorem validTemplateSpecs_specs6 : validTemplateSpecs 5 6 specs6 = true := by
  decide

lemma templateUnionCard_specs6 (q : ℕ) :
    templateUnionCard q specs6 =
      5 * q * (Nat.choose q 2) ^ 2 + 10 * q ^ 2 * Nat.choose q 3 := by
  dsimp [specs6]
  rw [templateUnionCard_append, templateUnionCard_append,
    templateUnionCard_cycOrbitSpecs, templateUnionCard_cycOrbitSpecs,
    templateUnionCard_cycOrbitSpecs]
  have her1 : (Finset.univ : Finset (Fin 5)).erase 1 = {0, 2, 3, 4} := by decide
  have her4 : (Finset.univ : Finset (Fin 5)).erase 4 = {0, 1, 2, 3} := by decide
  rw [her1, her4]
  simp only [Finset.prod_insert (by decide : (0 : Fin 5) ∉ ({2, 3, 4} : Finset (Fin 5))),
    Finset.prod_insert (by decide : (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
    Finset.prod_insert (by decide : (3 : Fin 5) ∉ ({4} : Finset (Fin 5))),
    Finset.prod_insert (by decide : (0 : Fin 5) ∉ ({1, 2, 3} : Finset (Fin 5))),
    Finset.prod_insert (by decide : (1 : Fin 5) ∉ ({2, 3} : Finset (Fin 5))),
    Finset.prod_insert (by decide : (2 : Fin 5) ∉ ({3} : Finset (Fin 5))),
    Finset.prod_singleton]
  change 5 * (Nat.choose q 0 * (Nat.choose q 1 * (Nat.choose q 2 * Nat.choose q 2))) +
      5 * (Nat.choose q 0 * (Nat.choose q 3 * (Nat.choose q 1 * Nat.choose q 1))) +
      5 * (Nat.choose q 0 * (Nat.choose q 3 * (Nat.choose q 1 * Nat.choose q 1))) =
    5 * q * (Nat.choose q 2) ^ 2 + 10 * q ^ 2 * Nat.choose q 3
  rw [Nat.choose_zero_right, Nat.choose_one_right]
  ring

/-- Exact all-`n` polynomial domination bound for `6`-token graphs of stars:
`γ(F_6(S_n)) + 20 (n / 5) C(n / 5, 2)^2 + 40 (n / 5)^2 C(n / 5, 3) ≤ C(n, 5)`. -/
theorem dominationNumber_tokenGraph_star_6_add_le (n : ℕ) :
    dominationNumber (tokenGraph (starGraph n) 6) +
      (20 * (n / 5) * (Nat.choose (n / 5) 2) ^ 2 +
        40 * (n / 5) ^ 2 * Nat.choose (n / 5) 3) ≤
      Nat.choose n 5 := by
  have h := dominationNumber_tokenGraph_star_add_saving_le_of_validTemplateSpecs
    (by omega : 2 ≤ 6) specs6 validTemplateSpecs_specs6 n
  rw [templateUnionCard_specs6] at h
  linarith

/-- Subtracted all-`n` polynomial domination bound for `F_6(S_n)`. -/
theorem dominationNumber_tokenGraph_star_6_le (n : ℕ) :
    dominationNumber (tokenGraph (starGraph n) 6) ≤
      Nat.choose n 5 -
        (20 * (n / 5) * (Nat.choose (n / 5) 2) ^ 2 +
          40 * (n / 5) ^ 2 * Nat.choose (n / 5) 3) := by
  have h := dominationNumber_tokenGraph_star_6_add_le n
  omega

/-- Standalone pure-Mathlib `Finset` formulation of the all-`n` `k = 6` star-token
domination bound, with zero custom definitions in the statement. -/
theorem exists_star_6_token_dominating_finset_le (n : ℕ) :
    ∃ 𝒟 : Finset (Finset (Option (Fin n))),
      (∀ S ∈ 𝒟, S.card = 6) ∧
      (∀ T : Finset (Option (Fin n)), T.card = 6 →
        T ∈ 𝒟 ∨ ∃ S ∈ 𝒟, (symmDiff T S).card = 2 ∧ (none : Option (Fin n)) ∈ symmDiff T S) ∧
      𝒟.card ≤ Nat.choose n 5 -
        (20 * (n / 5) * (Nat.choose (n / 5) 2) ^ 2 +
          40 * (n / 5) ^ 2 * Nat.choose (n / 5) 3) :=
  exists_star_token_dominating_finset_le (dominationNumber_tokenGraph_star_6_le n)

/-- The `6` zero-sum templates on `3` parts for `k = 7`: cyclic orbits of
`((1, 3, 3), 0)` and `((1, 1, 5), 0)`. -/
def specs7 : List ((Fin 3 → ℕ) × Fin 3) :=
  cycOrbitSpecs (vec3 1 3 3) 0 ++ cycOrbitSpecs (vec3 1 1 5) 0

theorem validTemplateSpecs_specs7 : validTemplateSpecs 3 7 specs7 = true := by
  decide

lemma templateUnionCard_specs7 (q : ℕ) :
    templateUnionCard q specs7 =
      3 * (Nat.choose q 3) ^ 2 + 3 * q * Nat.choose q 5 := by
  dsimp [specs7]
  rw [templateUnionCard_append, templateUnionCard_cycOrbitSpecs,
    templateUnionCard_cycOrbitSpecs]
  have her0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  rw [her0]
  simp only [Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Finset.prod_singleton]
  change 3 * (Nat.choose q 3 * Nat.choose q 3) +
      3 * (Nat.choose q 1 * Nat.choose q 5) =
    3 * (Nat.choose q 3) ^ 2 + 3 * q * Nat.choose q 5
  rw [Nat.choose_one_right]
  ring

/-- Exact all-`n` polynomial domination bound for `7`-token graphs of stars:
`γ(F_7(S_n)) + 15 C(n / 3, 3)^2 + 15 (n / 3) C(n / 3, 5) ≤ C(n, 6)`. -/
theorem dominationNumber_tokenGraph_star_7_add_le (n : ℕ) :
    dominationNumber (tokenGraph (starGraph n) 7) +
      (15 * (Nat.choose (n / 3) 3) ^ 2 + 15 * (n / 3) * Nat.choose (n / 3) 5) ≤
      Nat.choose n 6 := by
  have h := dominationNumber_tokenGraph_star_add_saving_le_of_validTemplateSpecs
    (by omega : 2 ≤ 7) specs7 validTemplateSpecs_specs7 n
  rw [templateUnionCard_specs7] at h
  linarith

/-- Subtracted all-`n` polynomial domination bound for `F_7(S_n)`. -/
theorem dominationNumber_tokenGraph_star_7_le (n : ℕ) :
    dominationNumber (tokenGraph (starGraph n) 7) ≤
      Nat.choose n 6 -
        (15 * (Nat.choose (n / 3) 3) ^ 2 + 15 * (n / 3) * Nat.choose (n / 3) 5) := by
  have h := dominationNumber_tokenGraph_star_7_add_le n
  omega

/-- Standalone pure-Mathlib `Finset` formulation of the all-`n` `k = 7` star-token
domination bound, with zero custom definitions in the statement. -/
theorem exists_star_7_token_dominating_finset_le (n : ℕ) :
    ∃ 𝒟 : Finset (Finset (Option (Fin n))),
      (∀ S ∈ 𝒟, S.card = 7) ∧
      (∀ T : Finset (Option (Fin n)), T.card = 7 →
        T ∈ 𝒟 ∨ ∃ S ∈ 𝒟, (symmDiff T S).card = 2 ∧ (none : Option (Fin n)) ∈ symmDiff T S) ∧
      𝒟.card ≤ Nat.choose n 6 -
        (15 * (Nat.choose (n / 3) 3) ^ 2 + 15 * (n / 3) * Nat.choose (n / 3) 5) :=
  exists_star_token_dominating_finset_le (dominationNumber_tokenGraph_star_7_le n)

/-- General two-sided factorial-binomial inequality in `ℕ`:
`(s + 1 - d)^d ≤ d! * C(s, d)` and `d! * C(s, d) ≤ s^d`. -/
lemma pow_sub_le_factorial_mul_choose : ∀ s d : ℕ,
    (s + 1 - d) ^ d ≤ Nat.factorial d * Nat.choose s d
  | _, 0 => by simp
  | s, d + 1 => by
    by_cases hlt : s < d
    · have h0 : s + 1 - (d + 1) = 0 := by omega
      rw [h0, zero_pow (by omega)]
      exact Nat.zero_le _
    · have hbase : s + 1 - (d + 1) ≤ s - d := by omega
      have hih := pow_sub_le_factorial_mul_choose s d
      have hpow_le : (s + 1 - (d + 1)) ^ d ≤ (s + 1 - d) ^ d :=
        Nat.pow_le_pow_left (by omega) d
      have hid := Nat.add_one_mul_choose_eq s d
      -- `(d + 1) * C(s, d + 1) = C(s, d) * (s - d)` or check exact Mathlib identity:
      -- Better: prove `(s - d) * C(s, d) = (d + 1) * C(s, d + 1)` via `Nat.choose_succ_right_eq`
      have hchoose : Nat.choose s (d + 1) * (d + 1) = Nat.choose s d * (s - d) :=
        Nat.choose_succ_right_eq s d
      calc (s + 1 - (d + 1)) ^ (d + 1)
          = (s + 1 - (d + 1)) * (s + 1 - (d + 1)) ^ d := by rw [pow_succ']
        _ ≤ (s - d) * (Nat.factorial d * Nat.choose s d) :=
            Nat.mul_le_mul hbase (le_trans hpow_le hih)
        _ = Nat.factorial d * (Nat.choose s d * (s - d)) := by ring
        _ = Nat.factorial d * (Nat.choose s (d + 1) * (d + 1)) := by rw [← hchoose]
        _ = Nat.factorial (d + 1) * Nat.choose s (d + 1) := by
            rw [Nat.factorial_succ]; ring

lemma factorial_mul_choose_le_pow : ∀ s d : ℕ,
    Nat.factorial d * Nat.choose s d ≤ s ^ d
  | _, 0 => by simp
  | s, d + 1 => by
    have hih := factorial_mul_choose_le_pow s d
    have hchoose : Nat.choose s (d + 1) * (d + 1) = Nat.choose s d * (s - d) :=
      Nat.choose_succ_right_eq s d
    calc Nat.factorial (d + 1) * Nat.choose s (d + 1)
        = Nat.factorial d * (Nat.choose s (d + 1) * (d + 1)) := by
            rw [Nat.factorial_succ]; ring
      _ = Nat.factorial d * (Nat.choose s d * (s - d)) := by rw [hchoose]
      _ = (s - d) * (Nat.factorial d * Nat.choose s d) := by ring
      _ ≤ s * s ^ d := Nat.mul_le_mul (Nat.sub_le s d) hih
      _ = s ^ (d + 1) := by rw [pow_succ']

/-- Elementary real mean-value bound `a^d - b^d ≤ d * (a - b) * a^(d - 1)` for `0 ≤ b ≤ a`. -/
lemma sub_pow_le_mul_sub_mul_pow {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    ∀ d : ℕ, a ^ d - b ^ d ≤ (d : ℝ) * (a - b) * a ^ (d - 1)
  | 0 => by simp
  | d + 1 => by
    have ha : 0 ≤ a := le_trans hb hba
    cases d with
    | zero => simp
    | succ d =>
      have hih := sub_pow_le_mul_sub_mul_pow hb hba (d + 1)
      simp only [Nat.add_sub_cancel] at hih ⊢
      have hnonneg : 0 ≤ a ^ (d + 1) - b ^ (d + 1) :=
        sub_nonneg.mpr (pow_le_pow_left₀ hb hba (d + 1))
      have hmul_b : b * (a ^ (d + 1) - b ^ (d + 1)) ≤
          a * (((d + 1 : ℕ) : ℝ) * (a - b) * a ^ d) := by
        calc b * (a ^ (d + 1) - b ^ (d + 1))
            ≤ a * (a ^ (d + 1) - b ^ (d + 1)) :=
              mul_le_mul_of_nonneg_right hba hnonneg
          _ ≤ a * (((d + 1 : ℕ) : ℝ) * (a - b) * a ^ d) :=
              mul_le_mul_of_nonneg_left hih ha
      have hsplit : a ^ (d + 2) - b ^ (d + 2) =
          (a - b) * a ^ (d + 1) + b * (a ^ (d + 1) - b ^ (d + 1)) := by ring
      push_cast at hmul_b ⊢
      have hrhs : a * (((d : ℝ) + 1) * (a - b) * a ^ d) =
          ((d : ℝ) + 1) * (a - b) * a ^ (d + 1) := by ring
      linarith

/-- Asymptotic upper bound `γ(F_5(S_n)) ≤ (17 / 32 + ε) C(n, 4)` for all sufficiently
large `n`, improving the best previously known `(5 / 8 + o(1)) C(n, 4)` (`0.53125 < 0.6250`). -/
theorem eventually_dominationNumber_tokenGraph_star_5_le (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (dominationNumber (tokenGraph (starGraph n) 5) : ℝ) ≤
        (17 / 32 + ε) * (Nat.choose n 4 : ℝ) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (90 / ε)
  refine ⟨max 24 (4 * (M + 1)), fun n hn => ?_⟩
  have hn24 : 24 ≤ n := le_trans (le_max_left _ _) hn
  have hnM : 4 * (M + 1) ≤ n := le_trans (le_max_right _ _) hn
  let q := n / 4
  have hq6 : 6 ≤ q := by dsimp [q]; omega
  have hqM : M + 1 ≤ q := by dsimp [q]; omega
  have hn_le : n ≤ 4 * q + 3 := by dsimp [q]; omega
  have hn_ge : 4 * q ≤ n := Nat.mul_div_le n 4
  -- Lower bound on the saving `S = 12 * C(q, 2)^2 + 12 * q * C(q, 3)`
  have hc2 : (q - 1) ^ 2 ≤ 2 * Nat.choose q 2 := by
    simpa [Nat.factorial] using pow_sub_le_factorial_mul_choose q 2
  have hc3 : (q - 2) ^ 3 ≤ 6 * Nat.choose q 3 := by
    simpa [Nat.factorial] using pow_sub_le_factorial_mul_choose q 3
  have hsav_nat : 120 * (q - 2) ^ 4 ≤
      24 * (12 * (Nat.choose q 2) ^ 2 + 12 * q * Nat.choose q 3) := by
    have hq12 : (q - 2) ^ 2 ≤ (q - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h1 : (q - 2) ^ 4 ≤ 4 * (Nat.choose q 2) ^ 2 := by
      calc (q - 2) ^ 4 = ((q - 2) ^ 2) ^ 2 := by ring
        _ ≤ (2 * Nat.choose q 2) ^ 2 := Nat.pow_le_pow_left (le_trans hq12 hc2) 2
        _ = 4 * (Nat.choose q 2) ^ 2 := by ring
    have h2 : (q - 2) ^ 4 ≤ 6 * q * Nat.choose q 3 := by
      calc (q - 2) ^ 4 = (q - 2) * (q - 2) ^ 3 := by ring
        _ ≤ q * (6 * Nat.choose q 3) := Nat.mul_le_mul (by omega) hc3
        _ = 6 * q * Nat.choose q 3 := by ring
    linarith
  have hcn_up_nat : 24 * Nat.choose n 4 ≤ (4 * (q + 1)) ^ 4 := by
    have h1 : 24 * Nat.choose n 4 ≤ n ^ 4 := by
      simpa [Nat.factorial] using factorial_mul_choose_le_pow n 4
    exact le_trans h1 (Nat.pow_le_pow_left (by omega) 4)
  have hcn_lo_nat : 16 * q * (q + 1) ^ 3 ≤ 24 * Nat.choose n 4 := by
    have h1 : (n + 1 - 4) ^ 4 ≤ 24 * Nat.choose n 4 := by
      simpa [Nat.factorial] using pow_sub_le_factorial_mul_choose n 4
    have h2 : 2 * (q + 1) ≤ n + 1 - 4 := by omega
    have h3 : (2 * (q + 1)) ^ 4 ≤ (n + 1 - 4) ^ 4 := Nat.pow_le_pow_left h2 4
    have h4 : 16 * q * (q + 1) ^ 3 ≤ (2 * (q + 1)) ^ 4 := by
      have : (2 * (q + 1)) ^ 4 = 16 * (q + 1) * (q + 1) ^ 3 := by ring
      rw [this]
      nlinarith
    exact le_trans h4 (le_trans h3 h1)
  -- Move to `ℝ`
  have hdom_R : (dominationNumber (tokenGraph (starGraph n) 5) : ℝ) +
      ((12 * (Nat.choose q 2) ^ 2 + 12 * q * Nat.choose q 3 : ℕ) : ℝ) ≤
      (Nat.choose n 4 : ℝ) := by
    exact_mod_cast dominationNumber_tokenGraph_star_5_add_le n
  have hsav_R : (120 : ℝ) * ((q : ℝ) - 2) ^ 4 ≤
      24 * ((12 * (Nat.choose q 2) ^ 2 + 12 * q * Nat.choose q 3 : ℕ) : ℝ) := by
    have hcast : (((q - 2 : ℕ) : ℝ)) = (q : ℝ) - 2 := Nat.cast_sub (by omega)
    rw [← hcast]
    exact_mod_cast hsav_nat
  have hcn_up_R : (24 : ℝ) * (Nat.choose n 4 : ℝ) ≤ 256 * ((q : ℝ) + 1) ^ 4 := by
    have h : ((24 * Nat.choose n 4 : ℕ) : ℝ) ≤ (((4 * (q + 1)) ^ 4 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hcn_up_nat
    push_cast at h
    linarith
  have hcn_lo_R : (16 : ℝ) * (q : ℝ) * ((q : ℝ) + 1) ^ 3 ≤
      24 * (Nat.choose n 4 : ℝ) := by
    exact_mod_cast hcn_lo_nat
  have hq6_R : (6 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq6
  have hdiff4 : ((q : ℝ) + 1) ^ 4 - ((q : ℝ) - 2) ^ 4 ≤ 12 * ((q : ℝ) + 1) ^ 3 := by
    have hmv := sub_pow_le_mul_sub_mul_pow (a := (q : ℝ) + 1) (b := (q : ℝ) - 2)
      (by linarith : (0 : ℝ) ≤ (q : ℝ) - 2) (by linarith) 4
    norm_num at hmv
    linarith
  -- Bound `ε * (24 * C(n, 4)) ≥ 1440 * (q + 1)^3`
  have h90_lt : (90 : ℝ) < ε * (q : ℝ) := by
    have h1 : (90 : ℝ) / ε < (q : ℝ) := by
      calc (90 : ℝ) / ε < (M : ℝ) := hM
        _ < ((M + 1 : ℕ) : ℝ) := by push_cast; linarith
        _ ≤ (q : ℝ) := Nat.cast_le.mpr hqM
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith
  have herr : (1440 : ℝ) * ((q : ℝ) + 1) ^ 3 ≤ ε * (24 * (Nat.choose n 4 : ℝ)) := by
    have h1 : (1440 : ℝ) * ((q : ℝ) + 1) ^ 3 ≤
        ε * (16 * (q : ℝ) * ((q : ℝ) + 1) ^ 3) := by
      have hp3 : (0 : ℝ) ≤ ((q : ℝ) + 1) ^ 3 := by positivity
      nlinarith
    have h2 : ε * (16 * (q : ℝ) * ((q : ℝ) + 1) ^ 3) ≤
        ε * (24 * (Nat.choose n 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hcn_lo_R (le_of_lt hε)
    exact le_trans h1 h2
  -- Combine: `24 * dom ≤ (17/32 + ε) * (24 * C(n, 4))`
  linarith

/-- Asymptotic upper bound `γ(F_6(S_n)) ≤ (69 / 125 + ε) C(n, 5)` for all sufficiently
large `n`, improving the best previously known `≈ 0.6722 C(n, 5)` (`0.5520 < 0.6722`). -/
theorem eventually_dominationNumber_tokenGraph_star_6_le (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (dominationNumber (tokenGraph (starGraph n) 6) : ℝ) ≤
        (69 / 125 + ε) * (Nat.choose n 5 : ℝ) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1875 / (2 * ε))
  refine ⟨max 40 (5 * (M + 1)), fun n hn => ?_⟩
  have hn40 : 40 ≤ n := le_trans (le_max_left _ _) hn
  have hnM : 5 * (M + 1) ≤ n := le_trans (le_max_right _ _) hn
  let q := n / 5
  have hq8 : 8 ≤ q := by dsimp [q]; omega
  have hqM : M + 1 ≤ q := by dsimp [q]; omega
  have hc2 : (q - 1) ^ 2 ≤ 2 * Nat.choose q 2 := by
    simpa [Nat.factorial] using pow_sub_le_factorial_mul_choose q 2
  have hc3 : (q - 2) ^ 3 ≤ 6 * Nat.choose q 3 := by
    simpa [Nat.factorial] using pow_sub_le_factorial_mul_choose q 3
  have hsav_nat : 1400 * (q - 2) ^ 5 ≤
      120 * (20 * q * (Nat.choose q 2) ^ 2 + 40 * q ^ 2 * Nat.choose q 3) := by
    have hq12 : (q - 2) ^ 2 ≤ (q - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h1 : (q - 2) ^ 5 ≤ 4 * q * (Nat.choose q 2) ^ 2 := by
      calc (q - 2) ^ 5 = (q - 2) * ((q - 2) ^ 2) ^ 2 := by ring
        _ ≤ q * (2 * Nat.choose q 2) ^ 2 :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (le_trans hq12 hc2) 2)
        _ = 4 * q * (Nat.choose q 2) ^ 2 := by ring
    have h2 : (q - 2) ^ 5 ≤ 6 * q ^ 2 * Nat.choose q 3 := by
      have hsq : (q - 2) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
      calc (q - 2) ^ 5 = (q - 2) ^ 2 * (q - 2) ^ 3 := by ring
        _ ≤ q ^ 2 * (6 * Nat.choose q 3) := Nat.mul_le_mul hsq hc3
        _ = 6 * q ^ 2 * Nat.choose q 3 := by ring
    linarith
  have hcn_up_nat : 120 * Nat.choose n 5 ≤ (5 * (q + 1)) ^ 5 := by
    have h1 : 120 * Nat.choose n 5 ≤ n ^ 5 := by
      simpa [Nat.factorial] using factorial_mul_choose_le_pow n 5
    exact le_trans h1 (Nat.pow_le_pow_left (by dsimp [q]; omega) 5)
  have hcn_lo_nat : 32 * q * (q + 1) ^ 4 ≤ 120 * Nat.choose n 5 := by
    have h1 : (n + 1 - 5) ^ 5 ≤ 120 * Nat.choose n 5 := by
      simpa [Nat.factorial] using pow_sub_le_factorial_mul_choose n 5
    have h2 : 2 * (q + 1) ≤ n + 1 - 5 := by dsimp [q]; omega
    have h3 : (2 * (q + 1)) ^ 5 ≤ (n + 1 - 5) ^ 5 := Nat.pow_le_pow_left h2 5
    have h4 : 32 * q * (q + 1) ^ 4 ≤ (2 * (q + 1)) ^ 5 := by
      have : (2 * (q + 1)) ^ 5 = 32 * (q + 1) * (q + 1) ^ 4 := by ring
      rw [this]
      nlinarith
    exact le_trans h4 (le_trans h3 h1)
  have hdom_R : (dominationNumber (tokenGraph (starGraph n) 6) : ℝ) +
      ((20 * q * (Nat.choose q 2) ^ 2 + 40 * q ^ 2 * Nat.choose q 3 : ℕ) : ℝ) ≤
      (Nat.choose n 5 : ℝ) := by
    exact_mod_cast dominationNumber_tokenGraph_star_6_add_le n
  have hsav_R : (1400 : ℝ) * ((q : ℝ) - 2) ^ 5 ≤
      120 * ((20 * q * (Nat.choose q 2) ^ 2 + 40 * q ^ 2 * Nat.choose q 3 : ℕ) : ℝ) := by
    have hcast : (((q - 2 : ℕ) : ℝ)) = (q : ℝ) - 2 := Nat.cast_sub (by omega)
    rw [← hcast]
    exact_mod_cast hsav_nat
  have hcn_up_R : (120 : ℝ) * (Nat.choose n 5 : ℝ) ≤ 3125 * ((q : ℝ) + 1) ^ 5 := by
    have h : ((120 * Nat.choose n 5 : ℕ) : ℝ) ≤ (((5 * (q + 1)) ^ 5 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hcn_up_nat
    push_cast at h
    linarith
  have hcn_lo_R : (32 : ℝ) * (q : ℝ) * ((q : ℝ) + 1) ^ 4 ≤
      120 * (Nat.choose n 5 : ℝ) := by
    exact_mod_cast hcn_lo_nat
  have hq8_R : (8 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq8
  have hdiff5 : ((q : ℝ) + 1) ^ 5 - ((q : ℝ) - 2) ^ 5 ≤ 15 * ((q : ℝ) + 1) ^ 4 := by
    have hmv := sub_pow_le_mul_sub_mul_pow (a := (q : ℝ) + 1) (b := (q : ℝ) - 2)
      (by linarith : (0 : ℝ) ≤ (q : ℝ) - 2) (by linarith) 5
    norm_num at hmv
    linarith
  have hlt : (1875 : ℝ) / 2 < ε * (q : ℝ) := by
    have h1 : (1875 : ℝ) / (2 * ε) < (q : ℝ) := by
      calc (1875 : ℝ) / (2 * ε) < (M : ℝ) := hM
        _ < ((M + 1 : ℕ) : ℝ) := by push_cast; linarith
        _ ≤ (q : ℝ) := Nat.cast_le.mpr hqM
    have h2ε : 0 < 2 * ε := by linarith
    have hmul := (div_lt_iff₀ h2ε).mp h1
    linarith
  have herr : (21000 : ℝ) * ((q : ℝ) + 1) ^ 4 ≤ ε * (120 * (Nat.choose n 5 : ℝ)) := by
    have h1 : (21000 : ℝ) * ((q : ℝ) + 1) ^ 4 ≤
        ε * (32 * (q : ℝ) * ((q : ℝ) + 1) ^ 4) := by
      have hp4 : (0 : ℝ) ≤ ((q : ℝ) + 1) ^ 4 := by positivity
      -- Notice `32 * (1875 / 2) = 30000 ≥ 21000`!
      nlinarith
    exact le_trans h1 (mul_le_mul_of_nonneg_left hcn_lo_R (le_of_lt hε))
  -- `(1 - 69/125) * 3125 = (56/125) * 3125 = 56 * 25 = 1400`!
  linarith

/-- Asymptotic upper bound `γ(F_7(S_n)) ≤ (113 / 243 + ε) C(n, 6)` for all sufficiently
large `n`, improving the best previously known `(5 / 8 + o(1)) C(n, 6)` and breaking
the `1 / 2` barrier (`113 / 243 ≈ 0.4650 < 0.5000 < 0.6250`). -/
theorem eventually_dominationNumber_tokenGraph_star_7_le (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (dominationNumber (tokenGraph (starGraph n) 7) : ℝ) ≤
        (113 / 243 + ε) * (Nat.choose n 6 : ℝ) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1170 / ε)
  refine ⟨max 36 (3 * (M + 1)), fun n hn => ?_⟩
  have hn36 : 36 ≤ n := le_trans (le_max_left _ _) hn
  have hnM : 3 * (M + 1) ≤ n := le_trans (le_max_right _ _) hn
  let q := n / 3
  have hq12 : 12 ≤ q := by dsimp [q]; omega
  have hqM : M + 1 ≤ q := by dsimp [q]; omega
  have hc3 : (q - 2) ^ 3 ≤ 6 * Nat.choose q 3 := by
    simpa [Nat.factorial] using pow_sub_le_factorial_mul_choose q 3
  have hc5 : (q - 4) ^ 5 ≤ 120 * Nat.choose q 5 := by
    simpa [Nat.factorial] using pow_sub_le_factorial_mul_choose q 5
  have hsav_nat : 390 * (q - 4) ^ 6 ≤
      720 * (15 * (Nat.choose q 3) ^ 2 + 15 * q * Nat.choose q 5) := by
    have hq34 : (q - 4) ^ 3 ≤ (q - 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h1 : (q - 4) ^ 6 ≤ 36 * (Nat.choose q 3) ^ 2 := by
      calc (q - 4) ^ 6 = ((q - 4) ^ 3) ^ 2 := by ring
        _ ≤ (6 * Nat.choose q 3) ^ 2 := Nat.pow_le_pow_left (le_trans hq34 hc3) 2
        _ = 36 * (Nat.choose q 3) ^ 2 := by ring
    have h2 : (q - 4) ^ 6 ≤ 120 * q * Nat.choose q 5 := by
      calc (q - 4) ^ 6 = (q - 4) * (q - 4) ^ 5 := by ring
        _ ≤ q * (120 * Nat.choose q 5) := Nat.mul_le_mul (by omega) hc5
        _ = 120 * q * Nat.choose q 5 := by ring
    -- `720 * 15 / 36 = 300`, `720 * 15 / 120 = 90`, `300 + 90 = 390`!
    linarith
  have hcn_up_nat : 720 * Nat.choose n 6 ≤ (3 * (q + 1)) ^ 6 := by
    have h1 : 720 * Nat.choose n 6 ≤ n ^ 6 := by
      simpa [Nat.factorial] using factorial_mul_choose_le_pow n 6
    exact le_trans h1 (Nat.pow_le_pow_left (by dsimp [q]; omega) 6)
  have hcn_lo_nat : 10 * q * (q + 1) ^ 5 ≤ 720 * Nat.choose n 6 := by
    have h1 : (n + 1 - 6) ^ 6 ≤ 720 * Nat.choose n 6 := by
      simpa [Nat.factorial] using pow_sub_le_factorial_mul_choose n 6
    -- For `q ≥ 12`, `n + 1 - 6 ≥ 3 * q - 5 ≥ 2 * (q + 1)` (`q ≥ 7`)!
    have h2 : 2 * (q + 1) ≤ n + 1 - 6 := by dsimp [q]; omega
    have h3 : (2 * (q + 1)) ^ 6 ≤ (n + 1 - 6) ^ 6 := Nat.pow_le_pow_left h2 6
    have h4 : 10 * q * (q + 1) ^ 5 ≤ (2 * (q + 1)) ^ 6 := by
      have : (2 * (q + 1)) ^ 6 = 64 * (q + 1) * (q + 1) ^ 5 := by ring
      rw [this]
      nlinarith
    exact le_trans h4 (le_trans h3 h1)
  have hdom_R : (dominationNumber (tokenGraph (starGraph n) 7) : ℝ) +
      ((15 * (Nat.choose q 3) ^ 2 + 15 * q * Nat.choose q 5 : ℕ) : ℝ) ≤
      (Nat.choose n 6 : ℝ) := by
    exact_mod_cast dominationNumber_tokenGraph_star_7_add_le n
  have hsav_R : (390 : ℝ) * ((q : ℝ) - 4) ^ 6 ≤
      720 * ((15 * (Nat.choose q 3) ^ 2 + 15 * q * Nat.choose q 5 : ℕ) : ℝ) := by
    have hcast : (((q - 4 : ℕ) : ℝ)) = (q : ℝ) - 4 := Nat.cast_sub (by omega)
    rw [← hcast]
    exact_mod_cast hsav_nat
  have hcn_up_R : (720 : ℝ) * (Nat.choose n 6 : ℝ) ≤ 729 * ((q : ℝ) + 1) ^ 6 := by
    have h : ((720 * Nat.choose n 6 : ℕ) : ℝ) ≤ (((3 * (q + 1)) ^ 6 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hcn_up_nat
    push_cast at h
    linarith
  have hcn_lo_R : (10 : ℝ) * (q : ℝ) * ((q : ℝ) + 1) ^ 5 ≤
      720 * (Nat.choose n 6 : ℝ) := by
    exact_mod_cast hcn_lo_nat
  have hq12_R : (12 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq12
  have hdiff6 : ((q : ℝ) + 1) ^ 6 - ((q : ℝ) - 4) ^ 6 ≤ 30 * ((q : ℝ) + 1) ^ 5 := by
    have hmv := sub_pow_le_mul_sub_mul_pow (a := (q : ℝ) + 1) (b := (q : ℝ) - 4)
      (by linarith : (0 : ℝ) ≤ (q : ℝ) - 4) (by linarith) 6
    norm_num at hmv
    linarith
  have hlt : (1170 : ℝ) < ε * (q : ℝ) := by
    have h1 : (1170 : ℝ) / ε < (q : ℝ) := by
      calc (1170 : ℝ) / ε < (M : ℝ) := hM
        _ < ((M + 1 : ℕ) : ℝ) := by push_cast; linarith
        _ ≤ (q : ℝ) := Nat.cast_le.mpr hqM
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith
  have herr : (11700 : ℝ) * ((q : ℝ) + 1) ^ 5 ≤ ε * (720 * (Nat.choose n 6 : ℝ)) := by
    have h1 : (11700 : ℝ) * ((q : ℝ) + 1) ^ 5 ≤
        ε * (10 * (q : ℝ) * ((q : ℝ) + 1) ^ 5) := by
      have hp5 : (0 : ℝ) ≤ ((q : ℝ) + 1) ^ 5 := by positivity
      nlinarith
    exact le_trans h1 (mul_le_mul_of_nonneg_left hcn_lo_R (le_of_lt hε))
  -- `(1 - 113/243) * 729 = (130/243) * 729 = 130 * 3 = 390`, and `390 * 30 = 11700`!
  linarith

/-- Strict sub-`1 / 2` domination density theorem for `F_7(S_n)`: for all sufficiently
large `n`, `2 * γ(F_7(S_n)) < C(n, 6)`. -/
theorem eventually_two_mul_dominationNumber_tokenGraph_star_7_lt :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      2 * dominationNumber (tokenGraph (starGraph n) 7) < Nat.choose n 6 := by
  rcases eventually_dominationNumber_tokenGraph_star_7_le (1 / 100) (by norm_num) with
    ⟨N₀, hN₀⟩
  refine ⟨max N₀ 7, fun n hn => ?_⟩
  have h1 := hN₀ n (le_trans (le_max_left _ _) hn)
  have hn6 : 6 ≤ n := by have := le_trans (le_max_right N₀ 7) hn; omega
  have hpos_nat : 0 < Nat.choose n 6 := Nat.choose_pos hn6
  have hpos_R : (0 : ℝ) < (Nat.choose n 6 : ℝ) := Nat.cast_pos.mpr hpos_nat
  -- `2 * (113 / 243 + 1 / 100) = 23086 / 24300 < 1`
  have hlt_R : (2 : ℝ) * (dominationNumber (tokenGraph (starGraph n) 7) : ℝ) <
      (Nat.choose n 6 : ℝ) := by linarith
  exact_mod_cast hlt_R

end SmallOrderRecords

end TruthMines.StarTokenGraphDomination
