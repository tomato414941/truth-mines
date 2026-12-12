import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Combinatorics.Matroid.Minor.Contract
import Mathlib.Combinatorics.Matroid.Minor.Restrict
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.Fin.Basic
import TruthMines.RotasBasisConjecture.Defs
import TruthMines.RotasBasisConjecture.Rank3Splice

/-!
# Offline Increment-3 and Online Increment-2 Common-Flag Rota Basis Theorems for Abstract Matroids

For vector spaces over fields, Ercan (`arXiv:2612.11136v1`, §5.2, Theorem 28) proved an **online,
unrestricted-last-basis** theorem: given `n - 1` linear bases adapted to a common subspace flag with
rank increments `r_s ∈ {1, 2}`, they can be placed online so that every arbitrary `n`-th basis in
every rank-preserving extension completes all `n` columns to bases (whereas increment `3` fails in
the online setting over `ℂ`).

This module establishes two complementary common-flag theorems for **arbitrary abstract matroids**
`M : Matroid α` (requiring neither field representability nor ground-set finiteness):
1. **Offline All-Bases-Adapted Common-Flag Theorem for Rank Increments `≤ 3`**
   (`common_flag_rank_increment_le3_rotas_basis`): combining `circulant_rank3_rectangular_rota`
   with `circulant_rank1_rectangular_rota`, `circulant_rank2_rectangular_rota`, and
   `minor_quotient_isBase_iff` / `isBase_iUnion_of_quotient_bases`, whenever **all** `n + 1` bases
   are adapted to a common flag with quotient rank increments `r_s ∈ {1, 2, 3}`, they admit an
   offset-shifted circulant Rota decomposition (with explicit specializations at `5 = 3 + 2`,
   `7 = 3 + 2 + 2`, `7 = 3 + 3 + 1`, and `9 = 3 + 3 + 3`).
2. **Online Abstract-Matroid Common-Flag Theorem for Rank Increments `≤ 2`**
   (`online_common_flag_rank_increment_le2_rotas_basis`): extending Ercan's Theorem 28 from linear
   spaces over fields to **all** abstract matroids `M₀ : Matroid α`, any `m + 1` bases adapted to a
   common flag with increments `r_s ∈ {1, 2}` admit a single online placement `σ_init` accepting
   **every** unconstrained `(m + 2)`-nd basis `B_last` in **every** rank-preserving matroid
   extension `M` (`M ↾ F_k = M₀ ↾ F_k`).
-/

set_option autoImplicit false

namespace TruthMines.RotasBasisConjecture

open Matroid

/-! ## Section 1: Cyclic Modular Arithmetic on `Fin (n + 1)` -/

lemma cycSub_add_mod {n : ℕ} (x : Fin (n + 1)) (m : ℕ) :
    ((cycSub x m).1 + m) % (n + 1) = x.1 := by
  dsimp [cycSub]
  have hr : m % (n + 1) < n + 1 := Nat.mod_lt m (Nat.succ_pos n)
  rw [Nat.add_mod, Nat.mod_mod]
  have hcancel : (x.1 + (n + 1) - m % (n + 1)) % (n + 1) + m % (n + 1) ≡
      (x.1 + (n + 1) - m % (n + 1)) + m % (n + 1) [MOD (n + 1)] :=
    (Nat.mod_modEq _ (n + 1)).add_right _
  rw [hcancel]
  have hsum : x.1 + (n + 1) - m % (n + 1) + m % (n + 1) = x.1 + (n + 1) := by omega
  rw [hsum, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt x.2

lemma fin_eq_of_add_mod_eq {n : ℕ} {y z : Fin (n + 1)} {m : ℕ}
    (h : (y.1 + m) % (n + 1) = (z.1 + m) % (n + 1)) : y = z := by
  ext
  let c := (n + 1) - m % (n + 1)
  have hr : m % (n + 1) < n + 1 := Nat.mod_lt m (Nat.succ_pos n)
  have key : ∀ u : Fin (n + 1), ((u.1 + m) % (n + 1) + c) % (n + 1) = u.1 := by
    intro u
    have hmod : ((u.1 + m) % (n + 1) + c) % (n + 1) = (u.1 + m + c) % (n + 1) :=
      (Nat.mod_modEq (u.1 + m) (n + 1)).add_right c
    rw [hmod]
    have hsplit : (n + 1) * (m / (n + 1)) + m % (n + 1) = m := Nat.div_add_mod m (n + 1)
    have hmc : m % (n + 1) + c = n + 1 := by dsimp [c]; omega
    calc (u.1 + m + c) % (n + 1)
        = (u.1 + ((n + 1) * (m / (n + 1)) + (m % (n + 1) + c))) % (n + 1) := by
            congr 1; omega
      _ = (u.1 + (n + 1) * (m / (n + 1) + 1)) % (n + 1) := by
            rw [hmc]; ring_nf
      _ = u.1 % (n + 1) := Nat.add_mul_mod_self_left u.1 (n + 1) (m / (n + 1) + 1)
      _ = u.1 := Nat.mod_eq_of_lt u.2
  rw [← key y, h, key z]

lemma cycSub_zero_eq {n : ℕ} (j : Fin (n + 1)) : cycSub j 0 = j := by
  apply fin_eq_of_add_mod_eq (m := 0)
  have h0 := cycSub_add_mod j 0
  simp only [Nat.add_zero] at h0 ⊢
  rw [h0, Nat.mod_eq_of_lt j.2]

lemma cycSub_cycSub {n : ℕ} (j : Fin (n + 1)) (a b : ℕ) :
    cycSub (cycSub j a) b = cycSub j (a + b) := by
  apply fin_eq_of_add_mod_eq (m := a + b)
  rw [cycSub_add_mod j (a + b)]
  have h1 : (cycSub (cycSub j a) b).1 + (a + b) = ((cycSub (cycSub j a) b).1 + b) + a := by omega
  rw [h1]
  have h2 : (((cycSub (cycSub j a) b).1 + b) + a) % (n + 1) =
      (((cycSub (cycSub j a) b).1 + b) % (n + 1) + a) % (n + 1) :=
    ((Nat.mod_modEq _ (n + 1)).add_right a).symm
  rw [h2, cycSub_add_mod (cycSub j a) b, cycSub_add_mod j a]

/-- For fixed `i : Fin (n + 1)`, cyclic difference `j ↦ (j - i) mod (n + 1)` is a permutation
of `Fin (n + 1)`. -/
def cycDiffEquiv {n : ℕ} (i : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) where
  toFun j := cycSub j i.1
  invFun d := ⟨(d.1 + i.1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  left_inv j := by
    ext
    exact cycSub_add_mod j i.1
  right_inv d := by
    apply fin_eq_of_add_mod_eq (m := i.1)
    rw [cycSub_add_mod]

lemma cycSub_of_cycDiffEquiv {n : ℕ} (i j : Fin (n + 1)) :
    cycSub j (cycDiffEquiv i j).1 = i := by
  let d := cycDiffEquiv i j
  apply fin_eq_of_add_mod_eq (m := d.1)
  rw [cycSub_add_mod j d.1]
  have hd : (d.1 + i.1) % (n + 1) = j.1 := cycSub_add_mod j i.1
  rw [Nat.add_comm i.1 d.1]
  exact hd.symm

lemma cycDiffEquiv_cycSub {n : ℕ} (j d : Fin (n + 1)) :
    cycDiffEquiv (cycSub j d.1) j = d := by
  change cycSub j (cycSub j d.1).1 = d
  apply fin_eq_of_add_mod_eq (m := (cycSub j d.1).1)
  rw [cycSub_add_mod j (cycSub j d.1).1, Nat.add_comm d.1, cycSub_add_mod j d.1]

/-! ## Section 2: Rank-1 and Rank-2 All-Length Circulant Rectangular Rota Decompositions -/

/-- **All-Length Circulant Rank-1 Rectangular Rota Decomposition**. -/
theorem circulant_rank1_rectangular_rota {α : Type*} (M : Matroid α) :
    ∀ n : ℕ, HasCirculantBandDecomposition M 1 n := by
  intro n A hA
  refine ⟨fun _ => Equiv.refl (Fin 1), fun j => ?_⟩
  have hfun : (fun s : Fin 1 => A (cycSub j s.1) ((Equiv.refl (Fin 1)) s)) = A j := by
    funext s
    have hs : s = 0 := Subsingleton.elim s 0
    subst hs
    change A (cycSub j 0) 0 = A j 0
    rw [cycSub_zero_eq]
  rw [hfun]
  exact hA j

/-- Two distinct elements forming a `2`-element base of `M`. -/
def IsBasePair {α : Type*} (M : Matroid α) (x y : α) : Prop :=
  x ≠ y ∧ M.IsBase ({x, y} : Set α)

lemma isBasePair_symm {α : Type*} {M : Matroid α} {x y : α} (h : IsBasePair M x y) :
    IsBasePair M y x := by
  have hset : ({y, x} : Set α) = {x, y} := by
    ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  exact ⟨h.1.symm, hset ▸ h.2⟩

lemma isBasePair_of_indep {α : Type*} {M : Matroid α} {a b x y : α}
    (h0 : IsBasePair M a b) (hxy : x ≠ y) (hI : M.Indep ({x, y} : Set α)) :
    IsBasePair M x y := by
  obtain ⟨B, hB, hsub⟩ := hI.exists_isBase_superset
  have hfin0 : ({a, b} : Set α).Finite := by simp
  have hfinB : B.Finite := h0.2.finite_of_finite hfin0 hB
  have hcardB : B.ncard = ({a, b} : Set α).ncard := hB.ncard_eq_ncard_of_isBase h0.2
  rw [ncard_pair_eq h0.1] at hcardB
  have heq : ({x, y} : Set α) = B :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [hcardB, ncard_pair_eq hxy]) hfinB
  exact ⟨hxy, heq ▸ hB⟩

lemma not_isBase_singleton_of_pair {α : Type*} {M : Matroid α} {a b x : α}
    (h0 : IsBasePair M a b) : ¬M.IsBase ({x} : Set α) := by
  intro hB
  have hcard : ({x} : Set α).ncard = ({a, b} : Set α).ncard := hB.ncard_eq_ncard_of_isBase h0.2
  rw [Set.ncard_singleton, ncard_pair_eq h0.1] at hcard
  omega

lemma indep_singleton_of_isBasePair {α : Type*} {M : Matroid α} {x y : α}
    (h : IsBasePair M x y) : M.Indep ({x} : Set α) ∧ M.Indep ({y} : Set α) :=
  ⟨h.2.indep.subset (by intro t ht; simp at ht ⊢; left; exact ht),
   h.2.indep.subset (by intro t ht; simp at ht ⊢; right; exact ht)⟩

lemma exists_isBasePair_of_indep_singleton {α : Type*} {M : Matroid α} {d0 d1 x : α}
    (hD : IsBasePair M d0 d1) (hx : M.Indep ({x} : Set α)) :
    IsBasePair M x d0 ∨ IsBasePair M x d1 := by
  obtain ⟨e, hemem, heI⟩ :=
    hx.exists_insert_of_not_isBase (not_isBase_singleton_of_pair hD) hD.2
  rcases hemem with ⟨heB, henot⟩
  have hex : e ≠ x := by simpa using henot
  have hpair : IsBasePair M x e := isBasePair_symm (isBasePair_of_indep hD hex heI)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heB
  rcases heB with rfl | rfl
  · exact Or.inl hpair
  · exact Or.inr hpair

/-- **Rank-2 Radius-0 One-Step Splice Theorem**:
Given any two `2`-element bases `(u, v)` and `(d₀, d₁)` of `M`, either `(d₀, v)` and `(u, d₁)` are
both bases, or `(d₁, v)` and `(u, d₀)` are both bases. -/
theorem rank2_1step_splice {α : Type*} {M : Matroid α} {u v d0 d1 : α}
    (huv : IsBasePair M u v) (hD : IsBasePair M d0 d1) :
    (IsBasePair M d0 v ∧ IsBasePair M u d1) ∨
    (IsBasePair M d1 v ∧ IsBasePair M u d0) := by
  classical
  have ⟨hu, hv⟩ := indep_singleton_of_isBasePair huv
  have ⟨hd0, hd1⟩ := indep_singleton_of_isBasePair hD
  by_cases h1 : IsBasePair M d0 v
  · by_cases h2 : IsBasePair M u d1
    · exact Or.inl ⟨h1, h2⟩
    · have hud0 : IsBasePair M u d0 := by
        rcases exists_isBasePair_of_indep_singleton hD hu with h | h
        · exact h
        · exact (h2 h).elim
      have hd1v : IsBasePair M d1 v := by
        rcases exists_isBasePair_of_indep_singleton huv hd1 with h | h
        · exact (h2 (isBasePair_symm h)).elim
        · exact h
      exact Or.inr ⟨hd1v, hud0⟩
  · have hd1v : IsBasePair M d1 v := by
      rcases exists_isBasePair_of_indep_singleton hD hv with h | h
      · exact (h1 (isBasePair_symm h)).elim
      · exact isBasePair_symm h
    have hud0 : IsBasePair M u d0 := by
      rcases exists_isBasePair_of_indep_singleton huv hd0 with h | h
      · exact isBasePair_symm h
      · exact (h1 h).elim
    exact Or.inr ⟨hd1v, hud0⟩

lemma isBasePair_iff_fin2 {α : Type*} {M : Matroid α} (f : Fin 2 → α) :
    (Function.Injective f ∧ M.IsBase (Set.range f)) ↔ IsBasePair M (f 0) (f 1) := by
  have hrange : Set.range f = ({f 0, f 1} : Set α) := by
    ext t
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> tauto
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [hrange]
  constructor
  · rintro ⟨hinj, hB⟩
    exact ⟨fun h => absurd (hinj h) (by decide), hB⟩
  · rintro ⟨hne, hB⟩
    refine ⟨?_, hB⟩
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hne hij).elim
    · exact (hne hij.symm).elim
    · rfl

/-- **All-Length Circulant Rank-2 Rectangular Rota Decomposition**:
Every rank-2 matroid `M : Matroid α` admits a circulant diagonal basis decomposition for any number
of `2`-element bases. -/
theorem circulant_rank2_rectangular_rota {α : Type*} (M : Matroid α) :
    ∀ n : ℕ, HasCirculantBandDecomposition M 2 n
  | 0 => by
    intro A hA
    refine ⟨fun _ => Equiv.refl (Fin 2), fun j => ?_⟩
    have hj : j = 0 := Fin.ext (by omega)
    subst hj
    have hcyc : ∀ s : Fin 2, cycSub (0 : Fin 1) s.1 = 0 := fun _ => Fin.ext (by omega)
    simpa [hcyc] using hA 0
  | N + 1 => by
    intro A hA
    obtain ⟨π', hπ'⟩ :=
      circulant_rank2_rectangular_rota M N (fun i => A i.castSucc) (fun i => hA i.castSucc)
    let a' : Fin (N + 1) → Fin 2 → α := fun i s => A i.castSucc (π' i s)
    have ha'_def : ∀ (k : ℕ) (hk : k < N + 1) (s : Fin 2),
        a' ⟨k, hk⟩ s = A ⟨k, by omega⟩ (π' ⟨k, hk⟩ s) := fun _ _ _ => rfl
    have hw : ∀ j : Fin (N + 1), IsBasePair M (a' (cycSub j 0) 0) (a' (cycSub j 1) 1) :=
      fun j => (isBasePair_iff_fin2 _).mp (hπ' j)
    have hc0_0 : cycSub (0 : Fin (N + 1)) 0 = 0 := cycSub_zero_eq 0
    have hc0_1 : cycSub (0 : Fin (N + 1)) 1 = ⟨N, by omega⟩ := by
      ext; dsimp [cycSub]
      by_cases hN : N = 0
      · subst hN; simp
      · rw [Nat.mod_eq_of_lt (by omega : 1 < N + 1)]
        have h1 : 0 + (N + 1) - 1 = N := by omega
        rw [h1, Nat.mod_eq_of_lt (by omega)]
    have huv : IsBasePair M (a' 0 0) (a' ⟨N, by omega⟩ 1) := by
      have h := hw 0; rwa [hc0_0, hc0_1] at h
    let D : Fin 2 → α := A (Fin.last (N + 1))
    have hD : IsBasePair M (D 0) (D 1) := (isBasePair_iff_fin2 D).mp (hA (Fin.last (N + 1)))
    have hsplice : ∃ σ : Equiv.Perm (Fin 2),
        IsBasePair M (D (σ 0)) (a' ⟨N, by omega⟩ 1) ∧ IsBasePair M (a' 0 0) (D (σ 1)) := by
      rcases rank2_1step_splice huv hD with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨Equiv.refl (Fin 2), h1, h2⟩
      · refine ⟨Equiv.swap 0 1, ?_, ?_⟩
        · simpa [show (Equiv.swap (0 : Fin 2) 1) 0 = 1 by decide] using h1
        · simpa [show (Equiv.swap (0 : Fin 2) 1) 1 = 0 by decide] using h2
    rcases hsplice with ⟨σ, h_last, h_zero⟩
    let π : Fin (N + 2) → Equiv.Perm (Fin 2) := fun i =>
      if hi : i.1 = N + 1 then σ else π' ⟨i.1, by omega⟩
    refine ⟨π, fun j => ?_⟩
    rw [isBasePair_iff_fin2]
    change IsBasePair M (A (cycSub j 0) (π (cycSub j 0) 0)) (A (cycSub j 1) (π (cycSub j 1) 1))
    rw [cycSub_zero_eq]
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = 0 := Fin.ext hj0
      subst hj_eq
      have hc1 : cycSub (0 : Fin (N + 2)) 1 = ⟨N + 1, by omega⟩ := by
        ext; dsimp [cycSub]
        rw [Nat.mod_eq_of_lt (by omega : 1 < N + 2)]
        have h1 : 0 + (N + 2) - 1 = N + 1 := by omega
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      rw [hc1]
      have hp0 : A 0 (π 0 0) = a' 0 0 := by
        have h0_ne : ¬((0 : Fin (N + 2)).1 = N + 1) := by
          change ¬(0 % (N + 2) = N + 1); rw [Nat.zero_mod]; omega
        dsimp only [π, a']
        rw [dif_neg h0_ne]
        rfl
      have hp1 : A ⟨N + 1, by omega⟩ (π ⟨N + 1, by omega⟩ 1) = D (σ 1) := by
        dsimp only [π, D, Fin.last]; rw [dif_pos rfl]
      rw [hp0, hp1]
      exact h_zero
    · by_cases hj_last : j.1 = N + 1
      · let jl : Fin (N + 2) := ⟨N + 1, by omega⟩
        have hj_eq : j = jl := Fin.ext hj_last
        rw [hj_eq]
        have hc1 : cycSub jl 1 = ⟨N, by omega⟩ := by
          ext; dsimp [cycSub, jl]
          rw [Nat.mod_eq_of_lt (by omega : 1 < N + 2)]
          have h1 : (N + 1) + (N + 2) - 1 = N + (N + 2) := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hc1]
        have hp0 : A jl (π jl 0) = D (σ 0) := by
          dsimp only [π, D, Fin.last, jl]; rw [dif_pos rfl]
        have hp1 : A ⟨N, by omega⟩ (π ⟨N, by omega⟩ 1) = a' ⟨N, by omega⟩ 1 := by
          rw [ha'_def]; dsimp only [π]; rw [dif_neg (by omega)]
        rw [hp0, hp1]
        exact h_last
      · have hj_ge1 : 1 ≤ j.1 := by omega
        have hj_leN : j.1 ≤ N := by omega
        let j' : Fin (N + 1) := ⟨j.1, by omega⟩
        have hc1 : cycSub j 1 = ⟨j.1 - 1, by omega⟩ := by
          ext; dsimp [cycSub]
          rw [Nat.mod_eq_of_lt (by omega : 1 < N + 2)]
          have h1 : j.1 + (N + 2) - 1 = (j.1 - 1) + (N + 2) := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hc1' : cycSub j' 1 = ⟨j.1 - 1, by omega⟩ := by
          ext; dsimp [cycSub, j']
          rw [Nat.mod_eq_of_lt (by omega : 1 < N + 1)]
          have h1 : j.1 + (N + 1) - 1 = (j.1 - 1) + (N + 1) := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hmid := hw j'
        rw [cycSub_zero_eq, hc1'] at hmid
        rw [hc1]
        have heq0 : A j (π j 0) = a' j' 0 := by
          dsimp [j']; rw [ha'_def]; dsimp [π]; rw [dif_neg hj_last]
        have heq1 : A ⟨j.1 - 1, by omega⟩ (π ⟨j.1 - 1, by omega⟩ 1) = a' ⟨j.1 - 1, by omega⟩ 1 := by
          rw [ha'_def]; dsimp [π]; rw [dif_neg (by omega)]
        rw [heq0, heq1]
        exact hmid

/-- **Unified Circulant Band Dispatcher for Rank Increments `r ∈ {1, 2, 3}`**:
Every matroid `Q : Matroid α` and rank increment `1 ≤ r ≤ 3` admits an all-length circulant band
decomposition `HasCirculantBandDecomposition Q r n`. -/
theorem circulant_rank_le3_rectangular_rota {α : Type*} (Q : Matroid α)
    {r : ℕ} (hr1 : 1 ≤ r) (hr3 : r ≤ 3) (n : ℕ) :
    HasCirculantBandDecomposition Q r n := by
  have hr : r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr with rfl | rfl | rfl
  · exact circulant_rank1_rectangular_rota Q n
  · exact circulant_rank2_rectangular_rota Q n
  · exact circulant_rank3_rectangular_rota Q n

/-! ## Section 3: Exact Minor-Quotient Basis Splitting and Gluing Calculus -/

/-- **Exact Minor-Quotient Basis Gluing Equivalence**:
For any matroid `N : Matroid α`, any subset `X : Set α`, and any base `I` of `N ↾ X`, a set `J` is
a base of the contraction `N ／ X` if and only if `J ∪ I` is a base of `N` and `Disjoint X J`. -/
theorem minor_quotient_isBase_iff {α : Type*} {N : Matroid α} {X I J : Set α}
    (hI : (N ↾ X).IsBase I) :
    (N ／ X).IsBase J ↔ N.IsBase (J ∪ I) ∧ Disjoint X J := by
  have hIb : N.IsBasis' I X := Matroid.isBase_restrict_iff'.mp hI
  constructor
  · intro hJ
    obtain ⟨hJI_ind, hdj⟩ := hIb.contract_indep_iff.mp hJ.indep
    refine ⟨hJI_ind.isBase_of_maximal (fun K hK hJIK => ?_), hdj⟩
    have hKX : K ∩ X = I := hIb.inter_eq_of_subset_indep (Set.subset_union_right.trans hJIK) hK
    have hdj_K : Disjoint X (K \ I) := by
      rw [Set.disjoint_left]
      intro e heX heKI
      have heI : e ∈ I := hKX ▸ ⟨heKI.1, heX⟩
      exact heKI.2 heI
    have hKI_union : (K \ I) ∪ I = K :=
      Set.diff_union_of_subset (Set.subset_union_right.trans hJIK)
    have hKI_ind : (N ／ X).Indep (K \ I) :=
      hIb.contract_indep_iff.mpr ⟨hKI_union.symm ▸ hK, hdj_K⟩
    have hdj_JI : Disjoint J I := hdj.symm.mono_right hIb.subset
    have hJ_sub : J ⊆ K \ I :=
      Set.subset_diff.mpr ⟨Set.subset_union_left.trans hJIK, hdj_JI⟩
    have hJ_eq : J = K \ I := hJ.eq_of_subset_indep hKI_ind hJ_sub
    rw [hJ_eq, hKI_union]
  · rintro ⟨hB, hdj⟩
    have hJ_ind : (N ／ X).Indep J := hIb.contract_indep_iff.mpr ⟨hB.indep, hdj⟩
    refine hJ_ind.isBase_of_maximal (fun J' hJ' hJJ' => ?_)
    obtain ⟨hJ'I_ind, hdj'⟩ := hIb.contract_indep_iff.mp hJ'
    have h_union_eq : J ∪ I = J' ∪ I :=
      hB.eq_of_subset_indep hJ'I_ind (Set.union_subset_union_left I hJJ')
    ext e
    refine ⟨fun he => hJJ' he, fun he' => ?_⟩
    have he_u : e ∈ J ∪ I := h_union_eq.symm ▸ Or.inl he'
    rcases he_u with heJ | heI
    · exact heJ
    · exact (Set.disjoint_left.mp hdj' (hIb.subset heI) he').elim

/-- **Minor-Quotient Basis Splitting**:
If `X ⊆ Y`, `B` is a base of `M ↾ Y`, and `B ∩ X` is a base of `M ↾ X`, then `B \ X` is a base of
the flag quotient `(M ↾ Y) ／ X`. -/
theorem restrict_minor_splitting {α : Type*} {M : Matroid α} {X Y B : Set α}
    (hXY : X ⊆ Y) (hBY : (M ↾ Y).IsBase B) (hBX : (M ↾ X).IsBase (B ∩ X)) :
    ((M ↾ Y) ／ X).IsBase (B \ X) := by
  have hBX' : ((M ↾ Y) ↾ X).IsBase (B ∩ X) := by
    rwa [M.restrict_restrict_eq hXY]
  rw [minor_quotient_isBase_iff hBX']
  refine ⟨?_, Set.disjoint_sdiff_right⟩
  rwa [Set.diff_union_inter]

lemma isBase_of_restrict_isBase_of_isBase_subset {α : Type*} {M : Matroid α} {Y B0 C : Set α}
    (hB0 : M.IsBase B0) (hB0Y : B0 ⊆ Y) (hC : (M ↾ Y).IsBase C) : M.IsBase C := by
  have hCY : M.IsBasis' C Y := Matroid.isBase_restrict_iff'.mp hC
  by_contra hnot
  obtain ⟨e, ⟨heB0, henotC⟩, heI⟩ := hCY.indep.exists_insert_of_not_isBase hnot hB0
  have heY : insert e C ⊆ Y := Set.insert_subset (hB0Y heB0) hCY.subset
  have he_rest : (M ↾ Y).Indep (insert e C) := heI.indep_restrict_of_subset heY
  have heq : C = insert e C := hC.eq_of_subset_indep he_rest (Set.subset_insert e C)
  have heC : e ∈ C := heq.symm ▸ Set.mem_insert e C
  exact henotC heC

lemma restrict_isBase_of_eq_empty {α : Type*} (M : Matroid α) {X : Set α} (hX : X = ∅) :
    (M ↾ X).IsBase ∅ := by
  subst hX
  exact (Matroid.empty_indep (M ↾ (∅ : Set α))).isBase_of_maximal
    (fun K hK _ => Set.Subset.antisymm (Set.empty_subset K) hK.subset_ground)

lemma flag_mono_le {α : Type*} {k : ℕ} {F : Fin (k + 1) → Set α}
    (hmono : ∀ s : Fin k, F s.castSucc ⊆ F s.succ) :
    ∀ {a b : Fin (k + 1)}, a.1 ≤ b.1 → F a ⊆ F b := by
  have hstep : ∀ (d a : ℕ) (had : a + d < k + 1),
      F ⟨a, by omega⟩ ⊆ F ⟨a + d, had⟩ := by
    intro d
    induction d with
    | zero => intro a had; exact Set.Subset.rfl
    | succ d ih =>
      intro a had
      have h1 : F ⟨a, by omega⟩ ⊆ F ⟨a + d, by omega⟩ := ih a (by omega)
      have h2 : F (⟨a + d, by omega⟩ : Fin k).castSucc ⊆ F (⟨a + d, by omega⟩ : Fin k).succ :=
        hmono ⟨a + d, by omega⟩
      exact h1.trans h2
  intro a b hab
  have heq : b = ⟨a.1 + (b.1 - a.1), by omega⟩ := Fin.ext (by dsimp; omega)
  rw [heq]
  exact hstep (b.1 - a.1) a.1 (by omega)

/-- **Multi-Step Flag Minor-Quotient Gluing Theorem**:
Given a monotone chain `∅ = F_0 ⊆ F_1 ⊆ ⋯ ⊆ F_k` containing at least one base `B₀ ⊆ F_k` of `M`,
if `C_s` is a base of `(M ↾ F_{s+1}) ／ F_s` for every `s ∈ Fin k`, then the sets `C_s` are
pairwise disjoint and their union `⋃ s, C_s` is a base of `M`. -/
theorem isBase_iUnion_of_quotient_bases {α : Type*} {M : Matroid α} {k : ℕ}
    {F : Fin (k + 1) → Set α} (hF0 : F 0 = ∅)
    (hF_mono : ∀ s : Fin k, F s.castSucc ⊆ F s.succ)
    {B0 : Set α} (hB0 : M.IsBase B0) (hB0F : B0 ⊆ F (Fin.last k))
    {C : Fin k → Set α}
    (hC : ∀ s : Fin k, ((M ↾ F s.succ) ／ F s.castSucc).IsBase (C s)) :
    (∀ s1 s2 : Fin k, s1 ≠ s2 → Disjoint (C s1) (C s2)) ∧
    M.IsBase (⋃ s : Fin k, C s) := by
  have hC_sub : ∀ s : Fin k, C s ⊆ F s.succ \ F s.castSucc := by
    intro s
    have hss := (hC s).subset_ground
    simpa [Matroid.contract_ground, Matroid.restrict_ground_eq] using hss
  refine ⟨?_, ?_⟩
  · intro s1 s2 hne
    rw [Set.disjoint_left]
    intro e he1 he2
    have hlt_or : s1.1 < s2.1 ∨ s2.1 < s1.1 := by
      have : s1.1 ≠ s2.1 := fun h => hne (Fin.ext h)
      omega
    rcases hlt_or with h12 | h21
    · have hsub : F s1.succ ⊆ F s2.castSucc := flag_mono_le hF_mono (by change s1.1 + 1 ≤ s2.1; omega)
      exact (hC_sub s2 he2).2 (hsub (hC_sub s1 he1).1)
    · have hsub : F s2.succ ⊆ F s1.castSucc := flag_mono_le hF_mono (by change s2.1 + 1 ≤ s1.1; omega)
      exact (hC_sub s1 he1).2 (hsub (hC_sub s2 he2).1)
  · have hpref : ∀ (m : ℕ) (hm : m ≤ k),
        (M ↾ F ⟨m, by omega⟩).IsBase (⋃ (s : Fin k) (_ : s.1 < m), C s) := by
      intro m
      induction m with
      | zero =>
        intro hm
        have hemp : (⋃ (s : Fin k) (_ : s.1 < 0), C s) = ∅ := by ext x; simp
        rw [hemp]
        have hFzero : F ⟨0, by omega⟩ = ∅ := hF0
        exact restrict_isBase_of_eq_empty M hFzero
      | succ m ih =>
        intro hm
        let s0 : Fin k := ⟨m, by omega⟩
        have hprev : (M ↾ F s0.castSucc).IsBase (⋃ (s : Fin k) (_ : s.1 < m), C s) :=
          ih (by omega)
        have hprev' : ((M ↾ F s0.succ) ↾ F s0.castSucc).IsBase
            (⋃ (s : Fin k) (_ : s.1 < m), C s) := by
          rwa [M.restrict_restrict_eq (hF_mono s0)]
        have hstep := ((minor_quotient_isBase_iff hprev').mp (hC s0)).1
        have hunion : C s0 ∪ (⋃ (s : Fin k) (_ : s.1 < m), C s) =
            (⋃ (s : Fin k) (_ : s.1 < m + 1), C s) := by
          ext x
          simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
          constructor
          · rintro (hx0 | ⟨s, hs, hxs⟩)
            · exact ⟨s0, by dsimp [s0]; omega, hx0⟩
            · exact ⟨s, by omega, hxs⟩
          · rintro ⟨s, hs, hxs⟩
            by_cases hsm : s.1 = m
            · left; have : s = s0 := Fin.ext hsm; rwa [← this]
            · right; exact ⟨s, by omega, hxs⟩
        rw [hunion] at hstep
        exact hstep
    have hfull := hpref k (le_refl k)
    have hall : (⋃ (s : Fin k) (_ : s.1 < k), C s) = ⋃ s : Fin k, C s := by
      ext x; simp only [Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨s, _, hx⟩ => ⟨s, hx⟩, fun ⟨s, hx⟩ => ⟨s, s.2, hx⟩⟩
    rw [hall] at hfull
    exact isBase_of_restrict_isBase_of_isBase_subset hB0 hB0F hfull

/-! ## Section 4: Contiguous Block Partitions and the Common-Flag Rota Basis Theorem -/

/-- A contiguous additive decomposition of `Fin (n + 1)` into `k` blocks of widths `r : Fin k → ℕ`
with cumulative prefix offsets `offset : Fin k → ℕ`. -/
structure ContiguousBlockDecomp (k : ℕ) (r : Fin k → ℕ) (n : ℕ) where
  offset : Fin k → ℕ
  equiv : (Σ s : Fin k, Fin (r s)) ≃ Fin (n + 1)
  val_equiv : ∀ (s : Fin k) (u : Fin (r s)), (equiv ⟨s, u⟩).1 = offset s + u.1

/-- One-block decomposition for `k = 1` and width `r 0 = n + 1`. -/
def ContiguousBlockDecomp.single (n : ℕ) :
    ContiguousBlockDecomp 1 (![n + 1]) n where
  offset := ![0]
  equiv :=
    { toFun := fun p => Fin.cast (by
        have hp : p.1 = 0 := Subsingleton.elim p.1 0
        rw [hp]; rfl) p.2
      invFun := fun x => ⟨0, x⟩
      left_inv := fun ⟨s, u⟩ => by
        have hs : s = 0 := Subsingleton.elim s 0
        subst hs
        rfl
      right_inv := fun _ => rfl }
  val_equiv := fun s u => by
    have hs : s = 0 := Subsingleton.elim s 0
    subst hs
    change u.1 = 0 + u.1
    omega

/-- Sigma splitting equivalence `(Σ s : Fin (k + 1), Fin (Fin.snoc r d s)) ≃ (Σ s : Fin k, Fin (r s)) ⊕ Fin d`. -/
def splitSnocSigma {k : ℕ} (r : Fin k → ℕ) (d : ℕ) :
    (Σ s : Fin (k + 1), Fin (Fin.snoc (α := fun _ => ℕ) r d s)) ≃
      (Σ s : Fin k, Fin (r s)) ⊕ Fin d where
  toFun p :=
    if h : p.1.1 < k then
      let s' : Fin k := ⟨p.1.1, h⟩
      Sum.inl ⟨s', Fin.cast (by
        have hs : p.1 = s'.castSucc := Fin.ext rfl
        rw [hs]; simp) p.2⟩
    else
      Sum.inr (Fin.cast (by
        have hs : p.1 = Fin.last k := Fin.ext (by dsimp [Fin.last]; omega)
        rw [hs]; simp) p.2)
  invFun x :=
    match x with
    | Sum.inl p => ⟨p.1.castSucc, Fin.cast (by simp) p.2⟩
    | Sum.inr u => ⟨Fin.last k, Fin.cast (by simp) u⟩
  left_inv := fun ⟨s, u⟩ => by
    by_cases h : s.1 < k
    · let s' : Fin k := ⟨s.1, h⟩
      have hs : s = s'.castSucc := Fin.ext rfl
      revert u; rw [hs]; intro u
      dsimp only [Fin.coe_castSucc]
      rw [dif_pos s'.2]
      rfl
    · have hs : s = Fin.last k := Fin.ext (by dsimp [Fin.last]; omega)
      revert u; rw [hs]; intro u
      dsimp only [Fin.val_last]
      rw [dif_neg (Nat.lt_irrefl k)]
      simp
  right_inv x := by
    cases x with
    | inl p =>
      rcases p with ⟨s, u⟩
      dsimp only [Fin.coe_castSucc]
      rw [dif_pos s.2]
      rfl
    | inr u =>
      dsimp only [Fin.val_last]
      rw [dif_neg (Nat.lt_irrefl k)]
      simp

/-- Append a block of width `d` to an existing `ContiguousBlockDecomp k r m`. -/
def ContiguousBlockDecomp.snoc {k m : ℕ} {r : Fin k → ℕ}
    (D : ContiguousBlockDecomp k r m) (d : ℕ) :
    ContiguousBlockDecomp (k + 1) (Fin.snoc (α := fun _ => ℕ) r d) (m + d) where
  offset := Fin.snoc (α := fun _ => ℕ) D.offset (m + 1)
  equiv :=
    (splitSnocSigma r d).trans ((Equiv.sumCongr D.equiv (Equiv.refl (Fin d))).trans
      (finSumFinEquiv.trans (finCongr (show (m + 1) + d = (m + d) + 1 by omega))))
  val_equiv := fun s => by
    by_cases h : s.1 < k
    · let s' : Fin k := ⟨s.1, h⟩
      have hs : s = s'.castSucc := Fin.ext rfl
      rw [hs]
      intro u
      simp [splitSnocSigma, s'.2, D.val_equiv]
    · have hs : s = Fin.last k := Fin.ext (by dsimp [Fin.last]; omega)
      rw [hs]
      intro u
      simp [splitSnocSigma]

/-- **Offline All-Bases-Adapted Common-Flag Rota's Basis Theorem for Rank Increments `≤ 3`**
(contrast with the online `(m + 1)`-adapted increment-`≤ 2` theorem
`online_common_flag_rank_increment_le2_rotas_basis` in Section 6, where the last basis is
unconstrained):
Let `M : Matroid α` be equipped with a `k`-step flag `∅ = F_0 ⊆ F_1 ⊆ ⋯ ⊆ F_k`, a contiguous
block decomposition `D : ContiguousBlockDecomp k r n` of `Fin (n + 1)` into increments
`r : Fin k → ℕ` with `1 ≤ r s ≤ 3` for every `s`, and `n + 1` bases `B : Fin (n + 1) → Fin (n + 1) → α`
of `M` adapted to the flag (meaning for every row `i` and step `s`, the block
`u ↦ B i (D.equiv ⟨s, u⟩)` is an injective base of the flag minor quotient `(M ↾ F_{s+1}) ／ F_s`).
Then `B` admits a full `(n + 1) × (n + 1)` Rota transversal basis decomposition in `M`, partitioned
into `k` offset-shifted circulant diagonal bands. -/
theorem common_flag_rank_increment_le3_rotas_basis {α : Type*} (M : Matroid α)
    {k n : ℕ} {r : Fin k → ℕ} (D : ContiguousBlockDecomp k r n)
    (hr : ∀ s : Fin k, 1 ≤ r s ∧ r s ≤ 3)
    {F : Fin (k + 1) → Set α} (hF0 : F 0 = ∅)
    (hF_mono : ∀ s : Fin k, F s.castSucc ⊆ F s.succ)
    (B : Fin (n + 1) → Fin (n + 1) → α)
    (hB0 : M.IsBase (Set.range (B 0)))
    (hB0_sub : Set.range (B 0) ⊆ F (Fin.last k))
    (hAdapt : ∀ (i : Fin (n + 1)) (s : Fin k),
      Function.Injective (fun u : Fin (r s) => B i (D.equiv ⟨s, u⟩)) ∧
      ((M ↾ F s.succ) ／ F s.castSucc).IsBase
        (Set.range (fun u : Fin (r s) => B i (D.equiv ⟨s, u⟩)))) :
    ∃ σ : Fin (n + 1) → Equiv.Perm (Fin (n + 1)),
      ∀ j : Fin (n + 1),
        Function.Injective (fun i : Fin (n + 1) => B i (σ i j)) ∧
        M.IsBase (Set.range (fun i : Fin (n + 1) => B i (σ i j))) := by
  classical
  let Q : Fin k → Matroid α := fun s => (M ↾ F s.succ) ／ F s.castSucc
  have hBand : ∀ s : Fin k,
      ∃ πs : Fin (n + 1) → Equiv.Perm (Fin (r s)),
        ∀ j : Fin (n + 1),
          Function.Injective (fun u : Fin (r s) =>
            B (cycSub j u.1) (D.equiv ⟨s, πs (cycSub j u.1) u⟩)) ∧
          (Q s).IsBase (Set.range (fun u : Fin (r s) =>
            B (cycSub j u.1) (D.equiv ⟨s, πs (cycSub j u.1) u⟩))) := by
    intro s
    exact circulant_rank_le3_rectangular_rota (Q s) (hr s).1 (hr s).2 n
      (fun i u => B i (D.equiv ⟨s, u⟩)) (fun i => hAdapt i s)
  choose π hπ using hBand
  let σ : Fin (n + 1) → Equiv.Perm (Fin (n + 1)) := fun i =>
    (cycDiffEquiv i).trans (D.equiv.symm.trans
      ((Equiv.sigmaCongrRight (fun s => π s i)).trans D.equiv))
  refine ⟨σ, fun j => ?_⟩
  let win : ∀ s : Fin k, Fin (r s) → α := fun s u =>
    let js := cycSub j (D.offset s)
    B (cycSub js u.1) (D.equiv ⟨s, π s (cycSub js u.1) u⟩)
  have hwin_eq : ∀ (s : Fin k) (u : Fin (r s)),
      win s u = B (cycSub j (D.equiv ⟨s, u⟩).1) (σ (cycSub j (D.equiv ⟨s, u⟩).1) j) := by
    intro s u
    dsimp only [win, σ, Equiv.trans_apply]
    have hrow : cycSub (cycSub j (D.offset s)) u.1 = cycSub j (D.equiv ⟨s, u⟩).1 := by
      rw [cycSub_cycSub, D.val_equiv]
    rw [hrow, cycDiffEquiv_cycSub j (D.equiv ⟨s, u⟩), Equiv.symm_apply_apply]
    rfl
  have ⟨hdj_slices, hBase_union⟩ :=
    isBase_iUnion_of_quotient_bases hF0 hF_mono hB0 hB0_sub
      (C := fun s => Set.range (win s))
      (fun s => (hπ s (cycSub j (D.offset s))).2)
  have hrange_eq :
      Set.range (fun i : Fin (n + 1) => B i (σ i j)) = ⋃ s : Fin k, Set.range (win s) := by
    ext x
    simp only [Set.mem_range, Set.mem_iUnion]
    constructor
    · rintro ⟨i, rfl⟩
      let p := D.equiv.symm (cycDiffEquiv i j)
      have hp : D.equiv p = cycDiffEquiv i j := D.equiv.apply_symm_apply _
      have hi : cycSub j (D.equiv p).1 = i := by
        rw [hp]; exact cycSub_of_cycDiffEquiv i j
      refine ⟨p.1, p.2, ?_⟩
      rw [hwin_eq p.1 p.2, hi]
    · rintro ⟨s, u, rfl⟩
      rw [hwin_eq s u]
      exact ⟨cycSub j (D.equiv ⟨s, u⟩).1, rfl⟩
  refine ⟨?_, hrange_eq ▸ hBase_union⟩
  intro i1 i2 h_eq
  let p1 := D.equiv.symm (cycDiffEquiv i1 j)
  let p2 := D.equiv.symm (cycDiffEquiv i2 j)
  have hi1 : cycSub j (D.equiv p1).1 = i1 := by
    rw [D.equiv.apply_symm_apply]; exact cycSub_of_cycDiffEquiv i1 j
  have hi2 : cycSub j (D.equiv p2).1 = i2 := by
    rw [D.equiv.apply_symm_apply]; exact cycSub_of_cycDiffEquiv i2 j
  have hw1 : win p1.1 p1.2 = B i1 (σ i1 j) := by rw [hwin_eq p1.1 p1.2, hi1]
  have hw2 : win p2.1 p2.2 = B i2 (σ i2 j) := by rw [hwin_eq p2.1 p2.2, hi2]
  have hw_eq : win p1.1 p1.2 = win p2.1 p2.2 := hw1.trans (h_eq.trans hw2.symm)
  have hs_eq : p1.1 = p2.1 := by
    by_contra hs_ne
    exact Set.disjoint_left.mp (hdj_slices p1.1 p2.1 hs_ne)
      ⟨p1.2, rfl⟩ ⟨p2.2, hw_eq.symm⟩
  have hp_eq : p1 = p2 := by
    rcases p1 with ⟨s1, u1⟩
    rcases p2 with ⟨s2, u2⟩
    dsimp only at hs_eq
    subst hs_eq
    have hu_eq : u1 = u2 := (hπ s1 (cycSub j (D.offset s1))).1 hw_eq
    subst hu_eq
    rfl
  have hd_eq : cycDiffEquiv i1 j = cycDiffEquiv i2 j :=
    D.equiv.symm.injective hp_eq
  rw [← cycSub_of_cycDiffEquiv i1 j, hd_eq, cycSub_of_cycDiffEquiv i2 j]

/-! ## Section 5: Explicit Odd-Rank Offline Common-Flag Specializations (`5`, `7`, `9`) -/

/-- Canonical contiguous decomposition `5 = 3 + 2` (`Fin 5 ≃ Fin 3 ⊕ Fin 2`). -/
def blockDecomp5_3_2 : ContiguousBlockDecomp 2 (Fin.snoc (![3]) 2) 4 :=
  (ContiguousBlockDecomp.single 2).snoc 2

/-- **Rank-5 Common-Flag Rota Basis Theorem for `(3, 2)` Flags**:
Every rank-5 matroid `M : Matroid α` with a common rank-3 sub-flag `F₁` (`5 = 3 + 2`) satisfies
Rota's Basis Conjecture for any `5` flag-adapted bases. -/
theorem rank5_flag_3_2_rotas_basis {α : Type*} (M : Matroid α)
    {F : Fin 3 → Set α} (hF0 : F 0 = ∅) (hF_mono : ∀ s : Fin 2, F s.castSucc ⊆ F s.succ)
    (B : Fin 5 → Fin 5 → α)
    (hB0 : M.IsBase (Set.range (B 0))) (hB0_sub : Set.range (B 0) ⊆ F 2)
    (hAdapt : ∀ (i : Fin 5) (s : Fin 2),
      Function.Injective (fun u => B i (blockDecomp5_3_2.equiv ⟨s, u⟩)) ∧
      ((M ↾ F s.succ) ／ F s.castSucc).IsBase
        (Set.range (fun u => B i (blockDecomp5_3_2.equiv ⟨s, u⟩)))) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 5),
      ∀ j : Fin 5,
        Function.Injective (fun i : Fin 5 => B i (σ i j)) ∧
        M.IsBase (Set.range (fun i : Fin 5 => B i (σ i j))) := by
  apply common_flag_rank_increment_le3_rotas_basis M blockDecomp5_3_2 (by decide)
    hF0 hF_mono B hB0 hB0_sub hAdapt

/-- Canonical contiguous decomposition `7 = 3 + 2 + 2`. -/
def blockDecomp7_3_2_2 : ContiguousBlockDecomp 3 (Fin.snoc (Fin.snoc (![3]) 2) 2) 6 :=
  ((ContiguousBlockDecomp.single 2).snoc 2).snoc 2

/-- **Rank-7 Offline Common-Flag Rota Basis Theorem for `(3, 2, 2)` Flags**:
Every rank-7 matroid `M : Matroid α` with a `3`-step flag of rank increments `(3, 2, 2)` satisfies
Rota's Basis Conjecture for any `7` flag-adapted bases. -/
theorem rank7_flag_3_2_2_rotas_basis {α : Type*} (M : Matroid α)
    {F : Fin 4 → Set α} (hF0 : F 0 = ∅) (hF_mono : ∀ s : Fin 3, F s.castSucc ⊆ F s.succ)
    (B : Fin 7 → Fin 7 → α)
    (hB0 : M.IsBase (Set.range (B 0))) (hB0_sub : Set.range (B 0) ⊆ F 3)
    (hAdapt : ∀ (i : Fin 7) (s : Fin 3),
      Function.Injective (fun u => B i (blockDecomp7_3_2_2.equiv ⟨s, u⟩)) ∧
      ((M ↾ F s.succ) ／ F s.castSucc).IsBase
        (Set.range (fun u => B i (blockDecomp7_3_2_2.equiv ⟨s, u⟩)))) :
    ∃ σ : Fin 7 → Equiv.Perm (Fin 7),
      ∀ j : Fin 7,
        Function.Injective (fun i : Fin 7 => B i (σ i j)) ∧
        M.IsBase (Set.range (fun i : Fin 7 => B i (σ i j))) := by
  apply common_flag_rank_increment_le3_rotas_basis M blockDecomp7_3_2_2 (by decide)
    hF0 hF_mono B hB0 hB0_sub hAdapt

/-- Canonical contiguous decomposition `7 = 3 + 3 + 1`. -/
def blockDecomp7_3_3_1 : ContiguousBlockDecomp 3 (Fin.snoc (Fin.snoc (![3]) 3) 1) 6 :=
  ((ContiguousBlockDecomp.single 2).snoc 3).snoc 1

/-- **Rank-7 Offline Common-Flag Rota Basis Theorem for `(3, 3, 1)` Flags**:
Every rank-7 matroid `M : Matroid α` with a `3`-step flag of rank increments `(3, 3, 1)` satisfies
Rota's Basis Conjecture for any `7` flag-adapted bases. -/
theorem rank7_flag_3_3_1_rotas_basis {α : Type*} (M : Matroid α)
    {F : Fin 4 → Set α} (hF0 : F 0 = ∅) (hF_mono : ∀ s : Fin 3, F s.castSucc ⊆ F s.succ)
    (B : Fin 7 → Fin 7 → α)
    (hB0 : M.IsBase (Set.range (B 0))) (hB0_sub : Set.range (B 0) ⊆ F 3)
    (hAdapt : ∀ (i : Fin 7) (s : Fin 3),
      Function.Injective (fun u => B i (blockDecomp7_3_3_1.equiv ⟨s, u⟩)) ∧
      ((M ↾ F s.succ) ／ F s.castSucc).IsBase
        (Set.range (fun u => B i (blockDecomp7_3_3_1.equiv ⟨s, u⟩)))) :
    ∃ σ : Fin 7 → Equiv.Perm (Fin 7),
      ∀ j : Fin 7,
        Function.Injective (fun i : Fin 7 => B i (σ i j)) ∧
        M.IsBase (Set.range (fun i : Fin 7 => B i (σ i j))) := by
  apply common_flag_rank_increment_le3_rotas_basis M blockDecomp7_3_3_1 (by decide)
    hF0 hF_mono B hB0 hB0_sub hAdapt

/-- Canonical contiguous decomposition `9 = 3 + 3 + 3`. -/
def blockDecomp9_3_3_3 : ContiguousBlockDecomp 3 (Fin.snoc (Fin.snoc (![3]) 3) 3) 8 :=
  ((ContiguousBlockDecomp.single 2).snoc 3).snoc 3

/-- **Rank-9 Common-Flag Rota Basis Theorem for `(3, 3, 3)` Flags**:
Every rank-9 matroid `M : Matroid α` with a `3`-step flag of rank increments `(3, 3, 3)` satisfies
Rota's Basis Conjecture for any `9` flag-adapted bases. -/
theorem rank9_flag_3_3_3_rotas_basis {α : Type*} (M : Matroid α)
    {F : Fin 4 → Set α} (hF0 : F 0 = ∅) (hF_mono : ∀ s : Fin 3, F s.castSucc ⊆ F s.succ)
    (B : Fin 9 → Fin 9 → α)
    (hB0 : M.IsBase (Set.range (B 0))) (hB0_sub : Set.range (B 0) ⊆ F 3)
    (hAdapt : ∀ (i : Fin 9) (s : Fin 3),
      Function.Injective (fun u => B i (blockDecomp9_3_3_3.equiv ⟨s, u⟩)) ∧
      ((M ↾ F s.succ) ／ F s.castSucc).IsBase
        (Set.range (fun u => B i (blockDecomp9_3_3_3.equiv ⟨s, u⟩)))) :
    ∃ σ : Fin 9 → Equiv.Perm (Fin 9),
      ∀ j : Fin 9,
        Function.Injective (fun i : Fin 9 => B i (σ i j)) ∧
        M.IsBase (Set.range (fun i : Fin 9 => B i (σ i j))) := by
  apply common_flag_rank_increment_le3_rotas_basis M blockDecomp9_3_3_3 (by decide)
    hF0 hF_mono B hB0 hB0_sub hAdapt

/-! ## Section 6: Online Abstract-Matroid Common-Flag Rota Theorem for Rank Increments `≤ 2` -/

lemma minor_quotient_congr_of_restrict_eq {α : Type*} {M M₀ : Matroid α} {k : ℕ}
    {F : Fin (k + 1) → Set α} (hF_mono : ∀ s : Fin k, F s.castSucc ⊆ F s.succ)
    (hrest : M ↾ F (Fin.last k) = M₀ ↾ F (Fin.last k)) (s : Fin k) :
    (M ↾ F s.succ) ／ F s.castSucc = (M₀ ↾ F s.succ) ／ F s.castSucc := by
  have hsub : F s.succ ⊆ F (Fin.last k) := flag_mono_le hF_mono (Fin.le_last s.succ)
  have h1 : M ↾ F s.succ = M₀ ↾ F s.succ := by
    rw [← M.restrict_restrict_eq hsub, hrest, M₀.restrict_restrict_eq hsub]
  rw [h1]

lemma eRk_union_eq_of_quotient_isBase {α : Type*} {M : Matroid α} {F₁ F₂ A : Set α}
    (hF12 : F₁ ⊆ F₂) (hA : ((M ↾ F₂) ／ F₁).IsBase A) (Y : Set α) :
    M.eRk (Y ∪ F₁ ∪ A) = M.eRk (Y ∪ F₂) := by
  obtain ⟨I, hI⟩ := M.exists_isBasis' F₁
  have hI_rest : ((M ↾ F₂) ↾ F₁).IsBase I := by
    rw [M.restrict_restrict_eq hF12]
    exact Matroid.isBase_restrict_iff'.mpr hI
  have hAI_base : (M ↾ F₂).IsBase (A ∪ I) := ((minor_quotient_isBase_iff hI_rest).mp hA).1
  have hAI : M.IsBasis' (A ∪ I) F₂ := Matroid.isBase_restrict_iff'.mp hAI_base
  have hA_sub : A ⊆ F₂ := by
    have hss := hA.subset_ground
    intro x hx
    have hx' : x ∈ F₂ \ F₁ := by
      simpa [Matroid.contract_ground, Matroid.restrict_ground_eq] using hss hx
    exact hx'.1
  have hsub1 : (A ∪ I) ∪ Y ⊆ Y ∪ F₁ ∪ A := by
    intro x hx
    rcases hx with (hxA | hxI) | hxY
    · exact Or.inr hxA
    · exact Or.inl (Or.inr (hI.subset hxI))
    · exact Or.inl (Or.inl hxY)
  have hsub2 : Y ∪ F₁ ∪ A ⊆ F₂ ∪ Y := by
    intro x hx
    rcases hx with (hxY | hxF1) | hxA
    · exact Or.inr hxY
    · exact Or.inl (hF12 hxF1)
    · exact Or.inl (hA_sub hxA)
  apply le_antisymm
  · calc M.eRk (Y ∪ F₁ ∪ A) ≤ M.eRk (F₂ ∪ Y) := M.eRk_mono hsub2
      _ = M.eRk (Y ∪ F₂) := by rw [Set.union_comm]
  · calc M.eRk (Y ∪ F₂) = M.eRk (F₂ ∪ Y) := by rw [Set.union_comm]
      _ = M.eRk ((A ∪ I) ∪ Y) := (hAI.eRk_eq_eRk_union Y).symm
      _ ≤ M.eRk (Y ∪ F₁ ∪ A) := M.eRk_mono hsub1

/-- Deficit-column bijection `(s, u) ↦ (D.equiv ⟨s, u⟩ - 1) mod (m + 2)` on `Fin (m + 2)`. -/
def defColEquiv {k m : ℕ} {r : Fin k → ℕ} (D : ContiguousBlockDecomp k r (m + 1)) :
    (Σ s : Fin k, Fin (r s)) ≃ Fin (m + 2) :=
  D.equiv.trans (cycDiffEquiv (⟨1, by omega⟩ : Fin (m + 2)))

lemma cycSub_eq_last_iff_eq_defCol {m : ℕ} (j w : Fin (m + 2)) :
    cycSub j w.1 = Fin.last (m + 1) ↔ j = cycSub w 1 := by
  have h1mod : 1 % (m + 2) = 1 := Nat.mod_eq_of_lt (by omega)
  constructor
  · intro h
    ext
    have hj : j.1 = ((cycSub j w.1).1 + w.1) % (m + 2) := (cycSub_add_mod j w.1).symm
    rw [hj, h]
    dsimp [cycSub, Fin.last]
    rw [h1mod]
    have hsum : w.1 + (m + 2) - 1 = m + 1 + w.1 := by omega
    rw [hsum]
  · rintro rfl
    apply fin_eq_of_add_mod_eq (m := w.1)
    rw [cycSub_add_mod]
    dsimp [cycSub, Fin.last]
    rw [h1mod]
    have hsum : w.1 + (m + 2) - 1 = m + 1 + w.1 := by omega
    rw [hsum]

/-- Online row permutation for row `i : Fin (m + 1)` into `Fin (m + 2)` columns. -/
def onlineRowPerm {k m : ℕ} {r : Fin k → ℕ}
    (D : ContiguousBlockDecomp k r (m + 1))
    (π : ∀ s : Fin k, Fin (m + 1) → Equiv.Perm (Fin (r s)))
    (i : Fin (m + 1)) : Equiv.Perm (Fin (m + 2)) :=
  (cycDiffEquiv i.castSucc).trans (D.equiv.symm.trans
    ((Equiv.sigmaCongrRight (fun s => π s i)).trans D.equiv))

lemma onlineRowPerm_eval_of_cycSub_lt {α : Type*} {k m : ℕ} {r : Fin k → ℕ}
    (D : ContiguousBlockDecomp k r (m + 1))
    (π : ∀ s : Fin k, Fin (m + 1) → Equiv.Perm (Fin (r s)))
    (B_init : Fin (m + 1) → Fin (m + 2) → α)
    (j : Fin (m + 2)) (p : Σ s : Fin k, Fin (r s))
    (hlt : (cycSub j (D.equiv p).1).1 < m + 1) :
    let row : Fin (m + 1) := ⟨(cycSub j (D.equiv p).1).1, hlt⟩
    B_init row (onlineRowPerm D π row j) =
      B_init row (D.equiv ⟨p.1, π p.1 row p.2⟩) := by
  intro row
  have hcast : row.castSucc = cycSub j (D.equiv p).1 := Fin.ext rfl
  dsimp only [onlineRowPerm, Equiv.trans_apply]
  rw [hcast, cycDiffEquiv_cycSub j (D.equiv p), D.equiv.symm_apply_apply]
  rfl

lemma cycSub_lt_of_ne_defCol {k m : ℕ} {r : Fin k → ℕ}
    (D : ContiguousBlockDecomp k r (m + 1))
    (j : Fin (m + 2)) (p : Σ s : Fin k, Fin (r s))
    (hne : j ≠ defColEquiv D p) :
    (cycSub j (D.equiv p).1).1 < m + 1 := by
  have hne_last : cycSub j (D.equiv p).1 ≠ Fin.last (m + 1) := by
    intro h
    exact hne ((cycSub_eq_last_iff_eq_defCol j (D.equiv p)).mp h)
  have hlt2 : (cycSub j (D.equiv p).1).1 < m + 2 := (cycSub j (D.equiv p).1).2
  have hval_ne : (cycSub j (D.equiv p).1).1 ≠ m + 1 := fun hv => hne_last (Fin.ext hv)
  omega

lemma range_fin1_singleton {β : Type*} {n : ℕ} (hn : n = 1) (f : Fin n → β) :
    Set.range f = {f ⟨0, by omega⟩} := by
  ext x
  simp only [Set.mem_range, Set.mem_singleton_iff]
  refine ⟨fun ⟨u, hu⟩ => ?_, fun hx => ⟨⟨0, by omega⟩, hx.symm⟩⟩
  have hu0 : u = ⟨0, by omega⟩ := Fin.ext (by dsimp; have := u.2; omega)
  rw [← hu, hu0]

lemma range_fin2_pair {β : Type*} {n : ℕ} (hn : n = 2) (f : Fin n → β) :
    Set.range f = {f ⟨0, by omega⟩, f ⟨1, by omega⟩} := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, rfl⟩
    by_cases h0 : u.1 = 0
    · left; exact congrArg f (Fin.ext h0)
    · right; exact congrArg f (Fin.ext (by dsimp; have := u.2; omega))
  · rintro (rfl | rfl)
    · exact ⟨⟨0, by omega⟩, rfl⟩
    · exact ⟨⟨1, by omega⟩, rfl⟩

/-- Slice of partial column `j` coming from block `s`. -/
def onlineColSlice {α : Type*} {k m : ℕ} {r : Fin k → ℕ}
    (D : ContiguousBlockDecomp k r (m + 1))
    (π : ∀ s : Fin k, Fin (m + 1) → Equiv.Perm (Fin (r s)))
    (B_init : Fin (m + 1) → Fin (m + 2) → α)
    (s : Fin k) (j : Fin (m + 2)) : Set α :=
  { x | ∃ (u : Fin (r s)) (hu : (cycSub j (D.equiv ⟨s, u⟩).1).1 < m + 1),
      let row : Fin (m + 1) := ⟨(cycSub j (D.equiv ⟨s, u⟩).1).1, hu⟩
      x = B_init row (D.equiv ⟨s, π s row u⟩) }

lemma onlineCol_eq_iUnion_slice {α : Type*} {k m : ℕ} {r : Fin k → ℕ}
    (D : ContiguousBlockDecomp k r (m + 1))
    (π : ∀ s : Fin k, Fin (m + 1) → Equiv.Perm (Fin (r s)))
    (B_init : Fin (m + 1) → Fin (m + 2) → α) (j : Fin (m + 2)) :
    Set.range (fun i : Fin (m + 1) => B_init i (onlineRowPerm D π i j)) =
      ⋃ s : Fin k, onlineColSlice D π B_init s j := by
  ext x
  simp only [Set.mem_range, Set.mem_iUnion, onlineColSlice, Set.mem_ofPred]
  constructor
  · rintro ⟨i, rfl⟩
    let p := D.equiv.symm (cycDiffEquiv i.castSucc j)
    have hp : D.equiv p = cycDiffEquiv i.castSucc j := D.equiv.apply_symm_apply _
    have hcyc : cycSub j (D.equiv p).1 = i.castSucc := by
      rw [hp]; exact cycSub_of_cycDiffEquiv i.castSucc j
    have hlt : (cycSub j (D.equiv p).1).1 < m + 1 := by
      rw [hcyc]; exact i.2
    have hrow : (⟨(cycSub j (D.equiv p).1).1, hlt⟩ : Fin (m + 1)) = i :=
      Fin.ext (by dsimp; rw [hcyc]; rfl)
    refine ⟨p.1, p.2, hlt, ?_⟩
    have hev := onlineRowPerm_eval_of_cycSub_lt D π B_init j p hlt
    dsimp only at hev
    rw [hrow] at hev ⊢
    exact hev
  · rintro ⟨s, u, hlt, rfl⟩
    let row : Fin (m + 1) := ⟨(cycSub j (D.equiv ⟨s, u⟩).1).1, hlt⟩
    exact ⟨row, onlineRowPerm_eval_of_cycSub_lt D π B_init j ⟨s, u⟩ hlt⟩

lemma onlineColSlice_isBase_of_nondeficit {α : Type*} {Q : Matroid α}
    {k m : ℕ} {r : Fin k → ℕ}
    (D : ContiguousBlockDecomp k r (m + 1))
    (π : ∀ s : Fin k, Fin (m + 1) → Equiv.Perm (Fin (r s)))
    (B_init : Fin (m + 1) → Fin (m + 2) → α)
    (s : Fin k) (hrs : 1 ≤ r s ∧ r s ≤ 2)
    (hπs : ∀ d : Fin (m + 1),
      Q.IsBase (Set.range (fun u : Fin (r s) =>
        B_init (cycSub d u.1) (D.equiv ⟨s, π s (cycSub d u.1) u⟩))))
    (j : Fin (m + 2)) (hno : ∀ u : Fin (r s), j ≠ defColEquiv D ⟨s, u⟩) :
    Q.IsBase (onlineColSlice D π B_init s j) := by
  have hrc : r s = 1 ∨ r s = 2 := by omega
  rcases hrc with hs1 | hs2
  · let u0 : Fin (r s) := ⟨0, by omega⟩
    have hlt0 : (cycSub j (D.equiv ⟨s, u0⟩).1).1 < m + 1 :=
      cycSub_lt_of_ne_defCol D j ⟨s, u0⟩ (hno u0)
    let row0 : Fin (m + 1) := ⟨(cycSub j (D.equiv ⟨s, u0⟩).1).1, hlt0⟩
    have hset : onlineColSlice D π B_init s j =
        Set.range (fun u : Fin (r s) =>
          B_init (cycSub row0 u.1) (D.equiv ⟨s, π s (cycSub row0 u.1) u⟩)) := by
      rw [range_fin1_singleton hs1]
      change onlineColSlice D π B_init s j =
        {B_init (cycSub row0 u0.1) (D.equiv ⟨s, π s (cycSub row0 u0.1) u0⟩)}
      have hc0 : cycSub row0 u0.1 = row0 := cycSub_zero_eq row0
      rw [hc0]
      ext x
      simp only [onlineColSlice, Set.mem_ofPred, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hu_eq : u = u0 := Fin.ext (by dsimp [u0]; have := u.2; omega)
        subst hu_eq; rfl
      · rintro rfl
        exact ⟨u0, hlt0, rfl⟩
    rw [hset]
    exact hπs row0
  · let u0 : Fin (r s) := ⟨0, by omega⟩
    let u1 : Fin (r s) := ⟨1, by omega⟩
    let w0 := D.equiv ⟨s, u0⟩
    let w1 := D.equiv ⟨s, u1⟩
    have hw0 : w0.1 = D.offset s := by have := D.val_equiv s u0; dsimp [u0] at this; omega
    have hw1 : w1.1 = w0.1 + 1 := by rw [hw0]; exact D.val_equiv s u1
    let d2 := cycSub j w0.1
    have hd2_lt : d2.1 < m + 1 := cycSub_lt_of_ne_defCol D j ⟨s, u0⟩ (hno u0)
    have hcw1 : cycSub j w1.1 = cycSub d2 1 := by
      change cycSub j w1.1 = cycSub (cycSub j w0.1) 1
      rw [hw1, cycSub_cycSub]
    have hd2_sub_lt : (cycSub d2 1).1 < m + 1 := by
      rw [← hcw1]; exact cycSub_lt_of_ne_defCol D j ⟨s, u1⟩ (hno u1)
    have hd2_pos : 1 ≤ d2.1 := by
      by_contra h0
      have hd2z : d2.1 = 0 := by omega
      have hval : (cycSub d2 1).1 = m + 1 := by
        dsimp [cycSub]; rw [hd2z, Nat.mod_eq_of_lt (by omega : 1 < m + 2)]
        have : 0 + (m + 2) - 1 = m + 1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      omega
    have hcw1_val : (cycSub j w1.1).1 = d2.1 - 1 := by
      rw [hcw1]; dsimp [cycSub]
      rw [Nat.mod_eq_of_lt (by omega : 1 < m + 2)]
      have h1 : d2.1 + (m + 2) - 1 = (d2.1 - 1) + (m + 2) := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    let d1 : Fin (m + 1) := ⟨d2.1, hd2_lt⟩
    have hd1_sub : cycSub d1 1 = ⟨d2.1 - 1, by omega⟩ := by
      ext; dsimp [cycSub, d1]
      rw [Nat.mod_eq_of_lt (by omega : 1 < m + 1)]
      have h1 : d2.1 + (m + 1) - 1 = (d2.1 - 1) + (m + 1) := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hset : onlineColSlice D π B_init s j =
        Set.range (fun u : Fin (r s) =>
          B_init (cycSub d1 u.1) (D.equiv ⟨s, π s (cycSub d1 u.1) u⟩)) := by
      rw [range_fin2_pair hs2]
      change onlineColSlice D π B_init s j =
        {B_init (cycSub d1 0) (D.equiv ⟨s, π s (cycSub d1 0) u0⟩),
         B_init (cycSub d1 1) (D.equiv ⟨s, π s (cycSub d1 1) u1⟩)}
      rw [cycSub_zero_eq, hd1_sub]
      ext x
      simp only [onlineColSlice, Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, hu, rfl⟩
        by_cases hu0 : u.1 = 0
        · left
          have hueq : u = u0 := Fin.ext hu0
          subst hueq; rfl
        · right
          have hueq : u = u1 := Fin.ext (by dsimp [u1]; have := u.2; omega)
          subst hueq
          have hrow : (⟨(cycSub j w1.1).1, hu⟩ : Fin (m + 1)) = ⟨d2.1 - 1, by omega⟩ :=
            Fin.ext hcw1_val
          rw [hrow]
      · rintro (rfl | rfl)
        · exact ⟨u0, hd2_lt, rfl⟩
        · refine ⟨u1, by rw [hcw1_val]; omega, ?_⟩
          have hrow : (⟨(cycSub j w1.1).1, by rw [hcw1_val]; omega⟩ : Fin (m + 1)) =
              ⟨d2.1 - 1, by omega⟩ := Fin.ext hcw1_val
          rw [hrow]
    rw [hset]
    exact hπs d1

lemma onlineColSlice_deficit_r1 {α : Type*} {Q : Matroid α}
    {k m : ℕ} {r : Fin k → ℕ}
    (D : ContiguousBlockDecomp k r (m + 1))
    (π : ∀ s : Fin k, Fin (m + 1) → Equiv.Perm (Fin (r s)))
    (B_init : Fin (m + 1) → Fin (m + 2) → α)
    (s : Fin k) (hs1 : r s = 1)
    (hπs : ∀ d : Fin (m + 1),
      Q.IsBase (Set.range (fun u : Fin (r s) =>
        B_init (cycSub d u.1) (D.equiv ⟨s, π s (cycSub d u.1) u⟩))))
    (u_star : Fin (r s)) :
    onlineColSlice D π B_init s (defColEquiv D ⟨s, u_star⟩) = ∅ ∧
    Q.IsBase {B_init 0 (D.equiv ⟨s, π s 0 ⟨0, by omega⟩⟩)} := by
  refine ⟨?_, ?_⟩
  · ext x
    simp only [onlineColSlice, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_exists]
    intro u hu _
    have hueq : u = u_star := Fin.ext (by have := u.2; have := u_star.2; omega)
    subst hueq
    have hlast : cycSub (defColEquiv D ⟨s, u⟩) (D.equiv ⟨s, u⟩).1 = Fin.last (m + 1) :=
      (cycSub_eq_last_iff_eq_defCol _ _).mpr rfl
    rw [hlast] at hu
    dsimp [Fin.last] at hu
    omega
  · have hbase := hπs 0
    rw [range_fin1_singleton hs1] at hbase
    change Q.IsBase {B_init (cycSub 0 0) (D.equiv ⟨s, π s (cycSub 0 0) ⟨0, by omega⟩⟩)} at hbase
    rwa [cycSub_zero_eq] at hbase

lemma onlineColSlice_deficit_r2 {α : Type*} {Q : Matroid α}
    {k m : ℕ} {r : Fin k → ℕ}
    (D : ContiguousBlockDecomp k r (m + 1))
    (π : ∀ s : Fin k, Fin (m + 1) → Equiv.Perm (Fin (r s)))
    (B_init : Fin (m + 1) → Fin (m + 2) → α)
    (s : Fin k) (hs2 : r s = 2)
    (hπs : ∀ d : Fin (m + 1),
      Q.IsBase (Set.range (fun u : Fin (r s) =>
        B_init (cycSub d u.1) (D.equiv ⟨s, π s (cycSub d u.1) u⟩)))) :
    let u0 : Fin (r s) := ⟨0, by omega⟩
    let u1 : Fin (r s) := ⟨1, by omega⟩
    let y0 : α := B_init 0 (D.equiv ⟨s, π s 0 u0⟩)
    let y1 : α := B_init ⟨m, by omega⟩ (D.equiv ⟨s, π s ⟨m, by omega⟩ u1⟩)
    Q.IsBase {y0, y1} ∧
    onlineColSlice D π B_init s (defColEquiv D ⟨s, u1⟩) = {y0} ∧
    onlineColSlice D π B_init s (defColEquiv D ⟨s, u0⟩) = {y1} := by
  intro u0 u1 y0 y1
  let w0 := D.equiv ⟨s, u0⟩
  let w1 := D.equiv ⟨s, u1⟩
  have hw0 : w0.1 = D.offset s := by have := D.val_equiv s u0; dsimp [u0] at this; omega
  have hw1 : w1.1 = w0.1 + 1 := by rw [hw0]; exact D.val_equiv s u1
  have hbase : Q.IsBase {y0, y1} := by
    have hb0 := hπs 0
    rw [range_fin2_pair hs2] at hb0
    change Q.IsBase {B_init (cycSub 0 0) (D.equiv ⟨s, π s (cycSub 0 0) u0⟩),
      B_init (cycSub 0 1) (D.equiv ⟨s, π s (cycSub 0 1) u1⟩)} at hb0
    have hc1 : cycSub (0 : Fin (m + 1)) 1 = ⟨m, by omega⟩ := by
      ext; dsimp [cycSub]
      by_cases hm : m = 0
      · subst hm; simp
      · rw [Nat.mod_eq_of_lt (by omega : 1 < m + 1)]
        have : 0 + (m + 1) - 1 = m := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
    rwa [cycSub_zero_eq, hc1] at hb0
  refine ⟨hbase, ?_, ?_⟩
  · have hj0_w0 : defColEquiv D ⟨s, u1⟩ = w0 := by
      apply Fin.ext
      change (cycSub w1 1).1 = w0.1
      dsimp [cycSub]
      rw [Nat.mod_eq_of_lt (by omega : 1 < m + 2), hw1]
      have : w0.1 + 1 + (m + 2) - 1 = w0.1 + (m + 2) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt w0.2]
    have hcw0 : cycSub (defColEquiv D ⟨s, u1⟩) w0.1 = 0 := by
      rw [hj0_w0]; ext; dsimp [cycSub]
      rw [Nat.mod_eq_of_lt w0.2]
      have : w0.1 + (m + 2) - w0.1 = m + 2 := by omega
      rw [this, Nat.mod_self]
    have hcw1 : cycSub (defColEquiv D ⟨s, u1⟩) w1.1 = Fin.last (m + 1) :=
      (cycSub_eq_last_iff_eq_defCol _ _).mpr rfl
    ext x
    simp only [onlineColSlice, Set.mem_ofPred, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      by_cases hu0 : u.1 = 0
      · have hueq : u = u0 := Fin.ext hu0
        subst hueq
        have hr0 : (⟨(cycSub (defColEquiv D ⟨s, u1⟩) w0.1).1, hu⟩ : Fin (m + 1)) = 0 :=
          Fin.ext (by dsimp; rw [hcw0]; rfl)
        rw [hr0]
      · have hueq : u = u1 := Fin.ext (by dsimp [u1]; have := u.2; omega)
        subst hueq
        change (cycSub (defColEquiv D ⟨s, u1⟩) w1.1).1 < m + 1 at hu
        rw [hcw1] at hu; dsimp [Fin.last] at hu; omega
    · rintro rfl
      refine ⟨u0, by rw [hcw0]; exact Nat.succ_pos m, ?_⟩
      have hr0 : (⟨(cycSub (defColEquiv D ⟨s, u1⟩) w0.1).1,
          by rw [hcw0]; exact Nat.succ_pos m⟩ : Fin (m + 1)) = 0 :=
        Fin.ext (by change (cycSub _ w0.1).1 = 0; rw [hcw0]; rfl)
      rw [hr0]
  · have hcw0 : cycSub (defColEquiv D ⟨s, u0⟩) w0.1 = Fin.last (m + 1) :=
      (cycSub_eq_last_iff_eq_defCol _ _).mpr rfl
    have hcw1 : (cycSub (defColEquiv D ⟨s, u0⟩) w1.1).1 = m := by
      change (cycSub (cycSub w0 1) w1.1).1 = m
      rw [cycSub_cycSub, hw1]
      dsimp [cycSub]
      by_cases htop : w0.1 = m
      · rw [htop]
        have hm2 : (1 + (m + 1)) % (m + 2) = 0 := by
          have : 1 + (m + 1) = m + 2 := by omega
          rw [this, Nat.mod_self]
        rw [hm2]
        have : m + (m + 2) - 0 = m + (m + 2) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hlt2 : 1 + (w0.1 + 1) < m + 2 := by have := w1.2; omega
        rw [Nat.mod_eq_of_lt hlt2]
        have : w0.1 + (m + 2) - (1 + (w0.1 + 1)) = m := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
    ext x
    simp only [onlineColSlice, Set.mem_ofPred, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      by_cases hu0 : u.1 = 0
      · have hueq : u = u0 := Fin.ext hu0
        subst hueq
        change (cycSub (defColEquiv D ⟨s, u0⟩) w0.1).1 < m + 1 at hu
        rw [hcw0] at hu; dsimp [Fin.last] at hu; omega
      · have hueq : u = u1 := Fin.ext (by dsimp [u1]; have := u.2; omega)
        subst hueq
        have hrm : (⟨(cycSub (defColEquiv D ⟨s, u0⟩) w1.1).1, hu⟩ : Fin (m + 1)) =
            ⟨m, by omega⟩ := Fin.ext hcw1
        rw [hrm]
    · rintro rfl
      refine ⟨u1, by rw [hcw1]; omega, ?_⟩
      have hrm : (⟨(cycSub (defColEquiv D ⟨s, u0⟩) w1.1).1,
          by rw [hcw1]; omega⟩ : Fin (m + 1)) =
          ⟨m, by omega⟩ := Fin.ext hcw1
      rw [hrm]

lemma onlineCol_extends_to_isBase {α : Type*} {M : Matroid α}
    {k m : ℕ} {r : Fin k → ℕ}
    (D : ContiguousBlockDecomp k r (m + 1))
    (hr : ∀ s : Fin k, 1 ≤ r s ∧ r s ≤ 2)
    {F : Fin (k + 1) → Set α} (hF0 : F 0 = ∅)
    (hF_mono : ∀ s : Fin k, F s.castSucc ⊆ F s.succ)
    {B₀ : Set α} (hB₀ : M.IsBase B₀) (hB₀_sub : B₀ ⊆ F (Fin.last k))
    (π : ∀ s : Fin k, Fin (m + 1) → Equiv.Perm (Fin (r s)))
    (B_init : Fin (m + 1) → Fin (m + 2) → α)
    (hπ : ∀ (s : Fin k) (d : Fin (m + 1)),
      ((M ↾ F s.succ) ／ F s.castSucc).IsBase (Set.range (fun u : Fin (r s) =>
        B_init (cycSub d u.1) (D.equiv ⟨s, π s (cycSub d u.1) u⟩))))
    (j : Fin (m + 2)) :
    ∃ e_extra : α,
      M.IsBase (insert e_extra (Set.range (fun i : Fin (m + 1) =>
        B_init i (onlineRowPerm D π i j)))) := by
  classical
  let p_star := (defColEquiv D).symm j
  have hp_star : defColEquiv D p_star = j := (defColEquiv D).apply_symm_apply j
  let s_star := p_star.1
  let u_star := p_star.2
  have hne_other : ∀ {s : Fin k}, s ≠ s_star → ∀ u : Fin (r s), j ≠ defColEquiv D ⟨s, u⟩ := by
    intro s hs u h_eq
    have hp : (⟨s, u⟩ : Σ t, Fin (r t)) = p_star :=
      (defColEquiv D).injective (h_eq.symm.trans hp_star.symm)
    exact hs (congrArg Sigma.fst hp)
  have hrc : r s_star = 1 ∨ r s_star = 2 := by have := hr s_star; omega
  rcases hrc with hs1 | hs2
  · let e0 : α := B_init 0 (D.equiv ⟨s_star, π s_star 0 ⟨0, by omega⟩⟩)
    have ⟨hemp, hbase0⟩ := onlineColSlice_deficit_r1 D π B_init s_star hs1 (hπ s_star) u_star
    rw [show defColEquiv D ⟨s_star, u_star⟩ = j from hp_star] at hemp
    let W : Fin k → Set α := fun s => if s = s_star then {e0} else onlineColSlice D π B_init s j
    have hW_base : ∀ s : Fin k, ((M ↾ F s.succ) ／ F s.castSucc).IsBase (W s) := by
      intro s
      dsimp only [W]
      split_ifs with hs
      · subst hs; exact hbase0
      · exact onlineColSlice_isBase_of_nondeficit D π B_init s (hr s) (hπ s) j (hne_other hs)
    have ⟨_, hU_base⟩ := isBase_iUnion_of_quotient_bases hF0 hF_mono hB₀ hB₀_sub hW_base
    refine ⟨e0, ?_⟩
    have hunion : insert e0 (Set.range (fun i : Fin (m + 1) => B_init i (onlineRowPerm D π i j))) =
        ⋃ s : Fin k, W s := by
      rw [onlineCol_eq_iUnion_slice]
      ext x
      simp only [Set.mem_insert_iff, Set.mem_iUnion, W]
      constructor
      · rintro (rfl | ⟨s, hxs⟩)
        · exact ⟨s_star, by simp⟩
        · by_cases hs : s = s_star
          · subst hs; rw [hemp] at hxs; exact False.elim hxs
          · exact ⟨s, by simp [hs, hxs]⟩
      · rintro ⟨s, hxs⟩
        by_cases hs : s = s_star
        · subst hs; simp at hxs; exact Or.inl hxs
        · simp [hs] at hxs; exact Or.inr ⟨s, hxs⟩
    rwa [hunion]
  · let u0 : Fin (r s_star) := ⟨0, by omega⟩
    let u1 : Fin (r s_star) := ⟨1, by omega⟩
    let y0 : α := B_init 0 (D.equiv ⟨s_star, π s_star 0 u0⟩)
    let y1 : α := B_init ⟨m, by omega⟩ (D.equiv ⟨s_star, π s_star ⟨m, by omega⟩ u1⟩)
    have ⟨hbase2, hsl_u1, hsl_u0⟩ := onlineColSlice_deficit_r2 D π B_init s_star hs2 (hπ s_star)
    let e_ex : α := if u_star.1 = 0 then y0 else y1
    have hins_star : insert e_ex (onlineColSlice D π B_init s_star j) = {y0, y1} := by
      by_cases hu0 : u_star.1 = 0
      · have hueq : u_star = u0 := Fin.ext (by dsimp [u0]; exact hu0)
        have hj : j = defColEquiv D ⟨s_star, u0⟩ := by rw [← hueq]; exact hp_star.symm
        change insert (if u_star.1 = 0 then y0 else y1) _ = _
        simp only [hu0, ↓reduceIte, hj]
        exact congrArg (insert y0) hsl_u0
      · have hueq : u_star = u1 := Fin.ext (by dsimp [u1]; have : u_star.1 < r s_star := u_star.2; omega)
        have hj : j = defColEquiv D ⟨s_star, u1⟩ := by rw [← hueq]; exact hp_star.symm
        change insert (if u_star.1 = 0 then y0 else y1) _ = _
        simp only [hu0, ↓reduceIte, hj]
        rw [show onlineColSlice D π B_init s_star (defColEquiv D ⟨s_star, u1⟩) = {y0} from hsl_u1]
        exact Set.pair_comm y1 y0
    let W : Fin k → Set α := fun s => if s = s_star then {y0, y1} else onlineColSlice D π B_init s j
    have hW_base : ∀ s : Fin k, ((M ↾ F s.succ) ／ F s.castSucc).IsBase (W s) := by
      intro s
      dsimp only [W]
      split_ifs with hs
      · subst hs; exact hbase2
      · exact onlineColSlice_isBase_of_nondeficit D π B_init s (hr s) (hπ s) j (hne_other hs)
    have ⟨_, hU_base⟩ := isBase_iUnion_of_quotient_bases hF0 hF_mono hB₀ hB₀_sub hW_base
    refine ⟨e_ex, ?_⟩
    have hunion : insert e_ex (Set.range (fun i : Fin (m + 1) => B_init i (onlineRowPerm D π i j))) =
        ⋃ s : Fin k, W s := by
      rw [onlineCol_eq_iUnion_slice]
      ext x
      simp only [Set.mem_insert_iff, Set.mem_iUnion, W]
      constructor
      · rintro (rfl | ⟨s, hxs⟩)
        · refine ⟨s_star, ?_⟩
          simp only [↓reduceIte, ← hins_star]; exact Set.mem_insert _ _
        · by_cases hs : s = s_star
          · subst hs; refine ⟨s_star, ?_⟩
            simp only [↓reduceIte, ← hins_star]; exact Set.mem_insert_of_mem _ hxs
          · exact ⟨s, by simp [hs, hxs]⟩
      · rintro ⟨s, hxs⟩
        by_cases hs : s = s_star
        · subst hs; simp only [↓reduceIte, ← hins_star, Set.mem_insert_iff] at hxs
          rcases hxs with rfl | hxs'
          · exact Or.inl rfl
          · exact Or.inr ⟨s_star, hxs'⟩
        · simp [hs] at hxs; exact Or.inr ⟨s, hxs⟩
    rwa [hunion]

lemma eRk_prefix_suffix_of_deficitCol {α : Type*} {M : Matroid α}
    {k m : ℕ} {r : Fin k → ℕ}
    (D : ContiguousBlockDecomp k r (m + 1))
    (hr : ∀ s : Fin k, 1 ≤ r s ∧ r s ≤ 2)
    {F : Fin (k + 1) → Set α} (hF0 : F 0 = ∅)
    (hF_mono : ∀ s : Fin k, F s.castSucc ⊆ F s.succ)
    (π : ∀ s : Fin k, Fin (m + 1) → Equiv.Perm (Fin (r s)))
    (B_init : Fin (m + 1) → Fin (m + 2) → α)
    (hπ : ∀ (s : Fin k) (d : Fin (m + 1)),
      ((M ↾ F s.succ) ／ F s.castSucc).IsBase (Set.range (fun u : Fin (r s) =>
        B_init (cycSub d u.1) (D.equiv ⟨s, π s (cycSub d u.1) u⟩))))
    (s0 : Fin k) (u0 : Fin (r s0)) (Y : Set α)
    (hCY : Set.range (fun i : Fin (m + 1) =>
      B_init i (onlineRowPerm D π i (defColEquiv D ⟨s0, u0⟩))) ⊆ Y) :
    M.eRk (Y ∪ F s0.castSucc) = M.eRk Y ∧
    M.eRk (Y ∪ F (Fin.last k)) = M.eRk (Y ∪ F s0.succ) := by
  let j := defColEquiv D ⟨s0, u0⟩
  have hstep : ∀ t : Fin k, t ≠ s0 → M.eRk (Y ∪ F t.castSucc) = M.eRk (Y ∪ F t.succ) := by
    intro t ht
    have hno : ∀ u : Fin (r t), j ≠ defColEquiv D ⟨t, u⟩ := by
      intro u heq
      have hp : (⟨s0, u0⟩ : Σ s, Fin (r s)) = ⟨t, u⟩ := (defColEquiv D).injective heq
      exact ht (congrArg Sigma.fst hp).symm
    have hbase := onlineColSlice_isBase_of_nondeficit D π B_init t (hr t) (hπ t) j hno
    have hsub : onlineColSlice D π B_init t j ⊆ Y := by
      refine Set.Subset.trans ?_ hCY
      rw [onlineCol_eq_iUnion_slice]
      exact Set.subset_iUnion (fun s => onlineColSlice D π B_init s j) t
    have hunion : Y ∪ F t.castSucc ∪ onlineColSlice D π B_init t j = Y ∪ F t.castSucc := by
      ext x; simp only [Set.mem_union]
      exact ⟨fun h => h.elim id (fun hx => Or.inl (hsub hx)), fun h => Or.inl h⟩
    rw [← hunion, eRk_union_eq_of_quotient_isBase (hF_mono t) hbase Y]
  refine ⟨?_, ?_⟩
  · have hpref : ∀ (a : ℕ) (ha : a ≤ s0.1), M.eRk (Y ∪ F ⟨a, by omega⟩) = M.eRk Y := by
      intro a
      induction a with
      | zero =>
        intro _
        have hf0 : F ⟨0, by omega⟩ = ∅ := hF0
        rw [hf0, Set.union_empty]
      | succ a ih =>
        intro ha
        let t : Fin k := ⟨a, by omega⟩
        have ht : t ≠ s0 := fun h => by have := congrArg Fin.val h; dsimp [t] at this; omega
        have heq := hstep t ht
        have h1 : F t.castSucc = F ⟨a, by omega⟩ := rfl
        have h2 : F t.succ = F ⟨a + 1, by omega⟩ := rfl
        rw [← h2, ← heq, h1, ih (by omega)]
    exact hpref s0.1 (le_refl _)
  · have hsuf : ∀ (d : ℕ) (hd : s0.1 + 1 + d ≤ k),
        M.eRk (Y ∪ F ⟨s0.1 + 1 + d, by omega⟩) = M.eRk (Y ∪ F s0.succ) := by
      intro d
      induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hd
        let t : Fin k := ⟨s0.1 + 1 + d, by omega⟩
        have ht : t ≠ s0 := fun h => by have := congrArg Fin.val h; dsimp [t] at this; omega
        have heq := hstep t ht
        have h1 : F t.castSucc = F ⟨s0.1 + 1 + d, by omega⟩ := rfl
        have h2 : F t.succ = F ⟨s0.1 + 1 + (d + 1), by omega⟩ := rfl
        rw [← h2, ← heq, h1, ih (by omega)]
    have hlast := hsuf (k - (s0.1 + 1)) (by omega)
    have hidx : (⟨s0.1 + 1 + (k - (s0.1 + 1)), by omega⟩ : Fin (k + 1)) = Fin.last k :=
      Fin.ext (by dsimp [Fin.last]; omega)
    rwa [hidx] at hlast

lemma fin_sum_sub_telescope :
    ∀ {k : ℕ} (f : Fin (k + 1) → ℕ),
      (∀ s : Fin k, f s.castSucc ≤ f s.succ) →
      (∑ s : Fin k, (f s.succ - f s.castSucc)) + f 0 = f (Fin.last k)
  | 0, f, _ => by simp
  | k + 1, f, hmono => by
    rw [Fin.sum_univ_castSucc]
    let g : Fin (k + 1) → ℕ := fun x => f x.castSucc
    have hg : ∀ s : Fin k, g s.castSucc ≤ g s.succ := fun s => hmono s.castSucc
    have ih := fin_sum_sub_telescope g hg
    have ih' : (∑ i : Fin k, (f i.castSucc.succ - f i.castSucc.castSucc)) + f 0 =
        f (Fin.last k).castSucc := by
      simpa only [g, Fin.castSucc_zero, Fin.succ_castSucc] using ih
    have hle : f (Fin.last k).castSucc ≤ f (Fin.last k).succ := hmono (Fin.last k)
    have hsucc : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext (by simp)
    calc (∑ i : Fin k, (f i.castSucc.succ - f i.castSucc.castSucc)) +
          (f (Fin.last k).succ - f (Fin.last k).castSucc) + f 0
        = ((∑ i : Fin k, (f i.castSucc.succ - f i.castSucc.castSucc)) + f 0) +
          (f (Fin.last k).succ - f (Fin.last k).castSucc) := by omega
      _ = f (Fin.last k).castSucc + (f (Fin.last k).succ - f (Fin.last k).castSucc) := by rw [ih']
      _ = f (Fin.last k).succ := Nat.add_sub_of_le hle
      _ = f (Fin.last (k + 1)) := by rw [hsucc]

lemma card_eq_sum_filter_defCol {k m : ℕ} {r : Fin k → ℕ}
    (D : ContiguousBlockDecomp k r (m + 1)) (J : Finset (Fin (m + 2))) :
    J.card = ∑ s : Fin k,
      (Finset.univ.filter (fun u : Fin (r s) => defColEquiv D ⟨s, u⟩ ∈ J)).card := by
  classical
  have hbij : (Finset.univ.filter (fun p : Σ s : Fin k, Fin (r s) => defColEquiv D p ∈ J)).card =
      J.card := by
    refine Finset.card_bij (fun p _ => defColEquiv D p)
      (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun p1 _ p2 _ h => (defColEquiv D).injective h)
      (fun j hj => ⟨(defColEquiv D).symm j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj⟩,
        (defColEquiv D).apply_symm_apply j⟩)
  rw [← hbij]
  have huniv : (Finset.univ : Finset (Σ s : Fin k, Fin (r s))) =
      Finset.univ.sigma (fun s : Fin k => (Finset.univ : Finset (Fin (r s)))) := rfl
  rw [huniv, Finset.filter_sigma, Finset.card_sigma]

lemma finset_coe_encard {α : Type*} [DecidableEq α] (T : Finset α) :
    (T : Set α).encard = (T.card : ℕ∞) := by
  rw [T.finite_toSet.encard_eq_coe_toFinset_card]
  simp

lemma col_injective_and_eRk {α : Type*} {M : Matroid α} {m : ℕ}
    {B_last : Fin (m + 2) → α} (hBlast_inj : Function.Injective B_last)
    (hBlast_base : M.IsBase (Set.range B_last))
    {col : Fin (m + 1) → α} {e_ex : α}
    (hBase_ex : M.IsBase (insert e_ex (Set.range col))) :
    Function.Injective col ∧
    M.Indep (Set.range col) ∧
    (Set.range col).encard = ((m + 1 : ℕ) : ℕ∞) ∧
    M.eRk (Set.range col) = ((m + 1 : ℕ) : ℕ∞) ∧
    M.eRank = ((m + 2 : ℕ) : ℕ∞) := by
  classical
  have hBlast_eq : Set.range B_last = ((Finset.univ.image B_last : Finset α) : Set α) := by
    ext x; simp
  have hBlast_enc : (Set.range B_last).encard = ((m + 2 : ℕ) : ℕ∞) := by
    rw [hBlast_eq, finset_coe_encard, Finset.card_image_of_injective _ hBlast_inj,
      Finset.card_univ, Fintype.card_fin]
  have heRank : M.eRank = ((m + 2 : ℕ) : ℕ∞) := by
    rw [← hBlast_base.encard_eq_eRank, hBlast_enc]
  have hEx_enc : (insert e_ex (Set.range col)).encard = ((m + 2 : ℕ) : ℕ∞) := by
    rw [hBase_ex.encard_eq_eRank, heRank]
  let Tcol : Finset α := Finset.univ.image col
  have hCol_eq : Set.range col = (Tcol : Set α) := by ext x; simp [Tcol]
  have hCol_card_le : Tcol.card ≤ m + 1 := by
    calc Tcol.card ≤ (Finset.univ : Finset (Fin (m + 1))).card := Finset.card_image_le
      _ = m + 1 := by rw [Finset.card_univ, Fintype.card_fin]
  have hIns_eq : insert e_ex (Set.range col) = ((insert e_ex Tcol : Finset α) : Set α) := by
    rw [hCol_eq]; ext x; simp
  have hIns_card : (insert e_ex Tcol).card = m + 2 := by
    rw [hIns_eq, finset_coe_encard] at hEx_enc
    exact Nat.cast_injective hEx_enc
  have hIns_le : (insert e_ex Tcol).card ≤ Tcol.card + 1 := Finset.card_insert_le e_ex Tcol
  have hCol_card : Tcol.card = m + 1 := by omega
  have hinj : Function.Injective col := by
    have hcard_eq : (Finset.univ.image col).card = (Finset.univ : Finset (Fin (m + 1))).card := by
      change Tcol.card = _; rw [hCol_card, Finset.card_univ, Fintype.card_fin]
    exact Set.injOn_univ.mp (by simpa using Finset.card_image_iff.mp hcard_eq)
  have hind : M.Indep (Set.range col) := hBase_ex.indep.subset (Set.subset_insert _ _)
  have hCol_enc : (Set.range col).encard = ((m + 1 : ℕ) : ℕ∞) := by
    rw [hCol_eq, finset_coe_encard, hCol_card]
  exact ⟨hinj, hind, hCol_enc, hind.eRk_eq_encard.trans hCol_enc, heRank⟩

lemma notMem_and_isBase_insert_of_eRk_eq {α : Type*} {M : Matroid α} {m : ℕ}
    {C : Set α} {e : α}
    (hC_fin : C.Finite) (hC_enc : C.encard = ((m + 1 : ℕ) : ℕ∞))
    (hC_eRk : M.eRk C = ((m + 1 : ℕ) : ℕ∞))
    (heRank : M.eRank = ((m + 2 : ℕ) : ℕ∞))
    (hIns_eRk : M.eRk (insert e C) = ((m + 2 : ℕ) : ℕ∞)) :
    e ∉ C ∧ M.IsBase (insert e C) := by
  have he_not : e ∉ C := by
    intro he
    rw [Set.insert_eq_of_mem he, hC_eRk] at hIns_eRk
    have hne : ((m + 1 : ℕ) : ℕ∞) ≠ ((m + 2 : ℕ) : ℕ∞) := by
      intro h; exact absurd (Nat.cast_injective h) (by omega)
    exact hne hIns_eRk
  have hIns_fin : (insert e C).Finite := hC_fin.insert e
  have hIns_enc : (insert e C).encard = ((m + 2 : ℕ) : ℕ∞) := by
    rw [Set.encard_insert_of_notMem he_not, hC_enc]; rfl
  obtain ⟨I, hI⟩ := M.exists_isBasis' (insert e C)
  have hI_fin : I.Finite := hIns_fin.subset hI.subset
  have hI_eq : I = insert e C :=
    hI_fin.eq_of_subset_of_encard_le hI.subset
      (by rw [hI.encard_eq_eRk, hIns_eRk, hIns_enc])
  have hIns_ind : M.Indep (insert e C) := hI_eq ▸ hI.indep
  obtain ⟨B, hB, hsubB⟩ := hIns_ind.exists_isBase_superset
  have hB_enc : B.encard = ((m + 2 : ℕ) : ℕ∞) := hB.encard_eq_eRank.trans heRank
  have hB_eq : insert e C = B :=
    hIns_fin.eq_of_subset_of_encard_le hsubB (by rw [hB_enc, hIns_enc])
  exact ⟨he_not, hB_eq ▸ hB⟩

lemma range_fin_snoc {α : Type*} {n : ℕ} (f : Fin n → α) (a : α) :
    Set.range (Fin.snoc f a) = insert a (Set.range f) := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff]
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.lastCases ?_ ?_ i
    · left; simp
    · intro i0; right; exact ⟨i0, by simp⟩
  · rintro (rfl | ⟨i0, rfl⟩)
    · exact ⟨Fin.last n, by simp⟩
    · exact ⟨i0.castSucc, by simp⟩

lemma injective_fin_snoc {α : Type*} {n : ℕ} {f : Fin n → α} {a : α}
    (hf : Function.Injective f) (ha : a ∉ Set.range f) :
    Function.Injective (Fin.snoc f a) := by
  intro i1 i2
  refine Fin.lastCases ?_ ?_ i1
  · refine Fin.lastCases ?_ ?_ i2
    · intro _; rfl
    · intro j2 h1
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at h1
      exact (ha ⟨j2, h1.symm⟩).elim
  · intro j1
    refine Fin.lastCases ?_ ?_ i2
    · intro h1
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at h1
      exact (ha ⟨j1, h1⟩).elim
    · intro j2 h1
      simp only [Fin.snoc_castSucc] at h1
      exact congrArg Fin.castSucc (hf h1)


lemma false_of_eRk_succ_le_in_deficitCol {α : Type*} {M : Matroid α} (hRF : M.RankFinite)
    {S Cj F1 F2 X : Set α}
    (hX_sub1 : X ⊆ S ∪ F2) (hX_sub2 : X ⊆ S ∪ Cj ∪ F1)
    (heRk_le : M.eRk (S ∪ F2) ≤ M.eRk X)
    (hpref : M.eRk (S ∪ Cj ∪ F1) = M.eRk (S ∪ Cj))
    (hlt : M.eRk (S ∪ Cj) < M.eRk (S ∪ Cj ∪ F2)) : False := by
  have hcl : M.closure X = M.closure (S ∪ F2) :=
    (hRF.isRkFinite X).closure_eq_closure_of_subset_of_eRk_ge_eRk hX_sub1 heRk_le
  have h1 : S ∪ Cj ∪ F2 = Cj ∪ (S ∪ F2) := by ext x; simp only [Set.mem_union]; tauto
  have h2 : M.eRk (Cj ∪ (S ∪ F2)) = M.eRk (Cj ∪ X) := by
    rw [← M.eRk_union_closure_right_eq Cj (S ∪ F2), ← hcl, M.eRk_union_closure_right_eq]
  have h3 : M.eRk (Cj ∪ X) ≤ M.eRk (S ∪ Cj ∪ F1) :=
    M.eRk_mono (Set.union_subset (Set.subset_union_right.trans Set.subset_union_left) hX_sub2)
  have hle : M.eRk (S ∪ Cj ∪ F2) ≤ M.eRk (S ∪ Cj) := by
    rw [h1, h2, ← hpref]; exact h3
  exact not_lt_of_ge hle hlt

/-- **Online Abstract-Matroid Common-Flag Rota Basis Theorem for Rank Increments `≤ 2`**
(generalizing Ercan `arXiv:2612.11136v1`, §5.2, Theorem 28 from vector spaces over fields to
arbitrary abstract matroids `M₀ : Matroid α` without field-representability or ground-set
finiteness hypotheses):
Given `m + 1` bases `B_init : Fin (m + 1) → Fin (m + 2) → α` adapted to a common `k`-step flag
`∅ = F_0 ⊆ F_1 ⊆ ⋯ ⊆ F_k` with minor-quotient rank increments `r s ∈ {1, 2}`
(`∑ s, r s = m + 2`), there exists a single online row placement
`σ_init : Fin (m + 1) → Equiv.Perm (Fin (m + 2))` depending only on `(M₀, D, B_init)` that
simultaneously accepts **every** unconstrained `(m + 2)`-nd basis `B_last : Fin (m + 2) → α` in
**every** rank-preserving matroid extension `M : Matroid α` (`M ↾ F_k = M₀ ↾ F_k`). -/
theorem online_common_flag_rank_increment_le2_rotas_basis {α : Type*}
    (M₀ : Matroid α)
    {k m : ℕ} {r : Fin k → ℕ} (D : ContiguousBlockDecomp k r (m + 1))
    (hr : ∀ s : Fin k, 1 ≤ r s ∧ r s ≤ 2)
    {F : Fin (k + 1) → Set α} (hF0 : F 0 = ∅)
    (hF_mono : ∀ s : Fin k, F s.castSucc ⊆ F s.succ)
    (B_init : Fin (m + 1) → Fin (m + 2) → α)
    (hAdapt : ∀ (i : Fin (m + 1)) (s : Fin k),
      Function.Injective (fun u : Fin (r s) => B_init i (D.equiv ⟨s, u⟩)) ∧
      ((M₀ ↾ F s.succ) ／ F s.castSucc).IsBase
        (Set.range (fun u : Fin (r s) => B_init i (D.equiv ⟨s, u⟩)))) :
    ∃ σ_init : Fin (m + 1) → Equiv.Perm (Fin (m + 2)),
      ∀ (M : Matroid α),
        M ↾ F (Fin.last k) = M₀ ↾ F (Fin.last k) →
        (∃ B₀ : Set α, B₀ ⊆ F (Fin.last k) ∧ M.IsBase B₀) →
        ∀ (B_last : Fin (m + 2) → α),
          Function.Injective B_last →
          M.IsBase (Set.range B_last) →
          ∃ τ : Equiv.Perm (Fin (m + 2)),
            ∀ j : Fin (m + 2),
              Function.Injective
                (Fin.snoc (fun i : Fin (m + 1) => B_init i (σ_init i j)) (B_last (τ j))) ∧
              M.IsBase (Set.range
                (Fin.snoc (fun i : Fin (m + 1) => B_init i (σ_init i j)) (B_last (τ j)))) := by
  classical
  let Q₀ : Fin k → Matroid α := fun s => (M₀ ↾ F s.succ) ／ F s.castSucc
  have hBand : ∀ s : Fin k,
      ∃ πs : Fin (m + 1) → Equiv.Perm (Fin (r s)),
        ∀ d : Fin (m + 1),
          Function.Injective (fun u : Fin (r s) =>
            B_init (cycSub d u.1) (D.equiv ⟨s, πs (cycSub d u.1) u⟩)) ∧
          (Q₀ s).IsBase (Set.range (fun u : Fin (r s) =>
            B_init (cycSub d u.1) (D.equiv ⟨s, πs (cycSub d u.1) u⟩))) := fun s =>
    circulant_rank_le3_rectangular_rota (Q₀ s) (hr s).1 (le_trans (hr s).2 (by omega)) m
      (fun i u => B_init i (D.equiv ⟨s, u⟩)) (fun i => hAdapt i s)
  choose π hπ using hBand
  refine ⟨onlineRowPerm D π, fun M hrest ⟨B₀, hB₀_sub, hB₀⟩ B_last hBlast_inj hBlast_base => ?_⟩
  have hπM : ∀ (s : Fin k) (d : Fin (m + 1)),
      ((M ↾ F s.succ) ／ F s.castSucc).IsBase (Set.range (fun u : Fin (r s) =>
        B_init (cycSub d u.1) (D.equiv ⟨s, π s (cycSub d u.1) u⟩))) := by
    intro s d
    rw [minor_quotient_congr_of_restrict_eq hF_mono hrest s]
    exact (hπ s d).2
  let colFn : Fin (m + 2) → Fin (m + 1) → α := fun j i => B_init i (onlineRowPerm D π i j)
  let C : Fin (m + 2) → Set α := fun j => Set.range (colFn j)
  have hColProps : ∀ j : Fin (m + 2),
      Function.Injective (colFn j) ∧ M.Indep (C j) ∧
      (C j).encard = ((m + 1 : ℕ) : ℕ∞) ∧ M.eRk (C j) = ((m + 1 : ℕ) : ℕ∞) ∧
      M.eRank = ((m + 2 : ℕ) : ℕ∞) := by
    intro j
    obtain ⟨e_ex, hBase_ex⟩ :=
      onlineCol_extends_to_isBase D hr hF0 hF_mono hB₀ hB₀_sub π B_init hπM j
    exact col_injective_and_eRk hBlast_inj hBlast_base hBase_ex
  have heRank : M.eRank = ((m + 2 : ℕ) : ℕ∞) := (hColProps 0).2.2.2.2
  have hRF : M.RankFinite := ⟨Set.range B_last, hBlast_base, Set.finite_range B_last⟩
  let nrk : Set α → ℕ := fun X => (M.eRk X).toNat
  have hnrk : ∀ X : Set α, ((nrk X : ℕ) : ℕ∞) = M.eRk X := fun X =>
    ENat.natCast_toNat (hRF.isRkFinite X).eRk_lt_top.ne
  have hnrk_le : ∀ {X Y : Set α}, nrk X ≤ nrk Y ↔ M.eRk X ≤ M.eRk Y := by
    intro X Y; rw [← Nat.cast_le (α := ℕ∞), hnrk, hnrk]
  let adj : Fin (m + 2) → Finset (Fin (m + 2)) := fun j =>
    Finset.univ.filter (fun x => B_last x ∉ C j ∧ M.IsBase (insert (B_last x) (C j)))
  have hHall : ∀ J : Finset (Fin (m + 2)), J.card ≤ (J.biUnion adj).card := by
    intro J
    let N := J.biUnion adj
    let U := Finset.univ \ N
    have hNU : N.card + U.card = m + 2 := by
      have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ N)
      rw [Finset.card_univ, Fintype.card_fin] at hs
      change U.card + N.card = m + 2 at hs
      omega
    let S : Set α := ((U.image B_last : Finset α) : Set α)
    have hS_ind : M.Indep S := by
      refine hBlast_base.indep.subset ?_
      intro e he
      simp only [S, Finset.coe_image, Set.mem_image] at he
      rcases he with ⟨x, _, rfl⟩
      exact ⟨x, rfl⟩
    have hS_eRk : M.eRk S = (U.card : ℕ∞) := by
      rw [hS_ind.eRk_eq_encard, finset_coe_encard, Finset.card_image_of_injective _ hBlast_inj]
    have hnrk_S0 : nrk (S ∪ F 0) = U.card := by
      rw [hF0, Set.union_empty]
      exact Nat.cast_injective (R := ℕ∞) ((hnrk S).trans hS_eRk)
    have heRk_top : ∀ Z : Set α, F (Fin.last k) ⊆ Z → M.eRk Z = ((m + 2 : ℕ) : ℕ∞) := by
      intro Z hZ
      apply le_antisymm
      · rw [← heRank]; exact M.eRk_le_eRank Z
      · rw [← heRank, ← hB₀.eRk_eq_eRank]; exact M.eRk_mono (hB₀_sub.trans hZ)
    have hnrk_Sk : nrk (S ∪ F (Fin.last k)) = m + 2 :=
      Nat.cast_injective (R := ℕ∞)
        ((hnrk _).trans (heRk_top _ Set.subset_union_right))
    have hCj_le : ∀ {j : Fin (m + 2)}, j ∈ J → M.eRk (S ∪ C j) ≤ ((m + 1 : ℕ) : ℕ∞) := by
      intro j hj
      by_contra hnot
      have hlt : M.eRk (C j) < M.eRk (S ∪ C j) := by
        rw [(hColProps j).2.2.2.1]; exact lt_of_not_ge hnot
      obtain ⟨e, ⟨heSC, henotC⟩, heIns⟩ := Matroid.exists_eRk_insert_eq_add_one_of_lt hlt
      rcases heSC with heS | heC
      · simp only [S, Finset.coe_image, Set.mem_image, Finset.mem_coe] at heS
        rcases heS with ⟨x, hxU, rfl⟩
        rw [(hColProps j).2.2.2.1] at heIns
        have hadj := notMem_and_isBase_insert_of_eRk_eq (Set.finite_range (colFn j))
          (hColProps j).2.2.1 (hColProps j).2.2.2.1 heRank heIns
        have hxN : x ∈ N := Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hadj⟩⟩
        exact (Finset.mem_sdiff.mp hxU).2 hxN
      · exact henotC heC
    have hstep_bound : ∀ s : Fin k,
        (Finset.univ.filter (fun u : Fin (r s) => defColEquiv D ⟨s, u⟩ ∈ J)).card ≤
          nrk (S ∪ F s.succ) - nrk (S ∪ F s.castSucc) := by
      intro s
      let Js := Finset.univ.filter (fun u : Fin (r s) => defColEquiv D ⟨s, u⟩ ∈ J)
      by_cases h0 : Js.card = 0
      · change Js.card ≤ _; rw [h0]; exact Nat.zero_le _
      · by_cases h1 : Js.card = 1
        · change Js.card ≤ _; rw [h1]
          obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < Js.card)
          have hjJ : defColEquiv D ⟨s, u⟩ ∈ J := (Finset.mem_filter.mp hu).2
          let j := defColEquiv D ⟨s, u⟩
          have ⟨hpref, hsuf⟩ := eRk_prefix_suffix_of_deficitCol D hr hF0 hF_mono π B_init hπM
            s u (S ∪ C j) Set.subset_union_right
          have htop_j : M.eRk (S ∪ C j ∪ F s.succ) = ((m + 2 : ℕ) : ℕ∞) := by
            rw [← hsuf]; exact heRk_top _ Set.subset_union_right
          have hlt_j : M.eRk (S ∪ C j) < M.eRk (S ∪ C j ∪ F s.succ) := by
            refine lt_of_le_of_lt (hCj_le hjJ) ?_
            rw [htop_j]; exact Nat.cast_lt.mpr (by omega)
          by_contra hbad
          have hle_nrk : nrk (S ∪ F s.succ) ≤ nrk (S ∪ F s.castSucc) := by
            have hmono : nrk (S ∪ F s.castSucc) ≤ nrk (S ∪ F s.succ) :=
              hnrk_le.mpr (M.eRk_mono (Set.union_subset_union_right S (hF_mono s)))
            omega
          exact false_of_eRk_succ_le_in_deficitCol hRF
            (Set.union_subset_union_right S (hF_mono s))
            (by intro z hz; rcases hz with hzS | hzF; exact Or.inl (Or.inl hzS); exact Or.inr hzF)
            (hnrk_le.mp hle_nrk) hpref hlt_j
        · have hJs_le : Js.card ≤ r s := by
            calc Js.card ≤ (Finset.univ : Finset (Fin (r s))).card := Finset.card_le_univ Js
              _ = r s := by rw [Finset.card_univ, Fintype.card_fin]
          have hs2 : r s = 2 := by have := (hr s).2; omega
          have hJs_eq : Js.card = 2 := by omega
          change Js.card ≤ _; rw [hJs_eq]
          have hJs_univ : Js = Finset.univ :=
            Finset.eq_univ_of_card Js (by rw [hJs_eq, Fintype.card_fin, hs2])
          let u0 : Fin (r s) := ⟨0, by omega⟩
          let u1 : Fin (r s) := ⟨1, by omega⟩
          let y0 : α := B_init 0 (D.equiv ⟨s, π s 0 u0⟩)
          let y1 : α := B_init ⟨m, by omega⟩ (D.equiv ⟨s, π s ⟨m, by omega⟩ u1⟩)
          have ⟨hbase2, hsl_u1, hsl_u0⟩ := onlineColSlice_deficit_r2 D π B_init s hs2 (hπM s)
          let j0 := defColEquiv D ⟨s, u1⟩
          let j1 := defColEquiv D ⟨s, u0⟩
          have hu1_Js : u1 ∈ Js := by rw [hJs_univ]; exact Finset.mem_univ u1
          have hj0J : j0 ∈ J := (Finset.mem_filter.mp hu1_Js).2
          have hu0_Js : u0 ∈ Js := by rw [hJs_univ]; exact Finset.mem_univ u0
          have hj1J : j1 ∈ J := (Finset.mem_filter.mp hu0_Js).2
          have hy0_mem : y0 ∈ C j0 := by
            change y0 ∈ Set.range (colFn j0); dsimp only [colFn]
            rw [onlineCol_eq_iUnion_slice]; refine Set.mem_iUnion.mpr ⟨s, ?_⟩
            rw [show onlineColSlice D π B_init s j0 = {y0} from hsl_u1]; exact Set.mem_singleton y0
          have hy1_mem : y1 ∈ C j1 := by
            change y1 ∈ Set.range (colFn j1); dsimp only [colFn]
            rw [onlineCol_eq_iUnion_slice]; refine Set.mem_iUnion.mpr ⟨s, ?_⟩
            rw [show onlineColSlice D π B_init s j1 = {y1} from hsl_u0]; exact Set.mem_singleton y1
          have ⟨hpref0, hsuf0⟩ := eRk_prefix_suffix_of_deficitCol D hr hF0 hF_mono π B_init hπM
            s u1 (S ∪ C j0) Set.subset_union_right
          have ⟨hpref1, hsuf1⟩ := eRk_prefix_suffix_of_deficitCol D hr hF0 hF_mono π B_init hπM
            s u0 (S ∪ C j1) Set.subset_union_right
          have hlt0 : M.eRk (S ∪ C j0) < M.eRk (S ∪ C j0 ∪ F s.succ) := by
            refine lt_of_le_of_lt (hCj_le hj0J) ?_
            rw [← hsuf0, heRk_top _ Set.subset_union_right]; exact Nat.cast_lt.mpr (by omega)
          have hlt1 : M.eRk (S ∪ C j1) < M.eRk (S ∪ C j1 ∪ F s.succ) := by
            refine lt_of_le_of_lt (hCj_le hj1J) ?_
            rw [← hsuf1, heRk_top _ Set.subset_union_right]; exact Nat.cast_lt.mpr (by omega)
          have hy_sub : ({y0, y1} : Set α) ⊆ F s.succ := by
            have hss := hbase2.subset_ground
            intro z hz
            have hz' : z ∈ F s.succ \ F s.castSucc := by
              simpa [Matroid.contract_ground, Matroid.restrict_ground_eq] using hss hz
            exact hz'.1
          have hspan2 : M.eRk (S ∪ F s.castSucc ∪ {y0, y1}) = M.eRk (S ∪ F s.succ) :=
            eRk_union_eq_of_quotient_isBase (hF_mono s) hbase2 S
          by_contra hbad
          have h0_le : nrk (S ∪ F s.castSucc) ≤ nrk (insert y0 (S ∪ F s.castSucc)) :=
            hnrk_le.mpr (M.eRk_mono (Set.subset_insert _ _))
          have h0_sub1 : insert y0 (S ∪ F s.castSucc) ⊆ S ∪ F s.succ :=
            Set.insert_subset (Or.inr (hy_sub (Or.inl rfl)))
              (Set.union_subset_union_right S (hF_mono s))
          have h1_sub1 : insert y1 (S ∪ F s.castSucc) ⊆ S ∪ F s.succ :=
            Set.insert_subset (Or.inr (hy_sub (Or.inr rfl)))
              (Set.union_subset_union_right S (hF_mono s))
          have h0_le_succ : nrk (insert y0 (S ∪ F s.castSucc)) ≤ nrk (S ∪ F s.succ) :=
            hnrk_le.mpr (M.eRk_mono h0_sub1)
          by_cases hcase : nrk (S ∪ F s.succ) ≤ nrk (insert y0 (S ∪ F s.castSucc))
          · exact false_of_eRk_succ_le_in_deficitCol hRF h0_sub1
              (Set.insert_subset (Or.inl (Or.inr hy0_mem))
                (by intro z hz; rcases hz with hzS | hzF; exact Or.inl (Or.inl hzS); exact Or.inr hzF))
              (hnrk_le.mp hcase) hpref0 hlt0
          · have heq0 : M.eRk (insert y0 (S ∪ F s.castSucc)) ≤ M.eRk (S ∪ F s.castSucc) :=
              hnrk_le.mp (by omega)
            have hcl0 : M.closure (S ∪ F s.castSucc) = M.closure (insert y0 (S ∪ F s.castSucc)) :=
              (hRF.isRkFinite _).closure_eq_closure_of_subset_of_eRk_ge_eRk
                (Set.subset_insert _ _) heq0
            have hset_eq : S ∪ F s.castSucc ∪ {y0, y1} = {y1} ∪ insert y0 (S ∪ F s.castSucc) := by
              ext z; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            have heRk_y1 : M.eRk (S ∪ F s.succ) ≤ M.eRk (insert y1 (S ∪ F s.castSucc)) := by
              rw [← hspan2, hset_eq, ← M.eRk_union_closure_right_eq {y1} (insert y0 (S ∪ F s.castSucc)),
                ← hcl0, M.eRk_union_closure_right_eq, Set.singleton_union]
            exact false_of_eRk_succ_le_in_deficitCol hRF h1_sub1
              (Set.insert_subset (Or.inl (Or.inr hy1_mem))
                (by intro z hz; rcases hz with hzS | hzF; exact Or.inl (Or.inl hzS); exact Or.inr hzF))
              heRk_y1 hpref1 hlt1
    have hsum_le : J.card ≤ ∑ s : Fin k, (nrk (S ∪ F s.succ) - nrk (S ∪ F s.castSucc)) := by
      rw [card_eq_sum_filter_defCol D J]
      exact Finset.sum_le_sum (fun s _ => hstep_bound s)
    have htel : (∑ s : Fin k, (nrk (S ∪ F s.succ) - nrk (S ∪ F s.castSucc))) + nrk (S ∪ F 0) =
        nrk (S ∪ F (Fin.last k)) :=
      fin_sum_sub_telescope (fun x => nrk (S ∪ F x))
        (fun s => hnrk_le.mpr (M.eRk_mono (Set.union_subset_union_right S (hF_mono s))))
    rw [hnrk_S0, hnrk_Sk] at htel
    change J.card ≤ N.card
    omega
  obtain ⟨τ_fn, hτ_inj, hτ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' adj).mp hHall
  let τ : Equiv.Perm (Fin (m + 2)) :=
    Equiv.ofBijective τ_fn ((Fintype.bijective_iff_injective_and_card τ_fn).mpr ⟨hτ_inj, rfl⟩)
  refine ⟨τ, fun j => ?_⟩
  have hj_mem : B_last (τ j) ∉ C j ∧ M.IsBase (insert (B_last (τ j)) (C j)) :=
    (Finset.mem_filter.mp (hτ_mem j)).2
  refine ⟨injective_fin_snoc (hColProps j).1 hj_mem.1, ?_⟩
  rw [range_fin_snoc]
  exact hj_mem.2

end TruthMines.RotasBasisConjecture
