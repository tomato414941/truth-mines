import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card

/-!
# Binary labels for dyadic-cycle descent

A full-column-rank binary incidence map of codimension two, whose image
contains no coordinate unit vector, produces three nonzero labels on
its row indices. Every column has label sum zero.
-/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open Function
open scoped BigOperators

private abbrev TwoBits := Fin 2 → ZMod 2

/-- A binary incidence range of prescribed codimension has a coordinate
quotient of that dimension. -/
theorem exists_binary_boundary_quotient {A B : Type*} [Fintype A] [Fintype B]
    (d : ℕ)
    (M : (A → ZMod 2) →ₗ[ZMod 2] (B → ZMod 2))
    (hM : Injective M) (hcard : Fintype.card B = Fintype.card A + d) :
    ∃ L : (B → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2),
      Surjective L ∧ LinearMap.ker L = LinearMap.range M := by
  let U := LinearMap.range M
  have hU : Module.finrank (ZMod 2) U = Fintype.card A := by
    rw [LinearMap.finrank_range_of_inj hM, Module.finrank_fintype_fun_eq_card]
  have hquot : Module.finrank (ZMod 2) ((B → ZMod 2) ⧸ U) = d := by
    have h := U.finrank_quotient_add_finrank
    rw [hU, Module.finrank_fintype_fun_eq_card, hcard] at h
    omega
  let E : ((B → ZMod 2) ⧸ U) ≃ₗ[ZMod 2] (Fin d → ZMod 2) :=
    LinearEquiv.ofFinrankEq _ _ (by
      rw [hquot, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  refine ⟨E.toLinearMap.comp U.mkQ, E.surjective.comp U.mkQ_surjective, ?_⟩
  ext x
  change E (U.mkQ x) = 0 ↔ x ∈ U
  rw [← E.map_zero, E.injective.eq_iff, ← LinearMap.mem_ker, U.ker_mkQ]

private def boundaryColor (i : Fin 3) : TwoBits :=
  fun j => if ((i.val + 1) / (2 ^ j.val)) % 2 = 0 then 0 else 1

private theorem boundaryColor_surj_nonzero :
    ∀ v : TwoBits, v ≠ 0 → ∃ i : Fin 3, boundaryColor i = v := by decide

private theorem boundaryColor_injective : Injective boundaryColor := by
  intro x y h
  have hc : ∀ a b : Fin 3, boundaryColor a = boundaryColor b → a = b := by decide
  exact hc x y h

private theorem boundaryColor_rainbow :
    ∀ a b c : Fin 3, boundaryColor a + boundaryColor b + boundaryColor c = 0 →
      ∀ d : Fin 3, (a = d ∧ b ≠ d ∧ c ≠ d) ∨
        (a ≠ d ∧ b = d ∧ c ≠ d) ∨ (a ≠ d ∧ b ≠ d ∧ c = d) := by decide

/-- A linear two-bit label map gives the three-colour boundary data when
the cubic columns vanish and the coordinate units and two-entry cuts do not. -/
theorem exists_three_color_boundary_labels_of_map {A B D : Type*} [DecidableEq B]
    (L : (B → ZMod 2) →ₗ[ZMod 2] TwoBits) (N : A → Finset B) (P : D → Finset B)
    (hN : ∀ a, (N a).card = 3)
    (hcol : ∀ a, L (∑ b ∈ N a, Pi.single b (1 : ZMod 2)) = 0)
    (hP : ∀ d, (P d).card = 2)
    (hcut : ∀ d, L (∑ b ∈ P d, Pi.single b (1 : ZMod 2)) ≠ 0)
    (hLne : ∀ b, L (Pi.single b (1 : ZMod 2)) ≠ 0) :
    ∃ c : B → Fin 3, (∀ a i, ∃! b, b ∈ N a ∧ c b = i) ∧
      ∀ d, Set.InjOn c ↑(P d) := by
  classical
  choose c hc using fun b => boundaryColor_surj_nonzero _ (hLne b)
  refine ⟨c, ?_, ?_⟩
  · intro a i
    obtain ⟨p, q, r, hpq, hpr, hqr, heq⟩ := Finset.card_eq_three.mp (hN a)
    have hz : (∑ b ∈ N a, boundaryColor (c b)) = 0 := by
      simp only [hc]
      rw [← map_sum]
      exact hcol a
    rw [heq, Finset.sum_insert (by simp [hpq, hpr]), Finset.sum_insert (by simp [hqr]),
      Finset.sum_singleton, ← add_assoc] at hz
    rcases boundaryColor_rainbow _ _ _ hz i with h | h | h
    · refine ⟨p, by simp [heq, h.1], fun b hb => ?_⟩
      rcases (by simpa only [heq, Finset.mem_insert, Finset.mem_singleton] using hb.1 :
        b = p ∨ b = q ∨ b = r) with rfl | rfl | rfl
      · rfl
      · exact (h.2.1 hb.2).elim
      · exact (h.2.2 hb.2).elim
    · refine ⟨q, by simp [heq, h.2.1], fun b hb => ?_⟩
      rcases (by simpa only [heq, Finset.mem_insert, Finset.mem_singleton] using hb.1 :
        b = p ∨ b = q ∨ b = r) with rfl | rfl | rfl
      · exact (h.1 hb.2).elim
      · rfl
      · exact (h.2.2 hb.2).elim
    · refine ⟨r, by simp [heq, h.2.2], fun b hb => ?_⟩
      rcases (by simpa only [heq, Finset.mem_insert, Finset.mem_singleton] using hb.1 :
        b = p ∨ b = q ∨ b = r) with rfl | rfl | rfl
      · exact (h.1 hb.2).elim
      · exact (h.2.1 hb.2).elim
      · rfl
  · intro d
    obtain ⟨p, q, hpq, heq⟩ := Finset.card_eq_two.mp (hP d)
    have hcne : c p ≠ c q := by
      intro hc_eq
      apply hcut d
      rw [map_sum, heq, Finset.sum_insert (by simp [hpq]), Finset.sum_singleton,
        ← hc p, ← hc q, hc_eq]
      exact funext fun j => CharTwo.add_self_eq_zero _
    intro x hx y hy he
    simp only [Finset.mem_coe, heq, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact (hcne he).elim
    · exact (hcne he.symm).elim
    · rfl

/-- A binary incidence map with two more rows than columns can certify proper
three-colour boundary labels. A cubic column sees every colour once, and an omitted
two-entry column outside the image sees two different colours. -/
theorem exists_three_color_boundary_labels {A B D : Type*} [Fintype A] [Fintype B]
    [DecidableEq B] (M : (A → ZMod 2) →ₗ[ZMod 2] (B → ZMod 2))
    (N : A → Finset B) (P : D → Finset B)
    (hM : Injective M) (hcard : Fintype.card B = Fintype.card A + 2)
    (hN : ∀ a, (N a).card = 3)
    (hcol : ∀ a, (∑ b ∈ N a, Pi.single b (1 : ZMod 2)) ∈ LinearMap.range M)
    (hP : ∀ d, (P d).card = 2)
    (hcut : ∀ d, (∑ b ∈ P d, Pi.single b (1 : ZMod 2)) ∉ LinearMap.range M)
    (hunit : ∀ b, Pi.single b (1 : ZMod 2) ∉ LinearMap.range M) :
    ∃ c : B → Fin 3, (∀ a i, ∃! b, b ∈ N a ∧ c b = i) ∧
      ∀ d, Set.InjOn c ↑(P d) := by
  classical
  obtain ⟨L, -, hL⟩ := exists_binary_boundary_quotient 2 M hM hcard
  have hLne (b : B) : L (Pi.single b 1) ≠ 0 := by
    intro h
    exact hunit b (hL ▸ LinearMap.mem_ker.mpr h)
  exact exists_three_color_boundary_labels_of_map L N P hN
    (fun a => LinearMap.mem_ker.mp (hL.symm ▸ hcol a)) hP
    (fun d h => hcut d (hL ▸ LinearMap.mem_ker.mpr h)) hLne

/-- The number of retained deficient vertices and discarded incidences when a
colour is deleted. A degree-two centre with two different colours loses one
retained incidence precisely when it sees the deleted colour. -/
def threeColorDeletionLoss {B D : Type*} [DecidableEq B] [Fintype D]
    (c : B → Fin 3) (R : Finset B) (P : D → Finset B) (i : Fin 3) : ℕ :=
  (R.filter fun b => c b ≠ i).card +
    ∑ d, if i ∈ (P d).image c then 1 else 0

/-- At most two of the three deletions pay for a given retained deficient vertex
or for a given two-colour centre. The best deletion therefore pays at most
two thirds of the total boundary size, rounded down. -/
theorem exists_three_color_deletion_with_loss_le {B D : Type*} [DecidableEq B] [Fintype D]
    (c : B → Fin 3) (R : Finset B) (P : D → Finset B) (hP : ∀ d, ((P d).image c).card = 2)
    (k : ℕ) (hk : 2 * (R.card + Fintype.card D) < 3 * (k + 1)) :
    ∃ i, threeColorDeletionLoss c R P i ≤ k := by
  classical
  have hr (b : B) : (∑ i : Fin 3, if c b ≠ i then 1 else 0 : ℕ) = 2 := by
    have h : ∀ j : Fin 3, (∑ i : Fin 3, if j ≠ i then 1 else 0 : ℕ) = 2 := by decide
    exact h (c b)
  have hsum : (∑ i : Fin 3, threeColorDeletionLoss c R P i) =
      2 * (R.card + Fintype.card D) := by
    simp only [threeColorDeletionLoss, Finset.sum_add_distrib, Finset.card_filter]
    rw [Finset.sum_comm (s := Finset.univ) (t := R),
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    have hp (d : D) :
        (∑ i : Fin 3, if i ∈ (P d).image c then 1 else 0 : ℕ) = 2 := by
      rw [← Finset.card_filter]
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact hP d
    calc
      _ = (∑ _b ∈ R, (2 : ℕ)) + ∑ _d : D, (2 : ℕ) :=
        congrArg₂ (· + ·) (Finset.sum_congr rfl fun b _ => hr b)
          (Finset.sum_congr rfl fun d _ => hp d)
      _ = _ := by simp [Nat.add_mul, Nat.mul_comm]
  by_contra! h
  rw [Fin.sum_univ_three] at hsum
  have h0 := h (0 : Fin 3)
  have h1 := h (1 : Fin 3)
  have h2 := h (2 : Fin 3)
  omega

end TruthMines.ErdosGyarfasPowerTwoCycles
