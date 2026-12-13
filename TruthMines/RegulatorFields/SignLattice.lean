module

public import TruthMines.RegulatorFields.SignLabels
import TruthMines.RegulatorFields.JointIndependence
import Mathlib.Tactic.Abel

/-!
# Prescribed order using singleton and triple weights

The generators are individual signs and sums of the three nontrivial
signs in a plane. The labels give a functional modulo n detecting the
target sign. The adjacent triples give a relation for its nth multiple.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.Signs

open scoped Classical

variable {G : Type} [Group G] {D : Subgroup G} {u : signs D} {n : ℕ}

def elementary (D : Subgroup G) : Set (G → ℚ) := {w |
  (∃ a : signs D, a ≠ 1 ∧ weight a = w) ∨
    ∃ a b : signs D, a ≠ 1 ∧ b ≠ 1 ∧ a*b ≠ 1 ∧
      weight a + weight b + weight (a*b) = w}

lemma elementary_finite [Finite G] (D : Subgroup G) : (elementary D).Finite := by
  refine ((Set.finite_range (@weight G _ D)).union (Set.finite_range
    (fun p : signs D × signs D => weight p.1 + weight p.2 + weight (p.1*p.2)))).subset ?_
  rintro _ (⟨a,_,rfl⟩|⟨a,b,_,_,_,rfl⟩)
  · exact Or.inl (Set.mem_range_self a)
  · exact Or.inr ⟨(a,b),rfl⟩

namespace Labels

variable (L : Labels u n) (l : (G → ℚ) →ₗ[ℚ] ℚ)

/-- Retain elementary generators with integral label divisible by n. -/
def relations (D : Subgroup G) (l : (G → ℚ) →ₗ[ℚ] ℚ) (n : ℕ) : Set (G → ℚ) :=
  {w | w ∈ elementary D ∧ ∃ a : ℤ, l w = a • (n : ℚ)}

variable (hl : ∀ a, l (weight a) = (L.f a : ℚ))

include hl in
theorem necessary {m : ℕ} (hm : m • weight u ∈ Submodule.span ℤ (relations D l n)) : n ∣ m := by
  have he : ∃ a : ℤ, l (m • weight u) = a • (n : ℚ) := by
    generalize m • weight u = x at hm ⊢
    induction hm using Submodule.span_induction with
    | mem _ h => exact h.2
    | zero => exact ⟨0,by simp⟩
    | add _ _ _ _ h k =>
      obtain ⟨a,ha⟩ := h
      obtain ⟨b,hb⟩ := k
      exact ⟨a+b,by rw [map_add,ha,hb,add_smul]⟩
    | smul a _ _ h =>
      obtain ⟨b,hb⟩ := h
      exact ⟨a*b,by rw [map_zsmul,hb,mul_smul]⟩
  obtain ⟨a,ha⟩ := he
  rw [map_nsmul,hl,L.target,Int.cast_one,nsmul_eq_mul,mul_one,zsmul_eq_mul,mul_comm] at ha
  have hm' : (n : ℤ) ∣ (m : ℤ) := ⟨a,by exact_mod_cast ha⟩
  exact_mod_cast hm'

include hl in
theorem sufficient :
    n • weight u ∈ Submodule.span ℤ (relations D l n) := by
  let M := Submodule.span ℤ (relations D l n)
  let r (a : signs D) := M.mkQ (weight a)
  have he {a} (h : L.f a ≠ n + 2) : a ≠ 1 := fun e => h (e ▸ L.one)
  have single {a} (h : L.f a ≠ n + 2) (ha : (n : ℤ) ∣ L.f a) : r a = 0 := by
    obtain ⟨k,hk⟩ := ha
    apply (Submodule.Quotient.mk_eq_zero M).mpr
    exact Submodule.subset_span (show weight a ∈ relations D l n from
      ⟨Or.inl ⟨_,he h,rfl⟩,k,by rw [hl,hk,Int.cast_mul,Int.cast_natCast,zsmul_eq_mul,mul_comm]⟩)
  have line {a b} (ha : L.f a ≠ n + 2) (hb : L.f b ≠ n + 2)
      (hc : L.f (a*b) ≠ n + 2) (hs : L.f a + L.f b + L.f (a*b) = 0) :
      r a + r b + r (a*b) = 0 := by
    simp only [r,← map_add]
    apply (Submodule.Quotient.mk_eq_zero M).mpr
    refine Submodule.subset_span (show _ ∈ relations D l n from
      ⟨Or.inr ⟨a,b,he ha,he hb,he hc,rfl⟩,0,?_⟩)
    rw [map_add,map_add,hl,hl,hl,← Int.cast_add,← Int.cast_add,hs,Int.cast_zero,zero_smul]
  have hy : r L.y = 0 := single (by rw [L.offset]; omega) (by rw [L.offset]; exact dvd_zero _)
  have hv (i) : r (L.y * L.v i) = -r (L.v i) := by
    have hh := line (a := L.y) (b := L.v i) (by rw [L.offset];omega) (by rw [L.left];omega)
      (by rw [L.right];omega) (by rw [L.offset,L.left,L.right];omega)
    rw [hy,zero_add,add_comm,add_eq_zero_iff_eq_neg] at hh
    exact hh
  have hd (i) : r (edge L.v L.y i) = -r u := by
    have hz : r (u * edge L.v L.y i) = 0 :=
      single (by rw [L.translate];omega) (by rw [L.translate];exact dvd_zero _)
    have hh := line (a := u) (b := edge L.v L.y i) (by rw [L.target];omega)
      (by rw [L.step];omega) (by rw [L.translate];omega) (by rw [L.target,L.step,L.translate];omega)
    rw [hz,add_zero,add_comm,add_eq_zero_iff_eq_neg] at hh
    exact hh
  have step (i : Fin n) : r (L.v i.succ) = r (L.v i.castSucc) - r u := by
    have hh := line (a := L.v i.castSucc) (b := L.y * L.v i.succ)
      (by rw [L.left];omega) (by rw [L.right];omega)
      (by rw [← edge,L.step];omega) (by rw [L.left,L.right,← edge,L.step];simp)
    rw [hv,← edge,hd] at hh
    apply eq_of_sub_eq_zero
    rw [← neg_eq_zero,← hh]
    abel
  have allv (i : Fin (n+1)) : r (L.v i) = -(i.val • r u) := by
    induction i using Fin.induction with
    | zero =>
      rw [Fin.val_zero,zero_smul,neg_zero]
      exact single (by rw [L.left];omega) (by rw [L.left];simp)
    | succ i ih =>
      rw [step,ih,Fin.val_castSucc,Fin.val_succ,add_smul,one_smul]
      abel
  have ht := allv (Fin.last n)
  have hc : r (L.v (Fin.last n)) = 0 := single (by rw [L.left];omega) (by rw [L.left];simp)
  rw [hc,Fin.val_last,eq_comm,neg_eq_zero] at ht
  apply (Submodule.Quotient.mk_eq_zero M).mp
  change M.mkQ (n • weight u) = 0
  rw [map_nsmul]
  exact ht

end Labels

theorem prescribed [Fintype G] [Fintype (signs D)] (hu : u ≠ 1)
    (h : 2 ^ (n + 2) < Fintype.card (signs D)) :
    ∃ S : Set (G → ℚ), S.Finite ∧ S ⊆ elementary D ∧
      ∀ m : ℕ, m • weight u ∈ Submodule.span ℤ S ↔ n ∣ m := by
  obtain ⟨L⟩ := labels hu h
  obtain ⟨l,hl⟩ := Parameters.extend_assignment (independent D) (fun a => (L.f a : ℚ))
  have hs : Labels.relations D l n ⊆ elementary D := fun _ h => h.1
  refine ⟨_,(elementary_finite D).subset hs,hs,fun m => ⟨L.necessary l hl,?_⟩⟩
  rintro ⟨a,rfl⟩
  rw [mul_comm,mul_smul]
  exact nsmul_mem (L.sufficient l hl) _

end TruthMines.RegulatorFields.Signs
