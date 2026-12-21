module

public import TruthMines.MixedCut.Degree

/-!
# A binary difference through complementary restrictions
-/

@[expose] public section

noncomputable section

namespace TruthMines.MixedCut

open Finset

open MvPolynomial

variable {n m p r : ℕ}

/-- In a substitution of degree one, changing constant terms only
affects the lower-degree part. -/
theorem diff_plug {f g : Fin n → Poly m p}
    (hf : ∀ i, (f i).totalDegree ≤ 1) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (hc : ∀ i, (f i - g i).totalDegree = 0)
    {P : Poly n p} (h : P.totalDegree ≤ r+1) :
    (plug f P - plug g P).totalDegree ≤ r := by
  let F := fun (u : ℕ) (A : Poly n p) =>
    (plug f A).totalDegree ≤ u ∧
    (u = 0 → plug f A = plug g A) ∧
    (plug f A - plug g A).totalDegree ≤ u-1
  suffices hF : F (r+1) P from hF.2.2
  refine degree_induction (F := F) ?_ ?_ ?_ P h
  · intro u v; simp [F]
  · intro u A B ha hb
    simp only [F, map_add]
    refine ⟨(totalDegree_add _ _).trans (max_le ha.1 hb.1),
      fun hu => congrArg₂ (· + ·) (ha.2.1 hu) (hb.2.1 hu), ?_⟩
    rw [add_sub_add_comm]
    exact (totalDegree_add _ _).trans (max_le ha.2.2 hb.2.2)
  · intro u A i ha
    simp only [F, map_mul, plug_X, Nat.add_sub_cancel]
    refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add ha.1 (hf i)), by simp, ?_⟩
    rw [show plug f A * f i - plug g A * g i =
      plug f A * (f i - g i) + (plug f A - plug g A) * g i by ring]
    apply (totalDegree_add _ _).trans
    refine max_le ((totalDegree_mul _ _).trans (by rw [hc, add_zero]; exact ha.1)) ?_
    by_cases hu : u = 0
    · rw [ha.2.1 hu, sub_self, zero_mul, totalDegree_zero]
      exact Nat.zero_le _
    · exact (totalDegree_mul _ _).trans
        ((Nat.add_le_add ha.2.2 (hg i)).trans (by omega))


end TruthMines.MixedCut
