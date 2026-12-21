module

public import TruthMines.MixedCut.Shrink

/-!
# Approximating arbitrary ternary formulas over the Boolean cube
-/

@[expose] public section

noncomputable section

namespace TruthMines.MixedCut

open Finset

open MvPolynomial

variable {n h s t k l d : ℕ}

def Approximates (t d s : ℕ) (f : Point n → ZMod 3) : Prop :=
  ∃ P : Poly n 3, P.totalDegree ≤ d ∧
    (univ.filter fun x => value P x ≠ f x).card * 3^t ≤ s*2^n

theorem approximate_node {size : Fin k → ℕ} {f : Fin k → Point n → ZMod 3}
    (ih : ∀ j, Approximates t d (size j) (f j))
    (A : Fin l → Fin k → ZMod 3) (c : Fin l → ZMod 3) (a b : ZMod 3) :
    Approximates t (2*t*d) ((∑ j, size j)+1) (testGate A c a b f) := by
  unfold Approximates at ih
  choose P hP hbad using ih
  let Q : Fin l → Poly n 3 := fun i => C (c i) + linPoly (A i) P
  have hQ (i : Fin l) : (Q i).totalDegree ≤ d :=
    (totalDegree_add _ _).trans (max_le (by simp) (linPoly_degree _ hP))
  obtain ⟨R, hR, hE⟩ := gate_approx hQ a b t
  refine ⟨R, hR, ?_⟩
  let S := fun j => univ.filter fun x => value (P j) x ≠ f j x
  let T := univ.filter fun x => value R x ≠ if vals Q x = 0 then a else b
  have sub : (univ.filter fun x => value R x ≠ testGate A c a b f x) ⊆
      univ.biUnion S ∪ T := by
    intro x hx
    apply mem_union.mpr
    by_cases he : ∀ j, value (P j) x = f j x
    · right
      have hv : vals Q x = 0 ↔ ∀ i, c i + ∑ j, A i j * f j x = 0 := by
        rw [vals_zero]
        have gg (i : Fin l) : value (Q i) x = c i + comb (A i) (fun j => value (P j) x) := by
          rw [← linPoly_value]
          simp [Q, value]
        simp only [gg, comb, he]
      exact mem_filter.mpr ⟨mem_univ _, by simpa only [hv, testGate] using (mem_filter.mp hx).2⟩
    · push Not at he
      obtain ⟨j, hj⟩ := he
      exact Or.inl (mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨mem_univ _, hj⟩⟩)
  apply le_trans (Nat.mul_le_mul_right _ ((card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right card_biUnion_le _))))
  rw [add_mul, add_mul, one_mul, sum_mul, sum_mul]
  exact Nat.add_le_add (sum_le_sum fun i _ => hbad i) hE

theorem approximate {f : Point n → ZMod 3} (hf : Three n h s f) (ht : 1 ≤ t) :
    Approximates t ((2*t)^h) s f := by
  induction hf with
  | leaf P hp => exact ⟨P, by simpa using hp, by simp⟩
  | node _ A c a b ih =>
    rw [pow_succ']
    exact approximate_node ih A c a b
  | weaken _ hh hs ih =>
    obtain ⟨P, hp, hE⟩ := ih
    exact ⟨P, hp.trans (Nat.pow_le_pow_right (by omega) hh),
      hE.trans (Nat.mul_le_mul_right _ hs)⟩


end TruthMines.MixedCut
