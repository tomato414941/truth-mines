module

public import TruthMines.StrictStability.Effective
public import TruthMines.StrictStability.Universal

/-!
# Undecidability of strict stability of finite rational matrix families

The input consists of ordinary square matrices of a common positive
dimension. No start state, graph constraint, or auxiliary parameters are
part of the question. The reduction varies only the dimension and the
entries, keeping the number of matrices fixed.
-/

@[expose] public noncomputable section

namespace TruthMines.StrictStability

/-- A primitive recursive map from machine indices to valid, nonempty
lists of square rational matrices. Strict stability corresponds to
halting. In particular every switching sequence is allowed. -/
theorem halting_reduction :
    ∃ (k : ℕ) (f : ℕ → Table), 0 < k ∧ Primrec f ∧
      ∀ n : ℕ, ∃ (d : ℕ) (A : Fin k → Matrix (Fin d) (Fin d) ℚ),
        0 < d ∧ f n = table A ∧ (StrictlyStable A ↔ halts n) := by
  classical
  obtain ⟨E,I,hE,hI,D,hD⟩ := universal_clock halts_re
  obtain ⟨U,hU,decU,⟨A⟩⟩ := rational_clock
  have : Nonempty U := A.states
  have hn : ∃ n, ¬halts n := by
    by_contra! h
    apply halts_not_computable
    exact ComputablePred.computable_iff.mpr ⟨fun _ => true, Computable.const _, by
      funext n
      simp [h n]⟩
  obtain ⟨n,hn⟩ := hn
  obtain ⟨_,e,_⟩ := (hD n).mpr hn
  have : Nonempty (Packet D) := ⟨e 0,fun i =>
    ⟨List.replicate (D.speed (e 0) i - 1) false,by simp⟩⟩
  refine ⟨Fintype.card (Packet D),_,Fintype.card_pos,display_primrec D A,fun m =>
    ⟨_,display D A (2^m),Nat.mul_pos (by positivity) (width_pos I U),rfl,?_⟩⟩
  rw [display_iff _ _ (by positivity),hD,not_not]

/-- Even a semidecision procedure for failure of strict stability is
impossible. The recognizer need only be correct on valid inputs. -/
theorem instability_not_re :
    ¬ ∃ p : Table → Prop, REPred p ∧ ∀ (k d : ℕ), 0 < k → 0 < d →
      ∀ A : Fin k → Matrix (Fin d) (Fin d) ℚ, p (table A) ↔ ¬StrictlyStable A := by
  rintro ⟨p,hp,h⟩
  obtain ⟨k,f,hk,hf,hr⟩ := halting_reduction
  apply halts_not_computable
  apply ComputablePred.computable_iff_re_compl_re'.mpr
  refine ⟨halts_re,(hp.comp hf.to_comp).of_eq (fun n => ?_)⟩
  obtain ⟨d,A,hd,he,ha⟩ := hr n
  rw [he,h k d hk hd A,ha]

/-- No algorithm decides uniform exponential stability under arbitrary
switching for nonempty finite families of rational square matrices. -/
theorem strict_stability_undecidable :
    ¬ ∃ test : Table → Bool, Computable test ∧ ∀ (k d : ℕ), 0 < k → 0 < d →
      ∀ A : Fin k → Matrix (Fin d) (Fin d) ℚ, test (table A) = true ↔ StrictlyStable A := by
  rintro ⟨test,ht,h⟩
  have hp : ComputablePred (fun t => test t = true) :=
    ComputablePred.computable_iff.mpr ⟨test,ht,rfl⟩
  exact instability_not_re ⟨_,hp.not.to_re,fun k d hk hd A => not_congr (h k d hk hd A)⟩

end TruthMines.StrictStability
