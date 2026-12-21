-- SPDX-License-Identifier: MIT
module

public import Mathlib.Computability.Partrec

/-!
# Effective search and iteration

The predicate tests one candidate at a time. Totality comes from a separate
mathematical existence proof. No computable bound on the first passing
candidate is assumed.
-/

@[expose] public section
namespace TruthMines.BooleanOracle.Search
noncomputable section
variable {X Y : Type} [Primcodable X] [Primcodable Y]

theorem select (p : X → Y → Bool) (hp : Computable₂ p) (hy : ∀ x, ∃ y, p x y = true) :
    ∃ g : X → Y, Computable g ∧ ∀ x, p x (g x) = true := by
  let check (x : X) (m : ℕ) := (Encodable.decode (α := Y) m).bind
    (fun y ↦ bif p x y then some y else none)
  have hc : Computable₂ check := by
    apply Computable₂.mk
    exact (Computable.decode.comp Computable.snd).option_bind
      (Computable₂.mk ((hp.comp (Computable.fst.comp Computable.fst)
        Computable.snd).cond (Computable.option_some.comp Computable.snd) (Computable.const none)))
  have hdom (x : X) : (Nat.rfindOpt (check x)).Dom := by
    obtain ⟨y,he⟩ := hy x
    apply Nat.rfindOpt_dom.mpr
    exact ⟨Encodable.encode y,y,by simp [check,he]⟩
  refine ⟨fun x ↦ (Nat.rfindOpt (check x)).get (hdom x),
    (Partrec.rfindOpt hc).of_eq_tot (fun x ↦ Part.get_mem (hdom x)),?_⟩
  intro x
  obtain ⟨m,hm⟩ := Nat.rfindOpt_spec (Part.get_mem (hdom x))
  change p x ((Nat.rfindOpt (check x)).get (hdom x)) = true
  revert hm
  generalize (Nat.rfindOpt (check x)).get (hdom x) = v
  intro hm
  unfold check at hm
  cases h : (Encodable.decode (α := Y) m) with
  | none => simp [h] at hm
  | some y =>
    by_cases he : p x y
    · simp [h,he] at hm
      exact (congrArg (p x) hm).symm.trans he
    · simp [h,he] at hm

def iterate (x : X) (g : ℕ × X → X) : ℕ → X
  | 0 => x
  | i+1 => g (i,iterate x g i)

lemma computable_iterate (x : X) {g : ℕ × X → X} (hg : Computable g) :
    Computable (iterate x g) := by
  have h := Computable.nat_rec (h := fun _ : ℕ ↦ g) Computable.id (Computable.const x)
    (Computable₂.mk (hg.comp Computable.snd))
  exact h.of_eq (fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => simp only [id_eq,iterate] at *; rw [ih])

end
end TruthMines.BooleanOracle.Search
