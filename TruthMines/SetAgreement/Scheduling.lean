module

public import TruthMines.SetAgreement.Filling
public import TruthMines.SetAgreement.Protocol

/-!
# Reduction to a terminating scheduling rule

Initial cells encode private input alternatives separately at each
process. A rule need only work up to dimension k. The support condition
transfers each individual output set to one legal execution on one
allowed assignment. Different terms may use different executions.
-/

@[expose] public section

namespace TruthMines.SetAgreement

open Finset Function

variable {P X D : Type} [Fintype P] [DecidableEq P] [DecidableEq X] [DecidableEq D]

namespace Box

def encode (ι : P → D ↪ X) (B : Box P D) : Box P X := fun i => (B i).map (ι i)

omit [Fintype P] in
private theorem encode_cut (ι : P → D ↪ X) (B : Box P D) (i : P) (d : D) :
    encode ι (update B i ((B i).erase d)) =
      update (encode ι B) i (((encode ι B) i).erase (ι i d)) := by
  funext j
  by_cases e : j = i
  · subst j
    simp [encode, map_erase]
  · simp [encode,e]

theorem encode_sum (ι : P → D ↪ X) (B : Box P D) (f : Box P X → ZMod 2) :
    (∑ a ∈ cuts (encode ι B), f (cut (encode ι B) a)) =
      ∑ a ∈ cuts B, f (encode ι (cut B a)) := by
  rw [cuts_sum, cuts_sum B (fun C => f (encode ι C))]
  refine sum_congr rfl fun i _ => ?_
  have hi : ((encode ι B) i).card = (B i).card := card_map (ι i)
  rw [hi]
  split
  · simp only [encode_cut]
    change (∑ x ∈ (B i).map (ι i), _) = _
    rw [sum_map]
  · rfl

omit [DecidableEq P] [DecidableEq X] [DecidableEq D] in
theorem dim_encode (ι : P → D ↪ X) (B : Box P D) : (encode ι B).dim = B.dim := by
  simp [dim, weight, encode]

end Box

namespace Filling

open Box

variable {G : Filling P X D} {k : ℕ} {ι : P → D ↪ X} [Fintype D]

/-- Initial cells of the required dimensions must be in the domain. -/
def Starts (G : Filling P X D) (k : ℕ) (ι : P → D ↪ X) : Prop :=
  ∀ B, B.full → B.dim ≤ k → G.live (encode ι B)

private theorem faces_input {f : Box P X → Chain D} (h : G.Chains f)
    (hi : G.Starts k ι) :
    ∃ g : Box P D → Chain D,
      (∀ B O, g B O ≠ 0 → B.full ∧ B.dim ≤ k ∧ G.carries (encode ι B) O) ∧
      ∀ B R, B.full → B.dim ≤ k →
        boundary (g B) R = unitTerm B.dim R + boxFaces univ B (fun C => g C R) := by
  classical
  let g (B : Box P D) := if B.full ∧ B.dim ≤ k then f (encode ι B) else 0
  have supp (B : Box P D) (O : Finset D) (he : g B O ≠ 0) :
      B.full ∧ B.dim ≤ k ∧ G.carries (encode ι B) O := by
    unfold g at he
    split at he
    · rename_i e
      exact ⟨e.1,e.2,h.support (hi B e.1 e.2) he⟩
    · exact False.elim (he rfl)
  refine ⟨g, supp, fun B R hb hk => ?_⟩
  have he : g B = f (encode ι B) := ite_eq_left ⟨hb,hk⟩
  rw [he, h.faces (hi B hb hk), rim, dim_encode, encode_sum ι B (fun C => f C R),
    ← to_boxFaces (fun C => g C R) (fun C hn => (supp C R hn).1)]
  refine congrArg (_ + ·) (sum_congr rfl fun a ha => ?_)
  have ed := dim_cut ha
  have ht : (cut B a).dim ≤ k := by omega
  simp [g, hb.cut ha, ht]

end Filling

namespace Protocol

open Box

variable {A V S : Type} [DecidableEq A] (M : Protocol P A V S D)

/-- Each carried term has a common execution on allowed inputs. -/
def Realizes (G : Filling P X D) (k : ℕ) (ι : P → D ↪ X) : Prop :=
  ∀ B, B.full → B.dim ≤ k → ∀ O, G.carries (encode ι B) O →
    ∃ input w, (∀ i, input i ∈ B i) ∧ ∀ d ∈ O, M.Has (M.run (M.init input) w) d

variable {M} {G : Filling P X D} {k : ℕ} {ι : P → D ↪ X} [Fintype D]

theorem Realizes.labeling (h : M.Realizes G k ι) (hs : M.Safe k)
    (hi : G.Starts k ι) (hw : WellFounded G.Next) :
    ∃ g : Box P D → Chain D, BoxLabeling k g := by
  obtain ⟨f,hf⟩ := G.fill hw
  obtain ⟨g,hg,hg'⟩ := Filling.faces_input hf hi
  refine ⟨g, ?_, hg'⟩
  intro B O hn
  obtain ⟨hb,hk,ho⟩ := hg B O hn
  obtain ⟨x,w,hx,he⟩ := h B hb hk O ho
  obtain ⟨out,hc,ha⟩ := hs x w
  have sub : O ⊆ out := fun d hd => (ha d (he d hd)).1
  refine ⟨hb,(card_le_card sub).trans hc, fun d hd => ?_⟩
  obtain ⟨i,hi⟩ := (ha d (he d hd)).2
  exact ⟨i,hi ▸ hx i⟩

end Protocol

/-- The outstanding construction uses all n processes at the outset.
The source is an arbitrary obstruction-free protocol with n ≥ k + r. -/
def Scheduling : Prop :=
  ∀ {n k r : ℕ} (_ : 0 < k) (_ : k < n) (_ : k + r ≤ n) {V S : Type}
    (M : Protocol (Fin n) (Fin r) V S (Fin n)), M.ObstructionFree →
    ∃ (X : Type) (_ : DecidableEq X) (G : Filling (Fin n) X (Fin n))
      (ι : Fin n → Fin n ↪ X), G.Starts k ι ∧ M.Realizes G k ι ∧ WellFounded G.Next

theorem sharp_of_scheduling (solve : Scheduling) : Sharp := by
  intro n k r hk hkn V S M hs ho
  by_contra ht
  obtain ⟨X, inst, G, ι, hi, h, hw⟩ := solve hk hkn (by omega : k + r ≤ n) M ho
  obtain ⟨g,hg⟩ := h.labeling hs hi hw
  have := hg.bound
  rw [Fintype.card_fin] at this
  omega

end TruthMines.SetAgreement
