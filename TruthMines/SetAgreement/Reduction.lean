module

public import TruthMines.SetAgreement.Parity
public import TruthMines.SetAgreement.Projection

/-!
# From compatible execution chains to the sharp lower bound

Assign each process its own name as its proposal. The only required
support property of a chain is that every nonzero coefficient be
witnessed by a single execution of the corresponding set of processes.
No cardinality bound or validity hypothesis is used in this property.
-/

@[expose] public section

namespace TruthMines.SetAgreement

variable {P A V S : Type} [DecidableEq P] [DecidableEq A]

namespace Protocol

variable (M : Protocol P A V S P)

def Supported (f : Counts P) : Prop :=
  ∀ {Q D O}, D ⊆ Q → f Q D O ≠ 0 → M.Attains (M.init id) Q O

variable [Fintype P] {M} {k s : ℕ} {f : Counts P}

theorem Safe.coherent (hs : M.Safe k) (hc : Compatible s f) (hw : M.Supported f) :
    Coherent s f :=
  ⟨hc, fun h hn => hs.subset (hw h hn)⟩

theorem Safe.size (hs : M.Safe k) (hc : Compatible s f) (hw : M.Supported f)
    (Q : Finset P) : Q.card ≤ k + s := by
  by_cases e : s ≤ Q.card
  · obtain ⟨D, hd, he, hn⟩ := (hs.coherent hc hw).occurs Q e
    exact he ▸ Nat.add_le_add_right (hs.card (hw hd hn)) s
  · omega

end Protocol

/-- A sufficient execution construction. Without using validity or an agreement
bound, construct a system of chains using at most r − 1 spare processes for
a nonempty register bank. With zero registers, take no spares. -/
def ChainConstruction : Prop :=
  ∀ {n r : ℕ} (_ : r < n) {V S : Type} (M : Protocol (Fin n) (Fin r) V S (Fin n)),
    M.ObstructionFree → ∃ f, Compatible (r - 1) f ∧ M.Supported f

theorem sharp_of_chains (build : ChainConstruction) : Sharp := by
  intro n k r hk hkn V S M hs ho
  by_contra ht
  obtain ⟨f, hc, hw⟩ := build (by omega : r < n) M ho
  have h := hs.size hc hw Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at h
  omega

end TruthMines.SetAgreement
