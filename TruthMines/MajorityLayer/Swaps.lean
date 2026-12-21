module

public import TruthMines.MajorityLayer.GraphBound
public import TruthMines.MajorityLayer.Code

/-!
# Controlled permutations

An unequal pair of control bits forces the two data indices on the left
edge to agree in that position. This counts left pairs, independently of
any assumptions on coefficients.
-/

@[expose] public section

namespace TruthMines.MajorityLayer

open Fintype

variable {r k t : ℕ}

abbrev First (r k : ℕ) := Bits r × Bits k
abbrev Data (k : ℕ) := Bits k × Bits k
abbrev GraphVars (r k : ℕ) := (First r k) × Bits k × Data k
abbrev GraphIndex (r k : ℕ) := First r k × Bits k

def select (a x y : Bit) : Bit := if a = 0 then x else y

def swaps (c : Code r k) (a : First r k) (y : Bits k) : Data k :=
  (fun i => select (c i a.1) (a.2 i) (y i), fun i => select (c i a.1) (y i) (a.2 i))

def valid (c : Code r k) (v : GraphVars r k) : Prop :=
  v.2.2 = swaps c v.1 v.2.1

def onGraph (c : Code r k) (u : GraphIndex r k) : GraphVars r k :=
  (u.1,u.2,swaps c u.1 u.2)

lemma swaps_injective (c : Code r k) : FiberInjective (swaps c) := by
  rintro ⟨v,x⟩ y ⟨w,s⟩ z (h : v = w) he
  subst w
  have hp (i : Fin k) : x i = s i ∧ y i = z i := by
    have h₁ := congrFun (congrArg Prod.fst he) i
    have h₂ := congrFun (congrArg Prod.snd he) i
    by_cases hv : c i v = 0 <;> simp only [swaps, select, hv, ↓reduceIte] at h₁ h₂
    · exact ⟨h₁,h₂⟩
    · exact ⟨h₂,h₁⟩
  exact ⟨Prod.ext rfl (funext fun i => (hp i).1), funext fun i => (hp i).2⟩

private lemma left_indices (c : Code r k) (u v : Bits r) (x y s z : Bits k)
    (h : swaps c (u,x) y = swaps c (v,s) z) (i : Fin k) (hi : i ∉ agree c u v) :
    s i = y i := by
  have h₁ := congrFun (congrArg Prod.fst h) i
  have h₂ := congrFun (congrArg Prod.snd h) i
  rcases bit_cases (c i u) with h₃ | h₃ <;> rcases bit_cases (c i v) with h₄ | h₄ <;>
    simp [agree, swaps, select, h₃, h₄] at hi h₁ h₂
  · exact h₂.symm
  · exact h₁.symm

private lemma swaps_left (c : Code r k) (hc : Separated c) (hk : k = 64 * r) :
    LeftBound (swaps c) (2 ^ (112 * r)) := by
  intro u v huv
  let I := agree c u v
  let pack (w : Bits k × (↥I → Bit)) : Bits k × Bits k :=
    (w.1,fun i => if h : i ∈ I then w.2 ⟨i,h⟩ else w.1 i)
  refine ⟨Finset.univ.image pack, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, card_prod, card_bits, card_fun, ZMod.card, card_coe, ← pow_add]
    have hI : I.card ≤ 48 * r := hc u v huv
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro x y s z h
    refine Finset.mem_image.mpr ⟨(y,fun i => s i.val),Finset.mem_univ _,Prod.ext rfl ?_⟩
    funext i
    by_cases hi : i ∈ I
    · simp [pack,hi]
    · simp [pack,hi,left_indices c u v x y s z h i hi]

variable {K : Type} [Field K] [NeZero (2 : K)]

theorem swaps_bound (h : HasPlanarPrices K)
    {c : Code r k} (hc : Separated c) (hr : r = 322 * t) (hk : k = 64 * r)
    {s : ℕ} {f : GraphVars r k → K} (hf : PhaseSum s f)
    (hs : ∀ v, f v ≠ 0 → valid c v)
    (S : Finset (GraphIndex r k)) (hw : ∀ x ∈ S, f (onGraph c x) ≠ 0) :
    S.card * 2 ^ t ≤ (s ^ 2 + 1) * card (GraphIndex r k) := by
  obtain ⟨T,R,laws⟩ := h
  have h₁ : card (Bits r) = (2 ^ t) ^ 322 := by
    rw [card_bits, ← pow_mul, hr, mul_comm t]
  have h₂ : card (Bits k) = (2 ^ t) ^ 20608 := by
    rw [card_bits, ← pow_mul, hk, hr]
    congr 1
    omega
  have h₃ : card (Data k) = (2 ^ t) ^ 41216 := by
    rw [card_prod, h₂, ← pow_add]
  have hl : LeftBound (swaps c) ((2 ^ t) ^ 36064) := by
    have he : 112 * r = t * 36064 := by omega
    rw [← pow_mul, ← he]
    exact swaps_left c hc hk
  exact graph_bound laws (b := 2 ^ t) (f := fun a b d => f (a,b,d))
    (Nat.one_le_pow _ _ (by decide)) h₁ h₂ h₂ h₃ (swaps_injective c) hl hf
    (fun a b d => hs (a,b,d)) S hw

end TruthMines.MajorityLayer
