module

public import TruthMines.ModularSwitch.Record

/-!
# The character list can be shared across all paddings
-/

@[expose] public section

noncomputable section

namespace TruthMines.ModularSwitch

open Finset

variable {K : Type} [Field K] {p a c r b t N q n s J : ℕ}

/-- The Boolean target lifted to the field, after the input dilation. -/
def profile (K : Type) [Field K] (J : ℕ) (R : ZMod q → Bool) (j : ZMod q) : K :=
  if R ((J : ZMod q) * j) then 1 else 0

theorem profile_varies [NeZero q] (hJ : Nat.Coprime J q)
    {R : ZMod q → Bool} (hR : ∃ u v, R u ≠ R v) :
    ∃ u v, profile K J R u ≠ profile K J R v := by
  obtain ⟨x, y, he⟩ := hR
  have hs := Finite.surjective_of_injective ((ZMod.isUnit_iff_coprime J q).mpr hJ).mul_right_injective
  obtain ⟨u, hu⟩ := hs x
  obtain ⟨v, hv⟩ := hs y
  refine ⟨u, v, ?_⟩
  change (J : ZMod q)*u = x at hu
  change (J : ZMod q)*v = y at hv
  unfold profile
  rw [hu, hv]
  cases e : R x <;> cases e' : R y <;> simp_all

/-- Changing the padding changes the bottom offsets only. Hence one
list of frequencies serves every padding, for any target that is a
function of the weight. -/
theorem shifted_list [Fact p.Prime] [Fact r.Prime] [CharP K r]
    {ζ : K} (hz : IsPrimitiveRoot ζ (p^c)) (hm : ((p^c:ℕ) : K) ≠ 0)
    (hcop : Nat.Coprime (p^a) (r^b)) (ht : t = copies (p^a) (p^c))
    (e : Layout t N q n) {C : Bank n s (p^c)}
    {A : ZMod (p^a * r^b) → Bool} {g : ℕ → Bool}
    (h : ∀ x : Point n, A (C.total x : ZMod (p^a * r^b)) = g x.card) :
    ∃ S : Finset (Freq N (p^c)), S.card ≤ (1+s*p^c)^((r^b-1)*tests (p^a) (p^c)) ∧
      ∀ j ≤ q, InList (wave ζ) S
        (fun x : Point N => if g (p^a*p^c*(x.card + j)) then (1:K) else 0) := by
  let B (z : Point q) (M : Mask t (p^a*p^c)) := asData e C M.val z
  refine ⟨recordSet (B ∅) (r^b), ?_, ?_⟩
  · have hh := record_card (B ∅) (r^b)
    rw [card_mask] at hh
    rw [tests, ← ht]
    exact hh
  intro j hj
  let z : Point q := pad j hj
  obtain ⟨F, hF⟩ := recover hcop ht e h z
  have hf := record_table hz hm (B z) (fun w => if F w then 1 else 0)
  have hval (x : Point N) :
      F (record (r^b) (B z) x) = g (p^a*p^c*(x.card + j)) := by
    rw [show F (record (r^b) (B z) x) = _ from hF x]
    simp only [z, pad_size]
  simp only [hval] at hf
  exact hf


end TruthMines.ModularSwitch
