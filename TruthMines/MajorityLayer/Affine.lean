module

public import TruthMines.MajorityLayer.Fourier

/-!
# Affine substitutions of the inputs
-/

@[expose] public section

namespace TruthMines.MajorityLayer

variable {V W K : Type} [AddCommGroup V] [Module Bit V] [AddCommGroup W] [Module Bit W]
  [Field K]

/-- An affine map on binary spaces is characterized by the addition law. -/
def BinaryAffine (u : V → W) : Prop :=
  ∀ x y, u (x + y) = u x + u y + u 0

namespace BinaryAffine

variable {u : V → W}

omit [Module Bit V] in
lemma triple (hu : BinaryAffine u) (x y z : V) : u (x + y + z) = u x + u y + u z := by
  rw [hu, hu x y, add_right_comm (u x + u y) (u 0) (u z), add_assoc, double_zero, add_zero]

def linearPart (hu : BinaryAffine u) : V →ₗ[Bit] W where
  toFun x := u x + u 0
  map_add' x y := by
    rw [hu, add_assoc (u x + u y), add_add_add_comm (u x) (u 0)]
  map_smul' t x := by
    rcases bit_cases t with rfl | rfl <;> simp [double_zero]

lemma value (hu : BinaryAffine u) (x : V) : u x = hu.linearPart x + u 0 := by
  change u x = u x + u 0 + u 0
  rw [add_assoc, double_zero, add_zero]

lemma quadratic (hu : BinaryAffine u) {q : W → Bit} (hq : Quadratic q) :
    Quadratic (q ∘ u) := by
  obtain ⟨B,hB⟩ := hq
  refine ⟨B.compl₁₂ hu.linearPart hu.linearPart, ?_⟩
  intro x y
  simp only [Function.comp_apply, LinearMap.compl₁₂_apply]
  rw [hu.value (x+y), hu.value x, hu.value y, map_add]
  simp only [hB, map_add, LinearMap.add_apply]
  grind

lemma phase (hu : BinaryAffine u) {f : W → K} (hf : IsPhase f) :
    IsPhase (f ∘ u) := by
  obtain ⟨p,q,c,hp,hq,e⟩ := hf
  refine ⟨p ∘ u, q ∘ u, c, ?_, hu.quadratic hq, ?_⟩
  · intro x y z hx hy hz
    change p (u (x+y+z))
    rw [hu.triple]
    exact hp _ _ _ hx hy hz
  · intro x
    simpa [mask] using e (u x)

lemma sum (hu : BinaryAffine u) {s : ℕ} {f : W → K} (hf : PhaseSum s f) :
    PhaseSum s (f ∘ u) := by
  obtain ⟨g,hg,e⟩ := hf
  exact ⟨fun i => g i ∘ u, fun i => hu.phase (hg i), fun x => e (u x)⟩

end BinaryAffine

end TruthMines.MajorityLayer
