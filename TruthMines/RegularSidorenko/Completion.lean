module

public import TruthMines.RegularSidorenko.Pattern

@[expose] public section

open Finset Fintype
open scoped Classical
noncomputable section
namespace RegularSidorenko

/-- A violating pattern of maximum degree d forces a violating simple d-regular
pattern on the same host under strict hypercontractivity. -/
theorem regular_completion {X V E P : Type} [Fintype X] [Fintype V] [Fintype E] [Fintype P]
    {μ : X → ℝ} {W : X → X → ℝ} {d : ℕ} (hd : 2 ≤ d)
    (hμ : ∀ x, 0 < μ x) (hprob : ∑ x, μ x = 1)
    (hw : ∀ x y, 0 ≤ W x y) (hrow : ∀ x, ∑ y, μ y * W x y = 1)
    (hc : strictHC μ W d)
    {l r : E → V} (hs : simple l r) {p q : P → V} (hl : fills d l p) (hr : fills d r q)
    (hbad : density μ W l r < 1) :
    ∃ (U F : Type) (_ : Fintype U) (_ : Fintype F) (a b : F → U),
      simple a b ∧ regular d a ∧ regular d b ∧ density μ W a b < 1 := by
  let G := P × Fin d → Bool
  let flip := fun (a : P × Fin d) (g : G) (b : P × Fin d) =>
    if b = a then !(g b) else g b
  have inv (a) : Function.Involutive (flip a) := by
    intro g; funext b; unfold flip; split <;> simp
  let s : Shift G P d := fun a => ⟨flip a,flip a,inv a,inv a⟩
  have hn (a) (g : G) : s a g ≠ g := by
    intro h
    have := congrFun h a
    change flip a g a = g a at this
    simp [flip] at this
  have hi (g : G) : Function.Injective fun a => s a g := by
    intro a b h
    by_contra hab
    have := congrFun h a
    change flip a g a = flip b g a at this
    simp [flip,hab] at this
  obtain ⟨m,n,σ,hσ⟩ := weighted_completion (by omega) hμ hprob hw hrow hc s p q hbad
  refine ⟨Vert G P V d m n, Edge G P E d m n, inferInstance, inferInstance,
    endpoint l p 1 1, endpoint r q s σ, endpoints_simple hs p q s hn hi σ,
    endpoint_regular l p hl 1 1, endpoint_regular r q hr s σ, ?_⟩
  exact (density_eq μ W l r p q s σ).trans_lt hσ

end RegularSidorenko
