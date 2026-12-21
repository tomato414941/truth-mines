module

public import TruthMines.MajorityLayer.Relation
public import TruthMines.MajorityLayer.Fourier

/-!
# One phase on a triangle

Factor each local character and difference test along the three parties.
This directly represents the original square as a local image, so no price
rule for a change of basis has to be assumed separately.
-/

@[expose] public section

namespace TruthMines.MajorityLayer

open Fintype Module

variable {K V X Y Z : Type} [Field K] [AddCommGroup V] [Module Bit V]
  [AddCommGroup X] [Module Bit X] [AddCommGroup Y] [Module Bit Y]
  [AddCommGroup Z] [Module Bit Z]

private def readLabel {W : Submodule Bit V} (B : V →ₗ[Bit] Dual Bit V)
    (p : V →ₗ[Bit] X) (i : X →ₗ[Bit] V) : Labels W →ₗ[Bit] X × Dual Bit X where
  toFun d := (p d.1.val, (freq B d).comp i)
  map_add' := by
    intro d e
    apply Prod.ext
    · simp
    · apply LinearMap.ext
      intro x
      simp [freq]
      ring
  map_smul' := by
    intro t d
    apply Prod.ext
    · simp
    · apply LinearMap.ext
      intro x
      simp [freq, mul_add]

private lemma readLabel_apply {W : Submodule Bit V} (B : V →ₗ[Bit] Dual Bit V)
    (p : V →ₗ[Bit] X) (i : X →ₗ[Bit] V) (d : Labels W) :
    readLabel B p i d = (p d.1.val, (freq B d).comp i) := rfl

private lemma entry_split (K : Type) [Field K] [DecidableEq X] [DecidableEq Y]
    (u : X × Y) (l : Dual Bit (X × Y)) (x x' : X) (y y' : Y) :
    localEntry K u l (x,y) (x',y') =
    localEntry K u.1 (l.comp (LinearMap.inl Bit X Y)) x x' *
    localEntry K u.2 (l.comp (LinearMap.inr Bit X Y)) y y' := by
  have hl : l (x,y) = l (x,0) + l (0,y) := by rw [← map_add]; simp
  by_cases hx : x' = u.1 + x <;> by_cases hy : y' = u.2 + y <;>
    simp [localEntry, Prod.ext_iff, hx, hy, hl, sign_add]

private lemma inhabited_phase {f : V → K} (hf : IsPhase f) :
    ∃ (p : V → Prop) (a : V) (q : V → Bit) (c : K), Flat p ∧ p a ∧
      Quadratic q ∧ ∀ x, f x = c * mask K p x * sign K (q x) := by
  obtain ⟨p,q,c,hp,hq,e⟩ := hf
  by_cases h : ∃ a, p a
  · obtain ⟨a,ha⟩ := h
    exact ⟨p,a,q,c,hp,ha,hq,e⟩
  · refine ⟨fun _ => True, 0, q, 0, fun _ _ _ _ _ _ => trivial, trivial, hq, ?_⟩
    intro x
    simp [e, mask, not_exists.mp h x]

private lemma arithmetic (X Y Z : ℕ) :
    (((X * X : ℕ) : ℝ) * ((Y * Y : ℕ) : ℝ)) ^ 144 * ((X * (Y * Z) : ℕ) : ℝ) =
    ((X : ℝ) * Y) ^ 289 * Z := by
  push_cast
  ring

variable [NeZero (2 : K)] [Fintype X] [Fintype Y] [Fintype Z]
  {T : Triangle K} {R : Rectangle K}

private lemma size_of_pair (X : Type) [AddCommGroup X] [Module Bit X]
    [Fintype X] [Fintype (Dual Bit X)] :
    card (X × Dual Bit X) = card X * card X :=
  (card_prod X (Dual Bit X)).trans (congrArg (card X * ·) card_dual)

omit [AddCommGroup Z] [Module Bit Z] [NeZero (2 : K)] in
private lemma phase_bound (h : PlanarLaws T R) {D : Type} [AddCommGroup D] [Module Bit D]
    [Fintype D] [Fintype (Dual Bit X)] [Fintype (Dual Bit Y)]
    (px : D →ₗ[Bit] X × Dual Bit X) (py : D →ₗ[Bit] Y × Dual Bit Y)
    (U : X × Dual Bit X → X × X → K) (V' : Y × Dual Bit Y → Y × Y → K) (F : D → Z × Z → K)
    (hd : card D = card (X × Y × Z)) :
    T (fun x y z => ∑ d, U (px d) x * V' (py d) y * F d z) ≤
      ((card X : ℝ) * card Y) ^ 289 * card Z := by
  refine (linear_price h px py U V' F).trans ?_
  rw [size_of_pair X, size_of_pair Y, hd, card_prod X, card_prod Y, arithmetic]

private lemma phase_main (h : PlanarLaws T R)
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {f : X × Y × Z → K} {p : X × Y × Z → Prop}
    (hp : Flat p) {a : X × Y × Z} (ha : p a) (W : Submodule Bit (X × Y × Z))
    (he : W = originShift hp a ha) [Fintype W] [Fintype W.dualAnnihilator]
    (q : X × Y × Z → Bit) (B : (X × Y × Z) →ₗ[Bit] Dual Bit (X × Y × Z))
    (hB : ∀ x y, q (x + y) = q x + q y + q 0 + B x y)
    (c : K) (ef : ∀ x, f x = c * mask K p x * sign K (q x)) :
    T (fun x y z => f (x,y,z)) ^ 2 ≤
      ((card X : ℝ) * card Y) ^ 289 * card Z := by
  let := dualFin X
  let := dualFin Y
  let px : Labels W →ₗ[Bit] X × Dual Bit X :=
    readLabel B (LinearMap.fst Bit X (Y × Z)) (LinearMap.inl Bit X (Y × Z))
  let py : Labels W →ₗ[Bit] Y × Dual Bit Y :=
    readLabel B ((LinearMap.fst Bit Y Z).comp (LinearMap.snd Bit X (Y × Z)))
      ((LinearMap.inr Bit X (Y × Z)).comp (LinearMap.inl Bit Y Z))
  let U (i : X × Dual Bit X) (x : X × X) := localEntry K i.1 i.2 x.1 x.2
  let V' (i : Y × Dual Bit Y) (y : Y × Y) := localEntry K i.1 i.2 y.1 y.2
  let F (d : Labels W) (z : Z × Z) :=
    localEntry K d.1.val.2.2 (((freq B d).comp (LinearMap.inr Bit X (Y × Z))).comp
      (LinearMap.inr Bit Y Z)) z.1 z.2 * coeff W a q c d
  have e : square (fun x y z => f (x,y,z)) =
      (fun x y z => ∑ d : Labels W, U (px d) x * V' (py d) y * F d z) := by
    funext x y z
    simp only [square, ef]
    refine (expand_phase hp ha W he q B hB c (x.1,y.1,z.1) (x.2,y.2,z.2)).trans ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [U,V',F,px,py,readLabel_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply]
    simp only [entry_split, LinearMap.comp_assoc, mul_assoc]
  have pb := phase_bound (X := X) (Y := Y) (Z := Z) (D := Labels W)
    (T := T) (R := R) h px py U V' F (card_labels W)
  rw [← e, h.square_eq] at pb
  exact pb

theorem phase_price (h : PlanarLaws T R)
    {f : X × Y × Z → K} (hf : IsPhase f) :
    T (fun x y z => f (x,y,z)) ^ 2 ≤
      ((card X : ℝ) * card Y) ^ 289 * card Z := by
  classical
  obtain ⟨p,a,q,c,hp,ha,⟨B,hB⟩,ef⟩ := inhabited_phase hf
  let W := originShift hp a ha
  let := dualFin (X × Y × Z)
  exact phase_main h hp ha W rfl q B hB c ef

end TruthMines.MajorityLayer
