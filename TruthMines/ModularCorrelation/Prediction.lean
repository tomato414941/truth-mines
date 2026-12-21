module

public import TruthMines.ModularCorrelation.Packing
public import TruthMines.ModularCorrelation.Interpolation
public import TruthMines.ModularCorrelation.Span

/-!
# Total agreement over all remainder assignments
-/

@[expose] public section

noncomputable section

namespace TruthMines.ModularCorrelation

open Finset

variable {k L r n m d : ℕ} {Y K : Type} [Field K] [NeZero m]

lemma reads_pack (e : Layout k L r n) (x : Y → Blocks k L) (B : Word r) :
    Reads x (fun y => pack e (x y) B) := by
  intro i
  obtain ⟨⟨j,h⟩ | t,rfl⟩ := e.surjective i
  · exact Or.inr ⟨j,h,fun _ => pack_left _ _ _ _ _⟩
  · exact Or.inl ⟨t ∈ B,fun _ => pack_right _ _ _ _⟩

def sliceHits (e : Layout k L r n) (P : MvPolynomial (Fin n) K) (g : K → ZMod m)
    (B : Word r) : ℕ :=
  (univ.filter fun A : Blocks k L =>
    g (value P (pack e A B)) = ((pack e A B).card : ZMod m)).card

lemma hits_sum (e : Layout k L r n) (he : k * L + r = n)
    (P : MvPolynomial (Fin n) K) (g : K → ZMod m) :
    hits P g = ∑ B, sliceHits e P g B := by
  let τ := Equiv.ofBijective _ (pack_bij e he)
  let F (s : Word n) : ℕ := if g (value P s) = (s.card : ZMod m) then 1 else 0
  have ht : hits P g = ∑ s, F s := by simp [F,hits]
  rw [ht,← Equiv.sum_comp τ F,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro B _
  change (∑ A, F (pack e A B)) = _
  simp [F,sliceHits]

variable [Fintype K]

lemma hits_slice_bound (hm : 2 ≤ m) (hunit : (m : K) ≠ 0) (hd : 1 ≤ d)
    (P : MvPolynomial (Fin n) K) (hP : P.totalDegree ≤ d) (g : K → ZMod m)
    (e : Layout k (width m ((Fintype.card K - 1)*d)) r n) (B : Word r) :
    (m : ℝ) * sliceHits e P g B ≤
      2^(k*width m ((Fintype.card K - 1)*d)) * (1 + (m-1 : ℝ) * (31/32)^k) := by
  let D := (Fintype.card K - 1)*d
  let h (A : Blocks k (width m D)) := g (value P (pack e A B)) = ((pack e A B).card : ZMod m)
  let : DecidablePred h := fun A => by unfold h; infer_instance
  let Z := {A // h A}
  let x (z : Z) := z.val
  let w (z : Z) := pack e (x z) B
  have ha (t : ZMod m) : agreements K x t ∈ polySpace K x D := by
    let f (a : K) : K := if g a = t + B.card then 1 else 0
    have he : agreements K x t = (fun z => f (value P (w z))) := by
      funext z
      have hz : g (value P (w z)) = weightMod m (x z) + B.card :=
        z.property.trans (pack_weight m e (x z) B)
      simp only [agreements,f,hz,add_left_inj]
    rw [he]
    exact table_mem (reads_pack e x B) P hP f
  have hr := agreement_bound hm hunit (degree_pos K hd) x Subtype.val_injective ha
  have he : Fintype.card Z = sliceHits e P g B := by
    unfold Z
    rw [Fintype.card_subtype h]
    rfl
  rwa [he] at hr


end TruthMines.ModularCorrelation
