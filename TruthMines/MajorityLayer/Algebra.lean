module

public import TruthMines.MajorityLayer.Affine

/-!
# Sums and products of supported signs
-/

@[expose] public section

namespace TruthMines.MajorityLayer

open Fintype

variable {V K : Type} [AddCommGroup V] [Module Bit V] [Field K]
  {f g : V → K} {s t : ℕ}

lemma quadratic_zero : Quadratic (fun _ : V => 0) :=
  ⟨0, by intros; simp⟩

lemma Quadratic.add {p q : V → Bit} (hp : Quadratic p) (hq : Quadratic q) :
    Quadratic (fun v => p v + q v) := by
  obtain ⟨B,hB⟩ := hp
  obtain ⟨C,hC⟩ := hq
  refine ⟨B+C,fun x y => ?_⟩
  simp only [hB,hC,LinearMap.add_apply]
  ac_rfl

namespace IsPhase

lemma weight_mask {p : V → Prop} (hp : Flat p) (c : K) :
    IsPhase (fun x => c * mask K p x) :=
  ⟨p, fun _ => 0, c, hp, quadratic_zero, by intro x; simp [sign]⟩

lemma scale (hf : IsPhase f) (a : K) : IsPhase (fun x => a * f x) := by
  obtain ⟨p,q,c,hp,hq,e⟩ := hf
  exact ⟨p,q,a*c,hp,hq,fun x => by simp only [e,mul_assoc]⟩

lemma mul (hf : IsPhase f) (hg : IsPhase g) : IsPhase (fun x => f x * g x) := by
  classical
  obtain ⟨p,q,c,hp,hq,e⟩ := hf
  obtain ⟨p',q',c',hp',hq',e'⟩ := hg
  refine ⟨fun v => p v ∧ p' v,fun v => q v + q' v,c*c',?_,hq.add hq',?_⟩
  · intro x y z hx hy hz
    exact ⟨hp _ _ _ hx.1 hy.1 hz.1,hp' _ _ _ hx.2 hy.2 hz.2⟩
  · intro x
    simp only [e,e',sign_add]
    by_cases h : p x <;> by_cases h' : p' x <;> simp [mask,h,h']
    ring

lemma character {q : V → Bit} (hq : Quadratic q) :
    IsPhase (fun x => sign K (q x)) :=
  ⟨fun _ => True,q,1,fun _ _ _ _ _ _ => trivial,hq,by intro x; simp [mask]⟩

end IsPhase

namespace PhaseSum

lemma index {I : Type} [Fintype I] (hI : card I = s) (u : I → V → K)
    (hu : ∀ i, IsPhase (u i)) (he : ∀ x, f x = ∑ i, u i x) : PhaseSum s f := by
  let e := (Fintype.equivFinOfCardEq hI).symm
  exact ⟨fun j => u (e j),fun j => hu (e j),fun x =>
    (he x).trans (e.sum_comp (fun i => u i x)).symm⟩

lemma single (hf : IsPhase f) : PhaseSum 1 f :=
  ⟨fun _ => f,fun _ => hf, fun _ => by simp⟩

lemma const (c : K) : PhaseSum 1 (fun _ : V => c) := by
  apply single
  simpa [mask] using (IsPhase.weight_mask (p := fun _ : V => True)
    (fun _ _ _ _ _ _ => trivial) c)

lemma scale (hf : PhaseSum s f) (a : K) : PhaseSum s (fun x => a * f x) := by
  obtain ⟨u,hu,he⟩ := hf
  exact ⟨fun i x => a * u i x,fun i => (hu i).scale a,fun x => by simp only [he, Finset.mul_sum]⟩

lemma add (hf : PhaseSum s f) (hg : PhaseSum t g) :
    PhaseSum (s+t) (fun x => f x + g x) := by
  obtain ⟨u,hu,e⟩ := hf
  obtain ⟨v,hv,e'⟩ := hg
  refine index (I := Fin s ⊕ Fin t) (by simp) (Sum.elim u v) ?_ ?_
  · rintro (i | i)
    · exact hu i
    · exact hv i
  · intro x
    rw [e,e',sum_sum_type]
    rfl

lemma mul (hf : PhaseSum s f) (hg : PhaseSum t g) :
    PhaseSum (s*t) (fun x => f x * g x) := by
  obtain ⟨u,hu,e⟩ := hf
  obtain ⟨v,hv,e'⟩ := hg
  refine index (I := Fin s × Fin t) (by simp) (fun i x => u i.1 x * v i.2 x)
    (fun i => (hu _).mul (hv _)) ?_
  intro x
  rw [e,e',Finset.sum_mul, sum_prod_type]
  simp only [Finset.mul_sum]

lemma sum {u : Fin s → V → K} (h : ∀ i, PhaseSum t (u i)) :
    PhaseSum (s*t) (fun x => ∑ i, u i x) := by
  classical
  unfold PhaseSum at h
  choose g hg he using h
  refine index (I := Fin s × Fin t) (by simp) (fun i => g i.1 i.2)
    (fun i => hg i.1 i.2) ?_
  intro x
  rw [sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => he i x

end PhaseSum

end TruthMines.MajorityLayer
