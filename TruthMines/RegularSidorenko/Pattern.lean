module

public import TruthMines.RegularSidorenko.Block

/-!
Bookkeeping for the underlying simple graph. The copy index and the group
index are different. Permutations act on copy indices and slots within
one batch. The group difference identifies the batch at any added edge.
-/
@[expose] public section

open Finset Equiv
open scoped Classical
noncomputable section
namespace RegularSidorenko

abbrev Vert (G P V : Type) (d m n : ℕ) :=
  Fin n × (((G × Fin d) × V) ⊕ (Fin m × (G × P)))
abbrev Edge (G P E : Type) (d m n : ℕ) :=
  (Fin n × ((G × Fin d) × E)) ⊕ (Batch G P d × Fin n × Option (Fin m))
abbrev Wiring (G P : Type) (d m n : ℕ) := Batch G P d → Perm (Fin n × Option (Fin m))

variable {X G P V E : Type} {d m n : ℕ}

def socket (p : P → V) (b : Batch G P d) (j : Fin n × Option (Fin m)) : Vert G P V d m n :=
  (j.1, match j.2 with
    | none => .inl ((b.1.1,b.2), p b.1.2)
    | some k => .inr (k,b.1))

def endpoint (l : E → V) (p : P → V) (s : Shift G P d) (σ : Wiring G P d m n) :
    Edge G P E d m n → Vert G P V d m n
  | .inl (i,t,e) => (i,.inl (t,l e))
  | .inr (b,j) => socket p (shift s b) (σ b j)

def groupAt (v : Vert G P V d m n) : G := v.2.elim (fun t => t.1.1) (fun k => k.2.1)

theorem endpoints_simple {l r : E → V} (hs : simple l r) (p q : P → V)
    (s : Shift G P d) (hn : ∀ a g, s a g ≠ g)
    (hi : ∀ g, Function.Injective fun a => s a g) (σ : Wiring G P d m n) :
    simple (endpoint l p 1 1) (endpoint r q s σ) := by
  have gsocket (a : P → V) (b : Batch G P d) (j : Fin n × Option (Fin m)) :
      groupAt (socket a b j) = b.1.1 := by
    rcases j with ⟨i,_|k⟩ <;> rfl
  have dis (i : Fin n) (t : G × Fin d) (e : E) (b : Batch G P d) j
      (h : endpoint l p 1 (1 : Wiring G P d m n) (.inl (i,t,e)) =
        endpoint l p 1 1 (.inr (b,j)))
      (h' : endpoint r q s σ (.inl (i,t,e)) = endpoint r q s σ (.inr (b,j))) : False := by
    have h₁ := congrArg groupAt h
    have h₂ := congrArg groupAt h'
    simp only [endpoint, gsocket] at h₁ h₂
    exact hn (b.1.2,b.2) b.1.1 (h₂.symm.trans h₁)
  rintro (⟨i,t,e⟩|⟨⟨⟨g,u⟩,a⟩,j⟩) (⟨i',t',e'⟩|⟨⟨⟨g',u'⟩,a'⟩,j'⟩) h
  · simp only [endpoint, Prod.mk.injEq, Sum.inl.injEq] at h
    have he := hs (show (l e,r e) = (l e',r e') from Prod.ext h.1.2.2 h.2.2.2)
    simp [he, h.1.1, h.1.2.1]
  · exact (dis _ _ _ _ _ (congrArg Prod.fst h) (congrArg Prod.snd h)).elim
  · exact (dis _ _ _ _ _ (congrArg Prod.fst h.symm) (congrArg Prod.snd h.symm)).elim
  · have h₁ := congrArg groupAt (congrArg Prod.fst h)
    have h₂ := congrArg groupAt (congrArg Prod.snd h)
    simp only [endpoint, gsocket] at h₁ h₂
    change g = g' at h₁
    subst g'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (hi g (show s (u,a) g = s (u',a') g from h₂))
    have hj := congrArg Prod.fst h
    rcases j with ⟨j,_|k⟩ <;> rcases j' with ⟨j',_|k'⟩ <;>
      simp [endpoint, shift, socket] at hj ⊢ <;> tauto

variable [Fintype G] [Fintype P] [Fintype V] [Fintype E]

theorem endpoint_regular (l : E → V) (p : P → V) (h : fills d l p)
    (s : Shift G P d) (σ : Wiring G P d m n) : regular d (endpoint l p s σ) := by
  intro a
  have reindex :
      (∑ z : Batch G P d × Fin n × Option (Fin m), a (socket p (shift s z.1) (σ z.1 z.2))) =
      ∑ b : Batch G P d, ∑ j : Fin n × Option (Fin m), a (socket p b j) := by
    rw [Fintype.sum_prod_type, ← Equiv.sum_comp (shift s)
      (fun b => ∑ j : Fin n × Option (Fin m), a (socket p b j))]
    exact sum_congr rfl fun b _ => Equiv.sum_comp (σ b) (fun j => a (socket p (shift s b) j))
  rw [Fintype.sum_sum_type]
  simp only [endpoint]
  rw [reindex, Fintype.sum_prod_type, Fintype.sum_prod_type (f := a), mul_sum]
  simp_rw [Fintype.sum_prod_type (α₁ := Fin n) (α₂ := Option (Fin m))]
  rw [sum_comm (s := (univ : Finset (Batch G P d))) (t := (univ : Finset (Fin n))), ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_sum_type, Fintype.sum_option, socket, sum_add_distrib, mul_add, ← add_assoc]
  congr 1
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type (α₁ := G × P),
      Fintype.sum_prod_type (α₁ := G × Fin d), mul_sum]
    simp_rw [Fintype.sum_prod_type (α₁ := G), sum_comm (s := (univ : Finset P))
      (t := (univ : Finset (Fin d)))]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun g _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => h (fun v => a (i, .inl ((g,j), v)))
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type (α₁ := Fin m), sum_comm]
    simp [mul_sum]
    rw [sum_comm]

def coding :
    ((Vert G P V d m n → X) × (Vert G P V d m n → X)) ≃
      (Fin n → Block G P V X d m) where
  toFun z i := ((fun t => (fun v => z.1 (i, .inl (t,v)), fun v => z.2 (i, .inl (t,v)))),
    fun k t => (z.1 (i, .inr (k,t)), z.2 (i, .inr (k,t))))
  invFun a :=
    (fun z => z.2.elim (fun v => ((a z.1).1 v.1).1 v.2) (fun k => ((a z.1).2 k.1 k.2).1),
     fun z => z.2.elim (fun v => ((a z.1).1 v.1).2 v.2) (fun k => ((a z.1).2 k.1 k.2).2))
  left_inv z := by apply Prod.ext <;> funext ⟨i,u⟩ <;> cases u <;> rfl
  right_inv _ := rfl

variable [Fintype X]

theorem density_eq (μ : X → ℝ) (W : X → X → ℝ) (l r : E → V) (p q : P → V)
    (s : Shift G P d) (σ : Wiring G P d m n) :
    density μ W (endpoint l p 1 1) (endpoint r q s σ) =
    glued W (weight μ W l r) (port p) (port' s q) σ := by
  let : Fintype (Block G P V X d m) := inferInstance
  let : Fintype (Fin n → Block G P V X d m) := inferInstance
  let : DecidableEq (Vert G P V d m n) := fun _ _ => Classical.propDecidable _
  unfold density glued
  refine Fintype.sum_equiv (coding (G := G) (X := X) (P := P) (V := V) (m := m) (n := n) (d := d)) _ _ fun z => ?_
  have hL (b : Batch G P d) (j : Fin n × Option (Fin m)) :
      z.1 (endpoint l p 1 (1 : Wiring G P d m n) (.inr (b,j))) =
      port p b j.2 (coding z j.1) := by
    rcases j with ⟨i,_|k⟩ <;> rfl
  have hR (b : Batch G P d) (j : Fin n × Option (Fin m)) :
      z.2 (endpoint r q s σ (.inr (b,j))) = port' s q b (σ b j).2 (coding z (σ b j).1) := by
    rw [endpoint, socket]
    cases h : (σ b j).2 <;> rfl
  rw [part, Fintype.prod_sum_type]
  conv_lhs =>
    rhs
    rhs
    rw [Fintype.prod_prod_type]
    simp only [hL, hR]
  rw [← mul_assoc]
  congr 1
  simp only [Fintype.prod_prod_type (α₁ := Fin n), Fintype.prod_sum_type, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [weight, base, mass, part, Fintype.prod_prod_type (α₁ := G × Fin d),
    Fintype.prod_prod_type (α₁ := Fin m), endpoint, coding]
  simp only [prod_mul_distrib]
  ac_rfl

end RegularSidorenko
