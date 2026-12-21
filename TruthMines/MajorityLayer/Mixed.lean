module

public import TruthMines.MajorityLayer.Algebra

/-!
# Characteristic-three expansion of the mixed gates

Constants and all table values are taken modulo three. In particular no
conversion from a real or complex representation is involved.
-/

@[expose] public section

namespace TruthMines.MajorityLayer

variable {V : Type} [AddCommGroup V] [Module Bit V] {s : ℕ}

def tableCost (s : ℕ) := 1 + s + s*s

def mixedCost (s : ℕ) := tableCost s + tableCost s * 1

def modularCost (s : ℕ) := tableCost (s * mixedCost s)

private lemma interpolation (b : ZMod 3 → ZMod 3) (x : ZMod 3) :
    b x = b 0 + (b 2 - b 1) * x + (2 * b 1 - b 0 - b 2) * (x * x) := by
  have ht : ∀ u : ZMod 3, u = 0 ∨ u = 1 ∨ u = 2 := by decide
  rcases ht x with rfl | rfl | rfl <;> grind

private lemma character_table (b : Bit → ZMod 3 → ZMod 3) (a : Bit) (z : ZMod 3) :
    b a z = (-b 0 z - b 1 z) + (b 1 z - b 0 z) * sign (ZMod 3) a := by
  rcases bit_cases a with rfl | rfl <;> simp [sign] <;> grind

private lemma table_expansion {f : V → ZMod 3} (hf : PhaseSum s f)
    (b : ZMod 3 → ZMod 3) : PhaseSum (tableCost s) (fun x => b (f x)) := by
  have he : (fun x => b (f x)) = fun x =>
      b 0 + (b 2 - b 1) * f x + (2 * b 1 - b 0 - b 2) * (f x * f x) :=
    funext fun x => interpolation b (f x)
  rw [he]
  exact ((PhaseSum.const (b 0)).add (hf.scale (b 2 - b 1))).add
    ((hf.mul hf).scale (2 * b 1 - b 0 - b 2))

lemma FlatSum.phases {p : V → ZMod 3} (hp : FlatSum s p) : PhaseSum s p := by
  obtain ⟨u,c,h,e⟩ := hp
  exact ⟨fun i x => c i * mask (ZMod 3) (u i) x, fun i => IsPhase.weight_mask (h i) (c i),e⟩

lemma Mixed.phases {f : V → ZMod 3} (hf : Mixed s f) : PhaseSum (mixedCost s) f := by
  obtain ⟨q,p,b,hq,hp,e⟩ := hf
  have h₁ := table_expansion hp.phases (fun z => -b 0 z - b 1 z)
  have h₂ := table_expansion hp.phases (fun z => b 1 z - b 0 z)
  have he : f = fun x =>
      (-b 0 (p x) - b 1 (p x)) + (b 1 (p x) - b 0 (p x)) * sign (ZMod 3) (q x) :=
    funext (fun x => (e x).trans (character_table b (q x) (p x)))
  rw [he]
  exact h₁.add (h₂.mul (PhaseSum.single (IsPhase.character hq)))

lemma Modular.phases {f : V → ZMod 3} (hf : Modular s f) : PhaseSum (modularCost s) f := by
  obtain ⟨g,b,hg,e⟩ := hf
  rw [funext e]
  exact table_expansion (PhaseSum.sum fun i => (hg i).phases) b

private lemma table_le (s : ℕ) : tableCost s ≤ (s+2)^2 := by
  unfold tableCost
  ring_nf
  omega

private lemma mixed_le (s : ℕ) : mixedCost s ≤ (s+2)^3 := by
  unfold mixedCost
  rw [mul_one, ← mul_two, pow_succ]
  exact Nat.mul_le_mul (table_le s) (by omega)

private lemma modular_le (s : ℕ) : modularCost s ≤ (s+2)^10 := by
  have hh : s * mixedCost s ≤ (s+2)^4 := by
    rw [pow_succ, mul_comm s]
    exact Nat.mul_le_mul (mixed_le s) (by omega)
  have hp : 2 ≤ (s+2)^4 :=
    (show 2 ≤ 2^4 by decide).trans (Nat.pow_le_pow_left (by omega) 4)
  have h : s * mixedCost s + 2 ≤ (s+2)^5 := by
    rw [pow_succ, mul_add]
    omega
  unfold modularCost
  rw [show 10 = 5 * 2 from rfl, pow_mul]
  exact (table_le _).trans (Nat.pow_le_pow_left h _)

lemma circuit_cost (s : ℕ) : s * ((modularCost s)^2 + 1) ≤ (s+2)^32 := by
  have ha : (modularCost s)^2 ≤ (s+2)^20 := by
    rw [show 20 = 10 * 2 from rfl,pow_mul]
    exact Nat.pow_le_pow_left (modular_le s) _
  have hb : (modularCost s)^2 + 1 ≤ (s+2)^21 := by
    rw [pow_succ (s+2) 20,mul_add]
    have : 0 < (s+2)^20 := by positivity
    omega
  have hh : s * ((modularCost s)^2 + 1) ≤ (s+2)^22 := by
    rw [pow_succ (s+2) 21,mul_comm s]
    exact Nat.mul_le_mul hb (by omega)
  exact hh.trans (Nat.pow_le_pow_right (by omega) (by decide))

end TruthMines.MajorityLayer
