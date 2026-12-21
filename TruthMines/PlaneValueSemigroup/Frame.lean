import TruthMines.PlaneValueSemigroup.Triangular

/-!
# The complete leading semigroup as disjoint translates
-/

noncomputable section

namespace TruthMines.PlaneValueSemigroup

open Polynomial
open scoped MonomialOrder

variable {K : Type*} [Field K] {o : MonomialOrder (Fin 2)} {P Q : Plane K}

theorem value_add_multiple {e f : Exp} (he : e ∈ values o P Q) (hf : f ∈ values o P Q)
    (k : ℕ) : e + k • f ∈ values o P Q := by
  obtain ⟨G, hg, rfl⟩ := he
  obtain ⟨H, hh, rfl⟩ := hf
  refine ⟨G * H ^ k, ?_, ?_⟩
  · rw [map_mul, map_pow]
    exact mul_ne_zero hg (pow_ne_zero _ hh)
  · rw [map_mul, map_pow, o.degree_mul hg (pow_ne_zero _ hh), o.degree_pow]

namespace Terminal

variable (D : Terminal o P Q)

def offsets : Finset Exp :=
  (Finset.range D.r).image (fun i => D.s i • D.a)

theorem mem_offsets {e : Exp} :
    e ∈ D.offsets ↔ ∃ i < D.r, D.s i • D.a = e := by
  simp [offsets]

theorem greatest : IsGreatest (D.offsets : Set Exp) (D.s (D.r-1) • D.a) := by
  refine ⟨D.mem_offsets.mpr ⟨_, Nat.sub_lt D.rows.rpos Nat.one_pos, rfl⟩, ?_⟩
  intro z hz
  obtain ⟨i, hi, rfl⟩ := D.mem_offsets.mp hz
  exact nsmul_le_nsmul_left (by simp) (D.rows.top i hi)

theorem frame : Frame (values o P Q) (o.degree P) D.v D.offsets (D.s (D.r-1) • D.a) := by
  refine ⟨D.transverse, D.greatest, ?_, ?_⟩
  · intro z
    constructor
    · rintro ⟨H, hn, rfl⟩
      have hh : H ≠ 0 := fun e => hn (by rw [e, map_zero])
      obtain ⟨_, _, i, _, x, hx⟩ := D.triangular hh
      refine ⟨_, D.mem_offsets.mpr ⟨_, Nat.mod_lt i D.rows.rpos, rfl⟩, x, i / D.r, ?_⟩
      rw [hx, pivot, add_right_comm]
    · rintro ⟨e, he, i, j, rfl⟩
      obtain ⟨l, hl, rfl⟩ := D.mem_offsets.mp he
      have hc := D.rows.col l hl
      have hp : o.degree P ∈ values o P Q := by
        refine ⟨C X, ?_, ?_⟩
        · rw [sub_C, aeval_X]
          exact o.ne_zero_of_degree_ne_zero D.p_ne
        · rw [sub_C, aeval_X]
      exact value_add_multiple (value_add_multiple ⟨_, hc.ne, hc.lead⟩ hp i)
        ⟨_, D.last.ne, D.last.lead⟩ j
  · intro b hb c hc x k y l h
    obtain ⟨i, hi, rfl⟩ := D.mem_offsets.mp hb
    obtain ⟨j, hj, rfl⟩ := D.mem_offsets.mp hc
    obtain ⟨rfl, hx, hk⟩ := D.separate hi hj h
    exact ⟨rfl, hx, hk⟩

end Terminal

end TruthMines.PlaneValueSemigroup
