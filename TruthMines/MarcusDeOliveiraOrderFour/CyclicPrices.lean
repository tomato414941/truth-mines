import TruthMines.MarcusDeOliveiraOrderFour.CyclicRestriction
import TruthMines.MarcusDeOliveiraOrderFour.ZeroWeakAlgebra
import TruthMines.MarcusDeOliveiraOrderFour.Definite

/-! # Linear combination of all actual gap generators on the cyclic six-space -/

namespace TruthMines.MarcusDeOliveiraOrderFour

/-- The coefficients multiply the actual integer-scaled incidence profiles. -/
noncomputable def pricedCyclicGap (c : Fin 14 → ℝ) : Values :=
  ∑ k, affineValues (c k) 0 (cyclicGapGenerator k)

private theorem vertexPencil_finsum {I : Type*} [DecidableEq I] (s : Finset I)
    (g : I → Values) (u v : Grid) :
    vertexPencil (∑ k ∈ s, g k) u v = ∑ k ∈ s, vertexPencil (g k) u v := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h:=vertexPencil_affine 0 0 (0:Values) u v
    have eqz : affineValues 0 0 (0:Values) = 0 := by
      funext i j k l
      change 0 * _ + 0 = 0
      ring
    rw [eqz,zero_mul] at h
    exact h
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk,vertexPencil_add,ih]

theorem pricedCyclicGap_entry (c : Fin 14 → ℝ) (u v : Grid) :
    (vertexPencil (pricedCyclicGap c) u v).re =
      ∑ k, c k*(vertexPencil (cyclicGapGenerator k) u v).re := by
  have hz : ∀ f : Fin 14 → ℂ, (∑ i, f i).re = ∑ i, (f i).re := fun f =>
    map_sum Complex.reAddGroupHom f Finset.univ
  simp only [pricedCyclicGap,vertexPencil_finsum,vertexPencil_affine,hz,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

/-- Every real pricing of all thirteen incidences plus the bad facet uses
the same six coordinates and the same actual pencil. -/
theorem pricedCyclicGap_value (c : Fin 14 → ℝ) (x : Fin 6 → ℝ) :
    (∑ i, ∑ j, x i*x j*(vertexPencil (pricedCyclicGap c)
      (cyclicMatrixIndex i) (cyclicMatrixIndex j)).re) =
      36*(∑ k, c k*cyclicGeneratorForm k x) := by
  let A (k : Fin 14) (i j : Fin 6) :=
    (vertexPencil (cyclicGapGenerator k) (cyclicMatrixIndex i) (cyclicMatrixIndex j)).re
  have point (i j : Fin 6) :
      x i*x j*(vertexPencil (pricedCyclicGap c) (cyclicMatrixIndex i) (cyclicMatrixIndex j)).re =
      ∑ k, c k*(x i*x j*A k i j) := by
    rw [pricedCyclicGap_entry,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [A]; ring
  simp_rw [point]
  calc
    _ = ∑ i, ∑ k, ∑ j, c k*(x i*x j*A k i j) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, c k*(x i*x j*A k i j) := Finset.sum_comm
    _ = ∑ k, c k*(36*cyclicGeneratorForm k x) := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [←Finset.mul_sum]
      rw [←cyclic_generator_quadratic]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring

/-- Coefficients: common singleton price, arbitrary principal prices d/2,
and six independent weak prices. -/
noncomputable def equalSingletonPrices (s : ℝ) (d p q : Fin 3 → ℝ) : Fin 14 → ℝ :=
  ![1,s,s,s,s,d 0/2,d 1/2,d 2/2,p 0,q 0,p 1,q 1,p 2,q 2]

def cyclicEqualForm (L : ℝ) (d p q : Fin 3 → ℝ) (v : Fin 6 → ℝ) : ℝ :=
  let x:=v 0; let y:=v 1; let z:=v 2
  let u:=v 3; let t:=v 4; let w:=v 5
  2*L*(y*z+z*x+x*y)+d 0*(y+z)^2+d 1*(z+x)^2+d 2*(x+y)^2-
    ((1+d 0)*u^2+(1+d 1)*t^2+(1+d 2)*w^2)-
    2*(p 0*(x+u)^2+q 0*(x-u)^2+p 1*(y+t)^2+q 1*(y-t)^2+
       p 2*(z+w)^2+q 2*(z-w)^2)

theorem equalSingletonPrices_form (s : ℝ) (d p q : Fin 3 → ℝ) (x : Fin 6 → ℝ) :
    (∑ k, equalSingletonPrices s d p q k*cyclicGeneratorForm k x) =
      cyclicEqualForm (1+4*s) d p q x := by
  simp [Fin.sum_univ_succ,equalSingletonPrices,cyclicGeneratorForm,cyclicEqualForm]
  ring

end TruthMines.MarcusDeOliveiraOrderFour
