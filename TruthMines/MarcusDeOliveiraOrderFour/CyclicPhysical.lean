import TruthMines.MarcusDeOliveiraOrderFour.CyclicFace

/-! # The cyclic spectral obstruction with the costs of one orthogonal transition -/

namespace TruthMines.MarcusDeOliveiraOrderFour

private theorem actual_principal_bounds (q r : RQuartet)
    (hq : quaternionNormSq q=1) (hr : quaternionNormSq r=1) (i : Fin 3) :
    |selectedMinor (realTransition q r) (![0,4,8] i)|≤1 := by
  unfold quaternionNormSq at hq hr
  have pr (j : Fin 9) := selectedMinor_unit q r hq hr j
  fin_cases i <;> rw [pr] <;>
    simp [planeEntry,realRotation,rotationDiagonal] <;> apply abs_le.mpr <;>
    constructor <;> linarith only [hq,hr,sq_nonneg (q 0),sq_nonneg (q 1),sq_nonneg (q 2),
      sq_nonneg (q 3),sq_nonneg (r 0),sq_nonneg (r 1),sq_nonneg (r 2),sq_nonneg (r 3)]

/-- Each term is a real squared entry or an actual two-by-two minor on the
same transition; the three principal prices here are d/2. -/
noncomputable def actualCyclicCost (T : Matrix (Fin 4) (Fin 4) ℝ)
    (s : ℝ) (d p q : Fin 3 → ℝ) : ℝ :=
  d 0/2*(selectedMinor T 0)^2+d 1/2*(selectedMinor T 4)^2+d 2/2*(selectedMinor T 8)^2+
    (s*(∑ i, (T i i)^2)+p 0*(selectedMinor T 7)^2+q 0*(selectedMinor T 5)^2+
       p 1*(selectedMinor T 1)^2+q 1*(selectedMinor T 6)^2+
       p 2*(selectedMinor T 3)^2+q 2*(selectedMinor T 2)^2)

theorem actualCyclicCost_forces_budget (q r : RQuartet)
    (hq : quaternionNormSq q=1) (hr : quaternionNormSq r=1)
    (s : ℝ) (d p z : Fin 3 → ℝ)
    (hs : 0≤s) (hd : ∀ i,0≤d i) (hp : ∀ i,0≤p i) (hz : ∀ i,0≤z i)
    (hbad : actualCyclicCost (realTransition q r) s d p z <
      physicalCenter (realTransition q r)) : d 0*(d 1+d 2)<1 := by
  let T:=realTransition q r
  by_contra! h
  have hd0:=hd 0;have hd1:=hd 1;have hd2:=hd 2
  have hp0:=hp 0;have hp1:=hp 1;have hp2:=hp 2
  have hz0:=hz 0;have hz1:=hz 1;have hz2:=hz 2
  have b1 : |selectedMinor T 4|≤1 := actual_principal_bounds q r hq hr 1
  have b2 : |selectedMinor T 8|≤1 := actual_principal_bounds q r hq hr 2
  have H:=principal_product_le_three_costs (selectedMinor T 0) (selectedMinor T 4)
    (selectedMinor T 8) (d 0/2) (d 1/2) (d 2/2) (by positivity) (by positivity)
    (by positivity) b1 b2 (by nlinarith only [h])
  have hi := physicalCenter_principal_product_identity q r hq hr
  change selectedMinor T 0 * selectedMinor T 4 * selectedMinor T 8 =
    physicalCenter T+2*(physicalCenter T)^2+capResidual q r at hi
  have hcap : physicalCenter T ≤ |selectedMinor T 0*selectedMinor T 4*selectedMinor T 8| :=
    (show physicalCenter T ≤ selectedMinor T 0*selectedMinor T 4*selectedMinor T 8 by
      linarith only [hi,sq_nonneg (physicalCenter T),capResidual_nonneg q r]).trans (le_abs_self _)
  change actualCyclicCost T s d p z < physicalCenter T at hbad
  unfold actualCyclicCost at hbad
  have hrest : 0 ≤ s*(∑ i, (T i i)^2)+p 0*(selectedMinor T 7)^2+z 0*(selectedMinor T 5)^2+
       p 1*(selectedMinor T 1)^2+z 1*(selectedMinor T 6)^2+
       p 2*(selectedMinor T 3)^2+z 2*(selectedMinor T 2)^2 := by positivity
  linarith only [H,hcap,hrest,hbad]

/-- The normalized budget used to select the five-plane, with no spectral hypothesis. -/
theorem physical_cyclic_scaled_budget (q r : RQuartet)
    (hq : quaternionNormSq q=1) (hr : quaternionNormSq r=1)
    (s A B C : ℝ) (p z : Fin 3 → ℝ) (hs : 0≤s)
    (hA : 0≤A) (hB : 0≤B) (hC : 0≤C) (hBA : B≤A) (hCA : C≤A)
    (hp : ∀ i,0≤p i) (hz : ∀ i,0≤z i) :
    let L:=1+4*s
    let d : Fin 3 → ℝ := ![L*A,L*B,L*C]
    actualCyclicCost (realTransition q r) s d p z < physicalCenter (realTransition q r) →
      (A<1 ∧ B<1 ∧ C<1) ∨ (1≤A ∧ A*(B+C)<1) := by
  let L:=1+4*s
  let d : Fin 3 → ℝ := ![L*A,L*B,L*C]
  change actualCyclicCost (realTransition q r) s d p z < physicalCenter (realTransition q r) → _
  intro hbad
  have hL : 1≤L := by dsimp [L];linarith
  have hL' : 0≤L := by linarith
  have hd : ∀ i, 0≤d i := by
    intro i
    fin_cases i <;> simp [d] <;> positivity
  have hh := actualCyclicCost_forces_budget q r hq hr s d p z hs hd hp hz hbad
  change (L*A)*(L*B+L*C)<1 at hh
  have hsmall : A*(B+C)<1 := by
    have hLL : 1≤L*L := by nlinarith only [hL,sq_nonneg (L-1)]
    have aux := mul_nonneg (sub_nonneg.mpr hLL) (mul_nonneg hA (add_nonneg hB hC))
    nlinarith only [hh,aux]
  rcases lt_or_ge A 1 with h|h
  · exact Or.inl ⟨h,lt_of_le_of_lt hBA h,lt_of_le_of_lt hCA h⟩
  · exact Or.inr ⟨h,hsmall⟩


/-- For the complete equal-singleton family after putting a largest
principal coefficient first, actual strict physical violation implies an
obstruction in the actual projected spectral pencil, not just a rank claim
on generic auxiliary matrices. Spectra are distinct in this kernel theorem. -/
theorem physical_equal_singleton_excludes_distinct (q r : RQuartet)
    (hq : quaternionNormSq q=1) (hr : quaternionNormSq r=1)
    (s A B C : ℝ) (p z : Fin 3 → ℝ) (hs : 0≤s)
    (hA : 0≤A) (hB : 0≤B) (hC : 0≤C) (hBA : B≤A) (hCA : C≤A)
    (hp : ∀ i,0≤p i) (hz : ∀ i,0≤z i)
    (a b : Quartet) (η : ℂ) (hΔ : quartetWeight a * quartetWeight b ≠ 0) :
    let L:=1+4*s
    let d : Fin 3 → ℝ := ![L*A,L*B,L*C]
    actualCyclicCost (realTransition q r) s d p z < physicalCenter (realTransition q r) →
    ¬∀ i j : Fin 6, (vertexPencil (pricedCyclicGap (equalSingletonPrices s d p z))
      (cyclicMatrixIndex i) (cyclicMatrixIndex j)).re =
      projectedPencil η (differenceProducts a b) (cyclicMatrixIndex i) (cyclicMatrixIndex j) := by
  dsimp only
  intro hbad
  exact equal_singleton_prices_exclude_distinct_pencil s A B C p z hs hA hB hC hp hz
    (physical_cyclic_scaled_budget q r hq hr s A B C p z hs hA hB hC hBA hCA hp hz hbad)
    a b η hΔ

end TruthMines.MarcusDeOliveiraOrderFour
