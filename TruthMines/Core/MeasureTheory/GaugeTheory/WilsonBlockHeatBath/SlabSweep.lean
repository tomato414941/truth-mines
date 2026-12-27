module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockHeatBath

/-!
# Non-vacuous covering time-slab sweeps

For every even temporal period at least six, with arbitrary positive
spatial periods, the checkerboard of whole time slabs covers the torus.
Two spatial plaquette supports admit a number of separated sweeps
proportional to their separation, with appropriate margins. The inactive
components make the covering-sweep covariance estimate non-vacuous.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Finset Set Matrix
open scoped BigOperators ProbabilityTheory

/-- All positive links with origin in one of the specified time slices. -/
def timeSlabLinks {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (A : Finset ℕ) : Finset (Link4D L) :=
  Finset.univ.filter fun e => (e.1 0).val ∈ A

private theorem mem_timeSlabLinks {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {A : Finset ℕ} {e : Link4D L} : e ∈ timeSlabLinks A ↔ (e.1 0).val ∈ A := by
  simp [timeSlabLinks]

private theorem timeSlabLinks_union {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (A B : Finset ℕ) :
    timeSlabLinks (L := L) (A ∪ B) = timeSlabLinks A ∪ timeSlabLinks B := by
  ext e
  simp only [mem_timeSlabLinks, Finset.mem_union]

private theorem timeSlabLinks_disjoint {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {A B : Finset ℕ} (h : Disjoint A B) :
    Disjoint (timeSlabLinks (L := L) A) (timeSlabLinks B) :=
  Finset.disjoint_left.mpr fun _ ha hb =>
    Finset.disjoint_left.mp h (mem_timeSlabLinks.mp ha) (mem_timeSlabLinks.mp hb)

private theorem timeSlabLinks_empty {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] :
    timeSlabLinks (L := L) ∅ = ∅ := by
  ext e
  simp [timeSlabLinks]

private theorem edgeTime {L : Fin 4 → ℕ} (p : Plaquette4D L) (i : Fin 4) :
    (WilsonGradient.plaquetteEdge p i).1 0 = p.1.1 0 ∨
      (WilsonGradient.plaquetteEdge p i).1 0 = p.1.1 0 + 1 := by
  fin_cases i
  · exact Or.inl rfl
  · change (shiftSite p.1.1 p.1.2.1) 0 = p.1.1 0 ∨
      (shiftSite p.1.1 p.1.2.1) 0 = p.1.1 0 + 1
    by_cases h : (0 : Fin 4) = p.1.2.1
    · right
      rw [h, shiftSite, Function.update_self]
    · left
      simp [shiftSite, Function.update_of_ne h]
  · change (shiftSite p.1.1 p.1.2.2) 0 = p.1.1 0 ∨
      (shiftSite p.1.1 p.1.2.2) 0 = p.1.1 0 + 1
    by_cases h : (0 : Fin 4) = p.1.2.2
    · right
      rw [h, shiftSite, Function.update_self]
    · left
      simp [shiftSite, Function.update_of_ne h]
  · exact Or.inl rfl

private theorem timeSlabs_separated {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hEven : 2 ∣ L 0) (hL : 6 ≤ L 0) {A B : Finset ℕ}
    (hdisj : Disjoint A B) {k : ℕ}
    (hA : ∀ t ∈ A, t % 2 = k) (hB : ∀ t ∈ B, t % 2 = k) :
    PlaquetteSeparated (timeSlabLinks (L := L) A) (timeSlabLinks B) := by
  refine ⟨timeSlabLinks_disjoint hdisj, fun p => ?_⟩
  by_cases ha : Disjoint (plaquetteEdgeSet p) (timeSlabLinks A)
  · exact Or.inl ha
  right
  by_contra hb
  obtain ⟨e, he, heA⟩ := Finset.not_disjoint_iff.mp ha
  obtain ⟨f, hf, hfB⟩ := Finset.not_disjoint_iff.mp hb
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf
  have heA' := mem_timeSlabLinks.mp heA
  have hfB' := mem_timeSlabLinks.mp hfB
  let t := p.1.1 0
  have hnext : (t + 1).val % 2 = (t.val + 1) % 2 := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < L 0),
      Nat.mod_mod_of_dvd _ hEven]
  rcases edgeTime p i with hi|hi <;> rcases edgeTime p j with hj|hj
  · rw [hi] at heA'
    rw [hj] at hfB'
    exact Finset.disjoint_left.mp hdisj heA' hfB'
  · rw [hi] at heA'
    rw [hj] at hfB'
    have ha' : t.val % 2 = k := hA _ heA'
    have hb' : (t+1).val % 2 = k := hB _ hfB'
    omega
  · rw [hi] at heA'
    rw [hj] at hfB'
    have ha' : (t+1).val % 2 = k := hA _ heA'
    have hb' : t.val % 2 = k := hB _ hfB'
    omega
  · rw [hi] at heA'
    rw [hj] at hfB'
    exact Finset.disjoint_left.mp hdisj heA' hfB'

private theorem timeSlabLinks_mono {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {A B : Finset ℕ} (h : A ⊆ B) :
    timeSlabLinks (L := L) A ⊆ timeSlabLinks B :=
  fun _ he => mem_timeSlabLinks.mpr (h (mem_timeSlabLinks.mp he))

/-- Every link in the collar has a time origin at distance at most one
from a time origin in the block. The interior interval hypothesis avoids
wrap-around at the endpoints. -/
private theorem collar_timeInterval_subset {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {A : Finset ℕ} {a b : ℕ} (hA : A ⊆ Finset.Icc a b)
    (ha : 0 < a) (hb : b+1 < L 0) :
    collarLinks (timeSlabLinks (L := L) A) ⊆ timeSlabLinks (Finset.Icc (a-1) (b+1)) := by
  intro e he
  obtain ⟨he, _⟩ := Finset.mem_sdiff.mp he
  obtain ⟨p, hp, i, rfl⟩ := WilsonPolymer.mem_occupiedLinks.mp he
  obtain ⟨j, hj⟩ := (WilsonPolymer.mem_sourceFaces _ _).mp hp
  have hJ := Finset.mem_Icc.mp (hA (mem_timeSlabLinks.mp hj))
  let t := p.1.1 0
  have ht := ZMod.val_lt t
  have hn : (t+1).val = if t.val+1 < L 0 then t.val+1 else 0 := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < L 0)]
    split_ifs with hh
    · exact Nat.mod_eq_of_lt hh
    · have heq : t.val+1 = L 0 := by omega
      rw [heq, Nat.mod_self]
  apply mem_timeSlabLinks.mpr
  apply Finset.mem_Icc.mpr
  rcases edgeTime p j with hj'|hj'
  · rw [hj'] at hJ
    change a ≤ t.val ∧ t.val ≤ b at hJ
    have hlt : t.val+1 < L 0 := by omega
    rw [ite_eq_left hlt] at hn
    rcases edgeTime p i with hi|hi <;> rw [hi]
    · change a-1 ≤ t.val ∧ t.val ≤ b+1
      omega
    · change a-1 ≤ (t+1).val ∧ (t+1).val ≤ b+1
      omega
  · rw [hj'] at hJ
    change a ≤ (t+1).val ∧ (t+1).val ≤ b at hJ
    have hlt : t.val+1 < L 0 := by
      by_contra hn'
      rw [ite_eq_right hn'] at hn
      omega
    rw [ite_eq_left hlt] at hn
    rcases edgeTime p i with hi|hi <;> rw [hi]
    · change a-1 ≤ t.val ∧ t.val ≤ b+1
      omega
    · change a-1 ≤ (t+1).val ∧ (t+1).val ≤ b+1
      omega

/-- Split a parity collection into bands touching one of two disjoint
time-coordinate sets, and the remainder, with the required independence. -/
private theorem timeSlabSplit {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hEven : 2 ∣ L 0) (hL : 6 ≤ L 0) {D A B : Finset ℕ} {q : ℕ}
    (hD : ∀ t ∈ D, t%2 = q) (hAB : Disjoint A B) :
    let R := timeSlabLinks (L := L) (D ∩ A)
    let S := timeSlabLinks (L := L) (D ∩ B)
    let I := timeSlabLinks (L := L) (D \ (A ∪ B))
    timeSlabLinks D = (R ∪ S) ∪ I ∧ PlaquetteSeparated R S ∧
      PlaquetteSeparated (R ∪ S) I ∧
      Disjoint (timeSlabLinks A) S ∧ Disjoint (timeSlabLinks B) R ∧
      Disjoint (timeSlabLinks A) I ∧ Disjoint (timeSlabLinks B) I := by
  dsimp only
  have hpart : D = (D ∩ A ∪ D ∩ B) ∪ (D \ (A ∪ B)) := by
    ext t
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdisj₁ : Disjoint (D ∩ A) (D ∩ B) :=
    hAB.mono Finset.inter_subset_right Finset.inter_subset_right
  have hdisj₂ : Disjoint (D ∩ A ∪ D ∩ B) (D \ (A ∪ B)) := by
    refine Finset.disjoint_left.mpr fun t ht hi => (Finset.mem_sdiff.mp hi).2 ?_
    simp only [Finset.mem_union, Finset.mem_inter] at ht ⊢
    tauto
  refine ⟨?_, timeSlabs_separated hEven hL hdisj₁
    (fun t ht => hD t (Finset.mem_inter.mp ht).1)
    (fun t ht => hD t (Finset.mem_inter.mp ht).1), ?_,
    timeSlabLinks_disjoint (hAB.mono_right Finset.inter_subset_right),
    timeSlabLinks_disjoint (hAB.symm.mono_right Finset.inter_subset_right), ?_, ?_⟩
  · rw [← timeSlabLinks_union, ← timeSlabLinks_union, ← hpart]
  · rw [← timeSlabLinks_union]
    exact timeSlabs_separated hEven hL hdisj₂
      (fun t ht => (Finset.mem_union.mp ht).elim
        (fun ht => hD t (Finset.mem_inter.mp ht).1) (fun ht => hD t (Finset.mem_inter.mp ht).1))
      (fun t ht => hD t (Finset.mem_sdiff.mp ht).1)
  · exact timeSlabLinks_disjoint (Finset.disjoint_left.mpr fun t ht hi =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ ht))
  · exact timeSlabLinks_disjoint (Finset.disjoint_left.mpr fun t ht hi =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ ht))

/-- A family of covering even/odd slab sweeps with the number of separated
steps growing linearly with the initial temporal separation. In particular
a sweep can be iterated whenever both growing bands remain separated and
away from wrap-around. -/
theorem exists_covering_timeSlabSweeps {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hEven : 2 ∣ L 0) (hL : 6 ≤ L 0) (n s t : ℕ)
    (hs : 2*n < s) (hst : s + 4*n < t) (ht : t + 2*n < L 0) :
    ∃ B C : Finset (Link4D L), Disjoint B C ∧ B ∪ C = Finset.univ ∧
      Nonempty (∀ k < n, SeparatedSweepStep B C
        (timeSlabLinks (Finset.Icc (s-2*k) (s+2*k)))
        (timeSlabLinks (Finset.Icc (t-2*k) (t+2*k)))
        (timeSlabLinks (Finset.Icc (s-2*(k+1)) (s+2*(k+1))))
        (timeSlabLinks (Finset.Icc (t-2*(k+1)) (t+2*(k+1))))) := by
  classical
  let E := (Finset.range (L 0)).filter fun u => u % 2 = 0
  let O := (Finset.range (L 0)).filter fun u => u % 2 = 1
  have hep : ∀ u ∈ E, u%2=0 := fun _ hu => (Finset.mem_filter.mp hu).2
  have hop : ∀ u ∈ O, u%2=1 := fun _ hu => (Finset.mem_filter.mp hu).2
  have hEO : Disjoint E O := Finset.disjoint_left.mpr fun u he ho => by
    have h1 := hep u he
    have h2 := hop u ho
    omega
  have hc : timeSlabLinks (L := L) E ∪ timeSlabLinks O = Finset.univ := by
    ext e
    have hv := ZMod.val_lt (e.1 0)
    simp only [Finset.mem_union, Finset.mem_univ, mem_timeSlabLinks, E, O,
      Finset.mem_filter, Finset.mem_range, iff_true]
    omega
  refine ⟨timeSlabLinks E, timeSlabLinks O, timeSlabLinks_disjoint hEO, hc, ⟨?_⟩⟩
  intro k hk
  let A := Finset.Icc (s-2*k) (s+2*k)
  let B := Finset.Icc (t-2*k) (t+2*k)
  let A' := Finset.Icc (s-(2*k+1)) (s+(2*k+1))
  let B' := Finset.Icc (t-(2*k+1)) (t+(2*k+1))
  have hAB : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun u ha hb => ?_
    have ha' := Finset.mem_Icc.mp ha
    have hb' := Finset.mem_Icc.mp hb
    omega
  have hAB' : Disjoint A' B' := by
    refine Finset.disjoint_left.mpr fun u ha hb => ?_
    have ha' := Finset.mem_Icc.mp ha
    have hb' := Finset.mem_Icc.mp hb
    omega
  obtain ⟨heU, heSep, heSepI, heSR, heTL, heSI, heTI⟩ :=
    timeSlabSplit (L:=L) hEven hL hep hAB
  obtain ⟨hoU, hoSep, hoSepI, hoSR, hoTL, hoSI, hoTI⟩ :=
    timeSlabSplit (L:=L) hEven hL hop hAB'
  have hAe : ((timeSlabLinks (L:=L) A \ timeSlabLinks (E∩A)) ∪
      collarLinks (timeSlabLinks (E∩A))) ⊆ timeSlabLinks A' := by
    apply Finset.union_subset
    · exact Finset.sdiff_subset.trans (timeSlabLinks_mono (fun u hu => by
        have hh := Finset.mem_Icc.mp hu
        exact Finset.mem_Icc.mpr (by omega)))
    · exact (collar_timeInterval_subset (A:=E∩A) Finset.inter_subset_right
        (by omega : 0 < s-2*k) (by omega : s+2*k+1<L 0)).trans
          (timeSlabLinks_mono (fun u hu => by
            have hh := Finset.mem_Icc.mp hu
            exact Finset.mem_Icc.mpr (by omega)))
  have hBe : ((timeSlabLinks (L:=L) B \ timeSlabLinks (E∩B)) ∪
      collarLinks (timeSlabLinks (E∩B))) ⊆ timeSlabLinks B' := by
    apply Finset.union_subset
    · exact Finset.sdiff_subset.trans (timeSlabLinks_mono (fun u hu => by
        have hh := Finset.mem_Icc.mp hu
        exact Finset.mem_Icc.mpr (by omega)))
    · exact (collar_timeInterval_subset (A:=E∩B) Finset.inter_subset_right
        (by omega : 0 < t-2*k) (by omega : t+2*k+1<L 0)).trans
          (timeSlabLinks_mono (fun u hu => by
            have hh := Finset.mem_Icc.mp hu
            exact Finset.mem_Icc.mpr (by omega)))
  refine ⟨timeSlabLinks (E∩A), timeSlabLinks (E∩B), timeSlabLinks (E\(A∪B)),
    timeSlabLinks (O∩A'), timeSlabLinks (O∩B'), timeSlabLinks (O\(A'∪B')),
    heU, heSep, heSepI, heSR, heTL, heSI, heTI, hoU, hoSep, hoSepI,
    hoSR.mono_left hAe, hoTL.mono_left hBe, hoSI.mono_left hAe, hoTI.mono_left hBe, ?_, ?_⟩
  · apply Finset.union_subset
    · exact Finset.sdiff_subset.trans (hAe.trans (timeSlabLinks_mono (fun u hu => by
        have hh := Finset.mem_Icc.mp hu
        exact Finset.mem_Icc.mpr (by omega))))
    · exact (collar_timeInterval_subset (A:=O∩A') Finset.inter_subset_right
        (by omega : 0 < s-(2*k+1)) (by omega : s+(2*k+1)+1<L 0)).trans
          (timeSlabLinks_mono (fun u hu => by
            have hh := Finset.mem_Icc.mp hu
            exact Finset.mem_Icc.mpr (by omega)))
  · apply Finset.union_subset
    · exact Finset.sdiff_subset.trans (hBe.trans (timeSlabLinks_mono (fun u hu => by
        have hh := Finset.mem_Icc.mp hu
        exact Finset.mem_Icc.mpr (by omega))))
    · exact (collar_timeInterval_subset (A:=O∩B') Finset.inter_subset_right
        (by omega : 0 < t-(2*k+1)) (by omega : t+(2*k+1)+1<L 0)).trans
          (timeSlabLinks_mono (fun u hu => by
            have hh := Finset.mem_Icc.mp hu
            exact Finset.mem_Icc.mpr (by omega)))

private def minusIdentitySU2 : SUN 2 :=
  ⟨-(1 : Matrix (Fin 2) (Fin 2) ℂ), Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨Matrix.mem_unitaryGroup_iff.mpr (by simp), by simp [Matrix.det_neg]⟩⟩

/-- A genuine nonconstant gauge-invariant plaquette trace supported on an
arbitrary spatial slice, as long as a transverse spatial period exceeds one. -/
theorem exists_nonconstant_spatial_plaquette {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (htwo : 1 < L 2) (t : ℕ) (ht : t < L 0) :
    ∃ p : Plaquette4D L, let F : GaugeConfig 2 L → ℝ :=
        fun U => (plaquetteHolonomy U p).1.trace.re
      Continuous F ∧ IsGaugeInvariant F ∧
      DependsOn F ((timeSlabLinks (L := L) {t} : Finset (Link4D L)) : Set (Link4D L)) ∧
      ∃ U V, F U ≠ F V := by
  let x : Site4D L := Function.update 0 0 (t : ZMod (L 0))
  let p : Plaquette4D L := ⟨(x,1,2), by change (1 : Fin 4) < 2; decide⟩
  let F : GaugeConfig 2 L → ℝ := fun U => (plaquetteHolonomy U p).1.trace.re
  have hx : (x 0).val = t := by simp [x, ZMod.val_natCast_of_lt ht]
  have hF : Continuous F := by
    have he : F = fun U => ∑ i : Fin 2, ((plaquetteHolonomy U p).1 i i).re := by
      funext U
      change Complex.reAddGroupHom (∑ i : Fin 2, ((plaquetteHolonomy U p).1 i i)) = _
      exact map_sum Complex.reAddGroupHom _ _
    rw [he]
    refine continuous_finsetSum _ fun i _ => ?_
    have hentry : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i i) :=
      (continuous_apply i).comp (continuous_apply i)
    exact Complex.continuous_re.comp
      (hentry.comp (continuous_subtype_val.comp (continuous_plaquetteHolonomy p)))
  refine ⟨p, hF, ?_, ?_, ?_⟩
  · intro g U
    exact congrArg Complex.re (trace_plaquetteHolonomy_gaugeTransform g U p)
  · intro U V hUV
    have heq : plaquetteHolonomy U p = plaquetteHolonomy V p := by
      apply WilsonPolymer.plaquetteHolonomy_eq_of_edge_agreement
      intro i
      apply hUV
      apply Finset.mem_coe.mpr
      apply mem_timeSlabLinks.mpr
      fin_cases i <;> simp [WilsonGradient.plaquetteEdge, p, shiftSite, hx]
    exact congrArg (fun M : SUN 2 => M.1.trace.re) heq
  · let V : GaugeConfig 2 L := fun e => if e = (x, (1 : Fin 4)) then minusIdentitySU2 else 1
    have hshift : shiftSite x 2 ≠ x := by
      intro he
      have he2 := congrFun he (2 : Fin 4)
      have h : (x 2) + 1 = x 2 := by simpa [shiftSite] using he2
      have hzero : (1 : ZMod (L 2)) = 0 := by
        exact add_left_cancel (h.trans (add_zero _).symm)
      have hval := congrArg ZMod.val hzero
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt htwo, ZMod.val_zero] at hval
      omega
    have hoge : plaquetteHolonomy V p = minusIdentitySU2 := by simp [plaquetteHolonomy, V, p, hshift]
    have hOne : plaquetteHolonomy (1 : GaugeConfig 2 L) p = 1 := by simp [plaquetteHolonomy]
    refine ⟨1, V, ?_⟩
    change (plaquetteHolonomy (1 : GaugeConfig 2 L) p).1.trace.re ≠
      (plaquetteHolonomy V p).1.trace.re
    rw [hOne, hoge]
    change (1 : Matrix (Fin 2) (Fin 2) ℂ).trace.re ≠
      (-(1 : Matrix (Fin 2) (Fin 2) ℂ)).trace.re
    norm_num [Matrix.trace_one]

/-- Quantitative multi-sweep covariance estimate for genuine separated spatial
time slices. The admissible number of sweeps grows with the temporal gap
and the margins away from periodic wrap-around. This finite-volume
estimate is not uniform in the number of plaquettes. -/
theorem abs_covariance_wilsonMeasure_timeSlabs_le
    (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (hEven : 2 ∣ L 0) (hL : 6 ≤ L 0) (n s t : ℕ)
    (hs : 2*n < s) (hst : s+4*n < t) (ht : t+2*n < L 0)
    {F G : GaugeConfig N L → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hFi : IsGaugeInvariant F) (hGi : IsGaugeInvariant G)
    (hFs : DependsOn F (↑(timeSlabLinks (L := L) {s}) : Set (Link4D L)))
    (hGs : DependsOn G (↑(timeSlabLinks (L := L) {t}) : Set (Link4D L))) :
    let μ := wilsonMeasure N L β
    let mF := ∫ U, F U ∂μ
    let mG := ∫ U, G U ∂μ
    |∫ U, (F U - mF) * (G U - mG) ∂μ| ≤
      (1-wilsonSweepMinorization L β)^n *
        Real.sqrt (∫ U, (F U - mF)^2 ∂μ) *
        Real.sqrt (∫ U, (G U - mG)^2 ∂μ) := by
  obtain ⟨B, C, hd, hc, ⟨hsteps⟩⟩ :=
    exists_covering_timeSlabSweeps (L := L) hEven hL n s t hs hst ht
  let S := fun k => timeSlabLinks (L := L) (Finset.Icc (s-2*k) (s+2*k))
  let T := fun k => timeSlabLinks (L := L) (Finset.Icc (t-2*k) (t+2*k))
  have hstep : ∀ k < n, SeparatedSweepStep B C (S k) (T k) (S (k+1)) (T (k+1)) := hsteps
  have hoc := abs_covariance_wilsonMeasure_le_of_covering_sweep N β B C hd hc S T hstep
    hF hG hFi hGi (by simpa [S] using hFs) (by simpa [T] using hGs)
  simpa only [pow_mul, wilsonSweepTheta_sq] using hoc

end TruthMines.Core.MeasureTheory.GaugeTheory
