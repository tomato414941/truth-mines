module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockHeatBath

/-!
# Non-vacuous covering time-slab sweeps

For every even temporal period at least six, with arbitrary positive
spatial periods, the checkerboard of whole time slabs covers the torus.
Two disjoint spatial plaquette supports at times zero and three admit a
separated sweep with inactive components. This gives an actual use of
the covering-sweep covariance theorem.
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

private theorem collar_zeroSlab_subset {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : 6 ≤ L 0) :
    collarLinks (timeSlabLinks (L := L) {0}) ⊆ timeSlabLinks {1, L 0 - 1} := by
  intro e he
  obtain ⟨he, hnot⟩ := Finset.mem_sdiff.mp he
  obtain ⟨p, hp, i, rfl⟩ := WilsonPolymer.mem_occupiedLinks.mp he
  obtain ⟨j, hj⟩ := (WilsonPolymer.mem_sourceFaces _ _).mp hp
  have hj0 : ((WilsonGradient.plaquetteEdge p j).1 0).val = 0 := by
    simpa only [mem_timeSlabLinks, Finset.mem_singleton] using hj
  have hn0 : ((WilsonGradient.plaquetteEdge p i).1 0).val ≠ 0 := by
    simpa only [mem_timeSlabLinks, Finset.mem_singleton] using hnot
  let t := p.1.1 0
  have ht := ZMod.val_lt t
  have hn : (t+1).val = if t.val+1 < L 0 then t.val+1 else 0 := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < L 0)]
    split_ifs with hh
    · exact Nat.mod_eq_of_lt hh
    · have heq : t.val+1 = L 0 := by omega
      rw [heq, Nat.mod_self]
  apply mem_timeSlabLinks.mpr
  rcases edgeTime p i with hi|hi <;> rcases edgeTime p j with hj'|hj'
  · rw [hi]
    rw [hi] at hn0
    rw [hj'] at hj0
    contradiction
  · rw [hi]
    rw [hi] at hn0
    rw [hj'] at hj0
    change (t+1).val = 0 at hj0
    rw [hn] at hj0
    change t.val ∈ _
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases ht' : t.val + 1 < L 0
    · simp [ht'] at hj0
    · omega
  · rw [hi]
    rw [hj'] at hj0
    change t.val = 0 at hj0
    change (t+1).val ∈ _
    rw [hn, hj0]
    simp [show 1 < L 0 by omega]
  · rw [hi]
    rw [hi] at hn0
    rw [hj'] at hj0
    contradiction

private theorem collar_empty {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] :
    collarLinks (∅ : Finset (Link4D L)) = ∅ := by
  simp [collarLinks, WilsonPolymer.occupiedLinks, WilsonPolymer.sourceFaces]

/-- On every even temporal torus of length at least six, whole-slab
checkerboarding is a disjoint cover. A separated covering sweep exists for
the entire two spatial slices at times zero and three. The unused even
and odd slices occur as inactive blocks, not spurious support labels. -/
theorem exists_covering_timeSlabSweep {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hEven : 2 ∣ L 0) (hL : 6 ≤ L 0) :
    ∃ B C S' T' : Finset (Link4D L), Disjoint B C ∧ B ∪ C = Finset.univ ∧
      Nonempty (SeparatedSweepStep B C (timeSlabLinks {0}) (timeSlabLinks {3}) S' T') := by
  let E := (Finset.range (L 0)).filter fun t => t % 2 = 0
  let O := (Finset.range (L 0)).filter fun t => t % 2 = 1
  let A := ({0} : Finset ℕ)
  let D := ({3} : Finset ℕ)
  let I := E \ A
  let J := ({1, L 0 - 1} : Finset ℕ)
  let K := O \ (J ∪ D)
  have hA : A ⊆ E := by simp [A, E, show 0 < L 0 by omega]
  have hJD : J ∪ D ⊆ O := by
    intro t ht
    simp only [J, D, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht
    simp only [O, Finset.mem_filter, Finset.mem_range]
    rcases ht with (rfl|rfl)|rfl <;> constructor <;> omega
  have heCover : E = (A ∪ ∅) ∪ I := by
    simp [I, Finset.union_sdiff_of_subset hA]
  have hoCover : O = (J ∪ D) ∪ K := by
    simp [K, Finset.union_sdiff_of_subset hJD]
  have hEO : Disjoint E O := Finset.disjoint_left.mpr fun t ht hu => by
    simp only [E, Finset.mem_filter] at ht
    simp only [O, Finset.mem_filter] at hu
    omega
  have hEOcover : timeSlabLinks (L := L) E ∪ timeSlabLinks O = Finset.univ := by
    ext e
    have hv := ZMod.val_lt (e.1 0)
    simp only [Finset.mem_union, Finset.mem_univ, mem_timeSlabLinks, E, O,
      Finset.mem_filter, Finset.mem_range, iff_true]
    omega
  have hAp : ∀ t ∈ A, t % 2 = 0 := by
    intro t ht; simp [A] at ht; omega
  have hIp : ∀ t ∈ I, t % 2 = 0 := fun t ht => (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).2
  have hJp : ∀ t ∈ J, t % 2 = 1 :=
    fun t ht => (Finset.mem_filter.mp (hJD (Finset.mem_union_left _ ht))).2
  have hDp : ∀ t ∈ D, t % 2 = 1 := by
    intro t ht; simp [D] at ht; omega
  have hKp : ∀ t ∈ K, t % 2 = 1 := fun t ht => (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).2
  have hJDdisj : Disjoint J D := by
    refine Finset.disjoint_left.mpr ?_
    intro t ht hu
    simp only [J, D, Finset.mem_insert, Finset.mem_singleton] at ht hu
    omega
  have hIK : Disjoint (A ∪ ∅) I := by
    simp only [Finset.union_empty]
    exact Finset.disjoint_left.mpr fun t ht hu => (Finset.mem_sdiff.mp hu).2 ht
  have hJK : Disjoint (J ∪ D) K :=
    Finset.disjoint_left.mpr fun t ht hu => (Finset.mem_sdiff.mp hu).2 ht
  have hAK : Disjoint A I := by simpa using hIK
  have hS' : ((timeSlabLinks (L := L) A \ timeSlabLinks A) ∪ collarLinks (timeSlabLinks A))
      ⊆ timeSlabLinks J := by
    simpa [A, J] using (collar_zeroSlab_subset (L := L) hL)
  have hT' : ((timeSlabLinks (L := L) D \ timeSlabLinks ∅) ∪ collarLinks (timeSlabLinks ∅))
      = timeSlabLinks D := by simp [timeSlabLinks_empty, collar_empty]
  let S' := ((((timeSlabLinks (L := L) A \ timeSlabLinks A) ∪
    collarLinks (timeSlabLinks A)) \ timeSlabLinks J) ∪ collarLinks (timeSlabLinks J))
  let T' := ((((timeSlabLinks (L := L) D \ timeSlabLinks ∅) ∪
    collarLinks (timeSlabLinks ∅)) \ timeSlabLinks D) ∪ collarLinks (timeSlabLinks D))
  refine ⟨timeSlabLinks E, timeSlabLinks O, S', T', timeSlabLinks_disjoint hEO, hEOcover,
    ⟨⟨timeSlabLinks A, timeSlabLinks ∅, timeSlabLinks I,
      timeSlabLinks J, timeSlabLinks D, timeSlabLinks K,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩⟩⟩
  · rw [← timeSlabLinks_union, ← timeSlabLinks_union, ← heCover]
  · exact timeSlabs_separated hEven hL (Finset.disjoint_empty_right _)
      hAp (fun t ht => (Finset.notMem_empty t ht).elim)
  · rw [← timeSlabLinks_union]
    exact timeSlabs_separated hEven hL hIK (by simpa using hAp) hIp
  · simp [timeSlabLinks_empty]
  · exact timeSlabLinks_disjoint (by decide : Disjoint ({3} : Finset ℕ) {0})
  · exact timeSlabLinks_disjoint hAK
  · exact timeSlabLinks_disjoint (Finset.disjoint_left.mpr (fun t ht hu => by
      have hp := hIp t hu
      have hq := hDp t ht
      omega))
  · rw [← timeSlabLinks_union, ← timeSlabLinks_union, ← hoCover]
  · exact timeSlabs_separated hEven hL hJDdisj hJp hDp
  · rw [← timeSlabLinks_union]
    exact timeSlabs_separated hEven hL hJK
      (fun t ht => (Finset.mem_union.mp ht).elim (hJp t) (hDp t)) hKp
  · exact (timeSlabLinks_disjoint hJDdisj).mono_left hS'
  · rw [hT']; exact timeSlabLinks_disjoint hJDdisj.symm
  · exact (timeSlabLinks_disjoint (Finset.disjoint_left.mpr
      (fun t ht hu => (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left _ ht)))).mono_left hS'
  · rw [hT']
    exact timeSlabLinks_disjoint (Finset.disjoint_left.mpr
      (fun t ht hu => (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_right _ ht)))

private def minusIdentitySU2 : SUN 2 :=
  ⟨-(1 : Matrix (Fin 2) (Fin 2) ℂ), Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨Matrix.mem_unitaryGroup_iff.mpr (by simp), by simp [Matrix.det_neg]⟩⟩

/-- A genuine nonconstant gauge-invariant plaquette trace supported on an
arbitrary spatial slice, as long as a transverse spatial period exceeds one. -/
theorem exists_nonconstant_spatial_plaquette {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (htwo : 1 < L 2) (t : ℕ) (ht : t < L 0) :
    ∃ F : GaugeConfig 2 L → ℝ, Continuous F ∧ IsGaugeInvariant F ∧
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
  refine ⟨F, hF, ?_, ?_, ?_⟩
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

/-- Concrete non-vacuous application of the covariance bound on the two
spatial time slices. No analytic contraction hypothesis is necessary. -/
theorem abs_covariance_wilsonMeasure_timeSlabs_le
    (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (hEven : 2 ∣ L 0) (hL : 6 ≤ L 0)
    {F G : GaugeConfig N L → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hFi : IsGaugeInvariant F) (hGi : IsGaugeInvariant G)
    (hFs : DependsOn F (↑(timeSlabLinks (L := L) {0}) : Set (Link4D L)))
    (hGs : DependsOn G (↑(timeSlabLinks (L := L) {3}) : Set (Link4D L))) :
    let μ := wilsonMeasure N L β
    let mF := ∫ U, F U ∂μ
    let mG := ∫ U, G U ∂μ
    |∫ U, (F U - mF) * (G U - mG) ∂μ| ≤
      (1-wilsonSweepMinorization L β) *
        Real.sqrt (∫ U, (F U - mF)^2 ∂μ) *
        Real.sqrt (∫ U, (G U - mG)^2 ∂μ) := by
  obtain ⟨B, C, S', T', hd, hc, ⟨hstep⟩⟩ := exists_covering_timeSlabSweep (L := L) hEven hL
  let S : ℕ → Finset (Link4D L) := fun n => if n = 0 then timeSlabLinks {0} else S'
  let T : ℕ → Finset (Link4D L) := fun n => if n = 0 then timeSlabLinks {3} else T'
  have hs : ∀ k < 1, SeparatedSweepStep B C (S k) (T k) (S (k+1)) (T (k+1)) := by
    intro k hk
    have : k = 0 := by omega
    subst k
    simpa [S,T] using hstep
  have hb := abs_covariance_wilsonMeasure_le_of_covering_sweep N β B C hd hc S T hs
    hF hG hFi hGi (by simpa [S] using hFs) (by simpa [T] using hGs)
  simpa [wilsonSweepTheta_sq] using hb

end TruthMines.Core.MeasureTheory.GaugeTheory
