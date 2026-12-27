/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalDeterminantConstituent
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.FibreEulerProduct
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CuspidalPartialPoleDichotomy

/-! Arthur--Clozel III.3.1, recognition of genuine cuspidal constituents
from their common unramified cyclic base-change parameters. -/
@[expose] public noncomputable section
set_option autoImplicit false
open NumberField Matrix Filter Set Topology MeasureTheory
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open scoped Classical IsMulCommutative
namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
variable (e : F≤L) [letI := incAlg e; IsGalois F L]
  [letI := incAlg e; IsMulCommutative Gal(L/F)]
variable {n : ℕ}
variable (μ : Measure (normOneGL (n+1) F)) [μ.IsHaarMeasure]
variable (μC : Measure (GeneralLinearGroup (Fin (n+1)) ℂ)) [μC.IsHaarMeasure]
variable (χ₁ χ₂ : Multiplicative ℝ→*Circle)
variable (S₁ S₂ : ClosedSubmodule ℂ (cuspHilbert μ))
variable (hS₁ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) S₁)
variable (hS₂ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) S₂)
local notation "π₁" => cuspidalSummandAction μ χ₁ S₁ hS₁
local notation "π₂" => cuspidalSummandAction μ χ₂ S₂ hS₂
local notation "C" => heckeBaseChangeKer e

set_option maxHeartbeats 600000 in
include μC in
private theorem recognition_from_parameters
    (hc₁ : Continuous fun t : ℝ=>χ₁ (Multiplicative.ofAdd t))
    (hc₂ : Continuous fun t : ℝ=>χ₂ (Multiplicative.ofAdd t))
    (hmin₁ : IsMinimalCuspidal μ χ₁ S₁) (hmin₂ : IsMinimalCuspidal μ χ₂ S₂)
    (hS₁₀ : S₁≠⊥) (hS₂₀ : S₂≠⊥)
    (a b : FinPlace F → SatakeParameter (n+1)) (E₀ : Finset (FinPlace F))
    (ha : ∀ v∉E₀, IsAdelicSatakeParameter (E:=S₁) π₁ v (a v))
    (hb : ∀ v∉E₀, IsAdelicSatakeParameter (E:=S₂) π₂ v (b v))
    (hdeg : ∀ v∉E₀, letI := incAlg e; ∑ w∈Artin.above e v,w.relF (inc e)=Module.finrank F L)
    (hm : ∀ v∉E₀, ∀ w∈Artin.above e v,(a v).baseChange (inc e) w=(b v).baseChange (inc e) w)
    (ω₁ ω₂ : Idele F→*Circle)
    (hω₁ : HasCentralAction (E:=S₁) π₁ (scalarAdelicGL (n+1)) ω₁)
    (hω₂ : HasCentralAction (E:=S₂) π₂ (scalarAdelicGL (n+1)) ω₂)
    (ξ : CFT.Hecke F) (hξ : ∀ t,(ξ t:ℂ)=(ω₁ t:ℂ)*star (ω₂ t:ℂ)) :
    ∃ η : C,χ₁=χ₂ ∧ heckeDetTwistConstituent μ η.val S₁=S₂ := by
  letI := incAlg e
  let σ : ℝ := ((n+1+(n+1)*(n+1)+1:ℕ):ℝ)
  let T (η : C) := heckeDetTwistConstituent μ η.val S₁
  have hT (η : C) : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) (T η) :=
    heckeDetTwistConstituent_invariant μ χ₁ η.val S₁ hS₁
  have hTmin (η : C) : IsMinimalCuspidal μ χ₁ (T η) := heckeDetTwistConstituent_minimal μ χ₁ η.val S₁ hmin₁
  have hT₀ (η : C) : T η≠⊥ := heckeDetTwistConstituent_ne_bot μ η.val S₁ hS₁₀
  let Ω (η : C) := heckeCircle η.val^(n+1)*ω₁
  have hΩ (η : C) : HasCentralAction (E:=T η) (cuspidalSummandAction μ χ₁ (T η) (hT η))
      (scalarAdelicGL (n+1)) (Ω η) := heckeDetTwistConstituent_fullCenter μ χ₁ η.val S₁ hS₁ ω₁ hω₁
  have hΩ₁ (η : C) (t : Idele F) : ((η.val^(n+1)) t:ℂ)=((Ω η) t:ℂ)*star (ω₁ t:ℂ) := by
    rw [CFT.Hecke.pow_apply]
    push_cast
    change (η.val t:ℂ)^(n+1)=(η.val t:ℂ)^(n+1)*(ω₁ t:ℂ)*star (ω₁ t:ℂ)
    have hone : (ω₁ t:ℂ)*star (ω₁ t:ℂ)=1 := by
      rw [Complex.star_def]
      simpa only [Circle.norm_coe,one_pow,Complex.ofReal_one] using
        Complex.mul_conj' (ω₁ t:ℂ)
    rw [mul_assoc,hone,mul_one]
  have hΩ₂ (η : C) (t : Idele F) : ((η.val^(n+1)*ξ) t:ℂ)=((Ω η) t:ℂ)*star (ω₂ t:ℂ) := by
    rw [CFT.Hecke.mul_apply,CFT.Hecke.pow_apply]
    push_cast
    change (η.val t:ℂ)^(n+1)*(ξ t:ℂ)=(η.val t:ℂ)^(n+1)*(ω₁ t:ℂ)*star (ω₂ t:ℂ)
    rw [hξ,mul_assoc]
  have htw (η : C) (v : FinPlace F) (hv : v∉E₀) :
      IsAdelicSatakeParameter (E:=T η) (cuspidalSummandAction μ χ₁ (T η) (hT η))
        v (totalHeckeTwist a η.val v) := by
    have hη := unramified_of_mem_heckeBaseChangeKer e v (hdeg v hv) η
    simpa only [totalHeckeTwist,dif_pos hη] using
      heckeDetTwistConstituent_satake μ χ₁ η.val S₁ hS₁ v hη (a v) (ha v hv)

  have hsC (η : C) := cuspidalConstituents_partialL_exact_order_on_cofinal (μC:=μC)
    μ χ₁ χ₁ (T η) S₁ (hT η) hS₁ hc₁ hc₁ (hTmin η) hmin₁ (hT₀ η) hS₁₀
    E₀ (η.val^(n+1)) (Ω η) ω₁ (hΩ η) hω₁ (hΩ₁ η)
  have hcC (η : C) := cuspidalConstituents_partialL_exact_order_on_cofinal (μC:=μC)
    μ χ₁ χ₂ (T η) S₂ (hT η) hS₂ hc₁ hc₂ (hTmin η) hmin₂ (hT₀ η) hS₂₀
    E₀ (η.val^(n+1)*ξ) (Ω η) ω₂ (hΩ η) hω₂ (hΩ₂ η)
  choose Bs hBs hsCont using hsC
  choose Bc hBc hcCont using hcC
  let E := E₀ ∪ (Finset.univ.biUnion Bs) ∪ (Finset.univ.biUnion Bc)
  have hE₀E : E₀⊆E := by intro v hv; simp [E,hv]
  have hBsE (η : C) : Bs η⊆E := by
    intro v hv
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨η,Finset.mem_univ _,hv⟩
  have hBcE (η : C) : Bc η⊆E := by
    intro v hv
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨η,Finset.mem_univ _,hv⟩
  choose Rs hRs hsord using (fun η : C=>hsCont η E (hBsE η))
  choose Rc hRc hcord using (fun η : C=>hcCont η E (hBcE η))
  have hgoodE (v : FinPlace F) (hv : v∉E) : v∉E₀ :=
    fun he=>hv (hE₀E he)
  have hwE (η : C) (v : FinPlace F) (hv : v∉E) :=
    htw η v (fun he=>hv (hE₀E he))
  have hsa (η : C) (v : FinPlace F) (hv : v∉E) :
      (Rs η).a v=totalHeckeTwist a η.val v :=
    unique_cuspConstituent_parameter μ χ₁ (T η) (hT η) (hTmin η) v _ _
      ((Rs η).satake₁ v (by rw [hRs]; exact hv)) (hwE η v hv)
  have hsb (η : C) (v : FinPlace F) (hv : v∉E) : (Rs η).b v=a v :=
    unique_cuspConstituent_parameter μ χ₁ S₁ hS₁ hmin₁ v _ _
      ((Rs η).satake₂ v (by rw [hRs]; exact hv)) (ha v (hgoodE v hv))
  have hca (η : C) (v : FinPlace F) (hv : v∉E) :
      (Rc η).a v=totalHeckeTwist a η.val v :=
    unique_cuspConstituent_parameter μ χ₁ (T η) (hT η) (hTmin η) v _ _
      ((Rc η).satake₁ v (by rw [hRc]; exact hv)) (hwE η v hv)
  have hcb (η : C) (v : FinPlace F) (hv : v∉E) : (Rc η).b v=b v :=
    unique_cuspConstituent_parameter μ χ₂ S₂ hS₂ hmin₂ v _ _
      ((Rc η).satake₂ v (by rw [hRc]; exact hv)) (hb v (hgoodE v hv))
  have hu₁ := closedAction_unitary (cuspHilbertAction μ (Nat.succ_pos n) χ₁) S₁ hS₁
    (cuspHilbertAction_unitary μ (Nat.succ_pos n) χ₁)
  have hu₂ := closedAction_unitary (cuspHilbertAction μ (Nat.succ_pos n) χ₂) S₂ hS₂
    (cuspHilbertAction_unitary μ (Nat.succ_pos n) χ₂)
  have huT (η : C) := closedAction_unitary (cuspHilbertAction μ (Nat.succ_pos n) χ₁) (T η) (hT η)
    (cuspHilbertAction_unitary μ (Nat.succ_pos n) χ₁)
  have hconja (v : FinPlace F) (hv : v∉E) : (a v).reciprocal=(a v).conj :=
    ((ha v (hgoodE v hv)).conj_eq_reciprocal hu₁).symm
  have hconjb (v : FinPlace F) (hv : v∉E) : (b v).reciprocal=(b v).conj :=
    ((hb v (hgoodE v hv)).conj_eq_reciprocal hu₂).symm
  have hsVal (η : C) (s : ℂ) (hs : 2*σ+1<s.re) :
      (Rs η).cross.value s=partialRankinSelbergL E (totalHeckeTwist a η.val) (fun v=>(a v).conj) s := by
    rw [(Rs η).cross.agrees s hs,hRs η]
    exact congrFun (partialRankinSelbergL_eq_of_eq_outside E
      (hsa η) (fun v hv=>by rw [hsb η v hv,hconja v hv])) s
  have hcVal (η : C) (s : ℂ) (hs : 2*σ+1<s.re) :
      (Rc η).cross.value s=partialRankinSelbergL E (totalHeckeTwist a η.val) (fun v=>(b v).conj) s := by
    rw [(Rc η).cross.agrees s hs,hRc η]
    exact congrFun (partialRankinSelbergL_eq_of_eq_outside E
      (hca η) (fun v hv=>by rw [hcb η v hv,hconjb v hv])) s
  have hboundA (v : FinPlace F) (hv : v∉E) (z : ℂˣ) (hz : z∈(a v).conj.eigenvalues) :
      ‖(z:ℂ)‖≤(v.asIdeal.absNorm:ℝ)^σ := by
    obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hz
    change ‖star (u:ℂ)‖≤_
    rw [norm_star]
    simpa only [σ,Real.rpow_natCast] using (ha v (hgoodE v hv)).eigenvalue_growth hu₁ hu
  have hboundB (v : FinPlace F) (hv : v∉E) (z : ℂˣ) (hz : z∈(b v).conj.eigenvalues) :
      ‖(z:ℂ)‖≤(v.asIdeal.absNorm:ℝ)^σ := by
    obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hz
    change ‖star (u:ℂ)‖≤_
    rw [norm_star]
    simpa only [σ,Real.rpow_natCast] using (hb v (hgoodE v hv)).eigenvalue_growth hu₂ hu
  have hboundT (η : C) (v : FinPlace F) (hv : v∉E) (z : ℂˣ)
      (hz : z∈(totalHeckeTwist a η.val v).eigenvalues) :
      ‖(z:ℂ)‖≤(v.asIdeal.absNorm:ℝ)^σ := by
    simpa only [σ,Real.rpow_natCast] using (hwE η v hv).eigenvalue_growth (huT η) hz
  let P (η : C) := (Rs η).cross.value
  let Q (η : C) := (Rc η).cross.value
  have hP (η : C) : Meromorphic (P η) := meromorphicOn_univ.mp (Rs η).cross.nf.meromorphicOn
  have hQ (η : C) : Meromorphic (Q η) := meromorphicOn_univ.mp (Rc η).cross.nf.meromorphicOn
  have hPord (η : C) : meromorphicOrderAt (P η) 1≤0 := by
    change meromorphicOrderAt (Rs η).cross.value 1≤0
    rw [hsord η]
    split
    · exact WithTop.coe_le_coe.mpr (by omega : (-1:ℤ)≤0)
    · exact le_rfl
  have hPone : meromorphicOrderAt (P 1) 1=(-1:ℤ) := by
    change meromorphicOrderAt (Rs 1).cross.value 1=(-1:ℤ)
    rw [hsord 1]
    simp [T]
  have hPQ (s : ℂ) (hs : 2*σ+1<s.re) : (∏ η,P η s)=∏ η,Q η s := by
    simp only [P,Q,hsVal _ s hs,hcVal _ s hs]
    have hs' : σ+σ+1<s.re := by linarith
    symm
    exact partialEuler_twists_eq_of_matchingBaseChange e E a b
      (fun v hv=>hdeg v (hgoodE v hv)) (fun v hv=>hm v (hgoodE v hv)) s
      (fun η=>(partialRankinSelbergL_hasProd_and_ne_zero E _ _ (hboundT η) hboundA hs').1)
      (fun η=>(partialRankinSelbergL_hasProd_and_ne_zero E _ _ (hboundT η) hboundB hs').1)
  obtain ⟨η,hη⟩ := order_counting_fibre (1:C) P Q hP hQ hPone hPord (2*σ+1) hPQ
  have hOrder := hcord η
  have he : χ₁=χ₂∧T η=S₂ := by
    by_contra hn
    exact hη (by simpa [Q,hn] using hOrder)
  exact ⟨η,he⟩

private theorem eventually_choose_pairs {X A B : Type*} (f : Filter X) (a₀ : A) (b₀ : B)
    (R : X→A→B→Prop) (h : ∀ᶠ x in f,∃ a b,R x a b) :
    ∃ a : X→A,∃ b : X→B,∀ᶠ x in f,R x (a x) (b x) := by
  have hchoose (x : X) : ∃ a b,(∃ a' b',R x a' b') → R x a b := by
    by_cases hx : ∃ a' b',R x a' b'
    · obtain ⟨a,b,hab⟩ := hx
      exact ⟨a,b,fun _=>hab⟩
    · exact ⟨a₀,b₀,fun he=>False.elim (hx he)⟩
  choose a b hab using hchoose
  exact ⟨a,b,h.mono fun x hx=>hab x hx⟩

private theorem exists_finset_of_cofinite {X : Type*} {P : X→Prop}
    (h : ∀ᶠ x in cofinite,P x) : ∃ E : Finset X,∀ x∉E,P x := by
  refine ⟨(eventually_cofinite.mp h).toFinset,?_⟩
  intro x hx
  by_contra hn
  exact hx ((eventually_cofinite.mp h).mem_toFinset.mpr hn)

set_option maxHeartbeats 400000 in
private theorem central_ratio_from_cofinite_parameters
    (hc₁ : Continuous fun t : ℝ=>χ₁ (Multiplicative.ofAdd t))
    (hc₂ : Continuous fun t : ℝ=>χ₂ (Multiplicative.ofAdd t))
    (hmin₁ : IsMinimalCuspidal μ χ₁ S₁) (hmin₂ : IsMinimalCuspidal μ χ₂ S₂)
    (hS₁₀ : S₁≠⊥) (hS₂₀ : S₂≠⊥) (a b : FinPlace F → SatakeParameter (n+1))
    (hgood : ∀ᶠ v : FinPlace F in cofinite,
      IsAdelicSatakeParameter (E:=S₁) π₁ v (a v) ∧ IsAdelicSatakeParameter (E:=S₂) π₂ v (b v) ∧
      ∀ w∈Artin.above e v,(a v).baseChange (inc e) w=(b v).baseChange (inc e) w) :
    ∃ ω₁ ω₂ : Idele F→*Circle,∃ ξ : CFT.Hecke F,
      HasCentralAction (E:=S₁) π₁ (scalarAdelicGL (n+1)) ω₁ ∧
      HasCentralAction (E:=S₂) π₂ (scalarAdelicGL (n+1)) ω₂ ∧
      ∀ t,(ξ t:ℂ)=(ω₁ t:ℂ)*star (ω₂ t:ℂ) := by
  obtain ⟨ω₁,hω₁c,hω₁,hω₁p,hω₁s⟩ :=
    cuspConstituent_centralCharacter_satake (K:=F) (n:=n) μ χ₁ S₁ hS₁ hc₁ hmin₁ hS₁₀
  obtain ⟨ω₂,hω₂c,hω₂,hω₂p,hω₂s⟩ :=
    cuspConstituent_centralCharacter_satake (K:=F) (n:=n) μ χ₂ S₂ hS₂ hc₂ hmin₂ hS₂₀
  have haω : ∀ᶠ v : FinPlace F in cofinite,∀ u : (Place.fin v).Completionˣ,
      (ω₁ (Idele.single (.fin v) u):ℂ)=((a v).eigenvalues.prod:ℂ)^v.ord u := by
    filter_upwards [hgood,hω₁s] with v hv h
    exact h (a v) hv.1
  have hbω : ∀ᶠ v : FinPlace F in cofinite,∀ u : (Place.fin v).Completionˣ,
      (ω₂ (Idele.single (.fin v) u):ℂ)=((b v).eigenvalues.prod:ℂ)^v.ord u := by
    filter_upwards [hgood,hω₂s] with v hv h
    exact h (b v) hv.2.1
  have hdeg := eventually_unramified_degree_sum e
  obtain ⟨ξ,hξ⟩ := exists_hecke_centralRatio_of_matchingBaseChange e ω₁ ω₂ hω₁c hω₂c hω₁p hω₂p
    a b haω hbω (by filter_upwards [hgood,hdeg] with v hv hd; exact ⟨hd,hv.2.2⟩)
  exact ⟨ω₁,ω₂,ξ,hω₁,hω₂,hξ⟩

set_option maxHeartbeats 400000 in
include μC in
/-- Genuine cyclic base-change fibres: equality of the actual unramified
base-change parameters at almost every finite place forces a single
finite-order determinant twist from the norm-kernel character group. -/
theorem cuspidalConstituents_exists_normKernel_twist
    (hc₁ : Continuous fun t : ℝ=>χ₁ (Multiplicative.ofAdd t))
    (hc₂ : Continuous fun t : ℝ=>χ₂ (Multiplicative.ofAdd t))
    (hmin₁ : IsMinimalCuspidal μ χ₁ S₁) (hmin₂ : IsMinimalCuspidal μ χ₂ S₂)
    (hS₁₀ : S₁≠⊥) (hS₂₀ : S₂≠⊥)
    (hmatch : ∀ᶠ v : FinPlace F in cofinite,∃ a b : SatakeParameter (n+1),
      IsAdelicSatakeParameter (E:=S₁) π₁ v a ∧ IsAdelicSatakeParameter (E:=S₂) π₂ v b ∧
      ∀ w ∈ Artin.above e v,a.baseChange (inc e) w=b.baseChange (inc e) w) :
    ∃ η : C,χ₁=χ₂ ∧ heckeDetTwistConstituent μ η.val S₁=S₂ := by
  letI := incAlg e
  let fallback : SatakeParameter (n+1) := ⟨Multiset.replicate (n+1) 1,by simp⟩
  obtain ⟨a,b,hgood⟩ := eventually_choose_pairs (X:=FinPlace F)
    (A:=SatakeParameter (n+1)) (B:=SatakeParameter (n+1)) cofinite fallback fallback
    (fun v a b => IsAdelicSatakeParameter (E:=S₁) π₁ v a ∧
      IsAdelicSatakeParameter (E:=S₂) π₂ v b ∧
      ∀ w∈Artin.above e v,a.baseChange (inc e) w=b.baseChange (inc e) w) hmatch
  obtain ⟨ω₁,ω₂,ξ,hω₁,hω₂,hξ⟩ := central_ratio_from_cofinite_parameters (F:=F) (L:=L) (n:=n)
    e μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ hc₁ hc₂ hmin₁ hmin₂ hS₁₀ hS₂₀ a b hgood
  obtain ⟨E₀,hE₀⟩ := exists_finset_of_cofinite (hgood.and (eventually_unramified_degree_sum e))
  exact recognition_from_parameters (F:=F) (L:=L) (n:=n) (μC:=μC) e μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ hc₁ hc₂ hmin₁ hmin₂ hS₁₀ hS₂₀
    a b E₀ (fun v hv=>(hE₀ v hv).1.1) (fun v hv=>(hE₀ v hv).1.2.1)
    (fun v hv=>(hE₀ v hv).2) (fun v hv=>(hE₀ v hv).1.2.2) ω₁ ω₂ hω₁ hω₂ ξ hξ

/-- Twisting by a genuine norm-kernel character does not change the
cofinite base-change Satake data of an actual cuspidal representation. -/
theorem cuspidalConstituents_matching_of_normKernel_twist
    (hc₁ : Continuous fun t : ℝ=>χ₁ (Multiplicative.ofAdd t))
    (hmin₁ : IsMinimalCuspidal μ χ₁ S₁) (hS₁₀ : S₁≠⊥)
    (η : C) (h : χ₁=χ₂ ∧ heckeDetTwistConstituent μ η.val S₁=S₂) :
    ∀ᶠ v : FinPlace F in cofinite,∃ a b : SatakeParameter (n+1),
      IsAdelicSatakeParameter (E:=S₁) π₁ v a ∧ IsAdelicSatakeParameter (E:=S₂) π₂ v b ∧
      ∀ w ∈ Artin.above e v,a.baseChange (inc e) w=b.baseChange (inc e) w := by
  obtain ⟨hχ,hT⟩ := h
  subst χ₂
  subst S₂
  letI : Nontrivial S₁ := Submodule.nontrivial_iff_ne_bot.mpr
    (fun h=>hS₁₀ (ClosedSubmodule.toSubmodule_injective h))
  have hparam := cuspidalSummand_unramified_reciprocal μ χ₁ S₁ hS₁ hc₁
    (cuspConstituent_cyclic μ (Nat.succ_pos n) χ₁ S₁ hS₁ hmin₁)
  filter_upwards [hparam,η.val.eventually_unramified] with v hv hη
  obtain ⟨a,ha,_⟩ := hv
  refine ⟨a,a.twistHecke η.val v hη,ha.1,heckeDetTwistConstituent_satake μ χ₁ η.val S₁ hS₁ v hη a ha.1,?_⟩
  intro w hw
  exact (baseChange_twist_normKernel e η v w ((Artin.mem_above e v).mp hw) hη a).symm

set_option maxHeartbeats 350000 in
include μC in
/-- The full fibre recognition equivalence for genuine irreducible
cuspidal constituents. This is not the existence of a global lift. -/
theorem cuspidalConstituents_baseChange_fibre_iff_normKernel_twist
    (hc₁ : Continuous fun t : ℝ=>χ₁ (Multiplicative.ofAdd t))
    (hc₂ : Continuous fun t : ℝ=>χ₂ (Multiplicative.ofAdd t))
    (hmin₁ : IsMinimalCuspidal μ χ₁ S₁) (hmin₂ : IsMinimalCuspidal μ χ₂ S₂)
    (hS₁₀ : S₁≠⊥) (hS₂₀ : S₂≠⊥) :
    (∀ᶠ v : FinPlace F in cofinite,∃ a b : SatakeParameter (n+1),
      IsAdelicSatakeParameter (E:=S₁) π₁ v a ∧ IsAdelicSatakeParameter (E:=S₂) π₂ v b ∧
      ∀ w ∈ Artin.above e v,a.baseChange (inc e) w=b.baseChange (inc e) w) ↔
      ∃ η : C,χ₁=χ₂ ∧ heckeDetTwistConstituent μ η.val S₁=S₂ :=
  ⟨cuspidalConstituents_exists_normKernel_twist (μC:=μC) e μ χ₁ χ₂ S₁ S₂ hS₁ hS₂
      hc₁ hc₂ hmin₁ hmin₂ hS₁₀ hS₂₀,
    fun ⟨η,h⟩=>cuspidalConstituents_matching_of_normKernel_twist e μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ hc₁ hmin₁ hS₁₀ η h⟩

end TruthMines.Core.NumberTheory.Automorphic.Global

