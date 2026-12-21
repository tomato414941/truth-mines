module

public import TruthMines.MetricVoting.ThreeTypes.Types
import TruthMines.MetricVoting.TwoLevel.Boundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The uniform upper bound for arbitrary weakly consistent metrics -/

@[expose] public section

namespace TruthMines.MetricVoting.ThreeTypes

open Finset
open scoped Classical

variable {D L : ℝ}

private theorem from_bound (hc : Certificate) (hf : TwoLevel.Family 0 (1+2*L))
    (hL : ref ≤ L) (hl : L ≤ 0.557) (le : 1+2*L ≤ D) : WeaklyAttainable D := by
  have hn : 0 ≤ L := le_trans (by norm_num [ref]) hL
  intro C V _ _ _ _ P hP small
  obtain ⟨Q,g,he,hinj⟩ := types hP small
  obtain ⟨a,ha,hs,freq⟩ := frequencies g
  obtain ⟨p,hp⟩ := good_exists hc hf hL hl hinj ha hs
  refine ⟨p,?_⟩
  intro m hm b
  let : PseudoMetricSpace (V ⊕ C) := m
  let c (i : C) : V ⊕ C := .inr i
  let u (v : V) : V ⊕ C := .inl v
  let x (i : C) := dist (c b) (c i)
  let y (v : V) (i : C) := dist (u v) (c i)
  change ∑ j, p.prob j * (∑ v, y v j) ≤ D * ∑ v, y v b
  change ∀ v i j, P v i < P v j → y v i ≤ y v j at hm
  let f (t : I) (i : C) := (univ.filter fun k => Q t i ≤ Q t k).inf'
    ⟨i,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩ x
  let δ (t : I) := univ.sup' univ_nonempty (fun i => x i - f t i)
  have suff (t : I) (i j : C) (h : Q t i ≤ Q t j) : f t i ≤ x j :=
    inf'_le x (mem_filter.mpr ⟨mem_univ _,h⟩)
  have drop (t : I) (i j : C) (h : Q t i ≤ Q t j) : x i - x j ≤ δ t :=
    le_trans (sub_le_sub_left (suff _ _ _ h) _)
      (le_sup' (fun k => x k - f t k) (mem_univ i))
  have bias : Bias Q x δ f := ⟨fun _ => dist_nonneg,⟨b,dist_self _⟩,
    fun t => by simpa using drop t b b le_rfl,drop,suff⟩
  have mono (v : V) (i j : C) (h : Q (g v) i ≤ Q (g v) j) : y v i ≤ y v j := by
    rw [← he] at h
    rcases h.eq_or_lt with h|h
    · rw [(hP v).1 h]
    exact hm v i j h
  have tri (v : V) (j : C) : y v j ≤ y v b + x j := dist_triangle _ _ _
  have bound (v : V) (j : C) :
      y v j - D*y v b ≤ f (g v) j - L*δ (g v) := by
    have low : y v j - y v b ≤ f (g v) j := by
      refine le_inf' _ _ fun k hk => ?_
      linarith only [mono v j k (mem_filter.mp hk).2,tri v k]
    have high : δ (g v) ≤ 2*y v b := by
      refine sup'_le _ _ fun i _ => sub_le_comm.mp (le_inf' _ _ fun k hk => ?_)
      have h : x i ≤ y v b + y v i := by
        simpa only [x,y,dist_comm (c b) (u v)] using dist_triangle (c b) (u v) (c i)
      linarith only [h,mono v i k (mem_filter.mp hk).2,tri v k]
    linarith only [low,mul_le_mul_of_nonneg_left high hn,
      mul_le_mul_of_nonneg_right le (show 0 ≤ y v b from dist_nonneg)]
  have out := (sum_le_sum (s:=univ) (fun j _ => mul_le_mul_of_nonneg_left
    (sum_le_sum (s:=univ) fun v _ => bound v j) (p.nonneg j))).trans (expand hp freq bias)
  simpa only [sum_sub_distrib,mul_sub,← mul_sum,← sum_mul,p.total,one_mul,sub_nonpos] using out

theorem sufficient (hc : Certificate) (h : TwoLevel.Family 0 D) :
    WeaklyAttainable D := by
  have existsL : ∃ L, TwoLevel.Family 0 (1+2*L) ∧ ref ≤ L ∧ L ≤ 0.557 ∧ 1+2*L ≤ D := by
    rcases le_total D 2.11263538 with hd|hd
    · have lo := TwoLevel.lower_decimal h
      refine ⟨(D-1)/2,by rwa [show 1+2*((D-1)/2) = D by ring],?_,?_,?_⟩ <;>
        norm_num [ref] <;> linarith
    refine ⟨0.55631769,?_,by norm_num [ref],by norm_num,by linarith⟩
    convert TwoLevel.upper_decimal using 1
    norm_num
  obtain ⟨l,hf,hL,hl,le⟩ := existsL
  exact from_bound hc hf hL hl le

end TruthMines.MetricVoting.ThreeTypes
