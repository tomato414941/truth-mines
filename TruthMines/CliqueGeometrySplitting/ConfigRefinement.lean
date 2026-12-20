module

public import TruthMines.CliqueGeometrySplitting.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Canonical 1-Dimensional Vertex Refinement and Canonization on Arbitrary-Rank Edge Configurations

Isomorphism-equivariant 1-dimensional naive vertex refinement (`cfgWlColor`), stability transfer to
symmetric color-union graphs, automorphism group bounds, and color-and-orientation-preserving
combinatorial canonical forms (`ConfigIso`, `cfgCanonicalForm`) on arbitrary-rank edge-colored
configurations `EdgeConfig V C`:

* `cfgWlColor cfg pins`: canonical stable 1-dimensional naive vertex refinement tracking out-neighbor
  color multisets across all constituent colors `e : C` (including asymmetric/oriented colors).
* `cfgWlColor_refines_wlColor_colorUnionGraph`: `cfgWlColor cfg pins` refines `wlColor` on every
  symmetric color-union graph of `cfg`, transferring geometric discrete splitting on the
  nondominant graph directly to `cfgWlColor`.
* `card_configAut_le_pow_of_isDiscrete`: discrete `cfgWlColor cfg pins` fixes every configuration
  automorphism Fixing `pins`, bounding `Nat.card (ConfigAut cfg) ≤ |V|^|pins|`.
* `ConfigIso` and `nonempty_configIso_iff_cfgCanonicalForm_eq`: complete combinatorial canonical
  form encoding every ordered pair's original constituent color `cfg.color u v : C`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.CliqueGeometrySplitting

open scoped BigOperators

/-! ## Color-Preserving Isomorphisms of Arbitrary-Rank Configurations -/

/-- Color- and orientation-preserving isomorphism between two `C`-colored configurations
`cfg₁ : EdgeConfig V C` and `cfg₂ : EdgeConfig W C`. -/
structure ConfigIso {V W C : Type*} (cfg₁ : EdgeConfig V C) (cfg₂ : EdgeConfig W C)
    extends V ≃ W where
  map_color' : ∀ u v : V, cfg₂.color (toFun u) (toFun v) = cfg₁.color u v

namespace ConfigIso

/-- Identity configuration isomorphism. -/
def refl {V C : Type*} (cfg : EdgeConfig V C) : ConfigIso cfg cfg where
  toEquiv := Equiv.refl V
  map_color' := fun _ _ => rfl

/-- Inverse of a configuration isomorphism. -/
def symm {V W C : Type*} {cfg₁ : EdgeConfig V C} {cfg₂ : EdgeConfig W C}
    (φ : ConfigIso cfg₁ cfg₂) : ConfigIso cfg₂ cfg₁ where
  toEquiv := φ.toEquiv.symm
  map_color' := fun w₁ w₂ => by
    have h := φ.map_color' (φ.toEquiv.symm w₁) (φ.toEquiv.symm w₂)
    simp at h
    exact h.symm

end ConfigIso

/-! ## Canonical Iterated 1-Dimensional Naive Refinement on `EdgeConfig V C` -/

/-- Out-neighborhood `{w : V | cfg.color u w = e}` of vertex `u` in constituent color `e`. -/
def cfgOutFinset {V C : Type*} [Fintype V] [DecidableEq C]
    (cfg : EdgeConfig V C) (e : C) (u : V) : Finset V :=
  Finset.univ.filter (fun w => cfg.color u w = e)

/-- Canonical 1-WL step signature of vertex `u` on `cfg : EdgeConfig V C`: current vertex color
`[c u]` followed by the sorted multiset of `e`-out-neighbor colors for each constituent color
`e ∈ C` in canonical order. -/
def cfgWlSig {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (c : V → ℕ) (u : V) : List (List ℕ) :=
  [c u] :: (((Finset.univ : Finset C).sort (· ≤ ·)).map fun e =>
    (((cfgOutFinset cfg e u).val.map c).sort (· ≤ ·)))

/-- Sorted palette of all configuration 1-WL signatures occurring in `cfg` under `c`. -/
def cfgWlPalette {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (c : V → ℕ) : List (List (List ℕ)) :=
  ((Finset.univ : Finset V).image (cfgWlSig cfg c)).sort (· ≤ ·)

/-- One round of canonical 1-dimensional naive vertex refinement on `cfg`. -/
def cfgWlStepColor {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (c : V → ℕ) (u : V) : ℕ :=
  (cfgWlPalette cfg c).idxOf (cfgWlSig cfg c u)

/-- `k`-round iterated configuration color refinement starting from `initColor pins`. -/
def cfgWlIterColor {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (pins : List V) (k : ℕ) : V → ℕ :=
  (cfgWlStepColor cfg)^[k] (initColor pins)

/-- Stable canonical 1-dimensional naive vertex refinement on `cfg` after individualizing `pins`
(Sun & Wilmes, *STOC 2015*, §1.3). -/
def cfgWlColor {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (pins : List V) : V → ℕ :=
  cfgWlIterColor cfg pins (Fintype.card V)

lemma cfgWlSig_mem_cfgWlPalette {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (c : V → ℕ) (u : V) :
    cfgWlSig cfg c u ∈ cfgWlPalette cfg c := by
  unfold cfgWlPalette
  rw [Finset.mem_sort]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ u)

lemma multiset_map_cfgOutFinset_eq_iff {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (cfg : EdgeConfig V C) (e : C) (c : V → ℕ) (u v : V) :
    (cfgOutFinset cfg e u).val.map c = (cfgOutFinset cfg e v).val.map c ↔
      ∀ col : ℕ,
        (Finset.univ.filter (fun w => cfg.color u w = e ∧ c w = col)).card =
        (Finset.univ.filter (fun w => cfg.color v w = e ∧ c w = col)).card := by
  rw [Multiset.ext]
  have hcount : ∀ (x : V) (col : ℕ),
      Multiset.count col ((cfgOutFinset cfg e x).val.map c) =
        (Finset.univ.filter (fun w => cfg.color x w = e ∧ c w = col)).card := by
    intro x col
    rw [Multiset.count_map]
    have hfs : (cfgOutFinset cfg e x).filter (fun w => col = c w) =
        Finset.univ.filter (fun w => cfg.color x w = e ∧ c w = col) := by
      ext w
      simp [cfgOutFinset, eq_comm, and_comm]
    rw [← congrArg Finset.card hfs]
    rfl
  simp [hcount]

lemma cfgWlStepColor_eq_iff {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (c : V → ℕ) (u v : V) :
    cfgWlStepColor cfg c u = cfgWlStepColor cfg c v ↔
      c u = c v ∧
        ∀ (e : C) (col : ℕ),
          (Finset.univ.filter (fun w => cfg.color u w = e ∧ c w = col)).card =
          (Finset.univ.filter (fun w => cfg.color v w = e ∧ c w = col)).card := by
  unfold cfgWlStepColor
  rw [idxOf_eq_idxOf_of_mem (cfgWlSig_mem_cfgWlPalette cfg c u) (cfgWlSig_mem_cfgWlPalette cfg c v)]
  unfold cfgWlSig
  rw [List.cons.injEq, List.singleton_inj, List.map_inj_left]
  constructor
  · rintro ⟨hc, hmap⟩
    refine ⟨hc, fun e col => ?_⟩
    have he : e ∈ (Finset.univ : Finset C).sort (· ≤ ·) :=
      (Finset.mem_sort (· ≤ ·)).2 (Finset.mem_univ e)
    have hsort := hmap e he
    have hcoe := congrArg (fun l : List ℕ => (l : Multiset ℕ)) hsort
    have hm : (cfgOutFinset cfg e u).val.map c = (cfgOutFinset cfg e v).val.map c := by
      simpa [Multiset.coe_sort] using hcoe
    exact (multiset_map_cfgOutFinset_eq_iff cfg e c u v).1 hm col
  · rintro ⟨hc, hcnt⟩
    refine ⟨hc, fun e _ => ?_⟩
    have hm : (cfgOutFinset cfg e u).val.map c = (cfgOutFinset cfg e v).val.map c :=
      (multiset_map_cfgOutFinset_eq_iff cfg e c u v).2 (hcnt e)
    rw [hm]

lemma refines_cfgWlStepColor {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (c : V → ℕ) :
    Refines (cfgWlStepColor cfg c) c :=
  fun u v h => ((cfgWlStepColor_eq_iff cfg c u v).1 h).1

lemma refines_cfgWlIterColor_succ {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (pins : List V) (k : ℕ) :
    Refines (cfgWlIterColor cfg pins (k + 1)) (cfgWlIterColor cfg pins k) := by
  simpa [cfgWlIterColor, Function.iterate_succ_apply'] using
    refines_cfgWlStepColor cfg (cfgWlIterColor cfg pins k)

lemma refines_cfgWlIterColor_le {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (pins : List V) {j k : ℕ} (hjk : j ≤ k) :
    Refines (cfgWlIterColor cfg pins k) (cfgWlIterColor cfg pins j) := by
  induction k, hjk using Nat.le_induction with
  | base => exact refines_refl _
  | succ m _ ih => exact refines_trans (refines_cfgWlIterColor_succ cfg pins m) ih

/-! ### Characterization and Termination of `IsConfigStable` -/

theorem isConfigStable_iff_fiber_card {V C α : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq C] [DecidableEq α]
    (cfg : EdgeConfig V C) (χ : V → α) :
    IsConfigStable cfg χ ↔
      ∀ u v : V, χ u = χ v → ∀ (e : C) (col : α),
        (Finset.univ.filter (fun w => cfg.color u w = e ∧ χ w = col)).card =
        (Finset.univ.filter (fun w => cfg.color v w = e ∧ χ w = col)).card := by
  constructor
  · intro hSt u v huv e col
    have h := hSt u v huv e (Finset.univ.filter (fun w => χ w = col)) (isVisible_fiber χ col)
    have hfilt : ∀ x : V,
        ((Finset.univ.filter (fun w => χ w = col)).filter (fun w => cfg.color x w = e)) =
          Finset.univ.filter (fun w => cfg.color x w = e ∧ χ w = col) := by
      intro x; ext w; simp [and_comm]
    rwa [hfilt u, hfilt v] at h
  · intro hFib u v huv e S hS
    let colors : Finset α := S.image χ
    have hpart : ∀ x : V,
        S.filter (fun w => cfg.color x w = e) =
          colors.biUnion (fun col => Finset.univ.filter (fun w => cfg.color x w = e ∧ χ w = col)) := by
      intro x
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        colors, Finset.mem_image]
      constructor
      · rintro ⟨hwS, hxw⟩
        exact ⟨χ w, ⟨w, hwS, rfl⟩, hxw, rfl⟩
      · rintro ⟨col, ⟨w₀, hw₀S, rfl⟩, hxw, hEq⟩
        exact ⟨(hS w₀ w hEq.symm).1 hw₀S, hxw⟩
    have hdisj : ∀ x : V,
        Set.PairwiseDisjoint (colors : Set α)
          (fun col => Finset.univ.filter (fun w => cfg.color x w = e ∧ χ w = col)) := by
      intro x c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      have h1 := (Finset.mem_filter.1 hw₁).2.2
      have h2 := (Finset.mem_filter.1 hw₂).2.2
      exact hne (h1.symm.trans h2)
    rw [hpart u, hpart v, Finset.card_biUnion (hdisj u), Finset.card_biUnion (hdisj v)]
    exact Finset.sum_congr rfl fun col _ => hFib u v huv e col

private def cfgNumClasses {V : Type*} [Fintype V] (c : V → ℕ) : ℕ :=
  ((Finset.univ : Finset V).image c).card

private lemma cfgNumClasses_le_card {V : Type*} [Fintype V] (c : V → ℕ) :
    cfgNumClasses c ≤ Fintype.card V :=
  Finset.card_image_le

private lemma cfgNumClasses_le_of_refines {V : Type*} [Fintype V] {c' c : V → ℕ}
    (h : Refines c' c) :
    cfgNumClasses c ≤ cfgNumClasses c' := by
  classical
  let f : ℕ → ℕ := fun y =>
    if hy : ∃ u : V, c' u = y then c (Classical.choose hy) else 0
  have hsub : (Finset.univ : Finset V).image c ⊆ ((Finset.univ : Finset V).image c').image f := by
    intro z hz
    rcases Finset.mem_image.1 hz with ⟨u, _, rfl⟩
    refine Finset.mem_image.2 ⟨c' u, Finset.mem_image_of_mem c' (Finset.mem_univ u), ?_⟩
    have hex : ∃ v : V, c' v = c' u := ⟨u, rfl⟩
    dsimp [f]
    simp only [hex, ↓reduceDIte]
    exact h _ u (Classical.choose_spec hex)
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma cfgRefines_symm_of_numClasses_eq {V : Type*} [Fintype V] {c' c : V → ℕ}
    (h : Refines c' c) (heq : cfgNumClasses c = cfgNumClasses c') :
    Refines c c' := by
  classical
  intro u v huv
  by_contra hne
  let S' := (Finset.univ : Finset V).image c'
  let S := (Finset.univ : Finset V).image c
  let f : ℕ → ℕ := fun y =>
    if hy : ∃ w : V, c' w = y then c (Classical.choose hy) else 0
  have hf_val : ∀ w : V, f (c' w) = c w := by
    intro w
    have hex : ∃ z : V, c' z = c' w := ⟨w, rfl⟩
    dsimp [f]
    simp only [hex, ↓reduceDIte]
    exact h _ w (Classical.choose_spec hex)
  have himg : S'.image f = S := by
    ext z
    simp only [S, S', Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, ⟨w, rfl⟩, rfl⟩
      exact ⟨w, (hf_val w).symm⟩
    · rintro ⟨w, rfl⟩
      exact ⟨c' w, ⟨w, rfl⟩, hf_val w⟩
  have hcard_eq : (S'.image f).card = S'.card := by
    rw [himg]
    exact heq
  have hinj := Finset.injOn_of_card_image_eq hcard_eq
  have hu_mem : c' u ∈ S' := Finset.mem_image_of_mem c' (Finset.mem_univ u)
  have hv_mem : c' v ∈ S' := Finset.mem_image_of_mem c' (Finset.mem_univ v)
  have hfeq : f (c' u) = f (c' v) := by rw [hf_val u, hf_val v, huv]
  exact hne (hinj hu_mem hv_mem hfeq)

private lemma isConfigStable_of_refines_cfgWlStepColor {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C] {cfg : EdgeConfig V C} {c : V → ℕ}
    (hrev : Refines c (cfgWlStepColor cfg c)) :
    IsConfigStable cfg c := by
  rw [isConfigStable_iff_fiber_card]
  intro u v huv e col
  exact ((cfgWlStepColor_eq_iff cfg c u v).1 (hrev u v huv)).2 e col

private lemma cfgWlStepColor_equiv_of_isConfigStable {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C] {cfg : EdgeConfig V C} {c : V → ℕ}
    (hSt : IsConfigStable cfg c) :
    Refines c (cfgWlStepColor cfg c) := by
  intro u v huv
  rw [cfgWlStepColor_eq_iff]
  refine ⟨huv, fun e col => ?_⟩
  exact (isConfigStable_iff_fiber_card cfg c).1 hSt u v huv e col

private lemma isConfigStable_of_equiv {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    {cfg : EdgeConfig V C} {c c' : V → ℕ}
    (h1 : Refines c c') (h2 : Refines c' c) (hSt : IsConfigStable cfg c) :
    IsConfigStable cfg c' := by
  intro u v huv e S hS
  exact hSt u v (h2 u v huv) e S (isVisible_of_refines h1 hS)

/-- `cfgWlColor cfg pins` is always configuration-stable across all constituent colors. -/
theorem cfgWlColor_stable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (pins : List V) :
    IsConfigStable cfg (cfgWlColor cfg pins) := by
  by_cases hempty : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.1 hempty
    intro u
    exact IsEmpty.elim this u
  · have hpos : 0 < Fintype.card V := Nat.pos_of_ne_zero hempty
    have hex : ∃ k < Fintype.card V,
        cfgNumClasses (cfgWlIterColor cfg pins k) =
          cfgNumClasses (cfgWlIterColor cfg pins (k + 1)) := by
      by_contra hno
      have hno' : ∀ k < Fintype.card V,
          cfgNumClasses (cfgWlIterColor cfg pins k) ≠
            cfgNumClasses (cfgWlIterColor cfg pins (k + 1)) :=
        fun k hk hEq => hno ⟨k, hk, hEq⟩
      have hgrow : ∀ k ≤ Fintype.card V,
          k + 1 ≤ cfgNumClasses (cfgWlIterColor cfg pins k) := by
        intro k hk
        induction k with
        | zero =>
          rcases Fintype.card_pos_iff.1 hpos with ⟨u₀⟩
          exact Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ u₀)⟩
        | succ m ih =>
          have hm_lt : m < Fintype.card V := Nat.lt_of_succ_le hk
          have hm_le := cfgNumClasses_le_of_refines (refines_cfgWlIterColor_succ cfg pins m)
          have hm_strict := lt_of_le_of_ne hm_le (hno' m hm_lt)
          exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (le_of_lt hm_lt)) hm_strict)
      have h1 := hgrow (Fintype.card V) le_rfl
      have h2 := cfgNumClasses_le_card (cfgWlIterColor cfg pins (Fintype.card V))
      omega
    rcases hex with ⟨k, hk, heq⟩
    have hrev : Refines (cfgWlIterColor cfg pins k) (cfgWlIterColor cfg pins (k + 1)) :=
      cfgRefines_symm_of_numClasses_eq (refines_cfgWlIterColor_succ cfg pins k) heq
    have hSt_k : IsConfigStable cfg (cfgWlIterColor cfg pins k) :=
      isConfigStable_of_refines_cfgWlStepColor
        (by simpa [cfgWlIterColor, Function.iterate_succ_apply'] using hrev)
    have hSt_all : ∀ m : ℕ, IsConfigStable cfg (cfgWlIterColor cfg pins (k + m)) := by
      intro m
      induction m with
      | zero => simpa using hSt_k
      | succ m ih =>
        have hstep : cfgWlIterColor cfg pins (k + (m + 1)) =
            cfgWlStepColor cfg (cfgWlIterColor cfg pins (k + m)) := by
          simp [cfgWlIterColor, ← Nat.add_assoc, Function.iterate_succ_apply']
        rw [hstep]
        exact isConfigStable_of_equiv
          (cfgWlStepColor_equiv_of_isConfigStable ih)
          (refines_cfgWlStepColor cfg _) ih
    have hk_eq : k + (Fintype.card V - k) = Fintype.card V := Nat.add_sub_of_le (le_of_lt hk)
    simpa [cfgWlColor, hk_eq] using hSt_all (Fintype.card V - k)

/-- Every individualized vertex in `pins` is a singleton in `cfgWlColor cfg pins`. -/
theorem cfgWlColor_isSingleton_of_mem {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) {pins : List V} {p : V} (hp : p ∈ pins) :
    IsSingleton (cfgWlColor cfg pins) p :=
  isSingleton_of_refines
    (refines_cfgWlIterColor_le cfg pins (Nat.zero_le (Fintype.card V)))
    (initColor_isSingleton_of_mem hp)

/-- `cfgWlColor cfg pins` is the coarsest configuration-stable coloring in which all vertices of
`pins` are singletons. -/
theorem cfgWlColor_minimal {V C α : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (pins : List V) {χ : V → α}
    (hSt : IsConfigStable cfg χ) (hPins : ∀ p ∈ pins, IsSingleton χ p) :
    Refines χ (cfgWlColor cfg pins) := by
  have href_init : Refines χ (initColor pins) := by
    intro u v huv
    by_cases hu : u ∈ pins
    · have hv : v = u := hPins u hu v huv.symm
      rw [hv]
    · have hv : v ∉ pins := fun hvp => hu ((hPins v hvp u huv) ▸ hvp)
      rw [(initColor_eq_zero_iff pins u).2 hu, (initColor_eq_zero_iff pins v).2 hv]
  have href_iter : ∀ k : ℕ, Refines χ (cfgWlIterColor cfg pins k) := by
    intro k
    induction k with
    | zero => exact href_init
    | succ m ih =>
      intro u v huv
      have hstep : cfgWlIterColor cfg pins (m + 1) =
          cfgWlStepColor cfg (cfgWlIterColor cfg pins m) := by
        simp [cfgWlIterColor, Function.iterate_succ_apply']
      rw [hstep, cfgWlStepColor_eq_iff]
      refine ⟨ih u v huv, fun e col => ?_⟩
      have h := hSt u v huv e (Finset.univ.filter (fun w => cfgWlIterColor cfg pins m w = col))
        (isVisible_of_refines ih (isVisible_fiber _ col))
      have hfilt : ∀ x : V,
          ((Finset.univ.filter (fun w => cfgWlIterColor cfg pins m w = col)).filter
              (fun w => cfg.color x w = e)) =
            Finset.univ.filter (fun w => cfg.color x w = e ∧ cfgWlIterColor cfg pins m w = col) := by
        intro x; ext w; simp [and_comm]
      rwa [hfilt u, hfilt v] at h
  exact href_iter (Fintype.card V)

/-- Appending more individualized vertices refines `cfgWlColor`. -/
theorem cfgWlColor_append_refines {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (pins more : List V) :
    Refines (cfgWlColor cfg (pins ++ more)) (cfgWlColor cfg pins) :=
  cfgWlColor_minimal cfg pins
    (cfgWlColor_stable cfg (pins ++ more))
    (fun _ hp => cfgWlColor_isSingleton_of_mem cfg (List.mem_append_left more hp))

/-- Bridge theorem from symmetric color-union graphs to arbitrary-rank configuration refinement:
`cfgWlColor cfg pins` always refines `wlColor (cfg.colorUnionGraph S ...) pins`. In particular,
any tuple `pins` that splits a symmetric color-union graph (such as the nondominant graph `G(𝔛)`)
also splits `cfg` under `cfgWlColor`. -/
theorem cfgWlColor_refines_wlColor_colorUnionGraph {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (S : Finset C)
    (hNoDiag : cfg.diagColor ∉ S)
    (hSymm : ∀ e ∈ S, cfg.transpose e ∈ S)
    [DecidableRel (cfg.colorUnionGraph S hNoDiag hSymm).Adj]
    (pins : List V) :
    Refines (cfgWlColor cfg pins) (wlColor (cfg.colorUnionGraph S hNoDiag hSymm) pins) := by
  exact wlColor_minimal (cfg.colorUnionGraph S hNoDiag hSymm) pins (cfgWlColor cfg pins)
    (isGraphStable_of_isConfigStable cfg S hNoDiag hSymm (cfgWlColor_stable cfg pins))
    (fun _ hp => cfgWlColor_isSingleton_of_mem cfg hp)

/-! ## Isomorphism Equivariance, Automorphism Bounds, and Configuration Canonical Forms -/

lemma cfgWlStepColor_iso {V W C : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [Fintype C] [LinearOrder C]
    {cfg₁ : EdgeConfig V C} {cfg₂ : EdgeConfig W C}
    (φ : ConfigIso cfg₁ cfg₂) (c₁ : V → ℕ) (c₂ : W → ℕ)
    (hc : ∀ u : V, c₂ (φ.toEquiv u) = c₁ u) :
    ∀ u : V, cfgWlStepColor cfg₂ c₂ (φ.toEquiv u) = cfgWlStepColor cfg₁ c₁ u := by
  have hsig : ∀ u : V, cfgWlSig cfg₂ c₂ (φ.toEquiv u) = cfgWlSig cfg₁ c₁ u := by
    intro u
    unfold cfgWlSig
    rw [hc u]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    congr 1
    have hbij : cfgOutFinset cfg₂ e (φ.toEquiv u) =
        (cfgOutFinset cfg₁ e u).map φ.toEquiv.toEmbedding := by
      ext w
      simp only [cfgOutFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_map_equiv]
      have hcol := φ.map_color' u (φ.toEquiv.symm w)
      simp at hcol
      rw [hcol]
    rw [hbij, Finset.map_val, Multiset.map_map]
    have hcomp : (c₂ ∘ ⇑φ.toEquiv.toEmbedding) = c₁ := funext hc
    rw [hcomp]
  have hpal : cfgWlPalette cfg₂ c₂ = cfgWlPalette cfg₁ c₁ := by
    unfold cfgWlPalette
    congr 1
    ext s
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨φ.toEquiv.symm w, ?_⟩
      have h := hsig (φ.toEquiv.symm w)
      simp at h
      exact h.symm
    · rintro ⟨u, rfl⟩
      exact ⟨φ.toEquiv u, hsig u⟩
  intro u
  unfold cfgWlStepColor
  rw [hpal, hsig u]

/-- Equivariance of `cfgWlColor` under color- and orientation-preserving configuration
isomorphisms. -/
theorem cfgWlColor_iso {V W C : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [Fintype C] [LinearOrder C]
    {cfg₁ : EdgeConfig V C} {cfg₂ : EdgeConfig W C}
    (φ : ConfigIso cfg₁ cfg₂) (pins : List V) (u : V) :
    cfgWlColor cfg₂ (pins.map φ.toEquiv) (φ.toEquiv u) = cfgWlColor cfg₁ pins u := by
  have hcard : Fintype.card W = Fintype.card V := Fintype.card_congr φ.toEquiv.symm
  have hiter : ∀ k : ℕ, ∀ v : V,
      cfgWlIterColor cfg₂ (pins.map φ.toEquiv) k (φ.toEquiv v) =
        cfgWlIterColor cfg₁ pins k v := by
    intro k
    induction k with
    | zero =>
      intro v
      exact initColor_iso φ.toEquiv pins v
    | succ m ih =>
      intro v
      simp only [cfgWlIterColor, Function.iterate_succ_apply']
      exact cfgWlStepColor_iso φ _ _ ih v
  unfold cfgWlColor
  rw [hcard]
  exact hiter (Fintype.card V) u

/-- Any configuration automorphism fixing every vertex of a discrete `cfgWlColor` tuple `pins` is
the identity. -/
theorem configAut_eq_refl_of_isDiscrete {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) {pins : List V} (hDisc : IsDiscrete (cfgWlColor cfg pins))
    (σ : ConfigAut cfg) (hfix : ∀ p ∈ pins, σ.toEquiv p = p) :
    σ.toEquiv = Equiv.refl V := by
  let φ : ConfigIso cfg cfg := {
    toEquiv := σ.toEquiv
    map_color' := σ.map_color'
  }
  have hmapAux : ∀ l : List V, (∀ q ∈ l, φ.toEquiv q = q) → l.map φ.toEquiv = l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a t ih =>
      have ha : φ.toEquiv a = a := hl a (List.mem_cons.2 (Or.inl rfl))
      have ht : t.map φ.toEquiv = t := ih (fun q hq => hl q (List.mem_cons.2 (Or.inr hq)))
      simp [ha, ht]
  have hmap : pins.map φ.toEquiv = pins := hmapAux pins hfix
  ext u
  have hcol := cfgWlColor_iso φ pins u
  rw [hmap] at hcol
  exact hDisc hcol

/-- Configuration automorphism bound from a discrete `cfgWlColor` tuple `pins`:
`Nat.card (ConfigAut cfg) ≤ |V|^|pins|`. -/
theorem card_configAut_le_pow_of_isDiscrete {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) {pins : List V} (hDisc : IsDiscrete (cfgWlColor cfg pins)) :
    Nat.card (ConfigAut cfg) ≤ (Fintype.card V) ^ pins.length := by
  let evalPins : ConfigAut cfg → (Fin pins.length → V) :=
    fun σ i => σ.toEquiv (pins.get i)
  have hinj : Function.Injective evalPins := by
    intro σ₁ σ₂ hEq
    have hEqEquiv : (σ₁.toEquiv.trans σ₂.toEquiv.symm) = Equiv.refl V := by
      let τ : ConfigAut cfg := {
        toEquiv := σ₁.toEquiv.trans σ₂.toEquiv.symm
        map_color' := fun u v => by
          have h2 := σ₂.map_color' (σ₂.toEquiv.symm (σ₁.toEquiv u))
            (σ₂.toEquiv.symm (σ₁.toEquiv v))
          change cfg.color (σ₂.toEquiv (σ₂.toEquiv.symm (σ₁.toEquiv u)))
            (σ₂.toEquiv (σ₂.toEquiv.symm (σ₁.toEquiv v))) = _ at h2
          simp at h2
          have h1 : cfg.color (σ₁.toEquiv u) (σ₁.toEquiv v) = cfg.color u v := σ₁.map_color' u v
          exact h2.symm.trans h1
      }
      have hfix : ∀ p ∈ pins, τ.toEquiv p = p := by
        intro p hp
        rcases List.mem_iff_get.1 hp with ⟨i, rfl⟩
        have hi : σ₁.toEquiv (pins.get i) = σ₂.toEquiv (pins.get i) := congrFun hEq i
        change σ₂.toEquiv.symm (σ₁.toEquiv (pins.get i)) = pins.get i
        rw [hi, σ₂.toEquiv.symm_apply_apply]
      exact configAut_eq_refl_of_isDiscrete cfg hDisc τ hfix
    have hSame : σ₁.toEquiv = σ₂.toEquiv := by
      ext u
      have h := Equiv.congr_fun hEqEquiv u
      change σ₂.toEquiv.symm (σ₁.toEquiv u) = u at h
      have := congrArg σ₂.toEquiv h
      simpa using this
    cases σ₁
    cases σ₂
    congr
  have : Finite (ConfigAut cfg) :=
    Finite.of_injective (fun σ : ConfigAut cfg => σ.toEquiv) (fun a b h => by
      cases a; cases b; congr)
  calc
    Nat.card (ConfigAut cfg) ≤ Nat.card (Fin pins.length → V) :=
      Nat.card_le_card_of_injective evalPins hinj
    _ = (Fintype.card V) ^ pins.length := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

/-- Canonical natural-number index of constituent color `e : C` in `Finset.univ.sort (· ≤ ·)`. -/
def cfgColorIdx {C : Type*} [Fintype C] [LinearOrder C] (e : C) : ℕ :=
  ((Finset.univ : Finset C).sort (· ≤ ·)).idxOf e

lemma cfgColorIdx_injective {C : Type*} [Fintype C] [LinearOrder C] :
    Function.Injective (cfgColorIdx : C → ℕ) := by
  intro e₁ e₂ hEq
  have h1 : e₁ ∈ (Finset.univ : Finset C).sort (· ≤ ·) :=
    (Finset.mem_sort (· ≤ ·)).2 (Finset.mem_univ e₁)
  have h2 : e₂ ∈ (Finset.univ : Finset C).sort (· ≤ ·) :=
    (Finset.mem_sort (· ≤ ·)).2 (Finset.mem_univ e₂)
  exact (idxOf_eq_idxOf_of_mem h1 h2).1 hEq

/-- Canonical encoded vertex-and-ordered-pair-color trace of `(cfg, pins)`, recording the exact
constituent color `cfg.color p.1 p.2 : C` of every ordered vertex pair `(p.1, p.2)`. -/
def cfgTraceSet {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (pins : List V) : Finset (List ℕ) :=
  ((Finset.univ : Finset V).image (fun u => [0, cfgWlColor cfg pins u])) ∪
    ((Finset.univ ×ˢ Finset.univ).image
      (fun p : V × V =>
        [1, cfgWlColor cfg pins p.1, cfgWlColor cfg pins p.2, cfgColorIdx (cfg.color p.1 p.2)]))

/-- Sorted canonical trace list associated to `(cfg, pins)`. -/
def cfgTraceOfPins {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (pins : List V) : List (List ℕ) :=
  (cfgTraceSet cfg pins).sort (· ≤ ·)

/-- All canonical traces produced by discrete `s`-tuples on `cfg` under `cfgWlColor`. -/
noncomputable def cfgDiscreteTraces {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (s : ℕ) : Finset (List (List ℕ)) := by
  classical
  exact ((Finset.univ : Finset (Fin s → V)).filter
    (fun f => IsDiscrete (cfgWlColor cfg (List.ofFn f)))).image
    (fun f => cfgTraceOfPins cfg (List.ofFn f))

/-- Lexicographically minimal color-and-orientation-preserving combinatorial canonical form of an
arbitrary-rank configuration `cfg : EdgeConfig V C` at individualization budget `s`. -/
noncomputable def cfgCanonicalForm {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (s : ℕ) : Option (List (List ℕ)) :=
  if h : (cfgDiscreteTraces cfg s).Nonempty then some ((cfgDiscreteTraces cfg s).min' h) else none

lemma cfgTraceOfPins_iso {V W C : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [Fintype C] [LinearOrder C]
    {cfg₁ : EdgeConfig V C} {cfg₂ : EdgeConfig W C}
    (φ : ConfigIso cfg₁ cfg₂) (pins : List V) :
    cfgTraceOfPins cfg₂ (pins.map φ.toEquiv) = cfgTraceOfPins cfg₁ pins := by
  unfold cfgTraceOfPins
  congr 1
  ext l
  simp only [cfgTraceSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_product]
  constructor
  · rintro (⟨w, rfl⟩ | ⟨⟨w₁, w₂⟩, rfl⟩)
    · left
      refine ⟨φ.toEquiv.symm w, ?_⟩
      have h := cfgWlColor_iso φ pins (φ.toEquiv.symm w)
      simp at h
      rw [h]
    · right
      refine ⟨(φ.toEquiv.symm w₁, φ.toEquiv.symm w₂), ?_⟩
      have h1 := cfgWlColor_iso φ pins (φ.toEquiv.symm w₁)
      have h2 := cfgWlColor_iso φ pins (φ.toEquiv.symm w₂)
      have hc := φ.map_color' (φ.toEquiv.symm w₁) (φ.toEquiv.symm w₂)
      simp at h1 h2 hc
      rw [h1, h2, hc]
  · rintro (⟨u, rfl⟩ | ⟨⟨u₁, u₂⟩, rfl⟩)
    · left
      exact ⟨φ.toEquiv u, by rw [cfgWlColor_iso φ pins u]⟩
    · right
      refine ⟨(φ.toEquiv u₁, φ.toEquiv u₂), ?_⟩
      dsimp
      rw [cfgWlColor_iso φ pins u₁, cfgWlColor_iso φ pins u₂]
      exact congrArg (fun x => [1, cfgWlColor cfg₁ pins u₁, cfgWlColor cfg₁ pins u₂, cfgColorIdx x]) (φ.map_color' u₁ u₂)

lemma configIso_of_cfgTraceOfPins_eq {V W C : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [Fintype C] [LinearOrder C]
    {cfg₁ : EdgeConfig V C} {cfg₂ : EdgeConfig W C}
    {pins : List V} {qins : List W}
    (hD₁ : IsDiscrete (cfgWlColor cfg₁ pins)) (hD₂ : IsDiscrete (cfgWlColor cfg₂ qins))
    (hEq : cfgTraceOfPins cfg₁ pins = cfgTraceOfPins cfg₂ qins) :
    Nonempty (ConfigIso cfg₁ cfg₂) := by
  have hSetEq : cfgTraceSet cfg₁ pins = cfgTraceSet cfg₂ qins := by
    ext l
    rw [← Finset.mem_sort (r := (· ≤ ·)), ← Finset.mem_sort (r := (· ≤ ·))]
    change l ∈ cfgTraceOfPins cfg₁ pins ↔ l ∈ cfgTraceOfPins cfg₂ qins
    rw [hEq]
  have hColors : (Finset.univ : Finset V).image (cfgWlColor cfg₁ pins) =
      (Finset.univ : Finset W).image (cfgWlColor cfg₂ qins) := by
    ext c
    have hmem₁ : [0, c] ∈ cfgTraceSet cfg₁ pins ↔
        c ∈ (Finset.univ : Finset V).image (cfgWlColor cfg₁ pins) := by
      simp [cfgTraceSet]
    have hmem₂ : [0, c] ∈ cfgTraceSet cfg₂ qins ↔
        c ∈ (Finset.univ : Finset W).image (cfgWlColor cfg₂ qins) := by
      simp [cfgTraceSet]
    rw [← hmem₁, hSetEq, hmem₂]
  have hexW : ∀ u : V, ∃ w : W, cfgWlColor cfg₂ qins w = cfgWlColor cfg₁ pins u := by
    intro u
    have hc : cfgWlColor cfg₁ pins u ∈ (Finset.univ : Finset W).image (cfgWlColor cfg₂ qins) := by
      rw [← hColors]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
    rcases Finset.mem_image.1 hc with ⟨w, _, hw⟩
    exact ⟨w, hw⟩
  have hexV : ∀ w : W, ∃ u : V, cfgWlColor cfg₁ pins u = cfgWlColor cfg₂ qins w := by
    intro w
    have hc : cfgWlColor cfg₂ qins w ∈ (Finset.univ : Finset V).image (cfgWlColor cfg₁ pins) := by
      rw [hColors]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ w)
    rcases Finset.mem_image.1 hc with ⟨u, _, hu⟩
    exact ⟨u, hu⟩
  let toFun : V → W := fun u => Classical.choose (hexW u)
  let invFun : W → V := fun w => Classical.choose (hexV w)
  have hto : ∀ u : V, cfgWlColor cfg₂ qins (toFun u) = cfgWlColor cfg₁ pins u :=
    fun u => Classical.choose_spec (hexW u)
  have hinv : ∀ w : W, cfgWlColor cfg₁ pins (invFun w) = cfgWlColor cfg₂ qins w :=
    fun w => Classical.choose_spec (hexV w)
  refine ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := fun u => hD₁ ((hinv (toFun u)).trans (hto u))
    right_inv := fun w => hD₂ ((hto (invFun w)).trans (hinv w))
    map_color' := fun u₁ u₂ => ?_
  }⟩
  have hentry :
      [1, cfgWlColor cfg₁ pins u₁, cfgWlColor cfg₁ pins u₂, cfgColorIdx (cfg₁.color u₁ u₂)] ∈
        cfgTraceSet cfg₂ qins := by
    rw [← hSetEq]
    simp only [cfgTraceSet, Finset.mem_union, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, and_self, true_and]
    exact Or.inr ⟨(u₁, u₂), rfl⟩
  simp only [cfgTraceSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_product, and_self] at hentry
  rcases hentry with ⟨w, hw⟩ | ⟨⟨w₁, w₂⟩, hw⟩
  · cases hw
  · injection hw with _ htail
    injection htail with hc1 htail2
    injection htail2 with hc2 hcIdx
    injection hcIdx with hcIdxVal _
    have hw₁ : w₁ = toFun u₁ := hD₂ (hc1.trans (hto u₁).symm)
    have hw₂ : w₂ = toFun u₂ := hD₂ (hc2.trans (hto u₂).symm)
    subst hw₁; subst hw₂
    exact cfgColorIdx_injective hcIdxVal

lemma cfgDiscreteTraces_nonempty_of_pins {V C : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) {pins : List V} {s : ℕ}
    (hlen : pins.length ≤ s) (hDisc : IsDiscrete (cfgWlColor cfg pins)) :
    (cfgDiscreteTraces cfg s).Nonempty := by
  classical
  let v₀ : V := Classical.arbitrary V
  let padded : List V := pins ++ List.replicate (s - pins.length) v₀
  have hplen : padded.length = s := by simp [padded, hlen]
  let f : Fin s → V := fun i => padded[i.1]'(by rw [hplen]; exact i.2)
  have hofFn : List.ofFn f = padded := by
    apply List.ext_getElem
    · simp [hplen]
    · intro i _ _
      simp [f]
  have hDiscPad : IsDiscrete (cfgWlColor cfg (List.ofFn f)) := by
    rw [hofFn]
    exact isDiscrete_of_refines (cfgWlColor_append_refines cfg pins _) hDisc
  unfold cfgDiscreteTraces
  refine ⟨cfgTraceOfPins cfg (List.ofFn f), Finset.mem_image.2 ⟨f, ?_, rfl⟩⟩
  simp [hDiscPad]

/-- Soundness and completeness of `cfgCanonicalForm · s` for color- and orientation-preserving
isomorphisms (`ConfigIso`) on arbitrary-rank edge-colored configurations whenever `cfg₁` admits a
discrete `cfgWlColor` tuple of length at most `s`. -/
theorem nonempty_configIso_iff_cfgCanonicalForm_eq {V W C : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [Nonempty V]
    [Fintype C] [LinearOrder C]
    (cfg₁ : EdgeConfig V C) (cfg₂ : EdgeConfig W C)
    {pins : List V} {s : ℕ} (hlen : pins.length ≤ s)
    (hDisc : IsDiscrete (cfgWlColor cfg₁ pins)) :
    Nonempty (ConfigIso cfg₁ cfg₂) ↔ cfgCanonicalForm cfg₁ s = cfgCanonicalForm cfg₂ s := by
  classical
  have hne₁ : (cfgDiscreteTraces cfg₁ s).Nonempty :=
    cfgDiscreteTraces_nonempty_of_pins cfg₁ hlen hDisc
  constructor
  · rintro ⟨φ⟩
    have hEqTraces : cfgDiscreteTraces cfg₁ s = cfgDiscreteTraces cfg₂ s := by
      unfold cfgDiscreteTraces
      ext t
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨f, hdf, rfl⟩
        refine ⟨φ.toEquiv ∘ f, ?_, ?_⟩
        · intro w₁ w₂ hw
          have h1 := cfgWlColor_iso φ (List.ofFn f) (φ.toEquiv.symm w₁)
          have h2 := cfgWlColor_iso φ (List.ofFn f) (φ.toEquiv.symm w₂)
          have hmap : (List.ofFn f).map φ.toEquiv = List.ofFn (φ.toEquiv ∘ f) := by simp
          rw [hmap] at h1 h2
          simp at h1 h2
          have hvw : φ.toEquiv.symm w₁ = φ.toEquiv.symm w₂ :=
            hdf (h1.symm.trans (hw.trans h2))
          simpa using congrArg φ.toEquiv hvw
        · have hmap : (List.ofFn f).map φ.toEquiv = List.ofFn (φ.toEquiv ∘ f) := by simp
          rw [← hmap, cfgTraceOfPins_iso φ (List.ofFn f)]
      · rintro ⟨g, hdg, rfl⟩
        refine ⟨φ.symm.toEquiv ∘ g, ?_, ?_⟩
        · intro u₁ u₂ hu
          have h1 := cfgWlColor_iso φ.symm (List.ofFn g) (φ.toEquiv u₁)
          have h2 := cfgWlColor_iso φ.symm (List.ofFn g) (φ.toEquiv u₂)
          have hmap : (List.ofFn g).map φ.symm.toEquiv = List.ofFn (φ.symm.toEquiv ∘ g) := by simp
          rw [hmap] at h1 h2
          have hsymm_apply : ∀ u : V, φ.symm.toEquiv (φ.toEquiv u) = u :=
            fun u => φ.toEquiv.symm_apply_apply u
          rw [hsymm_apply u₁] at h1
          rw [hsymm_apply u₂] at h2
          have hvw : φ.toEquiv u₁ = φ.toEquiv u₂ := hdg (h1.symm.trans (hu.trans h2))
          exact φ.toEquiv.injective hvw
        · have hmap : (List.ofFn g).map φ.symm.toEquiv = List.ofFn (φ.symm.toEquiv ∘ g) := by simp
          rw [← hmap, cfgTraceOfPins_iso φ.symm (List.ofFn g)]
    unfold cfgCanonicalForm
    have hne₂ : (cfgDiscreteTraces cfg₂ s).Nonempty := hEqTraces ▸ hne₁
    simp [hne₂, hEqTraces]
  · intro hCanon
    unfold cfgCanonicalForm at hCanon
    simp only [hne₁, ↓reduceDIte] at hCanon
    by_cases hne₂ : (cfgDiscreteTraces cfg₂ s).Nonempty
    · simp only [hne₂, ↓reduceDIte] at hCanon
      have hminEq : (cfgDiscreteTraces cfg₁ s).min' hne₁ = (cfgDiscreteTraces cfg₂ s).min' hne₂ :=
        Option.some.inj hCanon
      have hmem₁ : (cfgDiscreteTraces cfg₁ s).min' hne₁ ∈ cfgDiscreteTraces cfg₁ s :=
        Finset.min'_mem _ hne₁
      have hmem₂ : (cfgDiscreteTraces cfg₂ s).min' hne₂ ∈ cfgDiscreteTraces cfg₂ s :=
        Finset.min'_mem _ hne₂
      unfold cfgDiscreteTraces at hmem₁ hmem₂
      rcases Finset.mem_image.1 hmem₁ with ⟨f, hf, htf⟩
      rcases Finset.mem_image.1 hmem₂ with ⟨g, hg, htg⟩
      have hdf : IsDiscrete (cfgWlColor cfg₁ (List.ofFn f)) := (Finset.mem_filter.1 hf).2
      have hdg : IsDiscrete (cfgWlColor cfg₂ (List.ofFn g)) := (Finset.mem_filter.1 hg).2
      exact configIso_of_cfgTraceOfPins_eq hdf hdg (htf.trans (hminEq.trans htg.symm))
    · simp only [hne₂, ↓reduceDIte] at hCanon
      cases hCanon

end TruthMines.CliqueGeometrySplitting
