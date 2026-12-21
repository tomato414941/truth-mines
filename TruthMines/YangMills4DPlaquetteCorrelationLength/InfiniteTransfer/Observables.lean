module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.Geometry
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Gauge-invariant positive-time Wilson observables

Every finite temporal window is allowed, without fixing a family of channels or a spatial
box. Forward time translation preserves this space on ℤ⁴. It need not do so on a torus.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open MeasureTheory
variable {N : ℕ}

/-- Dependence on the links with base time between `a` and `b`, endpoints included. -/
def DependsOnWindow (a b : ℤ) (F : InfiniteGaugeConfig N → ℂ) : Prop :=
  ∀ u v, (∀ e : LinkZ4, a ≤ e.1 0 → e.1 0 ≤ b → u e = v e) → F u = F v

/-- Pointwise gauge invariance under arbitrary infinite-lattice site gauge transformations. -/
def GaugeInvariant (F : InfiniteGaugeConfig N → ℂ) : Prop :=
  ∀ g u, F (gauge g u) = F u

theorem DependsOnWindow.enlarge {a b a' b' : ℤ} {F : InfiniteGaugeConfig N → ℂ}
    (h : DependsOnWindow a b F) (ha : a' ≤ a) (hb : b ≤ b') : DependsOnWindow a' b' F :=
  fun u v huv => h u v fun e he he' => huv e (ha.trans he) (he'.trans hb)

theorem DependsOnWindow.translate {a b : ℤ} {F : InfiniteGaugeConfig N → ℂ}
    (h : DependsOnWindow a b F) (j : ℤ) :
    DependsOnWindow (a+j) (b+j) (fun ω => F (translate j ω)) := by
  intro u v huv
  apply h
  intro e he he'
  change u (timeSite j e.1, e.2) = v (timeSite j e.1, e.2)
  apply huv
  · change a+j ≤ timeSite j e.1 0
    simp [timeSite, he]
  · change timeSite j e.1 0 ≤ b+j
    simp [timeSite, he']

theorem timeSite_shiftSiteZ4 (j : ℤ) (x : SiteZ4) (i : Fin 4) :
    timeSite j (shiftSiteZ4 x i) = shiftSiteZ4 (timeSite j x) i := by
  ext k
  by_cases hi : i = 0
  · subst i
    by_cases hk : k = 0
    · subst k; simp [timeSite, shiftSiteZ4]; ring
    · simp [timeSite, shiftSiteZ4, Function.update_of_ne hk]
  · by_cases hk : k = 0
    · subst k; simp [timeSite, shiftSiteZ4, Function.update_of_ne (Ne.symm hi)]
    · by_cases hki : k = i
      · subst k; simp [timeSite, shiftSiteZ4, Function.update_of_ne hi]
      · simp [timeSite, shiftSiteZ4, Function.update_of_ne hk, Function.update_of_ne hki]

theorem translate_gauge (j : ℤ) (g : SiteZ4 → SUN N) (u : InfiniteGaugeConfig N) :
    translate j (gauge g u) = gauge (g ∘ timeSite j) (translate j u) := by
  funext e
  simp [gauge, translate, timeSite_shiftSiteZ4]

/-- The actual algebraic state domain: continuous gauge-invariant observables of any
bounded positive temporal window, using ordinary continuous-function addition and scaling. -/
def futureObservables (N : ℕ) : Submodule ℂ C(InfiniteGaugeConfig N, ℂ) where
  carrier := {F | GaugeInvariant F ∧ ∃ b : ℕ, DependsOnWindow 0 b F}
  zero_mem' := ⟨fun _ _ => rfl, 0, fun _ _ _ => rfl⟩
  add_mem' := by
    intro F G hF hG
    obtain ⟨f, hf⟩ := hF.2
    obtain ⟨g, hg⟩ := hG.2
    refine ⟨fun a u => congrArg₂ (·+·) (hF.1 a u) (hG.1 a u), max f g, ?_⟩
    have h1 := hf.enlarge (le_refl (0:ℤ)) (show (f:ℤ) ≤ (max f g:ℕ) by exact_mod_cast le_max_left f g)
    have h2 := hg.enlarge (le_refl (0:ℤ)) (show (g:ℤ) ≤ (max f g:ℕ) by exact_mod_cast le_max_right f g)
    exact fun u v huv => congrArg₂ (·+·) (h1 u v huv) (h2 u v huv)
  smul_mem' := by
    intro c F hF
    obtain ⟨b, hb⟩ := hF.2
    exact ⟨fun g u => congrArg (c • ·) (hF.1 g u),
      b, fun u v huv => congrArg (c • ·) (hb u v huv)⟩

/-- Translation by any nonnegative number of lattice steps, with no wrap-around. -/
def forwardObservable (n : ℕ) (F : futureObservables N) : futureObservables N := by
  refine ⟨F.val.comp ⟨translate n, continuous_translate n⟩, ?_, ?_⟩
  · intro g u
    change F.val (translate n (gauge g u)) = F.val (translate n u)
    rw [translate_gauge, F.property.1]
  · obtain ⟨b, hb⟩ := F.property.2
    refine ⟨b+n, ?_⟩
    exact (hb.translate n).enlarge (by omega) (by exact_mod_cast (le_refl (b+n)))

theorem forwardObservable_apply (n : ℕ) (F : futureObservables N) (u : InfiniteGaugeConfig N) :
    (forwardObservable n F).val u = F.val (translate n u) := rfl

/-- Positive-sector states include the constant observable, independently of the law. -/
def vacuumObservable (N : ℕ) : futureObservables N :=
  ⟨1, fun _ _ => rfl, 0, fun _ _ _ => rfl⟩

/-- Integer representatives in a positive time window do not wrap around a larger torus. -/
theorem period_time_val {l : ℕ} [NeZero l] {t : ℤ} (ht : 0 ≤ t) (hl : t < l) :
    ((t : ZMod l).val : ℤ) = t := by
  rw [ZMod.val_intCast, Int.emod_eq_of_lt ht hl]

/-- Pullback of an infinite-time-window observable to a sufficiently large even torus
has exactly the existing site-reflection support hypothesis. -/
theorem site_support_lift {L : Fin 4 → ℕ} [∀ i, NeZero (L i)] {M b : ℕ}
    (heven : L 0 = 2*M) (hbM : b < M) {F : InfiniteGaugeConfig N → ℂ}
    (hF : DependsOnWindow 0 b F) (u v : GaugeConfig N L)
    (h : ∀ e : Link4D L, IsClosedPosHalfLink M e → u e = v e) :
    F (periodicLiftConfig u) = F (periodicLiftConfig v) := by
  apply hF
  intro e h0 hb
  apply h
  have hval := period_time_val (l := L 0) h0 (by omega : e.1 0 < (L 0 : ℤ))
  change (if e.2 = 0 then ((e.1 0 : ZMod (L 0)).val < M)
    else ((e.1 0 : ZMod (L 0)).val ≤ M))
  split <;> omega

/-- If the positive window starts at time one, its restriction satisfies the actual
finite link-reflection support hypothesis (including the temporal boundary convention). -/
theorem link_support_lift {L : Fin 4 → ℕ} [∀ i, NeZero (L i)] {M b : ℕ}
    (heven : L 0 = 2*M) (hbM : b < M) {F : InfiniteGaugeConfig N → ℂ}
    (hF : DependsOnWindow 1 b F) (u v : GaugeConfig N L)
    (h : ∀ e : Link4D L, IsLinkPosHalf M e → u e = v e) :
    F (periodicLiftConfig u) = F (periodicLiftConfig v) := by
  apply hF
  intro e h0 hb
  apply h
  have hval := period_time_val (l := L 0) (by omega : 0 ≤ e.1 0) (by omega : e.1 0 < (L 0 : ℤ))
  let v := (e.1 0 : ZMod (L 0)).val
  change (if e.2 = 0 then (1 ≤ v ∧ v < M) else (1 ≤ v ∧ v ≤ M))
  change (v : ℤ) = e.1 0 at hval
  split <;> constructor <;> omega

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
