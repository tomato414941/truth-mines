/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteVolumeWilsonMeasure
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.Haar
public import TruthMines.Core.MeasureTheory.GaugeTheory.InfiniteWilsonLoop
public import TruthMines.Core.MeasureTheory.GaugeTheory.FutureObservables
public import TruthMines.Core.MeasureTheory.GaugeTheory.SpacetimeTranslation
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! A finite-local-cutoff obstruction on the actual infinite four-dimensional
SU(2) lattice. The reflection requirement concerns gauge-invariant observables
supported on the positive half-space of the designated block boundary planes,
not the full microscopic reflection hierarchy. -/

@[expose] public section

namespace TruthMines.Results.YangMillsLocalBootstrapObstruction

open MeasureTheory Filter Set Finset
open scoped Topology
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel

noncomputable section

abbrev Config := LinkField (SUN 2)

/-- Actual unit-size Wilson plaquette in the infinite lattice, normalized
in the fundamental representation. -/
def plaquette (x : SiteZ4) (i j : Fin 4) (U : Config) : ℝ :=
  halfTrace (rectangleHolonomyZ4 U x i j 1 1)

/-- Periods of the sparse marked links. The one even axis is the
direction of the marked spatial links; the other axes have odd periods. -/
def period (R : ℕ) (j : Fin 4) : ℕ :=
  if j = 1 then 2 * (R+5) else 2 * (R+5)+1

/-- A physical site of the central marked link in the block at the origin. -/
def markBase (R : ℕ) : SiteZ4 :=
  fun j => if j = 1 then (period R j : ℤ)/2-1 else ((period R j : ℤ)-1)/2

/-- Common physical side length, divisible by twice each of the four
periods, with genuine growth in every direction. -/
def torusSide (R n : ℕ) : ℕ := 2 * (2*(R+5)) * (2*(R+5)+1) * (n+1)

abbrev TorusSize (R n : ℕ) : Fin 4 → ℕ := fun _ => torusSide R n

instance torusSizeNeZero (R n : ℕ) (j : Fin 4) : NeZero (TorusSize R n j) :=
  ⟨Nat.ne_of_gt (by unfold TorusSize torusSide; positivity)⟩

/-- Periodic extension of the native finite-torus gauge configuration,
with exactly the ordinary integer-to-ZMod reduction of every endpoint. -/
def periodicExtension (R n : ℕ) (U : GaugeConfig 2 (TorusSize R n)) : Config :=
  fun e => U ((fun j => (e.1 j : ZMod (TorusSize R n j))), e.2)

/-- The actual finite Wilson Gibbs probability law, pushed to the infinite
configuration space by periodic extension. -/
def periodicWilsonLaw (R n : ℕ) (β : ℝ) : ProbabilityMeasure Config :=
  ProbabilityMeasure.map
    (⟨wilsonMeasure 2 (TorusSize R n) β, inferInstance⟩ :
      ProbabilityMeasure (GaugeConfig 2 (TorusSize R n)))
    (periodicExtension R n)

/-- Reflection of links in the physical plane x_j=k-1/2. The links parallel
to axis j have their orientation reversed and base point shifted by one. -/
def blockReflection (j : Fin 4) (k : ℤ) (U : Config) : Config :=
  fun e =>
    let x := Function.update e.1 j
      (2*k-1-e.1 j-(if e.2=j then 1 else 0))
    if e.2=j then (U (x,e.2))⁻¹ else U (x,e.2)

/-- The physical, gauge-invariant Osterwalder–Seiler reflection tests,
supported on the positive half-space of this link plane. -/
def PhysicalReflectionPositiveAt (ν : ProbabilityMeasure Config) (j : Fin 4)
    (k : ℤ) : Prop :=
  ∀ F : C(Config,ℂ), GaugeInvariant F →
    DependsOn F {e : LinkZ4 | k ≤ e.1 j} →
    let Q := ∫ U, star (F (blockReflection j k U)) * F U ∂ν.toMeasure
    Q.im = 0 ∧ 0 ≤ Q.re

/-- The actual local tests, including not only individual trace words but
all continuous functions supported in a common finite box of width R. -/
def SameLocalData (R : ℕ) (μ ν : ProbabilityMeasure Config) : Prop :=
  ∀ (S : Finset LinkZ4) (x : SiteZ4),
    (∀ e ∈ S, ∀ j, x j ≤ e.1 j ∧ e.1 j ≤ x j+(R:ℤ)) →
    ∀ F : C(Config,ℂ), DependsOn F S →
      ∫ U, F U ∂μ.toMeasure = ∫ U, F U ∂ν.toMeasure

/-- The genuine six incident plaquette traces around a spatial link,
using opposite-side base sites for the other three axes. -/
def incidentTrace (x : SiteZ4) (U : Config) : ℝ :=
  ∑ j ∈ (Finset.univ.erase (1 : Fin 4)),
    (plaquette x 1 j U + plaquette (Function.update x j (x j-1)) 1 j U)

/-- The true conditional one-link Wilson Gibbs mean of the positive-side
spatial plaquette, with all remaining infinite-lattice links held fixed.
The six incident traces are exactly its Wilson conditional action. -/
def conditionalMean (β : ℝ) (x : SiteZ4) (U : Config) : ℝ :=
  (∫ g : SUN 2, Real.exp (β * incidentTrace x (Function.update U (x,1) g)) *
    plaquette x 1 2 (Function.update U (x,1) g) ∂sunHaar 2) /
  (∫ g : SUN 2, Real.exp (β * incidentTrace x (Function.update U (x,1) g)) ∂sunHaar 2)

/-- The Wilson-reference conditional residual of the local plaquette. It
is centered under the reference Wilson conditionals, not under the
perturbed law. -/
def innovation (β : ℝ) (x : SiteZ4) (U : Config) : ℝ :=
  plaquette x 1 2 U - conditionalMean β x U

def connected (ν : ProbabilityMeasure Config) (F G : Config → ℝ) : ℝ :=
  (∫ U, F U * G U ∂ν.toMeasure) -
    (∫ U, F U ∂ν.toMeasure) * (∫ U, G U ∂ν.toMeasure)

/-- Gauge invariance of the probability law, not only of its tested observables. -/
def GaugeInvariantLaw (ν : ProbabilityMeasure Config) : Prop :=
  ∀ g : SiteZ4 → SUN 2, ν.toMeasure.map (gaugeTransformZ4 g)=ν.toMeasure

/-- Clustering of every pair of continuous observables under temporal
translations by multiples of the indicated physical block period. -/
def TimeClustering (ν : ProbabilityMeasure Config) (p : ℕ) : Prop :=
  ∀ F G : C(Config,ℝ),
    Tendsto (fun m : ℕ => connected ν F (fun U => G (translate ((m:ℤ)*p) U)))
      atTop (𝓝 0)

/-- At every finite radius and every physical Wilson coupling there is an
actual infinite SU(2) probability countermodel. It shares all local data
with a genuine Wilson torus cluster limit, is RP at every designated
block boundary, and cannot have a positive exponential plaquette
clustering rate. Its local innovation even has two-sided algebraic
decay. No upper decay bound for the raw plaquette is asserted. -/
def Claim.main : Prop :=
  ∀ (R : ℕ) (β : ℝ), 0 ≤ β →
    ∃ μ ν : ProbabilityMeasure Config,
      MapClusterPt μ atTop (fun n => periodicWilsonLaw R n β) ∧
      GaugeInvariantLaw μ ∧ GaugeInvariantLaw ν ∧
      SameLocalData R μ ν ∧
      (∀ (j : Fin 4) (k : ℤ),
        ν.toMeasure.map (blockReflection j ((period R j : ℤ)*k))=ν.toMeasure ∧
        PhysicalReflectionPositiveAt ν j ((period R j : ℤ)*k)) ∧
      (TimeClustering μ (period R 0) → TimeClustering ν (period R 0)) ∧
      (18*Real.tanh β<1 → TimeClustering ν (period R 0) ∧
        ∃ C : ℝ, ∀ m : ℕ, 1≤m →
          connected ν (plaquette (markBase R) 1 2)
            (plaquette (timeSite ((m:ℤ)*period R 0) (markBase R)) 1 2) ≤
              C/(((m:ℝ)+1)*((m:ℝ)+2))) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ m : ℕ, 1 ≤ m →
          let x := markBase R
          let y := timeSite ((m:ℤ)*period R 0) x
          let d : ℝ := ((m:ℝ)+1)*((m:ℝ)+2)
          c/d ≤ connected ν (plaquette x 1 2) (plaquette y 1 2) ∧
          c/d ≤ connected ν (innovation β x) (innovation β y) ∧
          connected ν (innovation β x) (innovation β y) ≤ C/d ∧
          connected ν (plaquette x 1 2) (plaquette y 1 2) -
            connected μ (plaquette x 1 2) (plaquette y 1 2) =
              connected ν (innovation β x) (innovation β y)

end

end TruthMines.Results.YangMillsLocalBootstrapObstruction
