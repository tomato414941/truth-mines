-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Arith.Artin.AnalyticDedekind
public import TruthMines.Core.NumberTheory.Arith.Place.RelativeLemmas

/-! # Grouping true Dedekind Euler factors by their rational prime -/

@[expose] public noncomputable section
set_option autoImplicit false

open NumberField Set
open scoped Classical
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory

namespace TruthMines.Results.GL4BeyondEndoscopy

/-- Group the actual Dedekind product by the actual finite-prime
comap fibers. -/
theorem dedekindZeta_groupedRational4 (L : Type) [Field L] [NumberField L]
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : FinPlace ℚ =>
      ∏' w : (FinPlace.comap (algebraMap ℚ L)) ⁻¹' ({v} : Set (FinPlace ℚ)),
        (1-Artin.Dedekind.weight L s w.val.asIdeal)⁻¹) (dedekindZeta L s) :=
  HasProd.tprod_fiberwise (Artin.Dedekind.euler (K := L) hs)
    (FinPlace.comap (algebraMap ℚ L))

end TruthMines.Results.GL4BeyondEndoscopy
