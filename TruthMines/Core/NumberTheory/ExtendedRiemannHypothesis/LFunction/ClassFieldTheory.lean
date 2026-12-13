-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
module

public import TruthMines.Core.NumberTheory.Transcendence.Arith.CFT.Spec
import TruthMines.Core.NumberTheory.Transcendence.Arith.Thesis.LTheory
import TruthMines.Core.NumberTheory.Transcendence.Arith.CFT.Reciprocity
import TruthMines.Core.NumberTheory.Transcendence.Arith.CFT.Existence
import TruthMines.Core.NumberTheory.Transcendence.Arith.CFT.Lower
import TruthMines.Core.NumberTheory.Transcendence.Arith.Cyclo.Auxiliary
import TruthMines.Core.NumberTheory.Transcendence.Arith.Prime.Chebotarev

/-!
# Class field theory input

We use the Hecke/Galois character correspondence for subfields of
ℂ, including compatibility at finite primes. We combine the existence
and reciprocity theorems with the bounds on norm indices.
-/

open TruthMines.Core.NumberTheory.Transcendence.Arith
open TruthMines.Core.NumberTheory.Transcendence.Arith.CFT

/-- Reciprocity and existence for Hecke and Galois characters. -/
public theorem TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory : CFT.Full := by
  have : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have := CycloAux.assemblyStep
  have := Descent.Counts.assemblyStep NormBound.assemblyStep UpperNorm.assemblyStep
  have := Reciprocity.assemblyStep
  have := Existence.assemblyStep WeakExistence.assemblyStep
  exact CFT.Full.assemblyStep
