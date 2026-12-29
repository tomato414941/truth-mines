module

public import TruthMines.Results.BinarySidon.Tensor
public import TruthMines.Core.InformationTheory.BernoulliWord

/-! # The fixed tolerance and diagonal mask of the binary Sidon witness -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.BinarySidon

open Finset Function Real
open scoped Classical

variable {n : ℕ}

def tol : ℝ := 0.00000001

theorem tol_pos : 0 < tol := by norm_num [tol]

def typical (p : ℝ) {n : ℕ} (x : Word n) : Prop :=
  Core.InformationTheory.BernoulliWord.typical p tol x

def mask {ι : Type} (f : ι → Prop) (i : ι) : ℝ := if f i then 1 else 0

theorem typical_shuffle (p : ℝ) (σ : Reorder n) (x : Word n) :
    typical p (shuffle σ x) ↔ typical p x :=
  Core.InformationTheory.BernoulliWord.typical_reindex p tol σ x

end TruthMines.Results.BinarySidon
