module

public import TruthMines.Results.LocalBettiGrowth.Statement
public import TruthMines.Results.LocalBettiGrowth.GrowthBound

@[expose] public noncomputable section

namespace TruthMines.Results.LocalBettiGrowth

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open IsLocalRing Finset

universe u
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- Universal polynomial multiplicity at every exponential upper growth
rate for native local Betti numbers. In particular, a finite module with
subexponential Betti growth has polynomially bounded Betti numbers. -/
theorem uniformPolynomialMultiplicity : Claim.uniformPolynomialMultiplicity := by
  intro R _ _ _
  let G := maximalGenerators R
  refine ⟨G.polynomialDegree,?_⟩
  intro M _ _ _
  let X : FiniteMod R := ⟨ModuleCat.of R M,inferInstance⟩
  have hlen n : bettiLength R M n=(X.rank n:ℕ∞) := X.tor_length n
  have hβ n : betti R M n=X.rank n := by
    simp only [betti,hlen,ENat.toNat_coe]
  refine ⟨fun n => by rw [hlen]; simp,?_⟩
  intro r hr hupper
  have hr' : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hu : SubexpUpper (normalized (bettiSeq X) r) := by
    intro γ hγ
    obtain ⟨C,hC,hC'⟩ := hupper γ hγ
    refine ⟨C,hC,fun n => ?_⟩
    have h := hC' n
    rw [hβ,mul_pow] at h
    apply (div_le_iff₀ (pow_pos hr' n)).2
    change (X.rank n:ℝ) ≤ C*γ^n*r^n
    calc
      _ ≤ C*(r^n*γ^n) := h
      _ = _ := by ring
  obtain ⟨C,hC,hB⟩ := G.bound X r hr hu
  exact ⟨C,hC,fun n => by rw [hβ]; exact hB n⟩

end TruthMines.Results.LocalBettiGrowth
