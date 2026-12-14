# Automorphism Invariance and Parametric Benchmark Collapses for the Andrews–Curtis Conjecture

This package establishes six machine-checked theorems in unstabilized two-generator Andrews–Curtis
theory (`FreeGroup (Fin 2)` under elementary moves `AC1` inversion, `AC2` right multiplication, and
single-generator `AC3` conjugation), advancing the automorphism-invariance and equivalence-class
reduction problems studied by Nielsen (*Math. Ann.* 91, 1924), Panteleev–Ushakov (*arXiv:1609.00325*,
2016), Fagan, Tarquini, Shehper, Gukov et al. (*ICML 2026*, *arXiv:2606.21611*), Carreras
(*arXiv:2607.23611*, July 2026), and Gaur (*Zenodo* `10.5281/zenodo.24035724`, November 2026).

## Main Results

1. **Universal Baumslag–Solitar `BS(n, n + 1)` Transvection Invariance
   (`BaumslagSolitarTransvections.lean`)**:
   - `acEquiv_autTransvectionX_baumslagSolitar`, `acEquiv_bsTransvection`, `acEquiv_millerSchupp_psi`:
     For every integer `n : ℤ`, every second relator `W : FreeGroup (Fin 2)`, and all `a b : ℤ`,
     the two-sided transvection-conjugation automorphism `psiAutX a b` sending
     `(x, y) ↦ (y^a * x * y^b, y)` is realized by elementary Andrews–Curtis moves on
     `![x⁻¹ * y^n * x * (y^(n + 1))⁻¹, W]`, and hence stabilizes every Miller–Schupp presentation
     `MS(n, w) = ⟨x, y | x⁻¹ y^n x = y^(n+1), x = w⟩`.

2. **Nielsen's Rank-2 Automorphism Generation Theorem (`NielsenAutF2Generation.lean`)**:
   - `nielsenAutF2_eq_top`, `mem_nielsenAutF2`, `acEquiv_autF2_of_nielsenAutF2`:
     Proves from first principles via reduced-word cancellation in `FreeGroup (Fin 2)` that the
     elementary Nielsen subgroup `NielsenAutF2 = ⟨autTransvectionX, autSwap⟩` equals the entire
     automorphism group `⊤ : Subgroup (MulAut (FreeGroup (Fin 2)))`, upgrading all subgroup-scoped
     invariance results to unconditional `∀ φ : MulAut (FreeGroup (Fin 2))` theorems.

3. **Two-Parameter Solitar–Burns–Macedońska Tower `SBM(m, n)` and Universal `P₁(n) ~_{AC} P₆(n)`
   Equivalence (`SolitarBurnsMacedonskaTower.lean`)**:
   - `acEquiv_autPlus_solitarBurnsMacedonska`: Every two-parameter presentation
     `SBM(m, n) = ⟨x, y | x⁻¹ y^n x = y^(n+1), y⁻¹ x^m y = x^(m+1)⟩` (`m n : ℤ`) is Andrews–Curtis
     invariant under `AutPlusF2 = ⟨θ̃, θ, Inn(F₂)⟩`.
   - `acEquiv_autF2_solitarBurnsMacedonska_diag`, `acEquiv_autF2_solitarBurnsMacedonska_antidiag`:
     Every diagonal presentation `SBM(n, n)` and anti-diagonal presentation `SBM(n, -(n + 1))`
     (`n : ℤ`) is unconditionally invariant under the full automorphism group
     `MulAut (FreeGroup (Fin 2))`. At `n = 2`, this settles full `Aut(F₂)`-invariance of Solitar's
     length-14 candidate counterexample `SBM(2, 2)` (Johnson 1980; Burns–Macedońska 1993 Candidate
     #1; class `14_2` in `arXiv:2606.21611`), where previously only the single reflection `σ_y` was
     known (Carreras `arXiv:2607.23611`, Theorem 1).
   - `millerSchuppP1_acEquiv_millerSchuppP6`, `acEquiv_autF2_solitarBurnsMacedonska_two`,
     `acEquiv_autF2_millerSchuppP1`: Constructs an explicit inductive Andrews–Curtis ladder proving
     `MS(n, x⁻² y⁻¹ x² y) ~_{AC} MS(n, y x² y⁻¹ x⁻²)` and unconditional `Aut(F₂)`-invariance of
     `SBM(2, n)` and `P₁(n)` for every `n : ℤ`, generalizing Carreras's finite `n = 2` Theorem 1 to
     all `n : ℤ` and collapsing open benchmark classes `22_3 = 22_2` (`n = 6`) and `24_3 = 24_2`
     (`n = 7`).

4. **Unconditional Full `Aut(F₂)`-Invariance of Length-14 Class `14_1` and Atomic Peak-27 Swap
   Replay (`LengthFourteenAndBenchmarkCollapses.lean`)**:
   - `checkAtomicSegments_p2Raw_caps`, `acEquiv_p2Raw_swap`, `acEquiv_autF2_millerSchuppP2_two`,
     `acEquiv_autF2_solitarBurnsMacedonska_right_two`:
     Verifies in pure kernel `Bool` arithmetic (zero `native_decide`) a 137-elementary-move
     single-generator `AC1`/`AC2`/`AC3` path (with zero slot-swap macros) from
     `p2RawPair = ("xxxYXXY", "xyyXYYY")` to `p2RawAutSwapInvPair = ("xyyxYYY", "xxxyXXY")` whose
     intermediate states satisfy `max(|r₀|, |r₁|) ≤ 14` and `|r₀| + |r₁| ≤ 27` at every atomic step.
     Combining this atomic swap certificate with Theorems 1–2 yields `P₂(2) ~_{AC} P₅(2)` and
     unconditional full `MulAut (FreeGroup (Fin 2))`-invariance of `millerSchuppP2 2` (class
     `14_1`) and `SBM(n, 2)` (`n : ℤ`).
   - Together with Panteleev–Ushakov (2016) on `AK(3)` (`13_1`) and Theorem 3 on `SBM(2, 2)` (`14_2`),
     this establishes unconditional full `Aut(F₂)`-invariance across **all open Miller–Schupp and
     Akbulut–Kirby presentations of total length `≤ 14`** (`13_1`, `14_1`, `14_2`), and collapses
     Gaur's 16-presentation `X3` (`14_1`) and 8-presentation `X4` (`14_2`) outer-`Aut(F₂)`
     triviality orbits (`10.5281/zenodo.24035724`) into single literal `ACEquiv` classes (while
     the two non-MS/non-AK length-14 orbits `X1` and `X2` remain outside `MS`/`AK`).

5. **Universal Parametric `P₂(n) ~_{AC} P₅(n)` Equivalence for Every Integer `n : ℤ` and 26
   ICML 2026 Benchmark Collapses (`ParametricMillerSchuppP2P5.lean`,
   `certificates/andrews-curtis-conjecture/`)**:
   - `millerSchuppP2_acEquiv_millerSchuppP5`, `acEquiv_autInvertY_millerSchuppP2`:
     Constructs a closed-form 6-loop inductive ladder passing through `BS_Y(n)` to prove
     `MS(n, x⁻² y⁻¹ x² y⁻¹) ~_{AC} MS(n, y x² y x⁻²)` and `σ_y`-reflection invariance of `P₂(n)` for
     **every integer `n : ℤ`**, generalizing Carreras's finite `n = 2` Theorem 2 (`arXiv:2607.23611`)
     to all `n : ℤ` and collapsing four additional open benchmark classes: `18_3 = 18_1` (`n = 4`),
     `20_3 = 20_1` (`n = 5`), `22_4 = 22_1` (`n = 6`), and `24_4 = 24_1` (`n = 7`).
   - Together with the 20 `BS(n, n + 1)` transvection collapses and 2 `P₁(n) ~_{AC} P₆(n)` collapses,
     `certificates/andrews-curtis-conjecture/` certifies **26 independent cross-class merges** both
     between Table-2 `MS(n, w)` presentations and **directly between Fagan et al.'s canonical
     Table-3 minimal representatives `(r1, r2)`**, reducing the 261 open benchmark classes of
     `arXiv:2606.21611` to at most **235**.

6. **Twisted Baumslag–Solitar Reflection Towers, Unconditional Full `Aut(F₂)`-Invariance of `X1`,
   and Literal `ACEquiv` Collapse of All `X1`, `X3`, and `X4` Length-14 Census Blocks
   (`TwistedBaumslagSolitarAndLength14Census.lean`)**:
   - `acEquiv_autTwistedReflectY_twistedBS`, `acEquiv_autTwistedReflectX_twistedBSY_slot1`,
     `acEquiv_twistedDihedralAut_twistedBSTower`, `acEquiv_twistedDihedralAut_length14CensusX2`:
     Proves that for all integers `a c : ℤ` and every second relator `W`, the orientation-reversing
     reflection `autTwistedReflectY c : (x, y) ↦ (x, y⁻¹ x⁻ᶜ)` stabilizes
     `![x^(a+c) y x⁻ᵃ y, W]`, and hence every presentation in the four-parameter **Twisted
     Baumslag–Solitar Tower** `T(a, b; c, d) = ⟨x, y | x^(a+c) y x⁻ᵃ y, y^(b+d) x y⁻ᵇ x⟩`
     is invariant under the dihedral reflection subgroup `TwistedDihedralAutF2 c d` (giving `D₆`
     of order 12 in `GL₂(ℤ)` on `X2 = T(1, 2; 3, 1)`), satisfies parameter reflection dualities
     `a ↔ -a - c` and `b ↔ -b - d`, and is `ACTrivial` along `(c, d) = (3, 1)`, `b ∈ {0, -1}`.
   - `acEquiv_autF2_length14CensusX1`, `acEquiv_autF2_twistedBSTower_two_one`,
     `collapse_X1_block2_autF2`, `collapse_X1_block3_autF2`, `collapse_X1_block4_autF2`,
     `collapse_X3_nonMS_block_autF2`, `collapse_X4_nonMS_block_autF2`:
     Proves unconditional full `MulAut (FreeGroup (Fin 2))`-invariance of Gaur's 22-presentation
     undecided length-14 class `X1 = ⟨x, y | x⁴ y³, x y x y² x y⁻¹⟩` (`~_{AC} T(2, 1; 3, 1)`)
     and upgrades Gaur's `Out(F₂)` *triviality* joins across all four `X1` blocks (22 presentations),
     both `X3` blocks (16 presentations), and both `X4` blocks (8 presentations) to unconditional
     **literal `ACEquiv` equivalences**, collapsing 46 of the 50 undecided length-14 presentations
     (`10.5281/zenodo.24035724`) into 3 `Aut(F₂)`-invariant literal `ACEquiv` classes (`X1`,
     `14_1`, `14_2`) and reducing the entire length-14 undecided census to at most 4 `Aut(F₂)`-orbits
     / at most 7 literal `ACEquiv` classes (`X1`, `14_1`, `14_2`, plus `X2`'s `[GL₂(ℤ) : D₆] = 4`
     cosets).
