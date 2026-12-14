# Automorphism Invariance and Benchmark Collapses for the Andrews–Curtis Conjecture

This package establishes four machine-checked theorems in unstabilized two-generator Andrews–Curtis
theory (`FreeGroup (Fin 2)` under elementary moves `AC1` inversion, `AC2` right multiplication, and
single-generator `AC3` conjugation), advancing the automorphism-invariance and equivalence-class
reduction problems studied by Panteleev–Ushakov (*arXiv:1609.00325*, 2016), Fagan, Tarquini,
Shehper, Gukov et al. (*ICML 2026*, *arXiv:2606.21611*), and Carreras (*arXiv:2607.23611*, July 2026).

## Main Results

1. **Universal Baumslag–Solitar `BS(n, n + 1)` Transvection Invariance
   (`BaumslagSolitarTransvections.lean`)**:
   - `acEquiv_autTransvectionX_baumslagSolitar`, `acEquiv_bsTransvection`, `acEquiv_millerSchupp_psi`:
     For every integer `n : ℤ`, every second relator `W : FreeGroup (Fin 2)`, and all `a b : ℤ`,
     the two-sided transvection-conjugation automorphism `psiAutX a b` sending
     `(x, y) ↦ (y^a * x * y^b, y)` is realized by elementary Andrews–Curtis moves on
     `![x⁻¹ * y^n * x * (y^(n + 1))⁻¹, W]`, and hence stabilizes every Miller–Schupp presentation
     `MS(n, w) = ⟨x, y | x⁻¹ y^n x = y^(n+1), x = w⟩`.

2. **Two-Parameter Solitar–Burns–Macedońska Tower `SBM(m, n)` (`SolitarBurnsMacedonskaTower.lean`)**:
   - `acEquiv_autPlus_solitarBurnsMacedonska`: Every two-parameter presentation
     `SBM(m, n) = ⟨x, y | x⁻¹ y^n x = y^(n+1), y⁻¹ x^m y = x^(m+1)⟩` (`m n : ℤ`) is Andrews–Curtis
     invariant under the full orientation-preserving Nielsen subgroup `AutPlusF2` (`⟨θ̃, θ, Inn(F₂)⟩`).
   - `acEquiv_nielsenAutF2_solitarBurnsMacedonska_diag`,
     `acEquiv_nielsenAutF2_solitarBurnsMacedonska_antidiag`: Every diagonal presentation `SBM(n, n)`
     and anti-diagonal presentation `SBM(n, -(n + 1))` (`n : ℤ`) is invariant under the full Nielsen
     automorphism group `NielsenAutF2` (`⟨τ, σ_x, σ_y, θ̃, θ, Inn(F₂)⟩`). At `n = 2`, this settles
     full `NielsenAutF2`-invariance of Solitar's length-14 candidate counterexample `SBM(2, 2)`
     (Johnson 1980; Burns–Macedońska 1993 Candidate #1; class `14_2` in `arXiv:2606.21611`), where
     previously only the single reflection `σ_y` was known (Carreras `arXiv:2607.23611`, Theorem 1).

3. **Closed-Form Parametric `P₁(n) ~_{AC} P₆(n)` Equivalence and `NielsenAutF2`-Invariance of
   `SBM(2, n)` for Every Integer `n : ℤ` (`SolitarBurnsMacedonskaTower.lean`)**:
   - `millerSchuppP1_acEquiv_millerSchuppP6`, `acEquiv_nielsenAutF2_solitarBurnsMacedonska_two`,
     `acEquiv_nielsenAutF2_millerSchuppP1`: Constructs an explicit inductive Andrews–Curtis ladder
     proving `MS(n, x⁻² y⁻¹ x² y) ~_{AC} MS(n, y x² y⁻¹ x⁻²)` and full `NielsenAutF2`-invariance of
     `SBM(2, n)` and `P₁(n)` for all `n : ℤ`, generalizing Carreras's finite `n = 2` certificate to
     all `n : ℤ` and collapsing open benchmark classes `22_3 = 22_2` (`n = 6`) and `24_3 = 24_2`
     (`n = 7`).

4. **Full `NielsenAutF2`-Invariance of Open Length-14 Class `14_1` and 22 Miller–Schupp Benchmark
   Collapses (`LengthFourteenAndBenchmarkCollapses.lean`, `certificates/andrews-curtis-conjecture/`)**:
   - `acEquiv_nielsenAutF2_millerSchuppP2_two`, `millerSchuppP2_two_acEquiv_millerSchuppP5_two`:
     Combines a zero-`native_decide` pure-kernel 13-substitution replay certificate
     (`p2RawPair ↔ p2RawSwapPair`, peak relator length 14, peak total length 27) with Theorem 1 to
     prove full `NielsenAutF2`-invariance of `millerSchuppP2 2 = MS(2, x⁻² y⁻¹ x² y⁻¹)` (class `14_1`),
     completing full `NielsenAutF2`-invariance across all open balanced 2-generator presentations of
     total length `≤ 14` (`13_1` via Panteleev–Ushakov 2016, `14_1` via Theorem 4, `14_2` via
     Theorem 2) and recovering Carreras's 155-move / peak-33 `P₂ ~_{AC} P₅` theorem with peak total
     length reduced to 27.
   - `collapse_*` (22 theorems) + `certificates/andrews-curtis-conjecture/`: Certifies 22 independent
     cross-class `ACEquiv` merges across the 550 unsolved Table-2 `MS(n, w)` presentations of Fagan
     et al. (`arXiv:2606.21611`), reducing the 261 open benchmark classes to at most 239.
