# Chern's Second Gap Conjecture: Totally Symmetrized Fourth-Order Cauchy–Schwarz and Quartic Omori–Yau Pinching $S > \frac{21}{13}n$

`TruthMines.ChernMinimalHypersurfaceSecondGap` is a pure-kernel Lean 4 formalization establishing new second pinching bounds—$S > \frac{21}{13} n \approx 1.6153846\,n$ across **all dimensions $n \ge 4$** and $S > \frac{5}{3} n \approx 1.6666667\,n$ in **low dimensions $4 \le n \le 8$**—for complete (and closed) constant-scalar-curvature minimal hypersurface models (`CompleteCSCMinimalHypersurfaceModel`, `CompactCSCMinimalHypersurfaceModel`) of minimal immersions $X : M^n \to \mathbb{S}^{n+1}(1)$ ($R = n(n-1) - S$, $S = |h|^2 = \text{const}$). Because Mathlib (`v4.35.0`) does not yet formalize Riemannian isometric immersions into spheres, their Gauss–Codazzi–Ricci–Simons submanifold equations, or the PDE Omori–Yau maximum principle on complete Riemannian manifolds, the geometric input is axiomatized explicitly at the principal-frame 4-jet and maximum-principle model layer (`CSCMinimalHypersurfaceJet`, `CompactCSCMinimalHypersurfaceModel`, `CompleteCSCMinimalHypersurfaceModel`), verified non-vacuous at all three critical isoparametric values $S = 0$, $S = n$, and $S = 2n$ ($n = 3$), and proved entirely in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard axioms only).

## Problem Context and Prior Literature

For a closed or complete minimal hypersurface $M^n \to \mathbb{S}^{n+1}(1)$ with constant squared norm $S = |h|^2$ of the second fundamental form:

- **First gap (Simons 1968; Chern–do Carmo–Kobayashi 1970)**: $0 \le S \le n \implies S \in \{0, n\}$ (realized by totally geodesic equators $\mathbb{S}^n(1)$ at $S = 0$ and Clifford minimal tori at $S = n$).
- **Chern's Second Gap Conjecture (Chern 1968; Peng–Terng 1983)**: if $S = \text{const}$ and $S > n$, then $S \ge 2n$ (attained at $S = 2n$ by Cartan's isoparametric hypersurface in $\mathbb{S}^4(1)$ for $n = 3$ and generalized isoparametric families with $g = 3$ distinct principal curvatures). Peng and Terng (*Ann. of Math. Stud.* **103**, 1983, 177–198; *Math. Ann.* **266**, 1983, 105–113) proved $S \ge 2n$ for $n = 3$; every dimension $n \ge 4$ remains open.

| Reference | Scope ($S = \text{const}, S > n$) | Second Pinching Lower Bound ($n \ge 4$) | Pinching Ratio $S / n$ |
| --- | --- | --- | --- |
| Simons (1968), Chern–do Carmo–Kobayashi (1970) | Closed, $n \ge 2$ | $S \ge n$ (first gap) | $1.0000$ |
| Peng–Terng (1983) | Closed, $n \ge 4$ ($n = 3$: $S \ge 2n$) | $S > n + c(n)$ ($c(n) \to 0$) | $1 + o(1)$ |
| Yang–Cheng (*Math. Z.* **227**, 1998) | Closed, $n \ge 4$ | $S > \frac{4}{3} n$ | $1.3333\dots$ |
| Suh–Yang (*Commun. Contemp. Math.* **9**, 2007) | Closed, $n \ge 4$ | $S > \frac{10}{7} n$ | $1.4285\dots$ |
| Chen (`arXiv:2609.17586v1`, Sep 10, 2026) | Closed, $n \ge 4$ | $S > \frac{85}{59} n$ | $1.4406\dots$ |
| Cheng–Li–Wei–Yin (`arXiv:2610.05276v2`, Oct 18, 2026) | Complete, $n \ge 4$ | $S > \frac{3}{2} n$ | $1.5000$ |
| Li–Xu–Xu–Zhao (`arXiv:2611.40480v1`, Nov 30, 2026) | Complete, $n \ge 4$ | $S > \frac{8}{5} n$ | $1.6000$ |
| **This package (`second_gap_gt_21_div_13`)** | **4-jet + Omori–Yau model, all $n \ge 4$** | **$S > \frac{21}{13} n$** | **$1.61538\dots$** |
| **This package (`second_gap_gt_5_div_3_of_le_8`)** | **4-jet + Omori–Yau model, $4 \le n \le 8$** | **$S > \frac{5}{3} n$** | **$1.66666\dots$** |

## Modeling Layer and Exact Claim-to-Lean Parity

1. **Principal-Frame 4-Jet Structure (`CSCMinimalHypersurfaceJet n S`)**:
   Encodes at a point $p \in M^n$ in an orthonormal principal frame $\{e_1, \dots, e_n\}$ the principal curvatures `lam : Fin n → ℝ`, third-order fully symmetric Codazzi tensor `h3 : Fin n → Fin n → Fin n → ℝ` ($h_{ijk}$), and fourth-order covariant derivatives `h4 : Fin n → Fin n → Fin n → Fin n → ℝ` ($h_{ijkl}$), subject to the exact Gauss–Codazzi–Ricci–Simons–Peng–Terng identities:
   - Minimal trace $\sum_i \lambda_i = 0$ (`minimal_trace`), constant norm $\sum_i \lambda_i^2 = S$ (`norm_sq`), and trace-free first/second covariant contractions $\sum_i h_{iik} = 0$ (`minimal_covariant_first`) and $\sum_i h_{iikl} = 0$ (`minimal_covariant_second`);
   - Full Codazzi symmetry of $h_{ijk}$ (`codazzi_symm_left`, `codazzi_symm_right`), fourth-order Codazzi/base symmetries (`h4_symm_base`, `h4_symm_codazzi`), and Ricci commutation $h_{ijkl} - h_{ijlk} = (\lambda_i - \lambda_j)(\delta_{ik}\delta_{jl} - \delta_{il}\delta_{jk})(1 + \lambda_i \lambda_j)$ (`ricci_comm`);
   - Constant-$S$ first and second covariant derivative identities $\sum_i \lambda_i h_{iik} = 0$ (`const_scalar_first`) and $\sum_i \lambda_i h_{iikl} = -\sum_{i,j} h_{ijk} h_{ijl}$ (`const_scalar_second`), the Simons diagonal Laplacian identity $\sum_k h_{ijkk} = (n - S)\lambda_i \delta_{ij}$ (`simons_laplacian`), and the Peng–Terng fourth-order identities $\sum_{i,j,k} h_{ijk} h_{ijkl} = 0$ (`peng_terng_grad_orth`) and $n |\nabla^2 h|^2 = \bigl((2n+3)(S-n) - (n+3)S\bigr)(S-n)S + 3n\bigl(\sum_{i,j,k} \lambda_i^2 h_{ijk}^2 - 2\sum_{i,j,k} \lambda_i \lambda_j h_{ijk}^2\bigr)$ (`peng_terng_fourth_norm`).
2. **Global Hypersurface Models (`CompactCSCMinimalHypersurfaceModel n S`, `CompleteCSCMinimalHypersurfaceModel n S`)**:
   - `CompactCSCMinimalHypersurfaceModel n S` equips a nonempty point type `Point : Type` and `jet : Point → CSCMinimalHypersurfaceJet n S` with the classical maximum principle `attains_quartic_max` for each quartic auxiliary potential $F_{\mu_0,\mu_1} = \frac{S}{4} f_4 - \frac{\mu_0}{6} f_3^2 - \frac{\mu_1}{12 S^3} f_3^4$, and embeds canonically into `CompleteCSCMinimalHypersurfaceModel n S` via `CompactCSCMinimalHypersurfaceModel.toCompleteModel`.
   - `CompleteCSCMinimalHypersurfaceModel n S` encodes the Omori–Yau generalized maximum-principle sequence (`omori_yau_quartic_limit`): for each $(\mu_0, \mu_1) \in \mathbb{R}^2$, an asymptotic limit jet `JLim : CSCMinimalHypersurfaceJet n S` and a sequence `seq : ℕ → Point` along which $(f_3(\text{seq}_m), f_4(\text{seq}_m)) \to (f_3(J_{\text{lim}}), f_4(J_{\text{lim}}))$ (`Filter.Tendsto`), realizing $\sup_M F_{\mu_0,\mu_1}$ with vanishing asymptotic gradient and non-positive asymptotic Laplacian. Sublevel bounds propagate across cascade stages by closedness of sublevel sets along `seq` (`gVal_le_of_seq_tendsto`).
3. **Non-Vacuity Witnesses (Three Distinct Critical Pinching Thresholds)**:
   - `equatorJet n` / `equatorCompactModel n` ($S = 0$, totally geodesic $\mathbb{S}^n(1) \subset \mathbb{S}^{n+1}(1)$ for all $n \ge 1$);
   - `cliffordSymmetricJet m` / `cliffordSymmetricCompactModel m` ($n = 2m$, $S = n$, balanced Clifford minimal hypersurface $\mathbb{S}^m(\frac{1}{\sqrt{2}}) \times \mathbb{S}^m(\frac{1}{\sqrt{2}})$ for all $m \ge 1$);
   - `cartan3dJet` / `cartan3dCompactModel` ($n = 3$, $S = 2n = 6$, Cartan's isoparametric minimal hypersurface in $\mathbb{S}^4(1)$ with principal curvatures $(\sqrt{3}, 0, -\sqrt{3})$ and $h_{123}^2 = 3$, so $|\nabla h|^2 = 6 h_{123}^2 = 18 = S(S - n)$, demonstrating sharpness of the conjectured second gap threshold $S = 2n$).

## Main Mathematical Innovations

1. **Totally Symmetrized Fourth-Order Cauchy–Schwarz Inequality (`symTensorX`, `symTensorZ`, `symmetrized_fourth_order_cauchy_schwarz`)**:
   Earlier fourth-order Bochner–Simons arguments project the totally symmetric fourth-order Hessian combination $W = u_4 - u\,\mathrm{Sym}(X) + \frac{\hat{v}}{t} V(b) + \frac{3t}{4n} Y$ onto unsymmetrized rank-1 / rank-2 tensor products $Z_{ijkl} = (\lambda_i \delta_{ij})(\lambda_k \delta_{kl})$ and $X_{ijkl} = (\lambda_i \delta_{ij})(a_k \delta_{kl}) + (a_i \delta_{ij})(\lambda_k \delta_{kl})$, paying their full unsymmetrized norms $\|Z\|^2 = S^2$ and $\|X\|^2 = 2 S f_{\mathrm{Dev}}$. Projecting inside the totally symmetric 4-tensor subspace via $\mathrm{Sym}(T)_{ijkl} = \frac{1}{3}(T_{ijkl} + T_{ikjl} + T_{ilkj})$ preserves all pairings with $u_4, Y, V(b)$ while strictly contracting both norms to
   $$\|\mathrm{Sym}(Z)\|^2 = \frac{S^2 + 2 f_4}{3} = S^2 d_z, \qquad \|\mathrm{Sym}(X)\|^2 = \frac{2 S f_{\mathrm{Dev}} + 8 (f_{\mathrm{Dev}} / S^2)(S f_{\mathrm{Dev}} + a_{\mathrm{eff}}^2 + w_{\mathrm{jac}})}{3} \le 2 S f_{\mathrm{Dev}},$$
   with exact cross pairing $\langle \mathrm{Sym}(X), \mathrm{Sym}(Z) \rangle = \frac{4}{3} \frac{f_{\mathrm{Dev}}}{S} (a_{\mathrm{eff}} + f_3)$ and full $t$-monotonicity on $(0, t_*]$ for $u \in [0, \frac{3}{2}]$ (`c0Q_sym_monotone_in_t`, `master_symmetrized_quartic_bochner_simons_bound`).
2. **Coupled Singularity-Free Jacobi–Projection Decomposition (`uJac`, `aEff`, `wJac`, `jacobi_uJac_wJac_bound`, `coupled_phiStarMuSq_bound`)**:
   Couples the higher-moment deviation $a_{\mathrm{eff}}^2 + w_{\mathrm{jac}}$ appearing in $\|\mathrm{Sym}(X)\|^2$ directly with the orthogonal projection residual $|\varphi_{*,\mu}|^2$ via $\alpha_n u_{\mathrm{jac}}^2 + 2 w_{\mathrm{jac}} \le (1 - \frac{2}{n}) S^3 - 2 S f_{\mathrm{Dev}} - \frac{n-1}{n-2} f_3^2$ ($\alpha_n = \frac{n-2}{n-3}$) and $\bigl((a_{\mathrm{eff}} + (1 - \mu) f_3)^2 + W_{\mathrm{ub}}\bigr)|\varphi_{*,\mu}|^2 \le \frac{f_{\mathrm{Dev}}}{S^2} W_{\mathrm{ub}}$ ($W_{\mathrm{ub}} \ge w_{\mathrm{jac}}$), eliminating the adversarial decoupling between large $a_{\mathrm{eff}}^2$ and large $|\varphi_{*,\mu}|^2$.
3. **Quartic Auxiliary Potentials & Multi-Function Omori–Yau Sublevel Cascade (`quarticPotential`, `checkCascade_sound`)**:
   Combining $F_{\mu_0,\mu_1} = \frac{S}{4} f_4 - \frac{\mu_0}{6} f_3^2 - \frac{\mu_1}{12 S^3} f_3^4$ ($\mu_1 \le 0$) with an exact integer-pair rational (`Frac`) interval checker over $(s, x, \tilde{u})$ certifies $t_* = \frac{8}{21}$ ($S > \frac{21}{13} n$) for all $n \ge 4$ and $t_* = \frac{2}{5}$ ($S > \frac{5}{3} n$) for $4 \le n \le 8$.

## Module Guide and Key Declarations

| File | Key Declarations | Role |
| --- | --- | --- |
| `PrincipalFrameAlgebraAndQuarticProjection.lean` | `CSCMinimalHypersurfaceJet`, `equatorJet`, `cliffordSymmetricJet`, `cartan3dJet`, `simons_first_gap_dichotomy`, `jacobi_four_block_trace_bound`, `sharpened_general_mu_projection_bound`, `jacobi_uJac_wJac_bound`, `sum_lam_sq_aVec_sq_eq`, `sum_lam_cube_aVec_eq`, `coupled_phiStarMuSq_bound` | Principal-frame 4-jet algebra, Simons identity, non-vacuity witnesses, Jacobi 4-block trace inequality, and coupled `(uJac, aEff, wJac)` Jacobi–projection bounds |
| `CovariantDerivativeAndSymmetrizedHessianBounds.lean` | `cubic_trace_cauchy_schwarz_bound`, `gram_weighted_projection_bound`, `weighted_vecD_bound`, `gram_lam_vecD_bound`, `symmetrized_fourth_order_cauchy_schwarz`, `master_symmetrized_quartic_bochner_simons_bound` | Third-order Gram–Cauchy–Schwarz gradient decoupling, totally symmetrized fourth-order Cauchy–Schwarz inequality, and `t`-monotone symmetrized master Bochner–Simons inequality |
| `QuarticOmoriYauCascadeEngine.lean` | `CompactCSCMinimalHypersurfaceModel`, `CompleteCSCMinimalHypersurfaceModel`, `equatorCompactModel`, `cliffordSymmetricCompactModel`, `cartan3dCompactModel`, `gVal_le_of_seq_tendsto`, `checkCascade`, `checkCascade_sound`, `checkSStripSegment_to_chain` | Complete/compact Omori–Yau models, isoparametric model witnesses, pure-`ℤ` fraction checker `checkCascade` over `(s, x, ũ)`, and real-analytic soundness |
| `LowAndMediumDimensionPinchingCertificates.lean` | `steps25N4` .. `steps25N8`, `steps821N9To11`, `steps821N12To16`, `steps821N17To25`, `steps821N26To42`, `steps821N43To80` (and `*_valid`) | Pure-kernel rational cascade certificates for `4 ≤ n ≤ 8` at `t_* = 2 / 5` and `9 ≤ n ≤ 80` at `t_* = 8 / 21` |
| `HighAndAsymptoticDimensionPinchingCertificates.lean` | `steps821N81To200`, `steps821N201To600`, `steps821N601To1500`, `steps821N1501Inf` (and `*_valid`) | Pure-kernel rational cascade certificates for `81 ≤ n ≤ 1500` and the infinite ray `n ≥ 1501` at `t_* = 8 / 21` |
| `QuarticOmoriYauCascadeAndSecondGap.lean` | `second_gap_gt_21_div_13`, `compact_second_gap_gt_21_div_13`, `second_gap_gt_5_div_3_of_le_8`, `compact_second_gap_gt_5_div_3_of_le_8`, `csc_minimal_hypersurface_pinching_dichotomy`, `csc_minimal_hypersurface_low_dim_pinching_dichotomy` | Headline $S > \frac{21}{13}n$ (`n ≥ 4`) and $S > \frac{5}{3}n$ (`4 ≤ n ≤ 8`) pinching and dichotomy theorems |
| `Questions.lean` | `ChernSecondGapGt21Div13AllDim`, `ChernCompactSecondGapGt21Div13AllDim`, `ChernSecondGapGt5Div3LowDim`, `ChernCompactSecondGapGt5Div3LowDim`, `ChernFullSecondGapConjecture`, `ChernCompactFullSecondGapConjecture` | `#frontier` / `#frontier_json` registration of settled pinching theorems and the open full Chern second gap conjecture |

## Verification

From the repository root:

```bash
LEAN_NUM_THREADS=2 lake build TruthMines.ChernMinimalHypersurfaceSecondGap.Questions
python3 -E -B tools/verify_lean.py --compiled TruthMines/ChernMinimalHypersurfaceSecondGap/*.lean
python3 -E -B tools/check_records.py
python3 -E -B -O tools/check_submission.py TruthMines/ChernMinimalHypersurfaceSecondGap
```
