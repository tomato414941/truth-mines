# Three-Dimensional Dirichlet Laplacian Eigenvalue Ratios and Payne–Pólya–Weinberger Sum Bounds

End-to-end Lean 4 (`v4.35.0`) formalization of universal strict upper bounds for the first four Dirichlet Laplacian eigenvalues $0 < \lambda_1(\Omega) \le \lambda_2(\Omega) \le \lambda_3(\Omega) \le \lambda_4(\Omega)$ on arbitrary bounded open domains $\Omega \subset \mathbb{R}^3$, accompanied by [`papers/three-dim-dirichlet-eigenvalue-ratios/main.tex`](../../papers/three-dim-dirichlet-eigenvalue-ratios/main.tex).

## Main Formally Verified Results

For every bounded open domain $\Omega \subset \mathbb{R}^3$ admitting a weak Dirichlet spectral datum `S : DirichletFirst3Spectrum3D Ω` / `S : DirichletFirst4Spectrum3D Ω` over the concrete Sobolev norm-closure `MemH1Zero3 Ω` ($H^1_0(\Omega) = \overline{C_c^\infty(\Omega)}^{\|\cdot\|_{H^1}}$, requiring no boundary regularity, connectedness, or eigenvalue-simplicity assumptions; the classical Rellich–Kondrachov / ultracontractivity bridge from the operator spectrum on a nonempty bounded open set to this weak eigenpair interface is taken as input):

1. **Third-to-First Eigenvalue Ratio (`third_to_first_eigenvalue_ratio_lt_3d`, zero external eigenvalue-ratio hypotheses)**:
   $$\frac{\lambda_3(\Omega)}{\lambda_1(\Omega)} < \frac{1283}{500} = 2.566,$$
   advancing the universal higher-ratio problem for the 3D Dirichlet Laplacian (Payne–Pólya–Weinberger 1956; Ashbaugh 1999 §3) by improving pure Yang ($m = 2$, $(35 + 14\sqrt{2})/17 \approx 3.22347$), Yang + Thompson ($25 / 9 \approx 2.77778$), and the full published + 2026 envelope combining Yang (1991), Hile–Protter (1980) / Ashbaugh–Benguria (1993, $x + y + w \le 6 + 1/x$), Cheng–Qi (2011), Wang–Xia (2021), and Li–Tang–Zhang (2026) ($2.69504$).
2. **Two-Term 3D Eigenvalue Sum Bounds (`ppw_two_term_sum_lt_3d`, `ppw_two_term_sum_lt_of_wang_xia_3d`, `two_term_sum_lt_upto_41_div_20_3d`)**:
   - Under the 3D Ashbaugh–Benguria theorem (1992) $\lambda_2(\Omega) / \lambda_1(\Omega) \le K_3 := j_{3/2,1}^2 / j_{1/2,1}^2 = (j_{3/2,1} / \pi)^2$ alone (`hAB`),
     $$\frac{\lambda_2(\Omega) + \lambda_3(\Omega)}{\lambda_1(\Omega)} < \frac{31709}{7500} < \frac{1057}{250} = 4.228$$
     (and $< 423 / 100 = 4.23$ whenever $\lambda_2 / \lambda_1 \le 41 / 20$), improving $(6 + K_3 + K_3^{-1}) / 2 \approx 4.26728$ (Hile–Protter 1980 / Ashbaugh–Benguria 1992, 1993) and $4.24974$ (+ Cheng–Qi 2011).
   - Under Wang and Xia's peer-reviewed 2021 two-term 3D reciprocal-gap theorem (`hWX` : $\lambda_1 / (\lambda_2 - \lambda_1) + \lambda_1 / (\lambda_3 - \lambda_1) \ge 2 / (K_3 - 1)$, *Analysis & PDE* 14 (2021), 2069–2078, which automatically entails $\lambda_2 / \lambda_1 \le K_3$),
     $$\frac{\lambda_2(\Omega) + \lambda_3(\Omega)}{\lambda_1(\Omega)} < \frac{149381}{36000} < \frac{83}{20} = 4.15,$$
     improving $4.19782$ (Hile–Protter / Ashbaugh–Benguria + Wang–Xia 2021) and $4.16234$ (+ Cheng–Qi 2011), within $1.42\%$ of the 3D ball value $2 K_3 \approx 4.09150$.
3. **Fourth-to-First Eigenvalue Ratio (`fourth_to_first_eigenvalue_ratio_lt_3d`, zero external eigenvalue-ratio hypotheses)**:
   $$\frac{\lambda_4(\Omega)}{\lambda_1(\Omega)} < \frac{323}{100} = 3.23,$$
   improving Ashbaugh–Benguria's nodal-partition bound $4$ (1993), Yang + Thompson ($17 / 5 = 3.40000$), Yang + Hile–Protter / Ashbaugh–Benguria ($3.25696$), and the full published + 2026 conditional envelope ($3.25047$) across all $\lambda_2 / \lambda_1 \in [1, 7 / 3]$.
4. **Three-Term 3D Payne–Pólya–Weinberger Sum Bound (`ppw_three_term_sum_lt_3d`, `ppw_three_term_sum_lt_of_ashbaugh_benguria_3d`)**:
   Advancing the 3D Payne–Pólya–Weinberger eigenvalue sum conjecture $(\lambda_2 + \lambda_3 + \lambda_4) / \lambda_1 \le 3 K_3 \approx 6.13725$ (Payne–Pólya–Weinberger 1956; Thompson 1969; Ashbaugh 1999 Conjecture 5): whenever $\lambda_2(\Omega) / \lambda_1(\Omega) \le 41 / 20$ (and hence whenever $\lambda_2(\Omega) / \lambda_1(\Omega) \le K_3$, via our kernel-verified two-sided Bessel enclosure $20456 / 10000 < K_3 < 2046 / 1000 < 41 / 20$),
   $$\frac{\lambda_2(\Omega) + \lambda_3(\Omega) + \lambda_4(\Omega)}{\lambda_1(\Omega)} < \frac{167}{25} = 6.68,$$
   improving Thompson's $7.00000$ (1969), Yang + Hile–Protter / Ashbaugh–Benguria ($6.78676$), and the full published + 2026 conditional envelope ($6.74881$, including Ashbaugh–Benguria 1993 $\lambda_4 / \lambda_2 < K_3$, Cheng–Qi 2011, Wang–Xia 2021, and Li–Tang–Zhang 2026).

### Comparison with Closest Known Bounds in $\mathbb{R}^3$

| Quantity | Closest published bound (matching hypotheses) | Full published + 2026 envelope | This package (Lean 4) | Largest known 3D domain |
| --- | --- | --- | --- | --- |
| $\lambda_3 / \lambda_1$ | $2.69504$ (Yang 1991 + Hile–Protter / AB 1993) | $2.69504$ | **$< 1283 / 500 = 2.566$** | $43 / 19 \approx 2.26316$ (box) |
| $(\lambda_2 + \lambda_3) / \lambda_1$ ($x \le K_3$) | $4.26728$ (HP / AB 1993); $4.24974$ (+ Cheng–Qi 2011 preprint) | $4.24974$ | **$< 31709 / 7500 < 4.228$** | $2 K_3 \approx 4.09150$ (ball) |
| $(\lambda_2 + \lambda_3) / \lambda_1$ (Wang–Xia 2021) | $4.19782$ (HP / AB + WX 2021); $4.16234$ (+ Cheng–Qi 2011) | $4.16234$ | **$< 149381 / 36000 < 4.15$** | $2 K_3 \approx 4.09150$ (ball) |
| $\lambda_4 / \lambda_1$ | $3.25696$ (Yang 1991 + Hile–Protter / AB 1993) | $3.25047$ | **$< 323 / 100 = 3.23$** | $5 / 2 = 2.50000$ (box) |
| $(\lambda_2 + \lambda_3 + \lambda_4) / \lambda_1$ | $7$ (Thompson 1969); $6.78676$ (Yang + HP / AB 1993); $6.74881$ (+ AB 1993 $\lambda_4/\lambda_2 < K_3$) | $6.74881$ | **$< 167 / 25 = 6.68$** | $3 K_3 \approx 6.13725$ (ball) |

## Architecture (24 Modules)

| Module | Contents |
| --- | --- |
| [`BesselZeroRatio3D.lean`](BesselZeroRatio3D.lean) | First positive zeros $j_{1/2,1} = \pi$ and $j_{3/2,1}$ defined directly from Mathlib's `Complex.besselJ`, spherical identities, `ashbaughBenguriaConstant3D`, and two-sided enclosure $20456 / 10000 < K_3 < 2046 / 1000 < 41 / 20$ |
| [`SobolevCalculus3D.lean`](SobolevCalculus3D.lean) | 3D Euclidean & Parseval algebra, transverse and 3-step QR-flag orthonormal frame constructors (`exists_transverse_orthonormal_triple3`, `exists_qr_flag_orthonormal_triple3`), $H^1_0(\Omega)$ / $W^{1,1}_0(\Omega)$ norm-closure calculus without boundary smoothness, Mathlib `InnerProductSpace.Laplacian` bridge, $u_1^\beta \in H^1_0(\Omega)$ for $\beta > 1$, and `unitCube3` non-vacuity witness |
| [`YangInequalities3D.lean`](YangInequalities3D.lean) | `DirichletFirst3Spectrum3D Ω`, `DirichletFirst4Spectrum3D Ω`, and first-principles proofs of 3D Yang's first inequality for $m = 1$ (Thompson $\lambda_2 / \lambda_1 \le 7/3$), $m = 2$, and $m = 3$, plus square-root-free quadratic elimination |
| [`TransverseSystem3D.lean`](TransverseSystem3D.lean), [`TransverseBatching3D.lean`](TransverseBatching3D.lean) | 29-moment transverse-averaged 3D semidefinite system $\mathcal{S}_{3\mathrm{D}}^{\mathrm{tr}}(x, t; C)$ and proof-free `Bool` / WHNF batch soundness engine |
| [`TransverseVariational3D.lean`](TransverseVariational3D.lean) | $L^2(\Omega; \mathbb{R}^2)$ transverse-pair realization, 3D integration-by-parts moment identities, adapted transverse frame selection, and `lam3_ratio_lt_of_transverse_certified` |
| [`Transverse*Certs3D.lean`](TransverseOnsetACerts3D.lean) (5 modules) | 214 kernel-verified rational dual SDP certificate pairs and BSP cover trees across the 9 subintervals of $[243/200, 7/3]$ |
| [`Full3DSystem.lean`](Full3DSystem.lean), [`TriangleCertificateEngine3D.lean`](TriangleCertificateEngine3D.lean) | 63-moment 3D QR-flag semidefinite system $\mathcal{S}_{3\mathrm{D}}^{\mathrm{full}}(x, y, w; C)$ ($16 \times 16$, $4 \times 4$, and $3 \times 3$ PSD blocks, 6 QR-flag equations, 10 Rayleigh–Ritz / box inequalities) and 3-vertex barycentric multiplier-shared triangle certificate engine (`certified_triangle_of_batch`) |
| [`Full3DVariational.lean`](Full3DVariational.lean) | Full 63-moment realization on `DirichletFirst4Spectrum3D Ω`, 3-step QR-flag frame alignment, and `lam4_ratio_lt_of_triangle_certified` |
| [`TriangleCerts3D_*.lean`](TriangleCerts3D_S1.lean) (9 modules) | 589 kernel-verified 3-vertex rational dual SDP certificate triples and $[0, 1]^3$ BSP cover trees across all 42 triangles of the 10 vertical trapezoid strips covering $[123/100, 7/3]$ |
| [`MainBounds3D.lean`](MainBounds3D.lean) | Trapezoid diagonal-split engine, lower-trapezoid Yang $m = 3$ sum-of-squares certificates, Wang–Xia reciprocal-gap tail lemma, and end-to-end proofs of all main theorems |

## Verification

```bash
lake build TruthMines.ThreeDimDirichletEigenvalueRatios.MainBounds3D
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/ThreeDimDirichletEigenvalueRatios/*.lean
python3 -E -B -O tools/check_submission.py --diff upstream/main
```
