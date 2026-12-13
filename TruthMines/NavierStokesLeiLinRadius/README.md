# NavierStokesLeiLinRadius

Machine-checked bounds on the critical Lei–Lin bilinear convective constant and the unconditional
infinite-dimensional global mild regularity radius for the 3D incompressible Navier–Stokes
equations

$$\partial_t u - \mu \Delta u + \mathbb{P}[(u \cdot \nabla) u] = 0, \qquad \nabla \cdot u = 0$$

in the critical Fourier-$L^1$ scale $\mathcal{X}^s$ introduced by Lei and Lin
(*Comm. Pure Appl. Math.* 64 (2011), 1297–1304) on $\mathbb{R}^3$ and studied on
$\mathbb{T}^3 = (\mathbb{R} / 2\pi\mathbb{Z})^3$ by Ambrose, Lopes Filho, and Nussenzveig Lopes
(`arXiv:2205.12383`), Dascaliuc, Pham, and Thomann (*Trans. Amer. Math. Soc.* 377 (2024),
2335–2365), and Zhang and Liu (`arXiv:2612.05338v1`).

## Literature Progression

| Reference | Critical Bilinear Constant $C$ | Global Existence Radius $R_\mu$ in $\mathcal{X}^{-1}$ |
|---|---|---|
| Lei & Lin (2011); Ambrose et al. (`arXiv:2205.12383`) | $1$ | $\mu$ |
| Dascaliuc, Pham & Thomann (2024) | $\frac{1}{2} = 0.5$ | $2\,\mu$ |
| Zhang & Liu (`arXiv:2612.05338v1`, Dec 2026) | $\frac{2}{3\sqrt{3}} \approx 0.384900$ | $\frac{3\sqrt{3}}{2}\,\mu \approx 2.598076\,\mu$ |
| **This package (`SolenoidalTensorDuality`, `GlobalMildRegularity`)** | **$\frac{11}{32} = 0.34375$** (lower bound $\ge \frac{3}{25} + \frac{18}{25\sqrt{13}} > 0.31969$) | **$\frac{32}{11}\,\mu \approx 2.909091\,\mu$** ($+11.97\%$) |

## Main Results and Checked Scopes

1. **Negative Resolution of Zhang & Liu's `2 / (3 √3)` Integrated Optimality Question via Rank-1
   Solenoidal Tensor Duality** (`SolenoidalCertificateEngine.lean`, `SolenoidalCertificatePart1.lean`,
   `SolenoidalCertificatePart2.lean`, `SolenoidalCertificateSoundness.lean`,
   `SolenoidalTensorDuality.lean`):
   - Zhang and Liu (`arXiv:2612.05338v1`, Proposition 4) proved the sharp *single-pair* bound
     $H(p, q; a, b) \le \frac{2}{3\sqrt{3}} W(p, q)\|a\|_2 \|b\|_2$ (attained at $|p| = |q|$,
     $p \cdot q = 0$, $a \parallel q$, $b \parallel p$) and explicitly asked in §2 Remark and §3
     whether the integrated bilinear ratio
     $\|\mathcal{N}(u)\|_{\mathcal{X}^{-1}} / (\|u\|_{\mathcal{X}^{-1}} \|u\|_{\mathcal{X}^1})$
     can approach $C_* = \frac{2}{3\sqrt{3}}$.
   - Because two modes $(p, a)$ and $(q, b)$ achieve $C_*$ simultaneously only under mutually
     antisymmetric direction-polarization alignment, a single field $u$ cannot realize $C_*$ across
     all interacting pairs. Introducing the traceless symmetric $3 \times 3$ rank-1 dual tensor
     $$M(p, a)_{i,j} = \frac{9}{70}\!\left(\hat{p}_i \hat{p}_j - \frac{\delta_{ij}}{3}\right) - \frac{29}{100}\!\left(\operatorname{Re}(\hat{a}_i \overline{\hat{a}_j}) - \frac{\delta_{ij}}{3}\right)$$
     (`solenoidalDualTensor`), we prove the pointwise 4D solenoidal inequality
     $H(p, q; a, b) + \|a\|_2 \|b\|_2 \operatorname{Tr}(M(p, a) M(q, b)) \le \frac{11}{32} W(p, q) \|a\|_2 \|b\|_2$
     for all nonzero $p, q \in \mathbb{R}^3$ and $a, b \in \mathbb{C}^3$ with $p \cdot a = q \cdot b = 0$
     (`pointwise_solenoidal_duality_bound_11_32`), checked in the Lean kernel (`decide +kernel`,
     zero `native_decide`) via a 17,679-leaf exact `ℕ` branch-and-bound tree over
     $(t, u, \alpha, \beta) \in [0, 1] \times [0, 1] \times [0, \pi] \times [0, \pi]$ after $SO(3)$
     reduction and Hermitian phase synchronization.
   - Summing over $\mathbb{Z}^3 \setminus \{0\}$ and integrating over $\mathbb{R}^3$ drops the
     nonnegative Frobenius square $\sum_{i,j} (\dots)^2 \ge 0$ and establishes the sharp `11 / 32`
     critical Lei–Lin bilinear inequality on both $\mathbb{T}^3$
     (`torus_tsum_navierStokes_leiLin_bilinear_bound_11_32`) and $\mathbb{R}^3$
     (`r3_navierStokes_leiLin_bilinear_bound_11_32`), answering Zhang & Liu's open optimality
     question negatively (`eleven_div_32_lt_zhang_liu_constant`).

2. **Collision-Free Orthogonal Two-Arc Lacunary Lower Bound on $\mathbb{T}^3$**
   (`LacunaryTwoArcLowerBound.lean`, `two_arc_lacunary_lower_bound`):
   - Constructs an explicit finite-support, mean-zero, divergence-free, Hermitian
     reality-symmetric velocity family $u_{N, L}$ supported on two orthogonal base-4 lacunary
     lattice arcs $p_m = (3L, 4^m, 4^m)$ and $q_n = (4^{N+n}, 2L, 4^{N+n})$ ($L = N \cdot 4^{2N}$)
     whose output modes $\pm p_m \pm q_n$, $p_{m'} - p_m$, and $q_{n'} - q_n$ have zero additive
     collisions, proving
     $$C_{\mathrm{opt}}(\mathbb{T}^3) \ge \frac{3}{25} + \frac{18}{25\sqrt{13}} > \frac{31969}{100000}$$
     and pinning $C_{\mathrm{opt}}(\mathbb{T}^3) \in \left[\frac{3}{25} + \frac{18}{25\sqrt{13}}, \frac{11}{32}\right] \subset (0.31969, 0.34375]$.

3. **Unconditional Infinite-Dimensional Global Mild Regularity Below $R_\mu = \frac{32}{11}\mu$ on
   $\mathbb{T}^3$ and Explicit Supercritical-to-Zhang–Liu Witness** (`GlobalMildRegularity.lean`):
   - Proves global-in-time mild existence, uniqueness in $C([0, \infty); \mathcal{X}^0(\mathbb{T}^3))$
     (`torus_navierStokes_mild_unique`), persistence $u \in C([0, \infty); \mathcal{X}^1(\mathbb{T}^3))$,
     monotonic $\mathcal{X}^{-1}(\mathbb{T}^3)$ Lyapunov decay
     $\|u(t_2)\|_{\mathcal{X}^{-1}} + (\mu - \frac{11}{32}\|u_0\|_{\mathcal{X}^{-1}}) \int_{t_1}^{t_2} \|u(s)\|_{\mathcal{X}^1}\,ds \le \|u(t_1)\|_{\mathcal{X}^{-1}}$,
     global $L^1(0, \infty; \mathcal{X}^1(\mathbb{T}^3))$ viscous dissipation, and uniform global
     $\mathcal{X}^0(\mathbb{T}^3)$ bounds whenever $\|u_0\|_{\mathcal{X}^{-1}(\mathbb{T}^3)} < \frac{32}{11}\mu$
     (`torus_navierStokes_global_mild_existence_32_11`).
   - Constructs `beyondZhangLiuVelocity μ` on $\{(\pm 1, 0, 0), (0, \pm 1, 0)\}$ with
     $\|u_0\|_{\mathcal{X}^{-1}(\mathbb{T}^3)} = \frac{14}{5}\mu = 2.8\,\mu \in (\frac{3\sqrt{3}}{2}\mu, \frac{32}{11}\mu)$
     and nonvanishing convective nonlinearity
     $\mathcal{N}_{\mathbb{T}^3}(u_0)_{(1, 1, 0), 2} = -i \left(\frac{7}{10}\mu\right)^2 \neq 0$
     (`torus_navierStokes_beyond_zhang_liu_witness`).

Global mild regularity for arbitrarily large initial data in $\mathcal{X}^1(\mathbb{T}^3)$ remains
open (`NavierStokesGlobalMildRegularityArbitraryLeiLinDataQuestion` in `Questions.lean`).
