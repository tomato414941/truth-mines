# Pure 4D Einstein Vacuum Counterexample to the Future-Only Outermost-MOTS Penrose Inequality

## Problem Statement & External Context

In a 3-dimensional asymptotically flat initial data set $(\Sigma, g, k)$ with ADM mass $m_{\mathrm{ADM}}$ and future outer trapped region $T_\Sigma^+$ (the union of interior regions of all bounding closed $2$-surfaces $S$ with non-positive future outer null expansion $\theta_+(S) = H_g + \operatorname{tr}_{S,g} k \le 0$), two distinct area functionals arise in initial-data formulations of the spacetime Penrose inequality:

1. **Minimum enclosing area ($A_{\min}$ formulation)**:
   $$m_{\mathrm{ADM}} \ge \sqrt{\frac{A_{\min}(\partial T_\Sigma^+)}{16\pi}},$$
   where $A_{\min}(\partial T_\Sigma^+)$ is the infimum of areas of closed surfaces enclosing $\partial T_\Sigma^+$ (Marc Mars, *Class. Quantum Grav.* **26** (2009), 193001, `arXiv:0906.5566`, §3 eq. (22); settled under the dominant energy condition in `solved-problems.md`, entry `260`).
2. **Future-only outermost-MOTS (apparent-horizon) area formulation** (without an exterior minimal-area enclosure):
   $$m_{\mathrm{ADM}} \ge \sqrt{\frac{|\partial T_\Sigma^+|_g}{16\pi}} \qquad \text{(equivalently } m_{\mathrm{ADM}} \ge \sqrt{\frac{|\Sigma_H|_g}{16\pi}} \text{ for the outermost future MOTS } \Sigma_H = \partial T_\Sigma^+ \text{)},$$
   discussed in Mars (*Class. Quantum Grav.* **26** (2009), 193001, §3 eq. (23), p. 13):
   - **Ishai Ben-Dov** (*Phys. Rev. D* **70** (2004), 124031, `arXiv:gr-qc/0408066`, eq. (4)) constructed a **non-vacuum** spherically symmetric counterexample to $|\partial T_\Sigma^+|_g \le 16\pi m_{\mathrm{ADM}}^2$ by gluing two closed dust-filled FLRW matter shells ($\rho_{\mathrm{matter}} > 0$) to an intermediate Kruskal vacuum region. By Birkhoff's theorem, **no spherically symmetric vacuum counterexample can exist**: every spherically symmetric 4D Einstein vacuum initial data set is locally a slice of Kruskal/Schwarzschild, on which $|\partial T_\Sigma^+|_g = 16\pi m_{\mathrm{ADM}}^2$ holds identically.
   - **Janusz Karkowski and Edward Malec** (*Acta Phys. Pol. B* **36** (2005), 59–73, `arXiv:gr-qc/0412100`, Abstract, §III, & §VIII) numerically tested non-spherical **vacuum** Bowen–York and Dain–Friedrich initial data sets and reported that $|\Sigma_H|_g \le 16\pi m_{\mathrm{ADM}}^2$ held across all tested vacuum configurations, breaking down in their tests only when matter violated the dominant energy condition.
   - **Distinction from MITS-excluding and single-ended formulations**: Formulations that exclude *both* enclosing future MOTS ($\theta_+ = H_g + \operatorname{tr}_{S,g} k = 0$) and enclosing future MITS / past MOTS ($H_g - \operatorname{tr}_{S,g} k = 0$) in the exterior (see Armando J. Cabrera Pacheco and Markus Wolff, *J. Math. Phys.* **65** (2024), 072501, `arXiv:2310.13547`, §3 eq. (19), and Mars 2009 §3 eq. (25) for $\partial(T_\Sigma^+ \cup T_\Sigma^-)$), or that restrict to a single asymptotically flat end without an inner asymptotically flat end behind the horizon (Da Xu, `arXiv:2512.04137v5`, Assumption 2.10), impose strictly stronger topological or past-trapping hypotheses. In our pure-vacuum two-ended construction, $\operatorname{tr}_{\Sigma_H, g} k > 0$ on $\Sigma_H$ forces $H_g - \operatorname{tr}_{\Sigma_H, g} k < 0$, while large exterior coordinate spheres have $H_g - \operatorname{tr}_S k > 0$; thus an intervening past-MOTS / MITS ($H_g - \operatorname{tr}_S k = 0$) necessarily lies outside $\Sigma_H$, showing precisely why excluding only enclosing future MOTS fails to rescue $|\partial T_\Sigma^+|_g \le 16\pi m_{\mathrm{ADM}}^2$ even in **pure 4D Einstein vacuum** with $P_{\mathrm{ADM}} = 0$, strict Andersson–Mars–Simon MOTS stability ($\lambda_1(L_{\Sigma_H}) > 0$), and pointwise favorable trace $\operatorname{tr}_{\Sigma_H, g} k > 0$.

This package constructs an explicit, smooth ($C^\infty$), geodesically complete, two-ended asymptotically flat **pure 3D Einstein vacuum** initial data set $(\mathbb{R}^3 \setminus \{0\}, g, k)$ ($R_g + (\operatorname{tr}_g k)^2 - |k|_g^2 = 0$, $\operatorname{div}_g k - d(\operatorname{tr}_g k) = 0$ everywhere on $\mathbb{R}^3 \setminus \{0\}$, $P_{\mathrm{ADM}} = 0$, $m_{\mathrm{ADM}} = E_{\mathrm{ADM}} > 0$) whose outermost future MOTS $S_H = \partial T_\Sigma^+$ satisfies $\operatorname{tr}_{S_H, g} k > 0$ and $H_g - \operatorname{tr}_{S_H, g} k < 0$ pointwise everywhere on $S_H$ and **strictly violates** $|S_H|_g \le 16\pi m_{\mathrm{ADM}}^2$:
$$|S_H|_g > 16\pi m_{\mathrm{ADM}}^2 \qquad \left(\text{radial-projection shell bound } \frac{|S_H|_g}{16\pi m_{\mathrm{ADM}}^2} \ge 1.0477 > 1,\quad \text{exact MOTS ratio } \approx 1.060473 > 1\right),$$
while $A_{\min}(S_H) \le 4\pi r(0)^2 = \frac{9\pi}{100} \ll 16\pi m_{\mathrm{ADM}}^2$ remains strictly consistent with the minimum-enclosing-area Penrose inequality.

## Complete 5-State Pure-Vacuum ODE, Rational Parameters, and Quantitative Mass Budget

1. **Metric and 6-term axisymmetric extrinsic curvature**:
   - Spatial 3-metric $g = d\rho^2 + r(\rho)^2 (d\theta^2 + \sin^2\theta\, d\varphi^2)$ on $\mathbb{R} \times S^2$, pulled back to globally conformally flat isotropic Cartesian coordinates $x = u(\rho)\omega \in \mathbb{R}^3 \setminus \{0\}$ via $u'(\rho)/u(\rho) = 1/r(\rho)$ ($u(0) = 1$, $g_{ij}(x) = (r(\rho)/u(\rho))^2 \delta_{ij}$, eliminating logarithmic radial terms at both ends).
   - Orthonormal spherical components of $k$ ($\cos\theta = x_3 / \|x\|$):
     $$k_{\rho\rho} = a_0 + a_2 \cos^2\theta,\quad k_{\rho\theta} = b \sin\theta\cos\theta,\quad k_{\theta\theta} = c_0 + c_2 \cos^2\theta,\quad k_{\varphi\varphi} = d_0 + (c_0 + c_2 - d_0)\cos^2\theta,$$
     parameterized by $(q_0, d, B, S)$ via $b = B d$, $s = S d$, $c_0 = \frac{q_0 + s}{2}$, $d_0 = \frac{q_0 - s}{2}$, $c_2 = \frac{d - s}{2}$, $A_2 = \frac{S^2 - 4 B^2 - 1}{4}$, $a_2 = A_2 d$, and $a_0 = (-A_2 - \frac{1}{2}) q_0 + (B^2 - \frac{1}{2} S^2) d$. With this algebraic closure, $(\operatorname{tr}_g k)^2 - |k|_g^2$ is **identically independent of latitude $\theta$**:
     $$(\operatorname{tr}_g k)^2 - |k|_g^2 = J_0(\rho) := 2 B^2 q_0 (q_0 + d) - \frac{1}{2} S^2 (q_0 + d)^2.$$
2. **Exact 5-state polynomial evolution system** on $\rho \in \mathbb{R}$:
   $$\begin{aligned}
   r'' &= \frac{1 - (r')^2}{2 r} + \frac{r}{4} J_0, \\
   d'  &= \frac{d}{r}\left(\left(-2 B^2 + \frac{1}{2} S^2 - \frac{3}{2}\right) r' + 3 B\right), \\
   q_0' &= \frac{(2 a_0 - q_0) r' - B d}{r}, \\
   B'  &= \frac{1}{r}\left(\left(2 B^3 - \frac{1}{2} B S^2 - \frac{3}{2} B\right) r' - B^2 - \frac{1}{2} S^2 - 2 S - \frac{1}{2}\right).
   \end{aligned}$$
3. **Exact rational initial data at $\rho = 0$ and smooth rational control $S(\rho, B)$**:
   - Initial state at the minimal neck $\rho = 0$:
     $$(r(0),\, r'(0),\, d(0),\, q_0(0),\, B(0)) = \left(\frac{3}{20},\, 0,\, 5,\, 15,\, -\frac{1}{2}\right).$$
   - Using $\tau := \text{Real.smoothTransition}$, define the $C^\infty$ control $S(\rho, B)$ with pure rational coefficients:
     $$\begin{aligned}
     g_{\mathrm{neg}}(B) &= \tau\!\left(\frac{-11/10 - B}{7/20}\right), \qquad w_{\mathrm{out}}(B) = \tau\!\left(\frac{-7/4 - B}{9/20}\right), \qquad w_{\mathrm{in}}(B) = \tau\!\left(\frac{B - 3/2}{9/20}\right), \\
     s_{\mathrm{out}}(B) &= g_{\mathrm{neg}}(B)\left((1 - w_{\mathrm{out}}(B))\left(-\frac{9}{5} B\right) + w_{\mathrm{out}}(B)\left(-\frac{139}{25} + \frac{14}{5}\left(B + \frac{5}{2}\right)\right)\right), \\
     s_{\mathrm{in}}(\rho, B) &= \tau\!\left(\frac{-\rho - 7/50}{2/25}\right)\left((1 - w_{\mathrm{in}}(B))\frac{13}{10} + w_{\mathrm{in}}(B)\left(-\frac{139}{25} - \frac{14}{5}\left(B - \frac{5}{2}\right)\right)\right), \\
     S(\rho, B) &= \left(1 - \tau\!\left(\frac{-\rho - 1/50}{1/25}\right)\right) s_{\mathrm{out}}(B) + s_{\mathrm{in}}(\rho, B).
     \end{aligned}$$
   - As $\rho \to \pm\infty$ ($r' \to \pm 1$), $B(\rho) \to \mp B_*$ ($B_* \approx 2.483370$), yielding $d(\rho) = O(|\rho|^{-6.085})$ and $q_0(\rho) = O(|\rho|^{-4.364})$ at both ends ($k_{ij} = O(\|x\|^{-4.364})$, implying $P_{\mathrm{ADM}} = 0$ and standard $\tau = 1$ asymptotic flatness).
4. **Quasi-local Hawking-mass identity and asymmetric drain budget**:
   - The modified Hawking mass $M(\rho) := \frac{r}{2}\left(1 - (r')^2 + \frac{r^2}{4}\left(q_0 + \frac{d}{3}\right)^2\right)$ satisfies the exact identity
     $$M'(\rho) = \frac{(2 B^2 + S^2)\, d^2\, r^2\, r'(\rho)}{18}.$$
   - Because $B(0) = -1/2 < 0$ breaks $\rho \leftrightarrow -\rho$ symmetry at the minimal neck $r'(0) = 0$ via $d'/d = 3 B / r = -10 < 0$:
     - At $\rho = 0$: $M(0) = \frac{123}{640} = 0.1921875$ ($2 M(0) = \frac{123}{320} = 0.384375$).
     - For $\rho > 0$ ($r' > 0$): $d(\rho)$ decays immediately while $S = 0$ until $B \le -11/10$, so the total outer mass gain is $\int_0^\infty M'(\rho)\, d\rho \approx 0.0005519 < 0.0018$, giving $m_{\mathrm{ADM}} \approx 0.1927394$ and $2 m_{\mathrm{ADM}} \approx 0.3854788 < \frac{97}{250} = 0.388$.
     - For $\rho < 0$ ($r' < 0$): $d(\rho)$ is initially amplified as $\rho$ decreases from $0$ while $B(\rho)$ crosses $-1/2 \to +3/2$, draining $\int_{-0.406}^0 (-M'(\rho))\, d\rho \approx 0.0063 > 0.005$ (over $11\times$ the outer mass gain), and then decays to $d \approx 0.061$ on the spherical barrier shell $[\rho_1, \rho_2] = [-83/200, -203/500] = [-0.415, -0.406]$, where $r_{\min}([\rho_1, \rho_2]) \approx 0.39458 > \frac{98}{250} = 0.392 > \frac{97}{250} > 2 m_{\mathrm{ADM}}$.
5. **Axisymmetric MOTS profile and shifted-leaf barrier across all arbitrary $C^2$ bounding surfaces**:
   - In $u = \cos\theta = x_3 / \|x\| \in [-1, 1]$, the Sturm–Liouville shooting ODE $\frac{d}{du}((1 - u^2)\dot{f}_0) = -G(u, f_0, \dot{f}_0)$ has a unique even $C^\infty$ solution $f_0(u) \in (-83/200, -203/500)$ ($\approx [-0.409575, -0.408252]$) solving $\theta_+(S_H) = 0$ with $\operatorname{tr}_{S_H, g} k \in [3.318, 3.345] > 0$ and $H_g - \operatorname{tr}_{S_H, g} k \in [-6.689, -6.637] < 0$.
   - The shifted-leaf foliation $\Sigma_c = \{\rho(\|x\|) - f_0(x_3 / \|x\|) = c\}_{c \in \mathbb{R}}$ satisfies $\partial_c \theta_+(\Sigma_c)|_{c=0} \in [+6.06, +6.86] > 0$, $\theta_+(\Sigma_c) < 0$ everywhere for all $c < 0$, and $\theta_+(\Sigma_c) > 0$ everywhere for all $c > 0$. Elementary second-derivative comparison at $c_{\max} = \max_{x \in S} S_H.\text{definingFn}(x)$ proves `IsOutermostFutureMOTSP3 g k S_H` across *all* arbitrary $C^2$ `BoundingSurfaceP3`, while radial projection onto `Metric.sphere 0 u_1` proves $|S_H|_g \ge 4\pi r_{\min}^2 > 16\pi m_{\mathrm{ADM}}^2$.

## Module Structure

1. **`Defs.lean`**: Coordinate-free definitions of `IsCompleteTwoEndedAFVacuumData3`, `BoundingSurfaceP3`, `riemannianSurfaceAreaP3` (against 2D Euclidean Hausdorff measure `μHE[2]`), `futureOuterTrappedRegionP3`, and `IsOutermostFutureMOTSP3`.
2. **`SphereMeasure.lean`**: Proof that `μHE[2] (Metric.sphere (0 : Vec3) R) = ENNReal.ofReal (4 * π * R²)` and radial-projection area lower bound `4 * π * r_min² ≤ riemannianSurfaceAreaP3 g S` for arbitrary `BoundingSurfaceP3` in a conformal shell, plus second-derivative maximum-principle comparison for `futureOuterExpansion3`.
3. **`SchwarzschildCalibration.lean`**: Complete proof (`0 sorry`) of `schwarzschild_isotropic_saturates_apparent_horizon_penrose` including `S_throat.carrier = Metric.sphere 0 (m / 2)`.
4. **`AxisymmetricVacuumODE.lean` & `ODEIntervalEnclosure.lean`**: Global 5-state ODE solution, Cartesian isotropic lift satisfying `SatisfiesVacuumConstraints3 g k puncturedSpace3`, Hawking-mass identity, rational interval enclosure on `[-1, 1]`, and invariant-tube tail bounds establishing $2 m_{\mathrm{ADM}} < 97/250 < 98/250 < r_{\min}([-83/200, -203/500])$.
5. **`OutermostMOTSFoliation.lean` & `Main.lean`**: Smooth axisymmetric MOTS construction, shifted-leaf foliation barrier `IsOutermostFutureMOTSP3 g k S_H`, and `0 sorry` proofs of all headline theorems.
