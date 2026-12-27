# Ovals Problem Lower Bound (Pointwise Weight Constant)

Exact rational dual and primal certificate for the relaxed length-profile infimum $W = \inf_L W(L) \in [0.9622182822, 0.9622184991]$ improving over the Hölder constant in the ovals problem lower bound.

## Mathematical formulation

Here $W$ denotes the infimum of the normalized energy functional $W(L)$ over symmetric monotone length profiles $L$ on $(0, \pi)$ with $L(\pi - t) = L(t)$ and closure normalization:

- **Dual lower bound (`dual_lower_bound`)**: For cutoff angles $0 < t_1 < t_2 < \pi/2$, the piecewise dual multiplier gives rational enclosures $K(t_1, t_2)$ and $m(t_1, t_2)$ such that $W(L) \ge 4 K(t_1, t_2)^3 / (\pi \max(1, m(t_1, t_2))^2)$ for every admissible length profile $L$.
- **Primal upper bound (`primal_upper_bound`)**: Setting $r = \sin(t_1)^{1/3}$ with $\sin(t_2) \le 8 \sin(t_1)$, the explicit piecewise length profile $L(t) = C r$ on $(0, t_1]$, $C \sin(t)^{1/3}$ on $(t_1, t_2)$, and $2 C r$ on $[t_2, \pi/2]$ (continued by $L(\pi - t) = L(t)$ and normalized so $C r \le 2\pi/3$) certifies $W \le W(L) \le 0.9622184991$.

## Files

- `certify_pointwise_weight.py` — self-contained exact-rational (`fractions.Fraction`) verifier computing the certified dual lower bound, primal length-profile upper bound, and gain over the Hölder constant.
- `manifest.toml` — declarative verification manifest.

## Verification

Run through the repository certificate runner:

```bash
python3 -E -B -O tools/verify_certificates.py certificates/ovals-problem-lower-bound --tier all
```
