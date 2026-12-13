"""Exact check of certificates that the relaxed system of moment_model.py has no solution.

A certificate at one point (x, t) is a set of multipliers: a symmetric matrix Z_k for every
positive semidefinite block G_k(v), a number nu_j >= 0 for every inequality a_j(v) >= 0 and a
number mu_l for every equation e_l(v) = 0, such that

    sum_k <Z_k, G_k(v)> + sum_j nu_j a_j(v) + sum_l mu_l e_l(v)  =  -kappa     for all v,

with every Z_k positive definite and kappa > 0.  The left side is nonnegative at a solution, so
there is none.

Every coefficient of the system is affine in x when t is affine in x.  A pair of certificates,
one at each end of an interval of x, that share the multiplier of every constraint whose
coefficients change with x therefore proves the same for every x of the interval: with the
multipliers interpolated linearly, the left side is affine in x, and it equals -kappa_lo and
-kappa_hi at the two ends.

Everything here is exact rational arithmetic on fractions.Fraction.
"""
from pathlib import Path
import sys

_CORE_DIR = str(Path(__file__).resolve().parents[2] / "TruthMines" / "Core")
if _CORE_DIR not in sys.path:
    sys.path.insert(0, _CORE_DIR)

from bnb_certificates import (  # noqa: E402
    Rejected,
    check_sdp_farkas_point,
    is_positive_definite,
    linear_combination,
    require,
)
from moment_model import ONE


def combination(system, cert):
    """The affine form  sum <Z_k, G_k> + sum nu_j a_j + sum mu_l e_l  as a dict."""
    return linear_combination(system, cert)


def check_point(system, cert):
    """Return kappa > 0 if cert is a certificate for the system, else raise Rejected."""
    return check_sdp_farkas_point(system, cert, ONE)


def check_pair(model, al, bb, x_lo, x_hi, t_lo, t_hi, cell, pair):
    """Exact check that the pair proves: no domain with lambda2/lambda1 = x in [x_lo, x_hi],
    lambda3/lambda1 >= t(x) (t affine with t(x_lo) = t_lo, t_hi) has (p, m, c) in the
    cell.  Returns (kappa_lo, kappa_hi); raises Rejected otherwise."""
    require(len(cell) == 6, 'a cell has six bounds')
    p_lo, p_hi, m_lo, m_hi, c_lo, c_hi = cell
    require(x_lo < x_hi or (x_lo == x_hi and t_lo == t_hi), 'the interval of x is not valid')
    require(t_lo > x_lo > 1 and t_hi > x_hi, 't must exceed x, and x must exceed 1')
    require(al[0] > 0 and al[1] >= 0 and bb[0] > 0 and bb[1] >= 0, 'weights of the wrong sign')
    require(m_lo <= m_hi and c_lo <= c_hi and (p_hi is None or p_lo <= p_hi), 'empty cell')
    lo, hi = pair
    system_lo = model.system(al, bb, x_lo, t_lo, cell)
    system_hi = model.system(al, bb, x_hi, t_hi, cell)
    k_lo, k_hi = check_point(system_lo, lo), check_point(system_hi, hi)
    (psd_lo, eq_lo, ineq_lo), (psd_hi, eq_hi, ineq_hi) = system_lo, system_hi
    for block_lo, block_hi, z_lo, z_hi in zip(psd_lo, psd_hi, lo['Z'], hi['Z']):
        n = len(block_lo)
        for i in range(n):
            for j in range(n):
                require(block_lo[i][j] == block_hi[i][j] or z_lo[i][j] == z_hi[i][j], 'shared entry differs')
    for name in ineq_lo:
        require(ineq_lo[name] == ineq_hi[name] or lo['nu'][name] == hi['nu'][name], 'shared multiplier differs')
    for form_lo, form_hi, mu_lo, mu_hi in zip(eq_lo, eq_hi, lo['mu'], hi['mu']):
        require(form_lo == form_hi or mu_lo == mu_hi, 'shared multiplier differs')
    return k_lo, k_hi
