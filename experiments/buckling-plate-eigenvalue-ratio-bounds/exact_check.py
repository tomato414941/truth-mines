"""Exact check of a certificate that a system of linear matrix inequalities has no solution.

A system is (psd, eq, ineq): matrices G_k(v) that must be positive semidefinite, forms e_l(v)
that must vanish, and forms a_j(v) that must be nonnegative, all linear in unknown numbers v and
in the constant ONE = 1.  A certificate is a set of multipliers: a symmetric positive definite
matrix Z_k for every G_k, a number nu_j >= 0 for every a_j and a number mu_l for every e_l, with

    sum_k <Z_k, G_k(v)> + sum_j nu_j a_j(v) + sum_l mu_l e_l(v)  =  -c * ONE     for all v

and c > 0.  The left side is nonnegative at a solution, so there is none.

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
from moment_forms import ONE


def combination(system, cert):
    """The form  sum <Z_k, G_k> + sum nu_j a_j + sum mu_l e_l  as a dict."""
    return linear_combination(system, cert)


def check_point(system, cert):
    """Return the constant c > 0 if cert is a certificate for the system, else raise Rejected."""
    return check_sdp_farkas_point(system, cert, ONE)
