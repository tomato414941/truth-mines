"""Exact check of the upper bounds on lambda_2/lambda_1 for the buckling problem and the clamped
plate on every nonempty bounded open set of the plane.  Standard library only.

usage: python3 verify_bounds.py certificates.json[.gz]

The file holds, for each problem, lam1, the bound t, and cells: intervals lo <= kappa <= hi of the
number kappa of ratio_system.py, the first with no lo and the last with no hi, each with a
certificate that the system of that cell has no solution.  If lambda_2 > t lambda_1 held on some
set, the moments of its first eigenfunction would solve the system of the cell that contains its
kappa.  So lambda_2 <= t lambda_1 on every set.
"""
from pathlib import Path
import sys

_CORE_DIR = str(Path(__file__).resolve().parents[2] / "TruthMines" / "Core")
if _CORE_DIR not in sys.path:
    sys.path.insert(0, _CORE_DIR)

from bnb_certificates import (  # noqa: E402
    load_strict_json,
    parse_exact_rational,
    verify_full_line_cover,
)
from exact_check import Rejected, check_point, require
from ratio_system import KINDS, Model


def rational(text):
    """A fraction from its exact decimal text; a JSON number would have been rounded on reading."""
    return parse_exact_rational(text)


def load(path):
    """Read the file.  A JSON number anywhere, or an object that repeats a key, is rejected."""
    return load_strict_json(path)


def symmetric(rows, n):
    """A symmetric matrix from the rows of its lower triangle."""
    require(isinstance(rows, list) and len(rows) == n, 'a multiplier has the wrong size')
    for i, row in enumerate(rows):
        require(isinstance(row, list) and len(row) == i + 1, 'a multiplier has the wrong shape')
    low = [[rational(v) for v in row] for row in rows]
    return [[low[max(i, j)][min(i, j)] for j in range(n)] for i in range(n)]


def end(text):
    return None if text is None else rational(text)


def check_cell(models, t, cell):
    """Check the certificate of one cell; return its ends (lo, hi)."""
    require(isinstance(cell, dict) and set(cell) == {'lo', 'hi', 'Z', 'nu', 'mu'},
            'a cell is an object with the keys lo, hi, Z, nu, mu')
    lo, hi = end(cell['lo']), end(cell['hi'])
    require(lo is not None or hi is not None, 'a cell needs an end')
    two_ends = lo is not None and hi is not None
    require(not two_ends or lo < hi, 'an empty cell')
    psd, eq, ineq = system = models[two_ends].system(t, lo, hi)
    z, nu, mu = cell['Z'], cell['nu'], cell['mu']
    require(isinstance(z, list) and len(z) == len(psd), 'wrong number of matrix multipliers')
    require(isinstance(nu, dict) and isinstance(mu, list), 'multipliers missing')
    cert = {'Z': [symmetric(rows, len(block)) for rows, block in zip(z, psd)],
            'nu': {name: rational(v) for name, v in nu.items()}, 'mu': [rational(v) for v in mu]}
    check_point(system, cert)
    return lo, hi


def require_cover(ends):
    """Reject unless the closed cells (lo, hi), None for a missing end, cover the real line."""
    verify_full_line_cover(ends)


def bound(kind, data):
    """Check all cells of one problem and that they cover every value of kappa; return t."""
    require(isinstance(data, dict) and set(data) == {'lam1', 't', 'cells'},
            'the data of a problem are an object with the keys lam1, t, cells')
    lam1, t = rational(data['lam1']), rational(data['t'])
    require(lam1 > 0 and t > 1, 'lam1 must be positive and t must exceed 1')
    models = {False: Model(kind, lam1, 1), True: Model(kind, lam1, 2)}
    cells = data['cells']
    require(isinstance(cells, list) and cells, 'no cells')
    require_cover([check_cell(models, t, cell) for cell in cells])
    return t


def main(path):
    data = load(path)
    require(isinstance(data, dict) and set(data) == set(KINDS), 'the file must hold both problems')
    for kind in KINDS:
        t = bound(kind, data[kind])
        print('%s: %d cells checked' % (kind, len(data[kind]['cells'])))
        print('%s: lambda_2/lambda_1 <= %s = %.6f on every nonempty bounded open set of the plane' % (kind, t, float(t)))


if __name__ == '__main__':
    if len(sys.argv) > 2:
        sys.exit(__doc__)
    cert_arg = (
        sys.argv[1]
        if len(sys.argv) == 2
        else str(Path(__file__).resolve().with_name('certificates.json.gz'))
    )
    try:
        main(cert_arg)
    except Rejected as err:
        sys.exit('REJECTED: %s' % err)
