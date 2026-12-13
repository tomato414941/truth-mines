"""Shared pure-Python exact branch-and-bound, SDP-Farkas, interval-cover, Pareto-chain,
and PTree radix-tree certificate primitives for `experiments/` verifiers and Lean 4 emitters.

Uses Python standard library only (`fractions`, `gzip`, `json`, `pathlib`, `re`, `typing`)
and raises `Rejected` (a subclass of both `ValueError` and `RuntimeError`) on every failed
check so verification remains active under `python3 -E -B -O` with zero `assert` statements.
"""
from __future__ import annotations

from fractions import Fraction
import gzip
import json
from pathlib import Path
import re
from typing import Any, Callable, Dict, Hashable, Iterable, List, Mapping, Optional, Sequence, Tuple, TypeVar

_T = TypeVar("_T")

_EXACT_RATIONAL_RE = re.compile(r"-?[0-9]+(/[0-9]+)?\Z")


class Rejected(ValueError, RuntimeError):
    """Certificate verification error (catches as Rejected, ValueError, or RuntimeError)."""


def require(condition: bool, reason: str) -> None:
    """Enforce `condition` under `python3 -O` without `assert`."""
    if not condition:
        raise Rejected(reason)


def parse_exact_rational(text: Any) -> Fraction:
    """Parse an exact integer or rational string (`"-12/5"`, `"7"`) into `Fraction`,
    rejecting JSON floats/ints and zero denominators."""
    require(
        isinstance(text, str) and _EXACT_RATIONAL_RE.match(text) is not None,
        f"not an exact rational string: {text!r}",
    )
    num_str, _, den_str = text.partition("/")
    den = int(den_str) if den_str else 1
    require(den != 0, f"zero denominator in rational string: {text!r}")
    return Fraction(int(num_str), den)


def _reject_json_number(text: str) -> Any:
    raise Rejected(f"a JSON number, {text}: every number must be a string")


def _reject_repeated_json_key(pairs: Sequence[Tuple[str, Any]]) -> Dict[str, Any]:
    out = dict(pairs)
    require(len(out) == len(pairs), "a JSON object repeats a key")
    return out


def load_strict_json(path: str | Path) -> Any:
    """Load JSON (or `.gz` JSON) while rejecting any unquoted numeric/constant literal
    and any repeated object key."""
    p = str(path)
    opener = gzip.open if p.endswith(".gz") else open
    with opener(p, "rt", encoding="utf-8") as fh:
        return json.load(
            fh,
            parse_float=_reject_json_number,
            parse_int=_reject_json_number,
            parse_constant=_reject_json_number,
            object_pairs_hook=_reject_repeated_json_key,
        )


def is_positive_definite(rows: Sequence[Sequence[Fraction]]) -> bool:
    """Exact pivotless Gaussian-elimination positive-definiteness check over `Fraction`."""
    a = [list(r) for r in rows]
    n = len(a)
    for k in range(n):
        if not (a[k][k] > 0):
            return False
        piv = a[k][k]
        for i in range(k + 1, n):
            if a[i][k] != 0:
                factor = a[i][k] / piv
                for j in range(k, n):
                    a[i][j] -= factor * a[k][j]
    return True


def linear_combination(
    system: Tuple[
        Sequence[Sequence[Mapping[Hashable, Fraction]]],
        Sequence[Mapping[Hashable, Fraction]],
        Mapping[str, Mapping[Hashable, Fraction]],
    ],
    cert: Mapping[str, Any],
) -> Dict[Hashable, Fraction]:
    """Compute `sum_k <Z_k, G_k> + sum_j nu_j a_j + sum_l mu_l e_l` in exact arithmetic."""
    psd, eq, ineq = system
    out: Dict[Hashable, Fraction] = {}

    def accumulate(weight: Fraction, form: Mapping[Hashable, Fraction]) -> None:
        if weight != 0:
            for key, coef in form.items():
                out[key] = out.get(key, Fraction(0)) + weight * coef

    for block, z in zip(psd, cert["Z"]):
        n = len(block)
        for i in range(n):
            for j in range(n):
                accumulate(z[i][j], block[i][j])
    for name, form in ineq.items():
        accumulate(cert["nu"][name], form)
    for form, mu in zip(eq, cert["mu"]):
        accumulate(mu, form)
    return out


def check_sdp_farkas_point(
    system: Tuple[
        Sequence[Sequence[Mapping[Hashable, Fraction]]],
        Sequence[Mapping[Hashable, Fraction]],
        Mapping[str, Mapping[Hashable, Fraction]],
    ],
    cert: Mapping[str, Any],
    one_key: Hashable,
) -> Fraction:
    """Verify an exact SDP-Farkas infeasibility witness at one point and return `kappa > 0`."""
    psd, eq, ineq = system
    require(
        len(cert["Z"]) == len(psd) and len(cert["mu"]) == len(eq),
        "wrong number of multipliers",
    )
    require(set(cert["nu"]) == set(ineq), "wrong set of inequality multipliers")
    for block, z in zip(psd, cert["Z"]):
        n = len(block)
        require(len(z) == n and all(len(row) == n for row in z), "Z has the wrong size")
        require(
            all(z[i][j] == z[j][i] for i in range(n) for j in range(i)),
            "Z not symmetric",
        )
        require(is_positive_definite(z), "Z not positive definite")
    require(all(v >= 0 for v in cert["nu"].values()), "negative multiplier")
    total = linear_combination(system, cert)
    require(
        all(v == 0 for k, v in total.items() if k != one_key),
        "the combination depends on free variables",
    )
    kappa = -total.get(one_key, Fraction(0))
    require(kappa > 0, "the constant is not negative")
    return kappa


def verify_full_line_cover(
    ends: Sequence[Tuple[Optional[Fraction], Optional[Fraction]]],
) -> None:
    """Reject unless closed intervals `(lo, hi)` (`None` for `-inf` or `+inf`) cover `(-inf, +inf)`."""
    low = [hi for lo, hi in ends if lo is None and hi is not None]
    require(bool(low), "no cell without a lower end")
    reach = max(low)
    bounded_or_upper = sorted(
        ((lo, hi) for lo, hi in ends if lo is not None),
        key=lambda cell: cell[0],
    )
    for lo, hi in bounded_or_upper:
        require(lo <= reach, f"the cells leave a gap above {reach}")
        if hi is None:
            return
        reach = max(reach, hi)
    raise Rejected("no cell without an upper end")


def verify_contiguous_interval_chain(
    cells: Sequence[_T],
    lo_fn: Callable[[_T], Any],
    hi_fn: Callable[[_T], Any],
    start: Any,
    end: Any,
    *,
    allow_exceed_end: bool = False,
) -> None:
    """Verify that `cells` forms a non-empty strictly advancing abutting chain `[start, end]`."""
    require(len(cells) > 0, "empty interval chain")
    cur = start
    for idx, cell in enumerate(cells):
        lo = lo_fn(cell)
        hi = hi_fn(cell)
        require(lo == cur, f"interval chain gap/overlap at index {idx}: {lo} != {cur}")
        require(lo < hi, f"non-positive interval length at index {idx}: {lo} >= {hi}")
        cur = hi
    if allow_exceed_end:
        require(cur >= end, f"interval chain stops at {cur} before {end}")
    else:
        require(cur == end, f"interval chain ends at {cur}, expected {end}")


def verify_monotone_pareto_chain(
    cells: Sequence[_T],
    lo_fn: Callable[[_T], int],
    hi_fn: Callable[[_T], int],
    ub_fn: Callable[[_T], int],
    start: int,
    end: int,
    init_ub: int,
    tail_floor: int,
) -> List[int]:
    """Verify a contiguous non-increasing Pareto upper-bound chain on `[start, end]`
    terminating at or above `tail_floor`, returning the verified per-cell upper bounds."""
    verify_contiguous_interval_chain(cells, lo_fn, hi_fn, start, end)
    prev_ub = init_ub
    ubs: List[int] = []
    for idx, cell in enumerate(cells):
        ub = ub_fn(cell)
        require(
            ub <= prev_ub,
            f"monotone Pareto upper-bound violation at index {idx}: {ub} > {prev_ub}",
        )
        prev_ub = ub
        ubs.append(ub)
    require(
        prev_ub >= tail_floor,
        f"monotone Pareto chain endpoint {prev_ub} below tail floor {tail_floor}",
    )
    return ubs


def pack_radix_slots(values: Sequence[int], slots_per_leaf: int, radix: int) -> List[int]:
    """Pack non-negative integers `< radix` into fixed-radix chunks of `slots_per_leaf` slots."""
    require(slots_per_leaf >= 1 and radix >= 2, "invalid slots_per_leaf or radix")
    leaves: List[int] = []
    for base in range(0, len(values), slots_per_leaf):
        acc = 0
        mult = 1
        for val in values[base : base + slots_per_leaf]:
            require(0 <= val < radix, f"slot value {val} out of [0, {radix})")
            acc += val * mult
            mult *= radix
        leaves.append(acc)
    return leaves if leaves else [0]


def unpack_radix_slot(
    leaves: Sequence[int], slots_per_leaf: int, radix: int, idx: int
) -> int:
    """Inverse of `pack_radix_slots`, matching `TruthMines.IntervalChain.ptreeGetSlot` (`0` out of range)."""
    require(
        slots_per_leaf >= 1 and radix >= 2 and idx >= 0,
        "invalid unpack_radix_slot arguments",
    )
    leaf_idx = idx // slots_per_leaf
    if leaf_idx >= len(leaves):
        return 0
    leaf = leaves[leaf_idx]
    return (leaf // (radix ** (idx % slots_per_leaf))) % radix


_ChunkTreeNode = Tuple[str, Any]


def build_chunk_tree(leaves: Sequence[int]) -> _ChunkTreeNode:
    """Build an even-odd balanced binary `PTree Nat` matching `PTree.lookup` / `ptreeGetNatD0`."""
    if not leaves:
        return ("leaf", 0)
    if len(leaves) == 1:
        val = int(leaves[0])
        require(val >= 0, f"PTree leaf must be non-negative, got {val}")
        return ("leaf", val)
    return (
        "node",
        (build_chunk_tree(leaves[0::2]), build_chunk_tree(leaves[1::2])),
    )


def emit_chunk_tree_lean(node: _ChunkTreeNode) -> str:
    """Render a `ChunkTreeNode` as a compact Lean 4 `.node`/`.leaf` expression."""
    kind, payload = node
    if kind == "leaf":
        return f"(.leaf {payload})"
    left, right = payload
    return f"(.node {emit_chunk_tree_lean(left)} {emit_chunk_tree_lean(right)})"
