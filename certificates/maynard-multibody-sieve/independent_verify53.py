#!/usr/bin/env python3
"""Independent pure-Python 128-bit fixed-point outward-interval verifier for Claim 1 (Subsimplex52PointwiseCert).

Uses ONLY the Python standard library (zero floating-point operations in the verification kernel;
all intervals are scaled by 2^60 in exact arbitrary-precision Python integers with directed floor/ceil
rounding and first-principles rational Taylor enclosures for log).
Compatible with `python3 -E -B -O` (never relies on `assert`).
"""

from __future__ import annotations
import argparse
import json
from pathlib import Path
import sys
import time

SHIFT = 60
ONE = 1 << SHIFT


def fail(msg: str) -> None:
    sys.stderr.write(f"FAIL: {msg}\n")
    sys.exit(1)


def iv_const(num: int, den: int = 1) -> tuple[int, int]:
    if den <= 0:
        fail(f"non-positive denominator {den}")
    n = num * ONE
    return (n // den, -((-n) // den))


def iv_add(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a: tuple[int, int]) -> tuple[int, int]:
    return (-a[1], -a[0])


def iv_mul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    a0, a1 = a
    b0, b1 = b
    p1 = a0 * b0
    p2 = a0 * b1
    p3 = a1 * b0
    p4 = a1 * b1
    mn = p1 if p1 < p2 else p2
    if p3 < mn:
        mn = p3
    if p4 < mn:
        mn = p4
    mx = p1 if p1 > p2 else p2
    if p3 > mx:
        mx = p3
    if p4 > mx:
        mx = p4
    return (mn >> SHIFT, -((-mx) >> SHIFT))


def iv_div(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    if b[0] <= 0:
        fail(f"interval division by non-positive interval [{b[0]}, {b[1]}]")
    lo_num = a[0] * ONE
    lo_den = b[1] if a[0] >= 0 else b[0]
    hi_num = a[1] * ONE
    hi_den = b[0] if a[1] >= 0 else b[1]
    return (lo_num // lo_den, -((-hi_num) // hi_den))


def iv_abs_hi(a: tuple[int, int]) -> int:
    return -a[0] if -a[0] > a[1] else a[1]


def compute_log2_int() -> tuple[int, int]:
    u = iv_const(1, 3)
    u2 = iv_mul(u, u)
    cur = u
    acc = (0, 0)
    for m in range(22):
        acc = iv_add(acc, iv_div(cur, iv_const(2 * m + 1)))
        cur = iv_mul(cur, u2)
    rem = iv_div(
        iv_mul(iv_const(2), cur),
        iv_mul(iv_const(45), iv_sub((ONE, ONE), u2)),
    )
    return iv_add(iv_mul(iv_const(2), acc), (0, rem[1]))


LOG2_INT = compute_log2_int()


def iv_log_scalar_int(z_scaled: int) -> tuple[int, int]:
    if z_scaled < ONE:
        fail(f"log argument below 1: {z_scaled}")
    if z_scaled == ONE:
        return (0, 0)
    k = 0
    tmp = z_scaled
    thresh = (1414213562 * ONE) // 1000000000
    while tmp > thresh:
        tmp = (tmp + 1) >> 1
        k += 1
    w = (z_scaled >> k, -((-z_scaled) >> k))
    u = iv_div(iv_sub(w, (ONE, ONE)), iv_add(w, (ONE, ONE)))
    u2 = iv_mul(u, u)
    cur = u
    acc = (0, 0)
    for m in range(12):
        acc = iv_add(acc, iv_div(cur, iv_const(2 * m + 1)))
        cur = iv_mul(cur, u2)
    um = iv_abs_hi(u)
    denom_one_minus_u2 = iv_sub((ONE, ONE), (0, (um * um + ONE - 1) >> SHIFT))
    if denom_one_minus_u2[0] <= 0:
        fail("log reduction range check failed")
    rem_hi = iv_div(
        iv_mul(iv_const(2), (0, iv_abs_hi(cur))),
        iv_mul(iv_const(25), denom_one_minus_u2),
    )[1]
    return iv_add(
        iv_mul(iv_const(k), LOG2_INT),
        iv_add(iv_mul(iv_const(2), acc), (-rem_hi, rem_hi)),
    )


def iv_log_int(z: tuple[int, int]) -> tuple[int, int]:
    if z[0] < ONE:
        fail(f"iv_log_int domain violation: z_lo={z[0]} < ONE")
    lo = 0 if z[0] == ONE else iv_log_scalar_int(z[0])[0]
    hi = 0 if z[1] == ONE else iv_log_scalar_int(z[1])[1]
    return (lo, hi)


def verify_witness(
    data: dict,
    override_gamma: tuple[int, int] | None = None,
    tamper_first_num: int = 0,
    max_depth: int = 16,
) -> tuple[int, int, int, int]:
    n_dim = int(data["N"])
    m_dim = int(data["m"])
    if n_dim < 1 or m_dim != 1:
        fail(f"expected N >= 1 and m == 1, got N={n_dim}, m={m_dim}")

    if override_gamma is not None:
        g_num, g_den = override_gamma
    else:
        g_num, g_den = int(data["gamma_num"]), int(data["gamma_den"])
    if g_num < 0 or g_den <= 0:
        fail("invalid gamma fraction")

    terms = list(data["terms"])
    if not terms:
        fail("empty terms list")

    rat_scales_set = {0}
    max_pdeg = 0
    for idx, t in enumerate(terms):
        if t["kind"] == "rat":
            a, b = int(t["a"]), int(t["b"])
            if a < 0 or b < 0:
                fail("negative rational pole parameter")
            rat_scales_set.add(a)
            rat_scales_set.add(b)
        elif t["kind"] == "poly":
            i, j = int(t["i"]), int(t["j"])
            if i < 0 or j < 0:
                fail("negative polynomial exponent")
            if i > max_pdeg:
                max_pdeg = i
            if j > max_pdeg:
                max_pdeg = j
        else:
            fail(f"unknown term kind {t.get('kind')}")

    rat_scales = sorted(rat_scales_set)
    n_rat = len(rat_scales)
    b_len = n_rat + max_pdeg
    c_mat = [[(0, 0)] * b_len for _ in range(b_len)]

    for idx, t in enumerate(terms):
        num = int(t["num"]) + (tamper_first_num if idx == 0 else 0)
        den = int(t["den"])
        c_iv = iv_const(num, den)
        if t["kind"] == "rat":
            ia = rat_scales.index(int(t["a"]))
            ib = rat_scales.index(int(t["b"]))
            c_mat[ia][ib] = iv_add(c_mat[ia][ib], c_iv)
            if ia != ib:
                c_mat[ib][ia] = iv_add(c_mat[ib][ia], c_iv)
        else:
            i, j = int(t["i"]), int(t["j"])
            ii = 0 if i == 0 else (n_rat - 1 + i)
            jj = 0 if j == 0 else (n_rat - 1 + j)
            c_mat[ii][jj] = iv_add(c_mat[ii][jj], c_iv)
            if ii != jj:
                c_mat[jj][ii] = iv_add(c_mat[jj][ii], c_iv)

    log_np1 = iv_log_int(iv_const(n_dim + 1))
    gamma_iv = iv_const(g_num, g_den)
    w0_iv = iv_sub(iv_div(iv_mul(log_np1, iv_const(2)), iv_const(n_dim)), gamma_iv)
    w1_iv = iv_div(iv_mul(log_np1, iv_const(n_dim - 1)), iv_const(n_dim))
    two_w1 = iv_mul(iv_const(2), w1_iv)

    jet_cache: dict[tuple[int, int], tuple] = {}

    def get_1d(s_iv: tuple[int, int]) -> tuple:
        cached = jet_cache.get(s_iv)
        if cached is not None:
            return cached
        oms = (ONE - s_iv[1], ONE - s_iv[0])
        if s_iv[0] < 0 or oms[0] < 0:
            fail(f"1D interval out of [0, 1]: {s_iv}")
        phi0, phi1, phi2 = [], [], []
        int0, int1, int2 = [], [], []
        for a in rat_scales:
            if a == 0:
                phi0.append((ONE, ONE))
                phi1.append((0, 0))
                phi2.append((0, 0))
                int0.append(oms)
                int1.append((-ONE, -ONE))
                int2.append((0, 0))
            else:
                a_iv = iv_const(a)
                u1 = iv_div((ONE, ONE), iv_add((ONE, ONE), iv_mul(a_iv, s_iv)))
                u2 = iv_mul(u1, u1)
                u3 = iv_mul(u2, u1)
                phi0.append(u1)
                phi1.append(iv_neg(iv_mul(a_iv, u2)))
                phi2.append(iv_mul(iv_const(2 * a * a), u3))
                z = iv_add((ONE, ONE), iv_mul(a_iv, oms))
                zi = iv_div((ONE, ONE), z)
                zi2 = iv_mul(zi, zi)
                int0.append(iv_div(iv_log_int(z), a_iv))
                int1.append(iv_neg(zi))
                int2.append(iv_neg(iv_mul(a_iv, zi2)))
        pows = [(ONE, ONE)]
        ompows = [(ONE, ONE)]
        for _ in range(1, max_pdeg + 2):
            pows.append(iv_mul(pows[-1], s_iv))
            ompows.append(iv_mul(ompows[-1], oms))
        for d in range(1, max_pdeg + 1):
            phi0.append(pows[d])
            phi1.append(iv_mul(iv_const(d), pows[d - 1]))
            phi2.append((0, 0) if d < 2 else iv_mul(iv_const(d * (d - 1)), pows[d - 2]))
            int0.append(iv_mul(ompows[d + 1], iv_const(1, d + 1)))
            int1.append(iv_neg(ompows[d]))
            int2.append(iv_mul(iv_const(d), ompows[d - 1]))

        cphi0, cphi1, cphi2 = [], [], []
        m0 = (0, 0)
        m1 = (0, 0)
        m2 = (0, 0)
        for i in range(b_len):
            s0 = (0, 0)
            s1 = (0, 0)
            s2 = (0, 0)
            row = c_mat[i]
            for j in range(b_len):
                cij = row[j]
                if cij == (0, 0):
                    continue
                s0 = iv_add(s0, iv_mul(cij, phi0[j]))
                s1 = iv_add(s1, iv_mul(cij, phi1[j]))
                s2 = iv_add(s2, iv_mul(cij, phi2[j]))
            cphi0.append(s0)
            cphi1.append(s1)
            cphi2.append(s2)
            f0, f1, f2 = int0[i], int1[i], int2[i]
            m0 = iv_add(m0, iv_mul(f0, s0))
            m1 = iv_add(m1, iv_add(iv_mul(f1, s0), iv_mul(f0, s1)))
            m2 = iv_add(
                m2,
                iv_add(
                    iv_add(iv_mul(f2, s0), iv_mul(iv_const(2), iv_mul(f1, s1))),
                    iv_mul(f0, s2),
                ),
            )
        res = (phi0, phi1, phi2, cphi0, cphi1, cphi2, (m0, m1, m2))
        jet_cache[s_iv] = res
        return res

    def eval_2d(x_iv: tuple[int, int], y_iv: tuple[int, int]) -> tuple[tuple, tuple]:
        px0, px1, px2, _, _, _, mx = get_1d(x_iv)
        _, _, _, cy0, cy1, cy2, my = get_1d(y_iv)
        g0 = (0, 0)
        gx = (0, 0)
        gy = (0, 0)
        gxx = (0, 0)
        gxy = (0, 0)
        gyy = (0, 0)
        for i in range(b_len):
            g0 = iv_add(g0, iv_mul(px0[i], cy0[i]))
            gx = iv_add(gx, iv_mul(px1[i], cy0[i]))
            gy = iv_add(gy, iv_mul(px0[i], cy1[i]))
            gxx = iv_add(gxx, iv_mul(px2[i], cy0[i]))
            gxy = iv_add(gxy, iv_mul(px1[i], cy1[i]))
            gyy = iv_add(gyy, iv_mul(px0[i], cy2[i]))
        w_iv = iv_add(w0_iv, iv_mul(w1_iv, iv_add(x_iv, y_iv)))
        gap0 = iv_sub(iv_sub(iv_mul(w_iv, g0), mx[0]), my[0])
        gapx = iv_sub(iv_add(iv_mul(w1_iv, g0), iv_mul(w_iv, gx)), mx[1])
        gapy = iv_sub(iv_add(iv_mul(w1_iv, g0), iv_mul(w_iv, gy)), my[1])
        gapxx = iv_sub(iv_add(iv_mul(two_w1, gx), iv_mul(w_iv, gxx)), mx[2])
        gapxy = iv_add(iv_mul(w1_iv, iv_add(gx, gy)), iv_mul(w_iv, gxy))
        gapyy = iv_sub(iv_add(iv_mul(two_w1, gy), iv_mul(w_iv, gyy)), my[2])
        return (g0, gx, gy, gxx, gxy, gyy), (gap0, gapx, gapy, gapxx, gapxy, gapyy)

    stack = [(1, 0, 0), (1, 0, 1)]  # symmetry-reduced ix <= iy
    leaves = 0
    deepest = 0
    min_g_lo = 1 << 120
    min_gap_lo = 1 << 120

    while stack:
        level, ix, iy = stack.pop()
        if level > deepest:
            deepest = level
        h = ONE >> level
        x0 = ix * h
        x1 = x0 + h
        y0 = iy * h
        y1 = y0 + h
        is_diag = (ix + iy == (1 << level) - 1)
        gb, gapb = eval_2d((x0, x1), (y0, y1))
        if is_diag:
            gc, gapc = eval_2d((x0, x0), (y0, y0))
            if gc[0][1] <= 0 or gapc[0][1] <= 0:
                fail(
                    f"pointwise violation at ({x0 / ONE:.6f}, {y0 / ONE:.6f}): "
                    f"G_hi={gc[0][1] / ONE:.6e}, Gap_hi={gapc[0][1] / ONE:.6e}"
                )

            def tri_lo(jc: tuple, jb: tuple) -> int:
                f0, fx, fy, _, _, _ = jc
                _, _, _, fxx, fxy, fyy = jb
                lin = min(0, iv_mul(fx, (h, h))[0], iv_mul(fy, (h, h))[0])
                h2 = -((-h * h) >> SHIFT)
                qe = (
                    ((iv_abs_hi(fxx) * h2 + ONE - 1) >> (SHIFT + 1))
                    + ((iv_abs_hi(fxy) * h2 + 4 * ONE - 1) >> (SHIFT + 2))
                    + ((iv_abs_hi(fyy) * h2 + ONE - 1) >> (SHIFT + 1))
                )
                return f0[0] + lin - qe

            g_lo = tri_lo(gc, gb)
            gap_lo = tri_lo(gapc, gapb)
        else:
            r = h >> 1
            cx = x0 + r
            cy = y0 + r
            gc, gapc = eval_2d((cx, cx), (cy, cy))
            if gc[0][1] <= 0 or gapc[0][1] <= 0:
                fail(
                    f"pointwise violation at ({cx / ONE:.6f}, {cy / ONE:.6f}): "
                    f"G_hi={gc[0][1] / ONE:.6e}, Gap_hi={gapc[0][1] / ONE:.6e}"
                )

            def sq_lo(jc: tuple, jb: tuple) -> int:
                f0, fx, fy, _, _, _ = jc
                _, _, _, fxx, fxy, fyy = jb
                lin = -((iv_abs_hi(fx) * r + ONE - 1) >> SHIFT) - (
                    (iv_abs_hi(fy) * r + ONE - 1) >> SHIFT
                )
                r2 = -((-r * r) >> SHIFT)
                qe = (
                    ((iv_abs_hi(fxx) * r2 + ONE - 1) >> (SHIFT + 1))
                    + ((iv_abs_hi(fxy) * r2 + ONE - 1) >> SHIFT)
                    + ((iv_abs_hi(fyy) * r2 + ONE - 1) >> (SHIFT + 1))
                )
                return f0[0] + lin - qe

            g_lo = sq_lo(gc, gb)
            gap_lo = sq_lo(gapc, gapb)

        if g_lo > 0 and gap_lo > 0:
            leaves += 1
            if g_lo < min_g_lo:
                min_g_lo = g_lo
            if gap_lo < min_gap_lo:
                min_gap_lo = gap_lo
        else:
            if level >= max_depth:
                fail(
                    f"unclosed box at max_depth={max_depth} ({ix},{iy}): "
                    f"G_lo={g_lo / ONE:.6e}, Gap_lo={gap_lo / ONE:.6e}"
                )
            lim = (1 << (level + 1)) - 1
            for dx in (0, 1):
                for dy in (0, 1):
                    nix = (ix << 1) + dx
                    niy = (iy << 1) + dy
                    if nix <= niy and nix + niy <= lim:
                        stack.append((level + 1, nix, niy))

    return leaves, deepest, min_g_lo, min_gap_lo


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("witness", type=Path)
    parser.add_argument("--override-gamma", nargs=2, type=int, default=None)
    parser.add_argument("--tamper-first-num", type=int, default=0)
    parser.add_argument("--max-depth", type=int, default=16)
    args = parser.parse_args()

    t0 = time.time()
    data = json.loads(args.witness.read_text(encoding="utf-8"))
    ov = tuple(args.override_gamma) if args.override_gamma is not None else None
    leaves, deepest, min_g_lo, min_gap_lo = verify_witness(
        data,
        override_gamma=ov,
        tamper_first_num=args.tamper_first_num,
        max_depth=args.max_depth,
    )
    g_num = ov[0] if ov is not None else int(data["gamma_num"])
    g_den = ov[1] if ov is not None else int(data["gamma_den"])
    n_dim = int(data["N"])
    print(
        f"INDEPENDENT PYTHON CERTIFIED: SubsimplexDefect(N={n_dim}, m=1) >= {g_num}/{g_den} | "
        f"leaves={leaves} max_depth={deepest} "
        f"min_G_lo={min_g_lo / ONE:.6e} min_Gap_lo={min_gap_lo / ONE:.6e} "
        f"elapsed={time.time() - t0:.2f}s"
    )


if __name__ == "__main__":
    main()
