#!/usr/bin/env python3
"""
Independent 128-bit Arb (python-flint) ball-arithmetic 2nd-order Taylor (Jet2) verifier for the
9-slab Barta certificate discharging the 1955/1956 Planar Payne-Polya-Weinberger Eigenvalue Sum
Conjecture:
    (lambda_2(Omega) + lambda_3(Omega)) / lambda_1(Omega) <= 2 * j_{1,1}^2 / j_{0,1}^2.

Runs under `python3 -E -B -O` using only the Python standard library and `python-flint`.
Never uses `assert` statements; fails closed with exit code 1 on any uncertified box.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
import time
from flint import arb, ctx, fmpq

ctx.prec = 128

ZERO = arb(0)
ONE = arb(1)
TWO = arb(2)
THREE = arb(3)
FOUR = arb(4)
SIX = arb(6)
EIGHT = arb(8)
TWELVE = arb(12)
SIXTEEN = arb(16)
TWENTY = arb(20)
HALF = arb(fmpq(1, 2))


class NeedsBisect(Exception):
    """Raised only during box-level Jet2 evaluation when a coarse denominator interval straddles 0."""


ALLOW_BISECT_ON_ZERO_DIV = False


def fail(msg: str) -> None:
    sys.stderr.write(f"VERIFICATION FAILED: {msg}\n")
    sys.exit(1)


def arb_interval(lo: arb | fmpq | int, hi: arb | fmpq | int) -> arb:
    alo = arb(lo)
    ahi = arb(hi)
    if not (ahi >= alo):
        fail(f"invalid interval [{lo}, {hi}]")
    return alo.union(ahi)


def arb_gt_zero(x: arb) -> bool:
    return bool(x > ZERO)


def arb_div(num: arb, den: arb) -> arb:
    if den.contains(0):
        if ALLOW_BISECT_ON_ZERO_DIV:
            raise NeedsBisect()
        fail("Arb division by zero-containing denominator")
    return num / den


class Dual2:
    """First-order automatic differentiation wrt (param1, param2) at box midpoints."""

    __slots__ = ("v", "d1", "d2")

    def __init__(self, v: arb, d1: arb = ZERO, d2: arb = ZERO) -> None:
        self.v = v
        self.d1 = d1
        self.d2 = d2

    def sqr(self) -> Dual2:
        tv = TWO * self.v
        return Dual2(self.v * self.v, tv * self.d1, tv * self.d2)

    def inv(self) -> Dual2:
        g = arb_div(ONE, self.v)
        ng2 = -(g * g)
        return Dual2(g, ng2 * self.d1, ng2 * self.d2)

    def __neg__(self) -> Dual2:
        return Dual2(-self.v, -self.d1, -self.d2)

    def __add__(self, o: Dual2 | arb) -> Dual2:
        if isinstance(o, Dual2):
            return Dual2(self.v + o.v, self.d1 + o.d1, self.d2 + o.d2)
        return Dual2(self.v + o, self.d1, self.d2)

    def __radd__(self, o: arb) -> Dual2:
        return Dual2(o + self.v, self.d1, self.d2)

    def __sub__(self, o: Dual2 | arb) -> Dual2:
        if isinstance(o, Dual2):
            return Dual2(self.v - o.v, self.d1 - o.d1, self.d2 - o.d2)
        return Dual2(self.v - o, self.d1, self.d2)

    def __rsub__(self, o: arb) -> Dual2:
        return Dual2(o - self.v, -self.d1, -self.d2)

    def __mul__(self, o: Dual2 | arb) -> Dual2:
        if isinstance(o, Dual2):
            return Dual2(self.v * o.v, self.v * o.d1 + self.d1 * o.v, self.v * o.d2 + self.d2 * o.v)
        return Dual2(self.v * o, self.d1 * o, self.d2 * o)

    def __rmul__(self, o: arb) -> Dual2:
        return Dual2(o * self.v, o * self.d1, o * self.d2)

    def __truediv__(self, o: Dual2 | arb) -> Dual2:
        if isinstance(o, Dual2):
            return self * o.inv()
        return self * arb_div(ONE, o)

    def __rtruediv__(self, o: arb) -> Dual2:
        return o * self.inv()


class Jet2:
    """Second-order automatic differentiation wrt (param1, param2) over 128-bit Arb intervals."""

    __slots__ = ("v", "d1", "d2", "d11", "d12", "d22")

    def __init__(
        self,
        v: arb,
        d1: arb = ZERO,
        d2: arb = ZERO,
        d11: arb = ZERO,
        d12: arb = ZERO,
        d22: arb = ZERO,
    ) -> None:
        self.v = v
        self.d1 = d1
        self.d2 = d2
        self.d11 = d11
        self.d12 = d12
        self.d22 = d22

    def sqr(self) -> Jet2:
        tv = TWO * self.v
        return Jet2(
            self.v * self.v,
            tv * self.d1,
            tv * self.d2,
            TWO * (self.d1 * self.d1 + self.v * self.d11),
            TWO * (self.d1 * self.d2 + self.v * self.d12),
            TWO * (self.d2 * self.d2 + self.v * self.d22),
        )

    def inv(self) -> Jet2:
        g = arb_div(ONE, self.v)
        g2 = g * g
        tg = TWO * g
        ng2 = -g2
        return Jet2(
            g,
            ng2 * self.d1,
            ng2 * self.d2,
            g2 * (tg * (self.d1 * self.d1) - self.d11),
            g2 * (tg * (self.d1 * self.d2) - self.d12),
            g2 * (tg * (self.d2 * self.d2) - self.d22),
        )

    def __neg__(self) -> Jet2:
        return Jet2(-self.v, -self.d1, -self.d2, -self.d11, -self.d12, -self.d22)

    def __add__(self, o: Jet2 | arb) -> Jet2:
        if isinstance(o, Jet2):
            return Jet2(self.v + o.v, self.d1 + o.d1, self.d2 + o.d2, self.d11 + o.d11, self.d12 + o.d12, self.d22 + o.d22)
        return Jet2(self.v + o, self.d1, self.d2, self.d11, self.d12, self.d22)

    def __radd__(self, o: arb) -> Jet2:
        return Jet2(o + self.v, self.d1, self.d2, self.d11, self.d12, self.d22)

    def __sub__(self, o: Jet2 | arb) -> Jet2:
        if isinstance(o, Jet2):
            return Jet2(self.v - o.v, self.d1 - o.d1, self.d2 - o.d2, self.d11 - o.d11, self.d12 - o.d12, self.d22 - o.d22)
        return Jet2(self.v - o, self.d1, self.d2, self.d11, self.d12, self.d22)

    def __rsub__(self, o: arb) -> Jet2:
        return Jet2(o - self.v, -self.d1, -self.d2, -self.d11, -self.d12, -self.d22)

    def __mul__(self, o: Jet2 | arb) -> Jet2:
        if isinstance(o, Jet2):
            return Jet2(
                self.v * o.v,
                self.d1 * o.v + self.v * o.d1,
                self.d2 * o.v + self.v * o.d2,
                self.d11 * o.v + TWO * (self.d1 * o.d1) + self.v * o.d11,
                self.d12 * o.v + self.d1 * o.d2 + self.d2 * o.d1 + self.v * o.d12,
                self.d22 * o.v + TWO * (self.d2 * o.d2) + self.v * o.d22,
            )
        return Jet2(self.v * o, self.d1 * o, self.d2 * o, self.d11 * o, self.d12 * o, self.d22 * o)

    def __rmul__(self, o: arb) -> Jet2:
        return Jet2(o * self.v, o * self.d1, o * self.d2, o * self.d11, o * self.d12, o * self.d22)

    def __truediv__(self, o: Jet2 | arb) -> Jet2:
        if isinstance(o, Jet2):
            return self * o.inv()
        return self * arb_div(ONE, o)

    def __rtruediv__(self, o: arb) -> Jet2:
        return o * self.inv()


def sqr_val(x: Dual2 | Jet2 | arb):
    if isinstance(x, (Dual2, Jet2)):
        return x.sqr()
    return x * x


def poly_mul_arb(a: list[arb], b: list[arb]) -> list[arb]:
    out = [ZERO for _ in range(len(a) + len(b) - 1)]
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            out[i + j] += ai * bj
    return out


def poly_add_arb(a: list[arb], b: list[arb], scale_b: arb = ONE) -> list[arb]:
    n = max(len(a), len(b))
    out = [ZERO for _ in range(n)]
    for i, ai in enumerate(a):
        out[i] += ai
    for i, bi in enumerate(b):
        out[i] += scale_b * bi
    return out


def poly_deriv_arb(a: list[arb]) -> list[arb]:
    if len(a) <= 1:
        return [ZERO]
    return [arb(k) * a[k] for k in range(1, len(a))]


def poly_eval_1d(cs: list[arb], t: arb) -> arb:
    acc = ZERO
    for c in reversed(cs):
        acc = acc * t + c
    return acc


def poly_eval_mid_dual_t(cs: list[arb], d1cs: list[arb], tm: arb) -> Dual2:
    return Dual2(poly_eval_1d(cs, tm), poly_eval_1d(d1cs, tm), ZERO)


def poly_eval_jet_t(cs: list[arb], d1cs: list[arb], d2cs: list[arb], t_iv: arb) -> Jet2:
    tm = arb(t_iv.mid())
    dt = t_iv - tm
    d2v = poly_eval_1d(d2cs, t_iv)
    d1v = poly_eval_1d(d1cs, tm) + d2v * dt
    vv = poly_eval_1d(cs, tm) + d1v * dt
    return Jet2(vv, d1v, ZERO, d2v, ZERO, ZERO)


def certify_first_bessel_zeros() -> tuple[arb, arb, arb, arb]:
    j01_lo = fmpq(240482555769577276862163187932645464, 10**35)
    j01_hi = fmpq(240482555769577276862163187932645465, 10**35)
    j11_lo = fmpq(383170597020751231561443588630816076, 10**35)
    j11_hi = fmpq(383170597020751231561443588630816077, 10**35)

    if not (arb(j01_lo).bessel_j(0) > ZERO and arb(j01_hi).bessel_j(0) < ZERO):
        fail("failed to bracket j_{0,1} via J_0 sign change")
    if not (arb(j11_lo).bessel_j(1) > ZERO and arb(j11_hi).bessel_j(1) < ZERO):
        fail("failed to bracket j_{1,1} via J_1 sign change")

    for k in range(64):
        xa = fmpq(1, 2) + fmpq(3 * k, 64)
        xb = fmpq(1, 2) + fmpq(3 * (k + 1), 64)
        if not (arb_interval(xa, xb).bessel_j(1) > ZERO):
            fail(f"J_1 positivity failed on [{xa}, {xb}]")
    for k in range(16):
        xa = fmpq(7, 2) + (j11_hi - fmpq(7, 2)) * fmpq(k, 16)
        xb = fmpq(7, 2) + (j11_hi - fmpq(7, 2)) * fmpq(k + 1, 16)
        if not (arb_interval(xa, xb).bessel_j(0) < ZERO):
            fail("J_0 < 0 monotonicity failed near j_{1,1}")
    for k in range(16):
        if not (arb_interval(fmpq(k, 16), fmpq(k + 1, 16)).bessel_j(0) > ZERO):
            fail("J_0 positivity failed on [0, 1]")

    j01 = arb_interval(j01_lo, j01_hi)
    j11 = arb_interval(j11_lo, j11_hi)
    gamma = (-j11 * j11.bessel_j(0)) / (j01 * j01.bessel_j(1))
    delta = j11 * j11 - j01 * j01
    if not (gamma > ZERO and delta > EIGHT):
        fail("invalid gamma or delta constants")
    return j01, j11, gamma, delta


class RigorousBesselQuotients:
    def __init__(self, j01: arb, j11: arb, gamma: arb, delta_shift: arb) -> None:
        self.j01 = j01
        self.j11 = j11
        self.gamma = gamma
        self.delta = (j11 * j11 - j01 * j01) - delta_shift
        self.has_delta_shift = not (delta_shift == ZERO)

        N = 28
        a0 = (j01 * HALF) ** 2
        a1 = (j11 * HALF) ** 2
        half_j11 = j11 * HALF

        fac = [1]
        for k in range(1, N + 8):
            fac.append(fac[-1] * k)

        c_den: list[arb] = []
        c_num: list[arb] = []
        for k in range(N + 1):
            sgn = -1 if (k & 1) else 1
            c_den.append(arb(fmpq(sgn, fac[k] * fac[k])) * (a0**k))
            c_num.append(half_j11 * arb(fmpq(sgn, fac[k] * fac[k + 1])) * (a1**k))

        sym = arb_interval(-1, 1)
        tail_err = arb(fmpq(1, 10**30)) * sym
        self.q_den = []
        self.q_num = []
        for j in range(N):
            sd = ZERO
            sn = ZERO
            for k in range(j + 1, N + 1):
                sd -= c_den[k]
                sn -= c_num[k]
            self.q_den.append(sd + tail_err)
            self.q_num.append(sn + tail_err)

        self.q_den_d1 = poly_deriv_arb(self.q_den)
        self.q_den_d2 = poly_deriv_arb(self.q_den_d1)
        self.q_den_d3 = poly_deriv_arb(self.q_den_d2)
        self.q_den_d4 = poly_deriv_arb(self.q_den_d3)
        self.q_den_d5 = poly_deriv_arb(self.q_den_d4)
        self.q_num_d1 = poly_deriv_arb(self.q_num)
        self.q_num_d2 = poly_deriv_arb(self.q_num_d1)
        self.q_num_d3 = poly_deriv_arb(self.q_num_d2)
        self.q_num_d4 = poly_deriv_arb(self.q_num_d3)
        self.q_num_d5 = poly_deriv_arb(self.q_num_d4)

        M_nw = 2 * N - 1
        d_nw = [ZERO for _ in range(M_nw + 1)]
        g2 = gamma * gamma
        for i in range(N):
            for j in range(N):
                d_nw[i + j] += g2 * self.q_den[i] * self.q_den[j]
                d_nw[i + j + 1] -= self.q_num[i] * self.q_num[j]

        if not (sum(d_nw, ZERO).contains(0) and sum((arb(k) * d_nw[k] for k in range(1, M_nw + 1)), ZERO).contains(0)):
            fail("double-zero enclosure check failed for N_w(t) at t = 1")

        tail_rw = arb(fmpq(1, 10**26)) * sym
        self.r_w = []
        for j in range(M_nw - 1):
            sr = ZERO
            for k in range(j + 2, M_nw + 1):
                sr += arb(k - j - 1) * d_nw[k]
            self.r_w.append(sr + tail_rw)
        self.r_w_d1 = poly_deriv_arb(self.r_w)
        self.r_w_d2 = poly_deriv_arb(self.r_w_d1)
        self.r_w_d3 = poly_deriv_arb(self.r_w_d2)
        self.r_w_d4 = poly_deriv_arb(self.r_w_d3)
        self.tail_rem = tail_rw

    def horner_1d(self, coeffs: list[arb], t: arb) -> arb:
        return poly_eval_1d(coeffs, t) + self.tail_rem

    def horner_mid_dual_t(self, coeffs: list[arb], d1_coeffs: list[arb], tm: arb) -> Dual2:
        return Dual2(self.horner_1d(coeffs, tm), self.horner_1d(d1_coeffs, tm), ZERO)

    def horner_jet_t(self, coeffs: list[arb], d1_coeffs: list[arb], d2_coeffs: list[arb], t_iv: arb) -> Jet2:
        tm = arb(t_iv.mid())
        dt = t_iv - tm
        d2v = self.horner_1d(d2_coeffs, t_iv)
        d1v = self.horner_1d(d1_coeffs, tm) + d2v * dt
        vv = self.horner_1d(coeffs, tm) + d1v * dt
        return Jet2(vv, d1v, ZERO, d2v, ZERO, ZERO)


def precompute_cheb_triangle(deg_max: int, coeffs: list[arb]) -> list[list[arb]]:
    mat = [[ZERO for _ in range(deg_max + 1)] for _ in range(deg_max + 1)]
    idx = 0
    for d in range(deg_max + 1):
        for a in range(d + 1):
            mat[a][d - a] = coeffs[idx]
            idx += 1
    return mat


def _raw_cheb_1d(v: arb, deg: int):
    s = TWO * v - ONE
    ts = TWO * s
    T0 = [ONE, s]
    T1 = [ZERO, TWO]
    T2 = [ZERO, ZERO]
    T3 = [ZERO, ZERO]
    T4 = [ZERO, ZERO]
    T5 = [ZERO, ZERO]
    for _ in range(2, deg + 1):
        T0.append(ts * T0[-1] - T0[-2])
        T1.append(FOUR * T0[-2] + ts * T1[-1] - T1[-2])
        T2.append(EIGHT * T1[-2] + ts * T2[-1] - T2[-2])
        T3.append(TWELVE * T2[-2] + ts * T3[-1] - T3[-2])
        T4.append(SIXTEEN * T3[-2] + ts * T4[-1] - T4[-2])
        T5.append(TWENTY * T4[-2] + ts * T5[-1] - T5[-2])
    return T0, T1, T2, T3, T4, T5


def build_tight_cheb_1d(v_iv: arb, deg: int):
    if v_iv.rad() == ZERO:
        T0, T1, T2, T3, T4, _ = _raw_cheb_1d(v_iv, deg)
        return T0, T1, T2, T3, T4
    vm = arb(v_iv.mid())
    dv = v_iv - vm
    Tm, T1m, T2m, T3m, T4m, _ = _raw_cheb_1d(vm, deg)
    _, _, _, _, _, T5iv = _raw_cheb_1d(v_iv, deg)
    T4 = [T4m[k] + T5iv[k] * dv for k in range(deg + 1)]
    T3 = [T3m[k] + T4[k] * dv for k in range(deg + 1)]
    T2 = [T2m[k] + T3[k] * dv for k in range(deg + 1)]
    T1 = [T1m[k] + T2[k] * dv for k in range(deg + 1)]
    T0 = [Tm[k] + T1[k] * dv for k in range(deg + 1)]
    return T0, T1, T2, T3, T4


def eval_bivar_cheb(mat: list[list[arb]], x: Dual2 | Jet2, z: Dual2 | Jet2, need_d2: bool = False):
    deg = len(mat) - 1
    if isinstance(x, Dual2):
        Tx, Txd, Txdd, Txddd, _ = build_tight_cheb_1d(x.v, deg)
        Tz, Tzd, Tzdd, Tzddd, _ = build_tight_cheb_1d(z.v, deg)
        P = ZERO; Px = ZERO; Pz = ZERO; Pxx = ZERO; Pxz = ZERO; Pzz = ZERO
        Pxxx = ZERO; Pxxz = ZERO; Pxzz = ZERO; Pzzz = ZERO
        for a in range(deg + 1):
            row = mat[a]
            sv = ZERO; sz = ZERO; szz = ZERO; szzz = ZERO
            for b in range(deg - a + 1):
                c = row[b]
                sv += c * Tz[b]
                sz += c * Tzd[b]
                szz += c * Tzdd[b]
                if need_d2:
                    szzz += c * Tzddd[b]
            P += Tx[a] * sv
            Px += Txd[a] * sv
            Pz += Tx[a] * sz
            Pxx += Txdd[a] * sv
            Pxz += Txd[a] * sz
            Pzz += Tx[a] * szz
            if need_d2:
                Pxxx += Txddd[a] * sv
                Pxxz += Txdd[a] * sz
                Pxzz += Txd[a] * szz
                Pzzz += Tx[a] * szzz

        x1, x2 = x.d1, x.d2
        z1, z2 = z.d1, z.d2
        dP = Dual2(P, Px * x1 + Pz * z1, Px * x2 + Pz * z2)
        dPx = Dual2(Px, Pxx * x1 + Pxz * z1, Pxx * x2 + Pxz * z2)
        dPz = Dual2(Pz, Pxz * x1 + Pzz * z1, Pxz * x2 + Pzz * z2)
        if not need_d2:
            return dP, dPx, dPz
        dPxx = Dual2(Pxx, Pxxx * x1 + Pxxz * z1, Pxxx * x2 + Pxxz * z2)
        dPzz = Dual2(Pzz, Pxzz * x1 + Pzzz * z1, Pxzz * x2 + Pzzz * z2)
        return dP, dPx, dPz, dPxx, dPzz

    # Jet2 evaluation with centered MVT values and exact multivariate chain-rule partials:
    xm = arb(x.v.mid())
    zm = arb(z.v.mid())
    dx = x.v - xm
    dz = z.v - zm
    Txm, Txdm, Txddm, _, _ = build_tight_cheb_1d(xm, deg)
    Tzm, Tzdm, Tzddm, _, _ = build_tight_cheb_1d(zm, deg)
    Tx, Txd, Txdd, Txddd, Tx4 = build_tight_cheb_1d(x.v, deg)
    Tz, Tzd, Tzdd, Tzddd, Tz4 = build_tight_cheb_1d(z.v, deg)

    Pm = ZERO; Pxm = ZERO; Pzm = ZERO; Pxxm = ZERO; Pxzm = ZERO; Pzzm = ZERO
    Px = ZERO; Pz = ZERO; Pxx = ZERO; Pxz = ZERO; Pzz = ZERO
    Pxxx = ZERO; Pxxz = ZERO; Pxzz = ZERO; Pzzz = ZERO
    P4x = ZERO; P3xz = ZERO; P2x2z = ZERO; Px3z = ZERO; P4z = ZERO

    for a in range(deg + 1):
        row = mat[a]
        svm = ZERO; szm = ZERO; szzm = ZERO
        sv = ZERO; sz = ZERO; szz = ZERO; szzz = ZERO; s4z = ZERO
        for b in range(deg - a + 1):
            c = row[b]
            svm += c * Tzm[b]
            szm += c * Tzdm[b]
            szzm += c * Tzddm[b]
            sv += c * Tz[b]
            sz += c * Tzd[b]
            szz += c * Tzdd[b]
            szzz += c * Tzddd[b]
            if need_d2:
                s4z += c * Tz4[b]
        Pm += Txm[a] * svm
        Pxm += Txdm[a] * svm
        Pzm += Txm[a] * szm
        Pxxm += Txddm[a] * svm
        Pxzm += Txdm[a] * szm
        Pzzm += Txm[a] * szzm

        Px += Txd[a] * sv
        Pz += Tx[a] * sz
        Pxx += Txdd[a] * sv
        Pxz += Txd[a] * sz
        Pzz += Tx[a] * szz
        Pxxx += Txddd[a] * sv
        Pxxz += Txdd[a] * sz
        Pxzz += Txd[a] * szz
        Pzzz += Tx[a] * szzz
        if need_d2:
            P4x += Tx4[a] * sv
            P3xz += Txddd[a] * sz
            P2x2z += Txdd[a] * szz
            Px3z += Txd[a] * szzz
            P4z += Tx[a] * s4z

    P_iv = Pm + Px * dx + Pz * dz
    Px_iv = Pxm + Pxx * dx + Pxz * dz
    Pz_iv = Pzm + Pxz * dx + Pzz * dz
    Pxx_iv = Pxxm + Pxxx * dx + Pxxz * dz
    Pxz_iv = Pxzm + Pxxz * dx + Pxzz * dz
    Pzz_iv = Pzzm + Pxzz * dx + Pzzz * dz

    x1, x2, x11, x12, x22 = x.d1, x.d2, x.d11, x.d12, x.d22
    z1, z2, z11, z12, z22 = z.d1, z.d2, z.d11, z.d12, z.d22
    x1_2 = x1 * x1; x2_2 = x2 * x2; z1_2 = z1 * z1; z2_2 = z2 * z2
    x1z1_2 = TWO * (x1 * z1); x2z2_2 = TWO * (x2 * z2)
    x1x2 = x1 * x2; z1z2 = z1 * z2; xz_cr = x1 * z2 + x2 * z1

    def mk_jet(fv: arb, fx: arb, fz: arb, fxx: arb, fxz: arb, fzz: arb) -> Jet2:
        return Jet2(
            fv,
            fx * x1 + fz * z1,
            fx * x2 + fz * z2,
            fxx * x1_2 + fxz * x1z1_2 + fzz * z1_2 + fx * x11 + fz * z11,
            fxx * x1x2 + fxz * xz_cr + fzz * z1z2 + fx * x12 + fz * z12,
            fxx * x2_2 + fxz * x2z2_2 + fzz * z2_2 + fx * x22 + fz * z22,
        )

    jP = mk_jet(P_iv, Px_iv, Pz_iv, Pxx_iv, Pxz_iv, Pzz_iv)
    jPx = mk_jet(Px_iv, Pxx_iv, Pxz_iv, Pxxx, Pxxz, Pxzz)
    jPz = mk_jet(Pz_iv, Pxz_iv, Pzz_iv, Pxxz, Pxzz, Pzzz)
    if not need_d2:
        return jP, jPx, jPz
    jPxx = mk_jet(Pxx_iv, Pxxx, Pxxz, P4x, P3xz, P2x2z)
    jPzz = mk_jet(Pzz_iv, Pxzz, Pzzz, P2x2z, Px3z, P4z)
    return jP, jPx, jPz, jPxx, jPzz


def adaptive_verify_2d_jet2(
    label: str,
    eval_mid_dual_fn,
    eval_box_jet_fn,
    init_nx: int = 16,
    init_ny: int = 16,
    max_depth: int = 44,
    max_boxes: int = 1000000,
) -> tuple[int, float]:
    global ALLOW_BISECT_ON_ZERO_DIV
    stack: list[tuple[fmpq, fmpq, fmpq, fmpq, int]] = []
    for i in range(init_nx):
        for j in range(init_ny):
            stack.append((fmpq(i, init_nx), fmpq(i + 1, init_nx), fmpq(j, init_ny), fmpq(j + 1, init_ny), 0))

    leaves = 0
    visited = 0
    min_lower = float("inf")
    half_q = fmpq(1, 2)

    while stack:
        visited += 1
        if visited > max_boxes:
            fail(f"{label}: exceeded max_boxes={max_boxes} without certifying positivity")
        xa, xb, ya, yb, depth = stack.pop()
        xm_q = (xa + xb) * half_q
        ym_q = (ya + yb) * half_q
        xm = arb(xm_q)
        ym = arb(ym_q)

        md = eval_mid_dual_fn(xm_q, ym_q, xm, ym)
        if md.v < ZERO:
            fail(f"{label}: refuted at midpoint ({float(xm_q):.6f}, {float(ym_q):.6f}), val={md.v}")

        x_iv = arb_interval(xa, xb)
        y_iv = arb_interval(ya, yb)
        certified = False
        cert_lo = 0.0
        ALLOW_BISECT_ON_ZERO_DIV = True
        try:
            bj = eval_box_jet_fn(xa, xb, x_iv, ya, yb, y_iv)
            ALLOW_BISECT_ON_ZERO_DIV = False
            dx = x_iv - xm
            dy = y_iv - ym
            dx2 = ZERO.union(arb((xb - xm_q) ** 2))
            dy2 = ZERO.union(arb((yb - ym_q) ** 2))
            mvt1 = md.v + bj.d1 * dx + bj.d2 * dy
            tay2 = md.v + md.d1 * dx + md.d2 * dy + HALF * bj.d11 * dx2 + bj.d12 * (dx * dy) + HALF * bj.d22 * dy2
            enc = bj.v.intersection(mvt1).intersection(tay2)
            if arb_gt_zero(enc):
                certified = True
                cert_lo = float(enc.lower())
        except NeedsBisect:
            ALLOW_BISECT_ON_ZERO_DIV = False

        if certified:
            leaves += 1
            if cert_lo < min_lower:
                min_lower = cert_lo
            continue

        if depth >= max_depth:
            fail(f"{label}: reached max_depth={max_depth}")
        if (xb - xa) >= (yb - ya):
            stack.append((xa, xm_q, ya, yb, depth + 1))
            stack.append((xm_q, xb, ya, yb, depth + 1))
        else:
            stack.append((xa, xb, ya, ym_q, depth + 1))
            stack.append((xa, xb, ym_q, yb, depth + 1))

    return leaves, min_lower


def build_kb_numerator_quotient(bq: RigorousBesselQuotients, c_p1: list[arb], pa_const: arb, c_pa: list[arb]) -> list[arb]:
    if bq.has_delta_shift:
        fail("tampered delta_shift violates exact O(h^1) boundary identity B(1) = 0 in Regime I")

    qd = bq.q_den; qdd = bq.q_den_d1
    qn = bq.q_num; qnd = bq.q_num_d1
    qn2 = bq.q_num_d2; qd2 = bq.q_den_d2
    rw = bq.r_w; g2 = bq.gamma * bq.gamma

    qd_sq = poly_mul_arb(qd, qd)
    qd_3 = poly_mul_arb(qd_sq, qd)
    u_poly = [ONE, -ONE]
    t_poly = [ZERO, ONE]

    n1 = poly_add_arb(poly_mul_arb(qnd, qd), poly_mul_arb(qn, qdd), -ONE)
    p_plus_tpd_num = poly_add_arb(poly_mul_arb(qn, qd), poly_mul_arb(t_poly, n1))
    term_W1 = [FOUR * c for c in poly_mul_arb(n1, p_plus_tpd_num)]
    term_Fd = [(-bq.delta) * c for c in poly_mul_arb(poly_mul_arb(qn, qn), qd_sq)]

    n1d = poly_add_arb(poly_mul_arb(qn2, qd), poly_mul_arb(qn, qd2), -ONE)
    n2 = poly_add_arb(poly_mul_arb(n1d, qd), poly_mul_arb(n1, qdd), -TWO)
    pd2_plus_ppdd = poly_add_arb(poly_mul_arb(n1, n1), poly_mul_arb(qn, n2))
    term_2gpp = poly_add_arb(
        [(-EIGHT) * c for c in poly_mul_arb(poly_mul_arb(qn, n1), qd)],
        [(-FOUR) * c for c in poly_mul_arb(t_poly, pd2_plus_ppdd)],
    )

    F_num = poly_add_arb([-c for c in qd], poly_mul_arb(u_poly, qdd))
    M_K0 = poly_mul_arb(rw, F_num)
    M_K0_d = poly_deriv_arb(M_K0)
    K0d_num = poly_add_arb(poly_mul_arb(M_K0_d, qd), poly_mul_arb(M_K0, qdd), -THREE)
    u0_td_D = poly_add_arb([-c for c in poly_mul_arb(M_K0, qd)], poly_mul_arb(u_poly, K0d_num))
    term_u0 = poly_add_arb([FOUR * c for c in u0_td_D], [FOUR * c for c in poly_mul_arb(rw, poly_mul_arb(F_num, F_num))])

    P1_d = poly_deriv_arb(c_p1)
    u2_poly = poly_mul_arb(u_poly, u_poly)
    g1_p = poly_mul_arb(u2_poly, c_p1)
    g1d_p = poly_deriv_arb(g1_p)
    g1dd_p = poly_deriv_arb(g1d_p)
    J1_p = poly_add_arb(poly_mul_arb([ONE, -THREE], c_p1), poly_mul_arb([ZERO, ONE, -ONE], P1_d))
    s1w1_qd = poly_add_arb(
        poly_mul_arb(poly_add_arb([(-SIX) * c for c in g1d_p], [(-TWO) * c for c in poly_mul_arb(t_poly, g1dd_p)]), qd),
        [(-FOUR) * c for c in poly_mul_arb(F_num, J1_p)],
    )
    term_w1 = [g2 * c for c in poly_mul_arb(s1w1_qd, qd_3)]
    S1_D = poly_add_arb(poly_add_arb(poly_add_arb(term_W1, term_Fd), poly_add_arb(term_2gpp, term_u0)), term_w1)

    PA_p = poly_add_arb([pa_const], poly_mul_arb(u_poly, c_pa))
    A_p = poly_mul_arb(u_poly, PA_p)
    Ad_p = poly_deriv_arb(A_p)
    sub_qd = poly_add_arb(
        poly_mul_arb(poly_add_arb([FOUR * c for c in A_p], [TWO * c for c in poly_mul_arb(t_poly, Ad_p)]), qd),
        [FOUR * c for c in poly_mul_arb(poly_mul_arb(t_poly, F_num), PA_p)],
    )
    two_NB = poly_add_arb(S1_D, [(-g2) * c for c in poly_mul_arb(sub_qd, qd_3)])
    NB = [HALF * c for c in two_NB]

    if not sum(NB, ZERO).contains(0):
        fail("exact boundary cancellation N_B(1) = 0 check failed in Regime I")

    M_nb = len(NB) - 1
    tail_nb = arb(fmpq(1, 10**24)) * arb_interval(-1, 1)
    q_nb = []
    for j in range(M_nb):
        s = ZERO
        for k in range(j + 1, M_nb + 1):
            s -= NB[k]
        q_nb.append(s + tail_nb)
    return q_nb


def verify_regime1_slab(bq: RigorousBesselQuotients, slab: dict, denom: int) -> tuple[int, float]:
    if int(slab["h_a_num"]) != 0:
        fail("Regime I slab must start at h_a = 0")
    h1 = arb(fmpq(int(slab["h_b_num"]), int(slab["h_den"])))
    c0_shift = arb(int(slab["c0_shift"]))

    c_p1 = [arb(fmpq(int(v), int(slab["c_p1_den"]))) for v in slab["c_p1_num"]]
    c_p1_d1 = poly_deriv_arb(c_p1)
    c_p1_d2 = poly_deriv_arb(c_p1_d1)
    c_p1_d3 = poly_deriv_arb(c_p1_d2)
    c_p1_d4 = poly_deriv_arb(c_p1_d3)
    c_p1_d5 = poly_deriv_arb(c_p1_d4)
    pa_const = arb(fmpq(1, 3)) + TWO * sum(c_p1, ZERO)

    c_pa = [arb(fmpq(int(v), denom)) for v in slab["c_pa"]]
    c_p2 = [arb(fmpq(int(v), denom)) for v in slab["c_p2"]]
    c_k21 = [arb(fmpq(int(v), denom)) for v in slab["c_k21"]]
    c_k22 = [arb(fmpq(int(v), denom)) for v in slab["c_k22"]]
    alp2 = arb(fmpq(int(slab["alpha2"]), denom))

    ext_lo = bq.delta - ONE - h1 * (bq.delta + ONE) - (h1 * h1) * abs(alp2)
    asym_lo = bq.delta - h1 * bq.delta - (h1 * h1) * abs(alp2)
    if not (arb_gt_zero(ext_lo) and arb_gt_zero(asym_lo)):
        fail("Regime I exterior analytical positivity check failed")

    q_nb = build_kb_numerator_quotient(bq, c_p1, pa_const, c_pa)
    q_nb_d1 = poly_deriv_arb(q_nb)
    q_nb_d2 = poly_deriv_arb(q_nb_d1)
    c_pa_d1 = poly_deriv_arb(c_pa)
    c_pa_d2 = poly_deriv_arb(c_pa_d1)
    c_pa_d3 = poly_deriv_arb(c_pa_d2)
    c_pa_d4 = poly_deriv_arb(c_pa_d3)

    mat_p2 = precompute_cheb_triangle(int(slab["deg_p2"]), c_p2)
    mat_k21 = precompute_cheb_triangle(int(slab["deg_k2"]), c_k21)
    mat_k22 = precompute_cheb_triangle(int(slab["deg_k2"]), c_k22)

    mid_cache: dict[fmpq, tuple] = {}
    jet_cache: dict[tuple[fmpq, fmpq], tuple] = {}

    def build_rad(t, qn, qd, qnd, qdd, qn2, qd2, qn3, qd3, rw, rwd, rw2, P1, P1d, P1dd, P1ddd, pa_s, pa_sd, pa_sdd, qnb_v):
        u = ONE - t
        u2 = sqr_val(u)
        g2 = bq.gamma * bq.gamma
        qd_2 = sqr_val(qd); qd_3 = qd_2 * qd; qd_4 = sqr_val(qd_2)
        p = qn / (bq.gamma * qd)
        n1 = qnd * qd - qn * qdd
        pd = n1 / (bq.gamma * qd_2)
        n1d = qn2 * qd - qn * qd2
        n1dd = qn3 * qd + qn2 * qdd - qnd * qd2 - qn * qd3
        n2 = n1d * qd - TWO * n1 * qdd
        n2d = n1dd * qd - n1d * qdd - TWO * n1 * qd2
        pdd = n2 / (bq.gamma * qd_3)
        pddd = (n2d * qd - THREE * n2 * qdd) / (bq.gamma * qd_4)
        gppp = -SIX * (sqr_val(pd) + p * pdd) - TWO * t * (THREE * pd * pdd + p * pddd)
        Hw0 = rw / (g2 * qd_2)
        Hwd = (rwd * qd - TWO * rw * qdd) / (g2 * qd_3)
        Hwdd = ((rw2 * qd - rwd * qdd - TWO * rw * qd2) * qd - THREE * (rwd * qd - TWO * rw * qdd) * qdd) / (g2 * qd_4)
        rq = qdd / qd
        rqd = (qd2 * qd - sqr_val(qdd)) / qd_2
        rqdd = ((qd3 * qd - qdd * qd2) * qd - TWO * (qd2 * qd - sqr_val(qdd)) * qdd) / qd_3
        F = -ONE + u * rq
        Fd_t = -rq + u * rqd
        Fdd_t = -TWO * rqd + u * rqdd
        K0 = Hw0 * F
        K0d = Hwd * F + Hw0 * Fd_t
        K0dd = Hwdd * F + TWO * Hwd * Fd_t + Hw0 * Fdd_t
        u0_tdd = -TWO * K0d + u * K0dd
        q0_radd = FOUR * (TWO * K0 * K0d * Hw0 - sqr_val(K0) * Hwd) / sqr_val(Hw0)
        g1 = u2 * P1
        g1d = -TWO * u * P1 + u2 * P1d
        g1dd = TWO * P1 - FOUR * u * P1d + u2 * P1dd
        g1ddd = SIX * P1d - SIX * u * P1dd + u2 * P1ddd
        J1_t = (ONE - THREE * t) * P1 + t * u * P1d
        J1_td = -THREE * P1 + (TWO - arb(5) * t) * P1d + t * u * P1dd
        S1_w1d = -(EIGHT * g1dd + TWO * t * g1ddd) - FOUR * (Fd_t * J1_t + F * J1_td)
        S1d = FOUR * pdd * (p + t * pd) + FOUR * pd * (TWO * pd + t * pdd) + (-TWO * bq.delta) * p * pd + TWO * gppp + FOUR * u0_tdd + q0_radd + S1_w1d
        PA = pa_const + u * pa_s
        PAd = -pa_s + u * pa_sd
        PAdd = -TWO * pa_sd + u * pa_sdd
        A = u * PA
        Ad = -PA + u * PAd
        Add = -TWO * PAd + u * PAdd
        KB = qnb_v / (g2 * qd_4)
        B = u * KB
        Bd = HALF * S1d - THREE * Ad - t * Add - TWO * (F * PA + t * Fd_t * PA + t * F * PAd)
        v0_aniso_u = -TWO * rq + u * (rqd + sqr_val(rq))
        return (u, u2, sqr_val(p), Hw0, F, P1, P1d, g1, g1d, g1dd, PA, A, Ad, KB, B, Bd, v0_aniso_u)

    def get_mid(tm_q: fmpq, tm: arb):
        res = mid_cache.get(tm_q)
        if res is None:
            res = build_rad(
                Dual2(tm, ONE, ZERO),
                bq.horner_mid_dual_t(bq.q_num, bq.q_num_d1, tm), bq.horner_mid_dual_t(bq.q_den, bq.q_den_d1, tm),
                bq.horner_mid_dual_t(bq.q_num_d1, bq.q_num_d2, tm), bq.horner_mid_dual_t(bq.q_den_d1, bq.q_den_d2, tm),
                bq.horner_mid_dual_t(bq.q_num_d2, bq.q_num_d3, tm), bq.horner_mid_dual_t(bq.q_den_d2, bq.q_den_d3, tm),
                bq.horner_mid_dual_t(bq.q_num_d3, bq.q_num_d4, tm), bq.horner_mid_dual_t(bq.q_den_d3, bq.q_den_d4, tm),
                bq.horner_mid_dual_t(bq.r_w, bq.r_w_d1, tm), bq.horner_mid_dual_t(bq.r_w_d1, bq.r_w_d2, tm), bq.horner_mid_dual_t(bq.r_w_d2, bq.r_w_d3, tm),
                poly_eval_mid_dual_t(c_p1, c_p1_d1, tm), poly_eval_mid_dual_t(c_p1_d1, c_p1_d2, tm), poly_eval_mid_dual_t(c_p1_d2, c_p1_d3, tm), poly_eval_mid_dual_t(c_p1_d3, c_p1_d4, tm),
                poly_eval_mid_dual_t(c_pa, c_pa_d1, tm), poly_eval_mid_dual_t(c_pa_d1, c_pa_d2, tm), poly_eval_mid_dual_t(c_pa_d2, c_pa_d3, tm), poly_eval_mid_dual_t(q_nb, q_nb_d1, tm),
            )
            mid_cache[tm_q] = res
        return res

    def get_jet(ta: fmpq, tb: fmpq, t_iv: arb):
        key = (ta, tb)
        res = jet_cache.get(key)
        if res is None:
            res = build_rad(
                Jet2(t_iv, ONE, ZERO),
                bq.horner_jet_t(bq.q_num, bq.q_num_d1, bq.q_num_d2, t_iv), bq.horner_jet_t(bq.q_den, bq.q_den_d1, bq.q_den_d2, t_iv),
                bq.horner_jet_t(bq.q_num_d1, bq.q_num_d2, bq.q_num_d3, t_iv), bq.horner_jet_t(bq.q_den_d1, bq.q_den_d2, bq.q_den_d3, t_iv),
                bq.horner_jet_t(bq.q_num_d2, bq.q_num_d3, bq.q_num_d4, t_iv), bq.horner_jet_t(bq.q_den_d2, bq.q_den_d3, bq.q_den_d4, t_iv),
                bq.horner_jet_t(bq.q_num_d3, bq.q_num_d4, bq.q_num_d5, t_iv), bq.horner_jet_t(bq.q_den_d3, bq.q_den_d4, bq.q_den_d5, t_iv),
                bq.horner_jet_t(bq.r_w, bq.r_w_d1, bq.r_w_d2, t_iv), bq.horner_jet_t(bq.r_w_d1, bq.r_w_d2, bq.r_w_d3, t_iv), bq.horner_jet_t(bq.r_w_d2, bq.r_w_d3, bq.r_w_d4, t_iv),
                poly_eval_jet_t(c_p1, c_p1_d1, c_p1_d2, t_iv), poly_eval_jet_t(c_p1_d1, c_p1_d2, c_p1_d3, t_iv), poly_eval_jet_t(c_p1_d2, c_p1_d3, c_p1_d4, t_iv), poly_eval_jet_t(c_p1_d3, c_p1_d4, c_p1_d5, t_iv),
                poly_eval_jet_t(c_pa, c_pa_d1, c_pa_d2, t_iv), poly_eval_jet_t(c_pa_d1, c_pa_d2, c_pa_d3, t_iv), poly_eval_jet_t(c_pa_d2, c_pa_d3, c_pa_d4, t_iv), poly_eval_jet_t(q_nb, q_nb_d1, q_nb_d2, t_iv),
            )
            jet_cache[key] = res
        return res

    def eval_mode(mode: int, t, c, rad_tup):
        u, u2, p2, Hw0, F, P1, P1d, g1, g1d, g1dd, PA, A, Ad, KB, B, Bd, v0_aniso_u = rad_tup
        x2 = t * c
        z2 = t * (ONE - c)
        q = x2 - z2
        if mode == 0:
            return eval_bivar_cheb(mat_p2, x2, z2, False)[0] + c0_shift
        if mode == 1:
            return Hw0
        if mode == 2:
            return Hw0 + h1 * (q * P1 - h1 * c0_shift)

        q2 = sqr_val(q)
        K11_r = q * PA - TWO * z2 * KB
        K12_r = q * PA + TWO * x2 * KB
        d1_G1 = (THREE * x2 - z2) * A + TWO * x2 * q * Ad - TWO * z2 * B - FOUR * x2 * z2 * Bd
        d2_G2 = (x2 - THREE * z2) * A + TWO * z2 * q * Ad + TWO * x2 * B + FOUR * x2 * z2 * Bd
        L_base = (
            (TWO * g1 + FOUR * t * g1d + TWO * q2 * g1dd)
            + FOUR * F * (t * u * P1 + q2 * (-TWO * P1 + u * P1d))
            + FOUR * q2 * u * P1 * v0_aniso_u
            + (d1_G1 - d2_G2) + FOUR * F * (x2 * K11_r - z2 * K12_r) + alp2 * (q * p2)
        )
        P2_v, P2_x, P2_z, P2_xx, P2_zz = eval_bivar_cheb(mat_p2, x2, z2, True)
        dw1 = -TWO * P2_v + u * P2_x
        dw2 = -TWO * P2_v + u * P2_z
        d11_p2 = (EIGHT * x2 - FOUR * u) * P2_v - SIXTEEN * x2 * u * P2_x + TWO * u2 * (P2_x + TWO * x2 * P2_xx)
        d22_p2 = (EIGHT * z2 - FOUR * u) * P2_v - SIXTEEN * z2 * u * P2_z + TWO * u2 * (P2_z + TWO * z2 * P2_zz)
        L0_val = L_base - HALF * (d11_p2 + d22_p2) - FOUR * F * (x2 * dw1 + z2 * dw2)
        Pk21, Pk21_x, _ = eval_bivar_cheb(mat_k21, x2, z2, False)
        tk21 = (-TWO * x2 + u) * Pk21 + TWO * x2 * u * Pk21_x + FOUR * F * x2 * Pk21
        Pk22, _, Pk22_z = eval_bivar_cheb(mat_k22, x2, z2, False)
        tk22 = (-TWO * z2 + u) * Pk22 + TWO * z2 * u * Pk22_z + FOUR * F * z2 * Pk22
        L0_val = L0_val - tk21 - tk22
        if mode == 3:
            return L0_val - (x2 * sqr_val(K11_r) + z2 * sqr_val(K12_r)) / Hw0
        L1_val = HALF * (d11_p2 - d22_p2) + FOUR * F * (x2 * dw1 - z2 * dw2) + FOUR * q * u * P2_v * v0_aniso_u + tk21 - tk22
        H_aff_1 = Hw0 + h1 * (q * P1 - h1 * c0_shift)
        t1_r = (ONE - HALF * h1) * K11_r + h1 * Pk21
        t2_r = h1 * Pk21
        t3_r = (ONE + HALF * h1) * K12_r + h1 * Pk22
        t4_r = h1 * Pk22
        num1 = x2 * (sqr_val(t1_r) + sqr_val(t2_r)) + z2 * (sqr_val(t3_r) + (TWO + h1) * sqr_val(t4_r))
        return L0_val + h1 * L1_val - num1 / H_aff_1

    total_leaves = 0
    min_q = float("inf")
    for mode in range(5):
        nx = 4 if mode < 3 else 16
        lv, mn = adaptive_verify_2d_jet2(
            f"Slab0_mode{mode}",
            lambda tmq, cmq, tm, cm, m=mode: eval_mode(m, Dual2(tm, ONE, ZERO), Dual2(cm, ZERO, ONE), get_mid(tmq, tm)),
            lambda ta, tb, tiv, ca, cb, civ, m=mode: eval_mode(m, Jet2(tiv, ONE, ZERO), Jet2(civ, ZERO, ONE), get_jet(ta, tb, tiv)),
            init_nx=nx,
            init_ny=nx,
        )
        total_leaves += lv
        if mode >= 3 and mn < min_q:
            min_q = mn
    return total_leaves, min_q


def _build_disk_rad(bq: RigorousBesselQuotients, t, qn, qd, qnd, qdd, qn2, qd2, rw, rwd):
    u = ONE - t
    u2 = sqr_val(u)
    g2 = bq.gamma * bq.gamma
    qd_2 = sqr_val(qd); qd_3 = qd_2 * qd
    p = qn / (bq.gamma * qd)
    n1 = qnd * qd - qn * qdd
    pd = n1 / (bq.gamma * qd_2)
    n2 = (qn2 * qd - qn * qd2) * qd - TWO * n1 * qdd
    pdd = n2 / (bq.gamma * qd_3)
    p2 = sqr_val(p)
    slope = p + TWO * t * pd
    W0 = bq.delta * (t * p2) - (p2 + sqr_val(slope))
    W1_rad = FOUR * pd * (p + t * pd)
    Hw0 = rw / (g2 * qd_2)
    Hwd = (rwd * qd - TWO * rw * qdd) / (g2 * qd_3)
    gp = -p2 - TWO * t * p * pd
    gpp = -FOUR * p * pd - TWO * t * (sqr_val(pd) + p * pdd)
    rq = qdd / qd
    rqd = (qd2 * qd - sqr_val(qdd)) / qd_2
    F = -ONE + u * rq
    Fd_t = -rq + u * rqd
    K0 = Hw0 * F
    K0d = Hwd * F + Hw0 * Fd_t
    return (u, u2, p2, W0, W1_rad, Hw0, gp, gpp, K0, u * K0, -K0 + u * K0d)


def verify_disk_slab(bq: RigorousBesselQuotients, slab_idx: int, slab: dict, denom: int) -> tuple[int, float]:
    ha = arb(fmpq(int(slab["h_a_num"]), int(slab["h_den"])))
    hb = arb(fmpq(int(slab["h_b_num"]), int(slab["h_den"])))
    deg_w = int(slab["deg_w"])
    deg_u = int(slab["deg_u"])
    cw = [arb(fmpq(int(v), denom)) for v in slab["cw"]]
    mat_w = precompute_cheb_triangle(deg_w, cw[1:])

    eps = []
    min_ext = float("inf")
    for hep, ep_d in [(ha, slab["endpoints"][0]), (hb, slab["endpoints"][1])]:
        cu1 = [arb(fmpq(int(v), denom)) for v in ep_d["cu1"]]
        cu2 = [arb(fmpq(int(v), denom)) for v in ep_d["cu2"]]
        alp = arb(fmpq(int(ep_d["alpha"]), denom))
        e1 = bq.delta - ONE - abs(alp - hep)
        e2 = bq.delta - abs(alp)
        if not (arb_gt_zero(e1) and arb_gt_zero(e2)):
            fail(f"Slab {slab_idx} exterior positivity failed")
        min_ext = min(min_ext, float(e1.lower()), float(e2.lower()))
        eps.append((hep, cu1[0], precompute_cheb_triangle(deg_u, cu1[1:]), cu2[0], precompute_cheb_triangle(deg_u, cu2[1:]), alp))

    j01_sq = bq.j01 * bq.j01
    mid_cache: dict[fmpq, tuple] = {}
    jet_cache: dict[tuple[fmpq, fmpq], tuple] = {}

    def get_mid(tm_q: fmpq, tm: arb):
        res = mid_cache.get(tm_q)
        if res is None:
            res = _build_disk_rad(
                bq, Dual2(tm, ONE, ZERO),
                bq.horner_mid_dual_t(bq.q_num, bq.q_num_d1, tm), bq.horner_mid_dual_t(bq.q_den, bq.q_den_d1, tm),
                bq.horner_mid_dual_t(bq.q_num_d1, bq.q_num_d2, tm), bq.horner_mid_dual_t(bq.q_den_d1, bq.q_den_d2, tm),
                bq.horner_mid_dual_t(bq.q_num_d2, bq.q_num_d3, tm), bq.horner_mid_dual_t(bq.q_den_d2, bq.q_den_d3, tm),
                bq.horner_mid_dual_t(bq.r_w, bq.r_w_d1, tm), bq.horner_mid_dual_t(bq.r_w_d1, bq.r_w_d2, tm),
            )
            mid_cache[tm_q] = res
        return res

    def get_jet(ta: fmpq, tb: fmpq, t_iv: arb):
        key = (ta, tb)
        res = jet_cache.get(key)
        if res is None:
            res = _build_disk_rad(
                bq, Jet2(t_iv, ONE, ZERO),
                bq.horner_jet_t(bq.q_num, bq.q_num_d1, bq.q_num_d2, t_iv), bq.horner_jet_t(bq.q_den, bq.q_den_d1, bq.q_den_d2, t_iv),
                bq.horner_jet_t(bq.q_num_d1, bq.q_num_d2, bq.q_num_d3, t_iv), bq.horner_jet_t(bq.q_den_d1, bq.q_den_d2, bq.q_den_d3, t_iv),
                bq.horner_jet_t(bq.q_num_d2, bq.q_num_d3, bq.q_num_d4, t_iv), bq.horner_jet_t(bq.q_den_d2, bq.q_den_d3, bq.q_den_d4, t_iv),
                bq.horner_jet_t(bq.r_w, bq.r_w_d1, bq.r_w_d2, t_iv), bq.horner_jet_t(bq.r_w_d1, bq.r_w_d2, bq.r_w_d3, t_iv),
            )
            jet_cache[key] = res
        return res

    total_leaves, _ = adaptive_verify_2d_jet2(
        f"Slab{slab_idx}_H",
        lambda tmq, cmq, tm, cm: cw[0] * get_mid(tmq, tm)[5] + eval_bivar_cheb(mat_w, Dual2(tm, ONE, ZERO) * Dual2(cm, ZERO, ONE), Dual2(tm, ONE, ZERO) * (ONE - Dual2(cm, ZERO, ONE)), False)[0],
        lambda ta, tb, tiv, ca, cb, civ: cw[0] * get_jet(ta, tb, tiv)[5] + eval_bivar_cheb(mat_w, Jet2(tiv, ONE, ZERO) * Jet2(civ, ZERO, ONE), Jet2(tiv, ONE, ZERO) * (ONE - Jet2(civ, ZERO, ONE)), False)[0],
        init_nx=4,
        init_ny=4,
    )

    min_e = min_ext
    for e_idx, (hep, c1_0, mat_u1, c2_0, mat_u2, alp) in enumerate(eps):
        def eval_ep(t, c, rad_tup, hep=hep, c1_0=c1_0, mat_u1=mat_u1, c2_0=c2_0, mat_u2=mat_u2, alp=alp):
            u, u2, p2, W0, W1_rad, Hw0, gp, gpp, K0, u0_t, u0_td = rad_tup
            x2 = t * c
            z2 = t * (ONE - c)
            q = x2 - z2
            Pw, Pw_x, Pw_z, Pw_xx, Pw_zz = eval_bivar_cheb(mat_w, x2, z2, True)
            H_val = cw[0] * Hw0 + Pw
            w_val = u2 * H_val
            w11 = cw[0] * (TWO * gp + FOUR * x2 * gpp) + ((EIGHT * x2 - FOUR * u) * Pw - SIXTEEN * x2 * u * Pw_x + TWO * u2 * (Pw_x + TWO * x2 * Pw_xx))
            w22 = cw[0] * (TWO * gp + FOUR * z2 * gpp) + ((EIGHT * z2 - FOUR * u) * Pw - SIXTEEN * z2 * u * Pw_z + TWO * u2 * (Pw_z + TWO * z2 * Pw_zz))
            Pu1, Pu1_x, _ = eval_bivar_cheb(mat_u1, x2, z2, False)
            Pu2, _, Pu2_z = eval_bivar_cheb(mat_u2, x2, z2, False)
            K1_r = c1_0 * TWO * K0 + Pu1
            dU1 = c1_0 * (TWO * u0_t + FOUR * x2 * u0_td) + (-TWO * x2 + u) * Pu1 + TWO * x2 * u * Pu1_x
            K2_r = c2_0 * TWO * K0 + Pu2
            dU2 = c2_0 * (TWO * u0_t + FOUR * z2 * u0_td) + (-TWO * z2 + u) * Pu2 + TWO * z2 * u * Pu2_z
            return (
                W0 + hep * (q * W1_rad) + alp * (q * p2) - j01_sq * w_val
                - HALF * ((ONE - hep) * w11 + (ONE + hep) * w22)
                - (ONE - hep) * (dU1 + x2 * sqr_val(K1_r) / H_val)
                - (ONE + hep) * (dU2 + z2 * sqr_val(K2_r) / H_val)
            )

        lv, mn = adaptive_verify_2d_jet2(
            f"Slab{slab_idx}_ep{e_idx}",
            lambda tmq, cmq, tm, cm, fn=eval_ep: fn(Dual2(tm, ONE, ZERO), Dual2(cm, ZERO, ONE), get_mid(tmq, tm)),
            lambda ta, tb, tiv, ca, cb, civ, fn=eval_ep: fn(Jet2(tiv, ONE, ZERO), Jet2(civ, ZERO, ONE), get_jet(ta, tb, tiv)),
            init_nx=16,
            init_ny=16,
        )
        total_leaves += lv
        if mn < min_e:
            min_e = mn

    return total_leaves, min_e


def verify_ellipse_slab(bq: RigorousBesselQuotients, slab_idx: int, slab: dict, denom: int) -> tuple[int, float]:
    ha_q = fmpq(int(slab["h_a_num"]), int(slab["h_den"]))
    hb_q = fmpq(int(slab["h_b_num"]), int(slab["h_den"]))
    R1_q = fmpq(int(slab["R1_num"]), int(slab["R1_den"]))
    R2_q = fmpq(int(slab["R2_num"]), int(slab["R2_den"]))
    if not (R1_q >= R2_q and R2_q > fmpq(1, 1)):
        fail(f"Slab {slab_idx}: require R1 >= R2 > 1")
    R1 = arb(R1_q); R2 = arb(R2_q)
    inv_R1 = ONE / R1; inv_R2 = ONE / R2
    inv_R1_2 = inv_R1 * inv_R1; inv_R2_2 = inv_R2 * inv_R2
    R1_2 = R1 * R1; R2_2 = R2 * R2

    deg_ew = int(slab["deg_ew"])
    deg_eu = int(slab["deg_eu"])
    cw = [arb(fmpq(int(v), denom)) for v in slab["cw"]]
    mat_ew = precompute_cheb_triangle(deg_ew, cw[3:])

    eps = []
    for hq, ep_d in [(ha_q, slab["endpoints"][0]), (hb_q, slab["endpoints"][1])]:
        cu1 = [arb(fmpq(int(v), denom)) for v in ep_d["cu1"]]
        cu2 = [arb(fmpq(int(v), denom)) for v in ep_d["cu2"]]
        alp = arb(fmpq(int(ep_d["alpha"]), denom))
        eps.append((hq, arb(hq), cu1[:3], precompute_cheb_triangle(deg_eu, cu1[3:]), cu2[:3], precompute_cheb_triangle(deg_eu, cu2[3:]), alp))

    min_all = float("inf")
    for _, _, _, _, _, _, alp in eps:
        ea = bq.delta - abs(alp)
        if not arb_gt_zero(ea):
            fail(f"Slab {slab_idx} asymptotic positivity failed")
        min_all = min(min_all, float(ea.lower()))

    n_arc = 512
    for k in range(n_arc):
        c_iv = arb_interval(fmpq(k, n_arc), fmpq(k + 1, n_arc))
        x2_b = R1_2 * c_iv; z2_b = R2_2 * (ONE - c_iv)
        inv_r2 = ONE / (x2_b + z2_b)
        qr2 = (x2_b - z2_b) * inv_r2
        W0_b = bq.delta - inv_r2; W1_b = -qr2 * inv_r2; Fd_b = qr2
        for _, hep, _, _, _, _, alp in eps:
            eb = W0_b + hep * W1_b + alp * Fd_b
            if not arb_gt_zero(eb):
                fail(f"Slab {slab_idx} 1D ellipse boundary check failed on slice {k}")
            min_all = min(min_all, float(eb.lower()))

    j01_sq = bq.j01 * bq.j01
    mid_cache: dict[fmpq, tuple] = {}
    jet_cache: dict[tuple[fmpq, fmpq], tuple] = {}

    def get_mid(tm_q: fmpq, tm: arb):
        res = mid_cache.get(tm_q)
        if res is None:
            res = _build_disk_rad(
                bq, Dual2(tm, ONE, ZERO),
                bq.horner_mid_dual_t(bq.q_num, bq.q_num_d1, tm), bq.horner_mid_dual_t(bq.q_den, bq.q_den_d1, tm),
                bq.horner_mid_dual_t(bq.q_num_d1, bq.q_num_d2, tm), bq.horner_mid_dual_t(bq.q_den_d1, bq.q_den_d2, tm),
                bq.horner_mid_dual_t(bq.q_num_d2, bq.q_num_d3, tm), bq.horner_mid_dual_t(bq.q_den_d2, bq.q_den_d3, tm),
                bq.horner_mid_dual_t(bq.r_w, bq.r_w_d1, tm), bq.horner_mid_dual_t(bq.r_w_d1, bq.r_w_d2, tm),
            )
            mid_cache[tm_q] = res
        return res

    def get_jet(ta: fmpq, tb: fmpq, t_iv: arb):
        key = (ta, tb)
        res = jet_cache.get(key)
        if res is None:
            res = _build_disk_rad(
                bq, Jet2(t_iv, ONE, ZERO),
                bq.horner_jet_t(bq.q_num, bq.q_num_d1, bq.q_num_d2, t_iv), bq.horner_jet_t(bq.q_den, bq.q_den_d1, bq.q_den_d2, t_iv),
                bq.horner_jet_t(bq.q_num_d1, bq.q_num_d2, bq.q_num_d3, t_iv), bq.horner_jet_t(bq.q_den_d1, bq.q_den_d2, bq.q_den_d3, t_iv),
                bq.horner_jet_t(bq.q_num_d2, bq.q_num_d3, bq.q_num_d4, t_iv), bq.horner_jet_t(bq.q_den_d2, bq.q_den_d3, bq.q_den_d4, t_iv),
                bq.horner_jet_t(bq.r_w, bq.r_w_d1, bq.r_w_d2, t_iv), bq.horner_jet_t(bq.r_w_d1, bq.r_w_d2, bq.r_w_d3, t_iv),
            )
            jet_cache[key] = res
        return res

    def eval_inner_H(t, c, rad_tup):
        u = rad_tup[0]; Hw0 = rad_tup[5]
        x2 = t * c; z2 = t * (ONE - c)
        xh = x2 * inv_R1_2; zh = z2 * inv_R2_2
        ru2 = sqr_val(u / (ONE - (xh + zh)))
        return eval_bivar_cheb(mat_ew, xh, zh, False)[0] + cw[0] * ru2 * Hw0 + cw[1] * ru2 + cw[2] * ru2 * (x2 - z2)

    def eval_outer_H(s, c):
        r_ell_sq = ONE / (c * inv_R1_2 + (ONE - c) * inv_R2_2)
        t = ONE + s * (r_ell_sq - ONE)
        return eval_bivar_cheb(mat_ew, (t * c) * inv_R1_2, (t * (ONE - c)) * inv_R2_2, False)[0]

    total_leaves = 0
    total_leaves += adaptive_verify_2d_jet2(
        f"Slab{slab_idx}_inner_H",
        lambda tmq, cmq, tm, cm: eval_inner_H(Dual2(tm, ONE, ZERO), Dual2(cm, ZERO, ONE), get_mid(tmq, tm)),
        lambda ta, tb, tiv, ca, cb, civ: eval_inner_H(Jet2(tiv, ONE, ZERO), Jet2(civ, ZERO, ONE), get_jet(ta, tb, tiv)),
        init_nx=4,
        init_ny=4,
    )[0]
    total_leaves += adaptive_verify_2d_jet2(
        f"Slab{slab_idx}_outer_H",
        lambda smq, cmq, sm, cm: eval_outer_H(Dual2(sm, ONE, ZERO), Dual2(cm, ZERO, ONE)),
        lambda sa, sb, siv, ca, cb, civ: eval_outer_H(Jet2(siv, ONE, ZERO), Jet2(civ, ZERO, ONE)),
        init_nx=4,
        init_ny=4,
    )[0]

    for e_idx, (hq, hep, c1_d, mat_u1, c2_d, mat_u2, alp) in enumerate(eps):
        def eval_inner_ep(t, c, rad_tup, hq=hq, hep=hep, c1_d=c1_d, mat_u1=mat_u1, c2_d=c2_d, mat_u2=mat_u2, alp=alp):
            u, u2, p2, W0, W1_rad, Hw0, gp, gpp, K0, u0_t, u0_td = rad_tup
            x2 = t * c; z2 = t * (ONE - c)
            xh = x2 * inv_R1_2; zh = z2 * inv_R2_2
            ue = ONE - (xh + zh); ue2 = sqr_val(ue)
            ru = u / ue; ru2 = sqr_val(ru)
            q = x2 - z2
            Pew, Pew_x, Pew_z, Pew_xx, Pew_zz = eval_bivar_cheb(mat_ew, xh, zh, True)
            H_val = Pew + cw[0] * ru2 * Hw0 + cw[1] * ru2 + cw[2] * ru2 * q
            w_val = ue2 * Pew + cw[0] * u2 * Hw0 + cw[1] * u2 + cw[2] * u2 * q
            w11 = inv_R1_2 * ((EIGHT * xh - FOUR * ue) * Pew - SIXTEEN * xh * ue * Pew_x + TWO * ue2 * (Pew_x + TWO * xh * Pew_xx)) + cw[0] * (TWO * gp + FOUR * x2 * gpp) + cw[1] * (EIGHT * x2 - FOUR * u) + cw[2] * (TWO * u2 - FOUR * u * (q + FOUR * x2) + EIGHT * x2 * q)
            w22 = inv_R2_2 * ((EIGHT * zh - FOUR * ue) * Pew - SIXTEEN * zh * ue * Pew_z + TWO * ue2 * (Pew_z + TWO * zh * Pew_zz)) + cw[0] * (TWO * gp + FOUR * z2 * gpp) + cw[1] * (EIGHT * z2 - FOUR * u) + cw[2] * (-TWO * u2 - FOUR * u * (q - FOUR * z2) + EIGHT * z2 * q)
            Pu2, _, Pu2_z = eval_bivar_cheb(mat_u2, xh, zh, False)
            K2_r = inv_R2 * Pu2 + ru * (c2_d[0] * TWO * K0 + c2_d[1] + c2_d[2] * q)
            dU2 = inv_R2 * ((-TWO * zh + ue) * Pu2 + TWO * zh * ue * Pu2_z) + c2_d[0] * (TWO * u0_t + FOUR * z2 * u0_td) + c2_d[1] * (-TWO * z2 + u) + c2_d[2] * ((x2 - THREE * z2) * u - TWO * z2 * q)
            if hq == fmpq(1, 1):
                term1 = ZERO
            else:
                Pu1, Pu1_x, _ = eval_bivar_cheb(mat_u1, xh, zh, False)
                K1_r = inv_R1 * Pu1 + ru * (c1_d[0] * TWO * K0 + c1_d[1] + c1_d[2] * q)
                dU1 = inv_R1 * ((-TWO * xh + ue) * Pu1 + TWO * xh * ue * Pu1_x) + c1_d[0] * (TWO * u0_t + FOUR * x2 * u0_td) + c1_d[1] * (-TWO * x2 + u) + c1_d[2] * ((THREE * x2 - z2) * u - TWO * x2 * q)
                term1 = (ONE - hep) * (dU1 + x2 * sqr_val(K1_r) / H_val)
            return W0 + hep * (q * W1_rad) + alp * (q * p2) - j01_sq * w_val - HALF * ((ONE - hep) * w11 + (ONE + hep) * w22) - term1 - (ONE + hep) * (dU2 + z2 * sqr_val(K2_r) / H_val)

        lv1, mn1 = adaptive_verify_2d_jet2(
            f"Slab{slab_idx}_inner_ep{e_idx}",
            lambda tmq, cmq, tm, cm, fn=eval_inner_ep: fn(Dual2(tm, ONE, ZERO), Dual2(cm, ZERO, ONE), get_mid(tmq, tm)),
            lambda ta, tb, tiv, ca, cb, civ, fn=eval_inner_ep: fn(Jet2(tiv, ONE, ZERO), Jet2(civ, ZERO, ONE), get_jet(ta, tb, tiv)),
            init_nx=12,
            init_ny=12,
        )
        total_leaves += lv1
        min_all = min(min_all, mn1)

        def eval_outer_ep(s, c, hq=hq, hep=hep, mat_u1=mat_u1, mat_u2=mat_u2, alp=alp):
            inv_rell2 = c * inv_R1_2 + (ONE - c) * inv_R2_2
            r_ell_sq = ONE / inv_rell2
            t = ONE + s * (r_ell_sq - ONE)
            x2 = t * c; z2 = t * (ONE - c)
            xh = x2 * inv_R1_2; zh = z2 * inv_R2_2
            ue = (ONE - s) * (ONE - inv_rell2)
            ue2 = sqr_val(ue)
            inv_t = ONE / t
            qt = (x2 - z2) * inv_t
            W0 = bq.delta - inv_t; W1 = -qt * inv_t; Fd = qt
            Pew, Pew_x, Pew_z, Pew_xx, Pew_zz = eval_bivar_cheb(mat_ew, xh, zh, True)
            H_val = Pew; w_val = ue2 * Pew
            w11 = inv_R1_2 * ((EIGHT * xh - FOUR * ue) * Pew - SIXTEEN * xh * ue * Pew_x + TWO * ue2 * (Pew_x + TWO * xh * Pew_xx))
            w22 = inv_R2_2 * ((EIGHT * zh - FOUR * ue) * Pew - SIXTEEN * zh * ue * Pew_z + TWO * ue2 * (Pew_z + TWO * zh * Pew_zz))
            Pu2, _, Pu2_z = eval_bivar_cheb(mat_u2, xh, zh, False)
            K2_r = inv_R2 * Pu2
            dU2 = inv_R2 * ((-TWO * zh + ue) * Pu2 + TWO * zh * ue * Pu2_z)
            if hq == fmpq(1, 1):
                term1 = ZERO
            else:
                Pu1, Pu1_x, _ = eval_bivar_cheb(mat_u1, xh, zh, False)
                K1_r = inv_R1 * Pu1
                dU1 = inv_R1 * ((-TWO * xh + ue) * Pu1 + TWO * xh * ue * Pu1_x)
                term1 = (ONE - hep) * (dU1 + x2 * sqr_val(K1_r) / H_val)
            return W0 + hep * W1 + alp * Fd - j01_sq * w_val - HALF * ((ONE - hep) * w11 + (ONE + hep) * w22) - term1 - (ONE + hep) * (dU2 + z2 * sqr_val(K2_r) / H_val)

        lv2, mn2 = adaptive_verify_2d_jet2(
            f"Slab{slab_idx}_outer_ep{e_idx}",
            lambda smq, cmq, sm, cm, fn=eval_outer_ep: fn(Dual2(sm, ONE, ZERO), Dual2(cm, ZERO, ONE)),
            lambda sa, sb, siv, ca, cb, civ, fn=eval_outer_ep: fn(Jet2(siv, ONE, ZERO), Jet2(civ, ZERO, ONE)),
            init_nx=16,
            init_ny=16,
        )
        total_leaves += lv2
        min_all = min(min_all, mn2)

    return total_leaves, min_all


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", help="Path to certificate_data.json")
    parser.add_argument("--tamper-overclaim-delta", type=str, default="0", help="Subtract positive rational from Delta")
    parser.add_argument("--tamper-drop-slab", type=int, default=-1, help="Drop a slab index to test h-cover check")
    parser.add_argument("--tamper-zero-vector-field", type=int, default=-1, help="Zero out vector field U on given slab")
    args = parser.parse_args()

    t0 = time.monotonic()
    doc = json.loads(Path(args.certificate).read_text(encoding="utf-8"))
    if doc.get("format") != "ppw-planar-barta-slab-cover-v1":
        fail("unexpected certificate format tag")

    denom_pow2 = int(doc["denom_pow2"])
    if denom_pow2 < 1 or denom_pow2 > 60:
        fail("invalid denom_pow2")
    denom = 1 << denom_pow2

    slabs = list(doc["slabs"])
    if 0 <= args.tamper_drop_slab < len(slabs):
        slabs.pop(args.tamper_drop_slab)
    if not slabs:
        fail("empty slab list")

    cur_h = fmpq(0, 1)
    for idx, sl in enumerate(slabs):
        ha = fmpq(int(sl["h_a_num"]), int(sl["h_den"]))
        hb = fmpq(int(sl["h_b_num"]), int(sl["h_den"]))
        if ha != cur_h:
            fail(f"h-cover gap or mismatch at slab {idx}: expected {cur_h}, got {ha}")
        if not (hb > ha):
            fail(f"non-positive slab width at slab {idx}")
        cur_h = hb
    if cur_h != fmpq(1, 1):
        fail(f"h-cover does not terminate at h = 1")

    if 0 <= args.tamper_zero_vector_field < len(slabs):
        sl_t = slabs[args.tamper_zero_vector_field]
        if sl_t["kind"] == "regime1_oh2_disk":
            sl_t["c_pa"] = [0] * len(sl_t["c_pa"])
            sl_t["c_k21"] = [0] * len(sl_t["c_k21"])
            sl_t["c_k22"] = [0] * len(sl_t["c_k22"])
        else:
            for ep in sl_t["endpoints"]:
                ep["cu1"] = [0] * len(ep["cu1"])
                ep["cu2"] = [0] * len(ep["cu2"])

    dstr = args.tamper_overclaim_delta
    delta_shift = arb(fmpq(dstr)) if "/" in dstr else arb(fmpq(int(dstr), 1))
    j01, j11, gamma, _ = certify_first_bessel_zeros()
    bq = RigorousBesselQuotients(j01, j11, gamma, delta_shift)

    total_leaves = 0
    global_min = float("inf")
    for idx, sl in enumerate(slabs):
        kind = sl["kind"]
        if idx == 0 and kind != "regime1_oh2_disk":
            fail("slab 0 must be regime1_oh2_disk covering h -> 0+")
        if kind == "regime1_oh2_disk":
            lv, mn = verify_regime1_slab(bq, sl, denom)
        elif kind == "regime2_disk":
            lv, mn = verify_disk_slab(bq, idx, sl, denom)
        elif kind == "regime2_ellipse":
            lv, mn = verify_ellipse_slab(bq, idx, sl, denom)
        else:
            fail(f"unknown slab kind: {kind}")
        total_leaves += lv
        if mn < global_min:
            global_min = mn
        print(
            f"  [PASS] slab={idx} kind={kind:16s} h=[{sl['h_a_num']}/{sl['h_den']}, {sl['h_b_num']}/{sl['h_den']}] "
            f"leaves={lv:7d} min_lower={mn:.3e}",
            flush=True,
        )

    two_k2 = TWO * (j11 * j11) / (j01 * j01)
    elapsed = time.monotonic() - t0
    print(
        f"ARB_128BIT_CERTIFIED: PlanarPPW <= 2*j11^2/j01^2 ({float(two_k2.mid()):.12f}) | "
        f"slabs={len(slabs)} cover=[0,1] total_leaves={total_leaves} min_certified_margin={global_min:.3e} wall={elapsed:.2f}s"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
