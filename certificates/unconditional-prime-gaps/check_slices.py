"""Real-variable checks of the two slabs for an affine 49-site instance."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from math import factorial as f, comb
import subprocess
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


raw = defaultdict(dict)
tests = {}
for line in subprocess.check_output([sys.argv[1], "--affine-example"], text=True).splitlines():
    code, name, *fields, val = line.split()
    if code == "RAW":
        raw[name][tuple(map(int, fields))] = Q(val)
    else:
        require(code == "TEST", "unexpected output")
        tests[name, int(fields[0])] = Q(val)
require(set(raw) == set("LHDMB"), "missing raw density")
cases = ("L", "D", "LL", "HH", "BB", "MH", "LHH+BHH", "HHHH")
require(set(tests) == {(label, i) for label in cases for i in range(3)}, "missing test")


@cache
def emitted(name):
    if not name:
        return {(0,) * 6: Q(1)}
    out = defaultdict(Q)
    for left, m in raw[name[0]].items():
        for right, n in emitted(name[1:]).items():
            out[tuple(a + b for a, b in zip(left, right))] += m * n
    return {k: x for k, x in out.items() if x}


@cache
def powers(a, b, k):
    return [comb(k, h) * a ** (k - h) * b ** h for h in range(k + 1)]


def polyprod(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


@cache
def weight(x, y, i, j, k, ell):
    # x = s+p+q, y = t+p-q. The four ray parameters are nonnegative.
    # Integrate the diagonal p up to the smaller remaining budget after q.
    if x <= 0 or x + y <= 0:
        return Q(0)
    require(min(i, j, k) > 0 and ell >= 0, "unsupported ray")

    def slab(sign, lo, hi):
        a, b, u, v = (y, x, j, i) if sign > 0 else (x, y, i, j)
        if not ell and (a > b or a <= 0):
            return Q(0)
        if ell and hi <= lo:
            return Q(0)
        z = Q(0)
        if ell:
            lo, hi = sorted([a + sign * lo, a + sign * hi])
            require(0 <= lo < hi and 2 * hi <= x + y, "invalid slab")
        for h in range(v):
            m, n = k + u + h - 1, v - 1 - h
            mult = Q(comb(u + h - 1, h), f(n) * f(m))
            if not ell:
                z += mult * a ** m * (b - a) ** n
                continue
            poly = polyprod(powers(-sign * a, sign, ell - 1), powers(x + y, -2, n))
            z += mult * sum(Q(e * (hi ** (m+w+1) - lo ** (m+w+1)), m+w+1)
                            for w, e in enumerate(poly)) / f(ell - 1)
        return z

    if not ell:
        return slab(1 if x >= y else -1, 0, 0)
    require((x - y) % 2 == 0, "nonintegral split")
    start = max(0, -y)
    split = max(start, (x - y) // 2)
    return slab(1, start, split) + slab(-1, split, x)


def profile(k):
    # The sum over all choices of the i-th tag is affine in total mass,
    # so the profile is a single univariate polynomial in the unused budget.
    budget = [132, 118][k]
    ret = defaultdict(int)
    for i in range(5):
        slope = (1 if i % 2 else -1) * i
        lin = [49*(i+1) + slope*budget, -slope] if i else [1]
        c = polyprod(lin, [(k+2)*(i+2)-11, i*i-5*k-3])
        for deg, coeff in enumerate(c):
            ret[deg+7] += coeff * f(deg+6)
    return ret


def value(name, z):
    if "+" in name:
        return sum(value(t, z) for t in name.split("+"))
    left, right = z // 2, (z + 1) // 2
    x, y = [132, 118][left], [132, 118][right]
    total = Q(0)
    for (a, b, s, t, p, r), c in emitted(name).items():
        for i, u in profile(left).items():
            for j, w in profile(right).items():
                total += u*w*c*weight(x-a, y-b, i+s, j+t, p+49-len(name), r)
    return total


for key, expected in tests.items():
    require(value(*key) == expected, f"failed independent integration for {key}")
print("PASS 24 direct slab integrations")
