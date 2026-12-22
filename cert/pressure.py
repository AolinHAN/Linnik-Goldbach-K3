"""Integer-only Collatz-Wielandt certificate for exponential moments."""

import math
from fractions import Fraction as F
from exact import U, cosine, log_bounds, need

ANGLES = 64
STEP = 100
NMAX = 200
DEG = 10
EXP = 20
SCALE = 1 << 50
UNIT = 10**10


def bessel(s, n):
    v = (s / 2) ** n / math.factorial(n)
    w = v
    # Both Taylor factors are truncated at EXP.
    for j in range(1, EXP - n + 1):
        v *= s * s / (4 * j * (j + n))
        w += v
    return w


def coord(b, phase):
    """b is an exact nonnegative rational, phase is a cosine interval in U units."""
    a, c = phase
    d = b.numerator * SCALE
    m = b.denominator * U
    h = (a * d + m // 2) // m
    need((h - 6) * m < a * d <= c * d < (h + 6) * m)
    return h


def rn(x, y):
    return 1 + math.isqrt(x * x + y * y)


def act(rows, v):
    # The index order of v is 0,1,...,DEG,-DEG,...,-1.
    f = v + [(x, -y) for x, y in v[:0:-1]]
    ans = []
    for row in rows:
        re = im = 0
        for (x, y), (a, b) in zip(row, f):
            re += x * a - y * b
            im += x * b + y * a
        ans.append((re, im))
    return ans


def cq(V):
    def at(i):
        if abs(i) > EXP:
            return 0, 0
        a, b = V[abs(i)]
        return (a, b) if i >= 0 else (a, -b)

    ns = [*range(DEG + 1), *range(-DEG, 0)]
    high = (DEG + EXP) // 2
    rows = [tuple(at(2 * m - n) for n in ns) for m in range(high + 1)]
    # Only the final vector is needed as a witness. The iteration is deterministic.
    v = [(SCALE, 0)] + [(0, 0)] * DEG
    for it in range(48):
        g = act(rows[: DEG + 1], v)
        den = g[0][0]
        need(den > 0)
        z = [((a * SCALE + den // 2) // den, (b * SCALE + den // 2) // den) for a, b in g]
        if z == v:
            break
        v = z
    need(v[0] == (SCALE, 0))
    minimum = SCALE - 2 * sum(rn(x, y) for x, y in v[1:])
    need(100 * minimum > SCALE)
    g = act(rows, v)
    lam = g[0][0]
    need(g[0][1] == 0 and lam > 0)
    residual = 0
    for m in range(1, high + 1):
        re, im = g[m]
        a, b = v[m] if m <= DEG else (0, 0)
        residual += 2 * rn(re * SCALE - lam * a, im * SCALE - lam * b)
    err = F(8 * 2**21, math.factorial(21)) + F(9 * (2 * EXP + 1), SCALE)
    bound = F(lam, SCALE**2) + (F(residual, SCALE**3) + 2 * err) * SCALE / minimum
    hi = log_bounds(bound.numerator, bound.denominator)[1]
    return (hi * UNIT + U - 1) // U


def make(j, B):
    ph = [(cosine(j * n, ANGLES), cosine(j * n + ANGLES // 2, ANGLES)) for n in range(EXP + 1)]
    for row in B:
        yield cq([(coord(v, a), coord(v, b)) for v, (a, b) in zip(row, ph)])


if __name__ == "__main__":
    B = [[bessel(F(j, STEP), n) for n in range(EXP + 1)] for j in range(1, NMAX + 1)]
    for j in range(ANGLES + 1):
        print(0, *make(j, B), flush=True)
