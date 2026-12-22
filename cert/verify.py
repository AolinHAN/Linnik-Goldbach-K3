"""Exact polynomial, sieve and final numerical checks for the three-power argument."""

from math import comb, factorial, isqrt
from fractions import Fraction as F
from pathlib import Path
from exact import U, cosine, log_bounds, LN2, need
from bisect import bisect_right, bisect_left
from sieve import sieve_upper
import re
from pressure import ANGLES, STEP, NMAX, UNIT

CERT = Path(__file__).resolve().parent
RESULT = CERT / "results"
NET = ANGLES
B = F(24, 1000)
K = 18
S = 10**10
L2_LO = F(LN2[0], U)
L2_HI = F(LN2[1], U)
need(0 < L2_LO <= L2_HI < F(693147181, 10**9) and S == UNIT)


def read(path):
    for line in path.read_text().splitlines():
        if line.strip():
            yield list(map(int, line.split()))


def ceiling(a, b):
    return -((-a) // b)


def euler_check():
    # H_n - log(n) - 1/(2n+1) decreases to Euler's constant.
    n = 128
    harmonic = sum(F(1, k) for k in range(1, n + 1))
    need(harmonic <= F("5.4331471"))
    gamma_hi = harmonic - 7 * L2_LO - F(1, 2 * n + 1)
    need(gamma_hi < F("0.57723") and L2_LO - F("0.57723") > F("0.115917"))
    need(sum(F("0.115917") ** j / factorial(j) for j in range(6)) > F("1.1229"))
    need(
        2 * L2_HI < F("1.4")
        and 25 * L2_LO > F("17.32")
        and F("15.5") < F("1.2") * (F("17.32") - F("4.4"))
    )


def parameter_check():
    # Slacks for the cyclic windows and the stopped divisor expansion.
    eta = kappa = F(1, 10**6)
    gamma = F(1, 10**7)
    delta = F(9791, 10**9)
    need(3 * gamma < kappa and 2 * gamma < eta)
    for T in range(60, 267, 2):
        t = F(T, 800)
        need(8 * kappa < delta - kappa and (1 + kappa) * (t + 2 * kappa) < t + 7 * kappa)
        need((1 - kappa) * t > t - 7 * kappa)
    # Check each affine constraint at both ends of each branch.
    scale = F(4999, 5000)
    c = scale * F(25, 128)
    peak = scale * F(153, 256)
    intercept = scale * F(243, 256)
    slope = F(9, 5)
    edge = F("0.2191")
    gap = F("0.000012")

    def level(l):
        return min((scale + l) / 2, intercept - slope * l)

    need(level(c) == peak and (scale + c) / (2 * c) - 3 == F(3, 50))
    for l in [F(0), F("0.14"), c, edge]:
        r = level(l)
        need(r + gap < F("0.5979") and r - l > F("0.335"))
        need(2 * r - l + 2 * gap <= F("0.99983") and r + 2 * l + gap <= F("0.993"))
    need(2 * c < (scale - c) / 2 and F("0.49") - 2 * c > F("0.09"))
    need(3 * L2_LO > 2 and 2 / F("0.09") ** 2 + 1 < 300)
    need(F("0.335") > F(1, 3) + F("0.001") + F("0.0002"))
    # Conversion from powers of x to powers of the dyadic length H in (A.5)–(A.8).
    eps, iota = F(1, 10**6), F(1, 10**9)
    shift, width = F(1, 10**7), F(1, 10**8)
    cutoff = F("0.4995")
    need(F("0.5001") + cutoff < 1)
    need(shift < F("0.30") * eps)
    need(cutoff * (1 - shift) - 3 * width >= F("0.499499"))
    need(F("0.000009") + shift <= gap)
    need(F("0.5979") + 2 * shift + iota <= F("0.598"))
    need(F("0.99983") + 3 * shift + 2 * iota + F("0.00015") + F("0.60") * eps <= 1)
    dual = (F("0.993") + 4 * shift - F("0.499499")) / 2
    need(dual + F("0.675") * eps <= F("0.24694"))
    # If the second level is larger, s < (intercept - (scale+t)/2)/slope.
    need(3 * c / 2 + (intercept - (scale + c) / 2) / slope < scale / 2)
    for y in [F(1, 512), F(1, 2)]:
        w0 = (F(128, 25) - F(128, 115) * y) / scale
        need(0 < 1 - y < c * w0 and 1 / w0 < edge)
        need((scale * w0 - 3 + y) / 2 == F(53, 50) - F(13, 230) * y)
    need(F(1, 1) / F("7.01") > F("0.14") and F(1, 4) / F("7.01") > F("0.035"))
    need(2 / scale - 1 / intercept == F(230, 243) / scale)
    need((4 + F(3, 50) ** 2 - F("0.56145")) / scale - F("0.028") < F("3.415"))


def basis():
    a = [[1], [0, 1]]
    for j in range(2, K + 1):
        row = [0] + [2 * x for x in a[-1]]
        for k, x in enumerate(a[-2]):
            row[k] -= x
        a.append(row)
    return [[a[j][k] if j >= k else 0 for j in range(K + 1)] for k in range(K + 1)]


CHEB = basis()


def ordinary(coef):
    return [sum(a * b for a, b in zip(line, coef)) for line in CHEB]


def positive(coeff):
    # On each half put y = sign*u and expand in u^k (1-u)^(16-k).
    need(len(coeff) == 17)
    for sign in (-1, 1):
        for k in range(17):
            b = sum(comb(16 - i, k - i) * v * sign**i for i, v in enumerate(coeff[: k + 1]))
            need(b > 0)


def edge_checks(a, twob):
    # In the exterior coordinate 0<u<=1, E(v) is the tail sum
    # of j*a[j]*sign**j. Test monotonicity and both supporting lines.
    for sign in (-1, 1):
        b = [j * a[j] * sign**j for j in range(K + 1)]
        E = [sum(b[l + 1 :]) for l in range(K)]
        slope = sum(E)
        need(E[0] == twob and slope == sum(j * b[j] for j in range(K + 1)))
        need(E[0] + sum(min(v, 0) for v in E[1:]) >= 0)
        need(slope + 2 * sum(l * min(E[l], 0) for l in range(K)) >= 0)


def cheb_checks(a, twob):
    poly = ordinary(a)
    positive([k * (k - 1) * poly[k] for k in range(2, K + 1)])
    w = ordinary([twob] + [-k * a[k] for k in range(1, K + 1)])
    for k in range(2, K + 1):
        w[k] += w[k - 2]
    need(w[-2:] == [0, 0])
    positive(w[:-2])
    return poly


def read_pressure():
    mat = list(read(RESULT / "pressure.txt"))
    need(len(mat) == NET + 1 and all(len(row) == NMAX + 1 and row[0] == 0 for row in mat))
    tables = []
    for j in range(NET + 1):
        p = mat[NET - j][:0:-1] + mat[j]
        need(all(x - 2 * y + z > 0 for x, y, z in zip(p, p[1:], p[2:])))
        xs = [STEP * (y - x) for x, y in zip(p, p[1:])]
        tables.append((p, xs))
    return tables


def gap(a, poly, c, r, P):
    # Upper bound on V minus the piecewise-linear rate in [-1,1]
    # and the two slope comparisons at the edges.
    p, xs = P
    m = STEP * r**K
    best = None
    sides = []
    for sign in [-1, 1]:
        der = sum(sign ** (k - 1) * k * k * a[k] for k in range(1, K + 1))
        k = ceiling(STEP * der, r) if sign == 1 else STEP * der // r
        need(-NMAX <= k <= NMAX and sign * STEP * der <= sign * k * r)
        sides.append(k + NMAX)
        val = sum(sign**k * ak for k, ak in enumerate(a))
        v = STEP * (val + p[NMAX + k]) - k * (c + sign * r)
        best = v if best is None else max(best, v)
    best *= r**K
    # Horner with the powers of the common denominator already included.
    q = [v * r ** (K - i) for i, v in enumerate(poly)][::-1]
    # At a knot k the lines k and k+1 agree, so evaluate only once.
    den = r**K
    lo = bisect_right(xs, c - r)
    hi = bisect_left(xs, c + r)

    def at(x, i):
        v = 0
        for h in q:
            v = v * (x - c) + h
        return STEP * v + (STEP * p[i] - (i - NMAX) * x) * den

    best = max(best, at(c - r, lo), at(c + r, hi))
    for i in range(lo, hi):
        best = max(best, at(xs[i], i))
    return F(best, m * S), sides


def witness(R, j, c, r, a2, P):
    need(len(a2) == K - 1 and r > 0)
    a = [0, 0] + a2
    a[1] = -sum(k * a[k] for k in range(3, K + 1, 2))
    twob = sum(k * a[k] for k in range(2, K + 1, 2))
    need(0 < 3 * twob < 2 * S)
    edge_checks(a, twob)
    poly = cheb_checks(a, twob)
    mx, sides = gap(a, poly, c, r, P)
    # The potential is increasing to the right of its support.
    z = F(R, 10**6) * cosine(1, 2 * NET)[0] + B * cosine(j, NET)[0]
    y = (z * S - c * U) // r
    need(y > U)
    u = y + isqrt(y * y - U * U)
    need(u > U and u * u + U * U <= 2 * u * y)
    pot = 0
    for coeff in a[:0:-1]:
        pot = (pot + coeff * U) * U // u
    value = F(pot + twob * log_bounds(u, U)[0], S * U)
    need(value > mx)
    return a, twob, sides, mx, u, value


def mask(t, R, j, c, r, a2, P):
    _, twob, _, mx, _, value = witness(R, j, c, r, a2, P)
    J = (value - mx) / L2_HI
    b = F(twob, 2 * S)

    def xlogx(x, i):
        return x * F(log_bounds(x.numerator, x.denominator)[i], U)

    Hnum = xlogx(1 - b, 1) - xlogx(b, 0) - xlogx(1 - 2 * b, 0)
    need(Hnum > 0)
    H = b + Hnum / L2_LO
    need(J > t and J + t > H)
    return min((J - t) * 10**9 // 1, (J - H + t) * 10**9 // 1)


def main():
    euler_check()
    parameter_check()
    P = read_pressure()
    rough = list(read(RESULT / "integrals.txt"))
    coeff = list(read(CERT / "scores.txt"))
    masks = iter(read(CERT / "masks.txt"))
    need(len(rough) == len(coeff) == 104)
    rr = []
    dd = []
    vv = []
    minimum = 10**10
    for x, y in zip(rough, coeff):
        M, T, Y, w, d, g = x
        need(x[:4] == y[:4] and M == 800 and T == 60 + 2 * len(rr) and Y == 122)
        for j in range(NET + 1):
            T1, R, j1, c, r, *a2 = next(masks)
            need(T1 == T and j == j1)
            if j == 0:
                rr.append(F(R, 10**6))
            need(rr[-1] == F(R, 10**6))
            minimum = min(minimum, mask(F(T, M), R, j, c, r, a2, P[j]))
        dd.append(F(d, 10**10))
        vv.append((w * sieve_upper(T) + (100 - w) * sieve_upper(Y)) * F(g, 100 * 10**10))
    need(next(masks, None) is None)
    rr.append(1 + B)
    need(all(x < y for x, y in zip(rr, rr[1:])) and rr[0] - B > F(24, 100))
    dif = [y - x for x, y in zip(rr, rr[1:])]
    a = 1 + B + F(2415, 1000) * rr[0] + sum(x * y for x, y in zip(dif, vv))
    xi = F(1, 1000)
    b = F(693147181, 10**9) * (
        (F(1, 4) + xi / 2) * rr[0] + sum(x * y for x, y in zip(dif, dd)) / 2
    )
    area_a = sum(x * y for x, y in zip(dif, vv)) * 10**30
    area_b = sum(x * y for x, y in zip(dif, dd)) * 10**16
    need(area_a == 227060985479658604539304170530)
    need(area_b == 507910193189410)
    print("A_sum_1e-30", area_a)
    print("B_sum_1e-16", area_b)
    need(minimum >= 9791)
    need(a <= F(1901645081, 10**9) and b <= F(64378441, 10**9))
    print(
        "rows", len(rough), "directions", NET + 1, "mask_minimum_slack_in_billionths", minimum
    )
    print("A_multiplier_upper_1e-9", ceiling(a.numerator * 10**9, a.denominator))
    print("B_multiplier_upper_1e-9", ceiling(b.numerator * 10**9, b.denominator))
    print("first_last_radii", rr[0], rr[-2])
    C = F(19017, 10000)
    lam = F(3465, 100000)
    local = (RESULT / "local.txt").read_text()

    def field(key):
        match = re.search(r"\b" + key + r"([0-9]+(?:/[0-9]+)?)(?:\s|$)", local)
        need(match is not None)
        return F(match.group(1))

    need(field("P=") == 50000 and field("Y=") == 50000 + 2**25 and field("lambda=") == lam)
    need(field("M=") == 24 and field("Q=") == 23205 and field("mesh=") == 256)
    need(field("blocks=") == 2550 and field("maximum_passes=") <= 10)
    need(
        field("states=") == 21
        and field("inverse_finite<=") == F("1.40788461654407") < F("1.408")
    )
    tail = F("0.00078")
    need(0 < field("tail=") / field("units=") <= tail)
    need(field("Khi=") / field("units=") == F("15.43489318324016") < F("15.5"))
    marks = [
        list(map(int, line.split()[1:]))
        for line in local.splitlines()
        if line.startswith("checkpoint ")
    ]
    need(len(marks) == 2049 and marks[0] == [0, 964000000000000, 0])
    need(
        all(
            i == j and marks[i - 1][1] <= a and marks[i - 1][2] <= b
            for i, (j, a, b) in enumerate(marks[1:], 1)
        )
    )
    need(marks[-1] == [2048, field("Khi="), field("finite_cost=")])
    need(field("tail=") == field("finite_cost=") + field("allowance="))
    need(field("finite_cost=") / field("units=") <= F("0.00018212922994"))
    need(field("allowance=") / field("units=") == F("0.00059"))
    need(F("1.2") * (2**25 + 1) <= F("1.201") * (2**25))
    need(5792**2 < 2**25 and F("1.201") * F("2.8") / 5792 < F("0.00059"))
    need(a < C and b <= F("0.064378441") < C * (lam - tail))
    need(
        (RESULT / "pair.txt").read_text().splitlines()
        == ["mesh=512 rectangles=24384 gain>=28002170077/1000000000000", "pair_factor<3.415"]
    )
    m = F("0.9512")
    need(1 - lam * F("1.408") > m and 2 * m > C)
    need(m * (2 * m - C) == F(8323, 12500000))
    need(m * (2 * m - C) - (2 + B) * F("0.00001") > F("0.00064"))
    need(2 * F("0.00064") * lam**2 == F("0.0000015367968") > F("0.000001"))
    need(2 * F("0.00064") * lam**2 - F("0.0000005367968") == F(1, 10**6))
    print("B_allowance", C * (lam - tail))
    print("lower_margin", m * (2 * m - C))
    print("ordered_count_factor_before_exclusions", 2 * F("0.00064") * lam**2)
    print("finite_checks_passed")


if __name__ == "__main__":
    main()
