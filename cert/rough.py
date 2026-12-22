"""Exact integration bounds for the residual scores. Run from the project directory."""

from fractions import Fraction as F
from itertools import product
from math import factorial, comb, lcm
from pathlib import Path
from functools import lru_cache
from tempfile import TemporaryDirectory
import sys, subprocess

CF = 1 << 22
FP = 1 << 23
DEG = 5
FIX = 1 << 56
LC = 120


def need(b):
    if not b:
        raise ArithmeticError("inconsistent certificate")


def up(n, d):
    return (n + d - 1) // d


def tuples(k, n):
    if n == 1:
        yield (k,)
    else:
        for i in range(k + 1):
            for t in tuples(k - i, n - 1):
                yield (i,) + t


def simplex_rule(l):
    # On the (l-1)-simplex, weights with total one.
    if l == 1:
        return [(F(1), (F(1),))]
    a = []
    for i in range(3):
        den = l + 4 - 2 * i
        scale = F(
            (-1) ** i * factorial(l - 1) * den**5, 16 * factorial(i) * factorial(l + 4 - i)
        )
        for m in tuples(2 - i, l):
            a.append((scale, tuple(F(2 * x + 1, den) for x in m)))
    for j in range(6):
        for e in tuples(j, l):
            s = 0
            for b, pt in a:
                val = b
                for i, k in enumerate(e):
                    val *= pt[i] ** k
                s += val
            ref = F(factorial(l - 1), factorial(l + j - 1))
            for k in e:
                ref *= factorial(k)
            need(s == ref)
    return a


def rules():
    info = []
    for l in range(1, 5):
        rule = simplex_rule(l)
        D = lcm(*(a.denominator for a, u in rule))
        for mask in range(1, 16):
            I = [i for i in range(4) if mask >> i & 1]
            if len(I) != l:
                continue
            if l == 1:
                if I == [3]:
                    info.append((mask, l, 1, 0, 0, 1, [(1, [F(0)] * 3 + [F(1)])]))
                continue
            for j in range(1, l):
                vs = [
                    v
                    for v in product([0, 1], repeat=4)
                    if sum(v) == j and all(not v[k] or k in I for k in range(4))
                ]
                cells = []
                if len(vs) == l:
                    cells = [vs]
                else:
                    need((l, j) == (4, 2))
                    for u, v in product([0, 1], repeat=2):
                        cells.append(
                            [
                                p
                                for p in vs
                                if (
                                    (p[0] + p[1] >= u)
                                    and (p[0] + p[1] <= u + 1)
                                    and (p[0] + p[2] >= v)
                                    and (p[0] + p[2] <= v + 1)
                                )
                            ]
                        )
                for verts in cells:
                    need(len(verts) == l)

                    def label(a):
                        y = [p[0] + p[a] for p in verts]
                        need(max(y) - min(y) <= 1)
                        return min(y)

                    def det(m):
                        if not m:
                            return 1
                        return sum(
                            (-1) ** i * v * det([r[:i] + r[i + 1 :] for r in m[1:]])
                            for i, v in enumerate(m[0])
                        )

                    need(
                        abs(det([[x[i] - verts[-1][i] for i in I[:-1]] for x in verts[:-1]]))
                        == 1
                    )
                    data = []
                    for w, pt in rule:
                        val = [sum(a * p[k] for a, p in zip(pt, verts)) for k in range(4)]
                        for k in I:
                            need(0 < val[k] < 1)
                        data.append((int(w * D), val))
                    info.append((mask, l, j, label(1), label(2), D, data))
    return info


def nearest(a, b):
    return (a + b // 2) // b


def models(M, P, sgn):
    # u in [0,1], y=2u-1. Multiply the residual by LC*FIX to
    # clear the denominators from the antiderivative and the mesh.
    rows = []
    acc = 0
    for j in range(P, M):
        v = rows[j - 2 * P] if j >= 2 * P else [0] * (DEG + 1)
        left = sum(LC // (2 * k + 2) * z * (-1) ** k for k, z in enumerate(v))
        target = sgn * (LC * M * FIX + acc + left)
        d = LC * j + LC // 2
        a = [nearest(target, d)]
        for k in range(1, DEG + 1):
            a.append(nearest(sgn * (LC // (2 * k)) * v[k - 1] - LC // 2 * a[-1], d))
        # The residual has degree six. Include its leading term.
        err = abs(d * a[0] - target)
        for k in range(1, DEG + 2):
            cur = a[k] if k <= DEG else 0
            err += abs(d * cur + LC // 2 * a[k - 1] - sgn * (LC // (2 * k)) * v[k - 1])
        need(err * 2**29 <= LC * P * FIX)
        need(all(abs(z) * P * (2 * P) ** k <= M * FIX for k, z in enumerate(a)))
        yield a
        rows.append(a)
        acc += sum(LC // (k + 1) * v[k] for k in range(0, DEG + 1, 2))


def grid_values(M, P, sgn, pts):
    for a in models(M, P, sgn):
        row = []
        for c in pts:
            u, v = c.numerator, c.denominator
            z = sum(x * (2 * u - v) ** k * v ** (DEG - k) for k, x in enumerate(a))
            val = nearest(z * FP, FIX * v**DEG)
            need(abs(val) < 16 * FP)
            row.append(val)
        yield row


def write_data(rows, info, dat):
    pts = sorted(set(x for *_, v in info for _, pv in v for x in pv))
    with open(dat, "w") as fp:
        # A mixed row needs one integral at T and one at Y.
        cases = sum(1 + (row[3] < 100) for row in rows)
        print(len(pts), len(info), cases, file=fp)
        for mask, l, j, u, v, D, rule in info:
            print(mask, l, j, u, v, D, len(rule), file=fp)
            for coef, pt in rule:
                print(coef, *(pts.index(x) for x in pt), file=fp)
        for M, T, Y, weight, *C in rows:
            H = (M + T) // 2
            need(M <= 1024 and M % 2 == T % 2 == 0 and 14 * T > M and 3 * T < M)
            need(len(C) == H and max(map(abs, C)) <= 2 * CF)
            need(0 < weight <= 100 and (Y > T or weight == 100))
            for P in [T, Y] if weight < 100 else [T]:
                print(M, T, H, P, *C, file=fp)
                for s in [1, -1]:
                    for vals in grid_values(M, P, s, pts):
                        print(*vals, file=fp)


def consume(result, M, T):
    val = err = F(0)
    for l in range(1, 5):
        a, b, j, d = map(int, next(result).split())
        need(a == l and j >= 0 and d > 0)
        fac = F(1, CF**2 * factorial(l - 1) * M ** (l - 1))
        val += b * fac / (d * CF)
        L1 = sum(abs(w) for w, _ in simplex_rule(l))
        need(d == (0, 1, 120, 5760, 420)[l])
        need(L1 * d == (0, 1, 376, 24510, 2364)[l])
        n = F(M, T)
        r = (1 + L1) * comb(2 * l + 5, 6) * n**l / (2 * T) ** 6 if l >= 2 else 0
        f = L1 * ((n + F(1, FP)) ** l - n**l)
        err += j * fac * (r + f + F(1, 2 * CF * d))
    return val, err


def compute(rows, info, exe):
    with TemporaryDirectory() as folder:
        dat = Path(folder) / "nodes.dat"
        write_data(rows, info, dat)
        raw = subprocess.check_output([str(exe), str(dat)], text=True).splitlines()
    result = iter(raw)
    out = []
    for M, T, Y, w, *C in rows:
        J, e = consume(result, M, T)
        d = 1 - F(2 * C[0], CF) + J
        if w < 100:
            j2, e2 = consume(result, M, Y)
            dy = 1 - F(2 * C[0], CF) + j2
            g = F(100, w) * (d + e) - (F(100, w) - 1) * (dy - e2)
        else:
            g = d + e
        need(d + e > 0 and g > 0)
        out.append(
            (
                M,
                T,
                Y,
                w,
                up((d + e).numerator * 10**10, (d + e).denominator),
                up(g.numerator * 10**10, g.denominator),
            )
        )
        if "--detail" in sys.argv:
            print(M, T, "%.10f %.10g %.10f" % (float(d), float(e), float(g)), file=sys.stderr)
    need(next(result, None) is None)
    return out


if __name__ == "__main__":
    score = Path(sys.argv[1])
    exe = Path(sys.argv[2]).resolve()
    rows = [list(map(int, s.split())) for s in score.read_text().splitlines() if s.strip()]
    for r in compute(rows, rules(), exe):
        print(*r)
