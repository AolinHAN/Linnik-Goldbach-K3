"""Exact lower sum for the second allocation in Appendix A.

The same integer polynomials and bounds occur in K3/PrimePairs/Gain.lean.
All divisions in the sum round down. Python integers have no size limit.
"""

from fractions import Fraction as F

N = 512
KAPPA = F(4999, 5000)
UNITS = 10**12


def require(ok):
    if not ok:
        raise ArithmeticError("pair certificate failed")


def poly(p, d):
    # 1000 d^7 W(p/d), where W is the integrated minorant.
    return (
        p
        * p
        * (
            234 * d**5
            + p
            * (748 * d**4 + p * (956 * d**3 + p * (1080 * d**2 + p * (1180 * d + 1278 * p))))
        )
    )


def cell(i, j):
    d = 4600 * j
    a = max(0, d - 1219 * N + 65 * i)
    b = max(0, d - 1219 * N - 1150 * i)
    require(0 <= b <= a and 2 * a <= d)
    num = 230 * 5000 * j * N * (poly(a, d) - poly(b, d))
    den = 243 * 4999 * (j + 1) ** 2 * (N - j - 1) * (N - i) * 1000 * d**7
    require(num >= 0 and den > 0)
    return UNITS * num // den


def check_polynomial():
    # Coefficients of (1-r)W'(r)/2, compared with the logarithm.
    coeff = [0, 234, 748, 956, 1080, 1180, 1278, 0]
    for n in range(1, 8):
        lhs = F((n + 1) * coeff[n] - n * coeff[n - 1], 2000)
        rhs = F(4, 3) ** n / n if n <= 6 else F(0)
        if n == 1:
            rhs -= F(1099, 1000)
        require(lhs <= rhs)


def main():
    check_polynomial()
    pieces = [cell(i, j) for i in range(1, N // 2) for j in range(N // 4, N // 2) if i < j]
    total = sum(pieces)
    require(len(pieces) == 24384 and total == 28002170077)
    print(f"mesh={N} rectangles={len(pieces)} gain>={total}/{UNITS}")
    require(F(total, UNITS) > F("0.028"))
    require((4 + F(3, 50) ** 2 - F("0.56145")) / KAPPA - F("0.028") < F("3.415"))
    print("pair_factor<3.415")


if __name__ == "__main__":
    main()
