"""Integer enclosures for the elementary functions in the finite certificates."""

from functools import lru_cache
from math import isqrt

U = 1 << 110


def need(b):
    if not b:
        raise ArithmeticError("certificate inequality failed")


@lru_cache(None)
def cosine(k, n):
    """Enclose U*cos(k*pi/n) for dyadic n by repeated half angles."""
    need(n >= 1 and not n & (n - 1))
    k %= 2 * n
    if k > n:
        k = 2 * n - k
    if k == 0:
        return U, U
    if k == n:
        return -U, -U
    if 2 * k == n:
        return 0, 0
    if 2 * k > n:
        a, b = cosine(n - k, n)
        return -b, -a
    lo, hi = cosine(k, n // 2)
    return isqrt((U + lo) * (U // 2)), isqrt((U + hi) * (U // 2)) + 1


def between_1_and_2(p, q):
    """Lower sum for log(p/q) at scale U. Each term is rounded down."""
    need(0 < q <= p <= 2 * q)
    a = p - q
    b = p + q
    z = U * a // b
    aa, bb = a * a, b * b
    total = 0
    for j in range(1, 80, 2):
        total += 2 * (z // j)
        z = z * aa // bb
    # The error in z is < 9/8 and the entire discarded tail is < 1 unit.
    return total, total + 256


LN2 = between_1_and_2(2, 1)


def log_bounds(p, q=1):
    """Lower and upper bounds for U*log(p/q)."""
    need(p > 0 and q > 0)
    e = p.bit_length() - q.bit_length()
    p <<= max(0, -e)
    q <<= max(0, e)
    if p < q:
        e -= 1
        p *= 2
    lo, hi = between_1_and_2(p, q)
    a, b = LN2
    return lo + min(e * a, e * b), hi + max(e * a, e * b)
