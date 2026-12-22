"""Upper polynomials for the dimension-one sieve functions, Appendix D."""

from fractions import Fraction
from math import ceil
from exact import need

SCALE = 10**12
DEGREE = 16


def advance(j, previous, opposite):
    """Coefficients in descending distance t = j + 1 - s, starting at t^0."""
    # At t=1 the two pieces agree. At t=0 the next piece starts.
    a = [0]
    b = 0
    for k in range(DEGREE):
        # b is the previous coefficient of minus the derivative.
        den = (k + 1) * (j - int(k == DEGREE - 1))
        value = -(-(opposite[k] + b) // den)
        if k == DEGREE - 1:
            value = max(0, value)
        a.append(-value)
        b = (k + 1) * value
    a[0] = previous[0] - sum(a[1:])
    # Check the differential inequality independently of the recursion.
    # Non-negative partial sums imply non-negativity throughout [0,1].
    residual = 0
    for k, x in enumerate(a):
        residual += k * x - opposite[k]
        if k < DEGREE:
            residual -= j * (k + 1) * a[k + 1]
        need(residual >= 0)
    need(sum(a) == previous[0])
    return tuple(a)


def profiles():
    upper = [(SCALE,) + (0,) * DEGREE]
    lower = [(0,) * (DEGREE + 1)]
    for j in range(2, 7):
        u, l = upper[-1], lower[-1]
        upper.append(advance(j, u, l))
        lower.append(advance(j, l, u))
    return upper, lower


UPPER, LOWER = profiles()


def sieve_upper(T):
    """Upper bound for exp(-gamma) F(400/T) * 800/T."""
    s = Fraction(400, T)
    j = int(s)
    need(1 <= j <= 6)
    t = j + 1 - s
    value = 0
    for c in reversed(UPPER[j - 1]):
        value = value * t + c
    return Fraction(ceil(4 * value), SCALE)
