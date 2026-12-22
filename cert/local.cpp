// Arithmetic certificate for the local average. Only integral upper and lower bounds.
#include <algorithm>
#include <bitset>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>

using namespace std;
using Z = int64_t;
using Wide = __int128;
constexpr Z U = 100000000000000LL;
constexpr Z lambdaU = 3465 * (U / 100000);
constexpr int period = 24;
constexpr int mesh = 256;
constexpr int split = 50000;
constexpr int last = split + (1 << 25);
const vector<int> initial{3, 5, 7, 13, 17};

static void check(bool ok) {
  if (!ok) {
    fprintf(stderr, "verification error\n");
    exit(1);
  }
}

static Z ceilq(Wide a, Z b) {
  check(a >= 0 && b > 0 && a < Wide(INT64_MAX - 2) * b);
  return Z((a + b - 1) / b);
}

static int powtest(unsigned e, unsigned p) {
  uint64_t r = 1, b = 2;
  for (; e; e >>= 1, b = b * b % p)
    if (e & 1) r = r * b % p;
  return r == 1;
}

// Remove the prime factors of p-1 as long as the power is still one modulo p.
int ord(int p, const vector<uint16_t> &spf) {
  int r = p - 1, m = r;
  while (m > 1) {
    int q = spf[m] ? spf[m] : m;
    do {
      m /= q;
    } while (m % q == 0);
    while (r % q == 0 && powtest(r / q, p)) r /= q;
  }
  // Certify minimality for the final exponent, independently of the order
  // in which the factors of p-1 were removed.
  check(p >= 3 && !spf[p] && r > 0 && (p - 1) % r == 0 && powtest(r, p));
  m = r;
  while (m > 1) {
    int q = spf[m] ? spf[m] : m;
    check(q >= 2 && !spf[q] && r % q == 0 && !powtest(r / q, p));
    do {
      m /= q;
    } while (m % q == 0);
  }
  return r;
}

struct State {
  Z count = 0;
  int largest[period + 1] = {0};
};

using Mask = bitset<period>;
State table[period + 1];

vector<Mask> residues[period + 1];
void count_states(int Q) {
  for (int a = 0; a < Q; a++) {
    Mask valid;
    for (int j = 1; j <= period; j++)
      if (gcd(a - (1 << j), Q) == 1) valid.set(j % period);
    State &s = table[valid.count()];
    s.count++;
    for (int g = 1; g <= period; g++)
      if (period % g == 0)
        for (const auto &m : residues[g])
          s.largest[g] = max(s.largest[g], int((m & valid).count()));
  }
}

using Row = vector<Z>;
void convex(Row &v) {
  // A convex nonincreasing polygonal majorant by raising ordinates from the right.
  check(v[mesh] >= 0);
  v[mesh - 1] = max(v[mesh], v[mesh - 1]);
  for (int j = mesh - 2; j >= 0; --j) {
    check(v[j + 1] < 1000 * U);
    v[j] = max(v[j], 2 * v[j + 1] - v[j + 2]);
  }
  check(v[0] < 1000 * U);
}

// The larger of the two adjacent corrections, before the factor B/(4l).
Z error(const Row &v, int l, int j) {
  auto q = [&](int r) { return v[max(0, r - l)] - v[r]; };
  Z er = 0;
  if (j >= l && j < mesh) er = max(er, q(j) - q(j + 1));
  if (j > l) er = max(er, q(j - 1) - q(j));
  return er;
}

// Check both endpoints of each interval. With at least two primes
// the inequalities are tested at both ends of the interpolation in time.
void verify(const Row &v, const Row &w, const Row &f, int l, Z b) {
  for (int j = 0; j <= mesh; j++) {
    check(v[j] <= w[j] && (j == 0 || w[j] <= w[j - 1]));
    if (j + 2 <= mesh) check(2 * w[j + 1] <= w[j] + w[j + 2]);
    Wide h = Wide(4) * max(j, l) * (f[max(0, j - l)] - f[j]) + error(f, l, j);
    check(Wide(4) * l * U * (w[j] - v[j]) >= b * h);
  }
}

int blocks = 0, rounds = 0;

// Start with the terminal reciprocal and propagate a polygonal upper bound
// backwards through groups of primes with a common width.
Z bound(int i, const vector<pair<int, int>> &primes) {
  Row v(mesh + 1), w(mesh + 1), q(mesh + 1);
  for (int j = 0; j <= mesh; j++)
    v[j] = ceilq(Wide(U) * U, lambdaU + Z(Wide(9639) * (U / 1000) * i * j / (period * mesh)));
  convex(v);
  for (int j = 0; j <= mesh; j++) {
    check(Wide(v[j]) * (Wide(lambdaU) * period * mesh + Wide(9639) * (U / 1000) * i * j) >=
          Wide(U) * U * period * mesh);
    if (j + 2 <= mesh) check(2 * v[j + 1] <= v[j] + v[j + 2]);
  }
  vector<pair<int, int>> steps;
  for (auto [p, k] : primes) {
    int g = gcd(period, k);
    int l = ceilq(Z(mesh) * g * table[i].largest[g], Z(k) * i);
    check(l >= 1 && l <= mesh && Z(p) * l >= mesh);
    steps.emplace_back(l, p);
  }
  sort(steps.begin(), steps.end(), [](auto x, auto y) {
    return x.first == y.first ? x.second > y.second : x.first < y.first;
  });
  for (size_t m = 0; m < steps.size();) {
    auto [l, p] = steps[m];
    size_t stop = m + 1;
    Z b = ceilq(U, p);
    while (stop < steps.size() && steps[stop].first == l &&
           b + ceilq(U, steps[stop].second) <= U / 100)
      b += ceilq(U, steps[stop++].second);
    blocks++;
    for (int j = 0; j <= mesh; j++)
      w[j] =
          v[j] + ceilq(b * (Wide(4) * max(j, l) * (v[max(0, j - l)] - v[j]) + error(v, l, j)),
                       4 * U * l);
    convex(w);
    if (stop - m > 1) {
      for (int run = 0;; run++) {
        check(run < 100);
        rounds = max(rounds, run + 1);
        q = w;
        for (int j = 0; j <= mesh; j++) {
          Z c = 4 * b * max(j, l);
          w[j] = max(w[j], ceilq(Wide(4) * l * U * v[j] + Wide(c) * w[max(0, j - l)] +
                                     Wide(error(q, l, j)) * b,
                                 4 * U * l + c));
        }
        if (w == q) break;
        convex(w);
      }
      verify(v, w, w, l, b);
    }
    verify(v, w, v, l, b);
    v.swap(w);
    m = stop;
  }
  return v[mesh];
}

int main() {
  for (int g = 1; g <= period; g++)
    if (period % g == 0) {
      residues[g].resize(g);
      for (int j = 0; j < period; j++) residues[g][j % g].set(j);
    }
  vector<uint16_t> spf(last + 1);
  for (int j = 2; j * j <= last; j++)
    if (!spf[j])
      for (int v = j * j; v <= last; v += j)
        if (!spf[v]) spf[v] = uint16_t(j);
  vector<pair<int, int>> steps;
  Z Q = 1, hi = U, lo = U, tail = 0;
  for (int p = 3; p <= split; p += 2)
    if (!spf[p]) {
      int k = ord(p, spf);
      hi += ceilq(hi, p - 1);
      lo += lo / (p - 1);
      if (find(initial.begin(), initial.end(), p) != initial.end()) {
        check(period % k == 0);
        Q *= p;
      } else
        steps.emplace_back(p, k);
    }
  check(Q == 23205 && hi <= 9640 * (U / 1000));
  // At every checkpoint the first integer bounds the Euler product
  // and the second the cumulative order sum, both in units of 1/U.
  constexpr int width = 1 << 14;
  hi = 9640 * (U / 1000);
  printf("checkpoint 0 %lld 0\n", (long long)hi);
  for (int a = split; a < last; a += width) {
    for (int p = a + 1; p <= a + width; p += 2)
      if (!spf[p]) hi += ceilq(hi, p - 1);
    for (int p = a + 1; p <= a + width; p += 2)
      if (!spf[p]) tail += ceilq(hi, Z(p - 1) * ord(p, spf));
    printf("checkpoint %d %lld %lld\n", 1 + (a - split) / width, (long long)hi,
           (long long)tail);
  }
  // The two finite inequalities for the elementary tail estimate.
  check(hi <= 15 * U + U / 2 && tail <= 190 * (U / 1000000));
  printf("Khi=%lld finite_cost=%lld allowance=%lld\n", (long long)hi, (long long)tail,
         (long long)(590 * (U / 1000000)));
  tail += 590 * (U / 1000000);
  printf("M=%d Q=%lld P=%d Y=%d mesh=%d Klo=%lld tail=%lld units=%lld\n", period, (long long)Q,
         split, last, mesh, (long long)lo, (long long)tail, (long long)U);
  fflush(stdout);
  count_states(int(Q));
  check(lo >= 9639 * (U / 1000));
  Z den = 0;
  Wide total = 0;
  int states = 0;
  for (int i = 0; i <= period; i++)
    if (table[i].count) {
      Z v = bound(i, steps);
      printf("row %d %lld %lld", i, (long long)table[i].count, (long long)v);
      for (int g = 1; g <= period; g++)
        if (period % g == 0) printf(" %d", table[i].largest[g]);
      printf("\n");
      total += Wide(table[i].count) * v;
      den += table[i].count;
      states++;
    }
  check(den == Q);
  Z fin = ceilq(total, Q);
  check(fin < 1408 * (U / 1000) && tail <= 780 * (U / 1000000));
  printf("blocks=%d maximum_passes=%d\n", blocks, rounds);
  printf("states=%d inverse_finite<=%lld/%lld lambda=%lld/%lld\n", states, (long long)fin,
         (long long)U, (long long)lambdaU, (long long)U);
}
