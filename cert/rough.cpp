// Integer cubature. Input is produced by rough.py. For each dimension the denominator is
// (2^22)^3 * D * (l-1)! * M^(l-1). The array magn accumulates absolute
// products of score coefficients for the error bound in Appendix C.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

using I = __int128;
using namespace std;

// Density values have P fractional bits, score coefficients have C.
constexpr int P = 23, C = 22;

void require(bool b) {
  if (!b) exit(2);
}

string decimal(I v) {
  if (v < 0) return "-" + decimal(-v);
  string s;
  do {
    s += '0' + int(v % 10);
    v /= 10;
  } while (v);
  reverse(s.begin(), s.end());
  return s;
}

struct Rule {
  int mask, l, j, ux, uy, D, count;
  int wt[15], ord[15][4];
};

int main(int argc, char **argv) {
  require(argc == 2);
  ifstream in(argv[1]);
  int npts, nrules, ncases;
  in >> npts >> nrules >> ncases;
  require(in && npts > 0 && npts <= 80 && nrules > 0 && nrules < 70 && ncases >= 1);
  vector<Rule> rules(nrules);
  int den[5] = {0, 1, 120, 5760, 420};
  for (auto &r : rules) {
    in >> r.mask >> r.l >> r.j >> r.ux >> r.uy >> r.D >> r.count;
    require(in && 1 <= r.l && r.l <= 4 && r.D == den[r.l] && r.count <= 15 && r.count >= 1);
    require(1 <= r.mask && r.mask < 16 && popcount(unsigned(r.mask)) == r.l);
    require(1 <= r.j && r.j <= max(1, r.l - 1) && 0 <= r.ux && r.ux <= 1 && 0 <= r.uy &&
            r.uy <= 1);
    const int l1[5] = {0, 1, 376, 24510, 2364};
    int total = 0;
    for (int k = 0; k < r.count; k++) {
      in >> r.wt[k];
      require(in && abs(int64_t(r.wt[k])) < 4000);
      total += abs(r.wt[k]);
      for (auto &j : r.ord[k]) {
        in >> j;
        require(in && 0 <= j && j < npts);
      }
    }
    require(total == l1[r.l]);
  }

  int M, T, H, Y;
  for (int test = 0; test < ncases; test++) {
    in >> M >> T >> H >> Y;
    require(in && 0 < T && T <= Y && Y < M && M <= 1024 && H == (M + T) / 2);
    vector<int> coef(M + 2);
    for (int j = 0; j < H; j++) {
      in >> coef[j];
      require(in && abs(int64_t(coef[j])) <= (2 << C));
    }
    vector<int> f[2];
    for (int s = 0; s <= 1; s++) {
      f[s].resize((M + 1) * npts, 1 << P);
      for (int j = Y * npts; j < M * npts; j++) {
        in >> f[s][j];
        require(in && abs(int64_t(f[s][j])) < (16 << P));
      }
    }

    // The mask records which of s, x, y, z are positive. The others
    // contribute an atom of mass one, already padded above.
    I sum[5] = {}, magn[5] = {};
    for (const Rule &r : rules) {
      int l = r.l, shift = 4 * P - C;
      bool s0 = r.mask & 1, s1 = r.mask & 2, s2 = r.mask & 4, s3 = r.mask & 8;
      int shigh = s0 ? H - max(r.ux, r.uy) - 1 : 0;
      for (int s = s0 ? Y : 0; s <= shigh; s++) {
        int xhigh = s1 ? H - r.ux - s - 1 : 0;
        for (int x = s1 ? Y : 0; x <= xhigh; x++) {
          if (s + x + r.ux >= H || coef[s + x + r.ux] == 0) continue;
          int rest = M - r.j - s - x;
          int yl = s2 ? Y : 0, yh = s2 ? H - r.uy - s - 1 : 0;
          if (!s3) {
            yl = max(yl, rest);
            yh = min(yh, rest);
          } else
            yh = min(yh, rest - Y);
          const int *fs = &f[0][s * npts], *fx = &f[1][x * npts];
          int64_t a[15];
          for (int k = 0; k < r.count; k++) a[k] = int64_t(fs[r.ord[k][0]]) * fx[r.ord[k][1]];
          for (int y = yl; y <= yh; y++) {
            int z = rest - y;
            if (y + s + r.uy >= H || coef[s + y + r.uy] == 0) continue;
            const int *fy = &f[1][y * npts], *fz = &f[0][z * npts];
            I q = 0;
            for (int k = 0; k < r.count; k++) {
              int64_t b = int64_t(fy[r.ord[k][2]]) * fz[r.ord[k][3]];
              q += I(a[k]) * b * r.wt[k];
            }
            // C++20 signed right shift rounds down, also for negative q.
            I g = (q + (I(1) << (shift - 1))) >> shift;
            int64_t pair = int64_t(coef[s + x + r.ux]) * coef[s + y + r.uy];
            sum[l] += I(pair) * g;
            magn[l] += abs(pair);
          }
        }
      }
    }
    for (int l = 1; l <= 4; l++)
      cout << l << " " << decimal(sum[l]) << " " << decimal(magn[l]) << " " << den[l] << "\n";
  }
  in >> ws;
  require(in.eof());
}
